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

public import PaperLib.Analysis.OrthogonalPolynomials.Bessel
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import PaperLib.Analysis.OrthogonalPolynomials.MonicClassical
public import Papers.arxiv_2202_02637.HahnLimit

import Papers.arxiv_2202_02637.EliminationIdentities
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Bochner Classification of Classical Derivative Families (`arXiv:2202.02637v3`)

Over any algebraically closed field `L` of characteristic zero (and hence via `AlgebraicClosure K`
for any characteristic-zero field `K`), every formal orthogonal sequence `(P_n)` satisfying a
nonresonant second-order ordinary differential equation `IsClassicalDerivFamily P` reduces up to
degreewise nonzero scalar multiples and affine coordinate change to one of the four classical
Bochner families:

* Hermite (`Polynomial.monicHermite`),
* generalized Laguerre (`Polynomial.monicLaguerre`),
* generalized Bessel (`Polynomial.genBesselPoly`), or
* Jacobi (`Polynomial.monicJacobi`).
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial PaperLib.Polynomial
open scoped Polynomial

section BochnerUniqueness

variable {L : Type*} [Field L] [CharZero L]

omit [CharZero L] in
private lemma comp_affine_derivative (u c : L) (p : L[X]) :
    (p.comp (C u * X + C c)).derivative = C u * p.derivative.comp (C u * X + C c) := by
  rw [derivative_comp]
  have hd : (C u * X + C c).derivative = C u := by simp
  rw [hd, mul_comm]

omit [CharZero L] in
private lemma comp_affine_derivative_two (u c : L) (p : L[X]) :
    (p.comp (C u * X + C c)).derivative.derivative =
      C (u ^ 2) * p.derivative.derivative.comp (C u * X + C c) := by
  rw [comp_affine_derivative, derivative_C_mul, comp_affine_derivative, ← mul_assoc, ← map_mul,
    sq]

omit [CharZero L] in
private lemma comp_affine_inv {u c : L} (hu : u ≠ 0) (p : L[X]) :
    (p.comp (C u * X + C c)).comp (C u⁻¹ * X + C (-(c / u))) = p := by
  rw [comp_assoc]
  have hlin : (C u * X + C c).comp (C u⁻¹ * X + C (-(c / u))) = X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul, ← map_mul,
      add_assoc, ← map_add, show u * -(c / u) + c = 0 by field_simp [hu]; ring,
      map_zero, add_zero]
  rw [hlin, comp_X]

omit [CharZero L] in
private lemma comp_affine_inv_rev {u c : L} (hu : u ≠ 0) (p : L[X]) :
    (p.comp (C u⁻¹ * X + C (-(c / u)))).comp (C u * X + C c) = p := by
  rw [comp_assoc]
  have hlin : (C u⁻¹ * X + C (-(c / u))).comp (C u * X + C c) = X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul, ← map_mul,
      add_assoc, ← map_add, show u⁻¹ * c + -(c / u) = 0 by field_simp [hu]; ring,
      map_zero, add_zero]
  rw [hlin, comp_X]

omit [CharZero L] in
private lemma poly_eq_C_mul_add_eval (g : L[X]) (hg : g.natDegree ≤ 1) (r0 : L) :
    g = C (g.coeff 1) * (X - C r0) + C (g.eval r0) := by
  have hg_eq : g = C (g.coeff 1) * X + C (g.coeff 0) := by
    ext j; rcases j with _ | _ | j
    · simp
    · simp
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j + 2)]
  have hev : g.eval r0 = g.coeff 1 * r0 + g.coeff 0 := by
    nth_rw 1 [hg_eq]; simp
  rw [hev]
  conv_lhs => rw [hg_eq]
  simp only [map_add, map_mul]; ring

omit [CharZero L] in
private lemma derivative_eq_zero_of_natDegree_eq_zero {p : L[X]} (hp : p.natDegree = 0) :
    p.derivative = 0 := by
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hp; simp

omit [CharZero L] in
private lemma coeff_X_pow_mul_derivative_derivative {p : L[X]} {d : ℕ} (hd : p.natDegree ≤ d) :
    (X ^ 2 * p.derivative.derivative).coeff d = ((d : L) * ((d : L) - 1)) * p.coeff d := by
  rcases d with _ | _ | d
  · have hp0 : p.natDegree = 0 := by omega
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hp0
    simp
  · have h1 : p.derivative.derivative = 0 := by
      have hd1 : p.derivative.natDegree ≤ 0 := by
        have := natDegree_derivative_le p; omega
      exact derivative_eq_zero_of_natDegree_eq_zero (by omega)
    simp [h1]
  · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative]
    push_cast; ring

omit [CharZero L] in
private lemma coeff_X_mul_derivative {p : L[X]} {d : ℕ} :
    (X * p.derivative).coeff d = (d : L) * p.coeff d := by
  rcases d with _ | d
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

omit [CharZero L] in
private lemma ascPochhammer_eval_eq_prod_range (k : ℕ) (a : L) :
    (ascPochhammer L k).eval a = ∏ j ∈ Finset.range k, (a + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma eq_C_mul_monicHermite_of_ode (n : ℕ) {R : L[X]} (hR : R.natDegree ≤ n)
    (hode : R.derivative.derivative - 2 * X * R.derivative + C (2 * (n : L)) * R = 0) :
    R = C (R.coeff n) * monicHermite L n := by
  have hHerm_ode : (monicHermite L n).derivative.derivative -
      2 * X * (monicHermite L n).derivative + C (2 * (n : L)) * monicHermite L n = 0 := by
    have hns : (2 * (n : ℤ) : ℤ) • physicistsHermite n =
        C (2 * (n : ℤ) : ℤ) * physicistsHermite n := smul_eq_C_mul _
    have h0' := congrArg (Polynomial.map (Int.castRingHom L)) (physicistsHermite_ode n)
    rw [Function.iterate_succ_apply', Function.iterate_one, hns] at h0'
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_zero,
      Polynomial.map_ofNat, eq_intCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Polynomial.map_natCast, map_X, ← derivative_map,
      physicistsHermite_map_eq_two_pow_mul_monicHermite] at h0'
    have hpow : (2 : L) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    rw [derivative_C_mul, derivative_C_mul] at h0'
    have hfac : C ((2 : L) ^ n) * ((monicHermite L n).derivative.derivative -
        2 * X * (monicHermite L n).derivative + C (2 * (n : L)) * monicHermite L n) = 0 := by
      simp only [map_mul, map_ofNat, map_natCast] at h0' ⊢
      linear_combination h0'
    exact (mul_eq_zero.mp hfac).resolve_left (C_ne_zero.mpr hpow)
  let S := R - C (R.coeff n) * monicHermite L n
  have hS_ode : S.derivative.derivative - 2 * X * S.derivative + C (2 * (n : L)) * S = 0 := by
    dsimp only [S]
    simp only [derivative_sub, derivative_C_mul]
    linear_combination hode - C (R.coeff n) * hHerm_ode
  by_cases hS0 : S = 0
  · exact sub_eq_zero.mp hS0
  · exfalso
    have hlt : S.natDegree < n := by
      refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans
        (max_le hR ((natDegree_C_mul_le _ _).trans (natDegree_monicHermite L n).le))) fun heq ↦ ?_
      have hlc := leadingCoeff_ne_zero.mpr hS0
      rw [leadingCoeff, heq] at hlc
      apply hlc
      have hcH : (monicHermite L n).coeff n = 1 := by
        simpa [natDegree_monicHermite L n] using (monic_monicHermite L n).coeff_natDegree
      simp [S, hcH]
    set d := S.natDegree
    by_cases hd0 : d = 0
    · obtain ⟨s0, hs0⟩ := natDegree_eq_zero.mp hd0
      have hs0_ne : s0 ≠ 0 := fun h ↦ hS0 (by rw [← hs0, h, map_zero])
      rw [← hs0] at hS_ode
      simp only [derivative_C, derivative_zero, mul_zero, ← map_mul] at hS_ode
      have h0 : 2 * (n : L) * s0 = 0 := by simpa using congrArg (·.coeff 0) hS_ode
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))) hs0_ne h0
    · have hc := congrArg (·.coeff d) hS_ode
      rw [coeff_add, coeff_sub, coeff_zero] at hc
      have hd1 : (S.derivative.derivative).natDegree < d := by
        have h1 := natDegree_derivative_le S
        have h2 := natDegree_derivative_le S.derivative
        by_cases hs1 : S.derivative = 0
        · simp [hs1]; omega
        · omega
      rw [coeff_eq_zero_of_natDegree_lt hd1,
        show (2 : L[X]) * X * S.derivative = C (2 : L) * (X * S.derivative) by
          rw [map_ofNat, mul_assoc],
        coeff_C_mul, coeff_X_mul_derivative, coeff_C_mul, zero_sub] at hc
      have hsub : (2 * ((n : L) - (d : L))) * S.coeff d = 0 := by linear_combination hc
      have hnd : (2 * ((n : L) - (d : L))) ≠ 0 :=
        mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne (by omega)))
      exact leadingCoeff_ne_zero.mpr hS0 (by
        rw [leadingCoeff]; exact (mul_eq_zero.mp hsub).resolve_left hnd)

private lemma eq_C_mul_monicLaguerre_of_ode (α : L) (n : ℕ) {R : L[X]} (hR : R.natDegree ≤ n)
    (hode : X * R.derivative.derivative + (C (α + 1) - X) * R.derivative + C (n : L) * R = 0) :
    R = C (R.coeff n) * monicLaguerre L α n := by
  have hLag_ode : X * (monicLaguerre L α n).derivative.derivative +
      (C (α + 1) - X) * (monicLaguerre L α n).derivative +
      C (n : L) * monicLaguerre L α n = 0 := by
    rw [monicLaguerre_def, derivative_C_mul, derivative_C_mul]
    have h0 := genLaguerre_ode L α n
    linear_combination C ((-1 : L) ^ n * (Nat.factorial n : L)) * h0
  let S := R - C (R.coeff n) * monicLaguerre L α n
  have hS_ode : X * S.derivative.derivative + (C (α + 1) - X) * S.derivative +
      C (n : L) * S = 0 := by
    dsimp only [S]
    simp only [derivative_sub, derivative_C_mul]
    linear_combination hode - C (R.coeff n) * hLag_ode
  by_cases hS0 : S = 0
  · exact sub_eq_zero.mp hS0
  · exfalso
    have hlt : S.natDegree < n := by
      refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans
        (max_le hR ((natDegree_C_mul_le _ _).trans (natDegree_monicLaguerre L α n).le)))
        fun heq ↦ ?_
      have hlc := leadingCoeff_ne_zero.mpr hS0
      rw [leadingCoeff, heq] at hlc
      apply hlc
      have hcL : (monicLaguerre L α n).coeff n = 1 := by
        simpa [natDegree_monicLaguerre L α n] using (monic_monicLaguerre L α n).coeff_natDegree
      simp [S, hcL]
    set d := S.natDegree
    by_cases hd0 : d = 0
    · obtain ⟨s0, hs0⟩ := natDegree_eq_zero.mp hd0
      have hs0_ne : s0 ≠ 0 := fun h ↦ hS0 (by rw [← hs0, h, map_zero])
      rw [← hs0, derivative_C, derivative_zero, mul_zero, mul_zero, zero_add, zero_add, ← map_mul]
        at hS_ode
      have h0 : (n : L) * s0 = 0 := by simpa using congrArg (·.coeff 0) hS_ode
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hs0_ne h0
    · have hc := congrArg (·.coeff d) hS_ode
      rw [coeff_add, coeff_add, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_derivative,
        coeff_X_mul_derivative, coeff_C_mul, coeff_zero] at hc
      have hd2 : (S.derivative).natDegree < d := (natDegree_derivative_le S).trans_lt (by omega)
      rw [coeff_eq_zero_of_natDegree_lt hd2, mul_zero] at hc
      have hsub : ((n : L) - (d : L)) * S.coeff d = 0 := by linear_combination hc
      have hnd : ((n : L) - (d : L)) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
      exact leadingCoeff_ne_zero.mpr hS0 (by
        rw [leadingCoeff]; exact (mul_eq_zero.mp hsub).resolve_left hnd)

private lemma coeff_genBesselPoly_self_ne_zero (α : L) (n : ℕ)
    (hreg : ∀ d < n, (d : L) + n + α + 1 ≠ 0) :
    (genBesselPoly L α n).coeff n ≠ 0 := by
  rw [coeff_genBesselPoly_self]
  refine div_ne_zero ?_ (pow_ne_zero n two_ne_zero)
  rw [ascPochhammer_eval_eq_prod_range]
  refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simpa only [add_assoc, add_left_comm, add_comm] using hreg k hk

private lemma eq_C_mul_genBesselPoly_of_ode (α : L) (n : ℕ)
    (hreg : ∀ d < n, (d : L) + n + α + 1 ≠ 0) {R : L[X]} (hR : R.natDegree ≤ n)
    (hode : X ^ 2 * R.derivative.derivative + (C (α + 2) * X + 2) * R.derivative -
      C ((n : L) * ((n : L) + α + 1)) * R = 0) :
    R = C (R.coeff n / (genBesselPoly L α n).coeff n) * genBesselPoly L α n := by
  have hBess_ode : X ^ 2 * (genBesselPoly L α n).derivative.derivative +
      (C (α + 2) * X + 2) * (genBesselPoly L α n).derivative -
      C ((n : L) * ((n : L) + α + 1)) * genBesselPoly L α n = 0 :=
    sub_eq_zero.mpr (genBesselPoly_ode L α n)
  have hcn := coeff_genBesselPoly_self_ne_zero α n hreg
  let S := R - C (R.coeff n / (genBesselPoly L α n).coeff n) * genBesselPoly L α n
  have hS_ode : X ^ 2 * S.derivative.derivative + (C (α + 2) * X + 2) * S.derivative -
      C ((n : L) * ((n : L) + α + 1)) * S = 0 := by
    dsimp only [S]
    simp only [derivative_sub, derivative_C_mul]
    linear_combination hode - C (R.coeff n / (genBesselPoly L α n).coeff n) * hBess_ode
  by_cases hS0 : S = 0
  · exact sub_eq_zero.mp hS0
  · exfalso
    have hlt : S.natDegree < n := by
      refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans
        (max_le hR ((natDegree_C_mul_le _ _).trans (natDegree_genBesselPoly_le L α n))))
        fun heq ↦ ?_
      have hlc := leadingCoeff_ne_zero.mpr hS0
      rw [leadingCoeff, heq] at hlc
      apply hlc
      simp only [S, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hcn, sub_self]
    set d := S.natDegree
    by_cases hd0 : d = 0
    · obtain ⟨s0, hs0⟩ := natDegree_eq_zero.mp hd0
      have hs0_ne : s0 ≠ 0 := fun h ↦ hS0 (by rw [← hs0, h, map_zero])
      rw [← hs0, derivative_C, derivative_zero, mul_zero, mul_zero, add_zero, zero_sub, neg_eq_zero,
        ← map_mul] at hS_ode
      have h0 : (n : L) * ((n : L) + α + 1) * s0 = 0 := by
        simpa using congrArg (·.coeff 0) hS_ode
      have hne0 := hreg 0 (by omega)
      rw [Nat.cast_zero, zero_add] at hne0
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hne0) hs0_ne h0
    · have hc := congrArg (·.coeff d) hS_ode
      rw [coeff_sub, coeff_add, add_mul, mul_assoc (C (α + 2)),
        show (2 : L[X]) * S.derivative = C (2 : L) * S.derivative by rw [map_ofNat],
        coeff_add, coeff_X_pow_mul_derivative_derivative le_rfl,
        coeff_C_mul, coeff_X_mul_derivative, coeff_C_mul, coeff_C_mul, coeff_zero] at hc
      have hd1 : (S.derivative).natDegree < d := (natDegree_derivative_le S).trans_lt (by omega)
      rw [coeff_eq_zero_of_natDegree_lt hd1, mul_zero, add_zero] at hc
      have hfac : ((d : L) - (n : L)) * ((d : L) + n + α + 1) * S.coeff d = 0 := by
        linear_combination hc
      have hne : ((d : L) - (n : L)) * ((d : L) + n + α + 1) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))) (hreg d hlt)
      exact leadingCoeff_ne_zero.mpr hS0 (by
        rw [leadingCoeff]; exact (mul_eq_zero.mp hfac).resolve_left hne)

end BochnerUniqueness

section BochnerClassification

private lemma not_common_root_of_threeTerm {L : Type*} [Field L]
    {P : ℕ → L[X]} {B C_rec : ℕ → L}
    (h0 : P 0 = 1) (hC : ∀ m, 1 ≤ m → C_rec m ≠ 0)
    (hrec : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    (n : ℕ) (x : L) (h1 : (P n).eval x = 0) (h2 : (P (n + 1)).eval x = 0) : False :=
  not_common_root_consecutive_of_threeTerm (RingHom.id L) h0 hC hrec n
    (by simpa [eval₂_id] using h1) (by simpa [eval₂_id] using h2)

/-- **Bochner Classification over Algebraically Closed Fields (`IsAlgClosed L`)**:
Any monic three-term recurrence sequence `(P_n)` over `[Field L] [CharZero L] [IsAlgClosed L]`
satisfying `IsClassicalDerivFamily P` is (after an affine coordinate transformation) one of the
four classical families: `monicHermite`, `monicLaguerre`, `genBesselPoly`, or `monicJacobi`. -/
theorem isClassicalDerivFamily_threeTerm_isAlgClosed {L : Type*} [Field L] [CharZero L]
    [IsAlgClosed L] {P : ℕ → L[X]} {B C_rec : ℕ → L}
    (hP : ∀ m, (P m).Monic ∧ (P m).natDegree = m)
    (hrec : ∀ m, 1 ≤ m → X * P m = P (m + 1) + C (B m) * P m + C (C_rec m) * P (m - 1))
    (hC : ∀ m, 1 ≤ m → C_rec m ≠ 0)
    (hcls : IsClassicalDerivFamily P) :
    (∃ u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      P n = C c_n * (monicHermite L n).comp (C u * X + C c)) ∨
    (∃ α u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      P n = C c_n * (monicLaguerre L α n).comp (C u * X + C c)) ∨
    (∃ α u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      P n = C c_n * (genBesselPoly L α n).comp (C u * X + C c)) ∨
    (∃ α β u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      P n = C c_n * (monicJacobi L α β n).comp (C u * X + C c)) := by
  rw [isClassicalDerivFamily_iff] at hcls
  rcases hcls with ⟨f, g, hf_deg, hg_deg, hfg_ne, hnonres, hall⟩
  have hP0 : P 0 = 1 := eq_one_of_monic_natDegree_zero (hP 0).1 (hP 0).2
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hg0 : g ≠ 0 := hfg_ne.resolve_left (not_not.mpr hf0)
    have hb1 : g.coeff 1 ≠ 0 := by simpa [hf0] using hnonres 0
    have hg_deg1 : g.natDegree = 1 :=
      le_antisymm hg_deg (le_natDegree_of_ne_zero hb1)
    let r0 : L := -g.coeff 0 / g.coeff 1
    have hg_eq : g = C (g.coeff 1) * (X - C r0) := by
      have hlin := poly_eq_C_mul_add_eval g hg_deg r0
      have hev : g.eval r0 = 0 := by
        have hg_s : g = C (g.coeff 1) * X + C (g.coeff 0) := by
          ext j; rcases j with _ | _ | j
          · simp
          · simp
          · simp [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j + 2)]
        rw [hg_s]; simp [r0, mul_div_cancel₀ _ hb1]
      rwa [hev, map_zero, add_zero] at hlin
    have hroot : ∀ n, 1 ≤ n → (P n).eval r0 = 0 := fun n hn ↦ by
      have hn_eq := (hall n).2.2
      have hf2 : f.coeff 2 = 0 := by simp [hf0]
      have hg1 : (C (g.coeff 1) * (X - C r0)).coeff 1 = g.coeff 1 := by
        simp [mul_sub]
      rw [hf2, zero_mul, zero_add, hf0, zero_mul, zero_add, hg_eq, hg1] at hn_eq
      have hev := congrArg (eval r0) hn_eq
      simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, zero_mul] at hev
      have hlam : (n : L) * g.coeff 1 ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hb1
      exact (mul_eq_zero.mp hev.symm).resolve_left hlam
    exact not_common_root_of_threeTerm hP0 hC hrec 1 r0 (hroot 1 le_rfl) (hroot 2 (by omega))
  rcases Nat.lt_trichotomy f.natDegree 1 with hf0 | hf1 | hfgt1
  · -- Case `f.natDegree = 0`: Hermite
    left
    have hf_deg0 : f.natDegree = 0 := by omega
    let a0 := f.coeff 0
    have ha0 : a0 ≠ 0 := fun h0 ↦ hf_ne (by
      rw [eq_C_of_natDegree_eq_zero hf_deg0, show f.coeff 0 = 0 from h0, map_zero])
    have hf_eq : f = C a0 := eq_C_of_natDegree_eq_zero hf_deg0
    have hf2 : f.coeff 2 = 0 := by rw [hf_eq, coeff_C]; simp
    have hb1 : g.coeff 1 ≠ 0 := by simpa [hf2] using hnonres 0
    let b1 := g.coeff 1
    let c0 := g.coeff 0
    obtain ⟨u, hu_sq⟩ := IsAlgClosed.isSquare (-b1 / (2 * a0))
    have hu_sq' : u ^ 2 = -b1 / (2 * a0) := by simpa [sq] using hu_sq.symm
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      rw [hu0, zero_pow two_ne_zero] at hu_sq'
      exact div_ne_zero (neg_ne_zero.mpr hb1) (mul_ne_zero two_ne_zero ha0) hu_sq'.symm
    let c := u * (c0 / b1)
    refine ⟨u, c, hu_ne, fun n ↦ ?_⟩
    let R := (P n).comp (C u⁻¹ * X + C (-(c / u)))
    have hR_deg : R.natDegree ≤ n := by
      have hlin : (C u⁻¹ * X + C (-(c / u))).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans
          (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
      exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans (by rw [(hP n).2]; omega))
    have hR_ode : R.derivative.derivative - 2 * X * R.derivative + C (2 * (n : L)) * R = 0 := by
      have hPn := (hall n).2.2
      have hg_eq : g = C b1 * X + C c0 := by
        ext j; rcases j with _ | _ | j
        · simp [c0]
        · simp [b1]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j + 2)]
      have hc2 : f.coeff 2 = 0 := hf2
      have hc1 : g.coeff 1 = b1 := rfl
      rw [hc2, hc1, zero_mul, zero_add, hf_eq, hg_eq] at hPn
      have hcmp := congrArg (fun p : L[X] ↦ p.comp (C u⁻¹ * X + C (-(c / u)))) hPn
      simp only [add_comp, mul_comp, C_comp, X_comp] at hcmp
      have hD1 : (P n).derivative.comp (C u⁻¹ * X + C (-(c / u))) = C u * R.derivative := by
        dsimp only [R]; rw [comp_affine_derivative, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hu_ne, map_one, one_mul]
      have hD2 : (P n).derivative.derivative.comp (C u⁻¹ * X + C (-(c / u))) =
          C (u ^ 2) * R.derivative.derivative := by
        dsimp only [R]; rw [comp_affine_derivative_two, ← mul_assoc, ← map_mul,
          show u ^ 2 * u⁻¹ ^ 2 = 1 by field_simp [hu_ne], map_one, one_mul]
      rw [hD1, hD2] at hcmp
      have hfac1 : (C b1 * (C u⁻¹ * X + C (-(c / u))) + C c0) * C u =
          C (a0 * u ^ 2) * (-2 * X) := by
        have hrel1 : b1 * u⁻¹ * u = -2 * (a0 * u ^ 2) := by
          rw [mul_assoc, inv_mul_cancel₀ hu_ne, mul_one, hu_sq']; field_simp [ha0]
        have hrel2 : (b1 * -(c / u) + c0) * u = 0 := by
          have : b1 * -(u * (c0 / b1) / u) + c0 = 0 := by
            rw [mul_div_cancel_left₀ _ hu_ne, mul_neg, mul_div_cancel₀ _ hb1, neg_add_cancel]
          dsimp only [c]; rw [this, zero_mul]
        have h1 : (C b1 * (C u⁻¹ * X + C (-(c / u))) + C c0) * C u =
            C (b1 * u⁻¹ * u) * X + C ((b1 * -(c / u) + c0) * u) := by
          simp only [map_add, map_mul]; ring
        rw [h1, hrel2, map_zero, add_zero, hrel1]
        simp only [map_neg, map_mul, map_ofNat]; ring
      have hfac2 : C ((n : L) * b1) = -C (a0 * u ^ 2) * C (2 * (n : L)) := by
        rw [← map_neg, ← map_mul]; congr 1
        have : b1 = -2 * a0 * u ^ 2 := by rw [hu_sq']; field_simp [ha0]
        rw [this]; ring
      have hau : a0 * u ^ 2 ≠ 0 := mul_ne_zero ha0 (pow_ne_zero 2 hu_ne)
      have hprod : C (a0 * u ^ 2) *
          (R.derivative.derivative - 2 * X * R.derivative + C (2 * (n : L)) * R) = 0 := by
        have h0 : C a0 * (C (u ^ 2) * R.derivative.derivative) +
            C (a0 * u ^ 2) * (-2 * X) * R.derivative -
            -C (a0 * u ^ 2) * C (2 * (n : L)) * R = 0 := by
          rw [← hfac1, ← hfac2]
          linear_combination hcmp
        simp only [map_mul] at h0 ⊢
        linear_combination h0
      exact (mul_eq_zero.mp hprod).resolve_left (C_ne_zero.mpr hau)
    have hR_eq := eq_C_mul_monicHermite_of_ode n hR_deg hR_ode
    have hR_deg_eq : R.natDegree = n := by
      have hlin : (C u⁻¹ * X + C (-(c / u))).natDegree = 1 := by
        rw [natDegree_add_C, natDegree_C_mul_X _ (inv_ne_zero hu_ne)]
      dsimp only [R]; rw [natDegree_comp, (hP n).2, hlin, mul_one]
    have hRc_ne : R.coeff n ≠ 0 := by
      have hne0 : R ≠ 0 := fun h0 ↦ (hP n).1.ne_zero (by
        have hc := congrArg (·.comp (C u * X + C c)) h0
        simpa only [R, comp_affine_inv_rev hu_ne, zero_comp] using hc)
      simpa [leadingCoeff, hR_deg_eq] using leadingCoeff_ne_zero.mpr hne0
    refine ⟨R.coeff n, hRc_ne, ?_⟩
    have hc := congrArg (·.comp (C u * X + C c)) hR_eq
    simpa only [R, comp_affine_inv_rev hu_ne, C_mul_comp, C_comp] using hc
  · -- Case `f.natDegree = 1`: Laguerre
    right; left
    let a1 := f.coeff 1
    have ha1 : a1 ≠ 0 := by
      intro h0
      have hne := leadingCoeff_ne_zero.mpr hf_ne
      rw [leadingCoeff, hf1] at hne
      exact hne h0
    let r0 := -f.coeff 0 / a1
    have hf_eq : f = C a1 * (X - C r0) := by
      have hlin := poly_eq_C_mul_add_eval f (by omega) r0
      have hev : f.eval r0 = 0 := by
        have hf_s : f = C a1 * X + C (f.coeff 0) := by
          ext j; rcases j with _ | _ | j
          · simp
          · simp [a1]
          · simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j + 2)]
        rw [hf_s]; simp [r0, mul_div_cancel₀ _ ha1]
      rwa [hev, map_zero, add_zero] at hlin
    have hf2 : f.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    let b1 := g.coeff 1
    let g0 := g.eval r0
    have hg_eq : g = C b1 * (X - C r0) + C g0 := poly_eq_C_mul_add_eval g hg_deg r0
    have hb1 : b1 ≠ 0 := by simpa [hf2] using hnonres 0
    have hg0 : g0 ≠ 0 := by
      intro h0
      have hroot : ∀ n, 1 ≤ n → (P n).eval r0 = 0 := fun n hn ↦ by
        have hn_eq := (hall n).2.2
        have hc2 : f.coeff 2 = 0 := hf2
        have hc1 : g.coeff 1 = b1 := rfl
        rw [hc2, hc1, zero_mul, zero_add, hf_eq, hg_eq, h0, map_zero, add_zero] at hn_eq
        have hev := congrArg (eval r0) hn_eq
        simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero,
          zero_mul, add_zero] at hev
        have hlam : (n : L) * b1 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hb1
        exact (mul_eq_zero.mp hev.symm).resolve_left hlam
      exact not_common_root_of_threeTerm hP0 hC hrec 1 r0 (hroot 1 le_rfl) (hroot 2 (by omega))
    let u := -(b1 / a1)
    let c := -(u * r0)
    let α := g0 / a1 - 1
    have hu_ne : u ≠ 0 := neg_ne_zero.mpr (div_ne_zero hb1 ha1)
    refine ⟨α, u, c, hu_ne, fun n ↦ ?_⟩
    have hcomp_inv : ∀ q : L[X], (q.comp (C u⁻¹ * X + C r0)).comp (C u * X + C c) = q :=
      fun q ↦ by
        have hc_eq : r0 = -(c / u) := by dsimp only [c]; field_simp [hu_ne]
        rw [hc_eq]; exact comp_affine_inv_rev hu_ne q
    let R := (P n).comp (C u⁻¹ * X + C r0)
    have hR_deg : R.natDegree ≤ n := by
      have hlin : (C u⁻¹ * X + C r0).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans
          (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
      exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans (by rw [(hP n).2]; omega))
    have hR_ode : X * R.derivative.derivative + (C (α + 1) - X) * R.derivative +
        C (n : L) * R = 0 := by
      have hPn := (hall n).2.2
      have hc2 : f.coeff 2 = 0 := hf2
      have hc1 : g.coeff 1 = b1 := rfl
      rw [hc2, hc1, zero_mul, zero_add, hf_eq, hg_eq] at hPn
      have hcmp := congrArg (fun p : L[X] ↦ p.comp (C u⁻¹ * X + C r0)) hPn
      simp only [add_comp, sub_comp, mul_comp, C_comp, X_comp] at hcmp
      have hD1 : (P n).derivative.comp (C u⁻¹ * X + C r0) = C u * R.derivative := by
        dsimp only [R]; rw [comp_affine_derivative, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hu_ne, map_one, one_mul]
      have hD2 : (P n).derivative.derivative.comp (C u⁻¹ * X + C r0) =
          C (u ^ 2) * R.derivative.derivative := by
        dsimp only [R]; rw [comp_affine_derivative_two, ← mul_assoc, ← map_mul,
          show u ^ 2 * u⁻¹ ^ 2 = 1 by field_simp [hu_ne], map_one, one_mul]
      rw [hD1, hD2] at hcmp
      have hf_c : C a1 * (C u⁻¹ * X + C r0 - C r0) * (C (u ^ 2) * R.derivative.derivative) =
          C (-b1) * (X * R.derivative.derivative) := by
        have ha : a1 * u⁻¹ * u ^ 2 = -b1 := by
          dsimp only [u]; field_simp [ha1, hb1]
        rw [add_sub_cancel_right]
        have h1 : C a1 * (C u⁻¹ * X) * (C (u ^ 2) * R.derivative.derivative) =
            C (a1 * u⁻¹ * u ^ 2) * (X * R.derivative.derivative) := by
          simp only [map_mul]; ring
        rw [h1, ha]
      have hg_c : (C b1 * (C u⁻¹ * X + C r0 - C r0) + C g0) * (C u * R.derivative) =
          C (-b1) * ((C (α + 1) - X) * R.derivative) := by
        have hb : b1 * u⁻¹ * u = -(-b1) := by rw [mul_assoc, inv_mul_cancel₀ hu_ne]; ring
        have hg_val : g0 * u = -b1 * (α + 1) := by
          dsimp only [α, u]; field_simp [ha1]; ring
        rw [add_sub_cancel_right]
        have h1 : (C b1 * (C u⁻¹ * X) + C g0) * (C u * R.derivative) =
            (C (g0 * u) + C (b1 * u⁻¹ * u) * X) * R.derivative := by
          simp only [map_mul]; ring
        rw [h1, hb, hg_val]
        simp only [map_add, map_neg, map_mul, map_one]; ring
      have hrhs_c : C ((n : L) * b1) * R = C (-b1) * (-C (n : L) * R) := by
        simp only [map_mul, map_neg]; ring
      rw [hf_c, hg_c, hrhs_c] at hcmp
      have hprod : C (-b1) * (X * R.derivative.derivative + (C (α + 1) - X) * R.derivative +
          C (n : L) * R) = 0 := by linear_combination hcmp
      exact (mul_eq_zero.mp hprod).resolve_left (C_ne_zero.mpr (neg_ne_zero.mpr hb1))
    have hR_eq := eq_C_mul_monicLaguerre_of_ode α n hR_deg hR_ode
    have hR_deg_eq : R.natDegree = n := by
      have hlin : (C u⁻¹ * X + C r0).natDegree = 1 := by
        rw [natDegree_add_C, natDegree_C_mul_X _ (inv_ne_zero hu_ne)]
      dsimp only [R]; rw [natDegree_comp, (hP n).2, hlin, mul_one]
    have hRc_ne : R.coeff n ≠ 0 := by
      have hne0 : R ≠ 0 := fun h0 ↦ (hP n).1.ne_zero (by
        have hc := congrArg (·.comp (C u * X + C c)) h0
        simpa only [R, hcomp_inv, zero_comp] using hc)
      simpa [leadingCoeff, hR_deg_eq] using leadingCoeff_ne_zero.mpr hne0
    refine ⟨R.coeff n, hRc_ne, ?_⟩
    have hc := congrArg (·.comp (C u * X + C c)) hR_eq
    simpa only [R, hcomp_inv, C_mul_comp, C_comp] using hc
  · -- Case `f.natDegree = 2`: Bessel (`r1 = r2`) or Jacobi (`r1 ≠ r2`)
    have hf_deg2 : f.natDegree = 2 := by omega
    let a2 := f.coeff 2
    have ha2 : a2 ≠ 0 := by
      intro h0
      have hne := leadingCoeff_ne_zero.mpr hf_ne
      rw [leadingCoeff, hf_deg2] at hne
      exact hne h0
    have hf_deg_ne0 : f.degree ≠ 0 := by
      rw [degree_eq_natDegree hf_ne, hf_deg2]; decide
    obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root f hf_deg_ne0
    obtain ⟨f₁, hf₁⟩ := dvd_iff_isRoot.mpr hr1
    have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hf_ne (by rw [hf₁, h0, mul_zero])
    have hf₁_deg : f₁.natDegree = 1 := by
      have hm := natDegree_mul (X_sub_C_ne_zero r1) hf₁_ne
      rw [← hf₁, hf_deg2, natDegree_X_sub_C] at hm; omega
    have hf₁_deg_ne0 : f₁.degree ≠ 0 := by
      rw [degree_eq_natDegree hf₁_ne, hf₁_deg]; decide
    obtain ⟨r2, hr2⟩ := IsAlgClosed.exists_root f₁ hf₁_deg_ne0
    obtain ⟨f₂, hf₂⟩ := dvd_iff_isRoot.mpr hr2
    have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ hf₁_ne (by rw [hf₂, h0, mul_zero])
    have hf₂_deg : f₂.natDegree = 0 := by
      have hm := natDegree_mul (X_sub_C_ne_zero r2) hf₂_ne
      rw [← hf₂, hf₁_deg, natDegree_X_sub_C] at hm; omega
    have hf₂_eq : f₂ = C a2 := by
      obtain ⟨c₂, hc₂⟩ := natDegree_eq_zero.mp hf₂_deg
      have hflc : f.leadingCoeff = a2 := by rw [leadingCoeff, hf_deg2]
      have hmul_lc : f.leadingCoeff = (X - C r1).leadingCoeff * (X - C r2).leadingCoeff *
          f₂.leadingCoeff := by
        rw [hf₁, hf₂, leadingCoeff_mul, leadingCoeff_mul, mul_assoc]
      rw [monic_X_sub_C, monic_X_sub_C, one_mul, one_mul, ← hc₂, leadingCoeff_C] at hmul_lc
      rw [← hc₂, ← hmul_lc, hflc]
    have hf_fac : f = C a2 * (X - C r1) * (X - C r2) := by
      rw [hf₁, hf₂, hf₂_eq]; ring
    by_cases hrr : r1 = r2
    · -- Subcase `r1 = r2`: Generalized Bessel
      subst hrr
      right; right; left
      let b1 := g.coeff 1
      let g0 := g.eval r1
      have hg_eq : g = C b1 * (X - C r1) + C g0 := poly_eq_C_mul_add_eval g hg_deg r1
      have hg0 : g0 ≠ 0 := by
        intro h0
        have hroot : ∀ n, 1 ≤ n → (P n).eval r1 = 0 := fun n hn ↦ by
          have hn_eq := (hall n).2.2
          have hc2 : f.coeff 2 = a2 := rfl
          have hc1 : g.coeff 1 = b1 := rfl
          rw [hc2, hc1, hf_fac, hg_eq, h0, map_zero, add_zero] at hn_eq
          have hev := congrArg (eval r1) hn_eq
          simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero,
            zero_mul, add_zero] at hev
          have hlam : (n : L) * (a2 * ((n : L) - 1) + b1) ≠ 0 := by
            refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
            have hnr := hnonres (n - 1)
            simpa only [Nat.cast_pred hn] using hnr
          exact (mul_eq_zero.mp hev.symm).resolve_left hlam
        exact not_common_root_of_threeTerm hP0 hC hrec 1 r1 (hroot 1 le_rfl) (hroot 2 (by omega))
      let v := g0 / (2 * a2)
      have hv_ne : v ≠ 0 := div_ne_zero hg0 (mul_ne_zero two_ne_zero ha2)
      let u := v⁻¹
      let c := -(u * r1)
      let α := b1 / a2 - 2
      refine ⟨α, u, c, inv_ne_zero hv_ne, fun n ↦ ?_⟩
      have hcomp_inv : ∀ q : L[X], (q.comp (C v * X + C r1)).comp (C u * X + C c) = q :=
        fun q ↦ by
          have hv_eq : v = u⁻¹ := (inv_inv v).symm
          have hr_eq : r1 = -(c / u) := by
            dsimp only [c]
            rw [neg_div, mul_div_cancel_left₀ _ (inv_ne_zero hv_ne), neg_neg]
          rw [hv_eq, hr_eq]; exact comp_affine_inv_rev (inv_ne_zero hv_ne) q
      let R := (P n).comp (C v * X + C r1)
      have hR_deg : R.natDegree ≤ n := by
        have hlin : (C v * X + C r1).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans
            (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
        exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans (by rw [(hP n).2]; omega))
      have hR_ode : X ^ 2 * R.derivative.derivative + (C (α + 2) * X + 2) * R.derivative -
          C ((n : L) * ((n : L) + α + 1)) * R = 0 := by
        have hPn := (hall n).2.2
        have hc2 : f.coeff 2 = a2 := rfl
        have hc1 : g.coeff 1 = b1 := rfl
        rw [hc2, hc1, hf_fac, hg_eq] at hPn
        have hcmp := congrArg (fun p : L[X] ↦ p.comp (C v * X + C r1)) hPn
        simp only [add_comp, sub_comp, mul_comp, C_comp, X_comp] at hcmp
        have hD1 : (P n).derivative.comp (C v * X + C r1) = C v⁻¹ * R.derivative := by
          dsimp only [R]; rw [comp_affine_derivative, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hv_ne, map_one, one_mul]
        have hD2 : (P n).derivative.derivative.comp (C v * X + C r1) =
            C (v⁻¹ ^ 2) * R.derivative.derivative := by
          dsimp only [R]; rw [comp_affine_derivative_two, ← mul_assoc, ← map_mul,
            show v⁻¹ ^ 2 * v ^ 2 = 1 by field_simp [hv_ne], map_one, one_mul]
        rw [hD1, hD2] at hcmp
        have hf_c : C a2 * (C v * X + C r1 - C r1) * (C v * X + C r1 - C r1) *
            (C (v⁻¹ ^ 2) * R.derivative.derivative) =
            C a2 * (X ^ 2 * R.derivative.derivative) := by
          rw [add_sub_cancel_right]
          have h1 : C a2 * (C v * X) * (C v * X) * (C (v⁻¹ ^ 2) * R.derivative.derivative) =
              C (a2 * (v ^ 2 * v⁻¹ ^ 2)) * (X ^ 2 * R.derivative.derivative) := by
            simp only [map_mul, map_pow]; ring
          rw [h1, show v ^ 2 * v⁻¹ ^ 2 = 1 by field_simp [hv_ne], mul_one]
        have hg_c : (C b1 * (C v * X + C r1 - C r1) + C g0) * (C v⁻¹ * R.derivative) =
            C a2 * ((C (α + 2) * X + 2) * R.derivative) := by
          rw [add_sub_cancel_right]
          have h1 : (C b1 * (C v * X) + C g0) * (C v⁻¹ * R.derivative) =
              (C (b1 * (v * v⁻¹)) * X + C (g0 * v⁻¹)) * R.derivative := by
            simp only [map_mul]; ring
          have hg0_eq : g0 * v⁻¹ = a2 * 2 := by
            dsimp only [v]; field_simp [ha2, hv_ne]
          have hb_eq : b1 * (v * v⁻¹) = a2 * (α + 2) := by
            rw [mul_inv_cancel₀ hv_ne, mul_one]; dsimp only [α]; field_simp [ha2]; ring
          rw [h1, hb_eq, hg0_eq]
          simp only [map_mul, map_ofNat]; ring
        have hrhs_c : C ((n : L) * (a2 * ((n : L) - 1) + b1)) * R =
            C a2 * (C ((n : L) * ((n : L) + α + 1)) * R) := by
          rw [← mul_assoc, ← map_mul]; congr 2
          dsimp only [α]; field_simp [ha2]; ring
        rw [hf_c, hg_c, hrhs_c] at hcmp
        have hprod : C a2 * (X ^ 2 * R.derivative.derivative + (C (α + 2) * X + 2) * R.derivative -
            C ((n : L) * ((n : L) + α + 1)) * R) = 0 := by linear_combination hcmp
        exact (mul_eq_zero.mp hprod).resolve_left (C_ne_zero.mpr ha2)
      have hreg : ∀ d < n, (d : L) + n + α + 1 ≠ 0 := fun d hd ↦ by
        have hm : 1 ≤ d + n := by omega
        have hnr := hnonres (d + n - 1)
        have hcast : ((d + n - 1 : ℕ) : L) = (d : L) + n - 1 := by
          rw [Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
        rw [hcast] at hnr
        have heq : (d : L) + n + α + 1 = (a2 * ((d : L) + n - 1) + b1) / a2 := by
          dsimp only [α]; field_simp [ha2]; ring
        rw [heq]; exact div_ne_zero hnr ha2
      have hR_eq := eq_C_mul_genBesselPoly_of_ode α n hreg hR_deg hR_ode
      have hR_deg_eq : R.natDegree = n := by
        have hlin : (C v * X + C r1).natDegree = 1 := by
          rw [natDegree_add_C, natDegree_C_mul_X _ hv_ne]
        dsimp only [R]; rw [natDegree_comp, (hP n).2, hlin, mul_one]
      have hRc_ne : R.coeff n ≠ 0 := by
        have hne0 : R ≠ 0 := fun h0 ↦ (hP n).1.ne_zero (by
          have hc := congrArg (·.comp (C u * X + C c)) h0
          simpa only [R, hcomp_inv, zero_comp] using hc)
        simpa [leadingCoeff, hR_deg_eq] using leadingCoeff_ne_zero.mpr hne0
      have hcn_ne : R.coeff n / (genBesselPoly L α n).coeff n ≠ 0 :=
        div_ne_zero hRc_ne (coeff_genBesselPoly_self_ne_zero α n hreg)
      refine ⟨R.coeff n / (genBesselPoly L α n).coeff n, hcn_ne, ?_⟩
      have hc := congrArg (·.comp (C u * X + C c)) hR_eq
      simpa only [R, hcomp_inv, C_mul_comp, C_comp] using hc
    · -- Subcase `r1 ≠ r2`: Jacobi
      right; right; right
      let m := (r1 + r2) / 2
      let h := (r1 - r2) / 2
      have hh_ne : h ≠ 0 := div_ne_zero (sub_ne_zero.mpr hrr) two_ne_zero
      let u := h⁻¹
      let c := -(m / h)
      let b1 := g.coeff 1
      let gm := g.eval m
      let α := (b1 / a2 - 2 + gm / (a2 * h)) / 2
      let β := (b1 / a2 - 2 - gm / (a2 * h)) / 2
      refine ⟨α, β, u, c, inv_ne_zero hh_ne, fun n ↦ ?_⟩
      have hcomp_inv : ∀ q : L[X], (q.comp (C h * X + C m)).comp (C u * X + C c) = q :=
        fun q ↦ by
          have hh_eq : h = u⁻¹ := (inv_inv h).symm
          have hm_eq : m = -(c / u) := by
            dsimp only [c, u]
            rw [neg_div, neg_neg, div_inv_eq_mul, div_mul_cancel₀ _ hh_ne]
          rw [hh_eq, hm_eq]; exact comp_affine_inv_rev (inv_ne_zero hh_ne) q
      let R := (P n).comp (C h * X + C m)
      have hR_deg : R.natDegree ≤ n := by
        have hlin : (C h * X + C m).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans
            (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
        exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans (by rw [(hP n).2]; omega))
      have hR_ode : (1 - X ^ 2) * R.derivative.derivative +
          (C (β - α) - C (α + β + 2) * X) * R.derivative +
          C ((n : L) * ((n : L) + α + β + 1)) * R = 0 := by
        have hPn := (hall n).2.2
        have hg_eq : g = C b1 * (X - C m) + C gm := poly_eq_C_mul_add_eval g hg_deg m
        have hc2 : f.coeff 2 = a2 := rfl
        have hc1 : g.coeff 1 = b1 := rfl
        rw [hc2, hc1, hf_fac, hg_eq] at hPn
        have hcmp := congrArg (fun p : L[X] ↦ p.comp (C h * X + C m)) hPn
        simp only [add_comp, sub_comp, mul_comp, C_comp, X_comp] at hcmp
        have hD1 : (P n).derivative.comp (C h * X + C m) = C h⁻¹ * R.derivative := by
          dsimp only [R]; rw [comp_affine_derivative, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hh_ne, map_one, one_mul]
        have hD2 : (P n).derivative.derivative.comp (C h * X + C m) =
            C (h⁻¹ ^ 2) * R.derivative.derivative := by
          dsimp only [R]; rw [comp_affine_derivative_two, ← mul_assoc, ← map_mul,
            show h⁻¹ ^ 2 * h ^ 2 = 1 by field_simp [hh_ne], map_one, one_mul]
        rw [hD1, hD2] at hcmp
        have hf_c : C a2 * (C h * X + C m - C r1) * (C h * X + C m - C r2) *
            (C (h⁻¹ ^ 2) * R.derivative.derivative) =
            -C a2 * ((1 - X ^ 2) * R.derivative.derivative) := by
          have hm1 : m - r1 = -h := by dsimp only [m, h]; ring
          have hm2 : m - r2 = h := by dsimp only [m, h]; ring
          rw [add_sub_assoc, ← map_sub, hm1, add_sub_assoc, ← map_sub, hm2]
          have h1 : (C h * X + C (-h)) * (C h * X + C h) = -C (h ^ 2) * (1 - X ^ 2) := by
            simp only [map_neg, map_pow]; ring
          rw [mul_assoc (C a2), h1]
          have h2 : C a2 * (-C (h ^ 2) * (1 - X ^ 2)) * (C (h⁻¹ ^ 2) * R.derivative.derivative) =
              -C a2 * ((1 - X ^ 2) * R.derivative.derivative) * C (h ^ 2 * h⁻¹ ^ 2) := by
            simp only [map_mul]; ring
          rw [h2, show h ^ 2 * h⁻¹ ^ 2 = 1 by field_simp [hh_ne], map_one, mul_one]
        have hg_c : (C b1 * (C h * X + C m - C m) + C gm) * (C h⁻¹ * R.derivative) =
            -C a2 * ((C (β - α) - C (α + β + 2) * X) * R.derivative) := by
          rw [add_sub_cancel_right]
          have h1 : (C b1 * (C h * X) + C gm) * (C h⁻¹ * R.derivative) =
              (C (gm * h⁻¹) + C (b1 * (h * h⁻¹)) * X) * R.derivative := by
            simp only [map_mul]; ring
          have hba : β - α = -(gm / (a2 * h)) := by dsimp only [α, β]; ring
          have hab : α + β + 2 = b1 / a2 := by dsimp only [α, β]; ring
          have hgm' : gm * h⁻¹ = -a2 * (β - α) := by rw [hba]; field_simp [ha2, hh_ne]
          have hb' : b1 * (h * h⁻¹) = a2 * (α + β + 2) := by
            rw [mul_inv_cancel₀ hh_ne, mul_one, hab]; field_simp [ha2]
          rw [h1, hgm', hb']
          simp only [map_add, map_sub, map_neg, map_mul, map_ofNat]; ring
        have hrhs_c : C ((n : L) * (a2 * ((n : L) - 1) + b1)) * R =
            -C a2 * (-C ((n : L) * ((n : L) + α + β + 1)) * R) := by
          rw [show (n : L) + α + β + 1 = (n : L) + (b1 / a2 - 1) by dsimp only [α, β]; ring]
          rw [show (-C a2 : L[X]) * (-C ((n : L) * ((n : L) + (b1 / a2 - 1))) * R) =
              (C a2 * C ((n : L) * ((n : L) + (b1 / a2 - 1)))) * R by ring, ← map_mul]
          congr 2; field_simp [ha2]; ring
        rw [hf_c, hg_c, hrhs_c] at hcmp
        have hprod : -C a2 * ((1 - X ^ 2) * R.derivative.derivative +
            (C (β - α) - C (α + β + 2) * X) * R.derivative +
            C ((n : L) * ((n : L) + α + β + 1)) * R) = 0 := by linear_combination hcmp
        exact (mul_eq_zero.mp hprod).resolve_left (neg_ne_zero.mpr (C_ne_zero.mpr ha2))
      have hreg : ∀ k < n, (k : L) + n + α + β + 1 ≠ 0 := fun k hk ↦ by
        have hm : 1 ≤ k + n := by omega
        have hnr := hnonres (k + n - 1)
        have hcast : ((k + n - 1 : ℕ) : L) = (k : L) + n - 1 := by
          rw [Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
        rw [hcast] at hnr
        have heq : (k : L) + n + α + β + 1 = (a2 * ((k : L) + n - 1) + b1) / a2 := by
          dsimp only [α, β]; field_simp [ha2]; ring
        rw [heq]; exact div_ne_zero hnr ha2
      have hR_eq := eq_C_mul_jacobiPoly_of_ode α β n hreg hR_deg hR_ode
      have hjac_ne := coeff_jacobiPoly_self_ne_zero α β n hreg
      have hch_ne : Ring.choose (α + β + 2 * (n : L)) n ≠ 0 := by
        intro h0
        apply hjac_ne
        rw [coeff_jacobiPoly_self, h0, zero_div]
      have hjac_monic : jacobiPoly L α β n =
          C ((2 : L)⁻¹ ^ n * Ring.choose (α + β + 2 * (n : L)) n) * monicJacobi L α β n := by
        rw [monicJacobi_def, ← mul_assoc, ← map_mul]
        have hinv : ((2 : L)⁻¹ ^ n * Ring.choose (α + β + 2 * (n : L)) n) *
            ((2 : L) ^ n * (Ring.choose (α + β + 2 * (n : L)) n)⁻¹) = 1 := by
          rw [inv_pow]; field_simp [hch_ne, two_ne_zero]
        rw [hinv, map_one, one_mul]
      have hR_deg_eq : R.natDegree = n := by
        have hlin : (C h * X + C m).natDegree = 1 := by
          rw [natDegree_add_C, natDegree_C_mul_X _ hh_ne]
        dsimp only [R]; rw [natDegree_comp, (hP n).2, hlin, mul_one]
      have hRc_ne : R.coeff n ≠ 0 := by
        have hne0 : R ≠ 0 := fun h0 ↦ (hP n).1.ne_zero (by
          have hc := congrArg (·.comp (C u * X + C c)) h0
          simpa only [R, hcomp_inv, zero_comp] using hc)
        simpa [leadingCoeff, hR_deg_eq] using leadingCoeff_ne_zero.mpr hne0
      have hR_monic : R = C (R.coeff n) * monicJacobi L α β n := by
        have hjm : (2 : L)⁻¹ ^ n * Ring.choose (α + β + 2 * (n : L)) n =
            (jacobiPoly L α β n).coeff n := by
          rw [coeff_jacobiPoly_self, inv_pow, div_eq_mul_inv, mul_comm]
        conv_lhs => rw [hR_eq]
        nth_rw 2 [hjac_monic]
        rw [← mul_assoc, ← map_mul, hjm, div_mul_cancel₀ _ hjac_ne]
      refine ⟨R.coeff n, hRc_ne, ?_⟩
      have hc := congrArg (·.comp (C u * X + C c)) hR_monic
      simpa only [R, hcomp_inv, C_mul_comp, C_comp] using hc

/-- **Bochner Classification over `AlgebraicClosure K`** (`K` arbitrary characteristic-zero field):
Every formal orthogonal sequence `(p_n)` satisfying `IsClassicalDerivFamily p` over `K` maps
into `(AlgebraicClosure K)[X]` as degreewise nonzero scalar multiples and affine transforms of
`monicHermite`, `monicLaguerre`, `genBesselPoly`, or `monicJacobi`. -/
theorem isClassicalDerivFamily_algebraicClosure {K : Type*} [Field K] [CharZero K]
    {L₁ : K[X] →ₗ[K] K} {p : ℕ → K[X]}
    (hp : IsOrthogonalFamily L₁ p) (hcls : IsClassicalDerivFamily p) :
    let L := AlgebraicClosure K
    let φ : K →+* L := algebraMap K L
    (∃ u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (monicHermite L n).comp (C u * X + C c)) ∨
    (∃ α u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (monicLaguerre L α n).comp (C u * X + C c)) ∨
    (∃ α u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (genBesselPoly L α n).comp (C u * X + C c)) ∨
    (∃ α β u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
      (p n).map φ = C c_n * (monicJacobi L α β n).comp (C u * X + C c)) := by
  intro L φ
  obtain ⟨B, C_rec, hP, _, _, hC, hrec⟩ := exists_monic_threeTerm_of_isOrthogonalFamily hp
  dsimp only at hP hrec
  let P : ℕ → L[X] := fun n ↦ (C (p n).leadingCoeff⁻¹ * p n).map φ
  have hP' : ∀ m, (P m).Monic ∧ (P m).natDegree = m := fun m ↦
    ⟨(hP m).1.map φ, by
      dsimp only [P]
      rw [natDegree_map_eq_of_injective φ.injective, (hP m).2]⟩
  have hrec' : ∀ m, 1 ≤ m →
      X * P m = P (m + 1) + C (φ (B m)) * P m + C (φ (C_rec m)) * P (m - 1) := by
    intro m hm
    have h0 := congrArg (Polynomial.map φ) (hrec m hm)
    simpa only [P, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      using h0
  have hC' : ∀ m, 1 ≤ m → φ (C_rec m) ≠ 0 := fun m hm h0 ↦
    hC m hm (φ.injective (h0.trans (map_zero φ).symm))
  have hcls' : IsClassicalDerivFamily P := by
    rw [isClassicalDerivFamily_iff] at hcls ⊢
    rcases hcls with ⟨f, g, hf, hg, hfg, hnonres, hall⟩
    refine ⟨f.map φ, g.map φ,
      (natDegree_map_le).trans hf, (natDegree_map_le).trans hg, ?_, ?_, ?_⟩
    · refine hfg.imp (fun h h0 ↦ h (map_injective φ φ.injective (by simpa using h0)))
        (fun h h0 ↦ h (map_injective φ φ.injective (by simpa using h0)))
    · intro m
      rw [coeff_map, coeff_map, ← map_natCast φ m, ← map_mul, ← map_add]
      intro h0
      exact hnonres m (φ.injective (h0.trans (map_zero φ).symm))
    · intro n
      refine ⟨(hP' n).2, (hP' n).1.ne_zero, ?_⟩
      have h0 := congrArg (Polynomial.map φ) (hall n).2.2
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at h0
      rw [coeff_map, coeff_map, ← map_one φ, ← map_natCast φ n, ← map_sub, ← map_mul,
        ← map_add, ← map_mul]
      dsimp only [P]
      rw [Polynomial.map_mul, Polynomial.map_C, derivative_C_mul, derivative_C_mul]
      linear_combination C (φ (p n).leadingCoeff⁻¹) * h0
  have hres := isClassicalDerivFamily_threeTerm_isAlgClosed hP' hrec' hC' hcls'
  have hlift : ∀ {q_n : ℕ → L[X]},
      (∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧ P n = C c_n * q_n n) →
      (∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧ (p n).map φ = C c_n * q_n n) := by
    intro q_n h n
    rcases h n with ⟨c_n, hc_n, hEq⟩
    have hlc : φ (p n).leadingCoeff ≠ 0 := by
      intro h0
      exact leadingCoeff_ne_zero.mpr (hp.ne_zero n) (φ.injective (h0.trans (map_zero φ).symm))
    refine ⟨φ (p n).leadingCoeff * c_n, mul_ne_zero hlc hc_n, ?_⟩
    have hP_def : P n = C (φ (p n).leadingCoeff⁻¹) * (p n).map φ := by
      simp [P, Polynomial.map_mul, Polynomial.map_C]
    rw [hP_def] at hEq
    have hc_inv : C (φ (p n).leadingCoeff) * C (φ (p n).leadingCoeff⁻¹) = 1 := by
      rw [← map_mul, map_inv₀, mul_inv_cancel₀ hlc, map_one]
    calc (p n).map φ
        = (C (φ (p n).leadingCoeff) * C (φ (p n).leadingCoeff⁻¹)) * (p n).map φ := by
          rw [hc_inv, one_mul]
      _ = C (φ (p n).leadingCoeff) * (C c_n * q_n n) := by rw [mul_assoc, hEq]
      _ = C (φ (p n).leadingCoeff * c_n) * q_n n := by rw [← mul_assoc, ← map_mul]
  rcases hres with ⟨u, c, hu, h⟩ | ⟨α, u, c, hu, h⟩ | ⟨α, u, c, hu, h⟩ | ⟨α, β, u, c, hu, h⟩
  · exact Or.inl ⟨u, c, hu, hlift h⟩
  · exact Or.inr (Or.inl ⟨α, u, c, hu, hlift h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨α, u, c, hu, hlift h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨α, β, u, c, hu, hlift h⟩))

end BochnerClassification

end Papers.arxiv_2202_02637
