module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwang Cao, Gaojun Luo, "Fractional revival
   on abelian Cayley graphs", arXiv:2208.05107 (v1), https://arxiv.org/abs/2208.05107. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2208_05107.Characterization

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Prime-Power Ramanujan Sums and Modular Spectral Helpers

This module isolates the prime-power Ramanujan-sum evaluation formulas together with reusable
Cayley reachability, character, additive-equivalence transport, and modular eigenvalue helpers
supporting the Ramanujan-sum constructions in Section 2 (`main.tex:501-718`) of Xiwang Cao and
Gaojun Luo, *"Fractional revival on abelian Cayley graphs"*, `arXiv:2208.05107v1`, proved under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- **Prime-power Ramanujan sums**: `dvd_prime_pow_pred_val_iff_padicValNat`,
  `intRamanujanSum_prime_pow_val`, `ramanujanSum_prime_pow`, `ramanujanSum_prime_pow_padicValNat`,
  `pow_pred_dvd_intRamanujanSum_prime_pow_val`.
- **Cayley reachability & unit-counting helpers**: `reachableAddSubgroup`,
  `mem_reachableAddSubgroup_of_mem`, `connected_addCayley_of_reachableAddSubgroup_eq_top`,
  `neg_set_eq_self_of_mem`, `natCast_zmod_ne_zero`, `coprime_prime_iff_isUnit`,
  `coprime_prime_and_one_le_iff_isUnit`, `card_filter_isUnit_zmod_prime_pow`.
- **Character & modular eigenvalue transport**: `stdAddChar_zmodTwo`,
  `eq_zero_of_neg_one_pow_zmod2`, `eq_one_of_neg_one_pow_zmod2`, `zmod_stdAddCharEquiv_symm_mul`,
  `isIntegral_of_mod_eig`, `hasProperFractionalRevivalAt_of_mod_eig`,
  `addCayleyIso_of_addEquiv`, `addCayleyAdjEig_of_addEquiv`, `spectralGcd_of_addEquiv`,
  `dvd_spectralGcd_of_mod_eig`, `spectralGcd_dvd_deg_sub_of_mem`.
-/

public section

open scoped ArithmeticFunction.Moebius Matrix Pointwise

namespace Papers.arxiv_2208_05107

/-! ### 1. Prime-Power Ramanujan Sums -/

section PrimePowerRamanujan

/-- For a prime `p`, `1 ≤ r`, and a nonzero residue `y : ZMod (p ^ r)`, divisibility
`p ^ (r - 1) ∣ y.val` is equivalent to `padicValNat p y.val = r - 1`. -/
theorem dvd_prime_pow_pred_val_iff_padicValNat {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {y : ZMod (p ^ r)} (hy : y ≠ 0) :
    p ^ (r - 1) ∣ y.val ↔ padicValNat p y.val = r - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
  have hy0 : y.val ≠ 0 := fun h0 ↦ hy ((ZMod.val_eq_zero y).mp h0)
  have hnot_r : ¬ (r ≤ multiplicity p y.val) := by
    rw [← multiplicity_dvd_iff_le hy0]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hy0) (ZMod.val_lt y)
  rw [Nat.padicValNat_def, multiplicity_dvd_iff_le hy0]; omega

/-- Prime-power evaluation of `ZMod.intRamanujanSum (p ^ r) y.val` for `y : ZMod (p ^ r)`. -/
theorem intRamanujanSum_prime_pow_val {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (y : ZMod (p ^ r)) :
    ZMod.intRamanujanSum (p ^ r) y.val =
      if y = 0 then ((p ^ (r - 1) * (p - 1) : ℕ) : ℤ)
      else if p ^ (r - 1) ∣ y.val then -((p ^ (r - 1) : ℕ) : ℤ)
      else 0 := by
  let _ : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
  have htot : (p ^ r).totient = p ^ (r - 1) * (p - 1) := Nat.totient_prime_pow hp (by omega)
  by_cases hy : y = 0
  · subst hy; rw [ZMod.val_zero, Nat.cast_zero, ZMod.intRamanujanSum_zero_right, htot]; simp
  · have hy0 : 0 < y.val := Nat.pos_of_ne_zero fun h0 ↦ hy ((ZMod.val_eq_zero y).mp h0)
    rw [ZMod.intRamanujanSum_eq_holder, Int.gcd_natCast_natCast]
    obtain ⟨k, hk_le, hgcd⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right y.val (p ^ r))
    have hk_ne : k ≠ r := by
      intro hkr
      have hdvd_y : p ^ r ∣ y.val := by
        conv_lhs => rw [← hkr, ← hgcd]
        exact Nat.gcd_dvd_left _ _
      exact not_le_of_gt (ZMod.val_lt y) (Nat.le_of_dvd hy0 hdvd_y)
    rw [hgcd, Nat.pow_div hk_le hp.pos]
    by_cases hdvd : p ^ (r - 1) ∣ y.val
    · have hk_ge : r - 1 ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        (hgcd ▸ Nat.dvd_gcd hdvd (Nat.pow_dvd_pow p (by omega)))
      rw [show r - k = 1 by omega, pow_one, ArithmeticFunction.moebius_apply_prime hp, htot,
        Nat.totient_prime hp, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]
      simp [hy, hdvd]
    · have hk_lt : k < r - 1 := by
        by_contra hge
        exact hdvd (dvd_trans (Nat.pow_dvd_pow p (by omega : r - 1 ≤ k))
          (hgcd ▸ Nat.gcd_dvd_left y.val (p ^ r)))
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      simp [hy, hdvd]

/-- Prime-power evaluation of `ZMod.ramanujanSum (p ^ r) y` via `p ^ (r - 1) ∣ y.val`. -/
theorem ramanujanSum_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ r)]
    (y : ZMod (p ^ r)) :
    ZMod.ramanujanSum (p ^ r) y =
      if y = 0 then ((p ^ (r - 1) * (p - 1) : ℕ) : ℂ)
      else if p ^ (r - 1) ∣ y.val then -(((p ^ (r - 1) : ℕ) : ℂ))
      else 0 := by
  rw [ZMod.ramanujanSum_eq_intRamanujanSum_val, intRamanujanSum_prime_pow_val hp hr y]
  split_ifs <;> push_cast <;> rfl

/-- Prime-power evaluation of `ZMod.ramanujanSum (p ^ r) y` via `padicValNat p y.val = r - 1`. -/
theorem ramanujanSum_prime_pow_padicValNat {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    [NeZero (p ^ r)] (y : ZMod (p ^ r)) :
    ZMod.ramanujanSum (p ^ r) y =
      if y = 0 then ((p ^ (r - 1) * (p - 1) : ℕ) : ℂ)
      else if padicValNat p y.val = r - 1 then -(((p ^ (r - 1) : ℕ) : ℂ))
      else 0 := by
  rw [ramanujanSum_prime_pow hp hr y]
  by_cases hy : y = 0 <;> simp [hy, dvd_prime_pow_pred_val_iff_padicValNat hp hr]

/-- For a prime `p`, `1 ≤ r`, and every `y : ZMod (p ^ r)`, `p ^ (r - 1)` divides the integer
Ramanujan sum `ZMod.intRamanujanSum (p ^ r) y.val`. -/
theorem pow_pred_dvd_intRamanujanSum_prime_pow_val {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (y : ZMod (p ^ r)) :
    ((p ^ (r - 1) : ℕ) : ℤ) ∣ ZMod.intRamanujanSum (p ^ r) y.val := by
  rw [intRamanujanSum_prime_pow_val hp hr y]
  split_ifs
  · exact ⟨(p - 1 : ℕ), by push_cast; ring⟩
  · exact ⟨-1, by ring⟩
  · exact dvd_zero _

end PrimePowerRamanujan

/-! ### 2. Cayley Reachability, Units, Characters, and Modular Spectral Helpers -/

section CayleyAndCharacterHelpers

private lemma walk_add_left {G : Type*} [AddCommGroup G] {S : Set G} (g : G)
    {u v : G} (p : (SimpleGraph.addCayley S).Walk u v) :
    (SimpleGraph.addCayley S).Reachable (g + u) (g + v) := by
  induction p with
  | nil => rfl
  | @cons u w v hadj _ ih =>
    refine (SimpleGraph.Adj.reachable ?_).trans ih
    rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet] at hadj ⊢
    simpa [add_sub_add_left_eq_sub] using hadj

/-- Subgroup of `G` consisting of all vertices reachable from `0` in `SimpleGraph.addCayley S`.
-/
def reachableAddSubgroup {G : Type*} [AddCommGroup G] (S : Set G) : AddSubgroup G where
  carrier := {g : G | (SimpleGraph.addCayley S).Reachable 0 g}
  zero_mem' := SimpleGraph.Reachable.refl 0
  add_mem' {a b} ha hb := ha.trans (by
    have hab := walk_add_left a hb.some; rwa [add_zero] at hab)
  neg_mem' {a} ha := by
    have hna := walk_add_left (-a) ha.some
    simp only [add_zero, neg_add_cancel] at hna; exact hna.symm

/-- Definition lemma for `reachableAddSubgroup`. -/
theorem mem_reachableAddSubgroup_iff {G : Type*} [AddCommGroup G] (S : Set G) (g : G) :
    g ∈ reachableAddSubgroup S ↔ (SimpleGraph.addCayley S).Reachable 0 g := by rfl

/-- Any nonzero element of `S` lies in `reachableAddSubgroup S`. -/
theorem mem_reachableAddSubgroup_of_mem {G : Type*} [AddCommGroup G] {S : Set G}
    {s : G} (hs : s ∈ S) (hne : s ≠ 0) : s ∈ reachableAddSubgroup S := by
  refine SimpleGraph.Adj.reachable ?_
  rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet, sub_zero,
    SimpleGraph.mem_addCayleyAdjSet_iff]
  exact ⟨Or.inl hs, hne⟩

/-- If every element of `G` belongs to `reachableAddSubgroup S`, then `SimpleGraph.addCayley S` is
connected. -/
theorem connected_addCayley_of_reachableAddSubgroup_eq_top {G : Type*} [AddCommGroup G]
    {S : Set G} (h : ∀ g : G, g ∈ reachableAddSubgroup S) :
    (SimpleGraph.addCayley S).Connected where
  preconnected u v := ⟨((h u).symm.trans (h v)).some⟩

/-- Pointwise negation stability `∀ g ∈ S, -g ∈ S` implies `-S = S`. -/
theorem neg_set_eq_self_of_mem {G : Type*} [AddCommGroup G] {S : Set G}
    (h : ∀ g ∈ S, -g ∈ S) : -S = S := by
  ext g
  exact ⟨fun hg ↦ by simpa using h (-g) (Set.mem_neg.mp hg),
    fun hg ↦ Set.mem_neg.mpr (by simpa using h g hg)⟩

/-- Any positive natural number `k < N` casts to a nonzero element of `ZMod N`. -/
theorem natCast_zmod_ne_zero {N k : ℕ} (hk_pos : 0 < k) (hk_lt : k < N) :
    (k : ZMod N) ≠ 0 := fun h0 ↦
  hk_pos.ne' (ZMod.val_natCast_of_lt hk_lt ▸ ZMod.val_zero ▸ congrArg ZMod.val h0)

/-- Coprimality of `y.val` with `p` is equivalent to `IsUnit y` in `ZMod (p ^ r)`. -/
theorem coprime_prime_iff_isUnit {p r : ℕ} (hr : 1 ≤ r)
    [NeZero (p ^ r)] (y : ZMod (p ^ r)) :
    y.val.Coprime p ↔ IsUnit y := by
  conv_rhs => rw [← ZMod.natCast_zmod_val y]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < r)]

/-- For a prime `p` and `1 ≤ r`, `y.val.Coprime p ∧ 1 ≤ y.val` is equivalent to `IsUnit y` in
`ZMod (p ^ r)`. -/
theorem coprime_prime_and_one_le_iff_isUnit {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    [NeZero (p ^ r)] (y : ZMod (p ^ r)) :
    (y.val.Coprime p ∧ 1 ≤ y.val) ↔ IsUnit y := by
  rw [← coprime_prime_iff_isUnit hr y]
  refine ⟨fun h ↦ h.1, fun hcop ↦ ⟨hcop, Nat.pos_of_ne_zero fun h0 ↦ ?_⟩⟩
  rw [h0, Nat.coprime_zero_left] at hcop; exact hp.ne_one hcop

/-- Number of units in `ZMod (p ^ r)` equals `p ^ (r - 1) * (p - 1)`. -/
theorem card_filter_isUnit_zmod_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    [NeZero (p ^ r)] :
    (Finset.univ.filter (IsUnit : ZMod (p ^ r) → Prop)).card = p ^ (r - 1) * (p - 1) := by
  classical
  have hbij : (Finset.univ.filter (IsUnit : ZMod (p ^ r) → Prop)).card =
      Fintype.card (ZMod (p ^ r))ˣ := by
    symm
    refine Finset.card_bij (fun (u : (ZMod (p ^ r))ˣ) _ ↦ (u : ZMod (p ^ r)))
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h ↦ Units.ext h) fun y hy ↦ ?_
    obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hy).2; exact ⟨u, Finset.mem_univ _, rfl⟩
  rw [hbij, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]

private lemma zmod2_dichotomy : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

/-- Evaluation `ZMod.stdAddChar z = (-1 : ℂ) ^ z.val` on `ZMod 2`. -/
theorem stdAddChar_zmodTwo (z : ZMod 2) : ZMod.stdAddChar z = (-1 : ℂ) ^ z.val := by
  have h1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := ZMod.stdAddChar_half_period (L := 2) (h := 1) rfl
  rcases zmod2_dichotomy z with rfl | rfl
  · simp
  · rw [h1, show (1 : ZMod 2).val = 1 by decide, pow_one]

/-- If `(-1 : ℂ) ^ u.val = 1` for `u : ZMod 2`, then `u = 0`. -/
theorem eq_zero_of_neg_one_pow_zmod2 {u : ZMod 2} (h : (-1 : ℂ) ^ u.val = 1) : u = 0 := by
  rcases zmod2_dichotomy u with rfl | rfl
  · rfl
  · rw [show (1 : ZMod 2).val = 1 by decide] at h; norm_num at h

/-- If `(-1 : ℂ) ^ u.val = -1` for `u : ZMod 2`, then `u = 1`. -/
theorem eq_one_of_neg_one_pow_zmod2 {u : ZMod 2} (h : (-1 : ℂ) ^ u.val = -1) : u = 1 := by
  rcases zmod2_dichotomy u with rfl | rfl
  · norm_num at h
  · rfl

/-- Evaluation of `ZMod.stdAddCharEquiv` inverse multiplication identity on `ZMod N`. -/
theorem zmod_stdAddCharEquiv_symm_mul {N : ℕ} [NeZero N] (χ : AddChar (ZMod N) ℂ)
    (y : ZMod N) :
    ZMod.stdAddChar ((ZMod.stdAddCharEquiv N).symm χ * y) = χ y := by
  conv_rhs => rw [← (ZMod.stdAddCharEquiv N).apply_symm_apply χ]
  rw [ZMod.stdAddCharEquiv_apply, ZMod.stdAddCharHom_apply, mul_comm]

private lemma cos_and_sin_two_pi_div_ne_zero {M : ℕ} (h0 : M ≠ 0) (h1 : M ≠ 1) (h2 : M ≠ 2)
    (h4 : M ≠ 4) :
    (Complex.cos (2 * Real.pi / (M : ℝ)) : ℂ) ≠ 0 ∧
      Complex.I * (Complex.sin (2 * Real.pi / (M : ℝ)) : ℂ) ≠ 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt_pi : 2 * Real.pi / (M : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hMpos]; have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
    nlinarith [Real.pi_pos]
  have hcos_ne : Real.cos (2 * Real.pi / (M : ℝ)) ≠ 0 := by
    rcases eq_or_ne M 3 with rfl | hne3
    · rw [show (2 * Real.pi / ((3 : ℕ) : ℝ)) = Real.pi - Real.pi / 3 by push_cast; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    · have : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 5 ≤ M by omega)
      refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
      · exact lt_of_lt_of_le (by linarith [Real.pi_pos])
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi / (M : ℝ))
      · rw [div_lt_div_iff₀ hMpos two_pos]; nlinarith [Real.pi_pos]
  have hc : ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) = 2 * Real.pi / (M : ℝ) := by push_cast; rfl
  refine ⟨?_, mul_ne_zero Complex.I_ne_zero ?_⟩
  · rw [← hc, ← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hcos_ne
  · rw [← hc, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi).ne'

/-- Integrality of `SimpleGraph.addCayley S` from modular integer congruences on
`charSet0 a` and `charSet1 a`. -/
theorem isIntegral_of_mod_eig {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Set G} [DecidableRel (SimpleGraph.addCayley S).Adj] {a : G} (h2a : 2 • a = 0)
    {M : ℕ} {c₀ c₁ : ℤ}
    (he0 : ∀ χ ∈ charSet0 a, ∃ k : ℤ, ((c₀ + (M : ℤ) * k : ℤ) : ℝ) =
      SimpleGraph.addCayleyAdjEig S χ)
    (he1 : ∀ χ ∈ charSet1 a, ∃ k : ℤ, ((c₁ + (M : ℤ) * k : ℤ) : ℝ) =
      SimpleGraph.addCayleyAdjEig S χ) :
    (SimpleGraph.addCayley S).IsIntegral := by
  rw [SimpleGraph.isIntegral_addCayley_iff]
  intro χ
  rcases addChar_apply_eq_one_or_neg_one_of_two_nsmul h2a χ with h0 | h1
  · obtain ⟨k, hk⟩ := he0 χ ((mem_charSet0_iff _ χ).mpr h0); exact ⟨_, hk⟩
  · obtain ⟨k, hk⟩ := he1 χ ((mem_charSet1_iff _ χ).mpr h1); exact ⟨_, hk⟩

/-- Proper fractional revival criterion at `t = 2 * π / M` when eigenvalues satisfy
`λ ≡ 1 (mod M)` on `charSet0 a` and `λ ≡ -1 (mod M)` on `charSet1 a` with `M ∉ {0, 1, 2, 4}`. -/
theorem hasProperFractionalRevivalAt_of_mod_eig {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Set G} [DecidableRel (SimpleGraph.addCayley S).Adj]
    {a : G} (ha : addOrderOf a = 2) {M : ℕ} (h0 : M ≠ 0) (h1 : M ≠ 1) (h2 : M ≠ 2) (h4 : M ≠ 4)
    (heig0 : ∀ χ ∈ charSet0 a, ∃ k : ℤ, ((1 + (M : ℤ) * k : ℤ) : ℝ) =
      SimpleGraph.addCayleyAdjEig S χ)
    (heig1 : ∀ χ ∈ charSet1 a, ∃ k : ℤ, ((-1 + (M : ℤ) * k : ℤ) : ℝ) =
      SimpleGraph.addCayleyAdjEig S χ)
    (x : G) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley S)
      (Complex.cos (2 * Real.pi / (M : ℝ)))
      (Complex.I * Complex.sin (2 * Real.pi / (M : ℝ)))
      x (x + a) (2 * Real.pi / (M : ℝ)) := by
  obtain ⟨_, h2a⟩ := addOrderOf_eq_two_iff.mp ha
  have haa : a + a = 0 := by rwa [← two_nsmul]
  have hsub : x - (x + a) = a := by
    calc x - (x + a) = -a := by abel
      _ = -a + (a + a) := by rw [haa, add_zero]
      _ = a := by abel
  obtain ⟨hα, hβ⟩ := cos_and_sin_two_pi_div_ne_zero h0 h1 h2 h4
  have hInt := isIntegral_of_mod_eig h2a heig0 heig1
  rw [hasProperFractionalRevivalAt_addCayley_iff S hα hβ x (x + a) (2 * Real.pi / (M : ℝ)), hsub]
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
  have ht_eq : (2 * (Real.pi : ℂ) / ((M : ℝ) : ℂ)) = ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  have hexp (s k : ℤ) :
      Complex.exp (Complex.I * ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) *
        (((s + (M : ℤ) * k : ℤ) : ℝ) : ℂ)) =
        Complex.exp ((s : ℂ) * (2 * (Real.pi : ℂ) / (M : ℂ)) * Complex.I) := by
    rw [show Complex.I * ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * (((s + (M : ℤ) * k : ℤ) : ℝ) : ℂ) =
        (s : ℂ) * (2 * (Real.pi : ℂ) / (M : ℂ)) * Complex.I +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by rw [← ht_eq]; push_cast; field_simp [hMc],
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨ha, hInt, fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := heig0 χ hχ
    rw [← hk, hexp 1 k, Int.cast_one, one_mul, Complex.exp_mul_I, ht_eq]; push_cast; ring
  · obtain ⟨k, hk⟩ := heig1 χ hχ
    rw [← hk, hexp (-1) k, Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul,
      show -(2 * (Real.pi : ℂ) / (M : ℂ) * Complex.I) =
        (-(2 * (Real.pi : ℂ) / (M : ℂ))) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ht_eq]; push_cast; ring

private lemma neg_of_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (e : G₁ ≃+ G₂) (he : ∀ g, g ∈ S₁ ↔ e g ∈ S₂)
    (hSymm₂ : -S₂ = S₂) : -S₁ = S₁ := by
  ext g
  have h2 : -e g ∈ S₂ ↔ e g ∈ S₂ := by
    have hm : e g ∈ -S₂ ↔ e g ∈ S₂ := by rw [hSymm₂]
    simpa [Set.mem_neg] using hm
  rw [Set.mem_neg, he (-g), map_neg, h2, ← he g]

private lemma zero_notMem_of_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (e : G₁ ≃+ G₂) (he : ∀ g, g ∈ S₁ ↔ e g ∈ S₂)
    (h0₂ : (0 : G₂) ∉ S₂) : (0 : G₁) ∉ S₁ := by
  rw [he, map_zero]; exact h0₂

/-- Graph isomorphism `SimpleGraph.addCayley S₁ ≃g SimpleGraph.addCayley S₂` induced by an
additive equivalence `e : G₁ ≃+ G₂` mapping `S₁` onto a symmetric loopless `S₂`. -/
def addCayleyIso_of_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (e : G₁ ≃+ G₂) (he : ∀ g, g ∈ S₁ ↔ e g ∈ S₂)
    (hSymm₂ : -S₂ = S₂) (h0₂ : (0 : G₂) ∉ S₂) :
    SimpleGraph.addCayley S₁ ≃g SimpleGraph.addCayley S₂ where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
      SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
      SimpleGraph.addCayleyAdjSet_eq_of_neg_eq (neg_of_addEquiv e he hSymm₂)
        (zero_notMem_of_addEquiv e he h0₂),
      SimpleGraph.addCayleyAdjSet_eq_of_neg_eq hSymm₂ h0₂]
    change e v - e u ∈ S₂ ↔ v - u ∈ S₁
    rw [← map_sub e v u]; exact (he (v - u)).symm

/-- Adjacency eigenvalue transport along an additive equivalence `e : G₁ ≃+ G₂` preserving
connection sets. -/
theorem addCayleyAdjEig_of_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [Fintype G₁] [Fintype G₂] {S₁ : Set G₁} {S₂ : Set G₂} (e : G₁ ≃+ G₂)
    (he : ∀ g, g ∈ S₁ ↔ e g ∈ S₂) (hSymm₂ : -S₂ = S₂) (h0₂ : (0 : G₂) ∉ S₂)
    (ψ : AddChar G₂ ℂ) :
    SimpleGraph.addCayleyAdjEig S₁ (AddChar.compAddMonoidHom ψ e.toAddMonoidHom) =
      SimpleGraph.addCayleyAdjEig S₂ ψ := by
  classical
  apply Complex.ofReal_injective
  rw [SimpleGraph.ofReal_addCayleyAdjEig, SimpleGraph.ofReal_addCayleyAdjEig]
  simp_rw [SimpleGraph.addCayleyAdjSet_eq_of_neg_eq (neg_of_addEquiv e he hSymm₂)
      (zero_notMem_of_addEquiv e he h0₂),
    SimpleGraph.addCayleyAdjSet_eq_of_neg_eq hSymm₂ h0₂]
  exact Finset.sum_equiv e.toEquiv (fun s ↦ by simp [he]) (fun s _ ↦ rfl)

/-- Transport of `spectralGcd` along an additive equivalence `e : G₁ ≃+ G₂`. -/
theorem spectralGcd_of_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [Fintype G₁] [Fintype G₂] {S₁ : Set G₁} {S₂ : Set G₂} (e : G₁ ≃+ G₂)
    (he : ∀ g, g ∈ S₁ ↔ e g ∈ S₂) (hSymm₂ : -S₂ = S₂) (h0₂ : (0 : G₂) ∉ S₂) (a : G₁) :
    spectralGcd S₁ a = spectralGcd S₂ (e a) := by
  classical
  let eDual : AddChar G₁ ℂ ≃ AddChar G₂ ℂ :=
    { toFun := fun χ ↦ AddChar.compAddMonoidHom χ e.symm.toAddMonoidHom
      invFun := fun ψ ↦ AddChar.compAddMonoidHom ψ e.toAddMonoidHom
      left_inv := fun χ ↦ by ext g; simp
      right_inv := fun ψ ↦ by ext g; simp }
  have hint (χ : AddChar G₁ ℂ) : intCayleyEig S₁ χ = intCayleyEig S₂ (eDual χ) := by
    rw [intCayleyEig_def, intCayleyEig_def, ← addCayleyAdjEig_of_addEquiv e he hSymm₂ h0₂]
    congr 2; exact (eDual.left_inv χ).symm
  have hdeg : cayleyDeg S₁ = cayleyDeg S₂ := by
    have h0 := hint 0
    rw [intCayleyEig_zero, show eDual 0 = 0 by ext g; simp [eDual], intCayleyEig_zero] at h0
    exact Int.ofNat.inj h0
  rw [spectralGcd_def, spectralGcd_def, spectralGcd0_def, spectralGcd0_def,
    spectralGcd1_def, spectralGcd1_def]
  congr 1
  · refine Nat.dvd_antisymm (Finset.dvd_gcd fun ψ hψ ↦ ?_) (Finset.dvd_gcd fun χ hχ ↦ ?_)
    · have hmem : eDual.symm ψ ∈ charFinset0 a := by
        rw [mem_charFinset0_iff]; simpa [eDual] using (mem_charFinset0_iff _ ψ).mp hψ
      have hd := Finset.gcd_dvd
        (f := fun χ ↦ ((cayleyDeg S₁ : ℤ) - intCayleyEig S₁ χ).natAbs) hmem
      simpa [hdeg, hint] using hd
    · have hmem : eDual χ ∈ charFinset0 (e a) := by
        rw [mem_charFinset0_iff]; simpa [eDual] using (mem_charFinset0_iff _ χ).mp hχ
      have hd := Finset.gcd_dvd
        (f := fun ψ ↦ ((cayleyDeg S₂ : ℤ) - intCayleyEig S₂ ψ).natAbs) hmem
      simpa [hdeg, hint] using hd
  · refine Nat.dvd_antisymm (Finset.dvd_gcd fun p hp ↦ ?_) (Finset.dvd_gcd fun q hq ↦ ?_)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hmem : (eDual.symm p.1, eDual.symm p.2) ∈ charFinset1 a ×ˢ charFinset1 a :=
        Finset.mk_mem_product
          (by rw [mem_charFinset1_iff]; simpa [eDual] using (mem_charFinset1_iff _ _).mp hp1)
          (by rw [mem_charFinset1_iff]; simpa [eDual] using (mem_charFinset1_iff _ _).mp hp2)
      have hd := Finset.gcd_dvd
        (f := fun q ↦ (intCayleyEig S₁ q.1 - intCayleyEig S₁ q.2).natAbs) hmem
      simpa [hint] using hd
    · obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have hmem : (eDual q.1, eDual q.2) ∈ charFinset1 (e a) ×ˢ charFinset1 (e a) :=
        Finset.mk_mem_product
          (by rw [mem_charFinset1_iff]; simpa [eDual] using (mem_charFinset1_iff _ _).mp hq1)
          (by rw [mem_charFinset1_iff]; simpa [eDual] using (mem_charFinset1_iff _ _).mp hq2)
      have hd := Finset.gcd_dvd
        (f := fun p ↦ (intCayleyEig S₂ p.1 - intCayleyEig S₂ p.2).natAbs) hmem
      simpa [hint] using hd

/-- Lower-bound divisibility `M ∣ spectralGcd S a` from modular integer eigenvalue expansions. -/
theorem dvd_spectralGcd_of_mod_eig {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Set G} {a : G} {M : ℕ} {c₀ c₁ kdeg : ℤ}
    (hdeg : (cayleyDeg S : ℤ) = c₀ + (M : ℤ) * kdeg)
    (he0 : ∀ χ ∈ charSet0 a, ∃ k : ℤ, ((c₀ + (M : ℤ) * k : ℤ) : ℝ) =
      SimpleGraph.addCayleyAdjEig S χ)
    (he1 : ∀ χ ∈ charSet1 a, ∃ k : ℤ, ((c₁ + (M : ℤ) * k : ℤ) : ℝ) =
      SimpleGraph.addCayleyAdjEig S χ) :
    M ∣ spectralGcd S a := by
  rw [spectralGcd_def]
  refine Nat.dvd_gcd ?_ ?_
  · rw [spectralGcd0_def]
    refine Finset.dvd_gcd fun χ hχ ↦ ?_
    obtain ⟨k, hk⟩ := he0 χ ((mem_charSet0_iff a χ).mpr ((mem_charFinset0_iff a χ).mp hχ))
    rw [intCayleyEig_eq_of_coe_eq hk, hdeg, ← Int.natCast_dvd]; exact ⟨kdeg - k, by ring⟩
  · rw [spectralGcd1_def]
    refine Finset.dvd_gcd fun q hq ↦ ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    obtain ⟨k₁, hk₁⟩ := he1 q.1 ((mem_charSet1_iff a _).mpr ((mem_charFinset1_iff a _).mp hq1))
    obtain ⟨k₂, hk₂⟩ := he1 q.2 ((mem_charSet1_iff a _).mpr ((mem_charFinset1_iff a _).mp hq2))
    rw [intCayleyEig_eq_of_coe_eq hk₁, intCayleyEig_eq_of_coe_eq hk₂, ← Int.natCast_dvd]
    exact ⟨k₁ - k₂, by ring⟩

/-- Upper-bound divisibility `spectralGcd S a ∣ n` from any witness `χ ∈ charFinset0 a` with
`cayleyDeg S - intCayleyEig S χ = n`. -/
theorem spectralGcd_dvd_deg_sub_of_mem {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Set G} {a : G} {χ : AddChar G ℂ} (hχ : χ ∈ charFinset0 a) {n : ℕ}
    (hn : (cayleyDeg S : ℤ) - intCayleyEig S χ = (n : ℤ)) :
    spectralGcd S a ∣ n := by
  have habs : ((cayleyDeg S : ℤ) - intCayleyEig S χ).natAbs = n := by rw [hn, Int.natAbs_natCast]
  rw [spectralGcd_def, spectralGcd0_def]
  exact dvd_trans (Nat.gcd_dvd_left _ _) (habs ▸ Finset.gcd_dvd hχ)

end CayleyAndCharacterHelpers

end Papers.arxiv_2208_05107
