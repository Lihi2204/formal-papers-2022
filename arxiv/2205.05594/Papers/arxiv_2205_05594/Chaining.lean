module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Maffei, A. W. Roscoe, "Delay Encryption
   by Cubing", arXiv:2205.05594, https://arxiv.org/abs/2205.05594. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2205_05594.SafePrime
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Delay Encryption by Cubing: Chaining Constructions (Section 3)

This module formalizes Section 3 of Ivo Maffei and A. W. Roscoe,
*Delay Encryption by Cubing* (`arXiv:2205.05594`, `main.tex`).

## Main definitions

* `Papers.arxiv_2205_05594.chainedDelay`: iterated interleaved delay `h_p^n` (`main.tex:291`).
* `Papers.arxiv_2205_05594.bonehPerm`: 2D permutation `(x, y) ↦ (y + c₁, x + c₂)`
  (`main.tex:328`).
* `Papers.arxiv_2205_05594.cycleWalk`: cycle-walking first-return map on a subset `M` of a
  finite type (`Figure 3`, `main.tex:342-356`).
* `Papers.arxiv_2205_05594.bothEndsPerm`: Both-Ends FPE bijection (`Figure 4`,
  `main.tex:363-375`).
* `Papers.arxiv_2205_05594.thorpRound`, `swapOrNotRound`, `mixAndCut`: card-shuffling ciphers
  (`Figures 5–7`, `main.tex:410-463`).

## Main results

* `Papers.arxiv_2205_05594.chainedDelay_bijective`: bijectivity of chained delays.
* `Papers.arxiv_2205_05594.exists_poly_eval_eq`: Lagrange polynomial representation of any
  function `ZMod p → ZMod p` (`main.tex:299`).
* `Papers.arxiv_2205_05594.gcd_injective_poly_X_pow_sub_X`: polynomial GCD inversion
  `gcd(f(X) - c, X^p - X) ~ X - f⁻¹(c)` (`main.tex:302`).
* `Papers.arxiv_2205_05594.swapping_neighbors_two_round_poly`,
  `Papers.arxiv_2205_05594.swapping_neighbors_gcd_attack`: 2-round swapping-neighbors
  polynomial identity and GCD attack (`main.tex:323-324`).
* `Papers.arxiv_2205_05594.cycleWalk_bijective`, `bothEndsPerm_bijective`,
  `thorpRound_bijective`, `swapOrNotRound_involutive`, `mixAndCut_bijective`: bijectivity of
  all FPE and oblivious card-shuffling chaining candidates.
-/

public section

namespace Papers.arxiv_2205_05594

open Polynomial

/-! ### Section 3: Chained Delays and Polynomial GCD Inversion (`main.tex:287-305`) -/

/-- Chained delay function `h_p^n(x) = (f_p ∘ g_p(k₁) ∘ ⋯ ∘ f_p ∘ g_p(kₙ))(x)`
(`main.tex:291`), where `f_p(x) = x^3` in `ZMod p`. -/
def chainedDelay {K : Type*} (p : ℕ) (g : K → ZMod p → ZMod p) :
    List K → ZMod p → ZMod p
  | [], x => x
  | k :: ks, x => encryptCube p (g k (chainedDelay p g ks x))

/-- If `p ≠ 7` is a safe prime and each `g k` is bijective, then `chainedDelay p g ks` is a
permutation of `ZMod p` (`main.tex:299`). -/
theorem chainedDelay_bijective {K : Type*} {p : ℕ} (hp : IsSafePrime p) (h7 : p ≠ 7)
    (g : K → ZMod p → ZMod p) (hg : ∀ k, Function.Bijective (g k)) (ks : List K) :
    Function.Bijective (chainedDelay p g ks) := by
  induction ks with
  | nil => exact Function.bijective_id
  | cons k ks ih =>
    have hcomp : chainedDelay p g (k :: ks) =
        encryptCube p ∘ g k ∘ chainedDelay p g ks := rfl
    rw [hcomp]
    exact (cubing_bijective hp h7).comp ((hg k).comp ih)

/-- Every function `ZMod p → ZMod p` (`p` prime) is represented by a polynomial over `ZMod p`
via Lagrange interpolation (`main.tex:299`). -/
theorem exists_poly_eval_eq {p : ℕ} (hp : p.Prime) (f : ZMod p → ZMod p) :
    ∃ P : Polynomial (ZMod p), ∀ x : ZMod p, P.eval x = f x := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Lagrange.interpolate Finset.univ id f, fun x => ?_⟩
  exact Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (Finset.mem_univ x)

private lemma poly_linear_dvd_gcd_iff {p : ℕ} [Fact p.Prime]
    {P Q : Polynomial (ZMod p)} {a : ZMod p} :
    (X - C a) ∣ EuclideanDomain.gcd P Q ↔ P.eval a = 0 ∧ Q.eval a = 0 := by
  constructor
  · intro h
    exact ⟨Polynomial.dvd_iff_isRoot.mp (h.trans (EuclideanDomain.gcd_dvd_left P Q)),
      Polynomial.dvd_iff_isRoot.mp (h.trans (EuclideanDomain.gcd_dvd_right P Q))⟩
  · rintro ⟨hP, hQ⟩
    exact EuclideanDomain.dvd_gcd (Polynomial.dvd_iff_isRoot.mpr hP)
      (Polynomial.dvd_iff_isRoot.mpr hQ)

private lemma X_pow_sub_X_eq_prod {p : ℕ} [Fact p.Prime] :
    (X ^ p - X : Polynomial (ZMod p)) = ∏ a : ZMod p, (X - C a) := by
  have hp : p.Prime := Fact.out
  have hprod_deg : (∏ a : ZMod p, (X - C a)).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
    simp
  have hprod_monic : (∏ a : ZMod p, (X - C a)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)
  have hlhs_monic : (X ^ p - X : Polynomial (ZMod p)).Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast hp.one_lt
  have hlhs_deg : (X ^ p - X : Polynomial (ZMod p)).natDegree = p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp [hp.one_lt]
  have hdvd : (∏ a : ZMod p, (X - C a)) ∣ (X ^ p - X : Polynomial (ZMod p)) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab
    · intro a _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, ZMod.pow_card, sub_self]
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hlhs_monic.ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hq
    rw [hlhs_deg, Polynomial.natDegree_mul hprod_monic.ne_zero hq_ne, hprod_deg] at hdeg
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hlhs_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff,
      one_mul] at hlc
    exact hlc.symm
  have hq1 : q = 1 := by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hcoeff0 : q.coeff 0 = 1 := by
      simpa [Polynomial.leadingCoeff, hq_deg] using hq_lc
    rw [hC, hcoeff0, map_one]
  rw [hq, hq1, mul_one]

/-- Helper: if `G ∣ ∏ a ∈ s, (X - C a)` over a field `K` and `G` has no root in `s \ {m}`,
then `G ∣ X - C m`. -/
private lemma dvd_X_sub_C_of_dvd_prod {K : Type*} [Field K]
    {s : Finset K} {m : K} (hm : m ∈ s) {G : Polynomial K}
    (hdvd : G ∣ ∏ a ∈ s, (X - C a))
    (hroots : ∀ a ∈ s, G.eval a = 0 → a = m) :
    G ∣ X - C m := by
  classical
  have hsplit : (∏ a ∈ s, (X - C a)) = (X - C m) * ∏ a ∈ s.erase m, (X - C a) := by
    rw [Finset.mul_prod_erase s (fun a => X - C a) hm]
  rw [hsplit] at hdvd
  have hcop : IsCoprime G (∏ a ∈ s.erase m, (X - C a)) := by
    refine IsCoprime.prod_right fun a ha => ?_
    have ham : a ≠ m := (Finset.mem_erase.mp ha).1
    have has : a ∈ s := (Finset.mem_erase.mp ha).2
    have hndvd : ¬ (X - C a) ∣ G := by
      intro h
      exact ham (hroots a has (Polynomial.dvd_iff_isRoot.mp h))
    exact ((Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hndvd).symm
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- Polynomial GCD inversion (`main.tex:302`): if `P : Polynomial (ZMod p)` (`p` prime) induces
an injective evaluation map on `ZMod p` and `P.eval m = c`, then
`EuclideanDomain.gcd (P - C c) (X ^ p - X)` is associated to `X - C m`. -/
theorem gcd_injective_poly_X_pow_sub_X {p : ℕ} [Fact p.Prime]
    {P : Polynomial (ZMod p)} (hinj : Function.Injective (fun x => P.eval x))
    (m : ZMod p) :
    Associated (EuclideanDomain.gcd (P - C (P.eval m)) (X ^ p - X)) (X - C m) := by
  apply associated_of_dvd_dvd
  · have hdvd_prod : EuclideanDomain.gcd (P - C (P.eval m)) (X ^ p - X) ∣
        ∏ a : ZMod p, (X - C a) := by
      rw [← X_pow_sub_X_eq_prod]
      exact EuclideanDomain.gcd_dvd_right _ _
    refine dvd_X_sub_C_of_dvd_prod (Finset.mem_univ m) hdvd_prod fun a _ ha => ?_
    have hpa : (P - C (P.eval m)).eval a = 0 := by
      have hd := EuclideanDomain.gcd_dvd_left (P - C (P.eval m)) (X ^ p - X)
      exact Polynomial.dvd_iff_isRoot.mp ((Polynomial.dvd_iff_isRoot.mpr ha).trans hd)
    simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hpa
    exact hinj hpa
  · rw [poly_linear_dvd_gcd_iff]
    simp [ZMod.pow_card]

/-! ### Section 3.1.1: Algebraic Methods (`main.tex:313-331`) -/

/-- Two-round algebraic expansion for the swapping-neighbors map (`main.tex:323-324`):
`(x ^ 3 + 1) ^ 3 - 1 = x ^ 9 + 3 * x ^ 6 + 3 * x ^ 3`. -/
theorem swapping_neighbors_two_round_poly {R : Type*} [CommRing R] (x : R) :
    (x ^ 3 + 1) ^ 3 - 1 = x ^ 9 + 3 * x ^ 6 + 3 * x ^ 3 := by
  ring

/-- Swapping-neighbors polynomial GCD attack (`main.tex:324`): for a safe prime `p ≠ 7`,
setting `c = m ^ 9 + 3 * m ^ 6 + 3 * m ^ 3 ≠ 0`, the polynomial GCD
`gcd(X^9 + 3X^6 + 3X^3 - C c, X^(p-1) - 1)` is associated to `X - C m`. -/
theorem swapping_neighbors_gcd_attack {p : ℕ} [Fact p.Prime] (hp : IsSafePrime p) (h7 : p ≠ 7)
    (m : ZMod p) (hc : m ^ 9 + 3 * m ^ 6 + 3 * m ^ 3 ≠ 0) :
    Associated
      (EuclideanDomain.gcd
        ((X ^ 9 + 3 * X ^ 6 + 3 * X ^ 3 - C (m ^ 9 + 3 * m ^ 6 + 3 * m ^ 3) :
          Polynomial (ZMod p)))
        (X ^ (p - 1) - 1))
      (X - C m) := by
  have hp5 : 5 ≤ p := hp.five_le
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    simp at hc
  set P : Polynomial (ZMod p) := X ^ 9 + 3 * X ^ 6 + 3 * X ^ 3
  have hPeval : ∀ x : ZMod p, P.eval x = (x ^ 3 + 1) ^ 3 - 1 := by
    intro x
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    ring
  have hPinj : Function.Injective (fun x : ZMod p => P.eval x) := by
    intro x y hxy
    dsimp only at hxy
    rw [hPeval, hPeval, sub_left_inj] at hxy
    have hc1 := pow_three_injective hp h7 hxy
    have hc2 : x ^ 3 = y ^ 3 := add_right_cancel hc1
    exact pow_three_injective hp h7 hc2
  have hXpm1_dvd : (X ^ (p - 1) - 1 : Polynomial (ZMod p)) ∣
      ∏ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, (X - C a) := by
    have hmul : X * (X ^ (p - 1) - 1 : Polynomial (ZMod p)) = X ^ p - X := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hprod_eq : (X ^ p - X : Polynomial (ZMod p)) =
        X * ∏ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, (X - C a) := by
      rw [X_pow_sub_X_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      simp
    have hX_ne : (X : Polynomial (ZMod p)) ≠ 0 := Polynomial.X_ne_zero
    have heq : (X ^ (p - 1) - 1 : Polynomial (ZMod p)) =
        ∏ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, (X - C a) :=
      mul_left_cancel₀ hX_ne (hmul.trans hprod_eq)
    rw [heq]
  have hEvalm : P.eval m = m ^ 9 + 3 * m ^ 6 + 3 * m ^ 3 := by
    simp [P]
  apply associated_of_dvd_dvd
  · have hdvd_prod : EuclideanDomain.gcd (P - C (P.eval m)) (X ^ (p - 1) - 1) ∣
        ∏ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, (X - C a) :=
      (EuclideanDomain.gcd_dvd_right _ _).trans hXpm1_dvd
    rw [← hEvalm]
    refine dvd_X_sub_C_of_dvd_prod (Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩)
      hdvd_prod fun a _ ha => ?_
    have hpa : (P - C (P.eval m)).eval a = 0 := by
      have hd := EuclideanDomain.gcd_dvd_left (P - C (P.eval m)) (X ^ (p - 1) - 1)
      exact Polynomial.dvd_iff_isRoot.mp ((Polynomial.dvd_iff_isRoot.mpr ha).trans hd)
    simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hpa
    exact hPinj hpa
  · rw [poly_linear_dvd_gcd_iff]
    refine ⟨by simp [P], ?_⟩
    simp [ZMod.pow_card_sub_one_eq_one hm0]

/-- Boneh et al.'s 2D permutation `g_p(x, y) = (y + c₁, x + c₂)` on `ZMod p × ZMod p`
(`main.tex:328`). -/
def bonehPerm (p : ℕ) (c₁ c₂ : ZMod p) : Equiv.Perm (ZMod p × ZMod p) where
  toFun xy := (xy.2 + c₁, xy.1 + c₂)
  invFun uv := (uv.2 - c₂, uv.1 - c₁)
  left_inv xy := by simp
  right_inv uv := by simp

/-! ### Section 3.1.2: Format Preserving Encryption (`Figures 3–4`, `main.tex:333-376`) -/

/-- Existence of a positive return time into `M` under a permutation `E` of a finite type. -/
private lemma exists_cycleWalk_return {α : Type*} [Finite α]
    (E : Equiv.Perm α) (M : α → Prop) (x : {a // M a}) :
    ∃ k : ℕ, 0 < k ∧ M ((E ^ k) x.1) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  refine ⟨orderOf E, orderOf_pos E, ?_⟩
  rw [pow_orderOf_eq_one]
  exact x.2

/-- First return time `k ≥ 1` of `x ∈ M` under permutation `E` (`Figure 3`, `main.tex:342-356`). -/
noncomputable def cycleWalkSteps {α : Type*} [Finite α]
    (E : Equiv.Perm α) (M : α → Prop) (x : {a // M a}) : ℕ := by
  classical
  exact Nat.find (exists_cycleWalk_return E M x)

/-- Cycle-walking map `m ↦ E^{k(m)}(m)` traversing the cycle of `m` under `E` until returning
to `M` (`Figure 3`, `main.tex:342-356`, with the loop body `c ← E_k(c)`). -/
noncomputable def cycleWalk {α : Type*} [Finite α]
    (E : Equiv.Perm α) (M : α → Prop) (x : {a // M a}) : {a // M a} := by
  classical
  exact ⟨(E ^ cycleWalkSteps E M x) x.1, (Nat.find_spec (exists_cycleWalk_return E M x)).2⟩

private lemma cycleWalk_inv_left {α : Type*} [Finite α]
    (E : Equiv.Perm α) (M : α → Prop) (x : {a // M a}) :
    cycleWalk E⁻¹ M (cycleWalk E M x) = x := by
  classical
  set k := cycleWalkSteps E M x
  have hk_spec : 0 < k ∧ M ((E ^ k) x.1) := by
    simpa [k, cycleWalkSteps] using Nat.find_spec (exists_cycleWalk_return E M x)
  have hk_min : ∀ j < k, ¬ (0 < j ∧ M ((E ^ j) x.1)) := fun j hj => by
    simpa [k, cycleWalkSteps] using Nat.find_min (exists_cycleWalk_return E M x) hj
  have hsteps_inv : cycleWalkSteps E⁻¹ M (cycleWalk E M x) = k := by
    apply le_antisymm
    · unfold cycleWalkSteps
      apply Nat.find_min'
      refine ⟨hk_spec.1, ?_⟩
      change M (((E⁻¹) ^ k) ((E ^ k) x.1))
      rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      exact x.2
    · by_contra hlt
      push Not at hlt
      set j := cycleWalkSteps E⁻¹ M (cycleWalk E M x)
      have hj_raw := Nat.find_spec (exists_cycleWalk_return E⁻¹ M (cycleWalk E M x))
      have hj_spec : 0 < j ∧ M (((E⁻¹) ^ j) ((E ^ k) x.1)) := by
        simpa [j, k, cycleWalkSteps, cycleWalk] using hj_raw
      have hsub : ((E⁻¹) ^ j) ((E ^ k) x.1) = (E ^ (k - j)) x.1 := by
        have hjk : j + (k - j) = k := by omega
        calc ((E⁻¹) ^ j) ((E ^ k) x.1)
            = ((E⁻¹) ^ j) ((E ^ (j + (k - j))) x.1) := by rw [hjk]
          _ = ((E⁻¹) ^ j * (E ^ j * E ^ (k - j))) x.1 := by
              rw [pow_add, ← Equiv.Perm.mul_apply]
          _ = (((E⁻¹) ^ j * E ^ j) * E ^ (k - j)) x.1 := by rw [mul_assoc]
          _ = (E ^ (k - j)) x.1 := by rw [inv_pow, inv_mul_cancel, one_mul]
      rw [hsub] at hj_spec
      exact hk_min (k - j) (by omega) ⟨by omega, hj_spec.2⟩
  apply Subtype.ext
  change ((E⁻¹) ^ cycleWalkSteps E⁻¹ M (cycleWalk E M x)) ((E ^ k) x.1) = x.1
  rw [hsteps_inv, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-- Cycle walking yields a permutation of `M` (`Figure 3`, `main.tex:354-356`). -/
theorem cycleWalk_bijective {α : Type*} [Finite α]
    (E : Equiv.Perm α) (M : α → Prop) :
    Function.Bijective (cycleWalk E M) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨cycleWalk E⁻¹ M, cycleWalk_inv_left E M, ?_⟩
  intro x
  have h := cycleWalk_inv_left E⁻¹ M x
  rwa [inv_inv] at h

/-- Apply a `b`-bit block cipher `E` independently to each full `b`-bit block `[0, q*b)` of an
`l`-bit string, leaving the trailing `r = l % b` bits unchanged. -/
private def prefixBlocksFn {b l : ℕ} (hb : 0 < b) (f : (Fin b → Bool) → (Fin b → Bool))
    (s : Fin l → Bool) (i : Fin l) : Bool :=
  if h : i.val < (l / b) * b then
    f (fun j : Fin b => s ⟨(i.val / b) * b + j.val, by
      have hdiv : i.val / b < l / b := (Nat.div_lt_iff_lt_mul hb).mpr h
      have hmul : (i.val / b + 1) * b ≤ (l / b) * b := Nat.mul_le_mul_right b hdiv
      have hle : (l / b) * b ≤ l := Nat.div_mul_le_self l b
      nlinarith [j.isLt]⟩) ⟨i.val % b, Nat.mod_lt _ hb⟩
  else s i

private lemma prefixBlocksFn_comp {b l : ℕ} (hb : 0 < b)
    (f g : (Fin b → Bool) → (Fin b → Bool)) (hfg : ∀ v, f (g v) = v) (s : Fin l → Bool) :
    prefixBlocksFn hb f (prefixBlocksFn hb g s) = s := by
  funext i
  unfold prefixBlocksFn
  by_cases h : i.val < (l / b) * b
  · simp only [h, ↓reduceDIte]
    have hinner : (fun j : Fin b =>
        if h' : (i.val / b) * b + j.val < (l / b) * b then
          g (fun j' : Fin b => s ⟨(((i.val / b) * b + j.val) / b) * b + j'.val, by
            have hdiv : ((i.val / b) * b + j.val) / b < l / b := (Nat.div_lt_iff_lt_mul hb).mpr h'
            have hmul : (((i.val / b) * b + j.val) / b + 1) * b ≤ (l / b) * b :=
              Nat.mul_le_mul_right b hdiv
            have hle : (l / b) * b ≤ l := Nat.div_mul_le_self l b
            nlinarith [j'.isLt]⟩) ⟨((i.val / b) * b + j.val) % b, Nat.mod_lt _ hb⟩
        else s ⟨(i.val / b) * b + j.val, by
          have hdiv : i.val / b < l / b := (Nat.div_lt_iff_lt_mul hb).mpr h
          have hmul : (i.val / b + 1) * b ≤ (l / b) * b := Nat.mul_le_mul_right b hdiv
          have hle : (l / b) * b ≤ l := Nat.div_mul_le_self l b
          nlinarith [j.isLt]⟩) =
        g (fun j' : Fin b => s ⟨(i.val / b) * b + j'.val, by
          have hdiv : i.val / b < l / b := (Nat.div_lt_iff_lt_mul hb).mpr h
          have hmul : (i.val / b + 1) * b ≤ (l / b) * b := Nat.mul_le_mul_right b hdiv
          have hle : (l / b) * b ≤ l := Nat.div_mul_le_self l b
          nlinarith [j'.isLt]⟩) := by
      funext j
      have hlt : (i.val / b) * b + j.val < (l / b) * b := by
        have hdiv : i.val / b < l / b := (Nat.div_lt_iff_lt_mul hb).mpr h
        have hmul : (i.val / b + 1) * b ≤ (l / b) * b := Nat.mul_le_mul_right b hdiv
        nlinarith [j.isLt]
      simp only [hlt, ↓reduceDIte]
      have hdiv_eq : ((i.val / b) * b + j.val) / b = i.val / b := by
        rw [Nat.mul_comm (i.val / b) b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod_eq : ((i.val / b) * b + j.val) % b = j.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      congr 1
      · funext j'
        congr 1
        exact Fin.ext (by simp [hdiv_eq])
      · exact Fin.ext hmod_eq
    rw [hinner, hfg]
    congr 1
    exact Fin.ext (Nat.div_add_mod' i.val b)
  · simp only [h, ↓reduceDIte]

/-- Prefix-block encryption permutation applying `E` to each full `b`-bit block `[0, (l/b)*b)`. -/
def prefixBlocksPerm {b l : ℕ} (hb : 0 < b) (E : Equiv.Perm (Fin b → Bool)) :
    Equiv.Perm (Fin l → Bool) where
  toFun := prefixBlocksFn hb E
  invFun := prefixBlocksFn hb E.symm
  left_inv := prefixBlocksFn_comp hb E.symm E E.symm_apply_apply
  right_inv := prefixBlocksFn_comp hb E E.symm E.apply_symm_apply

/-- Reversal permutation on `Fin l → Bool`, used to conjugate prefix block encryption into
suffix block encryption. -/
def bitReversePerm (l : ℕ) : Equiv.Perm (Fin l → Bool) where
  toFun s i := s i.rev
  invFun s i := s i.rev
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

/-- Both-Ends FPE (`Figure 4`, `main.tex:363-375`): encrypts full `b`-bit blocks from the front
with `E₁`, then full `b`-bit blocks from the back (leaving the first `l % b` bits fixed) with
`E₂` (via conjugation by bit reversal, which preserves every block boundary). -/
def bothEndsPerm {b l : ℕ} (hb : 0 < b)
    (E₁ E₂ : Equiv.Perm (Fin b → Bool)) : Equiv.Perm (Fin l → Bool) :=
  (prefixBlocksPerm hb E₁).trans
    (((bitReversePerm l).trans (prefixBlocksPerm hb E₂)).trans (bitReversePerm l))

/-- Both-Ends encryption is a bijection on `Fin l → Bool` (`Figure 4`, `main.tex:363-375`). -/
theorem bothEndsPerm_bijective {b l : ℕ} (hb : 0 < b)
    (E₁ E₂ : Equiv.Perm (Fin b → Bool)) :
    Function.Bijective (bothEndsPerm (l := l) hb E₁ E₂) :=
  (bothEndsPerm hb E₁ E₂).bijective

/-! ### Section 3.1.3: Card Shuffling (`Figures 5–7`, `main.tex:396-463`) -/

private def thorpFwd (h : ℕ) (coin : Fin h → Bool) (x : Fin (2 * h)) : Fin (2 * h) :=
  if hx : x.val < h then
    ⟨2 * x.val + (if coin ⟨x.val, hx⟩ then 0 else 1), by split_ifs <;> omega⟩
  else
    ⟨2 * (x.val - h) + (if coin ⟨x.val - h, by omega⟩ then 1 else 0), by split_ifs <;> omega⟩

private def thorpInv (h : ℕ) (coin : Fin h → Bool) (y : Fin (2 * h)) : Fin (2 * h) :=
  if (y.val % 2 == 0) == coin ⟨y.val / 2, by omega⟩ then
    ⟨y.val / 2, by omega⟩
  else
    ⟨y.val / 2 + h, by omega⟩

/-- One round of the Thorp shuffle on an even deck `Fin (2 * h)` (`Figure 5`, `main.tex:411-425`)
controlled by a deterministic coin flip `coin : Fin h → Bool` for each paired card `(x, x + h)`:
cards `x < h` move to `2 * x + (1 - b)` and `x + h` moves to `2 * x + b`. -/
def thorpRound (h : ℕ) (coin : Fin h → Bool) : Equiv.Perm (Fin (2 * h)) where
  toFun := thorpFwd h coin
  invFun := thorpInv h coin
  left_inv x := by
    ext
    unfold thorpInv thorpFwd
    by_cases hx : x.val < h
    · simp only [hx, ↓reduceDIte]
      have hdiv : (2 * x.val + (if coin ⟨x.val, hx⟩ then 0 else 1)) / 2 = x.val := by
        cases coin ⟨x.val, hx⟩ <;> simp; omega
      have hfin : (⟨(2 * x.val + (if coin ⟨x.val, hx⟩ then 0 else 1)) / 2, by
          cases coin ⟨x.val, hx⟩ <;> simp <;> omega⟩ : Fin h) = ⟨x.val, hx⟩ := Fin.ext hdiv
      have hmod : ((2 * x.val + (if coin ⟨x.val, hx⟩ then 0 else 1)) % 2 == 0) =
          coin ⟨x.val, hx⟩ := by
        cases coin ⟨x.val, hx⟩ <;> simp
      have hval : (if (((2 * x.val + (if coin ⟨x.val, hx⟩ then 0 else 1)) % 2 == 0) ==
          coin ⟨(2 * x.val + (if coin ⟨x.val, hx⟩ then 0 else 1)) / 2, by
            cases coin ⟨x.val, hx⟩ <;> simp <;> omega⟩) then
          (⟨(2 * x.val + (if coin ⟨x.val, hx⟩ then 0 else 1)) / 2, by
            cases coin ⟨x.val, hx⟩ <;> simp; omega⟩ : Fin (2 * h))
        else ⟨(2 * x.val + (if coin ⟨x.val, hx⟩ then 0 else 1)) / 2 + h, by
          cases coin ⟨x.val, hx⟩ <;> simp <;> omega⟩).val = x.val := by
        simp only [hfin, hmod, beq_self_eq_true, ↓reduceIte]
        exact hdiv
      exact hval
    · simp only [hx, ↓reduceDIte]
      have hx' : x.val - h < h := by omega
      have hdiv : (2 * (x.val - h) + (if coin ⟨x.val - h, hx'⟩ then 1 else 0)) / 2 =
          x.val - h := by
        cases coin ⟨x.val - h, hx'⟩ <;> simp; omega
      have hfin : (⟨(2 * (x.val - h) + (if coin ⟨x.val - h, hx'⟩ then 1 else 0)) / 2, by
          cases coin ⟨x.val - h, hx'⟩ <;> simp <;> omega⟩ : Fin h) = ⟨x.val - h, hx'⟩ :=
        Fin.ext hdiv
      have hmod : (((2 * (x.val - h) + (if coin ⟨x.val - h, hx'⟩ then 1 else 0)) % 2 == 0) ==
          coin ⟨x.val - h, hx'⟩) = false := by
        cases coin ⟨x.val - h, hx'⟩ <;> simp
      have hval : (if (((2 * (x.val - h) + (if coin ⟨x.val - h, hx'⟩ then 1 else 0)) % 2 == 0) ==
          coin ⟨(2 * (x.val - h) + (if coin ⟨x.val - h, hx'⟩ then 1 else 0)) / 2, by
            cases coin ⟨x.val - h, hx'⟩ <;> simp <;> omega⟩) then
          (⟨(2 * (x.val - h) + (if coin ⟨x.val - h, hx'⟩ then 1 else 0)) / 2, by
            cases coin ⟨x.val - h, hx'⟩ <;> simp <;> omega⟩ : Fin (2 * h))
        else ⟨(2 * (x.val - h) + (if coin ⟨x.val - h, hx'⟩ then 1 else 0)) / 2 + h, by
          cases coin ⟨x.val - h, hx'⟩ <;> simp <;> omega⟩).val = x.val := by
        simp only [hfin, hmod, Bool.false_eq_true, ↓reduceIte]
        omega
      exact hval
  right_inv y := by
    ext
    set p : Fin h := ⟨y.val / 2, by omega⟩
    by_cases hc : ((y.val % 2 == 0) == coin p) = true
    · have hinv : thorpInv h coin y = ⟨y.val / 2, by omega⟩ := by
        simp [thorpInv, p, hc]
      rw [hinv]
      unfold thorpFwd
      simp only [show y.val / 2 < h by omega, ↓reduceDIte]
      have heq : (y.val % 2 == 0) = coin p := beq_iff_eq.mp hc
      cases hb : coin p
      · rw [hb] at heq
        have hodd : y.val % 2 = 1 := by
          have : y.val % 2 ≠ 0 := by simpa using heq
          omega
        simp; omega
      · rw [hb] at heq
        have heven : y.val % 2 = 0 := by simpa using heq
        simp; omega
    · have hinv : thorpInv h coin y = ⟨y.val / 2 + h, by omega⟩ := by
        simp [thorpInv, p, hc]
      rw [hinv]
      unfold thorpFwd
      have hge : ¬ (y.val / 2 + h < h) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel]
      have hne : (y.val % 2 == 0) ≠ coin p := fun h => hc (beq_iff_eq.mpr h)
      cases hb : coin p
      · rw [hb] at hne
        have heven : y.val % 2 = 0 := by
          have : (y.val % 2 == 0) = true := by cases h' : (y.val % 2 == 0) <;> simp_all
          simpa using this
        simp; omega
      · rw [hb] at hne
        have hodd : y.val % 2 = 1 := by
          have : (y.val % 2 == 0) = false := by cases h' : (y.val % 2 == 0) <;> simp_all
          have : y.val % 2 ≠ 0 := by simpa using this
          omega
        simp; omega

/-- One round of the Thorp shuffle is a bijection (`Figure 5`, `main.tex:411-425`). -/
theorem thorpRound_bijective (h : ℕ) (coin : Fin h → Bool) :
    Function.Bijective (thorpRound h coin) :=
  (thorpRound h coin).bijective

/-- One round of the Swap-Or-Not shuffle on `ZMod N` (`Figure 6`, `main.tex:432-445`):
for round key `K : ZMod N` and round function `F : ℕ → Bool` applied to
`max x.val (K - x).val`, swaps `x` with `K - x` iff `F (max x.val (K - x).val) = true`. -/
def swapOrNotRound (N : ℕ) (K : ZMod N) (F : ℕ → Bool) (x : ZMod N) : ZMod N :=
  if F (max x.val (K - x).val) then K - x else x

/-- Every Swap-Or-Not round is an involution (`Figure 6`, `main.tex:427-445`). -/
theorem swapOrNotRound_involutive (N : ℕ) (K : ZMod N) (F : ℕ → Bool) :
    Function.Involutive (swapOrNotRound N K F) := by
  intro x
  unfold swapOrNotRound
  by_cases hf : F (max x.val (K - x).val) = true
  · simp only [hf, ↓reduceIte, sub_sub_cancel, max_comm]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- Every Swap-Or-Not round is a bijection (`Figure 6`, `main.tex:432-445`). -/
theorem swapOrNotRound_bijective (N : ℕ) (K : ZMod N) (F : ℕ → Bool) :
    Function.Bijective (swapOrNotRound N K F) :=
  (swapOrNotRound_involutive N K F).bijective

/-- Auxiliary permutation lifting a permutation of `Fin m` (`m ≤ n`) to `Fin n` by fixing
indices `≥ m`. -/
private def liftHalfPerm {m n : ℕ} (hmn : m ≤ n) (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) where
  toFun x :=
    if h : x.val < m then ⟨(p ⟨x.val, h⟩).val, (p ⟨x.val, h⟩).isLt.trans_le hmn⟩ else x
  invFun x :=
    if h : x.val < m then ⟨(p.symm ⟨x.val, h⟩).val, (p.symm ⟨x.val, h⟩).isLt.trans_le hmn⟩ else x
  left_inv x := by
    ext
    by_cases h : x.val < m
    · simp only [h, ↓reduceDIte, (p ⟨x.val, h⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
  right_inv x := by
    ext
    by_cases h : x.val < m
    · simp only [h, ↓reduceDIte, (p.symm ⟨x.val, h⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte]

/-- Mix-And-Cut recursive shuffle (`Figure 7`, `main.tex:452-463`): given a base shuffle family
`base : (n : ℕ) → Equiv.Perm (Fin n)`, applies `base N` and recursively shuffles the lower
half `Fin (N / 2)` whenever the intermediate position is `< N / 2`. -/
def mixAndCut (base : (n : ℕ) → Equiv.Perm (Fin n)) : (N : ℕ) → Equiv.Perm (Fin N)
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | N + 2 =>
    (base (N + 2)).trans (liftHalfPerm (Nat.div_le_self (N + 2) 2) (mixAndCut base ((N + 2) / 2)))
termination_by N => N

/-- Mix-And-Cut is a bijection on `Fin N` (`Figure 7`, `main.tex:452-463`). -/
theorem mixAndCut_bijective (base : (n : ℕ) → Equiv.Perm (Fin n)) (N : ℕ) :
    Function.Bijective (mixAndCut base N) :=
  (mixAndCut base N).bijective

end Papers.arxiv_2205_05594
