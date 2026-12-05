module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio A. Agustín-Aquino, "Wang-Sun
   Formula in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$", arXiv:2207.14495 (2022-07-29),
   https://arxiv.org/abs/2207.14495 (published in Integers 23 (2023), Paper No. A37;
   DOI: https://doi.org/10.5281/zenodo.7997988). Original paper copyright (c) 2022-2023
   Octavio A. Agustín-Aquino, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2207_14495.WangSunQ

import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Wang–Sun Sums for All Affine Derangements $\Delta_k$

Structural reduction of the Wang–Sun signed sum over all affine derangements
$\Delta_k \subseteq \overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$ (Section 3 of
Octavio A. Agustín-Aquino, *Wang-Sun Formula in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$*,
`arXiv:2207.14495`, 2022-07-29; compiled source `sun_sums.tex`),
together with the Cayley-root Newton power-sum formula for the even-order cotangent sums
$T(s) = \sum_{\substack{1 \le r < s \\ r \ne s/2}} (-1)^r
\bigl(\frac{1 + \omega^r}{1 - \omega^r}\bigr)^s$.

## Main declarations

- `Papers.arxiv_2207_14495.sign_toPerm_affineElem`: permutation-sign homomorphism
  $\mathrm{sign}(e^u . v) = (-1)^{u.\mathrm{val}} \, \mathrm{sign}(e^0 . v)$ on
  $\mathbb{Z}/2k\mathbb{Z}$.
- `Papers.arxiv_2207_14495.wangSunTerm_eq_pow_of_affineElem`: closed coset-product evaluation
  of `wangSunTerm k ζ (affineElem u v)` in terms of $s = \sigma(v)$ and $m = 2k / s$.
- `Papers.arxiv_2207_14495.cotPowerSum`: the even-order cotangent power sum $T(s)$ attached to
  a primitive $s$-th root of unity.
- `Papers.arxiv_2207_14495.wangSunSumDelta_eq_sum_units`: exact decomposition of
  `wangSunSumDelta k ζ` as a sum over linear parts $v \in (\mathbb{Z}/2k\mathbb{Z})^\times$
  involving `cotPowerSum`.
- `Papers.arxiv_2207_14495.newtonPowerSum`: recursive rational Newton power-sum evaluator for
  any monic polynomial's elementary symmetric sequence.
- `Papers.arxiv_2207_14495.cotPowerSum_eq_rat` and
  `Papers.arxiv_2207_14495.wangSunSumDelta_eq_rat`: exact rational evaluation of
  `cotPowerSum (2 * h) ω` and `wangSunSumDelta k ζ` in any characteristic-zero field `K` via
  Newton's identities on the Cayley-root polynomials of degree $\lfloor (h-1)/2 \rfloor$ and
  $\lfloor h/2 \rfloor$, proving in particular that `wangSunSumDelta k ζ` is a rational number
  independent of the choice of primitive $2k$-th root of unity $\zeta$.

## Source correspondence

- `sun_sums.tex`, Section 3: structural reduction
  supporting the exact verification of Table 2 in
  `Papers.arxiv_2207_14495.Computations`.
-/

public section

namespace Papers.arxiv_2207_14495

open TauCeti

section PermutationSign

/-- Translation by `1` in `ZMod (2 * k)` is a single `2 * k`-cycle, hence has permutation sign
`-1` (since `2 * k` is even). -/
private lemma sign_toPerm_affineElem_one_one (k : ℕ) [NeZero k] :
    Equiv.Perm.sign
        (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k))
          (affineElem (1 : ZMod (2 * k)) 1)) = -1 := by
  set σ : Equiv.Perm (ZMod (2 * k)) :=
    MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k))
      (affineElem (1 : ZMod (2 * k)) 1)
  have hσ_apply : ∀ x : ZMod (2 * k), σ x = x + 1 := fun x ↦ by
    change affineElem (1 : ZMod (2 * k)) 1 • x = x + 1
    rw [affineElem_smul, Units.val_one, one_mul]
  have hconj : σ = (ZMod.finEquiv (2 * k)).toEquiv.permCongr (finRotate (2 * k)) := by
    ext x
    simp only [Equiv.permCongr_apply]
    rw [hσ_apply]
    change x + 1 =
      (ZMod.finEquiv (2 * k)) (finRotate (2 * k) ((ZMod.finEquiv (2 * k)).symm x))
    rw [finRotate_apply, map_add, map_one, RingEquiv.apply_symm_apply]
  rw [hconj, Equiv.Perm.sign_permCongr, sign_finRotate]
  have hodd : Odd (2 * k - 1) := by
    have hkpos : 0 < k := Nat.pos_of_ne_zero NeZero.out
    exact ⟨k - 1, by omega⟩
  exact hodd.neg_one_pow

/-- Every translation `e^u . 1` in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$ has permutation
sign `(-1) ^ u.val`. -/
theorem sign_toPerm_affineElem_one {k : ℕ} [NeZero k] (u : ZMod (2 * k)) :
    Equiv.Perm.sign
        (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k))
          (affineElem u 1)) = (-1 : ℤˣ) ^ u.val := by
  have hpow : affineElem u (1 : (ZMod (2 * k))ˣ) =
      (affineElem (1 : ZMod (2 * k)) 1) ^ u.val := by
    have hnat : ∀ m : ℕ, (affineElem (1 : ZMod (2 * k)) 1) ^ m =
        affineElem (m : ZMod (2 * k)) 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, affineElem_mul, Units.val_one, one_mul, mul_one, Nat.cast_succ]
    rw [hnat, ZMod.natCast_zmod_val]
  rw [hpow, map_pow, map_pow, sign_toPerm_affineElem_one_one]

/-- Homomorphism decomposition of the permutation sign of an affine map `e^u . v` on
`ZMod (2 * k)`: `sign(e^u . v) = (-1) ^ u.val * sign(e^0 . v)`. -/
theorem sign_toPerm_affineElem {k : ℕ} [NeZero k] (u : ZMod (2 * k)) (v : (ZMod (2 * k))ˣ) :
    Equiv.Perm.sign
        (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) (affineElem u v)) =
      (-1 : ℤˣ) ^ u.val *
        Equiv.Perm.sign
          (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) (affineElem 0 v)) := by
  have hmul : affineElem u v = affineElem u 1 * affineElem 0 v := by
    rw [affineElem_mul, Units.val_one, one_mul, add_zero, one_mul]
  rw [hmul, map_mul, map_mul, sign_toPerm_affineElem_one]

end PermutationSign

section CosetProductFormula

/-- Product identity over a primitive `m`-th root of unity `ω`:
`∏ t ∈ Finset.range m, (1 - a * ω ^ t) = 1 - a ^ m`. -/
private lemma prod_one_sub_mul_pow {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) {ω : K}
    (hω : IsPrimitiveRoot ω m) (a : K) :
    ∏ t ∈ Finset.range m, (1 - a * ω ^ t) = 1 - a ^ m := by
  by_cases ha : a = 0
  · subst ha
    simp [hm.ne']
  · have hpoly : (Polynomial.X ^ m - 1 : Polynomial K) =
        ∏ t ∈ Finset.range m, (Polynomial.X - Polynomial.C (ω ^ t)) := by
      rw [Polynomial.X_pow_sub_one_eq_prod hm hω]
      symm
      refine Finset.prod_bij (fun t _ ↦ ω ^ t) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro t _
        rw [Polynomial.mem_nthRootsFinset hm, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      · intro t₁ ht₁ t₂ ht₂ heq
        exact hω.injOn_pow ht₁ ht₂ heq
      · intro z hz
        rw [Polynomial.mem_nthRootsFinset hm] at hz
        let _ : NeZero m := ⟨hm.ne'⟩
        obtain ⟨t, ht, rfl⟩ := hω.eq_pow_of_pow_eq_one hz
        exact ⟨t, Finset.mem_range.mpr ht, rfl⟩
    have heval := congrArg (Polynomial.eval a⁻¹) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    have hmul : a ^ m * (a⁻¹ ^ m - 1) = 1 - a ^ m := by
      rw [mul_sub, ← mul_pow, mul_inv_cancel₀ ha, one_pow, mul_one]
    rw [← hmul, heval]
    have hapow : a ^ m = ∏ _t ∈ Finset.range m, a := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hapow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [mul_sub, mul_inv_cancel₀ ha]

/-- For a primitive `m`-th root of unity `ω` in a field `K` and any `a : K`,
`∏ t ∈ Finset.range m, (1 + a * ω ^ t) / (1 - a * ω ^ t) = (1 - (-a) ^ m) / (1 - a ^ m)`. -/
private lemma prod_one_add_div_one_sub_mul_pow {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) {ω : K}
    (hω : IsPrimitiveRoot ω m) (a : K) :
    (∏ t ∈ Finset.range m, (1 + a * ω ^ t) / (1 - a * ω ^ t)) =
      (1 - (-a) ^ m) / (1 - a ^ m) := by
  rw [Finset.prod_div_distrib]
  have hnum : (∏ t ∈ Finset.range m, (1 + a * ω ^ t)) = 1 - (-a) ^ m := by
    have h := prod_one_sub_mul_pow hm hω (-a)
    simpa only [neg_mul, sub_neg_eq_add] using h
  rw [hnum, prod_one_sub_mul_pow hm hω a]

/-- Helper: for any `v : (ZMod n)ˣ` (`n > 0`), the map `j ↦ ((1 - v) * j)` hits every multiple of
`s = gcd (v - 1).val n` in `ZMod n` with exact multiplicity `s`. -/
private lemma prod_zmod_affine_diff {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (v : (ZMod n)ˣ) (u : ZMod n) (f : ZMod n → K) :
    let s := Nat.gcd ((v : ZMod n) - 1).val n
    let m := n / s
    (∏ j : ZMod n, f ((1 - (v : ZMod n)) * j - u)) =
      (∏ t ∈ Finset.range m, f (((s * t : ℕ) : ZMod n) - u)) ^ s := by
  intro s m
  have hn_pos : 0 < n := Nat.pos_of_ne_zero NeZero.out
  have hs_dvd : s ∣ n := Nat.gcd_dvd_right _ _
  have hs_pos : 0 < s := Nat.gcd_pos_of_pos_right _ hn_pos
  have hsm : s * m = n := Nat.mul_div_cancel' hs_dvd
  have hfib : ∀ t : Fin m,
      ((Finset.univ : Finset (ZMod n)).filter
        fun j ↦ (1 - (v : ZMod n)) * j = ((s * t.val : ℕ) : ZMod n)).card = s := by
    intro t
    have heq_set :
        ((Finset.univ : Finset (ZMod n)).filter
          fun j ↦ (1 - (v : ZMod n)) * j = ((s * t.val : ℕ) : ZMod n)).card =
          Nat.card {j : ZMod n // ((v : ZMod n) - 1) * j = -((s * t.val : ℕ) : ZMod n)} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine congrArg Finset.card ?_
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro hj
      · calc
          ((v : ZMod n) - 1) * j = -((1 - (v : ZMod n)) * j) := by ring
          _ = -((s * t.val : ℕ) : ZMod n) := by rw [hj]
      · calc
          (1 - (v : ZMod n)) * j = -(((v : ZMod n) - 1) * j) := by ring
          _ = -(-((s * t.val : ℕ) : ZMod n)) := by rw [hj]
          _ = ((s * t.val : ℕ) : ZMod n) := neg_neg _
    rw [heq_set, ZMod.natCard_mul_eq hn_pos]
    have hdvd_neg : s ∣ (-((s * t.val : ℕ) : ZMod n)).val := by
      rw [← Int.natCast_dvd_natCast]
      have hdiff : (n : ℤ) ∣ (((-((s * t.val : ℕ) : ZMod n)).val : ℤ) - (-(s * t.val : ℤ))) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      have hs_diff : (s : ℤ) ∣ (((-((s * t.val : ℕ) : ZMod n)).val : ℤ) - (-(s * t.val : ℤ))) :=
        (Int.natCast_dvd_natCast.mpr hs_dvd).trans hdiff
      have hs_rhs : (s : ℤ) ∣ -(s * t.val : ℤ) := ⟨-(t.val : ℤ), by ring⟩
      have := dvd_add hs_diff hs_rhs
      simpa only [sub_add_cancel] using this
    exact ite_eq_left hdvd_neg
  have hmem : ∀ j : ZMod n, ∃ t : Fin m, (1 - (v : ZMod n)) * j = ((s * t.val : ℕ) : ZMod n) := by
    intro j
    have hdvd : s ∣ ((1 - (v : ZMod n)) * j).val := by
      have heq_mul : ((v : ZMod n) - 1) * (-j) = (1 - (v : ZMod n)) * j := by ring
      exact (ZMod.exists_mul_eq_iff hn_pos ((v : ZMod n) - 1) ((1 - (v : ZMod n)) * j)).mp
        ⟨-j, heq_mul⟩
    obtain ⟨t, ht⟩ := hdvd
    have ht_lt : t < m := by
      have hlt : ((1 - (v : ZMod n)) * j).val < n := ZMod.val_lt _
      rw [ht, ← hsm] at hlt
      exact (Nat.mul_lt_mul_left hs_pos).mp hlt
    refine ⟨⟨t, ht_lt⟩, ?_⟩
    rw [← ht, ZMod.natCast_zmod_val]
  have huniq : ∀ j : ZMod n, ∀ t₁ t₂ : Fin m,
      (1 - (v : ZMod n)) * j = ((s * t₁.val : ℕ) : ZMod n) →
      (1 - (v : ZMod n)) * j = ((s * t₂.val : ℕ) : ZMod n) → t₁ = t₂ := by
    intro j t₁ t₂ h₁ h₂
    have heq : ((s * t₁.val : ℕ) : ZMod n) = ((s * t₂.val : ℕ) : ZMod n) := h₁.symm.trans h₂
    have hlt₁ : s * t₁.val < n := by rw [← hsm]; exact (Nat.mul_lt_mul_left hs_pos).mpr t₁.isLt
    have hlt₂ : s * t₂.val < n := by rw [← hsm]; exact (Nat.mul_lt_mul_left hs_pos).mpr t₂.isLt
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Fin.ext (Nat.mul_left_cancel hs_pos hval)
  have hpart : (Finset.univ : Finset (ZMod n)) =
      (Finset.univ : Finset (Fin m)).biUnion fun t ↦
        (Finset.univ : Finset (ZMod n)).filter
          fun j ↦ (1 - (v : ZMod n)) * j = ((s * t.val : ℕ) : ZMod n) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact hmem j
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun t ↦ (Finset.univ : Finset (ZMod n)).filter
        fun j ↦ (1 - (v : ZMod n)) * j = ((s * t.val : ℕ) : ZMod n)) := by
    intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_filter] at hj₁ hj₂
    exact hne (huniq j t₁ t₂ hj₁.2 hj₂.2)
  conv_lhs => rw [hpart]
  rw [Finset.prod_biUnion hdisj]
  have hterm : ∀ t : Fin m,
      (∏ j ∈ (Finset.univ : Finset (ZMod n)).filter
          (fun j ↦ (1 - (v : ZMod n)) * j = ((s * t.val : ℕ) : ZMod n)),
        f ((1 - (v : ZMod n)) * j - u)) =
      f (((s * t.val : ℕ) : ZMod n) - u) ^ s := by
    intro t
    have hconst : ∀ j ∈ (Finset.univ : Finset (ZMod n)).filter
        (fun j ↦ (1 - (v : ZMod n)) * j = ((s * t.val : ℕ) : ZMod n)),
        f ((1 - (v : ZMod n)) * j - u) = f (((s * t.val : ℕ) : ZMod n) - u) := by
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfib t]
  rw [Finset.prod_congr rfl fun t _ ↦ hterm t, Finset.prod_pow,
    Fin.prod_univ_eq_prod_range (fun t ↦ f (((s * t : ℕ) : ZMod n) - u)) m]

/-- Closed coset-product formula for any affine map `e^u . v` in
$\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$: letting $s = \sigma(v)$ and $m = 2k / s$,
`wangSunTerm k ζ (affineElem u v)` equals
`((1 - (-1) ^ m * (ζ ^ (-u).val) ^ m) / (1 - (ζ ^ (-u).val) ^ m)) ^ s`. -/
theorem wangSunTerm_eq_pow_of_affineElem {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) (u : ZMod (2 * k)) (v : (ZMod (2 * k))ˣ) :
    let s := sigmaParam k v
    let m := 2 * k / s
    wangSunTerm k ζ (affineElem u v) =
      ((1 - (-1 : K) ^ m * (ζ ^ (-u).val) ^ m) / (1 - (ζ ^ (-u).val) ^ m)) ^ s := by
  intro s m
  have hs_dvd : s ∣ 2 * k := sigmaParam_dvd k v
  have hs_pos : 0 < s := sigmaParam_pos k v
  have hsm : s * m = 2 * k := Nat.mul_div_cancel' hs_dvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, mul_zero] at hsm; exact NeZero.ne (2 * k) hsm.symm
  have h2k_pos : 0 < 2 * k := Nat.pos_of_ne_zero NeZero.out
  have hω : IsPrimitiveRoot (ζ ^ s) m := hζ.pow h2k_pos hsm.symm
  rw [wangSunTerm_def]
  have hrew : (∏ j : ZMod (2 * k),
        (1 + ζ ^ (j - affineElem u v • j).val) / (1 - ζ ^ (j - affineElem u v • j).val)) =
      ∏ j : ZMod (2 * k),
        (1 + ζ ^ (((1 - (v : ZMod (2 * k))) * j - u).val)) /
          (1 - ζ ^ (((1 - (v : ZMod (2 * k))) * j - u).val)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdiff : j - affineElem u v • j = (1 - (v : ZMod (2 * k))) * j - u := by
      rw [affineElem_smul]; ring
    rw [hdiff]
  rw [hrew, prod_zmod_affine_diff v u (fun z ↦ (1 + ζ ^ z.val) / (1 - ζ ^ z.val))]
  have hinner :
      (∏ t ∈ Finset.range m,
          (1 + ζ ^ ((((s * t : ℕ) : ZMod (2 * k)) - u).val)) /
            (1 - ζ ^ ((((s * t : ℕ) : ZMod (2 * k)) - u).val))) =
        ∏ t ∈ Finset.range m,
          (1 + ζ ^ (-u).val * (ζ ^ s) ^ t) / (1 - ζ ^ (-u).val * (ζ ^ s) ^ t) := by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hpow : ζ ^ ((((s * t : ℕ) : ZMod (2 * k)) - u).val) = ζ ^ (-u).val * (ζ ^ s) ^ t := by
      have hmod :
          ((((((s * t : ℕ) : ZMod (2 * k)) - u).val : ℤ) -
              (((-u).val : ℤ) + (s * t : ℤ)) : ℤ) : ZMod (2 * k)) = 0 := by
        rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_mul,
          Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          Nat.cast_mul]
        ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
      obtain ⟨q, hq⟩ := hmod
      have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne (2 * k))
      have heq : ((((s * t : ℕ) : ZMod (2 * k)) - u).val : ℤ) =
          (((-u).val : ℤ) + (s * t : ℤ)) + (2 * k : ℕ) * q := by linarith
      have hzq : ζ ^ (((2 * k : ℕ) : ℤ) * q) = 1 := by
        rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
      have hst : ζ ^ ((s : ℤ) * (t : ℤ)) = (ζ ^ s) ^ t := by
        rw [← Nat.cast_mul, zpow_natCast, pow_mul]
      rw [← zpow_natCast, heq, zpow_add₀ hζ0, zpow_add₀ hζ0, hzq, mul_one, zpow_natCast, hst]
    rw [hpow]
  have hs_eq : Nat.gcd ((v : ZMod (2 * k)) - 1).val (2 * k) = s := (sigmaParam_def k v).symm
  rw [hs_eq]
  change (∏ t ∈ Finset.range m,
      (1 + ζ ^ ((((s * t : ℕ) : ZMod (2 * k)) - u).val)) /
        (1 - ζ ^ ((((s * t : ℕ) : ZMod (2 * k)) - u).val))) ^ s = _
  rw [hinner, prod_one_add_div_one_sub_mul_pow hm_pos hω (ζ ^ (-u).val),
    neg_eq_neg_one_mul, mul_pow]

/-- Even-order cotangent power sum attached to a primitive `s`-th root of unity `ω`:
$T(s, \omega) = \sum_{\substack{1 \le r < s \\ r \ne s/2}} (-1)^r
\bigl(\frac{1 + \omega^r}{1 - \omega^r}\bigr)^s$. -/
def cotPowerSum {K : Type*} [Field K] (s : ℕ) (ω : K) : K :=
  ∑ r ∈ (Finset.Ioo 0 s).filter (fun r ↦ r ≠ s / 2),
    (-1 : K) ^ r * ((1 + ω ^ r) / (1 - ω ^ r)) ^ s

/-- Definitional unfolding of `cotPowerSum`. -/
theorem cotPowerSum_def {K : Type*} [Field K] (s : ℕ) (ω : K) :
    cotPowerSum s ω =
      ∑ r ∈ (Finset.Ioo 0 s).filter (fun r ↦ r ≠ s / 2),
        (-1 : K) ^ r * ((1 + ω ^ r) / (1 - ω ^ r)) ^ s := (rfl)

/-- For fixed `v : (ZMod (2 * k))ˣ` with `s = sigmaParam k v` and `m = 2 * k / s`, the signed sum
of `wangSunTerm k ζ (affineElem u v)` over all `u : ZMod (2 * k)` with `¬ s ∣ u.val` equals
`-m` when `m` is even, and `m * cotPowerSum s (ζ ^ m)` when `m` is odd. -/
theorem sum_u_wangSunTerm_affineElem {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) (v : (ZMod (2 * k))ˣ) :
    let s := sigmaParam k v
    let m := 2 * k / s
    (∑ u ∈ (Finset.univ : Finset (ZMod (2 * k))).filter (fun u ↦ ¬ s ∣ u.val),
        ((-1 : K) ^ u.val) * wangSunTerm k ζ (affineElem u v)) =
      if Even m then -(m : K) else (m : K) * cotPowerSum s (ζ ^ m) := by
  intro s m
  have hs_dvd : s ∣ 2 * k := sigmaParam_dvd k v
  have hs_pos : 0 < s := sigmaParam_pos k v
  have h2_dvd_s : 2 ∣ s := two_dvd_sigmaParam k v
  have hsm : s * m = 2 * k := Nat.mul_div_cancel' hs_dvd
  have h2k_pos : 0 < 2 * k := Nat.pos_of_ne_zero NeZero.out
  have hω : IsPrimitiveRoot (ζ ^ m) s := hζ.pow h2k_pos (hsm.symm.trans (mul_comm s m))
  -- First, replace `u` by `-u` in the sum (preserving `(-1)^u.val` and `¬ s ∣ u.val`).
  have hneg_sum :
      (∑ u ∈ (Finset.univ : Finset (ZMod (2 * k))).filter (fun u ↦ ¬ s ∣ u.val),
          ((-1 : K) ^ u.val) * wangSunTerm k ζ (affineElem u v)) =
        ∑ u ∈ (Finset.univ : Finset (ZMod (2 * k))).filter (fun u ↦ ¬ s ∣ u.val),
          ((-1 : K) ^ u.val) *
            ((1 - (-1 : K) ^ m * (ζ ^ m) ^ u.val) / (1 - (ζ ^ m) ^ u.val)) ^ s := by
    refine Finset.sum_equiv (Equiv.neg (ZMod (2 * k))) ?_ ?_
    · intro u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.neg_apply]
      have hiff : s ∣ u.val ↔ s ∣ (-u).val := by
        have hdiff : ((2 * k : ℕ) : ℤ) ∣ (((-u).val : ℤ) + (u.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
        have hs_diff : (s : ℤ) ∣ (((-u).val : ℤ) + (u.val : ℤ)) :=
          (Int.natCast_dvd_natCast.mpr hs_dvd).trans hdiff
        constructor <;> intro h
        · have h1 := dvd_sub hs_diff (Int.natCast_dvd_natCast.mpr h)
          rw [add_sub_cancel_right] at h1
          exact Int.natCast_dvd_natCast.mp h1
        · have h1 := dvd_sub hs_diff (Int.natCast_dvd_natCast.mpr h)
          rw [add_sub_cancel_left] at h1
          exact Int.natCast_dvd_natCast.mp h1
      exact not_congr hiff
    · intro u _
      simp only [Equiv.neg_apply]
      rw [wangSunTerm_eq_pow_of_affineElem hζ u v, ← pow_mul, mul_comm (-u).val m, pow_mul]
      have hpar : (-1 : K) ^ u.val = (-1 : K) ^ (-u).val := by
        have h2_sum : 2 ∣ u.val + (-u).val := by
          have h2k : 2 * k ∣ u.val + (-u).val := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val,
              ZMod.natCast_zmod_val, add_neg_cancel]
          exact (dvd_mul_right 2 k).trans h2k
        obtain ⟨t, ht⟩ := h2_sum
        have h1 : (-1 : K) ^ (u.val + (-u).val) = 1 := by
          rw [ht, pow_mul, neg_one_sq, one_pow]
        rw [pow_add] at h1
        have h2 := congrArg (· * (-1 : K) ^ (-u).val) h1
        rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at h2
        exact h2
      rw [hpar]
  rw [hneg_sum]
  -- Now reindex `u : ZMod (2 * k)` via `(q, r) ∈ range m × Ioo 0 s` with `u = q * s + r`.
  have hbi :
      (∑ u ∈ (Finset.univ : Finset (ZMod (2 * k))).filter (fun u ↦ ¬ s ∣ u.val),
          ((-1 : K) ^ u.val) *
            ((1 - (-1 : K) ^ m * (ζ ^ m) ^ u.val) / (1 - (ζ ^ m) ^ u.val)) ^ s) =
        ∑ q ∈ Finset.range m, ∑ r ∈ Finset.Ioo 0 s,
          ((-1 : K) ^ r) *
            ((1 - (-1 : K) ^ m * (ζ ^ m) ^ r) / (1 - (ζ ^ m) ^ r)) ^ s := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ ↦ ((p.1 * s + p.2 : ℕ) : ZMod (2 * k))) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ioo] at hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : p.1 * s + p.2 < 2 * k := by
        calc
          p.1 * s + p.2 < p.1 * s + s := Nat.add_lt_add_left hp.2.2 _
          _ = (p.1 + 1) * s := by ring
          _ ≤ m * s := Nat.mul_le_mul_right s hp.1
          _ = 2 * k := by rw [mul_comm, hsm]
      rw [ZMod.val_natCast_of_lt hlt]
      intro hdvd
      have hdvd_r : s ∣ p.2 := (Nat.dvd_add_right (dvd_mul_left s p.1)).mp hdvd
      exact Nat.not_dvd_of_pos_of_lt hp.2.1 hp.2.2 hdvd_r
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ioo] at hp₁ hp₂
      have hlt₁ : p₁.1 * s + p₁.2 < 2 * k := by
        calc
          p₁.1 * s + p₁.2 < (p₁.1 + 1) * s := by nlinarith
          _ ≤ m * s := Nat.mul_le_mul_right s hp₁.1
          _ = 2 * k := by rw [mul_comm, hsm]
      have hlt₂ : p₂.1 * s + p₂.2 < 2 * k := by
        calc
          p₂.1 * s + p₂.2 < (p₂.1 + 1) * s := by nlinarith
          _ ≤ m * s := Nat.mul_le_mul_right s hp₂.1
          _ = 2 * k := by rw [mul_comm, hsm]
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      have hmod := congrArg (· % s) hval
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp₁.2.2,
        Nat.mod_eq_of_lt hp₂.2.2] at hmod
      have hdiv := congrArg (· / s) hval
      rw [mul_comm p₁.1 s, mul_comm p₂.1 s, Nat.mul_add_div hs_pos, Nat.mul_add_div hs_pos,
        Nat.div_eq_of_lt hp₁.2.2, Nat.div_eq_of_lt hp₂.2.2, add_zero, add_zero] at hdiv
      exact Prod.ext hdiv hmod
    · intro u hu
      rw [Finset.mem_filter] at hu
      have hq_lt : u.val / s < m := by
        rw [Nat.div_lt_iff_lt_mul hs_pos]
        calc
          u.val < 2 * k := ZMod.val_lt u
          _ = m * s := hsm.symm.trans (mul_comm s m)
      have hr_pos : 0 < u.val % s := Nat.pos_of_ne_zero fun h0 ↦ hu.2 (Nat.dvd_of_mod_eq_zero h0)
      have hr_lt : u.val % s < s := Nat.mod_lt _ hs_pos
      refine ⟨(u.val / s, u.val % s), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hq_lt, Finset.mem_Ioo.mpr ⟨hr_pos, hr_lt⟩⟩, ?_⟩
      have hdiv_mod : u.val / s * s + u.val % s = u.val := by
        rw [mul_comm]; exact Nat.div_add_mod u.val s
      rw [hdiv_mod, ZMod.natCast_zmod_val]
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ioo] at hp
      have hlt : p.1 * s + p.2 < 2 * k := by
        calc
          p.1 * s + p.2 < (p.1 + 1) * s := by nlinarith
          _ ≤ m * s := Nat.mul_le_mul_right s hp.1
          _ = 2 * k := by rw [mul_comm, hsm]
      rw [ZMod.val_natCast_of_lt hlt]
      have hpar : (-1 : K) ^ (p.1 * s + p.2) = (-1 : K) ^ p.2 := by
        obtain ⟨t, ht⟩ := h2_dvd_s
        rw [pow_add, ht, show p.1 * (2 * t) = 2 * (p.1 * t) by ring, pow_mul, neg_one_sq,
          one_pow, one_mul]
      have hpow : (ζ ^ m) ^ (p.1 * s + p.2) = (ζ ^ m) ^ p.2 := by
        rw [pow_add, mul_comm p.1 s, pow_mul, hω.pow_eq_one, one_pow, one_mul]
      rw [hpar, hpow]
  rw [hbi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_cases hm_even : Even m
  · rw [ite_eq_left hm_even]
    have hterm_one : ∀ r ∈ Finset.Ioo 0 s,
        (-1 : K) ^ r * ((1 - (-1 : K) ^ m * (ζ ^ m) ^ r) / (1 - (ζ ^ m) ^ r)) ^ s =
          (-1 : K) ^ r := by
      intro r hr
      rw [Finset.mem_Ioo] at hr
      rw [hm_even.neg_one_pow, one_mul]
      have hne : 1 - (ζ ^ m) ^ r ≠ 0 := by
        intro h0
        have h1 : (ζ ^ m) ^ r = 1 := (sub_eq_zero.mp h0).symm
        exact hω.pow_ne_one_of_pos_of_lt hr.1.ne' hr.2 h1
      rw [div_self hne, one_pow, mul_one]
    rw [Finset.sum_congr rfl hterm_one]
    obtain ⟨t, ht⟩ := h2_dvd_s
    have hsum_even : ∀ q : ℕ, (∑ r ∈ Finset.range (2 * q), (-1 : K) ^ r) = 0 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add, Finset.sum_range_succ,
          Finset.sum_range_one]
        have h2q : Even (2 * q) := even_two_mul q
        rw [add_zero, h2q.neg_one_pow, pow_succ, h2q.neg_one_pow, mul_neg_one, add_neg_cancel]
    have hsum_alt : (∑ r ∈ Finset.Ioo 0 s, (-1 : K) ^ r) = -1 := by
      have h0 : Finset.range s = insert 0 (Finset.Ioo 0 s) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
        omega
      have hsum_range : (∑ r ∈ Finset.range s, (-1 : K) ^ r) = 0 := ht ▸ hsum_even t
      rw [h0, Finset.sum_insert (by simp)] at hsum_range
      rw [pow_zero] at hsum_range
      linear_combination hsum_range
    rw [hsum_alt, mul_neg_one]
  · rw [ite_eq_right hm_even]
    have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_even
    have hrew_odd :
        (∑ r ∈ Finset.Ioo 0 s,
            (-1 : K) ^ r * ((1 - (-1 : K) ^ m * (ζ ^ m) ^ r) / (1 - (ζ ^ m) ^ r)) ^ s) =
          ∑ r ∈ Finset.Ioo 0 s, (-1 : K) ^ r * ((1 + (ζ ^ m) ^ r) / (1 - (ζ ^ m) ^ r)) ^ s := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hm_odd.neg_one_pow, neg_one_mul, sub_neg_eq_add]
    rw [hrew_odd, cotPowerSum_def]
    congr 1
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    have hr_half : r = s / 2 := hnot hr
    obtain ⟨t, ht⟩ := h2_dvd_s
    have ht_pos : 0 < t := by omega
    have hr_t : r = t := by rw [hr_half, ht, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hω_half : (ζ ^ m) ^ t = -1 := by
      let _ : NeZero t := ⟨ht_pos.ne'⟩
      exact pow_half_eq_neg_one (ht ▸ hω)
    rw [hr_t, hω_half, add_neg_cancel, zero_div, zero_pow hs_pos.ne', mul_zero]

/-- Exact unit-indexed decomposition of `wangSunSumDelta k ζ`:
summing over all affine derangements $\Delta_k$ reduces to summing over
$v \in (\mathbb{Z}/2k\mathbb{Z})^\times$, weighted by `sign(e^0 . v)` and either
`-(2k / σ(v))` (when `2k / σ(v)` is even) or `(2k / σ(v)) * cotPowerSum (σ(v)) (ζ ^ (2k / σ(v)))`
(when `2k / σ(v)` is odd). -/
theorem wangSunSumDelta_eq_sum_units {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) :
    wangSunSumDelta k ζ =
      ∑ v : (ZMod (2 * k))ˣ,
        ((Equiv.Perm.sign
            (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k))
              (affineElem 0 v)) : ℤ) : K) *
          if Even (2 * k / sigmaParam k v) then -((2 * k / sigmaParam k v : ℕ) : K)
          else
            ((2 * k / sigmaParam k v : ℕ) : K) *
              cotPowerSum (sigmaParam k v) (ζ ^ (2 * k / sigmaParam k v)) := by
  rw [wangSunSumDelta_def]
  have hbij :
      (∑ π ∈ affineDerangements k,
          ((Equiv.Perm.sign
              (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) π) : ℤ) : K) *
            wangSunTerm k ζ π) =
        ∑ v : (ZMod (2 * k))ˣ,
          ∑ u ∈ (Finset.univ : Finset (ZMod (2 * k))).filter
              (fun u ↦ ¬ sigmaParam k v ∣ u.val),
            ((Equiv.Perm.sign
                (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k))
                  (affineElem u v)) : ℤ) : K) *
              wangSunTerm k ζ (affineElem u v) := by
    symm
    rw [Finset.sum_sigma' Finset.univ
      (fun v : (ZMod (2 * k))ˣ ↦
        (Finset.univ : Finset (ZMod (2 * k))).filter (fun u ↦ ¬ sigmaParam k v ∣ u.val))
      (fun v u ↦ ((Equiv.Perm.sign
          (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k))
            (affineElem u v)) : ℤ) : K) *
        wangSunTerm k ζ (affineElem u v))]
    refine Finset.sum_bij (fun p _ ↦ affineElem p.2 p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_filter] at hp
      rw [mem_affineDerangements_iff_not_dvd, left_affineElem, right_affineElem, toAdd_ofAdd]
      exact hp.2.2
    · intro p₁ _ p₂ _ heq
      rw [affineElem_inj] at heq
      exact Sigma.ext heq.2 (heq_of_eq heq.1)
    · intro π hπ
      refine ⟨⟨π.right, π.left.toAdd⟩, ?_, affineElem_left_right π⟩
      rw [Finset.mem_sigma, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, (mem_affineDerangements_iff_not_dvd π).mp hπ⟩
  rw [hbij]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← sum_u_wangSunTerm_affineElem hζ v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sign_toPerm_affineElem u v]
  push_cast
  ring

end CosetProductFormula

section NewtonCayleyEvaluation

/-- Elementary symmetric sum recurrence (Newton's identities) for a monic polynomial
$P(Z) = Z^d + \sum_{j=1}^d c_j Z^{d-j}$: given `d : ℕ` and `e : ℕ → ℚ` representing the elementary
symmetric polynomials `e j = (-1) ^ j * c_j` (with `e 0 = 1` and `e j = 0` for `j > d`),
`newtonPowerSum d e m` computes the `m`-th power sum `∑ z, z ^ m` of the roots of `P`. -/
def newtonPowerSum (d : ℕ) (e : ℕ → ℚ) : ℕ → ℚ
  | 0 => (d : ℚ)
  | m + 1 =>
    (-1 : ℚ) ^ m * ((m + 1 : ℕ) : ℚ) * e (m + 1) -
      ∑ j ∈ (Finset.Ioo 0 (m + 1)).attach,
        (-1 : ℚ) ^ j.1 * e j.1 * newtonPowerSum d e (m + 1 - j.1)
termination_by m => m
decreasing_by
  have hj := (Finset.mem_Ioo.mp j.2).1
  omega

/-- Definitional unfolding of `newtonPowerSum` at `0`. -/
@[simp]
theorem newtonPowerSum_zero (d : ℕ) (e : ℕ → ℚ) : newtonPowerSum d e 0 = (d : ℚ) := by
  rw [newtonPowerSum]

/-- Definitional unfolding of `newtonPowerSum` at `m + 1`. -/
theorem newtonPowerSum_succ (d : ℕ) (e : ℕ → ℚ) (m : ℕ) :
    newtonPowerSum d e (m + 1) =
      (-1 : ℚ) ^ m * ((m + 1 : ℕ) : ℚ) * e (m + 1) -
        ∑ j ∈ Finset.Ioo 0 (m + 1), (-1 : ℚ) ^ j * e j * newtonPowerSum d e (m + 1 - j) := by
  rw [newtonPowerSum]
  congr 1
  exact Finset.sum_attach (Finset.Ioo 0 (m + 1))
    (fun j ↦ (-1 : ℚ) ^ j * e j * newtonPowerSum d e (m + 1 - j))

/-- Newton's power-sum formula over a field `K` of characteristic `0`: if a tuple `r : Fin d → K`
has elementary symmetric polynomials `e : ℕ → ℚ` (i.e., `e j` casts to `esymm (Fin d) K j`
evaluated at `r`), then `∑ i : Fin d, (r i) ^ m = (newtonPowerSum d e m : K)` for every `m : ℕ`.
-/
private lemma sum_pow_eq_newtonPowerSum {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (r : Fin d → K) (e : ℕ → ℚ)
    (he : ∀ j : ℕ, ((e j : ℚ) : K) =
      MvPolynomial.eval r (MvPolynomial.esymm (Fin d) K j)) (m : ℕ) :
    (∑ i : Fin d, r i ^ m) = (newtonPowerSum d e m : K) := by
  have heval_psum : ∀ n : ℕ, MvPolynomial.eval r (MvPolynomial.psum (Fin d) K n) =
      ∑ i : Fin d, r i ^ n := by
    intro n
    rw [MvPolynomial.psum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, MvPolynomial.eval_X]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simp [newtonPowerSum_zero]
    | succ m =>
      have hnewt := MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin d) K (m + 1) (Nat.succ_pos m)
      have heval := congrArg (MvPolynomial.eval r) hnewt
      rw [heval_psum (m + 1)] at heval
      rw [heval, newtonPowerSum_succ]
      simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
        Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
        Rat.cast_sum]
      have hsign : (-1 : K) ^ (m + 1 + 1) = (-1 : K) ^ m := by
        rw [pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg]
      rw [hsign, he (m + 1)]
      congr 1
      have hsum_anti :
          (∑ x ∈ (Finset.antidiagonal (m + 1)).filter (fun a ↦ a.1 ∈ Set.Ioo 0 (m + 1)),
              (-1 : K) ^ x.1 * MvPolynomial.eval r (MvPolynomial.esymm (Fin d) K x.1) *
                MvPolynomial.eval r (MvPolynomial.psum (Fin d) K x.2)) =
            ∑ j ∈ Finset.Ioo 0 (m + 1),
              (-1 : K) ^ j * (e j : K) * (newtonPowerSum d e (m + 1 - j) : K) := by
        refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx
          exact Finset.mem_Ioo.mpr hx.2
        · intro x₁ hx₁ x₂ hx₂ h1
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx₁ hx₂
          exact Prod.ext h1 (by omega)
        · intro j hj
          rw [Finset.mem_Ioo] at hj
          refine ⟨(j, m + 1 - j), Finset.mem_filter.mpr
            ⟨Finset.mem_antidiagonal.mpr (by omega), hj⟩, rfl⟩
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
          have hx2 : x.2 = m + 1 - x.1 := by omega
          have hx2_lt : x.2 < m + 1 := by
            have h1 := hx.2.1
            omega
          rw [he x.1, heval_psum x.2, ih x.2 hx2_lt, hx2]
      exact hsum_anti

/-- Helper: given a polynomial `P = C c * ∏ i : Fin d, (X - C (r i))` with `c ≠ 0`, the elementary
symmetric polynomials of `r` are read directly off the coefficients of `P`. -/
private lemma esymm_eq_coeff_of_eq_C_mul_prod {K : Type*} [Field K] {d : ℕ}
    (c : K) (hc : c ≠ 0) (r : Fin d → K) (P : Polynomial K)
    (hP : P = Polynomial.C c * ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))) (j : ℕ) :
    MvPolynomial.eval r (MvPolynomial.esymm (Fin d) K j) =
      if j ≤ d then (-1 : K) ^ j * (P.coeff (d - j) / c) else 0 := by
  have hesymm_eq : MvPolynomial.eval r (MvPolynomial.esymm (Fin d) K j) =
      (Multiset.map r Finset.univ.val).esymm j := by
    rw [MvPolynomial.esymm_eq_multiset_esymm, Multiset.esymm, Multiset.esymm,
      map_multiset_sum, Multiset.powersetCard_map, Multiset.powersetCard_map,
      Multiset.map_map, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun s _ ↦ ?_
    simp only [Function.comp_apply, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp only [MvPolynomial.eval_X]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj]
    have hcoeff : P.coeff (d - j) =
        c * ((-1 : K) ^ j * (Multiset.map r Finset.univ.val).esymm j) := by
      rw [hP, Polynomial.coeff_C_mul]
      congr 1
      have hprod : (∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))) =
          ((Multiset.map r Finset.univ.val).map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
        rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
        rfl
      rw [hprod]
      have hcard : Multiset.card (Multiset.map r Finset.univ.val) = d := by
        rw [Multiset.card_map, Finset.card_val, Finset.card_fin]
      have hle : d - j ≤ Multiset.card (Multiset.map r Finset.univ.val) := by
        rw [hcard]; omega
      rw [Multiset.prod_X_sub_C_coeff _ hle, hcard, Nat.sub_sub_self hj]
    rw [hesymm_eq, hcoeff, mul_div_cancel_left₀ _ hc, ← mul_assoc, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [ite_eq_right hj, hesymm_eq, Multiset.esymm]
    have hcard : Multiset.card (Multiset.map r Finset.univ.val) = d := by
      rw [Multiset.card_map, Finset.card_val, Finset.card_fin]
    have hempty : (Multiset.map r Finset.univ.val).powersetCard j = 0 :=
      Multiset.powersetCard_eq_empty j (by omega)
    rw [hempty, Multiset.map_zero, Multiset.sum_zero]

/-- Rational elementary-symmetric sequence for the squared even-index Cayley polynomial
`Q_even(Z) = ∑_{j=0}^{m_e} (C(h, 2j+1) / h) * Z^{m_e - j}` of degree `m_e = (h - 1) / 2`. -/
def cayleyEvenEsymm (h j : ℕ) : ℚ :=
  if j ≤ (h - 1) / 2 then (-1 : ℚ) ^ j * (Nat.choose h (2 * j + 1) : ℚ) / (h : ℚ) else 0

/-- Definitional unfolding of `cayleyEvenEsymm`. -/
theorem cayleyEvenEsymm_def (h j : ℕ) :
    cayleyEvenEsymm h j =
      if j ≤ (h - 1) / 2 then (-1 : ℚ) ^ j * (Nat.choose h (2 * j + 1) : ℚ) / (h : ℚ) else 0 :=
  (rfl)

/-- Rational elementary-symmetric sequence for the squared odd-index Cayley polynomial
`Q_odd(Z) = ∑_{j=0}^{m_o} C(h, 2j) * Z^{m_o - j}` of degree `m_o = h / 2`. -/
def cayleyOddEsymm (h j : ℕ) : ℚ :=
  if j ≤ h / 2 then (-1 : ℚ) ^ j * (Nat.choose h (2 * j) : ℚ) else 0

/-- Definitional unfolding of `cayleyOddEsymm`. -/
theorem cayleyOddEsymm_def (h j : ℕ) :
    cayleyOddEsymm h j =
      if j ≤ h / 2 then (-1 : ℚ) ^ j * (Nat.choose h (2 * j) : ℚ) else 0 :=
  (rfl)

/-- Closed rational expression for `cotPowerSum (2 * h) ω` via Newton power sums of degree
`(h - 1) / 2` and `h / 2`. -/
def cotPowerSumRat (h : ℕ) : ℚ :=
  2 * newtonPowerSum ((h - 1) / 2) (cayleyEvenEsymm h) h -
    2 * newtonPowerSum (h / 2) (cayleyOddEsymm h) h

/-- Definitional unfolding of `cotPowerSumRat`. -/
theorem cotPowerSumRat_def (h : ℕ) :
    cotPowerSumRat h =
      2 * newtonPowerSum ((h - 1) / 2) (cayleyEvenEsymm h) h -
        2 * newtonPowerSum (h / 2) (cayleyOddEsymm h) h :=
  (rfl)

/-- Helper: coefficient of `(X + C a) ^ h` at index `n`. -/
private lemma coeff_X_add_C_pow {K : Type*} [Field K] (a : K) (h n : ℕ) :
    ((Polynomial.X + Polynomial.C a : Polynomial K) ^ h).coeff n =
      if n ≤ h then a ^ (h - n) * (Nat.choose h n : K) else 0 := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ x ∈ Finset.range (h + 1),
      (Polynomial.X ^ x * Polynomial.C a ^ (h - x) * (Nat.choose h x : Polynomial K)).coeff n =
        if n = x then a ^ (h - x) * (Nat.choose h x : K) else 0 := by
    intro x _
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_comm (Polynomial.X ^ x), mul_assoc,
      mul_comm (Polynomial.X ^ x), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hn : n ≤ h
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; exact ite_eq_right (Ne.symm hbn)
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  · rw [ite_eq_right hn]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right ?_
    rw [Finset.mem_range] at hb; omega

/-- Helper: algebraic identity `((X + 1)^h - (X - 1)^h)` expanded in powers of `X`. -/
private lemma add_one_pow_sub_sub_one_pow {K : Type*} [Field K] (h : ℕ) :
    ((Polynomial.X + 1 : Polynomial K) ^ h - (Polynomial.X - 1 : Polynomial K) ^ h) =
      ∑ j ∈ Finset.range ((h + 1) / 2),
        Polynomial.C (2 * (Nat.choose h (2 * j + 1) : K)) *
          Polynomial.X ^ (h - (2 * j + 1)) := by
  ext n
  have hadd1 : (Polynomial.X + 1 : Polynomial K) = Polynomial.X + Polynomial.C 1 := by simp
  have hsub1 : (Polynomial.X - 1 : Polynomial K) = Polynomial.X + Polynomial.C (-1) := by
    simp [sub_eq_add_neg]
  rw [Polynomial.coeff_sub, hadd1, hsub1, coeff_X_add_C_pow, coeff_X_add_C_pow,
    Polynomial.finsetSum_coeff]
  simp only [one_pow, one_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
    mul_zero]
  by_cases hn : n ≤ h
  · rw [ite_eq_left hn, ite_eq_left hn]
    rcases Nat.even_or_odd (h - n) with heven | hodd
    · rw [heven.neg_one_pow, one_mul, sub_self]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right ?_
      rw [Finset.mem_range] at hj
      intro heq
      have hhn : h - n = 2 * j + 1 := by omega
      exact (Nat.not_odd_iff_even.mpr heven) ⟨j, hhn⟩
    · rw [hodd.neg_one_pow, neg_one_mul, sub_neg_eq_add]
      obtain ⟨j₀, hj₀⟩ := hodd
      have hj₀_mem : j₀ ∈ Finset.range ((h + 1) / 2) := by
        rw [Finset.mem_range]; omega
      have huniq : ∀ j ∈ Finset.range ((h + 1) / 2),
          n = h - (2 * j + 1) ↔ j = j₀ := by
        intro j hj
        rw [Finset.mem_range] at hj
        omega
      symm
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left (by omega : n = h - (2 * j₀ + 1)), ← hj₀, Nat.choose_symm hn]
        ring
      · intro j hj hne
        exact ite_eq_right (fun heq ↦ hne ((huniq j hj).mp heq))
      · intro hnot; exact False.elim (hnot hj₀_mem)
  · rw [ite_eq_right hn, ite_eq_right hn, sub_zero]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

/-- Helper: algebraic identity `((X + 1)^h + (X - 1)^h)` expanded in powers of `X`. -/
private lemma add_one_pow_add_sub_one_pow {K : Type*} [Field K] (h : ℕ) :
    ((Polynomial.X + 1 : Polynomial K) ^ h + (Polynomial.X - 1 : Polynomial K) ^ h) =
      ∑ j ∈ Finset.range (h / 2 + 1),
        Polynomial.C (2 * (Nat.choose h (2 * j) : K)) * Polynomial.X ^ (h - 2 * j) := by
  ext n
  have hadd1 : (Polynomial.X + 1 : Polynomial K) = Polynomial.X + Polynomial.C 1 := by simp
  have hsub1 : (Polynomial.X - 1 : Polynomial K) = Polynomial.X + Polynomial.C (-1) := by
    simp [sub_eq_add_neg]
  rw [Polynomial.coeff_add, hadd1, hsub1, coeff_X_add_C_pow, coeff_X_add_C_pow,
    Polynomial.finsetSum_coeff]
  simp only [one_pow, one_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
    mul_zero]
  by_cases hn : n ≤ h
  · rw [ite_eq_left hn, ite_eq_left hn]
    rcases Nat.even_or_odd (h - n) with heven | hodd
    · rw [heven.neg_one_pow, one_mul]
      obtain ⟨j₀, hj₀⟩ := even_iff_two_dvd.mp heven
      have hj₀_mem : j₀ ∈ Finset.range (h / 2 + 1) := by
        rw [Finset.mem_range]; omega
      have huniq : ∀ j ∈ Finset.range (h / 2 + 1), n = h - 2 * j ↔ j = j₀ := by
        intro j hj
        rw [Finset.mem_range] at hj
        omega
      symm
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left (by omega : n = h - 2 * j₀), ← hj₀, Nat.choose_symm hn]
        ring
      · intro j hj hne
        exact ite_eq_right (fun heq ↦ hne ((huniq j hj).mp heq))
      · intro hnot; exact False.elim (hnot hj₀_mem)
    · rw [hodd.neg_one_pow, neg_one_mul, add_neg_cancel]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right ?_
      rw [Finset.mem_range] at hj
      intro heq
      have hhn : h - n = 2 * j := by omega
      exact (Nat.not_even_iff_odd.mpr hodd) ⟨j, by omega⟩
  · rw [ite_eq_right hn, ite_eq_right hn, add_zero]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

/-- Helper: Cayley reflection symmetry
`(1 + ω^(2h - r)) / (1 - ω^(2h - r)) = -((1 + ω^r)/(1 - ω^r))`. -/
private lemma cayley_reflect {K : Type*} [Field K] {h r : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω (2 * h)) (hr : r ∈ Finset.Ioo 0 (2 * h)) :
    (1 + ω ^ (2 * h - r)) / (1 - ω ^ (2 * h - r)) = -((1 + ω ^ r) / (1 - ω ^ r)) := by
  rw [Finset.mem_Ioo] at hr
  have hωr0 : ω ^ r ≠ 0 := pow_ne_zero r (hω.ne_zero (by omega))
  have hne1 : 1 - ω ^ r ≠ 0 := fun h0 ↦
    hω.pow_ne_one_of_pos_of_lt hr.1.ne' hr.2 (sub_eq_zero.mp h0).symm
  have hinv : ω ^ (2 * h - r) = (ω ^ r)⁻¹ := by
    have hmul : ω ^ (2 * h - r) * ω ^ r = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hr.2.le, hω.pow_eq_one]
    exact eq_inv_of_mul_eq_one_left hmul
  have hne2 : 1 - (ω ^ r)⁻¹ ≠ 0 := by
    rw [← hinv]
    exact fun h0 ↦ hω.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.mp h0).symm
  rw [hinv, ← neg_div, div_eq_div_iff hne2 hne1]
  calc
    (1 + (ω ^ r)⁻¹) * (1 - ω ^ r) = 1 - ω ^ r + (ω ^ r)⁻¹ - ω ^ r * (ω ^ r)⁻¹ := by ring
    _ = 1 - ω ^ r + (ω ^ r)⁻¹ - 1 := by rw [mul_inv_cancel₀ hωr0]
    _ = (ω ^ r)⁻¹ - ω ^ r := by ring
    _ = -(1 + ω ^ r) * (1 - (ω ^ r)⁻¹) := by
      calc
        (ω ^ r)⁻¹ - ω ^ r = ω ^ r * (ω ^ r)⁻¹ - 1 + (ω ^ r)⁻¹ - ω ^ r := by
          rw [mul_inv_cancel₀ hωr0, sub_self, zero_add]
        _ = -(1 + ω ^ r) * (1 - (ω ^ r)⁻¹) := by ring

/-- Helper: injectivity of `r ↦ (1 + ω^r)/(1 - ω^r)` on `Finset.Ioo 0 (2 * h)` in char `0`. -/
private lemma cayley_inj {K : Type*} [Field K] [CharZero K] {h : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω (2 * h)) {r₁ r₂ : ℕ}
    (hr₁ : r₁ ∈ Finset.Ioo 0 (2 * h)) (hr₂ : r₂ ∈ Finset.Ioo 0 (2 * h))
    (heq : (1 + ω ^ r₁) / (1 - ω ^ r₁) = (1 + ω ^ r₂) / (1 - ω ^ r₂)) : r₁ = r₂ := by
  rw [Finset.mem_Ioo] at hr₁ hr₂
  have h1 : 1 - ω ^ r₁ ≠ 0 := fun h0 ↦
    hω.pow_ne_one_of_pos_of_lt hr₁.1.ne' hr₁.2 (sub_eq_zero.mp h0).symm
  have h2 : 1 - ω ^ r₂ ≠ 0 := fun h0 ↦
    hω.pow_ne_one_of_pos_of_lt hr₂.1.ne' hr₂.2 (sub_eq_zero.mp h0).symm
  have hcross : (1 + ω ^ r₁) * (1 - ω ^ r₂) = (1 + ω ^ r₂) * (1 - ω ^ r₁) :=
    (div_eq_div_iff h1 h2).mp heq
  have h2eq : (2 : K) * ω ^ r₁ = (2 : K) * ω ^ r₂ := by linear_combination hcross
  have hpow_eq : ω ^ r₁ = ω ^ r₂ := mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) h2eq
  exact hω.injOn_pow (Finset.mem_range.mpr hr₁.2) (Finset.mem_range.mpr hr₂.2) hpow_eq

/-- Helper: a degree-`m` polynomial `Q` with leading coefficient `c ≠ 0` and `m` distinct roots
`z : Fin m → K` factors as `Q = C c * ∏ i : Fin m, (X - C (z i))`. -/
private lemma poly_eq_C_mul_prod_of_roots {K : Type*} [Field K] {m : ℕ}
    (Q : Polynomial K) (c : K) (hc : c ≠ 0) (z : Fin m → K)
    (hdeg : Q.natDegree = m) (hlc : Q.leadingCoeff = c)
    (hroot : ∀ i : Fin m, Q.IsRoot (z i)) (hinj : Function.Injective z) :
    Q = Polynomial.C c * ∏ i : Fin m, (Polynomial.X - Polynomial.C (z i)) := by
  classical
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    exact hc hlc.symm
  have hsub : (Finset.univ.image z).val ⊆ Q.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact (Polynomial.mem_roots hQ_ne).mpr (hroot i)
  have hle_mset : (Finset.univ.image z).val ≤ Q.roots :=
    (Multiset.le_iff_subset (Finset.univ.image z).nodup).mpr hsub
  have hcard_img : Multiset.card (Finset.univ.image z).val = m := by
    rw [Finset.card_val, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcard_roots : Multiset.card Q.roots = m := by
    apply le_antisymm
    · exact (Polynomial.card_roots' Q).trans hdeg.le
    · exact hcard_img ▸ Multiset.card_le_card hle_mset
  have hroots_eq : Q.roots = (Finset.univ.image z).val :=
    (Multiset.eq_of_le_of_card_le hle_mset (hcard_roots.trans hcard_img.symm).le).symm
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (hroots_eq ▸ hcard_img.trans hdeg.symm)
  rw [hlc, hroots_eq, ← Finset.prod_eq_multiset_prod,
    Finset.prod_image (fun i₁ _ i₂ _ h ↦ hinj h)] at hfac
  exact hfac.symm

/-- Cayley-transform factorization of `(X + 1)^h - (X - 1)^h` in terms of
`y_r = (1 + ω^r)/(1 - ω^r)` over the even indices `r ∈ (0, 2h) \ {h}`, yielding the squared-root
Newton power sum. -/
private lemma sum_even_cayley_pow_eq_newton {K : Type*} [Field K] [CharZero K] {h : ℕ}
    (hh : 0 < h) {ω : K} (hω : IsPrimitiveRoot ω (2 * h)) :
    (∑ r ∈ ((Finset.Ioo 0 (2 * h)).filter (fun r ↦ r ≠ h)).filter Even,
        ((1 + ω ^ r) / (1 - ω ^ r)) ^ (2 * h)) =
      (2 * newtonPowerSum ((h - 1) / 2) (cayleyEvenEsymm h) h : K) := by
  set m := (h - 1) / 2
  set y : ℕ → K := fun r ↦ (1 + ω ^ r) / (1 - ω ^ r)
  have h1sub_ne : ∀ r ∈ Finset.Ioo 0 (2 * h), 1 - ω ^ r ≠ 0 := by
    intro r hr h0
    rw [Finset.mem_Ioo] at hr
    exact hω.pow_ne_one_of_pos_of_lt hr.1.ne' hr.2 (sub_eq_zero.mp h0).symm
  let z : Fin m → K := fun i ↦ (y (2 * (i.val + 1))) ^ 2
  have hsum_eq :
      (∑ r ∈ ((Finset.Ioo 0 (2 * h)).filter (fun r ↦ r ≠ h)).filter Even, y r ^ (2 * h)) =
        2 * ∑ i : Fin m, z i ^ h := by
    let S₁ : Finset ℕ := (Finset.univ : Finset (Fin m)).image (fun i ↦ 2 * (i.val + 1))
    let S₂ : Finset ℕ := (Finset.univ : Finset (Fin m)).image (fun i ↦ 2 * h - 2 * (i.val + 1))
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      rw [Finset.mem_image] at hr₁ hr₂
      rcases hr₁ with ⟨i₁, _, rfl⟩
      rcases hr₂ with ⟨i₂, _, h2⟩
      have hi₁ := i₁.isLt
      have hi₂ := i₂.isLt
      omega
    have hunion : ((Finset.Ioo 0 (2 * h)).filter (fun r ↦ r ≠ h)).filter Even = S₁ ∪ S₂ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, S₁, S₂]
      constructor
      · rintro ⟨⟨⟨hr0, hr2h⟩, hrne⟩, hreven⟩
        obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hreven
        by_cases ht : t ≤ m
        · left
          refine ⟨⟨t - 1, by omega⟩, ?_⟩
          dsimp only; omega
        · right
          refine ⟨⟨h - t - 1, by omega⟩, ?_⟩
          dsimp only; omega
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · have hi := i.isLt
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, even_two_mul _⟩
        · have hi := i.isLt
          refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
          exact even_iff_two_dvd.mpr ⟨h - (i.val + 1), by omega⟩
    rw [hunion, Finset.sum_union hdisj]
    have hS₁ : (∑ r ∈ S₁, y r ^ (2 * h)) = ∑ i : Fin m, z i ^ h := by
      rw [Finset.sum_image (fun i₁ _ i₂ _ heq ↦ Fin.ext (by omega))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [z]; rw [← pow_mul]
    have hS₂ : (∑ r ∈ S₂, y r ^ (2 * h)) = ∑ i : Fin m, z i ^ h := by
      rw [Finset.sum_image (fun i₁ _ i₂ _ heq ↦
        Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := i.isLt
      dsimp only [y, z]
      rw [cayley_reflect hω (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩),
        (even_two_mul h).neg_pow, ← pow_mul]
    rw [hS₁, hS₂, two_mul]
  rw [hsum_eq]
  let Q : Polynomial K :=
    ∑ j ∈ Finset.range (m + 1),
      Polynomial.C (2 * (Nat.choose h (2 * j + 1) : K)) * Polynomial.X ^ (m - j)
  have hQ_comp :
      ((Polynomial.X + 1 : Polynomial K) ^ h - (Polynomial.X - 1 : Polynomial K) ^ h) =
        (if Even h then Polynomial.X else 1) * Q.comp (Polynomial.X ^ 2) := by
    rw [add_one_pow_sub_sub_one_pow]
    dsimp only [Q]
    rw [Polynomial.sum_comp, Finset.mul_sum]
    have hlen : (h + 1) / 2 = m + 1 := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    split_ifs with heven
    · have hexp : h - (2 * j + 1) = 1 + 2 * (m - j) := by
        obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp heven
        omega
      rw [hexp, pow_add, pow_one]; ring
    · have hexp : h - (2 * j + 1) = 2 * (m - j) := by
        obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp heven
        omega
      rw [hexp, one_mul]
  have hroot_z : ∀ i : Fin m, Q.IsRoot (z i) := by
    intro i
    have hi := i.isLt
    have hr_mem : 2 * (i.val + 1) ∈ Finset.Ioo 0 (2 * h) := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    have hne := h1sub_ne _ hr_mem
    have hy_add : y (2 * (i.val + 1)) + 1 = 2 / (1 - ω ^ (2 * (i.val + 1))) := by
      dsimp only [y]; field_simp [hne]; ring
    have hy_sub : y (2 * (i.val + 1)) - 1 =
        2 * ω ^ (2 * (i.val + 1)) / (1 - ω ^ (2 * (i.val + 1))) := by
      dsimp only [y]; field_simp [hne]; ring
    have heval_diff :
        Polynomial.eval (y (2 * (i.val + 1)))
          ((Polynomial.X + 1 : Polynomial K) ^ h - (Polynomial.X - 1 : Polynomial K) ^ h) = 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      rw [hy_add, hy_sub, div_pow, div_pow, mul_pow, ← pow_mul]
      have hpow1 : ω ^ (2 * (i.val + 1) * h) = 1 := by
        rw [show 2 * (i.val + 1) * h = 2 * h * (i.val + 1) by ring, pow_mul, hω.pow_eq_one,
          one_pow]
      rw [hpow1, mul_one, sub_self]
    rw [hQ_comp, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X] at heval_diff
    have hfac_ne : Polynomial.eval (y (2 * (i.val + 1)))
        (if Even h then Polynomial.X else (1 : Polynomial K)) ≠ 0 := by
      split_ifs
      · rw [Polynomial.eval_X]
        dsimp only [y]
        apply div_ne_zero _ hne
        intro h0
        have h1 : ω ^ (2 * (i.val + 1)) = -1 := eq_neg_of_add_eq_zero_right h0
        have h2 : ω ^ (2 * (i.val + 1)) = ω ^ h := by
          let _ : NeZero h := ⟨hh.ne'⟩
          rw [h1, pow_half_eq_neg_one hω]
        have heq := hω.injOn_pow
          (Finset.mem_range.mpr (by omega : 2 * (i.val + 1) < 2 * h))
          (Finset.mem_range.mpr (by omega : h < 2 * h)) h2
        omega
      · simp
    exact (mul_eq_zero.mp heval_diff).resolve_left hfac_ne
  have hz_inj : Function.Injective z := by
    intro i₁ i₂ heq
    have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hpos | hneg
    · have := cayley_inj hω (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hpos
      exact Fin.ext (by omega)
    · rw [← cayley_reflect hω (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)] at hneg
      have := cayley_inj hω (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hneg
      omega
  have hQ_coeff : ∀ k : ℕ, Q.coeff k =
      if k ≤ m then 2 * (Nat.choose h (2 * (m - k) + 1) : K) else 0 := by
    intro k
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k ≤ m
    · rw [ite_eq_left hk, Finset.sum_eq_single (m - k)]
      · rw [Nat.sub_sub_self hk, ite_eq_left rfl, mul_one]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [ite_eq_right (by omega), mul_zero]
  have hQ_deg : Q.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hQ_coeff, ite_eq_right (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hQ_coeff, ite_eq_left le_rfl, Nat.sub_self, mul_zero, zero_add, Nat.choose_one_right]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hh.ne')
  have hQ_lc : Q.leadingCoeff = 2 * (h : K) := by
    rw [Polynomial.leadingCoeff, hQ_deg, hQ_coeff, ite_eq_left le_rfl, Nat.sub_self, mul_zero,
      zero_add, Nat.choose_one_right]
  have h2h_ne : 2 * (h : K) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hh.ne')
  have hQ_fac := poly_eq_C_mul_prod_of_roots Q (2 * (h : K)) h2h_ne z hQ_deg hQ_lc hroot_z hz_inj
  have he : ∀ j : ℕ, ((cayleyEvenEsymm h j : ℚ) : K) =
      MvPolynomial.eval z (MvPolynomial.esymm (Fin m) K j) := by
    intro j
    rw [esymm_eq_coeff_of_eq_C_mul_prod (2 * (h : K)) h2h_ne z Q hQ_fac j]
    dsimp only [cayleyEvenEsymm]
    by_cases hj : j ≤ m
    · rw [ite_eq_left hj, ite_eq_left hj, hQ_coeff (m - j), ite_eq_left (Nat.sub_le m j),
        Nat.sub_sub_self hj]
      push_cast
      have h2 : (2 : K) ≠ 0 := by norm_num
      have hhK : (h : K) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
      field_simp [h2, hhK]
    · rw [ite_eq_right hj, ite_eq_right hj, Rat.cast_zero]
  rw [sum_pow_eq_newtonPowerSum z (cayleyEvenEsymm h) he h]

/-- Cayley-transform factorization of `(X + 1)^h + (X - 1)^h` in terms of
`y_r = (1 + ω^r)/(1 - ω^r)` over the odd indices `r ∈ (0, 2h) \ {h}`, yielding the squared-root
Newton power sum. -/
private lemma sum_odd_cayley_pow_eq_newton {K : Type*} [Field K] [CharZero K] {h : ℕ}
    (hh : 0 < h) {ω : K} (hω : IsPrimitiveRoot ω (2 * h)) :
    (∑ r ∈ ((Finset.Ioo 0 (2 * h)).filter (fun r ↦ r ≠ h)).filter Odd,
        ((1 + ω ^ r) / (1 - ω ^ r)) ^ (2 * h)) =
      (2 * newtonPowerSum (h / 2) (cayleyOddEsymm h) h : K) := by
  set m := h / 2
  set y : ℕ → K := fun r ↦ (1 + ω ^ r) / (1 - ω ^ r)
  have h1sub_ne : ∀ r ∈ Finset.Ioo 0 (2 * h), 1 - ω ^ r ≠ 0 := by
    intro r hr h0
    rw [Finset.mem_Ioo] at hr
    exact hω.pow_ne_one_of_pos_of_lt hr.1.ne' hr.2 (sub_eq_zero.mp h0).symm
  let z : Fin m → K := fun i ↦ (y (2 * i.val + 1)) ^ 2
  have hsum_eq :
      (∑ r ∈ ((Finset.Ioo 0 (2 * h)).filter (fun r ↦ r ≠ h)).filter Odd, y r ^ (2 * h)) =
        2 * ∑ i : Fin m, z i ^ h := by
    let S₁ : Finset ℕ := (Finset.univ : Finset (Fin m)).image (fun i ↦ 2 * i.val + 1)
    let S₂ : Finset ℕ := (Finset.univ : Finset (Fin m)).image (fun i ↦ 2 * h - (2 * i.val + 1))
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      rw [Finset.mem_image] at hr₁ hr₂
      rcases hr₁ with ⟨i₁, _, rfl⟩
      rcases hr₂ with ⟨i₂, _, h2⟩
      have hi₁ := i₁.isLt
      have hi₂ := i₂.isLt
      omega
    have hunion : ((Finset.Ioo 0 (2 * h)).filter (fun r ↦ r ≠ h)).filter Odd = S₁ ∪ S₂ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, S₁, S₂]
      constructor
      · rintro ⟨⟨⟨hr0, hr2h⟩, hrne⟩, hrodd⟩
        obtain ⟨t, rfl⟩ := hrodd
        by_cases ht : t < m
        · left
          exact ⟨⟨t, ht⟩, rfl⟩
        · right
          refine ⟨⟨h - t - 1, by omega⟩, ?_⟩
          dsimp only; omega
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · have hi := i.isLt
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨i.val, rfl⟩⟩
        · have hi := i.isLt
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨h - i.val - 1, by omega⟩⟩
    rw [hunion, Finset.sum_union hdisj]
    have hS₁ : (∑ r ∈ S₁, y r ^ (2 * h)) = ∑ i : Fin m, z i ^ h := by
      rw [Finset.sum_image (fun i₁ _ i₂ _ heq ↦ Fin.ext (by omega))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [z]; rw [← pow_mul]
    have hS₂ : (∑ r ∈ S₂, y r ^ (2 * h)) = ∑ i : Fin m, z i ^ h := by
      rw [Finset.sum_image (fun i₁ _ i₂ _ heq ↦
        Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := i.isLt
      dsimp only [y, z]
      rw [cayley_reflect hω (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩),
        (even_two_mul h).neg_pow, ← pow_mul]
    rw [hS₁, hS₂, two_mul]
  rw [hsum_eq]
  let Q : Polynomial K :=
    ∑ j ∈ Finset.range (m + 1),
      Polynomial.C (2 * (Nat.choose h (2 * j) : K)) * Polynomial.X ^ (m - j)
  have hQ_comp :
      ((Polynomial.X + 1 : Polynomial K) ^ h + (Polynomial.X - 1 : Polynomial K) ^ h) =
        (if Odd h then Polynomial.X else 1) * Q.comp (Polynomial.X ^ 2) := by
    rw [add_one_pow_add_sub_one_pow]
    dsimp only [Q]
    rw [Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    split_ifs with hodd
    · have hexp : h - 2 * j = 1 + 2 * (m - j) := by
        obtain ⟨t, rfl⟩ := hodd
        omega
      rw [hexp, pow_add, pow_one]; ring
    · have hexp : h - 2 * j = 2 * (m - j) := by
        obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
        omega
      rw [hexp, one_mul]
  have hroot_z : ∀ i : Fin m, Q.IsRoot (z i) := by
    intro i
    have hi := i.isLt
    have hr_mem : 2 * i.val + 1 ∈ Finset.Ioo 0 (2 * h) := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    have hne := h1sub_ne _ hr_mem
    have hy_add : y (2 * i.val + 1) + 1 = 2 / (1 - ω ^ (2 * i.val + 1)) := by
      dsimp only [y]; field_simp [hne]; ring
    have hy_sub : y (2 * i.val + 1) - 1 =
        2 * ω ^ (2 * i.val + 1) / (1 - ω ^ (2 * i.val + 1)) := by
      dsimp only [y]; field_simp [hne]; ring
    have heval_sum :
        Polynomial.eval (y (2 * i.val + 1))
          ((Polynomial.X + 1 : Polynomial K) ^ h + (Polynomial.X - 1 : Polynomial K) ^ h) = 0 := by
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      rw [hy_add, hy_sub, div_pow, div_pow, mul_pow, ← pow_mul]
      have hpow_neg : ω ^ ((2 * i.val + 1) * h) = -1 := by
        let _ : NeZero h := ⟨hh.ne'⟩
        have hodd_i : Odd (2 * i.val + 1) := ⟨i.val, rfl⟩
        rw [mul_comm, pow_mul, pow_half_eq_neg_one hω, hodd_i.neg_one_pow]
      rw [hpow_neg, mul_neg_one, neg_div, add_neg_cancel]
    rw [hQ_comp, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X] at heval_sum
    have hfac_ne : Polynomial.eval (y (2 * i.val + 1))
        (if Odd h then Polynomial.X else (1 : Polynomial K)) ≠ 0 := by
      split_ifs
      · rw [Polynomial.eval_X]
        dsimp only [y]
        apply div_ne_zero _ hne
        intro h0
        have h1 : ω ^ (2 * i.val + 1) = -1 := eq_neg_of_add_eq_zero_right h0
        have h2 : ω ^ (2 * i.val + 1) = ω ^ h := by
          let _ : NeZero h := ⟨hh.ne'⟩
          rw [h1, pow_half_eq_neg_one hω]
        have heq := hω.injOn_pow
          (Finset.mem_range.mpr (by omega : 2 * i.val + 1 < 2 * h))
          (Finset.mem_range.mpr (by omega : h < 2 * h)) h2
        omega
      · simp
    exact (mul_eq_zero.mp heval_sum).resolve_left hfac_ne
  have hz_inj : Function.Injective z := by
    intro i₁ i₂ heq
    have hi₁ := i₁.isLt
    have hi₂ := i₂.isLt
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hpos | hneg
    · have := cayley_inj hω (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hpos
      exact Fin.ext (by omega)
    · rw [← cayley_reflect hω (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)] at hneg
      have := cayley_inj hω (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hneg
      omega
  have hQ_coeff : ∀ k : ℕ, Q.coeff k =
      if k ≤ m then 2 * (Nat.choose h (2 * (m - k)) : K) else 0 := by
    intro k
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k ≤ m
    · rw [ite_eq_left hk, Finset.sum_eq_single (m - k)]
      · rw [Nat.sub_sub_self hk, ite_eq_left rfl, mul_one]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [ite_eq_right (by omega), mul_zero]
  have hQ_deg : Q.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hQ_coeff, ite_eq_right (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hQ_coeff, ite_eq_left le_rfl, Nat.sub_self, mul_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one]
      norm_num
  have hQ_lc : Q.leadingCoeff = 2 := by
    rw [Polynomial.leadingCoeff, hQ_deg, hQ_coeff, ite_eq_left le_rfl, Nat.sub_self, mul_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hQ_fac := poly_eq_C_mul_prod_of_roots Q (2 : K) (by norm_num) z hQ_deg hQ_lc hroot_z hz_inj
  have he : ∀ j : ℕ, ((cayleyOddEsymm h j : ℚ) : K) =
      MvPolynomial.eval z (MvPolynomial.esymm (Fin m) K j) := by
    intro j
    rw [esymm_eq_coeff_of_eq_C_mul_prod (2 : K) (by norm_num) z Q hQ_fac j]
    dsimp only [cayleyOddEsymm]
    by_cases hj : j ≤ m
    · rw [ite_eq_left hj, ite_eq_left hj, hQ_coeff (m - j), ite_eq_left (Nat.sub_le m j),
        Nat.sub_sub_self hj]
      push_cast
      have h2 : (2 : K) ≠ 0 := by norm_num
      field_simp [h2]
    · rw [ite_eq_right hj, ite_eq_right hj, Rat.cast_zero]
  rw [sum_pow_eq_newtonPowerSum z (cayleyOddEsymm h) he h]

/-- Exact rational evaluation of `cotPowerSum (2 * h) ω` in any field `K` of characteristic `0`
with a primitive `2 * h`-th root of unity `ω`: `cotPowerSum (2 * h) ω = (cotPowerSumRat h : K)`.
In particular, `cotPowerSum (2 * h) ω` is a rational number independent of the choice of `ω`. -/
theorem cotPowerSum_eq_rat {K : Type*} [Field K] [CharZero K] {h : ℕ} (hh : 0 < h) {ω : K}
    (hω : IsPrimitiveRoot ω (2 * h)) :
    cotPowerSum (2 * h) ω = (cotPowerSumRat h : K) := by
  rw [cotPowerSum_def]
  have hdiv : 2 * h / 2 = h := Nat.mul_div_right h (by decide : 0 < 2)
  rw [hdiv]
  set S := (Finset.Ioo 0 (2 * h)).filter (fun r ↦ r ≠ h)
  rw [← Finset.sum_filter_add_sum_filter_not S Even]
  have hnot_even : S.filter (fun r ↦ ¬ Even r) = S.filter Odd := by
    ext r; simp [Nat.not_even_iff_odd]
  rw [hnot_even]
  have heven_sum :
      (∑ r ∈ S.filter Even, (-1 : K) ^ r * ((1 + ω ^ r) / (1 - ω ^ r)) ^ (2 * h)) =
        ∑ r ∈ S.filter Even, ((1 + ω ^ r) / (1 - ω ^ r)) ^ (2 * h) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2.neg_one_pow, one_mul]
  have hodd_sum :
      (∑ r ∈ S.filter Odd, (-1 : K) ^ r * ((1 + ω ^ r) / (1 - ω ^ r)) ^ (2 * h)) =
        -(∑ r ∈ S.filter Odd, ((1 + ω ^ r) / (1 - ω ^ r)) ^ (2 * h)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2.neg_one_pow, neg_one_mul]
  rw [heven_sum, hodd_sum, ← sub_eq_add_neg, sum_even_cayley_pow_eq_newton hh hω,
    sum_odd_cayley_pow_eq_newton hh hω]
  dsimp only [cotPowerSumRat]
  push_cast
  rfl

/-- Rational formula for `wangSunSumDelta k ζ` in any characteristic-zero field `K`:
`wangSunSumDelta k ζ` equals an explicit rational number (evaluated via `cotPowerSumRat`),
independent of the choice of primitive `2 * k`-th root of unity `ζ`. -/
theorem wangSunSumDelta_eq_rat {K : Type*} [Field K] [CharZero K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) :
    wangSunSumDelta k ζ =
      ((∑ v : (ZMod (2 * k))ˣ,
        ((Equiv.Perm.sign
            (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k))
              (affineElem 0 v)) : ℤ) : ℚ) *
          if Even (2 * k / sigmaParam k v) then -((2 * k / sigmaParam k v : ℕ) : ℚ)
          else
            ((2 * k / sigmaParam k v : ℕ) : ℚ) *
              cotPowerSumRat (sigmaParam k v / 2) : ℚ) : K) := by
  rw [wangSunSumDelta_eq_sum_units hζ]
  push_cast
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  split_ifs with heven
  · push_cast; rfl
  · push_cast
    congr 1
    have hs_pos : 0 < sigmaParam k v := sigmaParam_pos k v
    have h2k_pos : 0 < 2 * k := Nat.pos_of_ne_zero NeZero.out
    have hsm : sigmaParam k v * (2 * k / sigmaParam k v) = 2 * k :=
      Nat.mul_div_cancel' (sigmaParam_dvd k v)
    obtain ⟨h, hh_eq⟩ := two_dvd_sigmaParam k v
    have hh_pos : 0 < h := by omega
    have hω : IsPrimitiveRoot (ζ ^ (2 * k / sigmaParam k v)) (2 * h) :=
      hh_eq ▸ hζ.pow h2k_pos (hsm.symm.trans (mul_comm _ _))
    have hdiv2 : (2 * h) / 2 = h := Nat.mul_div_right h (by decide : 0 < 2)
    rw [hh_eq, hdiv2]
    exact cotPowerSum_eq_rat hh_pos (hh_eq ▸ hω)

end NewtonCayleyEvaluation

end Papers.arxiv_2207_14495
