module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manish K Gupta, "On Modular Gray Map", arXiv:2210.16165 (v1), https://arxiv.org/abs/2210.16165.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2210_16165.MinimumWeight

import Mathlib.Algebra.Field.ZMod

/-!
# Finite `p`-adic Digits and Carlet's Generalized Gray Map

This module formalizes finite base-`p` digit expansions over `ZMod (p ^ s)` and Carlet's
generalized Gray map from `ZMod (p ^ s)` (and coordinatewise from `ι → ZMod (p ^ s)`) to `p`-ary
words, proving digit reconstruction and uniqueness, the homogeneous-to-Hamming distance and weight
isometry properties, injectivity, the `s = 2` specialization of van Asch and van Tilborg, and
preservation of code cardinality and minimum distance.

## Main declarations

* **Finite `p`-adic digits**: `Papers.arxiv_2210_16165.padicDigit`,
  `Papers.arxiv_2210_16165.sum_fin_padicDigit_val_mul_pow`,
  `Papers.arxiv_2210_16165.padicDigit_eq_of_eq_sum`,
  `Papers.arxiv_2210_16165.padicDigit_eq_of_natCast_sum_eq`,
  `Papers.arxiv_2210_16165.dvd_val_pow_pred_iff_forall_padicDigit_eq`.
* **Coordinatewise Carlet Gray map**: `Papers.arxiv_2210_16165.carletGrayCoord`,
  `Papers.arxiv_2210_16165.carletGrayCoord_apply`,
  `Papers.arxiv_2210_16165.hammingDist_carletGrayCoord`,
  `Papers.arxiv_2210_16165.hammingNorm_carletGrayCoord`,
  `Papers.arxiv_2210_16165.carletGrayCoord_injective`,
  `Papers.arxiv_2210_16165.carletGrayCoord_two_exp`,
  `Papers.arxiv_2210_16165.carletGrayCoord_two_exp_add_mul`.
* **Vector Carlet Gray map and code parameters**: `Papers.arxiv_2210_16165.carletGray`,
  `Papers.arxiv_2210_16165.carletGray_apply`,
  `Papers.arxiv_2210_16165.hammingDist_carletGray`,
  `Papers.arxiv_2210_16165.hammingNorm_carletGray`,
  `Papers.arxiv_2210_16165.carletGray_injective`,
  `Papers.arxiv_2210_16165.natCard_image_carletGray`,
  `Papers.arxiv_2210_16165.hammingMinDist_image_carletGray`,
  `Papers.arxiv_2210_16165.hammingMinDist_image_carletGray_addSubgroup`.

## Source correspondence

All references are to `mgray.tex` (`arXiv:2210.16165v1`):
* Section 2 (Preliminaries and Notations, lines 204–222): finite `p`-adic expansion of elements
  of `ZMod (p ^ s)`, Carlet's generalized Gray map `γ_g` and `γ`, its homogeneous-to-Hamming
  isometry and code-image properties, and the `s = 2` specialization of van Asch and van Tilborg.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_16165

/-! ### `p`-adic digit expansion -/

section PadicDigits

/-- The `i`-th base-`p` digit of `u : ZMod (p ^ s)` as an element of `ZMod p`. -/
def padicDigit (p s : ℕ) (u : ZMod (p ^ s)) (i : ℕ) : ZMod p :=
  ((u.val / p ^ i : ℕ) : ZMod p)

theorem padicDigit_def (p s : ℕ) (u : ZMod (p ^ s)) (i : ℕ) :
    padicDigit p s u i = ((u.val / p ^ i : ℕ) : ZMod p) := (rfl)

@[simp]
theorem padicDigit_zero (p s i : ℕ) : padicDigit p s (0 : ZMod (p ^ s)) i = 0 := by
  simp [padicDigit_def]

@[simp]
theorem padicDigit_val (p s : ℕ) (u : ZMod (p ^ s)) (i : ℕ) :
    (padicDigit p s u i).val = (u.val / p ^ i) % p :=
  ZMod.val_natCast p (u.val / p ^ i)

private lemma sum_range_div_mod_mul_pow {p : ℕ} (hp : 0 < p) :
    ∀ s n : ℕ, n < p ^ s → ∑ i ∈ Finset.range s, ((n / p ^ i) % p) * p ^ i = n
  | 0, n, hn => by
    have : n = 0 := Nat.lt_one_iff.mp (by simpa using hn)
    simp [this]
  | s + 1, n, hn => by
    rw [Finset.sum_range_succ']
    have hdiv : n / p < p ^ s := by
      rw [pow_succ'] at hn
      exact Nat.div_lt_of_lt_mul hn
    have ih := sum_range_div_mod_mul_pow hp s (n / p) hdiv
    have hshift : ∑ i ∈ Finset.range s, ((n / p ^ (i + 1)) % p) * p ^ (i + 1) =
        (∑ i ∈ Finset.range s, (((n / p) / p ^ i) % p) * p ^ i) * p := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [hshift, ih, pow_zero, Nat.div_one, mul_one, add_comm, mul_comm (n / p) p,
      Nat.mod_add_div]

/-- Reconstruction of `u.val` from its `s` base-`p` digits. -/
theorem sum_fin_padicDigit_val_mul_pow {p s : ℕ} [hp : Fact p.Prime] (u : ZMod (p ^ s)) :
    ∑ i : Fin s, (padicDigit p s u i.val).val * p ^ i.val = u.val := by
  have hnz : NeZero (p ^ s) := ⟨pow_ne_zero s hp.out.ne_zero⟩
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (padicDigit p s u i).val * p ^ i)]
  simp only [padicDigit_val]
  exact sum_range_div_mod_mul_pow hp.out.pos s u.val (ZMod.val_lt u)

private lemma sum_fin_val_mul_pow_lt {p : ℕ} [hp : Fact p.Prime] :
    ∀ s (d : Fin s → ZMod p), ∑ i : Fin s, (d i).val * p ^ i.val < p ^ s
  | 0, _ => by simp
  | s + 1, d => by
    have hnz : NeZero p := ⟨hp.out.ne_zero⟩
    have ih : ∑ i : Fin s, (d i.succ).val * p ^ i.val < p ^ s :=
      sum_fin_val_mul_pow_lt s (fun i ↦ d i.succ)
    have h0 : (d 0).val < p := ZMod.val_lt (d 0)
    rw [Fin.sum_univ_succ]
    have hshift : ∑ i : Fin s, (d i.succ).val * p ^ i.succ.val =
        p * ∑ i : Fin s, (d i.succ).val * p ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    rw [Fin.val_zero, pow_zero, mul_one, hshift, pow_succ']
    have h1 : ∑ i : Fin s, (d i.succ).val * p ^ i.val + 1 ≤ p ^ s := ih
    calc
      (d 0).val + p * ∑ i : Fin s, (d i.succ).val * p ^ i.val
          < p + p * ∑ i : Fin s, (d i.succ).val * p ^ i.val := Nat.add_lt_add_right h0 _
      _ = p * (∑ i : Fin s, (d i.succ).val * p ^ i.val + 1) := by ring
      _ ≤ p * p ^ s := Nat.mul_le_mul_left p h1

private lemma sum_fin_val_mul_pow_injective {p : ℕ} [hp : Fact p.Prime] :
    ∀ s {d₁ d₂ : Fin s → ZMod p},
      ∑ i : Fin s, (d₁ i).val * p ^ i.val = ∑ i : Fin s, (d₂ i).val * p ^ i.val → d₁ = d₂
  | 0, _, _, _ => funext fun i ↦ i.elim0
  | s + 1, d₁, d₂, h => by
    have hnz : NeZero p := ⟨hp.out.ne_zero⟩
    have hlt₁ : (d₁ 0).val < p := ZMod.val_lt (d₁ 0)
    have hlt₂ : (d₂ 0).val < p := ZMod.val_lt (d₂ 0)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    have hrewrite (d : Fin (s + 1) → ZMod p) :
        (d 0).val * p ^ (0 : Fin (s + 1)).val + ∑ i : Fin s, (d i.succ).val * p ^ i.succ.val =
          (d 0).val + p * ∑ i : Fin s, (d i.succ).val * p ^ i.val := by
      rw [Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    rw [hrewrite d₁, hrewrite d₂] at h
    have hd0_val : (d₁ 0).val = (d₂ 0).val := by
      have hmod := congrArg (· % p) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] using hmod
    have hd0 : d₁ 0 = d₂ 0 := ZMod.val_injective p hd0_val
    have htail : ∑ i : Fin s, (d₁ i.succ).val * p ^ i.val =
        ∑ i : Fin s, (d₂ i.succ).val * p ^ i.val := by
      have hdiv := congrArg (· / p) h
      simpa [Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt hlt₁,
        Nat.div_eq_of_lt hlt₂] using hdiv
    have hsucc : (fun i : Fin s ↦ d₁ i.succ) = (fun i : Fin s ↦ d₂ i.succ) :=
      sum_fin_val_mul_pow_injective s htail
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact hd0
    · exact congrFun hsucc j

/-- Uniqueness of the base-`p` digit expansion of `u : ZMod (p ^ s)` from a digit sum equal to
`u.val`. -/
theorem padicDigit_eq_of_eq_sum {p s : ℕ} [Fact p.Prime] {u : ZMod (p ^ s)}
    {d : Fin s → ZMod p} (hd : ∑ i : Fin s, (d i).val * p ^ i.val = u.val) :
    ∀ i : Fin s, padicDigit p s u i.val = d i := by
  have heq : (fun i : Fin s ↦ padicDigit p s u i.val) = d :=
    sum_fin_val_mul_pow_injective s ((sum_fin_padicDigit_val_mul_pow u).trans hd.symm)
  exact fun i ↦ congrFun heq i

/-- Uniqueness of the base-`p` digit expansion of `u : ZMod (p ^ s)` from a modular digit sum
equal to `u`. -/
theorem padicDigit_eq_of_natCast_sum_eq {p s : ℕ} [Fact p.Prime] {u : ZMod (p ^ s)}
    {d : Fin s → ZMod p}
    (hd : ((∑ i : Fin s, (d i).val * p ^ i.val : ℕ) : ZMod (p ^ s)) = u) :
    ∀ i : Fin s, padicDigit p s u i.val = d i := by
  apply padicDigit_eq_of_eq_sum
  have hlt := sum_fin_val_mul_pow_lt s d
  have hval := congrArg ZMod.val hd
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval

/-- Two elements `u, v : ZMod (p ^ s)` (`1 ≤ s`) differ by a multiple of `p ^ (s - 1)` if and
only if their first `s - 1` base-`p` digits agree. -/
theorem dvd_val_pow_pred_iff_forall_padicDigit_eq {p s : ℕ} [hp : Fact p.Prime] (hs : 1 ≤ s)
    (u v : ZMod (p ^ s)) :
    p ^ (s - 1) ∣ (u - v).val ↔
      ∀ i : Fin (s - 1), padicDigit p s u i.val = padicDigit p s v i.val := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs
  rw [add_comm] at hk
  subst hk
  simp only [Nat.add_sub_cancel]
  have hpow_dvd : p ^ k ∣ p ^ (k + 1) := Nat.pow_dvd_pow p (Nat.le_succ k)
  let π : ZMod (p ^ (k + 1)) →+* ZMod (p ^ k) := ZMod.castHom hpow_dvd (ZMod (p ^ k))
  have hnz : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.out.ne_zero⟩
  have hker (w : ZMod (p ^ (k + 1))) : p ^ k ∣ w.val ↔ π w = 0 := by
    rw [← ZMod.natCast_eq_zero_iff w.val (p ^ k), ZMod.natCast_val, ZMod.castHom_apply]
  have hval_split (w : ZMod (p ^ (k + 1))) :
      w.val = (∑ i : Fin k, (padicDigit p (k + 1) w i.val).val * p ^ i.val) +
        (padicDigit p (k + 1) w k).val * p ^ k := by
    have hsum := sum_fin_padicDigit_val_mul_pow w
    rw [Fin.sum_univ_castSucc] at hsum
    simpa [Fin.val_castSucc, Fin.val_last] using hsum.symm
  have hπ_eq (w : ZMod (p ^ (k + 1))) :
      π w = ((∑ i : Fin k, (padicDigit p (k + 1) w i.val).val * p ^ i.val : ℕ) :
        ZMod (p ^ k)) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, hval_split w]
    push_cast
    rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero]
  rw [hker, map_sub, sub_eq_zero, hπ_eq u, hπ_eq v]
  have hlt_u := sum_fin_val_mul_pow_lt k (fun i : Fin k ↦ padicDigit p (k + 1) u i.val)
  have hlt_v := sum_fin_val_mul_pow_lt k (fun i : Fin k ↦ padicDigit p (k + 1) v i.val)
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_u,
      Nat.mod_eq_of_lt hlt_v] at hval
    have hfun := sum_fin_val_mul_pow_injective k hval
    exact fun i ↦ congrFun hfun i
  · intro h
    have hval : ∑ i : Fin k, (padicDigit p (k + 1) u i.val).val * p ^ i.val =
        ∑ i : Fin k, (padicDigit p (k + 1) v i.val).val * p ^ i.val :=
      Finset.sum_congr rfl fun i _ ↦ by rw [h i]
    rw [hval]

end PadicDigits

/-! ### Carlet's generalized Gray map -/

section CarletGray

/-- Carlet's coordinatewise generalized Gray map `γ_g` from `ZMod (p ^ s)` to functions
`(Fin (s - 1) → ZMod p) → ZMod p`. -/
def carletGrayCoord (p s : ℕ) (u : ZMod (p ^ s)) : (Fin (s - 1) → ZMod p) → ZMod p :=
  fun y ↦ padicDigit p s u (s - 1) + ∑ i : Fin (s - 1), padicDigit p s u i.val * y i

theorem carletGrayCoord_def (p s : ℕ) (u : ZMod (p ^ s)) :
    carletGrayCoord p s u =
      fun y ↦ padicDigit p s u (s - 1) + ∑ i : Fin (s - 1), padicDigit p s u i.val * y i :=
  (rfl)

@[simp]
theorem carletGrayCoord_apply (p s : ℕ) (u : ZMod (p ^ s)) (y : Fin (s - 1) → ZMod p) :
    carletGrayCoord p s u y =
      padicDigit p s u (s - 1) + ∑ i : Fin (s - 1), padicDigit p s u i.val * y i := (rfl)

@[simp]
theorem carletGrayCoord_zero (p s : ℕ) :
    carletGrayCoord p s (0 : ZMod (p ^ s)) = 0 := by
  ext y
  simp

private lemma card_affine_hyperplane_ne_zero {p n : ℕ} [hp : Fact p.Prime]
    (a : Fin n → ZMod p) (c : ZMod p) (i₀ : Fin n) (ha : a i₀ ≠ 0) :
    (Finset.univ.filter fun y : Fin n → ZMod p ↦ c + ∑ i : Fin n, a i * y i ≠ 0).card =
      p ^ (n - 1) * (p - 1) := by
  classical
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  let f : (Fin n → ZMod p) → ZMod p := fun y ↦ c + ∑ i : Fin n, a i * y i
  let rest (z : {j : Fin n // j ≠ i₀} → ZMod p) : ZMod p :=
    ∑ k : Fin n, if hk : k = i₀ then 0 else a k * z ⟨k, hk⟩
  have hrest_eq (z : {j : Fin n // j ≠ i₀} → ZMod p) (g : Fin n → ZMod p)
      (hg : ∀ (k : Fin n) (hk : k ≠ i₀), g k = z ⟨k, hk⟩) :
      ∑ k ∈ Finset.univ.erase i₀, a k * g k = rest z := by
    dsimp [rest]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : (if hk : i₀ = i₀ then 0 else a i₀ * z ⟨i₀, hk⟩) = 0 := by simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ i₀ := Finset.ne_of_mem_erase hk
    split_ifs with h'
    · exact (hne h').elim
    · rw [hg k hne]
  have hzero_bij : ({j : Fin n // j ≠ i₀} → ZMod p) ≃ {y : Fin n → ZMod p // f y = 0} :=
    { toFun := fun z ↦
        ⟨fun j ↦ if h : j = i₀ then -(a i₀)⁻¹ * (c + rest z) else z ⟨j, h⟩, by
          simp only [f]
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ a i * _) (Finset.mem_univ i₀)]
          have hrest : ∑ k ∈ Finset.univ.erase i₀,
              a k * (if h : k = i₀ then -(a i₀)⁻¹ * (c + rest z) else z ⟨k, h⟩) = rest z := by
            refine hrest_eq z _ fun k hne ↦ ?_
            split_ifs with h'
            · exact (hne h').elim
            · rfl
          rw [hrest]
          have hself : (if h : i₀ = i₀ then -(a i₀)⁻¹ * (c + rest z) else z ⟨i₀, h⟩) =
              -(a i₀)⁻¹ * (c + rest z) := by simp
          rw [hself]
          have hmul : a i₀ * (-(a i₀)⁻¹ * (c + rest z)) = -(c + rest z) := by
            rw [← mul_assoc, mul_neg, mul_inv_cancel₀ ha, neg_one_mul]
          rw [hmul]
          ring⟩
      invFun := fun y j ↦ y.1 j.1
      left_inv := fun z ↦ by
        ext j
        simp [j.2]
      right_inv := fun y ↦ by
        ext j
        by_cases hj : j = i₀
        · subst hj
          have hy := y.2
          simp only [f] at hy
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ a i * y.1 i) (Finset.mem_univ j)] at hy
          have hsum_y : ∑ k ∈ Finset.univ.erase j, a k * y.1 k = rest (fun i ↦ y.1 i.1) :=
            hrest_eq (fun i ↦ y.1 i.1) y.1 fun k _ ↦ rfl
          rw [hsum_y] at hy
          have hy' : a j * y.1 j = -(c + rest (fun i ↦ y.1 i.1)) := by
            linear_combination hy
          have hsolve : y.1 j = -(a j)⁻¹ * (c + rest (fun i ↦ y.1 i.1)) := by
            calc
              y.1 j = (a j)⁻¹ * (a j * y.1 j) := by
                rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
              _ = -(a j)⁻¹ * (c + rest (fun i ↦ y.1 i.1)) := by
                rw [hy']
                ring
          simpa using hsolve.symm
        · simp [hj] }
  have hcard_zero :
      (Finset.univ.filter fun y : Fin n → ZMod p ↦ f y = 0).card = p ^ (n - 1) := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr hzero_bij, Fintype.card_fun, ZMod.card,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hsplit : (Finset.univ.filter fun y : Fin n → ZMod p ↦ f y = 0).card +
      (Finset.univ.filter fun y : Fin n → ZMod p ↦ f y ≠ 0).card =
      (Finset.univ : Finset (Fin n → ZMod p)).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _ : Fin n → ZMod p, 1
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : f y = 0 <;> simp [hy]
    · simp
  have hcard_total : (Finset.univ : Finset (Fin n → ZMod p)).card = p ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hcard_zero, hcard_total] at hsplit
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt i₀.isLt)
  have hpow : p ^ n = p ^ (n - 1) * p := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow] at hsplit
  have h1p : 1 ≤ p := hp.out.pos
  zify [h1p] at hsplit ⊢
  linarith

/-- Carlet's coordinatewise Gray map is an isometry from the homogeneous metric on `ZMod (p ^ s)`
to the Hamming metric on `(Fin (s - 1) → ZMod p) → ZMod p`. -/
theorem hammingDist_carletGrayCoord {p s : ℕ} [hp : Fact p.Prime] (hs : 1 ≤ s)
    (u v : ZMod (p ^ s)) :
    hammingDist (carletGrayCoord p s u) (carletGrayCoord p s v) =
      homogeneousWeightCoord p s (u - v) := by
  classical
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  have hdist_filter :
      hammingDist (carletGrayCoord p s u) (carletGrayCoord p s v) =
        (Finset.univ.filter fun y : Fin (s - 1) → ZMod p ↦
          (padicDigit p s u (s - 1) - padicDigit p s v (s - 1)) +
            ∑ i : Fin (s - 1),
              (padicDigit p s u i.val - padicDigit p s v i.val) * y i ≠ 0).card := by
    change (Finset.univ.filter fun y : Fin (s - 1) → ZMod p ↦
        carletGrayCoord p s u y ≠ carletGrayCoord p s v y).card = _
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← sub_ne_zero]
    refine iff_of_eq (congrArg (· ≠ 0) ?_)
    simp only [carletGrayCoord_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hdist_filter]
  by_cases huv : u - v = 0
  · obtain rfl : u = v := sub_eq_zero.mp huv
    simp
  have hsub_ne : u - v ≠ 0 := huv
  by_cases hdvd : p ^ (s - 1) ∣ (u - v).val
  · have hdigits : ∀ i : Fin (s - 1), padicDigit p s u i.val = padicDigit p s v i.val :=
      (dvd_val_pow_pred_iff_forall_padicDigit_eq hs u v).mp hdvd
    have htop : padicDigit p s u (s - 1) ≠ padicDigit p s v (s - 1) := by
      intro htop_eq
      have hall : ∀ i : Fin s, padicDigit p s u i.val = padicDigit p s v i.val := by
        intro i
        by_cases hi : i.val < s - 1
        · exact hdigits ⟨i.val, hi⟩
        · have hi_eq : i.val = s - 1 := by omega
          simpa [hi_eq] using htop_eq
      have hval_eq : u.val = v.val := by
        rw [← sum_fin_padicDigit_val_mul_pow u, ← sum_fin_padicDigit_val_mul_pow v]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hall i]
      have hnz_ps : NeZero (p ^ s) := ⟨pow_ne_zero s hp.out.ne_zero⟩
      exact huv (sub_eq_zero.mpr (ZMod.val_injective (p ^ s) hval_eq))
    have hconst : padicDigit p s u (s - 1) - padicDigit p s v (s - 1) ≠ 0 :=
      sub_ne_zero.mpr htop
    have hsum0 (y : Fin (s - 1) → ZMod p) :
        ∑ i : Fin (s - 1), (padicDigit p s u i.val - padicDigit p s v i.val) * y i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hdigits i, sub_self, zero_mul]
    simp only [hsum0, add_zero]
    rw [Finset.filter_true_of_mem (fun _ _ ↦ hconst), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    simp [homogeneousWeightCoord_def, hsub_ne, hdvd]
  · have hnot_all : ¬ ∀ i : Fin (s - 1), padicDigit p s u i.val = padicDigit p s v i.val := by
      rwa [← dvd_val_pow_pred_iff_forall_padicDigit_eq hs u v]
    push Not at hnot_all
    obtain ⟨i₀, hi₀⟩ := hnot_all
    have hcard := card_affine_hyperplane_ne_zero
      (fun i : Fin (s - 1) ↦ padicDigit p s u i.val - padicDigit p s v i.val)
      (padicDigit p s u (s - 1) - padicDigit p s v (s - 1)) i₀ (sub_ne_zero.mpr hi₀)
    have hs2 : 2 ≤ s := by
      have hi₀_lt : i₀.val < s - 1 := i₀.isLt
      omega
    have hexp : s - 1 - 1 = s - 2 := by omega
    rw [hcard, hexp]
    simp [homogeneousWeightCoord_def, hsub_ne, hdvd]

/-- Carlet's coordinatewise Gray map preserves weight from the homogeneous weight on `ZMod (p ^ s)`
to the Hamming norm. -/
theorem hammingNorm_carletGrayCoord {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (u : ZMod (p ^ s)) :
    hammingNorm (carletGrayCoord p s u) = homogeneousWeightCoord p s u := by
  simpa only [← hammingDist_zero_right, carletGrayCoord_zero, sub_zero] using
    hammingDist_carletGrayCoord hs u 0

/-- Carlet's coordinatewise generalized Gray map is injective. -/
theorem carletGrayCoord_injective {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) :
    Function.Injective (carletGrayCoord p s) := by
  classical
  intro u v huv
  have hwt : homogeneousWeightCoord p s (u - v) = 0 := by
    rw [← hammingDist_carletGrayCoord hs u v, huv, hammingDist_self]
  exact sub_eq_zero.mp (homogeneousWeightCoord_eq_zero.mp hwt)

/-- Specialization of Carlet's coordinatewise generalized Gray map to `s = 2`, matching the map of
van Asch and van Tilborg from `ZMod (p ^ 2)` to `(Fin 1 → ZMod p) → ZMod p`. -/
theorem carletGrayCoord_two_exp (p : ℕ) (u : ZMod (p ^ 2)) (y : Fin 1 → ZMod p) :
    carletGrayCoord p 2 u y = ((u.val / p : ℕ) : ZMod p) + (u.val : ZMod p) * y 0 := by
  simp [carletGrayCoord_apply, padicDigit_def]

/-- Explicit evaluation of `carletGrayCoord p 2` on `(a.val + p * b.val : ZMod (p ^ 2))` for
`a, b : ZMod p` when `p` is prime, matching the van Asch–van Tilborg map
`a + p * b ↦ b + a * t`. -/
theorem carletGrayCoord_two_exp_add_mul {p : ℕ} [hp : Fact p.Prime] (a b : ZMod p)
    (y : Fin 1 → ZMod p) :
    carletGrayCoord p 2 ((a.val + p * b.val : ℕ) : ZMod (p ^ 2)) y = b + a * y 0 := by
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  have ha : a.val < p := ZMod.val_lt a
  have hb : b.val < p := ZMod.val_lt b
  have hlt : a.val + p * b.val < p ^ 2 := by
    have h1 : b.val + 1 ≤ p := hb
    calc
      a.val + p * b.val < p + p * b.val := Nat.add_lt_add_right ha _
      _ = p * (b.val + 1) := by ring
      _ ≤ p * p := Nat.mul_le_mul_left p h1
      _ = p ^ 2 := (sq p).symm
  rw [carletGrayCoord_two_exp, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
    Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt ha, zero_add,
    ZMod.natCast_zmod_val]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

/-- Carlet's generalized Gray map
`γ : (ι → ZMod (p ^ s)) → (ι × (Fin (s - 1) → ZMod p) → ZMod p)`, extending `carletGrayCoord`
coordinatewise. -/
def carletGray (p s : ℕ) {ι : Type*} (x : ι → ZMod (p ^ s)) :
    (ι × (Fin (s - 1) → ZMod p)) → ZMod p :=
  fun ⟨i, y⟩ ↦ carletGrayCoord p s (x i) y

theorem carletGray_def (p s : ℕ) {ι : Type*} (x : ι → ZMod (p ^ s))
    (q : ι × (Fin (s - 1) → ZMod p)) :
    carletGray p s x q = carletGrayCoord p s (x q.1) q.2 := (rfl)

@[simp]
theorem carletGray_apply (p s : ℕ) {ι : Type*} (x : ι → ZMod (p ^ s)) (i : ι)
    (y : Fin (s - 1) → ZMod p) :
    carletGray p s x (i, y) = carletGrayCoord p s (x i) y := (rfl)

@[simp]
theorem carletGray_zero (p s : ℕ) {ι : Type*} :
    carletGray p s (0 : ι → ZMod (p ^ s)) = 0 := by
  ext ⟨i, y⟩
  simp

/-- Carlet's generalized Gray map is an isometry from the homogeneous metric on `ι → ZMod (p ^ s)`
to the Hamming metric on `(ι × (Fin (s - 1) → ZMod p)) → ZMod p`. -/
theorem hammingDist_carletGray {p s : ℕ} {ι : Type*} [Fintype ι] [hp : Fact p.Prime] (hs : 1 ≤ s)
    (x y : ι → ZMod (p ^ s)) :
    hammingDist (carletGray p s x) (carletGray p s y) = homogeneousDist p s x y := by
  classical
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  have hsplit :
      hammingDist (carletGray p s x) (carletGray p s y) =
        ∑ i : ι, hammingDist (carletGrayCoord p s (x i)) (carletGrayCoord p s (y i)) := by
    simp only [hammingDist, Finset.card_filter]
    rw [Fintype.sum_prod_type]
    rfl
  rw [hsplit, homogeneousDist_def, homogeneousWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact hammingDist_carletGrayCoord hs (x i) (y i)

/-- Carlet's generalized Gray map preserves weight from the homogeneous weight to the Hamming
norm. -/
theorem hammingNorm_carletGray {p s : ℕ} {ι : Type*} [Fintype ι] [Fact p.Prime] (hs : 1 ≤ s)
    (x : ι → ZMod (p ^ s)) :
    hammingNorm (carletGray p s x) = homogeneousWeight p s x := by
  simpa only [← hammingDist_zero_right, carletGray_zero, homogeneousDist_zero_right] using
    hammingDist_carletGray hs x 0

/-- Carlet's generalized Gray map is injective. -/
theorem carletGray_injective {p s : ℕ} {ι : Type*} [Fact p.Prime] (hs : 1 ≤ s) :
    Function.Injective (carletGray p s (ι := ι)) := by
  intro x y hxy
  ext i
  exact carletGrayCoord_injective hs (funext fun z ↦ congrFun hxy ⟨i, z⟩)

/-- Carlet's generalized Gray map preserves code cardinality. -/
theorem natCard_image_carletGray {p s : ℕ} {ι : Type*} [Fact p.Prime] (hs : 1 ≤ s)
    (C : Set (ι → ZMod (p ^ s))) :
    Nat.card (carletGray p s '' C) = Nat.card C :=
  Nat.card_image_of_injective (carletGray_injective hs) C

/-- The image of a code `C` under Carlet's generalized Gray map has minimum Hamming distance equal
to the infimum pairwise homogeneous distance between distinct codewords of `C`. -/
theorem hammingMinDist_image_carletGray {p s : ℕ} {ι : Type*} [Fintype ι] [hp : Fact p.Prime]
    (hs : 1 ≤ s) (C : Set (ι → ZMod (p ^ s))) :
    Set.hammingMinDist (carletGray p s '' C) =
      sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ homogeneousDist p s x y = d} := by
  classical
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  have heq : {d | ∃ f ∈ carletGray p s '' C, ∃ g ∈ carletGray p s '' C,
        f ≠ g ∧ hammingDist f g = d} =
      {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ homogeneousDist p s x y = d} := by
    ext d
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hd⟩
      have hxy : x ≠ y := fun h ↦ hne (congrArg _ h)
      exact ⟨x, hx, y, hy, hxy, (hammingDist_carletGray hs x y).symm.trans hd⟩
    · rintro ⟨x, hx, y, hy, hxy, hd⟩
      exact ⟨carletGray p s x, Set.mem_image_of_mem _ hx,
        carletGray p s y, Set.mem_image_of_mem _ hy,
        (carletGray_injective hs).ne hxy, (hammingDist_carletGray hs x y).trans hd⟩
  rw [Set.hammingMinDist_def, heq]

/-- The image of an additive code `C` over `ZMod (p ^ s)` under Carlet's generalized Gray map has
minimum Hamming distance equal to the minimum homogeneous weight of `C`. -/
theorem hammingMinDist_image_carletGray_addSubgroup {p s : ℕ} {ι : Type*} [Fintype ι]
    [Fact p.Prime] (hs : 1 ≤ s) (C : AddSubgroup (ι → ZMod (p ^ s))) :
    Set.hammingMinDist (carletGray p s '' (C : Set (ι → ZMod (p ^ s)))) =
      homogeneousMinWeight p s (C : Set (ι → ZMod (p ^ s))) := by
  rw [hammingMinDist_image_carletGray hs (C : Set (ι → ZMod (p ^ s))),
    homogeneousMinWeight_eq_sInf_homogeneousDist]
  simp only [SetLike.mem_coe]

end CarletGray

end Papers.arxiv_2210_16165
