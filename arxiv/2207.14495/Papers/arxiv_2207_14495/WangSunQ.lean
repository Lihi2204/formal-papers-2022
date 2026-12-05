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

public import Papers.arxiv_2207_14495.Quasipolarities

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Wang–Sun Formula for Quasipolarities in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$

Proofs of the main theorems of Octavio A. Agustín-Aquino,
*Wang-Sun Formula in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$* (`arXiv:2207.14495`,
2022-07-29; compiled source `sun_sums.tex`), Section 2: the
vanishing of the Wang–Sun sum over quasipolarities $Q_k$ for odd $k$, the exact evaluation of
each individual summand $\prod_{j=0}^{2k-1} \frac{1 + \zeta^{j - \pi(j)}}{1 - \zeta^{j - \pi(j)}}$
in terms of tritone-freeness (proving Conjecture 1), and the general closed formula
$[2 \mid k](|Q_{2k}| - |Q_k|) = [2 \mid k](s_1^*(2k) - s_1^*(k))$.

## Main declarations

- `Papers.arxiv_2207_14495.exists_sub_smul_eq_half_iff`: a quasipolarity $\pi \in Q_k$ admits
  $j \in \mathbb{Z}/2k\mathbb{Z}$ with $j - \pi(j) = k$ if and only if
  $\tau(\pi.\mathrm{right}) / 2$ is odd.
- `Papers.arxiv_2207_14495.exists_sub_smul_eq_half_of_odd`: for odd $k$, every quasipolarity
  $\pi \in Q_k$ has some $j \in \mathbb{Z}/2k\mathbb{Z}$ with $j - \pi(j) = k$.
- `Papers.arxiv_2207_14495.wangSunTerm_eq_zero_of_exists_tritone`: if $j - \pi(j) = k$ for some
  $j$, then the Wang–Sun summand vanishes.
- `Papers.arxiv_2207_14495.wangSunTerm_eq_one_of_forall_ne_tritone`: if $j - \pi(j) \neq k$ for
  all $j \in \mathbb{Z}/2k\mathbb{Z}$, then the Wang–Sun summand equals $1$.
- `Papers.arxiv_2207_14495.wangSunSumQ_of_odd`: for odd $k$ and a primitive $2k$-th root of
  unity $\zeta$, the Wang–Sun sum over $Q_k$ equals $0$.
- `Papers.arxiv_2207_14495.wangSunSumQ_eq_sum_indicator`: for every $k \neq 0$ and primitive
  $2k$-th root of unity $\zeta$, the Wang–Sun sum over $Q_k$ equals the number of tritone-free
  quasipolarities in $Q_k$.
- `Papers.arxiv_2207_14495.wangSunSumQ_eq_ite_card_sub` and
  `Papers.arxiv_2207_14495.wangSunSumQ_eq_ite_unitarySigma_sub`: for every $k \neq 0$ and
  primitive $2k$-th root of unity $\zeta$, the Wang–Sun sum over $Q_k$ equals
  $[2 \mid k](|Q_{2k}| - |Q_k|) = [2 \mid k](s_1^*(2k) - s_1^*(k))$.

## Source correspondence

- `sun_sums.tex`, Section 2:
  -  (Theorem 1): `wangSunSumQ_of_odd`
  -  (Conjecture 1, proved): `wangSunSumQ_eq_sum_indicator`
  -  (Theorem 2): `wangSunSumQ_eq_ite_card_sub`,
    `wangSunSumQ_eq_ite_unitarySigma_sub`
  - Table 1: verified in `Papers.arxiv_2207_14495.Computations`

## Formalization Notes

None for the theorem statements. Note that the displayed products in ,
, and  write upper index `n-1` where the proof prose
explicitly clarifies `0 ≤ j ≤ 2k - 1` (i.e., `n = 2k`), and Section 4 swaps the words "even" and
"odd" in informal prose summarizing Theorems 1 and 2; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_14495

open TauCeti

section TritoneCharacterization

/-- For `g ∈ quasipolarities k`, there exists `j : ZMod (2 * k)` with `j - g • j = k` if and only
if `sigmaParam k g.right ∣ ((k : ZMod (2 * k)) + g.left.toAdd).val`. -/
theorem exists_sub_smul_eq_half_iff_sigmaParam_dvd {k : ℕ} [NeZero k]
    (g : AffineGroup (ZMod (2 * k))) :
    (∃ j : ZMod (2 * k), j - g • j = (k : ZMod (2 * k))) ↔
      sigmaParam k g.right ∣ ((k : ZMod (2 * k)) + g.left.toAdd).val := by
  have hkpos : 0 < 2 * k := Nat.pos_of_ne_zero NeZero.out
  have heq : (∃ j : ZMod (2 * k), j - g • j = (k : ZMod (2 * k))) ↔
      ∃ j : ZMod (2 * k), ((g.right : ZMod (2 * k)) - 1) * j =
        -((k : ZMod (2 * k)) + g.left.toAdd) := by
    refine exists_congr fun j ↦ ?_
    rw [← affineElem_left_right g, affineElem_smul, left_affineElem, right_affineElem, toAdd_ofAdd]
    constructor <;> intro hj
    · calc
        ((g.right : ZMod (2 * k)) - 1) * j =
            -(j - ((g.right : ZMod (2 * k)) * j + g.left.toAdd)) - g.left.toAdd := by ring
        _ = -(k : ZMod (2 * k)) - g.left.toAdd := by rw [hj]
        _ = -((k : ZMod (2 * k)) + g.left.toAdd) := by ring
    · calc
        j - ((g.right : ZMod (2 * k)) * j + g.left.toAdd) =
            -(((g.right : ZMod (2 * k)) - 1) * j) - g.left.toAdd := by ring
        _ = -(-((k : ZMod (2 * k)) + g.left.toAdd)) - g.left.toAdd := by rw [hj]
        _ = (k : ZMod (2 * k)) := by ring
  have hneg : (∃ j : ZMod (2 * k), ((g.right : ZMod (2 * k)) - 1) * j =
        -((k : ZMod (2 * k)) + g.left.toAdd)) ↔
      ∃ j : ZMod (2 * k), ((g.right : ZMod (2 * k)) - 1) * j =
        (k : ZMod (2 * k)) + g.left.toAdd :=
    ⟨fun ⟨j, hj⟩ ↦ ⟨-j, by rw [mul_neg, hj, neg_neg]⟩,
      fun ⟨j, hj⟩ ↦ ⟨-j, by rw [mul_neg, hj]⟩⟩
  rw [heq, hneg, sigmaParam_def, ZMod.exists_mul_eq_iff hkpos]

/-- Helper: in `ZMod n`, `d ∣ a.val` iff `(d : ℤ) ∣ z` for any `z : ℤ` with `(z : ZMod n) = a`,
whenever `d ∣ n`. -/
private lemma dvd_zmod_val_iff_int_dvd {n d : ℕ} [NeZero n] {a : ZMod n} {z : ℤ}
    (hd : d ∣ n) (hz : (z : ZMod n) = a) : d ∣ a.val ↔ (d : ℤ) ∣ z := by
  have hdiff : (n : ℤ) ∣ (a.val : ℤ) - z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, hz, sub_self]
  have hd_diff : (d : ℤ) ∣ (a.val : ℤ) - z := (Int.natCast_dvd_natCast.mpr hd).trans hdiff
  constructor
  · intro h
    have h1 := dvd_sub (Int.natCast_dvd_natCast.mpr h) hd_diff
    simpa only [sub_sub_cancel] using h1
  · intro h
    have h1 := dvd_add hd_diff h
    rw [sub_add_cancel] at h1
    exact Int.natCast_dvd_natCast.mp h1

/-- Exact tritone characterization for quasipolarities: `g ∈ quasipolarities k` admits a tritone
pair `j - g • j = k` in `ZMod (2 * k)` if and only if `Odd (tauParam k g.right / 2)`. -/
theorem exists_sub_smul_eq_half_iff {k : ℕ} [NeZero k] {g : AffineGroup (ZMod (2 * k))}
    (hg : g ∈ quasipolarities k) :
    (∃ j : ZMod (2 * k), j - g • j = (k : ZMod (2 * k))) ↔ Odd (tauParam k g.right / 2) := by
  rw [exists_sub_smul_eq_half_iff_sigmaParam_dvd]
  obtain ⟨_, _, hk_eq, hdiv_eq⟩ := quasipolarity_unitary_params hg
  obtain ⟨q, hq⟩ := exists_int_left_eq_of_mem_quasipolarities hg
  set I₁ := sigmaParam k g.right / 2
  set I₂ := tauParam k g.right / 2
  have hσ_eq : sigmaParam k g.right = 2 * I₁ :=
    (Nat.mul_div_cancel' (two_dvd_sigmaParam k g.right)).symm
  have hI₁_pos : 0 < I₁ := by
    have hpos := sigmaParam_pos k g.right
    omega
  have hz : (((k : ℤ) + (sigmaParam k g.right : ℤ) * q + (I₁ : ℤ) : ℤ) : ZMod (2 * k)) =
      (k : ZMod (2 * k)) + g.left.toAdd := by
    rw [hq, hdiv_eq]
    push_cast
    ring
  rw [dvd_zmod_val_iff_int_dvd (sigmaParam_dvd k g.right) hz]
  have hsum_eq : (k : ℤ) + (sigmaParam k g.right : ℤ) * q + (I₁ : ℤ) =
      (sigmaParam k g.right : ℤ) * q + (I₁ : ℤ) * ((I₂ : ℤ) + 1) := by
    have hk_int : (k : ℤ) = (I₁ : ℤ) * (I₂ : ℤ) := by exact_mod_cast hk_eq.symm
    rw [hk_int]
    ring
  rw [hsum_eq, dvd_add_right (dvd_mul_right _ q), hσ_eq]
  have hmul : (((2 * I₁ : ℕ) : ℤ) ∣ (I₁ : ℤ) * ((I₂ : ℤ) + 1)) ↔
      (2 : ℤ) ∣ (I₂ : ℤ) + 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℤ) (I₁ : ℤ)]
    exact mul_dvd_mul_iff_left (by exact_mod_cast hI₁_pos.ne')
  rw [hmul]
  have h2_nat : ((2 : ℤ) ∣ (I₂ : ℤ) + 1) ↔ 2 ∣ I₂ + 1 := by
    exact_mod_cast (Int.natCast_dvd_natCast (m := 2) (n := I₂ + 1))
  rw [h2_nat]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by omega⟩

/-- Equivalent negative form: `g ∈ quasipolarities k` is tritone-free (`∀ j, j - g • j ≠ k`) if
and only if `Even (tauParam k g.right / 2)`. -/
theorem forall_sub_smul_ne_half_iff {k : ℕ} [NeZero k] {g : AffineGroup (ZMod (2 * k))}
    (hg : g ∈ quasipolarities k) :
    (∀ j : ZMod (2 * k), j - g • j ≠ (k : ZMod (2 * k))) ↔ Even (tauParam k g.right / 2) := by
  rw [← not_exists, exists_sub_smul_eq_half_iff hg, Nat.not_odd_iff_even]

/-- When `k` is odd, every quasipolarity `g ∈ quasipolarities k` has a tritone pair
`j - g • j = k`. -/
theorem exists_sub_smul_eq_half_of_odd {k : ℕ} [NeZero k] (hk : Odd k)
    {g : AffineGroup (ZMod (2 * k))} (hg : g ∈ quasipolarities k) :
    ∃ j : ZMod (2 * k), j - g • j = (k : ZMod (2 * k)) := by
  rw [exists_sub_smul_eq_half_iff hg]
  obtain ⟨_, hI₂_mem, _, _⟩ := quasipolarity_unitary_params hg
  exact hk.of_dvd_nat (Nat.mem_unitaryDivisors.mp hI₂_mem).1

/-- For any tritone-free quasipolarity `g ∈ quasipolarities k`, `sigmaParam k g.right ∣ k`, so
there exists a shift `j₀ : ZMod (2 * k)` with `((g.right : ZMod (2 * k)) - 1) * j₀ = -k`
(equivalently, shifting `j ↦ j + j₀` translates `j - g • j` by `k`). -/
theorem exists_shift_sub_smul_eq_add_half {k : ℕ} [NeZero k] {g : AffineGroup (ZMod (2 * k))}
    (hg : g ∈ quasipolarities k) (hno : ∀ j : ZMod (2 * k), j - g • j ≠ (k : ZMod (2 * k))) :
    ∃ j₀ : ZMod (2 * k), ∀ j : ZMod (2 * k),
      (j + j₀) - g • (j + j₀) = (j - g • j) + (k : ZMod (2 * k)) := by
  have hI₂_even : Even (tauParam k g.right / 2) := (forall_sub_smul_ne_half_iff hg).mp hno
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hI₂_even
  obtain ⟨_, _, hk_eq, _⟩ := quasipolarity_unitary_params hg
  have hσ_dvd_k : sigmaParam k g.right ∣ k := by
    have hσ_eq : sigmaParam k g.right = 2 * (sigmaParam k g.right / 2) :=
      (Nat.mul_div_cancel' (two_dvd_sigmaParam k g.right)).symm
    refine ⟨m, ?_⟩
    calc
      k = (sigmaParam k g.right / 2) * (tauParam k g.right / 2) := hk_eq.symm
      _ = (sigmaParam k g.right / 2) * (2 * m) := by rw [hm]
      _ = (2 * (sigmaParam k g.right / 2)) * m := by ring
      _ = sigmaParam k g.right * m := by rw [← hσ_eq]
  have hk_lt : k < 2 * k := by
    have hkpos : 0 < k := Nat.pos_of_ne_zero NeZero.out
    omega
  have hk_val : ((k : ZMod (2 * k))).val = k := ZMod.val_natCast_of_lt hk_lt
  have hsol : ∃ j₀ : ZMod (2 * k),
      ((g.right : ZMod (2 * k)) - 1) * j₀ = (k : ZMod (2 * k)) := by
    rw [ZMod.exists_mul_eq_iff (Nat.pos_of_ne_zero NeZero.out), hk_val, ← sigmaParam_def]
    exact hσ_dvd_k
  obtain ⟨j₀, hj₀⟩ := hsol
  refine ⟨-j₀, fun j ↦ ?_⟩
  rw [← affineElem_left_right g, affineElem_smul, affineElem_smul]
  have hsub : ((g.right : ZMod (2 * k)) - 1) * (-j₀) = -(k : ZMod (2 * k)) := by
    rw [mul_neg, hj₀]
  calc
    (j + -j₀) - ((g.right : ZMod (2 * k)) * (j + -j₀) + g.left.toAdd) =
        (j - ((g.right : ZMod (2 * k)) * j + g.left.toAdd)) -
          ((g.right : ZMod (2 * k)) - 1) * (-j₀) := by ring
    _ = (j - ((g.right : ZMod (2 * k)) * j + g.left.toAdd)) - -(k : ZMod (2 * k)) := by rw [hsub]
    _ = (j - ((g.right : ZMod (2 * k)) * j + g.left.toAdd)) + (k : ZMod (2 * k)) := by ring

end TritoneCharacterization

section TermEvaluation

/-- If a quasipolarity `π ∈ Q_k` has some `j` with `j - π • j = k`, then its Wang–Sun summand
`wangSunTerm k ζ π` equals `0`. -/
theorem wangSunTerm_eq_zero_of_exists_tritone {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) {π : AffineGroup (ZMod (2 * k))}
    (htrit : ∃ j : ZMod (2 * k), j - π • j = (k : ZMod (2 * k))) :
    wangSunTerm k ζ π = 0 := by
  obtain ⟨j, hj⟩ := htrit
  rw [wangSunTerm_def]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have hk_lt : k < 2 * k := by
    have hkpos : 0 < k := Nat.pos_of_ne_zero NeZero.out
    omega
  rw [hj, ZMod.val_natCast_of_lt hk_lt, pow_half_eq_neg_one hζ, add_neg_cancel, zero_div]

/-- Helper: adding `k` in `ZMod (2 * k)` multiplies `ζ ^ x.val` by `-1`. -/
private lemma pow_val_add_half {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) (x : ZMod (2 * k)) :
    ζ ^ (x + (k : ZMod (2 * k))).val = -(ζ ^ x.val) := by
  have hmod :
      ((((x + (k : ZMod (2 * k))).val : ℤ) - ((x.val : ℤ) + (k : ℤ)) : ℤ) : ZMod (2 * k)) = 0 := by
    rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
  obtain ⟨q, hq⟩ := hmod
  have hpow : ((x + (k : ZMod (2 * k))).val : ℤ) =
      ((x.val : ℤ) + (k : ℤ)) + (2 * k : ℕ) * q := by linarith
  rw [← zpow_natCast, hpow, zpow_add₀ (hζ.ne_zero (NeZero.ne (2 * k))),
    zpow_add₀ (hζ.ne_zero (NeZero.ne (2 * k))), zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one,
    zpow_natCast, zpow_natCast, pow_half_eq_neg_one hζ, mul_neg_one]

/-- If a quasipolarity `π ∈ Q_k` is tritone-free (`∀ j, j - π • j ≠ k`), then its Wang–Sun
summand `wangSunTerm k ζ π` equals `1`. -/
theorem wangSunTerm_eq_one_of_forall_ne_tritone {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) {π : AffineGroup (ZMod (2 * k))}
    (hπ : π ∈ quasipolarities k)
    (hno : ∀ j : ZMod (2 * k), j - π • j ≠ (k : ZMod (2 * k))) :
    wangSunTerm k ζ π = 1 := by
  obtain ⟨j₀, hj₀⟩ := exists_shift_sub_smul_eq_add_half hπ hno
  rw [wangSunTerm_def, Finset.prod_div_distrib]
  have hden_ne : (∏ j : ZMod (2 * k), (1 - ζ ^ (j - π • j).val)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact one_sub_pow_ne_zero_of_mem_affineDerangements hζ
      (quasipolarities_subset_affineDerangements k hπ) j
  have hnum_eq_den :
      (∏ j : ZMod (2 * k), (1 + ζ ^ (j - π • j).val)) =
        ∏ j : ZMod (2 * k), (1 - ζ ^ (j - π • j).val) := by
    refine Finset.prod_equiv (Equiv.addRight j₀) (fun _ ↦ by simp) fun j _ ↦ ?_
    simp only [Equiv.coe_addRight, hj₀ j, pow_val_add_half hζ, sub_neg_eq_add]
  rw [hnum_eq_den, div_self hden_ne]

/-- Unified term evaluation for every quasipolarity `π ∈ Q_k`:
`wangSunTerm k ζ π = if (∀ j, j - π • j ≠ k) then 1 else 0`. -/
theorem wangSunTerm_eq_ite_of_mem_quasipolarities {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) {π : AffineGroup (ZMod (2 * k))}
    (hπ : π ∈ quasipolarities k) :
    wangSunTerm k ζ π =
      if ∀ j : ZMod (2 * k), j - π • j ≠ (k : ZMod (2 * k)) then 1 else 0 := by
  by_cases hno : ∀ j : ZMod (2 * k), j - π • j ≠ (k : ZMod (2 * k))
  · rw [ite_eq_left hno, wangSunTerm_eq_one_of_forall_ne_tritone hζ hπ hno]
  · rw [ite_eq_right hno]
    push Not at hno
    exact wangSunTerm_eq_zero_of_exists_tritone hζ hno

/-- Product-of-indicators form of `wangSunTerm` matching Conjecture 1 of `sun_sums.tex`:
`wangSunTerm k ζ π = ∏ j : ZMod (2 * k), if j - π • j ≠ k then 1 else 0`. -/
theorem wangSunTerm_eq_prod_indicator_of_mem_quasipolarities {K : Type*} [Field K] {k : ℕ}
    [NeZero k] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * k)) {π : AffineGroup (ZMod (2 * k))}
    (hπ : π ∈ quasipolarities k) :
    wangSunTerm k ζ π =
      ∏ j : ZMod (2 * k), if j - π • j ≠ (k : ZMod (2 * k)) then (1 : K) else 0 := by
  rw [wangSunTerm_eq_ite_of_mem_quasipolarities hζ hπ]
  by_cases hno : ∀ j : ZMod (2 * k), j - π • j ≠ (k : ZMod (2 * k))
  · rw [ite_eq_left hno]
    symm
    refine Finset.prod_eq_one fun j _ ↦ ite_eq_left (hno j)
  · rw [ite_eq_right hno]
    push Not at hno
    obtain ⟨j, hj⟩ := hno
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hj]

end TermEvaluation

section MainTheorems

/-- Theorem 1: if `k` is odd and `ζ` is a primitive `2 * k`-th root
of unity in a field `K`, then the Wang–Sun sum over quasipolarities $Q_k$ vanishes:
$\sum_{\pi \in Q_k} \prod_{j=0}^{2k-1} \frac{1 + \zeta^{j - \pi(j)}}{1 - \zeta^{j - \pi(j)}} = 0$.
-/
theorem wangSunSumQ_of_odd {K : Type*} [Field K] {k : ℕ} [NeZero k] (hk : Odd k) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) :
    wangSunSumQ k ζ = 0 := by
  rw [wangSunSumQ_def]
  refine Finset.sum_eq_zero fun π hπ ↦ ?_
  exact wangSunTerm_eq_zero_of_exists_tritone hζ (exists_sub_smul_eq_half_of_odd hk hπ)

/-- Conjecture 1 (, proved): for every `k ≠ 0` and every primitive `2 * k`-th
root of unity `ζ` in a field `K`, the Wang–Sun sum over $Q_k$ equals the indicator sum
$\sum_{\pi \in Q_k} \prod_{j=0}^{2k-1} [j - \pi(j) \neq k]$. -/
theorem wangSunSumQ_eq_sum_indicator {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) :
    wangSunSumQ k ζ =
      ∑ π ∈ quasipolarities k,
        ∏ j : ZMod (2 * k), if j - π • j ≠ (k : ZMod (2 * k)) then (1 : K) else 0 := by
  rw [wangSunSumQ_def]
  refine Finset.sum_congr rfl fun π hπ ↦ ?_
  exact wangSunTerm_eq_prod_indicator_of_mem_quasipolarities hζ hπ

/-- Counting tritone-free quasipolarities in $Q_k$: their cardinality equals the sum of even
unitary divisors of $k$, $\sum_{d \parallel k,\, 2 \mid d} d$. -/
theorem card_tritoneFree_quasipolarities (k : ℕ) [NeZero k] :
    ((quasipolarities k).filter
        fun π ↦ ∀ j : ZMod (2 * k), j - π • j ≠ (k : ZMod (2 * k))).card =
      ∑ d ∈ k.unitaryDivisors with Even d, d := by
  have hk0 : k ≠ 0 := NeZero.ne k
  have hfilter_eq :
      ((quasipolarities k).filter
          fun π ↦ ∀ j : ZMod (2 * k), j - π • j ≠ (k : ZMod (2 * k))).card =
        ((Finset.univ : Finset {g : AffineGroup (ZMod (2 * k)) // g ∈ quasipolarities k}).filter
          fun g ↦ Even (tauParam k g.1.right / 2)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.univ_eq_attach, ← Finset.sum_attach
      (quasipolarities k)
      (fun π ↦ if ∀ j : ZMod (2 * k), j - π • j ≠ (k : ZMod (2 * k)) then 1 else 0)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [forall_sub_smul_ne_half_iff g.2]
  rw [hfilter_eq]
  have hpred : ∀ g : {g : AffineGroup (ZMod (2 * k)) // g ∈ quasipolarities k},
      Even (tauParam k g.1.right / 2) ↔ Even (k / (quasipolaritiesEquiv k g).1.1) := by
    intro g
    obtain ⟨hI₁_mem, _, hk_eq, _⟩ := quasipolarity_unitary_params g.2
    have hI₁_pos : 0 < sigmaParam k g.1.right / 2 :=
      ((Nat.mem_unitaryDivisors_iff_isExactDivisor hk0).mp hI₁_mem).pos
    have hdiv : k / (sigmaParam k g.1.right / 2) = tauParam k g.1.right / 2 :=
      Nat.div_eq_of_eq_mul_left hI₁_pos (hk_eq.symm.trans (mul_comm _ _))
    rw [quasipolaritiesEquiv_apply_fst_coe, hdiv]
  have hcard_sigma :
      ((Finset.univ : Finset {g : AffineGroup (ZMod (2 * k)) // g ∈ quasipolarities k}).filter
          fun g ↦ Even (tauParam k g.1.right / 2)).card =
        ((Finset.univ : Finset (Σ d : k.unitaryDivisors, Fin (k / d.1))).filter
          fun p ↦ Even (k / p.1.1)).card := by
    refine Finset.card_bij (fun g _ ↦ quasipolaritiesEquiv k g) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_univ _, (hpred g).mp hg.2⟩
    · intro g₁ _ g₂ _ h
      exact (quasipolaritiesEquiv k).injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨(quasipolaritiesEquiv k).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (quasipolaritiesEquiv k).apply_symm_apply p⟩
      rw [hpred, (quasipolaritiesEquiv k).apply_symm_apply]
      exact hp.2
  rw [hcard_sigma, Finset.card_filter, Fintype.sum_sigma]
  have hinner :
      (∑ d : k.unitaryDivisors, ∑ _q : Fin (k / d.1), if Even (k / d.1) then 1 else 0) =
        ∑ d : k.unitaryDivisors, if Even (k / d.1) then k / d.1 else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> omega
  rw [hinner, Finset.univ_eq_attach,
    Finset.sum_attach k.unitaryDivisors (fun d ↦ if Even (k / d) then k / d else 0),
    ← Finset.sum_filter]
  have himg : (k.unitaryDivisors.filter fun d ↦ Even (k / d)).image (fun d ↦ k / d) =
      k.unitaryDivisors.filter Even := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_unitaryDivisors_iff_isExactDivisor hk0]
    constructor
    · rintro ⟨d, ⟨hd, hdiv_even⟩, rfl⟩
      exact ⟨hd.div hk0, hdiv_even⟩
    · rintro ⟨he, he_even⟩
      refine ⟨k / e, ⟨he.div hk0, ?_⟩, Nat.div_div_self he.dvd hk0⟩
      rwa [Nat.div_div_self he.dvd hk0]
  calc
    ∑ d ∈ k.unitaryDivisors.filter (fun d ↦ Even (k / d)), k / d =
        ∑ e ∈ (k.unitaryDivisors.filter fun d ↦ Even (k / d)).image (fun d ↦ k / d), e := by
      symm
      refine Finset.sum_image fun x hx y hy hxy ↦ ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact (Nat.div_eq_iff_eq_of_dvd_dvd hk0 (Nat.mem_unitaryDivisors.mp hx.1).1
        (Nat.mem_unitaryDivisors.mp hy.1).1).mp hxy
    _ = ∑ e ∈ k.unitaryDivisors.filter Even, e := by rw [himg]

/-- Evaluation of the Wang–Sun sum over $Q_k$ as the sum of even unitary divisors of $k$. -/
theorem wangSunSumQ_eq_sum_even_unitaryDivisors {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) :
    wangSunSumQ k ζ = ((∑ d ∈ k.unitaryDivisors with Even d, d : ℕ) : K) := by
  rw [wangSunSumQ_def]
  have hsum :
      (∑ π ∈ quasipolarities k, wangSunTerm k ζ π) =
        ∑ π ∈ quasipolarities k,
          if ∀ j : ZMod (2 * k), j - π • j ≠ (k : ZMod (2 * k)) then (1 : K) else 0 :=
    Finset.sum_congr rfl fun π hπ ↦ wangSunTerm_eq_ite_of_mem_quasipolarities hζ hπ
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_tritoneFree_quasipolarities]

/-- Theorem 2 (, unitary-divisor form): for every `k ≠ 0` and primitive
`2 * k`-th root of unity `ζ` in a field `K`,
$\sum_{\pi \in Q_k} \prod_{j=0}^{2k-1} \frac{1 + \zeta^{j - \pi(j)}}{1 - \zeta^{j - \pi(j)}}
 = [2 \mid k](s_1^*(2k) - s_1^*(k))$. -/
theorem wangSunSumQ_eq_ite_unitarySigma_sub {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) :
    wangSunSumQ k ζ =
      if 2 ∣ k then
        ((ArithmeticFunction.unitarySigma 1 (2 * k) - ArithmeticFunction.unitarySigma 1 k : ℕ) : K)
      else 0 := by
  by_cases h2 : 2 ∣ k
  · rw [ite_eq_left h2, wangSunSumQ_eq_sum_even_unitaryDivisors hζ,
      unitarySigma_two_mul_sub_of_even (even_iff_two_dvd.mpr h2)]
  · rw [ite_eq_right h2]
    have hodd : Odd k := Nat.not_even_iff_odd.mp (fun he ↦ h2 (even_iff_two_dvd.mp he))
    exact wangSunSumQ_of_odd hodd hζ

/-- Theorem 2 (, cardinality form): for every `k ≠ 0` and primitive
`2 * k`-th root of unity `ζ` in a field `K`,
$\sum_{\pi \in Q_k} \prod_{j=0}^{2k-1} \frac{1 + \zeta^{j - \pi(j)}}{1 - \zeta^{j - \pi(j)}}
 = [2 \mid k](|Q_{2k}| - |Q_k|)$. -/
theorem wangSunSumQ_eq_ite_card_sub {K : Type*} [Field K] {k : ℕ} [NeZero k] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * k)) :
    wangSunSumQ k ζ =
      if 2 ∣ k then
        (((quasipolarities (2 * k)).card - (quasipolarities k).card : ℕ) : K)
      else 0 := by
  rw [wangSunSumQ_eq_ite_unitarySigma_sub hζ, card_quasipolarities (2 * k), card_quasipolarities k]

/-- Equality between the two closed-form right-hand sides of Theorem 2 in `ℕ`:
`|Q_{2k}| - |Q_k| = s_1^*(2k) - s_1^*(k)`. -/
theorem card_quasipolarities_two_mul_sub (k : ℕ) [NeZero k] :
    (quasipolarities (2 * k)).card - (quasipolarities k).card =
      ArithmeticFunction.unitarySigma 1 (2 * k) - ArithmeticFunction.unitarySigma 1 k := by
  rw [card_quasipolarities (2 * k), card_quasipolarities k]

/-- Signed Wang–Sun sum over quasipolarities $Q_k$ equals `(-1)^k` times `wangSunSumQ k ζ`,
since every quasipolarity has constant permutation sign `(-1)^k`. -/
theorem sum_sign_mul_wangSunTerm_quasipolarities {K : Type*} [Field K] {k : ℕ} [NeZero k]
    (ζ : K) :
    (∑ π ∈ quasipolarities k,
        ((Equiv.Perm.sign
            (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) π) : ℤ) : K) *
          wangSunTerm k ζ π) =
      (-1 : K) ^ k * wangSunSumQ k ζ := by
  rw [wangSunSumQ_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ ↦ ?_
  rw [sign_toPerm_of_mem_quasipolarities hπ]
  push_cast
  rfl

/-- Because the Wang–Sun sum vanishes for odd `k` and `(-1)^k = 1` for even `k`, including
`sign(π)` in the sum over $Q_k$ gives the exact same value as `wangSunSumQ k ζ` for every `k`. -/
theorem sum_sign_mul_wangSunTerm_quasipolarities_eq {K : Type*} [Field K] {k : ℕ} [NeZero k]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * k)) :
    (∑ π ∈ quasipolarities k,
        ((Equiv.Perm.sign
            (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) π) : ℤ) : K) *
          wangSunTerm k ζ π) =
      wangSunSumQ k ζ := by
  rw [sum_sign_mul_wangSunTerm_quasipolarities]
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, one_mul]
  · rw [wangSunSumQ_of_odd hk hζ, mul_zero]

end MainTheorems

end Papers.arxiv_2207_14495
