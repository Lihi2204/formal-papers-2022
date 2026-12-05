module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Ellis, Thotsaporn Aek Thanatipanonda,
   "The Arithmetic-Periodicity of \textsc{cut} for $\mathcal{C}=\{1,2c\}$", arXiv:2203.02457v1,
   https://arxiv.org/abs/2203.02457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02457.Defs

/-!
# Remainder-Compression Map $\phi_p$ and Partition Correspondence

This module develops the full theory of the remainder-compression map `remMap` ($r \mapsto r'$)
and shifted block-compression maps `phiMap` ($\phi_p$) reducing $\{1, 2c\}$-$\mathrm{CUT}$ pile
totals ($c \ge 3$) to $\{1, 6\}$-$\mathrm{CUT}$ pile totals under standard Lean axioms.

## Main declarations

- **Remainder and shifted compression API (`3 ≤ c`)**:
  `remMap_one`, `remMap_two`, `remMap_two_mul_sub_one`, `remMap_two_mul`,
  `remMap_odd_of_gt_two`, `remMap_even_of_gt_two`, `remMap_three_eq`, `remMap_bounds`,
  `remMap_mod_two`, `remMap_eq_one_iff`, `remMap_eq_two_iff`, `remMap_eq_five_iff`,
  `remMap_eq_six_iff`, `phiMap_three_eq`, `phiMap_ge_part`, `phiMap_le_self`,
  `phiMap_one_add_twelve_mul`, `phiMap_one_mul_twelve_add`, `targetNimSeq_three_phiMap_one`,
  `phiMap_one_lt_seven_of_lt`, `phiMap_one_eq_one_of_eq_one`, `phiMap_surjective`.
- **Modular evaluations for `p = 2, 3, 4`, fiber lemmas, and claim comparison**:
  `phiMap_two_mul_add_of_le_five`, `phiMap_two_mul_add_of_ge_five`, `phiMap_two_mul_add_two_mul`,
  `phiMap_two_mul_add_eq`, `phiMap_three_mul_add_of_le_six`, `phiMap_three_mul_add_of_ge_five`,
  `phiMap_three_mul_add_eq`, `phiMap_four_mul_add_of_le_six`, `phiMap_four_mul_add_of_le_seven`,
  `phiMap_four_mul_add_of_ge_six`, `phiMap_four_mul_add_eq`,
  `phiMap_two_eq_imp_rem_ge_five`, `phiMap_three_eq_imp_rem_ge_six`, `phiMap_two_vs_phiMap_one`.
- **Parity, innumber/outnumber bijections, additivity, and floor/ceiling bounds**:
  `phiMap_mod_two`, `isInnumber_three_phiMap_one_iff`, `isOutnumber_three_phiMap_one_iff`,
  `phiMap_one_bijOn_innumbers`, `phiMap_one_bijOn_outnumbers`, `sum_phiMap_one_eq_phiMap_sum`,
  `phiMap_one_inFloor_le`, `phiMap_one_le_outCeil`, `sum_phiMap_one_partFloor_le`,
  `phiMap_partFloor_le_and_le_partCeil`.

## Source correspondence

- `main.tex` (`arXiv:2203.02457v1`):
  - Section 5, Definition 14 and Lemma 17, parts (a)–(d), with Tables 5–7
    (–): `remMap_*`, `phiMap_*`,
    `sum_phiMap_one_eq_phiMap_sum`, `phiMap_partFloor_le_and_le_partCeil`.
  - Section 5, proof of Lemma 16, Case 1 fiber step (`p = 2, 3`):
    `phiMap_two_eq_imp_rem_ge_five`, `phiMap_three_eq_imp_rem_ge_six`.
  - Section 5, proof of Theorem 15, Claim (b) and target-sequence invariance:
    `phiMap_two_vs_phiMap_one`, `targetNimSeq_three_phiMap_one`, `phiMap_one_lt_seven_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_02457

/-! ### 1. Remainder Map and Shifted Compression API -/

/-- Branch evaluation of `remMap` at `1`. -/
@[simp, grind =]
theorem remMap_one (c : ℕ) : remMap c 1 = 1 := by
  rw [remMap_def]; rfl

/-- Branch evaluation of `remMap` at `2`. -/
@[simp, grind =]
theorem remMap_two (c : ℕ) : remMap c 2 = 2 := by
  rw [remMap_def]; rfl

/-- Branch evaluation of `remMap` at `2 * c - 1` for `3 ≤ c`. -/
theorem remMap_two_mul_sub_one {c : ℕ} (hc : 3 ≤ c) : remMap c (2 * c - 1) = 5 := by
  rw [remMap_def]; split_ifs <;> omega

/-- Branch evaluation of `remMap` at `2 * c` for `3 ≤ c`. -/
theorem remMap_two_mul {c : ℕ} (hc : 3 ≤ c) : remMap c (2 * c) = 6 := by
  rw [remMap_def]; split_ifs <;> omega

/-- Branch evaluation of `remMap` on interior odd remainders `2 < r < 2 * c - 1`. -/
theorem remMap_odd_of_gt_two {c r : ℕ} (hr1 : 2 < r) (hr2 : r < 2 * c - 1) (hr3 : r % 2 = 1) :
    remMap c r = 3 := by
  rw [remMap_def]; split_ifs <;> omega

/-- Branch evaluation of `remMap` on interior even remainders `2 < r < 2 * c - 1`. -/
theorem remMap_even_of_gt_two {c r : ℕ} (hr1 : 2 < r) (hr2 : r < 2 * c - 1) (hr3 : r % 2 = 0) :
    remMap c r = 4 := by
  rw [remMap_def]; split_ifs <;> omega

/-- At `c = 3`, `remMap 3` acts as the identity on `[1, 6]`. -/
theorem remMap_three_eq {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 6) : remMap 3 r = r := by
  rw [remMap_def]; split_ifs <;> omega

/-- Every output of `remMap` lies in `[1, 6]`. -/
theorem remMap_bounds (c r : ℕ) : 1 ≤ remMap c r ∧ remMap c r ≤ 6 := by
  rw [remMap_def]; split_ifs <;> omega

private lemma remMap_le_self {c r : ℕ} (hc : 3 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    remMap c r ≤ r := by
  rw [remMap_def]; split_ifs <;> omega

private lemma remMap_cases (c : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    r = 1 ∨ r = 2 ∨ (2 < r ∧ r < 2 * c - 1 ∧ r % 2 = 1) ∨
      (2 < r ∧ r < 2 * c - 1 ∧ r % 2 = 0) ∨ r = 2 * c - 1 ∨ r = 2 * c := by
  omega

/-- For `3 ≤ c` and `1 ≤ r ≤ 2 * c`, `remMap c r` preserves parity. -/
theorem remMap_mod_two {c r : ℕ} (hc : 3 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    remMap c r % 2 = r % 2 := by
  rcases remMap_cases c hr1 hr2 with rfl | rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | rfl | rfl
  · simp
  · simp
  · rw [remMap_odd_of_gt_two h1 h2 h3, h3]
  · rw [remMap_even_of_gt_two h1 h2 h3, h3]
  · rw [remMap_two_mul_sub_one hc]; omega
  · rw [remMap_two_mul hc]; omega

/-- Fiber uniqueness at `1` for `remMap c` on `[1, 2 * c]` when `3 ≤ c`. -/
theorem remMap_eq_one_iff {c r : ℕ} (hc : 3 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    remMap c r = 1 ↔ r = 1 := by
  rcases remMap_cases c hr1 hr2 with rfl | rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | rfl | rfl <;>
    simp [remMap_odd_of_gt_two, remMap_even_of_gt_two, remMap_two_mul_sub_one, remMap_two_mul,
      *] <;> omega

/-- Fiber uniqueness at `2` for `remMap c` on `[1, 2 * c]` when `3 ≤ c`. -/
theorem remMap_eq_two_iff {c r : ℕ} (hc : 3 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    remMap c r = 2 ↔ r = 2 := by
  rcases remMap_cases c hr1 hr2 with rfl | rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | rfl | rfl <;>
    simp [remMap_odd_of_gt_two, remMap_even_of_gt_two, remMap_two_mul_sub_one, remMap_two_mul,
      *] <;> omega

/-- Fiber uniqueness at `5` for `remMap c` on `[1, 2 * c]` when `3 ≤ c`. -/
theorem remMap_eq_five_iff {c r : ℕ} (hc : 3 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    remMap c r = 5 ↔ r = 2 * c - 1 := by
  rcases remMap_cases c hr1 hr2 with rfl | rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | rfl | rfl <;>
    simp [remMap_odd_of_gt_two, remMap_even_of_gt_two, remMap_two_mul_sub_one, remMap_two_mul,
      *] <;> omega

/-- Fiber uniqueness at `6` for `remMap c` on `[1, 2 * c]` when `3 ≤ c`. -/
theorem remMap_eq_six_iff {c r : ℕ} (hc : 3 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    remMap c r = 6 ↔ r = 2 * c := by
  rcases remMap_cases c hr1 hr2 with rfl | rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | rfl | rfl <;>
    simp [remMap_odd_of_gt_two, remMap_even_of_gt_two, remMap_two_mul_sub_one, remMap_two_mul,
      *] <;> omega

private lemma phiMap_decompose (c : ℕ) {p n : ℕ} (hc : 1 ≤ c) (hp : 1 ≤ p) (hpn : p ≤ n) :
    ∃ q r, 1 ≤ r ∧ r ≤ 2 * c ∧ n = 2 * c * q + r + p - 1 ∧
      phiMap c p n = 6 * q + remMap c r + p - 1 := by
  refine ⟨(n - p) / (2 * c), (n - p) % (2 * c) + 1, by omega, ?_, ?_, ?_⟩
  · have := Nat.mod_lt (n - p) (by omega : 0 < 2 * c); omega
  · have := Nat.div_add_mod (n - p) (2 * c); omega
  · rw [phiMap_def]

/-- At `c = 3`, `phiMap 3 p` acts as the identity on all `n ≥ p` (with `1 ≤ p`). -/
theorem phiMap_three_eq {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : phiMap 3 p n = n := by
  obtain ⟨q, r, hr1, hr2, hn, hphi⟩ := phiMap_decompose 3 (by decide) hp hpn
  rw [hphi, remMap_three_eq hr1 hr2]; omega

/-- For `1 ≤ p`, every value of `phiMap c p` is at least `p`. -/
theorem phiMap_ge_part (c : ℕ) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : p ≤ phiMap c p n := by
  rw [phiMap_def]
  have hb := (remMap_bounds c ((n - p) % (2 * c) + 1)).1
  calc p = 1 + (p - 1) := (Nat.add_sub_cancel' hp).symm
    _ ≤ 6 * ((n - p) / (2 * c)) + remMap c ((n - p) % (2 * c) + 1) + (p - 1) := by omega
    _ = 6 * ((n - p) / (2 * c)) + remMap c ((n - p) % (2 * c) + 1) + p - 1 := by omega

/-- For `3 ≤ c` and `1 ≤ p ≤ n`, `phiMap c p n` does not exceed `n`. -/
theorem phiMap_le_self {c p n : ℕ} (hc : 3 ≤ c) (hp : 1 ≤ p) (hpn : p ≤ n) :
    phiMap c p n ≤ n := by
  obtain ⟨q, r, hr1, hr2, hn, hphi⟩ := phiMap_decompose c (by omega) hp hpn
  have hrm := remMap_le_self hc hr1 hr2
  have hmul : 6 * q ≤ 2 * c * q := Nat.mul_le_mul_right q (by omega)
  omega

/-- Shifting a positive argument `n ≥ 1` by one full period `12 * c` adds `36` to
`phiMap c 1`. -/
theorem phiMap_one_add_twelve_mul {c n : ℕ} (hc : 3 ≤ c) (hn : 1 ≤ n) :
    phiMap c 1 (n + 12 * c) = phiMap c 1 n + 36 := by
  rw [phiMap_def, phiMap_def]
  have harg : n + 12 * c - 1 = (n - 1) + 6 * (2 * c) := by omega
  rw [harg, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right]
  omega

private lemma phiMap_one_mul_twelve_add_raw {c k r : ℕ} (hc : 3 ≤ c) (hr1 : 1 ≤ r) :
    phiMap c 1 (k * (12 * c) + r) = 36 * k + phiMap c 1 r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * (12 * c) + r = (k * (12 * c) + r) + 12 * c by ring,
      phiMap_one_add_twelve_mul hc (by omega), ih]
    ring

/-- Periodicity decomposition of `phiMap c 1 (k * (12 * c) + r)` for `1 ≤ r ≤ 12 * c`. -/
theorem phiMap_one_mul_twelve_add {c k r : ℕ} (hc : 3 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 12 * c) :
    phiMap c 1 (k * (12 * c) + r) = 36 * k + phiMap c 1 r := by
  have hlt : r - 1 < 12 * c := Nat.lt_of_lt_of_le (Nat.sub_lt hr1 Nat.one_pos) hr2
  have hpos : 0 < 12 * c := Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) hc)
  have harg : k * (12 * c) + r - 1 = (r - 1) + k * (12 * c) := by omega
  have hdiv : (k * (12 * c) + r - 1) / (12 * c) = k := by
    rw [harg, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (k * (12 * c) + r - 1) % (12 * c) + 1 = r := by
    rw [harg, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hr1]
  have hdiv_mod := Nat.div_add_mod (k * (12 * c) + r - 1) (12 * c)
  have heq : k * (12 * c) + r =
      ((k * (12 * c) + r - 1) / (12 * c)) * (12 * c) +
        ((k * (12 * c) + r - 1) % (12 * c) + 1) := by
    rw [Nat.mul_comm (12 * c)] at hdiv_mod; omega
  conv_lhs => rw [heq, phiMap_one_mul_twelve_add_raw hc (by omega), hdiv, hmod]

private lemma targetNimSeq_three_phiMap_one_firstPeriod {c m : ℕ} (hc : 3 ≤ c)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 12 * c) :
    targetNimSeq 3 (phiMap c 1 m) = targetNimSeq c m := by
  let q := (m - 1) / (2 * c)
  let s := (m - 1) % (2 * c) + 1
  have hs1 : 1 ≤ s := by omega
  have hs2 : s ≤ 2 * c := by
    dsimp only [s]; have := Nat.mod_lt (m - 1) (by omega : 0 < 2 * c); omega
  have hm_eq : m = 2 * c * q + s + 1 - 1 := by
    dsimp only [q, s]; have := Nat.div_add_mod (m - 1) (2 * c); omega
  have hphi : phiMap c 1 m = 6 * q + remMap c s := by
    rw [hm_eq, phiMap_mul_add le_rfl hs1 hs2]; simp
  have hrb := remMap_bounds c s
  have hmod : remMap c s % 2 = s % 2 := remMap_mod_two hc hs1 hs2
  have hq : q < 6 := Nat.div_lt_of_lt_mul (by omega)
  rw [hphi]
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5) with
    hq0 | hq0 | hq0 | hq0 | hq0 | hq0 <;> rw [hq0] at hm_eq ⊢
  · rw [show 6 * 0 + remMap c s = (remMap c s - 1) + 1 by omega,
      show m = (s - 1) + 1 by omega, targetNimSeq_row0 (by decide) (by omega),
      targetNimSeq_row0 (by omega) (by omega)]
    omega
  · rw [show 6 * 1 + remMap c s = 2 * 3 + (remMap c s - 1) + 1 by omega,
      show m = 2 * c + (s - 1) + 1 by omega, targetNimSeq_row1 (by decide) (by omega),
      targetNimSeq_row1 (by omega) (by omega)]
    omega
  · by_cases hs : s = 1
    · rw [hs, remMap_one, show 6 * 2 + 1 = 4 * 3 + 1 by decide,
        show m = 4 * c + 1 by omega, targetNimSeq_four_mul_add_one (by decide),
        targetNimSeq_four_mul_add_one (by omega)]
    · have hrm_ne : remMap c s ≠ 1 := fun h ↦ hs ((remMap_eq_one_iff hc hs1 hs2).mp h)
      rw [show 6 * 2 + remMap c s = 4 * 3 + (remMap c s - 1) + 1 by omega,
        show m = 4 * c + (s - 1) + 1 by omega,
        targetNimSeq_row2_pos (by decide) (by omega) (by omega),
        targetNimSeq_row2_pos (by omega) (by omega) (by omega)]
      omega
  · rw [show 6 * 3 + remMap c s = 6 * 3 + (remMap c s - 1) + 1 by omega,
      show m = 6 * c + (s - 1) + 1 by omega, targetNimSeq_row3 (by decide) (by omega),
      targetNimSeq_row3 (by omega) (by omega)]
    omega
  · rw [show 6 * 4 + remMap c s = 8 * 3 + (remMap c s - 1) + 1 by omega,
      show m = 8 * c + (s - 1) + 1 by omega, targetNimSeq_row4 (by decide) (by omega),
      targetNimSeq_row4 (by omega) (by omega)]
    omega
  · rw [show 6 * 5 + remMap c s = 10 * 3 + (remMap c s - 1) + 1 by omega,
      show m = 10 * c + (s - 1) + 1 by omega, targetNimSeq_row5 (by decide) (by omega),
      targetNimSeq_row5 (by omega) (by omega)]
    omega

/-- Invariance of the target nim-sequence under `phiMap c 1`: for `3 ≤ c` and `1 ≤ n`,
`targetNimSeq 3 (phiMap c 1 n) = targetNimSeq c n`. -/
theorem targetNimSeq_three_phiMap_one {c n : ℕ} (hc : 3 ≤ c) (hn : 1 ≤ n) :
    targetNimSeq 3 (phiMap c 1 n) = targetNimSeq c n := by
  let k := (n - 1) / (12 * c)
  let m := (n - 1) % (12 * c) + 1
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≤ 12 * c := by
    dsimp only [m]; have := Nat.mod_lt (n - 1) (by omega : 0 < 12 * c); omega
  have hn_eq : n = k * (12 * c) + m := by
    dsimp only [k, m]
    have hdiv := Nat.div_add_mod (n - 1) (12 * c)
    rw [Nat.mul_comm ((n - 1) / (12 * c)) (12 * c)]
    omega
  have hphi_le : phiMap c 1 m ≤ 12 * 3 := by
    obtain ⟨q, r, hr1, hr2, hm_q, hphi⟩ := phiMap_decompose c (by omega) le_rfl hm1
    have hrb := remMap_bounds c r
    have hm_q' : m = 2 * c * q + r := by omega
    have hq : q ≤ 5 := by nlinarith
    omega
  have hphi_ge : 1 ≤ phiMap c 1 m := phiMap_ge_part c le_rfl m
  rw [hn_eq, phiMap_one_mul_twelve_add hc hm1 hm2,
    show 36 * k + phiMap c 1 m = k * (12 * 3) + phiMap c 1 m by ring,
    targetNimSeq_mul_twelve_add (by decide) hphi_ge hphi_le,
    targetNimSeq_mul_twelve_add (by omega) hm1 hm2,
    targetNimSeq_three_phiMap_one_firstPeriod hc hm1 hm2]

/-- If `1 ≤ n < 2 * c + 1`, then `phiMap c 1 n < 7`. -/
theorem phiMap_one_lt_seven_of_lt {c n : ℕ} (hc : 3 ≤ c) (hn1 : 1 ≤ n) (hn2 : n < 2 * c + 1) :
    phiMap c 1 n < 7 := by
  obtain ⟨q, r, hr1, hr2, hnq, hphi⟩ :=
    phiMap_decompose c (le_trans (by decide) hc) le_rfl hn1
  have hnq' : n = 2 * c * q + r := by omega
  have hq : q = 0 := by nlinarith
  have hrb := (remMap_bounds c r).2
  omega

/-- `phiMap c 1` fixes `1`. -/
@[simp, grind =]
theorem phiMap_one_eq_one_of_eq_one (c : ℕ) : phiMap c 1 1 = 1 := by
  rw [phiMap_def]; simp

/-- For `3 ≤ c` and `1 ≤ p`, `phiMap c p` maps `{n | p ≤ n}` surjectively onto `{m | p ≤ m}`. -/
theorem phiMap_surjective {c p : ℕ} (hc : 3 ≤ c) (hp : 1 ≤ p) :
    ∀ m, p ≤ m → ∃ n, p ≤ n ∧ phiMap c p n = m := by
  intro m hm
  let q := (m - p) / 6
  let t := (m - p) % 6 + 1
  have ht : 1 ≤ t ∧ t ≤ 6 := by dsimp only [t]; omega
  have hm_eq : m = 6 * q + t + p - 1 := by
    dsimp only [q, t]; have := Nat.div_add_mod (m - p) 6; omega
  have hr : ∃ r, 1 ≤ r ∧ r ≤ 2 * c ∧ remMap c r = t := by
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6) with
      ht0 | ht0 | ht0 | ht0 | ht0 | ht0 <;> rw [ht0]
    · exact ⟨1, by omega, by omega, remMap_one c⟩
    · exact ⟨2, by omega, by omega, remMap_two c⟩
    · exact ⟨3, by omega, by omega, remMap_odd_of_gt_two (by decide) (by omega) rfl⟩
    · exact ⟨4, by omega, by omega, remMap_even_of_gt_two (by decide) (by omega) rfl⟩
    · exact ⟨2 * c - 1, by omega, by omega, remMap_two_mul_sub_one hc⟩
    · exact ⟨2 * c, by omega, le_rfl, remMap_two_mul hc⟩
  obtain ⟨r, hr1, hr2, hrem⟩ := hr
  refine ⟨2 * c * q + r + p - 1, by omega, ?_⟩
  rw [phiMap_mul_add hp hr1 hr2, hrem, ← hm_eq]

/-! ### 2. Modular Evaluations for `p = 2, 3, 4`, Fiber Lemmas, and Claim Comparison -/

private lemma two_mul_sub_one_add {c q : ℕ} (hq : 1 ≤ q) :
    2 * c * (q - 1) + 2 * c = 2 * c * q := by
  calc 2 * c * (q - 1) + 2 * c = 2 * c * (q - 1 + 1) := by ring
    _ = 2 * c * q := by rw [Nat.sub_add_cancel hq]

/-- Evaluation of `phiMap c 2 (2 * c * q + s)` for `1 ≤ s ≤ 5` when `2 ≤ 2 * c * q + s`. -/
theorem phiMap_two_mul_add_of_le_five {c q s : ℕ} (hc : 3 ≤ c) (hs1 : 1 ≤ s) (hs2 : s ≤ 5)
    (hn : 2 ≤ 2 * c * q + s) : phiMap c 2 (2 * c * q + s) = 6 * q + s := by
  by_cases hs : s = 1
  · subst hs
    have hq : 1 ≤ q := by nlinarith
    have hmul := two_mul_sub_one_add (c := c) hq
    rw [show 2 * c * q + 1 = 2 * c * (q - 1) + 2 * c + 2 - 1 by omega,
      phiMap_mul_add (by decide) (by omega) le_rfl, remMap_two_mul hc]
    omega
  · rw [show 2 * c * q + s = 2 * c * q + (s - 1) + 2 - 1 by omega,
      phiMap_mul_add (by decide) (by omega) (by omega)]
    have hrm : remMap c (s - 1) = s - 1 := by
      rcases (by omega : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with rfl | rfl | rfl | rfl
      · exact remMap_one c
      · exact remMap_two c
      · exact remMap_odd_of_gt_two (by decide) (by omega) rfl
      · exact remMap_even_of_gt_two (by decide) (by omega) rfl
    omega

/-- Evaluation of `phiMap c 2 (2 * c * q + s)` for `5 ≤ s ≤ 2 * c - 1`. -/
theorem phiMap_two_mul_add_of_ge_five {c q s : ℕ} (hc : 3 ≤ c) (hs1 : 5 ≤ s)
    (hs2 : s ≤ 2 * c - 1) : phiMap c 2 (2 * c * q + s) = 6 * q + 4 + s % 2 := by
  rw [show 2 * c * q + s = 2 * c * q + (s - 1) + 2 - 1 by omega,
    phiMap_mul_add (by decide) (by omega) (by omega)]
  by_cases hpar : (s - 1) % 2 = 1
  · rw [remMap_odd_of_gt_two (by omega) (by omega) hpar]; omega
  · rw [remMap_even_of_gt_two (by omega) (by omega) (by omega)]; omega

/-- Evaluation of `phiMap c 2 (2 * c * q + 2 * c)`. -/
theorem phiMap_two_mul_add_two_mul {c q : ℕ} (hc : 3 ≤ c) :
    phiMap c 2 (2 * c * q + 2 * c) = 6 * q + 6 := by
  rw [show 2 * c * q + 2 * c = 2 * c * q + (2 * c - 1) + 2 - 1 by omega,
    phiMap_mul_add (by decide) (by omega) (by omega), remMap_two_mul_sub_one hc]
  omega

/-- Combined evaluation of `phiMap c 2 (2 * c * q + s)` on `[1, 2 * c]` when
`2 ≤ 2 * c * q + s`. -/
theorem phiMap_two_mul_add_eq {c q s : ℕ} (hc : 3 ≤ c) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * c)
    (hn : 2 ≤ 2 * c * q + s) :
    phiMap c 2 (2 * c * q + s) =
      if s ≤ 5 then 6 * q + s
      else if s < 2 * c then 6 * q + 4 + s % 2
      else 6 * q + 6 := by
  split_ifs with h1 h2
  · exact phiMap_two_mul_add_of_le_five hc hs1 h1 hn
  · exact phiMap_two_mul_add_of_ge_five hc (by omega) (by omega)
  · rw [show s = 2 * c by omega]; exact phiMap_two_mul_add_two_mul hc

/-- Evaluation of `phiMap c 3 (2 * c * q + s)` for `1 ≤ s ≤ 6` when `3 ≤ 2 * c * q + s`. -/
theorem phiMap_three_mul_add_of_le_six {c q s : ℕ} (hc : 3 ≤ c) (hs1 : 1 ≤ s) (hs2 : s ≤ 6)
    (hn : 3 ≤ 2 * c * q + s) : phiMap c 3 (2 * c * q + s) = 6 * q + s := by
  by_cases hs1' : s = 1
  · subst hs1'
    have hq : 1 ≤ q := by nlinarith
    have hmul := two_mul_sub_one_add (c := c) hq
    rw [show 2 * c * q + 1 = 2 * c * (q - 1) + (2 * c - 1) + 3 - 1 by omega,
      phiMap_mul_add (by decide) (by omega) (by omega), remMap_two_mul_sub_one hc]
    omega
  · by_cases hs2' : s = 2
    · subst hs2'
      have hq : 1 ≤ q := by nlinarith
      have hmul := two_mul_sub_one_add (c := c) hq
      rw [show 2 * c * q + 2 = 2 * c * (q - 1) + 2 * c + 3 - 1 by omega,
        phiMap_mul_add (by decide) (by omega) le_rfl, remMap_two_mul hc]
      omega
    · rw [show 2 * c * q + s = 2 * c * q + (s - 2) + 3 - 1 by omega,
        phiMap_mul_add (by decide) (by omega) (by omega)]
      have hrm : remMap c (s - 2) = s - 2 := by
        rcases (by omega : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6) with rfl | rfl | rfl | rfl
        · exact remMap_one c
        · exact remMap_two c
        · exact remMap_odd_of_gt_two (by decide) (by omega) rfl
        · exact remMap_even_of_gt_two (by decide) (by omega) rfl
      omega

/-- Evaluation of `phiMap c 3 (2 * c * q + s)` for `5 ≤ s ≤ 2 * c`. -/
theorem phiMap_three_mul_add_of_ge_five {c q s : ℕ} (hc : 3 ≤ c) (hs1 : 5 ≤ s)
    (hs2 : s ≤ 2 * c) : phiMap c 3 (2 * c * q + s) = 6 * q + 6 - s % 2 := by
  rw [show 2 * c * q + s = 2 * c * q + (s - 2) + 3 - 1 by omega,
    phiMap_mul_add (by decide) (by omega) (by omega)]
  by_cases hpar : (s - 2) % 2 = 1
  · rw [remMap_odd_of_gt_two (by omega) (by omega) hpar]; omega
  · rw [remMap_even_of_gt_two (by omega) (by omega) (by omega)]; omega

/-- Combined evaluation of `phiMap c 3 (2 * c * q + s)` on `[1, 2 * c]` when
`3 ≤ 2 * c * q + s`. -/
theorem phiMap_three_mul_add_eq {c q s : ℕ} (hc : 3 ≤ c) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * c)
    (hn : 3 ≤ 2 * c * q + s) :
    phiMap c 3 (2 * c * q + s) = if s ≤ 6 then 6 * q + s else 6 * q + 6 - s % 2 := by
  split_ifs with h1
  · exact phiMap_three_mul_add_of_le_six hc hs1 h1 hn
  · exact phiMap_three_mul_add_of_ge_five hc (by omega) hs2

/-- Evaluation of `phiMap c 4 (2 * c * q + s)` for `1 ≤ s ≤ 6` when `4 ≤ 2 * c * q + s`. -/
theorem phiMap_four_mul_add_of_le_six {c q s : ℕ} (hc : 3 ≤ c) (hs1 : 1 ≤ s) (hs2 : s ≤ 6)
    (hn : 4 ≤ 2 * c * q + s) : phiMap c 4 (2 * c * q + s) = 6 * q + s := by
  by_cases hs : s ≤ 3
  · have hq : 1 ≤ q := by nlinarith
    have hmul := two_mul_sub_one_add (c := c) hq
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl
    · rw [show 2 * c * q + 1 = 2 * c * (q - 1) + (2 * c - 2) + 4 - 1 by omega,
        phiMap_mul_add (by decide) (by omega) (by omega),
        remMap_even_of_gt_two (by omega) (by omega) (by omega)]
      omega
    · rw [show 2 * c * q + 2 = 2 * c * (q - 1) + (2 * c - 1) + 4 - 1 by omega,
        phiMap_mul_add (by decide) (by omega) (by omega), remMap_two_mul_sub_one hc]
      omega
    · rw [show 2 * c * q + 3 = 2 * c * (q - 1) + 2 * c + 4 - 1 by omega,
        phiMap_mul_add (by decide) (by omega) le_rfl, remMap_two_mul hc]
      omega
  · rw [show 2 * c * q + s = 2 * c * q + (s - 3) + 4 - 1 by omega,
      phiMap_mul_add (by decide) (by omega) (by omega)]
    have hrm : remMap c (s - 3) = s - 3 := by
      rcases (by omega : s = 4 ∨ s = 5 ∨ s = 6) with rfl | rfl | rfl
      · exact remMap_one c
      · exact remMap_two c
      · exact remMap_odd_of_gt_two (by decide) (by omega) rfl
    omega

/-- Evaluation of `phiMap c 4 (2 * c * q + s)` for `1 ≤ s ≤ 7` when `4 ≤ c` and
`4 ≤ 2 * c * q + s`. -/
theorem phiMap_four_mul_add_of_le_seven {c q s : ℕ} (hc : 4 ≤ c) (hs1 : 1 ≤ s) (hs2 : s ≤ 7)
    (hn : 4 ≤ 2 * c * q + s) : phiMap c 4 (2 * c * q + s) = 6 * q + s := by
  by_cases hs : s ≤ 6
  · exact phiMap_four_mul_add_of_le_six (by omega) hs1 hs hn
  · have hs7 : s = 7 := by omega
    subst hs7
    rw [show 2 * c * q + 7 = 2 * c * q + 4 + 4 - 1 by omega,
      phiMap_mul_add (by decide) (by decide) (by omega),
      remMap_even_of_gt_two (by decide) (by omega) rfl]
    omega

/-- Evaluation of `phiMap c 4 (2 * c * q + s)` for `6 ≤ s ≤ 2 * c`. -/
theorem phiMap_four_mul_add_of_ge_six {c q s : ℕ} (hc : 3 ≤ c) (hs1 : 6 ≤ s)
    (hs2 : s ≤ 2 * c) : phiMap c 4 (2 * c * q + s) = 6 * q + 6 + s % 2 := by
  rw [show 2 * c * q + s = 2 * c * q + (s - 3) + 4 - 1 by omega,
    phiMap_mul_add (by decide) (by omega) (by omega)]
  by_cases hpar : (s - 3) % 2 = 1
  · rw [remMap_odd_of_gt_two (by omega) (by omega) hpar]; omega
  · rw [remMap_even_of_gt_two (by omega) (by omega) (by omega)]; omega

/-- Combined evaluation of `phiMap c 4 (2 * c * q + s)` on `[1, 2 * c]` when
`4 ≤ 2 * c * q + s`. -/
theorem phiMap_four_mul_add_eq {c q s : ℕ} (hc : 3 ≤ c) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * c)
    (hn : 4 ≤ 2 * c * q + s) :
    phiMap c 4 (2 * c * q + s) = if s ≤ 6 then 6 * q + s else 6 * q + 6 + s % 2 := by
  split_ifs with h1
  · exact phiMap_four_mul_add_of_le_six hc hs1 h1 hn
  · exact phiMap_four_mul_add_of_ge_six hc (by omega) hs2

private lemma nat_block_decompose (c : ℕ) {n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) :
    ∃ q s, 1 ≤ s ∧ s ≤ 2 * c ∧ n = 2 * c * q + s := by
  refine ⟨(n - 1) / (2 * c), (n - 1) % (2 * c) + 1, by omega, ?_, ?_⟩
  · have := Nat.mod_lt (n - 1) (by omega : 0 < 2 * c); omega
  · have := Nat.div_add_mod (n - 1) (2 * c); omega

private lemma phiMap_two_bounds {c q s : ℕ} (hc : 3 ≤ c) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * c)
    (hn : 2 ≤ 2 * c * q + s) :
    6 * q + 1 ≤ phiMap c 2 (2 * c * q + s) ∧ phiMap c 2 (2 * c * q + s) ≤ 6 * q + 6 := by
  rw [phiMap_two_mul_add_eq hc hs1 hs2 hn]; split_ifs <;> omega

private lemma phiMap_three_bounds {c q s : ℕ} (hc : 3 ≤ c) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * c)
    (hn : 3 ≤ 2 * c * q + s) :
    6 * q + 1 ≤ phiMap c 3 (2 * c * q + s) ∧ phiMap c 3 (2 * c * q + s) ≤ 6 * q + 6 := by
  rw [phiMap_three_mul_add_eq hc hs1 hs2 hn]; split_ifs <;> omega

/-- Parity preservation for `phiMap c p` when `3 ≤ c` and `1 ≤ p ≤ n`. -/
theorem phiMap_mod_two {c p n : ℕ} (hc : 3 ≤ c) (hp : 1 ≤ p) (hpn : p ≤ n) :
    phiMap c p n % 2 = n % 2 := by
  obtain ⟨q, r, hr1, hr2, hn, hphi⟩ := phiMap_decompose c (by omega) hp hpn
  have hrm := remMap_mod_two hc hr1 hr2
  have hmul1 : 2 * c * q = 2 * (c * q) := by ring
  have hmul2 : 6 * q = 2 * (3 * q) := by ring
  have hn2 : n % 2 = (r + p - 1) % 2 := by
    rw [hn, show 2 * c * q + r + p - 1 = (r + p - 1) + 2 * (c * q) by rw [hmul1]; omega,
      Nat.add_mul_mod_self_left]
  have hp2 : phiMap c p n % 2 = (remMap c r + p - 1) % 2 := by
    rw [hphi, show 6 * q + remMap c r + p - 1 = (remMap c r + p - 1) + 2 * (3 * q) by
      rw [hmul2]; omega, Nat.add_mul_mod_self_left]
  rw [hp2, hn2, Nat.add_sub_assoc hp, Nat.add_sub_assoc hp, Nat.add_mod,
    Nat.add_mod r (p - 1) 2, hrm]

/-- Fiber step lemma for `phiMap c 2`: if `2 ≤ n ≤ n'` and `phiMap c 2 n = phiMap c 2 n'`, then
`n` and `n'` have the same parity and every integer `m ∈ (n, n']` has shifted remainder
`(m - 1) % (2 * c) + 1 ≥ 5`. -/
theorem phiMap_two_eq_imp_rem_ge_five {c n n' : ℕ} (hc : 3 ≤ c) (hn : 2 ≤ n) (hnn' : n ≤ n')
    (hphi : phiMap c 2 n = phiMap c 2 n') :
    n % 2 = n' % 2 ∧ ∀ m, n < m → m ≤ n' → 5 ≤ (m - 1) % (2 * c) + 1 := by
  refine ⟨?_, ?_⟩
  · rw [← phiMap_mod_two hc (by decide) hn, hphi, phiMap_mod_two hc (by decide) (by omega)]
  · obtain ⟨q, s, hs1, hs2, hneq⟩ := nat_block_decompose c (by omega) (by omega : 1 ≤ n)
    obtain ⟨q', s', hs1', hs2', hn'eq⟩ := nat_block_decompose c (by omega) (by omega : 1 ≤ n')
    have hb1 := phiMap_two_bounds hc hs1 hs2 (by omega : 2 ≤ 2 * c * q + s)
    have hb2 := phiMap_two_bounds hc hs1' hs2' (by omega : 2 ≤ 2 * c * q' + s')
    rw [hneq, hn'eq] at hphi hnn'
    have hqq' : q = q' := by omega
    subst hqq'
    have hss' : s ≤ s' := by omega
    intro m hm1 hm2
    by_cases heq : s = s'
    · subst heq; omega
    · have hlt : s < s' := by omega
      have hs_ge4 : 4 ≤ s := by
        rw [phiMap_two_mul_add_eq hc hs1 hs2 (by omega),
          phiMap_two_mul_add_eq hc hs1' hs2' (by omega)] at hphi
        split_ifs at hphi <;> omega
      have hs'_lt : s' < 2 * c := by
        rw [phiMap_two_mul_add_eq hc hs1 hs2 (by omega),
          phiMap_two_mul_add_eq hc hs1' hs2' (by omega)] at hphi
        split_ifs at hphi <;> omega
      have hm_eq : m - 1 = (m - 1 - 2 * c * q) + 2 * c * q := by omega
      have hm_lt : m - 1 - 2 * c * q < 2 * c := by omega
      rw [hm_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm_lt]
      omega

/-- Fiber step lemma for `phiMap c 3`: if `3 ≤ n ≤ n'` and `phiMap c 3 n = phiMap c 3 n'`, then
`n` and `n'` have the same parity and every integer `m ∈ (n, n']` has shifted remainder
`(m - 1) % (2 * c) + 1 ≥ 6`. -/
theorem phiMap_three_eq_imp_rem_ge_six {c n n' : ℕ} (hc : 3 ≤ c) (hn : 3 ≤ n) (hnn' : n ≤ n')
    (hphi : phiMap c 3 n = phiMap c 3 n') :
    n % 2 = n' % 2 ∧ ∀ m, n < m → m ≤ n' → 6 ≤ (m - 1) % (2 * c) + 1 := by
  refine ⟨?_, ?_⟩
  · rw [← phiMap_mod_two hc (by decide) hn, hphi, phiMap_mod_two hc (by decide) (by omega)]
  · obtain ⟨q, s, hs1, hs2, hneq⟩ := nat_block_decompose c (by omega) (by omega : 1 ≤ n)
    obtain ⟨q', s', hs1', hs2', hn'eq⟩ := nat_block_decompose c (by omega) (by omega : 1 ≤ n')
    have hb1 := phiMap_three_bounds hc hs1 hs2 (by omega : 3 ≤ 2 * c * q + s)
    have hb2 := phiMap_three_bounds hc hs1' hs2' (by omega : 3 ≤ 2 * c * q' + s')
    rw [hneq, hn'eq] at hphi hnn'
    have hqq' : q = q' := by omega
    subst hqq'
    have hss' : s ≤ s' := by omega
    intro m hm1 hm2
    by_cases heq : s = s'
    · subst heq; omega
    · have hlt : s < s' := by omega
      have hs_ge5 : 5 ≤ s := by
        rw [phiMap_three_mul_add_eq hc hs1 hs2 (by omega),
          phiMap_three_mul_add_eq hc hs1' hs2' (by omega)] at hphi
        split_ifs at hphi <;> omega
      have hm_eq : m - 1 = (m - 1 - 2 * c * q) + 2 * c * q := by omega
      have hm_lt : m - 1 - 2 * c * q < 2 * c := by omega
      rw [hm_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm_lt]
      omega

/-- Comparison between `6 * q + remMap c r + 1` and `phiMap c 1 (2 * c * q + r + 1)` for
`3 ≤ c` and `1 ≤ r ≤ 2 * c`: they agree except when `r + 1` is an odd integer in
`[5, 2 * c - 3]`, where `phiMap c 1 (2 * c * q + r + 1) = 6 * q + 3` while
`6 * q + remMap c r + 1 = 6 * q + 5`. -/
theorem phiMap_two_vs_phiMap_one {c q r : ℕ} (hc : 3 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    (5 ≤ r + 1 ∧ r + 1 ≤ 2 * c - 3 ∧ (r + 1) % 2 = 1 →
      phiMap c 1 (2 * c * q + r + 1) = 6 * q + 3 ∧ 6 * q + remMap c r + 1 = 6 * q + 5) ∧
    (¬ (5 ≤ r + 1 ∧ r + 1 ≤ 2 * c - 3 ∧ (r + 1) % 2 = 1) →
      6 * q + remMap c r + 1 = phiMap c 1 (2 * c * q + r + 1)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hr_gt2 : 2 < r := by omega
    have hr_lt : r < 2 * c - 1 := by omega
    have hr_even : r % 2 = 0 := by omega
    rw [show 2 * c * q + r + 1 = 2 * c * q + (r + 1) + 1 - 1 by omega,
      phiMap_mul_add le_rfl (by omega) (by omega),
      remMap_odd_of_gt_two (by omega) (by omega) h3,
      remMap_even_of_gt_two hr_gt2 hr_lt hr_even]
    exact ⟨rfl, rfl⟩
  · intro hnot
    by_cases hr2c : r = 2 * c
    · subst hr2c
      rw [remMap_two_mul hc,
        show 2 * c * q + 2 * c + 1 = 2 * c * (q + 1) + 1 + 1 - 1 by rw [Nat.add_sub_cancel]; ring,
        phiMap_mul_add le_rfl le_rfl (by omega), remMap_one]
      omega
    · rw [show 2 * c * q + r + 1 = 2 * c * q + (r + 1) + 1 - 1 by omega,
        phiMap_mul_add le_rfl (by omega) (by omega)]
      rcases (by omega : r = 1 ∨ r = 2 ∨ r = 2 * c - 2 ∨ r = 2 * c - 1 ∨
          (2 < r ∧ r < 2 * c - 2)) with
        rfl | rfl | hr_2c2 | hr_2c1 | ⟨hr_gt2, hr_lt⟩
      · rw [remMap_one, remMap_two]; omega
      · rw [remMap_two, remMap_odd_of_gt_two (by decide) (by omega) rfl]; omega
      · rw [hr_2c2, remMap_even_of_gt_two (by omega) (by omega) (by omega),
          show 2 * c - 2 + 1 = 2 * c - 1 by omega, remMap_two_mul_sub_one hc]; omega
      · rw [hr_2c1, remMap_two_mul_sub_one hc, show 2 * c - 1 + 1 = 2 * c by omega,
          remMap_two_mul hc]; omega
      · have hr_odd : r % 2 = 1 := by omega
        rw [remMap_odd_of_gt_two hr_gt2 (by omega) hr_odd,
          remMap_even_of_gt_two (by omega) (by omega) (by omega)]; omega

/-! ### 3. Innumber/Outnumber Bijections, Additivity, and Floor/Ceiling Bounds -/

private lemma phiMap_one_six_block {c k b r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    phiMap c 1 (k * (12 * c) + (2 * c * b + r)) = 36 * k + 6 * b + remMap c r := by
  have hmul : k * (12 * c) + (2 * c * b + r) = 2 * c * (6 * k + b) + r := by ring
  rw [hmul, show 2 * c * (6 * k + b) + r = 2 * c * (6 * k + b) + r + 1 - 1 by omega,
    phiMap_mul_add le_rfl hr1 hr2]
  omega

private lemma block_mod_two_mul_iff {c k b r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    ((k * (12 * c) + (2 * c * b + r)) % (2 * c) = 1 ↔ r = 1) ∧
    ((k * (12 * c) + (2 * c * b + r)) % (2 * c) = 0 ↔ r = 2 * c) := by
  rw [show k * (12 * c) + (2 * c * b + r) = r + (6 * k + b) * (2 * c) by ring,
    Nat.add_mul_mod_self_right]
  by_cases hr2c : r = 2 * c
  · subst hr2c; rw [Nat.mod_self]; constructor <;> constructor <;> intro h <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]; constructor <;> constructor <;> intro h <;> omega

private lemma block_mod_twelve_mul_eq_iff {c k b r t : ℕ} (hc : 3 ≤ c) (hb : b < 6)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) (ht : t = 1 ∨ t = 2) :
    (k * (12 * c) + (2 * c * b + r)) % (12 * c) = 4 * c + t ↔ b = 2 ∧ r = t := by
  have hlt12 : 2 * c * b + r ≤ 12 * c := by nlinarith
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  by_cases h12 : 2 * c * b + r = 12 * c
  · rw [h12, Nat.mod_self]
    have hb5 : b = 5 := by nlinarith
    constructor <;> intro h <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro heq
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | rfl | hb3
      · exfalso; omega
      · exfalso; omega
      · exact ⟨rfl, by omega⟩
      · exfalso
        have h3b : 2 * c * 3 ≤ 2 * c * b := Nat.mul_le_mul_left (2 * c) hb3
        have h6c : 6 * c = 2 * c * 3 := by ring
        omega
    · rintro ⟨rfl, rfl⟩; omega

private lemma isInnumber_block_iff {c k b r : ℕ} (hc : 3 ≤ c) (hb : b < 6)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    IsInnumber c (k * (12 * c) + (2 * c * b + r)) ↔ r = 1 ∨ (b = 2 ∧ r = 2) := by
  rw [isInnumber_iff, (block_mod_two_mul_iff hr1 hr2).1,
    block_mod_twelve_mul_eq_iff hc hb hr1 hr2 (.inr rfl)]
  exact and_iff_right (by omega)

private lemma isOutnumber_block_iff {c k b r : ℕ} (hc : 3 ≤ c) (hb : b < 6)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * c) :
    IsOutnumber c (k * (12 * c) + (2 * c * b + r)) ↔ r = 2 * c ∨ (b = 2 ∧ r = 1) := by
  rw [isOutnumber_iff, (block_mod_two_mul_iff hr1 hr2).2,
    block_mod_twelve_mul_eq_iff hc hb hr1 hr2 (.inl rfl)]
  exact and_iff_right (by omega)

private lemma twelve_block_decompose (c : ℕ) {n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) :
    ∃ k b r, b < 6 ∧ 1 ≤ r ∧ r ≤ 2 * c ∧ n = k * (12 * c) + (2 * c * b + r) := by
  obtain ⟨q, r, hr1, hr2, hnq⟩ := nat_block_decompose c hc hn
  refine ⟨q / 6, q % 6, r, Nat.mod_lt _ (by decide), hr1, hr2, ?_⟩
  have := Nat.div_add_mod q 6
  nlinarith

/-- `phiMap c 1` preserves and reflects innumbers between parameter `c` and parameter `3`. -/
theorem isInnumber_three_phiMap_one_iff {c n : ℕ} (hc : 3 ≤ c) (hn : 1 ≤ n) :
    IsInnumber 3 (phiMap c 1 n) ↔ IsInnumber c n := by
  obtain ⟨k, b, r, hb, hr1, hr2, hn_eq⟩ := twelve_block_decompose c (by omega) hn
  have hrb := remMap_bounds c r
  rw [hn_eq, phiMap_one_six_block hr1 hr2,
    show 36 * k + 6 * b + remMap c r = k * (12 * 3) + (2 * 3 * b + remMap c r) by ring,
    isInnumber_block_iff (by decide) hb hrb.1 hrb.2,
    isInnumber_block_iff hc hb hr1 hr2,
    remMap_eq_one_iff hc hr1 hr2, remMap_eq_two_iff hc hr1 hr2]

/-- `phiMap c 1` preserves and reflects outnumbers between parameter `c` and parameter `3`. -/
theorem isOutnumber_three_phiMap_one_iff {c n : ℕ} (hc : 3 ≤ c) (hn : 1 ≤ n) :
    IsOutnumber 3 (phiMap c 1 n) ↔ IsOutnumber c n := by
  obtain ⟨k, b, r, hb, hr1, hr2, hn_eq⟩ := twelve_block_decompose c (by omega) hn
  have hrb := remMap_bounds c r
  rw [hn_eq, phiMap_one_six_block hr1 hr2,
    show 36 * k + 6 * b + remMap c r = k * (12 * 3) + (2 * 3 * b + remMap c r) by ring,
    isOutnumber_block_iff (by decide) hb hrb.1 hrb.2,
    isOutnumber_block_iff hc hb hr1 hr2,
    remMap_eq_six_iff hc hr1 hr2, remMap_eq_one_iff hc hr1 hr2]

/-- `phiMap c 1` induces a bijection from the innumbers of `{1, 2 * c}` to the innumbers of
`{1, 6}`. -/
theorem phiMap_one_bijOn_innumbers {c : ℕ} (hc : 3 ≤ c) :
    Set.BijOn (phiMap c 1) {n | IsInnumber c n} {n | IsInnumber 3 n} := by
  refine ⟨fun n hn ↦ (isInnumber_three_phiMap_one_iff hc hn.1).mpr hn, ?_, ?_⟩
  · intro n₁ hn₁ n₂ hn₂ hphi
    obtain ⟨k₁, b₁, r₁, hb₁, hr1₁, hr2₁, hn₁eq⟩ := twelve_block_decompose c (by omega) hn₁.1
    obtain ⟨k₂, b₂, r₂, hb₂, hr1₂, hr2₂, hn₂eq⟩ := twelve_block_decompose c (by omega) hn₂.1
    rw [hn₁eq] at hn₁ hphi; rw [hn₂eq] at hn₂ hphi
    have hin₁ := (isInnumber_block_iff hc hb₁ hr1₁ hr2₁).mp hn₁
    have hin₂ := (isInnumber_block_iff hc hb₂ hr1₂ hr2₂).mp hn₂
    rw [phiMap_one_six_block hr1₁ hr2₁, phiMap_one_six_block hr1₂ hr2₂] at hphi
    have hrm₁ : remMap c r₁ = r₁ := by rcases hin₁ with rfl | ⟨rfl, rfl⟩ <;> simp
    have hrm₂ : remMap c r₂ = r₂ := by rcases hin₂ with rfl | ⟨rfl, rfl⟩ <;> simp
    rw [hrm₁, hrm₂] at hphi
    have hkb : k₁ = k₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
      rcases hin₁ with rfl | ⟨_, rfl⟩ <;> rcases hin₂ with rfl | ⟨_, rfl⟩ <;> omega
    rw [hn₁eq, hn₂eq, hkb.1, hkb.2.1, hkb.2.2]
  · intro m hm
    obtain ⟨k, b, t, hb, ht1, ht2, hm_eq⟩ := twelve_block_decompose 3 (by decide) hm.1
    rw [hm_eq] at hm
    have hin := (isInnumber_block_iff (by decide) hb ht1 ht2).mp hm
    refine ⟨k * (12 * c) + (2 * c * b + t), ?_, ?_⟩
    · exact (isInnumber_block_iff hc hb (by omega) (by omega)).mpr hin
    · rw [phiMap_one_six_block (by omega) (by omega)]
      have hrm : remMap c t = t := by rcases hin with rfl | ⟨rfl, rfl⟩ <;> simp
      rw [hrm, hm_eq]; ring

/-- `phiMap c 1` induces a bijection from the outnumbers of `{1, 2 * c}` to the outnumbers of
`{1, 6}`. -/
theorem phiMap_one_bijOn_outnumbers {c : ℕ} (hc : 3 ≤ c) :
    Set.BijOn (phiMap c 1) {n | IsOutnumber c n} {n | IsOutnumber 3 n} := by
  refine ⟨fun n hn ↦ (isOutnumber_three_phiMap_one_iff hc hn.1).mpr hn, ?_, ?_⟩
  · intro n₁ hn₁ n₂ hn₂ hphi
    obtain ⟨k₁, b₁, r₁, hb₁, hr1₁, hr2₁, hn₁eq⟩ := twelve_block_decompose c (by omega) hn₁.1
    obtain ⟨k₂, b₂, r₂, hb₂, hr1₂, hr2₂, hn₂eq⟩ := twelve_block_decompose c (by omega) hn₂.1
    rw [hn₁eq] at hn₁ hphi; rw [hn₂eq] at hn₂ hphi
    have hout₁ := (isOutnumber_block_iff hc hb₁ hr1₁ hr2₁).mp hn₁
    have hout₂ := (isOutnumber_block_iff hc hb₂ hr1₂ hr2₂).mp hn₂
    rw [phiMap_one_six_block hr1₁ hr2₁, phiMap_one_six_block hr1₂ hr2₂] at hphi
    have hkb : k₁ = k₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
      rcases hout₁ with rfl | ⟨_, rfl⟩ <;> rcases hout₂ with rfl | ⟨_, rfl⟩
      · rw [remMap_two_mul hc] at hphi; omega
      · rw [remMap_two_mul hc, remMap_one] at hphi; omega
      · rw [remMap_two_mul hc, remMap_one] at hphi; omega
      · rw [remMap_one] at hphi; omega
    rw [hn₁eq, hn₂eq, hkb.1, hkb.2.1, hkb.2.2]
  · intro m hm
    obtain ⟨k, b, t, hb, ht1, ht2, hm_eq⟩ := twelve_block_decompose 3 (by decide) hm.1
    rw [hm_eq] at hm
    have hout := (isOutnumber_block_iff (by decide) hb ht1 ht2).mp hm
    rcases hout with rfl | ⟨rfl, rfl⟩
    · refine ⟨k * (12 * c) + (2 * c * b + 2 * c), ?_, ?_⟩
      · exact (isOutnumber_block_iff hc hb (by omega) le_rfl).mpr (.inl rfl)
      · rw [phiMap_one_six_block (by omega) le_rfl, remMap_two_mul hc, hm_eq]; ring
    · refine ⟨k * (12 * c) + (2 * c * 2 + 1), ?_, ?_⟩
      · exact (isOutnumber_block_iff hc (by decide) le_rfl (by omega)).mpr (.inr ⟨rfl, rfl⟩)
      · rw [phiMap_one_six_block le_rfl (by omega), remMap_one, hm_eq]; ring

private lemma phiMap_one_of_isInnumber {c h : ℕ} (hc : 3 ≤ c) (hh : IsInnumber c h) :
    ∃ q s, (s = 1 ∨ s = 2) ∧ h = 2 * c * q + s ∧ phiMap c 1 h = 6 * q + s := by
  obtain ⟨q, s, hs1, hs2, h_eq⟩ := nat_block_decompose c (by omega) hh.1
  have hmod2 : s % (2 * c) = h % (2 * c) := by
    rw [h_eq, show 2 * c * q + s = s + q * (2 * c) by ring, Nat.add_mul_mod_self_right]
  have hs_mem : s = 1 ∨ s = 2 := by
    rcases hh.2 with h1 | h2
    · rw [← hmod2] at h1
      have hs_lt : s < 2 * c := by
        by_contra hge; have heq : s = 2 * c := by omega
        subst heq; simp at h1
      rw [Nat.mod_eq_of_lt hs_lt] at h1; exact .inl h1
    · have hmod := Nat.mod_mod_of_dvd h (⟨6, by ring⟩ : 2 * c ∣ 12 * c)
      rw [h2] at hmod
      have h4c2 : (4 * c + 2) % (2 * c) = 2 := by
        rw [show 4 * c + 2 = 2 + 2 * (2 * c) by ring, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h4c2, ← hmod2] at hmod
      have hs_lt : s < 2 * c := by
        by_contra hge; have heq : s = 2 * c := by omega
        subst heq; simp at hmod
      rw [Nat.mod_eq_of_lt hs_lt] at hmod; exact .inr hmod.symm
  refine ⟨q, s, hs_mem, h_eq, ?_⟩
  rw [show h = 2 * c * q + s + 1 - 1 by omega, phiMap_mul_add le_rfl hs1 hs2]
  rcases hs_mem with rfl | rfl <;> simp

private lemma phiMap_one_of_isOutnumber {c h : ℕ} (hc : 3 ≤ c) (hh : IsOutnumber c h) :
    ∃ q t, (t = 0 ∨ t = 1) ∧ (t = 0 → 1 ≤ q) ∧ h = 2 * c * q + t ∧ phiMap c 1 h = 6 * q + t := by
  let q := h / (2 * c)
  let t := h % (2 * c)
  have h_eq : h = 2 * c * q + t := by
    dsimp only [q, t]; have := Nat.div_add_mod h (2 * c); omega
  have ht_mem : t = 0 ∨ t = 1 := by
    rcases hh.2 with h1 | h2
    · exact .inl h1
    · have hmod := Nat.mod_mod_of_dvd h (⟨6, by ring⟩ : 2 * c ∣ 12 * c)
      rw [h2] at hmod
      have h4c1 : (4 * c + 1) % (2 * c) = 1 := by
        rw [show 4 * c + 1 = 1 + 2 * (2 * c) by ring, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h4c1] at hmod; exact .inr hmod.symm
  refine ⟨q, t, ht_mem, fun ht0 ↦ ?_, h_eq, ?_⟩
  · have hpos := hh.1; rw [h_eq, ht0] at hpos; nlinarith
  · rcases ht_mem with ht0 | ht1
    · have hq : 1 ≤ q := by have hpos := hh.1; rw [h_eq, ht0] at hpos; nlinarith
      have hmul := two_mul_sub_one_add (c := c) hq
      rw [show h = 2 * c * (q - 1) + 2 * c + 1 - 1 by rw [h_eq, ht0]; omega,
        phiMap_mul_add le_rfl (by omega) le_rfl, remMap_two_mul hc, ht0]
      omega
    · rw [show h = 2 * c * q + 1 + 1 - 1 by rw [h_eq, ht1]; omega,
        phiMap_mul_add le_rfl le_rfl (by omega), remMap_one, ht1]
      omega

private lemma entering_list_sum {c : ℕ} (hc : 3 ≤ c) :
    ∀ O : List ℕ, IsEnteringPartition c O →
      ∃ Q S, O.sum = 2 * c * Q + S ∧ (O.map (phiMap c 1)).sum = 6 * Q + S ∧
        O.length ≤ S ∧ S ≤ 2 * O.length ∧ (S = 2 * O.length → ∀ h ∈ O, h % (2 * c) = 2)
  | [], _ => ⟨0, 0, by simp, by simp, le_rfl, le_rfl, fun _ _ hx ↦ by simp at hx⟩
  | a :: l, hent => by
    obtain ⟨q₁, s₁, hs₁, ha, hpa⟩ := phiMap_one_of_isInnumber hc (hent a List.mem_cons_self)
    obtain ⟨Q, S, hl_sum, hl_phi, hl_lo, hl_hi, hl_mod⟩ :=
      entering_list_sum hc l (fun x hx ↦ hent x (List.mem_cons_of_mem a hx))
    refine ⟨q₁ + Q, s₁ + S, ?_, ?_, by simp; omega, by simp; omega, fun hS x hx ↦ ?_⟩
    · simp only [List.sum_cons, ha, hl_sum]; ring
    · simp only [List.map_cons, List.sum_cons, hpa, hl_phi]; ring
    · simp only [List.length_cons] at hS
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hs1_eq : s₁ = 2 := by omega
        rw [ha, hs1_eq, show 2 * c * q₁ + 2 = 2 + q₁ * (2 * c) by ring, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      · exact hl_mod (by omega) x hx'

private lemma exiting_list_sum {c : ℕ} (hc : 3 ≤ c) :
    ∀ O : List ℕ, IsExitingPartition c O →
      ∃ Q T, O.sum = 2 * c * Q + T ∧ (O.map (phiMap c 1)).sum = 6 * Q + T ∧
        T ≤ O.length ∧ (T = 0 → O ≠ [] → 1 ≤ Q) ∧ O.length ≤ O.sum
  | [], _ => ⟨0, 0, by simp, by simp, le_rfl, fun _ hne ↦ (hne rfl).elim, le_rfl⟩
  | a :: l, hext => by
    have ha_ext := hext a List.mem_cons_self
    obtain ⟨q₁, t₁, ht₁, hq₁, ha, hpa⟩ := phiMap_one_of_isOutnumber hc ha_ext
    obtain ⟨Q, T, hl_sum, hl_phi, hl_hi, hl_Q, hl_pos⟩ :=
      exiting_list_sum hc l (fun x hx ↦ hext x (List.mem_cons_of_mem a hx))
    refine ⟨q₁ + Q, t₁ + T, ?_, ?_, by simp; omega, fun hT _ ↦ ?_, ?_⟩
    · simp only [List.sum_cons, ha, hl_sum]; ring
    · simp only [List.map_cons, List.sum_cons, hpa, hl_phi]; ring
    · have := hq₁ (by omega); omega
    · simp only [List.length_cons, List.sum_cons]; have := ha_ext.1; omega

private lemma list_length_le_sum_pos : ∀ {O : List ℕ}, (∀ h ∈ O, 1 ≤ h) → O.length ≤ O.sum
  | [], _ => le_rfl
  | a :: l, hpos => by
    simp only [List.length_cons, List.sum_cons]
    have ha := hpos a List.mem_cons_self
    have hl := list_length_le_sum_pos (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
    omega

/-- Additivity of `phiMap` on entering and exiting partitions of length `p ∈ {2, 3, 4}`, excluding
the single length-`4` case where all four parts are congruent to `2` modulo `2 * c`. -/
theorem sum_phiMap_one_eq_phiMap_sum {c p : ℕ} {O : List ℕ} (hc : 3 ≤ c) (hp2 : 2 ≤ p)
    (hp4 : p ≤ 4) (hlen : O.length = p)
    (hpart : IsEnteringPartition c O ∨ IsExitingPartition c O)
    (hne : ¬ (p = 4 ∧ ∀ h ∈ O, h % (2 * c) = 2)) :
    (O.map (phiMap c 1)).sum = phiMap c p O.sum := by
  by_cases hc3 : c = 3
  · subst hc3
    have hpos : ∀ h ∈ O, 1 ≤ h := fun h hh ↦ by
      rcases hpart with hent | hext
      · exact (hent h hh).1
      · exact (hext h hh).1
    have hmap : O.map (phiMap 3 1) = O := by
      simpa using List.map_congr_left (fun h hh ↦ phiMap_three_eq le_rfl (hpos h hh))
    have hsum : p ≤ O.sum := by rw [← hlen]; exact list_length_le_sum_pos hpos
    rw [hmap, phiMap_three_eq (by omega) hsum]
  · have hc4 : 4 ≤ c := by omega
    rcases hpart with hent | hext
    · obtain ⟨Q, S, hsum, hphi, hS_lo, hS_hi, hS_mod⟩ := entering_list_sum hc O hent
      rw [hlen] at hS_lo hS_hi hS_mod
      rw [hphi, hsum]
      rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
      · rw [phiMap_two_mul_add_of_le_five hc (by omega) (by omega) (by omega)]
      · rw [phiMap_three_mul_add_of_le_six hc (by omega) (by omega) (by omega)]
      · have hS_le7 : S ≤ 7 := by
          by_contra hgt
          exact hne ⟨rfl, hS_mod (by omega)⟩
        rw [phiMap_four_mul_add_of_le_seven hc4 (by omega) hS_le7 (by omega)]
    · obtain ⟨Q, T, hsum, hphi, hT_hi, hQ, hpos⟩ := exiting_list_sum hc O hext
      rw [hlen] at hT_hi hpos
      have hne_nil : O ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      rw [hphi, hsum]
      by_cases hT : T = 0
      · subst hT
        have hQ1 : 1 ≤ Q := hQ rfl hne_nil
        have hmul := two_mul_sub_one_add (c := c) hQ1
        rw [show 2 * c * Q + 0 = 2 * c * (Q - 1) + 2 * c by omega]
        rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
        · rw [phiMap_two_mul_add_two_mul hc]; omega
        · rw [phiMap_three_mul_add_of_ge_five hc (by omega) le_rfl, Nat.mul_mod_right]; omega
        · rw [phiMap_four_mul_add_of_ge_six hc (by omega) le_rfl, Nat.mul_mod_right]; omega
      · rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
        · rw [phiMap_two_mul_add_of_le_five hc (by omega) (by omega) (by omega)]
        · rw [phiMap_three_mul_add_of_le_six hc (by omega) (by omega) (by omega)]
        · rw [phiMap_four_mul_add_of_le_six hc (by omega) (by omega) (by omega)]

private lemma part_block_bounds {c h : ℕ} (hc : 3 ≤ c) (hh : 1 ≤ h) :
    ∃ q s a b, 1 ≤ s ∧ s ≤ 2 * c ∧ (a = 1 ∨ a = 2) ∧ a ≤ s ∧
      ((b = 1 ∧ s = 1) ∨ b = 2 * c) ∧ s ≤ b ∧ h = 2 * c * q + s ∧
      inFloor c h = 2 * c * q + a ∧ outCeil c h = 2 * c * q + b := by
  obtain ⟨k, m, r, hm, hr1, hr2, h_eq⟩ := twelve_block_decompose c (by omega) hh
  obtain ⟨hf_in, hf_le, hf_max⟩ := inFloor_spec (by omega : 2 ≤ c) hh
  obtain ⟨hg_out, hg_ge, hg_min⟩ := outCeil_spec (by omega : 2 ≤ c) hh
  have hlow_le : k * (12 * c) + (2 * c * m + 1) ≤ inFloor c h :=
    hf_max _ ((isInnumber_block_iff hc hm le_rfl (by omega)).mpr (.inl rfl)) (by omega)
  have hhi_le : outCeil c h ≤ k * (12 * c) + (2 * c * m + 2 * c) :=
    hg_min _ ((isOutnumber_block_iff hc hm (by omega) le_rfl).mpr (.inl rfl)) (by omega)
  let rf := inFloor c h - (k * (12 * c) + 2 * c * m)
  let rg := outCeil c h - (k * (12 * c) + 2 * c * m)
  have hrf_ge : 1 ≤ rf := by omega
  have hrf_le : rf ≤ r := by omega
  have hrg_ge : r ≤ rg := by omega
  have hrg_le : rg ≤ 2 * c := by omega
  have hf_eq : inFloor c h = k * (12 * c) + (2 * c * m + rf) := by omega
  have hg_eq : outCeil c h = k * (12 * c) + (2 * c * m + rg) := by omega
  rw [hf_eq] at hf_in; rw [hg_eq] at hg_out
  obtain hrf1 | ⟨rfl, hrf2⟩ := (isInnumber_block_iff hc hm hrf_ge (by omega)).mp hf_in
  · have hnot : ¬ (m = 2 ∧ 2 ≤ r) := by
      rintro ⟨rfl, hr2'⟩
      have hm_le := hf_max _
        ((isInnumber_block_iff (k := k) hc (by decide) (by decide) (by omega)).mpr
          (.inr ⟨rfl, rfl⟩))
        (by omega)
      omega
    obtain hrg2c | ⟨rfl, hrg1⟩ := (isOutnumber_block_iff hc hm (by omega) hrg_le).mp hg_out
    · have hnot' : ¬ (m = 2 ∧ r = 1) := by
        rintro ⟨rfl, rfl⟩
        have hm_le := hg_min _
          ((isOutnumber_block_iff (k := k) hc (by decide) le_rfl (by omega)).mpr
            (.inr ⟨rfl, rfl⟩))
          (by omega)
        omega
      refine ⟨6 * k + m, r, 1, 2 * c, hr1, hr2, .inl rfl, hr1, .inr rfl, hr2, ?_, ?_, ?_⟩ <;>
        [rw [h_eq]; rw [hf_eq, hrf1]; rw [hg_eq, hrg2c]] <;> ring
    · have hr1' : r = 1 := by omega
      refine ⟨6 * k + 2, 1, 1, 1, le_rfl, by omega, .inl rfl, le_rfl, .inl ⟨rfl, rfl⟩, le_rfl,
        ?_, ?_, ?_⟩ <;> [rw [h_eq, hr1']; rw [hf_eq, hrf1]; rw [hg_eq, hrg1]] <;> ring
  · have hr2' : 2 ≤ r := by omega
    obtain hrg2c | ⟨_, hrg1⟩ := (isOutnumber_block_iff hc (by decide) (by omega) hrg_le).mp hg_out
    · refine ⟨6 * k + 2, r, 2, 2 * c, hr1, hr2, .inr rfl, hr2', .inr rfl, hr2, ?_, ?_, ?_⟩ <;>
        [rw [h_eq]; rw [hf_eq, hrf2]; rw [hg_eq, hrg2c]] <;> ring
    · exfalso; omega

/-- Monotonicity of `phiMap c 1` from `inFloor c h` to `h` for `3 ≤ c` and `1 ≤ h`. -/
theorem phiMap_one_inFloor_le {c h : ℕ} (hc : 3 ≤ c) (hh : 1 ≤ h) :
    phiMap c 1 (inFloor c h) ≤ phiMap c 1 h := by
  obtain ⟨q, s, a, _, hs1, hs2, ha, has, _, _, hh_eq, hf_eq, _⟩ := part_block_bounds hc hh
  conv_lhs => rw [hf_eq]
  conv_rhs => rw [hh_eq]
  rw [show 2 * c * q + s = 2 * c * q + s + 1 - 1 by omega,
    show 2 * c * q + a = 2 * c * q + a + 1 - 1 by omega,
    phiMap_mul_add le_rfl hs1 hs2, phiMap_mul_add le_rfl (by omega) (by omega)]
  rcases ha with rfl | rfl
  · have hrb := (remMap_bounds c s).1
    rw [remMap_one]; omega
  · have hrm_ne : remMap c s ≠ 1 := fun h1 ↦ by
      have := (remMap_eq_one_iff hc hs1 hs2).mp h1; omega
    have hrb := (remMap_bounds c s).1
    rw [remMap_two]; omega

/-- Monotonicity of `phiMap c 1` from `h` to `outCeil c h` for `3 ≤ c` and `1 ≤ h`. -/
theorem phiMap_one_le_outCeil {c h : ℕ} (hc : 3 ≤ c) (hh : 1 ≤ h) :
    phiMap c 1 h ≤ phiMap c 1 (outCeil c h) := by
  obtain ⟨q, s, _, b, hs1, hs2, _, _, hb, _, hh_eq, _, hg_eq⟩ := part_block_bounds hc hh
  rcases hb with ⟨rfl, rfl⟩ | rfl
  · conv_lhs => rw [hh_eq]
    conv_rhs => rw [hg_eq]
  · conv_lhs => rw [hh_eq]
    conv_rhs => rw [hg_eq]
    rw [show 2 * c * q + s = 2 * c * q + s + 1 - 1 by omega,
      show 2 * c * q + 2 * c = 2 * c * q + 2 * c + 1 - 1 by omega,
      phiMap_mul_add le_rfl hs1 hs2, phiMap_mul_add le_rfl (by omega) le_rfl, remMap_two_mul hc]
    have hrb := (remMap_bounds c s).2
    omega

/-- For `3 ≤ c`, `1 ≤ p ≤ 3`, and `IsPartitionOf O n p`, the sum of `phiMap c 1` over
`partFloor c O` is at most its sum over `O`. -/
theorem sum_phiMap_one_partFloor_le {c p n : ℕ} {O : List ℕ} (hc : 3 ≤ c)
    (hp1 : 1 ≤ p) (hp3 : p ≤ 3) (hO : IsPartitionOf O n p) :
    ((partFloor c O).map (phiMap c 1)).sum ≤ (O.map (phiMap c 1)).sum := by
  have hlen := hO.length_eq
  rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl
  · obtain ⟨a, rfl⟩ : ∃ a, O = [a] := by
      rcases O with _ | ⟨a, _ | l⟩ <;> simp at hlen; exact ⟨a, rfl⟩
    rw [partFloor_def]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact phiMap_one_inFloor_le hc (hO.one_le (h := a) (by simp))
  · obtain ⟨a, b, rfl⟩ : ∃ a b, O = [a, b] := by
      rcases O with _ | ⟨a, _ | ⟨b, _ | l⟩⟩ <;> simp at hlen; exact ⟨a, b, rfl⟩
    rw [partFloor_def]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact Nat.add_le_add (phiMap_one_inFloor_le hc (hO.one_le (h := a) (by simp)))
      (phiMap_one_inFloor_le hc (hO.one_le (h := b) (by simp)))
  · obtain ⟨a, b, d, rfl⟩ : ∃ a b d, O = [a, b, d] := by
      rcases O with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | l⟩⟩⟩ <;> simp at hlen; exact ⟨a, b, d, rfl⟩
    have ha := phiMap_one_inFloor_le hc (hO.one_le (h := a) (by simp))
    have hb := phiMap_one_inFloor_le hc (hO.one_le (h := b) (by simp))
    have hd := phiMap_one_inFloor_le hc (hO.one_le (h := d) (by simp))
    rw [partFloor_def]
    simp only [List.map_cons, List.map_nil]
    split_ifs with hadj
    · obtain ⟨ha2, hb2, _⟩ := hadj
      have hsub : ∀ x : ℕ, x % (2 * c) = 2 → phiMap c 1 (x - 1) ≤ phiMap c 1 x := by
        intro x hx2
        have hx_pos : 2 ≤ x := by
          by_contra hlt; have hx01 : x = 0 ∨ x = 1 := by omega
          rcases hx01 with rfl | rfl
          · simp at hx2
          · rw [Nat.mod_eq_of_lt (by omega)] at hx2; omega
        let q := x / (2 * c)
        have hx_eq : x = 2 * c * q + 2 := by
          dsimp only [q]; have := Nat.div_add_mod x (2 * c); omega
        rw [hx_eq, show 2 * c * q + 2 - 1 = 2 * c * q + 1 + 1 - 1 by omega,
          phiMap_mul_add le_rfl le_rfl (by omega),
          show 2 * c * q + 2 = 2 * c * q + 2 + 1 - 1 by omega,
          phiMap_mul_add le_rfl (by decide) (by omega), remMap_one, remMap_two]
        omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact Nat.add_le_add (le_trans (hsub _ ha2) ha)
        (Nat.add_le_add (le_trans (hsub _ hb2) hb) hd)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact Nat.add_le_add ha (Nat.add_le_add hb hd)

private lemma block_mod_two_mul_small {c q a : ℕ} (ha : a < 2 * c) :
    (2 * c * q + a) % (2 * c) = a := by
  rw [show 2 * c * q + a = a + q * (2 * c) by ring, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ha]

private lemma phiMap_partFloor_le_and_le_partCeil_two {c n h₁ h₂ : ℕ} (hc : 3 ≤ c)
    (hh₁_pos : 1 ≤ h₁) (hh₂_pos : 1 ≤ h₂) (hsum : h₁ + h₂ = n) :
    phiMap c 2 (partFloor c [h₁, h₂]).sum ≤ phiMap c 2 n ∧
      phiMap c 2 n ≤ phiMap c 2 (partCeil c [h₁, h₂]).sum := by
  obtain ⟨q₁, s₁, a₁, b₁, hs1₁, hs2₁, ha₁, has₁, hb₁, hsb₁, hh₁, hf₁, hg₁⟩ :=
    part_block_bounds hc hh₁_pos
  obtain ⟨q₂, s₂, a₂, b₂, hs1₂, hs2₂, ha₂, has₂, hb₂, hsb₂, hh₂, hf₂, hg₂⟩ :=
    part_block_bounds hc hh₂_pos
  have hn_eq : n = 2 * c * (q₁ + q₂) + (s₁ + s₂) := by rw [← hsum, hh₁, hh₂]; ring
  have hadd_q : 2 * c * (q₁ + q₂ + 1) = 2 * c * (q₁ + q₂) + 2 * c := by ring
  have h_n_val : (s₁ + s₂ ≤ 2 * c → 6 * (q₁ + q₂) + (a₁ + a₂) ≤ phiMap c 2 n ∧
      phiMap c 2 n ≤ 6 * (q₁ + q₂) + 6) ∧
      (2 * c < s₁ + s₂ → 6 * (q₁ + q₂) + 7 ≤ phiMap c 2 n ∧
      phiMap c 2 n ≤ 6 * (q₁ + q₂) + 12) := by
    constructor
    · intro hle
      rw [hn_eq, phiMap_two_mul_add_eq hc (by omega) hle (by omega)]; split_ifs <;> omega
    · intro hgt
      rw [hn_eq, show 2 * c * (q₁ + q₂) + (s₁ + s₂) =
        2 * c * (q₁ + q₂ + 1) + (s₁ + s₂ - 2 * c) by rw [hadd_q]; omega]
      have hb := phiMap_two_bounds hc (q := q₁ + q₂ + 1) (s := s₁ + s₂ - 2 * c)
        (by omega) (by omega) (by rw [hadd_q]; omega)
      omega
  constructor
  · rw [partFloor_def]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, hf₁, hf₂]
    rw [show 2 * c * q₁ + a₁ + (2 * c * q₂ + a₂) = 2 * c * (q₁ + q₂) + (a₁ + a₂) by ring,
      phiMap_two_mul_add_of_le_five hc (by omega) (by omega) (by omega)]
    by_cases hle : s₁ + s₂ ≤ 2 * c
    · exact (h_n_val.1 hle).1
    · have := (h_n_val.2 (by omega)).1; omega
  · rw [partCeil_def]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, hg₁, hg₂]
    rw [show 2 * c * q₁ + b₁ + (2 * c * q₂ + b₂) = 2 * c * (q₁ + q₂) + (b₁ + b₂) by ring]
    have h_mixed : b₁ + b₂ = 2 * c + 1 →
        phiMap c 2 n ≤ phiMap c 2 (2 * c * (q₁ + q₂) + (b₁ + b₂)) := by
      intro hB
      rw [hB, show 2 * c * (q₁ + q₂) + (2 * c + 1) = 2 * c * (q₁ + q₂ + 1) + 1 by ring,
        phiMap_two_mul_add_of_le_five hc le_rfl (by decide) (by rw [hadd_q]; omega)]
      by_cases hle : s₁ + s₂ ≤ 2 * c
      · exact le_trans (h_n_val.1 hle).2 (by omega)
      · have hS_eq : s₁ + s₂ = 2 * c + 1 := by omega
        rw [hn_eq, hS_eq, show 2 * c * (q₁ + q₂) + (2 * c + 1) =
          2 * c * (q₁ + q₂ + 1) + 1 by ring,
          phiMap_two_mul_add_of_le_five hc le_rfl (by decide) (by rw [hadd_q]; omega)]
    rcases hb₁ with ⟨rfl, rfl⟩ | rfl <;> rcases hb₂ with ⟨rfl, rfl⟩ | rfl
    · rw [hn_eq]
    · exact h_mixed (by ring)
    · exact h_mixed (by ring)
    · rw [show 2 * c * (q₁ + q₂) + (2 * c + 2 * c) = 2 * c * (q₁ + q₂ + 1) + 2 * c by ring,
        phiMap_two_mul_add_two_mul hc]
      by_cases hle : s₁ + s₂ ≤ 2 * c
      · exact le_trans (h_n_val.1 hle).2 (by omega)
      · exact (h_n_val.2 (by omega)).2

private lemma phiMap_three_n_bounds {c n q₁ q₂ q₃ s₁ s₂ s₃ : ℕ} (hc : 3 ≤ c)
    (hs1 : 3 ≤ s₁ + s₂ + s₃) (hs2 : s₁ + s₂ + s₃ ≤ 6 * c)
    (hn_eq : n = 2 * c * (q₁ + q₂ + q₃) + (s₁ + s₂ + s₃)) :
    (s₁ + s₂ + s₃ ≤ 2 * c →
      phiMap c 3 n = if s₁ + s₂ + s₃ ≤ 6 then 6 * (q₁ + q₂ + q₃) + (s₁ + s₂ + s₃)
        else 6 * (q₁ + q₂ + q₃) + 6 - (s₁ + s₂ + s₃) % 2) ∧
    (2 * c < s₁ + s₂ + s₃ → s₁ + s₂ + s₃ ≤ 4 * c →
      6 * (q₁ + q₂ + q₃) + 7 ≤ phiMap c 3 n ∧ phiMap c 3 n ≤ 6 * (q₁ + q₂ + q₃) + 12) ∧
    (4 * c < s₁ + s₂ + s₃ →
      6 * (q₁ + q₂ + q₃) + 13 ≤ phiMap c 3 n ∧ phiMap c 3 n ≤ 6 * (q₁ + q₂ + q₃) + 18) := by
  have hadd1 : 2 * c * (q₁ + q₂ + q₃ + 1) = 2 * c * (q₁ + q₂ + q₃) + 2 * c := by ring
  have hadd2 : 2 * c * (q₁ + q₂ + q₃ + 2) = 2 * c * (q₁ + q₂ + q₃) + 4 * c := by ring
  refine ⟨fun hle ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [hn_eq, phiMap_three_mul_add_eq hc (by omega) hle (by omega)]
  · rw [hn_eq, show 2 * c * (q₁ + q₂ + q₃) + (s₁ + s₂ + s₃) =
      2 * c * (q₁ + q₂ + q₃ + 1) + (s₁ + s₂ + s₃ - 2 * c) by rw [hadd1]; omega]
    have hb := phiMap_three_bounds hc (q := q₁ + q₂ + q₃ + 1) (s := s₁ + s₂ + s₃ - 2 * c)
      (by omega) (by omega) (by rw [hadd1]; omega)
    omega
  · rw [hn_eq, show 2 * c * (q₁ + q₂ + q₃) + (s₁ + s₂ + s₃) =
      2 * c * (q₁ + q₂ + q₃ + 2) + (s₁ + s₂ + s₃ - 4 * c) by rw [hadd2]; omega]
    have hb := phiMap_three_bounds hc (q := q₁ + q₂ + q₃ + 2) (s := s₁ + s₂ + s₃ - 4 * c)
      (by omega) (by omega) (by rw [hadd2]; omega)
    omega

private lemma phiMap_partFloor_le_three {c n h₁ h₂ h₃ : ℕ} (hc : 3 ≤ c)
    (hh₁_pos : 1 ≤ h₁) (hh₂_pos : 1 ≤ h₂) (hh₃_pos : 1 ≤ h₃) (hsum : h₁ + (h₂ + h₃) = n) :
    phiMap c 3 (partFloor c [h₁, h₂, h₃]).sum ≤ phiMap c 3 n := by
  obtain ⟨q₁, s₁, a₁, _, hs1₁, hs2₁, ha₁, has₁, _, _, hh₁, hf₁, _⟩ :=
    part_block_bounds hc hh₁_pos
  obtain ⟨q₂, s₂, a₂, _, hs1₂, hs2₂, ha₂, has₂, _, _, hh₂, hf₂, _⟩ :=
    part_block_bounds hc hh₂_pos
  obtain ⟨q₃, s₃, a₃, _, hs1₃, hs2₃, ha₃, has₃, _, _, hh₃, hf₃, _⟩ :=
    part_block_bounds hc hh₃_pos
  have hn_eq : n = 2 * c * (q₁ + q₂ + q₃) + (s₁ + s₂ + s₃) := by
    rw [← hsum, hh₁, hh₂, hh₃]; ring
  have hval := phiMap_three_n_bounds hc (by omega) (by omega) hn_eq
  have h_lo : ∀ A, 3 ≤ A → A ≤ 5 → A ≤ s₁ + s₂ + s₃ →
      phiMap c 3 (2 * c * (q₁ + q₂ + q₃) + A) ≤ phiMap c 3 n := by
    intro A hA1 hA2 hAS
    rw [phiMap_three_mul_add_of_le_six hc (by omega) (by omega) (by omega)]
    by_cases h1 : s₁ + s₂ + s₃ ≤ 2 * c
    · rw [hval.1 h1]; split_ifs <;> omega
    · by_cases h2 : s₁ + s₂ + s₃ ≤ 4 * c
      · have := (hval.2.1 (by omega) h2).1; omega
      · have := (hval.2.2 (by omega)).1; omega
  have hm₁ : (2 * c * q₁ + a₁) % (2 * c) = a₁ := block_mod_two_mul_small (by omega)
  have hm₂ : (2 * c * q₂ + a₂) % (2 * c) = a₂ := block_mod_two_mul_small (by omega)
  have hm₃ : (2 * c * q₃ + a₃) % (2 * c) = a₃ := block_mod_two_mul_small (by omega)
  rw [partFloor_def]; simp only [List.map_cons, List.map_nil, hf₁, hf₂, hf₃, hm₁, hm₂, hm₃]
  split_ifs with hadj
  · rcases hadj with ⟨rfl, rfl, rfl⟩
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [show 2 * c * q₁ + 2 - 1 + (2 * c * q₂ + 2 - 1 + (2 * c * q₃ + 2)) =
      2 * c * (q₁ + q₂ + q₃) + 4 by omega]
    exact h_lo 4 (by decide) (by decide) (by omega)
  · simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    have ha_le5 : a₁ + a₂ + a₃ ≤ 5 := by
      rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;>
        rcases ha₃ with rfl | rfl <;> simp_all
    have ha_ge3 : 3 ≤ a₁ + a₂ + a₃ := by
      clear hval h_lo; omega
    have ha_leS : a₁ + a₂ + a₃ ≤ s₁ + s₂ + s₃ := by
      clear hval h_lo; omega
    rw [show 2 * c * q₁ + a₁ + (2 * c * q₂ + a₂ + (2 * c * q₃ + a₃)) =
      2 * c * (q₁ + q₂ + q₃) + (a₁ + a₂ + a₃) by ring]
    exact h_lo (a₁ + a₂ + a₃) ha_ge3 ha_le5 ha_leS

private lemma phiMap_le_partCeil_three {c n h₁ h₂ h₃ : ℕ} (hc : 3 ≤ c)
    (hh₁_pos : 1 ≤ h₁) (hh₂_pos : 1 ≤ h₂) (hh₃_pos : 1 ≤ h₃) (hsum : h₁ + (h₂ + h₃) = n) :
    phiMap c 3 n ≤ phiMap c 3 (partCeil c [h₁, h₂, h₃]).sum := by
  obtain ⟨q₁, s₁, _, b₁, hs1₁, hs2₁, _, _, hb₁, hsb₁, hh₁, _, hg₁⟩ :=
    part_block_bounds hc hh₁_pos
  obtain ⟨q₂, s₂, _, b₂, hs1₂, hs2₂, _, _, hb₂, hsb₂, hh₂, _, hg₂⟩ :=
    part_block_bounds hc hh₂_pos
  obtain ⟨q₃, s₃, _, b₃, hs1₃, hs2₃, _, _, hb₃, hsb₃, hh₃, _, hg₃⟩ :=
    part_block_bounds hc hh₃_pos
  have hn_eq : n = 2 * c * (q₁ + q₂ + q₃) + (s₁ + s₂ + s₃) := by
    rw [← hsum, hh₁, hh₂, hh₃]; ring
  have hadd1 : 2 * c * (q₁ + q₂ + q₃ + 1) = 2 * c * (q₁ + q₂ + q₃) + 2 * c := by ring
  have hadd2 : 2 * c * (q₁ + q₂ + q₃ + 2) = 2 * c * (q₁ + q₂ + q₃) + 4 * c := by ring
  have hval := phiMap_three_n_bounds hc (by omega) (by omega) hn_eq
  rw [partCeil_def]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, hg₁, hg₂, hg₃]
  rw [show 2 * c * q₁ + b₁ + (2 * c * q₂ + b₂ + (2 * c * q₃ + b₃)) =
    2 * c * (q₁ + q₂ + q₃) + (b₁ + b₂ + b₃) by ring]
  have h_n_le6 : s₁ + s₂ + s₃ ≤ 2 * c → phiMap c 3 n ≤ 6 * (q₁ + q₂ + q₃) + 6 := by
    intro hle; rw [hval.1 hle]; split_ifs <;> omega
  have h_one_two : b₁ + b₂ + b₃ = 2 * c + 2 →
      phiMap c 3 n ≤ phiMap c 3 (2 * c * (q₁ + q₂ + q₃) + (b₁ + b₂ + b₃)) := by
    intro hB
    rw [hB, show 2 * c * (q₁ + q₂ + q₃) + (2 * c + 2) =
      2 * c * (q₁ + q₂ + q₃ + 1) + 2 by ring,
      phiMap_three_mul_add_of_le_six hc (by decide) (by decide) (by rw [hadd1]; omega)]
    by_cases hle : s₁ + s₂ + s₃ ≤ 2 * c
    · exact le_trans (h_n_le6 hle) (by omega)
    · have hS_le : s₁ + s₂ + s₃ ≤ 2 * c + 2 := by omega
      rw [hn_eq, show 2 * c * (q₁ + q₂ + q₃) + (s₁ + s₂ + s₃) =
        2 * c * (q₁ + q₂ + q₃ + 1) + (s₁ + s₂ + s₃ - 2 * c) by rw [hadd1]; omega,
        phiMap_three_mul_add_of_le_six hc (by omega) (by omega) (by rw [hadd1]; omega)]
      omega
  have h_two_one : b₁ + b₂ + b₃ = 4 * c + 1 →
      phiMap c 3 n ≤ phiMap c 3 (2 * c * (q₁ + q₂ + q₃) + (b₁ + b₂ + b₃)) := by
    intro hB
    rw [hB, show 2 * c * (q₁ + q₂ + q₃) + (4 * c + 1) =
      2 * c * (q₁ + q₂ + q₃ + 2) + 1 by ring,
      phiMap_three_mul_add_of_le_six hc le_rfl (by decide) (by rw [hadd2]; omega)]
    by_cases hle : s₁ + s₂ + s₃ ≤ 2 * c
    · exact le_trans (h_n_le6 hle) (by omega)
    · by_cases hle4 : s₁ + s₂ + s₃ ≤ 4 * c
      · exact le_trans (hval.2.1 (by omega) hle4).2 (by omega)
      · have hS_eq : s₁ + s₂ + s₃ = 4 * c + 1 := by omega
        rw [hn_eq, hS_eq, show 2 * c * (q₁ + q₂ + q₃) + (4 * c + 1) =
          2 * c * (q₁ + q₂ + q₃ + 2) + 1 by ring,
          phiMap_three_mul_add_of_le_six hc le_rfl (by decide) (by rw [hadd2]; omega)]
  have h_all_2c : b₁ + b₂ + b₃ = 6 * c →
      phiMap c 3 n ≤ phiMap c 3 (2 * c * (q₁ + q₂ + q₃) + (b₁ + b₂ + b₃)) := by
    intro hB
    rw [hB, show 2 * c * (q₁ + q₂ + q₃) + 6 * c =
      2 * c * (q₁ + q₂ + q₃ + 2) + 2 * c by ring,
      phiMap_three_mul_add_of_ge_five hc (by omega) le_rfl, Nat.mul_mod_right]
    by_cases hle : s₁ + s₂ + s₃ ≤ 2 * c
    · exact le_trans (h_n_le6 hle) (by omega)
    · by_cases hle4 : s₁ + s₂ + s₃ ≤ 4 * c
      · exact le_trans (hval.2.1 (by omega) hle4).2 (by omega)
      · exact le_trans (hval.2.2 (by omega)).2 (by omega)
  rcases hb₁ with ⟨rfl, rfl⟩ | rfl <;> rcases hb₂ with ⟨rfl, rfl⟩ | rfl <;>
    rcases hb₃ with ⟨rfl, rfl⟩ | rfl
  · rw [hn_eq]
  · exact h_one_two (by ring)
  · exact h_one_two (by ring)
  · exact h_two_one (by ring)
  · exact h_one_two (by ring)
  · exact h_two_one (by ring)
  · exact h_two_one (by ring)
  · exact h_all_2c (by ring)

/-- For `3 ≤ c`, `1 ≤ p ≤ 3`, and `IsPartitionOf O n p`, sandwich inequality
`phiMap c p (partFloor c O).sum ≤ phiMap c p n ≤ phiMap c p (partCeil c O).sum`. -/
theorem phiMap_partFloor_le_and_le_partCeil {c p n : ℕ} {O : List ℕ} (hc : 3 ≤ c)
    (hp1 : 1 ≤ p) (hp3 : p ≤ 3) (hO : IsPartitionOf O n p) :
    phiMap c p (partFloor c O).sum ≤ phiMap c p n ∧
      phiMap c p n ≤ phiMap c p (partCeil c O).sum := by
  have hlen := hO.length_eq
  have hsum := hO.sum_eq
  rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl
  · obtain ⟨a, rfl⟩ : ∃ a, O = [a] := by
      rcases O with _ | ⟨a, _ | l⟩ <;> simp at hlen; exact ⟨a, rfl⟩
    have ha1 := hO.one_le (h := a) (by simp)
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
    subst hsum
    rw [partFloor_def, partCeil_def]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact ⟨phiMap_one_inFloor_le hc ha1, phiMap_one_le_outCeil hc ha1⟩
  · obtain ⟨h₁, h₂, rfl⟩ : ∃ a b, O = [a, b] := by
      rcases O with _ | ⟨a, _ | ⟨b, _ | l⟩⟩ <;> simp at hlen; exact ⟨a, b, rfl⟩
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
    exact phiMap_partFloor_le_and_le_partCeil_two hc
      (hO.one_le (h := h₁) (by simp)) (hO.one_le (h := h₂) (by simp)) hsum
  · obtain ⟨h₁, h₂, h₃, rfl⟩ : ∃ a b d, O = [a, b, d] := by
      rcases O with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | l⟩⟩⟩ <;> simp at hlen; exact ⟨a, b, d, rfl⟩
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
    exact ⟨phiMap_partFloor_le_three hc (hO.one_le (h := h₁) (by simp))
        (hO.one_le (h := h₂) (by simp)) (hO.one_le (h := h₃) (by simp)) hsum,
      phiMap_le_partCeil_three hc (hO.one_le (h := h₁) (by simp))
        (hO.one_le (h := h₂) (by simp)) (hO.one_le (h := h₃) (by simp)) hsum⟩

end Papers.arxiv_2203_02457
