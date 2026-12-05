module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariagrazia Bianchi, Rachel D. Camina,
   and Mark L. Lewis, "Conjugacy classes of maximal cyclic subgroups and nilpotence class of
   p-groups", arXiv:2201.05642 (v1), https://arxiv.org/abs/2201.05642. Original paper copyright
   (c) 2022 Mariagrazia Bianchi, Rachel D. Camina, and Mark L. Lewis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2201_05642.Defs
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Papers.arxiv_2201_05642.Abelian
import Papers.arxiv_2201_05642.LowerCentralExponent
import Papers.arxiv_2201_05642.SpecificPGroups

/-!
# Conjugacy Classes of Maximal Cyclic Subgroups and Nilpotence Class of $p$-Groups

Main nilpotency-class lower bound, logarithmic order rearrangement, and intended-domain sharpness
and non-vacuity benchmarks under standard Lean axioms for Mariagrazia Bianchi, Rachel D. Camina,
and Mark L. Lewis, *Conjugacy classes of maximal cyclic subgroups and nilpotence class of
$p$-groups* (`arXiv:2201.05642v1`):

1. **Lower bound on $\eta(G)$ in terms of nilpotence class**:
   For any prime $p$ and any noncyclic group $G$ of order $p^n$ and nilpotency class $l \ge 1$,
   the number $\eta(G)$ of conjugacy classes of maximal cyclic subgroups satisfies
   $$(p - 1)\!\left(\frac{n}{l} - 2\right) + p + 1 \le \eta(G),$$
   established both over $\mathbb{R}$ (`le_maxCyclicConjCount_of_nilpotencyClass`) and over
   $\mathbb{Q}$ (`rat_le_maxCyclicConjCount_of_nilpotencyClass`) by induction on $l$,
   combining the abelian base case with quotient monotonicity on $G / G^l$, center monotonicity on
   $Z(G)$, and the exponent divisibility bound on $G^l$.
2. **Logarithmic order upper bound (uncertainty-principle rearrangement)**:
   Rearranging the main inequality bounds the prime-power exponent $n$ and the base-$p$ logarithm
   $\log_p(|G|)$ in terms of $\eta(G)$ and the nilpotency class $l$:
   $$\log_p(|G|) = n \le \left(\frac{\eta(G) - p - 1}{p - 1} + 2\right) l$$
   (`exponent_le_of_nilpotencyClass`, `logb_natCard_le_of_nilpotencyClass`).
3. **Intended-domain sharpness and non-vacuity benchmarks**:
   - Exact equality $(3 - 1)(3 / 1 - 2) + 3 + 1 = 6 = \eta(C_9 \times C_3)$ on the noncyclic
     abelian $3$-group `Multiplicative (ZMod (3 ^ 2)) × Multiplicative (ZMod (3 ^ 1))` of order
     $3^3$ and nilpotency class $1$
     (`nilpotencyClass_and_maxCyclicConjCount_zmod_nine_prod_zmod_three`).
   - Joint inhabitation and sharpness on the non-abelian $2$-group `DihedralGroup 4` ($p = 2$,
     $n = 3$, $l = 2$, derived-subgroup exponent $2$, $\eta(D_8) = 3 \ge 5 / 2$)
     (`nilpotencyClass_and_maxCyclicConjCount_dihedralGroup_four`).
   - Joint inhabitation and sharpness on the non-abelian odd-prime $3$-group
     `TauCeti.HeisenbergGroup (ZMod 3)` ($p = 3$, $n = 3$, $l = 2$, derived-subgroup exponent $3$,
     $\eta(H(\mathbb{F}_3)) = 5 \ge 3$)
     (`nilpotencyClass_and_maxCyclicConjCount_heisenbergGroup_zmod_three`).

## Main declarations

- **Nilpotency-class lower bounds**:
  `rat_le_maxCyclicConjCount_of_nilpotencyClass`,
  `le_maxCyclicConjCount_of_nilpotencyClass`.
- **Logarithmic order upper bounds**:
  `exponent_le_of_nilpotencyClass`,
  `logb_natCard_le_of_nilpotencyClass`.
- **Intended-domain sharpness and non-vacuity benchmarks**:
  `nilpotencyClass_and_maxCyclicConjCount_zmod_nine_prod_zmod_three`,
  `nilpotencyClass_and_maxCyclicConjCount_dihedralGroup_four`,
  `nilpotencyClass_and_maxCyclicConjCount_heisenbergGroup_zmod_three`.

## Source correspondence

- `main.tex` (`arXiv:2201.05642v1`):
  - Section 1 (`\label{nilp cl}`, lines 42–44) and Section 3 (lines 229–249):
    `le_maxCyclicConjCount_of_nilpotencyClass`,
    `rat_le_maxCyclicConjCount_of_nilpotencyClass`.
  - Section 3 (line 251, uncertainty-principle rearrangement):
    `exponent_le_of_nilpotencyClass`,
    `logb_natCard_le_of_nilpotencyClass`.
  - Intended-domain benchmarks connecting Section 2 (`\label{two}`, `\label{one}`), Section 3
    (`\label{orders}`), and `\label{nilp cl}`:
    `nilpotencyClass_and_maxCyclicConjCount_zmod_nine_prod_zmod_three`,
    `nilpotencyClass_and_maxCyclicConjCount_dihedralGroup_four`,
    `nilpotencyClass_and_maxCyclicConjCount_heisenbergGroup_zmod_three`.
-/

public section

namespace Papers.arxiv_2201_05642

/-! ### 1. Main lower bound on $\eta(G)$ in terms of nilpotency class -/

section MainBound

private lemma isNilpotent_of_pos_nilpotencyClass {G : Type*} [Group G] {l : ℕ}
    (hl : 1 ≤ l) (hcl : Group.nilpotencyClass G = l) : Group.IsNilpotent G := by
  by_contra hnot
  have hzero : Group.nilpotencyClass G = 0 := Group.nilpotencyClass_of_not_nilpotent hnot
  omega

private lemma rat_abelian_bound_le {p k η : ℕ} (hp1 : 1 ≤ p) (hk2 : 2 ≤ k)
    (hle : (p - 1) * (k - 2) + p + 1 ≤ η) :
    ((p : ℚ) - 1) * ((k : ℚ) - 2) + (p : ℚ) + 1 ≤ (η : ℚ) := by
  have hcast : (((p - 1) * (k - 2) + p + 1 : ℕ) : ℚ) ≤ (η : ℚ) := Nat.cast_le.mpr hle
  rwa [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub hk2,
    Nat.cast_one, Nat.cast_ofNat] at hcast

/-- For a prime $p$ and a noncyclic group $G$ of order $p^n$ and nilpotency class $l \ge 1$, the
number $\eta(G)$ of conjugacy classes of maximal cyclic subgroups satisfies
$((p : \mathbb{Q}) - 1)((n : \mathbb{Q}) / (l : \mathbb{Q}) - 2) + p + 1 \le \eta(G)$. -/
theorem rat_le_maxCyclicConjCount_of_nilpotencyClass {G : Type*} [Group G] {p n l : ℕ}
    (hp : p.Prime) (hcyc : ¬ IsCyclic G) (hl : 1 ≤ l) (hcl : Group.nilpotencyClass G = l)
    (hcard : Nat.card G = p ^ n) :
    ((p : ℚ) - 1) * ((n : ℚ) / (l : ℚ) - 2) + (p : ℚ) + 1 ≤
      (maxCyclicConjCount G : ℚ) := by
  induction l generalizing G n with
  | zero => omega
  | succ d ih =>
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hp_sub_nonneg : (0 : ℚ) ≤ (p : ℚ) - 1 := by
      have hp1_q : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp1
      linarith
    rcases d with _ | d'
    · have hnilp : Group.IsNilpotent G := isNilpotent_of_pos_nilpotencyClass hl hcl
      let cG : CommGroup G := @commGroupOfNilpotencyClass G _ hnilp (by omega)
      have hab : (p - 1) * (n - 2) + p + 1 ≤ maxCyclicConjCount G :=
        (@le_maxCyclicConjCount_of_commGroup G cG p n hp hcyc hcard).1
      have hn2 : 2 ≤ n := two_le_of_not_isCyclic_of_natCard_eq_pow hp hcyc hcard
      simpa using rat_abelian_bound_le hp1 hn2 hab
    · set l := d' + 2
      have hl2 : 2 ≤ l := by omega
      have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hp.ne_zero)
      let L : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries (l - 1)
      obtain ⟨k, -, hL_card⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ L.card_subgroup_dvd_card)
      have hmul := L.card_eq_card_quotient_mul_card_subgroup
      rw [hcard, hL_card] at hmul
      obtain ⟨m, -, hQ_card⟩ := (Nat.dvd_prime_pow hp).mp ⟨p ^ k, by rw [hmul]⟩
      rw [hQ_card, ← pow_add] at hmul
      have hmk : m + k = n := Nat.pow_right_injective hp.one_lt hmul.symm
      by_cases hml : n * (d' + 1) ≤ m * l
      · have hQ_not_cyc : ¬ IsCyclic (G ⧸ L) :=
          not_isCyclic_quotient_lowerCentralSeries_pred hl2 hcl
        have hQ_cl : Group.nilpotencyClass (G ⧸ L) = d' + 1 :=
          nilpotencyClass_quotient_lowerCentralSeries_pred hl2 hcl
        have hih := ih hQ_not_cyc (Nat.succ_pos d') hQ_cl hQ_card
        have hquot : (maxCyclicConjCount (G ⧸ L) : ℚ) ≤ (maxCyclicConjCount G : ℚ) :=
          Nat.cast_le.mpr (maxCyclicConjCount_quotient_le G L)
        have hdiv : (n : ℚ) / (l : ℚ) ≤ (m : ℚ) / ((d' + 1 : ℕ) : ℚ) := by
          have hl_pos : (0 : ℚ) < (l : ℚ) := by exact_mod_cast (by omega : 0 < l)
          have hd_pos : (0 : ℚ) < ((d' + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos d'
          rw [div_le_div_iff₀ hl_pos hd_pos]
          exact_mod_cast hml
        have hmono : ((p : ℚ) - 1) * ((n : ℚ) / (l : ℚ) - 2) + (p : ℚ) + 1 ≤
            ((p : ℚ) - 1) * ((m : ℚ) / ((d' + 1 : ℕ) : ℚ) - 2) + (p : ℚ) + 1 := by
          have hsub : (n : ℚ) / (l : ℚ) - 2 ≤ (m : ℚ) / ((d' + 1 : ℕ) : ℚ) - 2 := by linarith
          have hmul_le := mul_le_mul_of_nonneg_left hsub hp_sub_nonneg
          linarith
        exact hmono.trans (hih.trans hquot)
      · push Not at hml
        have hnl : n * l = n * (d' + 1) + n := by
          change n * (d' + 2) = n * (d' + 1) + n
          ring
        have hmkl : m * l + k * l = n * l := by rw [← add_mul, hmk]
        have hn_lt_kl : n < k * l := by omega
        have hdiv_lt_k : n / (l + 1) < k := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have hkl_le : k * l ≤ k * (l + 1) := Nat.mul_le_mul_left k (by omega)
          omega
        have hpow_lt : p ^ (n / (l + 1)) < Nat.card L := by
          rw [hL_card]
          exact (Nat.pow_lt_pow_iff_right hp.one_lt).mpr hdiv_lt_k
        have hL_not_cyc : ¬ IsCyclic L :=
          not_isCyclic_lowerCentralSeries_of_lt_card hp hl2 hcl hcard hpow_lt
        have hLZ : L ≤ Subgroup.center G := lowerCentralSeries_pred_le_center (by omega) hcl
        have hZ_not_cyc : ¬ IsCyclic (Subgroup.center G) :=
          fun hZ_cyc ↦ hL_not_cyc (@Subgroup.isCyclic_of_le G _ L (Subgroup.center G) hLZ hZ_cyc)
        obtain ⟨z, -, hZ_card⟩ :=
          (Nat.dvd_prime_pow hp).mp (hcard ▸ (Subgroup.center G).card_subgroup_dvd_card)
        have hkz : k ≤ z := by
          have hcard_le : Nat.card L ≤ Nat.card (Subgroup.center G) := Subgroup.card_le_of_le hLZ
          rw [hL_card, hZ_card] at hcard_le
          exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
        have hz2 : 2 ≤ z := two_le_of_not_isCyclic_of_natCard_eq_pow hp hZ_not_cyc hZ_card
        let cZ : CommGroup (Subgroup.center G) :=
          { (inferInstance : Group (Subgroup.center G)) with
            mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a) }
        have hZ_ab : (p - 1) * (z - 2) + p + 1 ≤ maxCyclicConjCount (Subgroup.center G) :=
          (@le_maxCyclicConjCount_of_commGroup (Subgroup.center G) cZ p z hp hZ_not_cyc hZ_card).1
        have hZ_q := rat_abelian_bound_le hp1 hz2 hZ_ab
        have hcent : (maxCyclicConjCount (Subgroup.center G) : ℚ) ≤ (maxCyclicConjCount G : ℚ) :=
          Nat.cast_le.mpr (maxCyclicConjCount_center_le G)
        have hdiv_le_z : (n : ℚ) / (l : ℚ) ≤ (z : ℚ) := by
          have hl_pos : (0 : ℚ) < (l : ℚ) := by exact_mod_cast (by omega : 0 < l)
          rw [div_le_iff₀ hl_pos]
          have hnz : n ≤ z * l := hn_lt_kl.le.trans (Nat.mul_le_mul_right l hkz)
          exact_mod_cast hnz
        have hmono : ((p : ℚ) - 1) * ((n : ℚ) / (l : ℚ) - 2) + (p : ℚ) + 1 ≤
            ((p : ℚ) - 1) * ((z : ℚ) - 2) + (p : ℚ) + 1 := by
          have hsub : (n : ℚ) / (l : ℚ) - 2 ≤ (z : ℚ) - 2 := by linarith
          have hmul_le := mul_le_mul_of_nonneg_left hsub hp_sub_nonneg
          linarith
        exact hmono.trans (hZ_q.trans hcent)

/-- For a prime $p$ and a noncyclic group $G$ of order $p^n$ and nilpotency class $l \ge 1$, the
number $\eta(G)$ of conjugacy classes of maximal cyclic subgroups satisfies
$((p : \mathbb{R}) - 1)((n : \mathbb{R}) / (l : \mathbb{R}) - 2) + p + 1 \le \eta(G)$. -/
theorem le_maxCyclicConjCount_of_nilpotencyClass {G : Type*} [Group G] {p n l : ℕ}
    (hp : p.Prime) (hcyc : ¬ IsCyclic G) (hl : 1 ≤ l) (hcl : Group.nilpotencyClass G = l)
    (hcard : Nat.card G = p ^ n) :
    ((p : ℝ) - 1) * ((n : ℝ) / (l : ℝ) - 2) + (p : ℝ) + 1 ≤
      (maxCyclicConjCount G : ℝ) := by
  have hq := rat_le_maxCyclicConjCount_of_nilpotencyClass hp hcyc hl hcl hcard
  simpa using (Rat.cast_le (K := ℝ)).mpr hq

end MainBound

/-! ### 2. Logarithmic order upper bounds -/

section LogOrderBounds

/-- For a prime $p$ and a noncyclic group $G$ of order $p^n$ and nilpotency class $l \ge 1$, the
prime-power exponent $n$ satisfies
$n \le ((\eta(G) - p - 1) / (p - 1) + 2) \, l$ in $\mathbb{R}$. -/
theorem exponent_le_of_nilpotencyClass {G : Type*} [Group G] {p n l : ℕ}
    (hp : p.Prime) (hcyc : ¬ IsCyclic G) (hl : 1 ≤ l) (hcl : Group.nilpotencyClass G = l)
    (hcard : Nat.card G = p ^ n) :
    (n : ℝ) ≤
      (((maxCyclicConjCount G : ℝ) - (p : ℝ) - 1) / ((p : ℝ) - 1) + 2) * (l : ℝ) := by
  have hmain := le_maxCyclicConjCount_of_nilpotencyClass hp hcyc hl hcl hcard
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((n : ℝ) / (l : ℝ) - 2) * ((p : ℝ) - 1) ≤
      (maxCyclicConjCount G : ℝ) - (p : ℝ) - 1 := by linarith
  have hdiv : (n : ℝ) / (l : ℝ) - 2 ≤
      ((maxCyclicConjCount G : ℝ) - (p : ℝ) - 1) / ((p : ℝ) - 1) :=
    (le_div_iff₀ hp_pos).mpr hsub
  have hdiv2 : (n : ℝ) / (l : ℝ) ≤
      ((maxCyclicConjCount G : ℝ) - (p : ℝ) - 1) / ((p : ℝ) - 1) + 2 := by linarith
  exact (div_le_iff₀ hl_pos).mp hdiv2

/-- For a prime $p$ and a noncyclic group $G$ of order $p^n$ and nilpotency class $l \ge 1$, the
base-$p$ logarithm of $|G|$ satisfies
$\log_p(|G|) \le ((\eta(G) - p - 1) / (p - 1) + 2) \, l$. -/
theorem logb_natCard_le_of_nilpotencyClass {G : Type*} [Group G] {p n l : ℕ}
    (hp : p.Prime) (hcyc : ¬ IsCyclic G) (hl : 1 ≤ l) (hcl : Group.nilpotencyClass G = l)
    (hcard : Nat.card G = p ^ n) :
    Real.logb (p : ℝ) (Nat.card G : ℝ) ≤
      (((maxCyclicConjCount G : ℝ) - (p : ℝ) - 1) / ((p : ℝ) - 1) + 2) * (l : ℝ) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hlog : Real.logb (p : ℝ) (Nat.card G : ℝ) = (n : ℝ) := by
    rw [hcard, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hp_gt1, mul_one]
  rw [hlog]
  exact exponent_le_of_nilpotencyClass hp hcyc hl hcl hcard

end LogOrderBounds

/-! ### 3. Concrete intended-domain sharpness and non-vacuity benchmarks -/

section Benchmarks

/-- Intended-domain abelian sharpness witness on $C_9 \times C_3$
(`Multiplicative (ZMod (3 ^ 2)) × Multiplicative (ZMod (3 ^ 1))`, $p = 3$, $n = 3$, $l = 1$):
jointly witnesses primality, noncyclicity, nilpotency class $1$, order $3^3$, $\eta = 6$, and exact
equality $((3 : \mathbb{R}) - 1)(3 / 1 - 2) + 3 + 1 = \eta(C_9 \times C_3)$ in the nilpotency-class
lower bound. -/
theorem nilpotencyClass_and_maxCyclicConjCount_zmod_nine_prod_zmod_three :
    Nat.Prime 3 ∧
      ¬ IsCyclic (Multiplicative (ZMod (3 ^ 2)) × Multiplicative (ZMod (3 ^ 1))) ∧
      (1 : ℕ) ≤ 1 ∧
      Group.nilpotencyClass
        (Multiplicative (ZMod (3 ^ 2)) × Multiplicative (ZMod (3 ^ 1))) = 1 ∧
      Nat.card (Multiplicative (ZMod (3 ^ 2)) × Multiplicative (ZMod (3 ^ 1))) = 3 ^ 3 ∧
      maxCyclicConjCount
        (Multiplicative (ZMod (3 ^ 2)) × Multiplicative (ZMod (3 ^ 1))) = 6 ∧
      ((3 : ℝ) - 1) * ((3 : ℝ) / (1 : ℝ) - 2) + (3 : ℝ) + 1 =
        (maxCyclicConjCount
          (Multiplicative (ZMod (3 ^ 2)) × Multiplicative (ZMod (3 ^ 1))) : ℝ) := by
  let G := Multiplicative (ZMod (3 ^ 2)) × Multiplicative (ZMod (3 ^ 1))
  have hp : Nat.Prime 3 := by decide
  have hcount : maxCyclicConjCount G = 6 := by
    have h := maxCyclicConjCount_zmod_pow_prod (a := 2) (b := 1) hp le_rfl (by decide)
    simpa [G] using h
  have hcyc : ¬ IsCyclic G := fun h ↦ by
    have h1 : maxCyclicConjCount G = 1 := @maxCyclicConjCount_eq_one_of_isCyclic G _ h
    omega
  have hcard : Nat.card G = 3 ^ 3 := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod]
    decide
  have hcl : Group.nilpotencyClass G = 1 := by
    have hle1 : Group.nilpotencyClass G ≤ 1 :=
      Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr inferInstance
    have hnt : Nontrivial G :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
    have hne0 : Group.nilpotencyClass G ≠ 0 := fun h0 ↦ by
      have hsub : Subsingleton G := Group.nilpotencyClass_zero_iff_subsingleton.mp h0
      exact not_subsingleton G hsub
    omega
  refine ⟨hp, hcyc, le_rfl, hcl, hcard, hcount, ?_⟩
  change ((3 : ℝ) - 1) * ((3 : ℝ) / (1 : ℝ) - 2) + (3 : ℝ) + 1 = (maxCyclicConjCount G : ℝ)
  rw [hcount]
  norm_num

/-- Intended-domain non-abelian $2$-group witness on $D_8$ (`DihedralGroup 4`, $p = 2$, $n = 3$,
$l = 2$): jointly witnesses all hypotheses of the lower-central-series exponent theorem and the
nilpotency-class lower bound together with derived-subgroup exponent
$2 = 2^{\lfloor 3 / 3 \rfloor}$, $\eta(D_8) = 3$, strict inequality $5 / 2 < \eta(D_8)$, and the
bound $((2 : \mathbb{R}) - 1)(3 / 2 - 2) + 2 + 1 \le \eta(D_8)$. -/
theorem nilpotencyClass_and_maxCyclicConjCount_dihedralGroup_four :
    Nat.Prime 2 ∧
      ¬ IsCyclic (DihedralGroup 4) ∧
      (1 : ℕ) ≤ 2 ∧
      (2 : ℕ) ≤ 2 ∧
      Group.nilpotencyClass (DihedralGroup 4) = 2 ∧
      Nat.card (DihedralGroup 4) = 2 ^ 3 ∧
      Monoid.exponent ((⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries (2 - 1)) =
        2 ^ (3 / (2 + 1)) ∧
      maxCyclicConjCount (DihedralGroup 4) = 3 ∧
      ((2 : ℝ) - 1) * ((3 : ℝ) / (2 : ℝ) - 2) + (2 : ℝ) + 1 <
        (maxCyclicConjCount (DihedralGroup 4) : ℝ) ∧
      ((2 : ℝ) - 1) * ((3 : ℝ) / (2 : ℝ) - 2) + (2 : ℝ) + 1 ≤
        (maxCyclicConjCount (DihedralGroup 4) : ℝ) := by
  refine ⟨Nat.prime_two, not_isCyclic_dihedralGroup_four, by decide, le_rfl,
    nilpotencyClass_dihedralGroup_four, natCard_dihedralGroup_four_eq_two_pow,
    exponent_lowerCentralSeries_dihedralGroup_four, maxCyclicConjCount_dihedralGroup_four, ?_,
    le_maxCyclicConjCount_of_nilpotencyClass Nat.prime_two not_isCyclic_dihedralGroup_four
      (by decide) nilpotencyClass_dihedralGroup_four natCard_dihedralGroup_four_eq_two_pow⟩
  rw [maxCyclicConjCount_dihedralGroup_four]
  norm_num

/-- Intended-domain non-abelian odd-prime witness on `TauCeti.HeisenbergGroup (ZMod 3)` ($p = 3$,
$n = 3$, $l = 2$, order $27$): jointly witnesses all hypotheses of the lower-central-series
exponent theorem and the nilpotency-class lower bound together with derived-subgroup exponent
$3 = 3^{\lfloor 3 / 3 \rfloor}$, $\eta(H(\mathbb{F}_3)) = 5$, strict inequality
$3 < \eta(H(\mathbb{F}_3))$, and the bound
$((3 : \mathbb{R}) - 1)(3 / 2 - 2) + 3 + 1 \le \eta(H(\mathbb{F}_3))$. -/
theorem nilpotencyClass_and_maxCyclicConjCount_heisenbergGroup_zmod_three :
    Nat.Prime 3 ∧
      ¬ IsCyclic (TauCeti.HeisenbergGroup (ZMod 3)) ∧
      (1 : ℕ) ≤ 2 ∧
      (2 : ℕ) ≤ 2 ∧
      Group.nilpotencyClass (TauCeti.HeisenbergGroup (ZMod 3)) = 2 ∧
      Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 3 ^ 3 ∧
      Monoid.exponent
        ((⊤ : Subgroup (TauCeti.HeisenbergGroup (ZMod 3))).lowerCentralSeries 1) =
        3 ^ (3 / 3) ∧
      maxCyclicConjCount (TauCeti.HeisenbergGroup (ZMod 3)) = 5 ∧
      ((3 : ℝ) - 1) * ((3 : ℝ) / (2 : ℝ) - 2) + (3 : ℝ) + 1 <
        (maxCyclicConjCount (TauCeti.HeisenbergGroup (ZMod 3)) : ℝ) ∧
      ((3 : ℝ) - 1) * ((3 : ℝ) / (2 : ℝ) - 2) + (3 : ℝ) + 1 ≤
        (maxCyclicConjCount (TauCeti.HeisenbergGroup (ZMod 3)) : ℝ) := by
  have hp : Nat.Prime 3 := by decide
  refine ⟨hp, not_isCyclic_heisenbergGroup_zmod_three, by decide, le_rfl,
    nilpotencyClass_heisenbergGroup_zmod_three,
    natCard_heisenbergGroup_zmod_three,
    exponent_lowerCentralSeries_heisenbergGroup_zmod_three,
    maxCyclicConjCount_heisenbergGroup_zmod_three, ?_,
    le_maxCyclicConjCount_of_nilpotencyClass hp not_isCyclic_heisenbergGroup_zmod_three
      (by decide) nilpotencyClass_heisenbergGroup_zmod_three
      natCard_heisenbergGroup_zmod_three⟩
  rw [maxCyclicConjCount_heisenbergGroup_zmod_three]
  norm_num

end Benchmarks

end Papers.arxiv_2201_05642

end
