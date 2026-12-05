module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kaleyski, Kjetil Nesheim,
   Pantelimon Stănică, "An infinite family of 0-APN monomials with two parameters",
   arXiv:2211.13485 (v1), https://arxiv.org/abs/2211.13485. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13485.ExponentWeights

/-!
# Cyclotomic Inequivalence of the Welch and Kasami APN Exponents

Proves that for $t > 2$, the Welch APN exponent $W_t = 2^t + 3$ over $\mathbb{F}_{2^{2t + 1}}$
is coprime to $2^{2t + 1} - 1$, never lies in the same $2$-cyclotomic coset modulo
$2^{2t + 1} - 1$ as $e(3, i)$ ($0 < i < 2t + 1$), never has its multiplicative inverse modulo
$2^{2t + 1} - 1$ in the $2$-cyclotomic coset of $e(l, k)$ ($l < 2t + 1$), and is never cyclotomic
equivalent modulo $2^{2t + 1} - 1$ to $e(l, k)$ whenever $\gcd(k, 2t + 1) = 1$; proves that for
$t > 2$ with $2t < n$ and $\gcd(t, n) = 1$, the Kasami APN exponent $K_t = 2^{2t} - 2^t + 1$
never lies in the same $2$-cyclotomic coset modulo $2^n - 1$ as $e(t + 1, i)$ for any $i < n$
with $\gcd(i, n) = 1$; and records the small-dimension positive equivalences at $t \in \{1, 2\}$
and $n \in \{3, 5\}$, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.13485».coprime_welchExp_two_pow_sub_one`: coprimality
  $\gcd(2^t + 3, 2^{2t + 1} - 1) = 1$ for every $t \in \mathbb{N}$.
* `Papers.«arxiv-2211.13485».not_inSameCyclotomicCoset_welchExp`: for $t > 2$ and
  $0 < i < 2t + 1$, $W_t = 2^t + 3$ and $e(3, i)$ never lie in the same $2$-cyclotomic coset
  modulo $2^{2t + 1} - 1$.
* `Papers.«arxiv-2211.13485».not_mem_cyclotomicCoset_welchExp_inv`,
  `Papers.«arxiv-2211.13485».welchExp_inv_ne_expFamily`,
  `Papers.«arxiv-2211.13485».not_isCyclotomicEquivalent_welchExp`: for $t > 2$, $W_t^{-1}$ modulo
  $2^{2t + 1} - 1$ never lies in the $2$-cyclotomic coset of $e(l, k)$ ($l < 2t + 1$), and $W_t$
  is never cyclotomic equivalent to $e(l, k)$ when $\gcd(k, 2t + 1) = 1$.
* `Papers.«arxiv-2211.13485».not_inSameCyclotomicCoset_kasamiExp`,
  `Papers.«arxiv-2211.13485».not_kasamiExp_modEq_expFamily`,
  `Papers.«arxiv-2211.13485».not_inSameCyclotomicCoset_kasamiExp_all`: for $t > 2$, $2t < n$, and
  $\gcd(t, n) = 1$, $K_t = 2^{2t} - 2^t + 1$ never lies in the same $2$-cyclotomic coset modulo
  $2^n - 1$ as $e(t + 1, i)$ ($i < n$, $\gcd(i, n) = 1$) or any $e(l, i)$ with
  $\gcd(i, n) \le 2$.
* `Papers.«arxiv-2211.13485».welchExp_one_eq_expFamily`,
  `Papers.«arxiv-2211.13485».welchExp_two_inv_eq_expFamily`,
  `Papers.«arxiv-2211.13485».isCyclotomicEquivalent_welchExp_two`,
  `Papers.«arxiv-2211.13485».kasamiExp_two_five_witness`: small-dimension positive witnesses.

## Source correspondence

* `main.tex` (`arXiv:2211.13485v1`):
  * Section 4.2, `\label{propWelch}` (`main.tex:604-652`), `\label{propWelch_inv}`
    (`main.tex:656-720`), and concluding Welch remarks (`main.tex:722`).
  * Section 4.3, `\label{propKasami}` (`main.tex:730-827`) and concluding Kasami remarks
    (`main.tex:1232`).
-/

public section

namespace Papers.arxiv_2211_13485

/-! ### Internal multiset and modular arithmetic helpers -/

private theorem modEq_sum {ι : Type*} (s : Finset ι) {m : ℕ} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (ZMod.natCast_eq_natCast_iff (f i) (g i) m).mpr (h i hi)

private theorem sum_range_two_pow (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

private theorem expFamily_zero_right (l : ℕ) : expFamily l 0 = l := by
  rw [expFamily_def]
  simp

private theorem zmod_natCast_ne_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := by
  let _ : NeZero n := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hab hv

private theorem cons_singleton_swap {α : Type*} (x y : α) :
    (x ::ₘ {y} : Multiset α) = y ::ₘ {x} :=
  Multiset.cons_swap x y 0

private theorem pair_multiset_eq {α : Type*} {a b c d : α}
    (h : ({a, b} : Multiset α) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons] at h
  have ha : a ∈ (c ::ₘ {d} : Multiset α) := by rw [← h]; exact Multiset.mem_cons_self a {b}
  rcases Multiset.mem_cons.mp ha with rfl | had
  · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h)⟩
  · obtain rfl := Multiset.mem_singleton.mp had
    rw [cons_singleton_swap c a] at h
    exact Or.inr ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h)⟩

private theorem eq_and_erase_of_four_eq_pair {α : Type*} {d x₀ x₁ x₂ u p q : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (heq : ({d, x₀, x₁, x₂} : Multiset α) = {u, u, p, q}) :
    d = u ∧ ({x₀, x₁, x₂} : Multiset α) = {u, p, q} := by
  classical
  simp only [Multiset.insert_eq_cons] at heq ⊢
  have hnd : (x₀ ::ₘ x₁ ::ₘ {x₂} : Multiset α).Nodup := by simp [h01, h02, h12]
  have hdu : d = u := by
    by_contra hne
    have hcnt := congrArg (Multiset.count u) heq
    rw [Multiset.count_cons_of_ne (Ne.symm hne), Multiset.count_cons_self,
      Multiset.count_cons_self] at hcnt
    have hle : Multiset.count u (x₀ ::ₘ x₁ ::ₘ {x₂}) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnd u
    omega
  subst hdu
  exact ⟨rfl, (Multiset.cons_inj_right d).mp heq⟩

private theorem nodup_triple {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Multiset α).Nodup := by
  simp [Multiset.insert_eq_cons, hab, hac, hbc]

private theorem mem_triple_iff {α : Type*} {x a b c : α} :
    x ∈ ({a, b, c} : Multiset α) ↔ x = a ∨ x = b ∨ x = c := by
  simp [Multiset.insert_eq_cons]

/-! ### Welch coprimality and direct coset inequivalence -/

/-- For every $t \in \mathbb{N}$, the Welch exponent $W_t = 2^t + 3$ is coprime to
$2^{2t + 1} - 1$. -/
theorem coprime_welchExp_two_pow_sub_one (t : ℕ) :
    Nat.Coprime (welchExp t) (2 ^ (2 * t + 1) - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (welchExp t) (2 ^ (2 * t + 1) - 1)
  have hg1 : g ∣ welchExp t := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ 2 ^ (2 * t + 1) - 1 := Nat.gcd_dvd_right _ _
  have hid : 2 ^ (t + 1) * welchExp t + 17 = 6 * welchExp t + (2 ^ (2 * t + 1) - 1) := by
    have hp1 : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
    have hp2 : 2 ^ (2 * t + 1) = 2 * (2 ^ t * 2 ^ t) := by
      rw [pow_succ', show 2 * t = t + t by omega, pow_add]
    have hpos : 1 ≤ 2 * (2 ^ t * 2 ^ t) := by
      have := Nat.one_le_two_pow (n := t)
      nlinarith
    rw [welchExp_def, hp1, hp2]
    zify [hpos]
    ring
  have hdvd_rhs : g ∣ 6 * welchExp t + (2 ^ (2 * t + 1) - 1) :=
    Nat.dvd_add (dvd_mul_of_dvd_right hg1 6) hg2
  rw [← hid] at hdvd_rhs
  have hdvd17 : g ∣ 17 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hg1 (2 ^ (t + 1)))).mp hdvd_rhs
  rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hdvd17 with hg_eq | hg17
  · exact hg_eq
  · exfalso
    rw [hg17] at hg1
    have hz : ((welchExp t : ℕ) : ZMod 17) = 0 := (ZMod.natCast_eq_zero_iff _ 17).mpr hg1
    rw [welchExp_def, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hz
    have hpow8 : (2 : ZMod 17) ^ 8 = 1 := by decide
    have hmod : (2 : ZMod 17) ^ t = (2 : ZMod 17) ^ (t % 8) := by
      conv_lhs => rw [← Nat.div_add_mod t 8]
      rw [pow_add, pow_mul, hpow8, one_pow, one_mul]
    obtain ⟨r, hr⟩ : ∃ r : Fin 8, t % 8 = r.val := ⟨⟨t % 8, Nat.mod_lt t (by omega)⟩, rfl⟩
    rw [hmod, hr] at hz
    revert hz
    fin_cases r <;> decide

/-- For $t > 2$ and $0 < i < 2t + 1$, the Welch exponent $W_t = 2^t + 3$ and $e(3, i)$ never lie
in the same $2$-cyclotomic coset modulo $2^{2t + 1} - 1$. -/
theorem not_inSameCyclotomicCoset_welchExp {t i : ℕ} (ht : 2 < t) (hi0 : 0 < i)
    (hi : i < 2 * t + 1) :
    ¬ InSameCyclotomicCoset (2 * t + 1) (welchExp t) (expFamily 3 i) := by
  set n := 2 * t + 1
  have hn : 0 < n := by omega
  let _ : NeZero n := ⟨hn.ne'⟩
  intro hcos
  rcases (inSameCyclotomicCoset_iff_modEq hn).mp (hcos.symm hn) with ⟨a₀, ha₀⟩
  set a := a₀ % n
  have ha : a < n := Nat.mod_lt a₀ hn
  have hmod : 2 ^ a * expFamily 3 i ≡ welchExp t [MOD 2 ^ n - 1] :=
    ((two_pow_mod_two_pow_sub_one_modEq n a₀).symm.mul_right (expFamily 3 i)).trans ha₀
  have hexp3 : 2 ^ a * expFamily 3 i = 2 ^ a + 2 ^ (a + i) + 2 ^ (a + 2 * i) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, expFamily_succ_left, expFamily_succ_left,
      expFamily_one_left, mul_add, mul_add, mul_one, ← pow_add, ← pow_add, one_mul]
  let X : Multiset (ZMod n) :=
    {(a : ZMod n), ((a + i : ℕ) : ZMod n), ((a + 2 * i : ℕ) : ZMod n)}
  let Y : Multiset (ZMod n) := {((0 : ℕ) : ZMod n), ((1 : ℕ) : ZMod n), (t : ZMod n)}
  have hv0 : ((0 : ℕ) : ZMod n).val = 0 := ZMod.val_natCast_of_lt hn
  have hv1 : ((1 : ℕ) : ZMod n).val = 1 := ZMod.val_natCast_of_lt (by omega)
  have hvt : (t : ZMod n).val = t := ZMod.val_natCast_of_lt (by omega)
  have hsumX : (X.map fun x : ZMod n ↦ 2 ^ x.val).sum ≡
      2 ^ a * expFamily 3 i [MOD 2 ^ n - 1] := by
    simp only [X, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, ZMod.val_natCast, Nat.mod_eq_of_lt ha]
    rw [hexp3, add_assoc]
    exact Nat.ModEq.add_left (2 ^ a)
      ((two_pow_mod_two_pow_sub_one_modEq n (a + i)).symm.add
        (two_pow_mod_two_pow_sub_one_modEq n (a + 2 * i)).symm)
  have hsumY : (Y.map fun y : ZMod n ↦ 2 ^ y.val).sum = welchExp t := by
    simp only [Y, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, hv0, hv1, hvt]
    rw [welchExp_def]
    omega
  have hXY_cong : (X.map fun x : ZMod n ↦ 2 ^ x.val).sum ≡
      (Y.map fun y : ZMod n ↦ 2 ^ y.val).sum [MOD 2 ^ n - 1] := by
    rw [hsumY]
    exact hsumX.trans hmod
  have hndY : Y.Nodup := nodup_triple
    (zmod_natCast_ne_of_lt (n := n) (a := 0) (b := 1) hn (by omega) (by omega))
    (zmod_natCast_ne_of_lt (n := n) (a := 0) (b := t) hn (by omega) (by omega))
    (zmod_natCast_ne_of_lt (n := n) (a := 1) (b := t) (by omega) (by omega) (by omega))
  have hXY : X = Y := by
    rcases (three_multiset_two_pow_sum_modEq_iff (by omega) X Y (by simp [X]) (by simp [Y])).mp
        hXY_cong with heq | ⟨u, v, _, hv⟩
    · exact heq
    · exfalso
      rw [hv] at hndY
      simp [Multiset.insert_eq_cons] at hndY
  have hval_eq : ({a, (a + i) % n, (a + 2 * i) % n} : Multiset ℕ) = {0, 1, t} := by
    have hm := congrArg (Multiset.map ZMod.val) hXY
    simpa only [X, Y, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      ZMod.val_natCast, Nat.mod_eq_of_lt ha, hv0, hv1, hvt] using hm
  set b := (a + i) % n
  set c := (a + 2 * i) % n
  have hsum_nat : a + (b + c) = 0 + (1 + t) := by
    simpa [Multiset.insert_eq_cons] using congrArg Multiset.sum hval_eq
  have h0_mem : 0 = a ∨ 0 = b ∨ 0 = c := by
    have : 0 ∈ ({a, b, c} : Multiset ℕ) := by rw [hval_eq]; simp [Multiset.insert_eq_cons]
    exact mem_triple_iff.mp this
  have h1_mem : 1 = a ∨ 1 = b ∨ 1 = c := by
    have : 1 ∈ ({a, b, c} : Multiset ℕ) := by rw [hval_eq]; simp [Multiset.insert_eq_cons]
    exact mem_triple_iff.mp this
  have ht_mem : t = a ∨ t = b ∨ t = c := by
    have : t ∈ ({a, b, c} : Multiset ℕ) := by rw [hval_eq]; simp [Multiset.insert_eq_cons]
    exact mem_triple_iff.mp this
  by_cases h1 : a + 2 * i < n
  · have hb_eq : b = a + i := Nat.mod_eq_of_lt (by omega)
    have hc_eq : c = a + 2 * i := Nat.mod_eq_of_lt h1
    omega
  · by_cases h2 : a + i < n
    · have hb_eq : b = a + i := Nat.mod_eq_of_lt h2
      have hc_eq : c = a + 2 * i - n := by
        change (a + 2 * i) % n = a + 2 * i - n
        conv_lhs => rw [show a + 2 * i = (a + 2 * i - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hb_eq : b = a + i - n := by
        change (a + i) % n = a + i - n
        conv_lhs => rw [show a + i = (a + i - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases h3 : a + 2 * i < 2 * n
      · have hc_eq : c = a + 2 * i - n := by
          change (a + 2 * i) % n = a + 2 * i - n
          conv_lhs => rw [show a + 2 * i = (a + 2 * i - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hc_eq : c = a + 2 * i - 2 * n := by
          change (a + 2 * i) % n = a + 2 * i - 2 * n
          conv_lhs => rw [show a + 2 * i = (a + 2 * i - 2 * n) + n * 2 by omega]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega

/-! ### Welch inverse coset inequivalence and full cyclotomic inequivalence -/

private theorem two_mul_add_four_le_two_pow {t : ℕ} (ht : 3 ≤ t) :
    2 * t + 4 ≤ 2 ^ (t + 1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    rw [pow_succ]
    exact le_trans (by omega : 2 * (m + 1) + 4 ≤ (2 * m + 4) * 2) (Nat.mul_le_mul_right 2 ih)

private theorem six_mul_add_two_le_four_mul_two_pow {t : ℕ} (ht : 3 ≤ t) :
    6 * t + 2 ≤ 4 * 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    rw [pow_succ, ← mul_assoc]
    exact le_trans (by omega : 6 * (m + 1) + 2 ≤ (6 * m + 2) * 2) (Nat.mul_le_mul_right 2 ih)

private theorem mul_welchExp_lt_two_pow_sub_one {t l : ℕ} (ht : 2 < t) (hl : l < 2 * t + 1) :
    l * welchExp t < 2 ^ (2 * t + 1) - 1 := by
  have hlin := two_mul_add_four_le_two_pow (show 3 ≤ t by omega)
  have h6t := six_mul_add_two_le_four_mul_two_pow (show 3 ≤ t by omega)
  have hle1 : l * (2 ^ t + 3) ≤ 2 * t * 2 ^ t + 6 * t := by
    have : l ≤ 2 * t := by omega
    nlinarith
  have hpow : (2 * t + 4) * 2 ^ t ≤ 2 ^ (2 * t + 1) := by
    rw [show 2 * t + 1 = (t + 1) + t by omega, pow_add]
    exact Nat.mul_le_mul_right (2 ^ t) hlin
  rw [welchExp_def]
  have hstrict : l * (2 ^ t + 3) + 2 ≤ 2 ^ (2 * t + 1) := by linarith
  omega

private theorem not_welch_four_multiset_modEq {t : ℕ} (ht : 2 < t) :
    ∀ (r a k : ZMod (2 * t + 1)), k ≠ 0 →
      ¬ ((({r + (t : ZMod (2 * t + 1)), r + 1, r, a} : Multiset (ZMod (2 * t + 1))).map
            fun x ↦ 2 ^ x.val).sum ≡
          (({a + k, (t : ZMod (2 * t + 1)), 1, 0} : Multiset (ZMod (2 * t + 1))).map
            fun y ↦ 2 ^ y.val).sum [MOD 2 ^ (2 * t + 1) - 1]) := by
  set n := 2 * t + 1
  let _ : NeZero n := ⟨by omega⟩
  intro r a k hk
  set tZ : ZMod n := (t : ZMod n)
  have h2t : 2 * tZ + 1 = 0 := by
    have h0 : ((2 * t + 1 : ℕ) : ZMod n) = 0 := ZMod.natCast_self _
    push_cast at h0
    exact h0
  have ht_ne_0 : tZ ≠ 0 := by
    simpa [tZ] using zmod_natCast_ne_of_lt (n := n) (a := t) (b := 0)
      (by omega) (by omega) (by omega)
  have ht_ne_1 : tZ ≠ 1 := by
    simpa [tZ] using zmod_natCast_ne_of_lt (n := n) (a := t) (b := 1)
      (by omega) (by omega) (by omega)
  have ht_ne_2 : tZ ≠ 2 := by
    simpa [tZ] using zmod_natCast_ne_of_lt (n := n) (a := t) (b := 2)
      (by omega) (by omega) (by omega)
  have h1_ne_0 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_of_lt (n := n) (a := 1) (b := 0)
      (by omega) (by omega) (by omega)
  have h2_ne_0 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_of_lt (n := n) (a := 2) (b := 0)
      (by omega) (by omega) (by omega)
  have h3_ne_0 : (3 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_of_lt (n := n) (a := 3) (b := 0)
      (by omega) (by omega) (by omega)
  have h5_ne_0 : (5 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_of_lt (n := n) (a := 5) (b := 0)
      (by omega) (by omega) (by omega)
  have h6_ne_0 : (6 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_of_lt (n := n) (a := 6) (b := 0)
      (by omega) (by omega) (by omega)
  have hrt_1 : r + tZ ≠ r + 1 := fun h ↦ ht_ne_1 (add_left_cancel h)
  have hrt_0 : r + tZ ≠ r := fun h ↦ ht_ne_0 (add_left_cancel (h.trans (add_zero r).symm))
  have hr1_0 : r + 1 ≠ r := fun h ↦ h1_ne_0 (add_left_cancel (h.trans (add_zero r).symm))
  have hndR : ({r + tZ, r + 1, r} : Multiset (ZMod n)).Nodup := nodup_triple hrt_1 hrt_0 hr1_0
  have hswapX : ({r + tZ, r + 1, r, a} : Multiset (ZMod n)) = {a, r + tZ, r + 1, r} := by
    simp only [Multiset.insert_eq_cons]
    rw [cons_singleton_swap r a, Multiset.cons_swap (r + 1) a {r},
      Multiset.cons_swap (r + tZ) a ((r + 1) ::ₘ {r})]
  intro hcong
  rcases (four_multiset_two_pow_sum_modEq_iff (by omega) _ _ (by simp) (by simp)).mp hcong with
      hB1 | ⟨w, u, v, hX, hY⟩ | ⟨u, v, hX, hY⟩
  · -- Branch 1: {a, r + tZ, r + 1, r} = {a + k, tZ, 1, 0}
    rw [hswapX] at hB1
    have hsum := congrArg Multiset.sum hB1
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    have hk_eq : k = 3 * r := by
      apply add_left_cancel (a := a + (tZ + 1))
      linear_combination -hsum
    have hr_ne_0 : r ≠ 0 := fun hr0 ↦ hk (by rw [hk_eq, hr0, mul_zero])
    have ha_mem : a ∈ ({a + k, tZ, 1, 0} : Multiset (ZMod n)) := by
      rw [← hB1]; simp [Multiset.insert_eq_cons]
    have ha_ne_ak : a ≠ a + k := fun h ↦ hk (by linear_combination -h)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha_mem
    rcases ha_mem with hfalse | rfl | rfl | rfl
    · exact ha_ne_ak hfalse
    · -- a = tZ
      simp only [Multiset.insert_eq_cons] at hB1
      rw [Multiset.cons_swap (tZ + k) tZ (1 ::ₘ {0})] at hB1
      have h3 := (Multiset.cons_inj_right tZ).mp hB1
      have h0_in : (0 : ZMod n) ∈ ({r + tZ, r + 1, r} : Multiset (ZMod n)) := by
        simp only [Multiset.insert_eq_cons]; rw [h3]; simp
      have h1_in : (1 : ZMod n) ∈ ({r + tZ, r + 1, r} : Multiset (ZMod n)) := by
        simp only [Multiset.insert_eq_cons]; rw [h3]; simp
      rcases mem_triple_iff.mp h0_in with h0 | h0 | h0
      · have hr_eq : r = -tZ := eq_neg_of_add_eq_zero_left h0.symm
        rcases mem_triple_iff.mp h1_in with h1 | h1 | h1
        · exact h1_ne_0 (h1.trans h0.symm)
        · rw [hr_eq] at h1
          exact ht_ne_0 (by linear_combination h1)
        · rw [hr_eq] at h1
          exact h1_ne_0 (by linear_combination 2 * h1 - h2t)
      · have hr_eq : r = -1 := eq_neg_of_add_eq_zero_left h0.symm
        rcases mem_triple_iff.mp h1_in with h1 | h1 | h1
        · rw [hr_eq] at h1
          exact ht_ne_2 (by linear_combination -h1)
        · exact h1_ne_0 (h1.trans h0.symm)
        · rw [hr_eq] at h1
          exact h2_ne_0 (by linear_combination h1)
      · exact hr_ne_0 h0.symm
    · -- a = 1
      have hY_swap : ((1 + k) ::ₘ tZ ::ₘ 1 ::ₘ {0} : Multiset (ZMod n)) =
          1 ::ₘ (1 + k) ::ₘ tZ ::ₘ {0} := by
        rw [Multiset.cons_swap tZ 1 {0}, Multiset.cons_swap (1 + k) 1 (tZ ::ₘ {0})]
      simp only [Multiset.insert_eq_cons] at hB1
      rw [hY_swap] at hB1
      have h3 := (Multiset.cons_inj_right 1).mp hB1
      have h0_in : (0 : ZMod n) ∈ ({r + tZ, r + 1, r} : Multiset (ZMod n)) := by
        simp only [Multiset.insert_eq_cons]; rw [h3]; simp
      have ht_in : tZ ∈ ({r + tZ, r + 1, r} : Multiset (ZMod n)) := by
        simp only [Multiset.insert_eq_cons]; rw [h3]; simp
      rcases mem_triple_iff.mp h0_in with h0 | h0 | h0
      · have hr_eq : r = -tZ := eq_neg_of_add_eq_zero_left h0.symm
        rcases mem_triple_iff.mp ht_in with ht1 | ht1 | ht1
        · exact ht_ne_0 (ht1.trans h0.symm)
        · rw [hr_eq] at ht1
          exact h2_ne_0 (by linear_combination h2t - ht1)
        · rw [hr_eq] at ht1
          exact h1_ne_0 (by linear_combination h2t - ht1)
      · have hr_eq : r = -1 := eq_neg_of_add_eq_zero_left h0.symm
        rcases mem_triple_iff.mp ht_in with ht1 | ht1 | ht1
        · rw [hr_eq] at ht1
          exact h1_ne_0 (by linear_combination ht1)
        · exact ht_ne_0 (ht1.trans h0.symm)
        · rw [hr_eq] at ht1
          exact h1_ne_0 (by linear_combination 2 * ht1 - h2t)
      · exact hr_ne_0 h0.symm
    · -- a = 0
      have hY_swap : ((0 + k) ::ₘ tZ ::ₘ 1 ::ₘ {0} : Multiset (ZMod n)) =
          0 ::ₘ k ::ₘ tZ ::ₘ {1} := by
        rw [zero_add, cons_singleton_swap 1 0, Multiset.cons_swap tZ 0 {1},
          Multiset.cons_swap k 0 (tZ ::ₘ {1})]
      simp only [Multiset.insert_eq_cons] at hB1
      rw [hY_swap] at hB1
      have h3 := (Multiset.cons_inj_right 0).mp hB1
      have h1_in : (1 : ZMod n) ∈ ({r + tZ, r + 1, r} : Multiset (ZMod n)) := by
        simp only [Multiset.insert_eq_cons]; rw [h3]; simp
      have ht_in : tZ ∈ ({r + tZ, r + 1, r} : Multiset (ZMod n)) := by
        simp only [Multiset.insert_eq_cons]; rw [h3]; simp
      rcases mem_triple_iff.mp h1_in with h1 | h1 | h1
      · have hr_eq : r = 1 - tZ := by linear_combination -h1
        rcases mem_triple_iff.mp ht_in with ht1 | ht1 | ht1
        · exact ht_ne_1 (ht1.trans h1.symm)
        · rw [hr_eq] at ht1
          exact h3_ne_0 (by linear_combination h2t - ht1)
        · rw [hr_eq] at ht1
          exact h2_ne_0 (by linear_combination h2t - ht1)
      · exact hr_ne_0 (by linear_combination -h1)
      · subst h1
        rw [cons_singleton_swap (1 + 1) 1, Multiset.cons_swap (1 + tZ) 1 {1 + 1}] at h3
        have hY2 : (k ::ₘ tZ ::ₘ {1} : Multiset (ZMod n)) = 1 ::ₘ k ::ₘ {tZ} := by
          rw [cons_singleton_swap tZ 1, Multiset.cons_swap k 1 {tZ}]
        rw [hY2] at h3
        have hpair := pair_multiset_eq (by
          simpa [Multiset.insert_eq_cons] using (Multiset.cons_inj_right 1).mp h3)
        rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ht_ne_2 (by linear_combination -h2)
        · rw [hk_eq] at h2
          exact h1_ne_0 (by linear_combination -h2)
  · -- Branch 2: X = {w, u, u, v + 1} and Y = {w, v, v, u + 1}
    have hX' : ({a, r + tZ, r + 1, r} : Multiset (ZMod n)) = {u, u, w, v + 1} := by
      rw [← hswapX, hX]
      simp only [Multiset.insert_eq_cons]
      rw [Multiset.cons_swap w u (u ::ₘ {v + 1}), Multiset.cons_swap w u {v + 1}]
    have hY' : ({a + k, tZ, 1, 0} : Multiset (ZMod n)) = {v, v, w, u + 1} := by
      rw [hY]
      simp only [Multiset.insert_eq_cons]
      rw [Multiset.cons_swap w v (v ::ₘ {u + 1}), Multiset.cons_swap w v {u + 1}]
    obtain ⟨ha_u, hR_eq⟩ := eq_and_erase_of_four_eq_pair hrt_1 hrt_0 hr1_0 hX'
    obtain ⟨hak_v, hT_eq⟩ := eq_and_erase_of_four_eq_pair ht_ne_1 ht_ne_0 h1_ne_0 hY'
    have huv : u ≠ v := fun h ↦ hk (by linear_combination hak_v - ha_u - h)
    have hsumR := congrArg Multiset.sum hR_eq
    have hsumT := congrArg Multiset.sum hT_eq
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsumR hsumT
    have h3r : 3 * r = 0 := by linear_combination hsumR - hsumT
    have hu_inR : u ∈ ({r + tZ, r + 1, r} : Multiset (ZMod n)) := by
      rw [hR_eq]; simp [Multiset.insert_eq_cons]
    have hu1_inT : u + 1 ∈ ({tZ, 1, 0} : Multiset (ZMod n)) := by
      rw [hT_eq]; simp [Multiset.insert_eq_cons]
    rcases mem_triple_iff.mp hu1_inT with hu1 | hu1 | hu1
    · -- u + 1 = tZ
      have hvw : ({v, w} : Multiset (ZMod n)) = {1, 0} := by
        simp only [Multiset.insert_eq_cons] at hT_eq ⊢
        rw [hu1, cons_singleton_swap w tZ, Multiset.cons_swap v tZ {w}] at hT_eq
        exact ((Multiset.cons_inj_right tZ).mp hT_eq).symm
      rcases pair_multiset_eq hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- v = 1, w = 0
        have h0_inR : (0 : ZMod n) ∈ ({r + tZ, r + 1, r} : Multiset (ZMod n)) := by
          rw [hR_eq]; simp [Multiset.insert_eq_cons]
        rcases mem_triple_iff.mp h0_inR with h0 | h0 | h0
        · exact h3_ne_0 (by linear_combination 3 * h2t + 2 * h3r + 6 * h0)
        · exact h3_ne_0 (by linear_combination -h3r - 3 * h0)
        · subst h0
          have h1_in : (1 : ZMod n) ∈ ({u, 0, (1 : ZMod n) + 1} : Multiset (ZMod n)) := by
            rw [← hR_eq]; simp [Multiset.insert_eq_cons]
          rcases mem_triple_iff.mp h1_in with h1 | h1 | h1
          · exact ht_ne_2 (by linear_combination -hu1 - h1)
          · exact h1_ne_0 h1
          · exact h1_ne_0 (by linear_combination -h1)
      · -- v = 0, w = 1 -> {u, 1, 1} not Nodup
        rw [hR_eq, zero_add] at hndR
        simp [Multiset.insert_eq_cons] at hndR
    · -- u + 1 = 1 -> u = 0
      have hu0 : u = 0 := by linear_combination hu1
      subst hu0
      have hvw : ({v, w} : Multiset (ZMod n)) = {tZ, 0} := by
        simp only [Multiset.insert_eq_cons, zero_add] at hT_eq ⊢
        rw [cons_singleton_swap w 1, Multiset.cons_swap v 1 {w},
          Multiset.cons_swap tZ 1 {0}] at hT_eq
        exact ((Multiset.cons_inj_right 1).mp hT_eq).symm
      rcases pair_multiset_eq hvw with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · -- v = tZ, w = 0 -> {0, 0, tZ + 1} not Nodup
        rw [hR_eq] at hndR
        simp [Multiset.insert_eq_cons] at hndR
      · exact huv rfl
    · -- u + 1 = 0 -> u = -1, u ∈ {r + tZ, r + 1, r} contradicts 3 * r = 0
      rcases mem_triple_iff.mp hu_inR with huR | huR | huR
      · exact h3_ne_0 (by linear_combination 6 * hu1 - 6 * huR - 2 * h3r - 3 * h2t)
      · exact h6_ne_0 (by linear_combination 3 * hu1 - 3 * huR - h3r)
      · exact h3_ne_0 (by linear_combination 3 * hu1 - 3 * huR - h3r)
  · -- Branch 3: X = {u, u, u + 1, v + 2} and Y = {v, v, v + 1, u + 2}
    rw [hswapX] at hX
    obtain ⟨_, hR_eq⟩ := eq_and_erase_of_four_eq_pair hrt_1 hrt_0 hr1_0 hX
    obtain ⟨_, hT_eq⟩ := eq_and_erase_of_four_eq_pair ht_ne_1 ht_ne_0 h1_ne_0 hY
    have hv_inT : v ∈ ({tZ, 1, 0} : Multiset (ZMod n)) := by
      rw [hT_eq]; simp [Multiset.insert_eq_cons]
    have hv1_inT : v + 1 ∈ ({tZ, 1, 0} : Multiset (ZMod n)) := by
      rw [hT_eq]; simp [Multiset.insert_eq_cons]
    rcases mem_triple_iff.mp hv_inT with rfl | rfl | rfl
    · rcases mem_triple_iff.mp hv1_inT with h | h | h
      · exact h1_ne_0 (by linear_combination h)
      · exact ht_ne_0 (by linear_combination h)
      · exact h1_ne_0 (by linear_combination 2 * h - h2t)
    · rcases mem_triple_iff.mp hv1_inT with h | h | h
      · exact ht_ne_2 (by linear_combination -h)
      · exact h1_ne_0 (by linear_combination h)
      · exact h2_ne_0 (by linear_combination h)
    · -- v = 0, so {tZ, 1, 0} = {0, 1, u + 2} -> u + 2 = tZ
      have hu2 : u + 2 = tZ := by
        simp only [Multiset.insert_eq_cons, zero_add] at hT_eq
        rw [cons_singleton_swap 1 0, Multiset.cons_swap tZ 0 {1}] at hT_eq
        have h2 := (Multiset.cons_inj_right 0).mp hT_eq
        rw [cons_singleton_swap tZ 1] at h2
        exact (Multiset.singleton_inj.mp ((Multiset.cons_inj_right 1).mp h2)).symm
      have hu_inR : u ∈ ({r + tZ, r + 1, r} : Multiset (ZMod n)) := by
        rw [hR_eq]; simp [Multiset.insert_eq_cons]
      have hu1_inR : u + 1 ∈ ({r + tZ, r + 1, r} : Multiset (ZMod n)) := by
        rw [hR_eq]; simp [Multiset.insert_eq_cons]
      have hur : u = r := by
        rcases mem_triple_iff.mp hu_inR with h0 | h0 | h0
        · rcases mem_triple_iff.mp hu1_inR with h1 | h1 | h1
          · exact False.elim (h1_ne_0 (by linear_combination h1 - h0))
          · exact False.elim (ht_ne_0 (by linear_combination h1 - h0))
          · exact False.elim (h1_ne_0 (by linear_combination 2 * h1 - 2 * h0 - h2t))
        · rcases mem_triple_iff.mp hu1_inR with h1 | h1 | h1
          · exact False.elim (ht_ne_2 (by linear_combination h0 - h1))
          · exact False.elim (h1_ne_0 (by linear_combination h1 - h0))
          · exact False.elim (h2_ne_0 (by linear_combination h1 - h0))
        · exact h0
      subst hur
      have hsumR := congrArg Multiset.sum hR_eq
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        zero_add] at hsumR
      exact h5_ne_0 (by linear_combination hu2 - hsumR + h2t)

/-- For $t > 2$ and $l < 2t + 1$, no exponent $e(l, k)$ lies in the $2$-cyclotomic coset of the
inverse Welch exponent $W_t^{-1}$ modulo $2^{2t + 1} - 1$. -/
theorem not_mem_cyclotomicCoset_welchExp_inv {t l k : ℕ} (ht : 2 < t) (hl : l < 2 * t + 1) :
    (expFamily l k : ZMod (2 ^ (2 * t + 1) - 1)) ∉
      ZMod.cyclotomicCoset (2 ^ (2 * t + 1) - 1) 2
        ((welchExp t : ZMod (2 ^ (2 * t + 1) - 1))⁻¹) := by
  set n := 2 * t + 1
  have hn : 0 < n := by omega
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero (2 ^ n - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn.ne')⟩
  intro hmem
  have hcopW := coprime_welchExp_two_pow_sub_one t
  have huW : IsUnit (welchExp t : ZMod (2 ^ n - 1)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcopW
  rcases ZMod.mem_cyclotomicCoset.mp hmem with ⟨a₀, ha₀⟩
  have hprod_zmod :
      (expFamily l k : ZMod (2 ^ n - 1)) * (welchExp t : ZMod (2 ^ n - 1)) =
        (2 : ZMod (2 ^ n - 1)) ^ a₀ := by
    rw [ha₀, Nat.cast_ofNat, mul_comm _ (welchExp t : ZMod (2 ^ n - 1)), ← mul_assoc,
      ZMod.mul_inv_of_unit _ huW, one_mul]
  set a := a₀ % n
  have ha : a < n := Nat.mod_lt a₀ hn
  set k' := k % n
  have hk' : k' < n := Nat.mod_lt k hn
  have hmod : expFamily l k' * welchExp t ≡ 2 ^ a [MOD 2 ^ n - 1] := by
    have hmod0 : expFamily l k * welchExp t ≡ 2 ^ a₀ [MOD 2 ^ n - 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using hprod_zmod
    exact (((expFamily_step_mod_modEq n l k).symm.mul_right (welchExp t)).trans hmod0).trans
      (two_pow_mod_two_pow_sub_one_modEq n a₀)
  have h2a_lt : 2 ^ a < 2 ^ n - 1 := by
    have hle : 2 ^ (a + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) ha
    have hn4 : 4 ≤ 2 ^ n :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ n))
    rw [pow_succ] at hle
    omega
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · rw [expFamily_zero_left, zero_mul] at hmod
    have heq : 0 = 2 ^ a := by
      have hm : 0 % (2 ^ n - 1) = (2 ^ a) % (2 ^ n - 1) := hmod
      rwa [Nat.zero_mod, Nat.mod_eq_of_lt h2a_lt] at hm
    exact (Nat.two_pow_pos a).ne heq
  · rcases Nat.eq_zero_or_pos k' with hk'0 | hk'_pos
    · rw [hk'0, expFamily_zero_right] at hmod
      have hlt_prod := mul_welchExp_lt_two_pow_sub_one ht hl
      have heq_nat : l * welchExp t = 2 ^ a := by
        have hm : (l * welchExp t) % (2 ^ n - 1) = (2 ^ a) % (2 ^ n - 1) := hmod
        rwa [Nat.mod_eq_of_lt hlt_prod, Nat.mod_eq_of_lt h2a_lt] at hm
      have hdvd : welchExp t ∣ 2 ^ a := ⟨l, by rw [mul_comm, heq_nat]⟩
      have hnot_even : ¬ (2 ∣ welchExp t) := by
        rw [welchExp_def]
        have h2t : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
        intro hd
        exact absurd ((Nat.dvd_add_right h2t).mp hd) (by decide)
      have hcop2 : Nat.Coprime (2 ^ a) (welchExp t) :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot_even).pow_left a
      have hdvd1 : welchExp t ∣ 1 := hcop2.symm.dvd_of_dvd_mul_left (by simpa using hdvd)
      have hgt1 : 1 < welchExp t := by
        rw [welchExp_def]; have := Nat.one_le_two_pow (n := t); omega
      exact (Nat.le_of_dvd Nat.one_pos hdvd1).not_gt hgt1
    · -- Case 1 ≤ k' < n: multiply by (2 ^ k' - 1) and apply 4-multiset classification
      have hmul := hmod.mul_left (2 ^ k' - 1)
      rw [← mul_assoc, two_pow_sub_one_mul_expFamily] at hmul
      have hshift := hmul.add_right (welchExp t + 2 ^ a)
      have hlhs : (2 ^ (l * k') - 1) * welchExp t + (welchExp t + 2 ^ a) =
          2 ^ (l * k' + t) + 2 ^ (l * k' + 1) + 2 ^ (l * k') + 2 ^ a := by
        have h1 : 1 ≤ 2 ^ (l * k') := Nat.one_le_two_pow
        have hp1 : (2 : ℤ) ^ (l * k' + t) = (2 : ℤ) ^ (l * k') * (2 : ℤ) ^ t := by
          norm_cast; exact pow_add 2 (l * k') t
        have hp2 : (2 : ℤ) ^ (l * k' + 1) = (2 : ℤ) ^ (l * k') * 2 := by norm_cast
        rw [welchExp_def]
        zify [h1]
        linear_combination -hp1 - hp2
      have hrhs : (2 ^ k' - 1) * 2 ^ a + (welchExp t + 2 ^ a) =
          2 ^ (a + k') + 2 ^ t + 2 ^ 1 + 2 ^ 0 := by
        rw [welchExp_def]
        have h1 : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
        have hp : 2 ^ (a + k') = 2 ^ k' * 2 ^ a := by rw [pow_add, mul_comm]
        rw [Nat.sub_mul, one_mul, hp]
        have : 2 ^ a ≤ 2 ^ k' * 2 ^ a := Nat.le_mul_of_pos_left _ h1
        omega
      rw [hlhs, hrhs] at hshift
      let rZ : ZMod n := (l * k' : ℕ)
      let aZ : ZMod n := (a : ℕ)
      let kZ : ZMod n := (k' : ℕ)
      have hkZ_ne : kZ ≠ 0 :=
        zmod_natCast_ne_of_lt (n := n) (a := k') (b := 0) hk' hn hk'_pos.ne'
      have hX_mod : (({rZ + (t : ZMod n), rZ + 1, rZ, aZ} : Multiset (ZMod n)).map
            fun x ↦ 2 ^ x.val).sum ≡
          2 ^ (l * k' + t) + 2 ^ (l * k' + 1) + 2 ^ (l * k') + 2 ^ a [MOD 2 ^ n - 1] := by
        have hv1 : (rZ + (t : ZMod n)).val = (l * k' + t) % n := by
          dsimp [rZ]; rw [← Nat.cast_add, ZMod.val_natCast]
        have hv2 : (rZ + 1).val = (l * k' + 1) % n := by
          dsimp [rZ]; rw [← Nat.cast_add_one, ZMod.val_natCast]
        have hv3 : rZ.val = (l * k') % n := ZMod.val_natCast (n := n) (l * k')
        have hv4 : aZ.val = a := ZMod.val_natCast_of_lt ha
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton, hv1, hv2, hv3, hv4, ← add_assoc]
        exact (((two_pow_mod_two_pow_sub_one_modEq n (l * k' + t)).symm.add
          (two_pow_mod_two_pow_sub_one_modEq n (l * k' + 1)).symm).add
          (two_pow_mod_two_pow_sub_one_modEq n (l * k')).symm).add_right (2 ^ a)
      have hY_mod : 2 ^ (a + k') + 2 ^ t + 2 ^ 1 + 2 ^ 0 ≡
          (({aZ + kZ, (t : ZMod n), 1, 0} : Multiset (ZMod n)).map
            fun y ↦ 2 ^ y.val).sum [MOD 2 ^ n - 1] := by
        have hv1 : (aZ + kZ).val = (a + k') % n := by
          dsimp [aZ, kZ]; rw [← Nat.cast_add, ZMod.val_natCast]
        have hv2 : ((t : ZMod n)).val = t := ZMod.val_natCast_of_lt (by omega)
        have hv3 : (1 : ZMod n).val = 1 :=
          ZMod.val_natCast_of_lt (n := n) (a := 1) (by omega)
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton, hv1, hv2, hv3, ZMod.val_zero,
          ← add_assoc]
        exact (((two_pow_mod_two_pow_sub_one_modEq n (a + k')).add_right (2 ^ t)).add_right
          (2 ^ 1)).add_right (2 ^ 0)
      exact not_welch_four_multiset_modEq ht rZ aZ kZ hkZ_ne
        ((hX_mod.trans hshift).trans hY_mod)

/-- For $t > 2$ and $l < 2t + 1$, the multiplicative inverse of the Welch exponent $W_t = 2^t + 3$
modulo $2^{2t + 1} - 1$ is never congruent to $e(l, k)$. -/
theorem welchExp_inv_ne_expFamily {t l k : ℕ} (ht : 2 < t) (hl : l < 2 * t + 1) :
    ((welchExp t : ZMod (2 ^ (2 * t + 1) - 1))⁻¹) ≠
      (expFamily l k : ZMod (2 ^ (2 * t + 1) - 1)) := by
  let _ : NeZero (2 ^ (2 * t + 1) - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow (by omega))⟩
  intro heq
  apply not_mem_cyclotomicCoset_welchExp_inv ht hl (k := k)
  rw [← heq]
  exact ZMod.self_mem_cyclotomicCoset _ _ _

/-- For $t > 2$ and any $l, k \in \mathbb{N}$ with $\gcd(k, 2t + 1) = 1$, the Welch exponent
$W_t = 2^t + 3$ is never cyclotomic equivalent modulo $2^{2t + 1} - 1$ to $e(l, k)$. -/
theorem not_isCyclotomicEquivalent_welchExp {t l k : ℕ} (ht : 2 < t)
    (hk : Nat.Coprime k (2 * t + 1)) :
    ¬ IsCyclotomicEquivalent (2 * t + 1) (welchExp t) (expFamily l k) := by
  set n := 2 * t + 1
  have hn : 0 < n := by omega
  intro hequiv
  set l' := l % n
  set k' := k % n
  have hl' : l' < n := Nat.mod_lt l hn
  have hk' : k' < n := Nat.mod_lt k hn
  have hcop_k' : Nat.Coprime k' n := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.coprime_iff_gcd_eq_one.mp hk.symm]
  have hk'_pos : 0 < k' := by
    rcases Nat.eq_zero_or_pos k' with h0 | hp
    · rw [h0, Nat.coprime_zero_left] at hcop_k'
      omega
    · exact hp
  have hmod_lk : expFamily l k ≡ expFamily l' k' [MOD 2 ^ n - 1] :=
    (expFamily_mod_modEq hn hk l).trans (expFamily_step_mod_modEq n l' k)
  have hcos_lk : InSameCyclotomicCoset n (expFamily l k) (expFamily l' k') :=
    (inSameCyclotomicCoset_iff_modEq hn).mpr ⟨0, by simpa using hmod_lk⟩
  have hequiv' : IsCyclotomicEquivalent n (welchExp t) (expFamily l' k') :=
    hequiv.trans hn hcos_lk.isCyclotomicEquivalent
  rcases (isCyclotomicEquivalent_def n (welchExp t) (expFamily l' k')) ▸ hequiv' with
      hdirect | ⟨_, hinv⟩
  · have hpop := hdirect.popcount_mod_eq hn
    have hw_lt : welchExp t < 2 ^ n - 1 := by
      simpa using mul_welchExp_lt_two_pow_sub_one ht (show 1 < 2 * t + 1 by omega)
    rw [Nat.mod_eq_of_lt hw_lt, popcount_welchExp (by omega),
      popcount_expFamily_mod_eq hl' hcop_k'] at hpop
    rw [← hpop] at hdirect
    exact not_inSameCyclotomicCoset_welchExp ht hk'_pos hk' hdirect
  · exact not_mem_cyclotomicCoset_welchExp_inv ht hl' hinv

/-! ### Kasami direct coset inequivalence -/

private theorem mem_sub_or_add_sub_of_mem_step_image {n m i u v : ℕ} (hn : 0 < n)
    (hu : u ∈ (Finset.range m).image (fun j ↦ (j * i) % n))
    (hv : v ∈ (Finset.range m).image (fun j ↦ (j * i) % n))
    (hvu : v < u) :
    u - v ∈ (Finset.range m).image (fun j ↦ (j * i) % n) ∨
      n + v - u ∈ (Finset.range m).image (fun j ↦ (j * i) % n) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rcases Finset.mem_image.mp hu with ⟨α, hα_mem, hα_eq⟩
  rcases Finset.mem_image.mp hv with ⟨β, hβ_mem, hβ_eq⟩
  have hα : α < m := Finset.mem_range.mp hα_mem
  have hβ : β < m := Finset.mem_range.mp hβ_mem
  have hu_lt : u < n := hα_eq ▸ Nat.mod_lt (α * i) hn
  have hv_lt : v < n := hβ_eq ▸ Nat.mod_lt (β * i) hn
  have hα_z : ((α * i : ℕ) : ZMod n) = (u : ZMod n) := by
    rw [← hα_eq, ZMod.natCast_mod]
  have hβ_z : ((β * i : ℕ) : ZMod n) = (v : ZMod n) := by
    rw [← hβ_eq, ZMod.natCast_mod]
  rcases lt_trichotomy β α with hlt | rfl | hgt
  · left
    refine Finset.mem_image.mpr ⟨α - β, Finset.mem_range.mpr (by omega), ?_⟩
    have hz : (((α - β) * i : ℕ) : ZMod n) = ((u - v : ℕ) : ZMod n) := by
      rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right i hlt.le),
        Nat.cast_sub hvu.le, hα_z, hβ_z]
    have hval := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hval
  · omega
  · right
    refine Finset.mem_image.mpr ⟨β - α, Finset.mem_range.mpr (by omega), ?_⟩
    have hz : (((β - α) * i : ℕ) : ZMod n) = ((n + v - u : ℕ) : ZMod n) := by
      have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n
      rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right i hgt.le),
        Nat.cast_sub (by omega : u ≤ n + v), Nat.cast_add, hn0, zero_add, hβ_z, hα_z]
    have hval := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hval

private theorem eq_last_of_add_mod_notMem_step_image {n t i x : ℕ}
    (hx : x ∈ (Finset.range (t + 1)).image (fun j ↦ (j * i) % n))
    (hnext : (x + i) % n ∉ (Finset.range (t + 1)).image (fun j ↦ (j * i) % n)) :
    x = (t * i) % n := by
  rcases Finset.mem_image.mp hx with ⟨j, hj_mem, rfl⟩
  have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
  rcases hj_le.eq_or_lt with rfl | hj_lt
  · rfl
  · exfalso
    apply hnext
    refine Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [add_mul, one_mul, Nat.mod_add_mod]

/-- For $t > 2$, $2t < n$, $\gcd(t, n) = 1$, and $i < n$ with $\gcd(i, n) = 1$, the Kasami
exponent $K_t = 2^{2t} - 2^t + 1$ and $e(t + 1, i)$ never lie in the same $2$-cyclotomic coset
modulo $2^n - 1$. -/
theorem not_inSameCyclotomicCoset_kasamiExp {t n i : ℕ} (ht : 2 < t) (htn : 2 * t < n)
    (hcop_t : Nat.Coprime t n) (hi : i < n) (hcop_i : Nat.Coprime i n) :
    ¬ InSameCyclotomicCoset n (kasamiExp t) (expFamily (t + 1) i) := by
  have hn : 0 < n := by omega
  let _ : NeZero n := ⟨hn.ne'⟩
  have hi_pos : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · rw [Nat.coprime_zero_left] at hcop_i; omega
    · exact hp
  intro hcos
  rcases (inSameCyclotomicCoset_iff_modEq hn).mp hcos with ⟨a₀, ha₀⟩
  set a := a₀ % n
  have ha : a < n := Nat.mod_lt a₀ hn
  have hmod : 2 ^ a * kasamiExp t ≡ expFamily (t + 1) i [MOD 2 ^ n - 1] :=
    ((two_pow_mod_two_pow_sub_one_modEq n a₀).symm.mul_right (kasamiExp t)).trans ha₀
  let B := (Finset.range (t + 1)).image (fun j ↦ (j * i) % n)
  have hinj_B : Set.InjOn (fun j ↦ (j * i) % n) (Finset.range (t + 1)) := by
    have hu : IsUnit (i : ZMod n) := (ZMod.isUnit_iff_coprime i n).mpr hcop_i
    intro x hx y hy hxy
    have hx_lt : x < n := (Finset.mem_range.mp (Finset.mem_coe.mp hx)).trans_le (by omega)
    have hy_lt : y < n := (Finset.mem_range.mp (Finset.mem_coe.mp hy)).trans_le (by omega)
    have hz : ((x * i : ℕ) : ZMod n) = ((y * i : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff _ _ n).mpr hxy
    rw [Nat.cast_mul, Nat.cast_mul] at hz
    have hv := congrArg ZMod.val (hu.mul_right_cancel hz)
    rwa [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hv
  have hB_sub : B ⊆ Finset.range n := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have hB_card : B.card = t + 1 := by
    rw [Finset.card_image_of_injOn hinj_B, Finset.card_range]
  have hB_mod : expFamily (t + 1) i ≡ ∑ r ∈ B, 2 ^ r [MOD 2 ^ n - 1] := by
    rw [expFamily_def, Finset.sum_image hinj_B]
    exact modEq_sum (Finset.range (t + 1)) fun j _ ↦ two_pow_mod_two_pow_sub_one_modEq n (j * i)
  have h0_memB : 0 ∈ B := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have hi_memB : i ∈ B := Finset.mem_image.mpr
    ⟨1, Finset.mem_range.mpr (by omega), by simp [Nat.mod_eq_of_lt hi]⟩
  have hdiffB : ∀ {u v : ℕ}, v < u → u ∈ B → v ∈ B → u - v ∈ B ∨ n + v - u ∈ B :=
    fun hvu hu hv ↦ mem_sub_or_add_sub_of_mem_step_image hn hu hv hvu
  have hkt_le : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm0 : 2 ^ n - 1 ≡ 0 [MOD 2 ^ n - 1] := Nat.mod_self (2 ^ n - 1)
  by_cases hcase1 : 2 * t + a < n
  · -- Case 1: 2t + a < n
    let A := insert a (Finset.Ico (a + t) (a + 2 * t))
    have ha_not : a ∉ Finset.Ico (a + t) (a + 2 * t) := by simp only [Finset.mem_Ico]; omega
    have hA_sub : A ⊆ Finset.range n := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_range.mpr ha
      · have := (Finset.mem_Ico.mp hx').2
        exact Finset.mem_range.mpr (by omega)
    have hA_card : A.card < n := by
      rw [Finset.card_insert_of_notMem ha_not, Nat.card_Ico]; omega
    have hA_sum : ∑ j ∈ A, 2 ^ j = 2 ^ a * kasamiExp t := by
      rw [Finset.sum_insert ha_not, sum_Ico_two_pow (by omega), kasamiExp_def]
      have h2 : 2 ^ (a + t) = 2 ^ a * 2 ^ t := pow_add 2 a t
      have h3 : 2 ^ (a + 2 * t) = 2 ^ a * 2 ^ (2 * t) := pow_add 2 a (2 * t)
      rw [h2, h3, mul_add, Nat.mul_sub, mul_one]
      have : 2 ^ a * 2 ^ t ≤ 2 ^ a * 2 ^ (2 * t) := Nat.mul_le_mul_left _ hkt_le
      omega
    have hAB : A = B := finset_eq_of_sum_two_pow_modEq hA_sub hB_sub hA_card (by omega)
      (by rw [hA_sum]; exact hmod.trans hB_mod)
    have ha0 : a = 0 := by
      have h0A : 0 ∈ A := hAB ▸ h0_memB
      simp only [A, Finset.mem_insert, Finset.mem_Ico] at h0A
      omega
    have ht_memB : t ∈ B := by rw [← hAB]; simp [A, ha0]; omega
    have ht1_memB : t + 1 ∈ B := by rw [← hAB]; simp [A, ha0]; omega
    rcases hdiffB (show t < t + 1 by omega) ht1_memB ht_memB with h1B | hn1B
    · rw [← hAB, show t + 1 - t = 1 by omega] at h1B
      simp only [A, ha0, Finset.mem_insert, Finset.mem_Ico] at h1B
      omega
    · rw [← hAB, show n + t - (t + 1) = n - 1 by omega] at hn1B
      simp only [A, ha0, Finset.mem_insert, Finset.mem_Ico] at hn1B
      omega
  · by_cases hcase2 : t + a < n
    · -- Case 2: t + a < n ≤ 2t + a
      set k := 2 * t + a - n
      let A := (Finset.range k ∪ {a}) ∪ Finset.Ico (t + a) n
      have hdisj1 : Disjoint (Finset.range k) ({a} : Finset ℕ) := by
        simp only [Finset.disjoint_singleton_right, Finset.mem_range]; omega
      have hdisj2 : Disjoint (Finset.range k ∪ {a}) (Finset.Ico (t + a) n) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hx1
        simp only [Finset.mem_Ico] at hx2
        omega
      have hA_sub : A ⊆ Finset.range n := by
        intro x hx
        simp only [A, Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
          Finset.mem_Ico] at hx ⊢
        omega
      have hA_card : A.card < n := by
        rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
          Finset.card_range, Finset.card_singleton, Nat.card_Ico]
        omega
      have hA_mod : 2 ^ a * kasamiExp t ≡ ∑ j ∈ A, 2 ^ j [MOD 2 ^ n - 1] := by
        rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, sum_range_two_pow,
          Finset.sum_singleton, sum_Ico_two_pow hcase2.le]
        have hnk : 2 * t + a = n + k := by omega
        have hp_nk : (2 : ℤ) ^ a * (2 : ℤ) ^ (2 * t) = (2 : ℤ) ^ k * (2 : ℤ) ^ n := by
          norm_cast
          rw [← pow_add, ← pow_add, add_comm a (2 * t), hnk, add_comm n k]
        have hp_ta : (2 : ℤ) ^ a * (2 : ℤ) ^ t = (2 : ℤ) ^ (t + a) := by
          norm_cast
          rw [← pow_add, add_comm]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : 2 ^ (t + a) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hcase2.le
        have hge_n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hlin : 2 ^ a * kasamiExp t + (2 ^ n - 1) =
            ((2 ^ k - 1 + 2 ^ a) + (2 ^ n - 2 ^ (t + a))) + 2 ^ k * (2 ^ n - 1) := by
          rw [kasamiExp_def]
          zify [hkt_le, h1, h2, hge_n]
          linear_combination hp_nk - hp_ta
        have hcong1 : 2 ^ a * kasamiExp t ≡
            2 ^ a * kasamiExp t + (2 ^ n - 1) [MOD 2 ^ n - 1] := by
          have := hm0.symm.add_left (2 ^ a * kasamiExp t)
          rwa [add_zero] at this
        have hcong2 : ((2 ^ k - 1 + 2 ^ a) + (2 ^ n - 2 ^ (t + a))) + 2 ^ k * (2 ^ n - 1) ≡
            (2 ^ k - 1 + 2 ^ a) + (2 ^ n - 2 ^ (t + a)) [MOD 2 ^ n - 1] := by
          have hz : 2 ^ k * (2 ^ n - 1) ≡ 0 [MOD 2 ^ n - 1] := by
            simpa using hm0.mul_left (2 ^ k)
          have := hz.add_left ((2 ^ k - 1 + 2 ^ a) + (2 ^ n - 2 ^ (t + a)))
          rwa [add_zero] at this
        exact hcong1.trans (hlin ▸ hcong2)
      have hAB : A = B := finset_eq_of_sum_two_pow_modEq hA_sub hB_sub hA_card (by omega)
        (hA_mod.symm.trans (hmod.trans hB_mod))
      have ha_memB : a ∈ B := by rw [← hAB]; simp [A]
      have hta_memB : t + a ∈ B := by rw [← hAB]; simp [A, hcase2]
      rcases hdiffB (show a < t + a by omega) hta_memB ha_memB with htB | hntB
      · rw [← hAB, show t + a - a = t by omega] at htB
        have hat : a = t := by
          simp only [A, Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
            Finset.mem_Ico] at htB
          omega
        have hn_ne_3t : n ≠ 3 * t := by
          intro h3t
          have hdvd : t ∣ Nat.gcd t n := Nat.dvd_gcd dvd_rfl ⟨3, by rw [h3t, mul_comm]⟩
          rw [Nat.coprime_iff_gcd_eq_one.mp hcop_t] at hdvd
          have := Nat.le_of_dvd Nat.one_pos hdvd
          omega
        by_cases hn_min : n = 2 * t + 1
        · have h1B : 1 ∈ B := by rw [← hAB]; simp [A, k, hat, hn_min]; omega
          have htB' : t ∈ B := by rw [← hAB]; simp [A, hat]
          rcases hdiffB (show 1 < t by omega) htB' h1B with hd1 | hd2
          · rw [← hAB] at hd1
            simp only [A, k, hat, hn_min, Finset.mem_union, Finset.mem_range,
              Finset.mem_singleton, Finset.mem_Ico] at hd1
            omega
          · rw [← hAB] at hd2
            simp only [A, k, hat, hn_min, Finset.mem_union, Finset.mem_range,
              Finset.mem_singleton, Finset.mem_Ico] at hd2
            omega
        · have htB' : t ∈ B := by rw [← hAB]; simp [A, hat]
          have h2t1_B : 2 * t + 1 ∈ B := by rw [← hAB]; simp [A, hat]; omega
          rcases hdiffB (show t < 2 * t + 1 by omega) h2t1_B htB' with hd1 | hd2
          · rw [← hAB, show 2 * t + 1 - t = t + 1 by omega] at hd1
            simp only [A, k, hat, Finset.mem_union, Finset.mem_range,
              Finset.mem_singleton, Finset.mem_Ico] at hd1
            omega
          · rw [← hAB] at hd2
            simp only [A, k, hat, Finset.mem_union, Finset.mem_range,
              Finset.mem_singleton, Finset.mem_Ico] at hd2
            omega
      · rw [← hAB, show n + a - (t + a) = n - t by omega] at hntB
        have h0A : 0 ∈ A := hAB ▸ h0_memB
        simp only [A, k, Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
          Finset.mem_Ico] at hntB h0A
        omega
    · -- Case 3: n ≤ t + a
      set k := t + a - n
      let A := insert a (Finset.Ico k (k + t))
      have ha_not : a ∉ Finset.Ico k (k + t) := by simp only [Finset.mem_Ico]; omega
      have hA_sub : A ⊆ Finset.range n := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_range.mpr ha
        · have := (Finset.mem_Ico.mp hx').2
          exact Finset.mem_range.mpr (by omega)
      have hA_card : A.card < n := by
        rw [Finset.card_insert_of_notMem ha_not, Nat.card_Ico]; omega
      have hA_mod : 2 ^ a * kasamiExp t ≡ ∑ j ∈ A, 2 ^ j [MOD 2 ^ n - 1] := by
        rw [Finset.sum_insert ha_not, sum_Ico_two_pow (by omega)]
        have hp1 : (2 : ℤ) ^ a * (2 : ℤ) ^ (2 * t) = (2 : ℤ) ^ (k + t) * (2 : ℤ) ^ n := by
          norm_cast
          rw [← pow_add, ← pow_add, show a + 2 * t = (k + t) + n by omega]
        have hp2 : (2 : ℤ) ^ a * (2 : ℤ) ^ t = (2 : ℤ) ^ k * (2 : ℤ) ^ n := by
          norm_cast
          rw [← pow_add, ← pow_add, show a + t = k + n by omega]
        have hle_kt : 2 ^ k ≤ 2 ^ (k + t) := Nat.pow_le_pow_right (by omega) (by omega)
        have hge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hlin : 2 ^ a * kasamiExp t =
            (2 ^ a + (2 ^ (k + t) - 2 ^ k)) + (2 ^ (k + t) - 2 ^ k) * (2 ^ n - 1) := by
          rw [kasamiExp_def]
          zify [hkt_le, hle_kt, hge1]
          linear_combination hp1 - hp2
        have hz : (2 ^ (k + t) - 2 ^ k) * (2 ^ n - 1) ≡ 0 [MOD 2 ^ n - 1] := by
          simpa using hm0.mul_left (2 ^ (k + t) - 2 ^ k)
        rw [hlin]
        have := hz.add_left (2 ^ a + (2 ^ (k + t) - 2 ^ k))
        rwa [add_zero] at this
      have hAB : A = B := finset_eq_of_sum_two_pow_modEq hA_sub hB_sub hA_card (by omega)
        (hA_mod.symm.trans (hmod.trans hB_mod))
      have hk0 : k = 0 := by
        have h0A : 0 ∈ A := hAB ▸ h0_memB
        simp only [A, Finset.mem_insert, Finset.mem_Ico] at h0A
        omega
      have ha_eq : a = n - t := by omega
      by_cases hn_min : n = 2 * t + 1
      · -- Subcase n = 2t + 1, a = t + 1, A = insert (t + 1) (Finset.Ico 0 t)
        have hiA : i ∈ A := hAB ▸ hi_memB
        simp only [A, hk0, zero_add, ha_eq, hn_min,
          show 2 * t + 1 - t = t + 1 by omega, Finset.mem_insert, Finset.mem_Ico] at hiA
        rcases hiA with hit1 | ⟨_, hi_lt_t⟩
        · -- i = t + 1: both 1 and 2 exit B under (+ i) mod n
          have h1B : 1 ∈ B := by rw [← hAB]; simp [A, hk0]; omega
          have h2B : 2 ∈ B := by rw [← hAB]; simp [A, hk0]; omega
          have h1_exit : (1 + i) % n ∉ B := by
            rw [← hAB, hit1, hn_min, Nat.mod_eq_of_lt (by omega)]
            simp only [A, hk0, zero_add, ha_eq, hn_min, Finset.mem_insert, Finset.mem_Ico]
            omega
          have h2_exit : (2 + i) % n ∉ B := by
            rw [← hAB, hit1, hn_min, Nat.mod_eq_of_lt (by omega)]
            simp only [A, hk0, zero_add, ha_eq, hn_min, Finset.mem_insert, Finset.mem_Ico]
            omega
          have heq1 := eq_last_of_add_mod_notMem_step_image h1B h1_exit
          have heq2 := eq_last_of_add_mod_notMem_step_image h2B h2_exit
          omega
        · -- 1 ≤ i < t: both (t - i) and (t + 1) exit B under (+ i) mod n
          have hx1B : t - i ∈ B := by rw [← hAB]; simp [A, hk0]; omega
          have hx2B : t + 1 ∈ B := by rw [← hAB]; simp [A, ha_eq, hn_min]; omega
          have hx1_exit : (t - i + i) % n ∉ B := by
            rw [← hAB, show t - i + i = t by omega, hn_min, Nat.mod_eq_of_lt (by omega)]
            simp only [A, hk0, zero_add, ha_eq, hn_min, Finset.mem_insert, Finset.mem_Ico]
            omega
          have hx2_exit : (t + 1 + i) % n ∉ B := by
            rw [← hAB, hn_min, Nat.mod_eq_of_lt (by omega)]
            simp only [A, hk0, zero_add, ha_eq, hn_min, Finset.mem_insert, Finset.mem_Ico]
            omega
          have heq1 := eq_last_of_add_mod_notMem_step_image hx1B hx1_exit
          have heq2 := eq_last_of_add_mod_notMem_step_image hx2B hx2_exit
          omega
      · -- Subcase 2t + 2 ≤ n: difference on 1 < n - t
        have h1B : 1 ∈ B := by rw [← hAB]; simp [A, hk0]; omega
        have hntB : n - t ∈ B := by rw [← hAB]; simp [A, ha_eq]
        rcases hdiffB (show 1 < n - t by omega) hntB h1B with hd1 | hd2
        · rw [← hAB] at hd1
          simp only [A, hk0, zero_add, Finset.mem_insert, Finset.mem_Ico] at hd1
          omega
        · rw [← hAB] at hd2
          simp only [A, hk0, zero_add, Finset.mem_insert, Finset.mem_Ico] at hd2
          omega

/-- For $t > 2$, $2t < n$, $\gcd(t, n) = 1$, and $i < n$ with $\gcd(i, n) = 1$, the Kasami
exponent $K_t = 2^{2t} - 2^t + 1$ is never congruent to $e(t + 1, i)$ modulo $2^n - 1$. -/
theorem not_kasamiExp_modEq_expFamily {t n i : ℕ} (ht : 2 < t) (htn : 2 * t < n)
    (hcop_t : Nat.Coprime t n) (hi : i < n) (hcop_i : Nat.Coprime i n) :
    ¬ (kasamiExp t ≡ expFamily (t + 1) i [MOD 2 ^ n - 1]) := by
  intro hcong
  apply not_inSameCyclotomicCoset_kasamiExp ht htn hcop_t hi hcop_i
  exact (inSameCyclotomicCoset_iff_modEq (by omega)).mpr ⟨0, by simpa using hcong⟩

private theorem kasamiExp_lt_two_pow_sub_one {t n : ℕ} (ht : 2 < t) (htn : 2 * t < n) :
    kasamiExp t < 2 ^ n - 1 := by
  have hkt : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow (by omega)
  have h2 : 2 ^ (2 * t) * 2 ≤ 2 ^ n := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) htn
  rw [kasamiExp_def]
  omega

private theorem not_inSameCyclotomicCoset_kasamiExp_coprime {t n l i : ℕ} (ht : 2 < t)
    (htn : 2 * t < n) (hcop_t : Nat.Coprime t n) (hcop_i : Nat.Coprime i n) :
    ¬ InSameCyclotomicCoset n (kasamiExp t) (expFamily l i) := by
  have hn : 0 < n := by omega
  intro hcos
  set l' := l % n
  set i' := i % n
  have hl' : l' < n := Nat.mod_lt l hn
  have hi' : i' < n := Nat.mod_lt i hn
  have hcop_i' : Nat.Coprime i' n := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.coprime_iff_gcd_eq_one.mp hcop_i.symm]
  have hmod_li : expFamily l i ≡ expFamily l' i' [MOD 2 ^ n - 1] :=
    (expFamily_mod_modEq hn hcop_i l).trans (expFamily_step_mod_modEq n l' i)
  have hcos_li : InSameCyclotomicCoset n (expFamily l i) (expFamily l' i') :=
    (inSameCyclotomicCoset_iff_modEq hn).mpr ⟨0, by simpa using hmod_li⟩
  have hcos' : InSameCyclotomicCoset n (kasamiExp t) (expFamily l' i') :=
    hcos.trans hn hcos_li
  have hpop := hcos'.popcount_mod_eq hn
  rw [Nat.mod_eq_of_lt (kasamiExp_lt_two_pow_sub_one ht htn), popcount_kasamiExp,
    popcount_expFamily_mod_eq hl' hcop_i'] at hpop
  rw [← hpop] at hcos'
  exact not_inSameCyclotomicCoset_kasamiExp ht htn hcop_t hi' hcop_i' hcos'

private theorem exists_even_pair_kasami_shift {t n a : ℕ} (ht : 2 < t) (htn : 2 * t < n)
    (hdvd_n : 2 ∣ n) (ha : a < n) :
    ∃ A : Finset ℕ, A ⊆ Finset.range n ∧ A.card = t + 1 ∧
      2 ^ a * kasamiExp t ≡ ∑ j ∈ A, 2 ^ j [MOD 2 ^ n - 1] ∧
      ∃ y < n / 2, 2 * y ∈ A ∧ 2 * y + 1 ∈ A := by
  have hkt_le : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm0 : 2 ^ n - 1 ≡ 0 [MOD 2 ^ n - 1] := Nat.mod_self (2 ^ n - 1)
  have hconsec : ∀ {A : Finset ℕ} (c : ℕ), c + 2 < n →
      c ∈ A → c + 1 ∈ A → c + 2 ∈ A →
      ∃ y < n / 2, 2 * y ∈ A ∧ 2 * y + 1 ∈ A := by
    intro A c hc h0 h1 h2
    rcases Nat.even_or_odd c with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine ⟨y, by omega, ?_, ?_⟩
      · simpa [two_mul] using h0
      · simpa [two_mul] using h1
    · refine ⟨y + 1, by omega, ?_, ?_⟩
      · have heq : 2 * (y + 1) = 2 * y + 1 + 1 := by omega
        rwa [heq]
      · have heq : 2 * (y + 1) + 1 = 2 * y + 1 + 2 := by omega
        rwa [heq]
  by_cases hcase1 : 2 * t + a < n
  · let A := insert a (Finset.Ico (a + t) (a + 2 * t))
    have ha_not : a ∉ Finset.Ico (a + t) (a + 2 * t) := by simp only [Finset.mem_Ico]; omega
    have hA_sub : A ⊆ Finset.range n := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_range.mpr ha
      · have := (Finset.mem_Ico.mp hx').2
        exact Finset.mem_range.mpr (by omega)
    have hA_card : A.card = t + 1 := by
      rw [Finset.card_insert_of_notMem ha_not, Nat.card_Ico]; omega
    have hA_sum : ∑ j ∈ A, 2 ^ j = 2 ^ a * kasamiExp t := by
      rw [Finset.sum_insert ha_not, sum_Ico_two_pow (by omega), kasamiExp_def]
      have h2 : 2 ^ (a + t) = 2 ^ a * 2 ^ t := pow_add 2 a t
      have h3 : 2 ^ (a + 2 * t) = 2 ^ a * 2 ^ (2 * t) := pow_add 2 a (2 * t)
      rw [h2, h3, mul_add, Nat.mul_sub, mul_one]
      have : 2 ^ a * 2 ^ t ≤ 2 ^ a * 2 ^ (2 * t) := Nat.mul_le_mul_left _ hkt_le
      omega
    refine ⟨A, hA_sub, hA_card, by rw [hA_sum], hconsec (a + t) (by omega) ?_ ?_ ?_⟩ <;>
      · simp only [A, Finset.mem_insert, Finset.mem_Ico]; right; omega
  · by_cases hcase2 : t + a < n
    · set k := 2 * t + a - n
      let A := (Finset.range k ∪ {a}) ∪ Finset.Ico (t + a) n
      have hdisj1 : Disjoint (Finset.range k) ({a} : Finset ℕ) := by
        simp only [Finset.disjoint_singleton_right, Finset.mem_range]; omega
      have hdisj2 : Disjoint (Finset.range k ∪ {a}) (Finset.Ico (t + a) n) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hx1
        simp only [Finset.mem_Ico] at hx2
        omega
      have hA_sub : A ⊆ Finset.range n := by
        intro x hx
        simp only [A, Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
          Finset.mem_Ico] at hx ⊢
        omega
      have hA_card : A.card = t + 1 := by
        rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
          Finset.card_range, Finset.card_singleton, Nat.card_Ico]
        omega
      have hA_mod : 2 ^ a * kasamiExp t ≡ ∑ j ∈ A, 2 ^ j [MOD 2 ^ n - 1] := by
        rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, sum_range_two_pow,
          Finset.sum_singleton, sum_Ico_two_pow hcase2.le]
        have hnk : 2 * t + a = n + k := by omega
        have hp_nk : (2 : ℤ) ^ a * (2 : ℤ) ^ (2 * t) = (2 : ℤ) ^ k * (2 : ℤ) ^ n := by
          norm_cast
          rw [← pow_add, ← pow_add, add_comm a (2 * t), hnk, add_comm n k]
        have hp_ta : (2 : ℤ) ^ a * (2 : ℤ) ^ t = (2 : ℤ) ^ (t + a) := by
          norm_cast
          rw [← pow_add, add_comm]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : 2 ^ (t + a) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hcase2.le
        have hge_n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hlin : 2 ^ a * kasamiExp t + (2 ^ n - 1) =
            ((2 ^ k - 1 + 2 ^ a) + (2 ^ n - 2 ^ (t + a))) + 2 ^ k * (2 ^ n - 1) := by
          rw [kasamiExp_def]
          zify [hkt_le, h1, h2, hge_n]
          linear_combination hp_nk - hp_ta
        have hcong1 : 2 ^ a * kasamiExp t ≡
            2 ^ a * kasamiExp t + (2 ^ n - 1) [MOD 2 ^ n - 1] := by
          have := hm0.symm.add_left (2 ^ a * kasamiExp t)
          rwa [add_zero] at this
        have hcong2 : ((2 ^ k - 1 + 2 ^ a) + (2 ^ n - 2 ^ (t + a))) + 2 ^ k * (2 ^ n - 1) ≡
            (2 ^ k - 1 + 2 ^ a) + (2 ^ n - 2 ^ (t + a)) [MOD 2 ^ n - 1] := by
          have hz : 2 ^ k * (2 ^ n - 1) ≡ 0 [MOD 2 ^ n - 1] := by
            simpa using hm0.mul_left (2 ^ k)
          have := hz.add_left ((2 ^ k - 1 + 2 ^ a) + (2 ^ n - 2 ^ (t + a)))
          rwa [add_zero] at this
        exact hcong1.trans (hlin ▸ hcong2)
      refine ⟨A, hA_sub, hA_card, hA_mod, ?_⟩
      by_cases hta2 : t + a + 2 < n
      · refine hconsec (t + a) hta2 ?_ ?_ ?_ <;>
          · simp only [A, Finset.mem_union, Finset.mem_Ico]; right; omega
      · rcases hdvd_n with ⟨m, rfl⟩
        rcases (by omega : t + a = 2 * m - 2 ∨ t + a = 2 * m - 1) with hta_eq | hta_eq
        · refine ⟨m - 1, by omega, ?_, ?_⟩ <;>
            · simp only [A, Finset.mem_union, Finset.mem_Ico]; right; omega
        · refine ⟨0, by omega, ?_, ?_⟩ <;>
            · simp only [A, k, Finset.mem_union, Finset.mem_range]; left; left; omega
    · set k := t + a - n
      let A := insert a (Finset.Ico k (k + t))
      have ha_not : a ∉ Finset.Ico k (k + t) := by simp only [Finset.mem_Ico]; omega
      have hA_sub : A ⊆ Finset.range n := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_range.mpr ha
        · have := (Finset.mem_Ico.mp hx').2
          exact Finset.mem_range.mpr (by omega)
      have hA_card : A.card = t + 1 := by
        rw [Finset.card_insert_of_notMem ha_not, Nat.card_Ico]; omega
      have hA_mod : 2 ^ a * kasamiExp t ≡ ∑ j ∈ A, 2 ^ j [MOD 2 ^ n - 1] := by
        rw [Finset.sum_insert ha_not, sum_Ico_two_pow (by omega)]
        have hp1 : (2 : ℤ) ^ a * (2 : ℤ) ^ (2 * t) = (2 : ℤ) ^ (k + t) * (2 : ℤ) ^ n := by
          norm_cast
          rw [← pow_add, ← pow_add, show a + 2 * t = (k + t) + n by omega]
        have hp2 : (2 : ℤ) ^ a * (2 : ℤ) ^ t = (2 : ℤ) ^ k * (2 : ℤ) ^ n := by
          norm_cast
          rw [← pow_add, ← pow_add, show a + t = k + n by omega]
        have hle_kt : 2 ^ k ≤ 2 ^ (k + t) := Nat.pow_le_pow_right (by omega) (by omega)
        have hge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hlin : 2 ^ a * kasamiExp t =
            (2 ^ a + (2 ^ (k + t) - 2 ^ k)) + (2 ^ (k + t) - 2 ^ k) * (2 ^ n - 1) := by
          rw [kasamiExp_def]
          zify [hkt_le, hle_kt, hge1]
          linear_combination hp1 - hp2
        have hz : (2 ^ (k + t) - 2 ^ k) * (2 ^ n - 1) ≡ 0 [MOD 2 ^ n - 1] := by
          simpa using hm0.mul_left (2 ^ (k + t) - 2 ^ k)
        rw [hlin]
        have := hz.add_left (2 ^ a + (2 ^ (k + t) - 2 ^ k))
        rwa [add_zero] at this
      refine ⟨A, hA_sub, hA_card, hA_mod, hconsec k (by omega) ?_ ?_ ?_⟩ <;>
        · simp only [A, Finset.mem_insert, Finset.mem_Ico]; right; omega

private theorem exists_no_even_pair_expFamily_two_mul {n u r : ℕ} (hn : 0 < n)
    (hgcd : Nat.gcd n (2 * u) = 2) (hr : r ≤ n) :
    ∃ B : Finset ℕ, B ⊆ Finset.range n ∧ B.card ≤ n / 2 ∧
      expFamily r (2 * u) ≡ ∑ x ∈ B, 2 ^ x [MOD 2 ^ n - 1] ∧
      ∀ y < n / 2, ¬ (2 * y ∈ B ∧ 2 * y + 1 ∈ B) := by
  have hdvd_n : 2 ∣ n := hgcd ▸ Nat.gcd_dvd_left n (2 * u)
  set h := n / 2
  have hn_eq : n = 2 * h := (Nat.mul_div_cancel' hdvd_n).symm
  have hh_pos : 0 < h := by omega
  have hcop_hu : Nat.Coprime h u := by
    have hg2 : 2 * Nat.gcd h u = 2 := by rw [← Nat.gcd_mul_left, ← hn_eq, hgcd]
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  have hinj_h : Set.InjOn (fun j ↦ (j * u) % h) (Finset.range h) := by
    let _ : NeZero h := ⟨hh_pos.ne'⟩
    have hu_unit : IsUnit (u : ZMod h) := (ZMod.isUnit_iff_coprime u h).mpr hcop_hu.symm
    intro x hx y hy hxy
    have hx_lt : x < h := Finset.mem_range.mp (Finset.mem_coe.mp hx)
    have hy_lt : y < h := Finset.mem_range.mp (Finset.mem_coe.mp hy)
    have hz : ((x * u : ℕ) : ZMod h) = ((y * u : ℕ) : ZMod h) :=
      (ZMod.natCast_eq_natCast_iff _ _ h).mpr hxy
    rw [Nat.cast_mul, Nat.cast_mul] at hz
    have hv := congrArg ZMod.val (hu_unit.mul_right_cancel hz)
    rwa [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hv
  have hsum_even : ∀ m ≤ h,
      expFamily m (2 * u) ≡ ∑ j ∈ Finset.range m, 2 ^ (2 * ((j * u) % h)) [MOD 2 ^ n - 1] := by
    intro m _
    rw [expFamily_def]
    refine modEq_sum (Finset.range m) fun j _ ↦ ?_
    have hrem : (j * (2 * u)) % n = 2 * ((j * u) % h) := by
      conv_lhs => rw [hn_eq, show j * (2 * u) = 2 * (j * u) by ring]
      exact Nat.mul_mod_mul_left 2 (j * u) h
    rw [← hrem]
    exact two_pow_mod_two_pow_sub_one_modEq n (j * (2 * u))
  by_cases hrh : r ≤ h
  · let B := (Finset.range r).image (fun j ↦ 2 * ((j * u) % h))
    have hinj_B : Set.InjOn (fun j ↦ 2 * ((j * u) % h)) (Finset.range r) := by
      intro x hx y hy hxy
      have hx' : x ∈ (Finset.range h : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr
          ((Finset.mem_range.mp (Finset.mem_coe.mp hx)).trans_le hrh))
      have hy' : y ∈ (Finset.range h : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr
          ((Finset.mem_range.mp (Finset.mem_coe.mp hy)).trans_le hrh))
      exact hinj_h hx' hy' (Nat.mul_left_cancel Nat.two_pos hxy)
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      have := Nat.mod_lt (j * u) hh_pos
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.card_image_of_injOn hinj_B, Finset.card_range]
      exact hrh
    · rw [Finset.sum_image hinj_B]
      exact hsum_even r hrh
    · rintro y _ ⟨_, hy1⟩
      rcases Finset.mem_image.mp hy1 with ⟨j, _, hj⟩
      omega
  · set m := r - h
    have hm_le : m ≤ h := by omega
    have hr_split : r = h + m := by omega
    let B₁ := (Finset.range m).image (fun j ↦ 2 * ((j * u) % h) + 1)
    let B₂ := (Finset.Ico m h).image (fun j ↦ 2 * ((j * u) % h))
    have hinj₁ : Set.InjOn (fun j ↦ 2 * ((j * u) % h) + 1) (Finset.range m) := by
      intro x hx y hy hxy
      have hx' : x ∈ (Finset.range h : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr
          ((Finset.mem_range.mp (Finset.mem_coe.mp hx)).trans_le hm_le))
      have hy' : y ∈ (Finset.range h : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr
          ((Finset.mem_range.mp (Finset.mem_coe.mp hy)).trans_le hm_le))
      exact hinj_h hx' hy' (Nat.mul_left_cancel Nat.two_pos (Nat.add_right_cancel hxy))
    have hinj₂ : Set.InjOn (fun j ↦ 2 * ((j * u) % h)) (Finset.Ico m h) := by
      intro x hx y hy hxy
      have hx' : x ∈ (Finset.range h : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_coe.mp hx)).2)
      have hy' : y ∈ (Finset.range h : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_coe.mp hy)).2)
      exact hinj_h hx' hy' (Nat.mul_left_cancel Nat.two_pos hxy)
    have hdisj : Disjoint B₁ B₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨j, _, hj⟩
      omega
    refine ⟨B₁ ∪ B₂, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · rcases Finset.mem_image.mp hx₁ with ⟨j, _, rfl⟩
        have := Nat.mod_lt (j * u) hh_pos
        exact Finset.mem_range.mpr (by omega)
      · rcases Finset.mem_image.mp hx₂ with ⟨j, _, rfl⟩
        have := Nat.mod_lt (j * u) hh_pos
        exact Finset.mem_range.mpr (by omega)
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₁,
        Finset.card_image_of_injOn hinj₂, Finset.card_range, Nat.card_Ico]
      omega
    · have hhalf : expFamily (h + m) (2 * u) ≡
          expFamily h (2 * u) + expFamily m (2 * u) [MOD 2 ^ n - 1] := by
        rw [expFamily_add_left]
        have hmul : h * (2 * u) = u * n := by rw [hn_eq]; ring
        have hpow : 2 ^ (h * (2 * u)) ≡ 1 [MOD 2 ^ n - 1] := by
          simpa [hmul, Nat.mul_mod_left] using
            two_pow_mod_two_pow_sub_one_modEq n (h * (2 * u))
        simpa using (hpow.mul_right (expFamily m (2 * u))).add_left (expFamily h (2 * u))
      have hsum_eq : (∑ j ∈ Finset.range h, 2 ^ (2 * ((j * u) % h))) +
          (∑ j ∈ Finset.range m, 2 ^ (2 * ((j * u) % h))) = ∑ x ∈ B₁ ∪ B₂, 2 ^ x := by
        rw [← Finset.sum_range_add_sum_Ico (fun j ↦ 2 ^ (2 * ((j * u) % h))) hm_le,
          Finset.sum_union hdisj, Finset.sum_image hinj₁, Finset.sum_image hinj₂]
        have hdouble : (∑ j ∈ Finset.range m, 2 ^ (2 * ((j * u) % h))) +
            (∑ j ∈ Finset.range m, 2 ^ (2 * ((j * u) % h))) =
            ∑ j ∈ Finset.range m, 2 ^ (2 * ((j * u) % h) + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← two_mul, ← pow_succ']
        rw [← hdouble]
        ring
      rw [hr_split, ← hsum_eq]
      exact hhalf.trans ((hsum_even h le_rfl).add (hsum_even m hm_le))
    · rintro y _ ⟨hy0, hy1⟩
      have hy0_B₂ : 2 * y ∈ B₂ := by
        rcases Finset.mem_union.mp hy0 with hy0₁ | hy0₂
        · rcases Finset.mem_image.mp hy0₁ with ⟨j, _, hj⟩
          omega
        · exact hy0₂
      have hy1_B₁ : 2 * y + 1 ∈ B₁ := by
        rcases Finset.mem_union.mp hy1 with hy1₁ | hy1₂
        · exact hy1₁
        · rcases Finset.mem_image.mp hy1₂ with ⟨j, _, hj⟩
          omega
      rcases Finset.mem_image.mp hy0_B₂ with ⟨j₂, hj₂_mem, hj₂_eq⟩
      rcases Finset.mem_image.mp hy1_B₁ with ⟨j₁, hj₁_mem, hj₁_eq⟩
      have hj₂_bounds := Finset.mem_Ico.mp hj₂_mem
      have hj₁_lt := Finset.mem_range.mp hj₁_mem
      have heq_mod : (j₁ * u) % h = (j₂ * u) % h := by omega
      have hj_eq := hinj_h (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hj₂_bounds.2)) heq_mod
      omega

private theorem not_inSameCyclotomicCoset_kasamiExp_gcd_two {t n l i : ℕ} (ht : 2 < t)
    (htn : 2 * t < n) (hk : Nat.gcd i n = 2) :
    ¬ InSameCyclotomicCoset n (kasamiExp t) (expFamily l i) := by
  have hn : 0 < n := by omega
  have hdvd_i : 2 ∣ i := hk ▸ Nat.gcd_dvd_left i n
  have hdvd_n : 2 ∣ n := hk ▸ Nat.gcd_dvd_right i n
  set u := i / 2
  have hi_eq : i = 2 * u := (Nat.mul_div_cancel' hdvd_i).symm
  have hgcd : Nat.gcd n (2 * u) = 2 := by rw [← hi_eq, Nat.gcd_comm, hk]
  intro hcos
  rw [hi_eq] at hcos
  set r := l % (3 * (n / 2))
  have hr_lt : r < 3 * (n / 2) := Nat.mod_lt l (by omega)
  have hper := expFamily_two_mul_mod_three_half_modEq hgcd l
  have hpop_eq : t + 1 = (expFamily r (2 * u) % (2 ^ n - 1)).popcount := by
    have hp1 := hcos.popcount_mod_eq hn
    rw [Nat.mod_eq_of_lt (kasamiExp_lt_two_pow_sub_one ht htn), popcount_kasamiExp] at hp1
    have hp2 : expFamily l (2 * u) % (2 ^ n - 1) = expFamily r (2 * u) % (2 ^ n - 1) := hper
    rwa [hp2] at hp1
  have hr_le : r ≤ n := by
    by_contra hr_gt
    have hr_split : r = n + (r - n) := by omega
    rw [hr_split, popcount_expFamily_add_two_mul hgcd (by omega)] at hpop_eq
    rcases hdvd_n with ⟨m, rfl⟩
    omega
  rcases (inSameCyclotomicCoset_iff_modEq hn).mp hcos with ⟨a₀, ha₀⟩
  set a := a₀ % n
  have ha_lt : a < n := Nat.mod_lt a₀ hn
  have hmod_a : 2 ^ a * kasamiExp t ≡ expFamily r (2 * u) [MOD 2 ^ n - 1] :=
    (((two_pow_mod_two_pow_sub_one_modEq n a₀).symm.mul_right (kasamiExp t)).trans ha₀).trans hper
  obtain ⟨A, hA_sub, hA_card, hA_sum, y, hy_lt, hy0, hy1⟩ :=
    exists_even_pair_kasami_shift ht htn hdvd_n ha_lt
  obtain ⟨B, hB_sub, hB_card, hB_sum, hB_no⟩ :=
    exists_no_even_pair_expFamily_two_mul hn hgcd hr_le
  have hAB : A = B := finset_eq_of_sum_two_pow_modEq hA_sub hB_sub (by omega) (by omega)
    (hA_sum.symm.trans (hmod_a.trans hB_sum))
  exact hB_no y hy_lt ⟨hAB ▸ hy0, hAB ▸ hy1⟩

/-- For $t > 2$, $2t < n$, $\gcd(t, n) = 1$, and any $l, i \in \mathbb{N}$ with
$\gcd(i, n) \le 2$, the Kasami exponent $K_t = 2^{2t} - 2^t + 1$ and $e(l, i)$ never lie in the
same $2$-cyclotomic coset modulo $2^n - 1$. -/
theorem not_inSameCyclotomicCoset_kasamiExp_all {t n l i : ℕ} (ht : 2 < t) (htn : 2 * t < n)
    (hcop_t : Nat.Coprime t n) (hi : Nat.gcd i n ≤ 2) :
    ¬ InSameCyclotomicCoset n (kasamiExp t) (expFamily l i) := by
  have hg_pos : 0 < Nat.gcd i n := Nat.gcd_pos_of_pos_right i (by omega)
  rcases (by omega : Nat.gcd i n = 1 ∨ Nat.gcd i n = 2) with hg1 | hg2
  · exact not_inSameCyclotomicCoset_kasamiExp_coprime ht htn hcop_t
      (Nat.coprime_iff_gcd_eq_one.mpr hg1)
  · exact not_inSameCyclotomicCoset_kasamiExp_gcd_two ht htn hg2

/-! ### Small-dimension positive witnesses -/

/-- At $t = 1$, the Welch exponent $W_1 = 2^1 + 3 = 5$ coincides with $e(2, 2)$. -/
theorem welchExp_one_eq_expFamily : welchExp 1 = expFamily 2 2 := by
  rw [welchExp_def, expFamily_succ_left 1 2, expFamily_one_left]
  omega

/-- At $t = 2$ ($n = 5$), the multiplicative inverse of $W_2 = 2^2 + 3 = 7$ modulo
$2^5 - 1 = 31$ equals $e(2, 3) = 9$. -/
theorem welchExp_two_inv_eq_expFamily :
    ((welchExp 2 : ZMod (2 ^ 5 - 1))⁻¹) = (expFamily 2 3 : ZMod (2 ^ 5 - 1)) := by
  let _ : NeZero (2 ^ 5 - 1) := ⟨by decide⟩
  have hu : IsUnit (welchExp 2 : ZMod (2 ^ 5 - 1)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (coprime_welchExp_two_pow_sub_one 2)
  have hmul : (welchExp 2 : ZMod (2 ^ 5 - 1)) * (expFamily 2 3 : ZMod (2 ^ 5 - 1)) = 1 := by
    have hw : welchExp 2 = 7 := by rw [welchExp_def]; omega
    have he : expFamily 2 3 = 9 := by rw [expFamily_succ_left 1 3, expFamily_one_left]; omega
    rw [hw, he]
    decide
  exact hu.mul_left_cancel (by rw [ZMod.mul_inv_of_unit _ hu, hmul])

/-- At $t = 2$ ($n = 5$), the Welch exponent $W_2 = 7$ is cyclotomic equivalent modulo
$2^5 - 1 = 31$ to $e(2, 3) = 9$. -/
theorem isCyclotomicEquivalent_welchExp_two :
    IsCyclotomicEquivalent 5 (welchExp 2) (expFamily 2 3) := by
  refine (isCyclotomicEquivalent_iff (by omega)).mpr (Or.inr ⟨0, ?_⟩)
  have hw : welchExp 2 = 7 := by rw [welchExp_def]; omega
  have he : expFamily 2 3 = 9 := by rw [expFamily_succ_left 1 3, expFamily_one_left]; omega
  rw [hw, he]
  decide

/-- At $t = 1$, the Kasami exponent $K_1 = 2^2 - 2^1 + 1 = 3$ coincides with the Gold exponent
$2^1 + 1 = e(2, 1)$. -/
theorem kasamiExp_one_eq_goldExp : kasamiExp 1 = goldExp 1 := by
  rw [kasamiExp_def, goldExp_def]
  omega

/-- At $(t, n) = (2, 5)$, the Kasami exponent $K_2 = 13$ lies in the same $2$-cyclotomic coset
modulo $2^5 - 1 = 31$ as $e(3, 2) = 21$ (since $2^2 \cdot 13 = 52 \equiv 21 \pmod{31}$). -/
theorem kasamiExp_two_five_witness : InSameCyclotomicCoset 5 (kasamiExp 2) (expFamily 3 2) := by
  refine (inSameCyclotomicCoset_iff_modEq (by omega)).mpr ⟨2, ?_⟩
  have hk : kasamiExp 2 = 13 := by rw [kasamiExp_def]; omega
  have he : expFamily 3 2 = 21 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, expFamily_succ_left, expFamily_succ_left,
      expFamily_one_left]
    omega
  rw [hk, he]
  decide

/-- At $n = 5$, the exponents $5, 7, 9, 25$ are represented by $e(2, 2)$, $e(3, 1)$, $e(2, 3)$,
and $e(3, 4) \bmod (2^5 - 1)$. -/
theorem kasami_five_expFamily_witnesses :
    expFamily 2 2 = 5 ∧ expFamily 3 1 = 7 ∧ expFamily 2 3 = 9 ∧
      25 ≡ expFamily 3 4 [MOD 2 ^ 5 - 1] := by
  have h1 : expFamily 2 2 = 5 := by rw [expFamily_succ_left 1 2, expFamily_one_left]; omega
  have h2 : expFamily 3 1 = 7 := by rw [expFamily_one_right]; omega
  have h3 : expFamily 2 3 = 9 := by rw [expFamily_succ_left 1 3, expFamily_one_left]; omega
  have h4 : expFamily 3 4 = 273 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, expFamily_succ_left, expFamily_succ_left,
      expFamily_one_left]
    omega
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4]
  decide

end Papers.arxiv_2211_13485

end
