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
# Cyclotomic Non-Equivalence of the Dobbertin APN Exponents

Proves that for $t > 2$ and $n = 5t$, the Dobbertin APN exponent
$D_t = 2^{4t} + 2^{3t} + 2^{2t} + 2^t - 1$ over $\mathbb{F}_{2^n}$ is never cyclotomic equivalent
modulo $2^n - 1$ to any two-parameter exponent $e(l, k)$ with $\gcd(k, n) \le 2$, covering both
the direct $2$-cyclotomic coset branch (for $\gcd(k, n) = 1$ and $\gcd(k, n) = 2$) and the
multiplicative-inverse branch (non-coprimality for even $t$, and explicit binary decomposition of
$D_{2s + 1}^{-1} \bmod (2^{5(2s + 1)} - 1)$ with mod-$t$ fiber-drop obstruction for odd
$t = 2s + 1$), together with the small-dimension positive equivalences at $t = 1$ ($n = 5$) and
$t = 2$ ($n = 10$), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.13485».not_inSameCyclotomicCoset_dobbertinExp`: for $t > 2$ and
  $\gcd(k, 5t) \le 2$, $D_t$ and $e(l, k)$ never lie in the same $2$-cyclotomic coset modulo
  $2^{5t} - 1$.
* `Papers.«arxiv-2211.13485».not_coprime_dobbertinExp_of_even`,
  `Papers.«arxiv-2211.13485».dobbertinInvRep`,
  `Papers.«arxiv-2211.13485».dobbertinExp_mul_dobbertinInvRep_modEq`,
  `Papers.«arxiv-2211.13485».coprime_dobbertinExp_iff`: coprimality characterization
  $\gcd(D_t, 2^{5t} - 1) = 1 \iff t\text{ is odd}$ ($t > 0$) and explicit multiplicative inverse
  representative `dobbertinInvRep s` of $D_{2s + 1}$ modulo $2^{5(2s + 1)} - 1$.
* `Papers.«arxiv-2211.13485».popcount_dobbertinInvRep`,
  `Papers.«arxiv-2211.13485».not_inSameCyclotomicCoset_dobbertinInvRep`,
  `Papers.«arxiv-2211.13485».not_mem_cyclotomicCoset_dobbertinExp_inv`: binary weight $5s + 4$
  and mod-$t$ fiber-drop coset non-membership for $D_{2s + 1}^{-1}$ ($s \ge 1$).
* `Papers.«arxiv-2211.13485».not_isCyclotomicEquivalent_dobbertinExp`: for $t > 2$ and
  $\gcd(k, 5t) \le 2$, $D_t$ is never cyclotomic equivalent modulo $2^{5t} - 1$ to $e(l, k)$.
* `Papers.«arxiv-2211.13485».dobbertinExp_one_modEq`,
  `Papers.«arxiv-2211.13485».isCyclotomicEquivalent_dobbertinExp_one`,
  `Papers.«arxiv-2211.13485».dobbertinExp_one_inv_eq`,
  `Papers.«arxiv-2211.13485».inSameCyclotomicCoset_dobbertinExp_two`: positive witnesses at
  $t = 1$ ($n = 5$) and $t = 2$ ($n = 10$).

## Source correspondence

* `main.tex` (`arXiv:2211.13485v1`):
  * Section 4.6, `\label{propDobbertin}` (`main.tex:1536-1635`) — Direct and inverse cyclotomic
    inequivalence of $D_t$ with $e(l, k)$ for $t > 2$ and $\gcd(k, 5t) \le 2$.
  * Section 4.6 concluding remarks (`main.tex:1637-1644`) — Inverse Dobbertin discussion and
    boundary equivalences at $t = 1$ and $t = 2$.

## Formalization notes

* Section 4.6 (`main.tex:1644`) writes $D_1^{-1} \equiv 15 \pmod{2^5 - 1} = e(1, 4)$, swapping
  the length and step parameters of $e(l, k)$ ($e(1, 4) = 1$, whereas $e(4, 1) = 15$);
  `dobbertinExp_one_inv_ne_swapped` witnesses $D_1^{-1} \not\equiv e(1, 4) \pmod{2^5 - 1}$ and
  `dobbertinExp_one_inv_eq` proves the repaired identity with $e(4, 1)$.
-/

public section

namespace Papers.arxiv_2211_13485

/-! ### Internal modular and binary-expansion helpers -/

private theorem modEq_sum_finset {ι : Type*} (s : Finset ι) {m : ℕ} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (ZMod.natCast_eq_natCast_iff (f i) (g i) m).mpr (h i hi)

private theorem mod_eq_sub_of_lt_two_mul {x n : ℕ} (h1 : n ≤ x) (h2 : x < 2 * n) :
    x % n = x - n := by
  conv_lhs => rw [show x = x - n + n by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem sum_range_two_pow_eq (m : ℕ) :
    (∑ j ∈ Finset.range m, 2 ^ j) = 2 ^ m - 1 := by
  rw [Finset.range_eq_Ico, sum_Ico_two_pow (Nat.zero_le m), pow_zero]

private theorem two_pow_self_zmod_sub_one (n : ℕ) : (2 : ZMod (2 ^ n - 1)) ^ n = 1 := by
  have hsub : ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n - 1)) = 0 := ZMod.natCast_self _
  rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    sub_eq_zero] at hsub

private theorem injOn_mul_mod_range {n k l : ℕ} (hn : 0 < n) (hl : l ≤ n)
    (hk : Nat.Coprime k n) :
    Set.InjOn (fun j ↦ (j * k) % n) (Finset.range l) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hu : IsUnit (k : ZMod n) := (ZMod.isUnit_iff_coprime k n).mpr hk
  intro i hi j hj hij
  have hi_lt : i < n := (Finset.mem_range.mp (Finset.mem_coe.mp hi)).trans_le hl
  have hj_lt : j < n := (Finset.mem_range.mp (Finset.mem_coe.mp hj)).trans_le hl
  have hmod : i * k ≡ j * k [MOD n] := hij
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul] at hmod
  have hval := congrArg ZMod.val (hu.mul_right_cancel hmod)
  rwa [ZMod.val_natCast_of_lt hi_lt, ZMod.val_natCast_of_lt hj_lt] at hval

private theorem diff_mem_prog_mod {n l k u v : ℕ} (hn : 0 < n) (hu_lt : u < n) (hv_lt : v < n)
    (hne : u ≠ v) {B : Finset ℕ}
    (hB : B = (Finset.range l).image (fun j ↦ (j * k) % n))
    (hu : u ∈ B) (hv : v ∈ B) :
    (v + n - u) % n ∈ B ∨ (u + n - v) % n ∈ B := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [hB] at hu hv ⊢
  rcases Finset.mem_image.mp hu with ⟨α, hα_mem, hα_eq⟩
  rcases Finset.mem_image.mp hv with ⟨β, hβ_mem, hβ_eq⟩
  have hα_lt : α < l := Finset.mem_range.mp hα_mem
  have hβ_lt : β < l := Finset.mem_range.mp hβ_mem
  have hαβ_ne : α ≠ β := by
    rintro rfl
    exact hne (hα_eq.symm.trans hβ_eq)
  have hα_z : (α : ZMod n) * (k : ZMod n) = (u : ZMod n) := by
    have h1 := congrArg (Nat.cast : ℕ → ZMod n) hα_eq
    rwa [ZMod.natCast_mod, Nat.cast_mul] at h1
  have hβ_z : (β : ZMod n) * (k : ZMod n) = (v : ZMod n) := by
    have h1 := congrArg (Nat.cast : ℕ → ZMod n) hβ_eq
    rwa [ZMod.natCast_mod, Nat.cast_mul] at h1
  have hn_z : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
  rcases lt_or_gt_of_ne hαβ_ne with hlt | hgt
  · left
    refine Finset.mem_image.mpr ⟨β - α, Finset.mem_range.mpr (by omega), ?_⟩
    have hcast : (((β - α) * k : ℕ) : ZMod n) = ((v + n - u : ℕ) : ZMod n) := by
      rw [Nat.cast_mul, Nat.cast_sub hlt.le, sub_mul, hβ_z, hα_z,
        Nat.cast_sub (by omega), Nat.cast_add, hn_z, add_zero]
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  · right
    refine Finset.mem_image.mpr ⟨α - β, Finset.mem_range.mpr (by omega), ?_⟩
    have hcast : (((α - β) * k : ℕ) : ZMod n) = ((u + n - v : ℕ) : ZMod n) := by
      rw [Nat.cast_mul, Nat.cast_sub hgt.le, sub_mul, hα_z, hβ_z,
        Nat.cast_sub (by omega), Nat.cast_add, hn_z, add_zero]
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval

/-! ### Shifted Dobbertin binary support modulo $2^{5t} - 1$ -/

private def dobbertinShiftSet (t a : ℕ) : Finset ℕ :=
  if a ≤ 4 * t then
    insert ((a + 4 * t) % (5 * t))
      (insert ((a + 3 * t) % (5 * t))
        (insert ((a + 2 * t) % (5 * t)) (Finset.Ico a (a + t))))
  else
    insert (a - t)
      (insert (a - 2 * t)
        (insert (a - 3 * t) (Finset.range (a - 4 * t) ∪ Finset.Ico a (5 * t))))

private lemma dobbertinShiftSet_def (t a : ℕ) :
    dobbertinShiftSet t a =
      if a ≤ 4 * t then
        insert ((a + 4 * t) % (5 * t))
          (insert ((a + 3 * t) % (5 * t))
            (insert ((a + 2 * t) % (5 * t)) (Finset.Ico a (a + t))))
      else
        insert (a - t)
          (insert (a - 2 * t)
            (insert (a - 3 * t) (Finset.range (a - 4 * t) ∪ Finset.Ico a (5 * t)))) := by rfl

private theorem dobbertinShiftSet_case1 {t a : ℕ} (ha : a < t) :
    dobbertinShiftSet t a =
      insert (a + 4 * t) (insert (a + 3 * t) (insert (a + 2 * t) (Finset.Ico a (a + t)))) := by
  rw [dobbertinShiftSet_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem dobbertinShiftSet_case2 {t a : ℕ} (h1 : t ≤ a) (h2 : a < 2 * t) :
    dobbertinShiftSet t a =
      insert (a - t) (insert (a + 3 * t) (insert (a + 2 * t) (Finset.Ico a (a + t)))) := by
  rw [dobbertinShiftSet_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
    mod_eq_sub_of_lt_two_mul (by omega) (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), show a + 4 * t - 5 * t = a - t by omega]

private theorem dobbertinShiftSet_case3 {t a : ℕ} (h1 : 2 * t ≤ a) (h2 : a < 3 * t) :
    dobbertinShiftSet t a =
      insert (a - t) (insert (a - 2 * t) (insert (a + 2 * t) (Finset.Ico a (a + t)))) := by
  rw [dobbertinShiftSet_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
    mod_eq_sub_of_lt_two_mul (by omega) (by omega),
    mod_eq_sub_of_lt_two_mul (by omega) (by omega), Nat.mod_eq_of_lt (by omega),
    show a + 4 * t - 5 * t = a - t by omega, show a + 3 * t - 5 * t = a - 2 * t by omega]

private theorem dobbertinShiftSet_case4 {t a : ℕ} (h1 : 3 * t ≤ a) (h2 : a < 4 * t) :
    dobbertinShiftSet t a =
      insert (a - t) (insert (a - 2 * t) (insert (a - 3 * t) (Finset.Ico a (a + t)))) := by
  rw [dobbertinShiftSet_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
    mod_eq_sub_of_lt_two_mul (by omega) (by omega),
    mod_eq_sub_of_lt_two_mul (by omega) (by omega),
    mod_eq_sub_of_lt_two_mul (by omega) (by omega),
    show a + 4 * t - 5 * t = a - t by omega, show a + 3 * t - 5 * t = a - 2 * t by omega,
    show a + 2 * t - 5 * t = a - 3 * t by omega]

private theorem dobbertinShiftSet_case5_eq {t : ℕ} (ht : 0 < t) :
    dobbertinShiftSet t (4 * t) =
      insert (3 * t) (insert (2 * t) (insert t (Finset.Ico (4 * t) (5 * t)))) := by
  rw [dobbertinShiftSet_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl),
    mod_eq_sub_of_lt_two_mul (by omega) (by omega),
    mod_eq_sub_of_lt_two_mul (by omega) (by omega),
    mod_eq_sub_of_lt_two_mul (by omega) (by omega),
    show 4 * t + 4 * t - 5 * t = 3 * t by omega, show 4 * t + 3 * t - 5 * t = 2 * t by omega,
    show 4 * t + 2 * t - 5 * t = t by omega, show 4 * t + t = 5 * t by omega]

private theorem dobbertinShiftSet_case5_gt {t a : ℕ} (ha : 4 * t < a) :
    dobbertinShiftSet t a =
      insert (a - t) (insert (a - 2 * t)
        (insert (a - 3 * t) (Finset.range (a - 4 * t) ∪ Finset.Ico a (5 * t)))) := by
  rw [dobbertinShiftSet_def, ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]

private theorem dobbertinShiftSet_subset_range {t a : ℕ} (ht : 0 < t) (ha : a < 5 * t) :
    dobbertinShiftSet t a ⊆ Finset.range (5 * t) := by
  rw [dobbertinShiftSet_def]
  split_ifs with hle
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_Ico] at hx
    rcases hx with rfl | rfl | rfl | ⟨_, hx2⟩
    · exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · exact Finset.mem_range.mpr (by omega)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hx
    rcases hx with rfl | rfl | rfl | hx1 | ⟨_, hx2⟩ <;> exact Finset.mem_range.mpr (by omega)

private theorem card_insert_three_of_notMem {x y z : ℕ} {S : Finset ℕ}
    (hz : z ∉ S) (hyS : y ∉ S) (hyz : y ≠ z)
    (hxS : x ∉ S) (hxy : x ≠ y) (hxz : x ≠ z) :
    (insert x (insert y (insert z S))).card = S.card + 3 ∧
      (∑ j ∈ insert x (insert y (insert z S)), 2 ^ j) =
        2 ^ x + 2 ^ y + 2 ^ z + ∑ j ∈ S, 2 ^ j := by
  have hy_not : y ∉ insert z S := by simp [hyz, hyS]
  have hx_not : x ∉ insert y (insert z S) := by simp [hxy, hxz, hxS]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
      Finset.card_insert_of_notMem hz]
  · rw [Finset.sum_insert hx_not, Finset.sum_insert hy_not, Finset.sum_insert hz]
    ring

private theorem card_and_sum_dobbertinShiftSet_le {t a : ℕ} (ht : 0 < t) (hle : a ≤ 4 * t) :
    (dobbertinShiftSet t a).card = t + 3 ∧
      (∑ j ∈ dobbertinShiftSet t a, 2 ^ j) =
        2 ^ ((a + 4 * t) % (5 * t)) + 2 ^ ((a + 3 * t) % (5 * t)) +
          2 ^ ((a + 2 * t) % (5 * t)) + ∑ j ∈ Finset.Ico a (a + t), 2 ^ j := by
  have hIco_card : (Finset.Ico a (a + t)).card = t := by simp
  by_cases h1 : a < t
  · obtain ⟨hc, hs⟩ := card_insert_three_of_notMem (S := Finset.Ico a (a + t))
      (x := a + 4 * t) (y := a + 3 * t) (z := a + 2 * t)
      (by simp; omega) (by simp; omega) (by omega) (by simp; omega) (by omega) (by omega)
    rw [dobbertinShiftSet_case1 h1, hc, hs, hIco_card,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, rfl⟩
  · by_cases h2 : a < 2 * t
    · obtain ⟨hc, hs⟩ := card_insert_three_of_notMem (S := Finset.Ico a (a + t))
        (x := a - t) (y := a + 3 * t) (z := a + 2 * t)
        (by simp; omega) (by simp; omega) (by omega) (by simp; omega) (by omega) (by omega)
      rw [dobbertinShiftSet_case2 (by omega) h2, hc, hs, hIco_card,
        mod_eq_sub_of_lt_two_mul (by omega) (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), show a + 4 * t - 5 * t = a - t by omega]
      exact ⟨rfl, rfl⟩
    · by_cases h3 : a < 3 * t
      · obtain ⟨hc, hs⟩ := card_insert_three_of_notMem (S := Finset.Ico a (a + t))
          (x := a - t) (y := a - 2 * t) (z := a + 2 * t)
          (by simp; omega) (by simp; omega) (by omega) (by simp; omega) (by omega) (by omega)
        rw [dobbertinShiftSet_case3 (by omega) h3, hc, hs, hIco_card,
          mod_eq_sub_of_lt_two_mul (by omega) (by omega),
          mod_eq_sub_of_lt_two_mul (by omega) (by omega), Nat.mod_eq_of_lt (by omega),
          show a + 4 * t - 5 * t = a - t by omega, show a + 3 * t - 5 * t = a - 2 * t by omega]
        exact ⟨rfl, rfl⟩
      · by_cases h4 : a < 4 * t
        · obtain ⟨hc, hs⟩ := card_insert_three_of_notMem (S := Finset.Ico a (a + t))
            (x := a - t) (y := a - 2 * t) (z := a - 3 * t)
            (by simp; omega) (by simp; omega) (by omega) (by simp; omega) (by omega) (by omega)
          rw [dobbertinShiftSet_case4 (by omega) h4, hc, hs, hIco_card,
            mod_eq_sub_of_lt_two_mul (by omega) (by omega),
            mod_eq_sub_of_lt_two_mul (by omega) (by omega),
            mod_eq_sub_of_lt_two_mul (by omega) (by omega),
            show a + 4 * t - 5 * t = a - t by omega,
            show a + 3 * t - 5 * t = a - 2 * t by omega,
            show a + 2 * t - 5 * t = a - 3 * t by omega]
          exact ⟨rfl, rfl⟩
        · have ha_eq : a = 4 * t := by omega
          subst ha_eq
          obtain ⟨hc, hs⟩ := card_insert_three_of_notMem (S := Finset.Ico (4 * t) (5 * t))
            (x := 3 * t) (y := 2 * t) (z := t)
            (by simp; omega) (by simp; omega) (by omega) (by simp; omega) (by omega) (by omega)
          rw [dobbertinShiftSet_case5_eq ht, hc, hs, Nat.card_Ico,
            mod_eq_sub_of_lt_two_mul (by omega) (by omega),
            mod_eq_sub_of_lt_two_mul (by omega) (by omega),
            mod_eq_sub_of_lt_two_mul (by omega) (by omega),
            show 4 * t + 4 * t - 5 * t = 3 * t by omega,
            show 4 * t + 3 * t - 5 * t = 2 * t by omega,
            show 4 * t + 2 * t - 5 * t = t by omega, show 4 * t + t = 5 * t by omega]
          exact ⟨by omega, rfl⟩

private theorem card_dobbertinShiftSet {t a : ℕ} (ht : 0 < t) (ha : a < 5 * t) :
    (dobbertinShiftSet t a).card = t + 3 := by
  by_cases hle : a ≤ 4 * t
  · exact (card_and_sum_dobbertinShiftSet_le ht hle).1
  · have hgt : 4 * t < a := by omega
    let S := Finset.range (a - 4 * t) ∪ Finset.Ico a (5 * t)
    have hdisj : Disjoint (Finset.range (a - 4 * t)) (Finset.Ico a (5 * t)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    obtain ⟨hc, _⟩ := card_insert_three_of_notMem (S := S)
      (x := a - t) (y := a - 2 * t) (z := a - 3 * t)
      (by simp [S]; omega) (by simp [S]; omega) (by omega)
      (by simp [S]; omega) (by omega) (by omega)
    rw [dobbertinShiftSet_case5_gt hgt, hc]
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ico]
    omega

private theorem two_pow_mul_dobbertinExp_modEq_sum {t a : ℕ} (ht : 0 < t) (ha : a < 5 * t) :
    2 ^ a * dobbertinExp t ≡ ∑ j ∈ dobbertinShiftSet t a, 2 ^ j [MOD 2 ^ (5 * t) - 1] := by
  have hexp : 2 ^ a * dobbertinExp t =
      2 ^ (a + 4 * t) + 2 ^ (a + 3 * t) + 2 ^ (a + 2 * t) + (2 ^ (a + t) - 2 ^ a) := by
    rw [dobbertinExp_def, Nat.mul_sub, mul_one, mul_add, mul_add, mul_add,
      ← pow_add, ← pow_add, ← pow_add, ← pow_add,
      Nat.add_sub_assoc (Nat.pow_le_pow_right (by omega) (by omega))]
  by_cases hle : a ≤ 4 * t
  · rw [(card_and_sum_dobbertinShiftSet_le ht hle).2, hexp, ← sum_Ico_two_pow (by omega)]
    exact (((two_pow_mod_two_pow_sub_one_modEq (5 * t) (a + 4 * t)).add
      (two_pow_mod_two_pow_sub_one_modEq (5 * t) (a + 3 * t))).add
      (two_pow_mod_two_pow_sub_one_modEq (5 * t) (a + 2 * t))).add_right _
  · have hgt : 4 * t < a := by omega
    let S := Finset.range (a - 4 * t) ∪ Finset.Ico a (5 * t)
    have hdisj : Disjoint (Finset.range (a - 4 * t)) (Finset.Ico a (5 * t)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    obtain ⟨_, hs⟩ := card_insert_three_of_notMem (S := S)
      (x := a - t) (y := a - 2 * t) (z := a - 3 * t)
      (by simp [S]; omega) (by simp [S]; omega) (by omega)
      (by simp [S]; omega) (by omega) (by omega)
    rw [dobbertinShiftSet_case5_gt hgt, hs]
    dsimp only [S]
    rw [Finset.sum_union hdisj, sum_range_two_pow_eq, sum_Ico_two_pow ha.le, hexp]
    have hm4 : 2 ^ (a + 4 * t) ≡ 2 ^ (a - t) [MOD 2 ^ (5 * t) - 1] := by
      simpa [mod_eq_sub_of_lt_two_mul (x := a + 4 * t) (n := 5 * t) (by omega) (by omega),
        show a + 4 * t - 5 * t = a - t by omega] using
        two_pow_mod_two_pow_sub_one_modEq (5 * t) (a + 4 * t)
    have hm3 : 2 ^ (a + 3 * t) ≡ 2 ^ (a - 2 * t) [MOD 2 ^ (5 * t) - 1] := by
      simpa [mod_eq_sub_of_lt_two_mul (x := a + 3 * t) (n := 5 * t) (by omega) (by omega),
        show a + 3 * t - 5 * t = a - 2 * t by omega] using
        two_pow_mod_two_pow_sub_one_modEq (5 * t) (a + 3 * t)
    have hm2 : 2 ^ (a + 2 * t) ≡ 2 ^ (a - 3 * t) [MOD 2 ^ (5 * t) - 1] := by
      simpa [mod_eq_sub_of_lt_two_mul (x := a + 2 * t) (n := 5 * t) (by omega) (by omega),
        show a + 2 * t - 5 * t = a - 3 * t by omega] using
        two_pow_mod_two_pow_sub_one_modEq (5 * t) (a + 2 * t)
    have htail : 2 ^ (a + t) - 2 ^ a ≡
        (2 ^ (a - 4 * t) - 1) + (2 ^ (5 * t) - 2 ^ a) [MOD 2 ^ (5 * t) - 1] := by
      have hp1 : 1 ≤ 2 ^ (a - 4 * t) := Nat.one_le_two_pow
      have hp2 : 2 ^ a ≤ 2 ^ (5 * t) := Nat.pow_le_pow_right (by omega) ha.le
      have hp3 : 2 ^ a ≤ 2 ^ (5 * t) * 2 ^ (a - 4 * t) := by
        rw [← pow_add, show 5 * t + (a - 4 * t) = a + t by omega]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hp4 : 1 ≤ 2 ^ (5 * t) := Nat.one_le_two_pow
      have hid : 2 ^ (a + t) - 2 ^ a =
          ((2 ^ (a - 4 * t) - 1) + (2 ^ (5 * t) - 2 ^ a)) +
            (2 ^ (a - 4 * t) - 1) * (2 ^ (5 * t) - 1) := by
        rw [show a + t = 5 * t + (a - 4 * t) by omega, pow_add]
        zify [hp1, hp2, hp3, hp4]
        ring
      rw [hid]
      exact Nat.add_mul_mod_self_right _ _ _
    exact (((hm4.add hm3).add hm2).add htail)

/-- For $0 < t$, the Dobbertin exponent $2^{4t} + 2^{3t} + 2^{2t} + 2^t - 1$ lies strictly below
$2^{5t} - 1$. -/
theorem dobbertinExp_lt_two_pow_sub_one {t : ℕ} (ht : 0 < t) :
    dobbertinExp t < 2 ^ (5 * t) - 1 := by
  have heq : dobbertinExp t = ∑ j ∈ dobbertinShiftSet t 0, 2 ^ j := by
    rw [(card_and_sum_dobbertinShiftSet_le ht (Nat.zero_le _)).2, zero_add, zero_add, zero_add,
      zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), sum_Ico_two_pow (Nat.zero_le t), pow_zero, dobbertinExp_def,
      Nat.add_sub_assoc Nat.one_le_two_pow]
  rw [heq]
  exact sum_two_pow_lt_two_pow_sub_one (dobbertinShiftSet_subset_range ht (by omega))
    (by rw [card_dobbertinShiftSet ht (by omega)]; omega)

private theorem exists_odd_mem_dobbertinShiftSet {t a : ℕ} (ht : 2 < t) (ha : a < 5 * t) :
    ∃ x ∈ dobbertinShiftSet t a, ¬ Even x := by
  have hpair : ∀ c : ℕ, c ∈ dobbertinShiftSet t a → c + 1 ∈ dobbertinShiftSet t a →
      ∃ x ∈ dobbertinShiftSet t a, ¬ Even x := by
    intro c hc hc1
    by_cases he : Even c
    · refine ⟨c + 1, hc1, ?_⟩
      rcases he with ⟨m, rfl⟩
      rintro ⟨q, hq⟩
      omega
    · exact ⟨c, hc, he⟩
  by_cases hle : a ≤ 4 * t
  · refine hpair a ?_ ?_ <;>
      · rw [dobbertinShiftSet_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hle)]
        simp only [Finset.mem_insert, Finset.mem_Ico]
        right; right; right; omega
  · by_cases ha1 : a + 1 < 5 * t
    · refine hpair a ?_ ?_ <;>
        · rw [dobbertinShiftSet_case5_gt (by omega)]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
          right; right; right; right; omega
    · refine hpair 0 ?_ ?_ <;>
        · rw [dobbertinShiftSet_case5_gt (by omega)]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_range]
          right; right; right; left; omega

/-! ### Direct cyclotomic coset non-membership -/

private theorem not_inSameCyclotomicCoset_dobbertinExp_gcd_two {t l k : ℕ} (ht : 2 < t)
    (hk : Nat.gcd k (5 * t) = 2) :
    ¬ InSameCyclotomicCoset (5 * t) (dobbertinExp t) (expFamily l k) := by
  set n := 5 * t
  have hn : 0 < n := by omega
  have hdvd_k : 2 ∣ k := hk ▸ Nat.gcd_dvd_left k n
  have hdvd_n : 2 ∣ n := hk ▸ Nat.gcd_dvd_right k n
  set u := k / 2
  have hk_eq : k = 2 * u := (Nat.mul_div_cancel' hdvd_k).symm
  have hgcd : Nat.gcd n (2 * u) = 2 := by rw [← hk_eq, Nat.gcd_comm, hk]
  have ht_lt_half : t + 3 < n / 2 := by omega
  intro hcos
  rw [hk_eq] at hcos
  set r := l % (3 * (n / 2))
  have hr_lt_per : r < 3 * (n / 2) := Nat.mod_lt l (by omega)
  have hper := expFamily_two_mul_mod_three_half_modEq hgcd l
  have hpop_eq : t + 3 = (expFamily r (2 * u) % (2 ^ n - 1)).popcount := by
    have hp1 := hcos.popcount_mod_eq hn
    rw [Nat.mod_eq_of_lt (dobbertinExp_lt_two_pow_sub_one (by omega)),
      popcount_dobbertinExp (by omega)] at hp1
    have hp2 : expFamily l (2 * u) % (2 ^ n - 1) = expFamily r (2 * u) % (2 ^ n - 1) := hper
    rwa [hp2] at hp1
  have hr_lt_half : r < n / 2 := by
    by_contra hr_ge
    by_cases hr1 : r = n / 2
    · rw [hr1, popcount_expFamily_half hn hgcd] at hpop_eq; omega
    · by_cases hr2 : r < n
      · have hr_split : r = n / 2 + (r - n / 2) := by omega
        rw [hr_split, popcount_expFamily_half_add hgcd (by omega)] at hpop_eq; omega
      · by_cases hr3 : r = n
        · rw [hr3, popcount_expFamily_self_two_mul hn hgcd] at hpop_eq; omega
        · have hr_split : r = n + (r - n) := by omega
          rw [hr_split, popcount_expFamily_add_two_mul hgcd (by omega)] at hpop_eq; omega
  have hr_eq : r = t + 3 := by
    rw [popcount_expFamily_two_mul_lt hgcd hr_lt_half] at hpop_eq
    exact hpop_eq.symm
  rcases (inSameCyclotomicCoset_iff_modEq hn).mp hcos with ⟨a₀, ha₀⟩
  set a := a₀ % n
  have ha_lt : a < n := Nat.mod_lt a₀ hn
  have hmod_a : 2 ^ a * dobbertinExp t ≡ expFamily (t + 3) (2 * u) [MOD 2 ^ n - 1] := by
    refine ((two_pow_mod_two_pow_sub_one_modEq n a₀).symm.mul_right (dobbertinExp t)).trans ?_
    exact ha₀.trans (hr_eq ▸ hper)
  have hcop_half : Nat.Coprime u (n / 2) := by
    have hg : 2 * Nat.gcd u (n / 2) = 2 := by
      rw [← Nat.gcd_mul_left, ← hk_eq, show 2 * (n / 2) = n by omega, hk]
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  let B := (Finset.range (t + 3)).image (fun j ↦ 2 * ((j * u) % (n / 2)))
  have hinj_u : Set.InjOn (fun j ↦ (j * u) % (n / 2)) (Finset.range (t + 3)) :=
    injOn_mul_mod_range (by omega) ht_lt_half.le hcop_half
  have hinj_B : Set.InjOn (fun j ↦ 2 * ((j * u) % (n / 2))) (Finset.range (t + 3)) :=
    fun i hi j hj hij ↦ hinj_u hi hj (Nat.mul_left_cancel Nat.two_pos hij)
  have hB_sub : B ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    have := Nat.mod_lt (j * u) (show 0 < n / 2 by omega)
    exact Finset.mem_range.mpr (by omega)
  have hB_card : B.card = t + 3 := by rw [Finset.card_image_of_injOn hinj_B, Finset.card_range]
  have hB_sum : expFamily (t + 3) (2 * u) ≡ ∑ x ∈ B, 2 ^ x [MOD 2 ^ n - 1] := by
    rw [expFamily_def, Finset.sum_image hinj_B]
    refine modEq_sum_finset (Finset.range (t + 3)) fun j _ ↦ ?_
    have hrem : (j * (2 * u)) % n = 2 * ((j * u) % (n / 2)) := by
      conv_lhs => rw [show n = 2 * (n / 2) by omega, show j * (2 * u) = 2 * (j * u) by ring]
      exact Nat.mul_mod_mul_left 2 (j * u) (n / 2)
    rw [← hrem]
    exact two_pow_mod_two_pow_sub_one_modEq n (j * (2 * u))
  have hAB : dobbertinShiftSet t a = B :=
    finset_eq_of_sum_two_pow_modEq (dobbertinShiftSet_subset_range (by omega) ha_lt) hB_sub
      (by rw [card_dobbertinShiftSet (by omega) ha_lt]; omega) (by omega)
      ((two_pow_mul_dobbertinExp_modEq_sum (by omega) ha_lt).symm.trans (hmod_a.trans hB_sum))
  obtain ⟨x, hxA, hx_odd⟩ := exists_odd_mem_dobbertinShiftSet ht ha_lt
  rw [hAB] at hxA
  rcases Finset.mem_image.mp hxA with ⟨j, _, rfl⟩
  exact hx_odd ⟨(j * u) % (n / 2), by ring⟩

private theorem not_inSameCyclotomicCoset_dobbertinExp_coprime {t l k : ℕ} (ht : 2 < t)
    (hk : Nat.Coprime k (5 * t)) :
    ¬ InSameCyclotomicCoset (5 * t) (dobbertinExp t) (expFamily l k) := by
  set n := 5 * t
  have hn : 0 < n := by omega
  intro hcos
  set r := l % n
  have hr_lt : r < n := Nat.mod_lt l hn
  have hper := expFamily_mod_modEq hn hk l
  have hr_eq : r = t + 3 := by
    have hp1 := hcos.popcount_mod_eq hn
    rw [Nat.mod_eq_of_lt (dobbertinExp_lt_two_pow_sub_one (by omega)),
      popcount_dobbertinExp (by omega)] at hp1
    have hp2 : expFamily l k % (2 ^ n - 1) = expFamily r k % (2 ^ n - 1) := hper
    rw [hp2, popcount_expFamily_mod_eq hr_lt hk] at hp1
    exact hp1.symm
  rcases (inSameCyclotomicCoset_iff_modEq hn).mp hcos with ⟨a₀, ha₀⟩
  set a := a₀ % n
  have ha_lt : a < n := Nat.mod_lt a₀ hn
  have hmod_a : 2 ^ a * dobbertinExp t ≡ expFamily (t + 3) k [MOD 2 ^ n - 1] := by
    refine ((two_pow_mod_two_pow_sub_one_modEq n a₀).symm.mul_right (dobbertinExp t)).trans ?_
    exact ha₀.trans (hr_eq ▸ hper)
  let B := (Finset.range (t + 3)).image (fun j ↦ (j * k) % n)
  have hinj : Set.InjOn (fun j ↦ (j * k) % n) (Finset.range (t + 3)) :=
    injOn_mul_mod_range hn (by omega) hk
  have hB_sub : B ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have hB_card : B.card = t + 3 := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hB_sum : expFamily (t + 3) k ≡ ∑ x ∈ B, 2 ^ x [MOD 2 ^ n - 1] := by
    rw [expFamily_def, Finset.sum_image hinj]
    exact modEq_sum_finset (Finset.range (t + 3)) fun j _ ↦
      two_pow_mod_two_pow_sub_one_modEq n (j * k)
  have hAB : dobbertinShiftSet t a = B :=
    finset_eq_of_sum_two_pow_modEq (dobbertinShiftSet_subset_range (by omega) ha_lt) hB_sub
      (by rw [card_dobbertinShiftSet (by omega) ha_lt]; omega) (by omega)
      ((two_pow_mul_dobbertinExp_modEq_sum (by omega) ha_lt).symm.trans (hmod_a.trans hB_sum))
  have h0_mem : 0 ∈ dobbertinShiftSet t a := by
    rw [hAB]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have hdiff : ∀ u v : ℕ, u < n → v < n → u ≠ v →
      u ∈ dobbertinShiftSet t a → v ∈ dobbertinShiftSet t a →
      (v + n - u) % n ∈ dobbertinShiftSet t a ∨ (u + n - v) % n ∈ dobbertinShiftSet t a := by
    intro u v hu_lt hv_lt hne hu hv
    rw [hAB] at hu hv ⊢
    exact diff_mem_prog_mod hn hu_lt hv_lt hne rfl hu hv
  by_cases h1 : a < t
  · rw [dobbertinShiftSet_case1 h1] at h0_mem
    have ha0 : a = 0 := by
      simp only [Finset.mem_insert, Finset.mem_Ico] at h0_mem
      omega
    rw [ha0] at hdiff
    have hcase := dobbertinShiftSet_case1 (a := 0) (by omega : 0 < t)
    rcases hdiff 1 (4 * t) (by omega) (by omega) (by omega)
        (by rw [hcase]; simp; omega) (by rw [hcase]; simp) with hd | hd <;>
      · rw [hcase] at hd
        have hm1 : (4 * t + n - 1) % n = 4 * t - 1 :=
          (mod_eq_sub_of_lt_two_mul (by omega) (by omega)).trans (by omega)
        have hm2 : (1 + n - 4 * t) % n = t + 1 :=
          (Nat.mod_eq_of_lt (show 1 + n - 4 * t < n by omega)).trans (by omega)
        simp only [hm1, hm2, Finset.mem_insert, Finset.mem_Ico] at hd
        omega
  · by_cases h2 : a < 2 * t
    · rw [dobbertinShiftSet_case2 (by omega) h2] at h0_mem
      have hat : a = t := by
        simp only [Finset.mem_insert, Finset.mem_Ico] at h0_mem
        omega
      rw [hat] at hdiff
      have hcase := dobbertinShiftSet_case2 (a := t) le_rfl (by omega)
      rcases hdiff (t + 1) (4 * t) (by omega) (by omega) (by omega)
          (by rw [hcase]; simp; omega) (by rw [hcase]; simp; omega) with hd | hd <;>
        · rw [hcase] at hd
          have hm1 : (4 * t + n - (t + 1)) % n = 3 * t - 1 :=
            (mod_eq_sub_of_lt_two_mul (by omega) (by omega)).trans (by omega)
          have hm2 : (t + 1 + n - 4 * t) % n = 2 * t + 1 :=
            (Nat.mod_eq_of_lt (show t + 1 + n - 4 * t < n by omega)).trans (by omega)
          simp only [hm1, hm2, Finset.mem_insert, Finset.mem_Ico] at hd
          omega
    · by_cases h3 : a < 3 * t
      · rw [dobbertinShiftSet_case3 (by omega) h3] at h0_mem
        have ha2t : a = 2 * t := by
          simp only [Finset.mem_insert, Finset.mem_Ico] at h0_mem
          omega
        rw [ha2t] at hdiff
        have hcase := dobbertinShiftSet_case3 (a := 2 * t) le_rfl (by omega)
        rcases hdiff (2 * t + 1) t (by omega) (by omega) (by omega)
            (by rw [hcase]; simp; omega) (by rw [hcase]; simp; omega) with hd | hd <;>
          · rw [hcase] at hd
            have hm1 : (t + n - (2 * t + 1)) % n = 4 * t - 1 :=
              (Nat.mod_eq_of_lt (show t + n - (2 * t + 1) < n by omega)).trans (by omega)
            have hm2 : (2 * t + 1 + n - t) % n = t + 1 :=
              (mod_eq_sub_of_lt_two_mul (by omega) (by omega)).trans (by omega)
            simp only [hm1, hm2, Finset.mem_insert, Finset.mem_Ico] at hd
            omega
      · by_cases h4 : a < 4 * t
        · rw [dobbertinShiftSet_case4 (by omega) h4] at h0_mem
          have ha3t : a = 3 * t := by
            simp only [Finset.mem_insert, Finset.mem_Ico] at h0_mem
            omega
          rw [ha3t] at hdiff
          have hcase := dobbertinShiftSet_case4 (a := 3 * t) le_rfl (by omega)
          rcases hdiff (3 * t + 1) t (by omega) (by omega) (by omega)
              (by rw [hcase]; simp; omega) (by rw [hcase]; simp; omega) with hd | hd <;>
            · rw [hcase] at hd
              have hm1 : (t + n - (3 * t + 1)) % n = 3 * t - 1 :=
                (Nat.mod_eq_of_lt (show t + n - (3 * t + 1) < n by omega)).trans (by omega)
              have hm2 : (3 * t + 1 + n - t) % n = 2 * t + 1 :=
                (mod_eq_sub_of_lt_two_mul (by omega) (by omega)).trans (by omega)
              simp only [hm1, hm2, Finset.mem_insert, Finset.mem_Ico] at hd
              omega
        · by_cases h5 : a = 4 * t
          · rw [h5, dobbertinShiftSet_case5_eq (by omega)] at h0_mem
            simp only [Finset.mem_insert, Finset.mem_Ico] at h0_mem
            omega
          · have hgt : 4 * t < a := by omega
            have hcase := dobbertinShiftSet_case5_gt hgt
            by_cases hq2 : 2 ≤ a - 4 * t
            · have h1_mem : 1 ∈ B := by
                rw [← hAB, hcase]
                simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_range]
                right; right; right; left; omega
              have hn1_mem : n - 1 ∈ B := by
                rw [← hAB, hcase]
                simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
                right; right; right; right; omega
              rcases Finset.mem_image.mp h1_mem with ⟨α, hα_mem, hα_eq⟩
              rcases Finset.mem_image.mp hn1_mem with ⟨β, hβ_mem, hβ_eq⟩
              have hα_lt : α < t + 3 := Finset.mem_range.mp hα_mem
              have hβ_lt : β < t + 3 := Finset.mem_range.mp hβ_mem
              have hα_pos : 0 < α := by
                rcases Nat.eq_zero_or_pos α with rfl | hpos
                · simp at hα_eq
                · exact hpos
              let _ : NeZero n := ⟨hn.ne'⟩
              have hu_k : IsUnit (k : ZMod n) := (ZMod.isUnit_iff_coprime k n).mpr hk
              have hsum_z : ((α + β : ℕ) : ZMod n) * (k : ZMod n) = 0 := by
                have hαz : (α : ZMod n) * (k : ZMod n) = (1 : ZMod n) := by
                  have h := congrArg (Nat.cast : ℕ → ZMod n) hα_eq
                  rwa [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
                have hβz : (β : ZMod n) * (k : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
                  have h := congrArg (Nat.cast : ℕ → ZMod n) hβ_eq
                  rwa [ZMod.natCast_mod, Nat.cast_mul] at h
                rw [Nat.cast_add, add_mul, hαz, hβz, Nat.cast_sub (by omega),
                  ZMod.natCast_self, Nat.cast_one, add_sub_cancel]
              have hzero : ((α + β : ℕ) : ZMod n) = 0 :=
                hu_k.mul_right_cancel (by rw [zero_mul, hsum_z])
              have hval := congrArg ZMod.val hzero
              rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
              omega
            · rcases hdiff (a - 3 * t) a (by omega) ha_lt (by omega)
                  (by rw [hcase]; simp) (by rw [hcase]; simp; omega) with hd | hd <;>
                · rw [hcase] at hd
                  have hm1 : (a + n - (a - 3 * t)) % n = 3 * t :=
                    (mod_eq_sub_of_lt_two_mul (by omega) (by omega)).trans (by omega)
                  have hm2 : (a - 3 * t + n - a) % n = 2 * t :=
                    (Nat.mod_eq_of_lt (show a - 3 * t + n - a < n by omega)).trans (by omega)
                  simp only [hm1, hm2, Finset.mem_insert, Finset.mem_union,
                    Finset.mem_range, Finset.mem_Ico] at hd
                  omega

/-- For $t > 2$ and any $l, k \in \mathbb{N}$ with $\gcd(k, 5t) \le 2$, the Dobbertin exponent
$D_t = 2^{4t} + 2^{3t} + 2^{2t} + 2^t - 1$ never lies in the same $2$-cyclotomic coset modulo
$2^{5t} - 1$ as $e(l, k)$. -/
theorem not_inSameCyclotomicCoset_dobbertinExp {t l k : ℕ} (ht : 2 < t)
    (hk : Nat.gcd k (5 * t) ≤ 2) :
    ¬ InSameCyclotomicCoset (5 * t) (dobbertinExp t) (expFamily l k) := by
  have hg_pos : 0 < Nat.gcd k (5 * t) := Nat.gcd_pos_of_pos_right k (by omega)
  have hg_cases : Nat.gcd k (5 * t) = 1 ∨ Nat.gcd k (5 * t) = 2 := by omega
  rcases hg_cases with hg1 | hg2
  · exact not_inSameCyclotomicCoset_dobbertinExp_coprime ht
      (Nat.coprime_iff_gcd_eq_one.mpr hg1)
  · exact not_inSameCyclotomicCoset_dobbertinExp_gcd_two ht hg2

/-! ### Multiplicative inverse of the Dobbertin exponent and fiber-drop obstruction -/

/-- For positive even $t$, the Dobbertin exponent $D_t$ is not coprime to $2^{5t} - 1$ (both are
divisible by $3$). -/
theorem not_coprime_dobbertinExp_of_even {t : ℕ} (ht0 : 0 < t) (ht : Even t) :
    ¬ Nat.Coprime (dobbertinExp t) (2 ^ (5 * t) - 1) := by
  rcases ht with ⟨m, rfl⟩
  have hpow2 : (2 : ZMod 3) ^ (m + m) = 1 := by
    rw [← two_mul, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
  have hdvd_dob : 3 ∣ dobbertinExp (m + m) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hge : 1 ≤ 2 ^ (4 * (m + m)) + 2 ^ (3 * (m + m)) + 2 ^ (2 * (m + m)) + 2 ^ (m + m) :=
      le_add_of_le_right Nat.one_le_two_pow
    rw [dobbertinExp_def, Nat.cast_sub hge]
    push_cast
    rw [pow_mul', pow_mul', pow_mul', hpow2, one_pow, one_pow, one_pow]
    decide
  have hdvd_mod : 3 ∣ 2 ^ (5 * (m + m)) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rw [pow_mul', hpow2, one_pow, sub_self]
  intro hcop
  have hdvd1 : 3 ∣ 1 := by
    rw [← Nat.coprime_iff_gcd_eq_one.mp hcop]
    exact Nat.dvd_gcd hdvd_dob hdvd_mod
  have := ht0
  omega

/-- Auxiliary base-$2$ block $2^{2s} + \sum_{j=0}^{s-1} 2^{2j + 1}$ in the binary expansion of the
inverse Dobbertin exponent for $t = 2s + 1$. -/
def dobbertinInvBlock (s : ℕ) : ℕ :=
  2 ^ (2 * s) + ∑ j ∈ Finset.range s, 2 ^ (2 * j + 1)

lemma dobbertinInvBlock_def (s : ℕ) :
    dobbertinInvBlock s = 2 ^ (2 * s) + ∑ j ∈ Finset.range s, 2 ^ (2 * j + 1) := by rfl

/-- Auxiliary $5$-term geometric sum $\sum_{r=0}^4 2^{r(2s + 1)}$ over period $2s + 1$. -/
def dobbertinPeriodSum (s : ℕ) : ℕ :=
  ∑ r ∈ Finset.range 5, 2 ^ (r * (2 * s + 1))

lemma dobbertinPeriodSum_def (s : ℕ) :
    dobbertinPeriodSum s = ∑ r ∈ Finset.range 5, 2 ^ (r * (2 * s + 1)) := by rfl

/-- Explicit canonical representative in $\{1, \dots, 2^{5(2s + 1)} - 2\}$ of the multiplicative
inverse of `dobbertinExp (2 * s + 1)` modulo $2^{5(2s + 1)} - 1$. -/
def dobbertinInvRep (s : ℕ) : ℕ :=
  dobbertinPeriodSum s * dobbertinInvBlock s - 2 ^ (5 * (2 * s + 1) - 1)

lemma dobbertinInvRep_def (s : ℕ) :
    dobbertinInvRep s =
      dobbertinPeriodSum s * dobbertinInvBlock s - 2 ^ (5 * (2 * s + 1) - 1) := by rfl

private theorem three_mul_dobbertinInvBlock (s : ℕ) :
    3 * dobbertinInvBlock s + 2 = 5 * 2 ^ (2 * s) := by
  induction s with
  | zero => rw [dobbertinInvBlock_def]; simp
  | succ s ih =>
    have hstep : dobbertinInvBlock (s + 1) = dobbertinInvBlock s + 5 * 2 ^ (2 * s) := by
      rw [dobbertinInvBlock_def, dobbertinInvBlock_def, Finset.sum_range_succ,
        show 2 * (s + 1) = 2 * s + 2 by omega, pow_add, pow_succ]
      ring
    rw [hstep, show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]
    omega

private theorem dobbertinPeriodSum_eq_expFamily (s : ℕ) :
    dobbertinPeriodSum s = expFamily 5 (2 * s + 1) := by
  rw [dobbertinPeriodSum_def, expFamily_def]

private theorem dobbertinExp_add_two_eq_periodSum (s : ℕ) :
    dobbertinExp (2 * s + 1) + 2 = dobbertinPeriodSum s := by
  have hge : 1 ≤ 2 ^ (4 * (2 * s + 1)) + 2 ^ (3 * (2 * s + 1)) +
      2 ^ (2 * (2 * s + 1)) + 2 ^ (2 * s + 1) :=
    le_add_of_le_right Nat.one_le_two_pow
  rw [dobbertinPeriodSum_def, Finset.sum_range_succ _ 4, Finset.sum_range_succ _ 3,
    Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_one,
    Nat.zero_mul, pow_zero, one_mul, dobbertinExp_def]
  zify [hge]
  ring

private theorem two_pow_le_periodSum_mul_block (s : ℕ) :
    2 ^ (5 * (2 * s + 1) - 1) ≤ dobbertinPeriodSum s * dobbertinInvBlock s := by
  have hS : 2 ^ (4 * (2 * s + 1)) ≤ dobbertinPeriodSum s := by
    rw [dobbertinPeriodSum_def]
    exact Finset.single_le_sum (f := fun r ↦ 2 ^ (r * (2 * s + 1))) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (show 4 < 5 by omega))
  have hB : 2 ^ (2 * s) ≤ dobbertinInvBlock s := by
    rw [dobbertinInvBlock_def]; omega
  calc
    2 ^ (5 * (2 * s + 1) - 1)
      = 2 ^ (4 * (2 * s + 1)) * 2 ^ (2 * s) := by
        rw [← pow_add, show 4 * (2 * s + 1) + 2 * s = 5 * (2 * s + 1) - 1 by omega]
    _ ≤ dobbertinPeriodSum s * dobbertinInvBlock s := Nat.mul_le_mul hS hB

/-- Multiplicative inverse congruence for the odd-parameter Dobbertin exponent:
$D_{2s + 1} \cdot \mathrm{dobbertinInvRep}(s) \equiv 1 \pmod{2^{5(2s + 1)} - 1}$. -/
theorem dobbertinExp_mul_dobbertinInvRep_modEq (s : ℕ) :
    dobbertinExp (2 * s + 1) * dobbertinInvRep s ≡ 1 [MOD 2 ^ (5 * (2 * s + 1)) - 1] := by
  set t := 2 * s + 1
  set n := 5 * t
  set M := 2 ^ n - 1
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
  set S : ZMod M := (dobbertinPeriodSum s : ZMod M)
  set B : ZMod M := (dobbertinInvBlock s : ZMod M)
  have hM_zero : (M : ZMod M) = 0 := ZMod.natCast_self M
  have hgeom_nat : (2 ^ t - 1) * dobbertinPeriodSum s = M := by
    rw [dobbertinPeriodSum_eq_expFamily, two_pow_sub_one_mul_expFamily]
  have hgeom : ((2 : ZMod M) ^ t - 1) * S = 0 := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod M) hgeom_nat
    rwa [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, hM_zero] at hcast
  have hpowS : ∀ r : ℕ, (2 : ZMod M) ^ (r * t) * S = S := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have htS : (2 : ZMod M) ^ t * S = S := sub_eq_zero.mp (by simpa [sub_mul] using hgeom)
      rw [add_mul, one_mul, pow_add, mul_assoc, htS, ih]
  have hS_sq : S * S = 5 * S := by
    have hsum : S * S = ∑ r ∈ Finset.range 5, (2 : ZMod M) ^ (r * t) * S := by
      simp only [S, dobbertinPeriodSum_def, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat,
        Finset.sum_mul]
      rfl
    rw [hsum, Finset.sum_congr rfl fun r _ ↦ hpowS r, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_ofNat]
  have hD : (dobbertinExp t : ZMod M) = S - 2 := by
    have h := congrArg (Nat.cast : ℕ → ZMod M) (dobbertinExp_add_two_eq_periodSum s)
    rw [Nat.cast_add, Nat.cast_ofNat] at h
    exact eq_sub_of_add_eq h
  have h3B : 3 * B = 5 * (2 : ZMod M) ^ (2 * s) - 2 := by
    have h := congrArg (Nat.cast : ℕ → ZMod M) (three_mul_dobbertinInvBlock s)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h
    push_cast at h
    exact eq_sub_of_add_eq h
  have hInv : (dobbertinInvRep s : ZMod M) = S * B - (2 : ZMod M) ^ (n - 1) := by
    rw [dobbertinInvRep_def, Nat.cast_sub (two_pow_le_periodSum_mul_block s),
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2n1_S : (2 : ZMod M) ^ (n - 1) * S = (2 : ZMod M) ^ (2 * s) * S := by
    rw [show n - 1 = 2 * s + 4 * t by omega, pow_add, mul_assoc, hpowS 4]
  have h2n1_two : (2 : ZMod M) ^ (n - 1) * 2 = 1 := by
    rw [← pow_succ, show n - 1 + 1 = n by omega, two_pow_self_zmod_sub_one n]
  rw [hD, hInv]
  calc
    (S - 2) * (S * B - (2 : ZMod M) ^ (n - 1))
      = (S * S - 2 * S) * B - ((2 : ZMod M) ^ (n - 1) * S - (2 : ZMod M) ^ (n - 1) * 2) := by
        ring
    _ = S * (3 * B) - ((2 : ZMod M) ^ (2 * s) * S - 1) := by
        rw [hS_sq, h2n1_S, h2n1_two]; ring
    _ = 2 * (((2 : ZMod M) ^ t - 1) * S) + 1 := by
        rw [h3B, show t = 2 * s + 1 from rfl, pow_succ]
        ring
    _ = 1 := by rw [hgeom, mul_zero, zero_add]

/-- For odd $t$, the Dobbertin exponent $D_t$ is coprime to $2^{5t} - 1$. -/
theorem coprime_dobbertinExp_of_odd {t : ℕ} (ht : Odd t) :
    Nat.Coprime (dobbertinExp t) (2 ^ (5 * t) - 1) := by
  rcases ht with ⟨s, rfl⟩
  set M := 2 ^ (5 * (2 * s + 1)) - 1
  have hM_pos : 0 < M := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  let _ : NeZero M := ⟨hM_pos.ne'⟩
  have hmul : (dobbertinExp (2 * s + 1) : ZMod M) * (dobbertinInvRep s : ZMod M) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ M).mpr (dobbertinExp_mul_dobbertinInvRep_modEq s)
    rwa [Nat.cast_mul, Nat.cast_one] at h
  exact (ZMod.isUnit_iff_coprime _ M).mp (isUnit_of_mul_isUnit_left (hmul.symm ▸ isUnit_one))

/-- For $0 < t$, $\gcd(D_t, 2^{5t} - 1) = 1$ if and only if $t$ is odd. -/
theorem coprime_dobbertinExp_iff {t : ℕ} (ht : 0 < t) :
    Nat.Coprime (dobbertinExp t) (2 ^ (5 * t) - 1) ↔ Odd t := by
  rcases Nat.even_or_odd t with he | ho
  · exact ⟨fun hc ↦ False.elim (not_coprime_dobbertinExp_of_even ht he hc),
      fun ho ↦ False.elim ((Nat.not_odd_iff_even.mpr he) ho)⟩
  · exact ⟨fun _ ↦ ho, fun _ ↦ coprime_dobbertinExp_of_odd ho⟩

/-- In `ZMod (2 ^ (5 * (2 * s + 1)) - 1)`, the multiplicative inverse of
`dobbertinExp (2 * s + 1)` equals `dobbertinInvRep s`. -/
theorem dobbertinExp_inv_eq_dobbertinInvRep (s : ℕ) :
    ((dobbertinExp (2 * s + 1) : ZMod (2 ^ (5 * (2 * s + 1)) - 1))⁻¹) =
      (dobbertinInvRep s : ZMod (2 ^ (5 * (2 * s + 1)) - 1)) := by
  set M := 2 ^ (5 * (2 * s + 1)) - 1
  have hM_pos : 0 < M := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  let _ : NeZero M := ⟨hM_pos.ne'⟩
  have hud : IsUnit (dobbertinExp (2 * s + 1) : ZMod M) :=
    (ZMod.isUnit_iff_coprime _ M).mpr (coprime_dobbertinExp_of_odd ⟨s, rfl⟩)
  have hmul : (dobbertinExp (2 * s + 1) : ZMod M) * (dobbertinInvRep s : ZMod M) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ M).mpr (dobbertinExp_mul_dobbertinInvRep_modEq s)
    rwa [Nat.cast_mul, Nat.cast_one] at h
  calc
    (dobbertinExp (2 * s + 1) : ZMod M)⁻¹
      = (dobbertinExp (2 * s + 1) : ZMod M)⁻¹ *
          ((dobbertinExp (2 * s + 1) : ZMod M) * (dobbertinInvRep s : ZMod M)) := by
        rw [hmul, mul_one]
    _ = ((dobbertinExp (2 * s + 1) : ZMod M)⁻¹ * (dobbertinExp (2 * s + 1) : ZMod M)) *
          (dobbertinInvRep s : ZMod M) := by ring
    _ = (dobbertinInvRep s : ZMod M) := by rw [ZMod.inv_mul_of_unit _ hud, one_mul]

private def dobbertinInvSet (s : ℕ) : Finset ℕ :=
  (Finset.range 4).image (fun r ↦ r * (2 * s + 1) + 2 * s) ∪
    (Finset.range 5 ×ˢ Finset.range s).image (fun p ↦ p.1 * (2 * s + 1) + (2 * p.2 + 1))

private lemma dobbertinInvSet_def (s : ℕ) :
    dobbertinInvSet s =
      (Finset.range 4).image (fun r ↦ r * (2 * s + 1) + 2 * s) ∪
        (Finset.range 5 ×ˢ Finset.range s).image
          (fun p ↦ p.1 * (2 * s + 1) + (2 * p.2 + 1)) := by rfl

private theorem dobbertinInvSet_props (s : ℕ) :
    dobbertinInvSet s ⊆ Finset.range (5 * (2 * s + 1)) ∧
      (dobbertinInvSet s).card = 5 * s + 4 ∧
      dobbertinInvRep s = ∑ x ∈ dobbertinInvSet s, 2 ^ x := by
  set t := 2 * s + 1
  have ht_pos : 0 < t := by omega
  let E₁ := (Finset.range 4).image (fun r ↦ r * t + 2 * s)
  let E₂ := (Finset.range 5 ×ˢ Finset.range s).image (fun p ↦ p.1 * t + (2 * p.2 + 1))
  have hmod_div : ∀ r c : ℕ, c < t → (r * t + c) % t = c ∧ (r * t + c) / t = r := by
    intro r c hc
    rw [mul_comm r t, add_comm (t * r) c, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
      Nat.add_mul_div_left _ _ ht_pos, Nat.div_eq_zero_iff.mpr (Or.inr hc), zero_add]
    exact ⟨rfl, rfl⟩
  have hinj₁ : Function.Injective (fun r : ℕ ↦ r * t + 2 * s) := by
    intro r₁ r₂ h
    have h1 := (hmod_div r₁ (2 * s) (by omega)).2
    have h2 := (hmod_div r₂ (2 * s) (by omega)).2
    dsimp only at h
    rw [← h1, ← h2, h]
  have hinj₂ : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * t + (2 * p.2 + 1))
      ((Finset.range 5 ×ˢ Finset.range s : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨r₁, j₁⟩ hp₁ ⟨r₂, j₂⟩ hp₂ h
    have hj₁ : j₁ < s := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2
    have hj₂ : j₂ < s := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2
    obtain ⟨hm1, hd1⟩ := hmod_div r₁ (2 * j₁ + 1) (by omega)
    obtain ⟨hm2, hd2⟩ := hmod_div r₂ (2 * j₂ + 1) (by omega)
    dsimp only at h
    have hr : r₁ = r₂ := by rw [← hd1, ← hd2, h]
    have hc : 2 * j₁ + 1 = 2 * j₂ + 1 := by rw [← hm1, ← hm2, h]
    exact Prod.ext hr (by omega)
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨⟨r₂, j⟩, hp, hx_eq⟩
    have hj : j < s := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have hm1 := (hmod_div r₁ (2 * s) (by omega)).1
    have hm2 := (hmod_div r₂ (2 * j + 1) (by omega)).1
    dsimp only at hx_eq
    rw [← hx_eq, hm2] at hm1
    omega
  have hsub : E₁ ∪ E₂ ⊆ Finset.range (5 * t) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨r, hr, rfl⟩
      have hr_lt : r < 4 := Finset.mem_range.mp hr
      have hrt : r * t ≤ 3 * t := Nat.mul_le_mul_right t (by omega)
      exact Finset.mem_range.mpr (by omega)
    · rcases Finset.mem_image.mp hx₂ with ⟨⟨r, j⟩, hp, rfl⟩
      have hr_lt : r < 5 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hj_lt : j < s := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      have hrt : r * t ≤ 4 * t := Nat.mul_le_mul_right t (by omega)
      dsimp only
      exact Finset.mem_range.mpr (by omega)
  have hcard : (E₁ ∪ E₂).card = 5 * s + 4 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj₁,
      Finset.card_image_of_injOn hinj₂, Finset.card_product, Finset.card_range,
      Finset.card_range, Finset.card_range, add_comm]
  have hsum : dobbertinInvRep s = ∑ x ∈ E₁ ∪ E₂, 2 ^ x := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj₁ h),
      Finset.sum_image hinj₂, Finset.sum_product, dobbertinInvRep_def,
      dobbertinPeriodSum_def, dobbertinInvBlock_def, mul_add, Finset.sum_mul, Finset.sum_mul]
    have h1 : (∑ r ∈ Finset.range 5, 2 ^ (r * (2 * s + 1)) * 2 ^ (2 * s)) =
        (∑ r ∈ Finset.range 4, 2 ^ (r * t + 2 * s)) + 2 ^ (5 * (2 * s + 1) - 1) := by
      have heq5 : (∑ r ∈ Finset.range 5, 2 ^ (r * (2 * s + 1)) * 2 ^ (2 * s)) =
          ∑ r ∈ Finset.range 5, 2 ^ (r * t + 2 * s) :=
        Finset.sum_congr rfl fun r _ ↦ (pow_add 2 (r * t) (2 * s)).symm
      rw [heq5, Finset.sum_range_succ _ 4, show 4 * t + 2 * s = 5 * (2 * s + 1) - 1 by omega]
    have h2 : (∑ x ∈ Finset.range 5,
          2 ^ (x * (2 * s + 1)) * ∑ j ∈ Finset.range s, 2 ^ (2 * j + 1)) =
        ∑ x ∈ Finset.range 5, ∑ y ∈ Finset.range s, 2 ^ (x * t + (2 * y + 1)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (pow_add 2 (r * t) (2 * j + 1)).symm
    rw [h1, h2]
    dsimp only
    omega
  rw [dobbertinInvSet_def]
  exact ⟨hsub, hcard, hsum⟩

/-- For every $s \in \mathbb{N}$, `dobbertinInvRep s` lies strictly below $2^{5(2s + 1)} - 1$. -/
theorem dobbertinInvRep_lt_two_pow_sub_one (s : ℕ) :
    dobbertinInvRep s < 2 ^ (5 * (2 * s + 1)) - 1 := by
  obtain ⟨hsub, hcard, hsum⟩ := dobbertinInvSet_props s
  rw [hsum]
  exact sum_two_pow_lt_two_pow_sub_one hsub (by omega)

/-- The canonical inverse representative `dobbertinInvRep s` has binary Hamming weight
$5s + 4$. -/
theorem popcount_dobbertinInvRep (s : ℕ) :
    (dobbertinInvRep s).popcount = 5 * s + 4 := by
  obtain ⟨_, hcard, hsum⟩ := dobbertinInvSet_props s
  rw [hsum, popcount_sum_two_pow, hcard]

/-- For $s \ge 1$ and $\gcd(k, 5(2s + 1)) = 1$, `dobbertinInvRep s` never lies in the same
$2$-cyclotomic coset modulo $2^{5(2s + 1)} - 1$ as $e(l, k)$. -/
theorem not_inSameCyclotomicCoset_dobbertinInvRep {s l k : ℕ} (hs : 1 ≤ s)
    (hk : Nat.Coprime k (5 * (2 * s + 1))) :
    ¬ InSameCyclotomicCoset (5 * (2 * s + 1)) (dobbertinInvRep s) (expFamily l k) := by
  set t := 2 * s + 1
  set n := 5 * t
  have ht_pos : 0 < t := by omega
  have hn_pos : 0 < n := by omega
  let _ : NeZero t := ⟨ht_pos.ne'⟩
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨hinv_sub, hinv_card, hinv_sum⟩ := dobbertinInvSet_props s
  intro hcos
  set l' := l % n
  have hl'_lt : l' < n := Nat.mod_lt l hn_pos
  have hper := expFamily_mod_modEq hn_pos hk l
  have hl'_eq : l' = 5 * s + 4 := by
    have hp1 := hcos.popcount_mod_eq hn_pos
    rw [Nat.mod_eq_of_lt (dobbertinInvRep_lt_two_pow_sub_one s),
      popcount_dobbertinInvRep s] at hp1
    have hp2 : expFamily l k % (2 ^ n - 1) = expFamily l' k % (2 ^ n - 1) := hper
    rw [hp2, popcount_expFamily_mod_eq hl'_lt hk] at hp1
    exact hp1.symm
  rcases (inSameCyclotomicCoset_iff_modEq hn_pos).mp hcos with ⟨a₀, ha₀⟩
  have hmod_a₀ : 2 ^ a₀ * dobbertinInvRep s ≡ expFamily l' k [MOD 2 ^ n - 1] :=
    ha₀.trans hper
  let E : Finset (ZMod n) := (dobbertinInvSet s).image (Nat.cast : ℕ → ZMod n)
  let E_shift : Finset (ZMod n) := E.image (fun z ↦ (a₀ : ZMod n) + z)
  let B : Finset (ZMod n) := (Finset.range l').image (fun j : ℕ ↦ (j : ZMod n) * (k : ZMod n))
  have hinj_cast : Set.InjOn (Nat.cast : ℕ → ZMod n) (dobbertinInvSet s) := by
    intro x hx y hy hxy
    have hx_lt : x < n := Finset.mem_range.mp (hinv_sub hx)
    have hy_lt : y < n := Finset.mem_range.mp (hinv_sub hy)
    have hv := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hv
  have hinj_B : Set.InjOn (fun j : ℕ ↦ (j : ZMod n) * (k : ZMod n)) (Finset.range l') := by
    have hu_k : IsUnit (k : ZMod n) := (ZMod.isUnit_iff_coprime k n).mpr hk
    intro i hi j hj hij
    have hi_lt : i < n := (Finset.mem_range.mp (Finset.mem_coe.mp hi)).trans hl'_lt
    have hj_lt : j < n := (Finset.mem_range.mp (Finset.mem_coe.mp hj)).trans hl'_lt
    have hv := congrArg ZMod.val (hu_k.mul_right_cancel hij)
    rwa [ZMod.val_natCast_of_lt hi_lt, ZMod.val_natCast_of_lt hj_lt] at hv
  have hE_shift_eq_B : E_shift = B := by
    have hsub1 : E_shift.image ZMod.val ⊆ Finset.range n := fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨z, _, rfl⟩
      exact Finset.mem_range.mpr (ZMod.val_lt z)
    have hsub2 : B.image ZMod.val ⊆ Finset.range n := fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨z, _, rfl⟩
      exact Finset.mem_range.mpr (ZMod.val_lt z)
    have hc1 : (E_shift.image ZMod.val).card = 5 * s + 4 := by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective n),
        Finset.card_image_of_injective _ (add_right_injective (a₀ : ZMod n)),
        Finset.card_image_of_injOn hinj_cast, hinv_card]
    have hc2 : (B.image ZMod.val).card = l' := by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective n),
        Finset.card_image_of_injOn hinj_B, Finset.card_range]
    have hsum1 : 2 ^ a₀ * dobbertinInvRep s ≡
        ∑ i ∈ E_shift.image ZMod.val, 2 ^ i [MOD 2 ^ n - 1] := by
      rw [hinv_sum, Finset.mul_sum,
        Finset.sum_image (fun _ _ _ _ h ↦ ZMod.val_injective n h),
        Finset.sum_image (fun _ _ _ _ h ↦ add_right_injective (a₀ : ZMod n) h),
        Finset.sum_image hinj_cast]
      refine modEq_sum_finset (dobbertinInvSet s) fun x _ ↦ ?_
      have hv : ((a₀ : ZMod n) + (x : ZMod n)).val = (a₀ + x) % n := by
        rw [← Nat.cast_add, ZMod.val_natCast]
      rw [← pow_add, hv]
      exact two_pow_mod_two_pow_sub_one_modEq n (a₀ + x)
    have hsum2 : expFamily l' k ≡ ∑ i ∈ B.image ZMod.val, 2 ^ i [MOD 2 ^ n - 1] := by
      rw [expFamily_def, Finset.sum_image (fun _ _ _ _ h ↦ ZMod.val_injective n h),
        Finset.sum_image hinj_B]
      refine modEq_sum_finset (Finset.range l') fun j _ ↦ ?_
      have hv : ((j : ZMod n) * (k : ZMod n)).val = (j * k) % n := by
        rw [← Nat.cast_mul, ZMod.val_natCast]
      rw [hv]
      exact two_pow_mod_two_pow_sub_one_modEq n (j * k)
    have himg := finset_eq_of_sum_two_pow_modEq hsub1 hsub2 (by omega) (by omega)
      (hsum1.symm.trans (hmod_a₀.trans hsum2))
    exact Finset.image_injective (ZMod.val_injective n) himg
  have hsdiff_B_le : (B.image (· + (k : ZMod n)) \ B).card ≤ 1 := by
    have hsub_sing : B.image (· + (k : ZMod n)) \ B ⊆ {(l' : ZMod n) * (k : ZMod n)} := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hz_in, hz_out⟩
      rcases Finset.mem_image.mp hz_in with ⟨y, hyB, rfl⟩
      rcases Finset.mem_image.mp hyB with ⟨j, hj_range, rfl⟩
      have hj_lt : j < l' := Finset.mem_range.mp hj_range
      have hstep : (j : ZMod n) * (k : ZMod n) + (k : ZMod n) =
          ((j + 1 : ℕ) : ZMod n) * (k : ZMod n) := by push_cast; ring
      rw [hstep] at hz_out ⊢
      by_cases hj1 : j + 1 < l'
      · exact False.elim (hz_out (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hj1, rfl⟩))
      · have hjl : j + 1 = l' := by omega
        rw [hjl]
        exact Finset.mem_singleton_self _
    exact (Finset.card_le_card hsub_sing).trans (by simp)
  have hsdiff_E_le : (E.image (· + (k : ZMod n)) \ E).card ≤ 1 := by
    have hinj_tr : Function.Injective (fun z : ZMod n ↦ (a₀ : ZMod n) + z) :=
      add_right_injective (a₀ : ZMod n)
    have hmap_sub : (E.image (· + (k : ZMod n)) \ E).image (fun z ↦ (a₀ : ZMod n) + z) ⊆
        B.image (· + (k : ZMod n)) \ B := by
      rw [← hE_shift_eq_B]
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rcases Finset.mem_sdiff.mp hz with ⟨hz_in, hz_out⟩
      rcases Finset.mem_image.mp hz_in with ⟨x, hxE, rfl⟩
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · refine Finset.mem_image.mpr ⟨(a₀ : ZMod n) + x,
          Finset.mem_image.mpr ⟨x, hxE, rfl⟩, by ring⟩
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨y, hyE, hy_eq⟩
        exact hz_out (hinj_tr hy_eq ▸ hyE)
    rw [← Finset.card_image_of_injective _ hinj_tr]
    exact (Finset.card_le_card hmap_sub).trans hsdiff_B_le
  let π : ZMod n →+* ZMod t := ZMod.castHom (dvd_mul_left t 5) (ZMod t)
  have hπ_form : ∀ r c : ℕ, π ((r * t + c : ℕ) : ZMod n) = (c : ZMod t) := by
    intro r c
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self t, mul_zero, zero_add]
  let P : ZMod t → Prop := fun u ↦ ∃ z ∈ E, π z = u
  have hP0 : ¬ P 0 := by
    rintro ⟨z, hzE, hz0⟩
    rcases Finset.mem_image.mp hzE with ⟨x, hx_inv, rfl⟩
    rw [dobbertinInvSet_def] at hx_inv
    rcases Finset.mem_union.mp hx_inv with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨r, _, rfl⟩
      rw [hπ_form] at hz0
      have hv := congrArg ZMod.val hz0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    · rcases Finset.mem_image.mp hx₂ with ⟨⟨r, j⟩, hp, rfl⟩
      have hj_lt : j < s := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      rw [hπ_form] at hz0
      have hv := congrArg ZMod.val hz0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
  have hP1 : P 1 := by
    refine ⟨((0 * t + (2 * 0 + 1) : ℕ) : ZMod n), ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨0 * t + (2 * 0 + 1), ?_, rfl⟩
      rw [dobbertinInvSet_def]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, rfl⟩)
    · simp
  have hfiber_ge : ∀ u : ZMod t, P u → 4 ≤ (E.filter (fun z ↦ π z = u)).card := by
    rintro u ⟨z, hzE, rfl⟩
    rcases Finset.mem_image.mp hzE with ⟨x, hx_inv, rfl⟩
    rw [dobbertinInvSet_def] at hx_inv
    rcases Finset.mem_union.mp hx_inv with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨r₀, _, rfl⟩
      let g : ℕ → ZMod n := fun r ↦ ((r * t + 2 * s : ℕ) : ZMod n)
      have hg_inj : Set.InjOn g (Finset.range 4) := by
        intro r₁ hr₁ r₂ hr₂ h
        have hr₁_lt : r₁ < 4 := Finset.mem_range.mp (Finset.mem_coe.mp hr₁)
        have hr₂_lt : r₂ < 4 := Finset.mem_range.mp (Finset.mem_coe.mp hr₂)
        have hrt₁ : r₁ * t ≤ 3 * t := Nat.mul_le_mul_right t (by omega)
        have hrt₂ : r₂ * t ≤ 3 * t := Nat.mul_le_mul_right t (by omega)
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        exact Nat.mul_right_cancel ht_pos (Nat.add_right_cancel hv)
      have hg_sub : (Finset.range 4).image g ⊆
          E.filter (fun z ↦ π z = π ((r₀ * t + 2 * s : ℕ) : ZMod n)) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨r, hr, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_image.mpr ⟨r * t + 2 * s, ?_, rfl⟩
          rw [dobbertinInvSet_def]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
        · rw [hπ_form, hπ_form]
      calc
        4 = ((Finset.range 4).image g).card := by
          rw [Finset.card_image_of_injOn hg_inj, Finset.card_range]
        _ ≤ _ := Finset.card_le_card hg_sub
    · rcases Finset.mem_image.mp hx₂ with ⟨⟨r₀, j₀⟩, hp₀, rfl⟩
      dsimp only
      have hj₀ : j₀ ∈ Finset.range s := (Finset.mem_product.mp hp₀).2
      have hj₀_lt : j₀ < s := Finset.mem_range.mp hj₀
      let g : ℕ → ZMod n := fun r ↦ ((r * t + (2 * j₀ + 1) : ℕ) : ZMod n)
      have hg_inj : Set.InjOn g (Finset.range 5) := by
        intro r₁ hr₁ r₂ hr₂ h
        have hr₁_lt : r₁ < 5 := Finset.mem_range.mp (Finset.mem_coe.mp hr₁)
        have hr₂_lt : r₂ < 5 := Finset.mem_range.mp (Finset.mem_coe.mp hr₂)
        have hrt₁ : r₁ * t ≤ 4 * t := Nat.mul_le_mul_right t (by omega)
        have hrt₂ : r₂ * t ≤ 4 * t := Nat.mul_le_mul_right t (by omega)
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        exact Nat.mul_right_cancel ht_pos (Nat.add_right_cancel hv)
      have hg_sub : (Finset.range 5).image g ⊆
          E.filter (fun z ↦ π z = π ((r₀ * t + (2 * j₀ + 1) : ℕ) : ZMod n)) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨r, hr, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_image.mpr ⟨r * t + (2 * j₀ + 1), ?_, rfl⟩
          rw [dobbertinInvSet_def]
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(r, j₀), Finset.mem_product.mpr ⟨hr, hj₀⟩, rfl⟩)
        · rw [hπ_form, hπ_form]
      have h5 : 5 ≤ (E.filter (fun z ↦ π z = π ((r₀ * t + (2 * j₀ + 1) : ℕ) : ZMod n))).card := by
        calc
          5 = ((Finset.range 5).image g).card := by
            rw [Finset.card_image_of_injOn hg_inj, Finset.card_range]
          _ ≤ _ := Finset.card_le_card hg_sub
      exact le_trans (by omega) h5
  set w : ZMod t := (k : ZMod t)
  have hcop_kt : Nat.Coprime k t := hk.coprime_dvd_right (dvd_mul_left t 5)
  have hu_w : IsUnit w := (ZMod.isUnit_iff_coprime k t).mpr hcop_kt
  rcases hu_w with ⟨u_unit, hw_eq⟩
  let z_inv : ZMod t := -(↑u_unit⁻¹ : ZMod t)
  have hz_mul : (z_inv.val : ZMod t) * w = -1 := by
    rw [ZMod.natCast_zmod_val, ← hw_eq]
    dsimp only [z_inv]
    rw [neg_mul, Units.inv_mul]
  have hstep : ∀ m : ℕ, ¬ P (1 + (m : ZMod t) * w) → ∃ u : ZMod t, P u ∧ ¬ P (u + w) := by
    intro m
    induction m with
    | zero =>
      intro h0
      rw [Nat.cast_zero, zero_mul, add_zero] at h0
      exact False.elim (h0 hP1)
    | succ m ih =>
      intro hsucc
      by_cases hm : P (1 + (m : ZMod t) * w)
      · refine ⟨1 + (m : ZMod t) * w, hm, ?_⟩
        have heq : (1 + (m : ZMod t) * w) + w = 1 + ((m + 1 : ℕ) : ZMod t) * w := by
          push_cast; ring
        rwa [heq]
      · exact ih hm
  obtain ⟨u₀, hPu₀, hnotPu₀w⟩ := hstep z_inv.val (by
    rw [hz_mul, add_neg_cancel]
    exact hP0)
  let F := E.filter (fun z ↦ π z = u₀)
  have hF_card : 4 ≤ F.card := hfiber_ge u₀ hPu₀
  have hF_sub : F.image (· + (k : ZMod n)) ⊆ E.image (· + (k : ZMod n)) \ E := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hzF, rfl⟩
    obtain ⟨hzE, hπz⟩ := Finset.mem_filter.mp hzF
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨z, hzE, rfl⟩, ?_⟩
    intro hyE
    apply hnotPu₀w
    refine ⟨z + (k : ZMod n), hyE, ?_⟩
    rw [map_add, hπz, map_natCast]
  have h4_le_1 : 4 ≤ (E.image (· + (k : ZMod n)) \ E).card := by
    calc
      4 ≤ F.card := hF_card
      _ = (F.image (· + (k : ZMod n))).card :=
        (Finset.card_image_of_injective F (add_left_injective (k : ZMod n))).symm
      _ ≤ (E.image (· + (k : ZMod n)) \ E).card := Finset.card_le_card hF_sub
  omega

/-- For odd $t > 2$ and $\gcd(k, 5t) \le 2$, $e(l, k)$ never lies in the $2$-cyclotomic coset of
$D_t^{-1}$ modulo $2^{5t} - 1$. -/
theorem not_mem_cyclotomicCoset_dobbertinExp_inv {t l k : ℕ} (ht : 2 < t) (hodd : Odd t)
    (hk : Nat.gcd k (5 * t) ≤ 2) :
    (expFamily l k : ZMod (2 ^ (5 * t) - 1)) ∉
      ZMod.cyclotomicCoset (2 ^ (5 * t) - 1) 2
        ((dobbertinExp t : ZMod (2 ^ (5 * t) - 1))⁻¹) := by
  rcases hodd with ⟨s, rfl⟩
  have hs : 1 ≤ s := by omega
  have hcop : Nat.Coprime k (5 * (2 * s + 1)) := by
    have hg_pos : 0 < Nat.gcd k (5 * (2 * s + 1)) := Nat.gcd_pos_of_pos_right k (by omega)
    have hnot2 : Nat.gcd k (5 * (2 * s + 1)) ≠ 2 := by
      intro h2
      have hdvd := Nat.gcd_dvd_right k (5 * (2 * s + 1))
      rw [h2] at hdvd
      omega
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  rw [dobbertinExp_inv_eq_dobbertinInvRep s, ← inSameCyclotomicCoset_def]
  exact not_inSameCyclotomicCoset_dobbertinInvRep hs hcop

/-! ### Complete Dobbertin cyclotomic non-equivalence and small-$t$ witnesses -/

/-- For $t > 2$ and any $l, k \in \mathbb{N}$ with $\gcd(k, 5t) \le 2$, the Dobbertin APN exponent
$D_t = 2^{4t} + 2^{3t} + 2^{2t} + 2^t - 1$ over $\mathbb{F}_{2^{5t}}$ is never cyclotomic
equivalent modulo $2^{5t} - 1$ to $e(l, k)$. -/
theorem not_isCyclotomicEquivalent_dobbertinExp {t l k : ℕ} (ht : 2 < t)
    (hk : Nat.gcd k (5 * t) ≤ 2) :
    ¬ IsCyclotomicEquivalent (5 * t) (dobbertinExp t) (expFamily l k) := by
  rw [isCyclotomicEquivalent_def]
  rintro (hcos | ⟨hcop, hmem⟩)
  · exact not_inSameCyclotomicCoset_dobbertinExp ht hk hcos
  · have hodd : Odd t := (coprime_dobbertinExp_iff (by omega)).mp hcop
    exact not_mem_cyclotomicCoset_dobbertinExp_inv ht hodd hk hmem

/-- At $t = 1$ ($n = 5$), $e(4, 4) = 4369 \equiv 29 = D_1 \pmod{2^5 - 1}$. -/
theorem dobbertinExp_one_modEq :
    expFamily 4 4 ≡ dobbertinExp 1 [MOD 2 ^ 5 - 1] := by
  rw [expFamily_eq_div (by omega), dobbertinExp_def]
  decide

/-- At $t = 1$ ($n = 5$), $D_1$ and $e(4, 4)$ lie in the same $2$-cyclotomic coset modulo
$2^5 - 1$. -/
theorem inSameCyclotomicCoset_dobbertinExp_one :
    InSameCyclotomicCoset 5 (dobbertinExp 1) (expFamily 4 4) := by
  rw [inSameCyclotomicCoset_iff_modEq (by omega)]
  exact ⟨0, by simpa using dobbertinExp_one_modEq.symm⟩

/-- At $t = 1$ ($n = 5$), $D_1$ is cyclotomic equivalent modulo $2^5 - 1$ to $e(4, 4)$. -/
theorem isCyclotomicEquivalent_dobbertinExp_one :
    IsCyclotomicEquivalent 5 (dobbertinExp 1) (expFamily 4 4) :=
  inSameCyclotomicCoset_dobbertinExp_one.isCyclotomicEquivalent

/-- At $t = 1$ ($n = 5$), the multiplicative inverse of $D_1 = 29$ modulo $2^5 - 1 = 31$ equals
$e(4, 1) = 15$. -/
theorem dobbertinExp_one_inv_eq :
    ((dobbertinExp 1 : ZMod (2 ^ 5 - 1))⁻¹) = (expFamily 4 1 : ZMod (2 ^ 5 - 1)) := by
  have h := dobbertinExp_inv_eq_dobbertinInvRep 0
  have hrep : dobbertinInvRep 0 = expFamily 4 1 := by
    rw [dobbertinInvRep_def, dobbertinPeriodSum_def, dobbertinInvBlock_def, expFamily_one_right]
    decide
  simpa [hrep] using h

/-- At $t = 1$ ($n = 5$), $D_1^{-1} \equiv 15 \pmod{2^5 - 1}$ is not congruent to the
parameter-swapped value $e(1, 4) = 1$. -/
theorem dobbertinExp_one_inv_ne_swapped :
    ((dobbertinExp 1 : ZMod (2 ^ 5 - 1))⁻¹) ≠ (expFamily 1 4 : ZMod (2 ^ 5 - 1)) := by
  rw [dobbertinExp_one_inv_eq, expFamily_one_right, expFamily_one_left]
  decide

/-- At $t = 2$ ($n = 10$), $e(9, 2) \equiv 426 \pmod{2^{10} - 1}$. -/
theorem expFamily_nine_two_modEq :
    expFamily 9 2 ≡ 426 [MOD 2 ^ 10 - 1] := by
  rw [expFamily_eq_div (by omega)]
  decide

/-- At $t = 2$ ($n = 10$), $D_2 = 339$ and $e(9, 2)$ lie in the same $2$-cyclotomic coset modulo
$2^{10} - 1$ (via $2^7 \cdot 339 \equiv 426 \equiv e(9, 2) \pmod{1023}$). -/
theorem inSameCyclotomicCoset_dobbertinExp_two :
    InSameCyclotomicCoset 10 (dobbertinExp 2) (expFamily 9 2) := by
  rw [inSameCyclotomicCoset_iff_modEq (by omega)]
  refine ⟨7, ?_⟩
  rw [dobbertinExp_def, expFamily_eq_div (by omega)]
  decide

/-- At $t = 2$ ($n = 10$), $D_2$ is cyclotomic equivalent modulo $2^{10} - 1$ to $e(9, 2)$. -/
theorem isCyclotomicEquivalent_dobbertinExp_two :
    IsCyclotomicEquivalent 10 (dobbertinExp 2) (expFamily 9 2) :=
  inSameCyclotomicCoset_dobbertinExp_two.isCyclotomicEquivalent

end Papers.arxiv_2211_13485

end
