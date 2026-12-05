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
# Cyclotomic Non-Equivalence for Even and Odd Niho Exponents

Proves that neither the even-parameter Niho exponent $2^t + 2^{t/2} - 1$ ($t > 2$ even,
$n = 2t + 1$) nor the odd-parameter Niho exponent $2^t + 2^{(3t + 1)/2} - 1$ ($t > 1$ odd,
$n = 2t + 1$), nor their multiplicative inverses modulo $2^n - 1$, are cyclotomic equivalent to
any two-parameter exponent $e(l, k)$ with $\gcd(k, n) = 1$, together with the boundary
equivalences at $t = 2$ ($n = 5$) and $t = 1$ ($n = 3$), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.13485».evenNihoExp_mul_trinomial_modEq`,
  `Papers.«arxiv-2211.13485».coprime_evenNihoExp_two_pow_sub_one`,
  `Papers.«arxiv-2211.13485».oddNihoExp_mul_trinomial_modEq`,
  `Papers.«arxiv-2211.13485».coprime_oddNihoExp_two_pow_sub_one`: trinomial product congruences
  modulo $2^{2t + 1} - 1$ and coprimality of even and odd Niho exponents with $2^{2t + 1} - 1$.
* `Papers.«arxiv-2211.13485».not_inSameCyclotomicCoset_evenNihoExp`,
  `Papers.«arxiv-2211.13485».not_mem_cyclotomicCoset_evenNihoExp_inv`,
  `Papers.«arxiv-2211.13485».not_isCyclotomicEquivalent_evenNihoExp`,
  `Papers.«arxiv-2211.13485».not_isCyclotomicEquivalent_evenNihoExp_inv`: cyclotomic
  non-equivalence of the even Niho exponent and its inverse with $e((t + 2)/2, i)$ (and general
  $e(l, i)$) for even $t > 2$ and $\gcd(i, 2t + 1) = 1$.
* `Papers.«arxiv-2211.13485».not_inSameCyclotomicCoset_oddNihoExp`,
  `Papers.«arxiv-2211.13485».not_mem_cyclotomicCoset_oddNihoExp_inv`,
  `Papers.«arxiv-2211.13485».not_isCyclotomicEquivalent_oddNihoExp`: cyclotomic non-equivalence
  of the odd Niho exponent and its inverse with $e(l, k)$ for odd $t > 1$ and
  $\gcd(k, 2t + 1) = 1$.
* `Papers.«arxiv-2211.13485».evenNihoExp_two_eq_expFamily`,
  `Papers.«arxiv-2211.13485».evenNihoExp_two_inv_mem_coset`,
  `Papers.«arxiv-2211.13485».oddNihoExp_one_eq_expFamily`,
  `Papers.«arxiv-2211.13485».isCyclotomicEquivalent_oddNihoExp_one`: boundary equivalences at
  $t = 2$ ($n = 5$) and $t = 1$ ($n = 3$).

## Source correspondence

* `main.tex` (`arXiv:2211.13485v1`):
  * Section 4.4, `\label{propNiho_even}` (`main.tex:1234-1375`), `\label{propNiho_even_inv}`
    (`main.tex:1376-1425`) — Even Niho direct and inverse cyclotomic non-equivalence and $t = 2$
    boundary witnesses.
  * Section 4.5, `\label{propNiho_odd}` (`main.tex:1427-1490`), `\label{propNiho_odd_inv}`
    (`main.tex:1492-1534`) — Odd Niho direct and inverse cyclotomic non-equivalence and $t = 1$
    boundary witnesses.
-/

public section

namespace Papers.arxiv_2211_13485

/-! ### Trinomial identities and coprimality of Niho exponents -/

private theorem coprime_two_two_pow_sub_one_pos {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  intro hdvd
  have h1 : 2 ∣ 2 ^ n - (2 ^ n - 1) := Nat.dvd_sub (dvd_pow_self 2 hn.ne') hdvd
  have hge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [show 2 ^ n - (2 ^ n - 1) = 1 by omega] at h1
  omega

private theorem coprime_three_two_pow_odd_sub_one (m : ℕ) :
    Nat.Coprime 3 (2 ^ (2 * m + 1) - 1) := by
  have hcop : Nat.Coprime 2 (2 * m + 1) := Nat.coprime_two_left.mpr ⟨m, by omega⟩
  rw [Nat.coprime_iff_gcd_eq_one, show (3 : ℕ) = 2 ^ 2 - 1 from rfl,
    Nat.pow_sub_one_gcd_pow_sub_one, Nat.coprime_iff_gcd_eq_one.mp hcop, pow_one]

private theorem coprime_mod_left_of_coprime {k n : ℕ} (hn : 0 < n) (hk : Nat.Coprime k n) :
    Nat.Coprime (k % n) n := by
  let _ : NeZero n := ⟨hn.ne'⟩
  refine (ZMod.isUnit_iff_coprime (k % n) n).mp ?_
  rw [ZMod.natCast_mod]
  exact (ZMod.isUnit_iff_coprime k n).mpr hk

private theorem coprime_of_mul_modEq_three_mul_two_pow {m d b e : ℕ}
    (h : d * b ≡ 3 * 2 ^ e [MOD 2 ^ (2 * m + 1) - 1]) :
    Nat.Coprime d (2 ^ (2 * m + 1) - 1) := by
  set M := 2 ^ (2 * m + 1) - 1
  have hM_pos : 0 < M := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  let _ : NeZero M := ⟨hM_pos.ne'⟩
  have hcop_rhs : Nat.Coprime (3 * 2 ^ e) M :=
    (coprime_three_two_pow_odd_sub_one m).mul_left
      ((coprime_two_two_pow_sub_one_pos (by omega)).pow_left e)
  have hu_rhs : IsUnit ((3 * 2 ^ e : ℕ) : ZMod M) :=
    (ZMod.isUnit_iff_coprime _ M).mpr hcop_rhs
  have heq : (d : ZMod M) * (b : ZMod M) = ((3 * 2 ^ e : ℕ) : ZMod M) := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr h
  exact (ZMod.isUnit_iff_coprime d M).mp (isUnit_of_mul_isUnit_left (heq ▸ hu_rhs))

/-- For even $t$, multiplying the even Niho exponent $2^t + 2^{t/2} - 1$ by
$2^{t + 1} + 2^{t/2} + 1$ yields $3 \cdot 2^{3(t/2)}$ modulo $2^{2t + 1} - 1$. -/
theorem evenNihoExp_mul_trinomial_modEq {t : ℕ} (ht : Even t) :
    evenNihoExp t * (2 ^ (t + 1) + 2 ^ (t / 2) + 1) ≡
      3 * 2 ^ (3 * (t / 2)) [MOD 2 ^ (2 * t + 1) - 1] := by
  obtain ⟨q, hq⟩ := ht
  have ht_eq : t = 2 * q := by omega
  rw [ht_eq, evenNihoExp_def, show 2 * q / 2 = q by omega,
    show 2 * (2 * q) + 1 = 4 * q + 1 by omega]
  set X := 2 ^ q
  have h2q : 2 ^ (2 * q) = X ^ 2 := by rw [← pow_mul, mul_comm]
  have h2q1 : 2 ^ (2 * q + 1) = 2 * X ^ 2 := by rw [pow_succ, h2q, mul_comm]
  have h3q : 2 ^ (3 * q) = X ^ 3 := by rw [← pow_mul, mul_comm]
  have h4q1 : 2 ^ (4 * q + 1) = 2 * X ^ 4 := by
    rw [pow_succ, show 4 * q = q * 4 by omega, pow_mul, mul_comm]
  have hX2 : 1 ≤ X ^ 2 + X := by have := Nat.one_le_two_pow (n := q); omega
  have hX4 : 1 ≤ 2 * X ^ 4 := h4q1 ▸ Nat.one_le_two_pow
  rw [h2q, h2q1, h3q, h4q1, show (X ^ 2 + X - 1) * (2 * X ^ 2 + X + 1) =
    3 * X ^ 3 + (2 * X ^ 4 - 1) by zify [hX2, hX4]; ring]
  exact Nat.add_mod_right _ _

/-- For even $t$, the even Niho exponent $2^t + 2^{t/2} - 1$ is coprime to $2^{2t + 1} - 1$. -/
theorem coprime_evenNihoExp_two_pow_sub_one {t : ℕ} (ht : Even t) :
    Nat.Coprime (evenNihoExp t) (2 ^ (2 * t + 1) - 1) :=
  coprime_of_mul_modEq_three_mul_two_pow (evenNihoExp_mul_trinomial_modEq ht)

/-- For odd $t$, multiplying the odd Niho exponent $2^t + 2^{(3t + 1)/2} - 1$ by
$2^t + 2^{(t - 1)/2} + 1$ yields $3 \cdot 2^{(3t - 1)/2}$ modulo $2^{2t + 1} - 1$. -/
theorem oddNihoExp_mul_trinomial_modEq {t : ℕ} (ht : Odd t) :
    oddNihoExp t * (2 ^ t + 2 ^ ((t - 1) / 2) + 1) ≡
      3 * 2 ^ ((3 * t - 1) / 2) [MOD 2 ^ (2 * t + 1) - 1] := by
  obtain ⟨s, rfl⟩ := ht
  rw [oddNihoExp_def, show (3 * (2 * s + 1) + 1) / 2 = 3 * s + 2 by omega,
    show (2 * s + 1 - 1) / 2 = s by omega, show (3 * (2 * s + 1) - 1) / 2 = 3 * s + 1 by omega,
    show 2 * (2 * s + 1) + 1 = 4 * s + 3 by omega]
  set X := 2 ^ s
  have h2s1 : 2 ^ (2 * s + 1) = 2 * X ^ 2 := by
    rw [pow_succ, show 2 * s = s * 2 by omega, pow_mul, mul_comm]
  have h3s1 : 2 ^ (3 * s + 1) = 2 * X ^ 3 := by
    rw [pow_succ, show 3 * s = s * 3 by omega, pow_mul, mul_comm]
  have h3s2 : 2 ^ (3 * s + 2) = 4 * X ^ 3 := by
    rw [show 3 * s + 2 = (3 * s + 1) + 1 by omega, pow_succ, h3s1]; ring
  have h4s3 : 2 ^ (4 * s + 3) = 8 * X ^ 4 := by
    rw [show 4 * s + 3 = s * 4 + 3 by omega, pow_add, pow_mul]; ring
  have hsub1 : 1 ≤ 2 * X ^ 2 + 4 * X ^ 3 := by
    rw [← h2s1, ← h3s2]; have := Nat.one_le_two_pow (n := 2 * s + 1); omega
  have hsub2 : 1 ≤ 8 * X ^ 4 := h4s3 ▸ Nat.one_le_two_pow
  rw [h2s1, h3s2, h3s1, h4s3, show (2 * X ^ 2 + 4 * X ^ 3 - 1) * (2 * X ^ 2 + X + 1) =
    3 * (2 * X ^ 3) + (X + 1) * (8 * X ^ 4 - 1) by zify [hsub1, hsub2]; ring]
  exact Nat.add_mul_mod_self_right _ _ _

/-- For odd $t$, the odd Niho exponent $2^t + 2^{(3t + 1)/2} - 1$ is coprime to
$2^{2t + 1} - 1$. -/
theorem coprime_oddNihoExp_two_pow_sub_one {t : ℕ} (ht : Odd t) :
    Nat.Coprime (oddNihoExp t) (2 ^ (2 * t + 1) - 1) :=
  coprime_of_mul_modEq_three_mul_two_pow (oddNihoExp_mul_trinomial_modEq ht)

/-! ### Direct cyclotomic coset non-membership for the even Niho exponent -/

private theorem modEq_sum_finset {ι : Type*} (s : Finset ι) {m : ℕ} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (ZMod.natCast_eq_natCast_iff (f i) (g i) m).mpr (h i hi)

private theorem natCast_eq_of_lt_zmod {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private theorem image_mod_subset_range {α : Type*} (s : Finset α) (f : α → ℕ) {n : ℕ}
    (hn : 0 < n) : (s.image fun x ↦ f x % n) ⊆ Finset.range n := fun _ hr ↦ by
  rcases Finset.mem_image.mp hr with ⟨_, _, rfl⟩; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)

private theorem injOn_mul_mod_range {n k l : ℕ} (hn : 0 < n) (hl : l ≤ n)
    (hk : Nat.Coprime k n) : Set.InjOn (fun j ↦ (j * k) % n) (Finset.range l) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hu : IsUnit (k : ZMod n) := (ZMod.isUnit_iff_coprime k n).mpr hk
  intro x hx y hy hxy
  have hmod : ((x * k : ℕ) : ZMod n) = ((y * k : ℕ) : ZMod n) :=
    (ZMod.natCast_eq_natCast_iff _ _ n).mpr hxy
  rw [Nat.cast_mul, Nat.cast_mul] at hmod
  exact natCast_eq_of_lt_zmod ((Finset.mem_range.mp (Finset.mem_coe.mp hx)).trans_le hl)
    ((Finset.mem_range.mp (Finset.mem_coe.mp hy)).trans_le hl) (hu.mul_right_cancel hmod)

private theorem expFamily_modEq_sum_image {n l k : ℕ} (hn : 0 < n) (hl : l ≤ n)
    (hk : Nat.Coprime k n) :
    expFamily l k ≡
      ∑ r ∈ (Finset.range l).image (fun j ↦ (j * k) % n), 2 ^ r [MOD 2 ^ n - 1] := by
  rw [expFamily_def, Finset.sum_image (injOn_mul_mod_range hn hl hk)]
  exact modEq_sum_finset (Finset.range l) fun j _ ↦ two_pow_mod_two_pow_sub_one_modEq n (j * k)

private theorem two_mul_sum_range_ring {R : Type*} [CommRing R] (m : ℕ) :
    2 * (∑ j ∈ Finset.range m, (j : R)) = (m : R) * ((m : R) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private theorem two_pow_self_zmod_sub_one (n : ℕ) : (2 : ZMod (2 ^ n - 1)) ^ n = 1 := by
  have hsub : ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n - 1)) = 0 := ZMod.natCast_self _
  rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    sub_eq_zero] at hsub

private theorem diff_one_mem_prog_mod {n l i x : ℕ} (hn : 2 ≤ n) {B : Finset ℕ}
    (hB : B = (Finset.range l).image (fun j ↦ (j * i) % n))
    (hxB : x ∈ B) (hyB : x + 1 ∈ B) : 1 ∈ B ∨ n - 1 ∈ B := by
  let _ : NeZero n := ⟨by omega⟩
  rw [hB] at hxB hyB ⊢
  rcases Finset.mem_image.mp hxB with ⟨α, hα_mem, hα_eq⟩
  rcases Finset.mem_image.mp hyB with ⟨β, hβ_mem, hβ_eq⟩
  have hα_lt : α < l := Finset.mem_range.mp hα_mem
  have hβ_lt : β < l := Finset.mem_range.mp hβ_mem
  have hα_ne : α ≠ β := by rintro rfl; omega
  have hα_z : (α : ZMod n) * (i : ZMod n) = (x : ZMod n) := by
    simpa [ZMod.natCast_mod, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod n) hα_eq
  have hβ_z : (β : ZMod n) * (i : ZMod n) = ((x + 1 : ℕ) : ZMod n) := by
    simpa [ZMod.natCast_mod, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod n) hβ_eq
  rcases lt_or_gt_of_ne hα_ne with hlt | hgt
  · left
    refine Finset.mem_image.mpr ⟨β - α, Finset.mem_range.mpr (by omega), ?_⟩
    have hcast : (((β - α) * i : ℕ) : ZMod n) = (1 : ZMod n) := by
      rw [Nat.cast_mul, Nat.cast_sub hlt.le, sub_mul, hβ_z, hα_z]; push_cast; ring
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_one'' (by omega)] at hval
  · right
    refine Finset.mem_image.mpr ⟨α - β, Finset.mem_range.mpr (by omega), ?_⟩
    have hn_self : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
    have hcast : (((α - β) * i : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_mul, Nat.cast_sub hgt.le, sub_mul, hα_z, hβ_z,
        Nat.cast_sub (by omega), hn_self, Nat.cast_add, Nat.cast_one]; ring
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hval

/-- For even $t > 2$ and $\gcd(i, 2t + 1) = 1$, the even Niho exponent $2^t + 2^{t/2} - 1$ never
lies in the $2$-cyclotomic coset of $e((t + 2)/2, i)$ modulo $2^{2t + 1} - 1$. -/
theorem not_inSameCyclotomicCoset_evenNihoExp {t i : ℕ} (ht2 : 2 < t) (ht : Even t)
    (hi : Nat.Coprime i (2 * t + 1)) :
    ¬ InSameCyclotomicCoset (2 * t + 1) (evenNihoExp t) (expFamily ((t + 2) / 2) i) := by
  obtain ⟨q, hq⟩ := ht
  have ht_eq : t = 2 * q := by omega
  have hq2 : 2 ≤ q := by omega
  set n := 4 * q + 1
  have hn_eq : 2 * t + 1 = n := by omega
  have hn_pos : 0 < n := by omega
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  rw [hn_eq] at hi ⊢
  rw [show (t + 2) / 2 = q + 1 by omega]
  intro hcos
  rcases (inSameCyclotomicCoset_iff_modEq hn_pos).mp hcos with ⟨a₀, ha₀⟩
  set a := a₀ % n
  have ha_lt : a < n := Nat.mod_lt a₀ hn_pos
  set i' := i % n
  have hi'_lt : i' < n := Nat.mod_lt i hn_pos
  have hi'_cop : Nat.Coprime i' n := coprime_mod_left_of_coprime hn_pos hi
  have hi'_pos : 0 < i' := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hi'_cop; omega
  have hcong : 2 ^ a * evenNihoExp t ≡ expFamily (q + 1) i' [MOD 2 ^ n - 1] :=
    (((two_pow_mod_two_pow_sub_one_modEq n a₀).symm.mul_right _).trans ha₀).trans
      (expFamily_step_mod_modEq n (q + 1) i)
  set B := (Finset.range (q + 1)).image (fun j ↦ (j * i') % n) with hB_def
  have hB_sub : B ⊆ Finset.range n := image_mod_subset_range _ _ hn_pos
  have hB_inj : Set.InjOn (fun j ↦ (j * i') % n) (Finset.range (q + 1)) :=
    injOn_mul_mod_range hn_pos (by omega) hi'_cop
  have hB_card : B.card = q + 1 := by rw [Finset.card_image_of_injOn hB_inj, Finset.card_range]
  have hB_cong : expFamily (q + 1) i' ≡ ∑ r ∈ B, 2 ^ r [MOD 2 ^ n - 1] :=
    expFamily_modEq_sum_image hn_pos (by omega) hi'_cop
  have h0_mem_B : 0 ∈ B := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have hi'_mem_B : i' ∈ B :=
    Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp [Nat.mod_eq_of_lt hi'_lt]⟩
  have h2i'_mem_B : (2 * i') % n ∈ B :=
    Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr (by omega), rfl⟩
  by_cases hcase1 : a + 2 * q < n
  · set A := insert (a + 2 * q) (Finset.Ico a (a + q))
    have hnot_mem : a + 2 * q ∉ Finset.Ico a (a + q) := by simp only [Finset.mem_Ico]; omega
    have hA_sub : A ⊆ Finset.range n := fun x hx ↦ by
      simp only [A, Finset.mem_insert, Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    have hA_card : A.card = q + 1 := by
      rw [Finset.card_insert_of_notMem hnot_mem, Nat.card_Ico]; omega
    have hA_sum : ∑ x ∈ A, 2 ^ x = 2 ^ a * evenNihoExp t := by
      rw [Finset.sum_insert hnot_mem, sum_Ico_two_pow (by omega), ht_eq, evenNihoExp_def,
        show 2 * q / 2 = q by omega, Nat.mul_sub, mul_add, mul_one, ← pow_add, ← pow_add,
        Nat.add_sub_assoc (Nat.pow_le_pow_right (by omega) (by omega))]
    have hAB : A = B := finset_eq_of_sum_two_pow_modEq hA_sub hB_sub (by omega) (by omega)
      (by rw [hA_sum]; exact hcong.trans hB_cong)
    have ha0 : a = 0 := by
      have hm := hAB ▸ h0_mem_B; simp only [A, Finset.mem_insert, Finset.mem_Ico] at hm; omega
    have hA0 : A = insert (2 * q) (Finset.range q) := by ext x; simp [A, ha0]
    have h2sumA : 2 * (∑ x ∈ A, (x : ZMod n)) = (q : ZMod n) * ((q : ZMod n) + 3) := by
      have h2q_not : 2 * q ∉ Finset.range q := by simp only [Finset.mem_range]; omega
      rw [hA0, Finset.sum_insert h2q_not, mul_add, two_mul_sum_range_ring]; push_cast; ring
    have h2sumB : 2 * (∑ x ∈ B, (x : ZMod n)) =
        (q : ZMod n) * (((q : ZMod n) + 1) * (i' : ZMod n)) := by
      rw [hB_def, Finset.sum_image hB_inj]
      have hmod_sum : (∑ j ∈ Finset.range (q + 1), (((j * i') % n : ℕ) : ZMod n)) =
          (∑ j ∈ Finset.range (q + 1), (j : ZMod n)) * (i' : ZMod n) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [ZMod.natCast_mod, Nat.cast_mul]
      rw [hmod_sum, ← mul_assoc, two_mul_sum_range_ring]; push_cast; ring
    have hq_eq : (q : ZMod n) * ((q : ZMod n) + 3) =
        (q : ZMod n) * (((q : ZMod n) + 1) * (i' : ZMod n)) := by rw [← h2sumA, ← h2sumB, hAB]
    have hn0 : 4 * (q : ZMod n) + 1 = 0 := by
      have hself : ((4 * q + 1 : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
      push_cast at hself; exact hself
    have h3i_z : (3 : ZMod n) * (i' : ZMod n) = (11 : ZMod n) := by
      linear_combination 16 * hq_eq + ((4 * (q : ZMod n) + 3) * i' - (4 * q + 11)) * hn0
    have h3i_mod : (3 * i') % n = 11 % n :=
      (ZMod.natCast_eq_natCast_iff _ _ n).mp (by simpa [Nat.cast_mul] using h3i_z)
    have hi'_in_A : i' = 2 * q ∨ i' < q := by
      have hm : i' ∈ A := hAB ▸ hi'_mem_B
      rwa [hA0, Finset.mem_insert, Finset.mem_range] at hm
    have h2i'_in_A : (2 * i') % n = 2 * q ∨ (2 * i') % n < q := by
      have hm : (2 * i') % n ∈ A := hAB ▸ h2i'_mem_B
      rwa [hA0, Finset.mem_insert, Finset.mem_range] at hm
    rcases hq2.eq_or_lt with h2q | hq3
    · subst h2q; change (3 * i') % 9 = 11 % 9 at h3i_mod; omega
    · rw [Nat.mod_eq_of_lt (show 11 < n by omega)] at h3i_mod
      have hdiv_lt : 3 * i' / n < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hdiv_eq : n * (3 * i' / n) + 11 = 3 * i' := by
        have h := Nat.div_add_mod (3 * i') n; rwa [h3i_mod] at h
      generalize 3 * i' / n = d at hdiv_lt hdiv_eq
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
      · omega
      · obtain ⟨rfl, hi'12⟩ : q = 6 ∧ i' = 12 := by omega
        rw [hi'12] at h2i'_in_A
        change (2 * 12) % 25 = 12 ∨ (2 * 12) % 25 < 6 at h2i'_in_A; omega
      · omega
  · by_cases hcase2 : a + q < n
    · set k' := a + 2 * q - n
      set A := insert k' (Finset.Ico a (a + q))
      have hk'_not : k' ∉ Finset.Ico a (a + q) := by simp only [Finset.mem_Ico]; omega
      have hA_sub : A ⊆ Finset.range n := fun x hx ↦ by
        simp only [A, Finset.mem_insert, Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
      have hA_card : A.card = q + 1 := by
        rw [Finset.card_insert_of_notMem hk'_not, Nat.card_Ico]; omega
      have hA_cong : 2 ^ a * evenNihoExp t ≡ ∑ x ∈ A, 2 ^ x [MOD 2 ^ n - 1] := by
        rw [Finset.sum_insert hk'_not, sum_Ico_two_pow (by omega), ht_eq, evenNihoExp_def,
          show 2 * q / 2 = q by omega, Nat.mul_sub, mul_add, mul_one, ← pow_add, ← pow_add,
          Nat.add_sub_assoc (Nat.pow_le_pow_right (by omega) (by omega))]
        have hrem : (a + 2 * q) % n = k' := by
          rw [show a + 2 * q = k' + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact (hrem ▸ two_pow_mod_two_pow_sub_one_modEq n (a + 2 * q)).add_right _
      have hAB : A = B := finset_eq_of_sum_two_pow_modEq hA_sub hB_sub (by omega) (by omega)
        (hA_cong.symm.trans (hcong.trans hB_cong))
      have hk'0 : k' = 0 := by
        have hm := hAB ▸ h0_mem_B; simp only [A, Finset.mem_insert, Finset.mem_Ico] at hm; omega
      have ha_val : a = 2 * q + 1 := by omega
      have hx1_A : 2 * q + 1 ∈ B := hAB ▸ Finset.mem_insert_of_mem (Finset.mem_Ico.mpr (by omega))
      have hx2_A : 2 * q + 2 ∈ B := hAB ▸ Finset.mem_insert_of_mem (Finset.mem_Ico.mpr (by omega))
      rcases diff_one_mem_prog_mod (by omega) hB_def hx1_A hx2_A with h1B | hn1B <;>
      · rw [← hAB] at ‹_›
        simp only [A, hk'0, ha_val, Finset.mem_insert, Finset.mem_Ico] at ‹_›; omega
    · set k' := a + q - n
      set A := Finset.range k' ∪ insert (k' + q) (Finset.Ico a n)
      have hkq_not_Ico : k' + q ∉ Finset.Ico a n := by simp only [Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range k') (insert (k' + q) (Finset.Ico a n)) := by
        rw [Finset.disjoint_left]; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      have hA_sub : A ⊆ Finset.range n := fun x hx ↦ by
        simp only [A, Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          at hx ⊢; omega
      have hA_card : A.card = q + 1 := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_range,
          Finset.card_insert_of_notMem hkq_not_Ico, Nat.card_Ico]; omega
      have hA_cong : 2 ^ a * evenNihoExp t ≡ ∑ x ∈ A, 2 ^ x [MOD 2 ^ n - 1] := by
        let M := 2 ^ n - 1
        let _ : NeZero M := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn_pos.ne')).ne'⟩
        rw [← ZMod.natCast_eq_natCast_iff]
        have hsum_A : ∑ x ∈ A, 2 ^ x = (2 ^ k' - 1) + (2 ^ (k' + q) + (2 ^ n - 2 ^ a)) := by
          rw [Finset.sum_union hdisj, ← expFamily_one_right k', expFamily_def]
          have hr : (∑ j ∈ Finset.range k', 2 ^ (j * 1)) = ∑ j ∈ Finset.range k', 2 ^ j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [mul_one]
          rw [hr, Finset.sum_insert hkq_not_Ico, sum_Ico_two_pow ha_lt.le]
        rw [hsum_A, ht_eq, evenNihoExp_def, show 2 * q / 2 = q by omega]
        have h1 : 1 ≤ 2 ^ (2 * q) + 2 ^ q :=
          le_trans Nat.one_le_two_pow (Nat.le_add_left (2 ^ q) (2 ^ (2 * q)))
        have h2a_le : 2 ^ a ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) ha_lt.le
        have h2n_z : (2 : ZMod M) ^ n = 1 := two_pow_self_zmod_sub_one n
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_add, Nat.cast_add,
          Nat.cast_sub (Nat.one_le_two_pow (n := k')), Nat.cast_add, Nat.cast_sub h2a_le]
        push_cast
        have hp1 : (2 : ZMod M) ^ a * (2 : ZMod M) ^ (2 * q) = (2 : ZMod M) ^ (k' + q) := by
          rw [← pow_add, show a + 2 * q = n + (k' + q) by omega, pow_add, h2n_z, one_mul]
        have hp2 : (2 : ZMod M) ^ a * (2 : ZMod M) ^ q = (2 : ZMod M) ^ k' := by
          rw [← pow_add, show a + q = n + k' by omega, pow_add, h2n_z, one_mul]
        rw [mul_sub, mul_add, mul_one, hp1, hp2, h2n_z]; ring
      have hAB : A = B := finset_eq_of_sum_two_pow_modEq hA_sub hB_sub (by omega) (by omega)
        (hA_cong.symm.trans (hcong.trans hB_cong))
      have hu_i' : IsUnit (i' : ZMod n) := (ZMod.isUnit_iff_coprime i' n).mpr hi'_cop
      rcases (show k' = 0 ∨ k' = 1 ∨ 2 ≤ k' by omega) with hk'0 | hk'1 | hk'2
      · have h0_mem_A : 0 ∈ A := hAB ▸ h0_mem_B
        simp only [A, hk'0, Finset.range_zero, Finset.empty_union, Finset.mem_insert,
          Finset.mem_Ico] at h0_mem_A; omega
      · have ha_val : a = 3 * q + 2 := by omega
        have hq1_mem_B : q + 1 ∈ B :=
          hAB ▸ Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl (by omega)))
        rcases Finset.mem_image.mp hq1_mem_B with ⟨γ, hγ_r, hγ_eq⟩
        have hγ_lt : γ < q + 1 := Finset.mem_range.mp hγ_r
        rcases hq2.eq_or_lt with h2q | hq3
        · subst h2q
          change i' < 9 at hi'_lt
          change Nat.Coprime i' 9 at hi'_cop
          rcases (show γ = 0 ∨ γ = 1 ∨ γ = 2 by omega) with rfl | rfl | rfl
          · simp at hγ_eq
          · have hi3 : i' = 3 := by change (1 * i') % 9 = 3 at hγ_eq; omega
            rw [hi3] at hi'_cop; revert hi'_cop; decide
          · have hi6 : i' = 6 := by change (2 * i') % 9 = 3 at hγ_eq; omega
            rw [hi6] at hi'_cop; revert hi'_cop; decide
        · have h4q_mem_B : 4 * q ∈ B := hAB ▸ Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_Ico.mpr (by omega)))
          have h4qm1_mem_B : 4 * q - 1 ∈ B := hAB ▸ Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_Ico.mpr (by omega)))
          rcases Finset.mem_image.mp h4q_mem_B with ⟨α, hα_r, hα_eq⟩
          rcases Finset.mem_image.mp h4qm1_mem_B with ⟨β, hβ_r, hβ_eq⟩
          have hα_lt : α < q + 1 := Finset.mem_range.mp hα_r
          have hβ_lt : β < q + 1 := Finset.mem_range.mp hβ_r
          have hn_self : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
          have hα_z : (α : ZMod n) * i' = -1 := by
            have h1 := congrArg (Nat.cast : ℕ → ZMod n) hα_eq
            rwa [ZMod.natCast_mod, Nat.cast_mul, show (4 * q : ℕ) = n - 1 by omega,
              Nat.cast_sub (by omega), hn_self, zero_sub, Nat.cast_one] at h1
          have hβ_z : (β : ZMod n) * i' = -2 := by
            have h1 := congrArg (Nat.cast : ℕ → ZMod n) hβ_eq
            rwa [ZMod.natCast_mod, Nat.cast_mul, show (4 * q - 1 : ℕ) = n - 2 by omega,
              Nat.cast_sub (by omega), hn_self, zero_sub, Nat.cast_ofNat] at h1
          have hγ_z : (γ : ZMod n) * i' = ((q + 1 : ℕ) : ZMod n) := by
            simpa [ZMod.natCast_mod, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod n) hγ_eq
          have hβ_2α : β = 2 * α := by
            refine natCast_eq_of_lt_zmod (n := n) (by omega) (by omega) <|
              hu_i'.mul_right_cancel
                (by rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, hα_z, hβ_z]; ring)
          have hsum_gt : q < α + γ := by
            by_contra hle
            have hmem : ((α + γ) * i') % n ∈ B :=
              Finset.mem_image.mpr ⟨α + γ, Finset.mem_range.mpr (by omega), rfl⟩
            have hcast : (((α + γ) * i' : ℕ) : ZMod n) = (q : ZMod n) := by
              rw [Nat.cast_mul, Nat.cast_add, add_mul, hα_z, hγ_z]; push_cast; ring
            have hv := congrArg ZMod.val hcast
            rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
            rw [hv, ← hAB] at hmem
            simp only [A, hk'1, ha_val, Finset.mem_union, Finset.mem_range,
              Finset.mem_insert, Finset.mem_Ico] at hmem; omega
          have hα_lt_γ : α < γ := by omega
          have hdiff_mem : ((γ - α) * i') % n ∈ B :=
            Finset.mem_image.mpr ⟨γ - α, Finset.mem_range.mpr (by omega), rfl⟩
          have hcast_d : (((γ - α) * i' : ℕ) : ZMod n) = ((q + 2 : ℕ) : ZMod n) := by
            rw [Nat.cast_mul, Nat.cast_sub hα_lt_γ.le, sub_mul, hγ_z, hα_z, Nat.cast_add,
              Nat.cast_one, Nat.cast_add, Nat.cast_ofNat]; ring
          have hv_d := congrArg ZMod.val hcast_d
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv_d
          rw [hv_d, ← hAB] at hdiff_mem
          simp only [A, hk'1, ha_val, Finset.mem_union, Finset.mem_range,
            Finset.mem_insert, Finset.mem_Ico] at hdiff_mem; omega
      · have h1_mem_B : 1 ∈ B := hAB ▸ Finset.mem_union_left _ (Finset.mem_range.mpr hk'2)
        have hn1_mem_B : n - 1 ∈ B := hAB ▸ Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_Ico.mpr (by omega)))
        rcases Finset.mem_image.mp h1_mem_B with ⟨α, hα_r, hα_eq⟩
        rcases Finset.mem_image.mp hn1_mem_B with ⟨β, hβ_r, hβ_eq⟩
        have hα_lt : α < q + 1 := Finset.mem_range.mp hα_r
        have hβ_lt : β < q + 1 := Finset.mem_range.mp hβ_r
        have hα_pos : 0 < α := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hα_eq
        have hn_self : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
        have hsum_z : ((α + β : ℕ) : ZMod n) = (0 : ℕ) := by
          rw [Nat.cast_zero]; apply hu_i'.mul_right_cancel
          have hα_z := congrArg (Nat.cast : ℕ → ZMod n) hα_eq
          have hβ_z := congrArg (Nat.cast : ℕ → ZMod n) hβ_eq
          rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at hα_z
          rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub hn_pos, hn_self,
            zero_sub, Nat.cast_one] at hβ_z
          rw [Nat.cast_add, add_mul, hα_z, hβ_z, zero_mul, add_neg_cancel]
        have := natCast_eq_of_lt_zmod (by omega) hn_pos hsum_z; omega

/-- Generalization of even Niho coset non-membership to all lengths $l \in \mathbb{N}$: for even
$t > 2$ and $\gcd(i, 2t + 1) = 1$, $2^t + 2^{t/2} - 1$ never lies in the $2$-cyclotomic coset of
$e(l, i)$ modulo $2^{2t + 1} - 1$. -/
theorem not_inSameCyclotomicCoset_evenNihoExp_all {t l i : ℕ} (ht2 : 2 < t) (ht : Even t)
    (hi : Nat.Coprime i (2 * t + 1)) :
    ¬ InSameCyclotomicCoset (2 * t + 1) (evenNihoExp t) (expFamily l i) := by
  intro hcos
  set n := 2 * t + 1
  have hn_pos : 0 < n := by omega
  have hcos' : InSameCyclotomicCoset n (evenNihoExp t) (expFamily (l % n) i) :=
    hcos.trans hn_pos ((inSameCyclotomicCoset_iff_modEq hn_pos).mpr
      ⟨0, by simpa using expFamily_mod_modEq hn_pos hi l⟩)
  have hlt : evenNihoExp t < 2 ^ n - 1 := by
    rw [evenNihoExp_def]
    have h0 : 1 ≤ 2 ^ (2 * t) := Nat.one_le_two_pow
    have h1 : 2 ^ t < 2 ^ (2 * t) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 2 ^ (t / 2) < 2 ^ (2 * t) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h4 : 2 ^ (2 * t) + 2 ^ (2 * t) = 2 ^ n := by rw [← two_mul, ← pow_succ']
    omega
  have hpop := hcos'.popcount_mod_eq hn_pos
  rw [Nat.mod_eq_of_lt hlt, popcount_evenNihoExp,
    popcount_expFamily_mod_eq (Nat.mod_lt l hn_pos) hi] at hpop
  exact not_inSameCyclotomicCoset_evenNihoExp ht2 ht hi (hpop ▸ hcos')

/-! ### Unified inverse coset non-membership for even and odd Niho exponents -/

private theorem three_mul_sum_Ico_even_pow_ring {R : Type*} [CommRing R] {a b : ℕ} (hab : a ≤ b) :
    3 * (∑ j ∈ Finset.Ico a b, (2 : R) ^ (2 * j)) =
      (2 : R) ^ (2 * b) - (2 : R) ^ (2 * a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      mul_add, ih (by omega), show 2 * (a + d + 1) = 2 * (a + d) + 2 by omega, pow_add]
    ring

private def leftEndpoints {n : ℕ} (S : Finset (ZMod n)) : Finset (ZMod n) :=
  S.filter fun x ↦ x - 1 ∉ S

private theorem leftEndpoints_image_add_mul {n : ℕ} (a₀ s d₀ : ZMod n) (hsd : d₀ * s = 1)
    (J : Finset (ZMod n)) :
    leftEndpoints (J.image fun y ↦ a₀ + y * s) =
      (J.filter fun y ↦ y - d₀ ∉ J).image fun y ↦ a₀ + y * s := by
  have hinj : Function.Injective (fun y : ZMod n ↦ a₀ + y * s) := fun y₁ y₂ h ↦ by
    dsimp only at h
    exact sub_eq_zero.mp (by linear_combination (y₁ - y₂) * hsd.symm + d₀ * h)
  ext x
  simp only [leftEndpoints, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨y, hyJ, rfl⟩, hnot⟩
    refine ⟨y, ⟨hyJ, fun hyd ↦ hnot ⟨y - d₀, hyd, ?_⟩⟩, rfl⟩
    linear_combination -hsd
  · rintro ⟨y, ⟨hyJ, hyd⟩, rfl⟩
    refine ⟨⟨y, hyJ, rfl⟩, fun ⟨z, hzJ, hz_eq⟩ ↦ hyd ?_⟩
    have hshift : a₀ + (y - d₀) * s = a₀ + z * s := by linear_combination -hsd - hz_eq
    exact hinj hshift ▸ hzJ

private theorem mem_range_cast_iff_val_lt {n l : ℕ} [NeZero n] (hl : l ≤ n) (z : ZMod n) :
    z ∈ (Finset.range l).image (Nat.cast : ℕ → ZMod n) ↔ z.val < l := by
  constructor
  · rintro hz; rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    rw [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hj).trans_le hl)]
    exact Finset.mem_range.mp hj
  · exact fun hz ↦ Finset.mem_image.mpr ⟨z.val, Finset.mem_range.mpr hz, ZMod.natCast_zmod_val z⟩

private theorem filter_sub_notMem_range_cast {n l : ℕ} [NeZero n] (hl : l < n)
    (d₀ : ZMod n) (hd_pos : 1 ≤ d₀.val) :
    ((Finset.range l).image (Nat.cast : ℕ → ZMod n)).filter
        (fun y ↦ y - d₀ ∉ (Finset.range l).image (Nat.cast : ℕ → ZMod n)) =
      (Finset.Ico (d₀.val - (n - l)) (min l d₀.val)).image (Nat.cast : ℕ → ZMod n) := by
  set d := d₀.val
  have hd_lt : d < n := ZMod.val_lt d₀
  have hd_cast : ((d : ℕ) : ZMod n) = d₀ := ZMod.natCast_zmod_val d₀
  have hn_self : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
  ext y
  simp only [Finset.mem_filter, mem_range_cast_iff_val_lt hl.le, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨hy_lt, hy_not⟩
    set j := y.val
    have hj_cast : ((j : ℕ) : ZMod n) = y := ZMod.natCast_zmod_val y
    refine ⟨j, ⟨?_, ?_⟩, hj_cast⟩
    · by_contra hlt_low; apply hy_not
      rw [show y - d₀ = ((n + j - d : ℕ) : ZMod n) by
        rw [← hj_cast, ← hd_cast, Nat.cast_sub (by omega), Nat.cast_add, hn_self, zero_add],
        ZMod.val_natCast_of_lt (by omega)]; omega
    · by_contra hge_min; apply hy_not
      rw [show y - d₀ = ((j - d : ℕ) : ZMod n) by
        rw [← hj_cast, ← hd_cast, Nat.cast_sub (by omega)],
        ZMod.val_natCast_of_lt (by omega)]; omega
  · rintro ⟨j, ⟨hj_lo, hj_hi⟩, rfl⟩
    have hj_lt_l : j < l := by omega
    rw [ZMod.val_natCast_of_lt (hj_lt_l.trans hl)]
    refine ⟨hj_lt_l, ?_⟩
    rw [show (j : ZMod n) - d₀ = ((n + j - d : ℕ) : ZMod n) by
      rw [← hd_cast, Nat.cast_sub (by omega), Nat.cast_add, hn_self, zero_add],
      ZMod.val_natCast_of_lt (by omega)]; omega

private theorem ap_leftEndpoints_card_eq_three {n l : ℕ} (hl4 : 4 ≤ l) (hnl4 : 4 ≤ n - l)
    (a₀ s : ZMod n) (hs : IsUnit s) {S : Finset (ZMod n)}
    (hS : S = (Finset.range l).image fun j : ℕ ↦ a₀ + (j : ZMod n) * s)
    (hcard : (leftEndpoints S).card = 3) :
    ∃ c : ZMod n, leftEndpoints S = {c - s, c, c + s} ∧
      ((3 : ZMod n) * s = 1 ∨ (3 : ZMod n) * s = -1) := by
  have hl_lt : l < n := by omega
  let _ : NeZero n := ⟨by omega⟩
  let _ : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  rcases hs with ⟨u, rfl⟩
  let d₀ : ZMod n := ↑(u⁻¹)
  have hsd : d₀ * (u : ZMod n) = 1 := by simp [d₀]
  have hd0_ne : d₀ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hsd, h0, zero_mul])
  have hd_pos : 1 ≤ d₀.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero d₀).mpr hd0_ne)
  have hd_lt : d₀.val < n := ZMod.val_lt d₀
  have hS_comp : S = ((Finset.range l).image (Nat.cast : ℕ → ZMod n)).image
      (fun y : ZMod n ↦ a₀ + y * (u : ZMod n)) := by rw [hS, Finset.image_image]; rfl
  have hLE : leftEndpoints S =
      (Finset.Ico (d₀.val - (n - l)) (min l d₀.val)).image
        (fun j : ℕ ↦ a₀ + (j : ZMod n) * (u : ZMod n)) := by
    rw [hS_comp, leftEndpoints_image_add_mul a₀ (u : ZMod n) d₀ hsd,
      filter_sub_notMem_range_cast hl_lt d₀ hd_pos, Finset.image_image]; rfl
  have hinj_Ico : Set.InjOn (fun j : ℕ ↦ a₀ + (j : ZMod n) * (u : ZMod n))
      (Finset.Ico (d₀.val - (n - l)) (min l d₀.val)) := by
    intro i hi j hj hij; dsimp only at hij
    have hi_lt : i < n := by have := (Finset.mem_Ico.mp (Finset.mem_coe.mp hi)).2; omega
    have hj_lt : j < n := by have := (Finset.mem_Ico.mp (Finset.mem_coe.mp hj)).2; omega
    exact natCast_eq_of_lt_zmod hi_lt hj_lt <| sub_eq_zero.mp <| by
      linear_combination ((i : ZMod n) - j) * hsd.symm + d₀ * hij
  have hlen : min l d₀.val - (d₀.val - (n - l)) = 3 := by
    rwa [hLE, Finset.card_image_of_injOn hinj_Ico, Nat.card_Ico] at hcard
  rcases (show d₀.val = 3 ∨ d₀.val = n - 3 by omega) with hd3 | hdn3
  · classical
    have hd_eq3 : d₀ = (3 : ZMod n) := by
      have h1 := ZMod.natCast_zmod_val d₀; rw [hd3] at h1; exact h1.symm
    refine ⟨a₀ + (u : ZMod n), ?_, Or.inl (hd_eq3 ▸ hsd)⟩
    rw [hLE, show d₀.val - (n - l) = 0 by omega, show min l d₀.val = 3 by omega,
      show Finset.Ico 0 3 = ({0, 1, 2} : Finset ℕ) by decide,
      Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    congr 1; · push_cast; ring
    congr 1; · push_cast; ring
    congr 1; push_cast; ring
  · classical
    have hn_self : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
    have hd_eq_neg3 : d₀ = -(3 : ZMod n) := by
      have h1 := ZMod.natCast_zmod_val d₀
      rw [hdn3, Nat.cast_sub (by omega), hn_self, zero_sub] at h1; exact h1.symm
    have h3u : (3 : ZMod n) * (u : ZMod n) = -1 := by
      linear_combination -hsd + (u : ZMod n) * hd_eq_neg3
    have hIco_eq : Finset.Ico (l - 3) l = ({l - 3, l - 2, l - 1} : Finset ℕ) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    refine ⟨a₀ + ((l - 2 : ℕ) : ZMod n) * (u : ZMod n), ?_, Or.inr h3u⟩
    rw [hLE, show d₀.val - (n - l) = l - 3 by omega, show min l d₀.val = l by omega, hIco_eq,
      Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    have hc1 : ((l - 3 : ℕ) : ZMod n) = ((l - 2 : ℕ) : ZMod n) - 1 := by
      rw [show l - 3 = (l - 2) - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
    have hc2 : ((l - 1 : ℕ) : ZMod n) = ((l - 2 : ℕ) : ZMod n) + 1 := by
      rw [show l - 1 = (l - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
    congr 1; · rw [hc1]; ring
    congr 2; rw [hc2]; ring

private theorem three_Ico_leftEndpoints {n a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (ha₁ : 1 ≤ a₁) (hb₁ : a₁ < b₁) (ha₂ : b₁ < a₂) (hb₂ : a₂ < b₂)
    (ha₃ : b₂ < a₃) (hb₃ : a₃ < b₃) (hn : b₃ ≤ n) :
    let U : Finset ℕ := Finset.Ico a₁ b₁ ∪ Finset.Ico a₂ b₂ ∪ Finset.Ico a₃ b₃
    let S : Finset (ZMod n) := U.image (Nat.cast : ℕ → ZMod n)
    S.card = (b₁ - a₁) + (b₂ - a₂) + (b₃ - a₃) ∧
      leftEndpoints S = {(a₁ : ZMod n), (a₂ : ZMod n), (a₃ : ZMod n)} ∧
      (leftEndpoints S).card = 3 := by
  let _ : NeZero n := ⟨by omega⟩
  intro U S
  have hU_sub : U ⊆ Finset.range n := fun k hk ↦ by
    simp only [U, Finset.mem_union, Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
  have hinj_U : Set.InjOn (Nat.cast : ℕ → ZMod n) U := fun i hi j hj hij ↦
    natCast_eq_of_lt_zmod (Finset.mem_range.mp (hU_sub (Finset.mem_coe.mp hi)))
      (Finset.mem_range.mp (hU_sub (Finset.mem_coe.mp hj))) hij
  have hd12 : Disjoint (Finset.Ico a₁ b₁) (Finset.Ico a₂ b₂) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_Ico]; omega
  have hd123 : Disjoint (Finset.Ico a₁ b₁ ∪ Finset.Ico a₂ b₂) (Finset.Ico a₃ b₃) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hS_card : S.card = (b₁ - a₁) + (b₂ - a₂) + (b₃ - a₃) := by
    rw [Finset.card_image_of_injOn hinj_U, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12, Nat.card_Ico, Nat.card_Ico, Nat.card_Ico]
  have hmem_S : ∀ k < n, (k : ZMod n) ∈ S ↔ k ∈ U := fun k hk ↦
    ⟨fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨j, hjU, hj_eq⟩
      rwa [← natCast_eq_of_lt_zmod (Finset.mem_range.mp (hU_sub hjU)) hk hj_eq],
     fun hkU ↦ Finset.mem_image.mpr ⟨k, hkU, rfl⟩⟩
  have hLE_eq : leftEndpoints S = {(a₁ : ZMod n), (a₂ : ZMod n), (a₃ : ZMod n)} := by
    ext x
    simp only [leftEndpoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxS, hx_not⟩
      rcases Finset.mem_image.mp hxS with ⟨k, hkU, rfl⟩
      have hk_pos : 1 ≤ k := by simp only [U, Finset.mem_union, Finset.mem_Ico] at hkU; omega
      have hk_lt : k < n := Finset.mem_range.mp (hU_sub hkU)
      rw [← Nat.cast_one, ← Nat.cast_sub hk_pos, hmem_S (k - 1) (by omega)] at hx_not
      simp only [U, Finset.mem_union, Finset.mem_Ico] at hkU hx_not
      rcases (show k = a₁ ∨ k = a₂ ∨ k = a₃ by omega) with rfl | rfl | rfl <;> simp
    · have hcheck : ∀ k, (k = a₁ ∨ k = a₂ ∨ k = a₃) →
          (k : ZMod n) ∈ S ∧ (k : ZMod n) - 1 ∉ S := fun k hk_or ↦ by
        have hkU : k ∈ U := by simp only [U, Finset.mem_union, Finset.mem_Ico]; omega
        refine ⟨(hmem_S k (by omega)).mpr hkU, ?_⟩
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega), hmem_S (k - 1) (by omega)]
        simp only [U, Finset.mem_union, Finset.mem_Ico]; omega
      rintro (rfl | rfl | rfl)
      · exact hcheck a₁ (Or.inl rfl)
      · exact hcheck a₂ (Or.inr (Or.inl rfl))
      · exact hcheck a₃ (Or.inr (Or.inr rfl))
  have hne12 : (a₁ : ZMod n) ≠ (a₂ : ZMod n) :=
    fun h ↦ by have := natCast_eq_of_lt_zmod (by omega) (by omega) h; omega
  have hne13 : (a₁ : ZMod n) ≠ (a₃ : ZMod n) :=
    fun h ↦ by have := natCast_eq_of_lt_zmod (by omega) (by omega) h; omega
  have hne23 : (a₂ : ZMod n) ≠ (a₃ : ZMod n) :=
    fun h ↦ by have := natCast_eq_of_lt_zmod (by omega) (by omega) h; omega
  exact ⟨hS_card, hLE_eq, by
    rw [hLE_eq, Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]⟩

private theorem pair_midpoint_of_triple_eq {n : ℕ} {a b d s : ZMod n}
    (hcard : ({a, b, d} : Finset (ZMod n)).card = 3) (hbd : b ≠ d)
    (heq : ({a, b, d} : Finset (ZMod n)) = {a - s, a, a + s})
    (h3s : (3 : ZMod n) * s = 1 ∨ (3 : ZMod n) * s = -1) :
    b + d = 2 * a ∧ ((3 : ZMod n) * (b - a) = 1 ∨ (3 : ZMod n) * (b - a) = -1) := by
  classical
  have hswap : ({a - s, a, a + s} : Finset (ZMod n)) = insert a {a - s, a + s} := by
    ext x; simp [or_left_comm]
  have ha_not_bd : a ∉ ({b, d} : Finset (ZMod n)) := fun hm ↦ by
    have hle := (Finset.card_insert_le b {d}).trans (by rw [Finset.card_singleton])
    rw [Finset.insert_eq_of_mem hm] at hcard; omega
  have ha_not_uv : a ∉ ({a - s, a + s} : Finset (ZMod n)) := fun hm ↦ by
    have hle := (Finset.card_insert_le (a - s) {a + s}).trans (by rw [Finset.card_singleton])
    rw [heq, hswap, Finset.insert_eq_of_mem hm] at hcard; omega
  have herase : ({b, d} : Finset (ZMod n)) = {a - s, a + s} := by
    have he := congrArg (fun T : Finset (ZMod n) ↦ T.erase a) (heq.trans hswap)
    rwa [Finset.erase_insert ha_not_bd, Finset.erase_insert ha_not_uv] at he
  have hb_mem : b ∈ ({a - s, a + s} : Finset (ZMod n)) := herase ▸ by simp
  have hd_mem : d ∈ ({a - s, a + s} : Finset (ZMod n)) := herase ▸ by simp
  rcases Finset.mem_insert.mp hb_mem with rfl | hb2
  · rcases Finset.mem_insert.mp hd_mem with hd1 | hd2
    · exact False.elim (hbd hd1.symm)
    · rw [Finset.mem_singleton.mp hd2]
      refine ⟨by ring, ?_⟩
      rw [show a - s - a = -s by ring, mul_neg]
      exact h3s.elim (fun h ↦ Or.inr (by rw [h])) (fun h ↦ Or.inl (by rw [h, neg_neg]))
  · rw [Finset.mem_singleton.mp hb2]
    rcases Finset.mem_insert.mp hd_mem with rfl | hd2
    · exact ⟨by ring, by rwa [show a + s - a = s by ring]⟩
    · exact False.elim (hbd (Finset.mem_singleton.mp hb2 ▸ (Finset.mem_singleton.mp hd2).symm))

private theorem midpoint_cases_of_triple_eq {n : ℕ} {p₁ p₂ p₃ c s : ZMod n}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (heq : ({p₁, p₂, p₃} : Finset (ZMod n)) = {c - s, c, c + s})
    (h3s : (3 : ZMod n) * s = 1 ∨ (3 : ZMod n) * s = -1) :
    (p₂ + p₃ = 2 * p₁ ∧ ((3 : ZMod n) * (p₂ - p₁) = 1 ∨ (3 : ZMod n) * (p₂ - p₁) = -1)) ∨
    (p₁ + p₃ = 2 * p₂ ∧ ((3 : ZMod n) * (p₁ - p₂) = 1 ∨ (3 : ZMod n) * (p₁ - p₂) = -1)) ∨
    (p₁ + p₂ = 2 * p₃ ∧ ((3 : ZMod n) * (p₁ - p₃) = 1 ∨ (3 : ZMod n) * (p₁ - p₃) = -1)) := by
  have hcard : ({p₁, p₂, p₃} : Finset (ZMod n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hc_mem : c ∈ ({p₁, p₂, p₃} : Finset (ZMod n)) := heq ▸ by simp
  rcases Finset.mem_insert.mp hc_mem with rfl | hc2
  · exact Or.inl (pair_midpoint_of_triple_eq hcard h23 heq h3s)
  · rcases Finset.mem_insert.mp hc2 with rfl | hc3
    · have hperm : ({c, p₁, p₃} : Finset (ZMod n)) = {p₁, c, p₃} := by ext x; simp [or_left_comm]
      exact Or.inr (Or.inl (pair_midpoint_of_triple_eq (hperm.symm ▸ hcard) h13
        (hperm.trans heq) h3s))
    · rcases Finset.mem_singleton.mp hc3 with rfl
      have hperm : ({c, p₁, p₂} : Finset (ZMod n)) = {p₁, p₂, c} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact Or.inr (Or.inr (pair_midpoint_of_triple_eq (hperm.symm ▸ hcard) h12
        (hperm.trans heq) h3s))

private theorem three_Ico_double_midpoint {n m' l k c₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hn_odd : n = 2 * m' + 1)
    (ha₁ : 1 ≤ a₁) (hb₁ : a₁ < b₁) (ha₂ : b₁ < a₂) (hb₂ : a₂ < b₂)
    (ha₃ : b₂ < a₃) (hb₃ : a₃ < b₃) (hn : b₃ ≤ n)
    (hcard4 : 4 ≤ (b₁ - a₁) + (b₂ - a₂) + (b₃ - a₃))
    (hcomp4 : 4 ≤ n - ((b₁ - a₁) + (b₂ - a₂) + (b₃ - a₃)))
    (hl : l < n) (hk : Nat.Coprime k n)
    (hcong_z : ((expFamily l k : ℕ) : ZMod (2 ^ n - 1)) * 3 =
      (2 : ZMod (2 ^ n - 1)) ^ c₀ *
        (((2 ^ (2 * b₁) - 2 ^ (2 * a₁)) +
          (2 ^ (2 * b₂) - 2 ^ (2 * a₂)) +
          (2 ^ (2 * b₃) - 2 ^ (2 * a₃)) : ZMod (2 ^ n - 1)))) :
    (((a₂ : ZMod n) + a₃ = 2 * (a₁ : ZMod n)) ∧
      ((3 : ZMod n) * (a₂ - a₁) = 1 ∨ (3 : ZMod n) * (a₂ - a₁) = -1)) ∨
    (((a₁ : ZMod n) + a₃ = 2 * (a₂ : ZMod n)) ∧
      ((3 : ZMod n) * (a₁ - a₂) = 1 ∨ (3 : ZMod n) * (a₁ - a₂) = -1)) ∨
    (((a₁ : ZMod n) + a₂ = 2 * (a₃ : ZMod n)) ∧
      ((3 : ZMod n) * (a₁ - a₃) = 1 ∨ (3 : ZMod n) * (a₁ - a₃) = -1)) := by
  have hn_pos : 0 < n := by omega
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  set M := 2 ^ n - 1
  let _ : NeZero M := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn_pos.ne')).ne'⟩
  let U := Finset.Ico a₁ b₁ ∪ Finset.Ico a₂ b₂ ∪ Finset.Ico a₃ b₃
  let E := U.image fun y ↦ (2 * y) % n
  have hU_sub : U ⊆ Finset.range n := fun y hy ↦ by
    simp only [U, Finset.mem_union, Finset.mem_Ico] at hy; exact Finset.mem_range.mpr (by omega)
  have hcop2n : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ⟨m', hn_odd⟩
  have hinj_2 : Set.InjOn (fun y ↦ (2 * y) % n) U := fun x hx y hy hxy ↦
    injOn_mul_mod_range hn_pos le_rfl hcop2n
      (Finset.mem_coe.mpr (hU_sub (Finset.mem_coe.mp hx)))
      (Finset.mem_coe.mpr (hU_sub (Finset.mem_coe.mp hy))) (by simpa [mul_comm] using hxy)
  have hd12 : Disjoint (Finset.Ico a₁ b₁) (Finset.Ico a₂ b₂) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_Ico]; omega
  have hd123 : Disjoint (Finset.Ico a₁ b₁ ∪ Finset.Ico a₂ b₂) (Finset.Ico a₃ b₃) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hE_card : E.card = (b₁ - a₁) + (b₂ - a₂) + (b₃ - a₃) := by
    rw [Finset.card_image_of_injOn hinj_2, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12, Nat.card_Ico, Nat.card_Ico, Nat.card_Ico]
  have hE_sub : E ⊆ Finset.range n := image_mod_subset_range _ _ hn_pos
  have h3E_z : 3 * ((∑ x ∈ E, 2 ^ x : ℕ) : ZMod M) =
      ((2 : ZMod M) ^ (2 * b₁) - (2 : ZMod M) ^ (2 * a₁)) +
      ((2 : ZMod M) ^ (2 * b₂) - (2 : ZMod M) ^ (2 * a₂)) +
      ((2 : ZMod M) ^ (2 * b₃) - (2 : ZMod M) ^ (2 * a₃)) := by
    rw [Finset.sum_image hinj_2, Nat.cast_sum]
    have hpow_mod : ∀ y : ℕ, ((2 ^ ((2 * y) % n) : ℕ) : ZMod M) = (2 : ZMod M) ^ (2 * y) := by
      intro y
      have hm := (ZMod.natCast_eq_natCast_iff (2 ^ (2 * y)) (2 ^ ((2 * y) % n)) M).mpr
        (two_pow_mod_two_pow_sub_one_modEq n (2 * y))
      simpa using hm.symm
    have hsum_eq : (∑ y ∈ U, ((2 ^ ((2 * y) % n) : ℕ) : ZMod M)) =
        ∑ y ∈ U, (2 : ZMod M) ^ (2 * y) := Finset.sum_congr rfl fun y _ ↦ hpow_mod y
    rw [hsum_eq, Finset.sum_union hd123, Finset.sum_union hd12, mul_add, mul_add,
      three_mul_sum_Ico_even_pow_ring hb₁.le, three_mul_sum_Ico_even_pow_ring hb₂.le,
      three_mul_sum_Ico_even_pow_ring hb₃.le]
  have hu3 : IsUnit (3 : ZMod M) := (ZMod.isUnit_iff_coprime 3 M).mpr <| by
    dsimp [M]; rw [hn_odd]; exact coprime_three_two_pow_odd_sub_one m'
  have hexp_cong : expFamily l k ≡ 2 ^ c₀ * ∑ x ∈ E, 2 ^ x [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; apply hu3.mul_right_cancel
    rw [hcong_z, ← h3E_z]; push_cast; ring
  let A := E.image fun x ↦ (c₀ + x) % n
  let B := (Finset.range l).image fun j ↦ (j * k) % n
  have hA_inj : Set.InjOn (fun x ↦ (c₀ + x) % n) E := fun x hx y hy hxy ↦
    natCast_eq_of_lt_zmod (Finset.mem_range.mp (hE_sub (Finset.mem_coe.mp hx)))
      (Finset.mem_range.mp (hE_sub (Finset.mem_coe.mp hy)))
      (by simpa [ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod n) hxy)
  have hA_sub : A ⊆ Finset.range n := image_mod_subset_range _ _ hn_pos
  have hB_sub : B ⊆ Finset.range n := image_mod_subset_range _ _ hn_pos
  have hA_card : A.card = E.card := Finset.card_image_of_injOn hA_inj
  have hB_card : B.card = l := by
    rw [Finset.card_image_of_injOn (injOn_mul_mod_range hn_pos hl.le hk), Finset.card_range]
  have hA_cong : 2 ^ c₀ * (∑ x ∈ E, 2 ^ x) ≡ ∑ r ∈ A, 2 ^ r [MOD M] := by
    rw [Finset.mul_sum, Finset.sum_image hA_inj]
    exact modEq_sum_finset E fun x _ ↦
      pow_add 2 c₀ x ▸ two_pow_mod_two_pow_sub_one_modEq n (c₀ + x)
  have hAB : A = B := finset_eq_of_sum_two_pow_modEq hA_sub hB_sub (by omega) (by omega)
    (hA_cong.symm.trans (hexp_cong.symm.trans (expFamily_modEq_sum_image hn_pos hl.le hk)))
  have hl_card : l = E.card := by rw [← hB_card, ← hAB, hA_card]
  set inv2 : ZMod n := ((m' + 1 : ℕ) : ZMod n)
  have h2_inv2 : inv2 * 2 = 1 := by
    have hself : ((2 * m' + 1 : ℕ) : ZMod n) = 0 := hn_odd ▸ ZMod.natCast_self n
    dsimp [inv2]; push_cast at hself ⊢; linear_combination hself
  have hu_inv2 : IsUnit inv2 := isUnit_of_mul_isUnit_left (h2_inv2 ▸ isUnit_one)
  let S := U.image (Nat.cast : ℕ → ZMod n)
  obtain ⟨_, hLE_S, hLE_card⟩ := three_Ico_leftEndpoints ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hn
  have hS_ap : S = (Finset.range l).image
      (fun j : ℕ ↦ -(inv2 * (c₀ : ZMod n)) + (j : ZMod n) * (inv2 * (k : ZMod n))) := by
    have hpull := congrArg (fun T : Finset ℕ ↦
      T.image fun r : ℕ ↦ inv2 * ((r : ZMod n) - (c₀ : ZMod n))) hAB
    simp only [A, B, E, Finset.image_image] at hpull
    convert hpull using 2
    · ext y
      simp only [Function.comp, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination -(y : ZMod n) * h2_inv2
    · ext j; simp only [Function.comp, ZMod.natCast_mod, Nat.cast_mul]; ring
  have hs_unit : IsUnit (inv2 * (k : ZMod n)) :=
    hu_inv2.mul ((ZMod.isUnit_iff_coprime k n).mpr hk)
  obtain ⟨c, hLE_c, h3s⟩ := ap_leftEndpoints_card_eq_three (by omega) (by omega)
    (-(inv2 * (c₀ : ZMod n))) (inv2 * (k : ZMod n)) hs_unit hS_ap hLE_card
  rw [hLE_S] at hLE_c
  have h12 : (a₁ : ZMod n) ≠ (a₂ : ZMod n) :=
    fun h ↦ by have := natCast_eq_of_lt_zmod (by omega) (by omega) h; omega
  have h13 : (a₁ : ZMod n) ≠ (a₃ : ZMod n) :=
    fun h ↦ by have := natCast_eq_of_lt_zmod (by omega) (by omega) h; omega
  have h23 : (a₂ : ZMod n) ≠ (a₃ : ZMod n) :=
    fun h ↦ by have := natCast_eq_of_lt_zmod (by omega) (by omega) h; omega
  exact midpoint_cases_of_triple_eq h12 h13 h23 hLE_c h3s

private theorem not_three_mul_expFamily_modEq_seven :
    ∀ l k b : Fin 7, l ≠ 0 →
      (3 * expFamily l.val k.val) % 127 ≠ (2 ^ b.val * 11) % 127 := by
  intro l
  fin_cases l <;>
    simp only [Fin.isValue, Fin.zero_eta, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
      Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, not_false_eq_true,
      expFamily_succ_left, expFamily_zero_left] <;> decide

private theorem not_three_mul_expFamily_modEq_shift_trinomial {m δ l k b : ℕ}
    (hδ : δ ≤ 1) (hm : 2 ≤ m ∨ (m = 1 ∧ δ = 1))
    (hl1 : 1 ≤ l) (hln : l < 4 * m + 2 * δ + 1)
    (hk : Nat.Coprime k (4 * m + 2 * δ + 1)) (hb : b < 4 * m + 2 * δ + 1) :
    ¬ (3 * expFamily l k ≡ 2 ^ b * (2 ^ (2 * m + 1) + 2 ^ m + 1)
        [MOD 2 ^ (4 * m + 2 * δ + 1) - 1]) := by
  rcases hm with hm2 | ⟨rfl, rfl⟩
  · intro hcong
    set n := 4 * m + 2 * δ + 1
    have hn_pos : 0 < n := by omega
    let _ : NeZero n := ⟨hn_pos.ne'⟩
    let _ : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    set M := 2 ^ n - 1
    let _ : NeZero M := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn_pos.ne')).ne'⟩
    have h2n_M : (2 : ZMod M) ^ n = 1 := two_pow_self_zmod_sub_one n
    have hcong_z : ((expFamily l k : ℕ) : ZMod M) * 3 =
        (2 : ZMod M) ^ b * ((2 : ZMod M) ^ (2 * m + 1) + (2 : ZMod M) ^ m + 1) := by
      have hc := (ZMod.natCast_eq_natCast_iff _ _ M).mpr hcong
      push_cast at hc; linear_combination hc
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · have hr1 : 1 ≤ r := by omega
      have hn_r : n = 2 * (4 * r + δ) + 1 := by omega
      have htel : 2 * (((2 : ZMod M) ^ (2 * (2 * r + 1)) - (2 : ZMod M) ^ (2 * (2 * r))) +
          ((2 : ZMod M) ^ (2 * (5 * r + δ)) - (2 : ZMod M) ^ (2 * (4 * r + δ))) +
          ((2 : ZMod M) ^ (2 * n) - (2 : ZMod M) ^ (2 * (6 * r + δ + 1)))) =
          (2 : ZMod M) ^ (4 * r + 1) + (2 : ZMod M) ^ (2 * r) + 1 := by
        have hp1 : 2 * (2 : ZMod M) ^ (2 * (5 * r + δ)) = (2 : ZMod M) ^ (2 * r) := by
          rw [← pow_succ', show 2 * (5 * r + δ) + 1 = n + 2 * r by omega, pow_add, h2n_M, one_mul]
        have hp2 : 2 * (2 : ZMod M) ^ (2 * (4 * r + δ)) = 1 := by
          rw [← pow_succ', show 2 * (4 * r + δ) + 1 = n by omega, h2n_M]
        have hp3 : (2 : ZMod M) ^ (2 * n) = 1 := by rw [mul_comm, pow_mul, h2n_M, one_pow]
        have hp4 : 2 * (2 : ZMod M) ^ (2 * (6 * r + δ + 1)) = 2 * (2 : ZMod M) ^ (4 * r + 1) := by
          rw [← pow_succ', show 2 * (6 * r + δ + 1) + 1 = n + ((4 * r + 1) + 1) by omega,
            pow_add, h2n_M, one_mul, pow_succ']
        have hp5 : 2 * (2 : ZMod M) ^ (2 * (2 * r + 1)) = 4 * (2 : ZMod M) ^ (4 * r + 1) := by
          rw [← pow_succ', show 2 * (2 * r + 1) + 1 = (4 * r + 1) + 2 by omega, pow_add]; ring
        have hp6 : 2 * (2 : ZMod M) ^ (2 * (2 * r)) = (2 : ZMod M) ^ (4 * r + 1) := by
          rw [← pow_succ', show 2 * (2 * r) + 1 = 4 * r + 1 by omega]
        linear_combination hp5 - hp6 + hp1 - hp2 + 2 * hp3 - hp4
      have hcong_Ico : ((expFamily l k : ℕ) : ZMod M) * 3 =
          (2 : ZMod M) ^ (b + 1) *
            (((2 ^ (2 * (2 * r + 1)) - 2 ^ (2 * (2 * r))) +
              (2 ^ (2 * (5 * r + δ)) - 2 ^ (2 * (4 * r + δ))) +
              (2 ^ (2 * n) - 2 ^ (2 * (6 * r + δ + 1))) : ZMod M)) := by
        rw [pow_succ, mul_assoc, htel, ← show 2 * (2 * r) + 1 = 4 * r + 1 by omega, ← hcong_z]
      rcases three_Ico_double_midpoint hn_r
          (a₁ := 2 * r) (b₁ := 2 * r + 1) (a₂ := 4 * r + δ) (b₂ := 5 * r + δ)
          (a₃ := 6 * r + δ + 1) (b₃ := n)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
          (by omega) (by omega) hln hk hcong_Ico with ⟨hm1, _⟩ | ⟨hm2, hs2⟩ | ⟨hm3, _⟩
      · have hz : ((6 * r + 2 * δ + 1 : ℕ) : ZMod n) = (0 : ℕ) := by
          push_cast at hm1 ⊢; linear_combination hm1
        have := natCast_eq_of_lt_zmod (by omega) hn_pos hz; omega
      · rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl
        · exact one_ne_zero (by push_cast at hm2 ⊢; linear_combination hm2 : (1 : ZMod n) = 0)
        · rcases hs2 with hs_pos | hs_neg
          · have hz : ((6 * r + 4 : ℕ) : ZMod n) = (0 : ℕ) := by
              push_cast at hs_pos ⊢; linear_combination -hs_pos
            have := natCast_eq_of_lt_zmod (by omega) hn_pos hz; omega
          · have hz : ((6 * r + 2 : ℕ) : ZMod n) = (0 : ℕ) := by
              push_cast at hs_neg ⊢; linear_combination -hs_neg
            have := natCast_eq_of_lt_zmod (by omega) hn_pos hz; omega
      · have hz : ((6 * r + δ + 2 : ℕ) : ZMod n) = (0 : ℕ) := by
          push_cast at hm3 ⊢; linear_combination -hm3
        have := natCast_eq_of_lt_zmod (by omega) hn_pos hz; omega
    · have hr1 : 1 ≤ r := by omega
      have hn_r : n = 2 * (4 * r + δ + 2) + 1 := by omega
      have htel : ((2 : ZMod M) ^ (2 * (2 * r + 2)) - (2 : ZMod M) ^ (2 * (r + 1))) +
          ((2 : ZMod M) ^ (2 * (5 * r + δ + 4)) - (2 : ZMod M) ^ (2 * (5 * r + δ + 3))) +
          ((2 : ZMod M) ^ (2 * n) - (2 : ZMod M) ^ (2 * (6 * r + δ + 4))) =
          (2 : ZMod M) ^ (4 * r + 3) + (2 : ZMod M) ^ (2 * r + 1) + 1 := by
        have hp1 : (2 : ZMod M) ^ (2 * (5 * r + δ + 4)) = 4 * (2 : ZMod M) ^ (2 * r + 1) := by
          rw [show 2 * (5 * r + δ + 4) = n + ((2 * r + 1) + 2) by omega, pow_add, h2n_M,
            one_mul, pow_add]; ring
        have hp2 : (2 : ZMod M) ^ (2 * (5 * r + δ + 3)) = (2 : ZMod M) ^ (2 * r + 1) := by
          rw [show 2 * (5 * r + δ + 3) = n + (2 * r + 1) by omega, pow_add, h2n_M, one_mul]
        have hp3 : (2 : ZMod M) ^ (2 * n) = 1 := by rw [mul_comm, pow_mul, h2n_M, one_pow]
        have hp4 : (2 : ZMod M) ^ (2 * (6 * r + δ + 4)) = (2 : ZMod M) ^ (4 * r + 3) := by
          rw [show 2 * (6 * r + δ + 4) = n + (4 * r + 3) by omega, pow_add, h2n_M, one_mul]
        have hp5 : (2 : ZMod M) ^ (2 * (2 * r + 2)) = 2 * (2 : ZMod M) ^ (4 * r + 3) := by
          rw [show 2 * (2 * r + 2) = (4 * r + 3) + 1 by omega, pow_succ']
        have hp6 : (2 : ZMod M) ^ (2 * (r + 1)) = 2 * (2 : ZMod M) ^ (2 * r + 1) := by
          rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, pow_succ']
        rw [hp1, hp2, hp3, hp4, hp5, hp6]; ring
      have hcong_Ico : ((expFamily l k : ℕ) : ZMod M) * 3 =
          (2 : ZMod M) ^ b *
            (((2 ^ (2 * (2 * r + 2)) - 2 ^ (2 * (r + 1))) +
              (2 ^ (2 * (5 * r + δ + 4)) - 2 ^ (2 * (5 * r + δ + 3))) +
              (2 ^ (2 * n) - 2 ^ (2 * (6 * r + δ + 4))) : ZMod M)) := by
        rw [htel, ← show 2 * (2 * r + 1) + 1 = 4 * r + 3 by omega, ← hcong_z]
      rcases three_Ico_double_midpoint hn_r
          (a₁ := r + 1) (b₁ := 2 * r + 2) (a₂ := 5 * r + δ + 3) (b₂ := 5 * r + δ + 4)
          (a₃ := 6 * r + δ + 4) (b₃ := n)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
          (by omega) (by omega) hln hk hcong_Ico with ⟨hm1, _⟩ | ⟨hm2, _⟩ | ⟨hm3, _⟩
      · have hn_self : ((8 * r + 2 * δ + 5 : ℕ) : ZMod n) = 0 :=
          (show 8 * r + 2 * δ + 5 = n by omega) ▸ ZMod.natCast_self n
        have hz : ((r : ℕ) : ZMod n) = (0 : ℕ) := by
          push_cast at hm1 hn_self ⊢; linear_combination hm1 - hn_self
        have := natCast_eq_of_lt_zmod (by omega) hn_pos hz; omega
      · have hz : ((3 * r + δ + 1 : ℕ) : ZMod n) = (0 : ℕ) := by
          push_cast at hm2 ⊢; linear_combination -hm2
        have := natCast_eq_of_lt_zmod (by omega) hn_pos hz; omega
      · have hz : ((6 * r + δ + 4 : ℕ) : ZMod n) = (0 : ℕ) := by
          push_cast at hm3 ⊢; linear_combination -hm3
        have := natCast_eq_of_lt_zmod (by omega) hn_pos hz; omega
  · intro hcong
    have hcong' : 3 * expFamily l (k % 7) ≡ 2 ^ b * 11 [MOD 127] :=
      ((expFamily_step_mod_modEq 7 l k).symm.mul_left 3).trans hcong
    have hl_ne : (⟨l, hln⟩ : Fin 7) ≠ 0 := fun h0 ↦ by
      have hv := congrArg Fin.val h0; dsimp at hv; omega
    exact not_three_mul_expFamily_modEq_seven ⟨l, hln⟩ ⟨k % 7, Nat.mod_lt k (by omega)⟩
      ⟨b, hb⟩ hl_ne hcong'

private theorem not_mem_inv_coset_of_trinomial {m δ d e l k : ℕ}
    (hδ : δ ≤ 1) (hm : 2 ≤ m ∨ (m = 1 ∧ δ = 1))
    (hd_cong : d * (2 ^ (2 * m + 1) + 2 ^ m + 1) ≡
      3 * 2 ^ e [MOD 2 ^ (4 * m + 2 * δ + 1) - 1])
    (hk : Nat.Coprime k (4 * m + 2 * δ + 1)) :
    (expFamily l k : ZMod (2 ^ (4 * m + 2 * δ + 1) - 1)) ∉
      ZMod.cyclotomicCoset (2 ^ (4 * m + 2 * δ + 1) - 1) 2
        ((d : ZMod (2 ^ (4 * m + 2 * δ + 1) - 1))⁻¹) := by
  set n := 4 * m + 2 * δ + 1
  have hn_pos : 0 < n := by omega
  set M := 2 ^ n - 1
  have hM_gt1 : 1 < M := by
    have h7 : 2 ^ 7 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega); omega
  let _ : NeZero M := ⟨by omega⟩
  let _ : Nontrivial (ZMod M) := ZMod.nontrivial_iff.mpr hM_gt1.ne'
  have hm_eq : 2 * (2 * m + δ) + 1 = n := by omega
  have hcop_d : Nat.Coprime d M := by
    dsimp [M]; rw [← hm_eq]; exact coprime_of_mul_modEq_three_mul_two_pow (by rwa [hm_eq])
  have hud : IsUnit (d : ZMod M) := (ZMod.isUnit_iff_coprime d M).mpr hcop_d
  intro hmem
  rcases ZMod.mem_cyclotomicCoset.mp hmem with ⟨a, ha⟩
  have hde : (d : ZMod M) * (expFamily l k : ZMod M) = (2 : ZMod M) ^ a := by
    rw [ha, Nat.cast_ofNat, ← mul_assoc, ZMod.mul_inv_of_unit _ hud, one_mul]
  set l' := l % n
  have hl'_eq : (expFamily l k : ZMod M) = (expFamily l' k : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff _ _ M).mpr (expFamily_mod_modEq hn_pos hk l)
  rw [hl'_eq] at hde
  have hl'_pos : 1 ≤ l' := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, expFamily_zero_left, Nat.cast_zero, mul_zero] at hde
    exact (IsUnit.pow a ((ZMod.isUnit_iff_coprime 2 M).mpr
      (coprime_two_two_pow_sub_one_pos hn_pos))).ne_zero hde.symm
  set T := 2 ^ (2 * m + 1) + 2 ^ m + 1
  have hdT : (d : ZMod M) * (T : ZMod M) = 3 * (2 : ZMod M) ^ e := by
    simpa [T, Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ M).mpr hd_cong
  have hinv2e : ((2 : ZMod M) ^ (n - 1)) ^ e * (2 : ZMod M) ^ e = 1 := by
    rw [← mul_pow, ← pow_succ, show n - 1 + 1 = n by omega, two_pow_self_zmod_sub_one n, one_pow]
  set b := (a + (n - 1) * e) % n
  have hb_pow : (2 : ZMod M) ^ b = (2 : ZMod M) ^ (a + (n - 1) * e) := by
    simpa [b] using ((ZMod.natCast_eq_natCast_iff _ _ M).mpr
      (two_pow_mod_two_pow_sub_one_modEq n (a + (n - 1) * e))).symm
  have hfinal_z : ((3 * expFamily l' k : ℕ) : ZMod M) = ((2 ^ b * T : ℕ) : ZMod M) := by
    push_cast; rw [hb_pow, pow_add, pow_mul]
    linear_combination (3 * (expFamily l' k : ZMod M)) * hinv2e.symm -
      ((2 : ZMod M) ^ (n - 1)) ^ e * (expFamily l' k : ZMod M) * hdT +
      ((2 : ZMod M) ^ (n - 1)) ^ e * (T : ZMod M) * hde
  exact not_three_mul_expFamily_modEq_shift_trinomial hδ hm hl'_pos (Nat.mod_lt l hn_pos) hk
    (Nat.mod_lt _ hn_pos) ((ZMod.natCast_eq_natCast_iff _ _ M).mp hfinal_z)

/-- For even $t > 2$ and $\gcd(i, 2t + 1) = 1$, no two-parameter exponent $e(l, i)$ lies in the
$2$-cyclotomic coset of $(2^t + 2^{t/2} - 1)^{-1}$ modulo $2^{2t + 1} - 1$. -/
theorem not_mem_cyclotomicCoset_evenNihoExp_inv {t l i : ℕ} (ht2 : 2 < t) (ht : Even t)
    (hi : Nat.Coprime i (2 * t + 1)) :
    (expFamily l i : ZMod (2 ^ (2 * t + 1) - 1)) ∉
      ZMod.cyclotomicCoset (2 ^ (2 * t + 1) - 1) 2
        ((evenNihoExp t : ZMod (2 ^ (2 * t + 1) - 1))⁻¹) := by
  have hid := evenNihoExp_mul_trinomial_modEq ht
  obtain ⟨m, hm⟩ := ht
  have ht_eq : t = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  have hn_eq : 2 * t + 1 = 4 * m + 2 * 0 + 1 := by omega
  have hid' : evenNihoExp t * (2 ^ (2 * m + 1) + 2 ^ m + 1) ≡
      3 * 2 ^ (3 * m) [MOD 2 ^ (4 * m + 2 * 0 + 1) - 1] := by
    simpa [ht_eq, show 2 * m / 2 = m by omega, ← hn_eq] using hid
  rw [hn_eq] at hi ⊢
  exact not_mem_inv_coset_of_trinomial (δ := 0) (by omega) (Or.inl hm2) hid' hi

/-- For odd $t > 1$ and $\gcd(k, 2t + 1) = 1$, no two-parameter exponent $e(l, k)$ lies in the
$2$-cyclotomic coset of $(2^t + 2^{(3t + 1)/2} - 1)^{-1}$ modulo $2^{2t + 1} - 1$. -/
theorem not_mem_cyclotomicCoset_oddNihoExp_inv {t l k : ℕ} (ht1 : 1 < t) (ht : Odd t)
    (hk : Nat.Coprime k (2 * t + 1)) :
    (expFamily l k : ZMod (2 ^ (2 * t + 1) - 1)) ∉
      ZMod.cyclotomicCoset (2 ^ (2 * t + 1) - 1) 2
        ((oddNihoExp t : ZMod (2 ^ (2 * t + 1) - 1))⁻¹) := by
  have hid := oddNihoExp_mul_trinomial_modEq ht
  obtain ⟨m, rfl⟩ := ht
  have hm1 : 2 ≤ m ∨ (m = 1 ∧ 1 = 1) := by omega
  have hn_eq : 2 * (2 * m + 1) + 1 = 4 * m + 2 * 1 + 1 := by omega
  have hid' : oddNihoExp (2 * m + 1) * (2 ^ (2 * m + 1) + 2 ^ m + 1) ≡
      3 * 2 ^ ((3 * (2 * m + 1) - 1) / 2) [MOD 2 ^ (4 * m + 2 * 1 + 1) - 1] := by
    simpa [show (2 * m + 1 - 1) / 2 = m by omega, ← hn_eq] using hid
  rw [hn_eq] at hk ⊢
  exact not_mem_inv_coset_of_trinomial (δ := 1) le_rfl hm1 hid' hk

/-! ### Direct cyclotomic coset non-membership for the odd Niho exponent -/

private theorem odd_niho_base_seven :
    ∀ a k : Fin 7, (2 ^ a.val * expFamily 4 k.val) % 127 ≠ 39 := by
  simp only [expFamily_succ_left, expFamily_zero_left]; decide

private theorem odd_niho_base_eleven :
    ∀ a k : Fin 11, (2 ^ a.val * expFamily 6 k.val) % 2047 ≠ 287 := by
  simp only [expFamily_succ_left, expFamily_zero_left]; decide

private theorem intCast_ne_zero_of_lt {n : ℕ} [NeZero n] {z : ℤ}
    (hz0 : z ≠ 0) (hlt : z.natAbs < n) : (z : ZMod n) ≠ 0 := by
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
  have hnat_ne : ((z.natAbs : ℕ) : ZMod n) ≠ 0 := fun h ↦ by
    have := natCast_eq_of_lt_zmod hlt (Nat.pos_of_ne_zero (NeZero.ne n))
      (h.trans Nat.cast_zero.symm)
    omega
  rcases Int.natAbs_eq z with h | h
  · rw [h, Int.cast_natCast]; exact hnat_ne
  · rw [h, Int.cast_neg, Int.cast_natCast, neg_ne_zero]; exact hnat_ne

private theorem not_linear_mu {n : ℕ} [NeZero n] {μ : ZMod n} (hμ : 4 * μ + 1 = 0)
    (c d : ℤ) (hne : c + 4 * d ≠ 0) (hlt : (c + 4 * d).natAbs < n)
    (h : (c : ZMod n) * μ = (d : ZMod n)) : False := by
  refine intCast_ne_zero_of_lt hne hlt ?_
  push_cast; linear_combination (c : ZMod n) * hμ - 4 * h

private theorem not_int_mul_unit {n : ℕ} [NeZero n] {ρ : ZMod n} (hρ : IsUnit ρ)
    (c : ℤ) (hc0 : c ≠ 0) (hlt : c.natAbs < n) (h : (c : ZMod n) * ρ = 0) : False :=
  intCast_ne_zero_of_lt hc0 hlt (hρ.mul_right_cancel (h.trans (zero_mul ρ).symm))

private theorem mem_of_dup_four {α : Type*} {a b c d u p q : α}
    (h : ({a, b, c, d} : Multiset α) = {u, u, p, q}) : u = b ∨ u = c ∨ u = d := by
  classical
  have hcnt : 2 ≤ Multiset.count u ({a, b, c, d} : Multiset α) := by
    rw [h, Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.count_cons_self,
      Multiset.count_cons_self]; omega
  rw [Multiset.insert_eq_cons, Multiset.count_cons] at hcnt
  have hpos : 0 < Multiset.count u ({b, c, d} : Multiset α) := by split_ifs at hcnt <;> omega
  simpa using Multiset.count_pos.mp hpos

private theorem perm_four_3 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Multiset α) = {a, c, b, d} :=
  congrArg (a ::ₘ ·) (Multiset.cons_swap b c {d})

private theorem perm_four_4 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Multiset α) = {a, d, b, c} :=
  (congrArg (a ::ₘ b ::ₘ ·) (Multiset.cons_swap c d 0)).trans
    (congrArg (a ::ₘ ·) (Multiset.cons_swap b d {c}))

private theorem cancel_dup_four {α : Type*} [AddCommGroup α] {a b c d u p q : α}
    (hub : b = u) (huc : u ≠ c) (hud : u ≠ d)
    (heq : ({a, b, c, d} : Multiset α) = {u, u, p, q}) :
    a = u ∧ (c = p ∨ c = q) ∧ c + d = p + q := by
  subst hub
  have hswap : ({a, b, c, d} : Multiset α) = b ::ₘ a ::ₘ c ::ₘ {d} :=
    Multiset.cons_swap a b (c ::ₘ {d})
  have heq1 : (a ::ₘ c ::ₘ {d} : Multiset α) = b ::ₘ p ::ₘ {q} :=
    (Multiset.cons_inj_right b).mp (hswap.symm.trans heq)
  have hu_mem : b ∈ (a ::ₘ c ::ₘ {d} : Multiset α) := by rw [heq1]; simp
  have hau : a = b := by
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hu_mem
    rcases hu_mem with rfl | rfl | rfl
    · rfl
    · exact (huc rfl).elim
    · exact (hud rfl).elim
  subst hau
  have heq2 : (c ::ₘ {d} : Multiset α) = p ::ₘ {q} := (Multiset.cons_inj_right a).mp heq1
  have hc_mem : c ∈ (p ::ₘ {q} : Multiset α) := by rw [← heq2]; simp
  exact ⟨rfl, by simpa using hc_mem, by simpa using congrArg Multiset.sum heq2⟩

/-- For odd $t > 1$ and $\gcd(k, 2t + 1) = 1$, the odd Niho exponent
$2^t + 2^{(3t + 1)/2} - 1$ never lies in the $2$-cyclotomic coset of $e(l, k)$ modulo
$2^{2t + 1} - 1$. -/
theorem not_inSameCyclotomicCoset_oddNihoExp {t l k : ℕ} (ht1 : 1 < t) (ht : Odd t)
    (hk : Nat.Coprime k (2 * t + 1)) :
    ¬ InSameCyclotomicCoset (2 * t + 1) (oddNihoExp t) (expFamily l k) := by
  obtain ⟨s, rfl⟩ := ht
  have hs1 : 1 ≤ s := by omega
  set n := 2 * (2 * s + 1) + 1
  have hn_eq : n = 4 * s + 3 := by omega
  have hn_pos : 0 < n := by omega
  intro hcos
  have hcos_mod : InSameCyclotomicCoset n (oddNihoExp (2 * s + 1)) (expFamily (l % n) k) :=
    hcos.trans hn_pos ((inSameCyclotomicCoset_iff_modEq hn_pos).mpr
      ⟨0, by simpa using expFamily_mod_modEq hn_pos hk l⟩)
  have hlt_niho : oddNihoExp (2 * s + 1) < 2 ^ n - 1 := by
    rw [oddNihoExp_def, show (3 * (2 * s + 1) + 1) / 2 = 3 * s + 2 by omega]
    have h0 : 1 ≤ 2 ^ (4 * s + 2) := Nat.one_le_two_pow
    have h1 : 2 ^ (2 * s + 1) < 2 ^ (4 * s + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 2 ^ (3 * s + 2) < 2 ^ (4 * s + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h4 : 2 ^ (4 * s + 2) + 2 ^ (4 * s + 2) = 2 ^ n := by
      rw [← two_mul, ← pow_succ', show 4 * s + 2 + 1 = n by omega]
    omega
  have hl_eq : l % n = 2 * s + 2 := by
    have hpop := hcos_mod.popcount_mod_eq hn_pos
    rw [Nat.mod_eq_of_lt hlt_niho, popcount_oddNihoExp,
      popcount_expFamily_mod_eq (Nat.mod_lt l hn_pos) hk] at hpop; omega
  rw [hl_eq] at hcos_mod
  rcases (inSameCyclotomicCoset_iff_modEq hn_pos).mp (hcos_mod.symm hn_pos) with ⟨a₀, ha₀⟩
  set a := a₀ % n
  have ha_lt : a < n := Nat.mod_lt a₀ hn_pos
  set k' := k % n
  have hk'_lt : k' < n := Nat.mod_lt k hn_pos
  have hk'_cop : Nat.Coprime k' n := coprime_mod_left_of_coprime hn_pos hk
  have hcong : 2 ^ a * expFamily (2 * s + 2) k' ≡ oddNihoExp (2 * s + 1) [MOD 2 ^ n - 1] :=
    ((two_pow_mod_two_pow_sub_one_modEq n a₀).symm.mul
      (expFamily_step_mod_modEq n _ k).symm).trans ha₀
  rcases (show s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | hs3
  · rw [oddNihoExp_def] at hcong; exact odd_niho_base_seven ⟨a, ha_lt⟩ ⟨k', hk'_lt⟩ hcong
  · rw [oddNihoExp_def] at hcong; exact odd_niho_base_eleven ⟨a, ha_lt⟩ ⟨k', hk'_lt⟩ hcong
  · have hn15 : 15 ≤ n := by omega
    let _ : NeZero n := ⟨hn_pos.ne'⟩
    set M := 2 ^ n - 1
    let _ : NeZero M := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn_pos.ne')).ne'⟩
    have hn_self : ((4 * s + 3 : ℕ) : ZMod n) = 0 := hn_eq ▸ ZMod.natCast_self n
    set μ : ZMod n := ((3 * s + 2 : ℕ) : ZMod n)
    have h4μ : 4 * μ + 1 = 0 := by
      dsimp [μ]; push_cast at hn_self ⊢; linear_combination 3 * hn_self
    have h2μ : 2 * μ = ((2 * s + 1 : ℕ) : ZMod n) := by
      dsimp [μ]; push_cast at hn_self ⊢; linear_combination hn_self
    set ρ : ZMod n := (((2 * s + 2) * k' : ℕ) : ZMod n)
    have h2ρ : 2 * ρ = (k' : ZMod n) := by
      dsimp [ρ]; push_cast at hn_self ⊢; linear_combination (k' : ZMod n) * hn_self
    have hu_ρ : IsUnit ρ :=
      isUnit_of_mul_isUnit_right (h2ρ ▸ (ZMod.isUnit_iff_coprime k' n).mpr hk'_cop)
    set α : ZMod n := (a : ZMod n)
    let X : Multiset (ZMod n) := {α, 0, μ + 2 * ρ, 2 * μ + 2 * ρ}
    let Y : Multiset (ZMod n) := {α + ρ, 2 * ρ, 2 * μ, μ}
    have hXY_cong : (X.map fun x ↦ 2 ^ x.val).sum ≡ (Y.map fun y ↦ 2 ^ y.val).sum [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have hpow_val : ∀ e : ℕ, ((2 ^ ((e : ZMod n).val) : ℕ) : ZMod M) = (2 : ZMod M) ^ e := by
        intro e; rw [ZMod.val_natCast]
        simpa using ((ZMod.natCast_eq_natCast_iff _ _ M).mpr
          (two_pow_mod_two_pow_sub_one_modEq n e)).symm
      have hx1 : μ + 2 * ρ = ((3 * s + 2 + k' : ℕ) : ZMod n) := by
        dsimp [μ]; rw [h2ρ]; push_cast; ring
      have hx2 : 2 * μ + 2 * ρ = ((2 * s + 1 + k' : ℕ) : ZMod n) := by
        rw [h2μ, h2ρ]; push_cast; ring
      have hy1 : α + ρ = ((a + (2 * s + 2) * k' : ℕ) : ZMod n) := by dsimp [α, ρ]; push_cast; ring
      simp only [X, Y, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_add]
      rw [show (0 : ZMod n) = ((0 : ℕ) : ZMod n) from Nat.cast_zero.symm, hx1, hx2, hy1, h2ρ, h2μ]
      dsimp only [α, μ]; simp only [hpow_val]
      have hc := (ZMod.natCast_eq_natCast_iff _ _ M).mpr hcong
      have hgeom := congrArg (Nat.cast : ℕ → ZMod M)
        (two_pow_sub_one_mul_expFamily (2 * s + 2) k')
      rw [oddNihoExp_def, show (3 * (2 * s + 1) + 1) / 2 = 3 * s + 2 by omega] at hc
      have hsub_niho : 1 ≤ 2 ^ (2 * s + 1) + 2 ^ (3 * s + 2) :=
        le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)
      rw [Nat.cast_mul, Nat.cast_sub hsub_niho] at hc
      rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow] at hgeom
      push_cast at hc hgeom
      simp only [pow_add, pow_zero]
      linear_combination -((2 : ZMod M) ^ k' - 1) * hc + (2 : ZMod M) ^ a * hgeom
    have hsum_diff : X.sum - Y.sum = ρ := by
      simp only [X, Y, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; ring
    have hmu_ne : ∀ c d : ℤ, c + 4 * d ≠ 0 → (c + 4 * d).natAbs < 15 →
        (c : ZMod n) * μ ≠ (d : ZMod n) :=
      fun c d h1 h2 ↦ not_linear_mu h4μ c d h1 (h2.trans_le hn15)
    have hrho_ne : ∀ c : ℤ, c ≠ 0 → c.natAbs < 15 → (c : ZMod n) * ρ ≠ 0 :=
      fun c h1 h2 ↦ not_int_mul_unit hu_ρ c h1 (h2.trans_le hn15)
    rcases (four_multiset_two_pow_sum_modEq_iff (by omega) X Y (by simp [X]) (by simp [Y])).mp
        hXY_cong with hEq | ⟨w, u, v, hX, hY⟩ | ⟨u, v, hX, hY⟩
    · rw [hEq, sub_self] at hsum_diff
      exact hrho_ne 1 (by omega) (by omega) (by simpa using hsum_diff.symm)
    · have huv : u - v = ρ := by
        rw [← hsum_diff, hX, hY]
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; ring
      have hX' : ({α, 0, μ + 2 * ρ, 2 * μ + 2 * ρ} : Multiset (ZMod n)) = {u, u, w, v + 1} := by
        simpa only [X, Multiset.insert_eq_cons] using
          (hX.trans (Multiset.cons_swap w u (u ::ₘ {v + 1}))).trans
            (congrArg (u ::ₘ ·) (Multiset.cons_swap w u {v + 1}))
      have hY' : ({α + ρ, 2 * ρ, 2 * μ, μ} : Multiset (ZMod n)) = {v, v, w, u + 1} := by
        simpa only [Y, Multiset.insert_eq_cons] using
          (hY.trans (Multiset.cons_swap w v (v ::ₘ {u + 1}))).trans
            (congrArg (v ::ₘ ·) (Multiset.cons_swap w v {u + 1}))
      rcases mem_of_dup_four hX' with hu0 | hu1 | hu2
      · have hv_eq : v = -ρ := by linear_combination -huv + hu0
        rcases mem_of_dup_four hY' with hv1 | hv2 | hv3
        · exact hrho_ne 3 (by omega) (by omega) (by push_cast; linear_combination hv_eq - hv1)
        · have hρ_eq : ρ = -2 * μ := by linear_combination -hv2 + hv_eq
          have hne1 : v ≠ 2 * ρ := fun h ↦ hmu_ne 6 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hv2 + 2 * hρ_eq)
          have hne2 : v ≠ μ := fun h ↦ hmu_ne 1 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hv2)
          obtain ⟨hαv, _, _⟩ := cancel_dup_four hv2.symm hne1 hne2
            ((perm_four_3 _ _ _ _).symm.trans hY')
          have hα0 : α = 4 * μ := by linear_combination hαv - hρ_eq + hv2
          have hneX1 : u ≠ μ + 2 * ρ := fun h ↦ hmu_ne 3 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hu0 + 2 * hρ_eq)
          have hneX2 : u ≠ 2 * μ + 2 * ρ := fun h ↦ hmu_ne 2 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hu0 + 2 * hρ_eq)
          obtain ⟨hα0', _, _⟩ := cancel_dup_four hu0.symm hneX1 hneX2 hX'
          exact hmu_ne 4 0 (by omega) (by omega)
            (by push_cast; linear_combination hα0' + hu0 - hα0)
        · have hρ_eq : ρ = -μ := by linear_combination -hv3 + hv_eq
          have hne1 : v ≠ 2 * ρ := fun h ↦ hmu_ne 3 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hv3 + 2 * hρ_eq)
          have hne2 : v ≠ 2 * μ := fun h ↦ hmu_ne 1 0 (by omega) (by omega)
            (by push_cast; linear_combination hv3 - h)
          obtain ⟨_, hmem_p, hpair⟩ := cancel_dup_four hv3.symm hne1 hne2
            ((perm_four_4 _ _ _ _).symm.trans hY')
          rcases hmem_p with h2ρ_w | h2ρ_1
          · exact hmu_ne 2 1 (by omega) (by omega)
              (by push_cast; linear_combination hpair - h2ρ_w + hu0)
          · exact hmu_ne 2 (-1) (by omega) (by omega)
              (by push_cast; linear_combination 2 * hρ_eq - h2ρ_1 - hu0)
      · have hv_eq : v = μ + ρ := by linear_combination -huv + hu1
        have hρ_μ : ρ = μ := by
          rcases mem_of_dup_four hY' with hv1 | hv2 | hv3
          · linear_combination hv_eq - hv1
          · linear_combination hv2 - hv_eq
          · exact (hrho_ne 1 (by omega) (by omega)
              (by push_cast; linear_combination hv3 - hv_eq)).elim
        have hu_3μ : u = 3 * μ := by linear_combination hu1 + 2 * hρ_μ
        have hv_2μ : v = 2 * μ := by linear_combination hv_eq + hρ_μ
        have hneX1 : u ≠ 0 := fun h ↦ hmu_ne 3 0 (by omega) (by omega)
          (by push_cast; linear_combination h - hu_3μ)
        have hneX2 : u ≠ 2 * μ + 2 * ρ := fun h ↦ hmu_ne 1 0 (by omega) (by omega)
          (by push_cast; linear_combination hu_3μ - h - 2 * hρ_μ)
        obtain ⟨_, hmem_p, hpair⟩ := cancel_dup_four hu1.symm hneX1 hneX2
          ((perm_four_3 _ _ _ _).symm.trans hX')
        rcases hmem_p with h0_w | h0_v1
        · exact hmu_ne 2 1 (by omega) (by omega)
            (by push_cast; linear_combination hpair - h0_w - 2 * hρ_μ + hv_2μ)
        · exact hmu_ne 2 (-1) (by omega) (by omega)
            (by push_cast; linear_combination -hv_2μ - h0_v1)
      · have hv_eq : v = 2 * μ + ρ := by linear_combination -huv + hu2
        rcases mem_of_dup_four hY' with hv1 | hv2 | hv3
        · have hρ_2μ : ρ = 2 * μ := by linear_combination hv_eq - hv1
          have hne1 : v ≠ 2 * μ := fun h ↦ hmu_ne 2 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hv_eq - hρ_2μ)
          have hne2 : v ≠ μ := fun h ↦ hmu_ne 3 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hv_eq - hρ_2μ)
          obtain ⟨hαv, _, _⟩ := cancel_dup_four hv1.symm hne1 hne2 hY'
          have hneX1 : u ≠ 0 := fun h ↦ hmu_ne 6 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hu2 - 2 * hρ_2μ)
          have hneX2 : u ≠ μ + 2 * ρ := fun h ↦ hmu_ne 1 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hu2)
          obtain ⟨hαu, _, _⟩ := cancel_dup_four hu2.symm hneX1 hneX2
            ((perm_four_4 _ _ _ _).symm.trans hX')
          exact hrho_ne 2 (by omega) (by omega) (by push_cast; linear_combination hαv - hαu - huv)
        · exact hrho_ne 1 (by omega) (by omega) (by push_cast; linear_combination hv2 - hv_eq)
        · have hρ_negμ : ρ = -μ := by linear_combination hv3 - hv_eq
          have hu0 : u = 0 := by linear_combination hu2 + 2 * hρ_negμ
          have hne1 : v ≠ 2 * ρ := fun h ↦ hmu_ne 3 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hv3 + 2 * hρ_negμ)
          have hne2 : v ≠ 2 * μ := fun h ↦ hmu_ne 1 0 (by omega) (by omega)
            (by push_cast; linear_combination hv3 - h)
          obtain ⟨_, hmem_p, hpair⟩ := cancel_dup_four hv3.symm hne1 hne2
            ((perm_four_4 _ _ _ _).symm.trans hY')
          rcases hmem_p with h2ρ_w | h2ρ_1
          · exact hmu_ne 2 1 (by omega) (by omega)
              (by push_cast; linear_combination hpair - h2ρ_w + hu0)
          · exact hmu_ne 2 (-1) (by omega) (by omega)
              (by push_cast; linear_combination 2 * hρ_negμ - h2ρ_1 - hu0)
    · have huv2 : 2 * u - 2 * v = ρ := by
        rw [← hsum_diff, hX, hY]
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; ring
      dsimp only [X] at hX; dsimp only [Y] at hY
      rcases mem_of_dup_four hX with hu0 | hu1 | hu2
      · rcases mem_of_dup_four hY with hv1 | hv2 | hv3
        · exact hrho_ne 5 (by omega) (by omega)
            (by push_cast; linear_combination 2 * hu0 - 2 * hv1 - huv2)
        · have hρ1 : ρ = 1 := by linear_combination -huv2 + 2 * hu0 - 2 * hv2 - h4μ
          have hne1 : v ≠ 2 * ρ := fun h ↦ hmu_ne 2 2 (by omega) (by omega)
            (by push_cast; linear_combination h - hv2 + 2 * hρ1)
          have hne2 : v ≠ μ := fun h ↦ hmu_ne 1 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hv2)
          obtain ⟨_, _, hpairY⟩ := cancel_dup_four hv2.symm hne1 hne2
            ((perm_four_3 _ _ _ _).symm.trans hY)
          exact hmu_ne (-1) 1 (by omega) (by omega)
            (by push_cast; linear_combination hpairY - 2 * hρ1 + hv2 + hu0)
        · have hρ_2μ : ρ = -2 * μ := by linear_combination -huv2 + 2 * hu0 - 2 * hv3
          have hneX1 : u ≠ μ + 2 * ρ := fun h ↦ hmu_ne 3 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hu0 + 2 * hρ_2μ)
          have hneX2 : u ≠ 2 * μ + 2 * ρ := fun h ↦ hmu_ne 2 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hu0 + 2 * hρ_2μ)
          obtain ⟨_, _, hpairX⟩ := cancel_dup_four hu0.symm hneX1 hneX2 hX
          exact hmu_ne 2 1 (by omega) (by omega)
            (by push_cast; linear_combination hpairX - 4 * hρ_2μ + hu0 + hv3 + 2 * h4μ)
      · have h2v : 2 * v = 2 * μ + 3 * ρ := by linear_combination 2 * hu1 - huv2
        rcases mem_of_dup_four hY with hv1 | hv2 | hv3
        · have hρ_2μ : ρ = 2 * μ := by linear_combination h2v - 2 * hv1
          have hne1 : v ≠ 2 * μ := fun h ↦ hmu_ne 2 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hv1 - 2 * hρ_2μ)
          have hne2 : v ≠ μ := fun h ↦ hmu_ne 3 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hv1 - 2 * hρ_2μ)
          obtain ⟨_, hmem_p, _⟩ := cancel_dup_four hv1.symm hne1 hne2 hY
          rcases hmem_p with h2μ_v1 | h2μ_u2
          · exact hmu_ne 2 (-1) (by omega) (by omega)
              (by push_cast; linear_combination -h2μ_v1 - hv1 - 2 * hρ_2μ)
          · exact hmu_ne 3 (-2) (by omega) (by omega)
              (by push_cast; linear_combination -h2μ_u2 - hu1 - 2 * hρ_2μ)
        · have h3ρ : 3 * ρ = 2 * μ := by linear_combination 2 * hv2 - h2v
          have hne1 : v ≠ 2 * ρ := fun h ↦ hmu_ne 2 0 (by omega) (by omega)
            (by push_cast; linear_combination 3 * h - 3 * hv2 + 2 * h3ρ)
          have hne2 : v ≠ μ := fun h ↦ hmu_ne 1 0 (by omega) (by omega)
            (by push_cast; linear_combination h - hv2)
          obtain ⟨_, _, hpairY⟩ := cancel_dup_four hv2.symm hne1 hne2
            ((perm_four_3 _ _ _ _).symm.trans hY)
          exact hmu_ne 2 (-3) (by omega) (by omega)
            (by push_cast; linear_combination -hpairY - hv2 - hu1)
        · exact hrho_ne 3 (by omega) (by omega) (by push_cast; linear_combination 2 * hv3 - h2v)
      · have h2v : 2 * v = 4 * μ + 3 * ρ := by linear_combination 2 * hu2 - huv2
        rcases mem_of_dup_four hY with hv1 | hv2 | hv3
        · have hρ_neg1 : ρ = -1 := by linear_combination h2v - 2 * hv1 + h4μ
          have hne1 : v ≠ 2 * μ := fun h ↦ hmu_ne 2 (-2) (by omega) (by omega)
            (by push_cast; linear_combination hv1 - h + 2 * hρ_neg1)
          have hne2 : v ≠ μ := fun h ↦ hmu_ne 1 (-2) (by omega) (by omega)
            (by push_cast; linear_combination hv1 - h + 2 * hρ_neg1)
          obtain ⟨_, _, hpairY⟩ := cancel_dup_four hv1.symm hne1 hne2 hY
          exact hmu_ne 1 (-1) (by omega) (by omega)
            (by push_cast; linear_combination hpairY + hv1 + hu2 + 4 * hρ_neg1)
        · exact hrho_ne 3 (by omega) (by omega) (by push_cast; linear_combination 2 * hv2 - h2v)
        · have h3ρ : 3 * ρ = -2 * μ := by linear_combination 2 * hv3 - h2v
          have hne1 : v ≠ 2 * ρ := fun h ↦ hmu_ne 7 0 (by omega) (by omega)
            (by push_cast; linear_combination 3 * h - 3 * hv3 + 2 * h3ρ)
          have hne2 : v ≠ 2 * μ := fun h ↦ hmu_ne 1 0 (by omega) (by omega)
            (by push_cast; linear_combination hv3 - h)
          obtain ⟨_, _, hpairY⟩ := cancel_dup_four hv3.symm hne1 hne2
            ((perm_four_4 _ _ _ _).symm.trans hY)
          exact hmu_ne 1 (-3) (by omega) (by omega)
            (by push_cast; linear_combination -hpairY - hv3 - hu2)

/-! ### Full cyclotomic non-equivalence theorems and small-parameter witnesses -/

private theorem isCyclotomicEquivalent_inv_val_iff {n d e : ℕ} (hn : 0 < n)
    (hd : Nat.Coprime d (2 ^ n - 1)) :
    IsCyclotomicEquivalent n ((d : ZMod (2 ^ n - 1))⁻¹).val e ↔
      IsCyclotomicEquivalent n d e := by
  set M := 2 ^ n - 1
  let _ : NeZero M := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne')).ne'⟩
  have hud : IsUnit (d : ZMod M) := (ZMod.isUnit_iff_coprime d M).mpr hd
  have hdd : (d : ZMod M) * (d : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hud
  rw [isCyclotomicEquivalent_iff hn, isCyclotomicEquivalent_iff hn, ZMod.natCast_zmod_val]
  constructor <;> rintro (⟨a, ha⟩ | ⟨a, ha⟩)
  · exact Or.inr ⟨a, by linear_combination -(d : ZMod M) * ha + (2 : ZMod M) ^ a * hdd⟩
  · exact Or.inl ⟨a, by linear_combination -(d : ZMod M) * ha + (e : ZMod M) * hdd⟩
  · exact Or.inr ⟨a, by linear_combination -(d : ZMod M)⁻¹ * ha + (2 : ZMod M) ^ a * hdd⟩
  · exact Or.inl ⟨a, by linear_combination -(d : ZMod M)⁻¹ * ha + (e : ZMod M) * hdd⟩

/-- For even $t > 2$ and $\gcd(i, 2t + 1) = 1$, the even Niho exponent $2^t + 2^{t/2} - 1$ is
never cyclotomic equivalent to $e(l, i)$ modulo $2^{2t + 1} - 1$. -/
theorem not_isCyclotomicEquivalent_evenNihoExp_all {t l i : ℕ} (ht2 : 2 < t) (ht : Even t)
    (hi : Nat.Coprime i (2 * t + 1)) :
    ¬ IsCyclotomicEquivalent (2 * t + 1) (evenNihoExp t) (expFamily l i) := by
  rw [isCyclotomicEquivalent_def]
  rintro (h1 | ⟨_, h2⟩)
  · exact not_inSameCyclotomicCoset_evenNihoExp_all ht2 ht hi h1
  · exact not_mem_cyclotomicCoset_evenNihoExp_inv ht2 ht hi h2

/-- For even $t > 2$ and $\gcd(i, 2t + 1) = 1$, the even Niho exponent $2^t + 2^{t/2} - 1$ is
never cyclotomic equivalent to $e((t + 2)/2, i)$ over $\mathbb{F}_{2^{2t + 1}}$. -/
theorem not_isCyclotomicEquivalent_evenNihoExp {t i : ℕ} (ht2 : 2 < t) (ht : Even t)
    (hi : Nat.Coprime i (2 * t + 1)) :
    ¬ IsCyclotomicEquivalent (2 * t + 1) (evenNihoExp t) (expFamily ((t + 2) / 2) i) :=
  not_isCyclotomicEquivalent_evenNihoExp_all ht2 ht hi

/-- For even $t > 2$ and $\gcd(i, 2t + 1) = 1$, the multiplicative inverse of the even Niho
exponent modulo $2^{2t + 1} - 1$ is never cyclotomic equivalent to $e(l, i)$. -/
theorem not_isCyclotomicEquivalent_evenNihoExp_inv_all {t l i : ℕ} (ht2 : 2 < t) (ht : Even t)
    (hi : Nat.Coprime i (2 * t + 1)) :
    ¬ IsCyclotomicEquivalent (2 * t + 1)
        ((evenNihoExp t : ZMod (2 ^ (2 * t + 1) - 1))⁻¹).val (expFamily l i) := by
  rw [isCyclotomicEquivalent_inv_val_iff (by omega) (coprime_evenNihoExp_two_pow_sub_one ht)]
  exact not_isCyclotomicEquivalent_evenNihoExp_all ht2 ht hi

/-- For even $t > 2$ and $\gcd(i, 2t + 1) = 1$, the multiplicative inverse of the even Niho
exponent modulo $2^{2t + 1} - 1$ is never cyclotomic equivalent to $e((t + 2)/2, i)$. -/
theorem not_isCyclotomicEquivalent_evenNihoExp_inv {t i : ℕ} (ht2 : 2 < t) (ht : Even t)
    (hi : Nat.Coprime i (2 * t + 1)) :
    ¬ IsCyclotomicEquivalent (2 * t + 1)
        ((evenNihoExp t : ZMod (2 ^ (2 * t + 1) - 1))⁻¹).val (expFamily ((t + 2) / 2) i) :=
  not_isCyclotomicEquivalent_evenNihoExp_inv_all ht2 ht hi

/-- For odd $t > 1$ and $\gcd(k, 2t + 1) = 1$, the odd Niho exponent
$2^t + 2^{(3t + 1)/2} - 1$ is never cyclotomic equivalent to $e(l, k)$ modulo $2^{2t + 1} - 1$. -/
theorem not_isCyclotomicEquivalent_oddNihoExp {t l k : ℕ} (ht1 : 1 < t) (ht : Odd t)
    (hk : Nat.Coprime k (2 * t + 1)) :
    ¬ IsCyclotomicEquivalent (2 * t + 1) (oddNihoExp t) (expFamily l k) := by
  rw [isCyclotomicEquivalent_def]
  rintro (h1 | ⟨_, h2⟩)
  · exact not_inSameCyclotomicCoset_oddNihoExp ht1 ht hk h1
  · exact not_mem_cyclotomicCoset_oddNihoExp_inv ht1 ht hk h2

/-- For odd $t > 1$ and $\gcd(k, 2t + 1) = 1$, the multiplicative inverse of the odd Niho exponent
modulo $2^{2t + 1} - 1$ is never cyclotomic equivalent to $e(l, k)$. -/
theorem not_isCyclotomicEquivalent_oddNihoExp_inv {t l k : ℕ} (ht1 : 1 < t) (ht : Odd t)
    (hk : Nat.Coprime k (2 * t + 1)) :
    ¬ IsCyclotomicEquivalent (2 * t + 1)
        ((oddNihoExp t : ZMod (2 ^ (2 * t + 1) - 1))⁻¹).val (expFamily l k) := by
  rw [isCyclotomicEquivalent_inv_val_iff (by omega) (coprime_oddNihoExp_two_pow_sub_one ht)]
  exact not_isCyclotomicEquivalent_oddNihoExp ht1 ht hk

/-- At $t = 2$ ($n = 5$), the even Niho exponent $2^2 + 2^1 - 1 = 5$ equals $e(2, 2)$. -/
theorem evenNihoExp_two_eq_expFamily : evenNihoExp 2 = expFamily 2 2 := by
  rw [evenNihoExp_def, expFamily_succ_left, expFamily_one_left]; decide

/-- At $t = 2$ ($n = 5$), $e(3, 1) = 7$ lies in the $2$-cyclotomic coset of
$(2^2 + 2^1 - 1)^{-1} = 5^{-1} \equiv 25 \pmod{31}$. -/
theorem evenNihoExp_two_inv_mem_coset :
    (expFamily 3 1 : ZMod (2 ^ 5 - 1)) ∈
      ZMod.cyclotomicCoset (2 ^ 5 - 1) 2 ((evenNihoExp 2 : ZMod (2 ^ 5 - 1))⁻¹) := by
  rw [evenNihoExp_def, expFamily_one_right, show 2 ^ 5 - 1 = 31 from rfl,
    show 2 ^ 3 - 1 = 7 from rfl, show 2 ^ 2 + 2 ^ (2 / 2) - 1 = 5 from rfl,
    ZMod.mem_cyclotomicCoset]
  have hu5 : IsUnit ((5 : ℕ) : ZMod 31) := (ZMod.isUnit_iff_coprime 5 31).mpr (by decide)
  refine ⟨2, hu5.mul_left_cancel ?_⟩
  rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu5, one_mul]; decide

/-- At $t = 1$ ($n = 3$), the odd Niho exponent $2^1 + 2^2 - 1 = 5$ equals $e(2, 2)$. -/
theorem oddNihoExp_one_eq_expFamily : oddNihoExp 1 = expFamily 2 2 := by
  rw [oddNihoExp_def, expFamily_succ_left, expFamily_one_left]; decide

/-- At $t = 1$ ($n = 3$), the odd Niho exponent $5$ is cyclotomic equivalent modulo $2^3 - 1 = 7$
to the Gold exponent $e(2, 1) = 3$. -/
theorem isCyclotomicEquivalent_oddNihoExp_one :
    IsCyclotomicEquivalent 3 (oddNihoExp 1) (expFamily 2 1) := by
  rw [oddNihoExp_one_eq_expFamily]
  exact isCyclotomicEquivalent_expFamily_odd 2 (k := 1) (m := 1) (by omega) |> fun h ↦ by
    simpa using h.symm (by omega)

end Papers.arxiv_2211_13485

end
