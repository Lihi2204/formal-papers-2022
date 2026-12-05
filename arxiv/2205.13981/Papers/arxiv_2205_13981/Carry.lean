module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Shukai Wang, Xiaoxiao Li,
   "$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel", arXiv:2205.13981 (v1),
   https://arxiv.org/abs/2205.13981. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_13981.Defs

import TauCeti.Data.ZMod.MulCastHom

/-!
# Gray-Map Carry Identities and the Linearity Criterion

This module develops the carry operators $P$ and $P'$ and proves the carry identities from Section 2
and the start of Section 3 of Minjia Shi, Shukai Wang, and Xiaoxiao Li,
*$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel* (`arXiv:2205.13981v1`):

1. **Carry maps**: `carryBit`, `carryP`, and `carryP'`, with $p P(\mathbf{u}, \mathbf{v}) =
   (p - 1) p P'(\mathbf{u}, \mathbf{v})$ and invariance under adding $p$-torsion words.
2. **Gray additivity defect (Lemma 2)**: `extGrayMap_add`, `extGrayMap_add_carryP'`, and
   multi-summand carry absorption `exists_torsion_extGrayMap_sum`.
3. **Linearity characterization (Lemma 4)**: `isLinearCodeSet_zpZp2LinearCode_iff`.
4. **Polynomial forms for $p = 2, 3$**: `carryBit_two_eq`, `carryBit_three_eq`,
   `three_nsmul_carryP'_eq`, and the cubic carry formula `extGrayMap_add_three`.

## Main declarations

* `Papers.arxiv_2205_13981.carryBit`, `Papers.arxiv_2205_13981.carryP`,
  `Papers.arxiv_2205_13981.carryP'`.
* `Papers.arxiv_2205_13981.extGrayMap_add` (Lemma 2),
  `Papers.arxiv_2205_13981.extGrayMap_add_of_nsmul_eq_zero_left`,
  `Papers.arxiv_2205_13981.extGrayMap_add_add_carryP'`,
  `Papers.arxiv_2205_13981.exists_torsion_extGrayMap_sum`.
* `Papers.arxiv_2205_13981.isLinearCodeSet_zpZp2LinearCode_iff` (Lemma 4).
* `Papers.arxiv_2205_13981.carryBit_two_eq`, `Papers.arxiv_2205_13981.carryBit_three_eq`,
  `Papers.arxiv_2205_13981.three_nsmul_carryP'_eq`,
  `Papers.arxiv_2205_13981.extGrayMap_add_three`.

## Source correspondence

* `main.tex` (`arXiv:2205.13981v1`):
  * Lemma 2 (lines 265–318): `carryBit`, `carryP`, `extGrayMap_add`.
  * Remark 3 (lines 319–337): `carryP'`, `nsmul_carryP_eq`, `carryBit_two_eq`, `carryBit_three_eq`.
  * Lemma 4 (lines 339–360): `isLinearCodeSet_zpZp2LinearCode_iff`.
  * Section 3 (lines 372–373): `three_nsmul_carryP'_eq`, `extGrayMap_add_three`.
-/

public section

namespace Papers.arxiv_2205_13981

/-! ### 1. Carry operators `P` and `P'` -/

section CarryDefs

/-- Carry indicator `1` if `(a.val % p) + (b.val % p) ≥ p` and `0` otherwise, valued in
`ZMod p`. -/
def carryBit (p : ℕ) (a b : ZMod (p ^ 2)) : ZMod p :=
  if p ≤ a.val % p + b.val % p then 1 else 0

theorem carryBit_def (p : ℕ) (a b : ZMod (p ^ 2)) :
    carryBit p a b = if p ≤ a.val % p + b.val % p then 1 else 0 :=
  (rfl)

theorem carryBit_comm (p : ℕ) (a b : ZMod (p ^ 2)) :
    carryBit p a b = carryBit p b a := by
  simp only [carryBit_def, add_comm]

@[simp]
theorem carryBit_zero_left (p : ℕ) [NeZero p] (b : ZMod (p ^ 2)) : carryBit p 0 b = 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [carryBit_def, ZMod.val_zero, Nat.zero_mod, zero_add]
  simp [Nat.not_le_of_lt (Nat.mod_lt b.val hp)]

@[simp]
theorem carryBit_zero_right (p : ℕ) [NeZero p] (a : ZMod (p ^ 2)) : carryBit p a 0 = 0 := by
  rw [carryBit_comm, carryBit_zero_left]

private lemma zmod_val_mod_eq_castHom_val {p : ℕ} [Fact p.Prime] (a : ZMod (p ^ 2)) :
    a.val % p = (ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) a).val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

@[simp]
theorem carryBit_add_prime_mul_left {p : ℕ} [Fact p.Prime] (a b c : ZMod (p ^ 2)) :
    carryBit p (a + (p : ZMod (p ^ 2)) * c) b = carryBit p a b := by
  rw [carryBit_def, carryBit_def, zmod_val_mod_eq_castHom_val (a + (p : ZMod (p ^ 2)) * c),
    zmod_val_mod_eq_castHom_val a, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
    add_zero]

@[simp]
theorem carryBit_add_prime_mul_right {p : ℕ} [Fact p.Prime] (a b c : ZMod (p ^ 2)) :
    carryBit p a (b + (p : ZMod (p ^ 2)) * c) = carryBit p a b := by
  rw [carryBit_comm, carryBit_add_prime_mul_left, carryBit_comm]

theorem carryBit_eq_zero_of_mul_eq_zero_left {p : ℕ} [Fact p.Prime] {a : ZMod (p ^ 2)}
    (ha : (p : ZMod (p ^ 2)) * a = 0) (b : ZMod (p ^ 2)) :
    carryBit p a b = 0 := by
  have hp : p.Prime := Fact.out
  have hcast : ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) a = 0 :=
    (ZMod.natCast_mul_eq_zero_iff p (sq p).symm hp.ne_zero a).mp ha
  have hmod : a.val % p = 0 := by
    rw [zmod_val_mod_eq_castHom_val, hcast, ZMod.val_zero]
  rw [carryBit_def, hmod, zero_add]
  simp [Nat.not_le_of_lt (Nat.mod_lt b.val hp.pos)]

theorem carryBit_eq_zero_of_mul_eq_zero_right {p : ℕ} [Fact p.Prime] (a : ZMod (p ^ 2))
    {b : ZMod (p ^ 2)} (hb : (p : ZMod (p ^ 2)) * b = 0) :
    carryBit p a b = 0 := by
  rw [carryBit_comm]
  exact carryBit_eq_zero_of_mul_eq_zero_left hb a

/-- The carry vector $P(\mathbf{u}, \mathbf{v}) \in \mathbb{Z}_p^\alpha \times
\mathbb{Z}_{p^2}^\beta$. -/
def carryP (p α β : ℕ) (u v : ZpZp2Word p α β) : ZpZp2Word p α β :=
  (0, fun i ↦ ((carryBit p (u.2 i) (v.2 i)).val : ZMod (p ^ 2)))

theorem carryP_def (p α β : ℕ) (u v : ZpZp2Word p α β) :
    carryP p α β u v = (0, fun i ↦ ((carryBit p (u.2 i) (v.2 i)).val : ZMod (p ^ 2))) :=
  (rfl)

@[simp, grind =]
theorem carryP_apply_fst (p α β : ℕ) (u v : ZpZp2Word p α β) :
    (carryP p α β u v).1 = 0 :=
  (rfl)

@[simp, grind =]
theorem carryP_apply_snd (p α β : ℕ) (u v : ZpZp2Word p α β) (i : Fin β) :
    (carryP p α β u v).2 i = ((carryBit p (u.2 i) (v.2 i)).val : ZMod (p ^ 2)) :=
  (rfl)

theorem carryP_comm (p α β : ℕ) (u v : ZpZp2Word p α β) :
    carryP p α β u v = carryP p α β v u := by
  ext i
  · rfl
  · simp [carryBit_comm]

@[simp]
theorem carryP_zero_left (p α β : ℕ) [NeZero p] (v : ZpZp2Word p α β) :
    carryP p α β 0 v = 0 := by
  ext i <;> simp

@[simp]
theorem carryP_zero_right (p α β : ℕ) [NeZero p] (u : ZpZp2Word p α β) :
    carryP p α β u 0 = 0 := by
  ext i <;> simp

/-- The rescaled carry vector $P'(\mathbf{u}, \mathbf{v}) \in \mathbb{Z}_p^\alpha \times
\mathbb{Z}_{p^2}^\beta$, defined by multiplying the $\mathbb{Z}_{p^2}$-entries of
$P(\mathbf{u}, \mathbf{v})$ by $p - 1$ so that $p P(\mathbf{u}, \mathbf{v}) =
(p - 1) p P'(\mathbf{u}, \mathbf{v})$. -/
def carryP' (p α β : ℕ) (u v : ZpZp2Word p α β) : ZpZp2Word p α β :=
  (0, fun i ↦ ((p - 1 : ℕ) : ZMod (p ^ 2)) * ((carryBit p (u.2 i) (v.2 i)).val : ZMod (p ^ 2)))

theorem carryP'_def (p α β : ℕ) (u v : ZpZp2Word p α β) :
    carryP' p α β u v =
      (0, fun i ↦ ((p - 1 : ℕ) : ZMod (p ^ 2)) *
        ((carryBit p (u.2 i) (v.2 i)).val : ZMod (p ^ 2))) :=
  (rfl)

@[simp, grind =]
theorem carryP'_apply_fst (p α β : ℕ) (u v : ZpZp2Word p α β) :
    (carryP' p α β u v).1 = 0 :=
  (rfl)

@[simp, grind =]
theorem carryP'_apply_snd (p α β : ℕ) (u v : ZpZp2Word p α β) (i : Fin β) :
    (carryP' p α β u v).2 i =
      ((p - 1 : ℕ) : ZMod (p ^ 2)) * ((carryBit p (u.2 i) (v.2 i)).val : ZMod (p ^ 2)) :=
  (rfl)

theorem carryP'_comm (p α β : ℕ) (u v : ZpZp2Word p α β) :
    carryP' p α β u v = carryP' p α β v u := by
  ext i
  · rfl
  · simp [carryBit_comm]

@[simp]
theorem carryP'_zero_left (p α β : ℕ) [NeZero p] (v : ZpZp2Word p α β) :
    carryP' p α β 0 v = 0 := by
  ext i <;> simp

@[simp]
theorem carryP'_zero_right (p α β : ℕ) [NeZero p] (u : ZpZp2Word p α β) :
    carryP' p α β u 0 = 0 := by
  ext i <;> simp

private lemma zpZp2Word_nsmul_snd {p α β : ℕ} (n : ℕ) (w : ZpZp2Word p α β) (i : Fin β) :
    (n • w).2 i = (n : ZMod (p ^ 2)) * w.2 i := by
  change n • w.2 i = _
  rw [nsmul_eq_mul]

private lemma zmod_sq_prime_mul_prime_mul {p : ℕ} (x : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * x) = 0 := by
  rw [← mul_assoc, ← Nat.cast_mul, ← sq, ZMod.natCast_self, zero_mul]

private lemma zmod_sq_prime_mul_sub_one_sq {p : ℕ} (hp : 1 ≤ p) :
    ((p - 1 : ℕ) : ZMod (p ^ 2)) * (((p - 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
      (p : ZMod (p ^ 2)) := by
  have hnat : (p - 1) * ((p - 1) * p) + 2 * p ^ 2 = p ^ 2 * p + p := by
    zify [hp]
    ring
  have hcast := congrArg (Nat.cast (R := ZMod (p ^ 2))) hnat
  push_cast at hcast
  rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, zero_mul, add_zero, zero_add] at hcast
  exact hcast

theorem nsmul_nsmul_carryP'_eq_zero {p α β : ℕ} (u v : ZpZp2Word p α β) :
    p • (p • carryP' p α β u v) = 0 := by
  ext i
  · simp
  · rw [zpZp2Word_nsmul_snd, zpZp2Word_nsmul_snd, Prod.snd_zero, Pi.zero_apply]
    exact zmod_sq_prime_mul_prime_mul _

theorem nsmul_nsmul_carryP_eq_zero {p α β : ℕ} (u v : ZpZp2Word p α β) :
    p • (p • carryP p α β u v) = 0 := by
  ext i
  · simp
  · rw [zpZp2Word_nsmul_snd, zpZp2Word_nsmul_snd, Prod.snd_zero, Pi.zero_apply]
    exact zmod_sq_prime_mul_prime_mul _

/-- Identity $p P(\mathbf{u}, \mathbf{v}) = (p - 1) p P'(\mathbf{u}, \mathbf{v})$. -/
theorem nsmul_carryP_eq {p α β : ℕ} (hp : 1 ≤ p) (u v : ZpZp2Word p α β) :
    p • carryP p α β u v = (p - 1) • (p • carryP' p α β u v) := by
  ext i
  · simp
  · rw [zpZp2Word_nsmul_snd, zpZp2Word_nsmul_snd, zpZp2Word_nsmul_snd,
      carryP_apply_snd, carryP'_apply_snd]
    calc
      (p : ZMod (p ^ 2)) * ((carryBit p (u.2 i) (v.2 i)).val : ZMod (p ^ 2))
          = (((p - 1 : ℕ) : ZMod (p ^ 2)) * (((p - 1 : ℕ) : ZMod (p ^ 2)) *
              (p : ZMod (p ^ 2)))) * ((carryBit p (u.2 i) (v.2 i)).val : ZMod (p ^ 2)) := by
            rw [zmod_sq_prime_mul_sub_one_sq hp]
      _ = ((p - 1 : ℕ) : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) *
            (((p - 1 : ℕ) : ZMod (p ^ 2)) *
              ((carryBit p (u.2 i) (v.2 i)).val : ZMod (p ^ 2)))) := by ring

theorem carryP_add_nsmul_left {p α β : ℕ} [Fact p.Prime] {t : ZpZp2Word p α β}
    (ht : p • t = 0) (u v : ZpZp2Word p α β) :
    carryP p α β (u + t) v = carryP p α β u v := by
  have hp : p.Prime := Fact.out
  ext i
  · rfl
  · simp only [carryP_apply_snd, Prod.snd_add, Pi.add_apply]
    have hti : (p : ZMod (p ^ 2)) * t.2 i = 0 := by
      have h := congrFun (congrArg Prod.snd ht) i
      simpa [zpZp2Word_nsmul_snd] using h
    obtain ⟨c, hc⟩ := (ZMod.mem_range_primePowMulHom_iff (p := p) (t := 2) (by decide)
      hp.ne_zero).mpr hti
    rw [← hc, ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one,
      mul_comm (c.cast : ZMod (p ^ 2)) (p : ZMod (p ^ 2)), carryBit_add_prime_mul_left]

theorem carryP_add_nsmul_right {p α β : ℕ} [Fact p.Prime] {t : ZpZp2Word p α β}
    (ht : p • t = 0) (u v : ZpZp2Word p α β) :
    carryP p α β u (v + t) = carryP p α β u v := by
  rw [carryP_comm, carryP_add_nsmul_left ht, carryP_comm]

theorem carryP'_add_nsmul_left {p α β : ℕ} [Fact p.Prime] {t : ZpZp2Word p α β}
    (ht : p • t = 0) (u v : ZpZp2Word p α β) :
    carryP' p α β (u + t) v = carryP' p α β u v := by
  have hp : p.Prime := Fact.out
  ext i
  · rfl
  · simp only [carryP'_apply_snd, Prod.snd_add, Pi.add_apply]
    have hti : (p : ZMod (p ^ 2)) * t.2 i = 0 := by
      have h := congrFun (congrArg Prod.snd ht) i
      simpa [zpZp2Word_nsmul_snd] using h
    obtain ⟨c, hc⟩ := (ZMod.mem_range_primePowMulHom_iff (p := p) (t := 2) (by decide)
      hp.ne_zero).mpr hti
    rw [← hc, ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one,
      mul_comm (c.cast : ZMod (p ^ 2)) (p : ZMod (p ^ 2)), carryBit_add_prime_mul_left]

theorem carryP'_add_nsmul_right {p α β : ℕ} [Fact p.Prime] {t : ZpZp2Word p α β}
    (ht : p • t = 0) (u v : ZpZp2Word p α β) :
    carryP' p α β u (v + t) = carryP' p α β u v := by
  rw [carryP'_comm, carryP'_add_nsmul_left ht, carryP'_comm]

theorem carryP'_eq_zero_of_nsmul_eq_zero_left {p α β : ℕ} [Fact p.Prime] {u : ZpZp2Word p α β}
    (hu : p • u = 0) (v : ZpZp2Word p α β) :
    carryP' p α β u v = 0 := by
  ext i
  · rfl
  · have hui : (p : ZMod (p ^ 2)) * u.2 i = 0 := by
      have h := congrFun (congrArg Prod.snd hu) i
      simpa [zpZp2Word_nsmul_snd] using h
    simp [carryBit_eq_zero_of_mul_eq_zero_left hui]

theorem carryP'_eq_zero_of_nsmul_eq_zero_right {p α β : ℕ} [Fact p.Prime]
    (u : ZpZp2Word p α β) {v : ZpZp2Word p α β} (hv : p • v = 0) :
    carryP' p α β u v = 0 := by
  rw [carryP'_comm]
  exact carryP'_eq_zero_of_nsmul_eq_zero_left hv u

end CarryDefs

/-! ### 2. Lemma 2 and multi-summand carry absorption -/

section GrayAdditivity

private lemma nat_mod_sq_div_cast_zmod {p : ℕ} (hp : 0 < p) (N : ℕ) :
    (((N % (p ^ 2)) / p : ℕ) : ZMod p) = ((N / p : ℕ) : ZMod p) := by
  have hdiv : N / p = p * (N / p ^ 2) + (N % p ^ 2) / p := by
    have hsplit : N = p * (p * (N / p ^ 2)) + N % p ^ 2 := by
      rw [← mul_assoc, ← sq, Nat.div_add_mod]
    conv_lhs => rw [hsplit]
    rw [Nat.mul_add_div hp]
  rw [hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

private lemma natCast_mod_eq_castHom {p : ℕ} [Fact p.Prime] (x : ZMod (p ^ 2)) :
    ((x.val % p : ℕ) : ZMod p) = ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) x := by
  have h := congrArg (Nat.cast (R := ZMod p)) (Nat.div_add_mod x.val p)
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at h
  rw [h, ZMod.castHom_apply, ZMod.cast_eq_val]

/-- Single-coordinate Gray-map additivity defect:
$\phi(a + b) = \phi(a) + \phi(b) + \phi(p P(a, b))$. -/
theorem grayMap_add {p : ℕ} [Fact p.Prime] (a b : ZMod (p ^ 2)) :
    grayMap p (a + b) = grayMap p a + grayMap p b +
      grayMap p ((p : ZMod (p ^ 2)) * ((carryBit p a b).val : ZMod (p ^ 2))) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcarry :
      grayMap p ((p : ZMod (p ^ 2)) * ((carryBit p a b).val : ZMod (p ^ 2))) =
        Function.const (Fin p) (carryBit p a b) := by
    rw [mul_comm, ← ZMod.cast_eq_val, grayMap_cast_mul]
  have hmod : (((a + b).val % p : ℕ) : ZMod p) =
      ((a.val % p : ℕ) : ZMod p) + ((b.val % p : ℕ) : ZMod p) := by
    rw [natCast_mod_eq_castHom, natCast_mod_eq_castHom, natCast_mod_eq_castHom, map_add]
  have hquot : (((a + b).val / p : ℕ) : ZMod p) =
      ((a.val / p : ℕ) : ZMod p) + ((b.val / p : ℕ) : ZMod p) + carryBit p a b := by
    rw [ZMod.val_add, nat_mod_sq_div_cast_zmod hp.pos]
    have hdecomp : a.val + b.val =
        p * (a.val / p + b.val / p) + (a.val % p + b.val % p) := by
      calc a.val + b.val
          = (p * (a.val / p) + a.val % p) + (p * (b.val / p) + b.val % p) := by
            rw [Nat.div_add_mod, Nat.div_add_mod]
        _ = p * (a.val / p + b.val / p) + (a.val % p + b.val % p) := by ring
    rw [hdecomp, Nat.mul_add_div hp.pos, Nat.cast_add, Nat.cast_add]
    congr 1
    rw [carryBit_def]
    have ha_rem : a.val % p < p := Nat.mod_lt _ hp.pos
    have hb_rem : b.val % p < p := Nat.mod_lt _ hp.pos
    split_ifs with hle
    · have hdiv1 : (a.val % p + b.val % p) / p = 1 := by
        apply Nat.div_eq_of_lt_le
        · simpa using hle
        · omega
      rw [hdiv1, Nat.cast_one]
    · have hdiv0 : (a.val % p + b.val % p) / p = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_not_ge hle)
      rw [hdiv0, Nat.cast_zero]
  ext j
  rw [Pi.add_apply, Pi.add_apply, hcarry, Function.const_apply, grayMap_apply, grayMap_apply,
    grayMap_apply, hmod, hquot]
  ring

/-- Lemma 2: for all $\mathbf{u}, \mathbf{v} \in \mathbb{Z}_p^\alpha \times
\mathbb{Z}_{p^2}^\beta$, $\Phi(\mathbf{u} + \mathbf{v}) = \Phi(\mathbf{u}) + \Phi(\mathbf{v}) +
\Phi(p P(\mathbf{u}, \mathbf{v}))$. -/
theorem extGrayMap_add {p α β : ℕ} [Fact p.Prime] (u v : ZpZp2Word p α β) :
    extGrayMap p α β (u + v) =
      extGrayMap p α β u + extGrayMap p α β v +
        extGrayMap p α β (p • carryP p α β u v) := by
  ext x
  rcases x with i | ⟨j, k⟩
  · simp
  · simp only [Pi.add_apply, extGrayMap_apply_inr, Prod.snd_add]
    rw [zpZp2Word_nsmul_snd, carryP_apply_snd]
    exact congrFun (grayMap_add (u.2 j) (v.2 j)) k

/-- Adding a $p$-torsion word on the left is linear under $\Phi$. -/
theorem extGrayMap_add_of_nsmul_eq_zero_left {p α β : ℕ} [Fact p.Prime]
    {u : ZpZp2Word p α β} (hu : p • u = 0) (v : ZpZp2Word p α β) :
    extGrayMap p α β (u + v) = extGrayMap p α β u + extGrayMap p α β v := by
  have hp : p.Prime := Fact.out
  rw [extGrayMap_add]
  have hzero : p • carryP p α β u v = 0 := by
    rw [nsmul_carryP_eq hp.one_lt.le, carryP'_eq_zero_of_nsmul_eq_zero_left hu, nsmul_zero,
      smul_zero]
  rw [hzero, extGrayMap_zero, add_zero]

/-- Adding a $p$-torsion word on the right is linear under $\Phi$. -/
theorem extGrayMap_add_of_nsmul_eq_zero_right {p α β : ℕ} [Fact p.Prime]
    (u : ZpZp2Word p α β) {v : ZpZp2Word p α β} (hv : p • v = 0) :
    extGrayMap p α β (u + v) = extGrayMap p α β u + extGrayMap p α β v := by
  rw [add_comm u v, extGrayMap_add_of_nsmul_eq_zero_left hv u, add_comm]

/-- Scalar multiplication on a $p$-torsion word commutes with $\Phi$. -/
theorem extGrayMap_nsmul_of_nsmul_eq_zero {p α β : ℕ} [Fact p.Prime]
    {w : ZpZp2Word p α β} (hw : p • w = 0) (m : ℕ) :
    extGrayMap p α β (m • w) = (m : ZMod p) • extGrayMap p α β w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpm : p • (m • w) = 0 := by rw [smul_comm, hw, smul_zero]
    rw [succ_nsmul, extGrayMap_add_of_nsmul_eq_zero_left hpm w, ih, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul]

/-- Variant of Lemma 2 using $P'$: $\Phi(\mathbf{u} + \mathbf{v}) = \Phi(\mathbf{u}) +
\Phi(\mathbf{v}) + (p - 1)\Phi(p P'(\mathbf{u}, \mathbf{v}))$. -/
theorem extGrayMap_add_carryP' {p α β : ℕ} [Fact p.Prime] (u v : ZpZp2Word p α β) :
    extGrayMap p α β (u + v) =
      extGrayMap p α β u + extGrayMap p α β v +
        ((p - 1 : ℕ) : ZMod p) • extGrayMap p α β (p • carryP' p α β u v) := by
  have hp : p.Prime := Fact.out
  rw [extGrayMap_add, nsmul_carryP_eq hp.one_lt.le,
    extGrayMap_nsmul_of_nsmul_eq_zero (nsmul_nsmul_carryP'_eq_zero u v)]

/-- Absorbing the carry term on the left: $\Phi(\mathbf{u} + \mathbf{v} + p P'(\mathbf{u},
\mathbf{v})) = \Phi(\mathbf{u}) + \Phi(\mathbf{v})$. -/
theorem extGrayMap_add_add_carryP' {p α β : ℕ} [Fact p.Prime] (u v : ZpZp2Word p α β) :
    extGrayMap p α β (u + v + p • carryP' p α β u v) =
      extGrayMap p α β u + extGrayMap p α β v := by
  have hp : p.Prime := Fact.out
  rw [extGrayMap_add_of_nsmul_eq_zero_right _ (nsmul_nsmul_carryP'_eq_zero u v),
    extGrayMap_add_carryP', add_assoc]
  have hcancel :
      ((p - 1 : ℕ) : ZMod p) • extGrayMap p α β (p • carryP' p α β u v) +
        extGrayMap p α β (p • carryP' p α β u v) = 0 := by
    have hcoeff : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hp.one_lt.le, ZMod.natCast_self]
    calc ((p - 1 : ℕ) : ZMod p) • extGrayMap p α β (p • carryP' p α β u v) +
          extGrayMap p α β (p • carryP' p α β u v)
        = (((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p)) •
            extGrayMap p α β (p • carryP' p α β u v) := by
          rw [add_smul, Nat.cast_one, one_smul]
      _ = 0 := by rw [hcoeff, zero_smul]
  rw [hcancel, add_zero]

/-- Multi-summand carry absorption: any finite sum $\sum_{i \in s} \Phi(f(i))$ equals
$\Phi\bigl(\sum_{i \in s} f(i) + t\bigr)$ for a $p$-torsion carry sum $t$. -/
theorem exists_torsion_extGrayMap_sum {p α β : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ZpZp2Word p α β) :
    ∃ t : ZpZp2Word p α β, p • t = 0 ∧
      ∑ i ∈ s, extGrayMap p α β (f i) = extGrayMap p α β (∑ i ∈ s, f i + t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, smul_zero p, by simp⟩
  | @insert a s has ih =>
    obtain ⟨t, ht, hsum⟩ := ih
    rw [Finset.sum_insert has, hsum, ← extGrayMap_add_add_carryP', Finset.sum_insert has]
    refine ⟨t + p • carryP' p α β (f a) (∑ i ∈ s, f i + t), ?_, ?_⟩
    · rw [smul_add, ht, nsmul_nsmul_carryP'_eq_zero, add_zero]
    · congr 1
      abel

end GrayAdditivity

/-! ### 3. Linearity criterion and `p = 2, 3` carry polynomials -/

section LinearityAndSpecialPrimes

/-- Lemma 4: a $\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear code $C = \Phi(\mathcal{C})$
is $\mathbb{Z}_p$-linear if and only if $p P'(\mathbf{u}, \mathbf{v}) \in \mathcal{C}$ for all
$\mathbf{u}, \mathbf{v} \in \mathcal{C}$. -/
theorem isLinearCodeSet_zpZp2LinearCode_iff {p α β : ℕ} [Fact p.Prime]
    (C : ZpZp2AdditiveCode p α β) :
    IsLinearCodeSet (zpZp2LinearCode C) ↔
      ∀ u ∈ C, ∀ v ∈ C, p • carryP' p α β u v ∈ C := by
  have hp : p.Prime := Fact.out
  rw [isLinearCodeSet_def]
  constructor
  · rintro ⟨W, hW⟩ u hu v hv
    have huW : extGrayMap p α β u ∈ W := by
      rw [← SetLike.mem_coe, hW, mem_zpZp2LinearCode_iff]
      exact ⟨u, hu, rfl⟩
    have hvW : extGrayMap p α β v ∈ W := by
      rw [← SetLike.mem_coe, hW, mem_zpZp2LinearCode_iff]
      exact ⟨v, hv, rfl⟩
    have huvW : extGrayMap p α β (u + v) ∈ W := by
      rw [← SetLike.mem_coe, hW, mem_zpZp2LinearCode_iff]
      exact ⟨u + v, C.add_mem hu hv, rfl⟩
    have hdiff :
        ((p - 1 : ℕ) : ZMod p) • extGrayMap p α β (p • carryP' p α β u v) ∈ W := by
      have heq :
          ((p - 1 : ℕ) : ZMod p) • extGrayMap p α β (p • carryP' p α β u v) =
            extGrayMap p α β (u + v) - (extGrayMap p α β u + extGrayMap p α β v) := by
        rw [extGrayMap_add_carryP']
        abel
      rw [heq]
      exact W.sub_mem huvW (W.add_mem huW hvW)
    have hsmul :
        ((p - 1 : ℕ) : ZMod p) •
          (((p - 1 : ℕ) : ZMod p) • extGrayMap p α β (p • carryP' p α β u v)) ∈ W :=
      W.smul_mem _ hdiff
    have hsq : ((p - 1 : ℕ) : ZMod p) * ((p - 1 : ℕ) : ZMod p) = 1 := by
      have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_one (R := ZMod p), ← Nat.cast_add,
          Nat.sub_add_cancel hp.one_lt.le, ZMod.natCast_self]
      rw [hcast]
      ring
    rw [smul_smul, hsq, one_smul] at hsmul
    have hmem : extGrayMap p α β (p • carryP' p α β u v) ∈ zpZp2LinearCode C := by
      rwa [← hW]
    obtain ⟨w, hwC, hw⟩ := mem_zpZp2LinearCode_iff.mp hmem
    rwa [← extGrayMap_injective hw]
  · intro hcarry
    have hadd : ∀ x ∈ zpZp2LinearCode C, ∀ y ∈ zpZp2LinearCode C,
        x + y ∈ zpZp2LinearCode C := by
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := mem_zpZp2LinearCode_iff.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_zpZp2LinearCode_iff.mp hy
      exact mem_zpZp2LinearCode_iff.mpr
        ⟨u + v + p • carryP' p α β u v, C.add_mem (C.add_mem hu hv) (hcarry u hu v hv),
          extGrayMap_add_add_carryP' u v⟩
    have hneg : ∀ x ∈ zpZp2LinearCode C, -x ∈ zpZp2LinearCode C := by
      intro x hx
      have hzero_sub : ((p - 1 : ℕ) : ZMod p) • x = -x := by
        have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
          rw [eq_neg_iff_add_eq_zero, ← Nat.cast_one (R := ZMod p), ← Nat.cast_add,
            Nat.sub_add_cancel hp.one_lt.le, ZMod.natCast_self]
        rw [hcast, neg_one_smul]
      rw [← hzero_sub]
      have hnsmul : ∀ k : ℕ, (k : ZMod p) • x ∈ zpZp2LinearCode C := by
        intro k
        induction k with
        | zero =>
          rw [Nat.cast_zero, zero_smul]
          exact zero_mem_zpZp2LinearCode C
        | succ k ih =>
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          exact hadd _ ih _ hx
      exact hnsmul (p - 1)
    let S : AddSubgroup (ZpZp2Image p α β) :=
      { carrier := zpZp2LinearCode C
        zero_mem' := zero_mem_zpZp2LinearCode C
        add_mem' := fun hx hy ↦ hadd _ hx _ hy
        neg_mem' := fun hx ↦ hneg _ hx }
    exact ⟨AddSubgroup.toZModSubmodule p S, rfl⟩

/-- Remark (`p = 2`): $P(u', v') = u' v'$ in $\mathbb{Z}_2$. -/
theorem carryBit_two_eq (a b : ZMod (2 ^ 2)) :
    carryBit 2 a b =
      ((a.val % 2 : ℕ) : ZMod 2) * ((b.val % 2 : ℕ) : ZMod 2) := by
  rw [carryBit_def]
  have ha : a.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : b.val % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases ha0 : a.val % 2 <;> interval_cases hb0 : b.val % 2 <;> decide

/-- Remark (`p = 3`): $P(u', v') = 2 u' v' (1 + u' + v')$ in $\mathbb{Z}_3$. -/
theorem carryBit_three_eq (a b : ZMod (3 ^ 2)) :
    carryBit 3 a b =
      2 * ((a.val % 3 : ℕ) : ZMod 3) * ((b.val % 3 : ℕ) : ZMod 3) *
        (1 + ((a.val % 3 : ℕ) : ZMod 3) + ((b.val % 3 : ℕ) : ZMod 3)) := by
  rw [carryBit_def]
  have ha : a.val % 3 < 3 := Nat.mod_lt _ (by decide)
  have hb : b.val % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases ha0 : a.val % 3 <;> interval_cases hb0 : b.val % 3 <;> decide

private lemma three_mul_eq_three_mul_mod (x : ZMod (3 ^ 2)) :
    (3 : ZMod (3 ^ 2)) * x = (3 : ZMod (3 ^ 2)) * ((x.val % 3 : ℕ) : ZMod (3 ^ 2)) := by
  have hdiv := congrArg (fun n : ℕ ↦ (3 : ZMod (3 ^ 2)) * (n : ZMod (3 ^ 2)))
    (Nat.div_add_mod x.val 3)
  rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc,
    show (3 : ZMod (3 ^ 2)) * ((3 : ℕ) : ZMod (3 ^ 2)) = 0 by decide, zero_mul, zero_add] at hdiv
  simpa [ZMod.natCast_zmod_val] using hdiv.symm

private lemma three_mul_carryBit_eq_cubic (a b : ZMod (3 ^ 2)) :
    (3 : ZMod (3 ^ 2)) * (2 : ZMod (3 ^ 2)) * ((carryBit 3 a b).val : ZMod (3 ^ 2)) =
      (3 : ZMod (3 ^ 2)) * (a * b + a * a * b + a * b * b) := by
  set a' : ZMod (3 ^ 2) := ((a.val % 3 : ℕ) : ZMod (3 ^ 2))
  set b' : ZMod (3 ^ 2) := ((b.val % 3 : ℕ) : ZMod (3 ^ 2))
  have ha' : (3 : ZMod (3 ^ 2)) * a = (3 : ZMod (3 ^ 2)) * a' := three_mul_eq_three_mul_mod a
  have hb' : (3 : ZMod (3 ^ 2)) * b = (3 : ZMod (3 ^ 2)) * b' := three_mul_eq_three_mul_mod b
  have hab : (3 : ZMod (3 ^ 2)) * (a * b) = (3 : ZMod (3 ^ 2)) * (a' * b') := by
    calc (3 : ZMod (3 ^ 2)) * (a * b) = ((3 : ZMod (3 ^ 2)) * a) * b := by ring
      _ = ((3 : ZMod (3 ^ 2)) * a') * b := by rw [ha']
      _ = ((3 : ZMod (3 ^ 2)) * b) * a' := by ring
      _ = ((3 : ZMod (3 ^ 2)) * b') * a' := by rw [hb']
      _ = (3 : ZMod (3 ^ 2)) * (a' * b') := by ring
  have haab : (3 : ZMod (3 ^ 2)) * (a * a * b) = (3 : ZMod (3 ^ 2)) * (a' * a' * b') := by
    calc (3 : ZMod (3 ^ 2)) * (a * a * b) = ((3 : ZMod (3 ^ 2)) * a) * (a * b) := by ring
      _ = ((3 : ZMod (3 ^ 2)) * (a * b)) * a' := by rw [ha']; ring
      _ = ((3 : ZMod (3 ^ 2)) * (a' * b')) * a' := by rw [hab]
      _ = (3 : ZMod (3 ^ 2)) * (a' * a' * b') := by ring
  have habb : (3 : ZMod (3 ^ 2)) * (a * b * b) = (3 : ZMod (3 ^ 2)) * (a' * b' * b') := by
    calc (3 : ZMod (3 ^ 2)) * (a * b * b) = ((3 : ZMod (3 ^ 2)) * b) * (a * b) := by ring
      _ = ((3 : ZMod (3 ^ 2)) * (a * b)) * b' := by rw [hb']; ring
      _ = ((3 : ZMod (3 ^ 2)) * (a' * b')) * b' := by rw [hab]
      _ = (3 : ZMod (3 ^ 2)) * (a' * b' * b') := by ring
  rw [mul_add, mul_add, hab, haab, habb, ← mul_add, ← mul_add]
  simp only [a', b', carryBit_def]
  have ha : a.val % 3 < 3 := Nat.mod_lt _ (by decide)
  have hb : b.val % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases ha0 : a.val % 3 <;> interval_cases hb0 : b.val % 3 <;> decide

/-- For $p = 3$, $3 P'(\mathbf{u}, \mathbf{v}) = 3 (\mathbf{u} * \mathbf{v} +
\mathbf{u} * \mathbf{u} * \mathbf{v} + \mathbf{u} * \mathbf{v} * \mathbf{v})$ on the
$\mathbb{Z}_9$-coordinates. -/
theorem three_nsmul_carryP'_eq {α β : ℕ} (u v : ZpZp2Word 3 α β) :
    3 • carryP' 3 α β u v =
      (0, fun i ↦ (3 : ZMod (3 ^ 2)) *
        (u.2 i * v.2 i + u.2 i * u.2 i * v.2 i + u.2 i * v.2 i * v.2 i)) := by
  ext i
  · simp
  · rw [zpZp2Word_nsmul_snd, carryP'_apply_snd]
    dsimp only
    rw [Nat.cast_ofNat, show ((3 - 1 : ℕ) : ZMod (3 ^ 2)) = 2 by decide, ← mul_assoc]
    exact three_mul_carryBit_eq_cubic (u.2 i) (v.2 i)

/-- Section 3 ($p = 3$) cubic additivity formula:
$\Phi(\mathbf{u} + \mathbf{v}) = \Phi(\mathbf{u}) + \Phi(\mathbf{v}) +
2\Phi(3(\mathbf{u} * \mathbf{v} + \mathbf{u} * \mathbf{u} * \mathbf{v} +
\mathbf{u} * \mathbf{v} * \mathbf{v}))$. -/
theorem extGrayMap_add_three {α β : ℕ} (u v : ZpZp2Word 3 α β) :
    extGrayMap 3 α β (u + v) =
      extGrayMap 3 α β u + extGrayMap 3 α β v +
        (2 : ZMod 3) • extGrayMap 3 α β
          (0, fun i ↦ (3 : ZMod (3 ^ 2)) *
            (u.2 i * v.2 i + u.2 i * u.2 i * v.2 i + u.2 i * v.2 i * v.2 i)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [extGrayMap_add_carryP', three_nsmul_carryP'_eq]
  rfl

end LinearityAndSpecialPrimes

end Papers.arxiv_2205_13981
