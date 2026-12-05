module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076 (v1),
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01076.BarrettCertificates
public import Papers.arxiv_2211_01076.RabinCertificates

/-!
# Irreducibility Certificates and Orbit Helpers for Example 7.4(1)

This module provides orbit-preservation helpers (`X ↦ X + 1` and `X ↦ -X`), Kronecker bridge
lemmas, and verified base-`4` Barrett and Rabin irreducibility certificates for all orbit
representatives appearing in Example 7.4(1) (`arXiv:2211.01076v1`, `main.tex:443-445`):
degrees `6`, `14`, `18`, `20`, `24`, `28`, and `95` over `ZMod 3`.

## Main declarations

* `comp_X_add_one_props`, `derivative_comp_X_add_one`, `comp_neg_X_even_props`,
  `derivative_comp_neg_X`, `flipMonic`, `flipMonic_invol`, `flipMonic_props`, `shift1`,
  `shift1_spec`, `negOdd_even_spec`, `orbit3`, `orbit3_def`, `orbit3_spec`, `orbit3_deriv2_zero`,
  `nodup_map_polyOfNat`.
* `certPolyNat`, `f6aList`, `f6bList`, `f6cList`, `certDeg14`, `certDeg18`, `certDeg20`,
  `certDeg24`, `certDeg28`, `certDeg95`, with certified soundness theorems `f6a_spec`, `f6b_spec`,
  `f6c_spec`, `certDeg14_spec`, `certDeg18_spec`, `certDeg20_spec`, `certDeg24_spec`,
  `certDeg28_spec`, and `certDeg95_spec`.
-/

public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Algebraic Orbit Helpers and Kronecker Bridges -/

section Helpers

private lemma comp_X_add_one_invol (f : (ZMod 3)[X]) :
    (f.comp (X + 1)).comp (X - 1) = f := by
  rw [comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X]

/-- Translation `f ↦ f(X + 1)` preserves `Monic`, `Irreducible`, and `natDegree`. -/
theorem comp_X_add_one_props {f : (ZMod 3)[X]} {d : ℕ}
    (hmon : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = d) :
    (f.comp (X + 1)).Monic ∧ Irreducible (f.comp (X + 1)) ∧ (f.comp (X + 1)).natDegree = d := by
  have h1 : (X + 1 : (ZMod 3)[X]) = X + C 1 := by rw [C_1]
  have hmon' : (f.comp (X + 1)).Monic := by
    rw [h1]; exact hmon.comp (monic_X_add_C 1) (by rw [natDegree_X_add_C]; decide)
  have hdeg' : (f.comp (X + 1)).natDegree = d := by
    rw [h1, natDegree_comp, natDegree_X_add_C, mul_one, hdeg]
  have hirr' : Irreducible (f.comp (X + 1)) := by
    refine ⟨fun hu ↦ hirr.not_isUnit ?_, fun a b hab ↦ ?_⟩
    · rw [← comp_X_add_one_invol f]; exact hu.map (compRingHom (X - 1))
    · have hfab : f = a.comp (X - 1) * b.comp (X - 1) := by
        rw [← mul_comp, ← hab, comp_X_add_one_invol]
      rcases hirr.isUnit_or_isUnit hfab with ha | hb
      · left
        have hcomp : (a.comp (X - 1)).comp (X + 1) = a := by
          rw [comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X]
        rw [← hcomp]; exact ha.map (compRingHom (X + 1))
      · right
        have hcomp : (b.comp (X - 1)).comp (X + 1) = b := by
          rw [comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X]
        rw [← hcomp]; exact hb.map (compRingHom (X + 1))
  exact ⟨hmon', hirr', hdeg'⟩

/-- Formal derivative commutes with translation `X ↦ X + 1`. -/
theorem derivative_comp_X_add_one (f : (ZMod 3)[X]) :
    derivative (f.comp (X + 1)) = (derivative f).comp (X + 1) := by
  rw [derivative_comp, derivative_add, derivative_X, derivative_one, add_zero, one_mul]

private lemma comp_neg_X_invol (f : (ZMod 3)[X]) : (f.comp (-X)).comp (-X) = f := by
  rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]

private lemma natDegree_comp_neg_X (f : (ZMod 3)[X]) : (f.comp (-X)).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]

private lemma leadingCoeff_comp_neg_X (f : (ZMod 3)[X]) :
    (f.comp (-X)).leadingCoeff = f.leadingCoeff * (-1 : ZMod 3) ^ f.natDegree := by
  rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; decide), leadingCoeff_neg,
    leadingCoeff_X]

private lemma irreducible_comp_neg_X {f : (ZMod 3)[X]} (hirr : Irreducible f) :
    Irreducible (f.comp (-X)) := by
  refine ⟨fun hu ↦ hirr.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · rw [← comp_neg_X_invol f]; exact hu.map (compRingHom (-X))
  · have hfab : f = a.comp (-X) * b.comp (-X) := by rw [← mul_comp, ← hab, comp_neg_X_invol]
    rcases hirr.isUnit_or_isUnit hfab with ha | hb
    · left; rw [← comp_neg_X_invol a]; exact ha.map (compRingHom (-X))
    · right; rw [← comp_neg_X_invol b]; exact hb.map (compRingHom (-X))

/-- For even degree `d`, `f ↦ f(-X)` preserves `Monic`, `Irreducible`, and `natDegree`. -/
theorem comp_neg_X_even_props {f : (ZMod 3)[X]} {d : ℕ} (heven : Even d)
    (hmon : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = d) :
    (f.comp (-X)).Monic ∧ Irreducible (f.comp (-X)) ∧ (f.comp (-X)).natDegree = d := by
  refine ⟨?_, irreducible_comp_neg_X hirr, by rw [natDegree_comp_neg_X, hdeg]⟩
  rw [Monic, leadingCoeff_comp_neg_X, hmon.leadingCoeff, one_mul, hdeg, heven.neg_one_pow]

/-- Formal derivative of `f(-X)` equals `-(derivative f)(-X)`. -/
theorem derivative_comp_neg_X (f : (ZMod 3)[X]) :
    derivative (f.comp (-X)) = -(derivative f).comp (-X) := by
  rw [derivative_comp, derivative_neg, derivative_X, neg_one_mul]

/-- Monic sign-flip `f ↦ (-1) ^ deg(f) * f(-X)` on `(ZMod 3)[X]`. -/
noncomputable def flipMonic (f : (ZMod 3)[X]) : (ZMod 3)[X] :=
  C ((-1 : ZMod 3) ^ f.natDegree) * f.comp (-X)

/-- Unfolding lemma for `flipMonic`. -/
theorem flipMonic_def (f : (ZMod 3)[X]) :
    flipMonic f = C ((-1 : ZMod 3) ^ f.natDegree) * f.comp (-X) := by rw [flipMonic]

/-- `flipMonic` is an involution on `(ZMod 3)[X]`. -/
theorem flipMonic_invol (f : (ZMod 3)[X]) : flipMonic (flipMonic f) = f := by
  have hu : ((-1 : ZMod 3) ^ f.natDegree) ≠ 0 := pow_ne_zero _ (by decide)
  have hdeg : (flipMonic f).natDegree = f.natDegree := by
    rw [flipMonic_def, natDegree_C_mul hu, natDegree_comp_neg_X]
  rw [flipMonic_def, hdeg, flipMonic_def, mul_comp, C_comp, comp_neg_X_invol, ← mul_assoc,
    ← map_mul, ← mul_pow, neg_mul_neg, one_mul, one_pow, map_one, one_mul]

/-- `flipMonic` preserves `Monic`, `Irreducible`, and `natDegree`. -/
theorem flipMonic_props {f : (ZMod 3)[X]} {d : ℕ}
    (hmon : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = d) :
    (flipMonic f).Monic ∧ Irreducible (flipMonic f) ∧ (flipMonic f).natDegree = d := by
  have hu : IsUnit (C ((-1 : ZMod 3) ^ f.natDegree)) :=
    isUnit_C.mpr ((pow_ne_zero _ (by decide)).isUnit)
  have hmon' : (flipMonic f).Monic := by
    rw [Monic, flipMonic_def, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp_neg_X,
      hmon.leadingCoeff, one_mul, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hdeg' : (flipMonic f).natDegree = d := by
    rw [flipMonic_def, natDegree_C_mul (pow_ne_zero _ (by decide)), natDegree_comp_neg_X, hdeg]
  have hirr' : Irreducible (flipMonic f) :=
    (associated_unit_mul_left (f.comp (-X)) _ hu).symm.irreducible (irreducible_comp_neg_X hirr)
  exact ⟨hmon', hirr', hdeg'⟩

/-- Tightening `DigitsLe m 2 n` to `DigitsLe r 2 n` when `(polyOfNat n).natDegree < r`. -/
theorem digitsLe_of_natDegree_lt {m r n : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    (hn : DigitsLe m 2 n) (hdeg : (polyOfNat n).natDegree < r) : DigitsLe r 2 n := by
  have hm : m = r + (m - r) := by omega
  rw [hm, digitsLe_add_split] at hn
  obtain ⟨hn1, hn2⟩ := hn
  have hsplit := polyOfNat_add_mul_pow (b := n / base24 ^ r) hn1 (by decide : 2 < base24)
  rw [mul_comm (n / base24 ^ r), Nat.mod_add_div] at hsplit
  have hlo_deg : (polyOfNat (n % base24 ^ r)).natDegree < r := polyOfNat_natDegree_lt hr hn1
  have hEq : X ^ r * polyOfNat (n / base24 ^ r) = polyOfNat n - polyOfNat (n % base24 ^ r) := by
    linear_combination -hsplit
  have h0 : polyOfNat (n / base24 ^ r) = 0 :=
    eq_zero_of_X_pow_mul_natDegree_lt (lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt hdeg hlo_deg)) hEq
  have hdiv0 : n / base24 ^ r = 0 :=
    polyOfNat_inj (m - r) (n / base24 ^ r) 0 hn2 (digitsLe_zero_val _ 2)
      (h0.trans polyOfNat_zero.symm)
  have hlt : n < base24 ^ r := by
    rw [← Nat.div_add_mod n (base24 ^ r), hdiv0, mul_zero, zero_add]
    exact Nat.mod_lt _ (pow_pos (by decide) r)
  rwa [Nat.mod_eq_of_lt hlt] at hn1

/-- Normalized translation `f ↦ f(X + 1)` on packed polynomials of length `≤ 3 ^ k`. -/
@[expose] def shift1 (k n : ℕ) : ℕ := normTree 8 (compAddOneRaw k n)

/-- Correctness of `shift1`: preserves digit bound `d + 1`, `Monic`, `Irreducible`, and `natDegree`.
-/
theorem shift1_spec {k d n : ℕ} (hk : k ≤ 5) (hd : 1 ≤ d) (hdk : d + 1 ≤ 3 ^ k)
    (hn : DigitsLe (d + 1) 2 n) (hmon : (polyOfNat n).Monic)
    (hirr : Irreducible (polyOfNat n)) (hdeg : (polyOfNat n).natDegree = d) :
    DigitsLe (d + 1) 2 (shift1 k n) ∧
      polyOfNat (shift1 k n) = (polyOfNat n).comp (X + 1) ∧
      (polyOfNat (shift1 k n)).Monic ∧ Irreducible (polyOfNat (shift1 k n)) ∧
      (polyOfNat (shift1 k n)).natDegree = d := by
  have h3k : 3 ^ k ≤ 2 ^ 8 :=
    le_trans (Nat.pow_le_pow_right (by decide) hk) (by decide : 3 ^ 5 ≤ 2 ^ 8)
  have hM : 2 * 3 ^ k < base24 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hk)) (by decide)
  obtain ⟨hc_d, hc_p⟩ := compAddOneRaw_spec k n hk (digitsLe_weaken hdk hn)
  obtain ⟨hn_d, hn_p⟩ := normTree_pres (k := 8) (by decide) h3k hM hc_d
  have hp : polyOfNat (shift1 k n) = (polyOfNat n).comp (X + 1) := hn_p.trans hc_p
  obtain ⟨hmon', hirr', hdeg'⟩ := comp_X_add_one_props hmon hirr hdeg
  have hd' : DigitsLe (d + 1) 2 (shift1 k n) :=
    digitsLe_of_natDegree_lt (by omega) hdk hn_d (by rw [hp, hdeg']; omega)
  exact ⟨hd', hp, hp ▸ hmon', hp ▸ hirr', hp ▸ hdeg'⟩

/-- Correctness of `negOddTree` for even degree `d`: preserves `DigitsLe (d + 1) 2`, `Monic`,
`Irreducible`, and `natDegree`. -/
theorem negOdd_even_spec {t d n : ℕ} (ht1 : 1 ≤ t) (ht9 : t ≤ 9) (hd : 1 ≤ d)
    (hdt : d + 1 ≤ 2 ^ t) (heven : Even d) (hn : DigitsLe (d + 1) 2 n)
    (hmon : (polyOfNat n).Monic) (hirr : Irreducible (polyOfNat n))
    (hdeg : (polyOfNat n).natDegree = d) :
    DigitsLe (d + 1) 2 (negOddTree t n) ∧
      polyOfNat (negOddTree t n) = (polyOfNat n).comp (-X) ∧
      (polyOfNat (negOddTree t n)).Monic ∧ Irreducible (polyOfNat (negOddTree t n)) ∧
      (polyOfNat (negOddTree t n)).natDegree = d := by
  obtain ⟨hn_d, hn_p⟩ := negOddTree_spec t n ht1 ht9 (digitsLe_weaken hdt hn)
  obtain ⟨hmon', hirr', hdeg'⟩ := comp_neg_X_even_props heven hmon hirr hdeg
  have hd' : DigitsLe (d + 1) 2 (negOddTree t n) :=
    digitsLe_of_natDegree_lt (by omega) hdt hn_d (by rw [hn_p, hdeg']; omega)
  exact ⟨hd', hn_p, hn_p ▸ hmon', hn_p ▸ hirr', hn_p ▸ hdeg'⟩

/-- The `3`-element translation orbit `[n, shift1 k n, shift1 k (shift1 k n)]`. -/
@[expose] def orbit3 (k n : ℕ) : List ℕ :=
  let n1 := shift1 k n
  [n, n1, shift1 k n1]

/-- Unfolding lemma for `orbit3`. -/
theorem orbit3_def (k n : ℕ) : orbit3 k n = [n, shift1 k n, shift1 k (shift1 k n)] := rfl

/-- Every element of `orbit3 k n` inherits `DigitsLe (d + 1) 2`, `Monic`, `Irreducible`, and
`natDegree = d`. -/
theorem orbit3_spec {k d n : ℕ} (hk : k ≤ 5) (hd : 1 ≤ d) (hdk : d + 1 ≤ 3 ^ k)
    (hn : DigitsLe (d + 1) 2 n) (hmon : (polyOfNat n).Monic)
    (hirr : Irreducible (polyOfNat n)) (hdeg : (polyOfNat n).natDegree = d) :
    ∀ x ∈ orbit3 k n, DigitsLe (d + 1) 2 x ∧ (polyOfNat x).Monic ∧
      Irreducible (polyOfNat x) ∧ (polyOfNat x).natDegree = d := by
  have h1 := shift1_spec hk hd hdk hn hmon hirr hdeg
  have h2 := shift1_spec hk hd hdk h1.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2
  intro x hx
  simp only [orbit3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨hn, hmon, hirr, hdeg⟩
  · exact ⟨h1.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  · exact ⟨h2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩

/-- Vanishing second derivative propagates across `orbit3 k n`. -/
theorem orbit3_deriv2_zero {k d n : ℕ} (hk : k ≤ 5) (hd : 1 ≤ d) (hdk : d + 1 ≤ 3 ^ k)
    (hn : DigitsLe (d + 1) 2 n) (hmon : (polyOfNat n).Monic)
    (hirr : Irreducible (polyOfNat n)) (hdeg : (polyOfNat n).natDegree = d)
    (hd2 : derivative (derivative (polyOfNat n)) = 0) :
    ∀ x ∈ orbit3 k n, derivative (derivative (polyOfNat x)) = 0 := by
  have h1 := shift1_spec hk hd hdk hn hmon hirr hdeg
  have h2 := shift1_spec hk hd hdk h1.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2
  have hd2_1 : derivative (derivative (polyOfNat (shift1 k n))) = 0 := by
    rw [h1.2.1, derivative_comp_X_add_one, derivative_comp_X_add_one, hd2, zero_comp]
  intro x hx
  simp only [orbit3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact hd2
  · exact hd2_1
  · rw [h2.2.1, derivative_comp_X_add_one, derivative_comp_X_add_one, hd2_1, zero_comp]

/-- `Nodup` of packed normalized natural numbers implies `Nodup` after decoding by `polyOfNat`. -/
theorem nodup_map_polyOfNat {m : ℕ} {ns : List ℕ}
    (hd : ∀ n ∈ ns, DigitsLe m 2 n) (hn : ns.Nodup) : (ns.map polyOfNat).Nodup :=
  hn.map_on fun a ha b hb hab ↦ polyOfNat_inj m a b (hd a ha) (hd b hb) hab

/-- Unpacked base-`2^24` monic polynomial encoded by a `BarrettCert`. -/
@[expose] def certPolyNat (c : BarrettCert) : ℕ := unpack4ToB c.depth c.fTail4 + base24 ^ c.d

/-- Soundness of `BarrettCert` including the digit bound `DigitsLe (c.d + 1) 2 (certPolyNat c)`. -/
theorem barrettCert_spec (c : BarrettCert)
    (hhead : checkBarrettHead c = true)
    (hseg : checkSegB c.depth (base24 ^ c.d) (unpack4ToB c.depth c.g4)
      (negTailTree c.depth (unpack4ToB c.depth c.fTail4))
      (c.xs4.map (unpack4ToB c.depth)) c.steps = true) :
    DigitsLe (c.d + 1) 2 (certPolyNat c) ∧
      (polyOfNat (certPolyNat c)).Monic ∧ Irreducible (polyOfNat (certPolyNat c)) ∧
      (polyOfNat (certPolyNat c)).natDegree = c.d := by
  obtain ⟨hmon, hdeg, hirr⟩ := checkBarrett_sound hhead hseg
  have hft : DigitsLe c.d 2 (unpack4ToB c.depth c.fTail4) :=
    digitsLe_fTail_of_checkBarrettHead hhead
  have h1 : DigitsLe 1 2 1 := (digitsLe_succ 0 2 1).mpr ⟨by decide, (digitsLe_zero _ _).mpr rfl⟩
  have hd : DigitsLe (c.d + 1) 2 (certPolyNat c) := by
    simpa only [certPolyNat, one_mul] using
      (digitsLe_add_mul_pow hft h1 (by decide : 2 < base24)).1
  exact ⟨hd, hmon, hirr, hdeg⟩

private lemma rabinCert6_spec {f : List ℕ} {bez : List (ℕ × List ℕ × List ℕ)}
    (hlen : f.length = 7) (hlt : ∀ x ∈ f, x < 3)
    (hcert : natRabinCertValid 3 6 f bez = true) :
    DigitsLe 7 2 (packB f) ∧ polyOfNat (packB f) = toNatPoly 3 f ∧
      (polyOfNat (packB f)).Monic ∧ Irreducible (polyOfNat (packB f)) ∧
      (polyOfNat (packB f)).natDegree = 6 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hmon, hdeg, hirr⟩ := irreducible_of_natRabinCertValid hcert
  obtain ⟨hd, hp⟩ := packB_spec f hlt
  rw [hlen] at hd
  exact ⟨hd, hp, hp ▸ hmon, hp ▸ hirr, hp ▸ hdeg⟩

end Helpers

/-! ### 2. Certified Orbit Representatives for Example 7.4(1) -/

section CertData

/-- Coefficient list of the first degree-`6` orbit representative `X^6 + 2X^4 + 1`. -/
@[expose] def f6aList : List ℕ := [1, 0, 0, 0, 2, 0, 1]

/-- Coefficient list of the second degree-`6` orbit representative `X^6 + X^4 + X^3 + 1`. -/
@[expose] def f6bList : List ℕ := [1, 0, 0, 1, 1, 0, 1]

/-- Coefficient list of the third degree-`6` orbit representative `X^6 + 2X^3 + X + 1`. -/
@[expose] def f6cList : List ℕ := [1, 1, 0, 2, 0, 0, 1]

/-- Barrett irreducibility certificate for the degree-`18` orbit representative. -/
@[expose] def certDeg18 : BarrettCert where
  d := 18
  depth := 5
  bezDepth := 6
  k0 := 2
  fTail4 := 0x88905526
  g4 := 0x104554226a
  u1_4 := 0x0
  v1_4 := 0x1
  u2_4 := 0x822a9
  v2_4 := 0x2140165
  xs4 := [0x40000, 0x8a945606, 0x5, 0x40001, 0x8a946452, 0x8a945604, 0x40002, 0x8a945605, 0x4]
  steps := [3, 1, 2, 1, 2, 3, 3, 1]
  k1Idx := 2
  k2Idx := 4
  k1 := 6
  k2 := 9

/-- Barrett irreducibility certificate for the degree-`20` orbit representative. -/
@[expose] def certDeg20 : BarrettCert where
  d := 20
  depth := 5
  bezDepth := 6
  k0 := 2
  fTail4 := 0x2102020012
  g4 := 0x11020201102
  u1_4 := 0x21212212
  v1_4 := 0x8800040408
  u2_4 := 0x2
  v2_4 := 0x4840808004
  xs4 := [0x40000, 0x80004488, 0x4480088444, 0x4400404488, 0x8, 0x80, 0x40008844, 0x4080884, 0x4]
  steps := [2, 1, 3, 2, 1, 3, 3, 3]
  k1Idx := 1
  k2Idx := 4
  k1 := 4
  k2 := 10

/-- Barrett irreducibility certificate for the degree-`24` orbit representative. -/
@[expose] def certDeg24 : BarrettCert where
  d := 24
  depth := 5
  bezDepth := 6
  k0 := 2
  fTail4 := 0x124044841045
  g4 := 0x1228a29a28994
  u1_4 := 0x15016095218
  v1_4 := 0x5a65655a4049
  u2_4 := 0x2
  v2_4 := 0x5a6a81415a81
  xs4 := [
    0x40000, 0x5255221a8258, 0x81040008421, 0x9006109621, 0xa,
    0x80002, 0xa1aa112541a6, 0x42080004811, 0x6009206911, 0x4]
  steps := [3, 3, 3, 1, 2, 3, 3, 3, 1]
  k1Idx := 2
  k2Idx := 4
  k1 := 8
  k2 := 12

/-- Barrett irreducibility certificate for the degree-`28` orbit representative. -/
@[expose] def certDeg28 : BarrettCert where
  d := 28
  depth := 5
  bezDepth := 6
  k0 := 3
  fTail4 := 0x656805519a2255
  g4 := 0x1a8168220609115
  u1_4 := 0x2461a590595605
  v1_4 := 0x80960096044445
  u2_4 := 0x2
  v2_4 := 0x4aa264468560aa
  xs4 := [
    0x40000000000000, 0x8a4991aa206a48, 0x40611024805510, 0x4004600940a905,
    0x8a14a42555a480, 0x9, 0x81, 0x45866255109585,
    0x452065a6451122, 0x6180a0209986, 0xa41aa04268a2a, 0x4]
  steps := [1, 2, 3, 3, 2, 1, 3, 3, 3, 3, 1]
  k1Idx := 1
  k2Idx := 5
  k1 := 4
  k2 := 14

/-- Barrett irreducibility certificate for the degree-`14` orbit representative. -/
@[expose] def certDeg14 : BarrettCert where
  d := 14
  depth := 4
  bezDepth := 5
  k0 := 2
  fTail4 := 0x96104a1
  g4 := 0x14559226
  u1_4 := 0x11111
  v1_4 := 0x9484020
  u2_4 := 0x459819
  v2_4 := 0x1511a04
  xs4 := [0x40000, 0xa000a45, 0x4]
  steps := [5, 7]
  k1Idx := 0
  k2Idx := 1
  k1 := 2
  k2 := 7

/-- Barrett irreducibility certificate for the degree-`95` orbit representative. -/
@[expose] def certDeg95 : BarrettCert where
  d := 95
  depth := 7
  bezDepth := 8
  k0 := 4
  fTail4 := 0x896a6aa42851850550a59960650aaaa642412862924a169
  g4 := 0x44aa580155165a90661a20a4642885019199aaa182009902
  u1_4 := 0x842886986a282909825461885899451a1494a142054420
  v1_4 := 0xaa581044a6821602525110aa18a2265a819102596080a62
  u2_4 := 0x2560580169a890612682209658085062851602a95841491
  v2_4 := 0x11a2549aa96400a900080588a51880589041565994881845
  xs4 := [
    0x40000000000000000000000000000000000000000,
    0x994a54154499604a09569049a8054889694569829526606,
    0x19a08110568589951889129462242a09090a62625490a65,
    0x1a21544516059926a48640489955166905824119661a5a10,
    0x1482519885050998064402204aa655a086a5155694065965,
    0x65885a8885498a12a9a59024945641655881951a996559,
    0x62494a6264a161a08a9861201624521951299a159949aa8,
    0x106a18aa691aa50566260859a141498662284621a95aa9a2,
    0x2a894268002a982859018489122526a089a5689468452a45,
    0x82185229902602184a0105114a96a8468485801a2452909,
    0x24944646146125924820521825426590985810294a620895,
    0x584561451a101a620221a5064a0a02828112a6925449a2,
    0x28808665659a564a1102a692900554a22a49918122528a96,
    0x426a809010a406559a14511a51405589018462948261508,
    0x98919692a0161646598586168045248998559a688609a85,
    0x2489144511684062881142904846151494290810980948a6,
    0xa2458828a66262a6a492995880a294095211946921a96a1,
    0x1440a10a1a6661901089a66990a40a84a481842a0a0191a8,
    0x21426555288a619a08669a8965282a99a462a042201a94a6,
    0x1618855a5265615a50145248652909a8888191299a540000,
    0x119201561902551084948a2902a8119a4a45044115206a60,
    0x166409809262a6818026699024a60909a2692a519026656a,
    0x2466a56416259252645a012a898a1455504959a415418642,
    0x185a15252122aaa5894249905459a41684161258525515,
    0x20518a055852596001651140820564420988568996920855,
    0x5405014102a98489111555a2a65095a85062a4824619aa,
    0x29025552049285810888446a559068885288180029596a94,
    0x1881622a486181a68a96a5125668890090616a1a14452920,
    0x18648544282098628541455994aa6a055a4991909984a424,
    0x1a00024665195021a85066a81121524856a515a494582829,
    0x2a6524a60180a10989046461429418a60482195a42589946,
    0x112069240a5649aa15846a50029821566a2226608486281a,
    0x4]
  steps := [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
            3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1]
  k1Idx := 1
  k2Idx := 6
  k1 := 5
  k2 := 19

private lemma C_two_add_one_eq_zero : C (2 : ZMod 3) + 1 = 0 := by
  rw [← C_1, ← map_add, show (2 : ZMod 3) + 1 = 0 from by decide, map_zero]

private lemma C_five_add_one_eq_zero : C (5 : ZMod 3) + 1 = 0 := by
  rw [← C_1, ← map_add, show (5 : ZMod 3) + 1 = 0 from by decide, map_zero]

/-- Certified irreducibility and vanishing second derivative for `f6aList`. -/
theorem f6a_spec :
    DigitsLe 7 2 (packB f6aList) ∧
      (polyOfNat (packB f6aList)).Monic ∧ Irreducible (polyOfNat (packB f6aList)) ∧
      (polyOfNat (packB f6aList)).natDegree = 6 ∧
      derivative (derivative (polyOfNat (packB f6aList))) = 0 := by
  have h := rabinCert6_spec (f := f6aList) (by decide) (by decide)
    (bez := [(2, [1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 2]), (3, [1], [0, 0, 0, 1, 0, 2])]) (by decide)
  have hf : toNatPoly 3 f6aList = X ^ 6 + C 2 * X ^ 4 + 1 := by simp [f6aList]; ring
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by
    rw [h.2.1, hf]; simp [C_two_add_one_eq_zero, C_five_add_one_eq_zero]⟩

/-- Certified irreducibility and vanishing second derivative for `f6bList`. -/
theorem f6b_spec :
    DigitsLe 7 2 (packB f6bList) ∧
      (polyOfNat (packB f6bList)).Monic ∧ Irreducible (polyOfNat (packB f6bList)) ∧
      (polyOfNat (packB f6bList)).natDegree = 6 ∧
      derivative (derivative (polyOfNat (packB f6bList))) = 0 := by
  have h := rabinCert6_spec (f := f6bList) (by decide) (by decide)
    (bez := [(2, [2, 1, 2, 1], [2, 2, 1, 0, 2]), (3, [0, 2, 0, 2], [1, 0, 2, 1, 2])]) (by decide)
  have hf : toNatPoly 3 f6bList = X ^ 6 + X ^ 4 + X ^ 3 + 1 := by simp [f6bList]; ring
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by
    rw [h.2.1, hf]; simp [C_two_add_one_eq_zero, C_five_add_one_eq_zero]⟩

/-- Certified irreducibility and unit derivative `derivative = 1` for `f6cList`. -/
theorem f6c_spec :
    DigitsLe 7 2 (packB f6cList) ∧
      (polyOfNat (packB f6cList)).Monic ∧ Irreducible (polyOfNat (packB f6cList)) ∧
      (polyOfNat (packB f6cList)).natDegree = 6 ∧
      derivative (polyOfNat (packB f6cList)) = 1 := by
  have h := rabinCert6_spec (f := f6cList) (by decide) (by decide)
    (bez := [(2, [0, 2, 0, 2], [2, 1, 0, 2, 0, 2]), (3, [2], [1, 0, 2])]) (by decide)
  have hf : toNatPoly 3 f6cList = X ^ 6 + C 2 * X ^ 3 + X + 1 := by simp [f6cList]; ring
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by
    rw [h.2.1, hf]; simp [C_two_add_one_eq_zero, C_five_add_one_eq_zero]⟩

/-- Certified irreducibility for `certDeg18`. -/
theorem certDeg18_spec :
    DigitsLe 19 2 (certPolyNat certDeg18) ∧
      (polyOfNat (certPolyNat certDeg18)).Monic ∧ Irreducible (polyOfNat (certPolyNat certDeg18)) ∧
      (polyOfNat (certPolyNat certDeg18)).natDegree = 18 :=
  barrettCert_spec certDeg18 (by decide) (checkSeg4_single (by decide) (by decide))

/-- Certified irreducibility for `certDeg20`. -/
theorem certDeg20_spec :
    DigitsLe 21 2 (certPolyNat certDeg20) ∧
      (polyOfNat (certPolyNat certDeg20)).Monic ∧ Irreducible (polyOfNat (certPolyNat certDeg20)) ∧
      (polyOfNat (certPolyNat certDeg20)).natDegree = 20 :=
  barrettCert_spec certDeg20 (by decide) (checkSeg4_single (by decide) (by decide))

/-- Certified irreducibility for `certDeg24`. -/
theorem certDeg24_spec :
    DigitsLe 25 2 (certPolyNat certDeg24) ∧
      (polyOfNat (certPolyNat certDeg24)).Monic ∧ Irreducible (polyOfNat (certPolyNat certDeg24)) ∧
      (polyOfNat (certPolyNat certDeg24)).natDegree = 24 :=
  barrettCert_spec certDeg24 (by decide) (checkSeg4_single (by decide) (by decide))

/-- Certified irreducibility for `certDeg28`. -/
theorem certDeg28_spec :
    DigitsLe 29 2 (certPolyNat certDeg28) ∧
      (polyOfNat (certPolyNat certDeg28)).Monic ∧ Irreducible (polyOfNat (certPolyNat certDeg28)) ∧
      (polyOfNat (certPolyNat certDeg28)).natDegree = 28 :=
  barrettCert_spec certDeg28 (by decide) (checkSeg4_single (by decide) (by decide))

/-- Certified irreducibility for `certDeg14`. -/
theorem certDeg14_spec :
    DigitsLe 15 2 (certPolyNat certDeg14) ∧
      (polyOfNat (certPolyNat certDeg14)).Monic ∧ Irreducible (polyOfNat (certPolyNat certDeg14)) ∧
      (polyOfNat (certPolyNat certDeg14)).natDegree = 14 :=
  barrettCert_spec certDeg14 (by decide) (checkSeg4_single (by decide) (by decide))

/-- Certified irreducibility for `certDeg95`. -/
theorem certDeg95_spec :
    DigitsLe 96 2 (certPolyNat certDeg95) ∧
      (polyOfNat (certPolyNat certDeg95)).Monic ∧ Irreducible (polyOfNat (certPolyNat certDeg95)) ∧
      (polyOfNat (certPolyNat certDeg95)).natDegree = 95 :=
  barrettCert_spec certDeg95 (by decide)
    (checkSeg4_full (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

end CertData

end Papers.arxiv_2211_01076

end
