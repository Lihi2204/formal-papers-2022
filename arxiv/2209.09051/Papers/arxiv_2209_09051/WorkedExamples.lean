module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, Qin Huang, "Derivative
   Descendants and Ascendants of Binary Cyclic Codes, and Derivative Decoding", arXiv:2209.09051
   (v1), https://arxiv.org/abs/2209.09051. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09051.CodeExamples
public import Papers.arxiv_2209_09051.DerivCertBridge
public import Papers.arxiv_2209_09051.ReedMullerDescendants

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Worked Code Examples: GF(16), Section 4.3 eBCH/EG, and Section 4.5 EG/DA

Faithful formalization of Examples 1–3 (`GF(16)`), Section 4.3 (`(64, 24)` and `(64, 45)` eBCH
codes and Euclidean Geometry descendants/supercodes), and Section 4.5 (`(256, 175)` EG and
`DA(256, 191)` ascendant) from `arXiv:2209.09051v2` (*"Derivative Descendants of Cyclic Codes
and Derivative Decoding"*, Bin Zhang and Qin Huang), strictly inside
`namespace Papers.«arxiv-2209.09051»`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2209_09051

open InformationTheory.Coding

/-! ### 1. Euclidean Geometry exponent sets and ascendant certificates -/

section EGAndAscendantCerts

/-- Base-`q` digit weight helper with explicit recursion fuel. -/
@[expose] def baseWeightAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, q, v => if q ≤ 1 ∨ v = 0 then 0 else v % q + baseWeightAux fuel q (v / q)

/-- Base-`q` digit weight of `v` (sum of base-`q` digits). -/
@[expose] def baseWeight (q v : ℕ) : ℕ := baseWeightAux (v + 1) q v

theorem baseWeight_def (q v : ℕ) : baseWeight q v = baseWeightAux (v + 1) q v := (rfl)

private lemma baseWeightAux_eq_of_lt : ∀ (fuel q v : ℕ), v < fuel →
    baseWeightAux fuel q v = baseWeightAux (v + 1) q v
  | 0, _, _, h => by omega
  | fuel + 1, q, v, h => by
    rw [baseWeightAux, baseWeightAux]
    split_ifs with h0
    · rfl
    · have hq : 2 ≤ q := by omega
      have hv : 1 ≤ v := Nat.pos_of_ne_zero (not_or.mp h0).2
      have hdiv : v / q < v := Nat.div_lt_self hv hq
      rw [baseWeightAux_eq_of_lt fuel q (v / q) (by omega),
        baseWeightAux_eq_of_lt v q (v / q) hdiv]

theorem baseWeight_eq (q v : ℕ) :
    baseWeight q v = if q ≤ 1 ∨ v = 0 then 0 else v % q + baseWeight q (v / q) := by
  rw [baseWeight_def, baseWeightAux]
  split_ifs with h0
  · rfl
  · have hq : 2 ≤ q := by omega
    have hv : 1 ≤ v := Nat.pos_of_ne_zero (not_or.mp h0).2
    rw [baseWeight_def, baseWeightAux_eq_of_lt v q (v / q) (Nat.div_lt_self hv hq)]

/-- Kou–Lin–Fossorier Euclidean Geometry zero set `EG(m_eg, 2^s_eg)` in
`ZMod (2^(m_eg * s_eg) - 1)`. -/
def egZeroSet (m_eg s_eg : ℕ) : Finset (ZMod (2 ^ (m_eg * s_eg) - 1)) :=
  ((Finset.range (2 ^ (m_eg * s_eg) - 1)).filter fun h ↦
    h ≠ 0 ∧ ∀ l < s_eg,
      baseWeight (2 ^ s_eg) ((h * 2 ^ l) % (2 ^ (m_eg * s_eg) - 1)) ≤
        (m_eg - 1) * (2 ^ s_eg - 1)).image Nat.cast

theorem egZeroSet_def (m_eg s_eg : ℕ) :
    egZeroSet m_eg s_eg =
      ((Finset.range (2 ^ (m_eg * s_eg) - 1)).filter fun h ↦
        h ≠ 0 ∧ ∀ l < s_eg,
          baseWeight (2 ^ s_eg) ((h * 2 ^ l) % (2 ^ (m_eg * s_eg) - 1)) ≤
            (m_eg - 1) * (2 ^ s_eg - 1)).image Nat.cast := (rfl)

@[simp] theorem mem_egZeroSet_iff {m_eg s_eg : ℕ} [NeZero (2 ^ (m_eg * s_eg) - 1)]
    {h : ZMod (2 ^ (m_eg * s_eg) - 1)} :
    h ∈ egZeroSet m_eg s_eg ↔ h ≠ 0 ∧ ∀ l < s_eg,
      baseWeight (2 ^ s_eg) ((h.val * 2 ^ l) % (2 ^ (m_eg * s_eg) - 1)) ≤
        (m_eg - 1) * (2 ^ s_eg - 1) := by
  rw [egZeroSet_def, Finset.mem_image]; constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hk_lt, hk0, hkl⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_range] at hk_lt
    rw [ZMod.val_natCast_of_lt hk_lt]
    refine ⟨fun hz ↦ hk0 ?_, hkl⟩
    have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast_of_lt hk_lt, ZMod.val_zero] at hv
  · rintro ⟨hh0, hhl⟩
    refine ⟨h.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.val_lt,
      fun hv ↦ hh0 (ZMod.val_injective _ (by simpa using hv)), hhl⟩, ZMod.natCast_zmod_val h⟩

/-- Mattson–Solomon exponent set of the extended cyclic Euclidean Geometry code. -/
def egExponentSet (m_eg s_eg : ℕ) : Finset (ZMod (2 ^ (m_eg * s_eg) - 1)) :=
  ((Finset.range (2 ^ (m_eg * s_eg) - 1)).image Nat.cast).filter fun j ↦
    -j ∉ egZeroSet m_eg s_eg

theorem egExponentSet_def (m_eg s_eg : ℕ) :
    egExponentSet m_eg s_eg =
      ((Finset.range (2 ^ (m_eg * s_eg) - 1)).image Nat.cast).filter fun j ↦
        -j ∉ egZeroSet m_eg s_eg := (rfl)

@[simp] theorem mem_egExponentSet_iff {m_eg s_eg : ℕ} [NeZero (2 ^ (m_eg * s_eg) - 1)]
    {j : ZMod (2 ^ (m_eg * s_eg) - 1)} :
    j ∈ egExponentSet m_eg s_eg ↔ -j ∉ egZeroSet m_eg s_eg := by
  rw [egExponentSet_def, Finset.mem_filter, Finset.mem_image]
  exact and_iff_right ⟨j.val, Finset.mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩

private lemma baseWeight_zero (q : ℕ) : baseWeight q 0 = 0 := by rw [baseWeight_eq]; simp

private lemma baseWeight_mul_add {q r d : ℕ} (hq : 2 ≤ q) (hd : d < q) :
    baseWeight q (r * q + d) = d + baseWeight q r := by
  rw [baseWeight_eq q (r * q + d)]
  by_cases h0 : r * q + d = 0
  · have hr0 : r = 0 := by nlinarith
    have hd0 : d = 0 := by omega
    subst hr0 hd0; simp [baseWeight_zero]
  · have hq1 : ¬ q ≤ 1 := by omega
    simp only [hq1, h0, false_or, ↓reduceIte]
    rw [show r * q + d = d + q * r by ring, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by omega), Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hd, zero_add]

private lemma baseWeight_pow_decomp {q : ℕ} (hq : 2 ≤ q) :
    ∀ (k v : ℕ), baseWeight q v = baseWeight q (v / q ^ k) + baseWeight q (v % q ^ k)
  | 0, v => by rw [pow_zero, Nat.div_one, Nat.mod_one, baseWeight_zero, add_zero]
  | k + 1, v => by
    have ih := baseWeight_pow_decomp hq k (v / q)
    have hv_eq : v = (v / q) * q + v % q := by rw [mul_comm, Nat.div_add_mod]
    have hmod_lt : v % q < q := Nat.mod_lt v (by omega)
    have hq_pos : 0 < q := by omega
    have hqk_pos : 0 < q ^ k := pow_pos hq_pos k
    have hrem : v % q ^ (k + 1) = ((v / q) % q ^ k) * q + v % q := by
      have h1 : v = (v / q / q ^ k) * q ^ (k + 1) + (((v / q) % q ^ k) * q + v % q) := by
        calc v = (v / q) * q + v % q := hv_eq
          _ = ((v / q) / q ^ k * q ^ k + (v / q) % q ^ k) * q + v % q := by
              rw [mul_comm ((v / q) / q ^ k), Nat.div_add_mod]
          _ = (v / q / q ^ k) * q ^ (k + 1) + (((v / q) % q ^ k) * q + v % q) := by
              rw [pow_succ]; ring
      have hlt : ((v / q) % q ^ k) * q + v % q < q ^ (k + 1) := by
        have hlt1 : (v / q) % q ^ k ≤ q ^ k - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hqk_pos)
        calc ((v / q) % q ^ k) * q + v % q ≤ (q ^ k - 1) * q + (q - 1) := by gcongr; omega
          _ < q ^ k * q := by
              rw [Nat.sub_mul, one_mul]; have : q ≤ q ^ k * q := Nat.le_mul_of_pos_left q hqk_pos
              omega
          _ = q ^ (k + 1) := (pow_succ q k).symm
      calc v % q ^ (k + 1) = ((v / q / q ^ k) * q ^ (k + 1) +
            (((v / q) % q ^ k) * q + v % q)) % q ^ (k + 1) := by rw [← h1]
        _ = ((v / q) % q ^ k) * q + v % q := by
            rw [mul_comm _ (q ^ (k + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    conv_lhs => rw [hv_eq]
    rw [baseWeight_mul_add hq hmod_lt, ih, Nat.div_div_eq_div_mul, ← pow_succ',
      hrem, baseWeight_mul_add hq hmod_lt]
    omega

private lemma baseWeight_of_lt {q v : ℕ} (hq : 2 ≤ q) (hv : v < q) : baseWeight q v = v := by
  rw [baseWeight_eq]
  by_cases hv0 : v = 0
  · subst hv0; simp
  · simp [show ¬ q ≤ 1 by omega, hv0, Nat.mod_eq_of_lt hv, Nat.div_eq_of_lt hv, baseWeight_eq]

private lemma egZeroSet_two_mul_iff {m_eg s_eg : ℕ} (hm_eg : 1 ≤ m_eg) (hs_eg : 1 ≤ s_eg)
    [NeZero (2 ^ (m_eg * s_eg) - 1)] (h : ZMod (2 ^ (m_eg * s_eg) - 1)) :
    (2 : ZMod (2 ^ (m_eg * s_eg) - 1)) * h ∈ egZeroSet m_eg s_eg ↔ h ∈ egZeroSet m_eg s_eg := by
  let n := 2 ^ (m_eg * s_eg) - 1
  let q := 2 ^ s_eg
  have hq : 2 ≤ q := Nat.le_self_pow (by omega) 2
  have h1m : 1 ≤ m_eg * s_eg := Nat.mul_pos hm_eg hs_eg
  have hcop : Nat.Coprime 2 n := by
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : m_eg * s_eg ≠ 0)
    have hpos : 1 ≤ 2 ^ (m_eg * s_eg) := Nat.one_le_two_pow
    dsimp [n]; rw [hk] at hpos ⊢; exact Nat.coprime_two_left.mpr ⟨k - 1, by omega⟩
  have h2u : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop
  have hne0 : (2 : ZMod n) * h ≠ 0 ↔ h ≠ 0 := not_congr h2u.mul_right_eq_zero
  have h2val : ((2 : ZMod n) * h).val = (2 * h.val) % n := by
    rw [show (2 : ZMod n) * h = ((2 * h.val : ℕ) : ZMod n) by push_cast; simp, ZMod.val_natCast]
  have hshift : ∀ l : ℕ, (((2 : ZMod n) * h).val * 2 ^ l) % n = (h.val * 2 ^ (l + 1)) % n :=
    fun l ↦ by
      rw [h2val, Nat.mod_mul_mod, show 2 * h.val * 2 ^ l = h.val * 2 ^ (l + 1) by
        rw [pow_succ']; ring]
  have hcyc : baseWeight q ((h.val * 2 ^ s_eg) % n) = baseWeight q h.val := by
    set B := q ^ (m_eg - 1)
    have hB_pos : 0 < B := pow_pos (by omega) _
    have hBq : B * q = 2 ^ (m_eg * s_eg) := by
      dsimp [B, q]; rw [← pow_succ, Nat.sub_add_cancel hm_eg, mul_comm, pow_mul]
    have hq_le : q ≤ B * q := Nat.le_mul_of_pos_left q hB_pos
    have hB_le : B ≤ B * q := Nat.le_mul_of_pos_right B (by omega)
    have hv_lt : h.val < B * q - 1 := by simpa only [hBq] using h.val_lt
    have hdiv_lt : h.val / B < q := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hv_lt (Nat.sub_le _ _))
    have hmod_lt : h.val % B < B := Nat.mod_lt _ hB_pos
    set w := (h.val % B) * q + h.val / B
    have h1 : B * q - 1 = (B - 1) * q + (q - 1) := by
      rw [Nat.sub_mul, one_mul]; omega
    have hw_lt : w < n := by
      have hw_le : w ≤ n := by
        have hm1 : h.val % B ≤ B - 1 := Nat.le_sub_one_of_lt hmod_lt
        have hm2 : h.val / B ≤ q - 1 := Nat.le_sub_one_of_lt hdiv_lt
        have hn_eq : n = B * q - 1 := by dsimp [n]; rw [hBq]
        calc w ≤ (B - 1) * q + (q - 1) := by dsimp [w]; gcongr
          _ = B * q - 1 := h1.symm
          _ = n := hn_eq.symm
      refine lt_of_le_of_ne hw_le fun hweq ↦ ?_
      have hn_eq : n = B * q - 1 := by dsimp [n]; rw [hBq]
      have hweq' : (h.val % B) * q + h.val / B = (B - 1) * q + (q - 1) :=
        hweq.trans (hn_eq.trans h1)
      have hdiv_eq : h.val / B = q - 1 := by
        have hm := congrArg (· % q) hweq'
        rw [mul_comm _ q, Nat.mul_add_mod, mul_comm (B - 1) q, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt (by omega : q - 1 < q)] at hm
        exact hm
      have hmod_eq : h.val % B = B - 1 := by
        have hd := congrArg (· / q) hweq'
        rw [mul_comm _ q, Nat.mul_add_div (by omega), mul_comm (B - 1) q,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdiv_lt,
          Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero, add_zero] at hd
        exact hd
      have hv_eq : h.val = B * q - 1 := by
        calc h.val = B * (h.val / B) + h.val % B := (Nat.div_add_mod h.val B).symm
          _ = B * (q - 1) + (B - 1) := by rw [hdiv_eq, hmod_eq]
          _ = B * q - 1 := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
      omega
    have hBq_add : B * q = n + 1 := by
      have hn_eq : n = B * q - 1 := by dsimp [n]; rw [hBq]
      rw [hn_eq]; exact (Nat.sub_add_cancel (by omega : 1 ≤ B * q)).symm
    have hmul_eq : h.val * q = (h.val / B) * n + w := by
      calc h.val * q = (B * (h.val / B) + h.val % B) * q := by rw [Nat.div_add_mod]
        _ = (h.val / B) * (B * q) + (h.val % B) * q := by ring
        _ = (h.val / B) * (n + 1) + (h.val % B) * q := by rw [hBq_add]
        _ = (h.val / B) * n + w := by dsimp [w]; ring
    have hmod_eq : (h.val * 2 ^ s_eg) % n = w := by
      change (h.val * q) % n = w
      rw [hmul_eq, mul_comm (h.val / B) n, Nat.mul_add_mod, Nat.mod_eq_of_lt hw_lt]
    rw [hmod_eq, baseWeight_mul_add hq hdiv_lt, baseWeight_pow_decomp hq (m_eg - 1) h.val,
      baseWeight_of_lt hq hdiv_lt]
  have hval_mod : baseWeight q ((h.val * 2 ^ 0) % n) = baseWeight q h.val := by
    rw [pow_zero, mul_one, Nat.mod_eq_of_lt h.val_lt]
  rw [mem_egZeroSet_iff, mem_egZeroSet_iff, hne0]
  refine and_congr_right fun _ ↦ ⟨fun hl l hls ↦ ?_, fun hl l hls ↦ ?_⟩
  · cases l with
    | zero =>
      have hl' := hl (s_eg - 1) (by omega)
      rwa [hshift, Nat.sub_add_cancel hs_eg, hcyc, ← hval_mod] at hl'
    | succ l' =>
      have hl' := hl l' (by omega)
      rwa [hshift] at hl'
  · by_cases hlt : l + 1 < s_eg
    · rw [hshift]; exact hl (l + 1) hlt
    · have hle : l = s_eg - 1 := by omega
      subst hle; rw [hshift, Nat.sub_add_cancel hs_eg, hcyc, ← hval_mod]; exact hl 0 hs_eg

private lemma inCosetList_eq (n m : ℕ) (L : List ℕ) (k : ℕ) :
    inCosetList n m L k = L.any fun r ↦ (List.range m).any fun j ↦ (r * 2 ^ j) % n == k := (rfl)

private lemma mem_cosetClosure_listSet_of_inCoset {n m : ℕ} [NeZero n] (L : List ℕ) (k : ℕ)
    (hin : inCosetList n m L k = true) :
    ((k : ℕ) : ZMod n) ∈ cosetClosure n 2 (listSet n L) := by
  rw [inCosetList_eq] at hin
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hin
  rcases hin with ⟨r, hr, j, _, hj⟩
  exact mem_cosetClosure_iff.mpr ⟨(r : ZMod n),
    by rw [listSet_def]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨r, hr, rfl⟩,
    ZMod.mem_cyclotomicCoset.mpr ⟨j, by rw [← hj]; push_cast; simp⟩⟩

theorem egExponentSet_list_of_cert {m_eg s_eg : ℕ} (hm_eg : 1 ≤ m_eg) (hs_eg : 1 ≤ s_eg)
    (L_in L_out : List ℕ) (hpart : isCosetPart (m_eg * s_eg) L_in L_out = true)
    (hin_ok : L_in.all (fun r ↦
      let n := 2 ^ (m_eg * s_eg) - 1
      let hx := if r == 0 then 0 else n - r
      !(hx != 0 && (List.range s_eg).all fun l ↦
        baseWeight (2 ^ s_eg) ((hx * 2 ^ l) % n) ≤ (m_eg - 1) * (2 ^ s_eg - 1))) = true)
    (hout_ok : L_out.all (fun r ↦
      let n := 2 ^ (m_eg * s_eg) - 1
      let hx := if r == 0 then 0 else n - r
      (hx != 0) && (List.range s_eg).all fun l ↦
        baseWeight (2 ^ s_eg) ((hx * 2 ^ l) % n) ≤ (m_eg - 1) * (2 ^ s_eg - 1)) = true) :
    egExponentSet m_eg s_eg =
      cosetClosure (2 ^ (m_eg * s_eg) - 1) 2 (listSet (2 ^ (m_eg * s_eg) - 1) L_in) := by
  let m := m_eg * s_eg; let n := 2 ^ m - 1
  have hm : 1 ≤ m := Nat.mul_pos hm_eg hs_eg
  have : NeZero (2 ^ (m_eg * s_eg) - 1) :=
    ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega : m_eg * s_eg ≠ 0))).ne'⟩
  obtain ⟨h1, h2, _, _, _, huniv, _, _⟩ := cosetPart_spec hm hpart
  have hneg_val : ∀ {r : ℕ}, r < n →
      (-(r : ZMod n)).val = if r = 0 then 0 else n - r := fun {r} hr ↦ by
    split_ifs with h0
    · subst h0; simp
    · have hne : (r : ZMod n) ≠ 0 := fun h ↦
        h0 (by have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt hr, ZMod.val_zero] at hv)
      rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ZMod.val_natCast_of_lt hr]
  have hzero_iff : ∀ {r : ℕ}, r < n → ((-((r : ℕ) : ZMod n) ∈ egZeroSet m_eg s_eg) ↔
      ((if r == 0 then 0 else n - r) != 0 && (List.range s_eg).all fun l ↦
        baseWeight (2 ^ s_eg) (((if r == 0 then 0 else n - r) * 2 ^ l) % n) ≤
          (m_eg - 1) * (2 ^ s_eg - 1)) = true) := fun {r} hr ↦ by
    have hif : (if (r == 0) = true then 0 else n - r) = (if r = 0 then 0 else n - r) := by
      simp only [beq_iff_eq]
    have hnx : -((r : ℕ) : ZMod n) ≠ 0 ↔ (if (r == 0) = true then 0 else n - r) ≠ 0 := by
      rw [← ZMod.val_ne_zero, hneg_val hr, hif]
    have hl : (∀ l < s_eg, baseWeight (2 ^ s_eg) ((-((r : ℕ) : ZMod n)).val * 2 ^ l % n) ≤
        (m_eg - 1) * (2 ^ s_eg - 1)) ↔ ∀ l < s_eg,
        baseWeight (2 ^ s_eg) ((if (r == 0) = true then 0 else n - r) * 2 ^ l % n) ≤
          (m_eg - 1) * (2 ^ s_eg - 1) := by
      rw [hneg_val hr, hif]
    rw [mem_egZeroSet_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq]
    exact and_congr hnx hl
  have hpow_cl : ∀ (t : ℕ) (y : ZMod n),
      y * ((2 : ℕ) : ZMod n) ^ t ∈ egExponentSet m_eg s_eg ↔ y ∈ egExponentSet m_eg s_eg := by
    have hmul2 : ∀ z : ZMod n, (2 : ZMod n) * z ∈ egExponentSet m_eg s_eg ↔
        z ∈ egExponentSet m_eg s_eg := fun z ↦ by
      rw [mem_egExponentSet_iff, mem_egExponentSet_iff, ← mul_neg,
        egZeroSet_two_mul_iff hm_eg hs_eg]
    intro t; induction t with
    | zero => intro y; simp
    | succ t ih => intro y; rw [pow_succ', ← mul_assoc, mul_comm y, ih, Nat.cast_ofNat, hmul2]
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ x) with hIn | hOut
    · exact hIn
    · exfalso
      rcases mem_cosetClosure_iff.mp hOut with ⟨r, hr, hxr⟩
      rcases ZMod.mem_cyclotomicCoset.mp hxr with ⟨k, rfl⟩
      have hr_mem : r ∈ egExponentSet m_eg s_eg := (hpow_cl k r).mp hx
      rw [listSet_def] at hr; simp only [List.mem_toFinset, List.mem_map] at hr
      rcases hr with ⟨ry, hry, rfl⟩
      have hryn : ry < n := by simpa using (List.all_eq_true.mp h2) ry hry
      have hok := (List.all_eq_true.mp hout_ok) ry hry
      exact (mem_egExponentSet_iff.mp hr_mem) ((hzero_iff hryn).mpr hok)
  · rcases mem_cosetClosure_iff.mp hx with ⟨r, hr, hxr⟩
    rcases ZMod.mem_cyclotomicCoset.mp hxr with ⟨k, rfl⟩
    refine (hpow_cl k r).mpr ?_
    rw [listSet_def] at hr; simp only [List.mem_toFinset, List.mem_map] at hr
    rcases hr with ⟨ry, hry, rfl⟩
    have hryn : ry < n := by simpa using (List.all_eq_true.mp h1) ry hry
    have hok := (List.all_eq_true.mp hin_ok) ry hry
    exact mem_egExponentSet_iff.mpr fun hz ↦ by
      have hzt := (hzero_iff hryn).mp hz
      change (!_) = true at hok
      rw [hzt] at hok; simp at hok

private lemma bitsOfNat_eq (m s : ℕ) :
    bitsOfNat m s = (List.range m).filter fun t ↦ s.testBit t := (rfl)

private lemma allSubmasksAux_nil (check : ℕ → Bool) (acc : ℕ) :
    allSubmasksAux check acc [] = check acc := (rfl)

private lemma allSubmasksAux_cons (check : ℕ → Bool) (acc b : ℕ) (bs : List ℕ) :
    allSubmasksAux check acc (b :: bs) =
      (allSubmasksAux check acc bs && allSubmasksAux check (acc + 2 ^ b) bs) := (rfl)

private lemma all_properCoveredSet_subset_of_cert {m : ℕ} [NeZero (2 ^ m - 1)]
    (L_inA L_inC : List ℕ) (h1A : L_inA.all (· < 2 ^ m - 1) = true)
    (hsub_ok : L_inA.all (fun s ↦ allSubmasksAux
      (fun k ↦ (k == s) || inCosetList (2 ^ m - 1) m L_inC k) 0 (bitsOfNat m s)) = true)
    (s : ZMod (2 ^ m - 1)) (hs : s ∈ listSet (2 ^ m - 1) L_inA) :
    properCoveredSet m s.val ⊆ cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_inC) := by
  rw [listSet_def] at hs; simp only [List.mem_toFinset, List.mem_map] at hs
  rcases hs with ⟨y, hy, rfl⟩
  have hyn : y < 2 ^ m - 1 := by simpa using (List.all_eq_true.mp h1A) y hy
  have hym : y < 2 ^ m := lt_of_lt_of_le hyn (Nat.sub_le _ _)
  rw [ZMod.val_natCast_of_lt hyn]
  intro a ha; rcases mem_properCoveredSet_iff.mp ha with ⟨V, hV, rfl⟩
  have hlt : ∑ t ∈ V, 2 ^ t < y := sum_two_pow_lt_of_ssubset hV
  have hbits_nd : (bitsOfNat m y).Nodup := List.Nodup.filter _ List.nodup_range
  have hsub_toFinset : V ⊆ (bitsOfNat m y).toFinset := fun t ht ↦ by
    have htm := hV.subset ht
    have ht_lt : t < m := by
      have hsub_rng : y.bitSupport ⊆ Finset.range m :=
        Nat.lt_two_pow_iff_bitSupport_subset_range.mp hym
      exact Finset.mem_range.mp (hsub_rng htm)
    rw [bitsOfNat_eq]
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨ht_lt, Nat.mem_bitSupport_iff.mp htm⟩
  have hmem_all := (List.all_eq_true.mp hsub_ok) y hy
  have hspec : ∀ (bs : List ℕ) (acc : ℕ), bs.Nodup →
      allSubmasksAux (fun k ↦ (k == y) || inCosetList (2 ^ m - 1) m L_inC k) acc bs = true →
      ∀ V ⊆ bs.toFinset,
        ((acc + ∑ t ∈ V, 2 ^ t == y) ||
          inCosetList (2 ^ m - 1) m L_inC (acc + ∑ t ∈ V, 2 ^ t)) = true := by
    intro bs; induction bs with
    | nil =>
      intro acc _ h V hV
      rw [List.toFinset_nil, Finset.subset_empty] at hV; subst hV
      simpa [allSubmasksAux_nil] using h
    | cons b bs ih =>
      intro acc hnd h V hV
      obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
      rw [allSubmasksAux_cons, Bool.and_eq_true] at h
      by_cases hbV : b ∈ V
      · have hV' : V.erase b ⊆ bs.toFinset := fun t ht ↦ by
          have := hV (Finset.erase_subset _ _ ht)
          rw [List.toFinset_cons, Finset.mem_insert] at this
          exact this.resolve_left (Finset.ne_of_mem_erase ht)
        have heq := ih (acc + 2 ^ b) hnd' h.2 _ hV'
        rwa [show acc + 2 ^ b + ∑ t ∈ V.erase b, 2 ^ t = acc + ∑ t ∈ V, 2 ^ t by
          rw [← Finset.add_sum_erase V (fun t ↦ 2 ^ t) hbV]; ring] at heq
      · have hV' : V ⊆ bs.toFinset := fun t ht ↦ by
          have := hV ht; rw [List.toFinset_cons, Finset.mem_insert] at this
          exact this.resolve_left fun heq ↦ hbV (heq ▸ ht)
        exact ih acc hnd' h.1 V hV'
  have hres := hspec _ 0 hbits_nd hmem_all V hsub_toFinset
  simp only [zero_add, Bool.or_eq_true, beq_iff_eq] at hres
  exact mem_cosetClosure_listSet_of_inCoset L_inC _ (hres.resolve_left hlt.ne)

theorem cyclicDerivativeAscendant_list_of_cert {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {m : ℕ} [NeZero (2 ^ m - 1)] (hm : 1 ≤ m)
    (hcard : Fintype.card K = (2 ^ m - 1) + 1) {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1))
    (L_inC L_outC L_inA L_outA : List ℕ)
    (hpartC : isCosetPart m L_inC L_outC = true) (hpartA : isCosetPart m L_inA L_outA = true)
    (hsub_ok : L_inA.all (fun s ↦ allSubmasksAux
      (fun k ↦ (k == s) || inCosetList (2 ^ m - 1) m L_inC k) 0 (bitsOfNat m s)) = true)
    (daWits : List (ℕ × ℕ)) (hw_map : daWits.map Prod.fst = L_outA)
    (hw_ok : daWits.all (fun w ↦ (w.2 < 2 ^ m - 1) && ((w.2 &&& w.1) == w.2) && (w.2 != w.1) &&
      inCosetList (2 ^ m - 1) m L_outC w.2) = true) :
    cyclicDerivativeAscendant hcard hα
        (extendedCode α (cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_inC))) =
      extendedCode α (cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_inA)) := by
  let n := 2 ^ m - 1
  let S_C := cosetClosure n 2 (listSet n L_inC)
  let S_A := cosetClosure n 2 (listSet n L_inA)
  let C := extendedCode α S_C
  have hSC_cl : ∀ s ∈ S_C, (2 : ZMod n) * s ∈ S_C := fun s hs ↦ natCast_mul_mem_cosetClosure 2 hs
  have hSA_cl : ∀ s ∈ S_A, (2 : ZMod n) * s ∈ S_A := fun s hs ↦ natCast_mul_mem_cosetClosure 2 hs
  obtain ⟨_, _, _, _, hdisjC, _, _, _⟩ := cosetPart_spec hm hpartC
  obtain ⟨h1A, h2A, _, _, _, hunivA, _, hrepsA⟩ := cosetPart_spec hm hpartA
  have hC_ext := isExtendedCyclicCode_extendedCode hα S_C
  have hle_right : extendedCode α S_A ≤ cyclicDerivativeAscendant hcard hα C := by
    refine le_cyclicDerivativeAscendant_of_isExtendedCyclicCode hcard hα
      (isExtendedCyclicCode_extendedCode hα S_A) fun β hβ ↦ ?_
    rw [cyclicDerivativeDescendant_eq_extendedCode hcard hα
        (isExtendedCyclicCode_extendedCode hα S_A) hβ,
      extendedCodeExponentSet_extendedCode hα hSA_cl,
      extendedCode_le_iff hα (fun _ ↦ natCast_two_mul_mem_cyclicDescendantExponentSet) hSC_cl]
    intro x hx
    rcases mem_cyclicDescendantExponentSet_iff.mp hx with ⟨s, hs, hxs⟩
    rw [hrepsA] at hs
    have hpc : properCoveredSet m s.val ⊆ S_C :=
      all_properCoveredSet_subset_of_cert L_inA L_inC h1A hsub_ok s hs
    have hmem := cosetClosure_mono n 2 hpc hxs; rw [cosetClosure_idem] at hmem; exact hmem
  have hDA_cl := extendedCodeExponentSet_closed hα
    (isExtendedCyclicCode_cyclicDerivativeAscendant hcard hα C)
  have hle_left : cyclicDerivativeAscendant hcard hα C ≤ extendedCode α S_A := by
    rw [← extendedCode_extendedCodeExponentSet hα
        (isExtendedCyclicCode_cyclicDerivativeAscendant hcard hα C),
      extendedCode_le_iff hα hDA_cl hSA_cl]
    intro x hx
    rcases Finset.mem_union.mp (hunivA ▸ Finset.mem_univ x) with hA | hOutA
    · exact hA
    · exfalso
      rcases mem_cosetClosure_iff.mp hOutA with ⟨r, hr, hxr⟩
      rw [listSet_def] at hr; simp only [List.mem_toFinset, List.mem_map] at hr
      rcases hr with ⟨ry, hry, rfl⟩
      have hryn : ry < n := by simpa using (List.all_eq_true.mp h2A) ry hry
      rw [← hw_map, List.mem_map] at hry
      rcases hry with ⟨⟨ry', a⟩, hmem_w, hfst⟩; dsimp at hfst; subst hfst
      have hok := (List.all_eq_true.mp hw_ok) (ry', a) hmem_w
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hok
      obtain ⟨⟨⟨_, hsub_a⟩, hne_a⟩, ha_out⟩ := hok
      have hr_DA : ((ry' : ℕ) : ZMod n) ∈
          extendedCodeExponentSet hα
            (isExtendedCyclicCode_cyclicDerivativeAscendant hcard hα C) := by
        rcases ZMod.mem_cyclotomicCoset.mp hxr with ⟨j, hjx⟩
        have hpow_cl : ∀ t (y : ZMod n), y ∈
            extendedCodeExponentSet hα
              (isExtendedCyclicCode_cyclicDerivativeAscendant hcard hα C) →
            ((2 : ℕ) : ZMod n) ^ t * y ∈
              extendedCodeExponentSet hα
                (isExtendedCyclicCode_cyclicDerivativeAscendant hcard hα C) := by
          intro t; induction t with
          | zero => intro y hy; simpa using hy
          | succ t ih =>
            intro y hy; rw [pow_succ', mul_assoc]; exact hDA_cl _ (ih y hy)
        have hin := hpow_cl ((m - j % m) % m) x hx
        have h2m : ((2 : ℕ) : ZMod n) ^ m = 1 := by
          have : ((2 ^ m : ℕ) : ZMod n) = 1 := by
            rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := m)), Nat.cast_add,
              show (n : ZMod n) = 0 from ZMod.natCast_self n, zero_add, Nat.cast_one]
          simpa [Nat.cast_pow] using this
        have hj_decomp : j = m * (j / m) + j % m := (Nat.div_add_mod j m).symm
        have hinv : ((2 : ℕ) : ZMod n) ^ ((m - j % m) % m) *
            (((ry' : ℕ) : ZMod n) * ((2 : ℕ) : ZMod n) ^ j) = ((ry' : ℕ) : ZMod n) := by
          rw [mul_left_comm, ← pow_add]
          by_cases hj0 : j % m = 0
          · have hmod0 : (m - j % m) % m = 0 := by rw [hj0, Nat.sub_zero, Nat.mod_self]
            have heq : (m - j % m) % m + j = m * (j / m) := by
              rw [hmod0, zero_add]; conv_lhs => rw [hj_decomp, hj0, add_zero]
            rw [heq, pow_mul, h2m, one_pow, mul_one]
          · have hjm : j % m < m := Nat.mod_lt j (by omega)
            have hmod1 : (m - j % m) % m = m - j % m := Nat.mod_eq_of_lt (by omega)
            have heq : (m - j % m) % m + j = m * (j / m + 1) := by
              rw [hmod1]; conv_lhs => arg 2; rw [hj_decomp]
              rw [show m - j % m + (m * (j / m) + j % m) = m * (j / m) + (m - j % m + j % m) by
                omega, Nat.sub_add_cancel hjm.le, Nat.mul_add, mul_one]
            rw [heq, pow_mul, h2m, one_pow, mul_one]
        rw [hjx] at hin
        change ((2 : ℕ) : ZMod n) ^ ((m - j % m) % m) *
          (((ry' : ℕ) : ZMod n) * ((2 : ℕ) : ZMod n) ^ j) ∈ _ at hin
        rwa [hinv] at hin
      have hpc := (mem_extendedCodeExponentSet_cyclicDerivativeAscendant_iff hcard hα hC_ext
        ((ry' : ℕ) : ZMod n)).mp hr_DA
      rw [extendedCodeExponentSet_extendedCode hα hSC_cl] at hpc
      have ha_pc : ((a : ℕ) : ZMod n) ∈ properCoveredSet m (((ry' : ℕ) : ZMod n)).val := by
        rw [ZMod.val_natCast_of_lt hryn, mem_properCoveredSet_iff]
        refine ⟨a.bitSupport, Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun heq ↦
          hne_a (Nat.bitSupport_inj.mp heq)⟩, by rw [Nat.sum_two_pow_bitSupport]⟩
        rw [Nat.mem_bitSupport_iff] at ht ⊢
        have htb : (a &&& ry').testBit t = true := hsub_a.symm ▸ ht
        rw [Nat.testBit_and, Bool.and_eq_true] at htb; exact htb.2
      have ha_SC : ((a : ℕ) : ZMod n) ∈ S_C :=
        hpc (subset_cosetClosure _ 2 _ ha_pc)
      have ha_outC := mem_cosetClosure_listSet_of_inCoset L_outC a ha_out
      exact Finset.disjoint_left.mp hdisjC ha_SC ha_outC
  exact le_antisymm hle_left hle_right

private lemma exponentSet_list_of_poly2_cert_n {P : (ZMod 2)[X]} {m : ℕ} (n : ℕ)
    (hn : n = 2 ^ m - 1) [NeZero n] {pTail : List ℕ} (hP : P = polyOfExps (m :: pTail))
    (hp : sortedDesc (m :: pTail) = true) (hm : 2 ≤ m) [hirr : Fact (Irreducible P)]
    {α : AdjoinRoot P} (hα_eq : α = AdjoinRoot.root P) (hα : IsPrimitiveRoot α n)
    (sq : List (List ℕ)) (hsq_len : sq.length = m) (hsq : isSqChain m pTail [1] sq = true)
    {gHead : ℕ} {gTail : List ℕ} (hg : sortedDesc (gHead :: gTail) = true)
    (hdvd_Xn : modPStep gHead gTail (2 ^ m) [n, 0] = []) (L_in L_out : List ℕ)
    (hpart : isCosetPart m L_in L_out = true)
    (hcard_in : (L_in.map (cosetSizeNat n m)).sum = n - gHead)
    (certs : List (ℕ × List ℕ)) (hcerts_map : certs.map Prod.fst = L_out)
    (hcerts : certs.all (fun c ↦
      let xr := powFromSqP m pTail sq (if c.1 = 0 then 0 else n - c.1)
      match c.2 with
      | [] => false
      | mh :: mt => sortedDesc c.2 && (c.2.all (· ≤ m)) &&
          (modPStep mh mt (gHead + 1) (gHead :: gTail) == []) &&
          (evalModPAux m pTail xr c.2 0 (m + 1) == [])) = true) :
    polyOfExps (gHead :: gTail) ∣ Polynomial.X ^ n - 1 ∧
      exponentSet n α (polyOfExps (gHead :: gTail)) = cosetClosure n 2 (listSet n L_in) := by
  subst hn; subst hα_eq
  exact exponentSet_list_of_poly2_cert hP hp hm hα sq hsq_len hsq hg hdvd_Xn L_in L_out hpart
    hcard_in certs hcerts_map hcerts

private lemma directionalDeriv_exps_vecOfExtMask_eq_n {P : (ZMod 2)[X]} {m : ℕ} (n : ℕ)
    (hn : n = 2 ^ m - 1) [NeZero n] (hm : 1 ≤ m) {pTail : List ℕ}
    (hP : P = polyOfExps (m :: pTail)) (hp : sortedDesc (m :: pTail) = true)
    [hirr : Fact (Irreducible P)] [hft : Fintype (AdjoinRoot P)]
    (hcard : Fintype.card (AdjoinRoot P) = n + 1)
    {α : AdjoinRoot P} (hα_eq : α = AdjoinRoot.root P) (hα : IsPrimitiveRoot α n)
    (betaExps : List ℕ) (hbs : sortedDesc betaExps = true) (hblt : ∀ e ∈ betaExps, e < m)
    (tab : List ℕ)
    (htab : checkAddConstTab m (maskOfExps (m :: pTail)) (maskOfExps betaExps) tab = true)
    (w : ℕ) :
    directionalDeriv hcard hα (AdjoinRoot.mk P (polyOfExps betaExps)) (vecOfExtMask n w) =
      vecOfExtMask n (derivMask w tab) := by
  subst hn; subst hα_eq
  exact directionalDeriv_exps_vecOfExtMask_eq hm hP hp hcard hα betaExps hbs hblt tab htab w

private lemma finrank_minimalDerivativeDescendant_of_cert_n {P : (ZMod 2)[X]} {m : ℕ} (n : ℕ)
    (hn : n = 2 ^ m - 1) [NeZero n] (hm : 1 ≤ m) {pTail : List ℕ}
    (hP : P = polyOfExps (m :: pTail)) (hp : sortedDesc (m :: pTail) = true)
    [hirr : Fact (Irreducible P)] [hft : Fintype (AdjoinRoot P)]
    (hcard : Fintype.card (AdjoinRoot P) = n + 1)
    {α : AdjoinRoot P} (hα_eq : α = AdjoinRoot.root P) (hα : IsPrimitiveRoot α n)
    {gHead : ℕ} {gTail : List ℕ} (hg_s : sortedDesc (gHead :: gTail) = true)
    (hodd : (gHead :: gTail).length % 2 = 1) (h0 : 0 ∈ gHead :: gTail)
    (hdvd : polyOfExps (gHead :: gTail) ∣ Polynomial.X ^ n - 1)
    {k r : ℕ} (hk : gHead + k = n) (addOneTab : List ℕ)
    (htab : checkAddConstTab m (maskOfExps (m :: pTail)) 1 addOneTab = true)
    (rangeMasks rangePivs : Fin r → ℕ)
    (hrpiv_lt : ∀ j, rangePivs j < 2 ^ m) (hrpiv_inj : Function.Injective rangePivs)
    (hrcert : (let dRowsList := (List.range k).map fun i ↦
        derivMask (shiftCodewordMask (maskOfExps (gHead :: gTail)) i) addOneTab
      let pm := maskOfFin rangePivs
      (List.finRange r).all
        (fun j ↦ (xorFoldList (rangeMasks j) dRowsList &&& pm) == (1 <<< rangePivs j))) = true)
    (kerMasks kerPivs : Fin (k - r) → ℕ)
    (hkpiv_lt : ∀ t, kerPivs t < k) (hkpiv_inj : Function.Injective kerPivs)
    (hkcert : (let dRowsList := (List.range k).map fun i ↦
        derivMask (shiftCodewordMask (maskOfExps (gHead :: gTail)) i) addOneTab
      let pm := maskOfFin kerPivs
      (List.finRange (k - r)).all (fun t ↦
        ((kerMasks t &&& pm) == (1 <<< kerPivs t)) &&
          (xorFoldList (kerMasks t) dRowsList == 0))) = true) :
    Module.finrank (ZMod 2) (minimalDerivativeDescendant hcard hα
      (extendedCode α (exponentSet n α (polyOfExps (gHead :: gTail)))) 1) = r := by
  subst hn; subst hα_eq
  exact finrank_minimalDerivativeDescendant_of_cert hm hP hp hcard hα hg_s hodd h0 hdvd hk
    addOneTab _ htab rfl rangeMasks rangePivs hrpiv_lt hrpiv_inj hrcert kerMasks kerPivs
    hkpiv_lt hkpiv_inj hkcert

private lemma cyclicDerivativeAscendant_list_of_cert_n {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {m : ℕ} (n : ℕ) (hn : n = 2 ^ m - 1) [NeZero n] (hm : 1 ≤ m)
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (L_inC L_outC L_inA L_outA : List ℕ)
    (hpartC : isCosetPart m L_inC L_outC = true) (hpartA : isCosetPart m L_inA L_outA = true)
    (hsub_ok : L_inA.all (fun s ↦ allSubmasksAux
      (fun k ↦ (k == s) || inCosetList n m L_inC k) 0 (bitsOfNat m s)) = true)
    (daWits : List (ℕ × ℕ)) (hw_map : daWits.map Prod.fst = L_outA)
    (hw_ok : daWits.all (fun w ↦ (w.2 < n) && ((w.2 &&& w.1) == w.2) && (w.2 != w.1) &&
      inCosetList n m L_outC w.2) = true) :
    cyclicDerivativeAscendant hcard hα (extendedCode α (cosetClosure n 2 (listSet n L_inC))) =
      extendedCode α (cosetClosure n 2 (listSet n L_inA)) := by
  subst hn
  exact cyclicDerivativeAscendant_list_of_cert hm hcard hα L_inC L_outC L_inA L_outA hpartC hpartA
    hsub_ok daWits hw_map hw_ok

end EGAndAscendantCerts

/-! ### 2. Examples 1–3 (`GF(16)`, `(16, 7)` code, `(16, 5)` Hadamard DD, `(16, 3)` mDD) -/

section GF16Examples

/-- Generator polynomial `g(x) = 1 + x^4 + x^6 + x^7 + x^8` of Example 1 (`ex:ex_1`). -/
noncomputable def gEx1 : (ZMod 2)[X] := polyOfExps [8, 7, 6, 4, 0]

theorem gEx1_def : gEx1 = polyOfExps [8, 7, 6, 4, 0] := (rfl)

/-- The `(16, 7)` extended cyclic code `C` of Example 1 over `GF(16)`. -/
noncomputable def ex1Code : TauCeti.LinearCode (ZMod 2) (Option (Fin 15)) :=
  extendedCode α16 (exponentSet 15 α16 gEx1)

theorem ex1Code_def : ex1Code = extendedCode α16 (exponentSet 15 α16 gEx1) := (rfl)

private lemma ex1_Lpart : isCosetPart 4 [0, 1, 5] [3, 7] = true := by decide

private lemma ex1_cert :
    polyOfExps [8, 7, 6, 4, 0] ∣ Polynomial.X ^ 15 - 1 ∧
      exponentSet 15 α16 gEx1 = cosetClosure 15 2 (listSet 15 [0, 1, 5]) := by
  have h := exponentSet_list_of_poly2_cert_n (m := 4) 15 rfl primPoly4_eq rfl (by omega) α16_def
    isPrimitiveRoot_α16 sq16 rfl (by decide) (gHead := 8) (gTail := [7, 6, 4, 0]) rfl (by decide)
    [0, 1, 5] [3, 7] ex1_Lpart (by decide) [(3, [4, 3, 2, 1, 0]), (7, [4, 1, 0])] rfl (by decide)
  simpa only [gEx1] using h

theorem ex1_exponentSet :
    exponentSet 15 α16 gEx1 = cosetClosure 15 2 (listSet 15 [0, 1, 5]) := ex1_cert.2

theorem ex1_exponentSet_eq :
    exponentSet 15 α16 gEx1 = ({0, 1, 2, 4, 8, 5, 10} : Finset (ZMod 15)) := by
  rw [ex1_exponentSet]
  have hsub : ({0, 1, 2, 4, 8, 5, 10} : Finset (ZMod 15)) ⊆
      cosetClosure 15 2 (listSet 15 [0, 1, 5]) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_cosetClosure_listSet_of_inCoset (m := 4) [0, 1, 5] _ (by decide)
  have hcard : #(cosetClosure 15 2 (listSet 15 [0, 1, 5])) ≤
      ({0, 1, 2, 4, 8, 5, 10} : Finset (ZMod 15)).card := by
    have : NeZero (2 ^ 4 - 1) := ⟨by decide⟩
    have hcs : #(cosetClosure 15 2 (listSet 15 [0, 1, 5])) =
        (List.map (cosetSizeNat (2 ^ 4 - 1) 4) [0, 1, 5]).sum :=
      (cosetPart_spec (m := 4) (by omega) ex1_Lpart).2.2.2.2.2.2.1
    rw [hcs]; decide
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

theorem ex1_zeros :
    ∀ j ∈ ([1, 2, 4, 8, 3, 6, 12, 9] : List ℕ), Polynomial.aeval (α16 ^ j) gEx1 = 0 := by
  intro j hj
  have hj_lt : j < 15 := by revert j hj; decide
  have hj_out : (-((j : ℕ) : ZMod 15)) ∉ exponentSet 15 α16 gEx1 := by
    rw [ex1_exponentSet_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    revert j hj; decide
  have h0 := (InformationTheory.Coding.mem_exponentSet_iff (n := 15) (α := α16) (g := gEx1)
    (j := -((j : ℕ) : ZMod 15))).not.mp hj_out
  push Not at h0
  have hval : (-((j : ℕ) : ZMod 15)).val = if j = 0 then 0 else 15 - j := by
    by_cases h0j : j = 0
    · subst h0j; simp
    · have hne : ((j : ℕ) : ZMod 15) ≠ 0 := by
        intro hz; have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt hj_lt] at hv; exact h0j hv
      rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h hne, ZMod.val_natCast_of_lt hj_lt,
        ite_eq_right_iff.mpr fun h ↦ absurd h h0j]
  rw [hval] at h0
  have hinv : (α16 ^ (if j = 0 then 0 else 15 - j))⁻¹ = α16 ^ j := by
    split_ifs with h0j
    · subst h0j; simp
    · exact inv_eq_of_mul_eq_one_right (by
        rw [← pow_add, show 15 - j + j = 15 by omega, isPrimitiveRoot_α16.pow_eq_one])
  rwa [hinv] at h0

theorem ex1_finrank_and_decomp :
    Module.finrank (ZMod 2) ex1Code = 7 ∧
      ex1Code = ⨆ s ∈ ({0, 1, 5} : Finset (ZMod 15)), extendedMinimalCode α16 s := by
  have : NeZero (2 ^ 4 - 1) := ⟨by decide⟩
  have hcl : ∀ s ∈ exponentSet 15 α16 gEx1, (2 : ZMod 15) * s ∈ exponentSet 15 α16 gEx1 :=
    fun s hs ↦ by
      have hsub := exponentSet_subset_of_mem_cyclotomicCoset (F := ZMod 2) isPrimitiveRoot_α16
        gEx1 hs
      rw [ZMod.card] at hsub
      exact hsub (ZMod.natCast_mul_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset 15 2 s))
  have hdim : Module.finrank (ZMod 2) ex1Code = 7 := by
    rw [ex1Code, finrank_extendedCode isPrimitiveRoot_α16 hcl, ex1_exponentSet_eq]; decide
  have hreps : cosetReps 15 2 (exponentSet 15 α16 gEx1) = ({0, 1, 5} : Finset (ZMod 15)) := by
    have hcr : cosetReps 15 2 (cosetClosure 15 2 (listSet 15 [0, 1, 5])) = listSet 15 [0, 1, 5] :=
      (cosetPart_spec (m := 4) (by omega) ex1_Lpart).2.2.2.2.2.2.2
    rw [ex1_exponentSet, hcr]
    ext r; simp only [listSet_def, List.mem_toFinset, List.mem_map, List.mem_cons,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨x, hx, rfl⟩; rcases hx with rfl | rfl | rfl | ⟨⟨_⟩⟩ <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> [exact ⟨0, by simp, rfl⟩;
        exact ⟨1, by simp, rfl⟩; exact ⟨5, by simp, rfl⟩]⟩
  refine ⟨hdim, ?_⟩
  rw [ex1Code, extendedCode_eq_iSup_extendedMinimalCode isPrimitiveRoot_α16 hcl, hreps]

/-- Example 2 (`ex:ex_2`): the cyclic DD of `ex1Code` is the `(16, 5, 8)` augmented/biorthogonal
Hadamard code `RM(1, 4)` (`S_D = {0, 1, 2, 4, 8}`). -/
theorem ex2_cyclicDerivativeDescendant {β : GF16} (hβ : β ≠ 0) :
    cyclicDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code β =
        extendedCode α16 (@rmExponentSet 4 1 ⟨by decide⟩) ∧
      Module.finrank (ZMod 2) (cyclicDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code β) =
        5 ∧
      Set.hammingMinDist (cyclicDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code β :
        Set (Option (Fin 15) → ZMod 2)) = 8 ∧
      TauCeti.IsPermutationEquivalent
        (cyclicDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code β)
        (TauCeti.reedMullerCode (ZMod 2) 1 4) := by
  have : NeZero (2 ^ 4 - 1) := ⟨by decide⟩
  have hdd := cyclicDescendant_list_of_cert (m := 4) (by omega) [0, 1, 5] [0, 1] (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) [(0, 1, 0), (1, 5, 1)] rfl
    (by decide)
  have hdd1 : cyclicDescendantExponentSet 4 (cosetClosure 15 2 (listSet 15 [0, 1, 5])) =
      cosetClosure 15 2 (listSet 15 [0, 1]) := hdd.1
  have hdd_part : isCosetPart 4 [0, 1] [3, 5, 7] = true := by decide
  have hrm1 : rmExponentSet 4 1 = cosetClosure 15 2 (listSet 15 [0, 1]) := by
    have hsub1 : ({0, 1, 2, 4, 8} : Finset (ZMod 15)) ⊆ cosetClosure 15 2 (listSet 15 [0, 1]) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        exact mem_cosetClosure_listSet_of_inCoset (m := 4) [0, 1] _ (by decide)
    have hsub2 : ({0, 1, 2, 4, 8} : Finset (ZMod 15)) ⊆ rmExponentSet 4 1 := by
      intro x hx; rw [mem_rmExponentSet_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
        at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
    have hcard_cl : #(cosetClosure 15 2 (listSet 15 [0, 1])) = 5 := by
      have hcs : #(cosetClosure 15 2 (listSet 15 [0, 1])) =
          (List.map (cosetSizeNat (2 ^ 4 - 1) 4) [0, 1]).sum :=
        (cosetPart_spec (m := 4) (by omega) hdd_part).2.2.2.2.2.2.1
      rw [hcs]; decide
    have hcard_rm : #(rmExponentSet 4 1) = 5 := by
      rw [card_rmExponentSet_eq_sum_choose (by omega)]; decide
    have he1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [hcard_cl]; decide)
    have he2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard_rm]; decide)
    exact he2.symm.trans he1
  have hex1_cl : ∀ s ∈ exponentSet 15 α16 gEx1, (2 : ZMod 15) * s ∈ exponentSet 15 α16 gEx1 :=
    fun s hs ↦ by rw [ex1_exponentSet] at hs ⊢; exact natCast_mul_mem_cosetClosure 2 hs
  have hext : cyclicDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code β =
      extendedCode α16 (@rmExponentSet 4 1 ⟨by decide⟩) := by
    rw [ex1Code, cyclicDerivativeDescendant_eq_extendedCode (m := 4) card_gf16 isPrimitiveRoot_α16
        (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α16 _) hβ,
      extendedCodeExponentSet_extendedCode isPrimitiveRoot_α16 hex1_cl,
      ex1_exponentSet, hdd1, ← hrm1]
  refine ⟨hext, ?_, ?_, ?_⟩
  · rw [hext, finrank_extendedCode isPrimitiveRoot_α16 (rmExponentSet_closed (m := 4) 1),
      card_rmExponentSet_eq_sum_choose (by omega)]; decide
  · rw [hext]; exact hammingMinDist_extendedCode_rmExponentSet (by omega) card_gf16
      isPrimitiveRoot_α16
  · rw [hext]; exact isPermutationEquivalent_extendedCode_rmExponentSet_reedMullerCode (by omega)
      card_gf16 isPrimitiveRoot_α16

private lemma addOneTab4_ok :
    checkAddConstTab 4 (maskOfExps [4, 1, 0]) (maskOfExps [0])
      (buildAddConstTab 4 (maskOfExps [4, 1, 0]) (maskOfExps [0])) = true := by decide

private lemma addAlphaTab4_ok :
    checkAddConstTab 4 (maskOfExps [4, 1, 0]) (maskOfExps [1])
      (buildAddConstTab 4 (maskOfExps [4, 1, 0]) (maskOfExps [1])) = true := by decide

private lemma extCyclicShift_symm_vecOfExtMask_eq {n x y : ℕ} [NeZero n]
    (h0 : x.testBit 0 = y.testBit 0)
    (hs : (List.range n).all (fun i ↦ x.testBit ((i + 1) % n + 1) == y.testBit (i + 1)) =
      true) :
    (extCyclicShift (ZMod 2) n).symm (vecOfExtMask n x) = vecOfExtMask n y := by
  ext p; rw [extCyclicShift_symm_apply]; rcases p with _ | i
  · simp [vecOfExtMask_none, h0]
  · simp only [extCyclicShiftPerm_some, vecOfExtMask_some, TauCeti.cyclicShiftPerm_apply_val]
    have hok := (List.all_eq_true.mp hs) i.1 (List.mem_range.mpr i.2)
    simp only [beq_iff_eq] at hok; rw [hok]

/-- Example 3 (Section 5.1): generator matrix `G`, derivative matrix `D`, and exact `(16, 3, 8)`
parameters of `D_1(ex1Code)` (`finrank = 3`, `hammingMinDist = 8`), plus the explicit shift witness
comparing `Δ_α(a)` (`0x8f58`) with `Δ_1(a^(1))` (`0x47ac`) and `Δ_1(a)` (`0xa6f`). -/
theorem ex3_minimalDerivativeDescendant :
    let D1 := minimalDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code 1
    let tab := buildAddConstTab 4 (maskOfExps [4, 1, 0]) (maskOfExps [0])
    let gMask := maskOfExps [8, 7, 6, 4, 0]
    (List.range 7).map (fun i ↦ shiftCodewordMask gMask i) =
      [0x3a3, 0x745, 0xe89, 0x1d11, 0x3a21, 0x7441, 0xe881] ∧
    (List.range 7).map (fun i ↦ derivMask (shiftCodewordMask gMask i) tab) =
      [0x47ac, 0xa6f, 0x4dc3, 0xb853, 0xa6f, 0x4dc3, 0xb853] ∧
    Module.finrank (ZMod 2) D1 = 3 ∧
    Set.hammingMinDist (D1 : Set (Option (Fin 15) → ZMod 2)) = 8 ∧
    ((extCyclicShift (ZMod 2) 15).symm (vecOfExtMask 15 0x745) = vecOfExtMask 15 0x3a3 ∧
     directionalDeriv card_gf16 isPrimitiveRoot_α16 α16 (vecOfExtMask 15 0x745) =
       vecOfExtMask 15 0x8f58 ∧
     (extCyclicShift (ZMod 2) 15).symm
       (directionalDeriv card_gf16 isPrimitiveRoot_α16 α16 (vecOfExtMask 15 0x745)) =
       directionalDeriv card_gf16 isPrimitiveRoot_α16 1 (vecOfExtMask 15 0x3a3) ∧
     directionalDeriv card_gf16 isPrimitiveRoot_α16 1 (vecOfExtMask 15 0x745) =
       vecOfExtMask 15 0xa6f ∧
     directionalDeriv card_gf16 isPrimitiveRoot_α16 1 (vecOfExtMask 15 0x3a3) =
       vecOfExtMask 15 0x47ac) := by
  dsimp only
  have h1_eq : AdjoinRoot.mk primPoly4 (polyOfExps [0]) = (1 : GF16) := by
    rw [polyOfExps_one, map_one]
  have hα_eq : AdjoinRoot.mk primPoly4 (polyOfExps [1]) = α16 := by
    rw [polyOfExps_X, AdjoinRoot.mk_X, α16_def]
  have hderiv1 : ∀ w, directionalDeriv card_gf16 isPrimitiveRoot_α16 1 (vecOfExtMask 15 w) =
      vecOfExtMask 15
        (derivMask w (buildAddConstTab 4 (maskOfExps [4, 1, 0]) (maskOfExps [0]))) := fun w ↦ by
    have hres := directionalDeriv_exps_vecOfExtMask_eq_n (m := 4) 15 rfl (by omega) primPoly4_eq rfl
      card_gf16 α16_def isPrimitiveRoot_α16 [0] rfl (by decide) _ addOneTab4_ok w
    simpa only [h1_eq] using hres
  have hderivA : ∀ w, directionalDeriv card_gf16 isPrimitiveRoot_α16 α16 (vecOfExtMask 15 w) =
      vecOfExtMask 15
        (derivMask w (buildAddConstTab 4 (maskOfExps [4, 1, 0]) (maskOfExps [1]))) := fun w ↦ by
    have hres := directionalDeriv_exps_vecOfExtMask_eq_n (m := 4) 15 rfl (by omega) primPoly4_eq rfl
      card_gf16 α16_def isPrimitiveRoot_α16 [1] rfl (by decide) _ addAlphaTab4_ok w
    simpa only [hα_eq] using hres
  have hdim3 : Module.finrank (ZMod 2)
      (minimalDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code 1) = 3 := by
    rw [ex1Code, gEx1]
    exact finrank_minimalDerivativeDescendant_of_cert_n (m := 4) 15 rfl (by omega) primPoly4_eq rfl
      card_gf16 α16_def isPrimitiveRoot_α16 (gHead := 8) (gTail := [7, 6, 4, 0]) (by decide)
      (by decide) (by decide) ex1_cert.1 (k := 7) (r := 3) rfl
      (buildAddConstTab 4 (maskOfExps [4, 1, 0]) 1) rfl ![3, 1, 11] ![0, 2, 4]
      (by decide) (by decide) (by decide) ![49, 18, 36, 72] ![0, 1, 2, 3]
      (by decide) (by decide) (by decide)
  refine ⟨by decide, by decide, hdim3, ?_, ?_⟩
  · have hC : IsExtendedCyclicCode ex1Code :=
      isExtendedCyclicCode_extendedCode isPrimitiveRoot_α16 _
    have hD1_ne : minimalDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code 1 ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hdim3; omega
    have hlower : 8 ≤ Set.hammingMinDist
        (minimalDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code 1 :
          Set (Option (Fin 15) → ZMod 2)) := by
      have hmin := (ex2_cyclicDerivativeDescendant one_ne_zero).2.2.1
      rw [← hmin]
      exact hammingMinDist_cyclicDerivativeDescendant_le_minimalDerivativeDescendant
        card_gf16 isPrimitiveRoot_α16 hC one_ne_zero hD1_ne
    have hcw_mem : vecOfExtMask 15 (shiftCodewordMask (maskOfExps [8, 7, 6, 4, 0]) 2) ∈
        ex1Code :=
      vecOfExtMask_shiftCodewordMask_mem isPrimitiveRoot_α16 (by decide) (by decide) ex1_cert.1
        (k := 7) (by omega) ⟨2, by omega⟩
    have hrow2_mem : vecOfExtMask 15 0x4dc3 ∈
        minimalDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code 1 := by
      have hm : directionalDeriv card_gf16 isPrimitiveRoot_α16 1
            (vecOfExtMask 15 (shiftCodewordMask (maskOfExps [8, 7, 6, 4, 0]) 2)) ∈
          minimalDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code 1 :=
        (mem_minimalDerivativeDescendant_iff card_gf16 isPrimitiveRoot_α16).mpr
          ⟨_, hcw_mem, rfl⟩
      rw [hderiv1, show derivMask (shiftCodewordMask (maskOfExps [8, 7, 6, 4, 0]) 2)
        (buildAddConstTab 4 (maskOfExps [4, 1, 0]) (maskOfExps [0])) = 0x4dc3 by decide] at hm
      exact hm
    have hwt8 : hammingNorm (vecOfExtMask 15 0x4dc3) = 8 := by
      rw [hammingNorm_vecOfExtMask]; decide
    have hne0 : vecOfExtMask 15 0x4dc3 ≠ 0 := fun h0 ↦ by
      rw [h0, hammingNorm_zero] at hwt8; omega
    exact le_antisymm ((Set.hammingMinDist_le_hammingNorm
      (minimalDerivativeDescendant card_gf16 isPrimitiveRoot_α16 ex1Code 1).zero_mem hrow2_mem
      hne0).trans hwt8.le) hlower
  · have hsh1 : (extCyclicShift (ZMod 2) 15).symm (vecOfExtMask 15 0x745) =
        vecOfExtMask 15 0x3a3 :=
      extCyclicShift_symm_vecOfExtMask_eq (by decide) (by decide)
    have hshD : (extCyclicShift (ZMod 2) 15).symm (vecOfExtMask 15 0x8f58) =
        vecOfExtMask 15 0x47ac :=
      extCyclicShift_symm_vecOfExtMask_eq (by decide) (by decide)
    have hdA : directionalDeriv card_gf16 isPrimitiveRoot_α16 α16 (vecOfExtMask 15 0x745) =
        vecOfExtMask 15 0x8f58 := by
      rw [hderivA]; exact congrArg (vecOfExtMask 15) (by decide)
    have hd1 : directionalDeriv card_gf16 isPrimitiveRoot_α16 1 (vecOfExtMask 15 0x745) =
        vecOfExtMask 15 0xa6f := by
      rw [hderiv1]; exact congrArg (vecOfExtMask 15) (by decide)
    have hd1s : directionalDeriv card_gf16 isPrimitiveRoot_α16 1 (vecOfExtMask 15 0x3a3) =
        vecOfExtMask 15 0x47ac := by
      rw [hderiv1]; exact congrArg (vecOfExtMask 15) (by decide)
    exact ⟨hsh1, hdA, by rw [hdA, hshD, hd1s], hd1, hd1s⟩

end GF16Examples

/-! ### 3. Section 4.3: `(64, 24)` and `(64, 45)` eBCH codes and Euclidean Geometry descendants -/

section Sec43Examples

/-- Generator polynomial `0xF69AC20921` of the `(64, 24)` eBCH code in Section 4.3. -/
noncomputable def g64_24 : (ZMod 2)[X] :=
  polyOfExps [39, 38, 37, 36, 34, 33, 31, 28, 27, 25, 23, 22, 17, 11, 8, 5, 0]

/-- Generator polynomial `0x782CF` of the `(64, 45)` eBCH code in Section 4.3. -/
noncomputable def g64_45 : (ZMod 2)[X] :=
  polyOfExps [18, 17, 16, 15, 9, 7, 6, 3, 2, 1, 0]

private lemma g64_24_Lpart :
    isCosetPart 6 [0, 1, 3, 5, 9, 21] [7, 11, 13, 15, 23, 27, 31] = true := by decide

private lemma eg_3_2_Lpart :
    isCosetPart 6 [0, 1, 5] [3, 7, 9, 11, 13, 15, 21, 23, 27, 31] = true := by decide

private lemma g64_45_Lpart :
    isCosetPart 6 [0, 1, 3, 5, 7, 9, 11, 13, 21, 27] [15, 23, 31] = true := by decide

private lemma eg_2_3_Lpart :
    isCosetPart 6 [0, 1, 3, 5, 9, 11, 13, 27] [7, 15, 21, 23, 31] = true := by decide

/-- Section 4.3 (`(64, 24)` eBCH): exponent set equals `bchExponentSet 63 16`, dimension `24`,
exponent degree `3`, minimum distance `≥ 16`, and cyclic DD equals the `(64, 13)` extended EG code
`EG(3, 2^2)`. -/
theorem sec43_ebch64_24 {β : GF64} (hβ : β ≠ 0) :
    let C := extendedCode α64 (exponentSet 63 α64 g64_24)
    exponentSet 63 α64 g64_24 = bchExponentSet 63 16 ∧
    Module.finrank (ZMod 2) C = 24 ∧
    exponentDeg 6 (exponentSet 63 α64 g64_24) = 3 ∧
    16 ≤ Set.hammingMinDist (C : Set (Option (Fin 63) → ZMod 2)) ∧
    cyclicDerivativeDescendant card_gf64 isPrimitiveRoot_α64 C β =
      extendedCode α64 (egExponentSet 3 2) ∧
    Module.finrank (ZMod 2) (extendedCode α64 (egExponentSet 3 2)) = 13 := by
  dsimp only
  have : NeZero (2 ^ 6 - 1) := ⟨by decide⟩
  have hpoly : polyOfExps [39, 38, 37, 36, 34, 33, 31, 28, 27, 25, 23, 22, 17, 11, 8, 5, 0] ∣
        Polynomial.X ^ 63 - 1 ∧
      exponentSet 63 α64 g64_24 = cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 21]) := by
    have h := exponentSet_list_of_poly2_cert_n (m := 6) 63 rfl primPoly6_eq rfl (by omega) α64_def
      isPrimitiveRoot_α64 sq64 rfl (by decide)
      (gHead := 39) (gTail := [38, 37, 36, 34, 33, 31, 28, 27, 25, 23, 22, 17, 11, 8, 5, 0])
      rfl (by decide) [0, 1, 3, 5, 9, 21] [7, 11, 13, 15, 23, 27, 31] g64_24_Lpart (by decide)
      [(7, [6, 3, 0]), (11, [6, 4, 3, 1, 0]), (13, [6, 5, 3, 2, 0]), (15, [6, 4, 2, 1, 0]),
       (23, [6, 5, 2, 1, 0]), (27, [3, 2, 0]), (31, [6, 1, 0])] rfl (by decide)
    simpa only [g64_24] using h
  have hexp := hpoly.2
  have hbch : bchExponentSet 63 16 = cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 21]) :=
    bchExponentSet_list_of_cert (m := 6) (by omega) (by omega)
      [0, 1, 3, 5, 9, 21] [7, 11, 13, 15, 23, 27, 31] g64_24_Lpart (by decide) (by decide)
  have heg : egExponentSet 3 2 = cosetClosure 63 2 (listSet 63 [0, 1, 5]) :=
    egExponentSet_list_of_cert (m_eg := 3) (s_eg := 2) (by omega) (by omega)
      [0, 1, 5] [3, 7, 9, 11, 13, 15, 21, 23, 27, 31] eg_3_2_Lpart (by decide) (by decide)
  have hcl : ∀ s ∈ cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 21]),
      (2 : ZMod 63) * s ∈ cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 21]) := fun s hs ↦
    natCast_mul_mem_cosetClosure 2 hs
  have heg_cl : ∀ s ∈ cosetClosure 63 2 (listSet 63 [0, 1, 5]),
      (2 : ZMod 63) * s ∈ cosetClosure 63 2 (listSet 63 [0, 1, 5]) := fun s hs ↦
    natCast_mul_mem_cosetClosure 2 hs
  have hdd := cyclicDescendant_list_of_cert (m := 6) (by omega)
    [0, 1, 3, 5, 9, 21] [0, 1, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) [(0, 1, 0), (1, 3, 1), (5, 21, 5)] rfl (by decide)
  have hdd1 : cyclicDescendantExponentSet 6
        (cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 21])) =
      cosetClosure 63 2 (listSet 63 [0, 1, 5]) := hdd.1
  have havoid : ∀ j ∈ Finset.range 14,
      -((1 + j : ℕ) : ZMod 63) ∉ cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 21]) :=
    consec_zeros_list_of_cert (m := 6) (δ := 15) (by omega) (by omega)
      [0, 1, 3, 5, 9, 21] [7, 11, 13, 15, 23, 27, 31] g64_24_Lpart (by decide)
  refine ⟨hexp.trans hbch.symm, ?_, ?_, ?_, ?_, ?_⟩
  · have hcs : #(cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 21])) =
        (List.map (cosetSizeNat (2 ^ 6 - 1) 6) [0, 1, 3, 5, 9, 21]).sum :=
      (cosetPart_spec (m := 6) (by omega) g64_24_Lpart).2.2.2.2.2.2.1
    rw [hexp, finrank_extendedCode isPrimitiveRoot_α64 hcl, hcs]; decide
  · rw [hexp]; exact exponentDeg_listSet_of_cert (m := 6) (d := 3) (by omega)
      [0, 1, 3, 5, 9, 21] (by decide) (by decide) (by decide)
  · rw [hexp]
    exact add_one_le_hammingMinDist_extendedCode_of_bch_of_odd isPrimitiveRoot_α64 hcl
      ⟨0, subset_cosetClosure _ 2 _ (by simp [listSet_def])⟩ (by omega) (by decide) havoid
  · rw [cyclicDerivativeDescendant_eq_extendedCode (m := 6) card_gf64 isPrimitiveRoot_α64
        (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α64 _) hβ,
      hexp, extendedCodeExponentSet_extendedCode isPrimitiveRoot_α64 hcl, hdd1, heg]
  · have hcs : #(cosetClosure 63 2 (listSet 63 [0, 1, 5])) =
        (List.map (cosetSizeNat (2 ^ 6 - 1) 6) [0, 1, 5]).sum :=
      (cosetPart_spec (m := 6) (by omega) eg_3_2_Lpart).2.2.2.2.2.2.1
    rw [heg]
    change Module.finrank (ZMod 2)
      (extendedCode (n := 63) α64 (cosetClosure 63 2 (listSet 63 [0, 1, 5]))) = 13
    rw [finrank_extendedCode isPrimitiveRoot_α64 heg_cl, hcs]; decide

/-- Section 4.3 (`(64, 45)` eBCH): exponent set equals `bchExponentSet 63 8`, dimension `45`,
exponent degree `4`, minimum distance `≥ 8`, and cyclic DD is a `(64, 34)` subcode of the
`(64, 37)` extended EG code `EG(2, 2^3)`. -/
theorem sec43_ebch64_45 {β : GF64} (hβ : β ≠ 0) :
    let C := extendedCode α64 (exponentSet 63 α64 g64_45)
    exponentSet 63 α64 g64_45 = bchExponentSet 63 8 ∧
    Module.finrank (ZMod 2) C = 45 ∧
    exponentDeg 6 (exponentSet 63 α64 g64_45) = 4 ∧
    8 ≤ Set.hammingMinDist (C : Set (Option (Fin 63) → ZMod 2)) ∧
    Module.finrank (ZMod 2) (cyclicDerivativeDescendant card_gf64 isPrimitiveRoot_α64 C β) = 34 ∧
    cyclicDerivativeDescendant card_gf64 isPrimitiveRoot_α64 C β ≤
      extendedCode α64 (egExponentSet 2 3) ∧
    Module.finrank (ZMod 2) (extendedCode α64 (egExponentSet 2 3)) = 37 := by
  dsimp only
  have : NeZero (2 ^ 6 - 1) := ⟨by decide⟩
  have hpoly : polyOfExps [18, 17, 16, 15, 9, 7, 6, 3, 2, 1, 0] ∣ Polynomial.X ^ 63 - 1 ∧
      exponentSet 63 α64 g64_45 =
        cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 7, 9, 11, 13, 21, 27]) := by
    have h := exponentSet_list_of_poly2_cert_n (m := 6) 63 rfl primPoly6_eq rfl (by omega) α64_def
      isPrimitiveRoot_α64 sq64 rfl (by decide)
      (gHead := 18) (gTail := [17, 16, 15, 9, 7, 6, 3, 2, 1, 0]) rfl (by decide)
      [0, 1, 3, 5, 7, 9, 11, 13, 21, 27] [15, 23, 31] g64_45_Lpart (by decide)
      [(15, [6, 4, 2, 1, 0]), (23, [6, 5, 2, 1, 0]), (31, [6, 1, 0])] rfl (by decide)
    simpa only [g64_45] using h
  have hexp := hpoly.2
  have hbch : bchExponentSet 63 8 =
      cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 7, 9, 11, 13, 21, 27]) :=
    bchExponentSet_list_of_cert (m := 6) (by omega) (by omega)
      [0, 1, 3, 5, 7, 9, 11, 13, 21, 27] [15, 23, 31] g64_45_Lpart (by decide) (by decide)
  have heg : egExponentSet 2 3 = cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13, 27]) :=
    egExponentSet_list_of_cert (m_eg := 2) (s_eg := 3) (by omega) (by omega)
      [0, 1, 3, 5, 9, 11, 13, 27] [7, 15, 21, 23, 31] eg_2_3_Lpart (by decide) (by decide)
  have hcl : ∀ s ∈ cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 7, 9, 11, 13, 21, 27]),
      (2 : ZMod 63) * s ∈ cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 7, 9, 11, 13, 21, 27]) :=
    fun s hs ↦ natCast_mul_mem_cosetClosure 2 hs
  have hdd_cl : ∀ s ∈ cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13]),
      (2 : ZMod 63) * s ∈ cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13]) :=
    fun s hs ↦ natCast_mul_mem_cosetClosure 2 hs
  have heg_cl : ∀ s ∈ cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13, 27]),
      (2 : ZMod 63) * s ∈ cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13, 27]) :=
    fun s hs ↦ natCast_mul_mem_cosetClosure 2 hs
  have hdd := cyclicDescendant_list_of_cert (m := 6) (by omega)
    [0, 1, 3, 5, 7, 9, 11, 13, 21, 27] [0, 1, 3, 5, 9, 11, 13]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [(0, 1, 0), (1, 3, 1), (3, 7, 3), (5, 7, 5), (9, 11, 9), (11, 27, 11), (13, 27, 19)] rfl
    (by decide)
  have hdd1 : cyclicDescendantExponentSet 6
        (cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 7, 9, 11, 13, 21, 27])) =
      cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13]) := hdd.1
  have hdd_card : #(cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13])) =
      (List.map (cosetSizeNat (2 ^ 6 - 1) 6) [0, 1, 3, 5, 9, 11, 13]).sum := by
    have hcard := hdd.2.2; rw [hdd.1] at hcard; exact hcard
  have hdd_eq : cyclicDerivativeDescendant card_gf64 isPrimitiveRoot_α64
      (extendedCode α64 (exponentSet 63 α64 g64_45)) β =
      extendedCode α64 (cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13])) := by
    rw [cyclicDerivativeDescendant_eq_extendedCode (m := 6) card_gf64 isPrimitiveRoot_α64
        (isExtendedCyclicCode_extendedCode isPrimitiveRoot_α64 _) hβ,
      hexp, extendedCodeExponentSet_extendedCode isPrimitiveRoot_α64 hcl, hdd1]
  have havoid : ∀ j ∈ Finset.range 6, -((1 + j : ℕ) : ZMod 63) ∉
      cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 7, 9, 11, 13, 21, 27]) :=
    consec_zeros_list_of_cert (m := 6) (δ := 7) (by omega) (by omega)
      [0, 1, 3, 5, 7, 9, 11, 13, 21, 27] [15, 23, 31] g64_45_Lpart (by decide)
  refine ⟨hexp.trans hbch.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcs : #(cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 7, 9, 11, 13, 21, 27])) =
        (List.map (cosetSizeNat (2 ^ 6 - 1) 6) [0, 1, 3, 5, 7, 9, 11, 13, 21, 27]).sum :=
      (cosetPart_spec (m := 6) (by omega) g64_45_Lpart).2.2.2.2.2.2.1
    rw [hexp, finrank_extendedCode isPrimitiveRoot_α64 hcl, hcs]; decide
  · rw [hexp]; exact exponentDeg_listSet_of_cert (m := 6) (d := 4) (by omega)
      [0, 1, 3, 5, 7, 9, 11, 13, 21, 27] (by decide) (by decide) (by decide)
  · rw [hexp]
    exact add_one_le_hammingMinDist_extendedCode_of_bch_of_odd isPrimitiveRoot_α64 hcl
      ⟨0, subset_cosetClosure _ 2 _ (by simp [listSet_def])⟩ (by omega) (by decide) havoid
  · rw [hdd_eq, finrank_extendedCode isPrimitiveRoot_α64 hdd_cl, hdd_card]; decide
  · rw [hdd_eq, heg]
    change extendedCode (n := 63) α64 (cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13])) ≤
      extendedCode (n := 63) α64 (cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13, 27]))
    rw [extendedCode_le_iff isPrimitiveRoot_α64 hdd_cl heg_cl]
    exact cosetClosure_mono 63 2 (fun x hx ↦ by
      rw [listSet_def] at hx ⊢; simp only [List.mem_toFinset, List.mem_map] at hx ⊢
      rcases hx with ⟨y, hy, rfl⟩; exact ⟨y, by fin_cases hy <;> simp, rfl⟩)
  · have hcs : #(cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13, 27])) =
        (List.map (cosetSizeNat (2 ^ 6 - 1) 6) [0, 1, 3, 5, 9, 11, 13, 27]).sum :=
      (cosetPart_spec (m := 6) (by omega) eg_2_3_Lpart).2.2.2.2.2.2.1
    rw [heg]
    change Module.finrank (ZMod 2)
      (extendedCode (n := 63) α64 (cosetClosure 63 2 (listSet 63 [0, 1, 3, 5, 9, 11, 13, 27]))) = 37
    rw [finrank_extendedCode isPrimitiveRoot_α64 heg_cl, hcs]; decide

end Sec43Examples

/-! ### 4. Section 4.5: `(256, 175)` extended EG code and `DA(256, 191)` ascendant -/

section Sec45Examples

/-- Generator polynomial `0x11377F7700FA55335BA55` of the `(256, 175)` extended EG code. -/
noncomputable def gEG256 : (ZMod 2)[X] :=
  polyOfExps [80, 76, 73, 72, 70, 69, 68, 66, 65, 64, 63, 62, 61, 60, 58, 57, 56, 54, 53, 52,
    43, 42, 41, 40, 39, 37, 34, 32, 30, 28, 25, 24, 21, 20, 18, 16, 15, 13, 12, 11, 9, 6, 4, 2, 0]

/-- Generator polynomial `0x19ACCC1AE68A0CEFF` of `DA(256, 191)`. -/
noncomputable def gDA256 : (ZMod 2)[X] :=
  polyOfExps [64, 63, 60, 59, 57, 55, 54, 51, 50, 47, 46, 40, 39, 37, 35, 34, 33, 30, 29, 27, 23,
    21, 15, 14, 11, 10, 9, 7, 6, 5, 4, 3, 2, 1, 0]

private lemma eg256_Lpart :
    isCosetPart 8 [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 51, 53, 55,
      59, 85, 87, 119] [15, 31, 45, 47, 61, 63, 91, 95, 111, 127] = true := by decide

private lemma da256_Lpart :
    isCosetPart 8 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 45, 51,
      53, 55, 59, 85, 87, 119] [31, 47, 61, 63, 91, 95, 111, 127] = true := by decide

private lemma hammingNorm_parityExtend_polyToCodeword_polyOfExps (n : ℕ) (es : List ℕ)
    (hs : sortedDesc es = true) (hlt : es.all (· < n) = true) (heven : es.length % 2 = 0) :
    hammingNorm (TauCeti.parityExtend (TauCeti.polyToCodeword n (polyOfExps es))) = es.length := by
  have hnd := nodup_of_sortedDesc hs
  have hlt' : ∀ e ∈ es, e < n := fun e he ↦ by simpa using (List.all_eq_true.mp hlt) e he
  have hcoeff : ∀ j : Fin n,
      TauCeti.polyToCodeword n (polyOfExps es) j = if j.1 ∈ es then 1 else 0 := fun j ↦ by
    rw [TauCeti.polyToCodeword_apply, polyOfExps_eq_sum_toFinset hnd]
    change (Polynomial.lcoeff (ZMod 2) j.1) _ = _; rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    split_ifs with hj
    · rw [Finset.sum_eq_single j.1
        (fun b _ hne ↦ by split_ifs with h <;> simp_all)
        fun hn ↦ absurd (List.mem_toFinset.mpr hj) hn]
      simp
    · rw [Finset.sum_eq_zero]; intro b hb
      split_ifs with hbj
      · exact absurd (List.mem_toFinset.mp (hbj ▸ hb)) hj
      · rfl
  have hsum0 : ∑ j : Fin n, TauCeti.polyToCodeword n (polyOfExps es) j = 0 := by
    simp_rw [hcoeff, Finset.sum_boole]
    have hcard : #((Finset.univ : Finset (Fin n)).filter fun j ↦ j.1 ∈ es) = es.length := by
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun e he ↦
        ⟨⟨e, hlt' e (List.mem_toFinset.mp he)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp he⟩, rfl⟩
    rw [hcard, ← Nat.div_add_mod es.length 2, heven, add_zero, Nat.cast_mul,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  rw [TauCeti.hammingNorm_eq_ncard_support]
  classical
  rw [Set.ncard_eq_toFinset_card']
  have hbij : #(Function.support
      (TauCeti.parityExtend (TauCeti.polyToCodeword n (polyOfExps es)))).toFinset = es.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun x _ ↦ match x with | none => 0 | some j => j.1) (fun x hx ↦ ?_)
      (fun a ha b hb h ↦ ?_) (fun e he ↦ ?_)
    · rw [Set.mem_toFinset, Function.mem_support] at hx
      rcases x with _ | j
      · rw [TauCeti.parityExtend_none, hsum0] at hx; exact absurd rfl hx
      · rw [TauCeti.parityExtend_some, hcoeff] at hx
        by_cases hj : j.1 ∈ es
        · exact List.mem_toFinset.mpr hj
        · simp [hj] at hx
    · rw [Set.mem_toFinset, Function.mem_support] at ha hb
      rcases a with _ | ia <;> rcases b with _ | ib
      · rfl
      · rw [TauCeti.parityExtend_none, hsum0] at ha; exact absurd rfl ha
      · rw [TauCeti.parityExtend_none, hsum0] at hb; exact absurd rfl hb
      · exact congrArg some (Fin.ext h)
    · refine ⟨some ⟨e, hlt' e (List.mem_toFinset.mp he)⟩, ?_, rfl⟩
      rw [Set.mem_toFinset, Function.mem_support, TauCeti.parityExtend_some, hcoeff]
      simp [List.mem_toFinset.mp he]
  exact hbij

/-- Section 4.5 (`(256, 175)` extended EG code): matches `egExponentSet 2 4`, has dimension `175`,
exponent degree `6`, and exact minimum Hamming distance `18`. -/
theorem sec45_eg256_175 :
    let C := extendedCode α256 (exponentSet 255 α256 gEG256)
    exponentSet 255 α256 gEG256 = egExponentSet 2 4 ∧
    Module.finrank (ZMod 2) C = 175 ∧
    exponentDeg 8 (exponentSet 255 α256 gEG256) = 6 ∧
    Set.hammingMinDist (C : Set (Option (Fin 255) → ZMod 2)) = 18 := by
  dsimp only
  have : NeZero (2 ^ 8 - 1) := ⟨by decide⟩
  have hpoly : polyOfExps [80, 76, 73, 72, 70, 69, 68, 66, 65, 64, 63, 62, 61, 60, 58, 57, 56, 54,
      53, 52, 43, 42, 41, 40, 39, 37, 34, 32, 30, 28, 25, 24, 21, 20, 18, 16, 15, 13, 12, 11, 9, 6,
      4, 2, 0] ∣ Polynomial.X ^ 255 - 1 ∧
      exponentSet 255 α256 gEG256 = cosetClosure 255 2 (listSet 255
        [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 51, 53, 55, 59, 85, 87,
          119]) := by
    have h := exponentSet_list_of_poly2_cert_n (m := 8) 255 rfl primPoly8_eq rfl (by omega) α256_def
      isPrimitiveRoot_α256 sq256 rfl (by decide)
      (gHead := 80) (gTail := [76, 73, 72, 70, 69, 68, 66, 65, 64, 63, 62, 61, 60, 58, 57, 56, 54,
        53, 52, 43, 42, 41, 40, 39, 37, 34, 32, 30, 28, 25, 24, 21, 20, 18, 16, 15, 13, 12, 11, 9,
        6, 4, 2, 0]) rfl (by decide +kernel)
      [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 51, 53, 55, 59, 85, 87,
        119] [15, 31, 45, 47, 61, 63, 91, 95, 111, 127] eg256_Lpart (by decide)
      [(15, [8, 7, 6, 4, 2, 1, 0]), (31, [8, 6, 5, 3, 0]), (45, [8, 5, 4, 3, 0]),
       (47, [8, 5, 3, 1, 0]), (61, [8, 7, 6, 5, 2, 1, 0]), (63, [8, 6, 5, 4, 2, 1, 0]),
       (91, [8, 6, 4, 3, 2, 1, 0]), (95, [8, 7, 6, 5, 4, 1, 0]),
       (111, [8, 7, 5, 4, 3, 2, 0]), (127, [8, 4, 3, 2, 0])] rfl (by decide)
    simpa only [gEG256] using h
  have hexp := hpoly.2
  have heg : egExponentSet 2 4 = cosetClosure 255 2 (listSet 255
      [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 51, 53, 55, 59, 85, 87,
        119]) :=
    egExponentSet_list_of_cert (m_eg := 2) (s_eg := 4) (by omega) (by omega)
      [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 51, 53, 55, 59, 85, 87,
        119] [15, 31, 45, 47, 61, 63, 91, 95, 111, 127] eg256_Lpart (by decide) (by decide)
  have hcl : ∀ s ∈ exponentSet 255 α256 gEG256,
      (2 : ZMod 255) * s ∈ exponentSet 255 α256 gEG256 := fun s hs ↦ by
    rw [hexp] at hs ⊢; exact natCast_mul_mem_cosetClosure 2 hs
  have havoid : ∀ j ∈ Finset.range 16,
      -((1 + j : ℕ) : ZMod 255) ∉ exponentSet 255 α256 gEG256 := by
    rw [hexp]
    exact consec_zeros_list_of_cert (m := 8) (δ := 17) (by omega) (by omega)
      [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 51, 53, 55, 59, 85, 87,
        119] [15, 31, 45, 47, 61, 63, 91, 95, 111, 127] eg256_Lpart (by decide)
  have hlower : 18 ≤ Set.hammingMinDist
      (extendedCode α256 (exponentSet 255 α256 gEG256) : Set (Option (Fin 255) → ZMod 2)) :=
    add_one_le_hammingMinDist_extendedCode_of_bch_of_odd isPrimitiveRoot_α256 hcl
      ⟨0, by rw [hexp]; exact subset_cosetClosure _ 2 _ (by simp [listSet_def])⟩ (by omega)
      (by decide) havoid
  let wt18 : List ℕ :=
    [235, 224, 194, 191, 163, 150, 147, 141, 112, 92, 86, 74, 62, 55, 22, 20, 6, 1]
  have hdvd18 : gEG256 ∣ polyOfExps wt18 :=
    (modPStep_eq_nil_iff (pHead := 80) (pTail := [76, 73, 72, 70, 69, 68, 66, 65, 64, 63, 62, 61,
      60, 58, 57, 56, 54, 53, 52, 43, 42, 41, 40, 39, 37, 34, 32, 30, 28, 25, 24, 21, 20, 18, 16,
      15, 13, 12, 11, 9, 6, 4, 2, 0]) (by decide) (fuel := 256) (xs := wt18) (by decide)
      (by decide)).mp (by decide)
  have hf_deg18 : (polyOfExps wt18).degree < (255 : WithBot ℕ) := by
    rw [polyOfExps_eq_sum_toFinset (nodup_of_sortedDesc (by decide))]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe 255)).mpr
      fun e he ↦ ?_)
    rw [Polynomial.degree_X_pow]
    have hall : wt18.all (· < 255) = true := by decide
    exact WithBot.coe_lt_coe.mpr
      (by simpa using (List.all_eq_true.mp hall) e (List.mem_toFinset.mp he))
  have hpoly1 : gEG256 ∣ Polynomial.X ^ 255 - 1 := hpoly.1
  have hcw18_mem : TauCeti.parityExtend (TauCeti.polyToCodeword 255 (polyOfExps wt18)) ∈
      extendedCode α256 (exponentSet 255 α256 gEG256) := by
    rw [extendedCode_def, ← InformationTheory.Coding.cyclicCodeOfGenPoly_eq_cyclicCodeOfExponentSet
      (F := ZMod 2) isPrimitiveRoot_α256 hpoly1, TauCeti.parityExtension_def]
    exact Submodule.mem_map_of_mem
      (TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hf_deg18 hdvd18)
  have hnorm18 : hammingNorm (TauCeti.parityExtend (TauCeti.polyToCodeword 255 (polyOfExps wt18))) =
      18 :=
    hammingNorm_parityExtend_polyToCodeword_polyOfExps 255 wt18 (by decide) (by decide) (by decide)
  have hne18 : TauCeti.parityExtend (TauCeti.polyToCodeword 255 (polyOfExps wt18)) ≠ 0 := by
    intro h0; rw [h0, hammingNorm_zero] at hnorm18; omega
  refine ⟨hexp.trans heg.symm, ?_, ?_, le_antisymm ?_ hlower⟩
  · have hcs : #(cosetClosure 255 2 (listSet 255 [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25,
        27, 29, 37, 39, 43, 51, 53, 55, 59, 85, 87, 119])) = (List.map (cosetSizeNat (2 ^ 8 - 1) 8)
        [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 51, 53, 55, 59, 85, 87,
          119]).sum :=
      (cosetPart_spec (m := 8) (by omega) eg256_Lpart).2.2.2.2.2.2.1
    rw [finrank_extendedCode isPrimitiveRoot_α256 hcl, hexp, hcs]; decide
  · rw [hexp]; exact exponentDeg_listSet_of_cert (m := 8) (d := 6) (by omega)
      [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 51, 53, 55, 59, 85, 87,
        119] (by decide) (by decide) (by decide)
  · exact (Set.hammingMinDist_le_hammingNorm
      (extendedCode α256 (exponentSet 255 α256 gEG256)).zero_mem hcw18_mem hne18).trans hnorm18.le

/-- Section 4.5 (`DA(256, 191)`): the cyclic DA of `(256, 175)` extended EG is the `(256, 191)`
extended cyclic code generated by `0x19ACCC1AE68A0CEFF`, satisfying `191 ≤ ∑_{i≤7} C(8, i)` and
minimum distance `≥ 16` via the BCH bound (and `≥ 9` via Proposition 5). -/
theorem sec45_da256_191 :
    let C := extendedCode α256 (egExponentSet 2 4)
    let DA := cyclicDerivativeAscendant card_gf256 isPrimitiveRoot_α256 C
    DA = extendedCode α256 (exponentSet 255 α256 gDA256) ∧
    Module.finrank (ZMod 2) DA = 191 ∧
    Module.finrank (ZMod 2) DA ≤ ∑ i ∈ Finset.range 8, Nat.choose 8 i ∧
    16 ≤ Set.hammingMinDist (DA : Set (Option (Fin 255) → ZMod 2)) ∧
    9 ≤ Set.hammingMinDist (DA : Set (Option (Fin 255) → ZMod 2)) := by
  dsimp only
  have : NeZero (2 ^ 8 - 1) := ⟨by decide⟩
  have hda_poly : polyOfExps [64, 63, 60, 59, 57, 55, 54, 51, 50, 47, 46, 40, 39, 37, 35, 34, 33,
      30, 29, 27, 23, 21, 15, 14, 11, 10, 9, 7, 6, 5, 4, 3, 2, 1, 0] ∣ Polynomial.X ^ 255 - 1 ∧
      exponentSet 255 α256 gDA256 = cosetClosure 255 2 (listSet 255
        [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 45, 51, 53, 55, 59,
          85, 87, 119]) := by
    have h := exponentSet_list_of_poly2_cert_n (m := 8) 255 rfl primPoly8_eq rfl (by omega) α256_def
      isPrimitiveRoot_α256 sq256 rfl (by decide)
      (gHead := 64) (gTail := [63, 60, 59, 57, 55, 54, 51, 50, 47, 46, 40, 39, 37, 35, 34, 33, 30,
        29, 27, 23, 21, 15, 14, 11, 10, 9, 7, 6, 5, 4, 3, 2, 1, 0]) rfl (by decide +kernel)
      [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 45, 51, 53, 55, 59,
        85, 87, 119] [31, 47, 61, 63, 91, 95, 111, 127] da256_Lpart (by decide)
      [(31, [8, 6, 5, 3, 0]), (47, [8, 5, 3, 1, 0]), (61, [8, 7, 6, 5, 2, 1, 0]),
       (63, [8, 6, 5, 4, 2, 1, 0]), (91, [8, 6, 4, 3, 2, 1, 0]), (95, [8, 7, 6, 5, 4, 1, 0]),
       (111, [8, 7, 5, 4, 3, 2, 0]), (127, [8, 4, 3, 2, 0])] rfl (by decide)
    simpa only [gDA256] using h
  have heg_eq : egExponentSet 2 4 = cosetClosure 255 2 (listSet 255
      [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 51, 53, 55, 59, 85, 87,
        119]) :=
    egExponentSet_list_of_cert (m_eg := 2) (s_eg := 4) (by omega) (by omega)
      [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 51, 53, 55, 59, 85, 87,
        119] [15, 31, 45, 47, 61, 63, 91, 95, 111, 127] eg256_Lpart (by decide) (by decide)
  have hda : cyclicDerivativeAscendant card_gf256 isPrimitiveRoot_α256
        (extendedCode α256 (egExponentSet 2 4)) =
      extendedCode α256 (exponentSet 255 α256 gDA256) := by
    rw [heg_eq, hda_poly.2]
    exact cyclicDerivativeAscendant_list_of_cert_n (m := 8) 255 rfl (by omega) card_gf256
      isPrimitiveRoot_α256
      [0, 1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 51, 53, 55, 59, 85, 87,
        119] [15, 31, 45, 47, 61, 63, 91, 95, 111, 127]
      [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 45, 51, 53, 55, 59,
        85, 87, 119] [31, 47, 61, 63, 91, 95, 111, 127]
      eg256_Lpart da256_Lpart (by decide)
      [(31, 15), (47, 15), (61, 45), (63, 15), (91, 75), (95, 15), (111, 15), (127, 15)]
      rfl (by decide)
  have hcl_da : ∀ s ∈ exponentSet 255 α256 gDA256,
      (2 : ZMod 255) * s ∈ exponentSet 255 α256 gDA256 := fun s hs ↦ by
    rw [hda_poly.2] at hs ⊢; exact natCast_mul_mem_cosetClosure 2 hs
  have hdim : Module.finrank (ZMod 2)
      (cyclicDerivativeAscendant card_gf256 isPrimitiveRoot_α256
        (extendedCode α256 (egExponentSet 2 4))) = 191 := by
    have hcs : #(cosetClosure 255 2 (listSet 255 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23,
        25, 27, 29, 37, 39, 43, 45, 51, 53, 55, 59, 85, 87, 119])) =
        (List.map (cosetSizeNat (2 ^ 8 - 1) 8) [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25,
          27, 29, 37, 39, 43, 45, 51, 53, 55, 59, 85, 87, 119]).sum :=
      (cosetPart_spec (m := 8) (by omega) da256_Lpart).2.2.2.2.2.2.1
    rw [hda, finrank_extendedCode isPrimitiveRoot_α256 hcl_da, hda_poly.2, hcs]; decide
  have havoid : ∀ j ∈ Finset.range 14,
      -((1 + j : ℕ) : ZMod 255) ∉ exponentSet 255 α256 gDA256 := by
    rw [hda_poly.2]
    exact consec_zeros_list_of_cert (m := 8) (δ := 15) (by omega) (by omega)
      [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 37, 39, 43, 45, 51, 53, 55, 59,
        85, 87, 119] [31, 47, 61, 63, 91, 95, 111, 127] da256_Lpart (by decide)
  have hbch16 : 16 ≤ Set.hammingMinDist
      (cyclicDerivativeAscendant card_gf256 isPrimitiveRoot_α256
        (extendedCode α256 (egExponentSet 2 4)) : Set (Option (Fin 255) → ZMod 2)) := by
    rw [hda]
    exact add_one_le_hammingMinDist_extendedCode_of_bch_of_odd isPrimitiveRoot_α256 hcl_da
      ⟨0, by rw [hda_poly.2]; exact subset_cosetClosure _ 2 _ (by simp [listSet_def])⟩ (by omega)
      (by decide) havoid
  exact ⟨hda, hdim, by rw [hdim]; decide, hbch16, le_trans (by decide) hbch16⟩

end Sec45Examples

end Papers.arxiv_2209_09051
