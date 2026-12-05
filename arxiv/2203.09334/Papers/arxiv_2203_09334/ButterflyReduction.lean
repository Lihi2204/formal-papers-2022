module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldon Chung, Kasper Green Larsen, "Stronger
   3SUM-Indexing Lower Bounds", arXiv:2203.09334, https://arxiv.org/abs/2203.09334, DOI:
   https://doi.org/10.1137/1.9781611977554.ch19. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09334.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction from Butterfly Reachability Oracles to $3\mathrm{SUM}$-Indexing (Theorem 2)

This module formalizes Section 2 (`butterfly.tex:1-116`) of Eldon Chung and Kasper Green Larsen,
*Stronger 3SUM-Indexing Lower Bounds* (`arXiv:2203.09334`), proving Theorem 2
(, `intro.tex:48-51`) strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for both cyclic groups `ZMod m` with `m = Ω(n^2)` (subsuming
`m = Θ(n^2)`) and XOR groups `Fin L → ZMod 2` with `2 ^ L = Ω(n^2)` (subsuming
`L = 2 * ⌈log₂ n⌉ + O(1)`):
1. **Carry-free 5-block Butterfly encoding (`butterfly.tex:31-103`)**: encodes every directed edge
   `e = (k, i, j) ∈ ButterflyEdge B d` into `A₁` and every layer-`k` wildcard completion into `A₂`
   (`|A₁|, |A₂| ≤ d * B ^ (d + 1) ≤ n`), placing the presence indicator in base `3` immediately
   below the layer block so no carries cross into the layer sum (`butterfly.tex:63, 81`). A single
   query `z_{(s, t)}` lies in `A₁ + A₂` if and only if at least one edge of the canonical Butterfly
   path `P(s, t)` is absent from `E` (`butterflyReachability B d E (s, t) = false`).
2. **Single-query cell-probe pullback**: composes `StaticScheme.pullback` with
   `padZModThreeSumInput` (cyclic group) and `padXorThreeSumInput` (XOR group) to convert any
   `(S, w)`-cell-probe solver for `threeSumIndexing` within `T` probes into an `(S, w)`-cell-probe
   solver for `butterflyReachability B d` within `T` probes.
3. **Parameter selection and Lemma 1 instantiation (`butterfly.tex:104-116`)**: setting `B = 2 ^ b`
   around `16 * S * w ^ 2 / n` (`B ≥ 4096`, `B ≥ 16 * w ^ 2`, `log₂ B ≤ 12 * log₂(S * w / n)` under
   `n ≤ S`) and choosing `d ≥ 1` maximal with `64 * d ^ 2 * B ^ (2 * d + 2) ≤ c₀ * n ^ 2`
   discharges `butterfly_reachability_lower_bound_explicit` to establish
   `T = Ω(log₂ n / log₂(S * w / n))`.

## Main results

* `Papers.arxiv_2203_09334.exists_butterfly_scheme_of_zmod_threeSum`: single-query reduction from
  `butterflyReachability B d` to `threeSumIndexing (ZMod m) n`.
* `Papers.arxiv_2203_09334.exists_butterfly_scheme_of_xor_threeSum`: single-query reduction from
  `butterflyReachability (2 ^ b) d` to `threeSumIndexing (Fin L → ZMod 2) n`.
* `Papers.arxiv_2203_09334.adaptive_threeSum_zmod_lower_bound`: Theorem 2 (,
  cyclic group `ZMod m`).
* `Papers.arxiv_2203_09334.adaptive_threeSum_xor_lower_bound`: Theorem 2 (,
  XOR group `Fin L → ZMod 2`).
* `Papers.arxiv_2203_09334.exists_adaptive_threeSum_zmod_witness`,
  `Papers.arxiv_2203_09334.exists_adaptive_threeSum_xor_witness`: non-degenerate intended-domain
  joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2203_09334

open PaperLib PaperLib.CellProbe

/-! ### 1. Mixed-Radix `(4d, 3, B^{2d + 2})` and XOR 5-Block Encodings -/

section FiveBlockEncoding

private def packDigits (R : ℕ) : {m : ℕ} → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, u => u 0 + R * packDigits R (Fin.tail u)

private lemma packDigits_add (R : ℕ) :
    ∀ {m : ℕ} (u v : Fin m → ℕ),
      packDigits R (fun i ↦ u i + v i) = packDigits R u + packDigits R v
  | 0, _, _ => by simp [packDigits]
  | _ + 1, u, v => by
    simp only [packDigits]
    change u 0 + v 0 + R * packDigits R (fun i ↦ u i.succ + v i.succ) =
      (u 0 + R * packDigits R (fun i ↦ u i.succ)) +
        (v 0 + R * packDigits R (fun i ↦ v i.succ))
    rw [packDigits_add R (fun i ↦ u i.succ) (fun i ↦ v i.succ)]
    ring

private lemma packDigits_lt {R : ℕ} (hR : 1 ≤ R) :
    ∀ {m : ℕ} {u : Fin m → ℕ}, (∀ i : Fin m, u i < R) → packDigits R u < R ^ m
  | 0, _, _ => by simp [packDigits]
  | m + 1, u, hu => by
    have h0 : u 0 < R := hu 0
    have htail : packDigits R (Fin.tail u) < R ^ m :=
      packDigits_lt hR fun i ↦ hu i.succ
    have hle : packDigits R (Fin.tail u) + 1 ≤ R ^ m := htail
    calc
      u 0 + R * packDigits R (Fin.tail u)
        < R + R * packDigits R (Fin.tail u) := Nat.add_lt_add_right h0 _
      _ = R * (packDigits R (Fin.tail u) + 1) := by ring
      _ ≤ R * R ^ m := Nat.mul_le_mul_left R hle
      _ = R ^ (m + 1) := by rw [pow_succ']

private lemma eq_and_eq_of_add_mul_eq {a₁ a₂ q₁ q₂ M : ℕ}
    (ha₁ : a₁ < M) (ha₂ : a₂ < M) (h : a₁ + M * q₁ = a₂ + M * q₂) :
    a₁ = a₂ ∧ q₁ = q₂ := by
  have hM : 0 < M := by omega
  have hmod := congrArg (· % M) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
  subst hmod
  exact ⟨rfl, Nat.mul_left_cancel hM (Nat.add_left_cancel h)⟩

private lemma eq_of_packDigits_eq {R : ℕ} :
    ∀ {m : ℕ} {u v : Fin m → ℕ},
      (∀ i : Fin m, u i < R) → (∀ i : Fin m, v i < R) →
      packDigits R u = packDigits R v → u = v
  | 0, _, _, _, _, _ => funext fun i ↦ i.elim0
  | _ + 1, u, v, hu, hv, h => by
    obtain ⟨h0, htail⟩ := eq_and_eq_of_add_mul_eq (hu 0) (hv 0) h
    have htail_eq := eq_of_packDigits_eq (fun i ↦ hu i.succ) (fun i ↦ hv i.succ) htail
    funext i
    refine Fin.cases h0 (fun j ↦ ?_) i
    exact congrFun htail_eq j

@[ext]
private structure ButterflyCodeVec (d : ℕ) where
  top : ℕ
  flag : ℕ
  u : Fin d → ℕ
  v : Fin d → ℕ
  p₁ : ℕ
  p₂ : ℕ

private def ButterflyCodeVec.add {d : ℕ} (c₁ c₂ : ButterflyCodeVec d) : ButterflyCodeVec d where
  top := c₁.top + c₂.top
  flag := c₁.flag + c₂.flag
  u h := c₁.u h + c₂.u h
  v h := c₁.v h + c₂.v h
  p₁ := c₁.p₁ + c₂.p₁
  p₂ := c₁.p₂ + c₂.p₂

private def ButterflyCodeVec.DigitBounded (B d : ℕ) (c : ButterflyCodeVec d) : Prop :=
  (∀ h, c.u h < B) ∧ (∀ h, c.v h < B) ∧ c.p₁ < B ∧ c.p₂ < B

private def lowButterflyVal (B : ℕ) {d : ℕ} (c : ButterflyCodeVec d) : ℕ :=
  c.p₁ + B * (c.p₂ + B * (packDigits B c.u + B ^ d * packDigits B c.v))

private def packButterflyVec (B : ℕ) {d : ℕ} (c : ButterflyCodeVec d) : ℕ :=
  lowButterflyVal B c + B ^ (2 * d + 2) * (c.flag + 3 * c.top)

private lemma lowButterflyVal_add (B : ℕ) {d : ℕ} (c₁ c₂ : ButterflyCodeVec d) :
    lowButterflyVal B (c₁.add c₂) = lowButterflyVal B c₁ + lowButterflyVal B c₂ := by
  dsimp [lowButterflyVal, ButterflyCodeVec.add]
  rw [packDigits_add, packDigits_add]
  ring

private lemma packButterflyVec_add (B : ℕ) {d : ℕ} (c₁ c₂ : ButterflyCodeVec d) :
    packButterflyVec B (c₁.add c₂) = packButterflyVec B c₁ + packButterflyVec B c₂ := by
  dsimp [packButterflyVec]
  rw [lowButterflyVal_add]
  dsimp [ButterflyCodeVec.add]
  ring

private lemma lowButterflyVal_lt {B d : ℕ} (hB : 1 ≤ B) {c : ButterflyCodeVec d}
    (hb : c.DigitBounded B d) :
    lowButterflyVal B c < B ^ (2 * d + 2) := by
  rcases hb with ⟨hu, hv, hp₁, hp₂⟩
  have hu_lt : packDigits B c.u < B ^ d := packDigits_lt hB hu
  have hv_lt : packDigits B c.v < B ^ d := packDigits_lt hB hv
  have h1 : packDigits B c.u + B ^ d * packDigits B c.v < B ^ d * B ^ d := by
    have hle := Nat.succ_le_of_lt hv_lt
    calc
      packDigits B c.u + B ^ d * packDigits B c.v
        < B ^ d + B ^ d * packDigits B c.v := Nat.add_lt_add_right hu_lt _
      _ = B ^ d * (packDigits B c.v + 1) := by ring
      _ ≤ B ^ d * B ^ d := Nat.mul_le_mul_left _ hle
  have h2 : c.p₂ + B * (packDigits B c.u + B ^ d * packDigits B c.v) <
      B * (B ^ d * B ^ d) := by
    have hle := Nat.succ_le_of_lt h1
    calc
      c.p₂ + B * _ < B + B * _ := Nat.add_lt_add_right hp₂ _
      _ = B * (_ + 1) := by ring
      _ ≤ B * (B ^ d * B ^ d) := Nat.mul_le_mul_left B hle
  have h3 : lowButterflyVal B c < B * (B * (B ^ d * B ^ d)) := by
    dsimp [lowButterflyVal]
    have hle := Nat.succ_le_of_lt h2
    calc
      c.p₁ + B * _ < B + B * _ := Nat.add_lt_add_right hp₁ _
      _ = B * (_ + 1) := by ring
      _ ≤ B * (B * (B ^ d * B ^ d)) := Nat.mul_le_mul_left B hle
  refine h3.trans_eq ?_
  rw [show 2 * d + 2 = d + d + 1 + 1 by omega, pow_succ, pow_succ, pow_add]
  ring

private lemma packButterflyVec_lt {B d : ℕ} (hB : 1 ≤ B) (_hd : 1 ≤ d)
    {c : ButterflyCodeVec d} (hb : c.DigitBounded B d) (hflag : c.flag < 3) (htop : c.top < d) :
    packButterflyVec B c < 3 * d * B ^ (2 * d + 2) := by
  have hlow := lowButterflyVal_lt hB hb
  have htf : c.flag + 3 * c.top + 1 ≤ 3 * d := by omega
  dsimp [packButterflyVec]
  calc
    lowButterflyVal B c + B ^ (2 * d + 2) * (c.flag + 3 * c.top)
      < B ^ (2 * d + 2) + B ^ (2 * d + 2) * (c.flag + 3 * c.top) := Nat.add_lt_add_right hlow _
    _ = B ^ (2 * d + 2) * (c.flag + 3 * c.top + 1) := by ring
    _ ≤ B ^ (2 * d + 2) * (3 * d) := Nat.mul_le_mul_left _ htf
    _ = 3 * d * B ^ (2 * d + 2) := by ring

private lemma eq_of_lowButterflyVal_eq {B d : ℕ} (hB : 1 ≤ B)
    {c₁ c₂ : ButterflyCodeVec d} (hb₁ : c₁.DigitBounded B d) (hb₂ : c₂.DigitBounded B d)
    (htop : c₁.top = c₂.top) (hflag : c₁.flag = c₂.flag)
    (heq : lowButterflyVal B c₁ = lowButterflyVal B c₂) :
    c₁ = c₂ := by
  rcases hb₁ with ⟨hu₁, hv₁, hp₁₁, hp₁₂⟩
  rcases hb₂ with ⟨hu₂, hv₂, hp₂₁, hp₂₂⟩
  dsimp only [lowButterflyVal] at heq
  obtain ⟨hp₁_eq, hq₁⟩ := eq_and_eq_of_add_mul_eq hp₁₁ hp₂₁ heq
  obtain ⟨hp₂_eq, hq₂⟩ := eq_and_eq_of_add_mul_eq hp₁₂ hp₂₂ hq₁
  obtain ⟨hu_pack, hv_pack⟩ :=
    eq_and_eq_of_add_mul_eq (packDigits_lt hB hu₁) (packDigits_lt hB hu₂) hq₂
  exact ButterflyCodeVec.ext htop hflag
    (eq_of_packDigits_eq hu₁ hu₂ hu_pack)
    (eq_of_packDigits_eq hv₁ hv₂ hv_pack) hp₁_eq hp₂_eq

private abbrev ButterflyWildcard (B d : ℕ) : Type :=
  (ButterflySwitch B d × Fin B) × Fin B

private lemma card_butterflyWildcard (B d : ℕ) :
    Fintype.card (ButterflyWildcard B d) = d * B ^ (d + 1) := by
  rw [Fintype.card_congr (butterflySwitchWireEquiv B d), card_butterflyEdge]

private def edgeCode {B d : ℕ} (E : Finset (ButterflyEdge B d))
    (e : ButterflyEdge B d) : ButterflyCodeVec d where
  top := e.layer.1
  flag := if e ∈ E then 1 else 0
  u h := if e.layer ≤ h then (e.src h).1 else 0
  v h := if h ≤ e.layer then (e.dst h).1 else 0
  p₁ := 0
  p₂ := 0

private def wildcardCodeNat {B d : ℕ} (w : ButterflyWildcard B d) : ButterflyCodeVec d where
  top := d - 1 - w.1.1.1
  flag := 0
  u h := if hlt : h < w.1.1.1 then (w.1.1.2 ⟨h, ne_of_lt hlt⟩).1 else 0
  v h := if hgt : w.1.1.1 < h then (w.1.1.2 ⟨h, ne_of_gt hgt⟩).1 else 0
  p₁ := w.1.2.1
  p₂ := w.2.1

private def queryCodeNat {B d : ℕ} (s t : Fin d → Fin B) : ButterflyCodeVec d where
  top := d - 1
  flag := 0
  u h := (s h).1
  v h := (t h).1
  p₁ := 0
  p₂ := 0

private lemma digitBounded_edgeCode {B d : ℕ} (hB : 1 ≤ B) (E : Finset (ButterflyEdge B d))
    (e : ButterflyEdge B d) : (edgeCode E e).DigitBounded B d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, by dsimp [edgeCode]; omega, by dsimp [edgeCode]; omega⟩
  · dsimp [edgeCode]
    split_ifs
    · exact (e.src h).2
    · omega
  · dsimp [edgeCode]
    split_ifs
    · exact (e.dst h).2
    · omega

private lemma digitBounded_wildcardCodeNat {B d : ℕ} (hB : 1 ≤ B) (w : ButterflyWildcard B d) :
    (wildcardCodeNat w).DigitBounded B d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, w.1.2.2, w.2.2⟩
  · dsimp [wildcardCodeNat]
    split_ifs with hlt
    · exact (w.1.1.2 ⟨h, ne_of_lt hlt⟩).2
    · omega
  · dsimp [wildcardCodeNat]
    split_ifs with hgt
    · exact (w.1.1.2 ⟨h, ne_of_gt hgt⟩).2
    · omega

private lemma digitBounded_add_of_layer_eq {B d : ℕ} (_hB : 1 ≤ B)
    (E : Finset (ButterflyEdge B d)) (e : ButterflyEdge B d) (w : ButterflyWildcard B d)
    (hlay : w.1.1.1 = e.layer) :
    ((edgeCode E e).add (wildcardCodeNat w)).DigitBounded B d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_,
    by simp [ButterflyCodeVec.add, edgeCode, wildcardCodeNat],
    by simp [ButterflyCodeVec.add, edgeCode, wildcardCodeNat]⟩
  · dsimp [ButterflyCodeVec.add, edgeCode, wildcardCodeNat]
    by_cases hlt : h < w.1.1.1
    · have hnle : ¬ e.layer ≤ h := by rw [← hlay]; exact not_le.mpr hlt
      simp [hlt, hnle]
    · have hle : e.layer ≤ h := by rw [← hlay]; exact not_lt.mp hlt
      simp [hlt, hle]
  · dsimp [ButterflyCodeVec.add, edgeCode, wildcardCodeNat]
    by_cases hgt : w.1.1.1 < h
    · have hnle : ¬ h ≤ e.layer := by rw [← hlay]; exact not_le.mpr hgt
      simp [hgt, hnle]
    · have hle : h ≤ e.layer := by rw [← hlay]; exact not_lt.mp hgt
      simp [hgt, hle]

private lemma digitBounded_queryCodeNat {B d : ℕ} (hB : 1 ≤ B) (s t : Fin d → Fin B) :
    (queryCodeNat s t).DigitBounded B d :=
  ⟨fun h ↦ (s h).2, fun h ↦ (t h).2, by dsimp [queryCodeNat]; omega,
    by dsimp [queryCodeNat]; omega⟩

private lemma packButterflyVec_sum_eq_iff {B d : ℕ} (hB : 1 ≤ B)
    (E : Finset (ButterflyEdge B d)) (e : ButterflyEdge B d) (w : ButterflyWildcard B d)
    (s t : Fin d → Fin B) :
    packButterflyVec B (edgeCode E e) + packButterflyVec B (wildcardCodeNat w) =
        packButterflyVec B (queryCodeNat s t) ↔
      (edgeCode E e).add (wildcardCodeNat w) = queryCodeNat s t := by
  constructor
  · intro hsum
    let W := B ^ (2 * d + 2)
    have hlow₁ := lowButterflyVal_lt hB (digitBounded_edgeCode hB E e)
    have hlow₂ := lowButterflyVal_lt hB (digitBounded_wildcardCodeNat hB w)
    have hlow_z := lowButterflyVal_lt hB (digitBounded_queryCodeNat hB s t)
    have hflag_le : (edgeCode E e).flag ≤ 1 := by dsimp [edgeCode]; split_ifs <;> omega
    have hrem_lhs :
        lowButterflyVal B (edgeCode E e) + lowButterflyVal B (wildcardCodeNat w) +
          W * (edgeCode E e).flag < 3 * W := by
      have : W * (edgeCode E e).flag ≤ W * 1 := Nat.mul_le_mul_left W hflag_le
      omega
    have hrem_rhs : lowButterflyVal B (queryCodeNat s t) < 3 * W := by omega
    have hrew :
        (lowButterflyVal B (edgeCode E e) + lowButterflyVal B (wildcardCodeNat w) +
          W * (edgeCode E e).flag) +
          (3 * W) * ((edgeCode E e).top + (wildcardCodeNat w).top) =
        lowButterflyVal B (queryCodeNat s t) + (3 * W) * (queryCodeNat s t).top := by
      have hw_flag : (wildcardCodeNat w).flag = 0 := rfl
      have hz_flag : (queryCodeNat s t).flag = 0 := rfl
      dsimp only [packButterflyVec] at hsum
      rw [hw_flag, hz_flag] at hsum
      dsimp only [W]
      linarith
    obtain ⟨hrem_eq, htop_eq⟩ := eq_and_eq_of_add_mul_eq hrem_lhs hrem_rhs hrew
    have he_lt : e.layer.1 < d := e.layer.2
    have hw_lt : w.1.1.1 < d := w.1.1.1.2
    have hlay_val : w.1.1.1 = e.layer.1 := by
      dsimp [edgeCode, wildcardCodeNat, queryCodeNat] at htop_eq
      omega
    have hlay : w.1.1.1 = e.layer := Fin.ext hlay_val
    have hdb_add := digitBounded_add_of_layer_eq hB E e w hlay
    have hlow_add_lt : lowButterflyVal B ((edgeCode E e).add (wildcardCodeNat w)) < W :=
      lowButterflyVal_lt hB hdb_add
    rw [← lowButterflyVal_add] at hrem_eq
    have hrem_eq' :
        lowButterflyVal B ((edgeCode E e).add (wildcardCodeNat w)) + W * (edgeCode E e).flag =
          lowButterflyVal B (queryCodeNat s t) + W * 0 := by
      linarith
    obtain ⟨hlow_eq, hflag_eq⟩ := eq_and_eq_of_add_mul_eq hlow_add_lt hlow_z hrem_eq'
    exact eq_of_lowButterflyVal_eq hB hdb_add (digitBounded_queryCodeNat hB s t)
      htop_eq (by dsimp [ButterflyCodeVec.add, wildcardCodeNat, queryCodeNat]; omega) hlow_eq
  · intro hcode
    rw [← packButterflyVec_add, hcode]

private lemma exists_code_sum_eq_iff_reachability_eq_false {B d : ℕ} (hB : 1 ≤ B)
    (E : Finset (ButterflyEdge B d)) (s t : Fin d → Fin B) :
    (∃ (e : ButterflyEdge B d) (w : ButterflyWildcard B d),
      (edgeCode E e).add (wildcardCodeNat w) = queryCodeNat s t) ↔
      butterflyReachability B d E (s, t) = false := by
  rw [butterflyReachability_eq_false_iff]
  constructor
  · rintro ⟨e, w, hsum⟩
    have htop := congrArg ButterflyCodeVec.top hsum
    have hflag := congrArg ButterflyCodeVec.flag hsum
    have hu := congrArg ButterflyCodeVec.u hsum
    have hv := congrArg ButterflyCodeVec.v hsum
    dsimp [ButterflyCodeVec.add, edgeCode, wildcardCodeNat, queryCodeNat] at htop hflag hu hv
    have he_lt : e.layer.1 < d := e.layer.2
    have hw_lt : w.1.1.1 < d := w.1.1.1.2
    have hlay : w.1.1.1 = e.layer := Fin.ext (by omega)
    have he_notE : e ∉ E := fun heE ↦ by simp [heE] at hflag
    have he_path : e ∈ butterflyCanonicalPath s t := by
      rw [mem_butterflyCanonicalPath_iff]
      refine ⟨fun h hle ↦ Fin.ext ?_, fun h hle ↦ Fin.ext ?_⟩
      · have huh := congrFun hu h
        have hnlt : ¬ h < w.1.1.1 := by rw [hlay]; exact not_lt.mpr hle
        simpa [hle, hnlt] using huh
      · have hvh := congrFun hv h
        have hngt : ¬ w.1.1.1 < h := by rw [hlay]; exact not_lt.mpr hle
        simpa [hle, hngt] using hvh
    exact fun hsub ↦ he_notE (hsub he_path)
  · intro hnot_sub
    obtain ⟨e, he_path, he_notE⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨hsrc, hdst⟩ := mem_butterflyCanonicalPath_iff.mp he_path
    let sw : ButterflySwitch B d :=
      ⟨e.layer, fun ⟨h, _⟩ ↦ if h < e.layer then s h else t h⟩
    let w : ButterflyWildcard B d := ((sw, ⟨0, hB⟩), ⟨0, hB⟩)
    refine ⟨e, w, ?_⟩
    have he_lt : e.layer.1 < d := e.layer.2
    refine ButterflyCodeVec.ext ?_ ?_ (funext fun h ↦ ?_) (funext fun h ↦ ?_) rfl rfl
    · dsimp [ButterflyCodeVec.add, edgeCode, wildcardCodeNat, queryCodeNat, w, sw]; omega
    · simp [ButterflyCodeVec.add, edgeCode, wildcardCodeNat, queryCodeNat, he_notE]
    · dsimp [ButterflyCodeVec.add, edgeCode, wildcardCodeNat, queryCodeNat, w, sw]
      by_cases hlt : h < e.layer
      · simp [hlt, not_le.mpr hlt]
      · have hle : e.layer ≤ h := not_lt.mp hlt
        simp [hlt, hle, hsrc h hle]
    · dsimp [ButterflyCodeVec.add, edgeCode, wildcardCodeNat, queryCodeNat, w, sw]
      by_cases hgt : e.layer < h
      · simp [hgt, not_le.mpr hgt, fun hlt : h < e.layer ↦ lt_asymm hgt hlt]
      · have hle : h ≤ e.layer := not_lt.mp hgt
        simp [hgt, hle, hdst h hle]

/-- **Single-Query Cyclic-Group Butterfly Reduction (`butterfly.tex:62-100`)**: whenever `1 ≤ B`,
`1 ≤ d`, `d * B ^ (d + 1) ≤ n`, and `12 * d * B ^ (2 * d + 2) + 2 * n ≤ m`, any adaptive `(S, w)`
scheme solving `threeSumIndexing (ZMod m) n` within `T` probes pulls back to an adaptive `(S, w)`
scheme solving `butterflyReachability B d` within `T` probes. -/
theorem exists_butterfly_scheme_of_zmod_threeSum {B d n m S w T : ℕ}
    (hB : 1 ≤ B) (hd : 1 ≤ d)
    (hn : d * B ^ (d + 1) ≤ n)
    (hm : 12 * d * B ^ (2 * d + 2) + 2 * n ≤ m)
    {D : StaticScheme (ThreeSumInput (ZMod m) n) (ZMod m) Bool S w}
    (hSolves : D.Solves (threeSumIndexing (ZMod m) n))
    (hProbes : D.WithinProbes T) :
    ∃ D' : StaticScheme (Finset (ButterflyEdge B d))
        ((Fin d → Fin B) × (Fin d → Fin B)) Bool S w,
      D'.Solves (butterflyReachability B d) ∧ D'.WithinProbes T := by
  let M : ℕ := 3 * d * B ^ (2 * d + 2)
  have h4M : 4 * M + 2 * n ≤ m := by dsimp [M]; linarith
  let mkA₁ : Finset (ButterflyEdge B d) → Finset ℕ := fun E ↦
    (Finset.univ : Finset (ButterflyEdge B d)).image fun e ↦ packButterflyVec B (edgeCode E e)
  let A₂ : Finset ℕ :=
    (Finset.univ : Finset (ButterflyWildcard B d)).image fun w ↦
      packButterflyVec B (wildcardCodeNat w)
  have hA₁_lt : ∀ E, ∀ a ∈ mkA₁ E, a < M := by
    intro E a ha
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
    exact packButterflyVec_lt hB hd (digitBounded_edgeCode hB E e)
      (by dsimp [edgeCode]; split_ifs <;> omega) e.layer.2
  have hA₂_lt : ∀ a ∈ A₂, a < M := by
    intro a ha
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
    exact packButterflyVec_lt hB hd (digitBounded_wildcardCodeNat hB w)
      (by dsimp [wildcardCodeNat]; omega) (by dsimp [wildcardCodeNat]; omega)
  have hA₁_card : ∀ E, (mkA₁ E).card ≤ n := fun E ↦
    Finset.card_image_le.trans (by rw [Finset.card_univ, card_butterflyEdge]; exact hn)
  have hA₂_card : A₂.card ≤ n :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, card_butterflyWildcard]; exact hn)
  let fIn : Finset (ButterflyEdge B d) → ThreeSumInput (ZMod m) n := fun E ↦
    padZModThreeSumInput (mkA₁ E) A₂ (hA₁_lt E) hA₂_lt (hA₁_card E) hA₂_card h4M
  let qNat : ((Fin d → Fin B) × (Fin d → Fin B)) → ℕ := fun q ↦
    packButterflyVec B (queryCodeNat q.1 q.2)
  have hq_lt : ∀ q : (Fin d → Fin B) × (Fin d → Fin B), qNat q < 2 * M := fun q ↦
    (packButterflyVec_lt hB hd (digitBounded_queryCodeNat hB q.1 q.2)
      (by dsimp [queryCodeNat]; omega) (by dsimp [queryCodeNat]; omega)).trans_le (by omega)
  let fQ : ((Fin d → Fin B) × (Fin d → Fin B)) → ZMod m := fun q ↦ (qNat q : ZMod m)
  refine ⟨D.pullback fIn fQ (fun _ b ↦ !b), ?_, D.withinProbes_pullback fIn fQ _ hProbes⟩
  refine D.solves_pullback (fun E ⟨s, t⟩ ↦ ?_) hSolves
  dsimp only [fIn, fQ]
  rw [threeSumIndexing_padZModThreeSumInput (mkA₁ E) A₂ (hA₁_lt E) hA₂_lt
    (hA₁_card E) hA₂_card h4M (hq_lt (s, t))]
  suffices hiff :
      (∃ a₁ ∈ mkA₁ E, ∃ a₂ ∈ A₂, a₁ + a₂ = qNat (s, t)) ↔
        butterflyReachability B d E (s, t) = false by
    cases hr : butterflyReachability B d E (s, t)
    · simp [hiff.mpr hr]
    · have hnot : ¬ (∃ a₁ ∈ mkA₁ E, ∃ a₂ ∈ A₂, a₁ + a₂ = qNat (s, t)) := by
        simpa [hr] using hiff.not
      simp [hnot]
  rw [← exists_code_sum_eq_iff_reachability_eq_false hB E s t]
  constructor
  · rintro ⟨a₁, ha₁, a₂, ha₂, hsum⟩
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha₂
    exact ⟨e, w, (packButterflyVec_sum_eq_iff hB E e w s t).mp hsum⟩
  · rintro ⟨e, w, hcode⟩
    exact ⟨packButterflyVec B (edgeCode E e), Finset.mem_image_of_mem _ (Finset.mem_univ e),
      packButterflyVec B (wildcardCodeNat w), Finset.mem_image_of_mem _ (Finset.mem_univ w),
      (packButterflyVec_sum_eq_iff hB E e w s t).mpr hcode⟩

/-! #### Bitwise XOR Butterfly Encoding (`butterfly.tex:101-103`) -/

private abbrev ButterflyBitIdx (r b d : ℕ) : Type :=
  Fin r ⊕ Unit ⊕ (Fin d × Fin b) ⊕ (Fin d × Fin b) ⊕ Fin b ⊕ Fin b

private lemma card_butterflyBitIdx (r b d : ℕ) :
    Fintype.card (ButterflyBitIdx r b d) = r + 1 + (2 * d + 2) * b := by
  simp only [ButterflyBitIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_prod]
  ring

private def bitZMod2 (x j : ℕ) : ZMod 2 :=
  if x.testBit j then 1 else 0

@[simp]
private lemma bitZMod2_zero (j : ℕ) : bitZMod2 0 j = 0 := by
  simp [bitZMod2]

private lemma eq_of_bitZMod2_eq {m x y : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (h : ∀ j : Fin m, bitZMod2 x j.1 = bitZMod2 y j.1) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · have hcoord := h ⟨j, hj⟩
    dsimp [bitZMod2] at hcoord
    cases hx_j : x.testBit j <;> cases hy_j : y.testBit j <;> simp_all
  · have hge : m ≤ j := Nat.le_of_not_lt hj
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) hge)),
      Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by norm_num) hge))]

private lemma zmod2_add_eq_zero_iff (u v : ZMod 2) : u + v = 0 ↔ u = v := by
  revert u v; decide

private def wildcardCodeXor {b d : ℕ} (w : ButterflyWildcard (2 ^ b) d) : ButterflyCodeVec d where
  top := w.1.1.1
  flag := 0
  u h := if hlt : h < w.1.1.1 then (w.1.1.2 ⟨h, ne_of_lt hlt⟩).1 else 0
  v h := if hgt : w.1.1.1 < h then (w.1.1.2 ⟨h, ne_of_gt hgt⟩).1 else 0
  p₁ := w.1.2.1
  p₂ := w.2.1

private def queryCodeXor {b d : ℕ} (s t : Fin d → Fin (2 ^ b)) : ButterflyCodeVec d where
  top := 0
  flag := 0
  u h := (s h).1
  v h := (t h).1
  p₁ := 0
  p₂ := 0

private def encodeXorRaw {r b d : ℕ} (c : ButterflyCodeVec d) :
    ButterflyBitIdx r b d → ZMod 2
  | .inl j => bitZMod2 c.top j.1
  | .inr (.inl ()) => if c.flag = 1 then 1 else 0
  | .inr (.inr (.inl (h, j))) => bitZMod2 (c.u h) j.1
  | .inr (.inr (.inr (.inl (h, j)))) => bitZMod2 (c.v h) j.1
  | .inr (.inr (.inr (.inr (.inl j)))) => bitZMod2 c.p₁ j.1
  | .inr (.inr (.inr (.inr (.inr j)))) => bitZMod2 c.p₂ j.1

private lemma exists_xor_sum_eq_iff_reachability_eq_false {b d : ℕ}
    (E : Finset (ButterflyEdge (2 ^ b) d)) (s t : Fin d → Fin (2 ^ b)) :
    (∃ (e : ButterflyEdge (2 ^ b) d) (w : ButterflyWildcard (2 ^ b) d),
      encodeXorRaw (r := Nat.clog 2 d) (b := b) (edgeCode E e) +
        encodeXorRaw (r := Nat.clog 2 d) (b := b) (wildcardCodeXor w) =
        encodeXorRaw (r := Nat.clog 2 d) (b := b) (queryCodeXor s t)) ↔
      butterflyReachability (2 ^ b) d E (s, t) = false := by
  let r := Nat.clog 2 d
  have hd_le_pow : d ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) d
  rw [butterflyReachability_eq_false_iff]
  constructor
  · rintro ⟨e, w, hsum⟩
    have hlay_eq : e.layer = w.1.1.1 := by
      refine Fin.ext (eq_of_bitZMod2_eq (e.layer.2.trans_le hd_le_pow)
        (w.1.1.1.2.trans_le hd_le_pow) fun j ↦ ?_)
      have hj := congrFun hsum (.inl j)
      simpa [encodeXorRaw, edgeCode, wildcardCodeXor, queryCodeXor, zmod2_add_eq_zero_iff] using hj
    have he_notE : e ∉ E := by
      intro heE
      have hf := congrFun hsum (.inr (.inl ()))
      simp [encodeXorRaw, edgeCode, wildcardCodeXor, queryCodeXor, heE] at hf
    have he_path : e ∈ butterflyCanonicalPath s t := by
      rw [mem_butterflyCanonicalPath_iff]
      refine ⟨fun h hle ↦ Fin.ext ?_, fun h hle ↦ Fin.ext ?_⟩
      · refine eq_of_bitZMod2_eq (e.src h).2 (s h).2 fun j ↦ ?_
        have hj := congrFun hsum (.inr (.inr (.inl (h, j))))
        have hnlt : ¬ h < w.1.1.1 := by rw [← hlay_eq]; exact not_lt.mpr hle
        simpa [encodeXorRaw, edgeCode, wildcardCodeXor, queryCodeXor, hle, hnlt] using hj
      · refine eq_of_bitZMod2_eq (e.dst h).2 (t h).2 fun j ↦ ?_
        have hj := congrFun hsum (.inr (.inr (.inr (.inl (h, j)))))
        have hngt : ¬ w.1.1.1 < h := by rw [← hlay_eq]; exact not_lt.mpr hle
        simpa [encodeXorRaw, edgeCode, wildcardCodeXor, queryCodeXor, hle, hngt] using hj
    exact fun hsub ↦ he_notE (hsub he_path)
  · intro hnot_sub
    obtain ⟨e, he_path, he_notE⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨hsrc, hdst⟩ := mem_butterflyCanonicalPath_iff.mp he_path
    have hB : 0 < 2 ^ b := Nat.two_pow_pos b
    let sw : ButterflySwitch (2 ^ b) d :=
      ⟨e.layer, fun ⟨h, _⟩ ↦ if h < e.layer then s h else t h⟩
    let w : ButterflyWildcard (2 ^ b) d := ((sw, ⟨0, hB⟩), ⟨0, hB⟩)
    refine ⟨e, w, funext fun idx ↦ ?_⟩
    rcases idx with j | ⟨⟨⟩⟩ | ⟨h, j⟩ | ⟨h, j⟩ | j | j
    · simp [encodeXorRaw, edgeCode, wildcardCodeXor, queryCodeXor, w, sw, zmod2_add_eq_zero_iff]
    · simp [encodeXorRaw, edgeCode, wildcardCodeXor, queryCodeXor, he_notE]
    · dsimp [encodeXorRaw, edgeCode, wildcardCodeXor, queryCodeXor, w, sw]
      by_cases hlt : h < e.layer
      · simp [hlt, not_le.mpr hlt]
      · have hle : e.layer ≤ h := not_lt.mp hlt
        simp [hlt, hle, hsrc h hle]
    · dsimp [encodeXorRaw, edgeCode, wildcardCodeXor, queryCodeXor, w, sw]
      by_cases hgt : e.layer < h
      · simp [hgt, not_le.mpr hgt, fun hlt : h < e.layer ↦ lt_asymm hgt hlt]
      · have hle : h ≤ e.layer := not_lt.mp hgt
        simp [hgt, hle, hdst h hle]
    · simp [encodeXorRaw, edgeCode, wildcardCodeXor, queryCodeXor, w]
    · simp [encodeXorRaw, edgeCode, wildcardCodeXor, queryCodeXor, w]

/-- **Single-Query XOR-Group Butterfly Reduction (`butterfly.tex:101-103`)**: whenever
`d * (2 ^ b) ^ (d + 1) ≤ n`, `Nat.clog 2 d + 3 + (2 * d + 2) * b ≤ L`, and `n ≤ 2 ^ (L - 2)`,
any adaptive `(S, w)`-scheme solving `threeSumIndexing (Fin L → ZMod 2) n` within `T` probes pulls
back to an adaptive `(S, w)`-scheme solving `butterflyReachability (2 ^ b) d` within `T` probes. -/
theorem exists_butterfly_scheme_of_xor_threeSum {b d n L S w T : ℕ}
    (hn : d * (2 ^ b) ^ (d + 1) ≤ n)
    (hL : Nat.clog 2 d + 3 + (2 * d + 2) * b ≤ L)
    (hn_pow : n ≤ 2 ^ (L - 2))
    {D : StaticScheme (ThreeSumInput (Fin L → ZMod 2) n) (Fin L → ZMod 2) Bool S w}
    (hSolves : D.Solves (threeSumIndexing (Fin L → ZMod 2) n))
    (hProbes : D.WithinProbes T) :
    ∃ D' : StaticScheme (Finset (ButterflyEdge (2 ^ b) d))
        ((Fin d → Fin (2 ^ b)) × (Fin d → Fin (2 ^ b))) Bool S w,
      D'.Solves (butterflyReachability (2 ^ b) d) ∧ D'.WithinProbes T := by
  let r := Nat.clog 2 d
  let L₀ := r + 1 + (2 * d + 2) * b
  have hL₀ : L₀ + 2 ≤ L := by dsimp [L₀, r]; omega
  let eqv : ButterflyBitIdx r b d ≃ Fin L₀ :=
    (Fintype.equivFin (ButterflyBitIdx r b d)).trans (finCongr (card_butterflyBitIdx r b d))
  let toVec : (ButterflyBitIdx r b d → ZMod 2) → (Fin L₀ → ZMod 2) :=
    fun f i ↦ f (eqv.symm i)
  have htoVec_add : ∀ f g, toVec (f + g) = toVec f + toVec g := fun _ _ ↦ rfl
  have htoVec_inj : Function.Injective toVec := fun f g hfg ↦
    funext fun idx ↦ by simpa [toVec] using congrFun hfg (eqv idx)
  let mkA₁ : Finset (ButterflyEdge (2 ^ b) d) → Finset (Fin L₀ → ZMod 2) := fun E ↦
    (Finset.univ : Finset (ButterflyEdge (2 ^ b) d)).image fun e ↦
      toVec (encodeXorRaw (edgeCode E e))
  let A₂ : Finset (Fin L₀ → ZMod 2) :=
    (Finset.univ : Finset (ButterflyWildcard (2 ^ b) d)).image fun w ↦
      toVec (encodeXorRaw (wildcardCodeXor w))
  have hA₁_card : ∀ E, (mkA₁ E).card ≤ n := fun E ↦
    Finset.card_image_le.trans (by rw [Finset.card_univ, card_butterflyEdge]; exact hn)
  have hA₂_card : A₂.card ≤ n :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, card_butterflyWildcard]; exact hn)
  let fIn : Finset (ButterflyEdge (2 ^ b) d) → ThreeSumInput (Fin L → ZMod 2) n := fun E ↦
    padXorThreeSumInput (mkA₁ E) A₂ (hA₁_card E) hA₂_card hL₀ hn_pow
  let fQ : ((Fin d → Fin (2 ^ b)) × (Fin d → Fin (2 ^ b))) → (Fin L → ZMod 2) := fun q ↦
    embedXor L (toVec (encodeXorRaw (queryCodeXor q.1 q.2)))
  refine ⟨D.pullback fIn fQ (fun _ out ↦ !out), ?_, D.withinProbes_pullback fIn fQ _ hProbes⟩
  refine D.solves_pullback (fun E ⟨s, t⟩ ↦ ?_) hSolves
  dsimp only [fIn, fQ]
  rw [threeSumIndexing_padXorThreeSumInput (mkA₁ E) A₂ (hA₁_card E) hA₂_card hL₀ hn_pow]
  suffices hiff :
      (∃ a₁ ∈ mkA₁ E, ∃ a₂ ∈ A₂,
        a₁ + a₂ = toVec (encodeXorRaw (queryCodeXor s t))) ↔
        butterflyReachability (2 ^ b) d E (s, t) = false by
    cases hr : butterflyReachability (2 ^ b) d E (s, t)
    · simp [hiff.mpr hr]
    · have hnot : ¬ (∃ a₁ ∈ mkA₁ E, ∃ a₂ ∈ A₂,
          a₁ + a₂ = toVec (encodeXorRaw (queryCodeXor s t))) := by
        simpa [hr] using hiff.not
      simp [hnot]
  rw [← exists_xor_sum_eq_iff_reachability_eq_false E s t]
  constructor
  · rintro ⟨a₁, ha₁, a₂, ha₂, hsum⟩
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha₂
    rw [← htoVec_add] at hsum
    exact ⟨e, w, htoVec_inj hsum⟩
  · rintro ⟨e, w, hcode⟩
    refine ⟨toVec (encodeXorRaw (edgeCode E e)),
      Finset.mem_image_of_mem _ (Finset.mem_univ e),
      toVec (encodeXorRaw (wildcardCodeXor w)),
      Finset.mem_image_of_mem _ (Finset.mem_univ w), ?_⟩
    rw [← htoVec_add, hcode]

end FiveBlockEncoding

/-! ### 2. Master Parameter Selection and Theorem 2 (, `intro.tex:48-51`) -/

section MainTheorem

private lemma exists_maximal_depth {B M_cap : ℕ} (hB : 4096 ≤ B)
    (h1 : 64 * 1 ^ 2 * B ^ 4 ≤ M_cap) :
    ∃ d : ℕ, 1 ≤ d ∧
      64 * d ^ 2 * B ^ (2 * d + 2) ≤ M_cap ∧
      M_cap < 64 * (d + 1) ^ 2 * B ^ (2 * (d + 1) + 2) := by
  let P : ℕ → Prop := fun k ↦ M_cap < 64 * (k + 1) ^ 2 * B ^ (2 * (k + 1) + 2)
  have hex : ∃ k : ℕ, P k := by
    refine ⟨M_cap, ?_⟩
    dsimp [P]
    have hpow : M_cap + 1 ≤ B ^ (2 * (M_cap + 1) + 2) := by
      calc
        M_cap + 1 ≤ 2 ^ (M_cap + 1) := Nat.lt_two_pow_self.le
        _ ≤ B ^ (M_cap + 1) := Nat.pow_le_pow_left (by omega : 2 ≤ B) _
        _ ≤ B ^ (2 * (M_cap + 1) + 2) := Nat.pow_le_pow_right (by omega : 0 < B) (by omega)
    have hpos : 0 < 64 * (M_cap + 1) ^ 2 := by positivity
    calc
      M_cap < M_cap + 1 := Nat.lt_succ_self M_cap
      _ ≤ B ^ (2 * (M_cap + 1) + 2) := hpow
      _ ≤ 64 * (M_cap + 1) ^ 2 * B ^ (2 * (M_cap + 1) + 2) := Nat.le_mul_of_pos_left _ hpos
  classical
  let d := Nat.find hex
  have hd_spec : P d := Nat.find_spec hex
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq0 : d = 0 := by omega
    have hp0 : P 0 := hd_eq0 ▸ hd_spec
    dsimp [P] at hp0
    omega
  have hd_prev : ¬ P (d - 1) := Nat.find_min hex (by omega)
  dsimp [P] at hd_prev hd_spec
  rw [show d - 1 + 1 = d by omega] at hd_prev
  exact ⟨d, hd_pos, not_lt.mp hd_prev, hd_spec⟩

private lemma two_mul_le_pow_self : ∀ d : ℕ, 1 ≤ d → 2 * d ≤ 4096 ^ d
  | 0, hd => by omega
  | 1, _ => by norm_num
  | d + 2, _ => by
    have ih := two_mul_le_pow_self (d + 1) (by omega)
    calc
      2 * (d + 2) ≤ 2 * (2 * (d + 1)) := by omega
      _ ≤ 4096 * 4096 ^ (d + 1) := Nat.mul_le_mul (by norm_num) ih
      _ = 4096 ^ (d + 2) := by ring

private theorem butterfly_core_lower_bound {c₁ c_w : ℝ} (hc₁ : 0 < c₁) (hcw : 0 < c_w) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n S w T : ℕ},
      N₀ ≤ n → n ≤ S → c_w * Real.logb 2 (n : ℝ) ≤ (w : ℝ) →
      1 ≤ T →
      (∀ {b d : ℕ}, 12 ≤ b → 1 ≤ d →
        64 * (d : ℝ) ^ 2 * ((2 ^ b : ℕ) : ℝ) ^ (2 * d + 2) ≤ min c₁ 1 / 2 * (n : ℝ) ^ 2 →
        ∃ D' : StaticScheme (Finset (ButterflyEdge (2 ^ b) d))
            ((Fin d → Fin (2 ^ b)) × (Fin d → Fin (2 ^ b))) Bool S w,
          D'.Solves (butterflyReachability (2 ^ b) d) ∧ D'.WithinProbes T) →
      c * (Real.logb 2 (n : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ≤ (T : ℝ) := by
  let c₀ : ℝ := min c₁ 1 / 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le_half : c₀ ≤ 1 / 2 := by
    dsimp [c₀]; linarith [min_le_right c₁ 1]
  let K₀ : ℝ := 32 / (c_w * Real.sqrt c₀)
  have hK₀_pos : 0 < K₀ := by positivity
  let α : ℝ := 3 + Real.logb 2 (K₀ + 2)
  have hα_pos : 0 < α := by
    have hlog_nn : 0 ≤ Real.logb 2 (K₀ + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    dsimp [α]; linarith
  let c_bf : ℝ := min 1 (1 / (8 * (1 + α)))
  have hc_bf_pos : 0 < c_bf := by positivity
  let c_out : ℝ := min (1 / 64) (c_bf / 120)
  have hc_out_pos : 0 < c_out := by positivity
  let N₀ : ℕ := max 64 (max (Nat.ceil (64 / c₀) + 2) (2 ^ (Nat.ceil (2 / c_w) + 2)))
  refine ⟨c_out, hc_out_pos, N₀, ?_⟩
  intro n S w T hn hS hw hT1 hPullback
  have hn64 : 64 ≤ n := (le_max_left 64 _).trans hn
  have hn_c₀ : 64 / c₀ < (n : ℝ) := by
    have h1 : Nat.ceil (64 / c₀) + 2 ≤ n :=
      (le_max_left _ _).trans ((le_max_right 64 _).trans hn)
    have h2 : 64 / c₀ ≤ (Nat.ceil (64 / c₀) : ℝ) := Nat.le_ceil (64 / c₀)
    have h3 : (Nat.ceil (64 / c₀) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hw_ge2 : 2 ≤ w := by
    have hpow : 2 ^ (Nat.ceil (2 / c_w) + 2) ≤ n :=
      (le_max_right _ _).trans ((le_max_right 64 _).trans hn)
    have hlog_ge : (Nat.ceil (2 / c_w) + 2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        (by exact_mod_cast hpow : ((2 : ℝ) ^ (Nat.ceil (2 / c_w) + 2)) ≤ (n : ℝ))
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add,
        Nat.cast_ofNat] at hle
    have hcw_mul : 2 ≤ c_w * Real.logb 2 (n : ℝ) := by
      have h2le : 2 ≤ (Nat.ceil (2 / c_w) : ℝ) * c_w :=
        (div_le_iff₀ hcw).mp (Nat.le_ceil (2 / c_w))
      nlinarith
    exact_mod_cast hcw_mul.trans hw
  let ratio : ℝ := ((S : ℝ) * (w : ℝ)) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hratio_ge2 : (2 : ℝ) ≤ ratio := by
    dsimp [ratio]
    rw [le_div_iff₀ hn_pos]
    have hSR : (n : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hwR : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge2
    nlinarith
  have hlog_ratio_ge1 : (1 : ℝ) ≤ Real.logb 2 ratio := by
    have h1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    rw [h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hratio_ge2
  let raw : ℕ := (16 * S * w ^ 2) / n + 1
  let b : ℕ := max 12 (Nat.clog 2 raw)
  let B : ℕ := 2 ^ b
  have hb12 : 12 ≤ b := le_max_left 12 _
  have hB4096 : 4096 ≤ B := by
    dsimp [B]
    calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb12
  have hB_gt_16Sw2 : 16 * (S : ℝ) * (w : ℝ) ^ 2 / (n : ℝ) ≤ (B : ℝ) := by
    have hdiv_lt : 16 * S * w ^ 2 < n * raw := by
      dsimp [raw]
      have := Nat.lt_mul_div_succ (16 * S * w ^ 2) (by omega : 0 < n)
      linarith
    have hraw_le_B : raw ≤ B := by
      dsimp [B]
      exact (Nat.le_pow_clog (by norm_num) raw).trans
        (Nat.pow_le_pow_right (by norm_num) (le_max_right 12 _))
    rw [div_le_iff₀ hn_pos]
    exact_mod_cast (by nlinarith : 16 * S * w ^ 2 ≤ B * n)
  have hB_ge_16w2 : 16 * (w : ℝ) ^ 2 ≤ (B : ℝ) := by
    have hSn : (1 : ℝ) ≤ (S : ℝ) / (n : ℝ) := (one_le_div hn_pos).mpr (by exact_mod_cast hS)
    have hmul : 16 * (w : ℝ) ^ 2 ≤ 16 * (S : ℝ) * (w : ℝ) ^ 2 / (n : ℝ) := by
      rw [show 16 * (S : ℝ) * (w : ℝ) ^ 2 / (n : ℝ) =
        ((S : ℝ) / (n : ℝ)) * (16 * (w : ℝ) ^ 2) by ring]
      nlinarith [sq_nonneg (w : ℝ)]
    exact hmul.trans hB_gt_16Sw2
  have hB_le_ratio12 : (B : ℝ) ≤ ratio ^ 12 := by
    by_cases hb_eq : b = 12
    · dsimp [B]; rw [hb_eq]
      calc ((2 ^ 12 : ℕ) : ℝ) = (2 : ℝ) ^ 12 := by norm_num
        _ ≤ ratio ^ 12 := pow_le_pow_left₀ (by norm_num) hratio_ge2 12
    · have hb_clog : b = Nat.clog 2 raw := by
        dsimp [b] at hb_eq ⊢
        exact max_eq_right (not_le.mp fun hle ↦ hb_eq (max_eq_left hle)).le
      have hw2_ge4 : 4 ≤ w ^ 2 := by nlinarith only [hw_ge2]
      have hdiv_ge1 : 1 ≤ (16 * S * w ^ 2) / n :=
        (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by nlinarith only [hS, hw2_ge4])
      have hraw_ge2 : 2 ≤ raw := by dsimp [raw]; omega
      have hB_le_2raw : B ≤ 2 * raw := by
        dsimp [B]; rw [hb_clog]
        have hcpos : 1 ≤ Nat.clog 2 raw := Nat.clog_pos (by norm_num) (by omega)
        have hlt : 2 ^ (Nat.clog 2 raw - 1) < raw := Nat.pow_pred_clog_lt_self 2 (by omega)
        have heq : 2 ^ Nat.clog 2 raw = 2 * 2 ^ (Nat.clog 2 raw - 1) := by
          conv_lhs => rw [show Nat.clog 2 raw = (Nat.clog 2 raw - 1) + 1 by omega, pow_succ']
        omega
      have hraw_R : (raw : ℝ) ≤ 16 * ratio ^ 2 + 1 := by
        have hdiv_le : ((16 * S * w ^ 2 / n : ℕ) : ℝ) ≤ 16 * (S : ℝ) * (w : ℝ) ^ 2 / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]
          exact_mod_cast Nat.div_mul_le_self (16 * S * w ^ 2) n
        have hSw2_le : (S : ℝ) * (w : ℝ) ^ 2 / (n : ℝ) ≤ ratio ^ 2 := by
          dsimp [ratio]
          have hSn : (1 : ℝ) ≤ (S : ℝ) / (n : ℝ) :=
            (one_le_div hn_pos).mpr (by exact_mod_cast hS)
          calc
            (S : ℝ) * (w : ℝ) ^ 2 / (n : ℝ)
              = ((S : ℝ) / (n : ℝ)) * (w : ℝ) ^ 2 := by ring
            _ ≤ ((S : ℝ) / (n : ℝ)) ^ 2 * (w : ℝ) ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                nlinarith only [hSn]
            _ = (((S : ℝ) * (w : ℝ)) / (n : ℝ)) ^ 2 := by ring
        have h16_eq : 16 * (S : ℝ) * (w : ℝ) ^ 2 / (n : ℝ) =
            16 * ((S : ℝ) * (w : ℝ) ^ 2 / (n : ℝ)) := by ring
        dsimp [raw]; push_cast; linarith only [hdiv_le, hSw2_le, h16_eq]
      calc
        (B : ℝ) ≤ 2 * (raw : ℝ) := by exact_mod_cast hB_le_2raw
        _ ≤ 32 * ratio ^ 2 + 2 := by linarith
        _ ≤ 34 * ratio ^ 2 := by nlinarith
        _ ≤ 2 ^ 6 * ratio ^ 2 := by nlinarith
        _ ≤ ratio ^ 6 * ratio ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hratio_ge2 6) (by positivity)
        _ = ratio ^ 8 := by ring
        _ ≤ ratio ^ 12 := pow_le_pow_right₀ (by linarith) (by omega)
  have hlogB_le : Real.logb 2 (B : ℝ) ≤ 12 * Real.logb 2 ratio := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hB_le_ratio12
    rwa [Real.logb_pow, Nat.cast_ofNat] at hle
  let M_cap : ℕ := Nat.floor (c₀ * (n : ℝ) ^ 2)
  have hn1_R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hc₀_n2_ge64n : 64 * (n : ℝ) ≤ c₀ * (n : ℝ) ^ 2 := by
    have h64 : 64 < (n : ℝ) * c₀ := (div_lt_iff₀ hc₀_pos).mp hn_c₀
    nlinarith only [h64, hn1_R]
  have hM_cap_ge : c₀ * (n : ℝ) ^ 2 - 1 ≤ (M_cap : ℝ) :=
    (Nat.sub_one_lt_floor (c₀ * (n : ℝ) ^ 2)).le
  have hM_cap_le : (M_cap : ℝ) ≤ c₀ * (n : ℝ) ^ 2 :=
    Nat.floor_le (by positivity)
  have hPullbackB : ∀ {d : ℕ}, 1 ≤ d →
      64 * (d : ℝ) ^ 2 * (B : ℝ) ^ (2 * d + 2) ≤ c₀ * (n : ℝ) ^ 2 →
      ∃ D' : StaticScheme (Finset (ButterflyEdge B d))
          ((Fin d → Fin B) × (Fin d → Fin B)) Bool S w,
        D'.Solves (butterflyReachability B d) ∧ D'.WithinProbes T :=
    fun hd1 hle ↦ hPullback hb12 hd1 hle
  revert hB4096 hB_gt_16Sw2 hB_ge_16w2 hB_le_ratio12 hlogB_le hPullbackB
  generalize B = B_val
  intro hB4096 hB_gt_16Sw2 hB_ge_16w2 hB_le_ratio12 hlogB_le hPullbackB
  revert hM_cap_ge hM_cap_le
  generalize M_cap = M_val
  intro hM_cap_ge hM_cap_le
  clear hn hPullback B hb12 b raw M_cap N₀
  by_cases hsmall : 64 * 1 ^ 2 * B_val ^ 4 ≤ M_val
  · -- Case A (`64 * B_val ^ 4 ≤ M_val`): select maximal `d ≥ 1` and invoke Lemma 1.
    obtain ⟨d, hd1, hd_le, hd_gt⟩ := exists_maximal_depth hB4096 hsmall
    have hd_le_real :
        64 * (d : ℝ) ^ 2 * (B_val : ℝ) ^ (2 * d + 2) ≤ c₀ * (n : ℝ) ^ 2 := by
      have hcast : ((64 * d ^ 2 * B_val ^ (2 * d + 2) : ℕ) : ℝ) ≤ (M_val : ℝ) := by
        exact_mod_cast hd_le
      have hcast' : 64 * (d : ℝ) ^ 2 * (B_val : ℝ) ^ (2 * d + 2) ≤ (M_val : ℝ) := by
        simpa using hcast
      exact hcast'.trans hM_cap_le
    obtain ⟨D', hD'_solves, hD'_probes⟩ := hPullbackB hd1 hd_le_real
    have hd1_le_Bd : 2 * d ≤ B_val ^ d :=
      (two_mul_le_pow_self d hd1).trans (Nat.pow_le_pow_left hB4096 d)
    have hrhs_pow : 64 * (d + 1) ^ 2 * B_val ^ (2 * (d + 1) + 2) ≤ B_val ^ (9 * d) := by
      have hd1_le : d + 1 ≤ 2 * d := by omega
      have hsq : (d + 1) ^ 2 ≤ (B_val ^ d) ^ 2 := Nat.pow_le_pow_left (hd1_le.trans hd1_le_Bd) 2
      calc
        64 * (d + 1) ^ 2 * B_val ^ (2 * (d + 1) + 2)
          ≤ B_val * (B_val ^ d) ^ 2 * B_val ^ (2 * d + 4) := by
              rw [show 2 * (d + 1) + 2 = 2 * d + 4 by omega]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 64 ≤ B_val) hsq)
        _ = B_val ^ (4 * d + 5) := by
              rw [← pow_mul]
              calc
                B_val * B_val ^ (d * 2) * B_val ^ (2 * d + 4)
                  = B_val ^ 1 * B_val ^ (2 * d) * B_val ^ (2 * d + 4) := by
                      rw [pow_one, mul_comm d 2]
                _ = B_val ^ (1 + 2 * d + (2 * d + 4)) := by rw [← pow_add, ← pow_add]
                _ = B_val ^ (4 * d + 5) := by congr 1; omega
        _ ≤ B_val ^ (9 * d) := Nat.pow_le_pow_right (by omega) (by omega)
    have hn_le_B9d : (n : ℝ) ≤ (B_val : ℝ) ^ (9 * d) := by
      have hn_le_M : (n : ℝ) ≤ (M_val : ℝ) := by linarith only [hc₀_n2_ge64n, hM_cap_ge, hn1_R]
      have hgt_R : (M_val : ℝ) ≤ ((B_val ^ (9 * d) : ℕ) : ℝ) := by
        exact_mod_cast hd_gt.le.trans hrhs_pow
      exact (hn_le_M.trans hgt_R).trans_eq (by push_cast; rfl)
    have hlog_n_le_9d : Real.logb 2 (n : ℝ) ≤ (9 * d : ℝ) * Real.logb 2 (B_val : ℝ) := by
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos hn_le_B9d
      rwa [Real.logb_pow, Nat.cast_mul, Nat.cast_ofNat] at hle
    have hd_le_logn : (d : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h2d_le_n : (2 : ℝ) ^ d ≤ (n : ℝ) := by
        have hBd : (2 ^ d) ^ 2 ≤ n ^ 2 := by
          have h1 : (2 ^ d) ^ 2 ≤ B_val ^ (2 * d + 2) := by
            calc
              (2 ^ d) ^ 2 = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
              _ ≤ B_val ^ (2 * d) := Nat.pow_le_pow_left (by omega : 2 ≤ B_val) _
              _ ≤ B_val ^ (2 * d + 2) := Nat.pow_le_pow_right (by omega : 0 < B_val) (by omega)
          have h2 : B_val ^ (2 * d + 2) ≤ 64 * d ^ 2 * B_val ^ (2 * d + 2) :=
            Nat.le_mul_of_pos_left _ (by positivity)
          have h3 : 64 * (d : ℝ) ^ 2 * (B_val : ℝ) ^ (2 * d + 2) ≤ (n : ℝ) ^ 2 :=
            hd_le_real.trans (by nlinarith only [hc₀_le_half, sq_nonneg (n : ℝ)])
          have h3_cast : ((64 * d ^ 2 * B_val ^ (2 * d + 2) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
            push_cast; exact h3
          have h3_nat : 64 * d ^ 2 * B_val ^ (2 * d + 2) ≤ n ^ 2 := Nat.cast_le.mp h3_cast
          exact h1.trans (h2.trans h3_nat)
        exact_mod_cast (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hBd
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2d_le_n
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
    have hd_le_w : (d : ℝ) ≤ (w : ℝ) / c_w :=
      (le_div_iff₀ hcw).mpr ((mul_comm (d : ℝ) c_w).trans_le
        ((mul_le_mul_of_nonneg_left hd_le_logn hcw.le).trans hw))
    have hn_le_K₀ : (n : ℝ) ≤ K₀ * (w : ℝ) * (B_val : ℝ) ^ (d + 2) := by
      have hc₀_n2_le : c₀ * (n : ℝ) ^ 2 ≤
          (32 * (d : ℝ) * (B_val : ℝ) ^ (d + 2)) ^ 2 := by
        have hgt_R : (M_val : ℝ) <
            64 * ((d + 1 : ℕ) : ℝ) ^ 2 * (B_val : ℝ) ^ (2 * d + 4) := by
          rw [show 2 * d + 4 = 2 * (d + 1) + 2 by omega]
          exact_mod_cast hd_gt
        have hd1_le2 : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
          have : d + 1 ≤ 2 * d := by omega
          exact_mod_cast this
        have hsq_d : ((d + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (d : ℝ) ^ 2 := by
          have hd_nn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith only [hd1_le2, hd_nn]
        have hpow_B : (B_val : ℝ) ^ (2 * d + 4) = ((B_val : ℝ) ^ (d + 2)) ^ 2 := by
          rw [← pow_mul]; congr 1; omega
        have h1_le : 1 ≤ c₀ * (n : ℝ) ^ 2 / 2 := by linarith only [hc₀_n2_ge64n, hn1_R]
        have h2M : c₀ * (n : ℝ) ^ 2 ≤ 2 * (M_val : ℝ) := by linarith only [h1_le, hM_cap_ge]
        calc
          c₀ * (n : ℝ) ^ 2 ≤ 2 * (64 * ((d + 1 : ℕ) : ℝ) ^ 2 * (B_val : ℝ) ^ (2 * d + 4)) := by
              linarith only [h2M, hgt_R]
          _ ≤ 2 * (64 * (4 * (d : ℝ) ^ 2) * (B_val : ℝ) ^ (2 * d + 4)) := by
              have hB_pow_nn : 0 ≤ (B_val : ℝ) ^ (2 * d + 4) := by positivity
              nlinarith only [hsq_d, hB_pow_nn]
          _ ≤ 1024 * (d : ℝ) ^ 2 * ((B_val : ℝ) ^ (d + 2)) ^ 2 := by
              rw [hpow_B]
              have hnn : 0 ≤ (d : ℝ) ^ 2 * ((B_val : ℝ) ^ (d + 2)) ^ 2 := by positivity
              have heq1 : 2 * (64 * (4 * (d : ℝ) ^ 2) * ((B_val : ℝ) ^ (d + 2)) ^ 2) =
                  512 * ((d : ℝ) ^ 2 * ((B_val : ℝ) ^ (d + 2)) ^ 2) := by ring
              have heq2 : 1024 * (d : ℝ) ^ 2 * ((B_val : ℝ) ^ (d + 2)) ^ 2 =
                  1024 * ((d : ℝ) ^ 2 * ((B_val : ℝ) ^ (d + 2)) ^ 2) := by ring
              linarith only [hnn, heq1, heq2]
          _ = (32 * (d : ℝ) * (B_val : ℝ) ^ (d + 2)) ^ 2 := by ring
      have hsqrt_le : Real.sqrt c₀ * (n : ℝ) ≤ 32 * (d : ℝ) * (B_val : ℝ) ^ (d + 2) := by
        have hsq :
            (Real.sqrt c₀ * (n : ℝ)) ^ 2 ≤ (32 * (d : ℝ) * (B_val : ℝ) ^ (d + 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hc₀_pos.le]
          exact hc₀_n2_le
        have hdiff_nn := sq_nonneg (Real.sqrt c₀ * (n : ℝ) - 32 * (d : ℝ) * (B_val : ℝ) ^ (d + 2))
        have hlhs_nn : 0 ≤ Real.sqrt c₀ * (n : ℝ) := mul_nonneg (Real.sqrt_nonneg c₀) hn_pos.le
        have hrhs_nn : 0 ≤ 32 * (d : ℝ) * (B_val : ℝ) ^ (d + 2) := by positivity
        nlinarith only [hsq, hdiff_nn, hlhs_nn, hrhs_nn]
      have hn_le1 : (n : ℝ) ≤ (32 / Real.sqrt c₀) * (d : ℝ) * (B_val : ℝ) ^ (d + 2) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hc₀_pos)]
        linarith only [hsqrt_le]
      calc
        (n : ℝ) ≤ (32 / Real.sqrt c₀) * ((w : ℝ) / c_w) * (B_val : ℝ) ^ (d + 2) :=
          hn_le1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd_le_w (by positivity)) (by positivity))
        _ = K₀ * (w : ℝ) * (B_val : ℝ) ^ (d + 2) := by dsimp only [K₀]; ring
    have hSpace : Real.logb 2 (2 + (S * d : ℝ) / (d * B_val ^ d : ℝ)) ≤
        α * Real.logb 2 B_val := by
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hBd_pos : (0 : ℝ) < (B_val : ℝ) ^ d := by positivity
      have hdiv_eq : (S * d : ℝ) / (d * B_val ^ d : ℝ) = (S : ℝ) / (B_val : ℝ) ^ d := by
        field_simp [hd_ne]
      have hSBd_le : (S : ℝ) / (B_val : ℝ) ^ d ≤ K₀ * (B_val : ℝ) ^ 3 := by
        rw [div_le_iff₀ hBd_pos]
        have hmulS := mul_le_mul_of_nonneg_left hn_le_K₀ (Nat.cast_nonneg (α := ℝ) S)
        have hSw_le : (S : ℝ) * (w : ℝ) / (n : ℝ) ≤ (B_val : ℝ) := by
          have hw1 : (1 : ℝ) ≤ (w : ℝ) := by
            have : 1 ≤ w := by omega
            exact_mod_cast this
          have h1 : (S : ℝ) * (w : ℝ) / (n : ℝ) ≤ 16 * (S : ℝ) * (w : ℝ) ^ 2 / (n : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hn_pos.le
            have hw_sq : (w : ℝ) ≤ 16 * (w : ℝ) ^ 2 := by nlinarith only [hw1]
            calc (S : ℝ) * (w : ℝ)
              _ ≤ (S : ℝ) * (16 * (w : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hw_sq (Nat.cast_nonneg S)
              _ = 16 * (S : ℝ) * (w : ℝ) ^ 2 := by ring
          exact h1.trans hB_gt_16Sw2
        have hSw_mul : (S : ℝ) * (w : ℝ) ≤ (B_val : ℝ) * (n : ℝ) :=
          (div_le_iff₀ hn_pos).mp hSw_le
        have hchain :
            (S : ℝ) * (n : ℝ) ≤ K₀ * (B_val : ℝ) ^ 3 * (B_val : ℝ) ^ d * (n : ℝ) := by
          calc
            (S : ℝ) * (n : ℝ) ≤ (S : ℝ) * (K₀ * (w : ℝ) * (B_val : ℝ) ^ (d + 2)) := hmulS
            _ = K₀ * ((S : ℝ) * (w : ℝ)) * (B_val : ℝ) ^ (d + 2) := by ring
            _ ≤ K₀ * ((B_val : ℝ) * (n : ℝ)) * (B_val : ℝ) ^ (d + 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSw_mul hK₀_pos.le)
                  (by positivity)
            _ = K₀ * (B_val : ℝ) ^ 3 * (B_val : ℝ) ^ d * (n : ℝ) := by
                rw [show d + 2 = d + 1 + 1 by omega, pow_succ, pow_succ]; ring
        exact le_of_mul_le_mul_right hchain hn_pos
      have hB_ge2 : (2 : ℝ) ≤ (B_val : ℝ) := by exact_mod_cast (by omega : 2 ≤ B_val)
      have hB3_ge1 : (1 : ℝ) ≤ (B_val : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hB_ge2])
      have hsum_le : 2 + (S * d : ℝ) / (d * B_val ^ d : ℝ) ≤ (K₀ + 2) * (B_val : ℝ) ^ 3 := by
        rw [hdiv_eq]; nlinarith only [hSBd_le, hB3_ge1]
      have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (by rw [hdiv_eq]; positivity) hsum_le
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Nat.cast_ofNat] at hlog_le
      have hlogB_ge1 : (1 : ℝ) ≤ Real.logb 2 (B_val : ℝ) := by
        have h1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        rw [h1]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hB_ge2
      have hlogK_nn : 0 ≤ Real.logb 2 (K₀ + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith only [hK₀_pos])
      dsimp only [α]
      nlinarith only [hlog_le, hlogB_ge1, hlogK_nn]
    have hT_ge_d : c_bf * (d : ℝ) ≤ (T : ℝ) :=
      butterfly_reachability_lower_bound_explicit hd1 hB4096 hB_ge_16w2 hα_pos hSpace
        hD'_solves hD'_probes
    have hlog_div_le : Real.logb 2 (n : ℝ) / Real.logb 2 ratio ≤ 108 * (d : ℝ) := by
      rw [div_le_iff₀ (by linarith only [hlog_ratio_ge1])]
      calc
        Real.logb 2 (n : ℝ) ≤ (9 * d : ℝ) * Real.logb 2 (B_val : ℝ) := hlog_n_le_9d
        _ ≤ (9 * d : ℝ) * (12 * Real.logb 2 ratio) :=
            mul_le_mul_of_nonneg_left hlogB_le (by positivity)
        _ = 108 * (d : ℝ) * Real.logb 2 ratio := by ring
    have hc_le : c_out ≤ c_bf / 120 := min_le_right _ _
    have hdiv_nn : 0 ≤ Real.logb 2 (n : ℝ) / Real.logb 2 ratio :=
      div_nonneg (Real.logb_nonneg (by norm_num) hn1_R) (by linarith only [hlog_ratio_ge1])
    calc
      c_out * (Real.logb 2 (n : ℝ) / Real.logb 2 ratio)
        ≤ (c_bf / 120) * (108 * (d : ℝ)) :=
          (mul_le_mul_of_nonneg_right hc_le hdiv_nn).trans
            (mul_le_mul_of_nonneg_left hlog_div_le (by positivity))
      _ ≤ c_bf * (d : ℝ) := by
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          nlinarith only [hc_bf_pos, hd_nn]
      _ ≤ (T : ℝ) := hT_ge_d
  · -- Case B (`M_val < 64 * B_val ^ 4`): `B_val` is already polynomial in `n`, so `1 ≤ T` suffices.
    push Not at hsmall
    have hn_le_B4 : (n : ℝ) ≤ (B_val : ℝ) ^ 4 := by
      have hnat : M_val + 1 ≤ 64 * B_val ^ 4 := by omega
      have hle_R : (M_val : ℝ) + 1 ≤ 64 * (B_val : ℝ) ^ 4 := by exact_mod_cast hnat
      linarith only [hc₀_n2_ge64n, hM_cap_ge, hle_R]
    have hlog_n_le : Real.logb 2 (n : ℝ) ≤ 48 * Real.logb 2 ratio := by
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos hn_le_B4
      rw [Real.logb_pow, Nat.cast_ofNat] at hle
      linarith only [hle, hlogB_le]
    have hdiv_le48 : Real.logb 2 (n : ℝ) / Real.logb 2 ratio ≤ 48 :=
      (div_le_iff₀ (by linarith only [hlog_ratio_ge1])).mpr hlog_n_le
    have hc_le : c_out ≤ 1 / 64 := min_le_left _ _
    have hdiv_nn : 0 ≤ Real.logb 2 (n : ℝ) / Real.logb 2 ratio :=
      div_nonneg (Real.logb_nonneg (by norm_num) hn1_R) (by linarith only [hlog_ratio_ge1])
    have hT1_R : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    calc
      c_out * (Real.logb 2 (n : ℝ) / Real.logb 2 ratio)
        ≤ (1 / 64 : ℝ) * 48 :=
          (mul_le_mul_of_nonneg_right hc_le hdiv_nn).trans
            (mul_le_mul_of_nonneg_left hdiv_le48 (by norm_num))
      _ ≤ 1 := by norm_num
      _ ≤ (T : ℝ) := hT1_R

/-- **Theorem 2 — Cyclic Group (, `intro.tex:48-51`, `butterfly.tex:115`)**: for
any constants `c₁ > 0` and `c_w > 0`, there exist `c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`,
moduli `m` with `c₁ * n ^ 2 ≤ m` (including `m = Θ(n^2)`), cell counts `S ≥ n`, and word widths
`w ≥ c_w * log₂ n`, every adaptive `(S, w)`-cell-probe scheme solving `threeSumIndexing (ZMod m) n`
within `T` probes satisfies `c * (log₂ n / log₂(S * w / n)) ≤ T`. -/
theorem adaptive_threeSum_zmod_lower_bound {c₁ c_w : ℝ} (hc₁ : 0 < c₁) (hcw : 0 < c_w) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n m S w T : ℕ},
      N₀ ≤ n → c₁ * (n : ℝ) ^ 2 ≤ (m : ℝ) → n ≤ S →
      c_w * Real.logb 2 (n : ℝ) ≤ (w : ℝ) →
      ∀ {D : StaticScheme (ThreeSumInput (ZMod m) n) (ZMod m) Bool S w},
        D.Solves (threeSumIndexing (ZMod m) n) →
        D.WithinProbes T →
        c * (Real.logb 2 (n : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ≤ (T : ℝ) := by
  obtain ⟨c, hc, N₀_core, hcore⟩ := butterfly_core_lower_bound hc₁ hcw
  let N₀ : ℕ := max N₀_core (Nat.ceil (4 / c₁) + 2)
  refine ⟨c, hc, N₀, ?_⟩
  intro n m S w T hn hm hS hw D hSolves hProbes
  have hn_core : N₀_core ≤ n := (le_max_left _ _).trans hn
  have hn_c₁ : 4 / c₁ < (n : ℝ) := by
    have h1 : Nat.ceil (4 / c₁) + 2 ≤ n := (le_max_right _ _).trans hn
    have h2 : 4 / c₁ ≤ (Nat.ceil (4 / c₁) : ℝ) := Nat.le_ceil (4 / c₁)
    have h3 : (Nat.ceil (4 / c₁) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have h4n_le_m : 4 * (n : ℝ) ≤ (m : ℝ) := by
    have h4 : 4 < (n : ℝ) * c₁ := (div_lt_iff₀ hc₁).mp hn_c₁
    nlinarith
  have hm_ge2n : 2 * n ≤ m := by
    have : (2 * n : ℝ) ≤ (m : ℝ) := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    exact_mod_cast this
  have hn1 : 1 ≤ n := by omega
  have : NeZero m := ⟨by omega⟩
  have hcard_m : Fintype.card (ZMod m) = m := ZMod.card m
  have hT1 : 1 ≤ T :=
    one_le_probes_of_solves_threeSumIndexing hn1 (by rwa [hcard_m]) hSolves hProbes
  refine hcore hn_core hS hw hT1 fun {b d} _hb12 hd1 hcap ↦ ?_
  have hB1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hn_bound : d * (2 ^ b) ^ (d + 1) ≤ n := by
    have hsq_R : ((d * (2 ^ b) ^ (d + 1) : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have h1 : ((d * (2 ^ b) ^ (d + 1) : ℕ) : ℝ) ^ 2 ≤
          64 * (d : ℝ) ^ 2 * ((2 ^ b : ℕ) : ℝ) ^ (2 * d + 2) := by
        rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, show (d + 1) * 2 = 2 * d + 2 by omega]
        nlinarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ b)) (2 * d + 2)]
      have h2 : min c₁ 1 / 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        have hmin : min c₁ 1 ≤ 1 := min_le_right c₁ 1
        nlinarith only [hmin, sq_nonneg (n : ℝ)]
      exact h1.trans (hcap.trans h2)
    have hsq_nat : (d * (2 ^ b) ^ (d + 1)) ^ 2 ≤ n ^ 2 := by exact_mod_cast hsq_R
    exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq_nat
  have hm_bound : 12 * d * (2 ^ b) ^ (2 * d + 2) + 2 * n ≤ m := by
    have h12_le : 12 * (d : ℝ) * ((2 ^ b : ℕ) : ℝ) ^ (2 * d + 2) ≤ c₁ / 2 * (n : ℝ) ^ 2 := by
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
      have hmin_c₁ : min c₁ 1 ≤ c₁ := min_le_left c₁ 1
      have h1 : 12 * (d : ℝ) * ((2 ^ b : ℕ) : ℝ) ^ (2 * d + 2) ≤
          64 * (d : ℝ) ^ 2 * ((2 ^ b : ℕ) : ℝ) ^ (2 * d + 2) := by
        nlinarith only [hd_sq, pow_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ b)) (2 * d + 2)]
      have h2 : min c₁ 1 / 2 * (n : ℝ) ^ 2 ≤ c₁ / 2 * (n : ℝ) ^ 2 := by
        nlinarith only [hmin_c₁, sq_nonneg (n : ℝ)]
      exact h1.trans (hcap.trans h2)
    have h4 : 4 < (n : ℝ) * c₁ := (div_lt_iff₀ hc₁).mp hn_c₁
    have h2n_le : 2 * (n : ℝ) ≤ c₁ / 2 * (n : ℝ) ^ 2 := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith only [h4, hn_nn]
    have hsum_R : ((12 * d * (2 ^ b) ^ (2 * d + 2) + 2 * n : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
        Nat.cast_mul, Nat.cast_ofNat]
      linarith only [h12_le, h2n_le, hm]
    exact_mod_cast hsum_R
  exact exists_butterfly_scheme_of_zmod_threeSum hB1 hd1 hn_bound hm_bound hSolves hProbes

/-- **Theorem 2 — XOR Group (, `intro.tex:48-51`, `butterfly.tex:101-115`)**:
for any constants `c₁ > 0` and `c_w > 0`, there exist `c > 0` and `N₀ : ℕ` such that for all
`n ≥ N₀`, bit-lengths `L` with `c₁ * n ^ 2 ≤ 2 ^ L` (including `L = 2 * ⌈log₂ n⌉ + O(1)`), cell
counts `S ≥ n`, and word widths `w ≥ c_w * log₂ n`, every adaptive `(S, w)`-cell-probe scheme
solving `threeSumIndexing (Fin L → ZMod 2) n` within `T` probes satisfies
`c * (log₂ n / log₂(S * w / n)) ≤ T`. -/
theorem adaptive_threeSum_xor_lower_bound {c₁ c_w : ℝ} (hc₁ : 0 < c₁) (hcw : 0 < c_w) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n L S w T : ℕ},
      N₀ ≤ n → c₁ * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ L → n ≤ S →
      c_w * Real.logb 2 (n : ℝ) ≤ (w : ℝ) →
      ∀ {D : StaticScheme (ThreeSumInput (Fin L → ZMod 2) n) (Fin L → ZMod 2) Bool S w},
        D.Solves (threeSumIndexing (Fin L → ZMod 2) n) →
        D.WithinProbes T →
        c * (Real.logb 2 (n : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ≤ (T : ℝ) := by
  obtain ⟨c, hc, N₀_core, hcore⟩ := butterfly_core_lower_bound hc₁ hcw
  let N₀ : ℕ := max N₀_core (Nat.ceil (4 / c₁) + 2)
  refine ⟨c, hc, N₀, ?_⟩
  intro n L S w T hn hL_pow hS hw D hSolves hProbes
  have hn_core : N₀_core ≤ n := (le_max_left _ _).trans hn
  have hn_c₁ : 4 / c₁ < (n : ℝ) := by
    have h1 : Nat.ceil (4 / c₁) + 2 ≤ n := (le_max_right _ _).trans hn
    have h2 : 4 / c₁ ≤ (Nat.ceil (4 / c₁) : ℝ) := Nat.le_ceil (4 / c₁)
    have h3 : (Nat.ceil (4 / c₁) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have h4n_le_2L : 4 * (n : ℝ) ≤ (2 : ℝ) ^ L := by
    have h4 : 4 < (n : ℝ) * c₁ := (div_lt_iff₀ hc₁).mp hn_c₁
    nlinarith
  have hcard_xor : Fintype.card (Fin L → ZMod 2) = 2 ^ L := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h4n_nat : 4 * n ≤ 2 ^ L := by exact_mod_cast h4n_le_2L
  have hn1 : 1 ≤ n := by omega
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt
    have : L = 0 ∨ L = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have hn_pow : n ≤ 2 ^ (L - 2) := by
    have hmul : 4 * n ≤ 4 * 2 ^ (L - 2) := by
      have h2L : 2 ^ L = 4 * 2 ^ (L - 2) := by
        calc
          2 ^ L = 2 ^ ((L - 2) + 2) := by congr 1; omega
          _ = 2 ^ (L - 2) * 2 ^ 2 := pow_add 2 (L - 2) 2
          _ = 4 * 2 ^ (L - 2) := by ring
      omega
    omega
  have hT1 : 1 ≤ T :=
    one_le_probes_of_solves_threeSumIndexing hn1 (by rw [hcard_xor]; omega) hSolves hProbes
  refine hcore hn_core hS hw hT1 fun {b d} _hb12 hd1 hcap ↦ ?_
  have hn_bound : d * (2 ^ b) ^ (d + 1) ≤ n := by
    have hsq_R : ((d * (2 ^ b) ^ (d + 1) : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have h1 : ((d * (2 ^ b) ^ (d + 1) : ℕ) : ℝ) ^ 2 ≤
          64 * (d : ℝ) ^ 2 * ((2 ^ b : ℕ) : ℝ) ^ (2 * d + 2) := by
        rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, show (d + 1) * 2 = 2 * d + 2 by omega]
        nlinarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ b)) (2 * d + 2)]
      have h2 : min c₁ 1 / 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        have hmin : min c₁ 1 ≤ 1 := min_le_right c₁ 1
        nlinarith only [hmin, sq_nonneg (n : ℝ)]
      exact h1.trans (hcap.trans h2)
    have hsq_nat : (d * (2 ^ b) ^ (d + 1)) ^ 2 ≤ n ^ 2 := by exact_mod_cast hsq_R
    exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq_nat
  have hL_bound : Nat.clog 2 d + 3 + (2 * d + 2) * b ≤ L := by
    let E_bits : ℕ := Nat.clog 2 d + 3 + (2 * d + 2) * b
    suffices h2_le : 2 ^ E_bits ≤ 2 ^ L from
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2_le
    have hclog_le : 2 ^ Nat.clog 2 d ≤ 2 * d := by
      rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
      · simp
      · have hcpos : 1 ≤ Nat.clog 2 d := Nat.clog_pos (by norm_num) (by omega)
        have hlt : 2 ^ (Nat.clog 2 d - 1) < d := Nat.pow_pred_clog_lt_self 2 (by omega)
        have heq : 2 ^ Nat.clog 2 d = 2 * 2 ^ (Nat.clog 2 d - 1) := by
          conv_lhs => rw [show Nat.clog 2 d = (Nat.clog 2 d - 1) + 1 by omega, pow_succ']
        omega
    have h2E : 2 ^ E_bits ≤ 16 * d * (2 ^ b) ^ (2 * d + 2) := by
      dsimp [E_bits]
      rw [pow_add, pow_add, mul_comm (2 * d + 2) b, pow_mul]
      calc
        2 ^ Nat.clog 2 d * 2 ^ 3 * (2 ^ b) ^ (2 * d + 2)
          ≤ (2 * d) * 8 * (2 ^ b) ^ (2 * d + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hclog_le (by norm_num))
        _ = 16 * d * (2 ^ b) ^ (2 * d + 2) := by ring
    have h16_le_2L : 16 * (d : ℝ) * ((2 ^ b : ℕ) : ℝ) ^ (2 * d + 2) ≤ (2 : ℝ) ^ L := by
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
      have hmin_c₁ : min c₁ 1 ≤ c₁ := min_le_left c₁ 1
      have h1 : 16 * (d : ℝ) * ((2 ^ b : ℕ) : ℝ) ^ (2 * d + 2) ≤
          64 * (d : ℝ) ^ 2 * ((2 ^ b : ℕ) : ℝ) ^ (2 * d + 2) := by
        nlinarith only [hd_sq, pow_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ b)) (2 * d + 2)]
      have h2 : min c₁ 1 / 2 * (n : ℝ) ^ 2 ≤ c₁ * (n : ℝ) ^ 2 := by
        nlinarith only [hmin_c₁, hc₁, sq_nonneg (n : ℝ)]
      exact h1.trans (hcap.trans (h2.trans hL_pow))
    have h16_cast : ((16 * d * (2 ^ b) ^ (2 * d + 2) : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
        Nat.cast_pow (2 : ℕ) L, Nat.cast_ofNat]
      exact h16_le_2L
    have h16_nat : 16 * d * (2 ^ b) ^ (2 * d + 2) ≤ 2 ^ L := Nat.cast_le.mp h16_cast
    exact h2E.trans h16_nat
  exact exists_butterfly_scheme_of_xor_threeSum hn_bound hL_bound hn_pow hSolves hProbes

/-- **Joint Non-Vacuity Witness for Theorem 2 (Cyclic Group)**: for `c₁ = 1` and `c_w = 1`, at any
threshold `N₀`, choosing `n = max N₀ 2`, `m = n ^ 2`, `S = m`, `w = n`, and `T = 1` simultaneously
satisfies all hypotheses of `adaptive_threeSum_zmod_lower_bound`. -/
theorem exists_adaptive_threeSum_zmod_witness (N₀ : ℕ) :
    ∃ (n m S w T : ℕ) (D : StaticScheme (ThreeSumInput (ZMod m) n) (ZMod m) Bool S w),
      N₀ ≤ n ∧ (1 : ℝ) * (n : ℝ) ^ 2 ≤ (m : ℝ) ∧ n ≤ S ∧
        (1 : ℝ) * Real.logb 2 (n : ℝ) ≤ (w : ℝ) ∧
        D.Solves (threeSumIndexing (ZMod m) n) ∧ D.WithinProbes T := by
  let n : ℕ := max N₀ 2
  let m : ℕ := n ^ 2
  have hn2 : 2 ≤ n := le_max_right N₀ 2
  have hm_pos : 0 < m := by positivity
  have : NeZero m := ⟨hm_pos.ne'⟩
  let e : ZMod m ≃ Fin m := (ZMod.finEquiv m).toEquiv.symm
  let N : NonAdaptiveScheme (ThreeSumInput (ZMod m) n) (ZMod m) Bool m n 1 :=
    NonAdaptiveScheme.ofTuple
      (fun x i _ ↦ threeSumIndexing (ZMod m) n x (e.symm i))
      (fun z _ ↦ e z)
      (fun _ ρ ↦ ρ 0 ⟨0, by omega⟩)
  refine ⟨n, m, m, n, 1, N.toStaticScheme, le_max_left N₀ 2, ?_, ?_, ?_,
    N.solves_toStaticScheme_iff.mpr ?_, N.withinProbes_toStaticScheme⟩
  · dsimp [m]; push_cast; linarith
  · dsimp [m]; nlinarith
  · rw [one_mul]
    have hlt : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlt
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  · rw [NonAdaptiveScheme.solves_iff]; intro x z; simp [N]

/-- **Joint Non-Vacuity Witness for Theorem 2 (XOR Group)**: for `c₁ = 1` and `c_w = 1`, at any
threshold `N₀`, choosing `n = 2 ^ (max N₀ 2)`, `L = 2 * max N₀ 2`, `S = 2 ^ L`, `w = n`, and
`T = 1` simultaneously satisfies all hypotheses of `adaptive_threeSum_xor_lower_bound`. -/
theorem exists_adaptive_threeSum_xor_witness (N₀ : ℕ) :
    ∃ (n L S w T : ℕ)
      (D : StaticScheme (ThreeSumInput (Fin L → ZMod 2) n) (Fin L → ZMod 2) Bool S w),
      N₀ ≤ n ∧ (1 : ℝ) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ L ∧ n ≤ S ∧
        (1 : ℝ) * Real.logb 2 (n : ℝ) ≤ (w : ℝ) ∧
        D.Solves (threeSumIndexing (Fin L → ZMod 2) n) ∧ D.WithinProbes T := by
  let k : ℕ := max N₀ 2
  let n : ℕ := 2 ^ k
  let L : ℕ := 2 * k
  have hk2 : 2 ≤ k := le_max_right N₀ 2
  have hn_pos : 0 < n := Nat.two_pow_pos k
  have hcard : Fintype.card (Fin L → ZMod 2) = 2 ^ L := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  let e : (Fin L → ZMod 2) ≃ Fin (2 ^ L) :=
    (Fintype.equivFin (Fin L → ZMod 2)).trans (finCongr hcard)
  let N : NonAdaptiveScheme (ThreeSumInput (Fin L → ZMod 2) n) (Fin L → ZMod 2) Bool (2 ^ L) n 1 :=
    NonAdaptiveScheme.ofTuple
      (fun x i _ ↦ threeSumIndexing (Fin L → ZMod 2) n x (e.symm i))
      (fun z _ ↦ e z)
      (fun _ ρ ↦ ρ 0 ⟨0, hn_pos⟩)
  refine ⟨n, L, 2 ^ L, n, 1, N.toStaticScheme,
    (le_max_left N₀ 2).trans Nat.lt_two_pow_self.le, ?_, ?_, ?_,
    N.solves_toStaticScheme_iff.mpr ?_, N.withinProbes_toStaticScheme⟩
  · dsimp [n, L]; rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm k 2]
  · dsimp [n, L]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [one_mul]
    have hlt : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlt
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  · rw [NonAdaptiveScheme.solves_iff]; intro x z; simp [N]

end MainTheorem

end Papers.arxiv_2203_09334
