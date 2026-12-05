module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Fahad Khan, Khalid Saleem,
   Mohammed Alotaibi, Mohammad Mazyad Hazzazi, Eid Rehman, Aaqif Afzaal Abbasi, Muhammad Asif
   Gondal, "Construction and Optimization of TRNG Based Substitution Boxes for Block Encryption
   Algorithms", arXiv:2206.09424, https://arxiv.org/abs/2206.09424, DOI:
   https://doi.org/10.32604/cmc.2022.027655. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09424.Defs
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks
public import CslibFrontier.Probability.DDGTree.Biased
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construction, Optimization, Inversion, and SPN Image Encryption (`arXiv:2206.09424`)

This module formalizes the algorithmic components of Khan et al. (`arXiv:2206.09424`):

* **Section 3.1**: Von Neumann bit extraction (reusing `Cslib.Probability.DDGTree.vonNeumann` plus
  a stream-level extractor).
* **Section 3.2**: `SboxConstruction` bit-to-byte parsing, `k × k` 2D grid reshaping, and the
  8-state King-graph random walk direction table.
* **Section 3.3**: One-point crossover, 8-bit single-flip mutation with the paper's literal `+ 1`
  fallback (proved insufficient to restore uniqueness on even bytes, with a concrete collision
  witness), and a provably bijective iterated linear-probe repair.
* **Appendix C**: The `ReverseSbox` `16 × 16` table-inversion algorithm, proved to compute the
  exact two-sided inverse and involution on all bijective `8`-bit S-boxes.
* **Section 4.6**: 16-round RGB Substitution–Permutation Network (SPN) image encryption built on
  `Cslib.Crypto.SPN`, plus mathematical definitions, metric bounds, and ideal uniform expectations
  for NPCR and UACI.

## Main results

* `Papers.arxiv_2206_09424.vonNeumannExtractor_unbiased` and
  `Papers.arxiv_2206_09424.vonNeumannExtractor_expectedFlips`: direct recalls of unbiasedness
  and expected cost for Von Neumann extraction.
* `Papers.arxiv_2206_09424.walkDirection_iff_kingStep`: exact bijection between the 8 walk
  states and nonzero King-graph steps `{(dx, dy) ∈ {-1, 0, 1}² \ {(0, 0)}}`.
* `Papers.arxiv_2206_09424.paperMutationStep_mem_of_even` and
  `Papers.arxiv_2206_09424.exists_paperMutationStep_collision`: disproof showing the literal
  single `+ 1` fallback collides on every even byte whose 8 single-bit flips are already present.
* `Papers.arxiv_2206_09424.repairSboxBijective_bijective`: sharp repair proving iterated
  linear probing always produces a bijective `8`-bit S-box.
* `Papers.arxiv_2206_09424.reverseSboxGrid_left_inv`,
  `Papers.arxiv_2206_09424.reverseSboxGrid_right_inv`, and
  `Papers.arxiv_2206_09424.reverseSboxGrid_involutive`: exact correctness of Appendix C
  `ReverseSbox`.
* `Papers.arxiv_2206_09424.rgbSpn16Encrypt_bijective`,
  `Papers.arxiv_2206_09424.ideal_uniform_npcr`, and
  `Papers.arxiv_2206_09424.ideal_uniform_uaci`: SPN invertibility and exact ideal NPCR / UACI
  benchmarks (`25500 / 256 = 99.609375%` and `25700 / 768 ≈ 33.46354%`).
-/

public section

namespace Papers.arxiv_2206_09424

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.SPN Cslib.Probability Finset

/-! ### Section 3.1: Von Neumann Extractor -/

/-- The Von Neumann bit extractor (Section 3.1, `paper.md:40`), recalled directly from
`Cslib.Probability.DDGTree.vonNeumann`. -/
abbrev vonNeumannExtractor : DDGTree Bool := DDGTree.vonNeumann

/-- On independent biased coin flips (`0 < ρ < 1`), the Von Neumann extractor outputs an exact
uniform bit (recall of `Cslib.Probability.DDGTree.vonNeumann_generatesWith_coin`). -/
theorem vonNeumannExtractor_unbiased {ρ : Set.Icc (0 : ℝ) 1}
    (hρ0 : 0 < (ρ : ℝ)) (hρ1 : (ρ : ℝ) < 1) :
    vonNeumannExtractor.GeneratesWith (Cslib.Probability.PMF.coin ρ)
      (Cslib.Probability.PMF.uniformOfFintype Bool) :=
  DDGTree.vonNeumann_generatesWith_coin hρ0 hρ1

/-- Expected number of input flips per output bit of the Von Neumann extractor is `1 / (ρ(1 - ρ))`
(recall of `Cslib.Probability.DDGTree.expectedFlipsWith_coin_vonNeumann`). -/
theorem vonNeumannExtractor_expectedFlips {ρ : Set.Icc (0 : ℝ) 1}
    (hρ0 : 0 < (ρ : ℝ)) (hρ1 : (ρ : ℝ) < 1) :
    vonNeumannExtractor.expectedFlipsWith (Cslib.Probability.PMF.coin ρ) =
      ENNReal.ofReal (ρ * (1 - ρ))⁻¹ :=
  DDGTree.expectedFlipsWith_coin_vonNeumann hρ0 hρ1

/-- Deterministic batch stream Von Neumann extractor: reads disjoint bit pairs `(a, b)`, discards
equal pairs, and emits `a` whenever `a ≠ b`. -/
def vonNeumannExtractStream : List Bool → List Bool
  | a :: b :: rest =>
      if a = b then vonNeumannExtractStream rest
      else a :: vonNeumannExtractStream rest
  | _ => []

/-- The stream Von Neumann extractor outputs at most half as many bits as its input stream. -/
theorem two_mul_length_vonNeumannExtractStream_le :
    ∀ bits : List Bool, 2 * (vonNeumannExtractStream bits).length ≤ bits.length
  | [] => by simp [vonNeumannExtractStream]
  | [_] => by simp [vonNeumannExtractStream]
  | a :: b :: rest => by
      have ih := two_mul_length_vonNeumannExtractStream_le rest
      simp only [vonNeumannExtractStream, List.length_cons]
      split_ifs
      · omega
      · simp only [List.length_cons]
        omega

/-- Complementing every input bit complements every extracted Von Neumann bit. -/
theorem vonNeumannExtractStream_map_not :
    ∀ bits : List Bool,
      vonNeumannExtractStream (bits.map (!·)) = (vonNeumannExtractStream bits).map (!·)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      have ih := vonNeumannExtractStream_map_not rest
      simp only [List.map_cons, vonNeumannExtractStream]
      by_cases hab : a = b
      · simp [hab, ih]
      · simp [hab, ih]

/-! ### Section 3.2: `SboxConstruction` and 8-State Random Walk Directions -/

/-- Parse a bit stream into `⌊|bits| / 8⌋` big-endian bytes (`SboxConstruction` loop,
Section 3.2, `paper.md:57–61`). -/
def extractBytes (bits : List Bool) : List Byte :=
  (bitsToFixedBytesBE (bits.length / 8) bits).toList

/-- `extractBytes` produces exactly `bits.length / 8` bytes. -/
theorem length_extractBytes (bits : List Bool) :
    (extractBytes bits).length = bits.length / 8 := by
  simp [extractBytes]

/-- When `8 ∣ bits.length`, `extractBytes` round-trips identically under `bytesToBitsBE`. -/
theorem bytesToBitsBE_extractBytes (bits : List Bool) (h : 8 ∣ bits.length) :
    bytesToBitsBE (extractBytes bits) = bits := by
  unfold extractBytes
  exact bytesToBitsBE_bitsToFixedBytesBE (bits.length / 8) bits (by omega)

/-- Grid side length `k = ⌊√(|Distance|)⌋` from `SboxConstruction` (`paper.md:62`). -/
def sboxGridSide (bits : List Bool) : ℕ :=
  Nat.sqrt (bits.length / 8)

/-- `k² ≤ |Distance|`, justifying the slice `Distance[0 : k²]` (`paper.md:63`). -/
theorem sboxGridSide_sq_le (bits : List Bool) :
    sboxGridSide bits * sboxGridSide bits ≤ (extractBytes bits).length := by
  rw [length_extractBytes, sboxGridSide]
  exact Nat.sqrt_le (bits.length / 8)

/-- Reshaped `k × k` two-dimensional byte array `NxN2DSpace` (`paper.md:64`). -/
def sboxGrid (bits : List Bool) :
    Fin (sboxGridSide bits) → Fin (sboxGridSide bits) → Byte :=
  fun r c ↦
    let k := sboxGridSide bits
    have hlt : r.val * k + c.val < (extractBytes bits).length := by
      have h1 : r.val * k + c.val < k * k := by
        have hr : r.val + 1 ≤ k := r.isLt
        have hmul : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k hr
        have hadd : r.val * k + k = (r.val + 1) * k := by ring
        omega
      exact lt_of_lt_of_le h1 (sboxGridSide_sq_le bits)
    (extractBytes bits)[r.val * k + c.val]'hlt

/-- Algorithm `SboxConstruction(RandomBits, totalSbox)` (`paper.md:52–72`), parameterized by the
random-walk S-box generator `randomWalk` on the reshaped `k × k` grid. -/
def sboxConstruction
    (randomWalk : ∀ k : ℕ, (Fin k → Fin k → Byte) → ℕ → SBox 8 8)
    (bits : List Bool) (totalSbox : ℕ) : List (SBox 8 8) :=
  List.ofFn fun i : Fin totalSbox ↦ randomWalk (sboxGridSide bits) (sboxGrid bits) i.val

/-- `SboxConstruction` returns exactly `totalSbox` substitution boxes. -/
theorem length_sboxConstruction
    (randomWalk : ∀ k : ℕ, (Fin k → Fin k → Byte) → ℕ → SBox 8 8)
    (bits : List Bool) (totalSbox : ℕ) :
    (sboxConstruction randomWalk bits totalSbox).length = totalSbox := by
  simp [sboxConstruction]

/-- The 8-state random walk direction table (Section 3.2, `paper.md:75`):
`0 = left`, `1 = left-up`, `2 = up`, `3 = right-up`, `4 = right`, `5 = right-down`, `6 = down`,
`7 = left-down`. -/
def walkDirection (d : Fin 8) : ℤ × ℤ :=
  match d.val with
  | 0 => (-1, 0)
  | 1 => (-1, -1)
  | 2 => (0, -1)
  | 3 => (1, -1)
  | 4 => (1, 0)
  | 5 => (1, 1)
  | 6 => (0, 1)
  | _ => (-1, 1)

/-- All 8 random-walk directions are distinct. -/
theorem walkDirection_injective : Function.Injective walkDirection := by
  decide

/-- The 8 random-walk states are in exact bijection with the 8 nonzero King-graph steps
`{(dx, dy) ∈ {-1, 0, 1}² \ {(0, 0)}}`. -/
theorem walkDirection_range_iff (v : ℤ × ℤ) :
    (∃ d : Fin 8, walkDirection d = v) ↔
      |v.1| ≤ 1 ∧ |v.2| ≤ 1 ∧ v ≠ (0, 0) := by
  constructor
  · rintro ⟨d, rfl⟩
    fin_cases d <;> norm_num [walkDirection]
  · rintro ⟨h1, h2, hne⟩
    rcases v with ⟨dx, dy⟩
    have hdx : dx = -1 ∨ dx = 0 ∨ dx = 1 := by
      have := abs_le.mp h1
      omega
    have hdy : dy = -1 ∨ dy = 0 ∨ dy = 1 := by
      have := abs_le.mp h2
      omega
    rcases hdx with rfl | rfl | rfl <;> rcases hdy with rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨2, rfl⟩
    · exact absurd rfl hne
    · exact ⟨6, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

/-- Rotating a random-walk state by `4` (mod `8`) yields the exact opposite step vector. -/
theorem walkDirection_opposite (d : Fin 8) :
    walkDirection ⟨(d.val + 4) % 8, Nat.mod_lt _ (by decide)⟩ =
      (-(walkDirection d).1, -(walkDirection d).2) := by
  fin_cases d <;> rfl

/-! ### Section 3.3: Genetic Algorithm Crossover & Bijectivity-Repair Mutation -/

/-- One-point midpoint crossover (first child): first 128 entries from `p₁`, last 128 from `p₂`
(Section 3.3, `paper.md:186`). -/
def onePointCrossoverLeft (p₁ p₂ : Byte → Byte) : Byte → Byte :=
  fun x ↦ if x.val < 128 then p₁ x else p₂ x

/-- One-point midpoint crossover (second child): first 128 entries from `p₂`, last 128 from `p₁`. -/
def onePointCrossoverRight (p₁ p₂ : Byte → Byte) : Byte → Byte :=
  fun x ↦ if x.val < 128 then p₂ x else p₁ x

/-- Evaluation of `onePointCrossoverLeft`. -/
theorem onePointCrossoverLeft_apply (p₁ p₂ : Byte → Byte) (x : Byte) :
    onePointCrossoverLeft p₁ p₂ x = if x.val < 128 then p₁ x else p₂ x := by
  rfl

/-- Flip bit `k` (with `k = 0` rightmost / least significant) of a byte `v`. -/
def byteFlipBit (v : Byte) (k : Fin 8) : Byte :=
  BitString.equivFin 8 ((BitString.equivFin 8).symm v + unitVec k)

/-- Increment a byte by `1` modulo `256`. -/
def byteAddOne (v : Byte) : Byte :=
  ⟨(v.val + 1) % 256, Nat.mod_lt _ (by decide)⟩

/-- Flipping bit `0` of an even byte `v` equals `v + 1 (mod 256)`. -/
theorem byteFlipBit_zero_eq_byteAddOne_of_even (v : Byte) (heven : v.val % 2 = 0) :
    byteFlipBit v 0 = byteAddOne v := by
  unfold byteFlipBit byteAddOne
  set b : BitString 8 := (BitString.equivFin 8).symm v
  have hv : BitString.equivFin 8 b = v := (BitString.equivFin 8).apply_symm_apply v
  have hcons := BitString.val_equivFin_cons (b 0) (Fin.tail b)
  have hb_eq : Fin.cons (b 0) (Fin.tail b) = b := Fin.cons_self_tail b
  rw [hb_eq, hv] at hcons
  have hb0 : b 0 = false := by
    cases h : b 0
    · rfl
    · rw [h, Bool.toNat_true] at hcons
      omega
  have hflip_eq : b + unitVec 0 = Fin.cons true (Fin.tail b) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [Pi.add_apply, unitVec_apply, hb0, Bool.add_eq_xor]
    · simp [Pi.add_apply, unitVec_apply, Bool.add_eq_xor, Fin.tail]
  apply Fin.ext
  rw [hflip_eq, BitString.val_equivFin_cons, Bool.toNat_true]
  rw [hb0, Bool.toNat_false, zero_add] at hcons
  change 1 + 2 * (BitString.equivFin 7 (Fin.tail b) : ℕ) = (v.val + 1) % 256
  have hlt : v.val + 1 < 256 := by
    have := v.isLt
    omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

/-- Right-to-left 8-bit single-flip search (`k = 0, …, 7`) for the first byte not in `seen`
(Section 3.3, `paper.md:187`). -/
def bitFlipSearch (seen : Finset Byte) (v : Byte) : Option Byte :=
  ((List.finRange 8).find? fun k ↦ decide (byteFlipBit v k ∉ seen)).map (byteFlipBit v)

/-- If `bitFlipSearch seen v` returns `some w`, then `w ∉ seen`. -/
theorem bitFlipSearch_not_mem {seen : Finset Byte} {v w : Byte}
    (h : bitFlipSearch seen v = some w) : w ∉ seen := by
  unfold bitFlipSearch at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨k, hk, rfl⟩ := h
  have hdec := List.find?_some hk
  exact of_decide_eq_true hdec

/-- `bitFlipSearch seen v = none` iff all 8 single-bit flips of `v` already belong to `seen`. -/
theorem bitFlipSearch_eq_none_iff (seen : Finset Byte) (v : Byte) :
    bitFlipSearch seen v = none ↔ ∀ k : Fin 8, byteFlipBit v k ∈ seen := by
  unfold bitFlipSearch
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h k
    have hk := h k (List.mem_finRange k)
    simpa using hk
  · intro h k _
    simpa using h k

/-- Literal Section 3.3 mutation step (`paper.md:187`): try flipping each of the 8 bits from right
to left; if all 8 flipped values are already in `seen`, return `v + 1 (mod 256)`. -/
def paperMutationStep (seen : Finset Byte) (v : Byte) : Byte :=
  (bitFlipSearch seen v).getD (byteAddOne v)

/-- **Disproof of the literal single `+ 1` fallback (Section 3.3, `paper.md:187`)**: whenever a
duplicate byte `v` is even and all 8 of its single-bit flips already lie in `seen`, the literal
`v + 1` fallback equals `byteFlipBit v 0` and therefore still belongs to `seen` (failing to
restore uniqueness). -/
theorem paperMutationStep_mem_of_even (seen : Finset Byte) (v : Byte)
    (heven : v.val % 2 = 0) (hflips : ∀ k : Fin 8, byteFlipBit v k ∈ seen) :
    paperMutationStep seen v ∈ seen := by
  unfold paperMutationStep
  rw [(bitFlipSearch_eq_none_iff seen v).mpr hflips, Option.getD_none,
    ← byteFlipBit_zero_eq_byteAddOne_of_even v heven]
  exact hflips 0

/-- **Non-vacuity collision witness for `paperMutationStep`**: there exists a set `seen` of only
`9` bytes (`seen.card < 256`, leaving `247` unused bytes) and an element `v ∈ seen` such that
`paperMutationStep seen v ∈ seen`. -/
theorem exists_paperMutationStep_collision :
    ∃ (seen : Finset Byte) (v : Byte),
      seen.card < 256 ∧ v ∈ seen ∧ paperMutationStep seen v ∈ seen := by
  set v : Byte := 0
  set seen : Finset Byte := insert v (Finset.univ.image (byteFlipBit v))
  refine ⟨seen, v, ?_, Finset.mem_insert_self v _, ?_⟩
  · have hle : seen.card ≤ 1 + (Finset.univ : Finset (Fin 8)).card := by
      calc
        seen.card ≤ (Finset.univ.image (byteFlipBit v)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin 8)).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ = 1 + (Finset.univ : Finset (Fin 8)).card := Nat.add_comm _ _
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  · apply paperMutationStep_mem_of_even seen v (by decide)
    intro k
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-- Iterated linear probing modulo `256`: advances `byteAddOne` until finding a byte not in `seen`
(bounded by `fuel` steps). -/
def linearProbe (seen : Finset Byte) : ℕ → Byte → Byte
  | 0, v => v
  | fuel + 1, v => if v ∈ seen then linearProbe seen fuel (byteAddOne v) else v

private theorem byteAddOne_iterate_val (v : Byte) (t : ℕ) :
    (byteAddOne^[t] v).val = (v.val + t) % 256 := by
  induction t with
  | zero =>
    simp [Nat.mod_eq_of_lt v.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change ((byteAddOne^[t] v).val + 1) % 256 = (v.val + (t + 1)) % 256
    rw [ih]
    omega

private theorem linearProbe_not_mem_of_exists (seen : Finset Byte) :
    ∀ (fuel : ℕ) (v : Byte), (∃ t ≤ fuel, byteAddOne^[t] v ∉ seen) →
      linearProbe seen fuel v ∉ seen
  | 0, v, ⟨t, ht, hnot⟩ => by
      have ht0 : t = 0 := by omega
      subst ht0
      simpa [linearProbe] using hnot
  | fuel + 1, v, ⟨t, ht, hnot⟩ => by
      simp only [linearProbe]
      split_ifs with hv
      · cases t with
        | zero =>
          simp only [Function.iterate_zero, id_eq] at hnot
          exact absurd hv hnot
        | succ t' =>
          apply linearProbe_not_mem_of_exists seen fuel (byteAddOne v)
          refine ⟨t', by omega, ?_⟩
          rwa [← Function.iterate_succ_apply]
      · exact hv

/-- Sharp bijectivity-restoring mutation step: try the 8 right-to-left single-bit flips first; if
all 8 collide with `seen`, run iterated `+ 1 (mod 256)` linear probing until an unused byte is
found. -/
def iteratedProbeRepair (seen : Finset Byte) (v : Byte) : Byte :=
  (bitFlipSearch seen v).getD (linearProbe seen 255 (byteAddOne v))

/-- **Sharp repair lemma**: whenever `seen.card < 256`, `iteratedProbeRepair seen v` is guaranteed
not to lie in `seen`. -/
theorem iteratedProbeRepair_not_mem {seen : Finset Byte} (hcard : seen.card < 256) (v : Byte) :
    iteratedProbeRepair seen v ∉ seen := by
  unfold iteratedProbeRepair
  cases h : bitFlipSearch seen v with
  | some w =>
    simpa only [Option.getD_some] using bitFlipSearch_not_mem h
  | none =>
    simp only [Option.getD_none]
    have hlt_univ : seen.card < (Finset.univ : Finset Byte).card := by
      simpa using hcard
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    apply linearProbe_not_mem_of_exists seen 255 (byteAddOne v)
    set start := byteAddOne v
    set t := (u.val + 256 - start.val) % 256
    refine ⟨t, by omega, ?_⟩
    have heq : byteAddOne^[t] start = u := by
      apply Fin.ext
      rw [byteAddOne_iterate_val]
      have huLt := u.isLt
      have hsLt := start.isLt
      omega
    rwa [heq]

/-- Sequential prefix state of repairing a byte lookup table `f : Byte → Byte` over `0, …, n - 1`:
keeps `f i` if unseen, otherwise replaces it with `iteratedProbeRepair seen (f i)`. -/
def repairSboxStep (f : Byte → Byte) : ℕ → Finset Byte × (Byte → Byte)
  | 0 => (∅, f)
  | n + 1 =>
      let (seen, g) := repairSboxStep f n
      if hn : n < 256 then
        let idx : Byte := ⟨n, hn⟩
        let val := if f idx ∈ seen then iteratedProbeRepair seen (f idx) else f idx
        (insert val seen, Function.update g idx val)
      else
        (seen, g)

/-- Full bijective repair of an arbitrary `8`-bit byte lookup table `f : Byte → Byte`. -/
def repairSboxBijective (f : Byte → Byte) : Byte → Byte :=
  (repairSboxStep f 256).2

private theorem repairSboxStep_inv (f : Byte → Byte) :
    ∀ n ≤ 256,
      (repairSboxStep f n).1.card = n ∧
      (∀ i : Byte, i.val < n → (repairSboxStep f n).2 i ∈ (repairSboxStep f n).1) ∧
      (∀ i j : Byte, i.val < n → j.val < n →
        (repairSboxStep f n).2 i = (repairSboxStep f n).2 j → i = j)
  | 0, _ => ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _),
      fun i _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, hle => by
      have ih := repairSboxStep_inv f n (by omega)
      have hn : n < 256 := by omega
      set seen := (repairSboxStep f n).1
      set g := (repairSboxStep f n).2
      set idx : Byte := ⟨n, hn⟩
      set val := if f idx ∈ seen then iteratedProbeRepair seen (f idx) else f idx
      have hnotmem : val ∉ seen := by
        dsimp only [val]
        split_ifs with hmem
        · exact iteratedProbeRepair_not_mem (by omega) (f idx)
        · exact hmem
      have hstep : repairSboxStep f (n + 1) = (insert val seen, Function.update g idx val) := by
        simp [repairSboxStep, hn, seen, g, idx, val]
      rw [hstep]
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnotmem, ih.1]
      · intro i hi
        by_cases heq : i = idx
        · subst heq
          simp
        · have hilt : i.val < n := by
            have hne : i.val ≠ n := fun h ↦ heq (Fin.ext h)
            omega
          rw [Function.update_of_ne heq]
          exact Finset.mem_insert_of_mem (ih.2.1 i hilt)
      · intro i j hi hj heq
        by_cases hi_idx : i = idx <;> by_cases hj_idx : j = idx
        · rw [hi_idx, hj_idx]
        · subst hi_idx
          have hjlt : j.val < n := by
            have hne : j.val ≠ n := fun h ↦ hj_idx (Fin.ext h)
            omega
          rw [Function.update_self, Function.update_of_ne hj_idx] at heq
          exact absurd (heq ▸ ih.2.1 j hjlt) hnotmem
        · subst hj_idx
          have hilt : i.val < n := by
            have hne : i.val ≠ n := fun h ↦ hi_idx (Fin.ext h)
            omega
          rw [Function.update_of_ne hi_idx, Function.update_self] at heq
          exact absurd (heq.symm ▸ ih.2.1 i hilt) hnotmem
        · have hilt : i.val < n := by
            have hne : i.val ≠ n := fun h ↦ hi_idx (Fin.ext h)
            omega
          have hjlt : j.val < n := by
            have hne : j.val ≠ n := fun h ↦ hj_idx (Fin.ext h)
            omega
          rw [Function.update_of_ne hi_idx, Function.update_of_ne hj_idx] at heq
          exact ih.2.2 i j hilt hjlt heq

/-- **Sharp bijective repair theorem (Section 3.3)**: for every input lookup table
`f : Byte → Byte` (such as a one-point crossover offspring), `repairSboxBijective f` is a genuine
bijection on `Byte`. -/
theorem repairSboxBijective_bijective (f : Byte → Byte) :
    Function.Bijective (repairSboxBijective f) := by
  have hinv := repairSboxStep_inv f 256 le_rfl
  have hinj : Function.Injective (repairSboxBijective f) := fun i j hij ↦
    hinv.2.2 i j i.isLt j.isLt hij
  exact Finite.injective_iff_bijective.mp hinj

/-! ### Appendix C: Algorithm `ReverseSbox(S-box)` -/

/-- Exact bijection between `16 × 16` table coordinates `(row, col)` and `Byte` (`0, …, 255`):
`value = row * 16 + col` and `(rowIS, colIS) = (value / 16, value % 16)` (Appendix C,
`paper.md:502–504`). -/
def gridToByte : Fin 16 × Fin 16 ≃ Byte where
  toFun p := ⟨p.1.val * 16 + p.2.val, by omega⟩
  invFun b := (⟨b.val / 16, by omega⟩, ⟨b.val % 16, by omega⟩)
  left_inv p := by
    ext
    · change (p.1.val * 16 + p.2.val) / 16 = p.1.val
      omega
    · change (p.1.val * 16 + p.2.val) % 16 = p.2.val
      omega
  right_inv b := by
    apply Fin.ext
    change b.val / 16 * 16 + b.val % 16 = b.val
    omega

/-- A `16 × 16` table of bytes representing an `8`-bit S-box (Tables 1a–1c, Appendix B–C). -/
abbrev SBoxGrid16 : Type := Fin 16 → Fin 16 → Byte

/-- View a `16 × 16` byte grid as a byte function `Byte → Byte`. -/
def sboxGrid16ToByteFun (g : SBoxGrid16) : Byte → Byte :=
  fun b ↦ g (gridToByte.symm b).1 (gridToByte.symm b).2

/-- View a byte function `Byte → Byte` as a `16 × 16` byte grid. -/
def byteFunToSBoxGrid16 (f : Byte → Byte) : SBoxGrid16 :=
  fun r c ↦ f (gridToByte (r, c))

/-- Single assignment step of Appendix C `ReverseSbox` (`paper.md:502–505`). -/
def reverseSboxWrite (sbox : SBoxGrid16) (acc : SBoxGrid16) (p : Fin 16 × Fin 16) : SBoxGrid16 :=
  let v := sbox p.1 p.2
  let rowIS : Fin 16 := ⟨v.val / 16, by omega⟩
  let colIS : Fin 16 := ⟨v.val % 16, by omega⟩
  let value : Byte := gridToByte p
  fun r c ↦ if r = rowIS ∧ c = colIS then value else acc r c

/-- Row-major enumeration of all `256` cells `(row, col)` of a `16 × 16` grid. -/
def gridCells16 : List (Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun r ↦ (List.finRange 16).map fun c ↦ (r, c)

/-- Algorithm `ReverseSbox(S-box)` (Appendix C, `paper.md:496–509`): initializes a `16 × 16` array
and executes the nested `row, col ∈ 0..15` loop writing
`ReverseSbox[sbox[r][c] / 16][sbox[r][c] % 16] := r * 16 + c`. -/
def reverseSboxGrid (sbox : SBoxGrid16) : SBoxGrid16 :=
  gridCells16.foldl (reverseSboxWrite sbox) (fun _ _ ↦ 0)

private theorem mem_gridCells16 (p : Fin 16 × Fin 16) : p ∈ gridCells16 := by
  unfold gridCells16
  rw [List.mem_flatMap]
  refine ⟨p.1, List.mem_finRange p.1, ?_⟩
  rw [List.mem_map]
  exact ⟨p.2, List.mem_finRange p.2, rfl⟩

private theorem reverseSboxWrite_eq_of_eq (sbox acc : SBoxGrid16) (p : Fin 16 × Fin 16) :
    reverseSboxWrite sbox acc p (gridToByte.symm (sbox p.1 p.2)).1
      (gridToByte.symm (sbox p.1 p.2)).2 = gridToByte p := by
  simp [reverseSboxWrite, gridToByte]

private theorem reverseSboxWrite_eq_of_ne (sbox acc : SBoxGrid16) (p q : Fin 16 × Fin 16)
    (hne : gridToByte.symm (sbox p.1 p.2) ≠ q) :
    reverseSboxWrite sbox acc p q.1 q.2 = acc q.1 q.2 := by
  unfold reverseSboxWrite
  have hnot : ¬ (q.1 = ⟨(sbox p.1 p.2).val / 16, by omega⟩ ∧
      q.2 = ⟨(sbox p.1 p.2).val % 16, by omega⟩) := by
    intro h
    apply hne
    apply Prod.ext
    · exact h.1.symm
    · exact h.2.symm
  simp [hnot]

private theorem foldl_reverseSboxWrite_of_inj (sbox : SBoxGrid16)
    (hinj : Function.Injective (sboxGrid16ToByteFun sbox)) :
    ∀ (l : List (Fin 16 × Fin 16)) (acc : SBoxGrid16) (p : Fin 16 × Fin 16),
      p ∈ l →
      (l.foldl (reverseSboxWrite sbox) acc)
        (gridToByte.symm (sbox p.1 p.2)).1 (gridToByte.symm (sbox p.1 p.2)).2 =
        gridToByte p
  | [], _, _, hp => absurd hp List.not_mem_nil
  | hd :: tl, acc, p, hp => by
      rw [List.foldl_cons]
      by_cases hmem : p ∈ tl
      · exact foldl_reverseSboxWrite_of_inj sbox hinj tl (reverseSboxWrite sbox acc hd) p hmem
      · have hphd : p = hd := by
          rcases List.mem_cons.mp hp with rfl | h
          · rfl
          · exact absurd h hmem
        subst hphd
        have hpres :
            ∀ (m : List (Fin 16 × Fin 16)) (a : SBoxGrid16),
              p ∉ m →
              (m.foldl (reverseSboxWrite sbox) a)
                (gridToByte.symm (sbox p.1 p.2)).1 (gridToByte.symm (sbox p.1 p.2)).2 =
                a (gridToByte.symm (sbox p.1 p.2)).1 (gridToByte.symm (sbox p.1 p.2)).2 := by
          intro m
          induction m with
          | nil => intro a _; rfl
          | cons x xs ih =>
            intro a hpx
            rw [List.foldl_cons, ih _ (fun h ↦ hpx (List.mem_cons_of_mem x h))]
            apply reverseSboxWrite_eq_of_ne sbox a x (gridToByte.symm (sbox p.1 p.2))
            intro hEq
            have hs : sbox x.1 x.2 = sbox p.1 p.2 := gridToByte.symm.injective hEq
            have hgb : gridToByte x = gridToByte p := hinj (by
              simpa [sboxGrid16ToByteFun] using hs)
            have hxp : p = x := (gridToByte.injective hgb).symm
            exact hpx (hxp ▸ List.mem_cons_self)
        rw [hpres tl _ hmem, reverseSboxWrite_eq_of_eq]

/-- **Appendix C `ReverseSbox` Left-Inverse Theorem**: for every bijective `16 × 16` S-box,
`ReverseSbox` satisfies `ReverseSbox(S(x)) = x` for all `x : Byte`. -/
theorem reverseSboxGrid_left_inv (sbox : SBoxGrid16)
    (hbij : Function.Bijective (sboxGrid16ToByteFun sbox)) (x : Byte) :
    sboxGrid16ToByteFun (reverseSboxGrid sbox) (sboxGrid16ToByteFun sbox x) = x := by
  set p := gridToByte.symm x
  have hx : gridToByte p = x := gridToByte.apply_symm_apply x
  have hval := foldl_reverseSboxWrite_of_inj sbox hbij.1 gridCells16 (fun _ _ ↦ 0) p
    (mem_gridCells16 p)
  simpa [sboxGrid16ToByteFun, reverseSboxGrid, p, hx] using hval

/-- **Appendix C `ReverseSbox` Right-Inverse Theorem**: for every bijective `16 × 16` S-box,
`S(ReverseSbox(y)) = y` for all `y : Byte`. -/
theorem reverseSboxGrid_right_inv (sbox : SBoxGrid16)
    (hbij : Function.Bijective (sboxGrid16ToByteFun sbox)) (y : Byte) :
    sboxGrid16ToByteFun sbox (sboxGrid16ToByteFun (reverseSboxGrid sbox) y) = y := by
  obtain ⟨x, rfl⟩ := hbij.2 y
  rw [reverseSboxGrid_left_inv sbox hbij x]

/-- For every bijective `16 × 16` S-box, `ReverseSbox` is itself bijective. -/
theorem reverseSboxGrid_bijective (sbox : SBoxGrid16)
    (hbij : Function.Bijective (sboxGrid16ToByteFun sbox)) :
    Function.Bijective (sboxGrid16ToByteFun (reverseSboxGrid sbox)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨sboxGrid16ToByteFun sbox, reverseSboxGrid_right_inv sbox hbij,
      reverseSboxGrid_left_inv sbox hbij⟩

/-- **Appendix C `ReverseSbox` Involution Theorem**: applying `ReverseSbox` twice to any bijective
`16 × 16` S-box recovers the original S-box identically. -/
theorem reverseSboxGrid_involutive (sbox : SBoxGrid16)
    (hbij : Function.Bijective (sboxGrid16ToByteFun sbox)) :
    reverseSboxGrid (reverseSboxGrid sbox) = sbox := by
  have hrev := reverseSboxGrid_bijective sbox hbij
  funext r c
  have h1 := reverseSboxGrid_left_inv (reverseSboxGrid sbox) hrev (sbox r c)
  have h2 := reverseSboxGrid_left_inv sbox hbij (gridToByte (r, c))
  simp only [sboxGrid16ToByteFun, Equiv.symm_apply_apply] at h1 h2
  rw [h2] at h1
  simpa only [Equiv.symm_apply_apply] using h1

/-- Necessity of bijectivity for `ReverseSbox`: on the constant zero `16 × 16` grid, every step
overwrites cell `(0, 0)`, so `ReverseSbox` writes the last cell index (`255 ≠ 0`) into `(0, 0)`
and fails to invert `0`. -/
theorem reverseSboxGrid_not_left_inv_of_const :
    sboxGrid16ToByteFun (reverseSboxGrid (fun _ _ ↦ (0 : Byte)))
      (sboxGrid16ToByteFun (fun _ _ ↦ (0 : Byte)) 0) ≠ 0 := by
  have hfold :
      ∀ (l : List (Fin 16 × Fin 16)) (acc : SBoxGrid16) (p : Fin 16 × Fin 16),
        ((l ++ [p]).foldl (reverseSboxWrite (fun _ _ ↦ (0 : Byte))) acc) 0 0 = gridToByte p := by
    intro l acc p
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [reverseSboxWrite]
  have hlast : ∃ pre : List (Fin 16 × Fin 16), gridCells16 = pre ++ [(15, 15)] := by
    have hfin16 : ∃ l : List (Fin 16), List.finRange 16 = l ++ [(15 : Fin 16)] :=
      ⟨(List.finRange 16).dropLast, by decide⟩
    obtain ⟨l, hl⟩ := hfin16
    refine ⟨(l.flatMap fun r ↦ (l ++ [(15 : Fin 16)]).map fun c ↦ (r, c)) ++
        l.map fun c ↦ ((15 : Fin 16), c), ?_⟩
    unfold gridCells16
    conv_lhs => rw [hl]
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  obtain ⟨pre, hpre⟩ := hlast
  have hval : reverseSboxGrid (fun _ _ ↦ (0 : Byte)) 0 0 = gridToByte (15, 15) := by
    unfold reverseSboxGrid
    rw [hpre]
    exact hfold pre (fun _ _ ↦ 0) (15, 15)
  have h0 : gridToByte.symm (0 : Byte) = (0, 0) := by
    apply Prod.ext <;> rfl
  simp only [sboxGrid16ToByteFun, h0, hval]
  decide

/-! ### Section 4.6: 16-Round RGB SPN Image Encryption, NPCR, and UACI -/

/-- An RGB color image frame of `pixels` pixels per channel (`Fin 3` indexing R, G, B channels),
built directly on `Cslib.Crypto.SPN.SPNState`. -/
abbrev RGBFrame (pixels : ℕ) : Type := Fin 3 → SPNState pixels (BitString 8)

/-- One round of a single-channel image SPN (Section 4.6, Steps 2–4, `paper.md:320–323`):
key XOR (`spnKeyMixEquiv`), parallel byte S-box substitution (`spnSubstituteEquiv`), and
P-box diffusion (`mixLayer`), directly instantiating `Cslib.Crypto.SPN.spnRoundEquiv`. -/
def imageSpnRound {pixels : ℕ} (sbox : BijectiveSBox 8)
    (pbox : Equiv.Perm (SPNState pixels (BitString 8)))
    (subkey : SPNState pixels (BitString 8)) :
    Equiv.Perm (SPNState pixels (BitString 8)) :=
  spnRoundEquiv (fun _ ↦ sbox) pbox subkey

/-- Single-round forward evaluation (Steps 2–4). -/
theorem imageSpnRound_apply {pixels : ℕ} (sbox : BijectiveSBox 8)
    (pbox : Equiv.Perm (SPNState pixels (BitString 8)))
    (subkey state : SPNState pixels (BitString 8)) :
    imageSpnRound sbox pbox subkey state =
      pbox (spnSubstituteEquiv (fun _ ↦ sbox) (state + subkey)) := by
  rfl

/-- Single-round decryption evaluation: invert `pbox`, apply `sbox.symm` (`ReverseSbox`) to every
pixel, and XOR with `subkey`. -/
theorem imageSpnRound_symm_apply {pixels : ℕ} (sbox : BijectiveSBox 8)
    (pbox : Equiv.Perm (SPNState pixels (BitString 8)))
    (subkey state : SPNState pixels (BitString 8)) :
    (imageSpnRound sbox pbox subkey).symm state =
      spnSubstituteEquiv (fun _ ↦ sbox.symm) (pbox.symm state) + subkey := by
  rw [imageSpnRound, spnRoundEquiv_symm_apply]
  funext i j
  simp only [Pi.sub_apply, Pi.add_apply]
  cases (sbox.symm (pbox.symm state i) j) <;> cases (subkey i j) <;> rfl

/-- Multi-round single-channel SPN allowing round-dependent S-boxes `Sbox_i`, P-boxes `P-box_i`,
and subkeys `subkey_i` (Section 4.6, Step 5, `paper.md:324`). -/
def spnRoundsDependent {pixels : ℕ}
    (rounds : List (BijectiveSBox 8 × Equiv.Perm (SPNState pixels (BitString 8)) ×
      SPNState pixels (BitString 8))) :
    Equiv.Perm (SPNState pixels (BitString 8)) :=
  rounds.foldl (fun acc r ↦ acc.trans (imageSpnRound r.1 r.2.1 r.2.2)) (Equiv.refl _)

/-- When `sbox` and `pbox` are fixed across rounds, `spnRoundsDependent` coincides identically with
`Cslib.Crypto.SPN.spnRoundsEquiv`. -/
theorem spnRoundsDependent_eq_spnRoundsEquiv {pixels : ℕ} (sbox : BijectiveSBox 8)
    (pbox : Equiv.Perm (SPNState pixels (BitString 8)))
    (subkeys : List (SPNState pixels (BitString 8))) :
    spnRoundsDependent (subkeys.map fun k ↦ (sbox, pbox, k)) =
      spnRoundsEquiv (fun _ ↦ sbox) pbox subkeys := by
  have hgen :
      ∀ (e : Equiv.Perm (SPNState pixels (BitString 8)))
        (ks : List (SPNState pixels (BitString 8))),
        (ks.map fun k ↦ (sbox, pbox, k)).foldl
          (fun acc r ↦ acc.trans (imageSpnRound r.1 r.2.1 r.2.2)) e =
        ks.foldl (fun acc k ↦ acc.trans (spnRoundEquiv (fun _ ↦ sbox) pbox k)) e := by
    intro e ks
    induction ks generalizing e with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih _
  exact hgen (Equiv.refl _) subkeys

/-- Full 16-round RGB Substitution–Permutation Network image encryption (Section 4.6, Steps 1–6,
`paper.md:318–325`): applies 16 rounds of `imageSpnRound` independently to the R, G, and B
channels and recombines them into an encrypted `RGBFrame`. -/
def rgbSpn16Encrypt {pixels : ℕ}
    (sboxes : Fin 3 → Fin 16 → BijectiveSBox 8)
    (pboxes : Fin 3 → Fin 16 → Equiv.Perm (SPNState pixels (BitString 8)))
    (subkeys : Fin 3 → Fin 16 → SPNState pixels (BitString 8)) :
    Equiv.Perm (RGBFrame pixels) :=
  Equiv.piCongrRight fun ch ↦
    spnRoundsDependent (List.ofFn fun i : Fin 16 ↦ (sboxes ch i, pboxes ch i, subkeys ch i))

/-- **Section 4.6 Invertibility Theorem**: the 16-round RGB SPN image encryption algorithm is a
bijection on `RGBFrame pixels`, with exact lossless decryption. -/
theorem rgbSpn16Encrypt_bijective {pixels : ℕ}
    (sboxes : Fin 3 → Fin 16 → BijectiveSBox 8)
    (pboxes : Fin 3 → Fin 16 → Equiv.Perm (SPNState pixels (BitString 8)))
    (subkeys : Fin 3 → Fin 16 → SPNState pixels (BitString 8)) :
    Function.Bijective (rgbSpn16Encrypt sboxes pboxes subkeys) :=
  (rgbSpn16Encrypt sboxes pboxes subkeys).bijective

/-- Number of Pixels Change Rate (NPCR, percentage in `[0, 100]`) between two `N`-pixel `8`-bit
channel images (Section 4.6, `paper.md:326`). -/
noncomputable def npcr {N : ℕ} (c₁ c₂ : Fin N → Byte) : ℝ :=
  100 * (#(Finset.univ.filter fun i : Fin N ↦ c₁ i ≠ c₂ i) : ℝ) / (N : ℝ)

/-- Unified Average Changing Intensity (UACI, percentage in `[0, 100]`) between two `N`-pixel
`8`-bit channel images (Section 4.6, `paper.md:326`). -/
noncomputable def uaci {N : ℕ} (c₁ c₂ : Fin N → Byte) : ℝ :=
  100 * (∑ i : Fin N, (Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) : ℝ)) / (255 * (N : ℝ))

/-- `npcr` is always nonnegative. -/
theorem npcr_nonneg {N : ℕ} (c₁ c₂ : Fin N → Byte) : 0 ≤ npcr c₁ c₂ := by
  unfold npcr
  positivity

/-- `npcr` is at most `100` (for `1 ≤ N`). -/
theorem npcr_le_hundred {N : ℕ} (hN : 1 ≤ N) (c₁ c₂ : Fin N → Byte) : npcr c₁ c₂ ≤ 100 := by
  unfold npcr
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [div_le_iff₀ hNpos]
  have hcard : #(Finset.univ.filter fun i : Fin N ↦ c₁ i ≠ c₂ i) ≤ N := by
    simpa using Finset.card_le_card (Finset.filter_subset (fun i : Fin N ↦ c₁ i ≠ c₂ i) Finset.univ)
  have hcardR : (#(Finset.univ.filter fun i : Fin N ↦ c₁ i ≠ c₂ i) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- For `1 ≤ N`, `npcr c₁ c₂ = 0` iff the two channel images are identical. -/
theorem npcr_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (c₁ c₂ : Fin N → Byte) :
    npcr c₁ c₂ = 0 ↔ c₁ = c₂ := by
  have hNne : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact this.ne'
  unfold npcr
  rw [div_eq_zero_iff, or_iff_left hNne, mul_eq_zero, or_iff_right (by norm_num : (100 : ℝ) ≠ 0),
    Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · intro h i _
    rw [h]
    exact not_not.mpr rfl

/-- `npcr` is symmetric. -/
theorem npcr_symm {N : ℕ} (c₁ c₂ : Fin N → Byte) : npcr c₁ c₂ = npcr c₂ c₁ := by
  unfold npcr
  have hfilt :
      (Finset.univ.filter fun i : Fin N ↦ c₁ i ≠ c₂ i) =
        Finset.univ.filter fun i : Fin N ↦ c₂ i ≠ c₁ i := by
    ext i
    simp [ne_comm]
  rw [hfilt]

/-- `uaci` is always nonnegative. -/
theorem uaci_nonneg {N : ℕ} (c₁ c₂ : Fin N → Byte) : 0 ≤ uaci c₁ c₂ := by
  unfold uaci
  exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
    (by positivity)

/-- `uaci` is always bounded above by `npcr` (since every nonzero pixel difference is at most
`255`). -/
theorem uaci_le_npcr {N : ℕ} (c₁ c₂ : Fin N → Byte) : uaci c₁ c₂ ≤ npcr c₁ c₂ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [uaci, npcr]
  · unfold uaci npcr
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsum :
        ∑ i : Fin N, (Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) : ℝ) ≤
          255 * (#(Finset.univ.filter fun i : Fin N ↦ c₁ i ≠ c₂ i) : ℝ) := by
      have hcard :
          255 * (#(Finset.univ.filter fun i : Fin N ↦ c₁ i ≠ c₂ i) : ℝ) =
            ∑ i : Fin N, if c₁ i ≠ c₂ i then (255 : ℝ) else 0 := by
        rw [← Finset.sum_boole, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      rw [hcard]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hne
      · have h1 := (c₁ i).isLt
        have h2 := (c₂ i).isLt
        have hle : Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 255 := by omega
        exact_mod_cast hle
      · push Not at hne
        rw [hne, sub_self, Int.natAbs_zero, Nat.cast_zero]
    rw [div_le_div_iff₀ (by positivity) hNpos]
    nlinarith

/-- `uaci` is at most `100` (for `1 ≤ N`). -/
theorem uaci_le_hundred {N : ℕ} (hN : 1 ≤ N) (c₁ c₂ : Fin N → Byte) : uaci c₁ c₂ ≤ 100 :=
  (uaci_le_npcr c₁ c₂).trans (npcr_le_hundred hN c₁ c₂)

/-- `uaci` is symmetric. -/
theorem uaci_symm {N : ℕ} (c₁ c₂ : Fin N → Byte) : uaci c₁ c₂ = uaci c₂ c₁ := by
  unfold uaci
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have habs : Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) = Int.natAbs ((c₂ i : ℤ) - (c₁ i : ℤ)) := by
    rw [← Int.natAbs_neg, neg_sub]
  rw [habs]

private theorem card_ne_fin (N : ℕ) :
    #(Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2) = N * (N - 1) := by
  have hdiag : #(Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2) = N := by
    have hbij :
        #(Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2) =
          #(Finset.univ : Finset (Fin N)) := by
      refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro b _
        exact ⟨(b, b), by simp, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have htot :
      #(Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2) +
        #(Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2) =
          #(Finset.univ : Finset (Fin N × Fin N)) := by
    have hdisj :
        Disjoint
          (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2)
          (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    have hunion :
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2) ∪
          (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2) = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (p.1 = p.2)
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
  cases N with
  | zero => simp at htot ⊢
  | succ k =>
    simp only [Nat.add_sub_cancel]
    nlinarith

/-- **Ideal Uniform Random NPCR Expectation**: for two independent uniform `8`-bit pixels, the
exact expected NPCR percentage is `255 / 256 * 100 = 99.609375%` (matching the ~99.6% benchmark in
Section 4.6, Table 5, `paper.md:326–348`). -/
theorem ideal_uniform_npcr :
    100 * (#(Finset.univ.filter fun p : Byte × Byte ↦ p.1 ≠ p.2) : ℝ) / (256 * 256 : ℝ) =
      25500 / 256 := by
  have hcard : #(Finset.univ.filter fun p : Byte × Byte ↦ p.1 ≠ p.2) = 256 * 255 :=
    card_ne_fin (2 ^ 8)
  rw [hcard]
  norm_num

/-- **Ideal Uniform Random UACI Expectation**: for two independent uniform `8`-bit pixels, the
exact expected UACI percentage is `(256² - 1) / (3 * 255 * 256) * 100 = 25700 / 768 ≈ 33.46354%`
(matching the ~33.5% benchmark in Section 4.6, Table 5, `paper.md:326–348`). -/
theorem ideal_uniform_uaci :
    100 * (∑ p : Byte × Byte, (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) : ℝ)) /
      (255 * (256 * 256 : ℝ)) = 25700 / 768 := by
  -- Prove exact closed form `3 * ∑_{a, b < n} |a - b| = n * (n - 1) * (n + 1)` by induction!
  have hsum_nat : ∀ n : ℕ,
      3 * ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, Int.natAbs ((a : ℤ) - (b : ℤ)) =
        n * (n - 1) * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hrow : ∀ k : ℕ, 2 * ∑ b ∈ Finset.range k, (k - b) = k * (k + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ, show r + 1 - r = 1 by omega]
          have hshift :
              ∑ b ∈ Finset.range r, (r + 1 - b) =
                (∑ b ∈ Finset.range r, (r - b)) + r := by
            have h1 :
                ∑ b ∈ Finset.range r, (r + 1 - b) =
                  ∑ b ∈ Finset.range r, ((r - b) + 1) := by
              refine Finset.sum_congr rfl fun b hb ↦ ?_
              have hlt := Finset.mem_range.mp hb
              omega
            rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              mul_one]
          rw [hshift]
          nlinarith
      rw [Finset.sum_range_succ]
      have hsplit :
          ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range (m + 1), Int.natAbs ((a : ℤ) - (b : ℤ)) =
            (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, Int.natAbs ((a : ℤ) - (b : ℤ))) +
              ∑ a ∈ Finset.range m, (m - a) := by
        simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hlt := Finset.mem_range.mp ha
        omega
      have hlast :
          ∑ b ∈ Finset.range (m + 1), Int.natAbs ((m : ℤ) - (b : ℤ)) =
            ∑ b ∈ Finset.range m, (m - b) := by
        rw [Finset.sum_range_succ, sub_self, Int.natAbs_zero, add_zero]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hlt := Finset.mem_range.mp hb
        omega
      rw [hsplit, hlast]
      have hrowm := hrow m
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        nlinarith
  have h256 := hsum_nat 256
  have hfin_eq :
      (∑ p : Byte × Byte, Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ))) =
        ∑ a ∈ Finset.range 256, ∑ b ∈ Finset.range 256, Int.natAbs ((a : ℤ) - (b : ℤ)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b : Byte, Int.natAbs ((a : ℤ) - (b.val : ℤ))) 256]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact Fin.sum_univ_eq_sum_range (fun b ↦ Int.natAbs ((a : ℤ) - (b : ℤ))) 256
  have hval : (∑ p : Byte × Byte, Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ))) = 5592320 := by
    rw [hfin_eq]
    omega
  have hvalR :
      (∑ p : Byte × Byte, (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) : ℝ)) = 5592320 := by
    rw [← Nat.cast_sum, hval]
    norm_num
  rw [hvalR]
  norm_num

end Papers.arxiv_2206_09424
