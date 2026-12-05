module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.XSLPMachineDyck
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact Mixed-Radix Encoding of Stackless `AROSM` Configurations

This module implements a bijective mixed-radix natural-number encoding of stackless configurations
of a fixed finite-state `M : AROSM k State` within working space `S` on inputs of length `n`:

* `cfgCount Q k n S := (Q + 1) * (n + 2) * ((2 * S + 1) * 3 ^ (2 * S + 1)) ^ k`.
* `SupportedIn S c`: all work-tape heads satisfy `|workTapePos i| ≤ S` and all cells outside
  `[-S, S]` are blank.
* `encodeCfg` / `decodeCfg`: exact bijection between `SupportedIn S` stackless configurations and
  `ℕ < cfgCount Q k n S`.
* `compactStateKind`, `compactStep`, `compactFinalIndex`: exact arithmetic step and final-index
  functions on compact codes, with exact correspondence to `AROSM.stepDet`, `AROSM.stepBranch`,
  and `AROSM.finalIndex`, plus the unconditional deterministic-chain bound
  `ForallCompTree.detPrefixLen_lt_cfgCount`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

public section

/-! ### Base-3 digit primitives and mixed-radix configuration dimensions -/

/-- Symbol code for `Option Bool`: `none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`. -/
@[expose] def symCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

theorem symCode_none : symCode none = 0 := rfl
theorem symCode_false : symCode (some false) = 1 := rfl
theorem symCode_true : symCode (some true) = 2 := rfl

/-- Inverse of `symCode` on `{0, 1, 2}`. -/
@[expose] def symDecode : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

theorem symDecode_symCode (o : Option Bool) : symDecode (symCode o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

theorem symCode_lt_three (o : Option Bool) : symCode o < 3 := by
  cases o with
  | none => decide
  | some b => cases b <;> decide

theorem symCode_symDecode {d : ℕ} (hd : d < 3) : symCode (symDecode d) = d := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | d + 3 => omega

/-- Base-3 digit `p` of `v`. -/
@[expose] def base3Get (v p : ℕ) : ℕ :=
  (v / 3 ^ p) % 3

theorem base3Get_eq (v p : ℕ) :
    base3Get v p = ((v / 3 ^ p) % 3) := rfl

/-- Replaces base-3 digit `p` of `v` with `d` (`0 ≤ d < 3`), without subtraction. -/
@[expose] def base3Update (v p d : ℕ) : ℕ :=
  let pow := 3 ^ p
  (v / (3 * pow)) * (3 * pow) + d * pow + v % pow

theorem base3Update_eq (v p d : ℕ) :
    base3Update v p d = (
  let pow := 3 ^ p
  (v / (3 * pow)) * (3 * pow) + d * pow + v % pow
    ) := rfl

theorem base3Update_lt {v p d m : ℕ} (hv : v < 3 ^ m) (hp : p < m) (hd : d < 3) :
    base3Update v p d < 3 ^ m := by
  unfold base3Update
  dsimp only
  have hpow_pos : 0 < 3 ^ p := Nat.pow_pos (by norm_num)
  have h3pow_pos : 0 < 3 * 3 ^ p := by omega
  have hsplit : 3 ^ m = 3 ^ (m - 1 - p) * (3 * 3 ^ p) := by
    rw [show 3 * 3 ^ p = 3 ^ (p + 1) by rw [pow_succ, mul_comm], ← pow_add]
    congr 1; omega
  have hq : v / (3 * 3 ^ p) < 3 ^ (m - 1 - p) := by
    rw [Nat.div_lt_iff_lt_mul h3pow_pos, ← hsplit]; exact hv
  have hrem : v % 3 ^ p < 3 ^ p := Nat.mod_lt v hpow_pos
  have hmid : d * 3 ^ p + v % 3 ^ p < 3 * 3 ^ p := by nlinarith
  have h1 : (v / (3 * 3 ^ p)) * (3 * 3 ^ p) + (3 * 3 ^ p) ≤ 3 ^ (m - 1 - p) * (3 * 3 ^ p) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
  rw [hsplit]; omega

theorem base3Get_base3Update_self {v p d : ℕ} (hd : d < 3) :
    base3Get (base3Update v p d) p = d := by
  unfold base3Get base3Update
  dsimp only
  have hpow_pos : 0 < 3 ^ p := Nat.pow_pos (by norm_num)
  have hrew : (v / (3 * 3 ^ p)) * (3 * 3 ^ p) + d * 3 ^ p + v % 3 ^ p =
      v % 3 ^ p + 3 ^ p * (3 * (v / (3 * 3 ^ p)) + d) := by ring
  rw [hrew, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt (Nat.mod_lt v hpow_pos), zero_add,
    Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hd

theorem base3Get_base3Update_ne {v p d j : ℕ} (hd : d < 3) (hne : j ≠ p) :
    base3Get (base3Update v p d) j = base3Get v j := by
  unfold base3Get base3Update
  dsimp only
  have hpow_pos : 0 < 3 ^ p := Nat.pow_pos (by norm_num)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiv : 3 ^ (j + 1) ∣ 3 ^ p := Nat.pow_dvd_pow 3 (by omega)
    obtain ⟨t, ht⟩ := hdiv
    have hmod_eq : ((v / (3 * 3 ^ p)) * (3 * 3 ^ p) + d * 3 ^ p + v % 3 ^ p) % 3 ^ (j + 1) =
        v % 3 ^ (j + 1) := by
      have hrew : (v / (3 * 3 ^ p)) * (3 * 3 ^ p) + d * 3 ^ p + v % 3 ^ p =
          v % 3 ^ p + 3 ^ (j + 1) * (t * (3 * (v / (3 * 3 ^ p)) + d)) := by
        rw [ht]; ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd v ⟨t, ht⟩]
    have hcalc (x : ℕ) : (x / 3 ^ j) % 3 = (x % 3 ^ (j + 1)) / 3 ^ j := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [hcalc, hcalc, hmod_eq]
  · have hdiv : 3 * 3 ^ p ∣ 3 ^ j := by
      rw [show 3 * 3 ^ p = 3 ^ (p + 1) by rw [pow_succ, mul_comm]]
      exact Nat.pow_dvd_pow 3 (by omega)
    obtain ⟨t, ht⟩ := hdiv
    have hrem_lt : d * 3 ^ p + v % 3 ^ p < 3 * 3 ^ p := by
      have := Nat.mod_lt v hpow_pos; nlinarith
    have hmul : 3 ^ j = (3 * 3 ^ p) * t := ht
    have hdiv_eq : ((v / (3 * 3 ^ p)) * (3 * 3 ^ p) + d * 3 ^ p + v % 3 ^ p) / 3 ^ j =
        v / 3 ^ j := by
      rw [hmul, ← Nat.div_div_eq_div_mul _ (3 * 3 ^ p) t, ← Nat.div_div_eq_div_mul _ (3 * 3 ^ p) t]
      congr 1
      have hrew : (v / (3 * 3 ^ p)) * (3 * 3 ^ p) + d * 3 ^ p + v % 3 ^ p =
          (d * 3 ^ p + v % 3 ^ p) + (3 * 3 ^ p) * (v / (3 * 3 ^ p)) := by ring
      rw [hrew, Nat.add_mul_div_left _ _ (by omega : 0 < 3 * 3 ^ p),
        Nat.div_eq_of_lt hrem_lt, zero_add]
    rw [hdiv_eq]

/-- Base-3 encoding of the `m` cells `0, ..., m - 1` of a symbol function `f : ℕ → Option Bool`. -/
@[expose] def encodeCells : ℕ → (ℕ → Option Bool) → ℕ
  | 0, _ => 0
  | m + 1, f => encodeCells m f + symCode (f m) * 3 ^ m

theorem encodeCells_lt (m : ℕ) (f : ℕ → Option Bool) : encodeCells m f < 3 ^ m := by
  induction m with
  | zero => simp [encodeCells]
  | succ m ih =>
    simp only [encodeCells, pow_succ]
    have h1 := symCode_lt_three (f m)
    nlinarith

theorem base3Get_encodeCells (m : ℕ) (f : ℕ → Option Bool) {j : ℕ} (hj : j < m) :
    base3Get (encodeCells m f) j = symCode (f j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [encodeCells]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · unfold base3Get
      have hdiv : 3 ^ (j + 1) ∣ 3 ^ m := Nat.pow_dvd_pow 3 (by omega)
      obtain ⟨t, ht⟩ := hdiv
      have hcalc (x : ℕ) : (x / 3 ^ j) % 3 = (x % 3 ^ (j + 1)) / 3 ^ j := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [hcalc, show encodeCells m f + symCode (f m) * 3 ^ m =
          encodeCells m f + 3 ^ (j + 1) * (symCode (f m) * t) by rw [ht]; ring,
        Nat.add_mul_mod_self_left, ← hcalc]
      exact ih hlt
    · unfold base3Get
      rw [mul_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num) : 0 < 3 ^ j),
        Nat.div_eq_of_lt (encodeCells_lt j f), zero_add]
      exact Nat.mod_eq_of_lt (symCode_lt_three (f j))

theorem encodeCells_base3Get {m v : ℕ} (hv : v < 3 ^ m) :
    encodeCells m (fun j => symDecode (base3Get v j)) = v := by
  induction m generalizing v with
  | zero => simp [encodeCells]; omega
  | succ m ih =>
    simp only [encodeCells]
    have h3m_pos : 0 < 3 ^ m := Nat.pow_pos (by norm_num)
    have hlo : v % 3 ^ m < 3 ^ m := Nat.mod_lt v h3m_pos
    have hhi : v / 3 ^ m < 3 := by
      rw [Nat.div_lt_iff_lt_mul h3m_pos]; simpa [pow_succ, mul_comm] using hv
    have hagree : encodeCells m (fun j => symDecode (base3Get v j)) =
        encodeCells m (fun j => symDecode (base3Get (v % 3 ^ m) j)) := by
      have haux : ∀ r, r ≤ m → encodeCells r (fun j => symDecode (base3Get v j)) =
          encodeCells r (fun j => symDecode (base3Get (v % 3 ^ m) j)) := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ r ihr =>
          intro hr
          simp only [encodeCells, ihr (by omega)]
          congr 2
          have hdiv : 3 ^ (r + 1) ∣ 3 ^ m := Nat.pow_dvd_pow 3 (by omega)
          have hcalc (x : ℕ) : base3Get x r = (x % 3 ^ (r + 1)) / 3 ^ r := by
            unfold base3Get; rw [pow_succ, Nat.mod_mul_right_div_self]
          rw [hcalc, hcalc, Nat.mod_mod_of_dvd v hdiv]
      exact haux m le_rfl
    rw [hagree, ih hlo]
    have htop : symCode (symDecode (base3Get v m)) = v / 3 ^ m := by
      rw [symCode_symDecode (by unfold base3Get; exact Nat.mod_lt _ (by norm_num))]
      unfold base3Get; exact Nat.mod_eq_of_lt hhi
    rw [htop, mul_comm, Nat.mod_add_div]

/-- Width of the active window `[-S, S]` on each work tape: `2 * S + 1`. -/
@[expose] def cfgW (S : ℕ) : ℕ := 2 * S + 1

theorem cfgW_eq (S : ℕ) :
    cfgW S = (2 * S + 1) := rfl

/-- Number of base-3 tape contents on `[-S, S]`: `3 ^ (2 * S + 1)`. -/
@[expose] def cfgP3 (S : ℕ) : ℕ := 3 ^ (2 * S + 1)

theorem cfgP3_eq (S : ℕ) :
    cfgP3 S = (3 ^ (2 * S + 1)) := rfl

/-- Number of `(headPos, tapeContent)` states for one work tape within excursion `S`. -/
@[expose] def cfgTBase (S : ℕ) : ℕ := cfgW S * cfgP3 S

theorem cfgTBase_eq (S : ℕ) :
    cfgTBase S = (cfgW S * cfgP3 S) := rfl

/-- Total number of stackless configurations of an `AROSM` with `Q` states, `k` work tapes, input
length `n`, and working space `S`. -/
@[expose] def cfgCount (Q k n S : ℕ) : ℕ :=
  (Q + 1) * (n + 2) * (cfgTBase S) ^ k

theorem cfgCount_eq (Q k n S : ℕ) :
    cfgCount Q k n S = ((Q + 1) * (n + 2) * (cfgTBase S) ^ k) := rfl

theorem cfgTBase_pos (S : ℕ) : 0 < cfgTBase S :=
  Nat.mul_pos (by unfold cfgW; omega) (Nat.pow_pos (by norm_num))

theorem cfgCount_pos (Q k n S : ℕ) : 0 < cfgCount Q k n S :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos Q) (by omega)) (Nat.pow_pos (cfgTBase_pos S))

/-! ### `SupportedIn` and bijective mixed-radix configuration encoding -/

/-- A configuration `c` is **supported in space `S`** if every work-tape head lies in `[-S, S]`
and every work-tape cell strictly outside `[-S, S]` is blank (`none`). -/
@[expose] def SupportedIn {k : ℕ} {State : Type} {input : List Bool} (S : ℕ)
    (c : Cfg k Bool State input) : Prop :=
  (∀ i : Fin k, (c.workTapePos i).natAbs ≤ S) ∧
  (∀ (i : Fin k) (z : ℤ), S < z.natAbs → c.workTapes i z = none)

theorem supportedIn_init {k : ℕ} {State : Type} (M : AROSM k State) (input : List Bool) (S : ℕ) :
    SupportedIn S (M.initCfg input) :=
  ⟨fun _ => by simp [AROSM.initCfg_eq], fun _ _ _ => rfl⟩

theorem SupportedIn.cfgSpace_le {k : ℕ} {State : Type} {input : List Bool} {S : ℕ}
    {c : Cfg k Bool State input} (h : SupportedIn S c) :
    AROSM.cfgSpace c ≤ S :=
  AROSM.cfgSpace_le_iff.mpr h.1

theorem SupportedIn.step_of_cfgSpace_le {k : ℕ} {State : Type} {input : List Bool} {S : ℕ}
    {c : Cfg k Bool State input} (h : SupportedIn S c) (act : Action k Bool State)
    (hsp : AROSM.cfgSpace (act.apply c) ≤ S) :
    SupportedIn S (act.apply c) := by
  refine ⟨AROSM.cfgSpace_le_iff.mp hsp, fun i z hz => ?_⟩
  simp only [Action.apply_workTapes]
  cases hw : (act.workTapes i).1 with
  | none => exact h.2 i z hz
  | some s =>
    have hne : z ≠ c.workTapePos i := by
      have hi := h.1 i; intro heq; subst heq; omega
    simp only [Function.update_of_ne hne]
    exact h.2 i z hz

/-- Mixed-radix encoding of one work tape `(t, pos)` supported in `[-S, S]`. -/
@[expose] def encodeOneTape (S : ℕ) (t : ℤ → Option Bool) (pos : ℤ) : ℕ :=
  (pos + (S : ℤ)).toNat + cfgW S * encodeCells (cfgW S) (fun j => t ((j : ℤ) - (S : ℤ)))

/-- Inverse of `encodeOneTape S` on `ℕ < cfgTBase S`. -/
@[expose] def decodeOneTape (S code : ℕ) : (ℤ → Option Bool) × ℤ :=
  let hp := code % cfgW S
  let cont := code / cfgW S
  (fun z => if z.natAbs ≤ S then symDecode (base3Get cont (z + (S : ℤ)).toNat) else none,
   (hp : ℤ) - (S : ℤ))

theorem encodeOneTape_lt {S : ℕ} {t : ℤ → Option Bool} {pos : ℤ} (hpos : pos.natAbs ≤ S) :
    encodeOneTape S t pos < cfgTBase S := by
  unfold encodeOneTape cfgTBase cfgP3 cfgW
  have h1 : (pos + (S : ℤ)).toNat < 2 * S + 1 := by omega
  have h2 : encodeCells (2 * S + 1) (fun j => t ((j : ℤ) - (S : ℤ))) < 3 ^ (2 * S + 1) :=
    encodeCells_lt _ _
  nlinarith

theorem decodeOneTape_encodeOneTape {S : ℕ} {t : ℤ → Option Bool} {pos : ℤ}
    (hpos : pos.natAbs ≤ S) (hsupp : ∀ z : ℤ, S < z.natAbs → t z = none) :
    decodeOneTape S (encodeOneTape S t pos) = (t, pos) := by
  have hhp : (pos + (S : ℤ)).toNat < cfgW S := by unfold cfgW; omega
  have hW_pos : 0 < cfgW S := by unfold cfgW; omega
  have hmod : encodeOneTape S t pos % cfgW S = (pos + (S : ℤ)).toNat := by
    unfold encodeOneTape; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhp]
  have hdiv : encodeOneTape S t pos / cfgW S =
      encodeCells (cfgW S) (fun j => t ((j : ℤ) - (S : ℤ))) := by
    unfold encodeOneTape
    rw [Nat.add_mul_div_left _ _ hW_pos, Nat.div_eq_of_lt hhp, zero_add]
  refine Prod.ext (funext fun z => ?_) ?_
  · simp only [decodeOneTape, hdiv]
    by_cases hz : z.natAbs ≤ S
    · simp only [hz, ↓reduceIte]
      have hj : (z + (S : ℤ)).toNat < cfgW S := by unfold cfgW; omega
      rw [base3Get_encodeCells _ _ hj, symDecode_symCode]
      congr 1; omega
    · simp only [hz, ↓reduceIte]
      exact (hsupp z (by omega)).symm
  · simp only [decodeOneTape, hmod]; omega

theorem encodeOneTape_decodeOneTape {S code : ℕ} (hcode : code < cfgTBase S) :
    encodeOneTape S (decodeOneTape S code).1 (decodeOneTape S code).2 = code := by
  have hW_pos : 0 < cfgW S := by unfold cfgW; omega
  have hcont : code / cfgW S < cfgP3 S := by
    rw [Nat.div_lt_iff_lt_mul hW_pos]; simpa [cfgTBase, mul_comm] using hcode
  unfold encodeOneTape decodeOneTape
  have hpos_eq : (((code % cfgW S : ℕ) : ℤ) - (S : ℤ) + (S : ℤ)).toNat = code % cfgW S := by
    omega
  rw [hpos_eq]
  have hcells_eq : encodeCells (cfgW S) (fun j =>
      if (((j : ℤ) - (S : ℤ)).natAbs ≤ S) then
        symDecode (base3Get (code / cfgW S) (((j : ℤ) - (S : ℤ)) + (S : ℤ)).toNat)
      else none) = encodeCells (cfgW S) (fun j => symDecode (base3Get (code / cfgW S) j)) := by
    have haux : ∀ m ≤ cfgW S, encodeCells m (fun j =>
        if (((j : ℤ) - (S : ℤ)).natAbs ≤ S) then
          symDecode (base3Get (code / cfgW S) (((j : ℤ) - (S : ℤ)) + (S : ℤ)).toNat)
        else none) = encodeCells m (fun j => symDecode (base3Get (code / cfgW S) j)) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        simp only [encodeCells, ih (by omega)]
        have hle : ((m : ℤ) - (S : ℤ)).natAbs ≤ S := by unfold cfgW at hm; omega
        have hidx : (((m : ℤ) - (S : ℤ)) + (S : ℤ)).toNat = m := by omega
        simp only [hle, ↓reduceIte, hidx]
    exact haux (cfgW S) le_rfl
  rw [hcells_eq, encodeCells_base3Get (by simpa [cfgP3, cfgW] using hcont), Nat.mod_add_div]

theorem decodeOneTape_supported {S code : ℕ} :
    ((decodeOneTape S code).2).natAbs ≤ S ∧
    ∀ z : ℤ, S < z.natAbs → (decodeOneTape S code).1 z = none := by
  have hhp : code % cfgW S < cfgW S := Nat.mod_lt code (by unfold cfgW; omega)
  refine ⟨by simp only [decodeOneTape]; unfold cfgW at hhp ⊢; omega, fun z hz => ?_⟩
  simp only [decodeOneTape, show ¬ z.natAbs ≤ S by omega, ↓reduceIte]

/-- Packs a vector of `m` tape codes (each `< B`) in base `B`. -/
@[expose] def packTapesAux (B : ℕ) : ∀ m : ℕ, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f => packTapesAux B m (fun i => f i.castSucc) + f (Fin.last m) * B ^ m

theorem packTapesAux_lt {B : ℕ} (hB : 0 < B) :
    ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, f i < B) → packTapesAux B m f < B ^ m
  | 0, _, _ => by simp [packTapesAux]
  | m + 1, f, hf => by
    simp only [packTapesAux, pow_succ]
    have h1 := packTapesAux_lt hB m (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last m)
    nlinarith

theorem unpack_packTapesAux {B : ℕ} (hB : 0 < B) :
    ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, f i < B) →
      ∀ i : Fin m, (packTapesAux B m f / B ^ i.1) % B = f i
  | 0, _, _, i => i.elim0
  | m + 1, f, hf, i => by
    simp only [packTapesAux]
    by_cases hlast : i.1 = m
    · have hi : i = Fin.last m := Fin.ext hlast
      subst hi
      simp only [Fin.val_last]
      rw [mul_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos hB),
        Nat.div_eq_of_lt (packTapesAux_lt hB m _ fun j => hf j.castSucc), zero_add]
      exact Nat.mod_eq_of_lt (hf (Fin.last m))
    · have hlt : i.1 < m := by omega
      let j : Fin m := ⟨i.1, hlt⟩
      have hi : i = j.castSucc := Fin.ext rfl
      rw [hi]
      have hdiv : B ^ (j.1 + 1) ∣ B ^ m := Nat.pow_dvd_pow B (by omega)
      obtain ⟨t, ht⟩ := hdiv
      have hcalc (x : ℕ) : (x / B ^ j.1) % B = (x % B ^ (j.1 + 1)) / B ^ j.1 := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [Fin.val_castSucc, hcalc,
        show packTapesAux B m (fun r => f r.castSucc) + f (Fin.last m) * B ^ m =
          packTapesAux B m (fun r => f r.castSucc) + B ^ (j.1 + 1) * (f (Fin.last m) * t) by
          rw [ht]; ring,
        Nat.add_mul_mod_self_left, ← hcalc]
      exact unpack_packTapesAux hB m (fun r => f r.castSucc) (fun r => hf r.castSucc) j

theorem packTapesAux_unpack {B : ℕ} (hB : 0 < B) :
    ∀ (m v : ℕ), v < B ^ m →
      packTapesAux B m (fun i => (v / B ^ i.1) % B) = v
  | 0, v, hv => by simp [packTapesAux] at hv ⊢; omega
  | m + 1, v, hv => by
    simp only [packTapesAux, Fin.val_castSucc, Fin.val_last]
    have hBm_pos : 0 < B ^ m := Nat.pow_pos hB
    have hlo : v % B ^ m < B ^ m := Nat.mod_lt v hBm_pos
    have hhi : v / B ^ m < B := by
      rw [Nat.div_lt_iff_lt_mul hBm_pos]; simpa [pow_succ, mul_comm] using hv
    have hagree : packTapesAux B m (fun i : Fin m => (v / B ^ i.1) % B) =
        packTapesAux B m (fun i : Fin m => ((v % B ^ m) / B ^ i.1) % B) := by
      congr 1; funext i
      have hdiv : B ^ (i.1 + 1) ∣ B ^ m := Nat.pow_dvd_pow B (by omega)
      have hcalc (x : ℕ) : (x / B ^ i.1) % B = (x % B ^ (i.1 + 1)) / B ^ i.1 := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [hcalc, hcalc, Nat.mod_mod_of_dvd v hdiv]
    rw [hagree, packTapesAux_unpack hB m (v % B ^ m) hlo, Nat.mod_eq_of_lt hhi, mul_comm,
      Nat.mod_add_div]

/-- Encodes a `SupportedIn S` stackless configuration of `M` into `ℕ < cfgCount Q k n S`. -/
@[expose] noncomputable def encodeCfg {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} (S : ℕ) (c : M.Config input) : ℕ :=
  let Q := Fintype.card State
  let eS := Fintype.equivFin State
  let st : ℕ := match c.state with | none => 0 | some q => (eS q).1 + 1
  let ip : ℕ := c.inputPos.1
  let tp : ℕ := packTapesAux (cfgTBase S) k
    (fun i => encodeOneTape S (c.workTapes i) (c.workTapePos i))
  st + (Q + 1) * (ip + (input.length + 2) * tp)

/-- Decodes a compact code `code < cfgCount Q k n S` together with an external stack `out` back to
an `M.Config input`. -/
@[expose] noncomputable def decodeCfg {k : ℕ} {State : Type} [Fintype State]
    (_M : AROSM k State) (input : List Bool) (S code : ℕ) (out : List Bool) :
    Cfg k Bool State input :=
  let Q := Fintype.card State
  let eS := Fintype.equivFin State
  let st := code % (Q + 1)
  let r1 := code / (Q + 1)
  let ip := r1 % (input.length + 2)
  let tp := r1 / (input.length + 2)
  { state := if h : 0 < st ∧ st ≤ Q then some (eS.symm ⟨st - 1, by omega⟩) else none
    inputPos := ⟨ip, Nat.mod_lt _ (by omega)⟩
    workTapes := fun i => (decodeOneTape S ((tp / (cfgTBase S) ^ i.1) % cfgTBase S)).1
    workTapePos := fun i => (decodeOneTape S ((tp / (cfgTBase S) ^ i.1) % cfgTBase S)).2
    output := out }

theorem encodeCfg_lt {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    {input : List Bool} {S : ℕ} {c : M.Config input} (h : SupportedIn S c) :
    encodeCfg M S c < cfgCount (Fintype.card State) k input.length S := by
  unfold encodeCfg cfgCount
  have hst : (match c.state with | none => 0 | some q => (Fintype.equivFin State q).1 + 1) <
      Fintype.card State + 1 := by
    cases c.state with
    | none => exact Nat.succ_pos _
    | some q => exact Nat.succ_lt_succ (Fintype.equivFin State q).isLt
  have hip : c.inputPos.1 < input.length + 2 := c.inputPos.isLt
  have htp : packTapesAux (cfgTBase S) k
      (fun i => encodeOneTape S (c.workTapes i) (c.workTapePos i)) < (cfgTBase S) ^ k :=
    packTapesAux_lt (cfgTBase_pos S) k _ fun i => encodeOneTape_lt (h.1 i)
  have hinner : c.inputPos.1 + (input.length + 2) * packTapesAux (cfgTBase S) k
      (fun i => encodeOneTape S (c.workTapes i) (c.workTapePos i)) <
      (input.length + 2) * (cfgTBase S) ^ k := by nlinarith
  nlinarith

theorem decodeCfg_supportedIn {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (input : List Bool) (S code : ℕ) (out : List Bool) :
    SupportedIn S (decodeCfg M input S code out) :=
  ⟨fun _ => decodeOneTape_supported.1, fun _ z hz => decodeOneTape_supported.2 z hz⟩

theorem decodeCfg_encodeCfg {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    {input : List Bool} {S : ℕ} {c : M.Config input} (h : SupportedIn S c) :
    decodeCfg M input S (encodeCfg M S c) c.output = c := by
  let eS := Fintype.equivFin State
  let st : ℕ := match c.state with | none => 0 | some q => (eS q).1 + 1
  let ip : ℕ := c.inputPos.1
  let tp : ℕ := packTapesAux (cfgTBase S) k
    (fun i => encodeOneTape S (c.workTapes i) (c.workTapePos i))
  have hst : st < Fintype.card State + 1 := by
    dsimp only [st]; cases c.state with
    | none => exact Nat.succ_pos _
    | some q => exact Nat.succ_lt_succ (eS q).isLt
  have hip : ip < input.length + 2 := c.inputPos.isLt
  have hmod1 : encodeCfg M S c % (Fintype.card State + 1) = st := by
    unfold encodeCfg; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hst]
  have hdiv1 : encodeCfg M S c / (Fintype.card State + 1) = ip + (input.length + 2) * tp := by
    unfold encodeCfg
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hst, zero_add]
  have hmod2 : (ip + (input.length + 2) * tp) % (input.length + 2) = ip := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  have hdiv2 : (ip + (input.length + 2) * tp) / (input.length + 2) = tp := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hip, zero_add]
  apply Cfg.ext
  · simp only [decodeCfg, hmod1]
    cases hc : c.state with
    | none => simp [st, hc]
    | some q =>
      have hq : (eS q).1 < Fintype.card State := (eS q).isLt
      have hst_eq : st = (eS q).1 + 1 := by simp [st, hc]
      simp [hst_eq, hq, eS]
  · exact Fin.ext (by simp only [decodeCfg, hdiv1, hmod2, ip])
  · funext i z
    simp only [decodeCfg, hdiv1, hdiv2]
    rw [unpack_packTapesAux (cfgTBase_pos S) k _ (fun j => encodeOneTape_lt (h.1 j)) i,
      decodeOneTape_encodeOneTape (h.1 i) (h.2 i)]
  · funext i
    simp only [decodeCfg, hdiv1, hdiv2]
    rw [unpack_packTapesAux (cfgTBase_pos S) k _ (fun j => encodeOneTape_lt (h.1 j)) i,
      decodeOneTape_encodeOneTape (h.1 i) (h.2 i)]
  · rfl

theorem encodeCfg_decodeCfg {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    {input : List Bool} {S code : ℕ} (hcode : code < cfgCount (Fintype.card State) k input.length S)
    (out : List Bool) :
    encodeCfg M S (decodeCfg M input S code out) = code := by
  have hst_lt : code % (Fintype.card State + 1) < Fintype.card State + 1 :=
    Nat.mod_lt code (Nat.succ_pos _)
  have hr1_lt : code / (Fintype.card State + 1) < (input.length + 2) * (cfgTBase S) ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
    simpa [cfgCount, mul_assoc, mul_comm, mul_left_comm] using hcode
  have htp_lt : code / (Fintype.card State + 1) / (input.length + 2) < (cfgTBase S) ^ k := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < input.length + 2)]
    simpa [mul_comm] using hr1_lt
  unfold encodeCfg decodeCfg
  dsimp only
  have hst_eq : (match (if h : 0 < code % (Fintype.card State + 1) ∧
        code % (Fintype.card State + 1) ≤ Fintype.card State then
      some ((Fintype.equivFin State).symm ⟨code % (Fintype.card State + 1) - 1, by omega⟩)
      else none) with
      | none => 0 | some q => (Fintype.equivFin State q).1 + 1) =
      code % (Fintype.card State + 1) := by
    by_cases h0 : code % (Fintype.card State + 1) = 0
    · simp [h0]
    · have hc : 0 < code % (Fintype.card State + 1) ∧
          code % (Fintype.card State + 1) ≤ Fintype.card State := ⟨by omega, by omega⟩
      simp only [hc, and_self, ↓reduceDIte, Equiv.apply_symm_apply]
      change code % (Fintype.card State + 1) - 1 + 1 = code % (Fintype.card State + 1)
      omega
  have htp_eq : packTapesAux (cfgTBase S) k (fun i =>
      encodeOneTape S
        (decodeOneTape S ((code / (Fintype.card State + 1) / (input.length + 2) /
          (cfgTBase S) ^ i.1) % cfgTBase S)).1
        (decodeOneTape S ((code / (Fintype.card State + 1) / (input.length + 2) /
          (cfgTBase S) ^ i.1) % cfgTBase S)).2) =
      code / (Fintype.card State + 1) / (input.length + 2) := by
    have hfn : (fun i : Fin k => encodeOneTape S
        (decodeOneTape S ((code / (Fintype.card State + 1) / (input.length + 2) /
          (cfgTBase S) ^ i.1) % cfgTBase S)).1
        (decodeOneTape S ((code / (Fintype.card State + 1) / (input.length + 2) /
          (cfgTBase S) ^ i.1) % cfgTBase S)).2) =
        (fun i : Fin k => (code / (Fintype.card State + 1) / (input.length + 2) /
          (cfgTBase S) ^ i.1) % cfgTBase S) := by
      funext i
      exact encodeOneTape_decodeOneTape (Nat.mod_lt _ (cfgTBase_pos S))
    rw [hfn]
    exact packTapesAux_unpack (cfgTBase_pos S) k _ htp_lt
  rw [hst_eq, htp_eq, Nat.mod_add_div, Nat.mod_add_div]

theorem encodeCfg_output_irrel {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    {input : List Bool} (S : ℕ) (c : M.Config input) (out : List Bool) :
    encodeCfg M S { c with output := out } = encodeCfg M S c := rfl

/-- Compact code of `M.initCfg input` in space `S`. -/
@[expose] noncomputable def compactInitCfg {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (n S : ℕ) : ℕ :=
  let Q := Fintype.card State
  let eS := Fintype.equivFin State
  let st := (eS M.q₀).1 + 1
  let tp := packTapesAux (cfgTBase S) k (fun _ => S)
  st + (Q + 1) * (1 + (n + 2) * tp)

theorem encodeCfg_init {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (input : List Bool) (S : ℕ) :
    encodeCfg M S (M.initCfg input) = compactInitCfg M input.length S := by
  unfold encodeCfg compactInitCfg; simp only [AROSM.initCfg_eq, cfg_init_eq]
  have h1 : (1 : Fin (input.length + 2)).1 = 1 :=
    Nat.mod_eq_of_lt (show 1 < input.length + 2 by omega)
  have h0 : ∀ m, encodeCells m (fun _ => (none : Option Bool)) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [encodeCells, symCode, ih]
  have htp : (fun _ : Fin k => encodeOneTape S (fun _ => none) 0) = fun _ => S := by
    funext _; unfold encodeOneTape; simp [h0]
  rw [h1, htp]

/-! ### Compact state kind, step transition, and final stack index -/

/-- State kind code of compact configuration `c`:
`0` = final (`none`), `1` = `det`, `2` = `exist`, `3` = `univ`. -/
@[expose] noncomputable def compactStateKind {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (c : ℕ) : ℕ :=
  let Q := Fintype.card State
  let eS := Fintype.equivFin State
  let st := c % (Q + 1)
  if h : 0 < st ∧ st ≤ Q then
    match M.kind (eS.symm ⟨st - 1, by omega⟩) with
    | .det => 1
    | .exist => 2
    | .univ => 3
  else 0

theorem compactStateKind_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State) (c : ℕ) :
    compactStateKind M c = (
  let Q := Fintype.card State
  let eS := Fintype.equivFin State
  let st := c % (Q + 1)
  if h : 0 < st ∧ st ≤ Q then
    match M.kind (eS.symm ⟨st - 1, by omega⟩) with
    | .det => 1
    | .exist => 2
    | .univ => 3
  else 0
    ) := rfl

theorem compactStateKind_encodeCfg {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    {input : List Bool} (S : ℕ) (c : M.Config input) :
    compactStateKind M (encodeCfg M S c) =
      match c.state with
      | none => 0
      | some q => match M.kind q with | .det => 1 | .exist => 2 | .univ => 3 := by
  unfold compactStateKind encodeCfg
  cases hc : c.state with
  | none => simp
  | some q =>
    have hq : (Fintype.equivFin State q).1 < Fintype.card State := (Fintype.equivFin State q).isLt
    have hmod : ((Fintype.equivFin State q).1 + 1 +
        (Fintype.card State + 1) * (c.inputPos.1 + (input.length + 2) *
          packTapesAux (cfgTBase S) k
            (fun i => encodeOneTape S (c.workTapes i) (c.workTapePos i)))) %
        (Fintype.card State + 1) = (Fintype.equivFin State q).1 + 1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod, Nat.succ_pos, true_and,
      show (Fintype.equivFin State q).1 + 1 ≤ Fintype.card State by omega, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta, Equiv.symm_apply_apply]

/-- Number of finite lookup keys `(stateCode, b, inputSym, workSyms)` for `M`. -/
@[expose] def trKeyCount (Q k : ℕ) : ℕ := (Q + 1) * 2 * 3 * 3 ^ k

/-- Decodes a lookup key in `Fin (trKeyCount Q k)` to the `Action` of `M` (returning `none` when
`stateCode = 0`, i.e., halted). -/
@[expose] noncomputable def actionOfKey {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (key : Fin (trKeyCount (Fintype.card State) k)) :
    Option (Action k Bool State) :=
  let Q := Fintype.card State
  let eS := Fintype.equivFin State
  let st := key.1 % (Q + 1)
  let r1 := key.1 / (Q + 1)
  let b : Bool := (r1 % 2) == 1
  let r2 := r1 / 2
  let inSym := symDecode (r2 % 3)
  let ws := r2 / 3
  let workSyms : Fin k → Option Bool := fun i => symDecode (base3Get ws i.1)
  if h : 0 < st ∧ st ≤ Q then
    let q := eS.symm ⟨st - 1, by omega⟩
    some (match M.kind q with
      | .det => M.trDet q inSym workSyms
      | .exist => M.trBranch q b inSym workSyms
      | .univ => M.trBranch q b inSym workSyms)
  else none

/-- Packs `(st, b, inSymCode, workSymsCode)` into `Fin (trKeyCount Q k)`. -/
@[expose] def mkTrKey (Q st : ℕ) (b : Bool) (inSymCode workSymsCode : ℕ) : ℕ :=
  st + (Q + 1) * ((if b then 1 else 0) + 2 * (inSymCode + 3 * workSymsCode))

/-- Encodes `Option (Option Bool)` tape write action into `{0, 1, 2, 3}`:
`none` (no write) `↦ 0`, `some o ↦ 1 + symCode o`. -/
@[expose] def writeCode : Option (Option Bool) → ℕ
  | none => 0
  | some o => 1 + symCode o

theorem writeCode_none : writeCode none = 0 := rfl
theorem writeCode_some (o : Option Bool) : writeCode (some o) = 1 + symCode o := rfl

/-- Encodes `SignType` into `{0, 1, 2}`: `.neg ↦ 0`, `.zero ↦ 1`, `.pos ↦ 2`. -/
@[expose] def signCode : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

theorem signCode_neg : signCode .neg = 0 := rfl
theorem signCode_zero : signCode .zero = 1 := rfl
theorem signCode_pos : signCode .pos = 2 := rfl

/-- Compact single-step transition on `(input, S, c, b)` returning `none` if `c` is halted or any
work-tape head would move outside `[-S, S]`, and `some (c', pushCode)` (`pushCode ∈ {0, 1, 2}` via
`symCode`) otherwise. -/
@[expose] noncomputable def compactStep {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) (input : List Bool) (S c : ℕ) (b : Bool) :
    Option (ℕ × ℕ) :=
  let Q := Fintype.card State
  let eS := Fintype.equivFin State
  let st := c % (Q + 1)
  let r1 := c / (Q + 1)
  let ip := r1 % (input.length + 2)
  let tp := r1 / (input.length + 2)
  let W := cfgW S
  let B := cfgTBase S
  let inSymCode : ℕ :=
    if ip = 0 ∨ ip = input.length + 1 then 0
    else if input[ip - 1]? == some false then 1
    else if input[ip - 1]? == some true then 2
    else 0
  let workSymsCode : ℕ :=
    encodeCells k (fun i =>
      let tc := (tp / B ^ i) % B
      symDecode (base3Get (tc / W) (tc % W)))
  let keyVal := mkTrKey Q st b inSymCode workSymsCode
  if hkey : keyVal < trKeyCount Q k then
    match actionOfKey M ⟨keyVal, hkey⟩ with
    | none => none
    | some act =>
      let st' : ℕ := match act.state with | none => 0 | some q => (eS q).1 + 1
      let ip' : ℕ :=
        match signCode act.inputTape with
        | 0 => ip - 1
        | 1 => ip
        | _ => if ip < input.length + 1 then ip + 1 else input.length + 1
      let inBounds : Bool :=
        (List.finRange k).all fun i =>
          let tc := (tp / B ^ i.1) % B
          let hp := tc % W
          match signCode (act.workTapes i).2 with
          | 0 => decide (0 < hp)
          | 1 => true
          | _ => decide (hp < 2 * S)
      if inBounds then
        let tp' := packTapesAux B k fun i =>
          let tc := (tp / B ^ i.1) % B
          let hp := tc % W
          let cont := tc / W
          let wc := writeCode (act.workTapes i).1
          let cont' := if wc = 0 then cont else base3Update cont hp (wc - 1)
          let hp' :=
            match signCode (act.workTapes i).2 with
            | 0 => hp - 1
            | 1 => hp
            | _ => hp + 1
          hp' + W * cont'
        some (st' + (Q + 1) * (ip' + (input.length + 2) * tp'), symCode act.output)
      else none
  else none

theorem compactStep_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (input : List Bool) (S c : ℕ) (b : Bool) :
    compactStep M input S c b = (
  let Q := Fintype.card State
  let eS := Fintype.equivFin State
  let st := c % (Q + 1)
  let r1 := c / (Q + 1)
  let ip := r1 % (input.length + 2)
  let tp := r1 / (input.length + 2)
  let W := cfgW S
  let B := cfgTBase S
  let inSymCode : ℕ :=
    if ip = 0 ∨ ip = input.length + 1 then 0
    else if input[ip - 1]? == some false then 1
    else if input[ip - 1]? == some true then 2
    else 0
  let workSymsCode : ℕ :=
    encodeCells k (fun i =>
      let tc := (tp / B ^ i) % B
      symDecode (base3Get (tc / W) (tc % W)))
  let keyVal := mkTrKey Q st b inSymCode workSymsCode
  if hkey : keyVal < trKeyCount Q k then
    match actionOfKey M ⟨keyVal, hkey⟩ with
    | none => none
    | some act =>
      let st' : ℕ := match act.state with | none => 0 | some q => (eS q).1 + 1
      let ip' : ℕ :=
        match signCode act.inputTape with
        | 0 => ip - 1
        | 1 => ip
        | _ => if ip < input.length + 1 then ip + 1 else input.length + 1
      let inBounds : Bool :=
        (List.finRange k).all fun i =>
          let tc := (tp / B ^ i.1) % B
          let hp := tc % W
          match signCode (act.workTapes i).2 with
          | 0 => decide (0 < hp)
          | 1 => true
          | _ => decide (hp < 2 * S)
      if inBounds then
        let tp' := packTapesAux B k fun i =>
          let tc := (tp / B ^ i.1) % B
          let hp := tc % W
          let cont := tc / W
          let wc := writeCode (act.workTapes i).1
          let cont' := if wc = 0 then cont else base3Update cont hp (wc - 1)
          let hp' :=
            match signCode (act.workTapes i).2 with
            | 0 => hp - 1
            | 1 => hp
            | _ => hp + 1
          hp' + W * cont'
        some (st' + (Q + 1) * (ip' + (input.length + 2) * tp'), symCode act.output)
      else none
  else none
    ) := rfl

private theorem actionOfKey_mkTrKey {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {st : ℕ} (hst : st < Fintype.card State + 1) (b : Bool)
    {inSymCode workSymsCode : ℕ} (hin : inSymCode < 3) (hws : workSymsCode < 3 ^ k) :
    ∃ hkey : mkTrKey (Fintype.card State) st b inSymCode workSymsCode <
        trKeyCount (Fintype.card State) k,
      actionOfKey M ⟨mkTrKey (Fintype.card State) st b inSymCode workSymsCode, hkey⟩ =
        if h : 0 < st ∧ st ≤ Fintype.card State then
          let q := (Fintype.equivFin State).symm ⟨st - 1, by omega⟩
          some (match M.kind q with
            | .det => M.trDet q (symDecode inSymCode)
                (fun i => symDecode (base3Get workSymsCode i.1))
            | .exist => M.trBranch q b (symDecode inSymCode)
                (fun i => symDecode (base3Get workSymsCode i.1))
            | .univ => M.trBranch q b (symDecode inSymCode)
                (fun i => symDecode (base3Get workSymsCode i.1)))
        else none := by
  have hbv : (if b then 1 else 0) < 2 := by cases b <;> decide
  have h1 : inSymCode + 3 * workSymsCode < 3 * 3 ^ k := by nlinarith
  have h2 : (if b then 1 else 0) + 2 * (inSymCode + 3 * workSymsCode) < 2 * 3 * 3 ^ k := by
    nlinarith
  have hkey : mkTrKey (Fintype.card State) st b inSymCode workSymsCode <
      trKeyCount (Fintype.card State) k := by
    unfold mkTrKey trKeyCount; nlinarith
  refine ⟨hkey, ?_⟩
  unfold actionOfKey mkTrKey
  have hm1 : (st + (Fintype.card State + 1) *
      ((if b then 1 else 0) + 2 * (inSymCode + 3 * workSymsCode))) %
      (Fintype.card State + 1) = st := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hst]
  have hd1 : (st + (Fintype.card State + 1) *
      ((if b then 1 else 0) + 2 * (inSymCode + 3 * workSymsCode))) /
      (Fintype.card State + 1) = (if b then 1 else 0) + 2 * (inSymCode + 3 * workSymsCode) := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hst, zero_add]
  have hm2 : ((if b then 1 else 0) + 2 * (inSymCode + 3 * workSymsCode)) % 2 =
      if b then 1 else 0 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbv]
  have hd2 : ((if b then 1 else 0) + 2 * (inSymCode + 3 * workSymsCode)) / 2 =
      inSymCode + 3 * workSymsCode := by
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hbv, zero_add]
  have hm3 : (inSymCode + 3 * workSymsCode) % 3 = inSymCode := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hin]
  have hd3 : (inSymCode + 3 * workSymsCode) / 3 = workSymsCode := by
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hin, zero_add]
  have hbeq : ((if b then 1 else 0) == 1) = b := by cases b <;> rfl
  simp only [hm1, hd1, hm2, hd2, hm3, hd3, hbeq]

private theorem compactStep_action_eq {k : ℕ} {State : Type} [Fintype State]
    (M : AROSM k State) {input : List Bool} {S : ℕ} {c : M.Config input}
    (hsupp : SupportedIn S c) (b : Bool) :
    let actOpt : Option (Action k Bool State) :=
      match c.state with
      | none => none
      | some q => some (match M.kind q with
          | .det => M.trDet q c.inputSymbol c.workTapeSymbols
          | .exist => M.trBranch q b c.inputSymbol c.workTapeSymbols
          | .univ => M.trBranch q b c.inputSymbol c.workTapeSymbols)
    compactStep M input S (encodeCfg M S c) b =
      match actOpt with
      | none => none
      | some act =>
        if AROSM.cfgSpace (act.apply c) ≤ S then
          some (encodeCfg M S (act.apply c), symCode act.output)
        else none := by
  let eS := Fintype.equivFin State
  let st : ℕ := match c.state with | none => 0 | some q => (eS q).1 + 1
  let ip : ℕ := c.inputPos.1
  let tp : ℕ := packTapesAux (cfgTBase S) k
    (fun i => encodeOneTape S (c.workTapes i) (c.workTapePos i))
  have hst : st < Fintype.card State + 1 := by
    dsimp only [st]; cases c.state with
    | none => exact Nat.succ_pos _
    | some q => exact Nat.succ_lt_succ (eS q).isLt
  have hip : ip < input.length + 2 := c.inputPos.isLt
  have hm1 : encodeCfg M S c % (Fintype.card State + 1) = st := by
    unfold encodeCfg; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hst]
  have hd1 : encodeCfg M S c / (Fintype.card State + 1) = ip + (input.length + 2) * tp := by
    unfold encodeCfg
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hst, zero_add]
  have hm2 : (ip + (input.length + 2) * tp) % (input.length + 2) = ip := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  have hd2 : (ip + (input.length + 2) * tp) / (input.length + 2) = tp := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hip, zero_add]
  have hinSym : (if ip = 0 ∨ ip = input.length + 1 then 0
      else if input[ip - 1]? == some false then 1
      else if input[ip - 1]? == some true then 2
      else 0) = symCode c.inputSymbol := by
    simp only [cfg_inputSymbol_eq]
    by_cases h0 : c.inputPos = 0
    · have hip0 : ip = 0 := congrArg Fin.val h0
      simp [h0, hip0, symCode]
    · by_cases h1 : c.inputPos.1 = input.length + 1
      · have hip1 : ip = input.length + 1 := h1
        have h1' : c.inputPos = ⟨input.length + 1, by omega⟩ := Fin.ext h1
        simp [h1', hip1, symCode]
      · have hip0 : ip ≠ 0 := fun heq => h0 (Fin.ext heq)
        have hip1 : ip ≠ input.length + 1 := h1
        have hlt : ip - 1 < input.length := by omega
        simp only [h0, h1, hip0, hip1, or_self, ↓reduceIte, ↓reduceDIte,
          List.getElem?_eq_getElem hlt]
        change (if (some input[ip - 1] == some false) = true then 1
          else if (some input[ip - 1] == some true) = true then 2 else 0) =
          symCode (some input[ip - 1])
        cases input[ip - 1] <;> rfl
  have htc : ∀ i : Fin k, (tp / (cfgTBase S) ^ i.1) % cfgTBase S =
      encodeOneTape S (c.workTapes i) (c.workTapePos i) :=
    fun i => unpack_packTapesAux (cfgTBase_pos S) k _ (fun j => encodeOneTape_lt (hsupp.1 j)) i
  have hW_pos : 0 < cfgW S := by unfold cfgW; omega
  have htc_mod (i : Fin k) : encodeOneTape S (c.workTapes i) (c.workTapePos i) % cfgW S =
      (c.workTapePos i + (S : ℤ)).toNat := by
    unfold encodeOneTape
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hsupp.1 i; unfold cfgW; omega)]
  have htc_div (i : Fin k) : encodeOneTape S (c.workTapes i) (c.workTapePos i) / cfgW S =
      encodeCells (cfgW S) (fun j => c.workTapes i ((j : ℤ) - (S : ℤ))) := by
    unfold encodeOneTape
    rw [Nat.add_mul_div_left _ _ hW_pos,
      Nat.div_eq_of_lt (by have := hsupp.1 i; unfold cfgW; omega), zero_add]
  have hws_get (i : Fin k) : symDecode (base3Get (encodeCells k (fun j =>
      let tc := (tp / (cfgTBase S) ^ j) % cfgTBase S
      symDecode (base3Get (tc / cfgW S) (tc % cfgW S)))) i.1) = c.workTapeSymbols i := by
    rw [base3Get_encodeCells k _ i.isLt, symDecode_symCode]
    dsimp only
    rw [htc i, htc_mod i, htc_div i,
      base3Get_encodeCells _ _ (by have := hsupp.1 i; unfold cfgW; omega), symDecode_symCode]
    simp only [cfg_workTapeSymbols_eq]; congr 1; have := hsupp.1 i; omega
  have hact := actionOfKey_mkTrKey M hst b (inSymCode := symCode c.inputSymbol)
    (symCode_lt_three _) (encodeCells_lt k (fun j =>
      let tc := (tp / (cfgTBase S) ^ j) % cfgTBase S
      symDecode (base3Get (tc / cfgW S) (tc % cfgW S))))
  obtain ⟨hkey, hact_eq⟩ := hact
  unfold compactStep
  simp only [hm1, hd1, hm2, hd2, hinSym, hkey, ↓reduceDIte, hact_eq]
  cases hc : c.state with
  | none =>
    simp [st, hc]
  | some q =>
    have hq : (Fintype.equivFin State q).1 < Fintype.card State := (Fintype.equivFin State q).isLt
    have hst_eq : st = (Fintype.equivFin State q).1 + 1 := by simp [st, hc, eS]
    have hcond : 0 < st ∧ st ≤ Fintype.card State := ⟨by omega, by omega⟩
    have hq_eq : (Fintype.equivFin State).symm ⟨st - 1, by omega⟩ = q := by
      have : (⟨st - 1, by omega⟩ : Fin (Fintype.card State)) = Fintype.equivFin State q :=
        Fin.ext (show st - 1 = (Fintype.equivFin State q).1 by omega)
      rw [this, Equiv.symm_apply_apply]
    simp only [hcond, and_self, ↓reduceDIte, hq_eq, symDecode_symCode]
    have hfn_ws : (fun i : Fin k => symDecode (base3Get (encodeCells k (fun j =>
        symDecode (base3Get (((tp / (cfgTBase S) ^ j) % cfgTBase S) / cfgW S)
          (((tp / (cfgTBase S) ^ j) % cfgTBase S) % cfgW S)))) i.1)) = c.workTapeSymbols :=
      funext hws_get
    rw [hfn_ws]
    set act : Action k Bool State :=
      match M.kind q with
      | .det => M.trDet q c.inputSymbol c.workTapeSymbols
      | .exist => M.trBranch q b c.inputSymbol c.workTapeSymbols
      | .univ => M.trBranch q b c.inputSymbol c.workTapeSymbols
    have hinB : ((List.finRange k).all fun i =>
        let tc := (tp / cfgTBase S ^ i.1) % cfgTBase S
        let hp := tc % cfgW S
        match signCode (act.workTapes i).2 with
        | 0 => decide (0 < hp)
        | 1 => true
        | _ => decide (hp < 2 * S)) = decide (AROSM.cfgSpace (act.apply c) ≤ S) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq, AROSM.cfgSpace_le_iff]
      constructor
      · intro hall i
        have hi := hall i (List.mem_finRange i)
        dsimp only at hi
        rw [htc i, htc_mod i] at hi
        have hpi := hsupp.1 i
        simp only [
          Action.apply_workTapePos]
        cases hm : (act.workTapes i).2 <;> simp [hm, signCode] at hi ⊢ <;> omega
      · intro hall i _
        have hi := hall i
        have hpi := hsupp.1 i
        simp only [
          Action.apply_workTapePos] at hi
        dsimp only
        rw [htc i, htc_mod i]
        cases hm : (act.workTapes i).2 <;> simp [hm, signCode] at hi ⊢ <;> omega
    rw [hinB]
    by_cases hsp : AROSM.cfgSpace (act.apply c) ≤ S
    · simp only [hsp, decide_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
      unfold encodeCfg
      congr 1; congr 1
      have hip_eq : (match signCode act.inputTape with
          | 0 => ip - 1
          | 1 => ip
          | _ => if ip < input.length + 1 then ip + 1 else input.length + 1) =
          (act.apply c).inputPos.1 := by
        simp only [Action.apply_inputPos]
        have hmv := val_moveInputPos_eq c.inputPos act.inputTape
        have hip_def : ip = c.inputPos.1 := rfl
        have hlt : c.inputPos.1 < input.length + 2 := c.inputPos.isLt
        have hpos1 : (SignType.pos : ℤ) = 1 := rfl
        have hneg1 : (SignType.neg : ℤ) = -1 := rfl
        have hzero0 : (SignType.zero : ℤ) = 0 := rfl
        cases hmv_t : act.inputTape with
        | zero =>
          simp only [hmv_t, signCode, hip_def, hzero0] at hmv ⊢; omega
        | neg =>
          simp only [hmv_t, signCode, hip_def, hneg1] at hmv ⊢
          have h1 : ((moveInputPos c.inputPos .neg).1 : ℤ) =
              ((c.inputPos.1 - 1 : ℕ) : ℤ) := by
            rw [hmv]; by_cases hz : c.inputPos.1 = 0
            · simp [hz]; omega
            · have : 1 ≤ c.inputPos.1 := by omega
              rw [Nat.cast_sub this, Nat.cast_one,
                max_eq_right (by omega), min_eq_right (by omega)]; omega
          exact Int.ofNat.inj h1.symm
        | pos =>
          simp only [hmv_t, signCode, hip_def, hpos1] at hmv ⊢
          have h1 : ((moveInputPos c.inputPos .pos).1 : ℤ) =
              ((if c.inputPos.1 < input.length + 1 then c.inputPos.1 + 1
                else input.length + 1 : ℕ) : ℤ) := by
            rw [hmv]; split_ifs with hlt2
            · rw [Nat.cast_add, Nat.cast_one, max_eq_right (by omega), min_eq_right (by omega)]
            · rw [Nat.cast_add, Nat.cast_one, max_eq_right (by omega), min_eq_left (by omega)]
          exact Int.ofNat.inj h1.symm
      rw [hip_eq]
      congr 1; congr 1; congr 1
      funext i
      rw [htc i, htc_mod i, htc_div i]
      have hpi := hsupp.1 i
      have hpi' : ((act.apply c).workTapePos i).natAbs ≤ S := AROSM.cfgSpace_le_iff.mp hsp i
      have hpi_z : -(S : ℤ) ≤ c.workTapePos i ∧ c.workTapePos i ≤ S := by omega
      have hpi'_z : -(S : ℤ) ≤ (act.apply c).workTapePos i ∧ (act.apply c).workTapePos i ≤ S := by
        omega
      have hhp' : (match signCode (act.workTapes i).2 with
          | 0 => (c.workTapePos i + (S : ℤ)).toNat - 1
          | 1 => (c.workTapePos i + (S : ℤ)).toNat
          | _ => (c.workTapePos i + (S : ℤ)).toNat + 1) =
          ((act.apply c).workTapePos i + (S : ℤ)).toNat := by
        simp only [
          Action.apply_workTapePos] at hpi'_z ⊢
        have hpos1 : (SignType.pos : ℤ) = 1 := rfl
        have hneg1 : (SignType.neg : ℤ) = -1 := rfl
        have hzero0 : (SignType.zero : ℤ) = 0 := rfl
        cases hmv : (act.workTapes i).2 with
        | zero =>
          simp only [hmv, signCode, hzero0] at hpi'_z ⊢
          exact Int.ofNat.inj (show (((c.workTapePos i + (S : ℤ)).toNat : ℕ) : ℤ) =
            (((c.workTapePos i + 0 + (S : ℤ)).toNat : ℕ) : ℤ) by
            rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; omega)
        | neg =>
          simp only [hmv, signCode, hneg1] at hpi'_z ⊢
          have hge1 : 1 ≤ (c.workTapePos i + (S : ℤ)).toNat := by omega
          exact Int.ofNat.inj (show (((c.workTapePos i + (S : ℤ)).toNat - 1 : ℕ) : ℤ) =
            (((c.workTapePos i + -1 + (S : ℤ)).toNat : ℕ) : ℤ) by
            rw [Nat.cast_sub hge1, Nat.cast_one, Int.toNat_of_nonneg (by omega),
              Int.toNat_of_nonneg (by omega)]; omega)
        | pos =>
          simp only [hmv, signCode, hpos1] at hpi'_z ⊢
          exact Int.ofNat.inj (show (((c.workTapePos i + (S : ℤ)).toNat + 1 : ℕ) : ℤ) =
            (((c.workTapePos i + 1 + (S : ℤ)).toNat : ℕ) : ℤ) by
            rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (by omega),
              Int.toNat_of_nonneg (by omega)]; omega)
      rw [hhp']
      unfold encodeOneTape
      congr 2
      set cont := encodeCells (cfgW S) (fun j => c.workTapes i ((j : ℤ) - (S : ℤ)))
      set hp := (c.workTapePos i + (S : ℤ)).toNat
      have hhp_lt : hp < cfgW S := by unfold cfgW; omega
      cases hw : (act.workTapes i).1 with
      | none =>
        simp [writeCode, Action.apply_workTapes,
          hw, cont]
      | some sym =>
        simp only [writeCode, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte,
          Nat.add_sub_cancel_left]
        have hlt_u : base3Update cont hp (symCode sym) < 3 ^ cfgW S :=
          base3Update_lt (encodeCells_lt _ _) hhp_lt (symCode_lt_three sym)
        rw [← encodeCells_base3Get hlt_u]
        have haux : ∀ m ≤ cfgW S, encodeCells m
            (fun j => symDecode (base3Get (base3Update cont hp (symCode sym)) j)) =
            encodeCells m (fun j => (act.apply c).workTapes i ((j : ℤ) - (S : ℤ))) := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro hm
            simp only [encodeCells, ih (by omega),
              Action.apply_workTapes, hw]
            congr 2
            by_cases hjm : m = hp
            · subst hjm
              rw [base3Get_base3Update_self (symCode_lt_three sym), symDecode_symCode,
                show ((hp : ℤ) - (S : ℤ)) = c.workTapePos i by dsimp only [hp]; omega,
                Function.update_self]
            · rw [base3Get_base3Update_ne (symCode_lt_three sym) hjm,
                base3Get_encodeCells _ _ (by omega), symDecode_symCode,
                Function.update_of_ne (by dsimp only [hp] at hjm; omega)]
        exact haux (cfgW S) le_rfl
    · simp [hsp]

theorem compactStep_encodeCfg_det {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    {input : List Bool} {S : ℕ} {c : M.Config input} {q : State}
    (hsupp : SupportedIn S c) (hq : c.state = some q) (hk : M.kind q = .det) (b : Bool) :
    compactStep M input S (encodeCfg M S c) b =
      if AROSM.cfgSpace (M.stepDet q c) ≤ S then
        some (encodeCfg M S (M.stepDet q c),
          symCode (M.trDet q c.inputSymbol c.workTapeSymbols).output)
      else none := by
  have h := compactStep_action_eq M hsupp b
  dsimp only at h
  rw [hq] at h; dsimp only at h
  rw [hk] at h; dsimp only at h
  simp only [AROSM.stepDet_eq]
  exact h

theorem compactStep_encodeCfg_branch {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    {input : List Bool} {S : ℕ} {c : M.Config input} {q : State}
    (hsupp : SupportedIn S c) (hq : c.state = some q)
    (hk : M.kind q = .exist ∨ M.kind q = .univ) (b : Bool) :
    compactStep M input S (encodeCfg M S c) b =
      if AROSM.cfgSpace (M.stepBranch q b c) ≤ S then
        some (encodeCfg M S (M.stepBranch q b c),
          symCode (M.trBranch q b c.inputSymbol c.workTapeSymbols).output)
      else none := by
  have h := compactStep_action_eq M hsupp b
  dsimp only at h
  rw [hq] at h; dsimp only at h
  simp only [AROSM.stepBranch_eq]
  rcases hk with hk | hk <;> (rw [hk] at h; dsimp only at h; exact h)

/-- Step function for computing `AROSM.finalIndex` on tape `0`'s nonnegative cells `0..S`. -/
@[expose] def finalIdxStep (s : ℕ × (ℕ × (ℕ × Bool))) : ℕ × (ℕ × (ℕ × Bool)) :=
  let rem := s.1; let pow2 := s.2.1; let idx := s.2.2.1; let done := s.2.2.2
  if done || (rem % 3 == 0) then (rem, (pow2, (idx, true)))
  else (rem / 3, (2 * pow2, (if rem % 3 == 2 then idx + pow2 else idx, false)))

theorem finalIdxStep_eq (s : ℕ × (ℕ × (ℕ × Bool))) :
    finalIdxStep s = (
  let rem := s.1; let pow2 := s.2.1; let idx := s.2.2.1; let done := s.2.2.2
  if done || (rem % 3 == 0) then (rem, (pow2, (idx, true)))
  else (rem / 3, (2 * pow2, (if rem % 3 == 2 then idx + pow2 else idx, false)))
    ) := rfl

/-- Compact final stack-query index `M.finalIndex` computed directly from `(S, c)`. -/
@[expose] def compactFinalIndex (Q n S c : ℕ) : ℕ :=
  let tp := (c / (Q + 1)) / (n + 2)
  let tc0 := tp % cfgTBase S
  let cont0 := tc0 / cfgW S
  (finalIdxStep^[S + 1] (cont0 / 3 ^ S, (1, (0, false)))).2.2.1

private theorem finalIdxStep_iter_done (m rem pow2 idx : ℕ) :
    finalIdxStep^[m] (rem, (pow2, (idx, true))) = (rem, (pow2, (idx, true))) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, finalIdxStep]; simpa using ih

private theorem finalIdxStep_iter_spec (t : ℤ → Option Bool) :
    ∀ (m k rem pow2 idx : ℕ),
      (∀ j < m, (rem / 3 ^ j) % 3 = symCode (t ((k + j : ℕ) : ℤ))) →
      t ((k + m : ℕ) : ℤ) = none →
      (finalIdxStep^[m] (rem, (pow2, (idx, false)))).2.2.1 =
        idx + pow2 * AROSM.bitsToNat (AROSM.tapePrefixBits fun z => t (z + (k : ℤ))) := by
  intro m
  induction m with
  | zero =>
    intro k rem pow2 idx _ hblank
    have hp : AROSM.tapePrefixBits (fun z => t (z + (k : ℤ))) = [] :=
      AROSM.tapePrefixBits_eq_of_cells (bs := []) (fun i hi => by simp at hi)
        (by simpa using hblank)
    simp [hp, AROSM.bitsToNat_nil]
  | succ m ih =>
    intro k rem pow2 idx hcells hblank
    rw [Function.iterate_succ_apply, finalIdxStep]
    have h0 : rem % 3 = symCode (t (k : ℤ)) := by
      have := hcells 0 (Nat.succ_pos m); simpa using this
    cases ht0 : t (k : ℤ) with
    | none =>
      have hm0 : rem % 3 = 0 := by rw [h0, ht0]; rfl
      have hp : AROSM.tapePrefixBits (fun z => t (z + (k : ℤ))) = [] :=
        AROSM.tapePrefixBits_eq_of_cells (bs := []) (fun i hi => by simp at hi)
          (by simpa using ht0)
      simp [hm0, finalIdxStep_iter_done, hp, AROSM.bitsToNat_nil]
    | some b =>
      have hne0 : (rem % 3 == 0) = false := by rw [h0, ht0]; cases b <;> rfl
      have hrem2 : (rem % 3 == 2) = b := by rw [h0, ht0]; cases b <;> rfl
      simp only [Bool.false_or, hne0, Bool.false_eq_true, ↓reduceIte, hrem2]
      have hcells' : ∀ j < m, ((rem / 3) / 3 ^ j) % 3 = symCode (t ((k + 1 + j : ℕ) : ℤ)) := by
        intro j hj
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + j = k + (j + 1) by omega]
        exact hcells (j + 1) (Nat.succ_lt_succ hj)
      have hblank' : t ((k + 1 + m : ℕ) : ℤ) = none := by
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using hblank
      rw [ih (k + 1) (rem / 3) (2 * pow2) (if b then idx + pow2 else idx) hcells' hblank']
      have hex1 : ∃ n : ℕ, t ((n : ℤ) + ((k + 1 : ℕ) : ℤ)) = none :=
        ⟨m, by simpa [Nat.add_comm, Nat.add_assoc] using hblank'⟩
      let L := Nat.find hex1
      let bs : List Bool := List.ofFn fun i : Fin L =>
        (t ((i.1 : ℤ) + ((k + 1 : ℕ) : ℤ))).getD false
      have hbs_eq : AROSM.tapePrefixBits (fun z => t (z + ((k + 1 : ℕ) : ℤ))) = bs := by
        refine AROSM.tapePrefixBits_eq_of_cells (bs := bs) (fun i hi => ?_) ?_
        · have hiL : i < L := by simpa [bs] using hi
          have hne := Nat.find_min hex1 hiL
          simp only [bs, List.getElem_ofFn]
          cases htv : t ((i : ℤ) + ((k + 1 : ℕ) : ℤ)) with
          | none => exact absurd htv hne
          | some v => rfl
        · simpa [bs] using Nat.find_spec hex1
      have hshift : AROSM.tapePrefixBits (fun z => t (z + (k : ℤ))) = b :: bs := by
        refine AROSM.tapePrefixBits_eq_of_cells (bs := b :: bs) (fun i hi => ?_) ?_
        · cases i with
          | zero => simpa using ht0
          | succ i =>
            simp only [List.getElem_cons_succ, List.length_cons, Nat.succ_lt_succ_iff] at hi ⊢
            have hiL : i < L := by simpa [bs] using hi
            have hne := Nat.find_min hex1 hiL
            simp only [bs, List.getElem_ofFn]
            rw [show ((i + 1 : ℕ) : ℤ) + (k : ℤ) = (i : ℤ) + ((k + 1 : ℕ) : ℤ) by push_cast; ring]
            cases htv : t ((i : ℤ) + ((k + 1 : ℕ) : ℤ)) with
            | none => exact absurd htv hne
            | some v => rfl
        · simp only [List.length_cons, bs, List.length_ofFn]
          have hsp := Nat.find_spec hex1
          rwa [show ((L + 1 : ℕ) : ℤ) + (k : ℤ) = (L : ℤ) + ((k + 1 : ℕ) : ℤ) by push_cast; ring]
      rw [hbs_eq, hshift, AROSM.bitsToNat_cons]
      cases b <;> simp <;> ring

theorem compactFinalIndex_encodeCfg {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    {input : List Bool} {S : ℕ} {c : M.Config input} (hsupp : SupportedIn S c) :
    compactFinalIndex (Fintype.card State) input.length S (encodeCfg M S c) = M.finalIndex c := by
  set Q := Fintype.card State
  set eS := Fintype.equivFin State
  set st : ℕ := match c.state with | none => 0 | some q => (eS q).1 + 1
  set ip : ℕ := c.inputPos.1
  set tp : ℕ := packTapesAux (cfgTBase S) k
    (fun i => encodeOneTape S (c.workTapes i) (c.workTapePos i))
  have hst : st < Q + 1 := by
    dsimp only [st]; cases c.state with
    | none => exact Nat.succ_pos _
    | some q => exact Nat.succ_lt_succ (eS q).isLt
  have hip : ip < input.length + 2 := c.inputPos.isLt
  have hd1 : encodeCfg M S c / (Q + 1) = ip + (input.length + 2) * tp := by
    unfold encodeCfg; rw [Nat.add_mul_div_left _ _ (Nat.succ_pos Q), Nat.div_eq_of_lt hst, zero_add]
  have hd2 : (ip + (input.length + 2) * tp) / (input.length + 2) = tp := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hip, zero_add]
  have h0_eq : tp % cfgTBase S =
      encodeOneTape S (c.workTapes ⟨0, M.tapesPos⟩) (c.workTapePos ⟨0, M.tapesPos⟩) := by
    have := unpack_packTapesAux (cfgTBase_pos S) k
      (fun i => encodeOneTape S (c.workTapes i) (c.workTapePos i))
      (fun j => encodeOneTape_lt (hsupp.1 j)) ⟨0, M.tapesPos⟩
    simpa [tp] using this
  have hcont0 : encodeOneTape S (c.workTapes ⟨0, M.tapesPos⟩) (c.workTapePos ⟨0, M.tapesPos⟩) /
      cfgW S = encodeCells (cfgW S) (fun j => c.workTapes ⟨0, M.tapesPos⟩ ((j : ℤ) - (S : ℤ))) := by
    unfold encodeOneTape
    rw [Nat.add_mul_div_left _ _ (by unfold cfgW; omega),
      Nat.div_eq_of_lt (by have := hsupp.1 ⟨0, M.tapesPos⟩; unfold cfgW; omega), zero_add]
  unfold compactFinalIndex; simp only [AROSM.finalIndex_unfold_eq]
  simp only [hd1, hd2, h0_eq, hcont0]
  have hcells : ∀ j < S + 1,
      ((encodeCells (cfgW S) (fun r => c.workTapes ⟨0, M.tapesPos⟩ ((r : ℤ) - (S : ℤ))) / 3 ^ S) /
        3 ^ j) % 3 = symCode (c.workTapes ⟨0, M.tapesPos⟩ ((0 + j : ℕ) : ℤ)) := by
    intro j hj
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hget := base3Get_encodeCells (cfgW S)
      (fun r => c.workTapes ⟨0, M.tapesPos⟩ ((r : ℤ) - (S : ℤ))) (j := S + j)
      (by unfold cfgW; omega)
    unfold base3Get at hget
    rw [hget]; congr 2; push_cast; ring
  have hblank : c.workTapes ⟨0, M.tapesPos⟩ ((0 + (S + 1) : ℕ) : ℤ) = none :=
    hsupp.2 ⟨0, M.tapesPos⟩ _ (by simp; omega)
  have hspec := finalIdxStep_iter_spec (c.workTapes ⟨0, M.tapesPos⟩) (S + 1) 0 _ 1 0 hcells hblank
  simpa using hspec

/-! ### Unconditional deterministic-chain length bound in `ForallCompTree` -/

/-- Number of leading `.det` steps before reaching a non-`.det` node of `T`. -/
@[expose] def ForallCompTree.detPrefixLen {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} : ∀ {c : M.Config input}, ForallCompTree M input c → ℕ
  | _, .leaf _ => 0
  | _, .det _ _ ch => 1 + ch.detPrefixLen
  | _, .exist _ _ _ _ => 0
  | _, .univ _ _ _ _ => 0

theorem ForallCompTree.detPrefixLen_leaf {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {c : M.Config input} (h : c.state = none) :
    (ForallCompTree.leaf (M := M) h).detPrefixLen = 0 := rfl
theorem ForallCompTree.detPrefixLen_det {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .det) (ch : ForallCompTree M input (M.stepDet q c)) :
    (ForallCompTree.det hq hk ch).detPrefixLen = 1 + ch.detPrefixLen := rfl
theorem ForallCompTree.detPrefixLen_exist {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .exist) (b : Bool) (ch : ForallCompTree M input (M.stepBranch q b c)) :
    (ForallCompTree.exist hq hk b ch).detPrefixLen = 0 := rfl
theorem ForallCompTree.detPrefixLen_univ {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {c : M.Config input} {q : State} (hq : c.state = some q)
    (hk : M.kind q = .univ) (l : ForallCompTree M input (M.stepBranch q false c))
    (r : ForallCompTree M input (M.stepBranch q true c)) :
    (ForallCompTree.univ hq hk l r).detPrefixLen = 0 := rfl

/-- The `m`-th node along the leading deterministic chain of `T` (for `m ≤ T.detPrefixLen`). -/
private theorem det_chain_subtrees {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S : ℕ} :
    ∀ {c : M.Config input} (T : ForallCompTree M input c),
      SupportedIn S c → T.workingSpace ≤ S →
      ∃ f : Fin (T.detPrefixLen + 1) → Σ c' : M.Config input, ForallCompTree M input c',
        (∀ i : Fin (T.detPrefixLen + 1), SupportedIn S (f i).1 ∧ (f i).2.workingSpace ≤ S ∧
          (f i).2.detPrefixLen = T.detPrefixLen - i.1) ∧
        (∀ i j : Fin (T.detPrefixLen + 1),
          (f i).1.state = (f j).1.state →
          (f i).1.inputPos = (f j).1.inputPos →
          (f i).1.workTapes = (f j).1.workTapes →
          (f i).1.workTapePos = (f j).1.workTapePos →
          i = j) := by
  intro c T
  induction T with
  | leaf h =>
    intro hsupp hsp
    exact ⟨fun _ => ⟨_, .leaf h⟩, fun i => ⟨hsupp, hsp, by simp [ForallCompTree.detPrefixLen]⟩,
      fun i j _ _ _ _ => Fin.ext (by
        have hi := i.isLt; have hj := j.isLt
        simp only [ForallCompTree.detPrefixLen] at hi hj; omega)⟩
  | exist hq hk b ch =>
    intro hsupp hsp
    exact ⟨fun _ => ⟨_, .exist hq hk b ch⟩,
      fun i => ⟨hsupp, hsp, by simp [ForallCompTree.detPrefixLen]⟩,
      fun i j _ _ _ _ => Fin.ext (by
        have hi := i.isLt; have hj := j.isLt
        simp only [ForallCompTree.detPrefixLen] at hi hj; omega)⟩
  | univ hq hk l r =>
    intro hsupp hsp
    exact ⟨fun _ => ⟨_, .univ hq hk l r⟩,
      fun i => ⟨hsupp, hsp, by simp [ForallCompTree.detPrefixLen]⟩,
      fun i j _ _ _ _ => Fin.ext (by
        have hi := i.isLt; have hj := j.isLt
        simp only [ForallCompTree.detPrefixLen] at hi hj; omega)⟩
  | @det c q hq hk ch ih =>
    intro hsupp hsp
    simp only [ForallCompTree.workingSpace_det,
      max_le_iff] at hsp
    have hsupp' : SupportedIn S (M.stepDet q c) := by
      refine hsupp.step_of_cfgSpace_le _ ?_
      cases ch <;> simp only [ForallCompTree.workingSpace_leaf, ForallCompTree.workingSpace_det,
        ForallCompTree.workingSpace_exist, ForallCompTree.workingSpace_univ,
        max_le_iff] at hsp <;> tauto
    obtain ⟨f', hf'_inv, _⟩ := ih hsupp' hsp.2
    let f : Fin ((ForallCompTree.det hq hk ch).detPrefixLen + 1) →
        Σ c' : M.Config input, ForallCompTree M input c' := fun i =>
      if hi : i.1 = 0 then ⟨_, .det hq hk ch⟩
      else f' ⟨i.1 - 1, by simp [ForallCompTree.detPrefixLen] at i ⊢; omega⟩
    have hdet_eq : ∀ {c₁ c₂ : M.Config input} (T₁ : ForallCompTree M input c₁)
        (T₂ : ForallCompTree M input c₂),
        c₁.state = c₂.state → c₁.inputPos = c₂.inputPos →
        c₁.workTapes = c₂.workTapes → c₁.workTapePos = c₂.workTapePos →
        T₁.detPrefixLen = T₂.detPrefixLen := by
      intro c₁ c₂ T₁
      induction T₁ generalizing c₂ with
      | leaf h₁ =>
        intro T₂ hs _ _ _
        cases T₂ with
        | leaf _ => rfl
        | det hq₂ _ _ => rw [h₁] at hs; cases hs.trans hq₂
        | exist hq₂ _ _ _ => rw [h₁] at hs; cases hs.trans hq₂
        | univ hq₂ _ _ _ => rw [h₁] at hs; cases hs.trans hq₂
      | exist hq₁ hk₁ _ _ =>
        intro T₂ hs _ _ _
        cases T₂ with
        | leaf h₂ => rw [hq₁, h₂] at hs; cases hs
        | det hq₂ hk₂ _ =>
          rw [hq₁, hq₂] at hs; cases Option.some.inj hs; rw [hk₁] at hk₂; cases hk₂
        | exist _ _ _ _ => rfl
        | univ hq₂ hk₂ _ _ =>
          rw [hq₁, hq₂] at hs; cases Option.some.inj hs; rw [hk₁] at hk₂; cases hk₂
      | univ hq₁ hk₁ _ _ =>
        intro T₂ hs _ _ _
        cases T₂ with
        | leaf h₂ => rw [hq₁, h₂] at hs; cases hs
        | det hq₂ hk₂ _ =>
          rw [hq₁, hq₂] at hs; cases Option.some.inj hs; rw [hk₁] at hk₂; cases hk₂
        | exist hq₂ hk₂ _ _ =>
          rw [hq₁, hq₂] at hs; cases Option.some.inj hs; rw [hk₁] at hk₂; cases hk₂
        | univ _ _ _ _ => rfl
      | @det c₁ q₁ hq₁ hk₁ ch₁ ih₁ =>
        intro T₂ hs hip hwt hwp
        cases T₂ with
        | leaf h₂ => rw [hq₁, h₂] at hs; cases hs
        | exist hq₂ hk₂ _ _ =>
          rw [hq₁, hq₂] at hs; cases Option.some.inj hs; rw [hk₁] at hk₂; cases hk₂
        | univ hq₂ hk₂ _ _ =>
          rw [hq₁, hq₂] at hs; cases Option.some.inj hs; rw [hk₁] at hk₂; cases hk₂
        | det hq₂ hk₂ ch₂ =>
          rw [hq₁, hq₂] at hs; cases Option.some.inj hs
          have hsym_in : c₁.inputSymbol = c₂.inputSymbol := by
            simp only [cfg_inputSymbol_eq]; simp [hip]
          have hsym_w : c₁.workTapeSymbols = c₂.workTapeSymbols := by
            funext r; simp only [cfg_workTapeSymbols_eq]; simp [hwt, hwp]
          simp only [ForallCompTree.detPrefixLen]
          congr 1
          exact ih₁ ch₂
            (by simp only [AROSM.stepDet_eq, Action.apply_state]; rw [hsym_in,
              hsym_w])
            (by simp only [AROSM.stepDet_eq, Action.apply_inputPos]; rw [hsym_in,
              hsym_w, hip])
            (by funext r; simp only [AROSM.stepDet_eq,
              Action.apply_workTapes]; rw [hsym_in,
              hsym_w, hwt, hwp])
            (by funext r; simp only [AROSM.stepDet_eq,
              Action.apply_workTapePos]; rw [hsym_in,
              hsym_w, hwp])
    have hf_len : ∀ i : Fin ((ForallCompTree.det hq hk ch).detPrefixLen + 1),
        (f i).2.detPrefixLen = (ForallCompTree.det hq hk ch).detPrefixLen - i.1 := by
      intro i
      by_cases hi : i.1 = 0
      · have hfi : f i = ⟨c, .det hq hk ch⟩ := dite_eq_left hi
        rw [hfi]; simp [hi]
      · have hfi : f i = f' ⟨i.1 - 1, by simp [ForallCompTree.detPrefixLen] at i ⊢; omega⟩ :=
          dite_eq_right hi
        rw [hfi]
        have a3 := (hf'_inv ⟨i.1 - 1, by simp [ForallCompTree.detPrefixLen] at i ⊢; omega⟩).2.2
        simp only [ForallCompTree.detPrefixLen] at a3 ⊢; omega
    refine ⟨f, fun i => ?_, fun i j hs hip hwt hwp => ?_⟩
    · refine ⟨?_, ?_, hf_len i⟩
      · by_cases hi : i.1 = 0
        · have hfi : f i = ⟨c, .det hq hk ch⟩ := dite_eq_left hi
          rw [hfi]; exact hsupp
        · have hfi : f i = f' ⟨i.1 - 1, by simp [ForallCompTree.detPrefixLen] at i ⊢; omega⟩ :=
            dite_eq_right hi
          rw [hfi]
          exact (hf'_inv ⟨i.1 - 1, by simp [ForallCompTree.detPrefixLen] at i ⊢; omega⟩).1
      · by_cases hi : i.1 = 0
        · have hfi : f i = ⟨c, .det hq hk ch⟩ := dite_eq_left hi
          rw [hfi]; exact max_le hsp.1 hsp.2
        · have hfi : f i = f' ⟨i.1 - 1, by simp [ForallCompTree.detPrefixLen] at i ⊢; omega⟩ :=
            dite_eq_right hi
          rw [hfi]
          exact (hf'_inv ⟨i.1 - 1, by simp [ForallCompTree.detPrefixLen] at i ⊢; omega⟩).2.1
    · have hlen := hdet_eq (f i).2 (f j).2 hs hip hwt hwp
      have hi_len := hf_len i
      have hj_len := hf_len j
      have hi_le : i.1 ≤ (ForallCompTree.det hq hk ch).detPrefixLen := Nat.le_of_lt_succ i.isLt
      have hj_le : j.1 ≤ (ForallCompTree.det hq hk ch).detPrefixLen := Nat.le_of_lt_succ j.isLt
      exact Fin.ext (by omega)

/-- Unconditional deterministic-chain bound: in any finite `ForallCompTree` of `workingSpace ≤ S`
starting from a `SupportedIn S` configuration, the leading deterministic chain has strictly fewer
than `cfgCount Q k input.length S` steps (by pigeonhole on stackless configurations). -/
theorem ForallCompTree.detPrefixLen_lt_cfgCount {k : ℕ} {State : Type} [Fintype State]
    {M : AROSM k State} {input : List Bool} {S : ℕ} {c : M.Config input}
    (T : ForallCompTree M input c) (hsupp : SupportedIn S c) (hsp : T.workingSpace ≤ S) :
    T.detPrefixLen < cfgCount (Fintype.card State) k input.length S := by
  obtain ⟨f, hf_inv, hf_inj⟩ := det_chain_subtrees T hsupp hsp
  let g : Fin (T.detPrefixLen + 1) → Fin (cfgCount (Fintype.card State) k input.length S) :=
    fun i => ⟨encodeCfg M S (f i).1, encodeCfg_lt M (hf_inv i).1⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have heq : encodeCfg M S (f i).1 = encodeCfg M S (f j).1 := congrArg Fin.val hij
    have hdec := congrArg (fun code => decodeCfg M input S code (f i).1.output) heq
    rw [decodeCfg_encodeCfg M (hf_inv i).1] at hdec
    have hdec2 := decodeCfg_encodeCfg M (hf_inv j).1
    have hsame_s : (decodeCfg M input S (encodeCfg M S (f j).1) (f i).1.output).state =
        (f j).1.state := by
      rw [← congrArg Cfg.state hdec2]; rfl
    have hsame_ip : (decodeCfg M input S (encodeCfg M S (f j).1) (f i).1.output).inputPos =
        (f j).1.inputPos := by
      rw [← congrArg Cfg.inputPos hdec2]; rfl
    have hsame_wt : (decodeCfg M input S (encodeCfg M S (f j).1) (f i).1.output).workTapes =
        (f j).1.workTapes := by
      rw [← congrArg Cfg.workTapes hdec2]; rfl
    have hsame_wp : (decodeCfg M input S (encodeCfg M S (f j).1) (f i).1.output).workTapePos =
        (f j).1.workTapePos := by
      rw [← congrArg Cfg.workTapePos hdec2]; rfl
    exact hf_inj i j (hdec.symm ▸ hsame_s) (hdec.symm ▸ hsame_ip)
      (hdec.symm ▸ hsame_wt) (hdec.symm ▸ hsame_wp)
  have hcard := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin] at hcard
  omega

end

end Papers.arxiv_2208_12543
