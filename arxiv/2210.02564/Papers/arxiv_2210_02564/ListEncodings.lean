module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamaludin Dingle, "Optima and Simplicity in
   Nature", arXiv:2210.02564, https://arxiv.org/abs/2210.02564. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.KolmogorovComplexity.PrefixCode
public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE
public import Mathlib.Data.Finset.Sort

import PaperLib.Computability.KolmogorovComplexity.Symmetry

/-!
# Self-Delimiting List and Finite-Set Encodings

Formalizes the discrete finite-set enumeration and prefix-free Kolmogorov complexity notations
used in Section 2 and Section 3 of Kamaludin Dingle's preprint
*"Optima and Simplicity in Nature"* (`arXiv:2210.02564`).

## Main declarations

- `ComputableRel`: computable binary relation predicate on `Primcodable` types.
- `encodeWordList`, `decodeWordListStep`, `decodeWordList`: primitive recursive self-delimiting
  concatenation encoding and fuel-bounded decoder for `List (List Bool)`.
- `natToBits`, `bitsToNat`, `toBits`, `ofBitsOpt`: bijective binary word encoding and primitive
  recursive partial decoder for arbitrary `Primcodable` types.
- `encodeList`, `mapMOfBitsOpt`, `decodeList`: primitive recursive encoding and decoding for
  `List α` over any `Primcodable` type `α`.
- `lexBoolLe`, `wordShortLex`, `canonicalWordEnum`: canonical duplicate-free shortlex enumeration
  of any `Finset (List Bool)`.
- `wordListComplexityGivenNat`, `wordListComplexity`, `listComplexityGivenNat`, `listComplexity`,
  `prefixComplexityNatGivenNat`, `finsetWordComplexityGivenNat`, `finsetWordComplexity`:
  conditional and unconditional prefix-free Kolmogorov complexities of lists, finite sets, and
  rank indices.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02564

open Computability Encodable Denumerable InformationTheory

/-- Binary computable relation predicate on `Primcodable` types. -/
abbrev ComputableRel {α β : Type*} [Primcodable α] [Primcodable β]
    (R : α → β → Prop) : Prop :=
  ComputablePred fun p : α × β ↦ R p.1 p.2

section WordListEncoding

/-- Self-delimiting concatenation encoding of a finite list of binary words `List (List Bool)`. -/
def encodeWordList : List (List Bool) → List Bool
  | [] => []
  | x :: xs => selfDelim x ++ encodeWordList xs

/-- Definitional characterization of `encodeWordList`. -/
lemma encodeWordList_def (L : List (List Bool)) :
    encodeWordList L = match L with | [] => [] | x :: xs => selfDelim x ++ encodeWordList xs := by
  cases L <;> rfl

/-- `encodeWordList` maps `[]` to `[]`. -/
@[simp, grind =] lemma encodeWordList_nil : encodeWordList [] = [] := by rfl

/-- `encodeWordList` prepends `selfDelim x` to `encodeWordList xs`. -/
@[simp, grind =] lemma encodeWordList_cons (x : List Bool) (xs : List (List Bool)) :
    encodeWordList (x :: xs) = selfDelim x ++ encodeWordList xs := by rfl

private lemma encodeWordList_eq_flatten (L : List (List Bool)) :
    encodeWordList L = (L.map selfDelim).flatten := by
  induction L with | nil => rfl | cons x xs ih => simp [ih]

/-- The list length `L.length` is bounded above by `(encodeWordList L).length`. -/
lemma length_le_length_encodeWordList (L : List (List Bool)) :
    L.length ≤ (encodeWordList L).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [encodeWordList_cons, List.length_append, length_selfDelim, List.length_cons]
    omega

/-- `encodeWordList` is primitive recursive. -/
theorem primrec_encodeWordList : Primrec encodeWordList :=
  (Primrec.list_flatten.comp (Primrec.list_map Primrec.id
    (primrec_selfDelim.comp Primrec.snd).to₂)).of_eq fun L ↦ (encodeWordList_eq_flatten L).symm

/-- Single step of the bounded decoder for `encodeWordList`. -/
def decodeWordListStep (st : Option (List (List Bool)) × List Bool) :
    Option (List (List Bool)) × List Bool :=
  if st.2 = [] then st
  else match unpairStrings st.2 with
    | none => (none, [])
    | some (x, rest) => (st.1.map (fun xs ↦ xs ++ [x]), rest)

private lemma primrec_decodeWordListStep : Primrec decodeWordListStep :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const [])) Primrec.id
    ((Primrec.option_casesOn (primrec_unpairStrings.comp Primrec.snd)
      (Primrec.const (none, ([] : List Bool)))
      ((Primrec.option_map (Primrec.fst.comp Primrec.fst)
        (Primrec.list_concat.comp Primrec.snd
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂).pair
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun st ↦ by
      rcases unpairStrings st.2 with _ | ⟨x, rest⟩ <;> rfl)

/-- Fuel-bounded decoder inverting `encodeWordList` using fuel `u.length`. -/
def decodeWordList (u : List Bool) : Option (List (List Bool)) :=
  (decodeWordListStep^[u.length] (some [], u)).1

/-- Definitional characterization of `decodeWordList`. -/
lemma decodeWordList_def (u : List Bool) :
    decodeWordList u = (decodeWordListStep^[u.length] (some [], u)).1 := by rfl

/-- `decodeWordList` on `[]` returns `some []`. -/
@[simp, grind =] lemma decodeWordList_nil : decodeWordList [] = some [] := by rfl

private lemma decodeWordListStep_iterate_encodeWordList (k : ℕ)
    (acc : Option (List (List Bool))) (L : List (List Bool)) (hk : L.length ≤ k) :
    (decodeWordListStep^[k] (acc, encodeWordList L)).1 = acc.map (· ++ L) := by
  induction k generalizing acc L with
  | zero => obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by omega); simp
  | succ k ih =>
    cases L with
    | nil => exact ih acc [] (Nat.zero_le k)
    | cons x xs =>
      have hne : pairStrings x (encodeWordList xs) ≠ [] := fun h ↦ by
        have hlen := congr_arg List.length h; simp [length_pairStrings] at hlen
      have hstep : decodeWordListStep (acc, encodeWordList (x :: xs)) =
          (acc.map (· ++ [x]), encodeWordList xs) := by
        rw [encodeWordList_cons, selfDelim_append]
        simp [decodeWordListStep, hne, unpairStrings_pairStrings]
      rw [Function.iterate_succ_apply, hstep, ih _ xs (by simp at hk; omega)]
      cases acc <;> simp

/-- `decodeWordList` is a left inverse to `encodeWordList`. -/
@[simp, grind =] lemma decodeWordList_encodeWordList (L : List (List Bool)) :
    decodeWordList (encodeWordList L) = some L := by
  rw [decodeWordList_def, decodeWordListStep_iterate_encodeWordList _ (some []) L
    (length_le_length_encodeWordList L)]
  simp

private lemma decodeWordListStep_iterate_none (k : ℕ) (u : List Bool) :
    (decodeWordListStep^[k] (none, u)).1 = none := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]; simp only [decodeWordListStep]; split_ifs
    · exact ih u
    · rcases unpairStrings u with _ | ⟨_, rest⟩
      · exact ih []
      · simpa using ih rest

private lemma decodeWordListStep_iterate_eq_some (k : ℕ) (pfx : List (List Bool))
    (u : List Bool) (L : List (List Bool)) (hk : u.length ≤ k)
    (h : (decodeWordListStep^[k] (some pfx, u)).1 = some L) :
    ∃ tail : List (List Bool), u = encodeWordList tail ∧ L = pfx ++ tail := by
  induction k generalizing pfx u with
  | zero =>
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    exact ⟨[], rfl, by simp [h]⟩
  | succ k ih =>
    by_cases hu : u = []
    · subst hu; exact ih pfx [] (Nat.zero_le k) h
    · rw [Function.iterate_succ_apply] at h
      simp only [decodeWordListStep, hu, ↓reduceIte] at h
      rcases hunp : unpairStrings u with _ | ⟨x, rest⟩
      · rw [hunp, decodeWordListStep_iterate_none] at h; simp at h
      · rw [hunp] at h; obtain rfl := unpairStrings_eq_some_iff.mp hunp
        rcases ih (pfx ++ [x]) rest (by simp only [length_pairStrings] at hk; omega) h
          with ⟨tail, rfl, rfl⟩
        exact ⟨x :: tail, by simp [encodeWordList_cons], by simp⟩

/-- `decodeWordList u = some L` if and only if `u = encodeWordList L`. -/
lemma decodeWordList_eq_some_iff {u : List Bool} {L : List (List Bool)} :
    decodeWordList u = some L ↔ u = encodeWordList L := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact decodeWordList_encodeWordList L⟩
  rw [decodeWordList_def] at h
  rcases decodeWordListStep_iterate_eq_some u.length [] u L le_rfl h with ⟨tail, rfl, rfl⟩
  rfl

/-- `encodeWordList` is injective. -/
lemma encodeWordList_injective : Function.Injective encodeWordList :=
  fun _ _ h ↦ by simpa using congr_arg decodeWordList h

/-- Two encoded word lists are equal if and only if the lists are equal. -/
@[simp, grind =] lemma encodeWordList_inj {L₁ L₂ : List (List Bool)} :
    encodeWordList L₁ = encodeWordList L₂ ↔ L₁ = L₂ := encodeWordList_injective.eq_iff

/-- `decodeWordList` is primitive recursive. -/
theorem primrec_decodeWordList : Primrec decodeWordList :=
  (Primrec.fst.comp (Primrec.nat_iterate Primrec.list_length
    (Primrec.pair (Primrec.const (some [])) Primrec.id)
    (primrec_decodeWordListStep.comp Primrec.snd).to₂)).of_eq fun u ↦ (decodeWordList_def u).symm

end WordListEncoding

section BijectiveBitEncoding

/-- Bijective base-2 encoding of natural numbers into binary words. -/
def natToBits : ℕ → List Bool
  | 0 => []
  | m + 1 => decide (m % 2 = 1) :: natToBits (m / 2)

/-- Definitional characterization of `natToBits`. -/
lemma natToBits_def (n : ℕ) :
    natToBits n = match n with
      | 0 => []
      | m + 1 => decide (m % 2 = 1) :: natToBits (m / 2) := by
  cases n <;> rw [natToBits]

/-- `natToBits 0` is `[]`. -/
@[simp, grind =] lemma natToBits_zero : natToBits 0 = [] := by rw [natToBits]

/-- `natToBits (m + 1)` prepends `decide (m % 2 = 1)` to `natToBits (m / 2)`. -/
@[simp, grind =] lemma natToBits_succ (m : ℕ) :
    natToBits (m + 1) = decide (m % 2 = 1) :: natToBits (m / 2) := by rw [natToBits]

/-- Inverse of `natToBits` decoding a binary word to a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * bitsToNat bs + cond b 1 0 + 1

/-- Definitional characterization of `bitsToNat`. -/
lemma bitsToNat_def (w : List Bool) :
    bitsToNat w = match w with
      | [] => 0
      | b :: bs => 2 * bitsToNat bs + cond b 1 0 + 1 := by
  cases w <;> rfl

/-- `bitsToNat []` is `0`. -/
@[simp, grind =] lemma bitsToNat_nil : bitsToNat [] = 0 := by rfl

/-- `bitsToNat (b :: bs)` equals `2 * bitsToNat bs + cond b 1 0 + 1`. -/
@[simp, grind =] lemma bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = 2 * bitsToNat bs + cond b 1 0 + 1 := by rfl

/-- `bitsToNat` is a left inverse to `natToBits`. -/
@[simp, grind =] lemma bitsToNat_natToBits (n : ℕ) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [natToBits_succ, bitsToNat_cons, ih (m / 2) (Nat.lt_succ_of_le (Nat.div_le_self m 2))]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega

/-- `natToBits` is a left inverse to `bitsToNat`. -/
@[simp, grind =] lemma natToBits_bitsToNat (w : List Bool) : natToBits (bitsToNat w) = w := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    rw [bitsToNat_cons, natToBits_succ]
    have hmod : (2 * bitsToNat bs + cond b 1 0) % 2 = cond b 1 0 := by
      cases b <;> dsimp [cond] <;> omega
    have hdiv : (2 * bitsToNat bs + cond b 1 0) / 2 = bitsToNat bs := by
      cases b <;> dsimp [cond] <;> omega
    rw [hmod, hdiv, ih]
    cases b <;> rfl

/-- `natToBits` is injective. -/
lemma natToBits_injective : Function.Injective natToBits :=
  fun _ _ h ↦ by simpa using congr_arg bitsToNat h

/-- `natToBits m = natToBits n` if and only if `m = n`. -/
@[simp, grind =] lemma natToBits_inj {m n : ℕ} : natToBits m = natToBits n ↔ m = n :=
  natToBits_injective.eq_iff

/-- `bitsToNat` is injective. -/
lemma bitsToNat_injective : Function.Injective bitsToNat :=
  fun _ _ h ↦ by simpa using congr_arg natToBits h

/-- `bitsToNat w₁ = bitsToNat w₂` if and only if `w₁ = w₂`. -/
@[simp, grind =] lemma bitsToNat_inj {w₁ w₂ : List Bool} :
    bitsToNat w₁ = bitsToNat w₂ ↔ w₁ = w₂ := bitsToNat_injective.eq_iff

/-- `natToBits` is primitive recursive. -/
theorem primrec_natToBits : Primrec natToBits := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ prev ↦
    if prev.length = 0 then some []
    else some (decide ((prev.length - 1) % 2 = 1) :: (prev[(prev.length - 1) / 2]?).getD [])
  have hg : Primrec₂ g :=
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const (some [])) (Primrec.option_some.comp (Primrec.list_cons.comp
        ((Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp
          (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)) (Primrec.const 2))
          (Primrec.const 1)).decide)
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd
          (Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd)
            (Primrec.const 1)) (Primrec.const 2))) (Primrec.const []))))).to₂
  exact ((Primrec.nat_strong_rec (fun (_ : Unit) n ↦ natToBits n) hg fun _ n ↦ by
    cases n with
    | zero => simp [g]
    | succ m => simp [g, List.getElem?_map,
        List.getElem?_range (Nat.lt_succ_of_le (Nat.div_le_self m 2))]).comp
    (Primrec.const ()) Primrec.id).of_eq fun _ ↦ rfl

/-- `bitsToNat` is primitive recursive. -/
theorem primrec_bitsToNat : Primrec bitsToNat := by
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
      (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)))
      (Primrec.const 1)).to₂).of_eq fun s ↦ ?_
  induction s with | nil => rfl | cons b bs ih => simp only [bitsToNat]; rw [← ih]; rfl

/-- Canonical binary word representation of any element of a `Primcodable` type. -/
def toBits {α : Type*} [Primcodable α] (x : α) : List Bool := natToBits (Encodable.encode x)

/-- Definitional characterization of `toBits`. -/
lemma toBits_def {α : Type*} [Primcodable α] (x : α) :
    toBits x = natToBits (Encodable.encode x) := by rfl

/-- `toBits` is injective. -/
lemma toBits_injective {α : Type*} [Primcodable α] : Function.Injective (toBits (α := α)) :=
  fun _ _ h ↦ Encodable.encode_injective <| by
    have hb := congr_arg bitsToNat h; simpa [toBits_def, bitsToNat_natToBits] using hb

/-- `toBits x = toBits y` if and only if `x = y`. -/
@[simp, grind =] lemma toBits_inj {α : Type*} [Primcodable α] {x y : α} :
    toBits x = toBits y ↔ x = y := toBits_injective.eq_iff

/-- `toBits` is primitive recursive. -/
theorem primrec_toBits {α : Type*} [Primcodable α] : Primrec (toBits (α := α)) :=
  primrec_natToBits.comp Primrec.encode

/-- Partial decoder inverting `toBits` on `Primcodable` types. -/
def ofBitsOpt {α : Type*} [Primcodable α] (s : List Bool) : Option α :=
  Encodable.decode (α := α) (bitsToNat s)

/-- Definitional characterization of `ofBitsOpt`. -/
lemma ofBitsOpt_def {α : Type*} [Primcodable α] (s : List Bool) :
    ofBitsOpt (α := α) s = Encodable.decode (α := α) (bitsToNat s) := by rfl

/-- `ofBitsOpt` is a left inverse to `toBits`. -/
@[simp, grind =] lemma ofBitsOpt_toBits {α : Type*} [Primcodable α] (x : α) :
    ofBitsOpt (α := α) (toBits x) = some x := by
  simp [ofBitsOpt_def, toBits_def, bitsToNat_natToBits]

/-- `ofBitsOpt` is primitive recursive. -/
theorem primrec_ofBitsOpt {α : Type*} [Primcodable α] : Primrec (ofBitsOpt (α := α)) :=
  Primrec.decode.comp primrec_bitsToNat

/-- Self-delimiting binary encoding of a finite list `List α` over any `Primcodable` type. -/
def encodeList {α : Type*} [Primcodable α] (L : List α) : List Bool := encodeWordList (L.map toBits)

/-- Definitional characterization of `encodeList`. -/
lemma encodeList_def {α : Type*} [Primcodable α] (L : List α) :
    encodeList L = encodeWordList (L.map toBits) := by rfl

/-- `encodeList` maps `[]` to `[]`. -/
@[simp, grind =] lemma encodeList_nil {α} [Primcodable α] : encodeList ([] : List α) = [] := by rfl

/-- `encodeList` prepends `selfDelim (toBits x)` to `encodeList xs`. -/
@[simp, grind =] lemma encodeList_cons {α : Type*} [Primcodable α] (x : α) (xs : List α) :
    encodeList (x :: xs) = selfDelim (toBits x) ++ encodeList xs := by rfl

/-- `encodeList` is primitive recursive. -/
theorem primrec_encodeList {α : Type*} [Primcodable α] : Primrec (encodeList (α := α)) :=
  primrec_encodeWordList.comp (Primrec.list_map Primrec.id (primrec_toBits.comp Primrec.snd).to₂)

/-- Monadic decoding of a list of bitstrings via `ofBitsOpt`. -/
def mapMOfBitsOpt {α : Type*} [Primcodable α] (ws : List (List Bool)) : Option (List α) :=
  ws.foldr (fun w acc ↦ (ofBitsOpt (α := α) w).bind fun x ↦ acc.map (x :: ·)) (some [])

private lemma primrec_mapMOfBitsOpt {α : Type*} [Primcodable α] :
    Primrec (mapMOfBitsOpt (α := α)) :=
  Primrec.list_foldr Primrec.id (Primrec.const (some []))
    ((Primrec.option_bind (primrec_ofBitsOpt.comp Primrec.fst)
      (Primrec.option_map (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).comp
      Primrec.snd).to₂

/-- Decoder inverting `encodeList` on `Primcodable` types. -/
def decodeList {α : Type*} [Primcodable α] (u : List Bool) : Option (List α) :=
  (decodeWordList u).bind mapMOfBitsOpt

/-- Definitional characterization of `decodeList`. -/
lemma decodeList_def {α : Type*} [Primcodable α] (u : List Bool) :
    decodeList (α := α) u = (decodeWordList u).bind mapMOfBitsOpt := by rfl

/-- `decodeList` on `[]` returns `some []`. -/
@[simp, grind =] lemma decodeList_nil {α} [Primcodable α] :
    decodeList (α := α) [] = some [] := by rfl

/-- `decodeList` is a left inverse to `encodeList`. -/
@[simp, grind =] lemma decodeList_encodeList {α : Type*} [Primcodable α] (L : List α) :
    decodeList (encodeList L) = some L := by
  rw [decodeList_def, encodeList_def, decodeWordList_encodeWordList, Option.bind_some]
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change (ofBitsOpt (α := α) (toBits x)).bind (fun y ↦ (mapMOfBitsOpt _).map (y :: ·)) = _
    rw [ih, ofBitsOpt_toBits]; rfl

/-- `encodeList` is injective. -/
lemma encodeList_injective {α : Type*} [Primcodable α] :
    Function.Injective (encodeList (α := α)) :=
  fun _ _ h ↦ by simpa using congr_arg (decodeList (α := α)) h

/-- `encodeList L₁ = encodeList L₂` if and only if `L₁ = L₂`. -/
@[simp, grind =] lemma encodeList_inj {α : Type*} [Primcodable α] {L₁ L₂ : List α} :
    encodeList L₁ = encodeList L₂ ↔ L₁ = L₂ := encodeList_injective.eq_iff

/-- `decodeList` is primitive recursive. -/
theorem primrec_decodeList {α : Type*} [Primcodable α] : Primrec (decodeList (α := α)) :=
  Primrec.option_bind primrec_decodeWordList (primrec_mapMOfBitsOpt.comp Primrec.snd).to₂

end BijectiveBitEncoding

section SetComplexityAndEnum

/-- Conditional prefix-free Kolmogorov complexity $K(L \mid n)$ of a list of binary words `L`. -/
noncomputable def wordListComplexityGivenNat (L : List (List Bool)) (n : ℕ) : ℕ :=
  prefixComplexityGivenNat (encodeWordList L) n

/-- Definitional characterization of `wordListComplexityGivenNat`. -/
lemma wordListComplexityGivenNat_def (L : List (List Bool)) (n : ℕ) :
    wordListComplexityGivenNat L n = prefixComplexityGivenNat (encodeWordList L) n := by rfl

/-- Unconditional prefix-free Kolmogorov complexity $K(L)$ of a list of binary words `L`. -/
noncomputable def wordListComplexity (L : List (List Bool)) : ℕ :=
  prefixComplexity (encodeWordList L)

/-- Definitional characterization of `wordListComplexity`. -/
lemma wordListComplexity_def (L : List (List Bool)) :
    wordListComplexity L = prefixComplexity (encodeWordList L) := by rfl

/-- Conditioning `wordListComplexityGivenNat` on `0` recovers `wordListComplexity`. -/
@[simp, grind =] lemma wordListComplexityGivenNat_zero (L : List (List Bool)) :
    wordListComplexityGivenNat L 0 = wordListComplexity L := by rfl

/-- Conditional prefix-free Kolmogorov complexity $K(L \mid n)$ of `L : List α`. -/
noncomputable def listComplexityGivenNat {α : Type*} [Primcodable α] (L : List α) (n : ℕ) : ℕ :=
  prefixComplexityGivenNat (encodeList L) n

/-- Definitional characterization of `listComplexityGivenNat`. -/
lemma listComplexityGivenNat_def {α : Type*} [Primcodable α] (L : List α) (n : ℕ) :
    listComplexityGivenNat L n = prefixComplexityGivenNat (encodeList L) n := by rfl

/-- Unconditional prefix-free Kolmogorov complexity $K(L)$ of a list `L : List α`. -/
noncomputable def listComplexity {α : Type*} [Primcodable α] (L : List α) : ℕ :=
  prefixComplexity (encodeList L)

/-- Definitional characterization of `listComplexity`. -/
lemma listComplexity_def {α : Type*} [Primcodable α] (L : List α) :
    listComplexity L = prefixComplexity (encodeList L) := by rfl

/-- Conditioning `listComplexityGivenNat` on `0` recovers `listComplexity`. -/
@[simp, grind =] lemma listComplexityGivenNat_zero {α : Type*} [Primcodable α] (L : List α) :
    listComplexityGivenNat L 0 = listComplexity L := by rfl

/-- Conditional prefix-free Kolmogorov complexity $K(r \mid n) := K(0^r \mid 0^n)$. -/
noncomputable def prefixComplexityNatGivenNat (r n : ℕ) : ℕ :=
  prefixComplexityGivenNat (natAsString r) n

/-- Definitional characterization of `prefixComplexityNatGivenNat`. -/
lemma prefixComplexityNatGivenNat_def (r n : ℕ) :
    prefixComplexityNatGivenNat r n = prefixComplexityGivenNat (natAsString r) n := by rfl

/-- Conditioning `prefixComplexityNatGivenNat` on `0` recovers `prefixComplexityNat`. -/
@[simp, grind =] lemma prefixComplexityNatGivenNat_zero (r : ℕ) :
    prefixComplexityNatGivenNat r 0 = prefixComplexityNat r := by rfl

/-- Boolean lexicographic comparison on equal-length binary words. -/
def lexBoolLe : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then lexBoolLe as bs else !a

/-- Definitional characterization of `lexBoolLe`. -/
lemma lexBoolLe_def (a b : List Bool) :
    lexBoolLe a b = match a, b with
      | [], _ => true
      | _ :: _, [] => false
      | a :: as, b :: bs => if a == b then lexBoolLe as bs else !a := by
  cases a <;> cases b <;> rfl

private lemma lexBoolLe_antisymm {a b : List Bool} (hlen : a.length = b.length)
    (hab : lexBoolLe a b = true) (hba : lexBoolLe b a = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      cases a <;> cases b
      · have hab' : lexBoolLe as bs = true := by simpa [lexBoolLe] using hab
        have hba' : lexBoolLe bs as = true := by simpa [lexBoolLe] using hba
        rw [ih hlen' hab' hba']
      · simp [lexBoolLe] at hba
      · simp [lexBoolLe] at hab
      · have hab' : lexBoolLe as bs = true := by simpa [lexBoolLe] using hab
        have hba' : lexBoolLe bs as = true := by simpa [lexBoolLe] using hba
        rw [ih hlen' hab' hba']

private lemma lexBoolLe_trans {a b c : List Bool}
    (hab : lexBoolLe a b = true) (hbc : lexBoolLe b c = true) : lexBoolLe a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons a as ih =>
    cases b with
    | nil => simp [lexBoolLe] at hab
    | cons b bs =>
      cases c with
      | nil => simp [lexBoolLe] at hbc
      | cons c cs =>
        cases a <;> cases b <;> cases c
        · exact ih hab hbc
        · rfl
        · simp [lexBoolLe] at hbc
        · rfl
        · simp [lexBoolLe] at hab
        · simp [lexBoolLe] at hab
        · simp [lexBoolLe] at hbc
        · exact ih hab hbc

private lemma lexBoolLe_total {a b : List Bool} (hlen : a.length = b.length) :
    lexBoolLe a b = true ∨ lexBoolLe b a = true := by
  induction a generalizing b with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    cases b with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      cases a <;> cases b
      · exact ih hlen'
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact ih hlen'

/-- Non-strict shortlex linear order on `List Bool`. -/
def wordShortLex (a b : List Bool) : Prop :=
  a.length < b.length ∨ (a.length = b.length ∧ lexBoolLe a b = true)

/-- Definitional characterization of `wordShortLex`. -/
lemma wordShortLex_def (a b : List Bool) :
    wordShortLex a b = (a.length < b.length ∨ (a.length = b.length ∧ lexBoolLe a b = true)) := by
  rfl

/-- Decidability of `wordShortLex`. -/
instance instDecidableRelWordShortLex : DecidableRel wordShortLex := fun a b ↦
  decidable_of_iff (a.length < b.length ∨ (a.length = b.length ∧ lexBoolLe a b = true))
    (by rw [wordShortLex_def])

/-- Transitivity of `wordShortLex`. -/
instance instIsTransWordShortLex : IsTrans (List Bool) wordShortLex where
  trans _ _ _ h1 h2 := by
    rw [wordShortLex_def] at h1 h2 ⊢
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> first | omega |
      exact Or.inr ⟨h1.trans h2, lexBoolLe_trans h1' h2'⟩

/-- Antisymmetry of `wordShortLex`. -/
instance instAntisymmWordShortLex : Std.Antisymm wordShortLex where
  antisymm _ _ h1 h2 := by
    rw [wordShortLex_def] at h1 h2
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> first | omega |
      exact lexBoolLe_antisymm h1 h1' h2'

/-- Totality of `wordShortLex`. -/
instance instTotalWordShortLex : Std.Total wordShortLex where
  total a b := by
    rw [wordShortLex_def, wordShortLex_def]
    rcases lt_trichotomy a.length b.length with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lexBoolLe_total h with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)

/-- Canonical duplicate-free shortlex enumeration of a finite set `S : Finset (List Bool)`. -/
def canonicalWordEnum (S : Finset (List Bool)) : List (List Bool) := S.sort wordShortLex

/-- Definitional characterization of `canonicalWordEnum`. -/
lemma canonicalWordEnum_def (S : Finset (List Bool)) :
    canonicalWordEnum S = S.sort wordShortLex := by rfl

/-- `canonicalWordEnum ∅` is `[]`. -/
@[simp, grind =] lemma canonicalWordEnum_empty : canonicalWordEnum ∅ = [] := by
  rw [canonicalWordEnum_def, Finset.sort_empty]

/-- `canonicalWordEnum {w}` is `[w]`. -/
@[simp, grind =] lemma canonicalWordEnum_singleton (w : List Bool) :
    canonicalWordEnum {w} = [w] := by
  rw [canonicalWordEnum_def, Finset.sort_singleton]

/-- `canonicalWordEnum S` has no duplicate elements. -/
lemma canonicalWordEnum_nodup (S : Finset (List Bool)) : (canonicalWordEnum S).Nodup := by
  rw [canonicalWordEnum_def]; exact S.sort_nodup wordShortLex

/-- Converting `canonicalWordEnum S` back to a `Finset` recovers `S`. -/
@[simp, grind =] lemma canonicalWordEnum_toFinset (S : Finset (List Bool)) :
    (canonicalWordEnum S).toFinset = S := by
  rw [canonicalWordEnum_def, Finset.sort_toFinset]

/-- The length of `canonicalWordEnum S` equals `S.card`. -/
@[simp, grind =] lemma canonicalWordEnum_length (S : Finset (List Bool)) :
    (canonicalWordEnum S).length = S.card := by
  rw [canonicalWordEnum_def, Finset.length_sort]

/-- Membership in `canonicalWordEnum S` coincides with membership in `S`. -/
@[simp, grind =] lemma mem_canonicalWordEnum {S : Finset (List Bool)} {w : List Bool} :
    w ∈ canonicalWordEnum S ↔ w ∈ S := by
  rw [canonicalWordEnum_def, Finset.mem_sort]

/-- `canonicalWordEnum` is injective on `Finset (List Bool)`. -/
lemma canonicalWordEnum_injective : Function.Injective canonicalWordEnum :=
  fun _ _ h ↦ by simpa using congr_arg List.toFinset h

/-- `canonicalWordEnum S₁ = canonicalWordEnum S₂` if and only if `S₁ = S₂`. -/
@[simp, grind =] lemma canonicalWordEnum_inj {S₁ S₂ : Finset (List Bool)} :
    canonicalWordEnum S₁ = canonicalWordEnum S₂ ↔ S₁ = S₂ := canonicalWordEnum_injective.eq_iff

/-- Encoding `S ↦ encodeWordList (canonicalWordEnum S)` is injective on `Finset (List Bool)`. -/
lemma encodeCanonicalWordEnum_injective :
    Function.Injective (fun S : Finset (List Bool) ↦ encodeWordList (canonicalWordEnum S)) :=
  fun _ _ h ↦ canonicalWordEnum_injective (encodeWordList_injective h)

/-- Conditional prefix-free Kolmogorov complexity $K(S \mid n)$ of `S : Finset (List Bool)`. -/
noncomputable def finsetWordComplexityGivenNat (S : Finset (List Bool)) (n : ℕ) : ℕ :=
  wordListComplexityGivenNat (canonicalWordEnum S) n

/-- Definitional characterization of `finsetWordComplexityGivenNat`. -/
lemma finsetWordComplexityGivenNat_def (S : Finset (List Bool)) (n : ℕ) :
    finsetWordComplexityGivenNat S n = wordListComplexityGivenNat (canonicalWordEnum S) n := by rfl

/-- Unconditional prefix-free Kolmogorov complexity $K(S)$ of `S : Finset (List Bool)`. -/
noncomputable def finsetWordComplexity (S : Finset (List Bool)) : ℕ :=
  wordListComplexity (canonicalWordEnum S)

/-- Definitional characterization of `finsetWordComplexity`. -/
lemma finsetWordComplexity_def (S : Finset (List Bool)) :
    finsetWordComplexity S = wordListComplexity (canonicalWordEnum S) := by rfl

/-- Conditioning `finsetWordComplexityGivenNat` on `0` recovers `finsetWordComplexity`. -/
@[simp, grind =] lemma finsetWordComplexityGivenNat_zero (S : Finset (List Bool)) :
    finsetWordComplexityGivenNat S 0 = finsetWordComplexity S := by rfl

end SetComplexityAndEnum

end Papers.arxiv_2210_02564

end
