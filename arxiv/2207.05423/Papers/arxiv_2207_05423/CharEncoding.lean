module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Igor Pak, Greta
   Panova, "Positivity of the Symmetric Group Characters Is as Hard as the Polynomial Time
   Hierarchy", arXiv:2207.05423, https://arxiv.org/abs/2207.05423, DOI:
   https://doi.org/10.1093/imrn/rnad273. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05423.FrobeniusCharacter
public import PaperLib.Computability.CountingComplexity.Basic
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.Perm.SigmaCongr

/-!
# Input Encodings and Representation Translations for Symmetric Group Characters

Formalizes Sections 2.1 and 5.1 input/encoding infrastructure of Ikenmeyer, Pak, and Panova
(`arXiv:2207.05423`):

* Canonical input carriers (`CharPermInput`, `CharPartitionInput`), character-value and squared
  character-value functions (`charPermVal`, `charSqPermVal`, `charPartitionVal`,
  `charSqPartitionVal`), and positivity/vanishing decision languages (`charZeroPermLang`,
  `charNonnegPermLang`, `charZeroPartitionLang`, `charNonnegPartitionLang`).
* Injective unary and binary encodings (`encodeCharPartitionUnary`, `encodeCharPartitionBinary`,
  `encodeCharPermUnary`, `encodeIntBinary`).
* Polynomial-time translations between permutation and partition representations
  (`permOfCycleType`, `toPermInput`, `toPartitionInput`, `computableInPolyTime_toPermInput`,
  `computableInPolyTime_toPartitionInput`, `computableInPolyTime_partitionUnary_to_binary`).

Unconditional counting complexity upper bounds (`GapP`, `C_=P`, `PP`) are proved in
`Papers.arxiv_2207_05423.CharUpperBounds`.

## Source correspondence

* Section 2 (`main.tex:361-409`): `CharPermInput`, `CharPartitionInput`,
  `encodeCharPartitionUnary`, `encodeCharPartitionBinary`, `encodeCharPermUnary`,
  `encodeIntBinary`, and polynomial-time translations between unary cycle-type partitions and
  permutations.
-/

public section

namespace Papers.arxiv_2207_05423

open Computability Equiv Finset

/-! ### Section 1: Input Carriers, Languages, and Injective Encodings -/
section InputCarriers
/-- An instance of symmetric group character evaluation in permutation input form `(n, λ, π)`
with `λ ⊢ n` and `π ∈ S_n`. -/
@[ext] structure CharPermInput where
  /-- Degree `n` of the symmetric group `S_n`. -/
  n : ℕ
  /-- Partition `λ ⊢ n` indexing the irreducible Specht module. -/
  lam : n.Partition
  /-- Permutation `π ∈ S_n`. -/
  perm : Equiv.Perm (Fin n)
/-- Specht character value `χ^λ(π)` for a permutation input `(n, λ, π)`. -/
noncomputable def charPermVal (x : CharPermInput) : ℤ := TauCeti.spechtChar x.lam x.perm
/-- Unfolding lemma for `charPermVal`. -/
theorem charPermVal_def (x : CharPermInput) :
    charPermVal x = TauCeti.spechtChar x.lam x.perm := by rfl
/-- Squared character value `(χ^λ(π))^2` for a permutation input `(n, λ, π)`. -/
noncomputable def charSqPermVal (x : CharPermInput) : ℕ := (charPermVal x).natAbs ^ 2
/-- Unfolding lemma for `charSqPermVal`. -/
theorem charSqPermVal_def (x : CharPermInput) :
    charSqPermVal x = (charPermVal x).natAbs ^ 2 := by rfl
/-- Vanishing locus `{ (n, λ, π) | χ^λ(π) = 0 }` in permutation input form. -/
def charZeroPermLang : Set CharPermInput := {x | charPermVal x = 0}
/-- Unfolding lemma for `charZeroPermLang`. -/
theorem charZeroPermLang_def : charZeroPermLang = {x | charPermVal x = 0} := by rfl
/-- Membership characterization for `charZeroPermLang`. -/
@[simp, grind =] theorem mem_charZeroPermLang_iff {x : CharPermInput} :
    x ∈ charZeroPermLang ↔ charPermVal x = 0 := Iff.rfl
/-- Positivity locus `{ (n, λ, π) | χ^λ(π) ≥ 0 }` in permutation input form. -/
def charNonnegPermLang : Set CharPermInput := {x | 0 ≤ charPermVal x}
/-- Unfolding lemma for `charNonnegPermLang`. -/
theorem charNonnegPermLang_def : charNonnegPermLang = {x | 0 ≤ charPermVal x} := by rfl
/-- Membership characterization for `charNonnegPermLang`. -/
@[simp, grind =] theorem mem_charNonnegPermLang_iff {x : CharPermInput} :
    x ∈ charNonnegPermLang ↔ 0 ≤ charPermVal x := Iff.rfl
/-- An instance of symmetric group character evaluation in partition input form `(n, λ, μ)`
with `λ, μ ⊢ n`. -/
@[ext] structure CharPartitionInput where
  /-- Size `n` of the partitions `λ, μ ⊢ n`. -/
  n : ℕ
  /-- Partition `λ ⊢ n` indexing the irreducible Specht module. -/
  lam : n.Partition
  /-- Cycle-type partition `μ ⊢ n`. -/
  mu : n.Partition
/-- Specht character value `χ^λ(μ)` for a partition input `(n, λ, μ)`. -/
noncomputable def charPartitionVal (x : CharPartitionInput) : ℤ :=
  TauCeti.spechtCharValue x.lam x.mu
/-- Unfolding lemma for `charPartitionVal`. -/
theorem charPartitionVal_def (x : CharPartitionInput) :
    charPartitionVal x = TauCeti.spechtCharValue x.lam x.mu := by rfl
/-- Squared character value `(χ^λ(μ))^2` for a partition input `(n, λ, μ)`. -/
noncomputable def charSqPartitionVal (x : CharPartitionInput) : ℕ :=
  (charPartitionVal x).natAbs ^ 2
/-- Unfolding lemma for `charSqPartitionVal`. -/
theorem charSqPartitionVal_def (x : CharPartitionInput) :
    charSqPartitionVal x = (charPartitionVal x).natAbs ^ 2 := by rfl
/-- Vanishing locus `{ (n, λ, μ) | χ^λ(μ) = 0 }` in partition input form. -/
def charZeroPartitionLang : Set CharPartitionInput := {x | charPartitionVal x = 0}
/-- Unfolding lemma for `charZeroPartitionLang`. -/
theorem charZeroPartitionLang_def : charZeroPartitionLang = {x | charPartitionVal x = 0} := by rfl
/-- Membership characterization for `charZeroPartitionLang`. -/
@[simp, grind =] theorem mem_charZeroPartitionLang_iff {x : CharPartitionInput} :
    x ∈ charZeroPartitionLang ↔ charPartitionVal x = 0 := Iff.rfl
/-- Positivity locus `{ (n, λ, μ) | χ^λ(μ) ≥ 0 }` in partition input form. -/
def charNonnegPartitionLang : Set CharPartitionInput := {x | 0 ≤ charPartitionVal x}
/-- Unfolding lemma for `charNonnegPartitionLang`. -/
theorem charNonnegPartitionLang_def :
    charNonnegPartitionLang = {x | 0 ≤ charPartitionVal x} := by rfl
/-- Membership characterization for `charNonnegPartitionLang`. -/
@[simp, grind =] theorem mem_charNonnegPartitionLang_iff {x : CharPartitionInput} :
    x ∈ charNonnegPartitionLang ↔ 0 ≤ charPartitionVal x := Iff.rfl
/-- Self-delimiting unary token `1^k 0` on `Bool`. -/
def encUnaryTok (k : ℕ) : List Bool := List.replicate k true ++ [false]
/-- Self-delimiting unary encoding of a list of natural numbers: `encUnaryTok xs.length` followed
by the concatenation of `encUnaryTok a` for `a ∈ xs`. -/
def encUnaryList (xs : List ℕ) : List Bool := encUnaryTok xs.length ++ xs.flatMap encUnaryTok
/-- Canonical unary encoding of `CharPartitionInput` over `Bool`. -/
def encodeCharPartitionUnary (x : CharPartitionInput) : List Bool :=
  encUnaryList (partitionPartsList x.lam) ++ encUnaryList (partitionPartsList x.mu)
/-- Canonical LSB-first binary encoding of `CharPartitionInput` over `Bool`. -/
def encodeCharPartitionBinary (x : CharPartitionInput) : List Bool :=
  encodeBinaryNatList
    (x.n :: (partitionPartsList x.lam).length ::
      partitionPartsList x.lam ++ partitionPartsList x.mu)
/-- Canonical unary encoding of `CharPermInput` over `Bool`, encoding `λ` and the `n`-entry image
table `(π(0), ..., π(n - 1))` in unary. -/
def encodeCharPermUnary (x : CharPermInput) : List Bool :=
  encUnaryList (partitionPartsList x.lam) ++
    encUnaryList (List.ofFn fun i : Fin x.n ↦ (x.perm i).val)
/-- Canonical binary encoding of an integer `z : ℤ` (nonnegativity bit followed by LSB-first
binary digits of `z.natAbs`). -/
def encodeIntBinary (z : ℤ) : List Bool := decide (0 ≤ z) :: encodeBinaryNat z.natAbs
/-- Unfolding lemma for `encodeIntBinary`. -/
theorem encodeIntBinary_def (z : ℤ) :
    encodeIntBinary z = decide (0 ≤ z) :: encodeBinaryNat z.natAbs := by rfl
theorem encUnaryTok_append_injective :
    ∀ {k₁ k₂ : ℕ} {r₁ r₂ : List Bool},
      encUnaryTok k₁ ++ r₁ = encUnaryTok k₂ ++ r₂ → k₁ = k₂ ∧ r₁ = r₂
  | 0, 0, _, _, h => ⟨rfl, by simpa [encUnaryTok] using h⟩
  | 0, _ + 1, _, _, h => by simp [encUnaryTok, List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [encUnaryTok, List.replicate_succ] at h
  | k₁ + 1, k₂ + 1, _, _, h => by
    simp only [encUnaryTok, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hk, hr⟩ := encUnaryTok_append_injective h
    exact ⟨congrArg Nat.succ hk, hr⟩
private theorem flatMap_encUnaryTok_append_injective :
    ∀ {xs₁ xs₂ : List ℕ} {r₁ r₂ : List Bool},
      xs₁.length = xs₂.length →
      xs₁.flatMap encUnaryTok ++ r₁ = xs₂.flatMap encUnaryTok ++ r₂ → xs₁ = xs₂ ∧ r₁ = r₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, _ :: _, _, _, hlen, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hxy, htail⟩ := encUnaryTok_append_injective h
    obtain ⟨hxs, hr⟩ := flatMap_encUnaryTok_append_injective (by simpa using hlen) htail
    exact ⟨congrArg₂ (· :: ·) hxy hxs, hr⟩
theorem encUnaryList_append_injective {xs₁ xs₂ : List ℕ} {r₁ r₂ : List Bool}
    (h : encUnaryList xs₁ ++ r₁ = encUnaryList xs₂ ++ r₂) : xs₁ = xs₂ ∧ r₁ = r₂ := by
  simp only [encUnaryList, List.append_assoc] at h
  obtain ⟨hlen, htail⟩ := encUnaryTok_append_injective h
  exact flatMap_encUnaryTok_append_injective hlen htail
private theorem partitionPartsList_injective {n : ℕ} {lam₁ lam₂ : n.Partition}
    (h : partitionPartsList lam₁ = partitionPartsList lam₂) : lam₁ = lam₂ :=
  Nat.Partition.ext (by rw [← ofList_partitionPartsList lam₁, ← ofList_partitionPartsList lam₂, h])
/-- `encodeCharPartitionUnary` is injective. -/
theorem encodeCharPartitionUnary_injective : Function.Injective encodeCharPartitionUnary := by
  intro ⟨n₁, lam₁, mu₁⟩ ⟨n₂, lam₂, mu₂⟩ h
  obtain ⟨hlam, hmu_nil⟩ := encUnaryList_append_injective h
  obtain ⟨hmu, _⟩ := encUnaryList_append_injective (r₁ := []) (r₂ := []) (by simpa using hmu_nil)
  dsimp only at hlam hmu
  have hn : n₁ = n₂ := by rw [← partitionPartsList_sum lam₁, ← partitionPartsList_sum lam₂, hlam]
  subst hn; rw [partitionPartsList_injective hlam, partitionPartsList_injective hmu]
/-- `encodeCharPartitionBinary` is injective. -/
theorem encodeCharPartitionBinary_injective : Function.Injective encodeCharPartitionBinary := by
  intro ⟨n₁, lam₁, mu₁⟩ ⟨n₂, lam₂, mu₂⟩ h
  rcases List.cons.inj (encodeBinaryNatList_injective h) with ⟨hn, htail⟩
  rcases List.cons.inj htail with ⟨hlen, happ⟩
  dsimp only at hn hlen happ; subst hn
  obtain ⟨hlam, hmu⟩ := List.append_inj happ hlen
  rw [partitionPartsList_injective hlam, partitionPartsList_injective hmu]
/-- `encodeCharPermUnary` is injective. -/
theorem encodeCharPermUnary_injective : Function.Injective encodeCharPermUnary := by
  intro ⟨n₁, lam₁, perm₁⟩ ⟨n₂, lam₂, perm₂⟩ h
  obtain ⟨hlam, hperm_nil⟩ := encUnaryList_append_injective h
  obtain ⟨hperm, _⟩ :=
    encUnaryList_append_injective (r₁ := []) (r₂ := []) (by simpa using hperm_nil)
  dsimp only at hlam hperm
  have hn : n₁ = n₂ := by rw [← partitionPartsList_sum lam₁, ← partitionPartsList_sum lam₂, hlam]
  subst hn
  have hp : perm₁ = perm₂ := Equiv.ext fun i ↦ Fin.ext (by
    simpa [i.isLt] using congrArg (fun l ↦ l.getD i.1 0) hperm)
  rw [partitionPartsList_injective hlam, hp]
/-- `encodeIntBinary` is injective. -/
theorem encodeIntBinary_injective : Function.Injective encodeIntBinary := by
  intro z₁ z₂ h; simp only [encodeIntBinary, List.cons.injEq, decide_eq_decide] at h
  have habs := encodeBinaryNat_injective h.2; omega
end InputCarriers

/-! ### Section 2: Canonical Permutation of Cycle Type `μ` and Polynomial-Time Bridges -/
section EncodingBridges
/-- Explicit permutation in `S_n` whose disjoint cycles are consecutive blocks of sizes
`partitionPartsList μ`. -/
def permOfCycleType {n : ℕ} (μ : n.Partition) : Equiv.Perm (Fin n) :=
  let ds := partitionPartsList μ
  let hsum : (∑ i : Fin ds.length, ds[i]) = n := by
    simpa only [Fin.getElem_fin] using (Fin.sum_univ_getElem ds).trans (partitionPartsList_sum μ)
  Equiv.permCongr (finSigmaFinEquiv.trans (finCongr hsum))
    (Equiv.Perm.sigmaCongrRight fun i : Fin ds.length ↦ finRotate ds[i])
/-- `(permOfCycleType μ).partition` has the same parts multiset as `μ`. -/
theorem parts_partition_permOfCycleType {n : ℕ} (μ : n.Partition) :
    (permOfCycleType μ).partition.parts = μ.parts := by
  rw [permOfCycleType, Equiv.Perm.parts_partition_permCongr,
    Equiv.Perm.parts_partition_sigmaCongrRight]
  have hfin : ∀ i : Fin (partitionPartsList μ).length,
      (finRotate (partitionPartsList μ)[i]).partition.parts = {(partitionPartsList μ)[i]} :=
    fun i ↦ TauCeti.parts_partition_finRotate
      (Nat.ne_of_gt (partitionPartsList_pos μ _ (List.getElem_mem i.isLt)))
  simp only [hfin, ← ofList_partitionPartsList μ]
  have hsum_sing : ∀ (l : List ℕ), (∑ i : Fin l.length, ({l[i]} : Multiset ℕ)) = l := fun l ↦ by
    rw [← List.sum_ofFn]
    have hrec : ∀ m : List ℕ, (m.map (fun x ↦ ({x} : Multiset ℕ))).sum = m := fun m ↦ by
      induction m with | nil => rfl | cons a as ih => simp [ih]
    rw [← hrec l]; congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
  exact hsum_sing (partitionPartsList μ)
/-- `(permOfCycleType μ).partition` equals `μ` (after casting `Fintype.card (Fin n) = n`). -/
theorem partition_permOfCycleType {n : ℕ} (μ : n.Partition) :
    (Fintype.card_fin n ▸ (permOfCycleType μ).partition : n.Partition) = μ := by
  refine Nat.Partition.ext ?_
  have hcast : ∀ (m : ℕ) (p : m.Partition) (hm : m = n), (hm ▸ p).parts = p.parts := by
    rintro m p rfl; rfl
  rw [hcast, parts_partition_permOfCycleType]
/-- Evaluating `TauCeti.spechtChar lam` at `permOfCycleType μ` equals
`TauCeti.spechtCharValue lam μ`. -/
theorem spechtChar_permOfCycleType {n : ℕ} (lam μ : n.Partition) :
    TauCeti.spechtChar lam (permOfCycleType μ) = TauCeti.spechtCharValue lam μ := by
  rw [TauCeti.spechtChar_eq_value]; congr 1
  exact Nat.Partition.ext ((TauCeti.parts_partitionEquivConjClasses_symm_mk n _).trans
    (parts_partition_permOfCycleType μ))
/-- Map a partition-form character input `(n, λ, μ)` to permutation form
`(n, λ, permOfCycleType μ)`. -/
def toPermInput (x : CharPartitionInput) : CharPermInput := ⟨x.n, x.lam, permOfCycleType x.mu⟩
/-- `toPermInput` preserves the Specht character value. -/
theorem charPermVal_toPermInput (x : CharPartitionInput) :
    charPermVal (toPermInput x) = charPartitionVal x := spechtChar_permOfCycleType x.lam x.mu
/-- Map a permutation-form character input `(n, λ, π)` to partition form `(n, λ, π.partition)`. -/
def toPartitionInput (x : CharPermInput) : CharPartitionInput :=
  ⟨x.n, x.lam, Fintype.card_fin x.n ▸ x.perm.partition⟩
/-- `toPartitionInput` preserves the Specht character value. -/
theorem charPartitionVal_toPartitionInput (x : CharPermInput) :
    charPartitionVal (toPartitionInput x) = charPermVal x := by
  dsimp only [charPartitionVal, charPermVal, toPartitionInput]
  rw [TauCeti.spechtChar_eq_value]; congr 1; refine Nat.Partition.ext ?_
  have hcast : ∀ (m : ℕ) (p : m.Partition) (hm : m = x.n), (hm ▸ p).parts = p.parts := by
    rintro m p rfl; rfl
  rw [hcast, TauCeti.parts_partitionEquivConjClasses_symm_mk]

section PolyTimeHelpers
private abbrev BoolListEnc : List Bool → List Bool := id
section Comb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (ea : α → List αΓ) (eb : β → List βΓ) (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea BoolListEnc f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pappend {f g : α → List Bool} (hf : ComputableInPolyTime ea BoolListEnc f)
    (hg : ComputableInPolyTime ea BoolListEnc g) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {b : α → Bool} {f : α → List Bool} (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea BoolListEnc f) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma pencUnaryTok [Finite αΓ] {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ encUnaryTok (f x)) :=
  (pappend ((hf.prodMk (pconst ea encodeBool true)).comp computableInPolyTime_list_replicate)
    (pconst ea BoolListEnc [false])).of_eq fun _ ↦ rfl
private lemma pslice [Finite αΓ] {w : α → List Bool} {start len : α → ℕ}
    (hw : ComputableInPolyTime ea BoolListEnc w) (hstart : ComputableInPolyTime ea unaryUnit start)
    (hlen : ComputableInPolyTime ea unaryUnit len) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ ((w x).drop (start x)).take (len x)) := by
  have hrem := psub (hw.comp (computableInPolyTime_length BoolListEnc)) hstart
  have hmin : ComputableInPolyTime ea unaryUnit (fun x ↦ min (len x) ((w x).length - start x)) :=
    (ComputableInPolyTime.ite (ple hlen hrem) hlen hrem).of_eq fun x ↦ by
      by_cases h : len x ≤ (w x).length - start x
      · simp [h]
      · simp [h, min_eq_right (Nat.le_of_not_le h)]
  refine (hmin.build_bool_list
    (pgetD (pfst.comp hw) (padd (pfst.comp hstart) psnd))).of_eq fun x ↦ ?_
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range, lt_min_iff] at hi
  simp [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show start x + i < (w x).length by omega)]
private lemma plistEq [Finite αΓ] {f g : α → List Bool}
    (hf : ComputableInPolyTime ea BoolListEnc f) (hg : ComputableInPolyTime ea BoolListEnc g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) := by
  have hlenF := hf.comp (computableInPolyTime_length BoolListEnc)
  refine ((peq hlenF (hg.comp (computableInPolyTime_length BoolListEnc))).and
    (hlenF.forall_lt ((pgetD (pfst.comp hf) psnd).beq_bool (pgetD (pfst.comp hg) psnd)))).of_eq
    fun x ↦ Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨fun ⟨hl, hall⟩ ↦ List.ext_getElem hl fun i hi _ ↦ ?_,
    fun h ↦ ⟨congrArg List.length h, fun i _ ↦ by dsimp only [Function.comp_apply]; rw [h]⟩⟩
  have h1 := hall i hi
  dsimp only [Function.comp_apply] at h1 hl
  have hgi : i < (g x).length := hl ▸ hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hgi] at h1
  exact h1
end Comb

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with | zero => simp | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]
private def nthFalseEnd (L : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => ((List.range L.length).filter
      fun i ↦ decide (((List.range i).filter fun j ↦ !(L.getD j false)).length ≤ k)).length
private def readTok (L : List Bool) (k : ℕ) : ℕ :=
  nthFalseEnd L (k + 1) - nthFalseEnd L k - 1
private lemma pnthFalseEnd {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {w : α → List Bool} {k : α → ℕ}
    (hw : ComputableInPolyTime ea BoolListEnc w) (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ nthFalseEnd (w x) (k x)) := by
  have hcnt := (hw.comp (computableInPolyTime_length BoolListEnc)).count_lt
    (ple (psnd.count_lt (pgetD (pfst.comp (pfst.comp hw)) psnd).not)
      (psub (pfst.comp hk) (pconst _ unaryUnit 1)))
  exact (ComputableInPolyTime.ite (peq hk (pconst ea unaryUnit 0)) (pconst ea unaryUnit 0)
    hcnt).of_eq fun x ↦ by rcases hk : k x with _ | k' <;> simp [nthFalseEnd, hk]
private lemma preadTok {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {w : α → List Bool} {k : α → ℕ}
    (hw : ComputableInPolyTime ea BoolListEnc w) (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ readTok (w x) (k x)) :=
  psub (psub (pnthFalseEnd hw (hk.comp computableInPolyTime_succ_unary)) (pnthFalseEnd hw hk))
    (pconst ea unaryUnit 1)
private lemma false_count_encUnaryTok_append (d : ℕ) (rest : List Bool) :
    (∀ i ≤ d, ((List.range i).filter fun j ↦ !((encUnaryTok d ++ rest).getD j false)).length = 0) ∧
    (∀ i, ((List.range (d + 1 + i)).filter
      fun j ↦ !((encUnaryTok d ++ rest).getD j false)).length =
      1 + ((List.range i).filter fun j ↦ !(rest.getD j false)).length) := by
  let L := encUnaryTok d ++ rest
  have htrue : ∀ j < d, L.getD j false = true := fun j hj ↦ by
    simp [L, encUnaryTok, List.getD_eq_getElem?_getD, List.getElem?_append_left, hj]
  have hfalse : L.getD d false = false := by simp [L, encUnaryTok, List.getD_eq_getElem?_getD]
  have hrest : ∀ q, L.getD (d + 1 + q) false = rest.getD q false := fun q ↦ by
    have hlen : (encUnaryTok d).length = d + 1 := by simp [encUnaryTok]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
  refine ⟨fun i hi ↦ List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun j hj ↦ by
    rw [htrue j (by have := List.mem_range.mp hj; omega)]; decide), fun i ↦ ?_⟩
  rw [list_range_add (d + 1) i, List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append, List.filter_cons, List.filter_nil, hfalse]
  have h0 : ((List.range d).filter fun j ↦ !(L.getD j false)).length = 0 :=
    List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun j hj ↦ by
      rw [htrue j (List.mem_range.mp hj)]; decide)
  have htail : (((List.range i).map (d + 1 + ·)).filter fun j ↦ !(L.getD j false)).length =
      ((List.range i).filter fun j ↦ !(rest.getD j false)).length := by
    rw [List.filter_map, List.length_map]; congr 1
    exact List.filter_congr fun q _ ↦ by dsimp only [Function.comp_def]; rw [hrest q]
  rw [h0, htail]; simp
private lemma nthFalseEnd_flatMap_encUnaryTok :
    ∀ (xs : List ℕ) (rest : List Bool) (k : ℕ), k ≤ xs.length →
      nthFalseEnd (xs.flatMap encUnaryTok ++ rest) k = (xs.take k).sum + k
  | _, _, 0, _ => by simp [nthFalseEnd]
  | [], _, _ + 1, hk => by simp at hk
  | d :: ds, rest, k + 1, hk => by
    simp only [List.flatMap_cons, List.append_assoc, List.take_succ_cons, List.sum_cons]
    let tail := ds.flatMap encUnaryTok ++ rest
    have hlen : (encUnaryTok d ++ tail).length = (d + 1) + tail.length := by
      simp [encUnaryTok]; omega
    rw [nthFalseEnd, hlen, list_range_add (d + 1) tail.length, List.filter_append,
      List.length_append]
    have hpre : ((List.range (d + 1)).filter fun i ↦
        decide (((List.range i).filter fun j ↦ !((encUnaryTok d ++ tail).getD j false)).length ≤
          k)).length = d + 1 := by
      rw [List.filter_eq_self.mpr fun i hi ↦ ?_, List.length_range]
      rw [(false_count_encUnaryTok_append d tail).1 i (by have := List.mem_range.mp hi; omega)]
      simp
    have hpost : (((List.range tail.length).map (d + 1 + ·)).filter fun i ↦
        decide (((List.range i).filter fun j ↦ !((encUnaryTok d ++ tail).getD j false)).length ≤
          k)).length = nthFalseEnd tail k := by
      rw [List.filter_map, List.length_map]
      rcases k with _ | k'
      · simp only [nthFalseEnd, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro q _; dsimp only [Function.comp_def]
        rw [(false_count_encUnaryTok_append d tail).2 q]; simp
      · simp only [nthFalseEnd]; congr 1
        refine List.filter_congr fun q _ ↦ ?_
        dsimp only [Function.comp_def]
        rw [(false_count_encUnaryTok_append d tail).2 q, decide_eq_decide]; omega
    rw [hpre, hpost, nthFalseEnd_flatMap_encUnaryTok ds rest k (by simpa using hk)]; omega
private lemma readTok_flatMap_encUnaryTok {xs : List ℕ} {rest : List Bool} {k : ℕ}
    (hk : k < xs.length) : readTok (xs.flatMap encUnaryTok ++ rest) k = xs[k] := by
  rw [readTok, nthFalseEnd_flatMap_encUnaryTok xs rest (k + 1) (by omega),
    nthFalseEnd_flatMap_encUnaryTok xs rest k (by omega), List.take_add_one,
    List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append, List.sum_singleton]; omega
private lemma readTok_encUnaryList {xs ys : List ℕ} :
    readTok (encUnaryList xs ++ encUnaryList ys) 0 = xs.length ∧
    (∀ i (hi : i < xs.length), readTok (encUnaryList xs ++ encUnaryList ys) (i + 1) = xs[i]) ∧
    nthFalseEnd (encUnaryList xs ++ encUnaryList ys) (xs.length + 1) = (encUnaryList xs).length ∧
    readTok (encUnaryList xs ++ encUnaryList ys) (xs.length + 1) = ys.length ∧
    (∀ j (hj : j < ys.length),
      readTok (encUnaryList xs ++ encUnaryList ys) (xs.length + 2 + j) = ys[j]) := by
  have heq : encUnaryList xs ++ encUnaryList ys =
      (xs.length :: xs).flatMap encUnaryTok ++ encUnaryList ys := by
    simp [encUnaryList, List.append_assoc]
  have heq2 : encUnaryList xs ++ encUnaryList ys =
      ((xs.length :: xs) ++ (ys.length :: ys)).flatMap encUnaryTok ++ [] := by
    simp [encUnaryList, List.flatMap_append, List.append_assoc]
  have hlen_xs : (encUnaryList xs).length = xs.sum + (xs.length + 1) + xs.length := by
    have h1 : ∀ l : List ℕ, (l.flatMap encUnaryTok).length = l.sum + l.length := fun l ↦ by
      induction l with | nil => rfl | cons a as ih => simp [encUnaryTok, ih]; omega
    simp only [encUnaryList, encUnaryTok, List.length_append, List.length_replicate,
      List.length_singleton, h1]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := readTok_flatMap_encUnaryTok (xs := xs.length :: xs) (rest := encUnaryList ys)
      (k := 0) (by simp); rwa [← heq] at h
  · intro i hi
    have h := readTok_flatMap_encUnaryTok (xs := xs.length :: xs) (rest := encUnaryList ys)
      (k := i + 1) (by simp; omega); rwa [← heq] at h
  · have hnth := nthFalseEnd_flatMap_encUnaryTok (xs.length :: xs) (encUnaryList ys)
      (xs.length + 1) le_rfl
    rw [← heq] at hnth; rw [hnth, show xs.length + 1 = (xs.length :: xs).length from rfl,
      List.take_length, List.sum_cons, hlen_xs]; simp only [List.length_cons]; omega
  · have h := readTok_flatMap_encUnaryTok (xs := (xs.length :: xs) ++ (ys.length :: ys))
      (rest := []) (k := xs.length + 1) (by simp)
    rw [← heq2] at h; exact h.trans (by simp [List.getElem_append_right])
  · intro j hj
    have h := readTok_flatMap_encUnaryTok (xs := (xs.length :: xs) ++ (ys.length :: ys))
      (rest := []) (k := xs.length + 2 + j) (by simp; omega)
    rw [← heq2] at h
    exact h.trans (by
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons,
        show xs.length + 2 + j - (xs.length + 1) = j + 1 by omega, List.getElem_cons_succ])

private lemma range_filter_lt_length (m v : ℕ) (hv : v ≤ m) :
    ((List.range m).filter fun t ↦ decide (t < v)).length = v := by
  induction m with
  | zero => simp [show v = 0 by omega]
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : v = m + 1
    · subst h; rw [List.filter_eq_self.mpr fun t ht ↦
        decide_eq_true (by have := List.mem_range.mp ht; omega)]; simp
    · simp [ih (by omega), show ¬ m < v by omega]
private def cycleBlock (off : ℕ) : ℕ → List ℕ
  | 0 => []
  | d' + 1 => (List.range d').map (fun j ↦ off + j + 1) ++ [off]
private def permOfCycleTypeList (off : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => cycleBlock off d ++ permOfCycleTypeList (off + d) ds
private lemma finSigmaFinEquiv_val_take {ds : List ℕ} (k : Fin ds.length) (r : Fin ds[k]) :
    (finSigmaFinEquiv (⟨k, r⟩ : (i : Fin ds.length) × Fin ds[i])).val =
      (ds.take k.1).sum + r.val := by
  rw [finSigmaFinEquiv_apply]; congr 1
  have hlen : (ds.take k.1).length = k.1 := List.length_take_of_le (le_of_lt k.isLt)
  rw [← Fin.sum_univ_getElem (ds.take k.1), ← Fin.sum_congr' _ hlen]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [List.getElem_take]
private lemma permOfCycleTypeList_eq_ofFn (ds : List ℕ) (hpos : ∀ d ∈ ds, 0 < d) (off : ℕ) :
    permOfCycleTypeList off ds =
      List.ofFn fun i : Fin (∑ k : Fin ds.length, ds[k]) ↦
        off + (Equiv.permCongr finSigmaFinEquiv
          (Equiv.Perm.sigmaCongrRight fun k : Fin ds.length ↦ finRotate ds[k]) i).val := by
  have hlen_list : ∀ (l : List ℕ) (o : ℕ), (permOfCycleTypeList o l).length = l.sum := fun l ↦ by
    induction l with | nil => intro _; rfl | cons a as ih =>
      intro o; cases a
      · simp [permOfCycleTypeList, cycleBlock, ih]
      · simp [permOfCycleTypeList, cycleBlock, ih]; omega
  have hget : ∀ (l : List ℕ) (hl : ∀ d ∈ l, 0 < d) (o : ℕ) (k : Fin l.length) (r : Fin l[k]),
      ∃ hlt : (l.take k.1).sum + r.val < (permOfCycleTypeList o l).length,
        (permOfCycleTypeList o l)[(l.take k.1).sum + r.val]'hlt =
          o + (l.take k.1).sum + (finRotate l[k] r).val := by
    intro l; induction l with | nil => intro _ _ k; exact k.elim0 | cons a as ih =>
      intro hl o k r
      obtain ⟨a', ha'⟩ :=
        Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hl a (List.mem_cons_self ..)))
      have ha_eq : a = a' + 1 := ha'; subst ha_eq
      have has : ∀ d ∈ as, 0 < d := fun d hd ↦ hl d (List.mem_cons_of_mem _ hd)
      have hcb_len : (cycleBlock o (a' + 1)).length = a' + 1 := by simp [cycleBlock]
      cases k using Fin.cases with
      | zero =>
        have hrlt : r.val < a' + 1 := by simpa using r.isLt
        refine ⟨by rw [hlen_list]; simp; omega, ?_⟩
        simp only [Fin.val_zero, List.take_zero, List.sum_nil, zero_add, add_zero,
          permOfCycleTypeList]
        rw [List.getElem_append_left (by rw [hcb_len]; exact hrlt)]
        change (cycleBlock o (a' + 1))[r.val]'(by rw [hcb_len]; exact hrlt) =
          o + (finRotate (a' + 1) ⟨r.val, hrlt⟩).val
        by_cases hlast : r.val < a'
        · simp only [cycleBlock]
          rw [List.getElem_append_left (by simp [hlast]), List.getElem_map, List.getElem_range]
          have hrot : (finRotate (a' + 1) ⟨r.val, hrlt⟩).val = r.val + 1 := by
            simp [finRotate, hlast]; omega
          rw [hrot]; omega
        · have hreq : r.val = a' := by omega
          simp only [cycleBlock]
          rw [List.getElem_append_right (by simp [hreq]), List.getElem_singleton]
          have hrot : (finRotate (a' + 1) ⟨r.val, hrlt⟩).val = 0 := by simp [finRotate, hreq]
          rw [hrot, add_zero]
      | succ k' =>
        obtain ⟨hlt_sub, hget_sub⟩ := ih has (o + (a' + 1)) k' r
        have htake : (((a' + 1) :: as).take k'.succ.val).sum = (a' + 1) + (as.take k'.1).sum := by
          simp [List.take_succ_cons]
        refine ⟨by simp only [htake, permOfCycleTypeList, List.length_append, hcb_len]; omega, ?_⟩
        simp only [permOfCycleTypeList]
        rw [List.getElem_append_right (by rw [htake, hcb_len]; omega)]
        have hsub : (((a' + 1) :: as).take k'.succ.val).sum + r.val -
            (cycleBlock o (a' + 1)).length = (as.take k'.1).sum + r.val := by
          rw [htake, hcb_len]; omega
        have hcongr : (permOfCycleTypeList (o + (a' + 1)) as)[(((a' + 1) :: as).take
            k'.succ.val).sum + r.val - (cycleBlock o (a' + 1)).length]'(by omega) =
            (permOfCycleTypeList (o + (a' + 1)) as)[(as.take k'.1).sum + r.val]'hlt_sub := by
          congr 1
        rw [hcongr, hget_sub, htake]
        change o + (a' + 1) + (as.take k'.1).sum + (finRotate as[k'] r).val =
          o + (a' + 1 + (as.take k'.1).sum) + (finRotate as[k'] r).val; omega
  have hsum : (∑ k : Fin ds.length, ds[k]) = ds.sum := by
    simpa only [Fin.getElem_fin] using Fin.sum_univ_getElem ds
  refine List.ext_getElem (by rw [hlen_list, List.length_ofFn, hsum]) fun idx hidx hidx2 ↦ ?_
  rw [List.getElem_ofFn]; have hidx' : idx < ∑ k : Fin ds.length, ds[k] := by simpa using hidx2
  obtain ⟨⟨k, r⟩, hkr⟩ := finSigmaFinEquiv.surjective ⟨idx, hidx'⟩
  have hidx_eq : idx = (ds.take k.1).sum + r.val := by
    have := congrArg Fin.val hkr; rw [finSigmaFinEquiv_val_take] at this; exact this.symm
  obtain ⟨hlt, hval⟩ := hget ds hpos off k r
  have hperm_val : (Equiv.permCongr finSigmaFinEquiv
      (Equiv.Perm.sigmaCongrRight fun j : Fin ds.length ↦ finRotate ds[j]) ⟨idx, hidx'⟩).val =
      (ds.take k.1).sum + (finRotate ds[k] r).val := by
    rw [Equiv.permCongr_apply, ← hkr, Equiv.symm_apply_apply]
    exact finSigmaFinEquiv_val_take k (finRotate ds[k] r)
  rw [hperm_val, ← add_assoc]
  exact (show (permOfCycleTypeList off ds)[idx]'hidx =
      (permOfCycleTypeList off ds)[(ds.take k.1).sum + r.val]'hlt by congr 1).trans hval
private lemma permOfCycleType_ofFn_eq {n : ℕ} (μ : n.Partition) :
    (List.ofFn fun i : Fin n ↦ (permOfCycleType μ i).val) =
      permOfCycleTypeList 0 (partitionPartsList μ) := by
  rw [permOfCycleTypeList_eq_ofFn (partitionPartsList μ) (partitionPartsList_pos μ) 0]
  have hsum : (∑ k : Fin (partitionPartsList μ).length, (partitionPartsList μ)[k]) = n := by
    simpa only [Fin.getElem_fin] using
      (Fin.sum_univ_getElem (partitionPartsList μ)).trans (partitionPartsList_sum μ)
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hsum]) fun idx hidx _ ↦ ?_
  simp only [List.length_ofFn] at hidx
  simp only [List.getElem_ofFn, zero_add, permOfCycleType, Equiv.permCongr_apply, Equiv.trans_apply,
    Equiv.symm_trans_apply, finCongr_apply, Fin.val_cast]; rfl
private lemma flatMap_cycleBlock_prefix {ds : List ℕ} :
    ∀ off : ℕ, (permOfCycleTypeList off ds).flatMap encUnaryTok =
      (List.range ds.length).flatMap fun j ↦
        (cycleBlock (off + (ds.take j).sum) (ds.getD j 0)).flatMap encUnaryTok := by
  induction ds with | nil => intro _; simp [permOfCycleTypeList] | cons d ds ih =>
    intro off
    rw [permOfCycleTypeList, List.flatMap_append, ih (off + d), List.length_cons,
      show ds.length + 1 = 1 + ds.length by omega, list_range_add 1 ds.length, List.flatMap_append]
    congr 1
    · simp [List.range_one]
    · rw [List.flatMap_map]; refine List.flatMap_congr fun j _ ↦ ?_
      rw [show 1 + j = j + 1 by omega, List.take_succ_cons, List.sum_cons, List.getD_cons_succ,
        Nat.add_assoc]
private lemma nthFalseEnd_encUnaryList_prefix {xs ys : List ℕ} {j : ℕ} (hj : j ≤ ys.length) :
    nthFalseEnd (encUnaryList xs ++ encUnaryList ys) (xs.length + 2 + j) -
      nthFalseEnd (encUnaryList xs ++ encUnaryList ys) (xs.length + 2) - j = (ys.take j).sum := by
  have heq : encUnaryList xs ++ encUnaryList ys =
      ((xs.length :: xs) ++ (ys.length :: ys)).flatMap encUnaryTok ++ [] := by
    simp [encUnaryList, List.flatMap_append, List.append_assoc]
  rw [heq, nthFalseEnd_flatMap_encUnaryTok _ _ (xs.length + 2 + j) (by simp; omega),
    nthFalseEnd_flatMap_encUnaryTok _ _ (xs.length + 2) (by simp)]
  have htake1 : ((xs.length :: xs) ++ (ys.length :: ys)).take (xs.length + 2 + j) =
      (xs.length :: xs) ++ (ys.length :: ys.take j) := by
    rw [List.take_append, show (xs.length :: xs).length = xs.length + 1 by simp,
      List.take_of_length_le (by simp; omega),
      show xs.length + 2 + j - (xs.length + 1) = j + 1 by omega, List.take_succ_cons]
  have htake0 : ((xs.length :: xs) ++ (ys.length :: ys)).take (xs.length + 2) =
      (xs.length :: xs) ++ [ys.length] := by
    rw [List.take_append, show (xs.length :: xs).length = xs.length + 1 by simp,
      List.take_of_length_le (by simp), show xs.length + 2 - (xs.length + 1) = 1 by omega]; rfl
  rw [htake1, htake0, List.sum_append, List.sum_append, List.sum_cons, List.sum_cons,
    List.sum_singleton]; omega

/-- Translating a partition-form character input `(n, λ, μ)` into permutation form
`(n, λ, permOfCycleType μ)` is computable in polynomial time in unary. -/
theorem computableInPolyTime_toPermInput :
    ComputableInPolyTime encodeCharPartitionUnary encodeCharPermUnary toPermInput := by
  let offFn (L : List Bool) (j : ℕ) : ℕ :=
    nthFalseEnd L (readTok L 0 + 2 + j) - nthFalseEnd L (readTok L 0 + 2) - j
  let stepFn (p : List Bool × ℕ) : List Bool :=
    let off := offFn p.1 p.2; let d := readTok p.1 (readTok p.1 0 + 2 + p.2)
    if decide (d = 0) then []
    else (List.range (d - 1)).flatMap (fun r ↦ encUnaryTok (off + r + 1)) ++ encUnaryTok off
  let f (L : List Bool) : List Bool :=
    let ℓ := readTok L 0; let m := readTok L (ℓ + 1)
    L.take (nthFalseEnd L (ℓ + 1)) ++ encUnaryTok (offFn L m) ++
      (List.range m).flatMap fun j ↦ stepFn (L, j)
  have hℓ := preadTok (computableInPolyTime_id BoolListEnc) (pconst BoolListEnc unaryUnit 0)
  have hm :=
    preadTok (computableInPolyTime_id BoolListEnc) (padd hℓ (pconst BoolListEnc unaryUnit 1))
  have hlamPref : ComputableInPolyTime BoolListEnc BoolListEnc
      (fun L ↦ L.take (nthFalseEnd L (readTok L 0 + 1))) :=
    (pslice (computableInPolyTime_id BoolListEnc) (pconst BoolListEnc unaryUnit 0)
      (pnthFalseEnd (computableInPolyTime_id BoolListEnc)
        (padd hℓ (pconst BoolListEnc unaryUnit 1)))).of_eq fun _ ↦ rfl
  have hoffP : ComputableInPolyTime (encodeProdList BoolListEnc unaryUnit) unaryUnit
      (fun p : List Bool × ℕ ↦ offFn p.1 p.2) :=
    psub (psub (pnthFalseEnd pfst (padd (padd (pfst.comp hℓ) (pconst _ unaryUnit 2)) psnd))
      (pnthFalseEnd pfst (padd (pfst.comp hℓ) (pconst _ unaryUnit 2)))) psnd
  have hdP := preadTok (ea := encodeProdList BoolListEnc unaryUnit) pfst
    (padd (padd (pfst.comp hℓ) (pconst _ unaryUnit 2)) psnd)
  have hstepP : ComputableInPolyTime (encodeProdList BoolListEnc unaryUnit) BoolListEnc stepFn :=
    ComputableInPolyTime.ite (peq hdP (pconst _ unaryUnit 0)) (pconst _ BoolListEnc [])
      (pappend ((psub hdP (pconst _ unaryUnit 1)).build_flatMap_bool
        (pencUnaryTok (padd (padd (pfst.comp hoffP) psnd) (pconst _ unaryUnit 1))))
        (pencUnaryTok hoffP))
  have hfP : ComputableInPolyTime BoolListEnc BoolListEnc f :=
    pappend (pappend hlamPref
      (pencUnaryTok (((computableInPolyTime_id BoolListEnc).prodMk hm).comp hoffP)))
      (hm.build_flatMap_bool hstepP)
  refine hfP.reencode fun x ↦ ?_
  let xs := partitionPartsList x.lam; let ys := partitionPartsList x.mu
  have hrt := readTok_encUnaryList (xs := xs) (ys := ys)
  change encUnaryList xs ++
      encUnaryList (List.ofFn fun i : Fin x.n ↦ (permOfCycleType x.mu i).val) =
    f (encUnaryList xs ++ encUnaryList ys)
  dsimp only [f]; rw [hrt.1, hrt.2.2.1, hrt.2.2.2.1, List.take_left]
  have hn : offFn (encUnaryList xs ++ encUnaryList ys) ys.length = x.n := by
    dsimp only [offFn]; rw [hrt.1, nthFalseEnd_encUnaryList_prefix le_rfl, List.take_length]
    exact partitionPartsList_sum x.mu
  have hrhs_enc : encUnaryList (List.ofFn fun i : Fin x.n ↦ (permOfCycleType x.mu i).val) =
      encUnaryTok x.n ++ (permOfCycleTypeList 0 ys).flatMap encUnaryTok := by
    rw [encUnaryList, List.length_ofFn, permOfCycleType_ofFn_eq x.mu]
  rw [hn, hrhs_enc, flatMap_cycleBlock_prefix 0, ← List.append_assoc]; congr 1
  refine List.flatMap_congr fun j hj ↦ ?_
  have hjlt : j < ys.length := List.mem_range.mp hj
  have hoff_j : offFn (encUnaryList xs ++ encUnaryList ys) j = (ys.take j).sum := by
    dsimp only [offFn]; rw [hrt.1, nthFalseEnd_encUnaryList_prefix (le_of_lt hjlt)]
  have hpos : 0 < ys[j] := partitionPartsList_pos x.mu _ (List.getElem_mem hjlt)
  dsimp only [stepFn]
  rw [hrt.1, hoff_j, hrt.2.2.2.2 j hjlt, zero_add, List.getD_eq_getElem ys 0 hjlt]
  rcases hyj : ys[j] with _ | d'
  · omega
  · simp [cycleBlock, List.flatMap_append, List.flatMap_map]

private def permPowVal (L : List Bool) (i : ℕ) : ℕ → ℕ
  | 0 => i | k + 1 => readTok L (readTok L 0 + 2 + permPowVal L i k)
private def isCycleMinVal (L : List Bool) (n i : ℕ) : Bool :=
  (List.range n).all fun t ↦ decide (i ≤ permPowVal L i t)
private def cycleLenVal (L : List Bool) (n i : ℕ) : ℕ :=
  ((List.range n).filter fun t ↦
    (List.range t).all fun s ↦ decide (permPowVal L i (s + 1) ≠ i)).length
private lemma ppermPowVal :
    ComputableInPolyTime (encodeProdList (encodeProdList BoolListEnc unaryUnit) unaryUnit)
      unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ permPowVal q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList BoolListEnc unaryUnit) unaryUnit
  let encStep := encodeProdList (encodeProdList enc unaryUnit) BoolListEnc
  let step : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    List.replicate (readTok p.1.1.1.1 (readTok p.1.1.1.1 0 + 2 + p.2.length)) true
  have hL : ComputableInPolyTime encStep BoolListEnc
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool ↦ p.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hstep : ComputableInPolyTime encStep BoolListEnc step :=
    ((preadTok hL (padd (padd (preadTok hL (pconst _ unaryUnit 0)) (pconst _ unaryUnit 2))
      (psnd.comp (computableInPolyTime_length BoolListEnc)))).prodMk
      (pconst _ encodeBool true)).comp computableInPolyTime_list_replicate
  have hinit : ComputableInPolyTime enc BoolListEnc
      (fun q : (List Bool × ℕ) × ℕ ↦ List.replicate q.1.2 true) :=
    ((pfst.comp psnd).prodMk (pconst _ encodeBool true)).comp computableInPolyTime_list_replicate
  have hinv : ∀ (q : (List Bool × ℕ) × ℕ) (k : ℕ),
      (iterUnary step (fun q ↦ List.replicate q.1.2 true) q k).length = permPowVal q.1.1 q.1.2 k :=
    fun q k ↦ by
      induction k with | zero => simp [permPowVal] | succ k ih => simp [step, permPowVal, ih]
  have hiter : ComputableInPolyTime enc BoolListEnc
      (fun q : (List Bool × ℕ) × ℕ ↦ iterUnary step (fun q ↦ List.replicate q.1.2 true) q q.2) := by
    refine psnd.iterate_unary hinit hstep Polynomial.X fun q j _ ↦ ?_
    cases j with
    | zero => simp [length_encodeProdList, length_unaryUnit]; omega
    | succ j' =>
      rw [iterUnary_succ]
      have hread_le : ∀ (L : List Bool) (k : ℕ), readTok L k ≤ L.length := fun L k ↦ by
        have : nthFalseEnd L (k + 1) ≤ L.length := by
          simp only [nthFalseEnd]; exact (List.length_filter_le _ _).trans (by simp)
        simp only [readTok]; omega
      have h1 := hread_le q.1.1 (readTok q.1.1 0 + 2 +
        (iterUnary step (fun q ↦ List.replicate q.1.2 true) q j').length)
      change (List.replicate _ true).length ≤ _
      simp only [List.length_replicate, Polynomial.eval_X, length_encodeProdList, id_eq,
        length_unaryUnit]; omega
  exact (hiter.comp (computableInPolyTime_length BoolListEnc)).of_eq fun q ↦ hinv q q.2
private lemma permPowVal_eq {n : ℕ} (lam : n.Partition) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ∀ k : ℕ, permPowVal (encodeCharPermUnary ⟨n, lam, π⟩) i.1 k = ((π ^ k) i).1
  | 0 => by simp [permPowVal]
  | k + 1 => by
    rw [permPowVal, permPowVal_eq lam π i k]
    have hrt := readTok_encUnaryList (xs := partitionPartsList lam)
      (ys := List.ofFn fun j : Fin n ↦ (π j).val)
    change readTok (encUnaryList (partitionPartsList lam) ++
        encUnaryList (List.ofFn fun j : Fin n ↦ (π j).val))
      (readTok (encUnaryList (partitionPartsList lam) ++
        encUnaryList (List.ofFn fun j : Fin n ↦ (π j).val)) 0 + 2 + ((π ^ k) i).1) = _
    rw [hrt.1, hrt.2.2.2.2 ((π ^ k) i).1 (by simp)]; simp [pow_succ', Equiv.Perm.mul_apply]
private lemma minimalPeriod_le_card {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    Function.minimalPeriod π i ≤ n := by
  have h1 : (Finset.univ.filter fun y : Fin n ↦ π.SameCycle i y).card =
      Function.minimalPeriod π i := by
    rw [← Equiv.Perm.ncard_setOf_sameCycle, ← Set.ncard_coe_finset]; congr 1; ext y; simp
  rw [← h1]; exact (Finset.card_le_univ _).trans (by simp)
private lemma isCycleMinVal_iff {n : ℕ} (lam : n.Partition) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    isCycleMinVal (encodeCharPermUnary ⟨n, lam, π⟩) n i.1 = true ↔
      ∀ y : Fin n, π.SameCycle i y → i ≤ y := by
  simp only [isCycleMinVal, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    permPowVal_eq lam π i]
  refine ⟨fun h y hy ↦ ?_, fun h t _ ↦ Fin.le_def.mp (h ((π ^ t) i) ⟨(t : ℤ), by simp⟩)⟩
  obtain ⟨k, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hy
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts i)
  have hmod : (π ^ (k % Function.minimalPeriod π i)) i = (π ^ k) i := by
    simp only [Equiv.Perm.coe_pow]; exact Function.iterate_mod_minimalPeriod_eq (f := π) (x := i)
  rw [← hmod]
  exact Fin.le_def.mpr (h _ ((Nat.mod_lt _ hpos).trans_le (minimalPeriod_le_card π i)))
private lemma cycleLenVal_eq {n : ℕ} (lam : n.Partition) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    cycleLenVal (encodeCharPermUnary ⟨n, lam, π⟩) n i.1 = Function.minimalPeriod π i := by
  set p := Function.minimalPeriod π i
  have hp_pos := Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts i)
  have hp_le : p ≤ n := minimalPeriod_le_card π i
  have hper : (π ^ p) i = i := by rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hne : ∀ k, 0 < k → k < p → (π ^ k) i ≠ i := fun k hk0 hkp heq ↦ by
    have := Function.IsPeriodicPt.minimalPeriod_le hk0
      (show (⇑π)^[k] i = i by rwa [← Equiv.Perm.coe_pow]); omega
  have hfilt : ((List.range n).filter fun t ↦ (List.range t).all fun s ↦
        decide (permPowVal (encodeCharPermUnary ⟨n, lam, π⟩) i.1 (s + 1) ≠ i.1)) =
      (List.range n).filter fun t ↦ decide (t < p) := by
    refine List.filter_congr fun t _ ↦ Bool.eq_iff_iff.mpr ?_
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, permPowVal_eq lam π i]
    refine ⟨fun hall ↦ ?_, fun ht s hs heq ↦ hne (s + 1) (by omega) (by omega) (Fin.ext heq)⟩
    by_contra hge; have hc := hall (p - 1) (by omega)
    rw [show p - 1 + 1 = p by omega, hper] at hc; exact hc rfl
  simp only [cycleLenVal, hfilt, range_filter_lt_length n p hp_le]
private lemma pairwise_flatMap_replicate_sub (n : ℕ) (cnt : ℕ → ℕ) :
    ((List.range n).flatMap fun r ↦ List.replicate (cnt r) (n - r)).Pairwise (· ≥ ·) := by
  have hrec : ∀ a b, ((List.range b).map (a + ·) |>.flatMap fun r ↦
      List.replicate (cnt r) (n - r)).Pairwise (· ≥ ·) := fun a b ↦ by
    induction b generalizing a with | zero => simp | succ b ih =>
      rw [show b + 1 = 1 + b by omega, list_range_add 1 b, List.map_append, List.flatMap_append]
      refine List.pairwise_append.mpr ⟨by simp [List.range_one, List.pairwise_replicate],
        by simpa [List.map_map, Function.comp_def, Nat.add_assoc] using ih (a + 1),
        fun x hx y hy ↦ ?_⟩
      simp only [List.range_one, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_replicate] at hx
      rcases List.mem_flatMap.mp hy with ⟨r, hr, hyr⟩
      rcases List.mem_map.mp hr with ⟨q, _, rfl⟩
      rcases List.mem_replicate.mp hyr with ⟨_, rfl⟩; rw [hx.2]; omega
  simpa using hrec 0 n

private lemma orbitMin_list_eq_partitionPartsList {n : ℕ} (lam : n.Partition)
    (π : Equiv.Perm (Fin n)) :
    let L := encodeCharPermUnary ⟨n, lam, π⟩
    ((List.range n).flatMap fun r ↦
      List.replicate
        ((List.range n).filter fun i ↦
          isCycleMinVal L n i && decide (cycleLenVal L n i = n - r)).length
        (n - r)) = partitionPartsList (Fintype.card_fin n ▸ π.partition : n.Partition) := by
  classical
  set L := encodeCharPermUnary ⟨n, lam, π⟩
  set μ : n.Partition := Fintype.card_fin n ▸ π.partition
  have hμ_parts : μ.parts = π.partition.parts := by
    have hcast : ∀ (m : ℕ) (p : m.Partition) (hm : m = n), (hm ▸ p).parts = p.parts := by
      rintro m p rfl; rfl
    exact hcast _ π.partition (Fintype.card_fin n)
  set out := (List.range n).flatMap fun r ↦
    List.replicate
      ((List.range n).filter fun i ↦
        isCycleMinVal L n i && decide (cycleLenVal L n i = n - r)).length
      (n - r)
  have hmin_set : ∀ c : Quotient (Equiv.Perm.SameCycle.setoid π),
      ∃! i : Fin n, Quotient.mk _ i = c ∧ ∀ y : Fin n, π.SameCycle i y → i ≤ y := fun c ↦ by
    let S : Finset (Fin n) := Finset.univ.filter fun y ↦
      Quotient.mk (Equiv.Perm.SameCycle.setoid π) y = c
    have hS : S.Nonempty := by
      obtain ⟨y, rfl⟩ := Quotient.exists_rep c
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let i₀ := S.min' hS
    have hi₀_q : Quotient.mk (Equiv.Perm.SameCycle.setoid π) i₀ = c :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine ⟨i₀, ⟨hi₀_q, fun y hy ↦ S.min'_le y (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [← hi₀_q]; exact Quotient.sound hy.symm⟩)⟩, ?_⟩
    rintro j ⟨hj_q, hj_min⟩
    exact le_antisymm (hj_min i₀ (Quotient.exact (hi₀_q.trans hj_q.symm)).symm)
      (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_q⟩))
  let mins : Finset (Fin n) := Finset.univ.filter fun i ↦ ∀ y : Fin n, π.SameCycle i y → i ≤ y
  let e : Quotient (Equiv.Perm.SameCycle.setoid π) ≃ mins :=
    { toFun := fun c ↦ ⟨(hmin_set c).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmin_set c).choose_spec.1.2⟩⟩
      invFun := fun i ↦ Quotient.mk _ i.1
      left_inv := fun c ↦ (hmin_set c).choose_spec.1.1
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext ((hmin_set (Quotient.mk _ i)).choose_spec.2 i
        ⟨rfl, (Finset.mem_filter.mp hi).2⟩).symm }
  have hfull : π.partition.parts = (Finset.univ : Finset mins).val.map
      (fun i : mins ↦ Function.minimalPeriod π i.1) := by
    rw [← Equiv.Perm.fullCycleType_def]
    refine Equiv.Perm.fullCycleType_eq_map_univ π e fun x ↦
      (Quotient.exact ((hmin_set (Quotient.mk _ x)).choose_spec.1.1)).minimalPeriod_eq
  have hperm : out.Perm (partitionPartsList μ) := by
    rw [← Multiset.coe_eq_coe, ofList_partitionPartsList, hμ_parts, hfull]
    refine Multiset.ext.mpr fun v ↦ ?_
    rw [Multiset.coe_count, Multiset.count_map]
    have hcnt_out : out.count v = if 1 ≤ v ∧ v ≤ n then
        ((List.range n).filter fun i ↦
          isCycleMinVal L n i && decide (cycleLenVal L n i = v)).length else 0 := by
      have hcount_flat : ∀ (l : List ℕ) (f : ℕ → List ℕ),
          (l.flatMap f).count v = (l.map fun r ↦ (f r).count v).sum := fun l f ↦ by
        induction l with | nil => simp | cons a as ih => simp [List.count_append, ih]
      rw [hcount_flat]
      have hmap : ((List.range n).map fun r ↦
          (List.replicate ((List.range n).filter fun i ↦
            isCycleMinVal L n i && decide (cycleLenVal L n i = n - r)).length (n - r)).count v) =
          List.ofFn fun r : Fin n ↦
            if n - r.1 = v then ((List.range n).filter fun i ↦
              isCycleMinVal L n i && decide (cycleLenVal L n i = v)).length else 0 := by
        refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        by_cases hrv : n - r = v
        · subst hrv; simp
        · simp [hrv, List.count_replicate]
      rw [hmap, List.sum_ofFn]
      by_cases hv : 1 ≤ v ∧ v ≤ n
      · rw [ite_eq_left hv]
        let r₀ : Fin n := ⟨n - v, by omega⟩
        rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ ite_eq_right fun h ↦
            hne (Fin.ext (by dsimp [r₀]; omega))) (fun h ↦ (h (Finset.mem_univ _)).elim),
          ite_eq_left (by dsimp [r₀]; omega)]
      · rw [ite_eq_right hv]; exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)
    rw [hcnt_out]
    have hcard_rhs : (Multiset.filter (fun i : mins ↦ v = Function.minimalPeriod π i.1)
        (Finset.univ : Finset mins).val).card =
        ((List.range n).filter fun i ↦
          isCycleMinVal L n i && decide (cycleLenVal L n i = v)).length := by
      have h1 : (Finset.univ.filter fun i : mins ↦ v = Function.minimalPeriod π i.1).card =
          (Finset.univ.filter fun i : Fin n ↦
            isCycleMinVal L n i.1 = true ∧ cycleLenVal L n i.1 = v).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨(isCycleMinVal_iff lam π i.1).mpr (Finset.mem_filter.mp i.2).2,
            (cycleLenVal_eq lam π i.1).trans hi.symm⟩
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (isCycleMinVal_iff lam π i).mp hi.1⟩⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((cycleLenVal_eq lam π i).symm.trans hi.2).symm
      change (Finset.univ.filter fun i : mins ↦ v = Function.minimalPeriod π i.1).card = _
      rw [h1]
      have hlen_fl : ∀ (l : List (Fin n)) (p : Fin n → Bool),
          (l.filter p).length = (l.map fun i ↦ if p i then 1 else 0).sum := fun l p ↦ by
        induction l with
        | nil => simp
        | cons a as ih =>
          cases hpa : p a
          · simp [hpa, ih]
          · simp [hpa, ih]; omega
      have h2 : (Finset.univ.filter fun i : Fin n ↦
            isCycleMinVal L n i.1 = true ∧ cycleLenVal L n i.1 = v).card =
          ((List.finRange n).filter fun i : Fin n ↦
            isCycleMinVal L n i.1 && decide (cycleLenVal L n i.1 = v)).length := by
        rw [hlen_fl, Finset.card_filter, ← List.sum_ofFn]
        congr 1; refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        simp only [List.length_ofFn] at hj
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
        cases hcm : isCycleMinVal L n j <;> simp [hcm]
      rw [h2, show List.range n = (List.finRange n).map Fin.val from
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.filter_map, List.length_map]; rfl
    by_cases hv : 1 ≤ v ∧ v ≤ n
    · rw [ite_eq_left hv, hcard_rhs]
    · rw [ite_eq_right hv]; symm
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro i _ hveq
      have hp1 := Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts i.1)
      have hp2 := minimalPeriod_le_card π i.1
      omega
  exact hperm.eq_of_pairwise' (pairwise_flatMap_replicate_sub n _) (partitionPartsList_pairwise μ)

/-- Translating a permutation-form character input `(n, λ, π)` into partition form
`(n, λ, π.partition)` is computable in polynomial time in unary. -/
theorem computableInPolyTime_toPartitionInput :
    ComputableInPolyTime encodeCharPermUnary encodeCharPartitionUnary toPartitionInput := by
  let encL := BoolListEnc; let encLN := encodeProdList BoolListEnc unaryUnit
  have hℓ : ComputableInPolyTime encL unaryUnit (fun L ↦ readTok L 0) :=
    preadTok (computableInPolyTime_id encL) (pconst encL unaryUnit 0)
  have hn : ComputableInPolyTime encL unaryUnit (fun L ↦ readTok L (readTok L 0 + 1)) :=
    preadTok (computableInPolyTime_id encL) (padd hℓ (pconst encL unaryUnit 1))
  have hlamPref : ComputableInPolyTime encL BoolListEnc
      (fun L ↦ L.take (nthFalseEnd L (readTok L 0 + 1))) :=
    (pslice (computableInPolyTime_id encL) (pconst encL unaryUnit 0)
      (pnthFalseEnd (computableInPolyTime_id encL) (padd hℓ (pconst encL unaryUnit 1)))).of_eq
      fun _ ↦ rfl
  have hisMin : ComputableInPolyTime encLN encodeBool
      (fun p : List Bool × ℕ ↦ isCycleMinVal p.1 (readTok p.1 (readTok p.1 0 + 1)) p.2) :=
    (pfst.comp hn).forall_lt (ple (pfst.comp psnd) ppermPowVal)
  have hcycLen : ComputableInPolyTime encLN unaryUnit
      (fun p : List Bool × ℕ ↦ cycleLenVal p.1 (readTok p.1 (readTok p.1 0 + 1)) p.2) :=
    (pfst.comp hn).count_lt
      (psnd.forall_lt ((peq (((pfst.comp pfst).prodMk (padd psnd (pconst _ unaryUnit 1))).comp
        ppermPowVal) (pfst.comp (pfst.comp psnd))).not))
  have hcnt : ComputableInPolyTime encLN unaryUnit
      (fun p : List Bool × ℕ ↦
        ((List.range (readTok p.1 (readTok p.1 0 + 1))).filter fun i ↦
          isCycleMinVal p.1 (readTok p.1 (readTok p.1 0 + 1)) i &&
            decide (cycleLenVal p.1 (readTok p.1 (readTok p.1 0 + 1)) i =
              readTok p.1 (readTok p.1 0 + 1) - p.2)).length) :=
    (pfst.comp hn).count_lt
      ((((pfst.comp pfst).prodMk psnd).comp hisMin).and
        (peq (((pfst.comp pfst).prodMk psnd).comp hcycLen)
          (psub ((pfst.comp pfst).comp hn) (pfst.comp psnd))))
  have hm : ComputableInPolyTime encL unaryUnit
      (fun L ↦ ((List.range (readTok L (readTok L 0 + 1))).filter fun i ↦
        isCycleMinVal L (readTok L (readTok L 0 + 1)) i).length) :=
    hn.count_lt hisMin
  let f (L : List Bool) : List Bool :=
    let ℓ := readTok L 0; let n := readTok L (ℓ + 1)
    let m := ((List.range n).filter fun i ↦ isCycleMinVal L n i).length
    L.take (nthFalseEnd L (ℓ + 1)) ++ encUnaryTok m ++
      (List.range n).flatMap fun r ↦
        (List.range ((List.range n).filter fun i ↦
          isCycleMinVal L n i && decide (cycleLenVal L n i = n - r)).length).flatMap
          fun _ ↦ encUnaryTok (n - r)
  have hflat : ComputableInPolyTime encL BoolListEnc
      (fun L ↦ (List.range (readTok L (readTok L 0 + 1))).flatMap fun r ↦
        (List.range ((List.range (readTok L (readTok L 0 + 1))).filter fun i ↦
          isCycleMinVal L (readTok L (readTok L 0 + 1)) i &&
            decide (cycleLenVal L (readTok L (readTok L 0 + 1)) i =
              readTok L (readTok L 0 + 1) - r)).length).flatMap
          fun _ ↦ encUnaryTok (readTok L (readTok L 0 + 1) - r)) :=
    hn.build_flatMap_bool
      (hcnt.build_flatMap_bool (pencUnaryTok (psub ((pfst.comp pfst).comp hn) (pfst.comp psnd))))
  have hfP : ComputableInPolyTime encL BoolListEnc f :=
    pappend (pappend hlamPref (pencUnaryTok hm)) hflat
  refine hfP.reencode fun x ↦ ?_
  let xs := partitionPartsList x.lam; let ps := List.ofFn fun i : Fin x.n ↦ (x.perm i).val
  let μ : x.n.Partition := Fintype.card_fin x.n ▸ x.perm.partition
  have hrt := readTok_encUnaryList (xs := xs) (ys := ps)
  have hps_len : ps.length = x.n := List.length_ofFn
  change encUnaryList xs ++ encUnaryList (partitionPartsList μ) =
    f (encUnaryList xs ++ encUnaryList ps)
  dsimp only [f]
  rw [hrt.1, hrt.2.2.1, hrt.2.2.2.1, List.take_left, hps_len]
  have hrep_flat : ∀ (k v : ℕ),
      ((List.range k).flatMap fun _ ↦ encUnaryTok v) = (List.replicate k v).flatMap encUnaryTok :=
    fun k v ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ',
          List.flatMap_append]; simp
  have horb : ((List.range x.n).flatMap fun r ↦
      List.replicate ((List.range x.n).filter fun i ↦
        isCycleMinVal (encUnaryList xs ++ encUnaryList ps) x.n i &&
          decide (cycleLenVal (encUnaryList xs ++ encUnaryList ps) x.n i = x.n - r)).length
        (x.n - r)) = partitionPartsList μ := orbitMin_list_eq_partitionPartsList x.lam x.perm
  have hbody : ((List.range x.n).flatMap fun r ↦
      (List.range ((List.range x.n).filter fun i ↦
        isCycleMinVal (encUnaryList xs ++ encUnaryList ps) x.n i &&
          decide (cycleLenVal (encUnaryList xs ++ encUnaryList ps) x.n i = x.n - r)).length).flatMap
        fun _ ↦ encUnaryTok (x.n - r)) = (partitionPartsList μ).flatMap encUnaryTok := by
    rw [← horb, List.flatMap_assoc]
    exact List.flatMap_congr fun r _ ↦ hrep_flat _ _
  have hm_eq : ((List.range x.n).filter fun i ↦
      isCycleMinVal (encUnaryList xs ++ encUnaryList ps) x.n i).length =
      (partitionPartsList μ).length := by
    rw [← horb, List.length_flatMap]
    have hsum : ((List.range x.n).map fun r ↦ (List.replicate ((List.range x.n).filter fun i ↦
          isCycleMinVal (encUnaryList xs ++ encUnaryList ps) x.n i &&
            decide (cycleLenVal (encUnaryList xs ++ encUnaryList ps) x.n i = x.n - r)).length
            (x.n - r)).length).sum =
        ((List.range x.n).map fun r ↦ ((List.range x.n).filter fun i ↦
          isCycleMinVal (encUnaryList xs ++ encUnaryList ps) x.n i &&
            decide (cycleLenVal (encUnaryList xs ++ encUnaryList ps) x.n i =
              x.n - r)).length).sum := by
      congr 1; exact List.map_congr_left fun _ _ ↦ List.length_replicate
    rw [hsum]
    have hdisj : ∀ (l : List ℕ) (p q : ℕ → Bool), (∀ a ∈ l, !(p a && q a) = true) →
        (l.filter p).length + (l.filter q).length = (l.filter fun a ↦ p a || q a).length := by
      intro l p q h; induction l with
      | nil => simp
      | cons a as ihl =>
        have ha := h a (List.mem_cons_self ..)
        have has := ihl fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
        cases hp : p a <;> cases hq : q a <;> simp_all <;> omega
    have hpart : ∀ (k : ℕ), k ≤ x.n →
        ((List.range k).map fun r ↦ ((List.range x.n).filter fun i ↦
          isCycleMinVal (encUnaryList xs ++ encUnaryList ps) x.n i &&
            decide (cycleLenVal (encUnaryList xs ++ encUnaryList ps) x.n i = x.n - r)).length).sum =
        ((List.range x.n).filter fun i ↦
          isCycleMinVal (encUnaryList xs ++ encUnaryList ps) x.n i &&
            decide (x.n - k < cycleLenVal (encUnaryList xs ++ encUnaryList ps) x.n i ∧
              cycleLenVal (encUnaryList xs ++ encUnaryList ps) x.n i ≤ x.n)).length := by
      intro k; induction k with
      | zero =>
        intro _; simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.sub_zero]
        symm; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro i _; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]; intro _ hlt hle; omega
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.sum_append, ih (by omega), List.map_singleton,
          List.sum_singleton, hdisj]
        · congr 1; refine List.filter_congr fun i _ ↦ ?_
          by_cases hcm : isCycleMinVal (encUnaryList xs ++ encUnaryList ps) x.n i = true
          · simp only [hcm, Bool.true_and]
            exact Bool.eq_iff_iff.mpr (by
              simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
          · simp [hcm]
        · intro i _; by_cases hcm : isCycleMinVal (encUnaryList xs ++ encUnaryList ps) x.n i = true
          · simp only [hcm, Bool.true_and, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
              decide_eq_false_iff_not]; omega
          · simp [hcm]
    rw [hpart x.n le_rfl, Nat.sub_self]
    congr 1; refine List.filter_congr fun i hi ↦ ?_
    have hilt : i < x.n := List.mem_range.mp hi
    have hcl := cycleLenVal_eq x.lam x.perm ⟨i, hilt⟩
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (x.perm.injective.mem_periodicPts
      ⟨i, hilt⟩)
    have hle := minimalPeriod_le_card x.perm ⟨i, hilt⟩
    have hle' : cycleLenVal (encUnaryList xs ++ encUnaryList ps) x.n i ≤ x.n := hcl ▸ hle
    have hpos' : 0 < cycleLenVal (encUnaryList xs ++ encUnaryList ps) x.n i := hcl ▸ hpos
    by_cases hcm : isCycleMinVal (encUnaryList xs ++ encUnaryList ps) x.n i = true
    · simp [hcm, hpos', hle']
    · simp [hcm]
  rw [hm_eq, hbody, encUnaryList, encUnaryList, List.append_assoc, List.append_assoc,
    List.append_assoc]

private lemma encodeBinaryNat_eq_cons_local (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]; rfl

private def natToBinStep (p : (ℕ × ℕ) × List Bool) : List Bool :=
  let s := p.2; let rem := readTok s 0; let acc := s.drop (rem + 1)
  if decide (rem = 0) then s
  else encUnaryTok (rem / 2) ++ acc ++ [true, decide (rem % 2 = 1)]

private lemma natToBinStep_inv :
    ∀ (k : ℕ) (acc : List Bool) (t : ℕ), k ≤ t →
      iterUnary natToBinStep (fun _ ↦ encUnaryTok k ++ acc) k t =
        encUnaryTok 0 ++ acc ++ (encodeBinaryNat k).flatMap (fun b ↦ [true, b]) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro acc t ht; cases k with
    | zero =>
      induction t with
      | zero => simp [encodeBinaryNat_zero]
      | succ t' iht =>
        rw [iterUnary_succ, iht (Nat.zero_le _)]; dsimp only [natToBinStep]
        have h0 : readTok (encUnaryTok 0 ++ acc ++ []) 0 = 0 := by
          simpa using readTok_flatMap_encUnaryTok (xs := [0]) (rest := acc) (k := 0) (by simp)
        rw [encodeBinaryNat_zero, List.flatMap_nil, h0]; simp
    | succ k' =>
      cases t with
      | zero => omega
      | succ t' =>
        have hgen : ∀ (m : ℕ) (s₀ : List Bool) (a b : ℕ),
            iterUnary natToBinStep (fun _ ↦ s₀) a (m + 1) =
              iterUnary natToBinStep (fun _ ↦ natToBinStep ((a, 0), s₀)) b m := fun m ↦ by
          induction m with
          | zero => intro s₀ a b; simp [iterUnary_succ, iterUnary_zero]
          | succ m ihm => intro s₀ a b; rw [iterUnary_succ, ihm s₀ a b, iterUnary_succ]; rfl
        have hstep1 : iterUnary natToBinStep (fun _ ↦ encUnaryTok (k' + 1) ++ acc) (k' + 1)
            (t' + 1) = iterUnary natToBinStep (fun _ ↦ encUnaryTok ((k' + 1) / 2) ++
              (acc ++ [true, decide ((k' + 1) % 2 = 1)])) ((k' + 1) / 2) t' := by
          rw [hgen t' (encUnaryTok (k' + 1) ++ acc) (k' + 1) ((k' + 1) / 2)]
          have h0 : readTok (encUnaryTok (k' + 1) ++ acc) 0 = k' + 1 := by
            simpa using
              readTok_flatMap_encUnaryTok (xs := [k' + 1]) (rest := acc) (k := 0) (by simp)
          have hdrop : (encUnaryTok (k' + 1) ++ acc).drop (k' + 1 + 1) = acc := by
            rw [← show (encUnaryTok (k' + 1)).length = k' + 1 + 1 by simp [encUnaryTok],
              List.drop_left]
          simp [natToBinStep, h0, hdrop, List.append_assoc]
        rw [hstep1, ih ((k' + 1) / 2) (by omega) _ t' (by omega),
          encodeBinaryNat_eq_cons_local (k' + 1) (Nat.succ_ne_zero _), List.flatMap_cons]
        simp [List.append_assoc]

private lemma pencodeBinaryNatTok :
    ComputableInPolyTime unaryUnit BoolListEnc
      (fun k ↦ (encodeBinaryNat k).flatMap (fun b ↦ [true, b]) ++ [false, false]) := by
  have hs : ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) BoolListEnc)
      BoolListEnc (fun p : (ℕ × ℕ) × List Bool ↦ p.2) := psnd
  have hrem : ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) BoolListEnc)
      unaryUnit (fun p : (ℕ × ℕ) × List Bool ↦ readTok p.2 0) :=
    preadTok hs (pconst _ unaryUnit 0)
  have hacc : ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) BoolListEnc)
      BoolListEnc (fun p : (ℕ × ℕ) × List Bool ↦ p.2.drop (readTok p.2 0 + 1)) :=
    (pslice hs (hrem.comp computableInPolyTime_succ_unary)
      (hs.comp (computableInPolyTime_length BoolListEnc))).of_eq fun _ ↦
        List.take_of_length_le (by simp)
  have hstepP : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) BoolListEnc) BoolListEnc natToBinStep :=
    ComputableInPolyTime.ite (peq hrem (pconst _ unaryUnit 0)) hs
      (pappend (pappend (pencUnaryTok (pdiv hrem (pconst _ unaryUnit 2))) hacc)
        (pcons (pconst _ encodeBool true)
          (pcons (peq (pmod hrem (pconst _ unaryUnit 2)) (pconst _ unaryUnit 1))
            (pconst _ BoolListEnc []))))
  let S : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 2
  have hiter : ComputableInPolyTime unaryUnit BoolListEnc
      (fun k ↦ iterUnary natToBinStep (fun x ↦ encUnaryTok x) k k) := by
    refine (computableInPolyTime_id unaryUnit).iterate_unary
      (pencUnaryTok (computableInPolyTime_id unaryUnit)) hstepP S fun k j hj ↦ ?_
    have hinv : ∀ m ≤ k, (iterUnary natToBinStep (fun x ↦ encUnaryTok x) k m).length ≤
        k + 1 + 2 * m := fun m ↦ by
      induction m with
      | zero => intro _; simp [encUnaryTok]
      | succ m ihm =>
        intro hm; rw [iterUnary_succ]; dsimp only [natToBinStep]
        have h1 := ihm (by omega)
        set cur := iterUnary natToBinStep (fun x ↦ encUnaryTok x) k m
        by_cases hz : decide (readTok cur 0 = 0) = true
        · rw [ite_eq_left hz]; omega
        · rw [ite_eq_right hz]
          have hlt1 : nthFalseEnd cur 1 ≤ cur.length := by
            simp only [nthFalseEnd]; exact (List.length_filter_le _ _).trans (by simp)
          have hread : readTok cur 0 ≤ cur.length := by
            change nthFalseEnd cur 1 - nthFalseEnd cur 0 - 1 ≤ cur.length; omega
          simp only [List.length_append, List.length_drop, encUnaryTok, List.length_replicate,
            List.length_cons, List.length_nil]; omega
    have hjk : j ≤ k := by simpa using hj
    have := hinv j hjk
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      length_unaryUnit]; omega
  refine (pappend (hiter.comp computableInPolyTime_list_tail)
    (pconst unaryUnit BoolListEnc [false, false])).of_eq fun k ↦ ?_
  have h0 := natToBinStep_inv k [] k le_rfl; simp only [List.append_nil] at h0
  have hgen : ∀ m, iterUnary natToBinStep (fun x ↦ encUnaryTok x) k m =
      iterUnary natToBinStep (fun _ ↦ encUnaryTok k) k m := fun m ↦ by
    induction m with | zero => simp [iterUnary_zero] | succ m ihm => simp [ihm]
  dsimp only [Function.comp_apply]; rw [hgen k, h0]; simp [encUnaryTok]

/-- Converting a `CharPartitionInput` from unary encoding to binary encoding is computable in
polynomial time. -/
theorem computableInPolyTime_partitionUnary_to_binary :
    ComputableInPolyTime encodeCharPartitionUnary encodeCharPartitionBinary id := by
  let enc := BoolListEnc
  have hℓ : ComputableInPolyTime enc unaryUnit (fun L ↦ readTok L 0) :=
    preadTok (computableInPolyTime_id enc) (pconst enc unaryUnit 0)
  have hm : ComputableInPolyTime enc unaryUnit (fun L ↦ readTok L (readTok L 0 + 1)) :=
    preadTok (computableInPolyTime_id enc) (padd hℓ (pconst enc unaryUnit 1))
  have hn : ComputableInPolyTime enc unaryUnit
      (fun L ↦ nthFalseEnd L (readTok L 0 + 1) - nthFalseEnd L 1 - readTok L 0) :=
    psub (psub (pnthFalseEnd (computableInPolyTime_id enc) (padd hℓ (pconst enc unaryUnit 1)))
      (pnthFalseEnd (computableInPolyTime_id enc) (pconst enc unaryUnit 1))) hℓ
  have hlamBin : ComputableInPolyTime enc BoolListEnc
      (fun L ↦ (List.range (readTok L 0)).flatMap fun i ↦
        (encodeBinaryNat (readTok L (i + 1))).flatMap (fun b ↦ [true, b]) ++ [false, false]) :=
    hℓ.build_flatMap_bool
      ((preadTok pfst (padd psnd (pconst _ unaryUnit 1))).comp pencodeBinaryNatTok)
  have hmuBin : ComputableInPolyTime enc BoolListEnc
      (fun L ↦ (List.range (readTok L (readTok L 0 + 1))).flatMap fun j ↦
        (encodeBinaryNat (readTok L (readTok L 0 + 2 + j))).flatMap (fun b ↦ [true, b]) ++
          [false, false]) :=
    hm.build_flatMap_bool
      ((preadTok pfst (padd (padd (pfst.comp hℓ) (pconst _ unaryUnit 2)) psnd)).comp
        pencodeBinaryNatTok)
  have hfP :=
    pappend (pappend (pappend (hn.comp pencodeBinaryNatTok) (hℓ.comp pencodeBinaryNatTok))
      hlamBin) hmuBin
  refine hfP.reencode fun x ↦ ?_
  let xs := partitionPartsList x.lam; let ys := partitionPartsList x.mu
  have hrt := readTok_encUnaryList (xs := xs) (ys := ys)
  have hn_eq : nthFalseEnd (encUnaryList xs ++ encUnaryList ys) (xs.length + 1) -
      nthFalseEnd (encUnaryList xs ++ encUnaryList ys) 1 - xs.length = x.n := by
    have heq : encUnaryList xs ++ encUnaryList ys =
        ((xs.length :: xs) ++ (ys.length :: ys)).flatMap encUnaryTok ++ [] := by
      simp [encUnaryList, List.flatMap_append, List.append_assoc]
    rw [heq, nthFalseEnd_flatMap_encUnaryTok _ _ (xs.length + 1) (by simp),
      nthFalseEnd_flatMap_encUnaryTok _ _ 1 (by simp)]
    have htake : ((xs.length :: xs) ++ (ys.length :: ys)).take (xs.length + 1) =
        xs.length :: xs := List.take_left' (by simp)
    rw [htake]; simp [xs, partitionPartsList_sum]
  have hbin_list : ∀ l : List ℕ,
      ((List.range l.length).flatMap fun i ↦
        (encodeBinaryNat l[i]!).flatMap (fun b ↦ [true, b]) ++ [false, false]) =
      encodeBinaryNatList l := fun l ↦ by
    induction l with
    | nil => simp [encodeBinaryNatList_nil]
    | cons d ds ih =>
      rw [List.length_cons, show ds.length + 1 = 1 + ds.length by omega, list_range_add 1 ds.length,
        List.flatMap_append, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.flatMap_map, encodeBinaryNatList_cons]
      have hhead : (encodeBinaryNat (d :: ds)[0]!).flatMap (fun b ↦ [true, b]) =
          (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) := rfl
      rw [hhead, List.append_assoc, List.append_assoc]; congr 2
      exact (List.flatMap_congr fun i _ ↦ by rw [show 1 + i = i + 1 by omega]; rfl).trans ih
  have hbin_app : ∀ l₁ l₂ : List ℕ,
      encodeBinaryNatList (l₁ ++ l₂) = encodeBinaryNatList l₁ ++ encodeBinaryNatList l₂ := by
    intro l₁ l₂; induction l₁ with
    | nil => simp [encodeBinaryNatList_nil]
    | cons d ds ih => simp [encodeBinaryNatList_cons, ih, List.append_assoc]
  change encodeBinaryNatList (x.n :: xs.length :: (xs ++ ys)) = _
  dsimp only [Function.comp_apply]
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_cons, hbin_app]
  have hL : encodeCharPartitionUnary x = encUnaryList xs ++ encUnaryList ys := rfl
  rw [hL, hrt.1, hrt.2.2.2.1, hn_eq]
  have hxs_eq : ((List.range xs.length).flatMap fun i ↦
      (encodeBinaryNat (readTok (encUnaryList xs ++ encUnaryList ys) (i + 1))).flatMap
        (fun b ↦ [true, b]) ++ [false, false]) = encodeBinaryNatList xs := by
    rw [← hbin_list xs]; refine List.flatMap_congr fun i hi ↦ ?_
    have hilt : i < xs.length := List.mem_range.mp hi
    rw [hrt.2.1 i hilt, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hilt]; rfl
  have hys_eq : ((List.range ys.length).flatMap fun j ↦
      (encodeBinaryNat (readTok (encUnaryList xs ++ encUnaryList ys) (xs.length + 2 + j))).flatMap
        (fun b ↦ [true, b]) ++ [false, false]) = encodeBinaryNatList ys := by
    rw [← hbin_list ys]; refine List.flatMap_congr fun j hj ↦ ?_
    have hjlt : j < ys.length := List.mem_range.mp hj
    rw [hrt.2.2.2.2 j hjlt, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]; rfl
  rw [hxs_eq, hys_eq]; simp [List.append_assoc]

end PolyTimeHelpers

end EncodingBridges

end Papers.arxiv_2207_05423
