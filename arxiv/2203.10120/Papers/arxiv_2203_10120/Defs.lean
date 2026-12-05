module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Y. Sukmadji, Umberto Martínez-Peñas,
   Frank R. Kschischang, "Zipper Codes", arXiv:2203.10120 (v1),
   https://arxiv.org/abs/2203.10120, DOI: https://doi.org/10.1109/JLT.2022.3193635. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.InformationTheory.Coding.InformationSet

import Mathlib.Tactic.Ring

/-!
# Zipper Codes: Constituent Codes, Buffers, Zipping Pairs, and Interleaver Maps

This module formalizes Subsections 2.1–2.2 of Sukmadji, Martínez-Peñas, and Kschischang
(`arXiv:2203.10120v1`):

1. **Constituent codes, buffers, and zipping pairs**: `ZipperCode` packages a sequence of binary
   linear constituent codes $\mathcal{C}_i \le \mathbb{F}_2^{n_i}$ (`TauCeti.LinearCode`),
   information sets $I_i \subseteq [n_i]$ (`TauCeti.IsInformationSet`), virtual position subsets
   $A_i \subseteq I_i$, and an interleaver map $\phi : A \to B^*$ sending virtual positions into
   the extended real buffer (real positions in $B = \bigcup_i \{i\} \times ([n_i] \setminus A_i)$
   together with zero-initialized negative rows).
2. **Buffers and valid zipper codewords**: `Buffer`, extended buffer evaluation `evalExtended`
   (vanishing on negative row indices), the codeword predicate `IsZipperCodeword`, and the
   $\mathbb{F}_2$-linear subspace `zipperCodewordSubmodule`.
3. **Interleaver preimages and structural properties**: preimage sets `interleaverPreimage` and
   virtual copy counts `virtualCopyCount`, $\nu$-periodicity (`IsPeriodicZippingPair`,
   `IsPeriodicInterleaver`, Definition 1), causality, strict causality, and same-row information
   causality (`IsCausal`, `IsStrictlyCausal`, `IsCausalEncodable`, Definition 2), bijectivity onto
   real positions (`IsBijectiveInterleaver`, `realPreimage`), and the scattering property
   (`IsScattering`, `isScattering_iff_sameRow_inj`).

## Main declarations

- `Papers.arxiv_2203_10120.ZipperCode`, `Papers.arxiv_2203_10120.ZipperCode.Buffer`,
  `Papers.arxiv_2203_10120.ZipperCode.VirtualPos`, `Papers.arxiv_2203_10120.ZipperCode.RealPos`,
  `Papers.arxiv_2203_10120.ZipperCode.evalExtended`,
  `Papers.arxiv_2203_10120.ZipperCode.IsZipperCodeword`,
  `Papers.arxiv_2203_10120.ZipperCode.zipperCodewordSubmodule`.
- `Papers.arxiv_2203_10120.ZipperCode.interleaverPreimage`,
  `Papers.arxiv_2203_10120.ZipperCode.virtualCopyCount`,
  `Papers.arxiv_2203_10120.ZipperCode.IsPeriodicZippingPair`,
  `Papers.arxiv_2203_10120.ZipperCode.IsPeriodicInterleaver`,
  `Papers.arxiv_2203_10120.ZipperCode.IsCausal`,
  `Papers.arxiv_2203_10120.ZipperCode.IsStrictlyCausal`,
  `Papers.arxiv_2203_10120.ZipperCode.IsCausalEncodable`,
  `Papers.arxiv_2203_10120.ZipperCode.IsBijectiveInterleaver`,
  `Papers.arxiv_2203_10120.ZipperCode.realPreimage`,
  `Papers.arxiv_2203_10120.ZipperCode.IsScattering`,
  `Papers.arxiv_2203_10120.ZipperCode.isScattering_iff_sameRow_inj`.

## Source correspondence

- `main.tex` (, lines 109–263, and
  `IsScattering` from lines 882–888):
  - Subsection 2.1: `ZipperCode`, `Buffer`, `VirtualPos`, `RealPos`, `evalExtended`.
  - Subsection 2.2, Definition 1 (lines 239–243), & Definition 2 (lines 249–253):
    `interleaverPreimage`, `virtualCopyCount`, `IsZipperCodeword`, `zipperCodewordSubmodule`,
    `IsPeriodicZippingPair`, `IsPeriodicInterleaver`, `IsCausal`, `IsStrictlyCausal`,
    `IsCausalEncodable`, `IsBijectiveInterleaver`, `realPreimage`.
  - Subsection 5.2 (lines 882–888): `IsScattering`, `isScattering_iff_sameRow_inj`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2203_10120

open Finset Function

/-! ### Constituent Codes, Zipping Pairs, and Interleaver Maps -/

/-- A binary zipper code: a sequence of binary linear constituent codes `code i` of length
`rowLen i`, information sets `infoSet i`, virtual position subsets `virtualPos i ⊆ infoSet i`,
and an interleaver map `interleaver` mapping every virtual position into either a negative row
index (initialized to zero) or a real position `(r, c)` with `c ∉ virtualPos r`. -/
@[ext]
structure ZipperCode where
  /-- Block length $n_i$ of the $i$-th constituent code. -/
  rowLen : ℕ → ℕ
  /-- Binary linear constituent code $\mathcal{C}_i \le \mathbb{F}_2^{n_i}$. -/
  code : ∀ i : ℕ, TauCeti.LinearCode (ZMod 2) (Fin (rowLen i))
  /-- Information set $I_i \subseteq [n_i]$ of $\mathcal{C}_i$. -/
  infoSet : ∀ i : ℕ, Set (Fin (rowLen i))
  /-- Proof that `infoSet i` is an information set of `code i`. -/
  isInfoSet : ∀ i : ℕ, TauCeti.IsInformationSet (code i) (infoSet i)
  /-- Virtual positions $A_i \subseteq I_i$ in row $i$. -/
  virtualPos : ∀ i : ℕ, Set (Fin (rowLen i))
  /-- Virtual positions form a subset of the information set in each row. -/
  virtual_subset_info : ∀ i : ℕ, virtualPos i ⊆ infoSet i
  /-- Interleaver map $\phi = (\phi_1, \phi_2)$ into $\mathbb{Z} \times \mathbb{N}$. -/
  interleaver : ℕ → ℕ → ℤ × ℕ
  /-- Every virtual position maps into the extended real buffer $B^*$. -/
  interleaver_maps_to_real : ∀ i (j : Fin (rowLen i)), j ∈ virtualPos i →
    (interleaver i j.1).1 < 0 ∨
      ∃ (r : ℕ) (c : Fin (rowLen r)),
        interleaver i j.1 = ((r : ℤ), c.1) ∧ c ∉ virtualPos r

namespace ZipperCode

/-- A buffer associated with `Z` is a sequence of binary row vectors
`c i : Fin (Z.rowLen i) → ZMod 2`. -/
abbrev Buffer (Z : ZipperCode) : Type := ∀ i : ℕ, Fin (Z.rowLen i) → ZMod 2

/-- The subtype of virtual positions $(i, j) \in A$ of `Z`. -/
abbrev VirtualPos (Z : ZipperCode) : Type :=
  {p : Σ i : ℕ, Fin (Z.rowLen i) // p.2 ∈ Z.virtualPos p.1}

/-- The subtype of real positions $(i, j) \in B$ of `Z`. -/
abbrev RealPos (Z : ZipperCode) : Type :=
  {p : Σ i : ℕ, Fin (Z.rowLen i) // p.2 ∉ Z.virtualPos p.1}

/-- Predicate stating that `(i, j) : ℤ × ℕ` is a virtual position in $A$. -/
def IsVirtualCoord (Z : ZipperCode) (p : ℤ × ℕ) : Prop :=
  ∃ (i : ℕ) (j : Fin (Z.rowLen i)), p = ((i : ℤ), j.1) ∧ j ∈ Z.virtualPos i

/-- Predicate stating that `(i, j) : ℤ × ℕ` is a real position in $B$. -/
def IsRealCoord (Z : ZipperCode) (p : ℤ × ℕ) : Prop :=
  ∃ (i : ℕ) (j : Fin (Z.rowLen i)), p = ((i : ℤ), j.1) ∧ j ∉ Z.virtualPos i

/-- Predicate stating that `(i, j) : ℤ × ℕ` lies in the extended real buffer $B^*$. -/
def IsExtendedRealCoord (Z : ZipperCode) (p : ℤ × ℕ) : Prop :=
  p.1 < 0 ∨ Z.IsRealCoord p

theorem isVirtualCoord_def (Z : ZipperCode) (p : ℤ × ℕ) :
    Z.IsVirtualCoord p =
      (∃ (i : ℕ) (j : Fin (Z.rowLen i)), p = ((i : ℤ), j.1) ∧ j ∈ Z.virtualPos i) := rfl

theorem isRealCoord_def (Z : ZipperCode) (p : ℤ × ℕ) :
    Z.IsRealCoord p =
      (∃ (i : ℕ) (j : Fin (Z.rowLen i)), p = ((i : ℤ), j.1) ∧ j ∉ Z.virtualPos i) := rfl

theorem isExtendedRealCoord_def (Z : ZipperCode) (p : ℤ × ℕ) :
    Z.IsExtendedRealCoord p = (p.1 < 0 ∨ Z.IsRealCoord p) := rfl

/-- The interleaver maps every virtual position into the extended real buffer $B^*$. -/
theorem interleaver_mem_extendedReal (Z : ZipperCode)
    {i : ℕ} {j : Fin (Z.rowLen i)} (hj : j ∈ Z.virtualPos i) :
    Z.IsExtendedRealCoord (Z.interleaver i j.1) :=
  Z.interleaver_maps_to_real i j hj

/-- Inverse image $\phi^{-1}(p) = \{(i', j') \in A : \phi(i', j') = p\}$ of an extended buffer
coordinate `p : ℤ × ℕ` under the interleaver map of `Z`. -/
def interleaverPreimage (Z : ZipperCode) (p : ℤ × ℕ) : Set Z.VirtualPos :=
  {v | Z.interleaver v.1.1 v.1.2.1 = p}

theorem interleaverPreimage_def (Z : ZipperCode) (p : ℤ × ℕ) :
    Z.interleaverPreimage p = {v | Z.interleaver v.1.1 v.1.2.1 = p} := rfl

@[simp]
theorem mem_interleaverPreimage (Z : ZipperCode) (p : ℤ × ℕ) (v : Z.VirtualPos) :
    v ∈ Z.interleaverPreimage p ↔ Z.interleaver v.1.1 v.1.2.1 = p := Iff.rfl

/-- Number of virtual copies $|\phi^{-1}(p)|$ of an extended buffer coordinate `p : ℤ × ℕ`. -/
noncomputable def virtualCopyCount (Z : ZipperCode) (p : ℤ × ℕ) : ℕ :=
  (Z.interleaverPreimage p).ncard

theorem virtualCopyCount_def (Z : ZipperCode) (p : ℤ × ℕ) :
    Z.virtualCopyCount p = (Z.interleaverPreimage p).ncard := rfl

/-- Evaluates a buffer `c` at an extended coordinate `p : ℤ × ℕ`, returning `0` whenever `p.1 < 0`
(or when `p.2` exceeds the row length). -/
def evalExtended (Z : ZipperCode) (c : Z.Buffer) (p : ℤ × ℕ) : ZMod 2 :=
  if 0 ≤ p.1 then
    if hj : p.2 < Z.rowLen p.1.toNat then
      c p.1.toNat ⟨p.2, hj⟩
    else 0
  else 0

theorem evalExtended_def (Z : ZipperCode) (c : Z.Buffer) (p : ℤ × ℕ) :
    Z.evalExtended c p =
      if 0 ≤ p.1 then
        if hj : p.2 < Z.rowLen p.1.toNat then
          c p.1.toNat ⟨p.2, hj⟩
        else 0
      else 0 := rfl

@[simp]
theorem evalExtended_neg (Z : ZipperCode) (c : Z.Buffer) {p : ℤ × ℕ} (hp : p.1 < 0) :
    Z.evalExtended c p = 0 := by
  rw [evalExtended_def, ite_eq_right]
  intro h0
  exact absurd h0 (not_le.mpr hp)

private lemma buffer_row_cast {Z : ZipperCode} (c : Z.Buffer)
    {m i : ℕ} (hm : m = i) (k : ℕ) (hkm : k < Z.rowLen m) (hki : k < Z.rowLen i) :
    c m ⟨k, hkm⟩ = c i ⟨k, hki⟩ := by
  subst hm
  rfl

@[simp]
theorem evalExtended_nat (Z : ZipperCode) (c : Z.Buffer) (i : ℕ) (j : Fin (Z.rowLen i)) :
    Z.evalExtended c ((i : ℤ), j.1) = c i j := by
  rw [evalExtended_def]
  have hto : ((i : ℤ)).toNat = i := Int.toNat_natCast i
  split_ifs with h0 hj
  · exact buffer_row_cast c hto j.1 hj j.2
  · exact absurd (by rw [hto]; exact j.2) hj
  · exact absurd (Int.natCast_nonneg i) h0

@[simp]
theorem evalExtended_zero (Z : ZipperCode) (p : ℤ × ℕ) :
    Z.evalExtended 0 p = 0 := by
  rw [evalExtended_def]
  split_ifs <;> rfl

@[simp]
theorem evalExtended_add (Z : ZipperCode) (c d : Z.Buffer) (p : ℤ × ℕ) :
    Z.evalExtended (c + d) p = Z.evalExtended c p + Z.evalExtended d p := by
  rw [evalExtended_def]
  split_ifs with h0 hj
  · simp [evalExtended_def, h0, hj]
  · simp [evalExtended_def, h0, hj]
  · simp [evalExtended_def, h0]

@[simp]
theorem evalExtended_smul (Z : ZipperCode) (a : ZMod 2) (c : Z.Buffer) (p : ℤ × ℕ) :
    Z.evalExtended (a • c) p = a * Z.evalExtended c p := by
  rw [evalExtended_def]
  split_ifs with h0 hj
  · simp [evalExtended_def, h0, hj]
  · simp [evalExtended_def, h0, hj]
  · simp [evalExtended_def, h0]

/-! ### Valid Zipper Codewords -/

/-- A buffer `c` is a valid zipper codeword if every virtual symbol equals the symbol at its
interleaver target and every row `c i` belongs to the constituent code `Z.code i`. -/
def IsZipperCodeword (Z : ZipperCode) (c : Z.Buffer) : Prop :=
  (∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
    c i j = Z.evalExtended c (Z.interleaver i j.1)) ∧
  (∀ i, c i ∈ Z.code i)

theorem isZipperCodeword_def (Z : ZipperCode) (c : Z.Buffer) :
    Z.IsZipperCodeword c =
      ((∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
        c i j = Z.evalExtended c (Z.interleaver i j.1)) ∧
      (∀ i, c i ∈ Z.code i)) := rfl

theorem IsZipperCodeword.virtual_eq {Z : ZipperCode} {c : Z.Buffer}
    (hc : Z.IsZipperCodeword c) {i : ℕ} {j : Fin (Z.rowLen i)} (hj : j ∈ Z.virtualPos i) :
    c i j = Z.evalExtended c (Z.interleaver i j.1) :=
  hc.1 i j hj

theorem IsZipperCodeword.row_mem {Z : ZipperCode} {c : Z.Buffer}
    (hc : Z.IsZipperCodeword c) (i : ℕ) :
    c i ∈ Z.code i :=
  hc.2 i

theorem isZipperCodeword_zero (Z : ZipperCode) : Z.IsZipperCodeword 0 :=
  ⟨fun _ _ _ ↦ by simp, fun i ↦ (Z.code i).zero_mem⟩

theorem IsZipperCodeword.add {Z : ZipperCode} {c d : Z.Buffer}
    (hc : Z.IsZipperCodeword c) (hd : Z.IsZipperCodeword d) :
    Z.IsZipperCodeword (c + d) := by
  refine ⟨fun i j hj ↦ ?_, fun i ↦ (Z.code i).add_mem (hc.2 i) (hd.2 i)⟩
  simp [hc.1 i j hj, hd.1 i j hj]

theorem IsZipperCodeword.smul {Z : ZipperCode} (a : ZMod 2) {c : Z.Buffer}
    (hc : Z.IsZipperCodeword c) :
    Z.IsZipperCodeword (a • c) := by
  refine ⟨fun i j hj ↦ ?_, fun i ↦ (Z.code i).smul_mem a (hc.2 i)⟩
  simp [hc.1 i j hj]

/-- The $\mathbb{F}_2$-linear subspace of valid zipper codewords of `Z`. -/
def zipperCodewordSubmodule (Z : ZipperCode) : Submodule (ZMod 2) Z.Buffer where
  carrier := {c | Z.IsZipperCodeword c}
  zero_mem' := Z.isZipperCodeword_zero
  add_mem' hc hd := hc.add hd
  smul_mem' a _ hc := hc.smul a

@[simp]
theorem mem_zipperCodewordSubmodule (Z : ZipperCode) {c : Z.Buffer} :
    c ∈ Z.zipperCodewordSubmodule ↔ Z.IsZipperCodeword c :=
  Iff.rfl

/-! ### Periodicity, Causality, Bijectivity, and Scattering -/

/-- A zipping pair is `ν`-periodic (`ν > 0`) if row lengths and virtual coordinate sets repeat
every `ν` rows. -/
def IsPeriodicZippingPair (Z : ZipperCode) (ν : ℕ) : Prop :=
  0 < ν ∧ ∀ i : ℕ,
    Z.rowLen (ν + i) = Z.rowLen i ∧
      Fin.val '' Z.virtualPos (ν + i) = Fin.val '' Z.virtualPos i

/-- An interleaver map is `ν`-periodic (`ν > 0`) if the zipping pair is `ν`-periodic and
`φ(ν + i, j) = (ν, 0) + φ(i, j)` for all virtual positions `(i, j)`. -/
def IsPeriodicInterleaver (Z : ZipperCode) (ν : ℕ) : Prop :=
  Z.IsPeriodicZippingPair ν ∧
    ∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
      Z.interleaver (ν + i) j.1 =
        ((ν : ℤ) + (Z.interleaver i j.1).1, (Z.interleaver i j.1).2)

theorem isPeriodicZippingPair_def (Z : ZipperCode) (ν : ℕ) :
    Z.IsPeriodicZippingPair ν =
      (0 < ν ∧ ∀ i : ℕ,
        Z.rowLen (ν + i) = Z.rowLen i ∧
          Fin.val '' Z.virtualPos (ν + i) = Fin.val '' Z.virtualPos i) := rfl

theorem isPeriodicInterleaver_def (Z : ZipperCode) (ν : ℕ) :
    Z.IsPeriodicInterleaver ν =
      (Z.IsPeriodicZippingPair ν ∧
        ∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
          Z.interleaver (ν + i) j.1 =
            ((ν : ℤ) + (Z.interleaver i j.1).1, (Z.interleaver i j.1).2)) := rfl

theorem IsPeriodicZippingPair.pos {Z : ZipperCode} {ν : ℕ}
    (h : Z.IsPeriodicZippingPair ν) : 0 < ν := h.1

theorem IsPeriodicInterleaver.pos {Z : ZipperCode} {ν : ℕ}
    (h : Z.IsPeriodicInterleaver ν) : 0 < ν := h.1.1

/-- Iterated shift identity for a `ν`-periodic zipping pair. -/
theorem IsPeriodicZippingPair.iterate {Z : ZipperCode} {ν : ℕ}
    (h : Z.IsPeriodicZippingPair ν) (k i : ℕ) :
    Z.rowLen (k * ν + i) = Z.rowLen i ∧
      Fin.val '' Z.virtualPos (k * ν + i) = Fin.val '' Z.virtualPos i := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [show (k + 1) * ν + i = ν + (k * ν + i) by ring]
    obtain ⟨hlen, hvirt⟩ := h.2 (k * ν + i)
    exact ⟨hlen.trans ih.1, hvirt.trans ih.2⟩

/-- Iterated shift identity for a `ν`-periodic interleaver map. -/
theorem IsPeriodicInterleaver.iterate {Z : ZipperCode} {ν : ℕ}
    (h : Z.IsPeriodicInterleaver ν) (k i : ℕ) (j : Fin (Z.rowLen i))
    (hj : j ∈ Z.virtualPos i) :
    Z.interleaver (k * ν + i) j.1 =
      (((k * ν : ℕ) : ℤ) + (Z.interleaver i j.1).1, (Z.interleaver i j.1).2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hlen, hvirt⟩ := h.1.iterate k i
    have hj_lt : j.1 < Z.rowLen (k * ν + i) := by rw [hlen]; exact j.2
    have hj' : (⟨j.1, hj_lt⟩ : Fin (Z.rowLen (k * ν + i))) ∈ Z.virtualPos (k * ν + i) := by
      have hmem : j.1 ∈ Fin.val '' Z.virtualPos (k * ν + i) := by
        rw [hvirt]
        exact ⟨j, hj, rfl⟩
      rcases hmem with ⟨j', hj', hval⟩
      have hfin : (⟨j.1, hj_lt⟩ : Fin (Z.rowLen (k * ν + i))) = j' := Fin.ext hval.symm
      rw [hfin]
      exact hj'
    have hstep := h.2 (k * ν + i) ⟨j.1, hj_lt⟩ hj'
    rw [show ν + (k * ν + i) = (k + 1) * ν + i by ring] at hstep
    rw [hstep, ih]
    ext <;> simp [Nat.succ_mul]; ring

/-- An interleaver map is causal if `φ₁(i, j) ≤ i` for every virtual position `(i, j)`. -/
def IsCausal (Z : ZipperCode) : Prop :=
  ∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
    (Z.interleaver i j.1).1 ≤ i

/-- An interleaver map is strictly causal if `φ₁(i, j) < i` for every virtual position `(i, j)`. -/
def IsStrictlyCausal (Z : ZipperCode) : Prop :=
  ∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
    (Z.interleaver i j.1).1 < i

/-- A zipper code is causally encodable if its interleaver is causal (`φ₁(i, j) ≤ i`) and every
same-row copy `φ(i, j) = (i, c)` reads from an information coordinate `c ∈ I_i` (hence from a
real message position `c ∈ B_i ∩ I_i`). -/
def IsCausalEncodable (Z : ZipperCode) : Prop :=
  Z.IsCausal ∧
    ∀ i (j c : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
      Z.interleaver i j.1 = ((i : ℤ), c.1) → c ∈ Z.infoSet i

theorem isCausal_def (Z : ZipperCode) :
    Z.IsCausal =
      (∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
        (Z.interleaver i j.1).1 ≤ i) := rfl

theorem isStrictlyCausal_def (Z : ZipperCode) :
    Z.IsStrictlyCausal =
      (∀ i (j : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
        (Z.interleaver i j.1).1 < i) := rfl

theorem isCausalEncodable_def (Z : ZipperCode) :
    Z.IsCausalEncodable =
      (Z.IsCausal ∧
        ∀ i (j c : Fin (Z.rowLen i)), j ∈ Z.virtualPos i →
          Z.interleaver i j.1 = ((i : ℤ), c.1) → c ∈ Z.infoSet i) := rfl

theorem IsStrictlyCausal.isCausal {Z : ZipperCode} (h : Z.IsStrictlyCausal) : Z.IsCausal :=
  fun i j hj ↦ le_of_lt (h i j hj)

/-- Every strictly causal interleaver map is causally encodable. -/
theorem IsStrictlyCausal.isCausalEncodable {Z : ZipperCode} (h : Z.IsStrictlyCausal) :
    Z.IsCausalEncodable := by
  refine ⟨h.isCausal, fun i j _ hj heq ↦ ?_⟩
  have hlt := h i j hj
  rw [heq] at hlt
  exact absurd hlt (lt_irrefl _)

/-- An interleaver map is bijective if every real position `(r, c) ∈ B` has a unique preimage
in the virtual buffer `A`. -/
def IsBijectiveInterleaver (Z : ZipperCode) : Prop :=
  ∀ (r : ℕ) (c : Fin (Z.rowLen r)), c ∉ Z.virtualPos r →
    ∃! p : Σ i : ℕ, Fin (Z.rowLen i),
      p.2 ∈ Z.virtualPos p.1 ∧ Z.interleaver p.1 p.2.1 = ((r : ℤ), c.1)

theorem isBijectiveInterleaver_def (Z : ZipperCode) :
    Z.IsBijectiveInterleaver =
      (∀ (r : ℕ) (c : Fin (Z.rowLen r)), c ∉ Z.virtualPos r →
        ∃! p : Σ i : ℕ, Fin (Z.rowLen i),
          p.2 ∈ Z.virtualPos p.1 ∧ Z.interleaver p.1 p.2.1 = ((r : ℤ), c.1)) := rfl

/-- Characterization of `IsBijectiveInterleaver` via singleton preimages in `interleaverPreimage`:
every real position `e ∈ B` has a unique virtual copy `v ∈ φ⁻¹(e)` (`|φ⁻¹(e)| = 1`). -/
theorem isBijectiveInterleaver_iff_interleaverPreimage_unique (Z : ZipperCode) :
    Z.IsBijectiveInterleaver ↔
      ∀ e : Z.RealPos, ∃! v : Z.VirtualPos, v ∈ Z.interleaverPreimage ((e.1.1 : ℤ), e.1.2.1) := by
  constructor
  · intro hbij e
    obtain ⟨p, ⟨hp_virt, hp_eq⟩, hp_uniq⟩ := hbij e.1.1 e.1.2 e.2
    refine ⟨⟨p, hp_virt⟩, hp_eq, fun v hv ↦ Subtype.ext ?_⟩
    exact hp_uniq v.1 ⟨v.2, hv⟩
  · intro huniq r c hc
    obtain ⟨v, hv_eq, hv_uniq⟩ := huniq ⟨⟨r, c⟩, hc⟩
    refine ⟨v.1, ⟨v.2, hv_eq⟩, fun p ⟨hp_virt, hp_eq⟩ ↦ ?_⟩
    exact congrArg Subtype.val (hv_uniq ⟨p, hp_virt⟩ hp_eq)

/-- Under a bijective interleaver map, every real position `(r, c) ∈ B` has virtual copy count
`|φ⁻¹(r, c)| = 1`. -/
theorem IsBijectiveInterleaver.virtualCopyCount_eq_one {Z : ZipperCode}
    (hbij : Z.IsBijectiveInterleaver) (r : ℕ) (c : Fin (Z.rowLen r)) (hc : c ∉ Z.virtualPos r) :
    Z.virtualCopyCount ((r : ℤ), c.1) = 1 := by
  obtain ⟨v, hv, hv_uniq⟩ :=
    (Z.isBijectiveInterleaver_iff_interleaverPreimage_unique.mp hbij) ⟨⟨r, c⟩, hc⟩
  have hsing : Z.interleaverPreimage ((r : ℤ), c.1) = {v} := by
    ext w
    exact ⟨fun hw ↦ hv_uniq w hw, fun hw ↦ hw.symm ▸ hv⟩
  rw [virtualCopyCount, hsing, Set.ncard_singleton]

/-- The unique virtual position `φ⁻¹(r, c)` copying a real position `(r, c) ∈ B` under a
bijective interleaver map. -/
noncomputable def realPreimage {Z : ZipperCode} (hbij : Z.IsBijectiveInterleaver)
    (r : ℕ) (c : Fin (Z.rowLen r)) (hc : c ∉ Z.virtualPos r) : Σ i : ℕ, Fin (Z.rowLen i) :=
  Classical.choose (hbij r c hc).exists

theorem realPreimage_mem_virtualPos {Z : ZipperCode} (hbij : Z.IsBijectiveInterleaver)
    (r : ℕ) (c : Fin (Z.rowLen r)) (hc : c ∉ Z.virtualPos r) :
    (realPreimage hbij r c hc).2 ∈ Z.virtualPos (realPreimage hbij r c hc).1 :=
  (Classical.choose_spec (hbij r c hc).exists).1

@[simp]
theorem interleaver_realPreimage {Z : ZipperCode} (hbij : Z.IsBijectiveInterleaver)
    (r : ℕ) (c : Fin (Z.rowLen r)) (hc : c ∉ Z.virtualPos r) :
    Z.interleaver (realPreimage hbij r c hc).1 (realPreimage hbij r c hc).2.1 = ((r : ℤ), c.1) :=
  (Classical.choose_spec (hbij r c hc).exists).2

theorem realPreimage_eq_of_interleaver_eq {Z : ZipperCode} (hbij : Z.IsBijectiveInterleaver)
    {r i : ℕ} {c : Fin (Z.rowLen r)} {hc : c ∉ Z.virtualPos r}
    {j : Fin (Z.rowLen i)} (hj : j ∈ Z.virtualPos i)
    (heq : Z.interleaver i j.1 = ((r : ℤ), c.1)) :
    realPreimage hbij r c hc = ⟨i, j⟩ :=
  ((hbij r c hc).unique ⟨realPreimage_mem_virtualPos hbij r c hc,
    interleaver_realPreimage hbij r c hc⟩ ⟨hj, heq⟩)

theorem realPreimage_injective {Z : ZipperCode} (hbij : Z.IsBijectiveInterleaver)
    {r₁ r₂ : ℕ} {c₁ : Fin (Z.rowLen r₁)} {c₂ : Fin (Z.rowLen r₂)}
    {hc₁ : c₁ ∉ Z.virtualPos r₁} {hc₂ : c₂ ∉ Z.virtualPos r₂}
    (h : realPreimage hbij r₁ c₁ hc₁ = realPreimage hbij r₂ c₂ hc₂) :
    r₁ = r₂ ∧ c₁.1 = c₂.1 := by
  have hp : Z.interleaver (realPreimage hbij r₁ c₁ hc₁).1
      (realPreimage hbij r₁ c₁ hc₁).2.1 =
      Z.interleaver (realPreimage hbij r₂ c₂ hc₂).1
      (realPreimage hbij r₂ c₂ hc₂).2.1 := by
    rw [h]
  rw [interleaver_realPreimage, interleaver_realPreimage] at hp
  exact ⟨Nat.cast_injective (Prod.ext_iff.mp hp).1, (Prod.ext_iff.mp hp).2⟩

/-- An interleaver map is scattering if it is strictly causal and induces at most one shared
symbol between any two distinct rows in `ℕ`. -/
def IsScattering (Z : ZipperCode) : Prop :=
  Z.IsStrictlyCausal ∧
    ∀ (i₁ i₂ : ℕ) (j₁ : Fin (Z.rowLen i₁)) (j₂ : Fin (Z.rowLen i₂)),
      j₁ ∈ Z.virtualPos i₁ → j₂ ∈ Z.virtualPos i₂ →
      0 ≤ (Z.interleaver i₁ j₁.1).1 →
      ({(i₁ : ℤ), (Z.interleaver i₁ j₁.1).1} : Finset ℤ) =
        {(i₂ : ℤ), (Z.interleaver i₂ j₂.1).1} →
      i₁ = i₂ ∧ j₁.1 = j₂.1

theorem isScattering_def (Z : ZipperCode) :
    Z.IsScattering =
      (Z.IsStrictlyCausal ∧
        ∀ (i₁ i₂ : ℕ) (j₁ : Fin (Z.rowLen i₁)) (j₂ : Fin (Z.rowLen i₂)),
          j₁ ∈ Z.virtualPos i₁ → j₂ ∈ Z.virtualPos i₂ →
          0 ≤ (Z.interleaver i₁ j₁.1).1 →
          ({(i₁ : ℤ), (Z.interleaver i₁ j₁.1).1} : Finset ℤ) =
            {(i₂ : ℤ), (Z.interleaver i₂ j₂.1).1} →
          i₁ = i₂ ∧ j₁.1 = j₂.1) := rfl

theorem IsScattering.strictlyCausal {Z : ZipperCode} (h : Z.IsScattering) :
    Z.IsStrictlyCausal :=
  h.1

/-- Under strict causality, the scattering property is equivalent to row-wise injectivity of
`φ₁(i, ·)` on virtual coordinates mapping into nonnegative rows. -/
theorem isScattering_iff_sameRow_inj (Z : ZipperCode) :
    Z.IsScattering ↔
      Z.IsStrictlyCausal ∧
        ∀ i (j₁ j₂ : Fin (Z.rowLen i)),
          j₁ ∈ Z.virtualPos i → j₂ ∈ Z.virtualPos i →
          0 ≤ (Z.interleaver i j₁.1).1 →
          (Z.interleaver i j₁.1).1 = (Z.interleaver i j₂.1).1 →
          j₁ = j₂ := by
  constructor
  · rintro ⟨hsc, hpair⟩
    refine ⟨hsc, fun i j₁ j₂ hj₁ hj₂ h0 heq ↦ Fin.ext ?_⟩
    exact (hpair i i j₁ j₂ hj₁ hj₂ h0 (by rw [heq])).2
  · rintro ⟨hsc, hinj⟩
    refine ⟨hsc, fun i₁ i₂ j₁ j₂ hj₁ hj₂ _ hset ↦ ?_⟩
    have hlt₁ : (Z.interleaver i₁ j₁.1).1 < i₁ := hsc i₁ j₁ hj₁
    have hlt₂ : (Z.interleaver i₂ j₂.1).1 < i₂ := hsc i₂ j₂ hj₂
    have hi₁_mem : (i₁ : ℤ) ∈ ({(i₂ : ℤ), (Z.interleaver i₂ j₂.1).1} : Finset ℤ) := by
      rw [← hset]
      simp
    have hi₂_mem : (i₂ : ℤ) ∈ ({(i₁ : ℤ), (Z.interleaver i₁ j₁.1).1} : Finset ℤ) := by
      rw [hset]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁_mem hi₂_mem
    have hi_eq : i₁ = i₂ := by omega
    subst hi_eq
    have hp₁_mem : (Z.interleaver i₁ j₁.1).1 ∈
        ({(i₁ : ℤ), (Z.interleaver i₁ j₂.1).1} : Finset ℤ) := by
      rw [← hset]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁_mem
    have hp_eq : (Z.interleaver i₁ j₁.1).1 = (Z.interleaver i₁ j₂.1).1 := by omega
    have h0' : 0 ≤ (Z.interleaver i₁ j₁.1).1 := by omega
    exact ⟨rfl, congrArg Fin.val (hinj i₁ j₁ j₂ hj₁ hj₂ h0' hp_eq)⟩

end ZipperCode

end Papers.arxiv_2203_10120
