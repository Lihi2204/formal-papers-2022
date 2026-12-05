module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglin Chen, Tongyang Xu, Izzat Darwazeh,
   "Index Modulation Pattern Design for Non-Orthogonal Multicarrier Signal Waveforms",
   arXiv:2204.08213 (v1), https://arxiv.org/abs/2204.08213. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Core Definitions for Coded SEFDM-IM Waveforms and Pattern Designs

This module defines the shared structures, canonical linear-code and Tanner-graph carriers,
activation-pattern lookup tables, and `SubblockCodebook` interface for Chen, Xu, and Darwazeh
(`arXiv:2204.08213v1`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_08213

/-! ### Complex signal constellations -/

/-- An `M`-ary complex modulation constellation represented by an injective `Fin M ↪ ℂ`. -/
@[ext]
structure Constellation (M : ℕ) where
  /-- Underlying injective map from symbol indices `Fin M` into `ℂ`. -/
  toEmbedding : Fin M ↪ ℂ

/-- Coercion evaluating a constellation `Υ` on symbol indices `Fin M`. -/
instance instCoeFunConstellation (M : ℕ) : CoeFun (Constellation M) (fun _ ↦ Fin M → ℂ) where
  coe Υ := Υ.toEmbedding

namespace Constellation

@[simp] theorem coe_mk {M : ℕ} (f : Fin M ↪ ℂ) (m : Fin M) :
    (⟨f⟩ : Constellation M) m = f m := by rfl

/-- Distinct symbol indices map to distinct complex constellation points. -/
theorem injective {M : ℕ} (Υ : Constellation M) : Function.Injective Υ := Υ.toEmbedding.injective

/-- Finite set of complex symbol points of an `M`-ary constellation. -/
def toFinset {M : ℕ} (Υ : Constellation M) : Finset ℂ := Finset.univ.map Υ.toEmbedding

theorem toFinset_def {M : ℕ} (Υ : Constellation M) :
    Υ.toFinset = Finset.univ.map Υ.toEmbedding := by rfl

@[simp] theorem mem_toFinset {M : ℕ} {Υ : Constellation M} {z : ℂ} :
    z ∈ Υ.toFinset ↔ ∃ m : Fin M, Υ m = z := by simp [toFinset]

@[simp] theorem card_toFinset {M : ℕ} (Υ : Constellation M) : Υ.toFinset.card = M := by
  simp [toFinset]

/-- Average symbol energy `(∑ m, ‖Υ m‖ ^ 2) / M` of a constellation `Υ`. -/
noncomputable def avgEnergy {M : ℕ} (Υ : Constellation M) : ℝ :=
  (∑ m : Fin M, ‖Υ m‖ ^ 2) / (M : ℝ)

theorem avgEnergy_def {M : ℕ} (Υ : Constellation M) :
    Υ.avgEnergy = (∑ m : Fin M, ‖Υ m‖ ^ 2) / (M : ℝ) := by rfl

/-- Unit average symbol energy predicate `Υ.avgEnergy = 1`. -/
def IsUnitEnergy {M : ℕ} (Υ : Constellation M) : Prop := Υ.avgEnergy = 1

@[simp] theorem isUnitEnergy_iff {M : ℕ} (Υ : Constellation M) :
    Υ.IsUnitEnergy ↔ Υ.avgEnergy = 1 := by rfl

/-- Zero-mean symbol predicate `∑ m, Υ m = 0` satisfied by symmetric PSK/QAM constellations. -/
def IsZeroMean {M : ℕ} (Υ : Constellation M) : Prop := ∑ m : Fin M, Υ m = 0

@[simp] theorem isZeroMean_iff {M : ℕ} (Υ : Constellation M) :
    Υ.IsZeroMean ↔ ∑ m : Fin M, Υ m = 0 := by rfl

/-- Predicate stating that a constellation does not use `0` as an active modulation symbol. -/
def HasNoZeroSymbol {M : ℕ} (Υ : Constellation M) : Prop := ∀ m : Fin M, Υ m ≠ 0

@[simp] theorem hasNoZeroSymbol_iff {M : ℕ} (Υ : Constellation M) :
    Υ.HasNoZeroSymbol ↔ ∀ m : Fin M, Υ m ≠ 0 := Iff.rfl

/-- Set of distinct ordered symbol index pairs `(m₁, m₂)` with `m₁ ≠ m₂`. -/
def distinctPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2)

@[simp] theorem mem_distinctPairs {M : ℕ} {p : Fin M × Fin M} :
    p ∈ distinctPairs M ↔ p.1 ≠ p.2 := by simp [distinctPairs]

theorem distinctPairs_nonempty {M : ℕ} (hM : 1 < M) : (distinctPairs M).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, hM⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩

/-- Minimum squared Euclidean distance `min_{m₁ ≠ m₂} ‖Υ m₁ - Υ m₂‖²` between distinct symbols
of an `M`-ary constellation (`M > 1`). -/
noncomputable def minSqDist {M : ℕ} (hM : 1 < M) (Υ : Constellation M) : ℝ :=
  (distinctPairs M).inf' (distinctPairs_nonempty hM) (fun p ↦ ‖Υ p.1 - Υ p.2‖ ^ 2)

theorem minSqDist_def {M : ℕ} (hM : 1 < M) (Υ : Constellation M) :
    Υ.minSqDist hM =
      (distinctPairs M).inf' (distinctPairs_nonempty hM) (fun p ↦ ‖Υ p.1 - Υ p.2‖ ^ 2) := by rfl

end Constellation

export Constellation (avgEnergy IsUnitEnergy IsZeroMean HasNoZeroSymbol minSqDist)

/-! ### Binary parity-check encoders and canonical linear-code carriers -/

/-- Binary linear parity-check encoder mapping `k` information bits injectively onto
`parityCheckMatrix.checkedBy`. -/
@[ext]
structure BinaryParityCheckEncoder (k n m : ℕ) where
  /-- Binary parity-check matrix specifying the zero-syndrome codeword subspace. -/
  parityCheckMatrix : Matrix (Fin m) (Fin n) (ZMod 2)
  /-- Injective linear encoding map from `k`-bit messages to `n`-bit codewords. -/
  encode : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)
  /-- Distinct message vectors map to distinct codewords. -/
  injective_encode : Function.Injective encode
  /-- The image of `encode` is precisely the kernel code `parityCheckMatrix.checkedBy`. -/
  range_encode_eq_checkedBy : LinearMap.range encode = parityCheckMatrix.checkedBy

/-- Canonical `TauCeti.LinearCode (ZMod 2) (Fin n)` associated with `E`. -/
def BinaryParityCheckEncoder.code {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) : TauCeti.LinearCode (ZMod 2) (Fin n) :=
  E.parityCheckMatrix.checkedBy

theorem BinaryParityCheckEncoder.code_def {k n m : ℕ} (E : BinaryParityCheckEncoder k n m) :
    E.code = E.parityCheckMatrix.checkedBy := by rfl

/-- `E.parityCheckMatrix` is a parity-check matrix of `E.code`. -/
theorem BinaryParityCheckEncoder.isParityCheckMatrix {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) :
    E.code.IsParityCheckMatrix E.parityCheckMatrix :=
  Matrix.isParityCheckMatrix_checkedBy E.parityCheckMatrix

/-- Bipartite Tanner graph of `E.parityCheckMatrix` on `Fin n` variable nodes and `Fin m` checks. -/
def BinaryParityCheckEncoder.tannerGraph {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) : CodingTheory.TannerGraph (Fin n) (Fin m) :=
  CodingTheory.TannerGraph.ofMatrix E.parityCheckMatrix

theorem BinaryParityCheckEncoder.tannerGraph_def {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) :
    E.tannerGraph = CodingTheory.TannerGraph.ofMatrix E.parityCheckMatrix := by rfl

/-! ### Subblock IM codebooks, guard predicate, and lookup tables -/

/-- Valid SEFDM-IM subblock codebook pairing `patternCount = 2 ^ L₁` activation patterns and
`dataCount = 2 ^ L₂` data symbol combinations with bijective bit labels and `K`-subcarrier complex
vectors vanishing on inactive subcarriers. -/
@[ext]
structure SubblockCodebook (K L₁ L₂ : ℕ) where
  /-- Number of valid index patterns (`2 ^ L₁`). -/
  patternCount : ℕ
  /-- Number of data combinations per pattern (`2 ^ L₂`). -/
  dataCount : ℕ
  /-- Binary activation pattern `I^g ∈ {0, 1}^K` for pattern index `u`. -/
  activationPattern : Fin patternCount → Fin K → ZMod 2
  /-- `l`-th index bit (`ZMod 2`) of activation pattern `u`. -/
  indexBit : Fin patternCount → Fin L₁ → ZMod 2
  /-- `v`-th data bit (`ZMod 2`) of data combination `d`. -/
  dataBit : Fin dataCount → Fin L₂ → ZMod 2
  /-- `indexBit` is a bijection onto `(Fin L₁ → ZMod 2)`. -/
  indexBit_bijective : Function.Bijective indexBit
  /-- `dataBit` is a bijection onto `(Fin L₂ → ZMod 2)`. -/
  dataBit_bijective : Function.Bijective dataBit
  /-- Valid complex `K`-subcarrier subblock vector `S^g(u, d)` indexed by `u` and `d`. -/
  subblockVector : Fin patternCount → Fin dataCount → Fin K → ℂ
  /-- Inactive subcarriers (`activationPattern u ρ = 0`) carry zero symbol amplitude. -/
  inactive_eq_zero : ∀ u d ρ, activationPattern u ρ = 0 → subblockVector u d ρ = 0

/-- Index-bit partition `{u | cb.indexBit u l = b}`. -/
def SubblockCodebook.indexPatternClass {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (l : Fin L₁) (b : ZMod 2) : Finset (Fin cb.patternCount) :=
  Finset.univ.filter (fun u ↦ cb.indexBit u l = b)

theorem SubblockCodebook.indexPatternClass_def {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (l : Fin L₁) (b : ZMod 2) :
    cb.indexPatternClass l b = Finset.univ.filter (fun u ↦ cb.indexBit u l = b) := by rfl

@[simp] theorem SubblockCodebook.mem_indexPatternClass {K L₁ L₂ : ℕ}
    (cb : SubblockCodebook K L₁ L₂) (l : Fin L₁) (b : ZMod 2) (u : Fin cb.patternCount) :
    u ∈ cb.indexPatternClass l b ↔ cb.indexBit u l = b := by
  simp [SubblockCodebook.indexPatternClass]

/-- Data-bit partition `{d | cb.dataBit d v = b}`. -/
def SubblockCodebook.dataSymbolClass {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (v : Fin L₂) (b : ZMod 2) : Finset (Fin cb.dataCount) :=
  Finset.univ.filter (fun d ↦ cb.dataBit d v = b)

theorem SubblockCodebook.dataSymbolClass_def {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (v : Fin L₂) (b : ZMod 2) :
    cb.dataSymbolClass v b = Finset.univ.filter (fun d ↦ cb.dataBit d v = b) := by rfl

@[simp] theorem SubblockCodebook.mem_dataSymbolClass {K L₁ L₂ : ℕ}
    (cb : SubblockCodebook K L₁ L₂) (v : Fin L₂) (b : ZMod 2) (d : Fin cb.dataCount) :
    d ∈ cb.dataSymbolClass v b ↔ cb.dataBit d v = b := by
  simp [SubblockCodebook.dataSymbolClass]

/-- Guard-subcarrier predicate: the final subcarrier `⟨K - 1, hK⟩` of a `K`-subcarrier
activation pattern `I` is left inactive (`I ⟨K - 1, hK⟩ = 0`). -/
def HasGuardLastSubcarrier {K : ℕ} (hK : 0 < K) (I : Fin K → ZMod 2) : Prop :=
  I ⟨K - 1, Nat.sub_lt hK one_pos⟩ = 0

theorem hasGuardLastSubcarrier_def {K : ℕ} (hK : 0 < K) (I : Fin K → ZMod 2) :
    HasGuardLastSubcarrier hK I ↔ I ⟨K - 1, Nat.sub_lt hK one_pos⟩ = 0 := by rfl

/-- Modulation cardinality parameters for mixed-modulation `[4, (1, 2)]` index modulation:
`M_B * M_C = M_A` and `M_B ≠ M_A ∨ M_C ≠ M_A`. -/
@[ext]
structure SefdmIm3Params412 where
  /-- Base modulation order `M_A` in patterns 1, 3, 4. -/
  M_A : ℕ
  /-- First active subcarrier modulation order `M_B` in pattern 2. -/
  M_B : ℕ
  /-- Second active subcarrier modulation order `M_C` in pattern 2. -/
  M_C : ℕ
  /-- Positivity of `M_A`. -/
  hA_pos : 0 < M_A
  /-- Positivity of `M_B`. -/
  hB_pos : 0 < M_B
  /-- Positivity of `M_C`. -/
  hC_pos : 0 < M_C
  /-- Constant data-bit count condition `M_B * M_C = M_A`. -/
  prod_eq : M_B * M_C = M_A
  /-- Distinguishability condition `(M_B ≠ M_A) ∨ (M_C ≠ M_A)`. -/
  distinct_mod : M_B ≠ M_A ∨ M_C ≠ M_A

/-- Modulation cardinality parameters for mixed-modulation `[4, (2, 3)]` index modulation:
`M_B * M_C * M_D = M_A ^ 2` and `M_B ≠ M_A ∨ M_C ≠ M_A ∨ M_D ≠ M_A`. -/
@[ext]
structure SefdmIm3Params423 where
  /-- Base modulation order `M_A` in patterns 1, 3, 4. -/
  M_A : ℕ
  /-- Modulation order `M_B` on subcarrier 1 in pattern 2. -/
  M_B : ℕ
  /-- Modulation order `M_C` on subcarrier 2 in pattern 2. -/
  M_C : ℕ
  /-- Modulation order `M_D` on subcarrier 3 in pattern 2. -/
  M_D : ℕ
  /-- Positivity of `M_A`. -/
  hA_pos : 0 < M_A
  /-- Positivity of `M_B`. -/
  hB_pos : 0 < M_B
  /-- Positivity of `M_C`. -/
  hC_pos : 0 < M_C
  /-- Positivity of `M_D`. -/
  hD_pos : 0 < M_D
  /-- Constant data-bit count condition `M_B * M_C * M_D = M_A ^ 2`. -/
  prod_eq : M_B * M_C * M_D = M_A ^ 2
  /-- Distinguishability condition `(M_B ≠ M_A) ∨ (M_C ≠ M_A) ∨ (M_D ≠ M_A)`. -/
  distinct_mod : M_B ≠ M_A ∨ M_C ≠ M_A ∨ M_D ≠ M_A

/-- Mixed-modulation `[4, (1, 2)]` parameters for QPSK (`M_A = 4`, BPSK+BPSK `M_B = M_C = 2`). -/
@[expose] def sefdmIm3Qpsk412 : SefdmIm3Params412 :=
  ⟨4, 2, 2, by omega, by omega, by omega, rfl, Or.inl (by decide)⟩

/-- Mixed-modulation `[4, (1, 2)]` parameters for 8QAM (`M_A = 8`, QPSK+BPSK `M_B = 4, M_C = 2`). -/
@[expose] def sefdmIm3EightQam412 : SefdmIm3Params412 :=
  ⟨8, 4, 2, by omega, by omega, by omega, rfl, Or.inl (by decide)⟩

/-- Mixed-modulation `[4, (1, 2)]` parameters for 16QAM (`M_A = 16`, QPSK+QPSK `M_B = M_C = 4`). -/
@[expose] def sefdmIm3SixteenQam412 : SefdmIm3Params412 :=
  ⟨16, 4, 4, by omega, by omega, by omega, rfl, Or.inl (by decide)⟩

/-- Mixed-modulation `[4, (2, 3)]` parameters for QPSK (`M_A = 4`, BPSK+QPSK+BPSK). -/
@[expose] def sefdmIm3Qpsk423 : SefdmIm3Params423 :=
  ⟨4, 2, 4, 2, by omega, by omega, by omega, by omega, rfl, Or.inl (by decide)⟩

@[simp] theorem sefdmIm3Qpsk412_M_A : sefdmIm3Qpsk412.M_A = 4 := rfl
@[simp] theorem sefdmIm3EightQam412_M_A : sefdmIm3EightQam412.M_A = 8 := rfl
@[simp] theorem sefdmIm3SixteenQam412_M_A : sefdmIm3SixteenQam412.M_A = 16 := rfl
@[simp] theorem sefdmIm3Qpsk423_M_A : sefdmIm3Qpsk423.M_A = 4 := rfl

/-- Index bits `[0,0], [0,1], [1,0], [1,1]` for a 4-pattern (`L₁ = 2`) IM lookup table. -/
@[expose] def twoIndexBits : Fin 4 → Fin 2 → ZMod 2
  | 0 => ![0, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 0]
  | 3 => ![1, 1]

/-- Canonical `k`-bit binary index labeling `Fin M → Fin k → ZMod 2`. -/
def binaryIndexBits (k M : ℕ) (m : Fin M) (v : Fin k) : ZMod 2 :=
  ((m.1 / 2 ^ v.1 : ℕ) : ZMod 2)

theorem binaryIndexBits_apply (k M : ℕ) (m : Fin M) (v : Fin k) :
    binaryIndexBits k M m v = ((m.1 / 2 ^ v.1 : ℕ) : ZMod 2) := by rfl

/-- Traditional `[4, 1]` activation lookup table (Table I). -/
@[expose] def table1Patterns : Fin 4 → Fin 4 → ZMod 2
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 0, 0, 1]
  | 2 => ![0, 1, 0, 0]
  | 3 => ![0, 0, 1, 0]

/-- Traditional/OFDM-IM `[4, 2]` activation lookup table. -/
@[expose] def table42Patterns : Fin 4 → Fin 4 → ZMod 2
  | 0 => ![1, 1, 0, 0]
  | 1 => ![0, 0, 1, 1]
  | 2 => ![1, 0, 1, 0]
  | 3 => ![0, 1, 0, 1]

/-- Proposed `[4, (1, 2)]` activation lookup table with guard last subcarrier (Table II). -/
@[expose] def table2Patterns : Fin 4 → Fin 4 → ZMod 2
  | 0 => ![1, 0, 0, 0]
  | 1 => ![1, 0, 1, 0]
  | 2 => ![0, 1, 0, 0]
  | 3 => ![0, 0, 1, 0]

/-- Proposed `[4, (2, 3)]` activation lookup table with guard last subcarrier (Table III). -/
@[expose] def table3Patterns : Fin 4 → Fin 4 → ZMod 2
  | 0 => ![0, 1, 1, 0]
  | 1 => ![1, 1, 1, 0]
  | 2 => ![1, 0, 1, 0]
  | 3 => ![1, 1, 0, 0]

/-- Traditional `[4, 3]` activation lookup table (Table IV). -/
@[expose] def table4Patterns : Fin 4 → Fin 4 → ZMod 2
  | 0 => ![0, 1, 1, 1]
  | 1 => ![1, 1, 1, 0]
  | 2 => ![1, 0, 1, 1]
  | 3 => ![1, 1, 0, 1]

end Papers.arxiv_2204_08213
