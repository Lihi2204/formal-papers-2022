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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2204_08213.Defs
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Systematic.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases

/-!
# Coded SEFDM-IM Transmitter Model: Encoding, Activation Mapping, and Constellations

Formalizes the LDPC-coded SEFDM-IM transmitter front-end under standard Lean axioms: bit/group
splitting (`bitSplitEquiv`, `groupSplitEquiv`), parity-check and generator matrices
(`BinaryParityCheckEncoder`, `systematicParityCheckEncoder`, `codingRate`,
`isInformationSet_systematicParityCheckEncoder`), binary index equivalences (`indexBitCount`,
`validPatternCount`, `binaryIndexEquiv`), activation matrices (`activationMatrix`, `subblockMap`),
`SubblockCodebook` partitions, `powerScaledConstellation`, and `concatSubblocks`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2204_08213

/-! ### Bit splitting, group splitting, and binary parity-check encoders -/

/-- Linear equivalence splitting a `(B₁ + B₂)`-bit vector into `B₁`- and `B₂`-bit streams. -/
def bitSplitEquiv (B₁ B₂ : ℕ) :
    (Fin (B₁ + B₂) → ZMod 2) ≃ₗ[ZMod 2] (Fin B₁ → ZMod 2) × (Fin B₂ → ZMod 2) where
  toFun b := (fun i ↦ b (Fin.castAdd B₂ i), fun j ↦ b (Fin.natAdd B₁ j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := Fin.addCases p.1 p.2
  left_inv b := by ext k; cases k using Fin.addCases <;> simp
  right_inv p := by ext i <;> simp
theorem bitSplitEquiv_def (B₁ B₂ : ℕ) (b : Fin (B₁ + B₂) → ZMod 2) : bitSplitEquiv B₁ B₂ b =
    (fun i ↦ b (Fin.castAdd B₂ i), fun j ↦ b (Fin.natAdd B₁ j)) := by rfl
@[simp] theorem bitSplitEquiv_apply_fst (B₁ B₂ : ℕ) (b : Fin (B₁ + B₂) → ZMod 2)
    (i : Fin B₁) : (bitSplitEquiv B₁ B₂ b).1 i = b (Fin.castAdd B₂ i) := by rfl
@[simp] theorem bitSplitEquiv_apply_snd (B₁ B₂ : ℕ) (b : Fin (B₁ + B₂) → ZMod 2)
    (j : Fin B₂) : (bitSplitEquiv B₁ B₂ b).2 j = b (Fin.natAdd B₁ j) := by rfl
@[simp] theorem bitSplitEquiv_symm_castAdd (B₁ B₂ : ℕ)
    (p : (Fin B₁ → ZMod 2) × (Fin B₂ → ZMod 2)) (i : Fin B₁) :
    (bitSplitEquiv B₁ B₂).symm p (Fin.castAdd B₂ i) = p.1 i := by simp [bitSplitEquiv]
@[simp] theorem bitSplitEquiv_symm_natAdd (B₁ B₂ : ℕ)
    (p : (Fin B₁ → ZMod 2) × (Fin B₂ → ZMod 2)) (j : Fin B₂) :
    (bitSplitEquiv B₁ B₂).symm p (Fin.natAdd B₁ j) = p.2 j := by simp [bitSplitEquiv]
/-- Recombining bit streams via `(bitSplitEquiv B₁ B₂).symm` adds their Hamming distances. -/
theorem hammingDist_bitSplitEquiv_symm (B₁ B₂ : ℕ) (x₁ y₁ : Fin B₁ → ZMod 2)
    (x₂ y₂ : Fin B₂ → ZMod 2) : hammingDist ((bitSplitEquiv B₁ B₂).symm (x₁, x₂))
      ((bitSplitEquiv B₁ B₂).symm (y₁, y₂)) = hammingDist x₁ y₁ + hammingDist x₂ y₂ := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_add,
    bitSplitEquiv_symm_castAdd, bitSplitEquiv_symm_natAdd]
/-- Splitting `(B₁ + B₂)`-bit vectors preserves total Hamming distance across branches. -/
theorem hammingDist_bitSplitEquiv (B₁ B₂ : ℕ) (x y : Fin (B₁ + B₂) → ZMod 2) :
    hammingDist (bitSplitEquiv B₁ B₂ x).1 (bitSplitEquiv B₁ B₂ y).1 +
      hammingDist (bitSplitEquiv B₁ B₂ x).2 (bitSplitEquiv B₁ B₂ y).2 = hammingDist x y := by
  simpa [(bitSplitEquiv B₁ B₂).symm_apply_apply] using
    (hammingDist_bitSplitEquiv_symm B₁ B₂ (bitSplitEquiv B₁ B₂ x).1 (bitSplitEquiv B₁ B₂ y).1
      (bitSplitEquiv B₁ B₂ x).2 (bitSplitEquiv B₁ B₂ y).2).symm

/-- Row-major subcarrier or bit index placing position `ρ` of subblock `g` at `g * K + ρ`. -/
def subblockIndex (G K : ℕ) (g : Fin G) (ρ : Fin K) : Fin (G * K) :=
  ⟨g.1 * K + ρ.1, by nlinarith [g.2, ρ.2]⟩
@[simp] theorem val_subblockIndex (G K : ℕ) (g : Fin G) (ρ : Fin K) :
    (subblockIndex G K g ρ).1 = g.1 * K + ρ.1 := by rfl
theorem subblockIndex_def (G K : ℕ) (g : Fin G) (ρ : Fin K) : subblockIndex G K g ρ =
    ⟨g.1 * K + ρ.1, val_subblockIndex G K g ρ ▸ (subblockIndex G K g ρ).2⟩ := by ext; simp

/-- Equivalence between subblock-offset pairs `(g, ρ) : Fin G × Fin K` and `Fin (G * K)`. -/
def subblockIndexEquiv (G K : ℕ) : Fin G × Fin K ≃ Fin (G * K) where
  toFun p := subblockIndex G K p.1 p.2
  invFun k :=
    have hK : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 k
    (⟨k.1 / K, Nat.div_lt_of_lt_mul (Nat.mul_comm G K ▸ k.2)⟩, ⟨k.1 % K, Nat.mod_lt _ hK⟩)
  left_inv := fun ⟨g, ρ⟩ ↦ by
    have hK : 0 < K := Nat.zero_le ρ.1 |>.trans_lt ρ.2
    ext <;> simp [Nat.mul_comm g.1 K, Nat.mul_add_div hK, Nat.div_eq_of_lt ρ.2,
      Nat.mod_eq_of_lt ρ.2]
  right_inv k := by ext; simp [Nat.mul_comm (_ / K) K, Nat.div_add_mod]
theorem subblockIndexEquiv_def (G K : ℕ) (p : Fin G × Fin K) :
    subblockIndexEquiv G K p = subblockIndex G K p.1 p.2 := by rfl
@[simp] theorem subblockIndexEquiv_apply (G K : ℕ) (g : Fin G) (ρ : Fin K) :
    subblockIndexEquiv G K (g, ρ) = subblockIndex G K g ρ := by rfl
@[simp] theorem subblockIndexEquiv_symm_subblockIndex (G K : ℕ) (g : Fin G) (ρ : Fin K) :
    (subblockIndexEquiv G K).symm (subblockIndex G K g ρ) = (g, ρ) :=
  (subblockIndexEquiv G K).symm_apply_apply (g, ρ)
/-- Uncurried `subblockIndex` is injective. -/
theorem subblockIndex_injective (G K : ℕ) :
    Function.Injective (Function.uncurry (subblockIndex G K)) := (subblockIndexEquiv G K).injective
@[simp] theorem subblockIndex_eq_iff {G K : ℕ} {g₁ g₂ : Fin G} {ρ₁ ρ₂ : Fin K} :
    subblockIndex G K g₁ ρ₁ = subblockIndex G K g₂ ρ₂ ↔ g₁ = g₂ ∧ ρ₁ = ρ₂ := by
  simpa [Prod.ext_iff] using (subblockIndexEquiv G K).injective.eq_iff (a := (g₁, ρ₁)) (b :=
    (g₂, ρ₂))

/-- Linear equivalence partitioning a `(G * L)`-bit coded vector over `ZMod 2` into `G` groups. -/
def groupSplitEquiv (G L : ℕ) :
    (Fin (G * L) → ZMod 2) ≃ₗ[ZMod 2] (Fin G → Fin L → ZMod 2) where
  toFun c g l := c (subblockIndex G L g l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun d k := d ((subblockIndexEquiv G L).symm k).1 ((subblockIndexEquiv G L).symm k).2
  left_inv c := by ext k; simp [← subblockIndexEquiv_apply]
  right_inv d := by ext g l; simp
theorem groupSplitEquiv_def (G L : ℕ) (c : Fin (G * L) → ZMod 2) :
    groupSplitEquiv G L c = fun g l ↦ c (subblockIndex G L g l) := by rfl
@[simp] theorem groupSplitEquiv_apply (G L : ℕ) (c : Fin (G * L) → ZMod 2)
    (g : Fin G) (l : Fin L) : groupSplitEquiv G L c g l = c (subblockIndex G L g l) := by rfl
@[simp] theorem groupSplitEquiv_symm_subblockIndex (G L : ℕ)
    (d : Fin G → Fin L → ZMod 2) (g : Fin G) (l : Fin L) :
    (groupSplitEquiv G L).symm d (subblockIndex G L g l) = d g l := by simp [groupSplitEquiv]
/-- Reassembling `G` bit groups via `(groupSplitEquiv G L).symm` sums per-group distances. -/
theorem hammingDist_groupSplitEquiv_symm (G L : ℕ) (x y : Fin G → Fin L → ZMod 2) :
    hammingDist ((groupSplitEquiv G L).symm x) ((groupSplitEquiv G L).symm y) =
      ∑ g : Fin G, hammingDist (x g) (y g) := by
  simp only [hammingDist, Finset.card_filter]
  rw [← (subblockIndexEquiv G L).sum_comp]; simp [Fintype.sum_prod_type]

@[simp] theorem BinaryParityCheckEncoder.mulVec_encode_eq_zero {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) (u : Fin k → ZMod 2) :
    E.parityCheckMatrix *ᵥ E.encode u = 0 :=
  Matrix.mem_checkedBy_iff.mp (E.range_encode_eq_checkedBy ▸ LinearMap.mem_range_self _ u)
/-- A word lies in the encoder range iff its syndrome under `parityCheckMatrix` vanishes. -/
theorem BinaryParityCheckEncoder.mem_range_encode_iff {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) (c : Fin n → ZMod 2) :
    c ∈ LinearMap.range E.encode ↔ E.parityCheckMatrix *ᵥ c = 0 := by
  rw [E.range_encode_eq_checkedBy, Matrix.mem_checkedBy_iff]
/-- A word belongs to `E.code` iff its parity-check syndrome `E.parityCheckMatrix *ᵥ c` is `0`. -/
@[simp] theorem BinaryParityCheckEncoder.mem_code_iff {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) (c : Fin n → ZMod 2) :
    c ∈ E.code ↔ E.parityCheckMatrix *ᵥ c = 0 := by
  rw [BinaryParityCheckEncoder.code_def, Matrix.mem_checkedBy_iff]
/-- Characterization of `1 : ZMod 2` as `≠ 0`. -/
theorem zmod_two_eq_one_iff_ne_zero (x : ZMod 2) : x = 1 ↔ x ≠ 0 :=
  ⟨fun h ↦ h ▸ one_ne_zero, fun h ↦ ZMod.val_injective 2
    (by simp only [ZMod.val_one]; have := ZMod.val_lt x; have := (ZMod.val_ne_zero x).mpr h; omega)⟩
/-- A word `c` belongs to `E.code` iff every check node of `E.tannerGraph` sums to `0`. -/
theorem BinaryParityCheckEncoder.mem_code_iff_tannerGraph {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) (c : Fin n → ZMod 2) :
    c ∈ E.code ↔ ∀ check : Fin m, ∑ v ∈ E.tannerGraph.vnNeighbors check, c v = 0 := by
  rw [E.mem_code_iff, funext_iff]
  refine forall_congr' fun check ↦ ?_
  have hvn : E.tannerGraph.vnNeighbors check =
      Finset.univ.filter (fun v : Fin n ↦ E.parityCheckMatrix check v ≠ 0) := by
    ext v; rw [BinaryParityCheckEncoder.tannerGraph_def]
    simp [CodingTheory.TannerGraph.mem_vnNeighbors, CodingTheory.TannerGraph.ofMatrix_adj]
  rw [hvn, Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_filter]
  refine Eq.congr_left (Finset.sum_congr rfl fun v _ ↦ ?_)
  by_cases hv : E.parityCheckMatrix check v = 0
  · simp [hv]
  · simp [(zmod_two_eq_one_iff_ne_zero _).mpr hv]

/-- Standard `k × n` binary generator matrix whose `i`-th row is `E.encode (Pi.single i 1)`. -/
def BinaryParityCheckEncoder.generatorMatrix {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) : Matrix (Fin k) (Fin n) (ZMod 2) :=
  Matrix.of fun i ↦ E.encode (Pi.single i 1)
theorem BinaryParityCheckEncoder.generatorMatrix_def {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) :
    E.generatorMatrix = Matrix.of fun i ↦ E.encode (Pi.single i 1) := by rfl
@[simp] theorem BinaryParityCheckEncoder.generatorMatrix_apply {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) (i : Fin k) (j : Fin n) :
    E.generatorMatrix i j = E.encode (Pi.single i 1) j := by rfl
/-- `E.generatorMatrix` is a generator matrix of `E.code`. -/
theorem BinaryParityCheckEncoder.isGeneratorMatrix {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) :
    E.code.IsGeneratorMatrix E.generatorMatrix := by
  have hvec : ∀ a : Fin k → ZMod 2, a ᵥ* E.generatorMatrix = E.encode a := fun a ↦ by
    ext j
    have ha : a = ∑ i : Fin k, a i • Pi.single i (1 : ZMod 2) := by ext i'; simp [Pi.single_apply]
    conv_rhs => rw [ha, map_sum]
    simp [Matrix.vecMul, dotProduct]
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall, BinaryParityCheckEncoder.code_def,
    ← E.range_encode_eq_checkedBy]
  exact ⟨fun x ⟨a, ha⟩ ↦ ⟨a, ha ▸ hvec a⟩, fun a ↦ ⟨a, (hvec a).symm⟩⟩
/-- Orthogonality identity `H * Gᵀ = 0` for any binary parity-check encoder. -/
theorem BinaryParityCheckEncoder.parityCheck_mul_generator_transpose {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) :
    E.parityCheckMatrix * E.generatorMatrix.transpose = 0 :=
  E.isGeneratorMatrix.mul_transpose_eq_zero E.isParityCheckMatrix
/-- Message length never exceeds codeword length for a binary parity-check encoder. -/
theorem BinaryParityCheckEncoder.message_le_block {k n m : ℕ}
    (E : BinaryParityCheckEncoder k n m) : k ≤ n := by
  have h := LinearMap.finrank_le_finrank_of_injective E.injective_encode
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
/-- The binary code checked by `E.parityCheckMatrix` has `ZMod 2`-dimension `k`. -/
theorem finrank_checkedBy_eq {k n m : ℕ} (E : BinaryParityCheckEncoder k n m) :
    Module.finrank (ZMod 2) E.parityCheckMatrix.checkedBy = k := by
  rw [← E.range_encode_eq_checkedBy, LinearMap.finrank_range_of_inj E.injective_encode,
    Module.finrank_fin_fun]

/-- Coding rate `(finrank (ZMod 2) E.parityCheckMatrix.checkedBy) / n` of an encoder. -/
noncomputable def codingRate {k n m : ℕ} (E : BinaryParityCheckEncoder k n m) : ℝ :=
  (Module.finrank (ZMod 2) E.parityCheckMatrix.checkedBy : ℝ) / (n : ℝ)
theorem codingRate_def {k n m : ℕ} (E : BinaryParityCheckEncoder k n m) : codingRate E =
    (Module.finrank (ZMod 2) E.parityCheckMatrix.checkedBy : ℝ) / (n : ℝ) := by rfl
@[simp] theorem codingRate_eq_div {k n m : ℕ} (E : BinaryParityCheckEncoder k n m) :
    codingRate E = (k : ℝ) / (n : ℝ) := by rw [codingRate_def, finrank_checkedBy_eq]
/-- The coding rate is strictly positive whenever `0 < k`. -/
theorem codingRate_pos {k n m : ℕ} (E : BinaryParityCheckEncoder k n m) (hk : 0 < k) :
    0 < codingRate E := by
  have hn : 0 < n := lt_of_lt_of_le hk E.message_le_block; rw [codingRate_eq_div]; positivity
/-- The coding rate of any binary parity-check encoder lies in `[0, 1]`. -/
theorem codingRate_le_one {k n m : ℕ} (E : BinaryParityCheckEncoder k n m) : codingRate E ≤ 1 := by
  rw [codingRate_eq_div]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (by positivity)]; exact_mod_cast E.message_le_block

/-- Systematic binary parity-check encoder with generator `[I_k | P]` and check matrix
`[-Pᵀ | I_m]` reindexed onto `Fin (k + m)`. -/
def systematicParityCheckEncoder {k m : ℕ}
    (P : Matrix (Fin k) (Fin m) (ZMod 2)) : BinaryParityCheckEncoder k (k + m) m where
  parityCheckMatrix :=
    (Matrix.fromCols (-Pᵀ) (1 : Matrix (Fin m) (Fin m) (ZMod 2))).submatrix id finSumFinEquiv.symm
  encode :=
    ((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) P).submatrix id
      finSumFinEquiv.symm).vecMulLinear
  injective_encode := fun u₁ u₂ h ↦ funext fun i ↦ by
    simpa [Matrix.vecMul, dotProduct, Matrix.one_apply] using congrFun h (Fin.castAdd m i)
  range_encode_eq_checkedBy := by
    rw [← Matrix.generatedBy_def]
    exact Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one_submatrix P
      finSumFinEquiv.symm
@[simp] theorem systematicParityCheckEncoder_encode_castAdd {k m : ℕ}
    (P : Matrix (Fin k) (Fin m) (ZMod 2)) (u : Fin k → ZMod 2) (i : Fin k) :
    (systematicParityCheckEncoder P).encode u (Fin.castAdd m i) = u i := by
  simp [systematicParityCheckEncoder, Matrix.vecMul, dotProduct, Matrix.one_apply]
@[simp] theorem systematicParityCheckEncoder_encode_natAdd {k m : ℕ}
    (P : Matrix (Fin k) (Fin m) (ZMod 2)) (u : Fin k → ZMod 2) (j : Fin m) :
    (systematicParityCheckEncoder P).encode u (Fin.natAdd k j) = (u ᵥ* P) j := by
  simp [systematicParityCheckEncoder, Matrix.vecMul, dotProduct]
/-- The first `k` coordinates form an information set for `systematicParityCheckEncoder P`. -/
theorem isInformationSet_systematicParityCheckEncoder {k m : ℕ}
    (P : Matrix (Fin k) (Fin m) (ZMod 2)) :
    TauCeti.IsInformationSet (systematicParityCheckEncoder P).code
      (Set.range (Fin.castAdd m)) := by
  rw [TauCeti.isInformationSet_iff_existsUnique]
  intro y
  let E := systematicParityCheckEncoder P
  let u : Fin k → ZMod 2 := fun i ↦ y ⟨Fin.castAdd m i, ⟨i, rfl⟩⟩
  refine ⟨⟨E.encode u, by rw [BinaryParityCheckEncoder.code_def,
    ← E.range_encode_eq_checkedBy]; exact ⟨u, rfl⟩⟩,
    fun ⟨_, ⟨i, rfl⟩⟩ ↦ systematicParityCheckEncoder_encode_castAdd P u i, fun ⟨x, hx⟩ hxy ↦ ?_⟩
  rw [BinaryParityCheckEncoder.code_def, ← E.range_encode_eq_checkedBy] at hx
  rcases hx with ⟨u', rfl⟩
  exact Subtype.ext (congrArg E.encode (funext fun i ↦ by simpa [E, u] using hxy ⟨Fin.castAdd m i,
    ⟨i, rfl⟩⟩))
theorem codingRate_systematicParityCheckEncoder_half {k : ℕ} (hk : 0 < k)
    (P : Matrix (Fin k) (Fin k) (ZMod 2)) :
    codingRate (systematicParityCheckEncoder P) = 1 / 2 := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [codingRate_eq_div, Nat.cast_add]; field_simp [hkR]; ring

/-! ### Activation patterns, combinatoric bit counts, and subblock codebooks -/

/-- Set of active subcarrier indices `{ρ | I ρ = 1}` for `I : Fin K → ZMod 2`. -/
def activeSubcarriers {K : ℕ} (I : Fin K → ZMod 2) : Finset (Fin K) :=
  Finset.univ.filter (fun ρ ↦ I ρ = 1)
theorem activeSubcarriers_def {K : ℕ} (I : Fin K → ZMod 2) :
    activeSubcarriers I = Finset.univ.filter (fun ρ ↦ I ρ = 1) := by rfl
@[simp] theorem mem_activeSubcarriers {K : ℕ} {I : Fin K → ZMod 2} {ρ : Fin K} :
    ρ ∈ activeSubcarriers I ↔ I ρ = 1 := by simp [activeSubcarriers]
/-- The number of active subcarriers equals the Hamming weight of `I`. -/
theorem card_activeSubcarriers_eq_hammingNorm {K : ℕ} (I : Fin K → ZMod 2) :
    (activeSubcarriers I).card = hammingNorm I := by
  simp only [activeSubcarriers, hammingNorm, zmod_two_eq_one_iff_ne_zero]
/-- Binary activation patterns are uniquely determined by their active subcarrier sets. -/
theorem activeSubcarriers_injective {K : ℕ} : Function.Injective (@activeSubcarriers K) := by
  intro I₁ I₂ h; ext ρ
  have hmem : I₁ ρ = 1 ↔ I₂ ρ = 1 := by simpa [mem_activeSubcarriers] using Finset.ext_iff.mp h ρ
  have h1 := zmod_two_eq_one_iff_ne_zero (I₁ ρ)
  have h2 := zmod_two_eq_one_iff_ne_zero (I₂ ρ)
  by_cases ha : I₁ ρ = 0 <;> by_cases hb : I₂ ρ = 0 <;> simp_all

/-- Maximum number of index bits `⌊log₂ (Nat.choose K K_A)⌋` conveyed per subblock. -/
def indexBitCount (K K_A : ℕ) : ℕ := Nat.log 2 (Nat.choose K K_A)
/-- Number of valid activation patterns `U = 2 ^ indexBitCount K K_A`. -/
def validPatternCount (K K_A : ℕ) : ℕ := 2 ^ indexBitCount K K_A
theorem indexBitCount_def (K K_A : ℕ) :
    indexBitCount K K_A = Nat.log 2 (Nat.choose K K_A) := by rfl
theorem validPatternCount_def (K K_A : ℕ) :
    validPatternCount K K_A = 2 ^ indexBitCount K K_A := by rfl
/-- When `K_A ≤ K`, `indexBitCount K K_A` agrees with `⌊log₂ (K.choose K_A)⌋₊`. -/
theorem indexBitCount_eq_floor_logb {K K_A : ℕ} (h : K_A ≤ K) :
    indexBitCount K K_A = ⌊Real.logb 2 (Nat.choose K K_A)⌋₊ := by
  have hc : 0 < Nat.choose K K_A := Nat.choose_pos h
  have hcR : (0 : ℝ) < (Nat.choose K K_A : ℝ) := by positivity
  rw [indexBitCount_def, eq_comm, Nat.floor_eq_iff
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast hc))]
  exact ⟨(Real.le_logb_iff_rpow_le (by norm_num) hcR).mpr
      (by exact_mod_cast Nat.pow_log_le_self 2 hc.ne'),
    (Real.logb_lt_iff_lt_rpow (by norm_num) hcR).mpr
      (by rw [← Nat.cast_add_one, Real.rpow_natCast]; exact_mod_cast
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.choose K K_A))⟩
/-- The valid activation pattern count `2 ^ L₁` is always positive. -/
theorem validPatternCount_pos (K K_A : ℕ) : 0 < validPatternCount K K_A := by
  rw [validPatternCount_def]; positivity
/-- When `K_A ≤ K`, `validPatternCount K K_A ≤ K.choose K_A`. -/
theorem validPatternCount_le_choose {K K_A : ℕ} (h : K_A ≤ K) :
    validPatternCount K K_A ≤ Nat.choose K K_A := by
  rw [validPatternCount_def, indexBitCount_def]; exact Nat.pow_log_le_self 2 (Nat.choose_pos h).ne'
@[simp] theorem indexBitCount_four_one : indexBitCount 4 1 = 2 := by rw [indexBitCount_def]; decide
@[simp] theorem indexBitCount_four_two : indexBitCount 4 2 = 2 := by rw [indexBitCount_def]; decide
@[simp] theorem indexBitCount_four_three : indexBitCount 4 3 = 2 := by
  rw [indexBitCount_def]; decide
@[simp] theorem validPatternCount_four_one : validPatternCount 4 1 = 4 := by
  rw [validPatternCount_def, indexBitCount_four_one]; norm_num
@[simp] theorem validPatternCount_four_two : validPatternCount 4 2 = 4 := by
  rw [validPatternCount_def, indexBitCount_four_two]; norm_num
@[simp] theorem validPatternCount_four_three : validPatternCount 4 3 = 4 := by
  rw [validPatternCount_def, indexBitCount_four_three]; norm_num

/-- Canonical `k`-bit binary index labeling `Fin (2 ^ k) → Fin k → ZMod 2` is bijective. -/
theorem binaryIndexBits_bijective (k : ℕ) : Function.Bijective (binaryIndexBits k (2 ^ k)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  induction k with
  | zero => intro m₁ m₂ _; ext; omega
  | succ k ih =>
    intro m₁ m₂ h
    have hmod : m₁.1 % 2 = m₂.1 % 2 := by
      simpa [binaryIndexBits_apply, ZMod.val_natCast] using
        congrArg ZMod.val (congrFun h ⟨0, Nat.succ_pos k⟩)
    have hdiv : (⟨m₁.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using m₁.2)⟩ : Fin (2 ^ k)) =
        ⟨m₂.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using m₂.2)⟩ := ih (funext fun w ↦ by
      simpa [binaryIndexBits_apply, pow_succ', Nat.div_div_eq_div_mul] using congrFun h w.succ)
    ext; rw [← Nat.div_add_mod m₁.1 2, ← Nat.div_add_mod m₂.1 2, (Fin.mk.injEq ..).mp hdiv, hmod]
/-- Canonical equivalence between `Fin (2 ^ k)` and `k`-bit vectors `Fin k → ZMod 2`. -/
noncomputable def binaryIndexEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
  Equiv.ofBijective (binaryIndexBits k (2 ^ k)) (binaryIndexBits_bijective k)
theorem binaryIndexEquiv_def (k : ℕ) : binaryIndexEquiv k =
    Equiv.ofBijective (binaryIndexBits k (2 ^ k)) (binaryIndexBits_bijective k) := by rfl
@[simp] theorem binaryIndexEquiv_apply (k : ℕ) (m : Fin (2 ^ k)) (v : Fin k) :
    binaryIndexEquiv k m v = binaryIndexBits k (2 ^ k) m v := by rfl
/-- The 4-pattern index-bit table `twoIndexBits : Fin 4 → Fin 2 → ZMod 2` is bijective. -/
theorem twoIndexBits_bijective : Function.Bijective twoIndexBits := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, by simp⟩
  fin_cases a <;> fin_cases b <;> revert hab <;> decide

/-- The pattern count `cb.patternCount` of any `SubblockCodebook` equals `2 ^ L₁`. -/
theorem SubblockCodebook.patternCount_eq {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂) :
    cb.patternCount = 2 ^ L₁ := by simpa using Fintype.card_of_bijective cb.indexBit_bijective
/-- The data symbol count `cb.dataCount` of any `SubblockCodebook` equals `2 ^ L₂`. -/
theorem SubblockCodebook.dataCount_eq {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂) :
    cb.dataCount = 2 ^ L₂ := by simpa using Fintype.card_of_bijective cb.dataBit_bijective
/-- Every `SubblockCodebook` has at least one activation pattern (`0 < cb.patternCount`). -/
theorem SubblockCodebook.patternCount_pos {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂) :
    0 < cb.patternCount := by rw [cb.patternCount_eq]; positivity
/-- Every `SubblockCodebook` has at least one data combination (`0 < cb.dataCount`). -/
theorem SubblockCodebook.dataCount_pos {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂) :
    0 < cb.dataCount := by rw [cb.dataCount_eq]; positivity
private theorem card_filter_bijective_eval {α : Type*} [Fintype α] {L : ℕ}
    (f : α → Fin L → ZMod 2) (hf : Function.Bijective f) (l : Fin L) (b : ZMod 2) :
    (Finset.univ.filter fun a ↦ f a l = b).card = 2 ^ (L - 1) := by
  classical
  let e₁ : {a : α // f a l = b} ≃ {g : Fin L → ZMod 2 // g l = b} :=
    Equiv.subtypeEquiv (Equiv.ofBijective f hf) fun _ ↦ Iff.rfl
  let e₂ : {g : Fin L → ZMod 2 // g l = b} ≃ ({j : Fin L // j ≠ l} → ZMod 2) :=
    { toFun := fun g j ↦ g.1 j.1
      invFun := fun h ↦ ⟨fun j ↦ if hj : j = l then b else h ⟨j, hj⟩, dite_eq_left rfl⟩
      left_inv := fun g ↦ Subtype.ext (funext fun j ↦ by by_cases hj : j = l <;> simp [hj, g.2])
      right_inv := fun h ↦ funext fun j ↦ dite_eq_right j.2 }
  rw [← Fintype.card_subtype, Fintype.card_congr (e₁.trans e₂), Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl (fun j : Fin L ↦ j = l), Fintype.card_fin, Fintype.card_unique]
/-- Each index-bit partition `cb.indexPatternClass l b` has cardinality `2 ^ (L₁ - 1)`. -/
theorem SubblockCodebook.card_indexPatternClass {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (l : Fin L₁) (b : ZMod 2) : (cb.indexPatternClass l b).card = 2 ^ (L₁ - 1) := by
  rw [SubblockCodebook.indexPatternClass_def]
  exact card_filter_bijective_eval cb.indexBit cb.indexBit_bijective l b
/-- Every index-bit partition `cb.indexPatternClass l b` is nonempty. -/
theorem SubblockCodebook.indexPatternClass_nonempty {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (l : Fin L₁) (b : ZMod 2) : (cb.indexPatternClass l b).Nonempty :=
  Finset.card_pos.mp (by rw [cb.card_indexPatternClass l b]; positivity)
/-- Each data-bit partition `cb.dataSymbolClass v b` has cardinality `2 ^ (L₂ - 1)`. -/
theorem SubblockCodebook.card_dataSymbolClass {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (v : Fin L₂) (b : ZMod 2) : (cb.dataSymbolClass v b).card = 2 ^ (L₂ - 1) := by
  rw [SubblockCodebook.dataSymbolClass_def]
  exact card_filter_bijective_eval cb.dataBit cb.dataBit_bijective v b
/-- Every data-bit partition `cb.dataSymbolClass v b` is nonempty. -/
theorem SubblockCodebook.dataSymbolClass_nonempty {K L₁ L₂ : ℕ} (cb : SubblockCodebook K L₁ L₂)
    (v : Fin L₂) (b : ZMod 2) : (cb.dataSymbolClass v b).Nonempty :=
  Finset.card_pos.mp (by rw [cb.card_dataSymbolClass v b]; positivity)
/-- Under a guard-last-subcarrier codebook, every subblock vanishes at subcarrier `K - 1`. -/
theorem SubblockCodebook.guard_subblockVector_eq_zero {K L₁ L₂ : ℕ} (hK : 0 < K)
    (cb : SubblockCodebook K L₁ L₂)
    (hguard : ∀ u, HasGuardLastSubcarrier hK (cb.activationPattern u))
    (u : Fin cb.patternCount) (d : Fin cb.dataCount) :
    cb.subblockVector u d ⟨K - 1, Nat.sub_lt hK one_pos⟩ = 0 :=
  cb.inactive_eq_zero u d _ ((hasGuardLastSubcarrier_def hK _).mp (hguard u))

/-! ### Isometric subcarrier activation matrices and subblock symbol mapping -/

/-- Strictly increasing enumeration `Fin K_A ↪o Fin K` of the active subcarriers of `I`. -/
def activationOrderEmb {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) : Fin K_A ↪o Fin K :=
  (activeSubcarriers I).orderEmbOfFin hI
theorem activationOrderEmb_def {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) :
    activationOrderEmb I hI = (activeSubcarriers I).orderEmbOfFin hI := by rfl
/-- Every index selected by `activationOrderEmb` belongs to `activeSubcarriers I`. -/
theorem activationOrderEmb_mem_activeSubcarriers {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) (ϱ : Fin K_A) :
    activationOrderEmb I hI ϱ ∈ activeSubcarriers I := Finset.orderEmbOfFin_mem _ hI ϱ
/-- The pattern `I` takes the value `1` at every active slot `activationOrderEmb I hI ϱ`. -/
theorem active_activationOrderEmb {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) (ϱ : Fin K_A) : I (activationOrderEmb I hI ϱ) = 1 :=
  mem_activeSubcarriers.mp (activationOrderEmb_mem_activeSubcarriers I hI ϱ)
/-- The range of `activationOrderEmb I hI` equals `(activeSubcarriers I : Set (Fin K))`. -/
theorem range_activationOrderEmb {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) : Set.range (activationOrderEmb I hI) =
    (activeSubcarriers I : Set (Fin K)) := Finset.range_orderEmbOfFin _ hI

/-- `K × K_A` subcarrier activation matrix selecting active columns of the `K × K` identity. -/
noncomputable def activationMatrix {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) : Matrix (Fin K) (Fin K_A) ℂ :=
  (1 : Matrix (Fin K) (Fin K) ℂ).submatrix id (activationOrderEmb I hI)
theorem activationMatrix_def {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) : activationMatrix I hI =
      (1 : Matrix (Fin K) (Fin K) ℂ).submatrix id (activationOrderEmb I hI) := by rfl
@[simp] theorem activationMatrix_apply {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) (ρ : Fin K) (ϱ : Fin K_A) :
    activationMatrix I hI ρ ϱ = if ρ = activationOrderEmb I hI ϱ then 1 else 0 := by
  simp [activationMatrix, Matrix.one_apply]

/-- Subblock symbol mapper placing `K_A` data symbols onto active subcarriers of `I`. -/
noncomputable def subblockMap {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) (P : Fin K_A → ℂ) : Fin K → ℂ :=
  (activationMatrix I hI).mulVec P
theorem subblockMap_def {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) (P : Fin K_A → ℂ) :
    subblockMap I hI P = (activationMatrix I hI).mulVec P := by rfl
@[simp] theorem conjTranspose_mul_activationMatrix {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) :
    (activationMatrix I hI).conjTranspose * activationMatrix I hI = 1 := by
  ext ϱ₁ ϱ₂
  simp [Matrix.mul_apply, Matrix.one_apply, (activationOrderEmb I hI).injective.eq_iff, eq_comm]
@[simp] theorem subblockMap_apply_active {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) (P : Fin K_A → ℂ) (ϱ : Fin K_A) :
    subblockMap I hI P (activationOrderEmb I hI ϱ) = P ϱ := by
  simp [subblockMap, Matrix.mulVec, dotProduct, (activationOrderEmb I hI).injective.eq_iff]
/-- Evaluating `subblockMap I hI P` at any inactive subcarrier (`I ρ = 0`) returns `0`. -/
theorem subblockMap_apply_inactive {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) (P : Fin K_A → ℂ) {ρ : Fin K} (hρ : I ρ = 0) :
    subblockMap I hI P ρ = 0 := by
  rw [subblockMap_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun ϱ _ ↦ ?_
  simp [show ρ ≠ activationOrderEmb I hI ϱ from fun h ↦
    zero_ne_one (hρ ▸ h ▸ active_activationOrderEmb I hI ϱ)]
private theorem activeSubcarriers_eq_map_orderEmb {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) :
    activeSubcarriers I = Finset.univ.map (activationOrderEmb I hI).toEmbedding := by
  ext ρ; rw [← Finset.mem_coe, ← range_activationOrderEmb I hI, Finset.mem_map]; simp
/-- Mapping a data vector `P` into a `K`-subcarrier subblock preserves total Euclidean energy. -/
theorem sum_norm_sq_subblockMap {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) (P : Fin K_A → ℂ) :
    (∑ ρ : Fin K, ‖subblockMap I hI P ρ‖ ^ 2) = ∑ ϱ : Fin K_A, ‖P ϱ‖ ^ 2 := by
  have hsub : (∑ ρ : Fin K, ‖subblockMap I hI P ρ‖ ^ 2) =
      ∑ ρ ∈ activeSubcarriers I, ‖subblockMap I hI P ρ‖ ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ _) fun ρ _ hnot ↦ by
      rw [mem_activeSubcarriers, zmod_two_eq_one_iff_ne_zero, not_not] at hnot
      simp [subblockMap_apply_inactive I hI P hnot]).symm
  rw [hsub, activeSubcarriers_eq_map_orderEmb I hI, Finset.sum_map]; simp
/-- A mapped subblock has at most `K_A` nonzero subcarriers. -/
theorem hammingNorm_subblockMap_le {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) (P : Fin K_A → ℂ) :
    hammingNorm (subblockMap I hI P) ≤ K_A := by
  rw [hammingNorm]
  refine (Finset.card_le_card fun ρ hρ ↦ ?_).trans_eq hI
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_activeSubcarriers,
    zmod_two_eq_one_iff_ne_zero] at hρ ⊢
  exact fun h0 ↦ hρ (subblockMap_apply_inactive I hI P h0)
/-- When every payload symbol `P ϱ` is nonzero, `subblockMap I hI P` has Hamming weight `K_A`. -/
theorem hammingNorm_subblockMap_eq {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) {P : Fin K_A → ℂ} (hP : ∀ ϱ, P ϱ ≠ 0) :
    hammingNorm (subblockMap I hI P) = K_A := by
  rw [hammingNorm]; refine (congrArg Finset.card ?_).trans hI
  ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_activeSubcarriers]
  refine ⟨fun hne ↦ (zmod_two_eq_one_iff_ne_zero _).mpr fun h0 ↦
    hne (subblockMap_apply_inactive I hI P h0), fun h1 ↦ ?_⟩
  rcases (range_activationOrderEmb I hI).symm ▸ (by simpa using h1 :
    ρ ∈ (activeSubcarriers I : Set (Fin K))) with ⟨ϱ, rfl⟩
  simpa using hP ϱ
/-- For a fixed activation pattern `I`, the symbol mapper `subblockMap I hI` is injective. -/
theorem subblockMap_injective_right {K K_A : ℕ} (I : Fin K → ZMod 2)
    (hI : (activeSubcarriers I).card = K_A) : Function.Injective (subblockMap I hI) :=
  fun _ _ h ↦ funext fun ϱ ↦ by simpa using congrFun h (activationOrderEmb I hI ϱ)

/-- The example activation pattern `![1, 0, 1, 0]` activates `2` subcarriers. -/
theorem card_activeSubcarriers_1010 :
    (activeSubcarriers (![1, 0, 1, 0] : Fin 4 → ZMod 2)).card = 2 := by
  rw [activeSubcarriers_def]; decide
/-- Worked 4-subcarrier subblock example: `I = ![1, 0, 1, 0]` maps `![ζ₁, ζ₂]` to
`![ζ₁, 0, ζ₂, 0]`. -/
theorem tx_message_example (ζ₁ ζ₂ : ℂ) :
    activationMatrix (![1, 0, 1, 0] : Fin 4 → ZMod 2) card_activeSubcarriers_1010 =
      Matrix.of ![![1, 0], ![0, 0], ![0, 1], ![0, 0]] ∧
    subblockMap (![1, 0, 1, 0] : Fin 4 → ZMod 2) card_activeSubcarriers_1010 ![ζ₁, ζ₂] =
      ![ζ₁, 0, ζ₂, 0] := by
  set e := activationOrderEmb (![1, 0, 1, 0] : Fin 4 → ZMod 2) card_activeSubcarriers_1010
  have h0 := active_activationOrderEmb _ card_activeSubcarriers_1010 0
  have h1 := active_activationOrderEmb _ card_activeSubcarriers_1010 1
  have hlt : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  have hpair : e 0 = 0 ∧ e 1 = 2 := by
    generalize e 0 = a, e 1 = b at h0 h1 hlt ⊢; fin_cases a <;> fin_cases b <;> simp_all
  have hmat : activationMatrix (![1, 0, 1, 0] : Fin 4 → ZMod 2) card_activeSubcarriers_1010 =
      Matrix.of ![![1, 0], ![0, 0], ![0, 1], ![0, 0]] := by
    ext ρ ϱ; rw [activationMatrix_apply]; fin_cases ρ <;> fin_cases ϱ <;> simp [e, hpair]
  refine ⟨hmat, ?_⟩
  rw [subblockMap_def, hmat]; ext ρ
  fin_cases ρ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Signal constellations, power scaling, and subblock concatenation -/

/-- Minimum squared Euclidean distance of any `M`-ary constellation (`M > 1`) is positive. -/
theorem Constellation.minSqDist_pos {M : ℕ} (hM : 1 < M) (Υ : Constellation M) :
    0 < Υ.minSqDist hM := by
  rw [Constellation.minSqDist_def, Finset.lt_inf'_iff]
  exact fun p hp ↦ pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
    (Constellation.mem_distinctPairs.mp hp) (Υ.injective h))) 2
/-- Every pair of distinct symbols has squared Euclidean distance at least `Υ.minSqDist hM`. -/
theorem Constellation.minSqDist_le_norm_sub_sq {M : ℕ} (hM : 1 < M) (Υ : Constellation M)
    {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) : Υ.minSqDist hM ≤ ‖Υ m₁ - Υ m₂‖ ^ 2 := by
  rw [Constellation.minSqDist_def]
  exact Finset.inf'_le (fun p : Fin M × Fin M ↦ ‖Υ p.1 - Υ p.2‖ ^ 2)
    ((Constellation.mem_distinctPairs (p := (m₁, m₂))).mpr hne)

/-- Nonzero real amplitude scaling of an `M`-ary constellation. -/
noncomputable def scaleConstellation {M : ℕ} (c : ℝ) (hc : c ≠ 0)
    (Υ : Constellation M) : Constellation M :=
  ⟨⟨fun m ↦ (c : ℂ) * Υ m, fun _ _ h ↦
    Υ.injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc) h)⟩⟩
theorem scaleConstellation_def {M : ℕ} (c : ℝ) (hc : c ≠ 0) (Υ : Constellation M) :
    scaleConstellation c hc Υ = ⟨⟨fun m ↦ (c : ℂ) * Υ m, fun _ _ h ↦
      Υ.injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc) h)⟩⟩ := by rfl
@[simp] theorem scaleConstellation_apply {M : ℕ} (c : ℝ) (hc : c ≠ 0)
    (Υ : Constellation M) (m : Fin M) : scaleConstellation c hc Υ m = (c : ℂ) * Υ m := by rfl
/-- Scaling a constellation by `c` scales its average symbol energy by `c ^ 2`. -/
theorem avgEnergy_scaleConstellation {M : ℕ} (c : ℝ) (hc : c ≠ 0) (Υ : Constellation M) :
    (scaleConstellation c hc Υ).avgEnergy = c ^ 2 * Υ.avgEnergy := by
  simp only [Constellation.avgEnergy_def, scaleConstellation_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum, mul_div_assoc]
/-- Nonzero real scaling preserves `IsZeroMean`. -/
theorem isZeroMean_scaleConstellation {M : ℕ} (c : ℝ) (hc : c ≠ 0) {Υ : Constellation M}
    (hΥ : Υ.IsZeroMean) : (scaleConstellation c hc Υ).IsZeroMean := by
  rw [Constellation.isZeroMean_iff] at hΥ ⊢; simp [← Finset.mul_sum, hΥ]
/-- Nonzero real scaling preserves `HasNoZeroSymbol`. -/
theorem hasNoZeroSymbol_scaleConstellation {M : ℕ} (c : ℝ) (hc : c ≠ 0) {Υ : Constellation M}
    (hΥ : Υ.HasNoZeroSymbol) : (scaleConstellation c hc Υ).HasNoZeroSymbol := by
  rw [Constellation.hasNoZeroSymbol_iff] at hΥ ⊢; intro m; simpa [hc] using hΥ m
/-- Scaling a constellation by `c ≠ 0` scales its minimum squared distance by `c ^ 2`. -/
theorem minSqDist_scaleConstellation {M : ℕ} (hM : 1 < M) (c : ℝ) (hc : c ≠ 0)
    (Υ : Constellation M) :
    (scaleConstellation c hc Υ).minSqDist hM = c ^ 2 * Υ.minSqDist hM := by
  apply le_antisymm
  · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_mem_eq_inf'
      (Constellation.distinctPairs_nonempty hM) (fun p : Fin M × Fin M ↦ ‖Υ p.1 - Υ p.2‖ ^ 2)
    have hle := Constellation.minSqDist_le_norm_sub_sq hM (scaleConstellation c hc Υ)
      (Constellation.mem_distinctPairs.mp hp₀)
    rw [scaleConstellation_apply, scaleConstellation_apply, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← hmin,
      ← Constellation.minSqDist_def] at hle
    exact hle
  · rw [Constellation.minSqDist_def hM (scaleConstellation c hc Υ)]
    refine Finset.le_inf' _ _ fun p hp ↦ ?_
    calc c ^ 2 * Υ.minSqDist hM ≤ c ^ 2 * ‖Υ p.1 - Υ p.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Constellation.minSqDist_le_norm_sub_sq hM Υ
            (Constellation.mem_distinctPairs.mp hp)) (sq_nonneg c)
      _ = ‖scaleConstellation c hc Υ p.1 - scaleConstellation c hc Υ p.2‖ ^ 2 := by
          simp [← mul_sub, mul_pow]

/-- Power-normalized constellation scaled by `√(K / K_A)` for unit average transmit power. -/
noncomputable def powerScaledConstellation {M : ℕ} (K K_A : ℕ) (hK : 0 < K) (hKA : 0 < K_A)
    (Υ : Constellation M) : Constellation M :=
  scaleConstellation (Real.sqrt ((K : ℝ) / (K_A : ℝ))) (Real.sqrt_ne_zero'.mpr (by positivity)) Υ
theorem powerScaledConstellation_def {M : ℕ} (K K_A : ℕ) (hK : 0 < K) (hKA : 0 < K_A)
    (Υ : Constellation M) : powerScaledConstellation K K_A hK hKA Υ =
      scaleConstellation (Real.sqrt ((K : ℝ) / (K_A : ℝ)))
        (Real.sqrt_ne_zero'.mpr (by positivity)) Υ := by rfl
@[simp] theorem powerScaledConstellation_apply {M : ℕ} (K K_A : ℕ) (hK : 0 < K) (hKA : 0 < K_A)
    (Υ : Constellation M) (m : Fin M) : powerScaledConstellation K K_A hK hKA Υ m =
      (Real.sqrt ((K : ℝ) / (K_A : ℝ)) : ℂ) * Υ m := by rfl
/-- Average symbol energy of `powerScaledConstellation` is `(K / K_A) * Υ.avgEnergy`. -/
theorem avgEnergy_powerScaledConstellation {M : ℕ} (K K_A : ℕ) (hK : 0 < K) (hKA : 0 < K_A)
    (Υ : Constellation M) :
    (powerScaledConstellation K K_A hK hKA Υ).avgEnergy = ((K : ℝ) / (K_A : ℝ)) * Υ.avgEnergy := by
  rw [powerScaledConstellation_def, avgEnergy_scaleConstellation, Real.sq_sqrt (by positivity)]
/-- Power scaling by `√(K / K_A)` preserves `IsZeroMean`. -/
theorem isZeroMean_powerScaledConstellation {M : ℕ} (K K_A : ℕ) (hK : 0 < K) (hKA : 0 < K_A)
    {Υ : Constellation M} (hΥ : Υ.IsZeroMean) :
    (powerScaledConstellation K K_A hK hKA Υ).IsZeroMean :=
  isZeroMean_scaleConstellation _ _ hΥ
/-- Power scaling by `√(K / K_A)` preserves `HasNoZeroSymbol`. -/
theorem hasNoZeroSymbol_powerScaledConstellation {M : ℕ} (K K_A : ℕ) (hK : 0 < K) (hKA : 0 < K_A)
    {Υ : Constellation M} (hΥ : Υ.HasNoZeroSymbol) :
    (powerScaledConstellation K K_A hK hKA Υ).HasNoZeroSymbol :=
  hasNoZeroSymbol_scaleConstellation _ _ hΥ
/-- Power scaling by `√(K / K_A)` multiplies minimum squared distance by `K / K_A`. -/
theorem minSqDist_powerScaledConstellation {M : ℕ} (hM : 1 < M) (K K_A : ℕ)
    (hK : 0 < K) (hKA : 0 < K_A) (Υ : Constellation M) :
    (powerScaledConstellation K K_A hK hKA Υ).minSqDist hM =
      ((K : ℝ) / (K_A : ℝ)) * Υ.minSqDist hM := by
  rw [powerScaledConstellation_def, minSqDist_scaleConstellation, Real.sq_sqrt (by positivity)]

/-- Expectation of a single coordinate projection over uniform `ι → α`. -/
theorem avg_pi_eval {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (hα : 0 < Fintype.card α) (i : ι) (f : α → ℝ) :
    (∑ p : ι → α, f (p i)) / (Fintype.card α : ℝ) ^ Fintype.card ι =
      (∑ a : α, f a) / (Fintype.card α : ℝ) := by
  let e : (ι → α) ≃ α × ({j : ι // j ≠ i} → α) := Equiv.piSplitAt i (fun _ ↦ α)
  have hcard : (Fintype.card α : ℝ) ^ Fintype.card ι =
      (Fintype.card α : ℝ) * (Fintype.card ({j : ι // j ≠ i} → α) : ℝ) := by
    exact_mod_cast (by rw [← Fintype.card_fun, Fintype.card_congr e, Fintype.card_prod])
  have hsum : (∑ p : ι → α, f (p i)) =
      (∑ a : α, f a) * (Fintype.card ({j : ι // j ≠ i} → α) : ℝ) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp [e, Equiv.piSplitAt, mul_comm, ← Finset.sum_mul]
  rw [hsum, hcard, mul_div_mul_right _ _ (by rw [Fintype.card_fun]; positivity)]

/-- Under uniform `M`-ary payload selection from `powerScaledConstellation` with unit-energy `Υ`,
the expected squared norm of a mapped `K`-subcarrier subblock equals `K`. -/
theorem expected_subblock_energy_eq {K K_A M : ℕ} (hK : 0 < K) (hKA : 0 < K_A) (hM : 0 < M)
    (I : Fin K → ZMod 2) (hI : (activeSubcarriers I).card = K_A)
    {Υ : Constellation M} (hΥ : Υ.IsUnitEnergy) :
    (∑ P : Fin K_A → Fin M, ∑ ρ : Fin K,
      ‖subblockMap I hI (fun ϱ ↦ powerScaledConstellation K K_A hK hKA Υ (P ϱ)) ρ‖ ^ 2) /
      (M : ℝ) ^ K_A = (K : ℝ) := by
  simp_rw [sum_norm_sq_subblockMap]; rw [Finset.sum_comm, Finset.sum_div]
  have hterm : ∀ ϱ : Fin K_A,
      (∑ P : Fin K_A → Fin M, ‖powerScaledConstellation K K_A hK hKA Υ (P ϱ)‖ ^ 2) /
        (M : ℝ) ^ K_A = (K : ℝ) / (K_A : ℝ) := fun ϱ ↦ by
    have h := avg_pi_eval (ι := Fin K_A) (α := Fin M) (by simpa using hM) ϱ
      (fun m ↦ ‖powerScaledConstellation K K_A hK hKA Υ m‖ ^ 2)
    simp only [Fintype.card_fin] at h
    rw [h, ← Constellation.avgEnergy_def, avgEnergy_powerScaledConstellation,
      (Constellation.isUnitEnergy_iff Υ).mp hΥ, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hKA.ne')

/-- Concatenation of `G` subblocks of length `K` into an `N = G * K` subcarrier block. -/
def concatSubblocks {G K : ℕ} (S : Fin G → Fin K → ℂ) : Fin (G * K) → ℂ :=
  fun k ↦ S ((subblockIndexEquiv G K).symm k).1 ((subblockIndexEquiv G K).symm k).2
/-- Partitioning of an `N = G * K` subcarrier vector into `G` subblocks of length `K`. -/
def splitSubblocks {G K : ℕ} (s : Fin (G * K) → ℂ) : Fin G → Fin K → ℂ :=
  fun g ρ ↦ s (subblockIndex G K g ρ)
theorem concatSubblocks_def {G K : ℕ} (S : Fin G → Fin K → ℂ) : concatSubblocks S =
    fun k ↦ S ((subblockIndexEquiv G K).symm k).1 ((subblockIndexEquiv G K).symm k).2 := by rfl
theorem splitSubblocks_def {G K : ℕ} (s : Fin (G * K) → ℂ) :
    splitSubblocks s = fun g ρ ↦ s (subblockIndex G K g ρ) := by rfl
@[simp] theorem concatSubblocks_subblockIndex {G K : ℕ} (S : Fin G → Fin K → ℂ) (g : Fin G)
    (ρ : Fin K) : concatSubblocks S (subblockIndex G K g ρ) = S g ρ := by simp [concatSubblocks]
@[simp] theorem splitSubblocks_apply {G K : ℕ} (s : Fin (G * K) → ℂ) (g : Fin G) (ρ : Fin K) :
    splitSubblocks s g ρ = s (subblockIndex G K g ρ) := by rfl
@[simp] theorem splitSubblocks_concatSubblocks {G K : ℕ} (S : Fin G → Fin K → ℂ) :
    splitSubblocks (concatSubblocks S) = S := by ext g ρ; simp
@[simp] theorem concatSubblocks_splitSubblocks {G K : ℕ} (s : Fin (G * K) → ℂ) :
    concatSubblocks (splitSubblocks s) = s := by
  ext k; simp [concatSubblocks_def, ← subblockIndexEquiv_apply]
/-- Total squared norm of `concatSubblocks S` is the sum of the subblock squared norms. -/
theorem sum_norm_sq_concatSubblocks {G K : ℕ} (S : Fin G → Fin K → ℂ) :
    (∑ k : Fin (G * K), ‖concatSubblocks S k‖ ^ 2) = ∑ g : Fin G, ∑ ρ : Fin K, ‖S g ρ‖ ^ 2 := by
  rw [← (subblockIndexEquiv G K).sum_comp]; simp [Fintype.sum_prod_type]
/-- Total active subcarrier count of `concatSubblocks S` equals the sum of per-subblock counts. -/
theorem hammingNorm_concatSubblocks {G K : ℕ} (S : Fin G → Fin K → ℂ) :
    hammingNorm (concatSubblocks S) = ∑ g : Fin G, hammingNorm (S g) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [← (subblockIndexEquiv G K).sum_comp]; simp [Fintype.sum_prod_type]

end Papers.arxiv_2204_08213
