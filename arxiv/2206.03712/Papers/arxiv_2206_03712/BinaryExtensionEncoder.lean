module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shin Nishio, Nicolò Lo Piparo, Michael
   Hanks, William John Munro, Kae Nemoto, "Resource Reduction in Multiplexed High-Dimensional
   Quantum Reed-Solomon Codes", arXiv:2206.03712 (v1), https://arxiv.org/abs/2206.03712, DOI:
   https://doi.org/10.1103/PhysRevA.107.032620. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.QuantumReedSolomon
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates
public import Papers.arxiv_2206_03712.GF2mPuncturedQRS

import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Appendix B: Binary-Extension GF(2^m) Multipliers and GF(4) CSS Encoder

Formalizes Appendix B's characteristic-2 Galois-field controlled-multiplier circuits
(`gf2MulCircuit`), the worked `[3, 2, 2]_4` / `[[3, 1, 2]]_4` code over `GF(4) = GaloisField 2 2`
(including the Eq. B2–B4 coefficient bridge `gf4GenPoly_coeff_eq_parityCheckMatrix`), the Figure 9
4-ququart uncomputation erratum, and the repaired 3- and 4-ququart unitary encoders with full
dual-code `X`-stabilizer invariance (`gf4EncodedState_xStab_of_mem_dual`,
`gf4Fig9RepairedState_xStab_of_mem_dual`) from Nishio, Lo Piparo, Hanks, Munro, and Nemoto,
*Resource Reduction in Multiplexed High-Dimensional Quantum Reed-Solomon Codes*
(`arXiv:2206.03712v1`, Phys. Rev. A 107, 032620). Section 4's general punctured `GF(2^m)` CSS
Reed–Solomon family and Quantum Singleton erratum live in the re-exported sibling leaf
`Papers.arxiv_2206_03712.GF2mPuncturedQRS`.

## Main declarations

* `GF(2^k)` controlled-multiplier circuits (`Papers.arxiv_2206_03712`): `gf2Src`, `gf2Dst`,
  `gf2SumEquiv`, `gf2Bits`, `gf2PairInit`, `gf2PairSumBits`, `gf2MulRow`, `gf2MulCircuit`,
  `gf2MulCircuit_countCX`, `gf2MulCircuit_countCX_one`, `gf2MulCircuit_countCX_pow_asc`,
  `gf2MulCircuit_countCX_pow_desc`, `gf2MulCircuit_countToffoli_zero`,
  `gf2MulCircuit_countMCX_zero`, `gf2MulCircuit_ket`.
* `GF(4)` classical `[3, 2, 2]_4` and CSS `[[3, 1, 2]]_4` code (`Papers.arxiv_2206_03712`):
  `exists_primitive_gf4`, `gf4Alpha`, `gf4Alpha_spec`, `gf4GenPoly`, `gf4GenPoly_eq`,
  `gf4GenMatrix`, `gf4ParityCheckMatrix`, `gf4GenPoly_coeff_eq_parityCheckMatrix`,
  `gf4_css_orthogonality`, `gf4LinearCode`, `gf4_css_code_parameters`, `linearIndependent_gf4Pair`,
  `gf4Basis`, `gf4_c1_countCX`, `gf4_ca_countCX`, `gf4_ca2_countCX`, `gf4_c1_ket`, `gf4_ca_ket`,
  `gf4_ca2_ket`.
* Genuine 4-ququart Figure 9 circuit, uncomputation erratum, and 3- / 4-ququart repaired encoders
  (`Papers.arxiv_2206_03712`): `controlledMulUpdate`, `controlledMulEquiv`,
  `controlledMulUnitary`, `gf4WireDFT`, `gf4Wire2DFT`, `gf4Wire3DFT`, `gf4Fig9Map`,
  `gf4Fig9Unitary`, `gf4Fig9State`, `gf4Fig9Unitary_ket`, `gf4XStab4Op`,
  `erratum_appB_fig9_uncomputation`, `gf4Fig9RepairedUnitary`, `gf4Fig9RepairedState`,
  `gf4Fig9RepairedUnitary_ket`, `gf4Fig9RepairedState_xStab`,
  `gf4Fig9RepairedState_xStab_of_mem_dual`, `gf4EncoderMap`, `gf4EncoderMap_eq_span`,
  `gf4EncoderMap_mem_gf4LinearCode`, `gf4EncoderMap_parityCheck`, `gf4EncoderUnitary`,
  `gf4EncodedState`, `gf4EncoderUnitary_ket`, `gf4EncodedState_inner_self`,
  `gf4EncodedState_inner_ne`, `gf4XStab3Op`, `gf4EncodedState_xStab`,
  `gf4EncodedState_xStab_of_mem_dual`.
* Re-exported from `Papers.arxiv_2206_03712.GF2mPuncturedQRS`: Section 4's punctured `GF(2^m)`
  CSS Reed–Solomon family, unit-rate family, and CSS Quantum Singleton erratum.

## Source correspondence

* Appendix B (, `main.tex`, line 257, Eqs. B1–B7, Figures 9–10); Section 4 (`main.tex`,
  line 194) via `Papers.arxiv_2206_03712.GF2mPuncturedQRS`.

## Formalization Notes

* **Figure 9 (`img/3_1_3_4_code.pdf`, Appendix B, )**: Figure 9 draws a
  4-ququart circuit (`Cα(0 → 2)`, `DFT(3)`, `Cα²(1 → 2)`, `Cα(3 → 0)`, `Cα²(3 → 1)`, `C1(3 → 2)`)
  for the 3-ququart `[[3, 1, D ≥ 2]]_4` CSS code, mapping `|![a, 0, 0, 0]⟩` to
  `(1 / 2) • ∑ b, |![a + α * b, α ^ 2 * b, α * a + b, b]⟩`. Although the first three wires lie in
  `gf4LinearCode α = ker H`, the fourth ancilla wire remains entangled in `|b⟩` rather than
  returning to `|0⟩`, so the 3-ququart CSS `X`-stabilizer shift `(α, α ^ 2, 1)` on wires
  `(0, 1, 2)` maps `gf4Fig9State α a` to an orthogonal state (`inner = 0 ≠ 1`,
  `erratum_appB_fig9_uncomputation`). Appending `Cα(1 → 3)` (`gf4Fig9RepairedUnitary`) uncomputes
  wire 3 to `|0⟩`, while `gf4EncoderUnitary` (`DFT(2)`, `Cα(2 → 0)`, `Cα²(2 → 1)`, `Cα(0 → 2)`,
  `C1(1 → 2)`) prepares the pure 3-ququart CSS codewords `gf4EncodedState α a` directly on 3 wires.
-/

namespace Papers.arxiv_2206_03712

open Polynomial TauCeti
open scoped BigOperators InnerProductSpace Matrix

/-! ### Section 1: General `GF(2^k)` Controlled-Multiplier Circuits -/

@[expose] public section GF2mDefs

/-- Source qubit index `p` (`0 ≤ p < k`) in the `2 * k`-qubit register. -/
def gf2Src (k : ℕ) (p : Fin k) : Fin (2 * k) := ⟨p.1, by omega⟩
/-- Target qubit index `k + q` (`0 ≤ q < k`) in the `2 * k`-qubit register. -/
def gf2Dst (k : ℕ) (q : Fin k) : Fin (2 * k) := ⟨k + q.1, by omega⟩

/-- Canonical equivalence `(Fin k ⊕ Fin k) ≃ Fin (2 * k)`. -/
def gf2SumEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun := Sum.elim (gf2Src k) (gf2Dst k)
  invFun i := if h : i.1 < k then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - k, by omega⟩
  left_inv x := by
    rcases x with p | q
    · simp [gf2Src, p.isLt]
    · simp [gf2Dst, show ¬ (k + q.1 < k) by omega]
  right_inv i := by
    by_cases h : i.1 < k
    · simp [h, gf2Src]
    · simp only [h, ↓reduceDIte, Sum.elim_inr, gf2Dst]; ext; simp; omega

/-- Evaluation of `gf2SumEquiv k` on `Sum.inl p`. -/
@[simp, grind =]
theorem gf2SumEquiv_inl (k : ℕ) (p : Fin k) : gf2SumEquiv k (Sum.inl p) = gf2Src k p := rfl
/-- Evaluation of `gf2SumEquiv k` on `Sum.inr q`. -/
@[simp, grind =]
theorem gf2SumEquiv_inr (k : ℕ) (q : Fin k) : gf2SumEquiv k (Sum.inr q) = gf2Dst k q := rfl

/-- Length-`k` Boolean coordinate vector of `x : GaloisField 2 k` with respect to `b`. -/
noncomputable def gf2Bits {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (x : GaloisField 2 k) (j : Fin k) : Bool := decide ((b.repr x) j ≠ 0)
/-- Defining equation for `gf2Bits`. -/
theorem gf2Bits_def {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (x : GaloisField 2 k) (j : Fin k) : gf2Bits b x j = decide ((b.repr x) j ≠ 0) := rfl

/-- Initial `2 * k`-qubit computational basis bitstring encoding `(x, y)` with respect to `b`. -/
noncomputable def gf2PairInit {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (x y : GaloisField 2 k) (i : Fin (2 * k)) : Bool :=
  if h : i.1 < k then gf2Bits b x ⟨i.1, h⟩ else gf2Bits b y ⟨i.1 - k, by omega⟩
/-- Defining equation for `gf2PairInit`. -/
theorem gf2PairInit_def {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (x y : GaloisField 2 k) (i : Fin (2 * k)) : gf2PairInit b x y i =
      if h : i.1 < k then gf2Bits b x ⟨i.1, h⟩ else gf2Bits b y ⟨i.1 - k, by omega⟩ := rfl
/-- Evaluation of `gf2PairInit b x y` on source qubit `gf2Src k p`. -/
@[simp, grind =]
theorem gf2PairInit_src {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (x y : GaloisField 2 k) (p : Fin k) :
    gf2PairInit b x y (gf2Src k p) = gf2Bits b x p := by simp [gf2PairInit_def, gf2Src, p.isLt]
/-- Evaluation of `gf2PairInit b x y` on target qubit `gf2Dst k q`. -/
@[simp, grind =]
theorem gf2PairInit_dst {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (x y : GaloisField 2 k) (q : Fin k) : gf2PairInit b x y (gf2Dst k q) = gf2Bits b y q := by
  simp [gf2PairInit_def, gf2Dst, show ¬ (k + q.1 < k) by omega]

/-- Sum-indexed bitstring `(Fin k ⊕ Fin k) → Bool` encoding `(x, y)`. -/
noncomputable def gf2PairSumBits {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (x y : GaloisField 2 k) : Fin k ⊕ Fin k → Bool := Sum.elim (gf2Bits b x) (gf2Bits b y)
/-- Compatibility of `gf2PairInit` and `gf2PairSumBits` under `gf2SumEquiv`. -/
theorem gf2PairInit_comp_gf2SumEquiv {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) (x y : GaloisField 2 k) :
    gf2PairInit b x y ∘ gf2SumEquiv k = gf2PairSumBits b x y := by
  ext s; rcases s with p | q <;> simp [gf2PairSumBits]

/-- Two-qudit controlled-multiplier update `v ↦ v[tgt ↦ v tgt + c * v ctrl]` on `Fin n → F`. -/
def controlledMulUpdate {n : ℕ} {F : Type*} [Ring F] (ctrl tgt : Fin n) (c : F)
    (v : Fin n → F) : Fin n → F := Function.update v tgt (v tgt + c * v ctrl)
/-- Defining equation for `controlledMulUpdate`. -/
theorem controlledMulUpdate_def {n : ℕ} {F : Type*} [Ring F] (ctrl tgt : Fin n) (c : F)
    (v : Fin n → F) :
    controlledMulUpdate ctrl tgt c v = Function.update v tgt (v tgt + c * v ctrl) := rfl

/-- Two-qudit controlled-multiplier permutation on `Fin n → F` (`ctrl ≠ tgt`). -/
def controlledMulEquiv {n : ℕ} {F : Type*} [Ring F] (ctrl tgt : Fin n) (c : F)
    (h : ctrl ≠ tgt) : Equiv.Perm (Fin n → F) where
  toFun := controlledMulUpdate ctrl tgt c
  invFun := controlledMulUpdate ctrl tgt (-c)
  left_inv v := by ext i; by_cases hi : i = tgt <;> simp [controlledMulUpdate_def, hi, h]
  right_inv v := by ext i; by_cases hi : i = tgt <;> simp [controlledMulUpdate_def, hi, h]

/-- Two-qudit controlled-multiplier unitary on `EuclideanSpace ℂ (Fin n → F)`. -/
noncomputable def controlledMulUnitary {n : ℕ} {F : Type*} [Ring F] [Fintype F]
    (ctrl tgt : Fin n) (c : F) (h : ctrl ≠ tgt) :
    EuclideanSpace ℂ (Fin n → F) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → F) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (controlledMulEquiv ctrl tgt c h)

/-- Action of `controlledMulUnitary` on a computational basis ket `EuclideanSpace.single v 1`. -/
@[simp, grind =]
theorem controlledMulUnitary_ket {n : ℕ} {F : Type*} [Ring F] [Fintype F] [DecidableEq F]
    (ctrl tgt : Fin n) (c : F) (h : ctrl ≠ tgt) (v : Fin n → F) :
    controlledMulUnitary ctrl tgt c h (EuclideanSpace.single v (1 : ℂ)) =
      EuclideanSpace.single (controlledMulUpdate ctrl tgt c v) (1 : ℂ) := by
  rw [controlledMulUnitary, EuclideanSpace.piLpCongrLeft_single]; rfl

end GF2mDefs

public section GF2mCircuits

private lemma gf2Src_ne_gf2Dst (k : ℕ) (p q : Fin k) : gf2Src k p ≠ gf2Dst k q := by
  simp [gf2Src, gf2Dst, Fin.ext_iff]; omega

private lemma gf2Dst_inj (k : ℕ) {q₁ q₂ : Fin k} (h : gf2Dst k q₁ = gf2Dst k q₂) : q₁ = q₂ := by
  ext; have hv := congrArg Fin.val h; simp only [gf2Dst] at hv; omega

/-- `CX` gate row controlled by source qubit `p : Fin k` for multiplication by `c`. -/
noncomputable def gf2MulRow {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) (p : Fin k) : List (QuantumInformation.QuantumGateOp (2 * k)) :=
  (List.finRange k).filterMap fun q : Fin k ↦
    if (b.repr (c * b p)) q ≠ 0 then
      some (.cx (gf2Src k p) (gf2Dst k q) (gf2Src_ne_gf2Dst k p q))
    else none

/-- `2 * k`-qubit `CX` circuit implementing `(x, y) ↦ (x, y + c * x)` in `GaloisField 2 k`. -/
noncomputable def gf2MulCircuit {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) : List (QuantumInformation.QuantumGateOp (2 * k)) :=
  (List.finRange k).flatMap (gf2MulRow b c)

private lemma countCX_filterMap {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) (p : Fin k) (qs : List (Fin k)) : QuantumInformation.countCX
      (qs.filterMap fun q : Fin k ↦ if (b.repr (c * b p)) q ≠ 0 then
        some (.cx (gf2Src k p) (gf2Dst k q) (gf2Src_ne_gf2Dst k p q)) else none) =
      (qs.map fun q : Fin k ↦ if (b.repr (c * b p)) q ≠ 0 then 1 else 0).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons]; split_ifs
    · rw [QuantumInformation.countCX_cons_cx, ih]; omega
    · rw [zero_add, ih]

private lemma countToffoli_filterMap {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) (p : Fin k) (qs : List (Fin k)) : QuantumInformation.countToffoli
      (qs.filterMap fun q : Fin k ↦ if (b.repr (c * b p)) q ≠ 0 then
        some (.cx (gf2Src k p) (gf2Dst k q) (gf2Src_ne_gf2Dst k p q)) else none) = 0 := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.filterMap_cons]; split_ifs
    · rw [QuantumInformation.countToffoli_cons_cx, ih]
    · exact ih

private lemma countMCX_filterMap {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) (p : Fin k) (qs : List (Fin k)) : QuantumInformation.countMCX
      (qs.filterMap fun q : Fin k ↦ if (b.repr (c * b p)) q ≠ 0 then
        some (.cx (gf2Src k p) (gf2Dst k q) (gf2Src_ne_gf2Dst k p q)) else none) = 0 := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.filterMap_cons]; split_ifs
    · rw [QuantumInformation.countMCX_cons_cx, ih]
    · exact ih

private lemma sum_map_finRange {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin k → α) :
    ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by rw [Fin.sum_univ_def]

private lemma countCX_gf2MulRow {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) (p : Fin k) :
    QuantumInformation.countCX (gf2MulRow b c p) = hammingNorm (b.repr (c * b p)) := by
  rw [gf2MulRow, countCX_filterMap, sum_map_finRange, hammingNorm, Finset.card_filter]

private lemma countCX_flatMap_gf2MulRow {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) (c : GaloisField 2 k)
    (ps : List (Fin k)) : QuantumInformation.countCX (ps.flatMap (gf2MulRow b c)) =
      (ps.map fun p : Fin k ↦ hammingNorm (b.repr (c * b p))).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons, QuantumInformation.countCX_append, countCX_gf2MulRow, ih,
      List.map_cons, List.sum_cons]

/-- Exact `CX` gate count of `gf2MulCircuit b c`: `InformationTheory.gf2MulCXWeight b c`. -/
theorem gf2MulCircuit_countCX {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) :
    QuantumInformation.countCX (gf2MulCircuit b c) = InformationTheory.gf2MulCXWeight b c := by
  rw [gf2MulCircuit, countCX_flatMap_gf2MulRow, sum_map_finRange,
    InformationTheory.gf2MulCXWeight_def]

/-- `gf2MulCircuit b 1` (`C1` over `GF(2^k)`) uses `k` `CX` gates. -/
theorem gf2MulCircuit_countCX_one {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) :
    QuantumInformation.countCX (gf2MulCircuit b 1) = k := by
  rw [gf2MulCircuit_countCX, InformationTheory.gf2MulCXWeight_one]

/-- `CX` gate count of `gf2MulCircuit b (α ^ n)` in an ascending polynomial basis. -/
theorem gf2MulCircuit_countCX_pow_asc {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (α : GaloisField 2 k) (hb : ∀ p : Fin k, b p = α ^ p.1) (n : ℕ) :
    QuantumInformation.countCX (gf2MulCircuit b (α ^ n)) =
      ∑ p : Fin k, hammingNorm (b.repr (α ^ (n + p.1))) := by
  rw [gf2MulCircuit_countCX, InformationTheory.gf2MulCXWeight_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [hb p, ← pow_add]

/-- `CX` gate count of `gf2MulCircuit b (α ^ n)` in a descending polynomial basis. -/
theorem gf2MulCircuit_countCX_pow_desc {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) (α : GaloisField 2 k)
    (hb : ∀ p : Fin k, b p = α ^ (k - 1 - p.1)) (n : ℕ) :
    QuantumInformation.countCX (gf2MulCircuit b (α ^ n)) =
      ∑ p : Fin k, hammingNorm (b.repr (α ^ (n + p.1))) := by
  rw [gf2MulCircuit_countCX, InformationTheory.gf2MulCXWeight_def]
  have hterm : ∀ p : Fin k,
      hammingNorm (b.repr (α ^ n * b p)) = hammingNorm (b.repr (α ^ (n + (Fin.rev p).1))) := by
    intro p; rw [hb p, ← pow_add, Nat.sub_sub, add_comm 1 p.1, Fin.val_rev]
  simp_rw [hterm]
  exact Equiv.sum_comp Fin.revPerm (fun p : Fin k ↦ hammingNorm (b.repr (α ^ (n + p.1))))

/-- `gf2MulCircuit b c` uses zero Toffoli gates. -/
theorem gf2MulCircuit_countToffoli_zero {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) (c : GaloisField 2 k) :
    QuantumInformation.countToffoli (gf2MulCircuit b c) = 0 := by
  rw [gf2MulCircuit]; induction (List.finRange k) with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons, QuantumInformation.countToffoli_append, ih, add_zero]
    exact countToffoli_filterMap b c p (List.finRange k)

/-- `gf2MulCircuit b c` uses zero multi-controlled `C_k X` gates. -/
theorem gf2MulCircuit_countMCX_zero {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k)) (c : GaloisField 2 k) :
    QuantumInformation.countMCX (gf2MulCircuit b c) = 0 := by
  rw [gf2MulCircuit]; induction (List.finRange k) with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons, QuantumInformation.countMCX_append, ih, add_zero]
    exact countMCX_filterMap b c p (List.finRange k)

private lemma ket_inj {n : ℕ} {x y : Fin n → Bool}
    (h : QuantumInformation.ket x = QuantumInformation.ket y) : x = y := by
  by_contra hne
  have hval := congr_arg (fun ψ : QuantumInformation.QubitSpace n ↦ ψ.ofLp x) h; simp [hne] at hval

private lemma gateOpEquiv_cx_eq {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    QuantumInformation.gateOpEquiv (QuantumInformation.QuantumGateOp.cx c t h) x =
      Function.update x t (xor (x t) (x c)) := by
  apply ket_inj; rw [← QuantumInformation.gateOpUnitary_ket, QuantumInformation.gateOpUnitary_cx,
    QuantumInformation.cnotOp_ket]
  congr 1; ext q; by_cases hqt : q = t
  · subst hqt; cases hc : x c <;> cases ht : x q <;> simp [QuantumInformation.bitFlip_same, ht]
  · cases hc : x c <;> simp [QuantumInformation.bitFlip_ne x hqt, hqt]

private lemma circuitEquiv_filterMap {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) (p : Fin k) (qs : List (Fin k)) (hnodup : qs.Nodup)
    (s : Fin (2 * k) → Bool) :
    (∀ p' : Fin k, QuantumInformation.circuitEquiv (qs.filterMap fun q : Fin k ↦
      if (b.repr (c * b p)) q ≠ 0 then
        some (.cx (gf2Src k p) (gf2Dst k q) (gf2Src_ne_gf2Dst k p q))
      else none) s (gf2Src k p') = s (gf2Src k p')) ∧
    (∀ q' : Fin k, QuantumInformation.circuitEquiv (qs.filterMap fun q : Fin k ↦
      if (b.repr (c * b p)) q ≠ 0 then
        some (.cx (gf2Src k p) (gf2Dst k q) (gf2Src_ne_gf2Dst k p q))
      else none) s (gf2Dst k q') = if q' ∈ qs then
        xor (s (gf2Dst k q')) (s (gf2Src k p) && decide ((b.repr (c * b p)) q' ≠ 0))
      else s (gf2Dst k q')) := by
  induction qs generalizing s with
  | nil => simp
  | cons q qs ih =>
    rw [List.nodup_cons] at hnodup; obtain ⟨hq_not_mem, hqs⟩ := hnodup
    rw [List.filterMap_cons]
    split_ifs with hcoeff
    · rw [QuantumInformation.circuitEquiv_cons, Equiv.coe_trans, Function.comp_apply,
        gateOpEquiv_cx_eq]
      set s₁ := Function.update s (gf2Dst k q) (xor (s (gf2Dst k q)) (s (gf2Src k p)))
      obtain ⟨ih_src, ih_dst⟩ := ih hqs s₁
      have hs₁_src : ∀ p' : Fin k, s₁ (gf2Src k p') = s (gf2Src k p') := fun p' ↦
        Function.update_of_ne (gf2Src_ne_gf2Dst k p' q) _ _
      refine ⟨fun p' ↦ by rw [ih_src p', hs₁_src p'], fun q' ↦ ?_⟩
      rw [ih_dst q', hs₁_src p]
      by_cases hqq' : q' = q
      · subst hqq'; simp [s₁, hq_not_mem, hcoeff]
      · have hs₁_dst : s₁ (gf2Dst k q') = s (gf2Dst k q') :=
          Function.update_of_ne (fun h ↦ hqq' (gf2Dst_inj k h)) _ _
        simp [s₁, hqq', hs₁_dst]
    · obtain ⟨ih_src, ih_dst⟩ := ih hqs s
      refine ⟨ih_src, fun q' ↦ ?_⟩
      rw [ih_dst q']; by_cases hqq' : q' = q <;> simp [hq_not_mem, hcoeff, hqq']

private lemma circuitEquiv_gf2MulRow {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) (p : Fin k) (s : Fin (2 * k) → Bool) :
    (∀ p' : Fin k, QuantumInformation.circuitEquiv (gf2MulRow b c p) s (gf2Src k p') =
      s (gf2Src k p')) ∧
    (∀ q' : Fin k, QuantumInformation.circuitEquiv (gf2MulRow b c p) s (gf2Dst k q') =
      xor (s (gf2Dst k q')) (s (gf2Src k p) && decide ((b.repr (c * b p)) q' ≠ 0))) := by
  obtain ⟨h1, h2⟩ := circuitEquiv_filterMap b c p (List.finRange k) (List.nodup_finRange k) s
  exact ⟨h1, fun q' ↦ by simpa [gf2MulRow] using h2 q'⟩

private noncomputable def gf2XorList {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) (s : Fin (2 * k) → Bool) (q : Fin k) : List (Fin k) → Bool
  | [] => false
  | p :: ps => xor (s (gf2Src k p) && decide ((b.repr (c * b p)) q ≠ 0)) (gf2XorList b c s q ps)

private lemma gf2XorList_congr {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) (s₁ s₂ : Fin (2 * k) → Bool)
    (hs : ∀ p : Fin k, s₁ (gf2Src k p) = s₂ (gf2Src k p)) (q : Fin k) (ps : List (Fin k)) :
    gf2XorList b c s₁ q ps = gf2XorList b c s₂ q ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [gf2XorList, hs p, ih]

private lemma circuitEquiv_flatMap_gf2MulRow {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c : GaloisField 2 k) (ps : List (Fin k)) (s : Fin (2 * k) → Bool) :
    (∀ p' : Fin k, QuantumInformation.circuitEquiv (ps.flatMap (gf2MulRow b c)) s (gf2Src k p') =
      s (gf2Src k p')) ∧
    (∀ q : Fin k, QuantumInformation.circuitEquiv (ps.flatMap (gf2MulRow b c)) s (gf2Dst k q) =
      xor (s (gf2Dst k q)) (gf2XorList b c s q ps)) := by
  induction ps generalizing s with
  | nil => simp [gf2XorList]
  | cons p ps ih =>
    rw [List.flatMap_cons, QuantumInformation.circuitEquiv_append, Equiv.coe_trans,
      Function.comp_apply]
    obtain ⟨hrow_src, hrow_dst⟩ := circuitEquiv_gf2MulRow b c p s
    set s₁ := QuantumInformation.circuitEquiv (gf2MulRow b c p) s
    obtain ⟨ih_src, ih_dst⟩ := ih s₁
    exact ⟨fun p' ↦ by rw [ih_src p', hrow_src p'], fun q ↦ by
      rw [ih_dst q, hrow_dst q, gf2XorList_congr b c s₁ s hrow_src q ps, gf2XorList,
        Bool.xor_assoc]⟩

private lemma zmod2_decide_ne_zero_add (u v : ZMod 2) :
    decide (u + v ≠ 0) = xor (decide (u ≠ 0)) (decide (v ≠ 0)) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma zmod2_decide_ne_zero_mul (u v : ZMod 2) :
    decide (u * v ≠ 0) = (decide (u ≠ 0) && decide (v ≠ 0)) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma gf2XorList_eq_decide {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c x y : GaloisField 2 k) (q : Fin k) (ps : List (Fin k)) :
    gf2XorList b c (gf2PairInit b x y) q ps =
      decide ((b.repr (ps.map fun p : Fin k ↦ (b.repr x) p • (c * b p)).sum) q ≠ 0) := by
  induction ps with
  | nil => simp [gf2XorList]
  | cons p ps ih =>
    rw [gf2XorList, List.map_cons, List.sum_cons, map_add, Finsupp.add_apply,
      zmod2_decide_ne_zero_add, ← ih, gf2PairInit_src, gf2Bits_def, map_smul, Finsupp.smul_apply,
      smul_eq_mul, zmod2_decide_ne_zero_mul]

/-- **Computational-Basis Unitary Correctness of `gf2MulCircuit`**: executing `gf2MulCircuit b c`
on `|gf2PairInit b x y⟩` maps `(x, y) ↦ (x, y + c * x)`. -/
theorem gf2MulCircuit_ket {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) (GaloisField 2 k))
    (c x y : GaloisField 2 k) : QuantumInformation.circuitUnitary (gf2MulCircuit b c)
      (QuantumInformation.ket (gf2PairInit b x y)) =
      QuantumInformation.ket (gf2PairInit b x (y + c * x)) := by
  rw [QuantumInformation.circuitUnitary_ket, gf2MulCircuit]; congr 1
  obtain ⟨hsrc, hdst⟩ := circuitEquiv_flatMap_gf2MulRow b c (List.finRange k) (gf2PairInit b x y)
  have hsum : ((List.finRange k).map fun p : Fin k ↦ (b.repr x) p • (c * b p)).sum = c * x := by
    rw [sum_map_finRange]
    have hsmul : ∀ p : Fin k, (b.repr x) p • (c * b p) = c * ((b.repr x) p • b p) := fun p ↦ by
      simp only [Algebra.smul_def]; ring
    simp_rw [hsmul, ← Finset.mul_sum, b.sum_repr x]
  ext i; by_cases hi : i.1 < k
  · rw [show i = gf2Src k ⟨i.1, hi⟩ from rfl, hsrc ⟨i.1, hi⟩, gf2PairInit_src, gf2PairInit_src]
  · obtain ⟨q, rfl⟩ : ∃ q : Fin k, i = gf2Dst k q :=
      ⟨⟨i.1 - k, by omega⟩, by ext; simp [gf2Dst]; omega⟩
    rw [hdst q, gf2XorList_eq_decide, hsum, gf2PairInit_dst, gf2PairInit_dst, gf2Bits_def,
      gf2Bits_def, map_add, Finsupp.add_apply, zmod2_decide_ne_zero_add]

end GF2mCircuits

/-! ### Section 2: Appendix B `GF(4)` `[3, 2, 2]_4` / `[[3, 1, 2]]_4` CSS Code & Gate Weights -/

public section GF4CSSCode

/-- Section-local `Fintype` instance on `GaloisField 2 2`. -/
noncomputable local instance instFintypeGF4 : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite (GaloisField 2 2)
/-- Section-local `DecidableEq` instance on `GaloisField 2 2`. -/
noncomputable local instance instDecidableEqGF4 : DecidableEq (GaloisField 2 2) :=
  Classical.decEq _

/-- Existence of a primitive element `α : GaloisField 2 2` satisfying `α ^ 2 + α + 1 = 0`,
`α ^ 2 = α + 1`, and `α ^ 3 = 1` (Eq. B1). -/
theorem exists_primitive_gf4 :
    ∃ α : GaloisField 2 2, α ^ 2 + α + 1 = 0 ∧ α ^ 2 = α + 1 ∧ α ^ 3 = 1 := by
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  have hex : ∃ α : GaloisField 2 2, α ∉ ({0, 1} : Finset (GaloisField 2 2)) := by
    by_contra h; push Not at h
    have hle := Finset.card_le_card (fun x _ ↦ h x : (Finset.univ : Finset (GaloisField 2 2)) ⊆ _)
    rw [Finset.card_univ, hcard] at hle
    have h2 : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨α, hα⟩ := hex
  have hα0 : α ≠ 0 := fun h ↦ hα (by simp [h])
  have hα1 : α ≠ 1 := fun h ↦ hα (by simp [h])
  have hcube : α ^ 3 = 1 := by
    let u : (GaloisField 2 2)ˣ := Units.mk0 α hα0
    have hcard_u : Fintype.card (GaloisField 2 2)ˣ = 3 := by rw [Fintype.card_units, hcard]
    have hu : u ^ 3 = 1 := by rw [← hcard_u]; exact pow_card_eq_one
    simpa [u, Units.ext_iff] using hu
  have hquad : α ^ 2 + α + 1 = 0 := by
    have hmul : (α - 1) * (α ^ 2 + α + 1) = 0 := by
      rw [show (α - 1) * (α ^ 2 + α + 1) = α ^ 3 - 1 by ring, hcube, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hα1)
  have hsq : α ^ 2 = α + 1 := by
    have h := congrArg (· + (α + 1)) hquad
    rwa [show α ^ 2 + α + 1 + (α + 1) = α ^ 2 + (α + α) + (1 + 1) by ring,
      CharTwo.add_self_eq_zero α, CharTwo.add_self_eq_zero (1 : GaloisField 2 2),
      add_zero, add_zero, zero_add] at h
  exact ⟨α, hquad, hsq, hcube⟩

/-- Witness primitive root `gf4Alpha : GaloisField 2 2` of `X ^ 2 + X + 1`. -/
noncomputable def gf4Alpha : GaloisField 2 2 := Classical.choose exists_primitive_gf4
/-- Defining algebraic identities for `gf4Alpha`: `gf4Alpha ^ 2 + gf4Alpha + 1 = 0`,
`gf4Alpha ^ 2 = gf4Alpha + 1`, and `gf4Alpha ^ 3 = 1`. -/
theorem gf4Alpha_spec :
    gf4Alpha ^ 2 + gf4Alpha + 1 = 0 ∧ gf4Alpha ^ 2 = gf4Alpha + 1 ∧ gf4Alpha ^ 3 = 1 :=
  Classical.choose_spec exists_primitive_gf4

private lemma gf4_sq_of_root {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) : α ^ 2 = α + 1 := by
  have h := congrArg (· + (α + 1)) hα
  rwa [show α ^ 2 + α + 1 + (α + 1) = α ^ 2 + (α + α) + (1 + 1) by ring,
    CharTwo.add_self_eq_zero α, CharTwo.add_self_eq_zero (1 : GaloisField 2 2),
    add_zero, add_zero, zero_add] at h

private lemma gf4_cube_of_root {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) : α ^ 3 = 1 := by
  have hsq := gf4_sq_of_root hα
  calc α ^ 3 = (α + 1) * α := by rw [← hsq]; ring
    _ = (α + α) + 1 := by rw [show (α + 1) * α = α ^ 2 + α by ring, hsq]; ring
    _ = 1 := by rw [CharTwo.add_self_eq_zero α, zero_add]

private lemma gf4_ne_zero_and_one {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    α ≠ 0 ∧ α ≠ 1 ∧ α ^ 2 ≠ 0 := by
  have h0 : α ≠ 0 := by rintro rfl; simp at hα
  refine ⟨h0, ?_, pow_ne_zero 2 h0⟩; rintro rfl
  have h1 : (1 : GaloisField 2 2) ^ 2 + 1 + 1 = 1 := by
    rw [one_pow, add_assoc, CharTwo.add_self_eq_zero (1 : GaloisField 2 2), add_zero]
  rw [h1] at hα; exact one_ne_zero hα

/-- Dual generator polynomial `g⊥(X) = (X - 1)(X - α)` over `GF(4) = GaloisField 2 2` (Eq. B2). -/
noncomputable def gf4GenPoly (α : GaloisField 2 2) : (GaloisField 2 2)[X] := (X - C 1) * (X - C α)
/-- Defining equation for `gf4GenPoly`. -/
theorem gf4GenPoly_def (α : GaloisField 2 2) : gf4GenPoly α = (X - C 1) * (X - C α) := by rfl

/-- Expanded form `gf4GenPoly α = X ^ 2 + C (1 + α) * X + C α` in characteristic `2` (Eq. B2). -/
theorem gf4GenPoly_eq (α : GaloisField 2 2) : gf4GenPoly α = X ^ 2 + C (1 + α) * X + C α := by
  rw [gf4GenPoly_def]
  have hneg : -(C (1 + α) : (GaloisField 2 2)[X]) = C (1 + α) := by rw [← map_neg, CharTwo.neg_eq]
  calc (X - C 1) * (X - C α)
      = X ^ 2 + -(C (1 + α)) * X + C α := by simp only [map_add, map_one]; ring
    _ = X ^ 2 + C (1 + α) * X + C α := by rw [hneg]

/-- Generator matrix `G = [[1, 0, α], [0, 1, α ^ 2]]` over `GaloisField 2 2` (Eq. B3). -/
noncomputable def gf4GenMatrix (α : GaloisField 2 2) : Matrix (Fin 2) (Fin 3) (GaloisField 2 2) :=
  Matrix.of ![![1, 0, α], ![0, 1, α ^ 2]]
/-- Entry evaluation of `gf4GenMatrix α`. -/
@[simp, grind =]
theorem gf4GenMatrix_apply (α : GaloisField 2 2) (i : Fin 2) (j : Fin 3) :
    gf4GenMatrix α i j = ![![1, 0, α], ![0, 1, α ^ 2]] i j := by rfl

/-- Parity-check matrix `H = [[α, α ^ 2, 1]]` over `GaloisField 2 2` (Eq. B4). -/
noncomputable def gf4ParityCheckMatrix (α : GaloisField 2 2) :
    Matrix (Fin 1) (Fin 3) (GaloisField 2 2) := Matrix.of ![![α, α ^ 2, 1]]
/-- Entry evaluation of `gf4ParityCheckMatrix α`. -/
@[simp, grind =]
theorem gf4ParityCheckMatrix_apply (α : GaloisField 2 2) (i : Fin 1) (j : Fin 3) :
    gf4ParityCheckMatrix α i j = ![![α, α ^ 2, 1]] i j := by rfl

/-- Coefficient bridge between Eq. (B2)'s dual generator polynomial `g⊥(X) = (X - 1)(X - α)` and
Eq. (B4)'s parity-check matrix `H = [[α, α ^ 2, 1]]` (`α ^ 2 + α + 1 = 0`). -/
theorem gf4GenPoly_coeff_eq_parityCheckMatrix {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (j : Fin 3) : (gf4GenPoly α).coeff j.1 = gf4ParityCheckMatrix α 0 j := by
  have h1α : 1 + α = α ^ 2 := by rw [add_comm, gf4_sq_of_root hα]
  rw [gf4GenPoly_eq α, h1α]
  fin_cases j <;> simp [gf4ParityCheckMatrix_apply, -map_pow]

/-- CSS matrix orthogonality `G * Hᵀ = 0` and `H * Hᵀ = 0` (`α ^ 2 + α + 1 = 0`). -/
theorem gf4_css_orthogonality {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    gf4GenMatrix α * (gf4ParityCheckMatrix α)ᵀ = 0 ∧
      gf4ParityCheckMatrix α * (gf4ParityCheckMatrix α)ᵀ = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [gf4GenMatrix, gf4ParityCheckMatrix, Matrix.mul_apply, Fin.sum_univ_three,
        CharTwo.add_self_eq_zero]
  · ext i j; fin_cases i; fin_cases j
    simp only [gf4ParityCheckMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, Fin.isValue, Matrix.zero_apply]
    calc ![![α, α ^ 2, 1]] 0 0 * ![![α, α ^ 2, 1]] 0 0 +
          ![![α, α ^ 2, 1]] 0 1 * ![![α, α ^ 2, 1]] 0 1 +
          ![![α, α ^ 2, 1]] 0 2 * ![![α, α ^ 2, 1]] 0 2
        = α ^ 2 + α ^ 3 * α + 1 := by simp; ring
      _ = 0 := by rw [gf4_cube_of_root hα, one_mul, hα]

/-- Classical `[3, 2, 2]_4` linear code `C = (gf4GenMatrix α).generatedBy` over `GF(4)`. -/
noncomputable def gf4LinearCode (α : GaloisField 2 2) : LinearCode (GaloisField 2 2) (Fin 3) :=
  (gf4GenMatrix α).generatedBy
/-- Defining equation for `gf4LinearCode`. -/
theorem gf4LinearCode_def (α : GaloisField 2 2) :
    gf4LinearCode α = (gf4GenMatrix α).generatedBy := by rfl

private lemma linearIndependent_gf4GenMatrix_row (α : GaloisField 2 2) :
    LinearIndependent (GaloisField 2 2) (gf4GenMatrix α).row := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 : g 0 = 0 := by simpa [Fin.sum_univ_two, gf4GenMatrix] using congrFun hg 0
  have h1 : g 1 = 0 := by simpa [Fin.sum_univ_two, gf4GenMatrix] using congrFun hg 1
  intro i; fin_cases i <;> assumption

private lemma linearIndependent_gf4ParityCheckMatrix_row (α : GaloisField 2 2) :
    LinearIndependent (GaloisField 2 2) (gf4ParityCheckMatrix α).row := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 : g 0 = 0 := by simpa [Fin.sum_univ_one, gf4ParityCheckMatrix] using congrFun hg 2
  intro i; fin_cases i; exact h0

private lemma finrank_gf4LinearCode (α : GaloisField 2 2) :
    Module.finrank (GaloisField 2 2) (gf4LinearCode α) = 2 := by
  have hG : (gf4LinearCode α).IsGeneratorMatrix (gf4GenMatrix α) := by
    rw [LinearCode.isGeneratorMatrix_def, gf4LinearCode_def]
  have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG
    (linearIndependent_gf4GenMatrix_row α)
  rw [Fintype.card_fin] at hcard; exact hcard.symm

private lemma gf4LinearCode_eq_checkedBy (α : GaloisField 2 2) :
    gf4LinearCode α = (gf4ParityCheckMatrix α).checkedBy := by
  have hsub : gf4LinearCode α ≤ (gf4ParityCheckMatrix α).checkedBy := by
    rw [gf4LinearCode_def, Matrix.generatedBy_le_checkedBy_iff]
    ext i j; fin_cases i; fin_cases j <;>
      simp [gf4GenMatrix, gf4ParityCheckMatrix, Matrix.mul_apply, Fin.sum_univ_three,
        CharTwo.add_self_eq_zero]
  have hdimG := finrank_gf4LinearCode α
  have hdimH : Module.finrank (GaloisField 2 2) (gf4ParityCheckMatrix α).checkedBy = 2 := by
    have hcard := LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
      (Matrix.isParityCheckMatrix_checkedBy (gf4ParityCheckMatrix α))
      (linearIndependent_gf4ParityCheckMatrix_row α)
    simp only [Fintype.card_fin] at hcard
    have hle : Module.finrank (GaloisField 2 2) (gf4ParityCheckMatrix α).checkedBy ≤ 3 := by simp
    omega
  exact Submodule.eq_of_le_of_finrank_eq hsub (hdimG.trans hdimH.symm)

/-- **Full `[3, 2, 2]_4` and CSS `[[3, 1, 2]]_4` Parameters for Appendix B's `GF(4)` Code**:
for `C = gf4LinearCode α` (`α ^ 2 + α + 1 = 0`), `dim C = 2`,
`C = (gf4ParityCheckMatrix α).checkedBy`, `C⊥ = (gf4ParityCheckMatrix α).generatedBy`, `C⊥ ≤ C`,
`dim C - dim C⊥ = 1`, and `d_H(C) = 2`. -/
theorem gf4_css_code_parameters {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    let C := gf4LinearCode α
    Module.finrank (GaloisField 2 2) C = 2 ∧ C = (gf4ParityCheckMatrix α).checkedBy ∧
      Submodule.euclideanDual C = (gf4ParityCheckMatrix α).generatedBy ∧
      Submodule.euclideanDual C ≤ C ∧
      Module.finrank (GaloisField 2 2) C -
        Module.finrank (GaloisField 2 2) (Submodule.euclideanDual C) = 1 ∧
      (C : Set (Fin 3 → GaloisField 2 2)).hammingMinDist = 2 := by
  intro C
  have hchk : C = (gf4ParityCheckMatrix α).checkedBy := gf4LinearCode_eq_checkedBy α
  have hdimC : Module.finrank (GaloisField 2 2) C = 2 := finrank_gf4LinearCode α
  have hdual : Submodule.euclideanDual C = (gf4ParityCheckMatrix α).generatedBy := by
    have heq : (Submodule.euclideanDual C).euclideanDual =
        (gf4ParityCheckMatrix α).generatedBy.euclideanDual := by
      rw [Submodule.euclideanDual_euclideanDual, hchk,
        Matrix.checkedBy_eq_euclideanDual_generatedBy]
    rw [← Submodule.euclideanDual_euclideanDual (Submodule.euclideanDual C), heq,
      Submodule.euclideanDual_euclideanDual]
  have hdimDual : Module.finrank (GaloisField 2 2) (Submodule.euclideanDual C) = 1 := by
    rw [hdual]
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy (gf4ParityCheckMatrix α))
      (linearIndependent_gf4ParityCheckMatrix_row α)
    rw [Fintype.card_fin] at hcard; exact hcard.symm
  have hcss : Submodule.euclideanDual C ≤ C := by
    rw [hdual, hchk, Matrix.generatedBy_le_checkedBy_iff]; exact (gf4_css_orthogonality hα).2
  have hne_bot : C ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdimC; exact absurd hdimC (by decide)
  have hdist : (C : Set (Fin 3 → GaloisField 2 2)).hammingMinDist = 2 := by
    have hpc : C.IsParityCheckMatrix (gf4ParityCheckMatrix α) := by
      rw [LinearCode.isParityCheckMatrix_def, hchk]
    obtain ⟨hα0, _, hαsq0⟩ := gf4_ne_zero_and_one hα
    have hge2 : 2 ≤ (C : Set (Fin 3 → GaloisField 2 2)).hammingMinDist := by
      rw [LinearCode.two_le_hammingMinDist_iff_col_ne_zero hne_bot hpc]; intro j; fin_cases j
      · exact fun h0 ↦ hα0 (by simpa [gf4ParityCheckMatrix] using congrFun h0 (0 : Fin 1))
      · exact fun h0 ↦ hαsq0 (by simpa [gf4ParityCheckMatrix] using congrFun h0 (0 : Fin 1))
      · intro h0
        have h10 : (1 : GaloisField 2 2) = 0 := by
          simpa [gf4ParityCheckMatrix] using congrFun h0 (0 : Fin 1)
        exact one_ne_zero h10
    have hle := finrank_add_hammingMinDist_le_card_add_one hne_bot
    rw [hdimC, Fintype.card_fin] at hle; omega
  exact ⟨hdimC, hchk, hdual, hcss, by omega, hdist⟩

/-- Linear independence over `ZMod 2` of `(α, 1)` in `GaloisField 2 2` (`α ^ 2 + α + 1 = 0`). -/
theorem linearIndependent_gf4Pair {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    LinearIndependent (ZMod 2) ![α, 1] := by
  obtain ⟨hα0, hα1, _⟩ := gf4_ne_zero_and_one hα
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
  rcases hz2 (g 0) with h0 | h0 <;> rcases hz2 (g 1) with h1 | h1
  · intro i; fin_cases i <;> simp [h0, h1]
  · rw [h0, h1, zero_smul, one_smul, zero_add] at hg; exact absurd hg one_ne_zero
  · rw [h0, h1, one_smul, zero_smul, add_zero] at hg; exact absurd hg hα0
  · rw [h0, h1, one_smul, one_smul] at hg
    have h := congrArg (· + (1 : GaloisField 2 2)) hg
    have heq : α = 1 := by simpa [add_assoc, CharTwo.add_self_eq_zero] using h
    exact absurd heq hα1

/-- Ordered descending `ZMod 2`-basis `b = (α, 1)` of `GaloisField 2 2` (`main.tex:263–265`). -/
noncomputable def gf4Basis {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) :=
  Module.Basis.mk (linearIndependent_gf4Pair hα)
    ((linearIndependent_gf4Pair hα).span_eq_top_of_card_eq_finrank
      (by simp [GaloisField.finrank])).ge
/-- First basis vector `gf4Basis hα 0 = α`. -/
@[simp] theorem gf4Basis_zero {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    gf4Basis hα 0 = α := by simp [gf4Basis]
/-- Second basis vector `gf4Basis hα 1 = 1`. -/
@[simp] theorem gf4Basis_one {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    gf4Basis hα 1 = 1 := by simp [gf4Basis]

private lemma hammingNorm_repr_fin_two
    (b : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2)) (u v : ZMod 2) :
    hammingNorm (b.repr (u • b 0 + v • b 1)) =
      (if u ≠ 0 then 1 else 0) + (if v ≠ 0 then 1 else 0) := by
  rw [map_add, map_smul, map_smul, b.repr_self, b.repr_self, hammingNorm, Finset.card_filter,
    Fin.sum_univ_two]; simp

/-- `C1` gate over `GF(4)` uses `2` `CX` gates (Figure 10). -/
theorem gf4_c1_countCX {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    QuantumInformation.countCX (gf2MulCircuit (gf4Basis hα) 1) = 2 :=
  gf2MulCircuit_countCX_one (gf4Basis hα)

/-- `Cα` gate over `GF(4)` uses `3` `CX` gates (Figure 10). -/
theorem gf4_ca_countCX {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    QuantumInformation.countCX (gf2MulCircuit (gf4Basis hα) α) = 3 := by
  let b := gf4Basis hα
  have h0 : α * b 0 = (1 : ZMod 2) • b 0 + (1 : ZMod 2) • b 1 := by
    simp [b, ← sq, gf4_sq_of_root hα]
  have h1 : α * b 1 = (1 : ZMod 2) • b 0 + (0 : ZMod 2) • b 1 := by simp [b]
  rw [gf2MulCircuit_countCX, InformationTheory.gf2MulCXWeight_def, Fin.sum_univ_two]
  change hammingNorm (b.repr (α * b 0)) + hammingNorm (b.repr (α * b 1)) = 3
  rw [h0, h1, hammingNorm_repr_fin_two, hammingNorm_repr_fin_two]; simp

/-- `Cα²` gate over `GF(4)` uses `3` `CX` gates (Figure 10). -/
theorem gf4_ca2_countCX {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    QuantumInformation.countCX (gf2MulCircuit (gf4Basis hα) (α ^ 2)) = 3 := by
  let b := gf4Basis hα
  have hpow : α ^ 2 * α = 1 := by rw [show α ^ 2 * α = α ^ 3 by ring, gf4_cube_of_root hα]
  have h0 : α ^ 2 * b 0 = (0 : ZMod 2) • b 0 + (1 : ZMod 2) • b 1 := by simp [b, hpow]
  have h1 : α ^ 2 * b 1 = (1 : ZMod 2) • b 0 + (1 : ZMod 2) • b 1 := by simp [b, gf4_sq_of_root hα]
  rw [gf2MulCircuit_countCX, InformationTheory.gf2MulCXWeight_def, Fin.sum_univ_two]
  change hammingNorm (b.repr (α ^ 2 * b 0)) + hammingNorm (b.repr (α ^ 2 * b 1)) = 3
  rw [h0, h1, hammingNorm_repr_fin_two, hammingNorm_repr_fin_two]; simp

/-- Computational-basis unitary action of the 4-qubit `C1` gate over `GF(4)` (Eq. B5). -/
theorem gf4_c1_ket {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) (x y : GaloisField 2 2) :
    QuantumInformation.circuitUnitary (gf2MulCircuit (gf4Basis hα) 1)
        (QuantumInformation.ket (gf2PairInit (gf4Basis hα) x y)) =
      QuantumInformation.ket (gf2PairInit (gf4Basis hα) x (y + x)) := by
  simpa using gf2MulCircuit_ket (gf4Basis hα) 1 x y

/-- Computational-basis unitary action of the 4-qubit `Cα` gate over `GF(4)` (Eq. B6). -/
theorem gf4_ca_ket {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) (x y : GaloisField 2 2) :
    QuantumInformation.circuitUnitary (gf2MulCircuit (gf4Basis hα) α)
        (QuantumInformation.ket (gf2PairInit (gf4Basis hα) x y)) =
      QuantumInformation.ket (gf2PairInit (gf4Basis hα) x (y + α * x)) :=
  gf2MulCircuit_ket (gf4Basis hα) α x y

/-- Computational-basis unitary action of the 4-qubit `Cα²` gate over `GF(4)` (Eq. B7). -/
theorem gf4_ca2_ket {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) (x y : GaloisField 2 2) :
    QuantumInformation.circuitUnitary (gf2MulCircuit (gf4Basis hα) (α ^ 2))
        (QuantumInformation.ket (gf2PairInit (gf4Basis hα) x y)) =
      QuantumInformation.ket (gf2PairInit (gf4Basis hα) x (y + α ^ 2 * x)) :=
  gf2MulCircuit_ket (gf4Basis hα) (α ^ 2) x y

end GF4CSSCode

/-! ### Section 3: Genuine 4-Ququart Figure 9 Erratum & Repaired `[[3, 1, 2]]_4` Encoders -/

public section GF4ThreeQuquartEncoder

/-- Section-local `Fintype` instance on `GaloisField 2 2`. -/
noncomputable local instance instFintypeGF4Three : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite (GaloisField 2 2)
/-- Section-local `DecidableEq` instance on `GaloisField 2 2`. -/
noncomputable local instance instDecidableEqGF4Three : DecidableEq (GaloisField 2 2) :=
  Classical.decEq _

private noncomputable def gf4Pairing {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (x y : GaloisField 2 2) : ℂ :=
  let b := gf4Basis hα
  (-1 : ℂ) ^ ((b.repr x) 0 * (b.repr y) 0 + (b.repr x) 1 * (b.repr y) 1).val

private lemma gf4Pairing_zero_right {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (x : GaloisField 2 2) : gf4Pairing hα x 0 = 1 := by dsimp only [gf4Pairing]; simp

private lemma gf4Pairing_symm {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (x y : GaloisField 2 2) : gf4Pairing hα x y = gf4Pairing hα y x := by
  dsimp only [gf4Pairing]; simp only [mul_comm]

private lemma gf4Pairing_conj {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (x y : GaloisField 2 2) : starRingEnd ℂ (gf4Pairing hα x y) = gf4Pairing hα x y := by
  dsimp only [gf4Pairing]; simp

private lemma neg_one_pow_zmod2_add (u v : ZMod 2) :
    (-1 : ℂ) ^ (u + v).val = (-1 : ℂ) ^ u.val * (-1 : ℂ) ^ v.val := by
  have h : ∀ a b : ZMod 2, ((-1 : ℤ) ^ (a + b).val : ℂ) =
      ((-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val : ℂ) := fun a b ↦ by
    exact_mod_cast (by revert a b; decide :
      (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val)
  simpa using h u v

private lemma gf4Pairing_add_right {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (x y₁ y₂ : GaloisField 2 2) :
    gf4Pairing hα x (y₁ + y₂) = gf4Pairing hα x y₁ * gf4Pairing hα x y₂ := by
  dsimp only [gf4Pairing]; simp only [map_add, Finsupp.add_apply]
  rw [show (gf4Basis hα).repr x 0 * ((gf4Basis hα).repr y₁ 0 + (gf4Basis hα).repr y₂ 0) +
      (gf4Basis hα).repr x 1 * ((gf4Basis hα).repr y₁ 1 + (gf4Basis hα).repr y₂ 1) =
    ((gf4Basis hα).repr x 0 * (gf4Basis hα).repr y₁ 0 +
      (gf4Basis hα).repr x 1 * (gf4Basis hα).repr y₁ 1) +
    ((gf4Basis hα).repr x 0 * (gf4Basis hα).repr y₂ 0 +
      (gf4Basis hα).repr x 1 * (gf4Basis hα).repr y₂ 1) by ring,
    neg_one_pow_zmod2_add]

private lemma zmod2_eq_one_of_ne_zero {u : ZMod 2} (h : u ≠ 0) : u = 1 := by
  fin_cases u
  · exact absurd rfl h
  · rfl

private lemma gf4Pairing_orthog {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (x x' : GaloisField 2 2) : (∑ y : GaloisField 2 2, gf4Pairing hα x y * gf4Pairing hα x' y) =
      if x = x' then (4 : ℂ) else 0 := by
  have hprod : ∀ y : GaloisField 2 2,
      gf4Pairing hα x y * gf4Pairing hα x' y = gf4Pairing hα (x + x') y := fun y ↦ by
    rw [gf4Pairing_symm hα x y, gf4Pairing_symm hα x' y, ← gf4Pairing_add_right hα y x x',
      gf4Pairing_symm]
  simp_rw [hprod]
  by_cases heq : x = x'
  · subst heq
    have h1 : ∀ y : GaloisField 2 2, gf4Pairing hα (x + x) y = 1 := fun y ↦ by
      dsimp only [gf4Pairing]; simp [CharTwo.add_self_eq_zero]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp only [↓reduceIte]
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]; norm_num
  · simp only [heq, ↓reduceIte]; set z := x + x'
    have hz : z ≠ 0 := fun h ↦ heq (CharTwo.add_eq_zero.mp h)
    let b := gf4Basis hα
    have hcoord : ∃ i : Fin 2, (b.repr z) i ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hz
      rw [← b.sum_repr z, Fin.sum_univ_two, hnone 0, hnone 1, zero_smul, zero_smul, add_zero]
    obtain ⟨i, hi⟩ := hcoord
    have hzi : gf4Pairing hα z (b i) = -1 := by
      dsimp only [gf4Pairing]; rw [(gf4Basis hα).repr_self i]
      rcases i with ⟨_ | _ | i, hi_lt⟩
      · have h0 : (gf4Basis hα).repr z 0 ≠ 0 := hi
        simp [zmod2_eq_one_of_ne_zero h0, ZMod.val_one]
      · have h1 : (gf4Basis hα).repr z 1 ≠ 0 := hi
        simp [zmod2_eq_one_of_ne_zero h1, ZMod.val_one]
      · omega
    have hshift : (∑ y : GaloisField 2 2, gf4Pairing hα z y) =
        ∑ y : GaloisField 2 2, gf4Pairing hα z (y + b i) :=
      (Equiv.sum_comp (Equiv.addRight (b i)) (fun y ↦ gf4Pairing hα z y)).symm
    have hneg : (∑ y : GaloisField 2 2, gf4Pairing hα z y) =
        -(∑ y : GaloisField 2 2, gf4Pairing hα z y) := by
      conv_lhs => rw [hshift]
      simp_rw [gf4Pairing_add_right hα z _ (b i), hzi, mul_neg_one, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * (∑ y : GaloisField 2 2, gf4Pairing hα z y) = 0 := by
      rw [two_mul]; nth_rw 2 [hneg]; exact add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma gf4H_sum_mul {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (x x' : GaloisField 2 2) : (∑ b : GaloisField 2 2, ((1 / 2 : ℂ) * gf4Pairing hα x b) *
      ((1 / 2 : ℂ) * gf4Pairing hα b x')) = if x = x' then 1 else 0 := by
  have h : (∑ b : GaloisField 2 2, ((1 / 2 : ℂ) * gf4Pairing hα x b) *
      ((1 / 2 : ℂ) * gf4Pairing hα b x')) =
      (1 / 4 : ℂ) * ∑ b : GaloisField 2 2, gf4Pairing hα x b * gf4Pairing hα x' b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [gf4Pairing_symm hα b x']; ring
  rw [h, gf4Pairing_orthog hα x x']; split_ifs <;> norm_num

private lemma gf4WireDFT_involutive {n : ℕ} {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (w : Fin n) (ψ : EuclideanSpace ℂ (Fin n → GaloisField 2 2)) :
    WithLp.toLp 2 (fun v : Fin n → GaloisField 2 2 ↦ (1 / 2 : ℂ) * ∑ b : GaloisField 2 2,
      gf4Pairing hα (v w) b * ((1 / 2 : ℂ) * ∑ b' : GaloisField 2 2,
        gf4Pairing hα b b' * ψ.ofLp (Function.update (Function.update v w b) w b'))) = ψ := by
  ext v
  have hterm : ∀ b : GaloisField 2 2,
      (1 / 2 : ℂ) * (gf4Pairing hα (v w) b * ((1 / 2 : ℂ) * ∑ b' : GaloisField 2 2,
        gf4Pairing hα b b' * ψ.ofLp (Function.update (Function.update v w b) w b'))) =
      ∑ b' : GaloisField 2 2, (((1 / 2 : ℂ) * gf4Pairing hα (v w) b) *
        ((1 / 2 : ℂ) * gf4Pairing hα b b')) * ψ.ofLp (Function.update v w b') := fun b ↦ by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Function.update_idem]; ring
  change (1 / 2 : ℂ) * ∑ b : GaloisField 2 2, _ = ψ.ofLp v
  rw [Finset.mul_sum]; simp_rw [hterm]; rw [Finset.sum_comm]
  have hinner : ∀ b' : GaloisField 2 2,
      (∑ b : GaloisField 2 2, (((1 / 2 : ℂ) * gf4Pairing hα (v w) b) *
        ((1 / 2 : ℂ) * gf4Pairing hα b b')) * ψ.ofLp (Function.update v w b')) =
      (if v w = b' then (1 : ℂ) else 0) * ψ.ofLp (Function.update v w b') := fun b' ↦ by
    rw [← Finset.sum_mul, gf4H_sum_mul hα (v w) b']
  simp_rw [hinner]; simp [Function.update_eq_self]

private lemma gf4WireDFT_norm_map {n : ℕ} {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (w : Fin n) (ψ : EuclideanSpace ℂ (Fin n → GaloisField 2 2)) :
    ‖WithLp.toLp 2 (fun v : Fin n → GaloisField 2 2 ↦ (1 / 2 : ℂ) * ∑ b : GaloisField 2 2,
      gf4Pairing hα (v w) b * ψ.ofLp (Function.update v w b))‖ = ‖ψ‖ := by
  simp_rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  apply congrArg Real.sqrt; apply congrArg RCLike.re
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let e : ({i : Fin n // i ≠ w} → GaloisField 2 2) × GaloisField 2 2 ≃
      (Fin n → GaloisField 2 2) :=
    { toFun := fun ⟨p, c⟩ i ↦ if h : i = w then c else p ⟨i, h⟩
      invFun := fun v ↦ (fun j ↦ v j.1, v w)
      left_inv := fun ⟨p, c⟩ ↦ Prod.ext (by ext ⟨i, hi⟩; simp [hi]) (by simp)
      right_inv := fun v ↦ by ext i; by_cases h : i = w <;> simp [h] }
  have hew : ∀ p c, e (p, c) w = c := fun p c ↦ by simp [e]
  have hupd : ∀ p c b, Function.update (e (p, c)) w b = e (p, b) := fun p c b ↦ by
    ext i; by_cases h : i = w <;> simp [e, h]
  have hsum_eq : ∀ g : (Fin n → GaloisField 2 2) → ℂ, (∑ v : Fin n → GaloisField 2 2, g v) =
      ∑ p : {i : Fin n // i ≠ w} → GaloisField 2 2, ∑ c : GaloisField 2 2,
        g (e (p, c)) := fun g ↦ by
    trans ∑ x : ({i : Fin n // i ≠ w} → GaloisField 2 2) × GaloisField 2 2, g (e x)
    · exact Fintype.sum_equiv e.symm g (fun x ↦ g (e x)) fun v ↦ by simp
    · exact Fintype.sum_prod_type _
  rw [hsum_eq, hsum_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    simp only [map_div₀, map_one, Complex.conj_ofNat]
  have hslice : ∀ c : GaloisField 2 2,
      inner ℂ ((1 / 2 : ℂ) * ∑ b : GaloisField 2 2,
        gf4Pairing hα (e (p, c) w) b * ψ.ofLp (Function.update (e (p, c)) w b))
        ((1 / 2 : ℂ) * ∑ b' : GaloisField 2 2,
        gf4Pairing hα (e (p, c) w) b' * ψ.ofLp (Function.update (e (p, c)) w b')) =
      ∑ b : GaloisField 2 2, ∑ b' : GaloisField 2 2,
        (((1 / 2 : ℂ) * gf4Pairing hα b c) * ((1 / 2 : ℂ) * gf4Pairing hα c b')) *
          inner ℂ (ψ.ofLp (e (p, b))) (ψ.ofLp (e (p, b'))) := fun c ↦ by
    simp only [hew, hupd, RCLike.inner_apply, map_sum, map_mul, hhalf,
      gf4Pairing_conj hα, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [gf4Pairing_symm hα c b]; ring
  simp_rw [hslice]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  have hb' : ∀ b' : GaloisField 2 2, (∑ c : GaloisField 2 2, (((1 / 2 : ℂ) * gf4Pairing hα b c) *
      ((1 / 2 : ℂ) * gf4Pairing hα c b')) *
      inner ℂ (ψ.ofLp (e (p, b))) (ψ.ofLp (e (p, b')))) =
      (if b = b' then (1 : ℂ) else 0) *
        inner ℂ (ψ.ofLp (e (p, b))) (ψ.ofLp (e (p, b'))) := fun b' ↦ by
    rw [← Finset.sum_mul, gf4H_sum_mul hα b b']
  simp_rw [hb']
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul]

/-- Additive discrete Fourier transform (`DFT` / `H ⊗ H`) on ququart wire `w : Fin n` of the
`n`-ququart Hilbert space `EuclideanSpace ℂ (Fin n → GaloisField 2 2)`. -/
noncomputable def gf4WireDFT {n : ℕ} {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) (w : Fin n) :
    EuclideanSpace ℂ (Fin n → GaloisField 2 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin n → GaloisField 2 2) where
  toFun ψ := WithLp.toLp 2 fun v : Fin n → GaloisField 2 2 ↦
    (1 / 2 : ℂ) * ∑ b : GaloisField 2 2, gf4Pairing hα (v w) b * ψ.ofLp (Function.update v w b)
  invFun ψ := WithLp.toLp 2 fun v : Fin n → GaloisField 2 2 ↦
    (1 / 2 : ℂ) * ∑ b : GaloisField 2 2, gf4Pairing hα (v w) b * ψ.ofLp (Function.update v w b)
  map_add' ψ φ := by ext v; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext v; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
  left_inv ψ := by simpa only [Function.update_self] using gf4WireDFT_involutive hα w ψ
  right_inv ψ := by simpa only [Function.update_self] using gf4WireDFT_involutive hα w ψ
  norm_map' := gf4WireDFT_norm_map hα w

/-- Additive discrete Fourier transform (`DFT`) on wire `2` of a 3-ququart register. -/
noncomputable abbrev gf4Wire2DFT {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    EuclideanSpace ℂ (Fin 3 → GaloisField 2 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin 3 → GaloisField 2 2) := gf4WireDFT hα 2

/-- Additive discrete Fourier transform (`DFT`) on wire `3` of a 4-ququart register. -/
noncomputable abbrev gf4Wire3DFT {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    EuclideanSpace ℂ (Fin 4 → GaloisField 2 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin 4 → GaloisField 2 2) := gf4WireDFT hα 3

private lemma update_wire_eq_iff {n : ℕ} {F : Type*} (v v₀ : Fin n → F) (w : Fin n) (b : F) :
    Function.update v w b = v₀ ↔ (b = v₀ w ∧ ∀ i : Fin n, i ≠ w → v i = v₀ i) :=
  ⟨fun h ↦ ⟨by simpa using congrFun h w,
      fun i hi ↦ by simpa [Function.update_of_ne hi] using congrFun h i⟩,
   fun ⟨hb, hrest⟩ ↦ by subst hb; ext i; by_cases hi : i = w <;> simp [hi, hrest]⟩

private lemma eq_update_wire_iff {n : ℕ} {F : Type*} (v v₀ : Fin n → F) (w : Fin n) (b : F) :
    v = Function.update v₀ w b ↔ (v w = b ∧ ∀ i : Fin n, i ≠ w → v i = v₀ i) :=
  ⟨fun h ↦ ⟨by simpa using congrFun h w,
      fun i hi ↦ by simpa [Function.update_of_ne hi] using congrFun h i⟩,
   fun ⟨hb, hrest⟩ ↦ by subst hb; ext i; by_cases hi : i = w <;> simp [hi, hrest]⟩

private lemma gf4WireDFT_single_zero {n : ℕ} {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (w : Fin n) (v₀ : Fin n → GaloisField 2 2) (hv₀ : v₀ w = 0) :
    gf4WireDFT hα w (EuclideanSpace.single v₀ (1 : ℂ)) =
      (1 / 2 : ℂ) • ∑ b : GaloisField 2 2,
        EuclideanSpace.single (Function.update v₀ w b) (1 : ℂ) := by
  ext v; change (1 / 2 : ℂ) * ∑ b : GaloisField 2 2, gf4Pairing hα (v w) b *
      (EuclideanSpace.single v₀ (1 : ℂ)).ofLp (Function.update v w b) =
    ((1 / 2 : ℂ) • ∑ b : GaloisField 2 2,
      EuclideanSpace.single (Function.update v₀ w b) (1 : ℂ)).ofLp v
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply,
    mul_ite, mul_one, mul_zero]
  simp_rw [update_wire_eq_iff v v₀ w, eq_update_wire_iff v v₀ w, hv₀]
  congr 1; by_cases hp : ∀ i : Fin n, i ≠ w → v i = v₀ i
  · have hcond : (∀ i : Fin n, i ≠ w → v i = v₀ i) ↔ True := iff_true_intro hp
    have h1 : (∑ b : GaloisField 2 2, if b = 0 ∧ ∀ i : Fin n, i ≠ w → v i = v₀ i then
        gf4Pairing hα (v w) b else 0) =
        ∑ b : GaloisField 2 2, if b = 0 then gf4Pairing hα (v w) b else 0 :=
      Finset.sum_congr rfl fun b _ ↦ by simp only [hcond, and_true]
    have h2 : (∑ b : GaloisField 2 2, if v w = b ∧ ∀ i : Fin n, i ≠ w → v i = v₀ i then
        (1 : ℂ) else 0) = ∑ b : GaloisField 2 2, if v w = b then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun b _ ↦ by simp only [hcond, and_true]
    rw [h1, h2, Finset.sum_ite_eq', Finset.sum_ite_eq]; simp [gf4Pairing_zero_right]
  · simp [hp]

/-- 4-ququart support vector produced by Figure 9 (`img/3_1_3_4_code.pdf`) at DFT index `b`. -/
noncomputable def gf4Fig9Map (α a b : GaloisField 2 2) : Fin 4 → GaloisField 2 2 :=
  controlledMulUpdate 3 2 1 <| controlledMulUpdate 3 1 (α ^ 2) <|
    controlledMulUpdate 3 0 α <| controlledMulUpdate 1 2 (α ^ 2) <|
    controlledMulUpdate 0 2 α ![a, 0, 0, b]
/-- Coordinate evaluation of `gf4Fig9Map α a b`: `![a + α * b, α ^ 2 * b, α * a + b, b]`. -/
theorem gf4Fig9Map_eq_vec (α a b : GaloisField 2 2) :
    gf4Fig9Map α a b = ![a + α * b, α ^ 2 * b, α * a + b, b] := by
  ext i; fin_cases i <;> simp [gf4Fig9Map, controlledMulUpdate_def, Function.update_of_ne]

/-- 4-ququart unitary circuit drawn in Figure 9 (`img/3_1_3_4_code.pdf`). -/
noncomputable def gf4Fig9Unitary {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    EuclideanSpace ℂ (Fin 4 → GaloisField 2 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin 4 → GaloisField 2 2) :=
  (controlledMulUnitary 0 2 α (by decide)).trans <| (gf4Wire3DFT hα).trans <|
    (controlledMulUnitary 1 2 (α ^ 2) (by decide)).trans <|
    (controlledMulUnitary 3 0 α (by decide)).trans <|
    (controlledMulUnitary 3 1 (α ^ 2) (by decide)).trans <|
    controlledMulUnitary 3 2 1 (by decide)

/-- 4-ququart output state prepared by Figure 9 (`img/3_1_3_4_code.pdf`) on `|![a, 0, 0, 0]⟩`. -/
noncomputable def gf4Fig9State (α a : GaloisField 2 2) :
    EuclideanSpace ℂ (Fin 4 → GaloisField 2 2) :=
  (1 / 2 : ℂ) • ∑ b : GaloisField 2 2, EuclideanSpace.single (gf4Fig9Map α a b) (1 : ℂ)

/-- Action of Figure 9's 4-ququart circuit `gf4Fig9Unitary hα` on `|![a, 0, 0, 0]⟩`. -/
theorem gf4Fig9Unitary_ket {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) (a : GaloisField 2 2) :
    gf4Fig9Unitary hα (EuclideanSpace.single (![a, 0, 0, 0] : Fin 4 → GaloisField 2 2) (1 : ℂ)) =
      gf4Fig9State α a := by
  have hstep1 : controlledMulUpdate 0 2 α (![a, 0, 0, 0] : Fin 4 → GaloisField 2 2) =
      ![a, 0, α * a, 0] := by ext i; fin_cases i <;> simp [controlledMulUpdate_def]
  have hupd3 : ∀ b : GaloisField 2 2,
      Function.update (![a, 0, α * a, 0] : Fin 4 → GaloisField 2 2) 3 b =
        ![a, 0, α * a, b] := fun b ↦ by ext i; fin_cases i <;> simp
  have hstep2 : ∀ b : GaloisField 2 2,
      controlledMulUpdate 1 2 (α ^ 2) (![a, 0, α * a, b] : Fin 4 → GaloisField 2 2) =
        ![a, 0, α * a, b] := fun b ↦ by ext i; fin_cases i <;> simp [controlledMulUpdate_def]
  rw [gf4Fig9Unitary, LinearIsometryEquiv.trans_apply, controlledMulUnitary_ket, hstep1,
    LinearIsometryEquiv.trans_apply, gf4WireDFT_single_zero hα 3 _ rfl, map_smul, map_sum,
    gf4Fig9State]
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hupd3 b, LinearIsometryEquiv.trans_apply, controlledMulUnitary_ket, hstep2 b]
  simp only [LinearIsometryEquiv.trans_apply, controlledMulUnitary_ket]
  congr 1; rw [gf4Fig9Map_eq_vec]; ext i; fin_cases i <;> simp [controlledMulUpdate_def]

/-- CSS `X`-stabilizer shift `v ↦ v + ![α, α ^ 2, 1, 0]` on wires `(0, 1, 2)`. -/
noncomputable def gf4XStab4Op (α : GaloisField 2 2) :
    EuclideanSpace ℂ (Fin 4 → GaloisField 2 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin 4 → GaloisField 2 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight (![α, α ^ 2, 1, 0] : Fin 4 → _))
/-- Action of `gf4XStab4Op α` on a 4-ququart basis ket. -/
@[simp, grind =]
theorem gf4XStab4Op_ket (α : GaloisField 2 2) (v : Fin 4 → GaloisField 2 2) :
    gf4XStab4Op α (EuclideanSpace.single v (1 : ℂ)) =
      EuclideanSpace.single (v + ![α, α ^ 2, 1, 0]) (1 : ℂ) := by
  rw [gf4XStab4Op, EuclideanSpace.piLpCongrLeft_single]; rfl

/-- CSS `X`-stabilizer shift `v ↦ v + ![α, α ^ 2, 1]` on the 3-ququart register. -/
noncomputable def gf4XStab3Op (α : GaloisField 2 2) :
    EuclideanSpace ℂ (Fin 3 → GaloisField 2 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin 3 → GaloisField 2 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight (![α, α ^ 2, 1] : Fin 3 → _))
/-- Action of `gf4XStab3Op α` on a 3-ququart basis ket. -/
@[simp, grind =]
theorem gf4XStab3Op_ket (α : GaloisField 2 2) (v : Fin 3 → GaloisField 2 2) :
    gf4XStab3Op α (EuclideanSpace.single v (1 : ℂ)) =
      EuclideanSpace.single (v + ![α, α ^ 2, 1]) (1 : ℂ) := by
  rw [gf4XStab3Op, EuclideanSpace.piLpCongrLeft_single]; rfl

/-- Repaired 3-ququart CSS codeword map for the `[[3, 1, 2]]_4` QRS code over `GaloisField 2 2`. -/
noncomputable def gf4EncoderMap (α a b : GaloisField 2 2) : Fin 3 → GaloisField 2 2 :=
  controlledMulUpdate 1 2 1 <| controlledMulUpdate 0 2 α <|
    controlledMulUpdate 2 1 (α ^ 2) <| controlledMulUpdate 2 0 α ![a, 0, b]

/-- Coordinate evaluation of `gf4EncoderMap α a b`: `![a + α * b, α ^ 2 * b, α * a + b]`. -/
theorem gf4EncoderMap_eq_vec (α a b : GaloisField 2 2) :
    gf4EncoderMap α a b = ![a + α * b, α ^ 2 * b, α * a + b] := by
  ext i; fin_cases i
  · simp [gf4EncoderMap, controlledMulUpdate_def]
  · simp [gf4EncoderMap, controlledMulUpdate_def]
  · simp only [gf4EncoderMap, controlledMulUpdate_def, Fin.isValue, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zero_add, one_mul]
    calc b + α * (a + α * b) + α ^ 2 * b = α * a + (1 + α ^ 2 + α ^ 2) * b := by ring
      _ = α * a + b := by rw [add_assoc 1, CharTwo.add_self_eq_zero (α ^ 2), add_zero, one_mul]

/-- `gf4EncoderMap α a b` decomposes as `a • ![1, 0, α] + b • ![α, α ^ 2, 1]`. -/
theorem gf4EncoderMap_eq_span (α a b : GaloisField 2 2) :
    gf4EncoderMap α a b = a • ![1, 0, α] + b • ![α, α ^ 2, 1] := by
  rw [gf4EncoderMap_eq_vec]; ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

/-- Every support vector `gf4EncoderMap α a b` satisfies `(gf4ParityCheckMatrix α) *ᵥ v = 0`. -/
theorem gf4EncoderMap_parityCheck {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (a b : GaloisField 2 2) : (gf4ParityCheckMatrix α).mulVec (gf4EncoderMap α a b) = 0 := by
  rw [gf4EncoderMap_eq_vec]; ext i; fin_cases i
  simp only [gf4ParityCheckMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change α * (a + α * b) + α ^ 2 * (α ^ 2 * b) + 1 * (α * a + b) = 0
  calc α * (a + α * b) + α ^ 2 * (α ^ 2 * b) + 1 * (α * a + b)
      = (α * a + α * a) + (α ^ 2 + α ^ 3 * α + 1) * b := by ring
    _ = 0 := by
      rw [CharTwo.add_self_eq_zero (α * a), gf4_cube_of_root hα, one_mul, hα, zero_mul, add_zero]

/-- Every support vector `gf4EncoderMap α a b` lies in the `[3, 2, 2]_4` code `gf4LinearCode α`. -/
theorem gf4EncoderMap_mem_gf4LinearCode {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (a b : GaloisField 2 2) : gf4EncoderMap α a b ∈ gf4LinearCode α := by
  rw [gf4LinearCode_eq_checkedBy α, Matrix.mem_checkedBy_iff]
  exact gf4EncoderMap_parityCheck hα a b

/-- **Figure 9 Uncomputation Erratum (`img/3_1_3_4_code.pdf`)**: Figure 9's 4-ququart circuit
places `gf4EncoderMap α a b ∈ gf4LinearCode α` on wires `(0, 1, 2)` while leaving wire `3` in `|b⟩`
(`gf4Fig9Map α a 1 3 = 1 ≠ 0`), so `gf4XStab4Op α` maps `gf4Fig9State α a` to an orthogonal state.
-/
theorem erratum_appB_fig9_uncomputation {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (a b : GaloisField 2 2) :
    (fun i : Fin 3 ↦ gf4Fig9Map α a b i.castSucc) = gf4EncoderMap α a b ∧
      (fun i : Fin 3 ↦ gf4Fig9Map α a b i.castSucc) ∈ gf4LinearCode α ∧
      gf4Fig9Map α a 1 3 = 1 ∧ gf4Fig9Map α a 1 3 ≠ 0 ∧
      ⟪gf4Fig9State α a, gf4XStab4Op α (gf4Fig9State α a)⟫_ℂ = 0 := by
  have hprefix : (fun i : Fin 3 ↦ gf4Fig9Map α a b i.castSucc) = gf4EncoderMap α a b := by
    rw [gf4Fig9Map_eq_vec, gf4EncoderMap_eq_vec]; ext i; fin_cases i <;> rfl
  have hwire3 : gf4Fig9Map α a 1 3 = 1 := by rw [gf4Fig9Map_eq_vec]; rfl
  have horth : ⟪gf4Fig9State α a, gf4XStab4Op α (gf4Fig9State α a)⟫_ℂ = 0 := by
    rw [gf4Fig9State, map_smul, map_sum, inner_smul_left, inner_smul_right, sum_inner]
    have hsum : (∑ b₁ : GaloisField 2 2, inner ℂ (EuclideanSpace.single (gf4Fig9Map α a b₁)
        (1 : ℂ)) (∑ b₂ : GaloisField 2 2, gf4XStab4Op α (EuclideanSpace.single
          (gf4Fig9Map α a b₂) (1 : ℂ)))) = 0 := by
      refine Finset.sum_eq_zero fun b₁ _ ↦ ?_
      rw [inner_sum]; refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
      rw [gf4XStab4Op_ket, EuclideanSpace.inner_single_left, PiLp.single_apply]
      have hne : gf4Fig9Map α a b₁ ≠ gf4Fig9Map α a b₂ + ![α, α ^ 2, 1, 0] := by
        intro heq; have h0 := congrFun heq 0; have h3 := congrFun heq 3
        rw [gf4Fig9Map_eq_vec, gf4Fig9Map_eq_vec] at h0 h3
        have hb : b₁ = b₂ := by simpa using h3
        subst hb; have h0' : a + α * b₁ = a + α * b₁ + α := by simpa using h0
        have hα0 : α = 0 := by
          calc α = (a + α * b₁ + α) + (a + α * b₁) := by
                rw [add_comm (a + α * b₁) α, add_assoc α (a + α * b₁),
                  CharTwo.add_self_eq_zero, add_zero]
            _ = 0 := by rw [← h0', CharTwo.add_self_eq_zero]
        exact (gf4_ne_zero_and_one hα).1 hα0
      simp only [hne, ↓reduceIte, mul_zero]
    rw [hsum, mul_zero, mul_zero]
  exact ⟨hprefix, hprefix ▸ gf4EncoderMap_mem_gf4LinearCode hα a b, hwire3, one_ne_zero, horth⟩

/-- 4-ququart repair of Figure 9 obtained by appending `Cα(1 → 3)` to uncompute wire `3` to `|0⟩`.
-/
noncomputable def gf4Fig9RepairedUnitary {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    EuclideanSpace ℂ (Fin 4 → GaloisField 2 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin 4 → GaloisField 2 2) :=
  (gf4Fig9Unitary hα).trans (controlledMulUnitary 1 3 α (by decide))

/-- Uncomputed 4-ququart output state `(1 / 2) • ∑ b, |![a + α * b, α ^ 2 * b, α * a + b, 0]⟩`. -/
noncomputable def gf4Fig9RepairedState (α a : GaloisField 2 2) :
    EuclideanSpace ℂ (Fin 4 → GaloisField 2 2) :=
  (1 / 2 : ℂ) • ∑ b : GaloisField 2 2,
    EuclideanSpace.single (![a + α * b, α ^ 2 * b, α * a + b, 0] : Fin 4 → GaloisField 2 2) (1 : ℂ)

/-- `gf4Fig9RepairedUnitary hα` maps `|![a, 0, 0, 0]⟩` to `gf4Fig9RepairedState α a`. -/
theorem gf4Fig9RepairedUnitary_ket {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (a : GaloisField 2 2) : gf4Fig9RepairedUnitary hα
      (EuclideanSpace.single (![a, 0, 0, 0] : Fin 4 → GaloisField 2 2) (1 : ℂ)) =
      gf4Fig9RepairedState α a := by
  rw [gf4Fig9RepairedUnitary, LinearIsometryEquiv.trans_apply, gf4Fig9Unitary_ket, gf4Fig9State,
    map_smul, map_sum, gf4Fig9RepairedState]
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [controlledMulUnitary_ket]; congr 1; rw [gf4Fig9Map_eq_vec]; ext i; fin_cases i
  · simp [controlledMulUpdate_def]
  · simp [controlledMulUpdate_def]
  · simp [controlledMulUpdate_def]
  · simp only [controlledMulUpdate_def, Fin.isValue, Matrix.cons_val_three, Matrix.cons_val_one]
    calc b + α * (α ^ 2 * b) = (1 + α ^ 3) * b := by ring
      _ = 0 := by rw [gf4_cube_of_root hα, CharTwo.add_self_eq_zero, zero_mul]

/-- `gf4Fig9RepairedState α a` is invariant under the 3-wire CSS `X`-stabilizer `gf4XStab4Op α`. -/
theorem gf4Fig9RepairedState_xStab {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (a : GaloisField 2 2) :
    gf4XStab4Op α (gf4Fig9RepairedState α a) = gf4Fig9RepairedState α a ∧
      ⟪gf4Fig9RepairedState α a, gf4XStab4Op α (gf4Fig9RepairedState α a)⟫_ℂ = 1 := by
  have hinv : gf4XStab4Op α (gf4Fig9RepairedState α a) = gf4Fig9RepairedState α a := by
    rw [gf4Fig9RepairedState, map_smul, map_sum]; congr 1
    have hshift : (∑ b : GaloisField 2 2, gf4XStab4Op α (EuclideanSpace.single
        (![a + α * b, α ^ 2 * b, α * a + b, 0] : Fin 4 → GaloisField 2 2) (1 : ℂ))) =
        ∑ b : GaloisField 2 2, EuclideanSpace.single
          (![a + α * (b + 1), α ^ 2 * (b + 1), α * a + (b + 1), 0] :
            Fin 4 → GaloisField 2 2) (1 : ℂ) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [gf4XStab4Op_ket]; congr 1; ext i; fin_cases i <;> simp <;> ring
    rw [hshift]; exact Equiv.sum_comp (Equiv.addRight (1 : GaloisField 2 2))
      (fun b ↦ EuclideanSpace.single
        (![a + α * b, α ^ 2 * b, α * a + b, 0] : Fin 4 → GaloisField 2 2) (1 : ℂ))
  have hnorm : ⟪gf4Fig9RepairedState α a, gf4Fig9RepairedState α a⟫_ℂ = 1 := by
    rw [← gf4Fig9RepairedUnitary_ket hα a, LinearIsometryEquiv.inner_map_map,
      EuclideanSpace.inner_single_left]; simp
  exact ⟨hinv, by rw [hinv, hnorm]⟩

/-- Ancilla-free 3-ququart unitary encoder built from `DFT(2)` and `C1`, `Cα`, `Cα²` gates. -/
noncomputable def gf4EncoderUnitary {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0) :
    EuclideanSpace ℂ (Fin 3 → GaloisField 2 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin 3 → GaloisField 2 2) :=
  (gf4Wire2DFT hα).trans <| (controlledMulUnitary 2 0 α (by decide)).trans <|
    (controlledMulUnitary 2 1 (α ^ 2) (by decide)).trans <|
    (controlledMulUnitary 0 2 α (by decide)).trans <|
    controlledMulUnitary 1 2 1 (by decide)

/-- Encoded 3-ququart logical CSS state `|ā⟩` for `a : GaloisField 2 2`. -/
noncomputable def gf4EncodedState (α a : GaloisField 2 2) :
    EuclideanSpace ℂ (Fin 3 → GaloisField 2 2) :=
  (1 / 2 : ℂ) • ∑ b : GaloisField 2 2, EuclideanSpace.single (gf4EncoderMap α a b) (1 : ℂ)

/-- Action of `gf4EncoderUnitary hα` on `|![a, 0, 0]⟩`, producing `gf4EncodedState α a`. -/
theorem gf4EncoderUnitary_ket {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (a : GaloisField 2 2) : gf4EncoderUnitary hα
      (EuclideanSpace.single (![a, 0, 0] : Fin 3 → GaloisField 2 2) (1 : ℂ)) =
      gf4EncodedState α a := by
  rw [gf4EncoderUnitary, LinearIsometryEquiv.trans_apply, gf4WireDFT_single_zero hα 2 _ rfl,
    map_smul, map_sum, gf4EncodedState]; congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hupd : Function.update (![a, 0, 0] : Fin 3 → GaloisField 2 2) 2 b = ![a, 0, b] := by
    ext i; fin_cases i <;> simp
  rw [hupd]; simp only [LinearIsometryEquiv.trans_apply, controlledMulUnitary_ket]; rfl

/-- Normalization `⟪gf4EncodedState α a, gf4EncodedState α a⟫_ℂ = 1`. -/
theorem gf4EncodedState_inner_self {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (a : GaloisField 2 2) : ⟪gf4EncodedState α a, gf4EncodedState α a⟫_ℂ = 1 := by
  rw [← gf4EncoderUnitary_ket hα a, LinearIsometryEquiv.inner_map_map,
    EuclideanSpace.inner_single_left]; simp

/-- Mutual orthogonality `⟪gf4EncodedState α a₁, gf4EncodedState α a₂⟫_ℂ = 0` for `a₁ ≠ a₂`. -/
theorem gf4EncodedState_inner_ne {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    {a₁ a₂ : GaloisField 2 2} (hne : a₁ ≠ a₂) :
    ⟪gf4EncodedState α a₁, gf4EncodedState α a₂⟫_ℂ = 0 := by
  rw [← gf4EncoderUnitary_ket hα a₁, ← gf4EncoderUnitary_ket hα a₂,
    LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left]
  have hvec : (![a₁, 0, 0] : Fin 3 → GaloisField 2 2) ≠ ![a₂, 0, 0] :=
    fun h ↦ hne (by simpa using congrFun h 0)
  simp [hvec.symm]

/-- `gf4EncodedState α a` is invariant under the CSS `X`-stabilizer `gf4XStab3Op α`. -/
theorem gf4EncodedState_xStab {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (a : GaloisField 2 2) :
    gf4XStab3Op α (gf4EncodedState α a) = gf4EncodedState α a ∧
      ⟪gf4EncodedState α a, gf4XStab3Op α (gf4EncodedState α a)⟫_ℂ = 1 := by
  have hinv : gf4XStab3Op α (gf4EncodedState α a) = gf4EncodedState α a := by
    rw [gf4EncodedState, map_smul, map_sum]; congr 1
    have hshift : (∑ b : GaloisField 2 2,
        gf4XStab3Op α (EuclideanSpace.single (gf4EncoderMap α a b) (1 : ℂ))) =
        ∑ b : GaloisField 2 2, EuclideanSpace.single (gf4EncoderMap α a (b + 1)) (1 : ℂ) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [gf4XStab3Op_ket, gf4EncoderMap_eq_vec, gf4EncoderMap_eq_vec]
      congr 1; ext i; fin_cases i <;> simp <;> ring
    rw [hshift]; exact Equiv.sum_comp (Equiv.addRight (1 : GaloisField 2 2))
      (fun b ↦ EuclideanSpace.single (gf4EncoderMap α a b) (1 : ℂ))
  exact ⟨hinv, by rw [hinv, gf4EncodedState_inner_self hα a]⟩

private lemma exists_smul_of_mem_gf4Dual {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    {v : Fin 3 → GaloisField 2 2} (hv : v ∈ Submodule.euclideanDual (gf4LinearCode α)) :
    ∃ c : GaloisField 2 2, v = c • (![α, α ^ 2, 1] : Fin 3 → GaloisField 2 2) := by
  rw [(gf4_css_code_parameters hα).2.2.1, Matrix.mem_generatedBy_iff] at hv
  obtain ⟨a, rfl⟩ := hv
  refine ⟨a 0, ?_⟩
  ext i; fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, gf4ParityCheckMatrix_apply, smul_eq_mul]

/-- `gf4Fig9RepairedState α a` is invariant under every dual-code CSS `X`-stabilizer shift
`Fin.snoc v 0` for `v ∈ Submodule.euclideanDual (gf4LinearCode α)`. -/
theorem gf4Fig9RepairedState_xStab_of_mem_dual {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (a : GaloisField 2 2) {v : Fin 3 → GaloisField 2 2}
    (hv : v ∈ Submodule.euclideanDual (gf4LinearCode α)) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight (Fin.snoc v (0 : GaloisField 2 2)))
        (gf4Fig9RepairedState α a) = gf4Fig9RepairedState α a := by
  obtain ⟨c, rfl⟩ := exists_smul_of_mem_gf4Dual hα hv
  rw [gf4Fig9RepairedState, map_smul, map_sum]; congr 1
  have hshift : (∑ b : GaloisField 2 2, LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.addRight (Fin.snoc (c • (![α, α ^ 2, 1] : Fin 3 → GaloisField 2 2)) 0))
      (EuclideanSpace.single
        (![a + α * b, α ^ 2 * b, α * a + b, 0] : Fin 4 → GaloisField 2 2) (1 : ℂ))) =
      ∑ b : GaloisField 2 2, EuclideanSpace.single
        (![a + α * (b + c), α ^ 2 * (b + c), α * a + (b + c), 0] :
          Fin 4 → GaloisField 2 2) (1 : ℂ) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [EuclideanSpace.piLpCongrLeft_single]; congr 1
    ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring
  rw [hshift]
  exact Equiv.sum_comp (Equiv.addRight c) (fun b ↦ EuclideanSpace.single
    (![a + α * b, α ^ 2 * b, α * a + b, 0] : Fin 4 → GaloisField 2 2) (1 : ℂ))

/-- `gf4EncodedState α a` is invariant under every dual-code CSS `X`-stabilizer shift
`v ∈ Submodule.euclideanDual (gf4LinearCode α)` over `GF(4)`. -/
theorem gf4EncodedState_xStab_of_mem_dual {α : GaloisField 2 2} (hα : α ^ 2 + α + 1 = 0)
    (a : GaloisField 2 2) {v : Fin 3 → GaloisField 2 2}
    (hv : v ∈ Submodule.euclideanDual (gf4LinearCode α)) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight v) (gf4EncodedState α a) =
      gf4EncodedState α a := by
  obtain ⟨c, rfl⟩ := exists_smul_of_mem_gf4Dual hα hv
  rw [gf4EncodedState, map_smul, map_sum]; congr 1
  have hshift : (∑ b : GaloisField 2 2, LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.addRight (c • (![α, α ^ 2, 1] : Fin 3 → GaloisField 2 2)))
      (EuclideanSpace.single (gf4EncoderMap α a b) (1 : ℂ))) =
      ∑ b : GaloisField 2 2, EuclideanSpace.single (gf4EncoderMap α a (b + c)) (1 : ℂ) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [EuclideanSpace.piLpCongrLeft_single, gf4EncoderMap_eq_vec, gf4EncoderMap_eq_vec]
    congr 1; ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring
  rw [hshift]
  exact Equiv.sum_comp (Equiv.addRight c)
    (fun b ↦ EuclideanSpace.single (gf4EncoderMap α a b) (1 : ℂ))

/-- Unconditional Appendix B witness instantiated on `gf4Alpha : GaloisField 2 2`, verifying the
`[3, 2, 2]_4` / `[[3, 1, 2]]_4` CSS code parameters, the `2, 3, 3` `CX` counts of `C1, Cα, Cα²`,
Figure 9's uncomputation erratum, and orthonormal `X`-stabilized encoding. -/
theorem gf4_appendixB_witness :
    let C := gf4LinearCode gf4Alpha
    Module.finrank (GaloisField 2 2) C = 2 ∧
      Submodule.euclideanDual C ≤ C ∧
      (C : Set (Fin 3 → GaloisField 2 2)).hammingMinDist = 2 ∧
      QuantumInformation.countCX (gf2MulCircuit (gf4Basis gf4Alpha_spec.1) 1) = 2 ∧
      QuantumInformation.countCX (gf2MulCircuit (gf4Basis gf4Alpha_spec.1) gf4Alpha) = 3 ∧
      QuantumInformation.countCX (gf2MulCircuit (gf4Basis gf4Alpha_spec.1) (gf4Alpha ^ 2)) = 3 ∧
      ⟪gf4Fig9State gf4Alpha 1, gf4XStab4Op gf4Alpha (gf4Fig9State gf4Alpha 1)⟫_ℂ = 0 ∧
      ⟪gf4EncodedState gf4Alpha 0, gf4EncodedState gf4Alpha 1⟫_ℂ = 0 ∧
      ⟪gf4EncodedState gf4Alpha 0, gf4XStab3Op gf4Alpha (gf4EncodedState gf4Alpha 0)⟫_ℂ = 1 := by
  obtain ⟨hdim, _, _, hcss, _, hdist⟩ := gf4_css_code_parameters gf4Alpha_spec.1
  exact ⟨hdim, hcss, hdist, gf4_c1_countCX gf4Alpha_spec.1, gf4_ca_countCX gf4Alpha_spec.1,
    gf4_ca2_countCX gf4Alpha_spec.1,
    (erratum_appB_fig9_uncomputation gf4Alpha_spec.1 1 0).2.2.2.2,
    gf4EncodedState_inner_ne gf4Alpha_spec.1 zero_ne_one,
    (gf4EncodedState_xStab gf4Alpha_spec.1 0).2⟩

end GF4ThreeQuquartEncoder

end Papers.arxiv_2206_03712
