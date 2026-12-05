module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmita Samanta, Arpita Maitra, Shion
   Samadder Chaudhury, "Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption",
   arXiv:2203.10888, https://arxiv.org/abs/2203.10888. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import PaperLib.InformationTheory.Coding.CSSCode

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CSS-Code Quantum Secret Sharing and Steane 7-Qubit Example

This module formalizes the Calderbank–Shor–Steane (CSS) quantum secret sharing scheme used in the
Fully Quantum QCP-ABE protocol of Samanta, Maitra, and Samadder Chaudhury,
*"Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption"* (`arXiv:2203.10888`,
`main.tex:299-337, 411-434, 454-471`).

We build directly on `InformationTheory.CSSCode` and `InformationTheory.steaneCSSCode` from
`PaperLib.InformationTheory.Coding.CSSCode`, together with `AccessStructure`, `pureState`,
`partialTraceRight`, `POVM`, and `traceDistance` from `CslibFrontier`.

For any binary CSS code `Q` (`Q.xStabilizer ≤ Q.zCode`) and nontrivial logical `X` representative
`xBar ∈ Q.zCode \ Q.xStabilizer`, we construct the normalized orthogonal logical states `|0⟩_L`
and `|1⟩_L`, define the induced monotone CSS access structure (`al` is authorized iff it supports
a logical `Z` vector `z ∈ Q.xCode` with `z ⬝ᵥ xBar = 1`), and prove:

1. **Authorized reconstruction (`Z`-basis XOR)**: every authorized attribute set `al` admits an
   explicit diagonal projective POVM on the `al`-qubits (measuring a minimal logical-`Z` support
   `T ⊆ al` in the `Z` basis and XORing the outcomes) that recovers the encoded bit `b ∈ Bool`
   with probability `1`.
2. **Unauthorized information-theoretic secrecy**: for every unauthorized attribute set `al`, the
   reduced density matrices of `|0⟩_L` and `|1⟩_L` on `al` are identically equal
   (`cssReducedDensity Q xBar al false = cssReducedDensity Q xBar al true`), so no POVM on `al`
   can distinguish `|0⟩_L` from `|1⟩_L` with probability greater than `1/2`.
3. **Steane 7-qubit example (`main.tex:304-337`)**: verifies that the matrices `G` and `G₁` in
   `main.tex:306-320` generate `steaneCSSCode.zCode` and `steaneCSSCode.xStabilizer`, that
   `{2, 4, 6}` (0-indexed `{1, 3, 5}`) is a valid authorized reconstruction set (and suffices for
   supersets such as `{2, 4, 6, 5, 7}`), while every subset of size `≤ 2` is unauthorized. We also
   document and prove the coordinate-permutation discrepancy between `G₁` (`main.tex:315-320`) and
   the explicit 8-ket expansion (`main.tex:324-331`), exhibiting the exact `Fin 7` permutation
   relating them and verifying that `{2, 4, 6}` works on both.

## Main definitions

* `Papers.arxiv_2203_10888.cssLogicalState`: normalized logical CSS states `|0⟩_L`, `|1⟩_L`.
* `Papers.arxiv_2203_10888.cssAccessStructure`: monotone access structure of a binary CSS code.
* `Papers.arxiv_2203_10888.cssReducedDensity`: reduced density matrix of `|b⟩_L` on `al`.
* `Papers.arxiv_2203_10888.cssXorPOVM`: projective `Z`-basis XOR measurement on `T ⊆ al`.
* `Papers.arxiv_2203_10888.paperSteaneG`, `paperSteaneG1`, `paperKet0Words`: Section 3 Steane
  matrices and explicit ket words.

## Main results

* `Papers.arxiv_2203_10888.cssXorPOVM_measureDensity_eq_pure`: probability-1 bit reconstruction
  for authorized coalitions.
* `Papers.arxiv_2203_10888.cssReducedDensity_eq_of_not_authorized`: exact reduced-state
  equality for unauthorized coalitions.
* `Papers.arxiv_2203_10888.css_authorized_iff_exists_exact_povm`: exact characterization of
  authorized attribute sets in terms of quantum recovery POVMs.
* `Papers.arxiv_2203_10888.steane_authorized_246`,
  `Papers.arxiv_2203_10888.steane_not_authorized_of_card_le_two`, and
  `Papers.arxiv_2203_10888.paperKet0_not_mem_rowSpan_G1`: Steane verification and Section 3 note.
-/

public section

namespace Papers.arxiv_2203_10888

open Cslib.Crypto.Protocols.SecretSharing Cslib.Quantum InformationTheory Matrix
open scoped ComplexOrder

section GeneralCSS

variable {mX mZ ι : Type*} [Fintype mX] [Fintype mZ] [Fintype ι] [DecidableEq ι]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

omit [Fintype ι] [DecidableEq ι] in
private lemma zmod2_vec_add_self (v : ι → ZMod 2) : v + v = 0 := by
  ext i; exact zmod2_add_self (v i)

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-- The finite set of `X`-stabilizer codewords `C₁ = Q.xStabilizer` of a binary CSS code. -/
noncomputable def xStabFinset (Q : CSSCode (ZMod 2) mX mZ ι) : Finset (ι → ZMod 2) :=
  @Finset.filter _ (fun c ↦ c ∈ Q.xStabilizer) (Classical.decPred _) Finset.univ

/-- Membership in `xStabFinset Q` is equivalent to membership in `Q.xStabilizer`. -/
@[simp]
theorem mem_xStabFinset_iff (Q : CSSCode (ZMod 2) mX mZ ι) (c : ι → ZMod 2) :
    c ∈ xStabFinset Q ↔ c ∈ Q.xStabilizer := by
  classical
  simp [xStabFinset]

/-- The `X`-stabilizer code always contains `0`, so `(xStabFinset Q).card` is positive. -/
theorem card_xStabFinset_pos (Q : CSSCode (ZMod 2) mX mZ ι) : 0 < (xStabFinset Q).card := by
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  rw [mem_xStabFinset_iff]
  exact Q.xStabilizer.zero_mem

/-- Logical computational basis states `|0⟩_L` (`b = false`) and `|1⟩_L` (`b = true`) of a binary
CSS code `Q` with logical `X` coset representative `xBar ∈ Q.zCode \ Q.xStabilizer`
(`main.tex:299, 324-331, 415-416`). -/
noncomputable def cssLogicalState (Q : CSSCode (ZMod 2) mX mZ ι) (xBar : ι → ZMod 2)
    (b : Bool) : EuclideanSpace ℂ (ι → ZMod 2) :=
  WithLp.toLp 2 fun v ↦
    @ite _ ((if b then v + xBar else v) ∈ Q.xStabilizer) (Classical.propDecidable _)
      ((Real.sqrt (xStabFinset Q).card : ℂ)⁻¹) 0

/-- Coordinatewise amplitude of `cssLogicalState Q xBar b`. -/
theorem cssLogicalState_apply (Q : CSSCode (ZMod 2) mX mZ ι) (xBar : ι → ZMod 2)
    (b : Bool) (v : ι → ZMod 2) :
    (cssLogicalState Q xBar b).ofLp v =
      @ite _ ((if b then v + xBar else v) ∈ Q.xStabilizer) (Classical.propDecidable _)
        ((Real.sqrt (xStabFinset Q).card : ℂ)⁻¹) 0 := by
  rfl

/-- Every CSS logical basis state `|b⟩_L` has unit norm. -/
theorem norm_cssLogicalState (Q : CSSCode (ZMod 2) mX mZ ι) (xBar : ι → ZMod 2) (b : Bool) :
    ‖cssLogicalState Q xBar b‖ = 1 := by
  classical
  have hpos : (0 : ℝ) < (xStabFinset Q).card := Nat.cast_pos.mpr (card_xStabFinset_pos Q)
  have hsq : ‖cssLogicalState Q xBar b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hshift :
        (∑ v : ι → ZMod 2, ‖(cssLogicalState Q xBar b).ofLp v‖ ^ 2) =
        ∑ v : ι → ZMod 2,
          if v ∈ Q.xStabilizer then ‖((Real.sqrt (xStabFinset Q).card : ℂ)⁻¹)‖ ^ 2 else 0 := by
      cases b
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [cssLogicalState_apply, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp
      · rw [← Equiv.sum_comp (Equiv.addRight xBar)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [Equiv.coe_addRight, cssLogicalState_apply, ↓reduceIte, add_assoc,
          zmod2_vec_add_self, add_zero]
        split_ifs <;> simp
    rw [hshift, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun v ↦ v ∈ Q.xStabilizer) = xStabFinset Q := by
      ext v; simp [mem_xStabFinset_iff]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (cssLogicalState Q xBar b)]

/-- When `xBar ∉ Q.xStabilizer`, the logical states `|0⟩_L` and `|1⟩_L` are orthogonal. -/
theorem inner_cssLogicalState_false_true (Q : CSSCode (ZMod 2) mX mZ ι) {xBar : ι → ZMod 2}
    (hxBar : xBar ∉ Q.xStabilizer) :
    inner ℂ (cssLogicalState Q xBar false) (cssLogicalState Q xBar true) = 0 := by
  classical
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  simp only [cssLogicalState_apply, Bool.false_eq_true, ↓reduceIte]
  by_cases hv : v ∈ Q.xStabilizer
  · have hvx : v + xBar ∉ Q.xStabilizer := by
      intro hmem
      have hx : xBar ∈ Q.xStabilizer := by
        have hsub := Q.xStabilizer.add_mem hmem hv
        have heq : (v + xBar) + v = xBar := by
          ext i
          have := zmod2_add_self (v i)
          simp only [Pi.add_apply]
          calc v i + xBar i + v i = (v i + v i) + xBar i := by ring
            _ = 0 + xBar i := by rw [this]
            _ = xBar i := zero_add _
        rwa [heq] at hsub
      exact hxBar hx
    simp [hv, hvx]
  · simp [hv]

/-- Monotone access structure of a binary CSS quantum secret sharing scheme:
a coalition `al` is authorized iff it supports a logical `Z` operator `z ∈ Q.xCode` with
`z ⬝ᵥ xBar = 1` (`main.tex:332, 337, 429`). -/
def cssAccessStructure (Q : CSSCode (ZMod 2) mX mZ ι) (xBar : ι → ZMod 2) :
    AccessStructure ι where
  authorized al := ∃ z ∈ Q.xCode, (∀ i, z i ≠ 0 → i ∈ al) ∧ dotProduct z xBar = 1
  mono := by
    rintro s t hst ⟨z, hz, hsupp, hdot⟩
    exact ⟨z, hz, fun i hi ↦ hst (hsupp i hi), hdot⟩

omit [DecidableEq ι] in
/-- Membership characterization for `cssAccessStructure`. -/
theorem cssAccessStructure_authorized_iff (Q : CSSCode (ZMod 2) mX mZ ι) (xBar : ι → ZMod 2)
    (al : Finset ι) :
    (cssAccessStructure Q xBar).authorized al ↔
      ∃ z ∈ Q.xCode, (∀ i, z i ≠ 0 → i ∈ al) ∧ dotProduct z xBar = 1 :=
  Iff.rfl

omit [DecidableEq ι] in
/-- The empty attribute set is never authorized in a CSS access structure. -/
theorem cssAccessStructure_not_authorized_empty (Q : CSSCode (ZMod 2) mX mZ ι)
    (xBar : ι → ZMod 2) : ¬ (cssAccessStructure Q xBar).authorized ∅ := by
  rintro ⟨z, _, hsupp, hdot⟩
  have hz : z = 0 := by
    ext i
    by_contra hne
    exact Finset.notMem_empty i (hsupp i hne)
  rw [hz, zero_dotProduct] at hdot
  exact zero_ne_one hdot

/-- Canonical coordinate-splitting equivalence `(ι → ZMod 2) ≃ (al → ZMod 2) × (alᶜ → ZMod 2)`. -/
def splitCoordsEquiv (al : Finset ι) :
    (ι → ZMod 2) ≃ (al → ZMod 2) × (↥(alᶜ) → ZMod 2) where
  toFun v := (fun i ↦ v i.1, fun j ↦ v j.1)
  invFun p i := if h : i ∈ al then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩
  left_inv v := by
    ext i
    by_cases h : i ∈ al <;> simp [h]
  right_inv p := by
    ext i
    · simp [i.2]
    · have hni : i.1 ∉ al := Finset.mem_compl.mp i.2
      simp [hni]

/-- Reduced density matrix of the CSS logical state `|b⟩_L` held by a user with attribute set `al`,
obtained by tracing out the complement `alᶜ`. -/
noncomputable def cssReducedDensity (Q : CSSCode (ZMod 2) mX mZ ι) (xBar : ι → ZMod 2)
    (al : Finset ι) (b : Bool) : Matrix (al → ZMod 2) (al → ZMod 2) ℂ :=
  partialTraceRight
    ((pureState (cssLogicalState Q xBar b)).submatrix
      (splitCoordsEquiv al).symm (splitCoordsEquiv al).symm)

/-- Partial-trace characterization of `cssReducedDensity`. -/
theorem cssReducedDensity_eq_partialTraceRight (Q : CSSCode (ZMod 2) mX mZ ι) (xBar : ι → ZMod 2)
    (al : Finset ι) (b : Bool) :
    cssReducedDensity Q xBar al b =
      partialTraceRight
        ((pureState (cssLogicalState Q xBar b)).submatrix
          (splitCoordsEquiv al).symm (splitCoordsEquiv al).symm) := by
  rfl

/-- The reduced state `cssReducedDensity Q xBar al b` is a valid density matrix. -/
theorem isDensityMatrix_cssReducedDensity (Q : CSSCode (ZMod 2) mX mZ ι) (xBar : ι → ZMod 2)
    (al : Finset ι) (b : Bool) :
    IsDensityMatrix (cssReducedDensity Q xBar al b) := by
  have hpure := isDensityMatrix_pureState (norm_cssLogicalState Q xBar b)
  have hsub : IsDensityMatrix
      ((pureState (cssLogicalState Q xBar b)).submatrix
        (splitCoordsEquiv al).symm (splitCoordsEquiv al).symm) := by
    refine ⟨hpure.posSemidef.submatrix _, ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp (splitCoordsEquiv al).symm
      (fun v ↦ pureState (cssLogicalState Q xBar b) v v)]
    exact hpure.trace_eq_one
  exact hsub.partialTraceRight

/-- Parity (`Z`-basis XOR) readout of a classical outcome `y : al → ZMod 2` over a subset
`T ⊆ al` (`main.tex:332, 429`). -/
def xorOnSubset (T : Finset ι) {al : Finset ι} (hT : T ⊆ al) (y : al → ZMod 2) : Bool :=
  decide ((∑ i : T, y ⟨i.1, hT i.2⟩) = 1)

/-- Projective POVM on the `al`-qubits that measures the qubits in `T ⊆ al` in the `Z` basis and
returns the XOR of their outcomes (`main.tex:332, 429`). -/
noncomputable def cssXorPOVM (T : Finset ι) {al : Finset ι} (hT : T ⊆ al) :
    POVM Bool (al → ZMod 2) where
  effect b := Matrix.diagonal fun y ↦ if xorOnSubset T hT y = b then (1 : ℂ) else 0
  posSemidef b := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro y
    split_ifs <;> rw [Complex.le_def] <;> norm_num
  sum_effect := by
    ext y₁ y₂
    simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : y₁ = y₂
    · subst h
      cases xorOnSubset T hT y₁ <;> simp
    · simp [h]

omit [DecidableEq ι] in
private theorem dotProduct_eq_sum_support_zmod2 (z v : ι → ZMod 2) :
    dotProduct z v = ∑ i ∈ Finset.univ.filter (fun i ↦ z i ≠ 0), v i := by
  rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ z i ≠ 0)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ z i ≠ 0), z i * v i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hzi : z i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
    simp [hzi]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hzi : z i = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hi).2
  simp [hzi]

private theorem xorOnSubset_eq_of_mem_coset (Q : CSSCode (ZMod 2) mX mZ ι) {xBar z : ι → ZMod 2}
    (hz : z ∈ Q.xCode) (hdot : dotProduct z xBar = 1) {al : Finset ι}
    (hsupp : ∀ i, z i ≠ 0 → i ∈ al) (b : Bool) (y : al → ZMod 2) (w : ↥(alᶜ) → ZMod 2)
    (hmem : (if b then (splitCoordsEquiv al).symm (y, w) + xBar
      else (splitCoordsEquiv al).symm (y, w)) ∈ Q.xStabilizer) :
    let T := Finset.univ.filter fun i ↦ z i ≠ 0
    have hT : T ⊆ al := fun i hi ↦ hsupp i (Finset.mem_filter.mp hi).2
    xorOnSubset T hT y = b := by
  intro T hT
  let v := (splitCoordsEquiv al).symm (y, w)
  have hsum_eq : (∑ i : T, y ⟨i.1, hT i.2⟩) = dotProduct z v := by
    rw [dotProduct_eq_sum_support_zmod2, ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, splitCoordsEquiv, hT i.2]
  have hz_dual : z ∈ Q.xStabilizer.euclideanDual := by
    rwa [CSSCode.euclideanDual_xStabilizer]
  have horth : ∀ c ∈ Q.xStabilizer, dotProduct z c = 0 :=
    Submodule.mem_euclideanDual'.mp hz_dual
  rw [xorOnSubset, hsum_eq]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    rw [horth v hmem]
    decide
  · simp only [↓reduceIte] at hmem
    have h0 := horth (v + xBar) hmem
    rw [dotProduct_add, hdot] at h0
    have hv : dotProduct z v = 1 := by
      have hsum1 := congrArg (· + (1 : ZMod 2)) h0
      simpa [add_assoc, zmod2_add_self] using hsum1
    rw [hv]
    decide

/-- **Authorized CSS reconstruction** (`main.tex:332, 429, 454`): for any logical `Z` vector
`z ∈ Q.xCode` supported in `al` with `z ⬝ᵥ xBar = 1`, measuring the qubits in `T = supp(z) ⊆ al`
in the `Z` basis and XORing recovers `b` from `cssReducedDensity Q xBar al b` with probability
`1`. -/
theorem cssXorPOVM_densityProb_eq (Q : CSSCode (ZMod 2) mX mZ ι) {xBar z : ι → ZMod 2}
    (hz : z ∈ Q.xCode) (hdot : dotProduct z xBar = 1) {al : Finset ι}
    (hsupp : ∀ i, z i ≠ 0 → i ∈ al) (b b' : Bool) :
    let T := Finset.univ.filter fun i ↦ z i ≠ 0
    have hT : T ⊆ al := fun i hi ↦ hsupp i (Finset.mem_filter.mp hi).2
    (cssXorPOVM T hT).densityProb (cssReducedDensity Q xBar al b) b' =
      if b' = b then 1 else 0 := by
  intro T hT
  have hprob_sum : ∀ c : Bool,
      (cssXorPOVM T hT).densityProb (cssReducedDensity Q xBar al b) c =
        ∑ y : al → ZMod 2,
          if xorOnSubset T hT y = c then (cssReducedDensity Q xBar al b y y).re else 0 := by
    intro c
    simp only [POVM.densityProb, cssXorPOVM, Matrix.trace, Matrix.diag_apply,
      Matrix.diagonal_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  have hother : ∀ c : Bool, c ≠ b →
      (cssXorPOVM T hT).densityProb (cssReducedDensity Q xBar al b) c = 0 := by
    intro c hcb
    rw [hprob_sum c]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hxor : xorOnSubset T hT y = c
    · simp only [hxor, ↓reduceIte, cssReducedDensity, partialTraceRight_apply,
        Matrix.submatrix_apply, pureState_apply, Complex.re_sum]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      classical
      simp only [cssLogicalState_apply]
      by_cases hmem :
          (if b then (splitCoordsEquiv al).symm (y, w) + xBar
            else (splitCoordsEquiv al).symm (y, w)) ∈ Q.xStabilizer
      · exfalso
        have hbe := xorOnSubset_eq_of_mem_coset Q hz hdot hsupp b y w hmem
        exact hcb (hxor.symm.trans hbe)
      · simp [hmem]
    · simp [hxor]
  by_cases hbb : b' = b
  · subst hbb
    have htot := POVM.sum_densityProb (cssXorPOVM T hT) (cssReducedDensity Q xBar al b')
    rw [(isDensityMatrix_cssReducedDensity Q xBar al b').trace_eq_one, Complex.one_re,
      Fintype.sum_bool] at htot
    cases b'
    · have htrue := hother true (by decide)
      simp only [↓reduceIte]
      linarith
    · have hfalse := hother false (by decide)
      simp only [↓reduceIte]
      linarith
  · simp only [hbb, ↓reduceIte]
    exact hother b' hbb

/-- The `Z`-basis XOR measurement on `T = supp(z) ⊆ al` yields `PMF.pure b`. -/
theorem cssXorPOVM_measureDensity_eq_pure (Q : CSSCode (ZMod 2) mX mZ ι) {xBar z : ι → ZMod 2}
    (hz : z ∈ Q.xCode) (hdot : dotProduct z xBar = 1) {al : Finset ι}
    (hsupp : ∀ i, z i ≠ 0 → i ∈ al) (b : Bool) :
    let T := Finset.univ.filter fun i ↦ z i ≠ 0
    have hT : T ⊆ al := fun i hi ↦ hsupp i (Finset.mem_filter.mp hi).2
    (cssXorPOVM T hT).measureDensity (cssReducedDensity Q xBar al b)
        (isDensityMatrix_cssReducedDensity Q xBar al b) = PMF.pure b := by
  intro T hT
  ext b'
  rw [POVM.measureDensity_apply, cssXorPOVM_densityProb_eq Q hz hdot hsupp b b', PMF.pure_apply]
  split_ifs <;> simp

omit [DecidableEq ι] in
private theorem exists_xStabilizer_agree_of_not_authorized (Q : CSSCode (ZMod 2) mX mZ ι)
    (xBar : ι → ZMod 2) {al : Finset ι} (hunauth : ¬ (cssAccessStructure Q xBar).authorized al) :
    ∃ c₀ ∈ Q.xStabilizer, ∀ i ∈ al, c₀ i = xBar i := by
  classical
  let res : (ι → ZMod 2) →ₗ[ZMod 2] (al → ZMod 2) :=
    { toFun := fun v i ↦ v i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmem : res xBar ∈ Submodule.map res Q.xStabilizer := by
    by_contra hnot
    obtain ⟨φ, hφ_xBar, hφ_map⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem hnot (inferInstance : Module.Projective (ZMod 2) _)
    let z : ι → ZMod 2 := fun i ↦ if h : i ∈ al then φ (Pi.single ⟨i, h⟩ 1) else 0
    have hdot_eq : ∀ v : ι → ZMod 2, dotProduct z v = φ (res v) := by
      intro v
      have hres_decomp : res v = ∑ i : al, v i.1 • Pi.single i (1 : ZMod 2) := by
        ext j
        simp [res, Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hres_decomp, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ al)]
      have hout : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ al), z i * v i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hni : i ∉ al := (Finset.mem_filter.mp hi).2
        simp [z, hni]
      rw [hout, add_zero]
      have hfilt : Finset.univ.filter (fun i ↦ i ∈ al) = al := by
        ext i; simp
      rw [hfilt, ← Finset.sum_coe_sort al]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [z, i.2, mul_comm]
    apply hunauth
    refine ⟨z, ?_, fun i hi ↦ by
        by_contra hni
        exact hi (by simp [z, hni]),
      ?_⟩
    · rw [← CSSCode.euclideanDual_xStabilizer, Submodule.mem_euclideanDual']
      intro c hc
      rw [hdot_eq c]
      have hbot : φ (res c) ∈ (⊥ : Submodule (ZMod 2) (ZMod 2)) := by
        rw [← hφ_map]
        exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hc)
      simpa using hbot
    · rw [hdot_eq xBar]
      exact zmod2_eq_one_of_ne_zero hφ_xBar
  obtain ⟨c₀, hc₀, hres⟩ := Submodule.mem_map.mp hmem
  exact ⟨c₀, hc₀, fun i hi ↦ congrFun hres ⟨i, hi⟩⟩

/-- **Exact information-theoretic secrecy for unauthorized coalitions** (`main.tex:469-471`):
if `al` is unauthorized in `cssAccessStructure Q xBar`, then the reduced density matrices of
`|0⟩_L` and `|1⟩_L` on `al` are identically equal. -/
theorem cssReducedDensity_eq_of_not_authorized (Q : CSSCode (ZMod 2) mX mZ ι)
    (xBar : ι → ZMod 2) {al : Finset ι} (hunauth : ¬ (cssAccessStructure Q xBar).authorized al) :
    cssReducedDensity Q xBar al false = cssReducedDensity Q xBar al true := by
  obtain ⟨c₀, hc₀, hagree⟩ := exists_xStabilizer_agree_of_not_authorized Q xBar hunauth
  let δ : ι → ZMod 2 := xBar + c₀
  let shift : (↥(alᶜ) → ZMod 2) ≃ (↥(alᶜ) → ZMod 2) :=
    Equiv.addRight (fun j : ↥(alᶜ) ↦ δ j.1)
  have hshift_eq : ∀ (y : al → ZMod 2) (w : ↥(alᶜ) → ZMod 2),
      (splitCoordsEquiv al).symm (y, shift w) + xBar =
        (splitCoordsEquiv al).symm (y, w) + c₀ := by
    intro y w
    ext i
    by_cases hi : i ∈ al
    · simp only [Pi.add_apply, splitCoordsEquiv, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]
      rw [hagree i hi]
    · simp only [Pi.add_apply, splitCoordsEquiv, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte, shift,
        Equiv.coe_addRight, δ]
      have hxx : xBar i + xBar i = 0 := zmod2_add_self (xBar i)
      calc w ⟨i, Finset.mem_compl.mpr hi⟩ + (xBar i + c₀ i) + xBar i
          = w ⟨i, Finset.mem_compl.mpr hi⟩ + c₀ i + (xBar i + xBar i) := by ring
        _ = w ⟨i, Finset.mem_compl.mpr hi⟩ + c₀ i + 0 := by rw [hxx]
        _ = w ⟨i, Finset.mem_compl.mpr hi⟩ + c₀ i := add_zero _
  have hamp : ∀ (y : al → ZMod 2) (w : ↥(alᶜ) → ZMod 2),
      (cssLogicalState Q xBar true).ofLp ((splitCoordsEquiv al).symm (y, shift w)) =
        (cssLogicalState Q xBar false).ofLp ((splitCoordsEquiv al).symm (y, w)) := by
    intro y w
    classical
    simp only [cssLogicalState_apply, ↓reduceIte, Bool.false_eq_true, hshift_eq y w]
    have hiff : (splitCoordsEquiv al).symm (y, w) + c₀ ∈ Q.xStabilizer ↔
        (splitCoordsEquiv al).symm (y, w) ∈ Q.xStabilizer := by
      constructor
      · intro hmem
        have hadd := Q.xStabilizer.add_mem hmem hc₀
        simpa [add_assoc, zmod2_vec_add_self] using hadd
      · intro hmem
        exact Q.xStabilizer.add_mem hmem hc₀
    simp [hiff]
  ext y₁ y₂
  simp only [cssReducedDensity, partialTraceRight_apply, Matrix.submatrix_apply, pureState_apply]
  symm
  rw [← Equiv.sum_comp shift]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hamp y₁ w, hamp y₂ w]

/-- An unauthorized coalition has trace distance `0` between `|0⟩_L` and `|1⟩_L` on its shares. -/
theorem traceDistance_cssReducedDensity_eq_zero (Q : CSSCode (ZMod 2) mX mZ ι)
    (xBar : ι → ZMod 2) {al : Finset ι} (hunauth : ¬ (cssAccessStructure Q xBar).authorized al) :
    traceDistance (cssReducedDensity Q xBar al false) (cssReducedDensity Q xBar al true) = 0 := by
  rw [cssReducedDensity_eq_of_not_authorized Q xBar hunauth, traceDistance, sub_self,
    Matrix.traceNorm_zero, zero_div]

/-- No quantum measurement on an unauthorized coalition's shares can distinguish `|0⟩_L` from
`|1⟩_L` with probability greater than `1 / 2`. -/
theorem css_unauthorized_helstrom_le_half (Q : CSSCode (ZMod 2) mX mZ ι)
    (xBar : ι → ZMod 2) {al : Finset ι} (hunauth : ¬ (cssAccessStructure Q xBar).authorized al)
    (M : POVM Bool (al → ZMod 2)) :
    (1 / 2 : ℝ) *
      (M.densityProb (cssReducedDensity Q xBar al false) false +
        M.densityProb (cssReducedDensity Q xBar al true) true) ≤ 1 / 2 := by
  have hhel := Cslib.Quantum.helstrom_success_le M
    (isDensityMatrix_cssReducedDensity Q xBar al false)
    (isDensityMatrix_cssReducedDensity Q xBar al true)
  rw [traceDistance_cssReducedDensity_eq_zero Q xBar hunauth] at hhel
  linarith

/-- **Exact CSS access characterization**: a coalition `al` is authorized in
`cssAccessStructure Q xBar` if and only if there exists a quantum measurement (`POVM`) on the
`al`-qubits that recovers `b` from `cssReducedDensity Q xBar al b` with probability `1` for both
`b = false` and `b = true`. -/
theorem css_authorized_iff_exists_exact_povm (Q : CSSCode (ZMod 2) mX mZ ι)
    (xBar : ι → ZMod 2) (al : Finset ι) :
    (cssAccessStructure Q xBar).authorized al ↔
      ∃ M : POVM Bool (al → ZMod 2),
        ∀ b : Bool,
          M.densityProb (cssReducedDensity Q xBar al b) b = 1 := by
  constructor
  · rintro ⟨z, hz, hsupp, hdot⟩
    let T := Finset.univ.filter fun i ↦ z i ≠ 0
    have hT : T ⊆ al := fun i hi ↦ hsupp i (Finset.mem_filter.mp hi).2
    refine ⟨cssXorPOVM T hT, fun b ↦ ?_⟩
    simpa using cssXorPOVM_densityProb_eq Q hz hdot hsupp b b
  · rintro ⟨M, hM⟩
    by_contra hunauth
    have hle := css_unauthorized_helstrom_le_half Q xBar hunauth M
    rw [hM false, hM true] at hle
    norm_num at hle

end GeneralCSS

section SteaneExample

/-- Generator matrix `G ∈ F₂^{4 × 7}` of the `[7, 4, 3]` Hamming code from Section 3
(`main.tex:306-312`). -/
def paperSteaneG : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 5 | 0, 6 => 1
    | 1, 1 | 1, 4 | 1, 6 => 1
    | 2, 2 | 2, 4 | 2, 5 => 1
    | 3, 3 | 3, 4 | 3, 5 | 3, 6 => 1
    | _, _ => 0

/-- Generator matrix `G₁ ∈ F₂^{3 × 7}` of the dual `[7, 3, 4]` code from Section 3
(`main.tex:315-320`). -/
def paperSteaneG1 : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 3 | 0, 4 | 0, 5 | 0, 6 => 1
    | 1, 1 | 1, 2 | 1, 5 | 1, 6 => 1
    | 2, 0 | 2, 2 | 2, 4 | 2, 6 => 1
    | _, _ => 0

/-- All-ones logical `X` vector `1111111` for the Steane `⟦7, 1, 3⟧` CSS code. -/
def steaneAllOnes : Fin 7 → ZMod 2 := fun _ ↦ 1

private theorem steaneCSSCode_hX_eq : steaneCSSCode.hX = steaneParityCheck := by
  rfl

private theorem steaneParityCheck_eq_reverse_G1 (i : Fin 3) (j : Fin 7) :
    steaneParityCheck i j = paperSteaneG1 ⟨2 - i.1, by omega⟩ j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The rows of `paperSteaneG1` are the exact reverse-ordered rows of `steaneParityCheck`, so
`paperSteaneG1.generatedBy = steaneCSSCode.xStabilizer` (`main.tex:315-320`). -/
theorem paperSteaneG1_generatedBy_eq :
    paperSteaneG1.generatedBy = steaneCSSCode.xStabilizer := by
  ext v
  simp only [Matrix.mem_generatedBy_iff, CSSCode.mem_xStabilizer_iff, steaneCSSCode_hX_eq]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun i ↦ a ⟨2 - i.1, by omega⟩, ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, steaneParityCheck_eq_reverse_G1, Fin.sum_univ_three]
    change a 2 * paperSteaneG1 2 j + a 1 * paperSteaneG1 1 j + a 0 * paperSteaneG1 0 j =
      a 0 * paperSteaneG1 0 j + a 1 * paperSteaneG1 1 j + a 2 * paperSteaneG1 2 j
    ring
  · rintro ⟨a, rfl⟩
    refine ⟨fun i ↦ a ⟨2 - i.1, by omega⟩, ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, steaneParityCheck_eq_reverse_G1, Fin.sum_univ_three]
    change a 2 * paperSteaneG1 0 j + a 1 * paperSteaneG1 1 j + a 0 * paperSteaneG1 2 j =
      a 0 * paperSteaneG1 2 j + a 1 * paperSteaneG1 1 j + a 2 * paperSteaneG1 0 j
    ring

/-- Every row of `paperSteaneG` lies in `steaneCSSCode.zCode` (`G * G₁ᵀ = 0`). -/
theorem paperSteaneG_mul_steaneParityCheck :
    paperSteaneG * steaneParityCheckᵀ = 0 := by
  ext i k
  fin_cases i <;> fin_cases k <;> decide

/-- `steaneAllOnes` is a nontrivial logical `X` codeword (`1111111 ∈ C \ C₁`). -/
theorem steaneAllOnes_mem_zCode : steaneAllOnes ∈ steaneCSSCode.zCode := by
  rw [CSSCode.mem_zCode_iff]
  ext i
  fin_cases i <;> decide

/-- `steaneAllOnes` is not in the `X`-stabilizer `C₁`. -/
theorem steaneAllOnes_not_mem_xStabilizer : steaneAllOnes ∉ steaneCSSCode.xStabilizer := by
  rw [CSSCode.mem_xStabilizer_iff, steaneCSSCode_hX_eq]
  rintro ⟨a, ha⟩
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  simp only [Matrix.vecMul, dotProduct, steaneParityCheck_eq_reverse_G1,
    Fin.sum_univ_three, paperSteaneG1, Matrix.of_apply, steaneAllOnes] at h0 h1 h2
  have ha0 : a 0 = 1 := by simpa using h0
  have ha1 : a 1 = 1 := by simpa using h1
  have hsum : a 0 + a 1 = 1 := by simpa using h2
  rw [ha0, ha1] at hsum
  exact absurd hsum (by decide)

/-- In the Steane `⟦7, 1, 3⟧` CSS code, the 3-attribute set `{2, 4, 6}` (0-indexed `{1, 3, 5}`) is
authorized (`main.tex:332-336`). -/
theorem steane_authorized_246 :
    (cssAccessStructure steaneCSSCode steaneAllOnes).authorized {1, 3, 5} := by
  refine ⟨![0, 1, 0, 1, 0, 1, 0], ?_, ?_, ?_⟩
  · rw [CSSCode.mem_xCode_iff]
    ext i
    fin_cases i <;> decide
  · intro i hi
    fin_cases i <;> simp_all
  · decide

/-- Every superset of `{2, 4, 6}`, such as `{2, 4, 6, 5, 7}` (`{1, 3, 5, 4, 6}` in `Fin 7`), is
authorized using only the minimal subset `{2, 4, 6}` (`main.tex:337`). -/
theorem steane_authorized_superset_24657 :
    (cssAccessStructure steaneCSSCode steaneAllOnes).authorized {1, 3, 5, 4, 6} :=
  (cssAccessStructure steaneCSSCode steaneAllOnes).mono (by decide) steane_authorized_246

/-- Every attribute set of size at most `2` is unauthorized in the Steane `⟦7, 1, 3⟧` CSS code
(matching quantum distance `3`, `InformationTheory.minDistance_steaneCSSCode`). -/
theorem steane_not_authorized_of_card_le_two {al : Finset (Fin 7)} (hcard : al.card ≤ 2) :
    ¬ (cssAccessStructure steaneCSSCode steaneAllOnes).authorized al := by
  rintro ⟨z, hz, hsupp, hdot⟩
  have hz_not_stab : z ∉ steaneCSSCode.zStabilizer := by
    intro hmem
    have horth : dotProduct z steaneAllOnes = 0 := by
      have hdual : steaneAllOnes ∈ steaneCSSCode.zStabilizer.euclideanDual := by
        rw [CSSCode.euclideanDual_zStabilizer]
        exact steaneAllOnes_mem_zCode
      exact Submodule.mem_euclideanDual.mp hdual z hmem
    rw [horth] at hdot
    exact zero_ne_one hdot
  have hlog : z ∈ steaneCSSCode.nontrivialLogicalSet :=
    Or.inr ⟨hz, hz_not_stab⟩
  have hdist : 3 ≤ hammingNorm z := by
    rw [← minDistance_steaneCSSCode]
    exact steaneCSSCode.minDistance_le hlog
  have hle : hammingNorm z ≤ al.card := by
    refine Finset.card_le_card fun i hi ↦ ?_
    exact hsupp i (Finset.mem_filter.mp hi).2
  omega

/-- The 8 binary words explicitly listed in `|0⟩_L` at `main.tex:324-325`. -/
def paperKet0Words : Fin 8 → Fin 7 → ZMod 2
  | 0 => ![0, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 1, 1, 0, 1]
  | 2 => ![0, 0, 1, 1, 0, 1, 1]
  | 3 => ![0, 1, 1, 0, 1, 1, 0]
  | 4 => ![1, 1, 1, 1, 0, 0, 0]
  | 5 => ![1, 0, 1, 0, 1, 0, 1]
  | 6 => ![1, 1, 0, 0, 0, 1, 1]
  | 7 => ![1, 0, 0, 1, 1, 1, 0]

/-- Coordinate permutation on `Fin 7` relating the Section 3 generator matrix `G₁`
(`main.tex:315-320`) to the explicit 8-ket expansion (`main.tex:324-331`). -/
def paperSteanePerm : Equiv.Perm (Fin 7) where
  toFun := ![3, 5, 4, 6, 1, 0, 2]
  invFun := ![5, 4, 6, 0, 2, 1, 3]
  left_inv := by decide
  right_inv := by decide

/-- **Section 3 Steane ket discrepancy (`main.tex:315-325`)**: the second ket word `0101101` listed
in `|0⟩_L` at `main.tex:324` does not lie in the row space of `G₁` (`main.tex:315-320`). -/
theorem paperKet0_not_mem_rowSpan_G1 :
    paperKet0Words 1 ∉ paperSteaneG1.generatedBy := by
  rw [paperSteaneG1_generatedBy_eq, CSSCode.mem_xStabilizer_iff, steaneCSSCode_hX_eq]
  rintro ⟨a, ha⟩
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2 := congrFun ha 2
  simp only [Matrix.vecMul, dotProduct, steaneParityCheck_eq_reverse_G1,
    Fin.sum_univ_three, paperSteaneG1, Matrix.of_apply, paperKet0Words] at h0 h1 h2
  have ha0 : a 0 = 0 := by simpa using h0
  have ha1 : a 1 = 1 := by simpa using h1
  have h01 : a 0 + a 1 = 0 := by simpa using h2
  rw [ha0, ha1] at h01
  exact absurd h01 (by decide)

/-- Every word in `paperKet0Words` (`main.tex:324-325`) equals a codeword in
`steaneCSSCode.xStabilizer` composed with the coordinate permutation `paperSteanePerm`, and has
XOR parity `0` on positions `{2, 4, 6}` (0-indexed `{1, 3, 5}`), while its complement
`w + 1111111` (`|1⟩_L` at `main.tex:328-330`) has XOR parity `1` on `{2, 4, 6}`. -/
theorem paperKet0Words_perm_and_xor (k : Fin 8) :
    (fun j ↦ paperKet0Words k (paperSteanePerm.symm j)) ∈ steaneCSSCode.xStabilizer ∧
    (paperKet0Words k 1 + paperKet0Words k 3 + paperKet0Words k 5 = 0) ∧
    ((paperKet0Words k + steaneAllOnes) 1 + (paperKet0Words k + steaneAllOnes) 3 +
      (paperKet0Words k + steaneAllOnes) 5 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [CSSCode.mem_xStabilizer_iff]
    fin_cases k
    · exact ⟨![0, 0, 0], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 1, 0], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![1, 0, 0], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![1, 1, 0], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 0, 1], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 1, 1], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![1, 0, 1], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![1, 1, 1], by ext j; fin_cases j <;> decide⟩
  · fin_cases k <;> decide
  · fin_cases k <;> decide

end SteaneExample

end Papers.arxiv_2203_10888
