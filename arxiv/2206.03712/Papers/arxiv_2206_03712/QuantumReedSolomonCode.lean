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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 2: Quantum Reed–Solomon Codes, Qudit Gates, and 5-Qudit Encoder

This module formalizes the Quantum Reed–Solomon (QRS) code construction, qudit $\mathrm{SUM}$ and
$\mathrm{DFT}$ gates, encoder $\mathrm{SUM}$-gate count, the literal $13$-$\mathrm{SUM}$ /
$1$-$\mathrm{DFT}$ circuit of Figure 1 alongside its CSS code-membership and $X$-stabilizer
counterexample, and a repaired $2$-$\mathrm{DFT}$ $[[5, 1, 3]]_5$ CSS encoder from Section 2 and
Figure 1 of Nishio, Lo Piparo, Hanks, Munro, and Nemoto (`arXiv:2206.03712v1`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2206_03712.qrsLogicalQudits`, `Papers.arxiv_2206_03712.qrsLogicalQudits_def`,
  `Papers.arxiv_2206_03712.qrsMinDist`, `Papers.arxiv_2206_03712.qrsMinDist_def`,
  `Papers.arxiv_2206_03712.qrs_css_parameters`,
  `Papers.arxiv_2206_03712.qrs_unitRate_parameters`,
  `Papers.arxiv_2206_03712.qrs_unitRate_erasure_bound`.
* `Papers.arxiv_2206_03712.quditSumGate`, `Papers.arxiv_2206_03712.quditSumGate_def`,
  `Papers.arxiv_2206_03712.quditSumGate_ket`, `Papers.arxiv_2206_03712.quditDFTGate`,
  `Papers.arxiv_2206_03712.quditDFTGate_def`, `Papers.arxiv_2206_03712.quditDFTGate_ket`,
  `Papers.arxiv_2206_03712.quditDFTGate_ket_zero`,
  `Papers.arxiv_2206_03712.qrsEncoderSumCount`,
  `Papers.arxiv_2206_03712.qrsEncoderSumCount_def`,
  `Papers.arxiv_2206_03712.two_mul_qrsEncoderSumCount`,
  `Papers.arxiv_2206_03712.qrsEncoderSumCount_five`.
* `Papers.arxiv_2206_03712.fig1State`, `Papers.arxiv_2206_03712.fig1State_def`,
  `Papers.arxiv_2206_03712.fig1State_inner_self`, `Papers.arxiv_2206_03712.fig1State_inner_ne`,
  `Papers.arxiv_2206_03712.wireSumEquiv`, `Papers.arxiv_2206_03712.wireSumEquiv_def`,
  `Papers.arxiv_2206_03712.wireSumOp`, `Papers.arxiv_2206_03712.wireSumOp_def`,
  `Papers.arxiv_2206_03712.wireDFTOp`, `Papers.arxiv_2206_03712.wireDFTOp_def`,
  `Papers.arxiv_2206_03712.fig1State_eq_circuit`.
* `Papers.arxiv_2206_03712.finEquivZMod5`, `Papers.arxiv_2206_03712.zmod5VecOfFin5`,
  `Papers.arxiv_2206_03712.fig1SlopeVec_mem_euclideanDual`,
  `Papers.arxiv_2206_03712.natCard_euclideanDual_reedSolomonCode_five`,
  `Papers.arxiv_2206_03712.fig1XStabSlopeOp`,
  `Papers.arxiv_2206_03712.erratum_sec2_fig1_not_qrs_css`.
* `Papers.arxiv_2206_03712.qrs5RepairedTuple`, `Papers.arxiv_2206_03712.qrs5RepairedState`,
  `Papers.arxiv_2206_03712.qrs5Repaired_generators_mem`,
  `Papers.arxiv_2206_03712.qrs5RepairedTuple_mem_reedSolomonCode`,
  `Papers.arxiv_2206_03712.qrs5RepairedState_eq_circuit`,
  `Papers.arxiv_2206_03712.qrs5RepairedState_norm`,
  `Papers.arxiv_2206_03712.qrs5RepairedState_inner_ne`,
  `Papers.arxiv_2206_03712.qrs5RepairedState_xStab_of_mem_dual`,
  `Papers.arxiv_2206_03712.qrs5RepairedState_xStab`.

## Source correspondence

* `arXiv:2206.03712v1`, Section 2 and Figure 1 (,
  `img/5_1_3_5_encoder.pdf`).

## Formalization Notes

* Although the code parameter formulas hold without modification, Figure 1
  (`img/5_1_3_5_encoder.pdf`) depicts $13$ $\mathrm{SUM}$ gates and a single $\mathrm{DFT}$ gate on
  wire $4$, preparing `fig1State a` over a $5$-element support rather than a $25$-element coset of
  $\mathrm{RS}_5(3)^\perp = \mathrm{RS}_5(2)$ (`natCard_euclideanDual_reedSolomonCode_five`). In
  particular, at $a = 1, b = 0$ the output support vector $(1, 4, 2, 3, 0)$ does not lie in
  $\mathrm{RS}_5(3)$, and `fig1State a` is mapped to an orthogonal state by the CSS $X$-stabilizer
  shift `fig1XStabSlopeOp` associated with $(0, 1, 2, 3, 4) \in \mathrm{RS}_5(3)^\perp$
  (`erratum_sec2_fig1_not_qrs_css`). A repaired $2$-$\mathrm{DFT}$ encoder preparing genuine
  $[[5, 1, 3]]_5$ CSS codewords is formalized in `qrs5RepairedState` and
  `qrs5RepairedState_eq_circuit`. See `README.md#formalization-notes` for details alongside the
  Section 2 check-if ancilla count and Table I boundary analysis.
-/

@[expose] public section

namespace Papers.arxiv_2206_03712

open scoped BigOperators InnerProductSpace

section QuantumReedSolomonCodes

/-- Number of logical $d$-dimensional qudits $2K - d$ in an $[[d, 2K - d, d - K + 1]]_d$ QRS
code. -/
def qrsLogicalQudits (d K : ℕ) : ℕ := 2 * K - d

/-- Definitional expansion of `qrsLogicalQudits`. -/
theorem qrsLogicalQudits_def (d K : ℕ) : qrsLogicalQudits d K = 2 * K - d := (rfl)

/-- Minimum distance $d - K + 1$ of an $[[d, 2K - d, d - K + 1]]_d$ QRS code. -/
def qrsMinDist (d K : ℕ) : ℕ := d - K + 1

/-- Definitional expansion of `qrsMinDist`. -/
theorem qrsMinDist_def (d K : ℕ) : qrsMinDist d K = d - K + 1 := (rfl)

/-- **CSS Construction Parameters for Quantum Reed–Solomon Codes**: for a prime $d$ and
$d \le 2K \le 2d$, $C = \mathrm{RS}_d(K)$ over $\mathrm{ZMod}\,d$ satisfies $C^\perp \le C$,
$\dim C = K$, $\dim C^\perp = d - K$, $\dim C - \dim C^\perp = 2K - d$, and
$d_H(C) = d - K + 1$. -/
theorem qrs_css_parameters (d K : ℕ) [Fact (Nat.Prime d)] (hK1 : d ≤ 2 * K) (hK2 : K ≤ d) :
    let C := TauCeti.reedSolomonCode (id : ZMod d → ZMod d) K
    Submodule.euclideanDual C ≤ C ∧ Module.finrank (ZMod d) C = K ∧
      Module.finrank (ZMod d) (Submodule.euclideanDual C) = d - K ∧
      Module.finrank (ZMod d) C - Module.finrank (ZMod d) (Submodule.euclideanDual C) =
        2 * K - d ∧
      (C : Set (ZMod d → ZMod d)).hammingMinDist = d - K + 1 := by
  have hd2 : 2 ≤ d := (Fact.out : Nat.Prime d).two_le
  have hKpos : 1 ≤ K := by omega
  have hcard : Fintype.card (ZMod d) = d := ZMod.card d
  have hKc : K ≤ Fintype.card (ZMod d) := hK2.trans_eq hcard.symm
  have hsubc : d - K ≤ Fintype.card (ZMod d) := (Nat.sub_le d K).trans_eq hcard.symm
  refine ⟨InformationTheory.euclideanDual_le_reedSolomonCode_zmod_id hK1 hK2,
    TauCeti.finrank_reedSolomonCode Function.injective_id hKc, ?_, ?_, ?_⟩
  · rw [InformationTheory.euclideanDual_reedSolomonCode_zmod_id hK2]
    exact TauCeti.finrank_reedSolomonCode Function.injective_id hsubc
  · rw [TauCeti.finrank_reedSolomonCode Function.injective_id hKc,
      InformationTheory.euclideanDual_reedSolomonCode_zmod_id hK2,
      TauCeti.finrank_reedSolomonCode Function.injective_id hsubc]; omega
  · rw [TauCeti.hammingMinDist_reedSolomonCode Function.injective_id hKpos hKc, hcard]

/-- **Unit-Rate $[[d, 1, (d + 1) / 2]]_d$ Quantum Reed–Solomon Family**: for any odd prime $d$
and $K = (d + 1) / 2$, $(C, C^\perp)$ encodes $1$ logical qudit with $C^\perp \le C$,
$d_H(C) = (d + 1) / 2$, and $d_H(C^\perp) = (d + 3) / 2$. -/
theorem qrs_unitRate_parameters (d : ℕ) [Fact (Nat.Prime d)] (hd2 : d ≠ 2) :
    let K := (d + 1) / 2
    let C := TauCeti.reedSolomonCode (id : ZMod d → ZMod d) K
    2 * K - d = 1 ∧ d - K + 1 = (d + 1) / 2 ∧ Submodule.euclideanDual C ≤ C ∧
      Module.finrank (ZMod d) C - Module.finrank (ZMod d) (Submodule.euclideanDual C) = 1 ∧
      (C : Set (ZMod d → ZMod d)).hammingMinDist = (d + 1) / 2 ∧
      (Submodule.euclideanDual C : Set (ZMod d → ZMod d)).hammingMinDist = (d + 3) / 2 := by
  have hp : Nat.Prime d := Fact.out
  have hp3 : 3 ≤ d := by have := hp.two_le; omega
  have hmod : d % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hd2)
  exact ⟨by omega, by omega, InformationTheory.euclideanDual_le_reedSolomonCode_half_succ hd2,
    InformationTheory.finrank_sub_finrank_euclideanDual_reedSolomonCode hd2,
    InformationTheory.hammingMinDist_reedSolomonCode_half_succ hd2,
    InformationTheory.hammingMinDist_euclideanDual_reedSolomonCode_half_succ hd2⟩

/-- An odd-prime $[[d, 1, (d + 1) / 2]]_d$ QRS code has minimum distance $> (d - 1) / 2$ for
both $C$ and $C^\perp$. -/
theorem qrs_unitRate_erasure_bound (d : ℕ) [Fact (Nat.Prime d)] (hd2 : d ≠ 2) :
    let C := TauCeti.reedSolomonCode (id : ZMod d → ZMod d) ((d + 1) / 2)
    (d - 1) / 2 < (C : Set (ZMod d → ZMod d)).hammingMinDist ∧
      (d - 1) / 2 < (Submodule.euclideanDual C : Set (ZMod d → ZMod d)).hammingMinDist := by
  obtain ⟨_, _, _, _, hC, hDual⟩ := qrs_unitRate_parameters d hd2
  dsimp only; rw [hC, hDual]; omega

/-- Two-qudit $\mathrm{SUM}$ unitary gate $|a, b\rangle \mapsto |a, a + b\rangle$ ($d \ne 0$). -/
noncomputable def quditSumGate (d : ℕ) [NeZero d] :
    EuclideanSpace ℂ (ZMod d × ZMod d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod d × ZMod d) :=
  QuantumInformation.quditSumOp d

/-- Definitional expansion of `quditSumGate`. -/
theorem quditSumGate_def (d : ℕ) [NeZero d] :
    quditSumGate d = QuantumInformation.quditSumOp d := (rfl)

/-- Action of `quditSumGate d` on a computational basis ket $|a, b\rangle$. -/
@[simp, grind =] theorem quditSumGate_ket (d : ℕ) [NeZero d] (a b : ZMod d) :
    quditSumGate d (EuclideanSpace.single (a, b) (1 : ℂ)) =
      EuclideanSpace.single (a, a + b) (1 : ℂ) := QuantumInformation.quditSumOp_ket d a b

/-- Single-qudit discrete Fourier transform ($\mathrm{DFT}_d$) unitary gate ($d \ne 0$). -/
noncomputable def quditDFTGate (d : ℕ) [NeZero d] :
    QuantumInformation.QuditSpace d ≃ₗᵢ[ℂ] QuantumInformation.QuditSpace d :=
  QuantumInformation.quditDFTOp d

/-- Definitional expansion of `quditDFTGate`. -/
theorem quditDFTGate_def (d : ℕ) [NeZero d] :
    quditDFTGate d = QuantumInformation.quditDFTOp d := (rfl)

/-- Action of `quditDFTGate d` on a computational basis ket $|x\rangle$. -/
@[simp, grind =] theorem quditDFTGate_ket (d : ℕ) [NeZero d] (x : ZMod d) :
    quditDFTGate d (QuantumInformation.quditKet x) =
      ((1 : ℂ) / (√(d : ℝ) : ℂ)) • ∑ y : ZMod d,
        QuantumInformation.stdPrimitiveRoot d ^ (x.val * y.val) •
          QuantumInformation.quditKet y := QuantumInformation.quditDFTOp_quditKet d x

/-- Action of `quditDFTGate d` on the zero ket $|0\rangle$. -/
theorem quditDFTGate_ket_zero (d : ℕ) [NeZero d] :
    quditDFTGate d (QuantumInformation.quditKet 0) =
      ((1 : ℂ) / (√(d : ℝ) : ℂ)) • ∑ y : ZMod d, QuantumInformation.quditKet y :=
  QuantumInformation.quditDFTOp_quditKet_zero d

/-- Number of $\mathrm{SUM}$ gates $(d^2 + d - 4) / 2$ in the unit-rate QRS encoder. -/
def qrsEncoderSumCount (d : ℕ) : ℕ := (d ^ 2 + d - 4) / 2

/-- Definitional expansion of `qrsEncoderSumCount`. -/
theorem qrsEncoderSumCount_def (d : ℕ) : qrsEncoderSumCount d = (d ^ 2 + d - 4) / 2 := (rfl)

/-- Parity identity $2 \cdot \mathrm{qrsEncoderSumCount}(d) = d^2 + d - 4$ for all $d \ge 2$. -/
theorem two_mul_qrsEncoderSumCount (d : ℕ) (hd : 2 ≤ d) :
    2 * qrsEncoderSumCount d = d ^ 2 + d - 4 := by
  rw [qrsEncoderSumCount_def]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' d
  · have hm : 1 ≤ m := by omega
    rw [show (2 * m) ^ 2 + 2 * m - 4 = 2 * (2 * m ^ 2 + m - 2) by
        zify [show 4 ≤ (2 * m) ^ 2 + 2 * m by nlinarith, show 2 ≤ 2 * m ^ 2 + m by nlinarith]; ring,
      Nat.mul_div_cancel_left _ (by decide)]
  · have hm : 1 ≤ m := by omega
    rw [show (2 * m + 1) ^ 2 + (2 * m + 1) - 4 = 2 * (2 * m ^ 2 + 3 * m - 1) by
        zify [show 4 ≤ (2 * m + 1) ^ 2 + (2 * m + 1) by nlinarith,
          show 1 ≤ 2 * m ^ 2 + 3 * m by nlinarith]; ring,
      Nat.mul_div_cancel_left _ (by decide)]

/-- For $d = 5$, the QRS encoder requires $(5^2 + 5 - 4) / 2 = 13$ $\mathrm{SUM}$ gates. -/
theorem qrsEncoderSumCount_five : qrsEncoderSumCount 5 = 13 := by decide

private def fig1Tuple (a b : ZMod 5) : Fin 5 → ZMod 5 :=
  ![a + b, 4 * a + b, 2 * a + b, 3 * a + b, b]

private lemma fig1Tuple_inj {a₁ b₁ a₂ b₂ : ZMod 5}
    (h : fig1Tuple a₁ b₁ = fig1Tuple a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := congr_fun h 4; have ha : a₁ + b₁ = a₂ + b₂ := congr_fun h 0
  rw [hb] at ha; exact ⟨add_right_cancel ha, hb⟩

/-- Five-qudit state prepared by the $13$-$\mathrm{SUM}$, single-$\mathrm{DFT}$ circuit on input
$|a, 0, 0, 0, 0\rangle$ for $a \in \mathrm{ZMod}\,5$. -/
noncomputable def fig1State (a : ZMod 5) : EuclideanSpace ℂ (Fin 5 → ZMod 5) :=
  ((1 : ℂ) / (√(5 : ℝ) : ℂ)) • ∑ b : ZMod 5,
    EuclideanSpace.single ![a + b, 4 * a + b, 2 * a + b, 3 * a + b, b] 1

/-- Definitional expansion of `fig1State`. -/
theorem fig1State_def (a : ZMod 5) :
    fig1State a = ((1 : ℂ) / (√(5 : ℝ) : ℂ)) • ∑ b : ZMod 5,
      EuclideanSpace.single ![a + b, 4 * a + b, 2 * a + b, 3 * a + b, b] 1 := (rfl)

private lemma single_ofLp_eq_ite {α : Type*} [DecidableEq α] (x y : α) :
    (EuclideanSpace.single x (1 : ℂ)).ofLp y = if y = x then 1 else 0 := by
  simp [PiLp.single_apply]

private lemma inner_fig1State_eq (a₁ a₂ : ZMod 5) :
    ⟪fig1State a₁, fig1State a₂⟫_ℂ = if a₁ = a₂ then 1 else 0 := by
  classical
  rw [fig1State_def, fig1State_def, inner_smul_left, inner_smul_right, ← mul_assoc]
  simp_rw [sum_inner, inner_sum]
  change star ((1 : ℂ) / (√(5 : ℝ) : ℂ)) * ((1 : ℂ) / (√(5 : ℝ) : ℂ)) *
    ∑ b₁ : ZMod 5, ∑ b₂ : ZMod 5, ⟪EuclideanSpace.single (fig1Tuple a₁ b₁) (1 : ℂ),
      EuclideanSpace.single (fig1Tuple a₂ b₂) (1 : ℂ)⟫_ℂ = _
  by_cases ha : a₁ = a₂
  · subst ha
    have hterm : ∀ b₁ b₂ : ZMod 5,
        ⟪EuclideanSpace.single (fig1Tuple a₁ b₁) (1 : ℂ),
          EuclideanSpace.single (fig1Tuple a₁ b₂) (1 : ℂ)⟫_ℂ =
          if b₂ = b₁ then 1 else 0 := fun b₁ b₂ ↦ by
      rw [EuclideanSpace.inner_single_left, single_ofLp_eq_ite, map_one, one_mul]
      by_cases hb : b₂ = b₁
      · subst hb; simp
      · simp [hb, show fig1Tuple a₁ b₁ ≠ fig1Tuple a₁ b₂ from fun h ↦ hb (fig1Tuple_inj h).2.symm]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
    rw [one_div_mul_one_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  · rw [Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ by
        rw [EuclideanSpace.inner_single_left, single_ofLp_eq_ite,
          ite_eq_right fun h ↦ ha (fig1Tuple_inj h).1, mul_zero],
      mul_zero, ite_eq_right ha]

/-- Every $5$-qudit state `fig1State a` has unit norm `‖fig1State a‖ = 1`. -/
theorem fig1State_inner_self (a : ZMod 5) : ‖fig1State a‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_fig1State_eq a a]; simp

/-- Distinct logical inputs $a_1 \ne a_2 \in \mathrm{ZMod}\,5$ map to mutually orthogonal states. -/
theorem fig1State_inner_ne (a₁ a₂ : ZMod 5) (h : a₁ ≠ a₂) :
    ⟪fig1State a₁, fig1State a₂⟫_ℂ = 0 := by
  rw [inner_fig1State_eq a₁ a₂]; simp [h]

/-- Basis permutation on $5$-qudit tuples induced by a $\mathrm{SUM}$ gate from wire $c$ to $t$. -/
def wireSumEquiv (c t : Fin 5) (h : c ≠ t) : (Fin 5 → ZMod 5) ≃ (Fin 5 → ZMod 5) where
  toFun x :=
    let p := QuantumInformation.quditSumEquiv 5 (x c, x t)
    Function.update (Function.update x c p.1) t p.2
  invFun x :=
    let p := (QuantumInformation.quditSumEquiv 5).symm (x c, x t)
    Function.update (Function.update x c p.1) t p.2
  left_inv x := by
    ext i; simp only [QuantumInformation.quditSumEquiv_apply,
      QuantumInformation.quditSumEquiv_symm_apply]
    by_cases hit : i = t
    · subst hit; simp [Function.update_of_ne h]
    · by_cases hic : i = c <;> simp [hic, Function.update_of_ne h, Function.update_of_ne hit]
  right_inv x := by
    ext i; simp only [QuantumInformation.quditSumEquiv_apply,
      QuantumInformation.quditSumEquiv_symm_apply]
    by_cases hit : i = t
    · subst hit; simp [Function.update_of_ne h]
    · by_cases hic : i = c <;> simp [hic, Function.update_of_ne h, Function.update_of_ne hit]

/-- Definitional expansion of `wireSumEquiv`. -/
theorem wireSumEquiv_def (c t : Fin 5) (h : c ≠ t) (x : Fin 5 → ZMod 5) :
    wireSumEquiv c t h x =
      let p := QuantumInformation.quditSumEquiv 5 (x c, x t)
      Function.update (Function.update x c p.1) t p.2 := (rfl)

/-- Two-qudit $\mathrm{SUM}$ unitary operator acting on wires $(c, t)$ of a $5$-qudit register. -/
noncomputable def wireSumOp (c t : Fin 5) (h : c ≠ t) :
    EuclideanSpace ℂ (Fin 5 → ZMod 5) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 5 → ZMod 5) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (wireSumEquiv c t h)

/-- Definitional expansion of `wireSumOp`. -/
theorem wireSumOp_def (c t : Fin 5) (h : c ≠ t) :
    wireSumOp c t h = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (wireSumEquiv c t h) := (rfl)

private lemma wireSumOp_single (c t : Fin 5) (h : c ≠ t) (x : Fin 5 → ZMod 5) :
    wireSumOp c t h (EuclideanSpace.single x (1 : ℂ)) =
      EuclideanSpace.single (Function.update x t (x c + x t)) (1 : ℂ) := by
  rw [wireSumOp_def, EuclideanSpace.piLpCongrLeft_single]
  congr 1; ext i; rw [wireSumEquiv_def, QuantumInformation.quditSumEquiv_apply]; dsimp only
  by_cases hit : i = t
  · subst hit; simp
  · by_cases hic : i = c <;> simp [hic, Function.update_of_ne hit]

/-- Single-qudit $\mathrm{DFT}_5$ linear operator acting on wire $w$ of a $5$-qudit register. -/
noncomputable def wireDFTOp (w : Fin 5) :
    EuclideanSpace ℂ (Fin 5 → ZMod 5) →ₗ[ℂ] EuclideanSpace ℂ (Fin 5 → ZMod 5) where
  toFun ψ := WithLp.toLp 2 fun x : Fin 5 → ZMod 5 ↦
    (quditDFTGate 5 (WithLp.toLp 2 fun u : ZMod 5 ↦ ψ.ofLp (Function.update x w u))).ofLp (x w)
  map_add' ψ φ := by
    ext x
    have hslice : (WithLp.toLp 2 fun u : ZMod 5 ↦ (ψ + φ).ofLp (Function.update x w u)) =
        (WithLp.toLp 2 fun u : ZMod 5 ↦ ψ.ofLp (Function.update x w u)) +
          (WithLp.toLp 2 fun u : ZMod 5 ↦ φ.ofLp (Function.update x w u)) := by ext u; rfl
    change (quditDFTGate 5 _).ofLp (x w) =
      (quditDFTGate 5 _).ofLp (x w) + (quditDFTGate 5 _).ofLp (x w)
    rw [hslice, map_add]; rfl
  map_smul' c ψ := by
    ext x
    have hslice : (WithLp.toLp 2 fun u : ZMod 5 ↦ (c • ψ).ofLp (Function.update x w u)) =
        c • (WithLp.toLp 2 fun u : ZMod 5 ↦ ψ.ofLp (Function.update x w u)) := by ext u; rfl
    change (quditDFTGate 5 _).ofLp (x w) = c * (quditDFTGate 5 _).ofLp (x w)
    rw [hslice, map_smul]; rfl

/-- Definitional expansion of `wireDFTOp`. -/
theorem wireDFTOp_def (w : Fin 5) (ψ : EuclideanSpace ℂ (Fin 5 → ZMod 5)) (x : Fin 5 → ZMod 5) :
    (wireDFTOp w ψ).ofLp x =
      (quditDFTGate 5 (WithLp.toLp 2 fun u : ZMod 5 ↦ ψ.ofLp (Function.update x w u))).ofLp
        (x w) := (rfl)

private lemma update_eq_iff_and {w : Fin 5} (x x₀ : Fin 5 → ZMod 5) (y : ZMod 5) :
    Function.update x w y = x₀ ↔ (y = x₀ w ∧ ∀ i : Fin 5, ¬ i = w → x i = x₀ i) :=
  ⟨fun h ↦ ⟨by simpa using congr_fun h w,
      fun i hi ↦ by simpa [Function.update_of_ne hi] using congr_fun h i⟩,
   fun ⟨h1, h2⟩ ↦ by subst h1; ext i; by_cases hi : i = w <;> simp [hi, h2]⟩

private lemma sum_ite_eq_and (P : Prop) [Decidable P] (u₀ : ZMod 5) (f : ZMod 5 → ℂ) :
    (∑ u : ZMod 5, if u = u₀ ∧ P then f u else 0) = if P then f u₀ else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma wireDFTOp_single (w : Fin 5) (x₀ : Fin 5 → ZMod 5) :
    wireDFTOp w (EuclideanSpace.single x₀ (1 : ℂ)) =
      ((1 : ℂ) / (√(5 : ℝ) : ℂ)) • ∑ y : ZMod 5,
        (QuantumInformation.stdPrimitiveRoot 5 ^ ((x₀ w).val * y.val)) •
          EuclideanSpace.single (Function.update x₀ w y) (1 : ℂ) := by
  classical
  ext x
  have hlhs : (wireDFTOp w (EuclideanSpace.single x₀ (1 : ℂ))).ofLp x =
      ((1 : ℂ) / (√(5 : ℝ) : ℂ)) * if ∀ i : Fin 5, ¬ i = w → x i = x₀ i then
        QuantumInformation.stdPrimitiveRoot 5 ^ ((x₀ w).val * (x w).val) else 0 := by
    rw [wireDFTOp_def, quditDFTGate_def, QuantumInformation.quditDFTOp_apply]
    congr 1; simp_rw [single_ofLp_eq_ite, update_eq_iff_and x x₀, mul_ite, mul_one, mul_zero]
    exact sum_ite_eq_and _ (x₀ w) _
  have hrhs : (((1 : ℂ) / (√(5 : ℝ) : ℂ)) • ∑ y : ZMod 5,
      (QuantumInformation.stdPrimitiveRoot 5 ^ ((x₀ w).val * y.val)) •
        EuclideanSpace.single (Function.update x₀ w y) (1 : ℂ)).ofLp x =
      ((1 : ℂ) / (√(5 : ℝ) : ℂ)) * if ∀ i : Fin 5, ¬ i = w → x i = x₀ i then
        QuantumInformation.stdPrimitiveRoot 5 ^ ((x₀ w).val * (x w).val) else 0 := by
    have hsum : (∑ y : ZMod 5, (QuantumInformation.stdPrimitiveRoot 5 ^ ((x₀ w).val * y.val)) •
        EuclideanSpace.single (Function.update x₀ w y) (1 : ℂ)).ofLp x =
      ∑ y : ZMod 5, (QuantumInformation.stdPrimitiveRoot 5 ^ ((x₀ w).val * y.val)) *
        (EuclideanSpace.single (Function.update x₀ w y) (1 : ℂ)).ofLp x := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [PiLp.smul_apply, smul_eq_mul, hsum]; congr 1
    simp_rw [single_ofLp_eq_ite, eq_comm (a := x), update_eq_iff_and x₀ x, mul_ite, mul_one,
      mul_zero]
    rw [sum_ite_eq_and]
    by_cases hrest : ∀ i : Fin 5, ¬ i = w → x i = x₀ i
    · rw [ite_eq_left hrest, ite_eq_left fun i hi ↦ (hrest i hi).symm]
    · rw [ite_eq_right hrest, ite_eq_right fun h ↦ hrest fun i hi ↦ (h i hi).symm]
  exact hlhs.trans hrhs.symm

private lemma wireSumOp_iterate_single (c t : Fin 5) (h : c ≠ t) :
    ∀ (m : ℕ) (x : Fin 5 → ZMod 5),
      (wireSumOp c t h)^[m] (EuclideanSpace.single x (1 : ℂ)) =
        EuclideanSpace.single (Function.update x t ((m : ZMod 5) * x c + x t)) (1 : ℂ)
  | 0, x => by simp
  | m + 1, x => by
    rw [Function.iterate_succ_apply', wireSumOp_iterate_single c t h m x, wireSumOp_single]
    congr 1; ext i
    by_cases hit : i = t
    · subst hit; simp [Function.update_of_ne h]; ring
    · simp [Function.update_of_ne hit]

/-- Applying $13$ two-qudit `wireSumOp` gates and one single-qudit `wireDFTOp` gate to
$|a, 0, 0, 0, 0\rangle$ prepares `fig1State a`. -/
theorem fig1State_eq_circuit (a : ZMod 5) :
    let ψ₀ : EuclideanSpace ℂ (Fin 5 → ZMod 5) :=
      EuclideanSpace.single ![a, 0, 0, 0, 0] (1 : ℂ)
    let ψ₁ := (wireSumOp 0 1 (by decide))^[4] ψ₀
    let ψ₂ := (wireSumOp 0 2 (by decide))^[2] ψ₁
    let ψ₃ := (wireSumOp 0 3 (by decide))^[3] ψ₂
    let ψ₄ := wireDFTOp 4 ψ₃
    let ψ₅ := wireSumOp 4 0 (by decide) (wireSumOp 4 1 (by decide)
      (wireSumOp 4 2 (by decide) (wireSumOp 4 3 (by decide) ψ₄)))
    ψ₅ = fig1State a := by
  dsimp only
  have h123 : (wireSumOp 0 3 (by decide))^[3] ((wireSumOp 0 2 (by decide))^[2]
      ((wireSumOp 0 1 (by decide))^[4] (EuclideanSpace.single ![a, 0, 0, 0, 0] (1 : ℂ)))) =
      EuclideanSpace.single ![a, 4 * a, 2 * a, 3 * a, 0] (1 : ℂ) := by
    rw [wireSumOp_iterate_single, wireSumOp_iterate_single, wireSumOp_iterate_single]
    congr 1; ext i; fin_cases i <;> simp
  rw [h123, wireDFTOp_single, map_smul, map_smul, map_smul, map_smul,
    map_sum, map_sum, map_sum, map_sum, fig1State_def]
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h0val : (![a, 4 * a, 2 * a, 3 * a, 0] (4 : Fin 5)).val = 0 := rfl
  rw [h0val, zero_mul, pow_zero, one_smul, wireSumOp_single, wireSumOp_single,
    wireSumOp_single, wireSumOp_single]
  congr 1; ext i; fin_cases i <;> simp [add_comm]

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Canonical equivalence $\mathrm{Fin}\,5 \simeq \mathrm{ZMod}\,5$ mapping
$i \mapsto (i.1 : \mathrm{ZMod}\,5)$ with inverse $x \mapsto \langle x.\mathrm{val},
x.\mathrm{val\_lt}\rangle$. -/
def finEquivZMod5 : Fin 5 ≃ ZMod 5 where
  toFun i := (i.val : ZMod 5)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  right_inv x := ZMod.natCast_zmod_val x

/-- Forward application of `finEquivZMod5`. -/
@[simp, grind =] theorem finEquivZMod5_apply (i : Fin 5) :
    finEquivZMod5 i = (i.val : ZMod 5) := (rfl)

/-- Inverse application of `finEquivZMod5`. -/
@[simp, grind =] theorem finEquivZMod5_symm_apply (x : ZMod 5) :
    finEquivZMod5.symm x = ⟨x.val, x.val_lt⟩ := (rfl)

/-- Reindexing of a $5$-tuple `Fin 5 → ZMod 5` to a coordinate vector `ZMod 5 → ZMod 5` via
`x ↦ v ⟨x.val, x.val_lt⟩`. -/
def zmod5VecOfFin5 (v : Fin 5 → ZMod 5) : ZMod 5 → ZMod 5 := fun x ↦ v ⟨x.val, x.val_lt⟩

/-- Definitional expansion of `zmod5VecOfFin5`. -/
theorem zmod5VecOfFin5_def (v : Fin 5 → ZMod 5) :
    zmod5VecOfFin5 v = fun x ↦ v ⟨x.val, x.val_lt⟩ := (rfl)

/-- Coordinate evaluation of `zmod5VecOfFin5`. -/
@[simp, grind =] theorem zmod5VecOfFin5_apply (v : Fin 5 → ZMod 5) (x : ZMod 5) :
    zmod5VecOfFin5 v x = v ⟨x.val, x.val_lt⟩ := (rfl)

private lemma zmod5VecOfFin5_add (u v : Fin 5 → ZMod 5) :
    zmod5VecOfFin5 (u + v) = zmod5VecOfFin5 u + zmod5VecOfFin5 v := rfl

private lemma zmod5VecOfFin5_smul (c : ZMod 5) (v : Fin 5 → ZMod 5) :
    zmod5VecOfFin5 (c • v) = c • zmod5VecOfFin5 v := rfl

private lemma mem_dual_of_linear (c₀ c₁ : ZMod 5) (v : Fin 5 → ZMod 5)
    (hv : ∀ x : ZMod 5, c₀ + c₁ * x = v ⟨x.val, x.val_lt⟩) :
    zmod5VecOfFin5 v ∈
      Submodule.euclideanDual (TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3) := by
  rw [InformationTheory.euclideanDual_reedSolomonCode_zmod_id (by decide),
    TauCeti.mem_reedSolomonCode]
  refine ⟨Polynomial.monomial (0 : Fin 2) c₀ + Polynomial.monomial (1 : Fin 2) c₁,
    Submodule.add_mem _ (Polynomial.monomial_coe_mem_degreeLT (0 : Fin 2) c₀)
      (Polynomial.monomial_coe_mem_degreeLT (1 : Fin 2) c₁), fun x ↦ ?_⟩
  simpa [Polynomial.eval_add, Polynomial.eval_monomial] using hv x

/-- The slope vector $(0, 1, 2, 3, 4)$ belongs to the Euclidean dual code
$\mathrm{RS}_5(3)^\perp = \mathrm{RS}_5(2)$ over $\mathrm{ZMod}\,5$. -/
theorem fig1SlopeVec_mem_euclideanDual :
    zmod5VecOfFin5 ![0, 1, 2, 3, 4] ∈
      Submodule.euclideanDual (TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3) :=
  mem_dual_of_linear 0 1 _ fun x ↦ by fin_cases x <;> decide

/-- The Euclidean dual code $\mathrm{RS}_5(3)^\perp$ over $\mathrm{ZMod}\,5$ has size $25$. -/
theorem natCard_euclideanDual_reedSolomonCode_five :
    Nat.card (Submodule.euclideanDual (TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3)) = 25 := by
  have hdim : Module.finrank (ZMod 5)
      (Submodule.euclideanDual (TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3)) = 5 - 3 :=
    (qrs_css_parameters 5 3 (by decide) (by decide)).2.2.1
  rw [← FiniteField.pow_finrank_eq_natCard 5, hdim]; rfl

/-- Five-qudit CSS $X$-stabilizer shift unitary $|x\rangle \mapsto |x + (0, 1, 2, 3, 4)\rangle$
associated with $(0, 1, 2, 3, 4) \in \mathrm{RS}_5(3)^\perp$. -/
noncomputable def fig1XStabSlopeOp :
    EuclideanSpace ℂ (Fin 5 → ZMod 5) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 5 → ZMod 5) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight ![0, 1, 2, 3, 4])

/-- Definitional expansion of `fig1XStabSlopeOp`. -/
theorem fig1XStabSlopeOp_def :
    fig1XStabSlopeOp =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight ![0, 1, 2, 3, 4]) := (rfl)

/-- Action of `fig1XStabSlopeOp` on a computational basis ket. -/
@[simp, grind =] theorem fig1XStabSlopeOp_single (x : Fin 5 → ZMod 5) (c : ℂ) :
    fig1XStabSlopeOp (EuclideanSpace.single x c) =
      EuclideanSpace.single (x + ![0, 1, 2, 3, 4]) c := by
  rw [fig1XStabSlopeOp_def, EuclideanSpace.piLpCongrLeft_single]; rfl

/-- Counterexample showing that the $13$-$\mathrm{SUM}$, single-$\mathrm{DFT}$ $5$-qudit circuit
does not prepare $[[5, 1, 3]]_5$ CSS codewords: the support vector $(1, 4, 2, 3, 0)$ (realized at
$a = 1, b = 0$) does not belong to $\mathrm{RS}_5(3)$, and for every $a \in \mathrm{ZMod}\,5$ the
prepared state `fig1State a` is mapped to an orthogonal state by the CSS $X$-stabilizer shift
`fig1XStabSlopeOp`. -/
theorem erratum_sec2_fig1_not_qrs_css (a : ZMod 5) :
    zmod5VecOfFin5 ![1, 4, 2, 3, 0] ∉ TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3 ∧
      ⟪fig1State a, fig1XStabSlopeOp (fig1State a)⟫_ℂ = 0 := by
  refine ⟨fun hmem ↦ absurd (Submodule.mem_euclideanDual.mp fig1SlopeVec_mem_euclideanDual _ hmem)
    (by decide), ?_⟩
  rw [fig1State_def, map_smul, map_sum, inner_smul_left, inner_smul_right]
  have hsum :
      ⟪∑ b₁ : ZMod 5, EuclideanSpace.single (fig1Tuple a b₁) (1 : ℂ),
        ∑ b₂ : ZMod 5, fig1XStabSlopeOp (EuclideanSpace.single (fig1Tuple a b₂) (1 : ℂ))⟫_ℂ =
        0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun b₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
    rw [fig1XStabSlopeOp_single, EuclideanSpace.inner_single_left, single_ofLp_eq_ite]
    have hne : fig1Tuple a b₁ ≠ fig1Tuple a b₂ + ![0, 1, 2, 3, 4] := fun heq ↦ by
      have hb : b₁ = b₂ := by simpa [fig1Tuple] using congr_fun heq 0
      have h4 : b₁ = b₂ + 4 := by simpa [fig1Tuple] using congr_fun heq 4
      subst hb; fin_cases b₁ <;> cases h4
    rw [ite_eq_right hne, mul_zero]
  change _ * (_ * ⟪∑ b₁ : ZMod 5, EuclideanSpace.single (fig1Tuple a b₁) (1 : ℂ),
    ∑ b₂ : ZMod 5, fig1XStabSlopeOp (EuclideanSpace.single (fig1Tuple a b₂) (1 : ℂ))⟫_ℂ) = 0
  rw [hsum, mul_zero, mul_zero]

/-- Codeword support parameterization $a(1, 3, 1, 0, 0) + b_1(4, 3, 2, 1, 0) + b_2(2, 3, 4, 0, 1)$
for the repaired $5$-qudit $[[5, 1, 3]]_5$ CSS encoder over $\mathrm{ZMod}\,5$. -/
def qrs5RepairedTuple (a b₁ b₂ : ZMod 5) : Fin 5 → ZMod 5 :=
  a • ![1, 3, 1, 0, 0] + b₁ • ![4, 3, 2, 1, 0] + b₂ • ![2, 3, 4, 0, 1]

/-- Definitional expansion of `qrs5RepairedTuple`. -/
theorem qrs5RepairedTuple_def (a b₁ b₂ : ZMod 5) :
    qrs5RepairedTuple a b₁ b₂ =
      a • ![1, 3, 1, 0, 0] + b₁ • ![4, 3, 2, 1, 0] + b₂ • ![2, 3, 4, 0, 1] := (rfl)

/-- Explicit coordinate formula for `qrs5RepairedTuple`. -/
theorem qrs5RepairedTuple_eq_vec (a b₁ b₂ : ZMod 5) :
    qrs5RepairedTuple a b₁ b₂ =
      ![a + 4 * b₁ + 2 * b₂, 3 * a + 3 * b₁ + 3 * b₂, a + 2 * b₁ + 4 * b₂, b₁, b₂] := by
  rw [qrs5RepairedTuple_def]; ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

private lemma qrs5RepairedTuple_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ZMod 5}
    (h : qrs5RepairedTuple a₁ b₁ c₁ = qrs5RepairedTuple a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rw [qrs5RepairedTuple_eq_vec, qrs5RepairedTuple_eq_vec] at h
  have hb : b₁ = b₂ := congr_fun h 3; have hc : c₁ = c₂ := congr_fun h 4
  have ha : a₁ + 4 * b₁ + 2 * c₁ = a₂ + 4 * b₂ + 2 * c₂ := congr_fun h 0
  rw [hb, hc] at ha; exact ⟨add_right_cancel (add_right_cancel ha), hb, hc⟩

/-- Five-qudit codeword state $(1 / 5) \sum_{b_1, b_2 \in \mathrm{ZMod}\,5}
|\mathrm{qrs5RepairedTuple}(a, b_1, b_2)\rangle$ of the $[[5, 1, 3]]_5$ CSS Quantum Reed–Solomon
code. -/
noncomputable def qrs5RepairedState (a : ZMod 5) : EuclideanSpace ℂ (Fin 5 → ZMod 5) :=
  ((1 : ℂ) / (5 : ℂ)) • ∑ b₁ : ZMod 5, ∑ b₂ : ZMod 5,
    EuclideanSpace.single (qrs5RepairedTuple a b₁ b₂) (1 : ℂ)

/-- Definitional expansion of `qrs5RepairedState`. -/
theorem qrs5RepairedState_def (a : ZMod 5) :
    qrs5RepairedState a = ((1 : ℂ) / (5 : ℂ)) • ∑ b₁ : ZMod 5, ∑ b₂ : ZMod 5,
      EuclideanSpace.single (qrs5RepairedTuple a b₁ b₂) (1 : ℂ) := (rfl)

/-- In $\mathrm{ZMod}\,5$, the stabilizer generators $(4, 3, 2, 1, 0)$ and $(2, 3, 4, 0, 1)$ lie
in $\mathrm{RS}_5(3)^\perp = \mathrm{RS}_5(2)$, while the logical generator $(1, 3, 1, 0, 0)$ lies
in $\mathrm{RS}_5(3) \setminus \mathrm{RS}_5(3)^\perp$. -/
theorem qrs5Repaired_generators_mem :
    let C := TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3
    zmod5VecOfFin5 ![4, 3, 2, 1, 0] ∈ Submodule.euclideanDual C ∧
      zmod5VecOfFin5 ![2, 3, 4, 0, 1] ∈ Submodule.euclideanDual C ∧
      zmod5VecOfFin5 ![1, 3, 1, 0, 0] ∈ C ∧
      zmod5VecOfFin5 ![1, 3, 1, 0, 0] ∉ Submodule.euclideanDual C := by
  dsimp only
  have h1 := mem_dual_of_linear 4 4 ![4, 3, 2, 1, 0] fun x ↦ by fin_cases x <;> decide
  have h2 := mem_dual_of_linear 2 1 ![2, 3, 4, 0, 1] fun x ↦ by fin_cases x <;> decide
  have hg : zmod5VecOfFin5 ![1, 3, 1, 0, 0] ∈
      TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3 := by
    rw [TauCeti.mem_reedSolomonCode]
    refine ⟨Polynomial.monomial (0 : Fin 3) 1 + Polynomial.monomial (1 : Fin 3) 4 +
        Polynomial.monomial (2 : Fin 3) 3,
      Submodule.add_mem _ (Submodule.add_mem _ (Polynomial.monomial_coe_mem_degreeLT (0 : Fin 3) 1)
        (Polynomial.monomial_coe_mem_degreeLT (1 : Fin 3) 4))
        (Polynomial.monomial_coe_mem_degreeLT (2 : Fin 3) 3), fun x ↦ ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_monomial,
      Polynomial.eval_monomial, Polynomial.eval_monomial]; fin_cases x <;> decide
  exact ⟨h1, h2, hg, fun hdual ↦ absurd (Submodule.mem_euclideanDual'.mp hdual _ hg) (by decide)⟩

/-- Every support vector `qrs5RepairedTuple a b₁ b₂` reindexes into the classical $[5, 3, 3]_5$
Reed–Solomon code $\mathrm{RS}_5(3)$. -/
theorem qrs5RepairedTuple_mem_reedSolomonCode (a b₁ b₂ : ZMod 5) :
    zmod5VecOfFin5 (qrs5RepairedTuple a b₁ b₂) ∈
      TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3 := by
  obtain ⟨h1, h2, hg, _⟩ := qrs5Repaired_generators_mem
  have hle := InformationTheory.euclideanDual_le_reedSolomonCode_zmod_id
    (p := 5) (K := 3) (by decide) (by decide)
  rw [qrs5RepairedTuple_def, zmod5VecOfFin5_add, zmod5VecOfFin5_add, zmod5VecOfFin5_smul,
    zmod5VecOfFin5_smul, zmod5VecOfFin5_smul]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ a hg) (Submodule.smul_mem _ b₁ (hle h1)))
    (Submodule.smul_mem _ b₂ (hle h2))

private lemma wireSumOp_iterate_smul (c t : Fin 5) (h : c ≠ t) (m : ℕ) (z : ℂ)
    (ψ : EuclideanSpace ℂ (Fin 5 → ZMod 5)) :
    (wireSumOp c t h)^[m] (z • ψ) = z • (wireSumOp c t h)^[m] ψ := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma wireSumOp_iterate_sum (c t : Fin 5) (h : c ≠ t) (m : ℕ)
    (f : ZMod 5 → EuclideanSpace ℂ (Fin 5 → ZMod 5)) :
    (wireSumOp c t h)^[m] (∑ b : ZMod 5, f b) = ∑ b : ZMod 5, (wireSumOp c t h)^[m] (f b) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih, map_sum]

/-- Applying $22$ two-qudit `wireSumOp` gates and two single-qudit `wireDFTOp` gates on wires $3$
and $4$ to $|a, 0, 0, 0, 0\rangle$ prepares `qrs5RepairedState a`. -/
theorem qrs5RepairedState_eq_circuit (a : ZMod 5) :
    let ψ₀ : EuclideanSpace ℂ (Fin 5 → ZMod 5) :=
      EuclideanSpace.single ![a, 0, 0, 0, 0] (1 : ℂ)
    let ψ₁ := (wireSumOp 0 1 (by decide))^[3] ψ₀
    let ψ₂ := wireSumOp 0 2 (by decide) ψ₁
    let ψ₃ := wireDFTOp 3 ψ₂
    let ψ₄ := wireDFTOp 4 ψ₃
    let ψ₅ := (wireSumOp 3 2 (by decide))^[2] ((wireSumOp 3 1 (by decide))^[3]
      ((wireSumOp 3 0 (by decide))^[4] ψ₄))
    let ψ₆ := (wireSumOp 4 2 (by decide))^[4] ((wireSumOp 4 1 (by decide))^[3]
      ((wireSumOp 4 0 (by decide))^[2] ψ₅))
    ψ₆ = qrs5RepairedState a :=
  let ψ₀ : EuclideanSpace ℂ (Fin 5 → ZMod 5) :=
    EuclideanSpace.single ![a, 0, 0, 0, 0] (1 : ℂ)
  let ψ₁ := (wireSumOp 0 1 (by decide))^[3] ψ₀
  let ψ₂ := wireSumOp 0 2 (by decide) ψ₁
  let ψ₃ := wireDFTOp 3 ψ₂
  let ψ₄ := wireDFTOp 4 ψ₃
  let ψ₅ := (wireSumOp 3 2 (by decide))^[2] ((wireSumOp 3 1 (by decide))^[3]
    ((wireSumOp 3 0 (by decide))^[4] ψ₄))
  let ψ₆ := (wireSumOp 4 2 (by decide))^[4] ((wireSumOp 4 1 (by decide))^[3]
    ((wireSumOp 4 0 (by decide))^[2] ψ₅))
  show ψ₆ = qrs5RepairedState a from by
    have h2 : ψ₂ = EuclideanSpace.single ![a, 3 * a, a, 0, 0] (1 : ℂ) := by
      change wireSumOp 0 2 (by decide) ((wireSumOp 0 1 (by decide))^[3] ψ₀) = _
      rw [wireSumOp_iterate_single, wireSumOp_single]; congr 1; ext i; fin_cases i <;> simp
    have h3 : ψ₃ = ((1 : ℂ) / (√(5 : ℝ) : ℂ)) • ∑ b₁ : ZMod 5,
        EuclideanSpace.single ![a, 3 * a, a, b₁, 0] (1 : ℂ) := by
      change wireDFTOp 3 ψ₂ = _; rw [h2, wireDFTOp_single]; congr 1
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [show (![a, 3 * a, a, 0, 0] (3 : Fin 5)).val = 0 from rfl, zero_mul, pow_zero, one_smul]
      congr 1; ext i; fin_cases i <;> simp
    have h4 : ψ₄ = ((1 : ℂ) / (5 : ℂ)) • ∑ b₁ : ZMod 5, ∑ b₂ : ZMod 5,
        EuclideanSpace.single ![a, 3 * a, a, b₁, b₂] (1 : ℂ) := by
      change wireDFTOp 4 ψ₃ = _; rw [h3, map_smul, map_sum]
      have h4_inner : ∀ b₁ : ZMod 5, wireDFTOp 4 (EuclideanSpace.single ![a, 3 * a, a, b₁, 0] 1) =
          ((1 : ℂ) / (√(5 : ℝ) : ℂ)) • ∑ b₂ : ZMod 5,
            EuclideanSpace.single ![a, 3 * a, a, b₁, b₂] (1 : ℂ) := fun b₁ ↦ by
        rw [wireDFTOp_single]; congr 1; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        rw [show (![a, 3 * a, a, b₁, 0] (4 : Fin 5)).val = 0 from rfl, zero_mul, pow_zero, one_smul]
        congr 1; ext i; fin_cases i <;> simp
      simp_rw [h4_inner, ← Finset.smul_sum, smul_smul]; congr 1
      rw [one_div_mul_one_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h5 : ψ₅ = ((1 : ℂ) / (5 : ℂ)) • ∑ b₁ : ZMod 5, ∑ b₂ : ZMod 5,
        EuclideanSpace.single ![a + 4 * b₁, 3 * a + 3 * b₁, a + 2 * b₁, b₁, b₂] (1 : ℂ) := by
      change (wireSumOp 3 2 (by decide))^[2] ((wireSumOp 3 1 (by decide))^[3]
        ((wireSumOp 3 0 (by decide))^[4] ψ₄)) = _
      rw [h4, wireSumOp_iterate_smul, wireSumOp_iterate_smul, wireSumOp_iterate_smul]
      congr 1; rw [wireSumOp_iterate_sum, wireSumOp_iterate_sum, wireSumOp_iterate_sum]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [wireSumOp_iterate_sum, wireSumOp_iterate_sum, wireSumOp_iterate_sum]
      refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
      rw [wireSumOp_iterate_single, wireSumOp_iterate_single, wireSumOp_iterate_single]
      congr 1; ext i; fin_cases i <;> simp <;> ring
    change (wireSumOp 4 2 (by decide))^[4] ((wireSumOp 4 1 (by decide))^[3]
      ((wireSumOp 4 0 (by decide))^[2] ψ₅)) = _
    rw [h5, qrs5RepairedState_def, wireSumOp_iterate_smul, wireSumOp_iterate_smul,
      wireSumOp_iterate_smul]
    congr 1; rw [wireSumOp_iterate_sum, wireSumOp_iterate_sum, wireSumOp_iterate_sum]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [wireSumOp_iterate_sum, wireSumOp_iterate_sum, wireSumOp_iterate_sum]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [wireSumOp_iterate_single, wireSumOp_iterate_single, wireSumOp_iterate_single,
      qrs5RepairedTuple_eq_vec]
    congr 1; ext i; fin_cases i <;> simp <;> ring

private lemma inner_qrs5RepairedState_eq (a₁ a₂ : ZMod 5) :
    ⟪qrs5RepairedState a₁, qrs5RepairedState a₂⟫_ℂ = if a₁ = a₂ then 1 else 0 := by
  classical
  rw [qrs5RepairedState_def, qrs5RepairedState_def, inner_smul_left, inner_smul_right, ← mul_assoc]
  change star ((1 : ℂ) / (5 : ℂ)) * ((1 : ℂ) / (5 : ℂ)) * _ = _
  simp_rw [sum_inner, inner_sum]
  by_cases ha : a₁ = a₂
  · subst ha
    have hterm : ∀ b₁ c₁ b₂ c₂ : ZMod 5,
        ⟪EuclideanSpace.single (qrs5RepairedTuple a₁ b₁ c₁) (1 : ℂ),
          EuclideanSpace.single (qrs5RepairedTuple a₁ b₂ c₂) (1 : ℂ)⟫_ℂ =
          if b₂ = b₁ then (if c₂ = c₁ then 1 else 0) else 0 := fun b₁ c₁ b₂ c₂ ↦ by
      rw [EuclideanSpace.inner_single_left, single_ofLp_eq_ite, map_one, one_mul]
      by_cases hb : b₂ = b₁
      · subst hb
        by_cases hc : c₂ = c₁
        · subst hc; simp
        · simp [hc,
            show qrs5RepairedTuple a₁ b₂ c₁ ≠ qrs5RepairedTuple a₁ b₂ c₂ from
              fun h ↦ hc (qrs5RepairedTuple_inj h).2.2.symm]
      · simp [hb,
          show qrs5RepairedTuple a₁ b₁ c₁ ≠ qrs5RepairedTuple a₁ b₂ c₂ from
            fun h ↦ hb (qrs5RepairedTuple_inj h).2.1.symm]
    simp_rw [hterm, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one]
    simp; norm_num
  · have hzero : (∑ b₁ : ZMod 5, ∑ c₁ : ZMod 5, ∑ b₂ : ZMod 5, ∑ c₂ : ZMod 5,
        ⟪EuclideanSpace.single (qrs5RepairedTuple a₁ b₁ c₁) (1 : ℂ),
          EuclideanSpace.single (qrs5RepairedTuple a₂ b₂ c₂) (1 : ℂ)⟫_ℂ) = 0 :=
      Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun c₁ _ ↦
        Finset.sum_eq_zero fun b₂ _ ↦ Finset.sum_eq_zero fun c₂ _ ↦ by
          rw [EuclideanSpace.inner_single_left, single_ofLp_eq_ite,
            ite_eq_right fun h ↦ ha (qrs5RepairedTuple_inj h).1, mul_zero]
    rw [hzero, mul_zero, ite_eq_right ha]

/-- Every repaired $5$-qudit codeword state `qrs5RepairedState a` has unit norm. -/
theorem qrs5RepairedState_norm (a : ZMod 5) : ‖qrs5RepairedState a‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_qrs5RepairedState_eq a a]; simp

/-- Distinct logical inputs $a_1 \ne a_2 \in \mathrm{ZMod}\,5$ map to mutually orthogonal repaired
codeword states. -/
theorem qrs5RepairedState_inner_ne {a₁ a₂ : ZMod 5} (h : a₁ ≠ a₂) :
    ⟪qrs5RepairedState a₁, qrs5RepairedState a₂⟫_ℂ = 0 := by
  rw [inner_qrs5RepairedState_eq a₁ a₂]; simp [h]

private lemma eq_span_of_mem_dual_five {v : Fin 5 → ZMod 5}
    (hv : zmod5VecOfFin5 v ∈
      Submodule.euclideanDual (TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3)) :
    v = (v 3) • ![4, 3, 2, 1, 0] + (v 4) • ![2, 3, 4, 0, 1] := by
  rw [InformationTheory.euclideanDual_reedSolomonCode_zmod_id (by decide),
    TauCeti.mem_reedSolomonCode] at hv
  obtain ⟨f, hf, hfeval⟩ := hv
  have hfdeg : f.degree < (2 : ℕ) := Polynomial.mem_degreeLT.mp hf
  have hf_eq : f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X := by
    ext n; rcases n with _ | _ | n
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hfdeg (WithBot.coe_le_coe.mpr (Nat.le_add_left 2 n)))]
  have hv_eval : ∀ i : Fin 5, v i = f.coeff 0 + f.coeff 1 * (i.val : ZMod 5) := fun i ↦ by
    have hi := hfeval (i.val : ZMod 5)
    have hidx : (⟨((i.val : ZMod 5).val), (i.val : ZMod 5).val_lt⟩ : Fin 5) = i := by
      ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    rw [zmod5VecOfFin5_apply, hidx, id_eq] at hi; rw [← hi, hf_eq]; simp
  have hlin : ∀ (c₀ c₁ : ZMod 5) (i : Fin 5),
      c₀ + c₁ * (i.val : ZMod 5) =
        ((c₀ + c₁ * ((3 : Fin 5).val : ZMod 5)) • (![4, 3, 2, 1, 0] : Fin 5 → ZMod 5) +
          (c₀ + c₁ * ((4 : Fin 5).val : ZMod 5)) • (![2, 3, 4, 0, 1] : Fin 5 → ZMod 5)) i := by
    intro c₀ c₁ i; fin_cases c₀ <;> fin_cases c₁ <;> fin_cases i <;> decide
  ext i; rw [hv_eval i, hv_eval 3, hv_eval 4]; exact hlin (f.coeff 0) (f.coeff 1) i

/-- Every CSS $X$-stabilizer shift associated with $v \in \mathrm{RS}_5(3)^\perp$ leaves
`qrs5RepairedState a` invariant. -/
theorem qrs5RepairedState_xStab_of_mem_dual (a : ZMod 5) {v : Fin 5 → ZMod 5}
    (hv : zmod5VecOfFin5 v ∈
      Submodule.euclideanDual (TauCeti.reedSolomonCode (id : ZMod 5 → ZMod 5) 3)) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight v) (qrs5RepairedState a) =
      qrs5RepairedState a := by
  have hv_eq := eq_span_of_mem_dual_five hv
  rw [qrs5RepairedState_def, map_smul]; congr 1
  simp_rw [map_sum, EuclideanSpace.piLpCongrLeft_single]
  change (∑ b₁ : ZMod 5, ∑ b₂ : ZMod 5,
    EuclideanSpace.single (qrs5RepairedTuple a b₁ b₂ + v) (1 : ℂ)) = _
  have htuple : ∀ b₁ b₂ : ZMod 5,
      qrs5RepairedTuple a b₁ b₂ + v = qrs5RepairedTuple a (b₁ + v 3) (b₂ + v 4) := fun b₁ b₂ ↦ by
    conv_lhs => rw [hv_eq]
    simp only [qrs5RepairedTuple_def, add_smul]; abel
  simp_rw [htuple]
  refine (Equiv.sum_comp (Equiv.addRight (v 3)) fun b₁ ↦ ∑ b₂ : ZMod 5,
    EuclideanSpace.single (qrs5RepairedTuple a b₁ (b₂ + v 4)) (1 : ℂ)).trans ?_
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  exact Equiv.sum_comp (Equiv.addRight (v 4)) fun b₂ ↦
    EuclideanSpace.single (qrs5RepairedTuple a b₁ b₂) (1 : ℂ)

/-- The repaired codeword state `qrs5RepairedState a` is invariant under the CSS $X$-stabilizer
shift `fig1XStabSlopeOp`. -/
theorem qrs5RepairedState_xStab (a : ZMod 5) :
    fig1XStabSlopeOp (qrs5RepairedState a) = qrs5RepairedState a := by
  rw [fig1XStabSlopeOp_def]
  exact qrs5RepairedState_xStab_of_mem_dual a fig1SlopeVec_mem_euclideanDual

end QuantumReedSolomonCodes

end Papers.arxiv_2206_03712
