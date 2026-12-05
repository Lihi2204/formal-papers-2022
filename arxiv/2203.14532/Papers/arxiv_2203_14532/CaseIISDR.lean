module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Chong He, Shaodan
   Ma, Wen Chen, "Joint Active and Passive Beamforming Design for IRS-Aided
   Radar-Communication", arXiv:2203.14532 (v1), https://arxiv.org/abs/2203.14532. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Papers.arxiv_2203_14532.SystemModel
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Case II Semidefinite Relaxation, Trace-Ratio Lower Bound, Hadamard Schur PSD, and AO

Formalizes Section IV-A, Section IV-B, and the alternating-optimization (AO) outer loop of
Hua et al., *Joint Active and Passive Beamforming Design for IRS-Aided Radar-Communication*
(`arXiv:2203.14532v1`).

## Main declarations

- `sdrCovariance`, `caseIISDRObjective`, `IsCaseIISDRFeasible`,
  `IsCaseIISDRTraceRelaxedFeasible`: semidefinite relaxation `(P3)` of `(P1)` and its
  trace-relaxed unit-disk counterpart (`ISACV4.tex:500-530`).
- `trace_mul_inv_ge_div_trace`, `radarSinr_ge_trace_div`,
  `IsCaseIISDRTraceRelaxedFeasible.isCaseIISDRFeasible`: matrix trace-ratio lower bound via
  Loewner inversion antitonicity and trace-relaxation soundness (`ISACV4.tex:520-526`).
- `IsP31Feasible`, `convexOn_crossCorrPenalty`, `convex_isP31Feasible`: transmit covariance
  subproblem `(P3_1)` and convexity of its feasible set (`ISACV4.tex:534-540`).
- `caseII_f1`, `caseII_f2`, `caseII_f2BarLB`, `caseII_f2LB`, `caseII_f1_eq`, `caseII_f2_eq`,
  `caseII_f2LB_le`, `convexOn_caseII_f1`: quadratic channel expansions and first-order minorizer
  for the IRS phase subproblem (`ISACV4.tex:549-574`).
- `hadamardIntfMat`, `trace_irsInterf_eq_hadamard`, `hadamardIntfMat_posSemidef`,
  `convexOn_trace_irsInterf`: Hadamard product identity for IRS self-interference and Schur
  product convexity (`ISACV4.tex:578-581`).
- `IsP33Feasible`, `IsP43Feasible`, `convex_isP33Feasible`, `convex_isP43Feasible`,
  `IsP43Feasible.isP33Feasible`, `IsP33Feasible.isP31Feasible`: convexified IRS phase
  subproblems `(P3_3)` and `(P4_3)` (`ISACV4.tex:586-603`).
- `isP43Feasible_self_of_isP31Feasible`, `algorithm2_outer_step_monotone`,
  `algorithm2_iterate_monotone`: AO outer-step feasibility and objective monotonicity
  (`ISACV4.tex:604-617`).

## Source correspondence

- `ISACV4.tex:500-518` (`\eqref{P3}`): `sdrCovariance`, `caseIISDRObjective`,
  `IsCaseIISDRFeasible`.
- `ISACV4.tex:520-530` (`\eqref{P3_const2}`, `\eqref{P3_phase}`): `trace_mul_inv_ge_div_trace`,
  `radarSinr_ge_trace_div`, `IsCaseIISDRTraceRelaxedFeasible`.
- `ISACV4.tex:534-540` (`\eqref{P3_1}`): `IsP31Feasible`, `convex_isP31Feasible`.
- `ISACV4.tex:549-574` (`\eqref{P3_2_F1}`–`\eqref{P3_2_F2}`): `caseII_f1`, `caseII_f2`,
  `caseII_f2BarLB`, `caseII_f2LB`, `caseII_f1_eq`, `caseII_f2_eq`, `caseII_f2LB_le`,
  `convexOn_caseII_f1`.
- `ISACV4.tex:578-581` (`\eqref{functionofv}`): `hadamardIntfMat`,
  `trace_irsInterf_eq_hadamard`, `hadamardIntfMat_posSemidef`, `convexOn_trace_irsInterf`.
- `ISACV4.tex:586-603` (`\eqref{P3_3}`, `\eqref{P4_3}`): `IsP33Feasible`, `IsP43Feasible`,
  `convex_isP33Feasible`, `convex_isP43Feasible`, `IsP43Feasible.isP33Feasible`,
  `IsP33Feasible.isP31Feasible`.
- `ISACV4.tex:604-617`: `isP43Feasible_self_of_isP31Feasible`, `algorithm2_outer_step_monotone`,
  `algorithm2_iterate_monotone`.

## Formalization Notes

None in Section IV-A, Section IV-B, and the AO update step of `ISACV4.tex:496-617`.
-/

public section

namespace Papers.arxiv_2203_14532

open scoped ComplexConjugate ComplexOrder Matrix MatrixOrder

/-! ### Private Convexity and Quadratic-Form Helpers -/

private lemma convex_setOfPred_posSemidef {n : Type*} :
    Convex ℝ {X : Matrix n n ℂ | X.PosSemidef} := by
  intro X hX Y hY a b ha hb _
  exact (hX.smul ha).add (hY.smul hb)

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hs
  | @insert i t hi ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert i t, f j x) =
        f i + fun x ↦ ∑ j ∈ t, f j x := by
      ext x
      simp [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma convexOn_real_normSq_ℂ : ConvexOn ℝ Set.univ (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    simpa [smul_eq_mul] using
      convexOn_univ_norm.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hgap :
      (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * (a + b) - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
    ring
  rw [hab, mul_one] at hgap
  have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma convexOn_quadForm_posSemidef {m : Type*} [Fintype m]
    {Q : Matrix m m ℂ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (fun u : m → ℂ ↦ (star u ⬝ᵥ (Q *ᵥ u)).re) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm : (star x ⬝ᵥ (Q *ᵥ y)).re = (star y ⬝ᵥ (Q *ᵥ x)).re := by
    rw [← Complex.conj_re (star y ⬝ᵥ (Q *ᵥ x)), ← RCLike.star_def,
      hQ.isHermitian.star_dotProduct_mulVec_comm y x]
  have hreal (r : ℝ) (z : m → ℂ) : r • z = (r : ℂ) • z := funext fun _ ↦ Complex.real_smul
  have hsmul (r : ℝ) (z : m → ℂ) : star (r • z) = (r : ℂ) • star z := by
    ext i
    simp [Complex.real_smul, RCLike.star_def, Complex.conj_ofReal]
  have hexp :
      (star (a • x + b • y) ⬝ᵥ (Q *ᵥ (a • x + b • y))).re =
        a ^ 2 * (star x ⬝ᵥ (Q *ᵥ x)).re + 2 * a * b * (star x ⬝ᵥ (Q *ᵥ y)).re +
          b ^ 2 * (star y ⬝ᵥ (Q *ᵥ y)).re := by
    rw [star_add, hsmul a x, hsmul b y, hreal a x, hreal b y, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hsymm]
    ring
  have hdiff :
      (star (x - y) ⬝ᵥ (Q *ᵥ (x - y))).re =
        (star x ⬝ᵥ (Q *ᵥ x)).re - 2 * (star x ⬝ᵥ (Q *ᵥ y)).re +
          (star y ⬝ᵥ (Q *ᵥ y)).re := by
    simp only [star_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, Complex.sub_re]
    rw [hsymm]
    ring
  have hnonneg : 0 ≤ a * b * (star (x - y) ⬝ᵥ (Q *ᵥ (x - y))).re :=
    mul_nonneg (mul_nonneg ha hb) (hQ.re_dotProduct_nonneg (x - y))
  have hid :
      (a * (star x ⬝ᵥ (Q *ᵥ x)).re + b * (star y ⬝ᵥ (Q *ᵥ y)).re) * (a + b) -
        (a ^ 2 * (star x ⬝ᵥ (Q *ᵥ x)).re + 2 * a * b * (star x ⬝ᵥ (Q *ᵥ y)).re +
          b ^ 2 * (star y ⬝ᵥ (Q *ᵥ y)).re) =
        a * b * ((star x ⬝ᵥ (Q *ᵥ x)).re - 2 * (star x ⬝ᵥ (Q *ᵥ y)).re +
          (star y ⬝ᵥ (Q *ᵥ y)).re) := by
    ring
  rw [hab, mul_one, ← hdiff] at hid
  change (star (a • x + b • y) ⬝ᵥ (Q *ᵥ (a • x + b • y))).re ≤
    a * (star x ⬝ᵥ (Q *ᵥ x)).re + b * (star y ⬝ᵥ (Q *ᵥ y)).re
  rw [hexp]
  linarith [hid, hnonneg]

private lemma star_effUserChannel_split {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) (k : Fin K) :
    let hd := (ch.directUserChannel k).ofLp
    let DrGt := Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel
    (effUserChannel ch v k).ofLp = hd + DrGtᴴ *ᵥ (star v) := by
  intro hd DrGt
  ext n
  rw [effUserChannel_apply, Pi.add_apply]
  congr 1
  simp only [DrGt, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Pi.star_apply, star_mul, star_star]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-! ### Case II SDR Formulation and Trace-Relaxed Problem -/

/-- Total BS transmit covariance $\mathbf{R} = \sum_{k=1}^K \mathbf{W}_{c,k} + \mathbf{Z}_r$
for semidefinite relaxation (`ISACV4.tex:500`). -/
def sdrCovariance {K Nt : ℕ} (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) : Matrix (Fin Nt) (Fin Nt) ℂ :=
  (∑ k : Fin K, W k) + Z

lemma sdrCovariance_def {K Nt : ℕ} (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    sdrCovariance W Z = (∑ k : Fin K, W k) + Z := by
  rfl

@[simp, grind =] lemma sdrCovariance_add {K Nt : ℕ}
    (W₁ W₂ : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z₁ Z₂ : Matrix (Fin Nt) (Fin Nt) ℂ) :
    sdrCovariance (W₁ + W₂) (Z₁ + Z₂) = sdrCovariance W₁ Z₁ + sdrCovariance W₂ Z₂ := by
  simp only [sdrCovariance_def, Pi.add_apply, Finset.sum_add_distrib]
  abel

@[simp, grind =] lemma sdrCovariance_smul {K Nt : ℕ} (r : ℝ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    sdrCovariance (r • W) (r • Z) = r • sdrCovariance W Z := by
  simp only [sdrCovariance_def, Pi.smul_apply, Finset.smul_sum, smul_add]

/-- Positive semidefiniteness of `sdrCovariance W Z` when all `W k` and `Z` are PSD. -/
theorem sdrCovariance_posSemidef {K Nt : ℕ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} (hW : ∀ k : Fin K, (W k).PosSemidef)
    (hZ : Z.PosSemidef) : (sdrCovariance W Z).PosSemidef :=
  (Matrix.posSemidef_sum Finset.univ fun k _ ↦ hW k).add hZ

/-- Hermitian symmetry of `sdrCovariance W Z` when all `W k` and `Z` are Hermitian. -/
theorem sdrCovariance_isHermitian {K Nt : ℕ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} (hW : ∀ k : Fin K, (W k).IsHermitian)
    (hZ : Z.IsHermitian) : (sdrCovariance W Z).IsHermitian :=
  (isSelfAdjoint_sum Finset.univ fun k _ ↦ hW k).add hZ

/-- Rank-one communication and general radar outer-product lift recovers `txCovariance`. -/
theorem sdrCovariance_txCovariance {K Nt : ℕ} (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) :
    sdrCovariance (fun k ↦ outerVec (wc k)) (∑ i : Fin Nt, outerVec (wr i)) =
      txCovariance wc wr := by
  rw [sdrCovariance_def, txCovariance_def]

/-- Total transmit power objective $\sum_{k=1}^K \mathrm{tr}(\mathbf{W}_{c,k}) +
\mathrm{tr}(\mathbf{Z}_r)$ of `\eqref{P3_obj}` (`ISACV4.tex:511`). -/
def caseIISDRObjective {K Nt : ℕ} (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) : ℝ :=
  (∑ k : Fin K, (W k).trace.re) + Z.trace.re

lemma caseIISDRObjective_def {K Nt : ℕ} (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    caseIISDRObjective W Z = (∑ k : Fin K, (W k).trace.re) + Z.trace.re := by
  rfl

/-- Equivalence between `caseIISDRObjective W Z` and `(sdrCovariance W Z).trace.re`. -/
theorem caseIISDRObjective_eq_trace {K Nt : ℕ} (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    caseIISDRObjective W Z = (sdrCovariance W Z).trace.re := by
  simp only [caseIISDRObjective_def, sdrCovariance_def, Matrix.trace_add, Matrix.trace_sum,
    Complex.add_re, Complex.re_sum]

/-- Agreement of `caseIISDRObjective` on rank-one communication outer products with
`totalTxPower`. -/
theorem caseIISDRObjective_txCovariance {K Nt : ℕ}
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) :
    caseIISDRObjective (fun k ↦ outerVec (wc k)) (∑ i : Fin Nt, outerVec (wr i)) =
      totalTxPower wc wr := by
  rw [caseIISDRObjective_eq_trace, sdrCovariance_txCovariance,
    ← totalTxPower_eq_trace_txCovariance]

/-- Nonnegativity of `caseIISDRObjective W Z` for PSD matrices `W k` and `Z`. -/
theorem caseIISDRObjective_nonneg {K Nt : ℕ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} (hW : ∀ k : Fin K, (W k).PosSemidef)
    (hZ : Z.PosSemidef) : 0 ≤ caseIISDRObjective W Z := by
  rw [caseIISDRObjective_eq_trace]
  exact (RCLike.nonneg_iff.mp (sdrCovariance_posSemidef hW hZ).trace_nonneg).1

/-- `ℝ`-linearity of the SDR transmit power objective `caseIISDRObjective`. -/
theorem isLinearMap_caseIISDRObjective (K Nt : ℕ) :
    IsLinearMap ℝ (fun p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ ↦
      caseIISDRObjective p.1 p.2) where
  map_add p q := by
    simp only [caseIISDRObjective_eq_trace, Prod.fst_add, Prod.snd_add, sdrCovariance_add,
      Matrix.trace_add, Complex.add_re]
  map_smul c p := by
    simp only [caseIISDRObjective_eq_trace, Prod.smul_fst, Prod.smul_snd, sdrCovariance_smul,
      Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

/-- Feasibility for Case II SDR Problem `\eqref{P3}` (`ISACV4.tex:509-518`). -/
def IsCaseIISDRFeasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) : Prop :=
  (∀ k : Fin K, (W k).PosSemidef) ∧
    Z.PosSemidef ∧
    isUnitModulus v ∧
    (∀ k : Fin K,
      (star (effUserChannel ch v k).ofLp ⬝ᵥ
          sdrCovariance W Z *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
        (1 / ch.commSinrMin k + 1) *
          (star (effUserChannel ch v k).ofLp ⬝ᵥ
            W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
    ch.radarSinrMin ≤ radarSinr ch v (sdrCovariance W Z) ∧
    crossCorrPenalty ch (sdrCovariance W Z) ≤ ch.crossCorrBound

lemma isCaseIISDRFeasible_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    IsCaseIISDRFeasible ch v W Z =
      ((∀ k : Fin K, (W k).PosSemidef) ∧
        Z.PosSemidef ∧
        isUnitModulus v ∧
        (∀ k : Fin K,
          (star (effUserChannel ch v k).ofLp ⬝ᵥ
              sdrCovariance W Z *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) *
              (star (effUserChannel ch v k).ofLp ⬝ᵥ
                W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
        ch.radarSinrMin ≤ radarSinr ch v (sdrCovariance W Z) ∧
        crossCorrPenalty ch (sdrCovariance W Z) ≤ ch.crossCorrBound) := by
  rfl

@[simp, grind =] lemma isCaseIISDRFeasible_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ} :
    IsCaseIISDRFeasible ch v W Z ↔
      (∀ k : Fin K, (W k).PosSemidef) ∧
        Z.PosSemidef ∧
        isUnitModulus v ∧
        (∀ k : Fin K,
          (star (effUserChannel ch v k).ofLp ⬝ᵥ
              sdrCovariance W Z *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) *
              (star (effUserChannel ch v k).ofLp ⬝ᵥ
                W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
        ch.radarSinrMin ≤ radarSinr ch v (sdrCovariance W Z) ∧
        crossCorrPenalty ch (sdrCovariance W Z) ≤ ch.crossCorrBound := by
  rfl

/-- Any feasible beamforming tuple for `\eqref{P1}` lifts to a feasible solution of `\eqref{P3}`
via rank-one communication outer products and summed radar outer products. -/
theorem IsCaseIIFeasible.isCaseIISDRFeasible {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)}
    (h : IsCaseIIFeasible ch v wc wr) :
    IsCaseIISDRFeasible ch v (fun k ↦ outerVec (wc k)) (∑ i : Fin Nt, outerVec (wr i)) := by
  rw [isCaseIIFeasible_iff] at h
  refine ⟨fun k ↦ outerVec_posSemidef (wc k),
    Matrix.posSemidef_sum Finset.univ fun i _ ↦ outerVec_posSemidef (wr i), h.1, fun k ↦ ?_,
    ?_, ?_⟩
  · rw [sdrCovariance_txCovariance]
    exact (commSinr_ge_iff_outerVec ch hwp v wc wr k).mp (h.2.1 k)
  · rw [sdrCovariance_txCovariance]
    exact h.2.2.1
  · rw [sdrCovariance_txCovariance]
    exact h.2.2.2

/-- Trace-relaxed and unit-disk-relaxed Case II SDR feasibility combining `\eqref{P3_const1}`,
`\eqref{P3_const2}`, `\eqref{P3_const3}`, and `\eqref{P3_phase}` (`ISACV4.tex:523-530`). -/
def IsCaseIISDRTraceRelaxedFeasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) : Prop :=
  (∀ k : Fin K, (W k).PosSemidef) ∧
    Z.PosSemidef ∧
    isSubUnitModulus v ∧
    (∀ k : Fin K,
      (star (effUserChannel ch v k).ofLp ⬝ᵥ
          sdrCovariance W Z *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
        (1 / ch.commSinrMin k + 1) *
          (star (effUserChannel ch v k).ofLp ⬝ᵥ
            W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
    ch.radarSinrMin *
        ((irsInterferenceMatrix ch v * sdrCovariance W Z *
          (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
      (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re ∧
    crossCorrPenalty ch (sdrCovariance W Z) ≤ ch.crossCorrBound

lemma isCaseIISDRTraceRelaxedFeasible_def {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    IsCaseIISDRTraceRelaxedFeasible ch v W Z =
      ((∀ k : Fin K, (W k).PosSemidef) ∧
        Z.PosSemidef ∧
        isSubUnitModulus v ∧
        (∀ k : Fin K,
          (star (effUserChannel ch v k).ofLp ⬝ᵥ
              sdrCovariance W Z *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) *
              (star (effUserChannel ch v k).ofLp ⬝ᵥ
                W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
        ch.radarSinrMin *
            ((irsInterferenceMatrix ch v * sdrCovariance W Z *
              (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
          (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re ∧
        crossCorrPenalty ch (sdrCovariance W Z) ≤ ch.crossCorrBound) := by
  rfl

@[simp, grind =] lemma isCaseIISDRTraceRelaxedFeasible_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ} :
    IsCaseIISDRTraceRelaxedFeasible ch v W Z ↔
      (∀ k : Fin K, (W k).PosSemidef) ∧
        Z.PosSemidef ∧
        isSubUnitModulus v ∧
        (∀ k : Fin K,
          (star (effUserChannel ch v k).ofLp ⬝ᵥ
              sdrCovariance W Z *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) *
              (star (effUserChannel ch v k).ofLp ⬝ᵥ
                W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
        ch.radarSinrMin *
            ((irsInterferenceMatrix ch v * sdrCovariance W Z *
              (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
          (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re ∧
        crossCorrPenalty ch (sdrCovariance W Z) ≤ ch.crossCorrBound := by
  rfl

/-! ### Trace-Ratio Lower Bound and Relaxation Soundness -/

/-- Any positive definite matrix is Loewner-bounded above by its real trace times the identity:
`Q ≤ Q.trace.re • 1`. -/
theorem posDef_le_trace_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) :
    Q ≤ Q.trace.re • (1 : Matrix n n ℂ) := by
  let U := hQ.isHermitian.eigenvectorUnitary
  let eig := hQ.isHermitian.eigenvalues
  have hQtr : Q.trace.re = ∑ i : n, eig i := by
    have htr := congrArg Complex.re hQ.isHermitian.trace_eq_sum_eigenvalues
    simpa [Complex.re_sum, Complex.ofReal_re] using htr
  have hle_eig (j : n) : eig j ≤ Q.trace.re :=
    hQtr ▸ Finset.single_le_sum (fun i _ ↦ (hQ.eigenvalues_pos i).le) (Finset.mem_univ j)
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ fun j ↦ Q.trace.re - eig j)
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun j ↦
    RCLike.nonneg_iff.mpr ⟨sub_nonneg.mpr (hle_eig j), rfl⟩
  have hD_eq :
      D = (Q.trace.re : ℂ) • (1 : Matrix n n ℂ) -
        Matrix.diagonal (RCLike.ofReal ∘ eig) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, Complex.real_smul, sub_eq_add_neg]
    · simp [D, hij]
  have hconj_id :
      (U : Matrix n n ℂ) * ((Q.trace.re : ℂ) • (1 : Matrix n n ℂ)) * (U : Matrix n n ℂ)ᴴ =
        Q.trace.re • (1 : Matrix n n ℂ) := by
    have hUU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
      simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self U
    have hsmul :
        (Q.trace.re : ℂ) • (1 : Matrix n n ℂ) = Q.trace.re • (1 : Matrix n n ℂ) := by
      ext i j
      simp [Complex.real_smul]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, hsmul]
  have hconj_Q :
      (U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ eig) * (U : Matrix n n ℂ)ᴴ = Q := by
    dsimp only [U, eig]
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hQ.isHermitian.spectral_theorem.symm
  have hsub :
      (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ = Q.trace.re • (1 : Matrix n n ℂ) - Q := by
    rw [hD_eq, Matrix.mul_sub, Matrix.sub_mul, hconj_id, hconj_Q]
  rw [Matrix.le_iff, ← hsub]
  exact hD.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

/-- Trace-ratio inequality for PSD numerator and positive-definite denominator:
$\mathrm{Re}\,\mathrm{tr}(P) / \mathrm{Re}\,\mathrm{tr}(Q) \le \mathrm{Re}\,\mathrm{tr}(P Q^{-1})$
(`ISACV4.tex:521`). -/
theorem trace_mul_inv_ge_div_trace {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosDef) :
    P.trace.re / Q.trace.re ≤ (P * Q⁻¹).trace.re := by
  by_cases hn : IsEmpty n
  · simp [Matrix.trace]
  have hne : Nonempty n := not_isEmpty_iff.mp hn
  have hQtr_pos : 0 < Q.trace.re := by
    obtain ⟨i₀⟩ := hne
    have hQtr : Q.trace.re = ∑ i : n, hQ.isHermitian.eigenvalues i := by
      have htr := congrArg Complex.re hQ.isHermitian.trace_eq_sum_eigenvalues
      simpa [Complex.re_sum, Complex.ofReal_re] using htr
    rw [hQtr]
    exact Finset.sum_pos' (fun i _ ↦ (hQ.eigenvalues_pos i).le)
      ⟨i₀, Finset.mem_univ i₀, hQ.eigenvalues_pos i₀⟩
  have hle := Matrix.PosDef.inv_le_inv hQ (posDef_le_trace_smul_one hQ)
  have hinv_smul :
      (Q.trace.re • (1 : Matrix n n ℂ))⁻¹ = (Q.trace.re)⁻¹ • (1 : Matrix n n ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hQtr_pos.ne',
      one_smul]
  rw [hinv_smul, Matrix.le_iff] at hle
  have hpair := hP.hermTraceInner_nonneg hle
  rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_smul_right,
    Matrix.hermTraceInner_def, Matrix.hermTraceInner_def, Matrix.mul_one] at hpair
  linarith [show (Q.trace.re)⁻¹ * P.trace.re = P.trace.re / Q.trace.re by
    rw [mul_comm, div_eq_mul_inv]]

/-- Trace-ratio lower bound on the exact Case II radar SINR (`ISACV4.tex:521`):
$\frac{\mathrm{Re}\,\mathrm{tr}(\mathbf{A}\mathbf{R}\mathbf{A}^H)}{\mathrm{Re}\,\mathrm{tr}
(\mathbf{B}\mathbf{R}\mathbf{B}^H) + \sigma^2 N_r} \le \mathrm{SINR}_r(\mathbf{v}, \mathbf{R})$.
-/
theorem radarSinr_ge_trace_div {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (hσ : 0 < ch.noiseVar) (v : Fin M → ℂ) {R : Matrix (Fin Nt) (Fin Nt) ℂ}
    (hR : R.PosSemidef) :
    (ch.targetMatrix * R * ch.targetMatrixᴴ).trace.re /
        ((irsInterferenceMatrix ch v * R * (irsInterferenceMatrix ch v)ᴴ).trace.re +
          ch.noiseVar * (Nr : ℝ)) ≤
      radarSinr ch v R := by
  let B := irsInterferenceMatrix ch v
  let P := ch.targetMatrix * R * ch.targetMatrixᴴ
  let Q := B * R * Bᴴ + (ch.noiseVar : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ)
  have hP : P.PosSemidef := hR.mul_mul_conjTranspose_same ch.targetMatrix
  have hBRB : (B * R * Bᴴ).PosSemidef := hR.mul_mul_conjTranspose_same B
  have hnoise : ((ch.noiseVar : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ)).PosDef := by
    have hsmul :
        (ch.noiseVar : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ) =
          ch.noiseVar • (1 : Matrix (Fin Nr) (Fin Nr) ℂ) := by
      ext i j
      simp [Complex.real_smul]
    rw [hsmul]
    exact Matrix.PosDef.one.smul hσ
  have hQ : Q.PosDef := Matrix.PosDef.posSemidef_add hBRB hnoise
  have hQtr : Q.trace.re = (B * R * Bᴴ).trace.re + ch.noiseVar * (Nr : ℝ) := by
    simp only [Q, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  have hineq := trace_mul_inv_ge_div_trace hP hQ
  rw [radarSinr_def]
  dsimp only [B, P, Q] at hineq hQtr
  rwa [hQtr] at hineq

/-- Soundness of trace relaxation: when `isUnitModulus v`, `ch.IsWellPosed`, and `0 < Nr`
(so the noise floor trace `σ² N_r` is positive), trace-relaxed feasibility implies feasibility for
`\eqref{P3}` (`ISACV4.tex:521-525`). -/
theorem IsCaseIISDRTraceRelaxedFeasible.isCaseIISDRFeasible {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ}
    (h : IsCaseIISDRTraceRelaxedFeasible ch v W Z) (hv : isUnitModulus v)
    (hwp : ch.IsWellPosed) (hNr : 0 < Nr) :
    IsCaseIISDRFeasible ch v W Z := by
  rw [isCaseIISDRTraceRelaxedFeasible_iff] at h
  rw [IrsRadcomChannels.isWellPosed_iff] at hwp
  refine ⟨h.1, h.2.1, hv, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
  let R := sdrCovariance W Z
  have hR : R.PosSemidef := sdrCovariance_posSemidef h.1 h.2.1
  have hBRB_nonneg :
      0 ≤ (irsInterferenceMatrix ch v * R * (irsInterferenceMatrix ch v)ᴴ).trace.re :=
    (RCLike.nonneg_iff.mp (hR.mul_mul_conjTranspose_same _).trace_nonneg).1
  have hNr_pos : (0 : ℝ) < (Nr : ℝ) := Nat.cast_pos.mpr hNr
  have hden_pos :
      0 < (irsInterferenceMatrix ch v * R * (irsInterferenceMatrix ch v)ᴴ).trace.re +
        ch.noiseVar * (Nr : ℝ) :=
    add_pos_of_nonneg_of_pos hBRB_nonneg (mul_pos hwp.1 hNr_pos)
  exact ((le_div_iff₀ hden_pos).mpr h.2.2.2.2.1).trans
    (radarSinr_ge_trace_div ch hwp.1 v hR)

/-! ### Transmit Covariance Subproblem and Convexity -/

/-- Feasibility for the fixed-phase transmit covariance subproblem `\eqref{P3_1}`
(`ISACV4.tex:534-540`). -/
def IsP31Feasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) : Prop :=
  (∀ k : Fin K, (W k).PosSemidef) ∧
    Z.PosSemidef ∧
    (∀ k : Fin K,
      (star (effUserChannel ch v k).ofLp ⬝ᵥ
          sdrCovariance W Z *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
        (1 / ch.commSinrMin k + 1) *
          (star (effUserChannel ch v k).ofLp ⬝ᵥ
            W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
    crossCorrPenalty ch (sdrCovariance W Z) ≤ ch.crossCorrBound ∧
    ch.radarSinrMin *
        ((irsInterferenceMatrix ch v * sdrCovariance W Z *
          (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
      (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re

lemma isP31Feasible_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    IsP31Feasible ch v W Z =
      ((∀ k : Fin K, (W k).PosSemidef) ∧
        Z.PosSemidef ∧
        (∀ k : Fin K,
          (star (effUserChannel ch v k).ofLp ⬝ᵥ
              sdrCovariance W Z *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) *
              (star (effUserChannel ch v k).ofLp ⬝ᵥ
                W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
        crossCorrPenalty ch (sdrCovariance W Z) ≤ ch.crossCorrBound ∧
        ch.radarSinrMin *
            ((irsInterferenceMatrix ch v * sdrCovariance W Z *
              (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
          (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re) := by
  rfl

@[simp, grind =] lemma isP31Feasible_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ} :
    IsP31Feasible ch v W Z ↔
      (∀ k : Fin K, (W k).PosSemidef) ∧
        Z.PosSemidef ∧
        (∀ k : Fin K,
          (star (effUserChannel ch v k).ofLp ⬝ᵥ
              sdrCovariance W Z *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) *
              (star (effUserChannel ch v k).ofLp ⬝ᵥ
                W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
        crossCorrPenalty ch (sdrCovariance W Z) ≤ ch.crossCorrBound ∧
        ch.radarSinrMin *
            ((irsInterferenceMatrix ch v * sdrCovariance W Z *
              (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
          (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re := by
  rfl

/-- Trace-relaxed feasibility decomposes into unit-disk feasibility `isSubUnitModulus v` and
subproblem feasibility `IsP31Feasible ch v W Z`. -/
theorem isCaseIISDRTraceRelaxedFeasible_iff_isP31Feasible {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    IsCaseIISDRTraceRelaxedFeasible ch v W Z ↔ isSubUnitModulus v ∧ IsP31Feasible ch v W Z := by
  simp only [isCaseIISDRTraceRelaxedFeasible_iff, isP31Feasible_iff]
  tauto

/-- Convexity of the cross-correlation pattern penalty `crossCorrPenalty ch` on transmit
covariance matrices (`\eqref{P3_const3}`, `ISACV4.tex:515`). -/
theorem convexOn_crossCorrPenalty {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr) :
    ConvexOn ℝ Set.univ (crossCorrPenalty ch) := by
  have hterm (l j : Fin L) :
      ConvexOn ℝ Set.univ (fun R : Matrix (Fin Nt) (Fin Nt) ℂ ↦
        if (l : ℕ) < (j : ℕ) then
          ‖star (ch.targetSteer l).ofLp ⬝ᵥ R *ᵥ (ch.targetSteer j).ofLp‖ ^ 2
        else 0) := by
    by_cases hlj : (l : ℕ) < (j : ℕ)
    · simp only [hlj, ↓reduceIte]
      let Llj : Matrix (Fin Nt) (Fin Nt) ℂ →ₗ[ℝ] ℂ :=
        { toFun R := star (ch.targetSteer l).ofLp ⬝ᵥ R *ᵥ (ch.targetSteer j).ofLp
          map_add' R₁ R₂ := by simp [Matrix.add_mulVec, dotProduct_add]
          map_smul' r R := by simp [Matrix.smul_mulVec, dotProduct_smul] }
      simpa [Llj, Function.comp_def] using convexOn_real_normSq_ℂ.comp_linearMap Llj
    · simp only [hlj, ↓reduceIte]
      exact convexOn_const 0 convex_univ
  have hrow (l : Fin L) :
      ConvexOn ℝ Set.univ (fun R : Matrix (Fin Nt) (Fin Nt) ℂ ↦
        ∑ j : Fin L, if (l : ℕ) < (j : ℕ) then
          ‖star (ch.targetSteer l).ofLp ⬝ᵥ R *ᵥ (ch.targetSteer j).ofLp‖ ^ 2
        else 0) :=
    convexOn_finset_sum convex_univ Finset.univ _ fun j _ ↦ hterm l j
  have hfull := convexOn_finset_sum convex_univ Finset.univ _ fun l _ ↦ hrow l
  have heq :
      (fun R : Matrix (Fin Nt) (Fin Nt) ℂ ↦
        ∑ l : Fin L, ∑ j : Fin L, if (l : ℕ) < (j : ℕ) then
          ‖star (ch.targetSteer l).ofLp ⬝ᵥ R *ᵥ (ch.targetSteer j).ofLp‖ ^ 2
        else 0) = crossCorrPenalty ch := by
    ext R
    rw [crossCorrPenalty_def]
  exact heq ▸ hfull

/-- Convexity of the feasible set of transmit covariance matrices `(W, Z)` for subproblem
`\eqref{P3_1}` (`ISACV4.tex:534-540`). -/
theorem convex_isP31Feasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) :
    Convex ℝ {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
      IsP31Feasible ch v p.1 p.2} := by
  let covLin :
      ((Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ) →ₗ[ℝ]
        Matrix (Fin Nt) (Fin Nt) ℂ :=
    { toFun p := sdrCovariance p.1 p.2
      map_add' _ _ := sdrCovariance_add _ _ _ _
      map_smul' _ _ := sdrCovariance_smul _ _ _ }
  have hW :
      Convex ℝ {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
        ∀ k : Fin K, (p.1 k).PosSemidef} := by
    have hset :
        {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
          ∀ k : Fin K, (p.1 k).PosSemidef} =
          ⋂ k : Fin K,
            (LinearMap.proj k |>.comp (LinearMap.fst ℝ _ _)) ⁻¹'
              {X : Matrix (Fin Nt) (Fin Nt) ℂ | X.PosSemidef} := by
      ext p; simp
    rw [hset]
    exact convex_iInter fun k ↦ convex_setOfPred_posSemidef.linear_preimage _
  have hZ :
      Convex ℝ {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
        p.2.PosSemidef} :=
    convex_setOfPred_posSemidef.linear_preimage (LinearMap.snd ℝ _ _)
  have hcomm :
      Convex ℝ {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
        ∀ k : Fin K,
          (star (effUserChannel ch v k).ofLp ⬝ᵥ
              sdrCovariance p.1 p.2 *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) *
              (star (effUserChannel ch v k).ofLp ⬝ᵥ
                p.1 k *ᵥ (effUserChannel ch v k).ofLp).re} := by
    have hset :
        {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
          ∀ k : Fin K,
            (star (effUserChannel ch v k).ofLp ⬝ᵥ
                sdrCovariance p.1 p.2 *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
              (1 / ch.commSinrMin k + 1) *
                (star (effUserChannel ch v k).ofLp ⬝ᵥ
                  p.1 k *ᵥ (effUserChannel ch v k).ofLp).re} =
          ⋂ k : Fin K,
            {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
              (star (effUserChannel ch v k).ofLp ⬝ᵥ
                  sdrCovariance p.1 p.2 *ᵥ (effUserChannel ch v k).ofLp).re -
                (1 / ch.commSinrMin k + 1) *
                  (star (effUserChannel ch v k).ofLp ⬝ᵥ
                    p.1 k *ᵥ (effUserChannel ch v k).ofLp).re ≤
                -ch.noiseVar} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact forall_congr' fun k ↦ by constructor <;> intro h <;> linarith
    rw [hset]
    refine convex_iInter fun k ↦ convex_halfSpace_le ?_ (-ch.noiseVar)
    refine
      { map_add p₁ p₂ := ?_
        map_smul c p := ?_ }
    · simp only [Prod.fst_add, Prod.snd_add, sdrCovariance_add, Pi.add_apply,
        Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, sdrCovariance_smul, Pi.smul_apply,
        Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]
      ring
  have hcc :
      Convex ℝ {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
        crossCorrPenalty ch (sdrCovariance p.1 p.2) ≤ ch.crossCorrBound} := by
    simpa [covLin, Function.comp_def] using
      ((convexOn_crossCorrPenalty ch).comp_linearMap covLin).convex_le ch.crossCorrBound
  have hrad :
      Convex ℝ {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
        ch.radarSinrMin *
            ((irsInterferenceMatrix ch v * sdrCovariance p.1 p.2 *
              (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
          (ch.targetMatrix * sdrCovariance p.1 p.2 * ch.targetMatrixᴴ).trace.re} := by
    have hset :
        {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
          ch.radarSinrMin *
              ((irsInterferenceMatrix ch v * sdrCovariance p.1 p.2 *
                (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
            (ch.targetMatrix * sdrCovariance p.1 p.2 * ch.targetMatrixᴴ).trace.re} =
          {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
            ch.radarSinrMin *
                (irsInterferenceMatrix ch v * sdrCovariance p.1 p.2 *
                  (irsInterferenceMatrix ch v)ᴴ).trace.re -
              (ch.targetMatrix * sdrCovariance p.1 p.2 * ch.targetMatrixᴴ).trace.re ≤
              -(ch.radarSinrMin * (ch.noiseVar * (Nr : ℝ)))} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [hset]
    refine convex_halfSpace_le ?_ (-(ch.radarSinrMin * (ch.noiseVar * (Nr : ℝ))))
    refine
      { map_add p₁ p₂ := ?_
        map_smul c p := ?_ }
    · simp only [Prod.fst_add, Prod.snd_add, sdrCovariance_add, Matrix.mul_add, Matrix.add_mul,
        Matrix.trace_add, Complex.add_re]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, sdrCovariance_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      ring
  have hall :
      {p : (Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) × Matrix (Fin Nt) (Fin Nt) ℂ |
        IsP31Feasible ch v p.1 p.2} =
        {p | ∀ k : Fin K, (p.1 k).PosSemidef} ∩
          {p | p.2.PosSemidef} ∩
          {p | ∀ k : Fin K,
            (star (effUserChannel ch v k).ofLp ⬝ᵥ
                sdrCovariance p.1 p.2 *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
              (1 / ch.commSinrMin k + 1) *
                (star (effUserChannel ch v k).ofLp ⬝ᵥ
                  p.1 k *ᵥ (effUserChannel ch v k).ofLp).re} ∩
          {p | crossCorrPenalty ch (sdrCovariance p.1 p.2) ≤ ch.crossCorrBound} ∩
          {p | ch.radarSinrMin *
              ((irsInterferenceMatrix ch v * sdrCovariance p.1 p.2 *
                (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
            (ch.targetMatrix * sdrCovariance p.1 p.2 * ch.targetMatrixᴴ).trace.re} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isP31Feasible_iff]
    tauto
  rw [hall]
  exact (((hW.inter hZ).inter hcomm).inter hcc).inter hrad

/-! ### IRS Phase-Shift Quadratic Expansions and First-Order Lower Bound -/

/-- Quadratic expansion $f_{1,k}(\mathbf{v})$ of $\mathbf{h}_k^H \mathbf{R} \mathbf{h}_k$
(`\eqref{P3_2_F1}`, `ISACV4.tex:551-552`). -/
noncomputable def caseII_f1 {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (R : Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) (v : Fin M → ℂ) : ℝ :=
  let hd := (ch.directUserChannel k).ofLp
  let DrGt := Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel
  (star hd ⬝ᵥ (R *ᵥ hd)).re +
    2 * (v ⬝ᵥ (DrGt *ᵥ (R *ᵥ hd))).re +
    (v ⬝ᵥ ((DrGt * R * DrGtᴴ) *ᵥ (star v))).re

lemma caseII_f1_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (R : Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) (v : Fin M → ℂ) :
    caseII_f1 ch R k v =
      (star (ch.directUserChannel k).ofLp ⬝ᵥ (R *ᵥ (ch.directUserChannel k).ofLp)).re +
        2 * (v ⬝ᵥ ((Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel) *ᵥ
          (R *ᵥ (ch.directUserChannel k).ofLp))).re +
        (v ⬝ᵥ (((Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel) * R *
          (Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel)ᴴ) *ᵥ
          (star v))).re := by
  rfl

/-- Quadratic expansion $f_{2,k}(\mathbf{v})$ of $\mathbf{h}_k^H \mathbf{W}_{c,k} \mathbf{h}_k$
(`ISACV4.tex:558-559`). -/
noncomputable def caseII_f2 {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) (v : Fin M → ℂ) : ℝ :=
  caseII_f1 ch (W k) k v

lemma caseII_f2_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) (v : Fin M → ℂ) :
    caseII_f2 ch W k v = caseII_f1 ch (W k) k v := by
  rfl

/-- First-order Taylor minorizer $\bar{f}_{2,k}^{\mathrm{lb}}(\mathbf{v})$ of the quadratic term
in $f_{2,k}$ at $\mathbf{v}^t$ (`ISACV4.tex:566-567`). -/
noncomputable def caseII_f2BarLB {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) (vt v : Fin M → ℂ) : ℝ :=
  let DrGt := Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel;
  let Q := DrGt * W k * DrGtᴴ;
  -(vt ⬝ᵥ (Q *ᵥ (star vt))).re + 2 * (vt ⬝ᵥ (Q *ᵥ (star v))).re

lemma caseII_f2BarLB_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) (vt v : Fin M → ℂ) :
    caseII_f2BarLB ch W k vt v =
      -(vt ⬝ᵥ (((Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel) *
          W k * (Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel)ᴴ) *ᵥ
          (star vt))).re +
        2 * (vt ⬝ᵥ (((Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel) *
          W k * (Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel)ᴴ) *ᵥ
          (star v))).re := by
  rfl

/-- Affine lower bound $f_{2,k}^{\mathrm{lb}}(\mathbf{v})$ on
$\mathbf{h}_k^H \mathbf{W}_{c,k} \mathbf{h}_k$ at $\mathbf{v}^t$ (`\eqref{P3_2_F2}`,
`ISACV4.tex:571-572`). -/
noncomputable def caseII_f2LB {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) (vt v : Fin M → ℂ) : ℝ :=
  let hd := (ch.directUserChannel k).ofLp
  let DrGt := Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel
  (star hd ⬝ᵥ (W k *ᵥ hd)).re +
    2 * (v ⬝ᵥ (DrGt *ᵥ (W k *ᵥ hd))).re +
    caseII_f2BarLB ch W k vt v

lemma caseII_f2LB_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) (vt v : Fin M → ℂ) :
    caseII_f2LB ch W k vt v =
      (star (ch.directUserChannel k).ofLp ⬝ᵥ (W k *ᵥ (ch.directUserChannel k).ofLp)).re +
        2 * (v ⬝ᵥ ((Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel) *ᵥ
          (W k *ᵥ (ch.directUserChannel k).ofLp))).re +
        caseII_f2BarLB ch W k vt v := by
  rfl

/-- Exact identity `caseII_f1 ch R k v = (h_k^H R h_k).re` when `R` is Hermitian
(`\eqref{P3_2_F1}`, `ISACV4.tex:551-552`). -/
theorem caseII_f1_eq {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    {R : Matrix (Fin Nt) (Fin Nt) ℂ} (hR : R.IsHermitian) (k : Fin K) (v : Fin M → ℂ) :
    caseII_f1 ch R k v =
      (star (effUserChannel ch v k).ofLp ⬝ᵥ (R *ᵥ (effUserChannel ch v k).ofLp)).re := by
  set hd := (ch.directUserChannel k).ofLp
  set DrGt := Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel
  have hsplit := star_effUserChannel_split ch v k
  change (effUserChannel ch v k).ofLp = hd + DrGtᴴ *ᵥ (star v) at hsplit
  rw [hsplit]
  have hcross1 :
      star (DrGtᴴ *ᵥ (star v)) ⬝ᵥ (R *ᵥ hd) = v ⬝ᵥ (DrGt *ᵥ (R *ᵥ hd)) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, star_star,
      ← Matrix.dotProduct_mulVec]
  have hcross2 :
      (star hd ⬝ᵥ (R *ᵥ (DrGtᴴ *ᵥ (star v)))).re = (v ⬝ᵥ (DrGt *ᵥ (R *ᵥ hd))).re := by
    rw [← Complex.conj_re, ← RCLike.star_def, hR.star_dotProduct_mulVec_comm hd (DrGtᴴ *ᵥ star v),
      hcross1]
  have hquad :
      star (DrGtᴴ *ᵥ (star v)) ⬝ᵥ (R *ᵥ (DrGtᴴ *ᵥ (star v))) =
        v ⬝ᵥ ((DrGt * R * DrGtᴴ) *ᵥ (star v)) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, star_star,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simp only [caseII_f1_def, star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
    Complex.add_re]
  rw [hcross1, hcross2, hquad]
  ring

/-- Exact identity `caseII_f2 ch W k v = (h_k^H W_k h_k).re` when `W k` is Hermitian
(`ISACV4.tex:558-559`). -/
theorem caseII_f2_eq {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {k : Fin K} (hW : (W k).IsHermitian)
    (v : Fin M → ℂ) :
    caseII_f2 ch W k v =
      (star (effUserChannel ch v k).ofLp ⬝ᵥ (W k *ᵥ (effUserChannel ch v k).ofLp)).re :=
  caseII_f1_eq ch hW k v

/-- Exact agreement of `caseII_f2LB` with `caseII_f2` at the expansion point `vt`. -/
theorem caseII_f2LB_self {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) (vt : Fin M → ℂ) :
    caseII_f2LB ch W k vt vt = caseII_f2 ch W k vt := by
  simp only [caseII_f2LB_def, caseII_f2BarLB_def, caseII_f2_def, caseII_f1_def]
  ring

/-- First-order global lower-bound inequality `caseII_f2LB ch W k vt v ≤ caseII_f2 ch W k v`
when `W k` is PSD (`ISACV4.tex:566-573`). -/
theorem caseII_f2LB_le {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {k : Fin K} (hW : (W k).PosSemidef)
    (vt v : Fin M → ℂ) :
    caseII_f2LB ch W k vt v ≤ caseII_f2 ch W k v := by
  set DrGt := Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel
  set Q := DrGt * W k * DrGtᴴ
  have hQ : Q.PosSemidef := hW.mul_mul_conjTranspose_same DrGt
  have hdiff : 0 ≤ (star (star v - star vt) ⬝ᵥ (Q *ᵥ (star v - star vt))).re :=
    hQ.re_dotProduct_nonneg (star v - star vt)
  have hsymm : (v ⬝ᵥ (Q *ᵥ star vt)).re = (vt ⬝ᵥ (Q *ᵥ star v)).re := by
    have h := hQ.isHermitian.star_dotProduct_mulVec_comm (star v) (star vt)
    rw [star_star, star_star] at h
    rw [← Complex.conj_re (v ⬝ᵥ (Q *ᵥ star vt)), ← RCLike.star_def, h]
  simp only [star_sub, star_star, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
    Complex.sub_re] at hdiff
  rw [hsymm] at hdiff
  have hbar : caseII_f2BarLB ch W k vt v ≤ (v ⬝ᵥ (Q *ᵥ (star v))).re := by
    rw [caseII_f2BarLB_def]
    linarith
  rw [caseII_f2LB_def, caseII_f2_def, caseII_f1_def]
  linarith

/-- Convexity of the quadratic channel form `caseII_f1 ch R k` when `R` is PSD
(`ISACV4.tex:554`). -/
theorem convexOn_caseII_f1 {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    {R : Matrix (Fin Nt) (Fin Nt) ℂ} (hR : R.PosSemidef) (k : Fin K) :
    ConvexOn ℝ Set.univ (caseII_f1 ch R k) := by
  let hd := (ch.directUserChannel k).ofLp
  let DrGt := Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel
  let Q := DrGt * R * DrGtᴴ
  have hQ : Q.PosSemidef := hR.mul_mul_conjTranspose_same DrGt
  let lin : (Fin M → ℂ) →ₗ[ℝ] ℝ :=
    { toFun v := 2 * (v ⬝ᵥ (DrGt *ᵥ (R *ᵥ hd))).re
      map_add' v₁ v₂ := by simp [add_dotProduct, mul_add]
      map_smul' r v := by simp [smul_dotProduct, smul_eq_mul]; ring }
  let starLin : (Fin M → ℂ) →ₗ[ℝ] (Fin M → ℂ) :=
    { toFun v := star v
      map_add' _ _ := star_add _ _
      map_smul' r v := by
        ext i; simp [Complex.real_smul, RCLike.star_def, Complex.conj_ofReal] }
  have hquad : ConvexOn ℝ Set.univ (fun v : Fin M → ℂ ↦ (v ⬝ᵥ (Q *ᵥ (star v))).re) := by
    simpa [starLin, Function.comp_def] using
      (convexOn_quadForm_posSemidef hQ).comp_linearMap starLin
  have hsum : ConvexOn ℝ Set.univ (fun v ↦
      ((star hd ⬝ᵥ (R *ᵥ hd)).re + lin v) + (v ⬝ᵥ (Q *ᵥ (star v))).re) :=
    ((convexOn_const _ convex_univ).add (lin.convexOn convex_univ)).add hquad
  have heq : (fun v ↦ ((star hd ⬝ᵥ (R *ᵥ hd)).re + lin v) + (v ⬝ᵥ (Q *ᵥ (star v))).re) =
      caseII_f1 ch R k := by
    ext v
    rw [caseII_f1_def]
    rfl
  exact heq ▸ hsum

private lemma caseII_f2LB_eq_affine {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (k : Fin K) (vt : Fin M → ℂ) :
    ∃ (L : (Fin M → ℂ) →ₗ[ℝ] ℝ) (c : ℝ),
      ∀ v : Fin M → ℂ, caseII_f2LB ch W k vt v = L v + c := by
  let hd := (ch.directUserChannel k).ofLp
  let DrGt := Matrix.diagonal (star (ch.irsUserChannel k).ofLp) * ch.bsIrsTxChannel
  let Q := DrGt * W k * DrGtᴴ
  let L : (Fin M → ℂ) →ₗ[ℝ] ℝ :=
    { toFun v := 2 * (v ⬝ᵥ (DrGt *ᵥ (W k *ᵥ hd))).re + 2 * (vt ⬝ᵥ (Q *ᵥ (star v))).re
      map_add' v₁ v₂ := by
        simp only [add_dotProduct, star_add, Matrix.mulVec_add, dotProduct_add, Complex.add_re]
        ring
      map_smul' r v := by
        have hstar : star (r • v) = (r : ℂ) • star v := by
          ext i
          simp [Complex.real_smul, RCLike.star_def, Complex.conj_ofReal]
        have hreal : r • v = (r : ℂ) • v := funext fun _ ↦ Complex.real_smul
        rw [hstar, hreal, Matrix.mulVec_smul]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring }
  refine ⟨L, (star hd ⬝ᵥ (W k *ᵥ hd)).re - (vt ⬝ᵥ (Q *ᵥ (star vt))).re, fun v ↦ ?_⟩
  simp only [caseII_f2LB_def, caseII_f2BarLB_def, L, LinearMap.coe_mk, AddHom.coe_mk, hd, DrGt, Q]
  ring

/-! ### Hadamard Interference Matrix and Schur Product Convexity -/

/-- Hadamard matrix
$\left(\mathbf{G}_r^H \mathbf{G}_r\right) \odot \left(\mathbf{G}_t \mathbf{R}
\mathbf{G}_t^H\right)^T$ governing the quadratic dependence of IRS self-interference power on
$\mathbf{v}$ (`\eqref{functionofv}`, `ISACV4.tex:579`). -/
def hadamardIntfMat {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (R : Matrix (Fin Nt) (Fin Nt) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (ch.irsBsRxChannelᴴ * ch.irsBsRxChannel) ⊙ (ch.bsIrsTxChannel * R * ch.bsIrsTxChannelᴴ)ᵀ

lemma hadamardIntfMat_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (R : Matrix (Fin Nt) (Fin Nt) ℂ) :
    hadamardIntfMat ch R =
      (ch.irsBsRxChannelᴴ * ch.irsBsRxChannel) ⊙
        (ch.bsIrsTxChannel * R * ch.bsIrsTxChannelᴴ)ᵀ := by
  rfl

@[simp, grind =] lemma hadamardIntfMat_apply {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (R : Matrix (Fin Nt) (Fin Nt) ℂ) (i j : Fin M) :
    hadamardIntfMat ch R i j =
      (ch.irsBsRxChannelᴴ * ch.irsBsRxChannel) i j *
        (ch.bsIrsTxChannel * R * ch.bsIrsTxChannelᴴ) j i := by
  rfl

/-- Exact Hadamard quadratic form identity for IRS self-interference power
`\eqref{functionofv}` (`ISACV4.tex:578-579`). -/
theorem trace_irsInterf_eq_hadamard {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (R : Matrix (Fin Nt) (Fin Nt) ℂ) :
    (irsInterferenceMatrix ch v * R * (irsInterferenceMatrix ch v)ᴴ).trace =
      star v ⬝ᵥ (hadamardIntfMat ch R *ᵥ v) := by
  set C := ch.irsBsRxChannelᴴ * ch.irsBsRxChannel
  set D := ch.bsIrsTxChannel * R * ch.bsIrsTxChannelᴴ
  have hmat :
      irsInterferenceMatrix ch v * R * (irsInterferenceMatrix ch v)ᴴ =
        ch.irsBsRxChannel * ((irsMatrix v * D * (irsMatrix v)ᴴ) * ch.irsBsRxChannelᴴ) := by
    simp only [irsInterferenceMatrix_def, D, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hcyc :
      ((irsMatrix v * D * (irsMatrix v)ᴴ) * C).trace =
        ∑ j : Fin M, star (v j) * ∑ i : Fin M, C j i * D i j * v i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, irsMatrix_conjTranspose,
      irsMatrix_apply, Pi.star_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc
    (irsInterferenceMatrix ch v * R * (irsInterferenceMatrix ch v)ᴴ).trace
        = (ch.irsBsRxChannel * ((irsMatrix v * D * (irsMatrix v)ᴴ) * ch.irsBsRxChannelᴴ)).trace :=
            by rw [hmat]
    _ = ((irsMatrix v * D * (irsMatrix v)ᴴ * ch.irsBsRxChannelᴴ) * ch.irsBsRxChannel).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((irsMatrix v * D * (irsMatrix v)ᴴ) * C).trace := by
          simp only [C, Matrix.mul_assoc]
    _ = ∑ j : Fin M, star (v j) * ∑ i : Fin M, C j i * D i j * v i := hcyc
    _ = star v ⬝ᵥ (hadamardIntfMat ch R *ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hadamardIntfMat_apply, C, D,
            Finset.mul_sum, mul_assoc]

/-- Real-part specialization of `trace_irsInterf_eq_hadamard`. -/
theorem re_trace_irsInterf_eq_hadamard {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (R : Matrix (Fin Nt) (Fin Nt) ℂ) :
    (irsInterferenceMatrix ch v * R * (irsInterferenceMatrix ch v)ᴴ).trace.re =
      (star v ⬝ᵥ (hadamardIntfMat ch R *ᵥ v)).re :=
  congrArg Complex.re (trace_irsInterf_eq_hadamard ch v R)

/-- Positive semidefiniteness of `hadamardIntfMat ch R` when `R` is PSD, by Schur's product
theorem (`ISACV4.tex:581`). -/
theorem hadamardIntfMat_posSemidef {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    {R : Matrix (Fin Nt) (Fin Nt) ℂ} (hR : R.PosSemidef) :
    (hadamardIntfMat ch R).PosSemidef :=
  (Matrix.posSemidef_conjTranspose_mul_self ch.irsBsRxChannel).hadamard
    (hR.mul_mul_conjTranspose_same ch.bsIrsTxChannel).transpose

/-- Convexity of the IRS self-interference power `v ↦ tr(B(v) R B(v)ᴴ).re` when `R` is PSD
(`ISACV4.tex:581`). -/
theorem convexOn_trace_irsInterf {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    {R : Matrix (Fin Nt) (Fin Nt) ℂ} (hR : R.PosSemidef) :
    ConvexOn ℝ Set.univ (fun v : Fin M → ℂ ↦
      (irsInterferenceMatrix ch v * R * (irsInterferenceMatrix ch v)ᴴ).trace.re) := by
  simpa only [re_trace_irsInterf_eq_hadamard] using
    convexOn_quadForm_posSemidef (hadamardIntfMat_posSemidef ch hR)

/-! ### Convexified IRS Phase Subproblems `(P3_3)` and `(P4_3)` -/

/-- Feasibility for the minorized IRS phase-shift subproblem `\eqref{P3_3}`
(`ISACV4.tex:586-593`). -/
def IsP33Feasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (vt v : Fin M → ℂ) : Prop :=
  let R := sdrCovariance W Z
  (∀ k : Fin K,
    caseII_f1 ch R k v + ch.noiseVar ≤
      (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt v) ∧
  ch.radarSinrMin *
      ((star v ⬝ᵥ (hadamardIntfMat ch R *ᵥ v)).re + ch.noiseVar * (Nr : ℝ)) ≤
    (ch.targetMatrix * R * ch.targetMatrixᴴ).trace.re ∧
  isSubUnitModulus v

lemma isP33Feasible_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (vt v : Fin M → ℂ) :
    IsP33Feasible ch W Z vt v =
      ((∀ k : Fin K,
          caseII_f1 ch (sdrCovariance W Z) k v + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt v) ∧
        ch.radarSinrMin *
            ((star v ⬝ᵥ (hadamardIntfMat ch (sdrCovariance W Z) *ᵥ v)).re +
              ch.noiseVar * (Nr : ℝ)) ≤
          (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re ∧
        isSubUnitModulus v) := by
  rfl

@[simp, grind =] lemma isP33Feasible_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} {vt v : Fin M → ℂ} :
    IsP33Feasible ch W Z vt v ↔
      (∀ k : Fin K,
        caseII_f1 ch (sdrCovariance W Z) k v + ch.noiseVar ≤
          (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt v) ∧
      ch.radarSinrMin *
          ((star v ⬝ᵥ (hadamardIntfMat ch (sdrCovariance W Z) *ᵥ v)).re +
            ch.noiseVar * (Nr : ℝ)) ≤
        (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re ∧
      isSubUnitModulus v := by
  rfl

/-- Feasibility for the slack-maximized IRS phase-shift subproblem `\eqref{P4_3}`
(`ISACV4.tex:595-602`). -/
def IsP43Feasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (vt : Fin M → ℂ) (η₀ : ℝ) (η : Fin K → ℝ) (v : Fin M → ℂ) : Prop :=
  let R := sdrCovariance W Z
  0 ≤ η₀ ∧
  (∀ k : Fin K, 0 ≤ η k) ∧
  (∀ k : Fin K,
    η k + caseII_f1 ch R k v + ch.noiseVar ≤
      (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt v) ∧
  ch.radarSinrMin *
      ((star v ⬝ᵥ (hadamardIntfMat ch R *ᵥ v)).re + ch.noiseVar * (Nr : ℝ)) + η₀ ≤
    (ch.targetMatrix * R * ch.targetMatrixᴴ).trace.re ∧
  isSubUnitModulus v

lemma isP43Feasible_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (vt : Fin M → ℂ) (η₀ : ℝ) (η : Fin K → ℝ) (v : Fin M → ℂ) :
    IsP43Feasible ch W Z vt η₀ η v =
      (0 ≤ η₀ ∧
        (∀ k : Fin K, 0 ≤ η k) ∧
        (∀ k : Fin K,
          η k + caseII_f1 ch (sdrCovariance W Z) k v + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt v) ∧
        ch.radarSinrMin *
            ((star v ⬝ᵥ (hadamardIntfMat ch (sdrCovariance W Z) *ᵥ v)).re +
              ch.noiseVar * (Nr : ℝ)) + η₀ ≤
          (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re ∧
        isSubUnitModulus v) := by
  rfl

@[simp, grind =] lemma isP43Feasible_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} {vt : Fin M → ℂ} {η₀ : ℝ} {η : Fin K → ℝ}
    {v : Fin M → ℂ} :
    IsP43Feasible ch W Z vt η₀ η v ↔
      0 ≤ η₀ ∧
      (∀ k : Fin K, 0 ≤ η k) ∧
      (∀ k : Fin K,
        η k + caseII_f1 ch (sdrCovariance W Z) k v + ch.noiseVar ≤
          (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt v) ∧
      ch.radarSinrMin *
          ((star v ⬝ᵥ (hadamardIntfMat ch (sdrCovariance W Z) *ᵥ v)).re +
            ch.noiseVar * (Nr : ℝ)) + η₀ ≤
        (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re ∧
      isSubUnitModulus v := by
  rfl

/-- Objective $\sum_{k=1}^K \eta_k + \eta_0$ maximized in subproblem `\eqref{P4_3}`
(`ISACV4.tex:597`). -/
def caseIIP43Objective {K : ℕ} (η₀ : ℝ) (η : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, η k) + η₀

lemma caseIIP43Objective_def {K : ℕ} (η₀ : ℝ) (η : Fin K → ℝ) :
    caseIIP43Objective η₀ η = (∑ k : Fin K, η k) + η₀ := by
  rfl

private lemma convex_isSubUnitModulus (M : ℕ) :
    Convex ℝ {v : Fin M → ℂ | isSubUnitModulus v} := by
  have hset :
      {v : Fin M → ℂ | isSubUnitModulus v} =
        ⋂ m : Fin M,
          (LinearMap.proj (R := ℝ) (ι := Fin M) (φ := fun _ ↦ ℂ) m) ⁻¹'
            Metric.closedBall (0 : ℂ) 1 := by
    ext v
    simp [isSubUnitModulus_iff, Metric.mem_closedBall, dist_zero_right]
  rw [hset]
  exact convex_iInter fun m ↦ (convex_closedBall (0 : ℂ) 1).linear_preimage _

/-- Convexity of the feasible set of subproblem `\eqref{P3_3}` (`ISACV4.tex:586-594`). -/
theorem convex_isP33Feasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ}
    (hW : ∀ k : Fin K, (W k).PosSemidef) (hZ : Z.PosSemidef) (hr : 0 ≤ ch.radarSinrMin)
    (vt : Fin M → ℂ) :
    Convex ℝ {v : Fin M → ℂ | IsP33Feasible ch W Z vt v} := by
  have hR : (sdrCovariance W Z).PosSemidef := sdrCovariance_posSemidef hW hZ
  have hcomm :
      Convex ℝ {v : Fin M → ℂ |
        ∀ k : Fin K,
          caseII_f1 ch (sdrCovariance W Z) k v + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt v} := by
    have hset :
        {v : Fin M → ℂ |
          ∀ k : Fin K,
            caseII_f1 ch (sdrCovariance W Z) k v + ch.noiseVar ≤
              (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt v} =
          ⋂ k : Fin K,
            {v : Fin M → ℂ |
              caseII_f1 ch (sdrCovariance W Z) k v -
                (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt v ≤
                -ch.noiseVar} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact forall_congr' fun k ↦ by constructor <;> intro h <;> linarith
    rw [hset]
    refine convex_iInter fun k ↦ ?_
    obtain ⟨Lk, ck, hLk⟩ := caseII_f2LB_eq_affine ch W k vt
    let α := 1 / ch.commSinrMin k + 1
    let g := -(α • Lk)
    have hconv_aff :
        ConvexOn ℝ Set.univ (fun v : Fin M → ℂ ↦ -(α * caseII_f2LB ch W k vt v)) := by
      have heq :
          (fun v : Fin M → ℂ ↦ -(α * caseII_f2LB ch W k vt v)) =
            (fun v ↦ g v) + (fun _ ↦ -(α * ck)) := by
        ext v
        simp only [hLk, Pi.add_apply, g, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      exact (g.convexOn convex_univ).add_const (-(α * ck))
    have hconv := (convexOn_caseII_f1 ch hR k).add hconv_aff
    simpa [Pi.add_def, sub_eq_add_neg, α] using hconv.convex_le (-ch.noiseVar)
  have hrad :
      Convex ℝ {v : Fin M → ℂ |
        ch.radarSinrMin *
            ((star v ⬝ᵥ (hadamardIntfMat ch (sdrCovariance W Z) *ᵥ v)).re +
              ch.noiseVar * (Nr : ℝ)) ≤
          (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re} := by
    have hquad :
        ConvexOn ℝ Set.univ (fun v : Fin M → ℂ ↦
          ch.radarSinrMin *
            ((star v ⬝ᵥ (hadamardIntfMat ch (sdrCovariance W Z) *ᵥ v)).re +
              ch.noiseVar * (Nr : ℝ))) :=
      (((convexOn_quadForm_posSemidef (hadamardIntfMat_posSemidef ch hR)).add_const
        (ch.noiseVar * (Nr : ℝ))).smul hr)
    simpa [smul_eq_mul] using
      hquad.convex_le (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re
  have hall :
      {v : Fin M → ℂ | IsP33Feasible ch W Z vt v} =
        {v | ∀ k : Fin K,
          caseII_f1 ch (sdrCovariance W Z) k v + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt v} ∩
          {v | ch.radarSinrMin *
              ((star v ⬝ᵥ (hadamardIntfMat ch (sdrCovariance W Z) *ᵥ v)).re +
                ch.noiseVar * (Nr : ℝ)) ≤
            (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re} ∩
          {v | isSubUnitModulus v} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isP33Feasible_iff]
    tauto
  rw [hall]
  exact (hcomm.inter hrad).inter (convex_isSubUnitModulus M)

/-- Convexity of the feasible set of `(v, η₀, η)` in subproblem `\eqref{P4_3}`
(`ISACV4.tex:595-603`). -/
theorem convex_isP43Feasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ}
    (hW : ∀ k : Fin K, (W k).PosSemidef) (hZ : Z.PosSemidef) (hr : 0 ≤ ch.radarSinrMin)
    (vt : Fin M → ℂ) :
    Convex ℝ {p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) |
      IsP43Feasible ch W Z vt p.2.1 p.2.2 p.1} := by
  let projV : ((Fin M → ℂ) × ℝ × (Fin K → ℝ)) →ₗ[ℝ] (Fin M → ℂ) :=
    LinearMap.fst ℝ _ _
  let projEta0 : ((Fin M → ℂ) × ℝ × (Fin K → ℝ)) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
  let projEta (k : Fin K) : ((Fin M → ℂ) × ℝ × (Fin K → ℝ)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj k).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))
  have hR : (sdrCovariance W Z).PosSemidef := sdrCovariance_posSemidef hW hZ
  have h0 : Convex ℝ {p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) | 0 ≤ p.2.1} :=
    (convex_Ici (0 : ℝ)).linear_preimage projEta0
  have heta : Convex ℝ {p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) | ∀ k : Fin K, 0 ≤ p.2.2 k} := by
    have hset :
        {p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) | ∀ k : Fin K, 0 ≤ p.2.2 k} =
          ⋂ k : Fin K, projEta k ⁻¹' Set.Ici (0 : ℝ) := by
      ext p; simp [projEta]
    rw [hset]
    exact convex_iInter fun k ↦ (convex_Ici (0 : ℝ)).linear_preimage (projEta k)
  have hcomm :
      Convex ℝ {p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) |
        ∀ k : Fin K,
          p.2.2 k + caseII_f1 ch (sdrCovariance W Z) k p.1 + ch.noiseVar ≤
            (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt p.1} := by
    have hset :
        {p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) |
          ∀ k : Fin K,
            p.2.2 k + caseII_f1 ch (sdrCovariance W Z) k p.1 + ch.noiseVar ≤
              (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt p.1} =
          ⋂ k : Fin K,
            {p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) |
              p.2.2 k + caseII_f1 ch (sdrCovariance W Z) k p.1 -
                (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt p.1 ≤
                -ch.noiseVar} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact forall_congr' fun k ↦ by constructor <;> intro h <;> linarith
    rw [hset]
    refine convex_iInter fun k ↦ ?_
    obtain ⟨Lk, ck, hLk⟩ := caseII_f2LB_eq_affine ch W k vt
    let α := 1 / ch.commSinrMin k + 1
    let g := -(α • Lk.comp projV)
    have hconv_f1 :
        ConvexOn ℝ Set.univ (fun p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) ↦
          caseII_f1 ch (sdrCovariance W Z) k p.1) := by
      simpa [projV, Function.comp_def] using (convexOn_caseII_f1 ch hR k).comp_linearMap projV
    have hconv_aff :
        ConvexOn ℝ Set.univ (fun p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) ↦
          -(α * caseII_f2LB ch W k vt p.1)) := by
      have heq :
          (fun p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) ↦ -(α * caseII_f2LB ch W k vt p.1)) =
            (fun p ↦ g p) + (fun _ ↦ -(α * ck)) := by
        ext p
        simp only [hLk, Pi.add_apply, g, LinearMap.neg_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, projV, LinearMap.fst_apply, smul_eq_mul]
        ring
      rw [heq]
      exact (g.convexOn convex_univ).add_const (-(α * ck))
    have hconv := ((projEta k).convexOn convex_univ).add (hconv_f1.add hconv_aff)
    simpa [Pi.add_def, projEta, sub_eq_add_neg, add_assoc, α] using hconv.convex_le (-ch.noiseVar)
  have hrad :
      Convex ℝ {p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) |
        ch.radarSinrMin *
            ((star p.1 ⬝ᵥ (hadamardIntfMat ch (sdrCovariance W Z) *ᵥ p.1)).re +
              ch.noiseVar * (Nr : ℝ)) + p.2.1 ≤
          (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re} := by
    have hquad_v :
        ConvexOn ℝ Set.univ (fun p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) ↦
          ch.radarSinrMin *
            ((star p.1 ⬝ᵥ (hadamardIntfMat ch (sdrCovariance W Z) *ᵥ p.1)).re +
              ch.noiseVar * (Nr : ℝ))) := by
      have hq := ((convexOn_quadForm_posSemidef (hadamardIntfMat_posSemidef ch hR)).add_const
        (ch.noiseVar * (Nr : ℝ))).smul hr
      simpa [projV, Function.comp_def, smul_eq_mul] using hq.comp_linearMap projV
    have hconv := hquad_v.add (projEta0.convexOn convex_univ)
    simpa [Pi.add_def, projEta0] using
      hconv.convex_le (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re
  have hsub :
      Convex ℝ {p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) | isSubUnitModulus p.1} :=
    (convex_isSubUnitModulus M).linear_preimage projV
  have hall :
      {p : (Fin M → ℂ) × ℝ × (Fin K → ℝ) | IsP43Feasible ch W Z vt p.2.1 p.2.2 p.1} =
        {p | 0 ≤ p.2.1} ∩
          {p | ∀ k : Fin K, 0 ≤ p.2.2 k} ∩
          {p | ∀ k : Fin K,
            p.2.2 k + caseII_f1 ch (sdrCovariance W Z) k p.1 + ch.noiseVar ≤
              (1 / ch.commSinrMin k + 1) * caseII_f2LB ch W k vt p.1} ∩
          {p | ch.radarSinrMin *
              ((star p.1 ⬝ᵥ (hadamardIntfMat ch (sdrCovariance W Z) *ᵥ p.1)).re +
                ch.noiseVar * (Nr : ℝ)) + p.2.1 ≤
            (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re} ∩
          {p | isSubUnitModulus p.1} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isP43Feasible_iff]
    tauto
  rw [hall]
  exact (((h0.inter heta).inter hcomm).inter hrad).inter hsub

/-- Dropping nonnegative slack variables turns any feasible point of `\eqref{P4_3}` into a
feasible point of `\eqref{P3_3}` (`ISACV4.tex:586-602`). -/
theorem IsP43Feasible.isP33Feasible {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} {vt : Fin M → ℂ} {η₀ : ℝ} {η : Fin K → ℝ}
    {v : Fin M → ℂ} (h : IsP43Feasible ch W Z vt η₀ η v) :
    IsP33Feasible ch W Z vt v := by
  rw [isP43Feasible_iff] at h
  refine ⟨fun k ↦ ?_, ?_, h.2.2.2.2⟩
  · linarith [h.2.1 k, h.2.2.1 k]
  · linarith [h.1, h.2.2.2.1]

/-- Any feasible phase shift `v` of `\eqref{P3_3}` at `(W, Z)` makes `(W, Z)` feasible for
subproblem `\eqref{P3_1}` at `v` when `W, Z` are PSD, `0 < r_{k,th}`, and `(W, Z)` satisfies the
cross-correlation bound (`ISACV4.tex:534-593`). -/
theorem IsP33Feasible.isP31Feasible {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} {vt v : Fin M → ℂ}
    (h : IsP33Feasible ch W Z vt v) (hW : ∀ k : Fin K, (W k).PosSemidef)
    (hZ : Z.PosSemidef) (hcomm : ∀ k : Fin K, 0 < ch.commSinrMin k)
    (hcc : crossCorrPenalty ch (sdrCovariance W Z) ≤ ch.crossCorrBound) :
    IsP31Feasible ch v W Z := by
  rw [isP33Feasible_iff] at h
  let R := sdrCovariance W Z
  have hR_herm : R.IsHermitian :=
    sdrCovariance_isHermitian (fun k ↦ (hW k).isHermitian) hZ.isHermitian
  refine ⟨hW, hZ, fun k ↦ ?_, hcc, ?_⟩
  · rw [← caseII_f1_eq ch hR_herm k v, ← caseII_f2_eq ch (hW k).isHermitian v]
    have hcoeff : 0 ≤ 1 / ch.commSinrMin k + 1 := by
      have hk := hcomm k
      positivity
    exact (h.1 k).trans (mul_le_mul_of_nonneg_left (caseII_f2LB_le ch (hW k) vt v) hcoeff)
  · rw [re_trace_irsInterf_eq_hadamard]
    exact h.2.1

/-- Combining slack dropping and minorizer soundness, any feasible point of `\eqref{P4_3}`
yields feasibility of `(W, Z)` for `\eqref{P3_1}` at the updated phases `v`
(`ISACV4.tex:595-610`). -/
theorem IsP43Feasible.isP31Feasible {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} {vt : Fin M → ℂ} {η₀ : ℝ} {η : Fin K → ℝ}
    {v : Fin M → ℂ} (h : IsP43Feasible ch W Z vt η₀ η v)
    (hW : ∀ k : Fin K, (W k).PosSemidef) (hZ : Z.PosSemidef)
    (hcomm : ∀ k : Fin K, 0 < ch.commSinrMin k)
    (hcc : crossCorrPenalty ch (sdrCovariance W Z) ≤ ch.crossCorrBound) :
    IsP31Feasible ch v W Z :=
  h.isP33Feasible.isP31Feasible hW hZ hcomm hcc

/-! ### Alternating Optimization Outer-Step Monotonicity -/

/-- Exact feasibility of `(vt, 0, 0)` in subproblem `\eqref{P4_3}` whenever `(W, Z)` is feasible
for `\eqref{P3_1}` at `vt` and `isSubUnitModulus vt` (`ISACV4.tex:595-610`). -/
theorem isP43Feasible_self_of_isP31Feasible {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {vt : Fin M → ℂ}
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ}
    (h : IsP31Feasible ch vt W Z) (hvt : isSubUnitModulus vt) :
    IsP43Feasible ch W Z vt 0 0 vt := by
  rw [isP31Feasible_iff] at h
  let R := sdrCovariance W Z
  have hR_herm : R.IsHermitian :=
    sdrCovariance_isHermitian (fun k ↦ (h.1 k).isHermitian) h.2.1.isHermitian
  refine ⟨le_rfl, fun _ ↦ le_rfl, fun k ↦ ?_, ?_, hvt⟩
  · rw [Pi.zero_apply, zero_add, caseII_f2LB_self, caseII_f1_eq ch hR_herm k vt,
      caseII_f2_eq ch (h.1 k).isHermitian vt]
    exact h.2.2.1 k
  · rw [add_zero, ← re_trace_irsInterf_eq_hadamard]
    exact h.2.2.2.2

/-- Single alternating-optimization outer-step monotonicity: updating `(W, Z)` by solving
`\eqref{P3_1}` at `vt` and then updating `v` via any feasible point of `\eqref{P4_3}` preserves
trace-relaxed feasibility and yields non-increasing, nonnegative transmit power
(`ISACV4.tex:608-611`). -/
theorem algorithm2_outer_step_monotone {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} (hcomm : ∀ k : Fin K, 0 < ch.commSinrMin k)
    {vt vnext : Fin M → ℂ} {Wt Wnext : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Zt Znext : Matrix (Fin Nt) (Fin Nt) ℂ} {η₀ : ℝ} {η : Fin K → ℝ}
    (ht_p31 : IsP31Feasible ch vt Wt Zt) (hnext_p31 : IsP31Feasible ch vt Wnext Znext)
    (hnext_opt : ∀ W' Z', IsP31Feasible ch vt W' Z' →
      caseIISDRObjective Wnext Znext ≤ caseIISDRObjective W' Z')
    (hnext_p43 : IsP43Feasible ch Wnext Znext vt η₀ η vnext) :
    IsCaseIISDRTraceRelaxedFeasible ch vnext Wnext Znext ∧
      IsP31Feasible ch vnext Wnext Znext ∧
      isSubUnitModulus vnext ∧
      caseIISDRObjective Wnext Znext ≤ caseIISDRObjective Wt Zt ∧
      0 ≤ caseIISDRObjective Wnext Znext := by
  rw [isP31Feasible_iff] at hnext_p31
  have hp31_next : IsP31Feasible ch vnext Wnext Znext :=
    hnext_p43.isP31Feasible hnext_p31.1 hnext_p31.2.1 hcomm hnext_p31.2.2.2.1
  have hsub_next : isSubUnitModulus vnext := ((isP43Feasible_iff).mp hnext_p43).2.2.2.2
  have hrelax_next : IsCaseIISDRTraceRelaxedFeasible ch vnext Wnext Znext :=
    (isCaseIISDRTraceRelaxedFeasible_iff_isP31Feasible ch vnext Wnext Znext).mpr
      ⟨hsub_next, hp31_next⟩
  exact ⟨hrelax_next, hp31_next, hsub_next, hnext_opt Wt Zt ht_p31,
    caseIISDRObjective_nonneg hnext_p31.1 hnext_p31.2.1⟩

/-- Iterated alternating-optimization monotonicity: any sequence generated by alternating updates
through `\eqref{P3_1}` and `\eqref{P4_3}` remains trace-relaxed feasible at every iteration and
produces an antitone, nonnegative sequence of transmit power objectives (`ISACV4.tex:608-611`).
-/
theorem algorithm2_iterate_monotone {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} (hcomm : ∀ k : Fin K, 0 < ch.commSinrMin k)
    (v : ℕ → Fin M → ℂ) (W : ℕ → Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : ℕ → Matrix (Fin Nt) (Fin Nt) ℂ)
    (h0 : IsCaseIISDRTraceRelaxedFeasible ch (v 0) (W 0) (Z 0))
    (hstep_p31 : ∀ t : ℕ, IsP31Feasible ch (v t) (W (t + 1)) (Z (t + 1)))
    (hstep_opt : ∀ t : ℕ, ∀ W' Z', IsP31Feasible ch (v t) W' Z' →
      caseIISDRObjective (W (t + 1)) (Z (t + 1)) ≤ caseIISDRObjective W' Z')
    (hstep_p43 : ∀ t : ℕ, ∃ η₀ η, IsP43Feasible ch (W (t + 1)) (Z (t + 1)) (v t) η₀ η (v (t + 1))) :
    (∀ t : ℕ, IsCaseIISDRTraceRelaxedFeasible ch (v t) (W t) (Z t)) ∧
      (∀ t : ℕ, 0 ≤ caseIISDRObjective (W t) (Z t)) ∧
      Antitone (fun t : ℕ ↦ caseIISDRObjective (W t) (Z t)) := by
  have hfeas : ∀ t : ℕ, IsCaseIISDRTraceRelaxedFeasible ch (v t) (W t) (Z t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t _ =>
      obtain ⟨η₀, η, hp43⟩ := hstep_p43 t
      have hp31_step := (isP31Feasible_iff).mp (hstep_p31 t)
      have hp31_t1 : IsP31Feasible ch (v (t + 1)) (W (t + 1)) (Z (t + 1)) :=
        hp43.isP31Feasible hp31_step.1 hp31_step.2.1 hcomm hp31_step.2.2.2.1
      have hsub_t1 : isSubUnitModulus (v (t + 1)) := ((isP43Feasible_iff).mp hp43).2.2.2.2
      exact (isCaseIISDRTraceRelaxedFeasible_iff_isP31Feasible ch (v (t + 1)) (W (t + 1))
        (Z (t + 1))).mpr ⟨hsub_t1, hp31_t1⟩
  have hnonneg : ∀ t : ℕ, 0 ≤ caseIISDRObjective (W t) (Z t) := fun t ↦
    caseIISDRObjective_nonneg ((isCaseIISDRTraceRelaxedFeasible_iff).mp (hfeas t)).1
      ((isCaseIISDRTraceRelaxedFeasible_iff).mp (hfeas t)).2.1
  have hanti : Antitone (fun t : ℕ ↦ caseIISDRObjective (W t) (Z t)) := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    have hp31_t := ((isCaseIISDRTraceRelaxedFeasible_iff_isP31Feasible ch (v t) (W t) (Z t)).mp
      (hfeas t)).2
    exact hstep_opt t (W t) (Z t) hp31_t
  exact ⟨hfeas, hnonneg, hanti⟩

end Papers.arxiv_2203_14532
