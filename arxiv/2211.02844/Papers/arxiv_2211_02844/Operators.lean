module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02844.LatticeOperators
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
public import PaperLib.Probability.MarkovProcess.ReverseDuality

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Open ASEP Generator, Intensity Matrix, Irreducibility, Hamiltonian, and Currents

Continuous-time open ASEP Markov generator and intensity matrix $W$, local/bond Kronecker
decomposition, irreducibility of its off-diagonal transition graph, associated quantum Hamiltonian
$H = -W^{\mathsf{T}}$ with shifted bulk/boundary decomposition, and instantaneous/stationary
particle currents (`arXiv:2211.02844v1`, Sections 2.3.1 and 2.3.2).

## Main declarations

- **Open ASEP Markov process and intensity matrix**: `Papers.arxiv_2211_02844.asepBulkRate`,
  `Papers.arxiv_2211_02844.asepLeftRate`, `Papers.arxiv_2211_02844.asepRightRate`,
  `Papers.arxiv_2211_02844.asepJumpRate`,
  `Papers.arxiv_2211_02844.hasNonnegOffDiag_asepJumpRate`,
  `Papers.arxiv_2211_02844.asepGenerator`, `Papers.arxiv_2211_02844.asepGenerator_apply`,
  `Papers.arxiv_2211_02844.wBulkMat`, `Papers.arxiv_2211_02844.wMinusMat`,
  `Papers.arxiv_2211_02844.wPlusMat`, `Papers.arxiv_2211_02844.asepMatrix`,
  `Papers.arxiv_2211_02844.asepMatrix_eq_sum`,
  `Papers.arxiv_2211_02844.isMarkovGenerator_asepMatrix`,
  `Papers.arxiv_2211_02844.isIrreducible_offDiagPart_asepMatrix`,
  `Papers.arxiv_2211_02844.etaSwap_eq_swapCoord`.
- **Quantum Hamiltonian and shifted decomposition**: `Papers.arxiv_2211_02844.numOp`,
  `Papers.arxiv_2211_02844.vacOp`, `Papers.arxiv_2211_02844.hBulkMat`,
  `Papers.arxiv_2211_02844.hMinusMat`, `Papers.arxiv_2211_02844.hPlusMat`,
  `Papers.arxiv_2211_02844.asepHamiltonian`,
  `Papers.arxiv_2211_02844.asepHamiltonian_eq_neg_transpose_w`,
  `Papers.arxiv_2211_02844.bondOp_hBulkMat_eq`,
  `Papers.arxiv_2211_02844.hMinusMat_eq_neg_transpose_add`,
  `Papers.arxiv_2211_02844.hPlusMat_eq_neg_transpose_sub`,
  `Papers.arxiv_2211_02844.asepHamiltonian_eq_sum_hBulk_hEdge`.
- **Particle currents and counterexamples**: `Papers.arxiv_2211_02844.instCurrBulk`,
  `Papers.arxiv_2211_02844.leftCurr`, `Papers.arxiv_2211_02844.rightCurr`,
  `Papers.arxiv_2211_02844.asepGenerator_occInd_left`,
  `Papers.arxiv_2211_02844.asepGenerator_occInd_bulk`,
  `Papers.arxiv_2211_02844.asepGenerator_occInd_right`,
  `Papers.arxiv_2211_02844.stationary_current_eq`,
  `Papers.arxiv_2211_02844.erratum_hbp_sign_counterexample`,
  `Papers.arxiv_2211_02844.erratum_rightCurr_typo_counterexample`.

## Source correspondence

`main.tex`:
- `\label{ASEPjumprate}`–`\label{MASEP}` (ll. 742–795): `Papers.arxiv_2211_02844.asepBulkRate`,
  `Papers.arxiv_2211_02844.asepLeftRate`, `Papers.arxiv_2211_02844.asepRightRate`,
  `Papers.arxiv_2211_02844.asepJumpRate`, `Papers.arxiv_2211_02844.asepGenerator`,
  `Papers.arxiv_2211_02844.wBulkMat`, `Papers.arxiv_2211_02844.wMinusMat`,
  `Papers.arxiv_2211_02844.wPlusMat`, `Papers.arxiv_2211_02844.asepMatrix`,
  `Papers.arxiv_2211_02844.asepMatrix_eq_sum`.
- `\label{generator}`–`\label{hbp}` (ll. 802–845): `Papers.arxiv_2211_02844.numOp`,
  `Papers.arxiv_2211_02844.vacOp`, `Papers.arxiv_2211_02844.hBulkMat`,
  `Papers.arxiv_2211_02844.hMinusMat`, `Papers.arxiv_2211_02844.hPlusMat`,
  `Papers.arxiv_2211_02844.asepHamiltonian`,
  `Papers.arxiv_2211_02844.asepHamiltonian_eq_sum_hBulk_hEdge`.
- `\label{instcurrbulk}`–`\label{jstat}` (ll. 850–874): `Papers.arxiv_2211_02844.instCurrBulk`,
  `Papers.arxiv_2211_02844.leftCurr`, `Papers.arxiv_2211_02844.rightCurr`,
  `Papers.arxiv_2211_02844.asepGenerator_occInd_left`,
  `Papers.arxiv_2211_02844.asepGenerator_occInd_bulk`,
  `Papers.arxiv_2211_02844.asepGenerator_occInd_right`,
  `Papers.arxiv_2211_02844.stationary_current_eq`.

## Formalization notes

1. **Boundary sign typo in `\label{hbp}` (`main.tex:836`)**: Source writes
   $\tilde{h}^+_{L_+} = -(w^+_{L_+})^{\mathsf{T}} + (r - \ell)\hat{n}_{L_+}$ in the middle
   expression, which yields diagonal entry $\beta + r - \ell$ rather than $\beta - (r - \ell)$ and
   fails to cancel the bulk gradient telescope; the actual matrix displayed in lines 838–840 is
   $-(w^+_{L_+})^{\mathsf{T}} - (r - \ell)\hat{n}_{L_+}$ (`erratum_hbp_sign_counterexample`,
   `hPlusMat_eq_neg_transpose_sub`).
2. **Site index typo in right boundary current (`main.tex:868`)**: Source writes
   $j^+ = \beta \eta_{L_+} - \delta (1 - \eta_{L_-})$ with $L_-$ instead of $L_+$; the discrete
   continuity equation $\mathcal{L}\eta_{L_+} = j_{L_+-1} - j^+$ and stationary current equality
   require $j^+ = \beta \eta_{L_+} - \delta (1 - \eta_{L_+})$
   (`erratum_rightCurr_typo_counterexample`, `asepGenerator_occInd_right`).
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open Finset Matrix ProbabilityTheory

/-! ### 1. Open ASEP rates, generator, intensity matrix, and irreducibility -/

section AsepGenerator

/-- Bulk ASEP jump rate across bond `(k, k+1)` (`\eref{ASEPjumprate}`). -/
def asepBulkRate (r ℓ : ℝ) {L : ℕ} (η : SpinConfig L) (k : Fin L) (hk : k.val + 1 < L) : ℝ :=
  r * occInd (η k) * vacInd (η ⟨k.val + 1, hk⟩) +
    ℓ * vacInd (η k) * occInd (η ⟨k.val + 1, hk⟩)

/-- Definitional expansion of `Papers.arxiv_2211_02844.asepBulkRate`. -/
lemma asepBulkRate_def (r ℓ : ℝ) {L : ℕ} (η : SpinConfig L) (k : Fin L) (hk : k.val + 1 < L) :
    asepBulkRate r ℓ η k hk =
      r * occInd (η k) * vacInd (η ⟨k.val + 1, hk⟩) +
        ℓ * vacInd (η k) * occInd (η ⟨k.val + 1, hk⟩) := rfl

/-- Left boundary rate `b^-(η)` (`\eref{ASEPratebl}`). -/
def asepLeftRate (α γ : ℝ) {L : ℕ} (hL : 0 < L) (η : SpinConfig L) : ℝ :=
  α * vacInd (η ⟨0, hL⟩) + γ * occInd (η ⟨0, hL⟩)

/-- Definitional expansion of `Papers.arxiv_2211_02844.asepLeftRate`. -/
lemma asepLeftRate_def (α γ : ℝ) {L : ℕ} (hL : 0 < L) (η : SpinConfig L) :
    asepLeftRate α γ hL η = α * vacInd (η ⟨0, hL⟩) + γ * occInd (η ⟨0, hL⟩) := rfl

/-- Right boundary rate `b^+(η)` (`\eref{ASEPratebl}`). -/
def asepRightRate (β δ : ℝ) {L : ℕ} (hL : 0 < L) (η : SpinConfig L) : ℝ :=
  δ * vacInd (η ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩) +
    β * occInd (η ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩)

/-- Definitional expansion of `Papers.arxiv_2211_02844.asepRightRate`. -/
lemma asepRightRate_def (β δ : ℝ) {L : ℕ} (hL : 0 < L) (η : SpinConfig L) :
    asepRightRate β δ hL η =
      δ * vacInd (η ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩) +
        β * occInd (η ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩) := rfl

/-- Conservative off-diagonal Markov jump rate kernel of the open ASEP on `SpinConfig L`. -/
def asepJumpRate {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) (η η' : SpinConfig L) : ℝ :=
  (∑ k : Fin L,
      if hk : k.val + 1 < L then
        if η' = etaSwap k hk η then asepBulkRate r ℓ η k hk else 0
      else 0) +
    (if η' = etaFlip ⟨0, by omega⟩ η then asepLeftRate α γ (by omega) η else 0) +
    (if η' = etaFlip ⟨L - 1, by omega⟩ η then asepRightRate β δ (by omega) η else 0)

/-- Nonnegativity of off-diagonal jump rates for `0 ≤ r, ℓ, α, β, γ, δ`. -/
theorem hasNonnegOffDiag_asepJumpRate {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    HasNonnegOffDiag (asepJumpRate hL r ℓ α β γ δ) := by
  intro η η' _
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) ?_) ?_
  · split_ifs
    · exact add_nonneg
        (mul_nonneg (mul_nonneg hr (occInd_nonneg _)) (vacInd_nonneg _))
        (mul_nonneg (mul_nonneg hℓ (vacInd_nonneg _)) (occInd_nonneg _))
    · exact le_rfl
    · exact le_rfl
  · split_ifs
    · exact add_nonneg (mul_nonneg hα (vacInd_nonneg _)) (mul_nonneg hγ (occInd_nonneg _))
    · exact le_rfl
  · split_ifs
    · exact add_nonneg (mul_nonneg hδ (vacInd_nonneg _)) (mul_nonneg hβ (occInd_nonneg _))
    · exact le_rfl

/-- Markov generator `ℒ` of the open ASEP (`\eref{genASEP}`). -/
def asepGenerator {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) :
    (SpinConfig L → ℝ) → (SpinConfig L → ℝ) :=
  jumpGenerator (asepJumpRate hL r ℓ α β γ δ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.asepGenerator`. -/
lemma asepGenerator_def {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) (f : SpinConfig L → ℝ) :
    asepGenerator hL r ℓ α β γ δ f = jumpGenerator (asepJumpRate hL r ℓ α β γ δ) f := rfl

/-- Exact expansion of `Papers.arxiv_2211_02844.asepGenerator` matching
`\eref{genASEP}`–`\eref{genASEPboundary}`. -/
theorem asepGenerator_apply {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ)
    (f : SpinConfig L → ℝ) (η : SpinConfig L) :
    asepGenerator hL r ℓ α β γ δ f η =
      (∑ k : Fin L, if hk : k.val + 1 < L then
          asepBulkRate r ℓ η k hk * (f (etaSwap k hk η) - f η) else 0) +
        asepLeftRate α γ (by omega) η * (f (etaFlip ⟨0, by omega⟩ η) - f η) +
        asepRightRate β δ (by omega) η * (f (etaFlip ⟨L - 1, by omega⟩ η) - f η) := by
  rw [asepGenerator_def, jumpGenerator_apply]
  have heq : ∀ η' : SpinConfig L,
      asepJumpRate hL r ℓ α β γ δ η η' * (f η' - f η) =
        (∑ k : Fin L, if hk : k.val + 1 < L then
            if η' = etaSwap k hk η then asepBulkRate r ℓ η k hk * (f η' - f η) else 0
          else 0) +
          (if η' = etaFlip ⟨0, by omega⟩ η then
            asepLeftRate α γ (by omega) η * (f η' - f η) else 0) +
          (if η' = etaFlip ⟨L - 1, by omega⟩ η then
            asepRightRate β δ (by omega) η * (f η' - f η) else 0) := by
    intro η'
    simp only [asepJumpRate, add_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.val + 1 < L
      · by_cases hswap : η' = etaSwap k hk η
        · simp [hk, hswap]
        · simp [hk, hswap]
      · simp [hk]
    · by_cases hf0 : η' = etaFlip ⟨0, by omega⟩ η <;> simp [hf0]
    · by_cases hfL : η' = etaFlip ⟨L - 1, by omega⟩ η <;> simp [hfL]
  simp_rw [heq, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val + 1 < L
    · simp [hk, Finset.sum_ite_eq']
    · simp [hk]
  · simp [Finset.sum_ite_eq']
  · simp [Finset.sum_ite_eq']

/-- Two-site bulk intensity matrix `w^b` (`770`). -/
def wBulkMat {R : Type*} [Neg R] [Zero R] (r ℓ : R) :
    Matrix (Bool × Bool) (Bool × Bool) R :=
  Matrix.of fun p q ↦ match p, q with
    | (false, true), (false, true) => -ℓ
    | (false, true), (true, false) => ℓ
    | (true, false), (false, true) => r
    | (true, false), (true, false) => -r
    | _, _ => 0

/-- Left boundary intensity matrix `w^-` (`776`). -/
def wMinusMat {R : Type*} [Neg R] (α γ : R) : Matrix Bool Bool R :=
  Matrix.of fun a b ↦ match a, b with
    | false, false => -α
    | false, true => α
    | true, false => γ
    | true, true => -γ

/-- Right boundary intensity matrix `w^+` (`780`). -/
def wPlusMat {R : Type*} [Neg R] (β δ : R) : Matrix Bool Bool R :=
  Matrix.of fun a b ↦ match a, b with
    | false, false => -δ
    | false, true => δ
    | true, false => β
    | true, true => -β

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.wBulkMat`. -/
@[simp] lemma wBulkMat_apply {R : Type*} [Neg R] [Zero R] (r ℓ : R) (p q : Bool × Bool) :
    wBulkMat r ℓ p q = match p, q with
      | (false, true), (false, true) => -ℓ
      | (false, true), (true, false) => ℓ
      | (true, false), (false, true) => r
      | (true, false), (true, false) => -r
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.wMinusMat`. -/
@[simp] lemma wMinusMat_apply {R : Type*} [Neg R] (α γ : R) (a b : Bool) :
    wMinusMat α γ a b = match a, b with
      | false, false => -α
      | false, true => α
      | true, false => γ
      | true, true => -γ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.wPlusMat`. -/
@[simp] lemma wPlusMat_apply {R : Type*} [Neg R] (β δ : R) (a b : Bool) :
    wPlusMat β δ a b = match a, b with
      | false, false => -δ
      | false, true => δ
      | true, false => β
      | true, true => -β := rfl

/-- Intensity matrix `W = jumpRateMatrix asepJumpRate` of the open ASEP (`\eref{MASEP}`). -/
noncomputable def asepMatrix {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) :
    Matrix (SpinConfig L) (SpinConfig L) ℝ :=
  jumpRateMatrix (asepJumpRate hL r ℓ α β γ δ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.asepMatrix`. -/
lemma asepMatrix_def {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) :
    asepMatrix hL r ℓ α β γ δ = jumpRateMatrix (asepJumpRate hL r ℓ α β γ δ) := rfl

/-- Local/bond Kronecker decomposition `\eref{MASEP}` (`W = W_{bulk} + W_{edge}`). -/
theorem asepMatrix_eq_sum {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) :
    asepMatrix hL r ℓ α β γ δ =
      (∑ k : Fin L, if hk : k.val + 1 < L then bondOp k hk (wBulkMat r ℓ) else 0) +
        localOp ⟨0, by omega⟩ (wMinusMat α γ) +
        localOp ⟨L - 1, by omega⟩ (wPlusMat β δ) := by
  ext η η'
  by_cases hne : η = η'
  · subst hne
    have hdiag : asepMatrix hL r ℓ α β γ δ η η =
        -((∑ k : Fin L, if hk : k.val + 1 < L then
            if η k ≠ η ⟨k.val + 1, hk⟩ then asepBulkRate r ℓ η k hk else 0 else 0) +
          asepLeftRate α γ (by omega) η + asepRightRate β δ (by omega) η) := by
      rw [asepMatrix_def, jumpRateMatrix_diag]
      have hfilt : (∑ z ∈ Finset.univ.erase η, asepJumpRate hL r ℓ α β γ δ η z) =
          ∑ ζ : SpinConfig L, if ζ ≠ η then asepJumpRate hL r ℓ α β γ δ η ζ else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext z; simp) fun _ _ ↦ rfl
      rw [hfilt]
      have htot : ∀ ζ : SpinConfig L,
          (if ζ ≠ η then asepJumpRate hL r ℓ α β γ δ η ζ else 0) =
            (∑ k : Fin L, if hk : k.val + 1 < L then
                if η k ≠ η ⟨k.val + 1, hk⟩ ∧ ζ = etaSwap k hk η then
                  asepBulkRate r ℓ η k hk else 0 else 0) +
              (if ζ = etaFlip ⟨0, by omega⟩ η then asepLeftRate α γ (by omega) η else 0) +
              (if ζ = etaFlip ⟨L - 1, by omega⟩ η then asepRightRate β δ (by omega) η else 0) := by
        intro ζ
        by_cases hζ : ζ = η
        · subst ζ
          rw [ite_eq_right (not_not.mpr rfl)]
          have hs : ∀ k : Fin L, (if hk : k.val + 1 < L then
              if η k ≠ η ⟨k.val + 1, hk⟩ ∧ η = etaSwap k hk η then
                asepBulkRate r ℓ η k hk else 0 else 0) = 0 := fun k ↦ by
            by_cases hk : k.val + 1 < L
            · have : ¬ (η k ≠ η ⟨k.val + 1, hk⟩ ∧ η = etaSwap k hk η) := fun ⟨hc, he⟩ ↦
                ((etaSwap_ne_self_iff k hk η).mpr hc) he.symm
              simp [hk, this]
            · simp [hk]
          simp [hs, (etaFlip_ne_self _ _).symm]
        · rw [ite_eq_left hζ, asepJumpRate]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k.val + 1 < L
          · by_cases hsw : ζ = etaSwap k hk η
            · have hdiff : η k ≠ η ⟨k.val + 1, hk⟩ :=
                (etaSwap_ne_self_iff k hk η).mp (hsw ▸ hζ)
              simp [hk, hsw, hdiff]
            · simp [hk, hsw]
          · simp [hk]
      simp_rw [htot, Finset.sum_add_distrib]
      congr 1
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k.val + 1 < L
        · by_cases hd : η k ≠ η ⟨k.val + 1, hk⟩
          · simp [hk, hd, Finset.sum_ite_eq']
          · simp [hk, hd]
        · simp [hk]
      · simp [Finset.sum_ite_eq']
      · simp [Finset.sum_ite_eq']
    rw [hdiag]
    simp only [Matrix.add_apply, Matrix.sum_apply]
    have hm : (localOp ⟨0, by omega⟩ (wMinusMat α γ)) η η = -asepLeftRate α γ (by omega) η := by
      rw [localOp_apply, ite_eq_left fun _ _ ↦ rfl, asepLeftRate_def]
      cases η ⟨0, by omega⟩ <;>
        simp [occInd_true, occInd_false, vacInd_true, vacInd_false]
    have hp : (localOp ⟨L - 1, by omega⟩ (wPlusMat β δ)) η η =
        -asepRightRate β δ (by omega) η := by
      rw [localOp_apply, ite_eq_left fun _ _ ↦ rfl, asepRightRate_def]
      cases η ⟨L - 1, by omega⟩ <;>
        simp [occInd_true, occInd_false, vacInd_true, vacInd_false]
    have hb : ∀ k : Fin L, (if hk : k.val + 1 < L then bondOp k hk (wBulkMat r ℓ) else 0) η η =
        -(if hk : k.val + 1 < L then
            if η k ≠ η ⟨k.val + 1, hk⟩ then asepBulkRate r ℓ η k hk else 0 else 0) := by
      intro k
      by_cases hk : k.val + 1 < L
      · rw [dite_eq_left hk, dite_eq_left hk, bondOp_apply, ite_eq_left (fun _ _ _ ↦ rfl),
          asepBulkRate_def]
        cases η k <;> cases η ⟨k.val + 1, hk⟩ <;>
          simp [occInd_true, occInd_false, vacInd_true, vacInd_false]
      · simp [hk]
    rw [hm, hp]
    simp_rw [hb]
    rw [Finset.sum_neg_distrib, neg_add, neg_add]
  · rw [asepMatrix_def, jumpRateMatrix_of_ne _ hne]
    simp only [asepJumpRate, Matrix.add_apply, Matrix.sum_apply]
    have hLmat : (localOp ⟨0, by omega⟩ (wMinusMat α γ)) η η' =
        if η' = etaFlip ⟨0, by omega⟩ η then asepLeftRate α γ (by omega) η else 0 := by
      rw [localOp_apply, asepLeftRate_def]
      by_cases hf : η' = etaFlip ⟨0, by omega⟩ η
      · subst hf
        rw [ite_eq_left rfl, ite_eq_left fun j hj ↦ (etaFlip_apply_ne hj η).symm,
          etaFlip_apply_self]
        cases η ⟨0, by omega⟩ <;>
          simp [occInd_true, occInd_false, vacInd_true, vacInd_false]
      · rw [ite_eq_right hf]
        by_cases hagree : ∀ j : Fin L, j ≠ ⟨0, by omega⟩ → η j = η' j
        · exfalso; apply hf; ext j
          by_cases hj : j = ⟨0, by omega⟩
          · subst hj
            rw [etaFlip_apply_self]
            cases h0 : η ⟨0, by omega⟩ <;> cases h0' : η' ⟨0, by omega⟩
            · exact False.elim (hne (funext fun i ↦
                if hi : i = ⟨0, by omega⟩ then hi ▸ h0.trans h0'.symm else hagree i hi))
            · rfl
            · rfl
            · exact False.elim (hne (funext fun i ↦
                if hi : i = ⟨0, by omega⟩ then hi ▸ h0.trans h0'.symm else hagree i hi))
          · simp [etaFlip_apply_ne hj, hagree j hj]
        · rw [ite_eq_right hagree]
    have hRmat : (localOp ⟨L - 1, by omega⟩ (wPlusMat β δ)) η η' =
        if η' = etaFlip ⟨L - 1, by omega⟩ η then asepRightRate β δ (by omega) η else 0 := by
      rw [localOp_apply, asepRightRate_def]
      by_cases hf : η' = etaFlip ⟨L - 1, by omega⟩ η
      · subst hf
        rw [ite_eq_left rfl, ite_eq_left fun j hj ↦ (etaFlip_apply_ne hj η).symm,
          etaFlip_apply_self]
        cases η ⟨L - 1, by omega⟩ <;>
          simp [occInd_true, occInd_false, vacInd_true, vacInd_false]
      · rw [ite_eq_right hf]
        by_cases hagree : ∀ j : Fin L, j ≠ ⟨L - 1, by omega⟩ → η j = η' j
        · exfalso; apply hf; ext j
          by_cases hj : j = ⟨L - 1, by omega⟩
          · subst hj
            rw [etaFlip_apply_self]
            cases h0 : η ⟨L - 1, by omega⟩ <;> cases h0' : η' ⟨L - 1, by omega⟩
            · exact False.elim (hne (funext fun i ↦
                if hi : i = ⟨L - 1, by omega⟩ then hi ▸ h0.trans h0'.symm else hagree i hi))
            · rfl
            · rfl
            · exact False.elim (hne (funext fun i ↦
                if hi : i = ⟨L - 1, by omega⟩ then hi ▸ h0.trans h0'.symm else hagree i hi))
          · simp [etaFlip_apply_ne hj, hagree j hj]
        · rw [ite_eq_right hagree]
    have hBmat : ∀ k : Fin L,
        (if hk : k.val + 1 < L then bondOp k hk (wBulkMat r ℓ) else 0) η η' =
          if hk : k.val + 1 < L then
            if η' = etaSwap k hk η then asepBulkRate r ℓ η k hk else 0 else 0 := by
      intro k
      by_cases hk : k.val + 1 < L
      · simp only [hk, dite_true, bondOp_apply, asepBulkRate_def]
        by_cases hs : η' = etaSwap k hk η
        · subst hs
          rw [ite_eq_left rfl, ite_eq_left fun j hj1 hj2 ↦ (etaSwap_apply_ne hk hj1 hj2 η).symm,
            etaSwap_apply_left, etaSwap_apply_right]
          cases η k <;> cases η ⟨k.val + 1, hk⟩ <;>
            simp [occInd_true, occInd_false, vacInd_true, vacInd_false]
        · rw [ite_eq_right hs]
          by_cases hagree : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
          · rw [ite_eq_left hagree]
            by_cases hp : η k = η' k ∧ η ⟨k.val + 1, hk⟩ = η' ⟨k.val + 1, hk⟩
            · exact False.elim (hne (funext fun j ↦ by
                by_cases hj1 : j = k
                · subst hj1; exact hp.1
                · by_cases hj2 : j = ⟨k.val + 1, hk⟩
                  · subst hj2; exact hp.2
                  · exact hagree j hj1 hj2))
            · by_cases hsw : η' k = η ⟨k.val + 1, hk⟩ ∧ η' ⟨k.val + 1, hk⟩ = η k
              · exact False.elim (hs (funext fun j ↦ by
                  by_cases hj1 : j = k
                  · subst hj1; simp [hsw.1]
                  · by_cases hj2 : j = ⟨k.val + 1, hk⟩
                    · subst hj2; simp [hsw.2]
                    · exact (hagree j hj1 hj2).symm.trans (etaSwap_apply_ne hk hj1 hj2 η).symm))
              · revert hp hsw
                cases η k <;> cases η ⟨k.val + 1, hk⟩ <;>
                  cases η' k <;> cases η' ⟨k.val + 1, hk⟩ <;>
                  simp [wBulkMat_apply]
          · rw [ite_eq_right hagree]
      · simp [hk]
    rw [hLmat, hRmat]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
    exact (Finset.sum_congr rfl fun k _ ↦ hBmat k).symm

/-- `Papers.arxiv_2211_02844.asepMatrix` is a Markov generator for `0 ≤ r, ℓ, α, β, γ, δ`. -/
theorem isMarkovGenerator_asepMatrix {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    (asepMatrix hL r ℓ α β γ δ).IsMarkovGenerator :=
  (isMarkovGenerator_jumpRateMatrix_iff _).mpr
    (hasNonnegOffDiag_asepJumpRate hL hr hℓ hα hβ hγ hδ)

private lemma pow_add_pos_of_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hnn : ∀ i j, 0 ≤ A i j) {m n : ℕ} {i k j : S}
    (hm : 0 < (A ^ m) i k) (hn : 0 < (A ^ n) k j) : 0 < (A ^ (m + n)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun l _ ↦ mul_nonneg (pow_apply_nonneg hnn m i l) (pow_apply_nonneg hnn n l j))
    ⟨k, Finset.mem_univ k, mul_pos hm hn⟩

/-- Irreducibility of `(asepMatrix hL r ℓ α β γ δ).offDiagPart` when `0 < r, ℓ, α, β, γ, δ`. -/
theorem isIrreducible_offDiagPart_asepMatrix {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    (asepMatrix hL r ℓ α β γ δ).offDiagPart.IsIrreducible := by
  let W := asepMatrix hL r ℓ α β γ δ
  let A := W.offDiagPart
  have hW := isMarkovGenerator_asepMatrix hL hr.le hℓ.le hα.le hβ.le hγ.le hδ.le
  have hnn : ∀ i j : SpinConfig L, 0 ≤ A i j := fun i j ↦ by
    dsimp only [A, W]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.offDiagPart_apply_of_ne _ hij]; exact hW.offDiag hij
  have hflip0 : ∀ η : SpinConfig L, 0 < A η (etaFlip ⟨0, by omega⟩ η) := fun η ↦ by
    have hne : η ≠ etaFlip ⟨0, by omega⟩ η := (etaFlip_ne_self _ _).symm
    dsimp only [A, W]
    rw [Matrix.offDiagPart_apply_of_ne _ hne, asepMatrix_def, jumpRateMatrix_of_ne _ hne]
    refine add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ ?_) ?_) ?_
    · split_ifs
      · exact add_nonneg (mul_nonneg (mul_nonneg hr.le (occInd_nonneg _)) (vacInd_nonneg _))
          (mul_nonneg (mul_nonneg hℓ.le (vacInd_nonneg _)) (occInd_nonneg _))
      · exact le_rfl
      · exact le_rfl
    · rw [ite_eq_left rfl, asepLeftRate_def]
      cases η ⟨0, by omega⟩ <;>
        simp [occInd_true, occInd_false, vacInd_true, vacInd_false, hα, hγ]
    · split_ifs
      · exact add_nonneg (mul_nonneg hδ.le (vacInd_nonneg _)) (mul_nonneg hβ.le (occInd_nonneg _))
      · exact le_rfl
  have hswap : ∀ η : SpinConfig L, ∀ (k : Fin L) (hk : k.val + 1 < L),
      η k ≠ η ⟨k.val + 1, hk⟩ → 0 < A η (etaSwap k hk η) := fun η k hk hd ↦ by
    have hne : η ≠ etaSwap k hk η := ((etaSwap_ne_self_iff k hk η).mpr hd).symm
    dsimp only [A, W]
    rw [Matrix.offDiagPart_apply_of_ne _ hne, asepMatrix_def, jumpRateMatrix_of_ne _ hne]
    refine add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (Finset.sum_pos' ?_ ⟨k, Finset.mem_univ k, ?_⟩) ?_) ?_
    · intro k' _
      split_ifs
      · exact add_nonneg (mul_nonneg (mul_nonneg hr.le (occInd_nonneg _)) (vacInd_nonneg _))
          (mul_nonneg (mul_nonneg hℓ.le (vacInd_nonneg _)) (occInd_nonneg _))
      · exact le_rfl
      · exact le_rfl
    · rw [dite_eq_left hk, ite_eq_left rfl, asepBulkRate_def]
      cases h1 : η k <;> cases h2 : η ⟨k.val + 1, hk⟩
      · exact False.elim (hd (h1.trans h2.symm))
      · simp [occInd_true, occInd_false, vacInd_true, vacInd_false, hℓ]
      · simp [occInd_true, occInd_false, vacInd_true, vacInd_false, hr]
      · exact False.elim (hd (h1.trans h2.symm))
    · split_ifs
      · exact add_nonneg (mul_nonneg hα.le (vacInd_nonneg _)) (mul_nonneg hγ.le (occInd_nonneg _))
      · exact le_rfl
    · split_ifs
      · exact add_nonneg (mul_nonneg hδ.le (vacInd_nonneg _)) (mul_nonneg hβ.le (occInd_nonneg _))
      · exact le_rfl
  have hsym : ∀ η₁ η₂ : SpinConfig L, 0 < A η₁ η₂ → 0 < A η₂ η₁ := by
    intro η₁ η₂ hpos
    by_cases heq : η₁ = η₂
    · subst heq; dsimp only [A, W] at hpos; rw [Matrix.offDiagPart_apply_diag] at hpos
      exact False.elim (lt_irrefl 0 hpos)
    have hoff : 0 < asepJumpRate hL r ℓ α β γ δ η₁ η₂ := by
      dsimp only [A, W] at hpos
      rwa [Matrix.offDiagPart_apply_of_ne _ heq, asepMatrix_def, jumpRateMatrix_of_ne _ heq] at hpos
    have hcase : (∃ (k : Fin L) (hk : k.val + 1 < L), η₂ = etaSwap k hk η₁) ∨
        η₂ = etaFlip ⟨0, by omega⟩ η₁ ∨ η₂ = etaFlip ⟨L - 1, by omega⟩ η₁ := by
      by_contra hnot
      push Not at hnot
      have hz : asepJumpRate hL r ℓ α β γ δ η₁ η₂ = 0 := by
        simp only [asepJumpRate]
        have hs : ∀ k : Fin L, (if hk : k.val + 1 < L then
            if η₂ = etaSwap k hk η₁ then asepBulkRate r ℓ η₁ k hk else 0 else 0) = 0 :=
          fun k ↦ by by_cases hk : k.val + 1 < L <;> simp [hk, hnot.1 k]
        simp [Finset.sum_eq_zero (fun k _ ↦ hs k), hnot.2.1, hnot.2.2]
      linarith
    rcases hcase with ⟨k, hk, hsw⟩ | hf0 | hfL
    · subst hsw
      have hd : (etaSwap k hk η₁) k ≠ (etaSwap k hk η₁) ⟨k.val + 1, hk⟩ := by
        simp [((etaSwap_ne_self_iff k hk η₁).mp (Ne.symm heq)).symm]
      simpa using hswap (etaSwap k hk η₁) k hk hd
    · subst hf0
      simpa using hflip0 (etaFlip ⟨0, by omega⟩ η₁)
    · subst hfL
      have hne' : etaFlip ⟨L - 1, by omega⟩ η₁ ≠ η₁ := etaFlip_ne_self _ _
      dsimp only [A, W]
      rw [Matrix.offDiagPart_apply_of_ne _ hne', asepMatrix_def, jumpRateMatrix_of_ne _ hne']
      refine add_pos_of_nonneg_of_pos (add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) ?_) ?_
      · split_ifs
        · exact add_nonneg (mul_nonneg (mul_nonneg hr.le (occInd_nonneg _)) (vacInd_nonneg _))
            (mul_nonneg (mul_nonneg hℓ.le (vacInd_nonneg _)) (occInd_nonneg _))
        · exact le_rfl
        · exact le_rfl
      · split_ifs
        · exact add_nonneg (mul_nonneg hα.le (vacInd_nonneg _)) (mul_nonneg hγ.le (occInd_nonneg _))
        · exact le_rfl
      · rw [ite_eq_left (by simp), asepRightRate_def, etaFlip_apply_self]
        cases η₁ ⟨L - 1, by omega⟩
        · simp [occInd_true, vacInd_true, hβ]
        · simp [occInd_false, vacInd_false, hδ]
  let wt : SpinConfig L → ℕ := fun η ↦ ∑ i : Fin L, (i.val + 1) * (if η i then 1 else 0)
  let η0 : SpinConfig L := fun _ ↦ false
  have hto0 : ∀ η : SpinConfig L, ∃ n : ℕ, 0 < (A ^ n) η η0 := by
    have hrec : ∀ w : ℕ, ∀ η : SpinConfig L, wt η = w → ∃ n : ℕ, 0 < (A ^ n) η η0 := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro η hw
        by_cases hzero : ∀ i : Fin L, η i = false
        · have heq : η = η0 := funext hzero
          subst heq
          exact ⟨0, by simp⟩
        · push Not at hzero
          let trues := Finset.univ.filter (fun i : Fin L ↦ η i = true)
          have hne_trues : trues.Nonempty := by
            obtain ⟨i, hi⟩ := hzero
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Bool.eq_true_of_not_eq_false hi⟩⟩
          let k := trues.min' hne_trues
          have hk_t : η k = true := (Finset.mem_filter.mp (Finset.min'_mem trues hne_trues)).2
          by_cases hk0 : k.val = 0
          · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
            have h0_t : η ⟨0, by omega⟩ = true := hk_eq ▸ hk_t
            let η1 := etaFlip ⟨0, by omega⟩ η
            have hstep : 0 < (A ^ 1) η η1 := by simpa [pow_one] using hflip0 η
            have hwt : wt η1 < w := by
              rw [← hw]
              simp only [wt]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩),
                ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
              have hs : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
                    (i.val + 1) * (if η1 i then 1 else 0) =
                  ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩,
                    (i.val + 1) * (if η i then 1 else 0) :=
                Finset.sum_congr rfl fun i hi ↦ by
                  simp [η1, etaFlip_apply_ne (Finset.ne_of_mem_erase hi)]
              rw [hs]
              simp [η1, h0_t]
            obtain ⟨n, hn⟩ := ih (wt η1) hwt η1 rfl
            exact ⟨1 + n, pow_add_pos_of_nonneg hnn hstep hn⟩
          · let km : Fin L := ⟨k.val - 1, by omega⟩
            have hkm_lt : km.val + 1 < L := by simp [km]; omega
            have hkm_f : η km = false := by
              by_contra hc
              have hmem : km ∈ trues :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ km, Bool.eq_true_of_not_eq_false hc⟩
              have hle := Finset.min'_le trues km hmem
              change k.val ≤ km.val at hle
              simp [km] at hle; omega
            have hne_pair : η km ≠ η ⟨km.val + 1, hkm_lt⟩ := by
              have hk_eq : (⟨km.val + 1, hkm_lt⟩ : Fin L) = k := Fin.ext (by simp [km]; omega)
              rw [hk_eq, hkm_f, hk_t]
              decide
            let η1 := etaSwap km hkm_lt η
            have hstep : 0 < (A ^ 1) η η1 := by simpa [pow_one] using hswap η km hkm_lt hne_pair
            have hwt : wt η1 < w := by
              rw [← hw]
              have hk_eq : (⟨km.val + 1, hkm_lt⟩ : Fin L) = k := Fin.ext (by simp [km]; omega)
              have hk_ne : k ≠ km := Fin.ext_iff.ne.mpr (by dsimp [km]; omega)
              have hk_mem : k ∈ Finset.univ.erase km :=
                Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩
              simp only [wt]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ km),
                ← Finset.add_sum_erase _ _ hk_mem,
                ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ km),
                ← Finset.add_sum_erase _ _ hk_mem]
              have hs : ∑ i ∈ (Finset.univ.erase km).erase k,
                    (i.val + 1) * (if η1 i then 1 else 0) =
                  ∑ i ∈ (Finset.univ.erase km).erase k,
                    (i.val + 1) * (if η i then 1 else 0) :=
                Finset.sum_congr rfl fun i hi ↦ by
                  have hi1 := (Finset.mem_erase.mp hi).1
                  have hi2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                  have hne1 : i ≠ ⟨km.val + 1, hkm_lt⟩ := by rwa [hk_eq]
                  simp [η1, etaSwap_apply_ne hkm_lt hi2 hne1]
              have h1km : η1 km = true := by rw [← hk_eq] at hk_t; simpa [η1] using hk_t
              have h1k : η1 k = false := by
                have := etaSwap_apply_right km hkm_lt η
                rw [hk_eq] at this; rw [← hkm_f]; simpa [η1] using this
              rw [h1km, h1k, hkm_f, hk_t, hs]
              simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, zero_add]
              dsimp only [km]
              omega
            obtain ⟨n, hn⟩ := ih (wt η1) hwt η1 rfl
            exact ⟨1 + n, pow_add_pos_of_nonneg hnn hstep hn⟩
    exact fun η ↦ hrec (wt η) η rfl
  have hfrom0 : ∀ η : SpinConfig L, ∃ n : ℕ, 0 < (A ^ n) η0 η := by
    have hpow_sym : ∀ n η₁ η₂, 0 < (A ^ n) η₁ η₂ → 0 < (A ^ n) η₂ η₁ := by
      intro n
      induction n with
      | zero => intro η₁ η₂ h; by_cases he : η₁ = η₂ <;> simp_all
      | succ n ih =>
          intro η₁ η₂ h
          rw [pow_succ, Matrix.mul_apply] at h
          rw [pow_succ', Matrix.mul_apply]
          obtain ⟨γ, -, hpos⟩ := (Finset.sum_pos_iff_of_nonneg fun x _ ↦
            mul_nonneg (pow_apply_nonneg hnn n η₁ x) (hnn x η₂)).mp h
          have h1 : 0 < (A ^ n) η₁ γ := by
            by_contra hc; push Not at hc
            have h0 : (A ^ n) η₁ γ = 0 := le_antisymm hc (pow_apply_nonneg hnn n η₁ γ)
            simp [h0] at hpos
          have h2 : 0 < A γ η₂ := by
            by_contra hc; push Not at hc
            have h0 : A γ η₂ = 0 := le_antisymm hc (hnn γ η₂)
            simp [h0] at hpos
          exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hnn η₂ x) (pow_apply_nonneg hnn n x η₁))
            ⟨γ, Finset.mem_univ γ, mul_pos (hsym γ η₂ h2) (ih η₁ γ h1)⟩
    exact fun η ↦ let ⟨n, hn⟩ := hto0 η; ⟨n, hpow_sym n η η0 hn⟩
  have hloop : 0 < (A ^ 2) η0 η0 := by
    rw [pow_two, Matrix.mul_apply]
    exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hnn η0 x) (hnn x η0))
      ⟨etaFlip ⟨0, by omega⟩ η0, Finset.mem_univ _,
        mul_pos (hflip0 η0) (hsym η0 _ (hflip0 η0))⟩
  refine (isIrreducible_iff_exists_pow_pos hnn).mpr fun η η' ↦ ?_
  obtain ⟨m, hm⟩ := hto0 η
  obtain ⟨n, hn⟩ := hfrom0 η'
  exact ⟨m + 2 + n, by omega,
    pow_add_pos_of_nonneg hnn (pow_add_pos_of_nonneg hnn hm hloop) hn⟩

/-- Compatibility of `Papers.arxiv_2211_02844.etaSwap` with `ProbabilityTheory.swapCoord`. -/
lemma etaSwap_eq_swapCoord {L : ℕ} (k : Fin L) (hk : k.val + 1 < L) (η : SpinConfig L) :
    etaSwap k hk η = swapCoord k ⟨k.val + 1, hk⟩ η := by
  ext i
  by_cases hi1 : i = k
  · subst hi1; simp
  · by_cases hi2 : i = ⟨k.val + 1, hk⟩
    · subst hi2; simp
    · simp [hi1, hi2, swapCoord_of_ne]

end AsepGenerator

/-! ### 2. Quantum spin-chain Hamiltonian and shifted bulk/boundary decomposition -/

section HamiltonianDecomposition

/-- Single-site particle number operator `\hat{n} = diag(0, 1)` (`803`). -/
def numOp {R : Type*} [Zero R] [One R] : Matrix Bool Bool R :=
  Matrix.of fun a b ↦ match a, b with
    | true, true => 1
    | _, _ => 0

/-- Single-site vacancy projector `\hat{v} = diag(1, 0)` (`2495`). -/
def vacOp {R : Type*} [Zero R] [One R] : Matrix Bool Bool R :=
  Matrix.of fun a b ↦ match a, b with
    | false, false => 1
    | _, _ => 0

/-- Shifted two-site bulk Hamiltonian `\tilde{h}` (`\eref{hbulk}`). -/
def hBulkMat {R : Type*} [Neg R] [Zero R] (r ℓ : R) :
    Matrix (Bool × Bool) (Bool × Bool) R :=
  Matrix.of fun p q ↦ match p, q with
    | (false, true), (false, true) => r
    | (false, true), (true, false) => -r
    | (true, false), (false, true) => -ℓ
    | (true, false), (true, false) => ℓ
    | _, _ => 0

/-- Shifted left boundary Hamiltonian `\tilde{h}^-` (`\eref{hbm}`). -/
def hMinusMat {R : Type*} [Add R] [Sub R] [Neg R] (r ℓ α γ : R) : Matrix Bool Bool R :=
  Matrix.of fun a b ↦ match a, b with
    | false, false => α
    | false, true => -γ
    | true, false => -α
    | true, true => γ + r - ℓ

/-- Shifted right boundary Hamiltonian `\tilde{h}^+` (`\eref{hbp}`). -/
def hPlusMat {R : Type*} [Sub R] [Neg R] (r ℓ β δ : R) : Matrix Bool Bool R :=
  Matrix.of fun a b ↦ match a, b with
    | false, false => δ
    | false, true => -β
    | true, false => -δ
    | true, true => β - (r - ℓ)

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.numOp`. -/
@[simp] lemma numOp_apply {R : Type*} [Zero R] [One R] (a b : Bool) :
    numOp (R := R) a b = match a, b with | true, true => 1 | _, _ => 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.vacOp`. -/
@[simp] lemma vacOp_apply {R : Type*} [Zero R] [One R] (a b : Bool) :
    vacOp (R := R) a b = match a, b with | false, false => 1 | _, _ => 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.hBulkMat`. -/
@[simp] lemma hBulkMat_apply {R : Type*} [Neg R] [Zero R] (r ℓ : R) (p q : Bool × Bool) :
    hBulkMat r ℓ p q = match p, q with
      | (false, true), (false, true) => r
      | (false, true), (true, false) => -r
      | (true, false), (false, true) => -ℓ
      | (true, false), (true, false) => ℓ
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.hMinusMat`. -/
@[simp] lemma hMinusMat_apply {R : Type*} [Add R] [Sub R] [Neg R] (r ℓ α γ : R) (a b : Bool) :
    hMinusMat r ℓ α γ a b = match a, b with
      | false, false => α
      | false, true => -γ
      | true, false => -α
      | true, true => γ + r - ℓ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_02844.hPlusMat`. -/
@[simp] lemma hPlusMat_apply {R : Type*} [Sub R] [Neg R] (r ℓ β δ : R) (a b : Bool) :
    hPlusMat r ℓ β δ a b = match a, b with
      | false, false => δ
      | false, true => -β
      | true, false => -δ
      | true, true => β - (r - ℓ) := rfl

/-- Embedding of a left-site operator `localOp k A` into the bond space `(k, k+1)`. -/
theorem localOp_eq_bondOp_left {R : Type*} [Zero R] {L : ℕ} (k : Fin L) (hk : k.val + 1 < L)
    (A : Matrix Bool Bool R) :
    localOp k A =
      bondOp k hk (Matrix.of fun p q ↦ if p.2 = q.2 then A p.1 q.1 else 0) := by
  ext η η'
  rw [localOp_apply, bondOp_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → η j = η' j
  · have hb : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j :=
      fun j hj _ ↦ h j hj
    have hk1 : η ⟨k.val + 1, hk⟩ = η' ⟨k.val + 1, hk⟩ :=
      h ⟨k.val + 1, hk⟩ (Fin.ext_iff.ne.mpr (by dsimp; omega))
    rw [ite_eq_left h, ite_eq_left hb]
    simp [hk1]
  · by_cases hb : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
    · have hne : η ⟨k.val + 1, hk⟩ ≠ η' ⟨k.val + 1, hk⟩ := fun heq ↦
        h fun j hj ↦ if hj2 : j = ⟨k.val + 1, hk⟩ then hj2 ▸ heq else hb j hj hj2
      rw [ite_eq_right h, ite_eq_left hb]
      simp [hne]
    · rw [ite_eq_right h, ite_eq_right hb]

/-- Embedding of a right-site operator `localOp (k+1) A` into the bond space `(k, k+1)`. -/
theorem localOp_eq_bondOp_right {R : Type*} [Zero R] {L : ℕ} (k : Fin L) (hk : k.val + 1 < L)
    (A : Matrix Bool Bool R) :
    localOp ⟨k.val + 1, hk⟩ A =
      bondOp k hk (Matrix.of fun p q ↦ if p.1 = q.1 then A p.2 q.2 else 0) := by
  ext η η'
  rw [localOp_apply, bondOp_apply]
  by_cases h : ∀ j : Fin L, j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
  · have hb : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j :=
      fun j _ hj2 ↦ h j hj2
    have hk0 : η k = η' k := h k (Fin.ext_iff.ne.mpr (by dsimp; omega))
    rw [ite_eq_left h, ite_eq_left hb]
    simp [hk0]
  · by_cases hb : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
    · have hne : η k ≠ η' k := fun heq ↦
        h fun j hj2 ↦ if hj1 : j = k then hj1 ▸ heq else hb j hj1 hj2
      rw [ite_eq_right h, ite_eq_left hb]
      simp [hne]
    · rw [ite_eq_right h, ite_eq_right hb]

/-- Quantum spin-chain Hamiltonian `H = -Wᵀ` of the open ASEP (`\eref{generator}`). -/
noncomputable def asepHamiltonian {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) :
    Matrix (SpinConfig L) (SpinConfig L) ℝ :=
  (asepMatrix hL r ℓ α β γ δ).generatorHamiltonian

/-- Definitional expansion of `Papers.arxiv_2211_02844.asepHamiltonian`. -/
lemma asepHamiltonian_def {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) :
    asepHamiltonian hL r ℓ α β γ δ = -(asepMatrix hL r ℓ α β γ δ)ᵀ := rfl

/-- Negative transpose form of `Papers.arxiv_2211_02844.asepHamiltonian`
(`H = -∑ (w^b)ᵀ - (w^-)ᵀ - (w^+)ᵀ`). -/
theorem asepHamiltonian_eq_neg_transpose_w {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) :
    asepHamiltonian hL r ℓ α β γ δ =
      -(∑ k : Fin L, if hk : k.val + 1 < L then bondOp k hk (wBulkMat r ℓ)ᵀ else 0) -
        localOp ⟨0, by omega⟩ (wMinusMat α γ)ᵀ -
        localOp ⟨L - 1, by omega⟩ (wPlusMat β δ)ᵀ := by
  rw [asepHamiltonian_def, asepMatrix_eq_sum, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_sum, localOp_transpose, localOp_transpose]
  have hb : (∑ k : Fin L, (if hk : k.val + 1 < L then bondOp k hk (wBulkMat r ℓ) else 0)ᵀ) =
      ∑ k : Fin L, if hk : k.val + 1 < L then bondOp k hk (wBulkMat r ℓ)ᵀ else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val + 1 < L
    · simp [hk, bondOp_transpose]
    · simp [hk]
  rw [hb]
  abel

/-- Bulk local shift identity `\eref{hbulk}`: `\tilde{h}_{k, k+1} = -(w^b_{k,k+1})ᵀ +
(r - ℓ)(\hat{n}_{k+1} - \hat{n}_k)`. -/
theorem bondOp_hBulkMat_eq {L : ℕ} (k : Fin L) (hk : k.val + 1 < L) (r ℓ : ℝ) :
    bondOp k hk (hBulkMat r ℓ) =
      -(bondOp k hk (wBulkMat r ℓ))ᵀ +
        (r - ℓ) • (localOp ⟨k.val + 1, hk⟩ (numOp (R := ℝ)) - localOp k (numOp (R := ℝ))) := by
  ext η η'
  rw [localOp_eq_bondOp_right k hk, localOp_eq_bondOp_left k hk]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul, bondOp_apply, hBulkMat_apply, wBulkMat_apply, numOp_apply]
  by_cases h : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η j = η' j
  · have h' : ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η' j = η j :=
      fun j hj1 hj2 ↦ (h j hj1 hj2).symm
    simp only [ite_eq_left h, ite_eq_left h']
    cases η k <;> cases η ⟨k.val + 1, hk⟩ <;> cases η' k <;> cases η' ⟨k.val + 1, hk⟩ <;>
      simp
  · have h' : ¬ ∀ j : Fin L, j ≠ k → j ≠ ⟨k.val + 1, hk⟩ → η' j = η j :=
      fun h0 ↦ h fun j hj1 hj2 ↦ (h0 j hj1 hj2).symm
    simp only [ite_eq_right h, ite_eq_right h']
    simp

/-- Left boundary shift identity `\eref{hbm}`: `\tilde{h}^- = -(w^-)ᵀ + (r - ℓ)\hat{n}`. -/
theorem hMinusMat_eq_neg_transpose_add (r ℓ α γ : ℝ) :
    hMinusMat r ℓ α γ = -(wMinusMat α γ)ᵀ + (r - ℓ) • numOp := by
  ext a b; cases a <;> cases b <;> simp; ring

/-- Repaired right boundary shift identity `\eref{hbp}`: `\tilde{h}^+ = -(w^+)ᵀ - (r - ℓ)\hat{n}`
(correcting the `+ (r - ℓ)\hat{n}_{L_+}` sign typo on line 836). -/
theorem hPlusMat_eq_neg_transpose_sub (r ℓ β δ : ℝ) :
    hPlusMat r ℓ β δ = -(wPlusMat β δ)ᵀ - (r - ℓ) • numOp := by
  ext a b; cases a <;> cases b <;> simp

/-- Case-1 counterexample (`main.tex:836`): the literal `+ (r - ℓ)\hat{n}_{L_+}` expression does not
equal `hPlusMat` whenever `r ≠ ℓ`. -/
theorem erratum_hbp_sign_counterexample :
    ∃ r ℓ β δ : ℝ, 0 < r ∧ 0 < ℓ ∧ r ≠ ℓ ∧ 0 < β ∧ 0 < δ ∧
      -(wPlusMat β δ)ᵀ + (r - ℓ) • numOp ≠ hPlusMat r ℓ β δ := by
  refine ⟨4, 1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun h ↦ ?_⟩
  have h11 := congr_fun (congr_fun h true) true
  norm_num [wPlusMat_apply, numOp_apply, hPlusMat_apply] at h11

/-- Telescoping Hamiltonian decomposition `\eref{generator}`–`\eref{Hbulk}`:
`H = ∑_{k=0}^{L-2} \tilde{h}_{k,k+1} + \tilde{h}^-_0 + \tilde{h}^+_{L-1}`. -/
theorem asepHamiltonian_eq_sum_hBulk_hEdge {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) :
    asepHamiltonian hL r ℓ α β γ δ =
      (∑ k : Fin L, if hk : k.val + 1 < L then bondOp k hk (hBulkMat r ℓ) else 0) +
        localOp ⟨0, by omega⟩ (hMinusMat r ℓ α γ) +
        localOp ⟨L - 1, by omega⟩ (hPlusMat r ℓ β δ) := by
  have hb : (∑ k : Fin L, if hk : k.val + 1 < L then bondOp k hk (hBulkMat r ℓ) else 0) =
      -(∑ k : Fin L, if hk : k.val + 1 < L then bondOp k hk (wBulkMat r ℓ)ᵀ else 0) +
        (r - ℓ) • (localOp ⟨L - 1, by omega⟩ (numOp (R := ℝ)) -
          localOp ⟨0, by omega⟩ (numOp (R := ℝ))) := by
    have heach : ∀ k : Fin L,
        (if hk : k.val + 1 < L then bondOp k hk (hBulkMat r ℓ) else 0) =
          -(if hk : k.val + 1 < L then bondOp k hk (wBulkMat r ℓ)ᵀ else 0) +
            (if hk : k.val + 1 < L then
              (r - ℓ) • (localOp ⟨k.val + 1, hk⟩ (numOp (R := ℝ)) - localOp k (numOp (R := ℝ)))
            else 0) := fun k ↦ by
      by_cases hk : k.val + 1 < L
      · simp only [hk, dite_true, bondOp_hBulkMat_eq, bondOp_transpose]
      · simp [hk]
    simp_rw [heach, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    congr 1
    let g : ℕ → Matrix (SpinConfig L) (SpinConfig L) ℝ := fun n ↦
      if hn : n < L then (r - ℓ) • localOp ⟨n, hn⟩ numOp else 0
    have htele :
        (∑ k : Fin L, if hk : k.val + 1 < L then
            (r - ℓ) • (localOp ⟨k.val + 1, hk⟩ (numOp (R := ℝ)) - localOp k (numOp (R := ℝ)))
          else 0) =
          ∑ n ∈ Finset.range (L - 1), (g (n + 1) - g n) := by
      let f : ℕ → Matrix (SpinConfig L) (SpinConfig L) ℝ := fun n ↦
        if hn1 : n + 1 < L then
          (r - ℓ) • (localOp ⟨n + 1, hn1⟩ (numOp (R := ℝ)) -
            localOp ⟨n, Nat.lt_of_succ_lt hn1⟩ (numOp (R := ℝ)))
        else 0
      have hf :
          (∑ k : Fin L, if hk : k.val + 1 < L then
              (r - ℓ) • (localOp ⟨k.val + 1, hk⟩ (numOp (R := ℝ)) - localOp k (numOp (R := ℝ)))
            else 0) = ∑ k : Fin L, f k.val := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k.val + 1 < L
        · simp [f, hk]
        · simp [f, hk]
      rw [hf, Fin.sum_univ_eq_sum_range]
      have hrange : ∑ n ∈ Finset.range L, f n = ∑ n ∈ Finset.range ((L - 1) + 1), f n := by
        congr 2; omega
      have hlast : f (L - 1) = 0 := by
        dsimp only [f]
        rw [dite_eq_right (by omega)]
      rw [hrange, Finset.sum_range_succ, hlast, add_zero]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : n + 1 < L := by rw [Finset.mem_range] at hn; omega
      have hn0 : n < L := by omega
      simp only [f, g, hn1, hn0, dite_true, smul_sub]
    rw [htele, Finset.sum_range_sub g (L - 1)]
    have h0 : 0 < L := by omega
    have hLm : L - 1 < L := by omega
    simp [g, h0, hLm, smul_sub]
  rw [hb, asepHamiltonian_eq_neg_transpose_w]
  simp only [hMinusMat_eq_neg_transpose_add, hPlusMat_eq_neg_transpose_sub,
    localOp_add, localOp_sub, localOp_neg, localOp_smul, smul_sub]
  abel

end HamiltonianDecomposition

/-! ### 3. Particle currents and discrete continuity equations -/

section ParticleCurrents

/-- Instantaneous bulk current `j_k(η)` across bond `(k, k+1)` (`\eref{instcurrbulk}`). -/
def instCurrBulk (r ℓ : ℝ) {L : ℕ} (k : Fin L) (hk : k.val + 1 < L) (η : SpinConfig L) : ℝ :=
  r * occInd (η k) * vacInd (η ⟨k.val + 1, hk⟩) -
    ℓ * vacInd (η k) * occInd (η ⟨k.val + 1, hk⟩)

/-- Definitional expansion of `Papers.arxiv_2211_02844.instCurrBulk`. -/
lemma instCurrBulk_def (r ℓ : ℝ) {L : ℕ} (k : Fin L) (hk : k.val + 1 < L) (η : SpinConfig L) :
    instCurrBulk r ℓ k hk η =
      r * occInd (η k) * vacInd (η ⟨k.val + 1, hk⟩) -
        ℓ * vacInd (η k) * occInd (η ⟨k.val + 1, hk⟩) := rfl

/-- Left boundary instantaneous current `j^-(η)` (`867`). -/
def leftCurr (α γ : ℝ) {L : ℕ} (hL : 0 < L) (η : SpinConfig L) : ℝ :=
  α * vacInd (η ⟨0, hL⟩) - γ * occInd (η ⟨0, hL⟩)

/-- Definitional expansion of `Papers.arxiv_2211_02844.leftCurr`. -/
lemma leftCurr_def (α γ : ℝ) {L : ℕ} (hL : 0 < L) (η : SpinConfig L) :
    leftCurr α γ hL η = α * vacInd (η ⟨0, hL⟩) - γ * occInd (η ⟨0, hL⟩) := rfl

/-- Repaired right boundary instantaneous current `j^+(η)` (fixing `\eta_{L_-}` to `\eta_{L_+}`
in line 868). -/
def rightCurr (β δ : ℝ) {L : ℕ} (hL : 0 < L) (η : SpinConfig L) : ℝ :=
  β * occInd (η ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩) -
    δ * vacInd (η ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩)

/-- Definitional expansion of `Papers.arxiv_2211_02844.rightCurr`. -/
lemma rightCurr_def (β δ : ℝ) {L : ℕ} (hL : 0 < L) (η : SpinConfig L) :
    rightCurr β δ hL η =
      β * occInd (η ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩) -
        δ * vacInd (η ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩) := rfl

/-- Discrete continuity at the left boundary: `ℒ η_{L_-} = j^- - j_{L_-}` (`862`). -/
theorem asepGenerator_occInd_left {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) (η : SpinConfig L) :
    asepGenerator hL r ℓ α β γ δ (fun ζ ↦ occInd (ζ ⟨0, by omega⟩)) η =
      leftCurr α γ (by omega) η - instCurrBulk r ℓ ⟨0, by omega⟩ (by dsimp; omega) η := by
  rw [asepGenerator_apply]
  have hsum : (∑ k : Fin L, if hk : k.val + 1 < L then
        asepBulkRate r ℓ η k hk *
          (occInd (etaSwap k hk η ⟨0, by omega⟩) - occInd (η ⟨0, by omega⟩)) else 0) =
      -instCurrBulk r ℓ ⟨0, by omega⟩ (by dsimp; omega) η := by
    refine (Finset.sum_eq_single ⟨0, by omega⟩ ?_ (by simp)).trans ?_
    · intro k _ hk0
      by_cases hk : k.val + 1 < L
      · have hne1 : (⟨0, by omega⟩ : Fin L) ≠ k := Ne.symm hk0
        have hne2 : (⟨0, by omega⟩ : Fin L) ≠ ⟨k.val + 1, hk⟩ :=
          Fin.ext_iff.ne.mpr (by dsimp; omega)
        simp [hk, etaSwap_apply_ne hk hne1 hne2]
      · simp [hk]
    · rw [dite_eq_left (by dsimp; omega), asepBulkRate_def, instCurrBulk, etaSwap_apply_left]
      cases η ⟨0, by omega⟩ <;> cases η ⟨1, by omega⟩ <;>
        simp [occInd_true, occInd_false, vacInd_true, vacInd_false]
  have hneL : (⟨0, by omega⟩ : Fin L) ≠ ⟨L - 1, by omega⟩ :=
    Fin.ext_iff.ne.mpr (by dsimp; omega)
  rw [hsum, etaFlip_apply_self, etaFlip_apply_ne hneL, sub_self, mul_zero, add_zero]
  rw [asepLeftRate_def, leftCurr]
  cases η ⟨0, by omega⟩ <;>
    simp [occInd_true, occInd_false, vacInd_true, vacInd_false] <;> ring

/-- Discrete continuity in the bulk: `ℒ η_k = j_{k-1} - j_k` (`852`). -/
theorem asepGenerator_occInd_bulk {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ)
    {k : Fin L} (hk0 : 0 < k.val) (hk : k.val + 1 < L) (η : SpinConfig L) :
    asepGenerator hL r ℓ α β γ δ (fun ζ ↦ occInd (ζ k)) η =
      instCurrBulk r ℓ ⟨k.val - 1, by omega⟩ (by dsimp; omega) η -
        instCurrBulk r ℓ k hk η := by
  rw [asepGenerator_apply]
  have h0k : k ≠ ⟨0, by omega⟩ := Fin.ext_iff.ne.mpr (by dsimp; omega)
  have hLk : k ≠ ⟨L - 1, by omega⟩ := Fin.ext_iff.ne.mpr (by dsimp; omega)
  rw [etaFlip_apply_ne h0k, etaFlip_apply_ne hLk, sub_self, mul_zero, add_zero]
  let km : Fin L := ⟨k.val - 1, by omega⟩
  have hkm : km.val + 1 < L := by simp [km]; omega
  have hkm_ne : km ≠ k := Fin.ext_iff.ne.mpr (by dsimp [km]; omega)
  have hkm_succ : (⟨km.val + 1, hkm⟩ : Fin L) = k := Fin.ext (by simp [km]; omega)
  have hpair : (∑ j : Fin L, if hj : j.val + 1 < L then
        asepBulkRate r ℓ η j hj *
          (occInd (etaSwap j hj η k) - occInd (η k)) else 0) =
      asepBulkRate r ℓ η km hkm * (occInd (etaSwap km hkm η k) - occInd (η k)) +
        asepBulkRate r ℓ η k hk * (occInd (etaSwap k hk η k) - occInd (η k)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkm_ne, Finset.mem_univ km⟩),
      dite_eq_left hk, dite_eq_left hkm]
    have hrest : ∑ j ∈ (Finset.univ.erase k).erase km,
        (if hj : j.val + 1 < L then
          asepBulkRate r ℓ η j hj * (occInd (etaSwap j hj η k) - occInd (η k)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ km := (Finset.mem_erase.mp hj).1
      have hj2 : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      by_cases hj' : j.val + 1 < L
      · have hkj1 : k ≠ j := hj2.symm
        have hkj2 : k ≠ ⟨j.val + 1, hj'⟩ := fun he ↦ hj1 (Fin.ext (by
          have hval := congr_arg Fin.val he; dsimp at hval; dsimp [km]; omega))
        simp [hj', etaSwap_apply_ne hj' hkj1 hkj2]
      · simp [hj']
    rw [hrest, add_zero, add_comm]
  have hs1 : etaSwap km hkm η k = η km := by rw [← hkm_succ, etaSwap_apply_right]
  rw [hpair, hs1, etaSwap_apply_left, asepBulkRate_def, asepBulkRate_def]
  have hηk : η ⟨km.val + 1, hkm⟩ = η k := congrArg η hkm_succ
  have t1 : (r * occInd (η km) * vacInd (η ⟨km.val + 1, hkm⟩) +
      ℓ * vacInd (η km) * occInd (η ⟨km.val + 1, hkm⟩)) *
      (occInd (η km) - occInd (η k)) =
      instCurrBulk r ℓ km hkm η := by
    rw [instCurrBulk, hηk]
    cases η km <;> cases η k <;>
      simp [occInd_true, occInd_false, vacInd_true, vacInd_false]
  have t2 : (r * occInd (η k) * vacInd (η ⟨k.val + 1, hk⟩) +
      ℓ * vacInd (η k) * occInd (η ⟨k.val + 1, hk⟩)) *
      (occInd (η ⟨k.val + 1, hk⟩) - occInd (η k)) =
      -instCurrBulk r ℓ k hk η := by
    rw [instCurrBulk]
    cases η k <;> cases η ⟨k.val + 1, hk⟩ <;>
      simp [occInd_true, occInd_false, vacInd_true, vacInd_false]
  have t1_eq : instCurrBulk r ℓ km hkm η =
      instCurrBulk r ℓ ⟨k.val - 1, by omega⟩ (by dsimp; omega) η := rfl
  rw [t1, t2, t1_eq]
  linarith

/-- Discrete continuity at the right boundary: `ℒ η_{L_+} = j_{L_+-1} - j^+` (repaired `868`). -/
theorem asepGenerator_occInd_right {L : ℕ} (hL : 2 ≤ L) (r ℓ α β γ δ : ℝ) (η : SpinConfig L) :
    asepGenerator hL r ℓ α β γ δ (fun ζ ↦ occInd (ζ ⟨L - 1, by omega⟩)) η =
      instCurrBulk r ℓ ⟨L - 2, by omega⟩ (by dsimp; omega) η - rightCurr β δ (by omega) η := by
  rw [asepGenerator_apply]
  have h0L : (⟨L - 1, by omega⟩ : Fin L) ≠ ⟨0, by omega⟩ :=
    Fin.ext_iff.ne.mpr (by dsimp; omega)
  rw [etaFlip_apply_ne h0L, etaFlip_apply_self, sub_self, mul_zero, add_zero]
  let kp : Fin L := ⟨L - 2, by omega⟩
  have hkp : kp.val + 1 < L := by simp [kp]; omega
  have hkp_succ : (⟨kp.val + 1, hkp⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext (by simp [kp]; omega)
  have hsum : (∑ k : Fin L, if hk : k.val + 1 < L then
        asepBulkRate r ℓ η k hk *
          (occInd (etaSwap k hk η ⟨L - 1, by omega⟩) - occInd (η ⟨L - 1, by omega⟩)) else 0) =
      instCurrBulk r ℓ kp hkp η := by
    refine (Finset.sum_eq_single kp ?_ (by simp)).trans ?_
    · intro k _ hkkp
      by_cases hk : k.val + 1 < L
      · have hne1 : (⟨L - 1, by omega⟩ : Fin L) ≠ k :=
          Fin.ext_iff.ne.mpr (by dsimp; omega)
        have hne2 : (⟨L - 1, by omega⟩ : Fin L) ≠ ⟨k.val + 1, hk⟩ := fun he ↦ hkkp (Fin.ext (by
          have hval := congr_arg Fin.val he; dsimp at hval; dsimp [kp]; omega))
        simp [hk, etaSwap_apply_ne hk hne1 hne2]
      · simp [hk]
    · rw [dite_eq_left hkp, ← hkp_succ, etaSwap_apply_right, asepBulkRate_def, instCurrBulk]
      cases η kp <;> cases η ⟨kp.val + 1, hkp⟩ <;>
        simp [occInd_true, occInd_false, vacInd_true, vacInd_false]
  have hkp_eq : instCurrBulk r ℓ kp hkp η =
      instCurrBulk r ℓ ⟨L - 2, by omega⟩ (by dsimp; omega) η := rfl
  rw [hsum, hkp_eq, asepRightRate_def, rightCurr]
  cases η ⟨L - 1, by omega⟩
  · simp [occInd_true, occInd_false, vacInd_false]
  · simp [occInd_true, occInd_false, vacInd_true]; ring

private lemma expectation_asepGenerator_eq_zero {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    {π : SpinConfig L → ℝ} (hπ : π ᵥ* asepMatrix hL r ℓ α β γ δ = 0)
    (f : SpinConfig L → ℝ) :
    ∑ η : SpinConfig L, π η * asepGenerator hL r ℓ α β γ δ f η = 0 := by
  have heq : asepGenerator hL r ℓ α β γ δ f = asepMatrix hL r ℓ α β γ δ *ᵥ f := by
    rw [asepGenerator_def, asepMatrix_def, jumpRateMatrix_mulVec]
  calc
    ∑ η : SpinConfig L, π η * asepGenerator hL r ℓ α β γ δ f η
        = π ⬝ᵥ (asepMatrix hL r ℓ α β γ δ *ᵥ f) := by rw [← heq]; rfl
    _ = (π ᵥ* asepMatrix hL r ℓ α β γ δ) ⬝ᵥ f :=
        Matrix.dotProduct_mulVec π (asepMatrix hL r ℓ α β γ δ) f
    _ = 0 := by rw [hπ, zero_dotProduct]

/-- Stationary current identity `\eref{jstat}`: for any stationary weight `π` (`π ᵥ* W = 0`),
all bond currents and boundary currents have identical expectation `⟨j^-⟩ = ⟨j_k⟩ = ⟨j^+⟩`. -/
theorem stationary_current_eq {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    {π : SpinConfig L → ℝ} (hπ : π ᵥ* asepMatrix hL r ℓ α β γ δ = 0)
    (k : Fin L) (hk : k.val + 1 < L) :
    (∑ η : SpinConfig L, π η * instCurrBulk r ℓ k hk η =
        ∑ η : SpinConfig L, π η * leftCurr α γ (by omega) η) ∧
      (∑ η : SpinConfig L, π η * rightCurr β δ (by omega) η =
        ∑ η : SpinConfig L, π η * leftCurr α γ (by omega) η) := by
  have hind : ∀ n : ℕ, ∀ hn : n + 1 < L,
      ∑ η : SpinConfig L, π η * instCurrBulk r ℓ ⟨n, by omega⟩ hn η =
        ∑ η : SpinConfig L, π η * leftCurr α γ (by omega) η := by
    intro n
    induction n with
    | zero =>
        intro hn
        have h0 := expectation_asepGenerator_eq_zero hL hπ (fun ζ ↦ occInd (ζ ⟨0, by omega⟩))
        have hpt : ∑ η : SpinConfig L,
              π η * (leftCurr α γ (by omega) η -
                instCurrBulk r ℓ ⟨0, by omega⟩ (by dsimp; omega) η) = 0 := by
          simpa only [asepGenerator_occInd_left] using h0
        simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hpt
        exact hpt.symm
    | succ m ih =>
        intro hn
        have hm1 : 0 < m + 1 := Nat.succ_pos m
        have hstep := expectation_asepGenerator_eq_zero hL hπ
          (fun ζ ↦ occInd (ζ ⟨m + 1, by omega⟩))
        have hpt : ∑ η : SpinConfig L,
              π η * (instCurrBulk r ℓ ⟨m, by omega⟩ (by dsimp; omega) η -
                instCurrBulk r ℓ ⟨m + 1, by omega⟩ hn η) = 0 := by
          simpa only [asepGenerator_occInd_bulk hL r ℓ α β γ δ (k := ⟨m + 1, by omega⟩) hm1 hn,
            Nat.add_sub_cancel] using hstep
        simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hpt
        exact hpt.symm.trans (ih (by omega))
  refine ⟨hind k.val hk, ?_⟩
  have hR := expectation_asepGenerator_eq_zero hL hπ (fun ζ ↦ occInd (ζ ⟨L - 1, by omega⟩))
  have hpt : ∑ η : SpinConfig L,
        π η * (instCurrBulk r ℓ ⟨L - 2, by omega⟩ (by dsimp; omega) η -
          rightCurr β δ (by omega) η) = 0 := by
    simpa only [asepGenerator_occInd_right] using hR
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hpt
  exact hpt.symm.trans (hind (L - 2) (by omega))

/-- Case-1 counterexample (`main.tex:868`): the literal `η_{L_-}` right-boundary current violates
the discrete continuity equation `\mathcal{L} \eta_{L_+} = j_{L_+-1} - j^+`. -/
theorem erratum_rightCurr_typo_counterexample :
    ∃ (η : SpinConfig 2),
      asepGenerator (by omega : 2 ≤ 2) 4 1 2 2 2 2
        (fun ζ ↦ occInd (ζ ⟨1, by omega⟩)) η ≠
        instCurrBulk 4 1 ⟨0, by omega⟩ (by dsimp; omega) η -
          (2 * occInd (η ⟨1, by omega⟩) - 2 * vacInd (η ⟨0, by omega⟩)) := by
  refine ⟨fun i ↦ if i.val = 0 then true else false, ?_⟩
  rw [asepGenerator_occInd_right, rightCurr]
  norm_num [instCurrBulk, occInd_true, occInd_false, vacInd_true, vacInd_false]

end ParticleCurrents

end Papers.arxiv_2211_02844
