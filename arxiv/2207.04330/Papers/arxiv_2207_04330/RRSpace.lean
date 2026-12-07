module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Sharayu Moharir, Gauri
   Joshi, "Multi-Model Federated Learning with Provable Guarantees", arXiv:2207.04330 (v6),
   https://arxiv.org/abs/2207.04330. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04330.RandSpace

import PaperLib.Probability.StochasticApproximation.BatchSampling
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# MFA-RR Frame Probability Space and Weight Trajectory

Single-frame outcome type `RRFrameOutcome`, frame product space `rrTrajMeasure`, sub-round and
frame-start weight processes (`mfaRRSubroundSeq`, `mfaRRFrameSeq`, `mfaRRWeight`), and frame-level
Fubini factorization for Bhuyan, Moharir, and Joshi (`arXiv:2207.04330v6`, Section 3 and
Appendix A.3).

## Main declarations

* `Papers.arxiv_2207_04330.RRFrameOutcome`, `Papers.arxiv_2207_04330.rrFrameMeasure`,
  `Papers.arxiv_2207_04330.frameBatchSizes`, `Papers.arxiv_2207_04330.RRTraj`,
  `Papers.arxiv_2207_04330.rrTrajMeasure`:
  single-frame and infinite-horizon product probability space for MFA-RR (`alg3`).
* `Papers.arxiv_2207_04330.mfaRRSubroundSeq`,
  `Papers.arxiv_2207_04330.mfaRRSubroundSeq_succ_eq`,
  `Papers.arxiv_2207_04330.mfaRRFrameSeq`, `Papers.arxiv_2207_04330.mfaRRWeight`,
  `Papers.arxiv_2207_04330.mfaRRWeight_frame_start`:
  sub-round, frame-boundary, and 1-based global weight trajectories (`eqn18`–`eqn19`).
* `Papers.arxiv_2207_04330.integral_rrTrajMeasure_frame`:
  prefix-vs-next-frame Fubini factorization under `rrTrajMeasure`.

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v6`), Section 3 (`alg3`) and Appendix (`eqn17`–`eqn19`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2207_04330

/-! ### MFA-RR frame space and round-robin evolution -/

section MFARRSpace

/-- Single-frame stochastic outcome for MFA-RR (`M` rounds per frame, client partition fixed
at start of frame, round `i : Fin M` using mini-batch size `sFrame i`). -/
@[ext]
structure RRFrameOutcome (M K calN E : ℕ) (sFrame : Fin M → ℕ) where
  /-- Client partition permutation drawn once at the start of the frame. -/
  perm : Equiv.Perm (Fin (M * K))
  /-- Mini-batches of size `sFrame i` for each round `i : Fin M` in the frame. -/
  batches : (i : Fin M) → Fin (M * K) → Fin E → MiniBatch calN (sFrame i)

/-- Discrete `MeasurableSpace` instance on `RRFrameOutcome`. -/
scoped instance instMeasurableSpaceRRFrameOutcome (M K calN E : ℕ) (sFrame : Fin M → ℕ) :
    MeasurableSpace (RRFrameOutcome M K calN E sFrame) := ⊤

/-- Discrete `MeasurableSingletonClass` instance on `RRFrameOutcome`. -/
scoped instance instMeasurableSingletonClassRRFrameOutcome (M K calN E : ℕ)
    (sFrame : Fin M → ℕ) : MeasurableSingletonClass (RRFrameOutcome M K calN E sFrame) :=
  ⟨fun _ ↦ trivial⟩

/-- Equivalence decomposing `RRFrameOutcome` into permutation and frame mini-batches. -/
def rrFrameOutcomeEquiv (M K calN E : ℕ) (sFrame : Fin M → ℕ) :
    RRFrameOutcome M K calN E sFrame ≃
      Equiv.Perm (Fin (M * K)) ×
        ((i : Fin M) → Fin (M * K) → Fin E → MiniBatch calN (sFrame i)) where
  toFun o := ⟨o.perm, o.batches⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `RRFrameOutcome`. -/
scoped instance instFintypeRRFrameOutcome (M K calN E : ℕ) (sFrame : Fin M → ℕ) :
    Fintype (RRFrameOutcome M K calN E sFrame) :=
  Fintype.ofEquiv _ (rrFrameOutcomeEquiv M K calN E sFrame).symm

/-- Nonemptiness of `RRFrameOutcome` when all batch sizes in the frame are at most `calN`. -/
theorem nonempty_rrFrameOutcome {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (hs : ∀ i : Fin M, sFrame i ≤ calN) :
    Nonempty (RRFrameOutcome M K calN E sFrame) := by
  have hB : ∀ i : Fin M, MiniBatch calN (sFrame i) := fun i ↦
    let hne : ((Finset.univ : Finset (Fin calN)).powersetCard (sFrame i)).Nonempty :=
      Finset.powersetCard_nonempty.mpr
        (by simpa [Finset.card_univ, Fintype.card_fin] using hs i)
    ⟨Classical.choose hne, Classical.choose_spec hne⟩
  exact ⟨⟨Equiv.refl _, fun i _ _ ↦ hB i⟩⟩

/-- Uniform probability measure on a single MFA-RR frame outcome. -/
def rrFrameMeasure (M K calN E : ℕ) (sFrame : Fin M → ℕ) :
    Measure (RRFrameOutcome M K calN E sFrame) :=
  uniformOn Set.univ

/-- Definitional expansion of `rrFrameMeasure`. -/
theorem rrFrameMeasure_def (M K calN E : ℕ) (sFrame : Fin M → ℕ) :
    rrFrameMeasure M K calN E sFrame = uniformOn Set.univ := by
  rfl

/-- `rrFrameMeasure` is a probability measure when `∀ i, sFrame i ≤ calN`. -/
theorem isProbabilityMeasure_rrFrameMeasure {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (hs : ∀ i : Fin M, sFrame i ≤ calN) :
    IsProbabilityMeasure (rrFrameMeasure M K calN E sFrame) := by
  have : Nonempty (RRFrameOutcome M K calN E sFrame) := nonempty_rrFrameOutcome hs
  rw [rrFrameMeasure_def, ← Finset.coe_univ]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn_finset Finset.univ_nonempty

/-- Frame-wise batch sizes extracted from 1-based round schedule `sRound : ℕ → ℕ`. -/
def frameBatchSizes (M : ℕ) (sRound : ℕ → ℕ) (l : ℕ) (i : Fin M) : ℕ :=
  sRound (l * M + i.1 + 1)

/-- Definitional expansion of `frameBatchSizes`. -/
theorem frameBatchSizes_def (M : ℕ) (sRound : ℕ → ℕ) (l : ℕ) (i : Fin M) :
    frameBatchSizes M sRound l i = sRound (l * M + i.1 + 1) := by
  rfl

/-- Infinite-horizon outcome space for MFA-RR (`l : ℕ` frames). -/
abbrev RRTraj (M K calN E : ℕ) (sRound : ℕ → ℕ) : Type :=
  Π l : ℕ, RRFrameOutcome M K calN E (frameBatchSizes M sRound l)

/-- Product probability measure over all MFA-RR frames. -/
def rrTrajMeasure (M K calN E : ℕ) (sRound : ℕ → ℕ) : Measure (RRTraj M K calN E sRound) :=
  Measure.infinitePi (fun l ↦ rrFrameMeasure M K calN E (frameBatchSizes M sRound l))

/-- Definitional expansion of `rrTrajMeasure`. -/
theorem rrTrajMeasure_def (M K calN E : ℕ) (sRound : ℕ → ℕ) :
    rrTrajMeasure M K calN E sRound =
      Measure.infinitePi (fun l ↦ rrFrameMeasure M K calN E (frameBatchSizes M sRound l)) := by
  rfl

/-- `rrTrajMeasure` is a probability measure when `∀ t, sRound t ≤ calN`. -/
theorem isProbabilityMeasure_rrTrajMeasure {M K calN E : ℕ} {sRound : ℕ → ℕ}
    (hs : ∀ t : ℕ, sRound t ≤ calN) :
    IsProbabilityMeasure (rrTrajMeasure M K calN E sRound) := by
  have : ∀ l : ℕ, IsProbabilityMeasure
      (rrFrameMeasure M K calN E (frameBatchSizes M sRound l)) :=
    fun l ↦ isProbabilityMeasure_rrFrameMeasure fun i ↦ hs (l * M + i.1 + 1)
  rw [rrTrajMeasure]
  exact inferInstance

/-- Sub-round evolution `\bar w_{i}^l` (`i = 0..M`) within a single MFA-RR frame (`eqn18`).
Round `i < M` updates `prev` by subtracting `(M * K)⁻¹ • ∑ k ∈ mfaRRSubset f.perm i m,
(prev - u_{k, E})`. -/
def mfaRRSubroundSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H) :
    ℕ → Fin M → H
  | 0 => wInit
  | i + 1 => fun m ↦
      if hi : i < M then
        let prev := mfaRRSubroundSeq gradSample αVal f wInit i m
        prev - ((M * K : ℝ)⁻¹ • ∑ k ∈ mfaRRSubset f.perm ⟨i, hi⟩ m,
          (prev - localSDGIter gradSample m k αVal
            (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k p).1)) prev E))
      else
        mfaRRSubroundSeq gradSample αVal f wInit i m

/-- Initial value of `mfaRRSubroundSeq` at `i = 0`. -/
@[simp]
theorem mfaRRSubroundSeq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H) :
    mfaRRSubroundSeq gradSample αVal f wInit 0 = wInit := by
  rfl

/-- One-step definition of `mfaRRSubroundSeq` when `i < M`. -/
theorem mfaRRSubroundSeq_succ_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H)
    {i : ℕ} (hi : i < M) (m : Fin M) :
    mfaRRSubroundSeq gradSample αVal f wInit (i + 1) m =
      let prev := mfaRRSubroundSeq gradSample αVal f wInit i m
      prev - ((M * K : ℝ)⁻¹ • ∑ k ∈ mfaRRSubset f.perm ⟨i, hi⟩ m,
        (prev - localSDGIter gradSample m k αVal
          (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k p).1)) prev E)) := by
  simp [mfaRRSubroundSeq, hi]

/-- Stabilization of `mfaRRSubroundSeq` for `¬ i < M`. -/
@[simp]
theorem mfaRRSubroundSeq_succ_of_not_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H)
    {i : ℕ} (hi : ¬ i < M) :
    mfaRRSubroundSeq gradSample αVal f wInit (i + 1) =
      mfaRRSubroundSeq gradSample αVal f wInit i := by
  funext m
  simp [mfaRRSubroundSeq, hi]

/-- Equivalent `eqn18` update formula for `mfaRRSubroundSeq` at `i < M`:
`\bar w_{i+1}^l = \bar w_i^l - N⁻¹ ∑_{k ∈ S_i} α_l ∑_{p < E} ∇F_k(u_{k,p}, ξ_{k,p})`. -/
theorem mfaRRSubroundSeq_succ_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H)
    {i : ℕ} (hi : i < M) (m : Fin M) :
    mfaRRSubroundSeq gradSample αVal f wInit (i + 1) m =
      mfaRRSubroundSeq gradSample αVal f wInit i m -
        ((M * K : ℝ)⁻¹ • ∑ k ∈ mfaRRSubset f.perm ⟨i, hi⟩ m,
          αVal • ∑ q ∈ Finset.range E,
            miniBatchGrad gradSample m k
              (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k p).1) q)
              (localSDGIter gradSample m k αVal
                (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k p).1))
                (mfaRRSubroundSeq gradSample αVal f wInit i m) q)) := by
  simp only [mfaRRSubroundSeq, hi, ↓reduceDIte]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub := localSDGIter_sub_init gradSample m k αVal
    (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k p).1))
    (mfaRRSubroundSeq gradSample αVal f wInit i m) E
  rw [← neg_sub, hsub, neg_neg]

/-- Frame-prefix sequence of MFA-RR weights at frame boundary `l : ℕ` (depending only on
frames `0, ..., l - 1`). -/
def mfaRRFramePrefixSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sRound : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (α : ℕ → ℝ) (w₀ : Fin M → H) :
    (l : ℕ) → (Π j : Fin l, RRFrameOutcome M K calN E (frameBatchSizes M sRound j.1)) →
      Fin M → H
  | 0, _ => w₀
  | l + 1, pref =>
      let prev := mfaRRFramePrefixSeq gradSample α w₀ l (fun j ↦ pref j.castSucc)
      mfaRRSubroundSeq gradSample (α (l + 1)) (pref (Fin.last l)) prev M

/-- Frame-start MFA-RR global weights `l ↦ \bar w_1^{l+1}` (0-based `l : ℕ`). -/
def mfaRRFrameSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sRound : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (α : ℕ → ℝ) (w₀ : Fin M → H) (l : ℕ) (ω : RRTraj M K calN E sRound) : Fin M → H :=
  mfaRRFramePrefixSeq gradSample α w₀ l (fun j ↦ ω j.1)

/-- Definitional expansion of `mfaRRFrameSeq`. -/
theorem mfaRRFrameSeq_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sRound : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (α : ℕ → ℝ) (w₀ : Fin M → H) (l : ℕ) (ω : RRTraj M K calN E sRound) :
    mfaRRFrameSeq gradSample α w₀ l ω =
      mfaRRFramePrefixSeq gradSample α w₀ l (fun j ↦ ω j.1) := by
  rfl

/-- Frame-start evaluation at `l = 0`. -/
@[simp]
theorem mfaRRFrameSeq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sRound : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (α : ℕ → ℝ) (w₀ : Fin M → H) (ω : RRTraj M K calN E sRound) :
    mfaRRFrameSeq gradSample α w₀ 0 ω = w₀ := by
  rfl

/-- Frame-to-frame relation `mfaRRFrameSeq ... (l + 1) = mfaRRSubroundSeq ... M`. -/
@[simp]
theorem mfaRRFrameSeq_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sRound : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (α : ℕ → ℝ) (w₀ : Fin M → H) (l : ℕ) (ω : RRTraj M K calN E sRound) :
    mfaRRFrameSeq gradSample α w₀ (l + 1) ω =
      mfaRRSubroundSeq gradSample (α (l + 1)) (ω l)
        (mfaRRFrameSeq gradSample α w₀ l ω) M := by
  rfl

/-- MFA-RR global weight `\bar w_{MFA-RR, t}` at 1-based round `t ≥ 1` (with `t = 1` equal to
`w₀`). -/
def mfaRRWeight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sRound : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (α : ℕ → ℝ) (w₀ : Fin M → H) (t : ℕ) (ω : RRTraj M K calN E sRound) : Fin M → H :=
  mfaRRSubroundSeq gradSample (α ((t - 1) / M + 1)) (ω ((t - 1) / M))
    (mfaRRFrameSeq gradSample α w₀ ((t - 1) / M) ω) ((t - 1) % M)

/-- Definitional expansion of `mfaRRWeight`. -/
theorem mfaRRWeight_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sRound : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (α : ℕ → ℝ) (w₀ : Fin M → H) (t : ℕ) (ω : RRTraj M K calN E sRound) :
    mfaRRWeight gradSample α w₀ t ω =
      mfaRRSubroundSeq gradSample (α ((t - 1) / M + 1)) (ω ((t - 1) / M))
        (mfaRRFrameSeq gradSample α w₀ ((t - 1) / M) ω) ((t - 1) % M) := by
  rfl

/-- Evaluation of `mfaRRWeight` at `t = 1`. -/
@[simp]
theorem mfaRRWeight_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sRound : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (α : ℕ → ℝ) (w₀ : Fin M → H) (ω : RRTraj M K calN E sRound) :
    mfaRRWeight gradSample α w₀ 1 ω = w₀ := by
  simp [mfaRRWeight]

/-- Evaluation of `mfaRRWeight` at the start of frame `l` (`t = l * M + 1`). -/
theorem mfaRRWeight_frame_start {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} (hM : 1 ≤ M) {sRound : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (α : ℕ → ℝ) (w₀ : Fin M → H) (l : ℕ) (ω : RRTraj M K calN E sRound) :
    mfaRRWeight gradSample α w₀ (l * M + 1) ω = mfaRRFrameSeq gradSample α w₀ l ω := by
  have hMpos : 0 < M := hM
  simp [mfaRRWeight, Nat.mul_div_left l hMpos, Nat.mul_mod_left]

/-- Prefix-vs-next-frame Fubini factorization under `rrTrajMeasure`. -/
theorem integral_rrTrajMeasure_frame {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sRound : ℕ → ℕ} (hs : ∀ t : ℕ, sRound t ≤ calN)
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (α : ℕ → ℝ) (w₀ : Fin M → H) (l : ℕ)
    (f : (Fin M → H) → RRFrameOutcome M K calN E (frameBatchSizes M sRound l) → ℝ) :
    ∫ ω : RRTraj M K calN E sRound, f (mfaRRFrameSeq gradSample α w₀ l ω) (ω l)
        ∂rrTrajMeasure M K calN E sRound =
      ∫ ω : RRTraj M K calN E sRound,
        (∫ o : RRFrameOutcome M K calN E (frameBatchSizes M sRound l),
          f (mfaRRFrameSeq gradSample α w₀ l ω) o
          ∂rrFrameMeasure M K calN E (frameBatchSizes M sRound l))
        ∂rrTrajMeasure M K calN E sRound := by
  have : ∀ j : ℕ, IsProbabilityMeasure
      (rrFrameMeasure M K calN E (frameBatchSizes M sRound j)) :=
    fun j ↦ isProbabilityMeasure_rrFrameMeasure fun i ↦ hs (j * M + i.1 + 1)
  have : IsProbabilityMeasure (rrTrajMeasure M K calN E sRound) :=
    isProbabilityMeasure_rrTrajMeasure hs
  let μ := rrTrajMeasure M K calN E sRound
  let X : RRTraj M K calN E sRound →
      (Π j : Fin l, RRFrameOutcome M K calN E (frameBatchSizes M sRound j.1)) :=
    fun ω j ↦ ω j.1
  let Y : RRTraj M K calN E sRound →
      RRFrameOutcome M K calN E (frameBatchSizes M sRound l) := fun ω ↦ ω l
  let mPref : MeasurableSpace
      (Π j : Fin l, RRFrameOutcome M K calN E (frameBatchSizes M sRound j.1)) :=
    MeasurableSpace.pi
  have hX_meas : Measurable X := Measurable.of_eval fun j ↦ measurable_pi_apply j.1
  have hY_meas : Measurable Y := measurable_pi_apply l
  have hind : IndepFun X Y μ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun j ↦ rrFrameMeasure M K calN E (frameBatchSizes M sRound j))).indepFun_prefix
      (fun j ↦ measurable_pi_apply j) l
  have hmapXY : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable).mp hind
  have hmapY : μ.map Y = rrFrameMeasure M K calN E (frameBatchSizes M sRound l) :=
    Measure.infinitePi_map_eval
      (fun j ↦ rrFrameMeasure M K calN E (frameBatchSizes M sRound j)) l
  let g : (Π j : Fin l, RRFrameOutcome M K calN E (frameBatchSizes M sRound j.1)) ×
      RRFrameOutcome M K calN E (frameBatchSizes M sRound l) → ℝ :=
    fun p ↦ f (mfaRRFramePrefixSeq gradSample α w₀ l p.1) p.2
  have hg_meas : Measurable g := measurable_of_countable g
  have hXY_int : Integrable g (μ.map (fun ω ↦ (X ω, Y ω))) :=
    Integrable.of_finite (μ := μ.map (fun ω ↦ (X ω, Y ω))) (f := g)
  have hg_prod : Integrable g ((μ.map X).prod
      (rrFrameMeasure M K calN E (frameBatchSizes M sRound l))) := by
    simpa only [hmapXY, hmapY] using hXY_int
  have lhs_eq :
      ∫ ω, f (mfaRRFrameSeq gradSample α w₀ l ω) (ω l) ∂μ =
        ∫ p, g p ∂((μ.map X).prod
          (rrFrameMeasure M K calN E (frameBatchSizes M sRound l))) := by
    rw [← hmapY, ← hmapXY, integral_map (hX_meas.prodMk hY_meas).aemeasurable
      hg_meas.aestronglyMeasurable]
    rfl
  rw [lhs_eq, integral_prod _ hg_prod]
  have hf_meas : Measurable (fun x :
      Π j : Fin l, RRFrameOutcome M K calN E (frameBatchSizes M sRound j.1) ↦
      ∫ o, f (mfaRRFramePrefixSeq gradSample α w₀ l x) o
        ∂rrFrameMeasure M K calN E (frameBatchSizes M sRound l)) :=
    measurable_of_countable _
  rw [integral_map hX_meas.aemeasurable hf_meas.aestronglyMeasurable]
  rfl

end MFARRSpace

end Papers.arxiv_2207_04330
