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

public import Papers.arxiv_2207_04330.Partitions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.StochasticApproximation.BatchSampling
import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# MFA-Rand Probability Space, Weight Trajectory, and Non-Selection Probability

Mini-batch helpers (`MiniBatch`, `piSplitEquiv`), the `Measure.infinitePi` probability space for
MFA-Rand (`alg1`, `alg2`), round-level Fubini factorization, without-replacement sampling
expectation and variance bounds, and the `(1 - 1 / M) ^ M` non-selection Remark for Bhuyan,
Moharir, and Joshi (`arXiv:2207.04330v6`, Sections 2–3).

## Main declarations

* `Papers.arxiv_2207_04330.MiniBatch`,
  `Papers.arxiv_2207_04330.avg_miniBatchGrad_eq_clientGrad`,
  `Papers.arxiv_2207_04330.avg_norm_miniBatchGrad_sq_le`,
  `Papers.arxiv_2207_04330.piSplitEquiv`:
  mini-batch finite-type carrier, expectation/second-moment lemmas, and coordinate splitting.
* `Papers.arxiv_2207_04330.RandRoundOutcome`, `Papers.arxiv_2207_04330.randRoundMeasure`,
  `Papers.arxiv_2207_04330.RandTraj`, `Papers.arxiv_2207_04330.randTrajMeasure`:
  single-round and product probability space for MFA-Rand (`alg2`).
* `Papers.arxiv_2207_04330.mfaRandSeq`, `Papers.arxiv_2207_04330.mfaRandWeight`,
  `Papers.arxiv_2207_04330.integral_randTrajMeasure_step`:
  global model iterates under MFA-Rand and prefix-vs-round Fubini factorization.
* `Papers.arxiv_2207_04330.mfaRand_unmatched_prob`:
  probability `(1 - 1 / M) ^ M` that a client-model pair is unmatched over `M` consecutive
  MFA-Rand rounds (`samplepaper.tex:328`).

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v6`), Sections 2–3 (`alg1`, `alg2`, Remark line 328).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2207_04330

/-! ### Mini-batch outcomes and batch coordinate factorization -/

section BatchHelpers

/-- Subtype of `sVal`-element mini-batches from `Fin calN`. -/
abbrev MiniBatch (calN sVal : ℕ) : Type :=
  { B : Finset (Fin calN) // B ∈ (Finset.univ : Finset (Fin calN)).powersetCard sVal }

/-- Averaging `miniBatchGrad gradSample m k B.1 w` over `B : MiniBatch calN sVal` equals
`clientGrad gradSample m k w` whenever `1 ≤ sVal ≤ calN`. -/
theorem avg_miniBatchGrad_eq_clientGrad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M N calN sVal : ℕ} (hs1 : 1 ≤ sVal) (hsN : sVal ≤ calN)
    (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (w : H) :
    (Fintype.card (MiniBatch calN sVal) : ℝ)⁻¹ •
        ∑ B : MiniBatch calN sVal, miniBatchGrad gradSample m k B.1 w =
      clientGrad gradSample m k w := by
  let P := (Finset.univ : Finset (Fin calN)).powersetCard sVal
  have h1 := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := (Finset.univ : Finset (Fin calN))) (b := sVal) hs1
    (by simpa [Finset.card_univ, Fintype.card_fin] using hsN)
    (fun y ↦ gradSample m k y w)
  have hsum : ∑ B : MiniBatch calN sVal, miniBatchGrad gradSample m k B.1 w =
      ∑ ξ ∈ P, ProbabilityTheory.miniBatchAvg (fun y ↦ gradSample m k y w) ξ := by
    rw [Finset.sum_coe_sort P (fun ξ ↦ miniBatchGrad gradSample m k ξ w)]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [miniBatchGrad_def]
  have hcard : Fintype.card (MiniBatch calN sVal) = Nat.choose calN sVal := by
    rw [Fintype.card_coe]
    simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hsum, hcard]
  simpa [Finset.card_univ, Fintype.card_fin, ← miniBatchGrad_def, miniBatchGrad_univ] using h1

/-- Uniform average of `‖miniBatchGrad gradSample m k B.1 w‖ ^ 2` over `B : MiniBatch calN sVal`
is bounded by `G ^ 2` under `HasBoundedStochGradAt`. -/
theorem avg_norm_miniBatchGrad_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M N calN sVal : ℕ}
    {gradSample : Fin M → Fin N → Fin calN → H → H} {m : Fin M} {k : Fin N}
    {G : ℝ} {w : H} (hG : HasBoundedStochGradAt gradSample m k sVal G w) :
    (Fintype.card (MiniBatch calN sVal) : ℝ)⁻¹ *
        ∑ B : MiniBatch calN sVal, ‖miniBatchGrad gradSample m k B.1 w‖ ^ 2 ≤ G ^ 2 := by
  rw [hasBoundedStochGradAt_iff] at hG
  let P := (Finset.univ : Finset (Fin calN)).powersetCard sVal
  have hsum : ∑ B : MiniBatch calN sVal, ‖miniBatchGrad gradSample m k B.1 w‖ ^ 2 =
      ∑ ξ ∈ P, ‖miniBatchGrad gradSample m k ξ w‖ ^ 2 := by
    rw [Finset.sum_coe_sort P (fun ξ ↦ ‖miniBatchGrad gradSample m k ξ w‖ ^ 2)]
  have hcard : Fintype.card (MiniBatch calN sVal) = Nat.choose calN sVal := by
    rw [Fintype.card_coe]
    simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hsum, hcard]
  exact hG.2

/-- Coordinate-splitting equivalence for a single index `i₀ : ι` in a finite family `ι → α`. -/
def piSplitEquiv {ι : Type*} [DecidableEq ι] (α : Type*) (i₀ : ι) :
    (ι → α) ≃ α × ({ j : ι // j ≠ i₀ } → α) where
  toFun f := (f i₀, fun j ↦ f j.1)
  invFun p i := if hi : i = i₀ then p.1 else p.2 ⟨i, hi⟩
  left_inv f := by
    ext i
    dsimp only
    split_ifs with h
    · rw [h]
    · rfl
  right_inv p := by
    ext i
    · simp
    · dsimp only
      simp [i.2]

/-- Forward evaluation of `piSplitEquiv`. -/
@[simp]
theorem piSplitEquiv_apply {ι : Type*} [DecidableEq ι] (α : Type*) (i₀ : ι) (f : ι → α) :
    piSplitEquiv α i₀ f = (f i₀, fun j ↦ f j.1) := by
  rfl

/-- Inverse evaluation of `piSplitEquiv` at the distinguished index `i₀`. -/
@[simp]
theorem piSplitEquiv_symm_self {ι : Type*} [DecidableEq ι] (α : Type*) (i₀ : ι)
    (p : α × ({ j : ι // j ≠ i₀ } → α)) :
    (piSplitEquiv α i₀).symm p i₀ = p.1 := by
  simp [piSplitEquiv]

/-- Inverse evaluation of `piSplitEquiv` away from `i₀`. -/
@[simp]
theorem piSplitEquiv_symm_ne {ι : Type*} [DecidableEq ι] (α : Type*) (i₀ : ι)
    (p : α × ({ j : ι // j ≠ i₀ } → α)) {i : ι} (hi : i ≠ i₀) :
    (piSplitEquiv α i₀).symm p i = p.2 ⟨i, hi⟩ := by
  simp [piSplitEquiv, hi]

end BatchHelpers

/-! ### MFA-Rand probability space, round evolution, and unmatched-pair Remark -/

section MFARandSpace

/-- Single-round stochastic outcome for MFA-Rand (`N = M * K` clients, `E` local steps,
mini-batch size `sVal`). -/
@[ext]
structure RandRoundOutcome (M K calN E sVal : ℕ) where
  /-- Random permutation partitioning `Fin (M * K)` into `M` equal subsets. -/
  perm : Equiv.Perm (Fin (M * K))
  /-- Uniformly random matching of the `M` subsets to the `M` models. -/
  matchPerm : Equiv.Perm (Fin M)
  /-- Per-client, per-local-step mini-batches of size `sVal`. -/
  batches : Fin (M * K) → Fin E → MiniBatch calN sVal

/-- Discrete `MeasurableSpace` instance on `RandRoundOutcome`. -/
scoped instance instMeasurableSpaceRandRoundOutcome (M K calN E sVal : ℕ) :
    MeasurableSpace (RandRoundOutcome M K calN E sVal) := ⊤

/-- Discrete `MeasurableSingletonClass` instance on `RandRoundOutcome`. -/
scoped instance instMeasurableSingletonClassRandRoundOutcome (M K calN E sVal : ℕ) :
    MeasurableSingletonClass (RandRoundOutcome M K calN E sVal) :=
  ⟨fun _ ↦ trivial⟩

/-- Equivalence decomposing `RandRoundOutcome` into permutation, matching, and mini-batches. -/
def randRoundOutcomeEquiv (M K calN E sVal : ℕ) :
    RandRoundOutcome M K calN E sVal ≃
      Equiv.Perm (Fin (M * K)) × Equiv.Perm (Fin M) ×
        (Fin (M * K) → Fin E → MiniBatch calN sVal) where
  toFun o := ⟨o.perm, o.matchPerm, o.batches⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `randRoundOutcomeEquiv`. -/
@[simp]
theorem randRoundOutcomeEquiv_apply (M K calN E sVal : ℕ)
    (o : RandRoundOutcome M K calN E sVal) :
    randRoundOutcomeEquiv M K calN E sVal o = (o.perm, o.matchPerm, o.batches) := by
  rfl

/-- Inverse evaluation of `randRoundOutcomeEquiv`. -/
@[simp]
theorem randRoundOutcomeEquiv_symm_apply (M K calN E sVal : ℕ)
    (x : Equiv.Perm (Fin (M * K)) × Equiv.Perm (Fin M) ×
      (Fin (M * K) → Fin E → MiniBatch calN sVal)) :
    (randRoundOutcomeEquiv M K calN E sVal).symm x = ⟨x.1, x.2.1, x.2.2⟩ := by
  rfl

/-- `Fintype` instance on `RandRoundOutcome`. -/
scoped instance instFintypeRandRoundOutcome (M K calN E sVal : ℕ) :
    Fintype (RandRoundOutcome M K calN E sVal) :=
  Fintype.ofEquiv _ (randRoundOutcomeEquiv M K calN E sVal).symm

/-- Nonemptiness of `RandRoundOutcome` whenever `sVal ≤ calN`. -/
theorem nonempty_randRoundOutcome {M K calN E sVal : ℕ} (hs : sVal ≤ calN) :
    Nonempty (RandRoundOutcome M K calN E sVal) := by
  have hne : ((Finset.univ : Finset (Fin calN)).powersetCard sVal).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa [Finset.card_univ, Fintype.card_fin] using hs)
  obtain ⟨B₀, hB₀⟩ := hne
  exact ⟨⟨Equiv.refl _, Equiv.refl _, fun _ _ ↦ ⟨B₀, hB₀⟩⟩⟩

/-- Uniform probability measure on a single MFA-Rand round outcome. -/
def randRoundMeasure (M K calN E sVal : ℕ) : Measure (RandRoundOutcome M K calN E sVal) :=
  uniformOn Set.univ

/-- Definitional expansion of `randRoundMeasure`. -/
theorem randRoundMeasure_def (M K calN E sVal : ℕ) :
    randRoundMeasure M K calN E sVal = uniformOn Set.univ := by
  rfl

/-- `randRoundMeasure` is a probability measure when `sVal ≤ calN`. -/
theorem isProbabilityMeasure_randRoundMeasure {M K calN E sVal : ℕ} (hs : sVal ≤ calN) :
    IsProbabilityMeasure (randRoundMeasure M K calN E sVal) := by
  have : Nonempty (RandRoundOutcome M K calN E sVal) := nonempty_randRoundOutcome hs
  rw [randRoundMeasure_def, ← Finset.coe_univ]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn_finset Finset.univ_nonempty

/-- Infinite-horizon outcome space for MFA-Rand (`t : ℕ` rounds). -/
abbrev RandTraj (M K calN E : ℕ) (s : ℕ → ℕ) : Type :=
  Π t : ℕ, RandRoundOutcome M K calN E (s t)

/-- Product probability measure over all MFA-Rand rounds. -/
def randTrajMeasure (M K calN E : ℕ) (s : ℕ → ℕ) : Measure (RandTraj M K calN E s) :=
  Measure.infinitePi (fun t ↦ randRoundMeasure M K calN E (s t))

/-- Definitional expansion of `randTrajMeasure`. -/
theorem randTrajMeasure_def (M K calN E : ℕ) (s : ℕ → ℕ) :
    randTrajMeasure M K calN E s =
      Measure.infinitePi (fun t ↦ randRoundMeasure M K calN E (s t)) := by
  rfl

/-- `randTrajMeasure` is a probability measure whenever `∀ t, s t ≤ calN`. -/
theorem isProbabilityMeasure_randTrajMeasure {M K calN E : ℕ} {s : ℕ → ℕ}
    (hs : ∀ t : ℕ, s t ≤ calN) :
    IsProbabilityMeasure (randTrajMeasure M K calN E s) := by
  have : ∀ t : ℕ, IsProbabilityMeasure (randRoundMeasure M K calN E (s t)) :=
    fun t ↦ isProbabilityMeasure_randRoundMeasure (hs t)
  rw [randTrajMeasure]
  exact inferInstance

/-- Under `randTrajMeasure`, the first `r` rounds and round `r` are independent. -/
theorem indepFun_randTraj_prefix_eval {M K calN E : ℕ} {s : ℕ → ℕ}
    (hs : ∀ t : ℕ, s t ≤ calN) (r : ℕ) :
    IndepFun (fun ω : RandTraj M K calN E s ↦ fun i : Fin r ↦ ω i)
      (fun ω : RandTraj M K calN E s ↦ ω r) (randTrajMeasure M K calN E s) := by
  have : ∀ t : ℕ, IsProbabilityMeasure (randRoundMeasure M K calN E (s t)) :=
    fun t ↦ isProbabilityMeasure_randRoundMeasure (hs t)
  have hind := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun t ↦ randRoundMeasure M K calN E (s t))
  exact hind.indepFun_prefix (fun i ↦ measurable_pi_apply i) r

/-- Marginal expectation of `miniBatchAvg (v o.batches) (subsetOfPerm o.perm (o.matchPerm m))`
over `randRoundMeasure`. -/
theorem integral_randRoundMeasure_subset_avg {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [CompleteSpace E'] {M K calN E sVal : ℕ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hs : sVal ≤ calN) (m : Fin M)
    (v : (Fin (M * K) → Fin E → MiniBatch calN sVal) → Fin (M * K) → E') :
    ∫ o : RandRoundOutcome M K calN E sVal,
        ProbabilityTheory.miniBatchAvg (v o.batches) (subsetOfPerm o.perm (o.matchPerm m))
        ∂randRoundMeasure M K calN E sVal =
      ∫ o : RandRoundOutcome M K calN E sVal,
        ProbabilityTheory.miniBatchAvg (v o.batches) Finset.univ
        ∂randRoundMeasure M K calN E sVal := by
  have : Nonempty (RandRoundOutcome M K calN E sVal) := nonempty_randRoundOutcome hs
  rw [randRoundMeasure_def, TauCeti.Probability.integral_uniformOn_univ,
    TauCeti.Probability.integral_uniformOn_univ]
  rw [← (randRoundOutcomeEquiv M K calN E sVal).symm.sum_comp
      (fun o : RandRoundOutcome M K calN E sVal ↦
        ProbabilityTheory.miniBatchAvg (v o.batches) (subsetOfPerm o.perm (o.matchPerm m))),
    ← (randRoundOutcomeEquiv M K calN E sVal).symm.sum_comp
      (fun o : RandRoundOutcome M K calN E sVal ↦
        ProbabilityTheory.miniBatchAvg (v o.batches) Finset.univ)]
  dsimp only [randRoundOutcomeEquiv, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hcard : Fintype.card (RandRoundOutcome M K calN E sVal) =
      Fintype.card (Equiv.Perm (Fin (M * K))) *
        (Fintype.card (Equiv.Perm (Fin M)) *
          Fintype.card (Fin (M * K) → Fin E → MiniBatch calN sVal)) := by
    rw [Fintype.card_congr (randRoundOutcomeEquiv M K calN E sVal),
      Fintype.card_prod, Fintype.card_prod]
  have hinv : (Fintype.card (RandRoundOutcome M K calN E sVal) : ℝ)⁻¹ =
      ((Fintype.card (Equiv.Perm (Fin M)) *
          Fintype.card (Fin (M * K) → Fin E → MiniBatch calN sVal) : ℕ) : ℝ)⁻¹ *
        (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ)⁻¹ := by
    rw [hcard]
    push_cast
    ring
  rw [hinv]
  simp_rw [mul_smul]
  congr 1
  rw [Finset.sum_comm, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  calc
    (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (M * K)),
          ProbabilityTheory.miniBatchAvg (v p.2) (subsetOfPerm σ (p.1 m))
      = ProbabilityTheory.miniBatchAvg (v p.2) Finset.univ :=
          perm_subsetOfPerm_miniBatchAvg_eq hM hK (p.1 m) (v p.2)
    _ = (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ)⁻¹ •
        ∑ _σ : Equiv.Perm (Fin (M * K)),
          ProbabilityTheory.miniBatchAvg (v p.2) Finset.univ := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

/-- Without-replacement client-sampling variance bound `C`-factor for MFA-Rand (`thm1`). -/
theorem integral_randRoundMeasure_subset_var_le {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {M K calN E sVal : ℕ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hs : sVal ≤ calN) (m : Fin M)
    (v : (Fin (M * K) → Fin E → MiniBatch calN sVal) → Fin (M * K) → E') :
    ∫ o : RandRoundOutcome M K calN E sVal,
        ‖ProbabilityTheory.miniBatchAvg (v o.batches) (subsetOfPerm o.perm (o.matchPerm m)) -
          ProbabilityTheory.miniBatchAvg (v o.batches) Finset.univ‖ ^ 2
        ∂randRoundMeasure M K calN E sVal ≤
      ((M : ℝ) - 1) / ((M * K : ℝ) - 1) *
        ∫ o : RandRoundOutcome M K calN E sVal,
          ((M * K : ℝ)⁻¹ * ∑ k : Fin (M * K), ‖v o.batches k‖ ^ 2)
          ∂randRoundMeasure M K calN E sVal := by
  have : Nonempty (RandRoundOutcome M K calN E sVal) := nonempty_randRoundOutcome hs
  rw [randRoundMeasure_def, TauCeti.Probability.integral_uniformOn_univ,
    TauCeti.Probability.integral_uniformOn_univ]
  simp only [smul_eq_mul]
  rw [← (randRoundOutcomeEquiv M K calN E sVal).symm.sum_comp
      (fun o : RandRoundOutcome M K calN E sVal ↦
        ‖ProbabilityTheory.miniBatchAvg (v o.batches) (subsetOfPerm o.perm (o.matchPerm m)) -
          ProbabilityTheory.miniBatchAvg (v o.batches) Finset.univ‖ ^ 2),
    ← (randRoundOutcomeEquiv M K calN E sVal).symm.sum_comp
      (fun o : RandRoundOutcome M K calN E sVal ↦
        (M * K : ℝ)⁻¹ * ∑ k : Fin (M * K), ‖v o.batches k‖ ^ 2)]
  dsimp only [randRoundOutcomeEquiv, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hcard : Fintype.card (RandRoundOutcome M K calN E sVal) =
      Fintype.card (Equiv.Perm (Fin (M * K))) *
        (Fintype.card (Equiv.Perm (Fin M)) *
          Fintype.card (Fin (M * K) → Fin E → MiniBatch calN sVal)) := by
    rw [Fintype.card_congr (randRoundOutcomeEquiv M K calN E sVal),
      Fintype.card_prod, Fintype.card_prod]
  have hinv : (Fintype.card (RandRoundOutcome M K calN E sVal) : ℝ)⁻¹ =
      (Fintype.card (Fin (M * K) → Fin E → MiniBatch calN sVal) : ℝ)⁻¹ *
        ((Fintype.card (Equiv.Perm (Fin M)) : ℝ)⁻¹ *
          (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ)⁻¹) := by
    rw [hcard]
    push_cast
    ring
  rw [hinv]
  conv_lhs =>
    rw [Finset.sum_comm, Finset.mul_sum]
    simp only [mul_assoc]
  have hstep :
      ∑ p : Equiv.Perm (Fin M) × (Fin (M * K) → Fin E → MiniBatch calN sVal),
          (Fintype.card (Fin (M * K) → Fin E → MiniBatch calN sVal) : ℝ)⁻¹ *
            ((Fintype.card (Equiv.Perm (Fin M)) : ℝ)⁻¹ *
              ((Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ)⁻¹ *
                ∑ σ : Equiv.Perm (Fin (M * K)),
                  ‖ProbabilityTheory.miniBatchAvg (v p.2) (subsetOfPerm σ (p.1 m)) -
                    ProbabilityTheory.miniBatchAvg (v p.2) Finset.univ‖ ^ 2)) ≤
        ∑ p : Equiv.Perm (Fin M) × (Fin (M * K) → Fin E → MiniBatch calN sVal),
          (Fintype.card (Fin (M * K) → Fin E → MiniBatch calN sVal) : ℝ)⁻¹ *
            ((Fintype.card (Equiv.Perm (Fin M)) : ℝ)⁻¹ *
              (((M : ℝ) - 1) / ((M * K : ℝ) - 1) *
                ((M * K : ℝ)⁻¹ * ∑ k : Fin (M * K), ‖v p.2 k‖ ^ 2))) := by
    refine Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (perm_subsetOfPerm_var_le hM hK (p.1 m) (v p.2))
          (by positivity))
        (by positivity)
  refine hstep.trans_eq ?_
  have hne1 : (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hne1]

/-- Prefix recursion for MFA-Rand (`alg1`, `alg2`) depending only on rounds `0, ..., r - 1`. -/
def mfaRandPrefixSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {s : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (η : ℕ → ℝ) (w₀ : Fin M → H) :
    (r : ℕ) → (Π i : Fin r, RandRoundOutcome M K calN E (s i.1)) → Fin M → H
  | 0, _ => w₀
  | r + 1, pref => fun m ↦
      let prev := mfaRandPrefixSeq gradSample η w₀ r (fun i ↦ pref i.castSucc) m
      let o := pref (Fin.last r)
      (K : ℝ)⁻¹ • ∑ k ∈ subsetOfPerm o.perm (o.matchPerm m),
        localSDGIter gradSample m k (η (r + 1)) (localBatchAt (fun p ↦ (o.batches k p).1))
          prev E

/-- Global MFA-Rand weight trajectory `r ↦ w_r` (`r = 0` is initial weight `w₀`, and step
`r → r + 1` uses learning rate `η (r + 1)`). -/
def mfaRandSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {s : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (η : ℕ → ℝ) (w₀ : Fin M → H) (r : ℕ) (ω : RandTraj M K calN E s) : Fin M → H :=
  mfaRandPrefixSeq gradSample η w₀ r (fun i ↦ ω i.1)

/-- Definitional expansion of `mfaRandSeq`. -/
theorem mfaRandSeq_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {s : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (η : ℕ → ℝ) (w₀ : Fin M → H) (r : ℕ) (ω : RandTraj M K calN E s) :
    mfaRandSeq gradSample η w₀ r ω =
      mfaRandPrefixSeq gradSample η w₀ r (fun i ↦ ω i.1) := by
  rfl

/-- MFA-Rand weight at 1-based round `t ≥ 1` (`\bar w_{MFA-Rand, t}`, with `t = 1` equal to
`w₀`). -/
def mfaRandWeight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {s : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (η : ℕ → ℝ) (w₀ : Fin M → H) (t : ℕ) (ω : RandTraj M K calN E s) : Fin M → H :=
  mfaRandSeq gradSample η w₀ (t - 1) ω

/-- Definitional expansion of `mfaRandWeight` in terms of `mfaRandSeq`. -/
theorem mfaRandWeight_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {s : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (η : ℕ → ℝ) (w₀ : Fin M → H) (t : ℕ) (ω : RandTraj M K calN E s) :
    mfaRandWeight gradSample η w₀ t ω = mfaRandSeq gradSample η w₀ (t - 1) ω := by
  rfl

/-- Evaluation of `mfaRandSeq` at `0`. -/
@[simp]
theorem mfaRandSeq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {s : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (η : ℕ → ℝ) (w₀ : Fin M → H) (ω : RandTraj M K calN E s) :
    mfaRandSeq gradSample η w₀ 0 ω = w₀ := by
  rfl

/-- One-round update formula for `mfaRandSeq`. -/
@[simp]
theorem mfaRandSeq_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {s : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (η : ℕ → ℝ) (w₀ : Fin M → H) (r : ℕ) (ω : RandTraj M K calN E s) (m : Fin M) :
    mfaRandSeq gradSample η w₀ (r + 1) ω m =
      (K : ℝ)⁻¹ • ∑ k ∈ subsetOfPerm (ω r).perm ((ω r).matchPerm m),
        localSDGIter gradSample m k (η (r + 1)) (localBatchAt (fun p ↦ ((ω r).batches k p).1))
          (mfaRandSeq gradSample η w₀ r ω m) E := by
  rfl

/-- Evaluation of `mfaRandWeight` at round `t = 1`. -/
@[simp]
theorem mfaRandWeight_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {s : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (η : ℕ → ℝ) (w₀ : Fin M → H) (ω : RandTraj M K calN E s) :
    mfaRandWeight gradSample η w₀ 1 ω = w₀ := by
  rfl

/-- One-step relation for `mfaRandWeight` when `1 ≤ t`. -/
theorem mfaRandWeight_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {s : ℕ → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (η : ℕ → ℝ) (w₀ : Fin M → H) {t : ℕ} (ht : 1 ≤ t)
    (ω : RandTraj M K calN E s) (m : Fin M) :
    mfaRandWeight gradSample η w₀ (t + 1) ω m =
      (K : ℝ)⁻¹ • ∑ k ∈ subsetOfPerm (ω (t - 1)).perm ((ω (t - 1)).matchPerm m),
        localSDGIter gradSample m k (η t)
          (localBatchAt (fun p ↦ ((ω (t - 1)).batches k p).1))
          (mfaRandWeight gradSample η w₀ t ω m) E := by
  have h1 : t + 1 - 1 = (t - 1) + 1 := by omega
  have h2 : (t - 1) + 1 = t := by omega
  rw [mfaRandWeight, h1, mfaRandSeq_succ, h2, mfaRandWeight]

/-- Prefix-vs-next-round Fubini factorization under `randTrajMeasure`: integrating a function of
`(mfaRandSeq ... r ω, ω r)` factors through `randRoundMeasure ... (s r)`. -/
theorem integral_randTrajMeasure_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {s : ℕ → ℕ} (hs : ∀ t : ℕ, s t ≤ calN)
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (η : ℕ → ℝ) (w₀ : Fin M → H) (r : ℕ)
    (f : (Fin M → H) → RandRoundOutcome M K calN E (s r) → ℝ) :
    ∫ ω : RandTraj M K calN E s, f (mfaRandSeq gradSample η w₀ r ω) (ω r)
        ∂randTrajMeasure M K calN E s =
      ∫ ω : RandTraj M K calN E s,
        (∫ o : RandRoundOutcome M K calN E (s r), f (mfaRandSeq gradSample η w₀ r ω) o
          ∂randRoundMeasure M K calN E (s r))
        ∂randTrajMeasure M K calN E s := by
  have : ∀ t : ℕ, IsProbabilityMeasure (randRoundMeasure M K calN E (s t)) :=
    fun t ↦ isProbabilityMeasure_randRoundMeasure (hs t)
  have : IsProbabilityMeasure (randTrajMeasure M K calN E s) :=
    isProbabilityMeasure_randTrajMeasure hs
  let μ := randTrajMeasure M K calN E s
  let X : RandTraj M K calN E s → (Π i : Fin r, RandRoundOutcome M K calN E (s i.1)) :=
    fun ω i ↦ ω i.1
  let Y : RandTraj M K calN E s → RandRoundOutcome M K calN E (s r) := fun ω ↦ ω r
  let mPref : MeasurableSpace (Π i : Fin r, RandRoundOutcome M K calN E (s i.1)) :=
    MeasurableSpace.pi
  have hX_meas : Measurable X := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hY_meas : Measurable Y := measurable_pi_apply r
  have hind : IndepFun X Y μ := indepFun_randTraj_prefix_eval hs r
  have hmapXY : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable).mp hind
  have hmapY : μ.map Y = randRoundMeasure M K calN E (s r) :=
    Measure.infinitePi_map_eval (fun t ↦ randRoundMeasure M K calN E (s t)) r
  let g : (Π i : Fin r, RandRoundOutcome M K calN E (s i.1)) ×
      RandRoundOutcome M K calN E (s r) → ℝ :=
    fun p ↦ f (mfaRandPrefixSeq gradSample η w₀ r p.1) p.2
  have hg_meas : Measurable g := measurable_of_countable g
  have hXY_int : Integrable g (μ.map (fun ω ↦ (X ω, Y ω))) :=
    Integrable.of_finite (μ := μ.map (fun ω ↦ (X ω, Y ω))) (f := g)
  have hg_prod : Integrable g ((μ.map X).prod (randRoundMeasure M K calN E (s r))) := by
    simpa only [hmapXY, hmapY] using hXY_int
  have lhs_eq :
      ∫ ω, f (mfaRandSeq gradSample η w₀ r ω) (ω r) ∂μ =
        ∫ p, g p ∂((μ.map X).prod (randRoundMeasure M K calN E (s r))) := by
    rw [← hmapY, ← hmapXY, integral_map (hX_meas.prodMk hY_meas).aemeasurable
      hg_meas.aestronglyMeasurable]
    rfl
  rw [lhs_eq, integral_prod _ hg_prod]
  have hf_meas : Measurable (fun x : Π i : Fin r, RandRoundOutcome M K calN E (s i.1) ↦
      ∫ o, f (mfaRandPrefixSeq gradSample η w₀ r x) o ∂randRoundMeasure M K calN E (s r)) :=
    measurable_of_countable _
  rw [integral_map hX_meas.aemeasurable hf_meas.aestronglyMeasurable]
  rfl

/-- Event that client `k` is not assigned to model `m` during `M` consecutive MFA-Rand rounds
`t₀, ..., t₀ + M - 1` (`samplepaper.tex:328`). -/
def randNotSelected (M K calN E : ℕ) (s : ℕ → ℕ) (k : Fin (M * K)) (m : Fin M) (t₀ : ℕ) :
    Set (RandTraj M K calN E s) :=
  { ω | ∀ r ∈ Finset.Ico t₀ (t₀ + M), k ∉ subsetOfPerm (ω r).perm ((ω r).matchPerm m) }

/-- **Remark (`samplepaper.tex:328-333`):** under MFA-Rand, a fixed client-model pair `(k, m)`
is unmatched over `M` consecutive rounds with probability `(1 - 1 / M) ^ M`. -/
theorem mfaRand_unmatched_prob {M K calN E : ℕ} (hM : 1 ≤ M)
    {s : ℕ → ℕ} (hs : ∀ t : ℕ, s t ≤ calN) (k : Fin (M * K)) (m : Fin M) (t₀ : ℕ) :
    (randTrajMeasure M K calN E s).real (randNotSelected M K calN E s k m t₀) =
      (1 - (M : ℝ)⁻¹) ^ M := by
  have : ∀ t : ℕ, IsProbabilityMeasure (randRoundMeasure M K calN E (s t)) :=
    fun t ↦ isProbabilityMeasure_randRoundMeasure (hs t)
  have hone : ∀ t : ℕ,
      (randRoundMeasure M K calN E (s t)).real
          { o : RandRoundOutcome M K calN E (s t) |
            k ∉ subsetOfPerm o.perm (o.matchPerm m) } =
        1 - (M : ℝ)⁻¹ := by
    intro t
    have : Nonempty (RandRoundOutcome M K calN E (s t)) := nonempty_randRoundOutcome (hs t)
    let ev : Finset (RandRoundOutcome M K calN E (s t)) :=
      Finset.univ.filter (fun o ↦ k ∉ subsetOfPerm o.perm (o.matchPerm m))
    let evc : Finset (RandRoundOutcome M K calN E (s t)) :=
      Finset.univ.filter (fun o ↦ k ∈ subsetOfPerm o.perm (o.matchPerm m))
    have hset : { o : RandRoundOutcome M K calN E (s t) |
        k ∉ subsetOfPerm o.perm (o.matchPerm m) } = (ev : Set _) := by
      ext o
      simp [ev]
    rw [hset, randRoundMeasure_def, Finset.uniformOn_univ_real_finset]
    have hsum_card : ev.card + evc.card = Fintype.card (RandRoundOutcome M K calN E (s t)) := by
      simpa [ev, evc, add_comm, Finset.card_univ] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (RandRoundOutcome M K calN E (s t))))
        (p := fun o ↦ k ∈ subsetOfPerm o.perm (o.matchPerm m))
    have hcard_evc : (evc.card : ℝ) / Fintype.card (RandRoundOutcome M K calN E (s t)) =
        (M : ℝ)⁻¹ := by
      have hbij_perm : ∀ j : Fin M,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin M) ↦ π m = j)).card =
            (Finset.univ.filter (fun π : Equiv.Perm (Fin M) ↦ π m = ⟨0, hM⟩)).card := by
        intro j
        refine Finset.card_bij (fun π _ ↦ Equiv.swap ⟨0, hM⟩ j * π) ?_ ?_ ?_
        · intro π hπ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
            Function.comp_apply] at hπ ⊢
          rw [hπ, Equiv.swap_apply_right]
        · intro π₁ _ π₂ _ h
          exact mul_left_cancel h
        · intro π hπ
          refine ⟨Equiv.swap ⟨0, hM⟩ j * π, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
              Function.comp_apply] at hπ ⊢
            rw [hπ, Equiv.swap_apply_left]
          · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      have hperm_sum : ∑ j : Fin M,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin M) ↦ π m = j)).card =
          Fintype.card (Equiv.Perm (Fin M)) := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext π
          simp
        · intro a _ b _ hab
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro π ha hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hab (ha.symm.trans hb)
      have hcard_j : ∀ j : Fin M,
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin M) ↦ π m = j)).card : ℝ) * M =
            Fintype.card (Equiv.Perm (Fin M)) := by
        intro j
        have heq := hperm_sum
        simp_rw [hbij_perm] at heq
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at heq
        have hj := congrArg (Nat.cast (R := ℝ)) ((hbij_perm j).symm ▸ heq)
        push_cast at hj
        linarith
      have hevc_equiv : evc.card =
          ∑ σ : Equiv.Perm (Fin (M * K)),
            (Finset.univ.filter (fun π : Equiv.Perm (Fin M) ↦
              π m = permModelOfClient σ k)).card *
              Fintype.card (Fin (M * K) → Fin E → MiniBatch calN (s t)) := by
        rw [Finset.card_filter]
        rw [← (randRoundOutcomeEquiv M K calN E (s t)).symm.sum_comp
          (fun o : RandRoundOutcome M K calN E (s t) ↦
            if k ∈ subsetOfPerm o.perm (o.matchPerm m) then 1 else 0)]
        simp only [randRoundOutcomeEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type,
          mem_subsetOfPerm_iff]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        have hconst := Finset.sum_const (s := (Finset.univ :
            Finset (Fin (M * K) → Fin E → MiniBatch calN (s t))))
          (if π m = permModelOfClient σ k then (1 : ℕ) else 0)
        simp only [Finset.card_univ, smul_eq_mul] at hconst
        rw [Nat.mul_comm (Fintype.card (Fin (M * K) → Fin E → MiniBatch calN (s t))) _] at hconst
        rw [← hconst]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp [eq_comm]
      rw [hevc_equiv]
      have hMpos : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
      have hcard_tot : Fintype.card (RandRoundOutcome M K calN E (s t)) =
          Fintype.card (Equiv.Perm (Fin (M * K))) *
            (Fintype.card (Equiv.Perm (Fin M)) *
              Fintype.card (Fin (M * K) → Fin E → MiniBatch calN (s t))) := by
        rw [Fintype.card_congr (randRoundOutcomeEquiv M K calN E (s t)),
          Fintype.card_prod, Fintype.card_prod]
      rw [hcard_tot]
      push_cast
      have hsum_real : ∑ σ : Equiv.Perm (Fin (M * K)),
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin M) ↦
            π m = permModelOfClient σ k)).card : ℝ) *
            Fintype.card (Fin (M * K) → Fin E → MiniBatch calN (s t)) =
          Fintype.card (Equiv.Perm (Fin (M * K))) *
            ((Fintype.card (Equiv.Perm (Fin M)) : ℝ) / M *
              Fintype.card (Fin (M * K) → Fin E → MiniBatch calN (s t))) := by
        have hterm : ∀ σ : Equiv.Perm (Fin (M * K)),
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin M) ↦
              π m = permModelOfClient σ k)).card : ℝ) =
              (Fintype.card (Equiv.Perm (Fin M)) : ℝ) / M := by
          intro σ
          exact eq_div_of_mul_eq hMpos (hcard_j (permModelOfClient σ k))
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum_real]
      obtain ⟨o₀⟩ := ‹Nonempty (RandRoundOutcome M K calN E (s t))›
      have : Nonempty (Fin (M * K) → Fin E → MiniBatch calN (s t)) := ⟨o₀.batches⟩
      have hne1 : (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hne2 : (Fintype.card (Equiv.Perm (Fin M)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hne3 : (Fintype.card (Fin (M * K) → Fin E → MiniBatch calN (s t)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
    have hcard_tot_pos :
        (Fintype.card (RandRoundOutcome M K calN E (s t)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum_r : (ev.card : ℝ) + (evc.card : ℝ) =
        Fintype.card (RandRoundOutcome M K calN E (s t)) := by
      exact_mod_cast hsum_card
    have hcast : (ev.card : ℝ) =
        Fintype.card (RandRoundOutcome M K calN E (s t)) - (evc.card : ℝ) := by
      linarith
    rw [hcast, sub_div, div_self hcard_tot_pos, hcard_evc]
  have hpi : randNotSelected M K calN E s k m t₀ =
      Set.pi (Finset.Ico t₀ (t₀ + M) : Set ℕ)
        (fun r ↦ { o : RandRoundOutcome M K calN E (s r) |
          k ∉ subsetOfPerm o.perm (o.matchPerm m) }) := by
    ext ω
    simp [randNotSelected]
  have hmeas : ∀ r ∈ Finset.Ico t₀ (t₀ + M),
      MeasurableSet { o : RandRoundOutcome M K calN E (s r) |
        k ∉ subsetOfPerm o.perm (o.matchPerm m) } :=
    fun _ _ ↦ trivial
  rw [hpi, Measure.real_def, randTrajMeasure]
  rw [Measure.infinitePi_pi (fun t ↦ randRoundMeasure M K calN E (s t)) hmeas]
  rw [ENNReal.toReal_prod]
  calc
    ∏ r ∈ Finset.Ico t₀ (t₀ + M), (randRoundMeasure M K calN E (s r)
        { o | k ∉ subsetOfPerm o.perm (o.matchPerm m) }).toReal
      = ∏ _r ∈ Finset.Ico t₀ (t₀ + M), (1 - (M : ℝ)⁻¹) := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          exact hone r
    _ = (1 - (M : ℝ)⁻¹) ^ M := by
          rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]

end MFARandSpace

end Papers.arxiv_2207_04330
