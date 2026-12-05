module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyang Xiong, Fangshuo Liao, Anastasios
   Kyrillidis, "Strong Lottery Ticket Hypothesis with $\varepsilon$--perturbation",
   arXiv:2210.16589 (v1), https://arxiv.org/abs/2210.16589. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2210_16589.MLPSetup
public import Papers.arxiv_2210_16589.StrongLTHApprox
public import Papers.arxiv_2210_16589.StrongLTHProb
public import Papers.arxiv_2210_16589.SubsetSumBounds
public import Papers.arxiv_2210_16589.SubsetSumConcentration
public import Papers.arxiv_2210_16589.SubsetSumExtension
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Probabilistic Deep-Network Strong Lottery Ticket Hypothesis with $\varepsilon$-Perturbation

Formalizes the repaired probabilistic deep-network Strong Lottery Ticket Hypothesis with
$\varepsilon$-perturbation (in both $\ell_\infty$ and $\ell_2$ norms, both uniform over target
networks and for a fixed target network) together with a concrete positive-probability
non-vacuity witness from Section 5 and Appendix B of Xiong, Liao, and Kyrillidis
(`arXiv:2210.16589v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_16589.strong_lth_uniform_prob_bound`,
  `Papers.arxiv_2210_16589.strong_lth_prob_bound`,
  `Papers.arxiv_2210_16589.strong_lth_twoNorm_uniform_prob_bound`,
  `Papers.arxiv_2210_16589.strong_lth_twoNorm_prob_bound`: repaired probabilistic deep-network
  Strong LTH in $\ell_\infty$ and $\ell_2$ norms.
- `Papers.arxiv_2210_16589.exists_nondegenerate_strong_lth_prob_witness`: concrete
  non-degenerate $2$-layer ReLU MLP witness certifying probability strictly exceeding $1/2$.

## Source correspondence

- `sample_paper.tex`, Section 5 Theorem 2 & Appendix B Theorem 4
  (restating Theorem 2, L382–404, L1129–1179):
  `strong_lth_uniform_prob_bound`, `strong_lth_prob_bound`,
  `strong_lth_twoNorm_uniform_prob_bound`, `strong_lth_twoNorm_prob_bound`.

## Formalization Notes

See `README.md#formalization-notes` Items 3–6 and
`Papers/arxiv_2210_16589/ErrataStrongLTH.lean` for the repaired union-bound sign, missing
input-dimension divisor $d_{\ell-1}$, even-layer perturbation placement, and multi-layer
union-bound prefactor $\sum_{\ell=1}^L d_{\ell-1} d_\ell$.
-/

open Finset Matrix MeasureTheory Set

public section

namespace Papers.arxiv_2210_16589

/-! ### Probabilistic deep-network Strong LTH (repaired) -/

section DeepNetworkProb

private theorem measureReal_iInter_ge_of_compl_le' {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i)) {p : ι → ℝ}
    (hp : ∀ i, μ.real (E i)ᶜ ≤ p i) :
    1 - ∑ i : ι, p i ≤ μ.real (⋂ i : ι, E i) := by
  have hcompl_eq : (⋂ i : ι, E i) = (⋃ i ∈ (Finset.univ : Finset ι), (E i)ᶜ)ᶜ := by
    ext x; simp
  have hmeas_union : MeasurableSet (⋃ i ∈ (Finset.univ : Finset ι), (E i)ᶜ) :=
    Finset.measurableSet_biUnion Finset.univ fun i _ ↦ (hE i).compl
  have hunion : μ.real (⋃ i ∈ (Finset.univ : Finset ι), (E i)ᶜ) ≤ ∑ i : ι, p i :=
    (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hp i)
  rw [hcompl_eq, probReal_compl_eq_one_sub hmeas_union]
  linarith

private theorem measureReal_inter_ae_eq' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E A : Set Ω} (hA : ∀ᵐ ω ∂μ, ω ∈ A) :
    μ.real (E ∩ A) = μ.real E := by
  have hAc0 : μ.real Aᶜ = 0 := by
    rw [measureReal_def]
    change (μ {a | a ∉ A}).toReal = 0
    rw [ae_iff.mp hA, ENNReal.toReal_zero]
  refine le_antisymm (measureReal_mono (μ := μ) Set.inter_subset_left) ?_
  have hsub : E ⊆ (E ∩ A) ∪ Aᶜ := fun x hx ↦ by
    by_cases hxA : x ∈ A
    · exact Or.inl ⟨hx, hxA⟩
    · exact Or.inr hxA
  have hle := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le (E ∩ A) Aᶜ)
  linarith

private theorem sSup_image_lt_of_continuous_of_forall_lt' {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) {φ : X → ℝ} (hφ : ContinuousOn φ K)
    {η : ℝ} (h : ∀ x ∈ K, φ x < η) :
    sSup (φ '' K) < η := by
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne hφ
  have hle : sSup (φ '' K) ≤ φ x₀ :=
    csSup_le (hKne.image φ) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx)
  exact hle.trans_lt (h x₀ hx₀)

private theorem continuous_finset_sum_real' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_relu' : Continuous relu := by
  have h : relu = fun a : ℝ ↦ max 0 a := funext relu_def
  rw [h]
  exact continuous_const.max continuous_id

private theorem continuous_reluVec' {d : ℕ} : Continuous (reluVec (d := d)) := by
  have h : reluVec (d := d) = fun v i ↦ relu (v i) := funext reluVec_def
  rw [h]
  exact continuous_pi fun i ↦ continuous_relu'.comp (continuous_apply i)

private theorem continuous_mulVec_const' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun v : Fin n → ℝ ↦ A *ᵥ v) :=
  continuous_pi fun _i ↦ continuous_finset_sum_real' Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)

private theorem continuous_vecCast' {m n : ℕ} (h : m = n) : Continuous (vecCast h) :=
  continuous_pi fun i ↦ by
    have : (fun v : Fin m → ℝ ↦ vecCast h v i) = fun v ↦ v (i.cast h.symm) :=
      funext fun v ↦ vecCast_apply h v i
    rw [this]; exact continuous_apply _

private theorem continuous_targetMLPLayer' {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L), Continuous (targetMLPLayer W k hk)
  | 0, hk => by
    have h : targetMLPLayer W 0 hk = id := funext fun x ↦ targetMLPLayer_zero W hk x
    rw [h]; exact continuous_id
  | k + 1, hk => by
    have h : targetMLPLayer W (k + 1) hk = fun x ↦
        if k + 1 = L then W ⟨k, hk⟩ *ᵥ targetMLPLayer W k (Nat.le_of_lt hk) x
        else reluVec (W ⟨k, hk⟩ *ᵥ targetMLPLayer W k (Nat.le_of_lt hk) x) :=
      funext fun x ↦ targetMLPLayer_succ W hk x
    rw [h]
    have ih := continuous_targetMLPLayer' W k (Nat.le_of_lt hk)
    split_ifs
    · exact (continuous_mulVec_const' _).comp ih
    · exact continuous_reluVec'.comp ((continuous_mulVec_const' _).comp ih)

private theorem continuous_targetMLP' {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ) :
    Continuous (targetMLP W) := by
  have h : targetMLP W = targetMLPLayer W L le_rfl := funext fun x ↦ targetMLP_def W x
  rw [h]; exact continuous_targetMLPLayer' W L le_rfl

private theorem continuous_candMLPLayer' {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ 2 * L), Continuous (candMLPLayer U k hk)
  | 0, hk => by
    have h : candMLPLayer U 0 hk = id := funext fun x ↦ candMLPLayer_zero U hk x
    rw [h]; exact continuous_id
  | k + 1, hk => by
    have h : candMLPLayer U (k + 1) hk = fun x ↦
        if k + 1 = 2 * L then U ⟨k, hk⟩ *ᵥ candMLPLayer U k (Nat.le_of_lt hk) x
        else reluVec (U ⟨k, hk⟩ *ᵥ candMLPLayer U k (Nat.le_of_lt hk) x) :=
      funext fun x ↦ candMLPLayer_succ U hk x
    rw [h]
    have ih := continuous_candMLPLayer' U k (Nat.le_of_lt hk)
    split_ifs
    · exact (continuous_mulVec_const' _).comp ih
    · exact continuous_reluVec'.comp ((continuous_mulVec_const' _).comp ih)

private theorem continuous_prunedPerturbedMLP' {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    (S : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) Bool)
    (Y : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ) :
    Continuous (prunedPerturbedMLP U S Y) := by
  have h : prunedPerturbedMLP U S Y =
      candMLPLayer (fun m ↦ applyMaskPerturb (S m) (U m) (Y m)) (2 * L) le_rfl :=
    funext fun x ↦ by rw [prunedPerturbedMLP_def, prunedPerturbedMLPLayer_def]
  rw [h]; exact continuous_candMLPLayer' _ (2 * L) le_rfl

private theorem continuous_vecInfNorm' {d : ℕ} : Continuous (vecInfNorm (d := d)) := by
  have h : vecInfNorm (d := d) = fun v ↦ ‖v‖ := funext vecInfNorm_eq_norm
  rw [h]; exact continuous_norm

private theorem continuous_vecTwoNorm' {d : ℕ} : Continuous (vecTwoNorm (d := d)) := by
  have h : vecTwoNorm (d := d) = fun v ↦ ‖WithLp.toLp (2 : ENNReal) v‖ :=
    funext vecTwoNorm_eq_euclideanSpace_norm
  rw [h]
  exact continuous_norm.comp (PiLp.continuous_toLp (2 : ENNReal) (fun _ : Fin d ↦ ℝ))

private theorem isCompact_vecInfNorm_unitBall' {d : ℕ} :
    IsCompact {x : Fin d → ℝ | vecInfNorm x ≤ 1} := by
  have heq : {x : Fin d → ℝ | vecInfNorm x ≤ 1} = Metric.closedBall (0 : Fin d → ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, vecInfNorm_eq_norm]
  rw [heq]; exact isCompact_closedBall 0 1

private theorem nonempty_vecInfNorm_unitBall' {d : ℕ} :
    {x : Fin d → ℝ | vecInfNorm x ≤ 1}.Nonempty :=
  ⟨0, by simp [vecInfNorm_zero]⟩

private theorem isCompact_vecTwoNorm_unitBall' {d : ℕ} :
    IsCompact {x : Fin d → ℝ | vecTwoNorm x ≤ 1} := by
  have heq : {x : Fin d → ℝ | vecTwoNorm x ≤ 1} =
      WithLp.ofLp '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right,
      vecTwoNorm_eq_euclideanSpace_norm]
    constructor
    · intro hx; exact ⟨WithLp.toLp 2 x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  rw [heq]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
    (PiLp.continuous_ofLp (2 : ENNReal) (fun _ : Fin d ↦ ℝ))

private theorem nonempty_vecTwoNorm_unitBall' {d : ℕ} :
    {x : Fin d → ℝ | vecTwoNorm x ≤ 1}.Nonempty :=
  ⟨0, by simp [vecTwoNorm_zero]⟩

private theorem log_eight_mul_le_four_mul_log {x : ℝ} (hx : 2 ≤ x) :
    Real.log (8 * x) ≤ 4 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h8x : 8 * x ≤ x ^ (4 : ℕ) := by
    have hsq : (4 : ℝ) ≤ x ^ 2 := by nlinarith
    have hcube : (8 : ℝ) ≤ x ^ 3 := by nlinarith
    nlinarith
  have hlog := Real.log_le_log (by positivity) h8x
  simpa [Real.log_pow] using hlog

private theorem one_le_two_mul_log' {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ 2 * Real.log x := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  linarith

private theorem absorb_log_eight_k1 {x ε K : ℝ} (hx : 2 ≤ x) (hε0 : 0 ≤ ε)
    (hK : 288 * (Real.log x / Real.log (5 / 4 + ε / 2)) ≤ K) :
    72 * (Real.log (8 * x) / Real.log (5 / 4 + ε / 2)) ≤ K := by
  have hden : 0 < Real.log (5 / 4 + ε / 2) := by
    rw [← growthRate_def]; exact log_growthRate_pos hε0
  have hnum := log_eight_mul_le_four_mul_log hx
  have hdiv : Real.log (8 * x) / Real.log (5 / 4 + ε / 2) ≤
      4 * (Real.log x / Real.log (5 / 4 + ε / 2)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum hden.le
  linarith

private theorem absorb_log_eight_k2 {x ε K : ℝ} (hx : 2 ≤ x) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hK : 256 * (Real.log x / (1 + ε)) ≤ K) :
    16 * Real.log (8 * x) / (1 + ε) + 48 ≤ K := by
  have h1e : 0 < 1 + ε := by linarith
  have hlog_ge : 1 ≤ 2 * Real.log x := one_le_two_mul_log' hx
  have hnum := log_eight_mul_le_four_mul_log hx
  have h1 : 16 * Real.log (8 * x) / (1 + ε) ≤ 64 * (Real.log x / (1 + ε)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) h1e.le
  have h48 : (48 : ℝ) ≤ 192 * (Real.log x / (1 + ε)) := by
    rw [← mul_div_assoc, le_div_iff₀ h1e]
    nlinarith
  linarith

private theorem candInitFromEven_blockOutputMat_eq' {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ)
    (V : ∀ ℓ : Fin L, Fin (d ℓ.succ) → Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ) (ℓ : Fin L) :
    (Matrix.of fun r c ↦
      blockOutputMat (candInitFromEven d m V) (candWidths_even d m) ℓ r
        (c.cast (candWidths_odd d m ℓ).symm)) = Matrix.of (V ℓ) := by
  ext r c
  rw [Matrix.of_apply, Matrix.of_apply, blockOutputMat_apply, candInitFromEven_even_apply]
  rfl

private theorem prunedPerturbedMLP_zero_mask {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (hL : 1 ≤ L)
    (U : ∀ p : Fin (2 * L), Matrix (Fin (dHat p.succ)) (Fin (dHat p.castSucc)) ℝ)
    (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    prunedPerturbedMLP U (fun _ ↦ Matrix.of fun _ _ ↦ false) (fun _ ↦ 0) x = 0 := by
  rw [prunedPerturbedMLP_def, prunedPerturbedMLPLayer_def]
  have hstep : ∀ (n : ℕ) (hn : n ≤ 2 * L), n = 2 * L →
      candMLPLayer (fun m ↦ applyMaskPerturb (Matrix.of fun _ _ ↦ false) (U m) 0) n hn x = 0 := by
    intro n hn heq
    cases n with
    | zero => omega
    | succ k =>
      rw [candMLPLayer_succ]
      simp only [heq, ↓reduceIte]
      ext i
      simp [mulVec, dotProduct, applyMaskPerturb_apply, maskVal_false]
  exact hstep (2 * L) le_rfl rfl

private theorem deep_block_event_prob {L : ℕ} (hL : 1 ≤ L)
    (d : Fin (L + 1) → ℕ) (hd : ∀ ℓ : Fin (L + 1), 1 ≤ d ℓ)
    (k₁ k₂ : Fin L → ℕ) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (h2le : ∀ ℓ : Fin L, (2 : ℝ) ≤ (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η)
    (hk₁_ge : ∀ ℓ : Fin L,
      288 * (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) /
        Real.log (5 / 4 + ε / 2)) ≤ (k₁ ℓ : ℝ))
    (hk₂_ge : ∀ ℓ : Fin L,
      256 * (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) / (1 + ε)) ≤
        (k₂ ℓ : ℝ)) :
    1 - ∑ ℓ : Fin L, (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) *
        (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) ≤
      (evenLayerUnifMeasure d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)).real
        {V | CandInitAssump (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) ∧
          ∀ (ℓ : Fin L) (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) (z : ℝ),
            z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
            HasPerturbedSubsetApprox (blockPos (Matrix.of (V ℓ)) i j) ε
              ((η / (2 * L)) / (2 * d ℓ.castSucc * d ℓ.succ)) z ∧
            HasPerturbedSubsetApprox (blockNeg (Matrix.of (V ℓ)) i j) ε
              ((η / (2 * L)) / (2 * d ℓ.castSucc * d ℓ.succ)) z} := by
  let m : Fin L → ℕ := fun ℓ ↦ k₁ ℓ + k₂ ℓ
  let ηL : ℝ := η / (2 * L)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hL_ge1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hηL0 : 0 < ηL := by dsimp only [ηL]; positivity
  have hηL1 : ηL ≤ 1 := by
    dsimp only [ηL]
    rw [div_le_one (by positivity)]
    linarith
  let η' : Fin L → ℝ := fun ℓ ↦ ηL / (4 * d ℓ.castSucc * d ℓ.succ)
  let A : ∀ ℓ : Fin L, Set (Fin (m ℓ) → ℝ) := fun ℓ ↦ {x | 1 - η' ℓ ≤ coveredFraction x ε (η' ℓ)}
  let E : ∀ ℓ : Fin L,
      Set (∀ ℓ' : Fin L, Fin (d ℓ'.succ) → Fin (2 * (d ℓ'.castSucc * m ℓ')) → ℝ) :=
    fun ℓ ↦ ⋂ (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)),
      ((fun V ↦ blockPos (Matrix.of (V ℓ)) i j) ⁻¹' A ℓ) ∩
        ((fun V ↦ blockNeg (Matrix.of (V ℓ)) i j) ⁻¹' A ℓ)
  have hA_meas : ∀ ℓ, MeasurableSet (A ℓ) := fun ℓ ↦
    measurableSet_le measurable_const (measurable_coveredFraction hε0 (η' ℓ))
  have hmp_eval : ∀ ℓ : Fin L,
      MeasurePreserving
        (Function.eval ℓ :
          (∀ ℓ' : Fin L, Fin (d ℓ'.succ) → Fin (2 * (d ℓ'.castSucc * m ℓ')) → ℝ) →
            Fin (d ℓ.succ) → Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ)
        (evenLayerUnifMeasure d m) (matrixUnifMeasure (d ℓ.succ) (2 * (d ℓ.castSucc * m ℓ))) :=
    fun ℓ ↦ by rw [evenLayerUnifMeasure_def]; exact MeasureTheory.measurePreserving_eval _ ℓ
  have hE_meas : ∀ ℓ, MeasurableSet (E ℓ) := fun ℓ ↦
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      ((hA_meas ℓ).preimage ((measurePreserving_blockPos i j).comp (hmp_eval ℓ)).measurable).inter
        ((hA_meas ℓ).preimage ((measurePreserving_blockNeg i j).comp (hmp_eval ℓ)).measurable)
  have hE_compl : ∀ ℓ : Fin L, (evenLayerUnifMeasure d m).real (E ℓ)ᶜ ≤
      (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) *
        (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) := fun ℓ ↦ by
    have hd1_pos : (0 : ℝ) < d ℓ.castSucc :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := hd ℓ.castSucc; omega))
    have hd2_pos : (0 : ℝ) < d ℓ.succ :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := hd ℓ.succ; omega))
    have hd1_ge1 : (1 : ℝ) ≤ d ℓ.castSucc := by exact_mod_cast hd ℓ.castSucc
    have hd2_ge1 : (1 : ℝ) ≤ d ℓ.succ := by exact_mod_cast hd ℓ.succ
    have hη'0 : 0 < η' ℓ := by dsimp only [η']; positivity
    have hη'1 : η' ℓ < 1 := by
      dsimp only [η']
      rw [div_lt_one (by positivity)]
      nlinarith
    have hdiv_eq : 1 / η' ℓ = 8 * ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) := by
      dsimp only [η', ηL]; field_simp; ring
    have hk₁' : 72 * (Real.log (1 / η' ℓ) / Real.log (5 / 4 + ε / 2)) ≤ (k₁ ℓ : ℝ) := by
      rw [hdiv_eq]
      exact absorb_log_eight_k1 (h2le ℓ) hε0 (hk₁_ge ℓ)
    have hk₂' : 16 * Real.log (1 / η' ℓ) / (1 + ε) + 48 ≤ (k₂ ℓ : ℝ) := by
      rw [hdiv_eq]
      exact absorb_log_eight_k2 (h2le ℓ) hε0 hε1 (hk₂_ge ℓ)
    have hA_prob :=
      perturbed_rssp_bound_coveredFraction_half hε0 hε1 hη'0 hη'1 hk₁' hk₂'
    have hA_compl : (rsspMeasure (m ℓ)).real (A ℓ)ᶜ ≤
        (1 / 2) * (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) := by
      rw [probReal_compl_eq_one_sub (hA_meas ℓ)]; linarith
    let B : (Fin (d ℓ.succ) × Fin (d ℓ.castSucc) × Bool) →
        Set (∀ ℓ' : Fin L, Fin (d ℓ'.succ) → Fin (2 * (d ℓ'.castSucc * m ℓ')) → ℝ) :=
      fun q ↦ if q.2.2 then (fun V ↦ blockPos (Matrix.of (V ℓ)) q.1 q.2.1) ⁻¹' A ℓ
        else (fun V ↦ blockNeg (Matrix.of (V ℓ)) q.1 q.2.1) ⁻¹' A ℓ
    have hE_eq : E ℓ = ⋂ q, B q := by
      ext V
      simp only [E, B, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro h ⟨i, j, b⟩; cases b <;> [exact (h i j).2; exact (h i j).1]
      · intro h i j; exact ⟨h (i, j, true), h (i, j, false)⟩
    have hB_meas : ∀ q, MeasurableSet (B q) := fun ⟨i, j, b⟩ ↦ by
      cases b
      · exact (hA_meas ℓ).preimage ((measurePreserving_blockNeg i j).comp (hmp_eval ℓ)).measurable
      · exact (hA_meas ℓ).preimage ((measurePreserving_blockPos i j).comp (hmp_eval ℓ)).measurable
    have hB_compl : ∀ q, (evenLayerUnifMeasure d m).real (B q)ᶜ ≤
        (1 / 2) * (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) := fun ⟨i, j, b⟩ ↦ by
      cases b
      · have hmp := (measurePreserving_blockNeg (d₂ := d ℓ.succ) (d₁ := d ℓ.castSucc)
          (m := m ℓ) i j).comp (hmp_eval ℓ)
        change (evenLayerUnifMeasure d m).real
          (((fun V ↦ blockNeg (Matrix.of V) i j) ∘ Function.eval ℓ) ⁻¹' A ℓ)ᶜ ≤ _
        rw [← Set.preimage_compl, hmp.measureReal_preimage (hA_meas ℓ).compl.nullMeasurableSet]
        exact hA_compl
      · have hmp := (measurePreserving_blockPos (d₂ := d ℓ.succ) (d₁ := d ℓ.castSucc)
          (m := m ℓ) i j).comp (hmp_eval ℓ)
        change (evenLayerUnifMeasure d m).real
          (((fun V ↦ blockPos (Matrix.of V) i j) ∘ Function.eval ℓ) ⁻¹' A ℓ)ᶜ ≤ _
        rw [← Set.preimage_compl, hmp.measureReal_preimage (hA_meas ℓ).compl.nullMeasurableSet]
        exact hA_compl
    have hge := measureReal_iInter_ge_of_compl_le' hB_meas hB_compl
    rw [← hE_eq, probReal_compl_eq_one_sub (hE_meas ℓ)] at *
    have hsum_eq : (∑ _q : Fin (d ℓ.succ) × Fin (d ℓ.castSucc) × Bool,
        (1 / 2 : ℝ) * (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18))) =
        (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) *
          (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
            Real.exp (-(k₁ ℓ : ℝ) / 18)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    linarith
  have hinter := measureReal_iInter_ge_of_compl_le' hE_meas hE_compl
  have hcand_ae : ∀ᵐ V ∂(evenLayerUnifMeasure d m),
      V ∈ {V | CandInitAssump (candInitFromEven d m V)} :=
    ae_candInitAssump_evenLayerUnifMeasure d m
  rw [← measureReal_inter_ae_eq' hcand_ae] at hinter
  refine hinter.trans (measureReal_mono fun V ⟨hVE, hVcand⟩ ↦ ⟨hVcand, fun ℓ i j z hz ↦ ?_⟩)
  have hℓ := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hVE ℓ) i) j
  have hη'0 : 0 < η' ℓ := by
    have hd1_pos : (0 : ℝ) < d ℓ.castSucc :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := hd ℓ.castSucc; omega))
    have hd2_pos : (0 : ℝ) < d ℓ.succ :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := hd ℓ.succ; omega))
    dsimp only [η']; positivity
  have hη'1 : η' ℓ < 1 := by
    have hd1_ge1 : (1 : ℝ) ≤ d ℓ.castSucc := by exact_mod_cast hd ℓ.castSucc
    have hd2_ge1 : (1 : ℝ) ≤ d ℓ.succ := by exact_mod_cast hd ℓ.succ
    dsimp only [η']
    rw [div_lt_one (by nlinarith)]
    nlinarith
  have h2η' : 2 * η' ℓ = (η / (2 * L)) / (2 * d ℓ.castSucc * d ℓ.succ) := by
    have hd1_ne : (d ℓ.castSucc : ℝ) ≠ 0 := by
      exact_mod_cast (show d ℓ.castSucc ≠ 0 by have := hd ℓ.castSucc; omega)
    have hd2_ne : (d ℓ.succ : ℝ) ≠ 0 := by
      exact_mod_cast (show d ℓ.succ ≠ 0 by have := hd ℓ.succ; omega)
    dsimp only [η', ηL]; field_simp [hL_pos.ne', hd1_ne, hd2_ne]; ring
  rw [← h2η']
  exact ⟨forall_hasPerturbedSubsetApprox_two_mul_of_coveredFraction _ hε0 hη'0.le hη'1 hℓ.1 z hz,
    forall_hasPerturbedSubsetApprox_two_mul_of_coveredFraction _ hε0 hη'0.le hη'1 hℓ.2 z hz⟩

private theorem deep_small_regime_params {L : ℕ} (hL : 1 ≤ L)
    (d : Fin (L + 1) → ℕ) (hd : ∀ ℓ : Fin (L + 1), 1 ≤ d ℓ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hsmall : ¬∀ ℓ : Fin L, (2 : ℝ) ≤ (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) :
    L = 1 ∧ d ⟨0, by omega⟩ = 1 ∧ d ⟨L, Nat.lt_succ_self L⟩ = 1 ∧ 1 / 2 < η := by
  push Not at hsmall
  obtain ⟨ℓ, hℓ⟩ := hsmall
  have hlt : (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) < 2 * η := (div_lt_iff₀ hη0).mp hℓ
  have h1 : (1 : ℝ) ≤ d ℓ.castSucc := by exact_mod_cast hd ℓ.castSucc
  have h2 : (1 : ℝ) ≤ d ℓ.succ := by exact_mod_cast hd ℓ.succ
  have h3 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h12 : (1 : ℝ) ≤ (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) := by nlinarith
  have h123 : (1 : ℝ) ≤ (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) := by nlinarith
  have hη_gt : 1 / 2 < η := by linarith
  have hprod_lt2 : (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) < 2 := by linarith
  have hL1 : L = 1 := by
    by_contra hne
    have h2L : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
    nlinarith
  have hd0 : d ℓ.castSucc = 1 := by
    by_contra hne
    have h2d : (2 : ℝ) ≤ d ℓ.castSucc := by
      have := hd ℓ.castSucc; exact_mod_cast (show 2 ≤ d ℓ.castSucc by omega)
    have h2d' : (2 : ℝ) ≤ (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) := by nlinarith
    nlinarith
  have hd1 : d ℓ.succ = 1 := by
    by_contra hne
    have h2d : (2 : ℝ) ≤ d ℓ.succ := by
      have := hd ℓ.succ; exact_mod_cast (show 2 ≤ d ℓ.succ by omega)
    have h2d' : (2 : ℝ) ≤ (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) := by nlinarith
    nlinarith
  have hℓ0 : ℓ.1 = 0 := by omega
  have hcast : ℓ.castSucc = ⟨0, by omega⟩ := by ext; simp [hℓ0]
  have hsucc : ℓ.succ = ⟨L, Nat.lt_succ_self L⟩ := by ext; simp [hℓ0, hL1]
  exact ⟨hL1, hcast ▸ hd0, hsucc ▸ hd1, hη_gt⟩

private theorem targetMLP_sum_abs_le_half_of_one_by_one {L : ℕ} {d : Fin (L + 1) → ℕ}
    (hL1 : L = 1) (hd0 : d ⟨0, by omega⟩ = 1) (hdL : d ⟨L, Nat.lt_succ_self L⟩ = 1)
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
    (hW : ∀ ℓ : Fin L, matMaxNorm (W ℓ) ≤ 1 / 2)
    (x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ) (hx : vecInfNorm x ≤ 1) :
    ∑ i : Fin (d ⟨L, Nat.lt_succ_self L⟩), |targetMLP W x i| ≤ 1 / 2 := by
  subst hL1
  have hcard0 : Fintype.card (Fin (d (⟨0, by omega⟩ : Fin 1).castSucc)) = 1 := by
    rw [Fintype.card_fin]; exact hd0
  have hcard1 : Fintype.card (Fin (d ⟨1, Nat.lt_succ_self 1⟩)) = 1 := by
    rw [Fintype.card_fin]; exact hdL
  have hterm : ∀ i : Fin (d ⟨1, Nat.lt_succ_self 1⟩), |targetMLP W x i| ≤ 1 / 2 := fun i ↦ by
    have hstep : targetMLP W x i = (W ⟨0, by omega⟩ *ᵥ x) i := by
      simp [targetMLP_def, targetMLPLayer_succ, targetMLPLayer_zero]
    rw [hstep]
    calc |(W ⟨0, by omega⟩ *ᵥ x) i|
        = |∑ j, W ⟨0, by omega⟩ i j * x j| := rfl
      _ ≤ ∑ j, |W ⟨0, by omega⟩ i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (d (⟨0, by omega⟩ : Fin 1).castSucc), (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have hWij : |W ⟨0, by omega⟩ i j| ≤ 1 / 2 :=
          (abs_entry_le_matMaxNorm _ _ _).trans (hW ⟨0, by omega⟩)
        have hxj : |x j| ≤ 1 := (abs_apply_le_vecInfNorm x j).trans hx
        nlinarith [abs_nonneg (W ⟨0, by omega⟩ i j), abs_nonneg (x j)]
      _ = 1 / 2 := by simp only [Finset.sum_const, Finset.card_univ, hcard0, one_nsmul]
  calc ∑ i : Fin (d ⟨1, Nat.lt_succ_self 1⟩), |targetMLP W x i|
      ≤ ∑ _i : Fin (d ⟨1, Nat.lt_succ_self 1⟩), (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 1 / 2 := by simp only [Finset.sum_const, Finset.card_univ, hcard1, one_nsmul]

/-- Probabilistic deep-network Strong LTH bound in $\ell_\infty$ norm, uniform over all target
networks `W` satisfying `TargetAssump W`. With hidden widths $2 d_{\ell-1} (k_{1,\ell} +
k_{2,\ell})$, per-block counts $k_{1,\ell} \ge 288 \log(d_{\ell-1} d_\ell L / \eta) /
\log(5/4 + \varepsilon/2)$ and $k_{2,\ell} \ge 256 \log(d_{\ell-1} d_\ell L / \eta) /
(1 + \varepsilon)$, even-layer perturbations (`PerturbFeasible`), and multi-layer union bound
$1 - \sum_{\ell=1}^L d_{\ell-1} d_\ell (\exp(-k_{2,\ell} (1 + \varepsilon)^2 /
(8 (3 - \varepsilon)^2)) + \exp(-k_{1,\ell} / 18))$, the candidate network approximates every
target network to within $\eta$ on $\{x \mid \|x\|_\infty \le 1\}$. -/
theorem strong_lth_uniform_prob_bound {L : ℕ} (hL : 1 ≤ L)
    (d : Fin (L + 1) → ℕ) (hd : ∀ ℓ : Fin (L + 1), 1 ≤ d ℓ)
    (k₁ k₂ : Fin L → ℕ) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hk₁_ge : ∀ ℓ : Fin L,
      288 * (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) /
        Real.log (5 / 4 + ε / 2)) ≤ (k₁ ℓ : ℝ))
    (hk₂_ge : ∀ ℓ : Fin L,
      256 * (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) / (1 + ε)) ≤
        (k₂ ℓ : ℝ)) :
    1 - ∑ ℓ : Fin L, (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) *
        (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) ≤
      (evenLayerUnifMeasure d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)).real
        {V | CandInitAssump (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) ∧
          ∀ W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ, TargetAssump W →
            ∃ (S : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) Bool)
              (Y : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) ℝ),
              PerturbFeasible ε Y ∧
              (∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vecInfNorm x ≤ 1 →
                vecInfNorm (targetMLP W x -
                  vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) ⟨L, Nat.lt_succ_self L⟩)
                    (prunedPerturbedMLP (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) S Y
                      (vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)
                        ⟨0, Nat.zero_lt_succ L⟩).symm x))) < η) ∧
              sSup ((fun x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ ↦
                vecInfNorm (targetMLP W x -
                  vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) ⟨L, Nat.lt_succ_self L⟩)
                    (prunedPerturbedMLP (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) S Y
                      (vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)
                        ⟨0, Nat.zero_lt_succ L⟩).symm x)))) ''
                {x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ | vecInfNorm x ≤ 1}) < η} := by
  let m : Fin L → ℕ := fun ℓ ↦ k₁ ℓ + k₂ ℓ
  by_cases h2le : ∀ ℓ : Fin L, (2 : ℝ) ≤ (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η
  · refine (deep_block_event_prob hL d hd k₁ k₂ hε0 hε1 hη0 hη1 h2le hk₁_ge hk₂_ge).trans
      (measureReal_mono fun V ⟨hCand, hBlock⟩ ↦ ⟨hCand, fun W hW ↦ ?_⟩)
    obtain ⟨S, Y, hY, herr⟩ := strong_lth_of_block_approx hL d m (candWidths d m)
      (candWidths_even d m) (candWidths_odd d m) W (candInitFromEven d m V)
      hε0 hη0 hη1 hW hCand (fun ℓ i j z hz ↦ by
        dsimp only
        rw [candInitFromEven_blockOutputMat_eq']
        exact hBlock ℓ i j z hz)
    refine ⟨S, Y, hY, herr, ?_⟩
    have hcont : Continuous (fun x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ ↦
        vecInfNorm (targetMLP W x - vecCast (candWidths_even d m ⟨L, Nat.lt_succ_self L⟩)
          (prunedPerturbedMLP (candInitFromEven d m V) S Y
            (vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ L⟩).symm x)))) :=
      continuous_vecInfNorm'.comp ((continuous_targetMLP' W).sub
        ((continuous_vecCast' _).comp
          ((continuous_prunedPerturbedMLP' _ S Y).comp (continuous_vecCast' _))))
    exact sSup_image_lt_of_continuous_of_forall_lt' isCompact_vecInfNorm_unitBall'
      nonempty_vecInfNorm_unitBall' hcont.continuousOn herr
  · obtain ⟨hL1, hd0_eq, hdL_eq, hη_gt⟩ := deep_small_regime_params hL d hd hη0 hη1 h2le
    have hcand_ae : ∀ᵐ V ∂(evenLayerUnifMeasure d m),
        V ∈ {V | CandInitAssump (candInitFromEven d m V)} :=
      ae_candInitAssump_evenLayerUnifMeasure d m
    have hprob1 : (evenLayerUnifMeasure d m).real
        {V | CandInitAssump (candInitFromEven d m V)} = 1 := by
      have h := measureReal_inter_ae_eq' (E := Set.univ) hcand_ae
      simpa only [Set.univ_inter, probReal_univ] using h
    have hsum_nn : 0 ≤ ∑ ℓ : Fin L, (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) *
        (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    refine (show 1 - ∑ ℓ : Fin L, (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) *
        (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) ≤
        (evenLayerUnifMeasure d m).real
          {V | CandInitAssump (candInitFromEven d m V)} by linarith).trans
      (measureReal_mono fun V hCand ↦ ⟨hCand, fun W hW ↦ ?_⟩)
    let S₀ : ∀ p : Fin (2 * L),
        Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) Bool :=
      fun _ ↦ Matrix.of fun _ _ ↦ false
    let Y₀ : ∀ p : Fin (2 * L),
        Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) ℝ :=
      fun _ ↦ 0
    have hY₀ : PerturbFeasible ε Y₀ := by
      rw [perturbFeasible_iff]; exact fun _ ↦ ⟨matMaxNorm_zero, by rw [matMaxNorm_zero]; exact hε0⟩
    have herr : ∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vecInfNorm x ≤ 1 →
        vecInfNorm (targetMLP W x -
          vecCast (candWidths_even d m ⟨L, Nat.lt_succ_self L⟩)
            (prunedPerturbedMLP (candInitFromEven d m V) S₀ Y₀
              (vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ L⟩).symm x))) < η := by
      intro x hx
      have hcz : vecCast (candWidths_even d m ⟨L, Nat.lt_succ_self L⟩)
          (prunedPerturbedMLP (candInitFromEven d m V) S₀ Y₀
            (vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ L⟩).symm x)) = 0 := by
        rw [prunedPerturbedMLP_zero_mask hL]; ext i; rw [vecCast_apply]; rfl
      rw [hcz, sub_zero]
      have hW_max : ∀ ℓ : Fin L, matMaxNorm (W ℓ) ≤ 1 / 2 := fun ℓ ↦ by
        rw [targetAssump_iff] at hW; exact (hW ℓ).2
      have hle := (vecInfNorm_le_sum_abs (targetMLP W x)).trans
        (targetMLP_sum_abs_le_half_of_one_by_one hL1 hd0_eq hdL_eq W hW_max x hx)
      linarith
    refine ⟨S₀, Y₀, hY₀, herr, ?_⟩
    have hcont : Continuous (fun x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ ↦
        vecInfNorm (targetMLP W x - vecCast (candWidths_even d m ⟨L, Nat.lt_succ_self L⟩)
          (prunedPerturbedMLP (candInitFromEven d m V) S₀ Y₀
            (vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ L⟩).symm x)))) :=
      continuous_vecInfNorm'.comp ((continuous_targetMLP' W).sub
        ((continuous_vecCast' _).comp
          ((continuous_prunedPerturbedMLP' _ S₀ Y₀).comp (continuous_vecCast' _))))
    exact sSup_image_lt_of_continuous_of_forall_lt' isCompact_vecInfNorm_unitBall'
      nonempty_vecInfNorm_unitBall' hcont.continuousOn herr

/-- Probabilistic deep-network Strong LTH bound in $\ell_\infty$ norm for a fixed target network
`W` satisfying `TargetAssump W`. -/
theorem strong_lth_prob_bound {L : ℕ} (hL : 1 ≤ L)
    (d : Fin (L + 1) → ℕ) (hd : ∀ ℓ : Fin (L + 1), 1 ≤ d ℓ)
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ) (hW : TargetAssump W)
    (k₁ k₂ : Fin L → ℕ) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hk₁_ge : ∀ ℓ : Fin L,
      288 * (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) /
        Real.log (5 / 4 + ε / 2)) ≤ (k₁ ℓ : ℝ))
    (hk₂_ge : ∀ ℓ : Fin L,
      256 * (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) / (1 + ε)) ≤
        (k₂ ℓ : ℝ)) :
    1 - ∑ ℓ : Fin L, (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) *
        (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) ≤
      (evenLayerUnifMeasure d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)).real
        {V | ∃ (S : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) Bool)
              (Y : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) ℝ),
              PerturbFeasible ε Y ∧
              (∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vecInfNorm x ≤ 1 →
                vecInfNorm (targetMLP W x -
                  vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) ⟨L, Nat.lt_succ_self L⟩)
                    (prunedPerturbedMLP (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) S Y
                      (vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)
                        ⟨0, Nat.zero_lt_succ L⟩).symm x))) < η) ∧
              sSup ((fun x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ ↦
                vecInfNorm (targetMLP W x -
                  vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) ⟨L, Nat.lt_succ_self L⟩)
                    (prunedPerturbedMLP (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) S Y
                      (vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)
                        ⟨0, Nat.zero_lt_succ L⟩).symm x)))) ''
                {x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ | vecInfNorm x ≤ 1}) < η} :=
  (strong_lth_uniform_prob_bound hL d hd k₁ k₂ hε0 hε1 hη0 hη1 hk₁_ge hk₂_ge).trans
    (measureReal_mono fun _ hV ↦ hV.2 W hW)

/-- Probabilistic deep-network Strong LTH bound in Euclidean ($\ell_2$) norm, uniform over all
target networks `W` satisfying `TargetTwoNormAssump W`. -/
theorem strong_lth_twoNorm_uniform_prob_bound {L : ℕ} (hL : 1 ≤ L)
    (d : Fin (L + 1) → ℕ) (hd : ∀ ℓ : Fin (L + 1), 1 ≤ d ℓ)
    (k₁ k₂ : Fin L → ℕ) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hk₁_ge : ∀ ℓ : Fin L,
      288 * (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) /
        Real.log (5 / 4 + ε / 2)) ≤ (k₁ ℓ : ℝ))
    (hk₂_ge : ∀ ℓ : Fin L,
      256 * (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) / (1 + ε)) ≤
        (k₂ ℓ : ℝ)) :
    1 - ∑ ℓ : Fin L, (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) *
        (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) ≤
      (evenLayerUnifMeasure d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)).real
        {V | CandInitAssump (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) ∧
          ∀ W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ,
            TargetTwoNormAssump W →
            ∃ (S : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) Bool)
              (Y : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) ℝ),
              PerturbFeasible ε Y ∧
              (∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vecTwoNorm x ≤ 1 →
                vecTwoNorm (targetMLP W x -
                  vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) ⟨L, Nat.lt_succ_self L⟩)
                    (prunedPerturbedMLP (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) S Y
                      (vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)
                        ⟨0, Nat.zero_lt_succ L⟩).symm x))) < η) ∧
              sSup ((fun x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ ↦
                vecTwoNorm (targetMLP W x -
                  vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) ⟨L, Nat.lt_succ_self L⟩)
                    (prunedPerturbedMLP (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) S Y
                      (vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)
                        ⟨0, Nat.zero_lt_succ L⟩).symm x)))) ''
                {x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ | vecTwoNorm x ≤ 1}) < η} := by
  let m : Fin L → ℕ := fun ℓ ↦ k₁ ℓ + k₂ ℓ
  by_cases h2le : ∀ ℓ : Fin L, (2 : ℝ) ≤ (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η
  · refine (deep_block_event_prob hL d hd k₁ k₂ hε0 hε1 hη0 hη1 h2le hk₁_ge hk₂_ge).trans
      (measureReal_mono fun V ⟨hCand, hBlock⟩ ↦ ⟨hCand, fun W hW ↦ ?_⟩)
    obtain ⟨S, Y, hY, herr⟩ := strong_lth_twoNorm_of_block_approx hL d m (candWidths d m)
      (candWidths_even d m) (candWidths_odd d m) W (candInitFromEven d m V)
      hε0 hη0 hη1 hW hCand (fun ℓ i j z hz ↦ by
        dsimp only
        rw [candInitFromEven_blockOutputMat_eq']
        exact hBlock ℓ i j z hz)
    refine ⟨S, Y, hY, herr, ?_⟩
    have hcont : Continuous (fun x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ ↦
        vecTwoNorm (targetMLP W x - vecCast (candWidths_even d m ⟨L, Nat.lt_succ_self L⟩)
          (prunedPerturbedMLP (candInitFromEven d m V) S Y
            (vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ L⟩).symm x)))) :=
      continuous_vecTwoNorm'.comp ((continuous_targetMLP' W).sub
        ((continuous_vecCast' _).comp
          ((continuous_prunedPerturbedMLP' _ S Y).comp (continuous_vecCast' _))))
    exact sSup_image_lt_of_continuous_of_forall_lt' isCompact_vecTwoNorm_unitBall'
      nonempty_vecTwoNorm_unitBall' hcont.continuousOn herr
  · obtain ⟨hL1, hd0_eq, hdL_eq, hη_gt⟩ := deep_small_regime_params hL d hd hη0 hη1 h2le
    have hcand_ae : ∀ᵐ V ∂(evenLayerUnifMeasure d m),
        V ∈ {V | CandInitAssump (candInitFromEven d m V)} :=
      ae_candInitAssump_evenLayerUnifMeasure d m
    have hprob1 : (evenLayerUnifMeasure d m).real
        {V | CandInitAssump (candInitFromEven d m V)} = 1 := by
      have h := measureReal_inter_ae_eq' (E := Set.univ) hcand_ae
      simpa only [Set.univ_inter, probReal_univ] using h
    have hsum_nn : 0 ≤ ∑ ℓ : Fin L, (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) *
        (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    refine (show 1 - ∑ ℓ : Fin L, (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) *
        (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) ≤
        (evenLayerUnifMeasure d m).real
          {V | CandInitAssump (candInitFromEven d m V)} by linarith).trans
      (measureReal_mono fun V hCand ↦ ⟨hCand, fun W hW ↦ ?_⟩)
    let S₀ : ∀ p : Fin (2 * L),
        Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) Bool :=
      fun _ ↦ Matrix.of fun _ _ ↦ false
    let Y₀ : ∀ p : Fin (2 * L),
        Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) ℝ :=
      fun _ ↦ 0
    have hY₀ : PerturbFeasible ε Y₀ := by
      rw [perturbFeasible_iff]; exact fun _ ↦ ⟨matMaxNorm_zero, by rw [matMaxNorm_zero]; exact hε0⟩
    have herr : ∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vecTwoNorm x ≤ 1 →
        vecTwoNorm (targetMLP W x -
          vecCast (candWidths_even d m ⟨L, Nat.lt_succ_self L⟩)
            (prunedPerturbedMLP (candInitFromEven d m V) S₀ Y₀
              (vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ L⟩).symm x))) < η := by
      intro x hx
      have hcz : vecCast (candWidths_even d m ⟨L, Nat.lt_succ_self L⟩)
          (prunedPerturbedMLP (candInitFromEven d m V) S₀ Y₀
            (vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ L⟩).symm x)) = 0 := by
        rw [prunedPerturbedMLP_zero_mask hL]; ext i; rw [vecCast_apply]; rfl
      rw [hcz, sub_zero]
      have hx_inf : vecInfNorm x ≤ 1 := (vecInfNorm_le_vecTwoNorm x).trans hx
      have hW_max : ∀ ℓ : Fin L, matMaxNorm (W ℓ) ≤ 1 / 2 := fun ℓ ↦ by
        rw [targetTwoNormAssump_iff] at hW; exact (hW ℓ).2
      have hle := (vecTwoNorm_le_sum_abs (targetMLP W x)).trans
        (targetMLP_sum_abs_le_half_of_one_by_one hL1 hd0_eq hdL_eq W hW_max x hx_inf)
      linarith
    refine ⟨S₀, Y₀, hY₀, herr, ?_⟩
    have hcont : Continuous (fun x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ ↦
        vecTwoNorm (targetMLP W x - vecCast (candWidths_even d m ⟨L, Nat.lt_succ_self L⟩)
          (prunedPerturbedMLP (candInitFromEven d m V) S₀ Y₀
            (vecCast (candWidths_even d m ⟨0, Nat.zero_lt_succ L⟩).symm x)))) :=
      continuous_vecTwoNorm'.comp ((continuous_targetMLP' W).sub
        ((continuous_vecCast' _).comp
          ((continuous_prunedPerturbedMLP' _ S₀ Y₀).comp (continuous_vecCast' _))))
    exact sSup_image_lt_of_continuous_of_forall_lt' isCompact_vecTwoNorm_unitBall'
      nonempty_vecTwoNorm_unitBall' hcont.continuousOn herr

/-- Probabilistic deep-network Strong LTH bound in Euclidean ($\ell_2$) norm for a fixed target
network `W` satisfying `TargetTwoNormAssump W`. -/
theorem strong_lth_twoNorm_prob_bound {L : ℕ} (hL : 1 ≤ L)
    (d : Fin (L + 1) → ℕ) (hd : ∀ ℓ : Fin (L + 1), 1 ≤ d ℓ)
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ) (hW : TargetTwoNormAssump W)
    (k₁ k₂ : Fin L → ℕ) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hk₁_ge : ∀ ℓ : Fin L,
      288 * (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) /
        Real.log (5 / 4 + ε / 2)) ≤ (k₁ ℓ : ℝ))
    (hk₂_ge : ∀ ℓ : Fin L,
      256 * (Real.log ((d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) * (L : ℝ) / η) / (1 + ε)) ≤
        (k₂ ℓ : ℝ)) :
    1 - ∑ ℓ : Fin L, (d ℓ.castSucc : ℝ) * (d ℓ.succ : ℝ) *
        (Real.exp (-(k₂ ℓ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) ≤
      (evenLayerUnifMeasure d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)).real
        {V | ∃ (S : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) Bool)
              (Y : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) ℝ),
              PerturbFeasible ε Y ∧
              (∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vecTwoNorm x ≤ 1 →
                vecTwoNorm (targetMLP W x -
                  vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) ⟨L, Nat.lt_succ_self L⟩)
                    (prunedPerturbedMLP (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) S Y
                      (vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)
                        ⟨0, Nat.zero_lt_succ L⟩).symm x))) < η) ∧
              sSup ((fun x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ ↦
                vecTwoNorm (targetMLP W x -
                  vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) ⟨L, Nat.lt_succ_self L⟩)
                    (prunedPerturbedMLP (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) S Y
                      (vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)
                        ⟨0, Nat.zero_lt_succ L⟩).symm x)))) ''
                {x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ | vecTwoNorm x ≤ 1}) < η} :=
  (strong_lth_twoNorm_uniform_prob_bound hL d hd k₁ k₂ hε0 hε1 hη0 hη1 hk₁_ge hk₂_ge).trans
    (measureReal_mono fun _ hV ↦ hV.2 W hW)

end DeepNetworkProb

/-! ### Concrete positive-probability non-vacuity witness -/

section ProbabilisticNondegeneracyWitness

private theorem exp_neg_le_inv_add_one {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (x + 1)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by linarith) (Real.add_one_le_exp x)

private abbrev probTargetWidths : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

private noncomputable def probWitnessW0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 1 then -1 / 2 else 1 / 2

private noncomputable def probWitnessW1 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 then 1 / 2 else -1 / 2

private noncomputable def probWitnessW :
    ∀ ℓ : Fin 2, Matrix (Fin (probTargetWidths ℓ.succ))
      (Fin (probTargetWidths ℓ.castSucc)) ℝ
  | ⟨0, _⟩ => probWitnessW0
  | ⟨1, _⟩ => probWitnessW1

private theorem probWitness_targetAssump : TargetAssump (L := 2) probWitnessW := by
  rw [targetAssump_iff]; intro ℓ
  match ℓ with
  | ⟨0, _⟩ =>
    refine ⟨(matOpInfNorm_le_iff zero_le_one).mpr fun i ↦ ?_,
      (matMaxNorm_le_iff (by norm_num)).mpr fun i j ↦ ?_⟩
    · change ∑ j : Fin 2, |probWitnessW0 i j| ≤ 1
      fin_cases i <;> (simp only [Fin.sum_univ_two, probWitnessW0, Matrix.of_apply]; norm_num)
    · fin_cases i <;> fin_cases j <;>
        (simp only [probWitnessW, probWitnessW0, Matrix.of_apply]; norm_num)
  | ⟨1, _⟩ =>
    refine ⟨(matOpInfNorm_le_iff zero_le_one).mpr fun i ↦ ?_,
      (matMaxNorm_le_iff (by norm_num)).mpr fun i j ↦ ?_⟩
    · change ∑ j : Fin 2, |probWitnessW1 i j| ≤ 1
      fin_cases i; simp only [Fin.sum_univ_two, probWitnessW1, Matrix.of_apply]; norm_num
    · fin_cases i; fin_cases j <;>
        (simp only [probWitnessW, probWitnessW1, Matrix.of_apply]; norm_num)

private theorem probWitness_targetTwoNormAssump : TargetTwoNormAssump (L := 2) probWitnessW := by
  refine targetTwoNormAssump_of_opInf_opOne probWitness_targetAssump fun ℓ ↦ ?_
  match ℓ with
  | ⟨0, _⟩ =>
    refine (matOpInfNorm_le_iff zero_le_one).mpr fun i ↦ ?_
    change ∑ j : Fin 2, |probWitnessW0 j i| ≤ 1
    fin_cases i <;> (simp only [Fin.sum_univ_two, probWitnessW0, Matrix.of_apply]; norm_num)
  | ⟨1, _⟩ =>
    refine (matOpInfNorm_le_iff zero_le_one).mpr fun i ↦ ?_
    change ∑ j : Fin 1, |probWitnessW1 j i| ≤ 1
    fin_cases i <;> (simp only [Fin.sum_univ_one, probWitnessW1, Matrix.of_apply]; norm_num)

/-- Concrete positive-probability non-vacuity witness for `strong_lth_prob_bound` and
`strong_lth_twoNorm_prob_bound`: for a $2$-layer nonlinear ReLU network of widths `[2, 2, 1]`,
$\varepsilon = 1$, $\eta = 1/2$, $k_1 = 2100$, and $k_2 = 400$, every hypothesis holds and both
the $\ell_\infty$ and $\ell_2$ approximation events occur with probability strictly greater than
$1/2$. -/
theorem exists_nondegenerate_strong_lth_prob_witness :
    ∃ (L : ℕ) (d : Fin (L + 1) → ℕ)
      (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
      (k₁ k₂ : Fin L → ℕ) (ε η : ℝ),
      L = 2 ∧ TargetAssump W ∧ TargetTwoNormAssump W ∧
      0 ≤ ε ∧ ε ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
      (∀ ℓ : Fin L, W ℓ ≠ 0) ∧
      (∃ x₁ x₂ : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ,
        targetMLP W (x₁ + x₂) ≠ targetMLP W x₁ + targetMLP W x₂) ∧
      (1 / 2 : ℝ) < (evenLayerUnifMeasure d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)).real
        {V | ∃ (S : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) Bool)
              (Y : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) ℝ),
              PerturbFeasible ε Y ∧
              sSup ((fun x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ ↦
                vecInfNorm (targetMLP W x -
                  vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) ⟨L, Nat.lt_succ_self L⟩)
                    (prunedPerturbedMLP (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) S Y
                      (vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)
                        ⟨0, Nat.zero_lt_succ L⟩).symm x)))) ''
                {x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ | vecInfNorm x ≤ 1}) < η} ∧
      (1 / 2 : ℝ) < (evenLayerUnifMeasure d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)).real
        {V | ∃ (S : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) Bool)
              (Y : ∀ p : Fin (2 * L),
                Matrix (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.succ))
                  (Fin (candWidths d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) p.castSucc)) ℝ),
              PerturbFeasible ε Y ∧
              sSup ((fun x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ ↦
                vecTwoNorm (targetMLP W x -
                  vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) ⟨L, Nat.lt_succ_self L⟩)
                    (prunedPerturbedMLP (candInitFromEven d (fun ℓ ↦ k₁ ℓ + k₂ ℓ) V) S Y
                      (vecCast (candWidths_even d (fun ℓ ↦ k₁ ℓ + k₂ ℓ)
                        ⟨0, Nat.zero_lt_succ L⟩).symm x)))) ''
                {x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ | vecTwoNorm x ≤ 1}) < η} := by
  let k₁ : Fin 2 → ℕ := fun _ ↦ 2100
  let k₂ : Fin 2 → ℕ := fun _ ↦ 400
  have hd : ∀ ℓ : Fin 3, 1 ≤ probTargetWidths ℓ := fun ℓ ↦ by fin_cases ℓ <;> norm_num
  have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog16 : Real.log 16 < 3 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    push_cast
    linarith
  have hlog8 : Real.log 8 < 3 :=
    (Real.log_le_log (by norm_num) (by norm_num : (8 : ℝ) ≤ 16)).trans_lt hlog16
  have hlog74 : (3 / 7 : ℝ) ≤ Real.log (5 / 4 + (1 : ℝ) / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4 + 1 / 2)
    linarith
  have hk₁_ge : ∀ ℓ : Fin 2,
      288 * (Real.log ((probTargetWidths ℓ.castSucc : ℝ) * (probTargetWidths ℓ.succ : ℝ) *
        (2 : ℕ) / (1 / 2 : ℝ)) / Real.log (5 / 4 + (1 : ℝ) / 2)) ≤ (k₁ ℓ : ℝ) := fun ℓ ↦ by
    have hlog_pos : 0 < Real.log (5 / 4 + (1 : ℝ) / 2) := by linarith
    fin_cases ℓ
    · dsimp only
      have hnum : ((probTargetWidths (⟨0, by omega⟩ : Fin 2).castSucc : ℝ) *
          (probTargetWidths (⟨0, by omega⟩ : Fin 2).succ : ℝ) * (2 : ℕ) / (1 / 2 : ℝ)) = 16 := by
        simp [probTargetWidths]; norm_num
      rw [hnum]
      have hdiv : Real.log 16 / Real.log (5 / 4 + (1 : ℝ) / 2) ≤ 3 / (3 / 7) :=
        (div_le_div_of_nonneg_right hlog16.le hlog_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog74)
      have hcast : (k₁ ⟨0, by omega⟩ : ℝ) = 2100 := by simp [k₁]
      rw [hcast]; linarith
    · dsimp only
      have hnum : ((probTargetWidths (⟨1, by omega⟩ : Fin 2).castSucc : ℝ) *
          (probTargetWidths (⟨1, by omega⟩ : Fin 2).succ : ℝ) * (2 : ℕ) / (1 / 2 : ℝ)) = 8 := by
        simp [probTargetWidths]; norm_num
      rw [hnum]
      have hdiv : Real.log 8 / Real.log (5 / 4 + (1 : ℝ) / 2) ≤ 3 / (3 / 7) :=
        (div_le_div_of_nonneg_right hlog8.le hlog_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog74)
      have hcast : (k₁ ⟨1, by omega⟩ : ℝ) = 2100 := by simp [k₁]
      rw [hcast]; linarith
  have hk₂_ge : ∀ ℓ : Fin 2,
      256 * (Real.log ((probTargetWidths ℓ.castSucc : ℝ) * (probTargetWidths ℓ.succ : ℝ) *
        (2 : ℕ) / (1 / 2 : ℝ)) / (1 + (1 : ℝ))) ≤ (k₂ ℓ : ℝ) := fun ℓ ↦ by
    fin_cases ℓ
    · dsimp only
      have hnum : ((probTargetWidths (⟨0, by omega⟩ : Fin 2).castSucc : ℝ) *
          (probTargetWidths (⟨0, by omega⟩ : Fin 2).succ : ℝ) * (2 : ℕ) / (1 / 2 : ℝ)) = 16 := by
        simp [probTargetWidths]; norm_num
      rw [hnum]
      have hcast : (k₂ ⟨0, by omega⟩ : ℝ) = 400 := by simp [k₂]
      rw [hcast]; linarith
    · dsimp only
      have hnum : ((probTargetWidths (⟨1, by omega⟩ : Fin 2).castSucc : ℝ) *
          (probTargetWidths (⟨1, by omega⟩ : Fin 2).succ : ℝ) * (2 : ℕ) / (1 / 2 : ℝ)) = 8 := by
        simp [probTargetWidths]; norm_num
      rw [hnum]
      have hcast : (k₂ ⟨1, by omega⟩ : ℝ) = 400 := by simp [k₂]
      rw [hcast]; linarith
  have hprob_inf := strong_lth_prob_bound (L := 2) (by omega) probTargetWidths hd probWitnessW
    probWitness_targetAssump k₁ k₂ (ε := 1) (η := 1 / 2) zero_le_one le_rfl (by norm_num)
    (by norm_num) hk₁_ge hk₂_ge
  have hprob_two := strong_lth_twoNorm_prob_bound (L := 2) (by omega) probTargetWidths hd
    probWitnessW probWitness_targetTwoNormAssump k₁ k₂ (ε := 1) (η := 1 / 2) zero_le_one le_rfl
    (by norm_num) (by norm_num) hk₁_ge hk₂_ge
  have hlb_gt : (1 / 2 : ℝ) < 1 - ∑ ℓ : Fin 2,
      (probTargetWidths ℓ.castSucc : ℝ) * (probTargetWidths ℓ.succ : ℝ) *
        (Real.exp (-(k₂ ℓ : ℝ) * (1 + (1 : ℝ)) ^ 2 / (8 * (3 - 1) ^ 2)) +
          Real.exp (-(k₁ ℓ : ℝ) / 18)) := by
    have hexp1 : Real.exp (-(2100 : ℝ) / 18) ≤ 1 / 50 := by
      have h := exp_neg_le_inv_add_one (by norm_num : (0 : ℝ) ≤ 2100 / 18)
      rw [show -(2100 : ℝ) / 18 = -(2100 / 18 : ℝ) by ring]
      exact h.trans (by norm_num)
    have hexp2 : Real.exp (-(400 : ℝ) * (1 + (1 : ℝ)) ^ 2 / (8 * (3 - 1) ^ 2)) ≤ 1 / 50 := by
      have h := exp_neg_le_inv_add_one (by norm_num : (0 : ℝ) ≤ 50)
      rw [show -(400 : ℝ) * (1 + (1 : ℝ)) ^ 2 / (8 * (3 - 1) ^ 2) = -(50 : ℝ) by norm_num]
      exact h.trans (by norm_num)
    simp only [Fin.sum_univ_two, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
      Fin.succ_one_eq_two, probTargetWidths, k₁, k₂, Nat.cast_ofNat]
    linarith
  refine ⟨2, probTargetWidths, probWitnessW, k₁, k₂, 1, 1 / 2, rfl,
    probWitness_targetAssump, probWitness_targetTwoNormAssump, zero_le_one, le_rfl,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro ℓ; fin_cases ℓ <;> intro h
    · change probWitnessW0 = 0 at h
      have h00 := congrFun (congrFun h 0) 0
      simp [probWitnessW0, Matrix.of_apply] at h00
    · change probWitnessW1 = 0 at h
      have h00 := congrFun (congrFun h 0) 0
      simp [probWitnessW1, Matrix.of_apply] at h00
  · let e₀ : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
    let e₁ : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 0 else 1
    refine ⟨e₀, e₁, fun h ↦ ?_⟩
    have h0 := congrFun h 0
    simp only [targetMLP_def, targetMLPLayer_succ, targetMLPLayer_zero, Nat.reduceAdd,
      Nat.reduceEqDiff, ↓reduceIte] at h0
    change (probWitnessW1 *ᵥ reluVec (probWitnessW0 *ᵥ (e₀ + e₁))) 0 =
      (probWitnessW1 *ᵥ reluVec (probWitnessW0 *ᵥ e₀)) 0 +
      (probWitnessW1 *ᵥ reluVec (probWitnessW0 *ᵥ e₁)) 0 at h0
    simp only [probWitnessW0, probWitnessW1, e₀, e₁, mulVec_apply, dotProduct, Matrix.row_apply,
      reluVec_apply, relu_def, Fin.sum_univ_two, Pi.add_apply, Matrix.of_apply, Fin.isValue] at h0
    norm_num at h0
  · exact hlb_gt.trans_le (hprob_inf.trans (measureReal_mono fun _ ⟨S, Y, hY, _, hsup⟩ ↦
      ⟨S, Y, hY, hsup⟩))
  · exact hlb_gt.trans_le (hprob_two.trans (measureReal_mono fun _ ⟨S, Y, hY, _, hsup⟩ ↦
      ⟨S, Y, hY, hsup⟩))

end ProbabilisticNondegeneracyWitness

end Papers.arxiv_2210_16589

end
