module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Chen, Junfeng Fan, "SEEK: model
   extraction attack against hybrid secure inference protocols", arXiv:2209.06373,
   https://arxiv.org/abs/2209.06373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06373.Defs

import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intermediate Feature Extraction (`extract_feature`, Algorithm 2 & Maxpool-ReLU)
(`arXiv:2209.06373`)

Formalization of Section 4.1 (Algorithm 2 `\label{extract_feature}`, `main.tex:303-390`),
multi-index batched extraction (`main.tex:421`), Section 4.2 (maxpool-ReLU extraction,
`main.tex:392-405`), and Section 6 piecewise-linear activation extensions (`main.tex:552`) of
Si Chen and Junfeng Fan, *SEEK: model extraction attack against hybrid secure inference
protocols* (`arXiv:2209.06373`), proved under standard Lean axioms.

## Main definitions

- `HybridNet.extractFeature`: Algorithm 2 for standalone ReLU
  single-feature and uniform-batch feature extraction (`main.tex:340-390, 421`).
- `thresholdBisectStep`, `thresholdBisectIter`: 1D bisection boundary search for the safe-error
  threshold `η̄` (`main.tex:353-386`).
- `affectedOutputs`, `suppressOther`, `HybridNet.extractMaxPoolFeature`: Section 4.2
  maxpool-ReLU suppression and feature extraction (`main.tex:392-405`).
- `leakyReLU`, `relu6`: piecewise-linear activation generalizations (`main.tex:552`).

## Main results

- `relu_sign_test_iff`, `relu_neg_safe_error_iff`, `relu_pos_safe_error_iff`: exact pointwise
  safe-error characterizations of ReLU (`main.tex:307, 324, 351`).
- `HybridNet.relu_batch_safe_error_neg`, `HybridNet.relu_batch_safe_error_pos`: unconditional
  safe-error invariance at any depth in a general DAG `HybridNet`.
- `HybridNet.extractFeature_eq`, `HybridNet.extractFeature_single_eq`: exact recovery theorem
  for Algorithm 2 on arbitrary uniform batches and single coordinates.
- `thresholdBisectIter_error_le`: exact `2^{-k}` precision bound for 1D threshold bisection.
- `HybridNet.maxPoolReLU_suppression_post_eq`, `HybridNet.extractMaxPoolFeature_eq`: suppression
  reduction and exact extraction for maxpool-ReLU layers (`main.tex:398`).
- `leakyReLU_sign_test_iff`, `leakyReLU_neg_safe_error_iff`, `leakyReLU_pos_safe_error_iff`,
  `relu6_neg_safe_error_iff`, `relu6_mid_safe_error_iff`, `relu6_sat_safe_error_iff`: Section 6
  piecewise-linear extensions (`main.tex:552`).
-/

public section

namespace Papers.arxiv_2209_06373

/-! ### Pointwise ReLU safe-error identities (`main.tex:307, 324, 351`) -/

/-- Exact sign-test characterization for ReLU (`main.tex:351`):
shifting `y` by `-1` leaves `max 0 y` unchanged if and only if `y ≤ 0`. -/
theorem relu_sign_test_iff (y : ℝ) : max 0 (y - 1) = max 0 y ↔ y ≤ 0 := by
  constructor
  · intro h
    by_contra hy
    push Not at hy
    rw [max_eq_right (le_of_lt hy)] at h
    rcases le_total 0 (y - 1) with h1 | h1
    · rw [max_eq_right h1] at h; linarith
    · rw [max_eq_left h1] at h; linarith
  · intro hy
    rw [max_eq_left hy, max_eq_left (by linarith)]

/-- Exact safe-error characterization on the nonpositive branch `y ≤ 0` (`main.tex:307, 367`):
for `η ≥ 0`, `ReLU(y + η) = ReLU(y)` if and only if `η ≤ -y`. -/
theorem relu_neg_safe_error_iff {y η : ℝ} (hy : y ≤ 0) :
    max 0 (y + η) = max 0 y ↔ η ≤ -y := by
  rw [max_eq_left hy]
  constructor
  · intro h
    have hle : y + η ≤ 0 := by
      have := le_max_right 0 (y + η)
      linarith
    linarith
  · intro h
    exact max_eq_left (by linarith)

/-- Exact safe-error characterization on the positive branch `y > 0` (`main.tex:324, 386`):
for `η ∈ ℝ`, `ReLU(y - η) + η = ReLU(y)` if and only if `η ≤ y`. -/
theorem relu_pos_safe_error_iff {y η : ℝ} (hy : 0 < y) :
    max 0 (y - η) + η = max 0 y ↔ η ≤ y := by
  rw [max_eq_right (le_of_lt hy)]
  constructor
  · intro h
    have hle : 0 ≤ max 0 (y - η) := le_max_left 0 _
    linarith
  · intro h
    rw [max_eq_right (by linarith)]
    ring

private lemma sSup_nonneg_le_eq {a : ℝ} (ha : 0 ≤ a) :
    sSup { η : ℝ | 0 ≤ η ∧ η ≤ a } = a := by
  have hEq : { η : ℝ | 0 ≤ η ∧ η ≤ a } = Set.Icc 0 a := rfl
  rw [hEq]
  exact csSup_Icc ha

/-! ### Standalone ReLU and uniform-batch extraction (Algorithm 2, `main.tex:340-390, 421`) -/

namespace HybridNet

/-- Unconditional safe-error reduction on a standalone ReLU layer `ℓ`:
shifting `δy_ℓ` by `δ` on a batch `β` where every feature equals `μ` produces the exact same
post-activation map at layer `ℓ` as shifting `δz_ℓ` on the corresponding post-activation batch
`β'` by `max 0 (μ + δ) - max 0 μ`. -/
theorem relu_batch_shiftY_eq_shiftZ (N : HybridNet) (v : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) {hDim : N.preDim ℓ = N.postDim ℓ}
    (hact : N.activation ℓ = .relu hDim)
    (β : Finset (Fin (N.preDim ℓ))) {μ : ℝ}
    (hval : ∀ i ∈ β, N.evalPre v ℓ i + v.δy ℓ i = μ) (δ : ℝ) :
    N.evalPost (v + ShiftInput.ofDeltaYBatch ℓ β δ) ℓ =
      N.evalPost (v + ShiftInput.ofDeltaZBatch ℓ
        (β.map (Fin.castOrderIso hDim).toEmbedding) (max 0 (μ + δ) - max 0 μ)) ℓ := by
  set β' := β.map (Fin.castOrderIso hDim).toEmbedding
  rw [evalPost_eq, evalPost_eq]
  have hpreY : N.evalPre (v + ShiftInput.ofDeltaYBatch ℓ β δ) ℓ = N.evalPre v ℓ := by
    have := N.evalPre_add_layer_shifts v ℓ (fun i => if i ∈ β then δ else 0) 0
    rw [ShiftInput.ofDeltaZ_zero, add_zero, ← ShiftInput.ofDeltaYBatch_eq_ofDeltaY] at this
    exact this
  have hpreZ : N.evalPre (v + ShiftInput.ofDeltaZBatch ℓ β' (max 0 (μ + δ) - max 0 μ)) ℓ =
      N.evalPre v ℓ := by
    have := N.evalPre_add_layer_shifts v ℓ 0
      (fun j => if j ∈ β' then max 0 (μ + δ) - max 0 μ else 0)
    rw [ShiftInput.ofDeltaY_zero, add_zero, ← ShiftInput.ofDeltaZBatch_eq_ofDeltaZ] at this
    exact this
  rw [hpreY, hpreZ, hact]
  ext j
  simp only [Pi.add_apply, ShiftInput.add_δy, ShiftInput.add_δz,
    ShiftInput.ofDeltaYBatch_δy_self, ShiftInput.ofDeltaYBatch_δz,
    ShiftInput.ofDeltaZBatch_δy, ShiftInput.ofDeltaZBatch_δz_self,
    ActivationKind.apply_relu, add_zero]
  have hmem : j ∈ β' ↔ Fin.cast hDim.symm j ∈ β := by
    simp only [β', Finset.mem_map]
    constructor
    · rintro ⟨i, hi, heq⟩
      have hcast : Fin.cast hDim i = j := heq
      rw [← hcast]
      simpa using hi
    · intro h
      exact ⟨Fin.cast hDim.symm j, h, by change Fin.cast hDim (Fin.cast hDim.symm j) = j; simp⟩
  by_cases hj : Fin.cast hDim.symm j ∈ β
  · have hj' : j ∈ β' := hmem.mpr hj
    simp only [hj, hj', ↓reduceIte]
    have hμ : N.evalPre v ℓ (Fin.cast hDim.symm j) + v.δy ℓ (Fin.cast hDim.symm j) = μ :=
      hval _ hj
    have h1 : N.evalPre v ℓ (Fin.cast hDim.symm j) + (v.δy ℓ (Fin.cast hDim.symm j) + δ) =
        μ + δ := by linarith
    rw [h1, hμ]
    ring
  · have hj' : j ∉ β' := fun h => hj (hmem.mp h)
    simp only [hj, hj', ↓reduceIte, add_zero]

/-- Unconditional safe-error reduction for paired `(δy = -η, δz = +η)` shifts on a standalone
ReLU layer `ℓ`: produces the exact same `evalPost` at layer `ℓ` as shifting `δz_ℓ` on `β'` by
`max 0 (μ - η) + η - max 0 μ`. -/
theorem relu_batch_pairedShift_eq_shiftZ (N : HybridNet) (v : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) {hDim : N.preDim ℓ = N.postDim ℓ}
    (hact : N.activation ℓ = .relu hDim)
    (β : Finset (Fin (N.preDim ℓ))) {μ : ℝ}
    (hval : ∀ i ∈ β, N.evalPre v ℓ i + v.δy ℓ i = μ) (η : ℝ) :
    N.evalPost (v + ShiftInput.ofDeltaYBatch ℓ β (-η) +
        ShiftInput.ofDeltaZBatch ℓ (β.map (Fin.castOrderIso hDim).toEmbedding) η) ℓ =
      N.evalPost (v + ShiftInput.ofDeltaZBatch ℓ
        (β.map (Fin.castOrderIso hDim).toEmbedding) (max 0 (μ - η) + η - max 0 μ)) ℓ := by
  set β' := β.map (Fin.castOrderIso hDim).toEmbedding
  rw [evalPost_eq, evalPost_eq]
  have hpreYZ : N.evalPre (v + ShiftInput.ofDeltaYBatch ℓ β (-η) +
      ShiftInput.ofDeltaZBatch ℓ β' η) ℓ = N.evalPre v ℓ := by
    rw [ShiftInput.ofDeltaYBatch_eq_ofDeltaY, ShiftInput.ofDeltaZBatch_eq_ofDeltaZ]
    exact N.evalPre_add_layer_shifts v ℓ _ _
  have hpreZ : N.evalPre (v + ShiftInput.ofDeltaZBatch ℓ β' (max 0 (μ - η) + η - max 0 μ)) ℓ =
      N.evalPre v ℓ := by
    have := N.evalPre_add_layer_shifts v ℓ 0
      (fun j => if j ∈ β' then max 0 (μ - η) + η - max 0 μ else 0)
    rw [ShiftInput.ofDeltaY_zero, add_zero, ← ShiftInput.ofDeltaZBatch_eq_ofDeltaZ] at this
    exact this
  rw [hpreYZ, hpreZ, hact]
  ext j
  simp only [Pi.add_apply, ShiftInput.add_δy, ShiftInput.add_δz,
    ShiftInput.ofDeltaYBatch_δy_self, ShiftInput.ofDeltaYBatch_δz,
    ShiftInput.ofDeltaZBatch_δy, ShiftInput.ofDeltaZBatch_δz_self,
    ActivationKind.apply_relu, add_zero]
  have hmem : j ∈ β' ↔ Fin.cast hDim.symm j ∈ β := by
    simp only [β', Finset.mem_map]
    constructor
    · rintro ⟨i, hi, heq⟩
      have hcast : Fin.cast hDim i = j := heq
      rw [← hcast]
      simpa using hi
    · intro h
      exact ⟨Fin.cast hDim.symm j, h, by change Fin.cast hDim (Fin.cast hDim.symm j) = j; simp⟩
  by_cases hj : Fin.cast hDim.symm j ∈ β
  · have hj' : j ∈ β' := hmem.mpr hj
    simp only [hj, hj', ↓reduceIte]
    have hμ : N.evalPre v ℓ (Fin.cast hDim.symm j) + v.δy ℓ (Fin.cast hDim.symm j) = μ :=
      hval _ hj
    have h1 : N.evalPre v ℓ (Fin.cast hDim.symm j) + (v.δy ℓ (Fin.cast hDim.symm j) + -η) =
        μ - η := by linarith
    rw [h1, hμ]
    ring
  · have hj' : j ∉ β' := fun h => hj (hmem.mp h)
    simp only [hj, hj', ↓reduceIte, add_zero]

/-- Unconditional safe-error invariance on the nonpositive branch (`main.tex:307`):
when every feature in `β` has value `μ ≤ 0` and `δ ≤ -μ`, adding `ShiftInput.ofDeltaYBatch ℓ β δ`
preserves final logits, class label, and criticality regardless of network depth. -/
theorem relu_batch_safe_error_neg (N : HybridNet) (v : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) (hℓ : ℓ ≠ N.lastLayer)
    {hDim : N.preDim ℓ = N.postDim ℓ} (hact : N.activation ℓ = .relu hDim)
    (β : Finset (Fin (N.preDim ℓ))) {μ δ : ℝ}
    (hval : ∀ i ∈ β, N.evalPre v ℓ i + v.δy ℓ i = μ) (hμ : μ ≤ 0) (hδ : δ ≤ -μ) :
    N.evalLogits (v + ShiftInput.ofDeltaYBatch ℓ β δ) = N.evalLogits v := by
  have hpost : N.evalPost (v + ShiftInput.ofDeltaYBatch ℓ β δ) ℓ = N.evalPost v ℓ := by
    rw [N.relu_batch_shiftY_eq_shiftZ v ℓ hact β hval δ]
    have hzero_val : max 0 (μ + δ) - max 0 μ = 0 := by
      rw [(relu_neg_safe_error_iff hμ).mpr hδ, sub_self]
    rw [hzero_val, ShiftInput.ofDeltaZBatch_zero, add_zero]
  exact N.safe_error_invariance_logits ℓ hℓ (by simp)
    (fun k hk => by simp [hk]) (fun k _ => by simp) hpost

/-- Unconditional safe-error invariance on the positive branch (`main.tex:324`):
when every feature in `β` has value `μ > 0` and `η ≤ μ`, adding
`ShiftInput.ofDeltaYBatch ℓ β (-η) + ShiftInput.ofDeltaZBatch ℓ β' η` preserves final logits
identically regardless of network depth. -/
theorem relu_batch_safe_error_pos (N : HybridNet) (v : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) (hℓ : ℓ ≠ N.lastLayer)
    {hDim : N.preDim ℓ = N.postDim ℓ} (hact : N.activation ℓ = .relu hDim)
    (β : Finset (Fin (N.preDim ℓ))) {μ η : ℝ}
    (hval : ∀ i ∈ β, N.evalPre v ℓ i + v.δy ℓ i = μ) (hμ : 0 < μ) (hη : η ≤ μ) :
    N.evalLogits (v + ShiftInput.ofDeltaYBatch ℓ β (-η) +
      ShiftInput.ofDeltaZBatch ℓ (β.map (Fin.castOrderIso hDim).toEmbedding) η) =
      N.evalLogits v := by
  have hpost : N.evalPost (v + ShiftInput.ofDeltaYBatch ℓ β (-η) +
      ShiftInput.ofDeltaZBatch ℓ (β.map (Fin.castOrderIso hDim).toEmbedding) η) ℓ =
      N.evalPost v ℓ := by
    rw [N.relu_batch_pairedShift_eq_shiftZ v ℓ hact β hval η]
    have hzero_val : max 0 (μ - η) + η - max 0 μ = 0 := by
      rw [(relu_pos_safe_error_iff hμ).mpr hη, sub_self]
    rw [hzero_val, ShiftInput.ofDeltaZBatch_zero, add_zero]
  exact N.safe_error_invariance_logits ℓ hℓ (by simp)
    (fun k hk => by simp [hk]) (fun k hk => by simp [hk]) hpost

/-- Algorithm 2 (`\label{extract_feature}`, `main.tex:340-390, 421`):
extracts the common pre-activation feature value on batch `β` at a standalone ReLU layer `ℓ`
using the `-1` sign test followed by boundary search on `[0, ∞)`. -/
noncomputable def extractFeature (N : HybridNet) (v : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) (hDim : N.preDim ℓ = N.postDim ℓ)
    (β : Finset (Fin (N.preDim ℓ))) (c₁ c₂ : Fin N.numClasses) : ℝ :=
  let _ := Classical.propDecidable
  let β' := β.map (Fin.castOrderIso hDim).toEmbedding
  if N.IsCritical (v + ShiftInput.ofDeltaYBatch ℓ β (-1)) c₁ c₂ then
    -(sSup { η : ℝ | 0 ≤ η ∧ N.IsCritical (v + ShiftInput.ofDeltaYBatch ℓ β η) c₁ c₂ })
  else
    sSup { η : ℝ | 0 ≤ η ∧
      N.IsCritical (v + ShiftInput.ofDeltaYBatch ℓ β (-η) + ShiftInput.ofDeltaZBatch ℓ β' η)
        c₁ c₂ }

/-- **Exact Recovery Theorem for Algorithm 2 (`extract_feature`)** (`main.tex:340-390, 421`):
at a critical point `v` between `c₁` and `c₂`, if layer `ℓ ≠ ℓ_last` is a standalone ReLU layer,
every feature in batch `β` has value `μ`, and `β'` is locally criticality-sensitive, then
`extractFeature` recovers `μ` with zero error. -/
theorem extractFeature_eq (N : HybridNet) {v : ShiftInput N}
    {ℓ : Fin (N.numHidden + 1)} (hℓ : ℓ ≠ N.lastLayer)
    {hDim : N.preDim ℓ = N.postDim ℓ} (hact : N.activation ℓ = .relu hDim)
    {β : Finset (Fin (N.preDim ℓ))} {μ : ℝ}
    (hval : ∀ i ∈ β, N.evalPre v ℓ i + v.δy ℓ i = μ)
    {c₁ c₂ : Fin N.numClasses}
    (hcrit : N.IsCritical v c₁ c₂)
    (hsens : N.IsBatchSensitive v ℓ (β.map (Fin.castOrderIso hDim).toEmbedding) c₁ c₂) :
    N.extractFeature v ℓ hDim β c₁ c₂ = μ := by
  let β' := β.map (Fin.castOrderIso hDim).toEmbedding
  have hshiftY_iff : ∀ δ : ℝ,
      N.IsCritical (v + ShiftInput.ofDeltaYBatch ℓ β δ) c₁ c₂ ↔
        N.IsCritical (v + ShiftInput.ofDeltaZBatch ℓ β' (max 0 (μ + δ) - max 0 μ)) c₁ c₂ := by
    intro δ
    exact N.safe_error_invariance_isCritical ℓ hℓ (by simp)
      (fun k hk => by simp [hk]) (fun k hk => by simp [hk])
      (N.relu_batch_shiftY_eq_shiftZ v ℓ hact β hval δ)
  have hpaired_iff : ∀ η : ℝ,
      N.IsCritical (v + ShiftInput.ofDeltaYBatch ℓ β (-η) + ShiftInput.ofDeltaZBatch ℓ β' η)
        c₁ c₂ ↔
      N.IsCritical (v + ShiftInput.ofDeltaZBatch ℓ β' (max 0 (μ - η) + η - max 0 μ)) c₁ c₂ := by
    intro η
    exact N.safe_error_invariance_isCritical ℓ hℓ (by simp)
      (fun k hk => by simp [hk]) (fun k hk => by simp [hk])
      (N.relu_batch_pairedShift_eq_shiftZ v ℓ hact β hval η)
  have hsens' := (N.isBatchSensitive_iff v ℓ β' c₁ c₂).mp hsens
  have hsign : N.IsCritical (v + ShiftInput.ofDeltaYBatch ℓ β (-1)) c₁ c₂ ↔ μ ≤ 0 := by
    rw [hshiftY_iff (-1)]
    constructor
    · intro hc
      have h0 : max 0 (μ + -1) - max 0 μ = 0 := by
        by_contra hne
        exact hsens' _ hne hc
      exact (relu_sign_test_iff μ).mp (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0))
    · intro hμ
      have h0 : max 0 (μ + -1) - max 0 μ = 0 := by
        have := (relu_sign_test_iff μ).mpr hμ
        simpa [sub_eq_add_neg] using sub_eq_zero.mpr this
      rw [h0, ShiftInput.ofDeltaZBatch_zero, add_zero]
      exact hcrit
  classical
  simp only [extractFeature]
  by_cases hμ : μ ≤ 0
  · have hpos : N.IsCritical (v + ShiftInput.ofDeltaYBatch ℓ β (-1)) c₁ c₂ := hsign.mpr hμ
    simp only [hpos, ↓reduceIte]
    have hset : { η : ℝ | 0 ≤ η ∧ N.IsCritical (v + ShiftInput.ofDeltaYBatch ℓ β η) c₁ c₂ } =
        { η : ℝ | 0 ≤ η ∧ η ≤ -μ } := by
      ext η
      simp only [Set.mem_ofPred_eq, hshiftY_iff η]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hc
        have h0 : max 0 (μ + η) - max 0 μ = 0 := by
          by_contra hne
          exact hsens' _ hne hc
        exact (relu_neg_safe_error_iff hμ).mp (sub_eq_zero.mp h0)
      · intro hη
        rw [sub_eq_zero.mpr ((relu_neg_safe_error_iff hμ).mpr hη),
          ShiftInput.ofDeltaZBatch_zero, add_zero]
        exact hcrit
    rw [hset, sSup_nonneg_le_eq (by linarith)]
    ring
  · push Not at hμ
    have hneg : ¬ N.IsCritical (v + ShiftInput.ofDeltaYBatch ℓ β (-1)) c₁ c₂ :=
      mt hsign.mp (not_le_of_gt hμ)
    simp only [hneg, ↓reduceIte]
    have hset : { η : ℝ | 0 ≤ η ∧
        N.IsCritical (v + ShiftInput.ofDeltaYBatch ℓ β (-η) + ShiftInput.ofDeltaZBatch ℓ β' η)
          c₁ c₂ } = { η : ℝ | 0 ≤ η ∧ η ≤ μ } := by
      ext η
      simp only [Set.mem_ofPred_eq, hpaired_iff η]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hc
        have h0 : max 0 (μ - η) + η - max 0 μ = 0 := by
          by_contra hne
          exact hsens' _ hne hc
        exact (relu_pos_safe_error_iff hμ).mp (sub_eq_zero.mp h0)
      · intro hη
        rw [sub_eq_zero.mpr ((relu_pos_safe_error_iff hμ).mpr hη),
          ShiftInput.ofDeltaZBatch_zero, add_zero]
        exact hcrit
    rw [hset, sSup_nonneg_le_eq (le_of_lt hμ)]

/-- Single-coordinate specialization of Algorithm 2 (`main.tex:346-389`):
extracts `y*_{ℓ, i} = evalPre v ℓ i + v.δy ℓ i` at a single standalone ReLU neuron `i`. -/
theorem extractFeature_single_eq (N : HybridNet) {v : ShiftInput N}
    {ℓ : Fin (N.numHidden + 1)} (hℓ : ℓ ≠ N.lastLayer)
    {hDim : N.preDim ℓ = N.postDim ℓ} (hact : N.activation ℓ = .relu hDim)
    (i : Fin (N.preDim ℓ)) {c₁ c₂ : Fin N.numClasses}
    (hcrit : N.IsCritical v c₁ c₂)
    (hsens : N.IsBatchSensitive v ℓ {Fin.cast hDim i} c₁ c₂) :
    N.extractFeature v ℓ hDim {i} c₁ c₂ = N.evalPre v ℓ i + v.δy ℓ i := by
  have hmap : ({i} : Finset (Fin (N.preDim ℓ))).map (Fin.castOrderIso hDim).toEmbedding =
      {Fin.cast hDim i} := by
    simp [Fin.castOrderIso]
  exact N.extractFeature_eq hℓ hact (fun r hr => by rw [Finset.mem_singleton.mp hr])
    hcrit (hmap ▸ hsens)

end HybridNet

/-! ### 1D threshold bisection precision & query bound (`main.tex:353-386`) -/

/-- One step of 1D bisection searching for a safe-error threshold `η̄` (`main.tex:359-365`). -/
noncomputable def thresholdBisectStep (P : ℝ → Prop) (iv : ℝ × ℝ) : ℝ × ℝ :=
  let _ := Classical.propDecidable
  let mid := (iv.1 + iv.2) / 2
  if P mid then (mid, iv.2) else (iv.1, mid)

/-- `k` iterations of 1D threshold bisection starting from bracket `(a, b)`. -/
noncomputable def thresholdBisectIter (P : ℝ → Prop) (iv : ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  (thresholdBisectStep P)^[k] iv

/-- **1D Threshold Bisection Precision Bound** (`main.tex:359-384`):
if `P η ↔ η ≤ θ` on `[a, b]` with `a ≤ θ ≤ b`, then after `k` queries of `P` the bracket
`(a_k, b_k)` satisfies `a_k ≤ θ ≤ b_k` and `b_k - a_k = (b - a) / 2^k`, so both endpoints
approximate `θ` to within `(b - a) / 2^k`. -/
theorem thresholdBisectIter_error_le {P : ℝ → Prop} {θ a b : ℝ}
    (hP : ∀ η, a ≤ η → η ≤ b → (P η ↔ η ≤ θ)) (ha : a ≤ θ) (hb : θ ≤ b) (k : ℕ) :
    let iv := thresholdBisectIter P (a, b) k
    a ≤ iv.1 ∧ iv.1 ≤ θ ∧ θ ≤ iv.2 ∧ iv.2 ≤ b ∧ iv.2 - iv.1 = (b - a) / 2 ^ k ∧
      |iv.1 - θ| ≤ (b - a) / 2 ^ k ∧ |iv.2 - θ| ≤ (b - a) / 2 ^ k := by
  have hinv : ∀ k,
      let iv := thresholdBisectIter P (a, b) k
      a ≤ iv.1 ∧ iv.1 ≤ θ ∧ θ ≤ iv.2 ∧ iv.2 ≤ b ∧ iv.2 - iv.1 = (b - a) / 2 ^ k := by
    intro k
    induction k with
    | zero =>
      simp [thresholdBisectIter, ha, hb]
    | succ k ih =>
      have hnext : thresholdBisectIter P (a, b) (k + 1) =
          thresholdBisectStep P (thresholdBisectIter P (a, b) k) :=
        Function.iterate_succ_apply' (thresholdBisectStep P) k (a, b)
      rw [hnext]
      obtain ⟨ha1, h1θ, hθ2, h2b, hlen⟩ := ih
      classical
      simp only [thresholdBisectStep]
      set m := ((thresholdBisectIter P (a, b) k).1 + (thresholdBisectIter P (a, b) k).2) / 2
        with hm_def
      have hma : a ≤ m := by linarith [hm_def]
      have hmb : m ≤ b := by linarith [hm_def]
      split_ifs with hm
      · have hmθ : m ≤ θ := (hP m hma hmb).mp hm
        refine ⟨hma, hmθ, hθ2, h2b, ?_⟩
        calc
          (thresholdBisectIter P (a, b) k).2 - m
            = ((thresholdBisectIter P (a, b) k).2 - (thresholdBisectIter P (a, b) k).1) / 2 := by
              ring
          _ = ((b - a) / 2 ^ k) / 2 := by rw [hlen]
          _ = (b - a) / 2 ^ (k + 1) := by rw [div_div, pow_succ]
      · have hθm : θ ≤ m := le_of_lt (not_le.mp (mt (hP m hma hmb).mpr hm))
        refine ⟨ha1, h1θ, hθm, hmb, ?_⟩
        calc
          m - (thresholdBisectIter P (a, b) k).1
            = ((thresholdBisectIter P (a, b) k).2 - (thresholdBisectIter P (a, b) k).1) / 2 := by
              ring
          _ = ((b - a) / 2 ^ k) / 2 := by rw [hlen]
          _ = (b - a) / 2 ^ (k + 1) := by rw [div_div, pow_succ]
  obtain ⟨ha1, h1θ, hθ2, h2b, hlen⟩ := hinv k
  refine ⟨ha1, h1θ, hθ2, h2b, hlen, ?_, ?_⟩
  · rw [abs_sub_le_iff]; constructor <;> linarith
  · rw [abs_sub_le_iff]; constructor <;> linarith

/-! ### Section 4.2: Extraction of maxpool-ReLU layer inputs (`main.tex:392-405`) -/

/-- Set `Z_{ℓ, i}` of maxpool output indices whose pooling window contains input index `i`
(`main.tex:398`). -/
def affectedOutputs {n m : ℕ} (window : Fin m → Finset (Fin n)) (i : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter fun k => i ∈ window k

/-- Membership characterization for `affectedOutputs`. -/
@[simp]
theorem mem_affectedOutputs {n m : ℕ} (window : Fin m → Finset (Fin n)) (i : Fin n) (k : Fin m) :
    k ∈ affectedOutputs window i ↔ i ∈ window k := by
  simp [affectedOutputs]

/-- Suppression shift subtracting `C` from every feature `r ≠ i` while leaving coordinate `i`
unchanged (`main.tex:398`, Figure `maxpool_relu`). -/
def suppressOther {n : ℕ} (i : Fin n) (C : ℝ) : Fin n → ℝ :=
  fun r => if r = i then 0 else -C

/-- `suppressOther` leaves the target feature `i` unshifted. -/
@[simp]
theorem suppressOther_self {n : ℕ} (i : Fin n) (C : ℝ) :
    suppressOther i C i = 0 := by
  simp [suppressOther]

/-- `suppressOther` shifts every feature `r ≠ i` by `-C`. -/
@[simp]
theorem suppressOther_of_ne {n : ℕ} {i r : Fin n} (C : ℝ) (h : r ≠ i) :
    suppressOther i C r = -C := by
  simp [suppressOther, h]

namespace HybridNet

/-- **Maxpool-ReLU Suppression Reduction Theorem** (`main.tex:398`):
adding a large negative shift `-C` to all features `r ≠ i` of a maxpool-ReLU layer `ℓ`
(such that `(evalPre v ℓ r + v.δy ℓ r) - C ≤ 0` for all `r ≠ i`) collapses the maxpool-ReLU
output to `0` outside `Z_{ℓ, i} = affectedOutputs window i` and to `max 0 (y_{ℓ, i} + δy_val)`
inside `Z_{ℓ, i}`, for every scalar shifts `δy_val, δz_val : ℝ`. -/
theorem maxPoolReLU_suppression_post_eq (N : HybridNet) (v : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) {window : Fin (N.postDim ℓ) → Finset (Fin (N.preDim ℓ))}
    {hNonempty : ∀ k, (window k).Nonempty}
    (hact : N.activation ℓ = .maxPool window hNonempty)
    (i : Fin (N.preDim ℓ)) {C : ℝ}
    (hC : ∀ r, r ≠ i → N.evalPre v ℓ r + v.δy ℓ r - C ≤ 0)
    (δy_val δz_val : ℝ) :
    let vSupp := v + ShiftInput.ofDeltaY ℓ (suppressOther i C)
    let v' := vSupp + ShiftInput.ofDeltaYCoord ℓ i δy_val +
      ShiftInput.ofDeltaZBatch ℓ (affectedOutputs window i) δz_val
    ∀ k : Fin (N.postDim ℓ),
      N.evalPost v' ℓ k =
        if k ∈ affectedOutputs window i then
          max 0 (N.evalPre v ℓ i + v.δy ℓ i + δy_val) + (v.δz ℓ k + δz_val)
        else
          v.δz ℓ k := by
  intro vSupp v' k
  have hpre : N.evalPre v' ℓ = N.evalPre v ℓ := by
    apply N.evalPre_congr_lt (by simp [v', vSupp]) ℓ
    · intro j hj; simp [v', vSupp, ne_of_lt hj]
    · intro j hj; simp [v', vSupp, ne_of_lt hj]
  rw [evalPost_eq, hpre, hact]
  simp only [Pi.add_apply, ActivationKind.apply_maxPool]
  have hy_other : ∀ r, r ≠ i → (N.evalPre v ℓ + v'.δy ℓ) r ≤ 0 := by
    intro r hri
    simp only [v', vSupp, Pi.add_apply, ShiftInput.add_δy, ShiftInput.ofDeltaY_δy_self,
      ShiftInput.ofDeltaYCoord_δy_self_apply, ShiftInput.ofDeltaZBatch_δy,
      add_zero, suppressOther, hri, ↓reduceIte]
    linarith [hC r hri]
  have hy_i : (N.evalPre v ℓ + v'.δy ℓ) i = N.evalPre v ℓ i + v.δy ℓ i + δy_val := by
    simp only [v', vSupp, Pi.add_apply, ShiftInput.add_δy, ShiftInput.ofDeltaY_δy_self,
      ShiftInput.ofDeltaYCoord_δy_self_apply, ShiftInput.ofDeltaZBatch_δy,
      add_zero, suppressOther, ↓reduceIte]
    ring
  by_cases hk : k ∈ affectedOutputs window i
  · have hi : i ∈ window k := (Finset.mem_filter.mp hk).2
    have hpool := maxPoolReLU_eq_relu_of_other_nonpos window hNonempty hi
      (fun r _ hri => hy_other r hri)
    simp only [hk, ↓reduceIte, hpool, hy_i]
    simp only [v', vSupp, ShiftInput.add_δz, ShiftInput.ofDeltaY_δz, ShiftInput.ofDeltaYCoord_δz,
      ShiftInput.ofDeltaZBatch_δz_self, Pi.add_apply, add_zero, hk, ↓reduceIte]
  · have hi : i ∉ window k := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    have hpool := maxPoolReLU_eq_zero_of_nonpos window hNonempty
      (fun r hr => hy_other r (fun h => hi (h ▸ hr)))
    simp only [hk, ↓reduceIte, hpool, zero_add]
    simp only [v', vSupp, ShiftInput.add_δz, ShiftInput.ofDeltaY_δz, ShiftInput.ofDeltaYCoord_δz,
      ShiftInput.ofDeltaZBatch_δz_self, Pi.add_apply, add_zero, hk, ↓reduceIte]

/-- Maxpool-ReLU extraction routine (`main.tex:398`):
runs Algorithm 2 with `δy_{ℓ, i}` on the single input feature `i` and `δz_{ℓ, Z_{ℓ, i}}` on the
affected output set `Z_{ℓ, i} = affectedOutputs window i`. -/
noncomputable def extractMaxPoolFeature (N : HybridNet) (v : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) (window : Fin (N.postDim ℓ) → Finset (Fin (N.preDim ℓ)))
    (i : Fin (N.preDim ℓ)) (c₁ c₂ : Fin N.numClasses) : ℝ :=
  let _ := Classical.propDecidable
  let Z := affectedOutputs window i
  if N.IsCritical (v + ShiftInput.ofDeltaYCoord ℓ i (-1)) c₁ c₂ then
    -(sSup { η : ℝ | 0 ≤ η ∧ N.IsCritical (v + ShiftInput.ofDeltaYCoord ℓ i η) c₁ c₂ })
  else
    sSup { η : ℝ | 0 ≤ η ∧
      N.IsCritical (v + ShiftInput.ofDeltaYCoord ℓ i (-η) + ShiftInput.ofDeltaZBatch ℓ Z η)
        c₁ c₂ }

/-- **Exact Recovery Theorem for Maxpool-ReLU Feature Extraction** (`main.tex:392-405`):
at a critical point `v` where all other input features `r ≠ i` at maxpool-ReLU layer `ℓ ≠ ℓ_last`
have been suppressed nonpositive (`evalPre v ℓ r + v.δy ℓ r ≤ 0`), under criticality sensitivity
of `Z_{ℓ, i} = affectedOutputs window i`, `extractMaxPoolFeature` recovers
`y*_{ℓ, i} = evalPre v ℓ i + v.δy ℓ i` exactly. -/
theorem extractMaxPoolFeature_eq (N : HybridNet) {v : ShiftInput N}
    {ℓ : Fin (N.numHidden + 1)} (hℓ : ℓ ≠ N.lastLayer)
    {window : Fin (N.postDim ℓ) → Finset (Fin (N.preDim ℓ))}
    {hNonempty : ∀ k, (window k).Nonempty}
    (hact : N.activation ℓ = .maxPool window hNonempty)
    (i : Fin (N.preDim ℓ))
    (hsupp : ∀ r, r ≠ i → N.evalPre v ℓ r + v.δy ℓ r ≤ 0)
    {c₁ c₂ : Fin N.numClasses}
    (hcrit : N.IsCritical v c₁ c₂)
    (hsens : N.IsBatchSensitive v ℓ (affectedOutputs window i) c₁ c₂) :
    N.extractMaxPoolFeature v ℓ window i c₁ c₂ = N.evalPre v ℓ i + v.δy ℓ i := by
  let Z := affectedOutputs window i
  set μ := N.evalPre v ℓ i + v.δy ℓ i
  have hC0 : ∀ r, r ≠ i → N.evalPre v ℓ r + v.δy ℓ r - 0 ≤ 0 := fun r hr => by
    simpa using hsupp r hr
  have hsupp0 : ShiftInput.ofDeltaY (N := N) ℓ (suppressOther i 0) = 0 := by
    have hs0 : suppressOther i (0 : ℝ) = 0 := by
      ext r; simp [suppressOther]
    rw [hs0, ShiftInput.ofDeltaY_zero]
  have hpost_gen : ∀ δy_val δz_val : ℝ,
      N.evalPost (v + ShiftInput.ofDeltaYCoord ℓ i δy_val +
        ShiftInput.ofDeltaZBatch ℓ Z δz_val) ℓ =
      N.evalPost (v + ShiftInput.ofDeltaZBatch ℓ Z
        (max 0 (μ + δy_val) + δz_val - max 0 μ)) ℓ := by
    intro δy_val δz_val
    ext k
    have h1 := N.maxPoolReLU_suppression_post_eq v ℓ hact i hC0 δy_val δz_val k
    have h2 := N.maxPoolReLU_suppression_post_eq v ℓ hact i hC0 0
      (max 0 (μ + δy_val) + δz_val - max 0 μ) k
    simp only [hsupp0, add_zero, ShiftInput.ofDeltaYCoord_zero] at h1 h2
    rw [h1, h2]
    split_ifs <;> ring
  have hshiftY_iff : ∀ δ : ℝ,
      N.IsCritical (v + ShiftInput.ofDeltaYCoord ℓ i δ) c₁ c₂ ↔
        N.IsCritical (v + ShiftInput.ofDeltaZBatch ℓ Z (max 0 (μ + δ) - max 0 μ)) c₁ c₂ := by
    intro δ
    have hpost := hpost_gen δ 0
    simp only [ShiftInput.ofDeltaZBatch_zero, add_zero] at hpost
    exact N.safe_error_invariance_isCritical ℓ hℓ (by simp)
      (fun k hk => by simp [hk]) (fun k hk => by simp [hk]) hpost
  have hpaired_iff : ∀ η : ℝ,
      N.IsCritical (v + ShiftInput.ofDeltaYCoord ℓ i (-η) +
        ShiftInput.ofDeltaZBatch ℓ Z η) c₁ c₂ ↔
      N.IsCritical (v + ShiftInput.ofDeltaZBatch ℓ Z (max 0 (μ - η) + η - max 0 μ)) c₁ c₂ := by
    intro η
    have hpost := hpost_gen (-η) η
    have hsub : μ + -η = μ - η := by ring
    rw [hsub] at hpost
    exact N.safe_error_invariance_isCritical ℓ hℓ (by simp)
      (fun k hk => by simp [hk]) (fun k hk => by simp [hk]) hpost
  have hsens' := (N.isBatchSensitive_iff v ℓ Z c₁ c₂).mp hsens
  have hsign : N.IsCritical (v + ShiftInput.ofDeltaYCoord ℓ i (-1)) c₁ c₂ ↔ μ ≤ 0 := by
    rw [hshiftY_iff (-1)]
    constructor
    · intro hc
      have h0 : max 0 (μ + -1) - max 0 μ = 0 := by
        by_contra hne
        exact hsens' _ hne hc
      exact (relu_sign_test_iff μ).mp (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0))
    · intro hμ
      have h0 : max 0 (μ + -1) - max 0 μ = 0 := by
        have := (relu_sign_test_iff μ).mpr hμ
        simpa [sub_eq_add_neg] using sub_eq_zero.mpr this
      rw [h0, ShiftInput.ofDeltaZBatch_zero, add_zero]
      exact hcrit
  classical
  simp only [extractMaxPoolFeature]
  by_cases hμ : μ ≤ 0
  · have hpos : N.IsCritical (v + ShiftInput.ofDeltaYCoord ℓ i (-1)) c₁ c₂ := hsign.mpr hμ
    simp only [hpos, ↓reduceIte]
    have hset : { η : ℝ | 0 ≤ η ∧ N.IsCritical (v + ShiftInput.ofDeltaYCoord ℓ i η) c₁ c₂ } =
        { η : ℝ | 0 ≤ η ∧ η ≤ -μ } := by
      ext η
      simp only [Set.mem_ofPred_eq, hshiftY_iff η]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hc
        have h0 : max 0 (μ + η) - max 0 μ = 0 := by
          by_contra hne
          exact hsens' _ hne hc
        exact (relu_neg_safe_error_iff hμ).mp (sub_eq_zero.mp h0)
      · intro hη
        rw [sub_eq_zero.mpr ((relu_neg_safe_error_iff hμ).mpr hη),
          ShiftInput.ofDeltaZBatch_zero, add_zero]
        exact hcrit
    rw [hset, sSup_nonneg_le_eq (by linarith)]
    ring
  · push Not at hμ
    have hneg : ¬ N.IsCritical (v + ShiftInput.ofDeltaYCoord ℓ i (-1)) c₁ c₂ :=
      mt hsign.mp (not_le_of_gt hμ)
    simp only [hneg, ↓reduceIte]
    have hset : { η : ℝ | 0 ≤ η ∧
        N.IsCritical (v + ShiftInput.ofDeltaYCoord ℓ i (-η) + ShiftInput.ofDeltaZBatch ℓ Z η)
          c₁ c₂ } = { η : ℝ | 0 ≤ η ∧ η ≤ μ } := by
      ext η
      simp only [Set.mem_ofPred_eq, hpaired_iff η]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hc
        have h0 : max 0 (μ - η) + η - max 0 μ = 0 := by
          by_contra hne
          exact hsens' _ hne hc
        exact (relu_pos_safe_error_iff hμ).mp (sub_eq_zero.mp h0)
      · intro hη
        rw [sub_eq_zero.mpr ((relu_pos_safe_error_iff hμ).mpr hη),
          ShiftInput.ofDeltaZBatch_zero, add_zero]
        exact hcrit
    rw [hset, sSup_nonneg_le_eq (le_of_lt hμ)]

end HybridNet

/-! ### Section 6: Generalizations to Leaky ReLU and ReLU6 (`main.tex:552`) -/

/-- Leaky ReLU activation with negative slope `α` (`main.tex:552`). -/
noncomputable def leakyReLU (α y : ℝ) : ℝ :=
  if 0 ≤ y then y else α * y

/-- ReLU6 activation `min 6 (max 0 y)` (`main.tex:552`). -/
def relu6 (y : ℝ) : ℝ :=
  min 6 (max 0 y)

/-- Sign-test characterization for Leaky ReLU (`α ≠ 1`, `main.tex:552`):
`leakyReLU α (y - 1) + α = leakyReLU α y` holds if and only if `y ≤ 0`. -/
theorem leakyReLU_sign_test_iff {α : ℝ} (hα : α ≠ 1) (y : ℝ) :
    leakyReLU α (y - 1) + α = leakyReLU α y ↔ y ≤ 0 := by
  simp only [leakyReLU]
  constructor
  · intro h
    by_contra hy
    push Not at hy
    have hyle : (0 : ℝ) ≤ y := le_of_lt hy
    simp only [hyle, ↓reduceIte] at h
    split_ifs at h with h1
    · exact hα (by linarith)
    · have : (1 - α) * y = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact hα (by linarith)
      · linarith
  · intro hy
    have h1 : ¬ (0 : ℝ) ≤ y - 1 := by linarith
    by_cases hy0 : y = 0
    · subst hy0
      simp only [h1, le_refl, ↓reduceIte]
      ring
    · have h2 : ¬ (0 : ℝ) ≤ y := fun h => hy0 (le_antisymm hy h)
      simp only [h1, h2, ↓reduceIte]
      ring

/-- Safe-error characterization for Leaky ReLU on the nonpositive branch (`α ≠ 1`, `y ≤ 0`):
for `η ≥ 0`, `leakyReLU α (y + η) - α * η = leakyReLU α y` if and only if `η ≤ -y`. -/
theorem leakyReLU_neg_safe_error_iff {α y η : ℝ} (hα : α ≠ 1) (hy : y ≤ 0) :
    leakyReLU α (y + η) - α * η = leakyReLU α y ↔ η ≤ -y := by
  simp only [leakyReLU]
  have hy_val : (if 0 ≤ y then y else α * y) = α * y := by
    split_ifs with h
    · have : y = 0 := le_antisymm hy h
      subst this; ring
    · rfl
  rw [hy_val]
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hpos : (0 : ℝ) ≤ y + η := by linarith
    simp only [hpos, ↓reduceIte] at h
    have : (1 - α) * (y + η) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact hα (by linarith)
    · linarith
  · intro hη
    split_ifs with h
    · have hsum : η = -y := by linarith
      subst hsum
      ring
    · ring

/-- Safe-error characterization for Leaky ReLU on the positive branch (`α ≠ 1`, `y > 0`):
`leakyReLU α (y - η) + η = leakyReLU α y` if and only if `η ≤ y`. -/
theorem leakyReLU_pos_safe_error_iff {α y η : ℝ} (hα : α ≠ 1) (hy : 0 < y) :
    leakyReLU α (y - η) + η = leakyReLU α y ↔ η ≤ y := by
  have hyle : (0 : ℝ) ≤ y := le_of_lt hy
  simp only [leakyReLU, hyle, ↓reduceIte]
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hneg : ¬ (0 : ℝ) ≤ y - η := by linarith
    simp only [hneg, ↓reduceIte] at h
    have : (α - 1) * (y - η) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact hα (by linarith)
    · linarith
  · intro hη
    have hpos : (0 : ℝ) ≤ y - η := by linarith
    simp only [hpos, ↓reduceIte]
    ring

/-- Safe-error characterization for ReLU6 on the nonpositive branch (`y ≤ 0`, `main.tex:552`). -/
theorem relu6_neg_safe_error_iff {y η : ℝ} (hy : y ≤ 0) :
    relu6 (y + η) = relu6 y ↔ η ≤ -y := by
  simp only [relu6, max_eq_left hy]
  rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 6)]
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hpos : 0 < min 6 (max 0 (y + η)) :=
      lt_min (by norm_num) (lt_max_of_lt_right (by linarith))
    linarith
  · intro hη
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]

/-- Safe-error characterization for ReLU6 on the active linear branch (`0 < y < 6`). -/
theorem relu6_mid_safe_error_iff {y η : ℝ} (hy0 : 0 < y) (hy6 : y < 6) (hη : 0 ≤ η) :
    relu6 (y - η) + η = relu6 y ↔ η ≤ y := by
  simp only [relu6]
  rw [max_eq_right (le_of_lt hy0), min_eq_right (le_of_lt hy6)]
  constructor
  · intro h
    have hnonneg : 0 ≤ min 6 (max 0 (y - η)) := le_min (by norm_num) (le_max_left 0 _)
    linarith
  · intro hle
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    ring

/-- Safe-error characterization for ReLU6 on the upper saturated branch (`y ≥ 6`). -/
theorem relu6_sat_safe_error_iff {y η : ℝ} (hy : 6 ≤ y) :
    relu6 (y - η) = relu6 y ↔ η ≤ y - 6 := by
  simp only [relu6]
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ y), min_eq_left hy]
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hlt : min 6 (max 0 (y - η)) < 6 :=
      min_lt_of_right_lt (max_lt (by norm_num) (by linarith))
    linarith
  · intro hη
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]

end Papers.arxiv_2209_06373
