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

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
public import Papers.arxiv_2209_06373.Defs
public import TauCeti.Geometry.Neuromanifold.Basic
public import TauCeti.Geometry.Neuromanifold.Dense

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hybrid Secure Inference Protocol, Malleation & Criticality Tests (`arXiv:2209.06373`)

Formalization of Sections 2, 3, and 4.1 (criticality testing) of Si Chen and Junfeng Fan,
*SEEK: model extraction attack against hybrid secure inference protocols* (`arXiv:2209.06373`),
proved under standard Lean axioms.

## Main definitions

- `malleateClientShare`: malicious client additive shift on 2-party additive secret shares
  (`main.tex:175-178`).
- `scaleTwoLayerParams`: positive neuron-rescaling transformation on a 2-layer ReLU
  `TauCeti.Neuromanifold.MLPSpec` (`main.tex:68-69`).

## Main results

- `merge_linear_layers`: composition of two `TauCeti.Neuromanifold.dense` layers is a single
  linear layer (`main.tex:119`).
- `honest_mask_reconstruct`, `malicious_shift_reconstruct`, `server_view_uniform_of_mask`:
  2-party additive secret-sharing correctness, malicious additive shift `y + δ`, and uniform
  server-view indistinguishability via `Cslib.Crypto.Protocols.SecretSharing` (`main.tex:175-178`).
- `plaintext_relu_scaling_symmetry`, `plaintext_exact_extraction_impossible`: inherent positive
  scaling symmetry of plaintext ReLU networks in `TauCeti.Neuromanifold.parameterSetoid`
  (`main.tex:68-69`).
- `HybridNet.criticality_test_sound`, `HybridNet.criticality_test_margin`,
  `HybridNet.forall_criticality_test_iff_weak_critical`, and
  `criticality_test_three_way_tie_counterexample`: soundness, quantitative margin bound, exact
  weak-criticality equivalence, and 3-way tie boundary of the two-query criticality test
  (`main.tex:195-202, 326-334`).
-/

public section

namespace Papers.arxiv_2209_06373

open TauCeti.Neuromanifold
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF
open scoped Matrix

/-! ### Merging consecutive linear layers (`main.tex:119-125`) -/

/-- Consecutive linear layers `y₁ = w₁ x + b₁` and `y₂ = w₂ y₁ + b₂` merge into a single
`TauCeti.Neuromanifold.dense` linear layer `y₂ = (w₂ * w₁) x + (w₂ b₁ + b₂)`
(`main.tex:119`). -/
theorem merge_linear_layers {ι κ ο : Type*} [Fintype ι] [Fintype κ]
    (w₁ : Matrix κ ι ℝ) (b₁ : κ → ℝ) (w₂ : Matrix ο κ ℝ) (b₂ : ο → ℝ) (x : ι → ℝ) :
    dense (w₂, b₂) (dense (w₁, b₁) x) = dense (w₂ * w₁, w₂.mulVec b₁ + b₂) x := by
  simp only [dense_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-! ### 2-party HE-MPC additive secret-sharing malleation (`main.tex:171-178`) -/

/-- Malicious client share malleation in 2-party additive secret sharing (`Fin 2`): party `0`
(the server) keeps its mask share `s 0`, while party `1` (the malicious client) adds `δ` to its
share `s 1` (`main.tex:177`). -/
def malleateClientShare {G : Type*} [AddCommGroup G] (s : Fin 2 → G) (δ : G) : Fin 2 → G :=
  fun j => if j = 1 then s j + δ else s j

/-- Honest 2-party masking/reconstruction recovers the intermediate feature `y` exactly
(`main.tex:175`), directly invoking
`Cslib.Crypto.Protocols.SecretSharing.additiveReconstruct_share`. -/
theorem honest_mask_reconstruct {G : Type*} [AddCommGroup G] (r y : G) :
    additiveReconstruct (Finset.univ : Finset (Fin 2))
      (fun j => additiveShare (fun _ : Fin 1 => r) y j.1) = y :=
  additiveReconstruct_share (fun _ : Fin 1 => r) y
    ((additiveAccessStructure_authorized_iff 1 Finset.univ).mpr rfl)

/-- **Malicious Additive Shift Theorem** (`main.tex:177`):
when the server holds mask share `r` (`j = 0`) and the client holds `y - r` (`j = 1`) from
`additiveShare`, replacing the client's share by `y - r + δ` causes the 2-party MPC protocol to
reconstruct `y + δ` identically for any mask `r` and any `AddCommGroup G` (in particular
`Fin d → ℝ` or fixed-point `Fin d → ZMod q`). -/
theorem malicious_shift_reconstruct {G : Type*} [AddCommGroup G] (r y δ : G) :
    additiveReconstruct (Finset.univ : Finset (Fin 2))
      (fun j => malleateClientShare (additiveShare (fun _ : Fin 1 => r) y) δ j.1) = y + δ := by
  have hsum : additiveReconstruct (Finset.univ : Finset (Fin 2))
      (fun j => malleateClientShare (additiveShare (fun _ : Fin 1 => r) y) δ j.1) =
      additiveReconstruct (Finset.univ : Finset (Fin 2))
        (fun j => additiveShare (fun _ : Fin 1 => r) y j.1) + δ := by
    classical
    simp only [additiveReconstruct, Finset.mem_univ, implies_true, ↓reduceDIte,
      malleateClientShare]
    change (∑ j : Fin 2, if j = 1 then additiveShare (fun _ : Fin 1 => r) y j + δ
      else additiveShare (fun _ : Fin 1 => r) y j) =
      (∑ j : Fin 2, additiveShare (fun _ : Fin 1 => r) y j) + δ
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h01, ↓reduceIte]
    abel
  rw [hsum, honest_mask_reconstruct]

/-- **Server-View Indistinguishability under Uniform Masking** (`main.tex:177`):
on any finite additive ring/group `G` (e.g. `Fin d → ZMod q` in fixed-point HE-MPC), the server's
single-party share view `{0}` is unauthorized in `additiveAccessStructure 1`, and its distribution
under uniform mask `r` is identically uniform and therefore independent of both the true feature
`y` and the shifted feature `y + δ`. -/
theorem server_view_uniform_of_mask {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    (y δ : G) :
    (additiveUniformAccessScheme 1 G).viewDist (uniformOfFintype (Fin 1 → G)) {0} y =
      (additiveUniformAccessScheme 1 G).viewDist (uniformOfFintype (Fin 1 → G)) {0} (y + δ) := by
  have hunauth : ¬ (additiveAccessStructure 1).authorized ({0} : Finset (Fin 2)) := by
    rw [additiveAccessStructure_authorized_iff]
    intro h
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h ▸ Finset.mem_univ 1
    simp at h1
  rw [additiveUniform_viewDist_eq 1 G hunauth y,
    additiveUniform_viewDist_eq 1 G hunauth (y + δ)]

/-! ### Plaintext ReLU positive-scaling symmetry (`main.tex:68-69`, Section 2) -/

/-- Positive homogeneity of `ReLU`: `max 0 (λ * t) = λ * max 0 t` for `0 ≤ λ`. -/
theorem relu_pos_homogeneous {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    max 0 (c * t) = c * max 0 t := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right ht, max_eq_right (mul_nonneg hc ht)]
  · rw [max_eq_left ht, mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc ht)]

/-- Positive scaling of a hidden neuron `j` in a 2-layer ReLU MLP (`L = 1`): multiplies row `j`
of `(W₀, b₀)` by `s` and column `j` of `W₁` by `s⁻¹` (`main.tex:68-69`). -/
noncomputable def scaleTwoLayerParams (d : Fin 3 → ℕ) (θ : (HybridNet.reluMLPSpec d).Parameters)
    (j : Fin (d 1)) (s : ℝ) : (HybridNet.reluMLPSpec d).Parameters :=
  fun ℓ =>
    if h0 : ℓ = 0 then
      h0 ▸ (Matrix.of (fun r c => if r.val = j.val then s * (θ 0).1 r c else (θ 0).1 r c),
            fun r => if r.val = j.val then s * (θ 0).2 r else (θ 0).2 r)
    else if h1 : ℓ = 1 then
      h1 ▸ (Matrix.of (fun r c => if c.val = j.val then s⁻¹ * (θ 1).1 r c else (θ 1).1 r c),
            (θ 1).2)
    else θ ℓ

/-- **Plaintext ReLU Scaling Symmetry** (`main.tex:68-69`):
for any `s > 0`, rescaling hidden neuron `j` of a 2-layer ReLU MLP preserves the realized
input-output function identically, so `scaleTwoLayerParams d θ j s` and `θ` lie in the same
`TauCeti.Neuromanifold.parameterSetoid` equivalence class. -/
theorem plaintext_relu_scaling_symmetry (d : Fin 3 → ℕ)
    (θ : (HybridNet.reluMLPSpec d).Parameters)
    (j : Fin (d 1)) {s : ℝ} (hs : 0 < s) :
    parameterSetoid (HybridNet.reluMLPSpec d).realize (scaleTwoLayerParams d θ j s) θ := by
  rw [parameterSetoid_iff]
  ext x o
  have hreal₁ := congrFun ((HybridNet.reluMLPSpec d).realize_succ
    (scaleTwoLayerParams d θ j s) x) o
  have hreal₂ := congrFun ((HybridNet.reluMLPSpec d).realize_succ θ x) o
  rw [hreal₁, hreal₂]
  have h0_eq : scaleTwoLayerParams d θ j s 0 =
      (Matrix.of (fun r c => if r.val = j.val then s * (θ 0).1 r c else (θ 0).1 r c),
       fun r => if r.val = j.val then s * (θ 0).2 r else (θ 0).2 r) := by
    simp [scaleTwoLayerParams]
  have h1_eq : scaleTwoLayerParams d θ j s 1 =
      (Matrix.of (fun r c => if c.val = j.val then s⁻¹ * (θ 1).1 r c else (θ 1).1 r c),
       (θ 1).2) := by
    simp [scaleTwoLayerParams]
  have hhid : ∀ r : Fin ((HybridNet.reluMLPSpec d).width (0 : Fin 2).succ),
      (HybridNet.reluMLPSpec d).evalPrefix (scaleTwoLayerParams d θ j s) x (0 : Fin 2).succ r =
        (if r.val = j.val then s else 1) *
          (HybridNet.reluMLPSpec d).evalPrefix θ x (0 : Fin 2).succ r := by
    intro r
    rw [MLPSpec.evalPrefix_succ, MLPSpec.evalPrefix_succ]
    have hzero₁ : (HybridNet.reluMLPSpec d).evalPrefix (scaleTwoLayerParams d θ j s) x
        (Fin.castSucc (0 : Fin 2)) = x := MLPSpec.evalPrefix_zero _ _ _
    have hzero₂ : (HybridNet.reluMLPSpec d).evalPrefix θ x (Fin.castSucc (0 : Fin 2)) = x :=
      MLPSpec.evalPrefix_zero _ _ _
    rw [hzero₁, hzero₂]
    have hact : (HybridNet.reluMLPSpec d).layerActivation 0 = fun t => max 0 t := by
      rw [MLPSpec.layerActivation_of_lt _ _ (by decide)]; rfl
    rw [hact, h0_eq]
    by_cases hrj : r.val = j.val
    · simp only [hrj, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hpull : (∑ c, s * (θ 0).1 r c * x c) + s * (θ 0).2 r =
          s * ((∑ c, (θ 0).1 r c * x c) + (θ 0).2 r) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hpull, relu_pos_homogeneous (le_of_lt hs)]
    · simp only [hrj, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct, Matrix.of_apply]
  change ((scaleTwoLayerParams d θ j s 1).1.mulVec
      ((HybridNet.reluMLPSpec d).evalPrefix (scaleTwoLayerParams d θ j s) x (0 : Fin 2).succ) +
      (scaleTwoLayerParams d θ j s 1).2) o =
    ((θ 1).1.mulVec ((HybridNet.reluMLPSpec d).evalPrefix θ x (0 : Fin 2).succ) + (θ 1).2) o
  rw [h1_eq]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hhid r]
  by_cases hrj : r.val = j.val
  · simp only [hrj, ↓reduceIte]
    have hne : s ≠ 0 := ne_of_gt hs
    field_simp [hne]
  · simp [hrj]

/-- **Impossibility of Exact Extraction under Plaintext Queries** (`main.tex:68`):
whenever hidden neuron `j` has any nonzero incoming bias or weight (or outgoing weight), there
exists a strictly distinct parameter tuple `θ' ≠ θ` in the same `TauCeti.Neuromanifold.fiber`,
producing the exact same plaintext logits (and hence identical plaintext class labels) on every
input `x`. -/
theorem plaintext_exact_extraction_impossible (d : Fin 3 → ℕ)
    (θ : (HybridNet.reluMLPSpec d).Parameters) (j : Fin (d 1))
    (hnz : (∃ i, (θ 0).1 j i ≠ 0) ∨ (θ 0).2 j ≠ 0 ∨ (∃ o, (θ 1).1 o j ≠ 0)) :
    ∃ θ' : (HybridNet.reluMLPSpec d).Parameters,
      θ' ≠ θ ∧
      θ' ∈ fiber (HybridNet.reluMLPSpec d).realize ((HybridNet.reluMLPSpec d).realize θ) := by
  refine ⟨scaleTwoLayerParams d θ j 2, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp only [scaleTwoLayerParams, ↓reduceDIte] at h0
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [scaleTwoLayerParams, h10, ↓reduceDIte] at h1
    rcases hnz with ⟨i, hi⟩ | hb | ⟨o, ho⟩
    · have hw := congrFun (congrFun (congrArg Prod.fst h0) j) i
      change (if j.val = j.val then 2 * (θ 0).1 j i else (θ 0).1 j i) = (θ 0).1 j i at hw
      simp only [↓reduceIte] at hw
      exact hi (by linarith)
    · have hbj := congrFun (congrArg Prod.snd h0) j
      simp only [↓reduceIte] at hbj
      exact hb (by linarith)
    · have hw := congrFun (congrFun (congrArg Prod.fst h1) o) j
      change (if j.val = j.val then 2⁻¹ * (θ 1).1 o j else (θ 1).1 o j) = (θ 1).1 o j at hw
      simp only [↓reduceIte] at hw
      exact ho (by linarith)
  · rw [mem_fiber]
    exact (parameterSetoid_iff _ _ _).mp (plaintext_relu_scaling_symmetry d θ j (by norm_num))

/-! ### Criticality test soundness, margin bound & weak-criticality equivalence
(`main.tex:195-202, 326-334`) -/

/-- **Soundness of the Two-Query Criticality Test** (`main.tex:326-333`):
every strict critical point `v` between `c₁` and `c₂` passes the criticality test for every
`ε > 0`. -/
theorem HybridNet.criticality_test_sound (N : HybridNet) {v : ShiftInput N}
    {c₁ c₂ : Fin N.numClasses} (hcrit : N.IsCritical v c₁ c₂) {ε : ℝ} (hε : 0 < ε) :
    N.PassesCriticalityTest v c₁ c₂ ε := by
  have : NeZero N.numClasses := N.numClasses_neZero
  obtain ⟨hne, heq, hgt⟩ := (N.isCritical_iff v c₁ c₂).mp hcrit
  rw [N.passesCriticalityTest_iff]
  constructor
  · rw [N.classify_eq, ShiftInput.ofDeltaYCoord_eq_batch, ShiftInput.ofDeltaYBatch_eq_ofDeltaY,
      N.evalLogits_add_lastDeltaY]
    apply argmax_eq_of_strict_max
    intro a ha
    simp only [Pi.add_apply, Finset.mem_singleton, ↓reduceIte, ha, add_zero]
    by_cases ha2 : a = c₂
    · subst ha2; linarith
    · linarith [hgt a ha ha2]
  · rw [N.classify_eq, ShiftInput.ofDeltaYCoord_eq_batch, ShiftInput.ofDeltaYBatch_eq_ofDeltaY,
      N.evalLogits_add_lastDeltaY]
    apply argmax_eq_of_strict_max
    intro a ha
    simp only [Pi.add_apply, Finset.mem_singleton, ↓reduceIte, ha, add_zero]
    by_cases ha1 : a = c₁
    · subst ha1; linarith
    · linarith [hgt a ha1 ha]

/-- **Quantitative Margin Bound for the Two-Query Criticality Test** (`main.tex:328-334`):
passing the criticality test at perturbation `ε > 0` for distinct classes `c₁ ≠ c₂` guarantees
`|F(v)_{c₁} - F(v)_{c₂}| ≤ ε` and `F(v)_{c'} ≤ min (F(v)_{c₁}) (F(v)_{c₂}) + ε` for every class
`c'`. -/
theorem HybridNet.criticality_test_margin (N : HybridNet) {v : ShiftInput N}
    {c₁ c₂ : Fin N.numClasses} (hne : c₁ ≠ c₂) {ε : ℝ}
    (htest : N.PassesCriticalityTest v c₁ c₂ ε) :
    |N.evalLogits v c₁ - N.evalLogits v c₂| ≤ ε ∧
    ∀ c', N.evalLogits v c' ≤ min (N.evalLogits v c₁) (N.evalLogits v c₂) + ε := by
  have : NeZero N.numClasses := N.numClasses_neZero
  obtain ⟨h1, h2⟩ := (N.passesCriticalityTest_iff v c₁ c₂ ε).mp htest
  have h1' : argmax (N.evalLogits v + fun i => if i ∈ ({c₁} : Finset _) then ε else 0) = c₁ := by
    rw [N.classify_eq, ShiftInput.ofDeltaYCoord_eq_batch, ShiftInput.ofDeltaYBatch_eq_ofDeltaY,
      N.evalLogits_add_lastDeltaY] at h1
    exact h1
  have h2' : argmax (N.evalLogits v + fun i => if i ∈ ({c₂} : Finset _) then ε else 0) = c₂ := by
    rw [N.classify_eq, ShiftInput.ofDeltaYCoord_eq_batch, ShiftInput.ofDeltaYBatch_eq_ofDeltaY,
      N.evalLogits_add_lastDeltaY] at h2
    exact h2
  have hle1 : ∀ a, N.evalLogits v a + (if a = c₁ then ε else 0) ≤ N.evalLogits v c₁ + ε := by
    intro a
    have := argmax_spec (N.evalLogits v + fun i => if i ∈ ({c₁} : Finset _) then ε else 0) a
    rw [h1'] at this
    simpa only [Pi.add_apply, Finset.mem_singleton, ↓reduceIte] using this
  have hle2 : ∀ a, N.evalLogits v a + (if a = c₂ then ε else 0) ≤ N.evalLogits v c₂ + ε := by
    intro a
    have := argmax_spec (N.evalLogits v + fun i => if i ∈ ({c₂} : Finset _) then ε else 0) a
    rw [h2'] at this
    simpa only [Pi.add_apply, Finset.mem_singleton, ↓reduceIte] using this
  have h21 : N.evalLogits v c₂ ≤ N.evalLogits v c₁ + ε := by
    simpa [hne.symm] using hle1 c₂
  have h12 : N.evalLogits v c₁ ≤ N.evalLogits v c₂ + ε := by
    simpa [hne] using hle2 c₁
  refine ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, fun c' => ?_⟩
  rw [min_add]
  refine le_min ?_ ?_
  · by_cases h : c' = c₁
    · subst h; linarith [hle1 c₂, h21]
    · simpa [h] using hle1 c'
  · by_cases h : c' = c₂
    · subst h; linarith [hle2 c₁, h12]
    · simpa [h] using hle2 c'

/-- **Exact Asymptotic Equivalence of the Criticality Test** (`main.tex:328-334`):
for distinct classes `c₁ ≠ c₂`, passing the two-query criticality test for every `ε > 0` is
equivalent to weak criticality (`y c₁ = y c₂` and `∀ c', y c' ≤ y c₁`). -/
theorem HybridNet.forall_criticality_test_iff_weak_critical (N : HybridNet) {v : ShiftInput N}
    {c₁ c₂ : Fin N.numClasses} (hne : c₁ ≠ c₂) :
    (∀ ε : ℝ, 0 < ε → N.PassesCriticalityTest v c₁ c₂ ε) ↔ N.IsWeakCritical v c₁ c₂ := by
  have : NeZero N.numClasses := N.numClasses_neZero
  rw [N.isWeakCritical_iff]
  constructor
  · intro hall
    have heq : N.evalLogits v c₁ = N.evalLogits v c₂ := by
      have habs : |N.evalLogits v c₁ - N.evalLogits v c₂| ≤ 0 :=
        le_of_forall_pos_le_add fun ε hε => by
          simpa using (N.criticality_test_margin hne (hall ε hε)).1
      have h0 : |N.evalLogits v c₁ - N.evalLogits v c₂| = 0 :=
        le_antisymm habs (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    refine ⟨hne, heq, fun c' => ?_⟩
    exact le_of_forall_pos_le_add fun ε hε => by
      have h := (N.criticality_test_margin hne (hall ε hε)).2 c'
      rw [← heq, min_self] at h
      exact h
  · rintro ⟨_, heq, hmax⟩ ε hε
    rw [N.passesCriticalityTest_iff]
    constructor
    · rw [N.classify_eq, ShiftInput.ofDeltaYCoord_eq_batch, ShiftInput.ofDeltaYBatch_eq_ofDeltaY,
        N.evalLogits_add_lastDeltaY]
      apply argmax_eq_of_strict_max
      intro a ha
      simp only [Pi.add_apply, Finset.mem_singleton, ↓reduceIte, ha, add_zero]
      linarith [hmax a]
    · rw [N.classify_eq, ShiftInput.ofDeltaYCoord_eq_batch, ShiftInput.ofDeltaYBatch_eq_ofDeltaY,
        N.evalLogits_add_lastDeltaY]
      apply argmax_eq_of_strict_max
      intro a ha
      simp only [Pi.add_apply, Finset.mem_singleton, ↓reduceIte, ha, add_zero]
      linarith [hmax a]

/-- Three-way tie witness: on a 3-class network whose logits are `(0, 0, 0)`, the two-query
criticality test passes for every `ε > 0` for classes `0` and `1`, whereas strict criticality
(`main.tex:200`) does not hold because class `2` ties with
classes `0` and `1`. -/
theorem criticality_test_three_way_tie_counterexample :
    ∃ (N : HybridNet) (v : ShiftInput N) (c₁ c₂ : Fin N.numClasses),
      c₁ ≠ c₂ ∧
      (∀ ε : ℝ, 0 < ε → N.PassesCriticalityTest v c₁ c₂ ε) ∧
      ¬ N.IsCritical v c₁ c₂ := by
  let N : HybridNet :=
    { inDim := 1
      numHidden := 0
      preDim := fun _ => 3
      postDim := fun _ => 3
      numClasses_pos := by norm_num
      wIn := fun _ => 0
      wPrev := fun _ _ _ => 0
      bias := fun _ => 0
      activation := fun _ => .identity rfl }
  have hlog : ∀ c : Fin N.numClasses, N.evalLogits 0 c = 0 := by
    intro c
    rw [N.evalLogits_eq, N.evalPre_eq]
    simp [N]
  refine ⟨N, 0, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by decide, ?_, ?_⟩
  · rw [N.forall_criticality_test_iff_weak_critical (by decide), N.isWeakCritical_iff]
    refine ⟨by decide, by rw [hlog, hlog], fun c' => by rw [hlog, hlog]⟩
  · intro hcrit
    have hlt := ((N.isCritical_iff 0 _ _).mp hcrit).2.2 ⟨2, by norm_num⟩ (by decide) (by decide)
    rw [hlog, hlog] at hlt
    exact lt_irrefl 0 hlt

end Papers.arxiv_2209_06373
