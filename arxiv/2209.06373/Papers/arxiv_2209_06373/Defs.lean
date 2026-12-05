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

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Defs.Basic
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.MinMax
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for SEEK Model Extraction (`arXiv:2209.06373`)

Core mathematical model for Section 3 ("Secure inference setup", `main.tex:117-206`) of Si Chen
and Junfeng Fan, *SEEK: model extraction attack against hybrid secure inference protocols*
(`arXiv:2209.06373`), formulated under standard Lean axioms on canonical `Mathlib` and `TauCeti`
carriers.

## Main definitions

- `argmax`: deterministic `argmax` classifier over `Fin n → ℝ` built on `List.argmax`.
- `maxPool`, `maxPoolReLU`: max-pooling and `ReLU ∘ maxpool` layers reusing
  `TauCeti.Neuromanifold.reluActivation` (`main.tex:137, 142`).
- `ActivationKind`, `HybridNet`: general feedforward DAG neural network supporting sequential
  layers, convolution/FC linear maps, skip connections, and Inception branches (`main.tex:119-163`).
- `ShiftInput`: additive vector space of malicious client inputs and intermediate layer shifts
  `V(x₀, δy_ℓ, δz_ℓ)` (`main.tex:179-188`).
- `HybridNet.evalPre`, `HybridNet.evalPost`, `HybridNet.evalLogits`, `HybridNet.classify`:
  forward semantics under additive shifts, plus `HybridNet.ofReLUMLP` embedding
  `TauCeti.Neuromanifold.MLPSpec`.
- `IsCriticalLogits`, `IsWeakCriticalLogits`, `HybridNet.IsCritical`,
  `HybridNet.PassesCriticalityTest`, `HybridNet.IsBatchSensitive`: critical-point definitions
  (`main.tex:189-204, 326-334`).

## Main results

- `HybridNet.safe_error_invariance_post`, `HybridNet.safe_error_invariance_logits`,
  `HybridNet.safe_error_invariance_classify`: exact layer- and depth-independence under
  post-activation preserving shifts (`main.tex:270, 307, 324`).
- `HybridNet.continuous_evalLogits_of_continuous`: continuity of the logit map along continuous
  shift families.
- `HybridNet.evalLogits_ofReLUMLP_ofX₀`: exact agreement of `HybridNet.ofReLUMLP` with
  `TauCeti.Neuromanifold.MLPSpec.realize` at zero shifts.
-/

public section

namespace Papers.arxiv_2209_06373

open TauCeti.Neuromanifold
open scoped Matrix

/-! ### Argmax classification layer (`main.tex:146-149`) -/

/-- Deterministic `argmax` over `Fin n → ℝ` breaking ties by smallest class index, implemented via
`List.argmax` on `List.finRange n` (`main.tex:146-149`). -/
noncomputable def argmax {n : ℕ} [NeZero n] (y : Fin n → ℝ) : Fin n :=
  ((List.finRange n).argmax y).getD (0 : Fin n)

private lemma list_argmax_finRange_eq_some {n : ℕ} [NeZero n] (y : Fin n → ℝ) :
    ∃ c : Fin n, (List.finRange n).argmax y = some c := by
  cases h : (List.finRange n).argmax y with
  | none =>
    have hnil : List.finRange n = [] := List.argmax_eq_none.mp h
    have hlen : (List.finRange n).length = n := List.length_finRange
    rw [hnil] at hlen
    exact absurd hlen.symm (NeZero.ne n)
  | some c => exact ⟨c, rfl⟩

/-- Every class logit is bounded above by the logit of `argmax y`. -/
theorem argmax_spec {n : ℕ} [NeZero n] (y : Fin n → ℝ) (c : Fin n) :
    y c ≤ y (argmax y) := by
  obtain ⟨m, hm⟩ := list_argmax_finRange_eq_some y
  have hget : argmax y = m := by simp [argmax, hm]
  rw [hget]
  exact ((List.argmax_eq_some_iff.mp hm).2.1) c (List.mem_finRange c)

/-- Tie-breaking property: `argmax y` is the smallest index attaining the maximum logit. -/
theorem argmax_le_of_le {n : ℕ} [NeZero n] (y : Fin n → ℝ) {c : Fin n}
    (hc : y (argmax y) ≤ y c) : argmax y ≤ c := by
  obtain ⟨m, hm⟩ := list_argmax_finRange_eq_some y
  have hget : argmax y = m := by simp [argmax, hm]
  rw [hget] at hc ⊢
  have hidx := ((List.argmax_eq_some_iff.mp hm).2.2) c (List.mem_finRange c) hc
  simpa [List.idxOf_finRange] using hidx

/-- Exact characterization of `argmax y = c`. -/
theorem argmax_eq_iff {n : ℕ} [NeZero n] (y : Fin n → ℝ) (c : Fin n) :
    argmax y = c ↔ (∀ a, y a ≤ y c) ∧ (∀ a, y c ≤ y a → c ≤ a) := by
  constructor
  · intro h
    subst h
    exact ⟨argmax_spec y, fun _ ha => argmax_le_of_le y ha⟩
  · rintro ⟨hmax, hmin⟩
    have h1 : argmax y ≤ c := argmax_le_of_le y (hmax (argmax y))
    have h2 : c ≤ argmax y := hmin (argmax y) (argmax_spec y c)
    exact le_antisymm h1 h2

/-- If `c` strictly maximizes `y`, then `argmax y = c` independently of tie-breaking. -/
theorem argmax_eq_of_strict_max {n : ℕ} [NeZero n] (y : Fin n → ℝ) {c : Fin n}
    (hc : ∀ a, a ≠ c → y a < y c) : argmax y = c := by
  rw [argmax_eq_iff]
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · by_cases h : a = c
    · subst h; exact le_rfl
    · exact le_of_lt (hc a h)
  · by_cases h : a = c
    · subst h; exact le_rfl
    · exact absurd ha (not_le_of_gt (hc a h))

/-- Adding a class-independent constant `γ` to all logits leaves `argmax` invariant. -/
@[simp]
theorem argmax_add_const {n : ℕ} [NeZero n] (y : Fin n → ℝ) (γ : ℝ) :
    argmax (fun c => y c + γ) = argmax y := by
  rw [argmax_eq_iff]
  refine ⟨fun a => by linarith [argmax_spec y a], fun a ha => ?_⟩
  exact argmax_le_of_le y (by linarith)

/-! ### Max-pooling and maxpool-ReLU layers (`main.tex:135-144`) -/

/-- Max-pooling layer taking the maximum over each nonempty pooling window (`main.tex:142`). -/
def maxPool {n m : ℕ} (window : Fin m → Finset (Fin n))
    (hNonempty : ∀ k, (window k).Nonempty) (y : Fin n → ℝ) (k : Fin m) : ℝ :=
  (window k).sup' (hNonempty k) y

/-- Combined maxpool-ReLU layer `z = ReLU(maxpool(y))` (`main.tex:142`), reusing
`TauCeti.Neuromanifold.reluActivation`. -/
def maxPoolReLU {n m : ℕ} (window : Fin m → Finset (Fin n))
    (hNonempty : ∀ k, (window k).Nonempty) (y : Fin n → ℝ) : Fin m → ℝ :=
  reluActivation () (maxPool window hNonempty y)

/-- Coordinate formula for `maxPoolReLU`. -/
theorem maxPoolReLU_apply {n m : ℕ} (window : Fin m → Finset (Fin n))
    (hNonempty : ∀ k, (window k).Nonempty) (y : Fin n → ℝ) (k : Fin m) :
    maxPoolReLU window hNonempty y k = max 0 ((window k).sup' (hNonempty k) y) := by
  simp only [maxPoolReLU, maxPool, reluActivation_apply]

/-- `ReLU` commutes with max-pooling: `max 0 (sup' y) = sup' (max 0 ∘ y)`. -/
theorem maxPoolReLU_comm {n m : ℕ} (window : Fin m → Finset (Fin n))
    (hNonempty : ∀ k, (window k).Nonempty) (y : Fin n → ℝ) (k : Fin m) :
    maxPoolReLU window hNonempty y k = (window k).sup' (hNonempty k) (fun r => max 0 (y r)) := by
  rw [maxPoolReLU_apply]
  apply le_antisymm
  · apply max_le
    · obtain ⟨r₀, hr₀⟩ := hNonempty k
      exact le_trans (le_max_left 0 (y r₀))
        (Finset.le_sup' (f := fun r => max 0 (y r)) hr₀)
    · exact Finset.sup'_le (hNonempty k) _ fun r hr =>
        le_trans (le_max_right 0 (y r)) (Finset.le_sup' (f := fun r => max 0 (y r)) hr)
  · exact Finset.sup'_le (hNonempty k) _ fun r hr =>
      max_le (le_max_left 0 _) (le_trans (Finset.le_sup' (f := y) hr) (le_max_right 0 _))

/-- If every feature in pooling window `k` is nonpositive, `maxPoolReLU` outputs `0` at `k`. -/
theorem maxPoolReLU_eq_zero_of_nonpos {n m : ℕ} (window : Fin m → Finset (Fin n))
    (hNonempty : ∀ k, (window k).Nonempty) {y : Fin n → ℝ} {k : Fin m}
    (hy : ∀ r ∈ window k, y r ≤ 0) :
    maxPoolReLU window hNonempty y k = 0 := by
  rw [maxPoolReLU_apply]
  exact max_eq_left (Finset.sup'_le (hNonempty k) y hy)

/-- If `i ∈ window k` and every other feature in `window k` is nonpositive, then `maxPoolReLU`
at `k` equals `max 0 (y i)` identically (for both positive and negative `y i`). -/
theorem maxPoolReLU_eq_relu_of_other_nonpos {n m : ℕ} (window : Fin m → Finset (Fin n))
    (hNonempty : ∀ k, (window k).Nonempty) {y : Fin n → ℝ} {k : Fin m} {i : Fin n}
    (hi : i ∈ window k) (hy : ∀ r ∈ window k, r ≠ i → y r ≤ 0) :
    maxPoolReLU window hNonempty y k = max 0 (y i) := by
  rw [maxPoolReLU_comm]
  apply le_antisymm
  · refine Finset.sup'_le (hNonempty k) _ fun r hr => ?_
    by_cases hri : r = i
    · subst hri; exact le_rfl
    · rw [max_eq_left (hy r hr hri)]
      exact le_max_left 0 (y i)
  · exact Finset.le_sup' (f := fun r => max 0 (y r)) hi

/-- Continuity of `maxPool` in the input feature map. -/
@[fun_prop]
theorem continuous_maxPool {n m : ℕ} (window : Fin m → Finset (Fin n))
    (hNonempty : ∀ k, (window k).Nonempty) :
    Continuous (maxPool window hNonempty) := by
  refine continuous_pi fun k => ?_
  classical
  have hsup : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Continuous (fun y : Fin n → ℝ => s.sup' hs y) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa using continuous_apply a
    | cons a t ha ht ih =>
      have hEq : (fun y : Fin n → ℝ =>
          (Finset.cons a t ha).sup' ⟨a, Finset.mem_cons_self a t⟩ y) =
          fun y => y a ⊔ t.sup' ht y := by
        ext y
        exact Finset.sup'_cons ht y
      rw [hEq]
      exact (continuous_apply a).sup ih
  exact hsup (window k) (hNonempty k)

/-- Continuity of `maxPoolReLU` in the input feature map. -/
@[fun_prop]
theorem continuous_maxPoolReLU {n m : ℕ} (window : Fin m → Finset (Fin n))
    (hNonempty : ∀ k, (window k).Nonempty) :
    Continuous (maxPoolReLU window hNonempty) := by
  refine continuous_pi fun k => ?_
  have hEq : (fun y : Fin n → ℝ => maxPoolReLU window hNonempty y k) =
      fun y => max 0 (maxPool window hNonempty y k) := by
    ext y; exact maxPoolReLU_apply window hNonempty y k
  rw [hEq]
  exact continuous_const.max ((continuous_apply k).comp (continuous_maxPool window hNonempty))

/-! ### General feedforward DAG network and shifted inference (`main.tex:119-188`) -/

/-- The non-linear activation kind attached to a layer in a hybrid HE-MPC network
(`main.tex:135-149`). -/
inductive ActivationKind (preDim postDim : ℕ) where
  /-- Standalone element-wise ReLU layer (`main.tex:137`). -/
  | relu (hDim : preDim = postDim)
  /-- Combined max-pooling followed by ReLU (`main.tex:142`). -/
  | maxPool (window : Fin postDim → Finset (Fin preDim))
      (hNonempty : ∀ k, (window k).Nonempty)
  /-- Identity pass-through (used on the final linear layer before `argmax` or skip layers). -/
  | identity (hDim : preDim = postDim)

/-- Evaluate an `ActivationKind` on a pre-activation vector. -/
def ActivationKind.apply {preDim postDim : ℕ} :
    ActivationKind preDim postDim → (Fin preDim → ℝ) → (Fin postDim → ℝ)
  | .relu hDim, y => fun i => reluActivation () y (Fin.cast hDim.symm i)
  | .maxPool window hNonempty, y => maxPoolReLU window hNonempty y
  | .identity hDim, y => fun i => y (Fin.cast hDim.symm i)

/-- Applying a standalone ReLU activation with equal input/output dimensions equals
`TauCeti.Neuromanifold.reluActivation ()`. -/
theorem ActivationKind.apply_relu_rfl {d : ℕ} (y : Fin d → ℝ) :
    (ActivationKind.relu (rfl : d = d)).apply y = reluActivation () y := by
  rfl

/-- Coordinatewise formula for a standalone ReLU activation. -/
@[simp]
theorem ActivationKind.apply_relu {preDim postDim : ℕ} (hDim : preDim = postDim)
    (y : Fin preDim → ℝ) (i : Fin postDim) :
    (ActivationKind.relu hDim).apply y i = max 0 (y (Fin.cast hDim.symm i)) := by
  change reluActivation () y (Fin.cast hDim.symm i) = max 0 (y (Fin.cast hDim.symm i))
  exact reluActivation_apply () y (Fin.cast hDim.symm i)

/-- Applying a `maxPool` activation evaluates `maxPoolReLU`. -/
@[simp]
theorem ActivationKind.apply_maxPool {preDim postDim : ℕ}
    (window : Fin postDim → Finset (Fin preDim))
    (hNonempty : ∀ k, (window k).Nonempty) (y : Fin preDim → ℝ) :
    (ActivationKind.maxPool window hNonempty).apply y = maxPoolReLU window hNonempty y := by
  rfl

/-- Applying an identity activation with equal input/output dimensions is the identity map. -/
theorem ActivationKind.apply_identity_rfl {d : ℕ} (y : Fin d → ℝ) :
    (ActivationKind.identity (rfl : d = d)).apply y = y := by
  rfl

/-- Coordinatewise formula for an identity activation. -/
@[simp]
theorem ActivationKind.apply_identity {preDim postDim : ℕ} (hDim : preDim = postDim)
    (y : Fin preDim → ℝ) (i : Fin postDim) :
    (ActivationKind.identity hDim).apply y i = y (Fin.cast hDim.symm i) := by
  rfl

/-- Every `ActivationKind.apply` is continuous. -/
@[fun_prop]
theorem ActivationKind.apply_continuous {preDim postDim : ℕ}
    (act : ActivationKind preDim postDim) :
    Continuous act.apply := by
  cases act with
  | relu hDim =>
    refine continuous_pi fun i => ?_
    have hEq : (fun y : Fin preDim → ℝ => (ActivationKind.relu hDim).apply y i) =
        fun y => max 0 (y (Fin.cast hDim.symm i)) := by
      ext y; exact reluActivation_apply () y _
    rw [hEq]
    exact continuous_const.max (continuous_apply (Fin.cast hDim.symm i))
  | maxPool window hNonempty =>
    exact continuous_maxPoolReLU window hNonempty
  | identity hDim =>
    refine continuous_pi fun i => ?_
    exact continuous_apply (Fin.cast hDim.symm i)

/-- A general feedforward DAG neural network for hybrid HE-MPC secure inference
(`main.tex:119-163`), accommodating sequential CNNs/MLPs, ResNet skip connections, and Inception
branches. Layer `Fin.last numHidden` is the final linear layer feeding into `argmax`. -/
structure HybridNet where
  /-- Dimension of the network input `x₀`. -/
  inDim : ℕ
  /-- Number of layers preceding the final linear/argmax layer (total layers `numHidden + 1`). -/
  numHidden : ℕ
  /-- Pre-activation feature dimension `dim(y_ℓ)` at each layer `ℓ`. -/
  preDim : Fin (numHidden + 1) → ℕ
  /-- Post-activation feature dimension `dim(z_ℓ)` at each layer `ℓ`. -/
  postDim : Fin (numHidden + 1) → ℕ
  /-- The classification output has at least one class. -/
  numClasses_pos : 0 < preDim (Fin.last numHidden)
  /-- Linear weight matrix from the network input `x₀` into layer `ℓ`. -/
  wIn : (ℓ : Fin (numHidden + 1)) → Matrix (Fin (preDim ℓ)) (Fin inDim) ℝ
  /-- Linear weight matrix from strictly earlier post-activation layer `k < ℓ` into layer `ℓ`. -/
  wPrev : (ℓ k : Fin (numHidden + 1)) → k < ℓ → Matrix (Fin (preDim ℓ)) (Fin (postDim k)) ℝ
  /-- Bias vector `b_ℓ` of layer `ℓ`. -/
  bias : (ℓ : Fin (numHidden + 1)) → Fin (preDim ℓ) → ℝ
  /-- Non-linear activation attached to layer `ℓ`. -/
  activation : (ℓ : Fin (numHidden + 1)) → ActivationKind (preDim ℓ) (postDim ℓ)

/-- Number of output classes of a `HybridNet`. -/
abbrev HybridNet.numClasses (N : HybridNet) : ℕ :=
  N.preDim (Fin.last N.numHidden)

/-- The last layer index `ℓ_last` of a `HybridNet`. -/
abbrev HybridNet.lastLayer (N : HybridNet) : Fin (N.numHidden + 1) :=
  Fin.last N.numHidden

/-- `NeZero` witness for `N.numClasses`. -/
theorem HybridNet.numClasses_neZero (N : HybridNet) : NeZero N.numClasses :=
  ⟨Nat.ne_of_gt N.numClasses_pos⟩

/-- Input and intermediate-shift bundle `v = (x₀, {δy_ℓ, δz_ℓ})` controlled by a malicious client
in a hybrid HE-MPC protocol (`main.tex:179-188`). -/
@[ext]
structure ShiftInput (N : HybridNet) where
  /-- Input sample `x₀`. -/
  x₀ : Fin N.inDim → ℝ
  /-- Additive shifts `δy_ℓ` applied to pre-activation secret shares at layer `ℓ`. -/
  δy : (ℓ : Fin (N.numHidden + 1)) → Fin (N.preDim ℓ) → ℝ
  /-- Additive shifts `δz_ℓ` applied to post-activation secret shares at layer `ℓ`. -/
  δz : (ℓ : Fin (N.numHidden + 1)) → Fin (N.postDim ℓ) → ℝ

namespace ShiftInput

variable {N : HybridNet}

/-- Element-wise zero shift input. -/
def zero (N : HybridNet) : ShiftInput N where
  x₀ := 0
  δy := fun _ => 0
  δz := fun _ => 0

/-- Element-wise addition of two shift inputs (`main.tex:187`). -/
def add (u v : ShiftInput N) : ShiftInput N where
  x₀ := u.x₀ + v.x₀
  δy := fun ℓ => u.δy ℓ + v.δy ℓ
  δz := fun ℓ => u.δz ℓ + v.δz ℓ

/-- Element-wise negation of a shift input. -/
def neg (u : ShiftInput N) : ShiftInput N where
  x₀ := -u.x₀
  δy := fun ℓ => -u.δy ℓ
  δz := fun ℓ => -u.δz ℓ

instance instZero : Zero (ShiftInput N) := ⟨zero N⟩
instance instAdd : Add (ShiftInput N) := ⟨add⟩
instance instNeg : Neg (ShiftInput N) := ⟨neg⟩

/-- Element-wise subtraction of shift inputs. -/
def sub (u v : ShiftInput N) : ShiftInput N where
  x₀ := u.x₀ - v.x₀
  δy := fun ℓ => u.δy ℓ - v.δy ℓ
  δz := fun ℓ => u.δz ℓ - v.δz ℓ

instance instSub : Sub (ShiftInput N) := ⟨sub⟩

@[simp] theorem zero_x₀ : (0 : ShiftInput N).x₀ = 0 := by rfl
@[simp] theorem zero_δy (ℓ : Fin (N.numHidden + 1)) : (0 : ShiftInput N).δy ℓ = 0 := by rfl
@[simp] theorem zero_δz (ℓ : Fin (N.numHidden + 1)) : (0 : ShiftInput N).δz ℓ = 0 := by rfl
@[simp] theorem add_x₀ (u v : ShiftInput N) : (u + v).x₀ = u.x₀ + v.x₀ := by rfl
@[simp] theorem add_δy (u v : ShiftInput N) (ℓ : Fin (N.numHidden + 1)) :
    (u + v).δy ℓ = u.δy ℓ + v.δy ℓ := by rfl
@[simp] theorem add_δz (u v : ShiftInput N) (ℓ : Fin (N.numHidden + 1)) :
    (u + v).δz ℓ = u.δz ℓ + v.δz ℓ := by rfl
@[simp] theorem neg_x₀ (u : ShiftInput N) : (-u).x₀ = -u.x₀ := by rfl
@[simp] theorem neg_δy (u : ShiftInput N) (ℓ : Fin (N.numHidden + 1)) :
    (-u).δy ℓ = -u.δy ℓ := by rfl
@[simp] theorem neg_δz (u : ShiftInput N) (ℓ : Fin (N.numHidden + 1)) :
    (-u).δz ℓ = -u.δz ℓ := by rfl
@[simp] theorem sub_x₀ (u v : ShiftInput N) : (u - v).x₀ = u.x₀ - v.x₀ := by rfl
@[simp] theorem sub_δy (u v : ShiftInput N) (ℓ : Fin (N.numHidden + 1)) :
    (u - v).δy ℓ = u.δy ℓ - v.δy ℓ := by rfl
@[simp] theorem sub_δz (u v : ShiftInput N) (ℓ : Fin (N.numHidden + 1)) :
    (u - v).δz ℓ = u.δz ℓ - v.δz ℓ := by rfl

instance instAddCommGroup : AddCommGroup (ShiftInput N) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]

/-- Named-argument shift `V(x₀ = x)` with all intermediate shifts set to zero (`main.tex:187`). -/
def ofX₀ (x : Fin N.inDim → ℝ) : ShiftInput N where
  x₀ := x
  δy := fun _ => 0
  δz := fun _ => 0

/-- Named-argument shift `V(δy_ℓ = δ)` at layer `ℓ` (`main.tex:187`). -/
def ofDeltaY (ℓ : Fin (N.numHidden + 1)) (δ : Fin (N.preDim ℓ) → ℝ) : ShiftInput N where
  x₀ := 0
  δy := fun k => if h : k = ℓ then h ▸ δ else 0
  δz := fun _ => 0

/-- Named-argument shift `V(δz_ℓ = δ)` at layer `ℓ` (`main.tex:187`). -/
def ofDeltaZ (ℓ : Fin (N.numHidden + 1)) (δ : Fin (N.postDim ℓ) → ℝ) : ShiftInput N where
  x₀ := 0
  δy := fun _ => 0
  δz := fun k => if h : k = ℓ then h ▸ δ else 0

/-- Uniform scalar shift `val` applied on a batch `β` of pre-activation features at layer `ℓ`. -/
def ofDeltaYBatch (ℓ : Fin (N.numHidden + 1)) (β : Finset (Fin (N.preDim ℓ))) (val : ℝ) :
    ShiftInput N :=
  ofDeltaY ℓ (fun i => if i ∈ β then val else 0)

/-- Single-coordinate shift `V(δy_{ℓ, i} = val)` (`main.tex:307, 328`). -/
def ofDeltaYCoord (ℓ : Fin (N.numHidden + 1)) (i : Fin (N.preDim ℓ)) (val : ℝ) :
    ShiftInput N :=
  ofDeltaYBatch ℓ {i} val

/-- Uniform scalar shift `val` applied on a batch `β` of post-activation features at layer `ℓ`. -/
def ofDeltaZBatch (ℓ : Fin (N.numHidden + 1)) (β : Finset (Fin (N.postDim ℓ))) (val : ℝ) :
    ShiftInput N :=
  ofDeltaZ ℓ (fun i => if i ∈ β then val else 0)

/-- Single-coordinate shift `V(δz_{ℓ, i} = val)` (`main.tex:324`). -/
def ofDeltaZCoord (ℓ : Fin (N.numHidden + 1)) (i : Fin (N.postDim ℓ)) (val : ℝ) :
    ShiftInput N :=
  ofDeltaZBatch ℓ {i} val

@[simp] theorem ofX₀_x₀ (x : Fin N.inDim → ℝ) : (ofX₀ (N := N) x).x₀ = x := by rfl
@[simp] theorem ofX₀_δy (x : Fin N.inDim → ℝ) (ℓ : Fin (N.numHidden + 1)) :
    (ofX₀ (N := N) x).δy ℓ = 0 := by rfl
@[simp] theorem ofX₀_δz (x : Fin N.inDim → ℝ) (ℓ : Fin (N.numHidden + 1)) :
    (ofX₀ (N := N) x).δz ℓ = 0 := by rfl

@[simp] theorem ofDeltaY_x₀ (ℓ : Fin (N.numHidden + 1)) (δ : Fin (N.preDim ℓ) → ℝ) :
    (ofDeltaY ℓ δ).x₀ = 0 := by rfl

@[simp] theorem ofDeltaY_δy_self (ℓ : Fin (N.numHidden + 1)) (δ : Fin (N.preDim ℓ) → ℝ) :
    (ofDeltaY ℓ δ).δy ℓ = δ := by
  simp [ofDeltaY]

@[simp] theorem ofDeltaY_δy_ne {ℓ k : Fin (N.numHidden + 1)} (h : k ≠ ℓ)
    (δ : Fin (N.preDim ℓ) → ℝ) :
    (ofDeltaY ℓ δ).δy k = 0 := by
  simp [ofDeltaY, h]

@[simp] theorem ofDeltaY_δz (ℓ k : Fin (N.numHidden + 1)) (δ : Fin (N.preDim ℓ) → ℝ) :
    (ofDeltaY ℓ δ).δz k = 0 := by rfl

@[simp] theorem ofDeltaZ_x₀ (ℓ : Fin (N.numHidden + 1)) (δ : Fin (N.postDim ℓ) → ℝ) :
    (ofDeltaZ ℓ δ).x₀ = 0 := by rfl

@[simp] theorem ofDeltaZ_δy (ℓ k : Fin (N.numHidden + 1)) (δ : Fin (N.postDim ℓ) → ℝ) :
    (ofDeltaZ ℓ δ).δy k = 0 := by rfl

@[simp] theorem ofDeltaZ_δz_self (ℓ : Fin (N.numHidden + 1)) (δ : Fin (N.postDim ℓ) → ℝ) :
    (ofDeltaZ ℓ δ).δz ℓ = δ := by
  simp [ofDeltaZ]

@[simp] theorem ofDeltaZ_δz_ne {ℓ k : Fin (N.numHidden + 1)} (h : k ≠ ℓ)
    (δ : Fin (N.postDim ℓ) → ℝ) :
    (ofDeltaZ ℓ δ).δz k = 0 := by
  simp [ofDeltaZ, h]

@[simp] theorem ofDeltaYBatch_x₀ (ℓ : Fin (N.numHidden + 1)) (β : Finset (Fin (N.preDim ℓ)))
    (val : ℝ) : (ofDeltaYBatch ℓ β val).x₀ = 0 := by rfl

@[simp] theorem ofDeltaYBatch_δy_self (ℓ : Fin (N.numHidden + 1))
    (β : Finset (Fin (N.preDim ℓ))) (val : ℝ) :
    (ofDeltaYBatch ℓ β val).δy ℓ = fun i => if i ∈ β then val else 0 := by
  simp [ofDeltaYBatch]

@[simp] theorem ofDeltaYBatch_δy_ne {ℓ k : Fin (N.numHidden + 1)} (h : k ≠ ℓ)
    (β : Finset (Fin (N.preDim ℓ))) (val : ℝ) :
    (ofDeltaYBatch ℓ β val).δy k = 0 := by
  simp [ofDeltaYBatch, h]

@[simp] theorem ofDeltaYBatch_δz (ℓ k : Fin (N.numHidden + 1))
    (β : Finset (Fin (N.preDim ℓ))) (val : ℝ) :
    (ofDeltaYBatch ℓ β val).δz k = 0 := by rfl

@[simp] theorem ofDeltaZBatch_x₀ (ℓ : Fin (N.numHidden + 1)) (β : Finset (Fin (N.postDim ℓ)))
    (val : ℝ) : (ofDeltaZBatch ℓ β val).x₀ = 0 := by rfl

@[simp] theorem ofDeltaZBatch_δy (ℓ k : Fin (N.numHidden + 1))
    (β : Finset (Fin (N.postDim ℓ))) (val : ℝ) :
    (ofDeltaZBatch ℓ β val).δy k = 0 := by rfl

@[simp] theorem ofDeltaZBatch_δz_self (ℓ : Fin (N.numHidden + 1))
    (β : Finset (Fin (N.postDim ℓ))) (val : ℝ) :
    (ofDeltaZBatch ℓ β val).δz ℓ = fun i => if i ∈ β then val else 0 := by
  simp [ofDeltaZBatch]

@[simp] theorem ofDeltaZBatch_δz_ne {ℓ k : Fin (N.numHidden + 1)} (h : k ≠ ℓ)
    (β : Finset (Fin (N.postDim ℓ))) (val : ℝ) :
    (ofDeltaZBatch ℓ β val).δz k = 0 := by
  simp [ofDeltaZBatch, h]

/-- Coordinate shift `ofDeltaYCoord` updates only coordinate `i` of layer `ℓ`. -/
@[simp] theorem ofDeltaYCoord_δy_self_apply (ℓ : Fin (N.numHidden + 1))
    (i j : Fin (N.preDim ℓ)) (val : ℝ) :
    (ofDeltaYCoord ℓ i val).δy ℓ j = if j = i then val else 0 := by
  simp [ofDeltaYCoord]

/-- Coordinate shift `ofDeltaZCoord` updates only coordinate `i` of layer `ℓ`. -/
@[simp] theorem ofDeltaZCoord_δz_self_apply (ℓ : Fin (N.numHidden + 1))
    (i j : Fin (N.postDim ℓ)) (val : ℝ) :
    (ofDeltaZCoord ℓ i val).δz ℓ j = if j = i then val else 0 := by
  simp [ofDeltaZCoord]

/-- `ofDeltaYCoord` is the singleton-batch specialization of `ofDeltaYBatch`. -/
theorem ofDeltaYCoord_eq_batch (ℓ : Fin (N.numHidden + 1)) (i : Fin (N.preDim ℓ)) (val : ℝ) :
    ofDeltaYCoord ℓ i val = ofDeltaYBatch ℓ {i} val := by
  rfl

/-- `ofDeltaZCoord` is the singleton-batch specialization of `ofDeltaZBatch`. -/
theorem ofDeltaZCoord_eq_batch (ℓ : Fin (N.numHidden + 1)) (i : Fin (N.postDim ℓ)) (val : ℝ) :
    ofDeltaZCoord ℓ i val = ofDeltaZBatch ℓ {i} val := by
  rfl

/-- `ofDeltaYBatch` is a layer-`ℓ` pre-activation shift with indicator entries. -/
theorem ofDeltaYBatch_eq_ofDeltaY (ℓ : Fin (N.numHidden + 1)) (β : Finset (Fin (N.preDim ℓ)))
    (val : ℝ) :
    ofDeltaYBatch ℓ β val = ofDeltaY ℓ (fun i => if i ∈ β then val else 0) := by
  rfl

/-- `ofDeltaZBatch` is a layer-`ℓ` post-activation shift with indicator entries. -/
theorem ofDeltaZBatch_eq_ofDeltaZ (ℓ : Fin (N.numHidden + 1)) (β : Finset (Fin (N.postDim ℓ)))
    (val : ℝ) :
    ofDeltaZBatch ℓ β val = ofDeltaZ ℓ (fun i => if i ∈ β then val else 0) := by
  rfl

/-- A zero pre-activation shift equals `0`. -/
@[simp] theorem ofDeltaY_zero (ℓ : Fin (N.numHidden + 1)) :
    ofDeltaY (N := N) ℓ 0 = 0 := by
  ext
  · rfl
  · rename_i k j
    by_cases h : k = ℓ
    · subst h; simp
    · simp [h]
  · rfl

/-- A zero post-activation shift equals `0`. -/
@[simp] theorem ofDeltaZ_zero (ℓ : Fin (N.numHidden + 1)) :
    ofDeltaZ (N := N) ℓ 0 = 0 := by
  ext
  · rfl
  · rfl
  · rename_i k j
    by_cases h : k = ℓ
    · subst h; simp
    · simp [h]

/-- A zero batch pre-activation shift equals `0`. -/
@[simp] theorem ofDeltaYBatch_zero (ℓ : Fin (N.numHidden + 1)) (β : Finset (Fin (N.preDim ℓ))) :
    ofDeltaYBatch (N := N) ℓ β 0 = 0 := by
  rw [ofDeltaYBatch_eq_ofDeltaY]
  have : (fun i : Fin (N.preDim ℓ) => if i ∈ β then (0 : ℝ) else 0) = 0 := by ext; simp
  rw [this, ofDeltaY_zero]

/-- A zero batch post-activation shift equals `0`. -/
@[simp] theorem ofDeltaZBatch_zero (ℓ : Fin (N.numHidden + 1)) (β : Finset (Fin (N.postDim ℓ))) :
    ofDeltaZBatch (N := N) ℓ β 0 = 0 := by
  rw [ofDeltaZBatch_eq_ofDeltaZ]
  have : (fun i : Fin (N.postDim ℓ) => if i ∈ β then (0 : ℝ) else 0) = 0 := by ext; simp
  rw [this, ofDeltaZ_zero]

/-- A zero coordinate pre-activation shift equals `0`. -/
@[simp] theorem ofDeltaYCoord_zero (ℓ : Fin (N.numHidden + 1)) (i : Fin (N.preDim ℓ)) :
    ofDeltaYCoord (N := N) ℓ i 0 = 0 :=
  ofDeltaYBatch_zero ℓ {i}

@[simp] theorem ofDeltaYCoord_x₀ (ℓ : Fin (N.numHidden + 1)) (i : Fin (N.preDim ℓ)) (val : ℝ) :
    (ofDeltaYCoord ℓ i val).x₀ = 0 := by rfl

@[simp] theorem ofDeltaYCoord_δy_ne {ℓ k : Fin (N.numHidden + 1)} (h : k ≠ ℓ)
    (i : Fin (N.preDim ℓ)) (val : ℝ) :
    (ofDeltaYCoord ℓ i val).δy k = 0 := by
  simp [ofDeltaYCoord, h]

@[simp] theorem ofDeltaYCoord_δz (ℓ k : Fin (N.numHidden + 1)) (i : Fin (N.preDim ℓ)) (val : ℝ) :
    (ofDeltaYCoord ℓ i val).δz k = 0 := by rfl

end ShiftInput

namespace HybridNet

/-! ### Forward evaluation and safe-error invariance -/

/-- Post-activation feature map `z_ℓ + δz_ℓ` at layer `ℓ` under shifted inference `v`
(`main.tex:122, 137, 142, 177`). -/
def evalPost (N : HybridNet) (v : ShiftInput N) (ℓ : Fin (N.numHidden + 1)) :
    Fin (N.postDim ℓ) → ℝ :=
  let pre : Fin (N.preDim ℓ) → ℝ :=
    (N.wIn ℓ).mulVec v.x₀ +
      (∑ k : { k : Fin (N.numHidden + 1) // k < ℓ },
        (N.wPrev ℓ k.1 k.2).mulVec (evalPost N v k.1)) + N.bias ℓ
  (N.activation ℓ).apply (pre + v.δy ℓ) + v.δz ℓ
termination_by ℓ.val
decreasing_by exact k.2

/-- Pre-activation linear output `y_ℓ` (before adding `δy_ℓ`) at layer `ℓ` under shifted
inference `v` (`main.tex:122, 177`). -/
def evalPre (N : HybridNet) (v : ShiftInput N) (ℓ : Fin (N.numHidden + 1)) :
    Fin (N.preDim ℓ) → ℝ :=
  (N.wIn ℓ).mulVec v.x₀ +
    (∑ k : { k : Fin (N.numHidden + 1) // k < ℓ },
      (N.wPrev ℓ k.1 k.2).mulVec (N.evalPost v k.1)) + N.bias ℓ

/-- Unfolding equation for `evalPre` at layer `ℓ`. -/
theorem evalPre_eq (N : HybridNet) (v : ShiftInput N) (ℓ : Fin (N.numHidden + 1)) :
    N.evalPre v ℓ =
      (N.wIn ℓ).mulVec v.x₀ +
        (∑ k : { k : Fin (N.numHidden + 1) // k < ℓ },
          (N.wPrev ℓ k.1 k.2).mulVec (N.evalPost v k.1)) + N.bias ℓ := by
  rfl

/-- Unfolding equation relating `evalPost` and `evalPre` at layer `ℓ`. -/
theorem evalPost_eq (N : HybridNet) (v : ShiftInput N) (ℓ : Fin (N.numHidden + 1)) :
    N.evalPost v ℓ = (N.activation ℓ).apply (N.evalPre v ℓ + v.δy ℓ) + v.δz ℓ := by
  rw [evalPost]
  rfl

/-- Final shifted logits `F(v) = y_{ℓ_last}(v) + δy_{ℓ_last}` feeding into `argmax`
(`main.tex:183, 191, 328, 429`). -/
def evalLogits (N : HybridNet) (v : ShiftInput N) : Fin N.numClasses → ℝ :=
  N.evalPre v N.lastLayer + v.δy N.lastLayer

/-- Equation relating `evalLogits` to `evalPre` and `δy` at `lastLayer`. -/
theorem evalLogits_eq (N : HybridNet) (v : ShiftInput N) :
    N.evalLogits v = N.evalPre v N.lastLayer + v.δy N.lastLayer := by
  rfl

/-- Predicted class index `C(v) = argmax(F(v))` (`main.tex:183`). -/
noncomputable def classify (N : HybridNet) (v : ShiftInput N) : Fin N.numClasses :=
  have : NeZero N.numClasses := N.numClasses_neZero
  argmax (N.evalLogits v)

/-- Equation relating `classify` to `argmax (N.evalLogits v)`. -/
theorem classify_eq (N : HybridNet) (v : ShiftInput N) :
    let _ := N.numClasses_neZero
    N.classify v = argmax (N.evalLogits v) := by
  rfl

/-- Strict causality: `evalPost` at layer `ℓ` depends only on `x₀` and shifts at layers `≤ ℓ`. -/
theorem evalPost_congr_le (N : HybridNet) {u v : ShiftInput N} (hx : u.x₀ = v.x₀)
    (ℓ : Fin (N.numHidden + 1))
    (hy : ∀ k ≤ ℓ, u.δy k = v.δy k) (hz : ∀ k ≤ ℓ, u.δz k = v.δz k) :
    N.evalPost u ℓ = N.evalPost v ℓ := by
  induction hn : ℓ.val using Nat.strong_induction_on generalizing ℓ with
  | ind n ih =>
    rw [evalPost_eq, evalPost_eq]
    have hpre : N.evalPre u ℓ = N.evalPre v ℓ := by
      simp only [evalPre, hx]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      have hklt : k.1.val < n := hn ▸ k.2
      rw [ih k.1.val hklt k.1
        (fun j hj => hy j (le_trans hj (le_of_lt k.2)))
        (fun j hj => hz j (le_trans hj (le_of_lt k.2))) rfl]
    rw [hpre, hy ℓ le_rfl, hz ℓ le_rfl]

/-- Strict causality for pre-activation features: `evalPre` at layer `ℓ` depends only on `x₀`
and shifts at strictly earlier layers `k < ℓ`. -/
theorem evalPre_congr_lt (N : HybridNet) {u v : ShiftInput N} (hx : u.x₀ = v.x₀)
    (ℓ : Fin (N.numHidden + 1))
    (hy : ∀ k < ℓ, u.δy k = v.δy k) (hz : ∀ k < ℓ, u.δz k = v.δz k) :
    N.evalPre u ℓ = N.evalPre v ℓ := by
  simp only [evalPre, hx]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [N.evalPost_congr_le hx k.1
    (fun j hj => hy j (lt_of_le_of_lt hj k.2))
    (fun j hj => hz j (lt_of_le_of_lt hj k.2))]

/-- Adding shifts solely at layer `ℓ` never changes `evalPre` at layer `ℓ`. -/
theorem evalPre_add_layer_shifts (N : HybridNet) (v : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1))
    (δy : Fin (N.preDim ℓ) → ℝ) (δz : Fin (N.postDim ℓ) → ℝ) :
    N.evalPre (v + ShiftInput.ofDeltaY ℓ δy + ShiftInput.ofDeltaZ ℓ δz) ℓ = N.evalPre v ℓ := by
  apply N.evalPre_congr_lt (by simp) ℓ
  · intro k hk
    simp [ne_of_lt hk]
  · intro k hk
    simp [ne_of_lt hk]

/-- **Core Safe-Error Invariance Theorem** (`main.tex:270, 307, 324`):
if two shift inputs agree on `x₀` and on every layer other than `ℓ`, and produce the same
post-activation map at layer `ℓ`, then they produce identical post-activation maps at every layer
and identical final logits and classifications, regardless of network depth or DAG topology. -/
theorem safe_error_invariance_post (N : HybridNet) {u v : ShiftInput N}
    (ℓ : Fin (N.numHidden + 1))
    (hx : u.x₀ = v.x₀)
    (hy : ∀ k, k ≠ ℓ → u.δy k = v.δy k)
    (hz : ∀ k, k ≠ ℓ → u.δz k = v.δz k)
    (hpost : N.evalPost u ℓ = N.evalPost v ℓ) (m : Fin (N.numHidden + 1)) :
    N.evalPost u m = N.evalPost v m := by
  induction hn : m.val using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hmℓ : m = ℓ
    · subst hmℓ; exact hpost
    · rw [evalPost_eq, evalPost_eq]
      have hpre : N.evalPre u m = N.evalPre v m := by
        simp only [evalPre, hx]
        congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ih k.1.val (hn ▸ k.2) k.1 rfl]
      rw [hpre, hy m hmℓ, hz m hmℓ]

/-- Safe-error invariance for final logits (`main.tex:270, 326`). -/
theorem safe_error_invariance_logits (N : HybridNet) {u v : ShiftInput N}
    (ℓ : Fin (N.numHidden + 1)) (hℓ : ℓ ≠ N.lastLayer)
    (hx : u.x₀ = v.x₀)
    (hy : ∀ k, k ≠ ℓ → u.δy k = v.δy k)
    (hz : ∀ k, k ≠ ℓ → u.δz k = v.δz k)
    (hpost : N.evalPost u ℓ = N.evalPost v ℓ) :
    N.evalLogits u = N.evalLogits v := by
  simp only [evalLogits, evalPre, hx, hy N.lastLayer hℓ.symm]
  congr 3
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [N.safe_error_invariance_post ℓ hx hy hz hpost k.1]

/-- Safe-error invariance for classification output `C(v)` (`main.tex:270, 326`). -/
theorem safe_error_invariance_classify (N : HybridNet) {u v : ShiftInput N}
    (ℓ : Fin (N.numHidden + 1)) (hℓ : ℓ ≠ N.lastLayer)
    (hx : u.x₀ = v.x₀)
    (hy : ∀ k, k ≠ ℓ → u.δy k = v.δy k)
    (hz : ∀ k, k ≠ ℓ → u.δz k = v.δz k)
    (hpost : N.evalPost u ℓ = N.evalPost v ℓ) :
    N.classify u = N.classify v := by
  simp only [classify, N.safe_error_invariance_logits ℓ hℓ hx hy hz hpost]

/-- Shifting only `δy_{ℓ_last}` translates `evalLogits` by `δ` without affecting earlier layers. -/
theorem evalLogits_add_lastDeltaY (N : HybridNet) (v : ShiftInput N) (δ : Fin N.numClasses → ℝ) :
    N.evalLogits (v + ShiftInput.ofDeltaY N.lastLayer δ) = N.evalLogits v + δ := by
  have hpre : N.evalPre (v + ShiftInput.ofDeltaY N.lastLayer δ) N.lastLayer =
      N.evalPre v N.lastLayer := by
    apply N.evalPre_congr_lt (by simp) N.lastLayer
    · intro k hk; simp [ne_of_lt hk]
    · intro k _; simp
  simp only [evalLogits, hpre, ShiftInput.add_δy, ShiftInput.ofDeltaY_δy_self]
  abel

/-! ### Continuity of shifted forward evaluation -/

private theorem continuous_finset_sum_local {α β M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset β) {f : β → α → M} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous fun a => ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : α => (0 : M))
  | insert b t hb ih =>
    have hEq : (fun a => ∑ x ∈ insert b t, f x a) = fun a => f b a + ∑ x ∈ t, f x a :=
      funext fun a => Finset.sum_insert hb
    rw [hEq]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private theorem continuous_mulVec_apply {α : Type*} [TopologicalSpace α] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) {f : α → Fin n → ℝ} (hf : Continuous f) :
    Continuous (fun a => M.mulVec (f a)) := by
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finset_sum_local Finset.univ fun j _ => ?_
  exact continuous_const.mul ((continuous_apply j).comp hf)

/-- Continuity of `evalPost` along any continuous family of `ShiftInput`s. -/
theorem continuous_evalPost_of_continuous {α : Type*} [TopologicalSpace α]
    (N : HybridNet) (f : α → ShiftInput N)
    (hx : Continuous fun a => (f a).x₀)
    (hy : ∀ ℓ, Continuous fun a => (f a).δy ℓ)
    (hz : ∀ ℓ, Continuous fun a => (f a).δz ℓ)
    (ℓ : Fin (N.numHidden + 1)) :
    Continuous fun a => N.evalPost (f a) ℓ := by
  induction hn : ℓ.val using Nat.strong_induction_on generalizing ℓ with
  | ind n ih =>
    have hEq : (fun a => N.evalPost (f a) ℓ) =
        fun a => (N.activation ℓ).apply (N.evalPre (f a) ℓ + (f a).δy ℓ) + (f a).δz ℓ :=
      funext fun a => N.evalPost_eq (f a) ℓ
    rw [hEq]
    have hpre : Continuous fun a => N.evalPre (f a) ℓ := by
      simp only [evalPre]
      refine ((continuous_mulVec_apply (N.wIn ℓ) hx).add ?_).add continuous_const
      refine continuous_finset_sum_local Finset.univ fun k _ => ?_
      exact continuous_mulVec_apply (N.wPrev ℓ k.1 k.2) (ih k.1.val (hn ▸ k.2) k.1 rfl)
    exact ((N.activation ℓ).apply_continuous.comp (hpre.add (hy ℓ))).add (hz ℓ)

/-- Continuity of `evalLogits` along any continuous family of `ShiftInput`s. -/
theorem continuous_evalLogits_of_continuous {α : Type*} [TopologicalSpace α]
    (N : HybridNet) (f : α → ShiftInput N)
    (hx : Continuous fun a => (f a).x₀)
    (hy : ∀ ℓ, Continuous fun a => (f a).δy ℓ)
    (hz : ∀ ℓ, Continuous fun a => (f a).δz ℓ) :
    Continuous fun a => N.evalLogits (f a) := by
  simp only [evalLogits, evalPre]
  refine (((continuous_mulVec_apply (N.wIn N.lastLayer) hx).add ?_).add continuous_const).add
    (hy N.lastLayer)
  refine continuous_finset_sum_local Finset.univ fun k _ => ?_
  exact continuous_mulVec_apply (N.wPrev N.lastLayer k.1 k.2)
    (N.continuous_evalPost_of_continuous f hx hy hz k.1)

/-- Continuity of `evalLogits` as a function of a layer's pre-activation shift `δy_ℓ`. -/
@[fun_prop]
theorem continuous_evalLogits_deltaY (N : HybridNet) (v₀ : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) :
    Continuous fun δ : Fin (N.preDim ℓ) → ℝ =>
      N.evalLogits (v₀ + ShiftInput.ofDeltaY ℓ δ) := by
  apply N.continuous_evalLogits_of_continuous
  · simpa using continuous_const
  · intro k
    by_cases hk : k = ℓ
    · subst hk
      refine continuous_pi fun i => ?_
      have hEq : (fun δ : Fin (N.preDim k) → ℝ =>
          (v₀ + ShiftInput.ofDeltaY k δ).δy k i) = fun δ => v₀.δy k i + δ i := by
        ext δ; simp
      rw [hEq]
      exact continuous_const.add (continuous_apply i)
    · simpa [hk] using continuous_const
  · intro k
    simpa using continuous_const

/-- Continuity of `evalLogits` as a function of a layer's post-activation shift `δz_ℓ`. -/
@[fun_prop]
theorem continuous_evalLogits_deltaZ (N : HybridNet) (v₀ : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) :
    Continuous fun δ : Fin (N.postDim ℓ) → ℝ =>
      N.evalLogits (v₀ + ShiftInput.ofDeltaZ ℓ δ) := by
  apply N.continuous_evalLogits_of_continuous
  · simpa using continuous_const
  · intro k
    simpa using continuous_const
  · intro k
    by_cases hk : k = ℓ
    · subst hk
      refine continuous_pi fun i => ?_
      have hEq : (fun δ : Fin (N.postDim k) → ℝ =>
          (v₀ + ShiftInput.ofDeltaZ k δ).δz k i) = fun δ => v₀.δz k i + δ i := by
        ext δ; simp
      rw [hEq]
      exact continuous_const.add (continuous_apply i)
    · simpa [hk] using continuous_const

/-! ### Embedding `TauCeti.Neuromanifold.MLPSpec` into `HybridNet` -/

/-- Canonical ReLU `TauCeti.Neuromanifold.MLPSpec` of depth `L + 1` with given layer widths.
Exposed so layer widths reduce definitionally in dependent parameter and input types. -/
@[expose]
def reluMLPSpec {L : ℕ} (d : Fin (L + 2) → ℕ) : MLPSpec ℝ (L + 1) where
  width := d
  activation _ t := max 0 t

@[simp] theorem reluMLPSpec_width {L : ℕ} (d : Fin (L + 2) → ℕ) :
    (reluMLPSpec d).width = d := rfl

@[simp] theorem reluMLPSpec_activation {L : ℕ} (d : Fin (L + 2) → ℕ) (j : Fin L) (t : ℝ) :
    (reluMLPSpec d).activation j t = max 0 t := rfl

/-- Embed any ReLU `TauCeti.Neuromanifold.MLPSpec` with parameters `θ` into `HybridNet`.
Exposed so input/layer dimensions reduce definitionally in `ShiftInput` signatures. -/
@[expose]
def ofReLUMLP {L : ℕ} (d : Fin (L + 2) → ℕ) (hOut : 0 < d (Fin.last (L + 1)))
    (θ : (reluMLPSpec d).Parameters) : HybridNet where
  inDim := d 0
  numHidden := L
  preDim ℓ := d ℓ.succ
  postDim ℓ := d ℓ.succ
  numClasses_pos := by simpa [Fin.succ_last] using hOut
  wIn ℓ :=
    if h : ℓ.val = 0 then
      (θ ⟨0, Nat.succ_pos L⟩).1.submatrix
        (Fin.cast (congrArg d (Fin.ext (by simp [h])))) id
    else 0
  wPrev ℓ k _ :=
    if h : k.val + 1 = ℓ.val then
      (θ ℓ).1.submatrix id (Fin.cast (congrArg d (Fin.ext (by simp [h]))))
    else 0
  bias ℓ := (θ ℓ).2
  activation ℓ := if ℓ.val < L then .relu rfl else .identity rfl

/-- At zero intermediate shifts, `ofReLUMLP` reproduces `MLPSpec.evalPrefix` at every layer. -/
theorem evalPost_ofReLUMLP_ofX₀ {L : ℕ} (d : Fin (L + 2) → ℕ)
    (hOut : 0 < d (Fin.last (L + 1))) (θ : (reluMLPSpec d).Parameters)
    (x : Fin (d 0) → ℝ) (ℓ : Fin (L + 1)) :
    (ofReLUMLP d hOut θ).evalPost (ShiftInput.ofX₀ x) ℓ =
      (reluMLPSpec d).evalPrefix θ x ℓ.succ := by
  have hstep : ∀ (ℓ : Fin (L + 1)) (j : Fin (d ℓ.succ)),
      (ofReLUMLP d hOut θ).evalPost (ShiftInput.ofX₀ x) ℓ j =
        (reluMLPSpec d).layerActivation ℓ
          ((ofReLUMLP d hOut θ).evalPre (ShiftInput.ofX₀ x) ℓ j) := by
    intro ℓ j
    have hpost := congrFun ((ofReLUMLP d hOut θ).evalPost_eq (ShiftInput.ofX₀ x) ℓ) j
    have hpost' : (ofReLUMLP d hOut θ).evalPost (ShiftInput.ofX₀ x) ℓ j =
        (if ℓ.val < L then ActivationKind.relu (rfl : d ℓ.succ = d ℓ.succ)
          else ActivationKind.identity rfl).apply
          (fun r => (ofReLUMLP d hOut θ).evalPre (ShiftInput.ofX₀ x) ℓ r + 0) j + 0 := hpost
    rw [hpost', add_zero]
    by_cases hlt : ℓ.val < L
    · rw [MLPSpec.layerActivation_of_lt _ _ (by omega)]
      simp only [hlt, ↓reduceIte, ActivationKind.apply_relu, Fin.cast_refl, id_eq, add_zero,
        reluMLPSpec_activation]
    · rw [MLPSpec.layerActivation_of_val_add_one_eq _ _ (by omega)]
      simp only [hlt, ↓reduceIte, ActivationKind.apply_identity, Fin.cast_refl, id_eq, add_zero]
  induction ℓ using Fin.induction with
  | zero =>
    funext j
    rw [hstep 0 j, congrFun ((reluMLPSpec d).evalPrefix_succ θ x 0) j]
    congr 1
    have hsum : (∑ k : { k : Fin (L + 1) // k < 0 },
        ((ofReLUMLP d hOut θ).wPrev 0 k.1 k.2).mulVec
          ((ofReLUMLP d hOut θ).evalPost (ShiftInput.ofX₀ x) k.1)) = 0 :=
      Finset.sum_eq_zero fun k _ => (Fin.not_lt_zero k.1 k.2).elim
    have hpre : (ofReLUMLP d hOut θ).evalPre (ShiftInput.ofX₀ x) 0 j =
        ((ofReLUMLP d hOut θ).wIn 0).mulVec x j +
          (∑ k : { k : Fin (L + 1) // k < 0 },
            ((ofReLUMLP d hOut θ).wPrev 0 k.1 k.2).mulVec
              ((ofReLUMLP d hOut θ).evalPost (ShiftInput.ofX₀ x) k.1)) j +
          (θ 0).2 j := rfl
    refine hpre.trans ?_
    rw [hsum]
    have hzero : (reluMLPSpec d).evalPrefix θ x (Fin.castSucc 0) = x :=
      (reluMLPSpec d).evalPrefix_zero θ x
    rw [hzero]
    have h0j : (0 : Fin (d (0 : Fin (L + 1)).succ) → ℝ) j = 0 := rfl
    change ((ofReLUMLP d hOut θ).wIn 0).mulVec x j +
      (0 : Fin (d (0 : Fin (L + 1)).succ) → ℝ) j + (θ 0).2 j = _
    rw [h0j, add_zero]
    have hw0 : (ofReLUMLP d hOut θ).wIn 0 =
        (θ ⟨0, Nat.succ_pos L⟩).1.submatrix (Fin.cast rfl) id := by
      change (if h : (0 : Fin (L + 1)).val = 0 then _ else 0) = _
      simp only [Fin.val_zero, ↓reduceDIte]
      rfl
    rw [hw0]
    rfl
  | succ i ih =>
    funext j
    rw [hstep i.succ j, congrFun ((reluMLPSpec d).evalPrefix_succ θ x i.succ) j]
    congr 1
    have hprev :
        (∑ k : { k : Fin (L + 1) // k < i.succ },
          ((ofReLUMLP d hOut θ).wPrev i.succ k.1 k.2).mulVec
            ((ofReLUMLP d hOut θ).evalPost (ShiftInput.ofX₀ x) k.1)) =
        (θ i.succ).1.mulVec ((reluMLPSpec d).evalPrefix θ x i.succ.castSucc) := by
      let k₀ : { k : Fin (L + 1) // k < i.succ } := ⟨i.castSucc, Fin.castSucc_lt_succ⟩
      rw [Finset.sum_eq_single k₀]
      · rw [ih]
        ext r
        have hw : (ofReLUMLP d hOut θ).wPrev i.succ k₀.1 k₀.2 =
            (θ i.succ).1.submatrix id (Fin.cast (congrArg d (Fin.ext (by simp [k₀])))) := by
          have hk : k₀.1.val + 1 = i.succ.val := by simp [k₀]
          change (if h : k₀.1.val + 1 = i.succ.val then _ else 0) = _
          simp only [hk, ↓reduceDIte]
          rfl
        rw [hw]
        simp only [Matrix.mulVec, dotProduct]
        rfl
      · intro k _ hne
        have hne_val : k.1.val + 1 ≠ i.succ.val := by
          intro heq
          apply hne
          ext
          simpa [k₀] using Nat.succ.inj heq
        have hw0 : (ofReLUMLP d hOut θ).wPrev i.succ k.1 k.2 = 0 := by
          change (if h : k.1.val + 1 = i.succ.val then _ else 0) = 0
          simp only [hne_val, ↓reduceDIte]
        rw [hw0]
        exact Matrix.zero_mulVec _
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    have hpre : (ofReLUMLP d hOut θ).evalPre (ShiftInput.ofX₀ x) i.succ j =
        ((ofReLUMLP d hOut θ).wIn i.succ).mulVec x j +
          (∑ k : { k : Fin (L + 1) // k < i.succ },
            ((ofReLUMLP d hOut θ).wPrev i.succ k.1 k.2).mulVec
              ((ofReLUMLP d hOut θ).evalPost (ShiftInput.ofX₀ x) k.1)) j +
          (θ i.succ).2 j := rfl
    have hwIn : ((ofReLUMLP d hOut θ).wIn i.succ).mulVec x j = 0 := by
      have h0 : (ofReLUMLP d hOut θ).wIn i.succ = 0 := by
        simp only [ofReLUMLP, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        rfl
      rw [h0]
      exact congrFun (Matrix.zero_mulVec x) j
    refine hpre.trans ?_
    rw [hwIn, zero_add, hprev]

/-- At zero intermediate shifts, `ofReLUMLP` agrees identically with
`TauCeti.Neuromanifold.MLPSpec.realize`. -/
theorem evalLogits_ofReLUMLP_ofX₀ {L : ℕ} (d : Fin (L + 2) → ℕ)
    (hOut : 0 < d (Fin.last (L + 1))) (θ : (reluMLPSpec d).Parameters)
    (x : Fin (d 0) → ℝ) :
    (ofReLUMLP d hOut θ).evalLogits (ShiftInput.ofX₀ x) =
      (reluMLPSpec d).realize θ x ∘ Fin.cast (congrArg d (Fin.succ_last L)) := by
  have hlast := evalPost_ofReLUMLP_ofX₀ d hOut θ x (Fin.last L)
  have hpost := (ofReLUMLP d hOut θ).evalPost_eq (ShiftInput.ofX₀ x) (Fin.last L)
  ext j
  have hj := congrFun (hpost.symm.trans hlast) j
  have hj' : (ofReLUMLP d hOut θ).evalPre (ShiftInput.ofX₀ x) (Fin.last L) j =
      (reluMLPSpec d).evalPrefix θ x (Fin.last L).succ j := by
    have h1 : (if (Fin.last L).val < L then ActivationKind.relu (rfl : d (Fin.last L).succ = _)
        else ActivationKind.identity rfl).apply
        (fun r => (ofReLUMLP d hOut θ).evalPre (ShiftInput.ofX₀ x) (Fin.last L) r + 0) j + 0 =
        (reluMLPSpec d).evalPrefix θ x (Fin.last L).succ j := hj
    have h2 : (ActivationKind.identity (rfl : d (Fin.last L).succ = _)).apply
        (fun r => (ofReLUMLP d hOut θ).evalPre (ShiftInput.ofX₀ x) (Fin.last L) r + 0) j + 0 =
        (reluMLPSpec d).evalPrefix θ x (Fin.last L).succ j := by
      simpa only [Fin.val_last, lt_self_iff_false, ↓reduceIte] using h1
    have h3 : (ofReLUMLP d hOut θ).evalPre (ShiftInput.ofX₀ x) (Fin.last L) j + 0 + 0 =
        (reluMLPSpec d).evalPrefix θ x (Fin.last L).succ j := h2
    simpa only [add_zero] using h3
  have hlog : (ofReLUMLP d hOut θ).evalLogits (ShiftInput.ofX₀ x) j =
      (ofReLUMLP d hOut θ).evalPre (ShiftInput.ofX₀ x) (Fin.last L) j := by
    have h1 : (ofReLUMLP d hOut θ).evalLogits (ShiftInput.ofX₀ x) j =
        (ofReLUMLP d hOut θ).evalPre (ShiftInput.ofX₀ x) (Fin.last L) j + 0 := rfl
    simpa only [add_zero] using h1
  rw [hlog, hj']
  have hreal : ((reluMLPSpec d).realize θ x ∘ Fin.cast (congrArg d (Fin.succ_last L))) j =
      (reluMLPSpec d).evalPrefix θ x (Fin.last (L + 1))
        (Fin.cast (congrArg d (Fin.succ_last L)) j) :=
    congrFun ((reluMLPSpec d).realize_def θ x) _
  rw [hreal]
  have hcast : ∀ (a b : Fin (L + 2)) (hab : a = b) (j : Fin (d a)),
      (reluMLPSpec d).evalPrefix θ x a j =
        (reluMLPSpec d).evalPrefix θ x b (Fin.cast (congrArg d hab) j) := by
    rintro a _ rfl j; rfl
  exact hcast (Fin.last L).succ (Fin.last (L + 1)) (Fin.succ_last L) j

end HybridNet

/-! ### Critical points and criticality test (`main.tex:189-204, 326-334`) -/

/-- Strict critical-point condition on a logit vector `y` between classes `c₁ ≠ c₂`
(`main.tex:195-202`):
`y c₁ = y c₂` and `y c' < y c₁` for all `c' ∉ {c₁, c₂}`. -/
def IsCriticalLogits {C : ℕ} (y : Fin C → ℝ) (c₁ c₂ : Fin C) : Prop :=
  c₁ ≠ c₂ ∧ y c₁ = y c₂ ∧ ∀ c', c' ≠ c₁ → c' ≠ c₂ → y c' < y c₁

/-- Weak critical-point condition (allowing multi-way boundary ties): `c₁ ≠ c₂`, `y c₁ = y c₂`,
and `y c' ≤ y c₁` for all `c'`. -/
def IsWeakCriticalLogits {C : ℕ} (y : Fin C → ℝ) (c₁ c₂ : Fin C) : Prop :=
  c₁ ≠ c₂ ∧ y c₁ = y c₂ ∧ ∀ c', y c' ≤ y c₁

/-- Characterization of strict criticality on a logit vector. -/
theorem isCriticalLogits_iff {C : ℕ} (y : Fin C → ℝ) (c₁ c₂ : Fin C) :
    IsCriticalLogits y c₁ c₂ ↔
      c₁ ≠ c₂ ∧ y c₁ = y c₂ ∧ ∀ c', c' ≠ c₁ → c' ≠ c₂ → y c' < y c₁ := by
  rfl

/-- Characterization of weak criticality on a logit vector. -/
theorem isWeakCriticalLogits_iff {C : ℕ} (y : Fin C → ℝ) (c₁ c₂ : Fin C) :
    IsWeakCriticalLogits y c₁ c₂ ↔ c₁ ≠ c₂ ∧ y c₁ = y c₂ ∧ ∀ c', y c' ≤ y c₁ := by
  rfl

/-- Strict criticality implies weak criticality. -/
theorem IsCriticalLogits.toWeak {C : ℕ} {y : Fin C → ℝ} {c₁ c₂ : Fin C}
    (h : IsCriticalLogits y c₁ c₂) : IsWeakCriticalLogits y c₁ c₂ := by
  refine ⟨h.1, h.2.1, fun c' => ?_⟩
  by_cases h1 : c' = c₁
  · subst h1; exact le_rfl
  · by_cases h2 : c' = c₂
    · subst h2; exact le_of_eq h.2.1.symm
    · exact le_of_lt (h.2.2 c' h1 h2)

/-- Symmetry of strict criticality in `(c₁, c₂)`. -/
theorem IsCriticalLogits.symm {C : ℕ} {y : Fin C → ℝ} {c₁ c₂ : Fin C}
    (h : IsCriticalLogits y c₁ c₂) : IsCriticalLogits y c₂ c₁ :=
  ⟨h.1.symm, h.2.1.symm, fun c' h2 h1 => h.2.1 ▸ h.2.2 c' h1 h2⟩

/-- Strict criticality of a shifted input `v` in `N` between classes `c₁` and `c₂`
(`main.tex:189-203`). -/
def HybridNet.IsCritical (N : HybridNet) (v : ShiftInput N)
    (c₁ c₂ : Fin N.numClasses) : Prop :=
  IsCriticalLogits (N.evalLogits v) c₁ c₂

/-- Characterization of strict criticality in a `HybridNet`. -/
theorem HybridNet.isCritical_iff (N : HybridNet) (v : ShiftInput N)
    (c₁ c₂ : Fin N.numClasses) :
    N.IsCritical v c₁ c₂ ↔
      c₁ ≠ c₂ ∧ N.evalLogits v c₁ = N.evalLogits v c₂ ∧
      ∀ c', c' ≠ c₁ → c' ≠ c₂ → N.evalLogits v c' < N.evalLogits v c₁ := by
  rfl

/-- Weak criticality of a shifted input `v` in `N` between classes `c₁` and `c₂`. -/
def HybridNet.IsWeakCritical (N : HybridNet) (v : ShiftInput N)
    (c₁ c₂ : Fin N.numClasses) : Prop :=
  IsWeakCriticalLogits (N.evalLogits v) c₁ c₂

/-- Characterization of weak criticality in a `HybridNet`. -/
theorem HybridNet.isWeakCritical_iff (N : HybridNet) (v : ShiftInput N)
    (c₁ c₂ : Fin N.numClasses) :
    N.IsWeakCritical v c₁ c₂ ↔
      c₁ ≠ c₂ ∧ N.evalLogits v c₁ = N.evalLogits v c₂ ∧
      ∀ c', N.evalLogits v c' ≤ N.evalLogits v c₁ := by
  rfl

/-- The two-query criticality test of Section 4.1 (`main.tex:328-333`):
perturbing `y_{last, c₁}` by `+ε` yields class `c₁`, and perturbing `y_{last, c₂}` by `+ε`
yields class `c₂`. -/
def HybridNet.PassesCriticalityTest (N : HybridNet) (v : ShiftInput N)
    (c₁ c₂ : Fin N.numClasses) (ε : ℝ) : Prop :=
  N.classify (v + ShiftInput.ofDeltaYCoord N.lastLayer c₁ ε) = c₁ ∧
  N.classify (v + ShiftInput.ofDeltaYCoord N.lastLayer c₂ ε) = c₂

/-- Characterization of `HybridNet.PassesCriticalityTest`. -/
theorem HybridNet.passesCriticalityTest_iff (N : HybridNet) (v : ShiftInput N)
    (c₁ c₂ : Fin N.numClasses) (ε : ℝ) :
    N.PassesCriticalityTest v c₁ c₂ ε ↔
      N.classify (v + ShiftInput.ofDeltaYCoord N.lastLayer c₁ ε) = c₁ ∧
      N.classify (v + ShiftInput.ofDeltaYCoord N.lastLayer c₂ ε) = c₂ := by
  rfl

/-- Local criticality sensitivity of a batch `β` of post-activation features at layer `ℓ`:
any nonzero uniform shift `t ≠ 0` applied to `z_{ℓ, β}` breaks criticality between `c₁` and `c₂`
(`main.tex:307, 324, 334, 505`). -/
def HybridNet.IsBatchSensitive (N : HybridNet) (v : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) (β : Finset (Fin (N.postDim ℓ)))
    (c₁ c₂ : Fin N.numClasses) : Prop :=
  ∀ t : ℝ, t ≠ 0 → ¬ N.IsCritical (v + ShiftInput.ofDeltaZBatch ℓ β t) c₁ c₂

/-- Characterization of `HybridNet.IsBatchSensitive`. -/
theorem HybridNet.isBatchSensitive_iff (N : HybridNet) (v : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) (β : Finset (Fin (N.postDim ℓ)))
    (c₁ c₂ : Fin N.numClasses) :
    N.IsBatchSensitive v ℓ β c₁ c₂ ↔
      ∀ t : ℝ, t ≠ 0 → ¬ N.IsCritical (v + ShiftInput.ofDeltaZBatch ℓ β t) c₁ c₂ := by
  rfl

/-- Safe-error invariance preserves strict criticality (`main.tex:326`). -/
theorem HybridNet.safe_error_invariance_isCritical (N : HybridNet) {u v : ShiftInput N}
    (ℓ : Fin (N.numHidden + 1)) (hℓ : ℓ ≠ N.lastLayer)
    (hx : u.x₀ = v.x₀)
    (hy : ∀ k, k ≠ ℓ → u.δy k = v.δy k)
    (hz : ∀ k, k ≠ ℓ → u.δz k = v.δz k)
    (hpost : N.evalPost u ℓ = N.evalPost v ℓ)
    {c₁ c₂ : Fin N.numClasses} :
    N.IsCritical u c₁ c₂ ↔ N.IsCritical v c₁ c₂ := by
  simp only [IsCritical, N.safe_error_invariance_logits ℓ hℓ hx hy hz hpost]

end Papers.arxiv_2209_06373
