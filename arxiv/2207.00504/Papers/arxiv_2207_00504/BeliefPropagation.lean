module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v2),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph
public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2207_00504.Model

import PaperLib.Probability.GraphicalModel.BeliefPropagation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Finite-Temperature Belief Propagation and Tree Exactness on Tanner Graphs

This module formalizes finite-temperature Belief Propagation (BP), the Bethe free energy, average
BP internal energy, and exactness of BP fixed points, single-site marginals, and the Bethe free
energy on acyclic / tree Tanner graphs (`arXiv:2207.00504v2`, Section II.C) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). See `MaxSumLimit`, `BetheEnergy`, and
`BetheEnergyExactness` for the `β → ∞` zero-temperature Max-Sum limit and Bethe minimal energy.

## Source correspondence

* `sections/definitions.tex:75-111`: finite-`β` BP fixed-point equations `(85)-(86)`, marginals
  `(91)`, Bethe free energy `(96)-(106)`, average energy `(110)`, and tree exactness.
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset

private lemma zmod2_sum_univ (f : ZMod 2 → ℝ) : ∑ b : ZMod 2, f b = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

/-- Splitting a sum over variable neighbors `G.vnNeighbors a` at a distinguished neighbor `i`. -/
theorem vnNeighbors_erase_sum {V F M : Type*} [Fintype V] [Fintype F] [AddCommMonoid M]
    [DecidableEq V] (G : TannerGraph V F) {a : F} {i : V} (hi : i ∈ G.vnNeighbors a)
    (f : ↥(G.vnNeighbors a) → M) :
    (∑ k : ↥(G.vnNeighbors a), f k) = f ⟨i, hi⟩ +
      ∑ j : ↥((G.vnNeighbors a).erase i), f ⟨j.1, Finset.mem_of_mem_erase j.2⟩ := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨i, hi⟩)]
  refine congrArg (_ + ·) (Finset.sum_bij (fun k hk ↦ ⟨k.1, Finset.mem_erase.mpr
    ⟨fun hki ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext hki), k.2⟩⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun p : ↥((G.vnNeighbors a).erase i) ↦ p.1) h))
    (fun j _ ↦ ⟨⟨j.1, Finset.mem_of_mem_erase j.2⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
    fun _ _ ↦ rfl)

/-! ### 1. Finite-Temperature Belief Propagation and Bethe Free Energy -/

section FiniteTempBP

variable {V F : Type*} [Fintype V] [Fintype F]

/-- Variable-to-factor Belief Propagation message family `m_{i → a}(x_i)`. -/
abbrev BPVarMsg (V F : Type*) := V → F → ZMod 2 → ℝ

/-- Factor-to-variable Belief Propagation message family `mHat_{a → i}(x_i)`. -/
abbrev BPFactorMsg (V F : Type*) := F → V → ZMod 2 → ℝ

/-- Unnormalized variable-to-factor BP update `exp(β s_i σ_i) ∏_{b ∈ ∂i \ a} mHat_{b→i}(x_i)`. -/
noncomputable def unnormBPVar (G : TannerGraph V F) [DecidableEq F] (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) (i : V) (a : F) (x_i : ZMod 2) : ℝ :=
  Real.exp (β * s i * spinOfBit x_i) * ∏ b ∈ (G.checkNeighbors i).erase a, mHat b i x_i
/-- Definitional unfolding of `unnormBPVar`. -/
theorem unnormBPVar_def (G : TannerGraph V F) [DecidableEq F] (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) : unnormBPVar G β s mHat = fun i a x_i ↦
      Real.exp (β * s i * spinOfBit x_i) * ∏ b ∈ (G.checkNeighbors i).erase a, mHat b i x_i := by
  rfl
/-- Pointwise evaluation of `unnormBPVar`. -/
@[simp, grind =] theorem unnormBPVar_apply (G : TannerGraph V F) [DecidableEq F] (β : ℝ)
    (s : V → ℝ) (mHat : BPFactorMsg V F) (i : V) (a : F) (x_i : ZMod 2) :
    unnormBPVar G β s mHat i a x_i = Real.exp (β * s i * spinOfBit x_i) *
      ∏ b ∈ (G.checkNeighbors i).erase a, mHat b i x_i := by rfl

/-- Normalization constant `z_{i → a}` of the variable-to-factor BP update. -/
noncomputable def zVar (G : TannerGraph V F) [DecidableEq F] (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) (i : V) (a : F) : ℝ :=
  ∑ x_i : ZMod 2, unnormBPVar G β s mHat i a x_i
/-- Definitional unfolding of `zVar`. -/
theorem zVar_def (G : TannerGraph V F) [DecidableEq F] (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) :
    zVar G β s mHat = fun i a ↦ ∑ x_i : ZMod 2, unnormBPVar G β s mHat i a x_i := by rfl
/-- Pointwise evaluation of `zVar`. -/
@[simp, grind =] theorem zVar_apply (G : TannerGraph V F) [DecidableEq F] (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) (i : V) (a : F) :
    zVar G β s mHat i a = ∑ x_i : ZMod 2, unnormBPVar G β s mHat i a x_i := by rfl

/-- Normalized variable-to-factor BP update. -/
noncomputable def bpVarStep (G : TannerGraph V F) [DecidableEq F] (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) (i : V) (a : F) (x_i : ZMod 2) : ℝ :=
  unnormBPVar G β s mHat i a x_i / zVar G β s mHat i a
/-- Definitional unfolding of `bpVarStep`. -/
theorem bpVarStep_def (G : TannerGraph V F) [DecidableEq F] (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) : bpVarStep G β s mHat =
      fun i a x_i ↦ unnormBPVar G β s mHat i a x_i / zVar G β s mHat i a := by rfl
/-- Pointwise evaluation of `bpVarStep`. -/
@[simp, grind =] theorem bpVarStep_apply (G : TannerGraph V F) [DecidableEq F] (β : ℝ)
    (s : V → ℝ) (mHat : BPFactorMsg V F) (i : V) (a : F) (x_i : ZMod 2) :
    bpVarStep G β s mHat i a x_i = unnormBPVar G β s mHat i a x_i / zVar G β s mHat i a := by rfl

/-- Unnormalized hard-constraint factor-to-variable BP update. -/
noncomputable def unnormBPFactor (G : TannerGraph V F) [DecidableEq V] (m : BPVarMsg V F)
    (a : F) (i : V) (x_i : ZMod 2) : ℝ :=
  ∑ y : ↥((G.vnNeighbors a).erase i) → ZMod 2,
    if x_i + ∑ j, y j = 0 then ∏ j : ↥((G.vnNeighbors a).erase i), m j.1 a (y j) else 0
/-- Definitional unfolding of `unnormBPFactor`. -/
theorem unnormBPFactor_def (G : TannerGraph V F) [DecidableEq V] (m : BPVarMsg V F) :
    unnormBPFactor G m = fun a i x_i ↦ ∑ y : ↥((G.vnNeighbors a).erase i) → ZMod 2,
      if x_i + ∑ j, y j = 0 then ∏ j : ↥((G.vnNeighbors a).erase i), m j.1 a (y j) else 0 := by
  rfl
/-- Pointwise evaluation of `unnormBPFactor`. -/
@[simp, grind =] theorem unnormBPFactor_apply (G : TannerGraph V F) [DecidableEq V]
    (m : BPVarMsg V F) (a : F) (i : V) (x_i : ZMod 2) : unnormBPFactor G m a i x_i =
      ∑ y : ↥((G.vnNeighbors a).erase i) → ZMod 2, if x_i + ∑ j, y j = 0 then
        ∏ j : ↥((G.vnNeighbors a).erase i), m j.1 a (y j) else 0 := by rfl

/-- Normalization constant `zHat_{a → i}` of the hard-constraint factor-to-variable BP update. -/
noncomputable def zFactor (G : TannerGraph V F) [DecidableEq V] (m : BPVarMsg V F)
    (a : F) (i : V) : ℝ := ∑ x_i : ZMod 2, unnormBPFactor G m a i x_i
/-- Definitional unfolding of `zFactor`. -/
theorem zFactor_def (G : TannerGraph V F) [DecidableEq V] (m : BPVarMsg V F) :
    zFactor G m = fun a i ↦ ∑ x_i : ZMod 2, unnormBPFactor G m a i x_i := by rfl
/-- Pointwise evaluation of `zFactor`. -/
@[simp, grind =] theorem zFactor_apply (G : TannerGraph V F) [DecidableEq V] (m : BPVarMsg V F)
    (a : F) (i : V) : zFactor G m a i = ∑ x_i : ZMod 2, unnormBPFactor G m a i x_i := by rfl

/-- Normalized hard-constraint factor-to-variable BP update. -/
noncomputable def bpFactorStep (G : TannerGraph V F) [DecidableEq V] (m : BPVarMsg V F)
    (a : F) (i : V) (x_i : ZMod 2) : ℝ := unnormBPFactor G m a i x_i / zFactor G m a i
/-- Definitional unfolding of `bpFactorStep`. -/
theorem bpFactorStep_def (G : TannerGraph V F) [DecidableEq V] (m : BPVarMsg V F) :
    bpFactorStep G m = fun a i x_i ↦ unnormBPFactor G m a i x_i / zFactor G m a i := by rfl
/-- Pointwise evaluation of `bpFactorStep`. -/
@[simp, grind =] theorem bpFactorStep_apply (G : TannerGraph V F) [DecidableEq V]
    (m : BPVarMsg V F) (a : F) (i : V) (x_i : ZMod 2) :
    bpFactorStep G m a i x_i = unnormBPFactor G m a i x_i / zFactor G m a i := by rfl

/-- Unnormalized soft-`J` factor-to-variable BP update. -/
noncomputable def unnormSoftBPFactor (G : TannerGraph V F) [DecidableEq V] (β J : ℝ)
    (m : BPVarMsg V F) (a : F) (i : V) (x_i : ZMod 2) : ℝ :=
  ∑ y : ↥((G.vnNeighbors a).erase i) → ZMod 2, Real.exp (β * J * ((∏ j : ↥(G.vnNeighbors a),
    spinOfBit (if hj : j.1 = i then x_i else y ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩)) - 1)) *
      ∏ j : ↥((G.vnNeighbors a).erase i), m j.1 a (y j)
/-- Definitional unfolding of `unnormSoftBPFactor`. -/
theorem unnormSoftBPFactor_def (G : TannerGraph V F) [DecidableEq V] (β J : ℝ)
    (m : BPVarMsg V F) : unnormSoftBPFactor G β J m = fun a i x_i ↦
      ∑ y : ↥((G.vnNeighbors a).erase i) → ZMod 2, Real.exp (β * J * ((∏ j : ↥(G.vnNeighbors a),
        spinOfBit (if hj : j.1 = i then x_i else
          y ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩)) - 1)) *
        ∏ j : ↥((G.vnNeighbors a).erase i), m j.1 a (y j) := by rfl
/-- Pointwise evaluation of `unnormSoftBPFactor`. -/
@[simp, grind =] theorem unnormSoftBPFactor_apply (G : TannerGraph V F) [DecidableEq V] (β J : ℝ)
    (m : BPVarMsg V F) (a : F) (i : V) (x_i : ZMod 2) : unnormSoftBPFactor G β J m a i x_i =
      ∑ y : ↥((G.vnNeighbors a).erase i) → ZMod 2, Real.exp (β * J * ((∏ j : ↥(G.vnNeighbors a),
        spinOfBit (if hj : j.1 = i then x_i else
          y ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩)) - 1)) *
        ∏ j : ↥((G.vnNeighbors a).erase i), m j.1 a (y j) := by rfl

/-- Normalization constant of the soft-`J` factor-to-variable BP update. -/
noncomputable def zSoftFactor (G : TannerGraph V F) [DecidableEq V] (β J : ℝ)
    (m : BPVarMsg V F) (a : F) (i : V) : ℝ := ∑ x_i : ZMod 2, unnormSoftBPFactor G β J m a i x_i
/-- Definitional unfolding of `zSoftFactor`. -/
theorem zSoftFactor_def (G : TannerGraph V F) [DecidableEq V] (β J : ℝ) (m : BPVarMsg V F) :
    zSoftFactor G β J m = fun a i ↦ ∑ x_i : ZMod 2, unnormSoftBPFactor G β J m a i x_i := by rfl
/-- Pointwise evaluation of `zSoftFactor`. -/
@[simp, grind =] theorem zSoftFactor_apply (G : TannerGraph V F) [DecidableEq V] (β J : ℝ)
    (m : BPVarMsg V F) (a : F) (i : V) :
    zSoftFactor G β J m a i = ∑ x_i : ZMod 2, unnormSoftBPFactor G β J m a i x_i := by rfl

/-- Normalized soft-`J` factor-to-variable BP update. -/
noncomputable def softBPFactorStep (G : TannerGraph V F) [DecidableEq V] (β J : ℝ)
    (m : BPVarMsg V F) (a : F) (i : V) (x_i : ZMod 2) : ℝ :=
  unnormSoftBPFactor G β J m a i x_i / zSoftFactor G β J m a i
/-- Definitional unfolding of `softBPFactorStep`. -/
theorem softBPFactorStep_def (G : TannerGraph V F) [DecidableEq V] (β J : ℝ) (m : BPVarMsg V F) :
    softBPFactorStep G β J m =
      fun a i x_i ↦ unnormSoftBPFactor G β J m a i x_i / zSoftFactor G β J m a i := by rfl
/-- Pointwise evaluation of `softBPFactorStep`. -/
@[simp, grind =] theorem softBPFactorStep_apply (G : TannerGraph V F) [DecidableEq V] (β J : ℝ)
    (m : BPVarMsg V F) (a : F) (i : V) (x_i : ZMod 2) : softBPFactorStep G β J m a i x_i =
      unnormSoftBPFactor G β J m a i x_i / zSoftFactor G β J m a i := by rfl

/-- Predicate asserting `(m, mHat)` solves the finite-`β` BP fixed-point equations on `G`. -/
def IsBPFixedPoint (G : TannerGraph V F) [DecidableEq V] [DecidableEq F]
    (β : ℝ) (s : V → ℝ) (m : BPVarMsg V F) (mHat : BPFactorMsg V F) : Prop :=
  (∀ i a, G.adj i a → m i a = bpVarStep G β s mHat i a) ∧
    (∀ a i, G.adj i a → mHat a i = bpFactorStep G m a i)
/-- Definitional unfolding of `IsBPFixedPoint`. -/
theorem isBPFixedPoint_def (G : TannerGraph V F) [DecidableEq V] [DecidableEq F]
    (β : ℝ) (s : V → ℝ) (m : BPVarMsg V F) (mHat : BPFactorMsg V F) :
    IsBPFixedPoint G β s m mHat = ((∀ i a, G.adj i a → m i a = bpVarStep G β s mHat i a) ∧
      (∀ a i, G.adj i a → mHat a i = bpFactorStep G m a i)) := by rfl
/-- Characterization of `IsBPFixedPoint`. -/
@[simp, grind =] theorem isBPFixedPoint_iff (G : TannerGraph V F) [DecidableEq V] [DecidableEq F]
    (β : ℝ) (s : V → ℝ) (m : BPVarMsg V F) (mHat : BPFactorMsg V F) :
    IsBPFixedPoint G β s m mHat ↔ (∀ i a, G.adj i a → m i a = bpVarStep G β s mHat i a) ∧
      (∀ a i, G.adj i a → mHat a i = bpFactorStep G m a i) := by rfl

/-- Soft-`J` BP fixed-point equations on every edge of `G`. -/
def IsSoftBPFixedPoint (G : TannerGraph V F) [DecidableEq V] [DecidableEq F]
    (β J : ℝ) (s : V → ℝ) (m : BPVarMsg V F) (mHat : BPFactorMsg V F) : Prop :=
  (∀ i a, G.adj i a → m i a = bpVarStep G β s mHat i a) ∧
    (∀ a i, G.adj i a → mHat a i = softBPFactorStep G β J m a i)
/-- Definitional unfolding of `IsSoftBPFixedPoint`. -/
theorem isSoftBPFixedPoint_def (G : TannerGraph V F) [DecidableEq V] [DecidableEq F]
    (β J : ℝ) (s : V → ℝ) (m : BPVarMsg V F) (mHat : BPFactorMsg V F) :
    IsSoftBPFixedPoint G β J s m mHat = ((∀ i a, G.adj i a → m i a = bpVarStep G β s mHat i a) ∧
      (∀ a i, G.adj i a → mHat a i = softBPFactorStep G β J m a i)) := by rfl
/-- Characterization of `IsSoftBPFixedPoint`. -/
@[simp, grind =] theorem isSoftBPFixedPoint_iff (G : TannerGraph V F) [DecidableEq V]
    [DecidableEq F] (β J : ℝ) (s : V → ℝ) (m : BPVarMsg V F) (mHat : BPFactorMsg V F) :
    IsSoftBPFixedPoint G β J s m mHat ↔ (∀ i a, G.adj i a → m i a = bpVarStep G β s mHat i a) ∧
      (∀ a i, G.adj i a → mHat a i = softBPFactorStep G β J m a i) := by rfl

/-- Unnormalized single-site BP belief. -/
noncomputable def unnormBPMarginal (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) (i : V) (x_i : ZMod 2) : ℝ :=
  Real.exp (β * s i * spinOfBit x_i) * ∏ a ∈ G.checkNeighbors i, mHat a i x_i
/-- Definitional unfolding of `unnormBPMarginal`. -/
theorem unnormBPMarginal_def (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) : unnormBPMarginal G β s mHat = fun i x_i ↦
      Real.exp (β * s i * spinOfBit x_i) * ∏ a ∈ G.checkNeighbors i, mHat a i x_i := by rfl
/-- Pointwise evaluation of `unnormBPMarginal`. -/
@[simp, grind =] theorem unnormBPMarginal_apply (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) (i : V) (x_i : ZMod 2) : unnormBPMarginal G β s mHat i x_i =
      Real.exp (β * s i * spinOfBit x_i) * ∏ a ∈ G.checkNeighbors i, mHat a i x_i := by rfl

/-- Partition normalization `Z_i` for variable node `i`. -/
noncomputable def betheVarZ (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) (i : V) : ℝ := ∑ x_i : ZMod 2, unnormBPMarginal G β s mHat i x_i
/-- Definitional unfolding of `betheVarZ`. -/
theorem betheVarZ_def (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) (mHat : BPFactorMsg V F) :
    betheVarZ G β s mHat = fun i ↦ ∑ x_i : ZMod 2, unnormBPMarginal G β s mHat i x_i := by rfl
/-- Pointwise evaluation of `betheVarZ`. -/
@[simp, grind =] theorem betheVarZ_apply (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) (i : V) :
    betheVarZ G β s mHat i = ∑ x_i : ZMod 2, unnormBPMarginal G β s mHat i x_i := by rfl

/-- Single-site BP marginal probability `μ_i(x_i)`. -/
noncomputable def bpMarginal (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) (i : V) (x_i : ZMod 2) : ℝ :=
  unnormBPMarginal G β s mHat i x_i / betheVarZ G β s mHat i
/-- Definitional unfolding of `bpMarginal`. -/
theorem bpMarginal_def (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) (mHat : BPFactorMsg V F) :
    bpMarginal G β s mHat =
      fun i x_i ↦ unnormBPMarginal G β s mHat i x_i / betheVarZ G β s mHat i := by rfl
/-- Pointwise evaluation of `bpMarginal`. -/
@[simp, grind =] theorem bpMarginal_apply (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) (i : V) (x_i : ZMod 2) :
    bpMarginal G β s mHat i x_i = unnormBPMarginal G β s mHat i x_i / betheVarZ G β s mHat i := by
  rfl

/-- Hard-constraint factor partition term `Z_a`. -/
noncomputable def betheFactorZ [DecidableEq V] (G : TannerGraph V F) (m : BPVarMsg V F) (a : F) :
    ℝ :=
  ∑ x : ↥(G.vnNeighbors a) → ZMod 2,
    if ∑ j, x j = 0 then ∏ j : ↥(G.vnNeighbors a), m j.1 a (x j) else 0
/-- Definitional unfolding of `betheFactorZ`. -/
theorem betheFactorZ_def [DecidableEq V] (G : TannerGraph V F) (m : BPVarMsg V F) :
    betheFactorZ G m = fun a ↦ ∑ x : ↥(G.vnNeighbors a) → ZMod 2,
      if ∑ j, x j = 0 then ∏ j : ↥(G.vnNeighbors a), m j.1 a (x j) else 0 := by rfl
/-- Pointwise evaluation of `betheFactorZ`. -/
@[simp, grind =] theorem betheFactorZ_apply [DecidableEq V] (G : TannerGraph V F)
    (m : BPVarMsg V F) (a : F) : betheFactorZ G m a = ∑ x : ↥(G.vnNeighbors a) → ZMod 2,
      if ∑ j, x j = 0 then ∏ j : ↥(G.vnNeighbors a), m j.1 a (x j) else 0 := by rfl

/-- Soft-`J` factor partition term `Z_a`. -/
noncomputable def softBetheFactorZ [DecidableEq V] (G : TannerGraph V F) (β J : ℝ)
    (m : BPVarMsg V F) (a : F) : ℝ :=
  ∑ x : ↥(G.vnNeighbors a) → ZMod 2,
    Real.exp (β * J * ((∏ j : ↥(G.vnNeighbors a), spinOfBit (x j)) - 1)) *
      ∏ j : ↥(G.vnNeighbors a), m j.1 a (x j)
/-- Definitional unfolding of `softBetheFactorZ`. -/
theorem softBetheFactorZ_def [DecidableEq V] (G : TannerGraph V F) (β J : ℝ) (m : BPVarMsg V F) :
    softBetheFactorZ G β J m = fun a ↦ ∑ x : ↥(G.vnNeighbors a) → ZMod 2,
      Real.exp (β * J * ((∏ j : ↥(G.vnNeighbors a), spinOfBit (x j)) - 1)) *
        ∏ j : ↥(G.vnNeighbors a), m j.1 a (x j) := by rfl
/-- Pointwise evaluation of `softBetheFactorZ`. -/
@[simp, grind =] theorem softBetheFactorZ_apply [DecidableEq V] (G : TannerGraph V F) (β J : ℝ)
    (m : BPVarMsg V F) (a : F) :
    softBetheFactorZ G β J m a = ∑ x : ↥(G.vnNeighbors a) → ZMod 2,
      Real.exp (β * J * ((∏ j : ↥(G.vnNeighbors a), spinOfBit (x j)) - 1)) *
        ∏ j : ↥(G.vnNeighbors a), m j.1 a (x j) := by rfl

omit [Fintype V] [Fintype F] in
/-- Edge partition term `Z_{ia}`. -/
noncomputable def betheEdgeZ (m : BPVarMsg V F) (mHat : BPFactorMsg V F) (i : V) (a : F) : ℝ :=
  ∑ x_i : ZMod 2, m i a x_i * mHat a i x_i
omit [Fintype V] [Fintype F] in
/-- Definitional unfolding of `betheEdgeZ`. -/
theorem betheEdgeZ_def (m : BPVarMsg V F) (mHat : BPFactorMsg V F) :
    betheEdgeZ m mHat = fun i a ↦ ∑ x_i : ZMod 2, m i a x_i * mHat a i x_i := by rfl
omit [Fintype V] [Fintype F] in
/-- Pointwise evaluation of `betheEdgeZ`. -/
@[simp, grind =] theorem betheEdgeZ_apply (m : BPVarMsg V F) (mHat : BPFactorMsg V F)
    (i : V) (a : F) : betheEdgeZ m mHat i a = ∑ x_i : ZMod 2, m i a x_i * mHat a i x_i := by rfl

/-- Bethe free energy `F^{Bethe}` for hard constraints. -/
noncomputable def betheFreeEnergy [DecidableEq V] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (m : BPVarMsg V F) (mHat : BPFactorMsg V F) : ℝ :=
  ∑ e ∈ G.edgeFinset, (1 / β) * Real.log (betheEdgeZ m mHat e.1 e.2) -
    ∑ a : F, (1 / β) * Real.log (betheFactorZ G m a) -
    ∑ i : V, (1 / β) * Real.log (betheVarZ G β s mHat i)
/-- Definitional unfolding of `betheFreeEnergy`. -/
theorem betheFreeEnergy_def [DecidableEq V] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (m : BPVarMsg V F) (mHat : BPFactorMsg V F) : betheFreeEnergy G β s m mHat =
      ∑ e ∈ G.edgeFinset, (1 / β) * Real.log (betheEdgeZ m mHat e.1 e.2) -
        ∑ a : F, (1 / β) * Real.log (betheFactorZ G m a) -
        ∑ i : V, (1 / β) * Real.log (betheVarZ G β s mHat i) := by rfl
/-- Pointwise evaluation of `betheFreeEnergy`. -/
@[simp, grind =] theorem betheFreeEnergy_apply [DecidableEq V] (G : TannerGraph V F) (β : ℝ)
    (s : V → ℝ) (m : BPVarMsg V F) (mHat : BPFactorMsg V F) :
    betheFreeEnergy G β s m mHat =
      ∑ e ∈ G.edgeFinset, (1 / β) * Real.log (betheEdgeZ m mHat e.1 e.2) -
        ∑ a : F, (1 / β) * Real.log (betheFactorZ G m a) -
        ∑ i : V, (1 / β) * Real.log (betheVarZ G β s mHat i) := by rfl

/-- Soft-`J` Bethe free energy. -/
noncomputable def softBetheFreeEnergy [DecidableEq V] (G : TannerGraph V F) (β J : ℝ) (s : V → ℝ)
    (m : BPVarMsg V F) (mHat : BPFactorMsg V F) : ℝ :=
  ∑ e ∈ G.edgeFinset, (1 / β) * Real.log (betheEdgeZ m mHat e.1 e.2) -
    ∑ a : F, (1 / β) * Real.log (softBetheFactorZ G β J m a) -
    ∑ i : V, (1 / β) * Real.log (betheVarZ G β s mHat i)
/-- Definitional unfolding of `softBetheFreeEnergy`. -/
theorem softBetheFreeEnergy_def [DecidableEq V] (G : TannerGraph V F) (β J : ℝ) (s : V → ℝ)
    (m : BPVarMsg V F) (mHat : BPFactorMsg V F) : softBetheFreeEnergy G β J s m mHat =
      ∑ e ∈ G.edgeFinset, (1 / β) * Real.log (betheEdgeZ m mHat e.1 e.2) -
        ∑ a : F, (1 / β) * Real.log (softBetheFactorZ G β J m a) -
        ∑ i : V, (1 / β) * Real.log (betheVarZ G β s mHat i) := by rfl
/-- Pointwise evaluation of `softBetheFreeEnergy`. -/
@[simp, grind =] theorem softBetheFreeEnergy_apply [DecidableEq V] (G : TannerGraph V F)
    (β J : ℝ) (s : V → ℝ) (m : BPVarMsg V F) (mHat : BPFactorMsg V F) :
    softBetheFreeEnergy G β J s m mHat =
      ∑ e ∈ G.edgeFinset, (1 / β) * Real.log (betheEdgeZ m mHat e.1 e.2) -
        ∑ a : F, (1 / β) * Real.log (softBetheFactorZ G β J m a) -
        ∑ i : V, (1 / β) * Real.log (betheVarZ G β s mHat i) := by rfl

/-- BP average internal energy computed from single-site marginals. -/
noncomputable def avgEnergyBP (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) : ℝ :=
  -∑ i : V, ∑ x_i : ZMod 2, s i * spinOfBit x_i * bpMarginal G β s mHat i x_i
/-- Definitional unfolding of `avgEnergyBP`. -/
theorem avgEnergyBP_def (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) (mHat : BPFactorMsg V F) :
    avgEnergyBP G β s mHat =
      -∑ i : V, ∑ x_i : ZMod 2, s i * spinOfBit x_i * bpMarginal G β s mHat i x_i := by rfl
/-- Pointwise evaluation of `avgEnergyBP`. -/
@[simp, grind =] theorem avgEnergyBP_apply (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (mHat : BPFactorMsg V F) : avgEnergyBP G β s mHat =
      -∑ i : V, ∑ x_i : ZMod 2, s i * spinOfBit x_i * bpMarginal G β s mHat i x_i := by rfl

/-- Exact relation `avgEnergyBP` equals the Gibbs expected energy whenever `bpMarginal` agrees
with exact single-site Gibbs marginals. -/
theorem avgEnergyBP_eq_gibbs_expectation [DecidableEq V] (G : TannerGraph V F) (β : ℝ)
    (s : V → ℝ) (mHat : BPFactorMsg V F)
    (hmarg : ∀ (i : V) (b : ZMod 2), bpMarginal G β s mHat i b =
      ∑ x : V → ZMod 2, if x i = b then gibbsProb G β s x else 0) :
    avgEnergyBP G β s mHat = ∑ x : V → ZMod 2, gibbsProb G β s x * xorsatEnergy s x := by
  rw [avgEnergyBP_apply]; simp_rw [hmarg, Finset.mul_sum]
  have h1 : ∀ i : V, (∑ x_i : ZMod 2, ∑ x : V → ZMod 2,
      s i * spinOfBit x_i * (if x i = x_i then gibbsProb G β s x else 0)) =
      ∑ x : V → ZMod 2, gibbsProb G β s x * (s i * spinOfBit (x i)) := fun i ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (x i) (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp [mul_comm]
  simp_rw [h1]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [xorsatEnergy_apply, ← Finset.mul_sum]; ring

end FiniteTempBP

/-! ### 2. Finite-Temperature BP Exactness and Bethe Free Energy on Trees -/

section TreeBPExactness

universe u v

section PairwiseLift

variable {V : Type u} {F : Type v} [Fintype V] [Fintype F]

private structure PairwiseCheck (G : TannerGraph V F) (a : F) : Type u where
  val : ↥(G.vnNeighbors a) → ZMod 2
  sum_eq : ∑ j, val j = 0

private noncomputable instance instFintypePairwiseCheck (G : TannerGraph V F) (a : F) :
    Fintype (PairwiseCheck G a) := by
  classical
  exact Fintype.ofEquiv (α := {f : ↥(G.vnNeighbors a) → ZMod 2 // ∑ j, f j = 0})
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private abbrev PairwiseNodeState (G : TannerGraph V F) (w : V ⊕ F) : Type u :=
  match w with | .inl _ => ULift.{u} (ZMod 2) | .inr a => PairwiseCheck G a

private noncomputable instance instFintypePairwiseNodeState (G : TannerGraph V F) :
    ∀ w : V ⊕ F, Fintype (PairwiseNodeState G w)
  | .inl _ => inferInstance | .inr _ => inferInstance

private instance instNonemptyPairwiseNodeState (G : TannerGraph V F) (w : V ⊕ F) :
    Nonempty (PairwiseNodeState G w) := by
  cases w with | inl _ => exact ⟨⟨0⟩⟩ | inr _ => exact ⟨⟨0, by simp⟩⟩

private abbrev mkPairwiseState (G : TannerGraph V F) (x : V → ZMod 2)
    (f : ∀ a : F, PairwiseCheck G a) : ∀ w : V ⊕ F, PairwiseNodeState G w
  | .inl i => ⟨x i⟩ | .inr a => f a

private noncomputable def pairwiseBPNodePot (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) :
    ∀ w : V ⊕ F, PairwiseNodeState G w → ℝ
  | .inl i, x_i => Real.exp (β * s i * spinOfBit x_i.down)
  | .inr _, _ => 1

private noncomputable def pairwiseBPEdgePot (G : TannerGraph V F) (u v : V ⊕ F)
    (a : PairwiseNodeState G u) (b : PairwiseNodeState G v) : ℝ := by
  classical
  exact match u, v with
  | .inl i, .inr c =>
    if h : i ∈ G.vnNeighbors c then (if b.val ⟨i, h⟩ = a.down then 1 else 0) else 1
  | .inr c, .inl i =>
    if h : i ∈ G.vnNeighbors c then (if a.val ⟨i, h⟩ = b.down then 1 else 0) else 1
  | _, _ => 1

private lemma isSymmPairPotential_pairwiseBPEdgePot (G : TannerGraph V F) :
    ProbabilityTheory.IsSymmPairPotential (pairwiseBPEdgePot G) := fun u v _ _ ↦ by
  cases u <;> cases v <;> rfl

private def pairwiseZeroState (G : TannerGraph V F) : ∀ w : V ⊕ F, PairwiseNodeState G w
  | .inl _ => ⟨0⟩ | .inr _ => ⟨0, by simp⟩

private lemma pairwisePot_nonneg_zero_pos (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) :
    (∀ w x, 0 ≤ pairwiseBPNodePot G β s w x) ∧ (∀ u v a b, 0 ≤ pairwiseBPEdgePot G u v a b) ∧
    (∀ w, 0 < pairwiseBPNodePot G β s w (pairwiseZeroState G w)) ∧
    (∀ u v, 0 < pairwiseBPEdgePot G u v (pairwiseZeroState G u) (pairwiseZeroState G v)) := by
  classical
  refine ⟨fun w x ↦ by cases w <;> simp [pairwiseBPNodePot, (Real.exp_pos _).le],
    fun u v a b ↦ by cases u <;> cases v <;> dsimp [pairwiseBPEdgePot] <;>
      (repeat split_ifs) <;> norm_num,
    fun w ↦ by cases w <;> simp [pairwiseBPNodePot, Real.exp_pos],
    fun u v ↦ by cases u <;> cases v <;> dsimp [pairwiseBPEdgePot, pairwiseZeroState] <;> norm_num⟩

end PairwiseLift

section TreeExactnessProofs

variable {V : Type u} {F : Type v} [Fintype V] [Fintype F]

/-- Bipartite incidence `SimpleGraph (V ⊕ F)` associated with `G : TannerGraph V F`. -/
def tannerBipartiteGraph (G : TannerGraph V F) : SimpleGraph (V ⊕ F) :=
  InformationTheory.tannerGraph G.toBinaryMatrix
/-- Definitional unfolding of `tannerBipartiteGraph`. -/
theorem tannerBipartiteGraph_def (G : TannerGraph V F) :
    tannerBipartiteGraph G = InformationTheory.tannerGraph G.toBinaryMatrix := by rfl
/-- Adjacency in `tannerBipartiteGraph G` from variable `.inl i` to check `.inr a`. -/
@[simp, grind =] theorem tannerBipartiteGraph_adj_inl_inr (G : TannerGraph V F) (i : V) (a : F) :
    (tannerBipartiteGraph G).Adj (.inl i) (.inr a) ↔ G.adj i a := by
  rw [tannerBipartiteGraph_def, InformationTheory.tannerGraph_adj_inl_inr, G.toBinaryMatrix_apply]
  split_ifs with h <;> simp [h]
/-- Adjacency in `tannerBipartiteGraph G` from check `.inr a` to variable `.inl i`. -/
@[simp, grind =] theorem tannerBipartiteGraph_adj_inr_inl (G : TannerGraph V F) (a : F) (i : V) :
    (tannerBipartiteGraph G).Adj (.inr a) (.inl i) ↔ G.adj i a := by
  rw [tannerBipartiteGraph_def, InformationTheory.tannerGraph_adj_inr_inl, G.toBinaryMatrix_apply]
  split_ifs with h <;> simp [h]
/-- Variable vertices are never adjacent in `tannerBipartiteGraph G`. -/
@[simp] theorem tannerBipartiteGraph_adj_inl_inl (G : TannerGraph V F) (i j : V) :
    ¬ (tannerBipartiteGraph G).Adj (.inl i) (.inl j) := by
  rw [tannerBipartiteGraph_def]; exact InformationTheory.not_tannerGraph_adj_inl_inl _ i j
/-- Check vertices are never adjacent in `tannerBipartiteGraph G`. -/
@[simp] theorem tannerBipartiteGraph_adj_inr_inr (G : TannerGraph V F) (a b : F) :
    ¬ (tannerBipartiteGraph G).Adj (.inr a) (.inr b) := by
  rw [tannerBipartiteGraph_def]; exact InformationTheory.not_tannerGraph_adj_inr_inr _ a b

private noncomputable def tannerEdgeEquiv (G : TannerGraph V F)
    [Fintype (tannerBipartiteGraph G).edgeSet] :
    ↥(tannerBipartiteGraph G).edgeFinset ≃ ↥G.edgeFinset := by
  classical
  let toOpt : Sym2 (V ⊕ F) → Option (V × F) := Sym2.lift ⟨fun u v ↦ match u, v with
    | .inl i, .inr a | .inr a, .inl i => some (i, a) | _, _ => none,
    fun u v ↦ by cases u <;> cases v <;> rfl⟩
  have hs : ∀ e : ↥(tannerBipartiteGraph G).edgeFinset, (toOpt e.1).isSome := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v =>
    have := (tannerBipartiteGraph G).mem_edgeFinset.mp he; cases u <;> cases v <;> simp_all [toOpt]
  exact
    { toFun := fun e ↦ ⟨(toOpt e.1).get (hs e), by
        rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
        have := (tannerBipartiteGraph G).mem_edgeFinset.mp he
        cases u <;> cases v <;> simp_all [G.mem_edgeFinset, toOpt]⟩
      invFun := fun p ↦ ⟨s(.inl p.1.1, .inr p.1.2), (tannerBipartiteGraph G).mem_edgeFinset.mpr
        ((tannerBipartiteGraph_adj_inl_inr G p.1.1 p.1.2).mpr ((G.mem_edgeFinset p.1).mp p.2))⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        induction e using Sym2.ind with | _ u v =>
        have := (tannerBipartiteGraph G).mem_edgeFinset.mp he
        cases u <;> cases v <;> simp_all [Sym2.eq_swap, toOpt]
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-- On a tree Tanner graph, `|E| + 1 = |V| + |F|`. -/
theorem card_edgeFinset_add_one_of_isTree (G : TannerGraph V F)
    (hT : (tannerBipartiteGraph G).IsTree) :
    G.edgeFinset.card + 1 = Fintype.card V + Fintype.card F := by
  classical
  have hc : (tannerBipartiteGraph G).edgeFinset.card = G.edgeFinset.card := by
    rw [← Fintype.card_coe (tannerBipartiteGraph G).edgeFinset, ← Fintype.card_coe G.edgeFinset]
    exact Fintype.card_congr (tannerEdgeEquiv G)
  rw [← hc, hT.card_edgeFinset, Fintype.card_sum]

/-- Rewrites a double sum over check neighborhoods as a sum over `G.edgeFinset`. -/
theorem sum_vnNeighbors_eq_edgeFinset (G : TannerGraph V F) (f : V → F → ℝ) :
    (∑ a : F, ∑ j ∈ G.vnNeighbors a, f j a) = ∑ e ∈ G.edgeFinset, f e.1 e.2 := by
  classical
  simp only [G.vnNeighbors_def, G.edgeFinset_def, Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.univ_product_univ, Finset.sum_product]

/-- Rewrites a double sum over variable neighborhoods as a sum over `G.edgeFinset`. -/
theorem sum_checkNeighbors_eq_edgeFinset (G : TannerGraph V F) (f : F → V → ℝ) :
    (∑ i : V, ∑ a ∈ G.checkNeighbors i, f a i) = ∑ e ∈ G.edgeFinset, f e.2 e.1 := by
  classical
  simp only [G.checkNeighbors_def, G.edgeFinset_def, Finset.sum_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product]

private lemma pairwiseWeight_tanner_eq (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (x : V → ZMod 2) (f : ∀ a : F, PairwiseCheck G a) :
    ProbabilityTheory.pairwiseWeight (tannerBipartiteGraph G) (pairwiseBPNodePot G β s)
      (pairwiseBPEdgePot G) (isSymmPairPotential_pairwiseBPEdgePot G) (mkPairwiseState G x f) =
      (∏ a : F, ∏ i : ↥(G.vnNeighbors a), if (f a).val i = x i.1 then (1 : ℝ) else 0) *
        Real.exp (β * ∑ i : V, s i * spinOfBit (x i)) := by
  classical
  rw [ProbabilityTheory.pairwiseWeight_def, Fintype.prod_sum_type]
  have hn : (∏ i : V, pairwiseBPNodePot G β s (.inl i) (mkPairwiseState G x f (.inl i))) =
      Real.exp (β * ∑ i : V, s i * spinOfBit (x i)) := by
    simp only [pairwiseBPNodePot, ← Real.exp_sum, Finset.mul_sum]; ring_nf
  rw [hn, show (∏ a : F, pairwiseBPNodePot G β s (.inr a) (mkPairwiseState G x f (.inr a))) = 1 by
    simp [pairwiseBPNodePot], mul_one, mul_comm]
  refine congrArg (· * _) ?_
  let eSigma : ↥G.edgeFinset ≃ Σ a : F, ↥(G.vnNeighbors a) :=
    ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1, (G.mem_vnNeighbors p.1.2 p.1.1).mpr ((G.mem_edgeFinset p.1).mp p.2)⟩⟩,
     fun q ↦ ⟨(q.2.1, q.1), (G.mem_edgeFinset _).mpr ((G.mem_vnNeighbors q.1 q.2.1).mp q.2.2)⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  let eTotal := (tannerEdgeEquiv G).trans eSigma
  rw [← Finset.prod_coe_sort]
  refine (Fintype.prod_equiv eTotal _ (fun q ↦ if (f q.1).val q.2 = x q.2.1 then (1 : ℝ) else 0)
    fun ⟨e, he⟩ ↦ ?_).trans (Fintype.prod_sigma _)
  have hcase : ∀ (i : V) (a : F) (hia : G.adj i a)
      (he : s(.inl i, .inr a) ∈ (tannerBipartiteGraph G).edgeFinset),
      pairwiseBPEdgePot G (.inl i) (.inr a) ⟨x i⟩ (f a) =
        if (f (eTotal ⟨s(.inl i, .inr a), he⟩).1).val (eTotal ⟨s(.inl i, .inr a), he⟩).2 =
            x (eTotal ⟨s(.inl i, .inr a), he⟩).2.1 then (1 : ℝ) else 0 := fun i a hia he ↦ by
    have ht : (tannerEdgeEquiv G) ⟨s(.inl i, .inr a), he⟩ =
        ⟨(i, a), (G.mem_edgeFinset (i, a)).mpr hia⟩ :=
      (tannerEdgeEquiv G).apply_symm_apply ⟨(i, a), (G.mem_edgeFinset (i, a)).mpr hia⟩
    have hp : eTotal ⟨s(.inl i, .inr a), he⟩ = ⟨a, ⟨i, (G.mem_vnNeighbors a i).mpr hia⟩⟩ := by
      simp [eTotal, eSigma, ht]
    rw [hp]; simp [pairwiseBPEdgePot, (G.mem_vnNeighbors a i).mpr hia]
  induction e using Sym2.ind with | _ u v =>
  have hadj := (tannerBipartiteGraph G).mem_edgeFinset.mp he
  cases u with
  | inl i => cases v with
    | inl j => exact absurd hadj (tannerBipartiteGraph_adj_inl_inl G i j)
    | inr a => exact hcase i a ((tannerBipartiteGraph_adj_inl_inr G i a).mp hadj) he
  | inr a => cases v with
    | inl i =>
      have he' : s(.inl i, .inr a) ∈ (tannerBipartiteGraph G).edgeFinset := by
        simpa [Sym2.eq_swap] using he
      rw [show (⟨s(.inr a, .inl i), he⟩ : ↥(tannerBipartiteGraph G).edgeFinset) =
        ⟨s(.inl i, .inr a), he'⟩ from Subtype.ext Sym2.eq_swap,
        ← hcase i a ((tannerBipartiteGraph_adj_inr_inl G a i).mp hadj) he']
      simp [isSymmPairPotential_pairwiseBPEdgePot G (.inl i) (.inr a)]
    | inr b => exact absurd hadj (tannerBipartiteGraph_adj_inr_inr G a b)

private lemma sum_pairwiseWeight_eq_boltzmannWeight [DecidableEq F] (G : TannerGraph V F)
    (β : ℝ) (s : V → ℝ) (x : V → ZMod 2) :
    (∑ f : ∀ a : F, PairwiseCheck G a,
      ProbabilityTheory.pairwiseWeight (tannerBipartiteGraph G) (pairwiseBPNodePot G β s)
        (pairwiseBPEdgePot G) (isSymmPairPotential_pairwiseBPEdgePot G)
        (mkPairwiseState G x f)) = boltzmannWeight G β s x := by
  simp_rw [pairwiseWeight_tanner_eq, ← Finset.sum_mul, boltzmannWeight_eq_prod_indicator]
  rw [(Fintype.prod_sum (fun (a : F) (f_a : PairwiseCheck G a) ↦
    ∏ i : ↥(G.vnNeighbors a), if f_a.val i = x i.1 then (1 : ℝ) else 0)).symm]
  refine congrArg (· * _) (Fintype.prod_congr _ _ fun a ↦ ?_)
  have hzero : ∀ f_a : PairwiseCheck G a, (∃ i, f_a.val i ≠ x i.1) →
      (∏ i : ↥(G.vnNeighbors a), if f_a.val i = x i.1 then (1 : ℝ) else 0) = 0 :=
    fun f_a ⟨i, hi⟩ ↦ Finset.prod_eq_zero (Finset.mem_univ i)
      (ite_eq_right_iff.mpr fun h ↦ absurd h hi)
  by_cases ha : ∑ i ∈ G.vnNeighbors a, x i = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
    let xCheck : PairwiseCheck G a := ⟨fun i ↦ x i.1, (Finset.sum_coe_sort _ x).trans ha⟩
    refine (Finset.sum_eq_single xCheck (fun f_a _ hne ↦ hzero f_a ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [xCheck])
    by_contra! hall
    exact hne (by cases f_a; simp only [xCheck, PairwiseCheck.mk.injEq]; ext; exact hall _)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    refine Finset.sum_eq_zero fun f_a _ ↦ hzero f_a ?_
    by_contra! hall; apply ha
    have hs := f_a.sum_eq; simp_rw [hall] at hs; rwa [Finset.sum_coe_sort (G.vnNeighbors a) x] at hs

private def pairwiseStateEquiv (G : TannerGraph V F) :
    (∀ w : V ⊕ F, PairwiseNodeState G w) ≃ (V → ZMod 2) × (∀ a : F, PairwiseCheck G a) :=
  ⟨fun y ↦ (fun i ↦ (y (.inl i)).down, fun a ↦ y (.inr a)), fun p ↦ mkPairwiseState G p.1 p.2,
   fun y ↦ funext fun w ↦ by cases w <;> rfl, fun _ ↦ by ext <;> rfl⟩

private lemma sum_pairwiseWeight_eq_partitionFun [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) :
    (∑ y : ∀ w : V ⊕ F, PairwiseNodeState G w,
      ProbabilityTheory.pairwiseWeight (tannerBipartiteGraph G) (pairwiseBPNodePot G β s)
        (pairwiseBPEdgePot G) (isSymmPairPotential_pairwiseBPEdgePot G) y) =
      partitionFun G β s := by
  classical
  rw [← (pairwiseStateEquiv G).symm.sum_comp, Fintype.sum_prod_type, partitionFun_apply]
  exact Finset.sum_congr rfl fun x _ ↦ sum_pairwiseWeight_eq_boltzmannWeight G β s x

private lemma sum_nodeBelief_inl_eq_partitionFun [DecidableEq V] (G : TannerGraph V F)
    (hT : (tannerBipartiteGraph G).IsTree) (β : ℝ) (s : V → ℝ) (i : V) :
    (∑ b : ZMod 2, ProbabilityTheory.nodeBelief (tannerBipartiteGraph G) (pairwiseBPNodePot G β s)
      (ProbabilityTheory.sumProductFixedPoint (tannerBipartiteGraph G)
        (pairwiseBPNodePot G β s) (pairwiseBPEdgePot G)) (.inl i) ⟨b⟩) = partitionFun G β s := by
  classical
  have hsum := ProbabilityTheory.sum_nodeBelief_sumProductFixedPoint hT
    (pairwiseBPNodePot G β s) (isSymmPairPotential_pairwiseBPEdgePot G) (.inl i)
  rw [sum_pairwiseWeight_eq_partitionFun] at hsum
  exact (Fintype.sum_equiv ⟨fun b ↦ ⟨b⟩, ULift.down, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _
    fun _ ↦ rfl).trans hsum

private noncomputable def rawFactorMsg (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (a : F) (i : V) (b : ZMod 2) : ℝ :=
  ProbabilityTheory.sumProductFixedPoint (tannerBipartiteGraph G)
    (pairwiseBPNodePot G β s) (pairwiseBPEdgePot G) (.inr a) (.inl i) ⟨b⟩

private noncomputable def rawVarMsg [DecidableEq F] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (i : V) (a : F) (b : ZMod 2) : ℝ := unnormBPVar G β s (rawFactorMsg G β s) i a b

private lemma prod_tanner_inl_eq (G : TannerGraph V F) (i : V) (f : V ⊕ F → ℝ)
    [Fintype ↥((tannerBipartiteGraph G).neighborSet (.inl i))] :
    (∏ a ∈ G.checkNeighbors i, f (.inr a)) =
      ∏ w ∈ (tannerBipartiteGraph G).neighborFinset (.inl i), f w := by
  classical
  have h : (tannerBipartiteGraph G).neighborFinset (.inl i) =
      (G.checkNeighbors i).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext w; cases w <;> simp [SimpleGraph.mem_neighborFinset, G.mem_checkNeighbors]
  rw [h, Finset.prod_map]; rfl

private lemma prod_tanner_inr_eq (G : TannerGraph V F) (a : F) (f : V ⊕ F → ℝ)
    [Fintype ↥((tannerBipartiteGraph G).neighborSet (.inr a))] :
    (∏ j : ↥(G.vnNeighbors a), f (.inl j.1)) =
      ∏ w ∈ (tannerBipartiteGraph G).neighborFinset (.inr a), f w := by
  classical
  have h : (tannerBipartiteGraph G).neighborFinset (.inr a) =
      (G.vnNeighbors a).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext w; cases w <;> simp [SimpleGraph.mem_neighborFinset, G.mem_vnNeighbors]
  rw [h, Finset.prod_map, Finset.prod_coe_sort (G.vnNeighbors a) (fun j ↦ f (.inl j))]; rfl

private lemma fixedPoint_inl_to_inr_eq [DecidableEq F] (G : TannerGraph V F)
    (hA : (tannerBipartiteGraph G).IsAcyclic) (β : ℝ) (s : V → ℝ)
    {i : V} {a : F} (hia : G.adj i a) (f : PairwiseCheck G a) :
    ProbabilityTheory.sumProductFixedPoint (tannerBipartiteGraph G)
        (pairwiseBPNodePot G β s) (pairwiseBPEdgePot G) (.inl i) (.inr a) f =
      rawVarMsg G β s i a (f.val ⟨i, (G.mem_vnNeighbors a i).mpr hia⟩) := by
  classical
  have hfp := congrFun (congrFun (congrFun (ProbabilityTheory.sumProductStep_sumProductFixedPoint
    hA (pairwiseBPNodePot G β s) (pairwiseBPEdgePot G)) (.inl i)) (.inr a)) f
  have hfil : ∀ g : V ⊕ F → ℝ,
      (∏ w ∈ ((tannerBipartiteGraph G).neighborFinset (.inl i)).filter (· ≠ .inr a), g w) =
      ∏ b ∈ (G.checkNeighbors i).erase a, g (.inr b) := fun g ↦ by
    rw [Finset.prod_filter, ← prod_tanner_inl_eq, ← Finset.prod_filter]
    exact Finset.prod_congr (by ext c; simp [and_comm]) fun _ _ ↦ rfl
  rw [← hfp, ProbabilityTheory.sumProductStep_apply, rawVarMsg, unnormBPVar_apply]
  have hi : i ∈ G.vnNeighbors a := (G.mem_vnNeighbors a i).mpr hia
  rw [Finset.sum_eq_single ⟨f.val ⟨i, hi⟩⟩]
  · simp [pairwiseBPEdgePot, pairwiseBPNodePot, hi, hfil]; rfl
  · intro b _ hb
    simp [pairwiseBPEdgePot, hi,
      show f.val ⟨i, hi⟩ ≠ b.down from fun h ↦ hb (congrArg ULift.up h.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma rawFactorMsg_eq_unnormBPFactor [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (hA : (tannerBipartiteGraph G).IsAcyclic) (β : ℝ) (s : V → ℝ)
    {a : F} {i : V} (hia : G.adj i a) (b : ZMod 2) :
    rawFactorMsg G β s a i b = unnormBPFactor G (rawVarMsg G β s) a i b := by
  classical
  have hfp := congrFun (congrFun (congrFun (ProbabilityTheory.sumProductStep_sumProductFixedPoint
    hA (pairwiseBPNodePot G β s) (pairwiseBPEdgePot G)) (.inr a)) (.inl i)) ⟨b⟩
  rw [rawFactorMsg, ← hfp, ProbabilityTheory.sumProductStep_apply, unnormBPFactor_apply]
  have hi : i ∈ G.vnNeighbors a := (G.mem_vnNeighbors a i).mpr hia
  have hfil : ∀ g : V ⊕ F → ℝ, (∏ j : ↥((G.vnNeighbors a).erase i), g (.inl j.1)) =
      ∏ w ∈ ((tannerBipartiteGraph G).neighborFinset (.inr a)).filter (· ≠ .inl i), g w := by
    intro g
    have h : ((tannerBipartiteGraph G).neighborFinset (.inr a)).filter (· ≠ .inl i) =
        ((G.vnNeighbors a).erase i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext w; cases w <;> simp [SimpleGraph.mem_neighborFinset, G.mem_vnNeighbors, and_comm]
    rw [h, Finset.prod_map, Finset.prod_coe_sort ((G.vnNeighbors a).erase i) (fun j ↦ g (.inl j))]
    rfl
  have hterm : ∀ f : PairwiseCheck G a,
      pairwiseBPEdgePot G (.inr a) (.inl i) f ⟨b⟩ * pairwiseBPNodePot G β s (.inr a) f *
        ∏ w ∈ ((tannerBipartiteGraph G).neighborFinset (.inr a)).filter (· ≠ .inl i),
          ProbabilityTheory.sumProductFixedPoint (tannerBipartiteGraph G)
            (pairwiseBPNodePot G β s) (pairwiseBPEdgePot G) w (.inr a) f =
      if f.val ⟨i, hi⟩ = b then ∏ j : ↥((G.vnNeighbors a).erase i),
        rawVarMsg G β s j.1 a (f.val ⟨j.1, Finset.mem_of_mem_erase j.2⟩) else 0 := fun f ↦ by
    by_cases hfb : f.val ⟨i, hi⟩ = b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfb h)]
      simp only [pairwiseBPEdgePot, hi, hfb, ↓reduceIte, ↓reduceDIte, pairwiseBPNodePot,
        mul_one, one_mul, ← hfil]
      exact Finset.prod_congr rfl fun j _ ↦ fixedPoint_inl_to_inr_eq G hA β s
        ((G.mem_vnNeighbors a j.1).mp (Finset.mem_of_mem_erase j.2)) f
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfb)]; simp [pairwiseBPEdgePot, hi, hfb]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun f _ j ↦ f.val ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
    (fun y hy ↦ ⟨fun k ↦ if hk : k.1 = i then b else y ⟨k.1, Finset.mem_erase.mpr ⟨hk, k.2⟩⟩, by
      rw [vnNeighbors_erase_sum G hi]; simp only [↓reduceDIte]
      have hr : (∑ j : ↥((G.vnNeighbors a).erase i), if hk : j.1 = i then b else
          y ⟨j.1, Finset.mem_erase.mpr ⟨hk, Finset.mem_of_mem_erase j.2⟩⟩) =
          ∑ j : ↥((G.vnNeighbors a).erase i), y j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [(Finset.mem_erase.mp j.2).1]
      rw [hr]; exact (Finset.mem_filter.mp hy).2⟩)
    (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hs := vnNeighbors_erase_sum G hi f.val
      rw [f.sum_eq, (Finset.mem_filter.mp hf).2] at hs; exact hs.symm⟩)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun f hf ↦ by
      cases f; simp only [PairwiseCheck.mk.injEq]; ext k; by_cases hk : k.1 = i
      · have he : k = ⟨i, hi⟩ := Subtype.ext hk; subst he; simp [((Finset.mem_filter.mp hf).2).symm]
      · simp [hk])
    (fun y _ ↦ funext fun j ↦ by simp [(Finset.mem_erase.mp j.2).1]) fun _ _ ↦ rfl

private lemma rawFactorMsg_pos_nonneg (G : TannerGraph V F)
    (hA : (tannerBipartiteGraph G).IsAcyclic) (β : ℝ) (s : V → ℝ) {a : F} {i : V}
    (hia : G.adj i a) :
    (∀ b, 0 ≤ rawFactorMsg G β s a i b) ∧ 0 < rawFactorMsg G β s a i 0 := by
  classical
  have hpot := pairwisePot_nonneg_zero_pos G β s
  have hsub := ProbabilityTheory.sumProductFixedPoint_eq_subtreeMessage hA
    (pairwiseBPNodePot G β s) (isSymmPairPotential_pairwiseBPEdgePot G)
    ((tannerBipartiteGraph_adj_inr_inl G a i).mpr hia)
  have hsub0 : ∀ b : ZMod 2, rawFactorMsg G β s a i b =
      ∑ y : ∀ w : ProbabilityTheory.subtreeSet (tannerBipartiteGraph G) (.inr a) (.inl i),
        PairwiseNodeState G w.1,
        pairwiseBPEdgePot G (.inr a) (.inl i)
          (y ⟨.inr a, ProbabilityTheory.mem_subtreeSet_self_of_ne (by simp)⟩) ⟨b⟩ *
        ProbabilityTheory.pairwiseWeight ((tannerBipartiteGraph G).induce
            (ProbabilityTheory.subtreeSet (tannerBipartiteGraph G) (.inr a) (.inl i)))
          (fun w ↦ pairwiseBPNodePot G β s w.1) (fun w₁ w₂ ↦ pairwiseBPEdgePot G w₁.1 w₂.1)
          ((isSymmPairPotential_pairwiseBPEdgePot G).comp Subtype.val) y := fun b ↦ by
    rw [rawFactorMsg, congrFun hsub ⟨b⟩, ProbabilityTheory.subtreeMessage_def,
      dite_eq_right_of_eq_false (by simp)]
  refine ⟨fun b ↦ by
    rw [hsub0 b]; exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hpot.2.1 _ _ _ _)
      (ProbabilityTheory.pairwiseWeight_nonneg _ _ (fun w x ↦ hpot.1 w.1 x)
        (fun w₁ w₂ a₁ a₂ ↦ hpot.2.1 w₁.1 w₂.1 a₁ a₂) y), ?_⟩
  rw [hsub0 0]; refine Finset.sum_pos' (fun y _ ↦ mul_nonneg (hpot.2.1 _ _ _ _)
    (ProbabilityTheory.pairwiseWeight_nonneg _ _ (fun w x ↦ hpot.1 w.1 x)
      (fun w₁ w₂ a₁ a₂ ↦ hpot.2.1 w₁.1 w₂.1 a₁ a₂) y))
    ⟨fun w ↦ pairwiseZeroState G w.1, Finset.mem_univ _, mul_pos (hpot.2.2.2 (.inr a) (.inl i)) ?_⟩
  rw [ProbabilityTheory.pairwiseWeight_def]
  refine mul_pos (Finset.prod_pos fun w _ ↦ hpot.2.2.1 w.1) (Finset.prod_pos fun e _ ↦ ?_)
  induction e using Sym2.ind with | _ w₁ w₂ => exact hpot.2.2.2 w₁.1 w₂.1

private lemma zVar_raw_pos [DecidableEq F] (G : TannerGraph V F)
    (hA : (tannerBipartiteGraph G).IsAcyclic) (β : ℝ) (s : V → ℝ) (i : V) (a : F) :
    0 < ∑ b : ZMod 2, rawVarMsg G β s i a b := by
  rw [zmod2_sum_univ]
  have hmem : ∀ c ∈ (G.checkNeighbors i).erase a,
      (∀ b, 0 ≤ rawFactorMsg G β s c i b) ∧ 0 < rawFactorMsg G β s c i 0 := fun c hc ↦
    rawFactorMsg_pos_nonneg G hA β s ((G.mem_checkNeighbors i c).mp (Finset.mem_erase.mp hc).2)
  exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) (Finset.prod_pos fun c hc ↦
    (hmem c hc).2)) (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun c hc ↦ (hmem c hc).1 1))

private lemma zFactor_raw_pos (G : TannerGraph V F) (hA : (tannerBipartiteGraph G).IsAcyclic)
    (β : ℝ) (s : V → ℝ) {a : F} {i : V} (hia : G.adj i a) :
    0 < ∑ b : ZMod 2, rawFactorMsg G β s a i b := by
  rw [zmod2_sum_univ]; exact add_pos_of_pos_of_nonneg (rawFactorMsg_pos_nonneg G hA β s hia).2
    ((rawFactorMsg_pos_nonneg G hA β s hia).1 1)

private noncomputable def treeVarMsg [DecidableEq F] (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) :
    BPVarMsg V F :=
  fun i a b ↦ rawVarMsg G β s i a b / ∑ x_i : ZMod 2, rawVarMsg G β s i a x_i

private noncomputable def treeFactorMsg (G : TannerGraph V F) (β : ℝ) (s : V → ℝ) :
    BPFactorMsg V F :=
  fun a i b ↦ rawFactorMsg G β s a i b / ∑ x_i : ZMod 2, rawFactorMsg G β s a i x_i

private lemma isBPFixedPoint_treeMsg [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (hA : (tannerBipartiteGraph G).IsAcyclic) (β : ℝ) (s : V → ℝ) :
    IsBPFixedPoint G β s (treeVarMsg G β s) (treeFactorMsg G β s) := by
  refine ⟨fun i a _ ↦ funext fun b ↦ ?_, fun a i hia ↦ funext fun b ↦ ?_⟩
  · let P : ℝ := ∏ c ∈ (G.checkNeighbors i).erase a, ∑ x_i : ZMod 2, rawFactorMsg G β s c i x_i
    have hP : P ≠ 0 := (Finset.prod_pos fun c hc ↦ zFactor_raw_pos G hA β s
      ((G.mem_checkNeighbors i c).mp (Finset.mem_erase.mp hc).2)).ne'
    have hu : ∀ x_i,
        unnormBPVar G β s (treeFactorMsg G β s) i a x_i = rawVarMsg G β s i a x_i / P :=
      fun x ↦ by
        simp only [unnormBPVar_apply, treeFactorMsg, Finset.prod_div_distrib, P, rawVarMsg]; ring
    rw [bpVarStep_apply, zVar_apply]; simp_rw [hu, ← Finset.sum_div, div_div_div_cancel_right₀ hP]
    rfl
  · let Q : ℝ := ∏ j : ↥((G.vnNeighbors a).erase i), ∑ x_j : ZMod 2, rawVarMsg G β s j.1 a x_j
    have hQ : Q ≠ 0 := (Finset.prod_pos fun j _ ↦ zVar_raw_pos G hA β s j.1 a).ne'
    have hu : ∀ x_i,
        unnormBPFactor G (treeVarMsg G β s) a i x_i = rawFactorMsg G β s a i x_i / Q :=
      fun x ↦ by
        rw [rawFactorMsg_eq_unnormBPFactor G hA β s hia x, unnormBPFactor_apply,
          unnormBPFactor_apply]
        simp_rw [show ∀ y : ↥((G.vnNeighbors a).erase i) → ZMod 2,
          (if x + ∑ j, y j = 0 then ∏ j, treeVarMsg G β s j.1 a (y j) else 0) =
          (if x + ∑ j, y j = 0 then ∏ j, rawVarMsg G β s j.1 a (y j) else 0) / Q from fun y ↦ by
            split_ifs <;> simp [treeVarMsg, Finset.prod_div_distrib, Q], ← Finset.sum_div]
    rw [bpFactorStep_apply, zFactor_apply]
    simp_rw [hu, ← Finset.sum_div, div_div_div_cancel_right₀ hQ]; rfl

private lemma nodeBelief_inl_eq_unnormBPMarginal (G : TannerGraph V F) (β : ℝ) (s : V → ℝ)
    (i : V) (b : ZMod 2) :
    unnormBPMarginal G β s (treeFactorMsg G β s) i b =
      ProbabilityTheory.nodeBelief (tannerBipartiteGraph G) (pairwiseBPNodePot G β s)
        (ProbabilityTheory.sumProductFixedPoint (tannerBipartiteGraph G)
          (pairwiseBPNodePot G β s) (pairwiseBPEdgePot G)) (.inl i) ⟨b⟩ /
        ∏ a ∈ G.checkNeighbors i, ∑ x_i : ZMod 2, rawFactorMsg G β s a i x_i := by
  classical
  rw [unnormBPMarginal_apply, ProbabilityTheory.nodeBelief_apply, pairwiseBPNodePot,
    show spinOfBit (⟨b⟩ : ULift.{u} (ZMod 2)).down = spinOfBit b from rfl, ← prod_tanner_inl_eq G i]
  simp only [treeFactorMsg, rawFactorMsg, Finset.prod_div_distrib, ← mul_div_assoc]

private lemma bpMarginal_treeMsg_eq_gibbs [DecidableEq V] (G : TannerGraph V F)
    (hT : (tannerBipartiteGraph G).IsTree) (β : ℝ) (s : V → ℝ) (i : V) (b : ZMod 2) :
    bpMarginal G β s (treeFactorMsg G β s) i b =
      ∑ x : V → ZMod 2, if x i = b then gibbsProb G β s x else 0 := by
  classical
  let P : ℝ := ∏ a ∈ G.checkNeighbors i, ∑ x_i : ZMod 2, rawFactorMsg G β s a i x_i
  have hP : P ≠ 0 := (Finset.prod_pos fun a ha ↦ zFactor_raw_pos G hT.isAcyclic β s
    ((G.mem_checkNeighbors i a).mp ha)).ne'
  have hZ : betheVarZ G β s (treeFactorMsg G β s) i = partitionFun G β s / P := by
    rw [betheVarZ_apply]; simp_rw [nodeBelief_inl_eq_unnormBPMarginal, ← Finset.sum_div]
    rw [sum_nodeBelief_inl_eq_partitionFun G hT β s i]
  rw [bpMarginal_apply, nodeBelief_inl_eq_unnormBPMarginal, hZ, div_div_div_cancel_right₀ hP,
    ProbabilityTheory.nodeBelief_sumProductFixedPoint_eq_sum hT (pairwiseBPNodePot G β s)
      (isSymmPairPotential_pairwiseBPEdgePot G) (.inl i) ⟨b⟩,
    ← (pairwiseStateEquiv G).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxi : x i = b
  · simp_rw [show ∀ y : ∀ a : F, PairwiseCheck G a,
      (if (pairwiseStateEquiv G).symm (x, y) (.inl i) = ⟨b⟩ then
        ProbabilityTheory.pairwiseWeight (tannerBipartiteGraph G) (pairwiseBPNodePot G β s)
          (pairwiseBPEdgePot G) (isSymmPairPotential_pairwiseBPEdgePot G)
          ((pairwiseStateEquiv G).symm (x, y)) else 0) =
      ProbabilityTheory.pairwiseWeight (tannerBipartiteGraph G) (pairwiseBPNodePot G β s)
        (pairwiseBPEdgePot G) (isSymmPairPotential_pairwiseBPEdgePot G) (mkPairwiseState G x y) from
      fun y ↦ by simp [pairwiseStateEquiv, mkPairwiseState, hxi]]
    simp [sum_pairwiseWeight_eq_boltzmannWeight, gibbsProb_apply, hxi]
  · simp [pairwiseStateEquiv, mkPairwiseState, hxi]

private lemma betheFreeEnergy_treeMsg_eq [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (hT : (tannerBipartiteGraph G).IsTree) (β : ℝ) (s : V → ℝ) :
    betheFreeEnergy G β s (treeVarMsg G β s) (treeFactorMsg G β s) =
      -(1 / β) * Real.log (partitionFun G β s) := by
  classical
  have hZ_pos : 0 < partitionFun G β s := partitionFun_pos G β s
  let Z := partitionFun G β s
  let zv : V → F → ℝ := fun i a ↦ ∑ b : ZMod 2, rawVarMsg G β s i a b
  let zf : F → V → ℝ := fun a i ↦ ∑ b : ZMod 2, rawFactorMsg G β s a i b
  have hzv_pos : ∀ i a, 0 < zv i a := zVar_raw_pos G hT.isAcyclic β s
  have hzf_pos : ∀ {a i}, G.adj i a → 0 < zf a i := fun hia ↦ zFactor_raw_pos G hT.isAcyclic β s hia
  have hedge : ∀ e ∈ G.edgeFinset, betheEdgeZ (treeVarMsg G β s) (treeFactorMsg G β s) e.1 e.2 =
      Z / (zv e.1 e.2 * zf e.2 e.1) := fun e he ↦ by
    have hia := (G.mem_edgeFinset e).mp he
    rw [betheEdgeZ_apply]
    simp_rw [show ∀ b : ZMod 2, treeVarMsg G β s e.1 e.2 b * treeFactorMsg G β s e.2 e.1 b =
        ProbabilityTheory.nodeBelief (tannerBipartiteGraph G) (pairwiseBPNodePot G β s)
          (ProbabilityTheory.sumProductFixedPoint (tannerBipartiteGraph G)
            (pairwiseBPNodePot G β s) (pairwiseBPEdgePot G)) (.inl e.1) ⟨b⟩ /
          (zv e.1 e.2 * zf e.2 e.1) from fun b ↦ by
      rw [treeVarMsg, treeFactorMsg, ProbabilityTheory.nodeBelief_apply, pairwiseBPNodePot,
        show spinOfBit (⟨b⟩ : ULift.{u} (ZMod 2)).down = spinOfBit b from rfl,
        ← prod_tanner_inl_eq G e.1,
        ← Finset.prod_erase_mul _ _ ((G.mem_checkNeighbors e.1 e.2).mpr hia)]
      simp only [rawVarMsg, rawFactorMsg, unnormBPVar_apply, zv, zf]; ring, ← Finset.sum_div]
    rw [sum_nodeBelief_inl_eq_partitionFun G hT β s e.1]
  have hvar : ∀ i : V, betheVarZ G β s (treeFactorMsg G β s) i =
      Z / ∏ a ∈ G.checkNeighbors i, zf a i := fun i ↦ by
    rw [betheVarZ_apply]; simp_rw [nodeBelief_inl_eq_unnormBPMarginal, ← Finset.sum_div]
    rw [sum_nodeBelief_inl_eq_partitionFun G hT β s i]
  have hfac : ∀ a : F, betheFactorZ G (treeVarMsg G β s) a =
      Z / ∏ j ∈ G.vnNeighbors a, zv j a := fun a ↦ by
    rw [betheFactorZ_apply]
    have hpd : ∀ x : ↥(G.vnNeighbors a) → ZMod 2,
        (if ∑ j, x j = 0 then ∏ j : ↥(G.vnNeighbors a), treeVarMsg G β s j.1 a (x j) else 0) =
        (if ∑ j, x j = 0 then ∏ j : ↥(G.vnNeighbors a), rawVarMsg G β s j.1 a (x j) else 0) /
          ∏ j ∈ G.vnNeighbors a, zv j a := fun x ↦ by
      split_ifs
      · simp only [treeVarMsg, Finset.prod_div_distrib]
        exact congrArg (_ / ·) (Finset.prod_coe_sort (G.vnNeighbors a) (fun j ↦ zv j a))
      · simp
    simp_rw [hpd, ← Finset.sum_div]; refine congrArg (· / _) ?_
    have hsum := ProbabilityTheory.sum_nodeBelief_sumProductFixedPoint hT
      (pairwiseBPNodePot G β s) (isSymmPairPotential_pairwiseBPEdgePot G) (.inr a)
    rw [sum_pairwiseWeight_eq_partitionFun] at hsum
    have hnb : ∀ f : PairwiseCheck G a,
        ProbabilityTheory.nodeBelief (tannerBipartiteGraph G) (pairwiseBPNodePot G β s)
          (ProbabilityTheory.sumProductFixedPoint (tannerBipartiteGraph G)
            (pairwiseBPNodePot G β s) (pairwiseBPEdgePot G)) (.inr a) f =
        ∏ j : ↥(G.vnNeighbors a), rawVarMsg G β s j.1 a (f.val j) := fun f ↦ by
      rw [ProbabilityTheory.nodeBelief_apply, pairwiseBPNodePot, one_mul, ← prod_tanner_inr_eq G a]
      exact Finset.prod_congr rfl fun j _ ↦ (fixedPoint_inl_to_inr_eq G hT.isAcyclic β s
        ((G.mem_vnNeighbors a j.1).mp j.2) f).trans
        (congrArg (fun k ↦ rawVarMsg G β s j.1 a (f.val k)) (Subtype.eta j _))
    simp_rw [hnb] at hsum; rw [← Finset.sum_filter]
    refine (Finset.sum_bij' (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) (fun f _ ↦ f.val)
      (fun _ _ ↦ Finset.mem_univ _) (fun f _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.sum_eq⟩)
      (fun _ _ ↦ rfl) (fun f _ ↦ by cases f; rfl) (fun _ _ ↦ rfl)).trans hsum
  rw [betheFreeEnergy_apply]; simp_rw [← Finset.mul_sum, ← mul_sub]
  rw [Finset.sum_congr rfl fun e he ↦ by
    have hia := (G.mem_edgeFinset e).mp he
    rw [hedge e he, Real.log_div hZ_pos.ne' (mul_pos (hzv_pos e.1 e.2) (hzf_pos hia)).ne',
      Real.log_mul (hzv_pos e.1 e.2).ne' (hzf_pos hia).ne']]
  have hlv : ∀ i : V, Real.log (betheVarZ G β s (treeFactorMsg G β s) i) =
      Real.log Z - ∑ a ∈ G.checkNeighbors i, Real.log (zf a i) := fun i ↦ by
    have hp := Finset.prod_pos (s := G.checkNeighbors i)
      fun a ha ↦ hzf_pos ((G.mem_checkNeighbors i a).mp ha)
    rw [hvar i, Real.log_div hZ_pos.ne' hp.ne',
      Real.log_prod fun a ha ↦ (hzf_pos ((G.mem_checkNeighbors i a).mp ha)).ne']
  have hlf : ∀ a : F, Real.log (betheFactorZ G (treeVarMsg G β s) a) =
      Real.log Z - ∑ j ∈ G.vnNeighbors a, Real.log (zv j a) := fun a ↦ by
    have hp := Finset.prod_pos (s := G.vnNeighbors a) fun j _ ↦ hzv_pos j a
    rw [hfac a, Real.log_div hZ_pos.ne' hp.ne', Real.log_prod fun j _ ↦ (hzv_pos j a).ne']
  simp_rw [hlv, hlf, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, sum_vnNeighbors_eq_edgeFinset, sum_checkNeighbors_eq_edgeFinset]
  have hcard : (G.edgeFinset.card : ℝ) - Fintype.card F - Fintype.card V = -1 := by
    have hreal : (G.edgeFinset.card : ℝ) + 1 = Fintype.card V + Fintype.card F := by
      exact_mod_cast card_edgeFinset_add_one_of_isTree G hT
    linarith
  have hlin : (↑(#G.edgeFinset) * Real.log Z - (∑ x ∈ G.edgeFinset, Real.log (zv x.1 x.2) +
        ∑ x ∈ G.edgeFinset, Real.log (zf x.2 x.1))) -
      (↑(Fintype.card F) * Real.log Z - ∑ x ∈ G.edgeFinset, Real.log (zv x.1 x.2)) -
      (↑(Fintype.card V) * Real.log Z - ∑ x ∈ G.edgeFinset, Real.log (zf x.2 x.1)) =
      ((G.edgeFinset.card : ℝ) - Fintype.card F - Fintype.card V) * Real.log Z := by ring
  rw [hlin, hcard]; ring

private def edgeProp (P : V → F → Prop) (Q : F → V → Prop) : V ⊕ F → V ⊕ F → Prop
  | .inl i, .inr a => P i a | .inr a, .inl i => Q a i | _, _ => True

private lemma exists_nb_walk [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    {P : V → F → Prop} {Q : F → V → Prop}
    (hV : ∀ i a, G.adj i a → (∀ b ∈ (G.checkNeighbors i).erase a, Q b i) → P i a)
    (hF : ∀ a i, G.adj i a → (∀ j ∈ (G.vnNeighbors a).erase i, P j a) → Q a i) :
    ∀ k : ℕ, ∀ u v : V ⊕ F, (tannerBipartiteGraph G).Adj u v → ¬ edgeProp P Q u v →
      ∃ (z : V ⊕ F) (p : (tannerBipartiteGraph G).Walk u z),
        p.length = k ∧ List.IsChain (· ≠ ·) (s(v, u) :: p.edges)
  | 0, u, _, _, _ => ⟨u, .nil, rfl, by simp⟩
  | k + 1, u, v, hadj, hne => by
    have hstep : ∃ w : V ⊕ F, (tannerBipartiteGraph G).Adj u w ∧ w ≠ v ∧ ¬ edgeProp P Q w u := by
      cases u with
      | inl i => cases v with
        | inl j => exact absurd hadj (tannerBipartiteGraph_adj_inl_inl G i j)
        | inr a =>
          obtain ⟨b, hb, hnq⟩ : ∃ b ∈ (G.checkNeighbors i).erase a, ¬ Q b i := by
            by_contra! hall
            exact hne (hV i a ((tannerBipartiteGraph_adj_inl_inr G i a).mp hadj) hall)
          exact ⟨.inr b, (tannerBipartiteGraph_adj_inl_inr G i b).mpr
            ((G.mem_checkNeighbors i b).mp (Finset.mem_erase.mp hb).2),
            fun h ↦ (Finset.mem_erase.mp hb).1 (Sum.inr.inj h), hnq⟩
      | inr a => cases v with
        | inl i =>
          obtain ⟨j, hj, hnp⟩ : ∃ j ∈ (G.vnNeighbors a).erase i, ¬ P j a := by
            by_contra! hall
            exact hne (hF a i ((tannerBipartiteGraph_adj_inr_inl G a i).mp hadj) hall)
          exact ⟨.inl j, (tannerBipartiteGraph_adj_inr_inl G a j).mpr
            ((G.mem_vnNeighbors a j).mp (Finset.mem_erase.mp hj).2),
            fun h ↦ (Finset.mem_erase.mp hj).1 (Sum.inl.inj h), hnp⟩
        | inr b => exact absurd hadj (tannerBipartiteGraph_adj_inr_inr G a b)
    obtain ⟨w, huw, hwv, hnw⟩ := hstep
    obtain ⟨z, q, hlen, hchain⟩ := exists_nb_walk G hV hF k w u huw.symm hnw
    refine ⟨z, .cons huw q, by simp [hlen], ?_⟩
    rw [SimpleGraph.Walk.edges_cons, List.isChain_cons_cons]
    refine ⟨fun heq ↦ ?_, hchain⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    exacts [(tannerBipartiteGraph G).ne_of_adj hadj h1.symm, hwv h1.symm]

/-- Directed-edge induction principle on any finite acyclic Tanner graph. -/
theorem acyclic_edge_prop [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hA : (tannerBipartiteGraph G).IsAcyclic)
    {P : V → F → Prop} {Q : F → V → Prop}
    (hV : ∀ i a, G.adj i a → (∀ b ∈ (G.checkNeighbors i).erase a, Q b i) → P i a)
    (hF : ∀ a i, G.adj i a → (∀ j ∈ (G.vnNeighbors a).erase i, P j a) → Q a i) :
    (∀ i a, G.adj i a → P i a) ∧ (∀ a i, G.adj i a → Q a i) := by
  have hall : ∀ u v : V ⊕ F, (tannerBipartiteGraph G).Adj u v → edgeProp P Q u v :=
    fun u v hadj ↦ by
      by_contra hnp
      obtain ⟨_, p, hlen, hchain⟩ := exists_nb_walk G hV hF (Fintype.card (V ⊕ F)) u v hadj hnp
      have hle := ((hA.isPath_iff_isChain p).mpr hchain.tail).support_nodup.length_le_card
      rw [p.length_support, hlen] at hle; omega
  exact ⟨fun i a hia ↦ hall (.inl i) (.inr a) ((tannerBipartiteGraph_adj_inl_inr G i a).mpr hia),
    fun a i hia ↦ hall (.inr a) (.inl i) ((tannerBipartiteGraph_adj_inr_inl G a i).mpr hia)⟩

/-- On any finite acyclic Tanner graph, the BP fixed-point equations admit a unique solution
along every edge of `G`. -/
theorem isBPFixedPoint_unique_of_isAcyclic [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hA : (tannerBipartiteGraph G).IsAcyclic) (β : ℝ) (s : V → ℝ)
    {m₁ m₂ : BPVarMsg V F} {mHat₁ mHat₂ : BPFactorMsg V F}
    (hfp₁ : IsBPFixedPoint G β s m₁ mHat₁) (hfp₂ : IsBPFixedPoint G β s m₂ mHat₂) :
    (∀ i a, G.adj i a → m₁ i a = m₂ i a) ∧ (∀ a i, G.adj i a → mHat₁ a i = mHat₂ a i) := by
  refine acyclic_edge_prop G hA (P := fun i a ↦ m₁ i a = m₂ i a)
    (Q := fun a i ↦ mHat₁ a i = mHat₂ a i) (fun i a hia hall ↦ ?_) (fun a i hia hall ↦ ?_)
  · rw [hfp₁.1 i a hia, hfp₂.1 i a hia]
    have hu : ∀ x, unnormBPVar G β s mHat₁ i a x = unnormBPVar G β s mHat₂ i a x := fun x ↦ by
      simp_rw [unnormBPVar_apply]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun b hb ↦ congrFun (hall b hb) x)
    ext x; simp_rw [bpVarStep_apply, zVar_apply, hu]
  · rw [hfp₁.2 a i hia, hfp₂.2 a i hia]
    have hu : ∀ x, unnormBPFactor G m₁ a i x = unnormBPFactor G m₂ a i x := fun x ↦ by
      simp_rw [unnormBPFactor_apply]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp [Finset.prod_congr rfl fun j _ ↦ congrFun (hall j.1 j.2) (y j)]
    ext x; simp_rw [bpFactorStep_apply, zFactor_apply, hu]

/-- Every finite acyclic Tanner graph admits a solution to the BP fixed-point equations. -/
theorem exists_isBPFixedPoint_of_isAcyclic [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hA : (tannerBipartiteGraph G).IsAcyclic) (β : ℝ) (s : V → ℝ) :
    ∃ (m : BPVarMsg V F) (mHat : BPFactorMsg V F), IsBPFixedPoint G β s m mHat :=
  ⟨treeVarMsg G β s, treeFactorMsg G β s, isBPFixedPoint_treeMsg G hA β s⟩

/-- Exactness of BP single-site marginals on any finite tree Tanner graph. -/
theorem bpMarginal_eq_gibbs_marginal_of_isTree [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hT : (tannerBipartiteGraph G).IsTree) (β : ℝ) (s : V → ℝ)
    {m : BPVarMsg V F} {mHat : BPFactorMsg V F} (hfp : IsBPFixedPoint G β s m mHat)
    (i : V) (b : ZMod 2) :
    bpMarginal G β s mHat i b = ∑ x : V → ZMod 2, if x i = b then gibbsProb G β s x else 0 := by
  have heq := (isBPFixedPoint_unique_of_isAcyclic G hT.isAcyclic β s hfp
    (isBPFixedPoint_treeMsg G hT.isAcyclic β s)).2
  have hm : ∀ x_i, unnormBPMarginal G β s mHat i x_i =
      unnormBPMarginal G β s (treeFactorMsg G β s) i x_i := fun x_i ↦ by
    rw [unnormBPMarginal_apply, unnormBPMarginal_apply]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun a ha ↦
      congrFun (heq a i ((G.mem_checkNeighbors i a).mp ha)) x_i)
  have hmarg : bpMarginal G β s mHat i b = bpMarginal G β s (treeFactorMsg G β s) i b := by
    simp_rw [bpMarginal_apply, betheVarZ_apply, hm]
  rw [hmarg, bpMarginal_treeMsg_eq_gibbs G hT β s i b]

/-- Exactness of the Bethe free energy on any finite tree Tanner graph. -/
theorem betheFreeEnergy_eq_neg_div_log_partitionFun_of_isTree [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hT : (tannerBipartiteGraph G).IsTree) (β : ℝ) (s : V → ℝ)
    {m : BPVarMsg V F} {mHat : BPFactorMsg V F} (hfp : IsBPFixedPoint G β s m mHat) :
    betheFreeEnergy G β s m mHat = -(1 / β) * Real.log (partitionFun G β s) := by
  have heq := isBPFixedPoint_unique_of_isAcyclic G hT.isAcyclic β s hfp
    (isBPFixedPoint_treeMsg G hT.isAcyclic β s)
  have hfe : betheFreeEnergy G β s m mHat =
      betheFreeEnergy G β s (treeVarMsg G β s) (treeFactorMsg G β s) := by
    rw [betheFreeEnergy_apply, betheFreeEnergy_apply]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun e hee ↦ congrArg ((1 / β) * Real.log ·) (by
        have hia := (G.mem_edgeFinset e).mp hee
        simp_rw [betheEdgeZ_apply, heq.1 e.1 e.2 hia, heq.2 e.2 e.1 hia]))
      (Finset.sum_congr rfl fun a _ ↦ congrArg ((1 / β) * Real.log ·) (by
        rw [betheFactorZ_apply, betheFactorZ_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp [Finset.prod_congr rfl fun j _ ↦
          congrFun (heq.1 j.1 a ((G.mem_vnNeighbors a j.1).mp j.2)) (x j)])))
      (Finset.sum_congr rfl fun i _ ↦ congrArg ((1 / β) * Real.log ·) (by
        rw [betheVarZ_apply, betheVarZ_apply]
        exact Finset.sum_congr rfl fun x_i _ ↦ congrArg (fun p ↦ Real.exp _ * p)
          (Finset.prod_congr rfl fun a ha ↦
            congrFun (heq.2 a i ((G.mem_checkNeighbors i a).mp ha)) x_i)))
  rw [hfe, betheFreeEnergy_treeMsg_eq G hT β s]

end TreeExactnessProofs

end TreeBPExactness

end Papers.arxiv_2207_00504
