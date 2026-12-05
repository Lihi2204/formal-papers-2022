module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Tan, Dimos V. Dimarogonas,
   "Compatibility checking of multiple control barrier functions for input constrained systems",
   arXiv:2209.02284 (v1), https://arxiv.org/abs/2209.02284. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Preliminaries: Comparison Functions, Control-Affine CBFs, and Forward Invariance

This module formalizes Section II (Preliminaries) of Xiao Tan and Dimos V. Dimarogonas,
"Compatibility checking of multiple control barrier functions for input constrained systems"
(`arXiv:2209.02284v1`), built on `PaperLib.Analysis.ODE.ControlBarrier` and
`PaperLib.Analysis.ODE.CompactExit` under standard Lean axioms.

## Main declarations

1. **Comparison functions**:
   `IsClassKOn`, `IsExtendedClassKOn`, `IsExtendedClassK` with `_def`/`_iff` APIs, bridges to
   `ODE.IsClassK`, sign lemmas, and `exists_isExtendedClassK_extension_of_isExtendedClassKOn`
   (extending a locally Lipschitz extended class $\mathcal{K}$ function on $(-b, a)$ from
   $[-b', a']$ to a globally Lipschitz `IsExtendedClassK` function on $\mathbb{R}$).
2. **Control-affine dynamics and Lie derivatives**:
   `controlAffineRHS`, `controlAffineRHS_eq_odeControlAffineField`, `lieDerivF`, `lieDerivG`,
   `lieDerivF_add_lieDerivG_dotProduct`, and `locallyLipschitzOn_controlAffineRHS`.
3. **Safe sets, admissible input sets, matrix form, and compatibility**:
   `safeSet`, `safeSet_eq_barrierSafeSet`, `isClosed_safeSet`, `cbfAdmissibleSet`,
   `cbfAdmissibleSet_eq_odeCbfInputSet`, `convex_cbfAdmissibleSet`, `robustCbfAdmissibleSet`,
   `cbfMatrix`, `cbfVector`, `mem_cbfAdmissibleSet_iff_matrix`,
   `mem_robustCbfAdmissibleSet_iff_matrix`, `AreCompatibleCBFsWithAlphaOn`,
   `AreCompatibleCBFsWithAlpha`, `AreCompatibleCBFs`, `AreCompatibleCBFsLocalDomain`,
   `AreCompatibleCBFs_iff_localDomain_of_isCompact`, `AreLiterallyCompatibleCBFs`,
   `AreRobustlyCompatibleCBFsWithAlphaOn`, `AreRobustlyCompatibleCBFsWithAlpha`,
   `AreRobustlyCompatibleCBFs`, and `AreLiterallyRobustlyCompatibleCBFs`.
4. **Forward invariance and disturbance robustness**:
   `mem_safeSet_of_cbf_Icc`, `mem_safeSet_of_cbf_Ico`, `isForwardInvariantOn_safeSet_of_cbf`,
   `proposition1_forward_invariance`, `proposition1_global_of_isCompact`, and
   `mem_safeSet_perturbed_of_robust_cbf`.

## Source correspondence

- `main.tex` Section II (`\label{sec:preliminaries}`, lines 219--324):
  - Class $\mathcal{K}$ and extended class $\mathcal{K}$ functions (line 223): `IsClassKOn`,
    `IsExtendedClassKOn`, `IsExtendedClassK`.
  - Control-affine dynamics `\eqref{eq:nonlinear_dyn}`, Lie derivatives (lines 221, 227--230):
    `controlAffineRHS`, `lieDerivF`, `lieDerivG`.
  - Safety set `\eqref{eq:set_c}`, admissible input set `\eqref{eq:k_x}`: `safeSet`,
    `cbfAdmissibleSet`, `convex_cbfAdmissibleSet`.
  - Compatibility `\label{def:compatible_cbf}` (`\eqref{eq:cbf}`), robust compatibility
    (`\eqref{eq:robust_cbf}`), matrix form (`\eqref{eq:feasibility problem}`,
    `\eqref{eq:robust feasibility problem}`): `AreCompatibleCBFs`, `AreLiterallyCompatibleCBFs`,
    `AreRobustlyCompatibleCBFs`, `AreLiterallyRobustlyCompatibleCBFs`, `cbfMatrix`, `cbfVector`.
  - Proposition `\label{prop:foward_invariance}` and perturbation robustness (line 268):
    `proposition1_forward_invariance`, `proposition1_global_of_isCompact`,
    `mem_safeSet_perturbed_of_robust_cbf`.

## Formalization Notes

- In `\eqref{eq:cbf}` and `\eqref{eq:robust_cbf}` (lines 240--243, 261--264), the quantifier order
  $\forall x \in \mathcal{D}, \forall i \in \mathcal{I}, \exists u \in \mathbb{U}$ differs from the
  simultaneous condition $\mathcal{K}(x) \neq \emptyset$ in `\eqref{eq:k_x}` (line 250). Both
  `AreCompatibleCBFs` (simultaneous) and `AreLiterallyCompatibleCBFs` (literal quantifier order),
  together with their robust counterparts, are formalized separately here.
-/

@[expose] public section

open Filter Metric Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2209_02284

/-! ## 1. Comparison Functions -/

section ComparisonFunctions

/-- Local class $\mathcal{K}$ function on `[0, a)` with `0 < a`: continuous on `[0, a)`,
strictly increasing on `[0, a)`, and vanishing at `0`. -/
def IsClassKOn (α : ℝ → ℝ) (a : ℝ) : Prop :=
  0 < a ∧ ContinuousOn α (Ico 0 a) ∧ StrictMonoOn α (Ico 0 a) ∧ α 0 = 0

/-- Defining equality for `IsClassKOn`. -/
theorem isClassKOn_def (α : ℝ → ℝ) (a : ℝ) :
    IsClassKOn α a = (0 < a ∧ ContinuousOn α (Ico 0 a) ∧ StrictMonoOn α (Ico 0 a) ∧ α 0 = 0) :=
  rfl

/-- Characterization of `IsClassKOn`. -/
@[simp, grind =]
theorem isClassKOn_iff {α : ℝ → ℝ} {a : ℝ} :
    IsClassKOn α a ↔ 0 < a ∧ ContinuousOn α (Ico 0 a) ∧ StrictMonoOn α (Ico 0 a) ∧ α 0 = 0 :=
  Iff.rfl

namespace IsClassKOn

variable {α : ℝ → ℝ} {a : ℝ}

/-- The domain upper endpoint of a local class $\mathcal{K}$ function is positive. -/
theorem pos_domain (h : IsClassKOn α a) : 0 < a := h.1

/-- Continuity on `[0, a)` for `IsClassKOn`. -/
theorem continuousOn (h : IsClassKOn α a) : ContinuousOn α (Ico 0 a) := h.2.1

/-- Strict monotonicity on `[0, a)` for `IsClassKOn`. -/
theorem strictMonoOn (h : IsClassKOn α a) : StrictMonoOn α (Ico 0 a) := h.2.2.1

/-- Vanishing at `0` for `IsClassKOn`. -/
theorem map_zero (h : IsClassKOn α a) : α 0 = 0 := h.2.2.2

/-- Monotonicity on `[0, a)` for `IsClassKOn`. -/
theorem monotoneOn (h : IsClassKOn α a) : MonotoneOn α (Ico 0 a) := h.strictMonoOn.monotoneOn

/-- Nonnegativity on `[0, a)` for `IsClassKOn`. -/
theorem nonneg (h : IsClassKOn α a) {r : ℝ} (hr : r ∈ Ico 0 a) : 0 ≤ α r :=
  h.map_zero ▸ h.monotoneOn ⟨le_rfl, h.pos_domain⟩ hr hr.1

/-- Positivity on `(0, a)` for `IsClassKOn`. -/
theorem pos (h : IsClassKOn α a) {r : ℝ} (hr : r ∈ Ioo 0 a) : 0 < α r :=
  h.map_zero ▸ h.strictMonoOn ⟨le_rfl, h.pos_domain⟩ (Ioo_subset_Ico_self hr) hr.1

end IsClassKOn

/-- Any global `ODE.IsClassK` comparison function restricts to `IsClassKOn α a` for any `a > 0`. -/
theorem isClassKOn_of_odeIsClassK {α : ℝ → ℝ} (h : ODE.IsClassK α) {a : ℝ} (ha : 0 < a) :
    IsClassKOn α a :=
  ⟨ha, h.continuousOn.mono Ico_subset_Ici_self,
    h.strictMonoOn.mono Ico_subset_Ici_self, h.map_zero⟩

/-- Local extended class $\mathcal{K}$ function on `(-b, a)` with `0 < b, 0 < a`: continuous on
`(-b, a)`, strictly increasing on `(-b, a)`, and vanishing at `0`. -/
def IsExtendedClassKOn (α : ℝ → ℝ) (b a : ℝ) : Prop :=
  0 < b ∧ 0 < a ∧ ContinuousOn α (Ioo (-b) a) ∧ StrictMonoOn α (Ioo (-b) a) ∧ α 0 = 0

/-- Defining equality for `IsExtendedClassKOn`. -/
theorem isExtendedClassKOn_def (α : ℝ → ℝ) (b a : ℝ) :
    IsExtendedClassKOn α b a =
      (0 < b ∧ 0 < a ∧ ContinuousOn α (Ioo (-b) a) ∧ StrictMonoOn α (Ioo (-b) a) ∧ α 0 = 0) :=
  rfl

/-- Characterization of `IsExtendedClassKOn`. -/
@[simp, grind =]
theorem isExtendedClassKOn_iff {α : ℝ → ℝ} {b a : ℝ} :
    IsExtendedClassKOn α b a ↔
      0 < b ∧ 0 < a ∧ ContinuousOn α (Ioo (-b) a) ∧ StrictMonoOn α (Ioo (-b) a) ∧ α 0 = 0 :=
  Iff.rfl

namespace IsExtendedClassKOn

variable {α : ℝ → ℝ} {b a : ℝ}

/-- The negative-side domain radius of `IsExtendedClassKOn` is positive. -/
theorem pos_left (h : IsExtendedClassKOn α b a) : 0 < b := h.1

/-- The positive-side domain radius of `IsExtendedClassKOn` is positive. -/
theorem pos_right (h : IsExtendedClassKOn α b a) : 0 < a := h.2.1

/-- Continuity on `(-b, a)` for `IsExtendedClassKOn`. -/
theorem continuousOn (h : IsExtendedClassKOn α b a) : ContinuousOn α (Ioo (-b) a) := h.2.2.1

/-- Strict monotonicity on `(-b, a)` for `IsExtendedClassKOn`. -/
theorem strictMonoOn (h : IsExtendedClassKOn α b a) : StrictMonoOn α (Ioo (-b) a) := h.2.2.2.1

/-- Vanishing at `0` for `IsExtendedClassKOn`. -/
theorem map_zero (h : IsExtendedClassKOn α b a) : α 0 = 0 := h.2.2.2.2

/-- Monotonicity on `(-b, a)` for `IsExtendedClassKOn`. -/
theorem monotoneOn (h : IsExtendedClassKOn α b a) : MonotoneOn α (Ioo (-b) a) :=
  h.strictMonoOn.monotoneOn

/-- `0` lies in the open domain `(-b, a)`. -/
theorem zero_mem (h : IsExtendedClassKOn α b a) : (0 : ℝ) ∈ Ioo (-b) a :=
  ⟨neg_lt_zero.mpr h.pos_left, h.pos_right⟩

/-- Negative arguments in `(-b, 0)` map to strictly negative values. -/
theorem neg_lt_zero (h : IsExtendedClassKOn α b a) {s : ℝ} (hs : s ∈ Ioo (-b) 0) : α s < 0 := by
  rw [← h.map_zero]
  exact h.strictMonoOn ⟨hs.1, hs.2.trans h.pos_right⟩ h.zero_mem hs.2

/-- Positive arguments in `(0, a)` map to strictly positive values. -/
theorem pos_of_mem_Ioo (h : IsExtendedClassKOn α b a) {s : ℝ} (hs : s ∈ Ioo 0 a) : 0 < α s := by
  rw [← h.map_zero]
  exact h.strictMonoOn h.zero_mem ⟨(_root_.neg_lt_zero.mpr h.pos_left).trans hs.1, hs.2⟩ hs.1

/-- Restriction of `IsExtendedClassKOn` to `[0, a)` gives `IsClassKOn`. -/
theorem to_isClassKOn (h : IsExtendedClassKOn α b a) : IsClassKOn α a :=
  have hsub : Ico 0 a ⊆ Ioo (-b) a :=
    fun _ hs ↦ ⟨(_root_.neg_lt_zero.mpr h.pos_left).trans_le hs.1, hs.2⟩
  ⟨h.pos_right, h.continuousOn.mono hsub, h.strictMonoOn.mono hsub, h.map_zero⟩

/-- Shrinking the domain `(-b, a)` to `(-b', a')` with `0 < b' ≤ b` and `0 < a' ≤ a` preserves
`IsExtendedClassKOn`. -/
theorem mono (h : IsExtendedClassKOn α b a) {b' a' : ℝ} (hb'0 : 0 < b') (hb' : b' ≤ b)
    (ha'0 : 0 < a') (ha' : a' ≤ a) : IsExtendedClassKOn α b' a' :=
  have hsub : Ioo (-b') a' ⊆ Ioo (-b) a := fun _ hs ↦ ⟨by linarith [hs.1], hs.2.trans_le ha'⟩
  ⟨hb'0, ha'0, h.continuousOn.mono hsub, h.strictMonoOn.mono hsub, h.map_zero⟩

end IsExtendedClassKOn

/-- Global extended class $\mathcal{K}$ function on `ℝ`: continuous, strictly increasing, and
vanishing at `0`. -/
def IsExtendedClassK (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ StrictMono α ∧ α 0 = 0

/-- Defining equality for `IsExtendedClassK`. -/
theorem isExtendedClassK_def (α : ℝ → ℝ) :
    IsExtendedClassK α = (Continuous α ∧ StrictMono α ∧ α 0 = 0) := rfl

/-- Characterization of `IsExtendedClassK`. -/
@[simp, grind =]
theorem isExtendedClassK_iff {α : ℝ → ℝ} :
    IsExtendedClassK α ↔ Continuous α ∧ StrictMono α ∧ α 0 = 0 := Iff.rfl

namespace IsExtendedClassK

variable {α : ℝ → ℝ}

/-- Global continuity of an extended class $\mathcal{K}$ function. -/
theorem continuous (h : IsExtendedClassK α) : Continuous α := h.1

/-- Global strict monotonicity of an extended class $\mathcal{K}$ function. -/
theorem strictMono (h : IsExtendedClassK α) : StrictMono α := h.2.1

/-- Vanishing at `0` for an extended class $\mathcal{K}$ function. -/
theorem map_zero (h : IsExtendedClassK α) : α 0 = 0 := h.2.2

/-- Restriction of a global `IsExtendedClassK` function to `(-b, a)` yields `IsExtendedClassKOn`. -/
theorem to_isExtendedClassKOn (h : IsExtendedClassK α) {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    IsExtendedClassKOn α b a :=
  ⟨hb, ha, h.continuous.continuousOn, h.strictMono.strictMonoOn _, h.map_zero⟩

/-- Restriction of a global `IsExtendedClassK` function to `[0, ∞)` yields `ODE.IsClassK`. -/
theorem to_odeIsClassK (h : IsExtendedClassK α) : ODE.IsClassK α :=
  ⟨h.continuous.continuousOn, h.map_zero, h.strictMono.strictMonoOn _⟩

/-- Negative reals map to strictly negative values under `IsExtendedClassK`. -/
theorem neg_lt_zero (h : IsExtendedClassK α) {s : ℝ} (hs : s < 0) : α s < 0 := by
  rw [← h.map_zero]; exact h.strictMono hs

/-- Positive reals map to strictly positive values under `IsExtendedClassK`. -/
theorem pos (h : IsExtendedClassK α) {s : ℝ} (hs : 0 < s) : 0 < α s := by
  rw [← h.map_zero]; exact h.strictMono hs

end IsExtendedClassK

/-- The identity map is a global extended class $\mathcal{K}$ function. -/
theorem isExtendedClassK_id : IsExtendedClassK id :=
  ⟨continuous_id, strictMono_id, rfl⟩

/-- Any positive scalar multiple `r ↦ c * r` (`0 < c`) is a global extended class $\mathcal{K}$
function. -/
theorem isExtendedClassK_mul_left {c : ℝ} (hc : 0 < c) : IsExtendedClassK (fun r ↦ c * r) :=
  ⟨continuous_const.mul continuous_id, strictMono_id.const_mul hc, mul_zero c⟩

/-- **Global Lipschitz extension of a local extended class $\mathcal{K}$ function**: any
`IsExtendedClassKOn α b a` that is locally Lipschitz on `(-b, a)` agrees on any compact
subinterval `[-b', a']` (`0 < b' < b`, `0 < a' < a`) with a globally Lipschitz `IsExtendedClassK`
function `α' : ℝ → ℝ` extended linearly with slope `1` outside `[-b', a']`. -/
theorem exists_isExtendedClassK_extension_of_isExtendedClassKOn {α : ℝ → ℝ} {b a b' a' : ℝ}
    (hα : IsExtendedClassKOn α b a) (hlip : LocallyLipschitzOn (Ioo (-b) a) α)
    (hb'0 : 0 < b') (hb' : b' < b) (ha'0 : 0 < a') (ha' : a' < a) :
    ∃ α' : ℝ → ℝ, IsExtendedClassK α' ∧ (∃ K : ℝ≥0, LipschitzWith K α') ∧
      EqOn α' α (Icc (-b') a') := by
  have hsub : Icc (-b') a' ⊆ Ioo (-b) a := fun s hs ↦
    ⟨by linarith [hs.1], hs.2.trans_lt ha'⟩
  obtain ⟨L, hL⟩ := (hlip.mono hsub).exists_lipschitzOnWith_of_compact isCompact_Icc
  let K : ℝ≥0 := max L 1
  have hKL : (L : ℝ) ≤ K := by exact_mod_cast le_max_left L 1
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_max_right L 1
  let α' : ℝ → ℝ := fun s ↦
    if s ≤ -b' then α (-b') + (s + b')
    else if s ≤ a' then α s
    else α a' + (s - a')
  have hleft : ∀ s, s ≤ -b' → α' s = α (-b') + (s + b') := fun s hs ↦ by
    dsimp only [α']; rw [ite_eq_left hs]
  have hmid : ∀ s, -b' ≤ s → s ≤ a' → α' s = α s := fun s hs1 hs2 ↦ by
    dsimp only [α']
    by_cases hle : s ≤ -b'
    · obtain rfl : s = -b' := le_antisymm hle hs1
      rw [ite_eq_left le_rfl]; ring
    · rw [ite_eq_right hle, ite_eq_left hs2]
  have hright : ∀ s, a' ≤ s → α' s = α a' + (s - a') := fun s hs ↦ by
    dsimp only [α']
    have hnot : ¬ s ≤ -b' := not_le.mpr (by linarith)
    rw [ite_eq_right hnot]
    by_cases hle : s ≤ a'
    · obtain rfl : s = a' := le_antisymm hle hs
      rw [ite_eq_left le_rfl]; ring
    · rw [ite_eq_right hle]
  have hLip : LipschitzWith K α' := LipschitzWith.of_dist_le_mul fun x y ↦ by
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]; exact this y x (le_of_not_ge hxy)
    have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hseg_left : ∀ u v, u ≤ v → v ≤ -b' → |α' u - α' v| ≤ K * (v - u) := fun u v huv hv ↦ by
      rw [hleft u (huv.trans hv), hleft v hv,
        show α (-b') + (u + b') - (α (-b') + (v + b')) = -(v - u) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr huv)]
      nlinarith
    have hseg_mid : ∀ u v, -b' ≤ u → u ≤ v → v ≤ a' → |α' u - α' v| ≤ K * (v - u) :=
      fun u v hu huv hv ↦ by
        rw [hmid u hu (huv.trans hv), hmid v (hu.trans huv) hv]
        have hd := hL.dist_le_mul u ⟨hu, huv.trans hv⟩ v ⟨hu.trans huv, hv⟩
        rw [Real.dist_eq, Real.dist_eq, abs_sub_comm u v,
          abs_of_nonneg (sub_nonneg.mpr huv)] at hd
        exact hd.trans (mul_le_mul_of_nonneg_right hKL (sub_nonneg.mpr huv))
    have hseg_right : ∀ u v, a' ≤ u → u ≤ v → |α' u - α' v| ≤ K * (v - u) := fun u v hu huv ↦ by
      rw [hright u hu, hright v (hu.trans huv),
        show α a' + (u - a') - (α a' + (v - a')) = -(v - u) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr huv)]
      nlinarith
    rcases le_or_gt x (-b') with hx1 | hx1
    · rcases le_or_gt y (-b') with hy1 | hy1
      · exact hseg_left x y hxy hy1
      · rcases le_or_gt y a' with hy2 | hy2
        · calc |α' x - α' y| ≤ |α' x - α' (-b')| + |α' (-b') - α' y| := abs_sub_le _ _ _
            _ ≤ K * (-b' - x) + K * (y - (-b')) :=
                add_le_add (hseg_left x (-b') hx1 le_rfl)
                  (hseg_mid (-b') y le_rfl hy1.le hy2)
            _ = K * (y - x) := by ring
        · calc |α' x - α' y| ≤ |α' x - α' (-b')| + |α' (-b') - α' y| := abs_sub_le _ _ _
            _ ≤ |α' x - α' (-b')| + (|α' (-b') - α' a'| + |α' a' - α' y|) :=
                add_le_add le_rfl (abs_sub_le _ _ _)
            _ ≤ K * (-b' - x) + (K * (a' - (-b')) + K * (y - a')) :=
                add_le_add (hseg_left x (-b') hx1 le_rfl)
                  (add_le_add (hseg_mid (-b') a' le_rfl (by linarith) le_rfl)
                    (hseg_right a' y le_rfl hy2.le))
            _ = K * (y - x) := by ring
    · rcases le_or_gt x a' with hx2 | hx2
      · rcases le_or_gt y a' with hy2 | hy2
        · exact hseg_mid x y hx1.le hxy hy2
        · calc |α' x - α' y| ≤ |α' x - α' a'| + |α' a' - α' y| := abs_sub_le _ _ _
            _ ≤ K * (a' - x) + K * (y - a') :=
                add_le_add (hseg_mid x a' hx1.le hx2 le_rfl) (hseg_right a' y le_rfl hy2.le)
            _ = K * (y - x) := by ring
      · exact hseg_right x y hx2.le hxy
  have hmono : StrictMono α' := fun x y hxy ↦ by
    have hlt_left : ∀ u v, u < v → v ≤ -b' → α' u < α' v := fun u v huv hv ↦ by
      rw [hleft u (huv.le.trans hv), hleft v hv]; linarith
    have hlt_mid : ∀ u v, -b' ≤ u → u < v → v ≤ a' → α' u < α' v := fun u v hu huv hv ↦ by
      rw [hmid u hu (huv.le.trans hv), hmid v (hu.trans huv.le) hv]
      exact hα.strictMonoOn (hsub ⟨hu, huv.le.trans hv⟩) (hsub ⟨hu.trans huv.le, hv⟩) huv
    have hlt_right : ∀ u v, a' ≤ u → u < v → α' u < α' v := fun u v hu huv ↦ by
      rw [hright u hu, hright v (hu.trans huv.le)]; linarith
    rcases le_or_gt x (-b') with hx1 | hx1
    · rcases le_or_gt y (-b') with hy1 | hy1
      · exact hlt_left x y hxy hy1
      · rcases le_or_gt y a' with hy2 | hy2
        · have h1 : α' x ≤ α' (-b') := by
            rw [hleft x hx1, hleft (-b') le_rfl]; linarith
          exact h1.trans_lt (hlt_mid (-b') y le_rfl hy1 hy2)
        · have h1 : α' x ≤ α' (-b') := by
            rw [hleft x hx1, hleft (-b') le_rfl]; linarith
          have h2 : α' (-b') < α' a' := hlt_mid (-b') a' le_rfl (by linarith) le_rfl
          exact (h1.trans_lt h2).trans (hlt_right a' y le_rfl hy2)
    · rcases le_or_gt x a' with hx2 | hx2
      · rcases le_or_gt y a' with hy2 | hy2
        · exact hlt_mid x y hx1.le hxy hy2
        · have h1 : α' x ≤ α' a' := by
            rcases eq_or_lt_of_le hx2 with rfl | hlt
            · exact le_rfl
            · exact (hlt_mid x a' hx1.le hlt le_rfl).le
          exact h1.trans_lt (hlt_right a' y le_rfl hy2)
      · exact hlt_right x y hx2.le hxy
  have hzero : α' 0 = 0 := by
    rw [hmid 0 (by linarith) ha'0.le, hα.map_zero]
  exact ⟨α', ⟨hLip.continuous, hmono, hzero⟩, ⟨K, hLip⟩, fun s hs ↦ hmid s hs.1 hs.2⟩

end ComparisonFunctions

/-! ## 2. Control-Affine Dynamics and Lie Derivatives -/

section ControlAffine

private lemma locallyLipschitzOn_add {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]
    {D : Set E} {f g : E → F} (hf : LocallyLipschitzOn D f) (hg : LocallyLipschitzOn D g) :
    LocallyLipschitzOn D (fun z ↦ f z + g z) := fun z hz ↦ by
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := hf hz
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := hg hz
  refine ⟨K₁ + K₂, t₁ ∩ t₂, inter_mem ht₁ ht₂,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have h1 := hL₁.dist_le_mul x hx.1 y hy.1
  have h2 := hL₂.dist_le_mul x hx.2 y hy.2
  rw [dist_eq_norm] at h1 h2 ⊢
  calc ‖(f x + g x) - (f y + g y)‖ = ‖(f x - f y) + (g x - g y)‖ := by congr 1; abel
    _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
    _ ≤ (K₁ : ℝ) * dist x y + (K₂ : ℝ) * dist x y := add_le_add h1 h2
    _ = ((K₁ + K₂ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma locallyLipschitzOn_mul_real {E : Type*} [PseudoMetricSpace E] {D : Set E}
    {a b : E → ℝ} (ha : LocallyLipschitzOn D a) (hb : LocallyLipschitzOn D b) :
    LocallyLipschitzOn D (fun z ↦ a z * b z) := fun z hz ↦ by
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := ha hz
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := hb hz
  have ha_cont : ContinuousWithinAt a D z :=
    (hL₁.continuousOn.continuousWithinAt (mem_of_mem_nhdsWithin hz ht₁)).mono_of_mem_nhdsWithin ht₁
  have hb_cont : ContinuousWithinAt b D z :=
    (hL₂.continuousOn.continuousWithinAt (mem_of_mem_nhdsWithin hz ht₂)).mono_of_mem_nhdsWithin ht₂
  have hs₁ : a ⁻¹' ball (a z) 1 ∈ 𝓝[D] z := ha_cont (Metric.ball_mem_nhds (a z) zero_lt_one)
  have hs₂ : b ⁻¹' ball (b z) 1 ∈ 𝓝[D] z := hb_cont (Metric.ball_mem_nhds (b z) zero_lt_one)
  let K : ℝ≥0 := ⟨(|a z| + 1) * (K₂ : ℝ) + (|b z| + 1) * (K₁ : ℝ), by positivity⟩
  refine ⟨K, (t₁ ∩ t₂) ∩ (a ⁻¹' ball (a z) 1 ∩ b ⁻¹' ball (b z) 1),
    inter_mem (inter_mem ht₁ ht₂) (inter_mem hs₁ hs₂),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hax : |a x| ≤ |a z| + 1 := by
    have : |a x| - |a z| ≤ |a x - a z| := abs_sub_abs_le_abs_sub _ _
    have hlt : |a x - a z| < 1 := by simpa only [mem_preimage, mem_ball, Real.dist_eq] using hx.2.1
    linarith
  have hby : |b y| ≤ |b z| + 1 := by
    have : |b y| - |b z| ≤ |b y - b z| := abs_sub_abs_le_abs_sub _ _
    have hlt : |b y - b z| < 1 := by simpa only [mem_preimage, mem_ball, Real.dist_eq] using hy.2.2
    linarith
  have hda := hL₁.dist_le_mul x hx.1.1 y hy.1.1
  have hdb := hL₂.dist_le_mul x hx.1.2 y hy.1.2
  have hKeq : (K : ℝ) = (|a z| + 1) * (K₂ : ℝ) + (|b z| + 1) * (K₁ : ℝ) := rfl
  rw [Real.dist_eq] at hda hdb ⊢
  calc |a x * b x - a y * b y|
      = |a x * (b x - b y) + (a x - a y) * b y| := by congr 1; ring
    _ ≤ |a x * (b x - b y)| + |(a x - a y) * b y| := abs_add_le _ _
    _ = |a x| * |b x - b y| + |a x - a y| * |b y| := by rw [abs_mul, abs_mul]
    _ ≤ (|a z| + 1) * ((K₂ : ℝ) * dist x y) + ((K₁ : ℝ) * dist x y) * (|b z| + 1) := by
        gcongr
    _ = (K : ℝ) * dist x y := by rw [hKeq]; ring

private lemma locallyLipschitzOn_finset_sum {E F ι : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] {D : Set E} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, LocallyLipschitzOn D (f i)) :
    LocallyLipschitzOn D (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (LipschitzWith.const (0 : F)).locallyLipschitz.locallyLipschitzOn
  | @insert a s has ih =>
      have hf_a := hf a (Finset.mem_insert_self a s)
      have hf_s : LocallyLipschitzOn D (fun z ↦ ∑ i ∈ s, f i z) :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_insert has] using locallyLipschitzOn_add hf_a hf_s

private lemma locallyLipschitzOn_pi {E : Type*} [PseudoMetricSpace E] {n : ℕ} {D : Set E}
    {F : E → Fin n → ℝ} (hF : ∀ i, LocallyLipschitzOn D (fun z ↦ F z i)) :
    LocallyLipschitzOn D F := fun z hz ↦ by
  choose K t ht hL using fun i ↦ hF i hz
  refine ⟨Finset.univ.sup K, ⋂ i, t i, iInter_mem.mpr ht,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg (Finset.univ.sup K).coe_nonneg dist_nonneg)]
  intro i
  have h1 := (hL i).dist_le_mul x (mem_iInter.mp hx i) y (mem_iInter.mp hy i)
  have hK : (K i : ℝ) ≤ (Finset.univ.sup K : ℝ≥0) := by
    exact_mod_cast Finset.le_sup (Finset.mem_univ i)
  exact h1.trans (mul_le_mul_of_nonneg_right hK dist_nonneg)

private lemma locallyLipschitzOn_pi_apply {E : Type*} [PseudoMetricSpace E] {m : ℕ} {D : Set E}
    {u : E → Fin m → ℝ} (hu : LocallyLipschitzOn D u) (j : Fin m) :
    LocallyLipschitzOn D (fun z ↦ u z j) := fun z hz ↦ by
  obtain ⟨K, t, ht, hL⟩ := hu hz
  exact ⟨K, t, ht, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
    (dist_le_pi_dist (u x) (u y) j).trans (hL.dist_le_mul x hx y hy)⟩

/-- Right-hand side `f x + g x *ᵥ u` of the control-affine dynamical system
$\dot{x} = \mathfrak{f}(x) + \mathfrak{g}(x) u$. -/
def controlAffineRHS {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  f x + g x *ᵥ u

/-- Defining equality for `controlAffineRHS`. -/
theorem controlAffineRHS_def {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ) (x : Fin n → ℝ) :
    controlAffineRHS f g u x = f x + g x *ᵥ u := rfl

/-- Evaluation of `controlAffineRHS`. -/
@[simp, grind =]
theorem controlAffineRHS_apply {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ) (x : Fin n → ℝ) :
    controlAffineRHS f g u x = f x + g x *ᵥ u := rfl

/-- Exact bridge between `controlAffineRHS` and `ODE.controlAffineField`. -/
theorem controlAffineRHS_eq_odeControlAffineField {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ) (x : Fin n → ℝ) :
    controlAffineRHS f g u x = ODE.controlAffineField f (fun j x k ↦ g x k j) u x := by
  ext i
  simp [controlAffineRHS_apply, ODE.controlAffineField_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Lie derivative $L_{\mathfrak{f}} h(x) = \nabla h(x)^\top \mathfrak{f}(x)$ along the drift
vector field `f`. -/
noncomputable def lieDerivF {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ h x (f x)

/-- Defining equality for `lieDerivF`. -/
theorem lieDerivF_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : lieDerivF f h x = fderiv ℝ h x (f x) := rfl

/-- Evaluation of `lieDerivF`. -/
@[simp, grind =]
theorem lieDerivF_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : lieDerivF f h x = fderiv ℝ h x (f x) := rfl

/-- Lie derivative row vector $L_{\mathfrak{g}} h(x) = \nabla h(x)^\top \mathfrak{g}(x)$ along the
input matrix columns of `g`. -/
noncomputable def lieDerivG {n m : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin m) : ℝ :=
  fderiv ℝ h x (fun k ↦ g x k j)

/-- Defining equality for `lieDerivG`. -/
theorem lieDerivG_def {n m : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin m) :
    lieDerivG g h x j = fderiv ℝ h x (fun k ↦ g x k j) := rfl

/-- Evaluation of `lieDerivG`. -/
@[simp, grind =]
theorem lieDerivG_apply {n m : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin m) :
    lieDerivG g h x j = fderiv ℝ h x (fun k ↦ g x k j) := rfl

/-- Chain-rule decomposition of `fderiv ℝ h x (controlAffineRHS f g u x)` into Lie derivatives
`lieDerivF f h x + (lieDerivG g h x) ⬝ᵥ u`. -/
theorem lieDerivF_add_lieDerivG_dotProduct {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : (Fin n → ℝ) → ℝ)
    (u : Fin m → ℝ) (x : Fin n → ℝ) :
    lieDerivF f h x + (lieDerivG g h x) ⬝ᵥ u = fderiv ℝ h x (controlAffineRHS f g u x) := by
  have hmul : g x *ᵥ u = ∑ j : Fin m, u j • (fun k ↦ g x k j) := by
    ext k
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [controlAffineRHS_apply, map_add, hmul, map_sum]
  simp only [map_smul, smul_eq_mul, lieDerivF_apply, lieDerivG_apply, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (fderiv ℝ h x (fun k ↦ g x k j)) (u j)

/-- Closed-loop control-affine vector field `z ↦ controlAffineRHS f g (u z) z` is locally
Lipschitz on `D` when `f`, every entry of `g`, and `u` are locally Lipschitz on `D`. -/
theorem locallyLipschitzOn_controlAffineRHS {n m : ℕ} {D : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {u : (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : LocallyLipschitzOn D f) (hg : ∀ i j, LocallyLipschitzOn D (fun x ↦ g x i j))
    (hu : LocallyLipschitzOn D u) :
    LocallyLipschitzOn D (fun z ↦ controlAffineRHS f g (u z) z) := by
  have hgu : LocallyLipschitzOn D (fun z ↦ g z *ᵥ u z) :=
    locallyLipschitzOn_pi fun i ↦ by
      change LocallyLipschitzOn D (fun z ↦ ∑ j : Fin m, g z i j * u z j)
      exact locallyLipschitzOn_finset_sum Finset.univ fun j _ ↦
        locallyLipschitzOn_mul_real (hg i j) (locallyLipschitzOn_pi_apply hu j)
  exact locallyLipschitzOn_add hf hgu

end ControlAffine

/-! ## 3. Safe Sets, Admissible Input Sets, Matrix Form, and Compatibility -/

section SafeSetsAndCompatibility

/-- Safety set $\mathcal{C} = \{x \in \mathbb{R}^n : h_i(x) \ge 0,\ \forall i\}$. -/
def safeSet {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 ≤ h i x}

/-- Defining equality for `safeSet`. -/
theorem safeSet_def {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) :
    safeSet h = {x | ∀ i, 0 ≤ h i x} := rfl

/-- Membership characterization for `safeSet`. -/
@[simp, grind =]
theorem mem_safeSet_iff {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    x ∈ safeSet h ↔ ∀ i, 0 ≤ h i x := Iff.rfl

/-- Bridge from `safeSet h` to `ODE.barrierSafeSet` via sign reversal `g_i = -h_i`. -/
theorem safeSet_eq_barrierSafeSet {n N : ℕ} (h : Fin N → (Fin n → ℝ) → ℝ) :
    safeSet h = ODE.barrierSafeSet (fun i x ↦ -h i x) (fun j : Empty ↦ j.elim) := by
  ext x
  simp [safeSet_def, ODE.mem_barrierSafeSet_iff]

/-- If every barrier function `h i` is continuous, `safeSet h` is closed. -/
theorem isClosed_safeSet {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ}
    (hh : ∀ i, Continuous (h i)) : IsClosed (safeSet h) := by
  rw [safeSet_eq_barrierSafeSet]
  exact ODE.isClosed_barrierSafeSet (fun i ↦ (hh i).neg) (fun j ↦ j.elim)

/-- Admissible CBF input set $\mathcal{K}(x) = \{u \in \mathbb{U} :
L_{\mathfrak{f}} h_i(x) + L_{\mathfrak{g}} h_i(x) u + \alpha_i(h_i(x)) \ge 0,\ \forall i\}$. -/
noncomputable def cbfAdmissibleSet {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (x : Fin n → ℝ) : Set (Fin m → ℝ) :=
  {u ∈ U | ∀ i, 0 ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x)}

/-- Defining equality for `cbfAdmissibleSet`. -/
theorem cbfAdmissibleSet_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (x : Fin n → ℝ) :
    cbfAdmissibleSet f g h α U x =
      {u ∈ U | ∀ i, 0 ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x)} :=
  rfl

/-- Membership characterization for `cbfAdmissibleSet`. -/
@[simp, grind =]
theorem mem_cbfAdmissibleSet_iff {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {x : Fin n → ℝ} {u : Fin m → ℝ} :
    u ∈ cbfAdmissibleSet f g h α U x ↔
      u ∈ U ∧ ∀ i, 0 ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x) :=
  Iff.rfl

/-- Membership in `cbfAdmissibleSet` expressed via the Fréchet derivative along
`controlAffineRHS f g u x`. -/
theorem mem_cbfAdmissibleSet_iff_fderiv {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {x : Fin n → ℝ} {u : Fin m → ℝ} :
    u ∈ cbfAdmissibleSet f g h α U x ↔
      u ∈ U ∧ ∀ i, 0 ≤ fderiv ℝ (h i) x (controlAffineRHS f g u x) + α i (h i x) := by
  simp_rw [mem_cbfAdmissibleSet_iff, lieDerivF_add_lieDerivG_dotProduct]

/-- Bridge from `cbfAdmissibleSet` with linear comparison function `r ↦ c * r` to
`ODE.cbfInputSet`. -/
theorem cbfAdmissibleSet_eq_odeCbfInputSet {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (c : ℝ) (U : Set (Fin m → ℝ)) (x : Fin n → ℝ) :
    cbfAdmissibleSet f g h (fun _ r ↦ c * r) U x =
      ODE.cbfInputSet f (fun j x k ↦ g x k j) (fun i z ↦ -h i z)
        (fun j : Empty ↦ j.elim) c U x := by
  ext u
  rw [mem_cbfAdmissibleSet_iff_fderiv, ODE.mem_cbfInputSet_iff]
  refine and_congr_right fun _ ↦ ?_
  have hneg : ∀ i, fderiv ℝ (fun z ↦ -h i z) x = -fderiv ℝ (h i) x := fun i ↦ fderiv_fun_neg
  constructor
  · intro hi
    refine ⟨fun i ↦ ?_, fun j ↦ j.elim⟩
    rw [← controlAffineRHS_eq_odeControlAffineField, hneg i, neg_apply]
    linarith [hi i]
  · intro ⟨hi, _⟩ i
    have h1 := hi i
    rw [← controlAffineRHS_eq_odeControlAffineField, hneg i, neg_apply] at h1
    linarith

/-- If the input constraint set `U` is convex, then `cbfAdmissibleSet f g h α U x` is convex for
every state `x`. -/
theorem convex_cbfAdmissibleSet {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU : Convex ℝ U) (x : Fin n → ℝ) :
    Convex ℝ (cbfAdmissibleSet f g h α U x) := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
  refine ⟨hU hu₁.1 hu₂.1 ha hb hab, fun i ↦ ?_⟩
  have hdot : (lieDerivG g (h i) x) ⬝ᵥ (a • u₁ + b • u₂) =
      a * ((lieDerivG g (h i) x) ⬝ᵥ u₁) + b * ((lieDerivG g (h i) x) ⬝ᵥ u₂) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hdot]
  have h1 := mul_le_mul_of_nonneg_left (hu₁.2 i) ha
  have h2 := mul_le_mul_of_nonneg_left (hu₂.2 i) hb
  have h3 : a * (lieDerivF f (h i) x + α i (h i x)) + b * (lieDerivF f (h i) x + α i (h i x)) =
      lieDerivF f (h i) x + α i (h i x) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- If `U` is closed, then `cbfAdmissibleSet f g h α U x` is closed for every state `x`. -/
theorem isClosed_cbfAdmissibleSet {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU : IsClosed U) (x : Fin n → ℝ) :
    IsClosed (cbfAdmissibleSet f g h α U x) := by
  have heq : cbfAdmissibleSet f g h α U x = U ∩ ⋂ i,
      (fun u : Fin m → ℝ ↦ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x)) ⁻¹'
        Ici 0 := by
    ext u; simp [mem_cbfAdmissibleSet_iff]
  rw [heq]
  refine hU.inter (isClosed_iInter fun i ↦ isClosed_Ici.preimage ?_)
  change Continuous (fun u : Fin m → ℝ ↦
    lieDerivF f (h i) x + (∑ j : Fin m, lieDerivG g (h i) x j * u j) + α i (h i x))
  fun_prop

/-- Robustly admissible CBF input set at state `x` with margin `η`:
`{u ∈ U | ∀ i, η ≤ L_f h_i(x) + L_g h_i(x) u + α_i(h_i(x))}`. -/
noncomputable def robustCbfAdmissibleSet {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (η : ℝ) (x : Fin n → ℝ) :
    Set (Fin m → ℝ) :=
  {u ∈ U | ∀ i, η ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x)}

/-- Defining equality for `robustCbfAdmissibleSet`. -/
theorem robustCbfAdmissibleSet_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (η : ℝ) (x : Fin n → ℝ) :
    robustCbfAdmissibleSet f g h α U η x =
      {u ∈ U | ∀ i, η ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x)} :=
  rfl

/-- Membership characterization for `robustCbfAdmissibleSet`. -/
@[simp, grind =]
theorem mem_robustCbfAdmissibleSet_iff {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {η : ℝ} {x : Fin n → ℝ} {u : Fin m → ℝ} :
    u ∈ robustCbfAdmissibleSet f g h α U η x ↔
      u ∈ U ∧ ∀ i, η ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x) :=
  Iff.rfl

/-- At `η = 0`, `robustCbfAdmissibleSet` equals `cbfAdmissibleSet`. -/
theorem robustCbfAdmissibleSet_zero {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (x : Fin n → ℝ) :
    robustCbfAdmissibleSet f g h α U 0 x = cbfAdmissibleSet f g h α U x :=
  rfl

/-- For `0 ≤ η`, `robustCbfAdmissibleSet` is a subset of `cbfAdmissibleSet`. -/
theorem robustCbfAdmissibleSet_subset_cbfAdmissibleSet {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {η : ℝ}
    (hη : 0 ≤ η) (x : Fin n → ℝ) :
    robustCbfAdmissibleSet f g h α U η x ⊆ cbfAdmissibleSet f g h α U x :=
  fun _ hu ↦ ⟨hu.1, fun i ↦ hη.trans (hu.2 i)⟩

/-- If `U` is convex, `robustCbfAdmissibleSet f g h α U η x` is convex. -/
theorem convex_robustCbfAdmissibleSet {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} (hU : Convex ℝ U) (η : ℝ) (x : Fin n → ℝ) :
    Convex ℝ (robustCbfAdmissibleSet f g h α U η x) := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
  refine ⟨hU hu₁.1 hu₂.1 ha hb hab, fun i ↦ ?_⟩
  have hdot : (lieDerivG g (h i) x) ⬝ᵥ (a • u₁ + b • u₂) =
      a * ((lieDerivG g (h i) x) ⬝ᵥ u₁) + b * ((lieDerivG g (h i) x) ⬝ᵥ u₂) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hdot]
  have h1 := mul_le_mul_of_nonneg_left (hu₁.2 i) ha
  have h2 := mul_le_mul_of_nonneg_left (hu₂.2 i) hb
  have h3 : a * (lieDerivF f (h i) x + α i (h i x)) + b * (lieDerivF f (h i) x + α i (h i x)) =
      lieDerivF f (h i) x + α i (h i x) := by
    rw [← add_mul, hab, one_mul]
  have h4 : a * η + b * η = η := by rw [← add_mul, hab, one_mul]
  linarith

/-- Matrix $A(x)$ whose `i`-th row is $L_{\mathfrak{g}} h_i(x)$. -/
noncomputable def cbfMatrix {n m N : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (h : Fin N → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun i j ↦ lieDerivG g (h i) x j

/-- Defining equality for `cbfMatrix`. -/
theorem cbfMatrix_def {n m N : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (h : Fin N → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    cbfMatrix g h x = Matrix.of fun i j ↦ lieDerivG g (h i) x j := rfl

/-- Entry evaluation of `cbfMatrix`. -/
@[simp, grind =]
theorem cbfMatrix_apply {n m N : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (h : Fin N → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin N) (j : Fin m) :
    cbfMatrix g h x i j = lieDerivG g (h i) x j := rfl

/-- Vector $b(x)$ whose `i`-th entry is $L_{\mathfrak{f}} h_i(x) + \alpha_i(h_i(x))$. -/
noncomputable def cbfVector {n N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ) (x : Fin n → ℝ) : Fin N → ℝ :=
  fun i ↦ lieDerivF f (h i) x + α i (h i x)

/-- Defining equality for `cbfVector`. -/
theorem cbfVector_def {n N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ) (x : Fin n → ℝ) :
    cbfVector f h α x = fun i ↦ lieDerivF f (h i) x + α i (h i x) := rfl

/-- Entry evaluation of `cbfVector`. -/
@[simp, grind =]
theorem cbfVector_apply {n N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : Fin N → (Fin n → ℝ) → ℝ) (α : Fin N → ℝ → ℝ) (x : Fin n → ℝ) (i : Fin N) :
    cbfVector f h α x i = lieDerivF f (h i) x + α i (h i x) := rfl

/-- Matrix-vector characterization of `cbfAdmissibleSet`. -/
theorem mem_cbfAdmissibleSet_iff_matrix {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {x : Fin n → ℝ} {u : Fin m → ℝ} :
    u ∈ cbfAdmissibleSet f g h α U x ↔
      u ∈ U ∧ ∀ i, 0 ≤ (cbfMatrix g h x *ᵥ u + cbfVector f h α x) i := by
  simp only [mem_cbfAdmissibleSet_iff, Pi.add_apply, Matrix.mulVec, cbfMatrix_apply,
    cbfVector_apply, dotProduct]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [show lieDerivF f (h i) x + ∑ j, lieDerivG g (h i) x j * u j + α i (h i x) =
    ∑ j, lieDerivG g (h i) x j * u j + (lieDerivF f (h i) x + α i (h i x)) by ring]

/-- Matrix-vector characterization of `robustCbfAdmissibleSet`. -/
theorem mem_robustCbfAdmissibleSet_iff_matrix {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {η : ℝ} {x : Fin n → ℝ} {u : Fin m → ℝ} :
    u ∈ robustCbfAdmissibleSet f g h α U η x ↔
      u ∈ U ∧ ∀ i, η ≤ (cbfMatrix g h x *ᵥ u + cbfVector f h α x) i := by
  simp only [mem_robustCbfAdmissibleSet_iff, Pi.add_apply, Matrix.mulVec, cbfMatrix_apply,
    cbfVector_apply, dotProduct]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [show lieDerivF f (h i) x + ∑ j, lieDerivG g (h i) x j * u j + α i (h i x) =
    ∑ j, lieDerivG g (h i) x j * u j + (lieDerivF f (h i) x + α i (h i x)) by ring]

/-- Pointwise simultaneous CBF compatibility on a set `D` for a fixed choice of comparison
functions `α`: `∀ x ∈ D, (cbfAdmissibleSet f g h α U x).Nonempty`. -/
def AreCompatibleCBFsWithAlphaOn {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ D, (cbfAdmissibleSet f g h α U x).Nonempty

/-- Defining equality for `AreCompatibleCBFsWithAlphaOn`. -/
theorem areCompatibleCBFsWithAlphaOn_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (D : Set (Fin n → ℝ)) :
    AreCompatibleCBFsWithAlphaOn f g h α U D =
      (∀ x ∈ D, (cbfAdmissibleSet f g h α U x).Nonempty) :=
  rfl

/-- Characterization of `AreCompatibleCBFsWithAlphaOn`. -/
@[simp, grind =]
theorem areCompatibleCBFsWithAlphaOn_iff {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)} :
    AreCompatibleCBFsWithAlphaOn f g h α U D ↔
      ∀ x ∈ D, (cbfAdmissibleSet f g h α U x).Nonempty :=
  Iff.rfl

/-- Simultaneous CBF compatibility with fixed globally defined locally Lipschitz extended class
$\mathcal{K}$ functions `α` on some open neighborhood `D ⊇ safeSet h`. -/
def AreCompatibleCBFsWithAlpha {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) : Prop :=
  (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
    ∃ D : Set (Fin n → ℝ), IsOpen D ∧ safeSet h ⊆ D ∧
      AreCompatibleCBFsWithAlphaOn f g h α U D

/-- Defining equality for `AreCompatibleCBFsWithAlpha`. -/
theorem areCompatibleCBFsWithAlpha_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) :
    AreCompatibleCBFsWithAlpha f g h α U =
      ((∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
        ∃ D : Set (Fin n → ℝ), IsOpen D ∧ safeSet h ⊆ D ∧
          AreCompatibleCBFsWithAlphaOn f g h α U D) :=
  rfl

/-- Characterization of `AreCompatibleCBFsWithAlpha`. -/
@[grind =]
theorem areCompatibleCBFsWithAlpha_iff {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} :
    AreCompatibleCBFsWithAlpha f g h α U ↔
      (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
        ∃ D : Set (Fin n → ℝ), IsOpen D ∧ safeSet h ⊆ D ∧
          AreCompatibleCBFsWithAlphaOn f g h α U D :=
  Iff.rfl

/-- **Compatible control barrier functions** (simultaneous admissibility on an open neighborhood
`D ⊇ safeSet h` for locally Lipschitz extended class $\mathcal{K}$ functions `α`). -/
def AreCompatibleCBFs {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (U : Set (Fin m → ℝ)) : Prop :=
  ∃ α : Fin N → ℝ → ℝ, AreCompatibleCBFsWithAlpha f g h α U

/-- Defining equality for `AreCompatibleCBFs`. -/
theorem areCompatibleCBFs_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (U : Set (Fin m → ℝ)) :
    AreCompatibleCBFs f g h U = ∃ α : Fin N → ℝ → ℝ, AreCompatibleCBFsWithAlpha f g h α U :=
  rfl

/-- Characterization of `AreCompatibleCBFs`. -/
@[grind =]
theorem areCompatibleCBFs_iff {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} :
    AreCompatibleCBFs f g h U ↔ ∃ α : Fin N → ℝ → ℝ, AreCompatibleCBFsWithAlpha f g h α U :=
  Iff.rfl

/-- Local-domain formulation of simultaneous CBF compatibility where each `α i` is a locally
Lipschitz `IsExtendedClassKOn (α i) (b i) (a i)` and `h i x ∈ (-b i, a i)` on `D`. -/
def AreCompatibleCBFsLocalDomain {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (U : Set (Fin m → ℝ)) : Prop :=
  ∃ D : Set (Fin n → ℝ), ∃ b a : Fin N → ℝ, ∃ α : Fin N → ℝ → ℝ,
    IsOpen D ∧ safeSet h ⊆ D ∧
    (∀ i, IsExtendedClassKOn (α i) (b i) (a i) ∧ LocallyLipschitzOn (Ioo (-b i) (a i)) (α i)) ∧
    (∀ x ∈ D, ∀ i, h i x ∈ Ioo (-b i) (a i)) ∧
    AreCompatibleCBFsWithAlphaOn f g h α U D

/-- Defining equality for `AreCompatibleCBFsLocalDomain`. -/
theorem areCompatibleCBFsLocalDomain_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (U : Set (Fin m → ℝ)) :
    AreCompatibleCBFsLocalDomain f g h U =
      (∃ D : Set (Fin n → ℝ), ∃ b a : Fin N → ℝ, ∃ α : Fin N → ℝ → ℝ,
        IsOpen D ∧ safeSet h ⊆ D ∧
        (∀ i, IsExtendedClassKOn (α i) (b i) (a i) ∧
          LocallyLipschitzOn (Ioo (-b i) (a i)) (α i)) ∧
        (∀ x ∈ D, ∀ i, h i x ∈ Ioo (-b i) (a i)) ∧
        AreCompatibleCBFsWithAlphaOn f g h α U D) :=
  rfl

/-- Characterization of `AreCompatibleCBFsLocalDomain`. -/
@[grind =]
theorem areCompatibleCBFsLocalDomain_iff {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} :
    AreCompatibleCBFsLocalDomain f g h U ↔
      ∃ D : Set (Fin n → ℝ), ∃ b a : Fin N → ℝ, ∃ α : Fin N → ℝ → ℝ,
        IsOpen D ∧ safeSet h ⊆ D ∧
        (∀ i, IsExtendedClassKOn (α i) (b i) (a i) ∧
          LocallyLipschitzOn (Ioo (-b i) (a i)) (α i)) ∧
        (∀ x ∈ D, ∀ i, h i x ∈ Ioo (-b i) (a i)) ∧
        AreCompatibleCBFsWithAlphaOn f g h α U D :=
  Iff.rfl

/-- Literal quantifier-swapped CBF compatibility predicate (`∀ x ∈ D, ∀ i, ∃ u ∈ U, ...`). -/
def AreLiterallyCompatibleCBFs {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (U : Set (Fin m → ℝ)) : Prop :=
  ∃ D : Set (Fin n → ℝ), ∃ α : Fin N → ℝ → ℝ,
    IsOpen D ∧ safeSet h ⊆ D ∧
    (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
    ∀ x ∈ D, ∀ i, ∃ u ∈ U, 0 ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x)

/-- Defining equality for `AreLiterallyCompatibleCBFs`. -/
theorem areLiterallyCompatibleCBFs_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (U : Set (Fin m → ℝ)) :
    AreLiterallyCompatibleCBFs f g h U =
      (∃ D : Set (Fin n → ℝ), ∃ α : Fin N → ℝ → ℝ,
        IsOpen D ∧ safeSet h ⊆ D ∧
        (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
        ∀ x ∈ D, ∀ i, ∃ u ∈ U,
          0 ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x)) :=
  rfl

/-- Characterization of `AreLiterallyCompatibleCBFs`. -/
@[grind =]
theorem areLiterallyCompatibleCBFs_iff {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} :
    AreLiterallyCompatibleCBFs f g h U ↔
      ∃ D : Set (Fin n → ℝ), ∃ α : Fin N → ℝ → ℝ,
        IsOpen D ∧ safeSet h ⊆ D ∧
        (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
        ∀ x ∈ D, ∀ i, ∃ u ∈ U,
          0 ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x) :=
  Iff.rfl

/-- Simultaneous CBF compatibility implies the literal per-index condition. -/
theorem AreCompatibleCBFs.to_areLiterallyCompatibleCBFs {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    (hc : AreCompatibleCBFs f g h U) : AreLiterallyCompatibleCBFs f g h U := by
  obtain ⟨α, hα, D, hD, hsub, hK⟩ := hc
  exact ⟨D, α, hD, hsub, hα, fun x hx i ↦
    let ⟨u, hu⟩ := hK x hx
    ⟨u, hu.1, hu.2 i⟩⟩

/-- When `safeSet h` is compact and every `h i` is continuous, global-domain `AreCompatibleCBFs`
is equivalent to local-domain `AreCompatibleCBFsLocalDomain`. -/
theorem AreCompatibleCBFs_iff_localDomain_of_isCompact {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    (hC_comp : IsCompact (safeSet h)) (hh_cont : ∀ i, Continuous (h i)) :
    AreCompatibleCBFs f g h U ↔ AreCompatibleCBFsLocalDomain f g h U := by
  classical
  constructor
  · rintro ⟨α, hα, D, hD_open, hC_sub, hK⟩
    rcases (safeSet h).eq_empty_or_nonempty with hC_emp | hC_ne
    · refine ⟨∅, fun _ ↦ 1, fun _ ↦ 1, α, isOpen_empty, hC_emp.subset, fun i ↦
        ⟨(hα i).1.to_isExtendedClassKOn zero_lt_one zero_lt_one,
          (hα i).2.mono (subset_univ _)⟩,
        fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩
    · choose x_max hx_max_mem hx_max using
        fun i : Fin N ↦ hC_comp.exists_isMaxOn hC_ne (hh_cont i).continuousOn
      let b : Fin N → ℝ := fun _ ↦ 1
      let a : Fin N → ℝ := fun i ↦ h i (x_max i) + 1
      let D' : Set (Fin n → ℝ) := D ∩ ⋂ i, (h i) ⁻¹' Ioo (-b i) (a i)
      refine ⟨D', b, a, α, hD_open.inter (isOpen_iInter_of_finite fun i ↦
          isOpen_Ioo.preimage (hh_cont i)), fun x hx ↦ ⟨hC_sub hx, mem_iInter.mpr fun i ↦ ?_⟩,
        fun i ↦ ⟨(hα i).1.to_isExtendedClassKOn zero_lt_one (by
            have h0 : 0 ≤ h i (x_max i) := hx_max_mem i i
            dsimp [a]; linarith),
          (hα i).2.mono (subset_univ _)⟩,
        fun _ hx i ↦ mem_iInter.mp hx.2 i, fun x hx ↦ hK x hx.1⟩
      have h0 : 0 ≤ h i x := hx i
      have hm : h i x ≤ h i (x_max i) := hx_max i hx
      exact ⟨by dsimp [b]; linarith, by dsimp [a]; linarith⟩
  · rintro ⟨D, b, a, α, hD_open, hC_sub, hα, hrange, hK⟩
    rcases (safeSet h).eq_empty_or_nonempty with hC_emp | hC_ne
    · have hex : ∀ i : Fin N, ∃ α' : ℝ → ℝ,
          IsExtendedClassK α' ∧ (∃ K : ℝ≥0, LipschitzWith K α') ∧
            EqOn α' (α i) (Icc (-(b i / 2)) (a i / 2)) := fun i ↦
        exists_isExtendedClassK_extension_of_isExtendedClassKOn (hα i).1 (hα i).2
          (half_pos (hα i).1.pos_left) (half_lt_self (hα i).1.pos_left)
          (half_pos (hα i).1.pos_right) (half_lt_self (hα i).1.pos_right)
      choose α' hα'_k hα'_lip _ using hex
      refine ⟨α', fun i ↦ ⟨hα'_k i, ?_⟩, ∅, isOpen_empty, hC_emp.subset, fun _ hx ↦ hx.elim⟩
      obtain ⟨K, hLK⟩ := hα'_lip i
      exact hLK.locallyLipschitz.locallyLipschitzOn
    · choose x_max hx_max_mem hx_max using
        fun i : Fin N ↦ hC_comp.exists_isMaxOn hC_ne (hh_cont i).continuousOn
      let b' : Fin N → ℝ := fun i ↦ b i / 2
      let a' : Fin N → ℝ := fun i ↦ (h i (x_max i) + a i) / 2
      have hex : ∀ i : Fin N, ∃ α' : ℝ → ℝ,
          IsExtendedClassK α' ∧ (∃ K : ℝ≥0, LipschitzWith K α') ∧
            EqOn α' (α i) (Icc (-b' i) (a' i)) := fun i ↦ by
        have h0 : 0 ≤ h i (x_max i) := hx_max_mem i i
        have hlt : h i (x_max i) < a i := (hrange (x_max i) (hC_sub (hx_max_mem i)) i).2
        exact exists_isExtendedClassK_extension_of_isExtendedClassKOn (hα i).1 (hα i).2
          (half_pos (hα i).1.pos_left) (half_lt_self (hα i).1.pos_left)
          (by dsimp [a']; linarith) (by dsimp [a']; linarith)
      choose α' hα'_k hα'_lip hα'_eq using hex
      let D' : Set (Fin n → ℝ) := D ∩ ⋂ i, (h i) ⁻¹' Ioo (-b' i) (a' i)
      refine ⟨α', fun i ↦ ⟨hα'_k i, ?_⟩, D',
        hD_open.inter (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (hh_cont i)),
        fun x hx ↦ ⟨hC_sub hx, mem_iInter.mpr fun i ↦ ?_⟩, fun x hx ↦ ?_⟩
      · obtain ⟨K, hLK⟩ := hα'_lip i
        exact hLK.locallyLipschitz.locallyLipschitzOn
      · have h0 : 0 ≤ h i x := hx i
        have hm : h i x ≤ h i (x_max i) := hx_max i hx
        have hlt : h i (x_max i) < a i := (hrange (x_max i) (hC_sub (hx_max_mem i)) i).2
        have hb0 : 0 < b i := (hα i).1.pos_left
        exact ⟨by dsimp [b']; linarith, by dsimp [a']; linarith⟩
      · obtain ⟨u, hu⟩ := hK x hx.1
        refine ⟨u, hu.1, fun i ↦ ?_⟩
        have hmem : h i x ∈ Icc (-b' i) (a' i) := Ioo_subset_Icc_self (mem_iInter.mp hx.2 i)
        rw [hα'_eq i hmem]
        exact hu.2 i

/-- Pointwise simultaneous robust CBF compatibility on a set `D` with margin `η` for fixed
comparison functions `α`. -/
def AreRobustlyCompatibleCBFsWithAlphaOn {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (η : ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ D, (robustCbfAdmissibleSet f g h α U η x).Nonempty

/-- Defining equality for `AreRobustlyCompatibleCBFsWithAlphaOn`. -/
theorem areRobustlyCompatibleCBFsWithAlphaOn_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (η : ℝ) (D : Set (Fin n → ℝ)) :
    AreRobustlyCompatibleCBFsWithAlphaOn f g h α U η D =
      (∀ x ∈ D, (robustCbfAdmissibleSet f g h α U η x).Nonempty) :=
  rfl

/-- Characterization of `AreRobustlyCompatibleCBFsWithAlphaOn`. -/
@[simp, grind =]
theorem areRobustlyCompatibleCBFsWithAlphaOn_iff {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {η : ℝ}
    {D : Set (Fin n → ℝ)} :
    AreRobustlyCompatibleCBFsWithAlphaOn f g h α U η D ↔
      ∀ x ∈ D, (robustCbfAdmissibleSet f g h α U η x).Nonempty :=
  Iff.rfl

/-- Simultaneous robust CBF compatibility with robustness level `η > 0` for fixed locally
Lipschitz extended class $\mathcal{K}$ functions `α` on some open `D ⊇ safeSet h`. -/
def AreRobustlyCompatibleCBFsWithAlpha {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (η : ℝ) : Prop :=
  0 < η ∧ (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
    ∃ D : Set (Fin n → ℝ), IsOpen D ∧ safeSet h ⊆ D ∧
      AreRobustlyCompatibleCBFsWithAlphaOn f g h α U η D

/-- Defining equality for `AreRobustlyCompatibleCBFsWithAlpha`. -/
theorem areRobustlyCompatibleCBFsWithAlpha_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (α : Fin N → ℝ → ℝ) (U : Set (Fin m → ℝ)) (η : ℝ) :
    AreRobustlyCompatibleCBFsWithAlpha f g h α U η =
      (0 < η ∧ (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
        ∃ D : Set (Fin n → ℝ), IsOpen D ∧ safeSet h ⊆ D ∧
          AreRobustlyCompatibleCBFsWithAlphaOn f g h α U η D) :=
  rfl

/-- Characterization of `AreRobustlyCompatibleCBFsWithAlpha`. -/
@[grind =]
theorem areRobustlyCompatibleCBFsWithAlpha_iff {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {η : ℝ} :
    AreRobustlyCompatibleCBFsWithAlpha f g h α U η ↔
      0 < η ∧ (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
        ∃ D : Set (Fin n → ℝ), IsOpen D ∧ safeSet h ⊆ D ∧
          AreRobustlyCompatibleCBFsWithAlphaOn f g h α U η D :=
  Iff.rfl

/-- **Robustly compatible control barrier functions** with robustness level `η > 0`: there exist
locally Lipschitz extended class $\mathcal{K}$ functions `α` and an open `D ⊇ safeSet h` on which
`robustCbfAdmissibleSet f g h α U η x` is nonempty everywhere. -/
def AreRobustlyCompatibleCBFs {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (U : Set (Fin m → ℝ)) (η : ℝ) : Prop :=
  ∃ α : Fin N → ℝ → ℝ, AreRobustlyCompatibleCBFsWithAlpha f g h α U η

/-- Defining equality for `AreRobustlyCompatibleCBFs`. -/
theorem areRobustlyCompatibleCBFs_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (U : Set (Fin m → ℝ)) (η : ℝ) :
    AreRobustlyCompatibleCBFs f g h U η =
      ∃ α : Fin N → ℝ → ℝ, AreRobustlyCompatibleCBFsWithAlpha f g h α U η := by
  rfl

/-- Characterization of `AreRobustlyCompatibleCBFs`. -/
@[grind =]
theorem areRobustlyCompatibleCBFs_iff {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} {η : ℝ} :
    AreRobustlyCompatibleCBFs f g h U η ↔
      ∃ α : Fin N → ℝ → ℝ, AreRobustlyCompatibleCBFsWithAlpha f g h α U η :=
  Iff.rfl

/-- Literal quantifier-swapped robust CBF compatibility predicate
(`∀ x ∈ D, ∀ i, ∃ u ∈ U, ... ≥ η`). -/
def AreLiterallyRobustlyCompatibleCBFs {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (U : Set (Fin m → ℝ)) (η : ℝ) : Prop :=
  0 < η ∧ ∃ D : Set (Fin n → ℝ), ∃ α : Fin N → ℝ → ℝ,
    IsOpen D ∧ safeSet h ⊆ D ∧
    (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
    ∀ x ∈ D, ∀ i, ∃ u ∈ U, η ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x)

/-- Defining equality for `AreLiterallyRobustlyCompatibleCBFs`. -/
theorem areLiterallyRobustlyCompatibleCBFs_def {n m N : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (h : Fin N → (Fin n → ℝ) → ℝ)
    (U : Set (Fin m → ℝ)) (η : ℝ) :
    AreLiterallyRobustlyCompatibleCBFs f g h U η =
      (0 < η ∧ ∃ D : Set (Fin n → ℝ), ∃ α : Fin N → ℝ → ℝ,
        IsOpen D ∧ safeSet h ⊆ D ∧
        (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
        ∀ x ∈ D, ∀ i, ∃ u ∈ U,
          η ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x)) :=
  rfl

/-- Characterization of `AreLiterallyRobustlyCompatibleCBFs`. -/
@[grind =]
theorem areLiterallyRobustlyCompatibleCBFs_iff {n m N : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {h : Fin N → (Fin n → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} {η : ℝ} :
    AreLiterallyRobustlyCompatibleCBFs f g h U η ↔
      0 < η ∧ ∃ D : Set (Fin n → ℝ), ∃ α : Fin N → ℝ → ℝ,
        IsOpen D ∧ safeSet h ⊆ D ∧
        (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
        ∀ x ∈ D, ∀ i, ∃ u ∈ U,
          η ≤ lieDerivF f (h i) x + (lieDerivG g (h i) x) ⬝ᵥ u + α i (h i x) :=
  Iff.rfl

/-- Robust compatibility on `D` with `0 ≤ η` implies compatibility on `D`. -/
theorem AreRobustlyCompatibleCBFsWithAlphaOn.to_areCompatibleCBFsWithAlphaOn {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {η : ℝ}
    {D : Set (Fin n → ℝ)} (hη : 0 ≤ η)
    (hrob : AreRobustlyCompatibleCBFsWithAlphaOn f g h α U η D) :
    AreCompatibleCBFsWithAlphaOn f g h α U D := fun x hx ↦
  (hrob x hx).mono (robustCbfAdmissibleSet_subset_cbfAdmissibleSet hη x)

/-- Robust compatibility with `α` implies compatibility with `α`. -/
theorem AreRobustlyCompatibleCBFsWithAlpha.to_areCompatibleCBFsWithAlpha {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ} {U : Set (Fin m → ℝ)} {η : ℝ}
    (hrob : AreRobustlyCompatibleCBFsWithAlpha f g h α U η) :
    AreCompatibleCBFsWithAlpha f g h α U :=
  let ⟨hη, hα, D, hD, hsub, hK⟩ := hrob
  ⟨hα, D, hD, hsub, hK.to_areCompatibleCBFsWithAlphaOn hη.le⟩

/-- Robust compatibility implies compatibility. -/
theorem AreRobustlyCompatibleCBFs.to_areCompatibleCBFs {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {U : Set (Fin m → ℝ)} {η : ℝ}
    (hrob : AreRobustlyCompatibleCBFs f g h U η) : AreCompatibleCBFs f g h U :=
  let ⟨α, hα⟩ := hrob
  ⟨α, hα.to_areCompatibleCBFsWithAlpha⟩

/-- Simultaneous robust compatibility implies the literal per-index robust condition. -/
theorem AreRobustlyCompatibleCBFs.to_areLiterallyRobustlyCompatibleCBFs {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {U : Set (Fin m → ℝ)} {η : ℝ}
    (hrob : AreRobustlyCompatibleCBFs f g h U η) :
    AreLiterallyRobustlyCompatibleCBFs f g h U η := by
  obtain ⟨α, hη, hα, D, hD, hsub, hK⟩ := hrob
  exact ⟨hη, D, α, hD, hsub, hα, fun x hx i ↦
    let ⟨u, hu⟩ := hK x hx
    ⟨u, hu.1, hu.2 i⟩⟩

end SafeSetsAndCompatibility

/-! ## 4. Forward Invariance (Proposition 1) and Perturbed Systems -/

section ForwardInvariance

private lemma nonneg_of_hasDerivWithinAt_ge_neg_classKOn {φ φ' α : ℝ → ℝ} {T b a : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 T)) (hφ0 : 0 ≤ φ 0)
    (hα : IsExtendedClassKOn α b a)
    (hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt φ (φ' s) (Ici s) s)
    (hineq : ∀ s ∈ Ico 0 T, -α (φ s) ≤ φ' s) :
    ∀ t ∈ Icc 0 T, 0 ≤ φ t := by
  intro t ht
  by_contra hneg
  rw [not_le] at hneg
  let A : Set ℝ := {s ∈ Icc 0 t | 0 ≤ φ s}
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hφt_cont : ContinuousOn φ (Icc 0 t) := hφ_cont.mono (Icc_subset_Icc_right htT)
  have hA_closed : IsClosed A := hφt_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, ht0⟩, hφ0⟩
  have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_mem : t₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by linarith [h ▸ ht₀_mem.2]
  have hneg_after : ∀ s ∈ Ioc t₀ t, φ s < 0 := fun s hs ↦ by_contra fun hnot ↦
    not_lt_of_ge (le_csSup hA_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩) hs.1
  have hφt₀_le : φ t₀ ≤ 0 := by
    have hne : (𝓝[Ioo t₀ t] t₀).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT ht₀_lt]; infer_instance
    exact le_of_tendsto
      ((hφt_cont t₀ ht₀_mem.1).mono
        (show Ioo t₀ t ⊆ Icc 0 t from fun s hs ↦ ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩))
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg_after s ⟨hs.1, hs.2.le⟩).le)
  have hφt₀ : φ t₀ = 0 := le_antisymm hφt₀_le ht₀_mem.2
  have hball : Ioo (-b) b ∈ 𝓝 (φ t₀) := by
    rw [hφt₀]; exact Ioo_mem_nhds (neg_lt_zero.mpr hα.pos_left) hα.pos_left
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp ((hφt_cont t₀ ht₀_mem.1) hball)
  let t₁ : ℝ := min t (t₀ + δ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt (by linarith)
  have ht₁_le_t : t₁ ≤ t := min_le_left _ _
  have hderiv_ge : ∀ s ∈ Ico t₀ t₁, 0 ≤ φ' s := fun s hs ↦ by
    have hs_ico : s ∈ Ico 0 T := ⟨ht₀_mem.1.1.trans hs.1, (hs.2.trans_le ht₁_le_t).trans_le htT⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · simpa only [hφt₀, hα.map_zero, neg_zero] using hineq t₀ hs_ico
    · have hs_ball : s ∈ ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
        have : s < t₀ + δ / 2 := hs.2.trans_le (min_le_right _ _)
        linarith
      have hφs_mem : φ s ∈ Ioo (-b) 0 :=
        ⟨(hδ ⟨hs_ball, ht₀_mem.1.1.trans hgt.le, (hs.2.trans_le ht₁_le_t).le⟩).1,
          hneg_after s ⟨hgt, (hs.2.trans_le ht₁_le_t).le⟩⟩
      exact ((neg_pos.mpr (hα.neg_lt_zero hφs_mem)).le).trans (hineq s hs_ico)
  have hle : (0 : ℝ) ≤ φ t₁ :=
    image_le_of_deriv_right_le_deriv_boundary (f := fun _ ↦ (0 : ℝ)) (f' := fun _ ↦ (0 : ℝ))
      continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
      (by linarith [ht₀_mem.2])
      (hφt_cont.mono fun _ hs ↦ ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans ht₁_le_t⟩)
      (fun s hs ↦ hderiv s ⟨ht₀_mem.1.1.trans hs.1, (hs.2.trans_le ht₁_le_t).trans_le htT⟩)
      hderiv_ge ⟨ht₀_lt_t₁.le, le_rfl⟩
  exact absurd (hneg_after t₁ ⟨ht₀_lt_t₁, ht₁_le_t⟩) (not_lt_of_ge hle)

/-- **Closed-loop safe-set invariance on `[0, T]` (local extended class $\mathcal{K}$ version)**:
any local forward ODE solution of $\dot{x} = \mathfrak{f}(x) + \mathfrak{g}(x) u(x)$ on `[0, T]`
in `D` starting in `safeSet h` remains in `safeSet h` when `u z ∈ cbfAdmissibleSet f g h α U z`
on `D`. -/
theorem mem_safeSet_of_cbf_Icc_of_isExtendedClassKOn {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ} {b a : Fin N → ℝ}
    {U : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin n → ℝ} {T : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ODE.IsLocalForwardODESol (fun z ↦ controlAffineRHS f g (u z) z) D x₀ T x)
    (hx₀ : x₀ ∈ safeSet h)
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassKOn (α i) (b i) (a i))
    (hu : ∀ z ∈ D, u z ∈ cbfAdmissibleSet f g h α U z) :
    ∀ t ∈ Icc 0 T, x t ∈ safeSet h := fun t ht i ↦ by
  have hcont : ContinuousOn (fun s ↦ h i (x s)) (Icc 0 T) := fun s hs ↦
    (hh_diff (x s) (hx.mem_domain hs) i).continuousAt.comp_continuousWithinAt
      (hx.continuousOn s hs)
  have hderiv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun τ ↦ h i (x τ))
        (fderiv ℝ (h i) (x s) (controlAffineRHS f g (u (x s)) (x s))) (Ici s) s :=
    fun s hs ↦ (hh_diff (x s) (hx.mem_domain (Ico_subset_Icc_self hs)) i).hasFDerivAt
      |>.comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs)
  have hineq : ∀ s ∈ Ico 0 T,
      -α i (h i (x s)) ≤ fderiv ℝ (h i) (x s) (controlAffineRHS f g (u (x s)) (x s)) :=
    fun s hs ↦ by
      rw [← lieDerivF_add_lieDerivG_dotProduct]
      linarith [(hu (x s) (hx.mem_domain (Ico_subset_Icc_self hs))).2 i]
  exact nonneg_of_hasDerivWithinAt_ge_neg_classKOn hcont
    (hx.apply_zero ▸ hx₀ i) (hα i) hderiv hineq t ht

/-- **Closed-loop safe-set invariance on `[0, T]`**: global extended class $\mathcal{K}$ version of
`mem_safeSet_of_cbf_Icc_of_isExtendedClassKOn`. -/
theorem mem_safeSet_of_cbf_Icc {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin n → ℝ} {T : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ODE.IsLocalForwardODESol (fun z ↦ controlAffineRHS f g (u z) z) D x₀ T x)
    (hx₀ : x₀ ∈ safeSet h)
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D, u z ∈ cbfAdmissibleSet f g h α U z) :
    ∀ t ∈ Icc 0 T, x t ∈ safeSet h :=
  mem_safeSet_of_cbf_Icc_of_isExtendedClassKOn hx hx₀ hh_diff
    (fun i ↦ (hα i).to_isExtendedClassKOn zero_lt_one zero_lt_one) hu

/-- **Closed-loop safe-set invariance on `[0, T)`** (local extended class $\mathcal{K}$ version). -/
theorem mem_safeSet_of_cbf_Ico_of_isExtendedClassKOn {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ} {b a : Fin N → ℝ}
    {U : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin n → ℝ} {T : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ODE.IsForwardODESolIco (fun z ↦ controlAffineRHS f g (u z) z) D x₀ T x)
    (hx₀ : x₀ ∈ safeSet h)
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassKOn (α i) (b i) (a i))
    (hu : ∀ z ∈ D, u z ∈ cbfAdmissibleSet f g h α U z) :
    ∀ t ∈ Ico 0 T, x t ∈ safeSet h := fun t ht ↦
  mem_safeSet_of_cbf_Icc_of_isExtendedClassKOn (hx.restrict_Icc ht.1 ht.2) hx₀ hh_diff hα hu t
    ⟨ht.1, le_rfl⟩

/-- **Closed-loop safe-set invariance on `[0, T)`**. -/
theorem mem_safeSet_of_cbf_Ico {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin n → ℝ} {T : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ODE.IsForwardODESolIco (fun z ↦ controlAffineRHS f g (u z) z) D x₀ T x)
    (hx₀ : x₀ ∈ safeSet h)
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D, u z ∈ cbfAdmissibleSet f g h α U z) :
    ∀ t ∈ Ico 0 T, x t ∈ safeSet h :=
  mem_safeSet_of_cbf_Ico_of_isExtendedClassKOn hx hx₀ hh_diff
    (fun i ↦ (hα i).to_isExtendedClassKOn zero_lt_one zero_lt_one) hu

/-- **Closed-loop forward invariance of `safeSet h` on `D`** (local extended class $\mathcal{K}$
version). -/
theorem isForwardInvariantOn_safeSet_of_cbf_of_isExtendedClassKOn {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ} {b a : Fin N → ℝ}
    {U : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassKOn (α i) (b i) (a i))
    (hu : ∀ z ∈ D, u z ∈ cbfAdmissibleSet f g h α U z) :
    ODE.IsForwardInvariantOn (fun z ↦ controlAffineRHS f g (u z) z) D (safeSet h) :=
  fun _ hx₀ _ hx t ht ↦
    mem_safeSet_of_cbf_Icc_of_isExtendedClassKOn (hx.restrict_Icc ht) hx₀ hh_diff hα hu t
      ⟨ht, le_rfl⟩

/-- **Closed-loop forward invariance of `safeSet h` on `D`**. -/
theorem isForwardInvariantOn_safeSet_of_cbf {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D, u z ∈ cbfAdmissibleSet f g h α U z) :
    ODE.IsForwardInvariantOn (fun z ↦ controlAffineRHS f g (u z) z) D (safeSet h) :=
  isForwardInvariantOn_safeSet_of_cbf_of_isExtendedClassKOn hh_diff
    (fun i ↦ (hα i).to_isExtendedClassKOn zero_lt_one zero_lt_one) hu

/-- **Forward invariance for compatible CBFs**: if `h` are compatible CBFs (`AreCompatibleCBFs`),
then there exist an open `D ⊇ safeSet h` and locally Lipschitz extended class $\mathcal{K}$
functions `α` such that any locally Lipschitz feedback law `u x ∈ cbfAdmissibleSet f g h α U x`
on `D` admits a unique maximal forward trajectory from every `x₀ ∈ safeSet h` remaining in
`safeSet h` on its maximal interval of existence (and renders `safeSet h` forward invariant
on `D`). -/
theorem proposition1_forward_invariance {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    (hf : LocallyLipschitz f) (hg : ∀ i j, LocallyLipschitz (fun x ↦ g x i j))
    (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hcomp : AreCompatibleCBFs f g h U) :
    ∃ D : Set (Fin n → ℝ), ∃ α : Fin N → ℝ → ℝ,
      IsOpen D ∧ safeSet h ⊆ D ∧
      (∀ i, IsExtendedClassK (α i) ∧ LocallyLipschitzOn univ (α i)) ∧
      AreCompatibleCBFsWithAlphaOn f g h α U D ∧
      ∀ u : (Fin n → ℝ) → (Fin m → ℝ),
        LocallyLipschitzOn D u →
        (∀ x ∈ D, u x ∈ cbfAdmissibleSet f g h α U x) →
        ODE.IsForwardInvariantOn (fun z ↦ controlAffineRHS f g (u z) z) D (safeSet h) ∧
        ∀ x₀ ∈ safeSet h,
          (∃ x : ℝ → Fin n → ℝ,
            ODE.IsGlobalForwardODESol (fun z ↦ controlAffineRHS f g (u z) z) D x₀ x ∧
            (∀ t ∈ Ici 0, x t ∈ safeSet h) ∧
            ∀ y : ℝ → Fin n → ℝ,
              ODE.IsGlobalForwardODESol (fun z ↦ controlAffineRHS f g (u z) z) D x₀ y →
                EqOn y x (Ici 0)) ∨
          (∃ T_max > (0 : ℝ), ∃ x : ℝ → Fin n → ℝ,
            ODE.forwardExistenceSet (fun z ↦ controlAffineRHS f g (u z) z) D x₀ = Ico 0 T_max ∧
            ODE.IsForwardODESolIco (fun z ↦ controlAffineRHS f g (u z) z) D x₀ T_max x ∧
            (∀ t ∈ Ico 0 T_max, x t ∈ safeSet h) ∧
            ∀ y : ℝ → Fin n → ℝ,
              ODE.IsForwardODESolIco (fun z ↦ controlAffineRHS f g (u z) z) D x₀ T_max y →
                EqOn y x (Ico 0 T_max)) := by
  obtain ⟨α, hα, D, hD_open, hC_sub, hK⟩ := hcomp
  have hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z := fun z _ i ↦
    ((hh i).differentiable one_ne_zero) z
  refine ⟨D, α, hD_open, hC_sub, hα, hK, fun u hu_lip hu_mem ↦ ⟨?_, fun x₀ hx₀ ↦ ?_⟩⟩
  · exact isForwardInvariantOn_safeSet_of_cbf hh_diff (fun i ↦ (hα i).1) hu_mem
  · have hv_lip : LocallyLipschitzOn D (fun z ↦ controlAffineRHS f g (u z) z) :=
      locallyLipschitzOn_controlAffineRHS hf.locallyLipschitzOn
        (fun i j ↦ (hg i j).locallyLipschitzOn) hu_lip
    rcases ODE.exists_globalForwardODESol_or_compact_exit hD_open hv_lip (hC_sub hx₀) with
      ⟨x, hx, huniq⟩ | ⟨T_max, hT_pos, x, hset, hx, huniq, _⟩
    · exact Or.inl ⟨x, hx, fun t ht ↦
        isForwardInvariantOn_safeSet_of_cbf hh_diff (fun i ↦ (hα i).1) hu_mem x₀ hx₀ x hx t ht,
        huniq⟩
    · exact Or.inr ⟨T_max, hT_pos, x, hset, hx,
        mem_safeSet_of_cbf_Ico hx hx₀ hh_diff (fun i ↦ (hα i).1) hu_mem, huniq⟩

/-- **Global forward existence and uniqueness under a compact safe set**: if `safeSet h` is
compact and contained in open `D`, and `f`, `g`, `u` are locally Lipschitz on `D` with
`u z ∈ cbfAdmissibleSet f g h α U z`, then every `x₀ ∈ safeSet h` admits a unique global forward
solution in `D` staying in `safeSet h` for all `t ≥ 0`. -/
theorem proposition1_global_of_isCompact {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → (Fin m → ℝ)}
    (hD_open : IsOpen D) (hC_sub : safeSet h ⊆ D) (hC_comp : IsCompact (safeSet h))
    (hf : LocallyLipschitzOn D f) (hg : ∀ i j, LocallyLipschitzOn D (fun x ↦ g x i j))
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu_lip : LocallyLipschitzOn D u) (hu_mem : ∀ z ∈ D, u z ∈ cbfAdmissibleSet f g h α U z) :
    ∀ x₀ ∈ safeSet h,
      ∃ x : ℝ → Fin n → ℝ,
        ODE.IsGlobalForwardODESol (fun z ↦ controlAffineRHS f g (u z) z) D x₀ x ∧
        (∀ t ∈ Ici 0, x t ∈ safeSet h) ∧
        ∀ y : ℝ → Fin n → ℝ,
          ODE.IsGlobalForwardODESol (fun z ↦ controlAffineRHS f g (u z) z) D x₀ y →
            EqOn y x (Ici 0) := fun x₀ hx₀ ↦
  ODE.existsUnique_globalForwardODESol_of_compact_trap (x₀ := x₀) hD_open
    (locallyLipschitzOn_controlAffineRHS hf hg hu_lip) hC_comp hC_sub hx₀
    fun _ _ _ hx ↦ mem_safeSet_of_cbf_Icc hx hx₀ hh_diff hα hu_mem

/-- **Perturbed closed-loop safe-set invariance on `[0, T]` under robust CBFs**: if
`u z ∈ robustCbfAdmissibleSet f g h α U η z` and `|fderiv ℝ (h i) z (w z)| ≤ η` on `D`, then
every local forward ODE solution of $\dot{x} = \mathfrak{f}(x) + \mathfrak{g}(x) u(x) + w(x)$ on
`[0, T]` starting in `safeSet h` remains in `safeSet h`. -/
theorem mem_safeSet_perturbed_of_robust_cbf {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {η : ℝ} {D : Set (Fin n → ℝ)}
    {u : (Fin n → ℝ) → (Fin m → ℝ)} {w : (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {T : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ODE.IsLocalForwardODESol (fun z ↦ controlAffineRHS f g (u z) z + w z) D x₀ T x)
    (hx₀ : x₀ ∈ safeSet h)
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D, u z ∈ robustCbfAdmissibleSet f g h α U η z)
    (hw : ∀ z ∈ D, ∀ i, |fderiv ℝ (h i) z (w z)| ≤ η) :
    ∀ t ∈ Icc 0 T, x t ∈ safeSet h := fun t ht i ↦ by
  have hcont : ContinuousOn (fun s ↦ h i (x s)) (Icc 0 T) := fun s hs ↦
    (hh_diff (x s) (hx.mem_domain hs) i).continuousAt.comp_continuousWithinAt
      (hx.continuousOn s hs)
  have hderiv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun τ ↦ h i (x τ))
        (fderiv ℝ (h i) (x s) (controlAffineRHS f g (u (x s)) (x s) + w (x s))) (Ici s) s :=
    fun s hs ↦ (hh_diff (x s) (hx.mem_domain (Ico_subset_Icc_self hs)) i).hasFDerivAt
      |>.comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs)
  have hineq : ∀ s ∈ Ico 0 T,
      -α i (h i (x s)) ≤ fderiv ℝ (h i) (x s) (controlAffineRHS f g (u (x s)) (x s) + w (x s)) :=
    fun s hs ↦ by
      have hzs : x s ∈ D := hx.mem_domain (Ico_subset_Icc_self hs)
      rw [map_add, ← lieDerivF_add_lieDerivG_dotProduct]
      have h1 := (hu (x s) hzs).2 i
      have h2 := (abs_le.mp (hw (x s) hzs i)).1
      linarith
  exact nonneg_of_hasDerivWithinAt_ge_neg_classKOn hcont (hx.apply_zero ▸ hx₀ i)
    ((hα i).to_isExtendedClassKOn zero_lt_one zero_lt_one) hderiv hineq t ht

/-- **Perturbed closed-loop forward invariance of `safeSet h` on `D`** under robust CBFs and
disturbance bound `|fderiv ℝ (h i) z (w z)| ≤ η`. -/
theorem isForwardInvariantOn_safeSet_perturbed_of_robust_cbf {n m N : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {h : Fin N → (Fin n → ℝ) → ℝ} {α : Fin N → ℝ → ℝ}
    {U : Set (Fin m → ℝ)} {η : ℝ} {D : Set (Fin n → ℝ)}
    {u : (Fin n → ℝ) → (Fin m → ℝ)} {w : (Fin n → ℝ) → (Fin n → ℝ)}
    (hh_diff : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (h i) z)
    (hα : ∀ i, IsExtendedClassK (α i))
    (hu : ∀ z ∈ D, u z ∈ robustCbfAdmissibleSet f g h α U η z)
    (hw : ∀ z ∈ D, ∀ i, |fderiv ℝ (h i) z (w z)| ≤ η) :
    ODE.IsForwardInvariantOn (fun z ↦ controlAffineRHS f g (u z) z + w z) D (safeSet h) :=
  fun _ hx₀ _ hx t ht ↦
    mem_safeSet_perturbed_of_robust_cbf (hx.restrict_Icc ht) hx₀ hh_diff hα hu hw t ⟨ht, le_rfl⟩

end ForwardInvariance

end Papers.arxiv_2209_02284
