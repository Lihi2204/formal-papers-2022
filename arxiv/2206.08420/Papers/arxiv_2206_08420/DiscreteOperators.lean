module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Jeremias Knoblauch,
   François-Xavier Briol, Chris. J. Oates, "Generalised Bayesian Inference for Discrete
   Intractable Likelihood", arXiv:2206.08420 (v2), https://arxiv.org/abs/2206.08420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.SuccPred.LinearLocallyFinite
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Int.Interval

/-!
# Discrete Difference and Divergence Operators on Locally Finite Ordered Grids

Formalizes Standing Assumption 1, Definition 1 (`asmp:oss`), Definition 2 (`def: diffop`),
Lemma 1 (`prop:invertible`), Lemma 2 (`prop:sumbypart`), and order-preserving transformation
invariance for `arXiv:2206.08420v2`.
-/

public section

namespace Papers.arxiv_2206_08420

open Order

universe u v

/-! ### Domain spaces, embedding, and zero-extension -/

section Domain

/-- Product discrete domain $\mathcal{X} = S_1 \times \dots \times S_d$. -/
abbrev X {d : ℕ} (S : Fin d → Type u) : Type u := (i : Fin d) → S i
/-- Boundary-extended space $\mathcal{X}^\star = S_1^\star \times \dots \times S_d^\star$
(`none` represents $\star$). -/
abbrev XStar {d : ℕ} (S : Fin d → Type u) : Type u := (i : Fin d) → Option (S i)

/-- Under Standing Assumption 1 (`Nontrivial (S i)`), $\mathcal{X}$ is nonempty. -/
theorem nonempty_X_of_nontrivial {d : ℕ} {S : Fin d → Type u} [∀ i, Nontrivial (S i)] :
    Nonempty (X S) := inferInstance
/-- Under Standing Assumption 1, $\mathcal{X}$ is countable. -/
theorem countable_X {d : ℕ} {S : Fin d → Type u}
    [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)] : Countable (X S) := inferInstance

variable {d : ℕ} {S : Fin d → Type u}

/-- Canonical embedding $\mathcal{X} \hookrightarrow \mathcal{X}^\star$. -/
def embedX (x : X S) : XStar S := fun i ↦ some (x i)
/-- Unfolding equation for `embedX`. -/
theorem embedX_def : (embedX : X S → XStar S) = fun x i ↦ some (x i) := by rfl
/-- Coordinate evaluation of `embedX`. -/
@[simp] theorem embedX_apply (x : X S) (i : Fin d) : embedX x i = some (x i) := by rfl
/-- `embedX` is injective. -/
theorem embedX_injective : Function.Injective (embedX (S := S)) := fun _ _ hxy ↦
  funext fun i ↦ Option.some.inj (congr_fun hxy i)
/-- Equality criterion for `embedX`. -/
@[simp] theorem embedX_inj {x y : X S} : embedX x = embedX y ↔ x = y := embedX_injective.eq_iff
/-- Updating a coordinate of `embedX x` with `some s` equals embedding the updated point. -/
@[simp] theorem update_embedX_some (x : X S) (i : Fin d) (s : S i) :
    Function.update (embedX x) i (some s) = embedX (Function.update x i s) := by
  funext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- Zero-extension of $h : \mathcal{X} \to \mathbb{R}$ to $\mathcal{X}^\star$. -/
def extZero (h : X S → ℝ) (x : XStar S) : ℝ :=
  if hall : ∀ i, (x i).isSome then h (fun i ↦ (x i).get (hall i)) else 0
/-- Unfolding equation for `extZero`. -/
theorem extZero_def (h : X S → ℝ) : extZero h = fun x ↦
    if hall : ∀ i, (x i).isSome then h (fun i ↦ (x i).get (hall i)) else 0 := by rfl
/-- Evaluating `extZero h` on `embedX x` recovers `h x`. -/
@[simp] theorem extZero_embedX (h : X S → ℝ) (x : X S) : extZero h (embedX x) = h x := by
  simp [extZero_def]
/-- `extZero h` vanishes when any coordinate is `none`. -/
theorem extZero_eq_zero_of_eq_none (h : X S → ℝ) {x : XStar S} {i : Fin d}
    (hi : x i = none) : extZero h x = 0 := by
  have hnot : ¬ ∀ j, (x j).isSome := fun hall ↦ by have hs := hall i; rw [hi] at hs; cases hs
  simp [extZero_def, hnot]
/-- Updating a coordinate to `none` makes `extZero h` vanish. -/
@[simp] theorem extZero_update_none (h : X S → ℝ) (x : XStar S) (i : Fin d) :
    extZero h (Function.update x i none) = 0 := extZero_eq_zero_of_eq_none h (i := i) (by simp)
/-- Zero-extension of the zero function is identically zero. -/
@[simp] theorem extZero_zero (x : XStar S) : extZero (fun _ : X S ↦ (0 : ℝ)) x = 0 := by
  by_cases hall : ∀ i, (x i).isSome <;> simp [extZero_def, hall]

end Domain

/-! ### 1D Axis Shift Operators (`asmp:oss`) -/

section AxisShifts

private lemma eq_of_isMin {S : Type u} [LinearOrder S] {a b : S}
    (ha : IsMin a) (hb : IsMin b) : a = b := le_antisymm (ha.isBot b) (hb.isBot a)
private lemma eq_of_isMax {S : Type u} [LinearOrder S] {a b : S}
    (ha : IsMax a) (hb : IsMax b) : a = b := le_antisymm (hb.isTop a) (ha.isTop b)
private lemma exMin {S : Type u} [Preorder S] {a : S} (h : IsMin a) : ∃ x : S, IsMin x := ⟨a, h⟩
private lemma exMax {S : Type u} [Preorder S] {b : S} (h : IsMax b) : ∃ x : S, IsMax x := ⟨b, h⟩
private lemma noMinOf {S : Type u} [LinearOrder S]
    (h : ¬ ∃ a : S, IsMin a) : NoMinOrder S := ⟨fun a ↦ not_isMin_iff.mp fun ha ↦ h ⟨a, ha⟩⟩
private lemma noMaxOf {S : Type u} [LinearOrder S]
    (h : ¬ ∃ b : S, IsMax b) : NoMaxOrder S := ⟨fun b ↦ not_isMax_iff.mp fun hb ↦ h ⟨b, hb⟩⟩

variable {S : Type u} [LinearOrder S] [LocallyFiniteOrder S]

private lemma llf_succ [SuccOrder S] (s : S) :
    @Order.succ S _ (LinearLocallyFiniteOrder.succOrder S) s = Order.succ s :=
  congrArg (fun i ↦ @Order.succ S _ i s) (Subsingleton.elim _ _)
private lemma llf_pred [PredOrder S] (s : S) :
    @Order.pred S _ (LinearLocallyFiniteOrder.predOrder S) s = Order.pred s :=
  congrArg (fun i ↦ @Order.pred S _ i s) (Subsingleton.elim _ _)

/-- Interior forward shift $s \mapsto s^+$ on `S` across all four boundary regimes. -/
noncomputable def axisPlusX (s : S) : S := by classical
  exact if _ : ∃ b : S, IsMax b then
    if hmin : ∃ a : S, IsMin a then
      if _ : IsMax s then hmin.choose
      else @Order.succ S _ (LinearLocallyFiniteOrder.succOrder S) s
    else @Order.pred S _ (LinearLocallyFiniteOrder.predOrder S) s
  else @Order.succ S _ (LinearLocallyFiniteOrder.succOrder S) s

/-- Unfolding equation for `axisPlusX`. -/
theorem axisPlusX_def (s : S) : axisPlusX s = by classical
    exact if _ : ∃ b : S, IsMax b then
      if hmin : ∃ a : S, IsMin a then
        if _ : IsMax s then hmin.choose
        else @Order.succ S _ (LinearLocallyFiniteOrder.succOrder S) s
      else @Order.pred S _ (LinearLocallyFiniteOrder.predOrder S) s
    else @Order.succ S _ (LinearLocallyFiniteOrder.succOrder S) s := by rfl

/-- Extended forward shift $s \mapsto s^+$ on `Option S` (`none` = $\star$), identifying Case
(iv) with Case (iii) via order reversal. -/
noncomputable def axisPlus : Option S → Option S
  | none => by classical
    exact if hmax : ∃ b : S, IsMax b then
      if _ : ∃ a : S, IsMin a then none else some hmax.choose
    else if hmin : ∃ a : S, IsMin a then some hmin.choose else none
  | some s => some (axisPlusX s)

/-- Unfolding equation for `axisPlus`. -/
theorem axisPlus_def : (axisPlus : Option S → Option S) = fun x ↦ match x with
    | none => by classical
      exact if hmax : ∃ b : S, IsMax b then
        if _ : ∃ a : S, IsMin a then none else some hmax.choose
      else if hmin : ∃ a : S, IsMin a then some hmin.choose else none
    | some s => some (axisPlusX s) := by rfl

/-- On elements of `S`, `axisPlus` always lands in `some (axisPlusX s)`. -/
@[simp] theorem axisPlus_some (s : S) : axisPlus (some s) = some (axisPlusX s) := by rfl

/-- Extended backward shift $s \mapsto s^-$ on `Option S` (`none` = $\star$), identifying Case
(iv) with Case (iii) via order reversal. -/
noncomputable def axisMinus : Option S → Option S
  | none => none
  | some s => by classical
    exact if _ : ∃ a : S, IsMin a then
      if hmax : ∃ b : S, IsMax b then some (if _ : IsMin s then hmax.choose else
        @Order.pred S _ (LinearLocallyFiniteOrder.predOrder S) s)
      else if _ : IsMin s then none else
        some (@Order.pred S _ (LinearLocallyFiniteOrder.predOrder S) s)
    else if _ : ∃ b : S, IsMax b then if _ : IsMax s then none else
      some (@Order.succ S _ (LinearLocallyFiniteOrder.succOrder S) s)
    else some (@Order.pred S _ (LinearLocallyFiniteOrder.predOrder S) s)

/-- Unfolding equation for `axisMinus`. -/
theorem axisMinus_def : (axisMinus : Option S → Option S) = fun x ↦ match x with
    | none => none
    | some s => by classical
      exact if _ : ∃ a : S, IsMin a then
        if hmax : ∃ b : S, IsMax b then some (if _ : IsMin s then hmax.choose else
          @Order.pred S _ (LinearLocallyFiniteOrder.predOrder S) s)
        else if _ : IsMin s then none else
          some (@Order.pred S _ (LinearLocallyFiniteOrder.predOrder S) s)
      else if _ : ∃ b : S, IsMax b then if _ : IsMax s then none else
        some (@Order.succ S _ (LinearLocallyFiniteOrder.succOrder S) s)
      else some (@Order.pred S _ (LinearLocallyFiniteOrder.predOrder S) s) := by rfl

/-- Backward shift sends $\star$ (`none`) to $\star$ (`none`). -/
@[simp] theorem axisMinus_none : axisMinus (none : Option S) = none := by rfl

/-! #### Explicit 4-Case Evaluation Lemmas -/

/-- Case (i): no min and no max; `axisPlus none = none`. -/
theorem axisPlus_none_of_noMin_noMax [NoMinOrder S] [NoMaxOrder S] :
    axisPlus (none : Option S) = none := by simp [axisPlus_def]
/-- Case (i) & (iii): when `NoMaxOrder S`, `axisPlusX s = Order.succ s`. -/
theorem axisPlusX_of_noMax [NoMaxOrder S] [SuccOrder S] (s : S) : axisPlusX s = Order.succ s := by
  simp [axisPlusX_def, llf_succ]
/-- Case (i) & (iii): when `NoMaxOrder S` and `¬ IsMin s`, `axisMinus (some s) = some (pred s)`. -/
theorem axisMinus_some_of_not_isMin_noMax [NoMaxOrder S] [PredOrder S] {s : S}
    (hs : ¬ IsMin s) : axisMinus (some s) = some (Order.pred s) := by
  classical
  by_cases hmin : ∃ a : S, IsMin a <;> simp [axisMinus_def, hmin, hs, llf_pred]

/-- Case (ii): both min and max exist; `axisPlus none = none`. -/
theorem axisPlus_none_of_isMin_isMax {smin smax : S} (hmin : IsMin smin) (hmax : IsMax smax) :
    axisPlus (none : Option S) = none := by simp [axisPlus_def, exMin hmin, exMax hmax]
/-- Case (ii): cyclic forward wrap `smax⁺ = smin`. -/
theorem axisPlusX_of_isMin_isMax_of_isMax {smin smax s : S} (hmin : IsMin smin)
    (hmax : IsMax smax) (hs : IsMax s) : axisPlusX s = smin := by
  simpa [axisPlusX_def, exMin hmin, exMax hmax, hs] using eq_of_isMin (exMin hmin).choose_spec hmin
/-- Case (ii): non-maximal forward step is `Order.succ s`. -/
theorem axisPlusX_of_isMin_isMax_of_not_isMax [SuccOrder S] {smin smax s : S}
    (hmin : IsMin smin) (hmax : IsMax smax) (hs : ¬ IsMax s) : axisPlusX s = Order.succ s := by
  simp [axisPlusX_def, exMin hmin, exMax hmax, hs, llf_succ]
/-- Case (ii): cyclic backward wrap `smin⁻ = smax`. -/
theorem axisMinus_some_of_isMin_isMax_of_isMin {smin smax s : S} (hmin : IsMin smin)
    (hmax : IsMax smax) (hs : IsMin s) : axisMinus (some s) = some smax := by
  simpa [axisMinus_def, exMin hmin, exMax hmax, hs] using eq_of_isMax (exMax hmax).choose_spec hmax
/-- Case (ii): non-minimal backward step is `some (Order.pred s)`. -/
theorem axisMinus_some_of_isMin_isMax_of_not_isMin [PredOrder S] {smin smax s : S}
    (hmin : IsMin smin) (hmax : IsMax smax) (hs : ¬ IsMin s) :
    axisMinus (some s) = some (Order.pred s) := by
  simp [axisMinus_def, exMin hmin, exMax hmax, hs, llf_pred]

/-- Case (iii): min only; `none⁺ = some smin`. -/
theorem axisPlus_none_of_isMin_noMax [NoMaxOrder S] {smin : S} (hmin : IsMin smin) :
    axisPlus (none : Option S) = some smin := by
  simpa [axisPlus_def, exMin hmin] using eq_of_isMin (exMin hmin).choose_spec hmin
/-- Case (iii): min only; `smin⁻ = none`. -/
theorem axisMinus_some_of_isMin_noMax [NoMaxOrder S] {s : S} (hs : IsMin s) :
    axisMinus (some s) = none := by simp [axisMinus_def, exMin hs, hs]

/-- Case (iv): max only (reversed Case (iii)); `none⁺ = some smax`. -/
theorem axisPlus_none_of_noMin_isMax [NoMinOrder S] {smax : S} (hmax : IsMax smax) :
    axisPlus (none : Option S) = some smax := by
  simpa [axisPlus_def, exMax hmax] using eq_of_isMax (exMax hmax).choose_spec hmax
/-- Case (iv): max only; `axisPlusX s = Order.pred s`. -/
theorem axisPlusX_of_noMin_isMax [NoMinOrder S] [PredOrder S] (hmax : ∃ b : S, IsMax b) (s : S) :
    axisPlusX s = Order.pred s := by simp [axisPlusX_def, hmax, llf_pred]
/-- Case (iv): max only; `smax⁻ = none`. -/
theorem axisMinus_some_of_noMin_isMax_of_isMax [NoMinOrder S] {s : S} (hs : IsMax s) :
    axisMinus (some s) = none := by simp [axisMinus_def, exMax hs, hs]
/-- Case (iv): max only; non-maximal backward step is `some (Order.succ s)`. -/
theorem axisMinus_some_of_noMin_isMax_of_not_isMax [NoMinOrder S] [SuccOrder S]
    (hmax : ∃ b : S, IsMax b) {s : S} (hs : ¬ IsMax s) :
    axisMinus (some s) = some (Order.succ s) := by simp [axisMinus_def, hmax, hs, llf_succ]

/-! #### Order-Dual Identification of Case (iv) with Case (iii) & 1D Invertibility -/

/-- Identifying Case (iv) with Case (iii) by reversing the ordering (`Sᵒᵈ`) for `axisPlus`. -/
theorem axisPlus_eq_ofDual_axisPlus_orderDual [NoMinOrder S] (hmax : ∃ b : S, IsMax b)
    (x : Option S) :
    axisPlus x = Option.map OrderDual.ofDual (axisPlus (Option.map OrderDual.toDual x)) := by
  let _ := LinearLocallyFiniteOrder.predOrder S; have : NoMaxOrder Sᵒᵈ := OrderDual.noMaxOrder
  cases x with
  | none =>
    rw [axisPlus_none_of_noMin_isMax hmax.choose_spec, Option.map_none,
      axisPlus_none_of_isMin_noMax (isMin_toDual_iff.mpr hmax.choose_spec), Option.map_some]; rfl
  | some s =>
    rw [Option.map_some, axisPlus_some, axisPlus_some, Option.map_some,
      axisPlusX_of_noMin_isMax hmax s, axisPlusX_of_noMax (OrderDual.toDual s)]
    exact congrArg (fun i ↦ some (OrderDual.ofDual (@Order.succ Sᵒᵈ _ i (OrderDual.toDual s))))
      (Subsingleton.elim (inferInstance : SuccOrder Sᵒᵈ) _)

/-- `(s⁻)⁺ = s` on any locally finite linear order `S`. -/
@[simp] theorem axisPlus_axisMinus_some (s : S) : axisPlus (axisMinus (some s)) = some s := by
  classical
  let _ := LinearLocallyFiniteOrder.succOrder S; let _ := LinearLocallyFiniteOrder.predOrder S
  by_cases hmax : ∃ b : S, IsMax b
  · by_cases hmin : ∃ a : S, IsMin a
    · obtain ⟨smin, hsmin⟩ := hmin; obtain ⟨smax, hsmax⟩ := hmax
      by_cases hs : IsMin s
      · rw [axisMinus_some_of_isMin_isMax_of_isMin hsmin hsmax hs, axisPlus_some,
          axisPlusX_of_isMin_isMax_of_isMax hsmin hsmax hsmax, eq_of_isMin hsmin hs]
      · rw [axisMinus_some_of_isMin_isMax_of_not_isMin hsmin hsmax hs, axisPlus_some,
          axisPlusX_of_isMin_isMax_of_not_isMax hsmin hsmax
            (not_isMax_of_lt (Order.pred_lt_of_not_isMin hs)), Order.succ_pred_of_not_isMin hs]
    · have : NoMinOrder S := noMinOf hmin; obtain ⟨smax, hsmax⟩ := hmax
      by_cases hs : IsMax s
      · rw [axisMinus_some_of_noMin_isMax_of_isMax hs,
          axisPlus_none_of_noMin_isMax hsmax, eq_of_isMax hsmax hs]
      · rw [axisMinus_some_of_noMin_isMax_of_not_isMax ⟨smax, hsmax⟩ hs, axisPlus_some,
          axisPlusX_of_noMin_isMax ⟨smax, hsmax⟩, Order.pred_succ_of_not_isMax hs]
  · have : NoMaxOrder S := noMaxOf hmax
    by_cases hs : IsMin s
    · rw [axisMinus_some_of_isMin_noMax hs, axisPlus_none_of_isMin_noMax hs]
    · rw [axisMinus_some_of_not_isMin_noMax hs, axisPlus_some, axisPlusX_of_noMax,
        Order.succ_pred_of_not_isMin hs]

/-- `(s⁺)⁻ = s` on `S`, expressed in `simp`-normal form via `axisPlusX`. -/
@[simp] theorem axisMinus_some_axisPlusX (s : S) : axisMinus (some (axisPlusX s)) = some s := by
  classical
  let _ := LinearLocallyFiniteOrder.succOrder S; let _ := LinearLocallyFiniteOrder.predOrder S
  by_cases hmax : ∃ b : S, IsMax b
  · by_cases hmin : ∃ a : S, IsMin a
    · obtain ⟨smin, hsmin⟩ := hmin; obtain ⟨smax, hsmax⟩ := hmax
      by_cases hs : IsMax s
      · rw [axisPlusX_of_isMin_isMax_of_isMax hsmin hsmax hs,
          axisMinus_some_of_isMin_isMax_of_isMin hsmin hsmax hsmin, eq_of_isMax hsmax hs]
      · rw [axisPlusX_of_isMin_isMax_of_not_isMax hsmin hsmax hs,
          axisMinus_some_of_isMin_isMax_of_not_isMin hsmin hsmax
            (not_isMin_of_lt (Order.lt_succ_of_not_isMax hs)), Order.pred_succ_of_not_isMax hs]
    · have : NoMinOrder S := noMinOf hmin
      rw [axisPlusX_of_noMin_isMax hmax,
        axisMinus_some_of_noMin_isMax_of_not_isMax hmax (not_isMax_of_lt (Order.pred_lt s)),
        Order.succ_pred_of_not_isMin (not_isMin s)]
  · have : NoMaxOrder S := noMaxOf hmax
    rw [axisPlusX_of_noMax, axisMinus_some_of_not_isMin_noMax (not_isMin_of_lt (Order.lt_succ s)),
      Order.pred_succ_of_not_isMax (not_isMax s)]

/-- `(s⁺)⁻ = s` on `Option S` restricted to `some s`. -/
theorem axisMinus_axisPlus_some (s : S) : axisMinus (axisPlus (some s)) = some s := by simp

/-- `axisMinus` is a left inverse of `axisPlus` on all of `Option S`. -/
@[simp] theorem axisMinus_axisPlus (x : Option S) : axisMinus (axisPlus x) = x := by
  classical
  cases x with
  | some s => simp
  | none =>
    by_cases hmax : ∃ b : S, IsMax b <;> by_cases hmin : ∃ a : S, IsMin a
    · rw [axisPlus_none_of_isMin_isMax hmin.choose_spec hmax.choose_spec, axisMinus_none]
    · have : NoMinOrder S := noMinOf hmin
      rw [axisPlus_none_of_noMin_isMax hmax.choose_spec,
        axisMinus_some_of_noMin_isMax_of_isMax hmax.choose_spec]
    · have : NoMaxOrder S := noMaxOf hmax
      rw [axisPlus_none_of_isMin_noMax hmin.choose_spec,
        axisMinus_some_of_isMin_noMax hmin.choose_spec]
    · have : NoMaxOrder S := noMaxOf hmax; have : NoMinOrder S := noMinOf hmin
      rw [axisPlus_none_of_noMin_noMax, axisMinus_none]

/-- `axisPlus` is injective on `Option S`. -/
theorem axisPlus_injective : Function.Injective (axisPlus (S := S)) := fun _ _ h ↦ by
  simpa using congr_arg axisMinus h
/-- `axisPlusX` is injective on `S`. -/
theorem axisPlusX_injective : Function.Injective (axisPlusX (S := S)) := fun _ _ h ↦
  Option.some.inj (by simpa using congr_arg (fun t ↦ axisMinus (some t)) h)
/-- Characterization of `t = axisPlusX s` in terms of `axisMinus (some t) = some s`. -/
theorem eq_axisPlusX_iff_axisMinus_some_eq {s t : S} :
    t = axisPlusX s ↔ axisMinus (some t) = some s :=
  ⟨fun h ↦ by subst h; simp, fun h ↦ by simpa using congr_arg axisPlus h⟩

/-- Identifying Case (iv) with Case (iii) by reversing the ordering (`Sᵒᵈ`) for `axisMinus`. -/
theorem axisMinus_eq_ofDual_axisMinus_orderDual [NoMinOrder S] (hmax : ∃ b : S, IsMax b)
    (x : Option S) :
    axisMinus x = Option.map OrderDual.ofDual (axisMinus (Option.map OrderDual.toDual x)) := by
  cases x with
  | none => simp
  | some s =>
    apply axisPlus_injective
    have hcomp : Option.map OrderDual.toDual
        (Option.map OrderDual.ofDual (axisMinus (Option.map OrderDual.toDual (some s)))) =
        axisMinus (some (OrderDual.toDual s)) := by simp [Option.map_map, Function.comp_def]
    rw [axisPlus_axisMinus_some, axisPlus_eq_ofDual_axisPlus_orderDual hmax, hcomp,
      axisPlus_axisMinus_some]; rfl

end AxisShifts

/-! ### Coordinatewise Shift Operators & Lemma 1 (`prop:invertible`) -/

section CoordShifts

variable {d : ℕ} {S : Fin d → Type u}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- Interior coordinatewise forward shift $\bm{x} \mapsto \bm{x}^{i+}$ on $\mathcal{X}$. -/
noncomputable def coordPlusX (i : Fin d) (x : X S) : X S := Function.update x i (axisPlusX (x i))
/-- Unfolding equation for `coordPlusX`. -/
theorem coordPlusX_def (i : Fin d) :
    (coordPlusX (S := S) i) = fun x ↦ Function.update x i (axisPlusX (x i)) := by rfl
/-- `i`-th coordinate of `coordPlusX i x`. -/
@[simp] theorem coordPlusX_apply_self (i : Fin d) (x : X S) :
    coordPlusX i x i = axisPlusX (x i) := by simp [coordPlusX_def]
/-- Off-diagonal coordinate of `coordPlusX i x`. -/
@[simp] theorem coordPlusX_apply_of_ne {i j : Fin d} (hji : j ≠ i) (x : X S) :
    coordPlusX i x j = x j := by simp [coordPlusX_def, hji]

/-- Extended coordinatewise forward shift $\bm{x} \mapsto \bm{x}^{i+}$ on $\mathcal{X}^\star$. -/
noncomputable def coordPlus (i : Fin d) (x : XStar S) : XStar S :=
  Function.update x i (axisPlus (x i))
/-- Unfolding equation for `coordPlus`. -/
theorem coordPlus_def (i : Fin d) :
    (coordPlus (S := S) i) = fun x ↦ Function.update x i (axisPlus (x i)) := by rfl
/-- `i`-th coordinate of `coordPlus i x`. -/
@[simp] theorem coordPlus_apply_self (i : Fin d) (x : XStar S) :
    coordPlus i x i = axisPlus (x i) := by simp [coordPlus_def]
/-- Off-diagonal coordinate of `coordPlus i x`. -/
@[simp] theorem coordPlus_apply_of_ne {i j : Fin d} (hji : j ≠ i) (x : XStar S) :
    coordPlus i x j = x j := by simp [coordPlus_def, hji]

/-- Extended coordinatewise backward shift $\bm{x} \mapsto \bm{x}^{i-}$ on $\mathcal{X}^\star$. -/
noncomputable def coordMinus (i : Fin d) (x : XStar S) : XStar S :=
  Function.update x i (axisMinus (x i))
/-- Unfolding equation for `coordMinus`. -/
theorem coordMinus_def (i : Fin d) :
    (coordMinus (S := S) i) = fun x ↦ Function.update x i (axisMinus (x i)) := by rfl
/-- `i`-th coordinate of `coordMinus i x`. -/
@[simp] theorem coordMinus_apply_self (i : Fin d) (x : XStar S) :
    coordMinus i x i = axisMinus (x i) := by simp [coordMinus_def]
/-- Off-diagonal coordinate of `coordMinus i x`. -/
@[simp] theorem coordMinus_apply_of_ne {i j : Fin d} (hji : j ≠ i) (x : XStar S) :
    coordMinus i x j = x j := by simp [coordMinus_def, hji]

/-- Forward coordinate shift on an embedded point agrees with `embedX (coordPlusX i x)`. -/
@[simp] theorem coordPlus_embedX (i : Fin d) (x : X S) :
    coordPlus i (embedX x) = embedX (coordPlusX i x) := by
  funext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
/-- Lemma 1 (`prop:invertible`), part 1: $(\bm{x}^{i-})^{i+} = \bm{x}$. -/
@[simp] theorem coordPlus_coordMinus_embedX (i : Fin d) (x : X S) :
    coordPlus i (coordMinus i (embedX x)) = embedX x := by
  funext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
/-- Lemma 1 (`prop:invertible`), part 2 (in `simp`-normal form). -/
@[simp] theorem coordMinus_embedX_coordPlusX (i : Fin d) (x : X S) :
    coordMinus i (embedX (coordPlusX i x)) = embedX x := by
  funext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
/-- Lemma 1 (`prop:invertible`), part 2: $(\bm{x}^{i+})^{i-} = \bm{x}$. -/
theorem coordMinus_coordPlus_embedX (i : Fin d) (x : X S) :
    coordMinus i (coordPlus i (embedX x)) = embedX x := by simp
/-- `coordPlusX i` is injective on $\mathcal{X}$. -/
theorem coordPlusX_injective (i : Fin d) : Function.Injective (coordPlusX (S := S) i) :=
  fun _ _ hxy ↦ by simpa using congr_arg (fun z ↦ coordMinus i (embedX z)) hxy
/-- Characterization of `y = coordPlusX i x` via `coordMinus i (embedX y) = embedX x`. -/
theorem eq_coordPlusX_iff_coordMinus_embedX_eq {i : Fin d} {x y : X S} :
    y = coordPlusX i x ↔ coordMinus i (embedX y) = embedX x :=
  ⟨fun h ↦ by subst h; simp, fun h ↦ by simpa using congr_arg (coordPlus i) h⟩
/-- `extZero h (coordPlus i (embedX x))` simplifies directly to `h (coordPlusX i x)`. -/
theorem extZero_coordPlus_embedX (h : X S → ℝ) (i : Fin d) (x : X S) :
    extZero h (coordPlus i (embedX x)) = h (coordPlusX i x) := by simp

end CoordShifts

/-! ### Discrete Difference and Divergence Operators (`def: diffop`) -/

section DiffOperators

variable {d : ℕ} {S : Fin d → Type u}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- Forward difference operator $(\nabla^+ h)(\bm{x})_i = h(\bm{x}^{i+}) - h(\bm{x})$. -/
noncomputable def fwdDiff (h : X S → ℝ) (x : X S) (i : Fin d) : ℝ :=
  extZero h (coordPlus i (embedX x)) - h x
/-- Unfolding equation for `fwdDiff`. -/
theorem fwdDiff_def (h : X S → ℝ) :
    fwdDiff h = fun x i ↦ extZero h (coordPlus i (embedX x)) - h x := by rfl
/-- Evaluation formula for `fwdDiff` using `coordPlusX`. -/
@[simp] theorem fwdDiff_apply (h : X S → ℝ) (x : X S) (i : Fin d) :
    fwdDiff h x i = h (coordPlusX i x) - h x := by simp [fwdDiff_def]

/-- Backward difference operator $(\nabla^- h)(\bm{x})_i = h(\bm{x}) - h(\bm{x}^{i-})$. -/
noncomputable def bwdDiff (h : X S → ℝ) (x : X S) (i : Fin d) : ℝ :=
  h x - extZero h (coordMinus i (embedX x))
/-- Unfolding equation for `bwdDiff`. -/
theorem bwdDiff_def (h : X S → ℝ) :
    bwdDiff h = fun x i ↦ h x - extZero h (coordMinus i (embedX x)) := by rfl
/-- Evaluation formula for `bwdDiff`. -/
@[simp] theorem bwdDiff_apply (h : X S → ℝ) (x : X S) (i : Fin d) :
    bwdDiff h x i = h x - extZero h (coordMinus i (embedX x)) := by rfl

/-- Forward divergence $(\nabla^+ \cdot h)(\bm{x}) = \sum_i (h_i(\bm{x}^{i+}) - h_i(\bm{x}))$. -/
noncomputable def fwdDiv (h : X S → Fin d → ℝ) (x : X S) : ℝ :=
  ∑ i : Fin d, (extZero (fun y ↦ h y i) (coordPlus i (embedX x)) - h x i)
/-- Unfolding equation for `fwdDiv`. -/
theorem fwdDiv_def (h : X S → Fin d → ℝ) : fwdDiv h = fun x ↦
    ∑ i : Fin d, (extZero (fun y ↦ h y i) (coordPlus i (embedX x)) - h x i) := by rfl
/-- Evaluation formula for `fwdDiv` using `coordPlusX`. -/
@[simp] theorem fwdDiv_apply (h : X S → Fin d → ℝ) (x : X S) :
    fwdDiv h x = ∑ i : Fin d, (h (coordPlusX i x) i - h x i) := by simp [fwdDiv_def]
/-- `fwdDiv h x` as the sum of coordinatewise forward differences. -/
theorem fwdDiv_eq_sum_fwdDiff (h : X S → Fin d → ℝ) (x : X S) :
    fwdDiv h x = ∑ i : Fin d, fwdDiff (fun y ↦ h y i) x i := by simp [fwdDiv_apply]

/-- Backward divergence $(\nabla^- \cdot h)(\bm{x}) = \sum_i (h_i(\bm{x}) - h_i(\bm{x}^{i-}))$. -/
noncomputable def bwdDiv (h : X S → Fin d → ℝ) (x : X S) : ℝ :=
  ∑ i : Fin d, (h x i - extZero (fun y ↦ h y i) (coordMinus i (embedX x)))
/-- Unfolding equation for `bwdDiv`. -/
theorem bwdDiv_def (h : X S → Fin d → ℝ) : bwdDiv h = fun x ↦
    ∑ i : Fin d, (h x i - extZero (fun y ↦ h y i) (coordMinus i (embedX x))) := by rfl
/-- Evaluation formula for `bwdDiv`. -/
@[simp] theorem bwdDiv_apply (h : X S → Fin d → ℝ) (x : X S) : bwdDiv h x =
    ∑ i : Fin d, (h x i - extZero (fun y ↦ h y i) (coordMinus i (embedX x))) := by rfl
/-- `bwdDiv h x` as the sum of coordinatewise backward differences. -/
theorem bwdDiv_eq_sum_bwdDiff (h : X S → Fin d → ℝ) (x : X S) :
    bwdDiv h x = ∑ i : Fin d, bwdDiff (fun y ↦ h y i) x i := by rfl

end DiffOperators

/-! ### Lemma 2 (`prop:sumbypart`): Summation by Parts on $\mathcal{X}$ -/

section SumByParts

variable {d : ℕ} {S : Fin d → Type u}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

private lemma summand_comp_coordPlusX (f g : X S → ℝ) (i : Fin d) (y : X S) :
    f (coordPlusX i y) * extZero g (coordMinus i (embedX (coordPlusX i y))) =
      f (coordPlusX i y) * g y := by simp

private lemma summand_eq_zero_of_not_mem_range (f g : X S → ℝ) (i : Fin d) {x : X S}
    (hx : x ∉ Set.range (coordPlusX (S := S) i)) :
    f x * extZero g (coordMinus i (embedX x)) = 0 := by
  cases h : axisMinus (some (x i)) with
  | none => rw [extZero_eq_zero_of_eq_none g (i := i) (by simp [h]), mul_zero]
  | some u =>
    exfalso; apply hx; refine ⟨Function.update x i u, ?_⟩
    rw [eq_comm, eq_coordPlusX_iff_coordMinus_embedX_eq]
    funext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- Lemma 2 (`prop:sumbypart`), absolute summability of the shifted series. -/
theorem summable_abs_coordPlusX_mul (f g : X S → ℝ) (i : Fin d)
    (hf : Summable (fun x : X S ↦ |f x * extZero g (coordMinus i (embedX x))|)) :
    Summable (fun x : X S ↦ |f (coordPlusX i x) * g x|) := by
  have hcomp : (fun y : X S ↦ |f (coordPlusX i y) * g y|) =
      (fun x : X S ↦ |f x * extZero g (coordMinus i (embedX x))|) ∘ coordPlusX i := by
    ext y; simp only [Function.comp_apply, summand_comp_coordPlusX]
  rw [hcomp]; refine (coordPlusX_injective i).summable_iff (fun x hx ↦ ?_) |>.mpr hf
  rw [summand_eq_zero_of_not_mem_range f g i hx, abs_zero]
/-- Summability of the unshifted summation-by-parts series. -/
theorem summable_mul_extZero_coordMinus (f g : X S → ℝ) (i : Fin d)
    (hf : Summable (fun x : X S ↦ |f x * extZero g (coordMinus i (embedX x))|)) :
    Summable (fun x : X S ↦ f x * extZero g (coordMinus i (embedX x))) :=
  Summable.of_norm (by simpa only [Real.norm_eq_abs] using hf)
/-- Summability of the forward-shifted summation-by-parts series. -/
theorem summable_coordPlusX_mul (f g : X S → ℝ) (i : Fin d)
    (hf : Summable (fun x : X S ↦ |f x * extZero g (coordMinus i (embedX x))|)) :
    Summable (fun x : X S ↦ f (coordPlusX i x) * g x) :=
  Summable.of_norm (by simpa only [Real.norm_eq_abs] using summable_abs_coordPlusX_mul f g i hf)

/-- Lemma 2 (`prop:sumbypart`): $\sum_{\bm{x}} f(\bm{x}) g(\bm{x}^{i-}) =
\sum_{\bm{x}} f(\bm{x}^{i+}) g(\bm{x})$ as `tsum`s over `X S`. -/
theorem tsum_mul_extZero_coordMinus (f g : X S → ℝ) (i : Fin d) :
    (∑' x : X S, f x * extZero g (coordMinus i (embedX x))) =
      ∑' x : X S, f (coordPlusX i x) * g x := by
  have hsupp : Function.support (fun x : X S ↦ f x * extZero g (coordMinus i (embedX x))) ⊆
      Set.range (coordPlusX (S := S) i) := fun x hx ↦ by
    by_contra hnot; exact hx (summand_eq_zero_of_not_mem_range f g i hnot)
  rw [← (coordPlusX_injective (S := S) i).tsum_eq hsupp]; simp only [summand_comp_coordPlusX]

/-- Lemma 2 (`prop:sumbypart`) in `HasSum` form under absolute summability. -/
theorem hasSum_coordPlusX_mul (f g : X S → ℝ) (i : Fin d)
    (hf : Summable (fun x : X S ↦ |f x * extZero g (coordMinus i (embedX x))|)) :
    HasSum (fun x : X S ↦ f (coordPlusX i x) * g x)
      (∑' x : X S, f x * extZero g (coordMinus i (embedX x))) := by
  rw [tsum_mul_extZero_coordMinus]; exact (summable_coordPlusX_mul f g i hf).hasSum

end SumByParts

/-! ### Invariance Under Order-Preserving Transformations (`main_text.tex:238-241`) -/

section OrderInvariance

section OneDim

private lemma noMinMap {S : Type u} {S' : Type v} [Preorder S] [Preorder S']
    (e : S ≃o S') (h : ¬ ∃ a : S, IsMin a) : NoMinOrder S' :=
  ⟨fun a' ↦ not_isMin_iff.mp fun ha' ↦ h ⟨e.symm a', e.symm.isMin_apply.mpr ha'⟩⟩
private lemma noMaxMap {S : Type u} {S' : Type v} [Preorder S] [Preorder S']
    (e : S ≃o S') (h : ¬ ∃ b : S, IsMax b) : NoMaxOrder S' :=
  ⟨fun b' ↦ not_isMax_iff.mp fun hb' ↦ h ⟨e.symm b', e.symm.isMax_apply.mpr hb'⟩⟩

variable {S : Type u} {S' : Type v}
variable [LinearOrder S] [LocallyFiniteOrder S] [LinearOrder S'] [LocallyFiniteOrder S']

/-- `axisPlusX` commutes with any order isomorphism `e : S ≃o S'`. -/
theorem axisPlusX_orderIso (e : S ≃o S') (s : S) : axisPlusX (e s) = e (axisPlusX s) := by
  classical
  let _ := LinearLocallyFiniteOrder.succOrder S; let _ := LinearLocallyFiniteOrder.succOrder S'
  let _ := LinearLocallyFiniteOrder.predOrder S; let _ := LinearLocallyFiniteOrder.predOrder S'
  by_cases hmax : ∃ b : S, IsMax b
  · by_cases hmin : ∃ a : S, IsMin a
    · obtain ⟨smin, hsmin⟩ := hmin; obtain ⟨smax, hsmax⟩ := hmax
      by_cases hs : IsMax s
      · rw [axisPlusX_of_isMin_isMax_of_isMax (e.isMin_apply.mpr hsmin)
          (e.isMax_apply.mpr hsmax) (e.isMax_apply.mpr hs),
          axisPlusX_of_isMin_isMax_of_isMax hsmin hsmax hs]
      · have hs' : ¬ IsMax (e s) := by simpa [e.isMax_apply] using hs
        rw [axisPlusX_of_isMin_isMax_of_not_isMax (e.isMin_apply.mpr hsmin)
          (e.isMax_apply.mpr hsmax) hs', axisPlusX_of_isMin_isMax_of_not_isMax hsmin hsmax hs,
          e.map_succ s]
    · have : NoMinOrder S := noMinOf hmin; have : NoMinOrder S' := noMinMap e hmin
      have hmax' : ∃ b' : S', IsMax b' := ⟨e hmax.choose, e.isMax_apply.mpr hmax.choose_spec⟩
      rw [axisPlusX_of_noMin_isMax hmax', axisPlusX_of_noMin_isMax hmax, e.map_pred s]
  · have : NoMaxOrder S := noMaxOf hmax; have : NoMaxOrder S' := noMaxMap e hmax
    rw [axisPlusX_of_noMax, axisPlusX_of_noMax, e.map_succ s]

/-- `axisPlus` commutes with `Option.map e` for any order isomorphism `e : S ≃o S'`. -/
theorem axisPlus_orderIso (e : S ≃o S') (x : Option S) :
    axisPlus (Option.map e x) = Option.map e (axisPlus x) := by
  classical
  cases x with
  | some s => simp [axisPlusX_orderIso]
  | none =>
    simp only [Option.map_none]
    by_cases hmin : ∃ a : S, IsMin a <;> by_cases hmax : ∃ b : S, IsMax b
    · rw [axisPlus_none_of_isMin_isMax hmin.choose_spec hmax.choose_spec,
        axisPlus_none_of_isMin_isMax (e.isMin_apply.mpr hmin.choose_spec)
          (e.isMax_apply.mpr hmax.choose_spec)]; rfl
    · have : NoMaxOrder S := noMaxOf hmax; have : NoMaxOrder S' := noMaxMap e hmax
      rw [axisPlus_none_of_isMin_noMax hmin.choose_spec,
        axisPlus_none_of_isMin_noMax (e.isMin_apply.mpr hmin.choose_spec), Option.map_some]
    · have : NoMinOrder S := noMinOf hmin; have : NoMinOrder S' := noMinMap e hmin
      rw [axisPlus_none_of_noMin_isMax hmax.choose_spec,
        axisPlus_none_of_noMin_isMax (e.isMax_apply.mpr hmax.choose_spec), Option.map_some]
    · have : NoMinOrder S := noMinOf hmin; have : NoMaxOrder S := noMaxOf hmax
      have : NoMinOrder S' := noMinMap e hmin; have : NoMaxOrder S' := noMaxMap e hmax
      rw [axisPlus_none_of_noMin_noMax, axisPlus_none_of_noMin_noMax, Option.map_none]

/-- `axisMinus` commutes with `Option.map e` for any order isomorphism `e : S ≃o S'`. -/
theorem axisMinus_orderIso (e : S ≃o S') (x : Option S) :
    axisMinus (Option.map e x) = Option.map e (axisMinus x) := by
  cases x with
  | none => simp
  | some s =>
    apply axisPlus_injective
    rw [Option.map_some, axisPlus_axisMinus_some, axisPlus_orderIso,
      axisPlus_axisMinus_some, Option.map_some]

end OneDim

section MultiDim

/-- `extZero` commutes with reindexing by coordinatewise order isomorphisms. -/
theorem extZero_comp_orderIso {d : ℕ} {S : Fin d → Type u} {S' : Fin d → Type v}
    [∀ i, LE (S i)] [∀ i, LE (S' i)] (e : ∀ i, S i ≃o S' i) (h : X S' → ℝ) (x : XStar S) :
    extZero (fun y ↦ h (fun j ↦ e j (y j))) x =
      extZero h (fun j ↦ Option.map (e j) (x j)) := by
  by_cases hall : ∀ i, (x i).isSome <;> simp [extZero_def, hall, Option.get_map]

variable {d : ℕ} {S : Fin d → Type u} {S' : Fin d → Type v}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]
variable [∀ i, LinearOrder (S' i)] [∀ i, LocallyFiniteOrder (S' i)]

/-- `coordPlusX` commutes with coordinatewise order isomorphisms. -/
theorem coordPlusX_orderIso (e : ∀ i, S i ≃o S' i) (i : Fin d) (x : X S) :
    coordPlusX i (fun j ↦ e j (x j)) = fun j ↦ e j (coordPlusX i x j) := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [axisPlusX_orderIso, *]
/-- `coordPlus` commutes with coordinatewise `Option.map (e j)`. -/
theorem coordPlus_orderIso (e : ∀ i, S i ≃o S' i) (i : Fin d) (x : XStar S) :
    coordPlus i (fun j ↦ Option.map (e j) (x j)) =
      fun j ↦ Option.map (e j) (coordPlus i x j) := by
  funext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [axisPlus_orderIso, *]
/-- `coordMinus` commutes with coordinatewise `Option.map (e j)`. -/
theorem coordMinus_orderIso (e : ∀ i, S i ≃o S' i) (i : Fin d) (x : XStar S) :
    coordMinus i (fun j ↦ Option.map (e j) (x j)) =
      fun j ↦ Option.map (e j) (coordMinus i x j) := by
  funext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [axisMinus_orderIso, *]

/-- Forward differences are invariant under coordinatewise order-preserving transformations. -/
theorem fwdDiff_comp_orderIso (e : ∀ i, S i ≃o S' i) (h : X S' → ℝ) (x : X S) (i : Fin d) :
    fwdDiff (fun y ↦ h (fun j ↦ e j (y j))) x i = fwdDiff h (fun j ↦ e j (x j)) i := by
  simp [coordPlusX_orderIso]
/-- Backward differences are invariant under coordinatewise order-preserving transformations. -/
theorem bwdDiff_comp_orderIso (e : ∀ i, S i ≃o S' i) (h : X S' → ℝ) (x : X S) (i : Fin d) :
    bwdDiff (fun y ↦ h (fun j ↦ e j (y j))) x i = bwdDiff h (fun j ↦ e j (x j)) i := by
  simp only [bwdDiff_apply, extZero_comp_orderIso]; rw [← coordMinus_orderIso]; rfl
/-- Forward divergence is invariant under coordinatewise order-preserving transformations. -/
theorem fwdDiv_comp_orderIso (e : ∀ i, S i ≃o S' i) (h : X S' → Fin d → ℝ) (x : X S) :
    fwdDiv (fun y ↦ h (fun j ↦ e j (y j))) x = fwdDiv h (fun j ↦ e j (x j)) := by
  simp only [fwdDiv_eq_sum_fwdDiff]
  exact Finset.sum_congr rfl fun i _ ↦ fwdDiff_comp_orderIso e (fun y ↦ h y i) x i
/-- Backward divergence is invariant under coordinatewise order-preserving transformations. -/
theorem bwdDiv_comp_orderIso (e : ∀ i, S i ≃o S' i) (h : X S' → Fin d → ℝ) (x : X S) :
    bwdDiv (fun y ↦ h (fun j ↦ e j (y j))) x = bwdDiv h (fun j ↦ e j (x j)) := by
  simp only [bwdDiv_eq_sum_bwdDiff]
  exact Finset.sum_congr rfl fun i _ ↦ bwdDiff_comp_orderIso e (fun y ↦ h y i) x i

end MultiDim

end OrderInvariance

end Papers.arxiv_2206_08420
