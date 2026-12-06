module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Mandelshtam, "On fractal patterns in
   Ulam words", arXiv:2211.14229, https://arxiv.org/abs/2211.14229v2, DOI:
   https://doi.org/10.1016/j.aam.2025.102954. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14229.TensorStructure
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.NumberTheory.Padics.RingHoms

import PaperLib.Data.Nat.Popcount
import Mathlib.Tactic

/-!
# The `2`-adic Fractal Limit Map `\tilde{U}`

Formalization of the fourth-quadrant labeling space `QLabeling`, its agreement-radius ultrametric
`qDist`, the `2`-adic limit labeling map `tildeU : ℤ_[2] → QLabeling (Fin 3)`,
the well-definedness and continuity theorem, and the explicit Sierpinski gasket
formula for `tildeU (-1)` from `arXiv:2211.14229`
(`namespace Papers.arxiv_2211_14229`).

## Main declarations

* **Quadrant labelings & ultrametric**: `Q`, `QLabeling`, `QLabeling.const`,
  `AgreeUpTo`, `agreeRadius`, `qDist`, `instMetricSpaceQLabeling`,
  `instIsUltrametricDistQLabeling`, `qDist_le_inv_of_agreeUpTo`.
* **Finite & `2`-adic fractal labelings**: `tildeUNat`, `tildeUNat_apply_neg`,
  `tildeUNat_eq_culam_of_modEq`, `exists_le_appr_of_not_mem_range_natCast`, `tildeU`.
* **Left-extension stabilization & main theorem**:
  `adding_to_left_tildeUNat_step`, `tildeUNat_add_two_pow_mul`, `tildeU_eq_tildeUNat_of_appr`,
  `tildeU_eq_tildeUNat_of_appr_of_lt`, `tildeU_eq_tildeUNat_of_norm_sub_le`, `tildeU_natCast`,
  `continuousAt_tildeU`.
* **Sierpinski gasket & witnesses**: `neg_one_not_mem_range_natCast`, `appr_neg_one`,
  `tildeU_neg_one_apply`, `qDist_const_zero_one_eq_one`, `continuousAt_tildeU_neg_one`,
  `tildeU_neg_one_samples`.

## Source correspondence

* `preliminary-information.tex`: `\label{metric}` (`Q`, `QLabeling`,
  `AgreeUpTo`, `agreeRadius`, `qDist`, `instMetricSpaceQLabeling`).
* `introduction.tex`: `\tilde{U}` construction,
  Sierpinski gasket remark for `\tilde{U}(-1)`.
* `main-thm.tex`: `\label{fractal}` proof (`adding-to-left`
  four-case stabilization, well-definedness, and continuity on `ℤ_[2] \ ℕ`).

## Formalization notes

* In `preliminary-information.tex:55-57`, the
  distance between two labelings `L₁, L₂ : Q → T` is written `1 / d` where `d` is the largest
  integer such that `L₁(m, n) = L₂(m, n)` for all `m, |n| ≤ d`. Because every `(m, n) ∈ Q` has
  `|n| ≥ 1`, any two labelings that differ at `(0, -1)` satisfy the condition vacuously for `d = 0`
  and fail for `d = 1`, giving `d = 0` and undefined `1 / 0` (see
  `agreeRadius_const_zero_one_eq_zero` and `qDist_const_zero_one_eq_one`). We define
  `qDist L₁ L₂ = (max (agreeRadius L₁ L₂) 1 : ℝ)⁻¹` for `L₁ ≠ L₂`, which agrees with `1 / d` for
  all `d ≥ 1` and assigns distance `1` when `d = 0`.
-/

public section

namespace Papers.arxiv_2211_14229

/-! ### Quadrant domain, labeling wrapper, and agreement ultrametric -/

/-- Fourth-quadrant lattice `Q = ℕ × {z : ℤ // z ≤ -1}`. -/
abbrev Q := ℕ × {z : ℤ // z ≤ -1}

/-- Nominal wrapper for labelings `Q → T` in a target alphabet `T`. -/
@[ext]
structure QLabeling (T : Type*) where
  /-- Underlying labeling function on the fourth quadrant `Q`. -/
  toFun : Q → T

/-- Function coercion from `QLabeling T` to `Q → T`. -/
instance instCoeFunQLabeling {T : Type*} : CoeFun (QLabeling T) (fun _ ↦ Q → T) :=
  ⟨QLabeling.toFun⟩

namespace QLabeling

/-- Definitional expansion of `toFun` on `QLabeling.mk`. -/
theorem toFun_mk {T : Type*} (f : Q → T) : (QLabeling.mk f).toFun = f := by rfl

/-- Pointwise evaluation of `QLabeling.mk`. -/
@[simp]
theorem apply_eq {T : Type*} (f : Q → T) (q : Q) : QLabeling.mk f q = f q := by rfl

/-- Constant labeling taking value `t : T` everywhere on `Q`. -/
def const {T : Type*} (t : T) : QLabeling T := ⟨fun _ ↦ t⟩

/-- Definitional expansion of `QLabeling.const`. -/
theorem const_def {T : Type*} (t : T) : const t = ⟨fun _ ↦ t⟩ := by rfl

/-- Pointwise evaluation of `QLabeling.const`. -/
@[simp]
theorem const_apply {T : Type*} (t : T) (q : Q) : const t q = t := by rfl

end QLabeling

/-- Two labelings `L₁, L₂ : QLabeling T` agree up to bound `d : ℕ` if `L₁ (m, n) = L₂ (m, n)`
for all `(m, n) ∈ Q` with `m ≤ d` and `|n| ≤ d`. -/
def AgreeUpTo {T : Type*} (L₁ L₂ : QLabeling T) (d : ℕ) : Prop :=
  ∀ (m : ℕ) (n : {z : ℤ // z ≤ -1}), m ≤ d → n.val.natAbs ≤ d → L₁ (m, n) = L₂ (m, n)

/-- Definitional expansion of `AgreeUpTo`. -/
theorem agreeUpTo_def {T : Type*} (L₁ L₂ : QLabeling T) (d : ℕ) :
    AgreeUpTo L₁ L₂ d =
      (∀ (m : ℕ) (n : {z : ℤ // z ≤ -1}), m ≤ d → n.val.natAbs ≤ d → L₁ (m, n) = L₂ (m, n)) := by
  rfl

/-- Logical equivalence characterizing `AgreeUpTo`. -/
@[simp]
theorem agreeUpTo_iff {T : Type*} {L₁ L₂ : QLabeling T} {d : ℕ} :
    AgreeUpTo L₁ L₂ d ↔
      ∀ (m : ℕ) (n : {z : ℤ // z ≤ -1}), m ≤ d → n.val.natAbs ≤ d → L₁ (m, n) = L₂ (m, n) :=
  Iff.rfl

/-- Every labeling agrees with itself up to any bound `d`. -/
theorem agreeUpTo_self {T : Type*} (L : QLabeling T) (d : ℕ) : AgreeUpTo L L d :=
  fun _ _ _ _ ↦ rfl

/-- Symmetry of `AgreeUpTo`. -/
theorem agreeUpTo_comm {T : Type*} {L₁ L₂ : QLabeling T} {d : ℕ} :
    AgreeUpTo L₁ L₂ d ↔ AgreeUpTo L₂ L₁ d :=
  ⟨fun h m n hm hn ↦ (h m n hm hn).symm, fun h m n hm hn ↦ (h m n hm hn).symm⟩

/-- Antitonicity of `AgreeUpTo` in the bound `d`. -/
theorem agreeUpTo_anti {T : Type*} {L₁ L₂ : QLabeling T} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : AgreeUpTo L₁ L₂ d₂) : AgreeUpTo L₁ L₂ d₁ :=
  fun m n hm hn ↦ h m n (hm.trans hd) (hn.trans hd)

/-- Transitivity of `AgreeUpTo`. -/
theorem agreeUpTo_trans {T : Type*} {L₁ L₂ L₃ : QLabeling T} {d : ℕ}
    (h12 : AgreeUpTo L₁ L₂ d) (h23 : AgreeUpTo L₂ L₃ d) : AgreeUpTo L₁ L₃ d :=
  fun m n hm hn ↦ (h12 m n hm hn).trans (h23 m n hm hn)

/-- Any two labelings satisfy `AgreeUpTo L₁ L₂ 0` vacuously because `|n| ≥ 1` on `Q`. -/
theorem agreeUpTo_zero {T : Type*} (L₁ L₂ : QLabeling T) : AgreeUpTo L₁ L₂ 0 := by
  intro _ ⟨n, hn⟩ _ hna
  have hn0 : n = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hna)
  omega

/-- Two labelings that agree up to every finite bound `d` are equal. -/
theorem eq_of_forall_agreeUpTo {T : Type*} {L₁ L₂ : QLabeling T}
    (h : ∀ d : ℕ, AgreeUpTo L₁ L₂ d) : L₁ = L₂ := by
  ext ⟨m, n⟩
  exact h (max m n.val.natAbs) m n (le_max_left _ _) (le_max_right _ _)

/-- Distinct labelings fail `AgreeUpTo` at some finite bound `k`. -/
theorem exists_not_agreeUpTo_of_ne {T : Type*} {L₁ L₂ : QLabeling T} (h : L₁ ≠ L₂) :
    ∃ k : ℕ, ¬ AgreeUpTo L₁ L₂ k := by
  by_contra hall
  push Not at hall
  exact h (eq_of_forall_agreeUpTo hall)

/-- Agreement radius `agreeRadius L₁ L₂`: `0` when `L₁ = L₂`, and otherwise the largest `d : ℕ`
such that `AgreeUpTo L₁ L₂ d`. -/
noncomputable def agreeRadius {T : Type*} (L₁ L₂ : QLabeling T) : ℕ :=
  @dite ℕ (L₁ = L₂) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun h ↦ @Nat.find (fun k ↦ ¬ AgreeUpTo L₁ L₂ k)
      (fun _ ↦ Classical.propDecidable _) (exists_not_agreeUpTo_of_ne h) - 1)

/-- Any two labelings agree up to `agreeRadius L₁ L₂`. -/
theorem agreeUpTo_agreeRadius {T : Type*} (L₁ L₂ : QLabeling T) :
    AgreeUpTo L₁ L₂ (agreeRadius L₁ L₂) := by
  by_cases h : L₁ = L₂
  · subst h; exact agreeUpTo_self L₁ _
  · rw [agreeRadius, dite_eq_right h]
    classical
    cases hk : @Nat.find (fun k ↦ ¬ AgreeUpTo L₁ L₂ k)
        (fun _ ↦ Classical.propDecidable _) (exists_not_agreeUpTo_of_ne h) with
    | zero =>
      have hk_spec := @Nat.find_spec (fun k ↦ ¬ AgreeUpTo L₁ L₂ k)
        (fun _ ↦ Classical.propDecidable _) (exists_not_agreeUpTo_of_ne h)
      rw [hk] at hk_spec
      exact absurd (agreeUpTo_zero L₁ L₂) hk_spec
    | succ k =>
      change AgreeUpTo L₁ L₂ k
      exact not_not.mp (@Nat.find_min (fun k ↦ ¬ AgreeUpTo L₁ L₂ k)
        (fun _ ↦ Classical.propDecidable _) (exists_not_agreeUpTo_of_ne h)
        k (by rw [hk]; exact Nat.lt_succ_self k))

/-- For distinct labelings `L₁ ≠ L₂`, agreement fails at `agreeRadius L₁ L₂ + 1`. -/
theorem not_agreeUpTo_agreeRadius_succ {T : Type*} {L₁ L₂ : QLabeling T} (h : L₁ ≠ L₂) :
    ¬ AgreeUpTo L₁ L₂ (agreeRadius L₁ L₂ + 1) := by
  rw [agreeRadius, dite_eq_right h]
  classical
  cases hk : @Nat.find (fun k ↦ ¬ AgreeUpTo L₁ L₂ k)
      (fun _ ↦ Classical.propDecidable _) (exists_not_agreeUpTo_of_ne h) with
  | zero =>
    have hk_spec := @Nat.find_spec (fun k ↦ ¬ AgreeUpTo L₁ L₂ k)
      (fun _ ↦ Classical.propDecidable _) (exists_not_agreeUpTo_of_ne h)
    rw [hk] at hk_spec
    exact absurd (agreeUpTo_zero L₁ L₂) hk_spec
  | succ k =>
    have hk_spec := @Nat.find_spec (fun k ↦ ¬ AgreeUpTo L₁ L₂ k)
      (fun _ ↦ Classical.propDecidable _) (exists_not_agreeUpTo_of_ne h)
    rwa [hk] at hk_spec

/-- For distinct labelings `L₁ ≠ L₂`, any agreement bound `d` satisfies `d ≤ agreeRadius L₁ L₂`. -/
theorem le_agreeRadius_of_agreeUpTo {T : Type*} {L₁ L₂ : QLabeling T} (h : L₁ ≠ L₂)
    {d : ℕ} (hd : AgreeUpTo L₁ L₂ d) : d ≤ agreeRadius L₁ L₂ := by
  by_contra hlt
  exact not_agreeUpTo_agreeRadius_succ h (agreeUpTo_anti (by omega) hd)

/-- Symmetry of `agreeRadius`. -/
theorem agreeRadius_comm {T : Type*} (L₁ L₂ : QLabeling T) :
    agreeRadius L₁ L₂ = agreeRadius L₂ L₁ := by
  by_cases h : L₁ = L₂
  · subst h; rfl
  · exact le_antisymm
      (le_agreeRadius_of_agreeUpTo (Ne.symm h) (agreeUpTo_comm.mp (agreeUpTo_agreeRadius L₁ L₂)))
      (le_agreeRadius_of_agreeUpTo h (agreeUpTo_comm.mp (agreeUpTo_agreeRadius L₂ L₁)))

/-- Edge-case witness for `\label{metric}`: `QLabeling.const 0` and `QLabeling.const 1` in `Fin 3`
have `agreeRadius = 0`. -/
theorem agreeRadius_const_zero_one_eq_zero :
    agreeRadius (QLabeling.const (0 : Fin 3)) (QLabeling.const 1) = 0 := by
  have hnot1 : ¬ AgreeUpTo (QLabeling.const (0 : Fin 3)) (QLabeling.const 1) 1 := by
    intro h
    have hv := h 0 ⟨-1, by decide⟩ (by decide) (by decide)
    simp at hv
  by_contra hpos
  exact hnot1 (agreeUpTo_anti (by omega)
    (agreeUpTo_agreeRadius (QLabeling.const (0 : Fin 3)) (QLabeling.const 1)))

/-- Repaired agreement-radius ultrametric on `QLabeling T`: `0` if `L₁ = L₂`, and
`(max (agreeRadius L₁ L₂) 1 : ℝ)⁻¹` otherwise (avoiding division by `0` when `agreeRadius = 0`). -/
noncomputable def qDist {T : Type*} (L₁ L₂ : QLabeling T) : ℝ :=
  @ite ℝ (L₁ = L₂) (Classical.propDecidable _) 0 (max (agreeRadius L₁ L₂) 1 : ℝ)⁻¹

/-- Definitional expansion of `qDist`. -/
theorem qDist_def {T : Type*} (L₁ L₂ : QLabeling T) :
    qDist L₁ L₂ =
      @ite ℝ (L₁ = L₂) (Classical.propDecidable _) 0 (max (agreeRadius L₁ L₂) 1 : ℝ)⁻¹ := by
  rfl

/-- Self-distance vanishes under `qDist`. -/
@[simp]
theorem qDist_self {T : Type*} (L : QLabeling T) : qDist L L = 0 := by
  rw [qDist_def, ite_eq_left rfl]

/-- Nonnegativity of `qDist`. -/
theorem qDist_nonneg {T : Type*} (L₁ L₂ : QLabeling T) : 0 ≤ qDist L₁ L₂ := by
  rw [qDist_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Symmetry of `qDist`. -/
theorem qDist_comm {T : Type*} (L₁ L₂ : QLabeling T) : qDist L₁ L₂ = qDist L₂ L₁ := by
  by_cases h : L₁ = L₂
  · subst h; rfl
  · rw [qDist_def, qDist_def, ite_eq_right h, ite_eq_right (Ne.symm h), agreeRadius_comm]

/-- Ultrametric inequality for `qDist`: `qDist L₁ L₃ ≤ max (qDist L₁ L₂) (qDist L₂ L₃)`. -/
theorem qDist_le_max {T : Type*} (L₁ L₂ L₃ : QLabeling T) :
    qDist L₁ L₃ ≤ max (qDist L₁ L₂) (qDist L₂ L₃) := by
  by_cases h13 : L₁ = L₃
  · subst h13
    rw [qDist_self]
    exact le_max_of_le_left (qDist_nonneg L₁ L₂)
  by_cases h12 : L₁ = L₂
  · subst h12
    rw [qDist_self]
    exact le_max_right _ _
  by_cases h23 : L₂ = L₃
  · subst h23
    rw [qDist_self]
    exact le_max_left _ _
  have h13_agree : AgreeUpTo L₁ L₃ (min (agreeRadius L₁ L₂) (agreeRadius L₂ L₃)) :=
    agreeUpTo_trans
      (agreeUpTo_anti (min_le_left _ _) (agreeUpTo_agreeRadius L₁ L₂))
      (agreeUpTo_anti (min_le_right _ _) (agreeUpTo_agreeRadius L₂ L₃))
  have hrad : min (agreeRadius L₁ L₂) (agreeRadius L₂ L₃) ≤ agreeRadius L₁ L₃ :=
    le_agreeRadius_of_agreeUpTo h13 h13_agree
  have hmax : min (max (agreeRadius L₁ L₂) 1) (max (agreeRadius L₂ L₃) 1) ≤
      max (agreeRadius L₁ L₃) 1 := by omega
  rw [qDist_def, qDist_def, qDist_def, ite_eq_right h13, ite_eq_right h12, ite_eq_right h23]
  rcases le_total (max (agreeRadius L₁ L₂) 1) (max (agreeRadius L₂ L₃) 1) with hle | hle
  · rw [min_eq_left hle] at hmax
    refine le_max_of_le_left ?_
    exact inv_anti₀ (by positivity) (by exact_mod_cast hmax)
  · rw [min_eq_right hle] at hmax
    refine le_max_of_le_right ?_
    exact inv_anti₀ (by positivity) (by exact_mod_cast hmax)

/-- Triangle inequality for `qDist`. -/
theorem qDist_triangle {T : Type*} (L₁ L₂ L₃ : QLabeling T) :
    qDist L₁ L₃ ≤ qDist L₁ L₂ + qDist L₂ L₃ :=
  (qDist_le_max L₁ L₂ L₃).trans (max_le_add_of_nonneg (qDist_nonneg _ _) (qDist_nonneg _ _))

/-- Zero `qDist` implies equality of labelings. -/
theorem eq_of_qDist_eq_zero {T : Type*} {L₁ L₂ : QLabeling T} (h : qDist L₁ L₂ = 0) :
    L₁ = L₂ := by
  by_contra hne
  rw [qDist_def, ite_eq_right hne] at h
  have hpos : (0 : ℝ) < (max (agreeRadius L₁ L₂) 1 : ℝ)⁻¹ := by positivity
  linarith

/-- If `0 < d` and `L₁, L₂` agree up to `d`, then `qDist L₁ L₂ ≤ (d : ℝ)⁻¹`. -/
theorem qDist_le_inv_of_agreeUpTo {T : Type*} {L₁ L₂ : QLabeling T} {d : ℕ}
    (hd : 0 < d) (h : AgreeUpTo L₁ L₂ d) : qDist L₁ L₂ ≤ (d : ℝ)⁻¹ := by
  by_cases h12 : L₁ = L₂
  · subst h12; rw [qDist_self]; positivity
  · rw [qDist_def, ite_eq_right h12]
    have hle : d ≤ max (agreeRadius L₁ L₂) 1 :=
      le_trans (le_agreeRadius_of_agreeUpTo h12 h) (le_max_left _ _)
    exact inv_anti₀ (by exact_mod_cast hd) (by exact_mod_cast hle)

/-- Edge-case witness for `\label{metric}`: `qDist (QLabeling.const 0) (QLabeling.const 1) = 1`
(whereas the unadjusted `1 / d` formula gives `1 / 0`). -/
theorem qDist_const_zero_one_eq_one :
    qDist (QLabeling.const (0 : Fin 3)) (QLabeling.const 1) = 1 := by
  have hne : QLabeling.const (0 : Fin 3) ≠ QLabeling.const 1 := by
    intro h
    have hv := congrFun (congrArg QLabeling.toFun h) (0, ⟨-1, by decide⟩)
    simp at hv
  rw [qDist_def, ite_eq_right hne, agreeRadius_const_zero_one_eq_zero]
  norm_num

/-- Metric space instance on `QLabeling T` induced by `qDist`. -/
noncomputable instance instMetricSpaceQLabeling {T : Type*} : MetricSpace (QLabeling T) where
  dist := qDist
  dist_self := qDist_self
  dist_comm := qDist_comm
  dist_triangle := qDist_triangle
  eq_of_dist_eq_zero := eq_of_qDist_eq_zero

/-- Definitional bridge `dist L₁ L₂ = qDist L₁ L₂` for `QLabeling T`. -/
@[simp]
theorem qLabeling_dist_eq {T : Type*} (L₁ L₂ : QLabeling T) : dist L₁ L₂ = qDist L₁ L₂ := by rfl

/-- Ultrametricity of `QLabeling T`. -/
instance instIsUltrametricDistQLabeling {T : Type*} : IsUltrametricDist (QLabeling T) where
  dist_triangle_max := qDist_le_max

/-! ### Finite-approximant and `2`-adic quadrant labelings -/

/-- Periodic fourth-quadrant extension `tildeUNat y'` of `culam y'` at natural number `y'`. -/
def tildeUNat (y' : ℕ) (q : Q) : Fin 3 :=
  culam y' q.1 ((q.2.val % (2 ^ (Nat.log 2 y' + 1) : ℤ)).toNat)

/-- Definitional expansion of `tildeUNat`. -/
theorem tildeUNat_def (y' : ℕ) (q : Q) :
    tildeUNat y' q = culam y' q.1 ((q.2.val % (2 ^ (Nat.log 2 y' + 1) : ℤ)).toNat) := by rfl

/-- When `Nat.log 2 y' = k` and `0 < z < 2 ^ (k + 1)`, `tildeUNat y' (x, -z)` equals
`culam y' x (2 ^ (k + 1) - z)`. -/
theorem tildeUNat_apply_neg {y' k x z : ℕ} (hk : Nat.log 2 y' = k)
    (hz0 : 0 < z) (hz_lt : z < 2 ^ (k + 1)) :
    tildeUNat y' (x, ⟨-(z : ℤ), by omega⟩) = culam y' x (2 ^ (k + 1) - z) := by
  rw [tildeUNat_def, hk]
  dsimp only
  have hz_le : z ≤ 2 ^ (k + 1) := hz_lt.le
  have hsub_nat : 2 ^ (k + 1) - z < 2 ^ (k + 1) := by omega
  have hsub_eq : -(z : ℤ) = ((2 ^ (k + 1) - z : ℕ) : ℤ) + (2 ^ (k + 1) : ℤ) * (-1) := by
    rw [Nat.cast_sub hz_le]
    push_cast
    ring
  have hmod : -(z : ℤ) % (2 ^ (k + 1) : ℤ) = ((2 ^ (k + 1) - z : ℕ) : ℤ) := by
    rw [hsub_eq, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hsub_nat)]
  rw [hmod, Int.toNat_natCast]

/-- Corollary of `tildeUNat_apply_neg` for `2 ^ k ≤ y' < 2 ^ (k + 1)`. -/
theorem tildeUNat_apply_neg_of_pow_le_lt {y' k x z : ℕ} (hlo : 2 ^ k ≤ y') (hhi : y' < 2 ^ (k + 1))
    (hz0 : 0 < z) (hz_lt : z < 2 ^ (k + 1)) :
    tildeUNat y' (x, ⟨-(z : ℤ), by omega⟩) = culam y' x (2 ^ (k + 1) - z) :=
  tildeUNat_apply_neg (Nat.log_eq_of_pow_le_of_lt_pow hlo hhi) hz0 hz_lt

/-- Periodicity characterization of `tildeUNat`: for any `z' : ℕ` congruent to `q.2.val` modulo
`2 ^ (Nat.log 2 y' + 1)`, `tildeUNat y' q = culam y' q.1 z'`. -/
theorem tildeUNat_eq_culam_of_modEq {y' : ℕ} {q : Q} {z' : ℕ}
    (hz : (z' : ℤ) % (2 ^ (Nat.log 2 y' + 1) : ℤ) = q.2.val % (2 ^ (Nat.log 2 y' + 1) : ℤ)) :
    tildeUNat y' q = culam y' q.1 z' := by
  have hy_lt : y' < 2 ^ (Nat.log 2 y' + 1) := Nat.lt_pow_succ_log_self (by decide) y'
  rw [tildeUNat_def, ← culam_mod_two_pow hy_lt q.1 z',
    ← culam_mod_two_pow hy_lt q.1 ((q.2.val % (2 ^ (Nat.log 2 y' + 1) : ℤ)).toNat)]
  have hP : (0 : ℤ) < (2 ^ (Nat.log 2 y' + 1) : ℤ) := by positivity
  have hnonneg : 0 ≤ q.2.val % (2 ^ (Nat.log 2 y' + 1) : ℤ) := Int.emod_nonneg _ hP.ne'
  have hlt : q.2.val % (2 ^ (Nat.log 2 y' + 1) : ℤ) < (2 ^ (Nat.log 2 y' + 1) : ℤ) :=
    Int.emod_lt_of_pos _ hP
  have htoNat_lt : (q.2.val % (2 ^ (Nat.log 2 y' + 1) : ℤ)).toNat < 2 ^ (Nat.log 2 y' + 1) := by
    have hlt' : q.2.val % (2 ^ (Nat.log 2 y' + 1) : ℤ) < ((2 ^ (Nat.log 2 y' + 1) : ℕ) : ℤ) := by
      simpa using hlt
    exact (Int.toNat_lt hnonneg).mpr hlt'
  have hmod : z' % 2 ^ (Nat.log 2 y' + 1) =
      (q.2.val % (2 ^ (Nat.log 2 y' + 1) : ℤ)).toNat := by
    zify
    rw [Int.toNat_of_nonneg hnonneg, ← hz]
  rw [hmod, Nat.mod_eq_of_lt htoNat_lt]

/-- Every `2`-adic integer outside `Set.range (Nat.cast : ℕ → ℤ_[2])` has arbitrarily large
`PadicInt.appr` values. -/
theorem exists_le_appr_of_not_mem_range_natCast {y : ℤ_[2]}
    (hy : y ∉ Set.range (Nat.cast : ℕ → ℤ_[2])) (M : ℕ) :
    ∃ n : ℕ, M ≤ y.appr n := by
  by_contra hlt
  push Not at hlt
  classical
  let F : Finset ℕ := (Finset.range M).filter fun k ↦ ∃ n : ℕ, y.appr n = k
  have hF_ne : F.Nonempty :=
    ⟨y.appr 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt 0), 0, rfl⟩⟩
  let c : ℕ := F.max' hF_ne
  obtain ⟨N, hN⟩ := (Finset.mem_filter.mp (F.max'_mem hF_ne)).2
  have hc_eq : ∀ n : ℕ, N ≤ n → y.appr n = c := fun n hn ↦ by
    have hle1 : c ≤ y.appr n := by dsimp only [c]; rw [← hN]; exact PadicInt.appr_mono y hn
    have hmem : y.appr n ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt n), n, rfl⟩
    exact le_antisymm (Finset.le_max' F _ hmem) hle1
  have hev : ∀ᶠ n in Filter.atTop, ((y.appr n : ℕ) : ℤ_[2]) = (c : ℤ_[2]) :=
    Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by rw [hc_eq n hn]⟩
  have hc_tend : Filter.Tendsto (fun n ↦ (y.appr n : ℤ_[2])) Filter.atTop (nhds (c : ℤ_[2])) :=
    tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)
  exact hy ⟨c, (tendsto_nhds_unique (PadicInt.tendsto_appr y) hc_tend).symm⟩

/-- Limit quadrant labeling map `tildeU : ℤ_[2] → QLabeling (Fin 3)`. -/
noncomputable def tildeU (y : ℤ_[2]) : QLabeling (Fin 3) :=
  ⟨fun q ↦
    @dite (Fin 3) (y ∈ Set.range (Nat.cast : ℕ → ℤ_[2])) (Classical.propDecidable _)
      (fun hy ↦ tildeUNat (Classical.choose hy) q)
      (fun hy ↦
        let n := Classical.choose
          (exists_le_appr_of_not_mem_range_natCast hy (max q.1 q.2.val.natAbs))
        tildeUNat (y.appr n) q)⟩

/-- Definitional expansion of `tildeU`. -/
theorem tildeU_def (y : ℤ_[2]) :
    tildeU y =
      ⟨fun q ↦
        @dite (Fin 3) (y ∈ Set.range (Nat.cast : ℕ → ℤ_[2])) (Classical.propDecidable _)
          (fun hy ↦ tildeUNat (Classical.choose hy) q)
          (fun hy ↦
            let n := Classical.choose
              (exists_le_appr_of_not_mem_range_natCast hy (max q.1 q.2.val.natAbs))
            tildeUNat (y.appr n) q)⟩ := by
  rfl

/-! ### Left-extension stabilization and proof of `\label{fractal}` -/

private lemma cavemanAdd_eq_right_of_two_mul_le {a b : Fin 3} (h : cavemanMul 2 a ≤ b) :
    cavemanAdd a b = b := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

private lemma culam_two_pow_eval {c u v : ℕ} (hu : u < 2 ^ c) (hv1 : 1 ≤ v) (hv2 : v ≤ 2 ^ c) :
    culam (2 ^ c) u (2 ^ (c + 1) - v) =
      cavemanAdd (tileE₁ c (⟨u, hu⟩, ⟨2 ^ c - v, by omega⟩)) 1 := by
  have hsub : 2 ^ (c + 1) - v = 2 ^ c + (2 ^ c - v) := by rw [pow_succ']; omega
  have hpart := congrFun (structure_of_power_two_even c).2.2.2.1 (⟨u, hu⟩, ⟨2 ^ c - v, by omega⟩)
  simp only [culamPart_two, cavemanBlockAdd_apply, tileE₂_apply] at hpart
  rw [hsub]; exact hpart

private lemma culam_two_pow_succ_eval {c u v : ℕ} (hc : 1 ≤ c) (hu : u < 2 ^ c)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2 ^ c) (hle : 2 ^ c - 2 ≤ u + (2 ^ c - v)) :
    culam (2 ^ c + 1) u (2 ^ (c + 1) - v) =
      tileO₂ c (⟨u, hu⟩, ⟨2 ^ c - v, by omega⟩) := by
  have hsub : 2 ^ (c + 1) - v = 2 ^ c + (2 ^ c - v) := by rw [pow_succ']; omega
  have hpart := congrFun (structure_of_power_two_odd hc).2.2.2.1 (⟨u, hu⟩, ⟨2 ^ c - v, by omega⟩)
  have hzero : tileO₁ c (⟨u, hu⟩, ⟨2 ^ c - v, by omega⟩) = 0 := tileO₁_eq_zero_of_le hle
  simp only [culamPart_two, cavemanBlockAdd_apply, hzero, zero_cavemanAdd] at hpart
  rw [hsub]; exact hpart

private lemma two_pow_decomp {c : ℕ} (hc : 1 ≤ c) :
    2 ≤ 2 ^ c ∧ 2 ^ c = 2 * 2 ^ (c - 1) ∧ 1 ≤ 2 ^ (c - 1) := by
  refine ⟨Nat.one_lt_pow (by omega) (by decide), ?_, Nat.one_le_two_pow⟩
  nth_rw 1 [show c = (c - 1) + 1 by omega]
  rw [pow_succ']

private lemma culam_two_pow_zero_sub_one {c : ℕ} (hc : 1 ≤ c) :
    culam (2 ^ c) 0 (2 ^ (c + 1) - 1) = 1 := by
  have h2 := (two_pow_decomp hc).1
  rw [culam_two_pow_eval (by omega) (by omega) (by omega),
    tileE₁_eq_zero_of_le (by dsimp; omega), zero_cavemanAdd]

private lemma culam_two_pow_add_one_zero_sub_one {c : ℕ} (hc : 1 ≤ c) :
    culam (2 ^ c + 1) 0 (2 ^ (c + 1) - 1) = 1 := by
  obtain ⟨h2, h2c, h1⟩ := two_pow_decomp hc
  rw [culam_two_pow_succ_eval hc (by omega) (by omega) (by omega) (by omega),
    tileO₂_eq_one_of_odd (Nat.odd_iff.mpr (by dsimp; omega))]

private lemma culam_two_pow_zero_sub_two {c : ℕ} (hc : 1 ≤ c) :
    culam (2 ^ c) 0 (2 ^ (c + 1) - 2) = 2 := by
  have h2 := (two_pow_decomp hc).1
  rw [culam_two_pow_eval (by omega) (by decide) h2,
    tileE₁_eq_one_of_add_eq_two_pow_sub_two hc (by dsimp; omega)]
  rfl

private lemma culam_two_pow_add_one_zero_sub_two {c : ℕ} (hc : 1 ≤ c) :
    culam (2 ^ c + 1) 0 (2 ^ (c + 1) - 2) = 2 := by
  obtain ⟨h2, h2c, h1⟩ := two_pow_decomp hc
  rw [culam_two_pow_succ_eval hc (by omega) (by decide) h2 (by omega), tileO₂_apply]
  dsimp only
  rw [ite_eq_left (by omega)]
  rfl

private lemma culam_two_pow_one_sub_one {c : ℕ} (hc : 1 ≤ c) :
    culam (2 ^ c) 1 (2 ^ (c + 1) - 1) = 1 := by
  have h2 := (two_pow_decomp hc).1
  rw [culam_two_pow_eval h2 (by omega) (by omega),
    tileE₁_eq_zero_of_le (by dsimp; omega), zero_cavemanAdd]

private lemma culam_two_pow_add_one_one_sub_one {c : ℕ} (hc : 1 ≤ c) :
    culam (2 ^ c + 1) 1 (2 ^ (c + 1) - 1) = 0 := by
  obtain ⟨h2, h2c, h1⟩ := two_pow_decomp hc
  rw [culam_two_pow_succ_eval hc h2 (by omega) (by omega) (by omega), tileO₂_apply]
  dsimp only
  rw [ite_eq_left (by omega)]
  rfl

private lemma culam_two_pow_one_sub_two {c : ℕ} (hc : 1 ≤ c) :
    culam (2 ^ c) 1 (2 ^ (c + 1) - 2) = 1 := by
  have h2 := (two_pow_decomp hc).1
  rw [culam_two_pow_eval h2 (by decide) h2,
    tileE₁_eq_zero_of_le (by dsimp; omega), zero_cavemanAdd]

private lemma culam_two_pow_add_one_one_sub_two {c : ℕ} (hc : 1 ≤ c) :
    culam (2 ^ c + 1) 1 (2 ^ (c + 1) - 2) = 1 := by
  obtain ⟨h2, h2c, h1⟩ := two_pow_decomp hc
  rw [culam_two_pow_succ_eval hc h2 (by decide) h2 (by omega),
    tileO₂_eq_one_of_odd (Nat.odd_iff.mpr (by dsimp; omega))]

/-- Single-step left-extension invariance (`main-thm.tex:393-432`): for `2 ^ k ≤ y' < 2 ^ (k + 1)`,
`1 ≤ c`, `x ≤ y'`, and `1 ≤ z ≤ y'`, inserting a higher bit `2 ^ (k + c)` preserves the reflected
`culam` value. -/
theorem adding_to_left_tildeUNat_step {k c y' x z : ℕ}
    (hlo : 2 ^ k ≤ y') (hhi : y' < 2 ^ (k + 1)) (hc : 1 ≤ c)
    (hx : x ≤ y') (hz1 : 1 ≤ z) (hz2 : z ≤ y') :
    culam (2 ^ (k + c) + y') x (2 ^ (k + c + 1) - z) = culam y' x (2 ^ (k + 1) - z) := by
  have hP : 0 < 2 ^ k := Nat.two_pow_pos k
  have hk2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hpow_le : 2 ^ (k + 1) ≤ 2 ^ (k + c + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hx_lt : x < 2 ^ (k + c + 1) := (hx.trans_lt hhi).trans_le hpow_le
  have hz_lt : 2 ^ (k + c + 1) - z < 2 ^ (k + c + 1) := by
    have : 0 < 2 ^ (k + c + 1) := Nat.two_pow_pos _
    omega
  have had := adding_to_left (k := k) (ℓ := k + c) (by omega) hlo hhi hx_lt hz_lt
  rw [had, show k + c - k = c by omega]
  have hmul_pow : 2 ^ k * 2 ^ (c + 1) = 2 ^ (k + c + 1) := by
    rw [← pow_add, show k + (c + 1) = k + c + 1 by omega]
  have h2c : 1 ≤ 2 ^ (c + 1) := Nat.one_le_two_pow
  have h4 := four_parts_containment hlo hhi
  rcases lt_or_ge x (2 ^ k) with hx_lo | hx_hi <;> rcases le_or_gt z (2 ^ k) with hz_lo | hz_hi
  · have hdivx : x / 2 ^ k = 0 := Nat.div_eq_of_lt hx_lo
    have hmodx : x % 2 ^ k = x := Nat.mod_eq_of_lt hx_lo
    have hsplit : 2 ^ (k + c + 1) - z = 2 ^ k * (2 ^ (c + 1) - 1) + (2 ^ k - z) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, hmul_pow]; omega
    have hdivz : (2 ^ (k + c + 1) - z) / 2 ^ k = 2 ^ (c + 1) - 1 := by
      rw [hsplit, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega : 2 ^ k - z < 2 ^ k), Nat.add_zero]
    have hmodz : (2 ^ (k + c + 1) - z) % 2 ^ k = 2 ^ k - z := by
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ k - z < 2 ^ k)]
    rw [hdivx, hdivz, culam_two_pow_zero_sub_one hc, culam_two_pow_add_one_zero_sub_one hc,
      one_cavemanMul, one_cavemanMul]
    simp only [hmodx, hmodz]
    have hle := h4.2.1 (⟨x, hx_lo⟩, ⟨2 ^ k - z, by omega⟩)
    rw [cavemanBlockSMul_apply] at hle
    rw [cavemanAdd_eq_right_of_two_mul_le hle, culamPart_two]
    dsimp only
    rw [show 2 ^ k + (2 ^ k - z) = 2 ^ (k + 1) - z by omega]
  · have hdivx : x / 2 ^ k = 0 := Nat.div_eq_of_lt hx_lo
    have hmodx : x % 2 ^ k = x := Nat.mod_eq_of_lt hx_lo
    have hz_y : z < 2 ^ (k + 1) := hz2.trans_lt hhi
    have h2c2 : 2 ≤ 2 ^ (c + 1) := Nat.one_lt_pow (by omega) (by decide)
    have hsplit : 2 ^ (k + c + 1) - z = 2 ^ k * (2 ^ (c + 1) - 2) + (2 ^ (k + 1) - z) := by
      rw [Nat.mul_sub_left_distrib, hmul_pow, hk2]; omega
    have hdivz : (2 ^ (k + c + 1) - z) / 2 ^ k = 2 ^ (c + 1) - 2 := by
      rw [hsplit, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega : 2 ^ (k + 1) - z < 2 ^ k),
        Nat.add_zero]
    have hmodz : (2 ^ (k + c + 1) - z) % 2 ^ k = 2 ^ (k + 1) - z := by
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ (k + 1) - z < 2 ^ k)]
    rw [hdivx, hdivz, culam_two_pow_zero_sub_two hc, culam_two_pow_add_one_zero_sub_two hc]
    simp only [hmodx, hmodz]
    have hle := h4.2.1 (⟨x, hx_lo⟩, ⟨2 ^ (k + 1) - z, by omega⟩)
    rw [cavemanBlockSMul_apply] at hle
    rw [← cavemanMul_add, cavemanAdd_eq_right_of_two_mul_le hle]
    have h0 := congrFun h4.2.2 (⟨x, hx_lo⟩, ⟨2 ^ (k + 1) - z, by omega⟩)
    rw [cavemanBlockSMul_apply, culamPart_zero] at h0
    exact h0.symm
  · have hx_y : x < 2 ^ (k + 1) := hx.trans_lt hhi
    have hx_split : x = 2 ^ k * 1 + (x - 2 ^ k) := by omega
    have hdivx : x / 2 ^ k = 1 := by
      nth_rw 1 [hx_split]
      rw [Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega : x - 2 ^ k < 2 ^ k), Nat.add_zero]
    have hmodx : x % 2 ^ k = x - 2 ^ k := by
      nth_rw 1 [hx_split]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : x - 2 ^ k < 2 ^ k)]
    have hsplit : 2 ^ (k + c + 1) - z = 2 ^ k * (2 ^ (c + 1) - 1) + (2 ^ k - z) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, hmul_pow]; omega
    have hdivz : (2 ^ (k + c + 1) - z) / 2 ^ k = 2 ^ (c + 1) - 1 := by
      rw [hsplit, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega : 2 ^ k - z < 2 ^ k), Nat.add_zero]
    have hmodz : (2 ^ (k + c + 1) - z) % 2 ^ k = 2 ^ k - z := by
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ k - z < 2 ^ k)]
    rw [hdivx, hdivz, culam_two_pow_one_sub_one hc, culam_two_pow_add_one_one_sub_one hc,
      one_cavemanMul, zero_cavemanMul, cavemanAdd_zero]
    simp only [hmodx, hmodz, culamPart_three]
    rw [show 2 ^ k + (x - 2 ^ k) = x by omega, show 2 ^ k + (2 ^ k - z) = 2 ^ (k + 1) - z by omega]
  · have hx_y : x < 2 ^ (k + 1) := hx.trans_lt hhi
    have hz_y : z < 2 ^ (k + 1) := hz2.trans_lt hhi
    have hx_split : x = 2 ^ k * 1 + (x - 2 ^ k) := by omega
    have hdivx : x / 2 ^ k = 1 := by
      nth_rw 1 [hx_split]
      rw [Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega : x - 2 ^ k < 2 ^ k), Nat.add_zero]
    have hmodx : x % 2 ^ k = x - 2 ^ k := by
      nth_rw 1 [hx_split]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : x - 2 ^ k < 2 ^ k)]
    have h2c2 : 2 ≤ 2 ^ (c + 1) := Nat.one_lt_pow (by omega) (by decide)
    have hsplit : 2 ^ (k + c + 1) - z = 2 ^ k * (2 ^ (c + 1) - 2) + (2 ^ (k + 1) - z) := by
      rw [Nat.mul_sub_left_distrib, hmul_pow, hk2]; omega
    have hdivz : (2 ^ (k + c + 1) - z) / 2 ^ k = 2 ^ (c + 1) - 2 := by
      rw [hsplit, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega : 2 ^ (k + 1) - z < 2 ^ k),
        Nat.add_zero]
    have hmodz : (2 ^ (k + c + 1) - z) % 2 ^ k = 2 ^ (k + 1) - z := by
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ (k + 1) - z < 2 ^ k)]
    rw [hdivx, hdivz, culam_two_pow_one_sub_two hc, culam_two_pow_add_one_one_sub_two hc,
      one_cavemanMul, one_cavemanMul]
    simp only [hmodx, hmodz]
    have hle := h4.2.1 (⟨x - 2 ^ k, by omega⟩, ⟨2 ^ (k + 1) - z, by omega⟩)
    rw [cavemanBlockSMul_apply] at hle
    rw [cavemanAdd_eq_right_of_two_mul_le hle, ← h4.1, culamPart_one]
    dsimp only
    rw [show 2 ^ k + (x - 2 ^ k) = x by omega]

/-- Multi-step left-extension invariance: if `2 ^ k ≤ y' < 2 ^ (k + 1)` and `q = (x, -z)` satisfies
`x ≤ y'` and `|z| ≤ y'`, then `tildeUNat (y' + 2 ^ (k + 1) * t) q = tildeUNat y' q` for every
`t : ℕ`. -/
theorem tildeUNat_add_two_pow_mul {k y' : ℕ} (hlo : 2 ^ k ≤ y') (hhi : y' < 2 ^ (k + 1))
    {q : Q} (hx : q.1 ≤ y') (hz : q.2.val.natAbs ≤ y') (t : ℕ) :
    tildeUNat (y' + 2 ^ (k + 1) * t) q = tildeUNat y' q := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    rcases q with ⟨x, ⟨n, hn⟩⟩
    dsimp only at hx hz
    have hnz : 0 < n.natAbs := by omega
    have hn_eq : n = -(n.natAbs : ℤ) := by omega
    let m := Nat.log 2 t
    have hm_lo : 2 ^ m ≤ t := Nat.pow_log_le_self 2 ht.ne'
    have hm_hi : t < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) t
    let t' := t - 2 ^ m
    have ht'_lt_pow : t' < 2 ^ m := by rw [pow_succ'] at hm_hi; omega
    have ht'_lt_t : t' < t := by have := Nat.two_pow_pos m; omega
    let y₀ := y' + 2 ^ (k + 1) * t'
    have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (Nat.two_pow_pos k) (hlo.trans (Nat.le_add_right _ _))
    have hy₀_lt : y₀ < 2 ^ (k + 1 + m) := by
      have hmul : 2 ^ (k + 1) * t' + 2 ^ (k + 1) ≤ 2 ^ (k + 1) * 2 ^ m := by
        rw [← Nat.mul_add_one]
        exact Nat.mul_le_mul_left _ ht'_lt_pow
      rw [← pow_add] at hmul
      omega
    let k₀ := Nat.log 2 y₀
    have hk₀_lo : 2 ^ k₀ ≤ y₀ := Nat.pow_log_le_self 2 hy₀_pos.ne'
    have hk₀_hi : y₀ < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by decide) y₀
    have hk₀_le : k₀ ≤ k + m := by
      have hk₀_lt : k₀ < k + 1 + m := Nat.log_lt_of_lt_pow hy₀_pos.ne' hy₀_lt
      omega
    let c := k + 1 + m - k₀
    have hc : 1 ≤ c := by omega
    have hkc : k₀ + c = k + 1 + m := by omega
    have hy_decomp : y' + 2 ^ (k + 1) * t = 2 ^ (k₀ + c) + y₀ := by
      calc y' + 2 ^ (k + 1) * t
          = y' + 2 ^ (k + 1) * (2 ^ m + t') := by rw [Nat.add_sub_cancel' hm_lo]
        _ = 2 ^ (k + 1) * 2 ^ m + (y' + 2 ^ (k + 1) * t') := by ring
        _ = 2 ^ (k₀ + c) + y₀ := by rw [← pow_add, ← hkc]
    have hy_lo : 2 ^ (k₀ + c) ≤ 2 ^ (k₀ + c) + y₀ := Nat.le_add_right _ _
    have hy_hi : 2 ^ (k₀ + c) + y₀ < 2 ^ (k₀ + c + 1) := by
      have hpow : 2 ^ (k₀ + 1) ≤ 2 ^ (k₀ + c) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ']
      omega
    have hz_y₀ : n.natAbs ≤ y₀ := hz.trans (Nat.le_add_right _ _)
    have hx_y₀ : x ≤ y₀ := hx.trans (Nat.le_add_right _ _)
    have hz_lt₀ : n.natAbs < 2 ^ (k₀ + 1) := hz_y₀.trans_lt hk₀_hi
    have hz_lt1 : n.natAbs < 2 ^ (k₀ + c + 1) :=
      hz_lt₀.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hstep := adding_to_left_tildeUNat_step hk₀_lo hk₀_hi hc hx_y₀ hnz hz_y₀
    have hsub_eq : (⟨n, hn⟩ : {z : ℤ // z ≤ -1}) = ⟨-(n.natAbs : ℤ), by omega⟩ :=
      Subtype.ext hn_eq
    rw [hy_decomp, hsub_eq, tildeUNat_apply_neg_of_pow_le_lt hy_lo hy_hi hnz hz_lt1, hstep,
      ← tildeUNat_apply_neg_of_pow_le_lt hk₀_lo hk₀_hi hnz hz_lt₀, ← hsub_eq]
    exact ih t' ht'_lt_t

/-- Well-definedness of `tildeU`: for ANY `y : ℤ_[2]`, `y' : ℕ`, and `q : Q`
with `q.1 ≤ y'`, `|q.2| ≤ y'`, and `y.appr (Nat.log 2 y' + 1) = y'`,
`tildeU y q = tildeUNat y' q`. -/
theorem tildeU_eq_tildeUNat_of_appr (y : ℤ_[2]) {y' : ℕ} {q : Q}
    (hx : q.1 ≤ y') (hz : q.2.val.natAbs ≤ y') (happr : y.appr (Nat.log 2 y' + 1) = y') :
    tildeU y q = tildeUNat y' q := by
  have hy'_pos : 0 < y' := lt_of_lt_of_le (by have := q.2.2; omega) hz
  let k := Nat.log 2 y'
  have hlo : 2 ^ k ≤ y' := Nat.pow_log_le_self 2 hy'_pos.ne'
  have hhi : y' < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) y'
  rw [tildeU_def]
  dsimp only
  by_cases hy : y ∈ Set.range (Nat.cast : ℕ → ℤ_[2])
  · rw [dite_eq_left hy]
    set m := Classical.choose hy
    have hm : (m : ℤ_[2]) = y := Classical.choose_spec hy
    have hmod : m % 2 ^ (k + 1) = y' := by
      rw [← PadicInt.appr_natCast (p := 2) m (k + 1), hm]
      exact happr
    have hm_eq : m = y' + 2 ^ (k + 1) * (m / 2 ^ (k + 1)) := by
      have := Nat.div_add_mod m (2 ^ (k + 1))
      omega
    change tildeUNat m q = tildeUNat y' q
    rw [hm_eq]
    exact tildeUNat_add_two_pow_mul hlo hhi hx hz (m / 2 ^ (k + 1))
  · rw [dite_eq_right hy]
    let n := Classical.choose
      (exists_le_appr_of_not_mem_range_natCast hy (max q.1 q.2.val.natAbs))
    have hn_le : max q.1 q.2.val.natAbs ≤ y.appr n := Classical.choose_spec
      (exists_le_appr_of_not_mem_range_natCast hy (max q.1 q.2.val.natAbs))
    let y₂ := y.appr n
    rcases le_or_gt (k + 1) n with hkn | hnk
    · have hmod : y₂ % 2 ^ (k + 1) = y' := by
        rw [← happr]
        exact PadicInt.appr_mod_pow y hkn
      have hy₂_eq : y₂ = y' + 2 ^ (k + 1) * (y₂ / 2 ^ (k + 1)) := by
        have := Nat.div_add_mod y₂ (2 ^ (k + 1))
        omega
      change tildeUNat y₂ q = tildeUNat y' q
      rw [hy₂_eq]
      exact tildeUNat_add_two_pow_mul hlo hhi hx hz (y₂ / 2 ^ (k + 1))
    · have hy₂_pos : 0 < y₂ := lt_of_lt_of_le (by have := q.2.2; omega)
        ((le_max_right q.1 q.2.val.natAbs).trans hn_le)
      have hx₂ : q.1 ≤ y₂ := (le_max_left _ _).trans hn_le
      have hz₂ : q.2.val.natAbs ≤ y₂ := (le_max_right _ _).trans hn_le
      let k₂ := Nat.log 2 y₂
      have hlo₂ : 2 ^ k₂ ≤ y₂ := Nat.pow_log_le_self 2 hy₂_pos.ne'
      have hhi₂ : y₂ < 2 ^ (k₂ + 1) := Nat.lt_pow_succ_log_self (by decide) y₂
      have hy₂_lt_pow : y₂ < 2 ^ n := PadicInt.appr_lt y n
      have hk₂_lt : k₂ < n := Nat.log_lt_of_lt_pow hy₂_pos.ne' hy₂_lt_pow
      have happr₂ : y.appr (k₂ + 1) = y₂ := by
        rw [← PadicInt.appr_mod_pow y (show k₂ + 1 ≤ n by omega)]
        exact Nat.mod_eq_of_lt hhi₂
      have hmod' : y' % 2 ^ (k₂ + 1) = y₂ := by
        rw [← happr, ← happr₂]
        exact PadicInt.appr_mod_pow y (by omega)
      have hy'_eq : y' = y₂ + 2 ^ (k₂ + 1) * (y' / 2 ^ (k₂ + 1)) := by
        have := Nat.div_add_mod y' (2 ^ (k₂ + 1))
        omega
      change tildeUNat y₂ q = tildeUNat y' q
      rw [hy'_eq]
      exact (tildeUNat_add_two_pow_mul hlo₂ hhi₂ hx₂ hz₂ (y' / 2 ^ (k₂ + 1))).symm

/-- Well-definedness of `tildeU` for any `k` with `y' < 2 ^ (k + 1)` and `y.appr (k + 1) = y'`
(`introduction.tex:330-332`). -/
theorem tildeU_eq_tildeUNat_of_appr_of_lt (y : ℤ_[2]) {y' k : ℕ} {q : Q}
    (hhi : y' < 2 ^ (k + 1)) (hx : q.1 ≤ y') (hz : q.2.val.natAbs ≤ y')
    (happr : y.appr (k + 1) = y') :
    tildeU y q = tildeUNat y' q := by
  have hy'_pos : 0 < y' := lt_of_lt_of_le (by have := q.2.2; omega) hz
  let k' := Nat.log 2 y'
  have hlo' : 2 ^ k' ≤ y' := Nat.pow_log_le_self 2 hy'_pos.ne'
  have hhi' : y' < 2 ^ (k' + 1) := Nat.lt_pow_succ_log_self (by decide) y'
  have hk'_le : k' ≤ k := Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hy'_pos.ne' hhi)
  have happr' : y.appr (k' + 1) = y' := by
    rw [← PadicInt.appr_mod_pow y (show k' + 1 ≤ k + 1 by omega), happr]
    exact Nat.mod_eq_of_lt hhi'
  exact tildeU_eq_tildeUNat_of_appr y hx hz happr'

/-- Metric congruence form of `tildeU` stabilization (`introduction.tex:330-332`): whenever
`y' < 2 ^ (k + 1)`, `q.1, |q.2| ≤ y'`, and `‖y - (y' : ℤ_[2])‖ ≤ 2 ^ (-(k + 1 : ℤ))`,
`tildeU y q = tildeUNat y' q`. -/
theorem tildeU_eq_tildeUNat_of_norm_sub_le (y : ℤ_[2]) {y' k : ℕ} {q : Q}
    (hhi : y' < 2 ^ (k + 1)) (hx : q.1 ≤ y') (hz : q.2.val.natAbs ≤ y')
    (hnorm : ‖y - (y' : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(k + 1 : ℤ))) :
    tildeU y q = tildeUNat y' q :=
  tildeU_eq_tildeUNat_of_appr_of_lt y hhi hx hz
    ((PadicInt.appr_eq_iff_norm_sub_le y hhi).mpr (by simpa using hnorm))

/-- On natural numbers `m : ℕ ⊂ ℤ_[2]`, `tildeU (m : ℤ_[2])` coincides with `tildeUNat m`. -/
theorem tildeU_natCast (m : ℕ) : tildeU (m : ℤ_[2]) = ⟨tildeUNat m⟩ := by
  apply QLabeling.ext
  funext q
  have hy : (m : ℤ_[2]) ∈ Set.range (Nat.cast : ℕ → ℤ_[2]) := ⟨m, rfl⟩
  rw [tildeU_def]
  dsimp only
  rw [dite_eq_left hy]
  have heq : Classical.choose hy = m := Nat.cast_injective (Classical.choose_spec hy)
  rw [heq]

/-- Main Theorem: `tildeU : ℤ_[2] → QLabeling (Fin 3)` is continuous at every
`y ∈ ℤ_[2] \ ℕ`. -/
theorem continuousAt_tildeU {y : ℤ_[2]} (hy : y ∉ Set.range (Nat.cast : ℕ → ℤ_[2])) :
    ContinuousAt tildeU y := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_le_appr_of_not_mem_range_natCast hy (2 * (Nat.ceil ε⁻¹ + 1))
  let y' := y.appr m
  let k := Nat.log 2 y'
  have hy'_pos : 0 < y' := by change 2 * (Nat.ceil ε⁻¹ + 1) ≤ y' at hm; omega
  have hlo : 2 ^ k ≤ y' := Nat.pow_log_le_self 2 hy'_pos.ne'
  have hhi : y' < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) y'
  have hk_gt : Nat.ceil ε⁻¹ + 1 ≤ 2 ^ k := by
    change 2 * (Nat.ceil ε⁻¹ + 1) ≤ y' at hm
    have hk2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    omega
  have hy'_lt_pow : y' < 2 ^ m := PadicInt.appr_lt y m
  have hk_lt_m : k < m := Nat.log_lt_of_lt_pow hy'_pos.ne' hy'_lt_pow
  have hy_appr : y.appr (k + 1) = y' := by
    rw [← PadicInt.appr_mod_pow y (show k + 1 ≤ m by omega)]
    exact Nat.mod_eq_of_lt hhi
  refine ⟨(2 : ℝ) ^ (-(k + 1 : ℤ)), by positivity, fun Y hY ↦ ?_⟩
  have hnorm_Y : ‖Y - (y' : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
    have htri : ‖Y - (y' : ℤ_[2])‖ ≤ max ‖Y - y‖ ‖y - (y' : ℤ_[2])‖ := by
      simpa only [sub_add_sub_cancel] using PadicInt.nonarchimedean (Y - y) (y - (y' : ℤ_[2]))
    have h1 : ‖Y - y‖ ≤ (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
      rw [← dist_eq_norm]; exact hY.le
    have h2 : ‖y - (y' : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
      simpa [hy_appr] using PadicInt.norm_sub_appr_le y (k + 1)
    exact htri.trans (max_le h1 h2)
  have hY_appr : Y.appr (k + 1) = y' :=
    (PadicInt.appr_eq_iff_norm_sub_le Y hhi).mpr (by simpa using hnorm_Y)
  have hagree : AgreeUpTo (tildeU y) (tildeU Y) (2 ^ k) := by
    intro x n hx hn
    have hxu : x ≤ y' := hx.trans hlo
    have hnu : n.val.natAbs ≤ y' := hn.trans hlo
    rw [tildeU_eq_tildeUNat_of_appr y hxu hnu hy_appr,
      tildeU_eq_tildeUNat_of_appr Y hxu hnu hY_appr]
  have hinv_lt : ((2 ^ k : ℕ) : ℝ)⁻¹ < ε := by
    have hle_real : ε⁻¹ < ((2 ^ k : ℕ) : ℝ) := calc
      ε⁻¹ ≤ (Nat.ceil ε⁻¹ : ℝ) := Nat.le_ceil ε⁻¹
      _ < (Nat.ceil ε⁻¹ + 1 : ℝ) := lt_add_one _
      _ ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk_gt
    exact inv_lt_of_inv_lt₀ hε hle_real
  rw [qLabeling_dist_eq, qDist_comm]
  exact (qDist_le_inv_of_agreeUpTo (Nat.two_pow_pos k) hagree).trans_lt hinv_lt

/-! ### Sierpinski gasket formula at `y = -1` and witnesses -/

/-- `-1 : ℤ_[2]` does not belong to `Set.range (Nat.cast : ℕ → ℤ_[2])`. -/
theorem neg_one_not_mem_range_natCast : (-1 : ℤ_[2]) ∉ Set.range (Nat.cast : ℕ → ℤ_[2]) := by
  rintro ⟨m, hm⟩
  have h0 : ((m + 1 : ℕ) : ℤ_[2]) = ((0 : ℕ) : ℤ_[2]) := by
    push_cast
    rw [hm]
    ring
  exact absurd (Nat.cast_injective h0) (by omega)

/-- Exact `2`-adic approximants of `-1`: `(-1 : ℤ_[2]).appr n = 2 ^ n - 1`. -/
theorem appr_neg_one (n : ℕ) : (-1 : ℤ_[2]).appr n = 2 ^ n - 1 := by
  have hlt : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
  rw [PadicInt.appr_eq_iff_norm_sub_le _ hlt]
  have hsub : (-1 : ℤ_[2]) - ((2 ^ n - 1 : ℕ) : ℤ_[2]) = -(((2 : ℕ) : ℤ_[2]) ^ n) := by
    have h1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.cast_sub h1]
    push_cast
    ring
  rw [hsub, norm_neg]
  simpa using (PadicInt.norm_p_pow (p := 2) n).le

private lemma testBit_sub_iff_forall_imp {x w : ℕ} :
    Odd (w.choose x) ↔ ∀ i, x.testBit i = true → w.testBit i = true := by
  constructor
  · intro hodd i hxi
    have hle : x ≤ w := by
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (by omega)] at hodd
      exact absurd hodd (by decide)
    have hsym : w.choose (w - x) = w.choose x := Nat.choose_symm hle
    have hw_eq : (w - x) + x = w := Nat.sub_add_cancel hle
    rw [← hsym] at hodd
    nth_rw 1 [← hw_eq] at hodd
    have hland : (w - x) &&& x = 0 := Nat.odd_choose_add_iff_land_eq_zero.mp hodd
    have hlor : w = (w - x) ||| x := by
      nth_rw 1 [← hw_eq]
      exact Nat.add_eq_lor_iff.mpr hland
    rw [hlor, Nat.testBit_lor, hxi, Bool.or_true]
  · intro himp
    have hsub : Finset.equivBitIndices x ⊆ Finset.equivBitIndices w := by
      intro i hi
      simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hi ⊢
      exact himp i hi
    let d := Finset.equivBitIndices.symm (Finset.equivBitIndices w \ Finset.equivBitIndices x)
    have hsum : d + x = w := by
      have hdisj : Disjoint (Finset.equivBitIndices w \ Finset.equivBitIndices x)
          (Finset.equivBitIndices x) := disjoint_sdiff_self_left
      have hunion : (Finset.equivBitIndices w \ Finset.equivBitIndices x) ∪
          Finset.equivBitIndices x = Finset.equivBitIndices w :=
        Finset.sdiff_union_of_subset hsub
      calc
        d + x = (∑ i ∈ Finset.equivBitIndices w \ Finset.equivBitIndices x, 2 ^ i) +
            (∑ i ∈ Finset.equivBitIndices x, 2 ^ i) := by
          congr 1; exact (Equiv.symm_apply_apply Finset.equivBitIndices x).symm
        _ = ∑ i ∈ Finset.equivBitIndices w, 2 ^ i := by
          rw [← Finset.sum_union hdisj, hunion]
        _ = w := Equiv.symm_apply_apply Finset.equivBitIndices w
    have hdisj : d &&& x = 0 := by
      rw [← Nat.disjoint_equivBitIndices_iff]
      simp only [d, Equiv.apply_symm_apply]
      exact disjoint_sdiff_self_left
    have hodd := Nat.odd_choose_add_iff_land_eq_zero.mpr hdisj
    rw [hsum, ← Nat.choose_symm (by omega : d ≤ w)] at hodd
    simpa [show w - d = x by omega] using hodd

private lemma culam_two_pow_sub_one_eq {m x z : ℕ} (hx : x < 2 ^ m)
    (hz1 : 1 ≤ z) (hz2 : z ≤ 2 ^ m - 1) :
    culam (2 ^ m - 1) x (2 ^ m - z) =
      if x = z - 1 then 1 else if Odd ((z - 1).choose x) then 2 else 0 := by
  let w := z - 1
  have hw_lt : w < 2 ^ m := by omega
  have hsub_w : 2 ^ m - z = 2 ^ m - 1 - w := by omega
  have hmem_iff : ∀ u < 2 ^ m, ∀ b < 2 ^ m,
      (2 ^ m - 1 - b ∈ oneOneSplits u (2 ^ m - 1) (2 ^ m - z)) ↔
        (∀ i, u.testBit i = true → b.testBit i = true) ∧
          (∀ i, b.testBit i = true → w.testBit i = true) := by
    intro u hu b hb
    rw [mem_oneOneSplits_iff, show 2 ^ m - 1 - (2 ^ m - 1 - b) = b by omega, hsub_w]
    have h1 : u &&& (2 ^ m - 1 - b) = 0 ↔ ∀ i, u.testBit i = true → b.testBit i = true := by
      rw [Nat.eq_iff_testBit_eq]
      refine forall_congr' fun i ↦ ?_
      rw [Nat.testBit_land, Nat.zero_testBit]
      by_cases him : i < m
      · rw [show 2 ^ m - 1 - b = 2 ^ m - (b + 1) by omega, Nat.testBit_two_pow_sub_succ hb]
        simp only [Bool.and_eq_false_iff, Bool.not_eq_false']
        by_cases hui : u.testBit i = true <;> by_cases hbi : b.testBit i = true <;>
          simp [him, hui, hbi]
      · have huf : u.testBit i = false :=
          Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [huf]
    have h2 : b &&& (2 ^ m - 1 - w) = 0 ↔ ∀ i, b.testBit i = true → w.testBit i = true := by
      rw [Nat.eq_iff_testBit_eq]
      refine forall_congr' fun i ↦ ?_
      rw [Nat.testBit_land, Nat.zero_testBit]
      by_cases him : i < m
      · rw [show 2 ^ m - 1 - w = 2 ^ m - (w + 1) by omega, Nat.testBit_two_pow_sub_succ hw_lt]
        by_cases hbi : b.testBit i = true <;> by_cases hwi : w.testBit i = true <;>
          simp [him, hbi, hwi]
      · have hbf : b.testBit i = false :=
          Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hbf]
    rw [h1, h2]
    exact and_iff_right (by omega)
  by_cases hxw : x = w
  · rw [hxw, ite_eq_left rfl]
    have hs : oneOneSplits w (2 ^ m - 1) (2 ^ m - z) = {2 ^ m - 1 - w} := by
      ext a
      rw [Finset.mem_singleton]
      constructor
      · intro ha
        have ha_le := (mem_oneOneSplits_iff.mp ha).1
        let b := 2 ^ m - 1 - a
        have hb : b < 2 ^ m := by omega
        have ha_eq : a = 2 ^ m - 1 - b := by omega
        have hb_spec := (hmem_iff w hw_lt b hb).mp (ha_eq ▸ ha)
        have hbw : b = w := by
          rw [Nat.eq_iff_testBit_eq]; intro i
          cases h1 : b.testBit i <;> cases h2 : w.testBit i
          · rfl
          · exact absurd (hb_spec.1 i h2) (by rw [h1]; decide)
          · exact absurd (hb_spec.2 i h1) (by rw [h2]; decide)
          · rfl
        rw [ha_eq, hbw]
      · rintro rfl
        exact (hmem_iff w hw_lt w hw_lt).mpr ⟨fun _ h ↦ h, fun _ h ↦ h⟩
    rw [culam_def]
    apply Fin.ext
    dsimp only
    rw [culamCount_def, hs, Finset.card_singleton]
    rfl
  · rw [ite_eq_right hxw]
    by_cases hodd : Odd (w.choose x)
    · rw [ite_eq_left hodd]
      have himp := testBit_sub_iff_forall_imp.mp hodd
      have hm1 : 2 ^ m - 1 - x ∈ oneOneSplits x (2 ^ m - 1) (2 ^ m - z) :=
        (hmem_iff x hx x hx).mpr ⟨fun _ h ↦ h, himp⟩
      have hm2 : 2 ^ m - 1 - w ∈ oneOneSplits x (2 ^ m - 1) (2 ^ m - z) :=
        (hmem_iff x hx w hw_lt).mpr ⟨himp, fun _ h ↦ h⟩
      have hcard := Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, by omega⟩
      rw [culam_def]
      apply Fin.ext
      dsimp only
      rw [culamCount_def]
      exact Nat.min_eq_right (Nat.succ_le_of_lt hcard)
    · rw [ite_eq_right hodd]
      have hnimp : ¬ ∀ i, x.testBit i = true → w.testBit i = true := fun h ↦
        hodd (testBit_sub_iff_forall_imp.mpr h)
      have hs : oneOneSplits x (2 ^ m - 1) (2 ^ m - z) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have ha_le := (mem_oneOneSplits_iff.mp ha).1
        let b := 2 ^ m - 1 - a
        have hb : b < 2 ^ m := by omega
        have ha_eq : a = 2 ^ m - 1 - b := by omega
        have hb_spec := (hmem_iff x hx b hb).mp (ha_eq ▸ ha)
        exact hnimp fun i hxi ↦ hb_spec.2 i (hb_spec.1 i hxi)
      rw [culam_def]
      apply Fin.ext
      dsimp only
      rw [culamCount_def, hs, Finset.card_empty]
      rfl

/-- Sierpinski gasket formula (`introduction.tex:364`): at `y = -1`, `tildeU (-1) (x, -z)` is `1`
on the top diagonal `x = z - 1`, `2` at off-diagonal points with `Odd ((z - 1).choose x)`, and `0`
elsewhere. -/
theorem tildeU_neg_one_apply {x z : ℕ} (hz : -(z : ℤ) ≤ -1) :
    tildeU (-1 : ℤ_[2]) (x, ⟨-(z : ℤ), hz⟩) =
      if x = z - 1 then 1 else if Odd ((z - 1).choose x) then 2 else 0 := by
  let k := Nat.log 2 (max x z) + 1
  let y' := 2 ^ (k + 1) - 1
  have hmax_pos : 0 < max x z := by omega
  have hmax_lt : max x z < 2 ^ k := by
    have : max x z < 2 ^ (Nat.log 2 (max x z) + 1) := Nat.lt_pow_succ_log_self (by decide) _
    exact this
  have h2k : 2 ^ k ≤ y' := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hy'_lt : y' < 2 ^ (k + 1) := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have hx_le : x ≤ y' := (le_max_left x z).trans (by omega)
  have hz_le : z ≤ y' := (le_max_right x z).trans (by omega)
  have happr : (-1 : ℤ_[2]).appr (Nat.log 2 y' + 1) = y' := by
    rw [Nat.log_eq_of_pow_le_of_lt_pow h2k hy'_lt, appr_neg_one]
  rw [tildeU_eq_tildeUNat_of_appr (-1 : ℤ_[2]) (q := (x, ⟨-(z : ℤ), hz⟩)) hx_le (by simpa) happr,
    tildeUNat_apply_neg_of_pow_le_lt h2k hy'_lt (by omega) (by omega)]
  exact culam_two_pow_sub_one_eq (by omega) (by omega) hz_le

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness for `\label{fractal}`: `tildeU` is continuous at `-1 : ℤ_[2]`. -/
theorem continuousAt_tildeU_neg_one : ContinuousAt tildeU (-1 : ℤ_[2]) :=
  continuousAt_tildeU neg_one_not_mem_range_natCast

/-- Concrete sample evaluations of the Sierpinski gasket `tildeU (-1)` at `(0, -1)`, `(0, -2)`,
and `(1, -3)`. -/
theorem tildeU_neg_one_samples :
    tildeU (-1 : ℤ_[2]) (0, ⟨-1, by decide⟩) = 1 ∧
      tildeU (-1 : ℤ_[2]) (0, ⟨-2, by decide⟩) = 2 ∧
      tildeU (-1 : ℤ_[2]) (1, ⟨-3, by decide⟩) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using tildeU_neg_one_apply (x := 0) (z := 1) (by decide)
  · simpa using tildeU_neg_one_apply (x := 0) (z := 2) (by decide)
  · have h3 : tildeU (-1 : ℤ_[2]) (1, ⟨-3, by decide⟩) =
        if (1 : ℕ) = 3 - 1 then 1 else if Odd ((3 - 1).choose 1) then 2 else 0 :=
      tildeU_neg_one_apply (x := 1) (z := 3) (by decide)
    rw [h3]
    simp only [Nat.odd_iff]
    decide

end Papers.arxiv_2211_14229
