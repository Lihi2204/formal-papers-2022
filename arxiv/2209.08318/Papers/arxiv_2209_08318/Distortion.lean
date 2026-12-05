module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Hiroki Takahasi, "Hausdorff
   dimension of sets with restricted, slowly growing partial quotients in semi-regular continued
   fractions", arXiv:2209.08318, https://arxiv.org/abs/2209.08318. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Conformal.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2209_08318.SemiRegularCF

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue

/-!
# C² Conformal Extensions and Bounded Distortion for SRCF Branches

Formalizes Section 2.3 (Section `BD`, Lemma `conf`, and Lemma `BDP`) of Nakajima and Takahasi
(`arXiv:2209.08318`), constructing explicit $C^2$ conformal extensions of all semi-regular
continued fraction inverse branches onto $\tilde{X} = (-1/5, 5/4)$ and proving the bounded
distortion property on words with partial quotients $\ge 3$. All declarations live in
`namespace Papers.arxiv_2209_08318` under the standard Lean axioms.
-/

namespace Papers.arxiv_2209_08318
open Filter Topology
open scoped ContDiff
public section

/-! ### Extended Domain `\tilde X = (-1/5, 5/4)` and `C²` Extensions -/

/-- The open extension domain `(-1/5, 5/4)` containing `[0, 1]`. -/
noncomputable def extDomain : Set ℝ := Set.Ioo (-1 / 5 : ℝ) (5 / 4)
theorem extDomain_def : extDomain = Set.Ioo (-1 / 5 : ℝ) (5 / 4) := by rfl
@[simp] theorem mem_extDomain_iff (x : ℝ) : x ∈ extDomain ↔ (-1 / 5 : ℝ) < x ∧ x < 5 / 4 := by rfl
theorem Icc_subset_extDomain : Set.Icc (0 : ℝ) 1 ⊆ extDomain := fun _ hx ↦
  ⟨by linarith [hx.1], by linarith [hx.2]⟩
theorem isOpen_extDomain : IsOpen extDomain := isOpen_Ioo
theorem convex_extDomain : Convex ℝ extDomain := convex_Ioo _ _
theorem isConnected_extDomain : IsConnected extDomain := isConnected_Ioo (by norm_num)
theorem isBounded_extDomain : Bornology.IsBounded extDomain := Metric.isBounded_Ioo _ _

/-- Explicit `C²` extension of `φ_{s, i}` onto `extDomain = (-1/5, 5/4)`. -/
noncomputable def srcfExtBranch (s : ℤ) (i : ℕ) (x : ℝ) : ℝ :=
  if s = -1 ∧ i = 2 then
    if x ≤ 1 then 1 / (2 - x) else 1 + (x - 1) + (x - 1) ^ 2 - 6 * (x - 1) ^ 3
  else srcfBranch s i x
theorem srcfExtBranch_def : srcfExtBranch = fun (s : ℤ) (i : ℕ) (x : ℝ) ↦
    if s = -1 ∧ i = 2 then
      if x ≤ 1 then 1 / (2 - x) else 1 + (x - 1) + (x - 1) ^ 2 - 6 * (x - 1) ^ 3
    else srcfBranch s i x := by rfl
theorem srcfExtBranch_neg_one_two (x : ℝ) : srcfExtBranch (-1) 2 x =
    if x ≤ 1 then 1 / (2 - x) else 1 + (x - 1) + (x - 1) ^ 2 - 6 * (x - 1) ^ 3 := by
  simp [srcfExtBranch]
theorem srcfExtBranch_eq_srcfBranch_of_ne {s : ℤ} {i : ℕ} (h : ¬ (s = -1 ∧ i = 2)) (x : ℝ) :
    srcfExtBranch s i x = srcfBranch s i x := by simp [srcfExtBranch, h]
theorem srcfExtBranch_eqOn_Icc (s : ℤ) (i : ℕ) :
    Set.EqOn (srcfExtBranch s i) (srcfBranch s i) (Set.Icc 0 1) := fun x hx ↦ by
  by_cases h : s = -1 ∧ i = 2
  · rcases h with ⟨rfl, rfl⟩; rw [srcfExtBranch_neg_one_two, srcfBranch_eq_one_div]
    split_ifs with h1 <;> [norm_num [sub_eq_add_neg]; exact absurd hx.2 h1]
  · exact srcfExtBranch_eq_srcfBranch_of_ne h x

/-- Composition of extended SRCF branches `srcfExtBranch`. -/
noncomputable def srcfExtWordMap (σ : ℕ → ℤ) (a : ℕ → ℕ) : ℕ → ℝ → ℝ
  | 0, x => x | n + 1, x => srcfExtWordMap σ a n (srcfExtBranch (σ n) (a n) x)
@[simp] theorem srcfExtWordMap_zero (σ : ℕ → ℤ) (a : ℕ → ℕ) (x : ℝ) :
    srcfExtWordMap σ a 0 x = x := by rfl
theorem srcfExtWordMap_succ (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    srcfExtWordMap σ a (n + 1) x = srcfExtWordMap σ a n (srcfExtBranch (σ n) (a n) x) := by rfl
theorem srcfExtWordMap_succ_left (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    srcfExtWordMap σ a (n + 1) x = srcfExtBranch (σ 0) (a 0)
      (srcfExtWordMap (fun k ↦ σ (k + 1)) (fun k ↦ a (k + 1)) n x) :=
  Nat.rec (fun _ ↦ rfl) (fun _ ih x ↦ by rw [srcfExtWordMap_succ, ih]; rfl) n x
theorem srcfExtWordMap_eq_srcfWordMap_on_Icc {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    Set.EqOn (srcfExtWordMap σ a n) (srcfWordMap σ a n) (Set.Icc 0 1) := by
  induction n with
  | zero => intro x _; rw [srcfExtWordMap_zero, srcfWordMap_zero]
  | succ n ih =>
    intro x hx; rw [srcfExtWordMap_succ, srcfWordMap_succ, srcfExtBranch_eqOn_Icc (σ n) (a n) hx]
    exact ih (srcfBranch_mapsTo_Icc (isSignSeq_iff _ |>.1 hσ n)
      (isAdmissibleSeq_iff _ _ |>.1 ha n) hx)
theorem srcfExtWordMap_eq_srcfWordMap_of_ge_three {σ : ℕ → ℤ} {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j < n, 3 ≤ a j) : srcfExtWordMap σ a n = srcfWordMap σ a n := by
  induction n with
  | zero => ext x; rw [srcfExtWordMap_zero, srcfWordMap_zero]
  | succ n ih =>
    ext x; rw [srcfExtWordMap_succ, srcfWordMap_succ,
      ih (fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)),
      srcfExtBranch_eq_srcfBranch_of_ne (fun h ↦ by have := ha n (Nat.lt_succ_self n); omega)]

/-! ### Derivatives, Regularity, and Geometry of `srcfExtBranch` (Lemma `\label{conf}`) -/

private noncomputable def negTwoDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 then ((2 - x) ^ 2)⁻¹ else 1 + 2 * (x - 1) - 18 * (x - 1) ^ 2
private noncomputable def negTwoDeriv2 (x : ℝ) : ℝ :=
  if x ≤ 1 then 2 * ((2 - x) ^ 3)⁻¹ else 2 - 36 * (x - 1)

private lemma piecewise_hasDerivAt {f₁ f₂ f'₁ f'₂ : ℝ → ℝ} {x : ℝ}
    (h1 : ∀ y ≤ 1, HasDerivAt f₁ (f'₁ y) y) (h2 : ∀ y ≥ 1, HasDerivAt f₂ (f'₂ y) y)
    (hval : f₂ 1 = f₁ 1) (hder : f'₁ 1 = f'₂ 1) :
    HasDerivAt (fun y ↦ if y ≤ 1 then f₁ y else f₂ y)
      (if x ≤ 1 then f'₁ x else f'₂ x) x := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact (h1 x hlt.le).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hlt] with y hy; exact ite_eq_left_iff.mpr fun h ↦ absurd hy.le h)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hL : HasDerivWithinAt (fun y ↦ if y ≤ 1 then f₁ y else f₂ y) (f'₁ 1) (Set.Iic 1) 1 :=
      (h1 1 le_rfl).hasDerivWithinAt.congr
        (fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h) (by simp)
    have hR : HasDerivWithinAt (fun y ↦ if y ≤ 1 then f₁ y else f₂ y) (f'₁ 1) (Set.Ici 1) 1 := by
      rw [hder]
      exact (h2 1 le_rfl).hasDerivWithinAt.congr
        (fun y hy ↦ by split_ifs with h <;> [rw [le_antisymm h hy, hval]; rfl]) (by simp [hval])
    exact hasDerivWithinAt_univ.1 ((Set.Iic_union_Ici (a := (1 : ℝ))) ▸ hL.union hR)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    exact (h2 x hgt.le).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy))

private lemma negTwo_hasDerivAt {x : ℝ} (_hx : x < 2) :
    HasDerivAt (srcfExtBranch (-1) 2) (negTwoDeriv x) x := by
  have hL : ∀ y ≤ 1, HasDerivAt (fun z : ℝ ↦ 1 / (2 - z)) (((2 - y) ^ 2)⁻¹) y := fun y hy ↦ by
    have h := (hasDerivAt_const y (1 : ℝ)).fun_div
      ((hasDerivAt_const y (2 : ℝ)).fun_sub (hasDerivAt_id' y)) (by linarith)
    exact h.congr_deriv (by simp [div_eq_inv_mul])
  have hR : ∀ y ≥ 1, HasDerivAt (fun z : ℝ ↦ 1 + (z - 1) + (z - 1) ^ 2 - 6 * (z - 1) ^ 3)
      (1 + 2 * (y - 1) - 18 * (y - 1) ^ 2) y := fun y _ ↦ by
    have ht : HasDerivAt (fun z : ℝ ↦ z - 1) 1 y :=
      ((hasDerivAt_id' y).fun_sub (hasDerivAt_const y 1)).congr_deriv (by norm_num)
    have ht2 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2) (2 * (y - 1)) y :=
      ((ht.fun_mul ht).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by ring)).congr_deriv (by ring)
    have ht3 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 3) (3 * (y - 1) ^ 2) y :=
      ((ht.fun_mul ht2).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by ring)).congr_deriv (by ring)
    exact ((((hasDerivAt_const y 1).fun_add ht).fun_add ht2).fun_sub
      (ht3.const_mul 6)).congr_deriv (by ring)
  have hpw := piecewise_hasDerivAt (x := x) hL hR (by norm_num) (by norm_num)
  exact hpw.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (srcfExtBranch_neg_one_two y).symm)

private lemma negTwoDeriv_hasDerivAt {x : ℝ} (_hx : x < 2) :
    HasDerivAt negTwoDeriv (negTwoDeriv2 x) x := by
  have hL : ∀ y ≤ 1, HasDerivAt (fun z : ℝ ↦ ((2 - z) ^ 2)⁻¹) (2 * ((2 - y) ^ 3)⁻¹) y :=
    fun y hy ↦ by
      have h2 := (hasDerivAt_const y (2 : ℝ)).fun_sub (hasDerivAt_id' y)
      have hsq : HasDerivAt (fun z : ℝ ↦ (2 - z) ^ 2) (-2 * (2 - y)) y :=
        ((h2.fun_mul h2).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by ring)).congr_deriv (by ring)
      have h := (hasDerivAt_const y (1 : ℝ)).fun_div hsq
        (pow_ne_zero 2 (show 2 - y ≠ 0 by linarith))
      refine (h.congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [one_div])).congr_deriv ?_
      have hne : 2 - y ≠ 0 := by linarith
      field_simp [hne]; ring
  have hR : ∀ y ≥ 1, HasDerivAt (fun z : ℝ ↦ 1 + 2 * (z - 1) - 18 * (z - 1) ^ 2)
      (2 - 36 * (y - 1)) y := fun y _ ↦ by
    have ht : HasDerivAt (fun z : ℝ ↦ z - 1) 1 y :=
      ((hasDerivAt_id' y).fun_sub (hasDerivAt_const y 1)).congr_deriv (by norm_num)
    have ht2 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2) (2 * (y - 1)) y :=
      ((ht.fun_mul ht).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by ring)).congr_deriv (by ring)
    exact (((hasDerivAt_const y 1).fun_add (ht.const_mul 2)).fun_sub
      (ht2.const_mul 18)).congr_deriv (by ring)
  exact piecewise_hasDerivAt hL hR (by norm_num) (by norm_num)

private lemma negTwoDeriv2_continuousAt {x : ℝ} (_hx : x < 2) : ContinuousAt negTwoDeriv2 x := by
  have h1 : ∀ y ≤ 1, ContinuousAt (fun z : ℝ ↦ 2 * ((2 - z) ^ 3)⁻¹) y := fun y hy ↦
    ContinuousAt.mul continuousAt_const
      (((continuousAt_const.sub continuousAt_id).pow 3).inv₀
        (pow_ne_zero 3 (show 2 - y ≠ 0 by linarith)))
  have h2 : ∀ y ≥ 1, ContinuousAt (fun z : ℝ ↦ 2 - 36 * (z - 1)) y := fun _ _ ↦
    continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · refine (h1 x hlt.le).congr (by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hy.le h).symm)
  · have hL : ContinuousWithinAt negTwoDeriv2 (Set.Iic 1) 1 :=
      (h1 1 le_rfl).continuousWithinAt.congr
        (fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h) (by simp [negTwoDeriv2])
    have hR : ContinuousWithinAt negTwoDeriv2 (Set.Ici 1) 1 :=
      (h2 1 le_rfl).continuousWithinAt.congr
        (fun y hy ↦ by
          dsimp only [negTwoDeriv2]
          rcases lt_or_eq_of_le (Set.mem_Ici.mp hy) with hlt | rfl
          · rw [ite_eq_right (not_le.mpr hlt)]
          · norm_num)
        (by simp [negTwoDeriv2]; norm_num)
    exact (continuousWithinAt_univ _ _).1 ((Set.Iic_union_Ici (a := (1 : ℝ))) ▸ hL.union hR)
  · refine (h2 x hgt.le).congr (by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy)).symm)

private lemma abs_cast_sign {s : ℤ} (hs : s = 1 ∨ s = -1) : |(s : ℝ)| = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private lemma admissible_of_three_le {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1) (hi : 3 ≤ i) :
    IsAdmissibleStep s i := by
  rcases hs with rfl | rfl <;> [exact (isAdmissibleStep_one_iff i).2 (by omega);
    exact (isAdmissibleStep_neg_one_iff i).2 (by omega)]

private lemma denom_pos_of_mem_Icc {s : ℤ} {i : ℕ} {x : ℝ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) (hns : ¬ (s = -1 ∧ i = 2))
    (hx : x ∈ Set.Icc (-1 / 5 : ℝ) (5 / 4)) : 0 < (i : ℝ) + (s : ℝ) * x := by
  rcases hs with rfl | rfl
  · have : (1 : ℝ) ≤ i := mod_cast (isAdmissibleStep_one_iff i).1 hi; simp; linarith [hx.1]
  · have := (isAdmissibleStep_neg_one_iff i).1 hi
    have : (3 : ℝ) ≤ i := mod_cast (by omega : 3 ≤ i); simp; linarith [hx.2]

private lemma srcfBranch_hasDerivAt {s : ℤ} {i : ℕ} {x : ℝ}
    (hd : (i : ℝ) + (s : ℝ) * x ≠ 0) :
    HasDerivAt (srcfBranch s i) (-(s : ℝ) / ((i : ℝ) + (s : ℝ) * x) ^ 2) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).fun_div
    ((hasDerivAt_const x (i : ℝ)).fun_add ((hasDerivAt_id' x).const_mul (s : ℝ))) hd
  exact (h.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ srcfBranch_eq_one_div s i y)).congr_deriv (by ring)

private lemma srcfExtBranch_deriv_pos_on_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (-1 / 5 : ℝ) (5 / 4)) :
    (25 / 121 : ℝ) ≤ negTwoDeriv x ∧ negTwoDeriv x ≤ 2 := by
  simp only [negTwoDeriv]; split_ifs with h
  · have h1 : (1 : ℝ) ≤ 2 - x := by linarith [hx.2]
    have h2 : 2 - x ≤ 11 / 5 := by linarith [hx.1]
    exact ⟨by rw [show (25 / 121 : ℝ) = ((11 / 5 : ℝ) ^ 2)⁻¹ by norm_num]
              exact inv_anti₀ (by positivity) (by nlinarith),
      (inv_le_one_of_one_le₀ (by nlinarith)).trans (by norm_num)⟩
  · have h1 : (0 : ℝ) < x - 1 := by linarith
    have h2 : x - 1 ≤ 1 / 4 := by linarith [hx.2]
    have hid : 1 + 2 * (x - 1) - 18 * (x - 1) ^ 2 =
        3 / 8 + (1 / 4 - (x - 1)) * (18 * (x - 1) + 5 / 2) := by ring
    exact ⟨by nlinarith, by nlinarith⟩

private lemma srcfExtBranch_hasDerivAt {s : ℤ} {i : ℕ} {x : ℝ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) (hx : x ∈ Set.Icc (-1 / 5 : ℝ) (5 / 4)) :
    DifferentiableAt ℝ (srcfExtBranch s i) x ∧
      (¬ (s = -1 ∧ i = 2) → deriv (srcfExtBranch s i) x =
        -(s : ℝ) / ((i : ℝ) + (s : ℝ) * x) ^ 2) ∧
      (s = -1 ∧ i = 2 → deriv (srcfExtBranch s i) x = negTwoDeriv x) := by
  by_cases h : s = -1 ∧ i = 2
  · rcases h with ⟨rfl, rfl⟩
    have hd := negTwo_hasDerivAt (by linarith [hx.2] : x < 2)
    exact ⟨hd.differentiableAt, fun hne ↦ absurd ⟨rfl, rfl⟩ hne, fun _ ↦ hd.deriv⟩
  · have hden := (denom_pos_of_mem_Icc hs hi h hx).ne'
    have hd := (srcfBranch_hasDerivAt hden).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (srcfExtBranch_eq_srcfBranch_of_ne h))
    exact ⟨hd.differentiableAt, fun _ ↦ hd.deriv, fun hc ↦ absurd hc h⟩

private lemma abs_deriv_srcfExtBranch_of_ne {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) (h : ¬ (s = -1 ∧ i = 2)) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 / 5 : ℝ) (5 / 4)) :
    |deriv (srcfExtBranch s i) x| = (((i : ℝ) + (s : ℝ) * x) ^ 2)⁻¹ := by
  rw [(srcfExtBranch_hasDerivAt hs hi hx).2.1 h, abs_div, abs_neg, abs_cast_sign hs,
    abs_sq, one_div]

theorem srcfExtBranch_deriv_ne_zero {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) {x : ℝ} (hx : x ∈ extDomain) :
    deriv (srcfExtBranch s i) x ≠ 0 := by
  have hx' : x ∈ Set.Icc (-1 / 5 : ℝ) (5 / 4) := ⟨hx.1.le, hx.2.le⟩
  by_cases h : s = -1 ∧ i = 2
  · rw [(srcfExtBranch_hasDerivAt hs hi hx').2.2 h]
    linarith [(srcfExtBranch_deriv_pos_on_Icc hx').1]
  · rw [(srcfExtBranch_hasDerivAt hs hi hx').2.1 h]
    have hden := (denom_pos_of_mem_Icc hs hi h hx').ne'
    rcases hs with rfl | rfl <;> positivity

theorem srcfExtBranch_strictAntiOn_Icc {i : ℕ} (hi : 1 ≤ i) :
    StrictAntiOn (srcfExtBranch 1 i) (Set.Icc (-1 / 5 : ℝ) (5 / 4)) := fun x hx y hy hxy ↦ by
  have h1 : (0 : ℝ) < (i : ℝ) + x := by have : (1 : ℝ) ≤ i := mod_cast hi; linarith [hx.1]
  rw [srcfExtBranch_eq_srcfBranch_of_ne (by omega),
    srcfExtBranch_eq_srcfBranch_of_ne (by omega), srcfBranch_eq_one_div, srcfBranch_eq_one_div]
  exact one_div_lt_one_div_of_lt (by simpa using h1) (by simp; linarith)

theorem srcfExtBranch_strictMonoOn_Icc {i : ℕ} (hi : 2 ≤ i) :
    StrictMonoOn (srcfExtBranch (-1) i) (Set.Icc (-1 / 5 : ℝ) (5 / 4)) := by
  by_cases hi2 : i = 2
  · subst hi2
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx ↦ (srcfExtBranch_hasDerivAt (Or.inr rfl)
        ((isAdmissibleStep_neg_one_iff 2).2 le_rfl) hx).1.continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx' : x ∈ Set.Icc (-1 / 5 : ℝ) (5 / 4) := ⟨hx.1.le, hx.2.le⟩
    rw [(srcfExtBranch_hasDerivAt (Or.inr rfl)
      ((isAdmissibleStep_neg_one_iff 2).2 le_rfl) hx').2.2 ⟨rfl, rfl⟩]
    linarith [(srcfExtBranch_deriv_pos_on_Icc hx').1]
  · intro x hx y hy hxy
    rw [srcfExtBranch_eq_srcfBranch_of_ne (by omega),
      srcfExtBranch_eq_srcfBranch_of_ne (by omega), srcfBranch_eq_one_div, srcfBranch_eq_one_div]
    have : (3 : ℝ) ≤ i := mod_cast (by omega : 3 ≤ i)
    exact one_div_lt_one_div_of_lt (by simp; linarith [hy.2]) (by simp; linarith)

theorem srcfExtBranch_injOn_extDomain {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) : Set.InjOn (srcfExtBranch s i) extDomain := by
  have hsub : extDomain ⊆ Set.Icc (-1 / 5 : ℝ) (5 / 4) := fun _ h ↦ ⟨h.1.le, h.2.le⟩
  rcases hs with rfl | rfl
  · exact ((srcfExtBranch_strictAntiOn_Icc ((isAdmissibleStep_one_iff i).1 hi)).mono hsub).injOn
  · exact ((srcfExtBranch_strictMonoOn_Icc
      ((isAdmissibleStep_neg_one_iff i).1 hi)).mono hsub).injOn

private lemma srcfExtBranch_image_extDomain {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) : ∃ a b : ℝ, (-1 / 5 : ℝ) ≤ a ∧ a < b ∧ b ≤ 5 / 4 ∧
      srcfExtBranch s i '' extDomain = Set.Ioo a b := by
  have hcont : ContinuousOn (srcfExtBranch s i) (Set.Icc (-1 / 5 : ℝ) (5 / 4)) := fun x hx ↦
    (srcfExtBranch_hasDerivAt hs hi hx).1.continuousAt.continuousWithinAt
  rcases hs with rfl | rfl
  · have hi1 := (isAdmissibleStep_one_iff i).1 hi
    have hanti := srcfExtBranch_strictAntiOn_Icc hi1
    have hiR : (1 : ℝ) ≤ i := mod_cast hi1
    refine ⟨srcfExtBranch 1 i (5 / 4), srcfExtBranch 1 i (-1 / 5), ?_, ?_, ?_,
      hcont.image_Ioo_of_strictAntiOn (by norm_num) hanti⟩
    · rw [srcfExtBranch_eq_srcfBranch_of_ne (by omega), srcfBranch_eq_one_div]
      have : (0 : ℝ) ≤ 1 / ((i : ℝ) + (1 : ℤ) * (5 / 4)) := by positivity
      linarith
    · exact hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    · rw [srcfExtBranch_eq_srcfBranch_of_ne (by omega), srcfBranch_eq_one_div,
        show (5 / 4 : ℝ) = (4 / 5 : ℝ)⁻¹ by norm_num, one_div]
      exact inv_anti₀ (by norm_num) (by simp; linarith)
  · have hi2 := (isAdmissibleStep_neg_one_iff i).1 hi
    have hmono := srcfExtBranch_strictMonoOn_Icc hi2
    refine ⟨srcfExtBranch (-1) i (-1 / 5), srcfExtBranch (-1) i (5 / 4), ?_, ?_, ?_,
      hcont.image_Ioo_of_strictMonoOn (by norm_num) hmono⟩
    · by_cases heq : i = 2
      · subst heq; rw [srcfExtBranch_neg_one_two]; norm_num
      · rw [srcfExtBranch_eq_srcfBranch_of_ne (by omega), srcfBranch_eq_one_div]
        have : (3 : ℝ) ≤ i := mod_cast (by omega : 3 ≤ i)
        have : (0 : ℝ) ≤ 1 / ((i : ℝ) + (-1 : ℤ) * (-1 / 5)) := by positivity
        linarith
    · exact hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    · by_cases heq : i = 2
      · subst heq; rw [srcfExtBranch_neg_one_two]; norm_num
      · rw [srcfExtBranch_eq_srcfBranch_of_ne (by omega), srcfBranch_eq_one_div]
        have : (3 : ℝ) ≤ i := mod_cast (by omega : 3 ≤ i)
        have h1 : (1 : ℝ) ≤ (i : ℝ) + (-1 : ℤ) * (5 / 4) := by simp; linarith
        exact (div_le_one (by positivity)).2 h1 |>.trans (by norm_num)

theorem srcfExtBranch_mapsTo_extDomain {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) : Set.MapsTo (srcfExtBranch s i) extDomain extDomain := by
  obtain ⟨a, b, ha, _, hb, him⟩ := srcfExtBranch_image_extDomain hs hi
  intro x hx
  have hmem : srcfExtBranch s i x ∈ Set.Ioo a b := him ▸ ⟨x, hx, rfl⟩
  exact ⟨lt_of_le_of_lt ha hmem.1, lt_of_lt_of_le hmem.2 hb⟩

theorem srcfExtBranch_isOpen_image_extDomain {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) : IsOpen (srcfExtBranch s i '' extDomain) := by
  obtain ⟨a, b, _, _, _, him⟩ := srcfExtBranch_image_extDomain hs hi
  rw [him]; exact isOpen_Ioo

private lemma contDiffOn_two_of_hasDerivAt {f : ℝ → ℝ} (f' f'' : ℝ → ℝ) {s : Set ℝ}
    (hs : IsOpen s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ s, HasDerivAt f' (f'' x) x) (hf'' : ∀ x ∈ s, ContinuousAt f'' x) :
    ContDiffOn ℝ 2 f s := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  have hdeq : ∀ x ∈ s, deriv f =ᶠ[𝓝 x] f' := fun x hx ↦ by
    filter_upwards [hs.mem_nhds hx] with y hy; exact (hf y hy).deriv
  refine ⟨fun x hx ↦ ((hf' x hx).differentiableAt.congr_of_eventuallyEq
    (hdeq x hx)).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]; intro x hx
  have hdeq2 : deriv (deriv f) =ᶠ[𝓝 x] f'' := by
    filter_upwards [hs.mem_nhds hx] with y hy
    rw [(hdeq y hy).deriv_eq, (hf' y hy).deriv]
  exact ((hf'' x hx).congr_of_eventuallyEq hdeq2).continuousWithinAt

theorem srcfExtBranch_contDiffOn_two {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) : ContDiffOn ℝ 2 (srcfExtBranch s i) extDomain := by
  by_cases h : s = -1 ∧ i = 2
  · rcases h with ⟨rfl, rfl⟩
    exact contDiffOn_two_of_hasDerivAt negTwoDeriv negTwoDeriv2 isOpen_extDomain
      (fun x hx ↦ negTwo_hasDerivAt (by linarith [hx.2]))
      (fun x hx ↦ negTwoDeriv_hasDerivAt (by linarith [hx.2]))
      (fun x hx ↦ negTwoDeriv2_continuousAt (by linarith [hx.2]))
  · have hden : ∀ x ∈ extDomain, (i : ℝ) + (s : ℝ) * x ≠ 0 := fun x hx ↦
      (denom_pos_of_mem_Icc hs hi h ⟨hx.1.le, hx.2.le⟩).ne'
    let f' : ℝ → ℝ := fun y ↦ -(s : ℝ) / ((i : ℝ) + (s : ℝ) * y) ^ 2
    let f'' : ℝ → ℝ := fun y ↦ 2 * (s : ℝ) ^ 2 / ((i : ℝ) + (s : ℝ) * y) ^ 3
    refine contDiffOn_two_of_hasDerivAt f' f'' isOpen_extDomain (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)
    · exact (srcfBranch_hasDerivAt (hden x hx)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (srcfExtBranch_eq_srcfBranch_of_ne h))
    · have hl := (hasDerivAt_const x (i : ℝ)).fun_add ((hasDerivAt_id' x).const_mul (s : ℝ))
      have hb := (hasDerivAt_const x (-(s : ℝ))).fun_div (hl.fun_mul hl)
        (pow_ne_zero 2 (hden x hx) |> fun hp ↦ by simpa [sq] using hp)
      convert hb using 1
      · ext y; dsimp only [f']; ring
      · dsimp only [f'']; field_simp [hden x hx]; ring
    · exact continuousAt_const.div
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 3)
        (pow_ne_zero 3 (hden x hx))

theorem srcfExtBranch_conformalAt_extDomain {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) {x : ℝ} (hx : x ∈ extDomain) :
    ConformalAt (srcfExtBranch s i) x := by
  have hd := (srcfExtBranch_hasDerivAt hs hi ⟨hx.1.le, hx.2.le⟩).1.hasDerivAt
  rw [conformalAt_iff_isConformalMap_fderiv, hd.hasFDerivAt.fderiv,
    show ContinuousLinearMap.toSpanSingleton ℝ (deriv (srcfExtBranch s i) x) =
      deriv (srcfExtBranch s i) x • ContinuousLinearMap.id ℝ ℝ by ext; simp]
  exact isConformalMap_const_smul (srcfExtBranch_deriv_ne_zero hs hi hx)

theorem srcfExtBranch_deriv_pos_bound {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) : ∃ c M : ℝ, 0 < c ∧
      ∀ x ∈ extDomain, c ≤ |deriv (srcfExtBranch s i) x| ∧ |deriv (srcfExtBranch s i) x| ≤ M := by
  by_cases h : s = -1 ∧ i = 2
  · refine ⟨25 / 121, 2, by norm_num, fun x hx ↦ ?_⟩
    have hx' : x ∈ Set.Icc (-1 / 5 : ℝ) (5 / 4) := ⟨hx.1.le, hx.2.le⟩
    rw [(srcfExtBranch_hasDerivAt hs hi hx').2.2 h]
    have hb := srcfExtBranch_deriv_pos_on_Icc hx'
    rw [abs_of_pos (by linarith [hb.1])]; exact hb
  · refine ⟨(((i : ℝ) + 5 / 4) ^ 2)⁻¹, 25 / 16, by positivity, fun x hx ↦ ?_⟩
    rw [abs_deriv_srcfExtBranch_of_ne hs hi h ⟨hx.1.le, hx.2.le⟩]
    have hlow : (4 / 5 : ℝ) ≤ (i : ℝ) + (s : ℝ) * x := by
      rcases hs with rfl | rfl
      · have : (1 : ℝ) ≤ i := mod_cast (isAdmissibleStep_one_iff i).1 hi; simp; linarith [hx.1]
      · have := (isAdmissibleStep_neg_one_iff i).1 hi
        have : (3 : ℝ) ≤ i := mod_cast (by omega : 3 ≤ i); simp; linarith [hx.2]
    have hup : (i : ℝ) + (s : ℝ) * x ≤ (i : ℝ) + 5 / 4 := by
      rcases hs with rfl | rfl <;> simp <;> linarith [hx.1, hx.2]
    exact ⟨inv_anti₀ (by positivity) (by nlinarith),
      by rw [show (25 / 16 : ℝ) = ((4 / 5 : ℝ) ^ 2)⁻¹ by norm_num]
         exact inv_anti₀ (by positivity) (by nlinarith)⟩

theorem abs_deriv_srcfExtBranch_Icc_le_one {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |deriv (srcfExtBranch s i) x| ≤ 1 := by
  have hx' := Icc_subset_extDomain hx
  by_cases h : s = -1 ∧ i = 2
  · rw [(srcfExtBranch_hasDerivAt hs hi ⟨hx'.1.le, hx'.2.le⟩).2.2 h]
    simp only [negTwoDeriv, ite_eq_left_iff.mpr fun hc ↦ absurd hx.2 hc, abs_inv]
    exact inv_le_one_of_one_le₀ (by rw [abs_of_nonneg (by positivity)]; nlinarith [hx.2])
  · rw [abs_deriv_srcfExtBranch_of_ne hs hi h ⟨hx'.1.le, hx'.2.le⟩]
    have hden : (1 : ℝ) ≤ (i : ℝ) + (s : ℝ) * x := by
      rcases hs with rfl | rfl
      · have : (1 : ℝ) ≤ i := mod_cast (isAdmissibleStep_one_iff i).1 hi; simp; linarith [hx.1]
      · have := (isAdmissibleStep_neg_one_iff i).1 hi
        have : (3 : ℝ) ≤ i := mod_cast (by omega : 3 ≤ i); simp; linarith [hx.2]
    exact inv_le_one_of_one_le₀ (by nlinarith)

theorem abs_deriv_srcfExtBranch_le_half {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : 3 ≤ i) {x : ℝ} (hx : x ∈ extDomain) : |deriv (srcfExtBranch s i) x| ≤ 1 / 2 := by
  rw [abs_deriv_srcfExtBranch_of_ne hs (admissible_of_three_le hs hi) (by omega)
    ⟨hx.1.le, hx.2.le⟩, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
  have hden : (7 / 4 : ℝ) ≤ (i : ℝ) + (s : ℝ) * x := by
    have : (3 : ℝ) ≤ i := mod_cast hi; rcases hs with rfl | rfl <;> simp <;> linarith [hx.1, hx.2]
  exact inv_anti₀ (by norm_num) (by nlinarith)

theorem abs_deriv_srcfExtBranch_Icc_le_quarter {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : 3 ≤ i) {x : ℝ} (hx : x ∈ Set.Icc 0 1) : |deriv (srcfExtBranch s i) x| ≤ 1 / 4 := by
  have hx' := Icc_subset_extDomain hx
  rw [abs_deriv_srcfExtBranch_of_ne hs (admissible_of_three_le hs hi) (by omega)
    ⟨hx'.1.le, hx'.2.le⟩, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
  have hden : (2 : ℝ) ≤ (i : ℝ) + (s : ℝ) * x := by
    have : (3 : ℝ) ≤ i := mod_cast hi; rcases hs with rfl | rfl <;> simp <;> linarith [hx.1, hx.2]
  exact inv_anti₀ (by norm_num) (by nlinarith)

theorem abs_deriv_srcfBranch_zero {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) : |deriv (srcfExtBranch s i) 0| = 1 / (i : ℝ) ^ 2 := by
  have hx0 : (0 : ℝ) ∈ Set.Icc (-1 / 5 : ℝ) (5 / 4) := ⟨by norm_num, by norm_num⟩
  by_cases h : s = -1 ∧ i = 2
  · rcases h with ⟨rfl, rfl⟩
    rw [(srcfExtBranch_hasDerivAt hs hi hx0).2.2 ⟨rfl, rfl⟩]; simp [negTwoDeriv]
  · rw [abs_deriv_srcfExtBranch_of_ne hs hi h hx0]; simp [one_div]

/-! ### Bounded Distortion Property for Digits `≥ 3` (Lemma `\label{BDP}`) -/

/-- Explicit bounded distortion constant `exp (2 * (8 / 7) * (29 / 20))` for digits `≥ 3`. -/
noncomputable def bdpConst : ℝ := Real.exp (2 * (8 / 7 : ℝ) * (29 / 20))
theorem bdpConst_def : bdpConst = Real.exp (2 * (8 / 7 : ℝ) * (29 / 20)) := by rfl
theorem one_le_bdpConst : 1 ≤ bdpConst :=
  by rw [bdpConst_def]; exact Real.one_le_exp (by norm_num)

private lemma log_abs_deriv_branch_sub_le {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1) (hi : 3 ≤ i)
    {u v : ℝ} (hu : u ∈ extDomain) (hv : v ∈ extDomain) :
    Real.log |deriv (srcfBranch s i) u| - Real.log |deriv (srcfBranch s i) v| ≤
      (8 / 7 : ℝ) * |u - v| := by
  have hadm := admissible_of_three_le hs hi
  have hne : ¬ (s = -1 ∧ i = 2) := by omega
  have hden (z : ℝ) (hz : z ∈ extDomain) : (7 / 4 : ℝ) ≤ (i : ℝ) + (s : ℝ) * z := by
    have : (3 : ℝ) ≤ i := mod_cast hi; rcases hs with rfl | rfl <;> simp <;> linarith [hz.1, hz.2]
  have hlog (z : ℝ) (hz : z ∈ extDomain) :
      Real.log |deriv (srcfBranch s i) z| = -2 * Real.log ((i : ℝ) + (s : ℝ) * z) := by
    rw [show srcfBranch s i = srcfExtBranch s i from
      (funext (srcfExtBranch_eq_srcfBranch_of_ne hne)).symm,
      abs_deriv_srcfExtBranch_of_ne hs hadm hne ⟨hz.1.le, hz.2.le⟩,
      Real.log_inv, Real.log_pow, Nat.cast_ofNat]; ring
  let L : ℝ → ℝ := fun z ↦ -2 * Real.log ((i : ℝ) + (s : ℝ) * z)
  have hL : ∀ z ∈ extDomain,
      HasDerivWithinAt L (-2 * ((s : ℝ) / ((i : ℝ) + (s : ℝ) * z))) extDomain z := fun z hz ↦ by
    have hpos : (i : ℝ) + (s : ℝ) * z ≠ 0 := by linarith [hden z hz]
    have hd := ((hasDerivAt_const z (i : ℝ)).fun_add
      ((hasDerivAt_id' z).const_mul (s : ℝ))).log hpos
    exact ((hd.const_mul (-2)).congr_deriv (by ring)).hasDerivWithinAt
  have hbd : ∀ z ∈ extDomain, ‖-2 * ((s : ℝ) / ((i : ℝ) + (s : ℝ) * z))‖ ≤ 8 / 7 := fun z hz ↦ by
    have hz1 := hden z hz
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_cast_sign hs, abs_of_neg (by norm_num),
      abs_of_pos (by linarith), ← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by nlinarith)
  have hmvt := convex_extDomain.norm_image_sub_le_of_norm_hasDerivWithin_le hL hbd hv hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  rw [hlog u hu, hlog v hv]
  exact (le_abs_self _).trans hmvt

private lemma bdp_prefix_aux (k : ℕ) : ∀ (σ : ℕ → ℤ) (a : ℕ → ℕ),
    (∀ j < k, σ j = 1 ∨ σ j = -1) → (∀ j < k, 3 ≤ a j) →
    Set.MapsTo (srcfWordMap σ a k) extDomain extDomain ∧
    (∀ x ∈ extDomain, DifferentiableAt ℝ (srcfWordMap σ a k) x ∧
      deriv (srcfWordMap σ a k) x ≠ 0) ∧
    (∀ x ∈ extDomain, ∀ y ∈ extDomain,
      |srcfWordMap σ a k x - srcfWordMap σ a k y| ≤ (1 / 2 : ℝ) ^ k * |x - y|) ∧
    (∀ x ∈ extDomain, ∀ y ∈ extDomain,
      Real.log |deriv (srcfWordMap σ a k) x| - Real.log |deriv (srcfWordMap σ a k) y| ≤
        (8 / 7 : ℝ) * (2 * (1 - (1 / 2 : ℝ) ^ k)) * |x - y|) := by
  induction k with
  | zero =>
    intro σ a _ _; rw [show srcfWordMap σ a 0 = id from funext (srcfWordMap_zero σ a)]
    exact ⟨fun _ h ↦ h, fun _ _ ↦ ⟨differentiableAt_id, by simp⟩,
      fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  | succ k ih =>
    intro σ a hσ ha
    obtain ⟨hmap', hdiff', hlip', hlog'⟩ := ih (fun j ↦ σ (j + 1)) (fun j ↦ a (j + 1))
      (fun j hj ↦ hσ (j + 1) (Nat.succ_lt_succ hj)) (fun j hj ↦ ha (j + 1) (Nat.succ_lt_succ hj))
    have hs0 := hσ 0 (Nat.zero_lt_succ k); have ha0 : 3 ≤ a 0 := ha 0 (Nat.zero_lt_succ k)
    have hadm0 := admissible_of_three_le hs0 ha0; have hne0 : ¬ (σ 0 = -1 ∧ a 0 = 2) := by omega
    have hcomp : srcfWordMap σ a (k + 1) = srcfExtBranch (σ 0) (a 0) ∘
        srcfWordMap (fun j ↦ σ (j + 1)) (fun j ↦ a (j + 1)) k := by
      ext z; rw [srcfWordMap_succ_left, Function.comp_apply,
        srcfExtBranch_eq_srcfBranch_of_ne hne0]
    refine ⟨fun x hx ↦ hcomp ▸ srcfExtBranch_mapsTo_extDomain hs0 hadm0 (hmap' hx), ?_, ?_, ?_⟩
    · intro x hx; rw [hcomp]; have hT := hdiff' x hx; have hmT := hmap' hx
      have hf := (srcfExtBranch_hasDerivAt hs0 hadm0 ⟨hmT.1.le, hmT.2.le⟩).1
      rw [deriv_comp x hf hT.1]
      exact ⟨hf.comp x hT.1, mul_ne_zero (srcfExtBranch_deriv_ne_zero hs0 hadm0 hmT) hT.2⟩
    · intro x hx y hy; rw [hcomp]
      have hmvt := convex_extDomain.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z (hz : z ∈ extDomain) ↦ (srcfExtBranch_hasDerivAt hs0 hadm0
          ⟨hz.1.le, hz.2.le⟩).1.hasDerivAt.hasDerivWithinAt)
        (fun z hz ↦ by simpa [Real.norm_eq_abs] using abs_deriv_srcfExtBranch_le_half hs0 ha0 hz)
        (hmap' hy) (hmap' hx)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      simpa [pow_succ', mul_assoc] using hmvt.trans
        (mul_le_mul_of_nonneg_left (hlip' x hx y hy) (by norm_num))
    · intro x hx y hy; rw [hcomp]
      have hTx := hdiff' x hx; have hTy := hdiff' y hy
      have hmTx := hmap' hx; have hmTy := hmap' hy
      have hfx := (srcfExtBranch_hasDerivAt hs0 hadm0 ⟨hmTx.1.le, hmTx.2.le⟩).1
      have hfy := (srcfExtBranch_hasDerivAt hs0 hadm0 ⟨hmTy.1.le, hmTy.2.le⟩).1
      rw [deriv_comp x hfx hTx.1, deriv_comp y hfy hTy.1, abs_mul, abs_mul,
        Real.log_mul (abs_ne_zero.2 (srcfExtBranch_deriv_ne_zero hs0 hadm0 hmTx))
          (abs_ne_zero.2 hTx.2),
        Real.log_mul (abs_ne_zero.2 (srcfExtBranch_deriv_ne_zero hs0 hadm0 hmTy))
          (abs_ne_zero.2 hTy.2)]
      have hbr := log_abs_deriv_branch_sub_le hs0 ha0 hmTx hmTy
      rw [← show srcfExtBranch (σ 0) (a 0) = srcfBranch (σ 0) (a 0) from
        funext (srcfExtBranch_eq_srcfBranch_of_ne hne0)] at hbr
      have h1 := add_le_add hbr (hlog' x hx y hy)
      have h2 := mul_le_mul_of_nonneg_left (hlip' x hx y hy) (by norm_num : (0 : ℝ) ≤ 8 / 7)
      have hid : (8 / 7 : ℝ) * ((1 / 2 : ℝ) ^ k * |x - y|) +
          (8 / 7 : ℝ) * (2 * (1 - (1 / 2 : ℝ) ^ k)) * |x - y| =
          (8 / 7 : ℝ) * (2 * (1 - (1 / 2 : ℝ) ^ (k + 1))) * |x - y| := by
        rw [pow_succ']; ring
      linarith

private lemma bdp_of_lt {σ : ℕ → ℤ} {a : ℕ → ℕ} {k : ℕ}
    (hσ : ∀ j < k, σ j = 1 ∨ σ j = -1) (ha : ∀ j < k, 3 ≤ a j)
    {x y : ℝ} (hx : x ∈ extDomain) (hy : y ∈ extDomain) :
    |deriv (srcfWordMap σ a k) x| ≤ bdpConst * |deriv (srcfWordMap σ a k) y| := by
  obtain ⟨_, hdiff, _, hlog⟩ := bdp_prefix_aux k σ a hσ ha
  have hdx := abs_pos.2 (hdiff x hx).2; have hdy := abs_pos.2 (hdiff y hy).2
  have hdist : |x - y| ≤ 29 / 20 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hpow : 2 * (1 - (1 / 2 : ℝ) ^ k) ≤ 2 :=
    by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hmul : (8 / 7 : ℝ) * (2 * (1 - (1 / 2 : ℝ) ^ k)) * |x - y| ≤ 2 * (8 / 7 : ℝ) * (29 / 20) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hdist (abs_nonneg _)
      (by norm_num)).trans (le_of_eq (by ring))
  have hexp : Real.exp (Real.log (|deriv (srcfWordMap σ a k) x| / |deriv (srcfWordMap σ a k) y|)) ≤
      bdpConst := by
    rw [Real.log_div hdx.ne' hdy.ne']; exact Real.exp_le_exp.2 ((hlog x hx y hy).trans hmul)
  rw [Real.exp_log (div_pos hdx hdy)] at hexp
  exact (div_le_iff₀ hdy).1 hexp

theorem bdp_ge_three {σ : ℕ → ℤ} {a : ℕ → ℕ} (hσ : IsSignSeq σ) (ha : ∀ j : ℕ, 3 ≤ a j)
    (k : ℕ) {x y : ℝ} (hx : x ∈ extDomain) (hy : y ∈ extDomain) :
    |deriv (srcfWordMap σ a k) x| ≤ bdpConst * |deriv (srcfWordMap σ a k) y| :=
  bdp_of_lt (fun j _ ↦ (isSignSeq_iff σ).1 hσ j) (fun j _ ↦ ha j) hx hy

theorem exists_bdp_ge_three : ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : ℕ → ℤ), IsSignSeq σ →
    ∀ (a : ℕ → ℕ), (∀ j : ℕ, 3 ≤ a j) → ∀ (k : ℕ), ∀ x ∈ extDomain, ∀ y ∈ extDomain,
      |deriv (srcfWordMap σ a k) x| ≤ C * |deriv (srcfWordMap σ a k) y| :=
  ⟨bdpConst, one_le_bdpConst, fun _ hσ _ ha k _ hx _ hy ↦ bdp_ge_three hσ ha k hx hy⟩

theorem bdp_segment {σ : ℕ → ℤ} {a : ℕ → ℕ} (hσ : IsSignSeq σ) (m len : ℕ)
    (ha : ∀ j < len, 3 ≤ a (m + j)) {x y : ℝ} (hx : x ∈ extDomain) (hy : y ∈ extDomain) :
    |deriv (srcfWordMap (fun j ↦ σ (m + j)) (fun j ↦ a (m + j)) len) x| ≤
      bdpConst * |deriv (srcfWordMap (fun j ↦ σ (m + j)) (fun j ↦ a (m + j)) len) y| :=
  bdp_of_lt (fun j _ ↦ (isSignSeq_iff σ).1 hσ (m + j)) ha hx hy

theorem bdp_segment_fderiv {σ : ℕ → ℤ} {a : ℕ → ℕ} (hσ : IsSignSeq σ) (m len : ℕ)
    (ha : ∀ j < len, 3 ≤ a (m + j)) {x y : ℝ} (hx : x ∈ extDomain) (hy : y ∈ extDomain) :
    ‖fderiv ℝ (srcfWordMap (fun j ↦ σ (m + j)) (fun j ↦ a (m + j)) len) x‖ ≤
      bdpConst * ‖fderiv ℝ (srcfWordMap (fun j ↦ σ (m + j)) (fun j ↦ a (m + j)) len) y‖ := by
  obtain ⟨_, hdiff, _, _⟩ := bdp_prefix_aux len (fun j ↦ σ (m + j)) (fun j ↦ a (m + j))
    (fun j _ ↦ (isSignSeq_iff σ).1 hσ (m + j)) ha
  have hnorm (z : ℝ) (hz : z ∈ extDomain) :
      ‖fderiv ℝ (srcfWordMap (fun j ↦ σ (m + j)) (fun j ↦ a (m + j)) len) z‖ =
        |deriv (srcfWordMap (fun j ↦ σ (m + j)) (fun j ↦ a (m + j)) len) z| := by
    rw [(hdiff z hz).1.hasDerivAt.hasFDerivAt.fderiv,
      ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
  rw [hnorm x hx, hnorm y hy]; exact bdp_segment hσ m len ha hx hy

end
end Papers.arxiv_2209_08318
