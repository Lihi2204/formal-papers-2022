module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector
   fields", arXiv:2209.06986v1, https://arxiv.org/abs/2209.06986v1, DOI:
   https://doi.org/10.1007/s00013-024-02085-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cubic Potential, Smooth Roots, and Elliptic-Type Integrals for the Reduced System

This file develops the cubic potential $U(y) = y^2 - y^3/3$ associated with the reduced planar
Hamiltonian $G(y, z) = U(y) + z^2/2$ of system (13) (`arXiv:2209.06986`, Section 4.1, Case 3).
For each energy level $c \in (0, 4/3)$ in the period annulus $\mathscr{P}$, we construct the three
distinct real roots $y_-(c) \in (-1, 0)$, $y_+(c) \in (0, 2)$, $y_3(c) \in (2, 3)$ of $U(y) = c$,
prove their Vieta identities and $C^1$ differentiability in $c$, and define the smooth
trigonometric parametrization $(y_{\mathrm{trig}}(c, \theta), z_{\mathrm{trig}}(c, \theta))$
along with the fixed-endpoint period and displacement integrals $J_k(c), I_k(c), T(c), L(c)$.
-/

namespace Papers.arxiv_2209_06986

open Set Filter Topology Real

public section

noncomputable section

/-- The cubic potential `U(y) = y² - y³/3` of the reduced planar Hamiltonian
`G(y, z) = (6 y² + 3 z² - 2 y³)/6 = U(y) + z²/2`. -/
def U (y : ℝ) : ℝ := y ^ 2 - y ^ 3 / 3

/-- The planar Hamiltonian `G(y, z) = U(y) + z²/2` of system (13). -/
def Gred (y z : ℝ) : ℝ := U y + z ^ 2 / 2

theorem U_def (y : ℝ) : U y = y ^ 2 - y ^ 3 / 3 := by unfold U; rfl
theorem Gred_def (y z : ℝ) : Gred y z = U y + z ^ 2 / 2 := by unfold Gred; rfl

theorem continuous_U : Continuous U := by
  unfold U
  exact (continuous_pow 2).sub ((continuous_pow 3).div_const 3)

theorem hasDerivAt_U (y : ℝ) : HasDerivAt U (y * (2 - y)) y := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y ^ (2 - 1)) y := hasDerivAt_pow 2 y
  have h2 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (3 * y ^ (3 - 1) / 3) y :=
    (hasDerivAt_pow 3 y).div_const 3
  have hsub : HasDerivAt U (2 * y ^ (2 - 1) - 3 * y ^ (3 - 1) / 3) y := h1.sub h2
  have hval : 2 * y ^ (2 - 1) - 3 * y ^ (3 - 1) / 3 = y * (2 - y) := by ring
  rwa [hval] at hsub

@[simp] theorem U_neg_one : U (-1) = 4 / 3 := by unfold U; norm_num
@[simp] theorem U_zero : U 0 = 0 := by unfold U; norm_num
@[simp] theorem U_one : U 1 = 2 / 3 := by unfold U; norm_num
@[simp] theorem U_two : U 2 = 4 / 3 := by unfold U; norm_num
@[simp] theorem U_three : U 3 = 0 := by unfold U; norm_num

theorem strictAntiOn_U_Iic_zero : StrictAntiOn U (Iic 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic 0) continuous_U.continuousOn
  intro x hx
  rw [interior_Iic] at hx
  rw [(hasDerivAt_U x).deriv]
  have hx0 : x < 0 := hx
  nlinarith

theorem strictMonoOn_U_Icc_zero_two : StrictMonoOn U (Icc 0 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 2) continuous_U.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_U x).deriv]
  exact mul_pos hx.1 (sub_pos.mpr hx.2)

theorem strictAntiOn_U_Ici_two : StrictAntiOn U (Ici 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 2) continuous_U.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_U x).deriv]
  have hx2 : 2 < x := hx
  nlinarith

private theorem exists_yMinus {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    ∃ y ∈ Ioo (-1 : ℝ) 0, U y = c := by
  have hmem : c ∈ Ioo (U 0) (U (-1)) := by simpa using hc
  have hsub : Ioo (U 0) (U (-1)) ⊆ U '' Icc (-1) 0 := by
    intro z hz
    have := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) continuous_U.continuousOn
      ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    exact this
  obtain ⟨y, hyIcc, hyEq⟩ := hsub hmem
  refine ⟨y, ⟨?_, ?_⟩, hyEq⟩
  · rcases lt_or_eq_of_le hyIcc.1 with h | h
    · exact h
    · exfalso; rw [← h, U_neg_one] at hyEq; linarith [hc.2]
  · rcases lt_or_eq_of_le hyIcc.2 with h | h
    · exact h
    · exfalso; rw [h, U_zero] at hyEq; linarith [hc.1]

private theorem exists_yPlus {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    ∃ y ∈ Ioo (0 : ℝ) 2, U y = c := by
  have hmem : c ∈ Icc (U 0) (U 2) := by
    rw [U_zero, U_two]; exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  obtain ⟨y, hyIcc, hyEq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) continuous_U.continuousOn hmem
  refine ⟨y, ⟨?_, ?_⟩, hyEq⟩
  · rcases lt_or_eq_of_le hyIcc.1 with h | h
    · exact h
    · exfalso; rw [← h, U_zero] at hyEq; linarith [hc.1]
  · rcases lt_or_eq_of_le hyIcc.2 with h | h
    · exact h
    · exfalso; rw [h, U_two] at hyEq; linarith [hc.2]

private theorem exists_yThree {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    ∃ y ∈ Ioo (2 : ℝ) 3, U y = c := by
  have hmem : c ∈ Icc (U 3) (U 2) := by
    rw [U_three, U_two]; exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  obtain ⟨y, hyIcc, hyEq⟩ :=
    intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3) continuous_U.continuousOn hmem
  refine ⟨y, ⟨?_, ?_⟩, hyEq⟩
  · rcases lt_or_eq_of_le hyIcc.1 with h | h
    · exact h
    · exfalso; rw [← h, U_two] at hyEq; linarith [hc.2]
  · rcases lt_or_eq_of_le hyIcc.2 with h | h
    · exact h
    · exfalso; rw [h, U_three] at hyEq; linarith [hc.1]

/-- Left turning point `y_-(c) ∈ (-1, 0)` satisfying `U(y_-(c)) = c` for `c ∈ (0, 4/3)`. -/
def yMinus (c : ℝ) : ℝ :=
  if h : c ∈ Ioo (0 : ℝ) (4 / 3) then (exists_yMinus h).choose else 0

/-- Right turning point `y_+(c) ∈ (0, 2)` satisfying `U(y_+(c)) = c` for `c ∈ (0, 4/3)`. -/
def yPlus (c : ℝ) : ℝ :=
  if h : c ∈ Ioo (0 : ℝ) (4 / 3) then (exists_yPlus h).choose else 0

/-- Third real root `y_3(c) ∈ (2, 3)` satisfying `U(y_3(c)) = c` for `c ∈ (0, 4/3)`. -/
def yThree (c : ℝ) : ℝ :=
  if h : c ∈ Ioo (0 : ℝ) (4 / 3) then (exists_yThree h).choose else 2

theorem yMinus_mem_Ioo {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : yMinus c ∈ Ioo (-1 : ℝ) 0 := by
  simp only [yMinus, hc, ↓reduceDIte]; exact (exists_yMinus hc).choose_spec.1

theorem U_yMinus {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : U (yMinus c) = c := by
  simp only [yMinus, hc, ↓reduceDIte]; exact (exists_yMinus hc).choose_spec.2

theorem yPlus_mem_Ioo {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : yPlus c ∈ Ioo (0 : ℝ) 2 := by
  simp only [yPlus, hc, ↓reduceDIte]; exact (exists_yPlus hc).choose_spec.1

theorem U_yPlus {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : U (yPlus c) = c := by
  simp only [yPlus, hc, ↓reduceDIte]; exact (exists_yPlus hc).choose_spec.2

theorem yThree_mem_Ioo {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : yThree c ∈ Ioo (2 : ℝ) 3 := by
  simp only [yThree, hc, ↓reduceDIte]; exact (exists_yThree hc).choose_spec.1

theorem U_yThree {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : U (yThree c) = c := by
  simp only [yThree, hc, ↓reduceDIte]; exact (exists_yThree hc).choose_spec.2

theorem eq_yMinus_of_U_eq {c y : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (hy : y ≤ 0) (hU : U y = c) :
    y = yMinus c :=
  strictAntiOn_U_Iic_zero.injOn hy (le_of_lt (yMinus_mem_Ioo hc).2) (hU.trans (U_yMinus hc).symm)

theorem eq_yPlus_of_U_eq {c y : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (hy : y ∈ Icc (0 : ℝ) 2)
    (hU : U y = c) : y = yPlus c :=
  strictMonoOn_U_Icc_zero_two.injOn hy
    ⟨le_of_lt (yPlus_mem_Ioo hc).1, le_of_lt (yPlus_mem_Ioo hc).2⟩ (hU.trans (U_yPlus hc).symm)

theorem eq_yThree_of_U_eq {c y : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (hy : 2 ≤ y) (hU : U y = c) :
    y = yThree c :=
  strictAntiOn_U_Ici_two.injOn hy (le_of_lt (yThree_mem_Ioo hc).1) (hU.trans (U_yThree hc).symm)

/-- Factorization of `2(c - U(y))` in terms of the three real roots `y_-(c) < y_+(c) < y_3(c)`. -/
theorem two_sub_U_eq_prod {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (y : ℝ) :
    2 * (c - U y) = (2 / 3) * (y - yMinus c) * (yPlus c - y) * (yThree c - y) := by
  set a := yMinus c
  set b := yPlus c
  set d := yThree c
  have hab : a < b := lt_trans (yMinus_mem_Ioo hc).2 (yPlus_mem_Ioo hc).1
  have hbd : b < d := lt_trans (yPlus_mem_Ioo hc).2 (yThree_mem_Ioo hc).1
  have had : a < d := lt_trans hab hbd
  have ha : a ^ 3 - 3 * a ^ 2 + 3 * c = 0 := by
    have := U_yMinus hc; unfold U at this; linarith
  have hb : b ^ 3 - 3 * b ^ 2 + 3 * c = 0 := by
    have := U_yPlus hc; unfold U at this; linarith
  have hd : d ^ 3 - 3 * d ^ 2 + 3 * c = 0 := by
    have := U_yThree hc; unfold U at this; linarith
  have h1 : (b - a) * (b ^ 2 + b * a + a ^ 2 - 3 * (b + a)) = 0 := by linarith
  have h2 : (d - a) * (d ^ 2 + d * a + a ^ 2 - 3 * (d + a)) = 0 := by linarith
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hda : d - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt had)
  have hdb : d - b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hbd)
  have e1 : b ^ 2 + b * a + a ^ 2 - 3 * (b + a) = 0 := (mul_eq_zero.mp h1).resolve_left hba
  have e2 : d ^ 2 + d * a + a ^ 2 - 3 * (d + a) = 0 := (mul_eq_zero.mp h2).resolve_left hda
  have h3 : (d - b) * (a + b + d - 3) = 0 := by linarith
  have hsum : a + b + d = 3 := by
    have := (mul_eq_zero.mp h3).resolve_left hdb
    linarith
  have hpair : a * b + (a + b) * d = 0 := by
    have : a * b + (a + b) * d = (b ^ 2 + b * a + a ^ 2 - 3 * (b + a)) + (a + b) * (a + b + d - 3) -
        (b - a) * 0 + (a + b) * 3 - (b ^ 2 + b * a + a ^ 2) + a * b + (a + b) * (3 - a - b) := by
      ring
    nlinarith [hsum, e1]
  have hprod : a * b * d = -3 * c := by
    have hcube : a ^ 3 - (a + b + d) * a ^ 2 + (a * b + (a + b) * d) * a - a * b * d = 0 := by ring
    rw [hsum, hpair] at hcube
    linarith
  unfold U
  calc
    2 * (c - (y ^ 2 - y ^ 3 / 3))
        = (2 / 3) * (y ^ 3 - 3 * y ^ 2 + 3 * c) := by ring
    _ = (2 / 3) * (y ^ 3 - (a + b + d) * y ^ 2 + (a * b + (a + b) * d) * y - a * b * d) := by
          rw [hsum, hpair, hprod]; ring
    _ = (2 / 3) * (y - a) * (b - y) * (d - y) := by ring

theorem vieta_sum {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    yMinus c + yPlus c + yThree c = 3 := by
  have h0 := two_sub_U_eq_prod hc 0
  have h1 := two_sub_U_eq_prod hc 1
  have h2 := two_sub_U_eq_prod hc (-1)
  simp only [U_zero, U_one, U_neg_one] at h0 h1 h2
  linarith

theorem vieta_pair {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    yMinus c * yPlus c + (yMinus c + yPlus c) * yThree c = 0 := by
  have h0 := two_sub_U_eq_prod hc 0
  have h1 := two_sub_U_eq_prod hc 1
  have h2 := two_sub_U_eq_prod hc (-1)
  simp only [U_zero, U_one, U_neg_one] at h0 h1 h2
  linarith

theorem vieta_prod {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    yMinus c * yPlus c * yThree c = -3 * c := by
  have h0 := two_sub_U_eq_prod hc 0
  simp only [U_zero] at h0
  linarith

/-! ### Continuity and Differentiability of the Three Roots in `c ∈ (0, 4/3)` -/

private theorem tendsto_root_of_strictAnti {f : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) (4 / 3))
    (hf_mem : ∀ x ∈ Ioo (0 : ℝ) (4 / 3), f x ∈ Ioo a b)
    (hf_eq : ∀ x ∈ Ioo (0 : ℝ) (4 / 3), U (f x) = x)
    (hU_anti : StrictAntiOn U (Icc a b)) :
    ContinuousAt f c := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hfc := hf_mem c hc
  set yL := max a (f c - ε / 2)
  set yR := min b (f c + ε / 2)
  have hyL_lt : yL < f c := max_lt hfc.1 (by linarith)
  have hfc_lt : f c < yR := lt_min hfc.2 (by linarith)
  have hyL_mem : yL ∈ Icc a b := ⟨le_max_left _ _, le_trans (le_of_lt hyL_lt) (le_of_lt hfc.2)⟩
  have hyR_mem : yR ∈ Icc a b := ⟨le_trans (le_of_lt hfc.1) (le_of_lt hfc_lt), min_le_left _ _⟩
  have hfc_mem : f c ∈ Icc a b := ⟨le_of_lt hfc.1, le_of_lt hfc.2⟩
  have hUL : c < U yL := by rw [← hf_eq c hc]; exact hU_anti hyL_mem hfc_mem hyL_lt
  have hUR : U yR < c := by rw [← hf_eq c hc]; exact hU_anti hfc_mem hyR_mem hfc_lt
  set δ := min (min (U yL - c) (c - U yR)) (min c (4 / 3 - c))
  have hδ : 0 < δ := by
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min hc.1 (by linarith [hc.2]))
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hx_mem : x ∈ Ioo (0 : ℝ) (4 / 3) := by
    rw [Real.dist_eq, abs_lt] at hx
    have h1 : δ ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : δ ≤ 4 / 3 - c := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hfx_mem : f x ∈ Icc a b := ⟨le_of_lt (hf_mem x hx_mem).1, le_of_lt (hf_mem x hx_mem).2⟩
  have hx_lt_UL : x < U yL := by
    rw [Real.dist_eq, abs_lt] at hx
    have h1 : δ ≤ U yL - c := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hUR_lt_x : U yR < x := by
    rw [Real.dist_eq, abs_lt] at hx
    have h1 : δ ≤ c - U yR := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have h1 : yL < f x := by
    by_contra hle
    push Not at hle
    have := hU_anti.antitoneOn hfx_mem hyL_mem hle
    rw [hf_eq x hx_mem] at this
    linarith
  have h2 : f x < yR := by
    by_contra hle
    push Not at hle
    have := hU_anti.antitoneOn hyR_mem hfx_mem hle
    rw [hf_eq x hx_mem] at this
    linarith
  rw [Real.dist_eq, abs_lt]
  have hyL_ge : f c - ε / 2 ≤ yL := le_max_right _ _
  have hyR_le : yR ≤ f c + ε / 2 := min_le_right _ _
  constructor <;> linarith

private theorem tendsto_root_of_strictMono {f : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) (4 / 3))
    (hf_mem : ∀ x ∈ Ioo (0 : ℝ) (4 / 3), f x ∈ Ioo a b)
    (hf_eq : ∀ x ∈ Ioo (0 : ℝ) (4 / 3), U (f x) = x)
    (hU_mono : StrictMonoOn U (Icc a b)) :
    ContinuousAt f c := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hfc := hf_mem c hc
  set yL := max a (f c - ε / 2)
  set yR := min b (f c + ε / 2)
  have hyL_lt : yL < f c := max_lt hfc.1 (by linarith)
  have hfc_lt : f c < yR := lt_min hfc.2 (by linarith)
  have hyL_mem : yL ∈ Icc a b := ⟨le_max_left _ _, le_trans (le_of_lt hyL_lt) (le_of_lt hfc.2)⟩
  have hyR_mem : yR ∈ Icc a b := ⟨le_trans (le_of_lt hfc.1) (le_of_lt hfc_lt), min_le_left _ _⟩
  have hfc_mem : f c ∈ Icc a b := ⟨le_of_lt hfc.1, le_of_lt hfc.2⟩
  have hUL : U yL < c := by rw [← hf_eq c hc]; exact hU_mono hyL_mem hfc_mem hyL_lt
  have hUR : c < U yR := by rw [← hf_eq c hc]; exact hU_mono hfc_mem hyR_mem hfc_lt
  set δ := min (min (c - U yL) (U yR - c)) (min c (4 / 3 - c))
  have hδ : 0 < δ := by
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min hc.1 (by linarith [hc.2]))
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hx_mem : x ∈ Ioo (0 : ℝ) (4 / 3) := by
    rw [Real.dist_eq, abs_lt] at hx
    have h1 : δ ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : δ ≤ 4 / 3 - c := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hfx_mem : f x ∈ Icc a b := ⟨le_of_lt (hf_mem x hx_mem).1, le_of_lt (hf_mem x hx_mem).2⟩
  have hUL_lt_x : U yL < x := by
    rw [Real.dist_eq, abs_lt] at hx
    have h1 : δ ≤ c - U yL := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hx_lt_UR : x < U yR := by
    rw [Real.dist_eq, abs_lt] at hx
    have h1 : δ ≤ U yR - c := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have h1 : yL < f x := by
    by_contra hle
    push Not at hle
    have := hU_mono.monotoneOn hfx_mem hyL_mem hle
    rw [hf_eq x hx_mem] at this
    linarith
  have h2 : f x < yR := by
    by_contra hle
    push Not at hle
    have := hU_mono.monotoneOn hyR_mem hfx_mem hle
    rw [hf_eq x hx_mem] at this
    linarith
  rw [Real.dist_eq, abs_lt]
  have hyL_ge : f c - ε / 2 ≤ yL := le_max_right _ _
  have hyR_le : yR ≤ f c + ε / 2 := min_le_right _ _
  constructor <;> linarith

theorem continuousAt_yMinus {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : ContinuousAt yMinus c :=
  tendsto_root_of_strictAnti hc (fun _ hx => yMinus_mem_Ioo hx) (fun _ hx => U_yMinus hx)
    (strictAntiOn_U_Iic_zero.mono fun _ hx => hx.2)

theorem continuousAt_yPlus {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : ContinuousAt yPlus c :=
  tendsto_root_of_strictMono hc (fun _ hx => yPlus_mem_Ioo hx) (fun _ hx => U_yPlus hx)
    strictMonoOn_U_Icc_zero_two

theorem continuousAt_yThree {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : ContinuousAt yThree c :=
  tendsto_root_of_strictAnti hc (fun _ hx => yThree_mem_Ioo hx) (fun _ hx => U_yThree hx)
    (strictAntiOn_U_Ici_two.mono fun _ hx => hx.1)

theorem hasDerivAt_yMinus {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    HasDerivAt yMinus (yMinus c * (2 - yMinus c))⁻¹ c := by
  have hy := yMinus_mem_Ioo hc
  have hne : yMinus c * (2 - yMinus c) ≠ 0 := by nlinarith [hy.1, hy.2]
  have hinv : ∀ᶠ x in 𝓝 c, U (yMinus x) = x :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun x hx => U_yMinus hx
  exact (hasDerivAt_U (yMinus c)).of_local_left_inverse (continuousAt_yMinus hc) hne hinv

theorem hasDerivAt_yPlus {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    HasDerivAt yPlus (yPlus c * (2 - yPlus c))⁻¹ c := by
  have hy := yPlus_mem_Ioo hc
  have hne : yPlus c * (2 - yPlus c) ≠ 0 := by nlinarith [hy.1, hy.2]
  have hinv : ∀ᶠ x in 𝓝 c, U (yPlus x) = x :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun x hx => U_yPlus hx
  exact (hasDerivAt_U (yPlus c)).of_local_left_inverse (continuousAt_yPlus hc) hne hinv

theorem hasDerivAt_yThree {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) :
    HasDerivAt yThree (yThree c * (2 - yThree c))⁻¹ c := by
  have hy := yThree_mem_Ioo hc
  have hne : yThree c * (2 - yThree c) ≠ 0 := by nlinarith [hy.1, hy.2]
  have hinv : ∀ᶠ x in 𝓝 c, U (yThree x) = x :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc) fun x hx => U_yThree hx
  exact (hasDerivAt_U (yThree c)).of_local_left_inverse (continuousAt_yThree hc) hne hinv

/-! ### Trigonometric Parametrization and Smooth Fixed-Endpoint Integrals -/

/-- Midpoint `m(c) = (y_+(c) + y_-(c)) / 2`. -/
def yMid (c : ℝ) : ℝ := (yPlus c + yMinus c) / 2

/-- Half-width `r(c) = (y_+(c) - y_-(c)) / 2 > 0`. -/
def yRad (c : ℝ) : ℝ := (yPlus c - yMinus c) / 2

/-- Trigonometric coordinate `y(c, θ) = m(c) + r(c) sin θ ∈ [y_-(c), y_+(c)]`. -/
def yTrig (c θ : ℝ) : ℝ := yMid c + yRad c * Real.sin θ

/-- Squared angular frequency `ω²(c, θ) = (2/3)(y_3(c) - y(c, θ)) > 0`. -/
def omegaSq (c θ : ℝ) : ℝ := (2 / 3) * (yThree c - yTrig c θ)

/-- Angular frequency `ω(c, θ) = √((2/3)(y_3(c) - y(c, θ))) > 0`. -/
def omega (c θ : ℝ) : ℝ := Real.sqrt (omegaSq c θ)

/-- Velocity coordinate `z(c, θ) = r(c) cos θ · ω(c, θ)` along `γ_c`. -/
def zTrig (c θ : ℝ) : ℝ := yRad c * Real.cos θ * omega c θ

theorem yMid_def (c : ℝ) : yMid c = (yPlus c + yMinus c) / 2 := by unfold yMid; rfl
theorem yRad_def (c : ℝ) : yRad c = (yPlus c - yMinus c) / 2 := by unfold yRad; rfl
theorem yTrig_def (c θ : ℝ) : yTrig c θ = yMid c + yRad c * Real.sin θ := by unfold yTrig; rfl
theorem omegaSq_def (c θ : ℝ) : omegaSq c θ = (2 / 3) * (yThree c - yTrig c θ) := by
  unfold omegaSq; rfl
theorem omega_def (c θ : ℝ) : omega c θ = Real.sqrt (omegaSq c θ) := by unfold omega; rfl
theorem zTrig_def (c θ : ℝ) : zTrig c θ = yRad c * Real.cos θ * omega c θ := by
  unfold zTrig; rfl

theorem yRad_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : 0 < yRad c := by
  rw [yRad_def]
  linarith [(yMinus_mem_Ioo hc).2, (yPlus_mem_Ioo hc).1]

theorem yTrig_mem_Icc {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    yTrig c θ ∈ Icc (yMinus c) (yPlus c) := by
  have hr : 0 < (yPlus c - yMinus c) / 2 := by
    rw [← yRad_def]; exact yRad_pos hc
  have hs := Real.sin_mem_Icc θ
  rw [yTrig_def, yMid_def, yRad_def]
  constructor <;> nlinarith [hs.1, hs.2]

theorem omegaSq_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) : 0 < omegaSq c θ := by
  rw [omegaSq_def]
  have hy := (yTrig_mem_Icc hc θ).2
  have hlt : yPlus c < yThree c := lt_trans (yPlus_mem_Ioo hc).2 (yThree_mem_Ioo hc).1
  linarith

theorem omega_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) : 0 < omega c θ :=
  Real.sqrt_pos.mpr (omegaSq_pos hc θ)

theorem omega_sq {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    omega c θ ^ 2 = omegaSq c θ :=
  Real.sq_sqrt (le_of_lt (omegaSq_pos hc θ))

theorem zTrig_sq {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    zTrig c θ ^ 2 = 2 * (c - U (yTrig c θ)) := by
  rw [zTrig_def, mul_pow, mul_pow, omega_sq hc θ, omegaSq_def, two_sub_U_eq_prod hc]
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hcos, yTrig_def, yMid_def, yRad_def]
  ring

theorem Gred_yTrig_zTrig {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    Gred (yTrig c θ) (zTrig c θ) = c := by
  rw [Gred_def, zTrig_sq hc θ]
  ring

theorem hasDerivAt_yTrig_theta (c θ : ℝ) :
    HasDerivAt (fun φ => yTrig c φ) (yRad c * Real.cos θ) θ := by
  have h : HasDerivAt (fun φ => yMid c + yRad c * Real.sin φ) (0 + yRad c * Real.cos θ) θ :=
    (hasDerivAt_const θ (yMid c)).add ((Real.hasDerivAt_sin θ).const_mul (yRad c))
  simpa [yTrig_def] using h

theorem hasDerivAt_omega_theta {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    HasDerivAt (fun φ => omega c φ) (-(yRad c * Real.cos θ) / (3 * omega c θ)) θ := by
  have hsq : HasDerivAt (fun φ => omegaSq c φ) (-(2 / 3) * (yRad c * Real.cos θ)) θ := by
    have h1 : HasDerivAt (fun φ => (2 / 3 : ℝ) * (yThree c - yTrig c φ))
        ((2 / 3 : ℝ) * (0 - yRad c * Real.cos θ)) θ :=
      ((hasDerivAt_const θ (yThree c)).sub (hasDerivAt_yTrig_theta c θ)).const_mul (2 / 3 : ℝ)
    have hval : (2 / 3 : ℝ) * (0 - yRad c * Real.cos θ) = -(2 / 3) * (yRad c * Real.cos θ) := by
      ring
    rw [hval] at h1
    simpa [omegaSq_def] using h1
  have hne : omegaSq c θ ≠ 0 := ne_of_gt (omegaSq_pos hc θ)
  have hsqrt : HasDerivAt (fun φ => Real.sqrt (omegaSq c φ))
      (-(2 / 3) * (yRad c * Real.cos θ) / (2 * Real.sqrt (omegaSq c θ))) θ :=
    hsq.sqrt hne
  have hval : -(2 / 3) * (yRad c * Real.cos θ) / (2 * Real.sqrt (omegaSq c θ)) =
      -(yRad c * Real.cos θ) / (3 * omega c θ) := by
    rw [← omega_def]
    have hom : omega c θ ≠ 0 := ne_of_gt (omega_pos hc θ)
    field_simp [hom]
  rw [hval] at hsqrt
  simpa [omega_def] using hsqrt

/-- Key trigonometric ODE identity: `d/dθ (z(c, θ)) = y(c, θ)(y(c, θ) - 2) / ω(c, θ)` identically
for all `θ ∈ ℝ` (including the turning points `cos θ = 0`). -/
theorem hasDerivAt_zTrig_theta {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) (θ : ℝ) :
    HasDerivAt (fun φ => zTrig c φ) (yTrig c θ * (yTrig c θ - 2) / omega c θ) θ := by
  have h1 : HasDerivAt (fun φ => yRad c * Real.cos φ) (yRad c * -Real.sin θ) θ :=
    (Real.hasDerivAt_cos θ).const_mul (yRad c)
  have h2 := hasDerivAt_omega_theta hc θ
  have hmul : HasDerivAt (fun φ => yRad c * Real.cos φ * omega c φ)
      (yRad c * -Real.sin θ * omega c θ +
        yRad c * Real.cos θ * (-(yRad c * Real.cos θ) / (3 * omega c θ))) θ :=
    h1.mul h2
  have hom_ne : omega c θ ≠ 0 := ne_of_gt (omega_pos hc θ)
  have hsum := vieta_sum hc
  have hpair := vieta_pair hc
  have hrad_sq : yRad c ^ 2 = 6 * yMid c - 3 * yMid c ^ 2 := by
    rw [yMid_def, yRad_def]
    nlinarith [hsum, hpair]
  have hy3 : yThree c = 3 - 2 * yMid c := by
    rw [yMid_def]; linarith
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hval : yRad c * -Real.sin θ * omega c θ +
      yRad c * Real.cos θ * (-(yRad c * Real.cos θ) / (3 * omega c θ)) =
      yTrig c θ * (yTrig c θ - 2) / omega c θ := by
    field_simp [hom_ne]
    rw [omega_sq hc θ, omegaSq_def, hy3, yTrig_def, hcos]
    linear_combination -hrad_sq
  rw [hval] at hmul
  simpa [zTrig_def] using hmul

/-- Smooth fixed-endpoint integral `J_k(c) = ∫_{-π/2}^{π/2} y(c, θ)^k / ω(c, θ) dθ`. -/
def Jint (k : ℕ) (c : ℝ) : ℝ :=
  ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (yTrig c θ) ^ k / omega c θ

/-- Smooth fixed-endpoint integral
`I_k(c) = ∫_{-π/2}^{π/2} y(c, θ)^k z(c, θ) (r(c) cos θ) dθ`. -/
def Iint (k : ℕ) (c : ℝ) : ℝ :=
  ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (yTrig c θ) ^ k * zTrig c θ * (yRad c * Real.cos θ)

/-- Exact period `T(c) = 2 J_0(c)` of the planar periodic orbit `γ_c` for `c ∈ (0, 4/3)`. -/
def periodFun (c : ℝ) : ℝ := 2 * Jint 0 c

/-- Exact displacement `L(c) = 2(J_1(c) - J_0(c))` in the `x`-coordinate over one period of
`γ_c`. -/
def dispFun (c : ℝ) : ℝ := 2 * (Jint 1 c - Jint 0 c)

theorem Jint_def (k : ℕ) (c : ℝ) :
    Jint k c = ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (yTrig c θ) ^ k / omega c θ := by
  unfold Jint; rfl

theorem Iint_def (k : ℕ) (c : ℝ) :
    Iint k c = ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (yTrig c θ) ^ k * zTrig c θ * (yRad c * Real.cos θ) := by
  unfold Iint; rfl

theorem periodFun_def (c : ℝ) : periodFun c = 2 * Jint 0 c := by unfold periodFun; rfl
theorem dispFun_def (c : ℝ) : dispFun c = 2 * (Jint 1 c - Jint 0 c) := by unfold dispFun; rfl

theorem continuous_omega_theta (c : ℝ) :
    Continuous (fun θ => omega c θ) := by
  unfold omega omegaSq yTrig
  fun_prop

theorem continuous_yTrig_theta (c : ℝ) : Continuous (fun θ => yTrig c θ) := by
  unfold yTrig
  fun_prop

theorem continuous_zTrig_theta (c : ℝ) :
    Continuous (fun θ => zTrig c θ) := by
  unfold zTrig
  exact (continuous_const.mul Real.continuous_cos).mul (continuous_omega_theta c)

theorem Jint_zero_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : 0 < Jint 0 c := by
  rw [Jint_def]
  apply intervalIntegral.integral_pos (by linarith [Real.pi_pos] : -Real.pi / 2 < Real.pi / 2)
  · exact ((continuous_const.div (continuous_omega_theta c) fun θ =>
      ne_of_gt (omega_pos hc θ))).continuousOn
  · intro θ _
    simp only [pow_zero]
    exact div_nonneg zero_le_one (le_of_lt (omega_pos hc θ))
  · refine ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [pow_zero]
    exact div_pos zero_lt_one (omega_pos hc 0)

theorem Iint_zero_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : 0 < Iint 0 c := by
  rw [Iint_def]
  have hr : 0 < yRad c := yRad_pos hc
  apply intervalIntegral.integral_pos (by linarith [Real.pi_pos] : -Real.pi / 2 < Real.pi / 2)
  · exact (((continuous_const.mul (continuous_zTrig_theta c)).mul
      (continuous_const.mul Real.continuous_cos))).continuousOn
  · intro θ _
    simp only [pow_zero, one_mul, zTrig_def]
    have : yRad c * Real.cos θ * omega c θ * (yRad c * Real.cos θ) =
        (yRad c * Real.cos θ) ^ 2 * omega c θ := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg _) (le_of_lt (omega_pos hc θ))
  · refine ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [pow_zero, one_mul, zTrig_def, Real.cos_zero, mul_one]
    exact mul_pos (mul_pos hr (omega_pos hc 0)) hr

theorem Jint_two_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (4 / 3)) : 0 < Jint 2 c := by
  rw [Jint_def]
  apply intervalIntegral.integral_pos (by linarith [Real.pi_pos] : -Real.pi / 2 < Real.pi / 2)
  · exact (((continuous_yTrig_theta c).pow 2).div (continuous_omega_theta c) fun θ =>
      ne_of_gt (omega_pos hc θ)).continuousOn
  · intro θ _
    exact div_nonneg (sq_nonneg _) (le_of_lt (omega_pos hc θ))
  · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], le_refl _⟩, ?_⟩
    have hy : yTrig c (Real.pi / 2) = yPlus c := by
      rw [yTrig_def, Real.sin_pi_div_two, mul_one, yMid_def, yRad_def]; ring
    rw [hy]
    exact div_pos (sq_pos_of_pos (yPlus_mem_Ioo hc).1) (omega_pos hc (Real.pi / 2))

end

end

end Papers.arxiv_2209_06986
