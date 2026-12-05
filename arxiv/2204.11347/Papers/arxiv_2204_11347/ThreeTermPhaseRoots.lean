module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Falling-Factorial Linear System and Root Multiplicity for Three-Term Power Phases

This module provides the $3 \times 3$ falling-factorial linear system, higher derivatives of
three-term power phases $a \tau^{\gamma_1} + b \tau^{\gamma_2} + \varepsilon \tau^{\gamma_3}$,
and Rolle-theorem root-count bounds used in Lemma `\ref{int osc}` of Godoy and Rocha
(`arXiv:2204.11347`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open Set Filter
open scoped Matrix Topology

/-- Falling factorial $\gamma(j) = \gamma(\gamma - 1)\cdots(\gamma - j + 1)$ for $j \le 3$. -/
noncomputable def fall (j : ℕ) (r : ℝ) : ℝ :=
  if j = 0 then 1 else if j = 1 then r else if j = 2 then r * (r - 1) else r * (r - 1) * (r - 2)

theorem fall_def (j : ℕ) (r : ℝ) :
    fall j r =
      if j = 0 then 1 else if j = 1 then r else if j = 2 then r * (r - 1) else
        r * (r - 1) * (r - 2) := by
  rw [fall]

@[simp] theorem fall_zero (r : ℝ) : fall 0 r = 1 := by rw [fall_def]; norm_num
@[simp] theorem fall_one (r : ℝ) : fall 1 r = r := by rw [fall_def]; norm_num
@[simp] theorem fall_two (r : ℝ) : fall 2 r = r * (r - 1) := by rw [fall_def]; norm_num
@[simp] theorem fall_three (r : ℝ) : fall 3 r = r * (r - 1) * (r - 2) := by rw [fall_def]; norm_num

/-- Unique solution $(c_0, c_1, c_2)$ of the $3 \times 3$ falling-factorial system
$\sum_{j=1}^3 c_j \gamma_i(j) = \delta_{i,3}$ for pairwise distinct nonzero $\gamma_1, \gamma_2,
\gamma_3$. -/
theorem exists_three_by_three_coeff {γ₁ γ₂ γ₃ : ℝ}
    (h1 : γ₁ ≠ 0) (h2 : γ₂ ≠ 0) (h3 : γ₃ ≠ 0)
    (h12 : γ₁ ≠ γ₂) (h13 : γ₁ ≠ γ₃) (h23 : γ₂ ≠ γ₃) :
    ∃ c : Fin 3 → ℝ,
      c 0 * fall 1 γ₁ + c 1 * fall 2 γ₁ + c 2 * fall 3 γ₁ = 0 ∧
      c 0 * fall 1 γ₂ + c 1 * fall 2 γ₂ + c 2 * fall 3 γ₂ = 0 ∧
      c 0 * fall 1 γ₃ + c 1 * fall 2 γ₃ + c 2 * fall 3 γ₃ = 1 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦
      let g := match i with | 0 => γ₁ | 1 => γ₂ | 2 => γ₃
      match j with | 0 => fall 1 g | 1 => fall 2 g | 2 => fall 3 g
  have hdet : M.det = γ₁ * γ₂ * γ₃ * (γ₂ - γ₁) * (γ₃ - γ₁) * (γ₃ - γ₂) := by
    simp only [M, fall_one, fall_two, fall_three, Matrix.det_fin_three, Matrix.of_apply]
    ring
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3)
      (sub_ne_zero.mpr h12.symm)) (sub_ne_zero.mpr h13.symm)) (sub_ne_zero.mpr h23.symm)
  let c : Fin 3 → ℝ := (M.det)⁻¹ • (M.adjugate *ᵥ ![0, 0, 1])
  have hMc : M *ᵥ c = ![0, 0, 1] := by
    dsimp only [c]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  refine ⟨c, ?_, ?_, ?_⟩
  · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congrFun hMc 0
  · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congrFun hMc 1
  · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congrFun hMc 2

private lemma rpow_mul_rpow_coeff {x C a b : ℝ} (hx : 0 < x) :
    x ^ a * (C * x ^ b) = C * x ^ (a + b) := by
  calc
    x ^ a * (C * x ^ b) = C * (x ^ a * x ^ b) := by ring
    _ = C * x ^ (a + b) := by rw [← Real.rpow_add hx]

private lemma iteratedDeriv_rpow_Ioi (r : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 3 (fun t : ℝ ↦ t ^ r) x ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        iteratedDeriv j (fun t : ℝ ↦ t ^ r) x = fall j r * x ^ (r - j) := by
  have hcd : ContDiffAt ℝ 3 (fun t : ℝ ↦ t ^ r) x :=
    ((contDiffAt_id (x := x)).rpow_const_of_ne hx.ne').of_le le_top
  have hd1_eq : deriv (fun t : ℝ ↦ t ^ r) =ᶠ[𝓝 x] fun y : ℝ ↦ fall 1 r * y ^ (r - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    simpa [fall_one] using (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
  have hd2_eq : deriv (deriv (fun t : ℝ ↦ t ^ r)) =ᶠ[𝓝 x]
      fun y : ℝ ↦ fall 2 r * y ^ (r - 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hev : deriv (fun t : ℝ ↦ t ^ r) =ᶠ[𝓝 y] fun z : ℝ ↦ fall 1 r * z ^ (r - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
      simpa [fall_one] using (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).deriv
    rw [hev.deriv_eq]
    have hd :=
      ((Real.hasDerivAt_rpow_const (Or.inl hy.ne') (p := r - 1)).const_mul (fall 1 r)).deriv
    convert hd using 1
    simp only [fall_one, fall_two]
    ring
  refine ⟨hcd, fun j hj1 hj3 ↦ ?_⟩
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · rw [iteratedDeriv_one]; norm_num; exact hd1_eq.self_of_nhds
  · rw [iteratedDeriv_succ, iteratedDeriv_one]; norm_num; exact hd2_eq.self_of_nhds
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    norm_num
    rw [hd2_eq.deriv_eq]
    have hd :=
      ((Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := r - 2)).const_mul (fall 2 r)).deriv
    convert hd using 1
    simp only [fall_two]
    ring

/-- Smoothness and iterated derivatives of $a t^{\gamma_1} + b t^{\gamma_2} + \varepsilon
t^{\gamma_3}$ on $(0, \infty)$ for $j \in \{1, 2, 3\}$. -/
theorem iteratedDeriv_three_rpow_Ioi (a b ε γ₁ γ₂ γ₃ : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 3 (fun t : ℝ ↦ a * t ^ γ₁ + b * t ^ γ₂ + ε * t ^ γ₃) x ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        iteratedDeriv j (fun t : ℝ ↦ a * t ^ γ₁ + b * t ^ γ₂ + ε * t ^ γ₃) x =
          (a * fall j γ₁) * x ^ (γ₁ - j) + (b * fall j γ₂) * x ^ (γ₂ - j) +
            (ε * fall j γ₃) * x ^ (γ₃ - j) := by
  obtain ⟨h1, hd1⟩ := iteratedDeriv_rpow_Ioi γ₁ hx
  obtain ⟨h2, hd2⟩ := iteratedDeriv_rpow_Ioi γ₂ hx
  obtain ⟨h3, hd3⟩ := iteratedDeriv_rpow_Ioi γ₃ hx
  refine ⟨((contDiffAt_const.mul h1).add (contDiffAt_const.mul h2)).add
    (contDiffAt_const.mul h3), fun j hj1 hj3 ↦ ?_⟩
  have hle : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj3
  have hcd1 : ContDiffAt ℝ j (fun t : ℝ ↦ a * t ^ γ₁) x := (contDiffAt_const.mul h1).of_le hle
  have hcd2 : ContDiffAt ℝ j (fun t : ℝ ↦ b * t ^ γ₂) x := (contDiffAt_const.mul h2).of_le hle
  have hcd3 : ContDiffAt ℝ j (fun t : ℝ ↦ ε * t ^ γ₃) x := (contDiffAt_const.mul h3).of_le hle
  change iteratedDeriv j ((fun t : ℝ ↦ a * t ^ γ₁ + b * t ^ γ₂) + fun t : ℝ ↦ ε * t ^ γ₃) x = _
  rw [iteratedDeriv_add (hcd1.add hcd2) hcd3]
  change iteratedDeriv j ((fun t : ℝ ↦ a * t ^ γ₁) + fun t : ℝ ↦ b * t ^ γ₂) x +
    iteratedDeriv j (fun t : ℝ ↦ ε * t ^ γ₃) x = _
  rw [iteratedDeriv_add hcd1 hcd2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, hd1 j hj1 hj3, hd2 j hj1 hj3, hd3 j hj1 hj3]
  ring

private lemma hasDerivAt_linear_rpow2 {A B p : ℝ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ A + B * t ^ p) (B * p * x ^ (p - 1)) x := by
  convert ((Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := p)).const_mul B).const_add A using 1
  ring

private lemma hasDerivAt_linear_rpow3 {A B C p q : ℝ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ A + B * t ^ p + C * t ^ q)
      (B * p * x ^ (p - 1) + C * q * x ^ (q - 1)) x := by
  convert (((Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := p)).const_mul B).const_add A).add
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := q)).const_mul C) using 1
  ring

private lemma hasDerivAt_linear_rpow4 {A B C D p q r : ℝ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ A + B * t ^ p + C * t ^ q + D * t ^ r)
      (B * p * x ^ (p - 1) + C * q * x ^ (q - 1) + D * r * x ^ (r - 1)) x := by
  convert (hasDerivAt_linear_rpow3 (A := A) (B := B) (C := C) (p := p) (q := q) hx).add
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := r)).const_mul D) using 1
  ring

/-- A linear combination $A x^p + B x^q + C x^r$ with $p, q \le 0$, $r \ge 1$, and $C \neq 0$
cannot be identically equal to $C$ on $(0, \infty)$. -/
theorem not_forall_three_rpow_eq_const {A B C p q r : ℝ}
    (hp : p ≤ 0) (hq : q ≤ 0) (hr : 1 ≤ r) (hC : C ≠ 0) :
    ¬ ∀ x : ℝ, 0 < x → A * x ^ p + B * x ^ q + C * x ^ r = C := by
  intro hall
  have hCabs : 0 < |C| := abs_pos.mpr hC
  let x : ℝ := max 2 ((|A| + |B| + |C|) / |C| + 2)
  have hx1 : 1 ≤ x := le_trans one_le_two (le_max_left _ _)
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hxp : x ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 hp
  have hxq : x ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 hq
  have hxr : x ≤ x ^ r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hr
  have hEq : C * x ^ r = C - A * x ^ p - B * x ^ q := by
    have := hall x hx_pos
    linarith
  have hbound : |C| * x ≤ |C| + |A| + |B| := by
    calc
      |C| * x ≤ |C| * x ^ r := mul_le_mul_of_nonneg_left hxr hCabs.le
      _ = |C * x ^ r| := by rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      _ = |C - A * x ^ p - B * x ^ q| := by rw [hEq]
      _ ≤ |C - A * x ^ p| + |B * x ^ q| := abs_sub _ _
      _ ≤ |C| + |A * x ^ p| + |B * x ^ q| := by gcongr; exact abs_sub _ _
      _ = |C| + |A| * x ^ p + |B| * x ^ q := by
          simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      _ ≤ |C| + |A| * 1 + |B| * 1 := by gcongr
      _ = |C| + |A| + |B| := by ring
  have hx_gt : (|A| + |B| + |C|) / |C| < x := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hmul_gt : |A| + |B| + |C| < |C| * x := by
    have := (div_lt_iff₀ hCabs).mp hx_gt
    linarith
  linarith

private lemma no_strictMono_roots_one {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hne : ∀ x ∈ Ioi (0 : ℝ), f' x ≠ 0) :
    ¬ ∃ s : Fin 2 → ℝ, StrictMono s ∧ (∀ i, s i ∈ Ioi (0 : ℝ)) ∧ (∀ i, f (s i) = 0) := by
  rintro ⟨s, hs_mono, hs_pos, hs_root⟩
  have hlt : s 0 < s 1 := hs_mono (by decide : (0 : Fin 2) < 1)
  have hcont : ContinuousOn f (Icc (s 0) (s 1)) :=
    fun z hz ↦ (hf z (lt_of_lt_of_le (hs_pos 0) hz.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_zero hlt hcont ((hs_root 0).trans (hs_root 1).symm)
    fun z hz ↦ hf z (lt_trans (hs_pos 0) hz.1)
  exact hne c (lt_trans (hs_pos 0) hc.1) hfc

private lemma no_strictMono_roots_step {f f' : ℝ → ℝ} {k : ℕ}
    (hf : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hnext : ¬ ∃ t : Fin (k + 1) → ℝ, StrictMono t ∧
      (∀ i, t i ∈ Ioi (0 : ℝ)) ∧ (∀ i, f' (t i) = 0)) :
    ¬ ∃ s : Fin (k + 2) → ℝ, StrictMono s ∧
      (∀ i, s i ∈ Ioi (0 : ℝ)) ∧ (∀ i, f (s i) = 0) := by
  rintro ⟨s, hs_mono, hs_pos, hs_root⟩
  have hstep : ∀ i : Fin (k + 1), ∃ c ∈ Ioo (s i.castSucc) (s i.succ), f' c = 0 := by
    intro i
    have hlt : s i.castSucc < s i.succ := hs_mono Fin.castSucc_lt_succ
    have hcont : ContinuousOn f (Icc (s i.castSucc) (s i.succ)) :=
      fun z hz ↦ (hf z (lt_of_lt_of_le (hs_pos i.castSucc) hz.1)).continuousAt.continuousWithinAt
    exact exists_hasDerivAt_eq_zero hlt hcont ((hs_root i.castSucc).trans (hs_root i.succ).symm)
      fun z hz ↦ hf z (lt_trans (hs_pos i.castSucc) hz.1)
  choose t ht_mem ht_root using hstep
  refine hnext ⟨t, ?_, fun i ↦ lt_trans (hs_pos i.castSucc) (ht_mem i).1, ht_root⟩
  intro i j hij
  exact lt_trans (ht_mem i).2
    ((hs_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (ht_mem j).1)

/-- Convert nonexistence of 4 strictly increasing positive roots into a finite root set of
cardinality at most 3 on $(a, b)$. -/
theorem exists_finset_roots_le_three_of_no_four {f : ℝ → ℝ} {a b : ℝ}
    (hno4 : ¬ ∃ s : Fin 4 → ℝ, StrictMono s ∧
      (∀ i, s i ∈ Ioi (0 : ℝ)) ∧ (∀ i, f (s i) = 0)) :
    ∃ S : Finset ℝ, S.card ≤ 3 ∧ (∀ x ∈ S, x ∈ Ioo a b) ∧
      ∀ x ∈ Ioo a b, 0 < x → f x = 0 → x ∈ S := by
  classical
  by_cases hfin : Set.Finite {x ∈ Ioo a b | 0 < x ∧ f x = 0}
  · refine ⟨hfin.toFinset, ?_, fun x hx ↦ (hfin.mem_toFinset.mp hx).1,
      fun x hx hxpos hfx ↦ hfin.mem_toFinset.mpr ⟨hx, hxpos, hfx⟩⟩
    by_contra hgt
    push Not at hgt
    have hle4 : 4 ≤ hfin.toFinset.card := by omega
    let emb := hfin.toFinset.orderEmbOfFin rfl
    refine hno4 ⟨fun i : Fin 4 ↦ emb ⟨i.1, lt_of_lt_of_le i.2 hle4⟩,
      fun _ _ hij ↦ emb.strictMono (Fin.mk_lt_mk.mpr hij),
      fun _ ↦ (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ rfl _)).2.1,
      fun _ ↦ (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ rfl _)).2.2⟩
  · exfalso
    obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hfin 4
    let emb := S.orderEmbOfFin hS_card
    refine hno4 ⟨emb, emb.strictMono,
      fun i ↦ (hS_sub (Finset.orderEmbOfFin_mem S hS_card i)).2.1,
      fun i ↦ (hS_sub (Finset.orderEmbOfFin_mem S hS_card i)).2.2⟩

/-- By Rolle's theorem applied twice, $A x^{\gamma_1 - j} + B x^{\gamma_2 - j} + C x^{\gamma_3 - j}
= y$ ($1 \le j \le 3$, $0 < \gamma_1, \gamma_2 < 1$, $\gamma_1 \neq \gamma_2$, $\gamma_3 \ge 3$,
$C \neq 0$) has at most 3 roots on $(0, \infty)$ unless it is identically $C$. -/
theorem roots_three_rpow_eq_const_le_three
    {A B C γ₁ γ₂ γ₃ : ℝ} {j : ℕ}
    (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ < 1) (_hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ < 1)
    (hγ₁₂ : γ₁ ≠ γ₂) (hγ₃ : 3 ≤ γ₃) (hC : C ≠ 0)
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hnot_const : ¬ ∀ x : ℝ, 0 < x →
      A * x ^ (γ₁ - j) + B * x ^ (γ₂ - j) + C * x ^ (γ₃ - j) = C)
    (y : ℝ) :
    ¬ ∃ s : Fin 4 → ℝ, StrictMono s ∧ (∀ i, s i ∈ Ioi (0 : ℝ)) ∧
      (∀ i, A * (s i) ^ (γ₁ - j) + B * (s i) ^ (γ₂ - j) + C * (s i) ^ (γ₃ - j) - y = 0) := by
  have hj_real : (1 : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ 3 :=
    ⟨by exact_mod_cast hj1, by exact_mod_cast hj3⟩
  have hjγ₁ : (j : ℝ) - γ₁ ≠ 0 := by linarith
  have hjγ₂ : (j : ℝ) - γ₂ ≠ 0 := by linarith
  have hγ₂₁ : γ₂ - γ₁ ≠ 0 := sub_ne_zero.mpr hγ₁₂.symm
  have hγ₃₁ : γ₃ - γ₁ ≠ 0 := by linarith
  have hγ₃₂ : γ₃ - γ₂ ≠ 0 := by linarith
  let g₀ : ℝ → ℝ := fun x ↦
    A + B * x ^ (γ₂ - γ₁) + C * x ^ (γ₃ - γ₁) + (-y) * x ^ ((j : ℝ) - γ₁)
  let g₀' : ℝ → ℝ := fun x ↦
    B * (γ₂ - γ₁) * x ^ (γ₂ - γ₁ - 1) + C * (γ₃ - γ₁) * x ^ (γ₃ - γ₁ - 1) +
      (-y) * ((j : ℝ) - γ₁) * x ^ ((j : ℝ) - γ₁ - 1)
  have hg₀_eq : ∀ {x : ℝ}, 0 < x →
      g₀ x = x ^ ((j : ℝ) - γ₁) *
        (A * x ^ (γ₁ - j) + B * x ^ (γ₂ - j) + C * x ^ (γ₃ - j) - y) := by
    intro x hx
    dsimp only [g₀]
    rw [mul_sub, mul_add, mul_add, rpow_mul_rpow_coeff hx, rpow_mul_rpow_coeff hx,
      rpow_mul_rpow_coeff hx]
    have e1 : (j : ℝ) - γ₁ + (γ₁ - j) = 0 := by ring
    have e2 : (j : ℝ) - γ₁ + (γ₂ - j) = γ₂ - γ₁ := by ring
    have e3 : (j : ℝ) - γ₁ + (γ₃ - j) = γ₃ - γ₁ := by ring
    rw [e1, e2, e3, Real.rpow_zero, mul_one]
    ring
  have hg₀_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g₀ (g₀' x) x :=
    fun x hx ↦ hasDerivAt_linear_rpow4 hx
  let g₁ : ℝ → ℝ := fun x ↦
    B * (γ₂ - γ₁) + C * (γ₃ - γ₁) * x ^ (γ₃ - γ₂) +
      (-y) * ((j : ℝ) - γ₁) * x ^ ((j : ℝ) - γ₂)
  let g₁' : ℝ → ℝ := fun x ↦
    C * (γ₃ - γ₁) * (γ₃ - γ₂) * x ^ (γ₃ - γ₂ - 1) +
      (-y) * ((j : ℝ) - γ₁) * ((j : ℝ) - γ₂) * x ^ ((j : ℝ) - γ₂ - 1)
  have hg₁_eq : ∀ {x : ℝ}, 0 < x → g₁ x = x ^ (γ₁ - γ₂ + 1) * g₀' x := by
    intro x hx
    dsimp only [g₁, g₀']
    rw [mul_add, mul_add, rpow_mul_rpow_coeff hx, rpow_mul_rpow_coeff hx,
      rpow_mul_rpow_coeff hx]
    have e1 : γ₁ - γ₂ + 1 + (γ₂ - γ₁ - 1) = 0 := by ring
    have e2 : γ₁ - γ₂ + 1 + (γ₃ - γ₁ - 1) = γ₃ - γ₂ := by ring
    have e3 : γ₁ - γ₂ + 1 + ((j : ℝ) - γ₁ - 1) = (j : ℝ) - γ₂ := by ring
    rw [e1, e2, e3, Real.rpow_zero, mul_one]
  have hg₁_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g₁ (g₁' x) x := fun x hx ↦ by
    convert hasDerivAt_linear_rpow3 (A := B * (γ₂ - γ₁)) (B := C * (γ₃ - γ₁))
      (C := (-y) * ((j : ℝ) - γ₁)) (p := γ₃ - γ₂) (q := (j : ℝ) - γ₂) hx using 1
  have hlift_g₁' :
      (¬ ∃ t : Fin 2 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ioi (0 : ℝ)) ∧ (∀ i, g₁' (t i) = 0)) →
      ¬ ∃ s : Fin 4 → ℝ, StrictMono s ∧ (∀ i, s i ∈ Ioi (0 : ℝ)) ∧
        (∀ i, A * (s i) ^ (γ₁ - j) + B * (s i) ^ (γ₂ - j) + C * (s i) ^ (γ₃ - j) - y = 0) := by
    intro hno2_g₁'
    have hno3_g₁ := no_strictMono_roots_step (k := 1) hg₁_deriv hno2_g₁'
    have hno3_g₀' : ¬ ∃ t : Fin 3 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ioi (0 : ℝ)) ∧
        (∀ i, g₀' (t i) = 0) := by
      rintro ⟨t, ht_m, ht_p, ht_r⟩
      refine hno3_g₁ ⟨t, ht_m, ht_p, fun i ↦ ?_⟩
      rw [hg₁_eq (ht_p i), ht_r i, mul_zero]
    have hno4_g₀ := no_strictMono_roots_step (k := 2) hg₀_deriv hno3_g₀'
    rintro ⟨s, hs_m, hs_p, hs_r⟩
    refine hno4_g₀ ⟨s, hs_m, hs_p, fun i ↦ ?_⟩
    rw [hg₀_eq (hs_p i), hs_r i, mul_zero]
  by_cases hγ₃_gt : (j : ℝ) < γ₃
  · have hγ₃j : γ₃ - (j : ℝ) ≠ 0 := sub_ne_zero.mpr hγ₃_gt.ne'
    let g₂ : ℝ → ℝ := fun x ↦
      (-y) * ((j : ℝ) - γ₁) * ((j : ℝ) - γ₂) +
        C * (γ₃ - γ₁) * (γ₃ - γ₂) * x ^ (γ₃ - (j : ℝ))
    let g₂' : ℝ → ℝ := fun x ↦
      C * (γ₃ - γ₁) * (γ₃ - γ₂) * (γ₃ - (j : ℝ)) * x ^ (γ₃ - (j : ℝ) - 1)
    have hg₂_eq : ∀ {x : ℝ}, 0 < x → g₂ x = x ^ (γ₂ - (j : ℝ) + 1) * g₁' x := by
      intro x hx
      dsimp only [g₂, g₁']
      rw [mul_add, rpow_mul_rpow_coeff hx, rpow_mul_rpow_coeff hx]
      have e1 : γ₂ - (j : ℝ) + 1 + (γ₃ - γ₂ - 1) = γ₃ - (j : ℝ) := by ring
      have e2 : γ₂ - (j : ℝ) + 1 + ((j : ℝ) - γ₂ - 1) = 0 := by ring
      rw [e1, e2, Real.rpow_zero, mul_one]
      ring
    have hno2_g₂ := no_strictMono_roots_one (f := g₂) (f' := g₂')
      (fun _ hx ↦ hasDerivAt_linear_rpow2 hx)
      fun x hx ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hC hγ₃₁) hγ₃₂) hγ₃j)
        (Real.rpow_pos_of_pos hx _).ne'
    refine hlift_g₁' ?_
    rintro ⟨t, ht_m, ht_p, ht_r⟩
    refine hno2_g₂ ⟨t, ht_m, ht_p, fun i ↦ ?_⟩
    rw [hg₂_eq (ht_p i), ht_r i, mul_zero]
  · have hγ₃_eq_j : γ₃ = (j : ℝ) := le_antisymm (le_of_not_gt hγ₃_gt) (by linarith)
    by_cases hyC : y = C
    · subst hyC
      have heq_sub : ∀ {x : ℝ}, 0 < x →
          A * x ^ (γ₁ - j) + B * x ^ (γ₂ - j) + y * x ^ (γ₃ - j) - y =
            x ^ (γ₁ - j) * (A + B * x ^ (γ₂ - γ₁)) := by
        intro x hx
        rw [hγ₃_eq_j, sub_self, Real.rpow_zero, mul_one, add_sub_cancel_right, mul_add,
          rpow_mul_rpow_coeff hx]
        have e2 : γ₁ - (j : ℝ) + (γ₂ - γ₁) = γ₂ - (j : ℝ) := by ring
        rw [e2]
        ring
      by_cases hB0 : B = 0
      · by_cases hA0 : A = 0
        · exfalso
          refine hnot_const fun x hx ↦ ?_
          apply sub_eq_zero.mp
          rw [heq_sub hx, hA0, hB0, zero_mul, add_zero, mul_zero]
        · rintro ⟨s, _, hs_p, hs_r⟩
          have h0 := hs_r 0
          rw [heq_sub (hs_p 0), hB0, zero_mul, add_zero] at h0
          exact mul_ne_zero (Real.rpow_pos_of_pos (hs_p 0) _).ne' hA0 h0
      · have hno2_h₀ := no_strictMono_roots_one (f := fun x ↦ A + B * x ^ (γ₂ - γ₁))
          (fun _ hx ↦ hasDerivAt_linear_rpow2 hx)
          fun x hx ↦ mul_ne_zero (mul_ne_zero hB0 hγ₂₁) (Real.rpow_pos_of_pos hx _).ne'
        rintro ⟨s, hs_m, hs_p, hs_r⟩
        refine hno2_h₀ ⟨fun i : Fin 2 ↦ s ⟨i.1, by omega⟩,
          fun _ _ hab ↦ hs_m (Fin.mk_lt_mk.mpr hab),
          fun i ↦ hs_p ⟨i.1, by omega⟩, fun i ↦ ?_⟩
        have h0 := hs_r ⟨i.1, by omega⟩
        rw [heq_sub (hs_p ⟨i.1, by omega⟩)] at h0
        exact (mul_eq_zero.mp h0).resolve_left (Real.rpow_pos_of_pos (hs_p ⟨i.1, by omega⟩) _).ne'
    · refine hlift_g₁' ?_
      rintro ⟨t, _, ht_p, ht_r⟩
      have h0 := ht_r 0
      have hx := ht_p 0
      have heq : g₁' (t 0) = (C - y) * (γ₃ - γ₁) * (γ₃ - γ₂) * (t 0) ^ (γ₃ - γ₂ - 1) := by
        dsimp only [g₁']
        rw [← hγ₃_eq_j]
        ring
      rw [heq] at h0
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hyC)) hγ₃₁) hγ₃₂)
        (Real.rpow_pos_of_pos hx _).ne' h0

/-- If $g$ is continuous on $[u, v]$, satisfies $|g(\mathrm{mid})| \ge \lambda > 0$ at an
interior point $\mathrm{mid} \in (u, v)$, and never takes values $\pm \lambda$ on $(u, v)$, then
$|g(x)| \ge \lambda$ on all of $[u, v]$. -/
theorem abs_ge_of_continuousOn_Icc_of_no_eq {g : ℝ → ℝ} {u v mid lam : ℝ}
    (huv : u < v) (hcont : ContinuousOn g (Icc u v)) (hmid : mid ∈ Ioo u v)
    (hlam : 0 < lam) (hmid_ge : lam ≤ |g mid|)
    (hno_eq : ∀ z ∈ Ioo u v, g z ≠ lam ∧ g z ≠ -lam) :
    ∀ x ∈ Icc u v, lam ≤ |g x| := by
  have hIoo : ∀ x ∈ Ioo u v, lam ≤ |g x| := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hmid' : lam ≤ ‖g mid‖ := by simpa [Real.norm_eq_abs] using hmid_ge
    have hlt' : ‖g x‖ < lam := by simpa [Real.norm_eq_abs] using hlt
    rcases lt_trichotomy x mid with hxm | rfl | hmx
    · obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc hxm.le
        (hcont.norm.mono (Icc_subset_Icc hx.1.le hmid.2.le)) ⟨hlt'.le, hmid'⟩
      dsimp only at hz_eq
      rw [Real.norm_eq_abs] at hz_eq
      have hz_Ioo : z ∈ Ioo u v := ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩
      rcases (abs_eq hlam.le).mp hz_eq with hp | hn
      · exact (hno_eq z hz_Ioo).1 hp
      · exact (hno_eq z hz_Ioo).2 hn
    · linarith
    · obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc' hmx.le
        (hcont.norm.mono (Icc_subset_Icc hmid.1.le hx.2.le)) ⟨hlt'.le, hmid'⟩
      dsimp only at hz_eq
      rw [Real.norm_eq_abs] at hz_eq
      have hz_Ioo : z ∈ Ioo u v := ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩
      rcases (abs_eq hlam.le).mp hz_eq with hp | hn
      · exact (hno_eq z hz_Ioo).1 hp
      · exact (hno_eq z hz_Ioo).2 hn
  intro x hx
  have hnhds : Filter.NeBot (𝓝[Ioo u v] x) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo huv.ne])
  have htend := ((hcont.norm x hx).mono Ioo_subset_Icc_self).tendsto
  simp only [Real.norm_eq_abs] at htend
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hIoo y hy

/-- If $f'$ and $f''$ are continuous on $[u, v]$ and $f'' \neq 0$ on $(u, v)$, then $f'$ is
either monotone or antitone on $[u, v]$. -/
theorem monotoneOn_or_antitoneOn_of_continuousOn_deriv {f' f'' : ℝ → ℝ} {u v mid : ℝ}
    (hcont1 : ContinuousOn f' (Icc u v)) (hcont2 : ContinuousOn f'' (Icc u v))
    (hderiv : ∀ x ∈ Ioo u v, HasDerivAt f' (f'' x) x)
    (hmid : mid ∈ Ioo u v) (hne : ∀ x ∈ Ioo u v, f'' x ≠ 0) :
    MonotoneOn f' (Icc u v) ∨ AntitoneOn f' (Icc u v) := by
  have hdiff : ∀ x ∈ interior (Icc u v), DifferentiableWithinAt ℝ f' (interior (Icc u v)) x := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ x ∈ interior (Icc u v), deriv f' x = f'' x := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hderiv x hx).deriv
  rcases lt_trichotomy (f'' mid) 0 with hneg | hzero | hpos
  · right
    refine antitoneOn_of_deriv_nonpos (convex_Icc u v) hcont1 hdiff fun x hx ↦ ?_
    rw [hderiv_eq x hx]
    rw [interior_Icc] at hx
    by_contra hgt
    push Not at hgt
    rcases lt_trichotomy x mid with hxm | rfl | hmx
    · obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc' hxm.le
        (hcont2.mono (Icc_subset_Icc hx.1.le hmid.2.le)) ⟨hneg.le, hgt.le⟩
      exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz_eq
    · linarith
    · obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc hmx.le
        (hcont2.mono (Icc_subset_Icc hmid.1.le hx.2.le)) ⟨hneg.le, hgt.le⟩
      exact hne z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz_eq
  · exact False.elim (hne mid hmid hzero)
  · left
    refine monotoneOn_of_deriv_nonneg (convex_Icc u v) hcont1 hdiff fun x hx ↦ ?_
    rw [hderiv_eq x hx]
    rw [interior_Icc] at hx
    by_contra hlt
    push Not at hlt
    rcases lt_trichotomy x mid with hxm | rfl | hmx
    · obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc hxm.le
        (hcont2.mono (Icc_subset_Icc hx.1.le hmid.2.le)) ⟨hlt.le, hpos.le⟩
      exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hz_eq
    · linarith
    · obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc' hmx.le
        (hcont2.mono (Icc_subset_Icc hmid.1.le hx.2.le)) ⟨hlt.le, hpos.le⟩
      exact hne z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz_eq

end Papers.arxiv_2204_11347

end
