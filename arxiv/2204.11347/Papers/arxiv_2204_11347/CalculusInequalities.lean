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

public import Papers.arxiv_2204_11347.Defs
public import Papers.arxiv_2204_11347.Preliminaries
public import Papers.arxiv_2204_11347.OscillatoryIntegralLemma
public import Papers.arxiv_2204_11347.WeightedIntegralInequalities
public import Papers.arxiv_2204_11347.MulSecondDerivativeIntegral
public import Papers.arxiv_2204_11347.SturmComparisonIntegral

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2204_11347.SublevelComponents

/-!
# Section 3 (First Half): Sublevel Sets, Local Connected Components, and Calculus Inequalities

This file formalizes the definitions and structural sublevel-set lemmas from the first half of
Section 3 of Godoy and Rocha (`arXiv:2204.11347`, equations `\ref{f123}`–`\ref{Ijotas}`, Lemma
`\ref{CeW}`, and Remark `\ref{CetaD}`), while re-exporting:
- Lemma `\ref{int osc}` (`OscillatoryIntegralLemma`),
- Lemmas `\ref{ineqs1}` and `\ref{ineqs2}` (`WeightedIntegralInequalities`),
- Lemma `\ref{ineqs3}` (`MulSecondDerivativeIntegral`), and
- Lemma `\ref{ineqs4}` (`SturmComparisonIntegral`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open Set Filter
open scoped ContDiff InnerProductSpace Topology

/-! ### Decomposition of $H(\zeta, s)$ and sublevel sets (`\ref{f123}` and `\ref{Ijotas}`) -/

/-- First summand $f_1(\zeta, s) = m(m - \alpha_1) G(\zeta, s) G_{ss}(\zeta, s)$ of $H(\zeta, s)$
in equation `\ref{f123}`. -/
noncomputable def sliceF1 (φ : R2 → R2) (α₁ m : ℝ) (ζ : R2) (s : ℝ) : ℝ :=
  m * (m - α₁) * sliceG φ ζ s * iteratedDeriv 2 (sliceG φ ζ) s

/-- Second summand $f_2(\zeta, s) = (m - \alpha_2)^2 G_s(\zeta, s)^2$ of $H(\zeta, s)$ in
equation `\ref{f123}`. -/
noncomputable def sliceF2 (φ : R2 → R2) (α₂ m : ℝ) (ζ : R2) (s : ℝ) : ℝ :=
  (m - α₂) ^ 2 * (deriv (sliceG φ ζ) s) ^ 2

/-- Third summand $f_3(\zeta, s) = \alpha_2(\alpha_1 - \alpha_2) s G_s(\zeta, s) G_{ss}(\zeta, s)$
of $H(\zeta, s)$ in equation `\ref{f123}`. -/
noncomputable def sliceF3 (φ : R2 → R2) (α₁ α₂ : ℝ) (ζ : R2) (s : ℝ) : ℝ :=
  α₂ * (α₁ - α₂) * s * deriv (sliceG φ ζ) s * iteratedDeriv 2 (sliceG φ ζ) s

theorem sliceF1_def (φ : R2 → R2) (α₁ m : ℝ) (ζ : R2) (s : ℝ) :
    sliceF1 φ α₁ m ζ s = m * (m - α₁) * sliceG φ ζ s * iteratedDeriv 2 (sliceG φ ζ) s := by
  rw [sliceF1]

theorem sliceF2_def (φ : R2 → R2) (α₂ m : ℝ) (ζ : R2) (s : ℝ) :
    sliceF2 φ α₂ m ζ s = (m - α₂) ^ 2 * (deriv (sliceG φ ζ) s) ^ 2 := by
  rw [sliceF2]

theorem sliceF3_def (φ : R2 → R2) (α₁ α₂ : ℝ) (ζ : R2) (s : ℝ) :
    sliceF3 φ α₁ α₂ ζ s =
      α₂ * (α₁ - α₂) * s * deriv (sliceG φ ζ) s * iteratedDeriv 2 (sliceG φ ζ) s := by
  rw [sliceF3]

/-- Identity $f_1(\zeta, s) - f_2(\zeta, s) + f_3(\zeta, s) = H(\zeta, s)$. -/
theorem sliceF1_sub_sliceF2_add_sliceF3_eq_sliceH
    (φ : R2 → R2) (α₁ α₂ m : ℝ) (ζ : R2) (s : ℝ) :
    sliceF1 φ α₁ m ζ s - sliceF2 φ α₂ m ζ s + sliceF3 φ α₁ α₂ ζ s =
      sliceH φ α₁ α₂ m ζ s := by
  rw [sliceF1_def, sliceF2_def, sliceF3_def, sliceH_def]
  ring

/-- The five sublevel inequality conditions for $j = 1, \dots, 5$ (indexed by `Fin 5`) in
equation `\ref{Ijotas}` with threshold `r`:
- `0`: $f_1(\zeta, s) > r$,
- `1`: $f_1(\zeta, s) < -r$,
- `2`: $f_2(\zeta, s) > r$,
- `3`: $f_3(\zeta, s) > r$,
- `4`: $f_3(\zeta, s) < -r$. -/
def sublevelCond (φ : R2 → R2) (α₁ α₂ m : ℝ) (ζ : R2) (r : ℝ) (j : Fin 5) (s : ℝ) : Prop :=
  match j with
  | 0 => r < sliceF1 φ α₁ m ζ s
  | 1 => sliceF1 φ α₁ m ζ s < -r
  | 2 => r < sliceF2 φ α₂ m ζ s
  | 3 => r < sliceF3 φ α₁ α₂ ζ s
  | 4 => sliceF3 φ α₁ α₂ ζ s < -r

theorem sublevelCond_def (φ : R2 → R2) (α₁ α₂ m : ℝ) (ζ : R2) (r : ℝ) (j : Fin 5) (s : ℝ) :
    sublevelCond φ α₁ α₂ m ζ r j s =
      match j with
      | 0 => r < sliceF1 φ α₁ m ζ s
      | 1 => sliceF1 φ α₁ m ζ s < -r
      | 2 => r < sliceF2 φ α₂ m ζ s
      | 3 => r < sliceF3 φ α₁ α₂ ζ s
      | 4 => sliceF3 φ α₁ α₂ ζ s < -r := by
  fin_cases j <;> simp only [sublevelCond]

/-- Sublevel set $I_j^{\delta, \zeta, C}$ on $(\sigma - \delta, \sigma)$ from equation
`\ref{Ijotas}` ($j \in \{1, \dots, 5\}$ indexed by `Fin 5`). -/
def sublevelI (φ : R2 → R2) (α₁ α₂ m σ : ℝ) (n₁ : ℕ) (δ : ℝ) (ζ : R2) (C : ℝ) (j : Fin 5) :
    Set ℝ :=
  {s ∈ Ioo (σ - δ) σ | sublevelCond φ α₁ α₂ m ζ ((C / 4) * |s - σ| ^ n₁) j s}

/-- Sublevel set $J_j^{\delta, \zeta, C}$ on $(\sigma, \sigma + \delta)$ from Section 3
($j \in \{1, \dots, 5\}$ indexed by `Fin 5`). -/
def sublevelJ (φ : R2 → R2) (α₁ α₂ m σ : ℝ) (n₂ : ℕ) (δ : ℝ) (ζ : R2) (C : ℝ) (j : Fin 5) :
    Set ℝ :=
  {s ∈ Ioo σ (σ + δ) | sublevelCond φ α₁ α₂ m ζ ((C / 4) * |s - σ| ^ n₂) j s}

/-- Sublevel set $K_j^{\tau, \delta, \zeta, C}$ on $(\tau - \delta, \tau + \delta) \cap [c, d]$
from Section 3 ($j \in \{1, \dots, 5\}$ indexed by `Fin 5`). -/
def sublevelK (φ : R2 → R2) (α₁ α₂ m c d τ δ : ℝ) (ζ : R2) (C : ℝ) (j : Fin 5) : Set ℝ :=
  {s ∈ Ioo (τ - δ) (τ + δ) ∩ Icc c d | sublevelCond φ α₁ α₂ m ζ (C / 4) j s}

theorem sublevelI_def (φ : R2 → R2) (α₁ α₂ m σ : ℝ) (n₁ : ℕ) (δ : ℝ) (ζ : R2) (C : ℝ)
    (j : Fin 5) :
    sublevelI φ α₁ α₂ m σ n₁ δ ζ C j =
      {s ∈ Ioo (σ - δ) σ | sublevelCond φ α₁ α₂ m ζ ((C / 4) * |s - σ| ^ n₁) j s} := by
  rw [sublevelI]

theorem sublevelJ_def (φ : R2 → R2) (α₁ α₂ m σ : ℝ) (n₂ : ℕ) (δ : ℝ) (ζ : R2) (C : ℝ)
    (j : Fin 5) :
    sublevelJ φ α₁ α₂ m σ n₂ δ ζ C j =
      {s ∈ Ioo σ (σ + δ) | sublevelCond φ α₁ α₂ m ζ ((C / 4) * |s - σ| ^ n₂) j s} := by
  rw [sublevelJ]

theorem sublevelK_def (φ : R2 → R2) (α₁ α₂ m c d τ δ : ℝ) (ζ : R2) (C : ℝ) (j : Fin 5) :
    sublevelK φ α₁ α₂ m c d τ δ ζ C j =
      {s ∈ Ioo (τ - δ) (τ + δ) ∩ Icc c d | sublevelCond φ α₁ α₂ m ζ (C / 4) j s} := by
  rw [sublevelK]

private theorem exists_sublevelCond_of_abs_sliceH_ge {φ : R2 → R2} {α₁ α₂ m : ℝ} {ζ : R2}
    {s r : ℝ} (hr : 0 < r) (hH : 4 * r ≤ |sliceH φ α₁ α₂ m ζ s|) :
    ∃ j : Fin 5, sublevelCond φ α₁ α₂ m ζ r j s := by
  have htri : |sliceH φ α₁ α₂ m ζ s| ≤
      |sliceF1 φ α₁ m ζ s| + |sliceF2 φ α₂ m ζ s| + |sliceF3 φ α₁ α₂ ζ s| := by
    rw [← sliceF1_sub_sliceF2_add_sliceF3_eq_sliceH]
    calc
      |sliceF1 φ α₁ m ζ s - sliceF2 φ α₂ m ζ s + sliceF3 φ α₁ α₂ ζ s|
        ≤ |sliceF1 φ α₁ m ζ s - sliceF2 φ α₂ m ζ s| + |sliceF3 φ α₁ α₂ ζ s| := abs_add_le _ _
      _ ≤ (|sliceF1 φ α₁ m ζ s| + |sliceF2 φ α₂ m ζ s|) + |sliceF3 φ α₁ α₂ ζ s| := by
          gcongr
          exact abs_sub _ _
  by_cases h1 : r < |sliceF1 φ α₁ m ζ s|
  · rcases lt_abs.mp h1 with h1p | h1n
    · exact ⟨0, by rw [sublevelCond_def]; exact h1p⟩
    · exact ⟨1, by rw [sublevelCond_def]; linarith⟩
  · by_cases h2 : r < |sliceF2 φ α₂ m ζ s|
    · have hf2_nn : 0 ≤ sliceF2 φ α₂ m ζ s := by
        rw [sliceF2_def]; positivity
      rw [abs_of_nonneg hf2_nn] at h2
      exact ⟨2, by rw [sublevelCond_def]; exact h2⟩
    · have h3 : r < |sliceF3 φ α₁ α₂ ζ s| := by linarith
      rcases lt_abs.mp h3 with h3p | h3n
      · exact ⟨3, by rw [sublevelCond_def]; exact h3p⟩
      · exact ⟨4, by rw [sublevelCond_def]; linarith⟩

/-- Covering of $(\sigma - \delta, \sigma)$ by $\bigcup_{j=1}^5 I_j^{\delta, \zeta, C}$ when
$|H(\zeta, s)| \ge C |s - \sigma|^{n_1}$. -/
theorem Ioo_subset_iUnion_sublevelI {φ : R2 → R2} {α₁ α₂ m σ : ℝ} {n₁ : ℕ} {δ C : ℝ} {ζ : R2}
    (hC : 0 < C)
    (hH : ∀ s ∈ Ioo (σ - δ) σ, C * |s - σ| ^ n₁ ≤ |sliceH φ α₁ α₂ m ζ s|) :
    Ioo (σ - δ) σ ⊆ ⋃ j : Fin 5, sublevelI φ α₁ α₂ m σ n₁ δ ζ C j := by
  intro s hs
  have hr : 0 < (C / 4) * |s - σ| ^ n₁ :=
    mul_pos (by linarith) (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hs.2.ne)) n₁)
  have h4r : 4 * ((C / 4) * |s - σ| ^ n₁) ≤ |sliceH φ α₁ α₂ m ζ s| := by
    have heq : 4 * ((C / 4) * |s - σ| ^ n₁) = C * |s - σ| ^ n₁ := by ring
    rw [heq]; exact hH s hs
  obtain ⟨j, hj⟩ := exists_sublevelCond_of_abs_sliceH_ge hr h4r
  exact mem_iUnion.mpr ⟨j, by rw [sublevelI_def]; exact ⟨hs, hj⟩⟩

/-- Covering of $(\sigma, \sigma + \delta)$ by $\bigcup_{j=1}^5 J_j^{\delta, \zeta, C}$ when
$|H(\zeta, s)| \ge C |s - \sigma|^{n_2}$. -/
theorem Ioo_subset_iUnion_sublevelJ {φ : R2 → R2} {α₁ α₂ m σ : ℝ} {n₂ : ℕ} {δ C : ℝ} {ζ : R2}
    (hC : 0 < C)
    (hH : ∀ s ∈ Ioo σ (σ + δ), C * |s - σ| ^ n₂ ≤ |sliceH φ α₁ α₂ m ζ s|) :
    Ioo σ (σ + δ) ⊆ ⋃ j : Fin 5, sublevelJ φ α₁ α₂ m σ n₂ δ ζ C j := by
  intro s hs
  have hr : 0 < (C / 4) * |s - σ| ^ n₂ :=
    mul_pos (by linarith) (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hs.1.ne')) n₂)
  have h4r : 4 * ((C / 4) * |s - σ| ^ n₂) ≤ |sliceH φ α₁ α₂ m ζ s| := by
    have heq : 4 * ((C / 4) * |s - σ| ^ n₂) = C * |s - σ| ^ n₂ := by ring
    rw [heq]; exact hH s hs
  obtain ⟨j, hj⟩ := exists_sublevelCond_of_abs_sliceH_ge hr h4r
  exact mem_iUnion.mpr ⟨j, by rw [sublevelJ_def]; exact ⟨hs, hj⟩⟩

/-- Covering of $(\tau - \delta, \tau + \delta) \cap [c, d]$ by
$\bigcup_{j=1}^5 K_j^{\tau, \delta, \zeta, C}$ when $|H(\zeta, s)| \ge C$. -/
theorem Ioo_inter_Icc_subset_iUnion_sublevelK {φ : R2 → R2} {α₁ α₂ m c d τ δ C : ℝ} {ζ : R2}
    (hC : 0 < C)
    (hH : ∀ s ∈ Ioo (τ - δ) (τ + δ) ∩ Icc c d, C ≤ |sliceH φ α₁ α₂ m ζ s|) :
    Ioo (τ - δ) (τ + δ) ∩ Icc c d ⊆ ⋃ j : Fin 5, sublevelK φ α₁ α₂ m c d τ δ ζ C j := by
  intro s hs
  have hr : 0 < C / 4 := by linarith
  have h4r : 4 * (C / 4) ≤ |sliceH φ α₁ α₂ m ζ s| := by linarith [hH s hs]
  obtain ⟨j, hj⟩ := exists_sublevelCond_of_abs_sliceH_ge hr h4r
  exact mem_iUnion.mpr ⟨j, by rw [sublevelK_def]; exact ⟨hs, hj⟩⟩

/-! ### Derivatives of $(s - \sigma)^n$ and joint continuity of $\partial_s^k f_i(\zeta, s)$ -/

private theorem contDiffOn_iteratedDeriv_of_isOpen {g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) :
    ∀ (k : ℕ), ContDiffOn ℝ ω g s → ContDiffOn ℝ ω (iteratedDeriv k g) s
  | 0, hg => by simpa using hg
  | k + 1, hg => by
      rw [iteratedDeriv_succ]
      exact (contDiffOn_iteratedDeriv_of_isOpen hs k hg).deriv_of_isOpen hs le_top

private theorem iteratedDeriv_sub_pow_self :
    ∀ (n k : ℕ) (σ : ℝ),
      iteratedDeriv k (fun s : ℝ ↦ (s - σ) ^ n) σ =
        if k = n then (n.factorial : ℝ) else 0
  | 0, 0, σ => by simp
  | 0, k + 1, σ => by
      have hfn : (fun s : ℝ ↦ (s - σ) ^ 0) = fun _ : ℝ ↦ (1 : ℝ) := by ext s; simp
      rw [hfn, iteratedDeriv_succ', deriv_const', iteratedDeriv_fun_const_zero]
      simp
  | n + 1, 0, σ => by simp
  | n + 1, k + 1, σ => by
      have hderiv : deriv (fun s : ℝ ↦ (s - σ) ^ (n + 1)) =
          fun s : ℝ ↦ ((n + 1 : ℝ) * (s - σ) ^ n) := by
        ext s
        have hd := ((hasDerivAt_id s).sub_const σ).pow (n + 1)
        have hd' : deriv (fun x : ℝ ↦ (x - σ) ^ (n + 1)) s =
            ((n + 1 : ℕ) : ℝ) * (s - σ) ^ (n + 1 - 1) * 1 := hd.deriv
        rw [hd']
        simp [Nat.cast_add, Nat.cast_one]
      rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field,
        iteratedDeriv_sub_pow_self n k σ]
      simp only [Nat.add_right_cancel_iff]
      split_ifs with hkn
      · subst hkn
        rw [Nat.factorial_succ]
        push_cast
        ring
      · simp

private theorem contDiffOn_sliceG_base {φ : R2 → R2} {α₁ α₂ a b : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (i : Fin 2) :
    ContDiffOn ℝ ω (fun s : ℝ ↦ φ (vec2 1 s) i) (Ioo a b) := by
  have hφ := (hasHypH1_iff φ α₁ α₂ a b).mp hH1
  have hmap : MapsTo (fun s : ℝ ↦ vec2 1 s) (Ioo a b) (sectorV α₁ α₂ a b) := fun s hs ↦ by
    simpa [anisoDil_one] using anisoDil_vec2_mem_sectorV hs zero_lt_one
  have hline : ContDiff ℝ ω (fun s : ℝ ↦ vec2 1 s) := by
    have hpi : ContDiff ℝ ω (fun s : ℝ ↦ (![1, s] : Fin 2 → ℝ)) := by
      rw [contDiff_pi]
      intro j
      fin_cases j
      · exact contDiff_const
      · exact contDiff_id
    have hcomp : ContDiff ℝ ω (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, s]) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi
    convert hcomp using 1
    ext s j
    rw [vec2_def]
    rfl
  have hcomp := hφ.comp hline.contDiffOn hmap
  exact (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hcomp

private theorem sliceF_poly_decomp {φ : R2 → R2} {α₁ α₂ m a b : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) :
    ∃ (P1_00 P1_01 P1_11 P2_00 P2_01 P2_11 P3_00 P3_01 P3_11 : ℝ → ℝ),
      ContDiffOn ℝ ω P1_00 (Ioo a b) ∧ ContDiffOn ℝ ω P1_01 (Ioo a b) ∧
      ContDiffOn ℝ ω P1_11 (Ioo a b) ∧ ContDiffOn ℝ ω P2_00 (Ioo a b) ∧
      ContDiffOn ℝ ω P2_01 (Ioo a b) ∧ ContDiffOn ℝ ω P2_11 (Ioo a b) ∧
      ContDiffOn ℝ ω P3_00 (Ioo a b) ∧ ContDiffOn ℝ ω P3_01 (Ioo a b) ∧
      ContDiffOn ℝ ω P3_11 (Ioo a b) ∧
      (∀ ζ : R2, ∀ s ∈ Ioo a b,
        sliceF1 φ α₁ m ζ s =
          ζ 0 ^ 2 * P1_00 s + ζ 0 * ζ 1 * P1_01 s + ζ 1 ^ 2 * P1_11 s) ∧
      (∀ ζ : R2, ∀ s ∈ Ioo a b,
        sliceF2 φ α₂ m ζ s =
          ζ 0 ^ 2 * P2_00 s + ζ 0 * ζ 1 * P2_01 s + ζ 1 ^ 2 * P2_11 s) ∧
      (∀ ζ : R2, ∀ s ∈ Ioo a b,
        sliceF3 φ α₁ α₂ ζ s =
          ζ 0 ^ 2 * P3_00 s + ζ 0 * ζ 1 * P3_01 s + ζ 1 ^ 2 * P3_11 s) := by
  let g0 : ℝ → ℝ := fun t ↦ φ (vec2 1 t) 0
  let g1 : ℝ → ℝ := fun t ↦ φ (vec2 1 t) 1
  have hg0 : ContDiffOn ℝ ω g0 (Ioo a b) := contDiffOn_sliceG_base hH1 0
  have hg1 : ContDiffOn ℝ ω g1 (Ioo a b) := contDiffOn_sliceG_base hH1 1
  have hdg0 : ContDiffOn ℝ ω (deriv g0) (Ioo a b) := hg0.deriv_of_isOpen isOpen_Ioo le_top
  have hdg1 : ContDiffOn ℝ ω (deriv g1) (Ioo a b) := hg1.deriv_of_isOpen isOpen_Ioo le_top
  have hddg0 : ContDiffOn ℝ ω (iteratedDeriv 2 g0) (Ioo a b) :=
    contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo 2 hg0
  have hddg1 : ContDiffOn ℝ ω (iteratedDeriv 2 g1) (Ioo a b) :=
    contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo 2 hg1
  refine ⟨fun s ↦ m * (m - α₁) * g0 s * iteratedDeriv 2 g0 s,
    fun s ↦ m * (m - α₁) * (g0 s * iteratedDeriv 2 g1 s + g1 s * iteratedDeriv 2 g0 s),
    fun s ↦ m * (m - α₁) * g1 s * iteratedDeriv 2 g1 s,
    fun s ↦ (m - α₂) ^ 2 * deriv g0 s ^ 2,
    fun s ↦ 2 * (m - α₂) ^ 2 * deriv g0 s * deriv g1 s,
    fun s ↦ (m - α₂) ^ 2 * deriv g1 s ^ 2,
    fun s ↦ α₂ * (α₁ - α₂) * s * deriv g0 s * iteratedDeriv 2 g0 s,
    fun s ↦ α₂ * (α₁ - α₂) * s *
      (deriv g0 s * iteratedDeriv 2 g1 s + deriv g1 s * iteratedDeriv 2 g0 s),
    fun s ↦ α₂ * (α₁ - α₂) * s * deriv g1 s * iteratedDeriv 2 g1 s,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiffOn_const.mul hg0).mul hddg0)
  · exact contDiffOn_const.mul ((hg0.mul hddg1).add (hg1.mul hddg0))
  · exact ((contDiffOn_const.mul hg1).mul hddg1)
  · exact contDiffOn_const.mul (hdg0.pow 2)
  · exact ((contDiffOn_const.mul hdg0).mul hdg1)
  · exact contDiffOn_const.mul (hdg1.pow 2)
  · exact (((contDiffOn_const.mul contDiffOn_id).mul hdg0).mul hddg0)
  · exact ((contDiffOn_const.mul contDiffOn_id).mul
      ((hdg0.mul hddg1).add (hdg1.mul hddg0)))
  · exact (((contDiffOn_const.mul contDiffOn_id).mul hdg1).mul hddg1)
  · intro ζ s hs
    have hnhds : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have hG_eq : sliceG φ ζ = fun t ↦ ζ 0 * g0 t + ζ 1 * g1 t := by
      ext t
      rw [sliceG_def, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, g0, g1]
    have hG2_ev : iteratedDeriv 2 (sliceG φ ζ) =ᶠ[𝓝 s]
        fun t ↦ ζ 0 * iteratedDeriv 2 g0 t + ζ 1 * iteratedDeriv 2 g1 t := by
      filter_upwards [hnhds] with t ht
      have h0_at : ContDiffAt ℝ 2 g0 t := (hg0.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le le_top
      have h1_at : ContDiffAt ℝ 2 g1 t := (hg1.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le le_top
      rw [hG_eq, iteratedDeriv_fun_add (contDiffAt_const.mul h0_at) (contDiffAt_const.mul h1_at)]
      simp only [iteratedDeriv_const_mul_field]
    rw [sliceF1_def, hG2_ev.eq_of_nhds, hG_eq]
    dsimp only
    ring
  · intro ζ s hs
    have hnhds : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have hG_eq : sliceG φ ζ = fun t ↦ ζ 0 * g0 t + ζ 1 * g1 t := by
      ext t
      rw [sliceG_def, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, g0, g1]
    have hG1_ev : deriv (sliceG φ ζ) =ᶠ[𝓝 s]
        fun t ↦ ζ 0 * deriv g0 t + ζ 1 * deriv g1 t := by
      filter_upwards [hnhds] with t ht
      have h0_at : DifferentiableAt ℝ g0 t :=
        (hg0.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
      have h1_at : DifferentiableAt ℝ g1 t :=
        (hg1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
      rw [hG_eq, deriv_fun_add (h0_at.const_mul _) (h1_at.const_mul _),
        deriv_const_mul _ h0_at, deriv_const_mul _ h1_at]
    rw [sliceF2_def, hG1_ev.eq_of_nhds]
    ring
  · intro ζ s hs
    have hnhds : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have hG_eq : sliceG φ ζ = fun t ↦ ζ 0 * g0 t + ζ 1 * g1 t := by
      ext t
      rw [sliceG_def, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, g0, g1]
    have hG1_ev : deriv (sliceG φ ζ) =ᶠ[𝓝 s]
        fun t ↦ ζ 0 * deriv g0 t + ζ 1 * deriv g1 t := by
      filter_upwards [hnhds] with t ht
      have h0_at : DifferentiableAt ℝ g0 t :=
        (hg0.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
      have h1_at : DifferentiableAt ℝ g1 t :=
        (hg1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
      rw [hG_eq, deriv_fun_add (h0_at.const_mul _) (h1_at.const_mul _),
        deriv_const_mul _ h0_at, deriv_const_mul _ h1_at]
    have hG2_ev : iteratedDeriv 2 (sliceG φ ζ) =ᶠ[𝓝 s]
        fun t ↦ ζ 0 * iteratedDeriv 2 g0 t + ζ 1 * iteratedDeriv 2 g1 t := by
      filter_upwards [hnhds] with t ht
      have h0_at : ContDiffAt ℝ 2 g0 t := (hg0.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le le_top
      have h1_at : ContDiffAt ℝ 2 g1 t := (hg1.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le le_top
      rw [hG_eq, iteratedDeriv_fun_add (contDiffAt_const.mul h0_at) (contDiffAt_const.mul h1_at)]
      simp only [iteratedDeriv_const_mul_field]
    rw [sliceF3_def, hG1_ev.eq_of_nhds, hG2_ev.eq_of_nhds]
    ring

private theorem contDiffOn_and_joint_continuousAt_sliceF {φ : R2 → R2} {α₁ α₂ m a b : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) :
    (∀ (i : Fin 3) (ζ : R2),
      ContDiffOn ℝ ω
        (fun s ↦ match i with
         | 0 => sliceF1 φ α₁ m ζ s
         | 1 => sliceF2 φ α₂ m ζ s
         | 2 => sliceF3 φ α₁ α₂ ζ s) (Ioo a b)) ∧
    (∀ (i : Fin 3) (k : ℕ) (η : R2) {s₀ : ℝ}, s₀ ∈ Ioo a b →
      ContinuousAt
        (fun p : R2 × ℝ ↦
          iteratedDeriv k
            (fun s ↦ match i with
             | 0 => sliceF1 φ α₁ m p.1 s
             | 1 => sliceF2 φ α₂ m p.1 s
             | 2 => sliceF3 φ α₁ α₂ p.1 s) p.2) (η, s₀)) := by
  obtain ⟨P1_00, P1_01, P1_11, P2_00, P2_01, P2_11, P3_00, P3_01, P3_11,
    hP1_cd00, hP1_cd01, hP1_cd11, hP2_cd00, hP2_cd01, hP2_cd11,
    hP3_cd00, hP3_cd01, hP3_cd11, hF1, hF2, hF3⟩ := sliceF_poly_decomp (m := m) hH1
  have hpoly_cd : ∀ {Q00 Q01 Q11 : ℝ → ℝ},
      ContDiffOn ℝ ω Q00 (Ioo a b) → ContDiffOn ℝ ω Q01 (Ioo a b) →
      ContDiffOn ℝ ω Q11 (Ioo a b) → ∀ ζ : R2,
      ContDiffOn ℝ ω (fun s ↦ ζ 0 ^ 2 * Q00 s + ζ 0 * ζ 1 * Q01 s + ζ 1 ^ 2 * Q11 s) (Ioo a b) :=
    fun h00 h01 h11 ζ ↦
      ((contDiffOn_const.mul h00).add (contDiffOn_const.mul h01)).add (contDiffOn_const.mul h11)
  have hpoly_cont : ∀ {f : R2 → ℝ → ℝ} {Q00 Q01 Q11 : ℝ → ℝ},
      ContDiffOn ℝ ω Q00 (Ioo a b) → ContDiffOn ℝ ω Q01 (Ioo a b) →
      ContDiffOn ℝ ω Q11 (Ioo a b) →
      (∀ ζ : R2, ∀ s ∈ Ioo a b, f ζ s = ζ 0 ^ 2 * Q00 s + ζ 0 * ζ 1 * Q01 s + ζ 1 ^ 2 * Q11 s) →
      ∀ (k : ℕ) (η : R2) {s₀ : ℝ}, s₀ ∈ Ioo a b →
      ContinuousAt (fun p : R2 × ℝ ↦ iteratedDeriv k (f p.1) p.2) (η, s₀) := by
    intro f Q00 Q01 Q11 h00 h01 h11 hf k η s₀ hs₀
    have hev : (fun p : R2 × ℝ ↦ iteratedDeriv k (f p.1) p.2) =ᶠ[𝓝 (η, s₀)]
        fun p : R2 × ℝ ↦
          p.1 0 ^ 2 * iteratedDeriv k Q00 p.2 +
          p.1 0 * p.1 1 * iteratedDeriv k Q01 p.2 +
          p.1 1 ^ 2 * iteratedDeriv k Q11 p.2 := by
      have hmem : (univ ×ˢ Ioo a b) ∈ 𝓝 (η, s₀) :=
        prod_mem_nhds univ_mem (isOpen_Ioo.mem_nhds hs₀)
      filter_upwards [hmem] with p hp
      have hp2 : p.2 ∈ Ioo a b := hp.2
      have hf_ev : f p.1 =ᶠ[𝓝 p.2]
          fun t ↦ p.1 0 ^ 2 * Q00 t + p.1 0 * p.1 1 * Q01 t + p.1 1 ^ 2 * Q11 t := by
        filter_upwards [isOpen_Ioo.mem_nhds hp2] with t ht
        exact hf p.1 t ht
      rw [hf_ev.iteratedDeriv_eq k]
      have h00_at : ContDiffAt ℝ k Q00 p.2 :=
        (h00.contDiffAt (isOpen_Ioo.mem_nhds hp2)).of_le le_top
      have h01_at : ContDiffAt ℝ k Q01 p.2 :=
        (h01.contDiffAt (isOpen_Ioo.mem_nhds hp2)).of_le le_top
      have h11_at : ContDiffAt ℝ k Q11 p.2 :=
        (h11.contDiffAt (isOpen_Ioo.mem_nhds hp2)).of_le le_top
      rw [iteratedDeriv_fun_add ((contDiffAt_const.mul h00_at).add (contDiffAt_const.mul h01_at))
            (contDiffAt_const.mul h11_at),
          iteratedDeriv_fun_add (contDiffAt_const.mul h00_at) (contDiffAt_const.mul h01_at)]
      simp only [iteratedDeriv_const_mul_field]
    refine ContinuousAt.congr ?_ hev.symm
    have hproj0 : Continuous fun p : R2 × ℝ ↦ p.1 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst
    have hproj1 : Continuous fun p : R2 × ℝ ↦ p.1 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_fst
    have hd00 : ContinuousAt (fun p : R2 × ℝ ↦ iteratedDeriv k Q00 p.2) (η, s₀) :=
      ContinuousAt.comp (g := iteratedDeriv k Q00) (f := Prod.snd) (x := (η, s₀))
        ((contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo k h00).continuousOn.continuousAt
          (isOpen_Ioo.mem_nhds hs₀))
        continuous_snd.continuousAt
    have hd01 : ContinuousAt (fun p : R2 × ℝ ↦ iteratedDeriv k Q01 p.2) (η, s₀) :=
      ContinuousAt.comp (g := iteratedDeriv k Q01) (f := Prod.snd) (x := (η, s₀))
        ((contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo k h01).continuousOn.continuousAt
          (isOpen_Ioo.mem_nhds hs₀))
        continuous_snd.continuousAt
    have hd11 : ContinuousAt (fun p : R2 × ℝ ↦ iteratedDeriv k Q11 p.2) (η, s₀) :=
      ContinuousAt.comp (g := iteratedDeriv k Q11) (f := Prod.snd) (x := (η, s₀))
        ((contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo k h11).continuousOn.continuousAt
          (isOpen_Ioo.mem_nhds hs₀))
        continuous_snd.continuousAt
    exact (((hproj0.pow 2).continuousAt.mul hd00).add
      ((hproj0.mul hproj1).continuousAt.mul hd01)).add
      ((hproj1.pow 2).continuousAt.mul hd11)
  refine ⟨fun i ζ ↦ ?_, fun i k η s₀ hs₀ ↦ ?_⟩
  · fin_cases i
    · exact (hpoly_cd hP1_cd00 hP1_cd01 hP1_cd11 ζ).congr fun s hs ↦ hF1 ζ s hs
    · exact (hpoly_cd hP2_cd00 hP2_cd01 hP2_cd11 ζ).congr fun s hs ↦ hF2 ζ s hs
    · exact (hpoly_cd hP3_cd00 hP3_cd01 hP3_cd11 ζ).congr fun s hs ↦ hF3 ζ s hs
  · fin_cases i
    · exact hpoly_cont hP1_cd00 hP1_cd01 hP1_cd11 hF1 k η hs₀
    · exact hpoly_cont hP2_cd00 hP2_cd01 hP2_cd11 hF2 k η hs₀
    · exact hpoly_cont hP3_cd00 hP3_cd01 hP3_cd11 hF3 k η hs₀

private theorem abs_iteratedDeriv_sub_le_of_vanish {g : ℝ → ℝ} {a b u v σ M : ℝ}
    (hu : a < u) (hv : v < b) (hσ : σ ∈ Icc u v)
    (hg : ContDiffOn ℝ ω g (Ioo a b)) {N : ℕ}
    (hvanish : ∀ j < N, iteratedDeriv j g σ = 0)
    (hM : ∀ t ∈ Icc u v, |iteratedDeriv N g t| ≤ M) :
    ∀ k ≤ N, ∀ s ∈ Icc u v, |iteratedDeriv (N - k) g s| ≤ M * |s - σ| ^ k := by
  intro k hk
  induction k with
  | zero =>
      intro s hs
      simpa using hM s hs
  | succ k ih =>
      intro s hs
      have hkN : k ≤ N := Nat.le_of_succ_le hk
      let r : ℕ := N - (k + 1)
      have hr_lt : r < N := by omega
      have hr_succ : r + 1 = N - k := by omega
      let h : ℝ → ℝ := iteratedDeriv r g
      have hh_sigma : h σ = 0 := hvanish r hr_lt
      have hh_cd : ContDiffOn ℝ ω h (Ioo a b) :=
        contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo r hg
      have hderiv_eq : deriv h = iteratedDeriv (N - k) g := by
        dsimp [h]
        rw [← iteratedDeriv_succ, hr_succ]
      have hsub_Ioo : Icc u v ⊆ Ioo a b := Icc_subset_Ioo hu hv
      have hh_cont : ContinuousOn h (Icc u v) := hh_cd.continuousOn.mono hsub_Ioo
      have hh_diff : ∀ x ∈ Ioo u v, HasDerivAt h (deriv h x) x := by
        intro x hx
        have hx_cd : ContDiffAt ℝ 1 h x :=
          (hh_cd.contDiffAt (isOpen_Ioo.mem_nhds (hsub_Ioo (Ioo_subset_Icc_self hx)))).of_le le_top
        exact (hx_cd.differentiableAt (by simp)).hasDerivAt
      rcases lt_trichotomy s σ with hlt | rfl | hgt
      · obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope h (deriv h) hlt
          (hh_cont.mono (Icc_subset_Icc hs.1 hσ.2))
          (fun x hx ↦ hh_diff x ⟨lt_of_le_of_lt hs.1 hx.1, lt_of_lt_of_le hx.2 hσ.2⟩)
        have hx_mem : x ∈ Icc u v := ⟨le_trans hs.1 hx.1.le, le_trans hx.2.le hσ.2⟩
        have hx_dist : |x - σ| ≤ |s - σ| := by
          rw [abs_of_neg (sub_neg.mpr hx.2), abs_of_neg (sub_neg.mpr hlt)]
          linarith [hx.1]
        have hih := ih hkN x hx_mem
        rw [← hderiv_eq] at hih
        have hdh_le : |deriv h x| ≤ M * |s - σ| ^ k := by
          refine hih.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) hx_dist k) ?_)
          exact le_trans (abs_nonneg _) (hM σ hσ)
        have hhs_eq : h s = -(deriv h x * (σ - s)) := by
          rw [hslope, hh_sigma, zero_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne'), neg_neg]
        calc
          |h s| = |deriv h x| * |s - σ| := by
            rw [hhs_eq, abs_neg, abs_mul, abs_sub_comm]
          _ ≤ (M * |s - σ| ^ k) * |s - σ| :=
            mul_le_mul_of_nonneg_right hdh_le (abs_nonneg _)
          _ = M * |s - σ| ^ (k + 1) := by rw [pow_succ]; ring
      · have h0 : |h s| = 0 := by simpa [h] using congrArg abs hh_sigma
        have hrhs : 0 ≤ M * |s - s| ^ (k + 1) :=
          mul_nonneg (le_trans (abs_nonneg _) (hM s hσ)) (pow_nonneg (abs_nonneg _) _)
        change |h s| ≤ M * |s - s| ^ (k + 1)
        linarith
      · obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope h (deriv h) hgt
          (hh_cont.mono (Icc_subset_Icc hσ.1 hs.2))
          (fun x hx ↦ hh_diff x ⟨lt_of_le_of_lt hσ.1 hx.1, lt_of_lt_of_le hx.2 hs.2⟩)
        have hx_mem : x ∈ Icc u v := ⟨le_trans hσ.1 hx.1.le, le_trans hx.2.le hs.2⟩
        have hx_dist : |x - σ| ≤ |s - σ| := by
          rw [abs_of_pos (sub_pos.mpr hx.1), abs_of_pos (sub_pos.mpr hgt)]
          linarith [hx.2]
        have hih := ih hkN x hx_mem
        rw [← hderiv_eq] at hih
        have hdh_le : |deriv h x| ≤ M * |s - σ| ^ k := by
          refine hih.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) hx_dist k) ?_)
          exact le_trans (abs_nonneg _) (hM σ hσ)
        have hhs_eq : h s = deriv h x * (s - σ) := by
          rw [hslope, hh_sigma, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
        calc
          |h s| = |deriv h x| * |s - σ| := by rw [hhs_eq, abs_mul]
          _ ≤ (M * |s - σ| ^ k) * |s - σ| :=
            mul_le_mul_of_nonneg_right hdh_le (abs_nonneg _)
          _ = M * |s - σ| ^ (k + 1) := by rw [pow_succ]; ring

/-! ### Monotonicity of sublevel sets -/

theorem sublevelI_mono {φ : R2 → R2} {α₁ α₂ m σ : ℝ} {n₁ : ℕ} {δ₁ δ₂ C₁ C₂ : ℝ} {ζ : R2}
    (hδ : δ₁ ≤ δ₂) (hC : C₁ ≤ C₂) (j : Fin 5) :
    sublevelI φ α₁ α₂ m σ n₁ δ₁ ζ C₂ j ⊆ sublevelI φ α₁ α₂ m σ n₁ δ₂ ζ C₁ j := by
  intro s hs
  rw [sublevelI_def] at hs ⊢
  refine ⟨⟨by linarith [hs.1.1], hs.1.2⟩, ?_⟩
  have hle : (C₁ / 4) * |s - σ| ^ n₁ ≤ (C₂ / 4) * |s - σ| ^ n₁ :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg _) n₁)
  have hc := hs.2
  rw [sublevelCond_def] at hc ⊢
  fin_cases j <;> dsimp only at hc ⊢ <;> linarith

theorem sublevelJ_mono {φ : R2 → R2} {α₁ α₂ m σ : ℝ} {n₂ : ℕ} {δ₁ δ₂ C₁ C₂ : ℝ} {ζ : R2}
    (hδ : δ₁ ≤ δ₂) (hC : C₁ ≤ C₂) (j : Fin 5) :
    sublevelJ φ α₁ α₂ m σ n₂ δ₁ ζ C₂ j ⊆ sublevelJ φ α₁ α₂ m σ n₂ δ₂ ζ C₁ j := by
  intro s hs
  rw [sublevelJ_def] at hs ⊢
  refine ⟨⟨hs.1.1, by linarith [hs.1.2]⟩, ?_⟩
  have hle : (C₁ / 4) * |s - σ| ^ n₂ ≤ (C₂ / 4) * |s - σ| ^ n₂ :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg _) n₂)
  have hc := hs.2
  rw [sublevelCond_def] at hc ⊢
  fin_cases j <;> dsimp only at hc ⊢ <;> linarith

theorem sublevelK_mono {φ : R2 → R2} {α₁ α₂ m c d τ δ₁ δ₂ C₁ C₂ : ℝ} {ζ : R2}
    (hδ : δ₁ ≤ δ₂) (hC : C₁ ≤ C₂) (j : Fin 5) :
    sublevelK φ α₁ α₂ m c d τ δ₁ ζ C₂ j ⊆ sublevelK φ α₁ α₂ m c d τ δ₂ ζ C₁ j := by
  intro s hs
  rw [sublevelK_def] at hs ⊢
  refine ⟨⟨⟨by linarith [hs.1.1.1], by linarith [hs.1.1.2]⟩, hs.1.2⟩, ?_⟩
  have hc := hs.2
  rw [sublevelCond_def] at hc ⊢
  fin_cases j <;> dsimp only at hc ⊢ <;> linarith

/-! ### Lemma `\ref{CeW}` and Remark `\ref{CetaD}` -/

private theorem exists_local_sublevel_side_components {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    {n : ℕ} (hn : 1 ≤ n) {D₁ δ₀ : ℝ} (hD₁ : 0 < D₁) (hδ₀ : 0 < δ₀)
    {isLeft : Bool}
    (hδ₀_ab : if isLeft then a < σ - δ₀ else σ + δ₀ < b)
    (hH : ∀ s ∈ (if isLeft then Ioo (σ - δ₀) σ else Ioo σ (σ + δ₀)),
      ∀ ζ ∈ unitCircle2, D₁ * |s - σ| ^ n ≤ |sliceH φ α₁ α₂ m ζ s|)
    {η : R2} (hη : η ∈ unitCircle2) :
    ∃ δ_η C_η : ℝ, 0 < δ_η ∧ δ_η ≤ δ₀ ∧ 0 < C_η ∧ C_η ≤ D₁ ∧
      ∃ W_η : Set R2, IsOpen W_η ∧ η ∈ W_η ∧
        ∀ ζ ∈ W_η, ∀ j : Fin 5,
          ∃ (k : ℕ) (u v : Fin k → ℝ),
            k ≤ n ∧
            (∀ l, (if isLeft then σ - δ_η else σ) ≤ u l ∧ u l < v l ∧
              v l ≤ (if isLeft then σ else σ + δ_η)) ∧
            Pairwise (Function.onFun Disjoint fun l ↦ Ioo (u l) (v l)) ∧
            {s ∈ (if isLeft then Ioo (σ - δ_η) σ else Ioo σ (σ + δ_η)) |
              sublevelCond φ α₁ α₂ m ζ ((C_η / 4) * |s - σ| ^ n) j s} =
              ⋃ l : Fin k, Ioo (u l) (v l) := by
  classical
  obtain ⟨hac, hcσ, hσd, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  have hσ_ab : σ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨hf_cd, hf_joint⟩ := contDiffOn_and_joint_continuousAt_sliceF (m := m) hH1
  let f : Fin 3 → R2 → ℝ → ℝ := fun i ζ s ↦
    match i with
    | 0 => sliceF1 φ α₁ m ζ s
    | 1 => sliceF2 φ α₂ m ζ s
    | 2 => sliceF3 φ α₁ α₂ ζ s
  have hex_nz : ∃ i : Fin 3, ∃ k ≤ n, iteratedDeriv k (f i η) σ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    let r : ℝ := min (δ₀ / 2) (min ((σ - a) / 2) ((b - σ) / 2))
    have hr_pos : 0 < r :=
      lt_min (half_pos hδ₀) (lt_min (half_pos (sub_pos.mpr hσ_ab.1))
        (half_pos (sub_pos.mpr hσ_ab.2)))
    have hu_gt : a < σ - r := by
      linarith [min_le_right (δ₀ / 2) (min ((σ - a) / 2) ((b - σ) / 2)),
        min_le_left ((σ - a) / 2) ((b - σ) / 2)]
    have hv_lt : σ + r < b := by
      linarith [min_le_right (δ₀ / 2) (min ((σ - a) / 2) ((b - σ) / 2)),
        min_le_right ((σ - a) / 2) ((b - σ) / 2)]
    have hσ_mem : σ ∈ Icc (σ - r) (σ + r) := ⟨by linarith, by linarith⟩
    have hM_ex : ∀ i : Fin 3, ∃ M : ℝ, 0 ≤ M ∧
        ∀ t ∈ Icc (σ - r) (σ + r), |iteratedDeriv (n + 1) (f i η) t| ≤ M := by
      intro i
      have hcont : ContinuousOn (fun t ↦ |iteratedDeriv (n + 1) (f i η) t|)
          (Icc (σ - r) (σ + r)) :=
        (contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo (n + 1)
          (hf_cd i η)).continuousOn.norm.mono (Icc_subset_Ioo hu_gt hv_lt)
      obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (by linarith)) hcont
      exact ⟨|iteratedDeriv (n + 1) (f i η) t₀|, abs_nonneg _, fun t ht ↦ hmax ht⟩
    choose M hM_nn hM_le using hM_ex
    have hrem : ∀ (i : Fin 3) (s : ℝ), s ∈ Icc (σ - r) (σ + r) →
        |f i η s| ≤ M i * |s - σ| ^ (n + 1) := by
      intro i s hs
      have h1 := abs_iteratedDeriv_sub_le_of_vanish hu_gt hv_lt hσ_mem (hf_cd i η)
        (N := n + 1) (fun j hj ↦ hall0 i j (Nat.lt_succ_iff.mp hj)) (hM_le i) (n + 1) le_rfl s hs
      simpa using h1
    let Msum : ℝ := M 0 + M 1 + M 2
    have hMsum_nn : 0 ≤ Msum := by dsimp [Msum]; linarith [hM_nn 0, hM_nn 1, hM_nn 2]
    let ε : ℝ := min (r / 2) (D₁ / (2 * (Msum + 1)))
    have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (div_pos hD₁ (by linarith))
    have hε_lt_δ₀ : ε < δ₀ := by
      have : r ≤ δ₀ / 2 := min_le_left _ _
      linarith [min_le_left (r / 2) (D₁ / (2 * (Msum + 1)))]
    have hε_lt_r : ε < r := by linarith [min_le_left (r / 2) (D₁ / (2 * (Msum + 1)))]
    let s₀ : ℝ := if isLeft then σ - ε else σ + ε
    have hs₀_side : s₀ ∈ (if isLeft then Ioo (σ - δ₀) σ else Ioo σ (σ + δ₀)) := by
      cases isLeft <;> dsimp [s₀] <;> constructor <;> linarith
    have hs₀_Icc : s₀ ∈ Icc (σ - r) (σ + r) := by
      cases isLeft <;> dsimp [s₀] <;> constructor <;> linarith
    have hs₀_dist : |s₀ - σ| = ε := by
      cases isLeft <;> dsimp [s₀]
      · rw [add_sub_cancel_left, abs_of_pos hε_pos]
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
    have hH_ge := hH s₀ hs₀_side η hη
    have htri : |sliceH φ α₁ α₂ m η s₀| ≤ |f 0 η s₀| + |f 1 η s₀| + |f 2 η s₀| := by
      dsimp [f]
      rw [← sliceF1_sub_sliceF2_add_sliceF3_eq_sliceH]
      calc
        |sliceF1 φ α₁ m η s₀ - sliceF2 φ α₂ m η s₀ + sliceF3 φ α₁ α₂ η s₀|
          ≤ |sliceF1 φ α₁ m η s₀ - sliceF2 φ α₂ m η s₀| + |sliceF3 φ α₁ α₂ η s₀| := abs_add_le _ _
        _ ≤ (|sliceF1 φ α₁ m η s₀| + |sliceF2 φ α₂ m η s₀|) + |sliceF3 φ α₁ α₂ η s₀| := by
            gcongr; exact abs_sub _ _
    have hH_le : |sliceH φ α₁ α₂ m η s₀| ≤ Msum * ε ^ (n + 1) := by
      have h0 := hrem 0 s₀ hs₀_Icc
      have h1 := hrem 1 s₀ hs₀_Icc
      have h2 := hrem 2 s₀ hs₀_Icc
      rw [hs₀_dist] at h0 h1 h2
      dsimp [Msum]
      linarith
    rw [hs₀_dist] at hH_ge
    have hpow_pos : 0 < ε ^ n := pow_pos hε_pos n
    have hsmall : Msum * ε < D₁ := by
      have hε_le : ε ≤ D₁ / (2 * (Msum + 1)) := min_le_right _ _
      have hmul : Msum * ε ≤ Msum * (D₁ / (2 * (Msum + 1))) :=
        mul_le_mul_of_nonneg_left hε_le hMsum_nn
      have hlt2 : Msum * (D₁ / (2 * (Msum + 1))) < D₁ := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have hlt_pow : Msum * ε ^ (n + 1) < D₁ * ε ^ n := by
      calc
        Msum * ε ^ (n + 1) = (Msum * ε) * ε ^ n := by rw [pow_succ]; ring
        _ < D₁ * ε ^ n := mul_lt_mul_of_pos_right hsmall hpow_pos
    linarith
  let pred : Fin 3 → Prop := fun i ↦ ∃ k ≤ n, iteratedDeriv k (f i η) σ ≠ 0
  let k_of : Fin 3 → ℕ := fun i ↦ if hi : pred i then Nat.find hi else n
  have hk_le : ∀ i : Fin 3, k_of i ≤ n := by
    intro i
    dsimp [k_of]
    by_cases hi : pred i
    · simp only [hi, ↓reduceDIte]; exact (Nat.find_spec hi).1
    · simp only [hi, ↓reduceDIte]; exact le_rfl
  let cand : Fin 3 → ℝ := fun i ↦
    if pred i then |iteratedDeriv (k_of i) (f i η) σ| / ((k_of i).factorial : ℝ) else D₁
  have hcand_pos : ∀ i : Fin 3, 0 < cand i := by
    intro i
    dsimp [cand]
    by_cases hi : pred i
    · have hne : iteratedDeriv (k_of i) (f i η) σ ≠ 0 := by
        dsimp [k_of]; simp only [hi, ↓reduceDIte]; exact (Nat.find_spec hi).2
      simp only [hi, ↓reduceIte]
      exact div_pos (abs_pos.mpr hne) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    · simp only [hi, ↓reduceIte]
      exact hD₁
  let C_η : ℝ := min D₁ (min (cand 0) (min (cand 1) (cand 2)))
  have hC_pos : 0 < C_η :=
    lt_min hD₁ (lt_min (hcand_pos 0) (lt_min (hcand_pos 1) (hcand_pos 2)))
  have hC_le_D₁ : C_η ≤ D₁ := min_le_left _ _
  have hC_le_cand : ∀ i : Fin 3, C_η ≤ cand i := by
    intro i
    fin_cases i
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let sgn : ℝ := if isLeft then (-1 : ℝ) ^ n else 1
  have hsgn_abs : |sgn| = 1 := by
    cases isLeft <;> dsimp [sgn] <;> simp
  have hsgn_ne : sgn ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hsgn_abs; norm_num at hsgn_abs
  let F_aux : Fin 3 → Bool → R2 → ℝ → ℝ := fun i pos ζ s ↦
    (if pos then 1 else -1) * f i ζ s - (C_η / 4) * sgn * (s - σ) ^ n
  have hF_aux_nz : ∀ (i : Fin 3) (pos : Bool),
      iteratedDeriv (k_of i) (F_aux i pos η) σ ≠ 0 := by
    intro i pos
    let eps : ℝ := if pos then 1 else -1
    have heps_abs : |eps| = 1 := by cases pos <;> dsimp [eps] <;> norm_num
    have hF_eq : F_aux i pos η =
        fun s ↦ eps * f i η s + (-((C_η / 4) * sgn)) * (s - σ) ^ n := by
      ext s; dsimp [F_aux, eps]; ring
    have hf_cd_σ : ContDiffAt ℝ (k_of i) (f i η) σ :=
      ((hf_cd i η).contDiffAt (isOpen_Ioo.mem_nhds hσ_ab)).of_le le_top
    have hp_cd_σ : ContDiffAt ℝ (k_of i) (fun s : ℝ ↦ (s - σ) ^ n) σ :=
      ((contDiff_id.sub contDiff_const).pow n).contDiffAt
    rw [hF_eq, iteratedDeriv_fun_add (contDiffAt_const.mul hf_cd_σ) (contDiffAt_const.mul hp_cd_σ),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_sub_pow_self n (k_of i) σ]
    by_cases hi : pred i
    · have hk_eq : k_of i = Nat.find hi := by dsimp [k_of]; simp only [hi, ↓reduceDIte]
      have hne_f : iteratedDeriv (k_of i) (f i η) σ ≠ 0 := by
        rw [hk_eq]; exact (Nat.find_spec hi).2
      by_cases hkn : k_of i = n
      · simp only [hkn, ↓reduceIte]
        have hfact_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
        have hcand_i : C_η ≤ |iteratedDeriv (k_of i) (f i η) σ| / ((k_of i).factorial : ℝ) := by
          have h1 := hC_le_cand i
          dsimp [cand] at h1
          simpa only [hi, ↓reduceIte] using h1
        rw [hkn, le_div_iff₀ hfact_pos] at hcand_i
        have hpos_prod : 0 < C_η * (n.factorial : ℝ) := mul_pos hC_pos hfact_pos
        intro h0
        have heq1 : eps * iteratedDeriv n (f i η) σ =
            ((C_η / 4) * sgn) * (n.factorial : ℝ) := by linarith
        have habs1 := congrArg abs heq1
        have hfact_abs : |(n.factorial : ℝ)| = n.factorial := abs_of_pos hfact_pos
        rw [abs_mul, heps_abs, one_mul, abs_mul, abs_mul,
          abs_of_pos (a := C_η / 4) (by linarith), hsgn_abs, mul_one, hfact_abs] at habs1
        linarith
      · simp only [hkn, ↓reduceIte, mul_zero, add_zero]
        exact mul_ne_zero (by cases pos <;> dsimp [eps] <;> norm_num) hne_f
    · have hk_eq : k_of i = n := by dsimp [k_of]; simp only [hi, ↓reduceDIte]
      have hf_zero : iteratedDeriv n (f i η) σ = 0 := by
        by_contra hnz
        exact hi ⟨n, le_rfl, hnz⟩
      rw [hk_eq, hf_zero, mul_zero, zero_add]
      simp only [↓reduceIte]
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by linarith) hsgn_ne))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hF_cont : ∀ (i : Fin 3) (pos : Bool),
      ContinuousAt (fun p : R2 × ℝ ↦ iteratedDeriv (k_of i) (F_aux i pos p.1) p.2) (η, σ) := by
    intro i pos
    let eps : ℝ := if pos then 1 else -1
    have hev : (fun p : R2 × ℝ ↦ iteratedDeriv (k_of i) (F_aux i pos p.1) p.2) =ᶠ[𝓝 (η, σ)]
        fun p : R2 × ℝ ↦
          eps * iteratedDeriv (k_of i) (f i p.1) p.2 +
            (-((C_η / 4) * sgn)) * iteratedDeriv (k_of i) (fun s : ℝ ↦ (s - σ) ^ n) p.2 := by
      have hmem : (univ ×ˢ Ioo a b) ∈ 𝓝 (η, σ) :=
        prod_mem_nhds univ_mem (isOpen_Ioo.mem_nhds hσ_ab)
      filter_upwards [hmem] with p hp
      have hF_eq : F_aux i pos p.1 =
          fun s ↦ eps * f i p.1 s + (-((C_η / 4) * sgn)) * (s - σ) ^ n := by
        ext s; dsimp [F_aux, eps]; ring
      have hf_at : ContDiffAt ℝ (k_of i) (f i p.1) p.2 :=
        ((hf_cd i p.1).contDiffAt (isOpen_Ioo.mem_nhds hp.2)).of_le le_top
      have hp_at : ContDiffAt ℝ (k_of i) (fun s : ℝ ↦ (s - σ) ^ n) p.2 :=
        ((contDiff_id.sub contDiff_const).pow n).contDiffAt
      rw [hF_eq, iteratedDeriv_fun_add (contDiffAt_const.mul hf_at) (contDiffAt_const.mul hp_at),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    refine ContinuousAt.congr ?_ hev.symm
    have h1 : ContinuousAt (fun p : R2 × ℝ ↦ iteratedDeriv (k_of i) (f i p.1) p.2) (η, σ) :=
      hf_joint i (k_of i) η hσ_ab
    have h2 : ContinuousAt
        (fun p : R2 × ℝ ↦ iteratedDeriv (k_of i) (fun s : ℝ ↦ (s - σ) ^ n) p.2) (η, σ) :=
      (((contDiff_id.sub contDiff_const).pow n).continuous_iteratedDeriv (k_of i)
        le_top).continuousAt.comp continuous_snd.continuousAt
    exact (continuousAt_const.mul h1).add (continuousAt_const.mul h2)
  have hball_ex : ∀ (i : Fin 3) (pos : Bool), ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧
      ∀ ζ ∈ Metric.ball η ρ, ∀ s ∈ Ioo (σ - δ) (σ + δ),
        iteratedDeriv (k_of i) (F_aux i pos ζ) s ≠ 0 := by
    intro i pos
    have hne_at : (fun p : R2 × ℝ ↦ iteratedDeriv (k_of i) (F_aux i pos p.1) p.2) (η, σ) ≠ 0 :=
      hF_aux_nz i pos
    have hopen := (hF_cont i pos).preimage_mem_nhds (isOpen_ne.mem_nhds hne_at)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hopen
    rcases hopen with ⟨U, hU, V, hV, hsub⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨ρ, hρ, hU_sub⟩
    rcases (nhds_basis_Ioo_pos σ).mem_iff.mp hV with ⟨δ, hδ, hV_sub⟩
    exact ⟨ρ, δ, hρ, hδ, fun ζ hζ s hs ↦ hsub (mk_mem_prod (hU_sub hζ) (hV_sub hs))⟩
  choose ρ_ip δ_ip hρ_pos hδ_pos hne_ip using hball_ex
  let ρ_η : ℝ := min
    (min (ρ_ip 0 true) (ρ_ip 0 false))
    (min (min (ρ_ip 1 true) (ρ_ip 1 false)) (min (ρ_ip 2 true) (ρ_ip 2 false)))
  let δ_η : ℝ := min δ₀ (min
    (min (δ_ip 0 true) (δ_ip 0 false))
    (min (min (δ_ip 1 true) (δ_ip 1 false)) (min (δ_ip 2 true) (δ_ip 2 false))))
  have hρ_η : 0 < ρ_η := by
    dsimp [ρ_η]
    exact lt_min (lt_min (hρ_pos 0 true) (hρ_pos 0 false))
      (lt_min (lt_min (hρ_pos 1 true) (hρ_pos 1 false)) (lt_min (hρ_pos 2 true) (hρ_pos 2 false)))
  have hδ_η : 0 < δ_η := by
    dsimp [δ_η]
    exact lt_min hδ₀ (lt_min (lt_min (hδ_pos 0 true) (hδ_pos 0 false))
      (lt_min (lt_min (hδ_pos 1 true) (hδ_pos 1 false)) (lt_min (hδ_pos 2 true) (hδ_pos 2 false))))
  have hδ_η_le_δ₀ : δ_η ≤ δ₀ := min_le_left _ _
  have hne_all : ∀ (i : Fin 3) (pos : Bool), ∀ ζ ∈ Metric.ball η ρ_η,
      ∀ s ∈ Ioo (σ - δ_η) (σ + δ_η), iteratedDeriv (k_of i) (F_aux i pos ζ) s ≠ 0 := by
    intro i pos ζ hζ s hs
    have hρ_le : ρ_η ≤ ρ_ip i pos := by
      fin_cases i <;> cases pos <;> dsimp only [ρ_η]
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_le : δ_η ≤ δ_ip i pos := by
      fin_cases i <;> cases pos <;> dsimp only [δ_η]
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
      · exact le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
      · exact le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      · exact le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    exact hne_ip i pos ζ (Metric.ball_subset_ball hρ_le hζ) s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨δ_η, C_η, hδ_η, hδ_η_le_δ₀, hC_pos, hC_le_D₁, Metric.ball η ρ_η, Metric.isOpen_ball,
    Metric.mem_ball_self hρ_η, ?_⟩
  intro ζ hζ j
  let u : ℝ := if isLeft then σ - δ_η else σ
  let v : ℝ := if isLeft then σ else σ + δ_η
  have huv : u < v := by cases isLeft <;> dsimp [u, v] <;> linarith
  have huv_sub_Ioo : Ioo u v ⊆ Ioo (σ - δ_η) (σ + δ_η) := by
    intro s hs
    cases isLeft <;> dsimp [u, v] at hs <;> constructor <;> linarith [hs.1, hs.2]
  have huv_sub_ab : Ioo u v ⊆ Ioo a b := by
    intro s hs
    cases isLeft
    · dsimp [u, v] at hs; dsimp at hδ₀_ab; constructor <;> linarith [hs.1, hs.2]
    · dsimp [u, v] at hs; dsimp at hδ₀_ab; constructor <;> linarith [hs.1, hs.2]
  have hsgn_pow : ∀ s ∈ Ioo u v, |s - σ| ^ n = sgn * (s - σ) ^ n := by
    intro s hs
    cases isLeft
    · dsimp [u, v] at hs; dsimp [sgn]
      rw [abs_of_pos (sub_pos.mpr hs.1), one_mul]
    · dsimp [u, v] at hs; dsimp [sgn]
      rw [abs_of_neg (sub_neg.mpr hs.2), neg_eq_neg_one_mul, mul_pow]
  let idx : Fin 5 → Fin 3 × Bool := fun j ↦
    match j with
    | 0 => (0, true)
    | 1 => (0, false)
    | 2 => (1, true)
    | 3 => (2, true)
    | 4 => (2, false)
  let g : ℝ → ℝ := F_aux (idx j).1 (idx j).2 ζ
  have hg_cd : ContDiffOn ℝ ω g (Ioo u v) := by
    let eps : ℝ := if (idx j).2 then 1 else -1
    have hF_eq : g = fun s ↦ eps * f (idx j).1 ζ s + (-((C_η / 4) * sgn)) * (s - σ) ^ n := by
      ext s; dsimp [g, F_aux, eps]; ring
    rw [hF_eq]
    have hcd_f : ContDiffOn ℝ ω (f (idx j).1 ζ) (Ioo a b) := hf_cd (idx j).1 ζ
    exact (contDiffOn_const.mul (hcd_f.mono huv_sub_ab)).add
      (contDiffOn_const.mul ((contDiff_id.sub contDiff_const).pow n).contDiffOn)
  have hIoo_eq : (if isLeft then Ioo (σ - δ_η) σ else Ioo σ (σ + δ_η)) = Ioo u v := by
    cases isLeft <;> rfl
  have hset_eq : {s ∈ (if isLeft then Ioo (σ - δ_η) σ else Ioo σ (σ + δ_η)) |
      sublevelCond φ α₁ α₂ m ζ ((C_η / 4) * |s - σ| ^ n) j s} =
      {s ∈ Ioo u v | 0 < g s} := by
    rw [hIoo_eq]
    ext s
    simp only [mem_ofPred_eq]
    refine and_congr_right fun hs ↦ ?_
    rw [sublevelCond_def, hsgn_pow s hs]
    fin_cases j <;> dsimp [g, F_aux, idx, f] <;> constructor <;> intro h <;> linarith
  rw [hset_eq]
  exact open_pos_set_eq_iUnion_Ioo_of_iteratedDeriv_ne_zero hn (hk_le (idx j).1) huv
    (hg_cd.of_le le_top) (fun s hs ↦ hne_all (idx j).1 (idx j).2 ζ hζ s (huv_sub_Ioo hs))

/-- **Lemma `\ref{CeW}` `(i)` and Remark `\ref{CetaD}` (left of $\sigma$)**: for $\sigma \in (c, d]$
and $\eta \in S^1$, there exist $\delta_\eta > 0$, $0 < C_\eta \le D_1$, and an open neighborhood
$W_\eta$ of $\eta$ in $\mathbb{R}^2$ such that for all $\zeta \in W_\eta$ and
$j \in \{1, \dots, 5\}$, $I_j^{\delta_\eta, \zeta, C_\eta}$ is a union of at most $n_1$
pairwise disjoint open intervals in $(\sigma - \delta_\eta, \sigma)$. -/
theorem exists_local_sublevelI_components {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH3 : HasHypH3 φ α₁ α₂ a b c d σ) (_hcσ : c < σ)
    {n₁ : ℕ} (hn₁ : 1 ≤ n₁) {D₁ δ₀ : ℝ} (hD₁ : 0 < D₁) (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ σ - c)
    (hH : ∀ s ∈ Ioo (σ - δ₀) σ, ∀ ζ ∈ unitCircle2,
      D₁ * |s - σ| ^ n₁ ≤ |sliceH φ α₁ α₂ m ζ s|)
    {η : R2} (hη : η ∈ unitCircle2) :
    ∃ δ_η C_η : ℝ, 0 < δ_η ∧ δ_η ≤ δ₀ ∧ 0 < C_η ∧ C_η ≤ D₁ ∧
      ∃ W_η : Set R2, IsOpen W_η ∧ η ∈ W_η ∧
        ∀ ζ ∈ W_η, ∀ j : Fin 5,
          ∃ (k : ℕ) (u v : Fin k → ℝ),
            k ≤ n₁ ∧
            (∀ l, σ - δ_η ≤ u l ∧ u l < v l ∧ v l ≤ σ) ∧
            Pairwise (Function.onFun Disjoint fun l ↦ Ioo (u l) (v l)) ∧
            sublevelI φ α₁ α₂ m σ n₁ δ_η ζ C_η j = ⋃ l : Fin k, Ioo (u l) (v l) := by
  obtain ⟨hac, _, _, _, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  obtain ⟨δ_η, C_η, hδ_η, hδ_le, hC_pos, hC_le, W_η, hW_open, hηW, hcomp⟩ :=
    exists_local_sublevel_side_components hH1 hH3 hn₁ hD₁ hδ₀ (isLeft := true)
      (by dsimp; linarith) (by simpa using hH) hη
  refine ⟨δ_η, C_η, hδ_η, hδ_le, hC_pos, hC_le, W_η, hW_open, hηW, fun ζ hζ j ↦ ?_⟩
  simpa [sublevelI_def] using hcomp ζ hζ j

/-- **Lemma `\ref{CeW}` `(i)` and Remark `\ref{CetaD}` (right of $\sigma$)**: for
$\sigma \in [c, d)$ and $\eta \in S^1$, there exist $\delta_\eta > 0$, $0 < C_\eta \le D_1$, and an
open neighborhood $W_\eta$ of $\eta$ in $\mathbb{R}^2$ such that for all $\zeta \in W_\eta$ and
$j \in \{1, \dots, 5\}$, $J_j^{\delta_\eta, \zeta, C_\eta}$ is a union of at most $n_2$
pairwise disjoint open intervals in $(\sigma, \sigma + \delta_\eta)$. -/
theorem exists_local_sublevelJ_components {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH3 : HasHypH3 φ α₁ α₂ a b c d σ) (_hσd : σ < d)
    {n₂ : ℕ} (hn₂ : 1 ≤ n₂) {D₁ δ₀ : ℝ} (hD₁ : 0 < D₁) (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ d - σ)
    (hH : ∀ s ∈ Ioo σ (σ + δ₀), ∀ ζ ∈ unitCircle2,
      D₁ * |s - σ| ^ n₂ ≤ |sliceH φ α₁ α₂ m ζ s|)
    {η : R2} (hη : η ∈ unitCircle2) :
    ∃ δ_η C_η : ℝ, 0 < δ_η ∧ δ_η ≤ δ₀ ∧ 0 < C_η ∧ C_η ≤ D₁ ∧
      ∃ W_η : Set R2, IsOpen W_η ∧ η ∈ W_η ∧
        ∀ ζ ∈ W_η, ∀ j : Fin 5,
          ∃ (k : ℕ) (u v : Fin k → ℝ),
            k ≤ n₂ ∧
            (∀ l, σ ≤ u l ∧ u l < v l ∧ v l ≤ σ + δ_η) ∧
            Pairwise (Function.onFun Disjoint fun l ↦ Ioo (u l) (v l)) ∧
            sublevelJ φ α₁ α₂ m σ n₂ δ_η ζ C_η j = ⋃ l : Fin k, Ioo (u l) (v l) := by
  obtain ⟨_, _, _, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  obtain ⟨δ_η, C_η, hδ_η, hδ_le, hC_pos, hC_le, W_η, hW_open, hηW, hcomp⟩ :=
    exists_local_sublevel_side_components hH1 hH3 hn₂ hD₁ hδ₀ (isLeft := false)
      (by dsimp; linarith) (by simpa using hH) hη
  refine ⟨δ_η, C_η, hδ_η, hδ_le, hC_pos, hC_le, W_η, hW_open, hηW, fun ζ hζ j ↦ ?_⟩
  simpa [sublevelJ_def] using hcomp ζ hζ j

/-- **Lemma `\ref{CeW}` `(ii)` and Remark `\ref{CetaD}`**: for $\tau \in F \subseteq [c, d]
\setminus \{\sigma\}$ and $\eta \in S^1$, there exist $\delta_{\eta, \tau} \in (0, \delta_{\max}]$,
$0 < C_{\eta, \tau} \le D_2$, and an open neighborhood $W_{\eta, \tau}$ of $\eta$ in $\mathbb{R}^2$
such that for all $\zeta \in W_{\eta, \tau}$ and $j \in \{1, \dots, 5\}$,
$K_j^{\tau, \delta_{\eta, \tau}, \zeta, C_{\eta, \tau}}$ is either empty or all of
$(\tau - \delta_{\eta, \tau}, \tau + \delta_{\eta, \tau}) \cap [c, d]$. -/
theorem exists_local_sublevelK_connected {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    {F : Set ℝ} (hF_sub : F ⊆ Icc c d \ {σ}) {D₂ : ℝ} (hD₂ : 0 < D₂)
    (_hH : ∀ s ∈ F, ∀ ζ ∈ unitCircle2, D₂ ≤ |sliceH φ α₁ α₂ m ζ s|)
    {τ δ_max : ℝ} (hτ : τ ∈ F) (hδ_max : 0 < δ_max)
    {η : R2} (_hη : η ∈ unitCircle2) :
    ∃ δ_ητ C_ητ : ℝ, 0 < δ_ητ ∧ δ_ητ ≤ δ_max ∧ 0 < C_ητ ∧ C_ητ ≤ D₂ ∧
      ∃ W_ητ : Set R2, IsOpen W_ητ ∧ η ∈ W_ητ ∧
        ∀ ζ ∈ W_ητ, ∀ j : Fin 5,
          sublevelK φ α₁ α₂ m c d τ δ_ητ ζ C_ητ j = ∅ ∨
            sublevelK φ α₁ α₂ m c d τ δ_ητ ζ C_ητ j = Ioo (τ - δ_ητ) (τ + δ_ητ) ∩ Icc c d := by
  classical
  obtain ⟨hac, _, _, hdb, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  have hτ_cd : τ ∈ Icc c d := (hF_sub hτ).1
  have hτ_ab : τ ∈ Ioo a b := ⟨lt_of_lt_of_le hac hτ_cd.1, lt_of_le_of_lt hτ_cd.2 hdb⟩
  obtain ⟨hf_cd, hf_joint⟩ := contDiffOn_and_joint_continuousAt_sliceF (m := m) hH1
  let f : Fin 3 → R2 → ℝ → ℝ := fun i ζ s ↦
    match i with
    | 0 => sliceF1 φ α₁ m ζ s
    | 1 => sliceF2 φ α₂ m ζ s
    | 2 => sliceF3 φ α₁ α₂ ζ s
  let cand : Fin 3 → ℝ := fun i ↦ if f i η τ ≠ 0 then |f i η τ| else D₂
  have hcand_pos : ∀ i : Fin 3, 0 < cand i := by
    intro i
    dsimp [cand]
    by_cases hne : f i η τ = 0
    · simp only [hne, not_true_eq_false, ↓reduceIte, hD₂]
    · simp only [hne, not_false_eq_true, ↓reduceIte]
      exact abs_pos.mpr hne
  let C_ητ : ℝ := min D₂ (min (cand 0) (min (cand 1) (cand 2)))
  have hC_pos : 0 < C_ητ :=
    lt_min hD₂ (lt_min (hcand_pos 0) (lt_min (hcand_pos 1) (hcand_pos 2)))
  have hC_le_D₂ : C_ητ ≤ D₂ := min_le_left _ _
  have hC_le_cand : ∀ i : Fin 3, C_ητ ≤ cand i := by
    intro i
    fin_cases i
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let F_aux : Fin 3 → Bool → R2 → ℝ → ℝ := fun i pos ζ s ↦
    (if pos then 1 else -1) * f i ζ s - C_ητ / 4
  have hF_aux_nz : ∀ (i : Fin 3) (pos : Bool), F_aux i pos η τ ≠ 0 := by
    intro i pos
    dsimp [F_aux]
    by_cases hne : f i η τ ≠ 0
    · have hle : C_ητ ≤ |f i η τ| := by
        have h1 := hC_le_cand i
        dsimp [cand] at h1
        simpa only [hne, not_false_eq_true, ↓reduceIte] using h1
      intro h0
      have heq1 : (if pos then (1 : ℝ) else -1) * f i η τ = C_ητ / 4 := by linarith
      have habs := congrArg abs heq1
      have heps : |(if pos then (1 : ℝ) else -1)| = 1 := by cases pos <;> norm_num
      rw [abs_mul, heps, one_mul, abs_of_pos (show 0 < C_ητ / 4 by linarith)] at habs
      linarith
    · push Not at hne
      rw [hne, mul_zero, zero_sub]
      linarith
  have hball_ex : ∀ (i : Fin 3) (pos : Bool), ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧
      ∀ ζ ∈ Metric.ball η ρ, ∀ s ∈ Ioo (τ - δ) (τ + δ), F_aux i pos ζ s ≠ 0 := by
    intro i pos
    have hcont_at : ContinuousAt (fun p : R2 × ℝ ↦ F_aux i pos p.1 p.2) (η, τ) := by
      have h1 : ContinuousAt (fun p : R2 × ℝ ↦ f i p.1 p.2) (η, τ) := by
        simpa only [f, iteratedDeriv_zero] using hf_joint i 0 η hτ_ab
      exact (continuousAt_const.mul h1).sub continuousAt_const
    have hopen := hcont_at.preimage_mem_nhds (isOpen_ne.mem_nhds (hF_aux_nz i pos))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hopen
    rcases hopen with ⟨U, hU, V, hV, hsub⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨ρ, hρ, hU_sub⟩
    rcases (nhds_basis_Ioo_pos τ).mem_iff.mp hV with ⟨δ, hδ, hV_sub⟩
    exact ⟨ρ, δ, hρ, hδ, fun ζ hζ s hs ↦ hsub (mk_mem_prod (hU_sub hζ) (hV_sub hs))⟩
  choose ρ_ip δ_ip hρ_pos hδ_pos hne_ip using hball_ex
  let ρ_ητ : ℝ := min
    (min (ρ_ip 0 true) (ρ_ip 0 false))
    (min (min (ρ_ip 1 true) (ρ_ip 1 false)) (min (ρ_ip 2 true) (ρ_ip 2 false)))
  let δ_ητ : ℝ := min (min δ_max (min ((τ - a) / 2) ((b - τ) / 2))) (min
    (min (δ_ip 0 true) (δ_ip 0 false))
    (min (min (δ_ip 1 true) (δ_ip 1 false)) (min (δ_ip 2 true) (δ_ip 2 false))))
  have hρ_ητ : 0 < ρ_ητ := by
    dsimp [ρ_ητ]
    exact lt_min (lt_min (hρ_pos 0 true) (hρ_pos 0 false))
      (lt_min (lt_min (hρ_pos 1 true) (hρ_pos 1 false)) (lt_min (hρ_pos 2 true) (hρ_pos 2 false)))
  have hδ_ητ : 0 < δ_ητ := by
    dsimp [δ_ητ]
    exact lt_min (lt_min hδ_max (lt_min (half_pos (sub_pos.mpr hτ_ab.1))
        (half_pos (sub_pos.mpr hτ_ab.2))))
      (lt_min (lt_min (hδ_pos 0 true) (hδ_pos 0 false))
        (lt_min (lt_min (hδ_pos 1 true) (hδ_pos 1 false))
          (lt_min (hδ_pos 2 true) (hδ_pos 2 false))))
  have hδ_le_max : δ_ητ ≤ δ_max := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_ab : Ioo (τ - δ_ητ) (τ + δ_ητ) ⊆ Ioo a b := by
    intro s hs
    have h1 : δ_ητ ≤ (τ - a) / 2 :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : δ_ητ ≤ (b - τ) / 2 :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hne_all : ∀ (i : Fin 3) (pos : Bool), ∀ ζ ∈ Metric.ball η ρ_ητ,
      ∀ s ∈ Ioo (τ - δ_ητ) (τ + δ_ητ), F_aux i pos ζ s ≠ 0 := by
    intro i pos ζ hζ s hs
    have hρ_le : ρ_ητ ≤ ρ_ip i pos := by
      fin_cases i <;> cases pos <;> dsimp only [ρ_ητ]
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_le : δ_ητ ≤ δ_ip i pos := by
      fin_cases i <;> cases pos <;> dsimp only [δ_ητ]
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
      · exact le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
      · exact le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      · exact le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    exact hne_ip i pos ζ (Metric.ball_subset_ball hρ_le hζ) s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨δ_ητ, C_ητ, hδ_ητ, hδ_le_max, hC_pos, hC_le_D₂, Metric.ball η ρ_ητ, Metric.isOpen_ball,
    Metric.mem_ball_self hρ_ητ, ?_⟩
  intro ζ hζ j
  let idx : Fin 5 → Fin 3 × Bool := fun j ↦
    match j with
    | 0 => (0, true)
    | 1 => (0, false)
    | 2 => (1, true)
    | 3 => (2, true)
    | 4 => (2, false)
  let g : ℝ → ℝ := F_aux (idx j).1 (idx j).2 ζ
  have hg_cont : ContinuousOn g (Ioo (τ - δ_ητ) (τ + δ_ητ)) := by
    have hf_cont : ContinuousOn (f (idx j).1 ζ) (Ioo (τ - δ_ητ) (τ + δ_ητ)) :=
      (hf_cd (idx j).1 ζ).continuousOn.mono hδ_ab
    dsimp only [g, F_aux]
    exact (continuousOn_const.mul hf_cont).sub continuousOn_const
  have hg_ne : ∀ s ∈ Ioo (τ - δ_ητ) (τ + δ_ητ), g s ≠ 0 := hne_all (idx j).1 (idx j).2 ζ hζ
  have hτ_mem : τ ∈ Ioo (τ - δ_ητ) (τ + δ_ητ) ∩ Icc c d :=
    ⟨⟨by linarith, by linarith⟩, hτ_cd⟩
  have hset_eq : sublevelK φ α₁ α₂ m c d τ δ_ητ ζ C_ητ j =
      {s ∈ Ioo (τ - δ_ητ) (τ + δ_ητ) ∩ Icc c d | 0 < g s} := by
    ext s
    rw [sublevelK_def]
    simp only [mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    rw [sublevelCond_def]
    fin_cases j <;> dsimp [g, F_aux, idx, f] <;> constructor <;> intro h <;> linarith
  rw [hset_eq]
  rcases lt_trichotomy (g τ) 0 with hneg | hzero | hpos
  · left
    ext s
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hs
    by_contra hgt
    push Not at hgt
    rcases lt_trichotomy s τ with hst | rfl | hts
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hst.le
        (hg_cont.mono (Icc_subset_Ioo hs.1.1 hτ_mem.1.2)) ⟨hneg.le, hgt.le⟩
      exact hg_ne z ⟨lt_of_lt_of_le hs.1.1 hz.1, lt_of_le_of_lt hz.2 hτ_mem.1.2⟩ hz0
    · linarith
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hts.le
        (hg_cont.mono (Icc_subset_Ioo hτ_mem.1.1 hs.1.2)) ⟨hneg.le, hgt.le⟩
      exact hg_ne z ⟨lt_of_lt_of_le hτ_mem.1.1 hz.1, lt_of_le_of_lt hz.2 hs.1.2⟩ hz0
  · exact False.elim (hg_ne τ hτ_mem.1 hzero)
  · right
    ext s
    simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    intro hs
    by_contra hle
    push Not at hle
    rcases lt_trichotomy s τ with hst | rfl | hts
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hst.le
        (hg_cont.mono (Icc_subset_Ioo hs.1.1 hτ_mem.1.2)) ⟨hle, hpos.le⟩
      exact hg_ne z ⟨lt_of_lt_of_le hs.1.1 hz.1, lt_of_le_of_lt hz.2 hτ_mem.1.2⟩ hz0
    · linarith
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hts.le
        (hg_cont.mono (Icc_subset_Ioo hτ_mem.1.1 hs.1.2)) ⟨hle, hpos.le⟩
      exact hg_ne z ⟨lt_of_lt_of_le hτ_mem.1.1 hz.1, lt_of_le_of_lt hz.2 hs.1.2⟩ hz0

end Papers.arxiv_2204_11347

end
