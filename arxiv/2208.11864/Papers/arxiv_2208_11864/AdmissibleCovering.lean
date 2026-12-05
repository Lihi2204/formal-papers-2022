/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Denumerable
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Encodable.Pi

/-!
# Countable Admissible Covering Family (Urbina Lemma 4.3)

Constructs an explicit countable dyadic-shell covering family of admissible balls
$\mathcal{F} = \{B_k\}_{k \in \mathbb{N}}$ and its uniform dilation
$\hat{\mathcal{F}} = \{\hat{B}_k\}_{k \in \mathbb{N}}$ on $\mathbb{R}^d$ ($d \ge 1$) verifying all
properties of Urbina's covering lemma (Section 2, lines 486–493 of Navas, Pineda, and Urbina,
`arXiv:2208.11864`, citing Urbina 2019, Lemma 4.3):

- Every ball $B_k$ and dilated ball $\hat{B}_k = C_d B_k$ has strictly positive radius.
- $\mathcal{F}$ (and hence $\{2 B_k\}_{k \in \mathbb{N}}$) covers $\mathbb{R}^d$.
- Every $x \in B_k$ satisfies $B_h(x) \subseteq \hat{B}_k$.
- $\hat{\mathcal{F}}$ (and hence $\mathcal{F}$) has bounded overlaps (`IsNFiniteBallFamily`).
- $\|x\|^2$ varies by at most a uniform constant $A = A(d)$ on each $\hat{B}_k$, so
  $e^{-\|x\|^2} \sim e^{-\|y\|^2}$ uniformly across $x, y \in \hat{B}_k$.

## Main declarations

- `Papers.«arxiv-2208.11864».admissibleBallFamily`,
  `Papers.«arxiv-2208.11864».admissibleDilatedFamily`,
  `Papers.«arxiv-2208.11864».admissibleDilationConst`.
- `Papers.«arxiv-2208.11864».admissibleBallFamily_radius_pos`,
  `Papers.«arxiv-2208.11864».admissibleDilatedFamily_radius_pos`,
  `Papers.«arxiv-2208.11864».admissibleBallFamily_covers`,
  `Papers.«arxiv-2208.11864».admissibleBallFamily_subset_dilated`,
  `Papers.«arxiv-2208.11864».admissibleBallFamily_hyperbolicBall_subset`,
  `Papers.«arxiv-2208.11864».admissibleDilatedFamily_isNFinite`,
  `Papers.«arxiv-2208.11864».admissibleBallFamily_isNFinite`,
  `Papers.«arxiv-2208.11864».admissibleDilatedFamily_norm_sq_oscillation`,
  `Papers.«arxiv-2208.11864».admissibleDilatedFamily_gaussian_weight_equiv`.

## Source correspondence

- `main.tex`:
  - Section 2, lines 486–493 (citing Urbina 2019, Lemma 4.3): properties (i)–(iv) of the
    admissible covering $\mathcal{F}$ and dilated family $\hat{\mathcal{F}}$.
-/

public section

namespace Papers.arxiv_2208_11864

open Set

section AdmissibleCovering

/-- Base shell exponent $n_0(d)$ chosen so $2^{n_0} > 4 (2d + 1) d$. -/
def admissibleShellN0 (d : ℕ) : ℕ :=
  Nat.log 2 (4 * (2 * d + 1) * d) + 1

/-- Uniform dilation factor $C_d = 2 d + 1$ sending $B_k$ to $\hat{B}_k$. -/
def admissibleDilationConst (d : ℕ) : ℝ :=
  2 * (d : ℝ) + 1

private def admissibleShellCond (d m : ℕ) (z : Fin d → ℤ) : Prop :=
  let n := m + admissibleShellN0 d
  (∀ i : Fin d, |z i| ≤ (2 : ℤ) ^ (2 * n + 1)) ∧
    (∃ i : Fin d, (2 : ℤ) ^ (2 * n) ≤ |z i|)

private instance instDecidableAdmissibleShellCond (d m : ℕ) (z : Fin d → ℤ) :
    Decidable (admissibleShellCond d m z) := by
  unfold admissibleShellCond
  infer_instance

private abbrev AdmissibleIndex (d : ℕ) : Type :=
  Unit ⊕ {p : ℕ × (Fin d → ℤ) // admissibleShellCond d p.1 p.2}

private lemma admissibleShellCond_witness (d : ℕ) [NeZero d] (m : ℕ) :
    admissibleShellCond d m
      (fun i : Fin d ↦
        if i = ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ then
          (2 : ℤ) ^ (2 * (m + admissibleShellN0 d))
        else 0) := by
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let n := m + admissibleShellN0 d
  dsimp only [admissibleShellCond]
  refine ⟨fun i ↦ ?_, ⟨i₀, ?_⟩⟩
  · split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · rw [abs_zero]
      positivity
  · split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · contradiction

private instance instInfiniteAdmissibleIndex (d : ℕ) [NeZero d] :
    Infinite (AdmissibleIndex d) := by
  refine Infinite.of_injective (fun m : ℕ ↦ Sum.inr ⟨(m, fun i : Fin d ↦
      if i = ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ then
        (2 : ℤ) ^ (2 * (m + admissibleShellN0 d))
      else 0), admissibleShellCond_witness d m⟩) ?_
  intro m₁ m₂ h
  have h1 := Sum.inr.inj h
  have h2 := Subtype.ext_iff.mp h1
  exact congr_arg Prod.fst h2

private noncomputable def admissibleIndexEquiv (d : ℕ) [NeZero d] :
    ℕ ≃ AdmissibleIndex d := by
  let _instDenom : Denumerable (AdmissibleIndex d) := Denumerable.ofEncodableOfInfinite _
  exact (Denumerable.eqv (AdmissibleIndex d)).symm

private noncomputable def shellBall (d m : ℕ) (z : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  let n := m + admissibleShellN0 d
  (((2 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 (fun i ↦ (z i : ℝ)),
    Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹)

/-- Explicit countable admissible covering family $\mathcal{F} = \{B(c_k, r_k)\}_{k \in \mathbb{N}}$
on $\mathbb{R}^d$ ($d \ge 1$). -/
noncomputable def admissibleBallFamily (d : ℕ) [NeZero d] (k : ℕ) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  match admissibleIndexEquiv d k with
  | Sum.inl () => (0, Real.sqrt (d : ℝ) * (2 : ℝ) ^ admissibleShellN0 d)
  | Sum.inr p => shellBall d p.1.1 p.1.2

/-- Uniformly dilated admissible ball family
$\hat{\mathcal{F}} = \{B(c_k, C_d r_k)\}_{k \in \mathbb{N}}$ on $\mathbb{R}^d$. -/
noncomputable def admissibleDilatedFamily (d : ℕ) [NeZero d] (k : ℕ) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  ((admissibleBallFamily d k).1, admissibleDilationConst d * (admissibleBallFamily d k).2)

private lemma two_pow_admissibleShellN0_gt (d : ℕ) :
    4 * (2 * d + 1) * d < 2 ^ admissibleShellN0 d := by
  unfold admissibleShellN0
  exact Nat.lt_pow_succ_log_self one_lt_two _

private lemma admissibleDilationConst_gt_one (d : ℕ) [NeZero d] :
    1 < admissibleDilationConst d := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  unfold admissibleDilationConst
  linarith

/-- Every ball in `admissibleBallFamily d` has strictly positive radius. -/
theorem admissibleBallFamily_radius_pos (d : ℕ) [NeZero d] (k : ℕ) :
    0 < (admissibleBallFamily d k).2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  unfold admissibleBallFamily
  cases admissibleIndexEquiv d k with
  | inl _ => positivity
  | inr p => dsimp only [shellBall]; positivity

/-- Every ball in `admissibleDilatedFamily d` has strictly positive radius. -/
theorem admissibleDilatedFamily_radius_pos (d : ℕ) [NeZero d] (k : ℕ) :
    0 < (admissibleDilatedFamily d k).2 := by
  have h1 : 0 < admissibleDilationConst d := zero_lt_one.trans (admissibleDilationConst_gt_one d)
  exact mul_pos h1 (admissibleBallFamily_radius_pos d k)

/-- Every ball of $\mathcal{F}$ is contained in its concentric dilation in $\hat{\mathcal{F}}$. -/
theorem admissibleBallFamily_subset_dilated (d : ℕ) [NeZero d] (k : ℕ) :
    Metric.ball (admissibleBallFamily d k).1 (admissibleBallFamily d k).2 ⊆
      Metric.ball (admissibleDilatedFamily d k).1 (admissibleDilatedFamily d k).2 := by
  refine Metric.ball_subset_ball ?_
  dsimp only [admissibleDilatedFamily]
  exact le_mul_of_one_le_left (admissibleBallFamily_radius_pos d k).le
    (admissibleDilationConst_gt_one d).le

private lemma norm_le_sqrt_mul_of_coord_lt {d : ℕ} [NeZero d] {x : EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (hM : 0 < M) (hx : ∀ i : Fin d, |x i| < M) :
    ‖x‖ < Real.sqrt (d : ℝ) * M := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 < (d : ℝ) * M ^ 2 := by
    have hpt : ∀ i : Fin d, ‖x i‖ ^ 2 < M ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (x i), hx i]
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        < ∑ _i : Fin d, M ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          fun i _ ↦ hpt i
      _ = (d : ℝ) * M ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2)
      < Real.sqrt ((d : ℝ) * M ^ 2) :=
        Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum
    _ = Real.sqrt (d : ℝ) * M := by rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq hM.le]

private lemma norm_le_sqrt_mul_of_coord_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i : Fin d, |x i| ≤ M) :
    ‖x‖ ≤ Real.sqrt (d : ℝ) * M := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ) * M ^ 2 := by
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = (d : ℝ) * M ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * M := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM]

/-- Covering property (i): the family $\mathcal{F} = \{B_k\}_{k \in \mathbb{N}}$ covers all of
$\mathbb{R}^d$ (hence $\{2 B_k\}_{k \in \mathbb{N}}$ also covers $\mathbb{R}^d$). -/
theorem admissibleBallFamily_covers (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ∃ k : ℕ, x ∈ Metric.ball (admissibleBallFamily d k).1 (admissibleBallFamily d k).2 := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  by_cases hsmall : ∀ i : Fin d, |x i| < (2 : ℝ) ^ admissibleShellN0 d
  · refine ⟨(admissibleIndexEquiv d).symm (Sum.inl ()), ?_⟩
    rw [admissibleBallFamily, Equiv.apply_symm_apply, Metric.mem_ball, dist_zero_right]
    exact norm_le_sqrt_mul_of_coord_lt (by positivity) hsmall
  · push Not at hsmall
    obtain ⟨i₀, hi₀⟩ := hsmall
    let S : Finset ℝ := Finset.univ.image (fun i : Fin d ↦ |x i|)
    have hS_ne : S.Nonempty := ⟨|x i₀|, Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩
    let M : ℝ := S.max' hS_ne
    obtain ⟨i_max, _, him⟩ := Finset.mem_image.mp (Finset.max'_mem S hS_ne)
    have hM_coord : ∀ i : Fin d, |x i| ≤ M := fun i ↦
      Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hM_ge_pow : (2 : ℝ) ^ admissibleShellN0 d ≤ M := hi₀.trans (hM_coord i₀)
    have hM_nn : 0 ≤ M := (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ admissibleShellN0 d).trans hM_ge_pow
    let k_fl : ℕ := Nat.floor M
    have hk_ge_pow : 2 ^ admissibleShellN0 d ≤ k_fl := by
      exact Nat.le_floor (by exact_mod_cast hM_ge_pow)
    have hk_pos : 0 < k_fl := lt_of_lt_of_le (by positivity) hk_ge_pow
    let n : ℕ := Nat.log 2 k_fl
    have hn_ge : admissibleShellN0 d ≤ n :=
      Nat.le_log_of_pow_le one_lt_two hk_ge_pow
    let m : ℕ := n - admissibleShellN0 d
    have hn_eq : m + admissibleShellN0 d = n := Nat.sub_add_cancel hn_ge
    have h2n_le_M : (2 : ℝ) ^ n ≤ M := by
      have hnat : 2 ^ n ≤ k_fl := Nat.pow_log_le_self 2 hk_pos.ne'
      have hcast : ((2 ^ n : ℕ) : ℝ) ≤ (k_fl : ℝ) := by exact_mod_cast hnat
      have hfl : (k_fl : ℝ) ≤ M := Nat.floor_le hM_nn
      push_cast at hcast
      linarith
    have hM_lt_2n1 : M < (2 : ℝ) ^ (n + 1) := by
      have hnat : k_fl < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self one_lt_two k_fl
      have hnat1 : k_fl + 1 ≤ 2 ^ (n + 1) := hnat
      have hcast : ((k_fl + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat1
      have hfl : M < (k_fl : ℝ) + 1 := Nat.lt_floor_add_one M
      push_cast at hcast
      linarith
    let z : Fin d → ℤ := fun i ↦ round ((2 : ℝ) ^ n * x i)
    have hround : ∀ i : Fin d, |(2 : ℝ) ^ n * x i - (z i : ℝ)| ≤ 1 / 2 := fun i ↦
      abs_sub_round _
    have hcond : admissibleShellCond d m z := by
      rw [admissibleShellCond, hn_eq]
      refine ⟨fun i ↦ ?_, ⟨i_max, ?_⟩⟩
      · have hmul_lt : |(2 : ℝ) ^ n * x i| < (2 : ℝ) ^ (2 * n + 1) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
          calc (2 : ℝ) ^ n * |x i| ≤ (2 : ℝ) ^ n * M :=
                mul_le_mul_of_nonneg_left (hM_coord i) (by positivity)
            _ < (2 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) :=
                mul_lt_mul_of_pos_left hM_lt_2n1 (by positivity)
            _ = (2 : ℝ) ^ (2 * n + 1) := by rw [← pow_add]; congr 1; omega
        have hzi_lt : |(z i : ℝ)| < (2 : ℝ) ^ (2 * n + 1) + 1 / 2 := by
          have htri : |(z i : ℝ)| ≤ |(2 : ℝ) ^ n * x i| + |(2 : ℝ) ^ n * x i - (z i : ℝ)| := by
            have := abs_sub_le (z i : ℝ) ((2 : ℝ) ^ n * x i) 0
            simpa [sub_zero, abs_sub_comm] using
              abs_add_le ((2 : ℝ) ^ n * x i) ((z i : ℝ) - (2 : ℝ) ^ n * x i)
          have h1 : |(z i : ℝ) - (2 : ℝ) ^ n * x i| ≤ 1 / 2 := by
            rw [abs_sub_comm]; exact hround i
          have h2 : |(z i : ℝ)| ≤ |(2 : ℝ) ^ n * x i| + |(z i : ℝ) - (2 : ℝ) ^ n * x i| := by
            simpa [add_sub_cancel] using
              abs_add_le ((2 : ℝ) ^ n * x i) ((z i : ℝ) - (2 : ℝ) ^ n * x i)
          linarith
        have hzi_lt1 : |z i| < (2 : ℤ) ^ (2 * n + 1) + 1 := by
          have hcast : (|z i| : ℝ) < ((2 : ℤ) ^ (2 * n + 1) + 1 : ℤ) := by
            push_cast; linarith
          exact_mod_cast hcast
        omega
      · have him' : |x i_max| = M := him
        have hmul_ge : (2 : ℝ) ^ (2 * n) ≤ |(2 : ℝ) ^ n * x i_max| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), him']
          calc (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
                rw [← pow_add]; congr 1; omega
            _ ≤ (2 : ℝ) ^ n * M := mul_le_mul_of_nonneg_left h2n_le_M (by positivity)
        have hzi_gt : (2 : ℝ) ^ (2 * n) - 1 < |(z i_max : ℝ)| := by
          have htri := abs_sub_abs_le_abs_sub ((2 : ℝ) ^ n * x i_max) (z i_max : ℝ)
          linarith [hround i_max]
        have hzi_gt' : ((2 : ℤ) ^ (2 * n) - 1 : ℤ) < |z i_max| := by
          have hcast : (((2 : ℤ) ^ (2 * n) - 1 : ℤ) : ℝ) < (|z i_max| : ℝ) := by
            push_cast; linarith
          exact_mod_cast hcast
        omega
    let idx : AdmissibleIndex d := Sum.inr ⟨(m, z), hcond⟩
    refine ⟨(admissibleIndexEquiv d).symm idx, ?_⟩
    rw [admissibleBallFamily, Equiv.apply_symm_apply]
    dsimp only [idx, shellBall]
    rw [hn_eq, Metric.mem_ball, dist_eq_norm]
    have hcoord_le : ∀ i : Fin d,
        |(x - ((2 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 (fun j ↦ (z j : ℝ))) i| ≤
          (1 / 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
      intro i
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have heq : (x - ((2 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 (fun j ↦ (z j : ℝ))) i =
          ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * x i - (z i : ℝ)) := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h2n_pos.ne']
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr h2n_pos)]
      calc ((2 : ℝ) ^ n)⁻¹ * |(2 : ℝ) ^ n * x i - (z i : ℝ)|
          ≤ ((2 : ℝ) ^ n)⁻¹ * (1 / 2) :=
            mul_le_mul_of_nonneg_left (hround i) (by positivity)
        _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by ring
    have hnorm_le := norm_le_sqrt_mul_of_coord_le (by positivity) hcoord_le
    have hr_pos : 0 < Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by positivity
    calc ‖x - ((2 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 (fun j ↦ (z j : ℝ))‖
        ≤ Real.sqrt (d : ℝ) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹) := hnorm_le
      _ = (1 / 2 : ℝ) * (Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹) := by ring
      _ < Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by linarith

private lemma shell_center_norm_ge {d m : ℕ} {z : Fin d → ℤ}
    (hcond : admissibleShellCond d m z) :
    (2 : ℝ) ^ (m + admissibleShellN0 d) ≤ ‖(shellBall d m z).1‖ := by
  let n := m + admissibleShellN0 d
  obtain ⟨i, hi⟩ := hcond.2
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv_abs : |((2 : ℝ) ^ n)⁻¹| = ((2 : ℝ) ^ n)⁻¹ := abs_of_pos (inv_pos.mpr h2n_pos)
  have h2n_pow : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [two_mul, pow_add]
  have hcast : ((2 : ℝ) ^ (2 * n)) ≤ |(z i : ℝ)| := by
    have h1 : (((2 : ℤ) ^ (2 * n) : ℤ) : ℝ) ≤ (|z i| : ℝ) := by exact_mod_cast hi
    simpa using h1
  have hcoord : (2 : ℝ) ^ n ≤ |((shellBall d m z).1) i| := by
    change (2 : ℝ) ^ n ≤ |(((2 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 (fun j ↦ (z j : ℝ))) i|
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, hinv_abs]
    calc (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (2 * n) := by
          rw [h2n_pow]; field_simp [h2n_pos.ne']
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * |(z i : ℝ)| := mul_le_mul_of_nonneg_left hcast (by positivity)
  exact hcoord.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (shellBall d m z).1 i)

private lemma shell_center_norm_le {d m : ℕ} {z : Fin d → ℤ}
    (hcond : admissibleShellCond d m z) :
    ‖(shellBall d m z).1‖ ≤ 2 * Real.sqrt (d : ℝ) * (2 : ℝ) ^ (m + admissibleShellN0 d) := by
  let n := m + admissibleShellN0 d
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv_abs : |((2 : ℝ) ^ n)⁻¹| = ((2 : ℝ) ^ n)⁻¹ := abs_of_pos (inv_pos.mpr h2n_pos)
  have h2n1_pow : (2 : ℝ) ^ (2 * n + 1) = 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [pow_succ, two_mul, pow_add]; ring
  have hcoord : ∀ i : Fin d, |((shellBall d m z).1) i| ≤ 2 * (2 : ℝ) ^ n := by
    intro i
    have hi : |(z i : ℝ)| ≤ (2 : ℝ) ^ (2 * n + 1) := by
      have h1 : (|z i| : ℝ) ≤ (((2 : ℤ) ^ (2 * n + 1) : ℤ) : ℝ) := by exact_mod_cast hcond.1 i
      simpa using h1
    change |(((2 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 (fun j ↦ (z j : ℝ))) i| ≤ 2 * (2 : ℝ) ^ n
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, hinv_abs]
    calc ((2 : ℝ) ^ n)⁻¹ * |(z i : ℝ)|
        ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (2 * n + 1) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 2 * (2 : ℝ) ^ n := by
          rw [h2n1_pow]; field_simp [h2n_pos.ne']
  calc ‖(shellBall d m z).1‖
      ≤ Real.sqrt (d : ℝ) * (2 * (2 : ℝ) ^ n) :=
        norm_le_sqrt_mul_of_coord_le (by positivity) hcoord
    _ = 2 * Real.sqrt (d : ℝ) * (2 : ℝ) ^ n := by ring

private lemma sqrt_dim_le_dim (d : ℕ) [NeZero d] :
    Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  calc Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = (d : ℝ) := Real.sqrt_sq (zero_lt_one.trans_le hd_ge1).le

/-- Property (iv), containment: if $x \in B_k \in \mathcal{F}$, then
$B_h(x) \subseteq \hat{B}_k \in \hat{\mathcal{F}}$. -/
theorem admissibleBallFamily_hyperbolicBall_subset (d : ℕ) [NeZero d] (k : ℕ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball (admissibleBallFamily d k).1 (admissibleBallFamily d k).2) :
    hyperbolicBall d x ⊆
      Metric.ball (admissibleDilatedFamily d k).1 (admissibleDilatedFamily d k).2 := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd_ge1
  have hsqrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := sqrt_dim_le_dim d
  have hsqrt_ge1 : 1 ≤ Real.sqrt (d : ℝ) := by
    simpa using Real.sqrt_le_sqrt hd_ge1
  intro y hy
  rw [hyperbolicBall_def, Metric.mem_ball, dist_eq_norm] at hy
  rw [Metric.mem_ball, dist_eq_norm] at hx
  dsimp only [admissibleDilatedFamily]
  rw [Metric.mem_ball, dist_eq_norm]
  have hpowN0_gt : (4 * (2 * (d : ℝ) + 1) * (d : ℝ)) < (2 : ℝ) ^ admissibleShellN0 d := by
    exact_mod_cast two_pow_admissibleShellN0_gt d
  unfold admissibleBallFamily at hx ⊢
  cases heq : admissibleIndexEquiv d k with
  | inl u =>
      cases u
      rw [heq] at hx
      dsimp only at hx ⊢
      let R₀ := Real.sqrt (d : ℝ) * (2 : ℝ) ^ admissibleShellN0 d
      have hR₀_ge_d : (d : ℝ) ≤ R₀ := by
        have h12 : (12 : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ admissibleShellN0 d := by nlinarith
        dsimp only [R₀]
        nlinarith
      have hyx_lt_d : ‖y - x‖ < (d : ℝ) :=
        hy.trans_le (mul_le_of_le_one_right hd_pos.le (hyperbolicRadius_le_one x))
      have hCd_ge3 : 3 ≤ admissibleDilationConst d := by
        unfold admissibleDilationConst; linarith
      calc ‖y - 0‖ = ‖(y - x) + (x - 0)‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖x - 0‖ := norm_add_le _ _
        _ < (d : ℝ) + R₀ := add_lt_add hyx_lt_d hx
        _ ≤ 2 * R₀ := by linarith
        _ < admissibleDilationConst d * R₀ := by
            nlinarith [show 0 < R₀ by dsimp only [R₀]; positivity]
  | inr p =>
      rw [heq] at hx
      dsimp only [shellBall] at hx ⊢
      let n := p.1.1 + admissibleShellN0 d
      have h2n_ge_n0 : (2 : ℝ) ^ admissibleShellN0 d ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ one_le_two (Nat.le_add_left _ _)
      have h2n_gt : 4 * (2 * (d : ℝ) + 1) * (d : ℝ) < (2 : ℝ) ^ n :=
        lt_of_lt_of_le hpowN0_gt h2n_ge_n0
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hr_le_half' : Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
        have hinv_le1 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
        calc Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹
            ≤ Real.sqrt (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hinv_le1 (by positivity)
          _ = Real.sqrt (d : ℝ) := mul_one _
          _ ≤ (d : ℝ) := hsqrt_le_d
          _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n := by nlinarith
      have hc_ge : (2 : ℝ) ^ n ≤ ‖(shellBall d p.1.1 p.1.2).1‖ :=
        shell_center_norm_ge p.2
      have hx_norm_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ n < ‖x‖ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub (shellBall d p.1.1 p.1.2).1 x 0
        have hx_sub : ‖(shellBall d p.1.1 p.1.2).1 - x‖ < Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
          rw [norm_sub_rev]; exact hx
        have hc0 : ‖(shellBall d p.1.1 p.1.2).1 - 0‖ = ‖(shellBall d p.1.1 p.1.2).1‖ := by simp
        have hx0 : ‖x - 0‖ = ‖x‖ := by simp
        rw [hc0, hx0] at htri
        have hstep : ‖(shellBall d p.1.1 p.1.2).1‖ - ‖(shellBall d p.1.1 p.1.2).1 - x‖ ≤ ‖x‖ := by
          linarith
        linarith
      have hx_norm_pos : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx_norm_ge
      have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_norm_pos
      have hm_le : (d : ℝ) * hyperbolicRadius x ≤ 2 * (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
        have hmin : hyperbolicRadius x ≤ 1 / ‖x‖ := by
          rw [hyperbolicRadius_of_ne_zero hx_ne]
          exact min_le_right _ _
        have hinv' : 1 / ‖x‖ < 2 * ((2 : ℝ) ^ n)⁻¹ := by
          rw [one_div, inv_eq_one_div, div_lt_iff₀ hx_norm_pos]
          calc (1 : ℝ) = ((1 / 2 : ℝ) * (2 : ℝ) ^ n) * (2 * ((2 : ℝ) ^ n)⁻¹) := by
                field_simp [h2n_pos.ne']
            _ < ‖x‖ * (2 * ((2 : ℝ) ^ n)⁻¹) :=
                mul_lt_mul_of_pos_right hx_norm_ge (by positivity)
            _ = 2 * ((2 : ℝ) ^ n)⁻¹ * ‖x‖ := mul_comm _ _
        calc (d : ℝ) * hyperbolicRadius x ≤ (d : ℝ) * (1 / ‖x‖) :=
              mul_le_mul_of_nonneg_left hmin hd_pos.le
          _ ≤ (d : ℝ) * (2 * ((2 : ℝ) ^ n)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv'.le hd_pos.le
          _ = 2 * (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by ring
      have hyx_le : ‖y - x‖ < 2 * (d : ℝ) * (Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹) := by
        have hy' : ‖y - x‖ < (d : ℝ) * hyperbolicRadius x := hy
        have h1 : 2 * (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤
            2 * (d : ℝ) * (Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹) := by
          have : ((2 : ℝ) ^ n)⁻¹ ≤ Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ :=
            le_mul_of_one_le_left (by positivity) hsqrt_ge1
          nlinarith
        exact hy'.trans_le (hm_le.trans h1)
      let c := ((2 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 (fun i ↦ (p.1.2 i : ℝ))
      let r := Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹
      calc ‖y - c‖ = ‖(y - x) + (x - c)‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖x - c‖ := norm_add_le _ _
        _ < 2 * (d : ℝ) * r + r := add_lt_add hyx_le hx
        _ = admissibleDilationConst d * r := by unfold admissibleDilationConst; ring

private lemma shell_overlap_n_range {d m : ℕ} [NeZero d] {z : Fin d → ℤ}
    (hcond : admissibleShellCond d m z) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Metric.ball (shellBall d m z).1
      (admissibleDilationConst d * (shellBall d m z).2)) :
    (3 / 4 : ℝ) * (2 : ℝ) ^ (m + admissibleShellN0 d) ≤
        (Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦ |y i|) ∧
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦ |y i|) ≤
        (9 / 4 : ℝ) * (2 : ℝ) ^ (m + admissibleShellN0 d) := by
  let n := m + admissibleShellN0 d
  have hsqrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := sqrt_dim_le_dim d
  have h2n_ge_n0 : (2 : ℝ) ^ admissibleShellN0 d ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ one_le_two (Nat.le_add_left _ _)
  have hpowN0_gt : 4 * admissibleDilationConst d * (d : ℝ) < (2 : ℝ) ^ admissibleShellN0 d := by
    unfold admissibleDilationConst
    exact_mod_cast two_pow_admissibleShellN0_gt d
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
  have hrad_le : admissibleDilationConst d * (shellBall d m z).2 ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ n := by
    dsimp only [shellBall]
    have hinv_le1 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2n_ge1
    have hCd_nn : 0 ≤ admissibleDilationConst d := by unfold admissibleDilationConst; positivity
    calc admissibleDilationConst d * (Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹)
        ≤ admissibleDilationConst d * ((d : ℝ) * 1) := by gcongr
      _ = admissibleDilationConst d * (d : ℝ) := by ring
      _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ n := by linarith
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hyc_coord : ∀ i : Fin d, |y i - (shellBall d m z).1 i| < (1 / 4 : ℝ) * (2 : ℝ) ^ n := by
    intro i
    have h1 : |y i - (shellBall d m z).1 i| ≤ ‖y - (shellBall d m z).1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - (shellBall d m z).1) i
    exact h1.trans_lt (hy.trans_le hrad_le)
  have hinv_abs : |((2 : ℝ) ^ n)⁻¹| = ((2 : ℝ) ^ n)⁻¹ := abs_of_pos (inv_pos.mpr h2n_pos)
  have h2n_pow : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [two_mul, pow_add]
  have h2n1_pow : (2 : ℝ) ^ (2 * n + 1) = 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [pow_succ, two_mul, pow_add]; ring
  have hc_hi : ∀ i : Fin d, |(shellBall d m z).1 i| ≤ 2 * (2 : ℝ) ^ n := by
    intro i
    have hi : |(z i : ℝ)| ≤ (2 : ℝ) ^ (2 * n + 1) := by
      have h1 : (|z i| : ℝ) ≤ (((2 : ℤ) ^ (2 * n + 1) : ℤ) : ℝ) := by exact_mod_cast hcond.1 i
      simpa using h1
    change |(((2 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 (fun j ↦ (z j : ℝ))) i| ≤ 2 * (2 : ℝ) ^ n
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, hinv_abs]
    calc ((2 : ℝ) ^ n)⁻¹ * |(z i : ℝ)|
        ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (2 * n + 1) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 2 * (2 : ℝ) ^ n := by
          rw [h2n1_pow]; field_simp [h2n_pos.ne']
  obtain ⟨i₀, hi₀⟩ := hcond.2
  have hc_lo : (2 : ℝ) ^ n ≤ |(shellBall d m z).1 i₀| := by
    have h1 : ((2 : ℤ) ^ (2 * n) : ℝ) ≤ (|z i₀| : ℝ) := by exact_mod_cast hi₀
    have hcast : (2 : ℝ) ^ (2 * n) ≤ |(z i₀ : ℝ)| := by simpa using h1
    change (2 : ℝ) ^ n ≤ |(((2 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 (fun j ↦ (z j : ℝ))) i₀|
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, hinv_abs]
    calc (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (2 * n) := by
          rw [h2n_pow]; field_simp [h2n_pos.ne']
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * |(z i₀ : ℝ)| := mul_le_mul_of_nonneg_left hcast (by positivity)
  refine ⟨?_, ?_⟩
  · have hyi₀ : (3 / 4 : ℝ) * (2 : ℝ) ^ n ≤ |y i₀| := by
      have htri := abs_sub_abs_le_abs_sub ((shellBall d m z).1 i₀) (y i₀)
      rw [abs_sub_comm] at htri
      linarith [hyc_coord i₀]
    exact hyi₀.trans (Finset.le_sup' (fun i : Fin d ↦ |y i|) (Finset.mem_univ i₀))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have htri : |y i| ≤ |(shellBall d m z).1 i| + |y i - (shellBall d m z).1 i| := by
      simpa [add_sub_cancel] using abs_add_le ((shellBall d m z).1 i) (y i - (shellBall d m z).1 i)
    linarith [hc_hi i, hyc_coord i]

/-- Property (iv)/(ii): the dilated covering family $\hat{\mathcal{F}}$ is $N$-finite for a
uniform $N$ depending only on $d$. -/
theorem admissibleDilatedFamily_isNFinite (d : ℕ) [NeZero d] :
    ∃ N : ℕ, IsNFiniteBallFamily N (admissibleDilatedFamily d) := by
  let K : ℤ := (2 * (d : ℤ) + 1) * (d : ℤ) + 1
  let N : ℕ := 1 + 2 * (2 * K.toNat + 1) ^ d
  refine ⟨N, admissibleDilatedFamily_radius_pos d, fun y ↦ ?_⟩
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hsqrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := sqrt_dim_le_dim d
  let hitM : ℕ → Prop := fun m ↦ ∃ z : Fin d → ℤ, ∃ hc : admissibleShellCond d m z,
    y ∈ Metric.ball (shellBall d m z).1 (admissibleDilationConst d * (shellBall d m z).2)
  classical
  have hm_range : ∃ m₀ : ℕ, ∀ m, hitM m → m ∈ Finset.Icc m₀ (m₀ + 1) := by
    by_cases hne : ∃ m, hitM m
    · let m₀ := Nat.find hne
      refine ⟨m₀, fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.find_min' hne hm, ?_⟩⟩
      have hm₀_le : m₀ ≤ m := Nat.find_min' hne hm
      obtain ⟨z₀, hc₀, hy₀⟩ := Nat.find_spec hne
      obtain ⟨z, hc, hy⟩ := hm
      have h₀ := shell_overlap_n_range hc₀ hy₀
      have h₁ := shell_overlap_n_range hc hy
      have hpow_le : (2 : ℝ) ^ (m + admissibleShellN0 d) ≤
          3 * (2 : ℝ) ^ (m₀ + admissibleShellN0 d) := by
        linarith [h₀.2, h₁.1]
      rw [show m + admissibleShellN0 d = (m₀ + admissibleShellN0 d) + (m - m₀) by omega,
        pow_add, mul_comm (3 : ℝ) _] at hpow_le
      have h2m : (2 : ℝ) ^ (m - m₀) ≤ 3 :=
        le_of_mul_le_mul_left hpow_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m₀ +
          admissibleShellN0 d))
      have hdiff_lt : m - m₀ < 2 := by
        by_contra hge
        push Not at hge
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (m - m₀) := by
          have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m - m₀) := pow_le_pow_right₀ one_le_two hge
          norm_num at this; exact this
        linarith
      omega
    · refine ⟨0, fun m hm ↦ False.elim (hne ⟨m, hm⟩)⟩
  obtain ⟨m₀, hm₀⟩ := hm_range
  let box : ℕ → Finset (Fin d → ℤ) := fun m ↦
    let n := m + admissibleShellN0 d
    Fintype.piFinset fun i : Fin d ↦
      Finset.Icc (Int.floor ((2 : ℝ) ^ n * y i) - K) (Int.floor ((2 : ℝ) ^ n * y i) + K)
  let shellTerm : ℕ → Finset (AdmissibleIndex d) := fun m ↦
    (box m).attach.image fun ⟨z, _⟩ ↦
      if hc : admissibleShellCond d m z then Sum.inr ⟨(m, z), hc⟩ else Sum.inl ()
  let shellIndices : Finset (AdmissibleIndex d) :=
    insert (Sum.inl ()) ((Finset.Icc m₀ (m₀ + 1)).biUnion shellTerm)
  let ballFinset : Finset ℕ := shellIndices.image (admissibleIndexEquiv d).symm
  have hsub : {k : ℕ | y ∈ Metric.ball (admissibleDilatedFamily d k).1
      (admissibleDilatedFamily d k).2} ⊆ (ballFinset : Set ℕ) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨admissibleIndexEquiv d k, ?_, (admissibleIndexEquiv d).symm_apply_apply k⟩
    rw [Set.mem_ofPred_eq] at hk
    dsimp only [admissibleDilatedFamily, admissibleBallFamily] at hk
    cases heq : admissibleIndexEquiv d k with
    | inl u =>
        cases u
        exact Finset.mem_insert_self _ _
    | inr p =>
        rw [heq] at hk
        dsimp only at hk
        rcases p with ⟨⟨m, z⟩, hc⟩
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨m, hm₀ m ⟨z, hc, hk⟩, ?_⟩)
        have hz_mem : z ∈ box m := by
          dsimp only [box]
          rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_Icc]
          let n := m + admissibleShellN0 d
          have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          rw [Metric.mem_ball, dist_eq_norm] at hk
          have hcoord : |y i - (shellBall d m z).1 i| <
              admissibleDilationConst d * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
            have h1 : |y i - (shellBall d m z).1 i| ≤ ‖y - (shellBall d m z).1‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - (shellBall d m z).1) i
            calc |y i - (shellBall d m z).1 i|
                ≤ ‖y - (shellBall d m z).1‖ := h1
              _ < admissibleDilationConst d * (Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹) := hk
              _ = admissibleDilationConst d * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by ring
          have hmul : |(2 : ℝ) ^ n * y i - (z i : ℝ)| <
              admissibleDilationConst d * Real.sqrt (d : ℝ) := by
            have heq_coord : (2 : ℝ) ^ n * y i - (z i : ℝ) =
                (2 : ℝ) ^ n * (y i - (shellBall d m z).1 i) := by
              change (2 : ℝ) ^ n * y i - (z i : ℝ) =
                (2 : ℝ) ^ n * (y i - (((2 : ℝ) ^ n)⁻¹ • WithLp.toLp 2 (fun j ↦ (z j : ℝ))) i)
              simp only [PiLp.smul_apply, smul_eq_mul]
              field_simp [h2n_pos.ne']
            rw [heq_coord, abs_mul, abs_of_pos h2n_pos]
            calc (2 : ℝ) ^ n * |y i - (shellBall d m z).1 i|
                < (2 : ℝ) ^ n *
                    (admissibleDilationConst d * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹) :=
                  mul_lt_mul_of_pos_left hcoord h2n_pos
              _ = admissibleDilationConst d * Real.sqrt (d : ℝ) := by
                  field_simp [h2n_pos.ne']
          have hbound_K : admissibleDilationConst d * Real.sqrt (d : ℝ) ≤ (K : ℝ) - 1 := by
            have hCd_nn : 0 ≤ admissibleDilationConst d := by
              unfold admissibleDilationConst; positivity
            calc admissibleDilationConst d * Real.sqrt (d : ℝ)
                ≤ admissibleDilationConst d * (d : ℝ) :=
                  mul_le_mul_of_nonneg_left hsqrt_le_d hCd_nn
              _ = (K : ℝ) - 1 := by
                  unfold admissibleDilationConst; dsimp only [K]; push_cast; ring
          have hfl_lt : |(2 : ℝ) ^ n * y i - (Int.floor ((2 : ℝ) ^ n * y i) : ℝ)| < 1 := by
            rw [abs_sub_lt_iff]
            exact ⟨by linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * y i)],
              by linarith [Int.floor_le ((2 : ℝ) ^ n * y i)]⟩
          have hz_fl : |((z i : ℝ) - (Int.floor ((2 : ℝ) ^ n * y i) : ℝ))| < (K : ℝ) := by
            have htri := abs_add_le ((z i : ℝ) - (2 : ℝ) ^ n * y i)
              ((2 : ℝ) ^ n * y i - (Int.floor ((2 : ℝ) ^ n * y i) : ℝ))
            rw [sub_add_sub_cancel, abs_sub_comm (z i : ℝ) ((2 : ℝ) ^ n * y i)] at htri
            linarith
          have hz_fl_int : |z i - Int.floor ((2 : ℝ) ^ n * y i)| < K := by
            have hcast : (|z i - Int.floor ((2 : ℝ) ^ n * y i)| : ℝ) < (K : ℝ) := by
              push_cast; exact hz_fl
            exact_mod_cast hcast
          rcases abs_lt.mp hz_fl_int with ⟨hlo, hhi⟩
          dsimp only [n] at hlo hhi
          exact ⟨by omega, by omega⟩
        dsimp only [shellTerm]
        rw [Finset.mem_image]
        refine ⟨⟨z, hz_mem⟩, Finset.mem_attach _ _, ?_⟩
        split_ifs with hcond
        · rfl
        · exact absurd hc hcond
  have hcard_box : ∀ m : ℕ, (box m).card ≤ (2 * K.toNat + 1) ^ d := fun m ↦ by
    dsimp only [box]
    rw [Fintype.card_piFinset]
    have hconst : ∀ i : Fin d,
        (Finset.Icc (Int.floor ((2 : ℝ) ^ (m + admissibleShellN0 d) * y i) - K)
          (Int.floor ((2 : ℝ) ^ (m + admissibleShellN0 d) * y i) + K)).card ≤
            2 * K.toNat + 1 := fun i ↦ by
      rw [Int.card_Icc]
      omega
    calc (∏ i : Fin d,
            (Finset.Icc (Int.floor ((2 : ℝ) ^ (m + admissibleShellN0 d) * y i) - K)
              (Int.floor ((2 : ℝ) ^ (m + admissibleShellN0 d) * y i) + K)).card)
        ≤ ∏ _i : Fin d, (2 * K.toNat + 1) := by gcongr with i _; exact hconst i
      _ = (2 * K.toNat + 1) ^ d := by simp
  have hcard_shell : shellIndices.card ≤ N := by
    dsimp only [shellIndices, N]
    calc (insert (Sum.inl ()) ((Finset.Icc m₀ (m₀ + 1)).biUnion shellTerm)).card
        ≤ 1 + ((Finset.Icc m₀ (m₀ + 1)).biUnion shellTerm).card :=
          (Finset.card_insert_le _ _).trans (by omega)
      _ ≤ 1 + ∑ m ∈ Finset.Icc m₀ (m₀ + 1), (shellTerm m).card := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ 1 + ∑ m ∈ Finset.Icc m₀ (m₀ + 1), (2 * K.toNat + 1) ^ d := by
          gcongr with m _
          dsimp only [shellTerm]
          exact (Finset.card_image_le).trans (by rw [Finset.card_attach]; exact hcard_box m)
      _ = 1 + 2 * (2 * K.toNat + 1) ^ d := by
          rw [Finset.sum_const, Nat.card_Icc, show m₀ + 1 + 1 - m₀ = 2 by omega, smul_eq_mul]
  have hcard_ball : ballFinset.card ≤ N :=
    Finset.card_image_le.trans hcard_shell
  calc Set.encard {k : ℕ | y ∈ Metric.ball (admissibleDilatedFamily d k).1
          (admissibleDilatedFamily d k).2}
      ≤ Set.encard (ballFinset : Set ℕ) := Set.encard_le_encard hsub
    _ = (ballFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard ballFinset
    _ ≤ (N : ℕ∞) := Nat.cast_le.mpr hcard_ball

/-- Property (ii): the family $\mathcal{F}$ has bounded overlaps (`IsNFiniteBallFamily`). -/
theorem admissibleBallFamily_isNFinite (d : ℕ) [NeZero d] :
    ∃ N : ℕ, IsNFiniteBallFamily N (admissibleBallFamily d) := by
  obtain ⟨N, _, hfin⟩ := admissibleDilatedFamily_isNFinite d
  refine ⟨N, admissibleBallFamily_radius_pos d, fun x ↦ ?_⟩
  refine (Set.encard_le_encard fun k hk ↦ ?_).trans (hfin x)
  exact admissibleBallFamily_subset_dilated d k hk

/-- Property (iii)/(iv): $\|x\|^2$ varies by at most a uniform constant $A = A(d) > 0$ from
$\|c_k\|^2$ on every dilated ball $\hat{B}_k \in \hat{\mathcal{F}}$. -/
theorem admissibleDilatedFamily_norm_sq_oscillation (d : ℕ) [NeZero d] :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Metric.ball (admissibleDilatedFamily d k).1 (admissibleDilatedFamily d k).2 →
      |‖x‖ ^ 2 - ‖(admissibleDilatedFamily d k).1‖ ^ 2| ≤ A := by
  let R₀ := Real.sqrt (d : ℝ) * (2 : ℝ) ^ admissibleShellN0 d
  let A₀ := (admissibleDilationConst d * R₀) ^ 2
  let A₁ := admissibleDilationConst d * Real.sqrt (d : ℝ) * (4 * Real.sqrt (d : ℝ) + 1)
  let A := max A₀ A₁
  have hA₀_pos : 0 < A₀ := by
    have h1 : 0 < admissibleDilationConst d := zero_lt_one.trans (admissibleDilationConst_gt_one d)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have h2 : 0 < R₀ := by dsimp only [R₀]; positivity
    positivity
  refine ⟨A, lt_of_lt_of_le hA₀_pos (le_max_left _ _), fun k x hx ↦ ?_⟩
  dsimp only [admissibleDilatedFamily] at hx ⊢
  rw [Metric.mem_ball, dist_eq_norm] at hx
  unfold admissibleBallFamily at hx ⊢
  cases heq : admissibleIndexEquiv d k with
  | inl u =>
      cases u
      rw [heq] at hx
      dsimp only at hx ⊢
      rw [sub_zero] at hx
      rw [norm_zero, zero_pow two_ne_zero, sub_zero, abs_of_nonneg (sq_nonneg _)]
      have hsq : ‖x‖ ^ 2 ≤ A₀ := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
      exact hsq.trans (le_max_left _ _)
  | inr p =>
      rw [heq] at hx
      dsimp only [shellBall] at hx ⊢
      let n := p.1.1 + admissibleShellN0 d
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hx_lt : ‖x - (shellBall d p.1.1 p.1.2).1‖ <
          admissibleDilationConst d * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
        dsimp only [shellBall]
        rw [mul_assoc]
        exact hx
      have hc_le := shell_center_norm_le p.2
      change ‖(shellBall d p.1.1 p.1.2).1‖ ≤ 2 * Real.sqrt (d : ℝ) * (2 : ℝ) ^ n at hc_le
      have hdiff_le : |‖x‖ - ‖(shellBall d p.1.1 p.1.2).1‖| ≤
          admissibleDilationConst d * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ :=
        (abs_norm_sub_norm_le x _).trans hx_lt.le
      have hpowN0_gt : 4 * admissibleDilationConst d * (d : ℝ) < (2 : ℝ) ^ admissibleShellN0 d := by
        unfold admissibleDilationConst
        exact_mod_cast two_pow_admissibleShellN0_gt d
      have h2n_ge_n0 : (2 : ℝ) ^ admissibleShellN0 d ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ one_le_two (Nat.le_add_left _ _)
      have hsqrt_le_d : Real.sqrt (d : ℝ) ≤ (d : ℝ) := sqrt_dim_le_dim d
      have hCd_nn : 0 ≤ admissibleDilationConst d := by unfold admissibleDilationConst; positivity
      have hrad_le_2n : admissibleDilationConst d * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤
          (2 : ℝ) ^ n := by
        have h1 : admissibleDilationConst d * Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ n := by
          calc admissibleDilationConst d * Real.sqrt (d : ℝ)
              ≤ admissibleDilationConst d * (d : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le_d hCd_nn
            _ ≤ (2 : ℝ) ^ admissibleShellN0 d := by nlinarith
            _ ≤ (2 : ℝ) ^ n := h2n_ge_n0
        have hinv_le1 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
        calc admissibleDilationConst d * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹
            ≤ admissibleDilationConst d * Real.sqrt (d : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hinv_le1 (by positivity)
          _ ≤ (2 : ℝ) ^ n := by linarith
      have hsum_le : ‖x‖ + ‖(shellBall d p.1.1 p.1.2).1‖ ≤
          (4 * Real.sqrt (d : ℝ) + 1) * (2 : ℝ) ^ n := by
        have htri : ‖x‖ ≤ ‖x - (shellBall d p.1.1 p.1.2).1‖ + ‖(shellBall d p.1.1 p.1.2).1‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (x - (shellBall d p.1.1 p.1.2).1) (shellBall d p.1.1 p.1.2).1
        have hx_le : ‖x - (shellBall d p.1.1 p.1.2).1‖ ≤ (2 : ℝ) ^ n :=
          hx_lt.le.trans hrad_le_2n
        linarith
      have hid : ‖x‖ ^ 2 - ‖(shellBall d p.1.1 p.1.2).1‖ ^ 2 =
          (‖x‖ - ‖(shellBall d p.1.1 p.1.2).1‖) * (‖x‖ + ‖(shellBall d p.1.1 p.1.2).1‖) := by
        ring
      change |‖x‖ ^ 2 - ‖(shellBall d p.1.1 p.1.2).1‖ ^ 2| ≤ A
      rw [hid, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hdiff_rhs_nn :
          0 ≤ admissibleDilationConst d * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
        positivity
      calc |‖x‖ - ‖(shellBall d p.1.1 p.1.2).1‖| * (‖x‖ + ‖(shellBall d p.1.1 p.1.2).1‖)
          ≤ (admissibleDilationConst d * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ n)⁻¹) *
              ((4 * Real.sqrt (d : ℝ) + 1) * (2 : ℝ) ^ n) :=
            mul_le_mul hdiff_le hsum_le (add_nonneg (norm_nonneg _) (norm_nonneg _)) hdiff_rhs_nn
        _ = A₁ := by dsimp only [A₁]; field_simp [h2n_pos.ne']
        _ ≤ A := le_max_right _ _

/-- Uniform equivalence $e^{-\|x\|^2} \sim e^{-\|y\|^2}$ on every dilated ball $\hat{B}_k$
(and hence on every $B_k \subseteq \hat{B}_k$). -/
theorem admissibleDilatedFamily_gaussian_weight_equiv (d : ℕ) [NeZero d] :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (x y : EuclideanSpace ℝ (Fin d)),
      x ∈ Metric.ball (admissibleDilatedFamily d k).1 (admissibleDilatedFamily d k).2 →
      y ∈ Metric.ball (admissibleDilatedFamily d k).1 (admissibleDilatedFamily d k).2 →
      Real.exp (-‖x‖ ^ 2) ≤ Real.exp (2 * A) * Real.exp (-‖y‖ ^ 2) := by
  obtain ⟨A, hA, hosc⟩ := admissibleDilatedFamily_norm_sq_oscillation d
  refine ⟨A, hA, fun k x y hx hy ↦ ?_⟩
  have hx' := (abs_le.mp (hosc k x hx)).1
  have hy' := (abs_le.mp (hosc k y hy)).2
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith

end AdmissibleCovering

end Papers.arxiv_2208_11864
