module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Jimyeong Kim, "On the
   convergence of decentralized gradient descent with diminishing stepsize, revisited",
   arXiv:2203.09079v2, https://arxiv.org/abs/2203.09079v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09079.SequentialBound

import Papers.arxiv_2203_09079.Recurrence
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay

/-!
# Convergence Rate Bounds for Decentralized Gradient Descent with Diminishing Stepsize

This module formalizes the scalar comparison majorants `G(t)` and `K(t)`, the `O(t^{-p})`
convergence bound with super-polynomial transient remainder for `0 < p < 1` (Theorem 2.2),
the `O(t^{-1})` convergence bound for `p = 1` with `a > 2 / η` (Theorem 2.3), Remark 2.4 under
prior uniform boundedness, full Pythagorean total-error bounds, and joint non-vacuity verification
from Woocheol Choi and Jimyeong Kim, *On the convergence of decentralized gradient descent with
diminishing stepsize, revisited* (`arXiv:2203.09079v2`, Sections 2.1 and 5).

## Main declarations

* **Comparison majorants and trajectory dominance (Section 5, Eq. (5.5))**:
  - `Papers.arxiv_2203_09079.dgdMajorantG`,
    `Papers.arxiv_2203_09079.dgdMajorantK`,
    `Papers.arxiv_2203_09079.dgdMajorantG_nonneg`,
    `Papers.arxiv_2203_09079.dgdMajorantK_nonneg`,
    `Papers.arxiv_2203_09079.norm_dgdAvgVec_sub_dgdOptVec_le_majorant_add`.
* **Main convergence theorems (Theorems 2.2 and 2.3, Remark 2.4)**:
  - `Papers.arxiv_2203_09079.dgd_avg_error_bound_lt_one_of_uniform_bound`,
    `Papers.arxiv_2203_09079.dgd_avg_error_bound_lt_one`,
    `Papers.arxiv_2203_09079.dgd_avg_error_bound_lt_one_superpoly_rem`,
    `Papers.arxiv_2203_09079.dgdY4Corrected`,
    `Papers.arxiv_2203_09079.dgd_avg_error_bound_eq_one_of_uniform_bound`,
    `Papers.arxiv_2203_09079.dgd_avg_error_bound_eq_one`.
* **Pythagorean total-error convergence and non-vacuity verification**:
  - `Papers.arxiv_2203_09079.dgd_total_error_sq_bound_lt_one`,
    `Papers.arxiv_2203_09079.dgd_total_error_sq_bound_eq_one`,
    `Papers.arxiv_2203_09079.dgdBench_convergence_nonvacuous`.

## Source correspondence

* `Unconstrained_DGD_with_general_stepsize.tex` (`arXiv:2203.09079v2`):
  - Section 5 (`line 769`, Eq. (5.5) at `line 778`): `dgdMajorantG`, `dgdMajorantK`,
    `norm_dgdAvgVec_sub_dgdOptVec_le_majorant_add`.
  - Section 2.1 and Section 5, Theorem 2.2 (`line 278`, Eqs. (2.6), (2.7)):
    `dgd_avg_error_bound_lt_one`, `dgd_avg_error_bound_lt_one_superpoly_rem`.
  - Section 2.1 and Section 5, Theorem 2.3 (`line 309`, Eqs. (2.8), (2.9)):
    `dgdY4Corrected`, `dgd_avg_error_bound_eq_one`.
  - Section 2.1, Remark 2.4 (`line 328`): `dgd_avg_error_bound_lt_one_of_uniform_bound`,
    `dgd_avg_error_bound_eq_one_of_uniform_bound`.
  - Section 2.1, Pythagorean error decomposition (`line 256`): `dgd_total_error_sq_bound_lt_one`,
    `dgd_total_error_sq_bound_eq_one`.

## Formalization Notes

* **Section 2.1, Theorem 2.2 (`Unconstrained_DGD_with_general_stepsize.tex`, Eq. (2.7),
  line 295 vs. line 792)**:
  When rewriting `Q₁ * C' = Q₁ * L * d * 2 ^ p * a ^ 2 / (1 - β)` in terms of
  `Q₀ = Q₁ * L * d * 2 ^ p / η`, the exact identity is `Q₁ * C' = (Q₀ * η / (1 - β)) * a ^ 2`,
  which carries an additional factor of `η = μ * L / (μ + L)` compared to `dgdY2` at line 295.
  When `η ≤ 1`, `η * dgdY2 ≤ dgdY2`; for general `η > 0`, `dgd_avg_error_bound_lt_one` establishes
  Eq. (2.7) with `η * dgdY2` (which is bounded by `dgdY2` whenever `η ≤ 1`), and
  `dgd_avg_error_bound_lt_one_superpoly_rem` proves that both remainders decay as `O(t ^ (-N))`
  for every `N : ℝ` and `t ≥ 1` (avoiding `0 ^ (-N)` at `t = 0`).
* **Section 2.1, Theorem 2.3 (`Unconstrained_DGD_with_general_stepsize.tex`, Eq. (2.9),
  lines 322–324)**:
  (i) Because the decay exponent in `K(t + 1) ≤ (1 - η * a / (t + w)) * K(t) + ...` is
  `C = η * a` rather than `a`, the exponent parameter `l` must satisfy `0 ≤ l ≤ η * a - 1`
  (line 324 writes `0 ≤ l ≤ a - 1`).
  (ii) Inheriting the prefactor inversion from Lemma A.2 Part 1 (line 1303) and off-by-one index
  `t - 1` in the final forcing term, `dgdY4Corrected` replaces `w * (w + 1) ^ (l - 1)` by
  `(w + 1) ^ (l + 1) / w` and `(Real.sqrt β) ^ t` by `(Real.sqrt β) ^ (t - 1)` for `t ≥ 1`.
* **Section 2.1, Theorems 2.2 and 2.3 (`Unconstrained_DGD_with_general_stepsize.tex`, lines 293,
  317 vs. line 772)**:
  In `dgd_avg_error_bound_lt_one` and `dgd_avg_error_bound_eq_one`, the initial optimality-error
  term uses `‖dgdAvgVec X₀ - dgdOptVec f‖` (matching `G(0)` at line 772), which is bounded above
  by `‖X₀ - dgdOptVec f‖` via `norm_sub_dgdReplicate_sq` (Eq. (2.4)).
-/

public section

namespace Papers.arxiv_2203_09079

open Filter Set Topology
open scoped Gradient InnerProductSpace Matrix

/-! ### 1. Comparison Sequences `G(t)` and `K(t)` and Trajectory Dominance -/

section Majorants

/-- First scalar comparison recurrence `G(t)` in Section 5 (`G(0) = G₀`,
`G(t + 1) = (1 - C / (t + w) ^ p) * G(t) + C' / (t + w) ^ (2 * p)`). -/
noncomputable def dgdMajorantG (C C' w p G₀ : ℝ) : ℕ → ℝ
  | 0 => G₀
  | t + 1 => (1 - C / ((t : ℝ) + w) ^ p) * dgdMajorantG C C' w p G₀ t +
      C' / ((t : ℝ) + w) ^ (2 * p)

/-- Definitional equations for `dgdMajorantG`. -/
theorem dgdMajorantG_def (C C' w p G₀ : ℝ) :
    dgdMajorantG C C' w p G₀ 0 = G₀ ∧
      ∀ t, dgdMajorantG C C' w p G₀ (t + 1) =
        (1 - C / ((t : ℝ) + w) ^ p) * dgdMajorantG C C' w p G₀ t +
          C' / ((t : ℝ) + w) ^ (2 * p) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem dgdMajorantG_zero (C C' w p G₀ : ℝ) :
    dgdMajorantG C C' w p G₀ 0 = G₀ := (dgdMajorantG_def C C' w p G₀).1

@[simp, grind =] theorem dgdMajorantG_succ (C C' w p G₀ : ℝ) (t : ℕ) :
    dgdMajorantG C C' w p G₀ (t + 1) =
      (1 - C / ((t : ℝ) + w) ^ p) * dgdMajorantG C C' w p G₀ t +
        C' / ((t : ℝ) + w) ^ (2 * p) := (dgdMajorantG_def C C' w p G₀).2 t

/-- Second scalar comparison recurrence `K(t)` in Section 5 (`K(0) = 0`,
`K(t + 1) = (1 - C / (t + w) ^ p) * K(t) + a * L * V(t) / (t + w) ^ p`). -/
noncomputable def dgdMajorantK (C a L w p : ℝ) (V : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - C / ((t : ℝ) + w) ^ p) * dgdMajorantK C a L w p V t +
      a * L * V t / ((t : ℝ) + w) ^ p

/-- Definitional equations for `dgdMajorantK`. -/
theorem dgdMajorantK_def (C a L w p : ℝ) (V : ℕ → ℝ) :
    dgdMajorantK C a L w p V 0 = 0 ∧
      ∀ t, dgdMajorantK C a L w p V (t + 1) =
        (1 - C / ((t : ℝ) + w) ^ p) * dgdMajorantK C a L w p V t +
          a * L * V t / ((t : ℝ) + w) ^ p :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem dgdMajorantK_zero (C a L w p : ℝ) (V : ℕ → ℝ) :
    dgdMajorantK C a L w p V 0 = 0 := (dgdMajorantK_def C a L w p V).1

@[simp, grind =] theorem dgdMajorantK_succ (C a L w p : ℝ) (V : ℕ → ℝ) (t : ℕ) :
    dgdMajorantK C a L w p V (t + 1) =
      (1 - C / ((t : ℝ) + w) ^ p) * dgdMajorantK C a L w p V t +
        a * L * V t / ((t : ℝ) + w) ^ p := (dgdMajorantK_def C a L w p V).2 t

private lemma step_factor_nonneg {C w p : ℝ} (hC : 0 ≤ C) (hw : 0 < w) (hp : 0 ≤ p)
    (hstep : C / w ^ p ≤ 1) (t : ℕ) : 0 ≤ 1 - C / ((t : ℝ) + w) ^ p := by
  have hle : C / ((t : ℝ) + w) ^ p ≤ C / w ^ p :=
    div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hw p)
      (Real.rpow_le_rpow hw.le (by linarith [Nat.cast_nonneg (α := ℝ) t]) hp)
  linarith

/-- Nonnegativity of `dgdMajorantG` when `0 ≤ C`, `0 ≤ C'`, `0 < w`, `0 ≤ p`, `C / w ^ p ≤ 1`, and
`0 ≤ G₀`. -/
theorem dgdMajorantG_nonneg {C C' w p G₀ : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hw : 0 < w)
    (hp : 0 ≤ p) (hstep : C / w ^ p ≤ 1) (hG₀ : 0 ≤ G₀) (t : ℕ) :
    0 ≤ dgdMajorantG C C' w p G₀ t := by
  induction t with
  | zero => simpa using hG₀
  | succ k ih =>
    rw [dgdMajorantG_succ]
    refine add_nonneg (mul_nonneg (step_factor_nonneg hC hw hp hstep k) ih)
      (div_nonneg hC' (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) _))

/-- Nonnegativity of `dgdMajorantK` when `0 ≤ C`, `0 ≤ a`, `0 ≤ L`, `0 < w`, `0 ≤ p`,
`C / w ^ p ≤ 1`, and `∀ s, 0 ≤ V s`. -/
theorem dgdMajorantK_nonneg {C a L w p : ℝ} {V : ℕ → ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hw : 0 < w) (hp : 0 ≤ p) (hstep : C / w ^ p ≤ 1) (hV : ∀ s, 0 ≤ V s) (t : ℕ) :
    0 ≤ dgdMajorantK C a L w p V t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [dgdMajorantK_succ]
    refine add_nonneg (mul_nonneg (step_factor_nonneg hC hw hp hstep k) ih)
      (div_nonneg (mul_nonneg (mul_nonneg ha hL) (hV k))
        (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) _))

private lemma stepsize_half_le_two_pow {a w p : ℝ} (ha : 0 ≤ a) (hw : 1 ≤ w) (hp : 0 ≤ p)
    (t : ℕ) : dgdPowerStepsize a w p (t / 2) ≤ (2 : ℝ) ^ p * a / ((t : ℝ) + w) ^ p := by
  rw [dgdPowerStepsize_def]
  have htw_pos : 0 < (t : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hgap : ((t : ℝ) + w) / 2 ≤ ((t / 2 : ℕ) : ℝ) + w := by
    have h2 : (t : ℝ) ≤ 2 * ((t / 2 : ℕ) : ℝ) + 1 := by
      have : t ≤ 2 * (t / 2) + 1 := by omega
      exact_mod_cast this
    linarith
  have hpow := Real.rpow_le_rpow (div_nonneg htw_pos.le zero_le_two) hgap hp
  rw [Real.div_rpow htw_pos.le zero_le_two] at hpow
  have hdiv := div_le_div_of_nonneg_left ha (div_pos (Real.rpow_pos_of_pos htw_pos p)
    (Real.rpow_pos_of_pos zero_lt_two p)) hpow
  refine hdiv.trans (Eq.le ?_)
  field_simp [(Real.rpow_pos_of_pos htw_pos p).ne', (Real.rpow_pos_of_pos zero_lt_two p).ne']

private lemma eta_mul_stepsize_zero_le_half {μ L α0 : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : α0 ≤ 2 / (μ + L)) : dgdEta μ L * α0 ≤ 1 / 2 := by
  have hsum : 0 < μ + L := add_pos hμ hL
  have hη : 0 < dgdEta μ L := dgdEta_pos hμ hL
  have h1 : dgdEta μ L * α0 ≤ dgdEta μ L * (2 / (μ + L)) :=
    mul_le_mul_of_nonneg_left hα0 hη.le
  have h2 : dgdEta μ L * (2 / (μ + L)) = 2 * μ * L / (μ + L) ^ 2 := by
    rw [dgdEta_def]; field_simp [hsum.ne']
  have h3 : 2 * μ * L / (μ + L) ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hsum) zero_lt_two]
    nlinarith [sq_nonneg (L - μ)]
  linarith

private lemma standing_params_pos {m d : ℕ} [NeZero m]
    {L_loc : Fin m → ℝ} {μ : ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hf : IsSmoothCostFamily L_loc f) (hμ : 0 < μ) (hG : G.Connected)
    (hW : IsMixingMatrix G W) :
    0 < dgdMaxLip L_loc ∧ 0 < dgdEta μ (dgdMaxLip L_loc) ∧
      0 ≤ mixingSpectralNorm W ∧ mixingSpectralNorm W < 1 ∧
      0 < 1 - mixingSpectralNorm W ∧ 0 ≤ dgdGradBound f (dgdOpt f) := by
  have hL : 0 < dgdMaxLip L_loc := hf.dgdMaxLip_pos
  have hβ1 : mixingSpectralNorm W < 1 := mixingSpectralNorm_lt_one hG hW
  exact ⟨hL, dgdEta_pos hμ hL, mixingSpectralNorm_nonneg W, hβ1, sub_pos.mpr hβ1,
    dgdGradBound_nonneg f (dgdOpt f)⟩

/-- **Trajectory dominance by comparison majorants (Section 5, Eq. (5.5)):**
under standing smoothness, strong convexity, graph connectivity, mixing assumptions,
`0 < a`, `1 ≤ w`, `0 < p`, `dgdPowerStepsize a w p 0 ≤ 2 / (μ + L)`, and a uniform trajectory
bound `R ≥ 0`, the consensus-averaged optimality error satisfies
`‖dgdAvgVec (dgdIter W f α X₀ t) - dgdOptVec f‖ ≤ G(t) + K(t)` for all `t : ℕ`. -/
theorem norm_dgdAvgVec_sub_dgdOptVec_le_majorant_add {m d : ℕ} [NeZero m]
    {L_loc : Fin m → ℝ} {μ a w p R : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hf : IsSmoothCostFamily L_loc f) (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) (hG : G.Connected)
    (hW : IsMixingMatrix G W) (ha : 0 < a) (hw : 1 ≤ w) (hp : 0 < p)
    (hα0 : dgdPowerStepsize a w p 0 ≤ 2 / (μ + dgdMaxLip L_loc)) (hR : 0 ≤ R)
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (hunif : ∀ t,
      ‖dgdAvgVec (dgdIter W f (dgdPowerStepsize a w p) X₀ t) - dgdOptVec f‖ ≤ R ∧
      ‖dgdIter W f (dgdPowerStepsize a w p) X₀ t -
        dgdAvgVec (dgdIter W f (dgdPowerStepsize a w p) X₀ t)‖ ≤ R) (t : ℕ) :
    let L := dgdMaxLip L_loc
    let β := mixingSpectralNorm W
    let stepD := dgdStepD L R m (dgdGradBound f (dgdOpt f))
    let C := dgdEta μ L * a
    let C' := L * stepD * (2 : ℝ) ^ p * a ^ 2 / (1 - β)
    let V : ℕ → ℝ := fun s ↦
      β ^ s * ‖X₀ - dgdAvgVec X₀‖ +
        Real.rpow β ((s : ℝ) / 2) / (1 - β) * (stepD * dgdPowerStepsize a w p 0)
    ‖dgdAvgVec (dgdIter W f (dgdPowerStepsize a w p) X₀ t) - dgdOptVec f‖ ≤
      dgdMajorantG C C' w p ‖dgdAvgVec X₀ - dgdOptVec f‖ t + dgdMajorantK C a L w p V t := by
  dsimp only
  set L : ℝ := dgdMaxLip L_loc
  set β : ℝ := mixingSpectralNorm W
  set η : ℝ := dgdEta μ L
  set stepD : ℝ := dgdStepD L R m (dgdGradBound f (dgdOpt f))
  set α : ℕ → ℝ := dgdPowerStepsize a w p
  set C : ℝ := η * a
  set C' : ℝ := L * stepD * (2 : ℝ) ^ p * a ^ 2 / (1 - β)
  set V : ℕ → ℝ := fun s ↦
    β ^ s * ‖X₀ - dgdAvgVec X₀‖ + Real.rpow β ((s : ℝ) / 2) / (1 - β) * (stepD * α 0)
  obtain ⟨(hL : 0 < L), (hη : 0 < η), (hβ0 : 0 ≤ β), (hβ1 : β < 1),
    (h1β : 0 < 1 - β), (hD : 0 ≤ dgdGradBound f (dgdOpt f))⟩ := standing_params_pos hf hμ hG hW
  have hw_pos : 0 < w := by linarith
  have hstepD : 0 ≤ stepD := dgdStepD_nonneg hL.le hR m hD
  have hα_anti : Antitone α := dgdPowerStepsize_antitone ha.le hw_pos hp.le
  have hα_nonneg : ∀ s, 0 ≤ α s := fun s ↦ (dgdPowerStepsize_pos ha hw_pos s).le
  have hstep_le : C / w ^ p ≤ 1 := by
    have heq : C / w ^ p = η * α 0 := by
      dsimp only [C, α]; rw [dgdPowerStepsize_zero]; ring
    rw [heq]
    linarith [eta_mul_stepsize_zero_le_half hμ hL hα0]
  induction t with
  | zero => simp
  | succ k ih =>
    have hstep1 := norm_dgdAvgVec_dgdIter_succ_sub_le hf hμ hsc hW.mem_doublyStochastic
      hα_anti hα_nonneg hα0 X₀ k
    have hcons := consensus_error_bound_of_uniform_bound hf hG hW hα_anti hα_nonneg hR X₀ hunif k
    dsimp only at hcons
    have h1_eq : 1 - η * α k = 1 - C / ((k : ℝ) + w) ^ p := by
      dsimp only [C, α]; rw [dgdPowerStepsize_def]; ring
    have hfac_nn : 0 ≤ 1 - C / ((k : ℝ) + w) ^ p :=
      step_factor_nonneg (mul_nonneg hη.le ha.le) hw_pos hp.le hstep_le k
    have hm1 := mul_le_mul_of_nonneg_left ih hfac_nn
    rw [h1_eq] at hstep1
    have hLα_nn : 0 ≤ L * α k := mul_nonneg hL.le (hα_nonneg k)
    have hhalf := stepsize_half_le_two_pow ha.le hw hp.le k
    have hkw_pos : 0 < (k : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hquad_le : L * α k * (stepD / (1 - β) * α (k / 2)) ≤ C' / ((k : ℝ) + w) ^ (2 * p) := by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hhalf (div_nonneg hstepD h1β.le)) hLα_nn
      refine hmul.trans (Eq.le ?_)
      dsimp only [α, C']; rw [dgdPowerStepsize_def]
      rw [show (2 : ℝ) * p = p + p by ring, Real.rpow_add hkw_pos]
      field_simp [h1β.ne', (Real.rpow_pos_of_pos hkw_pos p).ne']
    have hcons_le : ‖dgdIter W f α X₀ k - dgdAvgVec (dgdIter W f α X₀ k)‖ ≤
        stepD / (1 - β) * α (k / 2) + V k := by
      refine hcons.trans (Eq.le ?_)
      dsimp only [stepD, L, β, V, α]; ring
    have hmul2 := mul_le_mul_of_nonneg_left hcons_le hLα_nn
    have hV_eq : L * α k * V k = a * L * V k / ((k : ℝ) + w) ^ p := by
      dsimp only [α]; rw [dgdPowerStepsize_def]; ring
    rw [dgdMajorantG_succ, dgdMajorantK_succ]
    linarith [mul_add (1 - C / ((k : ℝ) + w) ^ p)
      (dgdMajorantG C C' w p ‖dgdAvgVec X₀ - dgdOptVec f‖ k) (dgdMajorantK C a L w p V k),
      mul_add (L * α k) (stepD / (1 - β) * α (k / 2)) (V k)]

end Majorants

/-! ### 2. Main Convergence Theorems for `0 < p < 1` and `p = 1` -/

section MainTheorems

private lemma exp_half_le_sqrt_exp {x : ℝ} (hx : x ≤ 1 / 2) :
    Real.exp x ≤ Real.sqrt (Real.exp 1) := by
  rw [← Real.exp_half]; exact Real.exp_le_exp.mpr hx

private lemma one_add_inv_rpow_le_sqrt_exp {w C : ℝ} (hw : 0 < w) (hC0 : 0 ≤ C)
    (hCw : C / w ≤ 1 / 2) : ((w + 1) / w) ^ C ≤ Real.sqrt (Real.exp 1) := by
  have hw1_pos : 0 < (w + 1) / w := div_pos (by linarith) hw
  have h1w : (w + 1) / w = 1 + 1 / w := by field_simp [hw.ne']
  have hexp1 : (w + 1) / w ≤ Real.exp (1 / w) := by
    rw [h1w]; linarith [Real.add_one_le_exp (1 / w)]
  have hpow := Real.rpow_le_rpow hw1_pos.le hexp1 hC0
  have hpow' : (Real.exp (1 / w)) ^ C = Real.exp (C / w) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _) C, Real.log_exp]; congr 1; ring
  rw [hpow'] at hpow; exact hpow.trans (exp_half_le_sqrt_exp hCw)

private lemma dgdV_le_sqrt_pow_mul_R0 {β stepD α0 cons0 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hcons : 0 ≤ cons0) (hsa : 0 ≤ stepD * α0) (s : ℕ) :
    β ^ s * cons0 + Real.rpow β ((s : ℝ) / 2) / (1 - β) * (stepD * α0) ≤
      dgdR0 cons0 stepD α0 β / (1 - β) * (Real.sqrt β) ^ s := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hsqrt_pow : (Real.sqrt β) ^ s = Real.rpow β ((s : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ0]; congr 1; ring
  have hpow_rpow : β ^ s ≤ Real.rpow β ((s : ℝ) / 2) := by
    rcases eq_or_lt_of_le hβ0 with rfl | hβpos
    · rcases eq_or_ne s 0 with rfl | hs
      · simp
      · rw [zero_pow hs]; exact Real.rpow_nonneg le_rfl _
    · rw [← Real.rpow_natCast β s]
      exact Real.rpow_le_rpow_of_exponent_ge hβpos hβ1.le (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hpow_le : β ^ s ≤ Real.rpow β ((s : ℝ) / 2) / (1 - β) :=
    hpow_rpow.trans (le_div_self (Real.rpow_nonneg hβ0 _) h1β (by linarith))
  have h1 : β ^ s * cons0 ≤ Real.rpow β ((s : ℝ) / 2) / (1 - β) * cons0 :=
    mul_le_mul_of_nonneg_right hpow_le hcons
  have h2 : Real.rpow β ((s : ℝ) / 2) / (1 - β) * (stepD * α0) ≤
      Real.rpow β ((s : ℝ) / 2) / (1 - β) * (stepD * α0 / (1 - β)) :=
    mul_le_mul_of_nonneg_left (le_div_self hsa h1β (by linarith))
      (div_nonneg (Real.rpow_nonneg hβ0 _) h1β.le)
  have hrhs : Real.rpow β ((s : ℝ) / 2) / (1 - β) * cons0 +
      Real.rpow β ((s : ℝ) / 2) / (1 - β) * (stepD * α0 / (1 - β)) =
      (cons0 + stepD * α0 / (1 - β)) / (1 - β) * Real.rpow β ((s : ℝ) / 2) := by
    field_simp [h1β.ne']
  rw [hsqrt_pow, dgdR0_def]
  linarith

private lemma majorantG_rec_shift {C C' w p G₀ : ℝ} (t : ℕ) (ht : 1 ≤ t) :
    dgdMajorantG C C' w p G₀ t ≤
      (1 - C / (((t : ℝ) + w - 1) ^ p)) * dgdMajorantG C C' w p G₀ (t - 1) +
        C' / (((t : ℝ) + w - 1) ^ (2 * p)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [dgdMajorantG_succ]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hcast : (((k + 1 : ℕ) : ℝ) + w - 1) = (k : ℝ) + w := by push_cast; ring
  rw [hcast]

private lemma majorantK_bound_lt_one {C a L w p R0 β : ℝ} {V : ℕ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hC : 0 < C) (ha : 0 < a) (hL : 0 < L) (hw : 1 ≤ w) (hβ1 : β < 1)
    (hR0 : 0 ≤ R0) (hstep : C / w ^ p < 1)
    (hV : ∀ s, V s ≤ R0 / (1 - β) * (Real.sqrt β) ^ s) (t : ℕ) (ht : 1 ≤ t) :
    dgdMajorantK C a L w p V t ≤
      a * L * R0 / ((1 - β) * w ^ p) *
        (Real.exp (-C / 2 * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p)) / (1 - Real.sqrt β) +
          (Real.sqrt β) ^ ((t - 1) / 2) / (1 - Real.sqrt β)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hw_pos : 0 < w := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hsqrt_nn : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hsqrt_lt1 : Real.sqrt β < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by linarith)
  have h1sb : 0 < 1 - Real.sqrt β := sub_pos.mpr hsqrt_lt1
  have hrec : ∀ s : ℕ, dgdMajorantK C a L w p V (s + 1) ≤
      (1 - C / ((s : ℝ) + w) ^ p) * dgdMajorantK C a L w p V s +
        (a * L * R0 / (1 - β)) * (Real.sqrt β) ^ s / ((s : ℝ) + w) ^ p := fun s ↦ by
    rw [dgdMajorantK_succ]
    have hmul := mul_le_mul_of_nonneg_left (hV s) (mul_nonneg ha.le hL.le)
    have hden : 0 ≤ ((s : ℝ) + w) ^ p :=
      Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s]) p
    have hdiv := div_le_div_of_nonneg_right hmul hden
    have heq : a * L * (R0 / (1 - β) * (Real.sqrt β) ^ s) / ((s : ℝ) + w) ^ p =
        (a * L * R0 / (1 - β)) * (Real.sqrt β) ^ s / ((s : ℝ) + w) ^ p := by ring
    exact add_le_add le_rfl (hdiv.trans_eq heq)
  have hlem := exp_recurrence_bound_lt_one hp0 hp1 hC
    (div_nonneg (mul_nonneg (mul_nonneg ha.le hL.le) hR0) h1β.le) hw_pos hsqrt_nn hsqrt_lt1
    hstep (dgdMajorantK_zero _ _ _ _ _ _) hrec k
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  refine hlem.trans (Eq.le ?_)
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast, show ((k : ℝ) + 1 - 1) = (k : ℝ) by ring,
    show (k : ℝ) + 1 + w = (k : ℝ) + 1 + w by rfl]
  field_simp [h1β.ne', (Real.rpow_pos_of_pos hw_pos p).ne', h1sb.ne']

/-- **Remark 2.4 (`Unconstrained_DGD_with_general_stepsize.tex:328`, `0 < p < 1`, prior uniform
boundedness):** under standing assumptions and a prior uniform trajectory bound `R ≥ 0` on both
`‖dgdAvgVec X(t) - dgdOptVec f‖` and `‖X(t) - dgdAvgVec X(t)‖` with
`dgdPowerStepsize a w p 0 ≤ 2 / (μ + L)`, the consensus-average optimality error satisfies Eq. (2.7)
with exact factor `η` on `dgdY2` (and hence with `dgdY2` directly whenever `η ≤ 1`). -/
theorem dgd_avg_error_bound_lt_one_of_uniform_bound {m d : ℕ} [NeZero m]
    {L_loc : Fin m → ℝ} {μ a w p R : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hf : IsSmoothCostFamily L_loc f) (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) (hG : G.Connected)
    (hW : IsMixingMatrix G W) (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hw : 1 ≤ w)
    (hα0 : dgdPowerStepsize a w p 0 ≤ 2 / (μ + dgdMaxLip L_loc)) (hR : 0 ≤ R)
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (hunif : ∀ t,
      ‖dgdAvgVec (dgdIter W f (dgdPowerStepsize a w p) X₀ t) - dgdOptVec f‖ ≤ R ∧
      ‖dgdIter W f (dgdPowerStepsize a w p) X₀ t -
        dgdAvgVec (dgdIter W f (dgdPowerStepsize a w p) X₀ t)‖ ≤ R)
    {t : ℕ} (ht : 0 < ((t / 2 : ℕ) : ℝ) + w - 1) :
    let L := dgdMaxLip L_loc
    let β := mixingSpectralNorm W
    let η := dgdEta μ L
    let stepD := dgdStepD L R m (dgdGradBound f (dgdOpt f))
    let R₀ := dgdR0 ‖X₀ - dgdAvgVec X₀‖ stepD (dgdPowerStepsize a w p 0) β
    let Q₀ := dgdQ0 w p L stepD η
    ‖dgdAvgVec (dgdIter W f (dgdPowerStepsize a w p) X₀ t) - dgdOptVec f‖ ≤
      Q₀ * Real.sqrt (Real.exp 1) * a / (1 - β) * (((t / 2 : ℕ) : ℝ) + w - 1) ^ (-p) +
        dgdY1 η a w p ‖dgdAvgVec X₀ - dgdOptVec f‖ t +
        η * dgdY2 Q₀ β η a w p t +
        (if t = 0 then 0 else dgdY3 a L R₀ β w p η t) := by
  dsimp only
  set L : ℝ := dgdMaxLip L_loc
  set β : ℝ := mixingSpectralNorm W
  set η : ℝ := dgdEta μ L
  set stepD : ℝ := dgdStepD L R m (dgdGradBound f (dgdOpt f))
  set α : ℕ → ℝ := dgdPowerStepsize a w p
  set R₀ : ℝ := dgdR0 ‖X₀ - dgdAvgVec X₀‖ stepD (α 0) β
  set Q₀ : ℝ := dgdQ0 w p L stepD η
  set C : ℝ := η * a
  set C' : ℝ := L * stepD * (2 : ℝ) ^ p * a ^ 2 / (1 - β)
  obtain ⟨(hL : 0 < L), (hη : 0 < η), (hβ0 : 0 ≤ β), (hβ1 : β < 1),
    (h1β : 0 < 1 - β), (hD : 0 ≤ dgdGradBound f (dgdOpt f))⟩ := standing_params_pos hf hμ hG hW
  have hw_pos : 0 < w := by linarith
  have hstepD : 0 ≤ stepD := dgdStepD_nonneg hL.le hR m hD
  have hR₀ : 0 ≤ R₀ := dgdR0_nonneg (norm_nonneg _) hstepD (dgdPowerStepsize_pos ha hw_pos 0).le hβ1
  have hdom := norm_dgdAvgVec_sub_dgdOptVec_le_majorant_add hf hμ hsc hG hW ha hw hp0 hα0 hR
    X₀ hunif t
  dsimp only at hdom
  have hCw_half : C / w ^ p ≤ 1 / 2 := by
    have heq : C / w ^ p = η * α 0 := by dsimp only [C, α]; rw [dgdPowerStepsize_zero]; ring
    rw [heq]; exact eta_mul_stepsize_zero_le_half hμ hL hα0
  have hCw_lt1 : C / w ^ p < 1 := by linarith
  have hC_pos : 0 < C := mul_pos hη ha
  have hC'_nn : 0 ≤ C' :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL.le hstepD) (Real.rpow_nonneg zero_le_two _))
      (sq_nonneg a)) h1β.le
  have hG_rec : ∀ s ≥ 1, dgdMajorantG C C' w p ‖dgdAvgVec X₀ - dgdOptVec f‖ s ≤
      (1 - C / (((s : ℝ) + w - 1) ^ p)) *
        dgdMajorantG C C' w p ‖dgdAvgVec X₀ - dgdOptVec f‖ (s - 1) +
        C' / (((s : ℝ) + w - 1) ^ (2 * p)) :=
    fun s hs ↦ majorantG_rec_shift s hs
  have hG_rate := recurrence_rate_lt_one (A := dgdMajorantG C C' w p ‖dgdAvgVec X₀ - dgdOptVec f‖)
    hp0 hp1 hp0 hC_pos hC'_nn hw hCw_lt1
    (by
      rw [dgdMajorantG_zero]
      exact norm_nonneg _)
    (fun s hs ↦ by simpa [show p + p = 2 * p by ring] using hG_rec s hs) t ht
  rw [dgdMajorantG_zero] at hG_rate
  have hδ_le : ((w + 1) / w) ^ (p + p) * C' / C * Real.exp (C / w ^ p) ≤
      Q₀ * Real.sqrt (Real.exp 1) * a / (1 - β) := by
    have hcoeff : ((w + 1) / w) ^ (p + p) * C' / C = Q₀ * a / (1 - β) := by
      dsimp only [Q₀, C', C]; rw [dgdQ0_def, dgdQ1_def, show p + p = 2 * p by ring]
      field_simp [hη.ne', ha.ne', h1β.ne']
    rw [hcoeff]
    have hQ₀_nn : 0 ≤ Q₀ := by
      dsimp only [Q₀]; rw [dgdQ0_def]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (dgdQ1_pos hw_pos p).le hL.le) hstepD) (Real.rpow_nonneg zero_le_two _)) hη.le
    exact (mul_le_mul_of_nonneg_left (exp_half_le_sqrt_exp hCw_half)
      (div_nonneg (mul_nonneg hQ₀_nn ha.le) h1β.le)).trans (Eq.le (by ring))
  have hfirst_le := mul_le_mul_of_nonneg_right hδ_le (Real.rpow_nonneg ht.le (-p))
  have hrem_eq : recurrenceRemLtOne p p C C' w ‖dgdAvgVec X₀ - dgdOptVec f‖ t =
      dgdY1 η a w p ‖dgdAvgVec X₀ - dgdOptVec f‖ t + η * dgdY2 Q₀ β η a w p t := by
    rw [recurrenceRemLtOne_def, dgdY1_def, dgdY2_def]
    congr 1
    have hsum_eq : ∑ s ∈ Finset.Icc 1 (t / 2 - 1), (1 : ℝ) / ((s : ℝ) + w) ^ (p + p) =
        ∑ s ∈ Finset.Icc 1 (t / 2 - 1), (1 : ℝ) / (w + (s : ℝ)) ^ (2 * p) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [add_comm (s : ℝ) w, show p + p = 2 * p by ring]
    have hpref_eq : ((w + 1) / w) ^ (p + p) * C' *
        Real.exp (-(C * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p)) =
        η * (Q₀ / (1 - β) * Real.exp (-(η * a) / 2 * ((t : ℝ) / ((t : ℝ) + w) ^ p))) *
          a ^ 2 := by
      dsimp only [Q₀, C, C']; rw [dgdQ0_def, dgdQ1_def, show p + p = 2 * p by ring]
      rw [show -(η * a * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p) =
        -(η * a) / 2 * ((t : ℝ) / ((t : ℝ) + w) ^ p) by ring]
      field_simp [hη.ne', h1β.ne']
    rw [hsum_eq, hpref_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [↓reduceIte, dgdMajorantK_zero, add_zero] at hdom hG_rate ⊢
    dsimp only [C, C', stepD, L, β, α] at hG_rate hfirst_le hrem_eq ⊢
    linarith
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    simp only [ht0, ↓reduceIte]
    have hK_le := majorantK_bound_lt_one hp0 hp1 hC_pos ha hL hw hβ1 hR₀ hCw_lt1
      (fun s ↦ dgdV_le_sqrt_pow_mul_R0 hβ0 hβ1 (norm_nonneg _)
        (mul_nonneg hstepD (dgdPowerStepsize_pos ha hw_pos 0).le) s) t ht1
    have hK_eq : a * L * R₀ / ((1 - β) * w ^ p) *
        (Real.exp (-C / 2 * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p)) / (1 - Real.sqrt β) +
          (Real.sqrt β) ^ ((t - 1) / 2) / (1 - Real.sqrt β)) =
        dgdY3 a L R₀ β w p η t := by
      rw [dgdY3_def]
    rw [hK_eq] at hK_le
    dsimp only [C, C', stepD, L, β, α] at hG_rate hfirst_le hrem_eq hK_le ⊢
    linarith

/-- **Theorem 2.2 (`Unconstrained_DGD_with_general_stepsize.tex:278`, Eqs. (2.6) and (2.7),
`0 < p < 1`):** under standing assumptions with `0 < p < 1`, `a > 0`, `w ≥ 1`, and
`a / w ^ p < η * (1 - β) / (L * (η + L))` (and `a / w ^ p ≤ 2 / (μ + L)`), the consensus-averaged
optimality error converges at rate `O(t ^ (-p))` bounded by Eq. (2.7) (with exact `η * dgdY2`, which
is bounded by `dgdY2` whenever `η ≤ 1`). -/
theorem dgd_avg_error_bound_lt_one {m d : ℕ} [NeZero m]
    {L_loc : Fin m → ℝ} {μ a w p : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hf : IsSmoothCostFamily L_loc f) (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) (hG : G.Connected)
    (hW : IsMixingMatrix G W) (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hw : 1 ≤ w)
    (hα0 : dgdPowerStepsize a w p 0 < dgdEta μ (dgdMaxLip L_loc) * (1 - mixingSpectralNorm W) /
      (dgdMaxLip L_loc * (dgdEta μ (dgdMaxLip L_loc) + dgdMaxLip L_loc)))
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < ((t / 2 : ℕ) : ℝ) + w - 1) :
    let L := dgdMaxLip L_loc
    let β := mixingSpectralNorm W
    let η := dgdEta μ L
    let R := dgdUniformBoundR m L μ β (dgdGradBound f (dgdOpt f)) (dgdPowerStepsize a w p 0)
      ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖
    let stepD := dgdStepD L R m (dgdGradBound f (dgdOpt f))
    let R₀ := dgdR0 ‖X₀ - dgdAvgVec X₀‖ stepD (dgdPowerStepsize a w p 0) β
    let Q₀ := dgdQ0 w p L stepD η
    ‖dgdAvgVec (dgdIter W f (dgdPowerStepsize a w p) X₀ t) - dgdOptVec f‖ ≤
      Q₀ * Real.sqrt (Real.exp 1) * a / (1 - β) * (((t / 2 : ℕ) : ℝ) + w - 1) ^ (-p) +
        dgdY1 η a w p ‖dgdAvgVec X₀ - dgdOptVec f‖ t +
        η * dgdY2 Q₀ β η a w p t +
        (if t = 0 then 0 else dgdY3 a L R₀ β w p η t) := by
  dsimp only
  set L : ℝ := dgdMaxLip L_loc
  set β : ℝ := mixingSpectralNorm W
  set η : ℝ := dgdEta μ L
  set R : ℝ := dgdUniformBoundR m L μ β (dgdGradBound f (dgdOpt f)) (dgdPowerStepsize a w p 0)
    ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖
  set stepD : ℝ := dgdStepD L R m (dgdGradBound f (dgdOpt f))
  set R₀ : ℝ := dgdR0 ‖X₀ - dgdAvgVec X₀‖ stepD (dgdPowerStepsize a w p 0) β
  set Q₀ : ℝ := dgdQ0 w p L stepD η
  obtain ⟨(hL : 0 < L), (hη : 0 < η), _, (hβ1 : β < 1),
    (h1β : 0 < 1 - β), (hD : 0 ≤ dgdGradBound f (dgdOpt f))⟩ := standing_params_pos hf hμ hG hW
  have hw_pos : 0 < w := by linarith
  have hstepD : 0 ≤ stepD := dgdStepD_nonneg hL.le
    (dgdUniformBoundR_nonneg m L μ β _ (dgdPowerStepsize a w p 0) _ _ (norm_nonneg _)) m hD
  have hR₀ : 0 ≤ R₀ := dgdR0_nonneg (norm_nonneg _) hstepD (dgdPowerStepsize_pos ha hw_pos 0).le hβ1
  have hQ₀ : 0 ≤ Q₀ := by
    dsimp only [Q₀]; rw [dgdQ0_def]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (dgdQ1_pos hw_pos p).le hL.le) hstepD) (Real.rpow_nonneg zero_le_two _)) hη.le
  rcases eq_or_ne d 0 with rfl | hd
  · have : Subsingleton (PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 0)) := inferInstance
    rw [Subsingleton.elim (dgdAvgVec (dgdIter W f (dgdPowerStepsize a w p) X₀ t)) (dgdOptVec f),
      sub_self, norm_zero]
    have ht1 : 0 ≤ Q₀ * Real.sqrt (Real.exp 1) * a / (1 - β) *
        (((t / 2 : ℕ) : ℝ) + w - 1) ^ (-p) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hQ₀ (Real.sqrt_nonneg _)) ha.le) h1β.le)
        (Real.rpow_nonneg ht.le (-p))
    have ht2 : 0 ≤ dgdY1 η a w p ‖dgdAvgVec X₀ - dgdOptVec f‖ t := by
      rw [dgdY1_def]; exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    have ht3 : 0 ≤ η * dgdY2 Q₀ β η a w p t := by
      rw [dgdY2_def]
      exact mul_nonneg hη.le (mul_nonneg (mul_nonneg (div_nonneg hQ₀ h1β.le) (Real.exp_nonneg _))
        (Finset.sum_nonneg fun s _ ↦ div_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s]) _)))
    have ht4 : 0 ≤ (if t = 0 then 0 else dgdY3 a L R₀ β w p η t) := by
      split_ifs
      · exact le_rfl
      · rw [dgdY3_def]
        have hsb : 0 < 1 - Real.sqrt β :=
          sub_pos.mpr (Real.sqrt_lt' zero_lt_one |>.mpr (by linarith))
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ha.le hL.le) hR₀)
          (mul_nonneg h1β.le (Real.rpow_nonneg hw_pos.le _)))
          (add_nonneg (div_nonneg (Real.exp_nonneg _) hsb.le)
            (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hsb.le))
    linarith
  · have : NeZero d := ⟨hd⟩
    have hα_anti : Antitone (dgdPowerStepsize a w p) :=
      dgdPowerStepsize_antitone ha.le hw_pos hp0.le
    have hα_nonneg : ∀ s, 0 ≤ dgdPowerStepsize a w p s :=
      fun s ↦ (dgdPowerStepsize_pos ha hw_pos s).le
    have hR : 0 ≤ R := dgdUniformBoundR_nonneg m L μ β (dgdGradBound f (dgdOpt f))
      (dgdPowerStepsize a w p 0) ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖ (norm_nonneg _)
    have hunif : ∀ s,
        ‖dgdAvgVec (dgdIter W f (dgdPowerStepsize a w p) X₀ s) - dgdOptVec f‖ ≤ R ∧
        ‖dgdIter W f (dgdPowerStepsize a w p) X₀ s -
          dgdAvgVec (dgdIter W f (dgdPowerStepsize a w p) X₀ s)‖ ≤ R := fun s ↦ by
      have hb := dgdIter_uniform_bound hf hμ hsc hG hW hα_anti hα_nonneg hα0 X₀ s
      dsimp only at hb
      exact ⟨hb.1, hb.2.1.trans (mul_le_of_le_one_left hR
        ((div_le_one hL).mpr (dgdEta_lt_right hμ hL).le))⟩
    have hμL : μ ≤ L := le_dgdMaxLip_of_strongConvexOn hf hsc
    have hsum : 0 < μ + L := add_pos hμ hL
    have h1 : dgdPowerStepsize a w p 0 ≤ η * (1 - β) / (L * (η + L)) := hα0.le
    have h2 : η * (1 - β) / (L * (η + L)) ≤ η / (L * L) :=
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hη.le (by linarith))
        (mul_pos hL (add_pos hη hL)).le).trans
        (div_le_div_of_nonneg_left hη.le (mul_pos hL hL)
          (mul_le_mul_of_nonneg_left (by linarith) hL.le))
    have h3 : η / (L * L) = μ / (L * (μ + L)) := by
      dsimp only [η]; rw [dgdEta_def]; field_simp [hL.ne', hsum.ne']
    have h4 : μ / (L * (μ + L)) ≤ 2 / (μ + L) := by
      rw [div_le_div_iff₀ (mul_pos hL hsum) hsum]; nlinarith [hμL, hL.le]
    exact dgd_avg_error_bound_lt_one_of_uniform_bound hf hμ hsc hG hW hp0 hp1 ha hw
      (h1.trans (h2.trans (h3 ▸ h4))) hR X₀ hunif ht

private lemma exp_neg_linear_div_rpow_superpoly {c w p : ℝ} (hc : 0 < c) (hw : 1 ≤ w)
    (hp0 : 0 < p) (hp1 : p < 1) (N : ℝ) :
    ∃ K > 0, ∀ t : ℕ, 1 ≤ t →
      Real.exp (-c * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p)) ≤ K * (t : ℝ) ^ (-N) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hrate : 0 < c / (2 * (w + 1) ^ p) :=
    div_pos hc (mul_pos zero_lt_two (Real.rpow_pos_of_pos (by linarith) p))
  have hlo := TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hrate h1p (-N)
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.exp (-(c / (2 * (w + 1) ^ p)) * x ^ (1 - p)) ≤ x ^ (-N) := by
    filter_upwards [hlo.def zero_lt_one, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
    exact hx
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  set T₀ : ℕ := max 2 ⌈X₀⌉₊
  have hfin : (Finset.Icc 1 T₀).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  set B := (Finset.Icc 1 T₀).sup' hfin fun t ↦
    Real.exp (-c * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p)) * (t : ℝ) ^ N
  refine ⟨max 1 B, by positivity, fun t ht1 ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases ht_le : t ≤ T₀
  · have hmem : t ∈ Finset.Icc 1 T₀ := Finset.mem_Icc.mpr ⟨ht1, ht_le⟩
    have hsup := Finset.le_sup' (fun s : ℕ ↦
      Real.exp (-c * (((s : ℝ) - 1) / ((s : ℝ) + w) ^ p)) * (s : ℝ) ^ N) hmem
    have hB : Real.exp (-c * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p)) * (t : ℝ) ^ N ≤ max 1 B :=
      hsup.trans (le_max_right 1 B)
    have hmul := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg ht_pos.le (-N))
    have hid : (t : ℝ) ^ N * (t : ℝ) ^ (-N) = 1 := by rw [← Real.rpow_add ht_pos]; simp
    simpa [mul_assoc, hid] using hmul
  · have ht2 : 2 ≤ t := by omega
    have hX : X₀ ≤ (t : ℝ) := (Nat.le_ceil X₀).trans (by exact_mod_cast (by omega : ⌈X₀⌉₊ ≤ t))
    have hgap : (t : ℝ) / 2 ≤ (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      linarith
    have hpow : ((t : ℝ) + w) ^ p ≤ (w + 1) ^ p * (t : ℝ) ^ p := by
      have ht1_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      exact (Real.rpow_le_rpow (by linarith) (by nlinarith) hp0.le).trans_eq
        (Real.mul_rpow (by linarith) ht_pos.le)
    have harg : c / (2 * (w + 1) ^ p) * (t : ℝ) ^ (1 - p) ≤
        c * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p) := by
      have hden : 0 < ((t : ℝ) + w) ^ p := Real.rpow_pos_of_pos (by linarith) p
      have hfrac : (t : ℝ) / (2 * (w + 1) ^ p * (t : ℝ) ^ p) ≤
          ((t : ℝ) - 1) / ((t : ℝ) + w) ^ p := by
        rw [div_le_div_iff₀ (mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos (by linarith) p))
          (Real.rpow_pos_of_pos ht_pos p)) hden]
        have h1 : (t : ℝ) * ((t : ℝ) + w) ^ p ≤ (t : ℝ) * ((w + 1) ^ p * (t : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left hpow ht_pos.le
        have h2 : (t : ℝ) * ((w + 1) ^ p * (t : ℝ) ^ p) ≤
            ((t : ℝ) - 1) * (2 * (w + 1) ^ p * (t : ℝ) ^ p) := by
          have : 0 ≤ (w + 1) ^ p * (t : ℝ) ^ p :=
            mul_nonneg (Real.rpow_nonneg (by linarith) p) (Real.rpow_nonneg ht_pos.le p)
          nlinarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hfrac hc.le
      refine (Eq.le ?_).trans hmul
      rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_one, Real.rpow_neg ht_pos.le]
      field_simp [(Real.rpow_pos_of_pos (by linarith : 0 < w + 1) p).ne',
        (Real.rpow_pos_of_pos ht_pos p).ne']
    have hexp : Real.exp (-c * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p)) ≤ (t : ℝ) ^ (-N) := by
      refine (Real.exp_le_exp.mpr (by linarith)).trans (hX₀ (t : ℝ) hX)
    exact hexp.trans (le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le _) (le_max_left 1 B))

private lemma geom_half_superpoly {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℝ) :
    ∃ K > 0, ∀ t : ℕ, 1 ≤ t → (Real.sqrt β) ^ ((t - 1) / 2) ≤ K * (t : ℝ) ^ (-N) := by
  have hsqrt_nn : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hsqrt_lt1 : Real.sqrt β < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by linarith)
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · refine ⟨max 1 ((2 : ℝ) ^ N), by positivity, fun t ht1 ↦ ?_⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases lt_or_ge t 3 with ht3 | ht3
    · have ht12 : t = 1 ∨ t = 2 := by omega
      rcases ht12 with rfl | rfl
      · simp
      · have : (2 - 1) / 2 = 0 := rfl
        rw [Real.sqrt_zero, this, pow_zero]
        have h2 : (2 : ℝ) ^ N ≤ max 1 ((2 : ℝ) ^ N) := le_max_right 1 _
        have hmul := mul_le_mul_of_nonneg_right h2
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-N))
        have hid : (2 : ℝ) ^ N * (2 : ℝ) ^ (-N) = 1 := by rw [← Real.rpow_add zero_lt_two]; simp
        simpa [hid] using hmul
    · have hne : (t - 1) / 2 ≠ 0 := by omega
      rw [Real.sqrt_zero, zero_pow hne]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le _)
  · have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    set c : ℝ := -Real.log (Real.sqrt β) / 4
    have hc : 0 < c := div_pos (neg_pos.mpr (Real.log_neg hsqrt_pos hsqrt_lt1)) (by norm_num)
    have hlo := TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hc zero_lt_one (-N)
    have hev : ∀ᶠ x : ℝ in atTop, Real.exp (-c * x ^ (1 : ℝ)) ≤ x ^ (-N) := by
      filter_upwards [hlo.def zero_lt_one, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      rw [Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
      exact hx
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
    set T₀ : ℕ := max 2 ⌈X₀⌉₊
    have hfin : (Finset.Icc 1 T₀).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    set B := (Finset.Icc 1 T₀).sup' hfin fun t ↦ (Real.sqrt β) ^ ((t - 1) / 2) * (t : ℝ) ^ N
    refine ⟨max 1 B, by positivity, fun t ht1 ↦ ?_⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases ht_le : t ≤ T₀
    · have hmem : t ∈ Finset.Icc 1 T₀ := Finset.mem_Icc.mpr ⟨ht1, ht_le⟩
      have hB : (Real.sqrt β) ^ ((t - 1) / 2) * (t : ℝ) ^ N ≤ max 1 B :=
        (Finset.le_sup' (fun s : ℕ ↦ (Real.sqrt β) ^ ((s - 1) / 2) * (s : ℝ) ^ N) hmem).trans
          (le_max_right 1 B)
      have hmul := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg ht_pos.le (-N))
      have hid : (t : ℝ) ^ N * (t : ℝ) ^ (-N) = 1 := by rw [← Real.rpow_add ht_pos]; simp
      simpa [mul_assoc, hid] using hmul
    · have ht3 : 3 ≤ t := by omega
      have hX : X₀ ≤ (t : ℝ) :=
        (Nat.le_ceil X₀).trans (by exact_mod_cast (by omega : ⌈X₀⌉₊ ≤ t))
      have hdiv : (t : ℝ) / 4 ≤ (((t - 1) / 2 : ℕ) : ℝ) := by
        have h1 : t ≤ 4 * ((t - 1) / 2) := by omega
        have h2 : (t : ℝ) ≤ 4 * (((t - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hlog_nn : 0 ≤ -Real.log (Real.sqrt β) :=
        (neg_pos.mpr (Real.log_neg hsqrt_pos hsqrt_lt1)).le
      have hexp_le : (Real.sqrt β) ^ ((t - 1) / 2) ≤ Real.exp (-c * (t : ℝ)) := by
        have hpow_eq : (Real.sqrt β) ^ ((t - 1) / 2) =
            Real.exp (Real.log (Real.sqrt β) * (((t - 1) / 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hsqrt_pos]
        rw [hpow_eq]; refine Real.exp_le_exp.mpr ?_
        dsimp only [c]; nlinarith
      exact (hexp_le.trans (by simpa only [Real.rpow_one] using hX₀ (t : ℝ) hX)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le _) (le_max_left 1 B))

/-- **Theorem 2.2 (`Unconstrained_DGD_with_general_stepsize.tex:301`, super-polynomial remainder
decay):** for `0 < p < 1`, `0 < a`, `1 ≤ w`, `0 < η`, `0 ≤ β < 1`, `0 ≤ L`, `0 ≤ R₀`, `0 ≤ Q₀`,
and `0 ≤ initErr`, the transient remainder `dgdY1 + η * dgdY2 + dgdY3` (as well as
`dgdY1 + dgdY2 + dgdY3`) decays faster than every power `t ^ (-N)` (`N : ℝ`) for `t ≥ 1`. -/
theorem dgd_avg_error_bound_lt_one_superpoly_rem {η a w p initErr Q₀ β L R₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hw : 1 ≤ w) (hη : 0 < η) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hL : 0 ≤ L) (hR₀ : 0 ≤ R₀) (hQ₀ : 0 ≤ Q₀) (hinit : 0 ≤ initErr) (N : ℝ) :
    ∃ C_N > 0, ∀ t ≥ 1,
      dgdY1 η a w p initErr t + η * dgdY2 Q₀ β η a w p t + dgdY3 a L R₀ β w p η t ≤
        C_N * (t : ℝ) ^ (-N) ∧
      dgdY1 η a w p initErr t + dgdY2 Q₀ β η a w p t + dgdY3 a L R₀ β w p η t ≤
        C_N * (t : ℝ) ^ (-N) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hsqrt_lt1 : Real.sqrt β < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by linarith)
  have h1sb : 0 < 1 - Real.sqrt β := sub_pos.mpr hsqrt_lt1
  have hw_pos : 0 < w := by linarith
  have hC₁ : 0 < η * a := mul_pos hη ha
  set Q₁ := ((w + 1) / w) ^ (2 * p)
  have hQ₁ : 0 < Q₁ := Real.rpow_pos_of_pos (div_pos (by linarith) hw_pos) (2 * p)
  set C₂ := (Q₀ * max 1 η / (1 - β)) * a ^ 2 / Q₁
  have hC₂ : 0 ≤ C₂ := div_nonneg (mul_nonneg (div_nonneg (mul_nonneg hQ₀ (by positivity)) h1β.le)
    (sq_nonneg a)) hQ₁.le
  obtain ⟨K_rem, _, hrem_decay⟩ := recurrenceRemLtOne_superpoly_decay hp0 hp1 hp0 hC₁ hC₂ hw hinit N
  obtain ⟨K_exp, _, hexp_decay⟩ := exp_neg_linear_div_rpow_superpoly (div_pos hC₁ zero_lt_two)
    hw hp0 hp1 N
  obtain ⟨K_geom, _, hgeom_decay⟩ := geom_half_superpoly hβ0 hβ1 N
  set pref := a * L * R₀ / ((1 - β) * w ^ p) / (1 - Real.sqrt β)
  have hpref : 0 ≤ pref := div_nonneg (div_nonneg (mul_nonneg (mul_nonneg ha.le hL) hR₀)
    (mul_nonneg h1β.le (Real.rpow_nonneg hw_pos.le p))) h1sb.le
  refine ⟨K_rem + pref * (K_exp + K_geom), by positivity, fun t ht1 ↦ ?_⟩
  have hsum_eq : ∑ s ∈ Finset.Icc 1 (t / 2 - 1), (1 : ℝ) / ((s : ℝ) + w) ^ (p + p) =
      ∑ s ∈ Finset.Icc 1 (t / 2 - 1), (1 : ℝ) / (w + (s : ℝ)) ^ (2 * p) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [add_comm (s : ℝ) w, show p + p = 2 * p by ring]
  have hY12_base : ∀ c : ℝ, 0 ≤ c → c ≤ max 1 η →
      dgdY1 η a w p initErr t + c * dgdY2 Q₀ β η a w p t ≤
        recurrenceRemLtOne p p (η * a) C₂ w initErr t := by
    intro c _ hcm
    rw [dgdY1_def, dgdY2_def, recurrenceRemLtOne_def, hsum_eq]
    have hfactor : ((w + 1) / w) ^ (p + p) * C₂ = Q₀ * max 1 η / (1 - β) * a ^ 2 := by
      dsimp only [C₂, Q₁]; rw [show p + p = 2 * p by ring]; field_simp [hQ₁.ne']
    have hsum_pull : ∑ s ∈ Finset.Icc 1 (t / 2 - 1), a ^ 2 / (w + (s : ℝ)) ^ (2 * p) =
        a ^ 2 * ∑ s ∈ Finset.Icc 1 (t / 2 - 1), 1 / (w + (s : ℝ)) ^ (2 * p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; ring
    have h_nonneg : 0 ≤ Q₀ / (1 - β) * Real.exp (-(η * a) / 2 * ((t : ℝ) / ((t : ℝ) + w) ^ p)) *
        (a ^ 2 * ∑ s ∈ Finset.Icc 1 (t / 2 - 1), 1 / (w + (s : ℝ)) ^ (2 * p)) :=
      mul_nonneg (mul_nonneg (div_nonneg hQ₀ h1β.le) (Real.exp_nonneg _))
        (mul_nonneg (sq_nonneg a) (Finset.sum_nonneg fun s _ ↦
          div_nonneg zero_le_one (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s]) _)))
    have hm := mul_le_mul_of_nonneg_right hcm h_nonneg
    rw [hsum_pull]
    have hrew_l : max 1 η * (Q₀ / (1 - β) *
        Real.exp (-(η * a) / 2 * ((t : ℝ) / ((t : ℝ) + w) ^ p)) *
        (a ^ 2 * ∑ s ∈ Finset.Icc 1 (t / 2 - 1), 1 / (w + (s : ℝ)) ^ (2 * p))) =
      ((w + 1) / w) ^ (p + p) * C₂ *
        Real.exp (-(η * a * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p)) *
        ∑ s ∈ Finset.Icc 1 (t / 2 - 1), 1 / (w + (s : ℝ)) ^ (2 * p) := by
      rw [hfactor, show -(η * a * (t : ℝ)) / (2 * ((t : ℝ) + w) ^ p) =
        -(η * a) / 2 * ((t : ℝ) / ((t : ℝ) + w) ^ p) by ring]
      ring
    linarith
  have hY3_bound : dgdY3 a L R₀ β w p η t ≤ pref * (K_exp + K_geom) * (t : ℝ) ^ (-N) := by
    rw [dgdY3_def]
    have hexp_t := hexp_decay t ht1
    have hgeom_t := hgeom_decay t ht1
    have hrew : a * L * R₀ / ((1 - β) * w ^ p) *
        (Real.exp (-(η * a) / 2 * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p)) / (1 - Real.sqrt β) +
          (Real.sqrt β) ^ ((t - 1) / 2) / (1 - Real.sqrt β)) =
        pref * (Real.exp (-(η * a / 2) * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p)) +
          (Real.sqrt β) ^ ((t - 1) / 2)) := by
      dsimp only [pref]
      rw [show -(η * a) / 2 * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p) =
        -(η * a / 2) * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p) by ring]
      ring
    rw [hrew]
    have hm := mul_le_mul_of_nonneg_left (add_le_add hexp_t hgeom_t) hpref
    linarith [show pref * (K_exp * (t : ℝ) ^ (-N) + K_geom * (t : ℝ) ^ (-N)) =
      pref * (K_exp + K_geom) * (t : ℝ) ^ (-N) by ring]
  have hrem_t := hrem_decay t ht1
  have hc1 : η ≤ max 1 η := le_max_right 1 η
  have hc2 : (1 : ℝ) ≤ max 1 η := le_max_left 1 η
  have hb1 := hY12_base η hη.le hc1
  have hb2 := hY12_base 1 zero_le_one hc2
  rw [one_mul] at hb2
  refine ⟨?_, ?_⟩ <;> linarith [show (K_rem + pref * (K_exp + K_geom)) * (t : ℝ) ^ (-N) =
    K_rem * (t : ℝ) ^ (-N) + pref * (K_exp + K_geom) * (t : ℝ) ^ (-N) by ring]

/-- Corrected fourth remainder term `Y₄(t)` for Theorem 2.3 (`p = 1`): replaces the inverted
prefactor `w * (w + 1) ^ (l - 1)` in line 322 by `(w + 1) ^ (l + 1) / w`, and uses the exact
index `(Real.sqrt β) ^ (t - 1)` for `t ≥ 1`. -/
noncomputable def dgdY4Corrected (a L R₀ β w l : ℝ) (t : ℕ) : ℝ :=
  a * L * R₀ / (1 - β) *
    ((w + 1) ^ (l + 1) / (w * (1 - Real.exp (l / (w + 1)) * Real.sqrt β)) *
        (1 / ((t : ℝ) + w) ^ (l + 1)) +
      (Real.sqrt β) ^ (t - 1) / ((t : ℝ) - 1 + w))

/-- Definitional formula for `dgdY4Corrected`. -/
theorem dgdY4Corrected_def (a L R₀ β w l : ℝ) (t : ℕ) :
    dgdY4Corrected a L R₀ β w l t =
      a * L * R₀ / (1 - β) *
        ((w + 1) ^ (l + 1) / (w * (1 - Real.exp (l / (w + 1)) * Real.sqrt β)) *
            (1 / ((t : ℝ) + w) ^ (l + 1)) +
          (Real.sqrt β) ^ (t - 1) / ((t : ℝ) - 1 + w)) := by
  unfold dgdY4Corrected; rfl

private lemma majorantK_bound_eq_one {C a L w R₀ β l : ℝ} {V : ℕ → ℝ} (hC : 0 < C) (ha : 0 < a)
    (hL : 0 < L) (hw : 1 ≤ w) (hβ1 : β < 1) (hR₀ : 0 ≤ R₀) (hstep : C / w < 1)
    (hl0 : 0 ≤ l) (hlC : l ≤ C - 1) (hlβ : Real.sqrt β * Real.exp (l / (w + 1)) < 1)
    (hV : ∀ s, V s ≤ R₀ / (1 - β) * (Real.sqrt β) ^ s) (t : ℕ) (ht : 1 ≤ t) :
    dgdMajorantK C a L w 1 V t ≤ dgdY4Corrected a L R₀ β w l t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hw_pos : 0 < w := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hsqrt_nn : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hsqrt_lt1 : Real.sqrt β < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by linarith)
  have hrec : ∀ s : ℕ, dgdMajorantK C a L w 1 V (s + 1) ≤
      (1 - C / ((s : ℝ) + w)) * dgdMajorantK C a L w 1 V s +
        (a * L * R₀ / (1 - β)) * (Real.sqrt β) ^ s / ((s : ℝ) + w) := fun s ↦ by
    rw [dgdMajorantK_succ]; simp only [Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left (hV s) (mul_nonneg ha.le hL.le)
    have hden : 0 ≤ (s : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hdiv := div_le_div_of_nonneg_right hmul hden
    have heq : a * L * (R₀ / (1 - β) * (Real.sqrt β) ^ s) / ((s : ℝ) + w) =
        (a * L * R₀ / (1 - β)) * (Real.sqrt β) ^ s / ((s : ℝ) + w) := by ring
    exact add_le_add le_rfl (hdiv.trans_eq heq)
  have hlem := exp_recurrence_bound_eq_one hC
    (div_nonneg (mul_nonneg (mul_nonneg ha.le hL.le) hR₀) h1β.le) hw_pos hsqrt_nn hsqrt_lt1
    hstep (dgdMajorantK_zero _ _ _ _ _ _) hrec hl0 hlC hlβ k
  rw [dgdY4Corrected_def]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  refine hlem.trans (Eq.le ?_)
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast, show (k : ℝ) + 1 - 1 + w = (k : ℝ) + w by ring,
    show (k : ℝ) + 1 + w = (k : ℝ) + 1 + w by rfl,
    mul_comm (Real.exp (l / (w + 1))) (Real.sqrt β)]
  have hden : 0 < 1 - Real.sqrt β * Real.exp (l / (w + 1)) := sub_pos.mpr hlβ
  have hkw : 0 < (k : ℝ) + w := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk1w : 0 < (k : ℝ) + 1 + w := by linarith
  field_simp [h1β.ne', hw_pos.ne', hden.ne', hkw.ne',
    (Real.rpow_pos_of_pos hk1w (l + 1)).ne']

/-- **Remark 2.4 (`Unconstrained_DGD_with_general_stepsize.tex:328`, `p = 1`, prior uniform
boundedness):** under standing assumptions and a prior uniform trajectory bound `R ≥ 0` on both
`‖dgdAvgVec X(t) - dgdOptVec f‖` and `‖X(t) - dgdAvgVec X(t)‖` with `a / w ≤ 2 / (μ + L)`,
`a > 2 / η`, `0 ≤ l ≤ η * a - 1`, and `exp (l / (w + 1)) * √β < 1`, the consensus-averaged
optimality error satisfies Eq. (2.9) (with `dgdY4Corrected`). -/
theorem dgd_avg_error_bound_eq_one_of_uniform_bound {m d : ℕ} [NeZero m]
    {L_loc : Fin m → ℝ} {μ a w R l : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hf : IsSmoothCostFamily L_loc f) (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) (hG : G.Connected)
    (hW : IsMixingMatrix G W) (ha : 0 < a) (hw : 1 ≤ w)
    (hα0 : dgdPowerStepsize a w 1 0 ≤ 2 / (μ + dgdMaxLip L_loc))
    (ha_large : 2 / dgdEta μ (dgdMaxLip L_loc) < a) (hR : 0 ≤ R)
    (hl0 : 0 ≤ l) (hlC : l ≤ dgdEta μ (dgdMaxLip L_loc) * a - 1)
    (hlβ : Real.exp (l / (w + 1)) * Real.sqrt (mixingSpectralNorm W) < 1)
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (hunif : ∀ t,
      ‖dgdAvgVec (dgdIter W f (dgdPowerStepsize a w 1) X₀ t) - dgdOptVec f‖ ≤ R ∧
      ‖dgdIter W f (dgdPowerStepsize a w 1) X₀ t -
        dgdAvgVec (dgdIter W f (dgdPowerStepsize a w 1) X₀ t)‖ ≤ R) (t : ℕ) :
    let L := dgdMaxLip L_loc
    let β := mixingSpectralNorm W
    let η := dgdEta μ L
    let stepD := dgdStepD L R m (dgdGradBound f (dgdOpt f))
    let R₀ := dgdR0 ‖X₀ - dgdAvgVec X₀‖ stepD (dgdPowerStepsize a w 1 0) β
    let Q₀ := dgdQ0 w 1 L stepD η
    ‖dgdAvgVec (dgdIter W f (dgdPowerStepsize a w 1) X₀ t) - dgdOptVec f‖ ≤
      (w / ((t : ℝ) + w)) ^ (η * a) * ‖dgdAvgVec X₀ - dgdOptVec f‖ +
        2 * Real.sqrt (Real.exp 1) * Q₀ / (1 - β) * (a / ((t : ℝ) + w + 1)) +
        (if t = 0 then 0 else dgdY4Corrected a L R₀ β w l t) := by
  dsimp only
  set L : ℝ := dgdMaxLip L_loc
  set β : ℝ := mixingSpectralNorm W
  set η : ℝ := dgdEta μ L
  set stepD : ℝ := dgdStepD L R m (dgdGradBound f (dgdOpt f))
  set α : ℕ → ℝ := dgdPowerStepsize a w 1
  set R₀ : ℝ := dgdR0 ‖X₀ - dgdAvgVec X₀‖ stepD (α 0) β
  set Q₀ : ℝ := dgdQ0 w 1 L stepD η
  set C : ℝ := η * a
  set C' : ℝ := L * stepD * (2 : ℝ) ^ (1 : ℝ) * a ^ 2 / (1 - β)
  obtain ⟨(hL : 0 < L), (hη : 0 < η), (hβ0 : 0 ≤ β), (hβ1 : β < 1),
    (h1β : 0 < 1 - β), (hD : 0 ≤ dgdGradBound f (dgdOpt f))⟩ := standing_params_pos hf hμ hG hW
  have hw_pos : 0 < w := by linarith
  have hstepD : 0 ≤ stepD := dgdStepD_nonneg hL.le hR m hD
  have hR₀ : 0 ≤ R₀ := dgdR0_nonneg (norm_nonneg _) hstepD (dgdPowerStepsize_pos ha hw_pos 0).le hβ1
  have hdom := norm_dgdAvgVec_sub_dgdOptVec_le_majorant_add hf hμ hsc hG hW ha hw zero_lt_one hα0
    hR X₀ hunif t
  dsimp only at hdom
  have hC_gt2 : 2 < C := by
    have := (div_lt_iff₀ hη).mp ha_large
    dsimp only [C]; linarith
  have hC_gt1 : 1 < C := by linarith
  have hC_pos : 0 < C := by linarith
  have hCw_half : C / w ≤ 1 / 2 := by
    have heq : C / w = η * α 0 := by
      dsimp only [C, α]; rw [dgdPowerStepsize_zero, Real.rpow_one]; ring
    rw [heq]; exact eta_mul_stepsize_zero_le_half hμ hL hα0
  have hCw_lt1 : C / w < 1 := by linarith
  have hC'_nn : 0 ≤ C' :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL.le hstepD) (Real.rpow_nonneg zero_le_two _))
      (sq_nonneg a)) h1β.le
  have hG_rec : ∀ s ≥ 1, dgdMajorantG C C' w 1 ‖dgdAvgVec X₀ - dgdOptVec f‖ s ≤
      (1 - C / ((s : ℝ) + w - 1)) * dgdMajorantG C C' w 1 ‖dgdAvgVec X₀ - dgdOptVec f‖ (s - 1) +
        C' / (((s : ℝ) + w - 1) ^ (1 + (1 : ℝ))) := fun s hs ↦ by
    have hs' := majorantG_rec_shift (C := C) (C' := C') (w := w) (p := 1)
      (G₀ := ‖dgdAvgVec X₀ - dgdOptVec f‖) s hs
    simpa only [Real.rpow_one, show (1 : ℝ) + 1 = 2 * 1 by ring] using hs'
  have hG_rate := recurrence_rate_eq_one (A := dgdMajorantG C C' w 1 ‖dgdAvgVec X₀ - dgdOptVec f‖)
    zero_lt_one hC_pos hC'_nn hw hCw_lt1
    (by
      rw [dgdMajorantG_zero]
      exact norm_nonneg _)
    hG_rec t
  rw [dgdMajorantG_zero] at hG_rate
  rw [recurrenceRemEqOne_of_gt hC_gt1] at hG_rate
  have hCm1_le : 1 / (C - 1) ≤ 2 / C := by
    rw [div_le_div_iff₀ (by linarith) hC_pos]; nlinarith
  have hpow_le : ((w + 1) / w) ^ C ≤ Real.sqrt (Real.exp 1) :=
    one_add_inv_rpow_le_sqrt_exp hw_pos hC_pos.le hCw_half
  have hQ₁_eq : ((w + 1) / w) ^ (1 + (1 : ℝ)) = dgdQ1 w 1 := by
    rw [dgdQ1_def]; congr 1; ring
  have hC'_eq : C' = Q₀ * η * a ^ 2 / ((1 - β) * dgdQ1 w 1) := by
    dsimp only [C', Q₀]; rw [dgdQ0_def]; field_simp [hη.ne', h1β.ne', (dgdQ1_pos hw_pos 1).ne']
  have hsec_le : 1 / (C - 1) * ((w + 1) / w) ^ C *
      (((w + 1) / w) ^ (1 + (1 : ℝ)) * C' / ((t : ℝ) + w + 1) ^ (1 : ℝ)) ≤
      2 * Real.sqrt (Real.exp 1) * Q₀ / (1 - β) * (a / ((t : ℝ) + w + 1)) := by
    rw [Real.rpow_one, hQ₁_eq, hC'_eq]
    have htw1 : 0 < (t : ℝ) + w + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hcoeff_nn :
        0 ≤ dgdQ1 w 1 * (Q₀ * η * a ^ 2 / ((1 - β) * dgdQ1 w 1)) / ((t : ℝ) + w + 1) := by
      dsimp only [Q₀]; rw [dgdQ0_def]
      exact div_nonneg (mul_nonneg (dgdQ1_pos hw_pos 1).le
        (div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (dgdQ1_pos hw_pos 1).le hL.le) hstepD) (Real.rpow_nonneg zero_le_two _))
          hη.le) hη.le) (sq_nonneg a)) (mul_nonneg h1β.le (dgdQ1_pos hw_pos 1).le))) htw1.le
    have hm' := mul_le_mul hCm1_le hpow_le (Real.rpow_nonneg (div_nonneg (by linarith) hw_pos.le) _)
      (div_nonneg zero_le_two hC_pos.le)
    have hm2 := mul_le_mul_of_nonneg_right hm' hcoeff_nn
    refine hm2.trans (Eq.le ?_)
    dsimp only [C]; field_simp [hη.ne', ha.ne', h1β.ne', (dgdQ1_pos hw_pos 1).ne', htw1.ne']
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [↓reduceIte, dgdMajorantK_zero, add_zero] at hdom hG_rate ⊢
    dsimp only [C, C', stepD, L, β, α] at hG_rate hsec_le ⊢
    rw [Real.rpow_one] at hG_rate
    linarith
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    simp only [ht0, ↓reduceIte]
    have hK_le := majorantK_bound_eq_one hC_pos ha hL hw hβ1 hR₀ hCw_lt1 hl0 hlC
      (by rwa [mul_comm])
      (fun s ↦ dgdV_le_sqrt_pow_mul_R0 hβ0 hβ1 (norm_nonneg _)
        (mul_nonneg hstepD (dgdPowerStepsize_pos ha hw_pos 0).le) s) t ht1
    dsimp only [C, C', stepD, L, β, α] at hG_rate hsec_le hK_le ⊢
    rw [Real.rpow_one] at hG_rate
    linarith

/-- **Theorem 2.3 (`Unconstrained_DGD_with_general_stepsize.tex:309`, Eqs. (2.8) and (2.9),
`p = 1`):** under standing assumptions with `p = 1`, `a > 0`, `w ≥ 1`,
`a / w < η * (1 - β) / (L * (η + L))`, `a > 2 / η`, `0 ≤ l ≤ η * a - 1`, and
`exp (l / (w + 1)) * √β < 1`, the consensus-averaged optimality error converges at rate `O(t⁻¹)`
bounded by Eq. (2.9) (with `dgdY4Corrected`). -/
theorem dgd_avg_error_bound_eq_one {m d : ℕ} [NeZero m]
    {L_loc : Fin m → ℝ} {μ a w l : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hf : IsSmoothCostFamily L_loc f) (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) (hG : G.Connected)
    (hW : IsMixingMatrix G W) (ha : 0 < a) (hw : 1 ≤ w)
    (hα0 : dgdPowerStepsize a w 1 0 < dgdEta μ (dgdMaxLip L_loc) * (1 - mixingSpectralNorm W) /
      (dgdMaxLip L_loc * (dgdEta μ (dgdMaxLip L_loc) + dgdMaxLip L_loc)))
    (ha_large : 2 / dgdEta μ (dgdMaxLip L_loc) < a)
    (hl0 : 0 ≤ l) (hlC : l ≤ dgdEta μ (dgdMaxLip L_loc) * a - 1)
    (hlβ : Real.exp (l / (w + 1)) * Real.sqrt (mixingSpectralNorm W) < 1)
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let L := dgdMaxLip L_loc
    let β := mixingSpectralNorm W
    let η := dgdEta μ L
    let R := dgdUniformBoundR m L μ β (dgdGradBound f (dgdOpt f)) (dgdPowerStepsize a w 1 0)
      ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖
    let stepD := dgdStepD L R m (dgdGradBound f (dgdOpt f))
    let R₀ := dgdR0 ‖X₀ - dgdAvgVec X₀‖ stepD (dgdPowerStepsize a w 1 0) β
    let Q₀ := dgdQ0 w 1 L stepD η
    ‖dgdAvgVec (dgdIter W f (dgdPowerStepsize a w 1) X₀ t) - dgdOptVec f‖ ≤
      (w / ((t : ℝ) + w)) ^ (η * a) * ‖dgdAvgVec X₀ - dgdOptVec f‖ +
        2 * Real.sqrt (Real.exp 1) * Q₀ / (1 - β) * (a / ((t : ℝ) + w + 1)) +
        (if t = 0 then 0 else dgdY4Corrected a L R₀ β w l t) := by
  dsimp only
  set L : ℝ := dgdMaxLip L_loc
  set β : ℝ := mixingSpectralNorm W
  set η : ℝ := dgdEta μ L
  set R : ℝ := dgdUniformBoundR m L μ β (dgdGradBound f (dgdOpt f)) (dgdPowerStepsize a w 1 0)
    ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖
  set stepD : ℝ := dgdStepD L R m (dgdGradBound f (dgdOpt f))
  set R₀ : ℝ := dgdR0 ‖X₀ - dgdAvgVec X₀‖ stepD (dgdPowerStepsize a w 1 0) β
  set Q₀ : ℝ := dgdQ0 w 1 L stepD η
  obtain ⟨(hL : 0 < L), (hη : 0 < η), _, (hβ1 : β < 1),
    (h1β : 0 < 1 - β), (hD : 0 ≤ dgdGradBound f (dgdOpt f))⟩ := standing_params_pos hf hμ hG hW
  have hw_pos : 0 < w := by linarith
  have hstepD : 0 ≤ stepD := dgdStepD_nonneg hL.le
    (dgdUniformBoundR_nonneg m L μ β _ (dgdPowerStepsize a w 1 0) _ _ (norm_nonneg _)) m hD
  have hR₀ : 0 ≤ R₀ := dgdR0_nonneg (norm_nonneg _) hstepD (dgdPowerStepsize_pos ha hw_pos 0).le hβ1
  have hQ₀ : 0 ≤ Q₀ := by
    dsimp only [Q₀]; rw [dgdQ0_def]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (dgdQ1_pos hw_pos 1).le hL.le) hstepD) (Real.rpow_nonneg zero_le_two _)) hη.le
  rcases eq_or_ne d 0 with rfl | hd
  · have : Subsingleton (PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 0)) := inferInstance
    rw [Subsingleton.elim (dgdAvgVec (dgdIter W f (dgdPowerStepsize a w 1) X₀ t)) (dgdOptVec f),
      sub_self, norm_zero]
    have ht1 : 0 ≤ (w / ((t : ℝ) + w)) ^ (η * a) * ‖dgdAvgVec X₀ - dgdOptVec f‖ :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hw_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) t]))
        _) (norm_nonneg _)
    have ht2 : 0 ≤ 2 * Real.sqrt (Real.exp 1) * Q₀ / (1 - β) * (a / ((t : ℝ) + w + 1)) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hQ₀) h1β.le)
        (div_nonneg ha.le (by linarith [Nat.cast_nonneg (α := ℝ) t]))
    have ht3 : 0 ≤ (if t = 0 then 0 else dgdY4Corrected a L R₀ β w l t) := by
      split_ifs with ht0
      · exact le_rfl
      · rw [dgdY4Corrected_def]
        have ht1' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht0
        have hden1 : 0 < w * (1 - Real.exp (l / (w + 1)) * Real.sqrt β) :=
          mul_pos hw_pos (sub_pos.mpr hlβ)
        have hden2 : 0 < (t : ℝ) - 1 + w := by linarith
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ha.le hL.le) hR₀) h1β.le)
          (add_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _) hden1.le)
            (div_nonneg zero_le_one (Real.rpow_nonneg (by linarith) _)))
            (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hden2.le))
    linarith
  · have : NeZero d := ⟨hd⟩
    have hα_anti : Antitone (dgdPowerStepsize a w 1) :=
      dgdPowerStepsize_antitone ha.le hw_pos zero_le_one
    have hα_nonneg : ∀ s, 0 ≤ dgdPowerStepsize a w 1 s :=
      fun s ↦ (dgdPowerStepsize_pos ha hw_pos s).le
    have hR : 0 ≤ R := dgdUniformBoundR_nonneg m L μ β (dgdGradBound f (dgdOpt f))
      (dgdPowerStepsize a w 1 0) ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖ (norm_nonneg _)
    have hunif : ∀ s,
        ‖dgdAvgVec (dgdIter W f (dgdPowerStepsize a w 1) X₀ s) - dgdOptVec f‖ ≤ R ∧
        ‖dgdIter W f (dgdPowerStepsize a w 1) X₀ s -
          dgdAvgVec (dgdIter W f (dgdPowerStepsize a w 1) X₀ s)‖ ≤ R := fun s ↦ by
      have hb := dgdIter_uniform_bound hf hμ hsc hG hW hα_anti hα_nonneg hα0 X₀ s
      dsimp only at hb
      exact ⟨hb.1, hb.2.1.trans (mul_le_of_le_one_left hR
        ((div_le_one hL).mpr (dgdEta_lt_right hμ hL).le))⟩
    have hμL : μ ≤ L := le_dgdMaxLip_of_strongConvexOn hf hsc
    have hsum : 0 < μ + L := add_pos hμ hL
    have h1 : dgdPowerStepsize a w 1 0 ≤ η * (1 - β) / (L * (η + L)) := hα0.le
    have h2 : η * (1 - β) / (L * (η + L)) ≤ η / (L * L) :=
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hη.le (by linarith))
        (mul_pos hL (add_pos hη hL)).le).trans
        (div_le_div_of_nonneg_left hη.le (mul_pos hL hL)
          (mul_le_mul_of_nonneg_left (by linarith) hL.le))
    have h3 : η / (L * L) = μ / (L * (μ + L)) := by
      dsimp only [η]; rw [dgdEta_def]; field_simp [hL.ne', hsum.ne']
    have h4 : μ / (L * (μ + L)) ≤ 2 / (μ + L) := by
      rw [div_le_div_iff₀ (mul_pos hL hsum) hsum]; nlinarith [hμL, hL.le]
    exact dgd_avg_error_bound_eq_one_of_uniform_bound hf hμ hsc hG hW ha hw
      (h1.trans (h2.trans (h3 ▸ h4))) ha_large hR hl0 hlC hlβ X₀ hunif t

end MainTheorems

/-! ### 3. Pythagorean Total-Error Convergence and Non-Vacuity Verification -/

section TotalErrorAndNonVacuity

/-- **Pythagorean total-error convergence bound (`0 < p < 1`):** combines `consensus_error_bound`
(Theorem 2.1) and `dgd_avg_error_bound_lt_one` (Theorem 2.2) via the Pythagorean identity
`norm_sub_dgdReplicate_sq` to bound `‖dgdIter W f α X₀ t - dgdOptVec f‖ ^ 2`. -/
theorem dgd_total_error_sq_bound_lt_one {m d : ℕ} [NeZero m]
    {L_loc : Fin m → ℝ} {μ a w p : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hf : IsSmoothCostFamily L_loc f) (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) (hG : G.Connected)
    (hW : IsMixingMatrix G W) (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hw : 1 ≤ w)
    (hα0 : dgdPowerStepsize a w p 0 < dgdEta μ (dgdMaxLip L_loc) * (1 - mixingSpectralNorm W) /
      (dgdMaxLip L_loc * (dgdEta μ (dgdMaxLip L_loc) + dgdMaxLip L_loc)))
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < ((t / 2 : ℕ) : ℝ) + w - 1) :
    let L := dgdMaxLip L_loc
    let β := mixingSpectralNorm W
    let η := dgdEta μ L
    let R := dgdUniformBoundR m L μ β (dgdGradBound f (dgdOpt f)) (dgdPowerStepsize a w p 0)
      ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖
    let stepD := dgdStepD L R m (dgdGradBound f (dgdOpt f))
    let R₀ := dgdR0 ‖X₀ - dgdAvgVec X₀‖ stepD (dgdPowerStepsize a w p 0) β
    let Q₀ := dgdQ0 w p L stepD η
    let consB := stepD / (1 - β) * dgdPowerStepsize a w p (t / 2) +
      β ^ t * ‖X₀ - dgdAvgVec X₀‖ +
      Real.rpow β ((t : ℝ) / 2) * stepD / (1 - β) * dgdPowerStepsize a w p 0
    let avgB := Q₀ * Real.sqrt (Real.exp 1) * a / (1 - β) * (((t / 2 : ℕ) : ℝ) + w - 1) ^ (-p) +
      dgdY1 η a w p ‖dgdAvgVec X₀ - dgdOptVec f‖ t + η * dgdY2 Q₀ β η a w p t +
      (if t = 0 then 0 else dgdY3 a L R₀ β w p η t)
    ‖dgdIter W f (dgdPowerStepsize a w p) X₀ t - dgdOptVec f‖ ^ 2 ≤ consB ^ 2 + avgB ^ 2 := by
  dsimp only
  have hw_pos : 0 < w := by linarith
  have hcons := consensus_error_bound hf hμ hsc hG hW
    (dgdPowerStepsize_antitone ha.le hw_pos hp0.le)
    (fun s ↦ (dgdPowerStepsize_pos ha hw_pos s).le) hα0 X₀ t
  have havg := dgd_avg_error_bound_lt_one hf hμ hsc hG hW hp0 hp1 ha hw hα0 X₀ ht
  dsimp only at hcons havg
  rw [dgdOptVec_def, norm_sub_dgdReplicate_sq, ← dgdOptVec_def]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hcons 2)
    (pow_le_pow_left₀ (norm_nonneg _) havg 2)

/-- **Pythagorean total-error convergence bound (`p = 1`):** combines `consensus_error_bound`
(Theorem 2.1) and `dgd_avg_error_bound_eq_one` (Theorem 2.3) via `norm_sub_dgdReplicate_sq` to
bound `‖dgdIter W f α X₀ t - dgdOptVec f‖ ^ 2`. -/
theorem dgd_total_error_sq_bound_eq_one {m d : ℕ} [NeZero m]
    {L_loc : Fin m → ℝ} {μ a w l : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hf : IsSmoothCostFamily L_loc f) (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) (hG : G.Connected)
    (hW : IsMixingMatrix G W) (ha : 0 < a) (hw : 1 ≤ w)
    (hα0 : dgdPowerStepsize a w 1 0 < dgdEta μ (dgdMaxLip L_loc) * (1 - mixingSpectralNorm W) /
      (dgdMaxLip L_loc * (dgdEta μ (dgdMaxLip L_loc) + dgdMaxLip L_loc)))
    (ha_large : 2 / dgdEta μ (dgdMaxLip L_loc) < a)
    (hl0 : 0 ≤ l) (hlC : l ≤ dgdEta μ (dgdMaxLip L_loc) * a - 1)
    (hlβ : Real.exp (l / (w + 1)) * Real.sqrt (mixingSpectralNorm W) < 1)
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let L := dgdMaxLip L_loc
    let β := mixingSpectralNorm W
    let η := dgdEta μ L
    let R := dgdUniformBoundR m L μ β (dgdGradBound f (dgdOpt f)) (dgdPowerStepsize a w 1 0)
      ‖X₀ - dgdAvgVec X₀‖ ‖dgdAvgVec X₀ - dgdOptVec f‖
    let stepD := dgdStepD L R m (dgdGradBound f (dgdOpt f))
    let R₀ := dgdR0 ‖X₀ - dgdAvgVec X₀‖ stepD (dgdPowerStepsize a w 1 0) β
    let Q₀ := dgdQ0 w 1 L stepD η
    let consB := stepD / (1 - β) * dgdPowerStepsize a w 1 (t / 2) +
      β ^ t * ‖X₀ - dgdAvgVec X₀‖ +
      Real.rpow β ((t : ℝ) / 2) * stepD / (1 - β) * dgdPowerStepsize a w 1 0
    let avgB := (w / ((t : ℝ) + w)) ^ (η * a) * ‖dgdAvgVec X₀ - dgdOptVec f‖ +
      2 * Real.sqrt (Real.exp 1) * Q₀ / (1 - β) * (a / ((t : ℝ) + w + 1)) +
      (if t = 0 then 0 else dgdY4Corrected a L R₀ β w l t)
    ‖dgdIter W f (dgdPowerStepsize a w 1) X₀ t - dgdOptVec f‖ ^ 2 ≤ consB ^ 2 + avgB ^ 2 := by
  dsimp only
  have hw_pos : 0 < w := by linarith
  have hcons := consensus_error_bound hf hμ hsc hG hW
    (dgdPowerStepsize_antitone ha.le hw_pos zero_le_one)
    (fun s ↦ (dgdPowerStepsize_pos ha hw_pos s).le) hα0 X₀ t
  have havg := dgd_avg_error_bound_eq_one hf hμ hsc hG hW ha hw hα0 ha_large hl0 hlC hlβ X₀ t
  dsimp only at hcons havg
  rw [dgdOptVec_def, norm_sub_dgdReplicate_sq, ← dgdOptVec_def]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hcons 2)
    (pow_le_pow_left₀ (norm_nonneg _) havg 2)

/-- **Joint intended-domain non-vacuity verification:** the 3-agent non-convex benchmark system
(`dgdBenchCost`, `dgdBenchLip`, `dgdBenchMatrix` on `⊤ : SimpleGraph (Fin 3)` in `ℝ²`) jointly
inhabits every hypothesis of Theorems 2.1, 2.2, and 2.3 for explicit stepsize parameters `a, w`
yielding both `0 < p < 1` and `p = 1` (`a > 2 / η`) convergence bounds. -/
theorem dgdBench_convergence_nonvacuous :
    let L := dgdMaxLip dgdBenchLip
    let β := mixingSpectralNorm dgdBenchMatrix
    let η := dgdEta 1 L
    ∃ (a w : ℝ), 0 < a ∧ 1 ≤ w ∧
      dgdPowerStepsize a w (1 / 2) 0 < η * (1 - β) / (L * (η + L)) ∧
      ∃ (a₁ w₁ l : ℝ), 0 < a₁ ∧ 1 ≤ w₁ ∧
        dgdPowerStepsize a₁ w₁ 1 0 < η * (1 - β) / (L * (η + L)) ∧
        2 / η < a₁ ∧ 0 ≤ l ∧ l ≤ η * a₁ - 1 ∧
        Real.exp (l / (w₁ + 1)) * Real.sqrt β < 1 := by
  dsimp only
  set L : ℝ := dgdMaxLip dgdBenchLip
  set β : ℝ := mixingSpectralNorm dgdBenchMatrix
  set η : ℝ := dgdEta 1 L
  have hL : 0 < L := isSmoothCostFamily_dgdBenchCost.dgdMaxLip_pos
  have hη : 0 < η := dgdEta_pos zero_lt_one hL
  have hβ0 : 0 ≤ β := mixingSpectralNorm_nonneg dgdBenchMatrix
  have hβ1 : β < 1 := mixingSpectralNorm_dgdBenchMatrix_lt_one
  have hbound_pos : 0 < η * (1 - β) / (L * (η + L)) :=
    div_pos (mul_pos hη (sub_pos.mpr hβ1)) (mul_pos hL (add_pos hη hL))
  set B := η * (1 - β) / (L * (η + L))
  set a := B / 2
  set a₁ := 3 / η
  set w₁ := max 1 (a₁ / (B / 2))
  refine ⟨a, 1, div_pos hbound_pos zero_lt_two, le_rfl, ?_, a₁, w₁, 0,
    div_pos (by norm_num) hη, le_max_left _ _, ?_, ?_, le_rfl, ?_, ?_⟩
  · rw [dgdPowerStepsize_zero, Real.one_rpow, div_one]; dsimp only [a]; linarith
  · have ha₁ : 0 < a₁ := div_pos (by norm_num) hη
    have hle : a₁ / (B / 2) ≤ w₁ := le_max_right _ _
    have hw₁ : 0 < w₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [dgdPowerStepsize_zero, Real.rpow_one]
    have hdiv : a₁ / w₁ ≤ B / 2 := (div_le_iff₀ hw₁).mpr (by
      have := (div_le_iff₀ (half_pos hbound_pos)).mp hle; linarith)
    linarith
  · exact div_lt_div_of_pos_right (by norm_num) hη
  · dsimp only [a₁]; rw [mul_div_cancel₀ _ hη.ne']; norm_num
  · rw [zero_div, Real.exp_zero, one_mul]
    exact Real.sqrt_lt' zero_lt_one |>.mpr (by linarith)

end TotalErrorAndNonVacuity

end Papers.arxiv_2203_09079
