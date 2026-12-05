/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10748.Defs
public import Papers.arxiv_2204_10748.DiscreteJacobi
public import Papers.arxiv_2204_10748.DiscreteDirichlet
public import Papers.arxiv_2204_10748.DiscreteSpectrum
public import Papers.arxiv_2204_10748.EigenvectorDecay
public import Papers.arxiv_2204_10748.BranchingOperator
public import Papers.arxiv_2204_10748.BranchingLimit
public import Papers.arxiv_2204_10748.HarmonicOperator
public import Papers.arxiv_2204_10748.HarmonicDiscretization
public import Papers.arxiv_2204_10748.HarmonicLimit
public import Papers.arxiv_2204_10748.QuasiEigenmodes
public import Papers.arxiv_2204_10748.CompactnessBounds
public import Papers.arxiv_2204_10748.QuasiModes

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Eigenvector Convergence and Two-Zone Splitting

Formalizes the eigenvector convergence lemmas and two-zone splitting decomposition from Section 4
of Chazottes–Collet–Méléard (`arXiv:2204.10748v1`) under standard Lean axioms:

* Truncation operators `truncLe`, `truncLt`, and `truncGe` on `l2Seq`, together with three-zone
  $\ell^2$-norm and inner-product splittings.
* **Lemma `\label{convergenceS2}`** (`BirthDeathRates.convergenceS2`,
  `BirthDeathRates.convergenceS2_of_truncLt_pos`): left-zone eigenvector convergence to
  $\mathcal{M}_0$ and $\rho_* \in S_2$.
* **Lemma `\label{convergenceS1}`** (`BirthDeathRates.convergenceS1`): right-zone eigenvector
  convergence to $\mathcal{H}$ and $\rho_* \in S_1$.
* **Proposition `\label{decoupe}`** (`BirthDeathRates.decoupe`, `BirthDeathRates.decoupe_phiVec`)
  and the inclusion $G \subseteq S_1 \cup S_2$ (`BirthDeathRates.mem_union_of_tendsto_rhoSeq`,
  `BirthDeathRates.accSpectrumSet_subset_union`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real ContDiff

namespace Papers.arxiv_2204_10748

/-! ### 0. Truncation Operators on `l2Seq` -/

section Truncation

private lemma memℓp_two_iff_summable_norm_sqE {f : ℕ+ → ℂ} :
    Memℓp f 2 ↔ Summable (fun n : ℕ+ ↦ ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma summable_norm_sq_l2SeqE (u : l2Seq) : Summable (fun n : ℕ+ ↦ ‖u n‖ ^ 2) :=
  memℓp_two_iff_summable_norm_sqE.mp (lp.memℓp u)

private lemma norm_sq_l2Seq_eq_tsum (u : l2Seq) : ‖u‖ ^ 2 = ∑' n : ℕ+, ‖u n‖ ^ 2 := by
  have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u).tsum_eq
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h.symm

private lemma inner_l2Seq_eq_tsum (u v : l2Seq) :
    ⟪u, v⟫_ℂ = ∑' n : ℕ+, starRingEnd ℂ (u n) * v n := by
  rw [lp.inner_eq_tsum]; exact tsum_congr fun n ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma summable_mask_norm_sq (P : ℕ+ → Prop) [DecidablePred P] (u : l2Seq) :
    Summable (fun n : ℕ+ ↦ if P n then ‖u n‖ ^ 2 else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> simp) (summable_norm_sq_l2SeqE u)

private lemma summable_mask_star_mul (P : ℕ+ → Prop) [DecidablePred P] (u v : l2Seq) :
    Summable (fun n : ℕ+ ↦ if P n then starRingEnd ℂ (u n) * v n else 0) := by
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((summable_norm_sq_l2SeqE u).add (summable_norm_sq_l2SeqE v)).mul_left (1 / 2 : ℝ))
  split_ifs
  · rw [norm_mul, RingHomIsometric.norm_map]; nlinarith [sq_nonneg (‖u n‖ - ‖v n‖)]
  · rw [norm_zero]; positivity

private lemma pnat_sub_one_coe {n : ℕ+} (h : 1 < n) : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by
  rw [PNat.sub_coe, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]; rfl

private lemma norm_le_of_sq_eq_mask {v u : l2Seq} {P : ℕ+ → Prop} [DecidablePred P]
    (hsq : ‖v‖ ^ 2 = ∑' n : ℕ+, if P n then ‖u n‖ ^ 2 else 0) : ‖v‖ ≤ ‖u‖ := by
  have hle : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [hsq, norm_sq_l2Seq_eq_tsum]
    exact (summable_mask_norm_sq P u).tsum_le_tsum (fun _ ↦ by split_ifs <;> simp)
      (summable_norm_sq_l2SeqE u)
  nlinarith [norm_nonneg v, norm_nonneg u]

/-- Left closed truncation of an $\ell^2$ sequence to $\{n \in \mathbb{Z}_{>0} : n \le N\}$. -/
def truncLe (N : ℕ) (u : l2Seq) : l2Seq :=
  ⟨fun n ↦ if (n : ℕ) ≤ N then u n else 0, memℓp_two_iff_summable_norm_sqE.mpr <|
    (summable_mask_norm_sq (fun n ↦ (n : ℕ) ≤ N) u).congr fun _ ↦ by split_ifs <;> simp⟩

/-- Left strict truncation of an $\ell^2$ sequence to $\{n \in \mathbb{Z}_{>0} : n < N\}$. -/
def truncLt (N : ℕ) (u : l2Seq) : l2Seq :=
  ⟨fun n ↦ if (n : ℕ) < N then u n else 0, memℓp_two_iff_summable_norm_sqE.mpr <|
    (summable_mask_norm_sq (fun n ↦ (n : ℕ) < N) u).congr fun _ ↦ by split_ifs <;> simp⟩

/-- Right truncation of an $\ell^2$ sequence to $\{n \in \mathbb{Z}_{>0} : n \ge N\}$. -/
def truncGe (N : ℕ) (u : l2Seq) : l2Seq :=
  ⟨fun n ↦ if N ≤ (n : ℕ) then u n else 0, memℓp_two_iff_summable_norm_sqE.mpr <|
    (summable_mask_norm_sq (fun n ↦ N ≤ (n : ℕ)) u).congr fun _ ↦ by split_ifs <;> simp⟩

@[simp, grind =] lemma truncLe_apply (N : ℕ) (u : l2Seq) (n : ℕ+) :
    truncLe N u n = if (n : ℕ) ≤ N then u n else 0 := by rfl
@[simp, grind =] lemma truncLt_apply (N : ℕ) (u : l2Seq) (n : ℕ+) :
    truncLt N u n = if (n : ℕ) < N then u n else 0 := by rfl
@[simp, grind =] lemma truncGe_apply (N : ℕ) (u : l2Seq) (n : ℕ+) :
    truncGe N u n = if N ≤ (n : ℕ) then u n else 0 := by rfl

lemma truncLe_norm_sq (N : ℕ) (u : l2Seq) :
    ‖truncLe N u‖ ^ 2 = ∑' n : ℕ+, if (n : ℕ) ≤ N then ‖u n‖ ^ 2 else 0 :=
  (norm_sq_l2Seq_eq_tsum _).trans (tsum_congr fun _ ↦ by rw [truncLe_apply]; split_ifs <;> simp)
lemma truncLt_norm_sq (N : ℕ) (u : l2Seq) :
    ‖truncLt N u‖ ^ 2 = ∑' n : ℕ+, if (n : ℕ) < N then ‖u n‖ ^ 2 else 0 :=
  (norm_sq_l2Seq_eq_tsum _).trans (tsum_congr fun _ ↦ by rw [truncLt_apply]; split_ifs <;> simp)
lemma truncGe_norm_sq (N : ℕ) (u : l2Seq) :
    ‖truncGe N u‖ ^ 2 = ∑' n : ℕ+, if N ≤ (n : ℕ) then ‖u n‖ ^ 2 else 0 :=
  (norm_sq_l2Seq_eq_tsum _).trans (tsum_congr fun _ ↦ by rw [truncGe_apply]; split_ifs <;> simp)

lemma truncLe_mem_c00Submodule (N : ℕ) (u : l2Seq) : truncLe N u ∈ c00Submodule := by
  rw [mem_c00Submodule_iff]
  refine ((Set.finite_Iic N).preimage PNat.coe_injective.injOn).subset fun (n : ℕ+) hn ↦ ?_
  by_contra hnot
  exact hn (by rw [truncLe_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot)

lemma truncLt_mem_c00Submodule (N : ℕ) (u : l2Seq) : truncLt N u ∈ c00Submodule := by
  rw [mem_c00Submodule_iff]
  refine ((Set.finite_Iio N).preimage PNat.coe_injective.injOn).subset fun (n : ℕ+) hn ↦ ?_
  by_contra hnot
  exact hn (by rw [truncLt_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot)

lemma norm_truncLe_le (N : ℕ) (u : l2Seq) : ‖truncLe N u‖ ≤ ‖u‖ :=
  norm_le_of_sq_eq_mask (truncLe_norm_sq N u)
lemma norm_truncLt_le (N : ℕ) (u : l2Seq) : ‖truncLt N u‖ ≤ ‖u‖ :=
  norm_le_of_sq_eq_mask (truncLt_norm_sq N u)
lemma norm_truncGe_le (N : ℕ) (u : l2Seq) : ‖truncGe N u‖ ≤ ‖u‖ :=
  norm_le_of_sq_eq_mask (truncGe_norm_sq N u)

/-- Three-zone $\ell^2$-norm-squared decomposition for $N_1 \le N_2$. -/
theorem norm_sq_eq_truncLt_add_middle_add_truncGe {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (u : l2Seq) :
    ‖u‖ ^ 2 = ‖truncLt N₁ u‖ ^ 2 +
        (∑' n : ℕ+, if N₁ ≤ (n : ℕ) ∧ (n : ℕ) < N₂ then ‖u n‖ ^ 2 else 0) +
        ‖truncGe N₂ u‖ ^ 2 := by
  have h1 := summable_mask_norm_sq (fun n : ℕ+ ↦ (n : ℕ) < N₁) u
  have h2 := summable_mask_norm_sq (fun n : ℕ+ ↦ N₁ ≤ (n : ℕ) ∧ (n : ℕ) < N₂) u
  have h3 := summable_mask_norm_sq (fun n : ℕ+ ↦ N₂ ≤ (n : ℕ)) u
  rw [norm_sq_l2Seq_eq_tsum, truncLt_norm_sq, truncGe_norm_sq, ← h1.tsum_add h2,
    ← (h1.add h2).tsum_add h3]
  exact tsum_congr fun n ↦ by split_ifs <;> first | omega | ring

/-- Three-zone $\ell^2$ inner-product decomposition for $N_1 \le N_2$. -/
theorem inner_eq_truncLt_add_middle_add_truncGe {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (u v : l2Seq) :
    ⟪u, v⟫_ℂ = ⟪truncLt N₁ u, truncLt N₁ v⟫_ℂ +
        (∑' n : ℕ+, if N₁ ≤ (n : ℕ) ∧ (n : ℕ) < N₂ then starRingEnd ℂ (u n) * v n else 0) +
        ⟪truncGe N₂ u, truncGe N₂ v⟫_ℂ := by
  have h1 := summable_mask_star_mul (fun n : ℕ+ ↦ (n : ℕ) < N₁) u v
  have h2 := summable_mask_star_mul (fun n : ℕ+ ↦ N₁ ≤ (n : ℕ) ∧ (n : ℕ) < N₂) u v
  have h3 := summable_mask_star_mul (fun n : ℕ+ ↦ N₂ ≤ (n : ℕ)) u v
  have hin1 : ⟪truncLt N₁ u, truncLt N₁ v⟫_ℂ =
      ∑' n : ℕ+, if (n : ℕ) < N₁ then starRingEnd ℂ (u n) * v n else 0 :=
    (inner_l2Seq_eq_tsum _ _).trans (tsum_congr fun _ ↦ by
      rw [truncLt_apply, truncLt_apply]; split_ifs <;> simp)
  have hin3 : ⟪truncGe N₂ u, truncGe N₂ v⟫_ℂ =
      ∑' n : ℕ+, if N₂ ≤ (n : ℕ) then starRingEnd ℂ (u n) * v n else 0 :=
    (inner_l2Seq_eq_tsum _ _).trans (tsum_congr fun _ ↦ by
      rw [truncGe_apply, truncGe_apply]; split_ifs <;> simp)
  rw [inner_l2Seq_eq_tsum, hin1, hin3, ← h1.tsum_add h2, ← (h1.add h2).tsum_add h3]
  exact tsum_congr fun n ↦ by split_ifs <;> first | omega | ring

/-- Difference between closed and strict left truncations at index `N`. -/
lemma norm_truncLe_sub_truncLt (N : ℕ) (u : l2Seq) :
    ‖truncLe N u - truncLt N u‖ ≤ if h : 0 < N then ‖u (⟨N, h⟩ : ℕ+)‖ else 0 := by
  split_ifs with hN
  · let pN : ℕ+ := ⟨N, hN⟩
    have hsq : ‖truncLe N u - truncLt N u‖ ^ 2 = ‖u pN‖ ^ 2 := by
      rw [norm_sq_l2Seq_eq_tsum]
      refine (tsum_eq_single pN fun n hn ↦ ?_).trans ?_
      · have hne : (n : ℕ) ≠ N := fun h ↦ hn (PNat.coe_injective h)
        rw [lp.coeFn_sub, Pi.sub_apply, truncLe_apply, truncLt_apply]
        split_ifs <;> first | omega | simp
      · rw [lp.coeFn_sub, Pi.sub_apply, truncLe_apply, truncLt_apply]; simp [pN]
    nlinarith [norm_nonneg (truncLe N u - truncLt N u), norm_nonneg (u pN)]
  · have hzero : truncLe N u - truncLt N u = 0 := by
      ext n
      rw [lp.coeFn_sub, Pi.sub_apply, truncLe_apply, truncLt_apply, lp.coeFn_zero, Pi.zero_apply]
      have hpos := n.pos; split_ifs <;> first | omega | simp
    rw [hzero, norm_zero]

end Truncation

namespace BirthDeathRates

variable (R : BirthDeathRates)

lemma truncLe_mem_opM0Core_domain (N : ℕ) (u : l2Seq) : truncLe N u ∈ R.opM0Core.domain :=
  (R.mem_opM0Core_domain_iff _).mpr ((mem_c00Submodule_iff _).mp (truncLe_mem_c00Submodule N u))
lemma truncLe_mem_opM0_domain (N : ℕ) (u : l2Seq) : truncLe N u ∈ R.opM0.domain :=
  R.opM0Core_le_opM0.1 (R.truncLe_mem_opM0Core_domain N u)
lemma truncLt_mem_opM0Core_domain (N : ℕ) (u : l2Seq) : truncLt N u ∈ R.opM0Core.domain :=
  (R.mem_opM0Core_domain_iff _).mpr ((mem_c00Submodule_iff _).mp (truncLt_mem_c00Submodule N u))
lemma truncLt_mem_opM0_domain (N : ℕ) (u : l2Seq) : truncLt N u ∈ R.opM0.domain :=
  R.opM0Core_le_opM0.1 (R.truncLt_mem_opM0Core_domain N u)

lemma truncGe_mem_calLK_domain_of_exp_decay (K : ℕ+) (N : ℕ) {u : l2Seq}
    (hu : ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖u n‖ ≤ C * r ^ (n : ℕ)) :
    truncGe N u ∈ (R.calLK K).domain := by
  obtain ⟨C, hC, r, hr, hbd⟩ := hu
  refine R.mem_calLK_domain_of_exp_decay K ⟨C, hC, r, hr, fun n ↦ ?_⟩
  rw [truncGe_apply]; split_ifs
  · exact hbd n
  · rw [norm_zero]; exact mul_nonneg hC.le (pow_nonneg hr.1.le _)

/-! ### Private Asymptotic and Operator Helpers -/

section Helpers

private lemma tendsto_pnat_coe_realE : Tendsto (fun K : ℕ+ ↦ (K : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨Nat.ceil (max b 1), by positivity⟩, fun _ hK ↦
    (le_max_left b 1).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hK))⟩

private lemma tendsto_strictMono_pnat_atTop {K : ℕ → ℕ+} (hK : StrictMono K) :
    Tendsto K atTop atTop := by
  have hge : ∀ p : ℕ, p + 1 ≤ (K p : ℕ) := fun p ↦ by
    induction p with
    | zero => exact (K 0).pos
    | succ q ih => have : (K q : ℕ) < (K (q + 1) : ℕ) := hK (Nat.lt_succ_self q); omega
  exact tendsto_atTop_atTop.mpr fun b ↦
    ⟨(b : ℕ), fun p hp ↦ by change (b : ℕ) ≤ (K p : ℕ); have := hge p; omega⟩

private lemma tendsto_mul_exp_neg_log_sq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun K : ℕ+ ↦ (K : ℝ) * Real.exp (-a * (Real.log (K : ℝ)) ^ 2)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun K : ℕ+ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_pnat_coe_realE
  have hprod : Tendsto (fun K : ℕ+ ↦ Real.log (K : ℝ) * (a * Real.log (K : ℝ) + (-1 : ℝ)))
      atTop atTop :=
    hlog.atTop_mul_atTop₀ ((hlog.const_mul_atTop ha).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hprod)).congr fun K ↦ ?_
  simp only [Function.comp_apply]
  rw [show -(Real.log (K : ℝ) * (a * Real.log (K : ℝ) + -1)) =
      Real.log (K : ℝ) + (-a * (Real.log (K : ℝ)) ^ 2) by ring,
    Real.exp_add, Real.exp_log (Nat.cast_pos.mpr K.pos)]

private lemma tendsto_log_pow_div_self (k : ℕ) :
    Tendsto (fun K : ℕ+ ↦ (Real.log (K : ℝ)) ^ k / (K : ℝ)) atTop (𝓝 0) :=
  ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp tendsto_pnat_coe_realE).congr
    fun _ ↦ by simp only [Function.comp_apply, one_mul, add_zero]

private lemma tendsto_log_pow_two_mul_exp_neg_log_sq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun K : ℕ+ ↦ ((Real.log (K : ℝ)) ^ 2) ^ k * Real.exp (-a * (Real.log (K : ℝ)) ^ 2))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun K : ℕ+ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_pnat_coe_realE
  have harg : Tendsto (fun K : ℕ+ ↦ a * (Real.log (K : ℝ)) ^ 2) atTop atTop :=
    (by simpa only [sq] using hlog.atTop_mul_atTop₀ hlog :
      Tendsto (fun K : ℕ+ ↦ (Real.log (K : ℝ)) ^ 2) atTop atTop).const_mul_atTop ha
  have hmain := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp harg).const_mul (a ^ k)⁻¹
  rw [mul_zero] at hmain
  refine hmain.congr fun K ↦ ?_
  simp only [Function.comp_apply]
  rw [mul_pow, show -(a * (Real.log (K : ℝ)) ^ 2) = -a * (Real.log (K : ℝ)) ^ 2 by ring]
  field_simp [pow_ne_zero k ha.ne']

private lemma exists_formalLK_sub_formalM0_bound_ec :
    ∃ M > (0 : ℝ), ∀ (K n : ℕ+) (v : ℕ+ → ℂ), ((n : ℝ) + 1) / (K : ℝ) ≤ 1 →
      ‖R.formalLK K v n - R.formalM0 v n‖ ≤
        M * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) *
          (‖v (n + 1)‖ + (if 1 < n then ‖v (n - 1)‖ else 0) + ‖v n‖) := by
  set b0 : ℝ := derivWithin R.b (Set.Ici 0) 0; set d0 : ℝ := derivWithin R.d (Set.Ici 0) 0
  have hb0 : 0 < b0 := R.derivWithin_b_zero_pos; have hd0 : 0 < d0 := R.derivWithin_d_zero_pos
  obtain ⟨Cb, hCb, hslope_b⟩ := R.exists_slope_b_sub_zero_le (M := 1) zero_le_one
  obtain ⟨Cd, hCd, hslope_d⟩ := R.exists_slope_d_sub_zero_le (M := 1) zero_le_one
  have hrate_bd : ∀ {f : ℝ → ℝ} {f0 Cf : ℝ}, (∀ x ∈ Set.Ici (0 : ℝ), f x = x * slope0 f x) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |slope0 f x - f0| ≤ Cf * x) → ∀ (K n : ℕ+), (n : ℝ) / (K : ℝ) ≤ 1 →
        |(K : ℝ) * f ((n : ℝ) / (K : ℝ)) - f0 * (n : ℝ)| ≤ Cf * ((n : ℝ) ^ 2 / (K : ℝ)) := by
    intro f f0 Cf hfeq hfs K n hnK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr K.pos
    have hx : (n : ℝ) / (K : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
    rw [show (K : ℝ) * f ((n : ℝ) / (K : ℝ)) - f0 * (n : ℝ) =
        (n : ℝ) * (slope0 f ((n : ℝ) / (K : ℝ)) - f0) by rw [hfeq _ hx]; field_simp [hKpos.ne'],
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hfs _ ⟨hx, hnK⟩) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hlam : ∀ (K n : ℕ+), (n : ℝ) / (K : ℝ) ≤ 1 →
      |R.lambdaRate K n - b0 * (n : ℝ)| ≤ Cb * ((n : ℝ) ^ 2 / (K : ℝ)) := fun K n h ↦ by
    rw [R.lambdaRate_def]; exact hrate_bd R.b_eqOn_mul_slope0 hslope_b K n h
  have hmu : ∀ (K n : ℕ+), (n : ℝ) / (K : ℝ) ≤ 1 →
      |R.muRate K n - d0 * (n : ℝ)| ≤ Cd * ((n : ℝ) ^ 2 / (K : ℝ)) := fun K n h ↦ by
    rw [R.muRate_def]; exact hrate_bd R.d_eqOn_mul_slope0 hslope_d K n h
  let C1 : ℝ := (Cb * (d0 + Cd) + b0 * Cd) / Real.sqrt (b0 * d0)
  have hC1_pos : 0 < C1 := by positivity
  have hoff : ∀ (K n : ℕ+), ((n : ℝ) + 1) / (K : ℝ) ≤ 1 →
      |Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
          Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1))| ≤
        C1 * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) := fun K n hnK ↦ by
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr K.pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hn_le : (n : ℝ) / (K : ℝ) ≤ 1 :=
      (div_le_div_of_nonneg_right (by linarith) hKpos.le).trans hnK
    have hn1_cast : ((n + 1 : ℕ+) : ℝ) = (n : ℝ) + 1 := by simp
    have hlam_n := hlam K n hn_le
    have hmu_n1 := hmu K (n + 1) (by rwa [hn1_cast]); rw [hn1_cast] at hmu_n1
    have hmu_bd : R.muRate K (n + 1) ≤ (d0 + Cd) * ((n : ℝ) + 1) := by
      have h1 := (abs_sub_le_iff.mp hmu_n1).1
      have h2 : ((n : ℝ) + 1) ^ 2 / (K : ℝ) ≤ (n : ℝ) + 1 := by
        rw [sq, mul_div_assoc]; exact mul_le_of_le_one_right (by positivity) hnK
      nlinarith
    have hdiff_sq : |Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
            Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1))| *
          Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)) ≤
        |R.lambdaRate K n * R.muRate K (n + 1) - b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)| := by
      have hprod : |Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
              Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1))| *
            (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
              Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1))) =
          |R.lambdaRate K n * R.muRate K (n + 1) - b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)| := by
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
        congr 1
        nlinarith [Real.sq_sqrt (mul_nonneg (R.lambdaRate_pos K n).le (R.muRate_pos K (n + 1)).le),
          Real.sq_sqrt (by positivity : 0 ≤ b0 * d0 * (n : ℝ) * ((n : ℝ) + 1))]
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
    have hAB : |R.lambdaRate K n * R.muRate K (n + 1) - b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)| ≤
        (Cb * (d0 + Cd) + b0 * Cd) * (n : ℝ) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) := by
      rw [show R.lambdaRate K n * R.muRate K (n + 1) - b0 * d0 * (n : ℝ) * ((n : ℝ) + 1) =
          (R.lambdaRate K n - b0 * (n : ℝ)) * R.muRate K (n + 1) +
            (b0 * (n : ℝ)) * (R.muRate K (n + 1) - d0 * ((n : ℝ) + 1)) by ring]
      have hdiv : (n : ℝ) ^ 2 / (K : ℝ) * ((n : ℝ) + 1) ≤
          (n : ℝ) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) := by
        rw [div_mul_eq_mul_div, mul_div_assoc']
        exact div_le_div_of_nonneg_right (by nlinarith) hKpos.le
      calc _ ≤ |R.lambdaRate K n - b0 * (n : ℝ)| * R.muRate K (n + 1) +
              (b0 * (n : ℝ)) * |R.muRate K (n + 1) - d0 * ((n : ℝ) + 1)| :=
            (abs_add_le _ _).trans_eq (by
              rw [abs_mul, abs_mul, abs_of_pos (R.muRate_pos K (n + 1)),
                abs_of_pos (mul_pos hb0 hn_pos)])
        _ ≤ (Cb * ((n : ℝ) ^ 2 / (K : ℝ))) * ((d0 + Cd) * ((n : ℝ) + 1)) +
              (b0 * (n : ℝ)) * (Cd * (((n : ℝ) + 1) ^ 2 / (K : ℝ))) :=
            add_le_add (mul_le_mul hlam_n hmu_bd (R.muRate_pos K (n + 1)).le (by positivity))
              (mul_le_mul_of_nonneg_left hmu_n1 (by positivity))
        _ ≤ _ := by nlinarith [mul_pos hCb (add_pos hd0 hCd)]
    have hsqrt_ge : Real.sqrt (b0 * d0) * (n : ℝ) ≤
        Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)) := by
      rw [show b0 * d0 * (n : ℝ) * ((n : ℝ) + 1) = (b0 * d0) * ((n : ℝ) * ((n : ℝ) + 1)) by ring,
        Real.sqrt_mul (mul_pos hb0 hd0).le]
      exact mul_le_mul_of_nonneg_left ((Real.sqrt_sq hn_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith))) (Real.sqrt_nonneg _)
    exact ((le_div_iff₀ (by positivity : 0 < Real.sqrt (b0 * d0) * (n : ℝ))).mpr
      ((mul_le_mul_of_nonneg_left hsqrt_ge (abs_nonneg _)).trans (hdiff_sq.trans hAB))).trans_eq
      (by dsimp only [C1]; field_simp [hn_pos.ne', (Real.sqrt_pos.mpr (mul_pos hb0 hd0)).ne'])
  refine ⟨max C1 (Cb + Cd), lt_of_lt_of_le hC1_pos (le_max_left _ _), fun K n v hnK ↦ ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr K.pos
  have hn_le : (n : ℝ) / (K : ℝ) ≤ 1 :=
    (div_le_div_of_nonneg_right (by linarith) hKpos.le).trans hnK
  rw [R.formalLK_def, R.formalM0_def]
  set a1 : ℂ := ((Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
    Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)) : ℝ) : ℂ) * v (n + 1)
  set a2 : ℂ := if 1 < n then ((Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) -
    Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) - 1)) : ℝ) : ℂ) * v (n - 1) else 0
  set a3 : ℂ := ((R.lambdaRate K n + R.muRate K n - (n : ℝ) * (b0 + d0) : ℝ) : ℂ) * v n
  rw [show ((Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * v (n + 1) +
        (if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * v (n - 1)
          else 0) - ((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * v n) -
      ((Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)) : ℂ) * v (n + 1) +
        (if 1 < n then (Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) - 1)) : ℂ) * v (n - 1)
          else 0) - (((n : ℝ) * (b0 + d0) : ℝ) : ℂ) * v n) = a1 + a2 - a3 by
    dsimp only [a1, a2, a3]; split_ifs <;> push_cast <;> ring]
  have hfac : 0 ≤ (((n : ℝ) + 1) ^ 2 / (K : ℝ)) := by positivity
  have ha1 : ‖a1‖ ≤ max C1 (Cb + Cd) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) * ‖v (n + 1)‖ := by
    dsimp only [a1]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hoff K n hnK).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hfac)) (norm_nonneg _)
  have ha2 : ‖a2‖ ≤ max C1 (Cb + Cd) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) *
      (if 1 < n then ‖v (n - 1)‖ else 0) := by
    dsimp only [a2]; split_ifs with hn1
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsub1 : ((n - 1 : ℕ+) : ℝ) = (n : ℝ) - 1 := by
        rw [pnat_sub_one_coe hn1, Nat.cast_sub (by have : 1 < (n : ℕ) := hn1; omega), Nat.cast_one]
      have hadd1 : (n - 1) + 1 = n := PNat.eq (by
        change ((n - 1 : ℕ+) : ℕ) + 1 = (n : ℕ); rw [pnat_sub_one_coe hn1]
        have : 1 < (n : ℕ) := hn1; omega)
      have hoff_prev := hoff K (n - 1) (by rw [hsub1, sub_add_cancel]; exact hn_le)
      rw [hadd1, hsub1, sub_add_cancel,
        show b0 * d0 * ((n : ℝ) - 1) * (n : ℝ) = b0 * d0 * (n : ℝ) * ((n : ℝ) - 1) by ring]
        at hoff_prev
      exact mul_le_mul_of_nonneg_right ((hoff_prev.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (n : ℕ)]) hKpos.le)
        hC1_pos.le)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfac)) (norm_nonneg _)
    · simp
  have ha3 : ‖a3‖ ≤ max C1 (Cb + Cd) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) * ‖v n‖ := by
    dsimp only [a3]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [show R.lambdaRate K n + R.muRate K n - (n : ℝ) * (b0 + d0) =
        (R.lambdaRate K n - b0 * (n : ℝ)) + (R.muRate K n - d0 * (n : ℝ)) by ring]
    exact (((abs_add_le _ _).trans (add_le_add (hlam K n hn_le) (hmu K n hn_le))).trans <| by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (n : ℕ)]) hKpos.le) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hfac)
  calc ‖a1 + a2 - a3‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

private lemma tsupport_iteratedDeriv_subset_ec (u : ℝ → ℂ) :
    ∀ j : ℕ, tsupport (iteratedDeriv j u) ⊆ tsupport u
  | 0 => by simp [iteratedDeriv_zero]
  | j + 1 => by
    rw [iteratedDeriv_succ]
    exact (tsupport_deriv_subset (f := iteratedDeriv j u)).trans
      (tsupport_iteratedDeriv_subset_ec u j)

private lemma exists_exp_decay_of_contDiff_hasCompactSupport {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hsupp : HasCompactSupport u) :
    ∃ a > (0 : ℝ), ∃ A > (0 : ℝ),
      ∀ x : ℝ, ∑ j ∈ Finset.range 4, ‖iteratedDeriv j u x‖ ≤ A * Real.exp (-a * |x|) := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let Rs : ℝ := max R₀ 1
  have hsub : tsupport u ⊆ Metric.closedBall (0 : ℝ) Rs :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hcont : Continuous (fun x : ℝ ↦ ∑ j ∈ Finset.range 4, ‖iteratedDeriv j u x‖) := by
    have hc : ∀ j ∈ Finset.range 4, Continuous (fun x : ℝ ↦ ‖iteratedDeriv j u x‖) :=
      fun j _ ↦ (hu.continuous_iteratedDeriv j (by simp)).norm
    fun_prop
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ) Rs).bddAbove_image hcont.continuousOn
  let M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right _ _
  refine ⟨1, one_pos, (M + 1) * Real.exp Rs, by positivity, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : ℝ) Rs
  · have habs : |x| ≤ Rs := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    have hval : ∑ j ∈ Finset.range 4, ‖iteratedDeriv j u x‖ ≤ M :=
      (hM₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    have hexp_ge : 1 ≤ Real.exp Rs * Real.exp (-1 * |x|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    exact ((by linarith : ∑ j ∈ Finset.range 4, ‖iteratedDeriv j u x‖ ≤ M + 1).trans
      (le_mul_of_one_le_right (by positivity) hexp_ge)).trans_eq (by ring)
  · rw [Finset.sum_eq_zero fun j _ ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (hsub (tsupport_iteratedDeriv_subset_ec u j hm)), norm_zero]]
    positivity

private lemma eq_smul_normEigenvectorM0_of_opM0_eq {m : ℕ+} {e : R.opM0.domain}
    (he : R.opM0 e = (-((m : ℝ) * R.rate2) : ℂ) • (e : l2Seq)) :
    (e : l2Seq) = ⟪R.normEigenvectorM0 m, (e : l2Seq)⟫_ℂ • R.normEigenvectorM0 m := by
  have hcoord_zero : ∀ k : ℕ+, k ≠ m → R.m0HilbertBasis.repr (e : l2Seq) k = 0 := fun k hkm ↦ by
    have h1 : ⟪R.normEigenvectorM0 k, R.opM0 e⟫_ℂ =
        (-((k : ℝ) * R.rate2) : ℂ) * ⟪R.normEigenvectorM0 k, (e : l2Seq)⟫_ℂ := by
      rw [← R.opM0_isFormalAdjoint
        ⟨R.normEigenvectorM0 k, R.normEigenvectorM0_mem_opM0_domain k⟩ e,
        R.opM0_normEigenvectorM0 k, inner_smul_left,
        show starRingEnd ℂ (-((k : ℝ) * R.rate2) : ℂ) = (-((k : ℝ) * R.rate2) : ℂ) by
          norm_cast; simp]
    have hdiff : ((-((k : ℝ) * R.rate2) : ℂ) - (-((m : ℝ) * R.rate2) : ℂ)) *
        ⟪R.normEigenvectorM0 k, (e : l2Seq)⟫_ℂ = 0 := by
      linear_combination h1.symm.trans (by rw [he, inner_smul_right])
    have hne : (-((k : ℝ) * R.rate2) : ℂ) - (-((m : ℝ) * R.rate2) : ℂ) ≠ 0 := fun hEq ↦ by
      have hre := congrArg Complex.re hEq
      simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
      exact hkm (PNat.coe_injective (Nat.cast_injective
        (mul_right_cancel₀ R.rate2_pos.ne' (by linarith))))
    rw [R.m0HilbertBasis.repr_apply_apply, R.m0HilbertBasis_apply]
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have hsum := (R.m0HilbertBasis.hasSum_repr (e : l2Seq)).tsum_eq
  rw [tsum_eq_single m (fun k hkm ↦ by rw [hcoord_zero k hkm, zero_smul]),
    R.m0HilbertBasis.repr_apply_apply, R.m0HilbertBasis_apply] at hsum
  exact hsum.symm

private lemma mem_setS1_of_opHO_eigenpair {ρStar : ℝ} {ψ : R.opHO.domain}
    (hnorm : ‖(ψ : l2Fun)‖ = 1) (heig : R.opHO ψ = (-ρStar : ℂ) • (ψ : l2Fun)) :
    ρStar ∈ R.setS1 := by
  have hex : ∃ n : ℕ, ⟪R.hoEigenfunLp n, (ψ : l2Fun)⟫_ℂ ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : R.hoHilbertBasis.repr (ψ : l2Fun) = 0 := by
      ext n; rw [R.hoHilbertBasis.repr_apply_apply, R.hoHilbertBasis_apply]; exact hall n
    have h0 : (ψ : l2Fun) = 0 := R.hoHilbertBasis.repr.injective (hzero.trans (map_zero _).symm)
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  obtain ⟨n, hn⟩ := hex
  have h1 := R.inner_hoEigenfunLp_opHO ψ n; rw [heig, inner_smul_right] at h1
  have hmul : ((-ρStar : ℂ) - (-(n : ℝ) * R.rate1 : ℂ)) *
      ⟪R.hoEigenfunLp n, (ψ : l2Fun)⟫_ℂ = 0 := by linear_combination h1
  have hre := congrArg Complex.re (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hn))
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
    sub_zero] at hre
  exact R.mem_setS1.mpr ⟨n, by linarith⟩

private lemma finset_sum_pnat_le_norm_sq (f : ℕ → ℕ+) (hf : Function.Injective f)
    (L : ℕ) (v : l2Seq) : ∑ k ∈ Finset.range L, ‖v (f k)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_l2Seq_eq_tsum, ← Finset.sum_image (f := fun n : ℕ+ ↦ ‖v n‖ ^ 2)
    (g := f) (fun _ _ _ _ h ↦ hf h)]
  exact (summable_norm_sq_l2SeqE v).sum_le_tsum _ fun _ _ ↦ sq_nonneg _

private lemma finset_sum_shift_norm_sq_le (L : ℕ) (v : l2Seq) :
    ∑ k ∈ Finset.range L, (‖v (⟨k + 2, Nat.succ_pos _⟩ : ℕ+)‖ ^ 2 +
        (if h : 0 < k then ‖v (⟨k, h⟩ : ℕ+)‖ ^ 2 else 0) +
        ‖v (⟨k + 1, Nat.succ_pos _⟩ : ℕ+)‖ ^ 2) ≤ 3 * ‖v‖ ^ 2 := by
  have h1 := finset_sum_pnat_le_norm_sq (fun k ↦ ⟨k + 2, Nat.succ_pos _⟩)
    (fun _ _ h ↦ by have := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h; dsimp at this; omega) L v
  have h3 := finset_sum_pnat_le_norm_sq (fun k ↦ ⟨k + 1, Nat.succ_pos _⟩)
    (fun _ _ h ↦ by have := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h; dsimp at this; omega) L v
  have h2 : ∑ k ∈ Finset.range L, (if h : 0 < k then ‖v (⟨k, h⟩ : ℕ+)‖ ^ 2 else 0) ≤ ‖v‖ ^ 2 := by
    cases L with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [lt_self_iff_false, ↓reduceDIte, add_zero, Nat.succ_pos]
      exact finset_sum_pnat_le_norm_sq (fun k ↦ ⟨k + 1, Nat.succ_pos _⟩)
        (fun _ _ h ↦ by have := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h; dsimp at this; omega) m v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; linarith

end Helpers

/-! ### 1. Convergence to the Branching Operator $\mathcal{M}_0$ (Lemma `\label{convergenceS2}`) -/

section ConvergenceS2

private lemma norm_sq_opM0_add_smul_truncLe_le (K : ℕ+) {ρ : ℝ} {φ : (R.calLK K).domain}
    (hnorm : ‖(φ : l2Seq)‖ = 1) (heig : R.calLK K φ = (-ρ : ℂ) • (φ : l2Seq))
    {M a : ℝ} (hM : 0 < M)
    (hdiff_bd : ∀ n : ℕ+, ((n : ℝ) + 1) / (K : ℝ) ≤ 1 →
      ‖R.formalLK K (fun m ↦ (φ : l2Seq) m) n - R.formalM0 (fun m ↦ (φ : l2Seq) m) n‖ ≤
        M * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) *
          (‖(φ : l2Seq) (n + 1)‖ + (if 1 < n then ‖(φ : l2Seq) (n - 1)‖ else 0) +
            ‖(φ : l2Seq) n‖))
    (hdecay : ∀ n : ℕ+, nLeft K ≤ (n : ℕ) → (n : ℕ) ≤ R.nRight K →
      ‖(φ : l2Seq) n‖ ≤ Real.exp (-a * (Real.log (K : ℝ)) ^ 2))
    (hnL4 : 4 ≤ nLeft K) (hnLR : nLeft K < R.nRight K)
    (hnL_K : ((nLeft K : ℝ) + 1) / (K : ℝ) ≤ 1) :
    ‖R.opM0 ⟨truncLe (nLeft K) (φ : l2Seq), R.truncLe_mem_opM0_domain _ _⟩ +
        (ρ : ℂ) • truncLe (nLeft K) (φ : l2Seq)‖ ^ 2 ≤
      18 * M ^ 2 * (((Real.log (K : ℝ)) ^ 2 + 1) ^ 2 / (K : ℝ)) ^ 2 +
        4 * derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
          ((Real.log (K : ℝ)) ^ 2 + 1) ^ 2 * Real.exp (-2 * a * (Real.log (K : ℝ)) ^ 2) := by
  set b0 : ℝ := derivWithin R.b (Set.Ici 0) 0; set d0 : ℝ := derivWithin R.d (Set.Ici 0) 0
  have hb0 : 0 < b0 := R.derivWithin_b_zero_pos; have hd0 : 0 < d0 := R.derivWithin_d_zero_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr K.pos
  have hL_le_log : (nLeft K : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by
    rw [nLeft_def]; exact Nat.floor_le (sq_nonneg _)
  let u : l2Seq := truncLe (nLeft K) (φ : l2Seq)
  let w : l2Seq := R.opM0 ⟨u, R.truncLe_mem_opM0_domain _ _⟩ + (ρ : ℂ) • u
  have hφ_eq : ∀ n : ℕ+, R.formalLK K (fun m ↦ (φ : l2Seq) m) n + (ρ : ℂ) * (φ : l2Seq) n = 0 :=
    fun n ↦ by
      have h1 := congrArg (fun v : l2Seq ↦ v n) heig
      rw [R.calLK_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1; rw [h1]; push_cast; ring
  have hw_apply : ∀ n : ℕ+, w n = R.formalM0 (fun m ↦ u m) n + (ρ : ℂ) * u n := fun n ↦ by
    dsimp only [w]
    rw [lp.coeFn_add, Pi.add_apply, R.opM0_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hu_le : ∀ m : ℕ+, (m : ℕ) ≤ nLeft K → u m = (φ : l2Seq) m := fun m hm ↦ by
    dsimp only [u]; rw [truncLe_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
  have hu_gt : ∀ m : ℕ+, nLeft K < (m : ℕ) → u m = 0 := fun m hm ↦ by
    dsimp only [u]; rw [truncLe_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by change (m : ℕ) ≤ nLeft K at h; omega
  have he_exp_sq : (Real.exp (-a * (Real.log (K : ℝ)) ^ 2)) ^ 2 =
      Real.exp (-2 * a * (Real.log (K : ℝ)) ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  let fPN : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
  have hfPN_inj : Function.Injective fPN := fun _ _ h ↦ by
    have := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h; dsimp [fPN] at this; omega
  have hw_zero_off : ∀ n : ℕ+, n ∉ (Finset.range (nLeft K + 1)).image fPN → ‖w n‖ ^ 2 = 0 :=
    fun n hn ↦ by
      have hgt : nLeft K + 1 < (n : ℕ) := by
        by_contra hle; apply hn
        refine Finset.mem_image.mpr ⟨(n : ℕ) - 1, Finset.mem_range.mpr (by have := n.pos; omega),
          PNat.eq (by change (n : ℕ) - 1 + 1 = (n : ℕ); have := n.pos; omega)⟩
      rw [hw_apply, R.formalM0_def, hu_gt n (by omega),
        hu_gt (n + 1) (by change nLeft K < (n : ℕ) + 1; omega)]
      have hzero : (Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)) : ℂ) * 0 +
          (if 1 < n then (Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) - 1)) : ℂ) * u (n - 1) else 0) -
          (((n : ℝ) * (b0 + d0) : ℝ) : ℂ) * 0 + (ρ : ℂ) * 0 = 0 := by
        split_ifs with h1n
        · rw [hu_gt (n - 1) (by rw [pnat_sub_one_coe h1n]; omega)]; ring
        · ring
      rw [hzero, norm_zero, zero_pow two_ne_zero]
  change ‖w‖ ^ 2 ≤ _
  rw [norm_sq_l2Seq_eq_tsum, tsum_eq_sum hw_zero_off,
    Finset.sum_image (fun _ _ _ _ h ↦ hfPN_inj h), Finset.sum_range_succ]
  let Ebd : ℝ := 2 * b0 * d0 * ((nLeft K : ℝ) + 1) ^ 2 * Real.exp (-2 * a * (Real.log (K : ℝ)) ^ 2)
  have hterm_L1 : ‖w (fPN (nLeft K))‖ ^ 2 ≤ Ebd := by
    set n : ℕ+ := fPN (nLeft K)
    have h1n : 1 < n := by change 1 < nLeft K + 1; omega
    have hnm_coe : ((n - 1 : ℕ+) : ℕ) = nLeft K := by
      rw [pnat_sub_one_coe h1n]; change nLeft K + 1 - 1 = nLeft K; omega
    rw [hw_apply, R.formalM0_def, hu_gt n (by change nLeft K < nLeft K + 1; omega),
      hu_gt (n + 1) (by change nLeft K < nLeft K + 1 + 1; omega),
      ite_eq_left_iff.mpr fun h ↦ absurd h1n h, hu_le (n - 1) (by omega)]
    simp only [mul_zero, zero_add, sub_zero, add_zero, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    dsimp only [Ebd]
    rw [show (n : ℝ) = (nLeft K : ℝ) + 1 by simp [n, fPN], add_sub_cancel_right,
      Real.sq_sqrt (by positivity), ← he_exp_sq]
    exact mul_le_mul (by nlinarith [mul_pos hb0 hd0, Nat.cast_nonneg (α := ℝ) (nLeft K)])
      (pow_le_pow_left₀ (norm_nonneg _) (hdecay (n - 1) (by omega) (by omega)) 2) (sq_nonneg _)
      (by positivity)
  let c1 : ℝ := 6 * (M * (((nLeft K : ℝ) + 1) ^ 2 / (K : ℝ))) ^ 2
  have hterm_le : ∀ k ∈ Finset.range (nLeft K), ‖w (fPN k)‖ ^ 2 ≤
        c1 * (‖(φ : l2Seq) (⟨k + 2, Nat.succ_pos _⟩ : ℕ+)‖ ^ 2 +
            (if h : 0 < k then ‖(φ : l2Seq) (⟨k, h⟩ : ℕ+)‖ ^ 2 else 0) +
            ‖(φ : l2Seq) (⟨k + 1, Nat.succ_pos _⟩ : ℕ+)‖ ^ 2) +
          (if k + 1 = nLeft K then Ebd else 0) := fun k hk ↦ by
    have hk_lt : k < nLeft K := Finset.mem_range.mp hk
    set n : ℕ+ := fPN k
    have hn_le : (n : ℕ) ≤ nLeft K := by change k + 1 ≤ nLeft K; omega
    have hn_K : ((n : ℝ) + 1) / (K : ℝ) ≤ 1 :=
      (div_le_div_of_nonneg_right
        (by have : (n : ℝ) ≤ (nLeft K : ℝ) := Nat.cast_le.mpr hn_le; linarith) hK_pos.le).trans
        hnL_K
    have hdiff_sq :
        2 * ‖R.formalM0 (fun m ↦ (φ : l2Seq) m) n - R.formalLK K (fun m ↦ (φ : l2Seq) m) n‖ ^ 2 ≤
          c1 * (‖(φ : l2Seq) (⟨k + 2, Nat.succ_pos _⟩ : ℕ+)‖ ^ 2 +
            (if h : 0 < k then ‖(φ : l2Seq) (⟨k, h⟩ : ℕ+)‖ ^ 2 else 0) +
            ‖(φ : l2Seq) (⟨k + 1, Nat.succ_pos _⟩ : ℕ+)‖ ^ 2) := by
      have hdb := hdiff_bd n hn_K; rw [norm_sub_rev]
      have hfac : M * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) ≤ M * (((nLeft K : ℝ) + 1) ^ 2 / (K : ℝ)) := by
        have : (n : ℝ) ≤ (nLeft K : ℝ) := Nat.cast_le.mpr hn_le
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (n : ℕ)]) hK_pos.le)
          hM.le
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (hdb.trans (mul_le_mul_of_nonneg_right hfac (by split_ifs <;> positivity))) 2
      rw [mul_pow] at hsq
      have hcs3 : (‖(φ : l2Seq) (n + 1)‖ + (if 1 < n then ‖(φ : l2Seq) (n - 1)‖ else 0) +
          ‖(φ : l2Seq) n‖) ^ 2 ≤
          3 * (‖(φ : l2Seq) (⟨k + 2, Nat.succ_pos _⟩ : ℕ+)‖ ^ 2 +
            (if h : 0 < k then ‖(φ : l2Seq) (⟨k, h⟩ : ℕ+)‖ ^ 2 else 0) +
            ‖(φ : l2Seq) (⟨k + 1, Nat.succ_pos _⟩ : ℕ+)‖ ^ 2) := by
        have hn1 : n + 1 = (⟨k + 2, Nat.succ_pos _⟩ : ℕ+) :=
          PNat.eq (by change k + 1 + 1 = k + 2; omega)
        have hnm : (if 1 < n then ‖(φ : l2Seq) (n - 1)‖ else 0) ^ 2 =
            if h : 0 < k then ‖(φ : l2Seq) (⟨k, h⟩ : ℕ+)‖ ^ 2 else 0 := by
          split_ifs with h1n hk0 hk0
          · rw [show n - 1 = (⟨k, hk0⟩ : ℕ+) from
              PNat.eq (by rw [pnat_sub_one_coe h1n]; change k + 1 - 1 = k; omega)]
          · exfalso; change 1 < k + 1 at h1n; omega
          · exfalso; change ¬(1 < k + 1) at h1n; omega
          · simp
        set x := ‖(φ : l2Seq) (n + 1)‖; set y := if 1 < n then ‖(φ : l2Seq) (n - 1)‖ else 0
        set z := ‖(φ : l2Seq) n‖
        have hx : ‖(φ : l2Seq) (⟨k + 2, Nat.succ_pos _⟩ : ℕ+)‖ ^ 2 = x ^ 2 := by
          dsimp only [x]; rw [hn1]
        rw [hx, ← hnm]; nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
      have hbound := hsq.trans (mul_le_mul_of_nonneg_left hcs3 (sq_nonneg _))
      dsimp only [c1]; linarith
    have hif_eq : (if 1 < n then
        (Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) - 1)) : ℂ) * u (n - 1) else 0) =
        if 1 < n then (Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) - 1)) : ℂ) *
          (φ : l2Seq) (n - 1) else 0 := by
      split_ifs with h1n
      · rw [hu_le (n - 1) (by rw [pnat_sub_one_coe h1n]; change k + 1 - 1 ≤ nLeft K; omega)]
      · rfl
    by_cases heqL : k + 1 = nLeft K
    · have hrew : w n = (R.formalM0 (fun m ↦ (φ : l2Seq) m) n -
            R.formalLK K (fun m ↦ (φ : l2Seq) m) n) -
            (Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)) : ℂ) * (φ : l2Seq) (n + 1) := by
        rw [hw_apply, R.formalM0_def, R.formalM0_def, hu_le n hn_le,
          hu_gt (n + 1) (by change nLeft K < k + 1 + 1; omega), hif_eq]
        have hφn := hφ_eq n; dsimp only [b0, d0] at *; linear_combination hφn
      rw [hrew, ite_eq_left_iff.mpr fun h ↦ absurd heqL h]
      set X := R.formalM0 (fun m ↦ (φ : l2Seq) m) n - R.formalLK K (fun m ↦ (φ : l2Seq) m) n
      set Y := (Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)) : ℂ) * (φ : l2Seq) (n + 1)
      have htri : ‖X - Y‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 + 2 * ‖Y‖ ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le X Y) 2
        nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]
      have hterm2 : 2 * ‖Y‖ ^ 2 ≤ Ebd := by
        dsimp only [Y, Ebd]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (by positivity), ← he_exp_sq,
          show (n : ℝ) = (nLeft K : ℝ) by exact_mod_cast heqL, ← mul_assoc]
        exact mul_le_mul (by nlinarith [mul_pos hb0 hd0, Nat.cast_nonneg (α := ℝ) (nLeft K)])
          (pow_le_pow_left₀ (norm_nonneg _)
            (hdecay (n + 1) (by change nLeft K ≤ k + 1 + 1; omega)
              (by change k + 1 + 1 ≤ R.nRight K; omega)) 2) (sq_nonneg _) (by positivity)
      linarith
    · have hrew : w n = R.formalM0 (fun m ↦ (φ : l2Seq) m) n -
          R.formalLK K (fun m ↦ (φ : l2Seq) m) n := by
        rw [hw_apply, R.formalM0_def, R.formalM0_def, hu_le n hn_le,
          hu_le (n + 1) (by change k + 1 + 1 ≤ nLeft K; omega), hif_eq]
        have hφn := hφ_eq n; dsimp only [b0, d0] at *; linear_combination hφn
      rw [hrew, ite_eq_right_iff.mpr fun h ↦ absurd h heqL, add_zero]
      nlinarith [sq_nonneg ‖R.formalM0 (fun m ↦ (φ : l2Seq) m) n -
        R.formalLK K (fun m ↦ (φ : l2Seq) m) n‖]
  have hsum_L := Finset.sum_le_sum hterm_le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_L
  have hsum_ind : (∑ k ∈ Finset.range (nLeft K), if k + 1 = nLeft K then Ebd else 0) = Ebd := by
    rw [Finset.sum_eq_single (nLeft K - 1)
      (fun _ _ hkne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hkne)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hshift_le := finset_sum_shift_norm_sq_le (nLeft K) (φ : l2Seq)
  rw [hnorm, one_pow, mul_one] at hshift_le
  have hpart1_le : c1 * (∑ k ∈ Finset.range (nLeft K),
      (‖(φ : l2Seq) (⟨k + 2, Nat.succ_pos _⟩ : ℕ+)‖ ^ 2 +
        (if h : 0 < k then ‖(φ : l2Seq) (⟨k, h⟩ : ℕ+)‖ ^ 2 else 0) +
        ‖(φ : l2Seq) (⟨k + 1, Nat.succ_pos _⟩ : ℕ+)‖ ^ 2)) ≤
      18 * M ^ 2 * (((Real.log (K : ℝ)) ^ 2 + 1) ^ 2 / (K : ℝ)) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hshift_le (by positivity)).trans ?_
    dsimp only [c1]; rw [mul_pow]
    have hsq_le : (((nLeft K : ℝ) + 1) ^ 2 / (K : ℝ)) ^ 2 ≤
        (((Real.log (K : ℝ)) ^ 2 + 1) ^ 2 / (K : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) 2) hK_pos.le) 2
    nlinarith [sq_nonneg M]
  have hpart2_le : 2 * Ebd ≤ 4 * b0 * d0 * ((Real.log (K : ℝ)) ^ 2 + 1) ^ 2 *
      Real.exp (-2 * a * (Real.log (K : ℝ)) ^ 2) := by
    rw [show 2 * Ebd = 4 * b0 * d0 * ((nLeft K : ℝ) + 1) ^ 2 *
        Real.exp (-2 * a * (Real.log (K : ℝ)) ^ 2) by dsimp only [Ebd]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)) (Real.exp_pos _).le
  linarith

/-- **Lemma `\label{convergenceS2}` (Section 4, lines 979–1021).** If a sequence of normalized
eigenvectors $\phi^{(K_p)}$ of $\mathcal{L}_{K_p}$ with eigenvalues $-\rho^{(K_p)} \to -\rho_*$
retains non-vanishing $\ell^2$-mass on $\{n \le n_\ell(K_p)\}$, then $\rho_* \in S_2$ and a
subsequence of both $\phi^{(K_{p_\ell})} \mathbf{1}_{\{\cdot \le n_\ell(K_{p_\ell})\}}$ and
$\phi^{(K_{p_\ell})} \mathbf{1}_{\{\cdot < n_\ell(K_{p_\ell})\}}$ converges in $\ell^2$ to a
nonzero eigenvector of $\mathcal{M}_0$ with eigenvalue $-\rho_*$. -/
theorem convergenceS2 {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρ : ℕ → ℝ} {ρStar : ℝ} (hρ_nonneg : 0 ≤ ρStar) (hρ : Tendsto ρ atTop (𝓝 ρStar))
    (φ : ∀ p : ℕ, (R.calLK (K p)).domain)
    (hnorm : ∀ p, ‖(φ p : l2Seq)‖ = 1)
    (heig : ∀ p, R.calLK (K p) (φ p) = (-ρ p : ℂ) • (φ p : l2Seq))
    (hpos : ∃ δ > (0 : ℝ), ∃ᶠ p in atTop, δ ≤ ‖truncLe (nLeft (K p)) (φ p : l2Seq)‖) :
    ρStar ∈ R.setS2 ∧
      ∃ (sub : ℕ → ℕ) (φStar : R.opM0.domain),
        StrictMono sub ∧
        0 < ‖(φStar : l2Seq)‖ ∧
        R.opM0 φStar = (-ρStar : ℂ) • (φStar : l2Seq) ∧
        Tendsto (fun ℓ ↦ truncLe (nLeft (K (sub ℓ))) (φ (sub ℓ) : l2Seq))
          atTop (𝓝 (φStar : l2Seq)) ∧
        Tendsto (fun ℓ ↦ truncLt (nLeft (K (sub ℓ))) (φ (sub ℓ) : l2Seq))
          atTop (𝓝 (φStar : l2Seq)) := by
  obtain ⟨δ, hδ, hfreq⟩ := hpos
  obtain ⟨sub₀, hsub₀_mono, hsub₀_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨α, hα_mem, sub₁', hsub₁'_mono, hα_lim⟩ := isCompact_Icc.tendsto_subseq
    (fun ℓ ↦ ⟨hsub₀_ge ℓ, (norm_truncLe_le _ _).trans_eq (hnorm (sub₀ ℓ))⟩ :
      ∀ ℓ, ‖truncLe (nLeft (K (sub₀ ℓ))) (φ (sub₀ ℓ) : l2Seq)‖ ∈ Set.Icc δ 1)
  let sub₁ : ℕ → ℕ := sub₀ ∘ sub₁'; have hsub₁_mono : StrictMono sub₁ := hsub₀_mono.comp hsub₁'_mono
  have hα_pos : 0 < α := lt_of_lt_of_le hδ hα_mem.1
  have hK₁ : Tendsto (K ∘ sub₁) atTop atTop := hK.comp hsub₁_mono.tendsto_atTop
  have hρ₁ : Tendsto (ρ ∘ sub₁) atTop (𝓝 ρStar) := hρ.comp hsub₁_mono.tendsto_atTop
  let u : ℕ → l2Seq := fun ℓ ↦ truncLe (nLeft (K (sub₁ ℓ))) (φ (sub₁ ℓ) : l2Seq)
  have hu_ge : ∀ ℓ, δ ≤ ‖u ℓ‖ := fun ℓ ↦ hsub₀_ge (sub₁' ℓ)
  have hu_pos : ∀ ℓ, 0 < ‖u ℓ‖ := fun ℓ ↦ lt_of_lt_of_le hδ (hu_ge ℓ)
  let ψ : ℕ → l2Seq := fun ℓ ↦ ((‖u ℓ‖ : ℂ)⁻¹) • u ℓ
  have hψ_dom : ∀ ℓ, ψ ℓ ∈ R.opM0.domain := fun _ ↦
    R.opM0.domain.smul_mem _ (R.truncLe_mem_opM0_domain _ _)
  have hψ_norm : ∀ ℓ, ‖ψ ℓ‖ = 1 := fun ℓ ↦ by
    dsimp only [ψ]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hu_pos ℓ),
      inv_mul_cancel₀ (hu_pos ℓ).ne']
  obtain ⟨a, ha, K₀, hstrucvp⟩ := R.strucvp_bound (by linarith : 0 < ρStar + 1)
  obtain ⟨M, hM, hdiff_bd⟩ := R.exists_formalLK_sub_formalM0_bound_ec
  have hev_nL_K : ∀ᶠ K : ℕ+ in atTop, ((nLeft K : ℝ) + 1) / (K : ℝ) ≤ 1 := by
    have h2 : Tendsto (fun K : ℕ+ ↦ (1 : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_pnat_coe_realE).congr fun _ ↦ by
        simp only [Function.comp_apply, one_div]
    exact ((by simpa only [add_div, add_zero] using tendsto_nLeft_div_K.add h2 :
      Tendsto (fun K : ℕ+ ↦ ((nLeft K : ℝ) + 1) / (K : ℝ)) atTop (𝓝 0)).eventually
      (Iio_mem_nhds one_pos)).mono fun _ h ↦ h.le
  have hu_res_sq : Tendsto
      (fun ℓ ↦ ‖R.opM0 ⟨u ℓ, R.truncLe_mem_opM0_domain _ _⟩ + (ρ (sub₁ ℓ) : ℂ) • u ℓ‖ ^ 2)
      atTop (𝓝 0) := by
    let bd : ℕ → ℝ := fun ℓ ↦
      18 * M ^ 2 * (((Real.log (K (sub₁ ℓ) : ℝ)) ^ 2 + 1) ^ 2 / (K (sub₁ ℓ) : ℝ)) ^ 2 +
        4 * derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
          ((Real.log (K (sub₁ ℓ) : ℝ)) ^ 2 + 1) ^ 2 *
          Real.exp (-2 * a * (Real.log (K (sub₁ ℓ) : ℝ)) ^ 2)
    have hbd_lim : Tendsto bd atTop (𝓝 0) := by
      have hpart1 : Tendsto (fun K : ℕ+ ↦ ((Real.log (K : ℝ)) ^ 2 + 1) ^ 2 / (K : ℝ))
          atTop (𝓝 0) := by
        have h := ((tendsto_log_pow_div_self 4).add
          ((tendsto_log_pow_div_self 2).const_mul 2)).add (tendsto_log_pow_div_self 0)
        rw [mul_zero, add_zero, add_zero] at h; exact h.congr fun _ ↦ by simp only [pow_zero]; ring
      have hpart2 : Tendsto (fun K : ℕ+ ↦ ((Real.log (K : ℝ)) ^ 2 + 1) ^ 2 *
            Real.exp (-2 * a * (Real.log (K : ℝ)) ^ 2)) atTop (𝓝 0) := by
        have ha2 : 0 < 2 * a := by positivity
        have h := ((tendsto_log_pow_two_mul_exp_neg_log_sq ha2 2).add
          ((tendsto_log_pow_two_mul_exp_neg_log_sq ha2 1).const_mul 2)).add
          (tendsto_log_pow_two_mul_exp_neg_log_sq ha2 0)
        rw [mul_zero, add_zero, add_zero] at h
        exact h.congr fun _ ↦ by rw [show -(2 * a) = -2 * a by ring]; ring
      have hadd := (((hpart1.comp hK₁).pow 2).const_mul (18 * M ^ 2)).add
        ((hpart2.comp hK₁).const_mul
          (4 * derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0))
      rw [zero_pow two_ne_zero, mul_zero, mul_zero, add_zero] at hadd
      exact hadd.congr fun _ ↦ by dsimp only [bd, Function.comp_apply]; ring
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hbd_lim
    filter_upwards [(hK₁.eventually (eventually_ge_atTop K₀)).and <|
      (hρ₁.eventually (Iio_mem_nhds (lt_add_one ρStar))).and <|
        (hK₁.eventually R.eventually_nLeft_lt_nRight).and (hK₁.eventually hev_nL_K)] with ℓ
        ⟨hK₀, hρ_lt, ⟨hnL4, hnLR, _⟩, hnL_K⟩
    exact R.norm_sq_opM0_add_smul_truncLe_le (K (sub₁ ℓ)) (hnorm (sub₁ ℓ)) (heig (sub₁ ℓ)) hM
      (fun n hn ↦ hdiff_bd (K (sub₁ ℓ)) n _ hn)
      (fun n h1 h2 ↦ hstrucvp _ hK₀ hρ_lt _ (hnorm _) (heig _) n h1 h2) hnL4 hnLR hnL_K
  have hu_res : Tendsto
      (fun ℓ ↦ ‖R.opM0 ⟨u ℓ, R.truncLe_mem_opM0_domain _ _⟩ + (ρ (sub₁ ℓ) : ℂ) • u ℓ‖)
      atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hu_res_sq; rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun _ ↦ by simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  have hψ_res_ρ : Tendsto
      (fun ℓ ↦ ‖R.opM0 ⟨ψ ℓ, hψ_dom ℓ⟩ + (ρ (sub₁ ℓ) : ℂ) • ψ ℓ‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_)
      (by simpa only [mul_zero] using hu_res.const_mul δ⁻¹)
    rw [show (⟨ψ ℓ, hψ_dom ℓ⟩ : R.opM0.domain) =
        ((‖u ℓ‖ : ℂ)⁻¹) • ⟨u ℓ, R.truncLe_mem_opM0_domain _ _⟩ from Subtype.ext rfl,
      LinearPMap.map_smul]; dsimp only [ψ]
    rw [smul_comm (ρ (sub₁ ℓ) : ℂ), ← smul_add, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hu_pos ℓ)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hu_ge ℓ)) (norm_nonneg _)
  have hψ_res : Tendsto
      (fun ℓ ↦ ‖R.opM0 ⟨ψ ℓ, hψ_dom ℓ⟩ - ((-ρStar : ℝ) : ℂ) • ψ ℓ‖) atTop (𝓝 0) := by
    have hρ_diff : Tendsto (fun ℓ ↦ |ρStar - ρ (sub₁ ℓ)|) atTop (𝓝 0) := by
      have h := continuous_abs.continuousAt.tendsto.comp ((tendsto_const_nhds (x := ρStar)).sub hρ₁)
      rw [sub_self, abs_zero] at h; exact h.congr fun _ ↦ rfl
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_)
      (by simpa only [add_zero] using hψ_res_ρ.add hρ_diff)
    rw [show R.opM0 ⟨ψ ℓ, hψ_dom ℓ⟩ - ((-ρStar : ℝ) : ℂ) • ψ ℓ =
        (R.opM0 ⟨ψ ℓ, hψ_dom ℓ⟩ + (ρ (sub₁ ℓ) : ℂ) • ψ ℓ) +
          ((ρStar - ρ (sub₁ ℓ) : ℝ) : ℂ) • ψ ℓ by push_cast; rw [sub_smul, neg_smul]; abel]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hψ_norm ℓ, mul_one])
  have hgap : ∀ lam μ : ℝ, (lam : ℂ) ∈ R.opM0.spectrum → (μ : ℂ) ∈ R.opM0.spectrum →
      lam ≠ μ → R.rate2 ≤ |lam - μ| := fun lam μ hlam hμ hne ↦ by
    have h := R.opM0_spectrum_gap hlam hμ (fun hEq ↦ hne (Complex.ofReal_injective hEq))
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have hρStar_sp : ((-ρStar : ℝ) : ℂ) ∈ R.opM0.spectrum := by
    have hnear : ∀ ε > (0 : ℝ), ∃ lam : ℝ, (lam : ℂ) ∈ R.opM0.spectrum ∧ |lam - (-ρStar)| ≤ ε :=
      fun ε hε ↦ by
        obtain ⟨ℓ, hℓ⟩ := (hψ_res.eventually (Iio_mem_nhds hε)).exists
        obtain ⟨lam, hIcc, hsp⟩ := exists_mem_spectrum_Icc_of_norm_apply_sub_le
          R.isSelfAdjoint_opM0 (u := ⟨ψ ℓ, hψ_dom ℓ⟩) (hψ_norm ℓ) hε hℓ.le
        exact ⟨lam, hsp, abs_le.mpr ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩⟩
    obtain ⟨lam, hlam_sp, hlam_le⟩ := hnear (R.rate2 / 4) (by linarith [R.rate2_pos])
    suffices hEq : lam = -ρStar by rwa [← hEq]
    by_contra hne
    have habs_pos : 0 < |lam - (-ρStar)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨lam', hlam'_sp, hlam'_le⟩ := hnear (min (R.rate2 / 4) (|lam - (-ρStar)| / 2))
      (lt_min (by linarith [R.rate2_pos]) (half_pos habs_pos))
    have hdiff : |lam - lam'| < R.rate2 := by
      have htri : |lam - lam'| ≤ |lam - (-ρStar)| + |lam' - (-ρStar)| := by
        rw [show lam - lam' = (lam - (-ρStar)) - (lam' - (-ρStar)) by ring]; exact abs_sub _ _
      linarith [hlam'_le.trans (min_le_left _ _), R.rate2_pos]
    have hll : lam = lam' := by by_contra hne'; linarith [hgap lam lam' hlam_sp hlam'_sp hne']
    subst hll; linarith [hlam'_le.trans (min_le_right _ _)]
  have hρStar_mem : ρStar ∈ R.setS2 := by
    rw [R.opM0_spectrum_eq] at hρStar_sp; rcases hρStar_sp with ⟨x, hx, hxEq⟩
    have hre := congrArg Complex.re hxEq; simp only [Complex.neg_re, Complex.ofReal_re] at hre
    exact (by linarith : x = ρStar) ▸ hx
  obtain ⟨m, hm_eq⟩ := R.mem_setS2.mp hρStar_mem
  let eps : ℕ → ℝ := fun ℓ ↦
    max ‖R.opM0 ⟨ψ ℓ, hψ_dom ℓ⟩ - ((-ρStar : ℝ) : ℂ) • ψ ℓ‖ (((ℓ : ℝ) + 1)⁻¹)
  have heps_pos : ∀ ℓ, 0 < eps ℓ := fun _ ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have heps_lim : Tendsto eps atTop (𝓝 0) := by
    have hinv : Tendsto (fun ℓ : ℕ ↦ ((ℓ : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa only [max_self] using hψ_res.max hinv
  obtain ⟨ℓ₀, hℓ₀⟩ :=
    (heps_lim.eventually (Iio_mem_nhds (half_pos R.rate2_pos))).exists_forall_of_atTop
  have hex_eig : ∀ r : ℕ, ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖ψ (r + ℓ₀) - z • R.normEigenvectorM0 m‖ ≤
        2 * eps (r + ℓ₀) / (R.rate2 - eps (r + ℓ₀)) := fun r ↦ by
    have heps_lt : eps (r + ℓ₀) < R.rate2 / 2 := hℓ₀ (r + ℓ₀) (Nat.le_add_left ℓ₀ r)
    obtain ⟨lam, e, hlam_sp, he_norm, he_eig, hlam_close, he_close⟩ :=
      exists_eigenpair_norm_sub_le_of_norm_apply_sub_le R.isSelfAdjoint_opM0
        R.hasCompactResolvent_opM0 R.opM0_eigenspace_finrank_le_one hgap
        (u := ⟨ψ (r + ℓ₀), hψ_dom (r + ℓ₀)⟩) (hψ_norm (r + ℓ₀))
        (heps_pos (r + ℓ₀)) (by linarith [R.rate2_pos]) (le_max_left _ _)
    have hlam_eq : lam = -ρStar := by
      by_contra hne; linarith [hgap (-ρStar) lam hρStar_sp hlam_sp (Ne.symm hne), R.rate2_pos]
    subst hlam_eq
    have he_eq := R.eq_smul_normEigenvectorM0_of_opM0_eq (m := m) (e := e)
      (by rw [← Complex.ofReal_mul, hm_eq]; simpa only [Complex.ofReal_neg] using he_eig)
    refine ⟨⟪R.normEigenvectorM0 m, (e : l2Seq)⟫_ℂ, ?_, by rwa [← he_eq]⟩
    have h1 := congrArg norm he_eq
    rw [he_norm, norm_smul, R.norm_normEigenvectorM0 m, mul_one] at h1; exact h1.symm
  choose z hz_norm hz_close using hex_eig
  obtain ⟨zStar, hzStar_mem, sub₂, hsub₂_mono, hz_lim⟩ :=
    (isCompact_sphere (0 : ℂ) 1).tendsto_subseq (fun r ↦ by
      rw [Metric.mem_sphere, dist_zero_right]; exact hz_norm r)
  have hzStar_norm : ‖zStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hzStar_mem
  let sub : ℕ → ℕ := fun r ↦ sub₁ (sub₂ r + ℓ₀)
  have hsub_mono : StrictMono sub :=
    hsub₁_mono.comp (fun _ _ hab ↦ Nat.add_lt_add_right (hsub₂_mono hab) ℓ₀)
  let eStar : l2Seq := zStar • R.normEigenvectorM0 m
  have hψ_lim : Tendsto (fun r ↦ ψ (sub₂ r + ℓ₀)) atTop (𝓝 eStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have heps_sub : Tendsto (fun r ↦ eps (sub₂ r + ℓ₀)) atTop (𝓝 0) :=
      heps_lim.comp ((tendsto_add_atTop_nat ℓ₀).comp hsub₂_mono.tendsto_atTop)
    have herr_lim : Tendsto (fun r ↦ 2 * eps (sub₂ r + ℓ₀) / (R.rate2 - eps (sub₂ r + ℓ₀)))
        atTop (𝓝 0) := by
      have hdiv := (by simpa only [mul_zero] using heps_sub.const_mul 2 :
        Tendsto (fun r ↦ 2 * eps (sub₂ r + ℓ₀)) atTop (𝓝 0)).div
        (by simpa only [sub_zero] using tendsto_const_nhds.sub heps_sub :
          Tendsto (fun r ↦ R.rate2 - eps (sub₂ r + ℓ₀)) atTop (𝓝 R.rate2)) R.rate2_pos.ne'
      rw [zero_div] at hdiv; exact hdiv.congr fun _ ↦ rfl
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (by simpa only [add_zero] using herr_lim.add (tendsto_iff_norm_sub_tendsto_zero.mp hz_lim))
    rw [show ψ (sub₂ r + ℓ₀) - eStar = (ψ (sub₂ r + ℓ₀) - z (sub₂ r) • R.normEigenvectorM0 m) +
        (z (sub₂ r) - zStar) • R.normEigenvectorM0 m by dsimp only [eStar]; rw [sub_smul]; abel_nf]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, R.norm_normEigenvectorM0 m, mul_one]; exact add_le_add (hz_close _) le_rfl)
  let φStar : R.opM0.domain := ⟨(α : ℂ) • eStar, R.opM0.domain.smul_mem _
    (R.opM0.domain.smul_mem _ (R.normEigenvectorM0_mem_opM0_domain m))⟩
  have hφStar_norm : 0 < ‖(φStar : l2Seq)‖ := by
    change 0 < ‖(α : ℂ) • (zStar • R.normEigenvectorM0 m)‖
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos, hzStar_norm,
      R.norm_normEigenvectorM0 m, mul_one, mul_one]; exact hα_pos
  have hφStar_eig : R.opM0 φStar = (-ρStar : ℂ) • (φStar : l2Seq) := by
    rw [show φStar = ((α : ℂ) * zStar) •
        (⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_opM0_domain m⟩ : R.opM0.domain) from
      Subtype.ext (by
        change (α : ℂ) • (zStar • R.normEigenvectorM0 m) = ((α : ℂ) * zStar) • R.normEigenvectorM0 m
        rw [mul_smul]),
      LinearPMap.map_smul, R.opM0_normEigenvectorM0 m, ← Complex.ofReal_mul, hm_eq]
    change ((α : ℂ) * zStar) • ((-ρStar : ℂ) • R.normEigenvectorM0 m) =
      (-ρStar : ℂ) • (((α : ℂ) * zStar) • R.normEigenvectorM0 m)
    rw [smul_comm]
  have htruncLe_lim : Tendsto (fun r ↦ truncLe (nLeft (K (sub r))) (φ (sub r) : l2Seq))
      atTop (𝓝 (φStar : l2Seq)) := by
    refine (((Complex.continuous_ofReal.tendsto α).comp
      (hα_lim.comp ((tendsto_add_atTop_nat ℓ₀).comp hsub₂_mono.tendsto_atTop))).smul hψ_lim).congr
      fun r ↦ ?_
    change (‖u (sub₂ r + ℓ₀)‖ : ℂ) • ((‖u (sub₂ r + ℓ₀)‖ : ℂ)⁻¹ • u (sub₂ r + ℓ₀)) =
      u (sub₂ r + ℓ₀)
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hu_pos _).ne'), one_smul]
  have htruncLt_lim : Tendsto (fun r ↦ truncLt (nLeft (K (sub r))) (φ (sub r) : l2Seq))
      atTop (𝓝 (φStar : l2Seq)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hK_sub : Tendsto (K ∘ sub) atTop atTop := hK.comp hsub_mono.tendsto_atTop
    have hρ_sub : Tendsto (ρ ∘ sub) atTop (𝓝 ρStar) := hρ.comp hsub_mono.tendsto_atTop
    have hle_diff := tendsto_iff_norm_sub_tendsto_zero.mp htruncLe_lim
    have hexp_lim : Tendsto (fun r ↦ Real.exp (-a * (Real.log (K (sub r) : ℝ)) ^ 2)) atTop (𝓝 0) :=
      ((tendsto_log_pow_two_mul_exp_neg_log_sq ha 0).comp hK_sub).congr fun _ ↦ by
        simp only [Function.comp_apply, pow_zero, one_mul]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [add_zero] using hle_diff.add hexp_lim)
    filter_upwards [(hK_sub.eventually (eventually_ge_atTop K₀)).and <|
      (hρ_sub.eventually (Iio_mem_nhds (lt_add_one ρStar))).and
        (hK_sub.eventually R.eventually_nLeft_lt_nRight)] with r ⟨hKr, hρr, hnL4, hnLR, _⟩
    dsimp only [Function.comp_apply] at hKr hρr hnL4 hnLR
    have hbd_pt : ‖truncLe (nLeft (K (sub r))) (φ (sub r) : l2Seq) -
        truncLt (nLeft (K (sub r))) (φ (sub r) : l2Seq)‖ ≤
        Real.exp (-a * (Real.log (K (sub r) : ℝ)) ^ 2) := by
      have h1 := norm_truncLe_sub_truncLt (nLeft (K (sub r))) (φ (sub r) : l2Seq)
      split_ifs at h1 with hposL'
      · exact h1.trans (hstrucvp (K (sub r)) hKr hρr (φ (sub r)) (hnorm (sub r)) (heig (sub r))
          ⟨nLeft (K (sub r)), hposL'⟩ le_rfl hnLR.le)
      · omega
    rw [show truncLt (nLeft (K (sub r))) (φ (sub r) : l2Seq) - (φStar : l2Seq) =
        (truncLe (nLeft (K (sub r))) (φ (sub r) : l2Seq) - (φStar : l2Seq)) -
          (truncLe (nLeft (K (sub r))) (φ (sub r) : l2Seq) -
            truncLt (nLeft (K (sub r))) (φ (sub r) : l2Seq)) by abel_nf]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hbd_pt)
  exact ⟨hρStar_mem, sub, φStar, hsub_mono, hφStar_norm, hφStar_eig, htruncLe_lim, htruncLt_lim⟩

/-- Corollary of `convergenceS2` assuming non-vanishing $\ell^2$-mass on the strict left
truncation $\{n < n_\ell(K_p)\}$. -/
theorem convergenceS2_of_truncLt_pos {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρ : ℕ → ℝ} {ρStar : ℝ} (hρ_nonneg : 0 ≤ ρStar) (hρ : Tendsto ρ atTop (𝓝 ρStar))
    (φ : ∀ p : ℕ, (R.calLK (K p)).domain)
    (hnorm : ∀ p, ‖(φ p : l2Seq)‖ = 1)
    (heig : ∀ p, R.calLK (K p) (φ p) = (-ρ p : ℂ) • (φ p : l2Seq))
    (hpos : ∃ δ > (0 : ℝ), ∃ᶠ p in atTop, δ ≤ ‖truncLt (nLeft (K p)) (φ p : l2Seq)‖) :
    ρStar ∈ R.setS2 ∧
      ∃ (sub : ℕ → ℕ) (φStar : R.opM0.domain),
        StrictMono sub ∧
        0 < ‖(φStar : l2Seq)‖ ∧
        R.opM0 φStar = (-ρStar : ℂ) • (φStar : l2Seq) ∧
        Tendsto (fun ℓ ↦ truncLe (nLeft (K (sub ℓ))) (φ (sub ℓ) : l2Seq))
          atTop (𝓝 (φStar : l2Seq)) ∧
        Tendsto (fun ℓ ↦ truncLt (nLeft (K (sub ℓ))) (φ (sub ℓ) : l2Seq))
          atTop (𝓝 (φStar : l2Seq)) := by
  obtain ⟨δ, hδ, hfreq⟩ := hpos
  refine R.convergenceS2 hK hρ_nonneg hρ φ hnorm heig ⟨δ, hδ, hfreq.mono fun p hp ↦ ?_⟩
  have hle : ‖truncLt (nLeft (K p)) (φ p : l2Seq)‖ ^ 2 ≤
      ‖truncLe (nLeft (K p)) (φ p : l2Seq)‖ ^ 2 := by
    rw [truncLt_norm_sq, truncLe_norm_sq]
    exact (summable_mask_norm_sq _ _).tsum_le_tsum (fun _ ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.le h2
      · positivity
      · exact le_rfl) (summable_mask_norm_sq _ _)
  nlinarith [norm_nonneg (truncLt (nLeft (K p)) (φ p : l2Seq)),
    norm_nonneg (truncLe (nLeft (K p)) (φ p : l2Seq))]

end ConvergenceS2

/-! ### 2. Convergence to the Harmonic Oscillator $\mathcal{H}$ (Lemma `\label{convergenceS1}`) -/

section ConvergenceS1

/-- **Lemma `\label{convergenceS1}` (Section 4, lines 1025–1083).** If a sequence of normalized
eigenvectors $\phi^{(K_p)}$ of $\mathcal{L}_{K_p}$ with eigenvalues $-\rho^{(K_p)} \to -\rho_*$
satisfies $\|\phi^{(K_p)} \mathbf{1}_{\{\cdot \ge n_r(K_p)\}}\|_{\ell^2} \to \alpha > 0$, then
$\rho_* \in S_1$ and a subsequence of the normalized $Q_{K_p}$-embeddings converges in
$L^2(\mathbb{R}; \mathbb{C})$ to a normalized eigenvector of $\mathcal{H}$ with eigenvalue
$-\rho_*$. -/
theorem convergenceS1 {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρ : ℕ → ℝ} {ρStar : ℝ} (hρ_nonneg : 0 ≤ ρStar) (hρ : Tendsto ρ atTop (𝓝 ρStar))
    (φ : ∀ p : ℕ, (R.calLK (K p)).domain)
    (hnorm : ∀ p, ‖(φ p : l2Seq)‖ = 1)
    (heig : ∀ p, R.calLK (K p) (φ p) = (-ρ p : ℂ) • (φ p : l2Seq))
    {α : ℝ} (hα : 0 < α)
    (hlim : Tendsto (fun p ↦ ‖truncGe (R.nRight (K p)) (φ p : l2Seq)‖) atTop (𝓝 α)) :
    ρStar ∈ R.setS1 ∧
      ∃ (sub : ℕ → ℕ) (ψStar : R.opHO.domain),
        StrictMono sub ∧
        ‖(ψStar : l2Fun)‖ = 1 ∧
        R.opHO ψStar = (-ρStar : ℂ) • (ψStar : l2Fun) ∧
        Tendsto (fun ℓ ↦
            (‖truncGe (R.nRight (K (sub ℓ))) (φ (sub ℓ) : l2Seq)‖ : ℂ)⁻¹ •
              R.embedQ (K (sub ℓ)) (truncGe (R.nRight (K (sub ℓ))) (φ (sub ℓ) : l2Seq)))
          atTop (𝓝 (ψStar : l2Fun)) ∧
        Tendsto (fun ℓ ↦
            R.embedQ (K (sub ℓ)) (truncGe (R.nRight (K (sub ℓ))) (φ (sub ℓ) : l2Seq)))
          atTop (𝓝 ((α : ℂ) • (ψStar : l2Fun))) := by
  let u : ℕ → l2Seq := fun p ↦ truncGe (R.nRight (K p)) (φ p : l2Seq)
  let ψ : ℕ → l2Seq := fun p ↦ ((‖u p‖ : ℂ)⁻¹) • u p
  obtain ⟨a, ha, K₀, hstrucvp⟩ := R.strucvp_bound (by linarith : 0 < ρStar + 1)
  obtain ⟨Bb, hBb⟩ := isCompact_Icc.bddAbove_image
    (R.continuousOn_b.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) R.xStar ⊆ Set.Ici 0))
  obtain ⟨Bd, hBd⟩ := isCompact_Icc.bddAbove_image
    (R.continuousOn_d.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) R.xStar ⊆ Set.Ici 0))
  let Bmax : ℝ := max Bb 1; let Dmax : ℝ := max Bd 1
  have hBmax_pos : 0 < Bmax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hDmax_pos : 0 < Dmax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_exp : ∀ p, ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ n : ℕ+, ‖(φ p : l2Seq) n‖ ≤ C * r ^ (n : ℕ) := fun p ↦
    R.eigenvector_exp_decay_all (K p) (hnorm p) (by simpa only [Complex.ofReal_neg] using heig p)
  have hu_dom : ∀ p, u p ∈ (R.calLK (K p)).domain := fun p ↦
    R.truncGe_mem_calLK_domain_of_exp_decay (K p) (R.nRight (K p)) (hφ_exp p)
  have hψ_dom : ∀ p, ψ p ∈ (R.calLK (K p)).domain := fun p ↦
    (R.calLK (K p)).domain.smul_mem _ (hu_dom p)
  have hψ_exp : ∀ p, 0 < ‖u p‖ →
      ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖ψ p n‖ ≤ C * r ^ (n : ℕ) := fun p hup ↦ by
    obtain ⟨C, hC, r, hr, hbd⟩ := hφ_exp p
    refine ⟨‖u p‖⁻¹ * C, mul_pos (inv_pos.mpr hup) hC, r, hr, fun n ↦ ?_⟩
    dsimp only [ψ]
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hup, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hup.le)
    dsimp only [u]; rw [truncGe_apply]; split_ifs
    · exact hbd n
    · rw [norm_zero]; exact mul_nonneg hC.le (pow_nonneg hr.1.le _)
  have hu_res : Tendsto
      (fun p ↦ ‖R.calLK (K p) ⟨u p, hu_dom p⟩ + (ρ p : ℂ) • u p‖) atTop (𝓝 0) := by
    have hbd_lim : Tendsto (fun p ↦ Real.sqrt (2 * Bmax * Dmax) *
        ((K p : ℝ) * Real.exp (-a * (Real.log (K p : ℝ)) ^ 2))) atTop (𝓝 0) := by
      have h1 := ((tendsto_mul_exp_neg_log_sq ha).comp hK).const_mul (Real.sqrt (2 * Bmax * Dmax))
      rw [mul_zero] at h1; exact h1.congr fun _ ↦ rfl
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_lim
    have hev := (hK.eventually (eventually_ge_atTop K₀)).and <|
      (hρ.eventually (Iio_mem_nhds (lt_add_one ρStar))).and
        (hK.eventually R.eventually_nLeft_lt_nRight)
    filter_upwards [hev] with p ⟨hKp, hρp, hnL4, hnLR, hnR_fl⟩
    set Kp := K p; set ρp := ρ p; set φp := φ p; set N := R.nRight Kp
    set w : l2Seq := R.calLK Kp ⟨u p, hu_dom p⟩ + (ρp : ℂ) • u p
    have hKp_pos : (0 : ℝ) < (Kp : ℝ) := Nat.cast_pos.mpr Kp.pos
    have hN_le_Kx : (N : ℝ) ≤ (Kp : ℝ) * R.xStar :=
      (Nat.cast_le.mpr hnR_fl.le).trans (Nat.floor_le (mul_nonneg hKp_pos.le R.xStar_pos.le))
    have hφ_eq : ∀ n : ℕ+, R.formalLK Kp (fun m ↦ (φp : l2Seq) m) n + (ρp : ℂ) * (φp : l2Seq) n =
        0 := fun n ↦ by
      have h1 := congrArg (fun v : l2Seq ↦ v n) (heig p)
      rw [R.calLK_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1; rw [h1]; push_cast; ring
    have hw_apply : ∀ n : ℕ+, w n = R.formalLK Kp (fun m ↦ u p m) n + (ρp : ℂ) * u p n :=
      fun n ↦ by
        dsimp only [w]
        rw [lp.coeFn_add, Pi.add_apply, R.calLK_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hu_ge : ∀ m : ℕ+, N ≤ (m : ℕ) → u p m = (φp : l2Seq) m := fun m hm ↦ by
      dsimp only [u]; rw [truncGe_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
    have hu_lt : ∀ m : ℕ+, (m : ℕ) < N → u p m = 0 := fun m hm ↦ by
      dsimp only [u]; rw [truncGe_apply]
      exact ite_eq_right_iff.mpr fun h ↦ by change N ≤ (m : ℕ) at h; omega
    let p1 : ℕ+ := ⟨N - 1, by omega⟩; let p2 : ℕ+ := ⟨N, by omega⟩
    have hp12 : p1 ≠ p2 := fun h ↦ by
      have := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h; change N - 1 = N at this; omega
    have hp1_add : p1 + 1 = p2 := PNat.eq (by change N - 1 + 1 = N; omega)
    have hp2_sub : p2 - 1 = p1 := PNat.eq (by
      have h12 : 1 < p2 := by change 1 < N; omega
      rw [pnat_sub_one_coe h12]; rfl)
    have hcoeff_sq : R.lambdaRate Kp p1 * R.muRate Kp p2 ≤ Bmax * Dmax * (Kp : ℝ) ^ 2 := by
      have hlam_le : R.lambdaRate Kp p1 ≤ (Kp : ℝ) * Bmax := by
        rw [R.lambdaRate_def]
        refine mul_le_mul_of_nonneg_left
          ((hBb ⟨_, ⟨by positivity, ?_⟩, rfl⟩).trans (le_max_left _ _)) hKp_pos.le
        rw [div_le_iff₀ hKp_pos]; have : (p1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        linarith
      have hmu_le : R.muRate Kp p2 ≤ (Kp : ℝ) * Dmax := by
        rw [R.muRate_def]
        refine mul_le_mul_of_nonneg_left
          ((hBd ⟨_, ⟨by positivity, ?_⟩, rfl⟩).trans (le_max_left _ _)) hKp_pos.le
        rw [div_le_iff₀ hKp_pos]; change (N : ℝ) ≤ R.xStar * (Kp : ℝ); linarith
      exact (mul_le_mul hlam_le hmu_le (R.muRate_pos _ _).le (by positivity)).trans_eq (by ring)
    let e_exp : ℝ := Real.exp (-a * (Real.log (Kp : ℝ)) ^ 2)
    have hbd_p1 : ‖(φp : l2Seq) p1‖ ≤ e_exp := hstrucvp Kp hKp hρp φp (hnorm p) (heig p) p1
      (by change nLeft Kp ≤ N - 1; omega) (by change N - 1 ≤ N; omega)
    have hbd_p2 : ‖(φp : l2Seq) p2‖ ≤ e_exp := hstrucvp Kp hKp hρp φp (hnorm p) (heig p) p2
      (by change nLeft Kp ≤ N; omega) (by change N ≤ N; omega)
    have hw_off : ∀ n : ℕ+, n ∉ ({p1, p2} : Finset ℕ+) → ‖w n‖ ^ 2 = 0 := fun n hn ↦ by
      have hn1 : (n : ℕ) ≠ N - 1 := fun h ↦ hn (Finset.mem_insert.mpr (Or.inl (PNat.eq h)))
      have hn2 : (n : ℕ) ≠ N := fun h ↦ hn (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (PNat.eq h))))
      rw [hw_apply]
      by_cases hlt : (n : ℕ) + 1 < N
      · have hz : R.formalLK Kp (fun m ↦ u p m) n + (ρp : ℂ) * u p n = 0 := by
          rw [R.formalLK_def, hu_lt n (by omega), hu_lt (n + 1) (by change (n : ℕ) + 1 < N; omega)]
          split_ifs with h1n
          · rw [hu_lt (n - 1) (by rw [pnat_sub_one_coe h1n]; omega)]; ring
          · ring
        rw [hz, norm_zero, zero_pow two_ne_zero]
      · have hgt : N < (n : ℕ) := by omega
        have h1n : 1 < n := by change 1 < (n : ℕ); omega
        have hLK : R.formalLK Kp (fun m ↦ u p m) n = R.formalLK Kp (fun m ↦ (φp : l2Seq) m) n := by
          rw [R.formalLK_def, R.formalLK_def, hu_ge n hgt.le,
            hu_ge (n + 1) (by change N ≤ (n : ℕ) + 1; omega),
            ite_eq_left_iff.mpr fun h ↦ absurd h1n h, ite_eq_left_iff.mpr fun h ↦ absurd h1n h,
            hu_ge (n - 1) (by rw [pnat_sub_one_coe h1n]; omega)]
        rw [hLK, hu_ge n hgt.le, hφ_eq n, norm_zero, zero_pow two_ne_zero]
    have hw_p1 : ‖w p1‖ ^ 2 ≤ Bmax * Dmax * (Kp : ℝ) ^ 2 * e_exp ^ 2 := by
      have hval : w p1 = (Real.sqrt (R.lambdaRate Kp p1 * R.muRate Kp p2) : ℂ) * (φp : l2Seq) p2 :=
        by
          rw [hw_apply, R.formalLK_def, hu_lt p1 (by change N - 1 < N; omega), hp1_add,
            hu_ge p2 (by change N ≤ N; omega)]
          split_ifs with h1
          · rw [hu_lt (p1 - 1) (by rw [pnat_sub_one_coe h1]; change N - 1 - 1 < N; omega)]; ring
          · ring
      rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (mul_nonneg (R.lambdaRate_pos _ _).le (R.muRate_pos _ _).le)]
      exact mul_le_mul hcoeff_sq (pow_le_pow_left₀ (norm_nonneg _) hbd_p2 2) (sq_nonneg _)
        (by positivity)
    have hw_p2 : ‖w p2‖ ^ 2 ≤ Bmax * Dmax * (Kp : ℝ) ^ 2 * e_exp ^ 2 := by
      have h12 : 1 < p2 := by change 1 < N; omega
      have hval : w p2 = -((Real.sqrt (R.lambdaRate Kp p1 * R.muRate Kp p2) : ℂ) *
          (φp : l2Seq) p1) := by
        have hLK : R.formalLK Kp (fun m ↦ u p m) p2 = R.formalLK Kp (fun m ↦ (φp : l2Seq) m) p2 -
            (Real.sqrt (R.lambdaRate Kp p1 * R.muRate Kp p2) : ℂ) * (φp : l2Seq) p1 := by
          rw [R.formalLK_def, R.formalLK_def, hu_ge p2 (by change N ≤ N; omega),
            hu_ge (p2 + 1) (by change N ≤ N + 1; omega),
            ite_eq_left_iff.mpr fun h ↦ absurd h12 h, ite_eq_left_iff.mpr fun h ↦ absurd h12 h,
            hp2_sub, hu_lt p1 (by change N - 1 < N; omega)]; ring
        rw [hw_apply, hLK, hu_ge p2 (by change N ≤ N; omega)]; linear_combination hφ_eq p2
      rw [hval, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (mul_nonneg (R.lambdaRate_pos _ _).le (R.muRate_pos _ _).le)]
      exact mul_le_mul hcoeff_sq (pow_le_pow_left₀ (norm_nonneg _) hbd_p1 2) (sq_nonneg _)
        (by positivity)
    have hnorm_sq : ‖w‖ ^ 2 ≤ (Real.sqrt (2 * Bmax * Dmax) * ((Kp : ℝ) * e_exp)) ^ 2 := by
      rw [norm_sq_l2Seq_eq_tsum, tsum_eq_sum (s := ({p1, p2} : Finset ℕ+)) hw_off,
        Finset.sum_pair hp12, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; linarith
    nlinarith [norm_nonneg w, show 0 ≤ Real.sqrt (2 * Bmax * Dmax) * ((Kp : ℝ) * e_exp) by
      positivity]
  have hψ_res : Tendsto
      (fun p ↦ ‖R.calLK (K p) ⟨ψ p, hψ_dom p⟩ + (ρ p : ℂ) • ψ p‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hu_res.const_mul (α / 2)⁻¹)
    filter_upwards [hlim.eventually (Ioi_mem_nhds (half_lt_self hα))] with p hp
    have hup : 0 < ‖u p‖ := (half_pos hα).trans hp
    have hsub_eq : (⟨ψ p, hψ_dom p⟩ : (R.calLK (K p)).domain) =
        ((‖u p‖ : ℂ)⁻¹) • ⟨u p, hu_dom p⟩ := Subtype.ext rfl
    rw [hsub_eq, LinearPMap.map_smul]; dsimp only [ψ]
    rw [smul_comm (ρ p : ℂ), ← smul_add, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hup]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos hα) hp.le) (norm_nonneg _)
  obtain ⟨ξ, hξ, hV⟩ := R.exists_potentialV_ge_neg
  obtain ⟨p₁, hp₁⟩ := ((hlim.eventually (Ioi_mem_nhds (half_lt_self hα))).and <|
      (hρ.eventually (Iio_mem_nhds (lt_add_one ρStar))).and
        ((hψ_res.eventually (Iio_mem_nhds one_pos)).mono fun _ h ↦ h.le)).exists_forall_of_atTop
  let K' : ℕ → ℕ+ := fun q ↦ K (q + p₁); let ψ' : ℕ → l2Seq := fun q ↦ ψ (q + p₁)
  have hK' : Tendsto K' atTop atTop := hK.comp (tendsto_add_atTop_nat p₁)
  have hψ'_norm : ∀ q, ‖ψ' q‖ = 1 := fun q ↦ by
    have hup : 0 < ‖u (q + p₁)‖ := (half_pos hα).trans (hp₁ (q + p₁) (Nat.le_add_left p₁ q)).1
    dsimp only [ψ', ψ]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hup,
      inv_mul_cancel₀ hup.ne']
  have hψ'_supp : ∀ q (n : ℕ+), (n : ℕ) < R.nRight (K' q) → ψ' q n = 0 := fun q n hn ↦ by
    dsimp only [ψ', ψ, u, K'] at hn ⊢
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, truncGe_apply,
      ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]
  have hψ'_exp : ∀ q, ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ+, ‖ψ' q n‖ ≤ C * r ^ (n : ℕ) :=
    fun q ↦ hψ_exp (q + p₁) ((half_pos hα).trans (hp₁ (q + p₁) (Nat.le_add_left p₁ q)).1)
  have hψ'_sum_pot : ∀ q, Summable (fun n : ℕ+ ↦
      max 1 (R.potentialV (K' q) n) * ‖ψ' q n‖ ^ 2) := fun q ↦ by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (sq_nonneg _)) (fun n ↦ ?_)
      ((R.summable_dirichlet_terms_of_exp_decay (K' q) (hψ'_exp q)).2.add
        ((summable_norm_sq_l2SeqE (ψ' q)).mul_left (1 + ξ)))
    have hmax : max 1 (R.potentialV (K' q) n) ≤ R.potentialV (K' q) n + (1 + ξ) :=
      max_le (by linarith [hV (K' q) n]) (by linarith [hξ])
    exact (mul_le_mul_of_nonneg_right hmax (sq_nonneg _)).trans_eq (by ring)
  let C : ℝ := 1 + (ρStar + 1) + ξ + 1; have hC_pos : 0 < C := by linarith
  have hψ'_energy : ∀ q,
      (∑' n : ℕ+, Real.sqrt (R.lambdaRate (K' q) n * R.muRate (K' q) (n + 1)) *
          ‖ψ' q (n + 1) - ψ' q n‖ ^ 2) +
        (∑' n : ℕ+, max 1 (R.potentialV (K' q) n) * ‖ψ' q n‖ ^ 2) ≤ C := fun q ↦ by
    have hspec := hp₁ (q + p₁) (Nat.le_add_left p₁ q)
    linarith [R.sobmodif_bound (K' q) hξ (hV (K' q)) ⟨ψ' q, hψ_dom (q + p₁)⟩
      (hψ'_norm q) (hψ'_exp q) hspec.2.2, hspec.2.1]
  have htail := R.unifint_kfr_tail hK' hC_pos hψ'_norm hψ'_supp hψ'_sum_pot fun q ↦ by
    have hnn : 0 ≤ ∑' n : ℕ+, Real.sqrt (R.lambdaRate (K' q) n * R.muRate (K' q) (n + 1)) *
        ‖ψ' q (n + 1) - ψ' q n‖ ^ 2 := tsum_nonneg fun _ ↦ by positivity
    linarith [hψ'_energy q]
  obtain ⟨Ctilde, _, hregu⟩ := R.exists_regu_bound_strict hC_pos
  have hshift : ∃ β : ℝ → ℝ, Tendsto β (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ q : ℕ, ∀ y ∈ Set.Ioc (-1 : ℝ) 1, y ≠ 0 →
        ∫ x : ℝ, ‖(R.embedQ (K' q) (ψ' q) : ℝ → ℂ) (x + y) -
            (R.embedQ (K' q) (ψ' q) : ℝ → ℂ) x‖ ^ 2 ≤ β |y| := by
    refine ⟨fun t ↦ Ctilde * t, ?_, fun q y hy _ ↦ hregu (K' q) (ψ' q) (hψ'_norm q) (hψ'_supp q)
      (R.summable_dirichlet_terms_of_exp_decay (K' q) (hψ'_exp q)).1 ?_ y
      (abs_le.mpr ⟨hy.1.le, hy.2⟩)⟩
    · have hcont : Continuous (fun t : ℝ ↦ Ctilde * t) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hnn : 0 ≤ ∑' n : ℕ+, max 1 (R.potentialV (K' q) n) * ‖ψ' q n‖ ^ 2 :=
        tsum_nonneg fun _ ↦ mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (sq_nonneg _)
      linarith [hψ'_energy q]
  obtain ⟨sub₀, ψStar_val, hsub₀_mono, hQψ_lim₀⟩ :=
    exists_subseq_tendsto_of_unifTail_of_unifShift (fun q ↦ R.embedQ (K' q) (ψ' q))
      (fun q ↦ by rw [(R.embedQ (K' q)).norm_map, hψ'_norm q]) htail hshift
  let sub : ℕ → ℕ := fun ℓ ↦ sub₀ ℓ + p₁
  have hsub_mono : StrictMono sub := fun _ _ hab ↦ Nat.add_lt_add_right (hsub₀_mono hab) p₁
  have hK_sub : Tendsto (K ∘ sub) atTop atTop := hK.comp hsub_mono.tendsto_atTop
  have hρ_sub : Tendsto (ρ ∘ sub) atTop (𝓝 ρStar) := hρ.comp hsub_mono.tendsto_atTop
  have hQψ_lim : Tendsto (fun ℓ ↦ R.embedQ (K (sub ℓ)) (ψ (sub ℓ))) atTop (𝓝 ψStar_val) :=
    hQψ_lim₀.congr fun _ ↦ rfl
  have hψStar_norm : ‖ψStar_val‖ = 1 := tendsto_nhds_unique
    (hQψ_lim.norm.congr fun ℓ ↦ by rw [(R.embedQ _).norm_map]; exact hψ'_norm (sub₀ ℓ))
    tendsto_const_nhds
  have hweak : ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f),
      ⟪R.opHO ⟨(hf.continuous.memLp_of_hasCompactSupport hsupp).toLp f,
          R.mem_opHO_domain_of_contDiff_hasCompactSupport hf hsupp⟩, ψStar_val⟫_ℂ =
        (-ρStar : ℂ) * ⟪(hf.continuous.memLp_of_hasCompactSupport hsupp).toLp f, ψStar_val⟫_ℂ := by
    intro f hf hsupp
    let hfLp : MemLp f 2 (volume : Measure ℝ) := hf.continuous.memLp_of_hasCompactSupport hsupp
    let fLp : l2Fun := hfLp.toLp f
    obtain ⟨af, haf, Af, hAf, hbound⟩ := exists_exp_decay_of_contDiff_hasCompactSupport hf hsupp
    have hbound1 : ∀ x : ℝ, ‖f x‖ + ‖deriv f x‖ ≤ Af * Real.exp (-af * |x|) := fun x ↦ by
      have h4 := hbound x
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        iteratedDeriv_zero, iteratedDeriv_one] at h4
      linarith [norm_nonneg (iteratedDeriv 2 f x), norm_nonneg (iteratedDeriv 3 f x)]
    have hPf_dom : ∀ K : ℕ+, R.projP K fLp ∈ (R.calLK K).domain := fun K ↦ by
      rw [R.mem_calLK_domain_iff, show R.formalLK K (fun n ↦ (R.projP K fLp) n) =
        R.discreteOpApply K (R.projP K fLp) from funext fun n ↦ R.formalLK_eq_discreteOpApply K _ n]
      exact R.memℓp_discreteOpApply_projP haf hAf hbound hfLp K
    have hLHS_vec : Tendsto
        (fun ℓ ↦ R.embedQ (K (sub ℓ)) (R.calLK (K (sub ℓ)) ⟨R.projP (K (sub ℓ)) fLp,
          hPf_dom (K (sub ℓ))⟩))
        atTop (𝓝 (R.opHO ⟨fLp, R.mem_opHO_domain_of_contDiff_hasCompactSupport hf hsupp⟩)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hHO_eq : (R.memLp_diffHO_of_exp_decay (hf.of_le (by simp)) haf hAf hbound).toLp
          (R.diffHO f) = R.opHO ⟨fLp, R.mem_opHO_domain_of_contDiff_hasCompactSupport hf hsupp⟩ :=
        Lp.ext (((R.memLp_diffHO_of_exp_decay (hf.of_le (by simp)) haf hAf hbound).coeFn_toLp).trans
          (R.opHO_apply_of_contDiff_hasCompactSupport hf hsupp).symm)
      refine ((R.tendsto_embedQ_discreteOpApply_projP_sub_diffHO (hf.of_le (by simp))
        haf hAf hbound hfLp).comp hK_sub).congr fun ℓ ↦ ?_
      simp only [Function.comp_apply]
      rw [show R.calLK (K (sub ℓ)) ⟨R.projP (K (sub ℓ)) fLp, hPf_dom (K (sub ℓ))⟩ =
          ⟨R.discreteOpApply (K (sub ℓ)) (R.projP (K (sub ℓ)) fLp),
            R.memℓp_discreteOpApply_projP haf hAf hbound hfLp (K (sub ℓ))⟩ from
          by ext n; rw [R.calLK_apply, R.formalLK_eq_discreteOpApply], hHO_eq]
    have hQP_lim : Tendsto (fun ℓ ↦ R.embedQ (K (sub ℓ)) (R.projP (K (sub ℓ)) fLp))
        atTop (𝓝 fLp) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact ((R.tendsto_sub_embedQ_projP (hf.of_le (by simp)) haf hAf hbound1 hfLp).comp
        hK_sub).congr fun _ ↦ by rw [Function.comp_apply, norm_sub_rev]; rfl
    have hres_inner : Tendsto
        (fun ℓ ↦ ⟪R.projP (K (sub ℓ)) fLp,
          R.calLK (K (sub ℓ)) ⟨ψ (sub ℓ), hψ_dom (sub ℓ)⟩ + (ρ (sub ℓ) : ℂ) • ψ (sub ℓ)⟫_ℂ)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd := (hψ_res.comp hsub_mono.tendsto_atTop).const_mul ‖fLp‖; rw [mul_zero] at hbd
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (R.norm_projP_le _ _) (norm_nonneg _))) hbd
    have hRHS : Tendsto
        (fun ℓ ↦ ⟪R.projP (K (sub ℓ)) fLp,
            R.calLK (K (sub ℓ)) ⟨ψ (sub ℓ), hψ_dom (sub ℓ)⟩ + (ρ (sub ℓ) : ℂ) • ψ (sub ℓ)⟫_ℂ +
          (-ρ (sub ℓ) : ℂ) * ⟪R.embedQ (K (sub ℓ)) (R.projP (K (sub ℓ)) fLp),
            R.embedQ (K (sub ℓ)) (ψ (sub ℓ))⟫_ℂ)
        atTop (𝓝 ((-ρStar : ℂ) * ⟪fLp, ψStar_val⟫_ℂ)) := by
      have hnegρ : Tendsto (fun ℓ ↦ (-ρ (sub ℓ) : ℂ)) atTop (𝓝 (-ρStar : ℂ)) :=
        ((Complex.continuous_ofReal.tendsto ρStar).comp hρ_sub).neg
      simpa only [zero_add] using hres_inner.add (hnegρ.mul (hQP_lim.inner hQψ_lim))
    refine tendsto_nhds_unique (hLHS_vec.inner hQψ_lim) (hRHS.congr fun ℓ ↦ Eq.symm ?_)
    rw [(R.embedQ (K (sub ℓ))).inner_map_map, (R.embedQ (K (sub ℓ))).inner_map_map,
      (R.isSelfAdjoint_calLK (K (sub ℓ))).isFormalAdjoint
        ⟨R.projP (K (sub ℓ)) fLp, hPf_dom (K (sub ℓ))⟩ ⟨ψ (sub ℓ), hψ_dom (sub ℓ)⟩]
    conv_lhs => rw [show R.calLK (K (sub ℓ)) ⟨ψ (sub ℓ), hψ_dom (sub ℓ)⟩ =
        (R.calLK (K (sub ℓ)) ⟨ψ (sub ℓ), hψ_dom (sub ℓ)⟩ + (ρ (sub ℓ) : ℂ) • ψ (sub ℓ)) +
          (-ρ (sub ℓ) : ℂ) • ψ (sub ℓ) by rw [neg_smul]; abel]
    rw [inner_add_right, inner_smul_right]
  obtain ⟨hψStar_dom, hψStar_eig⟩ := R.opHO_eigenpair_of_weak_compactSupport hweak
  let ψStar : R.opHO.domain := ⟨ψStar_val, hψStar_dom⟩
  have hlim1 : Tendsto (fun ℓ ↦
      (‖truncGe (R.nRight (K (sub ℓ))) (φ (sub ℓ) : l2Seq)‖ : ℂ)⁻¹ •
        R.embedQ (K (sub ℓ)) (truncGe (R.nRight (K (sub ℓ))) (φ (sub ℓ) : l2Seq)))
      atTop (𝓝 (ψStar : l2Fun)) :=
    hQψ_lim.congr fun ℓ ↦ by
      change R.embedQ (K (sub ℓ)) ((‖u (sub ℓ)‖ : ℂ)⁻¹ • u (sub ℓ)) = _; rw [map_smul]
  have hlim2 : Tendsto (fun ℓ ↦
      R.embedQ (K (sub ℓ)) (truncGe (R.nRight (K (sub ℓ))) (φ (sub ℓ) : l2Seq)))
      atTop (𝓝 ((α : ℂ) • (ψStar : l2Fun))) := by
    refine (((Complex.continuous_ofReal.tendsto α).comp
      (hlim.comp hsub_mono.tendsto_atTop)).smul hlim1).congr fun ℓ ↦ ?_
    have hup : 0 < ‖u (sub ℓ)‖ := (half_pos hα).trans (hp₁ (sub ℓ) (Nat.le_add_left p₁ (sub₀ ℓ))).1
    change (‖u (sub ℓ)‖ : ℂ) • ((‖u (sub ℓ)‖ : ℂ)⁻¹ • R.embedQ (K (sub ℓ)) (u (sub ℓ))) =
      R.embedQ (K (sub ℓ)) (u (sub ℓ))
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hup.ne'), one_smul]
  exact ⟨R.mem_setS1_of_opHO_eigenpair (ψ := ψStar) hψStar_norm hψStar_eig,
    sub, ψStar, hsub_mono, hψStar_norm, hψStar_eig, hlim1, hlim2⟩

end ConvergenceS1

/-! ### 3. Two-Zone Splitting (Proposition `\label{decoupe}`) and $G \subseteq S_1 \cup S_2$ -/

section Decoupe

/-- **Proposition `\label{decoupe}` (Section 4, lines 1087–1126, general normalized-eigenvector
form).** Along a diverging sequence $K_p \to \infty$ with $-\rho^{(K_p)} \to -\rho_* \le 0$,
every sequence of normalized eigenvectors $\phi^{(K_p)}$ of $\mathcal{L}_{K_p}$ admits a
subsequence whose left truncation converges in $\ell^2$ to $0$ or an eigenvector of $\mathcal{M}_0$
and whose embedded right truncation converges in $L^2(\mathbb{R})$ to $0$ or an eigenvector of
$\mathcal{H}$, with total mass $\|\phi_*\|_{\ell^2}^2 + \|\psi_*\|_{L^2}^2 = 1$. -/
theorem decoupe {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρ : ℕ → ℝ} {ρStar : ℝ} (hρ_nonneg : 0 ≤ ρStar) (hρ : Tendsto ρ atTop (𝓝 ρStar))
    (φ : ∀ p : ℕ, (R.calLK (K p)).domain)
    (hnorm : ∀ p, ‖(φ p : l2Seq)‖ = 1)
    (heig : ∀ p, R.calLK (K p) (φ p) = (-ρ p : ℂ) • (φ p : l2Seq)) :
    ∃ (sub : ℕ → ℕ) (φStar : l2Seq) (ψStar : l2Fun),
      StrictMono sub ∧
      Tendsto (fun ℓ ↦ truncLt (nLeft (K (sub ℓ))) (φ (sub ℓ) : l2Seq)) atTop (𝓝 φStar) ∧
      (φStar = 0 ∨ (∃ h : φStar ∈ R.opM0.domain,
        R.opM0 ⟨φStar, h⟩ = (-ρStar : ℂ) • φStar ∧ ρStar ∈ R.setS2)) ∧
      Tendsto (fun ℓ ↦ R.embedQ (K (sub ℓ)) (truncGe (R.nRight (K (sub ℓ))) (φ (sub ℓ) : l2Seq)))
        atTop (𝓝 ψStar) ∧
      (ψStar = 0 ∨ (∃ h : ψStar ∈ R.opHO.domain,
        R.opHO ⟨ψStar, h⟩ = (-ρStar : ℂ) • ψStar ∧ ρStar ∈ R.setS1)) ∧
      ‖φStar‖ ^ 2 + ‖ψStar‖ ^ 2 = 1 := by
  obtain ⟨αL, hαL_mem, sub₀, hsub₀_mono, hαL_lim⟩ := isCompact_Icc.tendsto_subseq
    (fun p ↦ ⟨norm_nonneg _, (norm_truncLt_le _ _).trans_eq (hnorm p)⟩ :
      ∀ p, ‖truncLt (nLeft (K p)) (φ p : l2Seq)‖ ∈ Set.Icc (0 : ℝ) 1)
  obtain ⟨αR, hαR_mem, sub₁', hsub₁'_mono, hαR_lim⟩ := isCompact_Icc.tendsto_subseq
    (fun ℓ ↦ ⟨norm_nonneg _, (norm_truncGe_le _ _).trans_eq (hnorm (sub₀ ℓ))⟩ :
      ∀ ℓ, ‖truncGe (R.nRight (K (sub₀ ℓ))) (φ (sub₀ ℓ) : l2Seq)‖ ∈ Set.Icc (0 : ℝ) 1)
  let sub₁ : ℕ → ℕ := sub₀ ∘ sub₁'; have hsub₁_mono : StrictMono sub₁ := hsub₀_mono.comp hsub₁'_mono
  have hαL_lim₁ : Tendsto (fun ℓ ↦ ‖truncLt (nLeft (K (sub₁ ℓ))) (φ (sub₁ ℓ) : l2Seq)‖)
      atTop (𝓝 αL) := hαL_lim.comp hsub₁'_mono.tendsto_atTop
  have hleft : ∃ (sub₂ : ℕ → ℕ) (φStar : l2Seq), StrictMono sub₂ ∧
      Tendsto (fun ℓ ↦ truncLt (nLeft (K (sub₁ (sub₂ ℓ)))) (φ (sub₁ (sub₂ ℓ)) : l2Seq))
        atTop (𝓝 φStar) ∧
      (φStar = 0 ∨ (∃ h : φStar ∈ R.opM0.domain,
        R.opM0 ⟨φStar, h⟩ = (-ρStar : ℂ) • φStar ∧ ρStar ∈ R.setS2)) := by
    rcases eq_or_lt_of_le hαL_mem.1 with hαL0 | hαL_pos
    · exact ⟨id, 0, strictMono_id,
        tendsto_zero_iff_norm_tendsto_zero.mpr (hαL0 ▸ hαL_lim₁), Or.inl rfl⟩
    · obtain ⟨hS2, sub₂, φStar, hsub₂_mono, _, hφ_eig, _, hφ_lim⟩ :=
        R.convergenceS2_of_truncLt_pos (hK.comp hsub₁_mono.tendsto_atTop) hρ_nonneg
          (hρ.comp hsub₁_mono.tendsto_atTop) (fun ℓ ↦ φ (sub₁ ℓ)) (fun ℓ ↦ hnorm (sub₁ ℓ))
          (fun ℓ ↦ heig (sub₁ ℓ)) ⟨αL / 2, half_pos hαL_pos,
            ((hαL_lim₁.eventually (Ioi_mem_nhds (half_lt_self hαL_pos))).mono
              fun _ h ↦ h.le).frequently⟩
      exact ⟨sub₂, (φStar : l2Seq), hsub₂_mono, hφ_lim, Or.inr ⟨φStar.2, hφ_eig, hS2⟩⟩
  obtain ⟨sub₂, φStar, hsub₂_mono, hφ_lim₂, hφ_case⟩ := hleft
  let sub₁₂ : ℕ → ℕ := sub₁ ∘ sub₂
  have hsub₁₂_mono : StrictMono sub₁₂ := hsub₁_mono.comp hsub₂_mono
  have hαR_lim₂ : Tendsto (fun ℓ ↦ ‖truncGe (R.nRight (K (sub₁₂ ℓ))) (φ (sub₁₂ ℓ) : l2Seq)‖)
      atTop (𝓝 αR) := hαR_lim.comp hsub₂_mono.tendsto_atTop
  have hright : ∃ (sub₃ : ℕ → ℕ) (ψStar : l2Fun), StrictMono sub₃ ∧
      Tendsto (fun ℓ ↦ R.embedQ (K (sub₁₂ (sub₃ ℓ)))
          (truncGe (R.nRight (K (sub₁₂ (sub₃ ℓ)))) (φ (sub₁₂ (sub₃ ℓ)) : l2Seq)))
        atTop (𝓝 ψStar) ∧
      (ψStar = 0 ∨ (∃ h : ψStar ∈ R.opHO.domain,
        R.opHO ⟨ψStar, h⟩ = (-ρStar : ℂ) • ψStar ∧ ρStar ∈ R.setS1)) := by
    rcases eq_or_lt_of_le hαR_mem.1 with hαR0 | hαR_pos
    · refine ⟨id, 0, strictMono_id, tendsto_zero_iff_norm_tendsto_zero.mpr
        ((hαR0 ▸ hαR_lim₂).congr fun ℓ ↦ ((R.embedQ (K (sub₁₂ ℓ))).norm_map _).symm), Or.inl rfl⟩
    · obtain ⟨hS1, sub₃, eR, hsub₃_mono, _, heR_eig, _, hR_lim⟩ :=
        R.convergenceS1 (hK.comp hsub₁₂_mono.tendsto_atTop) hρ_nonneg
          (hρ.comp hsub₁₂_mono.tendsto_atTop) (fun ℓ ↦ φ (sub₁₂ ℓ)) (fun ℓ ↦ hnorm (sub₁₂ ℓ))
          (fun ℓ ↦ heig (sub₁₂ ℓ)) hαR_pos hαR_lim₂
      have hψ_dom : (αR : ℂ) • (eR : l2Fun) ∈ R.opHO.domain := R.opHO.domain.smul_mem _ eR.2
      refine ⟨sub₃, (αR : ℂ) • (eR : l2Fun), hsub₃_mono, hR_lim, Or.inr ⟨hψ_dom, ?_, hS1⟩⟩
      have hsub_eq : (⟨(αR : ℂ) • (eR : l2Fun), hψ_dom⟩ : R.opHO.domain) = (αR : ℂ) • eR :=
        Subtype.ext rfl
      rw [hsub_eq, LinearPMap.map_smul, heR_eig, smul_comm]
  obtain ⟨sub₃, ψStar, hsub₃_mono, hψ_lim, hψ_case⟩ := hright
  let sub : ℕ → ℕ := sub₁₂ ∘ sub₃; have hsub_mono : StrictMono sub := hsub₁₂_mono.comp hsub₃_mono
  have hφ_lim : Tendsto (fun ℓ ↦ truncLt (nLeft (K (sub ℓ))) (φ (sub ℓ) : l2Seq))
      atTop (𝓝 φStar) := hφ_lim₂.comp hsub₃_mono.tendsto_atTop
  have hmass : ‖φStar‖ ^ 2 + ‖ψStar‖ ^ 2 = 1 := by
    obtain ⟨a, ha, K₀, hmid⟩ := R.strucvp_middle_norm_sq_lt_le (by linarith : 0 < ρStar + 1)
    have hK_sub : Tendsto (K ∘ sub) atTop atTop := hK.comp hsub_mono.tendsto_atTop
    have hρ_sub : Tendsto (ρ ∘ sub) atTop (𝓝 ρStar) := hρ.comp hsub_mono.tendsto_atTop
    let mid : ℕ → ℝ := fun ℓ ↦
      ∑' n : ℕ+, if nLeft (K (sub ℓ)) ≤ (n : ℕ) ∧ (n : ℕ) < R.nRight (K (sub ℓ)) then
        ‖(φ (sub ℓ) : l2Seq) n‖ ^ 2 else 0
    have hmid_lim : Tendsto mid atTop (𝓝 0) := by
      have hbd_lim : Tendsto (fun ℓ ↦ R.xStar *
          ((K (sub ℓ) : ℝ) * Real.exp (-2 * a * (Real.log (K (sub ℓ) : ℝ)) ^ 2)))
          atTop (𝓝 0) := by
        have h1 := ((tendsto_mul_exp_neg_log_sq (by positivity : 0 < 2 * a)).comp hK_sub).const_mul
          R.xStar
        rw [mul_zero] at h1
        exact h1.congr fun _ ↦ by simp only [Function.comp_apply, show -(2 * a) = -2 * a by ring]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦
        tsum_nonneg fun _ ↦ by split_ifs <;> positivity) ?_ hbd_lim
      have hev := (hK_sub.eventually (eventually_ge_atTop K₀)).and <|
        (hρ_sub.eventually (Iio_mem_nhds (lt_add_one ρStar))).and
          (hK_sub.eventually R.eventually_nLeft_lt_nRight)
      filter_upwards [hev] with ℓ ⟨hKℓ, hρℓ, _, _, hnR_fl⟩
      dsimp only [Function.comp_apply] at hKℓ hρℓ hnR_fl
      have hnR_le : (R.nRight (K (sub ℓ)) : ℝ) ≤ (K (sub ℓ) : ℝ) * R.xStar :=
        (Nat.cast_le.mpr hnR_fl.le).trans
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) R.xStar_pos.le))
      exact ((hmid (K (sub ℓ)) hKℓ hρℓ (φ (sub ℓ)) (hnorm (sub ℓ)) (heig (sub ℓ))).trans
        (mul_le_mul_of_nonneg_right hnR_le (Real.exp_pos _).le)).trans_eq (by ring)
    have hR_sq : Tendsto (fun ℓ ↦ ‖truncGe (R.nRight (K (sub ℓ))) (φ (sub ℓ) : l2Seq)‖ ^ 2)
        atTop (𝓝 (‖ψStar‖ ^ 2)) :=
      (hψ_lim.norm.pow 2).congr fun ℓ ↦ by
        change ‖R.embedQ (K (sub ℓ)) (truncGe (R.nRight (K (sub ℓ))) (φ (sub ℓ) : l2Seq))‖ ^ 2 = _
        rw [(R.embedQ (K (sub ℓ))).norm_map]
    refine tendsto_nhds_unique
      (by simpa only [add_zero] using ((hφ_lim.norm.pow 2).add hmid_lim).add hR_sq)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hK_sub.eventually R.eventually_nLeft_lt_nRight] with ℓ ⟨_, hnLR, _⟩
    dsimp only [Function.comp_apply] at hnLR
    have hsplit := norm_sq_eq_truncLt_add_middle_add_truncGe hnLR.le (φ (sub ℓ) : l2Seq)
    rw [hnorm (sub ℓ), one_pow] at hsplit; exact hsplit
  exact ⟨sub, φStar, ψStar, hsub_mono, hφ_lim, hφ_case, hψ_lim, hψ_case, hmass⟩

/-- **Proposition `\label{decoupe}` (Section 4, lines 1087–1126)** specialized to the canonical
eigenpair $(\rho_j^{(K_p)}, \phi_j^{(K_p)})$ of $\mathcal{L}_{K_p}$. -/
theorem decoupe_phiVec (j : ℕ) {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar)) :
    ∃ (sub : ℕ → ℕ) (φStar : l2Seq) (ψStar : l2Fun),
      StrictMono sub ∧
      Tendsto (fun ℓ ↦ truncLt (nLeft (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j)) atTop (𝓝 φStar) ∧
      (φStar = 0 ∨ (∃ h : φStar ∈ R.opM0.domain,
        R.opM0 ⟨φStar, h⟩ = (-ρStar : ℂ) • φStar ∧ ρStar ∈ R.setS2)) ∧
      Tendsto (fun ℓ ↦
          R.embedQ (K (sub ℓ)) (truncGe (R.nRight (K (sub ℓ))) (R.phiVec (K (sub ℓ)) j)))
        atTop (𝓝 ψStar) ∧
      (ψStar = 0 ∨ (∃ h : ψStar ∈ R.opHO.domain,
        R.opHO ⟨ψStar, h⟩ = (-ρStar : ℂ) • ψStar ∧ ρStar ∈ R.setS1)) ∧
      ‖φStar‖ ^ 2 + ‖ψStar‖ ^ 2 = 1 :=
  R.decoupe hK (ge_of_tendsto' hρ fun p ↦ (R.rhoSeq_pos (K p) j).le) hρ
    (fun p ↦ ⟨R.phiVec (K p) j, R.phiVec_mem_calLK_domain (K p) j⟩)
    (fun p ↦ R.norm_phiVec (K p) j)
    (fun p ↦ by simpa only [Complex.ofReal_neg] using R.calLK_phiVec (K p) j)

/-- Any limit point of $(\rho_j^{(K_p)})_p$ along a diverging sequence $K_p \to \infty$ belongs to
$S_1 \cup S_2$. -/
theorem mem_union_of_tendsto_rhoSeq (j : ℕ) {K : ℕ → ℕ+} (hK : Tendsto K atTop atTop)
    {ρStar : ℝ} (hρ : Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρStar)) :
    ρStar ∈ R.setS1 ∪ R.setS2 := by
  obtain ⟨_, φStar, ψStar, _, _, hφ_case, _, hψ_case, hmass⟩ := R.decoupe_phiVec j hK hρ
  rcases hφ_case with rfl | ⟨_, _, hS2⟩
  · rcases hψ_case with rfl | ⟨_, _, hS1⟩
    · simp at hmass
    · exact Or.inl hS1
  · exact Or.inr hS2

/-- First inclusion of Theorem `\label{prsquelafin}` (Section 3.3, line 784): every spectral
accumulation point lies in $S_1 \cup S_2$, i.e. $G \subseteq S_1 \cup S_2$. -/
theorem accSpectrumSet_subset_union : R.accSpectrumSet ⊆ R.setS1 ∪ R.setS2 := by
  intro ρStar hρ
  obtain ⟨j, K, hmono, htend⟩ := R.mem_accSpectrumSet_iff_subseq.mp hρ
  exact R.mem_union_of_tendsto_rhoSeq j (tendsto_strictMono_pnat_atTop hmono) htend

end Decoupe

end BirthDeathRates

end Papers.arxiv_2204_10748

end
