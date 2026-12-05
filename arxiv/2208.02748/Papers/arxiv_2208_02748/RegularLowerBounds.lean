module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter Györgyi, Tamás Kis, Tímea Tamási, "An
   online joint replenishment problem combined with single machine scheduling",
   arXiv:2208.02748 (v1), https://arxiv.org/abs/2208.02748v1, DOI:
   https://doi.org/10.1007/s10878-023-01064-z. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2208_02748.Defs
public import Papers.arxiv_2208_02748.OfflineOptimum
public import Papers.arxiv_2208_02748.RegularApproxBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Lower Bounds on `p`-Regular Inputs (`arXiv:2208.02748`)

Formalization of Section 6 (`thm:neg_res`) of Györgyi, Kis, and Tamási,
*An online joint replenishment problem combined with single machine scheduling*
(`arXiv:2208.02748v1`).

## Main declarations

- `no_1015_competitive_regularInput_at_one`: no causal deterministic online algorithm at `K = 1`
  is `1.015`-competitive on `{R_n | n > n₀}`.
- `no_1015_competitive_regularInput`: no `run : ℤ → Input → Solution` is `1.015`-competitive on
  `{R_n | n > n₀}`.
- `onlineAlgorithm_not_1015_competitive_regularInput` and `onlineAlgorithm_not_1015_competitive`:
  corollaries for `OnlineAlgorithm`.

## Source correspondence

- `no_1015_competitive_regularInput_at_one`, `no_1015_competitive_regularInput`,
  `onlineAlgorithm_not_1015_competitive_regularInput`, and `onlineAlgorithm_not_1015_competitive`:
  Section 6, `\label{thm:neg_res}`.

## Formalization notes

- **`\label{thm:neg_res}` (`arXiv:2208.02748v1`, Section 6)**: The compiled proof assumes that
  some `n₁ > n₀` triggers a `2k`-th replenishment at `(n₁ - 1) * p` independently of whether
  subsequent jobs arrive, which fails for general causal online algorithms. The theorem remains
  true and is proved directly via causal agreement up to `((m₁ - 1) * p - 1)`, dropping every
  second prefix replenishment on `R_{9 m₁}`.
-/

public section

namespace Papers.arxiv_2208_02748

private lemma approx_regularInput_bounds {n : ℕ} {p : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {sol : Solution} (hfeas : sol.IsFeasible (regularInput n p hn hp))
    (happrox : (sol.cost (regularInput n p hn hp) 1 : ℝ) ≤
      (203 / 200 : ℝ) * ((regularInput n p hn hp).optCost 1 : ℝ))
    (hS : 30000 * (p : ℝ) ≤ Real.sqrt ((n : ℝ) * (p : ℝ))) :
    (84 / 100 : ℝ) * Real.sqrt ((n : ℝ) * (p : ℝ)) ≤ (sol.numReplenishments : ℝ) ∧
      (sol.numReplenishments : ℝ) ≤ (1191 / 1000 : ℝ) * Real.sqrt ((n : ℝ) * (p : ℝ)) := by
  let S := Real.sqrt ((n : ℝ) * (p : ℝ))
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hS_pos : 0 < S := by dsimp [S]; linarith
  have hq : 1 ≤ sol.numReplenishments := sol.one_le_numReplenishments
  have hqR : (0 : ℝ) < sol.numReplenishments := by exact_mod_cast hq
  have hopt_up := optCost_regularInput_le_two_sqrt_add hn hp (K := 1) le_rfl
  have hopt_up' : ((regularInput n p hn hp).optCost 1 : ℝ) ≤ 2 * S + 2 := by
    have hmul : (n : ℝ) * (p : ℝ) * ((1 : ℤ) : ℝ) = (n : ℝ) * (p : ℝ) := by simp
    rw [hmul] at hopt_up
    have : ((1 : ℤ) : ℝ) + 1 = 2 := by norm_num
    dsimp [S]; linarith
  have hcost_up : (sol.cost (regularInput n p hn hp) 1 : ℝ) ≤
      (203 / 100 : ℝ) * S + 203 / 100 := by
    nlinarith [mul_le_mul_of_nonneg_left hopt_up' (by norm_num : (0 : ℝ) ≤ 203 / 200)]
  have hcost_low : (1 : ℝ) * (sol.numReplenishments : ℝ) +
      ((ceilDivPos n sol.numReplenishments : ℝ) - 1) * (p : ℝ) + 1 ≤
      (sol.cost (regularInput n p hn hp) 1 : ℝ) := by
    exact_mod_cast cost_ge_ceil_div_regularInput hn hp hfeas 1
  have hceil := div_le_ceilDivPos (n := n) hq
  have hp_le : ((n : ℝ) / (sol.numReplenishments : ℝ) - 1) * (p : ℝ) ≤
      ((ceilDivPos n sol.numReplenishments : ℝ) - 1) * (p : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsum_le : (sol.numReplenishments : ℝ) +
      (n : ℝ) * (p : ℝ) / (sol.numReplenishments : ℝ) ≤
      (203 / 100 : ℝ) * S + (p : ℝ) + 103 / 100 := by
    have hsub : ((n : ℝ) / (sol.numReplenishments : ℝ) - 1) * (p : ℝ) =
        (n : ℝ) * (p : ℝ) / (sol.numReplenishments : ℝ) - (p : ℝ) := by ring
    linarith
  have hS_sq : S ^ 2 = (n : ℝ) * (p : ℝ) := Real.sq_sqrt (by positivity)
  let X : ℝ := (sol.numReplenishments : ℝ) / S
  have hX_pos : 0 < X := div_pos hqR hS_pos
  have hX_sum : X + 1 / X ≤ 20301 / 10000 := by
    have hdiv : X + 1 / X = ((sol.numReplenishments : ℝ) +
        (n : ℝ) * (p : ℝ) / (sol.numReplenishments : ℝ)) / S := by
      dsimp [X]; rw [← hS_sq]; field_simp [hS_pos.ne', hqR.ne']
    have hrem : ((p : ℝ) + 103 / 100) / S ≤ 1 / 10000 := by
      rw [div_le_iff₀ hS_pos]; nlinarith
    rw [hdiv]
    calc ((sol.numReplenishments : ℝ) + (n : ℝ) * (p : ℝ) / (sol.numReplenishments : ℝ)) / S
        ≤ ((203 / 100 : ℝ) * S + ((p : ℝ) + 103 / 100)) / S :=
          div_le_div_of_nonneg_right (by linarith) hS_pos.le
      _ = 203 / 100 + ((p : ℝ) + 103 / 100) / S := by field_simp [hS_pos.ne']
      _ ≤ 203 / 100 + 1 / 10000 := by linarith
      _ = 20301 / 10000 := by norm_num
  have hquad : X ^ 2 + 1 ≤ (20301 / 10000 : ℝ) * X := by
    have h1 := mul_le_mul_of_nonneg_right hX_sum hX_pos.le
    have h2 : (X + 1 / X) * X = X ^ 2 + 1 := by field_simp [hX_pos.ne']
    linarith
  have hsq_lt : (X - 20301 / 20000) ^ 2 < (3500 / 20000 : ℝ) ^ 2 := by
    have hring : (X - 20301 / 20000 : ℝ) ^ 2 =
        X ^ 2 - (20301 / 10000 : ℝ) * X + (20301 / 20000 : ℝ) ^ 2 := by ring
    linarith [show (20301 / 20000 : ℝ) ^ 2 - 1 < (3500 / 20000 : ℝ) ^ 2 by norm_num]
  have habs := abs_lt_of_sq_lt_sq' hsq_lt (by norm_num)
  have hX_low : (84 / 100 : ℝ) ≤ X := by linarith [habs.1]
  have hX_high : X ≤ 1191 / 1000 := by linarith [habs.2]
  exact ⟨(le_div_iff₀ hS_pos).mp hX_low, (div_le_iff₀ hS_pos).mp hX_high⟩

private lemma agreesUpTo_regularInput {m₁ n₂ : ℕ} {p : ℤ}
    (hm₁ : 1 ≤ m₁) (hp : 1 ≤ p) (hlt : m₁ < n₂) :
    let R₁ := regularInput m₁ p hm₁ hp
    let R₂ := regularInput n₂ p (by omega) hp
    AgreesUpTo (((m₁ : ℤ) - 1) * p - 1) R₁ R₂ := by
  intro R₁ R₂
  let t₀ : ℤ := ((m₁ : ℤ) - 1) * p - 1
  refine ⟨?_, ?_⟩
  · ext r; simp only [Finset.mem_filter, R₁, R₂, mem_regularInput_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨k, hk, rfl⟩, hle⟩; exact ⟨⟨k, by omega, rfl⟩, hle⟩
    · rintro ⟨⟨k, _, rfl⟩, hle⟩
      have hk1 : (k : ℤ) * p < ((m₁ : ℤ) - 1) * p := by
        change (k : ℤ) * p ≤ ((m₁ : ℤ) - 1) * p - 1 at hle; omega
      have hkm : k < m₁ := by
        by_contra hnot
        have : ((m₁ : ℤ) - 1) * p ≤ (k : ℤ) * p :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      exact ⟨⟨k, hkm, rfl⟩, hle⟩
  · have hmax₁ : ¬ R₁.maxReleaseDate ≤ t₀ := by
      rw [maxReleaseDate_regularInput]; dsimp [t₀]; omega
    have hmax₂ : ¬ R₂.maxReleaseDate ≤ t₀ := by
      rw [maxReleaseDate_regularInput]; dsimp [t₀]
      have hle : ((m₁ : ℤ) - 1) * p ≤ ((n₂ : ℤ) - 1) * p :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    exact iff_of_false hmax₁ hmax₂

private lemma pre_replenishments_card_lower {p : ℤ} (hp : 1 ≤ p) {m₁ n₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hlt : m₁ < n₂) (run : Input → Solution) (C : Set Input)
    (honline : IsOnlineOn C (fun _ I ↦ run I))
    (hR₁_mem : regularInput m₁ p hm₁ hp ∈ C)
    (hR₂_mem : regularInput n₂ p (by omega) hp ∈ C)
    (hS : 30000 * (p : ℝ) ≤ Real.sqrt ((m₁ : ℝ) * (p : ℝ)))
    (hF₁ : ((run (regularInput m₁ p hm₁ hp)).maxFlowTime (regularInput m₁ p hm₁ hp) : ℝ) ≤
      (119 / 100 : ℝ) * Real.sqrt ((m₁ : ℝ) * (p : ℝ)) + 203 / 100) :
    let t₀ : ℤ := ((m₁ : ℤ) - 1) * p - 1
    let Q_pre := (run (regularInput n₂ p (by omega) hp)).replenishments.filter
      (fun τ ↦ 0 ≤ τ ∧ τ ≤ t₀)
    (83 / 100 : ℝ) * Real.sqrt ((m₁ : ℝ) * (p : ℝ)) ≤ (Q_pre.card : ℝ) := by
  classical
  intro t₀ Q_pre
  let R₁ := regularInput m₁ p hm₁ hp
  let R₂ := regularInput n₂ p (by omega) hp
  let sol₁ := run R₁
  let F₁ : ℤ := sol₁.maxFlowTime R₁
  have hfeas₁ : sol₁.IsFeasible R₁ := honline.isFeasible (K := 1) le_rfl hR₁_mem
  have hag := agreesUpTo_regularInput hm₁ hp hlt
  let S₁ := Real.sqrt ((m₁ : ℝ) * (p : ℝ))
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hS₁_sq : S₁ ^ 2 = (m₁ : ℝ) * (p : ℝ) := Real.sq_sqrt (by positivity)
  let B : ℤ := t₀ - F₁
  have hB_pos : 0 ≤ B := by
    have hBR : (B : ℝ) = S₁ ^ 2 - (p : ℝ) - 1 - (F₁ : ℝ) := by
      dsimp [B, t₀]; push_cast; rw [hS₁_sq]; ring
    have : 0 ≤ (B : ℝ) := by nlinarith [show 30000 * (p : ℝ) ≤ S₁ from hS]
    exact_mod_cast this
  let A : Finset ℤ := R₁.jobs.filter (· ≤ B)
  let M : ℕ := B.toNat / p.toNat + 1
  have hM_le_A : M ≤ A.card := by
    have hsub : (Finset.range M).image (fun j : ℕ ↦ (j : ℤ) * p) ⊆ A := by
      intro r hr; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have hj_le : j ≤ B.toNat / p.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmul_le : j * p.toNat ≤ B.toNat :=
        le_trans (Nat.mul_le_mul_right _ hj_le) (Nat.div_mul_le_self _ _)
      have hp_to : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
      have hB_to : (B.toNat : ℤ) = B := Int.toNat_of_nonneg hB_pos
      have hjp_le : (j : ℤ) * p ≤ B := by
        rw [← hp_to, ← hB_to]; exact_mod_cast hmul_le
      have hF₁_pos : 1 ≤ F₁ := Solution.one_le_maxFlowTime hfeas₁
      have hj_lt : j < m₁ := by
        by_contra hnot
        have : (m₁ : ℤ) * p ≤ (j : ℤ) * p :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        dsimp [B, t₀] at hjp_le; nlinarith
      exact Finset.mem_filter.mpr ⟨(mem_regularInput_iff m₁ p hm₁ hp).mpr ⟨j, hj_lt, rfl⟩, hjp_le⟩
    have hinj : Function.Injective (fun j : ℕ ↦ (j : ℤ) * p) := fun a b hab ↦
      Nat.cast_injective (mul_right_cancel₀ (by omega : p ≠ 0) hab)
    calc M = (Finset.range M).card := (Finset.card_range M).symm
      _ = ((Finset.range M).image (fun j : ℕ ↦ (j : ℤ) * p)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ A.card := Finset.card_le_card hsub
  have hB_lt_Mp : (B : ℝ) < (A.card : ℝ) * (p : ℝ) := by
    have hnat : B.toNat < M * p.toNat := by
      rw [mul_comm M]; exact Nat.lt_mul_div_succ B.toNat (by omega : 0 < p.toNat)
    have hB_to : (B.toNat : ℤ) = B := Int.toNat_of_nonneg hB_pos
    have hp_to : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
    have hltR : (B : ℝ) < (M : ℝ) * (p : ℝ) := by
      have hZ : B < (M : ℤ) * p := by rw [← hB_to, ← hp_to]; exact_mod_cast hnat
      exact_mod_cast hZ
    have hMA : (M : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hM_le_A
    nlinarith
  have hcov_pre : ∀ r ∈ A, ∃ τ ∈ Q_pre, r ≤ τ ∧ τ ≤ sol₁.startTime r := by
    intro r hr; rw [Finset.mem_filter] at hr
    obtain ⟨τ, hτ₁, hrτ, hτs⟩ := (Solution.isFeasible_iff sol₁ R₁).mp hfeas₁ |>.1 r hr.1
    have hr_nn : 0 ≤ r := isNonneg_regularInput m₁ p hm₁ hp r hr.1
    have hflow_le : sol₁.flowTime r ≤ F₁ := sol₁.flowTime_le_maxFlowTime hr.1
    have hst_le : sol₁.startTime r ≤ t₀ := by
      rw [Solution.flowTime_eq] at hflow_le; dsimp [B] at hr; omega
    have hτ₂ : τ ∈ (run R₂).replenishments :=
      honline.mem_replenishments_of_le (K := 1) le_rfl hR₁_mem hR₂_mem hag hτ₁
        (le_trans hτs hst_le)
    exact ⟨τ, Finset.mem_filter.mpr ⟨hτ₂, le_trans hr_nn hrτ, le_trans hτs hst_le⟩, hrτ, hτs⟩
  let pick : ℤ → ℤ := fun r ↦ if hr : r ∈ A then Classical.choose (hcov_pre r hr) else 0
  have hpick_spec {r : ℤ} (hr : r ∈ A) :
      pick r ∈ Q_pre ∧ r ≤ pick r ∧ pick r ≤ sol₁.startTime r := by
    dsimp [pick]; rw [dite_eq_left hr]; exact Classical.choose_spec (hcov_pre r hr)
  have hsum_eq : ∑ τ ∈ Q_pre, (A.filter (fun r ↦ pick r = τ)).card = A.card := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter A Q_pre pick
    rwa [Finset.filter_true_of_mem fun r hr ↦ (hpick_spec hr).1] at h1
  have hfiber_le : ∀ τ ∈ Q_pre,
      ((A.filter (fun r ↦ pick r = τ)).card : ℝ) * (p : ℝ) ≤ (F₁ : ℝ) + (p : ℝ) - 1 := by
    intro τ _
    have hsub_R₁ : A.filter (fun r ↦ pick r = τ) ⊆ R₁.jobs :=
      (Finset.filter_subset (fun r ↦ pick r = τ) A).trans (Finset.filter_subset (· ≤ B) R₁.jobs)
    have hle := flowTime_ge_of_replenishment_regularInput hm₁ hp hfeas₁ hsub_R₁ le_rfl
      (fun r hr ↦ by
        rw [Finset.mem_filter] at hr; exact hr.2 ▸ (hpick_spec hr.1).2)
    have hleR : (((A.filter (fun r ↦ pick r = τ)).card : ℝ) - 1) * (p : ℝ) + 1 ≤ (F₁ : ℝ) := by
      exact_mod_cast hle
    linarith
  have hA_bound : (A.card : ℝ) * (p : ℝ) ≤ (Q_pre.card : ℝ) * ((F₁ : ℝ) + (p : ℝ) - 1) := by
    have hsumR' : (A.card : ℝ) = ∑ τ ∈ Q_pre, ((A.filter (fun r ↦ pick r = τ)).card : ℝ) := by
      exact_mod_cast hsum_eq.symm
    have hsumR : (A.card : ℝ) * (p : ℝ) =
        ∑ τ ∈ Q_pre, ((A.filter (fun r ↦ pick r = τ)).card : ℝ) * (p : ℝ) := by
      rw [hsumR', Finset.sum_mul]
    rw [hsumR]
    calc ∑ τ ∈ Q_pre, ((A.filter (fun r ↦ pick r = τ)).card : ℝ) * (p : ℝ)
        ≤ ∑ _τ ∈ Q_pre, ((F₁ : ℝ) + (p : ℝ) - 1) := Finset.sum_le_sum hfiber_le
      _ = (Q_pre.card : ℝ) * ((F₁ : ℝ) + (p : ℝ) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hF₁_pos : 1 ≤ F₁ := Solution.one_le_maxFlowTime hfeas₁
  have hFp_pos : (0 : ℝ) < (F₁ : ℝ) + (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ F₁ := by exact_mod_cast hF₁_pos
    linarith
  have hprod_le : (83 / 100 : ℝ) * S₁ * ((F₁ : ℝ) + (p : ℝ) - 1) ≤ (B : ℝ) := by
    have hBR : (B : ℝ) = S₁ ^ 2 - (p : ℝ) - 1 - (F₁ : ℝ) := by
      dsimp [B, t₀]; push_cast; rw [hS₁_sq]; ring
    nlinarith [show 30000 * (p : ℝ) ≤ S₁ from hS,
      mul_le_mul_of_nonneg_left hF₁ (by positivity : (0 : ℝ) ≤ (83 / 100 : ℝ) * S₁)]
  nlinarith [show (83 / 100 : ℝ) * S₁ * ((F₁ : ℝ) + (p : ℝ) - 1) <
      (Q_pre.card : ℝ) * ((F₁ : ℝ) + (p : ℝ) - 1) by linarith]

private lemma dropped_replenishments_maxFlowTime_le {p : ℤ} (hp : 1 ≤ p) {m₁ n₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hlt : m₁ < n₂) (run : Input → Solution) (C : Set Input)
    (honline : IsOnlineOn C (fun _ I ↦ run I))
    (hR₁_mem : regularInput m₁ p hm₁ hp ∈ C)
    (hR₂_mem : regularInput n₂ p (by omega) hp ∈ C) :
    let R₁ := regularInput m₁ p hm₁ hp
    let R₂ := regularInput n₂ p (by omega) hp
    let F₁ := (run R₁).maxFlowTime R₁
    let F₂ := (run R₂).maxFlowTime R₂
    let t₀ : ℤ := ((m₁ : ℤ) - 1) * p - 1
    let Q₂ := (run R₂).replenishments
    let Q_pre := Q₂.filter (fun τ ↦ 0 ≤ τ ∧ τ ≤ t₀)
    ∃ (Q' : Finset ℤ) (hQ' : Q'.Nonempty),
      Q'.card + Q_pre.card / 2 = Q₂.card ∧
      (greedySchedule R₂ Q' hQ').IsFeasible R₂ ∧
      (greedySchedule R₂ Q' hQ').maxFlowTime R₂ ≤ max F₂ (2 * F₁ + p - 1) := by
  intro R₁ R₂ F₁ F₂ t₀ Q₂ Q_pre
  let q_pre := Q_pre.card
  let k := q_pre / 2
  let τ : Fin q_pre → ℤ := Q_pre.orderEmbOfFin rfl
  let dropped := (Finset.univ : Finset (Fin k)).image (fun i ↦ τ ⟨2 * i.1, by omega⟩)
  let Q' := Q₂ \ dropped
  have hfeas₁ : (run R₁).IsFeasible R₁ := honline.isFeasible (K := 1) le_rfl hR₁_mem
  have hfeas₂ : (run R₂).IsFeasible R₂ := honline.isFeasible (K := 1) le_rfl hR₂_mem
  have hag := agreesUpTo_regularInput hm₁ hp hlt
  have hτ_pre : ∀ i : Fin q_pre, τ i ∈ Q_pre := fun i ↦ Finset.orderEmbOfFin_mem Q_pre rfl i
  have hτ_mono : StrictMono τ := (Q_pre.orderEmbOfFin rfl).strictMono
  have hdrop_sub : dropped ⊆ Q₂ := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hτ_pre ⟨2 * i.1, by omega⟩)).1
  have hdrop_card : dropped.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val (hτ_mono.injective h); dsimp at this; omega)),
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨τ_max, hτ_max_mem, hτ_max_ge, _⟩ :=
    (Solution.isFeasible_iff (run R₂) R₂).mp hfeas₂ |>.1 R₂.maxReleaseDate R₂.maxReleaseDate_mem
  have hτ_max_gt : t₀ < τ_max := by
    rw [maxReleaseDate_regularInput] at hτ_max_ge
    have : ((m₁ : ℤ) - 1) * p ≤ ((n₂ : ℤ) - 1) * p :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    dsimp [t₀]; omega
  have hτ_max_Q' : τ_max ∈ Q' := Finset.mem_sdiff.mpr ⟨hτ_max_mem, fun hmem ↦ by
    obtain ⟨i, _, hτeq⟩ := Finset.mem_image.mp hmem
    have hle : τ ⟨2 * i.1, by omega⟩ ≤ t₀ :=
      (Finset.mem_filter.mp (hτ_pre ⟨2 * i.1, by omega⟩)).2.2
    rw [hτeq] at hle; omega⟩
  have hQ'_ne : Q'.Nonempty := ⟨τ_max, hτ_max_Q'⟩
  have hcov' : ∀ r ∈ R₂.jobs, ∃ t ∈ Q', r ≤ t := fun r hr ↦
    ⟨τ_max, hτ_max_Q', le_trans (R₂.le_maxReleaseDate hr) hτ_max_ge⟩
  let sol' := greedySchedule R₂ Q' hQ'_ne
  have hg_feas : sol'.IsFeasible R₂ := greedySchedule_isFeasible R₂ Q' hQ'_ne hcov'
  have hnext_bound : ∀ r ∈ R₂.jobs,
      nextReplenishment Q' r + 1 - r ≤ max F₂ (2 * F₁ + p - 1) := by
    intro r hr
    obtain ⟨τ₀, hτ₀, hrτ₀, hτ₀s⟩ := (Solution.isFeasible_iff (run R₂) R₂).mp hfeas₂ |>.1 r hr
    let τs := nextReplenishment Q₂ r
    have hτs_mem : τs ∈ Q₂ := nextReplenishment_mem ⟨τ₀, hτ₀, hrτ₀⟩
    have hr_le_τs : r ≤ τs := le_nextReplenishment Q₂ r
    have hτs_le_s : τs ≤ (run R₂).startTime r :=
      le_trans (nextReplenishment_le hτ₀ hrτ₀) hτ₀s
    by_cases hdrop : τs ∈ dropped
    · obtain ⟨i, _, hτs_eq⟩ := Finset.mem_image.mp hdrop
      have hik : i.1 < k := i.2
      have h2i : 2 * i.1 < q_pre := by omega
      have h2i1 : 2 * i.1 + 1 < q_pre := by omega
      let τn := τ ⟨2 * i.1 + 1, h2i1⟩
      have hτn_pre : τn ∈ Q_pre := hτ_pre ⟨2 * i.1 + 1, h2i1⟩
      have hτn_Q₂ : τn ∈ Q₂ := (Finset.mem_filter.mp hτn_pre).1
      have hτn_not_drop : τn ∉ dropped := fun hmem ↦ by
        obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hmem
        have hidx := congrArg Fin.val (hτ_mono.injective heq); dsimp at hidx; omega
      have hτn_Q' : τn ∈ Q' := Finset.mem_sdiff.mpr ⟨hτn_Q₂, hτn_not_drop⟩
      have hτs_lt_τn : τs < τn := by
        rw [← hτs_eq]; exact hτ_mono (Fin.mk_lt_mk.mpr (by omega))
      have hnext'_le : nextReplenishment Q' r ≤ τn :=
        nextReplenishment_le hτn_Q' (le_trans hr_le_τs hτs_lt_τn.le)
      have hτs_pre : τs ∈ Q_pre := hτs_eq ▸ hτ_pre ⟨2 * i.1, h2i⟩
      have hτs_bounds := (Finset.mem_filter.mp hτs_pre).2
      have hτn_bounds := (Finset.mem_filter.mp hτn_pre).2
      have hr_R₁ : r ∈ R₁.jobs := (hag.mem_iff_of_le (le_trans hr_le_τs hτs_bounds.2)).mpr hr
      obtain ⟨τ₁, hτ₁_Q₁, hrτ₁, hτ₁s⟩ :=
        (Solution.isFeasible_iff (run R₁) R₁).mp hfeas₁ |>.1 r hr_R₁
      have hτs_le_τ₁ : τs ≤ τ₁ := by
        by_contra hlt
        have hτ₁_t₀ : τ₁ ≤ t₀ := le_trans (not_le.mp hlt).le hτs_bounds.2
        have hτ₁_Q₂ : τ₁ ∈ Q₂ :=
          honline.mem_replenishments_of_le (K := 1) le_rfl hR₁_mem hR₂_mem hag hτ₁_Q₁ hτ₁_t₀
        exact absurd (nextReplenishment_le hτ₁_Q₂ hrτ₁) hlt
      have hpart1 : τs + 1 - r ≤ F₁ := by
        have hfl := (run R₁).flowTime_le_maxFlowTime hr_R₁
        rw [Solution.flowTime_eq] at hfl; dsimp [F₁]; omega
      have hpart2 : τn - τs ≤ F₁ + p - 1 := by
        by_cases hgap : τn - τs ≤ p - 1
        · have hF₁_pos : 1 ≤ F₁ := Solution.one_le_maxFlowTime hfeas₁; omega
        · have hp_le : p ≤ τn - τs := by omega
          let j₁ : ℕ := τs.toNat / p.toNat + 1
          have hτs_to : (τs.toNat : ℤ) = τs := Int.toNat_of_nonneg hτs_bounds.1
          have hp_to : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
          have hτs_lt_r₁ : τs < (j₁ : ℤ) * p := by
            have hnat := Nat.lt_mul_div_succ τs.toNat (by omega : 0 < p.toNat)
            rw [mul_comm] at hnat
            rw [← hτs_to, ← hp_to]; exact_mod_cast hnat
          have hr₁_le_add : (j₁ : ℤ) * p ≤ τs + p := by
            have hnat := Nat.div_mul_le_self τs.toNat p.toNat
            have hZ : ((τs.toNat / p.toNat : ℕ) : ℤ) * p ≤ τs := by
              rw [← hτs_to, ← hp_to]; exact_mod_cast hnat
            have hmul : (j₁ : ℤ) * p = ((τs.toNat / p.toNat : ℕ) : ℤ) * p + p := by
              dsimp [j₁]; ring
            omega
          have hj₁_lt : j₁ < m₁ := by
            by_contra hnot
            have : (m₁ : ℤ) * p ≤ (j₁ : ℤ) * p :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            have : (j₁ : ℤ) * p ≤ t₀ := le_trans hr₁_le_add (le_trans (by omega) hτn_bounds.2)
            dsimp [t₀] at this; nlinarith
          let r₁ : ℤ := (j₁ : ℤ) * p
          have hr₁_R₁ : r₁ ∈ R₁.jobs := (mem_regularInput_iff m₁ p hm₁ hp).mpr ⟨j₁, hj₁_lt, rfl⟩
          obtain ⟨τ', hτ'_Q₁, hr₁τ', hτ's⟩ :=
            (Solution.isFeasible_iff (run R₁) R₁).mp hfeas₁ |>.1 r₁ hr₁_R₁
          have hτn_le_τ' : τn ≤ τ' := by
            by_contra hlt
            have hτ'_t₀ : τ' ≤ t₀ := le_trans (not_le.mp hlt).le hτn_bounds.2
            have hτ'_nn : 0 ≤ τ' := by
              have : 0 ≤ r₁ := by positivity
              omega
            have hτ'_Q₂ : τ' ∈ Q₂ :=
              honline.mem_replenishments_of_le (K := 1) le_rfl hR₁_mem hR₂_mem hag hτ'_Q₁ hτ'_t₀
            have hτ'_pre : τ' ∈ Q_pre := Finset.mem_filter.mpr ⟨hτ'_Q₂, hτ'_nn, hτ'_t₀⟩
            have hτ'_range : τ' ∈ Set.range τ := by
              rw [Finset.range_orderEmbOfFin Q_pre rfl]; exact hτ'_pre
            obtain ⟨m, hm_eq⟩ := hτ'_range
            have hm_gt : (⟨2 * i.1, h2i⟩ : Fin q_pre) < m :=
              hτ_mono.lt_iff_lt.mp (by rw [hm_eq, hτs_eq]; omega)
            have hm_lt : m < (⟨2 * i.1 + 1, h2i1⟩ : Fin q_pre) :=
              hτ_mono.lt_iff_lt.mp (by rw [hm_eq]; exact not_le.mp hlt)
            have h1 : 2 * i.1 < m.1 := hm_gt
            have h2 : m.1 < 2 * i.1 + 1 := hm_lt
            omega
          have hfl₁ := (run R₁).flowTime_le_maxFlowTime hr₁_R₁
          rw [Solution.flowTime_eq] at hfl₁; dsimp [F₁] at *; omega
      exact le_trans (by omega : nextReplenishment Q' r + 1 - r ≤ 2 * F₁ + p - 1)
        (le_max_right _ _)
    · have hτs_Q' : τs ∈ Q' := Finset.mem_sdiff.mpr ⟨hτs_mem, hdrop⟩
      have hnext'_le : nextReplenishment Q' r ≤ τs := nextReplenishment_le hτs_Q' hr_le_τs
      have hfl := (run R₂).flowTime_le_maxFlowTime hr
      rw [Solution.flowTime_eq] at hfl; dsimp [F₂]
      exact le_trans (by omega : nextReplenishment Q' r + 1 - r ≤ F₂) (le_max_left _ _)
  obtain ⟨r₀, hr₀, hflow₀, _, hidle₀⟩ :=
    greedySchedule_maxFlowTime_attained_at_replenishment R₂ Q' hQ'_ne hcov'
  obtain ⟨i₀, hi₀⟩ := R₂.exists_releaseDate_eq hr₀
  have hst₀ : sol'.startTime r₀ = nextReplenishment Q' r₀ := by
    rw [← hi₀]; rcases i₀ with ⟨j, hj⟩
    cases j with
    | zero => exact greedySchedule_startTime_zero R₂ Q' hQ'_ne
    | succ j =>
      have hsucc := greedySchedule_startTime_succ R₂ Q' hQ'_ne j hj
      have hprev_ne := hidle₀ (R₂.releaseDate ⟨j, Nat.lt_of_succ_lt hj⟩) (R₂.releaseDate_mem _)
      rw [Solution.completionTime_def, ← hi₀] at hprev_ne
      rcases max_choice
          (sol'.startTime (R₂.releaseDate ⟨j, Nat.lt_of_succ_lt hj⟩) + 1)
          (nextReplenishment Q' (R₂.releaseDate ⟨j + 1, hj⟩)) with hmax | hmax
      · exact absurd (hsucc.trans hmax).symm hprev_ne
      · exact hsucc.trans hmax
  refine ⟨Q', hQ'_ne, ?_, hg_feas, ?_⟩
  · have hsum := Finset.card_sdiff_add_card_eq_card hdrop_sub
    dsimp [Q'] at hsum ⊢; omega
  · rw [← hflow₀, Solution.flowTime_eq, hst₀]
    exact hnext_bound r₀ hr₀

/-- No causal deterministic online algorithm restricted to `p`-regular inputs `R_n` with `n > n₀`
can be `1.015`-competitive even when `K = 1`. -/
theorem no_1015_competitive_regularInput_at_one {p : ℤ} (hp : 1 ≤ p) (n₀ : ℕ)
    (run : Input → Solution) :
    IsOnlineOn
        {I : Input | ∃ (n : ℕ) (hn : 1 ≤ n), n₀ < n ∧ I = regularInput n p hn hp}
        (fun _ I ↦ run I) →
      ¬ ∀ ⦃I : Input⦄,
        I ∈ {I : Input | ∃ (n : ℕ) (hn : 1 ≤ n), n₀ < n ∧ I = regularInput n p hn hp} →
        ((run I).cost I 1 : ℝ) ≤ (1.015 : ℝ) * (I.optCost 1 : ℝ) := by
  intro honline hcomp
  let m₁ : ℕ := max (n₀ + 1) (900000000 * p.toNat)
  let n₂ : ℕ := 9 * m₁
  have hp_to : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
  have hm₁_ge : 900000000 * p.toNat ≤ m₁ := le_max_right _ _
  have hm₁ : 1 ≤ m₁ := by
    have : 1 ≤ p.toNat := by omega
    omega
  have hn₀_m₁ : n₀ < m₁ := lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_left _ _)
  have hn₂ : 1 ≤ n₂ := by omega
  have hn₀_n₂ : n₀ < n₂ := by omega
  have hlt : m₁ < n₂ := by omega
  let R₁ := regularInput m₁ p hm₁ hp
  let R₂ := regularInput n₂ p hn₂ hp
  let C := {I : Input | ∃ (n : ℕ) (hn : 1 ≤ n), n₀ < n ∧ I = regularInput n p hn hp}
  have hR₁_mem : R₁ ∈ C := ⟨m₁, hm₁, hn₀_m₁, rfl⟩
  have hR₂_mem : R₂ ∈ C := ⟨n₂, hn₂, hn₀_n₂, rfl⟩
  have hfeas₁ : (run R₁).IsFeasible R₁ := honline.isFeasible (K := 1) le_rfl hR₁_mem
  have hfeas₂ : (run R₂).IsFeasible R₂ := honline.isFeasible (K := 1) le_rfl hR₂_mem
  have hc_eq : (1.015 : ℝ) = 203 / 200 := by norm_num
  have happrox₁ : ((run R₁).cost R₁ 1 : ℝ) ≤ (203 / 200 : ℝ) * (R₁.optCost 1 : ℝ) := by
    simpa [hc_eq] using hcomp hR₁_mem
  have happrox₂ : ((run R₂).cost R₂ 1 : ℝ) ≤ (203 / 200 : ℝ) * (R₂.optCost 1 : ℝ) := by
    simpa [hc_eq] using hcomp hR₂_mem
  let S₁ := Real.sqrt ((m₁ : ℝ) * (p : ℝ))
  let S₂ := Real.sqrt ((n₂ : ℝ) * (p : ℝ))
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hS₁_ge : 30000 * (p : ℝ) ≤ S₁ := by
    have hm_Z : 900000000 * p ≤ (m₁ : ℤ) := by
      rw [← hp_to]; exact_mod_cast hm₁_ge
    have hsq : (30000 * (p : ℝ)) ^ 2 ≤ (m₁ : ℝ) * (p : ℝ) := by
      have hmR : 900000000 * (p : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm_Z
      nlinarith
    exact le_trans (le_of_eq (Real.sqrt_sq (by positivity)).symm) (Real.sqrt_le_sqrt hsq)
  have hS₂_eq : S₂ = 3 * S₁ := by
    dsimp [S₂, S₁, n₂]
    rw [Nat.cast_mul, Nat.cast_ofNat, show (9 : ℝ) * (m₁ : ℝ) * (p : ℝ) =
        (3 : ℝ) ^ 2 * ((m₁ : ℝ) * (p : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hS₂_ge : 30000 * (p : ℝ) ≤ S₂ := by rw [hS₂_eq]; linarith
  obtain ⟨hq₁_low, _⟩ := approx_regularInput_bounds hm₁ hp hfeas₁ happrox₁ hS₁_ge
  obtain ⟨_, hq₂_high⟩ := approx_regularInput_bounds hn₂ hp hfeas₂ happrox₂ hS₂_ge
  have hopt₁_up := optCost_regularInput_le_two_sqrt_add hm₁ hp (K := 1) le_rfl
  have hcost₁_eq : ((run R₁).cost R₁ 1 : ℝ) =
      ((run R₁).numReplenishments : ℝ) + ((run R₁).maxFlowTime R₁ : ℝ) := by
    have := (run R₁).cost_eq R₁ 1; norm_num at this; exact_mod_cast this
  have hF₁_up : ((run R₁).maxFlowTime R₁ : ℝ) ≤ (119 / 100 : ℝ) * S₁ + 203 / 100 := by
    have h1 : (R₁.optCost 1 : ℝ) ≤ 2 * S₁ + 2 := by
      have hmul : (m₁ : ℝ) * (p : ℝ) * ((1 : ℤ) : ℝ) = (m₁ : ℝ) * (p : ℝ) := by simp
      rw [hmul] at hopt₁_up
      have : ((1 : ℤ) : ℝ) + 1 = 2 := by norm_num
      linarith
    have h2 : ((run R₁).cost R₁ 1 : ℝ) ≤ (203 / 200 : ℝ) * (2 * S₁ + 2) :=
      le_trans happrox₁ (mul_le_mul_of_nonneg_left h1 (by norm_num))
    linarith
  have hopt₂_low := two_sqrt_sub_le_optCost_regularInput hn₂ hp (K := 1) le_rfl
  have hopt₂_le := R₂.optCost_le_cost (K := 1) le_rfl hfeas₂
  have hcost₂_eq : ((run R₂).cost R₂ 1 : ℝ) =
      ((run R₂).numReplenishments : ℝ) + ((run R₂).maxFlowTime R₂ : ℝ) := by
    have := (run R₂).cost_eq R₂ 1; norm_num at this; exact_mod_cast this
  have hF₂_low : (2427 / 1000 : ℝ) * S₁ - (p : ℝ) + 1 ≤ ((run R₂).maxFlowTime R₂ : ℝ) := by
    have h1 : 2 * S₂ - (p : ℝ) + 1 ≤ (R₂.optCost 1 : ℝ) := by simpa [S₂] using hopt₂_low
    have h2 : (R₂.optCost 1 : ℝ) ≤ ((run R₂).cost R₂ 1 : ℝ) := by exact_mod_cast hopt₂_le
    have hq₂_high' : ((run R₂).numReplenishments : ℝ) ≤ (1191 / 1000 : ℝ) * S₂ := hq₂_high
    rw [hS₂_eq] at h1 hq₂_high'
    linarith
  have h2F₁_le_F₂ : 2 * (run R₁).maxFlowTime R₁ + p - 1 ≤ (run R₂).maxFlowTime R₂ := by
    have hR : (2 * ((run R₁).maxFlowTime R₁ : ℝ) + (p : ℝ) - 1) ≤
        ((run R₂).maxFlowTime R₂ : ℝ) := by linarith
    exact_mod_cast hR
  have hQ_pre_low :=
    pre_replenishments_card_lower hp hm₁ hlt run C honline hR₁_mem hR₂_mem hS₁_ge hF₁_up
  obtain ⟨Q', hQ'_ne, hcard_sum, hg_feas, hmax'_le⟩ :=
    dropped_replenishments_maxFlowTime_le hp hm₁ hlt run C honline hR₁_mem hR₂_mem
  let t₀ : ℤ := ((m₁ : ℤ) - 1) * p - 1
  let Q₂ := (run R₂).replenishments
  let Q_pre := Q₂.filter (fun τ ↦ 0 ≤ τ ∧ τ ≤ t₀)
  let k := Q_pre.card / 2
  let sol' := greedySchedule R₂ Q' hQ'_ne
  have hmax'_le_F₂ : sol'.maxFlowTime R₂ ≤ (run R₂).maxFlowTime R₂ :=
    le_trans hmax'_le (max_le le_rfl h2F₁_le_F₂)
  have hcost'_eq : sol'.cost R₂ 1 = (Q'.card : ℤ) + sol'.maxFlowTime R₂ := by
    rw [Solution.cost_eq, Solution.numReplenishments_def, greedySchedule_replenishments, one_mul]
  have hcost_opt_le : (R₂.optCost 1 : ℝ) ≤ (sol'.cost R₂ 1 : ℝ) := by
    exact_mod_cast R₂.optCost_le_cost (K := 1) le_rfl hg_feas
  have hcost'_add_k : (sol'.cost R₂ 1 : ℝ) + (k : ℝ) ≤ ((run R₂).cost R₂ 1 : ℝ) := by
    have hZ : sol'.cost R₂ 1 + (k : ℤ) ≤ (run R₂).cost R₂ 1 := by
      have hcard_nat : Q'.card + k = (run R₂).numReplenishments := by
        rw [Solution.numReplenishments_def]; exact hcard_sum
      rw [hcost'_eq, Solution.cost_eq, one_mul]; omega
    exact_mod_cast hZ
  have hopt₂_up : (R₂.optCost 1 : ℝ) ≤ 6 * S₁ + 2 := by
    have hup := optCost_regularInput_le_two_sqrt_add hn₂ hp (K := 1) le_rfl
    have hmul : (n₂ : ℝ) * (p : ℝ) * ((1 : ℤ) : ℝ) = (n₂ : ℝ) * (p : ℝ) := by simp
    rw [hmul] at hup
    have : ((1 : ℤ) : ℝ) + 1 = 2 := by norm_num
    have hup' : (R₂.optCost 1 : ℝ) ≤ 2 * S₂ + 2 := by dsimp [S₂]; linarith
    linarith
  have hk_up : (k : ℝ) ≤ (9 / 100 : ℝ) * S₁ + 3 / 100 := by linarith
  have hk_low : (83 / 200 : ℝ) * S₁ - 1 / 2 ≤ (k : ℝ) := by
    have hdiv_mod : Q_pre.card ≤ 2 * k + 1 := by
      have hdm := Nat.div_add_mod Q_pre.card 2
      have hmod := Nat.mod_lt Q_pre.card (by norm_num : 0 < 2)
      dsimp [k]; omega
    have hdiv_R : (Q_pre.card : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hdiv_mod
    linarith
  linarith

/-- No `run : ℤ → Input → Solution` is `1.015`-competitive on `{R_n | n > n₀}`. -/
theorem no_1015_competitive_regularInput {p : ℤ} (hp : 1 ≤ p) (n₀ : ℕ)
    (run : ℤ → Input → Solution) :
    ¬ IsCompetitiveOn
      {I : Input | ∃ (n : ℕ) (hn : 1 ≤ n), n₀ < n ∧ I = regularInput n p hn hp}
      run (1.015 : ℝ) := by
  intro hcomp
  have honline_one : IsOnlineOn
      {I : Input | ∃ (n : ℕ) (hn : 1 ≤ n), n₀ < n ∧ I = regularInput n p hn hp}
      (fun _ I ↦ run 1 I) :=
    ⟨fun _ _ _ hI ↦ hcomp.1.isFeasible (K := 1) le_rfl hI,
     fun _ _ _ _ _ hI₁ hI₂ hag ↦ hcomp.1.2 (K := 1) le_rfl hI₁ hI₂ hag⟩
  exact no_1015_competitive_regularInput_at_one hp n₀ (run 1) honline_one
    (fun _ hI ↦ hcomp.cost_le (K := 1) le_rfl hI)

/-- No `OnlineAlgorithm` achieves competitive ratio `1.015` on `{R_n | n > n₀}` even at
`K = 1`. -/
theorem onlineAlgorithm_not_1015_competitive_regularInput {p : ℤ} (hp : 1 ≤ p) (n₀ : ℕ)
    (alg : OnlineAlgorithm) :
    ¬ ∀ (n : ℕ) (hn : 1 ≤ n), n₀ < n →
      ((alg.run 1 (regularInput n p hn hp)).cost (regularInput n p hn hp) 1 : ℝ) ≤
        (1.015 : ℝ) * ((regularInput n p hn hp).optCost 1 : ℝ) := by
  intro h
  refine no_1015_competitive_regularInput_at_one hp n₀ (alg.run 1)
    ⟨fun _ _ I _ ↦ alg.isFeasible (K := 1) le_rfl I,
     fun _ _ _ _ _ _ _ hag ↦ alg.causal (K := 1) le_rfl hag⟩ ?_
  rintro I ⟨n, hn, hn₀, rfl⟩
  exact h n hn hn₀

/-- No `OnlineAlgorithm` is `1.015`-competitive on all inputs. -/
theorem onlineAlgorithm_not_1015_competitive (alg : OnlineAlgorithm) :
    ¬ alg.IsCompetitive (1.015 : ℝ) := by
  intro h
  exact no_1015_competitive_regularInput (p := 1) le_rfl 0 alg.run
    (h.mono (Set.subset_univ _))

end Papers.arxiv_2208_02748
