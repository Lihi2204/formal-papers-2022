module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, "Distributionally Robust Model Predictive
Control with Total Variation Distance", arXiv:2203.12062 (v3), https://arxiv.org/abs/2203.12062.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_12062.RiskReformulation

/-!
# CVaR Chance-Constraint Tightening (`arXiv:2203.12062v3`)

Formalization of Section 4 (`MPC reformulation`: Lemma  and Remark 2
) and Appendix B of Anushri Dixit,
Mohamadreza Ahmadi, and Joel W. Burdick, *Distributionally Robust Model Predictive Control with
Total Variation Distance* (`arXiv:2203.12062v3`, `main.tex`).

## Main declarations

- **CVaR chance-constraint tightening (scalar and multi-row)**:
  `Papers.arxiv_2203_12062.lemma2_scalar_cvar_tighten`,
  `Papers.arxiv_2203_12062.lemma2_worst_row_cvar_tighten`,
  `Papers.arxiv_2203_12062.lemma2_bonferroni_cvar_tighten`.
- **Norm bounds, i.i.d. marginal invariance, and offline horizon tightening**:
  `Papers.arxiv_2203_12062.rowL1Norm`,
  `Papers.arxiv_2203_12062.rowL1Norm_nonneg`,
  `Papers.arxiv_2203_12062.vecLinfNorm`,
  `Papers.arxiv_2203_12062.vecLinfNorm_nonneg`,
  `Papers.arxiv_2203_12062.abs_dotProduct_le_rowL1Norm_mul_vecLinfNorm`,
  `Papers.arxiv_2203_12062.finCdf_jointPmf_coord`,
  `Papers.arxiv_2203_12062.finVaR_jointPmf_coord`,
  `Papers.arxiv_2203_12062.cvarTailRisk_jointPmf_coord`,
  `Papers.arxiv_2203_12062.remark2_one_step_scalar_tighten`,
  `Papers.arxiv_2203_12062.remark2_offline_horizon_tighten`,
  `Papers.arxiv_2203_12062.exists_remark2_offline_horizon_tighten_fin2`.

## Source correspondence

- , , and
  (Section 4 & Appendix B, CVaR chance-constraint tightening):
  `Papers.arxiv_2203_12062.lemma2_scalar_cvar_tighten`,
  `Papers.arxiv_2203_12062.lemma2_worst_row_cvar_tighten`,
  `Papers.arxiv_2203_12062.lemma2_bonferroni_cvar_tighten`.
- Remark 2 and  (Section 4, offline norm tightening):
  `Papers.arxiv_2203_12062.rowL1Norm`,
  `Papers.arxiv_2203_12062.vecLinfNorm`,
  `Papers.arxiv_2203_12062.abs_dotProduct_le_rowL1Norm_mul_vecLinfNorm`,
  `Papers.arxiv_2203_12062.cvarTailRisk_jointPmf_coord`,
  `Papers.arxiv_2203_12062.remark2_one_step_scalar_tighten`,
  `Papers.arxiv_2203_12062.remark2_offline_horizon_tighten`.

## Formalization Notes

- Statement discrepancy in  (`arXiv:2203.12062v3`, Section 4 &
  Appendix B): applying scalar `cvarTailRisk` componentwise at tail level `ε - ζ_k^*` to an
  `r`-row polyhedral constraint `F_x *ᵥ x_k ≤ g_x` suffices for `r = 1`
  (`Papers.arxiv_2203_12062.lemma2_scalar_cvar_tighten`), whereas for `r > 1` the
  constraint-violation event `{x_k ∉ X}` is the union of row violations; sound multi-row
  formulations take the worst-row maximum
  (`Papers.arxiv_2203_12062.lemma2_worst_row_cvar_tighten`) or a Bonferroni tail level
  `(ε - ζ_k^*) / r` (`Papers.arxiv_2203_12062.lemma2_bonferroni_cvar_tighten`).
- Statement discrepancy in  (`arXiv:2203.12062v3`, Section 4, Remark 2):
  the single-step norm bound
  `rowL1Norm ((F_x * D) 0) * cvarTailRisk p (ε - ζ_1^*) (vecLinfNorm ∘ δ)` holds at horizon
  `k = 1` (`Papers.arxiv_2203_12062.remark2_one_step_scalar_tighten`), while at general horizon
  `k` the batch disturbance response sums `F_x * A ^ i * D` across `i < k`
  (`Papers.arxiv_2203_12062.remark2_offline_horizon_tighten`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2203_12062

/-! ### CVaR chance-constraint tightening and Lemma 2 -/

section Lemma2

private lemma cvarTailRisk_const_add_unrestricted {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : ProbabilityTheory.IsProbDist p) (β c : ℝ) (C : Ω → ℝ) :
    cvarTailRisk p β (fun ω ↦ c + C ω) = c + cvarTailRisk p β C := by
  rcases le_total β 0 with hβ0 | hβ0
  · have h1β : 1 ≤ 1 - β := by linarith
    rw [cvarTailRisk_apply, ProbabilityTheory.finCVaR_of_one_le p h1β,
      cvarTailRisk_apply, ProbabilityTheory.finCVaR_of_one_le p h1β]
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun ω hω ↦
        add_le_add_right (Finset.le_sup' C hω) c) ?_
    obtain ⟨ω, hω, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty C
    exact heq ▸ Finset.le_sup' (fun ω ↦ c + C ω) hω
  · rcases le_total β 1 with hβ1 | hβ1
    · exact cvarTailRisk_const_add hp ⟨hβ0, hβ1⟩ c C
    · have h1β : 1 - β ≤ 0 := by linarith
      rw [cvarTailRisk_apply, ProbabilityTheory.finCVaR_of_nonpos p h1β,
        cvarTailRisk_apply, ProbabilityTheory.finCVaR_of_nonpos p h1β]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- Scalar CVaR chance-constraint tightening (`r = 1`): if the nominal constraint value plus the
tail CVaR of the batch disturbance response at tail level `ε - zetaStar p α k` is at most `g_x 0`,
then the total-variation risk of constraint violation is at most `ε`. -/
theorem lemma2_scalar_cvar_tighten {n_x n_u n_d J : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin 1) (Fin n_x) ℝ}
    {g_x : Fin 1 → ℝ} {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ}
    {δ_vals : Fin J → Fin n_d → ℝ} [NeZero J] {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α ε : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {k : ℕ}
    (hβ : 0 ≤ ε - zetaStar p α k)
    (hcvar : (F_x *ᵥ nominalTrajectory A B x₀ u k) 0 +
      cvarTailRisk (jointPmf p k) (ε - zetaStar p α k)
        (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) 0) ≤ g_x 0) :
    ProbabilityTheory.tvRisk (jointPmf p k) α
      (fun j ↦ unsafeIndicator (stateConstraintSet F_x g_x)
        (scenarioState A B D x₀ u δ_vals k j)) ≤ ε := by
  let _ := nonempty_scenarioFin J k
  have hp_k : ProbabilityTheory.IsProbDist (jointPmf p k) := isProbDist_jointPmf hp k
  let C : (Fin k → Fin J) → ℝ :=
    fun j ↦ (F_x *ᵥ scenarioState A B D x₀ u δ_vals k j - g_x) 0
  have hC_eq : C = fun j ↦
      ((F_x *ᵥ nominalTrajectory A B x₀ u k) 0 - g_x 0) +
        (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) 0 := by
    ext j
    simp only [C, Pi.sub_apply, scenarioState_eq_nominal_add_batchD, Matrix.mulVec_add,
      Pi.add_apply]
    ring
  have hcvar_le : cvarTailRisk (jointPmf p k) (ε - zetaStar p α k) C ≤ 0 := by
    rw [hC_eq, cvarTailRisk_const_add_unrestricted hp_k]
    linarith
  have hprob_le : (∑ j : Fin k → Fin J, {j | 0 < C j}.indicator (jointPmf p k) j) ≤
      ε - zetaStar p α k :=
    prob_gt_zero_le_of_cvarTailRisk_nonpos hp_k hβ hcvar_le
  have hset_eq : {j : Fin k → Fin J | scenarioState A B D x₀ u δ_vals k j ∉
      stateConstraintSet F_x g_x} = {j : Fin k → Fin J | 0 < C j} := by
    ext j
    simp only [Set.mem_ofPred_eq, mem_stateConstraintSet_iff, Pi.le_def, Fin.forall_fin_one,
      not_le, C, Pi.sub_apply, sub_pos]
  rw [← hset_eq] at hprob_le
  exact lemma1_risk_reformulation hp hα (by linarith)

/-- Worst-row CVaR chance-constraint tightening (`NeZero r`): if the tail CVaR of the maximum
row violation `(F_x *ᵥ x_k^j - g_x) m` at tail level `ε - zetaStar p α k` is nonpositive, then the
total-variation risk of constraint violation is at most `ε`. -/
theorem lemma2_worst_row_cvar_tighten {r n_x n_u n_d J : ℕ} [NeZero r]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ}
    {δ_vals : Fin J → Fin n_d → ℝ} [NeZero J] {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α ε : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {k : ℕ}
    (hβ : 0 ≤ ε - zetaStar p α k)
    (hcvar : cvarTailRisk (jointPmf p k) (ε - zetaStar p α k)
      (fun j ↦ Finset.univ.sup' Finset.univ_nonempty fun m : Fin r ↦
        (F_x *ᵥ (nominalTrajectory A B x₀ u k +
          batchD A D k *ᵥ stackedDisturbance δ_vals k j) - g_x) m) ≤ 0) :
    ProbabilityTheory.tvRisk (jointPmf p k) α
      (fun j ↦ unsafeIndicator (stateConstraintSet F_x g_x)
        (scenarioState A B D x₀ u δ_vals k j)) ≤ ε := by
  let _ := nonempty_scenarioFin J k
  have hp_k : ProbabilityTheory.IsProbDist (jointPmf p k) := isProbDist_jointPmf hp k
  let C : (Fin k → Fin J) → ℝ := fun j ↦
    Finset.univ.sup' Finset.univ_nonempty fun m : Fin r ↦
      (F_x *ᵥ (nominalTrajectory A B x₀ u k +
        batchD A D k *ᵥ stackedDisturbance δ_vals k j) - g_x) m
  have hprob_le : (∑ j : Fin k → Fin J, {j | 0 < C j}.indicator (jointPmf p k) j) ≤
      ε - zetaStar p α k :=
    prob_gt_zero_le_of_cvarTailRisk_nonpos hp_k hβ hcvar
  have hset_eq : {j : Fin k → Fin J | scenarioState A B D x₀ u δ_vals k j ∉
      stateConstraintSet F_x g_x} = {j : Fin k → Fin J | 0 < C j} := by
    ext j
    simp only [Set.mem_ofPred_eq, mem_stateConstraintSet_iff, scenarioState_eq_nominal_add_batchD,
      Pi.le_def, not_forall, not_le, C, Finset.lt_sup'_iff, Finset.mem_univ, true_and,
      Pi.sub_apply, sub_pos]
  rw [← hset_eq] at hprob_le
  exact lemma1_risk_reformulation hp hα (by linarith)

private lemma indicator_not_mem_stateConstraintSet_le_sum {Ω : Type*} {r n_x : ℕ}
    (F_x : Matrix (Fin r) (Fin n_x) ℝ) (g_x : Fin r → ℝ) {q : Ω → ℝ}
    (hq : ∀ j, 0 ≤ q j) (x : Ω → Fin n_x → ℝ) (j : Ω) :
    {j | x j ∉ stateConstraintSet F_x g_x}.indicator q j ≤
      ∑ m : Fin r, {j | 0 < (F_x *ᵥ x j - g_x) m}.indicator q j := by
  by_cases hx : x j ∈ stateConstraintSet F_x g_x
  · have hnot : j ∉ {j | x j ∉ stateConstraintSet F_x g_x} := not_not.mpr hx
    rw [Set.indicator_of_notMem hnot]
    exact Finset.sum_nonneg fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ hq _) j
  · have hmem : j ∈ {j | x j ∉ stateConstraintSet F_x g_x} := hx
    rw [Set.indicator_of_mem hmem]
    rw [mem_stateConstraintSet_iff, Pi.le_def, not_forall] at hx
    obtain ⟨m₀, hm₀⟩ := hx
    have hm₀_pos : 0 < (F_x *ᵥ x j - g_x) m₀ := sub_pos.mpr (not_le.mp hm₀)
    have hind_eq : {j | 0 < (F_x *ᵥ x j - g_x) m₀}.indicator q j = q j :=
      Set.indicator_of_mem (show j ∈ {j | 0 < (F_x *ᵥ x j - g_x) m₀} from hm₀_pos) q
    rw [← hind_eq]
    exact Finset.single_le_sum
      (f := fun m : Fin r ↦ {j | 0 < (F_x *ᵥ x j - g_x) m}.indicator q j)
      (fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ hq _) j) (Finset.mem_univ m₀)

/-- Bonferroni multi-row CVaR chance-constraint tightening: for any row count `r : ℕ`, if each
row `m : Fin r` satisfies the nominal-plus-CVaR bound at tail level `(ε - zetaStar p α k) / r`,
then the total-variation risk of constraint violation is at most `ε`. -/
theorem lemma2_bonferroni_cvar_tighten {r n_x n_u n_d J : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ}
    {δ_vals : Fin J → Fin n_d → ℝ} [NeZero J] {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α ε : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {k : ℕ}
    (hβ : 0 ≤ ε - zetaStar p α k)
    (hcvar : ∀ m : Fin r,
      (F_x *ᵥ nominalTrajectory A B x₀ u k) m +
        cvarTailRisk (jointPmf p k) ((ε - zetaStar p α k) / r)
          (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) m) ≤ g_x m) :
    ProbabilityTheory.tvRisk (jointPmf p k) α
      (fun j ↦ unsafeIndicator (stateConstraintSet F_x g_x)
        (scenarioState A B D x₀ u δ_vals k j)) ≤ ε := by
  let _ := nonempty_scenarioFin J k
  have hp_k : ProbabilityTheory.IsProbDist (jointPmf p k) := isProbDist_jointPmf hp k
  let β' : ℝ := (ε - zetaStar p α k) / r
  have hβ' : 0 ≤ β' := div_nonneg hβ (Nat.cast_nonneg r)
  have hrow : ∀ m : Fin r,
      (∑ j : Fin k → Fin J,
        {j | 0 < (F_x *ᵥ scenarioState A B D x₀ u δ_vals k j - g_x) m}.indicator
          (jointPmf p k) j) ≤ β' := by
    intro m
    let C_m : (Fin k → Fin J) → ℝ :=
      fun j ↦ (F_x *ᵥ scenarioState A B D x₀ u δ_vals k j - g_x) m
    have hC_eq : C_m = fun j ↦
        ((F_x *ᵥ nominalTrajectory A B x₀ u k) m - g_x m) +
          (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) m := by
      ext j
      simp only [C_m, Pi.sub_apply, scenarioState_eq_nominal_add_batchD, Matrix.mulVec_add,
        Pi.add_apply]
      ring
    have hcvar_m : cvarTailRisk (jointPmf p k) β' C_m ≤ 0 := by
      rw [hC_eq, cvarTailRisk_const_add_unrestricted hp_k]
      linarith [hcvar m]
    exact prob_gt_zero_le_of_cvarTailRisk_nonpos hp_k hβ' hcvar_m
  have hsum_r : (∑ _m : Fin r, β') ≤ ε - zetaStar p α k := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simpa using hβ
    · have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      rw [mul_div_cancel₀ _ hr_ne]
  have hprob_le : (∑ j : Fin k → Fin J,
      {j | scenarioState A B D x₀ u δ_vals k j ∉
        stateConstraintSet F_x g_x}.indicator (jointPmf p k) j) ≤
      ε - zetaStar p α k := by
    calc (∑ j : Fin k → Fin J,
          {j | scenarioState A B D x₀ u δ_vals k j ∉
            stateConstraintSet F_x g_x}.indicator (jointPmf p k) j)
        ≤ ∑ j : Fin k → Fin J, ∑ m : Fin r,
            {j | 0 < (F_x *ᵥ scenarioState A B D x₀ u δ_vals k j - g_x) m}.indicator
              (jointPmf p k) j :=
          Finset.sum_le_sum fun j _ ↦ indicator_not_mem_stateConstraintSet_le_sum
            F_x g_x hp_k.nonneg (scenarioState A B D x₀ u δ_vals k) j
      _ = ∑ m : Fin r, ∑ j : Fin k → Fin J,
            {j | 0 < (F_x *ᵥ scenarioState A B D x₀ u δ_vals k j - g_x) m}.indicator
              (jointPmf p k) j :=
          Finset.sum_comm
      _ ≤ ∑ _m : Fin r, β' := Finset.sum_le_sum fun m _ ↦ hrow m
      _ ≤ ε - zetaStar p α k := hsum_r
  exact lemma1_risk_reformulation hp hα (by linarith)

end Lemma2

/-! ### Norms, marginal invariance, and offline horizon tightening (Remark 2) -/

section Remark2

/-- Row-wise $\ell_1$ norm `∑ l : Fin n_d, |v l|` of a vector `v : Fin n_d → ℝ`. -/
def rowL1Norm {n_d : ℕ} (v : Fin n_d → ℝ) : ℝ :=
  ∑ l : Fin n_d, |v l|

/-- Definitional equality for `Papers.arxiv_2203_12062.rowL1Norm`. -/
lemma rowL1Norm_def {n_d : ℕ} (v : Fin n_d → ℝ) :
    rowL1Norm v = ∑ l : Fin n_d, |v l| :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.rowL1Norm`. -/
@[simp, grind =]
lemma rowL1Norm_apply {n_d : ℕ} (v : Fin n_d → ℝ) :
    rowL1Norm v = ∑ l : Fin n_d, |v l| :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2203_12062.rowL1Norm`. -/
lemma rowL1Norm_nonneg {n_d : ℕ} (v : Fin n_d → ℝ) : 0 ≤ rowL1Norm v :=
  Finset.sum_nonneg fun l _ ↦ abs_nonneg (v l)

/-- Vector $\ell_\infty$ norm $\max_l |\delta_l|$ of `δ : Fin n_d → ℝ` (returning `0` when
`n_d = 0`). -/
def vecLinfNorm {n_d : ℕ} (δ : Fin n_d → ℝ) : ℝ :=
  if h : 0 < n_d then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun l ↦ |δ l|) else 0

/-- Definitional equality for `Papers.arxiv_2203_12062.vecLinfNorm`. -/
lemma vecLinfNorm_def {n_d : ℕ} (δ : Fin n_d → ℝ) :
    vecLinfNorm δ =
      if h : 0 < n_d then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun l ↦ |δ l|) else 0 :=
  rfl

/-- When `0 < n_d`, `Papers.arxiv_2203_12062.vecLinfNorm δ` evaluates to the finite maximum
`Finset.univ.sup'`. -/
@[simp, grind =]
lemma vecLinfNorm_eq_sup' {n_d : ℕ} (h : 0 < n_d) (δ : Fin n_d → ℝ) :
    vecLinfNorm δ = Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun l ↦ |δ l|) :=
  dite_eq_left h

private lemma abs_le_vecLinfNorm {n_d : ℕ} (δ : Fin n_d → ℝ) (l : Fin n_d) :
    |δ l| ≤ vecLinfNorm δ := by
  have h : 0 < n_d := Nat.zero_lt_of_lt l.isLt
  rw [vecLinfNorm_eq_sup' h]
  exact Finset.le_sup' (fun l' ↦ |δ l'|) (Finset.mem_univ l)

/-- Nonnegativity of `Papers.arxiv_2203_12062.vecLinfNorm`. -/
lemma vecLinfNorm_nonneg {n_d : ℕ} (δ : Fin n_d → ℝ) : 0 ≤ vecLinfNorm δ := by
  by_cases h : 0 < n_d
  · exact (abs_nonneg (δ ⟨0, h⟩)).trans (abs_le_vecLinfNorm δ ⟨0, h⟩)
  · simp [vecLinfNorm_def, h]

/-- Hölder inequality on `Fin n_d → ℝ`: `|v ⬝ᵥ δ| ≤ rowL1Norm v * vecLinfNorm δ`. -/
theorem abs_dotProduct_le_rowL1Norm_mul_vecLinfNorm {n_d : ℕ} (v δ : Fin n_d → ℝ) :
    |v ⬝ᵥ δ| ≤ rowL1Norm v * vecLinfNorm δ := by
  calc |v ⬝ᵥ δ|
      = |∑ l : Fin n_d, v l * δ l| := rfl
    _ ≤ ∑ l : Fin n_d, |v l * δ l| := Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ l : Fin n_d, |v l| * |δ l| := by simp_rw [abs_mul]
    _ ≤ ∑ l : Fin n_d, |v l| * vecLinfNorm δ :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (abs_le_vecLinfNorm δ l)
          (abs_nonneg (v l))
    _ = (∑ l : Fin n_d, |v l|) * vecLinfNorm δ := (Finset.sum_mul Finset.univ _ _).symm
    _ = rowL1Norm v * vecLinfNorm δ := rfl

private lemma sum_jointPmf_mul_coord {J k : ℕ} {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (g : Fin J → ℝ) (i : Fin k) :
    ∑ j : Fin k → Fin J, jointPmf p k j * g (j i) = ∑ a : Fin J, p a * g a := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e : (Fin (n + 1) → Fin J) ≃ Fin J × (Fin n → Fin J) :=
      (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ Fin J) i).symm
    have he_inv : ∀ (a : Fin J) (tl : Fin n → Fin J),
        e.symm (a, tl) = Fin.insertNth i a tl := fun _ _ ↦ rfl
    rw [← Equiv.sum_comp e.symm]
    simp only [he_inv, Fin.insertNth_apply_same]
    have hprod : ∀ (a : Fin J) (tl : Fin n → Fin J),
        jointPmf p (n + 1) (Fin.insertNth i a tl) = p a * jointPmf p n tl := by
      intro a tl
      rw [jointPmf_apply, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, jointPmf_apply]
      congr 1
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [Fin.insertNth_apply_succAbove]
    simp_rw [hprod]
    rw [Fintype.sum_prod_type]
    have hp_n : ProbabilityTheory.IsProbDist (jointPmf p n) := isProbDist_jointPmf hp n
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hassoc : ∀ tl : Fin n → Fin J,
        p a * jointPmf p n tl * g a = (p a * g a) * jointPmf p n tl :=
      fun tl ↦ by ring
    simp_rw [hassoc, ← Finset.mul_sum, hp_n.sum_eq_one, mul_one]

/-- Marginal invariance of `finCdf`: the CDF of any coordinate evaluation `j ↦ f (j i)` under
`jointPmf p k` equals the one-step CDF `finCdf p f`. -/
theorem finCdf_jointPmf_coord {J k : ℕ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (f : Fin J → ℝ) (i : Fin k) (η : ℝ) :
    ProbabilityTheory.finCdf (jointPmf p k) (fun j ↦ f (j i)) η =
      ProbabilityTheory.finCdf p f η := by
  classical
  rw [ProbabilityTheory.finCdf_apply, ProbabilityTheory.finCdf_apply]
  have h1 : ∀ j : Fin k → Fin J,
      {j | f (j i) ≤ η}.indicator (jointPmf p k) j =
        jointPmf p k j * (if f (j i) ≤ η then (1 : ℝ) else 0) := fun j ↦ by
    by_cases h : f (j i) ≤ η <;> simp [h]
  have h2 : ∀ a : Fin J,
      {a | f a ≤ η}.indicator p a = p a * (if f a ≤ η then (1 : ℝ) else 0) := fun a ↦ by
    by_cases h : f a ≤ η <;> simp [h]
  simp_rw [h1, h2]
  exact sum_jointPmf_mul_coord hp (fun a ↦ if f a ≤ η then (1 : ℝ) else 0) i

/-- Marginal invariance of `finVaR`: the Value-at-Risk of any coordinate evaluation `j ↦ f (j i)`
under `jointPmf p k` equals the one-step Value-at-Risk `finVaR p β f`. -/
theorem finVaR_jointPmf_coord {J k : ℕ}
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (β : ℝ) (f : Fin J → ℝ) (i : Fin k) :
    ProbabilityTheory.finVaR (jointPmf p k) β (fun j ↦ f (j i)) =
      ProbabilityTheory.finVaR p β f := by
  rw [ProbabilityTheory.finVaR_def, ProbabilityTheory.finVaR_def]
  simp_rw [finCdf_jointPmf_coord hp f i]

/-- Marginal invariance of `cvarTailRisk`: the tail CVaR of any coordinate evaluation `j ↦ f (j i)`
under the i.i.d. product distribution `jointPmf p k` equals the one-step tail CVaR
`cvarTailRisk p β f`. -/
theorem cvarTailRisk_jointPmf_coord {J k : ℕ} [NeZero J]
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (β : ℝ) (f : Fin J → ℝ) (i : Fin k) :
    cvarTailRisk (jointPmf p k) β (fun j ↦ f (j i)) = cvarTailRisk p β f := by
  let _ := nonempty_scenarioFin J k
  rw [cvarTailRisk_apply, cvarTailRisk_apply,
    ProbabilityTheory.finCVaR_def, ProbabilityTheory.finCVaR_def]
  split_ifs with h1 h2
  · exact sum_jointPmf_mul_coord hp f i
  · refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
        Finset.le_sup' f (Finset.mem_univ (j i)))
      (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
    have heq : f a = f ((fun _ : Fin k ↦ a) i) := rfl
    rw [heq]
    exact Finset.le_sup' (fun j : Fin k → Fin J ↦ f (j i)) (Finset.mem_univ (fun _ : Fin k ↦ a))
  · rw [finVaR_jointPmf_coord hp (1 - β) f i]
    congr 2
    exact sum_jointPmf_mul_coord hp
      (fun a ↦ max (f a - ProbabilityTheory.finVaR p (1 - β) f) 0) i

private lemma div_natCast_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    x / r ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg hx.1 (Nat.cast_nonneg r), ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · exact (div_le_self hx.1 (Nat.one_le_cast.mpr hr)).trans hx.2

private lemma row_mulVec_batchD_mulVec_stackedDisturbance {r n_x n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (D : Matrix (Fin n_x) (Fin n_d) ℝ)
    (F_x : Matrix (Fin r) (Fin n_x) ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (k : ℕ) (j : Fin k → Fin J) (m : Fin r) :
    (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) m =
      ∑ t : Fin k, (F_x * A ^ (k - 1 - t.1) * D) m ⬝ᵥ δ_vals (j t) := by
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, stackedDisturbance_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hentry : ∀ l : Fin n_d,
      (F_x * batchD A D k) m (t, l) = (F_x * A ^ (k - 1 - t.1) * D) m l := by
    intro l
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, batchD_apply]
  simp_rw [hentry]

/-- Offline multi-step chance-constraint tightening: for general horizon `k : ℕ` and polyhedral
row count `r : ℕ`, if each row `m : Fin r` satisfies the nominal state constraint tightened by
`(∑ i ∈ Finset.range k, rowL1Norm ((F_x * A ^ i * D) m)) *`
`cvarTailRisk p ((ε - zetaStar p α k) / r) (fun a ↦ vecLinfNorm (δ_vals a))`,
then the total-variation risk of constraint violation at step `k` is at most `ε`. -/
theorem remark2_offline_horizon_tighten {k r n_x n_u n_d J : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ}
    {δ_vals : Fin J → Fin n_d → ℝ} [NeZero J] {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α ε : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : ε - zetaStar p α k ∈ Set.Icc (0 : ℝ) 1)
    (hcvar : ∀ m : Fin r,
      (F_x *ᵥ nominalTrajectory A B x₀ u k) m +
        (∑ i ∈ Finset.range k, rowL1Norm ((F_x * A ^ i * D) m)) *
          cvarTailRisk p ((ε - zetaStar p α k) / r) (fun a ↦ vecLinfNorm (δ_vals a)) ≤
        g_x m) :
    ProbabilityTheory.tvRisk (jointPmf p k) α
      (fun j ↦ unsafeIndicator (stateConstraintSet F_x g_x)
        (scenarioState A B D x₀ u δ_vals k j)) ≤ ε := by
  let _ := nonempty_scenarioFin J k
  have hp_k : ProbabilityTheory.IsProbDist (jointPmf p k) := isProbDist_jointPmf hp k
  let β' : ℝ := (ε - zetaStar p α k) / r
  have hβ' : β' ∈ Set.Icc (0 : ℝ) 1 := div_natCast_mem_Icc hβ r
  refine lemma2_bonferroni_cvar_tighten hp hα hβ.1 fun m ↦ ?_
  have hrew : (fun j : Fin k → Fin J ↦
      (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) m) =
      fun j : Fin k → Fin J ↦
        ∑ t : Fin k, (F_x * A ^ (k - 1 - t.1) * D) m ⬝ᵥ δ_vals (j t) :=
    funext fun j ↦ row_mulVec_batchD_mulVec_stackedDisturbance A D F_x δ_vals k j m
  have hstep : ∀ t : Fin k,
      cvarTailRisk (jointPmf p k) β'
        (fun j ↦ (F_x * A ^ (k - 1 - t.1) * D) m ⬝ᵥ δ_vals (j t)) ≤
        rowL1Norm ((F_x * A ^ (k - 1 - t.1) * D) m) *
          cvarTailRisk p β' (fun a ↦ vecLinfNorm (δ_vals a)) := by
    intro t
    calc cvarTailRisk (jointPmf p k) β'
          (fun j ↦ (F_x * A ^ (k - 1 - t.1) * D) m ⬝ᵥ δ_vals (j t))
        ≤ cvarTailRisk (jointPmf p k) β'
            (fun j ↦ rowL1Norm ((F_x * A ^ (k - 1 - t.1) * D) m) *
              vecLinfNorm (δ_vals (j t))) :=
          cvarTailRisk_mono hp_k hβ' fun j ↦
            (le_abs_self _).trans (abs_dotProduct_le_rowL1Norm_mul_vecLinfNorm _ _)
      _ = rowL1Norm ((F_x * A ^ (k - 1 - t.1) * D) m) *
            cvarTailRisk (jointPmf p k) β' (fun j ↦ vecLinfNorm (δ_vals (j t))) :=
          cvarTailRisk_const_mul hp_k hβ' (rowL1Norm_nonneg _) _
      _ = rowL1Norm ((F_x * A ^ (k - 1 - t.1) * D) m) *
            cvarTailRisk p β' (fun a ↦ vecLinfNorm (δ_vals a)) := by
          rw [cvarTailRisk_jointPmf_coord hp β' (fun a ↦ vecLinfNorm (δ_vals a)) t]
  have hsum_eq : (∑ t : Fin k, rowL1Norm ((F_x * A ^ (k - 1 - t.1) * D) m)) =
      ∑ i ∈ Finset.range k, rowL1Norm ((F_x * A ^ i * D) m) := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ rowL1Norm ((F_x * A ^ (k - 1 - t) * D) m)) k]
    exact Finset.sum_range_reflect (fun i ↦ rowL1Norm ((F_x * A ^ i * D) m)) k
  have hcvar_bound : cvarTailRisk (jointPmf p k) β'
      (fun j ↦ (F_x *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) m) ≤
      (∑ i ∈ Finset.range k, rowL1Norm ((F_x * A ^ i * D) m)) *
        cvarTailRisk p β' (fun a ↦ vecLinfNorm (δ_vals a)) := by
    rw [hrew]
    calc cvarTailRisk (jointPmf p k) β'
          (fun j ↦ ∑ t : Fin k, (F_x * A ^ (k - 1 - t.1) * D) m ⬝ᵥ δ_vals (j t))
        ≤ ∑ t : Fin k, cvarTailRisk (jointPmf p k) β'
            (fun j ↦ (F_x * A ^ (k - 1 - t.1) * D) m ⬝ᵥ δ_vals (j t)) :=
          cvarTailRisk_sum_le hp_k hβ' Finset.univ _
      _ ≤ ∑ t : Fin k, rowL1Norm ((F_x * A ^ (k - 1 - t.1) * D) m) *
            cvarTailRisk p β' (fun a ↦ vecLinfNorm (δ_vals a)) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
      _ = (∑ t : Fin k, rowL1Norm ((F_x * A ^ (k - 1 - t.1) * D) m)) *
            cvarTailRisk p β' (fun a ↦ vecLinfNorm (δ_vals a)) :=
          (Finset.sum_mul Finset.univ _ _).symm
      _ = (∑ i ∈ Finset.range k, rowL1Norm ((F_x * A ^ i * D) m)) *
            cvarTailRisk p β' (fun a ↦ vecLinfNorm (δ_vals a)) := by
          rw [hsum_eq]
  exact (add_le_add le_rfl hcvar_bound).trans (hcvar m)

/-- One-step scalar offline tightening (`k = 1`, `r = 1`): specialization of
`Papers.arxiv_2203_12062.remark2_offline_horizon_tighten` to a single polyhedral state constraint
row at horizon `1`. -/
theorem remark2_one_step_scalar_tighten {n_x n_u n_d J : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin 1) (Fin n_x) ℝ}
    {g_x : Fin 1 → ℝ} {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ}
    {δ_vals : Fin J → Fin n_d → ℝ} [NeZero J] {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) {α ε : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : ε - zetaStar p α 1 ∈ Set.Icc (0 : ℝ) 1)
    (hcvar : (F_x *ᵥ nominalTrajectory A B x₀ u 1) 0 +
      rowL1Norm ((F_x * D) 0) *
        cvarTailRisk p (ε - zetaStar p α 1) (fun a ↦ vecLinfNorm (δ_vals a)) ≤ g_x 0) :
    ProbabilityTheory.tvRisk (jointPmf p 1) α
      (fun j ↦ unsafeIndicator (stateConstraintSet F_x g_x)
        (scenarioState A B D x₀ u δ_vals 1 j)) ≤ ε := by
  refine remark2_offline_horizon_tighten hp hα hβ ?_
  intro m
  fin_cases m
  simpa using hcvar

end Remark2

/-! ### Non-vacuity witness on a 2-state linear system -/

section Witnesses

/-- Non-vacuity witness: a coupled 2-state linear system with 2 polyhedral state constraints,
2 disturbance support atoms, ambiguity radius `1 / 4`, and horizon `2` satisfies the hypotheses
and conclusion of `Papers.arxiv_2203_12062.remark2_offline_horizon_tighten`. -/
theorem exists_remark2_offline_horizon_tighten_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 1) ℝ) (F_x : Matrix (Fin 2) (Fin 2) ℝ)
      (g_x : Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ)
      (δ_vals : Fin 2 → Fin 1 → ℝ) (p : Fin 2 → ℝ) (α ε : ℝ),
      ProbabilityTheory.IsProbDist p ∧
        α ∈ Set.Icc (0 : ℝ) 1 ∧
        ε - zetaStar p α 2 ∈ Set.Icc (0 : ℝ) 1 ∧
        (∀ m : Fin 2,
          (F_x *ᵥ nominalTrajectory A B x₀ u 2) m +
            (∑ i ∈ Finset.range 2, rowL1Norm ((F_x * A ^ i * D) m)) *
              cvarTailRisk p ((ε - zetaStar p α 2) / 2)
                (fun a ↦ vecLinfNorm (δ_vals a)) ≤ g_x m) ∧
        ProbabilityTheory.tvRisk (jointPmf p 2) α
          (fun j ↦ unsafeIndicator (stateConstraintSet F_x g_x)
            (scenarioState A B D x₀ u δ_vals 2 j)) ≤ ε := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 1 / 4
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 4 else -(1 / 4)
  let F_x : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g_x : Fin 2 → ℝ := fun _ ↦ 1
  let x₀ : Fin 2 → ℝ := 0
  let u : ℕ → Fin 1 → ℝ := 0
  let δ_vals : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then -1 else 1
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let α : ℝ := 1 / 4
  let ε : ℝ := 1 / 2
  have hp : ProbabilityTheory.IsProbDist p :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hzeta : zetaStar p α 2 = 1 / 4 := zetaStar_eq_alpha hp (by norm_num) 2
  have hβ : ε - zetaStar p α 2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hzeta]
    constructor <;> norm_num
  have hlinf : ∀ a : Fin 2, vecLinfNorm (δ_vals a) = 1 := fun a ↦ by
    fin_cases a <;> simp [vecLinfNorm_eq_sup', δ_vals]
  have hcvar_val : cvarTailRisk p ((ε - zetaStar p α 2) / 2)
      (fun a ↦ vecLinfNorm (δ_vals a)) = 1 := by
    simp_rw [hlinf]
    have hconst : (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) + 0 := by ext; ring
    have hz0 : (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := rfl
    have hβ2 : (ε - zetaStar p α 2) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      simpa using div_natCast_mem_Icc hβ 2
    rw [hconst, cvarTailRisk_const_add_unrestricted hp, hz0,
      (isCoherentRiskMeasure_cvarTailRisk hp hβ2).map_zero, add_zero]
  have hcvar : ∀ m : Fin 2,
      (F_x *ᵥ nominalTrajectory A B x₀ u 2) m +
        (∑ i ∈ Finset.range 2, rowL1Norm ((F_x * A ^ i * D) m)) *
          cvarTailRisk p ((ε - zetaStar p α 2) / 2)
            (fun a ↦ vecLinfNorm (δ_vals a)) ≤ g_x m := by
    intro m
    rw [hcvar_val, mul_one]
    have hnom : nominalTrajectory A B x₀ u 2 = 0 := by
      rw [nominalTrajectory_succ, nominalTrajectory_succ, nominalTrajectory_zero]
      simp [x₀, u]
    rw [hnom, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
    fin_cases m <;>
      simp [Finset.sum_range_succ, rowL1Norm_apply, A, D, F_x, g_x, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num
  exact ⟨A, B, D, F_x, g_x, x₀, u, δ_vals, p, α, ε, hp, hα, hβ, hcvar,
    remark2_offline_horizon_tighten hp hα hβ hcvar⟩

end Witnesses

end Papers.arxiv_2203_12062
