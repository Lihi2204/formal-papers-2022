module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Octavian Puiu, "Randomized
   K-FACs: Speeding up K-FAC with Randomized Numerical Linear Algebra", arXiv:2206.15397 (v1),
   https://arxiv.org/abs/2206.15397. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15397.ExponentialAverageSpectrum

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical Cutoff Instantiations and Intended-Domain Witness (Sections 3 & 4.3)

Concrete instantiations of Proposition 3.1 from Sections 3 and 4.3 of Constantin Octavian Puiu,
*Randomized K-FACs: Speeding up K-FAC with Randomized Numerical Linear Algebra*
(`arXiv:2206.15397v1`):

- `Papers.arxiv_2206_15397.kfac_cutoff_example`: in the standard K-FAC regime (`ε = 0.03`,
  `α = 0.1`, `ρ = 0.95`, `n_M = 256`), `r_ε = 114` and `n_M * r_ε = 29184` (Section 3, line 291).
- `Papers.arxiv_2206_15397.kld_wrm_cutoff_example`: in the KLD-WRM regime (`ε = 0.03`, `α = 0.1`,
  `ρ = 0.5`, `n_M = 256`), `r_ε = 9` and `n_M * r_ε = 2304` (Section 4.3, line 395).
- `Papers.arxiv_2206_15397.exists_nontrivial_ema_decay_witness`: non-degenerate `3 × 3`
  intended-domain witness (`d_M = 3`, `n_M = 1`, `ρ = α = ε = 1/2`, `σ_M = 2`,
  `ℳ̄_0 = diag(1, 2, 1)`) verifying joint satisfiability of Proposition 3.1 and showing that at the
  exact equality boundary `α ε = ρ ^ r_ε`, at most `min(r_ε n_M, d_M) = 2` eigenvalues strictly
  exceed `ε λ_M` while all `3 > min(2, 3)` eigenvalues satisfy `λ_j ≥ ε λ_M` (see
  `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_15397

/-- Numerical instantiation below Proposition 3.1 (Section 3, line 291): for `ε = 0.03`,
`α = 0.1`, `ρ = 0.95`, and `n_M = 256`, `r_ε = 114` and `n_M * r_ε = 29184`. -/
theorem kfac_cutoff_example :
    decayCutoffIndex (95 / 100) (1 / 10) (3 / 100) = 114 ∧
      256 * decayCutoffIndex (95 / 100) (1 / 10) (3 / 100) = 29184 := by
  have h1 : (113 : ℝ) < Real.log ((1 / 10 : ℝ) * (3 / 100)) / Real.log (95 / 100) := by
    have hlog95 : Real.log (95 / 100 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rw [lt_div_iff_of_neg hlog95, ← Real.log_rpow (by norm_num),
      Real.log_lt_log_iff (by positivity) (by positivity)]
    norm_num
  have h2 : Real.log ((1 / 10 : ℝ) * (3 / 100)) / Real.log (95 / 100) ≤ (114 : ℝ) := by
    have hlog95 : Real.log (95 / 100 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rw [div_le_iff_of_neg hlog95, ← Real.log_rpow (by norm_num),
      Real.log_le_log_iff (by positivity) (by positivity)]
    norm_num
  have hr : decayCutoffIndex (95 / 100) (1 / 10) (3 / 100) = 114 := by
    rw [decayCutoffIndex_def, Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by simpa using h1, by simpa using h2⟩
  exact ⟨hr, by omega⟩

/-- Numerical instantiation in Section 4.3 (line 395, KLD-WRM regime): for `ε = 0.03`,
`α = 0.1`, `ρ = 0.5`, and `n_M = 256`, `r_ε = 9` and `n_M * r_ε = 2304`. -/
theorem kld_wrm_cutoff_example :
    decayCutoffIndex (1 / 2) (1 / 10) (3 / 100) = 9 ∧
      256 * decayCutoffIndex (1 / 2) (1 / 10) (3 / 100) = 2304 := by
  have h1 : (8 : ℝ) < Real.log ((1 / 10 : ℝ) * (3 / 100)) / Real.log (1 / 2) := by
    have hloghalf : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rw [lt_div_iff_of_neg hloghalf, ← Real.log_rpow (by norm_num),
      Real.log_lt_log_iff (by positivity) (by positivity)]
    norm_num
  have h2 : Real.log ((1 / 10 : ℝ) * (3 / 100)) / Real.log (1 / 2) ≤ (9 : ℝ) := by
    have hloghalf : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rw [div_le_iff_of_neg hloghalf, ← Real.log_rpow (by norm_num),
      Real.log_le_log_iff (by positivity) (by positivity)]
    norm_num
  have hr : decayCutoffIndex (1 / 2) (1 / 10) (3 / 100) = 9 := by
    rw [decayCutoffIndex_def, Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by simpa using h1, by simpa using h2⟩
  exact ⟨hr, by omega⟩

private lemma l2_opNorm_fin3_fin1_le_two (A : Matrix (Fin 3) (Fin 1) ℝ)
    (hA : (A 0 0) ^ 2 + (A 1 0) ^ 2 + (A 2 0) ^ 2 ≤ 4) : ‖A‖ ≤ 2 := by
  rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (by norm_num)]
  intro x
  have hx : x.ofLp 0 ^ 2 ≤ ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  have hnorm_le :
      ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) x‖ ^ 2 ≤
        (2 * ‖x‖) ^ 2 := by
    rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_sq_eq]
    change ∑ i : Fin 3, ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ (2 * ‖x‖) ^ 2
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fin.sum_univ_three, Fin.isValue, Real.norm_eq_abs, sq_abs]
    have hfac :
        (A 0 0 * x.ofLp 0) ^ 2 + (A 1 0 * x.ofLp 0) ^ 2 + (A 2 0 * x.ofLp 0) ^ 2 =
          ((A 0 0) ^ 2 + (A 1 0) ^ 2 + (A 2 0) ^ 2) * (x.ofLp 0) ^ 2 := by ring
    rw [hfac]
    nlinarith [sq_nonneg (x.ofLp 0)]
  nlinarith [norm_nonneg (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A) x),
    norm_nonneg x]

/-- Concrete non-degenerate intended-domain witness (`d_M = 3`, `n_M = 1`, `ρ = 1/2`, `α = 1/2`,
`ε = 1/2`, `σ_M = 2`) where `M_0 = 2 e_2`, `M_{-1} = 2 e_1`, and `M_i = 2 e_3` for `i ≤ -2`,
giving `ℳ̄_0 = diag(1, 2, 1)`, `λ_M = 2 ≥ α σ_M^2 = 2`, `r_ε = 2`, at most `min(2, 3) = 2`
eigenvalues strictly exceeding `ε λ_M = 1`, and all `3 > min(2, 3)` eigenvalues satisfying
`λ_j ≥ ε λ_M` at the exact equality boundary `α ε = ρ ^ r_ε`. -/
theorem exists_nontrivial_ema_decay_witness :
    ∃ (M : ℤ → Matrix (Fin 3) (Fin 1) ℝ) (hMk : (emaInfiniteSeries (1 / 2) M 0).PosSemidef),
      (∀ m : ℕ, ‖M (0 - (m : ℤ))‖ ≤ 2) ∧
      (1 / 2 : ℝ) * (2 : ℝ) ^ 2 ≤ hMk.isHermitian.eigenvalues₀ ⟨0, by decide⟩ ∧
      decayCutoffIndex (1 / 2) (1 / 2) (1 / 2) = 2 ∧
      (Finset.univ.filter fun j : Fin (Fintype.card (Fin 3)) ↦
        (1 / 2 : ℝ) * hMk.isHermitian.eigenvalues₀ ⟨0, by decide⟩ <
          hMk.isHermitian.eigenvalues₀ j).card ≤
        min (decayCutoffIndex (1 / 2) (1 / 2) (1 / 2) * 1) 3 ∧
      min (decayCutoffIndex (1 / 2) (1 / 2) (1 / 2) * 1) 3 <
        (Finset.univ.filter fun j : Fin (Fintype.card (Fin 3)) ↦
          (1 / 2 : ℝ) * hMk.isHermitian.eigenvalues₀ ⟨0, by decide⟩ ≤
            hMk.isHermitian.eigenvalues₀ j).card := by
  classical
  let M : ℤ → Matrix (Fin 3) (Fin 1) ℝ := fun i ↦
    if i = 0 then Matrix.of fun a _ ↦ if a = 1 then (2 : ℝ) else 0
    else if i = -1 then Matrix.of fun a _ ↦ if a = 0 then (2 : ℝ) else 0
    else Matrix.of fun a _ ↦ if a = 2 then (2 : ℝ) else 0
  have hM_sv : ∀ m : ℕ, ‖M (0 - (m : ℤ))‖ ≤ 2 := by
    intro m
    refine l2_opNorm_fin3_fin1_le_two _ ?_
    simp only [M, zero_sub]
    split_ifs <;> simp [Matrix.of_apply] <;> norm_num
  have hMk := emaInfiniteSeries_posSemidef (ρ := 1 / 2) (σ_M := 2)
    (by norm_num) (by norm_num) (by norm_num) hM_sv
  have hdiag : emaInfiniteSeries (1 / 2) M 0 = Matrix.diagonal ![1, 2, 1] := by
    have hsum2 :=
      (summable_emaTerms (ρ := 1 / 2) (σ_M := 2)
        (by norm_num) (by norm_num) (by norm_num) hM_sv).sum_add_tsum_nat_add 2
    rw [emaInfiniteSeries_def, ← hsum2, Finset.sum_range_succ, Finset.sum_range_one]
    have htail :
        (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 2) •
          (M (0 - ((m + 2 : ℕ) : ℤ)) * (M (0 - ((m + 2 : ℕ) : ℤ)))ᵀ)) =
          (1 / 2 : ℝ) • Matrix.diagonal ![0, 0, 4] := by
      have hconst :
          ∀ m : ℕ, M (0 - ((m + 2 : ℕ) : ℤ)) * (M (0 - ((m + 2 : ℕ) : ℤ)))ᵀ =
            Matrix.diagonal ![0, 0, 4] := by
        intro m
        have hne0 : (-2 + -(m : ℤ)) ≠ 0 := by omega
        have hne1 : (-2 + -(m : ℤ)) ≠ -1 := by omega
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [M, Matrix.mul_apply, Matrix.diagonal, hne0, hne1]; norm_num
      simp_rw [hconst]
      have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2) := by
        simp_rw [pow_add]
        exact (summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_right ((1 / 2 : ℝ) ^ 2)
      rw [hgeom.tsum_smul_const]
      simp_rw [pow_add]
      have htsum_val : (∑' m : ℕ, (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ 2) = 1 / 2 := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      rw [htsum_val]
    rw [htail]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M, Matrix.mul_apply, Matrix.diagonal] <;> norm_num
  have hD : (Matrix.diagonal (![1, 2, 1] : Fin 3 → ℝ)).IsHermitian :=
    Matrix.isHermitian_diagonal _
  have hlist : List.ofFn hD.eigenvalues₀ = [2, 1, 1] := by
    have hsort := hD.sort_roots_charpoly_eq_eigenvalues₀
    have hroots : (Matrix.diagonal (![1, 2, 1] : Fin 3 → ℝ)).charpoly.roots =
        ({1, 2, 1} : Multiset ℝ) := by
      rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]
      rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero
          (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
          (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_mul (mul_ne_zero
          (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Polynomial.roots_X_sub_C]
      rfl
    have hms : Multiset.map (⇑RCLike.re) ({1, 2, 1} : Multiset ℝ) = ({1, 2, 1} : Multiset ℝ) := by
      simp
    rw [← hsort, hroots, hms]
    have hperm : (({1, 2, 1} : Multiset ℝ).sort (· ≥ ·)).Perm [2, 1, 1] := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      exact Multiset.cons_swap 1 2 {1}
    exact hperm.eq_of_pairwise (le := fun x y : ℝ ↦ x ≥ y)
      (fun _ _ _ _ hab hba ↦ le_antisymm hba hab)
      (Multiset.pairwise_sort _ _)
      (by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]; norm_num)
  have hD0 : hD.eigenvalues₀ ⟨0, by decide⟩ = 2 := by
    have h := congrArg (fun l ↦ l.headD 0) hlist
    simpa using h
  have hD1 : hD.eigenvalues₀ ⟨1, by decide⟩ = 1 := by
    have h := congrArg (fun l ↦ l[1]?) hlist
    simp only [List.getElem?_ofFn, List.getElem?_cons_succ, List.getElem?_cons_zero] at h
    split_ifs at h
    exact Option.some.inj h
  have hD2 : hD.eigenvalues₀ ⟨2, by decide⟩ = 1 := by
    have h := congrArg (fun l ↦ l[2]?) hlist
    simp only [List.getElem?_ofFn, List.getElem?_cons_succ, List.getElem?_cons_zero] at h
    split_ifs at h
    exact Option.some.inj h
  have hcongr_all : ∀ j : Fin (Fintype.card (Fin 3)),
      hMk.isHermitian.eigenvalues₀ j = hD.eigenvalues₀ j := by
    have heq : hMk.isHermitian.eigenvalues₀ = hD.eigenvalues₀ :=
      List.ofFn_inj.mp (by
        simp_rw [← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, hdiag])
    exact congrFun heq
  have hlam_eq : hMk.isHermitian.eigenvalues₀ ⟨0, by decide⟩ = 2 := by
    rw [hcongr_all ⟨0, by decide⟩, hD0]
  have hr : decayCutoffIndex (1 / 2) (1 / 2) (1 / 2) = 2 := by
    have h1 : (1 : ℝ) < Real.log ((1 / 2 : ℝ) * (1 / 2)) / Real.log (1 / 2) := by
      have hloghalf : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      rw [lt_div_iff_of_neg hloghalf, ← Real.log_rpow (by norm_num),
        Real.log_lt_log_iff (by positivity) (by positivity)]
      norm_num
    have h2 : Real.log ((1 / 2 : ℝ) * (1 / 2)) / Real.log (1 / 2) ≤ (2 : ℝ) := by
      have hloghalf : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      rw [div_le_iff_of_neg hloghalf, ← Real.log_rpow (by norm_num),
        Real.log_le_log_iff (by positivity) (by positivity)]
      norm_num
    rw [decayCutoffIndex_def, Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by simpa using h1, by simpa using h2⟩
  refine ⟨M, hMk, hM_sv, ?_, hr, ?_, ?_⟩
  · rw [hlam_eq]
    norm_num
  · exact (proposition_3_1_eigenvalue_decay_bound (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hM_sv hMk (by decide) (by rw [hlam_eq]; norm_num)).2
  · rw [hr]
    have hall : (Finset.univ.filter fun j : Fin (Fintype.card (Fin 3)) ↦
        (1 / 2 : ℝ) * hMk.isHermitian.eigenvalues₀ ⟨0, by decide⟩ ≤
          hMk.isHermitian.eigenvalues₀ j) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hlam_eq]
      rcases j with ⟨val, hval⟩
      simp only [Fintype.card_fin] at hval
      interval_cases val
      · rw [hcongr_all, hD0]; norm_num
      · rw [hcongr_all, hD1]; norm_num
      · rw [hcongr_all, hD2]; norm_num
    rw [hall, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    norm_num

end Papers.arxiv_2206_15397
