module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Chen, Per-Gunnar Martinsson, "Solving
   Linear Systems on a GPU with Hierarchically Off-Diagonal Low-Rank Approximations",
   arXiv:2208.06290 (v1), https://arxiv.org/abs/2208.06290. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06290.NonrecursiveAlgorithm
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Storage and Arithmetic Complexity of HODLR Factorization and Solution (Section III.D)

Storage counts, flop counts, `=O[Filter.atTop]` asymptotics, and discrepancy counterexamples for
Chao Chen and Per-Gunnar Martinsson, *Solving Linear Systems on a GPU with Hierarchically
Off-Diagonal Low-Rank Approximations* (`arXiv:2208.06290v1`), Section III.D (`main.tex:1236–1320`):

1. **Theorem 2 (`\label{t:store}`, Storage)**: `leafDiagEntryCount`, `concatBasisEntryCount`,
   `hodlrStorageEntries`, `couplingLUStorageEntries`, `hodlrStorageEntries_uniform_eq`,
   `storage_theorem2_discrepancy`, `storage_theorem2_counterexample`, and `O(r N log N)` bounds
   `hodlrStorageEntries_isBigO` and `hodlrStorageEntries_add_couplingLU_isBigO`.
2. **Theorem 3 (Factorization cost)**: `luFactorFlops`, `luSolveFlops`, `gemmFlops`,
   `leafFactorizeFlops`, `levelPrefixUpdateFlops`, `levelSelfGramFlops`, `levelCouplingLUFlops`,
   `factorizationDominantFlops`, `factorizationAllGemmFlops`, `factorizationTotalFlops`, exact
   level sums on arbitrary `ClusterTree N L`, `factorizationDominantFlops_uniform_eq`,
   `factorizationAllGemmFlops_uniform_eq`, `paperDisplayedLevelSum_eq`,
   `factorization_theorem3_level_index_counterexample`, and `O(r^2 N log^2 N)` bounds
   `factorizationDominantFlops_isBigO` and `factorizationTotalFlops_isBigO`.
3. **Theorem 4 (`\label{t:solve}`, Solution cost)**: `leafSolveFlops`, `levelSolveGemvFlops`,
   `solutionDominantFlops`, `solutionTotalFlops`, `solutionDominantFlops_uniform_eq`, universal
   twice-storage law `solutionDominantFlops_eq_two_mul_storage`, and `O(r N log N)` bounds
   `solutionDominantFlops_isBigO` and `solutionTotalFlops_isBigO`.

All declarations are proved under standard Lean axioms. For Section III.D display discrepancies in
Theorems 2 and 3, see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_06290

open Matrix
open scoped Asymptotics

/-! ### 1. Finite-sum, cluster-tree, and asymptotic helper lemmas -/

section Helpers

private lemma sum_two_pow_fin (L : ℕ) : (∑ ℓ : Fin L, 2 ^ ℓ.val) = 2 ^ L - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ 2 ^ k) L]
  induction L with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; have := @Nat.one_le_two_pow n; omega

private lemma sum_two_pow_fin_real_le (L : ℕ) :
    (∑ ℓ : Fin L, (2 : ℝ) ^ ℓ.val) ≤ (2 : ℝ) ^ L := by
  have h : (∑ ℓ : Fin L, (2 : ℝ) ^ ℓ.val) = ((∑ ℓ : Fin L, 2 ^ ℓ.val : ℕ) : ℝ) := by push_cast; rfl
  rw [h, sum_two_pow_fin]; exact_mod_cast Nat.sub_le (2 ^ L) 1

private lemma sum_fin_val_real (L : ℕ) :
    (∑ ℓ : Fin L, (ℓ.val : ℝ)) = ((L : ℝ) ^ 2 - (L : ℝ)) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ)) L]
  induction L with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_Icc_one_real (L : ℕ) :
    (∑ ℓ ∈ Finset.Icc 1 L, (ℓ : ℝ)) = ((L : ℝ) + (L : ℝ) ^ 2) / 2 := by
  induction L with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]; push_cast; ring

private lemma sum_children_card_real {N L : ℕ} (T : ClusterTree N L) (ℓ : Fin L) :
    (∑ γ : Fin (2 ^ ℓ.val),
      (((T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)).card : ℝ) +
        ((T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)).card : ℝ))) = (N : ℝ) := by
  have hpar : ∀ γ : Fin (2 ^ ℓ.val),
      (((T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)).card : ℝ) +
        ((T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)).card : ℝ)) =
      ((T.nodes ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ).card : ℝ) := fun γ ↦ by
    rw [T.nodes_card_eq_sum_children ℓ.isLt γ]; push_cast; rfl
  simp_rw [hpar, ← Nat.cast_sum, T.sum_nodes_card_eq ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩]

private lemma cast_le_inv_log_two_mul_log (m L : ℕ) (hm : 0 < m) :
    (L : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (m * 2 ^ L : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hlog_le := Real.log_le_log hpow (show (2 : ℝ) ^ L ≤ m * 2 ^ L by nlinarith)
  rw [Real.log_pow] at hlog_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_pos.mpr hlog2).le
  have hc : (Real.log 2)⁻¹ * ((L : ℝ) * Real.log 2) = L := by
    rw [mul_comm (L : ℝ), ← mul_assoc, inv_mul_cancel₀ hlog2.ne', one_mul]
  linarith

private lemma log_uniform_nonneg (m L : ℕ) (hm : 0 < m) : 0 ≤ Real.log (m * 2 ^ L : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
  exact Real.log_nonneg (by nlinarith)

private lemma isBigO_of_bound_atTop {f g h : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ L : ℕ, 1 ≤ L → 0 ≤ f L ∧ f L ≤ C * g L) (hgh : g =O[Filter.atTop] h) :
    f =O[Filter.atTop] h := by
  rcases Asymptotics.isBigO_iff.mp hgh with ⟨K, hK⟩
  rcases Filter.eventually_atTop.mp hK with ⟨N₀, hN₀⟩
  refine Asymptotics.isBigO_iff.mpr
    ⟨C * max K 0, Filter.eventually_atTop.mpr ⟨max N₀ 1, fun L hL ↦ ?_⟩⟩
  obtain ⟨hf0, hfle⟩ := hfg L (le_of_max_le_right hL)
  rw [Real.norm_of_nonneg hf0]
  have hg_le : g L ≤ ‖g L‖ := by rw [Real.norm_eq_abs]; exact le_abs_self (g L)
  have hmax : K * ‖h L‖ ≤ max K 0 * ‖h L‖ :=
    mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _)
  calc f L ≤ C * ‖g L‖ := le_trans hfle (mul_le_mul_of_nonneg_left hg_le hC)
    _ ≤ C * (max K 0 * ‖h L‖) :=
        mul_le_mul_of_nonneg_left (le_trans (hN₀ L (le_of_max_le_left hL)) hmax) hC
    _ = (C * max K 0) * ‖h L‖ := by ring

private lemma isBigO_r_N_L (m r : ℕ) (hm : 0 < m) :
    (fun L : ℕ ↦ (r : ℝ) * (m * 2 ^ L : ℝ) * (L : ℝ)) =O[Filter.atTop]
      (fun L : ℕ ↦ (r : ℝ) * (m * 2 ^ L : ℝ) * Real.log (m * 2 ^ L : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(Real.log 2)⁻¹, Filter.eventually_atTop.mpr ⟨1, fun L _ ↦ ?_⟩⟩
  have hlog_nn : 0 ≤ Real.log (m * 2 ^ L : ℝ) := log_uniform_nonneg m L hm
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left (cast_le_inv_log_two_mul_log m L hm)
    (show 0 ≤ (r : ℝ) * (m * 2 ^ L : ℝ) by positivity)
  linarith

private lemma isBigO_r_sq_N_L_sq (m r : ℕ) (hm : 0 < m) :
    (fun L : ℕ ↦ (r : ℝ) ^ 2 * (m * 2 ^ L : ℝ) * (L : ℝ) ^ 2) =O[Filter.atTop]
      (fun L : ℕ ↦ (r : ℝ) ^ 2 * (m * 2 ^ L : ℝ) * (Real.log (m * 2 ^ L : ℝ)) ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr
    ⟨((Real.log 2)⁻¹) ^ 2, Filter.eventually_atTop.mpr ⟨1, fun L _ ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hL_le := cast_le_inv_log_two_mul_log m L hm
  have hsq : (L : ℝ) ^ 2 ≤ ((Real.log 2)⁻¹ * Real.log (m * 2 ^ L : ℝ)) ^ 2 := by
    nlinarith [mul_self_le_mul_self (show (0 : ℝ) ≤ (L : ℝ) by positivity) hL_le]
  have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (r : ℝ) ^ 2 * (m * 2 ^ L : ℝ) by positivity)
  linarith

end Helpers

/-! ### 2. Theorem 2: HODLR storage count, asymptotics, and discrepancy -/

section StorageComplexity

/-- Exact total number of scalar entries across all `2 ^ L` leaf diagonal blocks `F.leafDiag α`. -/
def leafDiagEntryCount {N L : ℕ} (T : ClusterTree N L) : ℕ :=
  ∑ α : Fin (2 ^ L),
    Fintype.card (T.nodes ⟨L, Nat.lt_succ_self L⟩ α × T.nodes ⟨L, Nat.lt_succ_self L⟩ α)
theorem leafDiagEntryCount_def {N L : ℕ} (T : ClusterTree N L) :
    leafDiagEntryCount T = ∑ α : Fin (2 ^ L),
      Fintype.card (T.nodes ⟨L, Nat.lt_succ_self L⟩ α × T.nodes ⟨L, Nat.lt_succ_self L⟩ α) := by rfl

theorem leafDiagEntryCount_eq_sum_card_sq {N L : ℕ} (T : ClusterTree N L) :
    leafDiagEntryCount T = ∑ α : Fin (2 ^ L), (T.nodes ⟨L, Nat.lt_succ_self L⟩ α).card ^ 2 := by
  rw [leafDiagEntryCount_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.card_prod, Fintype.card_coe, sq]

/-- Exact entry count of `concatLeftBases F` (`U_big`/`Y_big`) or `concatRightBases F` (`V_big`). -/
def concatBasisEntryCount (N L r : ℕ) : ℕ := Fintype.card (Fin N × Fin (L * r))
theorem concatBasisEntryCount_def (N L r : ℕ) :
    concatBasisEntryCount N L r = Fintype.card (Fin N × Fin (L * r)) := by rfl

@[simp]
theorem concatBasisEntryCount_eq (N L r : ℕ) : concatBasisEntryCount N L r = N * (L * r) := by
  rw [concatBasisEntryCount_def, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Off-diagonal basis storage (`U_big`/`Y_big` and `V_big`) equals `2 r N L` (`main.tex:1246`). -/
theorem two_mul_concatBasisEntryCount (N L r : ℕ) :
    2 * concatBasisEntryCount N L r = 2 * r * N * L := by rw [concatBasisEntryCount_eq]; ring

/-- Primary HODLR storage entry count: leaf diagonal blocks plus `U_big`/`Y_big` and `V_big`. -/
def hodlrStorageEntries {N L : ℕ} (T : ClusterTree N L) (r : ℕ) : ℕ :=
  leafDiagEntryCount T + 2 * concatBasisEntryCount N L r
theorem hodlrStorageEntries_def {N L : ℕ} (T : ClusterTree N L) (r : ℕ) :
    hodlrStorageEntries T r = leafDiagEntryCount T + 2 * concatBasisEntryCount N L r := by rfl

/-- `hodlrStorageEntries T r` equals the cardinality of the disjoint index space of
`(F.leafDiag, concatLeftBases F, concatRightBases F)`. -/
theorem card_hodlrStorageIndex_eq {N L : ℕ} (T : ClusterTree N L) (r : ℕ) :
    Fintype.card (((α : Fin (2 ^ L)) × T.nodes ⟨L, Nat.lt_succ_self L⟩ α ×
        T.nodes ⟨L, Nat.lt_succ_self L⟩ α) ⊕
      (Fin N × Fin (L * r)) ⊕ (Fin N × Fin (L * r))) = hodlrStorageEntries T r := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, hodlrStorageEntries_def,
    leafDiagEntryCount_def, concatBasisEntryCount_def]; ring

/-- Auxiliary storage count for the `2 ^ ℓ` coupling matrices `K_{ℓ, γ}` across `ℓ : Fin L`. -/
def couplingLUStorageEntries (L r : ℕ) : ℕ :=
  ∑ ℓ : Fin L, 2 ^ ℓ.val * Fintype.card ((Fin r ⊕ Fin r) × (Fin r ⊕ Fin r))
theorem couplingLUStorageEntries_def (L r : ℕ) :
    couplingLUStorageEntries L r =
      ∑ ℓ : Fin L, 2 ^ ℓ.val * Fintype.card ((Fin r ⊕ Fin r) × (Fin r ⊕ Fin r)) := by rfl

/-- Closed form `4 * r ^ 2 * (2 ^ L - 1)` for auxiliary coupling LU storage (`main.tex:602`). -/
theorem couplingLUStorageEntries_eq (L r : ℕ) :
    couplingLUStorageEntries L r = 4 * r ^ 2 * (2 ^ L - 1) := by
  rw [couplingLUStorageEntries_def]
  have hcard : Fintype.card ((Fin r ⊕ Fin r) × (Fin r ⊕ Fin r)) = 4 * r ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; ring
  simp_rw [hcard, ← Finset.sum_mul, sum_two_pow_fin]; ring

/-- On `uniformClusterTree m L hm`, leaf diagonal blocks store `m * (m * 2 ^ L)` entries. -/
theorem leafDiagEntryCount_uniform (m L : ℕ) (hm : 0 < m) :
    leafDiagEntryCount (uniformClusterTree m L hm) = m * (m * 2 ^ L) := by
  rw [leafDiagEntryCount_eq_sum_card_sq]; simp_rw [uniformClusterTree_leaf_card m L hm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

theorem leafDiagEntryCount_uniform_sq (m L : ℕ) (hm : 0 < m) :
    leafDiagEntryCount (uniformClusterTree m L hm) = m ^ 2 * 2 ^ L := by
  rw [leafDiagEntryCount_uniform]; ring

/-- **Theorem 2 (Repaired exact storage formula)**: primary storage on
`uniformClusterTree m L hm` (`N = m * 2 ^ L`) equals `m N + 2 r N L`. -/
theorem hodlrStorageEntries_uniform_eq (m L r : ℕ) (hm : 0 < m) :
    hodlrStorageEntries (uniformClusterTree m L hm) r =
      m * (m * 2 ^ L) + 2 * r * (m * 2 ^ L) * L := by
  rw [hodlrStorageEntries_def, leafDiagEntryCount_uniform m L hm, two_mul_concatBasisEntryCount]

/-- **Theorem 2 Discrepancy**: for `m > 0`, `r > 0`, `L > 0`, `hodlrStorageEntries` strictly
exceeds the literal printed formula `m N + r N L` (`main.tex:1254`). -/
theorem storage_theorem2_discrepancy (m L r : ℕ) (hm : 0 < m) (hr : 0 < r) (hL : 0 < L) :
    hodlrStorageEntries (uniformClusterTree m L hm) r ≠
      m * (m * 2 ^ L) + r * (m * 2 ^ L) * L := by
  rw [hodlrStorageEntries_uniform_eq]
  have hrNL := Nat.mul_pos (Nat.mul_pos hr (Nat.mul_pos hm (Nat.two_pow_pos L))) hL
  have h2 : 2 * r * (m * 2 ^ L) * L = r * (m * 2 ^ L) * L + r * (m * 2 ^ L) * L := by ring
  omega

/-- Concrete `m = 1, L = 1, r = 1` (`N = 2`) counterexample to `m N + r N L` (`main.tex:1254`). -/
theorem storage_theorem2_counterexample :
    hodlrStorageEntries (uniformClusterTree 1 1 Nat.one_pos) 1 = 6 ∧
      1 * (1 * 2 ^ 1) + 1 * (1 * 2 ^ 1) * 1 = 4 ∧
      hodlrStorageEntries (uniformClusterTree 1 1 Nat.one_pos) 1 ≠
        1 * (1 * 2 ^ 1) + 1 * (1 * 2 ^ 1) * 1 ∧
      2 * hodlrStorageEntries (uniformClusterTree 1 1 Nat.one_pos) 1 =
        2 * 1 * (1 * 2 ^ 1) + 4 * 1 * (1 * 2 ^ 1) * 1 := by
  rw [hodlrStorageEntries_uniform_eq]; decide

/-- **Theorem 2 Asymptotics**: for fixed `m > 0` and `r > 0`, primary HODLR
storage scales as `O(r N log N)` as `L → ∞`. -/
theorem hodlrStorageEntries_isBigO (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (fun L : ℕ ↦ (hodlrStorageEntries (uniformClusterTree m L hm) r : ℝ)) =O[Filter.atTop]
      (fun L : ℕ ↦ (r : ℝ) * (m * 2 ^ L : ℝ) * Real.log (m * 2 ^ L : ℝ)) := by
  refine isBigO_of_bound_atTop (C := (m : ℝ) + 2) (by positivity) (fun L hL ↦ ?_)
    (isBigO_r_N_L m r hm)
  rw [hodlrStorageEntries_uniform_eq]; push_cast; refine ⟨by positivity, ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (r : ℝ) * L by nlinarith)
    (show 0 ≤ (m : ℝ) * ((m : ℝ) * (2 : ℝ) ^ L) by positivity)
  linarith

/-- Total HODLR storage including auxiliary coupling LU matrices also scales as `O(r N log N)`. -/
theorem hodlrStorageEntries_add_couplingLU_isBigO (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (fun L : ℕ ↦ ((hodlrStorageEntries (uniformClusterTree m L hm) r +
      couplingLUStorageEntries L r : ℕ) : ℝ)) =O[Filter.atTop]
      (fun L : ℕ ↦ (r : ℝ) * (m * 2 ^ L : ℝ) * Real.log (m * 2 ^ L : ℝ)) := by
  refine isBigO_of_bound_atTop (C := (m : ℝ) + 2 + 4 * (r : ℝ)) (by positivity)
    (fun L hL ↦ ?_) (isBigO_r_N_L m r hm)
  have hcoupl_le : couplingLUStorageEntries L r ≤ 4 * r ^ 2 * 2 ^ L := by
    rw [couplingLUStorageEntries_eq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hcast_le : ((hodlrStorageEntries (uniformClusterTree m L hm) r +
      couplingLUStorageEntries L r : ℕ) : ℝ) ≤
      ((hodlrStorageEntries (uniformClusterTree m L hm) r + 4 * r ^ 2 * 2 ^ L : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_left hcoupl_le _
  refine ⟨by positivity, le_trans hcast_le ?_⟩
  rw [hodlrStorageEntries_uniform_eq]; push_cast
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (r : ℝ) * L by nlinarith)
    (show 0 ≤ (m : ℝ) * ((m : ℝ) * (2 : ℝ) ^ L) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (m : ℝ) * L by nlinarith)
    (show 0 ≤ 4 * (r : ℝ) ^ 2 * (2 : ℝ) ^ L by positivity)
  linarith

end StorageComplexity

/-! ### 3. Theorem 3: Factorization flop counts, asymptotics, and level-index discrepancy -/

section FactorizationComplexity

/-- Textbook LU factorization cost `(2 / 3) n ^ 3` on an `n × n` dense matrix (`main.tex:1265`). -/
noncomputable def luFactorFlops (n : ℕ) : ℝ := (2 / 3 : ℝ) * (n : ℝ) ^ 3
theorem luFactorFlops_def (n : ℕ) : luFactorFlops n = (2 / 3 : ℝ) * (n : ℝ) ^ 3 := by rfl

/-- Textbook LU triangular solve cost `2 n ^ 2 * nrhs` for `nrhs` columns (`main.tex:1265`). -/
def luSolveFlops (n nrhs : ℕ) : ℝ := 2 * (n : ℝ) ^ 2 * (nrhs : ℝ)
theorem luSolveFlops_def (n nrhs : ℕ) : luSolveFlops n nrhs = 2 * (n : ℝ) ^ 2 * (nrhs : ℝ) := by rfl

/-- Textbook `n × k` by `k × p` matrix-matrix product cost `2 k n p` (`main.tex:1268`). -/
def gemmFlops (n k p : ℕ) : ℝ := 2 * (k : ℝ) * (n : ℝ) * (p : ℝ)
theorem gemmFlops_def (n k p : ℕ) : gemmFlops n k p = 2 * (k : ℝ) * (n : ℝ) * (p : ℝ) := by rfl

/-- Leaf-level flop count of Algorithm 1 (lines 3–4 of `\label{a:fact}`). -/
noncomputable def leafFactorizeFlops {N L : ℕ} (T : ClusterTree N L) (r : ℕ) : ℝ :=
  ∑ α : Fin (2 ^ L),
    (luFactorFlops (T.nodes ⟨L, Nat.lt_succ_self L⟩ α).card +
      luSolveFlops (T.nodes ⟨L, Nat.lt_succ_self L⟩ α).card (L * r))
theorem leafFactorizeFlops_def {N L : ℕ} (T : ClusterTree N L) (r : ℕ) :
    leafFactorizeFlops T r = ∑ α : Fin (2 ^ L),
      (luFactorFlops (T.nodes ⟨L, Nat.lt_succ_self L⟩ α).card +
        luSolveFlops (T.nodes ⟨L, Nat.lt_succ_self L⟩ α).card (L * r)) := by rfl

/-- Level-`ℓ` prefix-update gemm flop count in `\eqref{e:node1}` and `\eqref{e:node2}`. -/
def levelPrefixUpdateFlops {N L : ℕ} (T : ClusterTree N L) (r : ℕ) (ℓ : Fin L) : ℝ :=
  ∑ γ : Fin (2 ^ ℓ.val),
    (let nα := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)).card
     let nβ := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)).card
     gemmFlops r nα (ℓ.val * r) + gemmFlops r nβ (ℓ.val * r) +
       gemmFlops nα r (ℓ.val * r) + gemmFlops nβ r (ℓ.val * r))
theorem levelPrefixUpdateFlops_def {N L : ℕ} (T : ClusterTree N L) (r : ℕ) (ℓ : Fin L) :
    levelPrefixUpdateFlops T r ℓ = ∑ γ : Fin (2 ^ ℓ.val),
      (let nα := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)).card
       let nβ := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)).card
       gemmFlops r nα (ℓ.val * r) + gemmFlops r nβ (ℓ.val * r) +
         gemmFlops nα r (ℓ.val * r) + gemmFlops nβ r (ℓ.val * r)) := by rfl

/-- Level-`ℓ` self-Gram gemm flop count forming `V_αᴴ Y_α` and `V_βᴴ Y_β` in `K_γ`. -/
def levelSelfGramFlops {N L : ℕ} (T : ClusterTree N L) (r : ℕ) (ℓ : Fin L) : ℝ :=
  ∑ γ : Fin (2 ^ ℓ.val),
    (let nα := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)).card
     let nβ := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)).card
     gemmFlops r nα r + gemmFlops r nβ r)
theorem levelSelfGramFlops_def {N L : ℕ} (T : ClusterTree N L) (r : ℕ) (ℓ : Fin L) :
    levelSelfGramFlops T r ℓ = ∑ γ : Fin (2 ^ ℓ.val),
      (let nα := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)).card
       let nβ := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)).card
       gemmFlops r nα r + gemmFlops r nβ r) := by rfl

/-- Level-`ℓ` dense `(2 r) × (2 r)` coupling LU factorization and `ℓ * r`-RHS solve flop count. -/
noncomputable def levelCouplingLUFlops {L : ℕ} (r : ℕ) (ℓ : Fin L) : ℝ :=
  ∑ _γ : Fin (2 ^ ℓ.val), (luFactorFlops (2 * r) + luSolveFlops (2 * r) (ℓ.val * r))
theorem levelCouplingLUFlops_def {L : ℕ} (r : ℕ) (ℓ : Fin L) :
    levelCouplingLUFlops r ℓ =
      ∑ _γ : Fin (2 ^ ℓ.val), (luFactorFlops (2 * r) + luSolveFlops (2 * r) (ℓ.val * r)) := by rfl

/-- Dominant factorization flop count: leaf LU plus `\eqref{e:node1}`–`\eqref{e:node2}` gemms. -/
noncomputable def factorizationDominantFlops {N L : ℕ} (T : ClusterTree N L) (r : ℕ) : ℝ :=
  leafFactorizeFlops T r + ∑ ℓ : Fin L, levelPrefixUpdateFlops T r ℓ
theorem factorizationDominantFlops_def {N L : ℕ} (T : ClusterTree N L) (r : ℕ) :
    factorizationDominantFlops T r =
      leafFactorizeFlops T r + ∑ ℓ : Fin L, levelPrefixUpdateFlops T r ℓ := by rfl

/-- All-gemm + leaf-LU factorization flop count, adding the `K_γ` self-Gram products. -/
noncomputable def factorizationAllGemmFlops {N L : ℕ} (T : ClusterTree N L) (r : ℕ) : ℝ :=
  factorizationDominantFlops T r + ∑ ℓ : Fin L, levelSelfGramFlops T r ℓ
theorem factorizationAllGemmFlops_def {N L : ℕ} (T : ClusterTree N L) (r : ℕ) :
    factorizationAllGemmFlops T r =
      factorizationDominantFlops T r + ∑ ℓ : Fin L, levelSelfGramFlops T r ℓ := by rfl

/-- Complete Algorithm 1 flop count including all `(2 r) × (2 r)` coupling LU operations. -/
noncomputable def factorizationTotalFlops {N L : ℕ} (T : ClusterTree N L) (r : ℕ) : ℝ :=
  factorizationAllGemmFlops T r + ∑ ℓ : Fin L, levelCouplingLUFlops r ℓ
theorem factorizationTotalFlops_def {N L : ℕ} (T : ClusterTree N L) (r : ℕ) :
    factorizationTotalFlops T r =
      factorizationAllGemmFlops T r + ∑ ℓ : Fin L, levelCouplingLUFlops r ℓ := by rfl

/-- Closed form `(2 / 3) m ^ 2 N + 2 m r N L` for leaf-level factorization (`main.tex:1263`). -/
theorem leafFactorizeFlops_uniform_eq (m L r : ℕ) (hm : 0 < m) :
    leafFactorizeFlops (uniformClusterTree m L hm) r =
      (2 / 3 : ℝ) * (m : ℝ) ^ 2 * (m * 2 ^ L : ℝ) +
        2 * (m : ℝ) * (r : ℝ) * (m * 2 ^ L : ℝ) * (L : ℝ) := by
  rw [leafFactorizeFlops_def]; simp_rw [uniformClusterTree_leaf_card m L hm, luFactorFlops_def,
    luSolveFlops_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- On every `T : ClusterTree N L`, level-`ℓ` prefix-update gemms sum to `4 r ^ 2 N ℓ`
(`main.tex:1271`). -/
theorem levelPrefixUpdateFlops_eq {N L : ℕ} (T : ClusterTree N L) (r : ℕ) (ℓ : Fin L) :
    levelPrefixUpdateFlops T r ℓ = 4 * (r : ℝ) ^ 2 * (N : ℝ) * (ℓ.val : ℝ) := by
  calc levelPrefixUpdateFlops T r ℓ = ∑ γ : Fin (2 ^ ℓ.val), 4 * (r : ℝ) ^ 2 * (ℓ.val : ℝ) *
          (((T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)).card : ℝ) +
            ((T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)).card : ℝ)) := by
        rw [levelPrefixUpdateFlops_def]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [gemmFlops]; push_cast; ring
    _ = 4 * (r : ℝ) ^ 2 * (N : ℝ) * (ℓ.val : ℝ) := by
        rw [← Finset.mul_sum, sum_children_card_real]; ring

/-- On every `T : ClusterTree N L`, level-`ℓ` self-Gram gemms sum to `2 r ^ 2 N`. -/
theorem levelSelfGramFlops_eq {N L : ℕ} (T : ClusterTree N L) (r : ℕ) (ℓ : Fin L) :
    levelSelfGramFlops T r ℓ = 2 * (r : ℝ) ^ 2 * (N : ℝ) := by
  calc levelSelfGramFlops T r ℓ = ∑ γ : Fin (2 ^ ℓ.val), 2 * (r : ℝ) ^ 2 *
          (((T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)).card : ℝ) +
            ((T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)).card : ℝ)) := by
        rw [levelSelfGramFlops_def]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [gemmFlops]; ring
    _ = 2 * (r : ℝ) ^ 2 * (N : ℝ) := by rw [← Finset.mul_sum, sum_children_card_real]

/-- **Theorem 3 (Repaired `\eqref{e:node1}`–`\eqref{e:node2}` dominant flop formula)**: summing
`4 r ^ 2 N ℓ` over `0 ≤ ℓ < L` gives `(2 / 3) m ^ 2 N + 2 m r N L + 2 r ^ 2 N (L ^ 2 - L)`. -/
theorem factorizationDominantFlops_uniform_eq (m L r : ℕ) (hm : 0 < m) :
    factorizationDominantFlops (uniformClusterTree m L hm) r =
      (2 / 3 : ℝ) * (m : ℝ) ^ 2 * (m * 2 ^ L : ℝ) +
        2 * (m : ℝ) * (r : ℝ) * (m * 2 ^ L : ℝ) * (L : ℝ) +
        2 * (r : ℝ) ^ 2 * (m * 2 ^ L : ℝ) * ((L : ℝ) ^ 2 - (L : ℝ)) := by
  rw [factorizationDominantFlops_def, leafFactorizeFlops_uniform_eq m L r hm]
  simp_rw [levelPrefixUpdateFlops_eq, ← Finset.mul_sum, sum_fin_val_real]; push_cast; ring

/-- **Theorem 3 (All-gemm exact flop formula)**: including `2 r ^ 2 N` self-Gram flops per level
`0 ≤ ℓ < L` gives `(2 / 3) m ^ 2 N + 2 m r N L + 2 r ^ 2 N L ^ 2`. -/
theorem factorizationAllGemmFlops_uniform_eq (m L r : ℕ) (hm : 0 < m) :
    factorizationAllGemmFlops (uniformClusterTree m L hm) r =
      (2 / 3 : ℝ) * (m : ℝ) ^ 2 * (m * 2 ^ L : ℝ) +
        2 * (m : ℝ) * (r : ℝ) * (m * 2 ^ L : ℝ) * (L : ℝ) +
        2 * (r : ℝ) ^ 2 * (m * 2 ^ L : ℝ) * (L : ℝ) ^ 2 := by
  rw [factorizationAllGemmFlops_def, factorizationDominantFlops_uniform_eq m L r hm]
  simp_rw [levelSelfGramFlops_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Algebraic evaluation of the `1`-to-`L` sum displayed in Theorem 3 (`main.tex:1280–1281`). -/
theorem paperDisplayedLevelSum_eq (N L r : ℕ) :
    (∑ ℓ ∈ Finset.Icc 1 L, (4 * (r : ℝ) ^ 2 * (N : ℝ) * (ℓ : ℝ))) =
      2 * (r : ℝ) ^ 2 * (N : ℝ) * ((L : ℝ) + (L : ℝ) ^ 2) := by
  rw [← Finset.mul_sum, sum_Icc_one_real]; ring

/-- Concrete `m = 1, L = 1, r = 1` (`N = 2`) counterexample to the `1`-to-`L` level sum in
Theorem 3 (`main.tex:1280–1281`): prefix-update gemms sum to `0` and all-gemm level flops sum to
`4`, both strictly less than the displayed `1`-to-`L` sum `8`. -/
theorem factorization_theorem3_level_index_counterexample :
    (∑ ℓ : Fin 1, levelPrefixUpdateFlops (uniformClusterTree 1 1 Nat.one_pos) 1 ℓ) = 0 ∧
      (∑ ℓ : Fin 1, (levelPrefixUpdateFlops (uniformClusterTree 1 1 Nat.one_pos) 1 ℓ +
        levelSelfGramFlops (uniformClusterTree 1 1 Nat.one_pos) 1 ℓ)) = 4 ∧
      (∑ ℓ ∈ Finset.Icc (1 : ℕ) 1, (4 * (1 : ℝ) ^ 2 * ((1 * 2 ^ 1 : ℕ) : ℝ) * (ℓ : ℝ))) = 8 ∧
      (∑ ℓ : Fin 1, (levelPrefixUpdateFlops (uniformClusterTree 1 1 Nat.one_pos) 1 ℓ +
        levelSelfGramFlops (uniformClusterTree 1 1 Nat.one_pos) 1 ℓ)) <
        (∑ ℓ ∈ Finset.Icc (1 : ℕ) 1, (4 * (1 : ℝ) ^ 2 * ((1 * 2 ^ 1 : ℕ) : ℝ) * (ℓ : ℝ))) := by
  simp_rw [levelPrefixUpdateFlops_eq, levelSelfGramFlops_eq]
  simp only [Finset.Icc_self, Finset.sum_singleton, Fin.sum_univ_one, Fin.val_zero]; norm_num

/-- **Theorem 3 Asymptotics (Total flops)**: for fixed `m > 0` and `r > 0`,
`factorizationTotalFlops` scales as `O(r ^ 2 N log ^ 2 N)` as `L → ∞`. -/
theorem factorizationTotalFlops_isBigO (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (fun L : ℕ ↦ factorizationTotalFlops (uniformClusterTree m L hm) r) =O[Filter.atTop]
      (fun L : ℕ ↦ (r : ℝ) ^ 2 * (m * 2 ^ L : ℝ) * (Real.log (m * 2 ^ L : ℝ)) ^ 2) := by
  refine isBigO_of_bound_atTop
    (C := (2 / 3 : ℝ) * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 2 + 14 * (r : ℝ)) (by positivity)
    (fun L hL ↦ ?_) (isBigO_r_sq_N_L_sq m r hm)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hcoupl_term : ∀ ℓ : Fin L,
      levelCouplingLUFlops r ℓ ≤ (2 : ℝ) ^ ℓ.val * (14 * (r : ℝ) ^ 3 * (L : ℝ)) := fun ℓ ↦ by
    rw [levelCouplingLUFlops_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, luFactorFlops_def, luSolveFlops_def]; push_cast
    have hℓL : (ℓ.val : ℝ) ≤ L := by exact_mod_cast ℓ.isLt.le
    have hmul := mul_le_mul_of_nonneg_left (show (16 / 3 : ℝ) + 8 * ℓ.val ≤ 14 * L by linarith)
      (show 0 ≤ (2 : ℝ) ^ ℓ.val * (r : ℝ) ^ 3 by positivity)
    linarith
  have hcoupl_sum : (∑ ℓ : Fin L, levelCouplingLUFlops r ℓ) ≤
      14 * (r : ℝ) ^ 3 * (L : ℝ) * (2 : ℝ) ^ L :=
    calc (∑ ℓ : Fin L, levelCouplingLUFlops r ℓ)
        ≤ ∑ ℓ : Fin L, (2 : ℝ) ^ ℓ.val * (14 * (r : ℝ) ^ 3 * (L : ℝ)) :=
          Finset.sum_le_sum fun ℓ _ ↦ hcoupl_term ℓ
      _ ≤ (2 : ℝ) ^ L * (14 * (r : ℝ) ^ 3 * (L : ℝ)) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_two_pow_fin_real_le L) (by positivity)
      _ = 14 * (r : ℝ) ^ 3 * (L : ℝ) * (2 : ℝ) ^ L := by ring
  have hsum_nn : 0 ≤ ∑ ℓ : Fin L, levelCouplingLUFlops r ℓ := Finset.sum_nonneg fun _ _ ↦ by
    rw [levelCouplingLUFlops_def]
    exact Finset.sum_nonneg fun _ _ ↦ by rw [luFactorFlops_def, luSolveFlops_def]; positivity
  rw [factorizationTotalFlops_def, factorizationAllGemmFlops_uniform_eq]; refine ⟨by positivity, ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
  have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (r : ℝ) ^ 2 * (L : ℝ) ^ 2 by nlinarith)
    (show 0 ≤ (2 / 3 : ℝ) * (m : ℝ) ^ 2 * (m * 2 ^ L : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (show (L : ℝ) ≤ (r : ℝ) * (L : ℝ) ^ 2 by nlinarith)
    (show 0 ≤ 2 * (m : ℝ) * (r : ℝ) * (m * 2 ^ L : ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show (L : ℝ) ≤ (m : ℝ) * (L : ℝ) ^ 2 by nlinarith)
    (show 0 ≤ 14 * (r : ℝ) ^ 3 * (2 : ℝ) ^ L by positivity)
  linarith

/-- **Theorem 3 Asymptotics (Dominant flops)**: for fixed `m > 0` and `r > 0`,
`factorizationDominantFlops` scales as `O(r ^ 2 N log ^ 2 N)` as `L → ∞`. -/
theorem factorizationDominantFlops_isBigO (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (fun L : ℕ ↦ factorizationDominantFlops (uniformClusterTree m L hm) r) =O[Filter.atTop]
      (fun L : ℕ ↦ (r : ℝ) ^ 2 * (m * 2 ^ L : ℝ) * (Real.log (m * 2 ^ L : ℝ)) ^ 2) := by
  refine isBigO_of_bound_atTop (C := 1) (by positivity) (fun L _ ↦ ?_)
    (factorizationTotalFlops_isBigO m r hm hr)
  have hpfx : 0 ≤ ∑ ℓ : Fin L, levelPrefixUpdateFlops (uniformClusterTree m L hm) r ℓ :=
    Finset.sum_nonneg fun _ _ ↦ by rw [levelPrefixUpdateFlops_eq]; positivity
  have hdom_nn : 0 ≤ factorizationDominantFlops (uniformClusterTree m L hm) r := by
    rw [factorizationDominantFlops_def, leafFactorizeFlops_uniform_eq]; positivity
  have hgram_nn : 0 ≤ ∑ ℓ : Fin L, levelSelfGramFlops (uniformClusterTree m L hm) r ℓ :=
    Finset.sum_nonneg fun _ _ ↦ by rw [levelSelfGramFlops_eq]; positivity
  have hcoupl_nn : 0 ≤ ∑ ℓ : Fin L, levelCouplingLUFlops r ℓ := Finset.sum_nonneg fun _ _ ↦ by
    rw [levelCouplingLUFlops_def]
    exact Finset.sum_nonneg fun _ _ ↦ by rw [luFactorFlops_def, luSolveFlops_def]; positivity
  rw [factorizationTotalFlops_def, factorizationAllGemmFlops_def]; exact ⟨hdom_nn, by linarith⟩

end FactorizationComplexity

/-! ### 4. Theorem 4: Solution flop counts, twice-storage law, & asymptotics -/

section SolutionComplexity

/-- Leaf-level flop count of Algorithm 2 (line 3 of `\label{a:solve}`). -/
def leafSolveFlops {N L : ℕ} (T : ClusterTree N L) : ℝ :=
  ∑ α : Fin (2 ^ L), luSolveFlops (T.nodes ⟨L, Nat.lt_succ_self L⟩ α).card 1
theorem leafSolveFlops_def {N L : ℕ} (T : ClusterTree N L) :
    leafSolveFlops T =
      ∑ α : Fin (2 ^ L), luSolveFlops (T.nodes ⟨L, Nat.lt_succ_self L⟩ α).card 1 := by rfl

/-- Level-`ℓ` matrix-vector product flop count in `\eqref{e:node3}` and `\eqref{e:node4}`. -/
def levelSolveGemvFlops {N L : ℕ} (T : ClusterTree N L) (r : ℕ) (ℓ : Fin L) : ℝ :=
  ∑ γ : Fin (2 ^ ℓ.val),
    (let nα := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)).card
     let nβ := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)).card
     gemmFlops r nα 1 + gemmFlops r nβ 1 + gemmFlops nα r 1 + gemmFlops nβ r 1)
theorem levelSolveGemvFlops_def {N L : ℕ} (T : ClusterTree N L) (r : ℕ) (ℓ : Fin L) :
    levelSolveGemvFlops T r ℓ = ∑ γ : Fin (2 ^ ℓ.val),
      (let nα := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)).card
       let nβ := (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)).card
       gemmFlops r nα 1 + gemmFlops r nβ 1 + gemmFlops nα r 1 + gemmFlops nβ r 1) := by rfl

/-- Dominant solution-stage flop count: leaf solves plus all level gemvs. -/
def solutionDominantFlops {N L : ℕ} (T : ClusterTree N L) (r : ℕ) : ℝ :=
  leafSolveFlops T + ∑ ℓ : Fin L, levelSolveGemvFlops T r ℓ
theorem solutionDominantFlops_def {N L : ℕ} (T : ClusterTree N L) (r : ℕ) :
    solutionDominantFlops T r = leafSolveFlops T + ∑ ℓ : Fin L, levelSolveGemvFlops T r ℓ := by rfl

/-- Complete Algorithm 2 flop count including the `(2 r) × (2 r)` coupling LU solves. -/
def solutionTotalFlops {N L : ℕ} (T : ClusterTree N L) (r : ℕ) : ℝ :=
  solutionDominantFlops T r + ∑ ℓ : Fin L, (2 ^ ℓ.val : ℝ) * luSolveFlops (2 * r) 1
theorem solutionTotalFlops_def {N L : ℕ} (T : ClusterTree N L) (r : ℕ) :
    solutionTotalFlops T r =
      solutionDominantFlops T r + ∑ ℓ : Fin L, (2 ^ ℓ.val : ℝ) * luSolveFlops (2 * r) 1 := by rfl

/-- Closed form `2 m N` for leaf-level solution work on `uniformClusterTree` (`main.tex:1291`). -/
theorem leafSolveFlops_uniform_eq (m L : ℕ) (hm : 0 < m) :
    leafSolveFlops (uniformClusterTree m L hm) = 2 * (m : ℝ) * (m * 2 ^ L : ℝ) := by
  rw [leafSolveFlops_def]; simp_rw [uniformClusterTree_leaf_card m L hm, luSolveFlops_def]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- On every `T : ClusterTree N L`, level-`ℓ` solution gemvs sum to `4 r N` (`main.tex:1299`). -/
theorem levelSolveGemvFlops_eq {N L : ℕ} (T : ClusterTree N L) (r : ℕ) (ℓ : Fin L) :
    levelSolveGemvFlops T r ℓ = 4 * (r : ℝ) * (N : ℝ) := by
  calc levelSolveGemvFlops T r ℓ
      = ∑ γ : Fin (2 ^ ℓ.val), 4 * (r : ℝ) *
          (((T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ)).card : ℝ) +
            ((T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ)).card : ℝ)) := by
        rw [levelSolveGemvFlops_def]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [gemmFlops]; push_cast; ring
    _ = 4 * (r : ℝ) * (N : ℝ) := by rw [← Finset.mul_sum, sum_children_card_real]

/-- **Theorem 4 (`\label{t:solve}`, Solution cost)**: on `uniformClusterTree m L hm`
(`N = m * 2 ^ L`), solving for a right-hand side requires `2 m N + 4 r N L` dominant operations. -/
theorem solutionDominantFlops_uniform_eq (m L r : ℕ) (hm : 0 < m) :
    solutionDominantFlops (uniformClusterTree m L hm) r =
      2 * (m : ℝ) * (m * 2 ^ L : ℝ) + 4 * (r : ℝ) * (m * 2 ^ L : ℝ) * (L : ℝ) := by
  rw [solutionDominantFlops_def, leafSolveFlops_uniform_eq m L hm]; simp_rw [levelSolveGemvFlops_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **Universal Twice-Storage Identity (`main.tex:1310`)**: on **every** `T : ClusterTree N L`,
dominant solution flops equal twice `hodlrStorageEntries T r`. -/
theorem solutionDominantFlops_eq_two_mul_storage {N L : ℕ} (T : ClusterTree N L) (r : ℕ) :
    solutionDominantFlops T r = 2 * (hodlrStorageEntries T r : ℝ) := by
  rw [solutionDominantFlops_def, hodlrStorageEntries_def, leafSolveFlops_def,
    leafDiagEntryCount_eq_sum_card_sq, two_mul_concatBasisEntryCount]
  simp_rw [luSolveFlops_def, levelSolveGemvFlops_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
  have hleaf : (∑ α : Fin (2 ^ L), 2 * ((T.nodes ⟨L, Nat.lt_succ_self L⟩ α).card : ℝ) ^ 2 * 1) =
      2 * ∑ α : Fin (2 ^ L), ((T.nodes ⟨L, Nat.lt_succ_self L⟩ α).card : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hleaf]; ring

/-- **Theorem 4 Asymptotics (Total flops)**: for fixed `m > 0` and `r > 0`, `solutionTotalFlops`
scales as `O(r N log N)` as `L → ∞`. -/
theorem solutionTotalFlops_isBigO (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (fun L : ℕ ↦ solutionTotalFlops (uniformClusterTree m L hm) r) =O[Filter.atTop]
      (fun L : ℕ ↦ (r : ℝ) * (m * 2 ^ L : ℝ) * Real.log (m * 2 ^ L : ℝ)) := by
  refine isBigO_of_bound_atTop (C := 2 * (m : ℝ) + 4 + 8 * (r : ℝ)) (by positivity)
    (fun L hL ↦ ?_) (isBigO_r_N_L m r hm)
  have hcoupl : (∑ ℓ : Fin L, (2 ^ ℓ.val : ℝ) * luSolveFlops (2 * r) 1) ≤
      8 * (r : ℝ) ^ 2 * (2 : ℝ) ^ L := by
    simp_rw [luSolveFlops_def]; push_cast; rw [← Finset.sum_mul]
    have hmul := mul_le_mul_of_nonneg_right (sum_two_pow_fin_real_le L)
      (show 0 ≤ 2 * (2 * (r : ℝ)) ^ 2 * 1 by positivity)
    linarith
  have hsum_nn : 0 ≤ ∑ ℓ : Fin L, (2 ^ ℓ.val : ℝ) * luSolveFlops (2 * r) 1 :=
    Finset.sum_nonneg fun _ _ ↦ by rw [luSolveFlops_def]; positivity
  rw [solutionTotalFlops_def, solutionDominantFlops_uniform_eq]; refine ⟨by positivity, ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (r : ℝ) * L by nlinarith)
    (show 0 ≤ 2 * (m : ℝ) * (m * 2 ^ L : ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (m : ℝ) * L by nlinarith)
    (show 0 ≤ 8 * (r : ℝ) ^ 2 * (2 : ℝ) ^ L by positivity)
  linarith

/-- **Theorem 4 Asymptotics (Dominant flops)**: for fixed `m > 0` and `r > 0`,
`solutionDominantFlops` scales as `O(r N log N)` as `L → ∞`. -/
theorem solutionDominantFlops_isBigO (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (fun L : ℕ ↦ solutionDominantFlops (uniformClusterTree m L hm) r) =O[Filter.atTop]
      (fun L : ℕ ↦ (r : ℝ) * (m * 2 ^ L : ℝ) * Real.log (m * 2 ^ L : ℝ)) := by
  refine isBigO_of_bound_atTop (C := 1) (by positivity) (fun L _ ↦ ?_)
    (solutionTotalFlops_isBigO m r hm hr)
  have hdom_nn : 0 ≤ solutionDominantFlops (uniformClusterTree m L hm) r := by
    rw [solutionDominantFlops_uniform_eq]; positivity
  have hcoupl_nn : 0 ≤ ∑ ℓ : Fin L, (2 ^ ℓ.val : ℝ) * luSolveFlops (2 * r) 1 :=
    Finset.sum_nonneg fun _ _ ↦ by rw [luSolveFlops_def]; positivity
  rw [solutionTotalFlops_def]; exact ⟨hdom_nn, by linarith⟩

end SolutionComplexity

end Papers.arxiv_2208_06290
