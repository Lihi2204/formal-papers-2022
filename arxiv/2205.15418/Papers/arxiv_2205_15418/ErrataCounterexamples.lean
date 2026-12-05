module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Pritchard, Mark C. Wilson,
   "Asymptotic welfare performance of Boston assignment algorithms", arXiv:2205.15418 (v1),
   https://arxiv.org/abs/2205.15418. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15418.ConvergenceInProb
public import Papers.arxiv_2205_15418.UrnDistributions
public import Papers.arxiv_2205_15418.SerialDictatorship
public import Papers.arxiv_2205_15418.StochasticDominance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Formalization Notes Counterexamples for Pritchard and Wilson (`arXiv:2205.15418v1`)

This module formalizes counterexamples to four source discrepancies in Pritchard and Wilson
(`arXiv:2205.15418v1`):

1. **Printed recurrence in Lemma 4.5 (, `arxiv.tex:839`)**:
   The printed recurrence repeats $u(t; p_1, \dots, p_r)$ instead of $u(t; p_1, \dots, p_{r-1})$
   on the right-hand side. For `ps = [1 / 2, 1 / 2]` and `s = 2`, the true value is `1 / 4`
   whereas the printed right-hand side evaluates to `0` (`errata_lem_G_distn_counterexample`).
2. **Omitted mass conservation in Theorem 6.2 (,
   `arxiv.tex:1248–1261`)**:
   Assuming only pointwise convergence
   $\frac{1}{n} S_n(s, \theta) \to_p \int_0^\theta q_s(\phi)\,d\phi$ and
   $\sum_{s=1}^\infty q_s(\theta) = 1$, without mass conservation
   $\sum_{s=1}^\infty \int_0^\theta q_s(\phi)\,d\phi = \theta$, fails for the genuine hybrid
   assignment mechanism (`hybridMatch`) with `θ = 1`, unit scoring rule `σ_n(s) = 1`, and
   continuous nonnegative densities `hybridCounterQ` (`errata_welfare_asymptotics_counterexample`).
3. **Omitted domain bounds in Theorem 7.5 (,
   `arxiv.tex:1468–1479`)**:
   Part (i) omits `k < n` (`errata_sd_bias_kApproval_counterexample` at `n = 2`, `k = 3`), and
   part (ii) omits `2 ≤ n` (`errata_sd_bias_borda_counterexample` at `n = 1`).
4. **Printed generating-function equation in Remark 4.9 (, `arxiv.tex:908`)**:
   The printed equation omits a factor $y$ in its second term, writing
   $F(x, y)(1 - y) = xy + F(x/e, y)(x - e)$ instead of
   $F(x, y)(1 - y) = xy + y(x - e) F(x/e, y)$ (`errata_rem_sum_urs_counterexample` at
   `x = 1 / 2`, `y = 1 / 2`).

## Main declarations

- `Papers.arxiv_2205_15418.errata_lem_G_distn_counterexample`
- `Papers.arxiv_2205_15418.worstRankIdx`, `Papers.arxiv_2205_15418.worstItem`,
  `Papers.arxiv_2205_15418.hybridAvailBefore`, `Papers.arxiv_2205_15418.hybridMatch`,
  `Papers.arxiv_2205_15418.hybridMatch_bijective`,
  `Papers.arxiv_2205_15418.hybridMatchPerm`,
  `Papers.arxiv_2205_15418.hybridPrefRank`,
  `Papers.arxiv_2205_15418.hybridObtainedCount`,
  `Papers.arxiv_2205_15418.hybridCounterQ`,
  `Papers.arxiv_2205_15418.errata_welfare_asymptotics_counterexample`
- `Papers.arxiv_2205_15418.errata_sd_bias_kApproval_counterexample`
- `Papers.arxiv_2205_15418.errata_sd_bias_borda_counterexample`
- `Papers.arxiv_2205_15418.errata_rem_sum_urs_counterexample`

## Source correspondence

- `arxiv.tex`:  (line 839),
   (line 908),  (lines 1248–1261), and
   (lines 1468–1479).
-/

public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### Counterexample 1: Printed recurrence in Lemma 4.5 (`lem:G_distn`) -/

/-- Counterexample to the printed recurrence in Lemma 4.5: for
`ps = [1 / 2, 1 / 2]` and `s = 2`, `geomConvProb ps 2 = 1 / 4`, whereas substituting `ps` instead
of `ps.dropLast` on the right-hand side yields `0`. -/
theorem errata_lem_G_distn_counterexample :
    ([1 / 2, 1 / 2] : List ℝ).length = 2 ∧
      (∀ p ∈ ([1 / 2, 1 / 2] : List ℝ), (0 : ℝ) < p ∧ p ≤ 1) ∧
      geomConvProb [1 / 2, 1 / 2] 2 = (1 / 4 : ℝ) ∧
      (∑ t ∈ Finset.Ico 1 2,
        geomConvProb [1 / 2, 1 / 2] t * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 - t - 1)) = 0 ∧
      geomConvProb [1 / 2, 1 / 2] 2 ≠
        ∑ t ∈ Finset.Ico 1 2,
          geomConvProb [1 / 2, 1 / 2] t * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 - t - 1) := by
  have hIco : Finset.Ico 1 2 = {1} := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  have hlen : ([1 / 2, 1 / 2] : List ℝ).length = 2 := by simp
  have hdrop : ([1 / 2, 1 / 2] : List ℝ).dropLast = [1 / 2] := by simp
  have hlast : ([1 / 2, 1 / 2] : List ℝ).getLastD 0 = (1 / 2 : ℝ) := by simp
  have h_lhs : geomConvProb [1 / 2, 1 / 2] 2 = (1 / 4 : ℝ) := by
    rw [geomConvProb_recurrence (by simp) (by simp), hlen, hdrop, hlast, hIco,
      Finset.sum_singleton, geomConvProb_singleton (by omega)]
    norm_num
  have h_rhs : (∑ t ∈ Finset.Ico 1 2,
      geomConvProb [1 / 2, 1 / 2] t * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 - t - 1)) = 0 := by
    rw [hIco, Finset.sum_singleton, geomConvProb_eq_zero_of_lt_length (by simp)]
    norm_num
  refine ⟨hlen, ?_, h_lhs, h_rhs, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · rw [h_lhs, h_rhs]; norm_num

/-! ### Counterexample 2: Omitted mass conservation in Theorem 6.2 (`thm:welfare_asymptotics`) -/

/-- The 0-based preference index `σ.symm i` of the least-preferred item `i ∈ S` under permutation
`σ : Equiv.Perm (Fin n)`. -/
def worstRankIdx {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) :
    Fin n :=
  (S.image σ.symm).max' (hS.image σ.symm)

/-- The least-preferred item in a nonempty set `S : Finset (Fin n)` under permutation
`σ : Equiv.Perm (Fin n)`. -/
def worstItem {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) :
    Fin n :=
  σ (worstRankIdx σ S hS)

/-- Unfolding lemma for `worstItem`. -/
theorem worstItem_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) :
    worstItem σ S hS = σ (worstRankIdx σ S hS) := by rfl

/-- Applying `σ.symm` to `worstItem σ S hS` recovers `worstRankIdx σ S hS`. -/
@[simp]
theorem symm_worstItem_eq_worstRankIdx {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : S.Nonempty) :
    σ.symm (worstItem σ S hS) = worstRankIdx σ S hS :=
  σ.symm_apply_apply _

/-- The least-preferred item `worstItem σ S hS` belongs to `S`. -/
theorem worstItem_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) :
    worstItem σ S hS ∈ S := by
  rcases Finset.mem_image.mp (Finset.max'_mem (S.image σ.symm) (hS.image σ.symm)) with
    ⟨i, hiS, h_eq⟩
  dsimp [worstItem, worstRankIdx]; rwa [← h_eq, σ.apply_symm_apply]

/-- Every item `i ∈ S` has preference index `σ.symm i` at most `worstRankIdx σ S hS`. -/
theorem symm_le_worstRankIdx_of_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : S.Nonempty) {i : Fin n} (hi : i ∈ S) :
    σ.symm i ≤ worstRankIdx σ S hS :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem σ.symm hi)

/-- Set of items still available before the `(k + 1)`-th agent (`0`-based index `k`) chooses in
the hybrid best/worst assignment mechanism: agents `k < n / 2` choose `bestItem`, while agents
`k ≥ n / 2` choose `worstItem`. -/
def hybridAvailBefore (n : ℕ) (π : Profile n) : ℕ → Finset (Fin n)
  | 0 => Finset.univ
  | k + 1 =>
    if h : k < n ∧ (hybridAvailBefore n π k).Nonempty then
      if k < n / 2 then
        (hybridAvailBefore n π k).erase
          (bestItem (π ⟨k, h.1⟩) (hybridAvailBefore n π k) h.2)
      else
        (hybridAvailBefore n π k).erase
          (worstItem (π ⟨k, h.1⟩) (hybridAvailBefore n π k) h.2)
    else
      hybridAvailBefore n π k

/-- Base case `k = 0` for `hybridAvailBefore`. -/
theorem hybridAvailBefore_zero (n : ℕ) (π : Profile n) :
    hybridAvailBefore n π 0 = Finset.univ := by rfl

/-- Step equation for `hybridAvailBefore` at `k + 1`. -/
theorem hybridAvailBefore_succ (n : ℕ) (π : Profile n) (k : ℕ) :
    hybridAvailBefore n π (k + 1) =
      if h : k < n ∧ (hybridAvailBefore n π k).Nonempty then
        if k < n / 2 then
          (hybridAvailBefore n π k).erase
            (bestItem (π ⟨k, h.1⟩) (hybridAvailBefore n π k) h.2)
        else
          (hybridAvailBefore n π k).erase
            (worstItem (π ⟨k, h.1⟩) (hybridAvailBefore n π k) h.2)
      else
        hybridAvailBefore n π k := by rfl

/-- After `k` agents (`k ≤ n`) have chosen in the hybrid mechanism, exactly `n - k` items remain
available. -/
theorem card_hybridAvailBefore (n : ℕ) (π : Profile n) {k : ℕ} (hk : k ≤ n) :
    (hybridAvailBefore n π k).card = n - k := by
  induction k with
  | zero => simp [hybridAvailBefore_zero]
  | succ k ih =>
    have hk_lt : k < n := by omega
    have ih_k := ih hk_lt.le
    have h_ne : (hybridAvailBefore n π k).Nonempty := by
      rw [← Finset.card_pos, ih_k]; omega
    have h : k < n ∧ (hybridAvailBefore n π k).Nonempty := ⟨hk_lt, h_ne⟩
    rw [hybridAvailBefore_succ, dite_eq_left h]
    by_cases hhalf : k < n / 2
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hhalf hnot),
        Finset.card_erase_of_mem (bestItem_mem (π ⟨k, hk_lt⟩) _ h_ne), ih_k]
      omega
    · rw [ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt hhalf),
        Finset.card_erase_of_mem (worstItem_mem (π ⟨k, hk_lt⟩) _ h_ne), ih_k]
      omega

/-- For every agent `a : Fin n`, the set of available items `hybridAvailBefore n π a.val` is
nonempty. -/
theorem hybridAvailBefore_nonempty (n : ℕ) (π : Profile n) (a : Fin n) :
    (hybridAvailBefore n π (a : ℕ)).Nonempty := by
  rw [← Finset.card_pos, card_hybridAvailBefore n π a.isLt.le]
  have := a.isLt; omega

/-- Item assigned to agent `a : Fin n` in the hybrid best/worst mechanism. -/
def hybridMatch (n : ℕ) (π : Profile n) (a : Fin n) : Fin n :=
  if (a : ℕ) < n / 2 then
    bestItem (π a) (hybridAvailBefore n π (a : ℕ)) (hybridAvailBefore_nonempty n π a)
  else
    worstItem (π a) (hybridAvailBefore n π (a : ℕ)) (hybridAvailBefore_nonempty n π a)

/-- Unfolding lemma for `hybridMatch`. -/
theorem hybridMatch_def (n : ℕ) (π : Profile n) (a : Fin n) :
    hybridMatch n π a =
      if (a : ℕ) < n / 2 then
        bestItem (π a) (hybridAvailBefore n π (a : ℕ)) (hybridAvailBefore_nonempty n π a)
      else
        worstItem (π a) (hybridAvailBefore n π (a : ℕ)) (hybridAvailBefore_nonempty n π a) := by
  rfl

/-- The item assigned to agent `a` by `hybridMatch` belongs to `hybridAvailBefore n π a.val`. -/
theorem hybridMatch_mem (n : ℕ) (π : Profile n) (a : Fin n) :
    hybridMatch n π a ∈ hybridAvailBefore n π (a : ℕ) := by
  rw [hybridMatch_def]; split_ifs
  · exact bestItem_mem _ _ _
  · exact worstItem_mem _ _ _

private lemma hybridAvailBefore_subset_of_le (n : ℕ) (π : Profile n) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) : hybridAvailBefore n π k₂ ⊆ hybridAvailBefore n π k₁ := by
  induction k₂, hle using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ m _ ih =>
    refine Finset.Subset.trans ?_ ih
    rw [hybridAvailBefore_succ]
    split_ifs <;> first | exact Finset.erase_subset _ _ | exact Finset.Subset.rfl

private lemma hybridMatch_not_mem_succ (n : ℕ) (π : Profile n) (a : Fin n) :
    hybridMatch n π a ∉ hybridAvailBefore n π ((a : ℕ) + 1) := by
  rw [hybridAvailBefore_succ, dite_eq_left ⟨a.isLt, hybridAvailBefore_nonempty n π a⟩,
    hybridMatch_def]
  split_ifs <;> exact Finset.notMem_erase _ _

/-- For every market size `n` and profile `π`, `hybridMatch n π` is a bijection on `Fin n`. -/
theorem hybridMatch_bijective (n : ℕ) (π : Profile n) : Function.Bijective (hybridMatch n π) := by
  refine (Fintype.bijective_iff_injective_and_card (hybridMatch n π)).mpr ⟨fun a₁ a₂ h_eq ↦ ?_, rfl⟩
  by_contra h_ne
  rcases lt_or_gt_of_ne h_ne with hlt | hgt
  · have h_mem : hybridMatch n π a₂ ∈ hybridAvailBefore n π ((a₁ : ℕ) + 1) :=
      hybridAvailBefore_subset_of_le n π (Fin.lt_def.mp hlt) (hybridMatch_mem n π a₂)
    exact hybridMatch_not_mem_succ n π a₁ (h_eq ▸ h_mem)
  · have h_mem : hybridMatch n π a₁ ∈ hybridAvailBefore n π ((a₂ : ℕ) + 1) :=
      hybridAvailBefore_subset_of_le n π (Fin.lt_def.mp hgt) (hybridMatch_mem n π a₁)
    exact hybridMatch_not_mem_succ n π a₂ (h_eq.symm ▸ h_mem)

/-- The bijection `hybridMatch n π` packaged as a permutation `Equiv.Perm (Fin n)`. -/
noncomputable def hybridMatchPerm (n : ℕ) (π : Profile n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (hybridMatch n π) (hybridMatch_bijective n π)

/-- Evaluation of `hybridMatchPerm` equals `hybridMatch`. -/
@[simp]
theorem hybridMatchPerm_apply (n : ℕ) (π : Profile n) (a : Fin n) :
    hybridMatchPerm n π a = hybridMatch n π a := by
  unfold hybridMatchPerm; exact Equiv.ofBijective_apply _ _ _

/-- The 1-based preference rank of the item obtained by agent `a : Fin n` in the hybrid
mechanism. -/
def hybridPrefRank (n : ℕ) (π : Profile n) (a : Fin n) : ℕ :=
  ((π a).symm (hybridMatch n π a) : ℕ) + 1

/-- Unfolding lemma for `hybridPrefRank`. -/
theorem hybridPrefRank_def (n : ℕ) (π : Profile n) (a : Fin n) :
    hybridPrefRank n π a = ((π a).symm (hybridMatch n π a) : ℕ) + 1 := by rfl

/-- Every agent's preference rank under `hybridMatch` lies in `[1, n]`. -/
theorem hybridPrefRank_bounds (n : ℕ) (π : Profile n) (a : Fin n) :
    1 ≤ hybridPrefRank n π a ∧ hybridPrefRank n π a ≤ n := by
  rw [hybridPrefRank_def]; have := ((π a).symm (hybridMatch n π a)).isLt; omega

/-- Number of agents in `initialAgents n θ` matched to their `s`-th preference in the hybrid
mechanism. -/
noncomputable def hybridObtainedCount (n s : ℕ) (θ : ℝ) (π : Profile n) : ℝ :=
  (((initialAgents n θ).filter (fun a ↦ hybridPrefRank n π a = s)).card : ℝ)

/-- Unfolding lemma for `hybridObtainedCount`. -/
theorem hybridObtainedCount_def (n s : ℕ) (θ : ℝ) (π : Profile n) :
    hybridObtainedCount n s θ π =
      (((initialAgents n θ).filter (fun a ↦ hybridPrefRank n π a = s)).card : ℝ) := by rfl

/-- Continuous nonnegative density family for the counterexample to `thm:welfare_asymptotics`:
`q₁(φ) = (1 - φ)³ + φ⁷`, and for `s ≥ 2`, `q_s(φ) = 6 (∫₀^{1/2} q^{SD}_s(ψ) dψ) φ (1 - φ)`. -/
noncomputable def hybridCounterQ : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, φ => (1 - φ) ^ 3 + φ ^ 7
  | s + 2, φ => 6 * (∫ ψ in (0 : ℝ)..(1 / 2 : ℝ), sdQ (s + 2) ψ) * φ * (1 - φ)

/-- Evaluation of `hybridCounterQ` at `s = 0`. -/
@[simp]
theorem hybridCounterQ_zero (φ : ℝ) : hybridCounterQ 0 φ = 0 := by rfl

/-- Evaluation of `hybridCounterQ` at `s = 1`. -/
theorem hybridCounterQ_one (φ : ℝ) : hybridCounterQ 1 φ = (1 - φ) ^ 3 + φ ^ 7 := by rfl

/-- Evaluation of `hybridCounterQ` at `s + 2`. -/
theorem hybridCounterQ_add_two (s : ℕ) (φ : ℝ) :
    hybridCounterQ (s + 2) φ =
      6 * (∫ ψ in (0 : ℝ)..(1 / 2 : ℝ), sdQ (s + 2) ψ) * φ * (1 - φ) := by rfl

private lemma bestItem_congr_set {n : ℕ} (σ : Equiv.Perm (Fin n)) {S₁ S₂ : Finset (Fin n)}
    (h : S₁ = S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    bestItem σ S₁ h₁ = bestItem σ S₂ h₂ := by
  subst h; rfl

private lemma hybridAvailBefore_eq_sdAvailBefore (n : ℕ) (π : Profile n) {k : ℕ}
    (hk : k ≤ n / 2) : hybridAvailBefore n π k = sdAvailBefore n π k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_half : k < n / 2 := by omega
    have hk_lt : k < n := by omega
    have ih_k := ih hk_half.le
    have h_ne : (hybridAvailBefore n π k).Nonempty := by
      rw [← Finset.card_pos, card_hybridAvailBefore n π hk_lt.le]; omega
    have h_sd_ne : (sdAvailBefore n π k).Nonempty := ih_k ▸ h_ne
    rw [hybridAvailBefore_succ, sdAvailBefore_succ, dite_eq_left ⟨hk_lt, h_ne⟩,
      dite_eq_left ⟨hk_lt, h_sd_ne⟩, ite_eq_left_iff.mpr fun hnot ↦ absurd hk_half hnot,
      bestItem_congr_set (π ⟨k, hk_lt⟩) ih_k h_ne h_sd_ne, ih_k]

private lemma hybridPrefRank_eq_sdPrefRank (n : ℕ) (π : Profile n) {a : Fin n}
    (ha : (a : ℕ) < n / 2) : hybridPrefRank n π a = sdPrefRank n π a := by
  rw [hybridPrefRank_def, sdPrefRank_def, hybridMatch_def, sdMatch_def,
    ite_eq_left_iff.mpr fun hnot ↦ absurd ha hnot]
  exact congrArg (fun x ↦ ((π a).symm x : ℕ) + 1)
    (bestItem_congr_set (π a) (hybridAvailBefore_eq_sdAvailBefore n π ha.le) _ _)

private lemma floor_mul_half (n : ℕ) : ⌊(n : ℝ) * (1 / 2 : ℝ)⌋₊ = n / 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have hdiv : 2 * (n / 2) ≤ n ∧ n < 2 * (n / 2 + 1) := by omega
  have h1 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv.1
  have h2 : (n : ℝ) < (2 : ℝ) * (((n / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv.2
  constructor <;> linarith

private lemma mem_initialAgents_half_iff (n : ℕ) (a : Fin n) :
    a ∈ initialAgents n (1 / 2) ↔ (a : ℕ) < n / 2 := by
  rw [mem_initialAgents_iff_lt_floor (by norm_num), floor_mul_half]

private lemma mem_initialAgents_one (n : ℕ) (a : Fin n) : a ∈ initialAgents n 1 := by
  rw [mem_initialAgents_iff_lt_floor zero_le_one, mul_one, Nat.floor_natCast]; exact a.isLt

private lemma sub_le_of_hybridPrefRank_eq_of_ge {n s : ℕ} {π : Profile n} {a : Fin n}
    (ha : n / 2 ≤ (a : ℕ)) (hs : hybridPrefRank n π a = s) : n - s ≤ (a : ℕ) := by
  rw [hybridPrefRank_def, hybridMatch_def, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (by omega)),
    symm_worstItem_eq_worstRankIdx] at hs
  set S := hybridAvailBefore n π (a : ℕ)
  have hs_val : (worstRankIdx (π a) S (hybridAvailBefore_nonempty n π a) : ℕ) + 1 = s := hs
  have hS_sub : (S.image (π a).symm).image Fin.val ⊆ Finset.range s := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨idx, hidx, rfl⟩
    rcases Finset.mem_image.mp hidx with ⟨i, hiS, rfl⟩
    have h_le := symm_le_worstRankIdx_of_mem (π a) S (hybridAvailBefore_nonempty n π a) hiS
    rw [Finset.mem_range]
    exact Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp h_le) (by omega)
  have h_card : ((S.image (π a).symm).image Fin.val).card ≤ s :=
    (Finset.card_le_card hS_sub).trans_eq (Finset.card_range s)
  rw [Finset.card_image_of_injective _ Fin.val_injective,
    Finset.card_image_of_injective _ (π a).symm.injective,
    card_hybridAvailBefore n π a.isLt.le] at h_card
  omega

private lemma card_filter_sub_le (n s : ℕ) :
    (Finset.univ.filter (fun a : Fin n ↦ n - s ≤ (a : ℕ))).card ≤ s := by
  let T : Finset (Fin n) := Finset.univ.filter (fun a : Fin n ↦ n - s ≤ (a : ℕ))
  let f : Fin n → ℕ := fun a ↦ n - 1 - (a : ℕ)
  have h_maps : ∀ a ∈ T, f a ∈ Finset.range s := fun a ha ↦ by
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_range]; dsimp [f]; have := a.isLt; omega
  have h_inj : Set.InjOn f T := fun a₁ _ a₂ _ h_eq ↦ by
    dsimp [f] at h_eq; have := a₁.isLt; have := a₂.isLt; exact Fin.ext (by omega)
  exact (Finset.card_le_card_of_injOn f h_maps h_inj).trans_eq (Finset.card_range s)

private lemma sdObtainedCount_half_le_hybrid (n s : ℕ) (π : Profile n) :
    sdObtainedCount n s (1 / 2) π ≤ hybridObtainedCount n s 1 π := by
  rw [sdObtainedCount_def, hybridObtainedCount_def, Nat.cast_le]
  refine Finset.card_le_card fun a ha ↦ ?_
  rw [Finset.mem_filter] at ha ⊢
  have ha_half : (a : ℕ) < n / 2 := (mem_initialAgents_half_iff n a).mp ha.1
  exact ⟨mem_initialAgents_one n a, by rw [hybridPrefRank_eq_sdPrefRank n π ha_half]; exact ha.2⟩

private lemma hybridObtainedCount_le_sdObtainedCount_half_add (n s : ℕ) (π : Profile n) :
    hybridObtainedCount n s 1 π ≤ sdObtainedCount n s (1 / 2) π + (s : ℝ) := by
  rw [hybridObtainedCount_def, sdObtainedCount_def]
  norm_cast
  let B := (initialAgents n (1 / 2)).filter (fun a ↦ sdPrefRank n π a = s)
  let C := Finset.univ.filter (fun a : Fin n ↦ n - s ≤ (a : ℕ))
  have h_sub : (initialAgents n 1).filter (fun a ↦ hybridPrefRank n π a = s) ⊆ B ∪ C := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_union]
    by_cases ha_half : (a : ℕ) < n / 2
    · left
      rw [Finset.mem_filter]
      exact ⟨(mem_initialAgents_half_iff n a).mpr ha_half,
        by rw [← hybridPrefRank_eq_sdPrefRank n π ha_half]; exact ha.2⟩
    · right
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, sub_le_of_hybridPrefRank_eq_of_ge (not_lt.mp ha_half) ha.2⟩
  exact (Finset.card_le_card h_sub).trans
    ((Finset.card_union_le B C).trans (Nat.add_le_add_left (card_filter_sub_le n s) B.card))

private lemma sum_hybridObtainedCount_one (n : ℕ) (π : Profile n) :
    (∑ s ∈ Finset.Icc 1 n, (1 : ℝ) * hybridObtainedCount n s 1 π) = (n : ℝ) := by
  simp_rw [one_mul, hybridObtainedCount_def]
  rw [← Nat.cast_sum]
  have h_maps : ∀ a ∈ initialAgents n 1, hybridPrefRank n π a ∈ Finset.Icc 1 n := fun a _ ↦
    Finset.mem_Icc.mpr (hybridPrefRank_bounds n π a)
  rw [← Finset.card_eq_sum_card_fiberwise h_maps, card_initialAgents n zero_le_one le_rfl,
    mul_one, Nat.floor_natCast]

private lemma integral_hybridCounterQ {s : ℕ} (hs : 1 ≤ s) :
    (∫ φ in (0 : ℝ)..1, hybridCounterQ s φ) = ∫ ψ in (0 : ℝ)..(1 / 2 : ℝ), sdQ s ψ := by
  rcases eq_or_lt_of_le hs with rfl | hgt
  · let F : ℝ → ℝ := fun φ ↦ -((1 - φ) ^ 4 / 4) + φ ^ 8 / 8
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - φ) ^ 3 + φ ^ 7) φ := by
      intro φ _
      have h1 : HasDerivAt (fun x : ℝ ↦ -((1 - x) ^ 4 / 4)) ((1 - φ) ^ 3) φ :=
        ((((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_id φ)).pow 4).div_const 4).neg.congr_deriv
          (by norm_num; ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 8 / 8) (φ ^ 7) φ :=
        (((hasDerivAt_id φ).pow 8).div_const 8).congr_deriv (by norm_num)
      exact h1.add h2
    have hint : IntervalIntegrable (fun φ : ℝ ↦ (1 - φ) ^ 3 + φ ^ 7) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [show hybridCounterQ 1 = fun φ : ℝ ↦ (1 - φ) ^ 3 + φ ^ 7 from
      funext hybridCounterQ_one, h_int, integral_sdQ le_rfl (1 / 2 : ℝ)]
    norm_num [F]
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
    let G : ℝ → ℝ := fun φ ↦ φ ^ 2 / 2 - φ ^ 3 / 3
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (φ * (1 - φ)) φ := by
      intro φ _
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) φ φ :=
        (((hasDerivAt_id φ).pow 2).div_const 2).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (φ ^ 2) φ :=
        (((hasDerivAt_id φ).pow 3).div_const 3).congr_deriv (by norm_num)
      exact (h1.sub h2).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun φ : ℝ ↦ φ * (1 - φ)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hG : (∫ φ in (0 : ℝ)..1, φ * (1 - φ)) = 1 / 6 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      norm_num [G]
    have h_eq : hybridCounterQ (k + 2) =
        fun φ : ℝ ↦ (6 * ∫ ψ in (0 : ℝ)..(1 / 2 : ℝ), sdQ (k + 2) ψ) * (φ * (1 - φ)) := by
      ext φ; rw [hybridCounterQ_add_two]; ring
    rw [h_eq, intervalIntegral.integral_const_mul, hG]
    ring

private lemma tendstoInProb_eq_of_tendstoInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (h₁ : TendstoInProb P X c₁) (h₂ : TendstoInProb P X c₂) : c₁ = c₂ := by
  by_contra hne
  let ε : ℝ := |c₁ - c₂| / 3
  have h_pos : 0 < |c₁ - c₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hε : 0 < ε := div_pos h_pos (by norm_num)
  have h_sum : Filter.Tendsto
      (fun n ↦ (P n).real {ω | ε < |X n ω - c₁|} + (P n).real {ω | ε < |X n ω - c₂|})
      Filter.atTop (nhds 0) := by
    simpa using (h₁ ε hε).add (h₂ ε hε)
  have h_ge_one : ∀ n : ℕ,
      1 ≤ (P n).real {ω | ε < |X n ω - c₁|} + (P n).real {ω | ε < |X n ω - c₂|} := by
    intro n
    have h_univ : Set.univ ⊆ {ω : Ω n | ε < |X n ω - c₁|} ∪ {ω : Ω n | ε < |X n ω - c₂|} := by
      intro ω _
      by_contra h_not
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h_not
      have h_tri : |c₁ - c₂| ≤ |X n ω - c₁| + |X n ω - c₂| := by
        have := abs_sub_le c₁ (X n ω) c₂
        rwa [abs_sub_comm c₁ (X n ω)] at this
      dsimp [ε] at h_not; linarith
    calc
      (1 : ℝ) = (P n).real Set.univ := probReal_univ.symm
      _ ≤ (P n).real ({ω | ε < |X n ω - c₁|} ∪ {ω | ε < |X n ω - c₂|}) :=
        measureReal_mono h_univ
      _ ≤ (P n).real {ω | ε < |X n ω - c₁|} + (P n).real {ω | ε < |X n ω - c₂|} :=
        measureReal_union_le _ _
  have h_le := le_of_tendsto_of_tendsto' tendsto_const_nhds h_sum h_ge_one
  linarith

/-- Counterexample to the printed Theorem 6.2 when the
omitted mass-conservation condition $\sum_{s=1}^\infty \int_0^\theta q_s(\phi)\,d\phi = \theta$ is
not assumed: using the genuine bijection `hybridMatch` on `Profile n`, `θ = 1`, unit scoring rule
`σ_n(s) = 1`, and continuous nonnegative densities `hybridCounterQ`, all stated hypotheses hold,
yet $\frac{1}{n} W_n(1) \to_p 1 \neq \frac{1}{2} = \sum_{s=1}^\infty \int_0^1 q_s(\phi)\,d\phi$.
-/
theorem errata_welfare_asymptotics_counterexample :
    (∀ n π, Function.Bijective (hybridMatch n π)) ∧
      ((∀ n : ℕ, IsPositionalScoringRule n (fun _ ↦ (1 : ℝ))) ∧
        Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1)) ∧
      (∀ s : ℕ, 1 ≤ s →
        Continuous (hybridCounterQ s) ∧
          ∀ φ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ hybridCounterQ s φ) ∧
      HasSum (fun s : ℕ ↦ hybridCounterQ (s + 1) 1) 1 ∧
      (∀ s : ℕ, 1 ≤ s →
        TendstoInProb (fun n ↦ icMeasure n)
          (fun n π ↦ (1 / (n : ℝ)) * hybridObtainedCount n s 1 π)
          (∫ φ in (0 : ℝ)..1, hybridCounterQ s φ)) ∧
      TendstoInProb (fun n ↦ icMeasure n)
        (fun n π ↦ (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc 1 n, (1 : ℝ) * hybridObtainedCount n s 1 π)
        1 ∧
      ¬ TendstoInProb (fun n ↦ icMeasure n)
        (fun n π ↦ (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc 1 n, (1 : ℝ) * hybridObtainedCount n s 1 π)
        (∑' s : ℕ, (1 : ℝ) * ∫ φ in (0 : ℝ)..1, hybridCounterQ (s + 1) φ) := by
  have h_scoring : (∀ n : ℕ, IsPositionalScoringRule n (fun _ ↦ (1 : ℝ))) ∧
      Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1) :=
    ⟨fun _ ↦ ⟨fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦ le_rfl⟩, tendsto_const_nhds⟩
  have h_reg : ∀ s : ℕ, 1 ≤ s →
      Continuous (hybridCounterQ s) ∧ ∀ φ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ hybridCounterQ s φ := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hgt
    · refine ⟨?_, ?_⟩
      · rw [show hybridCounterQ 1 = fun φ : ℝ ↦ (1 - φ) ^ 3 + φ ^ 7 from
          funext hybridCounterQ_one]
        fun_prop
      · intro φ hφ
        rw [hybridCounterQ_one]
        exact add_nonneg (pow_nonneg (sub_nonneg.mpr hφ.2) 3) (pow_nonneg hφ.1 7)
    · obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
      have h_int_nn : 0 ≤ ∫ ψ in (0 : ℝ)..(1 / 2 : ℝ), sdQ (k + 2) ψ :=
        intervalIntegral.integral_nonneg (by norm_num) fun ψ hψ ↦
          sdQ_nonneg hψ.1 (hψ.2.trans (by norm_num))
      refine ⟨?_, ?_⟩
      · rw [show hybridCounterQ (k + 2) =
            fun φ : ℝ ↦ 6 * (∫ ψ in (0 : ℝ)..(1 / 2 : ℝ), sdQ (k + 2) ψ) * φ * (1 - φ) from
          funext (hybridCounterQ_add_two k)]
        fun_prop
      · intro φ hφ
        rw [hybridCounterQ_add_two]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_int_nn) hφ.1)
          (sub_nonneg.mpr hφ.2)
  have h_hasSum : HasSum (fun s : ℕ ↦ hybridCounterQ (s + 1) 1) 1 := by
    have h_zero : ∀ s ≠ (0 : ℕ), hybridCounterQ (s + 1) 1 = 0 := fun s hs ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := Nat.exists_eq_succ_of_ne_zero hs
      rw [hybridCounterQ_add_two]; ring
    have h0 : hybridCounterQ (0 + 1) 1 = (1 : ℝ) := by rw [zero_add, hybridCounterQ_one]; norm_num
    simpa [h0] using hasSum_single (0 : ℕ) h_zero
  have h_cvg_s : ∀ s : ℕ, 1 ≤ s →
      TendstoInProb (fun n ↦ icMeasure n)
        (fun n π ↦ (1 / (n : ℝ)) * hybridObtainedCount n s 1 π)
        (∫ φ in (0 : ℝ)..1, hybridCounterQ s φ) := by
    intro s hs
    rw [integral_hybridCounterQ hs]
    have hL : TendstoInProb (fun n ↦ icMeasure n)
        (fun n π ↦ (1 / (n : ℝ)) * sdObtainedCount n s (1 / 2) π)
        (∫ ψ in (0 : ℝ)..(1 / 2 : ℝ), sdQ s ψ) :=
      tendstoInProb_sdObtainedCount hs (by norm_num) (by norm_num)
    have h_div : Filter.Tendsto (fun n : ℕ ↦ (s : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (s : ℝ))).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hU : TendstoInProb (fun n ↦ icMeasure n)
        (fun n π ↦ (1 / (n : ℝ)) * sdObtainedCount n s (1 / 2) π + (s : ℝ) / (n : ℝ))
        (∫ ψ in (0 : ℝ)..(1 / 2 : ℝ), sdQ s ψ) := by
      simpa using hL.add (tendstoInProb_of_tendsto (fun n ↦ icMeasure n) h_div)
    refine TendstoInProb.of_le_le hL hU ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn π
      have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left (sdObtainedCount_half_le_hybrid n s π) hn0
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn π
      have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      calc
        (1 / (n : ℝ)) * hybridObtainedCount n s 1 π
            ≤ (1 / (n : ℝ)) * (sdObtainedCount n s (1 / 2) π + (s : ℝ)) :=
          mul_le_mul_of_nonneg_left (hybridObtainedCount_le_sdObtainedCount_half_add n s π) hn0
        _ = (1 / (n : ℝ)) * sdObtainedCount n s (1 / 2) π + (s : ℝ) / (n : ℝ) := by ring
  have h_welfare : TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc 1 n, (1 : ℝ) * hybridObtainedCount n s 1 π)
      1 := by
    refine (tendstoInProb_const (fun n ↦ icMeasure n) 1).congr_eventually ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn π
    rw [sum_hybridObtainedCount_one]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have h_tsum : (∑' s : ℕ, (1 : ℝ) * ∫ φ in (0 : ℝ)..1, hybridCounterQ (s + 1) φ) = 1 / 2 := by
    rw [tsum_congr fun s ↦ by rw [one_mul, integral_hybridCounterQ (by omega : 1 ≤ s + 1)]]
    exact (hasSum_integral_sdQ (by norm_num) (by norm_num)).tsum_eq
  have h_not : ¬ TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * ∑ s ∈ Finset.Icc 1 n, (1 : ℝ) * hybridObtainedCount n s 1 π)
      (∑' s : ℕ, (1 : ℝ) * ∫ φ in (0 : ℝ)..1, hybridCounterQ (s + 1) φ) := by
    intro h_lim
    have h_eq := tendstoInProb_eq_of_tendstoInProb h_welfare h_lim
    rw [h_tsum] at h_eq
    norm_num at h_eq
  exact ⟨hybridMatch_bijective, h_scoring, h_reg, h_hasSum, h_cvg_s, h_welfare, h_not⟩

/-! ### Counterexample 3: Omitted bounds in Theorem 7.5 (`thm:sd_bias_app_exact`) -/

/-- Counterexample to part (i) of Theorem 7.5 when `k < n` is
omitted: for `n = 2` and `k = 3`, the normalizing denominator `u(1) - u(n)` vanishes, the last
agent's expected utility is `1 ≠ 3 / 2`, and the printed formula `1 - 3 / 2 < 0` fails. -/
theorem errata_sd_bias_kApproval_counterexample :
    kApprovalScore 3 1 - kApprovalScore 3 2 = 0 ∧
      expectedAgentUtility 2 (sdPrefRank 2) (kApprovalScore 3) ⟨1, by omega⟩ = 1 ∧
      (1 : ℝ) ≠ (3 : ℝ) / 2 ∧
      1 - (3 : ℝ) / 2 < 0 ∧
      orderBias 2 (sdPrefRank 2) (kApprovalScore 3) ≠ 1 - (3 : ℝ) / 2 := by
  have h_denom : kApprovalScore 3 1 - kApprovalScore 3 2 = 0 := by
    rw [kApprovalScore_of_le (by omega) (by omega), kApprovalScore_of_le (by omega) (by omega),
      sub_self]
  have h_util : expectedAgentUtility 2 (sdPrefRank 2) (kApprovalScore 3) ⟨1, by omega⟩ = 1 := by
    rw [expectedAgentUtility_def]
    have h_sum : (∑ j ∈ Finset.Icc 1 2,
        expectedRankDist 2 (sdPrefRank 2) ⟨1, by omega⟩ j * kApprovalScore 3 j) =
        ∑ j ∈ Finset.Icc 1 2, expectedRankDist 2 (sdPrefRank 2) ⟨1, by omega⟩ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [kApprovalScore_of_le hj.1 (by omega), mul_one]
    rw [h_sum]
    exact sum_expectedRankDist_eq_one 2 (sdPrefRank 2) ⟨1, by omega⟩ fun π ↦
      ⟨(sdPrefRank_bounds 2 π _).1, (sdPrefRank_bounds 2 π _).2.trans (by omega)⟩
  have h_bias : orderBias 2 (sdPrefRank 2) (kApprovalScore 3) = 0 := by
    rw [orderBias_def, h_denom, div_zero]
  refine ⟨h_denom, h_util, by norm_num, by norm_num, ?_⟩
  rw [h_bias]; norm_num

/-- Counterexample to part (ii) of Theorem 7.5 when `2 ≤ n` is
omitted: for `n = 1`, both `n - 1` and `u(1) - u(n)` vanish and `orderBias = 0 ≠ 1 / 2`. -/
theorem errata_sd_bias_borda_counterexample :
    ((1 - 1 : ℕ) : ℝ) = 0 ∧
      bordaScore 1 1 - bordaScore 1 1 = 0 ∧
      orderBias 1 (sdPrefRank 1) (bordaScore 1) = 0 ∧
      (0 : ℝ) ≠ 1 / 2 := by
  refine ⟨by simp, sub_self _, ?_, by norm_num⟩
  rw [orderBias_def, sub_self, div_zero]

/-! ### Counterexample 4: Printed generating-function identity in Remark 4.9 (`rem:sum_urs`) -/

/-- Counterexample to the printed bivariate generating function identity in Remark 4.9
(, `arxiv.tex:908`): omitting the factor `y` in the second term yields
`F(x, y)(1 - y) = x y + F(x / e, y)(x - e)`, which fails at `x = 1 / 2`, `y = 1 / 2` because
`F(1 / (2 e), 1 / 2) > 0` and `1 / 2 - e < 0` make the printed right-hand side strictly smaller
than the true value `adaptiveUGF (1 / 2) (1 / 2) * (1 - 1 / 2)`. -/
theorem errata_rem_sum_urs_counterexample :
    |(1 / 2 : ℝ)| < 1 ∧
      |(1 / 2 : ℝ)| ≤ 1 ∧
      adaptiveUGF (1 / 2) (1 / 2) * (1 - 1 / 2) =
        (1 / 2) * (1 / 2) +
          (1 / 2) * (1 / 2 - Real.exp 1) * adaptiveUGF ((1 / 2) / Real.exp 1) (1 / 2) ∧
      (1 / 2) * (1 / 2) +
          adaptiveUGF ((1 / 2) / Real.exp 1) (1 / 2) * (1 / 2 - Real.exp 1) <
        adaptiveUGF (1 / 2) (1 / 2) * (1 - 1 / 2) ∧
      adaptiveUGF (1 / 2) (1 / 2) * (1 - 1 / 2) ≠
        (1 / 2) * (1 / 2) +
          adaptiveUGF ((1 / 2) / Real.exp 1) (1 / 2) * (1 / 2 - Real.exp 1) := by
  have hx : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hy : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have h_true := adaptiveUGF_functional_eq hx hy
  have h_div_lt : (1 / 2 : ℝ) / Real.exp 1 < 1 := by
    rw [div_lt_one (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have h_pos : 0 < adaptiveUGF ((1 / 2) / Real.exp 1) (1 / 2) :=
    adaptiveUGF_pos (by positivity) h_div_lt (by norm_num) (by norm_num)
  have h_neg : (1 / 2 : ℝ) - Real.exp 1 < 0 := by linarith [Real.exp_one_gt_d9]
  have h_prod_neg : ((1 / 2 : ℝ) - Real.exp 1) * adaptiveUGF ((1 / 2) / Real.exp 1) (1 / 2) < 0 :=
    mul_neg_of_neg_of_pos h_neg h_pos
  have h_lt : (1 / 2 : ℝ) * (1 / 2) +
      adaptiveUGF ((1 / 2) / Real.exp 1) (1 / 2) * (1 / 2 - Real.exp 1) <
      adaptiveUGF (1 / 2) (1 / 2) * (1 - 1 / 2) := by
    linarith [h_true, h_prod_neg]
  exact ⟨hx, hy, h_true, h_lt, ne_of_gt h_lt⟩

end Papers.arxiv_2205_15418
