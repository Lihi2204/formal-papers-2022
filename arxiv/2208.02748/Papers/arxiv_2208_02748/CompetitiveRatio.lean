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

public import Papers.arxiv_2208_02748.OnlineAlgorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Competitive Ratios of Algorithm 1 (`arXiv:2208.02748`, Section 4)

Formalization of Proposition 6 (`prop:opt_sparse`), Proposition 7 (`prop:alg_sparse`),
Theorem 1 (`thm:2-comp`, `2`-competitiveness and sparse tightness), and Theorem 2
(`thm:sqrt2_comp`, asymptotic `√2`-competitiveness on `p`-bounded inputs and tightness on
`p`-regular inputs) from Györgyi, Kis, and Tamási,
*An online joint replenishment problem combined with single machine scheduling*
(`arXiv:2208.02748v1`).

## Main declarations

- **Sparse inputs**: `optCost_of_isSparse`, `alg1_numReplenishments_of_isSparse`,
  `alg1_cost_of_isSparse`, `sparseInput`, `isSparse_sparseInput`.
- **General `2`-competitiveness**: `alg1_isCompetitive_two`, `alg1_isCompetitiveOn_nonneg_two`,
  `alg1_cost_div_optCost_sparseInput`, `alg1_sparseInput_ratio_tendsto_two`.
- **Asymptotic `√2`-competitiveness on `p`-bounded inputs**:
  `alg1_numReplenishments_mul_sub_one_le`, `alg1_cost_le_two_sqrt_span_add`,
  `numJobs_le_span_add`, `alg1_isBounded_cost_eventually_le`,
  `alg1_isBounded_ratio_eventually_le`, `two_sqrt_sub_le_alg1_cost_regularInput`,
  `alg1_regularInput_ratio_tendsto_sqrt2`, `alg1_isBounded_worstCaseRatio_tendsto_sqrt2`.

## Source correspondence

- `optCost_of_isSparse`: Section 4, `\label{prop:opt_sparse}`.
- `alg1_numReplenishments_of_isSparse` and `alg1_cost_of_isSparse`: Section 4,
  `\label{prop:alg_sparse}`.
- `alg1_isCompetitive_two`, `alg1_isCompetitiveOn_nonneg_two`,
  `alg1_cost_div_optCost_sparseInput`, and `alg1_sparseInput_ratio_tendsto_two`: Section 4,
  `\label{thm:2-comp}`.
- `alg1_isBounded_cost_eventually_le`, `alg1_isBounded_ratio_eventually_le`,
  `two_sqrt_sub_le_alg1_cost_regularInput`, `alg1_regularInput_ratio_tendsto_sqrt2`, and
  `alg1_isBounded_worstCaseRatio_tendsto_sqrt2`: Section 4, `\label{thm:sqrt2_comp}`.

## Formalization notes

- **Proof of `\label{thm:2-comp}` (`arXiv:2208.02748v1`, Section 4)**: The proof checks sparsity
  of `I' = {f_1, ..., f_q}` via `τ_{j+1} - τ_j ≥ K * j`, whereas sparsity requires
  `f_{j+1} - f_j ≥ K * j`; the latter holds directly since `f_{j+1} ≥ τ_j + 1 = f_j + K * j`
  (`alg1FirstJob_sub_ge`).
- **Proof of `\label{thm:sqrt2_comp}` (`arXiv:2208.02748v1`, Section 4)**: The intermediate
  claims `n_i ≥ ⌈K * i / p⌉` and `OPT(I) ≥ OPT(R_I)` need not hold on arbitrary `p`-bounded
  inputs (e.g., when a single job arrives or as shown in `not_associatedRegularInput_optCost_le`).
  Pairing the release-date span bounds `K * q * (q - 1) ≤ 2 * (t_max - t_min)` and
  `2 * sqrt ((t_max - t_min + p) * K) - p + 1 ≤ OPT(I)` with `n ≤ t_max - t_min + p` proves
  asymptotic `√2`-competitiveness unconditionally (`alg1_isBounded_ratio_eventually_le`), and
  counting jobs per block yields `ALG(R_n) ≥ 2 * sqrt (2 * n * p * K) - K - 2 * (p - 1)` for the
  `p`-regular tightness limit (`alg1_regularInput_ratio_tendsto_sqrt2`).
-/

public section

namespace Papers.arxiv_2208_02748

section SparseInputs

private lemma isSparse_releaseDate_sub_ge {I : Input} {K : ℤ} (hs : I.IsSparse K) :
    ∀ (b a : ℕ) (hb : b < I.numJobs) (hab : a ≤ b),
      K * (((b : ℤ) - (a : ℤ)) * ((a : ℤ) + (b : ℤ) + 1)) ≤
        2 * (I.releaseDate ⟨b, hb⟩ - I.releaseDate ⟨a, lt_of_le_of_lt hab hb⟩) := by
  intro b; induction b with
  | zero =>
    intro a hb hab; obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    intro a hb hab; rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · have hb' := Nat.lt_of_succ_lt hb
      have ih' := ih a hb' (Nat.lt_succ_iff.mp hlt)
      have hstep := hs b hb
      have hring : K * ((((b + 1 : ℕ) : ℤ) - (a : ℤ)) * ((a : ℤ) + ((b + 1 : ℕ) : ℤ) + 1)) =
          K * (((b : ℤ) - (a : ℤ)) * ((a : ℤ) + (b : ℤ) + 1)) + 2 * (K * ((b : ℤ) + 1)) := by
        push_cast; ring
      linarith
    · simp

/-- If `I` is `K`-sparse on `n` jobs (`1 ≤ K`), then `OPT(I) = K * n + 1`. -/
theorem optCost_of_isSparse {I : Input} {K : ℤ} (hs : I.IsSparse K) (hK : 1 ≤ K) :
    I.optCost K = K * (I.numJobs : ℤ) + 1 := by
  apply le_antisymm
  · rw [← immediateOnlineAlgorithm_cost K I]
    exact I.optCost_le_cost hK (immediateOnlineAlgorithm.isFeasible hK I)
  · rw [I.le_optCost_iff hK]; intro sol hsol
    obtain ⟨sol', hfeas', hsub', hcost'⟩ :=
      exists_replenishments_subset_feasible_cost_le I sol hsol hK
    refine le_trans ?_ hcost'
    rw [Solution.cost_eq]
    let n := I.numJobs; let q := sol'.numReplenishments
    have hq_pos : 1 ≤ q := sol'.one_le_numReplenishments
    have hq_le : q ≤ n := by
      rw [show q = sol'.replenishments.card from rfl, show n = I.jobs.card from rfl]
      exact Finset.card_le_card hsub'
    rcases Nat.eq_or_lt_of_le hq_le with hqn | hq_lt
    · have h1 := Solution.one_le_maxFlowTime hfeas'
      have hqZ : K * (sol'.numReplenishments : ℤ) = K * (I.numJobs : ℤ) := by
        rw [Solution.numReplenishments_def]; dsimp [q, n] at hqn; rw [hqn]
      linarith
    · let x := n - q
      have hx_pos : 1 ≤ x := by omega
      have hx_lt : x < n := by omega
      have hq_eq : (q : ℤ) = (n : ℤ) - (x : ℤ) := by
        have : q + x = n := by omega
        have : (q : ℤ) + (x : ℤ) = (n : ℤ) := by exact_mod_cast this
        omega
      have hmax_mem_Q : I.maxReleaseDate ∈ sol'.replenishments := by
        obtain ⟨τ, hτ, hle, _⟩ :=
          (Solution.isFeasible_iff sol' I).mp hfeas' |>.1 I.maxReleaseDate I.maxReleaseDate_mem
        exact (le_antisymm (I.le_maxReleaseDate (hsub' hτ)) hle) ▸ hτ
      have h_ge_kx1 : K * (x : ℤ) + 1 ≤ sol'.maxFlowTime I := by
        by_cases hall : ∀ (j : ℕ) (hj : j < n), x ≤ j →
            I.releaseDate ⟨j, hj⟩ ∈ sol'.replenishments
        · let S_tail : Finset ℤ := (Finset.Ico x n).image
            (fun j ↦ if hj : j < n then I.releaseDate ⟨j, hj⟩ else 0)
          have hS_sub : S_tail ⊆ sol'.replenishments := by
            intro r hr; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
            rw [Finset.mem_Ico] at hj; rw [dite_eq_left hj.2]; exact hall j hj.2 hj.1
          have hS_card : S_tail.card = sol'.replenishments.card := by
            rw [Finset.card_image_of_injOn]
            · rw [Nat.card_Ico]; dsimp [x, q, n] at *; omega
            · intro a ha b hb heq
              rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
              dsimp only at heq
              rw [dite_eq_left ha.2, dite_eq_left hb.2] at heq
              exact Fin.mk.inj_iff.mp (I.releaseDate_inj.mp heq)
          have hS_eq : S_tail = sol'.replenishments :=
            Finset.eq_of_subset_of_card_le hS_sub (by omega)
          obtain ⟨τ, hτ, hr0_le, hτ_le⟩ :=
            ((Solution.isFeasible_iff sol' I).mp hfeas').1 _
              (I.releaseDate_mem ⟨0, I.numJobs_pos⟩)
          rw [← hS_eq, Finset.mem_image] at hτ
          obtain ⟨j, hj, rfl⟩ := hτ; rw [Finset.mem_Ico] at hj
          rw [dite_eq_left hj.2] at hr0_le hτ_le
          have hrx_le : I.releaseDate ⟨x, hx_lt⟩ ≤ I.releaseDate ⟨j, hj.2⟩ :=
            I.strictMono_releaseDate.monotone (Fin.mk_le_mk.mpr hj.1)
          have hsp := isSparse_releaseDate_sub_ge hs x 0 hx_lt (Nat.zero_le x)
          have hquad : 2 * (K * (x : ℤ)) ≤
              K * (((x : ℤ) - (0 : ℕ)) * ((0 : ℕ) + (x : ℤ) + 1)) := by
            have hxZ : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx_pos
            have hnonneg : 0 ≤ K * ((x : ℤ) * ((x : ℤ) - 1)) :=
              mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
            push_cast; linarith
          have hfl0 : sol'.flowTime (I.releaseDate ⟨0, I.numJobs_pos⟩) ≤ sol'.maxFlowTime I :=
            sol'.flowTime_le_maxFlowTime (I.releaseDate_mem _)
          rw [Solution.flowTime_eq] at hfl0; linarith
        · push Not at hall; obtain ⟨j, hj, hxj, hj_not⟩ := hall
          have hj_ne_last : j ≠ n - 1 := by
            intro heq
            have hfin : (⟨j, hj⟩ : Fin I.numJobs) =
                ⟨I.numJobs - 1, Nat.sub_lt I.numJobs_pos Nat.zero_lt_one⟩ := Fin.ext heq
            rw [hfin, I.releaseDate_last_eq_max] at hj_not
            exact hj_not hmax_mem_Q
          have hj1 : j + 1 < n := by omega
          obtain ⟨τ, hτ, hrj_le, hτ_le⟩ :=
            (Solution.isFeasible_iff sol' I).mp hfeas' |>.1 _ (I.releaseDate_mem ⟨j, hj⟩)
          have hrj_lt : I.releaseDate ⟨j, hj⟩ < τ :=
            lt_of_le_of_ne hrj_le (fun h ↦ hj_not (h ▸ hτ))
          obtain ⟨m, hm_eq⟩ := I.exists_releaseDate_eq (hsub' hτ)
          have hjm : j < m.1 := I.releaseDate_lt_releaseDate_iff.mp (hm_eq ▸ hrj_lt)
          have hrj1_le : I.releaseDate ⟨j + 1, hj1⟩ ≤ τ := by
            rw [← hm_eq]; exact I.strictMono_releaseDate.monotone (Fin.mk_le_mk.mpr hjm)
          have hstep := hs j hj1
          have hxjZ : (x : ℤ) ≤ (j : ℤ) := by exact_mod_cast hxj
          have hkx : K * (x : ℤ) ≤ K * ((j : ℤ) + 1) := by nlinarith
          have hflj : sol'.flowTime (I.releaseDate ⟨j, hj⟩) ≤ sol'.maxFlowTime I :=
            sol'.flowTime_le_maxFlowTime (I.releaseDate_mem _)
          rw [Solution.flowTime_eq] at hflj; linarith
      have hmul : K * (n : ℤ) = K * (q : ℤ) + K * (x : ℤ) := by rw [hq_eq]; ring
      change K * (n : ℤ) + 1 ≤ K * (q : ℤ) + sol'.maxFlowTime I
      linarith

/-- On a `K`-sparse input (`1 ≤ K`), `alg1` makes `I.numJobs` replenishments. -/
theorem alg1_numReplenishments_of_isSparse {I : Input} {K : ℤ} (hs : I.IsSparse K) (hK : 1 ≤ K) :
    (alg1.run K I).numReplenishments = I.numJobs := by
  have hq_le : (alg1.run K I).numReplenishments ≤ I.numJobs := alg1_numReplenishments_le hK I
  have hfirst : ∀ (m : ℕ) (hm : m < (alg1.run K I).numReplenishments),
      alg1FirstJob K I m = I.releaseDate ⟨m, lt_of_lt_of_le hm hq_le⟩ := by
    intro m; induction m with
    | zero =>
      intro _; rw [alg1FirstJob_zero hK I, ← I.releaseDate_zero_eq_min]
    | succ m ih =>
      intro hm
      have hm' : m < (alg1.run K I).numReplenishments := Nat.lt_of_succ_lt hm
      have hm1_n : m + 1 < I.numJobs := lt_of_lt_of_le hm hq_le
      have hτm : alg1ReplenishmentTime K I m < I.releaseDate ⟨m + 1, hm1_n⟩ := by
        rw [alg1ReplenishmentTime_eq hK I hm', ih hm']
        have := hs m hm1_n; omega
      obtain ⟨k, hk⟩ := I.exists_releaseDate_eq (alg1FirstJob_mem hK I hm)
      have hmk : m < k.1 := by
        have hlt := alg1FirstJob_strictMono hK I hm (Nat.lt_succ_self m)
        rw [ih hm', ← hk, I.releaseDate_lt_releaseDate_iff] at hlt; exact hlt
      have hkm1 : k.1 = m + 1 := by
        by_contra hne
        have hgt : m + 1 < k.1 := by omega
        obtain ⟨j, hj, hrj⟩ :=
          alg1_exists_mem_block hK I (I.releaseDate_mem ⟨m + 1, hm1_n⟩)
        rcases le_or_gt j m with hjm | hmj
        · have hrτ := (alg1_mem_block_bounds hK I hj hrj).2
          have hτ_le : alg1ReplenishmentTime K I j ≤ alg1ReplenishmentTime K I m := by
            rcases Nat.eq_or_lt_of_le hjm with rfl | h2
            · exact le_rfl
            · exact le_of_lt (alg1_strictMono_replenishmentTime hK I hm' h2)
          omega
        · have hfr := (alg1_mem_block_bounds hK I hj hrj).1
          have hf_le : alg1FirstJob K I (m + 1) ≤ alg1FirstJob K I j := by
            rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hmj) with rfl | h2
            · exact le_rfl
            · exact le_of_lt (alg1FirstJob_strictMono hK I hj h2)
          have hlt2 : I.releaseDate ⟨m + 1, hm1_n⟩ < I.releaseDate k :=
            I.releaseDate_lt_releaseDate_iff.mpr (Fin.mk_lt_mk.mpr hgt)
          omega
      rw [← hk]; congr 1; exact Fin.ext hkm1
  apply le_antisymm hq_le; by_contra hlt; push Not at hlt
  have hq_pos : 1 ≤ (alg1.run K I).numReplenishments := alg1_numReplenishments_pos K I
  let m := (alg1.run K I).numReplenishments - 1
  have hm : m < (alg1.run K I).numReplenishments := Nat.sub_lt hq_pos Nat.zero_lt_one
  have hm1_eq : m + 1 = (alg1.run K I).numReplenishments := Nat.sub_add_cancel hq_pos
  have hm1_n : m + 1 < I.numJobs := hm1_eq.symm ▸ hlt
  have hτ_last : alg1ReplenishmentTime K I m < I.releaseDate ⟨m + 1, hm1_n⟩ := by
    rw [alg1ReplenishmentTime_eq hK I hm, hfirst m hm]
    have := hs m hm1_n; omega
  obtain ⟨j, hj, hrj⟩ := alg1_exists_mem_block hK I (I.releaseDate_mem ⟨m + 1, hm1_n⟩)
  have hrτ := (alg1_mem_block_bounds hK I hj hrj).2
  have hjm : j ≤ m := Nat.le_sub_one_of_lt hj
  have hτ_le : alg1ReplenishmentTime K I j ≤ alg1ReplenishmentTime K I m := by
    rcases Nat.eq_or_lt_of_le hjm with rfl | h2
    · exact le_rfl
    · exact le_of_lt (alg1_strictMono_replenishmentTime hK I hm h2)
  omega

/-- On a `K`-sparse input (`1 ≤ K`), the total cost of `alg1` is `2 * K * I.numJobs`. -/
theorem alg1_cost_of_isSparse {I : Input} {K : ℤ} (hs : I.IsSparse K) (hK : 1 ≤ K) :
    (alg1.run K I).cost I K = 2 * K * (I.numJobs : ℤ) := by
  rw [alg1_cost hK I, alg1_numReplenishments_of_isSparse hs hK]

private lemma tri_succ (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have heq : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

private lemma tri_strictMono {a b : ℕ} (hab : a < b) :
    a * (a + 1) / 2 < b * (b + 1) / 2 := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · have := ih hlt; have := tri_succ b
      rw [Nat.add_assoc, show (1 + 1 : ℕ) = 2 from rfl]; omega
    · have := tri_succ a
      rw [Nat.add_assoc, show (1 + 1 : ℕ) = 2 from rfl]; omega

/-- Canonical `K`-sparse input `S_n` on `n ≥ 1` jobs with release dates
`r_k = K * k * (k + 1) / 2` (`0`-indexed `k < n`). -/
def sparseInput (K : ℤ) (n : ℕ) (_hK : 1 ≤ K) (hn : 1 ≤ n) : Input where
  jobs := (Finset.range n).image (fun k : ℕ ↦ ((k * (k + 1) / 2 : ℕ) : ℤ) * K)
  nonempty := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, by simp⟩⟩

theorem numJobs_sparseInput {K : ℤ} {n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) :
    (sparseInput K n hK hn).numJobs = n := by
  rw [Input.numJobs_def, sparseInput, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  have h1 : (a * (a + 1) / 2 : ℕ) = b * (b + 1) / 2 :=
    Nat.cast_injective (mul_right_cancel₀ (by omega : K ≠ 0) hab)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd h1 (Nat.ne_of_lt (tri_strictMono hlt))
  · rfl
  · exact absurd h1.symm (Nat.ne_of_lt (tri_strictMono hgt))

theorem releaseDate_sparseInput {K : ℤ} {n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (i : Fin (sparseInput K n hK hn).numJobs) :
    (sparseInput K n hK hn).releaseDate i = ((i.1 * (i.1 + 1) / 2 : ℕ) : ℤ) * K := by
  have hf_img : Finset.univ.image (fun k : Fin n ↦ ((k.1 * (k.1 + 1) / 2 : ℕ) : ℤ) * K) =
      (sparseInput K n hK hn).jobs := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, sparseInput]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, Finset.mem_range.mpr k.2, hk⟩,
      fun ⟨k, hkn, hk⟩ ↦ ⟨⟨k, Finset.mem_range.mp hkn⟩, hk⟩⟩
  refine ((sparseInput K n hK hn).releaseDate_eq_of_strictMono ?_ hf_img).2 i
  intro a b hab
  exact mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr (tri_strictMono hab)) (by omega)

theorem isSparse_sparseInput {K : ℤ} {n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) :
    (sparseInput K n hK hn).IsSparse K := by
  rw [Input.isSparse_iff]; intro k hk
  rw [releaseDate_sparseInput, releaseDate_sparseInput]
  have hcast : (((k + 1) * (k + 2) / 2 : ℕ) : ℤ) =
      ((k * (k + 1) / 2 : ℕ) : ℤ) + ((k : ℤ) + 1) := by
    rw [tri_succ k, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  dsimp only; rw [Nat.add_assoc, show (1 + 1 : ℕ) = 2 from rfl, hcast]
  ring_nf; exact le_rfl

end SparseInputs

section Theorem1TwoCompetitive

/-- `alg1` is `2`-competitive on arbitrary inputs. -/
theorem alg1_isCompetitive_two : alg1.IsCompetitive 2 := by
  rw [alg1.isCompetitive_iff]; intro K hK I
  let q := (alg1.run K I).numReplenishments
  have hq_pos : 1 ≤ q := alg1_numReplenishments_pos K I
  let I' : Input := {
    jobs := (Finset.range q).image (alg1FirstJob K I)
    nonempty := ⟨alg1FirstJob K I 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hq_pos, rfl⟩⟩ }
  have hsub : I'.jobs ⊆ I.jobs := by
    intro r hr; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
    exact alg1FirstJob_mem hK I (Finset.mem_range.mp hm)
  have hf_img : Finset.univ.image (fun m : Fin q ↦ alg1FirstJob K I m.1) = I'.jobs := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, I']
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m.1, m.2, hm⟩, fun ⟨m, hmq, hm⟩ ↦ ⟨⟨m, hmq⟩, hm⟩⟩
  obtain ⟨hcard', hrel'⟩ := I'.releaseDate_eq_of_strictMono
    (fun a b hab ↦ alg1FirstJob_strictMono hK I b.2 hab) hf_img
  have hs' : I'.IsSparse K := by
    rw [Input.isSparse_iff]; intro k hk
    rw [hrel' ⟨k, Nat.lt_of_succ_lt hk⟩, hrel' ⟨k + 1, hk⟩]
    exact alg1FirstJob_sub_ge hK I (by omega)
  have hopt_le : K * (q : ℤ) + 1 ≤ I.optCost K := by
    have h1 := optCost_of_isSparse hs' hK
    rw [hcard'] at h1
    exact h1 ▸ optCost_mono_subset hsub hK
  have hcost : (alg1.run K I).cost I K = 2 * K * (q : ℤ) := alg1_cost hK I
  have hcostR : ((alg1.run K I).cost I K : ℝ) = 2 * (K : ℝ) * (q : ℝ) := by exact_mod_cast hcost
  have hoptR : (K : ℝ) * (q : ℝ) + 1 ≤ (I.optCost K : ℝ) := by exact_mod_cast hopt_le
  nlinarith

/-- `alg1` is `2`-competitive on `{I : Input | I.IsNonneg}`. -/
theorem alg1_isCompetitiveOn_nonneg_two : IsCompetitiveOn {I : Input | I.IsNonneg} alg1.run 2 :=
  (alg1.isCompetitive_def 2).mp alg1_isCompetitive_two |>.mono (Set.subset_univ _)

/-- Tightness ratio on `sparseInput K n`: `ALG(S_n) / OPT(S_n) = 2Kn / (Kn + 1)`. -/
theorem alg1_cost_div_optCost_sparseInput {K : ℤ} {n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) :
    ((alg1.run K (sparseInput K n hK hn)).cost (sparseInput K n hK hn) K : ℝ) /
      ((sparseInput K n hK hn).optCost K : ℝ) =
      (2 * (K : ℝ) * (n : ℝ)) / ((K : ℝ) * (n : ℝ) + 1) := by
  have hs := isSparse_sparseInput hK hn
  have hcost : ((alg1.run K (sparseInput K n hK hn)).cost (sparseInput K n hK hn) K : ℝ) =
      2 * (K : ℝ) * (n : ℝ) := by
    have h1 := alg1_cost_of_isSparse hs hK; rw [numJobs_sparseInput] at h1; exact_mod_cast h1
  have hopt : ((sparseInput K n hK hn).optCost K : ℝ) = (K : ℝ) * (n : ℝ) + 1 := by
    have h1 := optCost_of_isSparse hs hK; rw [numJobs_sparseInput] at h1; exact_mod_cast h1
  rw [hcost, hopt]

/-- On `sparseInput K (n + 1)`, `ALG(S_{n+1}) / OPT(S_{n+1}) → 2` as `n → ∞`. -/
theorem alg1_sparseInput_ratio_tendsto_two {K : ℤ} (hK : 1 ≤ K) :
    Filter.Tendsto (fun n : ℕ ↦
      ((alg1.run K (sparseInput K (n + 1) hK (Nat.succ_pos n))).cost
        (sparseInput K (n + 1) hK (Nat.succ_pos n)) K : ℝ) /
      ((sparseInput K (n + 1) hK (Nat.succ_pos n)).optCost K : ℝ))
      Filter.atTop (nhds 2) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine ⟨Nat.ceil (2 / (ε * (K : ℝ))), fun n hn ↦ ?_⟩
  rw [alg1_cost_div_optCost_sparseInput, Real.dist_eq]
  have hnR : 2 / (ε * (K : ℝ)) ≤ (n : ℝ) := Nat.ceil_le.mp hn
  have hn1R : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hden : (0 : ℝ) < (K : ℝ) * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  have heq : (2 * (K : ℝ) * ((n + 1 : ℕ) : ℝ)) / ((K : ℝ) * ((n + 1 : ℕ) : ℝ) + 1) - 2 =
      -(2 / ((K : ℝ) * ((n + 1 : ℕ) : ℝ) + 1)) := by field_simp; ring
  rw [heq, abs_neg, abs_of_pos (div_pos zero_lt_two hden), div_lt_iff₀ hden]
  have hmul : 2 ≤ ε * ((K : ℝ) * (n : ℝ)) := by
    have := (div_le_iff₀ (mul_pos hε hKR)).mp hnR; linarith
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast]; nlinarith

end Theorem1TwoCompetitive

section Theorem2Sqrt2Competitive

/-- Release-date span inequality for `alg1`: `K * q * (q - 1) ≤ 2 * (t_max - t_min)`. -/
theorem alg1_numReplenishments_mul_sub_one_le {K : ℤ} (hK : 1 ≤ K) (I : Input) :
    K * ((alg1.run K I).numReplenishments : ℤ) *
      (((alg1.run K I).numReplenishments : ℤ) - 1) ≤
      2 * (I.maxReleaseDate - I.minReleaseDate) := by
  have hind : ∀ (k : ℕ) (hk : k < (alg1.run K I).numReplenishments),
      K * (k : ℤ) * ((k : ℤ) + 1) ≤ 2 * (alg1FirstJob K I k - alg1FirstJob K I 0) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.lt_of_succ_lt hk)
      have hstep := alg1FirstJob_sub_ge hK I hk
      have hring : K * ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) =
          K * (k : ℤ) * ((k : ℤ) + 1) + 2 * (K * ((k : ℤ) + 1)) := by push_cast; ring
      linarith
  have hq_pos : 1 ≤ (alg1.run K I).numReplenishments := alg1_numReplenishments_pos K I
  let m := (alg1.run K I).numReplenishments - 1
  have hm : m < (alg1.run K I).numReplenishments := Nat.sub_lt hq_pos Nat.zero_lt_one
  have hm_cast : (m : ℤ) = ((alg1.run K I).numReplenishments : ℤ) - 1 := by
    rw [Int.ofNat_sub hq_pos, Nat.cast_one]
  have h1 := hind m hm
  rw [hm_cast, alg1FirstJob_zero hK I] at h1
  have hmax := I.le_maxReleaseDate (alg1FirstJob_mem hK I hm)
  have hring : K * ((alg1.run K I).numReplenishments : ℤ) *
      (((alg1.run K I).numReplenishments : ℤ) - 1) =
      K * (((alg1.run K I).numReplenishments : ℤ) - 1) *
        ((((alg1.run K I).numReplenishments : ℤ) - 1) + 1) := by ring
  linarith

/-- Square-root upper bound on `alg1`'s cost in terms of the release-date span
`S = I.maxReleaseDate - I.minReleaseDate + p`: `ALG(I) ≤ 2 * sqrt (2 * S * K) + 2 * K`. -/
theorem alg1_cost_le_two_sqrt_span_add {I : Input} {p K : ℤ} (hp : 1 ≤ p) (hK : 1 ≤ K) :
    ((alg1.run K I).cost I K : ℝ) ≤
      2 * Real.sqrt (2 * ((I.maxReleaseDate - I.minReleaseDate + p : ℤ) : ℝ) * (K : ℝ)) +
        2 * (K : ℝ) := by
  let q := (alg1.run K I).numReplenishments
  let S := I.maxReleaseDate - I.minReleaseDate + p
  have hq_le_Z : K * (q : ℤ) * ((q : ℤ) - 1) ≤ 2 * S := by
    have hmul := alg1_numReplenishments_mul_sub_one_le hK I
    change K * (q : ℤ) * ((q : ℤ) - 1) ≤ 2 * (I.maxReleaseDate - I.minReleaseDate) at hmul
    dsimp [S]; omega
  have hq_le_R : (K : ℝ) * (q : ℝ) * ((q : ℝ) - 1) ≤ 2 * (S : ℝ) := by exact_mod_cast hq_le_Z
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hSR : (0 : ℝ) < (S : ℝ) := by
    have := I.minReleaseDate_le_maxReleaseDate
    exact_mod_cast (by omega : 0 < I.maxReleaseDate - I.minReleaseDate + p)
  let R := Real.sqrt (2 * (S : ℝ) * (K : ℝ))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 2 * (S : ℝ) * (K : ℝ) := Real.sq_sqrt (by positivity)
  have hsq1 : (2 * (K : ℝ) * (q : ℝ) - (K : ℝ)) ^ 2 ≤ 8 * (S : ℝ) * (K : ℝ) + (K : ℝ) ^ 2 := by
    have : (2 * (K : ℝ) * (q : ℝ) - (K : ℝ)) ^ 2 =
        4 * (K : ℝ) * ((K : ℝ) * (q : ℝ) * ((q : ℝ) - 1)) + (K : ℝ) ^ 2 := by ring
    nlinarith
  have hsq2 : 8 * (S : ℝ) * (K : ℝ) + (K : ℝ) ^ 2 ≤ (2 * R + (K : ℝ)) ^ 2 := by
    have : (2 * R + (K : ℝ)) ^ 2 = 4 * R ^ 2 + 4 * R * (K : ℝ) + (K : ℝ) ^ 2 := by ring
    nlinarith
  have hcostR : ((alg1.run K I).cost I K : ℝ) = 2 * (K : ℝ) * (q : ℝ) := by
    exact_mod_cast alg1_cost hK I
  nlinarith

/-- Lower bound on the padded span `S = t_max - t_min + p` by `I.numJobs` whenever `1 ≤ p`. -/
theorem numJobs_le_span_add (I : Input) {p : ℤ} (hp : 1 ≤ p) :
    (I.numJobs : ℤ) ≤ I.maxReleaseDate - I.minReleaseDate + p := by
  have h1 := I.le_releaseDate_sub_releaseDate_of_le
    (Fin.mk_le_mk.mpr (Nat.zero_le (I.numJobs - 1)) :
      (⟨0, I.numJobs_pos⟩ : Fin I.numJobs) ≤
        ⟨I.numJobs - 1, Nat.sub_lt I.numJobs_pos Nat.zero_lt_one⟩)
  rw [I.releaseDate_zero_eq_min, I.releaseDate_last_eq_max,
    Int.ofNat_sub I.numJobs_pos, Nat.cast_one] at h1
  dsimp only at h1; omega

/-- For any `p ≥ 1`, `K ≥ 1`, and `ε > 0`, there exists `n₀` such that every `p`-bounded input
with `n ≥ n₀` jobs satisfies `ALG(I) ≤ (√2 + ε) * OPT(I)`. -/
theorem alg1_isBounded_cost_eventually_le {p K : ℤ} (hp : 1 ≤ p) (hK : 1 ≤ K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ I : Input, I.IsBounded p → n₀ ≤ I.numJobs →
      ((alg1.run K I).cost I K : ℝ) ≤ (Real.sqrt 2 + ε) * (I.optCost K : ℝ) := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let C : ℝ := 2 * (K : ℝ) + (Real.sqrt 2 + ε) * ((p : ℝ) - 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨Nat.ceil ((C / (2 * ε * Real.sqrt (K : ℝ))) ^ 2) + 1, fun I hb hn ↦ ?_⟩
  let S := I.maxReleaseDate - I.minReleaseDate + p
  have hS_ge_n : (I.numJobs : ℝ) ≤ (S : ℝ) := by exact_mod_cast numJobs_le_span_add I hp
  have hnR : (C / (2 * ε * Real.sqrt (K : ℝ))) ^ 2 ≤ (I.numJobs : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le hn)
  have hS_pos : (0 : ℝ) < (S : ℝ) :=
    lt_of_lt_of_le (sq_pos_of_pos (by positivity)) hnR |>.trans_le hS_ge_n
  let x : ℝ := Real.sqrt ((S : ℝ) * (K : ℝ))
  have hx_ge : C / (2 * ε) ≤ x := by
    have hsqrt_le : C / (2 * ε * Real.sqrt (K : ℝ)) ≤ Real.sqrt (S : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ C / (2 * ε * Real.sqrt (K : ℝ)))]
      exact Real.sqrt_le_sqrt (le_trans hnR hS_ge_n)
    have hprod : Real.sqrt (S : ℝ) * Real.sqrt (K : ℝ) = x :=
      (Real.sqrt_mul hS_pos.le (K : ℝ)).symm
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg (K : ℝ))
    rw [hprod] at hmul
    have hdiv : C / (2 * ε * Real.sqrt (K : ℝ)) * Real.sqrt (K : ℝ) = C / (2 * ε) := by
      have : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKR).ne'
      field_simp
    rwa [hdiv] at hmul
  have hCx : C ≤ 2 * ε * x := by
    have := (div_le_iff₀ (mul_pos zero_lt_two hε)).mp hx_ge; linarith
  have hupper := alg1_cost_le_two_sqrt_span_add (I := I) hp hK
  have hlower := two_sqrt_span_le_optCost_of_isBounded hb hp hK
  have hsqrt2x : Real.sqrt (2 * ((S : ℤ) : ℝ) * (K : ℝ)) = Real.sqrt 2 * x := by
    rw [show 2 * ((S : ℤ) : ℝ) * (K : ℝ) = 2 * (((S : ℤ) : ℝ) * (K : ℝ)) by ring,
      Real.sqrt_mul zero_le_two]
  change ((alg1.run K I).cost I K : ℝ) ≤
      2 * Real.sqrt (2 * ((S : ℤ) : ℝ) * (K : ℝ)) + 2 * (K : ℝ) at hupper
  change 2 * x - (p : ℝ) + 1 ≤ (I.optCost K : ℝ) at hlower
  rw [hsqrt2x] at hupper
  dsimp [C] at hCx
  nlinarith

/-- For any `p ≥ 1`, `K ≥ 1`, and `ε > 0`, there exists `n₀` such that every `p`-bounded input
with `n ≥ n₀` jobs satisfies `ALG(I) / OPT(I) ≤ √2 + ε`. -/
theorem alg1_isBounded_ratio_eventually_le {p K : ℤ} (hp : 1 ≤ p) (hK : 1 ≤ K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ I : Input, I.IsBounded p → n₀ ≤ I.numJobs →
      ((alg1.run K I).cost I K : ℝ) / (I.optCost K : ℝ) ≤ Real.sqrt 2 + ε := by
  obtain ⟨n₀, hn₀⟩ := alg1_isBounded_cost_eventually_le hp hK hε
  refine ⟨n₀, fun I hb hn ↦ ?_⟩
  have hopt_pos : (0 : ℝ) < (I.optCost K : ℝ) := by
    have := I.add_one_le_optCost hK
    exact_mod_cast (by omega : 0 < I.optCost K)
  exact (div_le_iff₀ hopt_pos).mpr (hn₀ I hb hn)

private lemma alg1Block_card_mul_le_regularInput {n : ℕ} {p K : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hK : 1 ≤ K) {m : ℕ} (hm : m < (alg1.run K (regularInput n p hn hp)).numReplenishments) :
    ((alg1Block K (regularInput n p hn hp) m).card : ℤ) * p ≤ K * ((m : ℤ) + 1) + p - 1 := by
  let R := regularInput n p hn hp
  obtain ⟨k₀, _, hk₀⟩ := (mem_regularInput_iff n p hn hp).mp (alg1FirstJob_mem hK R hm)
  let c : ℕ := ((K * ((m : ℤ) + 1) - 1) / p).toNat + 1
  have hsub : alg1Block K R m ⊆ (Finset.range c).image (fun j : ℕ ↦ ((k₀ + j : ℕ) : ℤ) * p) := by
    intro r hr
    obtain ⟨k, _, hk⟩ := (mem_regularInput_iff n p hn hp).mp (alg1Block_subset hK R hm hr)
    have hbds := alg1_mem_block_bounds hK R hm hr
    rw [alg1ReplenishmentTime_eq hK R hm, ← hk₀, ← hk] at hbds
    have hk_ge : k₀ ≤ k := by
      have : (k₀ : ℤ) * p ≤ (k : ℤ) * p := hbds.1
      have : (k₀ : ℤ) ≤ (k : ℤ) := le_of_mul_le_mul_right this (by omega)
      exact_mod_cast this
    have hdiff_le : ((k - k₀ : ℕ) : ℤ) * p ≤ K * ((m : ℤ) + 1) - 1 := by
      rw [Int.ofNat_sub hk_ge]; linarith
    have hdiv_le : ((k - k₀ : ℕ) : ℤ) ≤ (K * ((m : ℤ) + 1) - 1) / p :=
      (Int.le_ediv_iff_mul_le (by omega : 0 < p)).mpr hdiff_le
    have hkm1 : 1 ≤ K * ((m : ℤ) + 1) := by nlinarith
    have hdiv_nonneg : 0 ≤ (K * ((m : ℤ) + 1) - 1) / p :=
      Int.ediv_nonneg (by omega) (by omega)
    have hlt_c : k - k₀ < c := by
      dsimp [c]; have : k - k₀ ≤ ((K * ((m : ℤ) + 1) - 1) / p).toNat := by
        rw [← Int.ofNat_le, Int.toNat_of_nonneg hdiv_nonneg]; exact hdiv_le
      omega
    refine Finset.mem_image.mpr ⟨k - k₀, Finset.mem_range.mpr hlt_c, ?_⟩
    rw [Nat.add_sub_of_le hk_ge, hk]
  have hcard_le : ((alg1Block K R m).card : ℤ) ≤ (c : ℤ) := by
    have hle : (alg1Block K R m).card ≤ c :=
      le_trans (Finset.card_le_card hsub) (Finset.card_image_le.trans (by simp))
    exact_mod_cast hle
  have hkm1 : 1 ≤ K * ((m : ℤ) + 1) := by nlinarith
  have hdiv_nonneg : 0 ≤ (K * ((m : ℤ) + 1) - 1) / p :=
    Int.ediv_nonneg (by omega) (by omega)
  have hc_mul : (c : ℤ) * p ≤ K * ((m : ℤ) + 1) + p - 1 := by
    have hc_eq : (c : ℤ) = (K * ((m : ℤ) + 1) - 1) / p + 1 := by
      dsimp [c]; rw [Int.toNat_of_nonneg hdiv_nonneg]
    have hmul_div := Int.ediv_mul_le (K * ((m : ℤ) + 1) - 1) (by omega : p ≠ 0)
    rw [hc_eq]; linarith
  exact le_trans (Int.mul_le_mul_of_nonneg_right hcard_le (by omega)) hc_mul

/-- Lower bound on `alg1`'s cost on `regularInput n p`:
`2 * sqrt (2 * n * p * K) - (K + 2 * (p - 1)) ≤ ALG(R_n)`. -/
theorem two_sqrt_sub_le_alg1_cost_regularInput {n : ℕ} {p K : ℤ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hK : 1 ≤ K) :
    2 * Real.sqrt (2 * (n : ℝ) * (p : ℝ) * (K : ℝ)) - ((K : ℝ) + 2 * ((p : ℝ) - 1)) ≤
      ((alg1.run K (regularInput n p hn hp)).cost (regularInput n p hn hp) K : ℝ) := by
  let R := regularInput n p hn hp
  let q := (alg1.run K R).numReplenishments
  have hsum_card : ∑ m ∈ Finset.range q, (alg1Block K R m).card = n := by
    rw [← numJobs_regularInput n p hn hp, Input.numJobs_def, ← Finset.card_biUnion]
    · congr 1; ext r; simp only [Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun ⟨m, hm, hr⟩ ↦ alg1Block_subset hK R hm hr,
        fun hr ↦ alg1_exists_mem_block hK R hr⟩
    · intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      refine Finset.disjoint_left.mpr fun r hri hrj ↦ ?_
      have hb_i := alg1_mem_block_bounds hK R hi hri
      have hb_j := alg1_mem_block_bounds hK R hj hrj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hτ : alg1ReplenishmentTime K R i < alg1FirstJob K R (i + 1) := by
          have := alg1FirstJob_sub_ge hK R (Nat.succ_le_of_lt hlt |>.trans_lt hj)
          rw [alg1ReplenishmentTime_eq hK R hi]; omega
        have hf : alg1FirstJob K R (i + 1) ≤ alg1FirstJob K R j := by
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | h2
          · exact le_rfl
          · exact le_of_lt (alg1FirstJob_strictMono hK R hj h2)
        omega
      · have hτ : alg1ReplenishmentTime K R j < alg1FirstJob K R (j + 1) := by
          have := alg1FirstJob_sub_ge hK R (Nat.succ_le_of_lt hgt |>.trans_lt hi)
          rw [alg1ReplenishmentTime_eq hK R hj]; omega
        have hf : alg1FirstJob K R (j + 1) ≤ alg1FirstJob K R i := by
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | h2
          · exact le_rfl
          · exact le_of_lt (alg1FirstJob_strictMono hK R hi h2)
        omega
  have hsum_Z : 2 * (n : ℤ) * p ≤
      K * (q : ℤ) * ((q : ℤ) + 1) + 2 * (q : ℤ) * (p - 1) := by
    have hmul : ∑ m ∈ Finset.range q, 2 * (((alg1Block K R m).card : ℤ) * p) =
        2 * (n : ℤ) * p := by
      have hcast : (∑ m ∈ Finset.range q, ((alg1Block K R m).card : ℤ)) = (n : ℤ) := by
        exact_mod_cast hsum_card
      calc ∑ m ∈ Finset.range q, 2 * (((alg1Block K R m).card : ℤ) * p)
          = 2 * (∑ m ∈ Finset.range q, ((alg1Block K R m).card : ℤ)) * p := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = 2 * (n : ℤ) * p := by rw [hcast]
    have hterm : ∑ m ∈ Finset.range q, 2 * (((alg1Block K R m).card : ℤ) * p) ≤
        ∑ m ∈ Finset.range q, 2 * (K * ((m : ℤ) + 1) + p - 1) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have h1 := alg1Block_card_mul_le_regularInput hn hp hK (Finset.mem_range.mp hm)
      dsimp [R]; omega
    have hclosed : ∑ m ∈ Finset.range q, 2 * (K * ((m : ℤ) + 1) + p - 1) =
        K * (q : ℤ) * ((q : ℤ) + 1) + 2 * (q : ℤ) * (p - 1) := by
      induction q with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    linarith
  have hsum_R : 2 * (n : ℝ) * (p : ℝ) ≤
      (K : ℝ) * (q : ℝ) ^ 2 + ((K : ℝ) + 2 * ((p : ℝ) - 1)) * (q : ℝ) := by
    have hR : 2 * (n : ℝ) * (p : ℝ) ≤
        (K : ℝ) * (q : ℝ) * ((q : ℝ) + 1) + 2 * (q : ℝ) * ((p : ℝ) - 1) := by
      exact_mod_cast hsum_Z
    linarith [show (K : ℝ) * (q : ℝ) * ((q : ℝ) + 1) + 2 * (q : ℝ) * ((p : ℝ) - 1) =
      (K : ℝ) * (q : ℝ) ^ 2 + ((K : ℝ) + 2 * ((p : ℝ) - 1)) * (q : ℝ) by ring]
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  let C : ℝ := (K : ℝ) + 2 * ((p : ℝ) - 1)
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hsq : 8 * (n : ℝ) * (p : ℝ) * (K : ℝ) ≤ (2 * (K : ℝ) * (q : ℝ) + C) ^ 2 := by
    have : (2 * (K : ℝ) * (q : ℝ) + C) ^ 2 =
        4 * (K : ℝ) * ((K : ℝ) * (q : ℝ) ^ 2 + C * (q : ℝ)) + C ^ 2 := by ring
    nlinarith [sq_nonneg C]
  have hsqrt_le : 2 * Real.sqrt (2 * (n : ℝ) * (p : ℝ) * (K : ℝ)) ≤
      2 * (K : ℝ) * (q : ℝ) + C := by
    have h1 : Real.sqrt (8 * (n : ℝ) * (p : ℝ) * (K : ℝ)) ≤ 2 * (K : ℝ) * (q : ℝ) + C := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (K : ℝ) * (q : ℝ) + C)]
      exact Real.sqrt_le_sqrt hsq
    have h2 : Real.sqrt (8 * (n : ℝ) * (p : ℝ) * (K : ℝ)) =
        2 * Real.sqrt (2 * (n : ℝ) * (p : ℝ) * (K : ℝ)) := by
      rw [show 8 * (n : ℝ) * (p : ℝ) * (K : ℝ) =
            2 ^ 2 * (2 * (n : ℝ) * (p : ℝ) * (K : ℝ)) by ring,
        Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
    linarith
  have hcostR : ((alg1.run K R).cost R K : ℝ) = 2 * (K : ℝ) * (q : ℝ) := by
    exact_mod_cast alg1_cost hK R
  linarith

/-- On `p`-regular inputs (`p ≥ 1`, `K ≥ 1`), `ALG(R_{n+1}) / OPT(R_{n+1}) → √2` as `n → ∞`. -/
theorem alg1_regularInput_ratio_tendsto_sqrt2 {p K : ℤ} (hp : 1 ≤ p) (hK : 1 ≤ K) :
    Filter.Tendsto (fun n : ℕ ↦
      ((alg1.run K (regularInput (n + 1) p (Nat.succ_pos n) hp)).cost
        (regularInput (n + 1) p (Nat.succ_pos n) hp) K : ℝ) /
      ((regularInput (n + 1) p (Nat.succ_pos n) hp).optCost K : ℝ))
      Filter.atTop (nhds (Real.sqrt 2)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  let C : ℝ := 2 * (K : ℝ) + 2 * ((p : ℝ) - 1) +
    (Real.sqrt 2 + ε) * ((K : ℝ) + (p : ℝ) + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨Nat.ceil ((C / (2 * ε * Real.sqrt ((p : ℝ) * (K : ℝ)))) ^ 2) + 1, fun n hn ↦ ?_⟩
  let m := n + 1; have hm : 1 ≤ m := Nat.succ_pos n
  let R := regularInput m p hm hp
  have hmR : (C / (2 * ε * Real.sqrt ((p : ℝ) * (K : ℝ)))) ^ 2 < (m : ℝ) := by
    have h1 : (C / (2 * ε * Real.sqrt ((p : ℝ) * (K : ℝ)))) ^ 2 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le hn)
    dsimp [m]; push_cast; linarith
  let y : ℝ := Real.sqrt ((m : ℝ) * (p : ℝ) * (K : ℝ))
  have hy_gt : C / (2 * ε) < y := by
    have h1 : C / (2 * ε * Real.sqrt ((p : ℝ) * (K : ℝ))) < Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ C / (2 * ε * Real.sqrt ((p : ℝ) * (K : ℝ))))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hmR
    have hmul := mul_lt_mul_of_pos_right h1
      (Real.sqrt_pos.mpr (by positivity : 0 < (p : ℝ) * (K : ℝ)))
    rw [← Real.sqrt_mul (Nat.cast_nonneg m)] at hmul
    have hdiv : C / (2 * ε * Real.sqrt ((p : ℝ) * (K : ℝ))) * Real.sqrt ((p : ℝ) * (K : ℝ)) =
        C / (2 * ε) := by
      have : Real.sqrt ((p : ℝ) * (K : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
    have hy_eq : Real.sqrt ((m : ℝ) * ((p : ℝ) * (K : ℝ))) = y := by dsimp [y]; ring_nf
    rwa [hdiv, hy_eq] at hmul
  have hCy : C < 2 * ε * y := by
    have := (div_lt_iff₀ (mul_pos zero_lt_two hε)).mp hy_gt; linarith
  have hopt_pos : (0 : ℝ) < (R.optCost K : ℝ) := by
    have := R.add_one_le_optCost hK; exact_mod_cast (by omega : 0 < R.optCost K)
  have hopt_lo : 2 * y - (p : ℝ) + 1 ≤ (R.optCost K : ℝ) :=
    two_sqrt_sub_le_optCost_regularInput hm hp hK
  have hopt_hi : (R.optCost K : ℝ) ≤ 2 * y + (K : ℝ) + 1 :=
    optCost_regularInput_le_two_sqrt_add hm hp hK
  have halg_lo := two_sqrt_sub_le_alg1_cost_regularInput hm hp hK
  have halg_hi := alg1_cost_le_two_sqrt_span_add (I := R) hp hK
  have hspan_eq : R.maxReleaseDate - R.minReleaseDate + p = (m : ℤ) * p := by
    rw [maxReleaseDate_regularInput, minReleaseDate_regularInput]; ring
  rw [hspan_eq] at halg_hi
  have hsqrt2y1 : Real.sqrt (2 * (((m : ℤ) * p : ℤ) : ℝ) * (K : ℝ)) = Real.sqrt 2 * y := by
    push_cast
    rw [show 2 * ((m : ℝ) * (p : ℝ)) * (K : ℝ) = 2 * ((m : ℝ) * (p : ℝ) * (K : ℝ)) by ring,
      Real.sqrt_mul zero_le_two]
  have hsqrt2y2 : Real.sqrt (2 * (m : ℝ) * (p : ℝ) * (K : ℝ)) = Real.sqrt 2 * y := by
    rw [show 2 * (m : ℝ) * (p : ℝ) * (K : ℝ) = 2 * ((m : ℝ) * (p : ℝ) * (K : ℝ)) by ring,
      Real.sqrt_mul zero_le_two]
  rw [hsqrt2y1] at halg_hi
  rw [hsqrt2y2] at halg_lo
  change 2 * (Real.sqrt 2 * y) - ((K : ℝ) + 2 * ((p : ℝ) - 1)) ≤
    ((alg1.run K R).cost R K : ℝ) at halg_lo
  have hupper_diff : ((alg1.run K R).cost R K : ℝ) / (R.optCost K : ℝ) - Real.sqrt 2 < ε := by
    rw [sub_lt_iff_lt_add', div_lt_iff₀ hopt_pos]
    have hprod : (Real.sqrt 2 + ε) * (2 * y - (p : ℝ) + 1) ≤
        (Real.sqrt 2 + ε) * (R.optCost K : ℝ) :=
      mul_le_mul_of_nonneg_left hopt_lo (by positivity)
    have hexp : (Real.sqrt 2 + ε) * (2 * y - (p : ℝ) + 1) =
        2 * (Real.sqrt 2 * y) + 2 * ε * y - (Real.sqrt 2 + ε) * ((p : ℝ) - 1) := by ring
    have hC_bound : 2 * (K : ℝ) + (Real.sqrt 2 + ε) * ((p : ℝ) - 1) < 2 * ε * y := by
      have : (Real.sqrt 2 + ε) * ((p : ℝ) - 1) ≤
          (Real.sqrt 2 + ε) * ((K : ℝ) + (p : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      dsimp [C] at hCy; linarith
    linarith
  have hlower_diff : Real.sqrt 2 - ((alg1.run K R).cost R K : ℝ) / (R.optCost K : ℝ) < ε := by
    have h1 : (Real.sqrt 2 - ε) * (R.optCost K : ℝ) < ((alg1.run K R).cost R K : ℝ) := by
      rcases le_or_gt (Real.sqrt 2 - ε) 0 with hneg | hpos
      · have : (Real.sqrt 2 - ε) * (R.optCost K : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg hopt_pos.le
        have hcost_pos : (0 : ℝ) < ((alg1.run K R).cost R K : ℝ) := by
          have := (alg1.run K R).add_one_le_cost_of_isFeasible hK (alg1.isFeasible hK R)
          exact_mod_cast (by omega : 0 < (alg1.run K R).cost R K)
        linarith
      · have hprod : (Real.sqrt 2 - ε) * (R.optCost K : ℝ) ≤
            (Real.sqrt 2 - ε) * (2 * y + (K : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hopt_hi hpos.le
        have hexp : (Real.sqrt 2 - ε) * (2 * y + (K : ℝ) + 1) =
            2 * (Real.sqrt 2 * y) - 2 * ε * y + (Real.sqrt 2 - ε) * ((K : ℝ) + 1) := by ring
        have hε_lt : ε < Real.sqrt 2 := by linarith
        have hK_le : (Real.sqrt 2 - ε) * ((K : ℝ) + 1) ≤
            (Real.sqrt 2 + ε) * ((K : ℝ) + (p : ℝ) + 1) := by nlinarith
        dsimp [C] at hCy; linarith
    have h2 := (lt_div_iff₀ hopt_pos).mpr h1
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨hupper_diff, by linarith⟩

/-- Worst-case competitive ratio of `alg1` over all `p`-bounded inputs with `n + 1` jobs tends
to `√2` as `n → ∞`. -/
theorem alg1_isBounded_worstCaseRatio_tendsto_sqrt2 {p K : ℤ} (hp : 1 ≤ p) (hK : 1 ≤ K) :
    Filter.Tendsto (fun n : ℕ ↦
      sSup { r : ℝ | ∃ I : Input, I.IsBounded p ∧ I.numJobs = n + 1 ∧
        r = ((alg1.run K I).cost I K : ℝ) / (I.optCost K : ℝ) })
      Filter.atTop (nhds (Real.sqrt 2)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := alg1_isBounded_ratio_eventually_le hp hK (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (alg1_regularInput_ratio_tendsto_sqrt2 hp hK) ε hε
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let S : Set ℝ := { r : ℝ | ∃ I : Input, I.IsBounded p ∧ I.numJobs = n + 1 ∧
    r = ((alg1.run K I).cost I K : ℝ) / (I.optCost K : ℝ) }
  let R := regularInput (n + 1) p (Nat.succ_pos n) hp
  have hR_mem : ((alg1.run K R).cost R K : ℝ) / (R.optCost K : ℝ) ∈ S :=
    ⟨R, isBounded_regularInput (n + 1) p (Nat.succ_pos n) hp,
      numJobs_regularInput (n + 1) p (Nat.succ_pos n) hp, rfl⟩
  have hS_ne : S.Nonempty := ⟨_, hR_mem⟩
  have hS_bdd : BddAbove S := by
    refine ⟨2, ?_⟩
    rintro _ ⟨I, _, _, rfl⟩
    have hopt_pos : (0 : ℝ) < (I.optCost K : ℝ) := by
      have := I.add_one_le_optCost hK; exact_mod_cast (by omega : 0 < I.optCost K)
    exact (div_le_iff₀ hopt_pos).mpr (alg1_isCompetitive_two.cost_le hK I)
  have hsup_le : sSup S ≤ Real.sqrt 2 + ε / 2 := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨I, hb, hnum, rfl⟩
    exact hN₁ I hb (by have := le_max_left N₁ N₂; omega)
  have hsup_ge : ((alg1.run K R).cost R K : ℝ) / (R.optCost K : ℝ) ≤ sSup S :=
    le_csSup hS_bdd hR_mem
  have hR_dist := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  rw [Real.dist_eq, abs_sub_lt_iff] at hR_dist
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

end Theorem2Sqrt2Competitive

end Papers.arxiv_2208_02748
