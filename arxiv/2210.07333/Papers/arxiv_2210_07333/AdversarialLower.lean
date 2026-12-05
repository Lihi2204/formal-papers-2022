module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadTaghi Hajiaghayi, MohammadReza
   Khani, Debmalya Panigrahi, Max Springer, "Online Algorithms for the Santa Claus Problem",
   arXiv:2210.07333, https://arxiv.org/abs/2210.07333. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2210_07333.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adversarial Lower Bound and Private/Public Hard Instance Construction

This module constructs the private/public hard instance family and proves Theorem 1.3
(`thm:ad-upper`, `main.tex:194-196`, Appendix A.1, `main.tex:633-637`) of Hajiaghayi, Khani,
Panigrahi, and Springer (`arXiv:2210.07333`):

- `instOfAgentPerm n k ρ`: `n` agents and `n * k` items consisting of `k` public items (valued at
  `1` by every agent, placed at indices `0, …, k - 1`) and `k` private items for each of the
  `n - 1` private agents `ρ 1, …, ρ (n - 1)` (valued at `1` solely by that agent and `0` by all
  others), leaving agent `ρ 0` as the unique public agent.
- `privatePublicInstance n k pub`: specialization to `ρ = Equiv.swap 0 pub`, making `pub` the
  public agent.
- `optInt_instOfAgentPerm` and `optFrac_instOfAgentPerm`: both the integral and fractional offline
  optima equal `k`.
- **Theorem 1.3 (`thm:ad-upper`)**: in the adversarial arrival model, no deterministic online
  fractional algorithm (`thm_adversarial_lower_frac`), randomized online fractional algorithm
  (`thm_adversarial_lower_randFrac`), or behavioral randomized online integral algorithm
  (`thm_adversarial_lower_randInt`) can obtain a competitive ratio strictly better than `1 / n`
  (even for arbitrarily large `OPT = k ≥ 1`).

## Main definitions

- `Papers.arxiv_2210_07333.instOfAgentPerm`
- `Papers.arxiv_2210_07333.privatePublicInstance`

## Main results

- `Papers.arxiv_2210_07333.optInt_instOfAgentPerm`,
  `Papers.arxiv_2210_07333.optFrac_instOfAgentPerm`
- `Papers.arxiv_2210_07333.thm_adversarial_lower_frac`
- `Papers.arxiv_2210_07333.thm_adversarial_lower_randFrac`
- `Papers.arxiv_2210_07333.thm_adversarial_lower_randInt`
- `Papers.arxiv_2210_07333.thm_adversarial_no_better_than_inv_n` (Theorem 1.3 / `thm:ad-upper`)
-/

public section

namespace Papers.arxiv_2210_07333

open Finset

/-! ### Private/Public Hard Instance Family -/

/-- The private/public Santa Claus instance parameterized by an agent relabeling
`ρ : Equiv.Perm (Fin n)` (`main.tex:453, 634`):
- items `t` with `t.val < k` (`t.val / k = 0`) are `k` **public** items valued at `1` by every
  agent;
- items `t` with `k ≤ t.val` belong to block `j = t.val / k ∈ {1, …, n - 1}` and are **private**
  items valued at `1` exclusively by agent `ρ j` and `0` by every other agent.

Agent `ρ 0` is the unique public agent. -/
def instOfAgentPerm (n k : ℕ) (ρ : Equiv.Perm (Fin n)) : SantaClausInstance (n * k) n where
  val t i :=
    if t.val < k then 1
    else if h : t.val / k < n then
      if i = ρ ⟨t.val / k, h⟩ then 1 else 0
    else 0
  val_mem t i := by
    split_ifs <;> norm_num

/-- Specialization of `instOfAgentPerm` making `pub : Fin n` the public agent. -/
def privatePublicInstance (n k : ℕ) [NeZero n] (pub : Fin n) : SantaClausInstance (n * k) n :=
  instOfAgentPerm n k (Equiv.swap (0 : Fin n) pub)

theorem instOfAgentPerm_val_public {n k : ℕ} (ρ : Equiv.Perm (Fin n)) {t : Fin (n * k)}
    (ht : t.val < k) (i : Fin n) :
    (instOfAgentPerm n k ρ).val t i = 1 := by
  unfold instOfAgentPerm
  simp [ht]

/-- Helper bound: for `t : Fin (n * k)`, its block index `t.val / k` lies in `Fin n`. -/
private theorem div_lt_of_fin_mul {n k : ℕ} (t : Fin (n * k)) : t.val / k < n :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (mul_comm n k))

theorem instOfAgentPerm_val_private {n k : ℕ} (ρ : Equiv.Perm (Fin n)) {t : Fin (n * k)}
    (ht : k ≤ t.val) (i : Fin n) :
    (instOfAgentPerm n k ρ).val t i =
      if i = ρ ⟨t.val / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (mul_comm n k))⟩
      then 1 else 0 := by
  unfold instOfAgentPerm
  have hnot : ¬ t.val < k := not_lt.mpr ht
  have hdiv : t.val / k < n := div_lt_of_fin_mul t
  simp [hnot, hdiv]

theorem instOfAgentPerm_val_pubAgent_private {n k : ℕ} [NeZero n] (ρ : Equiv.Perm (Fin n))
    {t : Fin (n * k)} (ht : k ≤ t.val) :
    (instOfAgentPerm n k ρ).val t (ρ 0) = 0 := by
  rw [instOfAgentPerm_val_private ρ ht]
  have hpos : 0 < t.val / k := by
    have hk : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.mul_zero] at t
      exact Fin.elim0 t
    exact Nat.div_pos ht hk
  have hne : ρ 0 ≠ ρ ⟨t.val / k, div_lt_of_fin_mul t⟩ := by
    intro heq
    have := congrArg Fin.val (ρ.injective heq)
    simp only [Fin.val_zero] at this
    omega
  simp [hne]

/-- The public agent `ρ 0` receives at most `k` total value under any fractional allocation, and
in fact receives value solely from the `k` public items `t.val < k`. -/
theorem agentValue_pubAgent_eq_public_sum {n k : ℕ} [NeZero n] (ρ : Equiv.Perm (Fin n))
    (x : Fin (n * k) → Fin n → ℝ) :
    agentValue (instOfAgentPerm n k ρ) x (ρ 0) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (n * k) ↦ t.val < k), x t (ρ 0) := by
  rw [agentValue_eq_sum]
  calc ∑ t : Fin (n * k), (instOfAgentPerm n k ρ).val t (ρ 0) * x t (ρ 0)
      = ∑ t : Fin (n * k), if t.val < k then x t (ρ 0) else 0 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t.val < k
        · rw [instOfAgentPerm_val_public ρ ht, one_mul]
          simp only [ht, ite_true]
        · rw [instOfAgentPerm_val_pubAgent_private ρ (not_lt.mp ht), zero_mul]
          simp only [ht, ite_false]
    _ = ∑ t ∈ Finset.univ.filter (fun t : Fin (n * k) ↦ t.val < k), x t (ρ 0) := by
        rw [Finset.sum_filter]

/-- Every fractional allocation gives the public agent `ρ 0` at most `k` total value. -/
theorem agentValue_pubAgent_le {n k : ℕ} [NeZero n] (ρ : Equiv.Perm (Fin n))
    {x : Fin (n * k) → Fin n → ℝ} (hx : IsFracAlloc (n * k) n x) :
    agentValue (instOfAgentPerm n k ρ) x (ρ 0) ≤ k := by
  rw [agentValue_pubAgent_eq_public_sum]
  have hcard : (Finset.univ.filter (fun t : Fin (n * k) ↦ t.val < k)).card = k := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hkm : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
    refine (Finset.card_bij (fun t ht ↦
        (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun s _ ↦ ⟨⟨s.val, lt_of_lt_of_le s.isLt hkm⟩, by simp [s.isLt], by ext; rfl⟩)).trans
      (by simp)
  calc ∑ t ∈ Finset.univ.filter (fun t : Fin (n * k) ↦ t.val < k), x t (ρ 0)
      ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin (n * k) ↦ t.val < k), (1 : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ hx.le_one t (ρ 0)
    _ = k := by simp [hcard]

/-- Both the integral optimum and the fractional optimum of `instOfAgentPerm n k ρ` equal `k`
(`main.tex:453, 636`). -/
theorem optInt_instOfAgentPerm {n k : ℕ} [NeZero n] (ρ : Equiv.Perm (Fin n)) :
    optInt (instOfAgentPerm n k ρ) = k := by
  apply le_antisymm
  · refine optInt_le _ fun a ↦ ?_
    exact (minAgentValue_le _ _ (ρ 0)).trans
      (agentValue_pubAgent_le ρ (isFracAlloc_intAllocToFrac a))
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using optInt_nonneg (instOfAgentPerm n 0 ρ)
    -- Assign each item `t` in block `t.val / k` to agent `ρ (t.val / k)`.
    let a : Fin (n * k) → Option (Fin n) := fun t ↦
      some (ρ ⟨t.val / k, div_lt_of_fin_mul t⟩)
    refine le_trans ?_ (le_optInt (instOfAgentPerm n k ρ) a)
    refine le_minAgentValue _ _ fun i ↦ ?_
    rw [agentValue_intAllocToFrac]
    -- Count the `k` items in block `j = ρ.symm i`.
    let j : Fin n := ρ.symm i
    let B : Finset (Fin (n * k)) := Finset.univ.filter (fun t : Fin (n * k) ↦ t.val / k = j.val)
    have hBcard : B.card = k := by
      refine (Finset.card_bij (fun t _ ↦ (⟨t.val % k, Nat.mod_lt _ hkpos⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (by simp)
      · intro t₁ ht₁ t₂ ht₂ hmod
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        have hmod' : t₁.val % k = t₂.val % k := by simpa using congrArg Fin.val hmod
        have hdiv_eq : t₁.val / k = t₂.val / k := ht₁.trans ht₂.symm
        have h1 := Nat.div_add_mod t₁.val k
        have h2 := Nat.div_add_mod t₂.val k
        exact Fin.ext (by rw [← h1, ← h2, hdiv_eq, hmod'])
      · intro r _
        have hlt : j.val * k + r.val < n * k := by
          have hj : j.val + 1 ≤ n := j.isLt
          calc j.val * k + r.val < j.val * k + k := Nat.add_lt_add_left r.isLt _
            _ = (j.val + 1) * k := by ring
            _ ≤ n * k := Nat.mul_le_mul_right k hj
        refine ⟨⟨j.val * k + r.val, hlt⟩, ?_, ?_⟩
        · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt r.isLt, add_zero]
        · ext
          simp only [mul_comm j.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hterm : ∀ t : Fin (n * k),
        (if a t = some i then (instOfAgentPerm n k ρ).val t i else 0) =
          if t ∈ B then 1 else 0 := by
      intro t
      have hdiv : t.val / k < n := div_lt_of_fin_mul t
      have ha_iff : a t = some i ↔ t ∈ B := by
        simp only [a, B, Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq]
        constructor
        · intro h
          have : (⟨t.val / k, hdiv⟩ : Fin n) = ρ.symm i := by
            apply ρ.injective
            simpa using h
          exact congrArg Fin.val this
        · intro h
          have : (⟨t.val / k, hdiv⟩ : Fin n) = j := Fin.ext h
          rw [this]
          simp [j]
      by_cases htB : t ∈ B
      · have hat : a t = some i := ha_iff.mpr htB
        simp only [hat, htB, ite_true]
        by_cases htk : t.val < k
        · exact instOfAgentPerm_val_public ρ htk i
        · rw [instOfAgentPerm_val_private ρ (not_lt.mp htk) i]
          simp only [a, Option.some.injEq] at hat
          simp only [hat.symm, ite_true]
      · have hnat : a t ≠ some i := fun h ↦ htB (ha_iff.mp h)
        simp only [hnat, htB, ite_false]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp [hBcard]

theorem optFrac_instOfAgentPerm {n k : ℕ} [NeZero n] (ρ : Equiv.Perm (Fin n)) :
    optFrac (instOfAgentPerm n k ρ) = k := by
  apply le_antisymm
  · refine optFrac_le _ fun x hx ↦ ?_
    exact (minAgentValue_le _ _ (ρ 0)).trans (agentValue_pubAgent_le ρ hx)
  · rw [← optInt_instOfAgentPerm ρ]
    exact optInt_le_optFrac _

theorem optInt_privatePublicInstance {n k : ℕ} [NeZero n] (pub : Fin n) :
    optInt (privatePublicInstance n k pub) = k :=
  optInt_instOfAgentPerm (Equiv.swap (0 : Fin n) pub)

theorem optFrac_privatePublicInstance {n k : ℕ} [NeZero n] (pub : Fin n) :
    optFrac (privatePublicInstance n k pub) = k :=
  optFrac_instOfAgentPerm (Equiv.swap (0 : Fin n) pub)

/-! ### Theorem 1.3: Adversarial Lower Bound (`thm:ad-upper`, `main.tex:194-196, 633-637`) -/

/-- **Theorem 1.3, deterministic online fractional form** (`thm:ad-upper`, `main.tex:194-196,
633-637`): for any `n ≥ 1`, `k ≥ 0`, and any causal online fractional algorithm `alg`, there
exists an agent `pub : Fin n` such that on `privatePublicInstance n k pub` (which has
`optInt = optFrac = k`), `alg` achieves value at most `(1 / n) · optInt`. -/
theorem thm_adversarial_lower_frac {n k : ℕ} [NeZero n] (alg : OnlineFracAlg (n * k) n) :
    ∃ pub : Fin n,
      alg.valOn (privatePublicInstance n k pub) ≤
        (1 / (n : ℝ)) * optInt (privatePublicInstance n k pub) := by
  -- On the first `k` items (`t.val < k`), all `privatePublicInstance n k pub` agree identically.
  let refInst := privatePublicInstance n k (0 : Fin n)
  let xRef := alg.run refInst.val
  have hagree : ∀ (pub : Fin n) (t : Fin (n * k)), t.val < k →
      alg.run (privatePublicInstance n k pub).val t = xRef t := by
    intro pub t ht
    refine alg.run_eq_of_prefix_eq fun s hs ↦ ?_
    funext i
    have hsk : s.val < k := lt_of_le_of_lt hs ht
    dsimp [refInst]
    rw [privatePublicInstance, instOfAgentPerm_val_public _ hsk,
      privatePublicInstance, instOfAgentPerm_val_public _ hsk]
  let P : Finset (Fin (n * k)) := Finset.univ.filter (fun t : Fin (n * k) ↦ t.val < k)
  have hPcard : P.card = k := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hkm : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
    refine (Finset.card_bij (fun t ht ↦
        (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun s _ ↦ ⟨⟨s.val, lt_of_lt_of_le s.isLt hkm⟩, by simp [s.isLt], by ext; rfl⟩)).trans
      (by simp)
  -- The sum across all `n` agents of their reference allocations on the `k` public items is `≤ k`.
  have hsum_le : ∑ i : Fin n, ∑ t ∈ P, xRef t i ≤ k := by
    rw [Finset.sum_comm]
    calc ∑ t ∈ P, ∑ i : Fin n, xRef t i
        ≤ ∑ _t ∈ P, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ (alg.isFracAlloc_run refInst.val).sum_le_one t
      _ = k := by simp [hPcard]
  -- By pigeonhole, some agent `pub` receives at most `k / n` from the `k` public items.
  have hex : ∃ pub : Fin n, ∑ t ∈ P, xRef t pub ≤ (1 / (n : ℝ)) * k := by
    by_contra hnot
    push Not at hnot
    have hgt : ∑ i : Fin n, ((1 / (n : ℝ)) * k) < ∑ i : Fin n, ∑ t ∈ P, xRef t i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hnot i
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hconst : ∑ _i : Fin n, ((1 / (n : ℝ)) * k) = k := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne]
    linarith
  obtain ⟨pub, hpub⟩ := hex
  refine ⟨pub, ?_⟩
  rw [optInt_privatePublicInstance, OnlineFracAlg.valOn_eq]
  have hswap0 : (Equiv.swap (0 : Fin n) pub) 0 = pub := Equiv.swap_apply_left 0 pub
  have hle_pub : minAgentValue (privatePublicInstance n k pub)
      (alg.run (privatePublicInstance n k pub).val) ≤
      agentValue (privatePublicInstance n k pub)
        (alg.run (privatePublicInstance n k pub).val) pub :=
    minAgentValue_le _ _ pub
  have hval_pub : agentValue (privatePublicInstance n k pub)
      (alg.run (privatePublicInstance n k pub).val) pub = ∑ t ∈ P, xRef t pub := by
    have h1 := agentValue_pubAgent_eq_public_sum (Equiv.swap (0 : Fin n) pub)
      (alg.run (privatePublicInstance n k pub).val)
    rw [hswap0] at h1
    refine h1.trans ?_
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htk : t.val < k := (Finset.mem_filter.mp ht).2
    exact congrFun (hagree pub t htk) pub
  linarith

/-- **Theorem 1.3, randomized online fractional form** (`thm:ad-upper`, `main.tex:194-196,
633-637`): no randomized online fractional algorithm can beat competitive ratio `1 / n` in the
adversarial setting. -/
theorem thm_adversarial_lower_randFrac {Ω : Type*} [Fintype Ω] {n k : ℕ} [NeZero n]
    (alg : OnlineRandFracAlg Ω (n * k) n) :
    ∃ pub : Fin n,
      alg.expectedVal (privatePublicInstance n k pub) ≤
        (1 / (n : ℝ)) * optInt (privatePublicInstance n k pub) := by
  obtain ⟨pub, hpub⟩ := thm_adversarial_lower_frac alg.expectedAlloc
  exact ⟨pub, (alg.expectedVal_le_expectedAlloc (privatePublicInstance n k pub)).trans hpub⟩

/-- **Theorem 1.3, behavioral randomized online integral form** (`thm:ad-upper`, `main.tex:194-196,
633-637`): no behavioral randomized online integral algorithm can beat competitive ratio `1 / n`
in the adversarial setting. -/
theorem thm_adversarial_lower_randInt {n k : ℕ} [NeZero n] (alg : OnlineRandIntAlg (n * k) n) :
    ∃ pub : Fin n,
      alg.expectedVal (privatePublicInstance n k pub) ≤
        (1 / (n : ℝ)) * optInt (privatePublicInstance n k pub) := by
  obtain ⟨pub, hpub⟩ := thm_adversarial_lower_frac alg.expectedAlloc
  exact ⟨pub, (alg.expectedVal_le_expectedAlloc (privatePublicInstance n k pub)).trans hpub⟩

/-- **Theorem 1.3 (Impossibility statement, `thm:ad-upper`, `main.tex:194-196`)**: for any
`n ≥ 1`, any `k ≥ 1` (arbitrarily large `OPT = k`), and any `c > 1 / n`, no randomized online
fractional (or integral) algorithm achieves competitive ratio `c` in the adversarial setting. -/
theorem thm_adversarial_no_better_than_inv_n {Ω : Type*} [Fintype Ω] {n k : ℕ} [NeZero n]
    (hk : 0 < k) {c : ℝ} (hc : 1 / (n : ℝ) < c) (alg : OnlineRandFracAlg Ω (n * k) n) :
    ∃ inst : SantaClausInstance (n * k) n,
      optInt inst = k ∧ alg.expectedVal inst < c * optInt inst := by
  obtain ⟨pub, hpub⟩ := thm_adversarial_lower_randFrac alg
  refine ⟨privatePublicInstance n k pub, optInt_privatePublicInstance pub, ?_⟩
  have hopt_pos : (0 : ℝ) < optInt (privatePublicInstance n k pub) := by
    rw [optInt_privatePublicInstance]
    exact_mod_cast hk
  have hlt : (1 / (n : ℝ)) * optInt (privatePublicInstance n k pub) <
      c * optInt (privatePublicInstance n k pub) :=
    mul_lt_mul_of_pos_right hc hopt_pos
  exact lt_of_le_of_lt hpub hlt

end Papers.arxiv_2210_07333
