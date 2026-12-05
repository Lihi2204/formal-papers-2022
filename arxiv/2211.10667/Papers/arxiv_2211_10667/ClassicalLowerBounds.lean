module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Shihao Zhang, Lvzhou Li,
   "Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems",
   arXiv:2211.10667, https://arxiv.org/abs/2211.10667, DOI:
   https://doi.org/10.1016/j.tcs.2023.114255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10667.Defs
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Query Lower Bounds for HSP (Section 4)

This module formalizes Section 4 and Theorem 3 (`th:lowerbounds`) of Xiaowei Huang, Shihao Zhang,
and Lvzhou Li, *Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid
Problems* (`arXiv:2211.10667`).

## Main results

* `Papers.arxiv_2211_10667.card_hspPairs`: exact count `N = C(n, 2) · 2^(n - 2)` of valid
  unordered HSP pairs `{s, s'}` (Eq. (19)), and `N = n(n - 1) · 2^(n - 3)` for `n ≥ 3`.
* `Papers.arxiv_2211_10667.card_image_evalPure_le_pow`: information-theoretic leaf bound
  `|image| ≤ |α|^d` for any `d`-query deterministic `Cslib.OracleComp` over an `α`-valued oracle.
* `Papers.arxiv_2211_10667.classical_maxInnerProd_lower_bound`: any deterministic `d`-query
  algorithm for HSP with the max inner product oracle satisfies `d ≥ ⌈log_n N⌉` and
  `d ≥ (2 / 3) · n / log₂ n` for all `n ≥ 3` (`d ≥ n / log₂ n` for `n ≥ 4`).
* `Papers.arxiv_2211_10667.classical_subSet_lower_bound`: any deterministic `Cslib.DecisionTree`
  (or `Cslib.OracleComp`) solving HSP with the sub-set oracle satisfies `d ≥ ⌈log₂ N⌉`,
  `d ≥ n` (`n ≥ 3`), `d ≥ n + 1` (`n ≥ 4`), and `d ≥ n + c` for any `c` and large `n`.
* `Papers.arxiv_2211_10667.randomized_maxInnerProd_lower_bound` and
  `Papers.arxiv_2211_10667.randomized_subSet_lower_bound`: bounded-error randomized extensions
  yielding the same `Ω(n / log₂ n)` and `n + Ω(1)` lower bounds.
* `Papers.arxiv_2211_10667.theorem3_classical_lower_bounds`: **Theorem 3** (`th:lowerbounds`).
-/

public section

namespace Papers.arxiv_2211_10667

open Finset Cslib Cslib.BitString

/-! ### Exact cardinality of valid HSP pairs (Eq. (19), `main.tex:654`) -/

/-- Exact count of unordered HSP pairs `{s, s'} ⊆ {0, 1}^n`:
`N = C(n, 2) · 2^(n - 2)` (Eq. (19), `main.tex:654`). -/
theorem card_hspPairs (n : ℕ) : (hspPairs n).card = n.choose 2 * 2 ^ (n - 2) := by
  let P := (univ : Finset (Fin n)).powersetCard 2
  let fiber (A : Finset (Fin n)) : Finset (BitString n) :=
    univ.filter fun b => ∀ l ∈ A, b l = false
  have hcard_fiber : ∀ A ∈ P, (fiber A).card = 2 ^ (n - 2) := by
    intro A hA
    have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    let e : {b : BitString n // ∀ l ∈ A, b l = false} ≃ ({l : Fin n // l ∉ A} → Bool) :=
      { toFun := fun b r => b.1 r.1
        invFun := fun g =>
          ⟨fun l => if hl : l ∈ A then false else g ⟨l, hl⟩, fun l hl => by simp [hl]⟩
        left_inv := fun ⟨b, hb⟩ => by
          ext l
          by_cases hl : l ∈ A
          · simp [hl, hb l hl]
          · simp [hl]
        right_inv := fun g => by
          funext r
          simp [r.2] }
    have hsub : (fiber A).card = Fintype.card {b : BitString n // ∀ l ∈ A, b l = false} := by
      rw [Fintype.card_subtype]
    rw [hsub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
    have hcompl : Fintype.card {l : Fin n // l ∉ A} = n - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hA2]
    rw [hcompl]
  -- Bijection between `P.sigma fiber` and `hspPairs n`.
  let mkPair : (p : Σ _ : Finset (Fin n), BitString n) → Finset (BitString n) := fun p =>
    if hne : p.1.Nonempty then
      {p.2 + singleBit (p.1.min' hne), p.2 + singleBit (p.1.max' hne)}
    else ∅
  have hbij : (P.sigma fiber).card = (hspPairs n).card := by
    refine Finset.card_bij (fun p _ => mkPair p) ?_ ?_ ?_
    · intro ⟨A, b⟩ hp
      simp only [Finset.mem_sigma, P, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        fiber, Finset.mem_filter, Finset.mem_univ] at hp
      obtain ⟨hA2, hb⟩ := hp
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      set i := A.min' hAne
      set j := A.max' hAne
      have hiA : i ∈ A := Finset.min'_mem A hAne
      have hjA : j ∈ A := Finset.max'_mem A hAne
      have hij : i ≠ j := by
        intro heq
        have hsub : A ⊆ {i} := fun l hl => by
          have h1 : i ≤ l := Finset.min'_le A l hl
          have h2 : l ≤ j := Finset.le_max' A l hl
          rw [← heq] at h2
          exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
        have := Finset.card_le_card hsub
        rw [hA2, Finset.card_singleton] at this
        omega
      refine mem_hspPairs.mpr ⟨b + singleBit i, b + singleBit j, ?_, ?_⟩
      · refine isHSPPair_of_diff_indices hij ?_ ?_ ?_ ?_ ?_
        · change (b i ^^ decide (i = i)) = true; simp [hb i hiA]
        · change (b j ^^ decide (j = i)) = false; simp [hb j hjA, Ne.symm hij]
        · change (b i ^^ decide (i = j)) = false; simp [hb i hiA, hij]
        · change (b j ^^ decide (j = j)) = true; simp [hb j hjA]
        · intro l hli hlj
          change (b l ^^ decide (l = i)) = (b l ^^ decide (l = j))
          simp [hli, hlj]
      · simp [mkPair, hAne, i, j]
    · intro ⟨A₁, b₁⟩ hp₁ ⟨A₂, b₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, P, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        fiber, Finset.mem_filter, Finset.mem_univ] at hp₁ hp₂
      obtain ⟨hA₁, hb₁⟩ := hp₁
      obtain ⟨hA₂, hb₂⟩ := hp₂
      have hAne₁ : A₁.Nonempty := Finset.card_pos.mp (by omega)
      have hAne₂ : A₂.Nonempty := Finset.card_pos.mp (by omega)
      have hA_eq : ∀ (A : Finset (Fin n)) (hA : A.card = 2) (hAne : A.Nonempty),
          A = {A.min' hAne, A.max' hAne} := by
        intro A hA hAne
        have hmin : A.min' hAne ∈ A := Finset.min'_mem A hAne
        have hmax : A.max' hAne ∈ A := Finset.max'_mem A hAne
        have hne : A.min' hAne ≠ A.max' hAne := by
          intro h
          have hle : A ⊆ {A.min' hAne} := fun l hl =>
            Finset.mem_singleton.mpr (le_antisymm (h ▸ Finset.le_max' A l hl)
              (Finset.min'_le A l hl))
          have := Finset.card_le_card hle
          rw [hA, Finset.card_singleton] at this; omega
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hl
          · exact hmin
          · exact Finset.mem_singleton.mp hl ▸ hmax
        · rw [hA, Finset.card_pair hne]
      -- Recover `(A, b)` uniquely from `{b + e_i, b + e_j}`.
      have hrec_base : ∀ (A : Finset (Fin n)) (b : BitString n) (hA : A.card = 2)
          (hAne : A.Nonempty) (_ : ∀ l ∈ A, b l = false),
          bitAnd (b + singleBit (A.min' hAne)) (b + singleBit (A.max' hAne)) = b := by
        intro A b hA hAne hb
        have hmin : A.min' hAne ∈ A := Finset.min'_mem A hAne
        have hmax : A.max' hAne ∈ A := Finset.max'_mem A hAne
        have hne : A.min' hAne ≠ A.max' hAne := by
          intro h
          have hle : A ⊆ {A.min' hAne} := fun l hl =>
            Finset.mem_singleton.mpr (le_antisymm (h ▸ Finset.le_max' A l hl)
              (Finset.min'_le A l hl))
          have := Finset.card_le_card hle
          rw [hA, Finset.card_singleton] at this; omega
        funext l
        change ((b l ^^ decide (l = A.min' hAne)) && (b l ^^ decide (l = A.max' hAne))) = b l
        by_cases h1 : l = A.min' hAne
        · subst h1; simp [hb _ hmin, hne]
        · by_cases h2 : l = A.max' hAne
          · subst h2; simp [hb _ hmax, hne.symm]
          · simp [h1, h2]
      have hrec_diff : ∀ (A : Finset (Fin n)) (b : BitString n) (hA : A.card = 2)
          (hAne : A.Nonempty),
          idxSet ((b + singleBit (A.min' hAne)) + (b + singleBit (A.max' hAne))) = A := by
        intro A b hA hAne
        conv_rhs => rw [hA_eq A hA hAne]
        have hne : A.min' hAne ≠ A.max' hAne := by
          intro h
          have hle : A ⊆ {A.min' hAne} := fun l hl =>
            Finset.mem_singleton.mpr (le_antisymm (h ▸ Finset.le_max' A l hl)
              (Finset.min'_le A l hl))
          have := Finset.card_le_card hle
          rw [hA, Finset.card_singleton] at this; omega
        ext l
        simp only [mem_idxSet, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
        change ((b l ^^ decide (l = A.min' hAne)) ^^ (b l ^^ decide (l = A.max' hAne))) = true ↔ _
        by_cases h1 : l = A.min' hAne
        · subst h1; cases b _ <;> simp [hne]
        · by_cases h2 : l = A.max' hAne
          · subst h2; cases b _ <;> simp [h1]
          · cases b l <;> simp [h1, h2]
      dsimp only [mkPair] at heq
      simp only [hAne₁, hAne₂, ↓reduceDIte] at heq
      set x₁ := b₁ + singleBit (A₁.min' hAne₁)
      set y₁ := b₁ + singleBit (A₁.max' hAne₁)
      set x₂ := b₂ + singleBit (A₂.min' hAne₂)
      set y₂ := b₂ + singleBit (A₂.max' hAne₂)
      have hpair : (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
        have hx1 : x₁ ∈ ({x₂, y₂} : Finset (BitString n)) := heq ▸ Finset.mem_insert_self x₁ {y₁}
        have hy1 : y₁ ∈ ({x₂, y₂} : Finset (BitString n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hy1
        have hne1 : x₁ ≠ y₁ := by
          intro hxy
          have h0 : idxSet (x₁ + y₁) = ∅ := by
            rw [hxy]
            ext l; simp only [mem_idxSet, Pi.add_apply, Finset.notMem_empty, iff_false]
            change ¬((y₁ l ^^ y₁ l) = true); simp
          rw [hrec_diff A₁ b₁ hA₁ hAne₁] at h0
          rw [h0] at hA₁; simp at hA₁
        rcases hx1 with hx1 | hx1
        · rcases hy1 with hy1 | hy1
          · exact absurd (hx1.trans hy1.symm) hne1
          · exact Or.inl ⟨hx1, hy1⟩
        · rcases hy1 with hy1 | hy1
          · exact Or.inr ⟨hx1, hy1⟩
          · exact absurd (hx1.trans hy1.symm) hne1
      have hAeq : A₁ = A₂ := by
        rw [← hrec_diff A₁ b₁ hA₁ hAne₁, ← hrec_diff A₂ b₂ hA₂ hAne₂]
        change idxSet (x₁ + y₁) = idxSet (x₂ + y₂)
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, add_comm]
      have hbeq : b₁ = b₂ := by
        rw [← hrec_base A₁ b₁ hA₁ hAne₁ hb₁, ← hrec_base A₂ b₂ hA₂ hAne₂ hb₂]
        change bitAnd x₁ y₁ = bitAnd x₂ y₂
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, bitAnd_comm]
      subst hAeq; subst hbeq; rfl
    · intro S hS
      obtain ⟨s, s', h, rfl⟩ := mem_hspPairs.mp hS
      obtain ⟨i, j, hij, hsi, hsj, hs'i, hs'j, hagree⟩ := h.exists_diff_indices
      let A : Finset (Fin n) := {i, j}
      have hA2 : A.card = 2 := Finset.card_pair hij
      have hAne : A.Nonempty := ⟨i, Finset.mem_insert_self i {j}⟩
      let b : BitString n := bitAnd s s'
      have hb : ∀ l ∈ A, b l = false := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · simp [b, hs'i]
        · rw [Finset.mem_singleton.mp hl]; simp [b, hsj]
      refine ⟨⟨A, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩, ?_⟩
      dsimp only [mkPair]
      simp only [hAne, ↓reduceDIte]
      have hmin_max : (A.min' hAne = i ∧ A.max' hAne = j) ∨
          (A.min' hAne = j ∧ A.max' hAne = i) := by
        have hmin_mem := Finset.min'_mem A hAne
        have hmax_mem := Finset.max'_mem A hAne
        have hne : A.min' hAne ≠ A.max' hAne := by
          intro hEq
          have hle : A ⊆ {A.min' hAne} := fun l hl =>
            Finset.mem_singleton.mpr (le_antisymm (hEq ▸ Finset.le_max' A l hl)
              (Finset.min'_le A l hl))
          have := Finset.card_le_card hle
          rw [hA2, Finset.card_singleton] at this; omega
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hmin_mem hmax_mem
        rcases hmin_mem with h1 | h1 <;> rcases hmax_mem with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hne
      have hbs : b + singleBit i = s := by
        funext l
        change (bitAnd s s' l ^^ decide (l = i)) = s l
        by_cases hli : l = i
        · subst hli; simp [hsi, hs'i]
        · by_cases hlj : l = j
          · subst hlj; simp [hsj, hli]
          · simp [hli, hagree l hli hlj]
      have hbs' : b + singleBit j = s' := by
        funext l
        change (bitAnd s s' l ^^ decide (l = j)) = s' l
        by_cases hlj : l = j
        · subst hlj; simp [hsj, hs'j]
        · by_cases hli : l = i
          · subst hli; simp [hs'i, hlj]
          · simp [hlj, hagree l hli hlj]
      rcases hmin_max with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hbs, hbs']
      · rw [h1, h2, hbs', hbs, Finset.pair_comm]
  rw [← hbij, Finset.card_sigma, Finset.sum_congr rfl hcard_fiber, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Eq. (19) (`main.tex:654`) in product form for `n ≥ 3`:
`N = n * (n - 1) * 2 ^ (n - 3)`. -/
theorem card_hspPairs_eq_mul {n : ℕ} (hn : 3 ≤ n) :
    (hspPairs n).card = n * (n - 1) * 2 ^ (n - 3) := by
  rw [card_hspPairs, Nat.choose_two_right]
  have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, mul_comm]
  rw [hpow, ← Nat.mul_assoc]
  have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  rw [Nat.div_mul_cancel heven]

/-! ### General information-theoretic leaf bounds for `Cslib.OracleComp` -/

/-- **General `q`-ary leaf-count bound**: a deterministic `Cslib.OracleComp` making at most `d`
queries to an `α`-valued oracle takes at most `|α|^d` distinct output values across all inputs. -/
theorem card_image_evalPure_le_pow {ι α β : Type} [Fintype α] [Nonempty α] [DecidableEq β]
    {prog : OracleComp (fun _ : ι => α) β} {d : ℕ} (hbound : prog.IsQueryBounded d)
    (F : Finset (ι → α)) :
    (F.image fun h => OracleComp.evalPure h prog).card ≤ (Fintype.card α) ^ d := by
  classical
  induction hbound generalizing F with
  | pure a d =>
    have hsub : (F.image fun _ => a).card ≤ 1 := by
      refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_singleton a).le
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_singleton_self a
    have hpos : 1 ≤ (Fintype.card α) ^ d :=
      Nat.one_le_pow d _ Fintype.card_pos
    exact hsub.trans hpos
  | liftBind q cont d _ ih =>
    have hsub :
        (F.image fun h => OracleComp.evalPure h (OracleComp.query q >>= cont)) ⊆
        univ.biUnion fun a : α =>
          (F.filter fun h : ι → α => h q = a).image fun h => OracleComp.evalPure h (cont a) := by
      intro y hy
      obtain ⟨h, hF, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_biUnion.mpr ⟨h q, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨h, Finset.mem_filter.mpr ⟨hF, rfl⟩, by simp⟩⟩
    calc (F.image fun h => OracleComp.evalPure h (OracleComp.query q >>= cont)).card
        ≤ (univ.biUnion fun a : α =>
            (F.filter fun h : ι → α => h q = a).image fun h =>
              OracleComp.evalPure h (cont a)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ a : α, ((F.filter fun h : ι → α => h q = a).image fun h =>
            OracleComp.evalPure h (cont a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : α, (Fintype.card α) ^ d := Finset.sum_le_sum fun a _ => ih a _
      _ = (Fintype.card α) ^ (d + 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_succ, mul_comm]

/-- Counting lower bound for deterministic recovery on a finite set of instances `S`:
if `prog` makes at most `d` queries and recovers every `s ∈ S` from its oracle `oracle s`,
then `|S| ≤ |α|^d`. -/
theorem card_le_pow_of_evalPure_eq {ι α β γ : Type} [Fintype α] [Nonempty α]
    {prog : OracleComp (fun _ : ι => α) β} {d : ℕ} (hbound : prog.IsQueryBounded d)
    (S : Finset γ) (oracle : γ → ι → α) (target : γ → β) (htinj : Set.InjOn target S)
    (hsolve : ∀ s ∈ S, OracleComp.evalPure (oracle s) prog = target s) :
    S.card ≤ (Fintype.card α) ^ d := by
  classical
  have h1 : S.card = (S.image target).card := (Finset.card_image_of_injOn htinj).symm
  have hsub : S.image target ⊆ (S.image oracle).image (fun h => OracleComp.evalPure h prog) := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨oracle s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, hsolve s hs⟩
  rw [h1]
  exact (Finset.card_le_card hsub).trans (card_image_evalPure_le_pow hbound _)

/-- **Randomized (Yao-principle) counting lower bound**: if a finite mixture `μ` of `d`-query
`OracleComp` programs recovers `target s` with probability at least `p` on every `s ∈ S`,
then `p * |S| ≤ |α|^d`. -/
theorem mul_card_le_pow_of_randomized_oracleComp {ι α β γ : Type} [Fintype α] [Nonempty α]
    [DecidableEq β]
    {P : Finset (OracleComp (fun _ : ι => α) β)} (w : OracleComp (fun _ : ι => α) β → ℝ)
    (hw0 : ∀ prog ∈ P, 0 ≤ w prog) (hw1 : ∑ prog ∈ P, w prog = 1)
    {d : ℕ} (hbound : ∀ prog ∈ P, prog.IsQueryBounded d)
    (S : Finset γ) (oracle : γ → ι → α) (target : γ → β) (htinj : Set.InjOn target S)
    {p : ℝ}
    (hsolve : ∀ s ∈ S, p ≤ ∑ prog ∈ P, w prog *
      if OracleComp.evalPure (oracle s) prog = target s then 1 else 0) :
    p * (S.card : ℝ) ≤ ((Fintype.card α : ℝ) ^ d) := by
  classical
  have hsum_le :
      p * (S.card : ℝ) ≤
        ∑ prog ∈ P, w prog *
          ((S.filter fun s => OracleComp.evalPure (oracle s) prog = target s).card : ℝ) := by
    calc p * (S.card : ℝ)
        = ∑ _s ∈ S, p := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ s ∈ S, ∑ prog ∈ P, w prog *
            if OracleComp.evalPure (oracle s) prog = target s then 1 else 0 :=
          Finset.sum_le_sum fun s hs => hsolve s hs
      _ = ∑ prog ∈ P, ∑ s ∈ S, w prog *
            if OracleComp.evalPure (oracle s) prog = target s then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ prog ∈ P, w prog *
            ((S.filter fun s => OracleComp.evalPure (oracle s) prog = target s).card : ℝ) := by
          refine Finset.sum_congr rfl fun prog _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hterm_le : ∀ prog ∈ P,
      w prog *
        ((S.filter fun s => OracleComp.evalPure (oracle s) prog = target s).card : ℝ) ≤
        w prog * ((Fintype.card α : ℝ) ^ d) := by
    intro prog hprog
    refine mul_le_mul_of_nonneg_left ?_ (hw0 prog hprog)
    have hcard :
        (S.filter fun s => OracleComp.evalPure (oracle s) prog = target s).card ≤
          (Fintype.card α) ^ d := by
      refine card_le_pow_of_evalPure_eq (hbound prog hprog) _ oracle target ?_ ?_
      · exact htinj.mono (Finset.filter_subset _ S)
      · intro s hs; exact (Finset.mem_filter.mp hs).2
    exact_mod_cast hcard
  calc p * (S.card : ℝ)
      ≤ ∑ prog ∈ P, w prog * ((Fintype.card α : ℝ) ^ d) :=
        hsum_le.trans (Finset.sum_le_sum hterm_le)
    _ = (∑ prog ∈ P, w prog) * ((Fintype.card α : ℝ) ^ d) := by rw [← Finset.sum_mul]
    _ = (Fintype.card α : ℝ) ^ d := by rw [hw1, one_mul]

/-! ### Classical lower bounds for the Max Inner Product Oracle -/

/-- The `Fin n`-valued max inner product oracle for HSP (since `r(x) ∈ [0, n - 1]` for every
valid HSP pair, `main.tex:256, 657`). -/
@[expose] def maxInnerProdOracleFin {n : ℕ} (hn : 1 ≤ n) (S : Finset (BitString n))
    (x : BitString n) : Fin n :=
  ⟨min (maxInnerProdOracle S x) (n - 1), by omega⟩

theorem maxInnerProdOracleFin_val {n : ℕ} (hn : 1 ≤ n) (S : Finset (BitString n))
    (x : BitString n) :
    (maxInnerProdOracleFin hn S x : ℕ) = min (maxInnerProdOracle S x) (n - 1) := rfl

theorem maxInnerProdOracleFin_val_of_mem_hspPairs {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (BitString n)} (hS : S ∈ hspPairs n) (x : BitString n) :
    (maxInnerProdOracleFin hn S x : ℕ) = maxInnerProdOracle S x := by
  obtain ⟨s, s', h, rfl⟩ := mem_hspPairs.mp hS
  have hlt : maxInnerProdOracle {s, s'} x < n := by
    rw [← hspRankOracle_eq_maxInnerProdOracle]
    exact h.hspRankOracle_lt x
  simp [maxInnerProdOracleFin, Nat.min_eq_left (by omega : maxInnerProdOracle {s, s'} x ≤ n - 1)]

/-- **Deterministic classical lower bound for the max inner product oracle** (Eq. (20)):
any deterministic `d`-query algorithm solving HSP with `O_max : {0, 1}^n → Fin n` satisfies
`N ≤ n^d`, `⌈log_n N⌉ ≤ d`, `(2/3) * (n / log₂ n) ≤ d` for all `n ≥ 3`,
and `n / log₂ n ≤ d` for all `n ≥ 4`. -/
theorem classical_maxInnerProd_lower_bound {n d : ℕ} (hn : 3 ≤ n)
    (prog : OracleComp (fun _ : BitString n => Fin n) (Finset (BitString n)))
    (hbound : prog.IsQueryBounded d)
    (hsolve : ∀ S ∈ hspPairs n,
      OracleComp.evalPure (maxInnerProdOracleFin (by omega) S) prog = S) :
    (hspPairs n).card ≤ n ^ d ∧
      ⌈Real.logb (n : ℝ) ((hspPairs n).card : ℝ)⌉₊ ≤ d ∧
      (2 / 3 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpow : (hspPairs n).card ≤ n ^ d := by
    simpa [Fintype.card_fin] using
      card_le_pow_of_evalPure_eq hbound (hspPairs n)
        (maxInnerProdOracleFin (by omega)) id (Set.injOn_id _) hsolve
  have hNeq := card_hspPairs_eq_mul hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hNpos : (0 : ℝ) < ((hspPairs n).card : ℝ) := by
    rw [hNeq]
    have hnat : 0 < n * (n - 1) * 2 ^ (n - 3) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
    exact_mod_cast hnat
  have hlog_le : Real.logb (n : ℝ) ((hspPairs n).card : ℝ) ≤ (d : ℝ) := by
    rw [Real.logb_le_iff_le_rpow hn1 hNpos, Real.rpow_natCast]
    exact_mod_cast hpow
  have hceil : ⌈Real.logb (n : ℝ) ((hspPairs n).card : ℝ)⌉₊ ≤ d :=
    Nat.ceil_le.mpr hlog_le
  -- Bound `(hspPairs n).card ≥ 2 ^ (2n / 3)` (actually `N ≥ (3/4) * 2^n ≥ 2^(2n/3)` for `n ≥ 3`).
  have h2bound : (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) ≤ ((hspPairs n).card : ℝ) := by
    have hNge : (3 : ℝ) / 4 * (2 : ℝ) ^ n ≤ ((hspPairs n).card : ℝ) := by
      have hnat : 3 * 2 ^ n ≤ 4 * (hspPairs n).card := by
        rw [hNeq]
        have h6 : 6 ≤ n * (n - 1) := by
          have h1 : 3 ≤ n := hn
          have h2 : 2 ≤ n - 1 := by omega
          nlinarith
        have hpow_eq : 2 ^ n = 8 * 2 ^ (n - 3) := by
          conv_lhs => rw [show n = (n - 3) + 3 by omega]
          rw [pow_add]; ring
        rw [hpow_eq]
        nlinarith
      have hreal : (3 : ℝ) * (2 : ℝ) ^ n ≤ 4 * ((hspPairs n).card : ℝ) := by exact_mod_cast hnat
      linarith
    have h2cmp : (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) ≤ (3 : ℝ) / 4 * (2 : ℝ) ^ n := by
      have h34 : (2 : ℝ) ^ (-1 : ℝ) ≤ (3 : ℝ) / 4 := by
        rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_one]
        norm_num
      have hexp : (2 / 3 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 1 := by
        have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ))
          ≤ (2 : ℝ) ^ ((n : ℝ) - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (n : ℝ) := by
            rw [← Real.rpow_add (by norm_num)]; ring_nf
        _ = (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ n := by rw [Real.rpow_natCast]
        _ ≤ (3 : ℝ) / 4 * (2 : ℝ) ^ n := by gcongr
    exact h2cmp.trans hNge
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb2n_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hlogn_pos hlog2_pos
  have hasymp : (2 / 3 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
    have hlog2_le : (2 / 3 : ℝ) * (n : ℝ) ≤ Real.logb 2 ((hspPairs n).card : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hNpos]
      exact h2bound
    have hchange : Real.logb (n : ℝ) ((hspPairs n).card : ℝ) =
        Real.logb 2 ((hspPairs n).card : ℝ) / Real.logb 2 (n : ℝ) := by
      simp only [Real.logb]
      field_simp [hlog2_pos.ne', hlogn_pos.ne']
    have hstep : (2 / 3 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        Real.logb (n : ℝ) ((hspPairs n).card : ℝ) := by
      rw [hchange, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog2_le hlogb2n_pos.le
    exact hstep.trans hlog_le
  exact ⟨hpow, hceil, hasymp⟩

/-- **Randomized classical lower bound for the max inner product oracle**:
for any target success probability `p > 0`, any finite mixture of `d`-query `OracleComp` programs
solving HSP with probability at least `p` satisfies `p * N ≤ n^d`, and hence
`d = Ω(n / log₂ n)` (explicitly `(1 / 2) * (n / log₂ n) ≤ d` for sufficiently large `n`). -/
theorem randomized_maxInnerProd_lower_bound {p : ℝ} (hp : 0 < p) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {n d : ℕ} (hn3 : 3 ≤ n), N₀ ≤ n →
      ∀ (P : Finset (OracleComp (fun _ : BitString n => Fin n) (Finset (BitString n))))
        (w : OracleComp (fun _ : BitString n => Fin n) (Finset (BitString n)) → ℝ),
        (∀ prog ∈ P, 0 ≤ w prog) → (∑ prog ∈ P, w prog = 1) →
        (∀ prog ∈ P, prog.IsQueryBounded d) →
        (∀ S ∈ hspPairs n, p ≤ ∑ prog ∈ P, w prog *
          if OracleComp.evalPure (maxInnerProdOracleFin (by omega) S) prog = S then 1 else 0) →
        (1 / 2 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / p)
  refine ⟨max 4 (2 * K + 6), by omega, fun {n d} _ hn P w hw0 hw1 hbound hsolve => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hmain := mul_card_le_pow_of_randomized_oracleComp w hw0 hw1 hbound (hspPairs n)
    (maxInnerProdOracleFin (by omega)) id (Set.injOn_id _) hsolve
  rw [Fintype.card_fin] at hmain
  have hNeq := card_hspPairs_eq_mul (by omega : 3 ≤ n)
  -- For `n ≥ max 4 (2K + 6)`, `p * N ≥ 2^(n / 2)`.
  have hpN_ge : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ p * ((hspPairs n).card : ℝ) := by
    have hNge : (2 : ℝ) ^ n ≤ ((hspPairs n).card : ℝ) := by
      have hnat : 2 ^ n ≤ (hspPairs n).card := by
        rw [hNeq]
        have h12 : 8 ≤ n * (n - 1) := by
          have : 3 ≤ n - 1 := by omega
          nlinarith
        have hpow : 2 ^ n = 8 * 2 ^ (n - 3) := by
          conv_lhs => rw [show n = (n - 3) + 3 by omega]
          rw [pow_add]; ring
        rw [hpow]; nlinarith
      exact_mod_cast hnat
    have h2half : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ p * (2 : ℝ) ^ n := by
      have hK_le : (K : ℝ) ≤ (n : ℝ) / 2 := by
        have : 2 * K ≤ n := by omega
        have : (2 : ℝ) * K ≤ n := by exact_mod_cast this
        linarith
      have hinv : 1 / p < (2 : ℝ) ^ ((n : ℝ) / 2) := by
        have h1 : 1 / p < (K : ℝ) :=
          (div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hp).trans hK
        have h2 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
        have h3 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
        exact h1.trans (h2.trans_le h3)
      have hmul : 1 ≤ p * (2 : ℝ) ^ ((n : ℝ) / 2) := by
        have h1 := (div_lt_iff₀ hp).mp hinv
        linarith
      calc (2 : ℝ) ^ ((n : ℝ) / 2)
          = 1 * (2 : ℝ) ^ ((n : ℝ) / 2) := (one_mul _).symm
        _ ≤ (p * (2 : ℝ) ^ ((n : ℝ) / 2)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by gcongr
        _ = p * ((2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2)) := by ring
        _ = p * (2 : ℝ) ^ (n : ℝ) := by
            rw [← Real.rpow_add (by norm_num)]; ring_nf
        _ = p * (2 : ℝ) ^ n := by rw [Real.rpow_natCast]
    exact h2half.trans (mul_le_mul_of_nonneg_left hNge hp.le)
  have h2le : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (n : ℝ) ^ d := hpN_ge.trans hmain
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hlogn_pos hlog2_pos
  have hlog_step : (n : ℝ) / 2 ≤ (d : ℝ) * Real.logb 2 (n : ℝ) := by
    have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
    have h1 := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hnd_pos).mpr h2le
    rwa [Real.logb_pow] at h1
  rw [← mul_div_assoc, div_le_iff₀ hlogb_pos]
  linarith

/-! ### Classical lower bounds for the Sub-set Oracle -/

/-- **Deterministic classical lower bound for the sub-set oracle** (Eq. (21), `Cslib.DecisionTree`):
any deterministic binary decision tree solving HSP with `O_sub` has depth
`d ≥ ⌈log₂ N⌉`, `d ≥ n` for `n ≥ 3`, `d ≥ n + 1` for `n ≥ 4`, and `d ≥ n + c` for any `c`
and sufficiently large `n`. -/
theorem classical_subSet_decisionTree_lower_bound {n : ℕ} (hn : 3 ≤ n)
    (t : DecisionTree (BitString n) (Finset (BitString n)))
    (hsolve : ∀ S ∈ hspPairs n, t.eval (subSetOracle S) = S) :
    (hspPairs n).card ≤ 2 ^ t.depth ∧
      ⌈Real.logb 2 ((hspPairs n).card : ℝ)⌉₊ ≤ t.depth ∧
      n ≤ t.depth ∧
      (4 ≤ n → n + 1 ≤ t.depth) := by
  have htinj : Set.InjOn t.eval ((hspPairs n).image subSetOracle) := by
    intro x hx y hy hxy
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hy
    have hS : S₁ = S₂ := by rw [← hsolve S₁ hS₁, ← hsolve S₂ hS₂, hxy]
    rw [hS]
  have horacle_inj : Set.InjOn (subSetOracle (n := n)) (hspPairs n) := by
    intro S₁ hS₁ S₂ hS₂ heq
    rw [← hsolve S₁ hS₁, ← hsolve S₂ hS₂, heq]
  have hpow : (hspPairs n).card ≤ 2 ^ t.depth := by
    have hcard := DecisionTree.card_le_two_pow_depth_of_injOn t (F := t.eval)
      htinj (fun _ _ => rfl)
    rwa [Finset.card_image_of_injOn horacle_inj] at hcard
  have hNeq := card_hspPairs_eq_mul hn
  have hNpos : (0 : ℝ) < ((hspPairs n).card : ℝ) := by
    rw [hNeq]
    have hnat : 0 < n * (n - 1) * 2 ^ (n - 3) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
    exact_mod_cast hnat
  have hlog : Real.logb 2 ((hspPairs n).card : ℝ) ≤ (t.depth : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hNpos, Real.rpow_natCast]
    exact_mod_cast hpow
  have hceil : ⌈Real.logb 2 ((hspPairs n).card : ℝ)⌉₊ ≤ t.depth :=
    Nat.ceil_le.mpr hlog
  have hge_n : n ≤ t.depth := by
    by_contra hlt
    have hle : t.depth ≤ n - 1 := by omega
    have h1 : 2 ^ t.depth ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) hle
    have h2 : 2 ^ (n - 1) < (hspPairs n).card := by
      rw [hNeq]
      have hpow_eq : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
        conv_lhs => rw [show n - 1 = (n - 3) + 2 by omega]
        rw [pow_add]; ring
      have h6 : 6 ≤ n * (n - 1) := by
        have : 2 ≤ n - 1 := by omega
        nlinarith
      have hpos : 0 < 2 ^ (n - 3) := by positivity
      rw [hpow_eq]; nlinarith
    omega
  have hge_n1 : 4 ≤ n → n + 1 ≤ t.depth := by
    intro hn4
    by_contra hlt
    have hle : t.depth ≤ n := by omega
    have h1 : 2 ^ t.depth ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hle
    have h2 : 2 ^ n < (hspPairs n).card := by
      rw [hNeq]
      have hpow_eq : 2 ^ n = 8 * 2 ^ (n - 3) := by
        conv_lhs => rw [show n = (n - 3) + 3 by omega]
        rw [pow_add]; ring
      have h12 : 12 ≤ n * (n - 1) := by
        have : 3 ≤ n - 1 := by omega
        nlinarith
      have hpos : 0 < 2 ^ (n - 3) := by positivity
      rw [hpow_eq]; nlinarith
    omega
  exact ⟨hpow, hceil, hge_n, hge_n1⟩

/-- Same lower bound stated directly for `Cslib.OracleComp` over the Boolean sub-set oracle. -/
theorem classical_subSet_oracleComp_lower_bound {n d : ℕ} (hn : 3 ≤ n)
    (prog : OracleComp (fun _ : BitString n => Bool) (Finset (BitString n)))
    (hbound : prog.IsQueryBounded d)
    (hsolve : ∀ S ∈ hspPairs n, OracleComp.evalPure (subSetOracle S) prog = S) :
    (hspPairs n).card ≤ 2 ^ d ∧
      ⌈Real.logb 2 ((hspPairs n).card : ℝ)⌉₊ ≤ d ∧
      n ≤ d ∧
      (4 ≤ n → n + 1 ≤ d) := by
  have hpow : (hspPairs n).card ≤ 2 ^ d := by
    simpa [Fintype.card_bool] using
      card_le_pow_of_evalPure_eq hbound (hspPairs n) subSetOracle id (Set.injOn_id _) hsolve
  have hNeq := card_hspPairs_eq_mul hn
  have hNpos : (0 : ℝ) < ((hspPairs n).card : ℝ) := by
    rw [hNeq]
    have hnat : 0 < n * (n - 1) * 2 ^ (n - 3) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
    exact_mod_cast hnat
  have hlog : Real.logb 2 ((hspPairs n).card : ℝ) ≤ (d : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hNpos, Real.rpow_natCast]
    exact_mod_cast hpow
  have hceil : ⌈Real.logb 2 ((hspPairs n).card : ℝ)⌉₊ ≤ d :=
    Nat.ceil_le.mpr hlog
  have hge_n : n ≤ d := by
    by_contra hlt
    have hle : d ≤ n - 1 := by omega
    have h1 : 2 ^ d ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) hle
    have h2 : 2 ^ (n - 1) < (hspPairs n).card := by
      rw [hNeq]
      have hpow_eq : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
        conv_lhs => rw [show n - 1 = (n - 3) + 2 by omega]
        rw [pow_add]; ring
      have h6 : 6 ≤ n * (n - 1) := by
        have : 2 ≤ n - 1 := by omega
        nlinarith
      have hpos : 0 < 2 ^ (n - 3) := by positivity
      rw [hpow_eq]; nlinarith
    omega
  have hge_n1 : 4 ≤ n → n + 1 ≤ d := by
    intro hn4
    by_contra hlt
    have hle : d ≤ n := by omega
    have h1 : 2 ^ d ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hle
    have h2 : 2 ^ n < (hspPairs n).card := by
      rw [hNeq]
      have hpow_eq : 2 ^ n = 8 * 2 ^ (n - 3) := by
        conv_lhs => rw [show n = (n - 3) + 3 by omega]
        rw [pow_add]; ring
      have h12 : 12 ≤ n * (n - 1) := by
        have : 3 ≤ n - 1 := by omega
        nlinarith
      have hpos : 0 < 2 ^ (n - 3) := by positivity
      rw [hpow_eq]; nlinarith
    omega
  exact ⟨hpow, hceil, hge_n, hge_n1⟩

/-- **Randomized classical lower bound for the sub-set oracle (`Cslib.RandomizedDecisionTree`)**:
for any error bound `ε < 1` and any additive constant `c : ℕ`, for all sufficiently large `n`,
every `RandomizedDecisionTree` solving HSP on `O_sub` with error at most `ε` has depth
`≥ n + c` (in particular `n + Ω(1)`). -/
theorem randomized_subSet_lower_bound {ε : ℝ} (hε : ε < 1) (c : ℕ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n →
      ∀ (μ : RandomizedDecisionTree (BitString n) (Finset (BitString n)))
        (F : (BitString n → Bool) → Finset (BitString n)),
        (∀ S ∈ hspPairs n, F (subSetOracle S) = S) →
        (∀ S ∈ hspPairs n, μ.errorProb F (subSetOracle S) ≤ ε) →
        n + c ≤ μ.depth := by
  have hp : 0 < 1 - ε := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 : ℝ) ^ (c + 3) / (1 - ε))
  refine ⟨max 4 (K + 2), by omega, fun {n} hn μ F hF herr => ?_⟩
  -- Convert `μ.errorProb ≤ ε` into expected success count `≥ (1 - ε) * N`.
  have hsum_succ :
      (1 - ε) * ((hspPairs n).card : ℝ) ≤
        μ.weights.sum fun t w => w *
          (((hspPairs n).filter fun S => t.eval (subSetOracle S) = S).card : ℝ) := by
    have hsucc_each : ∀ S ∈ hspPairs n,
        1 - ε ≤ μ.weights.sum fun t w => w *
          if t.eval (subSetOracle S) = S then 1 else 0 := by
      intro S hS
      have he := herr S hS
      rw [RandomizedDecisionTree.errorProb_eq_sum, hF S hS] at he
      have hsum1 : μ.weights.sum (fun _ w => w) = 1 := μ.total
      have hadd : (μ.weights.sum fun t w => w * if t.eval (subSetOracle S) = S then 0 else 1) +
          (μ.weights.sum fun t w => w * if t.eval (subSetOracle S) = S then 1 else 0) = 1 := by
        rw [← Finsupp.sum_add]
        have heq : (μ.weights.sum fun t w =>
            w * (if t.eval (subSetOracle S) = S then 0 else 1) +
            w * (if t.eval (subSetOracle S) = S then 1 else 0)) =
            μ.weights.sum fun _ w => w := by
          refine Finsupp.sum_congr fun t _ => ?_
          split_ifs <;> ring
        rw [heq, hsum1]
      linarith
    calc (1 - ε) * ((hspPairs n).card : ℝ)
        = ∑ _S ∈ hspPairs n, (1 - ε) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ hspPairs n, μ.weights.sum fun t w => w *
            if t.eval (subSetOracle S) = S then 1 else 0 :=
          Finset.sum_le_sum hsucc_each
      _ = μ.weights.sum fun t w => ∑ S ∈ hspPairs n, w *
            if t.eval (subSetOracle S) = S then 1 else 0 := by
          simp only [Finsupp.sum]
          exact Finset.sum_comm
      _ = μ.weights.sum fun t w => w *
            (((hspPairs n).filter fun S => t.eval (subSetOracle S) = S).card : ℝ) := by
          refine Finsupp.sum_congr fun t _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have htree_le : ∀ t ∈ μ.weights.support,
      (((hspPairs n).filter fun S => t.eval (subSetOracle S) = S).card : ℝ) ≤
        (2 : ℝ) ^ μ.depth := by
    intro t ht
    set G := (hspPairs n).filter fun S => t.eval (subSetOracle S) = S
    have htinj : Set.InjOn t.eval (G.image subSetOracle) := by
      intro x hx y hy hxy
      obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hy
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [h1.symm.trans (hxy.trans h2)]
    have hinjO : Set.InjOn (subSetOracle (n := n)) G := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← h1, ← h2, heq]
    have hcard : G.card ≤ 2 ^ t.depth := by
      have hc := DecisionTree.card_le_two_pow_depth_of_injOn t (F := t.eval)
        htinj (fun _ _ => rfl)
      rwa [Finset.card_image_of_injOn hinjO] at hc
    have hdepth : t.depth ≤ μ.depth := RandomizedDecisionTree.depth_le_depth ht
    have hle : G.card ≤ 2 ^ μ.depth :=
      hcard.trans (Nat.pow_le_pow_right (by norm_num) hdepth)
    exact_mod_cast hle
  have h2pow : (1 - ε) * ((hspPairs n).card : ℝ) ≤ (2 : ℝ) ^ μ.depth := by
    calc (1 - ε) * ((hspPairs n).card : ℝ)
        ≤ μ.weights.sum fun t w => w * (2 : ℝ) ^ μ.depth := by
          refine hsum_succ.trans ?_
          simp only [Finsupp.sum]
          refine Finset.sum_le_sum fun t ht => ?_
          exact mul_le_mul_of_nonneg_left (htree_le t ht) (μ.weights_nonneg t)
      _ = (μ.weights.sum fun _ w => w) * (2 : ℝ) ^ μ.depth := by
          simp only [Finsupp.sum, ← Finset.sum_mul]
      _ = (2 : ℝ) ^ μ.depth := by rw [μ.total, one_mul]
  -- Show `(2 : ℝ) ^ (n + c) < (1 - ε) * N` for `n ≥ max 4 (K + 2)`.
  have hstrict : (2 : ℝ) ^ (n + c) < (1 - ε) * ((hspPairs n).card : ℝ) := by
    have hNeq := card_hspPairs_eq_mul (by omega : 3 ≤ n)
    have hKlt : (2 : ℝ) ^ (c + 3) / (1 - ε) < (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      have hnK : K < n := by omega
      have h1 : (K : ℝ) < (n : ℝ) := by exact_mod_cast hnK
      have h2 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n - 1)
      calc (2 : ℝ) ^ (c + 3) / (1 - ε)
          < (K : ℝ) := hK
        _ < (n : ℝ) := h1
        _ = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by gcongr
    have hmul : (2 : ℝ) ^ (c + 3) < (1 - ε) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
      have := (div_lt_iff₀ hp).mp hKlt
      linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 3) := by positivity
    have hpow_split : (2 : ℝ) ^ (n + c) = (2 : ℝ) ^ (c + 3) * (2 : ℝ) ^ (n - 3) := by
      rw [← pow_add, show c + 3 + (n - 3) = n + c by omega]
    rw [hpow_split, hNeq]
    push_cast
    nlinarith
  have hlt_pow : (2 : ℝ) ^ (n + c) < (2 : ℝ) ^ μ.depth := hstrict.trans_le h2pow
  by_contra hnot
  have hle : μ.depth ≤ n + c := by omega
  have hle_pow : (2 : ℝ) ^ μ.depth ≤ (2 : ℝ) ^ (n + c) :=
    pow_le_pow_right₀ (by norm_num) hle
  linarith

/-- **Theorem 3 (`th:lowerbounds`, `main.tex:202-207`)**:
Any deterministic classical algorithm for HSP (`n ≥ 3`) requires:
1. at least `⌈log_n N⌉ ≥ (2 / 3) · (n / log₂ n)` (`Ω(n / log₂ n)`) queries to `O_max`, and
2. at least `⌈log₂ N⌉ ≥ n` (`≥ n + 1` for `n ≥ 4`, i.e., `n + Ω(1)`) queries to `O_sub`. -/
theorem theorem3_classical_lower_bounds {n : ℕ} (hn : 3 ≤ n) :
    (∀ (d : ℕ) (prog : OracleComp (fun _ : BitString n => Fin n) (Finset (BitString n))),
      prog.IsQueryBounded d →
      (∀ S ∈ hspPairs n, OracleComp.evalPure (maxInnerProdOracleFin (by omega) S) prog = S) →
      ⌈Real.logb (n : ℝ) ((hspPairs n).card : ℝ)⌉₊ ≤ d ∧
        (2 / 3 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤ (d : ℝ)) ∧
    (∀ (t : DecisionTree (BitString n) (Finset (BitString n))),
      (∀ S ∈ hspPairs n, t.eval (subSetOracle S) = S) →
      ⌈Real.logb 2 ((hspPairs n).card : ℝ)⌉₊ ≤ t.depth ∧
        n ≤ t.depth ∧ (4 ≤ n → n + 1 ≤ t.depth)) := by
  refine ⟨fun d prog hb hs => ?_, fun t hs => ?_⟩
  · have ⟨_, h1, h2⟩ := classical_maxInnerProd_lower_bound hn prog hb hs
    exact ⟨h1, h2⟩
  · have ⟨_, h1, h2, h3⟩ := classical_subSet_decisionTree_lower_bound hn t hs
    exact ⟨h1, h2, h3⟩

end Papers.arxiv_2211_10667
