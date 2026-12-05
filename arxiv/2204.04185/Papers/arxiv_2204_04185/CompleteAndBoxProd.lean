module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2204_04185.GeneralBounds
public import Papers.arxiv_2204_04185.PathAndLadder

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Complete Graphs and Alon–Chung–Graham Cartesian Products (Sections 6.2 & 6.5)

Formalizes the complete graph and Cartesian product results of *Quantum Routing with Teleportation*
(`arXiv:2204.04185`):
- **Section 6.5 (`main.tex` L839)**: every permutation on `K_N` factors into two involutions, so
  `rt_swap(K_N) ≤ 2` and `adv(K_N) = 1` for all `N ≥ 2` and all ancilla counts `a`.
- **Section 6.2 (`main.tex` L756–759)**: Alon–Chung–Graham Cartesian product bound
  `rt_swap(G₁ □ G₂) ≤ 2 * rt_swap(G₁) + rt_swap(G₂)` proved via Hall's marriage theorem
  (`Finset.all_card_le_biUnion_card_iff_exists_injective`), together with a disproof of the
  literal equality written in Eq. (23) (`main.tex` L758) on `K₃ □ K₂`.

## Main definitions

* `Papers.arxiv_2204_04185.rowPerm`, `colPerm`: fiberwise permutations on `V₁ × V₂`.

## Main results

* `Papers.arxiv_2204_04185.exists_two_involutions`: two-involution factorization on finite types.
* `Papers.arxiv_2204_04185.worstSwapRoutingTime_top_le`, `teleAdvantage_top_eq_one`:
  `rt_swap(K_N) ≤ 2` and `adv(K_N) = 1`.
* `Papers.arxiv_2204_04185.bipartite_row_col_row_decomp`: Hall-based row–column–row factorization.
* `Papers.arxiv_2204_04185.worstSwapRoutingTime_boxProd_le`: Alon–Chung–Graham product bound.
* `Papers.arxiv_2204_04185.boxProd_equality_counterexample`: refutes literal `=` in Eq. (23).
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### 1. Complete Graph `K_N`: Two-Involution Factorization and `adv(K_N) = 1` -/

section CompleteGraph

universe u

/-- Every permutation of a finite type factors as the composition of two involutions fixing every
fixed point of `π`. -/
theorem exists_two_involutions {V : Type u} [Finite V] (π : Equiv.Perm V) :
    ∃ σ₁ σ₂ : Equiv.Perm V,
      Function.Involutive σ₁ ∧ Function.Involutive σ₂ ∧
      π = σ₁.trans σ₂ ∧
      (∀ v, π v = v → σ₁ v = v ∧ σ₂ v = v) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (k : ℕ) (π : Equiv.Perm V),
      (Finset.univ.filter fun v ↦ π v ≠ v).card ≤ k →
      ∃ σ₁ σ₂ : Equiv.Perm V,
        Function.Involutive σ₁ ∧ Function.Involutive σ₂ ∧
        π = σ₁.trans σ₂ ∧
        (∀ v, π v = v → σ₁ v = v ∧ σ₂ v = v) from
    h _ π le_rfl
  intro k
  induction k with
  | zero =>
    intro π hk
    have hfix : ∀ v : V, π v = v := by
      intro v
      by_contra hne
      have hpos : 0 < (Finset.univ.filter fun x ↦ π x ≠ x).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      omega
    refine ⟨1, 1, fun _ ↦ rfl, fun _ ↦ rfl, Equiv.ext fun v ↦ by simp [hfix v],
      fun _ _ ↦ ⟨rfl, rfl⟩⟩
  | succ k ih =>
    intro π hk
    by_cases hall : ∀ v : V, π v = v
    · refine ⟨1, 1, fun _ ↦ rfl, fun _ ↦ rfl, Equiv.ext fun v ↦ by simp [hall v],
        fun _ _ ↦ ⟨rfl, rfl⟩⟩
    · push Not at hall
      rcases hall with ⟨v₀, hv₀⟩
      have hex_per : ∃ r : ℕ, 1 ≤ r ∧ (π ^ r) v₀ = v₀ := by
        have hnotinj : ¬Function.Injective (fun r : ℕ ↦ (π ^ r) v₀) := by
          intro hinj
          have hfin : Finite ℕ := Finite.of_injective _ hinj
          exact Infinite.not_finite hfin
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨i, j, hij, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · refine ⟨j - i, by omega, ?_⟩
          have hpow : (π ^ i) ((π ^ (j - i)) v₀) = (π ^ i) v₀ := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
            exact hij.symm
          exact (π ^ i).injective hpow
        · refine ⟨i - j, by omega, ?_⟩
          have hpow : (π ^ j) ((π ^ (i - j)) v₀) = (π ^ j) v₀ := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
            exact hij
          exact (π ^ j).injective hpow
      let m := Nat.find hex_per
      have hm_spec : 1 ≤ m ∧ (π ^ m) v₀ = v₀ := Nat.find_spec hex_per
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m = 1 := by omega
        have h1 : π v₀ = v₀ := by simpa [hm1] using hm_spec.2
        exact hv₀ h1
      let c : Fin m → V := fun i ↦ (π ^ i.1) v₀
      have hc_inj : Function.Injective c := by
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hper : (π ^ (j.1 - i.1)) v₀ = v₀ := by
            have hpow : (π ^ i.1) ((π ^ (j.1 - i.1)) v₀) = (π ^ i.1) v₀ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
              exact hij.symm
            exact (π ^ i.1).injective hpow
          exact Nat.find_min hex_per (by omega : j.1 - i.1 < m) ⟨by omega, hper⟩
        · have hper : (π ^ (i.1 - j.1)) v₀ = v₀ := by
            have hpow : (π ^ j.1) ((π ^ (i.1 - j.1)) v₀) = (π ^ j.1) v₀ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
              exact hij
            exact (π ^ j.1).injective hpow
          exact Nat.find_min hex_per (by omega : i.1 - j.1 < m) ⟨by omega, hper⟩
      have hc_step : ∀ i : Fin m, π (c i) = c ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        intro i
        dsimp only [c]
        have h1 : π ((π ^ i.1) v₀) = (π ^ (i.1 + 1)) v₀ := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [h1]
        by_cases hlt : i.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq : i.1 + 1 = m := by omega
          rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, hm_spec.2]
      let S : Finset V := Finset.univ.image c
      have hS_inv : ∀ v, v ∈ S ↔ π v ∈ S := by
        intro v
        constructor
        · intro hv
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
          rw [hc_step i]
          exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        · intro hπv
          rcases Finset.mem_image.mp hπv with ⟨j, _, hj⟩
          let i : Fin m := ⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          have hstep : π (c i) = c j := by
            rw [hc_step i]
            congr 1; ext; dsimp only [i]
            by_cases hj0 : j.1 = 0
            · have hm1 : (j.1 + m - 1) % m = m - 1 := by
                rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [hm1, show m - 1 + 1 = m by omega, Nat.mod_self, hj0]
            · have hj1 : (j.1 + m - 1) % m = j.1 - 1 := by
                have hltj : j.1 - 1 < m := by omega
                rw [show j.1 + m - 1 = (j.1 - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt hltj]
              rw [hj1, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.isLt]
          have hveq : v = c i := π.injective (hj.symm.trans hstep.symm)
          rw [hveq]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      let idx (v : V) (hv : v ∈ S) : Fin m :=
        Classical.choose (Finset.mem_image.mp hv)
      have hidx_spec : ∀ v (hv : v ∈ S), c (idx v hv) = v := fun v hv ↦
        (Classical.choose_spec (Finset.mem_image.mp hv)).2
      have hidx_c : ∀ i : Fin m, ∀ hi : c i ∈ S, idx (c i) hi = i := fun i hi ↦
        hc_inj (hidx_spec (c i) hi)
      let f₁ (v : V) : V :=
        if hv : v ∈ S then c ⟨m - 1 - (idx v hv).1, by omega⟩ else v
      let f₂ (v : V) : V :=
        if hv : v ∈ S then c ⟨(m - (idx v hv).1) % m, Nat.mod_lt _ (by omega)⟩ else v
      have hf₁_inv : Function.Involutive f₁ := by
        intro v
        dsimp only [f₁]
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceDIte]
          have hmem : c ⟨m - 1 - (idx v hv).1, by omega⟩ ∈ S :=
            Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          simp only [hmem, ↓reduceDIte, hidx_c]
          have : (⟨m - 1 - (m - 1 - (idx v hv).1), by omega⟩ : Fin m) = idx v hv :=
            Fin.ext (by dsimp; omega)
          rw [this, hidx_spec v hv]
        · simp only [hv, ↓reduceDIte]
      have hf₂_inv : Function.Involutive f₂ := by
        intro v
        dsimp only [f₂]
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceDIte]
          have hmem : c ⟨(m - (idx v hv).1) % m, Nat.mod_lt _ (by omega)⟩ ∈ S :=
            Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          simp only [hmem, ↓reduceDIte, hidx_c]
          have heq : (⟨(m - (m - (idx v hv).1) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
              idx v hv := by
            ext; dsimp only
            by_cases h0 : (idx v hv).1 = 0
            · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
            · have hltm : m - (idx v hv).1 < m := by omega
              rw [Nat.mod_eq_of_lt hltm, show m - (m - (idx v hv).1) = (idx v hv).1 by omega,
                Nat.mod_eq_of_lt (idx v hv).isLt]
          rw [heq, hidx_spec v hv]
        · simp only [hv, ↓reduceDIte]
      let α₁ : Equiv.Perm V := hf₁_inv.toPerm f₁
      let α₂ : Equiv.Perm V := hf₂_inv.toPerm f₂
      have hα_prod : ∀ v ∈ S, (α₁.trans α₂) v = π v := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        change f₂ (f₁ (c i)) = π (c i)
        dsimp only [f₁, f₂]
        have hm1 : c ⟨m - 1 - i.1, by omega⟩ ∈ S :=
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        simp only [hv, ↓reduceDIte, hidx_c, hm1, hc_step i]
        congr 1; ext; dsimp
        have : m - (m - 1 - i.1) = i.1 + 1 := by omega
        rw [this]
      let π' : Equiv.Perm V :=
        { toFun := fun v ↦ if v ∈ S then v else π v
          invFun := fun v ↦ if v ∈ S then v else π.symm v
          left_inv := fun v ↦ by
            by_cases hv : v ∈ S
            · simp [hv]
            · have hπv : π v ∉ S := fun h ↦ hv ((hS_inv v).mpr h)
              simp [hv, hπv]
          right_inv := fun v ↦ by
            by_cases hv : v ∈ S
            · simp [hv]
            · have hπv : π.symm v ∉ S := fun h ↦
                hv (by simpa using (hS_inv (π.symm v)).mp h)
              simp [hv, hπv] }
      have hsupp_sub : (Finset.univ.filter fun v ↦ π' v ≠ v) ⊂
          (Finset.univ.filter fun v ↦ π v ≠ v) := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro v hv
          have hne := (Finset.mem_filter.mp hv).2
          by_cases hvS : v ∈ S
          · exfalso; exact hne (by simp [π', hvS])
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [π', hvS] using hne
        · intro heq
          have hv₀_in : v₀ ∈ Finset.univ.filter fun v ↦ π v ≠ v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩
          rw [← heq] at hv₀_in
          have hv₀S : v₀ ∈ S :=
            Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [c]⟩
          exact (Finset.mem_filter.mp hv₀_in).2 (by simp [π', hv₀S])
      have hcard_lt : (Finset.univ.filter fun v ↦ π' v ≠ v).card ≤ k := by
        have := Finset.card_lt_card hsupp_sub
        omega
      obtain ⟨τ₁, τ₂, hτ₁, hτ₂, hπ'_eq, hτ_fix⟩ := ih π' hcard_lt
      have hτ_on_S : ∀ v ∈ S, τ₁ v = v ∧ τ₂ v = v := fun v hv ↦
        hτ_fix v (by simp [π', hv])
      have hα_off_S : ∀ v, v ∉ S → α₁ v = v ∧ α₂ v = v := fun v hv ↦
        ⟨by change f₁ v = v; simp [f₁, hv], by change f₂ v = v; simp [f₂, hv]⟩
      have hα₁_S : ∀ v, α₁ v ∈ S ↔ v ∈ S := by
        intro v
        by_cases hv : v ∈ S
        · simp only [hv, iff_true]
          change f₁ v ∈ S; simp only [f₁, hv, ↓reduceDIte]
          exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        · simp [(hα_off_S v hv).1, hv]
      have hα₂_S : ∀ v, α₂ v ∈ S ↔ v ∈ S := by
        intro v
        by_cases hv : v ∈ S
        · simp only [hv, iff_true]
          change f₂ v ∈ S; simp only [f₂, hv, ↓reduceDIte]
          exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        · simp [(hα_off_S v hv).2, hv]
      have hτ₁_S : ∀ v, τ₁ v ∈ S ↔ v ∈ S := by
        intro v
        by_cases hv : v ∈ S
        · simp [(hτ_on_S v hv).1, hv]
        · constructor
          · intro h; exfalso
            have := (hτ_on_S (τ₁ v) h).1
            rw [hτ₁ v] at this
            exact hv (this ▸ h)
          · intro h; exact (hv h).elim
      have hτ₂_S : ∀ v, τ₂ v ∈ S ↔ v ∈ S := by
        intro v
        by_cases hv : v ∈ S
        · simp [(hτ_on_S v hv).2, hv]
        · constructor
          · intro h; exfalso
            have := (hτ_on_S (τ₂ v) h).2
            rw [hτ₂ v] at this
            exact hv (this ▸ h)
          · intro h; exact (hv h).elim
      refine ⟨α₁.trans τ₁, α₂.trans τ₂, ?_, ?_, ?_, ?_⟩
      · intro v
        rw [Equiv.trans_apply, Equiv.trans_apply]
        by_cases hv : v ∈ S
        · have h1 : α₁ v ∈ S := (hα₁_S v).mpr hv
          rw [(hτ_on_S (α₁ v) h1).1]
          have hinv : α₁ (α₁ v) = v := hf₁_inv v
          rw [hinv, (hτ_on_S v hv).1]
        · have h1 : τ₁ v ∉ S := fun h ↦ hv ((hτ₁_S v).mp h)
          rw [(hα_off_S v hv).1, (hα_off_S (τ₁ v) h1).1, hτ₁ v]
      · intro v
        rw [Equiv.trans_apply, Equiv.trans_apply]
        by_cases hv : v ∈ S
        · have h1 : α₂ v ∈ S := (hα₂_S v).mpr hv
          rw [(hτ_on_S (α₂ v) h1).2]
          have hinv : α₂ (α₂ v) = v := hf₂_inv v
          rw [hinv, (hτ_on_S v hv).2]
        · have h1 : τ₂ v ∉ S := fun h ↦ hv ((hτ₂_S v).mp h)
          rw [(hα_off_S v hv).2, (hα_off_S (τ₂ v) h1).2, hτ₂ v]
      · refine Equiv.ext fun v ↦ ?_
        rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply]
        by_cases hv : v ∈ S
        · have h1 : α₁ v ∈ S := (hα₁_S v).mpr hv
          have h2 : α₂ (α₁ v) ∈ S := (hα₂_S (α₁ v)).mpr h1
          rw [(hτ_on_S (α₁ v) h1).1, (hτ_on_S (α₂ (α₁ v)) h2).2]
          exact (hα_prod v hv).symm
        · have h1 : τ₁ v ∉ S := fun h ↦ hv ((hτ₁_S v).mp h)
          rw [(hα_off_S v hv).1, (hα_off_S (τ₁ v) h1).2]
          have hπ'v : π' v = π v := by simp [π', hv]
          rw [← hπ'v, hπ'_eq, Equiv.trans_apply]
      · intro v hfix
        have hv_notS : v ∉ S := by
          intro hvS
          rcases Finset.mem_image.mp hvS with ⟨i, _, rfl⟩
          rw [hc_step i] at hfix
          have heq := hc_inj hfix
          have hval := congrArg Fin.val heq
          dsimp at hval
          by_cases hlt : i.1 + 1 < m
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · have : i.1 + 1 = m := by omega
            rw [this, Nat.mod_self] at hval; omega
        have hπ'v : π' v = v := by simp [π', hv_notS, hfix]
        have hτv := hτ_fix v hπ'v
        exact ⟨by rw [Equiv.trans_apply, (hα_off_S v hv_notS).1, hτv.1],
          by rw [Equiv.trans_apply, (hα_off_S v hv_notS).2, hτv.2]⟩

/-- **Section 6.5 (`main.tex` L839)**: every permutation on the complete graph `K_N` can be
swap-routed in depth `≤ 2` (even with `a = 0` ancillas). -/
theorem swapRoutingTime_top_le {V : Type u} [Finite V] (a : ℕ) (π : Equiv.Perm V) :
    swapRoutingTime (⊤ : SimpleGraph V) a π ≤ 2 := by
  obtain ⟨σ₁, σ₂, h₁, h₂, hπ, _⟩ := exists_two_involutions π
  let L₁ : SwapLayer (⊤ : SimpleGraph V) :=
    { perm := σ₁, involutive := h₁, adj_of_ne := fun _ hne ↦ Ne.symm hne }
  let L₂ : SwapLayer (⊤ : SimpleGraph V) :=
    { perm := σ₂, involutive := h₂, adj_of_ne := fun _ hne ↦ Ne.symm hne }
  let P := (SwapProtocol.ofLayer L₁ a).append (SwapProtocol.ofLayer L₂ a)
  have himp : P.Implements π := by
    rw [hπ]
    exact (SwapProtocol.implements_ofLayer L₁).append (SwapProtocol.implements_ofLayer L₂)
  exact (swapRoutingTime_le_of_implements P himp).trans (by simp [P])

theorem worstSwapRoutingTime_top_le {V : Type u} [Fintype V] [DecidableEq V] (a : ℕ) :
    worstSwapRoutingTime (⊤ : SimpleGraph V) a ≤ 2 :=
  worstSwapRoutingTime_le fun π ↦ swapRoutingTime_top_le a π

/-- On `K₂` (`|V| = 2`), the worst-case swap routing time equals `1`. -/
theorem worstSwapRoutingTime_top_eq_one_of_card_two {V : Type u} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 2) (a : ℕ) :
    worstSwapRoutingTime (⊤ : SimpleGraph V) a = 1 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  apply le_antisymm
  · refine worstSwapRoutingTime_le fun π ↦ ?_
    have hinv : Function.Involutive π := by
      intro x
      have hall : ∀ y : V, y = u ∨ y = v := by
        intro y
        have hpair : ({u, v} : Finset V) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_pair huv, hcard])
        have hy : y ∈ ({u, v} : Finset V) := by rw [hpair]; exact Finset.mem_univ y
        simpa using hy
      rcases hall x with hx | hx <;> rcases hall (π u) with hu | hu <;>
        rcases hall (π v) with hv | hv
      · exact (huv (π.injective (hu.trans hv.symm))).elim
      · rw [hx, hu, hu]
      · rw [hx, hu, hv]
      · exact (huv (π.injective (hu.trans hv.symm))).elim
      · exact (huv (π.injective (hu.trans hv.symm))).elim
      · rw [hx, hv, hv]
      · rw [hx, hv, hu]
      · exact (huv (π.injective (hu.trans hv.symm))).elim
    let L : SwapLayer (⊤ : SimpleGraph V) :=
      { perm := π, involutive := hinv, adj_of_ne := fun _ hne ↦ Ne.symm hne }
    exact (swapRoutingTime_le_of_implements (SwapProtocol.ofLayer L a)
      (SwapProtocol.implements_ofLayer L)).trans (by simp)
  · have h1 := dist_le_swapRoutingTime hconn a (Equiv.swap u v) u
    rw [Equiv.swap_apply_left, SimpleGraph.dist_eq_one_iff_adj.mpr huv] at h1
    exact h1.trans (swapRoutingTime_le_worst a _)

/-- **Section 6.5 (`main.tex` L839)**: on every complete graph `K_N` (`N ≥ 2`), the worst-case
teleportation advantage is exactly `1` (for all ancilla counts `a`). -/
theorem teleAdvantage_top_eq_one {V : Type u} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (a : ℕ) :
    teleAdvantage (⊤ : SimpleGraph V) a = 1 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  rw [teleAdvantage_eq]
  rcases hcard.eq_or_lt with h2 | h3
  · have hswap : worstSwapRoutingTime (⊤ : SimpleGraph V) a = 1 :=
      worstSwapRoutingTime_top_eq_one_of_card_two h2.symm a
    have htele_le : worstTeleRoutingTime (⊤ : SimpleGraph V) a ≤ 1 :=
      (worstTeleRoutingTime_le_worstSwapRoutingTime hconn a).trans hswap.le
    have htele_ge : 1 ≤ worstTeleRoutingTime (⊤ : SimpleGraph V) a := by
      have hcut := two_div_vertexExpansion_sub_one_le_worstLOCCRoutingTime hconn hcard a
      have hc1 : vertexExpansion (⊤ : SimpleGraph V) ≤ 1 := vertexExpansion_le_one _ hcard
      have hcpos : 0 < vertexExpansion (⊤ : SimpleGraph V) := vertexExpansion_pos hconn hcard
      have h1 : (1 : ℝ) ≤ 2 / vertexExpansion (⊤ : SimpleGraph V) - 1 := by
        have : (2 : ℝ) ≤ 2 / vertexExpansion (⊤ : SimpleGraph V) := by
          rw [le_div_iff₀ hcpos]; linarith
        linarith
      have hlo : 1 ≤ worstLOCCRoutingTime (⊤ : SimpleGraph V) a := by
        have : (1 : ℝ) ≤ (worstLOCCRoutingTime (⊤ : SimpleGraph V) a : ℝ) := h1.trans hcut
        exact_mod_cast this
      exact hlo.trans (worstLOCCRoutingTime_le_worstTeleRoutingTime hconn a)
    have htele : worstTeleRoutingTime (⊤ : SimpleGraph V) a = 1 := le_antisymm htele_le htele_ge
    rw [hswap, htele]; norm_num
  · have hswap_le : worstSwapRoutingTime (⊤ : SimpleGraph V) a ≤ 2 :=
      worstSwapRoutingTime_top_le a
    have hlo_ge : 2 ≤ worstLOCCRoutingTime (⊤ : SimpleGraph V) a :=
      two_le_worstLOCCRoutingTime_of_three_le_card hconn (by omega) a
    have htele_ge : 2 ≤ worstTeleRoutingTime (⊤ : SimpleGraph V) a :=
      hlo_ge.trans (worstLOCCRoutingTime_le_worstTeleRoutingTime hconn a)
    have htele_le : worstTeleRoutingTime (⊤ : SimpleGraph V) a ≤ 2 :=
      (worstTeleRoutingTime_le_worstSwapRoutingTime hconn a).trans hswap_le
    have hswap : worstSwapRoutingTime (⊤ : SimpleGraph V) a = 2 :=
      le_antisymm hswap_le (htele_ge.trans (worstTeleRoutingTime_le_worstSwapRoutingTime hconn a))
    have htele : worstTeleRoutingTime (⊤ : SimpleGraph V) a = 2 := le_antisymm htele_le htele_ge
    rw [hswap, htele]; norm_num

end CompleteGraph

/-! ### 2. Alon–Chung–Graham Box Product Theorem via Hall's Marriage Theorem (Section 6.2) -/

section BoxProduct

universe u v

/-- Apply a family of first-coordinate permutations `R : V₂ → Perm V₁` in parallel on fibers
`V₁ × {y}`. -/
def rowPerm {V₁ : Type u} {V₂ : Type v} (R : V₂ → Equiv.Perm V₁) : Equiv.Perm (V₁ × V₂) where
  toFun p := (R p.2 p.1, p.2)
  invFun p := ((R p.2).symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Apply a family of second-coordinate permutations `C : V₁ → Perm V₂` in parallel on fibers
`{x} × V₂`. -/
def colPerm {V₁ : Type u} {V₂ : Type v} (C : V₁ → Equiv.Perm V₂) : Equiv.Perm (V₁ × V₂) where
  toFun p := (p.1, C p.1 p.2)
  invFun p := (p.1, (C p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem rowPerm_apply {V₁ : Type u} {V₂ : Type v} (R : V₂ → Equiv.Perm V₁) (p : V₁ × V₂) :
    rowPerm R p = (R p.2 p.1, p.2) := by
  rfl

theorem colPerm_apply {V₁ : Type u} {V₂ : Type v} (C : V₁ → Equiv.Perm V₂) (p : V₁ × V₂) :
    colPerm C p = (p.1, C p.1 p.2) := by
  rfl

/-- Hall 1-factorization of a `k`-regular bipartite incidence family on finite `E`: produces a
coloring `col : α → ℕ` using colors `0, ..., k - 1` hitting each fiber of `f` and `g` bijectively.
-/
private theorem regular_bipartite_coloring {α β : Type*} [Finite α] [Finite β] [DecidableEq β] :
    ∀ (k : ℕ) (E : Finset α) (f g : α → β),
      (∀ y : β, (E.filter fun e ↦ f e = y).card = k) →
      (∀ z : β, (E.filter fun e ↦ g e = z).card = k) →
      ∃ col : α → ℕ,
        (∀ y : β, ∀ c < k, ∃! e, e ∈ E ∧ f e = y ∧ col e = c) ∧
        (∀ z : β, ∀ c < k, ∃! e, e ∈ E ∧ g e = z ∧ col e = c)
  | 0, _, _, _, _, _ =>
    ⟨fun _ ↦ 0, fun _ _ hc ↦ (Nat.not_lt_zero _ hc).elim,
      fun _ _ hc ↦ (Nat.not_lt_zero _ hc).elim⟩
  | k + 1, E, f, g, hf, hg => by
    classical
    let _ : Fintype β := Fintype.ofFinite β
    let t : β → Finset β := fun y ↦ (E.filter fun e ↦ f e = y).image g
    have hhall : ∀ s : Finset β, s.card ≤ (s.biUnion t).card := by
      intro s
      let U : Finset α := E.filter fun e ↦ f e ∈ s
      have hU_card : U.card = s.card * (k + 1) := by
        have hpart : U = s.biUnion (fun y ↦ E.filter fun e ↦ f e = y) := by
          ext e; simp [U, and_comm]
        rw [hpart, Finset.card_biUnion]
        · simp [hf]
        · intro y₁ _ y₂ _ hne
          change Disjoint (E.filter fun e ↦ f e = y₁) (E.filter fun e ↦ f e = y₂)
          rw [Finset.disjoint_left]
          intro e he₁ he₂
          exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
      let W : Finset α := E.filter fun e ↦ g e ∈ s.biUnion t
      have hU_sub_W : U ⊆ W := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hfs⟩
        refine Finset.mem_filter.mpr ⟨heE, Finset.mem_biUnion.mpr ⟨f e, hfs, ?_⟩⟩
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, rfl⟩, rfl⟩
      have hW_card : W.card = (s.biUnion t).card * (k + 1) := by
        have hpart : W = (s.biUnion t).biUnion (fun z ↦ E.filter fun e ↦ g e = z) := by
          ext e; simp [W, and_comm]
        rw [hpart, Finset.card_biUnion]
        · simp [hg]
        · intro z₁ _ z₂ _ hne
          change Disjoint (E.filter fun e ↦ g e = z₁) (E.filter fun e ↦ g e = z₂)
          rw [Finset.disjoint_left]
          intro e he₁ he₂
          exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
      have hle := Finset.card_le_card hU_sub_W
      rw [hU_card, hW_card] at hle
      exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos k)
    obtain ⟨h, hh_inj, hh_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
    have hh_bij : Function.Bijective h :=
      (Fintype.bijective_iff_injective_and_card h).mpr ⟨hh_inj, rfl⟩
    have hex_pick : ∀ y : β, ∃ e ∈ E, f e = y ∧ g e = h y := fun y ↦ by
      rcases Finset.mem_image.mp (hh_mem y) with ⟨e, he, hge⟩
      rcases Finset.mem_filter.mp he with ⟨heE, hfe⟩
      exact ⟨e, heE, hfe, hge⟩
    let pick (y : β) : α := Classical.choose (hex_pick y)
    have hpick : ∀ y : β, pick y ∈ E ∧ f (pick y) = y ∧ g (pick y) = h y := fun y ↦
      Classical.choose_spec (hex_pick y)
    let M : Finset α := Finset.univ.image pick
    have hE'_f : ∀ y : β, ((E \ M).filter fun e ↦ f e = y).card = k := by
      intro y
      have hmem : pick y ∈ E.filter (fun e ↦ f e = y) :=
        Finset.mem_filter.mpr ⟨(hpick y).1, (hpick y).2.1⟩
      have heq : (E \ M).filter (fun e ↦ f e = y) =
          (E.filter (fun e ↦ f e = y)).erase (pick y) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, M, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨heE, hnotM⟩, hfe⟩
          exact ⟨fun heq ↦ hnotM ⟨y, heq.symm⟩, heE, hfe⟩
        · rintro ⟨hne, heE, hfe⟩
          refine ⟨⟨heE, ?_⟩, hfe⟩
          rintro ⟨y', rfl⟩
          have hy' : y' = y := by rw [← (hpick y').2.1, hfe]
          exact hne (by rw [hy'])
      rw [heq, Finset.card_erase_of_mem hmem, hf y]; omega
    have hE'_g : ∀ z : β, ((E \ M).filter fun e ↦ g e = z).card = k := by
      intro z
      obtain ⟨y, hy⟩ := hh_bij.2 z
      have hmem : pick y ∈ E.filter (fun e ↦ g e = z) :=
        Finset.mem_filter.mpr ⟨(hpick y).1, (hpick y).2.2.trans hy⟩
      have heq : (E \ M).filter (fun e ↦ g e = z) =
          (E.filter (fun e ↦ g e = z)).erase (pick y) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, M, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨heE, hnotM⟩, hge⟩
          exact ⟨fun heq ↦ hnotM ⟨y, heq.symm⟩, heE, hge⟩
        · rintro ⟨hne, heE, hge⟩
          refine ⟨⟨heE, ?_⟩, hge⟩
          rintro ⟨y', rfl⟩
          have hy' : y' = y := hh_inj ((hpick y').2.2.symm.trans (hge.trans hy.symm))
          exact hne (by rw [hy'])
      rw [heq, Finset.card_erase_of_mem hmem, hg z]; omega
    obtain ⟨col', hcol'_f, hcol'_g⟩ := regular_bipartite_coloring k (E \ M) f g hE'_f hE'_g
    have hcol'_lt : ∀ e ∈ E \ M, col' e < k := by
      intro e he
      let F := (E \ M).filter fun x ↦ f x = f e
      have hF_card : F.card = k := hE'_f (f e)
      let witness (c : ℕ) : α :=
        if hc : c < k then Classical.choose (hcol'_f (f e) c hc) else e
      have hsub : (Finset.range k).image witness ⊆ F := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
        have hlt := Finset.mem_range.mp hc
        have hspec := (Classical.choose_spec (hcol'_f (f e) c hlt)).1
        simp only [witness, hlt, ↓reduceDIte]
        exact Finset.mem_filter.mpr ⟨hspec.1, hspec.2.1⟩
      have hinj : Set.InjOn witness (Finset.range k : Set ℕ) := by
        intro c₁ hc₁ c₂ hc₂ heq
        have h1 := Finset.mem_range.mp hc₁
        have h2 := Finset.mem_range.mp hc₂
        simp only [witness, h1, h2, ↓reduceDIte] at heq
        have hs1 := (Classical.choose_spec (hcol'_f (f e) c₁ h1)).1.2.2
        have hs2 := (Classical.choose_spec (hcol'_f (f e) c₂ h2)).1.2.2
        rw [← hs1, ← hs2, heq]
      have heq_F : (Finset.range k).image witness = F :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range, hF_card])
      have heF : e ∈ (Finset.range k).image witness := by
        rw [heq_F]; exact Finset.mem_filter.mpr ⟨he, rfl⟩
      rcases Finset.mem_image.mp heF with ⟨c, hc, hce⟩
      have hlt := Finset.mem_range.mp hc
      simp only [witness, hlt, ↓reduceDIte] at hce
      have hspec := (Classical.choose_spec (hcol'_f (f e) c hlt)).1.2.2
      rw [← hce, hspec]
      exact hlt
    let col (e : α) : ℕ := if e ∈ M then k else col' e
    refine ⟨col, ?_, ?_⟩
    · intro y c hc
      by_cases hck : c = k
      · subst hck
        refine ⟨pick y, ⟨(hpick y).1, (hpick y).2.1, ?_⟩, ?_⟩
        · have hm : pick y ∈ M := Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
          simp [col, hm]
        · rintro e ⟨heE, hfe, hcol⟩
          by_cases heM : e ∈ M
          · rcases Finset.mem_image.mp heM with ⟨y', _, rfl⟩
            have hy' : y' = y := by rw [← (hpick y').2.1, hfe]
            rw [hy']
          · simp only [col, heM, ↓reduceIte] at hcol
            have hlt := hcol'_lt e (Finset.mem_sdiff.mpr ⟨heE, heM⟩)
            omega
      · obtain ⟨e, ⟨heS, hfe, hce⟩, huniq⟩ := hcol'_f y c (by omega)
        rcases Finset.mem_sdiff.mp heS with ⟨heE, henotM⟩
        refine ⟨e, ⟨heE, hfe, by simp [col, henotM, hce]⟩, ?_⟩
        rintro e' ⟨he'E, hfe', hcole'⟩
        by_cases he'M : e' ∈ M
        · simp only [col, he'M, ↓reduceIte] at hcole'; omega
        · simp only [col, he'M, ↓reduceIte] at hcole'
          exact huniq e' ⟨Finset.mem_sdiff.mpr ⟨he'E, he'M⟩, hfe', hcole'⟩
    · intro z c hc
      by_cases hck : c = k
      · subst hck
        obtain ⟨y, hy⟩ := hh_bij.2 z
        refine ⟨pick y, ⟨(hpick y).1, (hpick y).2.2.trans hy, ?_⟩, ?_⟩
        · have hm : pick y ∈ M := Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
          simp [col, hm]
        · rintro e ⟨heE, hge, hcol⟩
          by_cases heM : e ∈ M
          · rcases Finset.mem_image.mp heM with ⟨y', _, rfl⟩
            have hy' : y' = y := hh_inj ((hpick y').2.2.symm.trans (hge.trans hy.symm))
            rw [hy']
          · simp only [col, heM, ↓reduceIte] at hcol
            have hlt := hcol'_lt e (Finset.mem_sdiff.mpr ⟨heE, heM⟩)
            omega
      · obtain ⟨e, ⟨heS, hge, hce⟩, huniq⟩ := hcol'_g z c (by omega)
        rcases Finset.mem_sdiff.mp heS with ⟨heE, henotM⟩
        refine ⟨e, ⟨heE, hge, by simp [col, henotM, hce]⟩, ?_⟩
        rintro e' ⟨he'E, hge', hcole'⟩
        by_cases he'M : e' ∈ M
        · simp only [col, he'M, ↓reduceIte] at hcole'; omega
        · simp only [col, he'M, ↓reduceIte] at hcole'
          exact huniq e' ⟨Finset.mem_sdiff.mpr ⟨he'E, he'M⟩, hge', hcole'⟩

/-- **Alon–Chung–Graham Row–Column–Row Decomposition**: every permutation `π` of `V₁ × V₂`
factors as `rowPerm R₁`, followed by `colPerm C`, followed by `rowPerm R₂`. -/
theorem bipartite_row_col_row_decomp {V₁ : Type u} {V₂ : Type v} [Finite V₁] [Finite V₂]
    (π : Equiv.Perm (V₁ × V₂)) :
    ∃ (R₁ R₂ : V₂ → Equiv.Perm V₁) (C : V₁ → Equiv.Perm V₂),
      π = (rowPerm R₁).trans ((colPerm C).trans (rowPerm R₂)) := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  let k := Fintype.card V₁
  let eV₁ : V₁ ≃ Fin k := Fintype.equivFin V₁
  let f : V₁ × V₂ → V₂ := fun p ↦ p.2
  let g : V₁ × V₂ → V₂ := fun p ↦ (π p).2
  have hf : ∀ y : V₂, (Finset.univ.filter fun p : V₁ × V₂ ↦ f p = y).card = k := by
    intro y
    have hbij : (Finset.univ.filter fun p : V₁ × V₂ ↦ p.2 = y) =
        Finset.univ.image (fun x : V₁ ↦ (x, y)) := by
      ext ⟨x, y'⟩; simp [eq_comm]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
    simp [k]
  have hg : ∀ z : V₂, (Finset.univ.filter fun p : V₁ × V₂ ↦ g p = z).card = k := by
    intro z
    have hbij : (Finset.univ.filter fun p : V₁ × V₂ ↦ (π p).2 = z) =
        Finset.univ.image (fun x : V₁ ↦ π.symm (x, z)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hp; exact ⟨(π p).1, by rw [← hp]; simp⟩
      · rintro ⟨x, rfl⟩; simp
    rw [hbij, Finset.card_image_of_injective _
      (fun x₁ x₂ h ↦ congrArg Prod.fst (π.symm.injective h))]
    simp [k]
  obtain ⟨col, hcol_f, hcol_g⟩ := regular_bipartite_coloring k Finset.univ f g hf hg
  have hcol_lt : ∀ p : V₁ × V₂, col p < k := by
    intro p
    let F := (Finset.univ : Finset (V₁ × V₂)).filter fun q ↦ q.2 = p.2
    have hF_card : F.card = k := hf p.2
    let witness (c : ℕ) : V₁ × V₂ :=
      if hc : c < k then Classical.choose (hcol_f p.2 c hc) else p
    have hsub : (Finset.range k).image witness ⊆ F := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨c, hc, rfl⟩
      have hlt := Finset.mem_range.mp hc
      have hspec := (Classical.choose_spec (hcol_f p.2 c hlt)).1
      simp only [witness, hlt, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.1⟩
    have hinj : Set.InjOn witness (Finset.range k : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 := Finset.mem_range.mp hc₁
      have h2 := Finset.mem_range.mp hc₂
      simp only [witness, h1, h2, ↓reduceDIte] at heq
      have hs1 := (Classical.choose_spec (hcol_f p.2 c₁ h1)).1.2.2
      have hs2 := (Classical.choose_spec (hcol_f p.2 c₂ h2)).1.2.2
      rw [← hs1, ← hs2, heq]
    have heq_F : (Finset.range k).image witness = F :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range, hF_card])
    have hpF : p ∈ (Finset.range k).image witness := by
      rw [heq_F]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.mp hpF with ⟨c, hc, hcp⟩
    have hlt := Finset.mem_range.mp hc
    simp only [witness, hlt, ↓reduceDIte] at hcp
    have hspec := (Classical.choose_spec (hcol_f p.2 c hlt)).1.2.2
    rw [← hcp, hspec]
    exact hlt
  let cV₁ (p : V₁ × V₂) : V₁ := eV₁.symm ⟨col p, hcol_lt p⟩
  have hR₁_bij : ∀ y : V₂, Function.Bijective (fun x : V₁ ↦ cV₁ (x, y)) := by
    intro y
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun x' ↦ ?_, rfl⟩
    obtain ⟨⟨x, y'⟩, ⟨_, hy', hcx⟩, _⟩ := hcol_f y (eV₁ x').1 (eV₁ x').isLt
    dsimp only [f] at hy'; subst y'
    refine ⟨x, ?_⟩
    dsimp only [cV₁]
    have hfin : (⟨col (x, y), hcol_lt (x, y)⟩ : Fin k) = eV₁ x' := Fin.ext hcx
    rw [hfin, Equiv.symm_apply_apply]
  let R₁ (y : V₂) : Equiv.Perm V₁ := Equiv.ofBijective (fun x ↦ cV₁ (x, y)) (hR₁_bij y)
  have hC_bij : ∀ x' : V₁, Function.Bijective (fun y : V₂ ↦ (π ((R₁ y).symm x', y)).2) := by
    intro x'
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun z ↦ ?_, rfl⟩
    obtain ⟨⟨x, y⟩, ⟨_, hgz, hcx⟩, _⟩ := hcol_g z (eV₁ x').1 (eV₁ x').isLt
    have hR : R₁ y x = x' := by
      change cV₁ (x, y) = x'
      dsimp only [cV₁]
      have hfin : (⟨col (x, y), hcol_lt (x, y)⟩ : Fin k) = eV₁ x' := Fin.ext hcx
      rw [hfin, Equiv.symm_apply_apply]
    have hinv : (R₁ y).symm x' = x := by rw [← hR, Equiv.symm_apply_apply]
    refine ⟨y, ?_⟩
    dsimp only
    rw [hinv]
    exact hgz
  let C (x' : V₁) : Equiv.Perm V₂ :=
    Equiv.ofBijective (fun y ↦ (π ((R₁ y).symm x', y)).2) (hC_bij x')
  have hC_apply : ∀ (x' : V₁) (y : V₂), C x' y = (π ((R₁ y).symm x', y)).2 := fun _ _ ↦ rfl
  have hR₂_bij : ∀ z : V₂, Function.Bijective (fun x' : V₁ ↦
      (π ((R₁ ((C x').symm z)).symm x', (C x').symm z)).1) := by
    intro z
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x₁ x₂ heq ↦ ?_, rfl⟩
    set y₁ := (C x₁).symm z
    set y₂ := (C x₂).symm z
    have h2_1 : (π ((R₁ y₁).symm x₁, y₁)).2 = z := by
      rw [← hC_apply x₁ y₁]
      exact Equiv.apply_symm_apply (C x₁) z
    have h2_2 : (π ((R₁ y₂).symm x₂, y₂)).2 = z := by
      rw [← hC_apply x₂ y₂]
      exact Equiv.apply_symm_apply (C x₂) z
    have hp_eq : π ((R₁ y₁).symm x₁, y₁) = π ((R₁ y₂).symm x₂, y₂) :=
      Prod.ext heq (h2_1.trans h2_2.symm)
    have harg := π.injective hp_eq
    have hy : y₁ = y₂ := congrArg Prod.snd harg
    have hx : (R₁ y₁).symm x₁ = (R₁ y₂).symm x₂ := congrArg Prod.fst harg
    rw [hy] at hx
    exact (R₁ y₂).symm.injective hx
  let R₂ (z : V₂) : Equiv.Perm V₁ :=
    Equiv.ofBijective (fun x' ↦ (π ((R₁ ((C x').symm z)).symm x', (C x').symm z)).1) (hR₂_bij z)
  refine ⟨R₁, R₂, C, Equiv.ext fun ⟨x, y⟩ ↦ ?_⟩
  simp only [Equiv.trans_apply, rowPerm, colPerm, Equiv.coe_fn_mk]
  set x' := R₁ y x
  have hinv_x : (R₁ y).symm x' = x := Equiv.symm_apply_apply (R₁ y) x
  have hCy : C x' y = (π (x, y)).2 := by
    rw [hC_apply, hinv_x]
  have hinv_y : (C x').symm (C x' y) = y := Equiv.symm_apply_apply (C x') y
  refine Prod.ext ?_ hCy.symm
  change (π (x, y)).1 = (π ((R₁ ((C x').symm (C x' y))).symm x', (C x').symm (C x' y))).1
  rw [hinv_y, hinv_x]

/-- Running row permutations `rowPerm R` in parallel across all `V₂` fibers of `G₁ □ G₂` takes
depth at most `worstSwapRoutingTime G₁ a`. -/
theorem swapRoutingTime_boxProd_rowPerm_le {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (a : ℕ) (R : V₂ → Equiv.Perm V₁) :
    swapRoutingTime (G₁ □ G₂) a (rowPerm R) ≤ worstSwapRoutingTime G₁ a := by
  classical
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  let S (y : V₂) : Set (V₁ × V₂) := {p | p.2 = y}
  have hdisj : ∀ y₁ ∈ (Finset.univ : Finset V₂), ∀ y₂ ∈ (Finset.univ : Finset V₂),
      y₁ ≠ y₂ → Disjoint (S y₁) (S y₂) := by
    intro y₁ _ y₂ _ hne
    rw [Set.disjoint_left]
    intro p h1 h2
    exact hne (h1.symm.trans h2)
  let eRow (y : V₂) : G₁ ≃g (G₁ □ G₂).induce (S y) :=
    { toFun := fun x ↦ ⟨(x, y), rfl⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨x, y'⟩, hy⟩ ↦ by dsimp [S] at hy; subst hy; rfl
      map_rel_iff' := fun {_ _} ↦ SimpleGraph.boxProd_adj_left }
  have hex : ∀ y : V₂, ∃ P : SwapProtocol G₁ a,
      P.depth ≤ worstSwapRoutingTime G₁ a ∧ P.Implements (R y) := fun y ↦ by
    obtain ⟨P, hd, hi⟩ := exists_swapProtocol_eq_swapRoutingTime hG₁ a (R y)
    exact ⟨P, hd.le.trans (swapRoutingTime_le_worst a (R y)), hi⟩
  let Py (y : V₂) := Classical.choose (hex y)
  have hPy : ∀ y : V₂, (Py y).depth ≤ worstSwapRoutingTime G₁ a ∧ (Py y).Implements (R y) :=
    fun y ↦ Classical.choose_spec (hex y)
  let d := worstSwapRoutingTime G₁ a
  let P_all : SwapProtocol (G₁ □ G₂) a :=
    SwapProtocol.parallelDisjoint Finset.univ S hdisj d (fun y ↦ (Py y).mapIso (eRow y))
  have hd_le : ∀ y ∈ (Finset.univ : Finset V₂), ((Py y).mapIso (eRow y)).depth ≤ d := fun y _ ↦ by
    rw [SwapProtocol.depth_mapIso]; exact (hPy y).1
  have himp : P_all.Implements (rowPerm R) := by
    rw [SwapProtocol.implements_iff]
    intro ⟨x, y⟩
    have hmem : (x, y) ∈ S y := rfl
    rw [SwapProtocol.eval_parallelDisjoint_mem Finset.univ S hdisj d _ hd_le
      (Finset.mem_univ y) hmem 0]
    have hb := (SwapProtocol.implements_iff _ _).mp ((hPy y).2.mapIso (eRow y)) ⟨(x, y), hmem⟩
    rw [hb]
    rfl
  exact (swapRoutingTime_le_of_implements P_all himp).trans
    (SwapProtocol.depth_parallelDisjoint Finset.univ S hdisj d _).le

/-- Running column permutations `colPerm C` in parallel across all `V₁` fibers of `G₁ □ G₂` takes
depth at most `worstSwapRoutingTime G₂ a`. -/
theorem swapRoutingTime_boxProd_colPerm_le {V₁ : Type u} {V₂ : Type v}
    [Finite V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₂ : G₂.Connected) (a : ℕ) (C : V₁ → Equiv.Perm V₂) :
    swapRoutingTime (G₁ □ G₂) a (colPerm C) ≤ worstSwapRoutingTime G₂ a := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let S (x : V₁) : Set (V₁ × V₂) := {p | p.1 = x}
  have hdisj : ∀ x₁ ∈ (Finset.univ : Finset V₁), ∀ x₂ ∈ (Finset.univ : Finset V₁),
      x₁ ≠ x₂ → Disjoint (S x₁) (S x₂) := by
    intro x₁ _ x₂ _ hne
    rw [Set.disjoint_left]
    intro p h1 h2
    exact hne (h1.symm.trans h2)
  let eCol (x : V₁) : G₂ ≃g (G₁ □ G₂).induce (S x) :=
    { toFun := fun y ↦ ⟨(x, y), rfl⟩
      invFun := fun p ↦ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨x', y⟩, hx⟩ ↦ by dsimp [S] at hx; subst hx; rfl
      map_rel_iff' := fun {_ _} ↦ SimpleGraph.boxProd_adj_right }
  have hex : ∀ x : V₁, ∃ P : SwapProtocol G₂ a,
      P.depth ≤ worstSwapRoutingTime G₂ a ∧ P.Implements (C x) := fun x ↦ by
    obtain ⟨P, hd, hi⟩ := exists_swapProtocol_eq_swapRoutingTime hG₂ a (C x)
    exact ⟨P, hd.le.trans (swapRoutingTime_le_worst a (C x)), hi⟩
  let Px (x : V₁) := Classical.choose (hex x)
  have hPx : ∀ x : V₁, (Px x).depth ≤ worstSwapRoutingTime G₂ a ∧ (Px x).Implements (C x) :=
    fun x ↦ Classical.choose_spec (hex x)
  let d := worstSwapRoutingTime G₂ a
  let P_all : SwapProtocol (G₁ □ G₂) a :=
    SwapProtocol.parallelDisjoint Finset.univ S hdisj d (fun x ↦ (Px x).mapIso (eCol x))
  have hd_le : ∀ x ∈ (Finset.univ : Finset V₁), ((Px x).mapIso (eCol x)).depth ≤ d := fun x _ ↦ by
    rw [SwapProtocol.depth_mapIso]; exact (hPx x).1
  have himp : P_all.Implements (colPerm C) := by
    rw [SwapProtocol.implements_iff]
    intro ⟨x, y⟩
    have hmem : (x, y) ∈ S x := rfl
    rw [SwapProtocol.eval_parallelDisjoint_mem Finset.univ S hdisj d _ hd_le
      (Finset.mem_univ x) hmem 0]
    have hb := (SwapProtocol.implements_iff _ _).mp ((hPx x).2.mapIso (eCol x)) ⟨(x, y), hmem⟩
    rw [hb]
    rfl
  exact (swapRoutingTime_le_of_implements P_all himp).trans
    (SwapProtocol.depth_parallelDisjoint Finset.univ S hdisj d _).le

/-- **Section 6.2 Eq. (23) (repaired Alon–Chung–Graham inequality)**: for any connected finite
graphs `G₁, G₂` and any `a : ℕ`, `rt_swap(G₁ □ G₂) ≤ 2 * rt_swap(G₁) + rt_swap(G₂)`. -/
theorem worstSwapRoutingTime_boxProd_le {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (a : ℕ) :
    worstSwapRoutingTime (G₁ □ G₂) a ≤
      2 * worstSwapRoutingTime G₁ a + worstSwapRoutingTime G₂ a := by
  have hconn : (G₁ □ G₂).Connected := hG₁.boxProd hG₂
  refine worstSwapRoutingTime_le fun π ↦ ?_
  obtain ⟨R₁, R₂, C, hπ⟩ := bipartite_row_col_row_decomp π
  rw [hπ]
  have h1 := swapRoutingTime_le_of_comp hconn a (rowPerm R₁) ((colPerm C).trans (rowPerm R₂))
  have h2 := swapRoutingTime_le_of_comp hconn a (colPerm C) (rowPerm R₂)
  have hr1 := swapRoutingTime_boxProd_rowPerm_le (G₂ := G₂) hG₁ a R₁
  have hr2 := swapRoutingTime_boxProd_rowPerm_le (G₂ := G₂) hG₁ a R₂
  have hc := swapRoutingTime_boxProd_colPerm_le (G₁ := G₁) hG₂ a C
  omega

/-- **Disproof of literal equality in Section 6.2 Eq. (23) (`main.tex` L758)**: on
`K₃ □ K₂ ≃g K₂ □ K₃`, we have `rt_swap(K₃) = 2` and `rt_swap(K₂) = 1`, hence
`rt_swap(K₃ □ K₂) = rt_swap(K₂ □ K₃) ≤ 2 * 1 + 2 = 4 < 5 = 2 * rt_swap(K₃) + rt_swap(K₂)`. -/
theorem boxProd_equality_counterexample (a : ℕ) :
    worstSwapRoutingTime ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))) a <
      2 * worstSwapRoutingTime (⊤ : SimpleGraph (Fin 3)) a +
        worstSwapRoutingTime (⊤ : SimpleGraph (Fin 2)) a := by
  have hK3_conn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hK2_conn : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have hK3 : worstSwapRoutingTime (⊤ : SimpleGraph (Fin 3)) a = 2 := by
    have hle := worstSwapRoutingTime_top_le (V := Fin 3) a
    have hlo := two_le_worstLOCCRoutingTime_of_three_le_card hK3_conn (by simp) a
    have hge := hlo.trans ((worstLOCCRoutingTime_le_worstTeleRoutingTime hK3_conn a).trans
      (worstTeleRoutingTime_le_worstSwapRoutingTime hK3_conn a))
    omega
  have hK2 : worstSwapRoutingTime (⊤ : SimpleGraph (Fin 2)) a = 1 :=
    worstSwapRoutingTime_top_eq_one_of_card_two (by simp) a
  have hcomm : worstSwapRoutingTime ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))) a =
      worstSwapRoutingTime ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))) a :=
    worstSwapRoutingTime_iso
      (SimpleGraph.boxProdComm (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)))
      (hK2_conn.boxProd hK3_conn) a
  have hub := worstSwapRoutingTime_boxProd_le hK2_conn hK3_conn a
  omega

end BoxProduct

end Papers.arxiv_2204_04185
