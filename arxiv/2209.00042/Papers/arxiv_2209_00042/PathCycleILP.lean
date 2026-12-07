module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v4),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.PathCycleElement

import Papers.arxiv_2209_00042.WalkDecomposition

/-!
# Path-and-Cycle ILP Formulations for Minimum Flow Decomposition

Formalization of the integer linear programming formulations for `k`-FDPC from Section 3.1,
Appendix A, and the exact-`k` remark of `main.tex`
(`arXiv:2209.00042v4`, lines 294–348 and 804–824), building on `SequentialPath` and
`PathCycleElement`:

1. **Repaired path–cycle ILP (`SatisfiesRepairedModPC`)**: exact equivalence
   `hasFDPC_iff_exists_repairedModPC` with `HasFDPC N k` using `N.maxEdgeFlow` as Big-`M`.
2. **Exact-`k` formulations (`SatisfiesExactRepairedModPC`, `PaperPC_ExactK_Literal`)**: exact
   equivalence `hasExactFDPC_iff_exists_exactRepairedModPC` with `HasExactFDPC N k` via the
   non-empty cycle guard, contrasted with `hasFDPC_iff_exists_paperPC_exactK_literal` showing that
   replacing `≤ 1` by `= 1` alone still allows empty `x_i = 0` slots (`c_{s i} = 1`).
3. **Literal paper predicates (`PaperPC_WithoutOutBound`, `PaperModPC_WithFlowBigM`,
   `PaperModPC_NoMinusC`, `PaperLiteralModPC`)**: un-repaired constraint variants for formulation
   counterexamples.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v4`): lines 294–348 and Appendix A lines 804–824.
-/

public section

namespace Papers.arxiv_2209_00042

open Finset Relation TauCeti

section RepairedModPC

private lemma isBinary_int_iff (z : ℤ) :
    Optimization.IsBinary (z : ℝ) ↔ z = 0 ∨ z = 1 := by
  rw [Optimization.isBinary_iff]
  constructor
  · rintro (h | h)
    · exact .inl (Int.cast_eq_zero.mp h)
    · exact .inr (by exact_mod_cast h)
  · rintro (rfl | rfl)
    · left; simp
    · right; simp

/-- Repaired path–cycle ILP formulation for `k`-FDPC: combines `k` path-or-cycle elements with
`- c i v`, positive integer weights `w i`, nonnegative products `pi i e`, Big-`M` product
linearization with `M = N.maxEdgeFlow`, and flow decomposition equality `f_e = ∑_i pi_{e i}`. -/
def SatisfiesRepairedModPC {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) : Prop :=
  (∀ i : Fin k, SatisfiesPathCycleElement N (x i) (c i) (d i)) ∧
  (∀ i : Fin k, 0 < w i) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e)

/-- Definitional equality for `SatisfiesRepairedModPC`. -/
theorem satisfiesRepairedModPC_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    SatisfiesRepairedModPC N k x w pi c d =
      ((∀ i : Fin k, SatisfiesPathCycleElement N (x i) (c i) (d i)) ∧
       (∀ i : Fin k, 0 < w i) ∧
       (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
       (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
         SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
       (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e)) := by rfl

/-- Characterization of `SatisfiesRepairedModPC`. -/
theorem satisfiesRepairedModPC_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    SatisfiesRepairedModPC N k x w pi c d ↔
      (∀ i : Fin k, SatisfiesPathCycleElement N (x i) (c i) (d i)) ∧
      (∀ i : Fin k, 0 < w i) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e) := by rfl

private lemma mul_eq_of_satisfiesProdLin {M x w π : ℤ} (hpi : 0 ≤ π)
    (h : SatisfiesProdLin M x w π) : π = x * w := by
  rw [satisfiesProdLin_iff] at h
  rcases h with ⟨hx, h1, h2, h3⟩
  rcases (isBinary_int_iff x).mp hx with rfl | rfl <;> omega

private lemma sum_fin_eq_sum_castLE {m k : ℕ} (hmk : m ≤ k) (g : Fin k → ℤ)
    (hzero : ∀ i : Fin k, ¬ i.1 < m → g i = 0) :
    (∑ i : Fin k, g i) = ∑ j : Fin m, g (Fin.castLE hmk j) := by
  classical
  have hsub : (∑ i : Fin k, g i) = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m), g i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.1 < m)]
    have h0 : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i.1 < m), g i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2
    omega
  rw [hsub]
  refine (Finset.sum_bij (fun j _ ↦ Fin.castLE hmk j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma walkAssignment_mul_weight {V : Type*} {D : Digraph V} {a b : V}
    (p : ArrowWalk D.AdjHom a b) (w : ℤ) {u v : V} (e : D.AdjHom u v) :
    walkAssignment p 1 e * w = walkAssignment p w e := by
  rw [walkAssignment_apply, walkAssignment_apply, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]

private lemma weight_le_maxEdgeFlow_of_decomposition {V : Type*} [Fintype V]
    {N : FlowNetwork V} {m : ℕ} (D : FlowDecomposition N m)
    (hD : ∀ j : Fin m, match D.walks j with
      | ⟨a, b, w⟩ => (a = N.source ∧ b = N.sink ∧ w.IsPath) ∨ (∃ h : a = b, (h ▸ w).IsCycle))
    (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)) (j : Fin m) :
    (D.weights j : ℤ) ≤ (N.maxEdgeFlow : ℤ) := by
  have hst : N.source ≠ N.sink := N.source_ne_sink_of_nonempty_edge hedge
  have hDj := hD j
  rcases hwalk : D.walks j with ⟨a, b, walk⟩
  rw [hwalk] at hDj
  have harr_ne : walk.arrows ≠ [] := by
    rcases hDj with ⟨rfl, rfl, _⟩ | ⟨rfl, hcyc⟩
    · exact walk.arrows_ne_nil hst
    · exact hcyc.arrows_ne_nil
  have hnodup : walk.arrows.Nodup := by
    rcases hDj with ⟨_, _, hpath⟩ | ⟨rfl, hcyc⟩
    · exact hpath.nodup_arrows
    · exact hcyc.nodup_arrows
  obtain ⟨⟨u, v, e⟩, he⟩ := List.exists_mem_of_ne_nil walk.arrows harr_ne
  have hsum_eq := congrFun (congrFun (congrFun D.sum_eq u) v) e
  rw [assignment_fin_sum_apply] at hsum_eq
  have hle_sum : walkAssignment (D.walks j).2.2 (D.weights j : ℤ) e ≤
      ∑ i : Fin m, walkAssignment (D.walks i).2.2 (D.weights i : ℤ) e :=
    Finset.single_le_sum
      (f := fun i : Fin m ↦ walkAssignment (D.walks i).2.2 (D.weights i : ℤ) e)
      (fun i _ ↦ (walkAssignment_nonneg _ (Int.natCast_nonneg _)) u v e) (Finset.mem_univ j)
  rw [hwalk] at hle_sum
  change walkAssignment walk (D.weights j : ℤ) e ≤ _ at hle_sum
  rw [walkAssignment_eq_of_mem hnodup (D.weights j : ℤ) he] at hle_sum
  have hle_max : (N.flow e : ℤ) ≤ (N.maxEdgeFlow : ℤ) := Int.ofNat_le.mpr (N.le_maxEdgeFlow e)
  change ∑ i : Fin m, walkAssignment (D.walks i).2.2 (D.weights i : ℤ) e = (N.flow e : ℤ)
    at hsum_eq
  omega

private lemma element_exact_of_walk {V : Type*} [Fintype V] {N : FlowNetwork V}
    (hst : N.source ≠ N.sink) {a b : V} (walk : ArrowWalk N.digraph.AdjHom a b)
    (hkind : (a = N.source ∧ b = N.sink ∧ walk.IsPath) ∨ (∃ h : a = b, (h ▸ walk).IsCycle)) :
    ∃ c d : V → ℤ, SatisfiesPathCycleElement N (walkAssignment walk 1) c d ∧
      (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, walkAssignment walk 1 e) + (∑ v : V, c v) = 1 ∧
      (∑ arr : Σ u v : V, N.digraph.AdjHom u v, walkAssignment walk 1 arr.2.2) ≥ ∑ v : V, c v := by
  rcases hkind with ⟨rfl, rfl, hpath⟩ | ⟨rfl, hcyc⟩
  · exact satisfiesPathCycleElement_of_isPath_exact hst (walkAssignment walk 1) walk hpath
      fun _ _ _ ↦ rfl
  · obtain ⟨c, d, hpce, heq1⟩ :=
      satisfiesPathCycleElement_of_isCycle N (walkAssignment walk 1) walk hcyc fun _ _ _ ↦ rfl
    have hx_nn : ∀ arr : Σ u v : V, N.digraph.AdjHom u v,
        (0 : ℤ) ≤ walkAssignment walk (1 : ℤ) arr.2.2 := fun ⟨u, v, e⟩ ↦ by
      have h : (0 : ℤ) ≤ walkAssignment walk (1 : ℤ) e :=
        (walkAssignment_nonneg walk (by omega : (0 : ℤ) ≤ 1)) u v e
      exact h
    obtain ⟨⟨u₀, v₀, e₀⟩, he₀⟩ := List.exists_mem_of_ne_nil walk.arrows hcyc.arrows_ne_nil
    have hx_one : walkAssignment walk (1 : ℤ) e₀ = 1 :=
      walkAssignment_eq_of_mem hcyc.nodup_arrows (1 : ℤ) he₀
    have hle : walkAssignment walk (1 : ℤ) e₀ ≤
        ∑ arr : Σ u v : V, N.digraph.AdjHom u v, walkAssignment walk (1 : ℤ) arr.2.2 :=
      Finset.single_le_sum (f := fun arr : Σ u v : V, N.digraph.AdjHom u v ↦
        walkAssignment walk (1 : ℤ) arr.2.2) (fun arr _ ↦ hx_nn arr)
        (Finset.mem_univ ⟨u₀, v₀, e₀⟩)
    change walkAssignment walk (1 : ℤ) e₀ ≤ _ at hle
    rw [hx_one] at hle
    have hnn_src : (0 : ℤ) ≤ ∑ v : V, ∑ e : N.digraph.AdjHom N.source v,
        walkAssignment walk (1 : ℤ) e :=
      Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ hx_nn ⟨N.source, v, e⟩
    exact ⟨c, d, hpce, heq1, by omega⟩

private lemma decomposition_of_repairedModPC_equiv {V : Type*} [Fintype V] {N : FlowNetwork V}
    {k : ℕ} {x : Fin k → Assignment N.digraph.AdjHom ℤ} {w : Fin k → ℤ}
    {pi : Fin k → Assignment N.digraph.AdjHom ℤ} {c : Fin k → V → ℤ} {d : Fin k → V → ℤ}
    (hmod : SatisfiesRepairedModPC N k x w pi c d) {m : ℕ} {I : Finset (Fin k)}
    (eI : Fin m ≃ ↥I)
    (hI_ne : ∀ i ∈ I, x i ≠ 0)
    (hI_zero : ∀ i ∉ I, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x i e = 0) :
    ∃ D : FlowDecomposition N m, ∀ j : Fin m,
      match D.walks j with
      | ⟨a, b, walk⟩ =>
        (a = N.source ∧ b = N.sink ∧ walk.IsPath) ∨
        (∃ h : a = b, (h ▸ walk).IsCycle) := by
  classical
  rw [satisfiesRepairedModPC_iff] at hmod
  obtain ⟨hpce, hw_pos, hpi_nn, hlin, hsum⟩ := hmod
  have hcomp : ∀ j : Fin m,
      ∃ (a b : V) (walk : ArrowWalk N.digraph.AdjHom a b),
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x (eI j).1 e = walkAssignment walk 1 e) ∧
        ((a = N.source ∧ b = N.sink ∧ walk.IsPath) ∨
          (∃ h : a = b, (h ▸ walk).IsCycle)) := by
    intro j
    rcases (satisfiesPathCycleElement_iff_zero_or_isPath_or_isCycle N (x (eI j).1)).mp
        ⟨c (eI j).1, d (eI j).1, hpce (eI j).1⟩ with
      h0 | ⟨p, hp, hxp⟩ | ⟨a, cyc, hcyc, hxc⟩
    · exact absurd h0 (hI_ne (eI j).1 (eI j).2)
    · exact ⟨N.source, N.sink, p, hxp, .inl ⟨rfl, rfl, hp⟩⟩
    · exact ⟨a, a, cyc, hxc, .inr ⟨rfl, hcyc⟩⟩
  choose a b walk hwalk_eq hwalk_kind using hcomp
  let walks : Fin m → Σ a b : V, ArrowWalk N.digraph.AdjHom a b := fun j ↦ ⟨a j, b j, walk j⟩
  let weights : Fin m → ℕ := fun j ↦ (w (eI j).1).toNat
  have hweights_pos : ∀ j : Fin m, 0 < weights j := fun j ↦ by
    have := hw_pos (eI j).1
    dsimp only [weights]
    omega
  have hD_sum : (∑ j : Fin m, walkAssignment (walks j).2.2 (weights j : ℤ)) = N.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply]
    change (∑ j : Fin m, walkAssignment (walk j) ((w (eI j).1).toNat : ℤ) e) = (N.flow e : ℤ)
    have hpi_mul : ∀ i : Fin k, pi i e = x i e * w i :=
      fun i ↦ mul_eq_of_satisfiesProdLin (hpi_nn i e) (hlin i e)
    have hterm : ∀ j : Fin m,
        walkAssignment (walk j) ((w (eI j).1).toNat : ℤ) e = pi (eI j).1 e := by
      intro j
      have hwt : ((w (eI j).1).toNat : ℤ) = w (eI j).1 :=
        Int.toNat_of_nonneg (hw_pos (eI j).1).le
      rw [hwt, ← walkAssignment_mul_weight, ← hwalk_eq j e, hpi_mul (eI j).1]
    have hsum_I : (∑ j : Fin m, pi (eI j).1 e) = ∑ i ∈ I, pi i e :=
      Finset.sum_bij (fun j _ ↦ (eI j).1) (fun j _ ↦ (eI j).2)
        (fun j₁ _ j₂ _ h ↦ eI.injective (Subtype.ext h))
        (fun i hi ↦ ⟨eI.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    have hsum_all : (∑ i ∈ I, pi i e) = ∑ i : Fin k, pi i e := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i ∈ I)]
      have h1 : Finset.univ.filter (fun i : Fin k ↦ i ∈ I) = I := by ext i; simp
      have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ∉ I), pi i e) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        rw [hpi_mul i, hI_zero i hi.2 e, zero_mul]
      rw [h1, h2, add_zero]
    calc
      ∑ j : Fin m, walkAssignment (walk j) ((w (eI j).1).toNat : ℤ) e
          = ∑ j : Fin m, pi (eI j).1 e := Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ∑ i ∈ I, pi i e := hsum_I
      _ = ∑ i : Fin k, pi i e := hsum_all
      _ = (N.flow e : ℤ) := (hsum e).symm
  exact ⟨⟨walks, weights, hweights_pos, hD_sum⟩, hwalk_kind⟩

private lemma exists_exact_witness_of_lt {V : Type*} [Fintype V] (N : FlowNetwork V)
    {m k : ℕ} (hmk : m ≤ k) (D : FlowDecomposition N m)
    (hD : ∀ j : Fin m, match D.walks j with
      | ⟨a, b, w⟩ => (a = N.source ∧ b = N.sink ∧ w.IsPath) ∨ (∃ h : a = b, (h ▸ w).IsCycle))
    (hguard_ok : Nonempty (Σ u v : V, N.digraph.AdjHom u v) ∨ m = 0) :
    ∃ (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
      (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
      (d : Fin k → V → ℤ), SatisfiesRepairedModPC N k x w pi c d ∧
      (∀ i : Fin k,
        (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) + (∑ v : V, c i v) = 1) ∧
      (∀ i : Fin k, i.1 < m →
        (∑ arr : Σ u v : V, N.digraph.AdjHom u v, x i arr.2.2) ≥ ∑ v : V, c i v) := by
  classical
  by_cases hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)
  · have hst : N.source ≠ N.sink := N.source_ne_sink_of_nonempty_edge hedge
    let x : Fin k → Assignment N.digraph.AdjHom ℤ := fun i ↦
      if hi : i.1 < m then walkAssignment (D.walks ⟨i.1, hi⟩).2.2 1 else 0
    let w : Fin k → ℤ := fun i ↦
      if hi : i.1 < m then (D.weights ⟨i.1, hi⟩ : ℤ) else 1
    let pi : Fin k → Assignment N.digraph.AdjHom ℤ := fun i ↦ fun ⦃u v⦄ e ↦ x i e * w i
    have hcd : ∀ i : Fin k, ∃ cᵢ dᵢ : V → ℤ,
        SatisfiesPathCycleElement N (x i) cᵢ dᵢ ∧
        ((∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) + (∑ v : V, cᵢ v) = 1) ∧
        (i.1 < m → (∑ arr : Σ u v : V, N.digraph.AdjHom u v, x i arr.2.2) ≥ ∑ v : V, cᵢ v) := by
      intro i
      by_cases hi : i.1 < m
      · obtain ⟨cᵢ, dᵢ, hpce, heq1, hguard⟩ :=
          element_exact_of_walk hst (D.walks ⟨i.1, hi⟩).2.2 (hD ⟨i.1, hi⟩)
        have hxi : x i = walkAssignment (D.walks ⟨i.1, hi⟩).2.2 1 := by
          dsimp only [x]; simp only [hi, ↓reduceDIte]
        exact ⟨cᵢ, dᵢ, hxi ▸ hpce, hxi ▸ heq1, fun _ ↦ hxi ▸ hguard⟩
      · have hx0 : x i = 0 := by
          ext u v e; dsimp only [x]; simp only [hi, ↓reduceDIte]
        let c₀ : V → ℤ := fun v ↦ if v = N.source then 1 else 0
        have hc_sum : (∑ v : V, c₀ v) = 1 := by simp [c₀]
        refine ⟨c₀, fun _ ↦ 1, ?_, by simp [hx0, hc_sum], fun hlt ↦ absurd hlt hi⟩
        rw [satisfiesPathCycleElement_iff]
        refine ⟨fun _ _ e ↦ by rw [hx0]; simp,
          fun v ↦ by dsimp only [c₀]; split_ifs <;> simp,
          fun u ↦ by simp [hx0], fun v _ _ ↦ by rw [hx0]; exact excessAt_zero v,
          fun _ ↦ le_rfl, fun u v e ↦ ?_, by simp [hx0, hc_sum]⟩
        have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨N.source, N.sink, hst⟩
        have hxe0 : x i e = 0 := by rw [hx0]; rfl
        have hc_nn : 0 ≤ c₀ v := by dsimp only [c₀]; split_ifs <;> omega
        have hmul : ((Fintype.card V : ℤ) - 1) * (x i e - 1 - c₀ v) ≤
            ((Fintype.card V : ℤ) - 1) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    choose c d hcd_pce hcd_eq1 hcd_guard using hcd
    refine ⟨x, w, pi, c, d, ?_, hcd_eq1, hcd_guard⟩
    rw [satisfiesRepairedModPC_iff]
    refine ⟨hcd_pce, fun i ↦ ?_, fun i u v e ↦ ?_, fun i u v e ↦ ?_, fun u v e ↦ ?_⟩
    · dsimp only [w]; split_ifs with hi
      · exact Int.natCast_pos.mpr (D.weights_pos ⟨i.1, hi⟩)
      · omega
    · have hw_nn : 0 ≤ w i := by
        dsimp only [w]; split_ifs with hi <;> [exact Int.natCast_nonneg _; omega]
      have hx_nn : 0 ≤ x i e := by
        dsimp only [x]; split_ifs with hi
        · exact (walkAssignment_nonneg _ (by omega : (0 : ℤ) ≤ 1)) u v e
        · simp
      exact mul_nonneg hx_nn hw_nn
    · have hw_nn : 0 ≤ w i := by
        dsimp only [w]; split_ifs with hi <;> [exact Int.natCast_nonneg _; omega]
      have hx_nn : 0 ≤ x i e := by
        dsimp only [x]; split_ifs with hi
        · exact (walkAssignment_nonneg _ (by omega : (0 : ℤ) ≤ 1)) u v e
        · simp
      have hpi_nn : 0 ≤ pi i e := mul_nonneg hx_nn hw_nn
      have hw_le : w i ≤ (N.maxEdgeFlow : ℤ) := by
        dsimp only [w]; split_ifs with hi
        · exact weight_le_maxEdgeFlow_of_decomposition D hD hedge ⟨i.1, hi⟩
        · have hmax_pos : 0 < N.maxEdgeFlow := N.maxEdgeFlow_pos_of_nonempty hedge
          omega
      rw [satisfiesProdLin_iff_eq_mul hpi_nn hw_nn hw_le]
      have hcd_i := hcd_pce i
      rw [satisfiesPathCycleElement_iff] at hcd_i
      exact ⟨hcd_i.1 e, rfl⟩
    · have hsum_eq : (∑ i : Fin k, pi i e) =
          ∑ j : Fin m, walkAssignment (D.walks j).2.2 (D.weights j : ℤ) e := by
        rw [sum_fin_eq_sum_castLE hmk (fun i ↦ pi i e) (fun i hi ↦ by
          dsimp only [pi, x]; simp only [hi, ↓reduceDIte]; change (0 : ℤ) * w i = 0; rw [zero_mul])]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (Fin.castLE hmk j).1 < m := j.isLt
        dsimp only [pi, x, w]
        simp only [hj, ↓reduceDIte]
        exact walkAssignment_mul_weight (D.walks j).2.2 (D.weights j : ℤ) e
      rw [hsum_eq, ← assignment_fin_sum_apply]
      exact (congrFun (congrFun (congrFun D.sum_eq u) v) e).symm
  · have hm0 : m = 0 := hguard_ok.resolve_left hedge
    subst hm0
    let c₀ : V → ℤ := fun v ↦ if v = N.source then 1 else 0
    have hc_sum : (∑ v : V, c₀ v) = 1 := by simp [c₀]
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ c₀, fun _ _ ↦ 1, ?_,
      fun _ ↦ by simp [hc_sum], fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    rw [satisfiesRepairedModPC_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ by omega, fun _ _ _ e ↦ False.elim (hedge ⟨⟨_, _, e⟩⟩),
      fun _ _ _ e ↦ False.elim (hedge ⟨⟨_, _, e⟩⟩),
      fun _ _ e ↦ False.elim (hedge ⟨⟨_, _, e⟩⟩)⟩
    rw [satisfiesPathCycleElement_iff]
    refine ⟨fun _ _ e ↦ False.elim (hedge ⟨⟨_, _, e⟩⟩),
      fun v ↦ by dsimp only [c₀]; split_ifs <;> simp,
      fun u ↦ by simp, fun v _ _ ↦ excessAt_zero v, fun _ ↦ le_rfl,
      fun _ _ e ↦ False.elim (hedge ⟨⟨_, _, e⟩⟩), by simp [hc_sum]⟩

/-- Equivalence between `k`-FDPC (`HasFDPC N k`) and the repaired path–cycle ILP
(`SatisfiesRepairedModPC`). -/
theorem hasFDPC_iff_exists_repairedModPC {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ) :
    HasFDPC N k ↔
      ∃ (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
        (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
        (d : Fin k → V → ℤ), SatisfiesRepairedModPC N k x w pi c d := by
  classical
  constructor
  · rintro ⟨m, hmk, D, hD⟩
    by_cases hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)
    · obtain ⟨x, w, pi, c, d, hmod, _, _⟩ :=
        exists_exact_witness_of_lt N hmk D hD (.inl hedge)
      exact ⟨x, w, pi, c, d, hmod⟩
    · let D₀ : FlowDecomposition N 0 :=
        { walks := Fin.elim0
          weights := Fin.elim0
          weights_pos := fun j ↦ Fin.elim0 j
          sum_eq := by ext u v e; exact False.elim (hedge ⟨⟨u, v, e⟩⟩) }
      obtain ⟨x, w, pi, c, d, hmod, _, _⟩ :=
        exists_exact_witness_of_lt N (Nat.zero_le k) D₀ (fun j ↦ Fin.elim0 j) (.inr rfl)
      exact ⟨x, w, pi, c, d, hmod⟩
  · rintro ⟨x, w, pi, c, d, hmod⟩
    let I : Finset (Fin k) :=
      Finset.univ.filter fun i : Fin k ↦ ∃ u v : V, ∃ e : N.digraph.AdjHom u v, x i e ≠ 0
    have hm_le : I.card ≤ k := (Finset.card_le_univ I).trans_eq (Fintype.card_fin k)
    obtain ⟨D, hD⟩ := decomposition_of_repairedModPC_equiv hmod (I.orderIsoOfFin rfl).toEquiv
      (fun i hi h0 ↦ by
        obtain ⟨u, v, e, he⟩ := (Finset.mem_filter.mp hi).2
        apply he; rw [h0]; rfl)
      (fun i hi u v e ↦ by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, e, hne⟩))
    exact ⟨I.card, hm_le, D, hD⟩

end RepairedModPC

section ExactKModel

/-- Literal exact-`k` modification of the repaired path–cycle ILP: replaces `≤ 1` in the
`s`-outflow and cycle-start coupling constraint by `= 1`, without the non-empty cycle guard. -/
def PaperPC_ExactK_Literal {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) : Prop :=
  SatisfiesRepairedModPC N k x w pi c d ∧
  ∀ i : Fin k,
    (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) + (∑ v : V, c i v) = 1

/-- Definitional equality for `PaperPC_ExactK_Literal`. -/
theorem paperPC_ExactK_Literal_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    PaperPC_ExactK_Literal N k x w pi c d =
      (SatisfiesRepairedModPC N k x w pi c d ∧
       ∀ i : Fin k,
         (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) + (∑ v : V, c i v) = 1) := by rfl

/-- Characterization of `PaperPC_ExactK_Literal`. -/
theorem paperPC_ExactK_Literal_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    PaperPC_ExactK_Literal N k x w pi c d ↔
      SatisfiesRepairedModPC N k x w pi c d ∧
      ∀ i : Fin k,
        (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) + (∑ v : V, c i v) = 1 := by rfl

/-- Repaired exact-`k` ILP formulation: strengthens the `= 1` coupling constraint with the
non-empty cycle guard `∑_e x_{ei} ≥ ∑_v c_{vi}` excluding empty components `x_i = 0`. -/
def SatisfiesExactRepairedModPC {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) : Prop :=
  PaperPC_ExactK_Literal N k x w pi c d ∧
  ∀ i : Fin k,
    (∑ a : Σ u v : V, N.digraph.AdjHom u v, x i a.2.2) ≥ ∑ v : V, c i v

/-- Definitional equality for `SatisfiesExactRepairedModPC`. -/
theorem satisfiesExactRepairedModPC_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    SatisfiesExactRepairedModPC N k x w pi c d =
      (PaperPC_ExactK_Literal N k x w pi c d ∧
       ∀ i : Fin k,
         (∑ a : Σ u v : V, N.digraph.AdjHom u v, x i a.2.2) ≥ ∑ v : V, c i v) := by rfl

/-- Characterization of `SatisfiesExactRepairedModPC`. -/
theorem satisfiesExactRepairedModPC_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    SatisfiesExactRepairedModPC N k x w pi c d ↔
      PaperPC_ExactK_Literal N k x w pi c d ∧
      ∀ i : Fin k,
        (∑ a : Σ u v : V, N.digraph.AdjHom u v, x i a.2.2) ≥ ∑ v : V, c i v := by rfl

/-- Equivalence between exact-`k` FDPC (`HasExactFDPC N k`) and `SatisfiesExactRepairedModPC` on
networks with at least one edge. -/
theorem hasExactFDPC_iff_exists_exactRepairedModPC {V : Type*} [Fintype V]
    {N : FlowNetwork V} (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)) (k : ℕ) :
    HasExactFDPC N k ↔
      ∃ (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
        (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
        (d : Fin k → V → ℤ), SatisfiesExactRepairedModPC N k x w pi c d := by
  classical
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨x, w, pi, c, d, hmod, heq1, hguard⟩ :=
      exists_exact_witness_of_lt N (le_refl k) D hD (.inl hedge)
    refine ⟨x, w, pi, c, d, ?_⟩
    rw [satisfiesExactRepairedModPC_iff, paperPC_ExactK_Literal_iff]
    exact ⟨⟨hmod, heq1⟩, fun i ↦ hguard i i.isLt⟩
  · rintro ⟨x, w, pi, c, d, hmod⟩
    rw [satisfiesExactRepairedModPC_iff, paperPC_ExactK_Literal_iff] at hmod
    obtain ⟨⟨hrep, heq1⟩, hguard⟩ := hmod
    have hx_ne : ∀ i : Fin k, x i ≠ 0 := by
      intro i h0
      have h1 := heq1 i
      have h2 := hguard i
      have hs0 : (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
        rw [h0]; rfl
      have ha0 : (∑ arr : Σ u v : V, N.digraph.AdjHom u v, x i arr.2.2) = 0 := by
        refine Finset.sum_eq_zero fun arr _ ↦ ?_
        rw [h0]; rfl
      omega
    let eUniv : Fin k ≃ ↥(Finset.univ : Finset (Fin k)) :=
      { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        invFun := fun i ↦ i.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact decomposition_of_repairedModPC_equiv hrep eUniv
      (fun i _ ↦ hx_ne i) (fun i hi ↦ absurd (Finset.mem_univ i) hi)

/-- The paper's literal exact-`k` modification without the non-empty cycle guard characterizes
`HasFDPC N k` (not `HasExactFDPC N k`), because empty components `x_i = 0` remain feasible via
`c_{s i} = 1`. -/
theorem hasFDPC_iff_exists_paperPC_exactK_literal {V : Type*} [Fintype V]
    (N : FlowNetwork V) (k : ℕ) :
    HasFDPC N k ↔
      ∃ (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
        (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
        (d : Fin k → V → ℤ), PaperPC_ExactK_Literal N k x w pi c d := by
  constructor
  · rintro ⟨m, hmk, D, hD⟩
    by_cases hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)
    · obtain ⟨x, w, pi, c, d, hmod, heq1, _⟩ :=
        exists_exact_witness_of_lt N hmk D hD (.inl hedge)
      exact ⟨x, w, pi, c, d, (paperPC_ExactK_Literal_iff N k x w pi c d).mpr ⟨hmod, heq1⟩⟩
    · let D₀ : FlowDecomposition N 0 :=
        { walks := Fin.elim0
          weights := Fin.elim0
          weights_pos := fun j ↦ Fin.elim0 j
          sum_eq := by ext u v e; exact False.elim (hedge ⟨⟨u, v, e⟩⟩) }
      obtain ⟨x, w, pi, c, d, hmod, heq1, _⟩ :=
        exists_exact_witness_of_lt N (Nat.zero_le k) D₀ (fun j ↦ Fin.elim0 j) (.inr rfl)
      exact ⟨x, w, pi, c, d, (paperPC_ExactK_Literal_iff N k x w pi c d).mpr ⟨hmod, heq1⟩⟩
  · rintro ⟨x, w, pi, c, d, hmod⟩
    rw [paperPC_ExactK_Literal_iff] at hmod
    exact (hasFDPC_iff_exists_repairedModPC N k).mpr ⟨x, w, pi, c, d, hmod.1⟩

end ExactKModel

section LiteralPaperPredicates

/-- Literal path-or-cycle element constraints omitting the vertex out-degree bound `≤ 1`. -/
def PaperPC_WithoutOutBound {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) (c : V → ℤ) (d : V → ℤ) : Prop :=
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
  (∀ v : V, Optimization.IsBinary ((c v : ℤ) : ℝ)) ∧
  (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt x v = 0) ∧
  (∀ v : V, 1 ≤ d v) ∧
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    d v ≥ d u + 1 + ((Fintype.card V : ℤ) - 1) * (x e - 1 - c v)) ∧
  (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) + (∑ v : V, c v) ≤ 1

/-- Definitional equality for `PaperPC_WithoutOutBound`. -/
theorem paperPC_WithoutOutBound_def {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) (c : V → ℤ) (d : V → ℤ) :
    PaperPC_WithoutOutBound N x c d =
      ((∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
       (∀ v : V, Optimization.IsBinary ((c v : ℤ) : ℝ)) ∧
       (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt x v = 0) ∧
       (∀ v : V, 1 ≤ d v) ∧
       (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
         d v ≥ d u + 1 + ((Fintype.card V : ℤ) - 1) * (x e - 1 - c v)) ∧
       (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) + (∑ v : V, c v) ≤ 1) := by rfl

/-- Characterization of `PaperPC_WithoutOutBound`. -/
theorem paperPC_WithoutOutBound_iff {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) (c : V → ℤ) (d : V → ℤ) :
    PaperPC_WithoutOutBound N x c d ↔
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
      (∀ v : V, Optimization.IsBinary ((c v : ℤ) : ℝ)) ∧
      (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt x v = 0) ∧
      (∀ v : V, 1 ≤ d v) ∧
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        d v ≥ d u + 1 + ((Fintype.card V : ℤ) - 1) * (x e - 1 - c v)) ∧
      (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e) + (∑ v : V, c v) ≤ 1 := by rfl

/-- Repaired path–cycle ILP with edge-local Big-`M = N.flow e` instead of `N.maxEdgeFlow`. -/
def PaperModPC_WithFlowBigM {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) : Prop :=
  (∀ i : Fin k, SatisfiesPathCycleElement N (x i) (c i) (d i)) ∧
  (∀ i : Fin k, 0 < w i) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    SatisfiesProdLin (N.flow e : ℤ) (x i e) (w i) (pi i e)) ∧
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e)

/-- Definitional equality for `PaperModPC_WithFlowBigM`. -/
theorem paperModPC_WithFlowBigM_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    PaperModPC_WithFlowBigM N k x w pi c d =
      ((∀ i : Fin k, SatisfiesPathCycleElement N (x i) (c i) (d i)) ∧
       (∀ i : Fin k, 0 < w i) ∧
       (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
       (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
         SatisfiesProdLin (N.flow e : ℤ) (x i e) (w i) (pi i e)) ∧
       (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e)) := by rfl

/-- Characterization of `PaperModPC_WithFlowBigM`. -/
theorem paperModPC_WithFlowBigM_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    PaperModPC_WithFlowBigM N k x w pi c d ↔
      (∀ i : Fin k, SatisfiesPathCycleElement N (x i) (c i) (d i)) ∧
      (∀ i : Fin k, 0 < w i) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        SatisfiesProdLin (N.flow e : ℤ) (x i e) (w i) (pi i e)) ∧
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e) := by
  rfl

/-- Repaired path–cycle ILP with `- c i v` omitted from the sequential constraint. -/
def PaperModPC_NoMinusC {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) : Prop :=
  (∀ i : Fin k,
    (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
    (∀ v : V, Optimization.IsBinary ((c i v : ℤ) : ℝ)) ∧
    (∀ u : V, (∑ v : V, ∑ e : N.digraph.AdjHom u v, x i e) ≤ 1) ∧
    (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0) ∧
    (∀ v : V, 1 ≤ d i v) ∧
    (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
      d i v ≥ d i u + 1 + ((Fintype.card V : ℤ) - 1) * (x i e - 1)) ∧
    (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) + (∑ v : V, c i v) ≤ 1) ∧
  (∀ i : Fin k, 0 < w i) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e)

/-- Definitional equality for `PaperModPC_NoMinusC`. -/
theorem paperModPC_NoMinusC_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    PaperModPC_NoMinusC N k x w pi c d =
      ((∀ i : Fin k,
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
        (∀ v : V, Optimization.IsBinary ((c i v : ℤ) : ℝ)) ∧
        (∀ u : V, (∑ v : V, ∑ e : N.digraph.AdjHom u v, x i e) ≤ 1) ∧
        (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0) ∧
        (∀ v : V, 1 ≤ d i v) ∧
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          d i v ≥ d i u + 1 + ((Fintype.card V : ℤ) - 1) * (x i e - 1)) ∧
        (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) + (∑ v : V, c i v) ≤ 1) ∧
       (∀ i : Fin k, 0 < w i) ∧
       (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
       (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
         SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
       (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e)) := by
  rfl

/-- Characterization of `PaperModPC_NoMinusC`. -/
theorem paperModPC_NoMinusC_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    PaperModPC_NoMinusC N k x w pi c d ↔
      (∀ i : Fin k,
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
        (∀ v : V, Optimization.IsBinary ((c i v : ℤ) : ℝ)) ∧
        (∀ u : V, (∑ v : V, ∑ e : N.digraph.AdjHom u v, x i e) ≤ 1) ∧
        (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0) ∧
        (∀ v : V, 1 ≤ d i v) ∧
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          d i v ≥ d i u + 1 + ((Fintype.card V : ℤ) - 1) * (x i e - 1)) ∧
        (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) + (∑ v : V, c i v) ≤ 1) ∧
      (∀ i : Fin k, 0 < w i) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e) (w i) (pi i e)) ∧
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e) := by
  rfl

/-- Literal path–cycle ILP combining all three literal discrepancies: omitted
out-degree bound, omitted `- c i v` in the sequential constraint, and edge-local
Big-`M = N.flow e`. -/
def PaperLiteralModPC {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) : Prop :=
  (∀ i : Fin k,
    (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
    (∀ v : V, Optimization.IsBinary ((c i v : ℤ) : ℝ)) ∧
    (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0) ∧
    (∀ v : V, 1 ≤ d i v) ∧
    (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
      d i v ≥ d i u + 1 + ((Fintype.card V : ℤ) - 1) * (x i e - 1)) ∧
    (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) + (∑ v : V, c i v) ≤ 1) ∧
  (∀ i : Fin k, 0 < w i) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
    SatisfiesProdLin (N.flow e : ℤ) (x i e) (w i) (pi i e)) ∧
  (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e)

/-- Definitional equality for `PaperLiteralModPC`. -/
theorem paperLiteralModPC_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    PaperLiteralModPC N k x w pi c d =
      ((∀ i : Fin k,
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
        (∀ v : V, Optimization.IsBinary ((c i v : ℤ) : ℝ)) ∧
        (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0) ∧
        (∀ v : V, 1 ≤ d i v) ∧
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          d i v ≥ d i u + 1 + ((Fintype.card V : ℤ) - 1) * (x i e - 1)) ∧
        (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) + (∑ v : V, c i v) ≤ 1) ∧
       (∀ i : Fin k, 0 < w i) ∧
       (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
       (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
         SatisfiesProdLin (N.flow e : ℤ) (x i e) (w i) (pi i e)) ∧
       (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e)) := by rfl

/-- Characterization of `PaperLiteralModPC`. -/
theorem paperLiteralModPC_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) (w : Fin k → ℤ)
    (pi : Fin k → Assignment N.digraph.AdjHom ℤ) (c : Fin k → V → ℤ)
    (d : Fin k → V → ℤ) :
    PaperLiteralModPC N k x w pi c d ↔
      (∀ i : Fin k,
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
        (∀ v : V, Optimization.IsBinary ((c i v : ℤ) : ℝ)) ∧
        (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0) ∧
        (∀ v : V, 1 ≤ d i v) ∧
        (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          d i v ≥ d i u + 1 + ((Fintype.card V : ℤ) - 1) * (x i e - 1)) ∧
        (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) + (∑ v : V, c i v) ≤ 1) ∧
      (∀ i : Fin k, 0 < w i) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e) ∧
      (∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        SatisfiesProdLin (N.flow e : ℤ) (x i e) (w i) (pi i e)) ∧
      (∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), (N.flow e : ℤ) = ∑ i : Fin k, pi i e) := by rfl

end LiteralPaperPredicates

end Papers.arxiv_2209_00042
