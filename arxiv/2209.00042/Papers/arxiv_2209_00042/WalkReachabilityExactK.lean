module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v4),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.WalkReachabilityILP

import Papers.arxiv_2209_00042.WalkDecomposition

/-!
# Exact-`k` Walk-Reachability ILP Models (Remark 8)

Formalizes the exact-`k` variants of repaired Models 3 and 4 from Remark 8 of Dias, Williams, Mumey,
and Tomescu (`arXiv:2209.00042v4`):

1. **Exact-`k` predicates**: `SatisfiesExactRepairedModPW` and `SatisfiesExactRepairedModPWII`,
   imposing unit source out-flow `∑ v, ∑ e : s ⟶ v, x i e = 1` on every component `i : Fin k`.
2. **Flow-conservation bridge**: `unit_balance_iff_flowConservation_and_out_eq_one`, showing that
   non-terminal conservation plus unit source out-flow equals full `s`–`t` unit balance.
3. **Exact-`k` correctness theorems**: `hasExactFDT_iff_exists_exactRepairedModPW` and
   `hasExactFDW_iff_exists_exactRepairedModPWII` for networks with at least one edge.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v4`): Section 3.3 / Remark 8
  (lines 646–661) and Appendices C–D (lines 849–913).
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

section Helpers

private lemma int_cast_isBinary_iff (y : ℤ) :
    Optimization.IsBinary (y : ℝ) ↔ y = 0 ∨ y = 1 := by
  rw [Optimization.isBinary_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (Int.cast_eq_zero.mp h)
    · exact Or.inr (by exact_mod_cast h)
  · rintro (rfl | rfl) <;> simp

private lemma exact_flowDecomposition_of_walk {V : Type*} [Fintype V] [DecidableEq V]
    (N : FlowNetwork V) (k : ℕ)
    (P : ArrowWalk N.digraph.AdjHom N.source N.sink → Prop)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (hw_pos : ∀ i : Fin k, 0 < w i)
    (hwalk : ∀ i : Fin k, ∃ p : ArrowWalk N.digraph.AdjHom N.source N.sink,
      P p ∧ ∀ a : Σ u v : V, N.digraph.AdjHom u v, p.arrows.count a = x i a.2.2)
    (hsum : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
      (N.flow e : ℤ) = ∑ i : Fin k, (x i e : ℤ) * w i) :
    ∃ D : FlowDecomposition N k, ∀ i : Fin k,
      (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink ∧
        ∃ (h1 : (D.walks i).1 = N.source) (h2 : (D.walks i).2.1 = N.sink),
          P (h1 ▸ h2 ▸ (D.walks i).2.2) := by
  classical
  let walks : Fin k → Σ a b : V, ArrowWalk N.digraph.AdjHom a b :=
    fun i ↦ ⟨N.source, N.sink, (hwalk i).choose⟩
  let weights : Fin k → ℕ := fun i ↦ (w i).toNat
  have hw_nat_pos : ∀ i : Fin k, 0 < weights i := fun i ↦ by
    have := hw_pos i; dsimp only [weights]; omega
  have hsum_eq : (∑ i : Fin k, walkAssignment (walks i).2.2 (weights i : ℤ)) = N.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, N.intFlow_apply, hsum e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [walks, weights]
    rw [walkAssignment_eq_count', Int.toNat_of_nonneg (hw_pos i).le,
      (hwalk i).choose_spec.2 ⟨u, v, e⟩]
    ring
  exact ⟨⟨walks, weights, hw_nat_pos, hsum_eq⟩,
    fun i ↦ ⟨rfl, rfl, rfl, rfl, (hwalk i).choose_spec.1⟩⟩

end Helpers

section ExactKModels

/-- Exact-`k` variant of repaired Model 3 ( with
, Remark 8). -/
def SatisfiesExactRepairedModPW {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y pi phi : Fin k → Assignment N.digraph.AdjHom ℤ) : Prop :=
  SatisfiesRepairedModPW N k x w d y pi phi ∧
  ∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) = 1

/-- Definitional equality for `SatisfiesExactRepairedModPW`. -/
theorem satisfiesExactRepairedModPW_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y pi phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesExactRepairedModPW N k x w d y pi phi =
      (SatisfiesRepairedModPW N k x w d y pi phi ∧
        ∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) = 1) := by rfl

/-- Biconditional characterization for `SatisfiesExactRepairedModPW`. -/
theorem satisfiesExactRepairedModPW_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y pi phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesExactRepairedModPW N k x w d y pi phi ↔
      SatisfiesRepairedModPW N k x w d y pi phi ∧
      ∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) = 1 := by rfl

/-- Exact-`k` variant of repaired Model 4 ( with
, Remark 8). -/
def SatisfiesExactRepairedModPWII {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y : Fin k → Assignment N.digraph.AdjHom ℤ)
    (zeta : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ)
    (varphi : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → Assignment N.digraph.AdjHom ℤ)
    (phi : Fin k → Assignment N.digraph.AdjHom ℤ) : Prop :=
  SatisfiesRepairedModPWII N k x w d y zeta varphi phi ∧
  ∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) = 1

/-- Definitional equality for `SatisfiesExactRepairedModPWII`. -/
theorem satisfiesExactRepairedModPWII_def {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y : Fin k → Assignment N.digraph.AdjHom ℤ)
    (zeta : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ)
    (varphi : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → Assignment N.digraph.AdjHom ℤ)
    (phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesExactRepairedModPWII N k x w d y zeta varphi phi =
      (SatisfiesRepairedModPWII N k x w d y zeta varphi phi ∧
        ∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) = 1) := by rfl

/-- Biconditional characterization for `SatisfiesExactRepairedModPWII`. -/
theorem satisfiesExactRepairedModPWII_iff {V : Type*} [Fintype V] (N : FlowNetwork V) (k : ℕ)
    (x : Fin k → Assignment N.digraph.AdjHom ℕ) (w : Fin k → ℤ) (d : Fin k → V → ℕ)
    (y : Fin k → Assignment N.digraph.AdjHom ℤ)
    (zeta : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ)
    (varphi : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → Assignment N.digraph.AdjHom ℤ)
    (phi : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesExactRepairedModPWII N k x w d y zeta varphi phi ↔
      SatisfiesRepairedModPWII N k x w d y zeta varphi phi ∧
      ∀ i : Fin k, (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) = 1 := by rfl

/-- Equivalence between exact unit-balance flow conservation and non-terminal conservation
paired with unit out-flow
at `N.source`. -/
theorem unit_balance_iff_flowConservation_and_out_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (N : FlowNetwork V) (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v))
    (x : Assignment N.digraph.AdjHom ℕ) :
    (∀ v : V, excessAt (fun ⦃u w : V⦄ (e : N.digraph.AdjHom u w) ↦ (x e : ℤ)) v =
      (if v = N.source then -1 else 0) + (if v = N.sink then 1 else 0)) ↔
    (∀ v : V, v ≠ N.source → v ≠ N.sink →
      excessAt (fun ⦃u w : V⦄ (e : N.digraph.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
    (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x e : ℤ)) = 1 := by
  have hst := N.source_ne_sink_of_nonempty_edge hedge
  let f : Assignment N.digraph.AdjHom ℤ := fun ⦃u w⦄ e ↦ (x e : ℤ)
  constructor
  · intro hbal
    refine ⟨fun v hvs hvt ↦ by simpa [hvs, hvt] using hbal v, ?_⟩
    have hs := hbal N.source
    rw [excessAt_isSource N.isSource_source] at hs
    simp only [hst, ↓reduceIte, add_zero] at hs
    omega
  · rintro ⟨hcons, hout⟩ v
    have hfs : excessAt f N.source = -1 := by
      rw [excessAt_isSource N.isSource_source]
      exact neg_eq_iff_eq_neg.mpr (by simpa [f] using hout)
    have hft : excessAt f N.sink = 1 := by
      rw [excessAt_sink_eq_neg_source hst f hcons, hfs]
      norm_num
    by_cases hvs : v = N.source
    · subst hvs; simp [f, hfs, hst]
    · by_cases hvt : v = N.sink
      · subst hvt; simp [f, hft, hst.symm]
      · simp [hcons v hvs hvt, hvs, hvt]

/-- Exact-`k` correctness of repaired Model 3 (Remark 8, ):
assuming at least one edge exists, `HasExactFDT N k` holds if and only if
`SatisfiesExactRepairedModPW N k` is feasible. -/
theorem hasExactFDT_iff_exists_exactRepairedModPW {V : Type*} [Fintype V] (N : FlowNetwork V)
    (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)) (k : ℕ) :
    HasExactFDT N k ↔ ∃ x w d y pi phi, SatisfiesExactRepairedModPW N k x w d y pi phi := by
  classical
  have hst := N.source_ne_sink_of_nonempty_edge hedge
  constructor
  · rintro ⟨D, hD⟩
    let x : Fin k → Assignment N.digraph.AdjHom ℕ := fun i ⦃u v⦄ e ↦
      (D.walks i).2.2.arrows.count ⟨u, v, e⟩
    let w : Fin k → ℤ := fun i ↦ (D.weights i : ℤ)
    let pi : Fin k → Assignment N.digraph.AdjHom ℤ := fun i ⦃u v⦄ e ↦ (x i e : ℤ) * w i
    have hwalk_st : ∀ i : Fin k,
        ∃ pw : ArrowWalk N.digraph.AdjHom N.source N.sink,
          ∀ arr, pw.arrows.count arr = (D.walks i).2.2.arrows.count arr := by
      intro i
      rcases hD i with ⟨hsrc, hdst, _⟩
      rcases hwk : D.walks i with ⟨a, b, pw⟩
      rw [hwk] at hsrc hdst; dsimp only at hsrc hdst; subst hsrc hdst
      exact ⟨pw, fun _ ↦ rfl⟩
    have hx_le1 : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), x i e ≤ 1 := fun i u v e ↦
      List.nodup_iff_count_le_one.mp ((isTrail_iff _).mp (hD i).2.2) ⟨u, v, e⟩
    have hw_pos : ∀ i : Fin k, 0 < w i := fun i ↦ Int.natCast_pos.mpr (D.weights_pos i)
    have hpi_nn : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ pi i e :=
      fun i u v e ↦ mul_nonneg (Int.natCast_nonneg _) (hw_pos i).le
    have hsum_pi : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        (∑ i : Fin k, pi i e) = (N.flow e : ℤ) := by
      intro u v e
      have hDe := congrFun (congrFun (congrFun D.sum_eq u) v) e
      rw [← N.intFlow_apply, ← hDe, assignment_fin_sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [pi, x, w]
      rw [walkAssignment_eq_count']
      ring
    have hprod : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        SatisfiesProdLin (N.maxEdgeFlow : ℤ) (x i e : ℤ) (w i) (pi i e) := by
      intro i u v e
      obtain ⟨pw, hpw⟩ := hwalk_st i
      obtain ⟨⟨u₀, v₀, e₀⟩, he₀⟩ := List.exists_mem_of_ne_nil _ (pw.arrows_ne_nil hst)
      have hcnt1 : 1 ≤ (x i e₀ : ℤ) := by
        dsimp only [x]; rw [← hpw ⟨u₀, v₀, e₀⟩]
        exact Int.ofNat_le.mpr (List.count_pos_iff.mpr he₀)
      have hle_pi : w i ≤ pi i e₀ := le_mul_of_one_le_left (Int.natCast_nonneg _) hcnt1
      have hpi_le_flow : pi i e₀ ≤ (N.flow e₀ : ℤ) := by
        rw [← hsum_pi e₀]
        exact Finset.single_le_sum (fun j _ ↦ hpi_nn j e₀) (Finset.mem_univ i)
      have hw_le : w i ≤ (N.maxEdgeFlow : ℤ) :=
        hle_pi.trans (hpi_le_flow.trans (Int.ofNat_le.mpr (N.le_maxEdgeFlow e₀)))
      have hxbin : Optimization.IsBinary ((x i e : ℤ) : ℝ) := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hx_le1 i e) with h | h <;> simp [h]
      exact (satisfiesProdLin_iff_eq_mul (hpi_nn i e) (hw_pos i).le hw_le).mpr ⟨hxbin, rfl⟩
    have hMin : (0 : ℤ) < Fintype.card (Σ u v : V, N.digraph.AdjHom u v) :=
      Int.natCast_pos.mpr Fintype.card_pos
    have hreach_i : ∀ i : Fin k, ∃ d y phi,
        SatisfiesRepairedWalkReachLin N.digraph N.source N.sink
          (Fintype.card (Σ u v : V, N.digraph.AdjHom u v) : ℤ) (x i) d y phi := by
      intro i
      rw [satisfiesRepairedWalkReachLin_iff_raw N.digraph N.source N.sink _ hMin (x i)
        (sum_in_le_card_edges_of_le_one (x i) (hx_le1 i)),
        satisfiesWalkReachRaw_iff_zero_or_walk hst N.isSource_source N.isSink_sink]
      obtain ⟨pw, hpw⟩ := hwalk_st i
      exact Or.inr ⟨pw, fun ⟨u, v, e⟩ ↦ hpw ⟨u, v, e⟩⟩
    have hout_one : ∀ i : Fin k,
        (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) = 1 := by
      intro i
      obtain ⟨pw, hpw⟩ := hwalk_st i
      have hbal := (exists_arrowWalk_iff_unit_balance_of_reachable (x i)).mp
        ⟨pw, fun ⟨u, v, e⟩ ↦ hpw ⟨u, v, e⟩⟩ |>.1 N.source
      rw [excessAt_isSource N.isSource_source] at hbal
      simp only [hst, ↓reduceIte, add_zero] at hbal
      omega
    refine ⟨x, w, fun i ↦ (hreach_i i).choose, fun i ↦ (hreach_i i).choose_spec.choose, pi,
      fun i ↦ (hreach_i i).choose_spec.choose_spec.choose, ?_⟩
    rw [satisfiesExactRepairedModPW_iff, satisfiesRepairedModPW_iff]
    exact ⟨⟨hx_le1, fun i ↦ (hreach_i i).choose_spec.choose_spec.choose_spec, hw_pos,
      hpi_nn, hprod, hsum_pi⟩, hout_one⟩
  · rintro ⟨x, w, d, y, pi, phi, hsat⟩
    rw [satisfiesExactRepairedModPW_iff, satisfiesRepairedModPW_iff] at hsat
    rcases hsat with ⟨⟨hx_le1, hreach, hw_pos, hpi_nn, hprod, hsum_pi⟩, hout_one⟩
    have hw_le : ∀ i : Fin k, w i ≤ (N.maxEdgeFlow : ℤ) :=
      le_maxEdgeFlow_of_prodLin N k hedge x w pi hpi_nn hprod hsum_pi
    have hpi_eq : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        pi i e = (x i e : ℤ) * w i := fun i u v e ↦
      ((satisfiesProdLin_iff_eq_mul (hpi_nn i e) (hw_pos i).le (hw_le i)).mp (hprod i e)).2
    have hMin : (0 : ℤ) < Fintype.card (Σ u v : V, N.digraph.AdjHom u v) :=
      Int.natCast_pos.mpr Fintype.card_pos
    have hwalk : ∀ i : Fin k, ∃ p : ArrowWalk N.digraph.AdjHom N.source N.sink,
        IsTrail p ∧ ∀ a : Σ u v : V, N.digraph.AdjHom u v, p.arrows.count a = x i a.2.2 := by
      intro i
      have hraw : ∃ d' y', SatisfiesWalkReachRaw N.digraph N.source N.sink (x i) d' y' :=
        (satisfiesRepairedWalkReachLin_iff_raw N.digraph N.source N.sink _ hMin (x i)
          (sum_in_le_card_edges_of_le_one (x i) (hx_le1 i))).mp ⟨d i, y i, phi i, hreach i⟩
      have hout_nat : (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) = 1 := by
        have hcast : ((∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e : ℕ) : ℤ) = 1 := by
          rw [natCast_sum_out_eq]
          exact hout_one i
        exact Int.ofNat.inj hcast
      obtain ⟨p, hp⟩ := (satisfiesWalkReachRaw_iff_walk_of_out_eq_one hst N.isSource_source
        N.isSink_sink (x i) hout_nat).mp hraw
      exact ⟨p, isTrail_of_count_le_one fun a ↦ (hp a).symm ▸ hx_le1 i a.2.2, hp⟩
    have hsum_x : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        (N.flow e : ℤ) = ∑ i : Fin k, (x i e : ℤ) * w i := fun u v e ↦ by
      rw [← hsum_pi e]
      exact Finset.sum_congr rfl fun i _ ↦ hpi_eq i e
    obtain ⟨D, hD⟩ := exact_flowDecomposition_of_walk N k IsTrail x w hw_pos hwalk hsum_x
    refine ⟨D, fun i ↦ ?_⟩
    have hi := hD i
    rcases hwk : D.walks i with ⟨a, b, pw⟩
    rw [hwk] at hi
    rcases hi with ⟨_, _, h1, h2, htr⟩
    dsimp only at h1 h2 htr
    subst h1 h2
    exact ⟨rfl, rfl, by simpa using htr⟩

/-- Exact-`k` correctness of repaired Model 4 (Remark 8, ):
assuming at least one edge exists, `HasExactFDW N k` holds if and only if
`SatisfiesExactRepairedModPWII N k` is feasible. -/
theorem hasExactFDW_iff_exists_exactRepairedModPWII {V : Type*} [Fintype V] (N : FlowNetwork V)
    (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v)) (k : ℕ) :
    HasExactFDW N k ↔
      ∃ x w d y zeta varphi phi, SatisfiesExactRepairedModPWII N k x w d y zeta varphi phi := by
  classical
  have hst := N.source_ne_sink_of_nonempty_edge hedge
  obtain ⟨u₀, v₀, e₀⟩ := hedge
  have htot_pos : (0 : ℤ) < N.totalEdgeFlow :=
    Int.natCast_pos.mpr (lt_of_lt_of_le (N.flow_pos e₀) (N.le_totalEdgeFlow e₀))
  constructor
  · rintro ⟨D, hD⟩
    let x : Fin k → Assignment N.digraph.AdjHom ℕ := fun i ⦃u v⦄ e ↦
      (D.walks i).2.2.arrows.count ⟨u, v, e⟩
    let w : Fin k → ℤ := fun i ↦ (D.weights i : ℤ)
    have hwalk_st : ∀ i : Fin k,
        ∃ pw : ArrowWalk N.digraph.AdjHom N.source N.sink,
          ∀ arr, pw.arrows.count arr = (D.walks i).2.2.arrows.count arr := by
      intro i
      rcases hD i with ⟨hsrc, hdst⟩
      rcases hwk : D.walks i with ⟨a, b, pw⟩
      rw [hwk] at hsrc hdst; dsimp only at hsrc hdst; subst hsrc hdst
      exact ⟨pw, fun _ ↦ rfl⟩
    have hw_pos : ∀ i : Fin k, 0 < w i := fun i ↦ Int.natCast_pos.mpr (D.weights_pos i)
    have hsum_xw : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        (N.flow e : ℤ) = ∑ i : Fin k, (x i e : ℤ) * w i := by
      intro u v e
      have hDe := congrFun (congrFun (congrFun D.sum_eq u) v) e
      rw [← N.intFlow_apply, ← hDe, assignment_fin_sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [x, w]
      rw [walkAssignment_eq_count']
      ring
    have hw_bit : ∀ i : Fin k,
        ∃ b : Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ,
          (∀ j, Optimization.IsBinary (b j : ℝ)) ∧
          w i = ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * b j := by
      intro i
      obtain ⟨pw, hpw⟩ := hwalk_st i
      obtain ⟨⟨a, b, e₁⟩, he₁⟩ := List.exists_mem_of_ne_nil _ (pw.arrows_ne_nil hst)
      have hcnt1 : 1 ≤ (x i e₁ : ℤ) := by
        dsimp only [x]; rw [← hpw ⟨a, b, e₁⟩]
        exact Int.ofNat_le.mpr (List.count_pos_iff.mpr he₁)
      have hle_mul : w i ≤ (x i e₁ : ℤ) * w i := le_mul_of_one_le_left (Int.natCast_nonneg _) hcnt1
      have hle_sum : (x i e₁ : ℤ) * w i ≤ (N.flow e₁ : ℤ) := by
        rw [hsum_xw e₁]
        exact Finset.single_le_sum
          (fun l _ ↦ mul_nonneg (Int.natCast_nonneg _) (hw_pos l).le) (Finset.mem_univ i)
      have hw_le : w i ≤ (N.maxEdgeFlow : ℤ) :=
        hle_mul.trans (hle_sum.trans (Int.ofNat_le.mpr (N.le_maxEdgeFlow e₁)))
      obtain ⟨b, _, hb_bin, hb_eq, _⟩ := (exists_pow2_prod_linearization (w i) 1
        (N.maxEdgeFlow : ℤ) 1 (w i) (hw_pos i).le hw_le zero_le_one le_rfl).mpr
        (mul_one _).symm
      exact ⟨b, hb_bin, hb_eq⟩
    let zeta : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → ℤ := fun i ↦ (hw_bit i).choose
    let varphi : Fin k → Fin (Nat.log 2 N.maxEdgeFlow + 1) → Assignment N.digraph.AdjHom ℤ :=
      fun i j ⦃u v⦄ e ↦ zeta i j * (x i e : ℤ)
    have hzeta_bin : ∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
        Optimization.IsBinary ((zeta i j : ℤ) : ℝ) := fun i ↦ (hw_bit i).choose_spec.1
    have hw_eq : ∀ i : Fin k,
        w i = ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * zeta i j :=
      fun i ↦ (hw_bit i).choose_spec.2
    have hx_le_flow : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        (x i e : ℤ) ≤ (N.flow e : ℤ) := fun i u v e ↦
      (le_mul_of_one_le_right (Int.natCast_nonneg _) (hw_pos i)).trans
        ((Finset.single_le_sum (f := fun l ↦ (x l e : ℤ) * w l)
          (fun l _ ↦ mul_nonneg (Int.natCast_nonneg _) (hw_pos l).le)
          (Finset.mem_univ i)).trans (hsum_xw e).symm.le)
    have hvarphi_nn : ∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
        ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), 0 ≤ varphi i j e := fun i j u v e ↦ by
      have hznn : 0 ≤ zeta i j := by
        rcases (int_cast_isBinary_iff (zeta i j)).mp (hzeta_bin i j) with h0 | h1 <;> omega
      exact mul_nonneg hznn (Int.natCast_nonneg _)
    have hvarphi_prod : ∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
        ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
          SatisfiesProdLin (N.flow e : ℤ) (zeta i j) (x i e : ℤ) (varphi i j e) :=
      fun i j u v e ↦ (satisfiesProdLin_iff_eq_mul (hvarphi_nn i j e) (Int.natCast_nonneg _)
        (hx_le_flow i e)).mpr ⟨hzeta_bin i j, rfl⟩
    have hflow_sum : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        (N.flow e : ℤ) =
          ∑ i : Fin k, ∑ j : Fin (Nat.log 2 N.maxEdgeFlow + 1), (2 : ℤ) ^ j.1 * varphi i j e :=
      fun u v e ↦ by
        rw [hsum_xw e]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm (x i e : ℤ) (w i), hw_eq i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [varphi]; ring
    have hreach_i : ∀ i : Fin k, ∃ d y phi,
        SatisfiesRepairedWalkReachLin N.digraph N.source N.sink
          (N.totalEdgeFlow : ℤ) (x i) d y phi := by
      intro i
      rw [satisfiesRepairedWalkReachLin_iff_raw N.digraph N.source N.sink _ htot_pos (x i)
        (sum_in_le_totalEdgeFlow N (x i) (hx_le_flow i)),
        satisfiesWalkReachRaw_iff_zero_or_walk hst N.isSource_source N.isSink_sink]
      obtain ⟨pw, hpw⟩ := hwalk_st i
      exact Or.inr ⟨pw, fun ⟨u, v, e⟩ ↦ hpw ⟨u, v, e⟩⟩
    have hout_one : ∀ i : Fin k,
        (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, (x i e : ℤ)) = 1 := by
      intro i
      obtain ⟨pw, hpw⟩ := hwalk_st i
      have hbal := (exists_arrowWalk_iff_unit_balance_of_reachable (x i)).mp
        ⟨pw, fun ⟨u, v, e⟩ ↦ hpw ⟨u, v, e⟩⟩ |>.1 N.source
      rw [excessAt_isSource N.isSource_source] at hbal
      simp only [hst, ↓reduceIte, add_zero] at hbal
      omega
    refine ⟨x, w, fun i ↦ (hreach_i i).choose, fun i ↦ (hreach_i i).choose_spec.choose,
      zeta, varphi, fun i ↦ (hreach_i i).choose_spec.choose_spec.choose, ?_⟩
    rw [satisfiesExactRepairedModPWII_iff, satisfiesRepairedModPWII_iff]
    exact ⟨⟨fun i ↦ (hreach_i i).choose_spec.choose_spec.choose_spec, hw_pos, hw_eq,
      hzeta_bin, hvarphi_nn, hvarphi_prod, hflow_sum⟩, hout_one⟩
  · rintro ⟨x, w, d, y, zeta, varphi, phi, hsat⟩
    rw [satisfiesExactRepairedModPWII_iff, satisfiesRepairedModPWII_iff] at hsat
    rcases hsat with ⟨⟨hreach, hw_pos, hw_eq, _, hvarphi_nn, hvarphi_prod, hflow_sum⟩, hout_one⟩
    have hx_le_flow : ∀ i : Fin k, ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        (x i e : ℤ) ≤ (N.flow e : ℤ) := by
      intro i u v e
      let j0 : Fin (Nat.log 2 N.maxEdgeFlow + 1) := ⟨0, Nat.succ_pos _⟩
      rcases (satisfiesProdLin_iff _ _ _ _).mp (hvarphi_prod i j0 e) with ⟨hzbin, h1, _, h3⟩
      have hvp0 := hvarphi_nn i j0 e
      rcases (int_cast_isBinary_iff (zeta i j0)).mp hzbin with hz0 | hz1
      · rw [hz0] at h1 h3; omega
      · rw [hz1] at h1 h3; omega
    have hvarphi_eq : ∀ i : Fin k, ∀ j : Fin (Nat.log 2 N.maxEdgeFlow + 1),
        ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v), varphi i j e = zeta i j * (x i e : ℤ) :=
      fun i j u v e ↦ ((satisfiesProdLin_iff_eq_mul (hvarphi_nn i j e) (Int.natCast_nonneg _)
        (hx_le_flow i e)).mp (hvarphi_prod i j e)).2
    have hsum_x : ∀ ⦃u v : V⦄ (e : N.digraph.AdjHom u v),
        (N.flow e : ℤ) = ∑ i : Fin k, (x i e : ℤ) * w i := fun u v e ↦ by
      rw [hflow_sum e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm (x i e : ℤ) (w i), hw_eq i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hvarphi_eq i j e]; ring
    have hwalk : ∀ i : Fin k, ∃ p : ArrowWalk N.digraph.AdjHom N.source N.sink,
        True ∧ ∀ a : Σ u v : V, N.digraph.AdjHom u v, p.arrows.count a = x i a.2.2 := by
      intro i
      have hraw : ∃ d' y', SatisfiesWalkReachRaw N.digraph N.source N.sink (x i) d' y' :=
        (satisfiesRepairedWalkReachLin_iff_raw N.digraph N.source N.sink _ htot_pos (x i)
          (sum_in_le_totalEdgeFlow N (x i) (hx_le_flow i))).mp ⟨d i, y i, phi i, hreach i⟩
      have hout_nat : (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e) = 1 := by
        have hcast : ((∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e : ℕ) : ℤ) = 1 := by
          rw [natCast_sum_out_eq]
          exact hout_one i
        exact Int.ofNat.inj hcast
      obtain ⟨p, hp⟩ := (satisfiesWalkReachRaw_iff_walk_of_out_eq_one hst N.isSource_source
        N.isSink_sink (x i) hout_nat).mp hraw
      exact ⟨p, trivial, hp⟩
    obtain ⟨D, hD⟩ := exact_flowDecomposition_of_walk N k (fun _ ↦ True) x w hw_pos hwalk hsum_x
    exact ⟨D, fun i ↦ ⟨(hD i).1, (hD i).2.1⟩⟩

end ExactKModels

end Papers.arxiv_2209_00042
