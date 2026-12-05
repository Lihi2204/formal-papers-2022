module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2207_04321.Defs
public import Papers.arxiv_2207_04321.PolyTimeConnectivity

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Finset.Card

/-!
# Hamiltonian Cycle Equivalence and NP-Completeness of Min-SBSS

This module formalizes the Introduction claims (`main.tex:203`) of Raed Jaberi,
*Minimum strongly biconnected spanning directed subgraph problem* (`arXiv:2207.04321`):

1. A directed graph on `n ≥ 2` vertices has a strongly biconnected spanning subgraph with `n` arcs
   if and only if it has a directed Hamiltonian cycle.
2. Consequently, the decision version of the minimum strongly biconnected spanning directed
   subgraph problem (`SBSSDecision`) is NP-complete, proved via polynomial-time many-one reduction
   from `Cslib.Complexity.DirHamCycle`.

## Main definitions

- `HasDirHamCycle`: existence of a directed Hamiltonian cycle on a finite `Digraph V`.
- `SBSSDecision`: the Min-SBSS decision language `{(G, k) | ...}`.
- `dirHamCycleToSBSS`: polynomial-time many-one reduction from `DirHamCycle` to `SBSSDecision`.

## Main results

- `exists_sbss_arcCount_eq_card_iff_hasDirHamCycle`: `n`-arc SBSS ↔ directed Hamiltonian cycle.
- `sbssDecision_mem_NP`, `polyTimeReducible_dirHamCycle_sbssDecision`,
  `sbssDecision_npHard`, `sbssDecision_npComplete`.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Directed Hamiltonian Cycles and `n`-Arc Strongly Biconnected Subgraphs -/

section HamiltonianEquiv

variable {V : Type*} [Fintype V]

/-- A finite directed graph `G` has a directed Hamiltonian cycle if its vertices can be cyclically
ordered `e : Fin n ≃ V` with an arc from `e i` to `e ((i + 1) mod n)` for every `i`. -/
def HasDirHamCycle (G : Digraph V) : Prop :=
  ∃ e : Fin (Fintype.card V) ≃ V,
    ∀ i : Fin (Fintype.card V),
      G.Adj (e i) (e ⟨(i.val + 1) % Fintype.card V,
        Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨e i⟩)⟩)

/-- Helper: cyclic successor on `Fin n` (for `0 < n`). -/
private def finSuccMod {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

private theorem finSuccMod_iterate {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin n) :
    ((finSuccMod hn)^[k] i).val = (i.val + k) % n := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [finSuccMod]
    rw [Nat.mod_add_mod, show i.val + 1 + k = i.val + (k + 1) by omega]

/-- A directed Hamiltonian cycle yields a strongly biconnected spanning subgraph with `n` arcs. -/
theorem exists_sbss_arcCount_eq_card_of_hasDirHamCycle {G : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hham : HasDirHamCycle G) :
    ∃ H : Digraph V, H ≤ G ∧ IsStronglyBiconnected H ∧ arcCount H = Fintype.card V := by
  classical
  set n := Fintype.card V
  have hn : 0 < n := by omega
  obtain ⟨e, he⟩ := hham
  let H : Digraph V := ⟨fun u v => e.symm v = finSuccMod hn (e.symm u)⟩
  have hle : H ≤ G := by
    intro u v huv
    have hv : v = e (finSuccMod hn (e.symm u)) := by
      have := congrArg e huv
      simpa using this
    rw [hv]
    simpa [finSuccMod] using he (e.symm u)
  have hreach_step : ∀ (i : Fin n) (k : ℕ),
      Relation.ReflTransGen H.Adj (e i) (e ((finSuccMod hn)^[k] i)) := by
    intro i k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ih.tail ?_
      change e.symm (e (finSuccMod hn ((finSuccMod hn)^[k] i))) =
        finSuccMod hn (e.symm (e ((finSuccMod hn)^[k] i)))
      simp
  have hsc : IsStronglyConnected H := by
    rw [isStronglyConnected_iff]
    intro u v
    let i := e.symm u
    let j := e.symm v
    let k := (j.val + n - i.val) % n
    have hk : ((finSuccMod hn)^[k] i) = j := by
      apply Fin.ext
      rw [finSuccMod_iterate]
      have hi : i.val < n := i.isLt
      have hj : j.val < n := j.isLt
      have h1 : (i.val + (j.val + n - i.val) % n) % n = (i.val + (j.val + n - i.val)) % n :=
        Nat.add_mod_mod _ _ _
      rw [h1]
      have h2 : i.val + (j.val + n - i.val) = j.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hr := hreach_step i k
    rw [hk, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hr
    exact hr
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  have hbic : IsBiconnected (underlyingGraph H) := by
    rw [isBiconnected_iff]
    refine ⟨hsc.connected_underlyingGraph, fun c hc => ?_⟩
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
    obtain ⟨u, w, huc, hwc, -, hall⟩ := hc
    let ic := e.symm c
    let base : Fin n := finSuccMod hn ic
    have hwalk_avoid : ∀ d : ℕ, d < n - 1 →
        ∃ p : (underlyingGraph H).Walk (e base) (e ((finSuccMod hn)^[d] base)),
          c ∉ p.support := by
      intro d hd
      induction d with
      | zero =>
        refine ⟨.nil, ?_⟩
        simp only [Function.iterate_zero_apply, SimpleGraph.Walk.support_nil, List.mem_singleton]
        intro hEq
        have hidx : ic = base := by
          have := congrArg e.symm hEq
          simpa [ic] using this
        have hval : ic.val = (ic.val + 1) % n := congrArg Fin.val hidx
        have hic := ic.isLt
        by_cases hlt : ic.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have : ic.val + 1 = n := by omega
          rw [this, Nat.mod_self] at hval; omega
      | succ d ih =>
        obtain ⟨p, hp⟩ := ih (by omega)
        let x := (finSuccMod hn)^[d] base
        let y := finSuccMod hn x
        have hxy_ne : e x ≠ e y := by
          intro hEq
          have hxy : x = y := e.injective hEq
          have hval : x.val = (x.val + 1) % n := congrArg Fin.val hxy
          have hx := x.isLt
          by_cases hlt : x.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · have : x.val + 1 = n := by omega
            rw [this, Nat.mod_self] at hval; omega
        have hxy_adj : (underlyingGraph H).Adj (e x) (e y) := by
          rw [underlyingGraph_adj]
          refine ⟨hxy_ne, Or.inl ?_⟩
          change e.symm (e y) = finSuccMod hn (e.symm (e x))
          simp [y]
        have hyc : e y ≠ c := by
          intro hEq
          have hy_ic : y = ic := by
            have := congrArg e.symm hEq
            simpa [ic] using this
          have hval : (ic.val + (d + 2)) % n = ic.val := by
            have hy_val : y.val = (base.val + (d + 1)) % n := by
              have := finSuccMod_iterate hn (d + 1) base
              rw [Function.iterate_succ_apply'] at this
              exact this
            have hb_val : base.val = (ic.val + 1) % n := rfl
            rw [hb_val] at hy_val
            have hmod : ((ic.val + 1) % n + (d + 1)) % n = (ic.val + (d + 2)) % n := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show ic.val + 1 + (d + 1) = ic.val + (d + 2) by omega]
            rw [hmod] at hy_val
            rw [← hy_val, hy_ic]
          have hic := ic.isLt
          by_cases hlt : ic.val + (d + 2) < n
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · have hlt2 : ic.val + (d + 2) - n < n := by omega
            have hmod2 : (ic.val + (d + 2)) % n = ic.val + (d + 2) - n := by
              have hsplit : ic.val + (d + 2) = (ic.val + (d + 2) - n) + n := by omega
              conv_lhs => rw [hsplit]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod2] at hval; omega
        rw [Function.iterate_succ_apply']
        refine ⟨p.concat hxy_adj, ?_⟩
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
        push Not
        exact ⟨hp, hyc.symm⟩
    have hreach_from_base : ∀ z : V, z ≠ c →
        ∃ p : (underlyingGraph H).Walk (e base) z, c ∉ p.support := by
      intro z hzc
      let iz := e.symm z
      have hiz_ne : iz ≠ ic := fun h => hzc (by simpa [iz, ic] using congrArg e h)
      let d := (iz.val + n - (ic.val + 1) % n) % n
      have hd_lt : d < n - 1 := by
        have hne_last : d ≠ n - 1 := by
          intro hlast
          have hiz_val := iz.isLt
          have hic_val := ic.isLt
          have hmod_eq : (base.val + d) % n = iz.val := by
            have hb : base.val = (ic.val + 1) % n := rfl
            rw [hb]
            dsimp [d]
            rw [Nat.add_mod_mod]
            have hbm : (ic.val + 1) % n < n := Nat.mod_lt _ hn
            have h2 : (ic.val + 1) % n + (iz.val + n - (ic.val + 1) % n) = iz.val + n := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hiz_val]
          have hlast_eq : (base.val + (n - 1)) % n = ic.val := by
            have hb : base.val = (ic.val + 1) % n := rfl
            rw [hb, Nat.mod_add_mod]
            have h2 : ic.val + 1 + (n - 1) = ic.val + n := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hic_val]
          rw [hlast, hlast_eq] at hmod_eq
          exact hiz_ne (Fin.ext hmod_eq.symm)
        have hd_n : d < n := Nat.mod_lt _ hn
        omega
      have htarget : (finSuccMod hn)^[d] base = iz := by
        apply Fin.ext
        rw [finSuccMod_iterate]
        have hb : base.val = (ic.val + 1) % n := rfl
        have hbm : (ic.val + 1) % n < n := Nat.mod_lt _ hn
        have hiz_val := iz.isLt
        rw [hb]
        dsimp [d]
        rw [Nat.add_mod_mod]
        have h2 : (ic.val + 1) % n + (iz.val + n - (ic.val + 1) % n) = iz.val + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hiz_val]
      obtain ⟨p, hp⟩ := hwalk_avoid d hd_lt
      refine ⟨p.copy rfl (by rw [htarget, Equiv.apply_symm_apply]), ?_⟩
      simpa [SimpleGraph.Walk.support_copy] using hp
    obtain ⟨pu, hpu⟩ := hreach_from_base u huc
    obtain ⟨pw, hpw⟩ := hreach_from_base w hwc
    have hmem := hall (pu.reverse.append pw)
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hmem
    rcases hmem with h1 | h2
    · exact hpu h1
    · exact hpw h2
  have hcount : arcCount H = n := by
    calc arcCount H = (Finset.univ.filter fun e : V × V => H.Adj e.1 e.2).card :=
          arcCount_eq_card_filter H
      _ = (Finset.univ : Finset (Fin n)).card := by
          refine Finset.card_bij (fun (p : V × V) _ => e.symm p.1) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ hfst
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            have h1 : p₁.1 = p₂.1 := e.symm.injective hfst
            have h2 : p₁.2 = p₂.2 := e.symm.injective (hp₁.trans (by rw [h1]; exact hp₂.symm))
            exact Prod.ext h1 h2
          · intro i _
            refine ⟨(e i, e (finSuccMod hn i)), ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change e.symm (e (finSuccMod hn i)) = finSuccMod hn (e.symm (e i))
            simp
      _ = n := by simp
  exact ⟨H, hle, isStronglyBiconnected_iff.mpr ⟨hsc, hbic⟩, hcount⟩

/-- A strongly connected digraph on `n ≥ 2` vertices with exactly `n` arcs has a directed
Hamiltonian cycle. -/
theorem hasDirHamCycle_of_isStronglyConnected_arcCount_eq {H : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hH : IsStronglyConnected H)
    (hcount : arcCount H = Fintype.card V) : HasDirHamCycle H := by
  classical
  set n := Fintype.card V
  have hn : 0 < n := by omega
  have hpos_out : ∀ u : V, 1 ≤ (Finset.univ.filter fun v : V => H.Adj u v).card := by
    intro u
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hwu⟩ := exists_ne u
    cases hH.reachable u w using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hwu rfl).elim
    | @head _ v huv _ _ =>
      exact Finset.card_pos.mpr ⟨v, by simp [huv]⟩
  have hsum_out : ∑ u : V, (Finset.univ.filter fun v : V => H.Adj u v).card = n := by
    rw [← hcount, arcCount_eq_card_filter]
    have h1 : ∀ u : V, (Finset.univ.filter fun v : V => H.Adj u v).card =
        ∑ v : V, if H.Adj u v then (1 : ℕ) else 0 := fun u => Finset.card_filter _ _
    simp_rw [h1]
    rw [← Fintype.sum_prod_type (f := fun p : V × V => if H.Adj p.1 p.2 then (1 : ℕ) else 0)]
    exact (Finset.card_filter _ _).symm
  have hout_one : ∀ u : V, (Finset.univ.filter fun v : V => H.Adj u v).card = 1 := by
    have hle : ∀ u ∈ (Finset.univ : Finset V),
        1 ≤ (Finset.univ.filter fun v : V => H.Adj u v).card := fun u _ => hpos_out u
    have hsum_eq : ∑ u : V, (Finset.univ.filter fun v : V => H.Adj u v).card =
        ∑ _u : V, (1 : ℕ) := by
      simpa using hsum_out
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq.symm
    exact fun u => (hall u (Finset.mem_univ u)).symm
  have hex_uniq : ∀ u : V, ∃! v : V, H.Adj u v := by
    intro u
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hout_one u)
    refine ⟨v, ?_, ?_⟩
    · have hv_mem : v ∈ Finset.univ.filter fun w : V => H.Adj u w := by
        rw [hv]; exact Finset.mem_singleton_self v
      exact (Finset.mem_filter.mp hv_mem).2
    · intro w hw
      have hw_mem : w ∈ Finset.univ.filter fun z : V => H.Adj u z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      rw [hv, Finset.mem_singleton] at hw_mem
      exact hw_mem
  let f : V → V := fun u => (hex_uniq u).choose
  have hf_adj : ∀ u v : V, H.Adj u v ↔ v = f u := fun u v =>
    ⟨fun h => (hex_uniq u).choose_spec.2 v h, fun h => h ▸ (hex_uniq u).choose_spec.1⟩
  have hreach_iter : ∀ u v : V, Relation.ReflTransGen H.Adj u v ↔ ∃ k : ℕ, f^[k] u = v := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact ⟨0, rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨k, rfl⟩ := ih
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply', (hf_adj _ _).mp hbc]
    · rintro ⟨k, rfl⟩
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.tail ((hf_adj _ _).mpr rfl)
  have hf_surj : Function.Surjective f := by
    intro w
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, huw⟩ := exists_ne w
    cases hH.reachable u w with
    | refl => exact (huw rfl).elim
    | @tail b _ _ hbw => exact ⟨b, ((hf_adj b w).mp hbw).symm⟩
  have hf_inj : Function.Injective f := Finite.injective_iff_surjective.mpr hf_surj
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hn
  have hex_pos : ∃ k : ℕ, 0 < k ∧ f^[k] v₀ = v₀ := by
    obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] v₀)
    wlog hlt : a < b generalizing a b
    · exact this b a hne.symm hab.symm (by omega)
    refine ⟨b - a, by omega, ?_⟩
    have hcomp : f^[a] (f^[b - a] v₀) = f^[a] v₀ := by
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
      exact hab.symm
    exact (hf_inj.iterate a) hcomp
  let m := Nat.find hex_pos
  have hm_pos : 0 < m := (Nat.find_spec hex_pos).1
  have hm_eq : f^[m] v₀ = v₀ := (Nat.find_spec hex_pos).2
  have hm_min : ∀ k : ℕ, 0 < k → k < m → f^[k] v₀ ≠ v₀ :=
    fun k hpos hlt heq => Nat.find_min hex_pos hlt ⟨hpos, heq⟩
  have hmod_iter : ∀ k : ℕ, f^[k] v₀ = f^[k % m] v₀ := by
    intro k
    have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
    suffices ∀ q : ℕ, f^[m * q] v₀ = v₀ by rw [this]
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hm_eq, ih]
  have hg_inj : Function.Injective (fun i : Fin m => f^[i.val] v₀) := by
    intro i j hij
    apply Fin.ext
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this (i := j) (j := i) hij.symm (Ne.symm hne) (by omega)
    have hcomp : f^[i.val] (f^[j.val - i.val] v₀) = f^[i.val] v₀ := by
      rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega]
      exact hij.symm
    exact hm_min (j.val - i.val) (by omega) (by omega) ((hf_inj.iterate i.val) hcomp)
  have hg_surj : Function.Surjective (fun i : Fin m => f^[i.val] v₀) := by
    intro w
    obtain ⟨k, hk⟩ := (hreach_iter v₀ w).mp (hH.reachable v₀ w)
    exact ⟨⟨k % m, Nat.mod_lt _ hm_pos⟩, (hmod_iter k).symm.trans hk⟩
  let g : Fin m ≃ V := Equiv.ofBijective (fun i : Fin m => f^[i.val] v₀) ⟨hg_inj, hg_surj⟩
  have hmn : m = n := by
    have := Fintype.card_congr g
    simpa [n] using this
  let e : Fin n ≃ V := (finCongr hmn.symm).trans g
  refine ⟨e, fun i => ?_⟩
  rw [hf_adj]
  change f^[(i.val + 1) % n] v₀ = f (f^[i.val] v₀)
  rw [← hmn, ← hmod_iter (i.val + 1), Function.iterate_succ_apply']

/-- **Introduction equivalence (`main.tex:203`)**: A directed graph `G` on `n ≥ 2` vertices has a
strongly biconnected spanning subgraph with `n` arcs if and only if `G` has a directed
Hamiltonian cycle. -/
theorem exists_sbss_arcCount_eq_card_iff_hasDirHamCycle {G : Digraph V}
    (hcard : 2 ≤ Fintype.card V) :
    (∃ H : Digraph V, H ≤ G ∧ IsStronglyBiconnected H ∧ arcCount H = Fintype.card V) ↔
      HasDirHamCycle G := by
  constructor
  · rintro ⟨H, hle, hH, hcount⟩
    obtain ⟨e, he⟩ := hasDirHamCycle_of_isStronglyConnected_arcCount_eq hcard
      hH.isStronglyConnected hcount
    exact ⟨e, fun i => hle (he i)⟩
  · exact exists_sbss_arcCount_eq_card_of_hasDirHamCycle hcard

end HamiltonianEquiv

/-! ### 2. NP-Completeness of Minimum Strongly Biconnected Spanning Subgraph -/

section NPCompleteness

/-- Decision language for the minimum strongly biconnected spanning directed subgraph problem:
pairs `(G, k)` where `G` is a strongly biconnected digraph on at least `2` vertices admitting a
strongly biconnected spanning subgraph with at most `k` arcs. -/
def SBSSDecision : Set (Cslib.Complexity.Graph × ℕ) :=
  {x | 2 ≤ x.1.distinctVertices.length ∧
       IsStronglyBiconnected (toFinDigraph x.1) ∧
       optSBSS (toFinDigraph x.1) ≤ x.2}

/-- Valid loopless candidate arcs of `G` with both endpoints in `G.distinctVertices`. -/
private def validArcs (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e =>
    e.1 != e.2 && decide (e.1 ∈ G.distinctVertices) && decide (e.2 ∈ G.distinctVertices)

private theorem computableInPolyTime_validArcs :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => validArcs x.1)
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
  unfold validArcs
  refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
  have hne : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ) => p.2.1 != p.2.2)
      (encPair (encPair encGraph encNat) (encPair encNat encNat)) encBool :=
    ComputableInPolyTime.bne (by fun_prop) (by fun_prop)
  have hm1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ) => decide (p.2.1 ∈ p.1.1.distinctVertices))
      (encPair (encPair encGraph encNat) (encPair encNat encNat)) encBool :=
    ComputableInPolyTime.decide_mem
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
      (by fun_prop)
  have hm2 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ) => decide (p.2.2 ∈ p.1.1.distinctVertices))
      (encPair (encPair encGraph encNat) (encPair encNat encNat)) encBool :=
    ComputableInPolyTime.decide_mem
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
      (by fun_prop)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne hm1) hm2

/-- NP membership: `SBSSDecision ∈ NP (encPair encGraph encNat)`. -/
theorem sbssDecision_mem_NP : SBSSDecision ∈ NP (encPair encGraph encNat) := by
  let check : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) → Bool := fun p =>
    decide (2 ≤ p.1.1.distinctVertices.length) &&
      decide (p.2.length ≤ p.1.2) &&
      isStronglyBiconnectedBool ⟨p.1.1.vertices, p.2⟩
  let P : (Cslib.Complexity.Graph × ℕ) → Finset (ℕ × ℕ) → Prop := fun x S =>
    2 ≤ x.1.distinctVertices.length ∧ S.card ≤ x.2 ∧
      IsStronglyBiconnected (toFinDigraph ⟨x.1.vertices, S.toList⟩)
  have hcheck_pt : ComputableInPolyTime check
      (encWithEntries (encPair encGraph encNat) (encPair encNat encNat)) encBool := by
    unfold check
    have hlenV : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) => p.1.1.distinctVertices.length)
        (encWithEntries (encPair encGraph encNat) (encPair encNat encNat)) encUnary :=
      (ComputableInPolyTime.length_list encNat).comp
        (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
    have h2 : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) =>
          decide (2 ≤ p.1.1.distinctVertices.length))
        (encWithEntries (encPair encGraph encNat) (encPair encNat encNat)) encBool := by
      have hbin := ComputableInPolyTime.unary_to_binary.comp hlenV
      have hlt := ComputableInPolyTime.binary_lt' hbin (ComputableInPolyTime.const 2)
      have hnot := ComputableInPolyTime.bool_not.comp' hlt
      convert hnot using 1
      funext p
      by_cases hlt' : p.1.1.distinctVertices.length < 2
      · simp [hlt', show ¬2 ≤ p.1.1.distinctVertices.length by omega]
      · simp [hlt', show 2 ≤ p.1.1.distinctVertices.length by omega]
    have hlenE : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) => p.2.length)
        (encWithEntries (encPair encGraph encNat) (encPair encNat encNat)) encUnary :=
      (ComputableInPolyTime.length_list (encPair encNat encNat)).comp (by fun_prop)
    have hle_k : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) => decide (p.2.length ≤ p.1.2))
        (encWithEntries (encPair encGraph encNat) (encPair encNat encNat)) encBool := by
      have hbin := ComputableInPolyTime.unary_to_binary.comp hlenE
      have hk : ComputableInPolyTime
          (fun p : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) => p.1.2)
          (encWithEntries (encPair encGraph encNat) (encPair encNat encNat)) encNat := by
        fun_prop
      have hlt := ComputableInPolyTime.binary_lt' hk hbin
      have hnot := ComputableInPolyTime.bool_not.comp' hlt
      convert hnot using 1
      funext p
      by_cases hlt' : p.1.2 < p.2.length
      · simp [hlt', show ¬p.2.length ≤ p.1.2 by omega]
      · simp [hlt', show p.2.length ≤ p.1.2 by omega]
    have hsb : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) =>
          isStronglyBiconnectedBool ⟨p.1.1.vertices, p.2⟩)
        (encWithEntries (encPair encGraph encNat) (encPair encNat encNat)) encBool :=
      computableInPolyTime_isStronglyBiconnectedBool.comp (by fun_prop)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h2 hle_k) hsb
  have hP_iff : ∀ (x : Cslib.Complexity.Graph × ℕ) (l : List (ℕ × ℕ)),
      l.Nodup → (∀ e ∈ l, e ∈ validArcs x.1) → (check (x, l) = true ↔ P x l.toFinset) := by
    intro x l hnd _
    have hperm :
        toFinDigraph ⟨x.1.vertices, l⟩ = toFinDigraph ⟨x.1.vertices, l.toFinset.toList⟩ := by
      ext i j
      have h1 := @toFinDigraph_adj ⟨x.1.vertices, l⟩ i j
      have h2 := @toFinDigraph_adj ⟨x.1.vertices, l.toFinset.toList⟩ i j
      rw [h1, h2]
      simp only [Finset.mem_toList, List.mem_toFinset]
      rfl
    simp only [check, P, Bool.and_eq_true, decide_eq_true_eq, isStronglyBiconnectedBool_eq_true_iff,
      List.toFinset_card_of_nodup hnd, and_assoc]
    rw [hperm]
    rfl
  have hset : SBSSDecision =
      {x | ∃ S : Finset (ℕ × ℕ), (∀ e ∈ S, e ∈ validArcs x.1) ∧ P x S} := by
    ext ⟨G, k⟩
    simp only [SBSSDecision, P, Set.mem_ofPred_eq]
    constructor
    · classical
      rintro ⟨h2, hGsb, hopt⟩
      obtain ⟨H, hHle, hHsb, hHcard⟩ := exists_optSBSS hGsb
      let S : Finset (ℕ × ℕ) :=
        (Finset.univ.filter fun p : Fin G.distinctVertices.length × Fin G.distinctVertices.length =>
          H.Adj p.1 p.2).image fun p => (G.distinctVertices[p.1], G.distinctVertices[p.2])
      refine ⟨S, ?_, h2, ?_, ?_⟩
      · intro e he
        obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp he
        have hGadj := hHle (Finset.mem_filter.mp hij).2
        rw [toFinDigraph_adj] at hGadj
        simp only [validArcs, List.mem_filter, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
        exact ⟨hGadj.2, ⟨fun hEq => hGadj.1 (distinctVertices_inj hEq), List.getElem_mem i.isLt⟩,
          List.getElem_mem j.isLt⟩
      · have hcardS : S.card ≤ arcCount H := by
          rw [arcCount_eq_card_filter]
          exact Finset.card_image_le
        omega
      · have hEq : toFinDigraph ⟨G.vertices, S.toList⟩ = H := by
          ext i j
          have h1 := @toFinDigraph_adj ⟨G.vertices, S.toList⟩ i j
          rw [h1]
          simp only [Finset.mem_toList, S, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨-, ⟨a, b⟩, hab, hpair⟩
            have ha : a = i := distinctVertices_inj (Prod.mk.inj hpair).1
            have hb : b = j := distinctVertices_inj (Prod.mk.inj hpair).2
            rwa [← ha, ← hb]
          · intro hij
            have hGadj : (toFinDigraph G).Adj i j := hHle hij
            have hGadj' := (@toFinDigraph_adj G i j).mp hGadj
            exact ⟨hGadj'.1, ⟨(i, j), hij, rfl⟩⟩
        change IsStronglyBiconnected (toFinDigraph ⟨G.vertices, S.toList⟩)
        rw [hEq]
        exact hHsb
    · rintro ⟨S, hSvalid, h2, hScard, hSsb⟩
      let H : Digraph (Fin G.distinctVertices.length) := toFinDigraph ⟨G.vertices, S.toList⟩
      have hHle : H ≤ toFinDigraph G := by
        intro i j hij
        have hij' := (@toFinDigraph_adj ⟨G.vertices, S.toList⟩ i j).mp hij
        rw [toFinDigraph_adj]
        have hmemS : (G.distinctVertices[i], G.distinctVertices[j]) ∈ S :=
          Finset.mem_toList.mp hij'.2
        have hv := hSvalid _ hmemS
        simp only [validArcs, List.mem_filter] at hv
        exact ⟨hij'.1, hv.1⟩
      have hGsb : IsStronglyBiconnected (toFinDigraph G) := hSsb.mono hHle
      have hHcard : arcCount H ≤ S.card := by
        classical
        rw [arcCount_eq_card_filter]
        refine Finset.card_le_card_of_injOn
          (fun p : Fin G.distinctVertices.length × Fin G.distinctVertices.length =>
            (G.distinctVertices[p.1], G.distinctVertices[p.2])) ?_ ?_
        · intro p hp
          have h := (Finset.mem_filter.mp hp).2
          have h' := (@toFinDigraph_adj ⟨G.vertices, S.toList⟩ p.1 p.2).mp h
          exact Finset.mem_toList.mp h'.2
        · intro p₁ _ p₂ _ hEq
          exact Prod.ext (distinctVertices_inj (Prod.mk.inj hEq).1)
            (distinctVertices_inj (Prod.mk.inj hEq).2)
      exact ⟨h2, hGsb, (optSBSS_le hHle hSsb).trans (hHcard.trans hScard)⟩
  rw [hset]
  exact mem_NP_of_subsetWitness computableInPolyTime_validArcs hcheck_pt hP_iff

/-- Fixed 3-cycle digraph on `{0, 1, 2}`: strongly biconnected with `optSBSS = 3`. -/
private def k3CycleGraph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩

private theorem k3CycleGraph_distinctVertices : k3CycleGraph.distinctVertices = [0, 1, 2] := by
  decide

private theorem k3CycleGraph_getElem (k : Fin k3CycleGraph.distinctVertices.length) :
    k3CycleGraph.distinctVertices[k] = k.val := by
  have hdv := k3CycleGraph_distinctVertices
  have hlen : k3CycleGraph.distinctVertices.length = 3 := by rw [hdv]; rfl
  rcases k with ⟨k, hk'⟩
  have hk : k < 3 := hlen ▸ hk'
  have hget : k3CycleGraph.distinctVertices[k]'hk' = [0, 1, 2][k]'hk := by simp [hdv]
  change k3CycleGraph.distinctVertices[k]'hk' = k
  rw [hget]
  interval_cases k <;> rfl

private theorem k3CycleGraph_isStronglyBiconnected :
    IsStronglyBiconnected (toFinDigraph k3CycleGraph) := by
  have hdv := k3CycleGraph_distinctVertices
  have hlen : k3CycleGraph.distinctVertices.length = 3 := by rw [hdv]; rfl
  have hadj : ∀ i j : Fin k3CycleGraph.distinctVertices.length,
      (toFinDigraph k3CycleGraph).Adj i j ↔ (i.val + 1) % 3 = j.val := by
    intro i j
    rw [toFinDigraph_adj, k3CycleGraph_getElem i, k3CycleGraph_getElem j]
    have hi : i.val < 3 := hlen ▸ i.isLt
    have hj : j.val < 3 := hlen ▸ j.isLt
    change (i ≠ j ∧ (i.val, j.val) ∈ [(0, 1), (1, 2), (2, 0)]) ↔ (i.val + 1) % 3 = j.val
    constructor
    · rintro ⟨_, hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      omega
    · intro hmod
      refine ⟨fun hEq => by subst hEq; omega, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      omega
  have hsc : IsStronglyConnected (toFinDigraph k3CycleGraph) := by
    rw [isStronglyConnected_iff]
    intro i j
    have hi : i.val < 3 := hlen ▸ i.isLt
    have hj : j.val < 3 := hlen ▸ j.isLt
    let step : Fin k3CycleGraph.distinctVertices.length →
        Fin k3CycleGraph.distinctVertices.length :=
      fun x => ⟨(x.val + 1) % 3, by omega⟩
    have hstep : ∀ x, (toFinDigraph k3CycleGraph).Adj x (step x) :=
      fun x => (hadj x (step x)).mpr rfl
    by_cases h0 : i = j
    · subst h0; exact Relation.ReflTransGen.refl
    · by_cases h1 : step i = j
      · exact Relation.ReflTransGen.single (h1 ▸ hstep i)
      · have h2 : step (step i) = j := by
          apply Fin.ext; dsimp [step]; have : i.val ≠ j.val := fun h => h0 (Fin.ext h)
          have : (i.val + 1) % 3 ≠ j.val := fun h => h1 (Fin.ext h)
          omega
        exact Relation.ReflTransGen.head (hstep i)
          (Relation.ReflTransGen.single (h2 ▸ hstep (step i)))
  have : Nonempty (Fin k3CycleGraph.distinctVertices.length) := ⟨⟨0, by omega⟩⟩
  have hbic : IsBiconnected (underlyingGraph (toFinDigraph k3CycleGraph)) := by
    rw [isBiconnected_iff]
    refine ⟨hsc.connected_underlyingGraph, fun c hc => ?_⟩
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
    obtain ⟨u, w, huc, hwc, -, hall⟩ := hc
    by_cases huw : u = w
    · subst huw
      have hmem := hall .nil
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact huc hmem.symm
    · have hu_lt : u.val < 3 := hlen ▸ u.isLt
      have hw_lt : w.val < 3 := hlen ▸ w.isLt
      have huw_val : u.val ≠ w.val := fun h => huw (Fin.ext h)
      have huw_adj : (underlyingGraph (toFinDigraph k3CycleGraph)).Adj u w := by
        rw [underlyingGraph_adj, hadj, hadj]
        exact ⟨huw, by omega⟩
      have hmem := hall (.cons huw_adj .nil)
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact huc rfl
      · exact hwc rfl
  exact isStronglyBiconnected_iff.mpr ⟨hsc, hbic⟩

private theorem k3CycleGraph_optSBSS : optSBSS (toFinDigraph k3CycleGraph) = 3 := by
  classical
  have hdv := k3CycleGraph_distinctVertices
  have hlen : k3CycleGraph.distinctVertices.length = 3 := by rw [hdv]; rfl
  apply le_antisymm
  · have hle := optSBSS_le (le_refl (toFinDigraph k3CycleGraph)) k3CycleGraph_isStronglyBiconnected
    have hc : arcCount (toFinDigraph k3CycleGraph) ≤ 3 := by
      rw [arcCount_eq_card_filter]
      refine (Finset.card_le_card_of_injOn (fun p => p.1) (fun _ _ => Finset.mem_univ _) ?_).trans
        (by simp [hlen])
      intro p₁ hp₁ p₂ hp₂ hfst
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        toFinDigraph_adj, k3CycleGraph_getElem] at hp₁ hp₂
      have h1 : (p₁.1.val, p₁.2.val) ∈ [(0, 1), (1, 2), (2, 0)] := hp₁.2
      have h2 : (p₂.1.val, p₂.2.val) ∈ [(0, 1), (1, 2), (2, 0)] := hp₂.2
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2
      have hfst_val : p₁.1.val = p₂.1.val := congrArg Fin.val hfst
      exact Prod.ext hfst (Fin.ext (by omega))
    omega
  · have hge := card_le_optSBSS (G := toFinDigraph k3CycleGraph)
      (by simp [k3CycleGraph_distinctVertices]) k3CycleGraph_isStronglyBiconnected
    simpa [k3CycleGraph_distinctVertices] using hge

/-- Polynomial-time many-one reduction from `DirHamCycle` to `SBSSDecision`. -/
def dirHamCycleToSBSS (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph × ℕ :=
  let V := G.distinctVertices
  let n := V.length
  if n == 0 then
    (k3CycleGraph, 2)
  else if n == 1 then
    if arcBool G (V.headD 0) (V.headD 0) then (k3CycleGraph, 3) else (k3CycleGraph, 2)
  else if isStronglyBiconnectedBool G then
    (G, n)
  else
    (k3CycleGraph, 2)

/-- Bridge between `Cslib.Complexity.DirHamCycle` and `HasDirHamCycle (toFinDigraph G)` for
graphs with at least `2` distinct vertices. -/
private theorem mem_DirHamCycle_iff_hasDirHamCycle {G : Cslib.Complexity.Graph}
    (h2 : 2 ≤ G.distinctVertices.length) :
    G ∈ DirHamCycle ↔ HasDirHamCycle (toFinDigraph G) := by
  set n := G.distinctVertices.length
  have hn : 0 < n := by omega
  constructor
  · rintro ⟨p, hp_nd, hp_mem, hp_ne, hp_ch⟩
    have hlen_p : p.length = n := by
      have h1 : p.toFinset = G.distinctVertices.toFinset := by
        ext v
        simp [hp_mem, G.mem_distinctVertices]
      rw [← List.toFinset_card_of_nodup hp_nd, h1,
        List.toFinset_card_of_nodup G.nodup_distinctVertices]
    have hp_get : ∀ i : Fin n, p[i.val]'(by omega) ∈ G.distinctVertices := fun i =>
      G.mem_distinctVertices.mpr ((hp_mem _).mp (List.getElem_mem (by omega)))
    let toIdx : Fin n → Fin n := fun i => (exists_fin_getElem_eq (hp_get i)).choose
    have htoIdx_spec : ∀ i : Fin n, G.distinctVertices[toIdx i] = p[i.val]'(by omega) :=
      fun i => (exists_fin_getElem_eq (hp_get i)).choose_spec
    have htoIdx_inj : Function.Injective toIdx := by
      intro i j hij
      have heq : p[i.val]'(by omega) = p[j.val]'(by omega) := by
        rw [← htoIdx_spec i, ← htoIdx_spec j]
        exact congrArg (fun x : Fin n => G.distinctVertices[x]) hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hp_nd).mp heq)
    let e0 : Fin n ≃ Fin n := Equiv.ofBijective toIdx (Finite.injective_iff_bijective.mp htoIdx_inj)
    let e : Fin (Fintype.card (Fin G.distinctVertices.length)) ≃ Fin G.distinctVertices.length :=
      (finCongr (Fintype.card_fin G.distinctVertices.length)).trans e0
    have hchain := Cycle.chain_coe_iff_isChain_append_take_one.mp hp_ch
    refine ⟨e, fun i => ?_⟩
    rw [toFinDigraph_adj]
    have hcard_eq : Fintype.card (Fin G.distinctVertices.length) = n := Fintype.card_fin n
    have hi_lt : i.val < n := hcard_eq ▸ i.isLt
    have hnext_ne : e i ≠ e ⟨(i.val + 1) % Fintype.card (Fin G.distinctVertices.length),
        Nat.mod_lt _ (hcard_eq.symm ▸ hn)⟩ := by
      intro hEq
      have hi_eq := e.injective hEq
      have hval : i.val = (i.val + 1) % n := by
        have := congrArg Fin.val hi_eq
        simpa [hcard_eq] using this
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have : i.val + 1 = n := by omega
        rw [this, Nat.mod_self] at hval; omega
    refine ⟨hnext_ne, ?_⟩
    have he_val : ∀ k : Fin (Fintype.card (Fin G.distinctVertices.length)),
        G.distinctVertices[e k] = p[k.val]'(by have := k.isLt; omega) := fun k => by
      have hk : k.val < n := hcard_eq ▸ k.isLt
      exact htoIdx_spec ⟨k.val, hk⟩
    rw [he_val, he_val]
    have hstep := List.isChain_iff_getElem.mp hchain i.val (by
      rw [List.length_append, List.length_take_of_le (by omega), hlen_p]; omega)
    have hlhs : (p ++ p.take 1)[i.val]'(by
        rw [List.length_append, List.length_take_of_le (by omega), hlen_p]; omega) =
        p[i.val]'(by omega) :=
      List.getElem_append_left (by omega)
    have hrhs : (p ++ p.take 1)[i.val + 1]'(by
        rw [List.length_append, List.length_take_of_le (by omega), hlen_p]; omega) =
        p[(i.val + 1) % Fintype.card (Fin G.distinctVertices.length)]'(by
          have := Nat.mod_lt (i.val + 1) (show 0 < Fintype.card (Fin G.distinctVertices.length) by
            rw [hcard_eq]; omega)
          omega) := by
      by_cases hlt : i.val + 1 < n
      · rw [List.getElem_append_left (by omega)]
        congr 1
        exact (Nat.mod_eq_of_lt (show i.val + 1 < Fintype.card (Fin G.distinctVertices.length) by
          omega)).symm
      · have hlast : i.val + 1 = n := by omega
        rw [List.getElem_append_right (by omega)]
        simp [hlast, hlen_p, hcard_eq]
    rwa [hlhs, hrhs] at hstep
  · rintro ⟨e, he⟩
    have hcard_eq : Fintype.card (Fin G.distinctVertices.length) = n := Fintype.card_fin n
    let e0 : Fin n ≃ Fin G.distinctVertices.length := (finCongr hcard_eq.symm).trans e
    let p : List ℕ := (List.finRange n).map fun i => G.distinctVertices[e0 i]
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · refine List.Nodup.map ?_ (List.nodup_finRange n)
      intro i j hEq
      exact e0.injective (distinctVertices_inj hEq)
    · intro v
      simp only [p, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact G.mem_distinctVertices.mp (List.getElem_mem (e0 i).isLt)
      · intro hv
        obtain ⟨j, rfl⟩ := exists_fin_getElem_eq (G.mem_distinctVertices.mpr hv)
        exact ⟨e0.symm j, by simp⟩
    · simp only [p, ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
      omega
    · rw [Cycle.chain_coe_iff_isChain_append_take_one, List.isChain_iff_getElem]
      have hlen_p : p.length = n := by simp [p]
      intro i hi
      rw [List.length_append, List.length_take_of_le (by omega), hlen_p] at hi
      have hi_lt : i < n := by omega
      have h1 : (p ++ p.take 1)[i]'(by
          rw [List.length_append, List.length_take_of_le (by omega), hlen_p]; omega) =
          G.distinctVertices[e ⟨i, hcard_eq.symm ▸ hi_lt⟩] := by
        rw [List.getElem_append_left (by omega)]
        simp [p, e0]
      have h2 : (p ++ p.take 1)[i + 1]'(by
          rw [List.length_append, List.length_take_of_le (by omega), hlen_p]; omega) =
          G.distinctVertices[e ⟨(i + 1) % Fintype.card (Fin G.distinctVertices.length),
            Nat.mod_lt _ (hcard_eq.symm ▸ hn)⟩] := by
        by_cases hlt : i + 1 < n
        · rw [List.getElem_append_left (by omega)]
          simp only [p, e0, List.getElem_map, List.getElem_finRange, Equiv.trans_apply,
            finCongr_apply, Fin.cast_mk]
          congr 2
          apply Fin.ext
          simp [hcard_eq, Nat.mod_eq_of_lt hlt]
        · have hlast : i + 1 = n := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [p, e0, hlast, List.getElem_take, List.getElem_map,
            List.getElem_finRange, Equiv.trans_apply, finCongr_apply, Fin.cast_mk]
          congr 2
          apply Fin.ext
          simp [hcard_eq]
      rw [h1, h2]
      exact (toFinDigraph_adj.mp (he ⟨i, hcard_eq.symm ▸ hi_lt⟩)).2

/-- Correctness of the reduction `dirHamCycleToSBSS`. -/
theorem dirHamCycleToSBSS_mem_iff (G : Cslib.Complexity.Graph) :
    dirHamCycleToSBSS G ∈ SBSSDecision ↔ G ∈ DirHamCycle := by
  unfold dirHamCycleToSBSS
  dsimp only
  have hk3_no : (k3CycleGraph, 2) ∉ SBSSDecision := by
    rintro ⟨-, -, hle⟩
    rw [k3CycleGraph_optSBSS] at hle
    omega
  have hk3_yes : (k3CycleGraph, 3) ∈ SBSSDecision := by
    refine ⟨by simp [k3CycleGraph_distinctVertices], k3CycleGraph_isStronglyBiconnected,
      by rw [k3CycleGraph_optSBSS]⟩
  split_ifs with h0 h1 hloop hsb
  · have hn0 : G.distinctVertices.length = 0 := beq_iff_eq.mp h0
    refine ⟨fun h => (hk3_no h).elim, ?_⟩
    rintro ⟨p, -, hp_mem, hp_ne, -⟩
    cases p with
    | nil => exact (hp_ne rfl).elim
    | cons v _ =>
      have hv : v ∈ G.distinctVertices := G.mem_distinctVertices.mpr ((hp_mem v).mp (by simp))
      have hnil : G.distinctVertices = [] := List.eq_nil_of_length_eq_zero hn0
      rw [hnil] at hv
      simp at hv
  · have hn1 : G.distinctVertices.length = 1 := beq_iff_eq.mp h1
    refine ⟨fun _ => ?_, fun _ => hk3_yes⟩
    cases hV : G.distinctVertices with
    | nil => rw [hV] at hn1; simp at hn1
    | cons v rest =>
      have hrest : rest = [] := by
        rw [hV] at hn1
        exact List.eq_nil_of_length_eq_zero (by simpa using hn1)
      subst hrest
      have hv_loop : (v, v) ∈ G.edges := by
        rw [hV] at hloop
        exact (arcBool_eq_true_iff G v v).mp hloop
      refine ⟨[v], List.nodup_singleton v, ?_, List.cons_ne_nil _ _, ?_⟩
      · intro w
        rw [← G.mem_distinctVertices, hV]
      · rw [Cycle.chain_coe_iff_isChain_append_take_one]
        simpa using hv_loop
  · have hn1 : G.distinctVertices.length = 1 := beq_iff_eq.mp h1
    refine ⟨fun h => (hk3_no h).elim, ?_⟩
    rintro ⟨p, hp_nd, hp_mem, hp_ne, hp_ch⟩
    cases hV : G.distinctVertices with
    | nil => rw [hV] at hn1; simp at hn1
    | cons v rest =>
      have hrest : rest = [] := by
        rw [hV] at hn1
        exact List.eq_nil_of_length_eq_zero (by simpa using hn1)
      subst hrest
      have hp_eq : p = [v] := by
        cases p with
        | nil => exact (hp_ne rfl).elim
        | cons x xs =>
          have hx : x = v := by
            have := G.mem_distinctVertices.mpr ((hp_mem x).mp (by simp))
            rw [hV, List.mem_singleton] at this; exact this
          subst x
          cases xs with
          | nil => rfl
          | cons y _ =>
            have hy : y = v := by
              have := G.mem_distinctVertices.mpr ((hp_mem y).mp (by simp))
              rw [hV, List.mem_singleton] at this; exact this
            subst y
            simp at hp_nd
      subst hp_eq
      have hv_loop : (v, v) ∈ G.edges := by
        rw [Cycle.chain_coe_iff_isChain_append_take_one] at hp_ch
        simpa using hp_ch
      rw [hV] at hloop
      exact (hloop ((arcBool_eq_true_iff G v v).mpr hv_loop)).elim
  · have hn0 : G.distinctVertices.length ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    have hn1 : G.distinctVertices.length ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
    have h2 : 2 ≤ G.distinctVertices.length := by omega
    have hGsb : IsStronglyBiconnected (toFinDigraph G) :=
      (isStronglyBiconnectedBool_eq_true_iff G).mp hsb
    rw [mem_DirHamCycle_iff_hasDirHamCycle h2,
      ← exists_sbss_arcCount_eq_card_iff_hasDirHamCycle (by simpa using h2)]
    simp only [SBSSDecision, Set.mem_ofPred_eq, Fintype.card_fin]
    constructor
    · rintro ⟨-, -, hopt⟩
      obtain ⟨H, hle, hH, hcard⟩ := exists_optSBSS hGsb
      have hge :=
        card_le_arcCount_of_isStronglyConnected (by simpa using h2) hH.isStronglyConnected
      simp only [Fintype.card_fin] at hge
      exact ⟨H, hle, hH, by omega⟩
    · rintro ⟨H, hle, hH, hcard⟩
      exact ⟨h2, hGsb, (optSBSS_le hle hH).trans hcard.le⟩
  · have hn0 : G.distinctVertices.length ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
    have hn1 : G.distinctVertices.length ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
    have h2 : 2 ≤ G.distinctVertices.length := by omega
    refine ⟨fun h => (hk3_no h).elim, fun hham => ?_⟩
    rw [mem_DirHamCycle_iff_hasDirHamCycle h2] at hham
    obtain ⟨H, hle, hH, -⟩ :=
      exists_sbss_arcCount_eq_card_of_hasDirHamCycle (by simpa using h2) hham
    exact (hsb ((isStronglyBiconnectedBool_eq_true_iff G).mpr (hH.mono hle))).elim

/-- `dirHamCycleToSBSS` is computable in polynomial time. -/
theorem computableInPolyTime_dirHamCycleToSBSS :
    ComputableInPolyTime dirHamCycleToSBSS encGraph (encPair encGraph encNat) := by
  unfold dirHamCycleToSBSS
  have hV :
      ComputableInPolyTime Cslib.Complexity.Graph.distinctVertices encGraph (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hn_u : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hn_b : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn_u
  have hc0 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.distinctVertices.length == 0) encGraph encBool :=
    ComputableInPolyTime.unary_beq hn_u (ComputableInPolyTime.const 0)
  have hc1 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.distinctVertices.length == 1) encGraph encBool :=
    ComputableInPolyTime.unary_beq hn_u (ComputableInPolyTime.const 1)
  have hhead : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.distinctVertices.headD 0) encGraph encNat :=
    (ComputableInPolyTime.headD (encL := encList encNat) 0).comp hV
  have hloop : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        arcBool G (G.distinctVertices.headD 0) (G.distinctVertices.headD 0)) encGraph encBool :=
    computableInPolyTime_arcBool.comp
      ((ComputableInPolyTime.id'.prod hhead).prod hhead)
  have hpair : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => (G, G.distinctVertices.length))
      encGraph (encPair encGraph encNat) :=
    ComputableInPolyTime.id'.prod hn_b
  exact ComputableInPolyTime.ite' hc0 (ComputableInPolyTime.const (k3CycleGraph, 2))
    (ComputableInPolyTime.ite' hc1
      (ComputableInPolyTime.ite' hloop
        (ComputableInPolyTime.const (k3CycleGraph, 3))
        (ComputableInPolyTime.const (k3CycleGraph, 2)))
      (ComputableInPolyTime.ite' computableInPolyTime_isStronglyBiconnectedBool
        hpair (ComputableInPolyTime.const (k3CycleGraph, 2))))

/-- `DirHamCycle` reduces in polynomial time to `SBSSDecision`. -/
theorem polyTimeReducible_dirHamCycle_sbssDecision :
    PolyTimeReducible encGraph (encPair encGraph encNat) DirHamCycle SBSSDecision :=
  ⟨dirHamCycleToSBSS, computableInPolyTime_dirHamCycleToSBSS,
    fun G => (dirHamCycleToSBSS_mem_iff G).symm⟩

/-- **Introduction NP-hardness (`main.tex:203`)**: `SBSSDecision` is NP-hard. -/
theorem sbssDecision_npHard : NPHard (encPair encGraph encNat) SBSSDecision :=
  DirHamCycle_npHard.trans polyTimeReducible_dirHamCycle_sbssDecision

/-- **Introduction NP-completeness (`main.tex:203`)**: The minimum strongly biconnected spanning
directed subgraph decision problem is NP-complete. -/
theorem sbssDecision_npComplete : NPComplete (encPair encGraph encNat) SBSSDecision :=
  ⟨sbssDecision_mem_NP, sbssDecision_npHard⟩

end NPCompleteness

end Papers.arxiv_2207_04321
