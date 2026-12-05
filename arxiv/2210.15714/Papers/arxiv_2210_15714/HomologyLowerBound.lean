module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15714.CycleLowerBound
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `ℤ/2ℤ` `1`-Homology Lower Bounds and the Wheel Example

Formalizes Section 6.1 (`main.tex:1764-1852`) of Gotlib and Kaufman, *List Agreement Expansion
from Coboundary Expansion* (`arXiv:2210.15714`): nontrivial `1`-homology implies chordless cycles
and query lower bounds, while the converse fails as witnessed by the `8`-spoke wheel `wheel8`.

## Main definitions

* `oneChainSupp`, `boundary1`, `boundary2`, `IsOneCycle`, `IsOneBoundary`, `SimpleCycle.toOneChain`:
  `ℤ/2ℤ` simplicial `1`-chains, boundaries, and `1`-cycles (`main.tex:1764-1790`).
* `wheel8`: `2`-dimensional wheel complex on `Fin 9` (`main.tex:1828-1852`).

## Main results

* `isOneCycle_of_isOneBoundary`: `∂₁ ∘ ∂₂ = 0`.
* `exists_chordless_cycle_in_homology`: Lemma `lem:homology-and-non-skipping` (`main.tex:1793`).
* `homology_lower_bound`: Corollary `main.tex:1816-1821`.
* `wheel8_rim_chordless_and_boundary`: Example `main.tex:1828-1852`.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2210_15714

variable {V : Type*} {d : ℕ}

/-! ### `ℤ/2ℤ` `1`-Homology and Non-Skipping Cycles (Section 6.1) -/

/-- The support of a `ℤ/2ℤ` `1`-chain on `K.facesOfDim 1`. -/
noncomputable def oneChainSupp (K : PureComplex V d) (c : Finset V → ZMod 2) :
    Finset (Finset V) :=
  (K.facesOfDim 1).filter (fun e => c e ≠ 0)

/-- The `ℤ/2ℤ` boundary operator `∂₁` on `1`-chains (Definition `main.tex:1764-1770`):
`(∂₁ c)(v) = ∑_{e ∈ K(1), v ∈ e} c(e)`. -/
noncomputable def boundary1 [DecidableEq V] (K : PureComplex V d) (c : Finset V → ZMod 2)
    (v : V) : ZMod 2 :=
  ∑ e ∈ (K.facesOfDim 1).filter (fun e => v ∈ e), c e

/-- The `ℤ/2ℤ` boundary operator `∂₂` on `2`-chains:
`(∂₂ t)(e) = ∑_{τ ∈ K(2), e ⊆ τ} t(τ)`. -/
noncomputable def boundary2 [DecidableEq V] (K : PureComplex V d) (t : Finset V → ZMod 2)
    (e : Finset V) : ZMod 2 :=
  if e ∈ K.facesOfDim 1 then ∑ τ ∈ (K.facesOfDim 2).filter (fun τ => e ⊆ τ), t τ else 0

/-- `Z₁(K; ℤ/2ℤ)`: `1`-chains supported on `K(1)` with zero boundary `∂₁ c = 0`
(Definition `main.tex:1772-1782`). -/
def IsOneCycle [DecidableEq V] (K : PureComplex V d) (c : Finset V → ZMod 2) : Prop :=
  (∀ e, c e ≠ 0 → e ∈ K.facesOfDim 1) ∧ ∀ v : V, boundary1 K c v = 0

/-- `B₁(K; ℤ/2ℤ)`: `1`-chains of the form `∂₂ t` for a `2`-chain `t` supported on `K(2)`
(Definition `main.tex:1772-1782`). -/
def IsOneBoundary [DecidableEq V] (K : PureComplex V d) (c : Finset V → ZMod 2) : Prop :=
  ∃ t : Finset V → ZMod 2, (∀ τ, t τ ≠ 0 → τ ∈ K.facesOfDim 2) ∧ c = boundary2 K t

/-- Fundamental chain-complex identity `∂₁ ∘ ∂₂ = 0` over `ℤ/2ℤ`: every `1`-boundary is a
`1`-cycle. -/
theorem isOneCycle_of_isOneBoundary [DecidableEq V] (K : PureComplex V d)
    {c : Finset V → ZMod 2} (hc : IsOneBoundary K c) : IsOneCycle K c := by
  obtain ⟨t, _, rfl⟩ := hc
  refine ⟨fun e he => by
    by_contra hnot; exact he (by simp [boundary2, hnot]), fun v => ?_⟩
  unfold boundary1 boundary2
  have hrew : ∑ e ∈ (K.facesOfDim 1).filter (fun e => v ∈ e),
      (if e ∈ K.facesOfDim 1 then ∑ τ ∈ (K.facesOfDim 2).filter (fun τ => e ⊆ τ), t τ else 0) =
      ∑ e ∈ (K.facesOfDim 1).filter (fun e => v ∈ e),
        ∑ τ ∈ K.facesOfDim 2, if e ⊆ τ then t τ else 0 := by
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [(mem_filter.mp he).1, ↓reduceIte, Finset.sum_filter]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hvτ : v ∈ τ
  · have hτK := ((K.mem_facesOfDim 2).mp hτ).1
    have hτc : τ.card = 3 := ((K.mem_facesOfDim 2).mp hτ).2
    have hfilt : ((K.facesOfDim 1).filter (fun e => v ∈ e)).filter (fun e => e ⊆ τ) =
        (τ.erase v).image (fun w => ({v, w} : Finset V)) := by
      ext e
      simp only [mem_filter, mem_image, mem_erase]
      constructor
      · rintro ⟨⟨he1, hve⟩, heτ⟩
        have h2 : e.card = 2 := ((K.mem_facesOfDim 1).mp he1).2
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        rcases mem_insert.mp hve with rfl | hvb
        · exact ⟨b, ⟨hab.symm, heτ (by simp)⟩, rfl⟩
        · rw [mem_singleton.mp hvb]
          exact ⟨a, ⟨hab, heτ (by simp)⟩, pair_comm b a⟩
      · rintro ⟨w, ⟨hwv, hwτ⟩, rfl⟩
        have hsub : ({v, w} : Finset V) ⊆ τ :=
          insert_subset_iff.mpr ⟨hvτ, singleton_subset_iff.mpr hwτ⟩
        exact ⟨⟨(K.mem_facesOfDim 1).mpr
          ⟨(K.toComplex.isRelLowerSet_faces hτK).2 hsub (insert_nonempty _ _),
            Finset.card_pair hwv.symm⟩, by simp⟩, hsub⟩
    have hcard2 : (((K.facesOfDim 1).filter (fun e => v ∈ e)).filter (fun e => e ⊆ τ)).card =
      2 := by
      rw [hfilt, Finset.card_image_of_injOn fun a ha b hb heq => by
        have hmem : a ∈ ({v, b} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self a)
        rcases mem_insert.mp hmem with rfl | h
        · exact absurd rfl (mem_erase.mp ha).1
        · exact mem_singleton.mp h, card_erase_of_mem hvτ, hτc]
    rw [hcard2]
    change (0 : ZMod 2) * t τ = 0
    simp
  · have hempty : ((K.facesOfDim 1).filter (fun e => v ∈ e)).filter (fun e => e ⊆ τ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact hvτ ((mem_filter.mp he).2 (mem_filter.mp (mem_filter.mp he).1).2)
    simp [hempty]

theorem isOneCycle_add [DecidableEq V] (K : PureComplex V d) {c₁ c₂ : Finset V → ZMod 2}
    (h1 : IsOneCycle K c₁) (h2 : IsOneCycle K c₂) : IsOneCycle K (c₁ + c₂) := by
  refine ⟨fun e he => ?_, fun v => ?_⟩
  · by_cases h1e : c₁ e ≠ 0
    · exact h1.1 e h1e
    · push Not at h1e
      exact h2.1 e fun h2e => he (by simp [h1e, h2e])
  · change ∑ e ∈ (K.facesOfDim 1).filter (fun e => v ∈ e), (c₁ e + c₂ e) = 0
    rw [Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (h1.2 v) (h2.2 v)).trans (add_zero 0)

theorem isOneBoundary_add [DecidableEq V] (K : PureComplex V d) {c₁ c₂ : Finset V → ZMod 2}
    (h1 : IsOneBoundary K c₁) (h2 : IsOneBoundary K c₂) : IsOneBoundary K (c₁ + c₂) := by
  obtain ⟨t₁, ht₁, rfl⟩ := h1
  obtain ⟨t₂, ht₂, rfl⟩ := h2
  refine ⟨t₁ + t₂, fun τ hτ => ?_, ?_⟩
  · by_cases h1τ : t₁ τ ≠ 0
    · exact ht₁ τ h1τ
    · push Not at h1τ
      exact ht₂ τ fun h2τ => hτ (by simp [h1τ, h2τ])
  · funext e
    simp only [Pi.add_apply, boundary2]
    split_ifs
    · rw [Finset.sum_add_distrib]
    · simp

/-- The `1`-chain indicator of a simple cycle `γ` (`1` on cycle edges, `0` elsewhere). -/
def SimpleCycle.toOneChain [DecidableEq V] {K : PureComplex V d} (γ : SimpleCycle K) :
    Finset V → ZMod 2 :=
  fun e => if e ∈ (Finset.univ : Finset (Fin γ.len)).image γ.edge then 1 else 0

theorem SimpleCycle.edge_inj [DecidableEq V] {K : PureComplex V d} (γ : SimpleCycle K) :
    Function.Injective γ.edge := by
  intro r₁ r₂ heq
  by_contra hne
  have h1 : γ.vertex r₁ ∈ γ.edge r₂ := heq ▸ mem_insert_self _ _
  have h2 : γ.vertex (cycNext (by omega) r₁) ∈ γ.edge r₂ :=
    heq ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [SimpleCycle.mem_edge_iff] at h1 h2
  rcases h1 with h1 | h1
  · exact hne (γ.injective h1)
  · have hr1 : r₁ = cycNext (by omega) r₂ := γ.injective h1
    rcases h2 with h2 | h2
    · have hr2 : cycNext (by omega) r₁ = r₂ := γ.injective h2
      have hv : ((r₂.val + 1) % γ.len + 1) % γ.len = r₂.val := by
        have h1v := congrArg Fin.val hr1
        have h2v := congrArg Fin.val hr2
        simp only [cycNext_val] at h1v h2v
        rw [← h1v]
        exact h2v
      have hmod : (r₂.val + 2) % γ.len = r₂.val := by
        have htmp : ((r₂.val + 1) % γ.len + 1) % γ.len = (r₂.val + 2) % γ.len := by
          conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rwa [htmp] at hv
      have hlen := γ.hlen
      by_cases hlt : r₂.val + 2 < γ.len
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · have h2' : (r₂.val + 2) % γ.len = r₂.val + 2 - γ.len := by
          have : r₂.val + 2 = γ.len + (r₂.val + 2 - γ.len) := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [h2'] at hmod; omega
    · exact cycNext_ne_self (by omega : 2 ≤ γ.len) r₁ ((γ.injective h2).trans hr1.symm)

theorem SimpleCycle.toOneChain_isOneCycle [DecidableEq V] {K : PureComplex V d}
    (γ : SimpleCycle K) : IsOneCycle K γ.toOneChain := by
  have hlen := γ.hlen
  refine ⟨fun e he => ?_, fun v => ?_⟩
  · simp only [SimpleCycle.toOneChain, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not, mem_image, mem_univ, true_and] at he
    obtain ⟨r, rfl⟩ := he
    exact γ.edge_mem r
  · unfold boundary1 SimpleCycle.toOneChain
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hv : v ∈ γ.vertexSet
    · obtain ⟨i, rfl⟩ := (γ.mem_vertexSet_iff).mp hv
      let iprev : Fin γ.len := ⟨(i.val + γ.len - 1) % γ.len, Nat.mod_lt _ (by omega)⟩
      have hiprev_next : cycNext (by omega) iprev = i := by
        ext; simp only [cycNext_val, iprev]
        by_cases h0 : i.val = 0
        · have hinner : (0 + γ.len - 1) % γ.len = γ.len - 1 := by
            rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [h0, hinner]
          have htmp : γ.len - 1 + 1 = γ.len := by omega
          rw [htmp, Nat.mod_self]
        · have : (i.val + γ.len - 1) % γ.len = i.val - 1 := by
            have h1 : i.val + γ.len - 1 = γ.len + (i.val - 1) := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          rw [this]
          have : i.val - 1 + 1 = i.val := by omega
          rw [this, Nat.mod_eq_of_lt i.isLt]
      have hne_prev : iprev ≠ i := fun h => by
        have h' := hiprev_next
        rw [h] at h'
        exact cycNext_ne_self (by omega : 2 ≤ γ.len) i h'
      have hfilt : ((K.facesOfDim 1).filter (fun e => γ.vertex i ∈ e)).filter
          (fun e => e ∈ (Finset.univ : Finset (Fin γ.len)).image γ.edge) =
          {γ.edge iprev, γ.edge i} := by
        ext e
        simp only [mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨_, hv_e⟩, r, rfl⟩
          simp only [SimpleCycle.mem_edge_iff] at hv_e
          rcases hv_e with h1 | h2
          · exact Or.inr (congrArg γ.edge (γ.injective h1).symm)
          · have hr : cycNext (by omega) r = i := (γ.injective h2).symm
            have hreq : r = iprev := by
              have := congrArg (fun x : Fin γ.len => (x.val + γ.len - 1) % γ.len) hr
              ext; simp only [cycNext_val, iprev] at this ⊢
              rw [← this]
              by_cases h1 : r.val + 1 < γ.len
              · rw [Nat.mod_eq_of_lt h1]
                have : r.val + 1 + γ.len - 1 = γ.len + r.val := by omega
                rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
                  Nat.mod_eq_of_lt r.isLt]
              · have : r.val + 1 = γ.len := by omega
                rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            exact Or.inl (congrArg γ.edge hreq)
        · rintro (rfl | rfl)
          · refine ⟨⟨γ.edge_mem iprev, ?_⟩, iprev, rfl⟩
            simp [SimpleCycle.mem_edge_iff, hiprev_next]
          · refine ⟨⟨γ.edge_mem i, ?_⟩, i, rfl⟩
            simp [SimpleCycle.mem_edge_iff]
      have hcard2 : (((K.facesOfDim 1).filter (fun e => γ.vertex i ∈ e)).filter
          (fun e => e ∈ (Finset.univ : Finset (Fin γ.len)).image γ.edge)).card = 2 := by
        rw [hfilt, Finset.card_pair fun h => hne_prev (γ.edge_inj h)]
      rw [hcard2]; rfl
    · have hempty : ((K.facesOfDim 1).filter (fun e => v ∈ e)).filter
          (fun e => e ∈ (Finset.univ : Finset (Fin γ.len)).image γ.edge) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨⟨_, hve⟩, r, rfl⟩ := by
          simpa [mem_filter, mem_image] using he
        simp only [SimpleCycle.mem_edge_iff] at hve
        rcases hve with rfl | rfl
        · exact hv ((γ.mem_vertexSet_iff).mpr ⟨r, rfl⟩)
        · exact hv ((γ.mem_vertexSet_iff).mpr ⟨cycNext (by omega) r, rfl⟩)
      rw [hempty, card_empty, Nat.cast_zero]

theorem SimpleCycle.card_oneChainSupp [DecidableEq V] {K : PureComplex V d} (γ : SimpleCycle K) :
    (oneChainSupp K γ.toOneChain).card = γ.len := by
  have heq : oneChainSupp K γ.toOneChain = (Finset.univ : Finset (Fin γ.len)).image γ.edge := by
    ext e
    simp only [oneChainSupp, SimpleCycle.toOneChain, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩
      by_contra hnot; exact h (by simp [hnot])
    · rintro ⟨r, rfl⟩
      exact ⟨γ.edge_mem r, by simp⟩
  rw [heq, Finset.card_image_of_injective _ γ.edge_inj, card_univ, Fintype.card_fin]

/-- Helper: every nonempty `1`-cycle `c` contains a simple cycle `γ` whose edges lie in `supp c`. -/
private theorem exists_simpleCycle_subset_oneChainSupp [DecidableEq V] (K : PureComplex V d)
    {c : Finset V → ZMod 2} (hc : IsOneCycle K c) (hne : (oneChainSupp K c).Nonempty) :
    ∃ γ : SimpleCycle K,
      (Finset.univ : Finset (Fin γ.len)).image γ.edge ⊆ oneChainSupp K c := by
  classical
  -- Every vertex incident to an edge of `supp c` has degree `≥ 2` in `supp c` (since `∂₁ c v = 0`).
  have hdeg2 : ∀ v : V, (∃ e ∈ oneChainSupp K c, v ∈ e) →
      2 ≤ ((oneChainSupp K c).filter (fun e => v ∈ e)).card := by
    intro v ⟨e₀, he₀, hve₀⟩
    have hpos : 0 < ((oneChainSupp K c).filter (fun e => v ∈ e)).card :=
      Finset.card_pos.mpr ⟨e₀, mem_filter.mpr ⟨he₀, hve₀⟩⟩
    have hsum0 : (((oneChainSupp K c).filter (fun e => v ∈ e)).card : ZMod 2) = 0 := by
      have hfilt_eq : (oneChainSupp K c).filter (fun e => v ∈ e) =
          ((K.facesOfDim 1).filter (fun e => v ∈ e)).filter (fun e => c e ≠ 0) := by
        ext e; simp only [oneChainSupp, mem_filter]; tauto
      have hsum_eq : ∑ e ∈ (K.facesOfDim 1).filter (fun e => v ∈ e), c e =
          ∑ e ∈ ((K.facesOfDim 1).filter (fun e => v ∈ e)).filter (fun e => c e ≠ 0),
            (1 : ZMod 2) := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c e) with h | h <;> simp [h]
      rw [hfilt_eq, ← mul_one (((((K.facesOfDim 1).filter (fun e => v ∈ e)).filter
        (fun e => c e ≠ 0)).card : ℕ) : ZMod 2), ← nsmul_eq_mul, ← Finset.sum_const, ← hsum_eq]
      exact hc.2 v
    have hmod : ((oneChainSupp K c).filter (fun e => v ∈ e)).card % 2 = 0 := by
      have := congrArg ZMod.val hsum0
      simpa [ZMod.val_natCast] using this
    omega
  -- Pick a longest nodup list `p : List V` (`p.length ≥ 2`) whose consecutive pairs lie in `supp
  -- c`.
  let ValidPath (p : List V) : Prop :=
    p.Nodup ∧ 2 ≤ p.length ∧
      ∀ (j : ℕ) (hj : j + 1 < p.length), ({p[j], p[j + 1]} : Finset V) ∈ oneChainSupp K c
  obtain ⟨e₀, he₀⟩ := hne
  have he₀1 := (mem_filter.mp he₀).1
  obtain ⟨u₀, v₀, huv₀, he₀_eq⟩ := Finset.card_eq_two.mp ((K.mem_facesOfDim 1).mp he₀1).2
  have hex_len : ∃ L : ℕ, ∃ p : List V, ValidPath p ∧ p.length = L := by
    refine ⟨2, [u₀, v₀], ⟨by simp [huv₀], by simp, fun j hj => ?_⟩, rfl⟩
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simpa [← he₀_eq] using he₀
  have hbound : ∀ p : List V, ValidPath p → p.length ≤ K.vertices.card := by
    intro p ⟨hnodup, hlen2, hstep⟩
    have hsub : p.toFinset ⊆ K.vertices := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      by_cases hlast : j + 1 < p.length
      · have he := (mem_filter.mp (hstep j hlast)).1
        exact K.mem_vertices_of_mem_face ((K.mem_facesOfDim 1).mp he).1 (by simp)
      · have hjpos : 0 < j := by omega
        have he := (mem_filter.mp (hstep (j - 1) (by omega))).1
        have hidx : j - 1 + 1 = j := by omega
        exact K.mem_vertices_of_mem_face ((K.mem_facesOfDim 1).mp he).1 (by simp [hidx])
    calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ K.vertices.card := Finset.card_le_card hsub
  -- Pick a maximal valid path `p` (maximize `p.length ≤ K.vertices.card`).
  let S_len : Finset ℕ :=
    (Finset.range (K.vertices.card + 1)).filter (fun L => ∃ p : List V, ValidPath p ∧ p.length = L)
  have hS_ne : S_len.Nonempty := by
    obtain ⟨L, p, hp, rfl⟩ := hex_len
    exact ⟨p.length, mem_filter.mpr ⟨mem_range.mpr (by have := hbound p hp; omega), p, hp, rfl⟩⟩
  let Lmax := S_len.max' hS_ne
  have hLmax_mem : Lmax ∈ S_len := Finset.max'_mem S_len hS_ne
  obtain ⟨p, ⟨hnodup, hlen2, hstep⟩, hp_len⟩ := (mem_filter.mp hLmax_mem).2
  -- At the last vertex `v_last = p[Lmax - 1]`, degree in `supp c` is `≥ 2`, so pick an edge
  -- `e_new ∈ supp c` incident to `v_last` different from `{p[Lmax - 2], p[Lmax - 1]}`!
  let v_last : V := p[Lmax - 1]'(by omega)
  let v_prev : V := p[Lmax - 2]'(by omega)
  have he_prev : ({v_prev, v_last} : Finset V) ∈ oneChainSupp K c := by
    have := hstep (Lmax - 2) (by omega)
    have hidx : Lmax - 2 + 1 = Lmax - 1 := by omega
    simpa [v_prev, v_last, hidx] using this
  have hdeg := hdeg2 v_last ⟨{v_prev, v_last}, he_prev, by simp⟩
  have hex_other : ∃ e ∈ (oneChainSupp K c).filter (fun e => v_last ∈ e),
      e ≠ {v_prev, v_last} := by
    have hgt1 : 1 < ((oneChainSupp K c).filter (fun e => v_last ∈ e)).card := by omega
    obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp hgt1
    by_cases h1 : e₁ = {v_prev, v_last}
    · exact ⟨e₂, he₂, fun h2 => hne12 (h1.trans h2.symm)⟩
    · exact ⟨e₁, he₁, h1⟩
  obtain ⟨e_new, he_new_f, he_new_ne⟩ := hex_other
  obtain ⟨he_new_supp, hv_last_in⟩ := mem_filter.mp he_new_f
  have he_new_1 := (mem_filter.mp he_new_supp).1
  obtain ⟨a, b, hab, he_new_eq⟩ := Finset.card_eq_two.mp ((K.mem_facesOfDim 1).mp he_new_1).2
  have hex_w : ∃ w : V, w ≠ v_last ∧ w ≠ v_prev ∧ ({v_last, w} : Finset V) = e_new := by
    rw [he_new_eq] at hv_last_in he_new_ne ⊢
    rcases mem_insert.mp hv_last_in with rfl | hvb
    · refine ⟨b, hab.symm, fun h => he_new_ne (by rw [h, pair_comm]), rfl⟩
    · rw [mem_singleton.mp hvb] at he_new_ne ⊢
      refine ⟨a, hab, fun h => he_new_ne (by rw [h]), pair_comm b a⟩
  obtain ⟨w, hw_last, hw_prev, hw_edge⟩ := hex_w
  -- By maximality of `p`, `w` must already belong to `p`!
  have hw_mem_p : w ∈ p := by
    by_contra hnot
    have hvalid_ext : ValidPath (p ++ [w]) := by
      refine ⟨?_, by simp; omega, fun j hj => ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnodup, List.nodup_singleton w, fun x hx y hy => by
          rw [List.mem_singleton.mp hy]; exact fun h => hnot (h ▸ hx)⟩
      · simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j + 1 < p.length
        · have h1 : (p ++ [w])[j] = p[j] := List.getElem_append_left (by omega)
          have h2 : (p ++ [w])[j + 1] = p[j + 1] := List.getElem_append_left hlt
          rw [h1, h2]; exact hstep j hlt
        · have hj_eq : j = p.length - 1 := by omega
          have h1 : (p ++ [w])[j] = v_last := by
            rw [List.getElem_append_left (by omega)]; simp [v_last, hj_eq, hp_len]
          have h2 : (p ++ [w])[j + 1] = w := by
            rw [List.getElem_append_right (by omega)]
            have : j + 1 - p.length = 0 := by omega
            simp [this]
          rw [h1, h2, hw_edge]; exact he_new_supp
    have hmem_S : (p ++ [w]).length ∈ S_len :=
      mem_filter.mpr ⟨mem_range.mpr (by have := hbound _ hvalid_ext; omega),
        p ++ [w], hvalid_ext, rfl⟩
    have hle := Finset.le_max' S_len _ hmem_S
    simp only [List.length_append, List.length_singleton, hp_len] at hle
    omega
  obtain ⟨k0, hk0, hpk0⟩ := List.mem_iff_getElem.mp hw_mem_p
  -- Since `w ≠ v_last` and `w ≠ v_prev`, `k0 + 2 ≤ Lmax - 1`, so `p[k0], ..., p[Lmax - 1]` is a
  -- simple cycle of length `m = Lmax - k0 ≥ 3`!
  have hk0_lt : k0 + 2 ≤ Lmax - 1 := by
    have hne1 : k0 ≠ Lmax - 1 := fun h => hw_last (by rw [← hpk0]; simp [v_last, h])
    have hne2 : k0 ≠ Lmax - 2 := fun h => hw_prev (by rw [← hpk0]; simp [v_prev, h])
    omega
  let m := Lmax - k0
  have hm3 : 3 ≤ m := by omega
  let γ : SimpleCycle K :=
    { len := m
      hlen := hm3
      vertex := fun r => p[k0 + r.val]'(by omega)
      injective := fun r₁ r₂ heq => by
        have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
          (a₁ := ⟨k0 + r₁.val, by omega⟩) (a₂ := ⟨k0 + r₂.val, by omega⟩) heq
        have hval := congrArg Fin.val hidx
        dsimp only at hval
        exact Fin.ext (by omega)
      edge_mem := fun r => by
        by_cases hlast : r.val + 1 = m
        · have hnxt : (cycNext (by omega) r).val = 0 := by
            simp only [cycNext_val, hlast, Nat.mod_self]
          have h1 : p[k0 + r.val]'(by omega) = v_last := by
            simp [v_last, show k0 + r.val = Lmax - 1 by omega]
          have h2 : p[k0 + (cycNext (by omega) r).val]'(by omega) = w := by
            simp [hnxt, hpk0]
          rw [h1, h2, hw_edge]
          exact he_new_1
        · have hnxt : (cycNext (by omega) r).val = r.val + 1 := by
            simp only [cycNext_val, Nat.mod_eq_of_lt (by omega : r.val + 1 < m)]
          have h2 : k0 + (cycNext (by omega) r).val = k0 + r.val + 1 := by omega
          have he := hstep (k0 + r.val) (by omega)
          simpa [h2] using (mem_filter.mp he).1 }
  refine ⟨γ, Finset.image_subset_iff.mpr fun r _ => ?_⟩
  have hr : r.val < m := r.isLt
  change ({p[k0 + r.val]'(by omega),
      p[k0 + (cycNext (by omega : 0 < m) r).val]'(by omega)} : Finset V) ∈ oneChainSupp K c
  by_cases hlast : r.val + 1 = m
  · have hnxt : (cycNext (by omega : 0 < m) r).val = 0 := by
      simp only [cycNext_val, hlast, Nat.mod_self]
    have h1 : p[k0 + r.val]'(by omega) = v_last := by
      simp [v_last, show k0 + r.val = Lmax - 1 by omega]
    have h2 : p[k0 + (cycNext (by omega : 0 < m) r).val]'(by omega) = w := by simp [hnxt, hpk0]
    rw [h1, h2, hw_edge]; exact he_new_supp
  · have hnxt : (cycNext (by omega : 0 < m) r).val = r.val + 1 := by
      simp only [cycNext_val, Nat.mod_eq_of_lt (by omega : r.val + 1 < m)]
    have h2 : k0 + (cycNext (by omega : 0 < m) r).val = k0 + r.val + 1 := by omega
    simpa [h2] using hstep (k0 + r.val) (by omega)

/-- **Lemma `lem:homology-and-non-skipping`** (Section 6.1, `main.tex:1793-1815`):
if `K` has nontrivial `ℤ/2ℤ` `1`-homology (`∃ c, IsOneCycle K c ∧ ¬ IsOneBoundary K c`), then
there exists a `1`-non-skipping (chordless) simple cycle `γ` in `K` whose indicator `1`-chain
`γ.toOneChain` is nontrivial in `1`-homology (and has minimum support size among all non-boundary
`1`-cycles). -/
theorem exists_chordless_cycle_in_homology [DecidableEq V] (K : PureComplex V d)
    (hH : ∃ c : Finset V → ZMod 2, IsOneCycle K c ∧ ¬ IsOneBoundary K c) :
    ∃ γ : SimpleCycle K,
      γ.IsNonSkipping 1 ∧
      IsOneCycle K γ.toOneChain ∧
      ¬ IsOneBoundary K γ.toOneChain ∧
      ∀ c : Finset V → ZMod 2, IsOneCycle K c → ¬ IsOneBoundary K c →
        γ.len ≤ (oneChainSupp K c).card := by
  classical
  have hex_size : ∃ s : ℕ, ∃ c : Finset V → ZMod 2,
      IsOneCycle K c ∧ ¬ IsOneBoundary K c ∧ (oneChainSupp K c).card = s := by
    obtain ⟨c, hc, hnb⟩ := hH
    exact ⟨(oneChainSupp K c).card, c, hc, hnb, rfl⟩
  set sMin := Nat.find hex_size
  obtain ⟨c, hc, hnb, hcard0⟩ := Nat.find_spec hex_size
  have hcard : (oneChainSupp K c).card = sMin := hcard0
  have hmin : ∀ c' : Finset V → ZMod 2, IsOneCycle K c' → ¬ IsOneBoundary K c' →
      sMin ≤ (oneChainSupp K c').card := fun c' hc' hnb' =>
    Nat.find_min' hex_size ⟨c', hc', hnb', rfl⟩
  have hne : (oneChainSupp K c).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnb
    refine ⟨0, fun _ h => absurd rfl h, ?_⟩
    funext e
    have hc0 : c e = 0 := by
      by_contra hne0
      have : e ∈ oneChainSupp K c := mem_filter.mpr ⟨hc.1 e hne0, hne0⟩
      rw [hemp] at this; exact notMem_empty e this
    simp [hc0, boundary2]
  obtain ⟨γ, hγ_sub⟩ := exists_simpleCycle_subset_oneChainSupp K hc hne
  -- Show `c = γ.toOneChain` (otherwise `c = γ.toOneChain + (c + γ.toOneChain)` splits `c` into
  -- two strictly smaller `1`-cycles, contradicting minimality!).
  have hsupp_eq : oneChainSupp K c = (Finset.univ : Finset (Fin γ.len)).image γ.edge := by
    by_contra hneq
    have hss : (Finset.univ : Finset (Fin γ.len)).image γ.edge ⊂ oneChainSupp K c :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hγ_sub, fun h => hneq h.symm⟩
    have hlt1 : (oneChainSupp K γ.toOneChain).card < sMin := by
      rw [γ.card_oneChainSupp, ← hcard]
      calc γ.len = ((Finset.univ : Finset (Fin γ.len)).image γ.edge).card := by
            rw [Finset.card_image_of_injective _ γ.edge_inj, card_univ, Fintype.card_fin]
        _ < (oneChainSupp K c).card := Finset.card_lt_card hss
    have hlt2 : (oneChainSupp K (c + γ.toOneChain)).card < sMin := by
      have hsub_diff : oneChainSupp K (c + γ.toOneChain) ⊆
          oneChainSupp K c \ (Finset.univ : Finset (Fin γ.len)).image γ.edge := by
        intro e he
        obtain ⟨he1, hne0⟩ := mem_filter.mp he
        simp only [Pi.add_apply, SimpleCycle.toOneChain] at hne0
        by_cases hm : e ∈ (Finset.univ : Finset (Fin γ.len)).image γ.edge
        · exfalso
          have hce : c e = 1 := by
            have hmem := hγ_sub hm
            have hce0 := (mem_filter.mp hmem).2
            exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) (c e) hce0
          exact hne0 (by simp only [hm, hce, ↓reduceIte]; decide)
        · simp only [hm, ↓reduceIte, add_zero] at hne0
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨he1, hne0⟩, hm⟩
      calc (oneChainSupp K (c + γ.toOneChain)).card
          ≤ (oneChainSupp K c \ (Finset.univ : Finset (Fin γ.len)).image γ.edge).card :=
            Finset.card_le_card hsub_diff
        _ = sMin - γ.len := by
            rw [card_sdiff_of_subset hγ_sub, hcard, Finset.card_image_of_injective _ γ.edge_inj,
              card_univ, Fintype.card_fin]
        _ < sMin := by have := γ.hlen; omega
    have hb1 : IsOneBoundary K γ.toOneChain := by
      by_contra hnot
      have := hmin γ.toOneChain γ.toOneChain_isOneCycle hnot
      omega
    have hb2 : IsOneBoundary K (c + γ.toOneChain) := by
      by_contra hnot
      have := hmin (c + γ.toOneChain) (isOneCycle_add K hc γ.toOneChain_isOneCycle) hnot
      omega
    have hadd_cancel : c = γ.toOneChain + (c + γ.toOneChain) := by
      funext e; simp only [Pi.add_apply]
      have h2 : ∀ x y : ZMod 2, x = y + (x + y) := by decide
      exact h2 _ _
    exact hnb (hadd_cancel ▸ isOneBoundary_add K hb1 hb2)
  have hc_eq : c = γ.toOneChain := by
    funext e
    by_cases hm : e ∈ (Finset.univ : Finset (Fin γ.len)).image γ.edge
    · have hmem : e ∈ oneChainSupp K c := hsupp_eq ▸ hm
      have hne0 := (mem_filter.mp hmem).2
      have h1 : c e = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) (c e) hne0
      simp [SimpleCycle.toOneChain, hm, h1]
    · have hnot : e ∉ oneChainSupp K c := by rwa [hsupp_eq]
      have h0 : c e = 0 := by
        by_contra hne0
        exact hnot (mem_filter.mpr ⟨hc.1 e hne0, hne0⟩)
      simp [SimpleCycle.toOneChain, hm, h0]
  have hlen_eq : γ.len = sMin := by rw [← γ.card_oneChainSupp, ← hc_eq, hcard]
  refine ⟨γ, ?_, γ.toOneChain_isOneCycle, hc_eq ▸ hnb, fun c' hc' hnb' =>
    hlen_eq ▸ hmin c' hc' hnb'⟩
  -- Prove `γ` is `1`-non-skipping (chordless): any chord `{γ_u, γ_v}` splits `γ` into two strictly
  -- smaller simple cycles `γ₁, γ₂` with `γ.toOneChain = γ₁.toOneChain + γ₂.toOneChain`!
  rw [γ.isNonSkipping_one_iff_chordless]
  intro u v hch_edge
  have huv_ne : u ≠ v := by
    rintro rfl; have h2 := ((K.mem_facesOfDim 1).mp hch_edge).2; simp at h2
  by_contra hnot1
  have hdist_ge2 : 2 ≤ cycDist u v := by
    have hpos : 0 < cycDist u v := by
      rw [cycDist_eq_min]
      have hne' : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
      have h1 : 0 < (v.val + γ.len - u.val) % γ.len := by
        by_cases hcmp : u.val < v.val
        · have : (v.val + γ.len - u.val) % γ.len = v.val - u.val := by
            have h' : v.val + γ.len - u.val = γ.len + (v.val - u.val) := by omega
            rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : 0 < (u.val + γ.len - v.val) % γ.len := by
        by_cases hcmp : v.val < u.val
        · have : (u.val + γ.len - v.val) % γ.len = u.val - v.val := by
            have h' : u.val + γ.len - v.val = γ.len + (u.val - v.val) := by omega
            rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact lt_min h1 h2
    omega
  set s := (v.val + γ.len - u.val) % γ.len
  have hs_ge2 : 2 ≤ s ∧ 2 ≤ γ.len - s := by
    have h1 : cycDist u v ≤ s := min_le_left _ _
    have h2 : cycDist u v ≤ (u.val + γ.len - v.val) % γ.len := min_le_right _ _
    have hsum : s + (u.val + γ.len - v.val) % γ.len = γ.len := by
      have hne' : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
      by_cases hcmp : u.val < v.val
      · have hs1 : s = v.val - u.val := by
          simp only [s]; have h' : v.val + γ.len - u.val = γ.len + (v.val - u.val) := by omega
          rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        have hs2 : (u.val + γ.len - v.val) % γ.len = u.val + γ.len - v.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hs1, hs2]; omega
      · have hs1 : s = v.val + γ.len - u.val := Nat.mod_eq_of_lt (by omega)
        have hs2 : (u.val + γ.len - v.val) % γ.len = u.val - v.val := by
          have h' : u.val + γ.len - v.val = γ.len + (u.val - v.val) := by omega
          rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hs1, hs2]; omega
    omega
  -- Define `γ₁` (length `s + 1 < γ.len`): `u, u+1, ..., v, u` and `γ₂` (length `γ.len - s + 1 <
  -- γ.len`):
  -- `v, v+1, ..., u, v`.
  have hmk_arc : ∀ (x y : Fin γ.len) (r : ℕ), 2 ≤ r → r + 2 ≤ γ.len →
      y = ⟨(x.val + r) % γ.len, Nat.mod_lt _ (by omega)⟩ →
      ({γ.vertex x, γ.vertex y} : Finset V) ∈ K.facesOfDim 1 →
      ∃ γ_arc : SimpleCycle K, γ_arc.len = r + 1 ∧
        ∀ e : Finset V, γ_arc.toOneChain e =
          if e = {γ.vertex x, γ.vertex y} ∨
              ∃ t : Fin r, e = γ.edge ⟨(x.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩
          then 1 else 0 := by
    intro x y r hr2 hrm hy_eq hxy_edge
    let γ_arc : SimpleCycle K :=
      { len := r + 1
        hlen := by omega
        vertex := fun t => γ.vertex ⟨(x.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩
        injective := fun t₁ t₂ heq => by
          have hv := congrArg Fin.val (γ.injective heq)
          dsimp only at hv
          have hx := x.isLt
          have hlt1 : t₁.val < γ.len := by omega
          have hlt2 : t₂.val < γ.len := by omega
          ext
          by_cases h1 : x.val + t₁.val < γ.len <;> by_cases h2 : x.val + t₂.val < γ.len
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
          · rw [Nat.mod_eq_of_lt h1] at hv
            have h2' : (x.val + t₂.val) % γ.len = x.val + t₂.val - γ.len := by
              have h' : x.val + t₂.val = γ.len + (x.val + t₂.val - γ.len) := by omega
              conv_lhs => rw [h']
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [h2'] at hv; omega
          · rw [Nat.mod_eq_of_lt h2] at hv
            have h1' : (x.val + t₁.val) % γ.len = x.val + t₁.val - γ.len := by
              have h' : x.val + t₁.val = γ.len + (x.val + t₁.val - γ.len) := by omega
              conv_lhs => rw [h']
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [h1'] at hv; omega
          · have h1' : (x.val + t₁.val) % γ.len = x.val + t₁.val - γ.len := by
              have h' : x.val + t₁.val = γ.len + (x.val + t₁.val - γ.len) := by omega
              conv_lhs => rw [h']
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            have h2' : (x.val + t₂.val) % γ.len = x.val + t₂.val - γ.len := by
              have h' : x.val + t₂.val = γ.len + (x.val + t₂.val - γ.len) := by omega
              conv_lhs => rw [h']
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [h1', h2'] at hv; omega
        edge_mem := fun t => by
          by_cases hlast : t.val = r
          · have hnxt : (cycNext (by omega) t).val = 0 := by
              simp only [cycNext_val, hlast, Nat.mod_self]
            have h1 : (⟨(x.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ : Fin γ.len) = y := by
              ext; dsimp only; rw [hlast, hy_eq]
            have h2 : (⟨(x.val + (cycNext (by omega) t).val) % γ.len,
                Nat.mod_lt _ (by omega)⟩ : Fin γ.len) = x := by
              ext; simp [hnxt, Nat.mod_eq_of_lt x.isLt]
            rw [h1, h2, pair_comm]; exact hxy_edge
          · have hnxt : (cycNext (by omega) t).val = t.val + 1 := by
              simp only [cycNext_val, Nat.mod_eq_of_lt (by omega : t.val + 1 < r + 1)]
            have hnext_eq :
                (⟨(x.val + (cycNext (by omega) t).val) % γ.len,
                  Nat.mod_lt _ (by omega)⟩ : Fin γ.len) =
                cycNext (by omega) ⟨(x.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
              ext; dsimp only; rw [hnxt]; simp only [cycNext_val]
              conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [Nat.add_assoc]
            rw [hnext_eq]; exact γ.edge_mem _ }
    refine ⟨γ_arc, rfl, fun e => ?_⟩
    simp only [SimpleCycle.toOneChain]
    have hiff : e ∈ (Finset.univ : Finset (Fin γ_arc.len)).image γ_arc.edge ↔
        e = {γ.vertex x, γ.vertex y} ∨
          ∃ t : Fin r, e = γ.edge ⟨(x.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        have ht : t.val < r + 1 := t.isLt
        by_cases hlast : t.val = r
        · left
          have hnxt : (cycNext (by omega : 0 < r + 1) t).val = 0 := by
            simp only [cycNext_val, hlast, Nat.mod_self]
          have h1 : (⟨(x.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ : Fin γ.len) = y := by
            ext; dsimp only; rw [hlast, hy_eq]
          have h2 : (⟨(x.val + (cycNext (by omega : 0 < r + 1) t).val) % γ.len,
              Nat.mod_lt _ (by omega)⟩ : Fin γ.len) = x := by
            ext; simp [hnxt, Nat.mod_eq_of_lt x.isLt]
          change ({γ.vertex _, γ.vertex _} : Finset V) = _
          rw [h1, h2, pair_comm]
        · right
          refine ⟨⟨t.val, by omega⟩, ?_⟩
          have hnxt : (cycNext (by omega : 0 < r + 1) t).val = t.val + 1 := by
            simp only [cycNext_val, Nat.mod_eq_of_lt (by omega : t.val + 1 < r + 1)]
          have hnext_eq :
              (⟨(x.val + (cycNext (by omega : 0 < r + 1) t).val) % γ.len,
                Nat.mod_lt _ (by omega)⟩ : Fin γ.len) =
              cycNext (by omega) ⟨(x.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp only; rw [hnxt]; simp only [cycNext_val]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [Nat.add_assoc]
          change ({γ.vertex _, γ.vertex _} : Finset V) = _
          rw [hnext_eq]; rfl
      · rintro (rfl | ⟨t, rfl⟩)
        · refine ⟨(⟨r, by omega⟩ : Fin (r + 1)), ?_⟩
          have hnxt : (cycNext (by omega) (⟨r, by omega⟩ : Fin (r + 1))).val = 0 := by
            simp only [cycNext_val, Nat.mod_self]
          have h2 : (⟨(x.val + (cycNext (by omega) (⟨r, by omega⟩ : Fin (r + 1))).val) % γ.len,
              Nat.mod_lt _ (by omega)⟩ : Fin γ.len) = x := by
            ext; simp [hnxt, Nat.mod_eq_of_lt x.isLt]
          change ({γ.vertex _, γ.vertex _} : Finset V) = _
          rw [← hy_eq, h2, pair_comm]
        · refine ⟨(⟨t.val, by omega⟩ : Fin (r + 1)), ?_⟩
          have hnxt : (cycNext (by omega) (⟨t.val, by omega⟩ : Fin (r + 1))).val = t.val + 1 := by
            simp only [cycNext_val, Nat.mod_eq_of_lt (by omega : t.val + 1 < r + 1)]
          have hnext_eq :
              (⟨(x.val + (cycNext (by omega) (⟨t.val, by omega⟩ : Fin (r + 1))).val) % γ.len,
                Nat.mod_lt _ (by omega)⟩ : Fin γ.len) =
              cycNext (by omega) ⟨(x.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp only; rw [hnxt]; simp only [cycNext_val]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [Nat.add_assoc]
          change ({γ.vertex _, γ.vertex _} : Finset V) = _
          rw [hnext_eq]; rfl
    simp [hiff]
  have hv_eq : v = ⟨(u.val + s) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
    ext; simp only [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : u.val + (v.val + γ.len - u.val) = γ.len + v.val := by omega
    rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]
  have hu_eq : u = ⟨(v.val + (γ.len - s)) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
    ext; dsimp only; rw [hv_eq]; dsimp only
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : u.val + s + (γ.len - s) = γ.len + u.val := by omega
    rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt u.isLt]
  obtain ⟨γ₁, hlen1, hchain1⟩ := hmk_arc u v s hs_ge2.1 (by omega) hv_eq hch_edge
  obtain ⟨γ₂, hlen2, hchain2⟩ := hmk_arc v u (γ.len - s) hs_ge2.2 (by omega) hu_eq
    (by rwa [pair_comm])
  -- Both `γ₁` and `γ₂` have strictly fewer than `sMin` edges, so both are `1`-boundaries!
  have hb1 : IsOneBoundary K γ₁.toOneChain := by
    by_contra hnot
    have := hmin γ₁.toOneChain γ₁.toOneChain_isOneCycle hnot
    rw [γ₁.card_oneChainSupp, hlen1] at this; omega
  have hb2 : IsOneBoundary K γ₂.toOneChain := by
    by_contra hnot
    have := hmin γ₂.toOneChain γ₂.toOneChain_isOneCycle hnot
    rw [γ₂.card_oneChainSupp, hlen2] at this; omega
  -- And `γ.toOneChain = γ₁.toOneChain + γ₂.toOneChain`, contradicting `¬ IsOneBoundary K c`!
  have hsum_eq : γ.toOneChain = γ₁.toOneChain + γ₂.toOneChain := by
    funext e
    simp only [Pi.add_apply, hchain1 e, hchain2 e, pair_comm (γ.vertex v) (γ.vertex u)]
    have hch_not_cycle : ∀ r : Fin γ.len, e = γ.edge r → e ≠ {γ.vertex u, γ.vertex v} := by
      intro r hr heq
      rw [hr] at heq
      have h1 : γ.vertex u ∈ γ.edge r := heq ▸ mem_insert_self _ _
      have h2 : γ.vertex v ∈ γ.edge r := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [SimpleCycle.mem_edge_iff] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact huv_ne ((γ.injective h1).trans (γ.injective h2).symm)
      · have hd := cycDist_next γ.hlen r
        have h1' := γ.injective h1; have h2' := γ.injective h2
        rw [← h2', ← h1'] at hd; exact hnot1 hd
      · have hd := cycDist_next γ.hlen r
        have h1' := γ.injective h1; have h2' := γ.injective h2
        rw [← h1', ← h2', cycDist_comm] at hd; exact hnot1 hd
      · exact huv_ne ((γ.injective h1).trans (γ.injective h2).symm)
    by_cases hch_e : e = {γ.vertex u, γ.vertex v}
    · have hnot_mem : e ∉ (Finset.univ : Finset (Fin γ.len)).image γ.edge := by
        simp only [mem_image, mem_univ, true_and, not_exists]
        intro r hr; exact hch_not_cycle r hr.symm hch_e
      change (if e ∈ (Finset.univ : Finset (Fin γ.len)).image γ.edge then (1 : ZMod 2) else 0) = _
      rw [ite_eq_right hnot_mem]
      simp only [hch_e, true_or, ↓reduceIte]
      decide
    · simp only [hch_e, false_or, SimpleCycle.toOneChain]
      by_cases hmem : e ∈ (Finset.univ : Finset (Fin γ.len)).image γ.edge
      · obtain ⟨r, _, rfl⟩ := mem_image.mp hmem
        simp only [hmem, ↓reduceIte]
        set d_ur := (r.val + γ.len - u.val) % γ.len
        have hr_eq : r = ⟨(u.val + d_ur) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only [d_ur]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u.val + (r.val + γ.len - u.val) = γ.len + r.val := by omega
          rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
        have hd_lt : d_ur < γ.len := Nat.mod_lt _ (by omega)
        have hdisj : ∀ (t₁ : Fin s) (t₂ : Fin (γ.len - s)),
            (⟨(u.val + t₁.val) % γ.len, Nat.mod_lt _ (by omega)⟩ : Fin γ.len) ≠
            ⟨(v.val + t₂.val) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
          intro t₁ t₂ heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          rw [hv_eq] at hv; dsimp only at hv
          conv_rhs at hv => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_assoc] at hv
          have hu := u.isLt
          have h1 : t₁.val < γ.len := by omega
          have h2 : s + t₂.val < γ.len := by omega
          have hneq_t : t₁.val ≠ s + t₂.val := by omega
          by_cases hu1 : u.val + t₁.val < γ.len <;> by_cases hu2 : u.val + (s + t₂.val) < γ.len
          · rw [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hu2] at hv; omega
          · rw [Nat.mod_eq_of_lt hu1] at hv
            have : (u.val + (s + t₂.val)) % γ.len = u.val + (s + t₂.val) - γ.len := by
              have h' : u.val + (s + t₂.val) = γ.len + (u.val + (s + t₂.val) - γ.len) := by omega
              conv_lhs => rw [h']
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [this] at hv; omega
          · rw [Nat.mod_eq_of_lt hu2] at hv
            have : (u.val + t₁.val) % γ.len = u.val + t₁.val - γ.len := by
              have h' : u.val + t₁.val = γ.len + (u.val + t₁.val - γ.len) := by omega
              conv_lhs => rw [h']
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [this] at hv; omega
          · have h1' : (u.val + t₁.val) % γ.len = u.val + t₁.val - γ.len := by
              have h' : u.val + t₁.val = γ.len + (u.val + t₁.val - γ.len) := by omega
              conv_lhs => rw [h']
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            have h2' : (u.val + (s + t₂.val)) % γ.len = u.val + (s + t₂.val) - γ.len := by
              have h' : u.val + (s + t₂.val) = γ.len + (u.val + (s + t₂.val) - γ.len) := by omega
              conv_lhs => rw [h']
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [h1', h2'] at hv; omega
        by_cases hlt : d_ur < s
        · have h1 : ∃ t : Fin s,
              γ.edge r = γ.edge ⟨(u.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ :=
            ⟨⟨d_ur, hlt⟩, congrArg γ.edge hr_eq⟩
          have h2 : ¬ ∃ t : Fin (γ.len - s),
              γ.edge r = γ.edge ⟨(v.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
            rintro ⟨t₂, ht₂⟩
            exact hdisj ⟨d_ur, hlt⟩ t₂ (hr_eq.symm.trans (γ.edge_inj ht₂))
          simp [h1, h2]
        · have h2 : ∃ t : Fin (γ.len - s),
              γ.edge r = γ.edge ⟨(v.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
            refine ⟨⟨d_ur - s, by omega⟩, congrArg γ.edge ?_⟩
            have hr_val := congrArg Fin.val hr_eq
            have hv_val := congrArg Fin.val hv_eq
            ext; dsimp only at hr_val hv_val ⊢
            rw [hr_val, hv_val]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          have h1 : ¬ ∃ t : Fin s,
              γ.edge r = γ.edge ⟨(u.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
            rintro ⟨t₁, ht₁⟩
            obtain ⟨t₂, ht₂⟩ := h2
            exact hdisj t₁ t₂ ((γ.edge_inj ht₁).symm.trans (γ.edge_inj ht₂))
          simp [h1, h2]
      · have h1 : ¬ ∃ t : Fin s,
            e = γ.edge ⟨(u.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
          rintro ⟨t, rfl⟩; exact hmem (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
        have h2 : ¬ ∃ t : Fin (γ.len - s),
            e = γ.edge ⟨(v.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
          rintro ⟨t, rfl⟩; exact hmem (mem_image.mpr ⟨_, mem_univ _, rfl⟩)
        simp [hmem, h1, h2]
  exact hnb (hc_eq ▸ hsum_eq ▸ isOneBoundary_add K hb1 hb2)

/-- Corollary (Section 6.1, `main.tex:1816-1821`):
if `K` has nontrivial `ℤ/2ℤ` `1`-homology and every non-boundary `1`-cycle has support size at
least `L`, then testing `2`-agreement on `K(1)` requires at least `L` queries. -/
theorem homology_lower_bound [DecidableEq V] {R : Type*} [Fintype R] [Nonempty R]
    (K : PureComplex V d) {L p : ℕ}
    (hH : ∃ c : Finset V → ZMod 2, IsOneCycle K c ∧ ¬ IsOneBoundary K c)
    (hmin : ∀ c : Finset V → ZMod 2, IsOneCycle K c → ¬ IsOneBoundary K c →
      L ≤ (oneChainSupp K c).card)
    (hp : p < L) :
    ∃ F_bad : ListAssignment V 2,
      ¬ IsAgreeingListAssignment K 1 2 F_bad ∧
      (¬ ∃ T : RandomizedQueryTester (Finset V) (Fin 2 → V → ZMod 2) R p,
        (∀ G : ListAssignment V 2, IsAgreeingListAssignment K 1 2 G →
          T.acceptProb (faceOracle G) = 1) ∧
        T.acceptProb (faceOracle F_bad) < 1) ∧
      (¬ ∃ T : RandomizedQueryTester (Finset V × Fin 2) (V → ZMod 2) R p,
        (∀ G : ListAssignment V 2, IsAgreeingListAssignment K 1 2 G →
          T.acceptProb (sliceOracle G) = 1) ∧
        T.acceptProb (sliceOracle F_bad) < 1) := by
  obtain ⟨γ, hch, hcyc, hnb, _⟩ := exists_chordless_cycle_in_homology K hH
  have hL : L ≤ γ.len := by
    have := hmin γ.toOneChain hcyc hnb
    rwa [γ.card_oneChainSupp] at this
  have hplt : (p : ℝ) < (γ.len : ℝ) / (1 : ℕ) := by
    simp only [Nat.cast_one, div_one]; exact_mod_cast (by omega : p < γ.len)
  exact γ.cycle_lower_bound le_rfl hch hplt

private def wheel8Tri (i : Fin 8) : Finset (Fin 9) :=
  {(8 : Fin 9), ⟨i.val, by omega⟩, ⟨(i.val + 1) % 8, by omega⟩}

private theorem card_wheel8Tri (i : Fin 8) : (wheel8Tri i).card = 3 := by
  fin_cases i <;> decide

private theorem wheel8_spoke_count (j : Fin 8) :
    (if ({(8 : Fin 9), ⟨j.val, by omega⟩} : Finset (Fin 9)) ∈
        (Finset.univ : Finset (Fin 8)).image (fun r : Fin 8 =>
          ({⟨r.val, by omega⟩, ⟨(r.val + 1) % 8, by omega⟩} : Finset (Fin 9)))
      then (1 : ZMod 2) else 0) =
    ((((Finset.univ : Finset (Fin 8)).image wheel8Tri).filter
      (fun τ => ({(8 : Fin 9), ⟨j.val, by omega⟩} : Finset (Fin 9)) ⊆ τ)).card :
        ZMod 2) := by
  fin_cases j <;> decide

private theorem wheel8_rim_count (j : Fin 8) :
    (if ({⟨j.val, by omega⟩, ⟨(j.val + 1) % 8, by omega⟩} : Finset (Fin 9)) ∈
        (Finset.univ : Finset (Fin 8)).image (fun r : Fin 8 =>
          ({⟨r.val, by omega⟩, ⟨(r.val + 1) % 8, by omega⟩} : Finset (Fin 9)))
      then (1 : ZMod 2) else 0) =
    ((((Finset.univ : Finset (Fin 8)).image wheel8Tri).filter
      (fun τ => ({⟨j.val, by omega⟩, ⟨(j.val + 1) % 8, by omega⟩} :
        Finset (Fin 9)) ⊆ τ)).card : ZMod 2) := by
  fin_cases j <;> decide

/-- Example (Section 6.1, `main.tex:1828-1852`): the `2`-dimensional wheel complex `W₈` on `Fin 9`
(center `8`, rim `0..7`, triangles `{8, i, (i+1)%8}`): its rim `8`-cycle is `1`-non-skipping
(chordless) AND is a `1`-boundary (`∂₂ 1`). -/
def wheel8 : PureComplex (Fin 9) 2 where
  toComplex :=
    { faces := {σ : Finset (Fin 9) | σ.Nonempty ∧ ∃ i : Fin 8, σ ⊆ wheel8Tri i}
      isRelLowerSet_faces := by
        rintro σ ⟨hne, i, hsub⟩
        exact ⟨hne, fun τ hτσ hτne => ⟨hτne, i, hτσ.trans hsub⟩⟩ }
  finite_faces := Set.toFinite _
  card_le := by
    rintro σ ⟨_, i, hsub⟩
    exact (Finset.card_le_card hsub).trans (card_wheel8Tri i).le
  exists_top_superset := by
    rintro σ ⟨_, i, hsub⟩
    exact ⟨wheel8Tri i, ⟨insert_nonempty _ _, i, Subset.rfl⟩, card_wheel8Tri i, hsub⟩
  exists_top := ⟨wheel8Tri 0, ⟨insert_nonempty _ _, 0, Subset.rfl⟩, card_wheel8Tri 0⟩

/-- Theorem (Section 6.1, `main.tex:1828-1852`): the rim `8`-cycle of `wheel8` is `1`-non-skipping
(chordless) and is a `1`-boundary (`∂₂ 1`). -/
theorem wheel8_rim_chordless_and_boundary :
    ∃ γ : SimpleCycle wheel8,
      γ.len = 8 ∧ γ.IsNonSkipping 1 ∧ IsOneBoundary wheel8 γ.toOneChain := by
  let γ : SimpleCycle wheel8 :=
    { len := 8
      hlen := by decide
      vertex := fun i => ⟨i.val, by omega⟩
      injective := fun i j h => Fin.ext (by simpa using congrArg Fin.val h)
      edge_mem := fun i => by
        refine (wheel8.mem_facesOfDim 1).mpr ⟨⟨insert_nonempty _ _, i, ?_⟩,
          Finset.card_pair fun h => cycNext_ne_self (by decide) i (Fin.ext (by
            simpa [cycNext_val] using (congrArg Fin.val h).symm))⟩
        intro x hx
        simp only [wheel8Tri, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl) }
  refine ⟨γ, rfl, (γ.isNonSkipping_one_iff_chordless).mpr ?_, ?_⟩
  · intro a b hedge
    obtain ⟨⟨_, i, hsub⟩, _⟩ := (wheel8.mem_facesOfDim 1).mp hedge
    have hcard : ({γ.vertex a, γ.vertex b} : Finset (Fin 9)).card = 2 :=
      ((wheel8.mem_facesOfDim 1).mp hedge).2
    have hab : a ≠ b := by
      rintro rfl; rw [Finset.pair_eq_singleton, card_singleton] at hcard; omega
    have ha : γ.vertex a ∈ wheel8Tri i := hsub (mem_insert_self _ _)
    have hb : γ.vertex b ∈ wheel8Tri i := hsub (mem_insert_of_mem (mem_singleton_self _))
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      first | exact (by decide) | (exfalso; revert ha hb hab; decide)
  · -- The rim `8`-cycle is the boundary of the all-`1` `2`-chain on `wheel8(2)`!
    let t : Finset (Fin 9) → ZMod 2 := fun τ => if τ ∈ wheel8.facesOfDim 2 then 1 else 0
    refine ⟨t, fun τ hτ => by by_contra h; exact hτ (by simp [t, h]), ?_⟩
    funext e
    by_cases he1 : e ∈ wheel8.facesOfDim 1
    · have h2 : e.card = 2 := ((wheel8.mem_facesOfDim 1).mp he1).2
      obtain ⟨⟨_, i, hsub⟩, _⟩ := (wheel8.mem_facesOfDim 1).mp he1
      have htri_eq : wheel8.facesOfDim 2 = (Finset.univ : Finset (Fin 8)).image wheel8Tri := by
        ext τ; simp only [wheel8.mem_facesOfDim, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, j, hτsub⟩, hτ3⟩
          exact ⟨j, (Finset.eq_of_subset_of_card_le hτsub (by rw [hτ3, card_wheel8Tri j])).symm⟩
        · rintro ⟨j, rfl⟩
          exact ⟨⟨insert_nonempty _ _, j, Subset.rfl⟩, card_wheel8Tri j⟩
      have hbd2 : boundary2 wheel8 t e =
          (((wheel8.facesOfDim 2).filter (fun τ => e ⊆ τ)).card : ZMod 2) := by
        simp only [boundary2, he1, ↓reduceIte]
        have h1 : ∀ τ ∈ (wheel8.facesOfDim 2).filter (fun τ => e ⊆ τ), t τ = 1 := fun τ hτ => by
          simp [t, (mem_filter.mp hτ).1]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hbd2, htri_eq]
      have h3cases : e = {(8 : Fin 9), ⟨i.val, by omega⟩} ∨
          e = {(8 : Fin 9), ⟨(i.val + 1) % 8, by omega⟩} ∨
          e = {⟨i.val, by omega⟩, ⟨(i.val + 1) % 8, by omega⟩} := by
        have hsd1 : (wheel8Tri i \ e).card = 1 := by
          rw [card_sdiff_of_subset hsub, card_wheel8Tri i, h2]
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd1
        have hxmem : x ∈ wheel8Tri i := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
        have he_eq : e = (wheel8Tri i).erase x := by
          ext y; simp only [mem_erase]
          constructor
          · intro hy
            refine ⟨fun hyx => (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2 (hyx ▸ hy), hsub hy⟩
          · rintro ⟨hyx, hy3⟩
            by_contra hnot
            have : y ∈ wheel8Tri i \ e := mem_sdiff.mpr ⟨hy3, hnot⟩
            rw [hx, mem_singleton] at this; exact hyx this
        rw [he_eq]
        fin_cases i <;> simp only [wheel8Tri, mem_insert, mem_singleton] at hxmem <;>
          rcases hxmem with rfl | rfl | rfl <;> decide
      have hrim : (Finset.univ : Finset (Fin γ.len)).image γ.edge =
          (Finset.univ : Finset (Fin 8)).image (fun r : Fin 8 =>
            ({⟨r.val, by omega⟩, ⟨(r.val + 1) % 8, by omega⟩} : Finset (Fin 9))) := by
        ext x; simp only [SimpleCycle.edge_eq_pair, mem_image, mem_univ, true_and, γ, cycNext_val]
      simp only [SimpleCycle.toOneChain, hrim]
      rcases h3cases with heq | heq | heq
      · rw [heq]; exact wheel8_spoke_count i
      · rw [heq]; exact wheel8_spoke_count ⟨(i.val + 1) % 8, Nat.mod_lt _ (by decide)⟩
      · rw [heq]; exact wheel8_rim_count i
    · have hnot : e ∉ (Finset.univ : Finset (Fin γ.len)).image γ.edge := by
        rintro hmem
        obtain ⟨r, _, rfl⟩ := mem_image.mp hmem
        exact he1 (γ.edge_mem r)
      simp [SimpleCycle.toOneChain, hnot, boundary2, he1]

end Papers.arxiv_2210_15714
