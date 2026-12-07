module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolai Karol, "An existence criterion for a cycle such that the vertex set beyond this cycle is
independent", arXiv:2203.13549 (v3), https://arxiv.org/abs/2203.13549. Original paper copyright (c)
2020 Nikolai Karol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2203_13549.Defs
import Papers.arxiv_2203_13549.WalkSurgery

/-!
# Case 2 Auxiliary Claims for Independent-Complement Cycles

This module formalizes the auxiliary claims used in Case 2 of the main proof in Nikolai Karol,
*An existence criterion for a cycle such that the vertex set beyond this cycle is independent*
(`arXiv:2203.13549v3`, `publicationeng21.11.tex`, lines 404–500):
inequality `(2)` (`3 * r ≤ 2 * n`), Claim 3(a)–(b) bounding neighbors on `T` of endpoints (and
vertices when `G(H)` is Hamiltonian), and Claim 4 proving that `G(V(H))` admits a Hamiltonian cycle.

## Main declarations

- `Papers.arxiv_2203_13549.caseTwo_three_mul_length_le_two_mul_card`: inequality `(2)` showing
  `3 * c.length ≤ 2 * Fintype.card V` in Case 2 under `Fintype.card V ≤ 3 * G.minDegree`.
- `Papers.arxiv_2203_13549.claimThree_a`: Claim 3(a), showing each endpoint of the complementing
  path `h` has at most `c.length / 3` neighbors in `c`.
- `Papers.arxiv_2203_13549.claimThree_b`: Claim 3(b), showing every vertex of `h` has at most
  `c.length / 3` neighbors in `c` whenever `G.induce {v | v ∈ h.support}` admits a Hamiltonian
  cycle.
- `Papers.arxiv_2203_13549.claimFour`: Claim 4, showing `G.induce {v | v ∈ h.support}` admits a
  Hamiltonian cycle in Case 2 under `Fintype.card V + 2 ≤ 3 * G.minDegree` and
  `Fintype.card V ≤ 2 * c.length`.

## Source correspondence

- Inequality `(2)` (`publicationeng21.11.tex`, lines 404–408):
  `Papers.arxiv_2203_13549.caseTwo_three_mul_length_le_two_mul_card`
- Claim 3 (`publicationeng21.11.tex`, lines 410–452):
  `Papers.arxiv_2203_13549.claimThree_a`, `Papers.arxiv_2203_13549.claimThree_b`
- Claim 4 (`publicationeng21.11.tex`, lines 462–498):
  `Papers.arxiv_2203_13549.claimFour`
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2203_13549

/-! ### Private modular and counting helpers -/

private lemma add_mod_eq_iff {r a b c : ℕ} (hb : b < r) (hc : c < r) :
    (a + b) % r = (a + c) % r ↔ b = c := by
  constructor
  · intro h
    have h' : (a % r + b) % r = (a % r + c) % r := by
      simpa [Nat.add_mod] using h
    have ha : a % r < r := Nat.mod_lt a (by omega)
    by_cases h1 : a % r + b < r <;> by_cases h2 : a % r + c < r
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'
      omega
    · have h2' : (a % r + c) % r = a % r + c - r := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, h2'] at h'
      omega
    · have h1' : (a % r + b) % r = a % r + b - r := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', Nat.mod_eq_of_lt h2] at h'
      omega
    · have h1' : (a % r + b) % r = a % r + b - r := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2' : (a % r + c) % r = a % r + c - r := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at h'
      omega
  · rintro rfl
    rfl

private lemma add_mod_left_eq_iff {r a b c : ℕ} (ha : a < r) (hb : b < r) :
    (a + c) % r = (b + c) % r ↔ a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c, add_mod_eq_iff ha hb]

private lemma cycDist_props {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    let d := (j.val + r - i.val) % r
    1 ≤ d ∧ d < r ∧ (i.val + d) % r = j.val := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  dsimp only
  by_cases hlt : i.val < j.val
  · have hd : (j.val + r - i.val) % r = j.val - i.val := by
      rw [show j.val + r - i.val = (j.val - i.val) + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hd]
    refine ⟨by omega, by omega, ?_⟩
    rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  · have hd : (j.val + r - i.val) % r = j.val + r - i.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [hd]
    refine ⟨by omega, by omega, ?_⟩
    rw [show i.val + (j.val + r - i.val) = j.val + r by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma one_le_path_length_of_not_hasIndepComplementCycle {V : Type*} [Finite V]
    {G : SimpleGraph V} (hno : ¬ HasIndepComplementCycle G) {u a b : V} {c : G.Walk u u}
    {h : G.Walk a b} (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support) :
    1 ≤ h.length := by
  have := Fintype.ofFinite V
  by_contra hlt
  have hlen0 : h.length = 0 := by omega
  have hcard := HasCyclePathDecomp.card_eq hc hh hdisj hcov
  exact hno (Walk.IsCycle.hasIndepComplementCycle_of_card_sub_one_le_length hc (by omega))

private lemma ncard_cycle_neighbors_eq_filter_card {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} {c : G.Walk u u} {r : ℕ} {f : Fin r → V}
    (hf : Function.Injective f) (hsupp : ∀ v, v ∈ c.support ↔ v ∈ Set.range f) (x : V) :
    {t : V | t ∈ c.support ∧ G.Adj x t}.ncard =
      (Finset.univ.filter fun i : Fin r ↦ G.Adj x (f i)).card := by
  classical
  have hset : ({t : V | t ∈ c.support ∧ G.Adj x t} : Set V) =
      f '' ↑(Finset.univ.filter fun i : Fin r ↦ G.Adj x (f i)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, hsupp t, Set.mem_range]
    constructor
    · rintro ⟨⟨i, rfl⟩, hadj⟩
      exact ⟨i, hadj, rfl⟩
    · rintro ⟨i, hadj, rfl⟩
      exact ⟨⟨i, rfl⟩, hadj⟩
  rw [hset, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]

private lemma degree_eq_ncard_cycle_add_induce_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    {x : V} (hx : x ∈ h.support) :
    G.degree x =
      {t : V | t ∈ c.support ∧ G.Adj x t}.ncard +
        (G.induce {v : V | v ∈ h.support}).degree ⟨x, hx⟩ := by
  let S : Set V := {v : V | v ∈ h.support}
  have hmap := G.map_neighborFinset_induce (s := S) ⟨x, hx⟩
  have hcard_ind : (G.induce S).degree ⟨x, hx⟩ = (G.neighborFinset x ∩ S.toFinset).card := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S)),
      hmap]
  have hsub_disj : Disjoint (G.neighborFinset x ∩ {v : V | v ∈ c.support}.toFinset)
      (G.neighborFinset x ∩ S.toFinset) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_inter, Set.mem_toFinset] at hv1 hv2
    exact hdisj v hv1.2 hv2.2
  have hunion : G.neighborFinset x =
      (G.neighborFinset x ∩ {v : V | v ∈ c.support}.toFinset) ∪
        (G.neighborFinset x ∩ S.toFinset) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, Set.mem_toFinset]
    constructor
    · intro hadj
      rcases hcov v with hvc | hvh
      · exact Or.inl ⟨hadj, hvc⟩
      · exact Or.inr ⟨hadj, hvh⟩
    · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
  have hcard_cyc : {t : V | t ∈ c.support ∧ G.Adj x t}.ncard =
      (G.neighborFinset x ∩ {v : V | v ∈ c.support}.toFinset).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe,
      mem_neighborFinset, Set.mem_toFinset]
    exact and_comm
  rw [← card_neighborFinset_eq_degree, hunion, Finset.card_union_of_disjoint hsub_disj,
    hcard_ind, hcard_cyc]

private lemma card_cycle_neighbors_le_one_or_of_caseTwo {V : Type*} [Finite V]
    {G : SimpleGraph V} {u a b : V} {c : G.Walk u u}
    (hcase2 : ∀ t₁ t₂ : V, t₁ ∈ c.support → t₂ ∈ c.support → t₁ ≠ t₂ →
      G.Adj a t₁ → ¬ G.Adj b t₂) :
    {t : V | t ∈ c.support ∧ G.Adj a t}.ncard ≤ 1 ∨
      {t : V | t ∈ c.support ∧ G.Adj b t}.ncard ≤ 1 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hnot.1
  obtain ⟨s₁, hs₁, -, -, -⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hnot.2
  by_cases h1 : t₁ = s₁
  · exact hcase2 t₂ s₁ ht₂.1 hs₁.1 (fun h ↦ hne (h1.trans h.symm)) ht₂.2 hs₁.2
  · exact hcase2 t₁ s₁ ht₁.1 hs₁.1 h1 ht₁.2 hs₁.2

/-! ### Inequality `(2)` -/

/-- If a cycle `c` and a vertex-disjoint path `h : G.Walk a b` partition the vertices of a finite
simple graph `G` satisfying `Fintype.card V ≤ 3 * G.minDegree`, and no two distinct vertices of `c`
are adjacent to `a` and `b` respectively, then `3 * c.length ≤ 2 * Fintype.card V`. -/
theorem caseTwo_three_mul_length_le_two_mul_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : Fintype.card V ≤ 3 * G.minDegree)
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hcase2 : ∀ t₁ t₂ : V, t₁ ∈ c.support → t₂ ∈ c.support → t₁ ≠ t₂ →
      G.Adj a t₁ → ¬ G.Adj b t₂) :
    3 * c.length ≤ 2 * Fintype.card V := by
  classical
  have hcard_eq := HasCyclePathDecomp.card_eq hc hh hdisj hcov
  have hS_card : Fintype.card {v : V | v ∈ h.support} = h.length + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Walk.IsPath.ncard_support hh]
  have hdeg_le_of_le_one : ∀ {e : V} (he : e ∈ h.support),
      {t : V | t ∈ c.support ∧ G.Adj e t}.ncard ≤ 1 →
      G.degree e ≤ h.length + 1 := by
    intro e he hle1
    have heq := degree_eq_ncard_cycle_add_induce_degree hdisj hcov he
    have hlt : (G.induce {v : V | v ∈ h.support}).degree ⟨e, he⟩ < h.length + 1 := by
      rw [← hS_card]
      exact (G.induce {v : V | v ∈ h.support}).degree_lt_card_verts ⟨e, he⟩
    omega
  rcases card_cycle_neighbors_le_one_or_of_caseTwo hcase2 with ha_le | hb_le
  · have ha_deg := hdeg_le_of_le_one h.start_mem_support ha_le
    have hmin := G.minDegree_le_degree a
    omega
  · have hb_deg := hdeg_le_of_le_one h.end_mem_support hb_le
    have hmin := G.minDegree_le_degree b
    omega

/-! ### Private cycle–path surgery helpers for Claim 3 -/

private lemma not_exists_cycle_insert_end {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno : ¬ HasIndepComplementCycle G)
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    {u' : V} {c' : G.Walk u' u'} (hc' : c'.IsCycle) (hclen : c'.length = c.length + 1)
    (hc'supp : ∀ v, v ∈ c'.support ↔ v = b ∨ v ∈ c.support) :
    False := by
  have := Fintype.ofFinite V
  have hlen : 1 ≤ h.length :=
    one_le_path_length_of_not_hasIndepComplementCycle hno hc hh hdisj hcov
  have hnotnil : ¬ h.reverse.Nil := by
    intro hnil
    have := hnil.length_eq_zero
    rw [Walk.length_reverse] at this
    omega
  let h' : G.Walk h.reverse.snd a := h.reverse.tail
  have hh' : h'.IsPath := hh.reverse.tail
  have hh'supp : ∀ v, v ∈ h'.support ↔ v ∈ h.support ∧ v ≠ b := by
    intro v
    have hcons := Walk.cons_support_tail hnotnil
    have hnd := hh.reverse.support_nodup
    rw [← hcons, List.nodup_cons] at hnd
    have hmem : v ∈ h.reverse.support ↔ v = b ∨ v ∈ h'.support := by
      rw [← hcons, List.mem_cons]
    rw [Walk.support_reverse, List.mem_reverse] at hmem
    constructor
    · intro hv
      refine ⟨hmem.mpr (Or.inr hv), ?_⟩
      rintro rfl
      exact hnd.1 hv
    · rintro ⟨hv, hvb⟩
      exact (hmem.mp hv).resolve_left hvb
  have hdecomp : HasCyclePathDecomp G (c.length + 1) := by
    refine ⟨u', c', h.reverse.snd, a, h', hc', hclen, hh', ?_, ?_⟩
    · intro v hvc hv'
      rcases (hc'supp v).mp hvc with hvb | hvc₀
      · exact ((hh'supp v).mp hv').2 hvb
      · exact hdisj v hvc₀ ((hh'supp v).mp hv').1
    · intro v
      rcases hcov v with hvc | hvh
      · exact Or.inl ((hc'supp v).mpr (Or.inr hvc))
      · by_cases hvb : v = b
        · exact Or.inl ((hc'supp v).mpr (Or.inl hvb))
        · exact Or.inr ((hh'supp v).mpr ⟨hvh, hvb⟩)
  have hle := hrmax (c.length + 1) hdecomp
  omega

private lemma cycle_extend_by_end_contradiction {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno : ¬ HasIndepComplementCycle G)
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    {f : Fin c.length → V} (hf : Function.Injective f)
    (hadj : ∀ j : Fin c.length,
      G.Adj (f j) (f ⟨(j.val + 1) % c.length, Nat.mod_lt _ (by have := hc.three_le_length; omega)⟩))
    (hsupp : ∀ v, v ∈ c.support ↔ v ∈ Set.range f)
    (i : Fin c.length) (h1 : G.Adj b (f i))
    (h2 : G.Adj b (f ⟨(i.val + 1) % c.length,
      Nat.mod_lt _ (by have := hc.three_le_length; omega)⟩)) :
    False := by
  have hb_notMem : b ∉ Set.range f := fun hb ↦
    hdisj b ((hsupp b).mpr hb) h.end_mem_support
  obtain ⟨u', c', hc', hclen, hc'supp⟩ :=
    fin_cycle_insert hc.three_le_length f hf hadj hb_notMem i h1.symm h2
  exact not_exists_cycle_insert_end hno hc hh hdisj hcov hrmax hc' hclen fun v ↦ by
    rw [hc'supp v, hsupp v]

private lemma cycle_mid_adj_path_build_cycle {V : Type*} {G : SimpleGraph V}
    {r k : ℕ} (hr4 : 4 ≤ r)
    (f : Fin r → V) (hf : Function.Injective f)
    (hadj : ∀ j : Fin r, G.Adj (f j) (f ⟨(j.val + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (g : Fin (k + 1) → V) (hg_inj : Function.Injective g)
    (hg_adj : ∀ t : ℕ, (ht : t + 1 < k + 1) → G.Adj (g ⟨t, by omega⟩) (g ⟨t + 1, ht⟩))
    (hfg_disj : ∀ s₁ s₂, f s₁ ≠ g s₂)
    (i : Fin r) (j : Fin (k + 1)) (hj_lt : j.val < k)
    (hb3 : G.Adj (g ⟨k, by omega⟩) (f ⟨(i.val + 2) % r, Nat.mod_lt _ (by omega)⟩))
    (hb2w : G.Adj (f ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩) (g j)) :
    let L := r + (k - j.val) + 1
    ∃ (u' : V) (C : G.Walk u' u'), C.IsCycle ∧ C.length = L ∧
      ∀ v, v ∈ C.support ↔
        v ∈ Set.range f ∨ ∃ s : Fin (k + 1), j.val ≤ s.val ∧ g s = v := by
  let i₁ : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩
  let i₂ : Fin r := ⟨(i.val + 2) % r, Nat.mod_lt _ (by omega)⟩
  let b₂ := f i₁
  let m := k - j.val
  let L := r + m + 1
  let φ : Fin L → V := fun t ↦
    if ht1 : t.val < r - 1 then
      f ⟨(i.val + 2 + t.val) % r, Nat.mod_lt _ (by omega)⟩
    else if ht2 : t.val = r - 1 then
      b₂
    else
      g ⟨j.val + (t.val - r), by omega⟩
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ hEq
    dsimp only [φ] at hEq
    split_ifs at hEq with h1a h1b h2a h2b h2a' h2b'
    · exact Fin.ext ((add_mod_eq_iff (by omega) (by omega)).mp (congrArg Fin.val (hf hEq)))
    · have hval' : (i.val + 1 + (t₁.val + 1)) % r = (i.val + 1 + 0) % r := by
        simpa [i₁, show i.val + 2 + t₁.val = i.val + 1 + (t₁.val + 1) by omega] using
          congrArg Fin.val (hf hEq)
      have := (add_mod_eq_iff (by omega : t₁.val + 1 < r) (by omega : 0 < r)).mp hval'
      omega
    · exact absurd hEq (hfg_disj _ _)
    · have hval' : (i.val + 1 + 0) % r = (i.val + 1 + (t₂.val + 1)) % r := by
        simpa [i₁, show i.val + 2 + t₂.val = i.val + 1 + (t₂.val + 1) by omega] using
          congrArg Fin.val (hf hEq)
      have := (add_mod_eq_iff (by omega : 0 < r) (by omega : t₂.val + 1 < r)).mp hval'
      omega
    · exact Fin.ext (by omega)
    · exact absurd hEq (hfg_disj _ _)
    · exact absurd hEq.symm (hfg_disj _ _)
    · exact absurd hEq.symm (hfg_disj _ _)
    · have hval := congrArg Fin.val (hg_inj hEq)
      simp only at hval
      exact Fin.ext (by omega)
  have hφ_adj : ∀ t : Fin L,
      G.Adj (φ t) (φ ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht1 : t.val + 1 < r - 1
    · have hmod : (t.val + 1) % L = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hφt : φ t = f ⟨(i.val + 2 + t.val) % r, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [φ]; rw [dite_eq_left (by omega)]
      have hφt1 : φ ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ =
          f ⟨(i.val + 2 + (t.val + 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [φ]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by simp [hmod])
      rw [hφt, hφt1]
      convert hadj ⟨(i.val + 2 + t.val) % r, Nat.mod_lt _ (by omega)⟩ using 2
      apply Fin.ext
      change (i.val + 2 + (t.val + 1)) % r = ((i.val + 2 + t.val) % r + 1) % r
      rw [Nat.mod_add_mod]
      congr 1
    · by_cases ht2 : t.val + 1 = r - 1
      · have hmod : (t.val + 1) % L = r - 1 := by rw [Nat.mod_eq_of_lt (by omega), ht2]
        have hφt : φ t = f i := by
          dsimp only [φ]; rw [dite_eq_left (by omega)]; congr 1; refine Fin.ext ?_
          change (i.val + 2 + t.val) % r = i.val
          rw [show i.val + 2 + t.val = i.val + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.isLt]
        have hφt1 : φ ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = b₂ := by
          dsimp only [φ]; rw [dite_eq_right (by omega), dite_eq_left hmod]
        rw [hφt, hφt1]
        exact hadj i
      · by_cases ht3 : t.val = r - 1
        · have hmod : (t.val + 1) % L = r := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hφt : φ t = b₂ := by
            dsimp only [φ]; rw [dite_eq_right (by omega), dite_eq_left ht3]
          have hφt1 : φ ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = g j := by
            dsimp only [φ]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            congr 1; exact Fin.ext (by simp [hmod])
          rw [hφt, hφt1]
          exact hb2w
        · by_cases ht4 : t.val + 1 < L
          · have hmod : (t.val + 1) % L = t.val + 1 := Nat.mod_eq_of_lt ht4
            have hφt : φ t = g ⟨j.val + (t.val - r), by omega⟩ := by
              dsimp only [φ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            have hφt1 : φ ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ =
                g ⟨j.val + (t.val - r) + 1, by omega⟩ := by
              dsimp only [φ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              congr 1; exact Fin.ext (by simp only [hmod]; omega)
            rw [hφt, hφt1]
            exact hg_adj (j.val + (t.val - r)) (by omega)
          · have hteq : t.val = L - 1 := by omega
            have hmod : (t.val + 1) % L = 0 := by
              rw [show t.val + 1 = L by omega, Nat.mod_self]
            have hφt : φ t = g ⟨k, by omega⟩ := by
              dsimp only [φ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              congr 1; exact Fin.ext (by simp only []; omega)
            have hφt1 : φ ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = f i₂ := by
              dsimp only [φ]; rw [dite_eq_left (by omega)]
              congr 1; exact Fin.ext (by simp [i₂, hmod])
            rw [hφt, hφt1]
            exact hb3
  obtain ⟨u', C, hC, hClen, hCsupp⟩ :=
    exists_isCycle_of_fin (by omega : 3 ≤ L) φ hφ_inj hφ_adj
  refine ⟨u', C, hC, hClen, fun v ↦ ?_⟩
  rw [hCsupp]
  constructor
  · rintro ⟨t, rfl⟩
    dsimp only [φ]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨i₁, rfl⟩
    · exact Or.inr ⟨⟨j.val + (t.val - r), by omega⟩, by simp, rfl⟩
  · rintro (⟨s, rfl⟩ | ⟨s, hs, rfl⟩)
    · by_cases hsi1 : s = i₁
      · subst hsi1
        refine ⟨⟨r - 1, by omega⟩, ?_⟩
        dsimp only [φ]
        rw [dite_eq_right (by omega), dite_eq_left rfl]
      · by_cases hsi2 : s = i₂
        · subst hsi2
          exact ⟨⟨0, by omega⟩, by dsimp only [φ]; rw [dite_eq_left (by omega)]⟩
        · obtain ⟨-, hdr, hsum⟩ := cycDist_props (Ne.symm hsi2)
          have hd_ne : (s.val + r - i₂.val) % r ≠ r - 1 := by
            intro heq
            rw [heq] at hsum
            have h1 : i₁.val = s.val := by
              rw [← hsum]
              dsimp only [i₁, i₂]
              rw [Nat.mod_add_mod, show i.val + 2 + (r - 1) = (i.val + 1) + r by omega,
                Nat.add_mod_right]
            exact hsi1 (Fin.ext h1.symm)
          refine ⟨⟨(s.val + r - i₂.val) % r, by omega⟩, ?_⟩
          dsimp only [φ]
          rw [dite_eq_left (by omega)]
          congr 1
          apply Fin.ext
          change (i.val + 2 + (s.val + r - i₂.val) % r) % r = s.val
          have hidx : (i.val + 2 + (s.val + r - i₂.val) % r) % r =
              (i₂.val + (s.val + r - i₂.val) % r) % r := by
            dsimp only [i₂]; rw [Nat.mod_add_mod]
          rw [hidx, hsum]
    · refine ⟨⟨r + (s.val - j.val), by omega⟩, ?_⟩
      dsimp only [φ]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      congr 1
      exact Fin.ext (by simp only []; omega)

private lemma cycle_mid_not_adj_path_contradiction {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno : ¬ HasIndepComplementCycle G)
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (hr4 : 4 ≤ c.length)
    {f : Fin c.length → V} (hf : Function.Injective f)
    (hadj : ∀ j : Fin c.length,
      G.Adj (f j) (f ⟨(j.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩))
    (hsupp : ∀ v, v ∈ c.support ↔ v ∈ Set.range f)
    (i : Fin c.length)
    (hb3 : G.Adj b (f ⟨(i.val + 2) % c.length, Nat.mod_lt _ (by omega)⟩))
    (hnb2 : ¬ G.Adj b (f ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩))
    {w : V} (hw : w ∈ h.support)
    (hb2w : G.Adj (f ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩) w) :
    False := by
  have hlen : 1 ≤ h.length :=
    one_le_path_length_of_not_hasIndepComplementCycle hno hc hh hdisj hcov
  have hwne : w ≠ b := by
    rintro rfl
    exact hnb2 hb2w.symm
  obtain ⟨g, hg_inj, -, hgk, hg_adj, hg_supp⟩ := Walk.IsPath.exists_fin_param hh
  obtain ⟨j, hjw⟩ := (hg_supp w).mp hw
  have hj_lt : j.val < h.length := by
    have hj_le : j.val ≤ h.length := Nat.lt_succ_iff.mp j.isLt
    rcases hj_le.eq_or_lt with hjeq | hjlt
    · exfalso
      have : j = ⟨h.length, by omega⟩ := Fin.ext hjeq
      rw [this, hgk] at hjw
      exact hwne hjw.symm
    · exact hjlt
  have hfg_disj : ∀ s₁ s₂, f s₁ ≠ g s₂ := fun s₁ s₂ hEq ↦
    hdisj (f s₁) ((hsupp _).mpr ⟨s₁, rfl⟩) ((hg_supp _).mpr ⟨s₂, hEq.symm⟩)
  obtain ⟨u', C, hC, hClen, hCsupp⟩ := cycle_mid_adj_path_build_cycle hr4 f hf hadj
    g hg_inj hg_adj hfg_disj i j hj_lt (hgk.symm ▸ hb3) (hjw.symm ▸ hb2w)
  by_cases hj0 : j.val = 0
  · refine hno ⟨u', C, hC, IsIndepSet.of_subsingleton ?_⟩
    have hcomp_empty : {v : V | v ∉ C.support} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, hCsupp]
      rcases hcov v with hvc | hvh
      · exact Or.inl ((hsupp v).mp hvc)
      · obtain ⟨s, rfl⟩ := (hg_supp v).mp hvh
        exact Or.inr ⟨s, by omega, rfl⟩
    rw [hcomp_empty]
    exact Set.subsingleton_empty
  · let g' : Fin j.val → V := fun s ↦ g ⟨s.val, by omega⟩
    have hg'_inj : Function.Injective g' := by
      intro s₁ s₂ hEq
      have hval := congrArg Fin.val (hg_inj hEq)
      exact Fin.ext hval
    have hg'_adj : ∀ s : ℕ, (hs : s + 1 < j.val) →
        G.Adj (g' ⟨s, by omega⟩) (g' ⟨s + 1, hs⟩) := fun s hs ↦
      hg_adj s (by omega)
    obtain ⟨h', hh', -, hh'supp⟩ := exists_isPath_of_fin (by omega : 1 ≤ j.val) g' hg'_inj hg'_adj
    have hdecomp : HasCyclePathDecomp G (c.length + (h.length - j.val) + 1) := by
      refine ⟨u', C, g' ⟨0, by omega⟩, g' ⟨j.val - 1, by omega⟩, h', hC, hClen, hh', ?_, ?_⟩
      · intro v hvC hvh'
        obtain ⟨s, rfl⟩ := (hh'supp v).mp hvh'
        rcases (hCsupp (g' s)).mp hvC with ⟨t, ht⟩ | ⟨s', hs', hEq⟩
        · exact hfg_disj t ⟨s.val, by omega⟩ ht
        · have hval := congrArg Fin.val (hg_inj hEq)
          simp only at hval
          omega
      · intro v
        rcases hcov v with hvc | hvh
        · exact Or.inl ((hCsupp v).mpr (Or.inl ((hsupp v).mp hvc)))
        · obtain ⟨s, rfl⟩ := (hg_supp v).mp hvh
          by_cases hsj : j.val ≤ s.val
          · exact Or.inl ((hCsupp (g s)).mpr (Or.inr ⟨s, hsj, rfl⟩))
          · exact Or.inr ((hh'supp _).mpr ⟨⟨s.val, by omega⟩, rfl⟩)
    have hle := hrmax (c.length + (h.length - j.val) + 1) hdecomp
    omega

private lemma cycle_mid_no_adj_cycle_neighbors {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno : ¬ HasIndepComplementCycle G)
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (hr4 : 4 ≤ c.length)
    {f : Fin c.length → V} (hf : Function.Injective f)
    (hadj : ∀ j : Fin c.length,
      G.Adj (f j) (f ⟨(j.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩))
    (hsupp : ∀ v, v ∈ c.support ↔ v ∈ Set.range f)
    (i : Fin c.length) (hb1 : G.Adj b (f i))
    (hb3 : G.Adj b (f ⟨(i.val + 2) % c.length, Nat.mod_lt _ (by omega)⟩))
    (j : Fin c.length)
    (hj1 : G.Adj (f ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩) (f j))
    (hj2 : G.Adj (f ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩)
      (f ⟨(j.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩)) :
    False := by
  let r := c.length
  let i₁ : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩
  let i₂ : Fin r := ⟨(i.val + 2) % r, Nat.mod_lt _ (by omega)⟩
  let b₂ := f i₁
  let f' : Fin r → V := fun s ↦ if s = i₁ then b else f s
  have hb_not_c : b ∉ c.support := fun hbc ↦ hdisj b hbc h.end_mem_support
  have hf' : Function.Injective f' := by
    intro s₁ s₂ hEq
    dsimp only [f'] at hEq
    split_ifs at hEq with hs1 hs2 hs2'
    · rw [hs1, hs2]
    · exact absurd ((hsupp _).mpr ⟨s₂, hEq.symm⟩) hb_not_c
    · exact absurd ((hsupp _).mpr ⟨s₁, hEq⟩) hb_not_c
    · exact hf hEq
  have hadj' : ∀ s : Fin r, G.Adj (f' s) (f' ⟨(s.val + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
    intro s
    let s' : Fin r := ⟨(s.val + 1) % r, Nat.mod_lt _ (by omega)⟩
    change G.Adj (f' s) (f' s')
    have hss' : s ≠ s' := by
      intro hEq
      have hval : s.val = (s.val + 1) % r := congrArg Fin.val hEq
      have hval' : (s.val + 0) % r = (s.val + 1) % r := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt s.isLt]
        exact hval
      have := (add_mod_eq_iff (by omega : 0 < r) (by omega : 1 < r)).mp hval'
      omega
    dsimp only [f']
    by_cases hs : s = i₁
    · have hs' : s' ≠ i₁ := hs ▸ hss'.symm
      have hs'eq : s' = i₂ := by
        apply Fin.ext
        change (s.val + 1) % r = (i.val + 2) % r
        rw [hs]
        dsimp only [i₁]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [ite_eq_left hs, ite_eq_right hs', hs'eq]
      exact hb3
    · by_cases hs' : s' = i₁
      · have hseq : s = i := by
          have hval : (s.val + 1) % r = (i.val + 1) % r := congrArg Fin.val hs'
          exact Fin.ext ((add_mod_left_eq_iff s.isLt i.isLt).mp hval)
        rw [ite_eq_right hs, ite_eq_left hs', hseq]
        exact hb1.symm
      · rw [ite_eq_right hs, ite_eq_right hs']
        exact hadj s
  have hb2_notMem : b₂ ∉ Set.range f' := by
    rintro ⟨s, hs⟩
    dsimp only [f'] at hs
    split_ifs at hs with hsi
    · exact hb_not_c (hs ▸ (hsupp _).mpr ⟨i₁, rfl⟩)
    · exact hsi (hf hs)
  let j' : Fin r := ⟨(j.val + 1) % r, Nat.mod_lt _ (by omega)⟩
  have hji₁ : j ≠ i₁ := fun hEq ↦ G.irrefl (hEq ▸ hj1)
  have hj'i₁ : j' ≠ i₁ := fun hEq ↦ by
    have hj'_eq : (⟨(j.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ : Fin c.length) =
        ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (congrArg Fin.val hEq)
    exact G.irrefl (hj'_eq ▸ hj2)
  have hj1' : G.Adj (f' j) b₂ := by
    dsimp only [f']
    rw [ite_eq_right hji₁]
    exact hj1.symm
  have hj2' : G.Adj b₂ (f' j') := by
    dsimp only [f']
    rw [ite_eq_right hj'i₁]
    exact hj2
  obtain ⟨u', c', hc', hclen, hc'supp⟩ :=
    fin_cycle_insert (by omega : 3 ≤ r) f' hf' hadj' hb2_notMem j hj1' hj2'
  have hc'supp_equiv : ∀ v, v ∈ c'.support ↔ v = b ∨ v ∈ c.support := by
    intro v
    rw [hc'supp v, hsupp v]
    constructor
    · rintro (rfl | ⟨s, rfl⟩)
      · exact Or.inr ⟨i₁, rfl⟩
      · dsimp only [f']
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr ⟨s, rfl⟩
    · rintro (rfl | ⟨s, rfl⟩)
      · exact Or.inr ⟨i₁, by simp [f']⟩
      · by_cases hs : s = i₁
        · subst hs
          exact Or.inl rfl
        · exact Or.inr ⟨s, by simp [f', hs]⟩
  exact not_exists_cycle_insert_end hno hc hh hdisj hcov hrmax hc' hclen hc'supp_equiv

private lemma endpoint_cycle_neighbor_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : Fintype.card V + 2 ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G)
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (hr_upper : 3 * c.length ≤ 2 * Fintype.card V) :
    3 * {t : V | t ∈ c.support ∧ G.Adj b t}.ncard ≤ c.length := by
  classical
  have hr3 := hc.three_le_length
  obtain ⟨f, hf, -, hadj, hsupp⟩ := Walk.IsCycle.exists_fin_param hc
  let S : Finset (Fin c.length) := Finset.univ.filter fun i ↦ G.Adj b (f i)
  have hS_no_adj : ∀ i : Fin c.length, i ∈ S →
      ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ ∉ S := by
    intro i hi hi1
    rw [Finset.mem_filter] at hi hi1
    exact cycle_extend_by_end_contradiction hno hc hh hdisj hcov hrmax hf hadj hsupp
      i hi.2 hi1.2
  have hS_no_close : ∀ i : Fin c.length, i ∈ S →
      ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ ∉ S ∧
      ⟨(i.val + 2) % c.length, Nat.mod_lt _ (by omega)⟩ ∉ S := by
    intro i hi
    refine ⟨hS_no_adj i hi, fun hi2 ↦ ?_⟩
    rw [Finset.mem_filter] at hi hi2
    by_cases hr4 : 4 ≤ c.length
    · let i₁ : Fin c.length := ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩
      let b₂ := f i₁
      have hnb2 : ¬ G.Adj b b₂ := by
        intro hbadj
        exact hS_no_adj i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadj⟩)
      have hb2_nh : ∀ w ∈ h.support, ¬ G.Adj b₂ w := fun w hw hbw ↦
        cycle_mid_not_adj_path_contradiction hno hc hh hdisj hcov hrmax hr4 hf hadj hsupp
          i hi2.2 hnb2 hw hbw
      have hb2_ncyc : ∀ j : Fin c.length, ¬ (G.Adj b₂ (f j) ∧
          G.Adj b₂ (f ⟨(j.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩)) :=
        fun j ⟨hj1, hj2⟩ ↦
          cycle_mid_no_adj_cycle_neighbors hno hc hh hdisj hcov hrmax hr4 hf hadj hsupp
            i hi.2 hi2.2 j hj1 hj2
      let g : Fin (c.length - 1) → V :=
        fun t ↦ f ⟨(i.val + 2 + t.val) % c.length, Nat.mod_lt _ (by omega)⟩
      have hg_inj : Function.Injective g := fun t₁ t₂ hEq ↦
        Fin.ext ((add_mod_eq_iff (by omega) (by omega)).mp (congrArg Fin.val (hf hEq)))
      let N₂ : Finset (Fin (c.length - 1)) := Finset.univ.filter fun t ↦ G.Adj b₂ (g t)
      have hdeg_b2 : G.degree b₂ = N₂.card := by
        rw [← card_neighborFinset_eq_degree]
        symm
        refine Finset.card_bij (fun t _ ↦ g t)
          (fun t ht ↦ by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp ht).2)
          (fun t₁ _ t₂ _ hEq ↦ hg_inj hEq) fun w hw ↦ ?_
        rw [mem_neighborFinset] at hw
        have hwc : w ∈ c.support := (hcov w).resolve_right fun hwh ↦ hb2_nh w hwh hw
        obtain ⟨m, rfl⟩ := (hsupp w).mp hwc
        have hmi₁ : m ≠ i₁ := fun hEq ↦ G.irrefl (hEq ▸ hw)
        let i₂ : Fin c.length := ⟨(i.val + 2) % c.length, Nat.mod_lt _ (by omega)⟩
        by_cases hmi₂ : m = i₂
        · refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simpa [g, i₂] using hmi₂ ▸ hw
          · simp [g, i₂, hmi₂]
        · obtain ⟨-, hdr, hsum⟩ := cycDist_props (Ne.symm hmi₂)
          have hd_ne : (m.val + c.length - i₂.val) % c.length ≠ c.length - 1 := by
            intro heq
            rw [heq] at hsum
            have h1 : i₁.val = m.val := by
              rw [← hsum]
              dsimp only [i₁, i₂]
              rw [Nat.mod_add_mod,
                show i.val + 2 + (c.length - 1) = i.val + 1 + c.length by omega,
                Nat.add_mod_right]
            exact hmi₁ (Fin.ext h1.symm)
          refine ⟨⟨(m.val + c.length - i₂.val) % c.length, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hfg : g ⟨(m.val + c.length - i₂.val) % c.length, by omega⟩ = f m := by
              dsimp only [g]
              congr 1
              apply Fin.ext
              change (i.val + 2 + (m.val + c.length - i₂.val) % c.length) % c.length = m.val
              have hidx : (i.val + 2 + (m.val + c.length - i₂.val) % c.length) % c.length =
                  (i₂.val + (m.val + c.length - i₂.val) % c.length) % c.length := by
                dsimp only [i₂]
                rw [Nat.mod_add_mod]
              rw [hidx, hsum]
            rwa [hfg]
          · dsimp only [g]
            congr 1
            apply Fin.ext
            change (i.val + 2 + (m.val + c.length - i₂.val) % c.length) % c.length = m.val
            have hidx : (i.val + 2 + (m.val + c.length - i₂.val) % c.length) % c.length =
                (i₂.val + (m.val + c.length - i₂.val) % c.length) % c.length := by
              dsimp only [i₂]
              rw [Nat.mod_add_mod]
            rw [hidx, hsum]
      have hN₂_no_adj : ∀ t : ℕ, (ht : t + 1 < c.length - 1) →
          ⟨t, by omega⟩ ∈ N₂ → ⟨t + 1, ht⟩ ∉ N₂ := by
        intro t ht ht0 ht1
        rw [Finset.mem_filter] at ht0 ht1
        let j : Fin c.length := ⟨(i.val + 2 + t) % c.length, Nat.mod_lt _ (by omega)⟩
        have hg0 : g ⟨t, by omega⟩ = f j := rfl
        have hg1 : g ⟨t + 1, ht⟩ =
            f ⟨(j.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ := by
          dsimp only [g]
          congr 1
          apply Fin.ext
          change (i.val + 2 + (t + 1)) % c.length = ((i.val + 2 + t) % c.length + 1) % c.length
          rw [Nat.mod_add_mod]
          congr 1
        exact hb2_ncyc j ⟨hg0 ▸ ht0.2, hg1 ▸ ht1.2⟩
      have hN₂_bound := two_mul_card_le_of_no_adj_fin N₂ hN₂_no_adj
      have hmin := G.minDegree_le_degree b₂
      omega
    · have hr_eq : c.length = 3 := by omega
      let i₂ : Fin c.length := ⟨(i.val + 2) % c.length, Nat.mod_lt _ (by omega)⟩
      have hi₂_next : ⟨(i₂.val + 1) % c.length, Nat.mod_lt _ (by omega)⟩ = i := by
        apply Fin.ext
        change ((i.val + 2) % c.length + 1) % c.length = i.val
        rw [Nat.mod_add_mod, show i.val + 2 + 1 = i.val + c.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      exact hS_no_adj i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2.2⟩)
        (by rw [hi₂_next]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩)
  rw [ncard_cycle_neighbors_eq_filter_card hf hsupp b]
  exact three_mul_card_le_of_no_close_cycle hr3 S hS_no_close

/-! ### Claim 3 and Claim 4 -/

/-- In a maximum-cycle-length vertex-disjoint cycle–path partition `(c, h)` satisfying
`3 * c.length ≤ 2 * Fintype.card V` in a finite simple graph `G` with
`Fintype.card V + 2 ≤ 3 * G.minDegree` and no cycle with independent complement, each endpoint of
`h` has at most `c.length / 3` neighbors in `c.support`. -/
theorem claimThree_a {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : Fintype.card V + 2 ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G)
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (hr_upper : 3 * c.length ≤ 2 * Fintype.card V) :
    3 * {t : V | t ∈ c.support ∧ G.Adj a t}.ncard ≤ c.length ∧
      3 * {t : V | t ∈ c.support ∧ G.Adj b t}.ncard ≤ c.length := by
  refine ⟨?_, endpoint_cycle_neighbor_bound hdeg hno hc hh hdisj hcov hrmax hr_upper⟩
  have hdisj_rev : ∀ v, v ∈ c.support → v ∉ h.reverse.support := by
    intro v hvc hvr
    rw [Walk.support_reverse, List.mem_reverse] at hvr
    exact hdisj v hvc hvr
  have hcov_rev : ∀ v, v ∈ c.support ∨ v ∈ h.reverse.support := by
    intro v
    rw [Walk.support_reverse, List.mem_reverse]
    exact hcov v
  exact endpoint_cycle_neighbor_bound hdeg hno hc hh.reverse hdisj_rev hcov_rev hrmax hr_upper

/-- Suppose `G` is a finite simple graph satisfying `Fintype.card V + 2 ≤ 3 * G.minDegree` and
having no cycle with independent complement, `c` is a cycle of maximum cycle–path decomposition
length with `3 * c.length ≤ 2 * Fintype.card V` whose vertex support partitions `V` together with
`h.support`, and `ch` is a cycle in `G` whose vertex support equals `h.support`. Then every vertex
`x ∈ h.support` has at most `c.length / 3` neighbors in `c.support`. -/
theorem claimThree_b {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : Fintype.card V + 2 ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G)
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (hr_upper : 3 * c.length ≤ 2 * Fintype.card V)
    {w : V} {ch : G.Walk w w} (hch : ch.IsCycle)
    (hch_supp : ∀ v, v ∈ ch.support ↔ v ∈ h.support)
    {x : V} (hx : x ∈ h.support) :
    3 * {t : V | t ∈ c.support ∧ G.Adj x t}.ncard ≤ c.length := by
  classical
  have hx_ch : x ∈ ch.support := (hch_supp x).mpr hx
  let ch' := ch.rotate x hx_ch
  have hch' : ch'.IsCycle := hch.rotate hx_ch
  let h' : G.Walk ch'.snd x := ch'.tail
  have hh' : h'.IsPath := hch'.isPath_tail
  have hh'_supp : ∀ v, v ∈ h'.support ↔ v ∈ h.support := by
    intro v
    rw [← hch_supp v, ← ch.mem_support_rotate_iff x hx_ch]
    change v ∈ ch'.tail.support ↔ v ∈ ch'.support
    constructor
    · intro hv
      rw [← Walk.cons_support_tail hch'.not_nil, List.mem_cons]
      exact Or.inr hv
    · intro hv
      rw [← Walk.cons_support_tail hch'.not_nil, List.mem_cons] at hv
      exact hv.elim (fun hveq ↦ hveq ▸ ch'.tail.end_mem_support) id
  have hdisj' : ∀ v, v ∈ c.support → v ∉ h'.support := fun v hvc hv' ↦
    hdisj v hvc ((hh'_supp v).mp hv')
  have hcov' : ∀ v, v ∈ c.support ∨ v ∈ h'.support := fun v ↦
    (hcov v).imp_right (hh'_supp v).mpr
  exact endpoint_cycle_neighbor_bound hdeg hno hc hh' hdisj' hcov' hrmax hr_upper

/-- In a finite simple graph `G` satisfying `Fintype.card V + 2 ≤ 3 * G.minDegree` and having no
cycle with independent complement, if `(c, h)` is a maximum-cycle-length vertex-disjoint cycle–path
partition of `V` with `h : G.Walk a b`, `Fintype.card V ≤ 2 * c.length`, and no two distinct
vertices of `c` adjacent to `a` and `b` respectively, then `G` contains a cycle whose vertex
support equals `h.support`. -/
theorem claimFour {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : Fintype.card V + 2 ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G)
    {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (hr_half : Fintype.card V ≤ 2 * c.length)
    (hcase2 : ∀ t₁ t₂ : V, t₁ ∈ c.support → t₂ ∈ c.support → t₁ ≠ t₂ →
      G.Adj a t₁ → ¬ G.Adj b t₂) :
    ∃ (w : V) (ch : G.Walk w w), ch.IsCycle ∧ ∀ v, v ∈ ch.support ↔ v ∈ h.support := by
  classical
  let S : Set V := {v : V | v ∈ h.support}
  let H : SimpleGraph S := G.induce S
  let sa : S := ⟨a, h.start_mem_support⟩
  let sb : S := ⟨b, h.end_mem_support⟩
  let hp : H.Walk sa sb := h.induce S fun _ hx ↦ hx
  have hhp : hp.IsPath := by
    rw [Walk.isPath_def, Walk.support_induce]
    exact List.Nodup.of_map Subtype.val (by simpa using hh.support_nodup)
  have hspan : ∀ x : S, x ∈ hp.support := by
    intro x
    rw [Walk.support_induce, List.mem_attachWith]
    exact x.property
  have hcard_eq := HasCyclePathDecomp.card_eq hc hh hdisj hcov
  have hS_card : Fintype.card S = h.length + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Walk.IsPath.ncard_support hh]
  have hlen_h : 1 ≤ h.length :=
    one_le_path_length_of_not_hasIndepComplementCycle hno hc hh hdisj hcov
  have hr3 := hc.three_le_length
  have hcard5 : 5 ≤ Fintype.card V := by omega
  have hdeg_a_eq : G.degree a = {t : V | t ∈ c.support ∧ G.Adj a t}.ncard + H.degree sa :=
    degree_eq_ncard_cycle_add_induce_degree hdisj hcov h.start_mem_support
  have hdeg_b_eq : G.degree b = {t : V | t ∈ c.support ∧ G.Adj b t}.ncard + H.degree sb :=
    degree_eq_ncard_cycle_add_induce_degree hdisj hcov h.end_mem_support
  have hS_card3 : 3 ≤ Fintype.card S := by
    rcases card_cycle_neighbors_le_one_or_of_caseTwo hcase2 with ha_le | hb_le
    · have hlt := H.degree_lt_card_verts sa
      have hmin := G.minDegree_le_degree a
      omega
    · have hlt := H.degree_lt_card_verts sb
      have hmin := G.minDegree_le_degree b
      omega
  have hmin_a := G.minDegree_le_degree a
  have hmin_b := G.minDegree_le_degree b
  have hsum_deg : Fintype.card S ≤ H.degree sa + H.degree sb := by
    by_contra hlt
    push Not at hlt
    let ka := {t : V | t ∈ c.support ∧ G.Adj a t}.ncard
    let kb := {t : V | t ∈ c.support ∧ G.Adj b t}.ncard
    have hdeg_a_eq' : G.degree a = ka + H.degree sa := hdeg_a_eq
    have hdeg_b_eq' : G.degree b = kb + H.degree sb := hdeg_b_eq
    by_cases hpos : 1 ≤ ka ∧ 1 ≤ kb
    · obtain ⟨t₁, ht₁⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos.1
      obtain ⟨t₂, ht₂⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos.2
      have hka1 : ka ≤ 1 := by
        by_contra h1
        push Not at h1
        obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp h1
        by_cases hx1 : x₁ = t₂
        · exact hcase2 x₂ t₂ hx₂.1 ht₂.1 (fun hEq ↦ hne (hx1.trans hEq.symm)) hx₂.2 ht₂.2
        · exact hcase2 x₁ t₂ hx₁.1 ht₂.1 hx1 hx₁.2 ht₂.2
      have hkb1 : kb ≤ 1 := by
        by_contra h1
        push Not at h1
        obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp h1
        by_cases hy1 : t₁ = y₁
        · exact hcase2 t₁ y₂ ht₁.1 hy₂.1 (fun hEq ↦ hne (hy1 ▸ hEq)) ht₁.2 hy₂.2
        · exact hcase2 t₁ y₁ ht₁.1 hy₁.1 hy1 ht₁.2 hy₁.2
      omega
    · have hr_upper : 3 * c.length ≤ 2 * Fintype.card V :=
        caseTwo_three_mul_length_le_two_mul_card (by omega) hc hh hdisj hcov hcase2
      obtain ⟨hka_le, hkb_le⟩ :=
        claimThree_a hdeg hno hc hh hdisj hcov hrmax hr_upper
      change 3 * ka ≤ c.length at hka_le
      change 3 * kb ≤ c.length at hkb_le
      have hka0_or_kb0 : ka = 0 ∨ kb = 0 := by omega
      rcases hka0_or_kb0 with hka0 | hkb0 <;> omega
  obtain ⟨ch₀, hch₀, -, hch₀_span⟩ :=
    isHamiltonian_of_hamiltonian_path_deg_sum hS_card3 hhp hspan hsum_deg
  refine ⟨(Embedding.induce S).toHom sa, ch₀.map (Embedding.induce S).toHom,
    hch₀.map Subtype.val_injective, fun v ↦ ?_⟩
  rw [Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨w, -, rfl⟩
    exact w.property
  · intro hv
    exact ⟨⟨v, hv⟩, hch₀_span ⟨v, hv⟩, rfl⟩

end Papers.arxiv_2203_13549
