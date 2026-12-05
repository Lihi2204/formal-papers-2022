module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Novi H. Bong, Joshua Carlson, Bryan Curtis,
Ruth Haas, and Leslie Hogben, "Isomorphisms and properties of TAR reconfiguration graphs for
zero forcing and other X-set parameters", arXiv:2205.09668 (v1),
https://arxiv.org/abs/2205.09668v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09668.Examples
public import Papers.arxiv_2205_09668.IrrelevantSets

/-!
# Base-Graph Uniqueness for Path, Complete, and Star TAR Graphs (`arXiv:2205.09668`)

This module establishes the graph-theoretic characterization engines and final TAR uniqueness
theorems of Section 2.4 (*Uniqueness and nonuniqueness*, plus the $K_2$-factor swap of Example 2.7)
of Bong, Carlson, Curtis, Haas, and Hogben, *Isomorphisms and properties of TAR reconfiguration
graphs for zero forcing and other $X$-set parameters* (`arXiv:2205.09668v1`):

1. **Path graph characterization and TAR uniqueness (Proposition 2.31)**:
   - `nonempty_iso_pathGraph_of_zeroForcingNumber_eq_one`,
     `zeroForcingNumber_eq_one_iff_nonempty_iso_pathGraph`, and
     `nonempty_iso_pathGraph_of_ztar_iso`: on finite isolate-free graphs with $n \ge 2$,
     $\mathscr{Z}^{\mathrm{TAR}}(G) \cong \mathscr{Z}^{\mathrm{TAR}}(P_n)$ implies $G \cong P_n$.
2. **Complete graph characterization and TAR uniqueness (Proposition 2.32)**:
   - `exists_induced_p3_of_connected_of_not_adj`, `isZeroForcingSet_compl_pair_of_induced_p3`,
     `nonempty_iso_completeGraph_of_zeroForcingNumber_eq_sub_one`,
     `zeroForcingNumber_eq_sub_one_iff_nonempty_iso_completeGraph`, and
     `nonempty_iso_completeGraph_of_ztar_iso_starGraph`: for any connected finite graph $G$ and
     $n \ge 2$, $\mathscr{Z}^{\mathrm{TAR}}(G) \cong K_{1,n}$ implies $G \cong K_n$.
3. **Star graph TAR uniqueness and $K_2$-factor reversal (Example 2.7 & Proposition 2.35)**:
   - `ztarStarGraphIso_nuAut_singleton_none`: under $\mathscr{Z}^{\mathrm{TAR}}(K_{1,r}) \cong
     K_{1,r} \mathbin{\square} K_2$, $\nu_{\{0\}}$ reverses the two vertices of $K_2$.
   - `connected_of_ztar_iso_star_box_k2`, `eq_starGraph_of_forall_isZeroForcingSet_iff`,
     `nonempty_iso_starGraph_of_exists_equiv_isZeroForcingSet_iff`, and
     `nonempty_iso_starGraph_of_ztar_iso_star_box_k2`: for any finite nonempty isolate-free graph
     $G$ and any $r \in \mathbb{N}$, $\mathscr{Z}^{\mathrm{TAR}}(G) \cong K_{1,r} \mathbin{\square}
     K_2$ forces $r \ge 2$, $|V(G)| = r + 1 \ge 3$, and $G \cong K_{1,r}$.

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09668

open SimpleGraph

/-! ### 1. Engine for Proposition 2.31: $Z(G) = 1 \iff G \cong P_n$ -/

section PathUniqueness

/-- **Proposition 2.31 Engine** (`\label{c:path-unique}`, `main.tex:780–783`):
any finite graph `G` on `n ≥ 2` vertices with `G.zeroForcingNumber = 1` is isomorphic to
`pathGraph n`. -/
theorem nonempty_iso_pathGraph_of_zeroForcingNumber_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {n : ℕ} (hn_card : Nat.card V = n) (hn : 2 ≤ n)
    (hZ : G.zeroForcingNumber = 1) :
    Nonempty (G ≃g pathGraph n) := by
  obtain ⟨B, hB, hBcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  rw [hZ] at hBcard
  obtain ⟨v₀, rfl⟩ := Set.ncard_eq_one.mp hBcard
  obtain ⟨L, hL, hnodup, hdisj, huniv, hlen⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
  rw [Set.ncard_singleton, hn_card] at hlen
  let x : Fin n → V := fun i ↦
    if hi : i.val = 0 then v₀ else (L[i.val - 1]'(by omega)).2
  have hx0 : x ⟨0, by omega⟩ = v₀ := by simp [x]
  have hx_succ : ∀ (k : ℕ) (hk : k < n - 1), x ⟨k + 1, by omega⟩ = (L[k]'(by omega)).2 := by
    intro k hk; simp [x]
  have hx_inj : Function.Injective x := by
    intro i j hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · simp only [x, hi, hj, ↓reduceDIte] at hij
      have hmem : v₀ ∈ {v : V | v ∈ L.map Prod.snd} :=
        List.mem_map.mpr ⟨L[j.val - 1]'(by omega), List.getElem_mem (by omega), hij.symm⟩
      exact (Set.disjoint_left.mp hdisj (Set.mem_singleton v₀) hmem).elim
    · simp only [x, hi, hj, ↓reduceDIte] at hij
      have hmem : v₀ ∈ {v : V | v ∈ L.map Prod.snd} :=
        List.mem_map.mpr ⟨L[i.val - 1]'(by omega), List.getElem_mem (by omega), hij⟩
      exact (Set.disjoint_left.mp hdisj (Set.mem_singleton v₀) hmem).elim
    · simp only [x, hi, hj, ↓reduceDIte] at hij
      have hget : (L.map Prod.snd)[i.val - 1]'(by simp; omega) =
          (L.map Prod.snd)[j.val - 1]'(by simp; omega) := by simpa using hij
      have heq := Fin.mk.inj <|
        (List.nodup_iff_injective_getElem.mp hnodup)
          (a₁ := ⟨i.val - 1, by simp; omega⟩) (a₂ := ⟨j.val - 1, by simp; omega⟩) hget
      exact Fin.ext (by omega)
  have hx_surj : Function.Surjective x := by
    intro v
    have hv : v ∈ ({v₀} : Set V) ∪ {w : V | w ∈ L.map Prod.snd} := huniv ▸ Set.mem_univ v
    rcases hv with hv0 | hvL
    · exact ⟨⟨0, by omega⟩, hx0.trans (Set.mem_singleton_iff.mp hv0).symm⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hvL
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      exact ⟨⟨k + 1, by omega⟩, hx_succ k (by omega)⟩
  have hpref : ∀ (k : ℕ) (_ : k ≤ n - 1) (j : Fin n),
      x j ∈ forcingPrefix {v₀} L k ↔ j.val ≤ k := by
    intro k hk j
    rw [mem_forcingPrefix]
    refine ⟨fun h ↦ ?_, fun hjk ↦ ?_⟩
    · rcases h with hv0 | htake
      · have hj0 : j = ⟨0, by omega⟩ := hx_inj ((Set.mem_singleton_iff.mp hv0).trans hx0.symm)
        rw [hj0]; dsimp; omega
      · obtain ⟨p, hp, hp2⟩ := List.mem_map.mp htake
        obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.mp hp
        have hmk : m < k := (lt_min_iff.mp hm).1
        have hjm : ⟨m + 1, by omega⟩ = j := hx_inj ((hx_succ m (by omega)).trans hp2)
        rw [← hjm]; dsimp; omega
    · by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        exact Or.inl (Set.mem_singleton_iff.mpr (hj_eq ▸ hx0))
      · refine Or.inr (List.mem_map.mpr ⟨L[j.val - 1]'(by omega),
          List.mem_take_iff_getElem.mpr ⟨j.val - 1, lt_min (by omega) (by omega), rfl⟩, ?_⟩)
        simp [x, hj0]
  have hstep : ∀ (k : ℕ) (hk : k < n - 1),
      (L[k]'(by omega)).1 = x ⟨k, by omega⟩ ∧
        G.Adj (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩) ∧
        ∀ j : Fin n, G.Adj (x ⟨k, by omega⟩) (x j) → j.val ≤ k + 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hzf := (G.zeroForces_iff _ _ _).mp
        ((G.isForcingSeq_iff {v₀} L).mp hL ⟨k, by omega⟩)
      simp only [Fin.getElem_fin] at hzf
      obtain ⟨hu_mem, _, hadj_uw, huniq⟩ := hzf
      obtain ⟨i, hi_eq⟩ := hx_surj (L[k]'(by omega)).1
      rw [← hi_eq] at hu_mem hadj_uw huniq
      have hik : i.val ≤ k := (hpref k (by omega) i).mp hu_mem
      have hw_eq : (L[k]'(by omega)).2 = x ⟨k + 1, by omega⟩ := (hx_succ k hk).symm
      rw [hw_eq] at hadj_uw huniq
      have hi_val : i.val = k := by
        by_contra hne
        have hilt : i.val < k := by omega
        have hbound := (ih i.val hilt (by omega)).2.2 ⟨k + 1, by omega⟩ hadj_uw
        dsimp at hbound
        omega
      have hi_fin : i = ⟨k, by omega⟩ := Fin.ext hi_val
      rw [hi_fin] at hi_eq hadj_uw huniq
      refine ⟨hi_eq.symm, hadj_uw, fun j hadj_kj ↦ ?_⟩
      by_contra hj_gt
      have hnotP : x j ∉ forcingPrefix {v₀} L k := by
        rw [hpref k (by omega) j]; omega
      have hxj_eq : x j = x ⟨k + 1, by omega⟩ := huniq (x j) hadj_kj hnotP
      have := congrArg Fin.val (hx_inj hxj_eq)
      dsimp at this
      omega
  let e : pathGraph n ≃g G :=
    { toEquiv := Equiv.ofBijective x ⟨hx_inj, hx_surj⟩
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (x i) (x j) ↔ (pathGraph n).Adj i j
        rw [pathGraph_adj]
        refine ⟨fun hadj ↦ ?_, ?_⟩
        · have hne : i.val ≠ j.val := fun h ↦ G.ne_of_adj hadj (congrArg x (Fin.ext h))
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle := (hstep i.val (by omega)).2.2 j hadj
            exact Or.inl (by omega)
          · have hle := (hstep j.val (by omega)).2.2 i hadj.symm
            exact Or.inr (by omega)
        · rintro (h1 | h2)
          · have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext h1.symm
            rw [hj_eq]
            exact (hstep i.val (by omega)).2.1
          · have hi_eq : i = ⟨j.val + 1, by omega⟩ := Fin.ext h2.symm
            rw [hi_eq]
            exact ((hstep j.val (by omega)).2.1).symm }
  exact ⟨e.symm⟩

/-- Full characterization of `G.zeroForcingNumber = 1` on finite graphs of order `n ≥ 2`:
`G.zeroForcingNumber = 1` if and only if `G` is isomorphic to `pathGraph n`. -/
theorem zeroForcingNumber_eq_one_iff_nonempty_iso_pathGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {n : ℕ} (hn_card : Nat.card V = n) (hn : 2 ≤ n) :
    G.zeroForcingNumber = 1 ↔ Nonempty (G ≃g pathGraph n) :=
  ⟨nonempty_iso_pathGraph_of_zeroForcingNumber_eq_one hn_card hn,
    fun ⟨e⟩ ↦ e.zeroForcingNumber_eq.trans (zeroForcingNumber_pathGraph (by omega))⟩

end PathUniqueness

/-! ### 2. Engine for Proposition 2.32: $Z(G) = n - 1 \iff G \cong K_n$ on Connected Graphs -/

section CompleteUniqueness

private lemma exists_induced_p3_of_walk {V : Type*} {G : SimpleGraph V}
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (p : G.Walk u v)
    (hmin : ∀ q : G.Walk u v, p.length ≤ q.length) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c := by
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ b _ hab p₁ =>
    cases p₁ with
    | nil => exact (hnadj hab).elim
    | @cons _ c _ hbc p₂ =>
      refine ⟨u, b, c, hab, hbc, fun huc ↦ ?_, fun hauc ↦ ?_⟩
      · cases huc
        have hle := hmin p₂
        simp at hle
      · have hle := hmin (.cons hauc p₂)
        simp at hle

/-- In any connected graph `G`, if `u ≠ v` are nonadjacent, a shortest walk between `u` and `v`
starts with an induced `3`-vertex path `a - b - c` (`G.Adj a b`, `G.Adj b c`, `a ≠ c`,
`¬ G.Adj a c`). -/
theorem exists_induced_p3_of_connected_of_not_adj {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c := by
  classical
  obtain ⟨p₀⟩ := hconn u v
  let P : ℕ → Prop := fun d ↦ ∃ q : G.Walk u v, q.length = d
  have hex : ∃ d, P d := ⟨p₀.length, p₀, rfl⟩
  obtain ⟨p, hp_len⟩ := Nat.find_spec hex
  refine exists_induced_p3_of_walk huv hnadj p fun q ↦ ?_
  rw [hp_len]
  by_contra hlt
  exact Nat.find_min hex (Nat.lt_of_not_ge hlt) ⟨q, rfl⟩

/-- Given an induced $P_3$ `a - b - c` in `G`, the complement `{b, c}ᶜ` zero-forces `b` (via `a`)
and then `c` (via `b`), hence is a zero forcing set of `G`. -/
theorem isZeroForcingSet_compl_pair_of_induced_p3 {V : Type*} {G : SimpleGraph V}
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) (hnadj_ac : ¬ G.Adj a c) :
    G.IsZeroForcingSet ({b, c}ᶜ : Set V) := by
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hf₁ : G.ZeroForces ({b, c}ᶜ : Set V) a b :=
    ⟨by simp [hab_ne, hac], by simp, hab, fun w hadj hw ↦ by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Classical.not_not] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact (hnadj_ac hadj).elim⟩
  have hins₁ : insert b ({b, c}ᶜ : Set V) = ({c}ᶜ : Set V) := by
    ext z
    by_cases hzb : z = b <;> simp [hzb, hbc_ne]
  have hf₂ : G.ZeroForces ({c}ᶜ : Set V) b c :=
    ⟨hbc_ne, by simp, hbc, fun w _ hw ↦ by simpa using hw⟩
  have hins₂ : insert c ({c}ᶜ : Set V) = Set.univ := by
    ext z
    by_cases hzc : z = c <;> simp [hzc]
  exact (G.isZeroForcingSet_insert_iff_of_zeroForces hf₁).mp <| by
    rw [hins₁]
    exact (G.isZeroForcingSet_insert_iff_of_zeroForces hf₂).mp (hins₂ ▸ G.isZeroForcingSet_univ)

/-- **Proposition 2.32 Engine** (`main.tex:785–789`):
any finite connected graph `G` on `n` vertices with `G.zeroForcingNumber = n - 1` is
isomorphic to `completeGraph (Fin n)`. -/
theorem nonempty_iso_completeGraph_of_zeroForcingNumber_eq_sub_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {n : ℕ} (hn_card : Nat.card V = n)
    (hZ : G.zeroForcingNumber = n - 1) :
    Nonempty (G ≃g completeGraph (Fin n)) := by
  have htop : G = ⊤ := by
    ext u v
    simp only [top_adj]
    refine ⟨G.ne_of_adj, fun huv ↦ by_contra fun hnadj ↦ ?_⟩
    obtain ⟨a, b, c, hab, hbc, hac, hnadj_ac⟩ :=
      exists_induced_p3_of_connected_of_not_adj hconn huv hnadj
    have hzf := isZeroForcingSet_compl_pair_of_induced_p3 hab hbc hac hnadj_ac
    have hbc_ne : b ≠ c := G.ne_of_adj hbc
    have hsum : ({b, c} : Set V).ncard + ({b, c}ᶜ : Set V).ncard = n := by
      simpa [hn_card] using Set.ncard_add_ncard_compl ({b, c} : Set V)
    rw [Set.ncard_pair hbc_ne] at hsum
    have ha_mem : a ∈ ({b, c}ᶜ : Set V) := by simp [G.ne_of_adj hab, hac]
    have hpos : 1 ≤ ({b, c}ᶜ : Set V).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, ha_mem⟩
    have hle := G.zeroForcingNumber_le_of_isZeroForcingSet hzf
    omega
  subst htop
  have eV : V ≃ Fin n := hn_card ▸ Finite.equivFin V
  exact ⟨Iso.completeGraph eV⟩

/-- Full characterization of `G.zeroForcingNumber = n - 1` on connected finite graphs of order
`n ≥ 2`: `G.zeroForcingNumber = n - 1` if and only if `G` is isomorphic to
`completeGraph (Fin n)`. -/
theorem zeroForcingNumber_eq_sub_one_iff_nonempty_iso_completeGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {n : ℕ} (hn_card : Nat.card V = n) (hn : 2 ≤ n) :
    G.zeroForcingNumber = n - 1 ↔ Nonempty (G ≃g completeGraph (Fin n)) :=
  ⟨nonempty_iso_completeGraph_of_zeroForcingNumber_eq_sub_one hconn hn_card,
    fun ⟨e⟩ ↦ e.zeroForcingNumber_eq.trans (zeroForcingNumber_completeGraph_fin hn)⟩

end CompleteUniqueness

/-! ### 3. Engine for Proposition 2.35: Star Graph Uniqueness ($K_{1,r}$) -/

section StarUniqueness

private lemma natCard_add_one_le_natCard_ztar {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : ∀ w : W, ¬ H.IsIsolated w) :
    Nat.card W + 1 ≤ Nat.card {S : Set W // H.IsZeroForcingSet S} := by
  let f : Option W → {S : Set W // H.IsZeroForcingSet S}
    | none => ⟨Set.univ, H.isZeroForcingSet_univ⟩
    | some w => ⟨{w}ᶜ, isZeroForcingSet_compl_singleton_of_not_isIsolated (hH w)⟩
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some w =>
        have hval : (Set.univ : Set W) = {w}ᶜ := congrArg Subtype.val h
        have hw : w ∈ ({w}ᶜ : Set W) := hval ▸ Set.mem_univ w
        exact (hw rfl).elim
    | some u =>
      cases y with
      | none =>
        have hval : ({u}ᶜ : Set W) = Set.univ := congrArg Subtype.val h
        have hu : u ∈ ({u}ᶜ : Set W) := hval.symm ▸ Set.mem_univ u
        exact (hu rfl).elim
      | some w =>
        have hc : ({u} : Set W) = {w} := compl_injective (congrArg Subtype.val h)
        exact congrArg some (Set.singleton_eq_singleton_iff.mp hc)
  have hcard_opt : Nat.card (Option W) = Nat.card W + 1 := by
    have := Fintype.ofFinite W
    simp [Nat.card_eq_fintype_card]
  exact hcard_opt ▸ Nat.card_le_card_of_injective f hf

private noncomputable def induceComplSumIso {V : Type*} (G : SimpleGraph V) (C : Set V)
    (hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C) :
    G.induce C ⊕g G.induce Cᶜ ≃g G where
  toFun
    | .inl x => x.1
    | .inr y => y.1
  invFun v := by
    classical
    exact if hv : v ∈ C then .inl ⟨v, hv⟩ else .inr ⟨v, hv⟩
  left_inv z := by
    rcases z with ⟨x, hx⟩ | ⟨y, hy⟩
    · dsimp; split_ifs; rfl
    · dsimp; split_ifs with h
      · exact (hy h).elim
      · rfl
  right_inv v := by
    dsimp; split_ifs <;> rfl
  map_rel_iff' {z₁ z₂} := by
    rcases z₁ with ⟨x₁, hx₁⟩ | ⟨y₁, hy₁⟩ <;> rcases z₂ with ⟨x₂, hx₂⟩ | ⟨y₂, hy₂⟩ <;> dsimp
    · simp
    · exact ⟨fun hadj ↦ (hy₂ (hclosed x₁ hx₁ y₂ hadj)).elim,
        fun hadj ↦ (not_adj_sum_inl_inr _ _ hadj).elim⟩
    · exact ⟨fun hadj ↦ (hy₁ (hclosed x₂ hx₂ y₁ hadj.symm)).elim,
        fun hadj ↦ (not_adj_sum_inl_inr _ _ hadj.symm).elim⟩
    · simp

/-- **Proposition 2.35 Disconnectedness Exclusion** (`\label{p:star-unique}`, `main.tex:813–816`):
for any finite nonempty graph `G` without isolated vertices and `2 ≤ r`, if
$\mathscr{Z}^{\mathrm{TAR}}(G) \cong K_{1,r} \mathbin{\square} K_2$, then
`Nat.card V = r + 1` and `G` is connected. -/
theorem connected_of_ztar_iso_star_box_k2 {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v) {r : ℕ} (hr : 2 ≤ r)
    (hztar : Nonempty (ztar G ≃g starGraph (none : Option (Fin r)) □ completeGraph (Fin 2))) :
    Nat.card V = r + 1 ∧ G.Connected := by
  obtain ⟨e⟩ := hztar
  let eStar : ztar G ≃g ztar (starGraph (none : Option (Fin r))) :=
    e.trans (ztarStarGraphIso hr).symm
  have hdeg_eq : ∀ S : {A : Set V // G.IsZeroForcingSet A},
      ((ztar G).neighborSet S).ncard =
        ((ztar (starGraph (none : Option (Fin r)))).neighborSet (eStar S)).ncard := fun S ↦ by
    have himg : eStar '' (ztar G).neighborSet S =
        (ztar (starGraph (none : Option (Fin r)))).neighborSet (eStar S) := by
      ext y; obtain ⟨x, rfl⟩ := eStar.surjective y
      simp only [eStar.injective.mem_set_image, mem_neighborSet]
      exact eStar.map_adj_iff.symm
    rw [← himg, Set.ncard_image_of_injective _ eStar.injective]
  have hcard_opt : Nat.card (Option (Fin r)) = r + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  have hn_le : Nat.card V ≤ r + 1 := by
    let uG : {A : Set V // G.IsZeroForcingSet A} := ⟨Set.univ, G.isZeroForcingSet_univ⟩
    have hd := zeroForcingParam.ncard_neighborSet_xtar_univ (G := G) hiso
    have hle := zeroForcingParam.ncard_neighborSet_xtar_le_natCard
      (starGraph (none : Option (Fin r))) (eStar uG)
    change ((ztar G).neighborSet uG).ncard = Nat.card V at hd
    rw [← hd, hdeg_eq uG, ← hcard_opt]
    exact hle
  have hn_ge : r + 1 ≤ Nat.card V := by
    let uS : {A : Set (Option (Fin r)) //
        (starGraph (none : Option (Fin r))).IsZeroForcingSet A} :=
      ⟨Set.univ, (starGraph (none : Option (Fin r))).isZeroForcingSet_univ⟩
    have hd := zeroForcingParam.ncard_neighborSet_xtar_univ
      (G := starGraph (none : Option (Fin r))) (not_isIsolated_starGraph_none (by omega))
    have heu : eStar (eStar.symm uS) = uS := eStar.apply_symm_apply uS
    have hle := zeroForcingParam.ncard_neighborSet_xtar_le_natCard G (eStar.symm uS)
    change ((ztar (starGraph (none : Option (Fin r)))).neighborSet uS).ncard =
      Nat.card (Option (Fin r)) at hd
    rw [← hcard_opt, ← hd, ← heu, ← hdeg_eq (eStar.symm uS)]
    exact hle
  have hn : Nat.card V = r + 1 := le_antisymm hn_le hn_ge
  refine ⟨hn, ?_⟩
  by_contra hnotconn
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hex_w₀ : ∃ w₀ : V, ¬ G.Reachable v₀ w₀ := by
    by_contra hall
    push Not at hall
    exact hnotconn ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩
  obtain ⟨w₀, hw₀⟩ := hex_w₀
  let C : Set V := {v : V | G.Reachable v₀ v}
  have hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C := fun _ hx _ hadj ↦ hx.trans hadj.reachable
  have hiso₁ : ∀ x : C, ¬ (G.induce C).IsIsolated x := fun ⟨x, hx⟩ h ↦
    hiso x fun z hadj ↦ h ⟨z, hclosed x hx z hadj⟩ hadj
  have hiso₂ : ∀ y : (Cᶜ : Set V), ¬ (G.induce Cᶜ).IsIsolated y := fun ⟨y, hy⟩ h ↦
    hiso y fun z hadj ↦ h ⟨z, fun hz ↦ hy (hclosed z hz y hadj.symm)⟩ hadj
  have : Nonempty C := ⟨⟨v₀, .refl v₀⟩⟩
  have : Nonempty (Cᶜ : Set V) := ⟨⟨w₀, hw₀⟩⟩
  have h2₁ : 2 ≤ Nat.card C := XSetParam.two_le_natCard_of_forall_not_isIsolated hiso₁
  have h2₂ : 2 ≤ Nat.card (Cᶜ : Set V) :=
    XSetParam.two_le_natCard_of_forall_not_isIsolated hiso₂
  have hsum_V : Nat.card C + Nat.card (Cᶜ : Set V) = r + 1 := by
    rw [Nat.card_coe_set_eq C, Nat.card_coe_set_eq Cᶜ, Set.ncard_add_ncard_compl C, hn]
  let eDecomp : ztar G ≃g ztar (G.induce C) □ ztar (G.induce Cᶜ) :=
    (zeroForcingParam.xtarCongr (induceComplSumIso G C hclosed)).symm.trans
      (ztarSumIso (G.induce C) (G.induce Cᶜ))
  have hztar_card₁ : Nat.card {S : Set V // G.IsZeroForcingSet S} = 2 * (r + 1) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, hcard_opt, Nat.card_fin]
    omega
  have hztar_card₂ : Nat.card {S : Set V // G.IsZeroForcingSet S} =
      Nat.card {S : Set C // (G.induce C).IsZeroForcingSet S} *
        Nat.card {S : Set (Cᶜ : Set V) // (G.induce Cᶜ).IsZeroForcingSet S} := by
    rw [Nat.card_congr eDecomp.toEquiv, Nat.card_prod]
  have hb₁ := natCard_add_one_le_natCard_ztar hiso₁
  have hb₂ := natCard_add_one_le_natCard_ztar hiso₂
  have hmul : (Nat.card C + 1) * (Nat.card (Cᶜ : Set V) + 1) ≤ 2 * (r + 1) := by
    rw [← hztar_card₁, hztar_card₂]
    exact Nat.mul_le_mul hb₁ hb₂
  obtain ⟨a, ha⟩ : ∃ a, Nat.card C = a + 2 := ⟨Nat.card C - 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, Nat.card (Cᶜ : Set V) = b + 2 := ⟨Nat.card (Cᶜ : Set V) - 2, by omega⟩
  rw [ha, hb] at hsum_V hmul
  have hexpand : (a + 2 + 1) * (b + 2 + 1) = a * b + 3 * a + 3 * b + 9 := by ring
  rw [hexpand] at hmul
  omega

/-- **Proposition 2.35 Core Uniqueness Engine** (`\label{p:star-unique}`, `main.tex:816–820`):
for `2 ≤ r`, if `G : SimpleGraph (Option (Fin r))` has the exact same zero forcing sets as
`starGraph (none : Option (Fin r))`, then `G = starGraph (none : Option (Fin r))`. -/
theorem eq_starGraph_of_forall_isZeroForcingSet_iff {r : ℕ} (hr : 2 ≤ r)
    {G : SimpleGraph (Option (Fin r))}
    (hzfs : ∀ S : Set (Option (Fin r)),
      G.IsZeroForcingSet S ↔ (starGraph (none : Option (Fin r))).IsZeroForcingSet S) :
    G = starGraph (none : Option (Fin r)) := by
  have hzfs' : ∀ S : Set (Option (Fin r)),
      G.IsZeroForcingSet S ↔ r - 1 ≤ (Option.some ⁻¹' S).ncard :=
    fun S ↦ (hzfs S).trans (isZeroForcingSet_starGraph_none_iff hr)
  have hZ : G.zeroForcingNumber = r - 1 := by
    have heq : G.zeroForcingNumber = (starGraph (none : Option (Fin r))).zeroForcingNumber := by
      simp only [zeroForcingNumber_def, hzfs]
    exact heq.trans (zeroForcingNumber_starGraph_none hr)
  have hnone_notMem_min : ∀ S : Set (Option (Fin r)),
      G.IsMinimumZeroForcingSet S → none ∉ S := by
    intro S hS hnone
    obtain ⟨hSZ, hScard⟩ := isMinimumZeroForcingSet_iff_ncard_eq.mp hS
    rw [hZ] at hScard
    have hle := (hzfs' S).mp hSZ
    have hsub : Option.some '' (Option.some ⁻¹' S) ⊆ S \ {none} := by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨hk, Option.some_ne_none k⟩
    have himg : (Option.some ⁻¹' S).ncard ≤ (S \ {none}).ncard := by
      rw [← Set.ncard_image_of_injective _ (Option.some_injective _)]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hsdiff := Set.ncard_sdiff_singleton_add_one hnone (Set.toFinite S)
    omega
  have hleaf_step : ∀ j : Fin r, G.Adj none (some j) ∧
      ∃ i : Fin r, i ≠ j ∧ ¬ G.Adj (some i) (some j) := by
    intro j
    let B : Set (Option (Fin r)) := Option.some '' ({j}ᶜ : Set (Fin r))
    have hsum_j : ({j} : Set (Fin r)).ncard + ({j}ᶜ : Set (Fin r)).ncard = r := by
      simpa [Nat.card_fin] using Set.ncard_add_ncard_compl ({j} : Set (Fin r))
    rw [Set.ncard_singleton] at hsum_j
    have hB_card : B.ncard = r - 1 := by
      rw [Set.ncard_image_of_injective _ (Option.some_injective _)]
      omega
    have hB_zf : G.IsZeroForcingSet B := by
      rw [hzfs', Set.preimage_image_eq _ (Option.some_injective _)]
      omega
    have hB_min : G.IsMinimumZeroForcingSet B :=
      isMinimumZeroForcingSet_iff_ncard_eq.mpr ⟨hB_zf, hB_card.trans hZ.symm⟩
    obtain ⟨L, hL, _, _, huniv, hlen⟩ := exists_isForcingSeq_of_isZeroForcingSet hB_zf
    have hcard_opt : Nat.card (Option (Fin r)) = r + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    rw [hB_card, hcard_opt] at hlen
    have hlen2 : L.length = 2 := by omega
    rcases L with _ | ⟨⟨u₁, w₁⟩, _ | ⟨⟨u₂, w₂⟩, _ | _⟩⟩
    · simp at hlen2
    · simp at hlen2
    · have hf₀ := (G.zeroForces_iff _ _ _).mp
        ((G.isForcingSeq_iff B [(u₁, w₁), (u₂, w₂)]).mp hL ⟨0, by simp⟩)
      have hf₁ := (G.zeroForces_iff _ _ _).mp
        ((G.isForcingSeq_iff B [(u₁, w₁), (u₂, w₂)]).mp hL ⟨1, by simp⟩)
      simp only [Fin.getElem_fin, forcingPrefix_zero] at hf₀ hf₁
      have hpref₁ : forcingPrefix B [(u₁, w₁), (u₂, w₂)] 1 = insert w₁ B := by
        ext z; simp [forcingPrefix_def, or_comm]
      rw [hpref₁] at hf₁
      have hrev_min : G.IsMinimumZeroForcingSet (forcingReversalSet [(u₁, w₁), (u₂, w₂)]) :=
        hL.isMinimumZeroForcingSet_forcingReversalSet huniv hB_min
      have hnone_fst : none = u₁ ∨ none = u₂ := by
        have hnot := hnone_notMem_min _ hrev_min
        exact Classical.or_iff_not_imp_left.mpr (by simpa [mem_forcingReversalSet] using hnot)
      have hnone_notB : none ∉ B := by rintro ⟨k, _, hk⟩; exact Option.some_ne_none k hk
      have hu₁_ne : u₁ ≠ none := fun h ↦ hnone_notB (h ▸ hf₀.1)
      have hu₂_eq : u₂ = none := (hnone_fst.resolve_left hu₁_ne.symm).symm
      have hw₁_eq : w₁ = none := by
        rcases Set.mem_insert_iff.mp (hu₂_eq ▸ hf₁.1) with h | h
        · exact h.symm
        · exact (hnone_notB h).elim
      have hsome_notB : some j ∉ B := by
        rintro ⟨k, hk, hkj⟩
        exact hk (Option.some_inj.mp hkj)
      have hw₂_eq : w₂ = some j := by
        have hj_mem : some j ∈ B ∪ {v | v ∈ ([(u₁, w₁), (u₂, w₂)] : List _).map Prod.snd} :=
          huniv ▸ Set.mem_univ (some j)
        rcases hj_mem with hB' | hsnd
        · exact (hsome_notB hB').elim
        · simp only [Set.mem_ofPred_eq, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hsnd
          rcases hsnd with h1 | h2
          · exact (Option.some_ne_none j (h1.trans hw₁_eq)).elim
          · exact h2.symm
      rw [hw₁_eq] at hf₀ hf₁
      rw [hu₂_eq, hw₂_eq] at hf₁
      obtain ⟨i, hi_ne, rfl⟩ : ∃ i : Fin r, i ≠ j ∧ some i = u₁ := by
        obtain ⟨i, hi, hiu⟩ := hf₀.1
        exact ⟨i, hi, hiu⟩
      refine ⟨hf₁.2.2.1, i, hi_ne, fun hadj_ij ↦ ?_⟩
      exact Option.some_ne_none j (hf₀.2.2.2 (some j) hadj_ij hsome_notB)
    · simp at hlen2
  have hadj_none : ∀ j : Fin r, G.Adj none (some j) := fun j ↦ (hleaf_step j).1
  have hnadj_leaves : ∀ j₁ j₂ : Fin r, ¬ G.Adj (some j₁) (some j₂) := by
    intro j₁ j₂ hadj₁₂
    have hj₁₂ : j₁ ≠ j₂ := fun h ↦ G.loopless.irrefl (some j₁) (h ▸ hadj₁₂)
    obtain ⟨i, hij₁, hnadj_ij₁⟩ := (hleaf_step j₁).2
    have hij₂ : i ≠ j₂ := fun h ↦ hnadj_ij₁ (h ▸ hadj₁₂.symm)
    let S : Set (Option (Fin r)) := ({some i, some j₂}ᶜ : Set (Option (Fin r)))
    have hf₁ : G.ZeroForces S (some j₁) (some j₂) :=
      ⟨by simp [S, hij₁.symm, hj₁₂], by simp [S], hadj₁₂, fun w hadj hw ↦ by
        simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Classical.not_not] at hw
        rcases hw with rfl | rfl
        · exact (hnadj_ij₁ hadj.symm).elim
        · rfl⟩
    have hins₁ : insert (some j₂) S = ({some i}ᶜ : Set (Option (Fin r))) := by
      ext z
      by_cases hzj₂ : z = some j₂ <;> simp [S, hzj₂, hij₂.symm]
    have hf₂ : G.ZeroForces ({some i}ᶜ : Set (Option (Fin r))) none (some i) :=
      ⟨by simp, by simp, hadj_none i, fun w _ hw ↦ by simpa using hw⟩
    have hins₂ : insert (some i) ({some i}ᶜ : Set (Option (Fin r))) = Set.univ := by
      ext z
      by_cases hzi : z = some i <;> simp [hzi]
    have hS_zf : G.IsZeroForcingSet S :=
      (G.isZeroForcingSet_insert_iff_of_zeroForces hf₁).mp <| by
        rw [hins₁]
        exact (G.isZeroForcingSet_insert_iff_of_zeroForces hf₂).mp
          (hins₂ ▸ G.isZeroForcingSet_univ)
    have hle := (hzfs' S).mp hS_zf
    have hpre : Option.some ⁻¹' S = ({i, j₂}ᶜ : Set (Fin r)) := by ext k; simp [S]
    have hsum : ({i, j₂} : Set (Fin r)).ncard + ({i, j₂}ᶜ : Set (Fin r)).ncard = r := by
      simpa [Nat.card_fin] using Set.ncard_add_ncard_compl ({i, j₂} : Set (Fin r))
    rw [Set.ncard_pair hij₂] at hsum
    rw [hpre] at hle
    omega
  ext x y
  cases x with
  | none =>
    cases y with
    | none => simp
    | some j =>
      exact ⟨fun _ ↦ starGraph_center_adj (Option.some_ne_none j).symm, fun _ ↦ hadj_none j⟩
  | some i =>
    cases y with
    | none =>
      exact ⟨fun _ ↦ starGraph_center_adj' (Option.some_ne_none i).symm,
        fun _ ↦ (hadj_none i).symm⟩
    | some j =>
      have hnot : ¬ (starGraph (none : Option (Fin r))).Adj (some i) (some j) := by
        simp [starGraph_adj]
      exact ⟨fun h ↦ (hnadj_leaves i j h).elim, fun h ↦ (hnot h).elim⟩

/-- Relabeled form of `eq_starGraph_of_forall_isZeroForcingSet_iff`: if there is a bijection
`e : V ≃ Option (Fin r)` (`2 ≤ r`) preserving and reflecting zero forcing sets against
`starGraph (none : Option (Fin r))`, then `G` is isomorphic to
`starGraph (none : Option (Fin r))`. -/
theorem nonempty_iso_starGraph_of_exists_equiv_isZeroForcingSet_iff {V : Type*} {r : ℕ}
    (hr : 2 ≤ r) {G : SimpleGraph V}
    (hex : ∃ e : V ≃ Option (Fin r), ∀ S : Set V,
      G.IsZeroForcingSet S ↔ (starGraph (none : Option (Fin r))).IsZeroForcingSet (e '' S)) :
    Nonempty (G ≃g starGraph (none : Option (Fin r))) := by
  obtain ⟨e, he⟩ := hex
  let G' : SimpleGraph (Option (Fin r)) := G.map e.toEmbedding
  let eIso : G ≃g G' := Iso.map e G
  have hzfs' : ∀ T : Set (Option (Fin r)),
      G'.IsZeroForcingSet T ↔ (starGraph (none : Option (Fin r))).IsZeroForcingSet T := fun T ↦ by
    have himg : eIso '' (e ⁻¹' T) = T := e.surjective.image_preimage T
    rw [← himg, eIso.isZeroForcingSet_image_iff, he (e ⁻¹' T), e.surjective.image_preimage T, himg]
  have heq : G' = starGraph (none : Option (Fin r)) :=
    eq_starGraph_of_forall_isZeroForcingSet_iff hr hzfs'
  exact ⟨heq ▸ eIso⟩

end StarUniqueness

/-! ### 4. Final TAR Uniqueness Theorems (Example 2.7 & Propositions 2.31, 2.32, 2.35) -/

section FinalUniquenessTheorems

/-- **Example 2.7** (`\label{star-irrelevant-center2}`, `main.tex:408–410`):
under the isomorphism `ztarStarGraphIso hr : ztar (starGraph none) ≃g starGraph none □ K_2`
(`2 ≤ r`), the irrelevant-set automorphism `zeroForcingParam.nuAut` for `R = {none}` acts by
reversing the two vertices of `K_2` (`Equiv.swap 0 1`). -/
theorem ztarStarGraphIso_nuAut_singleton_none {r : ℕ} (hr : 2 ≤ r)
    (hR : zeroForcingParam.IsXIrrelevantSet (starGraph (none : Option (Fin r))) {none})
    (p : Option (Fin r) × Fin 2) :
    let φ : ztar (starGraph (none : Option (Fin r))) ≃g
        ztar (starGraph (none : Option (Fin r))) := zeroForcingParam.nuAut hR
    ztarStarGraphIso hr (φ ((ztarStarGraphIso hr).symm p)) =
      (p.1, Equiv.swap 0 1 p.2) := by
  intro φ
  apply (ztarStarGraphIso hr).symm.injective
  rw [(ztarStarGraphIso hr).symm_apply_apply]
  refine Subtype.ext ?_
  have hval : (φ ((ztarStarGraphIso hr).symm p)).1 =
      nuSet {none} ((ztarStarGraphIso hr).symm p).1 :=
    zeroForcingParam.nuAut_val hR ((ztarStarGraphIso hr).symm p)
  rw [hval, nuSet_def, symmDiff_ztarStarGraphIso_symm_singleton_none hr p]

/-- **Proposition 2.31** (`\label{c:path-unique}`, `main.tex:780–783`):
if `G` is a finite isolate-free graph and `ztar G ≃g ztar (pathGraph n)` for `2 ≤ n`, then
`G ≃g pathGraph n`. -/
theorem nonempty_iso_pathGraph_of_ztar_iso {V : Type*} [Finite V]
    {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (hG : ∀ v : V, ¬ G.IsIsolated v)
    (e : ztar G ≃g ztar (pathGraph n)) :
    Nonempty (G ≃g pathGraph n) := by
  obtain ⟨hcard, hZ, _⟩ := ztar_iso_props hG (not_isIsolated_pathGraph hn) e
  rw [Nat.card_fin] at hcard
  rw [zeroForcingNumber_pathGraph (by omega)] at hZ
  exact nonempty_iso_pathGraph_of_zeroForcingNumber_eq_one hcard hn hZ

/-- **Proposition 2.32** (`main.tex:785–789`):
for any connected finite graph `G` and `2 ≤ n`, if `ztar G ≃g starGraph (none : Option (Fin n))`
($K_{1,n}$), then `G ≃g completeGraph (Fin n)` ($K_n$). -/
theorem nonempty_iso_completeGraph_of_ztar_iso_starGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {n : ℕ} (hn : 2 ≤ n)
    (hconn : G.Connected)
    (e : ztar G ≃g starGraph (none : Option (Fin n))) :
    Nonempty (G ≃g completeGraph (Fin n)) := by
  have hztar_card : Nat.card {S : Set V // G.IsZeroForcingSet S} = n + 1 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  have hG : ∀ v : V, ¬ G.IsIsolated v := by
    intro v hv
    have hall_eq : ∀ w : V, w = v := fun w ↦ by
      obtain ⟨p⟩ := hconn v w
      cases p with
      | nil => rfl
      | @cons _ u _ hadj _ => exact (hv u hadj).elim
    have huniq : ∀ S : {A : Set V // G.IsZeroForcingSet A},
        S = ⟨Set.univ, G.isZeroForcingSet_univ⟩ := fun S ↦ by
      refine Subtype.ext (Set.eq_univ_iff_forall.mpr fun w ↦ ?_)
      have : Nonempty V := hconn.nonempty
      have hne : S.1.Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun h0 ↦
          zeroForcingParam.not_isXSet_empty G (h0 ▸ S.2)
      obtain ⟨x, hx⟩ := hne
      exact ((hall_eq w).trans (hall_eq x).symm) ▸ hx
    let eUnit : {S : Set V // G.IsZeroForcingSet S} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨Set.univ, G.isZeroForcingSet_univ⟩
        left_inv := fun S ↦ (huniq S).symm
        right_inv := fun _ ↦ rfl }
    have h1 : Nat.card {S : Set V // G.IsZeroForcingSet S} = 1 := by
      rw [Nat.card_congr eUnit]; simp
    omega
  let e' : ztar G ≃g ztar (completeGraph (Fin n)) := e.trans (ztarCompleteGraphIso hn).symm
  obtain ⟨hcard, hZ, _⟩ := ztar_iso_props hG (not_isIsolated_completeGraph hn) e'
  rw [Nat.card_fin] at hcard
  rw [zeroForcingNumber_completeGraph_fin hn] at hZ
  exact nonempty_iso_completeGraph_of_zeroForcingNumber_eq_sub_one hconn hcard hZ

private def starOneBoxK2EquivHypercubeTwo : Option (Fin 1) × Fin 2 ≃ (Fin 2 → Bool) where
  toFun p i := if i = 0 then p.1.isSome else decide (p.2 = 1)
  invFun f := (if f 0 then some 0 else none, if f 1 then 1 else 0)
  left_inv := by
    rintro ⟨_ | k, b⟩ <;> fin_cases b <;>
      · try fin_cases k
        rfl
  right_inv f := by
    funext i
    fin_cases i
    · cases h0 : f 0 <;> simp [h0]
    · cases h1 : f 1 <;> simp [h1]

private def starOneBoxK2IsoHypercubeTwo :
    starGraph (none : Option (Fin 1)) □ completeGraph (Fin 2) ≃g hypercubeGraph 2 where
  toEquiv := starOneBoxK2EquivHypercubeTwo
  map_rel_iff' {p₁ p₂} := by
    rw [hypercubeGraph_adj_iff_hammingDist_eq_one, boxProd_adj, starGraph_adj,
      completeGraph_eq_top, top_adj]
    rcases p₁ with ⟨_ | k₁, b₁⟩ <;> rcases p₂ with ⟨_ | k₂, b₂⟩
    · fin_cases b₁ <;> fin_cases b₂ <;> decide
    · fin_cases k₂; fin_cases b₁ <;> fin_cases b₂ <;> decide
    · fin_cases k₁; fin_cases b₁ <;> fin_cases b₂ <;> decide
    · fin_cases k₁; fin_cases k₂; fin_cases b₁ <;> fin_cases b₂ <;> decide

/-- **Proposition 2.35** (`\label{p:star-unique}`, `main.tex:813–820`):
if `G` is a finite nonempty graph with no isolated vertices and
`ztar G ≃g starGraph (none : Option (Fin r)) □ completeGraph (Fin 2)` ($K_{1,r} \mathbin{\square}
K_2$), then `2 ≤ r`, `Nat.card V = r + 1`, and `G ≃g starGraph (none : Option (Fin r))`. -/
theorem nonempty_iso_starGraph_of_ztar_iso_star_box_k2 {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {r : ℕ}
    (hG : ∀ v : V, ¬ G.IsIsolated v)
    (e : ztar G ≃g starGraph (none : Option (Fin r)) □ completeGraph (Fin 2)) :
    2 ≤ r ∧ Nat.card V = r + 1 ∧ Nonempty (G ≃g starGraph (none : Option (Fin r))) := by
  have hr : 2 ≤ r := by
    rcases r with _ | _ | r'
    · have hcard_rhs : Nat.card (Option (Fin 0) × Fin 2) = 2 := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin,
          Nat.card_fin]
      have hcard_lhs : Nat.card {S : Set V // G.IsZeroForcingSet S} = 2 :=
        (Nat.card_congr e.toEquiv).trans hcard_rhs
      have h2 := XSetParam.two_le_natCard_of_forall_not_isIsolated hG
      have h3 := natCard_add_one_le_natCard_ztar hG
      omega
    · exfalso
      let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
      let G₀ : SimpleGraph (Fin (Nat.card V)) := G.comap eV.symm
      let eG : G ≃g G₀ := { toEquiv := eV, map_rel_iff' := by simp [G₀, eV.symm_apply_apply] }
      have hG₀ : ∀ i : Fin (Nat.card V), ¬ G₀.IsIsolated i := fun i hi ↦
        hG (eG.symm i) fun v hv ↦
          hi (eG v) (by simpa [eG.apply_symm_apply] using eG.map_adj_iff.mpr hv)
      have : Nonempty (Fin (Nat.card V)) := eV.symm.nonempty
      let eZ : ztar G₀ ≃g ztar G :=
        { toFun := fun S ↦ ⟨eG.symm '' S.1, (eG.symm.isZeroForcingSet_image_iff S.1).mpr S.2⟩
          invFun := fun T ↦ ⟨eG '' T.1, (eG.isZeroForcingSet_image_iff T.1).mpr T.2⟩
          left_inv := fun S ↦ Subtype.ext (by ext x; simp)
          right_inv := fun T ↦ Subtype.ext (by ext y; simp)
          map_rel_iff' := fun {S₁ S₂} ↦ by
            change (ztar G).Adj ⟨eG.symm '' S₁.1, _⟩ ⟨eG.symm '' S₂.1, _⟩ ↔ (ztar G₀).Adj S₁ S₂
            rw [ztar_adj, ztar_adj]
            have hsd : symmDiff (eG.symm '' S₁.1) (eG.symm '' S₂.1) =
                eG.symm '' symmDiff S₁.1 S₂.1 := by
              ext y; obtain ⟨x, rfl⟩ := eG.symm.surjective y
              simp [Set.mem_symmDiff, eG.symm.injective.mem_set_image]
            rw [hsd, eG.symm.injective.injOn.encard_image] }
      exact (isEmpty_ztar_iso_hypercubeGraph hG₀ 2).false
        ((eZ.trans e).trans starOneBoxK2IsoHypercubeTwo)
    · omega
  obtain ⟨hn, _⟩ := connected_of_ztar_iso_star_box_k2 hG hr ⟨e⟩
  let eStar : ztar G ≃g ztar (starGraph (none : Option (Fin r))) :=
    e.trans (ztarStarGraphIso hr).symm
  obtain ⟨ψ, hψ⟩ := exists_equiv_isZeroForcingSet_iff_of_ztar_iso
    hG (not_isIsolated_starGraph_none (by omega)) ⟨eStar⟩
  exact ⟨hr, hn, nonempty_iso_starGraph_of_exists_equiv_isZeroForcingSet_iff hr ⟨ψ, hψ⟩⟩

end FinalUniquenessTheorems

end Papers.arxiv_2205_09668
