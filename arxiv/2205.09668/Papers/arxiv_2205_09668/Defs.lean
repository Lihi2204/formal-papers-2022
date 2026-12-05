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

public import PaperLib.Combinatorics.PowerDomination.Basic
public import PaperLib.Combinatorics.PowerDomination.MinimalSets
public import PaperLib.Combinatorics.PowerDomination.PsdZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Universal $X$-Set Parameters and TAR Reconfiguration Graphs (`arXiv:2205.09668`)

This module formalizes the universal $X$-set parameter framework, token addition and removal (TAR)
reconfiguration graphs, connectivity thresholds, and universal structural theorems of Bong,
Carlson, Curtis, Haas, and Hogben in *Isomorphisms and properties of TAR reconfiguration graphs for
zero forcing and other $X$-set parameters* (`arXiv:2205.09668v1`):

1. **Universal $X$-set parameters (Section 1.1, Definition 1.1)**:
   - `XSetParam` axiomatizing upward-closed, nonempty, componentwise-decomposable, isomorphism-
     invariant vertex-set properties containing every $(|V|-1)$-subset on isolate-free graphs.
   - Canonical instances `zeroForcingParam` ($Z$), `psdZeroForcingParam` ($Z_+$),
     `dominationParam` ($\gamma$), and `powerDominationParam` ($\gamma_P$).
   - Minimal/minimum $X$-sets, `xNumber` ($X(G)$), and `upperXNumber` ($\overline{X}(G)$).
2. **TAR reconfiguration graphs and connectivity thresholds (Definitions 1.2–1.3)**:
   - `xtar` ($\mathscr{X}^{\mathrm{TAR}}(G)$), `xtarLe` ($\mathscr{X}_k^{\mathrm{TAR}}(G)$), and
     specializations `ztar`, `ztarLe`, `dtar`, `dtarLe`, `pdtar`, `pdtarLe`, `psdztar`, `psdztarLe`.
   - `lowerXConnNumber` ($\underline{x_0}(G)$), `xConnNumber` ($x_0(G)$), `lowerZConnNumber`
     ($\underline{z_0}(G)$), and `zConnNumber` ($z_0(G)$).
   - Disjoint isolate addition (`xtarSumBotIso`, `xtarLeSumBotIso`, `xNumber_sum_bot`) and
     $\delta(G) \le Z(G)$ (`minDegree_le_zeroForcingNumber`).
All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09668

open SimpleGraph

universe u

/-! ### 1. Universal $X$-Set Parameters and Canonical Instances -/

/-- An **$X$-set parameter** (`\label{X-set-param}`, Definition 1.1): a graph property `IsXSet`
assigning to every simple graph `G : SimpleGraph V` a family of subsets `S : Set V` satisfying:
(1) upward closure (`mono`) together with `Set.univ` being an $X$-set (`isXSet_univ`),
(2) the empty set is not an $X$-set of any nonempty graph (`not_isXSet_empty`),
(3) a set is an $X$-set iff its restriction to each connected component is an $X$-set
    (`isXSet_connectedComponents_iff`),
(4) every complement `{v}ᶜ` of a non-isolated vertex `v` is an $X$-set
    (`isXSet_compl_singleton_of_not_isIsolated`), and
graph isomorphism invariance (`isXSet_image_iff`). -/
structure XSetParam where
  /-- Predicate specifying when `S : Set V` is an $X$-set of `G : SimpleGraph V`. -/
  IsXSet : ∀ {V : Type u}, SimpleGraph V → Set V → Prop
  /-- The full vertex set `Set.univ` is an $X$-set of every graph. -/
  isXSet_univ : ∀ {V : Type u} (G : SimpleGraph V), IsXSet G Set.univ
  /-- Condition (1): upward closure under set inclusion. -/
  mono : ∀ {V : Type u} {G : SimpleGraph V} {S S' : Set V},
    IsXSet G S → S ⊆ S' → IsXSet G S'
  /-- Condition (2): the empty set is not an $X$-set of any nonempty graph. -/
  not_isXSet_empty : ∀ {V : Type u} [Nonempty V] (G : SimpleGraph V), ¬ IsXSet G ∅
  /-- Condition (3): a subset is an $X$-set iff its preimage on each connected component is an
  $X$-set of that component's induced graph. -/
  isXSet_connectedComponents_iff : ∀ {V : Type u} (G : SimpleGraph V) (S : Set V),
    IsXSet G S ↔ ∀ c : G.ConnectedComponent,
      IsXSet c.toSimpleGraph ((Subtype.val : c → V) ⁻¹' S)
  /-- Condition (4): if `v` is not isolated in `G`, then `{v}ᶜ` is an $X$-set of `G`. -/
  isXSet_compl_singleton_of_not_isIsolated : ∀ {V : Type u} {G : SimpleGraph V} {v : V},
    ¬ G.IsIsolated v → IsXSet G ({v}ᶜ : Set V)
  /-- Graph isomorphism invariance: `e '' S` is an $X$-set of `H` iff `S` is an $X$-set of `G`. -/
  isXSet_image_iff : ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V), IsXSet H (e '' S) ↔ IsXSet G S

section CanonicalParams

/-- Every singleton complement `{v}ᶜ` of a non-isolated vertex is a zero forcing set. -/
theorem isZeroForcingSet_compl_singleton_of_not_isIsolated {V : Type*}
    {G : SimpleGraph V} {v : V} (hv : ¬ G.IsIsolated v) :
    G.IsZeroForcingSet ({v}ᶜ : Set V) := by
  have hex : ∃ u, G.Adj v u := by
    by_contra hno
    exact hv fun u hadj ↦ hno ⟨u, hadj⟩
  obtain ⟨u, huv⟩ := hex
  have huv' : G.Adj u v := huv.symm
  have hu : u ∈ ({v}ᶜ : Set V) := G.ne_of_adj huv'
  have hzf : G.ZeroForces ({v}ᶜ : Set V) u v :=
    (G.zeroForces_iff ({v}ᶜ : Set V) u v).mpr
      ⟨hu, by simp, huv', fun w _ hw ↦ by simpa using hw⟩
  exact (G.isZeroForcingSet_insert_iff_of_zeroForces hzf).mp (by
    have hins : insert v ({v}ᶜ : Set V) = Set.univ := by ext z; by_cases hzv : z = v <;> simp [hzv]
    rw [hins]
    exact G.isZeroForcingSet_univ)

/-- Standard zero forcing ($Z$) as an `XSetParam`. -/
@[expose] def zeroForcingParam : XSetParam.{u} where
  IsXSet G S := G.IsZeroForcingSet S
  isXSet_univ G := G.isZeroForcingSet_univ
  mono hS hSS' := hS.mono hSS'
  not_isXSet_empty G h := not_isEmpty_of_nonempty _ ((G.isZeroForcingSet_empty_iff).mp h)
  isXSet_connectedComponents_iff G S := G.isZeroForcingSet_connectedComponents_iff S
  isXSet_compl_singleton_of_not_isIsolated hv :=
    isZeroForcingSet_compl_singleton_of_not_isIsolated hv
  isXSet_image_iff e S := e.isZeroForcingSet_image_iff S

@[simp, grind =]
lemma zeroForcingParam_isXSet {V : Type u} (G : SimpleGraph V) (S : Set V) :
    zeroForcingParam.IsXSet G S ↔ G.IsZeroForcingSet S := by exact Iff.rfl

/-- Positive semidefinite zero forcing ($Z_+$) as an `XSetParam`. -/
@[expose] def psdZeroForcingParam : XSetParam.{u} where
  IsXSet G S := G.IsPsdZeroForcingSet S
  isXSet_univ G := G.isPsdZeroForcingSet_univ
  mono hS hSS' := hS.mono hSS'
  not_isXSet_empty G h := not_isEmpty_of_nonempty _ ((G.isPsdZeroForcingSet_empty_iff).mp h)
  isXSet_connectedComponents_iff G S := G.isPsdZeroForcingSet_connectedComponents_iff S
  isXSet_compl_singleton_of_not_isIsolated hv :=
    SimpleGraph.isPsdZeroForcingSet_compl_singleton_of_not_isIsolated hv
  isXSet_image_iff e S := e.isPsdZeroForcingSet_image_iff S

@[simp, grind =]
lemma psdZeroForcingParam_isXSet {V : Type u} (G : SimpleGraph V) (S : Set V) :
    psdZeroForcingParam.IsXSet G S ↔ G.IsPsdZeroForcingSet S := by exact Iff.rfl

/-- Graph domination ($\gamma$) as an `XSetParam`. -/
@[expose] def dominationParam : XSetParam.{u} where
  IsXSet G S := G.IsDominatingSet S
  isXSet_univ G := G.isDominatingSet_univ
  mono hS hSS' := hS.mono hSS'
  not_isXSet_empty G h := not_isEmpty_of_nonempty _ ((G.isDominatingSet_empty_iff).mp h)
  isXSet_connectedComponents_iff G S := G.isDominatingSet_connectedComponents_iff S
  isXSet_compl_singleton_of_not_isIsolated hv :=
    SimpleGraph.isDominatingSet_compl_singleton_of_not_isIsolated hv
  isXSet_image_iff e S := e.isDominatingSet_image_iff S

@[simp, grind =]
lemma dominationParam_isXSet {V : Type u} (G : SimpleGraph V) (S : Set V) :
    dominationParam.IsXSet G S ↔ G.IsDominatingSet S := by exact Iff.rfl

/-- Power domination ($\gamma_P$) as an `XSetParam`. -/
@[expose] def powerDominationParam : XSetParam.{u} where
  IsXSet G S := G.IsPowerDominatingSet S
  isXSet_univ G := G.isPowerDominatingSet_univ
  mono hS hSS' := hS.mono hSS'
  not_isXSet_empty G h := not_isEmpty_of_nonempty _ ((G.isPowerDominatingSet_empty_iff).mp h)
  isXSet_connectedComponents_iff G S := G.isPowerDominatingSet_connectedComponents_iff S
  isXSet_compl_singleton_of_not_isIsolated hv :=
    SimpleGraph.isPowerDominatingSet_compl_singleton_of_not_isIsolated hv
  isXSet_image_iff e S := e.isPowerDominatingSet_image_iff S

@[simp, grind =]
lemma powerDominationParam_isXSet {V : Type u} (G : SimpleGraph V) (S : Set V) :
    powerDominationParam.IsXSet G S ↔ G.IsPowerDominatingSet S := by exact Iff.rfl

end CanonicalParams

namespace XSetParam

section BasicAPI

variable (X : XSetParam.{u}) {V W : Type u}

/-- Preimage invariance of `IsXSet` under graph isomorphism. -/
lemma isXSet_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (T : Set W) :
    X.IsXSet G (e ⁻¹' T) ↔ X.IsXSet H T := by
  rw [← X.isXSet_image_iff e, e.surjective.image_preimage]

/-- Every finite nonempty graph with no isolated vertices has at least `2` vertices. -/
lemma two_le_natCard_of_forall_not_isIsolated [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) : 2 ≤ Nat.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hex : ∃ w, G.Adj v w := by
    by_contra hno
    exact hiso v fun w hadj ↦ hno ⟨w, hadj⟩
  obtain ⟨w, hvw⟩ := hex
  have : Nontrivial V := ⟨⟨v, w, G.ne_of_adj hvw⟩⟩
  exact Nat.lt_iff_add_one_le.mp Finite.one_lt_card

/-- Condition (4) in cardinality form (`main.tex:194`): on a finite graph with no isolated vertices,
every subset of cardinality `Nat.card V - 1` is an $X$-set. -/
theorem isXSet_of_ncard_eq_sub_one [Finite V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) {S : Set V} (hS : S.ncard = Nat.card V - 1) :
    X.IsXSet G S := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hSU : S = Set.univ := Set.eq_univ_of_forall fun v ↦ (IsEmpty.false v).elim
    exact hSU ▸ X.isXSet_univ G
  · have hpos : 1 ≤ Nat.card V := Nat.card_pos
    have hcompl : Sᶜ.ncard = 1 := by
      have hsum := Set.ncard_add_ncard_compl S
      omega
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hcompl
    have hSc : S = ({v}ᶜ : Set V) := by
      rw [← compl_compl S, hv]
    rw [hSc]
    exact X.isXSet_compl_singleton_of_not_isIsolated (hiso v)

/-- On an edgeless graph `⊥`, `Set.univ` is the unique $X$-set. -/
theorem isXSet_bot_iff (S : Set V) :
    X.IsXSet (⊥ : SimpleGraph V) S ↔ S = Set.univ := by
  refine ⟨fun hS ↦ Set.eq_univ_iff_forall.mpr fun v ↦ ?_, fun h ↦ h ▸ X.isXSet_univ _⟩
  by_contra hv
  have hcomp := (X.isXSet_connectedComponents_iff (⊥ : SimpleGraph V) S).mp hS
    ((⊥ : SimpleGraph V).connectedComponentMk v)
  have : Nonempty ((⊥ : SimpleGraph V).connectedComponentMk v) :=
    ⟨⟨v, ConnectedComponent.connectedComponentMk_mem⟩⟩
  have hempty : ((Subtype.val : (⊥ : SimpleGraph V).connectedComponentMk v → V) ⁻¹' S) = ∅ := by
    ext ⟨w, hw⟩
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    have hreach : (⊥ : SimpleGraph V).Reachable v w :=
      ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hw).symm
    have hvw : v = w := by
      rcases hreach with ⟨p⟩
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj
    exact hvw ▸ hv
  rw [hempty] at hcomp
  exact X.not_isXSet_empty _ hcomp

private lemma reachable_sum_inl_iff {G : SimpleGraph V} {H : SimpleGraph W} {v v' : V} :
    (G ⊕g H).Reachable (.inl v) (.inl v') ↔ G.Reachable v v' := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h.map Embedding.sumInl.toHom⟩
  have hgen : ∀ (x y : V ⊕ W) (q : (G ⊕g H).Walk x y) (u u' : V),
      x = .inl u → y = .inl u' → G.Reachable u u' := by
    intro x y q
    induction q with
    | nil =>
      intro u u' hx hy
      cases hx.symm.trans hy
      exact Reachable.refl u
    | @cons x z y hadj q ih =>
      intro u u' rfl rfl
      rcases z with w | w
      · exact (Adj.reachable (sum_adj_inl.mp hadj)).trans (ih w u' rfl rfl)
      · exact (not_adj_sum_inl_inr u w hadj).elim
  exact hgen _ _ p v v' rfl rfl

private def sumInlComponentIso (G : SimpleGraph V) (H : SimpleGraph W) (v₀ : V) :
    (G.connectedComponentMk v₀).toSimpleGraph ≃g
      ((G ⊕g H).connectedComponentMk (.inl v₀)).toSimpleGraph where
  toFun x := ⟨.inl x.1, (ConnectedComponent.mem_supp_iff _ _).mpr <|
    ConnectedComponent.eq.mpr <| reachable_sum_inl_iff.mpr <|
      ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp x.2)⟩
  invFun y :=
    match y with
    | ⟨.inl v, hv⟩ => ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr <|
        ConnectedComponent.eq.mpr <| reachable_sum_inl_iff.mp <|
          ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hv)⟩
    | ⟨.inr w, hv⟩ => (not_reachable_sum_inl_inr v₀ w
        (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hv).symm)).elim
  left_inv x := by ext; rfl
  right_inv := by
    rintro ⟨v | w, hv⟩
    · ext; rfl
    · exact (not_reachable_sum_inl_inr v₀ w
        (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hv).symm)).elim
  map_rel_iff' {x₁ x₂} := by
    rw [ConnectedComponent.toSimpleGraph_adj, ConnectedComponent.toSimpleGraph_adj]
    exact sum_adj_inl

/-- Condition (3) on binary disjoint unions: `S` is an $X$-set of `G ⊕g H` iff its left and right
preimages are $X$-sets of `G` and `H`. -/
@[simp, grind =]
theorem isXSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    X.IsXSet (G ⊕g H) S ↔ X.IsXSet G (Sum.inl ⁻¹' S) ∧ X.IsXSet H (Sum.inr ⁻¹' S) := by
  have hinl_comp : ∀ v₀ : V,
      X.IsXSet ((G ⊕g H).connectedComponentMk (.inl v₀)).toSimpleGraph
        ((Subtype.val : (G ⊕g H).connectedComponentMk (.inl v₀) → V ⊕ W) ⁻¹' S) ↔
      X.IsXSet (G.connectedComponentMk v₀).toSimpleGraph
        ((Subtype.val : G.connectedComponentMk v₀ → V) ⁻¹' (Sum.inl ⁻¹' S)) := fun v₀ ↦ by
    rw [← X.isXSet_preimage_iff (sumInlComponentIso G H v₀)]
    rfl
  have hinr_comp : ∀ w₀ : W,
      X.IsXSet ((G ⊕g H).connectedComponentMk (.inr w₀)).toSimpleGraph
        ((Subtype.val : (G ⊕g H).connectedComponentMk (.inr w₀) → V ⊕ W) ⁻¹' S) ↔
      X.IsXSet (H.connectedComponentMk w₀).toSimpleGraph
        ((Subtype.val : H.connectedComponentMk w₀ → W) ⁻¹' (Sum.inr ⁻¹' S)) := fun w₀ ↦ by
    let eComm : ((H ⊕g G).connectedComponentMk (.inl w₀)).toSimpleGraph ≃g
        ((G ⊕g H).connectedComponentMk (.inr w₀)).toSimpleGraph :=
      { toFun := fun y ↦ ⟨Iso.sumComm y.1, (ConnectedComponent.mem_supp_iff _ _).mpr <| by
          have hy := (ConnectedComponent.mem_supp_iff _ _).mp y.2
          exact ConnectedComponent.sound ((ConnectedComponent.exact hy).map Iso.sumComm.toHom)⟩
        invFun := fun z ↦ ⟨Iso.sumComm.symm z.1, (ConnectedComponent.mem_supp_iff _ _).mpr <| by
          have hz := (ConnectedComponent.mem_supp_iff _ _).mp z.2
          exact ConnectedComponent.sound
            ((ConnectedComponent.exact hz).map Iso.sumComm.symm.toHom)⟩
        left_inv := fun y ↦ by ext; simp [Iso.sumComm]
        right_inv := fun z ↦ by ext; simp [Iso.sumComm]
        map_rel_iff' := fun {a b} ↦ by
          rw [ConnectedComponent.toSimpleGraph_adj, ConnectedComponent.toSimpleGraph_adj]
          exact Iso.sumComm.map_adj_iff }
    let e := (sumInlComponentIso H G w₀).trans eComm
    rw [← X.isXSet_preimage_iff e]
    rfl
  rw [X.isXSet_connectedComponents_iff (G ⊕g H) S,
    X.isXSet_connectedComponents_iff G (Sum.inl ⁻¹' S),
    X.isXSet_connectedComponents_iff H (Sum.inr ⁻¹' S),
    ConnectedComponent.forall, ConnectedComponent.forall, ConnectedComponent.forall]
  refine ⟨fun h ↦ ⟨fun v ↦ (hinl_comp v).mp (h (.inl v)), fun w ↦ (hinr_comp w).mp (h (.inr w))⟩,
    fun ⟨h₁, h₂⟩ x ↦ ?_⟩
  rcases x with v | w
  · exact (hinl_comp v).mpr (h₁ v)
  · exact (hinr_comp w).mpr (h₂ w)

/-! ### 2. Minimal and Minimum $X$-Sets, $X(G)$, and $\overline{X}(G)$ -/

/-- A subset `S` is an inclusion-**minimal $X$-set** of `G` if it is an $X$-set and no proper
subset of `S` is an $X$-set. -/
def IsMinimalXSet (G : SimpleGraph V) (S : Set V) : Prop :=
  X.IsXSet G S ∧ ∀ T : Set V, T ⊂ S → ¬ X.IsXSet G T

lemma isMinimalXSet_def (G : SimpleGraph V) (S : Set V) :
    X.IsMinimalXSet G S = (X.IsXSet G S ∧ ∀ T : Set V, T ⊂ S → ¬ X.IsXSet G T) := by exact rfl

@[grind =]
lemma isMinimalXSet_iff (G : SimpleGraph V) (S : Set V) :
    X.IsMinimalXSet G S ↔ X.IsXSet G S ∧ ∀ T : Set V, T ⊂ S → ¬ X.IsXSet G T := by exact Iff.rfl

lemma IsMinimalXSet.isXSet {G : SimpleGraph V} {S : Set V} (h : X.IsMinimalXSet G S) :
    X.IsXSet G S := h.1

lemma IsMinimalXSet.not_isXSet_of_ssubset {G : SimpleGraph V} {S T : Set V}
    (h : X.IsMinimalXSet G S) (hTS : T ⊂ S) : ¬ X.IsXSet G T := h.2 T hTS

/-- Characterization of `IsMinimalXSet` via single-vertex removal. -/
theorem isMinimalXSet_iff_sdiff_singleton (G : SimpleGraph V) (S : Set V) :
    X.IsMinimalXSet G S ↔ X.IsXSet G S ∧ ∀ v ∈ S, ¬ X.IsXSet G (S \ {v}) := by
  refine ⟨fun ⟨hS, hmin⟩ ↦ ⟨hS, fun v hv ↦ hmin (S \ {v})
    ⟨Set.sdiff_subset, fun hsub ↦ (hsub hv).2 rfl⟩⟩, fun ⟨hS, hrem⟩ ↦ ⟨hS, fun T hTS hT ↦ ?_⟩⟩
  obtain ⟨v, hvS, hvT⟩ := Set.exists_of_ssubset hTS
  exact hrem v hvS (X.mono hT (Set.subset_sdiff_singleton hTS.1 hvT))

/-- Graph isomorphisms preserve and reflect minimal $X$-sets. -/
lemma isMinimalXSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    X.IsMinimalXSet H (e '' S) ↔ X.IsMinimalXSet G S := by
  rw [isMinimalXSet_iff, isMinimalXSet_iff, X.isXSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h T hTS hT ↦ h (e '' T)
    (e.injective.image_strictMono hTS) ((X.isXSet_image_iff e T).mpr hT),
    fun h T' hT' hT'X ↦ ?_⟩
  refine h (e ⁻¹' T') ?_ ((X.isXSet_preimage_iff e T').mpr hT'X)
  refine ⟨fun x hx ↦ ?_, fun hss ↦ hT'.2 ?_⟩
  · obtain ⟨z, hzS, hez⟩ := hT'.1 hx
    exact e.injective hez ▸ hzS
  · intro y hy
    obtain ⟨x, hxS, rfl⟩ := hy
    exact hss hxS

/-- Every $X$-set of a finite graph contains a minimal $X$-set. -/
theorem exists_subset_isMinimalXSet [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : X.IsXSet G S) : ∃ T : Set V, T ⊆ S ∧ X.IsMinimalXSet G T := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ T : Set V, T ⊆ S ∧ X.IsXSet G T ∧ T.ncard = k
  have hex : ∃ k, P k := ⟨S.ncard, S, Set.Subset.rfl, hS, rfl⟩
  obtain ⟨T, hTS, hTX, hcard⟩ := Nat.find_spec hex
  refine ⟨T, hTS, hTX, fun U hUT hUX ↦ ?_⟩
  have hlt : U.ncard < Nat.find hex := hcard ▸ Set.ncard_lt_ncard hUT (Set.toFinite T)
  exact Nat.find_min hex hlt ⟨U, hUT.1.trans hTS, hUX, rfl⟩

/-- The **$X$-number** $X(G)$: minimum cardinality of an $X$-set of `G`. -/
noncomputable def xNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, X.IsXSet G S ∧ S.ncard = k}

lemma xNumber_def (G : SimpleGraph V) :
    X.xNumber G = sInf {k : ℕ | ∃ S : Set V, X.IsXSet G S ∧ S.ncard = k} := by exact rfl

/-- Attainment of `X.xNumber G` by an $X$-set. -/
theorem exists_isXSet_ncard_eq (G : SimpleGraph V) :
    ∃ S : Set V, X.IsXSet G S ∧ S.ncard = X.xNumber G :=
  Nat.sInf_mem (s := {k : ℕ | ∃ S : Set V, X.IsXSet G S ∧ S.ncard = k})
    ⟨(Set.univ : Set V).ncard, Set.univ, X.isXSet_univ G, rfl⟩

lemma xNumber_le_of_isXSet {G : SimpleGraph V} {S : Set V} (hS : X.IsXSet G S) :
    X.xNumber G ≤ S.ncard :=
  Nat.sInf_le ⟨S, hS, rfl⟩

lemma le_xNumber_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ X.xNumber G ↔ ∀ S : Set V, X.IsXSet G S → k ≤ S.ncard := by
  refine ⟨fun hk S hS ↦ hk.trans (X.xNumber_le_of_isXSet hS), fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := X.exists_isXSet_ncard_eq G
  exact hcard ▸ h S hS

lemma xNumber_le_natCard (G : SimpleGraph V) : X.xNumber G ≤ Nat.card V := by
  simpa [Set.ncard_univ] using X.xNumber_le_of_isXSet (X.isXSet_univ G)

theorem one_le_xNumber [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ X.xNumber G := by
  rw [X.le_xNumber_iff]
  intro S hS
  have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ X.not_isXSet_empty G (h0 ▸ hS)
  exact (Set.ncard_pos (Set.toFinite S)).mpr hne

lemma xNumber_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    X.xNumber G = X.xNumber H := by
  apply le_antisymm
  · rw [X.le_xNumber_iff]
    intro T hT
    have hpre : (e ⁻¹' T).ncard = T.ncard :=
      Set.ncard_preimage_of_injective_subset_range e.injective (by simp)
    exact hpre ▸ X.xNumber_le_of_isXSet ((X.isXSet_preimage_iff e T).mpr hT)
  · rw [X.le_xNumber_iff]
    intro S hS
    have himg : (e '' S).ncard = S.ncard := Set.ncard_image_of_injective S e.injective
    exact himg ▸ X.xNumber_le_of_isXSet ((X.isXSet_image_iff e S).mpr hS)

/-- A subset `S` is a **minimum $X$-set** of `G` if it is an $X$-set of minimum cardinality. -/
def IsMinimumXSet (G : SimpleGraph V) (S : Set V) : Prop :=
  X.IsXSet G S ∧ ∀ T : Set V, X.IsXSet G T → S.ncard ≤ T.ncard

lemma isMinimumXSet_def (G : SimpleGraph V) (S : Set V) :
    X.IsMinimumXSet G S = (X.IsXSet G S ∧ ∀ T : Set V, X.IsXSet G T → S.ncard ≤ T.ncard) := by
  exact rfl

theorem isMinimumXSet_iff_ncard_eq {G : SimpleGraph V} {S : Set V} :
    X.IsMinimumXSet G S ↔ X.IsXSet G S ∧ S.ncard = X.xNumber G := by
  refine ⟨fun ⟨hS, hmin⟩ ↦ ⟨hS, le_antisymm ?_ (X.xNumber_le_of_isXSet hS)⟩,
    fun ⟨hS, hcard⟩ ↦ ⟨hS, fun T hT ↦ hcard ▸ X.xNumber_le_of_isXSet hT⟩⟩
  obtain ⟨T, hT, hTcard⟩ := X.exists_isXSet_ncard_eq G
  exact hTcard ▸ hmin T hT

theorem exists_isMinimumXSet (G : SimpleGraph V) : ∃ S : Set V, X.IsMinimumXSet G S := by
  obtain ⟨S, hS, hcard⟩ := X.exists_isXSet_ncard_eq G
  exact ⟨S, X.isMinimumXSet_iff_ncard_eq.mpr ⟨hS, hcard⟩⟩

theorem isMinimalXSet_of_isMinimumXSet [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : X.IsMinimumXSet G S) : X.IsMinimalXSet G S :=
  ⟨hS.1, fun T hTS hT ↦ Nat.not_lt.mpr (hS.2 T hT) (Set.ncard_lt_ncard hTS (Set.toFinite S))⟩

/-- The **upper $X$-number** $\overline{X}(G)$: maximum cardinality of a minimal $X$-set of `G`. -/
noncomputable def upperXNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, X.IsMinimalXSet G S ∧ S.ncard = k}

lemma upperXNumber_def (G : SimpleGraph V) :
    X.upperXNumber G = sSup {k : ℕ | ∃ S : Set V, X.IsMinimalXSet G S ∧ S.ncard = k} := by
  exact rfl

lemma bddAbove_minimalXSet_ncard [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : Set V, X.IsMinimalXSet G S ∧ S.ncard = k} :=
  ⟨Nat.card V, fun _ ⟨S, _, hk⟩ ↦ hk ▸ Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
    |>.trans (by simp [Set.ncard_univ])⟩

lemma ncard_le_upperXNumber [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : X.IsMinimalXSet G S) : S.ncard ≤ X.upperXNumber G :=
  le_csSup (X.bddAbove_minimalXSet_ncard G) ⟨S, hS, rfl⟩

theorem exists_isMinimalXSet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, X.IsMinimalXSet G S ∧ S.ncard = X.upperXNumber G := by
  obtain ⟨M, _, hM⟩ := X.exists_subset_isMinimalXSet (X.isXSet_univ G)
  exact Nat.sSup_mem (s := {k : ℕ | ∃ S : Set V, X.IsMinimalXSet G S ∧ S.ncard = k})
    ⟨M.ncard, M, hM, rfl⟩ (X.bddAbove_minimalXSet_ncard G)

lemma upperXNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    X.upperXNumber G ≤ k ↔ ∀ S : Set V, X.IsMinimalXSet G S → S.ncard ≤ k := by
  refine ⟨fun hk S hS ↦ (X.ncard_le_upperXNumber hS).trans hk, fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := X.exists_isMinimalXSet_ncard_eq G
  exact hcard ▸ h S hS

theorem xNumber_le_upperXNumber [Finite V] (G : SimpleGraph V) :
    X.xNumber G ≤ X.upperXNumber G := by
  obtain ⟨S, hS⟩ := X.exists_isMinimumXSet G
  have hcard := (X.isMinimumXSet_iff_ncard_eq.mp hS).2
  exact hcard ▸ X.ncard_le_upperXNumber (X.isMinimalXSet_of_isMinimumXSet hS)

lemma upperXNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    X.upperXNumber G ≤ Nat.card V := by
  rw [X.upperXNumber_le_iff]
  intro S _
  simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)

/-- On a finite nonempty graph with no isolated vertices, `Set.univ` is never a minimal $X$-set,
so `X.upperXNumber G ≤ Nat.card V - 1`. -/
theorem upperXNumber_le_natCard_sub_one [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) : X.upperXNumber G ≤ Nat.card V - 1 := by
  rw [X.upperXNumber_le_iff]
  intro S hS
  have hne_univ : S ≠ Set.univ := by
    intro huniv
    obtain ⟨v⟩ := ‹Nonempty V›
    have hcompl : X.IsXSet G ({v}ᶜ : Set V) :=
      X.isXSet_compl_singleton_of_not_isIsolated (hiso v)
    have hss : ({v}ᶜ : Set V) ⊂ Set.univ :=
      ⟨Set.subset_univ _, fun h ↦ (h (Set.mem_univ v)) rfl⟩
    exact hS.2 ({v}ᶜ) (huniv.symm ▸ hss) hcompl
  have hlt : S.ncard < (Set.univ : Set V).ncard :=
    Set.ncard_lt_ncard ⟨Set.subset_univ S, fun h ↦ hne_univ (Set.eq_univ_of_univ_subset h)⟩
      (Set.toFinite _)
  rw [Set.ncard_univ] at hlt
  omega

lemma upperXNumber_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : X.upperXNumber G = X.upperXNumber H := by
  apply le_antisymm
  · rw [X.upperXNumber_le_iff]
    intro S hS
    have himg : (e '' S).ncard = S.ncard := Set.ncard_image_of_injective S e.injective
    exact himg ▸ X.ncard_le_upperXNumber ((X.isMinimalXSet_image_iff e S).mpr hS)
  · rw [X.upperXNumber_le_iff]
    intro T hT
    have himg : (e.symm '' T).ncard = T.ncard := Set.ncard_image_of_injective T e.symm.injective
    exact himg ▸ X.ncard_le_upperXNumber ((X.isMinimalXSet_image_iff e.symm T).mpr hT)

/-- Additivity of `X.xNumber` over binary disjoint union of finite graphs. -/
theorem xNumber_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    X.xNumber (G ⊕g H) = X.xNumber G + X.xNumber H := by
  apply le_antisymm
  · obtain ⟨S₁, hS₁, hc₁⟩ := X.exists_isXSet_ncard_eq G
    obtain ⟨S₂, hS₂, hc₂⟩ := X.exists_isXSet_ncard_eq H
    let S : Set (V ⊕ W) := Sum.inl '' S₁ ∪ Sum.inr '' S₂
    have hSX : X.IsXSet (G ⊕g H) S := by
      rw [X.isXSet_sum_iff]
      have hp₁ : Sum.inl ⁻¹' S = S₁ := by ext x; simp [S]
      have hp₂ : Sum.inr ⁻¹' S = S₂ := by ext y; simp [S]
      exact ⟨hp₁ ▸ hS₁, hp₂ ▸ hS₂⟩
    have hdisj : Disjoint (Sum.inl '' S₁ : Set (V ⊕ W)) (Sum.inr '' S₂) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
    have hcard : S.ncard = S₁.ncard + S₂.ncard := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]
    exact (X.xNumber_le_of_isXSet hSX).trans (by omega)
  · rw [X.le_xNumber_iff]
    intro S hS
    obtain ⟨h₁, h₂⟩ := (X.isXSet_sum_iff G H S).mp hS
    have hdecomp : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
      ext (v | w) <;> simp
    have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S)) (Sum.inr '' (Sum.inr ⁻¹' S)) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
    have hcard : S.ncard = (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
      conv_lhs => rw [hdecomp]
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]
    have hle₁ := X.xNumber_le_of_isXSet h₁
    have hle₂ := X.xNumber_le_of_isXSet h₂
    omega

end BasicAPI

end XSetParam

section ParamBridges

variable {V : Type u}

@[simp, grind =]
lemma zeroForcingParam_isMinimalXSet (G : SimpleGraph V) (S : Set V) :
    zeroForcingParam.IsMinimalXSet G S ↔ G.IsMinimalZeroForcingSet S := by exact Iff.rfl

@[simp, grind =]
lemma zeroForcingParam_isMinimumXSet (G : SimpleGraph V) (S : Set V) :
    zeroForcingParam.IsMinimumXSet G S ↔ G.IsMinimumZeroForcingSet S := by exact Iff.rfl

@[simp]
lemma zeroForcingParam_xNumber (G : SimpleGraph V) :
    zeroForcingParam.xNumber G = G.zeroForcingNumber := by
  rw [XSetParam.xNumber_def, SimpleGraph.zeroForcingNumber_def]
  rfl

@[simp]
lemma zeroForcingParam_upperXNumber (G : SimpleGraph V) :
    zeroForcingParam.upperXNumber G = G.upperZeroForcingNumber := by
  rw [XSetParam.upperXNumber_def, SimpleGraph.upperZeroForcingNumber_def]
  rfl

@[simp, grind =]
lemma psdZeroForcingParam_isMinimalXSet (G : SimpleGraph V) (S : Set V) :
    psdZeroForcingParam.IsMinimalXSet G S ↔ G.IsMinimalPsdZeroForcingSet S := by exact Iff.rfl

@[simp, grind =]
lemma psdZeroForcingParam_isMinimumXSet (G : SimpleGraph V) (S : Set V) :
    psdZeroForcingParam.IsMinimumXSet G S ↔ G.IsMinimumPsdZeroForcingSet S := by exact Iff.rfl

@[simp]
lemma psdZeroForcingParam_xNumber (G : SimpleGraph V) :
    psdZeroForcingParam.xNumber G = G.psdZeroForcingNumber := by
  rw [XSetParam.xNumber_def, SimpleGraph.psdZeroForcingNumber_def]
  rfl

@[simp]
lemma psdZeroForcingParam_upperXNumber (G : SimpleGraph V) :
    psdZeroForcingParam.upperXNumber G = G.upperPsdZeroForcingNumber := by
  rw [XSetParam.upperXNumber_def, SimpleGraph.upperPsdZeroForcingNumber_def]
  rfl

@[simp, grind =]
lemma powerDominationParam_isMinimalXSet (G : SimpleGraph V) (S : Set V) :
    powerDominationParam.IsMinimalXSet G S ↔ G.IsMinimalPowerDominatingSet S := by exact Iff.rfl

@[simp, grind =]
lemma powerDominationParam_isMinimumXSet (G : SimpleGraph V) (S : Set V) :
    powerDominationParam.IsMinimumXSet G S ↔ G.IsMinimumPowerDominatingSet S := by exact Iff.rfl

@[simp]
lemma powerDominationParam_xNumber (G : SimpleGraph V) :
    powerDominationParam.xNumber G = G.powerDomNumber := by
  rw [XSetParam.xNumber_def, SimpleGraph.powerDomNumber_def]
  rfl

@[simp]
lemma powerDominationParam_upperXNumber (G : SimpleGraph V) :
    powerDominationParam.upperXNumber G = G.upperPowerDomNumber := by
  rw [XSetParam.upperXNumber_def, SimpleGraph.upperPowerDomNumber_def]
  rfl

@[simp]
lemma dominationParam_xNumber [Fintype V] (G : SimpleGraph V) :
    dominationParam.xNumber G = G.dominationNumber := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    have hncard : (S : Set V).ncard = S.card := by simp
    exact (dominationParam.xNumber_le_of_isXSet hS).trans (hncard.trans hcard).le
  · rw [dominationParam.le_xNumber_iff]
    intro S hS
    let Sf : Finset V := S.toFinset
    have hSf : G.IsDominatingSet (Sf : Set V) := by simpa [Sf] using hS
    have hle := G.dominationNumber_le_of_isDominatingSet hSf
    simpa [Sf, Set.ncard_eq_toFinset_card'] using hle

/-- Minimum degree bounds the zero forcing number (`main.tex:212`: $\delta(G) \le Z(G)$). -/
theorem minDegree_le_zeroForcingNumber [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree ≤ G.zeroForcingNumber := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · rw [G.le_zeroForcingNumber_iff]
    intro B hB
    by_cases hBU : B = Set.univ
    · subst hBU
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      exact G.minDegree_lt_card.le
    · have hnotst : ¬ G.IsStalledZeroForcingSet B := fun hst ↦
        hst.isFailedZeroForcingSet_of_ne_univ hBU hB
      have hex : ∃ u w, G.ZeroForces B u w := by
        by_contra hno
        apply hnotst
        rw [isStalledZeroForcingSet_iff, Set.Subset.antisymm_iff]
        refine ⟨fun w hw ↦ ?_, G.subset_zeroForcingStep B⟩
        rcases (G.mem_zeroForcingStep B w).mp hw with hwB | ⟨u, hzf⟩
        · exact hwB
        · exact (hno ⟨u, w, hzf⟩).elim
      obtain ⟨u, w, hzf⟩ := hex
      rw [zeroForces_iff] at hzf
      obtain ⟨huB, hwB, hadj, huniq⟩ := hzf
      have hsub : insert u (G.neighborSet u \ {w}) ⊆ B := by
        intro x hx
        rcases hx with rfl | ⟨hxN, hxw⟩
        · exact huB
        · by_contra hxB
          exact hxw (huniq x hxN hxB)
      have hunot : u ∉ G.neighborSet u \ {w} := fun h ↦ G.loopless.irrefl u h.1
      have hcard_ins : (insert u (G.neighborSet u \ {w})).ncard = G.degree u := by
        rw [Set.ncard_insert_of_notMem hunot (Set.toFinite _)]
        have hwN : w ∈ G.neighborSet u := hadj
        have h1 := Set.ncard_sdiff_singleton_add_one hwN (Set.toFinite _)
        rw [G.ncard_neighborSet] at h1
        omega
      exact (G.minDegree_le_degree u).trans
        (hcard_ins ▸ Set.ncard_le_ncard hsub (Set.toFinite B))

end ParamBridges

/-! ### 3. TAR Reconfiguration Graphs $\mathscr{X}^{\mathrm{TAR}}(G)$ and $k$-TAR Graphs -/

section TarGraphs

private lemma symmDiff_encard_eq_one_iff {α : Type*} {A B : Set α} :
    (symmDiff A B).encard = 1 ↔ (∃ x ∉ A, B = insert x A) ∨ (∃ x ∉ B, A = insert x B) := by
  rw [Set.encard_eq_one]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
  · have hxmem : x ∈ symmDiff A B := hx ▸ Set.mem_singleton x
    rcases (Set.mem_symmDiff.mp hxmem) with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
    · refine Or.inr ⟨x, hxB, Set.Subset.antisymm (fun z hzA ↦ ?_) fun z hz ↦ ?_⟩
      · by_cases hzx : z = x
        · exact hzx ▸ Set.mem_insert x B
        · refine Set.mem_insert_of_mem x (by_contra fun hzB ↦ hzx ?_)
          have : z ∈ symmDiff A B := Set.mem_symmDiff.mpr (Or.inl ⟨hzA, hzB⟩)
          simpa [hx] using this
      · rcases hz with rfl | hzB
        · exact hxA
        · by_contra hzA
          have : z ∈ symmDiff A B := Set.mem_symmDiff.mpr (Or.inr ⟨hzB, hzA⟩)
          have hzx : z = x := by simpa [hx] using this
          exact hxB (hzx ▸ hzB)
    · refine Or.inl ⟨x, hxA, Set.Subset.antisymm (fun z hzB ↦ ?_) fun z hz ↦ ?_⟩
      · by_cases hzx : z = x
        · exact hzx ▸ Set.mem_insert x A
        · refine Set.mem_insert_of_mem x (by_contra fun hzA ↦ hzx ?_)
          have : z ∈ symmDiff A B := Set.mem_symmDiff.mpr (Or.inr ⟨hzB, hzA⟩)
          simpa [hx] using this
      · rcases hz with rfl | hzA
        · exact hxB
        · by_contra hzB
          have : z ∈ symmDiff A B := Set.mem_symmDiff.mpr (Or.inl ⟨hzA, hzB⟩)
          have hzx : z = x := by simpa [hx] using this
          exact hxA (hzx ▸ hzA)
  · rintro (⟨x, hxA, rfl⟩ | ⟨x, hxB, rfl⟩)
    · refine ⟨x, Set.ext fun z ↦ ?_⟩
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hzA, hzins⟩ | ⟨rfl | hzA, hzA'⟩)
        · exact (hzins (Or.inr hzA)).elim
        · rfl
        · exact (hzA' hzA).elim
      · rintro rfl
        exact Or.inr ⟨Or.inl rfl, hxA⟩
    · refine ⟨x, Set.ext fun z ↦ ?_⟩
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨rfl | hzB, hzB'⟩ | ⟨hzB, hzins⟩)
        · rfl
        · exact (hzB' hzB).elim
        · exact (hzins (Or.inr hzB)).elim
      · rintro rfl
        exact Or.inl ⟨Or.inl rfl, hxB⟩

namespace XSetParam

variable (X : XSetParam.{u}) {V W : Type u}

/-- The **$X$-TAR reconfiguration graph** $\mathscr{X}^{\mathrm{TAR}}(G)$ (`main.tex:199–200`):
vertices are $X$-sets `{S : Set V // X.IsXSet G S}`, with an edge iff `|S₁ ⊖ S₂| = 1`. -/
def xtar (G : SimpleGraph V) : SimpleGraph {S : Set V // X.IsXSet G S} where
  Adj S₁ S₂ := (symmDiff S₁.1 S₂.1).encard = 1
  symm.symm _ _ h := by rwa [symmDiff_comm]
  loopless.irrefl S h := by simp at h

lemma xtar_def (G : SimpleGraph V) :
    (X.xtar G).Adj = fun S₁ S₂ ↦ (symmDiff S₁.1 S₂.1).encard = 1 := by exact rfl

@[simp, grind =]
lemma xtar_adj {G : SimpleGraph V} {S₁ S₂ : {S : Set V // X.IsXSet G S}} :
    (X.xtar G).Adj S₁ S₂ ↔ (symmDiff S₁.1 S₂.1).encard = 1 := by exact Iff.rfl

lemma xtar_adj_iff_ncard {G : SimpleGraph V}
    {S₁ S₂ : {S : Set V // X.IsXSet G S}} :
    (X.xtar G).Adj S₁ S₂ ↔ (symmDiff S₁.1 S₂.1).ncard = 1 := by
  rw [xtar_adj, Set.encard_eq_one, Set.ncard_eq_one]

lemma xtar_adj_iff_exists_singleton {G : SimpleGraph V}
    {S₁ S₂ : {S : Set V // X.IsXSet G S}} :
    (X.xtar G).Adj S₁ S₂ ↔ ∃ x : V, symmDiff S₁.1 S₂.1 = {x} := by
  rw [xtar_adj, Set.encard_eq_one]

lemma xtar_adj_iff_insert {G : SimpleGraph V} {S₁ S₂ : {S : Set V // X.IsXSet G S}} :
    (X.xtar G).Adj S₁ S₂ ↔
      (∃ x ∉ S₁.1, S₂.1 = insert x S₁.1) ∨ (∃ x ∉ S₂.1, S₁.1 = insert x S₂.1) :=
  symmDiff_encard_eq_one_iff

/-- The **$k$-token $X$-TAR reconfiguration graph** $\mathscr{X}_k^{\mathrm{TAR}}(G)$
(`main.tex:200`): subgraph of `X.xtar G` induced by $X$-sets of cardinality at most `k`. -/
def xtarLe (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {S : Set V // X.IsXSet G S ∧ S.ncard ≤ k} where
  Adj S₁ S₂ := (symmDiff S₁.1 S₂.1).encard = 1
  symm.symm _ _ h := by rwa [symmDiff_comm]
  loopless.irrefl S h := by simp at h

lemma xtarLe_def (G : SimpleGraph V) (k : ℕ) :
    (X.xtarLe G k).Adj = fun S₁ S₂ ↦ (symmDiff S₁.1 S₂.1).encard = 1 := by exact rfl

@[simp, grind =]
lemma xtarLe_adj {G : SimpleGraph V} {k : ℕ}
    {S₁ S₂ : {S : Set V // X.IsXSet G S ∧ S.ncard ≤ k}} :
    (X.xtarLe G k).Adj S₁ S₂ ↔ (symmDiff S₁.1 S₂.1).encard = 1 := by exact Iff.rfl

lemma xtarLe_adj_iff_insert {G : SimpleGraph V} {k : ℕ}
    {S₁ S₂ : {S : Set V // X.IsXSet G S ∧ S.ncard ≤ k}} :
    (X.xtarLe G k).Adj S₁ S₂ ↔
      (∃ x ∉ S₁.1, S₂.1 = insert x S₁.1) ∨ (∃ x ∉ S₂.1, S₁.1 = insert x S₂.1) :=
  symmDiff_encard_eq_one_iff

/-- Canonical induced-subgraph embedding `X.xtarLe G k ↪g X.xtar G`. -/
def xtarLeEmbedding (G : SimpleGraph V) (k : ℕ) : X.xtarLe G k ↪g X.xtar G where
  toFun S := ⟨S.1, S.2.1⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
  map_rel_iff' := by exact Iff.rfl

/-- Inclusion induced-subgraph embedding `X.xtarLe G k ↪g X.xtarLe G k'` for `k ≤ k'`. -/
def xtarLeMonoEmbedding (G : SimpleGraph V) {k k' : ℕ} (hk : k ≤ k') :
    X.xtarLe G k ↪g X.xtarLe G k' where
  toFun S := ⟨S.1, S.2.1, S.2.2.trans hk⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
  map_rel_iff' := by exact Iff.rfl

@[simp]
lemma xtarLeEmbedding_val (G : SimpleGraph V) (k : ℕ)
    (S : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k}) :
    (X.xtarLeEmbedding G k S).1 = S.1 := by exact rfl

@[simp]
lemma xtarLeMonoEmbedding_val (G : SimpleGraph V) {k k' : ℕ} (hk : k ≤ k')
    (S : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k}) :
    (X.xtarLeMonoEmbedding G hk S).1 = S.1 := by exact rfl

/-- For `Nat.card V ≤ k` on a finite graph, `X.xtarLe G k` is canonically isomorphic to
`X.xtar G`. -/
def xtarLeIsoXtarOfNatCardLe [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : Nat.card V ≤ k) :
    X.xtarLe G k ≃g X.xtar G where
  toFun S := ⟨S.1, S.2.1⟩
  invFun S := ⟨S.1, S.2, (Set.ncard_le_ncard (Set.subset_univ S.1) (Set.toFinite _)
    |>.trans (by simp [Set.ncard_univ])).trans hk⟩
  left_inv S := by ext; rfl
  right_inv S := by ext; rfl
  map_rel_iff' := by exact Iff.rfl

/-- Graph isomorphism `G ≃g H` induces `X.xtar G ≃g X.xtar H`. -/
def xtarCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    X.xtar G ≃g X.xtar H where
  toFun S := ⟨e '' S.1, (X.isXSet_image_iff e S.1).mpr S.2⟩
  invFun T := ⟨e.symm '' T.1, (X.isXSet_image_iff e.symm T.1).mpr T.2⟩
  left_inv S := Subtype.ext (by ext x; simp)
  right_inv T := Subtype.ext (by ext y; simp)
  map_rel_iff' {S₁ S₂} := by
    change (X.xtar H).Adj ⟨e '' S₁.1, _⟩ ⟨e '' S₂.1, _⟩ ↔ (X.xtar G).Adj S₁ S₂
    rw [xtar_adj_iff_exists_singleton, xtar_adj_iff_exists_singleton]
    have hsd : symmDiff (e '' S₁.1) (e '' S₂.1) = e '' symmDiff S₁.1 S₂.1 := by
      ext y; obtain ⟨x, rfl⟩ := e.surjective y
      simp [Set.mem_symmDiff, e.injective.mem_set_image]
    rw [hsd]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨e x, by rw [hx, Set.image_singleton]⟩⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    refine ⟨x, ?_⟩
    apply Set.image_injective.mpr e.injective
    rwa [Set.image_singleton]

/-- Graph isomorphism `G ≃g H` induces `X.xtarLe G k ≃g X.xtarLe H k`. -/
def xtarLeCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    X.xtarLe G k ≃g X.xtarLe H k where
  toFun S := ⟨e '' S.1, (X.isXSet_image_iff e S.1).mpr S.2.1,
    (Set.ncard_image_of_injective S.1 e.injective).le.trans S.2.2⟩
  invFun T := ⟨e.symm '' T.1, (X.isXSet_image_iff e.symm T.1).mpr T.2.1,
    (Set.ncard_image_of_injective T.1 e.symm.injective).le.trans T.2.2⟩
  left_inv S := Subtype.ext (by ext x; simp)
  right_inv T := Subtype.ext (by ext y; simp)
  map_rel_iff' {S₁ S₂} := (X.xtarCongr e).map_adj_iff (v := ⟨S₁.1, S₁.2.1⟩) (w := ⟨S₂.1, S₂.2.1⟩)

/-- If `S ⊆ T` and `T \ S` is finite, `S` reaches `T` in `X.xtarLe G k` whenever `T.ncard ≤ k`. -/
theorem reachable_xtarLe_of_subset [Finite V] {G : SimpleGraph V} {k : ℕ}
    {S T : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ k}} (hST : S.1 ⊆ T.1) :
    (X.xtarLe G k).Reachable S T := by
  have hgen : ∀ (m : ℕ) (A : {U : Set V // X.IsXSet G U ∧ U.ncard ≤ k}),
      A.1 ⊆ T.1 → (T.1 \ A.1).ncard = m → (X.xtarLe G k).Reachable A T := by
    intro m
    induction m with
    | zero =>
      intro A hAT hm
      have hdiff : T.1 \ A.1 = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hm
      have heq : A = T := Subtype.ext (Set.Subset.antisymm hAT (Set.sdiff_eq_empty.mp hdiff))
      exact heq ▸ Reachable.refl A
    | succ m ih =>
      intro A hAT hm
      have hne : (T.1 \ A.1).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨x, hxT, hxA⟩ := hne
      have hins_sub : insert x A.1 ⊆ T.1 := Set.insert_subset hxT hAT
      let A' : {U : Set V // X.IsXSet G U ∧ U.ncard ≤ k} :=
        ⟨insert x A.1, X.mono A.2.1 (Set.subset_insert x A.1),
          (Set.ncard_le_ncard hins_sub (Set.toFinite T.1)).trans T.2.2⟩
      have hadj : (X.xtarLe G k).Adj A A' :=
        (X.xtarLe_adj_iff_insert).mpr (Or.inl ⟨x, hxA, rfl⟩)
      have hdiff' : T.1 \ A'.1 = (T.1 \ A.1) \ {x} := by
        ext z
        simp only [A', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun ⟨hzT, hzx, hzA⟩ ↦ ⟨⟨hzT, hzA⟩, hzx⟩,
          fun ⟨⟨hzT, hzA⟩, hzx⟩ ↦ ⟨hzT, hzx, hzA⟩⟩
      have hm' : (T.1 \ A'.1).ncard = m := by
        rw [hdiff']
        have hmem : x ∈ T.1 \ A.1 := ⟨hxT, hxA⟩
        have h1 := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
        omega
      exact hadj.reachable.trans (ih A' hins_sub hm')
  exact hgen (T.1 \ S.1).ncard S hST rfl

/-- If `S ⊆ T`, `S` reaches `T` in `X.xtar G` on any finite graph. -/
theorem reachable_xtar_of_subset [Finite V] {G : SimpleGraph V}
    {S T : {A : Set V // X.IsXSet G A}} (hST : S.1 ⊆ T.1) :
    (X.xtar G).Reachable S T := by
  let S' : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ Nat.card V} :=
    ⟨S.1, S.2, by
      simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ S.1) (Set.toFinite _)⟩
  let T' : {A : Set V // X.IsXSet G A ∧ A.ncard ≤ Nat.card V} :=
    ⟨T.1, T.2, by
      simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ T.1) (Set.toFinite _)⟩
  exact (X.reachable_xtarLe_of_subset (S := S') (T := T') hST).map
    (X.xtarLeEmbedding G (Nat.card V)).toHom

/-- `X.xtar G` is connected for every finite graph `G` (`main.tex:204`). -/
theorem connected_xtar [Finite V] (G : SimpleGraph V) : (X.xtar G).Connected := by
  let U : {A : Set V // X.IsXSet G A} := ⟨Set.univ, X.isXSet_univ G⟩
  have : Nonempty {A : Set V // X.IsXSet G A} := ⟨U⟩
  exact ⟨fun S T ↦ (X.reachable_xtar_of_subset (S := S) (T := U) (Set.subset_univ S.1)).trans
    (X.reachable_xtar_of_subset (S := T) (T := U) (Set.subset_univ T.1)).symm⟩

/-- `X.xtarLe G k` is connected whenever `Nat.card V ≤ k`. -/
theorem connected_xtarLe_of_natCard_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : Nat.card V ≤ k) : (X.xtarLe G k).Connected :=
  (X.xtarLeIsoXtarOfNatCardLe G hk).connected_iff.mpr (X.connected_xtar G)

/-- The **lower $X$-TAR connectivity threshold** $\underline{x_0}(G)$ (`main.tex:205`):
least `k` such that `X.xtarLe G k` is connected. -/
noncomputable def lowerXConnNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | (X.xtarLe G k).Connected}

lemma lowerXConnNumber_def (G : SimpleGraph V) :
    X.lowerXConnNumber G = sInf {k : ℕ | (X.xtarLe G k).Connected} := by exact rfl

/-- The **$X$-TAR connectivity threshold** $x_0(G)$ (`main.tex:206`):
least `k ≤ Nat.card V` such that `X.xtarLe G i` is connected for every `k ≤ i ≤ Nat.card V`. -/
noncomputable def xConnNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | k ≤ Nat.card V ∧ ∀ i : ℕ, k ≤ i → i ≤ Nat.card V → (X.xtarLe G i).Connected}

lemma xConnNumber_def (G : SimpleGraph V) :
    X.xConnNumber G = sInf {k : ℕ | k ≤ Nat.card V ∧
      ∀ i : ℕ, k ≤ i → i ≤ Nat.card V → (X.xtarLe G i).Connected} := by exact rfl

theorem connected_xtarLe_lowerXConnNumber [Finite V] (G : SimpleGraph V) :
    (X.xtarLe G (X.lowerXConnNumber G)).Connected :=
  Nat.sInf_mem (s := {k : ℕ | (X.xtarLe G k).Connected})
    ⟨Nat.card V, X.connected_xtarLe_of_natCard_le le_rfl⟩

theorem lowerXConnNumber_le_of_connected {G : SimpleGraph V} {k : ℕ}
    (hk : (X.xtarLe G k).Connected) : X.lowerXConnNumber G ≤ k :=
  Nat.sInf_le hk

theorem xConnNumber_mem [Finite V] (G : SimpleGraph V) :
    X.xConnNumber G ≤ Nat.card V ∧
      ∀ i : ℕ, X.xConnNumber G ≤ i → i ≤ Nat.card V → (X.xtarLe G i).Connected :=
  Nat.sInf_mem (s := {k : ℕ | k ≤ Nat.card V ∧
      ∀ i : ℕ, k ≤ i → i ≤ Nat.card V → (X.xtarLe G i).Connected})
    ⟨Nat.card V, le_rfl, fun i hi₁ hi₂ ↦ by
      have : i = Nat.card V := le_antisymm hi₂ hi₁
      exact this ▸ X.connected_xtarLe_of_natCard_le le_rfl⟩

theorem xConnNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    X.xConnNumber G ≤ Nat.card V :=
  (X.xConnNumber_mem G).1

theorem connected_xtarLe_of_xConnNumber_le [Finite V] {G : SimpleGraph V} {i : ℕ}
    (hi : X.xConnNumber G ≤ i) : (X.xtarLe G i).Connected := by
  by_cases hle : i ≤ Nat.card V
  · exact (X.xConnNumber_mem G).2 i hi hle
  · exact X.connected_xtarLe_of_natCard_le (Nat.le_of_lt (Nat.lt_of_not_ge hle))

theorem xConnNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : k ≤ Nat.card V) :
    X.xConnNumber G ≤ k ↔ ∀ i : ℕ, k ≤ i → i ≤ Nat.card V → (X.xtarLe G i).Connected := by
  refine ⟨fun h i hki hi ↦ X.connected_xtarLe_of_xConnNumber_le (h.trans hki),
    fun h ↦ Nat.sInf_le ⟨hk, h⟩⟩

theorem lowerXConnNumber_le_xConnNumber [Finite V] (G : SimpleGraph V) :
    X.lowerXConnNumber G ≤ X.xConnNumber G :=
  X.lowerXConnNumber_le_of_connected (X.connected_xtarLe_of_xConnNumber_le le_rfl)

theorem xNumber_le_lowerXConnNumber [Finite V] (G : SimpleGraph V) :
    X.xNumber G ≤ X.lowerXConnNumber G := by
  by_contra hlt
  have hconn := X.connected_xtarLe_lowerXConnNumber G
  obtain ⟨⟨S, hS, hcard⟩⟩ := hconn.nonempty
  exact hlt ((X.xNumber_le_of_isXSet hS).trans hcard)

lemma lowerXConnNumber_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : X.lowerXConnNumber G = X.lowerXConnNumber H := by
  rw [lowerXConnNumber_def, lowerXConnNumber_def]
  congr 1; ext k
  exact (X.xtarLeCongr e k).connected_iff

lemma xConnNumber_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : X.xConnNumber G = X.xConnNumber H := by
  have hcard : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  rw [xConnNumber_def, xConnNumber_def, hcard]
  congr 1; ext k
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ (X.xtarLeCongr e i).connected_iff

/-- Disjoint isolate addition (`main.tex:209`): adding an edgeless graph `⊥ : SimpleGraph W` shifts
`X` by `+ Nat.card W` while preserving `xtar` and shifting `xtarLe` indices by `+ Nat.card W`. -/
theorem xNumber_sum_bot [Finite V] [Finite W] (G : SimpleGraph V) :
    X.xNumber (G ⊕g (⊥ : SimpleGraph W)) = X.xNumber G + Nat.card W := by
  rw [X.xNumber_sum]
  have hbot : X.xNumber (⊥ : SimpleGraph W) = Nat.card W := by
    apply le_antisymm (X.xNumber_le_natCard (⊥ : SimpleGraph W))
    rw [X.le_xNumber_iff]
    intro S hS
    rw [(X.isXSet_bot_iff S).mp hS, Set.ncard_univ]
  rw [hbot]

/-- Isomorphism `X.xtar (G ⊕g ⊥) ≃g X.xtar G` (`main.tex:209`). -/
def xtarSumBotIso (G : SimpleGraph V) :
    X.xtar (G ⊕g (⊥ : SimpleGraph W)) ≃g X.xtar G where
  toFun S := ⟨Sum.inl ⁻¹' S.1, ((X.isXSet_sum_iff G (⊥ : SimpleGraph W) S.1).mp S.2).1⟩
  invFun T := ⟨Sum.inl '' T.1 ∪ Set.range Sum.inr, by
    rw [X.isXSet_sum_iff]
    have h₁ : Sum.inl ⁻¹' (Sum.inl '' T.1 ∪ Set.range Sum.inr : Set (V ⊕ W)) = T.1 := by
      ext v; simp
    have h₂ : Sum.inr ⁻¹' (Sum.inl '' T.1 ∪ Set.range Sum.inr : Set (V ⊕ W)) = Set.univ := by
      ext i; simp
    exact ⟨by rw [h₁]; exact T.2, by rw [h₂]; exact X.isXSet_univ _⟩⟩
  left_inv S := by
    ext (v | i)
    · simp
    · have hbot := (X.isXSet_bot_iff _).mp
        ((X.isXSet_sum_iff G (⊥ : SimpleGraph W) S.1).mp S.2).2
      have hi : Sum.inr i ∈ S.1 := by simpa using Set.eq_univ_iff_forall.mp hbot i
      simp [hi]
  right_inv T := by ext v; simp
  map_rel_iff' {S₁ S₂} := by
    change (X.xtar G).Adj ⟨Sum.inl ⁻¹' S₁.1, _⟩ ⟨Sum.inl ⁻¹' S₂.1, _⟩ ↔ _
    have hr₁ : Sum.inr ⁻¹' S₁.1 = Set.univ :=
      (X.isXSet_bot_iff _).mp ((X.isXSet_sum_iff G (⊥ : SimpleGraph W) S₁.1).mp S₁.2).2
    have hr₂ : Sum.inr ⁻¹' S₂.1 = Set.univ :=
      (X.isXSet_bot_iff _).mp ((X.isXSet_sum_iff G (⊥ : SimpleGraph W) S₂.1).mp S₂.2).2
    have hsd : symmDiff S₁.1 S₂.1 = Sum.inl '' symmDiff (Sum.inl ⁻¹' S₁.1) (Sum.inl ⁻¹' S₂.1) := by
      ext (v | i)
      · simp [Set.mem_symmDiff]
      · have hi₁ : Sum.inr i ∈ S₁.1 := by simpa using Set.eq_univ_iff_forall.mp hr₁ i
        have hi₂ : Sum.inr i ∈ S₂.1 := by simpa using Set.eq_univ_iff_forall.mp hr₂ i
        simp [Set.mem_symmDiff, hi₁, hi₂]
    rw [xtar_adj, xtar_adj, hsd, Sum.inl_injective.injOn.encard_image]

/-- Isomorphism `X.xtarLe (G ⊕g ⊥) (k + Nat.card W) ≃g X.xtarLe G k` (`main.tex:209`). -/
def xtarLeSumBotIso [Finite V] [Finite W] (G : SimpleGraph V) (k : ℕ) :
    X.xtarLe (G ⊕g (⊥ : SimpleGraph W)) (k + Nat.card W) ≃g X.xtarLe G k where
  toFun S := ⟨Sum.inl ⁻¹' S.1, ((X.isXSet_sum_iff G (⊥ : SimpleGraph W) S.1).mp S.2.1).1, by
    have hrS : Sum.inr ⁻¹' S.1 = Set.univ :=
      (X.isXSet_bot_iff _).mp ((X.isXSet_sum_iff G (⊥ : SimpleGraph W) S.1).mp S.2.1).2
    have hdecomp : S.1 = Sum.inl '' (Sum.inl ⁻¹' S.1) ∪ Set.range Sum.inr := by
      ext (v | i)
      · simp
      · have hi : Sum.inr i ∈ S.1 := by simpa using Set.eq_univ_iff_forall.mp hrS i
        simp [hi]
    have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S.1)) (Set.range (Sum.inr : W → V ⊕ W)) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
    have hcard : S.1.ncard = (Sum.inl ⁻¹' S.1).ncard + Nat.card W := by
      conv_lhs => rw [hdecomp]
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
        Set.ncard_univ]
    have hle := S.2.2
    omega⟩
  invFun T := ⟨Sum.inl '' T.1 ∪ Set.range Sum.inr, by
    rw [X.isXSet_sum_iff]
    have h₁ : Sum.inl ⁻¹' (Sum.inl '' T.1 ∪ Set.range Sum.inr : Set (V ⊕ W)) = T.1 := by
      ext v; simp
    have h₂ : Sum.inr ⁻¹' (Sum.inl '' T.1 ∪ Set.range Sum.inr : Set (V ⊕ W)) = Set.univ := by
      ext i; simp
    exact ⟨by rw [h₁]; exact T.2.1, by rw [h₂]; exact X.isXSet_univ _⟩, by
    have hdisj : Disjoint (Sum.inl '' T.1) (Set.range (Sum.inr : W → V ⊕ W)) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_univ]
    exact Nat.add_le_add_right T.2.2 (Nat.card W)⟩
  left_inv S := by
    ext (v | i)
    · simp
    · have hbot := (X.isXSet_bot_iff _).mp
        ((X.isXSet_sum_iff G (⊥ : SimpleGraph W) S.1).mp S.2.1).2
      have hi : Sum.inr i ∈ S.1 := by simpa using Set.eq_univ_iff_forall.mp hbot i
      simp [hi]
  right_inv T := by ext v; simp
  map_rel_iff' {S₁ S₂} :=
    (X.xtarSumBotIso (W := W) G).map_adj_iff (v := ⟨S₁.1, S₁.2.1⟩) (w := ⟨S₂.1, S₂.2.1⟩)

end XSetParam

/-! ### 4. Named TAR Specializations ($Z$, $\gamma$, $\gamma_P$, $Z_+$) -/

section Specializations

variable {V : Type u}

/-- The **zero forcing TAR reconfiguration graph** $\mathscr{Z}^{\mathrm{TAR}}(G)$
(`Definition 1.2`). -/
@[expose] def ztar (G : SimpleGraph V) : SimpleGraph {S : Set V // G.IsZeroForcingSet S} :=
  zeroForcingParam.xtar G

lemma ztar_def (G : SimpleGraph V) : ztar G = zeroForcingParam.xtar G := by exact rfl

@[simp, grind =]
lemma ztar_adj {G : SimpleGraph V} {S₁ S₂ : {S : Set V // G.IsZeroForcingSet S}} :
    (ztar G).Adj S₁ S₂ ↔ (symmDiff S₁.1 S₂.1).encard = 1 := by exact Iff.rfl

/-- The **zero forcing $k$-TAR reconfiguration graph** $\mathscr{Z}_k^{\mathrm{TAR}}(G)$
(`Definition 1.2`). -/
@[expose] def ztarLe (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {S : Set V // G.IsZeroForcingSet S ∧ S.ncard ≤ k} :=
  zeroForcingParam.xtarLe G k

lemma ztarLe_def (G : SimpleGraph V) (k : ℕ) : ztarLe G k = zeroForcingParam.xtarLe G k := by
  exact rfl

@[simp, grind =]
lemma ztarLe_adj {G : SimpleGraph V} {k : ℕ}
    {S₁ S₂ : {S : Set V // G.IsZeroForcingSet S ∧ S.ncard ≤ k}} :
    (ztarLe G k).Adj S₁ S₂ ↔ (symmDiff S₁.1 S₂.1).encard = 1 := by exact Iff.rfl

/-- The **lower zero forcing TAR connectivity threshold** $\underline{z_0}(G)$
(`Definition 1.3`). -/
@[expose] noncomputable def lowerZConnNumber (G : SimpleGraph V) : ℕ :=
  zeroForcingParam.lowerXConnNumber G

lemma lowerZConnNumber_def (G : SimpleGraph V) :
    lowerZConnNumber G = zeroForcingParam.lowerXConnNumber G := by exact rfl

/-- The **zero forcing TAR connectivity threshold** $z_0(G)$
(`Definition 1.3`). -/
@[expose] noncomputable def zConnNumber (G : SimpleGraph V) : ℕ :=
  zeroForcingParam.xConnNumber G

lemma zConnNumber_def (G : SimpleGraph V) :
    zConnNumber G = zeroForcingParam.xConnNumber G := by exact rfl

/-- The **domination TAR reconfiguration graph** $\mathscr{D}^{\mathrm{TAR}}(G)$. -/
@[expose] def dtar (G : SimpleGraph V) : SimpleGraph {S : Set V // G.IsDominatingSet S} :=
  dominationParam.xtar G

lemma dtar_def (G : SimpleGraph V) : dtar G = dominationParam.xtar G := by exact rfl

/-- The **domination $k$-TAR reconfiguration graph** $\mathscr{D}_k^{\mathrm{TAR}}(G)$. -/
@[expose] def dtarLe (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {S : Set V // G.IsDominatingSet S ∧ S.ncard ≤ k} :=
  dominationParam.xtarLe G k

lemma dtarLe_def (G : SimpleGraph V) (k : ℕ) : dtarLe G k = dominationParam.xtarLe G k := by
  exact rfl

/-- The **power domination TAR reconfiguration graph** $\mathscr{PD}^{\mathrm{TAR}}(G)$. -/
@[expose] def pdtar (G : SimpleGraph V) : SimpleGraph {S : Set V // G.IsPowerDominatingSet S} :=
  powerDominationParam.xtar G

lemma pdtar_def (G : SimpleGraph V) : pdtar G = powerDominationParam.xtar G := by exact rfl

/-- The **power domination $k$-TAR reconfiguration graph** $\mathscr{PD}_k^{\mathrm{TAR}}(G)$. -/
@[expose] def pdtarLe (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {S : Set V // G.IsPowerDominatingSet S ∧ S.ncard ≤ k} :=
  powerDominationParam.xtarLe G k

lemma pdtarLe_def (G : SimpleGraph V) (k : ℕ) : pdtarLe G k = powerDominationParam.xtarLe G k := by
  exact rfl

/-- The **PSD zero forcing TAR reconfiguration graph** $\mathscr{Z}_+^{\mathrm{TAR}}(G)$. -/
@[expose] def psdztar (G : SimpleGraph V) : SimpleGraph {S : Set V // G.IsPsdZeroForcingSet S} :=
  psdZeroForcingParam.xtar G

lemma psdztar_def (G : SimpleGraph V) : psdztar G = psdZeroForcingParam.xtar G := by exact rfl

/-- The **PSD zero forcing $k$-TAR reconfiguration graph** $\mathscr{Z}_{+,k}^{\mathrm{TAR}}(G)$. -/
@[expose] def psdztarLe (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {S : Set V // G.IsPsdZeroForcingSet S ∧ S.ncard ≤ k} :=
  psdZeroForcingParam.xtarLe G k

lemma psdztarLe_def (G : SimpleGraph V) (k : ℕ) :
    psdztarLe G k = psdZeroForcingParam.xtarLe G k := by exact rfl

end Specializations

end TarGraphs


end Papers.arxiv_2205_09668
