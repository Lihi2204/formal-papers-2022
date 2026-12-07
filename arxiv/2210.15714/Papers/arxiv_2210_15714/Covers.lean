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

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2210_15714.Cochains
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group

/-!
# Covers, Near Covers, and Coboundary Cover Decomposition

Formalizes Section 2.4 (`subsec:covers-of-simplicial-complexes`, including Surowski's
Proposition 3.2) and Section 4 (`sec:on-the-covers-of-complexes-that-represent-co-boundaries`)
of Gotlib and Kaufman, *List Agreement Expansion from Coboundary Expansion* (`arXiv:2210.15714`).

## Main definitions

* `IsCoverSpace`: genuine `l`-fold covering space of a simplicial complex (Section 2.4).
* `IsVertexPath`, `IsPathLift`: vertex-edge paths and lifts to a covering complex (Section 2.4).
* `IsNearCover`: `l`-near cover of a simplicial complex (Section 2.4).
* `cochainCover`: simplicial complex `Y_α` induced by a `1`-cochain `α ∈ C¹(K; G)` and a left
  `G`-action on `S` (Section 2.4).
* `cochainCoverSheet`: the `s`-th isomorphic sheet of `Y_{d₀ ψ}` (Section 4).

## Main results

* `isCoverSpace_cochainCover_iff_isOneCocycle`: Surowski's characterization (`Y_α` is a genuine
  `|S|`-cover of `K` iff `α` is a `1`-cocycle, proved unconditionally under standard Lean axioms).
* `lift_cycle_is_cycle_of_isOneCoboundary`: every lift of a vertex-edge cycle to `Y_φ` is a cycle
  when `φ` is a `1`-coboundary (Section 4, Lemma).
* `cover_decomposition_of_isOneCoboundary`: `Y_φ` decomposes into `|S|` pairwise disjoint copies
  of `K` when `φ` is a `1`-coboundary (`cover-decomposition`, Section 4).
-/

public section

open Finset

namespace Papers.arxiv_2210_15714

variable {V W : Type*} {d : ℕ}

/-! ### Covering Spaces, Lifts, and Near Covers (Section 2.4) -/

/-- A simplicial map `f : Y → K` is an `l`-fold genuine cover space of `K` (Definition in
Section 2.4, `main.tex:791-802`) if it is surjective on faces, preserves face cardinalities,
restricts to an isomorphism on upper sets (stars) of every face `τ ∈ Y`, and every face of `K`
has exactly `l` preimages in `Y`. -/
structure IsCoverSpace [DecidableEq V]
    (Y : PreAbstractSimplicialComplex W) (K : PreAbstractSimplicialComplex V)
    (f : PreAbstractSimplicialComplex.SimplicialMap Y K) (l : ℕ) : Prop where
  /-- Every face of `K` is the image of some face of `Y`. -/
  surj_faces : ∀ σ ∈ K, ∃ τ ∈ Y, τ.image f = σ
  /-- `f` preserves cardinality of every face of `Y`. -/
  card_image_eq : ∀ τ ∈ Y, (τ.image f).card = τ.card
  /-- Local star bijection (uniqueness + existence): for every `τ ∈ Y` and every `σ ∈ K`
  containing `τ.image f`, there is a unique face `η ∈ Y` with `τ ⊆ η` and `η.image f = σ`. -/
  existsUnique_lift : ∀ τ ∈ Y, ∀ σ ∈ K, τ.image f ⊆ σ →
    ∃! η : Finset W, η ∈ Y ∧ τ ⊆ η ∧ η.image f = σ
  /-- Every face of `K` is covered by exactly `l` faces of `Y`. -/
  fiber_card : ∀ σ ∈ K, Set.ncard {τ : Finset W | τ ∈ Y ∧ τ.image f = σ} = l

/-- A list of vertices forms a walk (path) in `K` if every consecutive pair spans an edge of `K`. -/
def IsVertexWalk [DecidableEq V] (K : PreAbstractSimplicialComplex V) : List V → Prop
  | [] => True
  | [v] => ({v} : Finset V) ∈ K
  | u :: v :: rest => ({u, v} : Finset V) ∈ K ∧ u ≠ v ∧ IsVertexWalk K (v :: rest)

/-- A lift of a vertex walk `γ` in `K` along `f : Y → K` is a vertex walk `γ'` in `Y` projecting
vertex-wise onto `γ` (Definition in Section 2.4, `main.tex:803-807`). -/
def IsPathLift [DecidableEq V] [DecidableEq W]
    {Y : PreAbstractSimplicialComplex W} {K : PreAbstractSimplicialComplex V}
    (f : PreAbstractSimplicialComplex.SimplicialMap Y K) (γ : List V) (γ' : List W) : Prop :=
  IsVertexWalk Y γ' ∧ γ'.map f = γ

/-- A simplicial complex `Y` on `V × Fin l` is an `l`-near cover of `K` (Definition in
Section 2.4, `main.tex:809-818`) if every vertex of `K` is covered by `{v} × Fin l` and every
edge `{u, v}` of `K` is covered by a perfect matching induced by some `π ∈ S_l`. -/
structure IsNearCover [DecidableEq V] (K : PureComplex V d) (l : ℕ)
    (Y : PreAbstractSimplicialComplex (V × Fin l)) : Prop where
  /-- Every vertex fiber is identified with `Fin l`. -/
  vertex_fiber : ∀ (v : V) (i : Fin l), ({(v, i)} : Finset (V × Fin l)) ∈ Y ↔
    ({v} : Finset V) ∈ K.toComplex
  /-- Every edge of `K` is covered by a permutation matching `π ∈ S_l`. -/
  edge_matching : ∀ u v : V, K.toTwoComplex.Adj u v →
    ∃ π : Equiv.Perm (Fin l), ∀ i j : Fin l,
      ({(u, i), (v, j)} : Finset (V × Fin l)) ∈ Y ↔ i = π j

/-! ### The Complex `Y_α` Induced by a `1`-Cochain (Section 2.4) -/

section CochainCover

variable {G : Type*} [Group G]

/-- The simplicial complex `Y_α` associated to a `1`-cochain `α ∈ C¹(K; G)` acting on a set `S`
(Definition in Section 2.4, `main.tex:829-835`): faces are nonempty subsets
`{[v₀, s₀], ..., [v_i, s_i]}` whose base projection `{v₀, ..., v_i}` lies in `K`, with at most one
element per base vertex, satisfying `s_a = α(v_a, v_b) • s_b` on all distinct pairs. -/
def cochainCover [DecidableEq V] (K : PureComplex V d) (S : Type*)
    [MulAction G S] (α : TauCeti.Cochain K.toTwoComplex G) :
    PreAbstractSimplicialComplex (V × S) where
  faces := {τ : Finset (V × S) |
    τ.Nonempty ∧
    τ.image Prod.fst ∈ K.toComplex ∧
    (∀ p ∈ τ, ∀ q ∈ τ, p.1 = q.1 → p.2 = q.2) ∧
    (∀ p ∈ τ, ∀ q ∈ τ, p.1 ≠ q.1 → p.2 = α p.1 q.1 • q.2)}
  isRelLowerSet_faces := by
    rintro τ ⟨hne, hbase, hfunc, hcoh⟩
    refine ⟨hne, fun {τ'} hsub hne' => ⟨hne', ?_, ?_, ?_⟩⟩
    · exact (K.toComplex.isRelLowerSet_faces hbase).2
        (Finset.image_subset_image hsub) (hne'.image Prod.fst)
    · exact fun p hp q hq => hfunc p (hsub hp) q (hsub hq)
    · exact fun p hp q hq => hcoh p (hsub hp) q (hsub hq)

/-- Membership criterion for `cochainCover`. -/
theorem mem_cochainCover [DecidableEq V] {S : Type*} [MulAction G S]
    (K : PureComplex V d) (α : TauCeti.Cochain K.toTwoComplex G) {τ : Finset (V × S)} :
    τ ∈ cochainCover K S α ↔
      τ.Nonempty ∧
      τ.image Prod.fst ∈ K.toComplex ∧
      (∀ p ∈ τ, ∀ q ∈ τ, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ τ, ∀ q ∈ τ, p.1 ≠ q.1 → p.2 = α p.1 q.1 • q.2) :=
  by rfl

/-- The canonical projection `Y_α → K` sending `[v, s]` to `v`. -/
def cochainCoverProj [DecidableEq V] (K : PureComplex V d) (S : Type*)
    [MulAction G S] (α : TauCeti.Cochain K.toTwoComplex G) :
    PreAbstractSimplicialComplex.SimplicialMap (cochainCover K S α) K.toComplex where
  toFun := Prod.fst
  map_face' _ hτ := hτ.2.1

@[simp]
theorem cochainCoverProj_apply [DecidableEq V] {S : Type*} [MulAction G S]
    (K : PureComplex V d) (α : TauCeti.Cochain K.toTwoComplex G) (p : V × S) :
    cochainCoverProj K S α p = p.1 := by rfl

/-- For any `1`-cochain `α` with `S = Fin l`, `Y_α` is always an `l`-near cover of `K`. -/
theorem isNearCover_cochainCover [DecidableEq V] (K : PureComplex V d) {l : ℕ}
    (α : TauCeti.Cochain K.toTwoComplex (Equiv.Perm (Fin l))) :
    IsNearCover K l (cochainCover K (Fin l) α) where
  vertex_fiber v i := by
    simp only [mem_cochainCover, Finset.singleton_nonempty, true_and, Finset.image_singleton,
      Finset.mem_singleton, forall_eq, imp_self, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
      and_true]
  edge_matching u v huv := by
    refine ⟨α u v, fun i j => ?_⟩
    simp only [mem_cochainCover, Finset.insert_nonempty, true_and, Finset.image_insert,
      Finset.image_singleton]
    have hbase : ({u, v} : Finset V) ∈ K.toComplex := by
      have he := (K.toTwoComplex.adj_iff_pair_mem_edges u v).mp huv
      rw [K.toTwoComplex_edges] at he
      exact ((K.mem_facesOfDim 1).mp he).1
    constructor
    · rintro ⟨_, _, hcoh⟩
      exact hcoh (u, i) (by simp) (v, j) (by simp) huv.ne
    · rintro rfl
      refine ⟨hbase, ?_, ?_⟩
      · intro p hp q hq hpq
        simp only [mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · rfl
        · exact absurd hpq huv.ne
        · exact absurd hpq.symm huv.ne
        · rfl
      · intro p hp q hq hpq
        simp only [mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact absurd rfl hpq
        · rfl
        · rw [α.apply_swap u v]
          simp [Equiv.Perm.smul_def]
        · exact absurd rfl hpq

/-- Lemma (Proposition 3.2 in Surowski 1984, Section 2.4 `main.tex:838-840`):
when `G` acts faithfully on a finite nonempty set `S`, `Y_α` is a genuine `|S|`-fold cover of `K`
if and only if `α` is a `1`-cocycle. -/
theorem isCoverSpace_cochainCover_iff_isOneCocycle [DecidableEq V] {S : Type*}
    [MulAction G S] [Fintype S] [Nonempty S] [FaithfulSMul G S]
    (K : PureComplex V d) (α : TauCeti.Cochain K.toTwoComplex G) :
    IsCoverSpace (cochainCover K S α) K.toComplex (cochainCoverProj K S α) (Fintype.card S) ↔
      PureComplex.IsOneCocycle K α := by
  classical
  constructor
  · -- Forward direction: if `Y_α` is a genuine cover, every triangle has trivial holonomy.
    intro hcov
    rw [PureComplex.isOneCocycle_iff]
    intro t ht u hu v hv w hw
    by_cases huv : u = v
    · subst huv; exact α.holonomy_self_left u w
    by_cases hvw : v = w
    · subst hvw; exact α.holonomy_self_right u v
    by_cases hwu : w = u
    · subst hwu; exact α.holonomy_self_left_right w v
    have htK : t ∈ K.toComplex := ((K.mem_facesOfDim 2).mp ht).1
    have huK : ({u} : Finset V) ∈ K.toComplex :=
      PreAbstractSimplicialComplex.singleton_mem_of_mem htK hu
    apply FaithfulSMul.eq_of_smul_eq_smul (α := S)
    intro s
    have hτu : ({(u, s)} : Finset (V × S)) ∈ cochainCover K S α := by
      simp [mem_cochainCover, huK]
    have hsub : ({(u, s)} : Finset (V × S)).image (cochainCoverProj K S α) ⊆ t := by
      simpa using Finset.singleton_subset_iff.mpr hu
    obtain ⟨η, ⟨hηY, hsubη, hηproj⟩, _⟩ := hcov.existsUnique_lift {(u, s)} hτu t htK hsub
    have hv_img : v ∈ η.image Prod.fst := hηproj.symm ▸ hv
    have hw_img : w ∈ η.image Prod.fst := hηproj.symm ▸ hw
    obtain ⟨⟨v', sv⟩, hvη, rfl⟩ := Finset.mem_image.mp hv_img
    obtain ⟨⟨w', sw⟩, hwη, rfl⟩ := Finset.mem_image.mp hw_img
    have huη : (u, s) ∈ η := hsubη (mem_singleton_self _)
    have h1 : sv = α v' u • s := hηY.2.2.2 (v', sv) hvη (u, s) huη (Ne.symm huv)
    have h2 : sw = α w' v' • sv := hηY.2.2.2 (w', sw) hwη (v', sv) hvη (Ne.symm hvw)
    have h3 : s = α u w' • sw := hηY.2.2.2 (u, s) huη (w', sw) hwη (Ne.symm hwu)
    have hinv : (α u w' * α w' v' * α v' u) • s = s := by
      rw [mul_smul, mul_smul, ← h1, ← h2, ← h3]
    have hhol_inv : α.holonomy u v' w' = (α u w' * α w' v' * α v' u)⁻¹ := by
      rw [TauCeti.Cochain.holonomy_def, α.apply_swap w' u, α.apply_swap v' w', α.apply_swap u v']
      group
    rw [one_smul, hhol_inv, inv_smul_eq_iff, hinv]
  · -- Reverse direction: if `α` is a `1`-cocycle, construct lifts explicitly via `v₀ ∈ σ`.
    intro hcoc
    -- Helper: for any `σ ∈ K`, `v₀ ∈ σ`, `s₀ : S`, the lifted face over `σ` pinned at `(v₀, s₀)`.
    let liftFace : Finset V → V → S → Finset (V × S) :=
      fun σ v₀ s₀ => σ.image (fun v => (v, α v v₀ • s₀))
    have hlift_mem : ∀ {σ : Finset V} (hσ : σ ∈ K.toComplex) {v₀ : V} (hv₀ : v₀ ∈ σ) (s₀ : S),
        liftFace σ v₀ s₀ ∈ cochainCover K S α := by
      intro σ hσ v₀ hv₀ s₀
      have hne : σ.Nonempty := (K.toComplex.isRelLowerSet_faces hσ).1
      refine ⟨hne.image _, ?_, ?_, ?_⟩
      · have himg : (liftFace σ v₀ s₀).image Prod.fst = σ := by
          simp [liftFace, Finset.image_image, Function.comp_def]
        rwa [himg]
      · intro p hp q hq hpq
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
        dsimp only at hpq
        subst hpq
        rfl
      · intro p hp q hq hpq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
        dsimp only at hpq ⊢
        rw [← mul_smul]
        congr 1
        by_cases hx0 : x = v₀
        · subst hx0
          rw [α.apply_self, α.apply_swap x y, mul_inv_cancel]
        by_cases hy0 : y = v₀
        · subst hy0
          rw [α.apply_self, mul_one]
        -- Distinct triple `{x, y, v₀} ⊆ σ`, hence a triangle in `K`.
        have ht : ({x, y, v₀} : Finset V) ∈ K.facesOfDim 2 := by
          have hsub : ({x, y, v₀} : Finset V) ⊆ σ := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hcard : ({x, y, v₀} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hpq, hx0]), Finset.card_pair hy0]
          exact (K.mem_facesOfDim 2).mpr
            ⟨(K.toComplex.isRelLowerSet_faces hσ).2 hsub (by simp), hcard⟩
        have hhol := (PureComplex.isOneCocycle_iff K α).mp hcoc
          {x, y, v₀} ht x (by simp) y (by simp) v₀ (by simp)
        rw [TauCeti.Cochain.holonomy_def, α.apply_swap x v₀] at hhol
        exact (eq_of_mul_inv_eq_one hhol).symm
    have hproj_eq : ∀ τ : Finset (V × S),
        τ.image (cochainCoverProj K S α) = τ.image Prod.fst := fun _ =>
      Finset.image_congr fun _ _ => cochainCoverProj_apply K α _
    have hlift_proj : ∀ (σ : Finset V) (v₀ : V) (s₀ : S),
        (liftFace σ v₀ s₀).image (cochainCoverProj K S α) = σ := by
      intro σ v₀ s₀
      rw [hproj_eq]
      simp [liftFace, Finset.image_image, Function.comp_def]
    have hlift_eq : ∀ {η : Finset (V × S)} (_ : η ∈ cochainCover K S α)
        {v₀ : V} {s₀ : S} (_ : (v₀, s₀) ∈ η),
        η = liftFace (η.image Prod.fst) v₀ s₀ := by
      intro η hη v₀ s₀ h0
      ext ⟨v, s⟩
      simp only [liftFace, Finset.mem_image]
      constructor
      · intro hvs
        refine ⟨v, ⟨(v, s), hvs, rfl⟩, ?_⟩
        ext
        · rfl
        · by_cases hv0 : v = v₀
          · subst hv0
            have hEq : s = s₀ := hη.2.2.1 (v, s) hvs (v, s₀) h0 rfl
            rw [α.apply_self, one_smul, hEq]
          · exact (hη.2.2.2 (v, s) hvs (v₀, s₀) h0 hv0).symm
      · rintro ⟨w, hw, heq⟩
        obtain ⟨⟨w', s'⟩, hwη, rfl⟩ := hw
        have hwv : w' = v := congrArg Prod.fst heq
        have hs : α w' v₀ • s₀ = s := congrArg Prod.snd heq
        subst hwv
        have hs' : s' = α w' v₀ • s₀ := by
          by_cases hw0 : w' = v₀
          · subst hw0
            simpa using hη.2.2.1 (w', s') hwη (w', s₀) h0 rfl
          · exact hη.2.2.2 (w', s') hwη (v₀, s₀) h0 hw0
        rw [← hs, ← hs']
        exact hwη
    refine
      { surj_faces := fun σ hσ => by
          obtain ⟨v₀, hv₀⟩ := (K.toComplex.isRelLowerSet_faces hσ).1
          obtain ⟨s₀⟩ := ‹Nonempty S›
          exact ⟨liftFace σ v₀ s₀, hlift_mem hσ hv₀ s₀, hlift_proj σ v₀ s₀⟩
        card_image_eq := fun τ hτ => by
          refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
          exact Prod.ext hpq (hτ.2.2.1 p hp q hq hpq)
        existsUnique_lift := fun τ hτ σ hσ hsub => by
          obtain ⟨⟨v₀, s₀⟩, h0⟩ := hτ.1
          rw [hproj_eq] at hsub
          have hv₀ : v₀ ∈ σ := hsub (Finset.mem_image_of_mem Prod.fst h0)
          refine ⟨liftFace σ v₀ s₀, ⟨hlift_mem hσ hv₀ s₀, ?_, hlift_proj σ v₀ s₀⟩, ?_⟩
          · rw [hlift_eq hτ h0]
            exact Finset.image_subset_image hsub
          · rintro η ⟨hηY, hτη, hηproj⟩
            have h0η : (v₀, s₀) ∈ η := hτη h0
            rw [hproj_eq] at hηproj
            rw [hlift_eq hηY h0η, hηproj]
        fiber_card := fun σ hσ => by
          obtain ⟨v₀, hv₀⟩ := (K.toComplex.isRelLowerSet_faces hσ).1
          have hset : {τ : Finset (V × S) | τ ∈ cochainCover K S α ∧
              τ.image (cochainCoverProj K S α) = σ} =
              Set.range (fun s₀ : S => liftFace σ v₀ s₀) := by
            ext τ
            simp only [Set.mem_ofPred_eq, Set.mem_range]
            constructor
            · rintro ⟨hτY, hτproj⟩
              rw [hproj_eq] at hτproj
              have hv₀_img : v₀ ∈ τ.image Prod.fst := hτproj.symm ▸ hv₀
              obtain ⟨⟨v', s₀⟩, h0, hv'⟩ := Finset.mem_image.mp hv₀_img
              dsimp only at hv'
              subst hv'
              exact ⟨s₀, by rw [← hτproj]; exact (hlift_eq hτY h0).symm⟩
            · rintro ⟨s₀, rfl⟩
              exact ⟨hlift_mem hσ hv₀ s₀, hlift_proj σ v₀ s₀⟩
          rw [hset]
          have hinj : Function.Injective (fun s₀ : S => liftFace σ v₀ s₀) := by
            intro s₁ s₂ heq
            dsimp only at heq
            have h1 : (v₀, s₁) ∈ liftFace σ v₀ s₁ := by
              refine Finset.mem_image.mpr ⟨v₀, hv₀, ?_⟩
              simp
            rw [heq] at h1
            obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h1
            have hv' : v = v₀ := congrArg Prod.fst hv
            subst hv'
            have hs := congrArg Prod.snd hv
            simpa using hs.symm
          rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card] }

/-! ### Section 4: Covers Corresponding to Coboundaries -/

/-- Helper: along any lifted walk in `Y_{d₀ ψ}`, `ψ v⁻¹ • s` is invariant from step to step. -/
private theorem lift_walk_invariant [DecidableEq V] {S : Type*} [DecidableEq S] [MulAction G S]
    {K : PureComplex V d} (ψ : V → G) :
    ∀ (γ' : List (V × S)),
      IsVertexWalk (cochainCover K S (PureComplex.d0 K ψ)) γ' →
      ∀ (p q : V × S), γ'.head? = some p → γ'.getLast? = some q →
        (ψ p.1)⁻¹ • p.2 = (ψ q.1)⁻¹ • q.2
  | [], _, _, _, hhead, _ => by simp at hhead
  | [a], _, p, q, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    rw [← hhead, ← hlast]
  | a :: b :: rest, hwalk, p, q, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨hab, hne, hrest⟩ := hwalk
    have hlast' : (b :: rest).getLast? = some q := by simpa using hlast
    have ih := lift_walk_invariant ψ (b :: rest) hrest b q rfl hlast'
    -- Use the coboundary relation on the lifted edge `{a, b}`.
    have hab_neq : a.1 ≠ b.1 := by
      intro h1
      exact hne (Prod.ext h1 (hab.2.2.1 a (by simp) b (by simp) h1))
    have hadj : K.toTwoComplex.Adj a.1 b.1 := by
      rw [K.toTwoComplex.adj_iff_pair_mem_edges, K.toTwoComplex_edges]
      have himg : ({a, b} : Finset (V × S)).image Prod.fst = {a.1, b.1} := by simp
      have hmem : ({a.1, b.1} : Finset V) ∈ K.toComplex := himg ▸ hab.2.1
      exact (K.mem_facesOfDim 1).mpr ⟨hmem, Finset.card_pair hab_neq⟩
    have hcoh : a.2 = PureComplex.d0 K ψ a.1 b.1 • b.2 :=
      hab.2.2.2 a (by simp) b (by simp) hab_neq
    rw [PureComplex.d0_apply_of_adj K ψ hadj] at hcoh
    have hstep : (ψ a.1)⁻¹ • a.2 = (ψ b.1)⁻¹ • b.2 := by
      rw [hcoh, ← mul_smul]
      simp
    exact hstep.trans ih

/-- Lemma (Lifts of cycles are cycles, Section 4 `main.tex:1247-1268`):
if `φ` is a `1`-coboundary of `K`, then every lift of a closed vertex walk (cycle) in `K`
to `Y_φ` is closed (starts and ends at the same vertex of `Y_φ`). -/
theorem lift_cycle_is_cycle_of_isOneCoboundary [DecidableEq V] {S : Type*} [DecidableEq S]
    [MulAction G S] {K : PureComplex V d} {φ : TauCeti.Cochain K.toTwoComplex G}
    (hφ : PureComplex.IsOneCoboundary K φ)
    {γ : List V} {γ' : List (V × S)}
    (hlift : IsPathLift (cochainCoverProj K S φ) γ γ')
    {p q : V × S} (hhead : γ'.head? = some p) (hlast : γ'.getLast? = some q)
    (hclosed : γ.head? = γ.getLast?) : p = q := by
  obtain ⟨ψ, rfl⟩ := (PureComplex.isOneCoboundary_iff_exists_d0 K φ).mp hφ
  have hinv := lift_walk_invariant ψ γ' hlift.1 p q hhead hlast
  have hfst : p.1 = q.1 := by
    have hh : γ.head? = some p.1 := by
      rw [← hlift.2, List.head?_map, hhead]; rfl
    have hl : γ.getLast? = some q.1 := by
      rw [← hlift.2, List.getLast?_map, hlast]; rfl
    rw [hh, hl] at hclosed
    exact Option.some.inj hclosed
  refine Prod.ext hfst ?_
  rw [hfst] at hinv
  have := congrArg (fun x => ψ q.1 • x) hinv
  simpa [smul_smul] using this

/-- The `s`-th sheet subcomplex `Y_s` of `Y_{d₀ ψ}` (Section 4, `main.tex:1285-1287`):
faces are images of faces of `K` under `v ↦ (v, ψ v • s)`. -/
def cochainCoverSheet [DecidableEq V] (K : PureComplex V d) (S : Type*)
    [DecidableEq S] [MulAction G S] (ψ : V → G) (s : S) :
    PreAbstractSimplicialComplex (V × S) :=
  K.toComplex.map (fun v => (v, ψ v • s))

/-- Lemma (`cover-decomposition`, Section 4 `main.tex:1270-1303`):
if `φ = d₀ ψ` is a `1`-coboundary of `K`, then `Y_φ` is the disjoint union of the sheets
`Y_s` (`s : S`), and every sheet `Y_s` is isomorphic to `K`. -/
theorem cover_decomposition_of_isOneCoboundary [DecidableEq V] {S : Type*}
    [MulAction G S] (K : PureComplex V d) {φ : TauCeti.Cochain K.toTwoComplex G}
    (hφ : PureComplex.IsOneCoboundary K φ) :
    ∃ (sheets : S → PreAbstractSimplicialComplex (V × S)),
      (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (sheets s₁).faces (sheets s₂).faces) ∧
      (⨆ s : S, sheets s) = cochainCover K S φ ∧
      (∀ s : S, Nonempty (PureComplex.SimplicialIso K.toComplex (sheets s))) := by
  classical
  obtain ⟨ψ, rfl⟩ := (PureComplex.isOneCoboundary_iff_exists_d0 K φ).mp hφ
  refine ⟨fun s => cochainCoverSheet K S ψ s, ?_, ?_, ?_⟩
  · -- Pairwise disjointness of sheets.
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro τ hτ₁ hτ₂
    obtain ⟨σ₁, hσ₁, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hτ₁
    obtain ⟨σ₂, _, hσ₂⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hτ₂
    obtain ⟨v, hv⟩ := (K.toComplex.isRelLowerSet_faces hσ₁).1
    have hmem : (v, ψ v • s₁) ∈ σ₂.image (fun w => (w, ψ w • s₂)) := by
      rw [hσ₂]
      exact Finset.mem_image_of_mem _ hv
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
    have hvw : w = v := congrArg Prod.fst hw
    subst hvw
    have hs : ψ w • s₂ = ψ w • s₁ := congrArg Prod.snd hw
    have := congrArg (fun x => (ψ w)⁻¹ • x) hs
    simp only [inv_smul_smul] at this
    exact hne this.symm
  · -- Union of sheets equals `cochainCover K S (d0 K ψ)`.
    apply le_antisymm
    · refine iSup_le fun s τ hτ => ?_
      obtain ⟨σ, hσ, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hτ
      have hne : σ.Nonempty := (K.toComplex.isRelLowerSet_faces hσ).1
      refine ⟨hne.image _, ?_, ?_, ?_⟩
      · simpa [Finset.image_image, Function.comp_def] using hσ
      · intro p hp q hq hpq
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
        dsimp only at hpq
        subst hpq
        rfl
      · intro p hp q hq hpq
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
        dsimp only at hpq ⊢
        have hadj : K.toTwoComplex.Adj u v := by
          rw [K.toTwoComplex.adj_iff_pair_mem_edges, K.toTwoComplex_edges]
          have hsub : ({u, v} : Finset V) ⊆ σ :=
            Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
          exact (K.mem_facesOfDim 1).mpr
            ⟨(K.toComplex.isRelLowerSet_faces hσ).2 hsub (by simp), Finset.card_pair hpq⟩
        rw [PureComplex.d0_apply_of_adj K ψ hadj, ← mul_smul]
        simp
    · intro τ hτ
      obtain ⟨⟨v₀, s₀⟩, h0⟩ := hτ.1
      refine le_iSup (fun s => cochainCoverSheet K S ψ s) ((ψ v₀)⁻¹ • s₀) ?_
      refine PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨τ.image Prod.fst, hτ.2.1, ?_⟩
      ext ⟨u, su⟩
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, heq⟩
        obtain ⟨⟨w', s'⟩, hwτ, rfl⟩ := hw
        have hwu : w' = u := congrArg Prod.fst heq
        have hsu : ψ w' • (ψ v₀)⁻¹ • s₀ = su := congrArg Prod.snd heq
        subst hwu
        have hs' : s' = ψ w' • (ψ v₀)⁻¹ • s₀ := by
          by_cases hw0 : w' = v₀
          · subst hw0
            simpa [smul_inv_smul] using hτ.2.2.1 (w', s') hwτ (w', s₀) h0 rfl
          · have hadj : K.toTwoComplex.Adj w' v₀ := by
              rw [K.toTwoComplex.adj_iff_pair_mem_edges, K.toTwoComplex_edges]
              have hsub : ({w', v₀} : Finset V) ⊆ τ.image Prod.fst :=
                Finset.insert_subset_iff.mpr ⟨Finset.mem_image_of_mem Prod.fst hwτ,
                  Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem Prod.fst h0)⟩
              exact (K.mem_facesOfDim 1).mpr
                ⟨(K.toComplex.isRelLowerSet_faces hτ.2.1).2 hsub (by simp), Finset.card_pair hw0⟩
            have hcoh := hτ.2.2.2 (w', s') hwτ (v₀, s₀) h0 hw0
            rw [PureComplex.d0_apply_of_adj K ψ hadj, mul_smul] at hcoh
            exact hcoh
        rw [← hsu, ← hs']
        exact hwτ
      · intro huτ
        refine ⟨u, ⟨(u, su), huτ, rfl⟩, ?_⟩
        ext
        · rfl
        · by_cases hu0 : u = v₀
          · subst hu0
            simpa [smul_inv_smul] using (hτ.2.2.1 (u, su) huτ (u, s₀) h0 rfl).symm
          · have hadj : K.toTwoComplex.Adj u v₀ := by
              rw [K.toTwoComplex.adj_iff_pair_mem_edges, K.toTwoComplex_edges]
              have hsub : ({u, v₀} : Finset V) ⊆ τ.image Prod.fst :=
                Finset.insert_subset_iff.mpr ⟨Finset.mem_image_of_mem Prod.fst huτ,
                  Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem Prod.fst h0)⟩
              exact (K.mem_facesOfDim 1).mpr
                ⟨(K.toComplex.isRelLowerSet_faces hτ.2.1).2 hsub (by simp), Finset.card_pair hu0⟩
            have hcoh := hτ.2.2.2 (u, su) huτ (v₀, s₀) h0 hu0
            rw [PureComplex.d0_apply_of_adj K ψ hadj, mul_smul] at hcoh
            exact hcoh.symm
  · -- Each sheet `Y_s` is isomorphic to `K`.
    intro s
    refine ⟨PureComplex.simplicialIsoOfVertexEquiv
      (fun v => (v, ψ v • s)) Prod.fst
      (fun _ _ => rfl)
      (fun p hp => by
        obtain ⟨σ, _, hσ⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hp
        have hmem : p ∈ σ.image (fun v => (v, ψ v • s)) := by rw [hσ]; exact mem_singleton_self p
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hmem
        rfl)
      (fun σ hσ => PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
      (fun τ hτ => by
        obtain ⟨σ, hσ, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hτ
        simpa [Finset.image_image, Function.comp_def] using hσ)⟩

end CochainCover

end Papers.arxiv_2210_15714
