module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, "Order-Invariance in the
   Two-Variable Fragment of First-Order Logic", arXiv:2207.04986,
   https://arxiv.org/abs/2207.04986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04986.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Bounded-Degree Balls, `k`-Neighborhood Types, and `k`-Environment Types (`arXiv:2207.04986`)

This module formalizes the combinatorial infrastructure for Section 3.1 (`sec:defneigh`) and
Section 3.3 (`sec:orders`) of Julien Grange, *"Order-Invariance in the Two-Variable Fragment of
First-Order Logic"* (`arXiv:2207.04986`):

* Bounded-degree ball size upper bound `(d + 1) ^ r` (`ball_ncard_le`).
* Canonical finite type `EnvType L d k` of ordered `k`-environment types and its quotient
  `NeighType L d k` of unordered `k`-neighborhood types (`NeighType_k^d`).
* Exact characterizations `envTypeOf_eq_iff` and `neighTypeOf_eq_iff`, the `((d + 1) ^ k)!`
  cardinality bound `envsOf_ncard_le` on `Env(τ)`, and exact realization of any `σ ∈ Env(τ)`
  by a linear order on a `k`-ball (`exists_ball_linearOrder_of_mem_envsOf`).
* Occurrence counts `occCount` and threshold agreement `NbhdCountEqUpTo` (`⟦A⟧_k =^t ⟦B⟧_k`).
-/

public section

namespace Papers.arxiv_2207_04986

open FirstOrder Language Structure
open Cslib.Logic.FO.Locality

universe u v w w'

/-! ### Ball cardinality in bounded-degree structures -/

/-- The closed ball of radius `r` in a finite simple graph of maximum degree at most `d` has at
most `(d + 1) ^ r` vertices. -/
theorem simpleGraph_ball_ncard_le {V : Type w} [Finite V] (G : SimpleGraph V) {d : ℕ}
    (hd : ∀ v : V, (G.neighborSet v).ncard ≤ d) (a : V) :
    ∀ r : ℕ, {x : V | G.edist a x ≤ r}.ncard ≤ (d + 1) ^ r
  | 0 => by
    have hset : {x : V | G.edist a x ≤ (0 : ℕ)} = {a} := by
      ext x
      simp only [Set.mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff, Set.mem_singleton_iff]
      exact eq_comm
    rw [hset, Set.ncard_singleton, pow_zero]
  | r + 1 => by
    classical
    let B : Set V := {x : V | G.edist a x ≤ r}
    have hsub : {x : V | G.edist a x ≤ (r + 1 : ℕ)} ⊆
        ⋃ x ∈ B, insert x (G.neighborSet x) := by
      intro y hy
      have hyd : G.edist a y ≤ (r + 1 : ℕ) := hy
      have hne : G.edist a y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hyd
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      have hlen : p.length ≤ r + 1 := by
        rw [← hp, Nat.cast_le] at hyd
        exact hyd
      have hrev_len : p.reverse.length ≤ r + 1 := by simpa using hlen
      cases hpr : p.reverse with
      | nil =>
        exact Set.mem_biUnion (by simp [B]) (Set.mem_insert _ _)
      | @cons _ z _ hyz q =>
        have hqlen : q.length ≤ r := by
          rw [hpr, SimpleGraph.Walk.length_cons] at hrev_len
          omega
        have hzB : z ∈ B := by
          have hdz : G.edist a z ≤ (q.reverse.length : ℕ∞) := SimpleGraph.edist_le q.reverse
          rw [SimpleGraph.Walk.length_reverse] at hdz
          exact hdz.trans (by exact_mod_cast hqlen)
        exact Set.mem_biUnion hzB (Set.mem_insert_of_mem z hyz.symm)
    have hfinB : B.Finite := Set.toFinite B
    let Bf : Finset V := hfinB.toFinset
    have hmemBf : ∀ x, x ∈ Bf ↔ x ∈ B := fun x => hfinB.mem_toFinset
    have hbi : (⋃ x ∈ B, insert x (G.neighborSet x)) =
        ⋃ x ∈ Bf, insert x (G.neighborSet x) := by
      ext y; simp [hmemBf]
    have hbound : (⋃ x ∈ Bf, insert x (G.neighborSet x)).ncard ≤ Bf.card * (d + 1) := by
      induction Bf using Finset.induction_on with
      | empty => simp
      | @insert x s hxs ih =>
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hxs, Nat.add_mul, Nat.one_mul]
        have hstep : (insert x (G.neighborSet x) ∪ ⋃ u ∈ s, insert u (G.neighborSet u)).ncard ≤
            (insert x (G.neighborSet x)).ncard + (⋃ u ∈ s, insert u (G.neighborSet u)).ncard :=
          Set.ncard_union_le _ _
        have hxcard : (insert x (G.neighborSet x)).ncard ≤ d + 1 :=
          (Set.ncard_insert_le x (G.neighborSet x)).trans (Nat.add_le_add_right (hd x) 1)
        omega
    have hBcard : Bf.card = B.ncard := by
      rw [← Set.ncard_coe_finset Bf]
      congr 1; ext x; exact hmemBf x
    calc {x : V | G.edist a x ≤ (r + 1 : ℕ)}.ncard
        ≤ (⋃ x ∈ B, insert x (G.neighborSet x)).ncard := Set.ncard_le_ncard hsub
      _ = (⋃ x ∈ Bf, insert x (G.neighborSet x)).ncard := by rw [hbi]
      _ ≤ Bf.card * (d + 1) := hbound
      _ = B.ncard * (d + 1) := by rw [hBcard]
      _ ≤ (d + 1) ^ r * (d + 1) :=
        Nat.mul_le_mul_right (d + 1) (simpleGraph_ball_ncard_le G hd a r)
      _ = (d + 1) ^ (r + 1) := (pow_succ (d + 1) r).symm

/-- In a finite structure of degree at most `d`, every `r`-ball has cardinality at most
`(d + 1) ^ r`. -/
theorem ball_ncard_le {L : Language.{u, v}} {d : ℕ} {A : FinStruct.{u, v, w} L}
    (hA : HasDegreeLe d A) (a : A.carrier) (r : ℕ) :
    (ball L (fun _ : Fin 1 => a) r).ncard ≤ (d + 1) ^ r := by
  have hset : ball L (fun _ : Fin 1 => a) r =
      {x : A.carrier | (gaifmanGraph L A.carrier).edist a x ≤ r} := by
    ext x; exact mem_ball_const
  rw [hset]
  exact simpleGraph_ball_ncard_le (gaifmanGraph L A.carrier) (hasDegreeLe_iff.1 hA) a r

/-- Every `r`-ball around a single point has cardinality at least `1`. -/
theorem one_le_ball_ncard {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (a : A.carrier) (r : ℕ) :
    1 ≤ (ball L (fun _ : Fin 1 => a) r).ncard := by
  have hne : (ball L (fun _ : Fin 1 => a) r).Nonempty := ⟨a, mem_ball_self _ r 0⟩
  exact (Set.ncard_pos (Set.toFinite _)).2 hne

/-! ### Canonical finite types of `k`-environments and `k`-neighborhoods -/

/-- Canonical representation of an ordered `k`-environment type over `L` in a degree-`≤ d`
structure: a pointed `(relLang L)`-structure on `Fin size` (with `1 ≤ size ≤ (d + 1) ^ k`)
ordered by the canonical linear order on `Fin size`. -/
@[ext]
structure EnvType (L : Language.{u, v}) (d k : ℕ) : Type (max u v) where
  /-- Number of elements in the `k`-ball. -/
  size : ℕ
  /-- The `k`-ball contains at least its center. -/
  hpos : 1 ≤ size
  /-- Bounded-degree size bound. -/
  hle : size ≤ (d + 1) ^ k
  /-- Index of the distinguished center under the canonical order-isomorphism to `Fin size`. -/
  center : Fin size
  /-- Induced `(relLang L)`-relations on `Fin size`. -/
  relMap : ∀ {l : ℕ}, (relLang L).Relations l → (Fin l → Fin size) → Prop

/-- For a finite relation-and-constant signature `L`, there are finitely many `EnvType L d k`. -/
instance EnvType.instFinite (L : Language.{u, v}) (d k : ℕ) [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] : Finite (EnvType L d k) := by
  let T := Σ s : Fin ((d + 1) ^ k + 1),
    Fin s.val × (∀ R : Σ l, (relLang L).Relations l, (Fin R.1 → Fin s.val) → Prop)
  have _ : Finite T := inferInstance
  let toT : EnvType L d k → T := fun σ =>
    ⟨⟨σ.size, Nat.lt_succ_of_le σ.hle⟩, (σ.center, fun R t => σ.relMap R.2 t)⟩
  refine Finite.of_injective toT ?_
  intro σ₁ σ₂ h
  have hsize : σ₁.size = σ₂.size := congrArg (fun x => x.1.val) h
  cases σ₁ with
  | mk s₁ hp₁ hl₁ c₁ r₁ =>
    cases σ₂ with
    | mk s₂ hp₂ hl₂ c₂ r₂ =>
      dsimp only at hsize
      subst hsize
      have hpair : (c₁, fun R : Σ l, (relLang L).Relations l => fun t => r₁ R.2 t) =
          (c₂, fun R : Σ l, (relLang L).Relations l => fun t => r₂ R.2 t) :=
        eq_of_heq (Sigma.mk.inj_iff.1 h).2
      have hc : c₁ = c₂ := congrArg Prod.fst hpair
      have hr : (fun R : Σ l, (relLang L).Relations l => fun t => r₁ R.2 t) =
          (fun R : Σ l, (relLang L).Relations l => fun t => r₂ R.2 t) :=
        congrArg Prod.snd hpair
      subst hc
      congr 1
      funext l R t
      exact congrFun (congrFun hr ⟨l, R⟩) t

/-- The canonical order-isomorphism from a finite linearly ordered `k`-ball onto
`Fin (ball.ncard)`. -/
noncomputable def ballOrderIsoFin {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (lo : LinearOrder A.carrier) (a : A.carrier) (k : ℕ) :
    let _ := lo
    (ball L (fun _ : Fin 1 => a) k) ≃o Fin (ball L (fun _ : Fin 1 => a) k).ncard := by
  let _ := lo
  let _ : Fintype (ball L (fun _ : Fin 1 => a) k) := Fintype.ofFinite _
  refine (Fintype.orderIsoFinOfCardEq (ball L (fun _ : Fin 1 => a) k) ?_).symm
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- The canonical `k`-environment type of an element `a` in `(A, lo)`. -/
noncomputable def envTypeOf {L : Language.{u, v}} {d : ℕ} (k : ℕ) (A : FinStruct.{u, v, w} L)
    (hA : HasDegreeLe d A) (lo : LinearOrder A.carrier) (a : A.carrier) : EnvType L d k :=
  let e := ballOrderIsoFin lo a k
  { size := (ball L (fun _ : Fin 1 => a) k).ncard
    hpos := one_le_ball_ncard a k
    hle := ball_ncard_le hA a k
    center := e ⟨a, mem_ball_self _ k 0⟩
    relMap := fun R t =>
      @Structure.RelMap (relLang L) A.carrier (relStruct L A.carrier) _ R
        (fun i => (e.symm (t i)).1) }

private theorem envType_center_val_eq {L : Language.{u, v}} {d k : ℕ}
    {σ₁ σ₂ : EnvType L d k} (h : σ₁ = σ₂) : σ₁.center.val = σ₂.center.val := by
  cases h; rfl

private theorem envType_relMap_iff_of_eq {L : Language.{u, v}} {d k : ℕ}
    {σ₁ σ₂ : EnvType L d k} (h : σ₁ = σ₂) {l : ℕ} (R : (relLang L).Relations l)
    (t : Fin l → Fin σ₁.size) :
    σ₂.relMap R (fun i => Fin.cast (congrArg EnvType.size h) (t i)) ↔ σ₁.relMap R t := by
  cases h; rfl

private theorem envType_ext {L : Language.{u, v}} {d k : ℕ} {σ₁ σ₂ : EnvType L d k}
    (hsize : σ₁.size = σ₂.size)
    (hcenter : σ₁.center.val = σ₂.center.val)
    (hrel : ∀ {l : ℕ} (R : (relLang L).Relations l) (t : Fin l → Fin σ₁.size),
      σ₁.relMap R t ↔ σ₂.relMap R (fun i => Fin.cast hsize (t i))) :
    σ₁ = σ₂ := by
  cases σ₁ with
  | mk s₁ hp₁ hl₁ c₁ r₁ =>
    cases σ₂ with
    | mk s₂ hp₂ hl₂ c₂ r₂ =>
      dsimp only at hsize hcenter hrel
      subst hsize
      have hc : c₁ = c₂ := Fin.ext hcenter
      subst hc
      have hr : @r₁ = @r₂ := by
        funext l R t
        exact propext (hrel R t)
      cases hr
      rfl

/-- Two elements have the same canonical `k`-environment type if and only if their ordered
`k`-environments are isomorphic. -/
theorem envTypeOf_eq_iff {L : Language.{u, v}} {d : ℕ} (k : ℕ)
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A) (loA : LinearOrder A.carrier)
    {B : FinStruct.{u, v, w'} L} (hB : HasDegreeLe d B) (loB : LinearOrder B.carrier)
    (a : A.carrier) (b : B.carrier) :
    envTypeOf k A hA loA a = envTypeOf k B hB loB b ↔ OrderedEnvEquiv L k loA loB a b := by
  classical
  rw [orderedEnvEquiv_iff]
  let eA := ballOrderIsoFin loA a k
  let eB := ballOrderIsoFin loB b k
  let _ := relStruct L A.carrier
  let _ := relStruct L B.carrier
  have hballA : @ball (relLang L) A.carrier (relStruct L A.carrier) 1 (fun _ => a) k =
      ball L (fun _ : Fin 1 => a) k := ball_relStruct L _ k
  have hballB : @ball (relLang L) B.carrier (relStruct L B.carrier) 1 (fun _ => b) k =
      ball L (fun _ : Fin 1 => b) k := ball_relStruct L _ k
  constructor
  · intro heq
    have hsize : (ball L (fun _ : Fin 1 => a) k).ncard =
        (ball L (fun _ : Fin 1 => b) k).ncard := congrArg EnvType.size heq
    let castFin : Fin (ball L (fun _ : Fin 1 => a) k).ncard ≃o
        Fin (ball L (fun _ : Fin 1 => b) k).ncard := Fin.castOrderIso hsize
    let f : A.carrier → B.carrier := fun x =>
      if hx : x ∈ ball L (fun _ : Fin 1 => a) k then
        (eB.symm (castFin (eA ⟨x, hx⟩))).1
      else b
    have hf_apply : ∀ x (hx : x ∈ ball L (fun _ : Fin 1 => a) k),
        f x = (eB.symm (castFin (eA ⟨x, hx⟩))).1 := fun x hx => by simp [f, hx]
    refine ⟨f, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · rw [hballA, hballB]
      refine ⟨fun x hx => by rw [hf_apply x hx]; exact (eB.symm _).2, fun x hx y hy hxy => ?_,
        fun y hy => ?_⟩
      · rw [hf_apply x hx, hf_apply y hy] at hxy
        have hsub : (eB.symm (castFin (eA ⟨x, hx⟩))) = eB.symm (castFin (eA ⟨y, hy⟩)) :=
          Subtype.ext hxy
        exact congrArg Subtype.val (eA.injective (castFin.injective (eB.symm.injective hsub)))
      · refine ⟨(eA.symm (castFin.symm (eB ⟨y, hy⟩))).1,
          (eA.symm (castFin.symm (eB ⟨y, hy⟩))).2, ?_⟩
        rw [hf_apply _ (eA.symm (castFin.symm (eB ⟨y, hy⟩))).2]
        simp
    · intro _
      have ha : a ∈ ball L (fun _ : Fin 1 => a) k := mem_ball_self _ k 0
      rw [hf_apply a ha]
      have hcenter : castFin (eA ⟨a, ha⟩) = eB ⟨b, mem_ball_self _ k 0⟩ :=
        Fin.ext (envType_center_val_eq heq)
      rw [hcenter, OrderIso.symm_apply_apply]
    · intro l R t ht
      rw [hballA] at ht
      have hcomp : f ∘ t = fun i => (eB.symm (castFin (eA ⟨t i, ht i⟩))).1 := by
        funext i
        exact hf_apply (t i) (ht i)
      rw [hcomp]
      have hstep := envType_relMap_iff_of_eq heq R (fun i => eA ⟨t i, ht i⟩)
      have hLHS : (envTypeOf k B hB loB b).relMap R
          (fun i => Fin.cast (congrArg EnvType.size heq) (eA ⟨t i, ht i⟩)) =
          @Structure.RelMap (relLang L) B.carrier (relStruct L B.carrier) l R
            (fun i => (eB.symm (castFin (eA ⟨t i, ht i⟩))).1) := rfl
      have hRHS : (envTypeOf k A hA loA a).relMap R (fun i => eA ⟨t i, ht i⟩) =
          @Structure.RelMap (relLang L) A.carrier (relStruct L A.carrier) l R t := by
        have ht' : (fun i => (eA.symm (eA ⟨t i, ht i⟩)).1) = t := by
          funext i; simp
        change @Structure.RelMap (relLang L) A.carrier (relStruct L A.carrier) l R
            (fun i => (eA.symm (eA ⟨t i, ht i⟩)).1) = _
        rw [ht']
      rw [← hLHS, ← hRHS]
      exact hstep
    · intro x hx y hy
      rw [hf_apply x hx, hf_apply y hy]
      let _ := loA
      let _ := loB
      have h1 : x < y ↔ (⟨x, hx⟩ : ball L (fun _ : Fin 1 => a) k) < ⟨y, hy⟩ := Iff.rfl
      have h2 : (eB.symm (castFin (eA ⟨x, hx⟩))).1 < (eB.symm (castFin (eA ⟨y, hy⟩))).1 ↔
          eB.symm (castFin (eA ⟨x, hx⟩)) < eB.symm (castFin (eA ⟨y, hy⟩)) := Iff.rfl
      rw [h1, h2, eB.symm.lt_iff_lt, castFin.lt_iff_lt, eA.lt_iff_lt]
  · rintro ⟨h, H⟩
    have hbij : Set.BijOn h (ball L (fun _ : Fin 1 => a) k) (ball L (fun _ : Fin 1 => b) k) := by
      simpa only [hballA, hballB] using H.nbhdIso.bijOn
    have hsize : (ball L (fun _ : Fin 1 => a) k).ncard =
        (ball L (fun _ : Fin 1 => b) k).ncard := hbij.ncard_eq
    let _ := loA
    let _ := loB
    let iso : (ball L (fun _ : Fin 1 => a) k) ≃o (ball L (fun _ : Fin 1 => b) k) :=
      { toEquiv := hbij.equiv h
        map_rel_iff' := by
          intro x y
          change h x.1 ≤ h y.1 ↔ x.1 ≤ y.1
          rw [← not_lt, ← not_lt, H.lt_iff y.1 y.2 x.1 x.2] }
    let eA' : (ball L (fun _ : Fin 1 => a) k) ≃o Fin (ball L (fun _ : Fin 1 => a) k).ncard :=
      (iso.trans eB).trans (Fin.castOrderIso hsize.symm)
    have heA : eA = eA' := Subsingleton.elim _ _
    have hcomp : ∀ x : ball L (fun _ : Fin 1 => a) k,
        (eB (iso x)).val = (eA x).val := by
      intro x
      rw [heA]
      rfl
    have hinv : ∀ i : Fin (ball L (fun _ : Fin 1 => a) k).ncard,
        h (eA.symm i).1 = (eB.symm (Fin.cast hsize i)).1 := by
      intro i
      have hi : eB (iso (eA.symm i)) = Fin.cast hsize i :=
        Fin.ext (by simpa using hcomp (eA.symm i))
      have := congrArg (fun z => (eB.symm z).1) hi
      simpa [iso, Set.BijOn.equiv] using this
    refine envType_ext hsize ?_ ?_
    · change (eA ⟨a, mem_ball_self _ k 0⟩).val = (eB ⟨b, mem_ball_self _ k 0⟩).val
      rw [← hcomp ⟨a, mem_ball_self _ k 0⟩]
      have ha_map : iso ⟨a, mem_ball_self _ k 0⟩ = ⟨b, mem_ball_self _ k 0⟩ :=
        Subtype.ext (H.nbhdIso.map_tuple 0)
      rw [ha_map]
    · intro l R t
      change @Structure.RelMap (relLang L) A.carrier (relStruct L A.carrier) l R
          (fun i => (eA.symm (t i)).1) ↔
        @Structure.RelMap (relLang L) B.carrier (relStruct L B.carrier) l R
          (fun i => (eB.symm (Fin.cast hsize (t i))).1)
      have hft : (fun i => (eB.symm (Fin.cast hsize (t i))).1) =
          h ∘ (fun i => (eA.symm (t i)).1) := by
        funext i
        exact (hinv (t i)).symm
      rw [hft]
      exact (H.nbhdIso.relMap_iff R (fun i => (eA.symm (t i)).1)
        (fun i => by rw [hballA]; exact (eA.symm _).2)).symm

/-- Two `EnvType`s have the same underlying unordered `k`-neighborhood type if there is a
center-preserving bijection between their domains preserving all `(relLang L)`-relations. -/
def EnvType.SameUnderlying {L : Language.{u, v}} {d k : ℕ} (σ₁ σ₂ : EnvType L d k) : Prop :=
  ∃ f : Fin σ₁.size ≃ Fin σ₂.size, f σ₁.center = σ₂.center ∧
    ∀ {l : ℕ} (R : (relLang L).Relations l) (t : Fin l → Fin σ₁.size),
      σ₂.relMap R (f ∘ t) ↔ σ₁.relMap R t

/-- Setoid identifying `EnvType`s with the same underlying unordered `k`-neighborhood type. -/
def EnvType.underlyingSetoid (L : Language.{u, v}) (d k : ℕ) : Setoid (EnvType L d k) where
  r := EnvType.SameUnderlying
  iseqv :=
    { refl := fun σ => ⟨Equiv.refl _, rfl, fun _ _ => Iff.rfl⟩
      symm := fun ⟨f, hc, hr⟩ =>
        ⟨f.symm, by rw [← hc, Equiv.symm_apply_apply], fun R t => by
          have h := hr R (f.symm ∘ t)
          have hcomp : f ∘ (f.symm ∘ t) = t := funext fun i => f.apply_symm_apply (t i)
          rw [hcomp] at h
          exact h.symm⟩
      trans := fun ⟨f₁, hc₁, hr₁⟩ ⟨f₂, hc₂, hr₂⟩ =>
        ⟨f₁.trans f₂, by simp [hc₁, hc₂], fun R t => by
          rw [show (⇑(f₁.trans f₂) ∘ t) = f₂ ∘ (f₁ ∘ t) from rfl, hr₂, hr₁]⟩ }

/-- The finite type of `k`-neighborhood types over `L` in structures of degree at most `d`
(`NeighType_k^d` in Section 3.1 of `arXiv:2207.04986`). -/
def NeighType (L : Language.{u, v}) (d k : ℕ) : Type (max u v) :=
  Quotient (EnvType.underlyingSetoid L d k)

/-- There are finitely many `k`-neighborhood types of degree at most `d`. -/
instance NeighType.instFinite (L : Language.{u, v}) (d k : ℕ) [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] : Finite (NeighType L d k) :=
  Quotient.finite _

/-- Forget the linear order on an `EnvType` to obtain its underlying `NeighType`. -/
def EnvType.toNeighType {L : Language.{u, v}} {d k : ℕ} (σ : EnvType L d k) :
    NeighType L d k :=
  Quotient.mk (EnvType.underlyingSetoid L d k) σ

/-- Every `k`-neighborhood type has at least one `k`-environment type extending it. -/
theorem exists_envType_toNeighType {L : Language.{u, v}} {d k : ℕ} (τ : NeighType L d k) :
    ∃ σ : EnvType L d k, σ.toNeighType = τ :=
  Quotient.exists_rep τ

/-- The set `Env(τ)` of `k`-environment types extending a `k`-neighborhood type `τ`. -/
def envsOf {L : Language.{u, v}} {d k : ℕ} (τ : NeighType L d k) : Set (EnvType L d k) :=
  {σ | σ.toNeighType = τ}

theorem mem_envsOf_iff {L : Language.{u, v}} {d k : ℕ} {τ : NeighType L d k}
    {σ : EnvType L d k} : σ ∈ envsOf τ ↔ σ.toNeighType = τ := by rfl

/-- Every `k`-neighborhood type `τ` admits at most `((d + 1) ^ k)!` ordered `k`-environment
types extending it (`|Env(τ)| ≤ M!` in Section 3.3 of `arXiv:2207.04986`). -/
theorem envsOf_ncard_le {L : Language.{u, v}} {d k : ℕ} (τ : NeighType L d k) :
    (envsOf τ).ncard ≤ ((d + 1) ^ k).factorial := by
  classical
  refine Quotient.inductionOn τ (fun σ₀ => ?_)
  have hsub : ∀ σ ∈ envsOf σ₀.toNeighType,
      ∃ f : Equiv.Perm (Fin σ₀.size),
        ∃ hs : σ.size = σ₀.size,
          (Fin.cast hs σ.center = f σ₀.center) ∧
          (∀ {l : ℕ} (R : (relLang L).Relations l) (t : Fin l → Fin σ₀.size),
            σ.relMap R (fun i => Fin.cast hs.symm (f (t i))) ↔ σ₀.relMap R t) := by
    intro σ hσ
    have hq : σ₀.toNeighType = σ.toNeighType := (mem_envsOf_iff.1 hσ).symm
    obtain ⟨g, hgc, hgr⟩ := Quotient.exact hq
    have hs : σ.size = σ₀.size := by
      have hcard := Fintype.card_congr g
      simp only [Fintype.card_fin] at hcard
      exact hcard.symm
    let f : Equiv.Perm (Fin σ₀.size) := g.trans (Fin.castOrderIso hs).toEquiv
    refine ⟨f, hs, ?_, fun R t => ?_⟩
    · change Fin.cast hs σ.center = Fin.cast hs (g σ₀.center)
      rw [hgc]
    · have hcomp : (fun i => Fin.cast hs.symm (f (t i))) = g ∘ t := by
        funext i; exact Fin.ext rfl
      rw [hcomp]
      exact hgr R t
  choose f hs hfc hfr using fun σ : envsOf σ₀.toNeighType => hsub σ.1 σ.2
  have hinj : Function.Injective f := by
    intro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ hfeq
    apply Subtype.ext
    have hs₁ := hs ⟨σ₁, h₁⟩
    have hs₂ := hs ⟨σ₂, h₂⟩
    have hsz : σ₁.size = σ₂.size := hs₁.trans hs₂.symm
    refine envType_ext hsz ?_ ?_
    · have hc1 := hfc ⟨σ₁, h₁⟩
      have hc2 := hfc ⟨σ₂, h₂⟩
      have heq : Fin.cast hs₁ σ₁.center = Fin.cast hs₂ σ₂.center := by
        rw [hc1, hc2, hfeq]
      simpa using congrArg Fin.val heq
    · intro l R t
      let f0 := f ⟨σ₁, h₁⟩
      let u : Fin l → Fin σ₀.size := fun i => f0.symm (Fin.cast hs₁ (t i))
      have h1' := hfr ⟨σ₁, h₁⟩ R u
      have h2' := hfr ⟨σ₂, h₂⟩ R u
      have ht1 : (fun i => Fin.cast hs₁.symm (f0 (u i))) = t := by
        funext i; apply Fin.ext; simp [u]
      have ht2 : (fun i => Fin.cast hs₂.symm ((f ⟨σ₂, h₂⟩) (u i))) =
          (fun i => Fin.cast hsz (t i)) := by
        funext i; apply Fin.ext; simp [← hfeq, f0, u]
      rw [ht1] at h1'
      rw [ht2] at h2'
      exact h1'.trans h2'.symm
  have hcard : Nat.card (envsOf σ₀.toNeighType) ≤ Nat.card (Equiv.Perm (Fin σ₀.size)) :=
    Nat.card_le_card_of_injective f hinj
  rw [Nat.card_coe_set_eq] at hcard
  have hperm : Nat.card (Equiv.Perm (Fin σ₀.size)) = σ₀.size.factorial := by
    rw [Nat.card_perm, Nat.card_fin]
  exact hcard.trans (hperm ▸ Nat.factorial_le σ₀.hle)

/-- The `k`-neighborhood type of an element `a` in a degree-`≤ d` finite structure `A`. -/
noncomputable def neighTypeOf {L : Language.{u, v}} {d : ℕ} (k : ℕ) (A : FinStruct.{u, v, w} L)
    (hA : HasDegreeLe d A) (a : A.carrier) : NeighType L d k :=
  (envTypeOf k A hA (exists_linearOrder_of_finite A.carrier).some a).toNeighType

/-- `neighTypeOf` agrees with `envTypeOf.toNeighType` for any chosen linear order `lo` on `A`. -/
theorem envTypeOf_toNeighType {L : Language.{u, v}} {d : ℕ} (k : ℕ) (A : FinStruct.{u, v, w} L)
    (hA : HasDegreeLe d A) (lo : LinearOrder A.carrier) (a : A.carrier) :
    (envTypeOf k A hA lo a).toNeighType = neighTypeOf k A hA a := by
  let lo₀ := (exists_linearOrder_of_finite A.carrier).some
  change Quotient.mk _ _ = Quotient.mk _ _
  apply Quotient.sound
  let e₁ : (ball L (fun _ : Fin 1 => a) k) ≃ Fin (ball L (fun _ : Fin 1 => a) k).ncard :=
    (ballOrderIsoFin lo a k).toEquiv
  let e₀ : (ball L (fun _ : Fin 1 => a) k) ≃ Fin (ball L (fun _ : Fin 1 => a) k).ncard :=
    (ballOrderIsoFin lo₀ a k).toEquiv
  refine ⟨e₁.symm.trans e₀, ?_, fun R t => ?_⟩
  · change e₀ (e₁.symm (e₁ ⟨a, mem_ball_self _ k 0⟩)) = e₀ ⟨a, mem_ball_self _ k 0⟩
    rw [Equiv.symm_apply_apply]
  · change @Structure.RelMap (relLang L) A.carrier (relStruct L A.carrier) _ R
      (fun i => (e₀.symm (e₀ (e₁.symm (t i)))).1) ↔
      @Structure.RelMap (relLang L) A.carrier (relStruct L A.carrier) _ R
      (fun i => (e₁.symm (t i)).1)
    simp

/-- Two elements have the same `k`-neighborhood type iff their `k`-neighborhoods in `relStruct L`
are isomorphic. -/
theorem neighTypeOf_eq_iff {L : Language.{u, v}} {d : ℕ} (k : ℕ)
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A)
    {B : FinStruct.{u, v, w'} L} (hB : HasDegreeLe d B)
    (a : A.carrier) (b : B.carrier) :
    neighTypeOf k A hA a = neighTypeOf k B hB b ↔
      @NbhdIso (relLang L) A.carrier B.carrier (relStruct L A.carrier) (relStruct L B.carrier)
        1 k (fun _ => a) (fun _ => b) := by
  classical
  let loA := (exists_linearOrder_of_finite A.carrier).some
  let loB := (exists_linearOrder_of_finite B.carrier).some
  let eA : (ball L (fun _ : Fin 1 => a) k) ≃ Fin (ball L (fun _ : Fin 1 => a) k).ncard :=
    (ballOrderIsoFin loA a k).toEquiv
  let eB : (ball L (fun _ : Fin 1 => b) k) ≃ Fin (ball L (fun _ : Fin 1 => b) k).ncard :=
    (ballOrderIsoFin loB b k).toEquiv
  let _ := relStruct L A.carrier
  let _ := relStruct L B.carrier
  have hballA : @ball (relLang L) A.carrier (relStruct L A.carrier) 1 (fun _ => a) k =
      ball L (fun _ : Fin 1 => a) k := ball_relStruct L _ k
  have hballB : @ball (relLang L) B.carrier (relStruct L B.carrier) 1 (fun _ => b) k =
      ball L (fun _ : Fin 1 => b) k := ball_relStruct L _ k
  rw [nbhdIso_iff]
  constructor
  · intro heq
    obtain ⟨f, hfc, hfr⟩ := Quotient.exact heq
    let g : A.carrier → B.carrier := fun x =>
      if hx : x ∈ ball L (fun _ : Fin 1 => a) k then
        (eB.symm (f (eA ⟨x, hx⟩))).1
      else b
    have hg_apply : ∀ x (hx : x ∈ ball L (fun _ : Fin 1 => a) k),
        g x = (eB.symm (f (eA ⟨x, hx⟩))).1 := fun x hx => by simp [g, hx]
    refine ⟨g, ⟨?_, ?_, ?_⟩⟩
    · rw [hballA, hballB]
      refine ⟨fun x hx => by rw [hg_apply x hx]; exact (eB.symm _).2, fun x hx y hy hxy => ?_,
        fun y hy => ?_⟩
      · rw [hg_apply x hx, hg_apply y hy] at hxy
        have hsub : eB.symm (f (eA ⟨x, hx⟩)) = eB.symm (f (eA ⟨y, hy⟩)) := Subtype.ext hxy
        exact congrArg Subtype.val (eA.injective (f.injective (eB.symm.injective hsub)))
      · refine ⟨(eA.symm (f.symm (eB ⟨y, hy⟩))).1, (eA.symm (f.symm (eB ⟨y, hy⟩))).2, ?_⟩
        rw [hg_apply _ (eA.symm (f.symm (eB ⟨y, hy⟩))).2]
        have h1 : eA (eA.symm (f.symm (eB ⟨y, hy⟩))) = f.symm (eB ⟨y, hy⟩) :=
          eA.apply_symm_apply _
        have h2 : f (f.symm (eB ⟨y, hy⟩)) = eB ⟨y, hy⟩ := f.apply_symm_apply _
        rw [h1, h2, eB.symm_apply_apply]
    · intro _
      have ha : a ∈ ball L (fun _ : Fin 1 => a) k := mem_ball_self _ k 0
      rw [hg_apply a ha]
      have hc : f (eA ⟨a, ha⟩) = eB ⟨b, mem_ball_self _ k 0⟩ := hfc
      rw [hc, Equiv.symm_apply_apply]
    · intro l R t ht
      rw [hballA] at ht
      have hcomp : g ∘ t = fun i => (eB.symm (f (eA ⟨t i, ht i⟩))).1 := by
        funext i; exact hg_apply (t i) (ht i)
      rw [hcomp]
      have hstep := hfr R (fun i => eA ⟨t i, ht i⟩)
      have hLHS : (envTypeOf k B hB loB b).relMap R (f ∘ fun i => eA ⟨t i, ht i⟩) =
          @Structure.RelMap (relLang L) B.carrier (relStruct L B.carrier) l R
            (fun i => (eB.symm (f (eA ⟨t i, ht i⟩))).1) := rfl
      have hRHS : (envTypeOf k A hA loA a).relMap R (fun i => eA ⟨t i, ht i⟩) =
          @Structure.RelMap (relLang L) A.carrier (relStruct L A.carrier) l R t := by
        have ht' : (fun i => (eA.symm (eA ⟨t i, ht i⟩)).1) = t := by funext i; simp
        change @Structure.RelMap (relLang L) A.carrier (relStruct L A.carrier) l R
            (fun i => (eA.symm (eA ⟨t i, ht i⟩)).1) = _
        rw [ht']
      rw [← hLHS, ← hRHS]
      exact hstep
  · rintro ⟨g, H⟩
    apply Quotient.sound
    have hbij : Set.BijOn g (ball L (fun _ : Fin 1 => a) k) (ball L (fun _ : Fin 1 => b) k) := by
      simpa only [hballA, hballB] using H.bijOn
    let f : Fin (ball L (fun _ : Fin 1 => a) k).ncard ≃
        Fin (ball L (fun _ : Fin 1 => b) k).ncard :=
      (eA.symm.trans (hbij.equiv g)).trans eB
    refine ⟨f, ?_, fun R t => ?_⟩
    · change eB ((hbij.equiv g) (eA.symm (eA ⟨a, mem_ball_self _ k 0⟩))) =
        eB ⟨b, mem_ball_self _ k 0⟩
      rw [Equiv.symm_apply_apply]
      congr 1
      exact Subtype.ext (H.map_tuple 0)
    · change @Structure.RelMap (relLang L) B.carrier (relStruct L B.carrier) _ R
        (fun i => (eB.symm (eB ((hbij.equiv g) (eA.symm (t i))))).1) ↔
        @Structure.RelMap (relLang L) A.carrier (relStruct L A.carrier) _ R
        (fun i => (eA.symm (t i)).1)
      have hcomp : (fun i => (eB.symm (eB ((hbij.equiv g) (eA.symm (t i))))).1) =
          g ∘ (fun i => (eA.symm (t i)).1) := by
        funext i; simp [Set.BijOn.equiv]
      rw [hcomp]
      exact H.relMap_iff R (fun i => (eA.symm (t i)).1)
        (fun i => by rw [hballA]; exact (eA.symm _).2)

/-- Given an element `a` with `k`-neighborhood type `τ` and any `k`-environment type `σ ∈ envsOf τ`,
there is a strict linear order on the `k`-ball of `a` realizing `σ`. -/
theorem exists_ball_linearOrder_of_mem_envsOf {L : Language.{u, v}} {d : ℕ} (k : ℕ)
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A) (a : A.carrier)
    {σ : EnvType L d k} (hσ : σ.toNeighType = neighTypeOf k A hA a) :
    ∃ loB : LinearOrder (ball L (fun _ : Fin 1 => a) k),
      ∀ lo : LinearOrder A.carrier,
        (∀ x (hx : x ∈ ball L (fun _ : Fin 1 => a) k) y (hy : y ∈ ball L (fun _ : Fin 1 => a) k),
          lo.lt x y ↔ loB.lt ⟨x, hx⟩ ⟨y, hy⟩) →
        envTypeOf k A hA lo a = σ := by
  classical
  let lo₀ := (exists_linearOrder_of_finite A.carrier).some
  let e₀ : (ball L (fun _ : Fin 1 => a) k) ≃ Fin (ball L (fun _ : Fin 1 => a) k).ncard :=
    (ballOrderIsoFin lo₀ a k).toEquiv
  obtain ⟨f, hfc, hfr⟩ := Quotient.exact hσ
  have hsize₀ : (envTypeOf k A hA lo₀ a).size = (ball L (fun _ : Fin 1 => a) k).ncard := rfl
  let f' : Fin σ.size ≃ Fin (ball L (fun _ : Fin 1 => a) k).ncard :=
    f.trans (Fin.castOrderIso hsize₀).toEquiv
  let g : (ball L (fun _ : Fin 1 => a) k) ≃ Fin σ.size := e₀.trans f'.symm
  let loB : LinearOrder (ball L (fun _ : Fin 1 => a) k) := LinearOrder.lift' g g.injective
  refine ⟨loB, fun lo hlo => ?_⟩
  let _ := lo
  let e := ballOrderIsoFin lo a k
  have hsize : (ball L (fun _ : Fin 1 => a) k).ncard = σ.size := by
    have := Fintype.card_congr f'
    simpa [Fintype.card_fin] using this.symm
  let gIso : (ball L (fun _ : Fin 1 => a) k) ≃o Fin σ.size :=
    { toEquiv := g
      map_rel_iff' := by
        intro x y
        change g x ≤ g y ↔ lo.le x.1 y.1
        rw [← not_lt, ← not_lt]
        exact not_congr (hlo y.1 y.2 x.1 x.2).symm }
  have heq : e = gIso.trans (Fin.castOrderIso hsize.symm) := Subsingleton.elim _ _
  refine envType_ext hsize ?_ ?_
  · change (e ⟨a, mem_ball_self _ k 0⟩).val = σ.center.val
    have h1 : (e ⟨a, mem_ball_self _ k 0⟩).val = (g ⟨a, mem_ball_self _ k 0⟩).val := by
      rw [heq]; rfl
    have h2 : g ⟨a, mem_ball_self _ k 0⟩ = σ.center := by
      have hf' : f' σ.center = e₀ ⟨a, mem_ball_self _ k 0⟩ := hfc
      change f'.symm (e₀ ⟨a, mem_ball_self _ k 0⟩) = σ.center
      rw [← hf', Equiv.symm_apply_apply]
    rw [h1, h2]
  · intro l R t
    change @Structure.RelMap (relLang L) A.carrier (relStruct L A.carrier) l R
        (fun i => (e.symm (t i)).1) ↔
      σ.relMap R (fun i => Fin.cast hsize (t i))
    have hcomp : (fun i => (e.symm (t i)).1) =
        (fun i => (e₀.symm (f' (Fin.cast hsize (t i)))).1) := by
      funext i
      have h1 : e.symm (t i) = gIso.symm (Fin.cast hsize (t i)) := by
        rw [heq]
        rfl
      rw [h1]
      rfl
    rw [hcomp]
    exact hfr R (fun i => Fin.cast hsize (t i))

/-! ### Occurrence counts and threshold agreement -/

/-- Number of occurrences `|A|_τ` of a `k`-neighborhood type `τ` in `A`. -/
noncomputable def occCount {L : Language.{u, v}} {d : ℕ} (k : ℕ) (A : FinStruct.{u, v, w} L)
    (hA : HasDegreeLe d A) (τ : NeighType L d k) : ℕ :=
  {a : A.carrier | neighTypeOf k A hA a = τ}.ncard

theorem occCount_eq {L : Language.{u, v}} {d : ℕ} (k : ℕ) (A : FinStruct.{u, v, w} L)
    (hA : HasDegreeLe d A) (τ : NeighType L d k) :
    occCount k A hA τ = {a : A.carrier | neighTypeOf k A hA a = τ}.ncard := by rfl

/-- `A` and `B` agree on the number of occurrences of every `k`-neighborhood type up to threshold
`t` (`⟦A⟧_k =^t ⟦B⟧_k` in Section 3.1 of `arXiv:2207.04986`). -/
def NbhdCountEqUpTo {L : Language.{u, v}} {d : ℕ} (k t : ℕ)
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A)
    {B : FinStruct.{u, v, w'} L} (hB : HasDegreeLe d B) : Prop :=
  ∀ τ : NeighType L d k,
    occCount k A hA τ = occCount k B hB τ ∨ (t < occCount k A hA τ ∧ t < occCount k B hB τ)

theorem nbhdCountEqUpTo_iff {L : Language.{u, v}} {d : ℕ} {k t : ℕ}
    {A : FinStruct.{u, v, w} L} {hA : HasDegreeLe d A}
    {B : FinStruct.{u, v, w'} L} {hB : HasDegreeLe d B} :
    NbhdCountEqUpTo k t hA hB ↔ ∀ τ : NeighType L d k,
      occCount k A hA τ = occCount k B hB τ ∨
        (t < occCount k A hA τ ∧ t < occCount k B hB τ) := by rfl

end Papers.arxiv_2207_04986
