module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2206_07525.EdgePathComplex
public import Papers.arxiv_2206_07525.Homotopy
public import Papers.arxiv_2206_07525.Invariants

/-!
# The Discrete Fundamental Group and $\pi_1(|\mathcal{N}(G)|) \simeq \pi_1^{\mathrm{even}}(G)$

Formalizes Section 6 of Maya Sankar, *Homotopy and the Homomorphism Threshold of Odd Cycles*
(`arXiv:2206.07525v1`), under standard Lean axioms: $\pi_1(G, v_0)$,
$\pi_1^{\mathrm{even}}(G, v_0)$, basepoint independence, the discrete simple connectedness
criterion, and the isomorphism with $\pi_1(|\mathcal{N}(G)|)$.

## Main declarations

* `DiscreteFundamentalGroup`, `DiscreteFundamentalGroup.instGroup`, `evenDiscreteFundamentalGroup`
* `discreteFundamentalGroupChangeBasepoint`, `evenDiscreteFundamentalGroupChangeBasepoint`,
  `discreteFundamentalGroup_equiv_of_connected`, `evenDiscreteFundamentalGroup_equiv_of_connected`
* `isSimplyConnected_iff_subsingleton_evenDiscreteFundamentalGroup`,
  `isSimplyConnected_iff_subsingleton_evenDiscreteFundamentalGroup_at`,
  `isSimplyConnected_iff_exists_subsingleton_evenDiscreteFundamentalGroup`
* `evenWalkToEdgePath`, `exists_evenWalk_of_edgePath`, `homotopic_of_evenWalkToEdgePath_eq`,
  `edgePathEquiv_evenWalkToEdgePath_of_homotopic`, `homotopic_of_edgePathEquiv`,
  `evenDiscreteFundamentalGroupMulEquivEdgePathGroup`,
  `evenDiscreteFundamentalGroupMulEquivFundamentalGroup`,
  `fundamentalGroup_neighborhoodComplex_mulEquiv`,
  `fundamentalGroup_neighborhoodPrecomplex_mulEquiv`,
  `isSimplyConnected_iff_simplyConnectedSpace_neighborhoodComplex`,
  `isSimplyConnected_iff_simplyConnectedSpace_neighborhoodPrecomplex`

## Source correspondence

* `main.tex`, Section 6 (lines 911–1003):
  `DiscreteFundamentalGroup`, `evenDiscreteFundamentalGroup`,
  `\label{prop:fg-basepoint-independent}`, `\label{prop:disc-simp-conn}`, `\label{prop:pi1-NG}`,
  and the concluding corollary (lines 1001–1003).
-/

public section

namespace Papers.arxiv_2206_07525

open SimpleGraph

/-! ### 1. Discrete Fundamental Group and Even Subgroup -/

section DiscreteFundamentalGroup

variable {V : Type*}

/-- The discrete fundamental group $\pi_1(G, v_0)$ of a simple graph `G` based at `v₀`:
closed walks from `v₀` to `v₀` modulo discrete homotopy equivalence (`Homotopic`). -/
@[expose] def DiscreteFundamentalGroup (G : SimpleGraph V) (v₀ : V) : Type _ :=
  Quotient (HomotopicSetoid G v₀ v₀)

namespace DiscreteFundamentalGroup

variable {G : SimpleGraph V} {v₀ : V}

/-- Construct an element of `DiscreteFundamentalGroup G v₀` from a closed walk at `v₀`. -/
abbrev mk (P : G.Walk v₀ v₀) : DiscreteFundamentalGroup G v₀ :=
  Quotient.mk (HomotopicSetoid G v₀ v₀) P

/-- Two closed walks give the same element of `DiscreteFundamentalGroup G v₀` iff homotopic. -/
lemma mk_eq_mk_iff {P Q : G.Walk v₀ v₀} : mk P = mk Q ↔ Homotopic P Q := Quotient.eq

/-- Induction principle on `DiscreteFundamentalGroup G v₀` via walk representatives. -/
theorem ind {motive : DiscreteFundamentalGroup G v₀ → Prop} (h : ∀ P, motive (mk P))
    (x : DiscreteFundamentalGroup G v₀) : motive x := Quotient.ind h x

instance instGroup (G : SimpleGraph V) (v₀ : V) : Group (DiscreteFundamentalGroup G v₀) where
  one := Quotient.mk (HomotopicSetoid G v₀ v₀) Walk.nil
  mul := Quotient.lift₂ (fun P Q ↦ Quotient.mk (HomotopicSetoid G v₀ v₀) (P.append Q))
    fun _ _ _ _ hP hQ ↦ Quotient.sound (hP.append hQ)
  inv := Quotient.lift (fun P ↦ Quotient.mk (HomotopicSetoid G v₀ v₀) P.reverse)
    fun _ _ hP ↦ Quotient.sound hP.reverse
  one_mul := by rintro ⟨P⟩; rfl
  mul_one := by rintro ⟨P⟩; exact congrArg (Quotient.mk _) P.append_nil
  mul_assoc := by rintro ⟨P⟩ ⟨Q⟩ ⟨R⟩; exact congrArg (Quotient.mk _) (P.append_assoc Q R).symm
  inv_mul_cancel := by rintro ⟨P⟩; exact Quotient.sound (Homotopic.reverse_append P)

@[simp] lemma one_def : (1 : DiscreteFundamentalGroup G v₀) = mk Walk.nil := rfl
@[simp] lemma mul_mk (P Q : G.Walk v₀ v₀) : mk P * mk Q = mk (P.append Q) := rfl
@[simp] lemma inv_mk (P : G.Walk v₀ v₀) : (mk P)⁻¹ = mk P.reverse := rfl

end DiscreteFundamentalGroup

/-- The even subgroup $\pi_1^{\mathrm{even}}(G, v_0)$ of `DiscreteFundamentalGroup G v_0`,
comprising homotopy classes of closed walks of even length. -/
def evenDiscreteFundamentalGroup (G : SimpleGraph V) (v₀ : V) :
    Subgroup (DiscreteFundamentalGroup G v₀) where
  carrier := {x | Quotient.lift (fun P : G.Walk v₀ v₀ ↦ Even P.length)
    (fun _ _ (h : Homotopic _ _) ↦ propext h.even_length_iff) x}
  one_mem' := Even.zero
  mul_mem' {a b} ha hb := by
    induction a using DiscreteFundamentalGroup.ind with | _ P =>
    induction b using DiscreteFundamentalGroup.ind with | _ Q =>
    exact (Walk.length_append P Q ▸ ha.add hb : Even (P.append Q).length)
  inv_mem' {a} ha := by
    induction a using DiscreteFundamentalGroup.ind with | _ P =>
    exact (Walk.length_reverse P ▸ ha : Even P.reverse.length)

/-- Definitional characterization of membership in `evenDiscreteFundamentalGroup G v₀`. -/
lemma evenDiscreteFundamentalGroup_def {G : SimpleGraph V} {v₀ : V}
    (x : DiscreteFundamentalGroup G v₀) :
    x ∈ evenDiscreteFundamentalGroup G v₀ ↔
      Quotient.lift (fun P : G.Walk v₀ v₀ ↦ Even P.length)
        (fun _ _ (h : Homotopic _ _) ↦ propext h.even_length_iff) x := Iff.rfl

@[simp] lemma mem_evenDiscreteFundamentalGroup_mk {G : SimpleGraph V} {v₀ : V}
    (P : G.Walk v₀ v₀) :
    DiscreteFundamentalGroup.mk P ∈ evenDiscreteFundamentalGroup G v₀ ↔ Even P.length := by rfl

end DiscreteFundamentalGroup

/-! ### 2. Basepoint Independence -/

section BasepointIndependence

variable {V : Type*} {G : SimpleGraph V}

private def changeBasepointHom {v₀ v₁ : V} (P : G.Walk v₀ v₁) :
    DiscreteFundamentalGroup G v₀ →* DiscreteFundamentalGroup G v₁ where
  toFun := Quotient.lift (fun C ↦ DiscreteFundamentalGroup.mk (P.reverse.append (C.append P)))
    fun _ _ (h : Homotopic _ _) ↦ Quotient.sound ((h.append_right P).append_left P.reverse)
  map_one' := Quotient.sound (Homotopic.reverse_append P)
  map_mul' x y := by
    induction x using DiscreteFundamentalGroup.ind with | _ C₁ =>
    induction y using DiscreteFundamentalGroup.ind with | _ C₂ =>
    refine Quotient.sound ?_
    have hR : P.reverse.append ((C₁.append C₂).append P) =
        P.reverse.append (C₁.append (Walk.nil.append (C₂.append P))) := by
      simp only [← Walk.append_assoc, Walk.nil_append]
    have hL : (P.reverse.append (C₁.append P)).append (P.reverse.append (C₂.append P)) =
        P.reverse.append (C₁.append ((P.append P.reverse).append (C₂.append P))) := by
      simp only [← Walk.append_assoc]
    change Homotopic _ _; rw [hR, hL]
    exact (((Homotopic.append_reverse P).symm.append_right (C₂.append P)).append_left
      C₁).append_left P.reverse

/-- Basepoint-change isomorphism $\pi_1(G, v_0) \simeq* \pi_1(G, v_1)$ induced by a walk
`P : G.Walk v₀ v₁`, mapping `[C]` to `[P⁻¹ * C * P]`. -/
def discreteFundamentalGroupChangeBasepoint {v₀ v₁ : V} (P : G.Walk v₀ v₁) :
    DiscreteFundamentalGroup G v₀ ≃* DiscreteFundamentalGroup G v₁ where
  toFun := changeBasepointHom P
  invFun := changeBasepointHom P.reverse
  left_inv x := by
    induction x using DiscreteFundamentalGroup.ind with | _ C =>
    refine DiscreteFundamentalGroup.mk_eq_mk_iff.mpr ?_
    have hL : P.reverse.reverse.append ((P.reverse.append (C.append P)).append P.reverse) =
        (P.append P.reverse).append (C.append (P.append P.reverse)) := by
      simp only [Walk.reverse_reverse, ← Walk.append_assoc]
    rw [hL]
    simpa only [Walk.nil_append, Walk.append_nil] using (Homotopic.append_reverse P).append
      ((Homotopic.refl C).append (Homotopic.append_reverse P))
  right_inv x := by
    induction x using DiscreteFundamentalGroup.ind with | _ C =>
    refine DiscreteFundamentalGroup.mk_eq_mk_iff.mpr ?_
    have hL : P.reverse.append ((P.reverse.reverse.append (C.append P.reverse)).append P) =
        (P.reverse.append P).append (C.append (P.reverse.append P)) := by
      simp only [Walk.reverse_reverse, ← Walk.append_assoc]
    rw [hL]
    simpa only [Walk.nil_append, Walk.append_nil] using (Homotopic.reverse_append P).append
      ((Homotopic.refl C).append (Homotopic.reverse_append P))
  map_mul' := (changeBasepointHom P).map_mul

@[simp] lemma discreteFundamentalGroupChangeBasepoint_mk {v₀ v₁ : V} (P : G.Walk v₀ v₁)
    (C : G.Walk v₀ v₀) :
    discreteFundamentalGroupChangeBasepoint P (DiscreteFundamentalGroup.mk C) =
      DiscreteFundamentalGroup.mk (P.reverse.append (C.append P)) := by rfl

lemma discreteFundamentalGroupChangeBasepoint_symm {v₀ v₁ : V} (P : G.Walk v₀ v₁) :
    (discreteFundamentalGroupChangeBasepoint P).symm =
      discreteFundamentalGroupChangeBasepoint P.reverse := by ext x; rfl

/-- Basepoint change preserves and reflects membership in the even subgroup. -/
theorem mem_evenDiscreteFundamentalGroup_changeBasepoint_iff {v₀ v₁ : V} (P : G.Walk v₀ v₁)
    (x : DiscreteFundamentalGroup G v₀) :
    x ∈ evenDiscreteFundamentalGroup G v₀ ↔
      discreteFundamentalGroupChangeBasepoint P x ∈ evenDiscreteFundamentalGroup G v₁ := by
  induction x using DiscreteFundamentalGroup.ind with | _ C =>
  simp only [discreteFundamentalGroupChangeBasepoint_mk, mem_evenDiscreteFundamentalGroup_mk,
    Walk.length_append, Walk.length_reverse]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨P.length + k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k - P.length, by omega⟩⟩

/-- Basepoint change maps `evenDiscreteFundamentalGroup G v₀` onto
`evenDiscreteFundamentalGroup G v₁`. -/
theorem map_evenDiscreteFundamentalGroup_changeBasepoint {v₀ v₁ : V} (P : G.Walk v₀ v₁) :
    Subgroup.map (discreteFundamentalGroupChangeBasepoint P).toMonoidHom
        (evenDiscreteFundamentalGroup G v₀) =
      evenDiscreteFundamentalGroup G v₁ := by
  ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦
      hxy ▸ (mem_evenDiscreteFundamentalGroup_changeBasepoint_iff P x).mp hx,
    fun hy ↦ ⟨(discreteFundamentalGroupChangeBasepoint P).symm y,
      (mem_evenDiscreteFundamentalGroup_changeBasepoint_iff P _).mpr (by simpa using hy),
      (discreteFundamentalGroupChangeBasepoint P).apply_symm_apply y⟩⟩

/-- Restricted basepoint-change isomorphism $\pi_1^{\mathrm{even}}(G, v_0) \simeq*
\pi_1^{\mathrm{even}}(G, v_1)$ induced by a walk `P : G.Walk v₀ v₁`. -/
def evenDiscreteFundamentalGroupChangeBasepoint {v₀ v₁ : V} (P : G.Walk v₀ v₁) :
    evenDiscreteFundamentalGroup G v₀ ≃* evenDiscreteFundamentalGroup G v₁ where
  toFun x := ⟨discreteFundamentalGroupChangeBasepoint P x.1,
    (mem_evenDiscreteFundamentalGroup_changeBasepoint_iff P x.1).mp x.2⟩
  invFun y := ⟨(discreteFundamentalGroupChangeBasepoint P).symm y.1, by
    rw [mem_evenDiscreteFundamentalGroup_changeBasepoint_iff P,
      (discreteFundamentalGroupChangeBasepoint P).apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext ((discreteFundamentalGroupChangeBasepoint P).left_inv x.1)
  right_inv y := Subtype.ext ((discreteFundamentalGroupChangeBasepoint P).right_inv y.1)
  map_mul' x₁ x₂ := Subtype.ext (map_mul (discreteFundamentalGroupChangeBasepoint P) x₁.1 x₂.1)

@[simp] lemma evenDiscreteFundamentalGroupChangeBasepoint_apply {v₀ v₁ : V} (P : G.Walk v₀ v₁)
    (x : evenDiscreteFundamentalGroup G v₀) :
    (evenDiscreteFundamentalGroupChangeBasepoint P x : DiscreteFundamentalGroup G v₁) =
      discreteFundamentalGroupChangeBasepoint P x.1 := by rfl

/-- If `G` is connected, any two vertices `v₀` and `v₁` have isomorphic discrete fundamental
groups via an isomorphism mapping $\pi_1^{\mathrm{even}}(G, v_0)$ onto
$\pi_1^{\mathrm{even}}(G, v_1)$. -/
theorem discreteFundamentalGroup_equiv_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) (v₀ v₁ : V) :
    ∃ e : DiscreteFundamentalGroup G v₀ ≃* DiscreteFundamentalGroup G v₁,
      Subgroup.map e.toMonoidHom (evenDiscreteFundamentalGroup G v₀) =
        evenDiscreteFundamentalGroup G v₁ :=
  let ⟨P⟩ := hconn v₀ v₁
  ⟨discreteFundamentalGroupChangeBasepoint P, map_evenDiscreteFundamentalGroup_changeBasepoint P⟩

/-- If `G` is connected, $\pi_1^{\mathrm{even}}(G, v_0)$ and $\pi_1^{\mathrm{even}}(G, v_1)$ are
isomorphic for all vertices `v₀` and `v₁`. -/
theorem evenDiscreteFundamentalGroup_equiv_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) (v₀ v₁ : V) :
    Nonempty (evenDiscreteFundamentalGroup G v₀ ≃* evenDiscreteFundamentalGroup G v₁) :=
  let ⟨P⟩ := hconn v₀ v₁
  ⟨evenDiscreteFundamentalGroupChangeBasepoint P⟩

end BasepointIndependence

/-! ### 3. Discrete Simple Connectedness Criterion -/

section DiscreteSimpleConnectedness

variable {V : Type*} {G : SimpleGraph V}

/-- A connected graph `G` is simply connected if and only if $\pi_1^{\mathrm{even}}(G, v_0)$
is trivial at a fixed basepoint `v₀`. -/
theorem isSimplyConnected_iff_subsingleton_evenDiscreteFundamentalGroup_at
    (hconn : G.Connected) (v₀ : V) :
    IsSimplyConnected G ↔ Subsingleton (evenDiscreteFundamentalGroup G v₀) := by
  constructor
  · intro hG
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    induction x using DiscreteFundamentalGroup.ind with | _ P =>
    induction y using DiscreteFundamentalGroup.ind with | _ Q =>
    rw [mem_evenDiscreteFundamentalGroup_mk] at hx hy
    exact Quotient.sound (hG.homotopic_of_length_mod_two_eq
      (by rw [Nat.even_iff.mp hx, Nat.even_iff.mp hy]))
  · intro hsub
    refine ⟨hconn, fun {u v} P P' hmod ↦ ?_⟩
    obtain ⟨R⟩ := hconn v₀ u
    let C : G.Walk v₀ v₀ := R.append (P.append (P'.reverse.append R.reverse))
    have hCeven : Even C.length := by
      obtain ⟨k, hk⟩ := Nat.even_iff.mpr (show (P.length + P'.length) % 2 = 0 by omega)
      exact ⟨R.length + k, by simp only [C, Walk.length_append, Walk.length_reverse]; omega⟩
    have hCnil : Homotopic C Walk.nil := DiscreteFundamentalGroup.mk_eq_mk_iff.mp <|
      congrArg Subtype.val (@Subsingleton.elim _ hsub
        ⟨DiscreteFundamentalGroup.mk C, (mem_evenDiscreteFundamentalGroup_mk C).mpr hCeven⟩ 1)
    have h1 : Homotopic (P.append P'.reverse) (R.reverse.append (C.append R)) := by
      have hassoc : R.reverse.append (C.append R) =
          (R.reverse.append R).append (P.append (P'.reverse.append (R.reverse.append R))) := by
        simp only [C, Walk.append_assoc]
      rw [hassoc]; simpa only [Walk.nil_append, Walk.append_nil] using
        ((Homotopic.reverse_append R).symm).append ((Homotopic.refl P).append
          ((Homotopic.refl P'.reverse).append (Homotopic.reverse_append R).symm))
    have h2 : Homotopic (R.reverse.append (C.append R)) Walk.nil := by
      refine Homotopic.trans ?_ (Homotopic.reverse_append R)
      simpa only [Walk.nil_append] using (hCnil.append_right R).append_left R.reverse
    have hP : Homotopic P ((P.append P'.reverse).append P') := by
      rw [← Walk.append_assoc]
      simpa only [Walk.append_nil] using ((Homotopic.reverse_append P').symm).append_left P
    exact hP.trans (by simpa only [Walk.nil_append] using (h1.trans h2).append_right P')

/-- A connected graph `G` is simply connected if and only if $\pi_1^{\mathrm{even}}(G, v_0)$
is trivial for every basepoint `v₀`. -/
theorem isSimplyConnected_iff_subsingleton_evenDiscreteFundamentalGroup (hconn : G.Connected) :
    IsSimplyConnected G ↔ ∀ v₀ : V, Subsingleton (evenDiscreteFundamentalGroup G v₀) :=
  ⟨fun hG v₀ ↦
      (isSimplyConnected_iff_subsingleton_evenDiscreteFundamentalGroup_at hconn v₀).mp hG,
    fun hall ↦ let ⟨v₀⟩ := hconn.nonempty
      (isSimplyConnected_iff_subsingleton_evenDiscreteFundamentalGroup_at hconn v₀).mpr (hall v₀)⟩

/-- A connected graph `G` is simply connected if and only if $\pi_1^{\mathrm{even}}(G, v_0)$
is trivial at some basepoint `v₀`. -/
theorem isSimplyConnected_iff_exists_subsingleton_evenDiscreteFundamentalGroup
    (hconn : G.Connected) :
    IsSimplyConnected G ↔ ∃ v₀ : V, Subsingleton (evenDiscreteFundamentalGroup G v₀) :=
  ⟨fun hG ↦ let ⟨v₀⟩ := hconn.nonempty
      ⟨v₀, (isSimplyConnected_iff_subsingleton_evenDiscreteFundamentalGroup_at hconn v₀).mp hG⟩,
    fun ⟨v₀, hv₀⟩ ↦
      (isSimplyConnected_iff_subsingleton_evenDiscreteFundamentalGroup_at hconn v₀).mpr hv₀⟩

end DiscreteSimpleConnectedness

/-! ### 4. Neighborhood Complex Isomorphism
$\pi_1(|\mathcal{N}(G)|) \simeq \pi_1^{\mathrm{even}}(G)$ -/

section NeighborhoodComplexIsomorphism

variable {V : Type*}

lemma even_length_of_cons_cons {G : SimpleGraph V} {u w z v : V}
    {h₁ : G.Adj u w} {h₂ : G.Adj w z} {P : G.Walk z v}
    (hP : Even (Walk.cons h₁ (Walk.cons h₂ P)).length) : Even P.length := by
  obtain ⟨k, hk⟩ := hP; exact ⟨k - 1, by simp only [Walk.length_cons] at hk; omega⟩

lemma even_length_append {G : SimpleGraph V} {u v w : V} {P : G.Walk u v} {Q : G.Walk v w}
    (hP : Even P.length) (hQ : Even Q.length) : Even (P.append Q).length :=
  Walk.length_append P Q ▸ hP.add hQ

/-- The map $\phi$ sending an even walk $v_0 v_1 v_2 \cdots v_{2k}$ in `G` to the simplicial
edge path $v_0 v_2 \cdots v_{2k}$ in `neighborhoodComplex G hG`. -/
def evenWalkToEdgePath {G : SimpleGraph V} (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∀ {u v : V} (P : G.Walk u v), Even P.length → EdgePath (neighborhoodComplex G hG) u v
  | _, _, .nil, _ => EdgePath.nil
  | _, _, .cons _ .nil, hP => False.elim (by simp at hP)
  | _, _, .cons h₁ (.cons h₂ P), hP =>
    EdgePath.cons (exists_mem_neighborhoodComplex_pair_iff.mpr ⟨_, h₁, h₂.symm⟩)
      (evenWalkToEdgePath hG P (even_length_of_cons_cons hP))

@[simp] lemma evenWalkToEdgePath_nil {G : SimpleGraph V} (hG : ∀ v : V, ∃ w : V, G.Adj v w)
    {u : V} (hP : Even (Walk.nil : G.Walk u u).length) :
    evenWalkToEdgePath hG Walk.nil hP = EdgePath.nil := by rfl

@[simp] lemma evenWalkToEdgePath_cons_cons {G : SimpleGraph V} (hG : ∀ v : V, ∃ w : V, G.Adj v w)
    {u w z v : V} (h₁ : G.Adj u w) (h₂ : G.Adj w z) (P : G.Walk z v)
    (hP : Even (Walk.cons h₁ (Walk.cons h₂ P)).length) :
    evenWalkToEdgePath hG (Walk.cons h₁ (Walk.cons h₂ P)) hP =
      EdgePath.cons (exists_mem_neighborhoodComplex_pair_iff.mpr ⟨w, h₁, h₂.symm⟩)
        (evenWalkToEdgePath hG P (even_length_of_cons_cons hP)) := by rfl

lemma evenWalkToEdgePath_append {G : SimpleGraph V} (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∀ {u v w : V} (P : G.Walk u v) (Q : G.Walk v w) (hP : Even P.length) (hQ : Even Q.length),
      evenWalkToEdgePath hG (P.append Q) (even_length_append hP hQ) =
        (evenWalkToEdgePath hG P hP).append (evenWalkToEdgePath hG Q hQ)
  | _, _, _, .nil, _, _, _ => by rfl
  | _, _, _, .cons _ .nil, _, hP, _ => False.elim (by simp at hP)
  | _, _, _, .cons h₁ (.cons h₂ P), Q, hP, hQ => by
    simp only [Walk.cons_append, evenWalkToEdgePath_cons_cons, EdgePath.cons_append]
    exact congrArg (EdgePath.cons _)
      (evenWalkToEdgePath_append hG P Q (even_length_of_cons_cons hP) hQ)

lemma evenWalkToEdgePath_spur {G : SimpleGraph V} (hG : ∀ v : V, ∃ w : V, G.Adj v w)
    {x w : V} (hw : G.Adj x w) (h : Even (Walk.cons hw (Walk.cons hw.symm Walk.nil)).length) :
    evenWalkToEdgePath hG (Walk.cons hw (Walk.cons hw.symm Walk.nil)) h =
      EdgePath.cons (inSameSimplex_refl (neighborhoodComplex G hG) x) EdgePath.nil := by rfl

/-- Surjectivity of $\phi$: every simplicial edge path in `neighborhoodComplex G hG` is the image
of an even-length walk in `G`. -/
theorem exists_evenWalk_of_edgePath {G : SimpleGraph V} (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∀ {u v : V} (Q : EdgePath (neighborhoodComplex G hG) u v),
      ∃ (P : G.Walk u v) (hP : Even P.length), evenWalkToEdgePath hG P hP = Q
  | _, _, .nil => ⟨.nil, Even.zero, by rfl⟩
  | _, _, .cons hab Q => by
    obtain ⟨w, haw, hbw⟩ := exists_mem_neighborhoodComplex_pair_iff.mp hab
    obtain ⟨P, hP, rfl⟩ := exists_evenWalk_of_edgePath hG Q
    exact ⟨Walk.cons haw (Walk.cons hbw.symm P),
      let ⟨k, hk⟩ := hP; ⟨k + 1, by simp only [Walk.length_cons, hk]; omega⟩, by rfl⟩

private lemma edgePath_cons_eq_cons {X : AbstractSimplicialComplex V} {u v₁ v₂ w : V}
    {h₁ : ∃ σ ∈ X, u ∈ σ ∧ v₁ ∈ σ} {P₁ : EdgePath X v₁ w}
    {h₂ : ∃ σ ∈ X, u ∈ σ ∧ v₂ ∈ σ} {P₂ : EdgePath X v₂ w}
    (heq : EdgePath.cons h₁ P₁ = EdgePath.cons h₂ P₂) :
    ∃ hv : v₁ = v₂, hv ▸ P₁ = P₂ := by
  cases heq; exact ⟨rfl, rfl⟩

/-- Any two even walks with the same image under `evenWalkToEdgePath` are homotopic (by a sequence
of `(Sub)` steps). -/
theorem homotopic_of_evenWalkToEdgePath_eq {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∀ {u v : V} (P : G.Walk u v) (hP : Even P.length)
      {P' : G.Walk u v} (hP' : Even P'.length),
      evenWalkToEdgePath hG P hP = evenWalkToEdgePath hG P' hP' → Homotopic P P'
  | _, _, .nil, _, P', hP', heq => by
    cases P' with
    | nil => exact Homotopic.refl _
    | cons _ P'' => cases P'' with
      | nil => exact False.elim (by simp at hP')
      | cons _ _ => simp at heq
  | _, _, .cons _ .nil, hP, _, _, _ => False.elim (by simp at hP)
  | _, _, .cons h₁ (.cons h₂ P₁), hP, P', hP', heq => by
    cases P' with
    | nil => simp at heq
    | cons h₁' P'' => cases P'' with
      | nil => exact False.elim (by simp at hP')
      | cons h₂' P₁' =>
        simp only [evenWalkToEdgePath_cons_cons] at heq
        obtain ⟨rfl, htail⟩ := edgePath_cons_eq_cons heq
        have ih := homotopic_of_evenWalkToEdgePath_eq hG P₁ (even_length_of_cons_cons hP)
          (even_length_of_cons_cons hP') htail
        exact (HomotopicStep.sub .nil P₁ h₁ h₂ h₁' h₂').to_homotopic.trans
          ((ih.cons h₂').cons h₁')

private lemma edgePathEquiv_evenWalkToEdgePath_of_ins {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∀ {u v x w : V} (P₁ : G.Walk u x) (P₂ : G.Walk x v) (hw : G.Adj x w)
      (hP : Even (P₁.append P₂).length)
      (hP' : Even (P₁.append ((Walk.cons hw (Walk.cons hw.symm Walk.nil)).append P₂)).length),
      EdgePathEquiv (evenWalkToEdgePath hG (P₁.append P₂) hP)
        (evenWalkToEdgePath hG
          (P₁.append ((Walk.cons hw (Walk.cons hw.symm Walk.nil)).append P₂)) hP')
  | _, _, _, _, .nil, P₂, hw, hP, _ => by
    simpa only [Walk.nil_append, Walk.cons_append, evenWalkToEdgePath_cons_cons,
      EdgePath.nil_append] using
      EdgePathEquiv.of_step (EdgePathStep.ins1 EdgePath.nil (evenWalkToEdgePath hG P₂ hP))
  | u, _, x, w, .cons ha .nil, P₂, hw, hP, _ => by
    cases P₂ with
    | nil => exact False.elim (by simp at hP)
    | @cons _ z _ hb P₂' =>
      have hP₂' : Even P₂'.length := by
        simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at hP
        obtain ⟨k, hk⟩ := hP; exact ⟨k - 1, by omega⟩
      have htri : ∃ σ ∈ neighborhoodComplex G hG, u ∈ σ ∧ w ∈ σ ∧ z ∈ σ :=
        exists_mem_neighborhoodComplex_triple_iff.mpr ⟨x, ha, hw.symm, hb.symm⟩
      simpa only [Walk.cons_append, Walk.nil_append, evenWalkToEdgePath_cons_cons,
        EdgePath.nil_append] using
        EdgePathEquiv.of_step (EdgePathStep.ins2 EdgePath.nil
          (evenWalkToEdgePath hG P₂' hP₂') htri)
  | _, _, _, _, .cons ha (.cons hb P₁), P₂, hw, hP, hP' => by
    simpa only [Walk.cons_append, evenWalkToEdgePath_cons_cons, EdgePath.single_append] using
      EdgePathEquiv.append_left
        (EdgePath.single (exists_mem_neighborhoodComplex_pair_iff.mpr ⟨_, ha, hb.symm⟩))
        (edgePathEquiv_evenWalkToEdgePath_of_ins hG P₁ P₂ hw
          (even_length_of_cons_cons hP) (even_length_of_cons_cons hP'))

private lemma edgePathEquiv_evenWalkToEdgePath_of_sub {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∀ {u v x y y' z : V} (P₁ : G.Walk u x) (P₂ : G.Walk z v)
      (h₁ : G.Adj x y) (h₂ : G.Adj y z) (h₁' : G.Adj x y') (h₂' : G.Adj y' z)
      (hP : Even (P₁.append ((Walk.cons h₁ (Walk.cons h₂ Walk.nil)).append P₂)).length)
      (hP' : Even (P₁.append ((Walk.cons h₁' (Walk.cons h₂' Walk.nil)).append P₂)).length),
      EdgePathEquiv
        (evenWalkToEdgePath hG (P₁.append ((Walk.cons h₁ (Walk.cons h₂ Walk.nil)).append P₂)) hP)
        (evenWalkToEdgePath hG
          (P₁.append ((Walk.cons h₁' (Walk.cons h₂' Walk.nil)).append P₂)) hP')
  | _, _, _, _, _, _, .nil, _, _, _, _, _, _, _ => EdgePathEquiv.refl _
  | u, _, x, y, y', z, .cons ha .nil, P₂, h₁, h₂, h₁', h₂', hP, _ => by
    cases P₂ with
    | nil =>
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at hP
      exact absurd hP (by decide)
    | @cons _ w _ hb P₂' =>
      have hP₂' : Even P₂'.length := by
        simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at hP
        obtain ⟨k, hk⟩ := hP; exact ⟨k - 2, by omega⟩
      have htri₁ : ∃ σ ∈ neighborhoodComplex G hG, u ∈ σ ∧ y' ∈ σ ∧ y ∈ σ :=
        exists_mem_neighborhoodComplex_triple_iff.mpr ⟨x, ha, h₁'.symm, h₁.symm⟩
      have htri₂ : ∃ σ ∈ neighborhoodComplex G hG, y' ∈ σ ∧ y ∈ σ ∧ w ∈ σ :=
        exists_mem_neighborhoodComplex_triple_iff.mpr ⟨z, h₂', h₂, hb.symm⟩
      have s₁ := EdgePathEquiv.of_step (EdgePathStep.ins2 EdgePath.nil
        (EdgePath.cons (inSameSimplex_snd_trd htri₂) (evenWalkToEdgePath hG P₂' hP₂')) htri₁)
      have s₂ := EdgePathEquiv.of_step (EdgePathStep.del2
        (EdgePath.single (inSameSimplex_fst_snd htri₁)) (evenWalkToEdgePath hG P₂' hP₂') htri₂)
      simpa only [Walk.cons_append, Walk.nil_append, evenWalkToEdgePath_cons_cons,
        EdgePath.nil_append, EdgePath.single_append] using s₁.trans s₂
  | _, _, _, _, _, _, .cons ha (.cons hb P₁), P₂, h₁, h₂, h₁', h₂', hP, hP' => by
    simpa only [Walk.cons_append, evenWalkToEdgePath_cons_cons, EdgePath.single_append] using
      EdgePathEquiv.append_left
        (EdgePath.single (exists_mem_neighborhoodComplex_pair_iff.mpr ⟨_, ha, hb.symm⟩))
        (edgePathEquiv_evenWalkToEdgePath_of_sub hG P₁ P₂ h₁ h₂ h₁' h₂'
          (even_length_of_cons_cons hP) (even_length_of_cons_cons hP'))

/-- A single `HomotopicStep` between even walks induces an `EdgePathEquiv` between their
images under `evenWalkToEdgePath`. -/
theorem edgePathEquiv_evenWalkToEdgePath_of_step {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) {u v : V} {P P' : G.Walk u v}
    (hstep : HomotopicStep P P') (hP : Even P.length) (hP' : Even P'.length) :
    EdgePathEquiv (evenWalkToEdgePath hG P hP) (evenWalkToEdgePath hG P' hP') := by
  cases hstep with
  | sub P₁ P₂ h₁ h₂ h₁' h₂' =>
    exact edgePathEquiv_evenWalkToEdgePath_of_sub hG P₁ P₂ h₁ h₂ h₁' h₂' hP hP'
  | ins P₁ P₂ hw => exact edgePathEquiv_evenWalkToEdgePath_of_ins hG P₁ P₂ hw hP hP'
  | del P₁ P₂ hw => exact (edgePathEquiv_evenWalkToEdgePath_of_ins hG P₁ P₂ hw hP' hP).symm

/-- Homotopic even walks map to equivalent simplicial edge paths in `neighborhoodComplex G hG`. -/
theorem edgePathEquiv_evenWalkToEdgePath_of_homotopic {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) {u v : V} {P P' : G.Walk u v}
    (h : Homotopic P P') (hP : Even P.length) (hP' : Even P'.length) :
    EdgePathEquiv (evenWalkToEdgePath hG P hP) (evenWalkToEdgePath hG P' hP') := by
  induction h with
  | refl => exact EdgePathEquiv.refl _
  | @tail Q₁ Q₂ _ hstep ih =>
    have hQ₁ : Even Q₁.length := hstep.symm.to_homotopic.even_length_iff.mp hP'
    exact (ih hQ₁).trans (edgePathEquiv_evenWalkToEdgePath_of_step hG hstep hQ₁ hP')

/-- Injectivity of $\overline{\phi}$: if two even walks map to equivalent simplicial edge paths
in `neighborhoodComplex G hG`, then the walks are homotopic in `G`. -/
theorem homotopic_of_edgePathEquiv {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) {u v : V} {P P' : G.Walk u v}
    (hP : Even P.length) (hP' : Even P'.length)
    (heq : EdgePathEquiv (evenWalkToEdgePath hG P hP) (evenWalkToEdgePath hG P' hP')) :
    Homotopic P P' := by
  let R (A B : EdgePath (neighborhoodComplex G hG) u v) : Prop :=
    ∀ {W₁ : G.Walk u v} (hW₁ : Even W₁.length), evenWalkToEdgePath hG W₁ hW₁ = A →
      ∀ {W₂ : G.Walk u v} (hW₂ : Even W₂.length), evenWalkToEdgePath hG W₂ hW₂ = B →
        Homotopic W₁ W₂
  have hR : R (evenWalkToEdgePath hG P hP) (evenWalkToEdgePath hG P' hP') := by
    refine EdgePathEquiv.ind_ins (R := R) ?_ ?_ ?_ ?_ ?_ heq
    · intro _ _ hW₁ hA₁ _ hW₂ hA₂
      exact homotopic_of_evenWalkToEdgePath_eq hG _ hW₁ hW₂ (hA₁.trans hA₂.symm)
    · intro _ _ h _ hW₂ hB _ hW₁ hA; exact (h hW₁ hA hW₂ hB).symm
    · intro _ B _ h₁ h₂ _ hW₁ hA _ hW₂ hC
      obtain ⟨Q, hQ, hQB⟩ := exists_evenWalk_of_edgePath hG B
      exact (h₁ hW₁ hA hQ hQB).trans (h₂ hQ hQB hW₂ hC)
    · intro x A₁ A₂ W₁ hW₁ hA₁₂ W₂ hW₂ hAins
      obtain ⟨P₁, hP₁, rfl⟩ := exists_evenWalk_of_edgePath hG A₁
      obtain ⟨P₂, hP₂, rfl⟩ := exists_evenWalk_of_edgePath hG A₂
      obtain ⟨w, hw⟩ := hG x
      have hspur : Even (Walk.cons hw (Walk.cons hw.symm Walk.nil)).length := ⟨1, rfl⟩
      have hins_len := even_length_append hP₁ (even_length_append hspur hP₂)
      have hins_path : evenWalkToEdgePath hG
          (P₁.append ((Walk.cons hw (Walk.cons hw.symm Walk.nil)).append P₂)) hins_len =
          (evenWalkToEdgePath hG P₁ hP₁).append (EdgePath.cons
            (inSameSimplex_refl (neighborhoodComplex G hG) x)
            (evenWalkToEdgePath hG P₂ hP₂)) := by
        rw [evenWalkToEdgePath_append hG P₁ _ hP₁ (even_length_append hspur hP₂),
          evenWalkToEdgePath_append hG _ P₂ hspur hP₂, evenWalkToEdgePath_spur hG hw hspur]; rfl
      refine (homotopic_of_evenWalkToEdgePath_eq hG W₁ hW₁ (even_length_append hP₁ hP₂)
        (hA₁₂.trans (evenWalkToEdgePath_append hG P₁ P₂ hP₁ hP₂).symm)).trans
        ((HomotopicStep.ins P₁ P₂ hw).to_homotopic.trans
          (homotopic_of_evenWalkToEdgePath_eq hG _ hins_len hW₂ (hins_path.trans hAins.symm)))
    · intro x y z A₁ A₂ h W₁ hW₁ hA₁₂ W₂ hW₂ hAins
      obtain ⟨P₁, hP₁, rfl⟩ := exists_evenWalk_of_edgePath hG A₁
      obtain ⟨P₂, hP₂, rfl⟩ := exists_evenWalk_of_edgePath hG A₂
      obtain ⟨w, hxw, hyw, hzw⟩ := exists_mem_neighborhoodComplex_triple_iff.mp h
      let M₁ : G.Walk x z := Walk.cons hxw (Walk.cons hzw.symm Walk.nil)
      let M₂ : G.Walk x z :=
        Walk.cons hxw (Walk.cons hyw.symm (Walk.cons hyw (Walk.cons hzw.symm Walk.nil)))
      have hM₁ : Even M₁.length := ⟨1, rfl⟩; have hM₂ : Even M₂.length := ⟨2, rfl⟩
      have hW₁_eq : Homotopic W₁ (P₁.append (M₁.append P₂)) :=
        homotopic_of_evenWalkToEdgePath_eq hG W₁ hW₁
          (even_length_append hP₁ (even_length_append hM₁ hP₂)) <| by
          rw [evenWalkToEdgePath_append hG P₁ _ hP₁ (even_length_append hM₁ hP₂),
            evenWalkToEdgePath_append hG M₁ P₂ hM₁ hP₂]; exact hA₁₂
      have hm₁ : P₁.append (M₁.append P₂) = (P₁.append (Walk.cons hxw Walk.nil)).append
          ((Walk.cons hzw.symm Walk.nil).append P₂) := by
        simp only [M₁, ← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      have hm₂ : P₁.append (M₂.append P₂) = (P₁.append (Walk.cons hxw Walk.nil)).append
          ((Walk.cons hyw.symm (Walk.cons hyw Walk.nil)).append
            ((Walk.cons hzw.symm Walk.nil).append P₂)) := by
        simp only [M₂, ← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      have hmid : Homotopic (P₁.append (M₁.append P₂)) (P₁.append (M₂.append P₂)) := by
        rw [hm₁, hm₂]; exact (HomotopicStep.ins (P₁.append (Walk.cons hxw Walk.nil))
          ((Walk.cons hzw.symm Walk.nil).append P₂) hyw.symm).to_homotopic
      have hW₂_eq : Homotopic (P₁.append (M₂.append P₂)) W₂ :=
        homotopic_of_evenWalkToEdgePath_eq hG (P₁.append (M₂.append P₂))
          (even_length_append hP₁ (even_length_append hM₂ hP₂)) hW₂ <| by
          rw [evenWalkToEdgePath_append hG P₁ _ hP₁ (even_length_append hM₂ hP₂),
            evenWalkToEdgePath_append hG M₂ P₂ hM₂ hP₂]; exact hAins.symm
      exact hW₁_eq.trans (hmid.trans hW₂_eq)
  exact hR hP rfl hP' rfl

private noncomputable def evenWalkToEdgePathLift {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) (v₀ : V) :
    DiscreteFundamentalGroup G v₀ → EdgePathGroup (neighborhoodComplex G hG) v₀ :=
  Quotient.lift (fun P ↦ by
      classical
      exact if hP : Even P.length then EdgePathGroup.mk (evenWalkToEdgePath hG P hP) else 1)
    (fun P P' h ↦ by
      classical
      change Homotopic P P' at h
      by_cases hP : Even P.length
      · have hP' : Even P'.length := h.even_length_iff.mp hP
        simp only [hP, hP', ↓reduceDIte]
        exact Quotient.sound (edgePathEquiv_evenWalkToEdgePath_of_homotopic hG h hP hP')
      · have hP' : ¬ Even P'.length := mt h.even_length_iff.mpr hP
        simp only [hP, hP', ↓reduceDIte])

private lemma evenWalkToEdgePathLift_mk {G : SimpleGraph V} (hG : ∀ v : V, ∃ w : V, G.Adj v w)
    {v₀ : V} (P : G.Walk v₀ v₀) (hP : Even P.length) :
    evenWalkToEdgePathLift hG v₀ (DiscreteFundamentalGroup.mk P) =
      EdgePathGroup.mk (evenWalkToEdgePath hG P hP) := by
  classical
  dsimp only [evenWalkToEdgePathLift]
  simp only [Quotient.lift_mk, hP, ↓reduceDIte]

private noncomputable def edgePathToEvenWalkLift {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) (v₀ : V) :
    EdgePathGroup (neighborhoodComplex G hG) v₀ → evenDiscreteFundamentalGroup G v₀ :=
  Quotient.lift (fun Q ↦
      ⟨DiscreteFundamentalGroup.mk (exists_evenWalk_of_edgePath hG Q).choose,
        (mem_evenDiscreteFundamentalGroup_mk _).mpr
          (exists_evenWalk_of_edgePath hG Q).choose_spec.1⟩)
    (fun Q Q' hQ ↦ by
      have hQ' : EdgePathEquiv Q Q' := (edgePathSetoid_rel _ _).mp hQ
      have h1 := (exists_evenWalk_of_edgePath hG Q).choose_spec
      have h2 := (exists_evenWalk_of_edgePath hG Q').choose_spec
      exact Subtype.ext <| DiscreteFundamentalGroup.mk_eq_mk_iff.mpr <|
        homotopic_of_edgePathEquiv hG h1.1 h2.1 (by rw [h1.2, h2.2]; exact hQ'))

/-- Explicit group isomorphism $\pi_1^{\mathrm{even}}(G, v_0) \simeq* \mathcal{E}(\mathcal{N}(G),
v_0)$ between the even discrete fundamental group of `G` and the simplicial edge-path group of
Lovász's neighborhood complex $\mathcal{N}(G)$. -/
noncomputable def evenDiscreteFundamentalGroupMulEquivEdgePathGroup {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) (v₀ : V) :
    evenDiscreteFundamentalGroup G v₀ ≃* EdgePathGroup (neighborhoodComplex G hG) v₀ where
  toFun x := evenWalkToEdgePathLift hG v₀ x.1
  invFun := edgePathToEvenWalkLift hG v₀
  left_inv x := by
    rcases x with ⟨x, hx⟩
    induction x using DiscreteFundamentalGroup.ind with | _ P =>
    rw [mem_evenDiscreteFundamentalGroup_mk] at hx
    refine Subtype.ext ?_; dsimp only
    rw [evenWalkToEdgePathLift_mk hG P hx]
    exact DiscreteFundamentalGroup.mk_eq_mk_iff.mpr <| homotopic_of_evenWalkToEdgePath_eq
      hG _ _ hx (exists_evenWalk_of_edgePath hG (evenWalkToEdgePath hG P hx)).choose_spec.2
  right_inv y := by
    induction y using Quotient.ind with | _ Q =>
    have hP := (exists_evenWalk_of_edgePath hG Q).choose_spec
    dsimp only [edgePathToEvenWalkLift]
    exact (evenWalkToEdgePathLift_mk hG _ hP.1).trans (congrArg EdgePathGroup.mk hP.2)
  map_mul' x y := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    induction x using DiscreteFundamentalGroup.ind with | _ P =>
    induction y using DiscreteFundamentalGroup.ind with | _ Q =>
    rw [mem_evenDiscreteFundamentalGroup_mk] at hx hy
    have hPQ := even_length_append hx hy
    change evenWalkToEdgePathLift hG v₀ (DiscreteFundamentalGroup.mk (P.append Q)) =
      evenWalkToEdgePathLift hG v₀ (DiscreteFundamentalGroup.mk P) *
        evenWalkToEdgePathLift hG v₀ (DiscreteFundamentalGroup.mk Q)
    rw [evenWalkToEdgePathLift_mk hG (P.append Q) hPQ, evenWalkToEdgePathLift_mk hG P hx,
      evenWalkToEdgePathLift_mk hG Q hy, evenWalkToEdgePath_append hG P Q hx hy]; rfl

@[simp]
lemma evenDiscreteFundamentalGroupMulEquivEdgePathGroup_mk {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) {v₀ : V} (P : G.Walk v₀ v₀) (hP : Even P.length) :
    evenDiscreteFundamentalGroupMulEquivEdgePathGroup hG v₀
        ⟨DiscreteFundamentalGroup.mk P, (mem_evenDiscreteFundamentalGroup_mk P).mpr hP⟩ =
      EdgePathGroup.mk (evenWalkToEdgePath hG P hP) :=
  evenWalkToEdgePathLift_mk hG P hP

private noncomputable def homeomorphFundamentalGroupMulEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x₀ : X) :
    FundamentalGroup X x₀ ≃* FundamentalGroup Y (e x₀) where
  toFun := FundamentalGroup.map ⟨e, e.continuous⟩ x₀
  invFun := FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x₀)
  left_inv g := by
    ext : 1; rw [FundamentalGroup.mapOfEq_apply]
    change (_root_.Path.Homotopic.Quotient.map (g.asHom.map ⟨e, e.continuous⟩)
        ⟨e.symm, e.symm.continuous⟩).cast
        (e.symm_apply_apply x₀).symm (e.symm_apply_apply x₀).symm = g.asHom
    induction g.asHom using _root_.Path.Homotopic.Quotient.ind with | mk γ =>
    rw [← _root_.Path.Homotopic.Quotient.mk_map, ← _root_.Path.Homotopic.Quotient.mk_map,
      ← _root_.Path.Homotopic.Quotient.mk_cast]
    congr 1; ext t; exact e.symm_apply_apply (γ t)
  right_inv g := by
    ext : 1; rw [FundamentalGroup.mapOfEq_apply]
    change _root_.Path.Homotopic.Quotient.map
        ((_root_.Path.Homotopic.Quotient.map g.asHom ⟨e.symm, e.symm.continuous⟩).cast
          (e.symm_apply_apply x₀).symm (e.symm_apply_apply x₀).symm)
        ⟨e, e.continuous⟩ = g.asHom
    induction g.asHom using _root_.Path.Homotopic.Quotient.ind with | mk γ =>
    rw [← _root_.Path.Homotopic.Quotient.mk_map, ← _root_.Path.Homotopic.Quotient.mk_cast,
      ← _root_.Path.Homotopic.Quotient.mk_map]
    congr 1; ext t; exact e.apply_symm_apply (γ t)
  map_mul' := (FundamentalGroup.map ⟨e, e.continuous⟩ x₀).map_mul

/-- Group isomorphism $\pi_1^{\mathrm{even}}(G, v_0) \simeq* \pi_1(|\mathcal{N}(G)|, v_0)$ for
any simple graph `G` without isolated vertices, obtained by composing
`evenDiscreteFundamentalGroupMulEquivEdgePathGroup` with `edgePathGroupMulEquiv`. -/
noncomputable def evenDiscreteFundamentalGroupMulEquivFundamentalGroup {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) (v₀ : V) :
    evenDiscreteFundamentalGroup G v₀ ≃*
      FundamentalGroup (neighborhoodComplex G hG).Realization
        ((neighborhoodComplex G hG).vertex v₀) :=
  (evenDiscreteFundamentalGroupMulEquivEdgePathGroup hG v₀).trans
    (edgePathGroupMulEquiv (neighborhoodComplex G hG) v₀)

/-- Group isomorphism $\pi_1^{\mathrm{even}}(G, v_0) \simeq*
\pi_1(|\mathcal{N}(G)_{\mathrm{pre}}|, v_0)$ via `neighborhoodComplexRealizationHomeomorph`. -/
noncomputable def evenDiscreteFundamentalGroupMulEquivNeighborhoodPrecomplex {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) (v₀ : V) :
    evenDiscreteFundamentalGroup G v₀ ≃*
      FundamentalGroup (neighborhoodPrecomplex G).Realization
        (neighborhoodComplexRealizationHomeomorph G hG ((neighborhoodComplex G hG).vertex v₀)) :=
  (evenDiscreteFundamentalGroupMulEquivFundamentalGroup hG v₀).trans
    (homeomorphFundamentalGroupMulEquiv (neighborhoodComplexRealizationHomeomorph G hG)
      ((neighborhoodComplex G hG).vertex v₀))

/-- For a connected non-bipartite graph `G` and basepoint `v₀`, the topological fundamental group
of $|\mathcal{N}(G)|$ at `v₀` is isomorphic to $\pi_1^{\mathrm{even}}(G, v_0)$. -/
noncomputable def fundamentalGroup_neighborhoodComplex_mulEquiv {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) (v₀ : V) :
    FundamentalGroup
        (neighborhoodComplex G (exists_adj_of_connected_of_not_isBipartite hconn hnb)).Realization
        ((neighborhoodComplex G (exists_adj_of_connected_of_not_isBipartite hconn hnb)).vertex v₀)
      ≃* evenDiscreteFundamentalGroup G v₀ :=
  (evenDiscreteFundamentalGroupMulEquivFundamentalGroup
    (exists_adj_of_connected_of_not_isBipartite hconn hnb) v₀).symm

/-- For a connected non-bipartite graph `G`, any basepoint `x₀ ∈ |(neighborhoodPrecomplex G)|`,
and any vertex `v₀ : V`, $\pi_1(|\mathcal{N}(G)|, x_0) \simeq* \pi_1^{\mathrm{even}}(G, v_0)$. -/
noncomputable def fundamentalGroup_neighborhoodPrecomplex_mulEquiv {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite)
    (x₀ : (neighborhoodPrecomplex G).Realization) (v₀ : V) :
    FundamentalGroup (neighborhoodPrecomplex G).Realization x₀ ≃*
      evenDiscreteFundamentalGroup G v₀ :=
  let hG := exists_adj_of_connected_of_not_isBipartite hconn hnb
  have _ : PathConnectedSpace (neighborhoodPrecomplex G).Realization :=
    pathConnectedSpace_neighborhoodPrecomplex_of_connected_of_not_isBipartite hconn hnb
  (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀
      (neighborhoodComplexRealizationHomeomorph G hG
        ((neighborhoodComplex G hG).vertex v₀))).trans
    (evenDiscreteFundamentalGroupMulEquivNeighborhoodPrecomplex hG v₀).symm

/-- For a connected non-bipartite graph `G`, $\pi_1(|\mathcal{N}(G)|)$ is isomorphic to
$\pi_1^{\mathrm{even}}(G)$ at every topological basepoint and every graph vertex. -/
theorem fundamentalGroup_neighborhoodPrecomplex_equiv_even {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ∀ (x₀ : (neighborhoodPrecomplex G).Realization) (v₀ : V),
      Nonempty (FundamentalGroup (neighborhoodPrecomplex G).Realization x₀ ≃*
        evenDiscreteFundamentalGroup G v₀) :=
  fun x₀ v₀ ↦ ⟨fundamentalGroup_neighborhoodPrecomplex_mulEquiv hconn hnb x₀ v₀⟩

private lemma simplyConnectedSpace_iff_subsingleton_fundamentalGroup {X : Type*}
    [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) :
    SimplyConnectedSpace X ↔ Subsingleton (FundamentalGroup X x₀) := by
  refine ⟨fun _ ↦ inferInstance, fun hsub ↦ simply_connected_iff_loops_nullhomotopic.mpr ?_⟩
  refine ⟨inferInstance, fun x γ ↦ _root_.Path.Homotopic.Quotient.eq.mp ?_⟩
  have hsub_x : Subsingleton (FundamentalGroup X x) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x₀ x)).symm.toEquiv.subsingleton
  exact congrArg FundamentalGroup.toPath
    (@Subsingleton.elim _ hsub_x (FundamentalGroup.fromPath ⟦γ⟧) 1)

/-- A connected non-bipartite graph `G` is simply connected in the discrete sense iff the
geometric realization of `neighborhoodComplex G hG` is a simply connected topological space. -/
theorem isSimplyConnected_iff_simplyConnectedSpace_neighborhoodComplex {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite)
    (hG : ∀ v : V, ∃ w : V, G.Adj v w :=
      exists_adj_of_connected_of_not_isBipartite hconn hnb) :
    IsSimplyConnected G ↔ SimplyConnectedSpace (neighborhoodComplex G hG).Realization := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have _ : PathConnectedSpace (neighborhoodComplex G hG).Realization :=
    pathConnectedSpace_neighborhoodComplex_of_connected_of_not_isBipartite hconn hnb hG
  rw [isSimplyConnected_iff_subsingleton_evenDiscreteFundamentalGroup_at hconn v₀,
    simplyConnectedSpace_iff_subsingleton_fundamentalGroup ((neighborhoodComplex G hG).vertex v₀)]
  exact (evenDiscreteFundamentalGroupMulEquivFundamentalGroup hG v₀).toEquiv.subsingleton_congr

/-- A connected non-bipartite graph `G` is simply connected iff the geometric realization of
`neighborhoodPrecomplex G` is a simply connected topological space. -/
theorem isSimplyConnected_iff_simplyConnectedSpace_neighborhoodPrecomplex {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    IsSimplyConnected G ↔ SimplyConnectedSpace (neighborhoodPrecomplex G).Realization := by
  have hG := exists_adj_of_connected_of_not_isBipartite hconn hnb
  exact (isSimplyConnected_iff_simplyConnectedSpace_neighborhoodComplex hconn hnb hG).trans
    (neighborhoodComplexRealizationHomeomorph G hG).toHomotopyEquiv.simplyConnectedSpace_iff

/-- A connected non-bipartite graph `G` is simply connected if and only if
$\pi_1(|\mathcal{N}(G)|, x_0)$ is trivial at every (or any) basepoint `x₀`. -/
theorem isSimplyConnected_iff_subsingleton_fundamentalGroup_neighborhoodPrecomplex
    {G : SimpleGraph V} (hconn : G.Connected) (hnb : ¬ G.IsBipartite)
    (x₀ : (neighborhoodPrecomplex G).Realization) :
    IsSimplyConnected G ↔
      Subsingleton (FundamentalGroup (neighborhoodPrecomplex G).Realization x₀) := by
  have _ : PathConnectedSpace (neighborhoodPrecomplex G).Realization :=
    pathConnectedSpace_neighborhoodPrecomplex_of_connected_of_not_isBipartite hconn hnb
  exact (isSimplyConnected_iff_simplyConnectedSpace_neighborhoodPrecomplex hconn hnb).trans
    (simplyConnectedSpace_iff_subsingleton_fundamentalGroup x₀)

end NeighborhoodComplexIsomorphism

end Papers.arxiv_2206_07525
