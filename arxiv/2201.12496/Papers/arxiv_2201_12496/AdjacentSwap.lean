module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, and Tianlong Ma,
   "A direct and elementary proof of the well-definedness of the interior and exterior polynomials
   of hypergraphs", arXiv:2201.12496 (v1), https://arxiv.org/abs/2201.12496. Original paper
   copyright (c) 2022 Xiaxia Guan, Xian'an Jin, and Tianlong Ma (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensor is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.ExteriorPolynomial
import Papers.arxiv_2201_12496.ValenceTransfer

/-!
# Adjacent Hyperedge Transpositions, Activity Claims, and Fiber-Endpoint Pairing

This module formalizes the adjacent-transposition machinery from Section 3 of Xiaxia Guan,
Xian'an Jin, and Tianlong Ma, *"A direct and elementary proof of the well-definedness of the
interior and exterior polynomials of hypergraphs"* (`arXiv:2201.12496v1`): invariance under linear
orders agreeing on `H.edges`, adjacent hyperedge swaps `(eh, eh1)`, Facts 1–2, Claims 1–6, and
Cases 1–3 (single-hypertree passivity invariance and two-endpoint fiber pairing for internal and
external passivity).

## Main declarations

- `Papers.arxiv_2201_12496.OrdersAgreeOnEdges`,
  `Papers.arxiv_2201_12496.interiorPoly_eq_of_ordersAgreeOnEdges`,
  `Papers.arxiv_2201_12496.exteriorPoly_eq_of_ordersAgreeOnEdges`: invariance of `interiorPoly` and
  `exteriorPoly` under linear orders agreeing on `H.edges`.
- `Papers.arxiv_2201_12496.exists_canTransferValence_mono_left`,
  `Papers.arxiv_2201_12496.exists_canTransferValence_mono_right`: subset monotonicity for valence
  transfers (Fact 2).
- `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.symm`: adjacent transpositions `(eh, eh1)` of two
  hyperedges in `H.edges`.
- `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyActive_iff_of_ne`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyActive_iff_of_ne`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyPassive_left`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyPassive_left`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyActive_right`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyActive_right`: invariance off `{eh, eh1}`
  and directional activity transfer across an adjacent transposition.
- `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyPassive_right_of_plus`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyActive_right_of_plus`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyPassive_right_of_not_plus`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyActive_left_of_not_plus`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyActive_right_of_minus`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyPassive_right_of_minus`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyActive_left_of_not_minus`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyPassive_right_of_not_minus`:
  adjacent-swap transfer rules depending on whether `elemTransfer f eh1 eh` and
  `elemTransfer f eh eh1` are hypertrees.
- `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.passivity_eq_of_neither`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.passivity_eq_of_both`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.pair_internalPassivity_sum_eq`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.pair_externalPassivity_sum_eq`: Case 1, Case 2, and
  Case 3 fiber-endpoint pairing for internal and external passivity under an adjacent swap.

## Source correspondence

In `main.tex`:
- Section 3, Fact 1 (lines 192–193):
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyActive_iff_of_ne`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyActive_iff_of_ne`.
- Section 3, Fact 2 (lines 194–195):
  `Papers.arxiv_2201_12496.exists_canTransferValence_mono_left`,
  `Papers.arxiv_2201_12496.exists_canTransferValence_mono_right`.
- Section 3, Claim 1 (lines 200–201):
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyPassive_left`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyPassive_left`.
- Section 3, Claim 2 (lines 202–203):
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyActive_right`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyActive_right`.
- Section 3, Claim 3 (lines 210–215):
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyPassive_right_of_plus`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyActive_right_of_plus`.
- Section 3, Claim 4 (lines 217–225):
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyPassive_right_of_not_plus`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyActive_left_of_not_plus`.
- Section 3, Claim 5 (lines 227–236):
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyActive_right_of_minus`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyPassive_right_of_minus`.
- Section 3, Claim 6 (lines 238–248):
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isInternallyActive_left_of_not_minus`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.isExternallyPassive_right_of_not_minus`.
- Section 3, Case 1 (lines 252–254):
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.passivity_eq_of_neither`.
- Section 3, Case 2 (lines 256–260):
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.passivity_eq_of_both`.
- Section 3, Case 3, Claims 7, 8, 7', and 8' (lines 262–384):
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.pair_internalPassivity_sum_eq`,
  `Papers.arxiv_2201_12496.IsAdjacentEdgeSwap.pair_externalPassivity_sum_eq`.
-/

@[expose] public section

open scoped Finset
open MultiHypergraph

namespace Papers.arxiv_2201_12496

/-! ### 1. Order agreement on `H.edges` and adjacent hyperedge transpositions -/

section OrderSetup
variable {V E : Type*}

/-- Two linear orders `O₁, O₂` on `E` *agree on `H.edges`* if they induce the same strict order
on all hyperedges `a, b ∈ H.edges`. -/
def OrdersAgreeOnEdges (H : MultiHypergraph V E) (O₁ O₂ : LinearOrder E) : Prop :=
  ∀ ⦃a b : E⦄, a ∈ H.edges → b ∈ H.edges → (O₁.lt a b ↔ O₂.lt a b)

/-- Definitional unfolding of `OrdersAgreeOnEdges H O₁ O₂`. -/
lemma ordersAgreeOnEdges_def (H : MultiHypergraph V E) (O₁ O₂ : LinearOrder E) :
    OrdersAgreeOnEdges H O₁ O₂ ↔
      ∀ ⦃a b : E⦄, a ∈ H.edges → b ∈ H.edges → (O₁.lt a b ↔ O₂.lt a b) :=
  Iff.rfl

/-- Characterization of `OrdersAgreeOnEdges H O₁ O₂`. -/
@[simp, grind =] lemma ordersAgreeOnEdges_iff {H : MultiHypergraph V E}
    {O₁ O₂ : LinearOrder E} :
    OrdersAgreeOnEdges H O₁ O₂ ↔
      ∀ ⦃a b : E⦄, a ∈ H.edges → b ∈ H.edges → (O₁.lt a b ↔ O₂.lt a b) :=
  Iff.rfl

private lemma card_filter_eq_of_iff {α : Type*} {s : Finset α} {p q : α → Prop}
    (hpq : ∀ x ∈ s, p x ↔ q x) :
    #(@Finset.filter α p (Classical.decPred _) s) =
      #(@Finset.filter α q (Classical.decPred _) s) := by
  classical
  rw [Subsingleton.elim (Classical.decPred p) inferInstance,
    Subsingleton.elim (Classical.decPred q) inferInstance]
  congr 1; exact Finset.filter_congr hpq

private lemma card_filter_eq_of_pair_swap {α : Type*} {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {p q : α → Prop}
    (hrest : ∀ x ∈ s, x ≠ a → x ≠ b → (p x ↔ q x))
    (hpair : ((p a ↔ q a) ∧ (p b ↔ q b)) ∨ ((p a ↔ q b) ∧ (p b ↔ q a))) :
    #(@Finset.filter α p (Classical.decPred _) s) =
      #(@Finset.filter α q (Classical.decPred _) s) := by
  classical
  rw [Subsingleton.elim (Classical.decPred p) inferInstance,
    Subsingleton.elim (Classical.decPred q) inferInstance,
    Finset.card_filter, Finset.card_filter]
  have hb_er : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hp1 := Finset.add_sum_erase s (fun x ↦ if p x then 1 else 0) ha
  have hp2 := Finset.add_sum_erase (s.erase a) (fun x ↦ if p x then 1 else 0) hb_er
  have hq1 := Finset.add_sum_erase s (fun x ↦ if q x then 1 else 0) ha
  have hq2 := Finset.add_sum_erase (s.erase a) (fun x ↦ if q x then 1 else 0) hb_er
  have htail : ∑ x ∈ (s.erase a).erase b, (if p x then 1 else 0) =
      ∑ x ∈ (s.erase a).erase b, (if q x then 1 else 0) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hxb, hx'⟩
      rcases Finset.mem_erase.mp hx' with ⟨hxa, hxs⟩
      simp only [hrest x hxs hxa hxb]
  rcases hpair with ⟨ha', hb'⟩ | ⟨hab', hba'⟩
  · simp only [ha', hb', htail] at hp1 hp2 hq1 hq2; omega
  · have hqa : q a ↔ p b := hba'.symm
    have hqb : q b ↔ p a := hab'.symm
    simp only [hqa, hqb] at hq1 hq2
    omega

/-- Linear orders agreeing on `H.edges` yield identical interior polynomials. -/
theorem interiorPoly_eq_of_ordersAgreeOnEdges {H : MultiHypergraph V E}
    {O₁ O₂ : LinearOrder E} (hagree : OrdersAgreeOnEdges H O₁ O₂) :
    @MultiHypergraph.interiorPoly V E O₁ H = @MultiHypergraph.interiorPoly V E O₂ H := by
  rw [@interiorPoly_def V E O₁ H, @interiorPoly_def V E O₂ H]
  refine Finset.sum_congr rfl fun f _ ↦ congrArg (Polynomial.X ^ ·) ?_
  rw [@internalPassivity_def V E O₁ H f, @internalPassivity_def V E O₂ H f]
  refine card_filter_eq_of_iff fun e he ↦ ?_
  rw [@isInternallyPassive_iff V E O₁ H f e, @isInternallyPassive_iff V E O₂ H f e]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun e' ↦
    and_congr_right fun he' ↦ and_congr (hagree he' he) Iff.rfl

/-- Linear orders agreeing on `H.edges` yield identical exterior polynomials. -/
theorem exteriorPoly_eq_of_ordersAgreeOnEdges {H : MultiHypergraph V E}
    {O₁ O₂ : LinearOrder E} (hagree : OrdersAgreeOnEdges H O₁ O₂) :
    @MultiHypergraph.exteriorPoly V E O₁ H = @MultiHypergraph.exteriorPoly V E O₂ H := by
  rw [@exteriorPoly_def V E O₁ H, @exteriorPoly_def V E O₂ H]
  refine Finset.sum_congr rfl fun f _ ↦ congrArg (Polynomial.X ^ ·) ?_
  rw [@externalPassivity_def V E O₁ H f, @externalPassivity_def V E O₂ H f]
  refine card_filter_eq_of_iff fun e he ↦ ?_
  rw [@isExternallyPassive_iff V E O₁ H f e, @isExternallyPassive_iff V E O₂ H f e]
  exact and_congr_right fun _ ↦ exists_congr fun e' ↦
    and_congr_right fun he' ↦ and_congr (hagree he' he) Iff.rfl

/-- If `S ⊆ T` and `f` can transfer valence from `e` to some `e' ∈ S`, then `f` can transfer
valence from `e` to some `e' ∈ T`. -/
theorem exists_canTransferValence_mono_left {H : MultiHypergraph V E} {f : E → ℕ} {e : E}
    {S T : Set E} (hsub : S ⊆ T) (h : ∃ e' ∈ S, H.CanTransferValence f e e') :
    ∃ e' ∈ T, H.CanTransferValence f e e' :=
  let ⟨e', he'S, hcv⟩ := h; ⟨e', hsub he'S, hcv⟩

/-- If `S ⊆ T` and `f` can transfer valence from some `e' ∈ S` to `e`, then `f` can transfer
valence from some `e' ∈ T` to `e`. -/
theorem exists_canTransferValence_mono_right {H : MultiHypergraph V E} {f : E → ℕ} {e : E}
    {S T : Set E} (hsub : S ⊆ T) (h : ∃ e' ∈ S, H.CanTransferValence f e' e) :
    ∃ e' ∈ T, H.CanTransferValence f e' e :=
  let ⟨e', he'S, hcv⟩ := h; ⟨e', hsub he'S, hcv⟩

/-- Two linear orders `O, O'` on `E` differ by an *adjacent hyperedge swap* at `(eh, eh1)` in `H`
if `eh, eh1 ∈ H.edges` satisfy `O.lt eh eh1` with no `x ∈ H.edges` strictly between them in `O`,
`O'.lt eh1 eh`, and `O.lt a b ↔ O'.lt a b` for all other pairs `a, b ∈ H.edges`. -/
def IsAdjacentEdgeSwap (H : MultiHypergraph V E) (O O' : LinearOrder E)
    (eh eh1 : E) : Prop :=
  eh ∈ H.edges ∧ eh1 ∈ H.edges ∧ O.lt eh eh1 ∧
    (∀ x ∈ H.edges, ¬ (O.lt eh x ∧ O.lt x eh1)) ∧
    O'.lt eh1 eh ∧
    ∀ ⦃a b : E⦄, a ∈ H.edges → b ∈ H.edges →
      ¬ (a = eh ∧ b = eh1) → ¬ (a = eh1 ∧ b = eh) → (O.lt a b ↔ O'.lt a b)

/-- Definitional unfolding of `IsAdjacentEdgeSwap H O O' eh eh1`. -/
lemma isAdjacentEdgeSwap_def (H : MultiHypergraph V E) (O O' : LinearOrder E)
    (eh eh1 : E) :
    IsAdjacentEdgeSwap H O O' eh eh1 ↔
      eh ∈ H.edges ∧ eh1 ∈ H.edges ∧ O.lt eh eh1 ∧
        (∀ x ∈ H.edges, ¬ (O.lt eh x ∧ O.lt x eh1)) ∧
        O'.lt eh1 eh ∧
        ∀ ⦃a b : E⦄, a ∈ H.edges → b ∈ H.edges →
          ¬ (a = eh ∧ b = eh1) → ¬ (a = eh1 ∧ b = eh) → (O.lt a b ↔ O'.lt a b) :=
  Iff.rfl

/-- Characterization of `IsAdjacentEdgeSwap H O O' eh eh1`. -/
@[simp, grind =] lemma isAdjacentEdgeSwap_iff {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} :
    IsAdjacentEdgeSwap H O O' eh eh1 ↔
      eh ∈ H.edges ∧ eh1 ∈ H.edges ∧ O.lt eh eh1 ∧
        (∀ x ∈ H.edges, ¬ (O.lt eh x ∧ O.lt x eh1)) ∧
        O'.lt eh1 eh ∧
        ∀ ⦃a b : E⦄, a ∈ H.edges → b ∈ H.edges →
          ¬ (a = eh ∧ b = eh1) → ¬ (a = eh1 ∧ b = eh) → (O.lt a b ↔ O'.lt a b) :=
  Iff.rfl

/-- The smaller swapped hyperedge `eh` belongs to `H.edges`. -/
lemma IsAdjacentEdgeSwap.mem_left {H : MultiHypergraph V E} {O O' : LinearOrder E}
    {eh eh1 : E} (h : IsAdjacentEdgeSwap H O O' eh eh1) : eh ∈ H.edges := h.1

/-- The larger swapped hyperedge `eh1` belongs to `H.edges`. -/
lemma IsAdjacentEdgeSwap.mem_right {H : MultiHypergraph V E} {O O' : LinearOrder E}
    {eh eh1 : E} (h : IsAdjacentEdgeSwap H O O' eh eh1) : eh1 ∈ H.edges := h.2.1

/-- The swapped hyperedges satisfy `O.lt eh eh1`. -/
lemma IsAdjacentEdgeSwap.lt {H : MultiHypergraph V E} {O O' : LinearOrder E}
    {eh eh1 : E} (h : IsAdjacentEdgeSwap H O O' eh eh1) : O.lt eh eh1 := h.2.2.1

/-- The swapped hyperedges `eh` and `eh1` are distinct. -/
lemma IsAdjacentEdgeSwap.ne {H : MultiHypergraph V E} {O O' : LinearOrder E}
    {eh eh1 : E} (h : IsAdjacentEdgeSwap H O O' eh eh1) : eh ≠ eh1 :=
  @ne_of_lt _ O.toPreorder _ _ h.lt

/-- The swapped hyperedges satisfy `O'.lt eh1 eh`. -/
lemma IsAdjacentEdgeSwap.lt' {H : MultiHypergraph V E} {O O' : LinearOrder E}
    {eh eh1 : E} (h : IsAdjacentEdgeSwap H O O' eh eh1) : O'.lt eh1 eh := h.2.2.2.2.1

/-- On pairs of active hyperedges other than `(eh, eh1)` and `(eh1, eh)`, `O` and `O'` agree. -/
lemma IsAdjacentEdgeSwap.lt_iff_of_ne {H : MultiHypergraph V E} {O O' : LinearOrder E}
    {eh eh1 : E} (h : IsAdjacentEdgeSwap H O O' eh eh1) {a b : E}
    (ha : a ∈ H.edges) (hb : b ∈ H.edges)
    (h1 : ¬ (a = eh ∧ b = eh1)) (h2 : ¬ (a = eh1 ∧ b = eh)) :
    O.lt a b ↔ O'.lt a b :=
  h.2.2.2.2.2 ha hb h1 h2

/-- Adjacent hyperedge transposition is symmetric (`O ↔ O'`, `eh ↔ eh1`). -/
theorem IsAdjacentEdgeSwap.symm {H : MultiHypergraph V E} {O O' : LinearOrder E}
    {eh eh1 : E} (h : IsAdjacentEdgeSwap H O O' eh eh1) :
    IsAdjacentEdgeSwap H O' O eh1 eh := by
  refine ⟨h.mem_right, h.mem_left, h.lt', fun x hx ⟨h1, h2⟩ ↦ ?_, h.lt,
    fun a b ha hb hna hnb ↦ ?_⟩
  · have hx1 : x ≠ eh1 := @ne_of_gt _ O'.toPreorder _ _ h1
    have hx0 : x ≠ eh := @ne_of_lt _ O'.toPreorder _ _ h2
    have hO1 : O.lt eh1 x := (h.lt_iff_of_ne h.mem_right hx
      (fun hc ↦ h.ne hc.1.symm) (fun hc ↦ hx0 hc.2)).mpr h1
    have hO2 : O.lt x eh := (h.lt_iff_of_ne hx h.mem_left
      (fun hc ↦ hx0 hc.1) (fun hc ↦ hx1 hc.1)).mpr h2
    exact @lt_asymm _ O.toPreorder _ _ h.lt (@lt_trans _ O.toPreorder _ _ _ hO1 hO2)
  · exact (h.lt_iff_of_ne ha hb hnb hna).symm

private lemma IsAdjacentEdgeSwap.lt_left_iff_lt_right' {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (h : IsAdjacentEdgeSwap H O O' eh eh1)
    {x : E} (hx : x ∈ H.edges) :
    O.lt x eh ↔ O'.lt x eh1 := by
  constructor
  · intro hx0
    have hxe : x ≠ eh := @ne_of_lt _ O.toPreorder _ _ hx0
    have hx1 : x ≠ eh1 :=
      @ne_of_lt _ O.toPreorder _ _ (@lt_trans _ O.toPreorder _ _ _ hx0 h.lt)
    exact (h.lt_iff_of_ne hx h.mem_right (fun hc ↦ hxe hc.1) (fun hc ↦ hx1 hc.1)).mp
      (@lt_trans _ O.toPreorder _ _ _ hx0 h.lt)
  · intro hx1
    have hx1_ne : x ≠ eh1 := @ne_of_lt _ O'.toPreorder _ _ hx1
    have hxe : x ≠ eh :=
      @ne_of_lt _ O'.toPreorder _ _ (@lt_trans _ O'.toPreorder _ _ _ hx1 h.lt')
    have hOx1 : O.lt x eh1 :=
      (h.lt_iff_of_ne hx h.mem_right (fun hc ↦ hxe hc.1) (fun hc ↦ hx1_ne hc.1)).mpr hx1
    rcases @lt_trichotomy _ O x eh with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (hxe rfl)
    · exact False.elim (h.2.2.2.1 x hx ⟨hgt, hOx1⟩)

end OrderSetup

/-! ### 2. Facts 1–2 and Claims 1–6 under an adjacent swap -/

section AdjacentClaims
variable {V E : Type*}

private lemma isInternallyActive_iff_not_passive {H : MultiHypergraph V E} (O : LinearOrder E)
    {f : E → ℕ} {e : E} (he : e ∈ H.edges) :
    @IsInternallyActive V E O H f e ↔ ¬ @IsInternallyPassive V E O H f e := by
  rw [@isInternallyActive_iff V E O]; exact and_iff_right he

private lemma isExternallyActive_iff_not_passive {H : MultiHypergraph V E} (O : LinearOrder E)
    {f : E → ℕ} {e : E} (he : e ∈ H.edges) :
    @IsExternallyActive V E O H f e ↔ ¬ @IsExternallyPassive V E O H f e := by
  rw [@isExternallyActive_iff V E O]; exact and_iff_right he

/-- Under an adjacent hyperedge swap `IsAdjacentEdgeSwap H O O' eh eh1`, for any `e ∈ H.edges`
with `e ≠ eh` and `e ≠ eh1`, internal activity of `e` with respect to `f` agrees in `O` and `O'`.
-/
theorem IsAdjacentEdgeSwap.isInternallyActive_iff_of_ne {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} {e : E} (he : e ∈ H.edges) (he0 : e ≠ eh) (he1 : e ≠ eh1) :
    @IsInternallyActive V E O H f e ↔ @IsInternallyActive V E O' H f e := by
  rw [@isInternallyActive_iff V E O, @isInternallyActive_iff V E O',
    @isInternallyPassive_iff V E O, @isInternallyPassive_iff V E O']
  refine and_congr_right fun _ ↦ not_congr (and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun x ↦ and_congr_right fun hx ↦ and_congr ?_ Iff.rfl)
  exact hswap.lt_iff_of_ne hx he (fun hc ↦ he1 hc.2) (fun hc ↦ he0 hc.2)

/-- Under an adjacent hyperedge swap `IsAdjacentEdgeSwap H O O' eh eh1`, for any `e ∈ H.edges`
with `e ≠ eh` and `e ≠ eh1`, external activity of `e` with respect to `f` agrees in `O` and `O'`.
-/
theorem IsAdjacentEdgeSwap.isExternallyActive_iff_of_ne {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} {e : E} (he : e ∈ H.edges) (he0 : e ≠ eh) (he1 : e ≠ eh1) :
    @IsExternallyActive V E O H f e ↔ @IsExternallyActive V E O' H f e := by
  rw [@isExternallyActive_iff V E O, @isExternallyActive_iff V E O',
    @isExternallyPassive_iff V E O, @isExternallyPassive_iff V E O']
  refine and_congr_right fun _ ↦ not_congr (and_congr_right fun _ ↦
    exists_congr fun x ↦ and_congr_right fun hx ↦ and_congr ?_ Iff.rfl)
  exact hswap.lt_iff_of_ne hx he (fun hc ↦ he1 hc.2) (fun hc ↦ he0 hc.2)

private lemma IsAdjacentEdgeSwap.isInternallyPassive_iff_of_ne {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} {e : E} (he : e ∈ H.edges) (he0 : e ≠ eh) (he1 : e ≠ eh1) :
    @IsInternallyPassive V E O H f e ↔ @IsInternallyPassive V E O' H f e := by
  rw [← not_iff_not, ← isInternallyActive_iff_not_passive O he,
    ← isInternallyActive_iff_not_passive O' he]
  exact hswap.isInternallyActive_iff_of_ne he he0 he1

private lemma IsAdjacentEdgeSwap.isExternallyPassive_iff_of_ne {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} {e : E} (he : e ∈ H.edges) (he0 : e ≠ eh) (he1 : e ≠ eh1) :
    @IsExternallyPassive V E O H f e ↔ @IsExternallyPassive V E O' H f e := by
  rw [← not_iff_not, ← isExternallyActive_iff_not_passive O he,
    ← isExternallyActive_iff_not_passive O' he]
  exact hswap.isExternallyActive_iff_of_ne he he0 he1

/-- Under an adjacent hyperedge swap `IsAdjacentEdgeSwap H O O' eh eh1`, if `eh` is internally
passive with respect to `f` in `O`, then `eh` is internally passive with respect to `f` in `O'`.
-/
theorem IsAdjacentEdgeSwap.isInternallyPassive_left {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hp : @IsInternallyPassive V E O H f eh) :
    @IsInternallyPassive V E O' H f eh := by
  rw [@isInternallyPassive_iff_exists_canTransferValence V E O] at hp
  rw [@isInternallyPassive_iff_exists_canTransferValence V E O']
  rcases hp with ⟨x, hx, hlt, hcv⟩
  exact ⟨x, hx, @lt_trans _ O'.toPreorder _ _ _
    ((hswap.lt_left_iff_lt_right' hx).mp hlt) hswap.lt', hcv⟩

/-- Under an adjacent hyperedge swap `IsAdjacentEdgeSwap H O O' eh eh1`, if `eh` is externally
passive with respect to `f` in `O`, then `eh` is externally passive with respect to `f` in `O'`.
-/
theorem IsAdjacentEdgeSwap.isExternallyPassive_left {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hp : @IsExternallyPassive V E O H f eh) :
    @IsExternallyPassive V E O' H f eh := by
  rw [@isExternallyPassive_iff_exists_canTransferValence V E O] at hp
  rw [@isExternallyPassive_iff_exists_canTransferValence V E O']
  rcases hp with ⟨x, hx, hlt, hcv⟩
  exact ⟨x, hx, @lt_trans _ O'.toPreorder _ _ _
    ((hswap.lt_left_iff_lt_right' hx).mp hlt) hswap.lt', hcv⟩

/-- Under an adjacent hyperedge swap `IsAdjacentEdgeSwap H O O' eh eh1`, if `eh1` is internally
active with respect to `f` in `O`, then `eh1` is internally active with respect to `f` in `O'`. -/
theorem IsAdjacentEdgeSwap.isInternallyActive_right {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (ha : @IsInternallyActive V E O H f eh1) :
    @IsInternallyActive V E O' H f eh1 := by
  rw [isInternallyActive_iff_not_passive O hswap.mem_right] at ha
  rw [isInternallyActive_iff_not_passive O' hswap.mem_right]
  exact fun hp ↦ ha (hswap.symm.isInternallyPassive_left hp)

/-- Under an adjacent hyperedge swap `IsAdjacentEdgeSwap H O O' eh eh1`, if `eh1` is externally
active with respect to `f` in `O`, then `eh1` is externally active with respect to `f` in `O'`. -/
theorem IsAdjacentEdgeSwap.isExternallyActive_right {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (ha : @IsExternallyActive V E O H f eh1) :
    @IsExternallyActive V E O' H f eh1 := by
  rw [isExternallyActive_iff_not_passive O hswap.mem_right] at ha
  rw [isExternallyActive_iff_not_passive O' hswap.mem_right]
  exact fun hp ↦ ha (hswap.symm.isExternallyPassive_left hp)

/-- In a connected hypergraph `H` (`H.leviGraph.Connected`) with nonempty hyperedges
(`∀ e ∈ H.edges, (H.inc e).Nonempty`), under an adjacent hyperedge swap
`IsAdjacentEdgeSwap H O O' eh eh1`, if `f` and `elemTransfer f eh1 eh` are spanning hypertrees
of `H` and `eh` is internally passive with respect to `f` in `O`, then `eh1` is internally passive
with respect to `f` in `O'`. -/
theorem IsAdjacentEdgeSwap.isInternallyPassive_right_of_plus {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hf : H.IsHypertree f) (hf1 : H.IsHypertree (elemTransfer f eh1 eh))
    (hp : @IsInternallyPassive V E O H f eh) :
    @IsInternallyPassive V E O' H f eh1 := by
  have h10 : H.CanTransferValence f eh1 eh :=
    (hf.canTransferValence_iff_isHypertree hswap.mem_right hswap.mem_left hswap.ne.symm).mpr hf1
  rw [@isInternallyPassive_iff_exists_canTransferValence V E O] at hp
  rw [@isInternallyPassive_iff_exists_canTransferValence V E O']
  rcases hp with ⟨x, hx, hlt, h0x⟩
  have hx1 : eh1 ≠ x := fun hc ↦
    @lt_asymm _ O.toPreorder _ _ hswap.lt (hc ▸ hlt)
  exact ⟨x, hx, (hswap.lt_left_iff_lt_right' hx).mp hlt,
    CanTransferValence.trans hconn hne hf hx1 h10 h0x⟩

/-- In a connected hypergraph `H` (`H.leviGraph.Connected`) with nonempty hyperedges
(`∀ e ∈ H.edges, (H.inc e).Nonempty`), under an adjacent hyperedge swap
`IsAdjacentEdgeSwap H O O' eh eh1`, if `f` and `elemTransfer f eh1 eh` are spanning hypertrees
of `H` and `eh` is externally active with respect to `f` in `O`, then `eh1` is externally active
with respect to `f` in `O'`. -/
theorem IsAdjacentEdgeSwap.isExternallyActive_right_of_plus {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hf : H.IsHypertree f) (hf1 : H.IsHypertree (elemTransfer f eh1 eh))
    (ha : @IsExternallyActive V E O H f eh) :
    @IsExternallyActive V E O' H f eh1 := by
  have h10 : H.CanTransferValence f eh1 eh :=
    (hf.canTransferValence_iff_isHypertree hswap.mem_right hswap.mem_left hswap.ne.symm).mpr hf1
  rw [isExternallyActive_iff_not_passive O hswap.mem_left,
    @isExternallyPassive_iff_exists_canTransferValence V E O] at ha
  rw [isExternallyActive_iff_not_passive O' hswap.mem_right,
    @isExternallyPassive_iff_exists_canTransferValence V E O']
  rintro ⟨x, hx, hlt', hx1⟩
  have hlt : O.lt x eh := (hswap.lt_left_iff_lt_right' hx).mpr hlt'
  exact ha ⟨x, hx, hlt,
    CanTransferValence.trans hconn hne hf (@ne_of_lt _ O.toPreorder _ _ hlt) hx1 h10⟩

/-- Under an adjacent hyperedge swap `IsAdjacentEdgeSwap H O O' eh eh1`, if `f` is a spanning
hypertree of `H`, `elemTransfer f eh1 eh` is not a spanning hypertree, and `eh1` is internally
passive with respect to `f` in `O`, then `eh1` is internally passive with respect to `f` in `O'`.
-/
theorem IsAdjacentEdgeSwap.isInternallyPassive_right_of_not_plus {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hf : H.IsHypertree f) (hnf1 : ¬ H.IsHypertree (elemTransfer f eh1 eh))
    (hp : @IsInternallyPassive V E O H f eh1) :
    @IsInternallyPassive V E O' H f eh1 := by
  rw [@isInternallyPassive_iff_exists_canTransferValence V E O] at hp
  rw [@isInternallyPassive_iff_exists_canTransferValence V E O']
  rcases hp with ⟨x, hx, hlt, h1x⟩
  have hxe : x ≠ eh := fun hc ↦ by
    subst hc
    exact hnf1 ((hf.canTransferValence_iff_isHypertree
      hswap.mem_right hswap.mem_left hswap.ne.symm).mp h1x)
  have hx0 : O.lt x eh := by
    rcases @lt_trichotomy _ O x eh with h | rfl | h
    · exact h
    · exact False.elim (hxe rfl)
    · exact False.elim (hswap.2.2.2.1 x hx ⟨h, hlt⟩)
  exact ⟨x, hx, (hswap.lt_left_iff_lt_right' hx).mp hx0, h1x⟩

/-- Under an adjacent hyperedge swap `IsAdjacentEdgeSwap H O O' eh eh1`, if `f` is a spanning
hypertree of `H`, `elemTransfer f eh1 eh` is not a spanning hypertree, and `eh` is externally
active with respect to `f` in `O`, then `eh` is externally active with respect to `f` in `O'`. -/
theorem IsAdjacentEdgeSwap.isExternallyActive_left_of_not_plus {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hf : H.IsHypertree f) (hnf1 : ¬ H.IsHypertree (elemTransfer f eh1 eh))
    (ha : @IsExternallyActive V E O H f eh) :
    @IsExternallyActive V E O' H f eh := by
  rw [isExternallyActive_iff_not_passive O hswap.mem_left,
    @isExternallyPassive_iff_exists_canTransferValence V E O] at ha
  rw [isExternallyActive_iff_not_passive O' hswap.mem_left,
    @isExternallyPassive_iff_exists_canTransferValence V E O']
  rintro ⟨x, hx, hlt', hx0⟩
  by_cases hxe1 : x = eh1
  · subst hxe1
    exact hnf1 ((hf.canTransferValence_iff_isHypertree
      hswap.mem_right hswap.mem_left hswap.ne.symm).mp hx0)
  · have hlt1' : O'.lt x eh1 := by
      rcases @lt_trichotomy _ O' x eh1 with h | rfl | h
      · exact h
      · exact False.elim (hxe1 rfl)
      · exact False.elim (hswap.symm.2.2.2.1 x hx ⟨h, hlt'⟩)
    exact ha ⟨x, hx, (hswap.lt_left_iff_lt_right' hx).mpr hlt1', hx0⟩

/-- In a connected hypergraph `H` (`H.leviGraph.Connected`) with nonempty hyperedges
(`∀ e ∈ H.edges, (H.inc e).Nonempty`), under an adjacent hyperedge swap
`IsAdjacentEdgeSwap H O O' eh eh1`, if `f` and `elemTransfer f eh eh1` are spanning hypertrees
of `H` and `eh` is internally active with respect to `f` in `O`, then `eh1` is internally active
with respect to `f` in `O'`. -/
theorem IsAdjacentEdgeSwap.isInternallyActive_right_of_minus {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hf : H.IsHypertree f) (hf2 : H.IsHypertree (elemTransfer f eh eh1))
    (ha : @IsInternallyActive V E O H f eh) :
    @IsInternallyActive V E O' H f eh1 := by
  rw [isInternallyActive_iff_not_passive O hswap.mem_left] at ha
  rw [isInternallyActive_iff_not_passive O' hswap.mem_right]
  exact fun hp ↦ ha (hswap.symm.isInternallyPassive_right_of_plus hconn hne hf hf2 hp)

/-- In a connected hypergraph `H` (`H.leviGraph.Connected`) with nonempty hyperedges
(`∀ e ∈ H.edges, (H.inc e).Nonempty`), under an adjacent hyperedge swap
`IsAdjacentEdgeSwap H O O' eh eh1`, if `f` and `elemTransfer f eh eh1` are spanning hypertrees
of `H` and `eh` is externally passive with respect to `f` in `O`, then `eh1` is externally passive
with respect to `f` in `O'`. -/
theorem IsAdjacentEdgeSwap.isExternallyPassive_right_of_minus {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hf : H.IsHypertree f) (hf2 : H.IsHypertree (elemTransfer f eh eh1))
    (hp : @IsExternallyPassive V E O H f eh) :
    @IsExternallyPassive V E O' H f eh1 := by
  have h01 : H.CanTransferValence f eh eh1 :=
    (hf.canTransferValence_iff_isHypertree hswap.mem_left hswap.mem_right hswap.ne).mpr hf2
  rw [@isExternallyPassive_iff_exists_canTransferValence V E O] at hp
  rw [@isExternallyPassive_iff_exists_canTransferValence V E O']
  rcases hp with ⟨x, hx, hlt, hx0⟩
  have hx1 : x ≠ eh1 := fun hc ↦
    @lt_asymm _ O.toPreorder _ _ hswap.lt (hc ▸ hlt)
  exact ⟨x, hx, (hswap.lt_left_iff_lt_right' hx).mp hlt,
    CanTransferValence.trans hconn hne hf hx1 hx0 h01⟩

/-- Under an adjacent hyperedge swap `IsAdjacentEdgeSwap H O O' eh eh1`, if `f` is a spanning
hypertree of `H`, `elemTransfer f eh eh1` is not a spanning hypertree, and `eh` is internally
active with respect to `f` in `O`, then `eh` is internally active with respect to `f` in `O'`. -/
theorem IsAdjacentEdgeSwap.isInternallyActive_left_of_not_minus {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hf : H.IsHypertree f) (hnf2 : ¬ H.IsHypertree (elemTransfer f eh eh1))
    (ha : @IsInternallyActive V E O H f eh) :
    @IsInternallyActive V E O' H f eh := by
  rw [isInternallyActive_iff_not_passive O hswap.mem_left] at ha
  rw [isInternallyActive_iff_not_passive O' hswap.mem_left]
  exact fun hp ↦ ha (hswap.symm.isInternallyPassive_right_of_not_plus hf hnf2 hp)

/-- Under an adjacent hyperedge swap `IsAdjacentEdgeSwap H O O' eh eh1`, if `f` is a spanning
hypertree of `H`, `elemTransfer f eh eh1` is not a spanning hypertree, and `eh1` is externally
passive with respect to `f` in `O`, then `eh1` is externally passive with respect to `f` in `O'`.
-/
theorem IsAdjacentEdgeSwap.isExternallyPassive_right_of_not_minus {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hf : H.IsHypertree f) (hnf2 : ¬ H.IsHypertree (elemTransfer f eh eh1))
    (hp : @IsExternallyPassive V E O H f eh1) :
    @IsExternallyPassive V E O' H f eh1 := by
  have ha : ¬ @IsExternallyActive V E O H f eh1 := fun hact ↦
    (isExternallyActive_iff_not_passive O hswap.mem_right).mp hact hp
  by_contra hnp
  exact ha (hswap.symm.isExternallyActive_left_of_not_plus hf hnf2
    ((isExternallyActive_iff_not_passive O' hswap.mem_right).mpr hnp))

end AdjacentClaims

/-! ### 3. Cases 1, 2, and 3 (fiber endpoints and Claims 7, 8, 7', 8') -/

section AdjacentCases
variable {V E : Type*}

private lemma IsAdjacentEdgeSwap.isInternallyPassive_left_iff_of_not_minus
    {H : MultiHypergraph V E} {O O' : LinearOrder E} {eh eh1 : E}
    (hswap : IsAdjacentEdgeSwap H O O' eh eh1) {f : E → ℕ} (hf : H.IsHypertree f)
    (hnf2 : ¬ H.IsHypertree (elemTransfer f eh eh1)) :
    @IsInternallyPassive V E O H f eh ↔ @IsInternallyPassive V E O' H f eh :=
  ⟨hswap.isInternallyPassive_left, fun hp' ↦ by
    by_contra hnp
    exact (isInternallyActive_iff_not_passive O' hswap.mem_left).mp
      (hswap.isInternallyActive_left_of_not_minus hf hnf2
        ((isInternallyActive_iff_not_passive O hswap.mem_left).mpr hnp)) hp'⟩

private lemma IsAdjacentEdgeSwap.isInternallyPassive_right_iff_of_not_plus
    {H : MultiHypergraph V E} {O O' : LinearOrder E} {eh eh1 : E}
    (hswap : IsAdjacentEdgeSwap H O O' eh eh1) {f : E → ℕ} (hf : H.IsHypertree f)
    (hnf1 : ¬ H.IsHypertree (elemTransfer f eh1 eh)) :
    @IsInternallyPassive V E O H f eh1 ↔ @IsInternallyPassive V E O' H f eh1 :=
  ⟨hswap.isInternallyPassive_right_of_not_plus hf hnf1, fun hp' ↦ by
    by_contra hnp
    exact (isInternallyActive_iff_not_passive O' hswap.mem_right).mp
      (hswap.isInternallyActive_right
        ((isInternallyActive_iff_not_passive O hswap.mem_right).mpr hnp)) hp'⟩

private lemma IsAdjacentEdgeSwap.isExternallyPassive_left_iff_of_not_plus
    {H : MultiHypergraph V E} {O O' : LinearOrder E} {eh eh1 : E}
    (hswap : IsAdjacentEdgeSwap H O O' eh eh1) {f : E → ℕ} (hf : H.IsHypertree f)
    (hnf1 : ¬ H.IsHypertree (elemTransfer f eh1 eh)) :
    @IsExternallyPassive V E O H f eh ↔ @IsExternallyPassive V E O' H f eh :=
  ⟨hswap.isExternallyPassive_left, fun hp' ↦ by
    by_contra hnp
    exact (isExternallyActive_iff_not_passive O' hswap.mem_left).mp
      (hswap.isExternallyActive_left_of_not_plus hf hnf1
        ((isExternallyActive_iff_not_passive O hswap.mem_left).mpr hnp)) hp'⟩

private lemma IsAdjacentEdgeSwap.isExternallyPassive_right_iff_of_not_minus
    {H : MultiHypergraph V E} {O O' : LinearOrder E} {eh eh1 : E}
    (hswap : IsAdjacentEdgeSwap H O O' eh eh1) {f : E → ℕ} (hf : H.IsHypertree f)
    (hnf2 : ¬ H.IsHypertree (elemTransfer f eh eh1)) :
    @IsExternallyPassive V E O H f eh1 ↔ @IsExternallyPassive V E O' H f eh1 :=
  ⟨hswap.isExternallyPassive_right_of_not_minus hf hnf2, fun hp' ↦ by
    by_contra hnp
    exact (isExternallyActive_iff_not_passive O' hswap.mem_right).mp
      (hswap.isExternallyActive_right
        ((isExternallyActive_iff_not_passive O hswap.mem_right).mpr hnp)) hp'⟩

/-- Under an adjacent hyperedge swap `IsAdjacentEdgeSwap H O O' eh eh1`, if `f` is a spanning
hypertree of `H` and neither `elemTransfer f eh1 eh` nor `elemTransfer f eh eh1` is a spanning
hypertree of `H`, then `f` has the same internal and external passivity in `O` and `O'`. -/
theorem IsAdjacentEdgeSwap.passivity_eq_of_neither {H : MultiHypergraph V E}
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hf : H.IsHypertree f)
    (hnf1 : ¬ H.IsHypertree (elemTransfer f eh1 eh))
    (hnf2 : ¬ H.IsHypertree (elemTransfer f eh eh1)) :
    @internalPassivity V E O H f = @internalPassivity V E O' H f ∧
      @externalPassivity V E O H f = @externalPassivity V E O' H f := by
  refine ⟨?_, ?_⟩
  · rw [@internalPassivity_def V E O, @internalPassivity_def V E O']
    exact card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne
      (fun e he h0 h1 ↦ hswap.isInternallyPassive_iff_of_ne he h0 h1)
      (Or.inl ⟨hswap.isInternallyPassive_left_iff_of_not_minus hf hnf2,
        hswap.isInternallyPassive_right_iff_of_not_plus hf hnf1⟩)
  · rw [@externalPassivity_def V E O, @externalPassivity_def V E O']
    exact card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne
      (fun e he h0 h1 ↦ hswap.isExternallyPassive_iff_of_ne he h0 h1)
      (Or.inl ⟨hswap.isExternallyPassive_left_iff_of_not_plus hf hnf1,
        hswap.isExternallyPassive_right_iff_of_not_minus hf hnf2⟩)

/-- In a connected hypergraph `H` (`H.leviGraph.Connected`) with nonempty hyperedges
(`∀ e ∈ H.edges, (H.inc e).Nonempty`), under an adjacent hyperedge swap
`IsAdjacentEdgeSwap H O O' eh eh1`, if `f`, `elemTransfer f eh1 eh`, and `elemTransfer f eh eh1`
are all spanning hypertrees of `H`, then `f` has the same internal and external passivity in `O`
and `O'`. -/
theorem IsAdjacentEdgeSwap.passivity_eq_of_both {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f : E → ℕ} (hf : H.IsHypertree f)
    (hf1 : H.IsHypertree (elemTransfer f eh1 eh))
    (hf2 : H.IsHypertree (elemTransfer f eh eh1)) :
    @internalPassivity V E O H f = @internalPassivity V E O' H f ∧
      @externalPassivity V E O H f = @externalPassivity V E O' H f := by
  have h10 : H.CanTransferValence f eh1 eh :=
    (hf.canTransferValence_iff_isHypertree hswap.mem_right hswap.mem_left hswap.ne.symm).mpr hf1
  have h01 : H.CanTransferValence f eh eh1 :=
    (hf.canTransferValence_iff_isHypertree hswap.mem_left hswap.mem_right hswap.ne).mpr hf2
  have h1_ip : @IsInternallyPassive V E O H f eh1 :=
    (@isInternallyPassive_iff_exists_canTransferValence V E O H f eh1).mpr
      ⟨eh, hswap.mem_left, hswap.lt, h10⟩
  have h0_ip' : @IsInternallyPassive V E O' H f eh :=
    (@isInternallyPassive_iff_exists_canTransferValence V E O' H f eh).mpr
      ⟨eh1, hswap.mem_right, hswap.lt', h01⟩
  have h1_ep : @IsExternallyPassive V E O H f eh1 :=
    (@isExternallyPassive_iff_exists_canTransferValence V E O H f eh1).mpr
      ⟨eh, hswap.mem_left, hswap.lt, h01⟩
  have h0_ep' : @IsExternallyPassive V E O' H f eh :=
    (@isExternallyPassive_iff_exists_canTransferValence V E O' H f eh).mpr
      ⟨eh1, hswap.mem_right, hswap.lt', h10⟩
  refine ⟨?_, ?_⟩
  · rw [@internalPassivity_def V E O, @internalPassivity_def V E O']
    refine card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne
      (fun e he h0 h1 ↦ hswap.isInternallyPassive_iff_of_ne he h0 h1) (Or.inr ⟨?_, ?_⟩)
    · exact ⟨hswap.isInternallyPassive_right_of_plus hconn hne hf hf1, fun hp' ↦ by
        by_contra hnp
        exact (isInternallyActive_iff_not_passive O' hswap.mem_right).mp
          (hswap.isInternallyActive_right_of_minus hconn hne hf hf2
            ((isInternallyActive_iff_not_passive O hswap.mem_left).mpr hnp)) hp'⟩
    · exact ⟨fun _ ↦ h0_ip', fun _ ↦ h1_ip⟩
  · rw [@externalPassivity_def V E O, @externalPassivity_def V E O']
    refine card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne
      (fun e he h0 h1 ↦ hswap.isExternallyPassive_iff_of_ne he h0 h1) (Or.inr ⟨?_, ?_⟩)
    · exact ⟨hswap.isExternallyPassive_right_of_minus hconn hne hf hf2, fun hp' ↦ by
        by_contra hnp
        exact (isExternallyActive_iff_not_passive O' hswap.mem_right).mp
          (hswap.isExternallyActive_right_of_plus hconn hne hf hf1
            ((isExternallyActive_iff_not_passive O hswap.mem_left).mpr hnp)) hp'⟩
    · exact ⟨fun _ ↦ h0_ep', fun _ ↦ h1_ep⟩

private lemma claim7_internal {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f fstar : E → ℕ} (hf : H.IsHypertree f) (hfstar : H.IsHypertree fstar)
    (hlt : f eh < fstar eh)
    (heq : ∀ d ∈ H.edges, d ≠ eh → d ≠ eh1 → f d = fstar d)
    (hf1 : H.IsHypertree (elemTransfer f eh1 eh))
    (ha1' : @IsInternallyActive V E O' H f eh1) :
    ∀ e ∈ H.edges, O.lt e eh →
      ¬ H.CanTransferValence f eh e ∧ ¬ H.CanTransferValence f eh1 e ∧
      ¬ H.CanTransferValence fstar eh e ∧ ¬ H.CanTransferValence fstar eh1 e := by
  intro e he hlt0
  have hee0 : e ≠ eh := @ne_of_lt _ O.toPreorder _ _ hlt0
  have hee1 : e ≠ eh1 := @ne_of_lt _ O.toPreorder _ _
    (@lt_trans _ O.toPreorder _ _ _ hlt0 hswap.lt)
  have h10 : H.CanTransferValence f eh1 eh :=
    (hf.canTransferValence_iff_isHypertree hswap.mem_right hswap.mem_left hswap.ne.symm).mpr hf1
  have hf_e1_pos : f eh1 ≠ 0 := by have := h10.one_le; omega
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf hfstar hswap.mem_left hswap.mem_right hswap.ne
    hlt heq with ⟨hbal, hlt_e1⟩
  have hnot_f_1e : ¬ H.CanTransferValence f eh1 e := by
    rw [isInternallyActive_iff_not_passive O' hswap.mem_right,
      @isInternallyPassive_iff_exists_canTransferValence V E O'] at ha1'
    exact fun hcv ↦ ha1' ⟨e, he, (hswap.lt_left_iff_lt_right' he).mp hlt0, hcv⟩
  have hex_tight : ∃ E' ⊆ H.edges, e ∈ E' ∧ eh1 ∉ E' ∧ IsTightAt H f E' := by
    have hiff := canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf
      hswap.mem_right he hee1.symm
    by_contra hall; push Not at hall
    exact hnot_f_1e (hiff.mpr ⟨hf_e1_pos, hall⟩)
  rcases hex_tight with ⟨E', hE'sub, heE', he1E', htE'⟩
  have he0E' : eh ∉ E' := fun hc ↦ by
    classical
    have hle := IsHypertree.sum_le_leviExcess hne hfstar hE'sub
    have hsb := Finset.add_sum_erase E' fstar hc
    have hsa := Finset.add_sum_erase E' f hc
    have hrest : ∑ d ∈ E'.erase eh, f d = ∑ d ∈ E'.erase eh, fstar d :=
      Finset.sum_congr rfl fun d hd ↦ by
        rcases Finset.mem_erase.mp hd with ⟨hd0, hdE'⟩
        exact heq d (hE'sub hdE') hd0 (fun hc1 ↦ he1E' (hc1 ▸ hdE'))
    have htf := isTightAt_iff.mp htE'
    omega
  have ht_fstar : IsTightAt H fstar E' := htE'.of_sum_eq <|
    Finset.sum_congr rfl fun d hd ↦ heq d (hE'sub hd) (fun hc ↦ he0E' (hc ▸ hd))
      (fun hc ↦ he1E' (hc ▸ hd))
  refine ⟨fun hcv ↦ ?_, hnot_f_1e, fun hcv ↦ ?_, fun hcv ↦ ?_⟩
  · exact ((canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf
      hswap.mem_left he hee0.symm).mp hcv).2 E' hE'sub heE' he0E' htE'
  · exact ((canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hfstar
      hswap.mem_left he hee0.symm).mp hcv).2 E' hE'sub heE' he0E' ht_fstar
  · exact ((canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hfstar
      hswap.mem_right he hee1.symm).mp hcv).2 E' hE'sub heE' he1E' ht_fstar

private lemma claim8_internal {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f fstar : E → ℕ} (hf : H.IsHypertree f) (hfstar : H.IsHypertree fstar)
    (hlt : f eh < fstar eh)
    (heq : ∀ d ∈ H.edges, d ≠ eh → d ≠ eh1 → f d = fstar d)
    (hf1 : H.IsHypertree (elemTransfer f eh1 eh))
    (ha1' : @IsInternallyActive V E O' H f eh1)
    {e : E} (he : e ∈ H.edges) (he0 : e ≠ eh) (he1 : e ≠ eh1) :
    @IsInternallyActive V E O H f e ↔ @IsInternallyActive V E O H fstar e := by
  have hc7 := claim7_internal hconn hne hswap hf hfstar hlt heq hf1 ha1'
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf hfstar hswap.mem_left hswap.mem_right hswap.ne
    hlt heq with ⟨_, hlt_e1⟩
  rcases @lt_trichotomy _ O e eh with h_lt0 | rfl | h_gt0
  · have h_lt1 : O.lt e eh1 := @lt_trans _ O.toPreorder _ _ _ h_lt0 hswap.lt
    rw [isInternallyActive_iff_not_passive O he, isInternallyActive_iff_not_passive O he,
      @isInternallyPassive_iff_exists_canTransferValence V E O,
      @isInternallyPassive_iff_exists_canTransferValence V E O]
    constructor
    · intro hno ⟨x, hx, hxlt, hcv_star⟩
      have hx0 : O.lt x eh := @lt_trans _ O.toPreorder _ _ _ hxlt h_lt0
      have hx_ne0 : x ≠ eh := @ne_of_lt _ O.toPreorder _ _ hx0
      have hx_ne1 : x ≠ eh1 := @ne_of_lt _ O.toPreorder _ _
        (@lt_trans _ O.toPreorder _ _ _ hx0 hswap.lt)
      have hnot_f : ¬ H.CanTransferValence f e x ∧ ¬ H.CanTransferValence f eh1 x :=
        ⟨fun hc ↦ hno ⟨x, hx, hxlt, hc⟩, (hc7 x hx hx0).2.1⟩
      exact (not_canTransferValence_source_of_lt hconn hne hf hfstar
        hswap.mem_left hswap.mem_right hswap.ne hlt heq he hx he0 he1 hx_ne1
        (@ne_of_gt _ O.toPreorder _ _ hxlt) hnot_f).1 hcv_star
    · intro hno ⟨x, hx, hxlt, hcv_f⟩
      have hx0 : O.lt x eh := @lt_trans _ O.toPreorder _ _ _ hxlt h_lt0
      have hx_ne0 : x ≠ eh := @ne_of_lt _ O.toPreorder _ _ hx0
      have hx_ne1 : x ≠ eh1 := @ne_of_lt _ O.toPreorder _ _
        (@lt_trans _ O.toPreorder _ _ _ hx0 hswap.lt)
      have hnot_star : ¬ H.CanTransferValence fstar e x ∧ ¬ H.CanTransferValence fstar eh x :=
        ⟨fun hc ↦ hno ⟨x, hx, hxlt, hc⟩, (hc7 x hx hx0).2.2.1⟩
      exact (not_canTransferValence_source_of_lt hconn hne hfstar hf
        hswap.mem_right hswap.mem_left hswap.ne.symm hlt_e1
        (fun d hd h1' h0' ↦ (heq d hd h0' h1').symm) he hx he1 he0 hx_ne0
        (@ne_of_gt _ O.toPreorder _ _ hxlt) hnot_star).1 hcv_f
  · exact False.elim (he0 rfl)
  · have h_gt1 : O.lt eh1 e := by
      rcases @lt_trichotomy _ O e eh1 with hlt1 | rfl | hgt1
      · exact False.elim (hswap.2.2.2.1 e he ⟨h_gt0, hlt1⟩)
      · exact False.elim (he1 rfl)
      · exact hgt1
    exact @isInternallyActive_iff_of_max_lt V E O H hconn hne f fstar hf hfstar eh eh1
      hswap.mem_left hswap.mem_right hswap.ne hlt heq e
      ((@max_lt_iff E O eh eh1 e).mpr ⟨h_gt0, h_gt1⟩)

/-- In a connected hypergraph `H` (`H.leviGraph.Connected`) with nonempty hyperedges
(`∀ d ∈ H.edges, (H.inc d).Nonempty`), under an adjacent hyperedge swap
`IsAdjacentEdgeSwap H O O' eh eh1`, let `f` and `fstar` be spanning hypertrees of `H` with
`f eh < fstar eh` that agree on all `d ∈ H.edges` distinct from `eh` and `eh1`. If
`¬ H.IsHypertree (elemTransfer f eh eh1)`, `H.IsHypertree (elemTransfer f eh1 eh)`,
`¬ H.IsHypertree (elemTransfer fstar eh1 eh)`, and `H.IsHypertree (elemTransfer fstar eh eh1)`,
then `X ^ (internalPassivity O f) + X ^ (internalPassivity O fstar) =
X ^ (internalPassivity O' f) + X ^ (internalPassivity O' fstar)`. -/
theorem IsAdjacentEdgeSwap.pair_internalPassivity_sum_eq {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f fstar : E → ℕ} (hf : H.IsHypertree f) (hfstar : H.IsHypertree fstar)
    (hlt : f eh < fstar eh) (heq : ∀ d ∈ H.edges, d ≠ eh → d ≠ eh1 → f d = fstar d)
    (hf_min : ¬ H.IsHypertree (elemTransfer f eh eh1))
    (hf_plus : H.IsHypertree (elemTransfer f eh1 eh))
    (hfstar_max : ¬ H.IsHypertree (elemTransfer fstar eh1 eh))
    (hfstar_minus : H.IsHypertree (elemTransfer fstar eh eh1)) :
    (Polynomial.X : Polynomial ℤ) ^ (@internalPassivity V E O H f) +
        (Polynomial.X : Polynomial ℤ) ^ (@internalPassivity V E O H fstar) =
      (Polynomial.X : Polynomial ℤ) ^ (@internalPassivity V E O' H f) +
        (Polynomial.X : Polynomial ℤ) ^ (@internalPassivity V E O' H fstar) := by
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf hfstar hswap.mem_left hswap.mem_right hswap.ne
    hlt heq with ⟨_, hlt_e1⟩
  have hf_10 : H.CanTransferValence f eh1 eh :=
    (hf.canTransferValence_iff_isHypertree hswap.mem_right hswap.mem_left hswap.ne.symm).mpr hf_plus
  have hfs_01 : H.CanTransferValence fstar eh eh1 :=
    (hfstar.canTransferValence_iff_isHypertree
      hswap.mem_left hswap.mem_right hswap.ne).mpr hfstar_minus
  by_cases ha1' : @IsInternallyActive V E O' H f eh1
  · have hc7 := claim7_internal hconn hne hswap hf hfstar hlt heq hf_plus ha1'
    have hE2_f_fs : ∀ e ∈ H.edges, e ≠ eh → e ≠ eh1 →
        (@IsInternallyPassive V E O H f e ↔ @IsInternallyPassive V E O' H fstar e) :=
      fun e he h0 h1 ↦ by
        rw [← not_iff_not, ← isInternallyActive_iff_not_passive O he,
          ← isInternallyActive_iff_not_passive O' he]
        exact (claim8_internal hconn hne hswap hf hfstar hlt heq hf_plus ha1' he h0 h1).trans
          (hswap.isInternallyActive_iff_of_ne he h0 h1)
    have hE2_f'_fs : ∀ e ∈ H.edges, e ≠ eh → e ≠ eh1 →
        (@IsInternallyPassive V E O' H f e ↔ @IsInternallyPassive V E O H fstar e) :=
      fun e he h0 h1 ↦ (hswap.isInternallyPassive_iff_of_ne he h0 h1).symm.trans <| by
        rw [← not_iff_not, ← isInternallyActive_iff_not_passive O he,
          ← isInternallyActive_iff_not_passive O he]
        exact claim8_internal hconn hne hswap hf hfstar hlt heq hf_plus ha1' he h0 h1
    have hp_f_0 : ¬ @IsInternallyPassive V E O H f eh := by
      rw [@isInternallyPassive_iff_exists_canTransferValence V E O]
      rintro ⟨x, hx, hxlt, hcv⟩; exact (hc7 x hx hxlt).1 hcv
    have hp_f_1 : @IsInternallyPassive V E O H f eh1 :=
      (@isInternallyPassive_iff_exists_canTransferValence V E O H f eh1).mpr
        ⟨eh, hswap.mem_left, hswap.lt, hf_10⟩
    have hp_fs_0' : @IsInternallyPassive V E O' H fstar eh :=
      (@isInternallyPassive_iff_exists_canTransferValence V E O' H fstar eh).mpr
        ⟨eh1, hswap.mem_right, hswap.lt', hfs_01⟩
    have hp_fs_1' : ¬ @IsInternallyPassive V E O' H fstar eh1 := by
      rw [@isInternallyPassive_iff_exists_canTransferValence V E O']
      rintro ⟨x, hx, hxlt', hcv⟩
      exact (hc7 x hx ((hswap.lt_left_iff_lt_right' hx).mpr hxlt')).2.2.2 hcv
    have hp_f_0' : ¬ @IsInternallyPassive V E O' H f eh :=
      (isInternallyActive_iff_not_passive O' hswap.mem_left).mp <|
        hswap.isInternallyActive_left_of_not_minus hf hf_min
          ((isInternallyActive_iff_not_passive O hswap.mem_left).mpr hp_f_0)
    have hp_f_1' : ¬ @IsInternallyPassive V E O' H f eh1 :=
      (isInternallyActive_iff_not_passive O' hswap.mem_right).mp ha1'
    have hp_fs_0 : ¬ @IsInternallyPassive V E O H fstar eh := by
      rw [@isInternallyPassive_iff_exists_canTransferValence V E O]
      rintro ⟨x, hx, hxlt, hcv⟩; exact (hc7 x hx hxlt).2.2.1 hcv
    have hp_fs_1 : ¬ @IsInternallyPassive V E O H fstar eh1 :=
      (isInternallyActive_iff_not_passive O hswap.mem_right).mp <|
        hswap.symm.isInternallyActive_left_of_not_minus hfstar hfstar_max
          ((isInternallyActive_iff_not_passive O' hswap.mem_right).mpr hp_fs_1')
    have heq1 : @internalPassivity V E O H f = @internalPassivity V E O' H fstar := by
      rw [@internalPassivity_def V E O, @internalPassivity_def V E O']
      exact card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne hE2_f_fs
        (Or.inr ⟨iff_of_false hp_f_0 hp_fs_1', iff_of_true hp_f_1 hp_fs_0'⟩)
    have heq2 : @internalPassivity V E O' H f = @internalPassivity V E O H fstar := by
      rw [@internalPassivity_def V E O', @internalPassivity_def V E O]
      exact card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne hE2_f'_fs
        (Or.inl ⟨iff_of_false hp_f_0' hp_fs_0, iff_of_false hp_f_1' hp_fs_1⟩)
    rw [heq1, heq2, add_comm]
  · have hp_f_1' : @IsInternallyPassive V E O' H f eh1 := by
      by_contra hnot; exact ha1' ((isInternallyActive_iff_not_passive O' hswap.mem_right).mpr hnot)
    have hp_f_1 : @IsInternallyPassive V E O H f eh1 :=
      (@isInternallyPassive_iff_exists_canTransferValence V E O H f eh1).mpr
        ⟨eh, hswap.mem_left, hswap.lt, hf_10⟩
    have hp_fs_0' : @IsInternallyPassive V E O' H fstar eh :=
      (@isInternallyPassive_iff_exists_canTransferValence V E O' H fstar eh).mpr
        ⟨eh1, hswap.mem_right, hswap.lt', hfs_01⟩
    have hp_fs_0 : @IsInternallyPassive V E O H fstar eh := by
      rw [@isInternallyPassive_iff_exists_canTransferValence V E O'] at hp_f_1'
      rw [@isInternallyPassive_iff_exists_canTransferValence V E O]
      rcases hp_f_1' with ⟨x, hx, hlt', hcv⟩
      have hx0 : O.lt x eh := (hswap.lt_left_iff_lt_right' hx).mpr hlt'
      exact ⟨x, hx, hx0, canTransferValence_left_of_lt hconn hne hf hfstar
        hswap.mem_left hswap.mem_right hswap.ne hlt heq (@ne_of_lt _ O.toPreorder _ _ hx0) hcv⟩
    have heqf : @internalPassivity V E O H f = @internalPassivity V E O' H f := by
      rw [@internalPassivity_def V E O, @internalPassivity_def V E O']
      exact card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne
        (fun e he h0 h1 ↦ hswap.isInternallyPassive_iff_of_ne he h0 h1)
        (Or.inl ⟨hswap.isInternallyPassive_left_iff_of_not_minus hf hf_min,
          iff_of_true hp_f_1 hp_f_1'⟩)
    have heqfs : @internalPassivity V E O H fstar = @internalPassivity V E O' H fstar := by
      rw [@internalPassivity_def V E O, @internalPassivity_def V E O']
      exact card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne
        (fun e he h0 h1 ↦ hswap.isInternallyPassive_iff_of_ne he h0 h1)
        (Or.inl ⟨iff_of_true hp_fs_0 hp_fs_0',
          (hswap.symm.isInternallyPassive_left_iff_of_not_minus hfstar hfstar_max).symm⟩)
    rw [heqf, heqfs]

private lemma claim7'_external {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f fstar : E → ℕ} (hf : H.IsHypertree f) (hfstar : H.IsHypertree fstar)
    (hlt : f eh < fstar eh)
    (heq : ∀ d ∈ H.edges, d ≠ eh → d ≠ eh1 → f d = fstar d)
    (ha0 : @IsExternallyActive V E O H f eh) :
    ∀ e ∈ H.edges, O.lt e eh →
      ¬ H.CanTransferValence f e eh ∧ ¬ H.CanTransferValence f e eh1 ∧
      ¬ H.CanTransferValence fstar e eh ∧ ¬ H.CanTransferValence fstar e eh1 := by
  intro e he hlt0
  have hee0 : e ≠ eh := @ne_of_lt _ O.toPreorder _ _ hlt0
  have hee1 : e ≠ eh1 := @ne_of_lt _ O.toPreorder _ _
    (@lt_trans _ O.toPreorder _ _ _ hlt0 hswap.lt)
  have hfe_eq : f e = fstar e := heq e he hee0 hee1
  have hnot_f_e0 : ¬ H.CanTransferValence f e eh := by
    rw [isExternallyActive_iff_not_passive O hswap.mem_left,
      @isExternallyPassive_iff_exists_canTransferValence V E O] at ha0
    exact fun hcv ↦ ha0 ⟨e, he, hlt0, hcv⟩
  by_cases hfe0 : f e = 0
  · refine ⟨hnot_f_e0, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := h.one_le; omega
    · have := h.one_le; omega
    · have := h.one_le; omega
  · have hex_tight : ∃ E'' ⊆ H.edges, eh ∈ E'' ∧ e ∉ E'' ∧ IsTightAt H f E'' := by
      have hiff := canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf
        he hswap.mem_left hee0
      by_contra hall; push Not at hall
      exact hnot_f_e0 (hiff.mpr ⟨hfe0, hall⟩)
    rcases hex_tight with ⟨E'', hE''sub, he0E'', heE'', htE''⟩
    have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
    rcases add_eq_and_lt_of_hypertree_pair hV hf hfstar hswap.mem_left hswap.mem_right hswap.ne
      hlt heq with ⟨hbal, hlt_e1⟩
    have he1E'' : eh1 ∈ E'' := by
      by_contra he1_not
      classical
      have hle := IsHypertree.sum_le_leviExcess hne hfstar hE''sub
      have hsb := Finset.add_sum_erase E'' fstar he0E''
      have hsa := Finset.add_sum_erase E'' f he0E''
      have hrest : ∑ d ∈ E''.erase eh, f d = ∑ d ∈ E''.erase eh, fstar d :=
        Finset.sum_congr rfl fun d hd ↦ by
          rcases Finset.mem_erase.mp hd with ⟨hd0, hdE''⟩
          exact heq d (hE''sub hdE'') hd0 (fun hc1 ↦ he1_not (hc1 ▸ hdE''))
      have htf := isTightAt_iff.mp htE''
      omega
    have ht_fstar : IsTightAt H fstar E'' := by
      classical
      refine htE''.of_sum_eq ?_
      have hs1 := Finset.add_sum_erase E'' f he0E''
      have he1_er : eh1 ∈ E''.erase eh := Finset.mem_erase.mpr ⟨hswap.ne.symm, he1E''⟩
      have hs2 := Finset.add_sum_erase (E''.erase eh) f he1_er
      have hs3 := Finset.add_sum_erase E'' fstar he0E''
      have hs4 := Finset.add_sum_erase (E''.erase eh) fstar he1_er
      have hrest : ∑ d ∈ (E''.erase eh).erase eh1, f d =
          ∑ d ∈ (E''.erase eh).erase eh1, fstar d :=
        Finset.sum_congr rfl fun d hd ↦ by
          rcases Finset.mem_erase.mp hd with ⟨hd1, hd'⟩
          rcases Finset.mem_erase.mp hd' with ⟨hd0, hdE''⟩
          exact heq d (hE''sub hdE'') hd0 hd1
      omega
    refine ⟨hnot_f_e0, fun hcv ↦ ?_, fun hcv ↦ ?_, fun hcv ↦ ?_⟩
    · exact ((canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hf
        he hswap.mem_right hee1).mp hcv).2 E'' hE''sub he1E'' heE'' htE''
    · exact ((canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hfstar
        he hswap.mem_left hee0).mp hcv).2 E'' hE''sub he0E'' heE'' ht_fstar
    · exact ((canTransferValence_iff_ne_zero_and_forall_not_isTightAt hconn hne hfstar
        he hswap.mem_right hee1).mp hcv).2 E'' hE''sub he1E'' heE'' ht_fstar

private lemma claim8'_external {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f fstar : E → ℕ} (hf : H.IsHypertree f) (hfstar : H.IsHypertree fstar)
    (hlt : f eh < fstar eh)
    (heq : ∀ d ∈ H.edges, d ≠ eh → d ≠ eh1 → f d = fstar d)
    (ha0 : @IsExternallyActive V E O H f eh)
    {e : E} (he : e ∈ H.edges) (he0 : e ≠ eh) (he1 : e ≠ eh1) :
    @IsExternallyActive V E O H f e ↔ @IsExternallyActive V E O H fstar e := by
  have hc7' := claim7'_external hconn hne hswap hf hfstar hlt heq ha0
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf hfstar hswap.mem_left hswap.mem_right hswap.ne
    hlt heq with ⟨_, hlt_e1⟩
  rcases @lt_trichotomy _ O e eh with h_lt0 | rfl | h_gt0
  · rw [isExternallyActive_iff_not_passive O he, isExternallyActive_iff_not_passive O he,
      @isExternallyPassive_iff_exists_canTransferValence V E O,
      @isExternallyPassive_iff_exists_canTransferValence V E O]
    constructor
    · intro hno ⟨x, hx, hxlt, hcv_star⟩
      have hx0 : O.lt x eh := @lt_trans _ O.toPreorder _ _ _ hxlt h_lt0
      have hnot_f : ¬ H.CanTransferValence f x eh ∧ ¬ H.CanTransferValence f x e :=
        ⟨(hc7' x hx hx0).1, fun hc ↦ hno ⟨x, hx, hxlt, hc⟩⟩
      exact (not_canTransferValence_target_of_lt hconn hne hf hfstar
        hswap.mem_left hswap.mem_right hswap.ne hlt heq hx he
        (@ne_of_lt _ O.toPreorder _ _ hx0)
        (@ne_of_lt _ O.toPreorder _ _ (@lt_trans _ O.toPreorder _ _ _ hx0 hswap.lt))
        (@ne_of_lt _ O.toPreorder _ _ hxlt) hnot_f).2 hcv_star
    · intro hno ⟨x, hx, hxlt, hcv_f⟩
      have hx0 : O.lt x eh := @lt_trans _ O.toPreorder _ _ _ hxlt h_lt0
      have hnot_star : ¬ H.CanTransferValence fstar x eh1 ∧ ¬ H.CanTransferValence fstar x e :=
        ⟨(hc7' x hx hx0).2.2.2, fun hc ↦ hno ⟨x, hx, hxlt, hc⟩⟩
      exact (not_canTransferValence_target_of_lt hconn hne hfstar hf
        hswap.mem_right hswap.mem_left hswap.ne.symm hlt_e1
        (fun d hd h1' h0' ↦ (heq d hd h0' h1').symm) hx he
        (@ne_of_lt _ O.toPreorder _ _ (@lt_trans _ O.toPreorder _ _ _ hx0 hswap.lt))
        (@ne_of_lt _ O.toPreorder _ _ hx0) (@ne_of_lt _ O.toPreorder _ _ hxlt) hnot_star).2 hcv_f
  · exact False.elim (he0 rfl)
  · have h_gt1 : O.lt eh1 e := by
      rcases @lt_trichotomy _ O e eh1 with hlt1 | rfl | hgt1
      · exact False.elim (hswap.2.2.2.1 e he ⟨h_gt0, hlt1⟩)
      · exact False.elim (he1 rfl)
      · exact hgt1
    exact @isExternallyActive_iff_of_max_lt V E O H hconn hne f fstar hf hfstar eh eh1
      hswap.mem_left hswap.mem_right hswap.ne hlt heq e
      ((@max_lt_iff E O eh eh1 e).mpr ⟨h_gt0, h_gt1⟩)

/-- In a connected hypergraph `H` (`H.leviGraph.Connected`) with nonempty hyperedges
(`∀ d ∈ H.edges, (H.inc d).Nonempty`), under an adjacent hyperedge swap
`IsAdjacentEdgeSwap H O O' eh eh1`, let `f` and `fstar` be spanning hypertrees of `H` with
`f eh < fstar eh` that agree on all `d ∈ H.edges` distinct from `eh` and `eh1`. If
`¬ H.IsHypertree (elemTransfer f eh eh1)`, `H.IsHypertree (elemTransfer f eh1 eh)`,
`¬ H.IsHypertree (elemTransfer fstar eh1 eh)`, and `H.IsHypertree (elemTransfer fstar eh eh1)`,
then `X ^ (externalPassivity O f) + X ^ (externalPassivity O fstar) =
X ^ (externalPassivity O' f) + X ^ (externalPassivity O' fstar)`. -/
theorem IsAdjacentEdgeSwap.pair_externalPassivity_sum_eq {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ d ∈ H.edges, (H.inc d).Nonempty)
    {O O' : LinearOrder E} {eh eh1 : E} (hswap : IsAdjacentEdgeSwap H O O' eh eh1)
    {f fstar : E → ℕ} (hf : H.IsHypertree f) (hfstar : H.IsHypertree fstar)
    (hlt : f eh < fstar eh) (heq : ∀ d ∈ H.edges, d ≠ eh → d ≠ eh1 → f d = fstar d)
    (hf_min : ¬ H.IsHypertree (elemTransfer f eh eh1))
    (hf_plus : H.IsHypertree (elemTransfer f eh1 eh))
    (hfstar_max : ¬ H.IsHypertree (elemTransfer fstar eh1 eh))
    (hfstar_minus : H.IsHypertree (elemTransfer fstar eh eh1)) :
    (Polynomial.X : Polynomial ℤ) ^ (@externalPassivity V E O H f) +
        (Polynomial.X : Polynomial ℤ) ^ (@externalPassivity V E O H fstar) =
      (Polynomial.X : Polynomial ℤ) ^ (@externalPassivity V E O' H f) +
        (Polynomial.X : Polynomial ℤ) ^ (@externalPassivity V E O' H fstar) := by
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  rcases add_eq_and_lt_of_hypertree_pair hV hf hfstar hswap.mem_left hswap.mem_right hswap.ne
    hlt heq with ⟨_, hlt_e1⟩
  have hf_10 : H.CanTransferValence f eh1 eh :=
    (hf.canTransferValence_iff_isHypertree hswap.mem_right hswap.mem_left hswap.ne.symm).mpr hf_plus
  have hfs_01 : H.CanTransferValence fstar eh eh1 :=
    (hfstar.canTransferValence_iff_isHypertree
      hswap.mem_left hswap.mem_right hswap.ne).mpr hfstar_minus
  by_cases ha0 : @IsExternallyActive V E O H f eh
  · have hc7' := claim7'_external hconn hne hswap hf hfstar hlt heq ha0
    have hE2_f_fs : ∀ e ∈ H.edges, e ≠ eh → e ≠ eh1 →
        (@IsExternallyPassive V E O H f e ↔ @IsExternallyPassive V E O' H fstar e) :=
      fun e he h0 h1 ↦ by
        rw [← not_iff_not, ← isExternallyActive_iff_not_passive O he,
          ← isExternallyActive_iff_not_passive O' he]
        exact (claim8'_external hconn hne hswap hf hfstar hlt heq ha0 he h0 h1).trans
          (hswap.isExternallyActive_iff_of_ne he h0 h1)
    have hE2_f'_fs : ∀ e ∈ H.edges, e ≠ eh → e ≠ eh1 →
        (@IsExternallyPassive V E O' H f e ↔ @IsExternallyPassive V E O H fstar e) :=
      fun e he h0 h1 ↦ (hswap.isExternallyPassive_iff_of_ne he h0 h1).symm.trans <| by
        rw [← not_iff_not, ← isExternallyActive_iff_not_passive O he,
          ← isExternallyActive_iff_not_passive O he]
        exact claim8'_external hconn hne hswap hf hfstar hlt heq ha0 he h0 h1
    have hp_f_0 : ¬ @IsExternallyPassive V E O H f eh :=
      (isExternallyActive_iff_not_passive O hswap.mem_left).mp ha0
    have hp_f_1 : ¬ @IsExternallyPassive V E O H f eh1 := by
      rw [@isExternallyPassive_iff_exists_canTransferValence V E O]
      rintro ⟨x, hx, hxlt, hcv⟩
      by_cases hxe : x = eh
      · subst hxe
        exact hf_min ((hf.canTransferValence_iff_isHypertree
          hswap.mem_left hswap.mem_right hswap.ne).mp hcv)
      · have hx0 : O.lt x eh := by
          rcases @lt_trichotomy _ O x eh with h | rfl | h
          · exact h
          · exact False.elim (hxe rfl)
          · exact False.elim (hswap.2.2.2.1 x hx ⟨h, hxlt⟩)
        exact (hc7' x hx hx0).2.1 hcv
    have hp_f_0' : @IsExternallyPassive V E O' H f eh :=
      (@isExternallyPassive_iff_exists_canTransferValence V E O' H f eh).mpr
        ⟨eh1, hswap.mem_right, hswap.lt', hf_10⟩
    have hp_f_1' : ¬ @IsExternallyPassive V E O' H f eh1 := by
      rw [@isExternallyPassive_iff_exists_canTransferValence V E O']
      rintro ⟨x, hx, hxlt', hcv⟩
      exact (hc7' x hx ((hswap.lt_left_iff_lt_right' hx).mpr hxlt')).2.1 hcv
    have hp_fs_0 : ¬ @IsExternallyPassive V E O H fstar eh := by
      rw [@isExternallyPassive_iff_exists_canTransferValence V E O]
      rintro ⟨x, hx, hxlt, hcv⟩; exact (hc7' x hx hxlt).2.2.1 hcv
    have hp_fs_1 : @IsExternallyPassive V E O H fstar eh1 :=
      (@isExternallyPassive_iff_exists_canTransferValence V E O H fstar eh1).mpr
        ⟨eh, hswap.mem_left, hswap.lt, hfs_01⟩
    have hp_fs_1' : ¬ @IsExternallyPassive V E O' H fstar eh1 := by
      rw [@isExternallyPassive_iff_exists_canTransferValence V E O']
      rintro ⟨x, hx, hxlt', hcv⟩
      exact (hc7' x hx ((hswap.lt_left_iff_lt_right' hx).mpr hxlt')).2.2.2 hcv
    have hp_fs_0' : ¬ @IsExternallyPassive V E O' H fstar eh := by
      rw [@isExternallyPassive_iff_exists_canTransferValence V E O']
      rintro ⟨x, hx, hxlt', hcv⟩
      by_cases hxe1 : x = eh1
      · subst hxe1
        exact hfstar_max ((hfstar.canTransferValence_iff_isHypertree
          hswap.mem_right hswap.mem_left hswap.ne.symm).mp hcv)
      · have hx1' : O'.lt x eh1 := by
          rcases @lt_trichotomy _ O' x eh1 with h | rfl | h
          · exact h
          · exact False.elim (hxe1 rfl)
          · exact False.elim (hswap.symm.2.2.2.1 x hx ⟨h, hxlt'⟩)
        exact (hc7' x hx ((hswap.lt_left_iff_lt_right' hx).mpr hx1')).2.2.1 hcv
    have heq1 : @externalPassivity V E O H f = @externalPassivity V E O' H fstar := by
      rw [@externalPassivity_def V E O, @externalPassivity_def V E O']
      exact card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne hE2_f_fs
        (Or.inl ⟨iff_of_false hp_f_0 hp_fs_0', iff_of_false hp_f_1 hp_fs_1'⟩)
    have heq2 : @externalPassivity V E O' H f = @externalPassivity V E O H fstar := by
      rw [@externalPassivity_def V E O', @externalPassivity_def V E O]
      exact card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne hE2_f'_fs
        (Or.inr ⟨iff_of_true hp_f_0' hp_fs_1, iff_of_false hp_f_1' hp_fs_0⟩)
    rw [heq1, heq2, add_comm]
  · have hp_f_0 : @IsExternallyPassive V E O H f eh := by
      by_contra hnot; exact ha0 ((isExternallyActive_iff_not_passive O hswap.mem_left).mpr hnot)
    have hp_f_0' : @IsExternallyPassive V E O' H f eh :=
      (@isExternallyPassive_iff_exists_canTransferValence V E O' H f eh).mpr
        ⟨eh1, hswap.mem_right, hswap.lt', hf_10⟩
    have hp_fs_1 : @IsExternallyPassive V E O H fstar eh1 :=
      (@isExternallyPassive_iff_exists_canTransferValence V E O H fstar eh1).mpr
        ⟨eh, hswap.mem_left, hswap.lt, hfs_01⟩
    have hp_fs_1' : @IsExternallyPassive V E O' H fstar eh1 := by
      rw [@isExternallyPassive_iff_exists_canTransferValence V E O] at hp_f_0
      rw [@isExternallyPassive_iff_exists_canTransferValence V E O']
      rcases hp_f_0 with ⟨x, hx, hx_lt, hcv⟩
      exact ⟨x, hx, (hswap.lt_left_iff_lt_right' hx).mp hx_lt,
        canTransferValence_right_of_lt hconn hne hf hfstar
          hswap.mem_left hswap.mem_right hswap.ne hlt heq
          (@ne_of_lt _ O.toPreorder _ _ (@lt_trans _ O.toPreorder _ _ _ hx_lt hswap.lt)) hcv⟩
    have heqf : @externalPassivity V E O H f = @externalPassivity V E O' H f := by
      rw [@externalPassivity_def V E O, @externalPassivity_def V E O']
      exact card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne
        (fun e he h0 h1 ↦ hswap.isExternallyPassive_iff_of_ne he h0 h1)
        (Or.inl ⟨iff_of_true hp_f_0 hp_f_0',
          hswap.isExternallyPassive_right_iff_of_not_minus hf hf_min⟩)
    have heqfs : @externalPassivity V E O H fstar = @externalPassivity V E O' H fstar := by
      rw [@externalPassivity_def V E O, @externalPassivity_def V E O']
      exact card_filter_eq_of_pair_swap hswap.mem_left hswap.mem_right hswap.ne
        (fun e he h0 h1 ↦ hswap.isExternallyPassive_iff_of_ne he h0 h1)
        (Or.inl ⟨hswap.isExternallyPassive_left_iff_of_not_plus hfstar hfstar_max,
          iff_of_true hp_fs_1 hp_fs_1'⟩)
    rw [heqf, heqfs]

end AdjacentCases

end Papers.arxiv_2201_12496
