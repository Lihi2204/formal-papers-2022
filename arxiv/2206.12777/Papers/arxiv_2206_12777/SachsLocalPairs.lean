module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Jun Yuan, Shaowei Sun, Dijian Wang,
   "Hermitian adjacency matrices of mixed multigraphs", arXiv:2206.12777 (v1),
   https://arxiv.org/abs/2206.12777. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2206_12777.SachsPermWalks

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin

/-!
# Valid Permutation-Edge Pairs and Local Cycle-Factor Sums

Factorization of the permutation expansion of $c_i$ into valid `(σ, φ)` pairs and exact evaluation
of the local sums over cycle factors of isolated-edge ($K_2$) and cycle ($C_k$, $k \ge 2$)
components, supporting Theorem 2.1 of Bo-Jun Yuan, Shaowei Sun, and Dijian Wang,
*Hermitian adjacency matrices of mixed multigraphs* (`arXiv:2206.12777v1`).

## Main declarations

* `Papers.arxiv_2206_12777.edgeVal`, `Papers.arxiv_2206_12777.isValidEdgeAt`,
  `Papers.arxiv_2206_12777.validPairs`: valid permutation and oriented-edge assignments for $c_i$.
* `Papers.arxiv_2206_12777.charpolyCoeff_eq_sum_validPairs`: expansion of $c_i$ over
  `validPairs M i`.
* `Papers.arxiv_2206_12777.IsLocalPair`, `Papers.arxiv_2206_12777.localPairs`: local cycle
  permutations and edge assignments supported on a subgraph $K$.
* `Papers.arxiv_2206_12777.localPairs_sum_of_isIsolatedEdgeGraph`,
  `Papers.arxiv_2206_12777.localPairs_sum_of_isCycleGraph`: evaluation of the local sum as $1$
  on an isolated edge and $\nu(C)$ on a cycle component.

## Source correspondence

* Section 2.1, Theorem 2.1 `\label{cha}` (lines 237–242): valid-pair expansion and local
  component sums ($1$ for $K_2$ and $\nu(C)$ for $C_k$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12777

open Set
open scoped Graph Matrix Polynomial

universe u v

/-! ### Valid Permutation-Edge Assignments -/

section ValidPairsAndLocal

variable {α : Type u} {β : Type v}

/-- Contribution of a single vertex assignment `φ x` under permutation `σ` to `M`. -/
@[expose] noncomputable def edgeVal (M : MixedMultigraph α β) (σ : Equiv.Perm M.vertexSet)
    (x : M.vertexSet) : Option β → ℂ
  | none => 1
  | some e => M.edgeWeight e x.1 (σ x).1

@[simp] theorem edgeVal_none (M : MixedMultigraph α β) (σ : Equiv.Perm M.vertexSet)
    (x : M.vertexSet) : edgeVal M σ x none = 1 := rfl

@[simp] theorem edgeVal_some (M : MixedMultigraph α β) (σ : Equiv.Perm M.vertexSet)
    (x : M.vertexSet) (e : β) : edgeVal M σ x (some e) = M.edgeWeight e x.1 (σ x).1 := rfl

/-- Compatibility predicate linking a vertex assignment `o : Option β` at `x` to `σ`. -/
def isValidEdgeAt (M : MixedMultigraph α β) [Fintype M.vertexSet] [DecidableEq M.vertexSet]
    (σ : Equiv.Perm M.vertexSet) (x : M.vertexSet) : Option β → Prop
  | none => x ∉ σ.support
  | some e => x ∈ σ.support ∧ M.underlyingGraph.IsLink e x.1 (σ x).1

@[simp] theorem isValidEdgeAt_none (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] (σ : Equiv.Perm M.vertexSet) (x : M.vertexSet) :
    isValidEdgeAt M σ x none ↔ x ∉ σ.support := Iff.rfl

@[simp] theorem isValidEdgeAt_some (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] (σ : Equiv.Perm M.vertexSet) (x : M.vertexSet) (e : β) :
    isValidEdgeAt M σ x (some e) ↔ x ∈ σ.support ∧ M.underlyingGraph.IsLink e x.1 (σ x).1 :=
  Iff.rfl

/-- Finite set of edges of `M`. -/
noncomputable def EFin (M : MixedMultigraph α β) [Finite M.edgeSet] : Finset β :=
  (M.edgeSet_def ▸ Set.toFinite M.edgeSet).toFinset

@[simp] theorem mem_EFin {M : MixedMultigraph α β} [Finite M.edgeSet] {e : β} :
    e ∈ EFin M ↔ e ∈ E(M.underlyingGraph) := by
  simp [EFin]

/-- Finite set of candidate `Option β` edge labels in `M`. -/
noncomputable def optFin (M : MixedMultigraph α β) [Finite M.edgeSet]
    [DecidableEq β] : Finset (Option β) :=
  insert none ((EFin M).image some)

theorem mem_optFin_iff {M : MixedMultigraph α β} [Finite M.edgeSet] [DecidableEq β]
    {o : Option β} : o ∈ optFin M ↔ o = none ∨ ∃ e ∈ E(M.underlyingGraph), o = some e := by
  simp only [optFin, Finset.mem_insert, Finset.mem_image, mem_EFin]
  constructor
  · rintro (rfl | ⟨e, he, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, he, rfl⟩
  · rintro (rfl | ⟨e, he, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, he, rfl⟩

/-- Finite set of valid pairs `(σ, φ)` of support size `i` contributing to `c_i`. -/
noncomputable def validPairs (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] [Finite M.edgeSet] [DecidableEq β] (i : ℕ) :
    Finset (Equiv.Perm M.vertexSet × (M.vertexSet → Option β)) :=
  @Finset.filter (Equiv.Perm M.vertexSet × (M.vertexSet → Option β))
    (fun p ↦ ∀ x, isValidEdgeAt M p.1 x (p.2 x)) (Classical.decPred _)
    ((Finset.univ.filter fun σ : Equiv.Perm M.vertexSet ↦ σ.support.card = i) ×ˢ
      (Fintype.piFinset fun _ : M.vertexSet ↦ optFin M))

theorem mem_validPairs (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] [Finite M.edgeSet] [DecidableEq β] {i : ℕ}
    {p : Equiv.Perm M.vertexSet × (M.vertexSet → Option β)} :
    p ∈ validPairs M i ↔ p.1.support.card = i ∧ ∀ x, isValidEdgeAt M p.1 x (p.2 x) := by
  simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, mem_optFin_iff]
  refine ⟨fun ⟨⟨hc, _⟩, hv⟩ ↦ ⟨hc, hv⟩, fun ⟨hc, hv⟩ ↦ ⟨⟨hc, fun x ↦ ?_⟩, hv⟩⟩
  cases hx : p.2 x with
  | none => exact Or.inl rfl
  | some e =>
    have hve := hv x
    rw [hx] at hve
    exact Or.inr ⟨e, hve.2.edge_mem, rfl⟩

/-- Expansion of `M.charpolyCoeff i` as a sum over `validPairs M i`. -/
theorem charpolyCoeff_eq_sum_validPairs (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] [Finite M.edgeSet] [DecidableEq β]
    (i : ℕ) (hi : i ≤ M.order) :
    M.charpolyCoeff i =
      ∑ p ∈ validPairs M i,
        (-1 : ℂ) ^ p.1.cycleFactorsFinset.card * ∏ x : M.vertexSet, edgeVal M p.1 x (p.2 x) := by
  classical
  have hcp := charpolyCoeff_eq_sum_perm M i hi
  have h1 : Classical.decEq M.vertexSet = ‹DecidableEq M.vertexSet› := Subsingleton.elim _ _
  have h2 : Fintype.ofFinite M.vertexSet = ‹Fintype M.vertexSet› := Subsingleton.elim _ _
  dsimp only at hcp
  rw [h1, h2] at hcp
  rw [hcp]
  let t : Equiv.Perm M.vertexSet → M.vertexSet → Finset (Option β) :=
    fun σ x ↦ (optFin M).filter (isValidEdgeAt M σ x)
  have hprod : ∀ σ : Equiv.Perm M.vertexSet,
      ∏ x ∈ σ.support, M.hermitianAdjMatrix x (σ x) =
        ∏ x : M.vertexSet, ∑ o ∈ t σ x, edgeVal M σ x o := by
    intro σ
    rw [← Finset.prod_ite_mem_eq σ.support (fun x ↦ M.hermitianAdjMatrix x (σ x))]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hfinE : E(M.underlyingGraph).Finite := M.edgeSet_def ▸ Set.toFinite M.edgeSet
    by_cases hx : x ∈ σ.support
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), M.hermitianAdjMatrix_apply_eq_sum_edgeWeight]
      refine Finset.sum_bij (fun e _ ↦ some e)
        (fun e he ↦ Finset.mem_filter.mpr ⟨mem_optFin_iff.mpr
          (Or.inr ⟨e, ((M.underlyingGraph.mem_linkEdgeSet_iff _ _ _).mp
            ((M.underlyingGraph.finite_linkEdgeSet hfinE x.1 (σ x).1).mem_toFinset.mp he)).edge_mem,
            rfl⟩),
          ⟨hx, (M.underlyingGraph.mem_linkEdgeSet_iff _ _ _).mp
            ((M.underlyingGraph.finite_linkEdgeSet hfinE x.1 (σ x).1).mem_toFinset.mp he)⟩⟩)
        (fun _ _ _ _ h ↦ Option.some.inj h)
        (fun o ho ↦ by
          rcases Finset.mem_filter.mp ho with ⟨_, hve⟩
          cases o with
          | none => exact absurd hx (show x ∉ σ.support from hve)
          | some e =>
            exact ⟨e, (M.underlyingGraph.finite_linkEdgeSet hfinE x.1 (σ x).1).mem_toFinset.mpr
              ((M.underlyingGraph.mem_linkEdgeSet_iff _ _ _).mpr hve.2), rfl⟩)
        (fun _ _ ↦ rfl)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      have hts : t σ x = {none} := by
        ext o; simp only [t, Finset.mem_filter, mem_optFin_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hve⟩
          cases o with
          | none => rfl
          | some _ => exact absurd hve.1 hx
        · rintro rfl; exact ⟨Or.inl rfl, hx⟩
      rw [hts, Finset.sum_singleton, edgeVal]
  simp_rw [hprod, Finset.prod_univ_sum, Finset.mul_sum]
  trans ∑ p ∈ (Finset.univ.filter fun σ : Equiv.Perm M.vertexSet ↦ σ.support.card = i).sigma
      (fun σ ↦ Fintype.piFinset (t σ)),
      (-1 : ℂ) ^ p.1.cycleFactorsFinset.card * ∏ x : M.vertexSet, edgeVal M p.1 x (p.2 x)
  · rw [Finset.sum_sigma]
  refine Finset.sum_bij (fun p _ ↦ (p.1, p.2))
    (fun ⟨σ, φ⟩ hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hp
      exact (mem_validPairs M).mpr ⟨hp.1.2, fun x ↦ (Finset.mem_filter.mp (hp.2 x)).2⟩)
    (fun ⟨σ₁, φ₁⟩ _ ⟨σ₂, φ₂⟩ _ heq ↦ by
      cases (Prod.mk.inj heq).1; cases (Prod.mk.inj heq).2; rfl)
    (fun ⟨σ, φ⟩ hmem ↦ by
      obtain ⟨hcard, hv⟩ := (mem_validPairs M).mp hmem
      refine ⟨⟨σ, φ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩,
        Fintype.mem_piFinset.mpr fun x ↦ Finset.mem_filter.mpr ⟨?_, hv x⟩⟩, rfl⟩
      dsimp only
      have hvx : isValidEdgeAt M σ x (φ x) := hv x
      cases hφx : φ x with
      | none => exact mem_optFin_iff.mpr (Or.inl rfl)
      | some e =>
        rw [hφx] at hvx
        exact mem_optFin_iff.mpr (Or.inr ⟨e, hvx.2.edge_mem, rfl⟩))
    (fun _ _ ↦ rfl)

/-- Predicate asserting `(c, φ)` is a local cyclic permutation with edge assignment realizing
`K`. -/
def IsLocalPair (M : MixedMultigraph α β) [Fintype M.vertexSet] [DecidableEq M.vertexSet]
    (K : Graph α β) (c : Equiv.Perm M.vertexSet) (φ : M.vertexSet → Option β) : Prop :=
  c.IsCycle ∧
  (∀ x : M.vertexSet, x ∈ c.support ↔ x.1 ∈ V(K)) ∧
  (∀ x : M.vertexSet, match φ x with
    | none => x ∉ c.support
    | some e => x ∈ c.support ∧ K.IsLink e x.1 (c x).1) ∧
  (E(K) = {e : β | ∃ x ∈ c.support, φ x = some e})

theorem isLocalPair_def (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] (K : Graph α β) (c : Equiv.Perm M.vertexSet)
    (φ : M.vertexSet → Option β) :
    IsLocalPair M K c φ ↔ c.IsCycle ∧
      (∀ x : M.vertexSet, x ∈ c.support ↔ x.1 ∈ V(K)) ∧
      (∀ x : M.vertexSet, match φ x with
        | none => x ∉ c.support
        | some e => x ∈ c.support ∧ K.IsLink e x.1 (c x).1) ∧
      (E(K) = {e : β | ∃ x ∈ c.support, φ x = some e}) :=
  Iff.rfl

/-- Finite set of all local `(c, φ)` pairs realizing component `K` inside `M`. -/
noncomputable def localPairs (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] [Finite M.edgeSet] [DecidableEq β] (K : Graph α β) :
    Finset (Equiv.Perm M.vertexSet × (M.vertexSet → Option β)) :=
  @Finset.filter (Equiv.Perm M.vertexSet × (M.vertexSet → Option β))
    (fun p ↦ IsLocalPair M K p.1 p.2) (Classical.decPred _)
    (Finset.univ ×ˢ (Fintype.piFinset fun _ : M.vertexSet ↦ optFin M))

theorem mem_localPairs (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] [Finite M.edgeSet] [DecidableEq β] {K : Graph α β}
    (hKM : K ≤ M.underlyingGraph) {p : Equiv.Perm M.vertexSet × (M.vertexSet → Option β)} :
    p ∈ localPairs M K ↔ IsLocalPair M K p.1 p.2 := by
  simp only [localPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, mem_optFin_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun x ↦ ?_, h⟩⟩
  have hx := h.2.2.1 x
  cases hφ : p.2 x with
  | none => exact Or.inl rfl
  | some e =>
    rw [hφ] at hx
    exact Or.inr ⟨e, hKM.edgeSet_mono hx.2.edge_mem, rfl⟩

end ValidPairsAndLocal

/-! ### Local Sums on Isolated-Edge and Cycle Components -/

section LocalSums

variable {α : Type u} {β : Type v}

/-- Embed a vertex of `M.underlyingGraph` into `M.vertexSet`. -/
@[expose] def mkV (M : MixedMultigraph α β) {x : α} (hx : x ∈ V(M.underlyingGraph)) : M.vertexSet :=
  ⟨x, M.vertexSet_def ▸ hx⟩

@[simp] theorem mkV_coe (M : MixedMultigraph α β) {x : α} (hx : x ∈ V(M.underlyingGraph)) :
    (mkV M hx).1 = x := rfl

theorem localPair_prod_edgeVal (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {K : Graph α β} {c : Equiv.Perm M.vertexSet}
    {φ : M.vertexSet → Option β} (hloc : IsLocalPair M K c φ) :
    ∏ x : M.vertexSet, edgeVal M c x (φ x) =
      ∏ x ∈ c.support, match φ x with
        | none => 1
        | some e => M.edgeWeight e x.1 (c x).1 := by
  rw [← Finset.prod_subset (Finset.subset_univ c.support)]
  · refine Finset.prod_congr rfl fun x _ ↦ ?_
    cases φ x <;> rfl
  · intro x _ hx
    have hφ := hloc.2.2.1 x
    cases hφx : φ x with
    | none => simp [edgeVal]
    | some e => rw [hφx] at hφ; exact absurd hφ.1 hx

private lemma isCycle_swap {γ : Type*} [DecidableEq γ] {a b : γ} (hab : a ≠ b) :
    (Equiv.swap a b).IsCycle :=
  Equiv.Perm.IsSwap.isCycle ⟨a, b, hab, rfl⟩

/-- Local sum over an isolated-edge component `K` equals `1`. -/
theorem localPairs_sum_of_isIsolatedEdgeGraph (M : MixedMultigraph α β)
    [Fintype M.vertexSet] [DecidableEq M.vertexSet] [Finite M.edgeSet] [DecidableEq β]
    {K : Graph α β} (hKM : K ≤ M.underlyingGraph) (hK : IsIsolatedEdgeGraph K) :
    ∑ p ∈ localPairs M K, ∏ x : M.vertexSet, edgeVal M p.1 x (p.2 x) = 1 := by
  rcases (isIsolatedEdgeGraph_def K).mp hK with ⟨u, v, e, huv, rfl⟩
  let xu : M.vertexSet :=
    mkV M (hKM.vertexSet_mono (by simp [Graph.vertexSet_banana] : u ∈ V(Graph.banana u v {e})))
  let xv : M.vertexSet :=
    mkV M (hKM.vertexSet_mono (by simp [Graph.vertexSet_banana] : v ∈ V(Graph.banana u v {e})))
  have hxne : xu ≠ xv := fun h ↦ huv (congrArg Subtype.val h)
  let c₀ : Equiv.Perm M.vertexSet := Equiv.swap xu xv
  let φ₀ : M.vertexSet → Option β := fun x ↦ if x = xu ∨ x = xv then some e else none
  have hφ0_pos : ∀ {x : M.vertexSet}, (x = xu ∨ x = xv) → φ₀ x = some e := fun hx ↦ by
    dsimp only [φ₀]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hx hn
  have hφ0_neg : ∀ {x : M.vertexSet}, ¬ (x = xu ∨ x = xv) → φ₀ x = none := fun hx ↦ by
    dsimp only [φ₀]; exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hx
  have hsup0 : c₀.support = {xu, xv} := Equiv.Perm.support_swap hxne
  have huniq : localPairs M (Graph.banana u v {e}) = {(c₀, φ₀)} := by
    ext ⟨c, φ⟩
    rw [mem_localPairs M hKM, Finset.mem_singleton]
    constructor
    · intro hloc
      dsimp only at hloc
      have hc_sup : c.support = {xu, xv} := by
        ext x
        simp only [hloc.2.1, Graph.vertexSet_banana, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        rfl
      have hce : c = c₀ := by
        refine Equiv.Perm.ext fun x ↦ ?_
        by_cases hxu : x = xu
        · subst hxu
          have hcx := Equiv.Perm.apply_mem_support.mpr (hc_sup ▸ Finset.mem_insert_self xu {xv})
          rw [hc_sup, Finset.mem_insert, Finset.mem_singleton] at hcx
          have hne : c xu ≠ xu :=
            Equiv.Perm.mem_support.mp (hc_sup ▸ Finset.mem_insert_self xu {xv})
          rcases hcx with h | h
          · exact absurd h hne
          · simpa [c₀] using h
        · by_cases hxv : x = xv
          · subst hxv
            have hcx := Equiv.Perm.apply_mem_support.mpr
              (hc_sup ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self xv))
            rw [hc_sup, Finset.mem_insert, Finset.mem_singleton] at hcx
            have hne : c xv ≠ xv := Equiv.Perm.mem_support.mp
              (hc_sup ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self xv))
            rcases hcx with h | h
            · simpa [c₀] using h
            · exact absurd h hne
          · have hnx : x ∉ c.support := by rw [hc_sup]; simp [hxu, hxv]
            rw [Equiv.Perm.notMem_support.mp hnx]
            exact (Equiv.swap_apply_of_ne_of_ne hxu hxv).symm
      have hφe : φ = φ₀ := by
        funext x
        have hx := hloc.2.2.1 x
        by_cases hmem : x = xu ∨ x = xv
        · have hxsup : x ∈ c.support := by
            rw [hc_sup]; rcases hmem with rfl | rfl <;> simp
          cases hφx : φ x with
          | none => rw [hφx] at hx; exact absurd hxsup hx
          | some f =>
            rw [hφx] at hx
            have hfe : f = e := by
              have hl := hx.2; rw [Graph.banana_isLink] at hl; exact hl.1
            subst hfe; exact (hφ0_pos hmem).symm
        · have hnx : x ∉ c.support := by rw [hc_sup]; simpa using hmem
          cases hφx : φ x with
          | none => exact (hφ0_neg hmem).symm
          | some f => rw [hφx] at hx; exact absurd hx.1 hnx
      exact Prod.ext hce hφe
    · rintro hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      dsimp only
      refine ⟨isCycle_swap hxne, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
      · simp [hsup0, Graph.vertexSet_banana, Subtype.ext_iff, xu, xv, mkV]
      · by_cases hmem : x = xu ∨ x = xv
        · rw [hφ0_pos hmem]
          refine ⟨hsup0 ▸ (by rcases hmem with rfl | rfl <;> simp), ?_⟩
          rcases hmem with rfl | rfl
          · simp [c₀, xu, xv, mkV, Graph.banana_isLink]
          · simp [c₀, xu, xv, mkV, Graph.banana_isLink]
        · rw [hφ0_neg hmem, hsup0]; simpa using hmem
      · ext f
        simp only [Graph.edgeSet_banana, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro rfl
          exact ⟨xu, hsup0 ▸ Finset.mem_insert_self _ _, hφ0_pos (Or.inl rfl)⟩
        · rintro ⟨x, hx, hfx⟩
          rw [hsup0, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rw [hφ0_pos (Or.inl rfl)] at hfx; exact (Option.some.inj hfx).symm
          · rw [hφ0_pos (Or.inr rfl)] at hfx; exact (Option.some.inj hfx).symm
  rw [huniq, Finset.sum_singleton]
  have hloc0 : IsLocalPair M (Graph.banana u v {e}) c₀ φ₀ :=
    (mem_localPairs M hKM).mp (huniq ▸ Finset.mem_singleton_self _)
  rw [localPair_prod_edgeVal M hloc0, hsup0, Finset.prod_pair hxne]
  rw [hφ0_pos (Or.inl rfl), hφ0_pos (Or.inr rfl)]
  have hxu1 : xu.1 = u := rfl
  have hxv1 : xv.1 = v := rfl
  have hc1 : (c₀ xu).1 = v := by simp [c₀, xv, mkV]
  have hc2 : (c₀ xv).1 = u := by simp [c₀, xu, mkV]
  rw [hxu1, hxv1, hc1, hc2]
  exact M.edgeWeight_mul_symm (hKM.isLink_mono (by simp [Graph.banana_isLink]))

private lemma walk_support_getElem_zero {G : Graph α β} {u v : α} (q : G.Walk u v) :
    q.support[0]'(by simp) = u := by
  cases q with | nil => simp | cons _ _ _ => simp

private lemma walk_support_getElem_length {G : Graph α β} {u v : α} (q : G.Walk u v) :
    q.support[q.length]'(by simp) = v := by
  induction q with
  | nil => simp
  | cons _ _ r ih => simpa [Graph.Walk.support_cons, Graph.Walk.length_cons] using ih

private lemma fin_prod_succ_eq {n m : ℕ} (h : n = m + 1) (f : Fin n → ℂ) :
    ∏ j : Fin n, f j = f ⟨0, by omega⟩ * ∏ j : Fin m, f ⟨j.1 + 1, by omega⟩ := by
  subst h; rw [Fin.prod_univ_succ]; rfl

private lemma walkWeight_eq_prod_fin {M : MixedMultigraph α β} {G : Graph α β}
    (hGM : G ≤ M.underlyingGraph) {u v : α} (q : G.Walk u v) :
    M.walkWeight (q.mapLe hGM) =
      ∏ j : Fin q.length,
        M.edgeWeight (q.edges[j.1]'(by rw [Graph.Walk.length_edges]; exact j.2))
          (q.support[j.1]'(by rw [Graph.Walk.length_support]; exact Nat.lt_succ_of_lt j.2))
          (q.support[j.1 + 1]'(by
            rw [Graph.Walk.length_support]; exact Nat.add_lt_add_right j.2 1)) := by
  induction q with
  | nil => simp
  | @cons x y z e h r ih =>
    rw [Graph.Walk.mapLe_cons, M.walkWeight_cons, ih,
      fin_prod_succ_eq (Graph.Walk.length_cons e h r)]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ ↦ ?_)
    · simp [Graph.Walk.edges_cons, Graph.Walk.support_cons, walk_support_getElem_zero r]
    · simp [Graph.Walk.edges_cons, Graph.Walk.support_cons]

private noncomputable def walkToLocalPair (M : MixedMultigraph α β)
    [DecidableEq M.vertexSet] {K : Graph α β} (hKM : K ≤ M.underlyingGraph)
    (hK : IsCycleGraph K) {v₀ : α} (q : K.Walk v₀ v₀) (hq : q.IsCycle) :
    Equiv.Perm M.vertexSet × (M.vertexSet → Option β) :=
  have hq_pos : 0 < q.length := by have := hK.two_le_length_of_isCycle hq; omega
  let vs : List M.vertexSet := q.support.tail.pmap
    (fun a ha ↦ mkV M (hKM.vertexSet_mono ((hK.mem_support_tail_iff_of_isCycle hq a).mp ha)))
    fun _ ha ↦ ha
  have hlen_vs : vs.length = q.length := by simp [vs]
  let φ : M.vertexSet → Option β := fun x ↦
    @dite (Option β) (∃ j : Fin q.length, vs[j.1]'(by rw [hlen_vs]; exact j.2) = x)
      (Classical.propDecidable _)
      (fun hx ↦ some (q.edges[(hx.choose.1 + 1) % q.length]'(by
        rw [Graph.Walk.length_edges]; exact Nat.mod_lt _ hq_pos)))
      (fun _ ↦ none)
  (List.formPerm vs, φ)

private lemma walkToLocalPair_spec (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {K : Graph α β} (hKM : K ≤ M.underlyingGraph)
    (hK : IsCycleGraph K) {v₀ : α} (q : K.Walk v₀ v₀) (hq : q.IsCycle) :
    let vs : List M.vertexSet := q.support.tail.pmap
      (fun a ha ↦ mkV M (hKM.vertexSet_mono ((hK.mem_support_tail_iff_of_isCycle hq a).mp ha)))
      fun _ ha ↦ ha
    let p := walkToLocalPair M hKM hK q hq
    IsLocalPair M K p.1 p.2 ∧
      (∀ j : Fin q.length,
        p.1 (vs[j.1]'(by simp [vs])) = vs[(j.1 + 1) % q.length]'(by
          simp only [vs, List.length_pmap, List.length_tail, Graph.Walk.length_support,
            Nat.add_sub_cancel]
          exact Nat.mod_lt _ (by have := hK.two_le_length_of_isCycle hq; omega)) ∧
        p.2 (vs[j.1]'(by simp [vs])) = some (q.edges[(j.1 + 1) % q.length]'(by
          rw [Graph.Walk.length_edges]
          exact Nat.mod_lt _ (by have := hK.two_le_length_of_isCycle hq; omega)))) := by
  classical
  set vs : List M.vertexSet := q.support.tail.pmap
    (fun a ha ↦ mkV M (hKM.vertexSet_mono ((hK.mem_support_tail_iff_of_isCycle hq a).mp ha)))
    fun _ ha ↦ ha
  have hp1 : (walkToLocalPair M hKM hK q hq).1 = List.formPerm vs := rfl
  have hlen_vs : vs.length = q.length := by simp [vs]
  have h2le : 2 ≤ q.length := hK.two_le_length_of_isCycle hq
  have hnd_tail : q.support.tail.Nodup := ((Graph.Walk.isCycle_def _).mp hq).2.2
  have hnd_vs : vs.Nodup := hnd_tail.pmap (fun _ _ _ _ h ↦ congrArg Subtype.val h)
  have hnsing : ∀ x : M.vertexSet, vs ≠ [x] := fun x hx ↦ by
    have := congrArg List.length hx; rw [hlen_vs] at this; simp at this; omega
  have hsup : (List.formPerm vs).support = vs.toFinset :=
    List.support_formPerm_of_nodup vs hnd_vs hnsing
  have hcyc : (List.formPerm vs).IsCycle := List.isCycle_formPerm hnd_vs (by omega)
  have hvs_val : ∀ (j : ℕ) (hj : j < q.length),
      (vs[j]'(by omega)).1 = q.support[j + 1]'(by simp; omega) := fun j hj ↦ by
    simp [vs, List.getElem_tail, mkV]
  have hlast_val : (vs[q.length - 1]'(by omega)).1 = v₀ := by
    rw [hvs_val _ (by omega)]
    exact (list_getElem_eq_of_idx_eq q.support (by omega) _ (by simp)).trans
      (walk_support_getElem_length q)
  have hφ_at : ∀ j : Fin q.length,
      (walkToLocalPair M hKM hK q hq).2 (vs[j.1]'(by omega)) =
        some (q.edges[(j.1 + 1) % q.length]'(by
          rw [Graph.Walk.length_edges]; exact Nat.mod_lt _ (by omega))) := by
    intro j
    dsimp only [walkToLocalPair]
    have hex : ∃ i : Fin q.length, vs[i.1]'(by rw [hlen_vs]; exact i.2) = vs[j.1]'(by omega) :=
      ⟨j, rfl⟩
    rw [dite_eq_left hex]
    have hij : hex.choose = j := Fin.ext ((List.Nodup.getElem_inj_iff hnd_vs).mp hex.choose_spec)
    exact congrArg some (list_getElem_eq_of_idx_eq q.edges (by rw [hij]) _ _)
  have hc_at : ∀ j : Fin q.length,
      (List.formPerm vs) (vs[j.1]'(by omega)) =
        vs[(j.1 + 1) % q.length]'(by rw [hlen_vs]; exact Nat.mod_lt _ (by omega)) := by
    intro j
    rw [List.formPerm_apply_getElem vs hnd_vs j.1 (by omega)]
    simp [hlen_vs]
  have hsup_iff : ∀ x : M.vertexSet, x ∈ (List.formPerm vs).support ↔ x.1 ∈ V(K) := by
    intro x
    rw [hsup, List.mem_toFinset]
    simp only [vs, List.mem_pmap]
    refine ⟨?_, fun hx ↦ ⟨x.1, (hK.mem_support_tail_iff_of_isCycle hq x.1).mpr hx,
      Subtype.ext rfl⟩⟩
    rintro ⟨a, ha, rfl⟩
    exact (hK.mem_support_tail_iff_of_isCycle hq a).mp ha
  dsimp only
  rw [hp1]
  refine ⟨⟨hcyc, hsup_iff, fun x ↦ ?_, ?_⟩, fun j ↦ ⟨hc_at j, hφ_at j⟩⟩
  · by_cases hx : x ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [hlen_vs] at hj
      rw [hφ_at ⟨j, hj⟩]
      refine ⟨hsup ▸ List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
      change K.IsLink (q.edges[(j + 1) % q.length]'(by
          rw [Graph.Walk.length_edges]; exact Nat.mod_lt _ (by omega)))
        (vs[j]'(by omega)).1 ((List.formPerm vs) (vs[j]'(by omega))).1
      rw [hc_at ⟨j, hj⟩]
      by_cases hj1 : j + 1 < q.length
      · have hmod : (j + 1) % q.length = j + 1 := Nat.mod_eq_of_lt hj1
        rw [list_getElem_eq_of_idx_eq q.edges hmod _ (by rw [Graph.Walk.length_edges]; exact hj1),
          list_getElem_eq_of_idx_eq vs hmod _ (by rw [hlen_vs]; exact hj1),
          hvs_val j hj, hvs_val (j + 1) hj1]
        exact walk_isLink_getElem q (j + 1) hj1
      · have hjlast : j = q.length - 1 := by omega
        subst hjlast
        have hmod : (q.length - 1 + 1) % q.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [list_getElem_eq_of_idx_eq q.edges hmod _ (by rw [Graph.Walk.length_edges]; omega),
          list_getElem_eq_of_idx_eq vs hmod _ (by rw [hlen_vs]; omega),
          hlast_val, hvs_val 0 (by omega)]
        simpa [walk_support_getElem_zero q] using walk_isLink_getElem q 0 (by omega)
    · have hφn : (walkToLocalPair M hKM hK q hq).2 x = none := by
        dsimp only [walkToLocalPair]
        refine dite_eq_right ?_
        rintro ⟨j, hj⟩
        exact hx (hj ▸ List.getElem_mem _)
      rw [hφn]
      dsimp only
      rw [hsup, List.mem_toFinset]
      exact hx
  · ext e
    rw [← hK.mem_edges_iff_of_isCycle hq e]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      rw [Graph.Walk.length_edges] at hi
      let j : Fin q.length := ⟨(i + (q.length - 1)) % q.length, Nat.mod_lt _ (by omega)⟩
      refine ⟨vs[j.1]'(by omega), hsup ▸ List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
      rw [hφ_at j]
      have hmod : (j.1 + 1) % q.length = i := by
        dsimp only [j]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.sub_add_cancel (by omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      exact congrArg some (list_getElem_eq_of_idx_eq q.edges hmod _ _)
    · rintro ⟨x, hx, hφx⟩
      rw [hsup, List.mem_toFinset] at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [hlen_vs] at hj
      rw [hφ_at ⟨j, hj⟩] at hφx
      rw [← Option.some.inj hφx]
      exact List.getElem_mem _

private lemma walkToLocalPair_prod (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {K : Graph α β} (hKM : K ≤ M.underlyingGraph)
    (hK : IsCycleGraph K) {v₀ : α} (q : K.Walk v₀ v₀) (hq : q.IsCycle) :
    let p := walkToLocalPair M hKM hK q hq
    ∏ x : M.vertexSet, edgeVal M p.1 x (p.2 x) = M.walkWeight (q.mapLe hKM) := by
  have hsp := walkToLocalPair_spec M hKM hK q hq
  set vs : List M.vertexSet := q.support.tail.pmap
    (fun a ha ↦ mkV M (hKM.vertexSet_mono ((hK.mem_support_tail_iff_of_isCycle hq a).mp ha)))
    fun _ ha ↦ ha
  have hp1 : (walkToLocalPair M hKM hK q hq).1 = List.formPerm vs := rfl
  have h2le : 2 ≤ q.length := hK.two_le_length_of_isCycle hq
  have hnd_tail : q.support.tail.Nodup := ((Graph.Walk.isCycle_def _).mp hq).2.2
  have hnd_vs : vs.Nodup := hnd_tail.pmap (fun _ _ _ _ h ↦ congrArg Subtype.val h)
  have hnsing : ∀ x : M.vertexSet, vs ≠ [x] := fun x hx ↦ by
    have := congrArg List.length hx; simp [vs] at this; omega
  have hsup : (walkToLocalPair M hKM hK q hq).1.support = vs.toFinset :=
    hp1 ▸ List.support_formPerm_of_nodup vs hnd_vs hnsing
  change ∏ x : M.vertexSet,
      edgeVal M (walkToLocalPair M hKM hK q hq).1 x ((walkToLocalPair M hKM hK q hq).2 x) = _
  rw [localPair_prod_edgeVal M hsp.1, hsup]
  have hvs_val : ∀ (j : ℕ) (hj : j < q.length),
      (vs[j]'(by simp [vs]; omega)).1 = q.support[j + 1]'(by simp; omega) := fun j hj ↦ by
    simp [vs, List.getElem_tail, mkV]
  have hlast_val : (vs[q.length - 1]'(by simp [vs]; omega)).1 = v₀ := by
    rw [hvs_val _ (by omega)]
    exact (list_getElem_eq_of_idx_eq q.support (by omega) _ (by simp)).trans
      (walk_support_getElem_length q)
  have hlen_vs : vs.length = q.length := by simp [vs]
  have hbij :
      ∏ x ∈ vs.toFinset, (match (walkToLocalPair M hKM hK q hq).2 x with
        | none => (1 : ℂ)
        | some e => M.edgeWeight e x.1 ((walkToLocalPair M hKM hK q hq).1 x).1) =
      ∏ j : Fin q.length,
        M.edgeWeight (q.edges[(j.1 + 1) % q.length]'(by
            rw [Graph.Walk.length_edges]; exact Nat.mod_lt _ (by omega)))
          (vs[j.1]'(by omega)).1
          (vs[(j.1 + 1) % q.length]'(by rw [hlen_vs]; exact Nat.mod_lt _ (by omega))).1 := by
    refine Finset.prod_bij (fun x hx ↦ ⟨vs.idxOf x, by
        rw [← hlen_vs]; exact List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hx)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x hx y hy hxy ↦ by
        have h1 : vs.idxOf x = vs.idxOf y := congrArg Fin.val hxy
        have hxi : vs.idxOf x < vs.length :=
          List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hx)
        have hyi : vs.idxOf y < vs.length :=
          List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hy)
        exact (List.getElem_idxOf hxi).symm.trans
          ((list_getElem_eq_of_idx_eq vs h1 hxi hyi).trans (List.getElem_idxOf hyi)))
      (fun j _ ↦ ⟨vs[j.1]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _),
        Fin.ext (List.Nodup.idxOf_getElem hnd_vs j.1 (by omega))⟩)
      (fun x hx ↦ ?_)
    have hxi : vs.idxOf x < vs.length :=
      List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hx)
    let j : Fin q.length := ⟨vs.idxOf x, hlen_vs ▸ hxi⟩
    have hjx : vs[j.1]'(by omega) = x := List.getElem_idxOf hxi
    have hspj := hsp.2 j
    have hx1 : (walkToLocalPair M hKM hK q hq).1 x =
        vs[(j.1 + 1) % q.length]'(by rw [hlen_vs]; exact Nat.mod_lt _ (by omega)) :=
      (congrArg _ hjx.symm).trans hspj.1
    have hx2 : (walkToLocalPair M hKM hK q hq).2 x =
        some (q.edges[(j.1 + 1) % q.length]'(by
          rw [Graph.Walk.length_edges]; exact Nat.mod_lt _ (by omega))) :=
      (congrArg _ hjx.symm).trans hspj.2
    change (match (walkToLocalPair M hKM hK q hq).2 x with
      | none => (1 : ℂ)
      | some e => M.edgeWeight e x.1 ((walkToLocalPair M hKM hK q hq).1 x).1) =
      M.edgeWeight (q.edges[(j.1 + 1) % q.length]'(by
          rw [Graph.Walk.length_edges]; exact Nat.mod_lt _ (by omega)))
        (vs[j.1]'(by omega)).1
        (vs[(j.1 + 1) % q.length]'(by rw [hlen_vs]; exact Nat.mod_lt _ (by omega))).1
    rw [hx2, hx1, hjx]
  rw [hbij]
  have hshift :
      ∏ j : Fin q.length,
        M.edgeWeight (q.edges[(j.1 + 1) % q.length]'(by
            rw [Graph.Walk.length_edges]; exact Nat.mod_lt _ (by omega)))
          (vs[j.1]'(by omega)).1
          (vs[(j.1 + 1) % q.length]'(by rw [hlen_vs]; exact Nat.mod_lt _ (by omega))).1 =
      ∏ i : Fin q.length,
        M.edgeWeight (q.edges[i.1]'(by rw [Graph.Walk.length_edges]; exact i.2))
          (q.support[i.1]'(by rw [Graph.Walk.length_support]; exact Nat.lt_succ_of_lt i.2))
          (q.support[i.1 + 1]'(by
            rw [Graph.Walk.length_support]; exact Nat.add_lt_add_right i.2 1)) := by
    refine Fintype.prod_equiv (finRotate q.length) _ _ fun j ↦ ?_
    have hrot : (finRotate q.length j).1 = (j.1 + 1) % q.length := by
      have := j.neZero
      rw [finRotate_apply, Fin.val_add, Fin.coe_ofNat_eq_mod,
        Nat.mod_eq_of_lt (by omega : 1 < q.length)]
    congr 1
    · exact list_getElem_eq_of_idx_eq q.edges hrot.symm _ _
    · by_cases hj1 : j.1 + 1 < q.length
      · have hmod : (j.1 + 1) % q.length = j.1 + 1 := Nat.mod_eq_of_lt hj1
        have h1 : (finRotate q.length j).1 = j.1 + 1 := hrot.trans hmod
        rw [hvs_val j.1 j.2]
        exact list_getElem_eq_of_idx_eq q.support h1.symm _ _
      · have hjlast : j.1 = q.length - 1 := by omega
        have h0 : (j.1 + 1) % q.length = 0 := by
          rw [hjlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have h1 : (finRotate q.length j).1 = 0 := hrot.trans h0
        rw [list_getElem_eq_of_idx_eq vs hjlast _ (by rw [hlen_vs]; omega), hlast_val]
        exact (walk_support_getElem_zero q).symm.trans
          (list_getElem_eq_of_idx_eq q.support h1.symm _ _)
    · by_cases hj1 : j.1 + 1 < q.length
      · have hmod : (j.1 + 1) % q.length = j.1 + 1 := Nat.mod_eq_of_lt hj1
        have h1 : (finRotate q.length j).1 = j.1 + 1 := hrot.trans hmod
        rw [list_getElem_eq_of_idx_eq vs hmod _ (by rw [hlen_vs]; exact hj1), hvs_val (j.1 + 1) hj1]
        exact list_getElem_eq_of_idx_eq q.support (by rw [h1]) _ _
      · have hjlast : j.1 = q.length - 1 := by omega
        have h0 : (j.1 + 1) % q.length = 0 := by
          rw [hjlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have h1 : (finRotate q.length j).1 = 0 := hrot.trans h0
        rw [list_getElem_eq_of_idx_eq vs h0 _ (by rw [hlen_vs]; omega), hvs_val 0 (by omega)]
        exact list_getElem_eq_of_idx_eq q.support (by rw [h1]) _ _
  rw [hshift, ← walkWeight_eq_prod_fin hKM q]

private lemma walkToLocalPair_ne_reverse (M : MixedMultigraph α β) [Finite M.vertexSet]
    [DecidableEq M.vertexSet] {K : Graph α β} (hKM : K ≤ M.underlyingGraph)
    (hK : IsCycleGraph K) {v₀ : α} (p₀ : K.Walk v₀ v₀) (hp₀ : p₀.IsCycle) :
    walkToLocalPair M hKM hK p₀ hp₀ ≠
      walkToLocalPair M hKM hK p₀.reverse ((Graph.Walk.isCycle_reverse p₀).mpr hp₀) := by
  let _ := Fintype.ofFinite M.vertexSet
  intro heq
  have hv₀ : v₀ ∈ V(K) := (hK.mem_support_iff_of_isCycle hp₀ v₀).mp p₀.start_mem_support
  let v₀' : M.vertexSet := mkV M (hKM.vertexSet_mono hv₀)
  have h2le : 2 ≤ p₀.length := hK.two_le_length_of_isCycle hp₀
  have hget : ∀ (q : K.Walk v₀ v₀) (hq : q.IsCycle),
      (walkToLocalPair M hKM hK q hq).2 v₀' =
        some (q.edges[0]'(by
          rw [Graph.Walk.length_edges]; have := hK.two_le_length_of_isCycle hq; omega)) := by
    intro q hq
    have hq2 := hK.two_le_length_of_isCycle hq
    let j : Fin q.length := ⟨q.length - 1, by omega⟩
    have hj_val :
        ((q.support.tail.pmap (fun a ha ↦
          mkV M (hKM.vertexSet_mono ((hK.mem_support_tail_iff_of_isCycle hq a).mp ha)))
          fun _ ha ↦ ha)[j.1]'(by simp)) = v₀' := by
      refine Subtype.ext ?_
      simp only [List.getElem_pmap, List.getElem_tail, j, mkV]
      exact (list_getElem_eq_of_idx_eq q.support (by omega) _ (by simp)).trans
        (walk_support_getElem_length q)
    have hsp := (walkToLocalPair_spec M hKM hK q hq).2 j
    rw [hj_val] at hsp
    have hmod : (j.1 + 1) % q.length = 0 := by
      dsimp only [j]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [hsp.2]
    exact congrArg some (list_getElem_eq_of_idx_eq q.edges hmod _ _)
  have h1 := hget p₀ hp₀
  have h2 := hget p₀.reverse ((Graph.Walk.isCycle_reverse p₀).mpr hp₀)
  have hφeq := congrArg (fun p ↦ p.2 v₀') heq
  rw [h1, h2] at hφeq
  have hrev0 : p₀.reverse.edges[0]'(by simp; omega) =
      p₀.edges[p₀.length - 1]'(by simp; omega) := by
    simp only [Graph.Walk.edges_reverse, List.getElem_reverse, Graph.Walk.length_edges,
      Nat.sub_zero]
  have hnd : p₀.edges.Nodup := (Graph.Walk.isTrail_def _).mp hp₀.isTrail
  have hedge := Option.some.inj hφeq
  rw [hrev0, List.Nodup.getElem_inj_iff hnd] at hedge
  omega

private lemma localPair_eq_walkToLocalPair (M : MixedMultigraph α β) [Fintype M.vertexSet]
    [DecidableEq M.vertexSet] {K : Graph α β} (hKM : K ≤ M.underlyingGraph)
    (hK : IsCycleGraph K) {v₀ : α} (hv₀ : v₀ ∈ V(K)) {c : Equiv.Perm M.vertexSet}
    {φ : M.vertexSet → Option β} (hloc : IsLocalPair M K c φ) (hc_cyc : c.IsCycle)
    (hlink : ∀ x ∈ c.support, ∃ e, φ x = some e ∧ K.IsLink e x.1 (c x).1)
    (hv₀' : mkV M (hKM.vertexSet_mono hv₀) ∈ c.support)
    {r : K.Walk v₀ v₀} (hr : r.IsCycle)
    (hqr : closedIterWalk Subtype.val hc_cyc hlink (mkV M (hKM.vertexSet_mono hv₀)) hv₀' = r) :
    (c, φ) = walkToLocalPair M hKM hK r hr := by
  set p := walkToLocalPair M hKM hK r hr
  have hsp := walkToLocalPair_spec M hKM hK r hr
  set k := c.support.card
  let v₀' : M.vertexSet := mkV M (hKM.vertexSet_mono hv₀)
  have hk_len : r.length = k :=
    (congrArg Graph.Walk.length hqr).symm.trans (closedIterWalk_length _ _ _ _ _)
  have hk2 : 2 ≤ k := by rw [← hk_len]; exact hK.two_le_length_of_isCycle hr
  let vs : List M.vertexSet := r.support.tail.pmap
    (fun a ha ↦ mkV M (hKM.vertexSet_mono ((hK.mem_support_tail_iff_of_isCycle hr a).mp ha)))
    fun _ ha ↦ ha
  have hlen_vs : vs.length = k := by simp [vs, hk_len]
  have hvs_pow : ∀ (j : ℕ) (hj : j < k),
      vs[j]'(by omega) = (c ^ (j + 1)) v₀' := fun j hj ↦ by
    refine Subtype.ext ?_
    simp only [vs, List.getElem_pmap, List.getElem_tail, mkV]
    have hsup_eq : r.support =
        (List.range (c.support.card + 1)).map fun j ↦ ((c ^ j) v₀').1 :=
      (congrArg Graph.Walk.support hqr).symm.trans (closedIterWalk_support _ _ _ _ _)
    rw [list_getElem_of_eq hsup_eq (j + 1) _ (by simp; omega)]
    simp
  have hr_edges : ∀ (m : ℕ) (hm : m < k),
      φ ((c ^ m) v₀') = some (r.edges[m]'(by simp [hk_len, hm])) := fun m hm ↦ by
    have hed_eq : r.edges = (List.range c.support.card).map fun j ↦
        (hlink ((c ^ j) v₀') (Equiv.Perm.pow_apply_mem_support.mpr hv₀')).choose :=
      (congrArg Graph.Walk.edges hqr).symm.trans (closedIterWalk_edges _ _ _ _ _)
    rw [list_getElem_of_eq hed_eq m _
      (by simp only [List.length_map, List.length_range]; exact hm)]
    simp only [List.getElem_map, List.getElem_range]
    exact (hlink ((c ^ m) v₀') (Equiv.Perm.pow_apply_mem_support.mpr hv₀')).choose_spec.1
  have hpowk : (c ^ k) v₀' = v₀' := by
    rw [show k = c.support.card from rfl, ← hc_cyc.orderOf, pow_orderOf_eq_one,
      Equiv.Perm.coe_one, id_eq]
  have hm_prev : ∀ m : ℕ, m < k → ∃ j : ℕ, ∃ hj : j < k, (j + 1) % k = m ∧
      (c ^ m) v₀' = vs[j]'(by omega) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · refine ⟨k - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Nat.mod_self], ?_⟩
      rw [hvs_pow (k - 1) (by omega), Nat.sub_add_cancel (by omega), hpowk]; simp
    · refine ⟨m - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hm], ?_⟩
      rw [hvs_pow (m - 1) (by omega), Nat.sub_add_cancel (by omega)]
  have hc_eq : c = p.1 := by
    refine Equiv.Perm.ext fun x ↦ ?_
    by_cases hx : x ∈ c.support
    · obtain ⟨m, hm, rfl⟩ := perm_exists_pow_lt_card_support hc_cyc hv₀' hx
      obtain ⟨j, hj, hjm, hx_vs⟩ := hm_prev m hm
      have hcp := (hsp.2 ⟨j, by omega⟩).1
      change p.1 (vs[j]'(by simp [vs, hk_len, hj])) =
          vs[(j + 1) % r.length]'(by simp only [vs, List.length_pmap, List.length_tail,
            Graph.Walk.length_support, Nat.add_sub_cancel, hk_len]; exact Nat.mod_lt _ (by omega))
        at hcp
      rw [hx_vs, hcp, ← hx_vs]
      by_cases hj1 : j + 1 < k
      · have hm' : j + 1 = m := by rw [← hjm, Nat.mod_eq_of_lt hj1]
        have hmod : (j + 1) % r.length = j + 1 := by rw [hk_len]; exact Nat.mod_eq_of_lt hj1
        have hvs1 := hvs_pow (j + 1) hj1
        have hpow_eq : (c ^ (j + 1 + 1)) v₀' = c ((c ^ m) v₀') := by
          rw [hm', pow_succ', Equiv.Perm.mul_apply]
        rw [list_getElem_eq_of_idx_eq vs hmod _ (by omega), hvs1, hpow_eq]
      · have hjlast : j = k - 1 := by omega
        have hm0 : m = 0 := by rw [← hjm, hjlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
        subst hm0
        have h0 : (j + 1) % r.length = 0 := by
          rw [hk_len, hjlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hvs0 := hvs_pow 0 (by omega)
        rw [zero_add, pow_one] at hvs0
        rw [pow_zero, Equiv.Perm.coe_one, id_eq, list_getElem_eq_of_idx_eq vs h0 _ (by omega), hvs0]
    · have hnx : x ∉ p.1.support := by rw [hsp.1.2.1, ← hloc.2.1]; exact hx
      rw [Equiv.Perm.notMem_support.mp hx, Equiv.Perm.notMem_support.mp hnx]
  have hφ_eq : φ = p.2 := by
    funext x
    by_cases hx : x ∈ c.support
    · obtain ⟨m, hm, rfl⟩ := perm_exists_pow_lt_card_support hc_cyc hv₀' hx
      obtain ⟨j, hj, hjm, hx_vs⟩ := hm_prev m hm
      have hφp := (hsp.2 ⟨j, by omega⟩).2
      change p.2 (vs[j]'(by simp [vs, hk_len, hj])) =
          some (r.edges[(j + 1) % r.length]'(by
            rw [Graph.Walk.length_edges, hk_len]; exact Nat.mod_lt _ (by omega))) at hφp
      rw [hx_vs, hφp, ← hx_vs, hr_edges m hm]
      have hmod : (j + 1) % r.length = m := by rw [hk_len, hjm]
      exact congrArg some (list_getElem_eq_of_idx_eq r.edges hmod.symm _ _)
    · have hnx : x ∉ p.1.support := by rw [hsp.1.2.1, ← hloc.2.1]; exact hx
      have h1 := hloc.2.2.1 x
      have h2 := hsp.1.2.2.1 x
      cases hφ1 : φ x with
      | none =>
        cases hφ2 : p.2 x with
        | none => rfl
        | some e => rw [hφ2] at h2; exact absurd h2.1 hnx
      | some e => rw [hφ1] at h1; exact absurd h1.1 hx
  exact Prod.ext hc_eq hφ_eq

/-- Local sum over a cycle component `K` equals `(M.cycleGraphValue K : ℂ)`. -/
theorem localPairs_sum_of_isCycleGraph (M : MixedMultigraph α β)
    [Fintype M.vertexSet] [DecidableEq M.vertexSet] [Finite M.edgeSet] [DecidableEq β]
    {K : Graph α β} (hKM : K ≤ M.underlyingGraph) (hK : IsCycleGraph K) :
    ∑ p ∈ localPairs M K, ∏ x : M.vertexSet, edgeVal M p.1 x (p.2 x) =
      (M.cycleGraphValue K : ℂ) := by
  classical
  obtain ⟨v₀, hv₀, p₀, hp₀, _⟩ := hK.exists_walk_isCycle
  have hp₀_rev : p₀.reverse.IsCycle := (Graph.Walk.isCycle_reverse p₀).mpr hp₀
  let a₁ := walkToLocalPair M hKM hK p₀ hp₀
  let a₂ := walkToLocalPair M hKM hK p₀.reverse hp₀_rev
  have hne : a₁ ≠ a₂ := walkToLocalPair_ne_reverse M hKM hK p₀ hp₀
  have huniq : localPairs M K = {a₁, a₂} := by
    ext ⟨c, φ⟩
    rw [mem_localPairs M hKM, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hloc
      dsimp only at hloc
      have hv₀' : mkV M (hKM.vertexSet_mono hv₀) ∈ c.support := (hloc.2.1 _).mpr hv₀
      have hlink : ∀ x ∈ c.support, ∃ e, φ x = some e ∧ K.IsLink e x.1 (c x).1 := by
        intro x hx
        have hfx := hloc.2.2.1 x
        cases hφx : φ x with
        | none => rw [hφx] at hfx; exact absurd hx hfx
        | some e => rw [hφx] at hfx; exact ⟨e, rfl, hfx.2⟩
      let q := closedIterWalk Subtype.val hloc.1 hlink (mkV M (hKM.vertexSet_mono hv₀)) hv₀'
      have hq_len : q.length = c.support.card := closedIterWalk_length _ _ _ _ _
      have hq_2le : 2 ≤ q.length := by
        rw [hq_len]
        have hle : ({mkV M (hKM.vertexSet_mono hv₀),
              c (mkV M (hKM.vertexSet_mono hv₀))} :
            Finset M.vertexSet).card ≤ c.support.card := Finset.card_le_card (fun z hz ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hv₀'
          · exact Equiv.Perm.apply_mem_support.mpr hv₀')
        rwa [Finset.card_pair (Equiv.Perm.mem_support.mp hv₀').symm] at hle
      have hq_ne : q ≠ .nil := fun h ↦ by simp [h] at hq_2le
      have hq_nd_v : q.support.tail.Nodup :=
        closedIterWalk_support_tail_nodup Subtype.val Subtype.val_injective hloc.1 hlink _ hv₀'
      have hq_edges_set : (q.edges.toFinset : Set β) = E(K) := by
        ext e; rw [Finset.mem_coe, List.mem_toFinset, closedIterWalk_mem_edges, hloc.2.2.2]; rfl
      have hV_set : (c.support.image Subtype.val : Set α) = V(K) := by
        ext z; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hloc.2.1]
        exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨mkV M (hKM.vertexSet_mono hz), hz, rfl⟩⟩
      have hcard_e : q.edges.toFinset.card = q.edges.length := by
        rw [Graph.Walk.length_edges, hq_len, ← Set.ncard_coe_finset, hq_edges_set,
          hK.ncard_edgeSet_eq_ncard_vertexSet, ← hV_set, Set.ncard_coe_finset,
          Finset.card_image_of_injective _ Subtype.val_injective]
      have hq_nd_e : q.edges.Nodup := list_nodup_of_card_toFinset_eq_length hcard_e
      have hq_cyc : q.IsCycle := (Graph.Walk.isCycle_def q).mpr ⟨hq_ne, hq_nd_e, hq_nd_v⟩
      rcases hK.eq_or_eq_reverse_of_isCycle hq_cyc hp₀ with h | h
      · exact Or.inl (localPair_eq_walkToLocalPair M hKM hK hv₀ hloc hloc.1 hlink hv₀' hp₀ h)
      · exact Or.inr (localPair_eq_walkToLocalPair M hKM hK hv₀ hloc hloc.1 hlink hv₀' hp₀_rev h)
    · rintro (h | h) <;> rw [h]
      · exact (walkToLocalPair_spec M hKM hK p₀ hp₀).1
      · exact (walkToLocalPair_spec M hKM hK p₀.reverse hp₀_rev).1
  rw [huniq, Finset.sum_pair hne, walkToLocalPair_prod M hKM hK p₀ hp₀,
    walkToLocalPair_prod M hKM hK p₀.reverse hp₀_rev, ← Graph.Walk.reverse_mapLe,
    M.walkWeight_reverse, ← M.coe_cycleValue, M.cycleGraphValue_eq_cycleValue hKM hK hp₀]

end LocalSums

end Papers.arxiv_2206_12777
