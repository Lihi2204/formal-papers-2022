module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12103.CycleParameters
public import Papers.arxiv_2210_12103.FirstMoment

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Cycle Tuples, Dihedral Orbits, and Vertex-Overlap Structure

This module establishes the combinatorial cycle-tuple infrastructure for the small subgraph
conditioning method on `9`-regular pairings $\mathcal{P}_{2m, 9}$ (Section 2, Equations
`(667)`–`(720)` of Delcourt–Huq–Prałat, `arXiv:2210.12103`):

1. **Dihedral orbit equivalence and falling-factorial product identity
   (`card_distinctCycleTuple_eq`)**:
   For every pairing $\sigma \in \mathcal{P}_{2m, 9}$ and tuple
   $(j_0, \dots, j_{K-1}) \in \mathbb{N}^K$, the number of tuples of directed simple cycles of
   lengths $r + 1$ ($r < K$, multiplicity $j_r$) lying in pairwise distinct dihedral orbits equals
   $$\prod_{r=0}^{K-1} (2(r+1))^{j_r} [X_{r+1}(2m)]_{j_r}.$$
2. **Vertex-disjoint vs.\ vertex-overlapping cycle tuples**:
   Any consistent cycle tuple with $v < V_{\mathrm{tot}} = \sum_{r < K} (r+1) j_r$ distinct vertices
   uses $e \ge v + 1$ edges (`card_vertexSet_lt_card_edgePairs_of_overlapping`), and exact or
   upper-bound counts for vertex-disjoint (`card_disjoint_cycleTuple_eq`) and overlapping
   (`card_overlapping_cycleTuple_le`) consistent cycle tuples are established.

## Main declarations

* `Papers.arxiv_2210_12103.IsDistinctCycleTuple`.
* `Papers.arxiv_2210_12103.card_distinctCycleTuple_eq`.
* `Papers.arxiv_2210_12103.card_vertexSet_lt_card_edgePairs_of_overlapping`.
* `Papers.arxiv_2210_12103.card_disjoint_cycleTuple_eq`.
* `Papers.arxiv_2210_12103.card_overlapping_cycleTuple_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 2,
Equations `(667)`–`(720)`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2210_12103

/-! ### 1. Dihedral Orbit Equivalence and Falling-Factorial Product Identity -/

/-- Index type for slots in a tuple of `j r` cycles of length `r.val + 1` (`r : Fin K`). -/
abbrev CycleSlot (K : ℕ) (j : Fin K → ℕ) : Type :=
  Σ r : Fin K, Fin (j r)

/-- Total number of cycle vertices $\sum_{r < K} (r + 1) j_r$ across all cycle slots. -/
def totalCycleLen (K : ℕ) (j : Fin K → ℕ) : ℕ :=
  ∑ s : CycleSlot K j, (s.1.val + 1)

/-- Definitional unfolding of `totalCycleLen`. -/
lemma totalCycleLen_def (K : ℕ) (j : Fin K → ℕ) :
    totalCycleLen K j = ∑ s : CycleSlot K j, (s.1.val + 1) :=
  rfl

lemma totalCycleLen_eq (K : ℕ) (j : Fin K → ℕ) :
    totalCycleLen K j = ∑ r : Fin K, (r.val + 1) * j r := by
  dsimp only [totalCycleLen]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- A tuple of directed cycle candidates indexed by `CycleSlot K j`. -/
abbrev CycleTuple (n K : ℕ) (j : Fin K → ℕ) : Type :=
  ∀ s : CycleSlot K j, DirectedCycleData n (s.1.val + 1)

/-- Dihedral `Bool × Fin k` action on `DirectedCycleData n k`. -/
def dihedralAct {n k : ℕ} (g : Bool × Fin k) (c : DirectedCycleData n k) :
    DirectedCycleData n k :=
  match g.1 with
  | false => (fun i ↦ c.1 (i + g.2), fun i ↦ c.2.1 (i + g.2), fun i ↦ c.2.2 (i + g.2))
  | true => (fun i ↦ c.1 (-i + g.2), fun i ↦ c.2.2 (-i + g.2), fun i ↦ c.2.1 (-i + g.2))

private lemma dihedralAct_preserves {n k : ℕ} [NeZero k] {σ : NinePairing n}
    (hσ : SimpleGraph.IsPairing σ) (g : Bool × Fin k) {c : DirectedCycleData n k}
    (hc : IsDirectedCycle σ c) : IsDirectedCycle σ (dihedralAct g c) := by
  rcases hc with ⟨hinj, hne, hpair⟩
  rcases g with ⟨_ | _, r⟩
  · refine ⟨fun i j hij ↦ add_right_cancel (hinj hij), fun i ↦ hne (i + r), fun i ↦ ?_⟩
    dsimp only [dihedralAct]
    have h := hpair (i + r)
    rwa [show i + 1 + r = i + r + 1 by abel]
  · refine ⟨fun i j hij ↦ neg_inj.mp (add_right_cancel (hinj hij)),
      fun i ↦ (hne (-i + r)).symm, fun i ↦ ?_⟩
    dsimp only [dihedralAct]
    have h := hpair (-(i + 1) + r)
    have hidx : -(i + 1) + r + 1 = -i + r := by abel
    rw [hidx] at h
    have hsym := congrArg σ h
    rw [hσ.apply_apply] at hsym
    exact hsym.symm

private lemma dihedralAct_injective {n k : ℕ} [NeZero k] {σ : NinePairing n}
    {c : DirectedCycleData n k} (hc : IsDirectedCycle σ c) :
    Function.Injective (fun g : Bool × Fin k ↦ dihedralAct g c) := by
  rcases hc with ⟨hinj, hne, _⟩
  rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ heq
  have hv0 : (dihedralAct (b₁, r₁) c).1 0 = (dihedralAct (b₂, r₂) c).1 0 :=
    congrFun (congrArg Prod.fst heq) 0
  have hh0 : (dihedralAct (b₁, r₁) c).2.1 0 = (dihedralAct (b₂, r₂) c).2.1 0 :=
    congrFun (congrArg (fun x : DirectedCycleData n k ↦ x.2.1) heq) 0
  cases b₁ <;> cases b₂
  · simp only [dihedralAct, zero_add] at hv0
    exact Prod.ext rfl (hinj hv0)
  · simp only [dihedralAct, zero_add, neg_zero] at hv0 hh0
    have hr : r₁ = r₂ := hinj hv0
    subst hr
    exact absurd hh0 (hne r₁)
  · simp only [dihedralAct, zero_add, neg_zero] at hv0 hh0
    have hr : r₁ = r₂ := hinj hv0
    subst hr
    exact absurd hh0.symm (hne r₁)
  · simp only [dihedralAct, neg_zero, zero_add] at hv0
    exact Prod.ext rfl (hinj hv0)

private lemma dihedralAct_comp {n k : ℕ} [NeZero k] (g₁ g₂ : Bool × Fin k)
    (c : DirectedCycleData n k) :
    dihedralAct g₁ (dihedralAct g₂ c) =
      dihedralAct (xor g₁.1 g₂.1, if g₂.1 then -g₁.2 + g₂.2 else g₁.2 + g₂.2) c := by
  rcases g₁ with ⟨_ | _, r₁⟩ <;> rcases g₂ with ⟨_ | _, r₂⟩
  · have hpair : (xor false false, if false then -r₁ + r₂ else r₁ + r₂) = (false, r₁ + r₂) := rfl
    rw [hpair]
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
      dsimp only [dihedralAct] <;> abel_nf
  · have hpair : (xor false true, if true then -r₁ + r₂ else r₁ + r₂) = (true, -r₁ + r₂) := rfl
    rw [hpair]
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
      dsimp only [dihedralAct] <;> abel_nf
  · have hpair : (xor true false, if false then -r₁ + r₂ else r₁ + r₂) = (true, r₁ + r₂) := rfl
    rw [hpair]
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
      dsimp only [dihedralAct] <;> abel_nf
  · have hpair : (xor true true, if true then -r₁ + r₂ else r₁ + r₂) = (false, -r₁ + r₂) := rfl
    rw [hpair]
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
      dsimp only [dihedralAct] <;> abel_nf

private lemma dihedralAct_zero {n k : ℕ} [NeZero k] (c : DirectedCycleData n k) :
    dihedralAct (false, 0) c = c := by
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
    simp [dihedralAct]

private lemma dihedralAct_inv {n k : ℕ} [NeZero k] (g : Bool × Fin k)
    (c : DirectedCycleData n k) :
    dihedralAct (g.1, if g.1 then g.2 else -g.2) (dihedralAct g c) = c := by
  rcases g with ⟨_ | _, r⟩ <;> simp [dihedralAct_comp, dihedralAct_zero]

/-- Dihedral orbit equivalence relation on `DirectedCycleData n k`. -/
def CycleOrbRel {n k : ℕ} (c₁ c₂ : DirectedCycleData n k) : Prop :=
  ∃ g : Bool × Fin k, dihedralAct g c₁ = c₂

private lemma cycleOrbRel_equivalence {n k : ℕ} [NeZero k] :
    Equivalence (@CycleOrbRel n k) where
  refl c := ⟨(false, 0), dihedralAct_zero c⟩
  symm := fun ⟨g, hg⟩ ↦
    ⟨(g.1, if g.1 then g.2 else -g.2), by rw [← hg, dihedralAct_inv]⟩
  trans := fun ⟨g₁, h1⟩ ⟨g₂, h2⟩ ↦
    ⟨(xor g₂.1 g₁.1, if g₁.1 then -g₂.2 + g₁.2 else g₂.2 + g₁.2), by
      rw [← dihedralAct_comp, h1, h2]⟩

private def cycleSetoid (n k : ℕ) [NeZero k] : Setoid (DirectedCycleData n k) :=
  ⟨CycleOrbRel, cycleOrbRel_equivalence⟩

private noncomputable def cycleOrbFinset (n k : ℕ) (c : DirectedCycleData n k) :
    Finset (DirectedCycleData n k) := by
  classical
  exact Finset.univ.image (fun g : Bool × Fin k ↦ dihedralAct g c)

private lemma mem_cycleOrbFinset {n k : ℕ} {c d : DirectedCycleData n k} :
    d ∈ cycleOrbFinset n k c ↔ CycleOrbRel c d := by
  classical
  simp [cycleOrbFinset, CycleOrbRel]

private lemma card_cycleOrbFinset {n k : ℕ} [NeZero k] {σ : NinePairing n}
    {c : DirectedCycleData n k} (hc : IsDirectedCycle σ c) :
    #(cycleOrbFinset n k c) = 2 * k := by
  classical
  dsimp only [cycleOrbFinset]
  rw [Finset.card_image_of_injective _ (dihedralAct_injective hc), Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

private lemma card_cycleQuotient_eq {n k : ℕ} [NeZero k]
    [DecidableEq (Quotient (cycleSetoid n k))] {σ : NinePairing n}
    (hσ : SimpleGraph.IsPairing σ) :
    #((directedCycleSet n k σ).image (Quotient.mk (cycleSetoid n k))) = cycleCount n k σ := by
  classical
  let QSet := (directedCycleSet n k σ).image (Quotient.mk (cycleSetoid n k))
  have hfib : ∀ q ∈ QSet,
      #((directedCycleSet n k σ).filter fun c ↦ Quotient.mk (cycleSetoid n k) c = q) = 2 * k := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨c, hc, rfl⟩
    have heq : (directedCycleSet n k σ).filter
        (fun d ↦ Quotient.mk (cycleSetoid n k) d = Quotient.mk (cycleSetoid n k) c) =
        cycleOrbFinset n k c := by
      ext d
      simp only [Finset.mem_filter, mem_cycleOrbFinset, Quotient.eq]
      change (d ∈ directedCycleSet n k σ ∧ CycleOrbRel d c) ↔ CycleOrbRel c d
      constructor
      · exact fun h ↦ cycleOrbRel_equivalence.symm h.2
      · intro hcd
        rcases hcd with ⟨g, rfl⟩
        exact ⟨mem_directedCycleSet.mpr
          (dihedralAct_preserves hσ g (mem_directedCycleSet.mp hc)),
          cycleOrbRel_equivalence.symm ⟨g, rfl⟩⟩
    rw [heq]
    exact card_cycleOrbFinset (mem_directedCycleSet.mp hc)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := directedCycleSet n k σ) (t := QSet)
    (f := Quotient.mk (cycleSetoid n k))
    (fun c hc ↦ Finset.mem_image_of_mem _ hc)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    ← directedCycleCount_def, ← two_mul_mul_cycleCount_eq_directedCycleCount hσ,
    mul_comm (2 * k)] at hsum
  exact Nat.eq_of_mul_eq_mul_right (by have := NeZero.pos k; omega) hsum.symm

/-- Predicate stating that `C : CycleTuple n K j` is a tuple of directed cycles in `σ` whose
components of the same length lie in pairwise distinct dihedral orbits. -/
def IsDistinctCycleTuple {n K : ℕ} {j : Fin K → ℕ}
    (σ : NinePairing n) (C : CycleTuple n K j) : Prop :=
  (∀ s : CycleSlot K j, IsDirectedCycle σ (C s)) ∧
    ∀ s₁ s₂ : CycleSlot K j, (heq : s₁.1 = s₂.1) → (heq ▸ s₁.2) ≠ s₂.2 →
      ¬ CycleOrbRel (heq ▸ C s₁) (C s₂)

/-- Classical decidability predicate for `IsDistinctCycleTuple · C`. -/
noncomputable instance instDecidablePredIsDistinctCycleTuple {n K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple n K j) : DecidablePred (fun σ ↦ IsDistinctCycleTuple σ C) :=
  Classical.decPred _

/-- Exact count of orbit-distinct directed cycle tuples in any pairing `σ`. -/
theorem card_distinctCycleTuple_eq {n K : ℕ} (j : Fin K → ℕ)
    {σ : NinePairing n} (hσ : SimpleGraph.IsPairing σ)
    [Fintype {C : CycleTuple n K j // IsDistinctCycleTuple σ C}] :
    Fintype.card {C : CycleTuple n K j // IsDistinctCycleTuple σ C} =
      ∏ r : Fin K,
        (2 * (r.val + 1)) ^ (j r) * (cycleCount n (r.val + 1) σ).descFactorial (j r) := by
  classical
  have hpi : Fintype.card {C : CycleTuple n K j // IsDistinctCycleTuple σ C} =
      Fintype.card (∀ r : Fin K,
        {C_r : Fin (j r) → directedCycleSet n (r.val + 1) σ //
          ∀ a b : Fin (j r), a ≠ b → ¬ CycleOrbRel (C_r a).1 (C_r b).1}) := by
    refine Fintype.card_congr
      { toFun := fun ⟨C, hC⟩ r ↦
          ⟨fun a ↦ ⟨C ⟨r, a⟩, mem_directedCycleSet.mpr (hC.1 ⟨r, a⟩)⟩,
           fun a b hab ↦ hC.2 ⟨r, a⟩ ⟨r, b⟩ rfl hab⟩
        invFun := fun F ↦
          ⟨fun s ↦ (F s.1).1 s.2,
           ⟨fun s ↦ mem_directedCycleSet.mp ((F s.1).1 s.2).2,
            fun s₁ s₂ heq hne ↦ by
              rcases s₁ with ⟨r₁, a₁⟩
              rcases s₂ with ⟨r₂, a₂⟩
              dsimp only at heq
              subst heq
              exact (F r₁).2 a₁ a₂ hne⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hpi, Fintype.card_pi]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  let k := r.val + 1
  let S := directedCycleSet n k σ
  let QSet := S.image (Quotient.mk (cycleSetoid n k))
  let Dom := {C_r : Fin (j r) → S //
    ∀ a b : Fin (j r), a ≠ b → ¬ CycleOrbRel (C_r a).1 (C_r b).1}
  let Cod := Fin (j r) ↪ QSet
  let proj (x : Dom) : Cod :=
    ⟨fun a ↦ ⟨Quotient.mk (cycleSetoid n k) (x.1 a).1, Finset.mem_image_of_mem _ (x.1 a).2⟩,
     fun a b hab ↦ by
       by_contra hne
       have hq : Quotient.mk (cycleSetoid n k) (x.1 a).1 =
           Quotient.mk (cycleSetoid n k) (x.1 b).1 := congrArg Subtype.val hab
       exact x.2 a b hne (Quotient.exact hq)⟩
  have hfib_card : ∀ emb : Cod, Fintype.card {x : Dom // proj x = emb} = (2 * k) ^ (j r) := by
    intro emb
    have hbij_fib : Fintype.card {x : Dom // proj x = emb} =
        Fintype.card (∀ a : Fin (j r),
          {c : S // Quotient.mk (cycleSetoid n k) c.1 = (emb a).1}) := by
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ a ↦
            ⟨x.1 a, congrArg Subtype.val (congrFun (congrArg DFunLike.coe hx) a)⟩
          invFun := fun f ↦
            ⟨⟨fun a ↦ (f a).1, fun a b hab hrel ↦ by
              have hq1 : Quotient.mk (cycleSetoid n k) ((f a).1).1 = (emb a).1 := (f a).2
              have hq2 : Quotient.mk (cycleSetoid n k) ((f b).1).1 = (emb b).1 := (f b).2
              have heq_emb : emb a = emb b := Subtype.ext (hq1.symm.trans
                ((Quotient.sound hrel).trans hq2))
              exact hab (emb.injective heq_emb)⟩,
             DFunLike.ext _ _ fun a ↦ Subtype.ext (f a).2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hbij_fib, Fintype.card_pi]
    have ha_card : ∀ a : Fin (j r),
        Fintype.card {c : S // Quotient.mk (cycleSetoid n k) c.1 = (emb a).1} = 2 * k := by
      intro a
      rcases Finset.mem_image.mp (emb a).2 with ⟨c₀, hc₀, hq₀⟩
      have hbij_a :
          Fintype.card {c : S // Quotient.mk (cycleSetoid n k) c.1 = (emb a).1} =
          Fintype.card (cycleOrbFinset n k c₀) := by
        refine Fintype.card_congr
          { toFun := fun ⟨⟨c, _⟩, hc⟩ ↦
              ⟨c, mem_cycleOrbFinset.mpr
                (cycleOrbRel_equivalence.symm (Quotient.exact (hc.trans hq₀.symm)))⟩
            invFun := fun ⟨c, hc⟩ ↦
              have hex := mem_cycleOrbFinset.mp hc
              ⟨⟨c, mem_directedCycleSet.mpr (by
                rcases hex with ⟨g, rfl⟩
                exact dihedralAct_preserves hσ g (mem_directedCycleSet.mp hc₀))⟩,
                (Quotient.sound (cycleOrbRel_equivalence.symm hex)).trans hq₀⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [hbij_a, Fintype.card_coe]
      exact card_cycleOrbFinset (mem_directedCycleSet.mp hc₀)
    simp_rw [ha_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htot : Fintype.card Dom = Fintype.card (Σ emb : Cod, {x : Dom // proj x = emb}) :=
    Fintype.card_congr (Equiv.sigmaFiberEquiv proj).symm
  rw [htot, Fintype.card_sigma]
  dsimp only [Cod]
  simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_embedding_eq]
  have hcard_q : Fintype.card QSet = cycleCount n k σ := by
    dsimp only [QSet]
    rw [Fintype.card_coe, card_cycleQuotient_eq hσ]
  rw [hcard_q, mul_comm]
  simp only [Fintype.card_fin, k]

/-! ### 2. Vertex-Disjoint vs. Overlapping Cycle Tuples -/

/-- Set of vertices visited by a cycle tuple `C : CycleTuple n K j`. -/
noncomputable def tupleVertexSet {n K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple n K j) : Finset (Fin n) := by
  classical
  exact Finset.univ.biUnion fun s : CycleSlot K j ↦ Finset.univ.image (C s).1

/-- Membership characterization for `tupleVertexSet`. -/
@[simp]
theorem mem_tupleVertexSet_iff {n K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple n K j} {v : Fin n} :
    v ∈ tupleVertexSet C ↔ ∃ (s : CycleSlot K j) (t : Fin (s.1.val + 1)), (C s).1 t = v := by
  classical
  simp [tupleVertexSet]

/-- Set of unordered half-edge pairs used by a cycle tuple `C : CycleTuple n K j`. -/
noncomputable def tupleEdgePairs {n K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple n K j) : Finset (Sym2 (NineHalfEdge n)) := by
  classical
  exact Finset.univ.biUnion fun s : CycleSlot K j ↦
    Finset.univ.image fun t : Fin (s.1.val + 1) ↦
      s(⟨(C s).1 t, (C s).2.2 t⟩, ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩)

/-- Set of half-edges appearing in `tupleEdgePairs C`. -/
noncomputable def tupleHalfEdges {n K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple n K j) : Finset (NineHalfEdge n) := by
  classical
  exact Finset.univ.biUnion fun s : CycleSlot K j ↦
    Finset.univ.biUnion fun t : Fin (s.1.val + 1) ↦
      {⟨(C s).1 t, (C s).2.1 t⟩, ⟨(C s).1 t, (C s).2.2 t⟩}

/-- Membership characterization for `tupleHalfEdges`. -/
@[simp]
theorem mem_tupleHalfEdges_iff {n K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple n K j} {x : NineHalfEdge n} :
    x ∈ tupleHalfEdges C ↔
      ∃ (s : CycleSlot K j) (t : Fin (s.1.val + 1)),
        x = ⟨(C s).1 t, (C s).2.1 t⟩ ∨ x = ⟨(C s).1 t, (C s).2.2 t⟩ := by
  classical
  simp only [tupleHalfEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]

/-- A cycle tuple `C` is consistent if it appears as an orbit-distinct cycle tuple in at least
one pairing `σ ∈ SimpleGraph.pairingFinset (NineHalfEdge n)`. -/
def IsConsistentCycleTuple {n K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple n K j) : Prop :=
  ∃ σ ∈ SimpleGraph.pairingFinset (NineHalfEdge n), IsDistinctCycleTuple σ C

/-- A cycle tuple `C` is vertex-disjoint if `#(tupleVertexSet C) = totalCycleLen K j`. -/
def IsDisjointCycleTuple {n K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple n K j) : Prop :=
  #(tupleVertexSet C) = totalCycleLen K j

/-- Membership characterization for `IsDisjointCycleTuple`. -/
lemma isDisjointCycleTuple_iff {n K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple n K j} :
    IsDisjointCycleTuple C ↔ #(tupleVertexSet C) = totalCycleLen K j :=
  Iff.rfl

lemma card_tupleVertexSet_le {n K : ℕ} {j : Fin K → ℕ} (C : CycleTuple n K j) :
    #(tupleVertexSet C) ≤ totalCycleLen K j := by
  classical
  dsimp only [tupleVertexSet, totalCycleLen]
  calc #(Finset.univ.biUnion fun s : CycleSlot K j ↦ Finset.univ.image (C s).1)
      ≤ ∑ s : CycleSlot K j, #(Finset.univ.image (C s).1) := Finset.card_biUnion_le
    _ ≤ ∑ s : CycleSlot K j, #(Finset.univ : Finset (Fin (s.1.val + 1))) :=
        Finset.sum_le_sum fun s _ ↦ Finset.card_image_le
    _ = ∑ s : CycleSlot K j, (s.1.val + 1) := by simp

lemma card_tupleEdgePairs_le {n K : ℕ} {j : Fin K → ℕ} (C : CycleTuple n K j) :
    #(tupleEdgePairs C) ≤ totalCycleLen K j := by
  classical
  dsimp only [tupleEdgePairs, totalCycleLen]
  let g (s : CycleSlot K j) : Finset (Sym2 (NineHalfEdge n)) :=
    Finset.univ.image fun t : Fin (s.1.val + 1) ↦
      s(⟨(C s).1 t, (C s).2.2 t⟩, ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩)
  change #(Finset.univ.biUnion g) ≤ _
  calc #(Finset.univ.biUnion g)
      ≤ ∑ s : CycleSlot K j, #(g s) := Finset.card_biUnion_le
    _ ≤ ∑ s : CycleSlot K j, #(Finset.univ : Finset (Fin (s.1.val + 1))) :=
        Finset.sum_le_sum fun s _ ↦ Finset.card_image_le
    _ = ∑ s : CycleSlot K j, (s.1.val + 1) := by simp

private lemma mem_tupleHalfEdges_iff_mem_edgePairs {n K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple n K j) (x : NineHalfEdge n) :
    x ∈ tupleHalfEdges C ↔ ∃ e ∈ tupleEdgePairs C, x ∈ e := by
  classical
  dsimp only [tupleHalfEdges, tupleEdgePairs]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨s, t, rfl | rfl⟩
    · refine ⟨s(⟨(C s).1 (t - 1), (C s).2.2 (t - 1)⟩,
        ⟨(C s).1 (t - 1 + 1), (C s).2.1 (t - 1 + 1)⟩),
        ⟨s, t - 1, rfl⟩, Sym2.mem_iff.mpr (Or.inr ?_)⟩
      congr 1 <;> simp [sub_add_cancel]
    · exact ⟨s(⟨(C s).1 t, (C s).2.2 t⟩, ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩),
        ⟨s, t, rfl⟩, Sym2.mem_iff.mpr (Or.inl rfl)⟩
  · rintro ⟨e, ⟨s, t, rfl⟩, hx⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ⟨s, t, Or.inr rfl⟩
    · exact ⟨s, t + 1, Or.inl rfl⟩

lemma card_tupleHalfEdges_eq_two_mul {n K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple n K j} (hC : IsConsistentCycleTuple C) :
    #(tupleHalfEdges C) = 2 * #(tupleEdgePairs C) := by
  classical
  rcases hC with ⟨σ₀, hσ₀P, hσ₀C⟩
  have hσ₀ := SimpleGraph.mem_pairingFinset.mp hσ₀P
  have hpair_eq : ∀ e ∈ tupleEdgePairs C, ∃ x : NineHalfEdge n, e = s(x, σ₀ x) := by
    intro e he
    simp only [tupleEdgePairs, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at he
    rcases he with ⟨s, t, rfl⟩
    exact ⟨⟨(C s).1 t, (C s).2.2 t⟩, by rw [(hσ₀C.1 s).2.2 t]⟩
  have hunion : tupleHalfEdges C = (tupleEdgePairs C).biUnion
      (fun e ↦ (Sym2.toFinset e : Finset (NineHalfEdge n))) := by
    ext x
    rw [mem_tupleHalfEdges_iff_mem_edgePairs, Finset.mem_biUnion]
    simp
  rw [hunion, Finset.card_biUnion]
  · have h2 : ∀ e ∈ tupleEdgePairs C, #(Sym2.toFinset e) = 2 := by
      intro e he
      rcases hpair_eq e he with ⟨x, rfl⟩
      rw [Sym2.toFinset_mk_eq]
      exact Finset.card_pair (hσ₀.2 x).symm
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e₁ he₁ e₂ he₂ hne
    rcases hpair_eq e₁ he₁ with ⟨x₁, rfl⟩
    rcases hpair_eq e₂ he₂ with ⟨x₂, rfl⟩
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz₁ hz₂
    apply hne
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · rw [h]
    · rw [h, hσ₀.1 x₂, Sym2.eq_swap]
    · rw [← h, hσ₀.1 x₁, Sym2.eq_swap]
    · have hx : x₁ = x₂ := by
        have := congrArg σ₀ h
        rwa [hσ₀.1 x₁, hσ₀.1 x₂] at this
      rw [hx]

private lemma two_mul_card_tupleVertexSet_le {n K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple n K j} (hC : IsConsistentCycleTuple C) :
    2 * #(tupleVertexSet C) ≤ #(tupleHalfEdges C) := by
  classical
  rcases hC with ⟨_, _, hσ₀C⟩
  have hfib : (tupleHalfEdges C).biUnion (fun x ↦ {x.1}) = tupleVertexSet C := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_singleton, tupleHalfEdges, tupleVertexSet,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨s, t, rfl | rfl⟩, rfl⟩ <;> exact ⟨s, t, rfl⟩
    · rintro ⟨s, t, rfl⟩
      exact ⟨⟨(C s).1 t, (C s).2.1 t⟩, ⟨s, t, Or.inl rfl⟩, rfl⟩
  rw [← hfib]
  have hle_v : ∀ v ∈ tupleVertexSet C,
      2 ≤ #((tupleHalfEdges C).filter fun x : NineHalfEdge n ↦ x.1 = v) := by
    intro v hv
    simp only [tupleVertexSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hv
    rcases hv with ⟨s, t, rfl⟩
    let x₁ : NineHalfEdge n := ⟨(C s).1 t, (C s).2.1 t⟩
    let x₂ : NineHalfEdge n := ⟨(C s).1 t, (C s).2.2 t⟩
    have hne : x₁ ≠ x₂ := fun h ↦
      (hσ₀C.1 s).2.1 t (heq_iff_eq.mp (Sigma.mk.inj h).2)
    have hsub : ({x₁, x₂} : Finset (NineHalfEdge n)) ⊆
        (tupleHalfEdges C).filter fun x ↦ x.1 = (C s).1 t := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      rcases hz with rfl | rfl
      · refine ⟨?_, rfl⟩
        simp only [tupleHalfEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨s, t, Or.inl rfl⟩
      · refine ⟨?_, rfl⟩
        simp only [tupleHalfEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨s, t, Or.inr rfl⟩
    calc 2 = #({x₁, x₂} : Finset (NineHalfEdge n)) := (Finset.card_pair hne).symm
      _ ≤ #((tupleHalfEdges C).filter fun x ↦ x.1 = (C s).1 t) := Finset.card_le_card hsub
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := tupleHalfEdges C) (t := tupleVertexSet C) (f := fun x : NineHalfEdge n ↦ x.1)
    (fun x hx ↦ by
      rw [← hfib]
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_singleton.mpr rfl⟩)
  have hconst_sum : ∑ _ ∈ tupleVertexSet C, 2 = 2 * #(tupleVertexSet C) := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hpart, hfib, ← hconst_sum]
  exact Finset.sum_le_sum fun v hv ↦ hle_v v hv

private lemma walk_cycle_eq_of_shared_halfEdges {n k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    {σ : NinePairing n}
    {c₁ : DirectedCycleData n k₁} {c₂ : DirectedCycleData n k₂}
    (hc₁ : IsDirectedCycle σ c₁) (hc₂ : IsDirectedCycle σ c₂)
    (hdeg2 : ∀ v : Fin n, ∀ x₁ x₂ x₃ : NineHalfEdge n,
      x₁.1 = v → x₂.1 = v → x₃.1 = v →
      (∃ t, x₁ = ⟨c₁.1 t, c₁.2.1 t⟩ ∨ x₁ = ⟨c₁.1 t, c₁.2.2 t⟩) →
      (∃ t, x₂ = ⟨c₁.1 t, c₁.2.1 t⟩ ∨ x₂ = ⟨c₁.1 t, c₁.2.2 t⟩) →
      (∃ t, x₃ = ⟨c₂.1 t, c₂.2.1 t⟩ ∨ x₃ = ⟨c₂.1 t, c₂.2.2 t⟩) →
      x₁ ≠ x₂ → x₃ = x₁ ∨ x₃ = x₂)
    {t₁ : Fin k₁} {t₂ : Fin k₂}
    (hh1 : (⟨c₁.1 t₁, c₁.2.1 t₁⟩ : NineHalfEdge n) = ⟨c₂.1 t₂, c₂.2.1 t₂⟩)
    (hh2 : (⟨c₁.1 t₁, c₁.2.2 t₁⟩ : NineHalfEdge n) = ⟨c₂.1 t₂, c₂.2.2 t₂⟩) :
    ∃ (heq : k₁ = k₂), CycleOrbRel (heq ▸ c₁) c₂ := by
  have hv : c₁.1 t₁ = c₂.1 t₂ := congrArg Sigma.fst hh1
  have hwalk : ∀ d : ℕ,
      (⟨c₁.1 (t₁ + Fin.ofNat k₁ d), c₁.2.1 (t₁ + Fin.ofNat k₁ d)⟩ : NineHalfEdge n) =
        ⟨c₂.1 (t₂ + Fin.ofNat k₂ d), c₂.2.1 (t₂ + Fin.ofNat k₂ d)⟩ ∧
      (⟨c₁.1 (t₁ + Fin.ofNat k₁ d), c₁.2.2 (t₁ + Fin.ofNat k₁ d)⟩ : NineHalfEdge n) =
        ⟨c₂.1 (t₂ + Fin.ofNat k₂ d), c₂.2.2 (t₂ + Fin.ofNat k₂ d)⟩ := by
    intro d
    induction d with
    | zero =>
      have h0₁ : t₁ + Fin.ofNat k₁ 0 = t₁ := by ext; simp
      have h0₂ : t₂ + Fin.ofNat k₂ 0 = t₂ := by ext; simp
      rw [h0₁, h0₂]
      exact ⟨hh1, hh2⟩
    | succ d ih =>
      rcases ih with ⟨ih1, ih2⟩
      have hstep1 : t₁ + Fin.ofNat k₁ (d + 1) = t₁ + Fin.ofNat k₁ d + 1 := by
        ext
        simp [Fin.val_add, Nat.add_assoc]
      have hstep2 : t₂ + Fin.ofNat k₂ (d + 1) = t₂ + Fin.ofNat k₂ d + 1 := by
        ext
        simp [Fin.val_add, Nat.add_assoc]
      have hnext1 :
          (⟨c₁.1 (t₁ + Fin.ofNat k₁ (d + 1)), c₁.2.1 (t₁ + Fin.ofNat k₁ (d + 1))⟩ :
            NineHalfEdge n) =
          ⟨c₂.1 (t₂ + Fin.ofNat k₂ (d + 1)), c₂.2.1 (t₂ + Fin.ofNat k₂ (d + 1))⟩ := by
        have hp1 := hc₁.2.2 (t₁ + Fin.ofNat k₁ d)
        have hp2 := hc₂.2.2 (t₂ + Fin.ofNat k₂ d)
        rw [hstep1, hstep2, ← hp1, ← hp2, ih2]
      have hv_next : c₁.1 (t₁ + Fin.ofNat k₁ (d + 1)) =
          c₂.1 (t₂ + Fin.ofNat k₂ (d + 1)) :=
        congrArg Sigma.fst hnext1
      have hne_c1 :
          (⟨c₁.1 (t₁ + Fin.ofNat k₁ (d + 1)), c₁.2.1 (t₁ + Fin.ofNat k₁ (d + 1))⟩ :
            NineHalfEdge n) ≠
          ⟨c₁.1 (t₁ + Fin.ofNat k₁ (d + 1)), c₁.2.2 (t₁ + Fin.ofNat k₁ (d + 1))⟩ :=
        fun h ↦ hc₁.2.1 (t₁ + Fin.ofNat k₁ (d + 1))
          (heq_iff_eq.mp (Sigma.mk.inj h).2)
      have hor := hdeg2 (c₁.1 (t₁ + Fin.ofNat k₁ (d + 1)))
        ⟨c₁.1 (t₁ + Fin.ofNat k₁ (d + 1)), c₁.2.1 (t₁ + Fin.ofNat k₁ (d + 1))⟩
        ⟨c₁.1 (t₁ + Fin.ofNat k₁ (d + 1)), c₁.2.2 (t₁ + Fin.ofNat k₁ (d + 1))⟩
        ⟨c₂.1 (t₂ + Fin.ofNat k₂ (d + 1)), c₂.2.2 (t₂ + Fin.ofNat k₂ (d + 1))⟩
        rfl rfl hv_next.symm
        ⟨t₁ + Fin.ofNat k₁ (d + 1), Or.inl rfl⟩
        ⟨t₁ + Fin.ofNat k₁ (d + 1), Or.inr rfl⟩
        ⟨t₂ + Fin.ofNat k₂ (d + 1), Or.inr rfl⟩ hne_c1
      refine ⟨hnext1, ?_⟩
      rcases hor with heq1 | heq2
      · exfalso
        have h21 :
            (⟨c₂.1 (t₂ + Fin.ofNat k₂ (d + 1)), c₂.2.2 (t₂ + Fin.ofNat k₂ (d + 1))⟩ :
              NineHalfEdge n) =
            ⟨c₂.1 (t₂ + Fin.ofNat k₂ (d + 1)), c₂.2.1 (t₂ + Fin.ofNat k₂ (d + 1))⟩ :=
          heq1.trans hnext1
        exact hc₂.2.1 (t₂ + Fin.ofNat k₂ (d + 1))
          (heq_iff_eq.mp (Sigma.mk.inj h21).2).symm
      · exact heq2.symm
  have hk2_dvd_k1 : k₂ ∣ k₁ := by
    have hv_k1 := congrArg Sigma.fst (hwalk k₁).1
    have ht1_k1 : t₁ + Fin.ofNat k₁ k₁ = t₁ := by ext; simp
    rw [ht1_k1] at hv_k1
    have ht2_eq : t₂ + Fin.ofNat k₂ k₁ = t₂ := hc₂.1 (hv_k1.symm.trans hv)
    obtain ⟨a, ha⟩ := t₂
    have hval : (a + k₁ % k₂) % k₂ = a := by
      simpa [Fin.val_add] using congrArg Fin.val ht2_eq
    exact Nat.dvd_iff_mod_eq_zero.mpr <| by
      have hlt2 : k₁ % k₂ < k₂ := Nat.mod_lt k₁ (Nat.pos_of_ne_zero (NeZero.ne k₂))
      rcases lt_or_ge (a + k₁ % k₂) k₂ with hsum | hsum
      · rw [Nat.mod_eq_of_lt hsum] at hval; omega
      · have hmod := Nat.mod_eq_sub_mod hsum
        have hlt3 : a + k₁ % k₂ - k₂ < k₂ := by omega
        rw [Nat.mod_eq_of_lt hlt3] at hmod
        omega
  have hk1_dvd_k2 : k₁ ∣ k₂ := by
    have hv_k2 := congrArg Sigma.fst (hwalk k₂).1
    have ht2_k2 : t₂ + Fin.ofNat k₂ k₂ = t₂ := by ext; simp
    rw [ht2_k2] at hv_k2
    have ht1_eq : t₁ + Fin.ofNat k₁ k₂ = t₁ := hc₁.1 (hv_k2.trans hv.symm)
    obtain ⟨a, ha⟩ := t₁
    have hval : (a + k₂ % k₁) % k₁ = a := by
      simpa [Fin.val_add] using congrArg Fin.val ht1_eq
    exact Nat.dvd_iff_mod_eq_zero.mpr <| by
      have hlt2 : k₂ % k₁ < k₁ := Nat.mod_lt k₂ (Nat.pos_of_ne_zero (NeZero.ne k₁))
      rcases lt_or_ge (a + k₂ % k₁) k₁ with hsum | hsum
      · rw [Nat.mod_eq_of_lt hsum] at hval; omega
      · have hmod := Nat.mod_eq_sub_mod hsum
        have hlt3 : a + k₂ % k₁ - k₁ < k₁ := by omega
        rw [Nat.mod_eq_of_lt hlt3] at hmod
        omega
  have heq : k₁ = k₂ := Nat.dvd_antisymm hk1_dvd_k2 hk2_dvd_k1
  subst heq
  refine ⟨rfl, ⟨(false, t₁ - t₂), ?_⟩⟩
  have hcast : ∀ i : Fin k₁, Fin.ofNat k₁ (i - t₂).val = i - t₂ := fun i ↦ by ext; simp
  have hidx : ∀ i : Fin k₁, i + (t₁ - t₂) = t₁ + Fin.ofNat k₁ (i - t₂).val := fun i ↦ by
    rw [hcast i]; abel
  have hidx2 : ∀ i : Fin k₁, t₂ + Fin.ofNat k₁ (i - t₂).val = i := fun i ↦ by
    rw [hcast i]; abel
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · dsimp only [dihedralAct]
    have hf := congrArg Sigma.fst (hwalk (i - t₂).val).1
    dsimp only at hf
    rw [hidx i, hf, hidx2 i]
  · dsimp only [dihedralAct]
    have h1 := (hwalk (i - t₂).val).1
    rw [hidx2 i] at h1
    rw [hidx i]
    exact eq_of_heq (Sigma.mk.inj h1).2
  · dsimp only [dihedralAct]
    have h2 := (hwalk (i - t₂).val).2
    rw [hidx2 i] at h2
    rw [hidx i]
    exact eq_of_heq (Sigma.mk.inj h2).2

/-- Key structural inequality: every overlapping consistent cycle tuple has at least one more
edge than vertex (`#(tupleVertexSet C) + 1 ≤ #(tupleEdgePairs C)`). -/
theorem card_vertexSet_lt_card_edgePairs_of_overlapping {n K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple n K j} (hC : IsConsistentCycleTuple C)
    (hover : ¬ IsDisjointCycleTuple C) :
    #(tupleVertexSet C) + 1 ≤ #(tupleEdgePairs C) := by
  classical
  have hle : #(tupleVertexSet C) ≤ #(tupleEdgePairs C) := by
    have h1 := two_mul_card_tupleVertexSet_le hC
    rw [card_tupleHalfEdges_eq_two_mul hC] at h1
    omega
  by_contra hlt
  have heq_ve : #(tupleVertexSet C) = #(tupleEdgePairs C) := by omega
  have hhe_eq : #(tupleHalfEdges C) = 2 * #(tupleVertexSet C) := by
    rw [card_tupleHalfEdges_eq_two_mul hC, heq_ve]
  rcases hC with ⟨σ₀, hσ₀P, hσ₀C⟩
  have hσ₀ := SimpleGraph.mem_pairingFinset.mp hσ₀P
  have hfib_le2 : ∀ v ∈ tupleVertexSet C,
      #((tupleHalfEdges C).filter fun x : NineHalfEdge n ↦ x.1 = v) ≤ 2 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨v₀, hv₀, hgt2⟩
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := tupleHalfEdges C) (t := tupleVertexSet C) (f := fun x : NineHalfEdge n ↦ x.1)
      (fun x hx ↦ by
        rw [Finset.mem_coe, mem_tupleHalfEdges_iff] at hx
        rw [Finset.mem_coe]
        rcases hx with ⟨s, t, rfl | rfl⟩ <;>
          exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    have hge_all : ∀ v ∈ tupleVertexSet C,
        2 ≤ #((tupleHalfEdges C).filter fun x : NineHalfEdge n ↦ x.1 = v) := by
      intro v hv
      simp only [tupleVertexSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image] at hv
      rcases hv with ⟨s, t, rfl⟩
      let x₁ : NineHalfEdge n := ⟨(C s).1 t, (C s).2.1 t⟩
      let x₂ : NineHalfEdge n := ⟨(C s).1 t, (C s).2.2 t⟩
      have hne : x₁ ≠ x₂ :=
        fun h ↦ (hσ₀C.1 s).2.1 t (heq_iff_eq.mp (Sigma.mk.inj h).2)
      calc 2 = #({x₁, x₂} : Finset (NineHalfEdge n)) := (Finset.card_pair hne).symm
        _ ≤ #((tupleHalfEdges C).filter fun x ↦ x.1 = (C s).1 t) := by
          refine Finset.card_le_card fun z hz ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Finset.mem_filter]
          dsimp only [tupleHalfEdges]
          rcases hz with rfl | rfl
          · exact ⟨Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
              Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
                Finset.mem_insert.mpr (Or.inl rfl)⟩⟩, rfl⟩
          · exact ⟨Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
              Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
                Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩⟩, rfl⟩
    have hconst_sum : ∑ _ ∈ tupleVertexSet C, 2 = 2 * #(tupleVertexSet C) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_gt : 2 * #(tupleVertexSet C) <
        ∑ v ∈ tupleVertexSet C, #((tupleHalfEdges C).filter fun x ↦ x.1 = v) := by
      rw [← hconst_sum]
      exact Finset.sum_lt_sum hge_all ⟨v₀, hv₀, hgt2⟩
    omega
  have hdeg2 : ∀ v : Fin n, ∀ x₁ x₂ x₃ : NineHalfEdge n,
      x₁.1 = v → x₂.1 = v → x₃.1 = v →
      x₁ ∈ tupleHalfEdges C → x₂ ∈ tupleHalfEdges C → x₃ ∈ tupleHalfEdges C →
      x₁ ≠ x₂ → x₃ = x₁ ∨ x₃ = x₂ := by
    intro v x₁ x₂ x₃ hv1 hv2 hv3 hx1 hx2 hx3 hne
    have hv_mem : v ∈ tupleVertexSet C := by
      dsimp only [tupleHalfEdges] at hx1
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx1
      rcases hx1 with ⟨s, t, hx1⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl <;>
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨t, Finset.mem_univ _, hv1⟩⟩
    have hsub : ({x₁, x₂, x₃} : Finset (NineHalfEdge n)) ⊆
        (tupleHalfEdges C).filter fun x ↦ x.1 = v := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      rcases hz with rfl | rfl | rfl
      · exact ⟨hx1, hv1⟩
      · exact ⟨hx2, hv2⟩
      · exact ⟨hx3, hv3⟩
    have hcard_le : #({x₁, x₂, x₃} : Finset (NineHalfEdge n)) ≤ 2 :=
      (Finset.card_le_card hsub).trans (hfib_le2 v hv_mem)
    by_contra hnot3
    push Not at hnot3
    have hcard3 : #({x₁, x₂, x₃} : Finset (NineHalfEdge n)) = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hnot3.2.symm]
      · simp [hne, hnot3.1.symm]
    omega
  have hinj_st : Function.Injective
      (fun p : Σ s : CycleSlot K j, Fin (s.1.val + 1) ↦ (C p.1).1 p.2) := by
    rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ hv
    dsimp only at hv
    have hmem_he : ∀ (s : CycleSlot K j) (t : Fin (s.1.val + 1)),
        (⟨(C s).1 t, (C s).2.1 t⟩ : NineHalfEdge n) ∈ tupleHalfEdges C ∧
        (⟨(C s).1 t, (C s).2.2 t⟩ : NineHalfEdge n) ∈ tupleHalfEdges C := by
      intro s t
      dsimp only [tupleHalfEdges]
      exact ⟨Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
          Finset.mem_insert.mpr (Or.inl rfl)⟩⟩,
       Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
          Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩⟩⟩
    have hor := hdeg2 ((C s₁).1 t₁)
      ⟨(C s₁).1 t₁, (C s₁).2.1 t₁⟩ ⟨(C s₁).1 t₁, (C s₁).2.2 t₁⟩
      ⟨(C s₂).1 t₂, (C s₂).2.1 t₂⟩
      rfl rfl hv.symm (hmem_he s₁ t₁).1 (hmem_he s₁ t₁).2 (hmem_he s₂ t₂).1
      (fun h ↦ (hσ₀C.1 s₁).2.1 t₁ (heq_iff_eq.mp (Sigma.mk.inj h).2))
    have hdeg2_walk : ∀ (k₁ k₂ : ℕ) [NeZero k₁] [NeZero k₂]
        (c₁ : DirectedCycleData n k₁) (c₂ : DirectedCycleData n k₂),
        (∀ t, (⟨c₁.1 t, c₁.2.1 t⟩ : NineHalfEdge n) ∈ tupleHalfEdges C ∧
              (⟨c₁.1 t, c₁.2.2 t⟩ : NineHalfEdge n) ∈ tupleHalfEdges C) →
        (∀ t, (⟨c₂.1 t, c₂.2.1 t⟩ : NineHalfEdge n) ∈ tupleHalfEdges C ∧
              (⟨c₂.1 t, c₂.2.2 t⟩ : NineHalfEdge n) ∈ tupleHalfEdges C) →
        ∀ (v : Fin n) (x₁ x₂ x₃ : NineHalfEdge n),
          x₁.1 = v → x₂.1 = v → x₃.1 = v →
          (∃ t, x₁ = ⟨c₁.1 t, c₁.2.1 t⟩ ∨ x₁ = ⟨c₁.1 t, c₁.2.2 t⟩) →
          (∃ t, x₂ = ⟨c₁.1 t, c₁.2.1 t⟩ ∨ x₂ = ⟨c₁.1 t, c₁.2.2 t⟩) →
          (∃ t, x₃ = ⟨c₂.1 t, c₂.2.1 t⟩ ∨ x₃ = ⟨c₂.1 t, c₂.2.2 t⟩) →
          x₁ ≠ x₂ → x₃ = x₁ ∨ x₃ = x₂ := by
      intro k₁ k₂ _ _ c₁ c₂ hm₁ hm₂ v x₁ x₂ x₃ hv1 hv2 hv3 hx1 hx2 hx3 hne
      refine hdeg2 v x₁ x₂ x₃ hv1 hv2 hv3 ?_ ?_ ?_ hne
      · rcases hx1 with ⟨t, rfl | rfl⟩ <;> [exact (hm₁ t).1; exact (hm₁ t).2]
      · rcases hx2 with ⟨t, rfl | rfl⟩ <;> [exact (hm₁ t).1; exact (hm₁ t).2]
      · rcases hx3 with ⟨t, rfl | rfl⟩ <;> [exact (hm₂ t).1; exact (hm₂ t).2]
    have hs_eq : s₁ = s₂ := by
      by_contra hs_ne
      rcases hor with h11 | h12
      · have h22 : (⟨(C s₂).1 t₂, (C s₂).2.2 t₂⟩ : NineHalfEdge n) =
            ⟨(C s₁).1 t₁, (C s₁).2.2 t₁⟩ := by
          have hor2 := hdeg2 ((C s₁).1 t₁)
            ⟨(C s₁).1 t₁, (C s₁).2.1 t₁⟩ ⟨(C s₁).1 t₁, (C s₁).2.2 t₁⟩
            ⟨(C s₂).1 t₂, (C s₂).2.2 t₂⟩
            rfl rfl hv.symm (hmem_he s₁ t₁).1 (hmem_he s₁ t₁).2 (hmem_he s₂ t₂).2
            (fun h ↦ (hσ₀C.1 s₁).2.1 t₁ (heq_iff_eq.mp (Sigma.mk.inj h).2))
          rcases hor2 with ha | hb
          · exfalso
            exact (hσ₀C.1 s₂).2.1 t₂
              (heq_iff_eq.mp (Sigma.mk.inj (h11.trans ha.symm)).2)
          · exact hb
        obtain ⟨heq_k, horb⟩ := walk_cycle_eq_of_shared_halfEdges
          (hσ₀C.1 s₁) (hσ₀C.1 s₂)
          (hdeg2_walk _ _ (C s₁) (C s₂) (hmem_he s₁) (hmem_he s₂))
          h11.symm h22.symm
        have heq_r : s₁.1 = s₂.1 := Fin.ext (Nat.succ_inj.mp heq_k)
        rcases s₁ with ⟨r₁, a₁⟩
        rcases s₂ with ⟨r₂, a₂⟩
        dsimp only at heq_r
        subst heq_r
        exact hσ₀C.2 ⟨r₁, a₁⟩ ⟨r₁, a₂⟩ rfl
          (fun h ↦ hs_ne (Sigma.ext rfl (heq_of_eq h))) horb
      · let c₂' := dihedralAct (true, 0) (C s₂)
        have hc₂' : IsDirectedCycle σ₀ c₂' := dihedralAct_preserves hσ₀ (true, 0) (hσ₀C.1 s₂)
        have hh1' : (⟨(C s₁).1 t₁, (C s₁).2.1 t₁⟩ : NineHalfEdge n) =
            ⟨c₂'.1 (-t₂), c₂'.2.1 (-t₂)⟩ := by
          have hor2 := hdeg2 ((C s₁).1 t₁)
            ⟨(C s₁).1 t₁, (C s₁).2.1 t₁⟩ ⟨(C s₁).1 t₁, (C s₁).2.2 t₁⟩
            ⟨(C s₂).1 t₂, (C s₂).2.2 t₂⟩
            rfl rfl hv.symm (hmem_he s₁ t₁).1 (hmem_he s₁ t₁).2 (hmem_he s₂ t₂).2
            (fun h ↦ (hσ₀C.1 s₁).2.1 t₁ (heq_iff_eq.mp (Sigma.mk.inj h).2))
          dsimp only [c₂', dihedralAct]
          rw [neg_neg, add_zero]
          rcases hor2 with ha | hb
          · exact ha.symm
          · exfalso
            exact (hσ₀C.1 s₂).2.1 t₂
              (heq_iff_eq.mp (Sigma.mk.inj (hb.trans h12.symm)).2).symm
        have hh2' : (⟨(C s₁).1 t₁, (C s₁).2.2 t₁⟩ : NineHalfEdge n) =
            ⟨c₂'.1 (-t₂), c₂'.2.2 (-t₂)⟩ := by
          dsimp only [c₂', dihedralAct]
          rw [neg_neg, add_zero]
          exact h12.symm
        have hm₂' : ∀ t, (⟨c₂'.1 t, c₂'.2.1 t⟩ : NineHalfEdge n) ∈ tupleHalfEdges C ∧
              (⟨c₂'.1 t, c₂'.2.2 t⟩ : NineHalfEdge n) ∈ tupleHalfEdges C := by
          intro t
          dsimp only [c₂', dihedralAct]
          rw [add_zero]
          exact ⟨(hmem_he s₂ (-t)).2, (hmem_he s₂ (-t)).1⟩
        obtain ⟨heq_k, horb⟩ := walk_cycle_eq_of_shared_halfEdges
          (hσ₀C.1 s₁) hc₂'
          (hdeg2_walk _ _ (C s₁) c₂' (hmem_he s₁) hm₂')
          hh1' hh2'
        have heq_r : s₁.1 = s₂.1 := Fin.ext (Nat.succ_inj.mp heq_k)
        rcases s₁ with ⟨r₁, a₁⟩
        rcases s₂ with ⟨r₂, a₂⟩
        dsimp only at heq_r
        subst heq_r
        exact hσ₀C.2 ⟨r₁, a₁⟩ ⟨r₁, a₂⟩ rfl
          (fun h ↦ hs_ne (Sigma.ext rfl (heq_of_eq h)))
          (cycleOrbRel_equivalence.trans horb (cycleOrbRel_equivalence.symm ⟨(true, 0), rfl⟩))
    subst hs_eq
    exact Sigma.ext rfl (heq_of_eq ((hσ₀C.1 s₁).1 hv))
  apply hover
  dsimp only [IsDisjointCycleTuple, tupleVertexSet, totalCycleLen]
  have hunion_eq :
      (Finset.univ.biUnion fun s : CycleSlot K j ↦ Finset.univ.image (C s).1) =
      Finset.univ.image (fun p : Σ s : CycleSlot K j, Fin (s.1.val + 1) ↦ (C p.1).1 p.2) := by
    ext v
    simp
  rw [hunion_eq, Finset.card_image_of_injective _ hinj_st, Finset.card_univ, Fintype.card_sigma]
  simp

theorem card_disjoint_cycleTuple_eq {m K : ℕ} (j : Fin K → ℕ)
    (hm : totalCycleLen K j ≤ 2 * m)
    [Fintype {C : CycleTuple (2 * m) K j //
      IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C}] :
    Fintype.card {C : CycleTuple (2 * m) K j //
      IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C} =
    (2 * m).descFactorial (totalCycleLen K j) * 72 ^ (totalCycleLen K j) := by
  classical
  let Pos := Σ s : CycleSlot K j, Fin (s.1.val + 1)
  have hcard_pos : Fintype.card Pos = totalCycleLen K j := by
    dsimp only [Pos, totalCycleLen]
    rw [Fintype.card_sigma]
    simp
  let HalfChoice := {q : Fin 9 × Fin 9 // q.1 ≠ q.2}
  have hcard_half : Fintype.card HalfChoice = 72 := by
    dsimp only [HalfChoice]
    decide
  have hbij :
      Fintype.card {C : CycleTuple (2 * m) K j //
        IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C} =
      Fintype.card ((Pos ↪ Fin (2 * m)) × (Pos → HalfChoice)) := by
    refine Fintype.card_congr
      { toFun := fun ⟨C, hcons, hdisj⟩ ↦
          (⟨fun p ↦ (C p.1).1 p.2, by
              have hunion : tupleVertexSet C =
                  Finset.univ.image (fun p : Pos ↦ (C p.1).1 p.2) := by
                ext v; simp [tupleVertexSet, Pos]
              dsimp only [IsDisjointCycleTuple] at hdisj
              rw [hunion] at hdisj
              have hcard_img :
                  #(Finset.univ.image fun p : Pos ↦ (C p.1).1 p.2) =
                  #(Finset.univ : Finset Pos) := by
                rw [hdisj, Finset.card_univ, hcard_pos]
              exact fun p₁ p₂ h ↦
                (Finset.card_image_iff.mp hcard_img) (Finset.mem_univ p₁) (Finset.mem_univ p₂) h⟩,
           fun p ↦ ⟨((C p.1).2.1 p.2, (C p.1).2.2 p.2), by
             rcases hcons with ⟨_, _, hσ₀C⟩
             exact (hσ₀C.1 p.1).2.1 p.2⟩)
        invFun := fun ⟨emb, hch⟩ ↦
          ⟨fun s ↦ (fun t ↦ emb ⟨s, t⟩, fun t ↦ (hch ⟨s, t⟩).1.1, fun t ↦ (hch ⟨s, t⟩).1.2), by
            refine ⟨?_, ?_⟩
            · let f (x : NineHalfEdge (2 * m)) : NineHalfEdge (2 * m) :=
                if hx : ∃ p : Pos, x = ⟨emb p, (hch p).1.2⟩ then
                  let p := Classical.choose hx
                  ⟨emb ⟨p.1, p.2 + 1⟩, (hch ⟨p.1, p.2 + 1⟩).1.1⟩
                else if hy : ∃ p : Pos,
                    x = ⟨emb ⟨p.1, p.2 + 1⟩, (hch ⟨p.1, p.2 + 1⟩).1.1⟩ then
                  let p := Classical.choose hy
                  ⟨emb p, (hch p).1.2⟩
                else x
              let H : Finset (NineHalfEdge (2 * m)) :=
                Finset.univ.biUnion fun p : Pos ↦
                  {⟨emb p, (hch p).1.1⟩, ⟨emb p, (hch p).1.2⟩}
              have hH_card : #H = 2 * Fintype.card Pos := by
                dsimp only [H]
                rw [Finset.card_biUnion]
                · have h2 : ∀ p : Pos, #({⟨emb p, (hch p).1.1⟩, ⟨emb p, (hch p).1.2⟩} :
                      Finset (NineHalfEdge (2 * m))) = 2 := fun p ↦
                    Finset.card_pair fun h ↦
                      (hch p).2 (heq_iff_eq.mp (Sigma.mk.inj h).2)
                  rw [Finset.sum_congr rfl fun p _ ↦ h2 p, Finset.sum_const, Finset.card_univ,
                    smul_eq_mul, mul_comm]
                · intro p₁ _ p₂ _ hne
                  dsimp only [Function.onFun]
                  rw [Finset.disjoint_left]
                  intro z hz₁ hz₂
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
                  apply hne
                  apply emb.injective
                  rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h <;>
                    exact congrArg Sigma.fst h
              have heven_compl : Even (Fintype.card {x : NineHalfEdge (2 * m) // x ∉ H}) := by
                rw [Fintype.card_subtype_compl, Fintype.card_coe, hH_card, hcard_pos]
                have hle_V : totalCycleLen K j ≤ 9 * m := by omega
                exact ⟨9 * m - totalCycleLen K j, by
                  have htot : Fintype.card (NineHalfEdge (2 * m)) = 18 * m := by
                    rw [card_nineHalfEdge]
                    ring
                  omega⟩
              rcases heven_compl with ⟨r_compl, hr_compl⟩
              let e_compl : {x : NineHalfEdge (2 * m) // x ∉ H} ≃ Fin (2 * r_compl) :=
                Fintype.equivFinOfCardEq (by omega)
              let swapVal (a : ℕ) : ℕ := if Even a then a + 1 else a - 1
              have hswap_lt : ∀ a < 2 * r_compl, swapVal a < 2 * r_compl := by
                intro a ha
                dsimp only [swapVal]
                rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
                · subst hk
                  have hev : Even (k + k) := Even.add_self k
                  simp only [hev, ↓reduceIte]; omega
                · subst hk
                  simp only [Nat.not_even_two_mul_add_one k, ↓reduceIte]; omega
              have hswap_invol : ∀ a, swapVal (swapVal a) = a := by
                intro a
                dsimp only [swapVal]
                rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
                · subst hk
                  have hev : Even (k + k) := Even.add_self k
                  have hodd : ¬ Even (k + k + 1) := by
                    rw [← two_mul]; exact Nat.not_even_two_mul_add_one k
                  simp only [hev, hodd, ↓reduceIte]; omega
                · subst hk
                  have hev : Even (k + k) := Even.add_self k
                  have hsub : 2 * k + 1 - 1 = k + k := by omega
                  simp only [Nat.not_even_two_mul_add_one k, hsub, hev, ↓reduceIte]; omega
              have hswap_ne : ∀ a, swapVal a ≠ a := by
                intro a
                dsimp only [swapVal]
                rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
                · subst hk
                  have hev : Even (k + k) := Even.add_self k
                  simp only [hev, ↓reduceIte]; omega
                · subst hk
                  simp only [Nat.not_even_two_mul_add_one k, ↓reduceIte]; omega
              let τ_fin : Equiv.Perm (Fin (2 * r_compl)) :=
                { toFun := fun i ↦ ⟨swapVal i.val, hswap_lt i.val i.2⟩
                  invFun := fun i ↦ ⟨swapVal i.val, hswap_lt i.val i.2⟩
                  left_inv := fun i ↦ Fin.ext (hswap_invol i.val)
                  right_inv := fun i ↦ Fin.ext (hswap_invol i.val) }
              have hp1 : ∀ p : Pos, ⟨emb p, (hch p).1.1⟩ ∈ H := by
                intro p
                dsimp only [H]
                exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
                  Finset.mem_insert.mpr (Or.inl rfl)⟩
              have hp2 : ∀ p : Pos, ⟨emb p, (hch p).1.2⟩ ∈ H := by
                intro p
                dsimp only [H]
                exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
                  Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩
              have hunique_p2 : ∀ p₁ p₂ : Pos,
                  (⟨emb p₁, (hch p₁).1.2⟩ : NineHalfEdge (2 * m)) = ⟨emb p₂, (hch p₂).1.2⟩ →
                  p₁ = p₂ := fun _ _ h ↦ emb.injective (congrArg Sigma.fst h)
              have hunique_p1 : ∀ p₁ p₂ : Pos,
                  (⟨emb ⟨p₁.1, p₁.2 + 1⟩, (hch ⟨p₁.1, p₁.2 + 1⟩).1.1⟩ : NineHalfEdge (2 * m)) =
                  ⟨emb ⟨p₂.1, p₂.2 + 1⟩, (hch ⟨p₂.1, p₂.2 + 1⟩).1.1⟩ → p₁ = p₂ := by
                intro p₁ p₂ h
                have h1 : (⟨p₁.1, p₁.2 + 1⟩ : Pos) = ⟨p₂.1, p₂.2 + 1⟩ :=
                  emb.injective (congrArg Sigma.fst h)
                rcases p₁ with ⟨s₁, t₁⟩
                rcases p₂ with ⟨s₂, t₂⟩
                dsimp only at h1
                have hs : s₁ = s₂ := (Sigma.mk.inj h1).1
                subst hs
                have ht : t₁ + 1 = t₂ + 1 := eq_of_heq (Sigma.mk.inj h1).2
                exact Sigma.ext rfl (heq_of_eq (add_right_cancel ht))
              have hdisj_12 : ∀ p₁ p₂ : Pos,
                  (⟨emb p₁, (hch p₁).1.2⟩ : NineHalfEdge (2 * m)) ≠
                  ⟨emb ⟨p₂.1, p₂.2 + 1⟩, (hch ⟨p₂.1, p₂.2 + 1⟩).1.1⟩ := by
                intro p₁ p₂ h
                have hp : p₁ = ⟨p₂.1, p₂.2 + 1⟩ := emb.injective (congrArg Sigma.fst h)
                subst hp
                exact (hch ⟨p₂.1, p₂.2 + 1⟩).2.symm
                  (heq_iff_eq.mp (Sigma.mk.inj h).2)
              let g (x : NineHalfEdge (2 * m)) : NineHalfEdge (2 * m) :=
                if hx : x ∈ H then f x
                else (e_compl.symm (τ_fin (e_compl ⟨x, hx⟩))).1
              have hf_p2 : ∀ p : Pos, f ⟨emb p, (hch p).1.2⟩ =
                  ⟨emb ⟨p.1, p.2 + 1⟩, (hch ⟨p.1, p.2 + 1⟩).1.1⟩ := by
                intro p
                have hex : ∃ q : Pos, (⟨emb p, (hch p).1.2⟩ : NineHalfEdge (2 * m)) =
                    ⟨emb q, (hch q).1.2⟩ := ⟨p, rfl⟩
                dsimp only [f]
                simp only [hex, ↓reduceDIte]
                have hq : Classical.choose hex = p :=
                  hunique_p2 _ _ (Classical.choose_spec hex).symm
                rw [hq]
              have hf_p1 : ∀ p : Pos,
                  f ⟨emb ⟨p.1, p.2 + 1⟩, (hch ⟨p.1, p.2 + 1⟩).1.1⟩ =
                  ⟨emb p, (hch p).1.2⟩ := by
                intro p
                have hnot : ¬ ∃ q : Pos,
                    (⟨emb ⟨p.1, p.2 + 1⟩, (hch ⟨p.1, p.2 + 1⟩).1.1⟩ : NineHalfEdge (2 * m)) =
                    ⟨emb q, (hch q).1.2⟩ := by
                  rintro ⟨q, hq⟩; exact hdisj_12 q p hq.symm
                have hex : ∃ q : Pos,
                    (⟨emb ⟨p.1, p.2 + 1⟩, (hch ⟨p.1, p.2 + 1⟩).1.1⟩ : NineHalfEdge (2 * m)) =
                    ⟨emb ⟨q.1, q.2 + 1⟩, (hch ⟨q.1, q.2 + 1⟩).1.1⟩ := ⟨p, rfl⟩
                dsimp only [f]
                simp only [hnot, hex, ↓reduceDIte]
                have hq : Classical.choose hex = p :=
                  hunique_p1 _ _ (Classical.choose_spec hex).symm
                rw [hq]
              have hg_invol : ∀ x, g (g x) = x := by
                intro x
                by_cases hx : x ∈ H
                · dsimp only [H] at hx
                  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with ⟨p, rfl | rfl⟩
                  · let q : Pos := ⟨p.1, p.2 - 1⟩
                    have hq_eq : (⟨emb ⟨q.1, q.2 + 1⟩, (hch ⟨q.1, q.2 + 1⟩).1.1⟩ :
                        NineHalfEdge (2 * m)) = ⟨emb p, (hch p).1.1⟩ := by
                      dsimp only [q]; simp [sub_add_cancel]
                    rw [← hq_eq]
                    have hm1 : (⟨emb ⟨q.1, q.2 + 1⟩, (hch ⟨q.1, q.2 + 1⟩).1.1⟩ :
                        NineHalfEdge (2 * m)) ∈ H := hp1 _
                    have hm2 : (⟨emb q, (hch q).1.2⟩ : NineHalfEdge (2 * m)) ∈ H := hp2 q
                    dsimp only [g]
                    simp only [hm1, hm2, ↓reduceDIte, hf_p1 q, hf_p2 q]
                  · have hm2 : (⟨emb p, (hch p).1.2⟩ : NineHalfEdge (2 * m)) ∈ H := hp2 p
                    have hm1 : (⟨emb ⟨p.1, p.2 + 1⟩, (hch ⟨p.1, p.2 + 1⟩).1.1⟩ :
                        NineHalfEdge (2 * m)) ∈ H := hp1 _
                    dsimp only [g]
                    simp only [hm2, hm1, ↓reduceDIte, hf_p2 p, hf_p1 p]
                · set y := e_compl.symm (τ_fin (e_compl ⟨x, hx⟩))
                  have hy : y.1 ∉ H := y.2
                  have hy_sub : (⟨y.1, hy⟩ : {z : NineHalfEdge (2 * m) // z ∉ H}) = y :=
                    Subtype.ext rfl
                  dsimp only [g]
                  rw [dite_eq_right_of_eq_false (eq_false hx),
                    dite_eq_right_of_eq_false (eq_false hy)]
                  change (e_compl.symm (τ_fin (e_compl ⟨y.1, hy⟩))).1 = x
                  rw [hy_sub]
                  dsimp only [y]
                  have hτ_invol : ∀ i, τ_fin (τ_fin i) = i := fun i ↦ Fin.ext (hswap_invol i.val)
                  rw [e_compl.apply_symm_apply, hτ_invol, e_compl.symm_apply_apply]
              have hg_ne : ∀ x, g x ≠ x := by
                intro x
                by_cases hx : x ∈ H
                · dsimp only [H] at hx
                  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with ⟨p, rfl | rfl⟩
                  · let q : Pos := ⟨p.1, p.2 - 1⟩
                    have hq_eq : (⟨emb ⟨q.1, q.2 + 1⟩, (hch ⟨q.1, q.2 + 1⟩).1.1⟩ :
                        NineHalfEdge (2 * m)) = ⟨emb p, (hch p).1.1⟩ := by
                      dsimp only [q]; simp [sub_add_cancel]
                    rw [← hq_eq]
                    have hm1 : (⟨emb ⟨q.1, q.2 + 1⟩, (hch ⟨q.1, q.2 + 1⟩).1.1⟩ :
                        NineHalfEdge (2 * m)) ∈ H := hp1 _
                    dsimp only [g]
                    simp only [hm1, ↓reduceDIte, hf_p1 q]
                    exact hdisj_12 q q
                  · have hm2 : (⟨emb p, (hch p).1.2⟩ : NineHalfEdge (2 * m)) ∈ H := hp2 p
                    dsimp only [g]
                    simp only [hm2, ↓reduceDIte, hf_p2 p]
                    exact (hdisj_12 p p).symm
                · dsimp only [g]
                  simp only [hx, ↓reduceDIte]
                  intro heq
                  have hsub : e_compl.symm (τ_fin (e_compl ⟨x, hx⟩)) = ⟨x, hx⟩ :=
                    Subtype.ext heq
                  have hfin := congrArg e_compl hsub
                  rw [e_compl.apply_symm_apply] at hfin
                  have hval := congrArg Fin.val hfin
                  dsimp only [τ_fin] at hval
                  exact hswap_ne _ hval
              let σ₀ : NinePairing (2 * m) :=
                { toFun := g, invFun := g, left_inv := hg_invol, right_inv := hg_invol }
              refine ⟨σ₀, SimpleGraph.mem_pairingFinset.mpr ⟨hg_invol, hg_ne⟩, ?_⟩
              refine ⟨fun s ↦ ⟨fun t₁ t₂ h ↦ ?_, fun t ↦ (hch ⟨s, t⟩).2, fun t ↦ ?_⟩, ?_⟩
              · exact (Sigma.mk.inj (emb.injective h)).2 |> eq_of_heq
              · change g ⟨emb ⟨s, t⟩, (hch ⟨s, t⟩).1.2⟩ = ⟨emb ⟨s, t + 1⟩, (hch ⟨s, t + 1⟩).1.1⟩
                dsimp only [g]
                simp only [hp2 ⟨s, t⟩, ↓reduceDIte, hf_p2 ⟨s, t⟩]
              · rintro ⟨r₁, a₁⟩ ⟨r₂, a₂⟩ heq hne ⟨g_dih, hg_dih⟩
                dsimp only at heq
                subst heq
                have hv0 := congrFun (congrArg Prod.fst hg_dih) 0
                rcases g_dih with ⟨_ | _, rot⟩ <;> dsimp only [dihedralAct] at hv0
                · have hp_eq := emb.injective hv0
                  exact hne (eq_of_heq (Sigma.mk.inj (Sigma.mk.inj hp_eq).1).2)
                · have hp_eq := emb.injective hv0
                  exact hne (eq_of_heq (Sigma.mk.inj (Sigma.mk.inj hp_eq).1).2)
            · dsimp only [IsDisjointCycleTuple, tupleVertexSet]
              have hunion :
                  (Finset.univ.biUnion fun s : CycleSlot K j ↦
                    Finset.univ.image fun t : Fin (s.1.val + 1) ↦ emb ⟨s, t⟩) =
                  Finset.univ.image emb := by
                ext v; simp [Pos]
              rw [hunion, Finset.card_image_of_injective _ emb.injective, Finset.card_univ,
                hcard_pos]⟩
        left_inv := fun ⟨C, _⟩ ↦ Subtype.ext <| funext fun s ↦ rfl
        right_inv := fun ⟨emb, hch⟩ ↦ Prod.ext
          (DFunLike.ext _ _ fun ⟨s, t⟩ ↦ rfl)
          (funext fun ⟨s, t⟩ ↦ rfl) }
  rw [hbij, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, hcard_pos,
    Fintype.card_pi]
  simp_rw [hcard_half, Finset.prod_const, Finset.card_univ, hcard_pos]

theorem card_overlapping_cycleTuple_le {m K : ℕ} (j : Fin K → ℕ) (v : ℕ)
    (_hv : v ≤ totalCycleLen K j)
    [Fintype {C : CycleTuple (2 * m) K j //
      IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v}] :
    Fintype.card {C : CycleTuple (2 * m) K j //
      IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v} ≤
    (v + 1) ^ (totalCycleLen K j) * 81 ^ (totalCycleLen K j) * (2 * m) ^ v := by
  classical
  let V_tot := totalCycleLen K j
  let Pos := Σ s : CycleSlot K j, Fin (s.1.val + 1)
  have hcard_pos : Fintype.card Pos = V_tot := by
    dsimp only [Pos, V_tot, totalCycleLen]
    rw [Fintype.card_sigma]; simp
  let Dom := {C : CycleTuple (2 * m) K j //
    IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v}
  let Cod := (Pos → Fin (v + 1)) × (Fin v → Fin (2 * m)) × (Pos → Fin 9 × Fin 9)
  let enc (x : Dom) : Cod :=
    let C := x.1
    have hcard_v : #(tupleVertexSet C) = v := x.2.2.2
    let e_v : tupleVertexSet C ≃ Fin v :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_v])
    (fun p ↦
      if hp : (C p.1).1 p.2 ∈ tupleVertexSet C then
        ⟨(e_v ⟨(C p.1).1 p.2, hp⟩).val, Nat.lt_succ_of_lt (e_v ⟨(C p.1).1 p.2, hp⟩).2⟩
      else ⟨v, Nat.lt_succ_self v⟩,
     fun i ↦ (e_v.symm i).1,
     fun p ↦ ((C p.1).2.1 p.2, (C p.1).2.2 p.2))
  have henc_inj : Function.Injective enc := by
    intro x₁ x₂ heq
    let e₁ : tupleVertexSet x₁.1 ≃ Fin v :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, x₁.2.2.2])
    let e₂ : tupleVertexSet x₂.1 ≃ Fin v :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, x₂.2.2.2])
    have hv_map : ∀ i : Fin v, (e₁.symm i).1 = (e₂.symm i).1 := by
      intro i
      have h2 := congrFun (congrArg (fun z : Cod ↦ z.2.1) heq) i
      dsimp only [enc] at h2
      exact h2
    have hpos_v : ∀ p : Pos,
        (enc x₁).1 p = (enc x₂).1 p := congrFun (congrArg (fun z : Cod ↦ z.1) heq)
    have hpos_h : ∀ p : Pos,
        (enc x₁).2.2 p = (enc x₂).2.2 p := congrFun (congrArg (fun z : Cod ↦ z.2.2) heq)
    refine Subtype.ext <| funext fun s ↦ ?_
    refine Prod.ext (funext fun t ↦ ?_) (Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_))
    · have hm1 : (x₁.1 s).1 t ∈ tupleVertexSet x₁.1 :=
        Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hm2 : (x₂.1 s).1 t ∈ tupleVertexSet x₂.1 :=
        Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hp := hpos_v ⟨s, t⟩
      dsimp only [enc] at hp
      simp only [hm1, hm2, ↓reduceDIte] at hp
      have hidx : e₁ ⟨(x₁.1 s).1 t, hm1⟩ = e₂ ⟨(x₂.1 s).1 t, hm2⟩ := Fin.ext (Fin.mk.inj hp)
      have h1 := hv_map (e₁ ⟨(x₁.1 s).1 t, hm1⟩)
      rw [Equiv.symm_apply_apply] at h1
      rw [hidx, Equiv.symm_apply_apply] at h1
      exact h1
    · exact congrArg Prod.fst (hpos_h ⟨s, t⟩)
    · exact congrArg Prod.snd (hpos_h ⟨s, t⟩)
  calc Fintype.card Dom ≤ Fintype.card Cod := Fintype.card_le_of_injective enc henc_inj
    _ = (v + 1) ^ V_tot * ((2 * m) ^ v * 81 ^ V_tot) := by
        dsimp only [Cod]
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi]
        simp [hcard_pos]
    _ = (v + 1) ^ V_tot * 81 ^ V_tot * (2 * m) ^ v := by ring

end Papers.arxiv_2210_12103
