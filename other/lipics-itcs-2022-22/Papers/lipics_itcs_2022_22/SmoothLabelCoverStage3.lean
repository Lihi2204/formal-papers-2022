module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_22.SmoothLabelCoverDefs
public import Papers.lipics_itcs_2022_22.SmoothLabelCoverStage2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Label Cover Reduction: Stages 5–6 Construction and Degree Counting

This module defines the Stages 5–6 coordinate-omission smoothing and two-step square reduction
`smoothTwoStep` on top of the parallel-repeated bipartite game `baseBipartite` from
`SmoothLabelCoverStage2`, together with its polynomial-time computability certificate and
coordinate-wise degree counting lemmas.

## Main definitions

* `Papers.lipics_itcs_2022_22.SLCStage.smoothProj`: coordinate-omission projection `π^{(r)}`.
* `Papers.lipics_itcs_2022_22.SLCStage.splitInsert`: division-free base-`M` coordinate insertion.
* `Papers.lipics_itcs_2022_22.SLCStage.smoothTwoStep`: composed Stages 5–6 executable reduction.

## Main results

* `Papers.lipics_itcs_2022_22.SLCStage.isPolyTime_smoothTwoStep`: polynomial-time certificate.
* `Papers.lipics_itcs_2022_22.SLCStage.card_fiber_smoothProj_le`: `D`-to-1 fiber bound with
  `D = |Σ_0|` independent of `J`.
* `Papers.lipics_itcs_2022_22.SLCStage.countP_smoothCoordEdges_src_dst`: exact coordinate-wise
  out-degree and in-degree `dL * dR`.
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset Cslib.Logic.PL Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

namespace SLCStage

/-! ### Alphabets and coordinate-omission projections -/

/-- Base left alphabet `Σ_0 = Fin k → Alp × Alp` of `baseBipartite k φ`. -/
abbrev BaseLeft (k : ℕ) : Type := Fin k → Alp × Alp

/-- Base right alphabet `Γ_0 = Fin k → Alp` of `baseBipartite k φ`. -/
abbrev BaseRight (k : ℕ) : Type := Fin k → Alp

/-- Left alphabet cardinality `R(k, J') = |Σ_0|^(J' + 1)` of the smoothed game. -/
def smoothR (k J' : ℕ) : ℕ := Fintype.card (Fin (J' + 1) → BaseLeft k)

/-- Right alphabet cardinality `L(k, J') = |Σ_0|^J' * |Γ_0|` of the smoothed game. -/
def smoothL (k J' : ℕ) : ℕ := Fintype.card ((Fin J' → BaseLeft k) × BaseRight k)

/-- Fiber size upper bound `D(k) = |Σ_0|`, independent of the smoothness parameter `J = J' + 1`. -/
def smoothD (k : ℕ) : ℕ := Fintype.card (BaseLeft k)

/-- `smoothR k J'` is strictly positive. -/
theorem smoothR_pos (k J' : ℕ) : 0 < smoothR k J' := by
  have : Nonempty (Fin (J' + 1) → BaseLeft k) := ⟨fun _ _ => (a0, a0)⟩
  exact Fintype.card_pos

/-- `smoothL k J'` is strictly positive. -/
theorem smoothL_pos (k J' : ℕ) : 0 < smoothL k J' := by
  have : Nonempty ((Fin J' → BaseLeft k) × BaseRight k) :=
    ⟨(fun _ _ => (a0, a0), fun _ => a0)⟩
  exact Fintype.card_pos

/-- `smoothD k` is strictly positive. -/
theorem smoothD_pos (k : ℕ) : 0 < smoothD k := by
  have : Nonempty (BaseLeft k) := ⟨fun _ => (a0, a0)⟩
  exact Fintype.card_pos

/-- Canonical enumeration of the left alphabet `Fin (J' + 1) → BaseLeft k`. -/
noncomputable def equivR (k J' : ℕ) : (Fin (J' + 1) → BaseLeft k) ≃ Fin (smoothR k J') :=
  Fintype.equivFin _

/-- Canonical enumeration of the right alphabet `(Fin J' → BaseLeft k) × BaseRight k`. -/
noncomputable def equivL (k J' : ℕ) :
    ((Fin J' → BaseLeft k) × BaseRight k) ≃ Fin (smoothL k J') :=
  Fintype.equivFin _

/-- Coordinate-omission projection `π^{(r)} : Fin (smoothR k J') → Fin (smoothL k J')` that keeps
all `J'` coordinates outside `r` verbatim and applies `π` to coordinate `r`. -/
@[expose] noncomputable def smoothProj (k J' : ℕ) (r : Fin (J' + 1))
    (π : BaseLeft k → BaseRight k) : Fin (smoothR k J') → Fin (smoothL k J') :=
  fun i =>
    let a := (equivR k J').symm i
    equivL k J' (r.removeNth a, π (a r))

/-- Evaluation formula for `smoothProj k J' r π`. -/
theorem smoothProj_apply (k J' : ℕ) (r : Fin (J' + 1)) (π : BaseLeft k → BaseRight k)
    (i : Fin (smoothR k J')) :
    smoothProj k J' r π i =
      equivL k J' (r.removeNth ((equivR k J').symm i), π (((equivR k J').symm i) r)) :=
  rfl

/-- Every `smoothProj k J' r π` is `smoothD k`-to-1. -/
theorem card_fiber_smoothProj_le (k J' : ℕ) (r : Fin (J' + 1))
    (π : BaseLeft k → BaseRight k) (y : Fin (smoothL k J')) :
    #{i : Fin (smoothR k J') | smoothProj k J' r π i = y} ≤ smoothD k := by
  let S := Finset.univ.filter fun i : Fin (smoothR k J') => smoothProj k J' r π i = y
  change S.card ≤ Fintype.card (BaseLeft k)
  have hinj : Set.InjOn (fun i : Fin (smoothR k J') => ((equivR k J').symm i) r) (S : Set _) := by
    intro i₁ hi₁ i₂ hi₂ hval
    dsimp only at hval
    have h₁ : smoothProj k J' r π i₁ = y := (Finset.mem_filter.mp hi₁).2
    have h₂ : smoothProj k J' r π i₂ = y := (Finset.mem_filter.mp hi₂).2
    have hpair := (equivL k J').injective (h₁.trans h₂.symm)
    have hrem : r.removeNth ((equivR k J').symm i₁) = r.removeNth ((equivR k J').symm i₂) :=
      congrArg Prod.fst hpair
    have heq : (equivR k J').symm i₁ = (equivR k J').symm i₂ := by
      have hi1 := Fin.insertNth_self_removeNth r ((equivR k J').symm i₁)
      have hi2 := Fin.insertNth_self_removeNth r ((equivR k J').symm i₂)
      rw [← hi1, ← hi2, hval, hrem]
    exact (equivR k J').symm.injective heq
  have hle := Finset.card_le_card_of_injOn
    (fun i : Fin (smoothR k J') => ((equivR k J').symm i) r)
    (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

/-- If `i ≠ j` collide under `smoothProj k J' r π`, then `r` is the unique coordinate where
the underlying tuples differ (so at most one `r : Fin (J' + 1)` can cause a collision). -/
theorem eq_of_smoothProj_eq {k J' : ℕ} {i j : Fin (smoothR k J')} (hij : i ≠ j)
    {r₁ r₂ : Fin (J' + 1)} {π₁ π₂ : BaseLeft k → BaseRight k}
    (h₁ : smoothProj k J' r₁ π₁ i = smoothProj k J' r₁ π₁ j)
    (h₂ : smoothProj k J' r₂ π₂ i = smoothProj k J' r₂ π₂ j) :
    r₁ = r₂ := by
  by_contra hne
  have ha_ne : (equivR k J').symm i ≠ (equivR k J').symm j := fun h =>
    hij ((equivR k J').symm.injective h)
  have hrem₁ : r₁.removeNth ((equivR k J').symm i) = r₁.removeNth ((equivR k J').symm j) :=
    congrArg Prod.fst ((equivL k J').injective h₁)
  have hrem₂ : r₂.removeNth ((equivR k J').symm i) = r₂.removeNth ((equivR k J').symm j) :=
    congrArg Prod.fst ((equivL k J').injective h₂)
  apply ha_ne
  funext t
  by_cases ht : t = r₁
  · subst ht
    obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hne
    have := congrFun hrem₂ s
    simpa only [Fin.removeNth, hs] using this
  · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq ht
    have := congrFun hrem₁ s
    simpa only [Fin.removeNth, hs] using this

/-! ### Division-free coordinate insertion `splitInsert` -/

/-- Insert a base-`M` digit `val` at position `r` between `low` (digits `< r`) and `high`
(digits `> r`): `low + M ^ r * (val + M * high)`. Uses only addition, multiplication, and
constant-exponent powers. -/
@[expose] def splitInsert (M r low high val : ℕ) : ℕ :=
  low + M ^ r * (val + M * high)

/-- Inserting zero at coordinate `r` with zero upper digits returns `low`. -/
theorem splitInsert_zero_zero (M r low : ℕ) : splitInsert M r low 0 0 = low := by
  simp [splitInsert]

/-- Range bound for `splitInsert`. -/
theorem splitInsert_lt {M J' : ℕ} {r : Fin (J' + 1)} {low high val : ℕ}
    (hlow : low < M ^ r.val) (hhigh : high < M ^ (J' - r.val)) (hval : val < M) :
    splitInsert M r.val low high val < M ^ (J' + 1) := by
  unfold splitInsert
  have h1 : val + M * high < M ^ (1 + (J' - r.val)) := by
    rw [pow_add, pow_one]
    have : M * (high + 1) ≤ M * M ^ (J' - r.val) := Nat.mul_le_mul_left M hhigh
    nlinarith
  have hexp : r.val + (1 + (J' - r.val)) = J' + 1 := by omega
  have h2 : M ^ r.val * (val + M * high + 1) ≤ M ^ (J' + 1) := calc
    M ^ r.val * (val + M * high + 1)
      ≤ M ^ r.val * M ^ (1 + (J' - r.val)) := Nat.mul_le_mul_left (M ^ r.val) h1
    _ = M ^ (r.val + (1 + (J' - r.val))) := (pow_add M _ _).symm
    _ = M ^ (J' + 1) := by rw [hexp]
  nlinarith

/-- Recover `low` from `splitInsert M r low high val`. -/
theorem splitInsert_mod_pow {M r low high val : ℕ} (hlow : low < M ^ r) :
    splitInsert M r low high val % M ^ r = low := by
  unfold splitInsert
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]

/-- Recover `val + M * high` from `splitInsert M r low high val`. -/
theorem splitInsert_div_pow {M r low high val : ℕ} (hM : 0 < M) (hlow : low < M ^ r) :
    splitInsert M r low high val / M ^ r = val + M * high := by
  unfold splitInsert
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hM), Nat.div_eq_of_lt hlow, zero_add]

/-- Recover `val` from `splitInsert M r low high val`. -/
theorem splitInsert_digit_self {M r low high val : ℕ} (hM : 0 < M)
    (hlow : low < M ^ r) (hval : val < M) :
    (splitInsert M r low high val / M ^ r) % M = val := by
  rw [splitInsert_div_pow hM hlow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hval]

/-- Recover `high` from `splitInsert M r low high val`. -/
theorem splitInsert_high {M r low high val : ℕ} (hM : 0 < M)
    (hlow : low < M ^ r) (hval : val < M) :
    (splitInsert M r low high val / M ^ r) / M = high := by
  rw [splitInsert_div_pow hM hlow, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hval, zero_add]

/-- Injectivity of `splitInsert M r` on bounded `(low, high, val)` triples. -/
theorem splitInsert_inj {M r low₁ high₁ val₁ low₂ high₂ val₂ : ℕ} (hM : 0 < M)
    (hlow₁ : low₁ < M ^ r) (hlow₂ : low₂ < M ^ r)
    (hval₁ : val₁ < M) (hval₂ : val₂ < M)
    (heq : splitInsert M r low₁ high₁ val₁ = splitInsert M r low₂ high₂ val₂) :
    low₁ = low₂ ∧ high₁ = high₂ ∧ val₁ = val₂ := by
  have hl : low₁ = low₂ := by
    have := congrArg (· % M ^ r) heq
    rwa [splitInsert_mod_pow hlow₁, splitInsert_mod_pow hlow₂] at this
  have hv : val₁ = val₂ := by
    have := congrArg (fun x => (x / M ^ r) % M) heq
    rwa [splitInsert_digit_self hM hlow₁ hval₁, splitInsert_digit_self hM hlow₂ hval₂] at this
  have hh : high₁ = high₂ := by
    have := congrArg (fun x => (x / M ^ r) / M) heq
    rwa [splitInsert_high hM hlow₁ hval₁, splitInsert_high hM hlow₂ hval₂] at this
  exact ⟨hl, hh, hv⟩

/-- Decomposition of any `x < M ^ (J' + 1)` as `splitInsert M r.val low high val`. -/
theorem splitInsert_decomp {M J' : ℕ} (hM : 0 < M) (r : Fin (J' + 1)) {x : ℕ}
    (hx : x < M ^ (J' + 1)) :
    x % M ^ r.val < M ^ r.val ∧
    (x / M ^ r.val) / M < M ^ (J' - r.val) ∧
    (x / M ^ r.val) % M < M ∧
    splitInsert M r.val (x % M ^ r.val) ((x / M ^ r.val) / M) ((x / M ^ r.val) % M) = x := by
  have hpr : 0 < M ^ r.val := Nat.pow_pos hM
  have hlow : x % M ^ r.val < M ^ r.val := Nat.mod_lt _ hpr
  have hval : (x / M ^ r.val) % M < M := Nat.mod_lt _ hM
  have hdiv : x / M ^ r.val < M ^ (1 + (J' - r.val)) := by
    apply Nat.div_lt_of_lt_mul
    have hexp : r.val + (1 + (J' - r.val)) = J' + 1 := by omega
    rw [← pow_add, hexp]; exact hx
  have hhigh : (x / M ^ r.val) / M < M ^ (J' - r.val) := by
    apply Nat.div_lt_of_lt_mul
    rwa [← pow_succ', add_comm (J' - r.val) 1]
  refine ⟨hlow, hhigh, hval, ?_⟩
  unfold splitInsert
  rw [Nat.mod_add_div, Nat.mod_add_div]

/-- At any coordinate `i ≠ r`, the base-`M` digit `(splitInsert M r low high val / M ^ i) % M` is
independent of `val` (for `val < M`). -/
theorem splitInsert_digit_ne {M r i low high val₁ val₂ : ℕ} (hM : 0 < M)
    (hlow : low < M ^ r) (hval₁ : val₁ < M) (hval₂ : val₂ < M) (hne : i ≠ r) :
    (splitInsert M r low high val₁ / M ^ i) % M =
      (splitInsert M r low high val₂ / M ^ i) % M := by
  unfold splitInsert
  rcases Nat.lt_or_gt_of_ne hne with hilt | higt
  · have hstep : ∀ val : ℕ, (low + M ^ r * (val + M * high)) / M ^ i % M = (low / M ^ i) % M := by
      intro val
      have hexp : r = i + (1 + (r - i - 1)) := by omega
      have hfac : M ^ r = M ^ i * (M * M ^ (r - i - 1)) := by
        conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
      rw [hfac, mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos hM), mul_assoc,
        Nat.add_mul_mod_self_left]
    rw [hstep val₁, hstep val₂]
  · have hstep : ∀ val < M,
        (low + M ^ r * (val + M * high)) / M ^ i = high / M ^ (i - r - 1) := by
      intro val hval
      have hexp : r + 1 + (i - r - 1) = i := by omega
      have hrew : low + M ^ r * (val + M * high) =
          (low + M ^ r * val) + M ^ (r + 1) * high := by
        rw [pow_succ]; ring
      have hlt : low + M ^ r * val < M ^ (r + 1) := by
        rw [pow_succ]
        have : M ^ r * (val + 1) ≤ M ^ r * M := Nat.mul_le_mul_left (M ^ r) hval
        nlinarith
      calc (low + M ^ r * (val + M * high)) / M ^ i
          = ((low + M ^ r * val) + M ^ (r + 1) * high) / (M ^ (r + 1) * M ^ (i - r - 1)) := by
            rw [hrew, ← pow_add, hexp]
        _ = (((low + M ^ r * val) + M ^ (r + 1) * high) / M ^ (r + 1)) / M ^ (i - r - 1) :=
            (Nat.div_div_eq_div_mul _ _ _).symm
        _ = high / M ^ (i - r - 1) := by
            rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hM), Nat.div_eq_of_lt hlt, zero_add]
    rw [hstep val₁ hval₁, hstep val₂ hval₂]

/-! ### Stages 5–6 executable construction `smoothTwoStep` -/

/-- Edge list of the smoothed two-step graph for a single active coordinate `r : Fin (J' + 1)`. -/
@[expose] noncomputable def smoothCoordEdges (k J' : ℕ) (r : Fin (J' + 1)) (U : ℕ)
    (B : Graph (BaseLeft k → BaseRight k)) :
    List (Edge ((Fin (smoothR k J') → Fin (smoothL k J')) ×
      (Fin (smoothR k J') → Fin (smoothL k J')))) :=
  (List.range (U ^ r.val)).flatMap fun low =>
    (List.range (U ^ (J' - r.val))).flatMap fun high =>
      B.edges.flatMap fun e₁ =>
        (B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
          ⟨splitInsert U r.val low high e₁.src,
           splitInsert U r.val low high e₂.src,
           (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩

/-- Composed Stages 5–6 (`smoothTwoStep`): coordinate-omission smoothing followed by the two-step
square on `B`. -/
@[expose] noncomputable def smoothTwoStep (k J' : ℕ) (U : ℕ)
    (B : Graph (BaseLeft k → BaseRight k)) :
    SmoothLabelCover (smoothR k J') (smoothL k J') :=
  ⟨U ^ (J' + 1), (List.finRange (J' + 1)).flatMap fun r => smoothCoordEdges k J' r U B⟩

/-- Vertex count of `smoothTwoStep k J' U B`. -/
theorem smoothTwoStep_vertices (k J' U : ℕ) (B : Graph (BaseLeft k → BaseRight k)) :
    (smoothTwoStep k J' U B).vertices = U ^ (J' + 1) :=
  rfl

/-- Edge list of `smoothTwoStep k J' U B`. -/
theorem smoothTwoStep_edges (k J' U : ℕ) (B : Graph (BaseLeft k → BaseRight k)) :
    (smoothTwoStep k J' U B).edges =
      (List.finRange (J' + 1)).flatMap fun r => smoothCoordEdges k J' r U B :=
  rfl

/-- Membership characterization for `smoothCoordEdges k J' r U B`. -/
theorem mem_smoothCoordEdges_iff {k J' U : ℕ} {r : Fin (J' + 1)}
    {B : Graph (BaseLeft k → BaseRight k)} {e} :
    e ∈ smoothCoordEdges k J' r U B ↔
      ∃ low < U ^ r.val, ∃ high < U ^ (J' - r.val), ∃ e₁ ∈ B.edges, ∃ e₂ ∈ B.edges,
        e₂.dst = e₁.dst ∧
        e = ⟨splitInsert U r.val low high e₁.src, splitInsert U r.val low high e₂.src,
          (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ := by
  unfold smoothCoordEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨low, hlow, high, hhigh, e₁, he₁, e₂, ⟨he₂, hdst⟩, rfl⟩
    exact ⟨low, hlow, high, hhigh, e₁, he₁, e₂, he₂, hdst, rfl⟩
  · rintro ⟨low, hlow, high, hhigh, e₁, he₁, e₂, he₂, hdst, rfl⟩
    exact ⟨low, hlow, high, hhigh, e₁, he₁, e₂, ⟨he₂, hdst⟩, rfl⟩

/-- Counting predicate `p` over `smoothCoordEdges k J' r U B` unfolds the nested `flatMap`s. -/
theorem countP_smoothCoordEdges (k J' U : ℕ) (r : Fin (J' + 1))
    (B : Graph (BaseLeft k → BaseRight k))
    (p : Edge ((Fin (smoothR k J') → Fin (smoothL k J')) ×
      (Fin (smoothR k J') → Fin (smoothL k J'))) → Bool) :
    (smoothCoordEdges k J' r U B).countP p =
      ((List.range (U ^ r.val)).map fun low =>
        ((List.range (U ^ (J' - r.val))).map fun high =>
          (B.edges.flatMap fun e₁ =>
            (B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
              (⟨splitInsert U r.val low high e₁.src, splitInsert U r.val low high e₂.src,
                (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                Edge _)).countP p).sum).sum := by
  unfold smoothCoordEdges
  simp only [List.countP_flatMap, Function.comp_def]

private lemma isPolyTime_smoothCoordEdgesAux {C D : Type}
    {encC : C ↪ List Bool} {encD : D ↪ List Bool}
    (r_val rem : ℕ) (f : C → C → D)
    (hf : ComputableInPolyTime (fun q : C × C => f q.1 q.2) (encPair encC encC) encD) :
    ComputableInPolyTime
      (fun p : ℕ × Graph C =>
        (List.range (p.1 ^ r_val)).flatMap fun low =>
          (List.range (p.1 ^ rem)).flatMap fun high =>
            p.2.edges.flatMap fun e₁ =>
              (p.2.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
                (⟨splitInsert p.1 r_val low high e₁.src,
                  splitInsert p.1 r_val low high e₂.src,
                  f e₁.constraint e₂.constraint⟩ : Edge D))
      (encPair encUnary (Graph.encoding encC))
      (encList (Edge.encoding encD)) := by
  let encB : Graph C ↪ List Bool := Graph.encoding encC
  let encE0 : Edge C ↪ List Bool := Edge.encoding encC
  let encOut : Edge D ↪ List Bool := Edge.encoding encD
  let encS1 : (ℕ × Graph C) ↪ List Bool := encPair encUnary encB
  let encS2 : ((ℕ × Graph C) × ℕ) ↪ List Bool := encPair encS1 encUnary
  let encS3 : (((ℕ × Graph C) × ℕ) × ℕ) ↪ List Bool := encPair encS2 encUnary
  let encS4 : ((((ℕ × Graph C) × ℕ) × ℕ) × Edge C) ↪ List Bool := encPair encS3 encE0
  let encT : ((ℕ × ℕ) × ℕ) ↪ List Bool := encPair (encPair encUnary encUnary) encUnary
  have hsplit : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × ℕ) × ℕ => splitInsert t.1.1.1 r_val t.1.1.2 t.1.2 t.2)
      (encPair encT encUnary) encUnary := by
    unfold splitInsert
    have hU := (ComputableInPolyTime.fst encT encUnary).fst'.fst'
    have hlow := (ComputableInPolyTime.fst encT encUnary).fst'.snd'
    have hhigh := (ComputableInPolyTime.fst encT encUnary).snd'
    have hval := ComputableInPolyTime.snd encT encUnary
    exact ComputableInPolyTime.unary_add' hlow
      (ComputableInPolyTime.unary_mul.comp
        (((ComputableInPolyTime.unary_pow r_val).comp hU).prod
          (ComputableInPolyTime.unary_add' hval
            (ComputableInPolyTime.unary_mul.comp (hU.prod hhigh)))))
  have hmkEdge : ComputableInPolyTime
      (fun q : ((((ℕ × Graph C) × ℕ) × ℕ) × Edge C) × Edge C =>
        (⟨splitInsert q.1.1.1.1.1 r_val q.1.1.1.2 q.1.1.2 q.1.2.src,
          splitInsert q.1.1.1.1.1 r_val q.1.1.1.2 q.1.1.2 q.2.src,
          f q.1.2.constraint q.2.constraint⟩ : Edge D))
      (encPair encS4 encE0) encOut := by
    have hq1 := ComputableInPolyTime.fst encS4 encE0
    have hU := hq1.fst'.fst'.fst'.fst'
    have hlow := hq1.fst'.fst'.snd'
    have hhigh := hq1.fst'.snd'
    have he1 := hq1.snd'
    have he2 := ComputableInPolyTime.snd encS4 encE0
    exact Edge.isPolyTime_mk
      (hsplit.comp (((hU.prod hlow).prod hhigh).prod (Edge.isPolyTime_src he1)))
      (hsplit.comp (((hU.prod hlow).prod hhigh).prod (Edge.isPolyTime_src he2)))
      (hf.comp ((Edge.isPolyTime_constraint he1).prod (Edge.isPolyTime_constraint he2)))
  have hfilter : ComputableInPolyTime
      (fun q : (((ℕ × Graph C) × ℕ) × ℕ) × Edge C =>
        q.1.1.1.2.edges.filter fun e₂ => e₂.dst == q.2.dst)
      encS4 (encList encE0) := by
    refine ComputableInPolyTime.filterWithInput
      (Graph.isPolyTime_edges (ComputableInPolyTime.id' (encIn := encS4)).fst'.fst'.fst'.snd') ?_
    exact ComputableInPolyTime.unary_beq
      (Edge.isPolyTime_dst (ComputableInPolyTime.snd encS4 encE0))
      (Edge.isPolyTime_dst (ComputableInPolyTime.fst encS4 encE0).snd')
  have hL4 : ComputableInPolyTime
      (fun q : (((ℕ × Graph C) × ℕ) × ℕ) × Edge C =>
        (q.1.1.1.2.edges.filter fun e₂ => e₂.dst == q.2.dst).map fun e₂ =>
          (⟨splitInsert q.1.1.1.1 r_val q.1.1.2 q.1.2 q.2.src,
            splitInsert q.1.1.1.1 r_val q.1.1.2 q.1.2 e₂.src,
            f q.2.constraint e₂.constraint⟩ : Edge D))
      encS4 (encList encOut) :=
    ComputableInPolyTime.mapWithInput hfilter hmkEdge
  have hL3 : ComputableInPolyTime
      (fun q : ((ℕ × Graph C) × ℕ) × ℕ =>
        q.1.1.2.edges.flatMap fun e₁ =>
          (q.1.1.2.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
            (⟨splitInsert q.1.1.1 r_val q.1.2 q.2 e₁.src,
              splitInsert q.1.1.1 r_val q.1.2 q.2 e₂.src,
              f e₁.constraint e₂.constraint⟩ : Edge D))
      encS3 (encList encOut) :=
    ComputableInPolyTime.flatMapWithInput
      (Graph.isPolyTime_edges (ComputableInPolyTime.id' (encIn := encS3)).fst'.fst'.snd') hL4
  have hL2 : ComputableInPolyTime
      (fun q : (ℕ × Graph C) × ℕ =>
        (List.range (q.1.1 ^ rem)).flatMap fun high =>
          q.1.2.edges.flatMap fun e₁ =>
            (q.1.2.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
              (⟨splitInsert q.1.1 r_val q.2 high e₁.src,
                splitInsert q.1.1 r_val q.2 high e₂.src,
                f e₁.constraint e₂.constraint⟩ : Edge D))
      encS2 (encList encOut) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.unary_range'
        ((ComputableInPolyTime.unary_pow rem).comp
          (ComputableInPolyTime.id' (encIn := encS2)).fst'.fst'))
      hL3
  exact ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.unary_pow r_val).comp
        (ComputableInPolyTime.id' (encIn := encS1)).fst'))
    hL2

/-- Polynomial-time computability of `smoothCoordEdges k J' r` for fixed `k, J', r`. -/
theorem isPolyTime_smoothCoordEdges (k J' : ℕ) (r : Fin (J' + 1)) :
    ComputableInPolyTime
      (fun p : ℕ × Graph (BaseLeft k → BaseRight k) => smoothCoordEdges k J' r p.1 p.2)
      (encPair encUnary (Graph.encoding (encPi (encPi encAlp))))
      (encList (Edge.encoding (encPair (encPi (encFinEnum (Fin (smoothL k J'))))
        (encPi (encFinEnum (Fin (smoothL k J'))))))) :=
  isPolyTime_smoothCoordEdgesAux r.val (J' - r.val)
    (fun c₁ c₂ => (smoothProj k J' r c₁, smoothProj k J' r c₂))
    (.of_finite _)

/-- Polynomial-time computability of `smoothTwoStep k J'` for fixed `k, J'`. -/
@[fun_prop]
theorem isPolyTime_smoothTwoStep (k J' : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × Graph (BaseLeft k → BaseRight k) => smoothTwoStep k J' p.1 p.2)
      (encPair encUnary (Graph.encoding (encPi (encPi encAlp))))
      (SmoothLabelCover.enc (smoothR k J') (smoothL k J')) := by
  unfold smoothTwoStep
  refine Graph.isPolyTime_mk
    ((ComputableInPolyTime.unary_pow (J' + 1)).comp (ComputableInPolyTime.fst _ _)) ?_
  exact ComputableInPolyTime.flatMapConst (List.finRange (J' + 1)) fun r _ =>
    isPolyTime_smoothCoordEdges k J' r

/-! ### Edge and degree counting helpers -/

/-- Sum of a constant function mapped over a list equals `l.length * c`. -/
theorem list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp [Nat.add_mul, Nat.add_comm]

private lemma list_countP_eq_of_unique_range {n x : ℕ} (hx : x < n) (c : ℕ) :
    ((List.range n).map fun y => if y = x then c else 0).sum = c := by
  have hgen : ∀ (l : List ℕ), l.Nodup → x ∈ l →
      (l.map fun y => if y = x then c else 0).sum = c := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a as ih =>
      intro hnd hmem
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hax : a = x
      · subst hax
        have hzero : (as.map fun y => if y = a then c else 0).sum = 0 := by
          have : as.map (fun y => if y = a then c else 0) = as.map (fun _ => 0) :=
            List.map_congr_left fun y hy => by
              have hne : y ≠ a := fun h => hnd.1 (h ▸ hy)
              simp [hne]
          rw [this, list_sum_map_const, mul_zero]
        simp [hzero]
      · simp only [hax, ↓reduceIte, zero_add]
        have hmem' : x ∈ as := (List.mem_cons.mp hmem).resolve_left (Ne.symm hax)
        exact ih hnd.2 hmem'
  exact hgen (List.range n) List.nodup_range (List.mem_range.mpr hx)

/-- Total edge count of a bi-regular bipartite graph equals `U * dL` and `W * dR`. -/
theorem edges_length_biregular {k U W dL dR : ℕ} {B : Graph (BaseLeft k → BaseRight k)}
    (hB : ∀ e ∈ B.edges, e.src < U ∧ e.dst < W)
    (hL : ∀ u : Fin U, B.edges.countP (fun e => decide (e.src = u.val)) = dL)
    (hR : ∀ w : Fin W, B.edges.countP (fun e => decide (e.dst = w.val)) = dR) :
    B.edges.length = U * dL ∧ B.edges.length = W * dR := by
  have hsumL : ∑ u : Fin U, B.edges.countP (fun e => decide (e.src = u.val)) = B.edges.length := by
    have h1 : ∀ u : Fin U, B.edges.countP (fun e => decide (e.src = u.val)) =
        #{i : Fin B.edges.length | (B.edges.get i).src = u.val} := fun u => by
      simpa using SmoothLabelCover.countP_eq_card_fin B.edges (fun e => decide (e.src = u.val))
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm]
    have hpt (i : Fin B.edges.length) :
        ∑ u : Fin U, (if (B.edges.get i).src = u.val then (1 : ℕ) else 0) = 1 := by
      have hi : (B.edges.get i).src < U := (hB (B.edges.get i) (List.get_mem B.edges i)).1
      rw [Finset.sum_eq_single ⟨(B.edges.get i).src, hi⟩]
      · simp
      · intro u _ hne; split_ifs with h
        · exact absurd (Fin.ext h.symm) hne
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpt]; simp
  have hsumR : ∑ w : Fin W, B.edges.countP (fun e => decide (e.dst = w.val)) = B.edges.length := by
    have h1 : ∀ w : Fin W, B.edges.countP (fun e => decide (e.dst = w.val)) =
        #{i : Fin B.edges.length | (B.edges.get i).dst = w.val} := fun w => by
      simpa using SmoothLabelCover.countP_eq_card_fin B.edges (fun e => decide (e.dst = w.val))
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm]
    have hpt (i : Fin B.edges.length) :
        ∑ w : Fin W, (if (B.edges.get i).dst = w.val then (1 : ℕ) else 0) = 1 := by
      have hi : (B.edges.get i).dst < W := (hB (B.edges.get i) (List.get_mem B.edges i)).2
      rw [Finset.sum_eq_single ⟨(B.edges.get i).dst, hi⟩]
      · simp
      · intro w _ hne; split_ifs with h
        · exact absurd (Fin.ext h.symm) hne
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpt]; simp
  have h1 : ∑ u : Fin U, B.edges.countP (fun e => decide (e.src = u.val)) = U * dL := by
    simp [hL]
  have h2 : ∑ w : Fin W, B.edges.countP (fun e => decide (e.dst = w.val)) = W * dR := by
    simp [hR]
  exact ⟨hsumL.symm.trans h1, hsumR.symm.trans h2⟩

/-- Length of `smoothCoordEdges k J' r U B` for bi-regular `B`. -/
theorem length_smoothCoordEdges {k J' U W dR : ℕ} (r : Fin (J' + 1))
    {B : Graph (BaseLeft k → BaseRight k)}
    (hB : ∀ e ∈ B.edges, e.src < U ∧ e.dst < W)
    (hR : ∀ w : Fin W, B.edges.countP (fun e => decide (e.dst = w.val)) = dR) :
    (smoothCoordEdges k J' r U B).length = U ^ J' * (B.edges.length * dR) := by
  unfold smoothCoordEdges
  simp only [List.length_flatMap, List.length_map]
  have hfil (e₁ : Edge (BaseLeft k → BaseRight k)) (he₁ : e₁ ∈ B.edges) :
      (B.edges.filter fun e₂ => e₂.dst == e₁.dst).length = dR := by
    rw [← List.countP_eq_length_filter]
    have hw := (hB e₁ he₁).2
    have hpred : (fun e₂ : Edge (BaseLeft k → BaseRight k) => e₂.dst == e₁.dst) =
        fun e₂ => decide (e₂.dst = e₁.dst) := funext fun e₂ => by
      by_cases h : e₂.dst = e₁.dst <;> simp [h]
    rw [hpred]
    exact hR ⟨e₁.dst, hw⟩
  have hBsum : (B.edges.map fun e₁ =>
      (B.edges.filter fun e₂ => e₂.dst == e₁.dst).length).sum = B.edges.length * dR := by
    rw [List.map_congr_left hfil, list_sum_map_const]
  simp_rw [hBsum, list_sum_map_const, List.length_range]
  have hexp : r.val + (J' - r.val) = J' := by omega
  calc U ^ r.val * (U ^ (J' - r.val) * (B.edges.length * dR))
      = (U ^ r.val * U ^ (J' - r.val)) * (B.edges.length * dR) := by ring
    _ = U ^ (r.val + (J' - r.val)) * (B.edges.length * dR) := by rw [pow_add]
    _ = U ^ J' * (B.edges.length * dR) := by rw [hexp]

/-- Total edge count of `smoothTwoStep k J' U B`. -/
theorem length_edges_smoothTwoStep {k J' U W dR : ℕ}
    {B : Graph (BaseLeft k → BaseRight k)}
    (hB : ∀ e ∈ B.edges, e.src < U ∧ e.dst < W)
    (hR : ∀ w : Fin W, B.edges.countP (fun e => decide (e.dst = w.val)) = dR) :
    (smoothTwoStep k J' U B).edges.length = (J' + 1) * (U ^ J' * (B.edges.length * dR)) := by
  unfold smoothTwoStep
  rw [List.length_flatMap]
  simp_rw [length_smoothCoordEdges _ hB hR]
  rw [list_sum_map_const, List.length_finRange]

/-- Out-degree and in-degree contributed by a single coordinate `r` at any vertex `v`. -/
theorem countP_smoothCoordEdges_src_dst {k J' U W dL dR : ℕ} (hU : 0 < U)
    (r : Fin (J' + 1)) {B : Graph (BaseLeft k → BaseRight k)}
    (hB : ∀ e ∈ B.edges, e.src < U ∧ e.dst < W)
    (hL : ∀ u : Fin U, B.edges.countP (fun e => decide (e.src = u.val)) = dL)
    (hR : ∀ w : Fin W, B.edges.countP (fun e => decide (e.dst = w.val)) = dR)
    (v : Fin (U ^ (J' + 1))) :
    (smoothCoordEdges k J' r U B).countP (fun e => decide (e.src = v.val)) = dL * dR ∧
    (smoothCoordEdges k J' r U B).countP (fun e => decide (e.dst = v.val)) = dL * dR := by
  obtain ⟨hlow_lt, hhigh_lt, hval_lt, hdecomp⟩ := splitInsert_decomp hU r v.2
  set low0 := v.val % U ^ r.val
  set val0 := (v.val / U ^ r.val) % U
  set high0 := (v.val / U ^ r.val) / U
  have hiff (low high val : ℕ) (hlow : low < U ^ r.val) (hval : val < U) :
      splitInsert U r.val low high val = v.val ↔ low = low0 ∧ high = high0 ∧ val = val0 := by
    constructor
    · intro h
      exact splitInsert_inj hU hlow hlow_lt hval hval_lt (h.trans hdecomp.symm)
    · rintro ⟨rfl, rfl, rfl⟩; exact hdecomp
  have hfil (e₁ : Edge (BaseLeft k → BaseRight k)) (he₁ : e₁ ∈ B.edges) :
      (B.edges.filter fun e₂ => e₂.dst == e₁.dst).length = dR := by
    rw [← List.countP_eq_length_filter]
    have hpred : (fun e₂ : Edge (BaseLeft k → BaseRight k) => e₂.dst == e₁.dst) =
        fun e₂ => decide (e₂.dst = e₁.dst) := funext fun e₂ => by
      by_cases h : e₂.dst = e₁.dst <;> simp [h]
    rw [hpred]
    exact hR ⟨e₁.dst, (hB e₁ he₁).2⟩
  constructor
  · unfold smoothCoordEdges
    rw [List.countP_flatMap]
    simp only [Function.comp_def]
    have h1 : (List.range (U ^ r.val)).map (fun low =>
        ((List.range (U ^ (J' - r.val))).flatMap fun high =>
          B.edges.flatMap fun e₁ =>
            (B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
              (⟨splitInsert U r.val low high e₁.src, splitInsert U r.val low high e₂.src,
                (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                Edge _)).countP (fun e => decide (e.src = v.val))) =
        (List.range (U ^ r.val)).map fun low => if low = low0 then dL * dR else 0 := by
      refine List.map_congr_left fun low hlow => ?_
      have hlow' : low < U ^ r.val := List.mem_range.mp hlow
      rw [List.countP_flatMap]
      simp only [Function.comp_def]
      have h2 : (List.range (U ^ (J' - r.val))).map (fun high =>
          (B.edges.flatMap fun e₁ =>
            (B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
              (⟨splitInsert U r.val low high e₁.src, splitInsert U r.val low high e₂.src,
                (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                Edge _)).countP (fun e => decide (e.src = v.val))) =
          (List.range (U ^ (J' - r.val))).map fun high =>
            if high = high0 then (if low = low0 then dL * dR else 0) else 0 := by
        refine List.map_congr_left fun high _ => ?_
        rw [List.countP_flatMap]
        simp only [Function.comp_def]
        have h3 : B.edges.map (fun e₁ =>
            ((B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
              (⟨splitInsert U r.val low high e₁.src, splitInsert U r.val low high e₂.src,
                (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                Edge _)).countP (fun e => decide (e.src = v.val))) =
            B.edges.map fun e₁ =>
              if low = low0 ∧ high = high0 ∧ e₁.src = val0 then dR else 0 := by
          refine List.map_congr_left fun e₁ he₁ => ?_
          rw [List.countP_map]
          by_cases hc : low = low0 ∧ high = high0 ∧ e₁.src = val0
          · have htr : splitInsert U r.val low high e₁.src = v.val :=
              (hiff low high e₁.src hlow' (hB e₁ he₁).1).mpr hc
            simp only [Function.comp_def, htr, decide_true, List.countP_true]
            simp [hc, hfil e₁ he₁]
          · have hfl : splitInsert U r.val low high e₁.src ≠ v.val :=
              mt (hiff low high e₁.src hlow' (hB e₁ he₁).1).mp hc
            simp [Function.comp_def, hfl, hc]
        rw [h3]
        by_cases hhi : high = high0
        · by_cases hlo : low = low0
          · simp only [hlo, hhi, true_and, ↓reduceIte]
            have hcnt : ∀ (l : List (Edge (BaseLeft k → BaseRight k))),
                (l.map fun e₁ => if e₁.src = val0 then dR else 0).sum =
                  l.countP (fun e₁ => decide (e₁.src = val0)) * dR := by
              intro l; induction l with
              | nil => simp
              | cons a as ih =>
                by_cases ha : a.src = val0 <;> simp [ha, ih, Nat.add_mul, Nat.add_comm]
            rw [hcnt, hL ⟨val0, hval_lt⟩]
          · simp [hlo, hhi]
        · simp [hhi]
      rw [h2, list_countP_eq_of_unique_range hhigh_lt]
    rw [h1, list_countP_eq_of_unique_range hlow_lt]
  · unfold smoothCoordEdges
    rw [List.countP_flatMap]
    simp only [Function.comp_def]
    have h1 : (List.range (U ^ r.val)).map (fun low =>
        ((List.range (U ^ (J' - r.val))).flatMap fun high =>
          B.edges.flatMap fun e₁ =>
            (B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
              (⟨splitInsert U r.val low high e₁.src, splitInsert U r.val low high e₂.src,
                (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                Edge _)).countP (fun e => decide (e.dst = v.val))) =
        (List.range (U ^ r.val)).map fun low => if low = low0 then dL * dR else 0 := by
      refine List.map_congr_left fun low hlow => ?_
      have hlow' : low < U ^ r.val := List.mem_range.mp hlow
      rw [List.countP_flatMap]
      simp only [Function.comp_def]
      have h2 : (List.range (U ^ (J' - r.val))).map (fun high =>
          (B.edges.flatMap fun e₁ =>
            (B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
              (⟨splitInsert U r.val low high e₁.src, splitInsert U r.val low high e₂.src,
                (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                Edge _)).countP (fun e => decide (e.dst = v.val))) =
          (List.range (U ^ (J' - r.val))).map fun high =>
            if high = high0 then (if low = low0 then dL * dR else 0) else 0 := by
        refine List.map_congr_left fun high _ => ?_
        rw [List.countP_flatMap]
        simp only [Function.comp_def]
        by_cases hhi : high = high0
        · by_cases hlo : low = low0
          · subst hhi; subst hlo
            simp only [↓reduceIte]
            have hswap : (B.edges.map fun e₁ =>
                ((B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
                  (⟨splitInsert U r.val low0 high0 e₁.src, splitInsert U r.val low0 high0 e₂.src,
                    (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                    Edge _)).countP (fun e => decide (e.dst = v.val))).sum =
                (B.edges.map fun e₂ =>
                  if e₂.src = val0 then
                    (B.edges.filter fun e₁ => e₁.dst == e₂.dst).length
                  else 0).sum := by
              have hpt : ∀ e₁ ∈ B.edges,
                  ((B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
                    (⟨splitInsert U r.val low0 high0 e₁.src, splitInsert U r.val low0 high0 e₂.src,
                      (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                      Edge _)).countP (fun e => decide (e.dst = v.val)) =
                  (B.edges.map fun e₂ =>
                    if e₂.dst = e₁.dst ∧ e₂.src = val0 then 1 else 0).sum := by
                intro e₁ _
                rw [List.countP_map]
                have hgen : ∀ (l : List (Edge (BaseLeft k → BaseRight k))),
                    (∀ e ∈ l, e.src < U) →
                    (l.filter fun e₂ => e₂.dst == e₁.dst).countP
                      (fun e₂ => decide (splitInsert U r.val low0 high0 e₂.src = v.val)) =
                    (l.map fun e₂ => if e₂.dst = e₁.dst ∧ e₂.src = val0 then 1 else 0).sum := by
                  intro l
                  induction l with
                  | nil => intro _; simp
                  | cons a as ih =>
                    intro hlt
                    have ha_lt := hlt a (List.mem_cons_self ..)
                    have has_lt : ∀ e ∈ as, e.src < U := fun e he =>
                      hlt e (List.mem_cons_of_mem _ he)
                    have hdec : splitInsert U r.val low0 high0 a.src = v.val ↔ a.src = val0 := by
                      rw [hiff low0 high0 a.src hlow_lt ha_lt]; simp
                    simp only [List.filter_cons, List.map_cons, List.sum_cons]
                    by_cases hd : a.dst = e₁.dst
                    · simp only [beq_iff_eq.mpr hd, ↓reduceIte, List.countP_cons, ih has_lt]
                      by_cases hs : a.src = val0
                      · rw [decide_eq_true (hdec.mpr hs)]
                        simp [hd, hs, Nat.add_comm]
                      · rw [decide_eq_false (mt hdec.mp hs)]
                        simp [hd, hs]
                    · simp [beq_eq_false_iff_ne.mpr hd, hd, ih has_lt]
                exact hgen B.edges fun e he => (hB e he).1
              rw [List.map_congr_left hpt]
              have hcomm : ∀ (l₁ l₂ : List (Edge (BaseLeft k → BaseRight k)))
                  (f : Edge (BaseLeft k → BaseRight k) → Edge (BaseLeft k → BaseRight k) → ℕ),
                  (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
                  (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
                intro l₁ l₂ f
                induction l₁ with
                | nil =>
                  simp only [List.map_nil, List.sum_nil]
                  induction l₂ with
                  | nil => simp
                  | cons b bs ihb => rw [List.map_cons, List.sum_cons, zero_add, ← ihb]
                | cons a as iha =>
                  simp only [List.map_cons, List.sum_cons, iha]
                  have hadd : ∀ (l : List (Edge (BaseLeft k → BaseRight k)))
                      (g₁ g₂ : Edge (BaseLeft k → BaseRight k) → ℕ),
                      (l.map fun x => g₁ x + g₂ x).sum = (l.map g₁).sum + (l.map g₂).sum := by
                    intro l g₁ g₂; induction l with
                    | nil => simp
                    | cons x xs ihx => simp only [List.map_cons, List.sum_cons, ihx]; omega
                  rw [← hadd]
              rw [hcomm]
              congr 1
              refine List.map_congr_left fun e₂ _ => ?_
              by_cases hs : e₂.src = val0
              · simp only [hs, and_true, ↓reduceIte, ← List.countP_eq_length_filter]
                have hcnt : ∀ (l : List (Edge (BaseLeft k → BaseRight k))),
                    (l.map fun e₁ => if e₂.dst = e₁.dst then 1 else 0).sum =
                      l.countP (fun e₁ => e₁.dst == e₂.dst) := by
                  intro l; induction l with
                  | nil => simp
                  | cons a as ih =>
                    by_cases ha : a.dst = e₂.dst
                    · simp [ha, ih, Nat.add_comm]
                    · simp [ha, Ne.symm ha, ih]
                exact hcnt B.edges
              · simp [hs]
            rw [hswap]
            have hpt2 : ∀ e₂ ∈ B.edges,
                (if e₂.src = val0 then (B.edges.filter fun e₁ => e₁.dst == e₂.dst).length else 0) =
                if e₂.src = val0 then dR else 0 := fun e₂ he₂ => by
              by_cases hs : e₂.src = val0
              · simp [hs, hfil e₂ he₂]
              · simp [hs]
            rw [List.map_congr_left hpt2]
            have hcnt : ∀ (l : List (Edge (BaseLeft k → BaseRight k))),
                (l.map fun e₂ => if e₂.src = val0 then dR else 0).sum =
                  l.countP (fun e₂ => decide (e₂.src = val0)) * dR := by
              intro l; induction l with
              | nil => simp
              | cons a as ih =>
                by_cases ha : a.src = val0 <;> simp [ha, ih, Nat.add_mul, Nat.add_comm]
            rw [hcnt, hL ⟨val0, hval_lt⟩]
          · simp only [hlo, ↓reduceIte, ite_self]
            have hz : ∀ e₁ ∈ B.edges,
                ((B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
                  (⟨splitInsert U r.val low high e₁.src, splitInsert U r.val low high e₂.src,
                    (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                    Edge _)).countP (fun e => decide (e.dst = v.val)) = 0 := by
              intro e₁ _
              rw [List.countP_eq_zero]
              intro e he
              obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he
              have he₂' : e₂ ∈ B.edges := (List.mem_filter.mp he₂).1
              intro hdec
              have hEq := (hiff low high e₂.src hlow' (hB e₂ he₂').1).mp (of_decide_eq_true hdec)
              exact hlo hEq.1
            rw [List.map_congr_left hz, list_sum_map_const, mul_zero]
        · simp only [hhi, ↓reduceIte]
          have hz : ∀ e₁ ∈ B.edges,
              ((B.edges.filter fun e₂ => e₂.dst == e₁.dst).map fun e₂ =>
                (⟨splitInsert U r.val low high e₁.src, splitInsert U r.val low high e₂.src,
                  (smoothProj k J' r e₁.constraint, smoothProj k J' r e₂.constraint)⟩ :
                  Edge _)).countP (fun e => decide (e.dst = v.val)) = 0 := by
            intro e₁ _
            rw [List.countP_eq_zero]
            intro e he
            obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he
            have he₂' : e₂ ∈ B.edges := (List.mem_filter.mp he₂).1
            intro hdec
            have hEq := (hiff low high e₂.src hlow' (hB e₂ he₂').1).mp (of_decide_eq_true hdec)
            exact hhi hEq.2.1
          rw [List.map_congr_left hz, list_sum_map_const, mul_zero]
      rw [h2, list_countP_eq_of_unique_range hhigh_lt]
    rw [h1, list_countP_eq_of_unique_range hlow_lt]

end SLCStage

end Papers.lipics_itcs_2022_22
