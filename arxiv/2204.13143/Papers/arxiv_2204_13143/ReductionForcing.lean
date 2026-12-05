module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13143.ReductionCompletenessBase
import Papers.arxiv_2204_13143.ReductionCompletenessBand2
import Papers.arxiv_2204_13143.ReductionCompletenessBand3a
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guard Slot Forcing and Pinning (`arXiv:2204.13143`)

Establishes the guard-forcing infrastructure for the soundness direction of Theorem 5:

1. Exact guard-slot decomposition (`forced_guard_decomposition`): any half-guard cover `G` of
   size at most `redBudget n ψ.length` has exact cardinality `redBudget n ψ.length` and places
   a unique guard in each of the `1 + n + m + 2 * m * n` pairwise-disjoint forced `x`-intervals.
2. Round-skipping elimination (`no_skip_round`): no guard at `x ≤ P_{r-1} + 100 * n` can half-see
   any point at `x ≥ P_r`.
3. Starting-zone and anchor pinning (`forced_start_bounds`, `forced_anc_bounds`), including the
   mutual exclusion that a starting guard `gStart(v)` cannot see both `pD(0, n - 1 - v)` and
   `pF(0, n - 1 - v)`.

## Main definitions

* `Papers.arxiv_2204_13143.RedSlot`: index type for the `redBudget n m` forced guard slots.
* `Papers.arxiv_2204_13143.slotLo`, `Papers.arxiv_2204_13143.slotHi`: endpoints of the forced
  `x`-interval of each slot.
* `Papers.arxiv_2204_13143.ForcedCover`: canonical slot-indexed decomposition of a budget-sized
  half-guard cover.

## Main results

* `Papers.arxiv_2204_13143.forced_guard_decomposition`: pigeonhole decomposition into unique
  slot guards.
* `Papers.arxiv_2204_13143.no_skip_round`: no guard before `P_{r-1} + 100 * n` sees past `P_r`.
* `Papers.arxiv_2204_13143.forced_start_bounds`: tight box bounds and `pD`/`pF` mutual
  exclusion for starting guards.
* `Papers.arxiv_2204_13143.forced_anc_bounds`: vertical pinning of anchor guards.

## References

* Hannah Miller Hillberg, Erik Krohn, Alex Pahlow, *On the Complexity of Half-Guarding Monotone
  Polygons*, arXiv:2204.13143, Section 3.
-/

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL

public section

/-! ### Exact Local-Coordinate Gadget Vertex Helpers -/

/-- Exact `pD(r, k)` slope `sD = (syF - yT) / (bx - sxF)`. -/
@[expose] noncomputable def gadSD (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : ℝ :=
  (((gadgetSrcQ n ψ r k).2.2 : ℝ) - gadYT n ψ r k) /
    (gadBx n r k - ((gadgetSrcQ n ψ r k).2.1 : ℝ))

/-- Exact `pF(r, k)` slope `sF = (syT - yF) / (xF - sxT)`. -/
@[expose] noncomputable def gadSF (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : ℝ :=
  (((gadgetSrcQ n ψ r k).1.2 : ℝ) - gadYF n k) /
    (gadBx n r k + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ))

/-- Exact `pE(r, k)` slope `sE = (yv1 - yv11) / (600 * n - 2)`. -/
@[expose] noncomputable def gadSE (n k : ℕ) : ℝ :=
  (gadYv1 n k - gadYv11 n k) / (600 * (n : ℝ) - 2)

/-- Exact `pI(r, k)` slope `sI = yv1 - yT`. -/
@[expose] noncomputable def gadSI (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : ℝ :=
  gadYv1 n k - gadYT n ψ r k

/-- Exact `pH(r, k)` slope `sH = 500 * n + δ_H`. -/
@[expose] noncomputable def gadSH (n : ℕ) : ℝ :=
  500 * (n : ℝ) + (redDeltaH n : ℝ)

/-- Exact `pG(r, k)` slope `sG = (yv7 - yT) / (900 * n)`. -/
@[expose] noncomputable def gadSG (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : ℝ :=
  (gadYv7 n k - gadYT n ψ r k) / (900 * (n : ℝ))

/-- Exact `pD(r, k)` pocket bottom point. -/
@[expose] noncomputable def redPtD (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (gadBx n r k + (redEta n : ℝ))
    (yLoc r (gadYT n ψ r k - gadSD n ψ r k * (redEta n : ℝ)))

/-- Exact `pE(r, k)` pocket bottom point. -/
@[expose] noncomputable def redPtE (n r k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (gadBx n r k + 600 * (n : ℝ) - 1 + (redEta n : ℝ))
    (yLoc r (gadYv11 n k - gadSE n k * (redEta n : ℝ)))

/-- Exact `pF(r, k)` pocket bottom point. -/
@[expose] noncomputable def redPtF (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (gadBx n r k + 600 * (n : ℝ) + (redEta n : ℝ))
    (yLoc r (gadYF n k - gadSF n ψ r k * (redEta n : ℝ)))

/-- Exact `pI(r, k)` pocket top point. -/
@[expose] noncomputable def redPtI (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (gadBx n r k + 1 + (redEta n : ℝ))
    (yLoc r (gadYv1 n k + gadSI n ψ r k * (redEta n : ℝ)))

/-- Exact `pH(r, k)` pocket top point. -/
@[expose] noncomputable def redPtH (n r k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (gadBx n r k + 607 * (n : ℝ) + (redEta n : ℝ))
    (yLoc r (gadYv4 n k + gadSH n * (redEta n : ℝ)))

/-- Exact `pG(r, k)` pocket top point. -/
@[expose] noncomputable def redPtG (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (gadBx n r k + 900 * (n : ℝ) + (redEta n : ℝ))
    (yLoc r (gadYv7 n k + gadSG n ψ r k * (redEta n : ℝ)))

theorem gadSD_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    gadSD n ψ r k = (((gadgetSrcQ n ψ r k).2.2 : ℝ) - gadYT n ψ r k) /
      (gadBx n r k - ((gadgetSrcQ n ψ r k).2.1 : ℝ)) := rfl
theorem gadSF_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    gadSF n ψ r k = (((gadgetSrcQ n ψ r k).1.2 : ℝ) - gadYF n k) /
      (gadBx n r k + 600 * (n : ℝ) - ((gadgetSrcQ n ψ r k).1.1 : ℝ)) := rfl
theorem gadSE_eq (n k : ℕ) :
    gadSE n k = (gadYv1 n k - gadYv11 n k) / (600 * (n : ℝ) - 2) := rfl
theorem gadSI_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    gadSI n ψ r k = gadYv1 n k - gadYT n ψ r k := rfl
theorem gadSH_eq (n : ℕ) : gadSH n = 500 * (n : ℝ) + (redDeltaH n : ℝ) := rfl
theorem gadSG_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    gadSG n ψ r k = (gadYv7 n k - gadYT n ψ r k) / (900 * (n : ℝ)) := rfl
theorem redPtD_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    redPtD n ψ r k = mkPlane (gadBx n r k + (redEta n : ℝ))
      (yLoc r (gadYT n ψ r k - gadSD n ψ r k * (redEta n : ℝ))) := rfl
theorem redPtF_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    redPtF n ψ r k = mkPlane (gadBx n r k + 600 * (n : ℝ) + (redEta n : ℝ))
      (yLoc r (gadYF n k - gadSF n ψ r k * (redEta n : ℝ))) := rfl
theorem redPtG_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    redPtG n ψ r k = mkPlane (gadBx n r k + 900 * (n : ℝ) + (redEta n : ℝ))
      (yLoc r (gadYv7 n k + gadSG n ψ r k * (redEta n : ℝ))) := rfl

theorem gadgetMain_vertices_mem_roundMain {n r k : ℕ} {ψ : CNF ℕ} (hk : k < n) :
    (gadBx n r k, yLoc r (gadYT n ψ r k)) ∈ (roundMainQ n ψ r).map qToR ∧
    (gadBx n r k + (redEta n : ℝ),
      yLoc r (gadYT n ψ r k - gadSD n ψ r k * (redEta n : ℝ))) ∈ (roundMainQ n ψ r).map qToR ∧
    (gadBx n r k + 600 * (n : ℝ) - 1, yLoc r (gadYv11 n k)) ∈ (roundMainQ n ψ r).map qToR ∧
    (gadBx n r k + 600 * (n : ℝ) - 1 + (redEta n : ℝ),
      yLoc r (gadYv11 n k - gadSE n k * (redEta n : ℝ))) ∈ (roundMainQ n ψ r).map qToR ∧
    (gadBx n r k + 600 * (n : ℝ), yLoc r (gadYF n k)) ∈ (roundMainQ n ψ r).map qToR ∧
    (gadBx n r k + 600 * (n : ℝ) + (redEta n : ℝ),
      yLoc r (gadYF n k - gadSF n ψ r k * (redEta n : ℝ))) ∈ (roundMainQ n ψ r).map qToR ∧
    (gadBx n r k + 605 * (n : ℝ), yLoc r (gadYv14 n ψ r k)) ∈
      (roundMainQ n ψ r).map qToR := by
  have hmem : ∀ p ∈ (gadgetMainQ n ψ r k).map qToR, p ∈ (roundMainQ n ψ r).map qToR := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    exact mem_roundMain_of_gadgetMain hk hq
  have hmap := gadgetMain_map_eq n ψ r k; dsimp only at hmap
  dsimp only [gadSD, gadSF, gadSE]
  exact ⟨hmem _ (by rw [hmap]; simp), hmem _ (by rw [hmap]; simp),
    hmem _ (by rw [hmap]; simp), hmem _ (by rw [hmap]; simp),
    hmem _ (by rw [hmap]; simp), hmem _ (by rw [hmap]; simp),
    hmem _ (by rw [hmap]; simp)⟩

theorem gadgetOpp_vertices_mem_roundOpp {n r k : ℕ} {ψ : CNF ℕ} (hk : k < n) :
    (gadBx n r k + 1, yLoc r (gadYv1 n k)) ∈ (roundOppQ n ψ r).map qToR ∧
    (gadBx n r k + 1 + (redEta n : ℝ),
      yLoc r (gadYv1 n k + gadSI n ψ r k * (redEta n : ℝ))) ∈ (roundOppQ n ψ r).map qToR ∧
    (gadBx n r k + 200 * (n : ℝ), yLoc r (gadYv3 n k)) ∈ (roundOppQ n ψ r).map qToR ∧
    (gadBx n r k + 607 * (n : ℝ), yLoc r (gadYv4 n k)) ∈ (roundOppQ n ψ r).map qToR ∧
    (gadBx n r k + 607 * (n : ℝ) + (redEta n : ℝ),
      yLoc r (gadYv4 n k + gadSH n * (redEta n : ℝ))) ∈ (roundOppQ n ψ r).map qToR ∧
    (gadBx n r k + 900 * (n : ℝ), yLoc r (gadYv7 n k)) ∈ (roundOppQ n ψ r).map qToR ∧
    (gadBx n r k + 900 * (n : ℝ) + (redEta n : ℝ),
      yLoc r (gadYv7 n k + gadSG n ψ r k * (redEta n : ℝ))) ∈
      (roundOppQ n ψ r).map qToR := by
  have hmem : ∀ p ∈ (gadgetOppQ n ψ r k).map qToR, p ∈ (roundOppQ n ψ r).map qToR := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
    exact mem_roundOpp_of_gadgetOpp hk hq
  have hmap := gadgetOpp_map_eq n ψ r k; dsimp only at hmap
  dsimp only [gadSI, gadSH, gadSG]
  exact ⟨hmem _ (by rw [hmap]; simp), hmem _ (by rw [hmap]; simp),
    hmem _ (by rw [hmap]; simp), hmem _ (by rw [hmap]; simp),
    hmem _ (by rw [hmap]; simp), hmem _ (by rw [hmap]; simp),
    hmem _ (by rw [hmap]; simp)⟩

/-! ### Guard Slots, Pairwise Disjointness, and Pigeonhole Decomposition -/

/-- Index type for the `1 + n + m + 2 * m * n = redBudget n m` forced guard slots. -/
inductive RedSlot (n m : ℕ) : Type
  | left : RedSlot n m
  | start : Fin n → RedSlot n m
  | anc : Fin m → RedSlot n m
  | g1 : Fin m → Fin n → RedSlot n m
  | g2 : Fin m → Fin n → RedSlot n m
  deriving DecidableEq

/-- Left-to-right rank of a forced guard slot in `0, ..., redBudget n m - 1`. -/
@[expose] def slotRank {n m : ℕ} : RedSlot n m → ℕ
  | .left => 0
  | .start v => 1 + v.1
  | .anc r => 1 + n + (2 * n + 1) * r.1
  | .g1 r k => 1 + n + (2 * n + 1) * r.1 + 1 + 2 * k.1
  | .g2 r k => 1 + n + (2 * n + 1) * r.1 + 2 + 2 * k.1

theorem slotRank_eq {n m : ℕ} (s : RedSlot n m) :
    slotRank s = match s with
      | .left => 0
      | .start v => 1 + v.1
      | .anc r => 1 + n + (2 * n + 1) * r.1
      | .g1 r k => 1 + n + (2 * n + 1) * r.1 + 1 + 2 * k.1
      | .g2 r k => 1 + n + (2 * n + 1) * r.1 + 2 + 2 * k.1 := by cases s <;> rfl

private theorem mul_add_le_mul_of_lt {a b c : ℕ} (h : b < c) : a * b + a ≤ a * c := by
  have : a * (b + 1) ≤ a * c := Nat.mul_le_mul_left a h
  rwa [mul_add, mul_one] at this

theorem slotRank_injective {n m : ℕ} : Function.Injective (@slotRank n m) := by
  intro a b h
  cases a <;> cases b <;> simp only [slotRank] at h
  · rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · congr 1; exact Fin.ext (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rename_i r₁ r₂
    congr 1; exact Fin.ext (Nat.mul_left_cancel (by omega : 0 < 2 * n + 1) (by omega))
  · exfalso
    rename_i r₁ r₂ k₂
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
    · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hlt; omega
    · rw [heq] at h; omega
    · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt; have := k₂.2; omega
  · exfalso
    rename_i r₁ r₂ k₂
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
    · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hlt; omega
    · rw [heq] at h; omega
    · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt; have := k₂.2; omega
  · omega
  · omega
  · exfalso
    rename_i r₁ k₁ r₂
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
    · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hlt; have := k₁.2; omega
    · rw [heq] at h; omega
    · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt; omega
  · rename_i r₁ k₁ r₂ k₂
    have hr : r₁.1 = r₂.1 := by
      rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
      · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hlt; have := k₁.2; omega
      · exact heq
      · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt; have := k₂.2; omega
    rw [hr] at h
    exact congrArg₂ RedSlot.g1 (Fin.ext hr) (Fin.ext (by omega))
  · exfalso
    rename_i r₁ k₁ r₂ k₂
    have hr : r₁.1 = r₂.1 := by
      rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
      · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hlt; have := k₁.2; omega
      · exact heq
      · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt; have := k₂.2; omega
    rw [hr] at h; omega
  · omega
  · omega
  · exfalso
    rename_i r₁ k₁ r₂
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
    · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hlt; have := k₁.2; omega
    · rw [heq] at h; omega
    · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt; omega
  · exfalso
    rename_i r₁ k₁ r₂ k₂
    have hr : r₁.1 = r₂.1 := by
      rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
      · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hlt; have := k₁.2; omega
      · exact heq
      · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt; have := k₂.2; omega
    rw [hr] at h; omega
  · rename_i r₁ k₁ r₂ k₂
    have hr : r₁.1 = r₂.1 := by
      rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
      · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hlt; have := k₁.2; omega
      · exact heq
      · have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt; have := k₂.2; omega
    rw [hr] at h
    exact congrArg₂ RedSlot.g2 (Fin.ext hr) (Fin.ext (by omega))

/-- Finset of all `redBudget n m` forced guard slots. -/
def allRedSlots (n m : ℕ) : Finset (RedSlot n m) :=
  {RedSlot.left} ∪
    (Finset.univ.image RedSlot.start) ∪
    (Finset.univ.image RedSlot.anc) ∪
    ((Finset.univ ×ˢ Finset.univ).image fun p : Fin m × Fin n ↦ RedSlot.g1 p.1 p.2) ∪
    ((Finset.univ ×ˢ Finset.univ).image fun p : Fin m × Fin n ↦ RedSlot.g2 p.1 p.2)

theorem mem_allRedSlots {n m : ℕ} (s : RedSlot n m) : s ∈ allRedSlots n m := by
  cases s <;> simp [allRedSlots]

theorem allRedSlots_card (n m : ℕ) : (allRedSlots n m).card = redBudget n m := by
  have h1 : Disjoint ({RedSlot.left} : Finset (RedSlot n m))
      (Finset.univ.image RedSlot.start) := by simp
  have h2 : Disjoint ({RedSlot.left} ∪ Finset.univ.image RedSlot.start : Finset (RedSlot n m))
      (Finset.univ.image RedSlot.anc) := by simp [Finset.disjoint_left]
  have h3 : Disjoint (({RedSlot.left} ∪ Finset.univ.image RedSlot.start ∪
      Finset.univ.image RedSlot.anc) : Finset (RedSlot n m))
      ((Finset.univ ×ˢ Finset.univ).image fun p : Fin m × Fin n ↦ RedSlot.g1 p.1 p.2) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_image.mp hb with ⟨p, _, rfl⟩
    simp at ha
  have h4 : Disjoint (({RedSlot.left} ∪ Finset.univ.image RedSlot.start ∪
      Finset.univ.image RedSlot.anc ∪
      ((Finset.univ ×ˢ Finset.univ).image fun p : Fin m × Fin n ↦ RedSlot.g1 p.1 p.2)) :
      Finset (RedSlot n m))
      ((Finset.univ ×ˢ Finset.univ).image fun p : Fin m × Fin n ↦ RedSlot.g2 p.1 p.2) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_image.mp hb with ⟨p, _, rfl⟩
    simp at ha
  unfold allRedSlots
  rw [Finset.card_union_of_disjoint h4, Finset.card_union_of_disjoint h3,
    Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1]
  have hcS : (Finset.univ.image (RedSlot.start (n := n) (m := m))).card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ RedSlot.start.inj h)]; simp
  have hcA : (Finset.univ.image (RedSlot.anc (n := n) (m := m))).card = m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ RedSlot.anc.inj h)]; simp
  have hcG1 : ((Finset.univ ×ˢ Finset.univ).image
      fun p : Fin m × Fin n ↦ RedSlot.g1 p.1 p.2).card = m * n := by
    rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      cases h; rfl)]
    simp
  have hcG2 : ((Finset.univ ×ˢ Finset.univ).image
      fun p : Fin m × Fin n ↦ RedSlot.g2 p.1 p.2).card = m * n := by
    rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      cases h; rfl)]
    simp
  rw [Finset.card_singleton, hcS, hcA, hcG1, hcG2, redBudget_eq]; ring

/-- Lower `x`-endpoint of the forced interval of slot `s`. -/
@[expose] noncomputable def slotLo {n m : ℕ} : RedSlot n m → ℝ
  | .left => -(redX0 n : ℝ) - 1000
  | .start v => -(redXOf n v.1 : ℝ) - 1
  | .anc r => (redPOf n r.1 : ℝ) - 1
  | .g1 r k => gadBx n r.1 k.1 - 1
  | .g2 r k => gadBx n r.1 k.1 + 600 * (n : ℝ) - 2

/-- Upper `x`-endpoint of the forced interval of slot `s`. -/
@[expose] noncomputable def slotHi {n m : ℕ} : RedSlot n m → ℝ
  | .left => -(redX0 n : ℝ) - 1000
  | .start v => -(redXOf n v.1 : ℝ) + (redEta n : ℝ)
  | .anc r => (redPOf n r.1 : ℝ) + (redEta n : ℝ)
  | .g1 r k => gadBx n r.1 k.1 + 1 + (redEta n : ℝ)
  | .g2 r k => gadBx n r.1 k.1 + 607 * (n : ℝ) + (redEta n : ℝ)

theorem slotLo_eq {n m : ℕ} (s : RedSlot n m) :
    slotLo s = match s with
      | .left => -(redX0 n : ℝ) - 1000
      | .start v => -(redXOf n v.1 : ℝ) - 1
      | .anc r => (redPOf n r.1 : ℝ) - 1
      | .g1 r k => gadBx n r.1 k.1 - 1
      | .g2 r k => gadBx n r.1 k.1 + 600 * (n : ℝ) - 2 := by cases s <;> rfl

theorem slotHi_eq {n m : ℕ} (s : RedSlot n m) :
    slotHi s = match s with
      | .left => -(redX0 n : ℝ) - 1000
      | .start v => -(redXOf n v.1 : ℝ) + (redEta n : ℝ)
      | .anc r => (redPOf n r.1 : ℝ) + (redEta n : ℝ)
      | .g1 r k => gadBx n r.1 k.1 + 1 + (redEta n : ℝ)
      | .g2 r k => gadBx n r.1 k.1 + 607 * (n : ℝ) + (redEta n : ℝ) := by cases s <;> rfl

/-- Target point in the polygon forcing a guard in slot `s`. -/
@[expose] noncomputable def slotTarget {n : ℕ} (ψ : CNF ℕ) :
    RedSlot n ψ.length → EuclideanSpace ℝ (Fin 2)
  | .left => mkPlane (-(redX0 n : ℝ) - 1000) (-(redH n : ℝ))
  | .start v => mkPlane (-(redXOf n v.1 : ℝ) + (redEta n : ℝ))
      (startHF n v.1 + 50 * (redH n : ℝ) * (redEta n : ℝ))
  | .anc r => mkPlane ((redPOf n r.1 : ℝ) + (redEta n : ℝ))
      (yLoc r.1 (yAncR n - 50 * (redH n : ℝ) * (redEta n : ℝ)))
  | .g1 r k => redPtI n ψ r.1 k.1
  | .g2 r k => redPtH n r.1 k.1

theorem slotTarget_mem_region {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (s : RedSlot n ψ.length) : slotTarget ψ s ∈ (redChains n ψ hn hm).region := by
  cases s with
  | left =>
    dsimp only [slotTarget]
    refine mem_region_of_mem_floor (redChains n ψ hn hm)
      (p := (-(redX0 n : ℝ) - 1000, -(redH n : ℝ))) ?_
    rw [redChains_floor]
    have h0 : redLeftPtQ n ∈ redFloorQ n ψ := by simp [redFloorQ_eq]
    convert List.mem_map_of_mem h0 using 1
    simp [redLeftPtQ_eq, qToR_eq]
  | start v =>
    exact mem_region_of_mem_ceil _ (startCeil_mem_ceil hn hm v.2).2.1
  | anc r =>
    dsimp only [slotTarget]
    refine mem_region_of_mem_roundMain hn hm r.2
      (p := ((redPOf n r.1 : ℝ) + (redEta n : ℝ),
        yLoc r.1 (yAncR n - 50 * (redH n : ℝ) * (redEta n : ℝ)))) ?_
    have h0 : redPtQ r.1 (redPOf n r.1 + redEta n)
        (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ) - 50 * redH n * redEta n) ∈
        roundMainQ n ψ r.1 := by simp [roundMainQ_eq, anchorMainQ_eq]
    convert List.mem_map_of_mem h0 using 1
    simp only [qToR_redPtQ, yAncR_val, Rat.cast_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast]
    exact Prod.ext rfl (congrArg (yLoc r.1) (by ring))
  | g1 r k =>
    exact mem_region_of_mem_roundOpp hn hm r.2 (gadgetOpp_vertices_mem_roundOpp k.2).2.1
  | g2 r k =>
    exact mem_region_of_mem_roundOpp hn hm r.2 (gadgetOpp_vertices_mem_roundOpp k.2).2.2.2.2.1

theorem slotHi_lt_slotLo_of_rank_lt {n m : ℕ} (hn : 1 ≤ n) {s₁ s₂ : RedSlot n m}
    (hlt : slotRank s₁ < slotRank s₂) : slotHi s₁ < slotLo s₂ := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hX0 := redX0_cast n
  have hSP := redSPin_cast hn
  have hη1 := redEta_le hn
  have hP_ge : ∀ r : ℕ, (0 : ℝ) ≤ (redPOf n r : ℝ) := fun r ↦ by
    rw [redPOf_cast, hSP]; positivity
  have hP_step : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ →
      (redPOf n r₁ : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r₂ : ℝ) := by
    intro r₁ r₂ h
    rw [redPOf_cast, redPOf_cast]
    have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast h
    nlinarith only [this, hSP, h1]
  have hbx_hi : ∀ {r k : ℕ}, k < n →
      gadBx n r k + 607 * (n : ℝ) + (redEta n : ℝ) < (redPOf n r : ℝ) + (redSPin n : ℝ) - 1 := by
    intro r k hk
    have hbx := gadBx_eq (n := n) (r := r) hk
    have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
    nlinarith only [hbx, hSP, hk_le, hη1, h1]
  cases s₁ with
  | left =>
    cases s₂ with
    | left => simp [slotRank] at hlt
    | start v =>
      have hXv := redXOf_bounds v.2
      dsimp only [slotHi, slotLo]; nlinarith only [hXv.2, hX0]
    | anc r =>
      have hPr := hP_ge r.1
      dsimp only [slotHi, slotLo]; nlinarith only [hPr, hX0, h1]
    | g1 r k =>
      have hPr := hP_ge r.1; have hbx := gadBx_eq (n := n) (r := r.1) k.2
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      dsimp only [slotHi, slotLo]; nlinarith only [hPr, hbx, hk0, hX0, h1]
    | g2 r k =>
      have hPr := hP_ge r.1; have hbx := gadBx_eq (n := n) (r := r.1) k.2
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      dsimp only [slotHi, slotLo]; nlinarith only [hPr, hbx, hk0, hX0, h1]
  | start v₁ =>
    have hXv1 := redXOf_bounds v₁.2
    cases s₂ with
    | left => simp [slotRank] at hlt
    | start v₂ =>
      simp only [slotRank] at hlt
      have hlt' : (v₁.1 : ℝ) + 1 ≤ (v₂.1 : ℝ) := by exact_mod_cast (by omega : v₁.1 + 1 ≤ v₂.1)
      dsimp only [slotHi, slotLo]; rw [redXOf_cast, redXOf_cast]
      nlinarith only [hlt', hη1, h1]
    | anc r =>
      have hPr := hP_ge r.1
      dsimp only [slotHi, slotLo]; nlinarith only [hXv1.1, hPr, hη1, h1]
    | g1 r k =>
      have hPr := hP_ge r.1; have hbx := gadBx_eq (n := n) (r := r.1) k.2
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      dsimp only [slotHi, slotLo]; nlinarith only [hXv1.1, hPr, hbx, hk0, hη1, h1]
    | g2 r k =>
      have hPr := hP_ge r.1; have hbx := gadBx_eq (n := n) (r := r.1) k.2
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      dsimp only [slotHi, slotLo]; nlinarith only [hXv1.1, hPr, hbx, hk0, hη1, h1]
  | anc r₁ =>
    cases s₂ with
    | left => simp [slotRank] at hlt
    | start v₂ => simp [slotRank] at hlt; omega
    | anc r₂ =>
      simp only [slotRank] at hlt
      have hlt' : r₁.1 < r₂.1 := by
        by_contra hge; push Not at hge
        have : (2 * n + 1) * r₂.1 ≤ (2 * n + 1) * r₁.1 := Nat.mul_le_mul_left _ hge
        omega
      have hs := hP_step hlt'
      dsimp only [slotHi, slotLo]; nlinarith only [hs, hSP, hη1, h1]
    | g1 r₂ k₂ =>
      simp only [slotRank] at hlt
      have hle' : r₁.1 ≤ r₂.1 := by
        by_contra hgt; push Not at hgt
        have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt
        have := k₂.2; omega
      have hPr : (redPOf n r₁.1 : ℝ) ≤ (redPOf n r₂.1 : ℝ) := by
        rcases eq_or_lt_of_le hle' with h | h
        · rw [h]
        · have := hP_step h; nlinarith only [this, hSP, h1]
      have hbx := gadBx_eq (n := n) (r := r₂.1) k₂.2
      have hk0 : (0 : ℝ) ≤ (k₂.1 : ℝ) := Nat.cast_nonneg _
      dsimp only [slotHi, slotLo]; nlinarith only [hPr, hbx, hk0, hη1, h1]
    | g2 r₂ k₂ =>
      simp only [slotRank] at hlt
      have hle' : r₁.1 ≤ r₂.1 := by
        by_contra hgt; push Not at hgt
        have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt
        have := k₂.2; omega
      have hPr : (redPOf n r₁.1 : ℝ) ≤ (redPOf n r₂.1 : ℝ) := by
        rcases eq_or_lt_of_le hle' with h | h
        · rw [h]
        · have := hP_step h; nlinarith only [this, hSP, h1]
      have hbx := gadBx_eq (n := n) (r := r₂.1) k₂.2
      have hk0 : (0 : ℝ) ≤ (k₂.1 : ℝ) := Nat.cast_nonneg _
      dsimp only [slotHi, slotLo]; nlinarith only [hPr, hbx, hk0, hη1, h1]
  | g1 r₁ k₁ =>
    have hbx1 := gadBx_eq (n := n) (r := r₁.1) k₁.2
    have hhi1 := hbx_hi (r := r₁.1) k₁.2
    cases s₂ with
    | left => simp [slotRank] at hlt
    | start v₂ => simp [slotRank] at hlt; omega
    | anc r₂ =>
      simp only [slotRank] at hlt
      have hlt' : r₁.1 < r₂.1 := by
        by_contra hge; push Not at hge
        have : (2 * n + 1) * r₂.1 ≤ (2 * n + 1) * r₁.1 := Nat.mul_le_mul_left _ hge
        omega
      have hs := hP_step hlt'
      dsimp only [slotHi, slotLo]; linarith only [hhi1, hs, h1]
    | g1 r₂ k₂ =>
      simp only [slotRank] at hlt
      have hbx2 := gadBx_eq (n := n) (r := r₂.1) k₂.2
      have hle' : r₁.1 ≤ r₂.1 := by
        by_contra hgt; push Not at hgt
        have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt
        have := k₂.2; omega
      rcases eq_or_lt_of_le hle' with hr | hr
      · rw [hr] at hlt
        have hklt : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast (by omega : k₁.1 + 1 ≤ k₂.1)
        dsimp only [slotHi, slotLo]; rw [hr] at hbx1 ⊢; nlinarith only [hbx1, hbx2, hklt, hη1, h1]
      · have hs := hP_step hr
        have hk0 : (0 : ℝ) ≤ (k₂.1 : ℝ) := Nat.cast_nonneg _
        dsimp only [slotHi, slotLo]; nlinarith only [hhi1, hs, hbx2, hk0, h1]
    | g2 r₂ k₂ =>
      simp only [slotRank] at hlt
      have hbx2 := gadBx_eq (n := n) (r := r₂.1) k₂.2
      have hle' : r₁.1 ≤ r₂.1 := by
        by_contra hgt; push Not at hgt
        have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt
        have := k₂.2; omega
      rcases eq_or_lt_of_le hle' with hr | hr
      · rw [hr] at hlt
        have hkle : (k₁.1 : ℝ) ≤ (k₂.1 : ℝ) := by exact_mod_cast (by omega : k₁.1 ≤ k₂.1)
        dsimp only [slotHi, slotLo]; rw [hr] at hbx1 ⊢; nlinarith only [hbx1, hbx2, hkle, hη1, h1]
      · have hs := hP_step hr
        have hk0 : (0 : ℝ) ≤ (k₂.1 : ℝ) := Nat.cast_nonneg _
        dsimp only [slotHi, slotLo]; nlinarith only [hhi1, hs, hbx2, hk0, h1]
  | g2 r₁ k₁ =>
    have hbx1 := gadBx_eq (n := n) (r := r₁.1) k₁.2
    have hhi1 := hbx_hi (r := r₁.1) k₁.2
    cases s₂ with
    | left => simp [slotRank] at hlt
    | start v₂ => simp [slotRank] at hlt; omega
    | anc r₂ =>
      simp only [slotRank] at hlt
      have hlt' : r₁.1 < r₂.1 := by
        by_contra hge; push Not at hge
        have : (2 * n + 1) * r₂.1 ≤ (2 * n + 1) * r₁.1 := Nat.mul_le_mul_left _ hge
        omega
      have hs := hP_step hlt'
      dsimp only [slotHi, slotLo]; linarith only [hhi1, hs]
    | g1 r₂ k₂ =>
      simp only [slotRank] at hlt
      have hbx2 := gadBx_eq (n := n) (r := r₂.1) k₂.2
      have hle' : r₁.1 ≤ r₂.1 := by
        by_contra hgt; push Not at hgt
        have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt
        have := k₂.2; omega
      rcases eq_or_lt_of_le hle' with hr | hr
      · rw [hr] at hlt
        have hklt : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast (by omega : k₁.1 + 1 ≤ k₂.1)
        dsimp only [slotHi, slotLo]; rw [hr] at hbx1 ⊢; nlinarith only [hbx1, hbx2, hklt, hη1, h1]
      · have hs := hP_step hr
        have hk0 : (0 : ℝ) ≤ (k₂.1 : ℝ) := Nat.cast_nonneg _
        dsimp only [slotHi, slotLo]; nlinarith only [hhi1, hs, hbx2, hk0, h1]
    | g2 r₂ k₂ =>
      simp only [slotRank] at hlt
      have hbx2 := gadBx_eq (n := n) (r := r₂.1) k₂.2
      have hle' : r₁.1 ≤ r₂.1 := by
        by_contra hgt; push Not at hgt
        have := mul_add_le_mul_of_lt (a := 2 * n + 1) hgt
        have := k₂.2; omega
      rcases eq_or_lt_of_le hle' with hr | hr
      · rw [hr] at hlt
        have hklt : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast (by omega : k₁.1 + 1 ≤ k₂.1)
        dsimp only [slotHi, slotLo]; rw [hr] at hbx1 ⊢; nlinarith only [hbx1, hbx2, hklt, hη1, h1]
      · have hs := hP_step hr
        have hk0 : (0 : ℝ) ≤ (k₂.1 : ℝ) := Nat.cast_nonneg _
        dsimp only [slotHi, slotLo]; nlinarith only [hhi1, hs, hbx2, hk0, h1]

theorem slotInterval_disjoint {n m : ℕ} (hn : 1 ≤ n) {s₁ s₂ : RedSlot n m} (hne : s₁ ≠ s₂)
    {x : ℝ} (h1 : slotLo s₁ ≤ x ∧ x ≤ slotHi s₁) (h2 : slotLo s₂ ≤ x ∧ x ≤ slotHi s₂) :
    False := by
  have hrne : slotRank s₁ ≠ slotRank s₂ := fun h ↦ hne (slotRank_injective h)
  rcases lt_or_gt_of_ne hrne with hlt | hgt
  · linarith only [slotHi_lt_slotLo_of_rank_lt hn hlt, h1.2, h2.1]
  · linarith only [slotHi_lt_slotLo_of_rank_lt hn hgt, h2.2, h1.1]

/-- Any guard seeing `slotTarget ψ s` must lie in `[slotLo s, slotHi s]`. -/
theorem halfSees_slotTarget_bounds {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (s : RedSlot n ψ.length) {g : EuclideanSpace ℝ (Fin 2)}
    (hsees : HalfSees (redChains n ψ hn hm).toSimplePolygon g (slotTarget ψ s)) :
    slotLo s ≤ g 0 ∧ g 0 ≤ slotHi s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hreg := (redChains n ψ hn hm).polygonRegion_toSimplePolygon
  have hg_reg : g ∈ (redChains n ψ hn hm).region := hreg ▸ ((halfSees_iff _ _ _).mp hsees).1
  have hgy := mem_redChains_y_bounds hn hm hg_reg
  have hgy_loc : ∀ r, -(redH n : ℝ) - 701 * (n : ℝ) ≤ yLoc r (g 1) ∧
      yLoc r (g 1) ≤ (redH n : ℝ) + 701 * (n : ℝ) := fun r ↦ by
    simp only [yLoc_eq]; split_ifs <;> constructor <;> linarith only [hgy.1, hgy.2]
  cases s with
  | left =>
    have hxL := ((redChains n ψ hn hm).mem_region_iff.mp hg_reg).1
    rw [redChains_xL] at hxL
    have hle := ((halfSees_iff _ _ _).mp hsees).2.2.1
    simp only [slotTarget, mkPlane_zero] at hle
    exact ⟨hxL, hle⟩
  | start v =>
    have hcm := (startCeil_mem_ceil (ψ := ψ) hn hm v.2).1
    have hpk := halfSees_ceil_pocket_imp (redChains n ψ hn hm) hη0 hcm hsees
    refine ⟨?_, hpk.1⟩
    dsimp only [slotLo]
    by_contra hlt; push Not at hlt
    have hlt0 : g 0 < -(redXOf n v.1 : ℝ) := by linarith only [hlt]
    have hle := hpk.2 hlt0
    have hHF := startHF_bounds hn v.2; dsimp only at hHF
    simp only [startHF_eq] at hle
    nlinarith only [hle, hgy.1, hHF.2, hH, hlt, h1]
  | anc r =>
    have hv : ((redPOf n r.1 : ℝ), yLoc r.1 (yAncR n)) ∈ (roundMainQ n ψ r.1).map qToR := by
      have h0 : redPtQ r.1 (redPOf n r.1) (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ)) ∈
          roundMainQ n ψ r.1 := by simp [roundMainQ_eq, anchorMainQ_eq]
      convert List.mem_map_of_mem h0 using 1
      simp only [qToR_redPtQ, yAncR_val, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_natCast]
      exact Prod.ext rfl (congrArg (yLoc r.1) (by ring))
    have hpk := halfSees_main_pocket_imp hn hm r.2 hη0 hv hsees
    refine ⟨?_, hpk.1⟩
    dsimp only [slotLo]
    by_contra hlt; push Not at hlt
    have hle := hpk.2 (by linarith only [hlt])
    have hyA := yAncR_eq hn
    nlinarith only [hle, (hgy_loc r.1).2, hyA, hH, hlt, h1]
  | g1 r k =>
    have hu := (gadgetOpp_vertices_mem_roundOpp (n := n) (ψ := ψ) (r := r.1) k.2).1
    have hpk := halfSees_opp_pocket_imp hn hm r.2 hη0 hu hsees
    refine ⟨?_, hpk.1⟩
    dsimp only [slotLo]
    by_contra hlt; push Not at hlt
    have hle := hpk.2 (by linarith only [hlt])
    have hby := gadBy0_bounds hn k.2
    have hdt := gadDT_bounds (ψ := ψ) (r := r.1) hn k.2
    have hsi_ge : 5999 * (n : ℝ) ^ 2 ≤ gadSI n ψ r.1 k.1 := by
      simp only [gadSI, gadYv1_eq, gadYT_eq]; nlinarith only [hdt.2, h1]
    have hmul := mul_le_mul_of_nonneg_right hsi_ge
      (by linarith only [hlt] : 0 ≤ gadBx n r.1 k.1 + 1 - g 0)
    have hmul2 : 2 * (5999 * (n : ℝ) ^ 2) ≤
        (5999 * (n : ℝ) ^ 2) * (gadBx n r.1 k.1 + 1 - g 0) := by
      nlinarith only [hlt, h1]
    simp only [gadYv1_eq] at hle
    nlinarith only [hle, hmul, hmul2, (hgy_loc r.1).1, hby.2, hH, h1]
  | g2 r k =>
    have hu := (gadgetOpp_vertices_mem_roundOpp (n := n) (ψ := ψ) (r := r.1) k.2).2.2.2.1
    have hpk := halfSees_opp_pocket_imp hn hm r.2 hη0 hu hsees
    refine ⟨?_, hpk.1⟩
    dsimp only [slotLo]
    by_contra hlt; push Not at hlt
    have hle := hpk.2 (by linarith only [hlt])
    have hby := gadBy0_bounds hn k.2
    have hv4 := gadYv4_bounds (k := k.1) hn
    have hδ0 := redDeltaH_pos hn
    dsimp only [gadSH] at hle
    nlinarith only [hle, (hgy_loc r.1).1, hby.2, hv4.2, hδ0, hH, hlt, h1]

/-- Canonical slot-indexed decomposition of a budget-sized half-guard cover. -/
structure ForcedCover {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (G : Finset (EuclideanSpace ℝ (Fin 2))) where
  /-- The guard point in `G` assigned to slot `s`. -/
  guardOf : RedSlot n ψ.length → EuclideanSpace ℝ (Fin 2)
  mem_G : ∀ s, guardOf s ∈ G
  surj : ∀ g ∈ G, ∃ s, guardOf s = g
  inj : Function.Injective guardOf
  x_bounds : ∀ s, slotLo s ≤ (guardOf s) 0 ∧ (guardOf s) 0 ≤ slotHi s
  sees_target : ∀ s, HalfSees (redChains n ψ hn hm).toSimplePolygon (guardOf s) (slotTarget ψ s)

theorem ForcedCover.guardOf_mem_region {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))} (fc : ForcedCover hn hm G) (s : RedSlot n ψ.length) :
    fc.guardOf s ∈ (redChains n ψ hn hm).region :=
  (redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸
    ((halfSees_iff _ _ _).mp (fc.sees_target s)).1

theorem ForcedCover.guardOf_y_bounds {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))} (fc : ForcedCover hn hm G) (s : RedSlot n ψ.length)
    (r : ℕ) :
    -(redH n : ℝ) - 701 * (n : ℝ) ≤ yLoc r ((fc.guardOf s) 1) ∧
      yLoc r ((fc.guardOf s) 1) ≤ (redH n : ℝ) + 701 * (n : ℝ) := by
  have h := mem_redChains_y_bounds hn hm (fc.guardOf_mem_region s)
  simp only [yLoc_eq]; split_ifs <;> constructor <;> linarith only [h.1, h.2]

/-- Every budget-sized half-guard cover decomposes uniquely into `redBudget n ψ.length`
slot-indexed guards. -/
theorem forced_guard_decomposition {n : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcov : IsHalfGuardCover (redChains n ψ hn hm).toSimplePolygon G)
    (hcard : G.card ≤ redBudget n ψ.length) :
    Nonempty (ForcedCover hn hm G) := by
  have hreg := (redChains n ψ hn hm).polygonRegion_toSimplePolygon
  have hex : ∀ s : RedSlot n ψ.length, ∃ g ∈ G,
      HalfSees (redChains n ψ hn hm).toSimplePolygon g (slotTarget ψ s) :=
    fun s ↦ ((isHalfGuardCover_iff _ _).mp hcov).2 (slotTarget ψ s)
      (hreg ▸ slotTarget_mem_region hn hm s)
  let f : RedSlot n ψ.length → EuclideanSpace ℝ (Fin 2) := fun s ↦ (hex s).choose
  have hf_mem : ∀ s, f s ∈ G := fun s ↦ (hex s).choose_spec.1
  have hf_sees : ∀ s, HalfSees (redChains n ψ hn hm).toSimplePolygon (f s) (slotTarget ψ s) :=
    fun s ↦ (hex s).choose_spec.2
  have hf_bnd : ∀ s, slotLo s ≤ (f s) 0 ∧ (f s) 0 ≤ slotHi s :=
    fun s ↦ halfSees_slotTarget_bounds hn hm s (hf_sees s)
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ heq
    by_contra hne
    exact slotInterval_disjoint hn hne (hf_bnd s₁) (heq ▸ hf_bnd s₂)
  have himg_sub : (allRedSlots n ψ.length).image f ⊆ G := by
    intro g hg; rw [Finset.mem_image] at hg; rcases hg with ⟨s, _, rfl⟩; exact hf_mem s
  have himg_card : ((allRedSlots n ψ.length).image f).card = redBudget n ψ.length := by
    rw [Finset.card_image_of_injective _ hf_inj, allRedSlots_card]
  have himg_eq : (allRedSlots n ψ.length).image f = G :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  refine ⟨⟨f, hf_mem, fun g hg ↦ ?_, hf_inj, hf_bnd, hf_sees⟩⟩
  rw [← himg_eq, Finset.mem_image] at hg
  rcases hg with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩

/-! ### Round-Skipping Elimination -/

/-- No guard at `x ≤ P_{r-1} + 100 * n` can half-see any point at `x ≥ P_r` (`1 ≤ r < m`). -/
theorem no_skip_round {n r : ℕ} {ψ : CNF ℕ} (hn : 1 ≤ n) (hm : 1 ≤ ψ.length)
    (hr1 : 1 ≤ r) (hr : r < ψ.length) {g q : EuclideanSpace ℝ (Fin 2)}
    (hgx : g 0 ≤ (redPOf n (r - 1) : ℝ) + 100 * (n : ℝ)) (hqx : (redPOf n r : ℝ) ≤ q 0)
    (hsees : HalfSees (redChains n ψ hn hm).toSimplePolygon g q) : False := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hSP := redSPin_cast hn
  have hyA := yAncR_eq hn
  have hreg := (redChains n ψ hn hm).polygonRegion_toSimplePolygon
  have hg_reg : g ∈ (redChains n ψ hn hm).region := hreg ▸ ((halfSees_iff _ _ _).mp hsees).1
  have hq_reg : q ∈ (redChains n ψ hn hm).region := hreg ▸ ((halfSees_iff _ _ _).mp hsees).2.1
  have hgy := mem_redChains_y_bounds hn hm hg_reg
  have hgy_hi : yLoc r (g 1) ≤ (redH n : ℝ) + 701 * (n : ℝ) := by
    simp only [yLoc_eq]; split_ifs <;> linarith only [hgy.1, hgy.2]
  have hreq : r = (r - 1) + 1 := by omega
  have hPr_diff : (redPOf n r : ℝ) - (redPOf n (r - 1) : ℝ) = (redSPin n : ℝ) := by
    conv_lhs => rw [hreq]
    rw [redPOf_cast, redPOf_cast]; push_cast; ring
  have hgq : g 0 < q 0 := by nlinarith only [hgx, hqx, hPr_diff, hSP, h1]
  have hverts := (halfSees_iff_vertices (redChains n ψ hn hm) hg_reg hq_reg hgq).mp hsees
  -- Lower blocker in round `r` coords: `xv7(r - 1, n - 1)` on `oppCh(r - 1) = mainCh(r)`
  have hklast : n - 1 < n := by omega
  have hxv7_opp : (gadBx n (r - 1) (n - 1) + 900 * (n : ℝ),
      yLoc (r - 1) (gadYv7 n (n - 1))) ∈ (roundOppQ n ψ (r - 1)).map qToR :=
    (gadgetOpp_vertices_mem_roundOpp hklast).2.2.2.2.2.1
  have hx7_eq : gadBx n (r - 1) (n - 1) + 900 * (n : ℝ) =
      (redPOf n (r - 1) : ℝ) + 20000 * (n : ℝ) ^ 2 + 300 * (n : ℝ) := by
    have hbx := gadBx_eq (n := n) (r := r - 1) hklast
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    rw [hbx, hsub]; ring
  have hgx7 : g 0 < gadBx n (r - 1) (n - 1) + 900 * (n : ℝ) := by
    nlinarith only [hgx, hx7_eq, h1]
  have hx7q : gadBx n (r - 1) (n - 1) + 900 * (n : ℝ) < q 0 := by
    nlinarith only [hqx, hPr_diff, hSP, hx7_eq, h1]
  have hblk_v7 : -gadYv7 n (n - 1) ≤
      lineHeightLoc r g q (gadBx n (r - 1) (n - 1) + 900 * (n : ℝ)) := by
    rw [List.mem_map] at hxv7_opp; rcases hxv7_opp with ⟨p, hp, hpe⟩
    have hpar_flip : (r - 1) % 2 = 0 ↔ r % 2 ≠ 0 := by omega
    by_cases hpar : r % 2 = 0
    · have hodd : (r - 1) % 2 ≠ 0 := by omega
      have hmem : (gadBx n (r - 1) (n - 1) + 900 * (n : ℝ), -gadYv7 n (n - 1)) ∈
          (redChains n ψ hn hm).floor := by
        have h1' := mem_redFloor_of_round (q := p) (by omega : r - 1 < ψ.length)
          (by simpa [roundFloorQ_eq, hodd] using hp)
        simpa [redChains_floor, hpe, yLoc_eq, hodd] using h1'
      simpa [lineHeightLoc_eq, lineHeight_eq, yLoc_eq, hpar] using hverts.1 _ hmem hgx7 hx7q
    · have heven : (r - 1) % 2 = 0 := by omega
      have hmem : (gadBx n (r - 1) (n - 1) + 900 * (n : ℝ), gadYv7 n (n - 1)) ∈
          (redChains n ψ hn hm).ceil := by
        have h1' := mem_redCeil_of_round (q := p) (by omega : r - 1 < ψ.length)
          (by simpa [roundCeilQ_eq, heven] using hp)
        simpa [redChains_ceil, hpe, yLoc_eq, heven] using h1'
      have h2' := hverts.2 _ hmem hgx7 hx7q
      simp only [lineHeightLoc_eq, lineHeight_eq, yLoc_eq, hpar, ↓reduceIte] at h2' ⊢
      linarith only [h2']
  -- Upper bound at `x_L = max (g 0) P_{r-1}`: height `≤ H + 701 * n`
  -- Upper bound at `x_R = P_r`: height `≤ 30 * n`
  have hat_Pr : lineHeightLoc r g q (redPOf n r : ℝ) ≤ 30 * (n : ℝ) := by
    have hpin : ((redPOf n r : ℝ), yLoc r (30 * (n : ℝ))) ∈ (roundOppQ n ψ r).map qToR := by
      have h0 : redPtQ r (redPOf n r) (30 * (n : ℚ)) ∈ roundOppQ n ψ r := by
        simp [roundOppQ_eq, anchorOppQ_eq]
      convert List.mem_map_of_mem h0 using 1; simp [qToR_redPtQ]
    rcases eq_or_lt_of_le hqx with hqeq | hqgt
    · have hline_eq : lineHeightLoc r g q (redPOf n r : ℝ) = yLoc r (q 1) := by
        simp only [lineHeightLoc_eq]; rw [hqeq, div_self (sub_pos.mpr hgq).ne']; ring
      rw [hline_eq]
      rw [List.mem_map] at hpin; rcases hpin with ⟨p, hp, hpe⟩
      have hgb := (redChains n ψ hn hm).mem_region_iff.mp hq_reg
      by_cases hpar : r % 2 = 0
      · have hmem : ((redPOf n r : ℝ), 30 * (n : ℝ)) ∈ (redChains n ψ hn hm).ceil := by
          have h1' := mem_redCeil_of_round (q := p) hr (by simpa [roundCeilQ_eq, hpar] using hp)
          simpa [redChains_ceil, hpe, yLoc_eq, hpar] using h1'
        have hev := evalPLField_mem (redChains n ψ hn hm).ceil_sorted hmem
        have h2' := hgb.2.2.2; rw [XMonotoneChains.ceilFun_eq, evalPL_eq_evalPLField] at h2'
        rw [← hqeq, hev] at h2'; simpa [yLoc_eq, hpar] using h2'
      · have hmem : ((redPOf n r : ℝ), -(30 * (n : ℝ))) ∈ (redChains n ψ hn hm).floor := by
          have h1' := mem_redFloor_of_round (q := p) hr (by simpa [roundFloorQ_eq, hpar] using hp)
          simpa [redChains_floor, hpe, yLoc_eq, hpar] using h1'
        have hev := evalPLField_mem (redChains n ψ hn hm).floor_sorted hmem
        have h2' := hgb.2.2.1; rw [XMonotoneChains.floorFun_eq, evalPL_eq_evalPLField] at h2'
        rw [← hqeq, hev] at h2'; simp only [yLoc_eq, hpar, ↓reduceIte]; linarith only [h2']
    · exact halfSees_opp_blocker hn hm hr hpin hsees
        (by nlinarith only [hgx, hPr_diff, hSP, h1]) hqgt
  -- Upper bound at `x_L = max (g 0) (redPOf n (r - 1))`
  set xL := max (g 0) (redPOf n (r - 1) : ℝ)
  have hxL_ge : (redPOf n (r - 1) : ℝ) ≤ xL := le_max_right _ _
  have hxL_le : xL ≤ (redPOf n (r - 1) : ℝ) + 100 * (n : ℝ) :=
    max_le hgx (by linarith only [h1])
  have hat_xL : lineHeightLoc r g q xL ≤ (redH n : ℝ) + 701 * (n : ℝ) := by
    rcases le_total (g 0) (redPOf n (r - 1) : ℝ) with hle | hge
    · have hxL_eq : xL = (redPOf n (r - 1) : ℝ) := max_eq_right hle
      rw [hxL_eq]
      rcases eq_or_lt_of_le hle with hgeq | hglt
      · have hline_eq : lineHeightLoc r g q (redPOf n (r - 1) : ℝ) = yLoc r (g 1) := by
          simp only [lineHeightLoc_eq]; rw [← hgeq, sub_self, zero_div, mul_zero, add_zero]
        rw [hline_eq]; exact hgy_hi
      · -- `g 0 < P_{r-1} < q 0`: use `anchorMain(r - 1)[0]` on `oppCh(r)`!
        have h0 : redPtQ (r - 1) (redPOf n (r - 1))
            (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ)) ∈ roundMainQ n ψ (r - 1) := by
          simp [roundMainQ_eq, anchorMainQ_eq]
        have hlt_q : (redPOf n (r - 1) : ℝ) < q 0 := by nlinarith only [hqx, hPr_diff, hSP, h1]
        have hblk : lineHeightLoc r g q (redPOf n (r - 1) : ℝ) ≤ -yAncR n := by
          by_cases hpar : r % 2 = 0
          · have hodd : (r - 1) % 2 ≠ 0 := by omega
            have hmem : ((redPOf n (r - 1) : ℝ), -yAncR n) ∈ (redChains n ψ hn hm).ceil := by
              have h1' := mem_redCeil_of_round (by omega : r - 1 < ψ.length)
                (by simpa [roundCeilQ_eq, hodd] using h0)
              rw [redChains_ceil]; convert h1' using 1
              simp only [qToR_redPtQ, yLoc_eq, hodd, ↓reduceIte, yAncR_val, Rat.cast_add,
                Rat.cast_neg,
                Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
              exact Prod.ext rfl (by ring)
            simpa [lineHeightLoc_eq, lineHeight_eq, yLoc_eq, hpar] using hverts.2 _ hmem hglt hlt_q
          · have heven : (r - 1) % 2 = 0 := by omega
            have hmem : ((redPOf n (r - 1) : ℝ), yAncR n) ∈ (redChains n ψ hn hm).floor := by
              have h1' := mem_redFloor_of_round (by omega : r - 1 < ψ.length)
                (by simpa [roundFloorQ_eq, heven] using h0)
              rw [redChains_floor]; convert h1' using 1
              simp only [qToR_redPtQ, yLoc_eq, heven, ↓reduceIte, yAncR_val, Rat.cast_add,
                Rat.cast_neg,
                Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
              exact Prod.ext rfl (by ring)
            have h2' := hverts.1 _ hmem hglt hlt_q
            simp only [lineHeightLoc_eq, lineHeight_eq, yLoc_eq, hpar, ↓reduceIte] at h2' ⊢
            linarith only [h2']
        linarith only [hblk, hyA, h1]
    · have hxL_eq : xL = g 0 := max_eq_left hge
      rw [hxL_eq]
      have hline_eq : lineHeightLoc r g q (g 0) = yLoc r (g 1) := by
        simp only [lineHeightLoc_eq]; rw [sub_self, zero_div, mul_zero, add_zero]
      rw [hline_eq]; exact hgy_hi
  -- Express `lineHeightLoc` at `xv7` as a convex combination of `xL` and `P_r`
  set xv7 := gadBx n (r - 1) (n - 1) + 900 * (n : ℝ)
  have hden_L : 0 < (redPOf n r : ℝ) - xL := by nlinarith only [hxL_le, hPr_diff, hSP, h1]
  set t := (xv7 - xL) / ((redPOf n r : ℝ) - xL)
  have hconv : lineHeightLoc r g q xv7 =
      (1 - t) * lineHeightLoc r g q xL + t * lineHeightLoc r g q (redPOf n r : ℝ) := by
    simp only [lineHeightLoc_eq, t]
    have hd1 : q 0 - g 0 ≠ 0 := (sub_pos.mpr hgq).ne'
    have hd2 : (redPOf n r : ℝ) - xL ≠ 0 := hden_L.ne'
    field_simp [hd1, hd2]; ring
  have ht_ge : 1 / 2 ≤ t := by
    dsimp only [t]; rw [le_div_iff₀ hden_L]
    nlinarith only [hxL_ge, hxL_le, hx7_eq, hPr_diff, hSP, h1]
  have ht_le : t ≤ 1 := by
    dsimp only [t]; rw [div_le_one hden_L]
    nlinarith only [hx7_eq, hPr_diff, hSP, h1]
  have hm1 := mul_le_mul_of_nonneg_left hat_xL (sub_nonneg.mpr ht_le)
  have hm2 := mul_le_mul_of_nonneg_left hat_Pr (by linarith only [ht_ge] : 0 ≤ t)
  have hupper : lineHeightLoc r g q xv7 ≤
      (1 - t) * ((redH n : ℝ) + 701 * (n : ℝ)) + t * (30 * (n : ℝ)) := by
    linarith only [hconv, hm1, hm2]
  have hbyL := gadBy0_bounds hn hklast
  have hv7_ge : 16599 * (n : ℝ) ^ 2 ≤ -gadYv7 n (n - 1) := by
    simp only [gadYv7_eq]; nlinarith only [hbyL.2, hH, h1]
  nlinarith only [hblk_v7, hupper, hv7_ge, ht_ge, hH, h1]

/-! ### Starting-Zone and Anchor Guard Pinning -/

/-- Tight coordinate bounds and `pD`/`pF` mutual exclusion for starting guards. -/
theorem forced_start_bounds {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcov : IsHalfGuardCover (redChains n ψ hn hm).toSimplePolygon G)
    (fc : ForcedCover hn hm G) (v : Fin n) :
    let g := fc.guardOf (.start v);
    -(redXOf n v.1 : ℝ) - 1 / (1000 * (n : ℝ)) ≤ g 0 ∧
      g 0 ≤ -(redXOf n v.1 : ℝ) + (redEta n : ℝ) ∧
      (redH n : ℝ) - 1 ≤ g 1 ∧
      g 1 ≤ startHF n v.1 + 50 * (redH n : ℝ) * (redEta n : ℝ) ∧
      (g 0 < -(redXOf n v.1 : ℝ) →
        g 1 ≤ startHF n v.1 - 50 * (redH n : ℝ) * (-(redXOf n v.1 : ℝ) - g 0)) ∧
      ¬ (HalfSees (redChains n ψ hn hm).toSimplePolygon g (redPtD n ψ 0 (n - 1 - v.1)) ∧
         HalfSees (redChains n ψ hn hm).toSimplePolygon g (redPtF n ψ 0 (n - 1 - v.1))) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hηH := redEta_mul_H hn
  have hXv := redXOf_bounds v.2
  have hHF := startHF_bounds hn v.2; dsimp only at hHF
  set g := fc.guardOf (.start v)
  have hg_bnd := fc.x_bounds (.start v); dsimp only [slotLo, slotHi] at hg_bnd
  have hcm := startCeil_mem_ceil (ψ := ψ) hn hm v.2
  have hpkC := halfSees_ceil_pocket_imp (redChains n ψ hn hm) hη0 hcm.1 (fc.sees_target (.start v))
  -- Show `g` is the unique guard in `G` that can see `startFloorQ n v[1]`
  have hfl := startFloor_mem_floor (ψ := ψ) hn hm v.2
  set qfl := mkPlane (-(redXOf n v.1 : ℝ) + 100 + (redEta n : ℝ))
    (-(redH n : ℝ) - 2 * (redH n : ℝ) / 100 * (redEta n : ℝ))
  have hqfl_reg : qfl ∈ (redChains n ψ hn hm).region := mem_region_of_mem_floor _ hfl.2.1
  obtain ⟨g', hg'G, hg'sees⟩ := ((isHalfGuardCover_iff _ _).mp hcov).2 qfl
    ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hqfl_reg)
  have hpkF := halfSees_floor_pocket_imp (redChains n ψ hn hm) hη0 hfl.1 hg'sees
  obtain ⟨s', rfl⟩ := fc.surj g' hg'G
  have hs'_bnd := fc.x_bounds s'
  have hg'y := fc.guardOf_y_bounds s' 0; simp only [yLoc_eq, Nat.zero_mod, ↓reduceIte] at hg'y
  have hg'_lo : -(redXOf n v.1 : ℝ) - 2 < (fc.guardOf s') 0 := by
    by_contra hle; push Not at hle
    have h1' := hpkF.2 (by linarith only [hle])
    nlinarith only [h1', hg'y.2, hH, hle, h1]
  have hs'_eq : s' = .start v := by
    by_contra hne
    have hlt_or : slotRank s' < slotRank (.start v) ∨ slotRank (.start v) < slotRank s' :=
      lt_or_gt_of_ne (fun h ↦ hne (slotRank_injective h))
    rcases hlt_or with hlt | hgt
    · cases s' with
      | left =>
        have hX0 := redX0_cast n; dsimp only [slotHi] at hs'_bnd
        nlinarith only [hg'_lo, hs'_bnd.2, hXv.2, hX0]
      | start v' =>
        simp only [slotRank] at hlt
        have : (v'.1 : ℝ) + 1 ≤ (v.1 : ℝ) := by exact_mod_cast (by omega : v'.1 + 1 ≤ v.1)
        dsimp only [slotHi] at hs'_bnd
        rw [redXOf_cast] at hg'_lo; rw [redXOf_cast] at hs'_bnd
        nlinarith only [hg'_lo, hs'_bnd.2, this, hη1, h1]
      | anc _ | g1 _ _ | g2 _ _ => simp only [slotRank] at hlt; omega
    · cases s' with
      | left => simp only [slotRank] at hgt; omega
      | start v' =>
        simp only [slotRank] at hgt
        have : (v.1 : ℝ) + 1 ≤ (v'.1 : ℝ) := by exact_mod_cast (by omega : v.1 + 1 ≤ v'.1)
        dsimp only [slotLo] at hs'_bnd
        rw [redXOf_cast] at hpkF; rw [redXOf_cast] at hs'_bnd
        nlinarith only [hpkF.1, hs'_bnd.1, this, hη1, h1]
      | anc r =>
        have hPr : (0 : ℝ) ≤ (redPOf n r.1 : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
        dsimp only [slotLo] at hs'_bnd; nlinarith only [hpkF.1, hs'_bnd.1, hPr, hXv.1, hη1, h1]
      | g1 r k =>
        have hPr : (0 : ℝ) ≤ (redPOf n r.1 : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
        have hbx := gadBx_eq (n := n) (r := r.1) k.2
        have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
        dsimp only [slotLo] at hs'_bnd
        nlinarith only [hpkF.1, hs'_bnd.1, hPr, hbx, hk0, hXv.1, hη1, h1]
      | g2 r k =>
        have hPr : (0 : ℝ) ≤ (redPOf n r.1 : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
        have hbx := gadBx_eq (n := n) (r := r.1) k.2
        have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
        dsimp only [slotLo] at hs'_bnd
        nlinarith only [hpkF.1, hs'_bnd.1, hPr, hbx, hk0, hXv.1, hη1, h1]
  subst hs'_eq
  have hg_y_lo : (redH n : ℝ) - 1 ≤ g 1 := by
    have hlt100 : g 0 < -(redXOf n v.1 : ℝ) + 100 := by linarith only [hg_bnd.2, hη1]
    have hfl_ge := hpkF.2 hlt100
    have hprod : 2 * (redH n : ℝ) / 100 * (redEta n : ℝ) ≤ 1 := by
      have : (redEta n : ℝ) * (redH n : ℝ) ≤ 1 := by
        rw [hηH, div_le_one (by positivity)]; nlinarith only [h1]
      linarith only [this]
    have hmul : 2 * (redH n : ℝ) / 100 * (100 - (redEta n : ℝ)) ≤
        2 * (redH n : ℝ) / 100 * (-(redXOf n v.1 : ℝ) + 100 - g 0) :=
      mul_le_mul_of_nonneg_left (by linarith only [hg_bnd.2]) (by nlinarith only [hH, h1])
    linarith only [hfl_ge, hmul, hprod]
  have hg_x_lo : -(redXOf n v.1 : ℝ) - 1 / (1000 * (n : ℝ)) ≤ g 0 := by
    by_contra hlt; push Not at hlt
    have hpos_eps : (0 : ℝ) < 1 / (1000 * (n : ℝ)) := by positivity
    have hce := hpkC.2 (by linarith only [hlt, hpos_eps] : g 0 < -(redXOf n v.1 : ℝ))
    have hdx_gt : 1 / (1000 * (n : ℝ)) < -(redXOf n v.1 : ℝ) - g 0 := by linarith only [hlt]
    have h50H : 1000 * (n : ℝ) < 50 * (redH n : ℝ) * (-(redXOf n v.1 : ℝ) - g 0) := by
      have hpos : 0 < 50 * (redH n : ℝ) := by nlinarith only [hH, h1]
      have hm := mul_lt_mul_of_pos_left hdx_gt hpos
      have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
      have heq : 50 * (redH n : ℝ) * (1 / (1000 * (n : ℝ))) = 1000 * (n : ℝ) := by
        rw [hH]; field_simp [hn0]; ring
      linarith only [hm, heq]
    simp only [startHF_eq] at hce
    linarith only [hce, hg_y_lo, hHF.2, h50H, h1]
  have hg_y_hi : g 1 ≤ startHF n v.1 + 50 * (redH n : ℝ) * (redEta n : ℝ) := by
    by_cases hle0 : g 0 < -(redXOf n v.1 : ℝ)
    · have h1' := hpkC.2 hle0
      have hnn1 : 0 ≤ 50 * (redH n : ℝ) * (-(redXOf n v.1 : ℝ) - g 0) :=
        mul_nonneg (by nlinarith only [hH, h1]) (by linarith only [hle0])
      have hnn2 : 0 ≤ 50 * (redH n : ℝ) * (redEta n : ℝ) :=
        mul_nonneg (by nlinarith only [hH, h1]) hη0.le
      linarith only [h1', hnn1, hnn2]
    · push Not at hle0
      have hgb := (redChains n ψ hn hm).mem_region_iff.mp (fc.guardOf_mem_region (.start v))
      have hcl_ub : (redChains n ψ hn hm).ceilFun (g 0) ≤
          startHF n v.1 + 50 * (redH n : ℝ) * (redEta n : ℝ) := by
        refine evalPL_le_of_interval (redChains n ψ hn hm).ceil_sorted hcm.1 hcm.2.2
          hle0 (by linarith only [hg_bnd.2, hη0]) fun w hw hw1 hw2 ↦ ?_
        rw [redChains_ceil] at hw
        rcases mem_redCeil_cases hw with rfl | ⟨j, hj, hmw⟩ | ⟨r', _, hmw⟩ | rfl
        · simp only [redLeftPtQ_eq, qToR_eq, Rat.cast_sub, Rat.cast_neg, Rat.cast_ofNat] at hw1
          have hX0 := redX0_cast n; nlinarith only [hw1, hXv.2, hX0]
        · have hbw := startCeil_mem_bounds hn hmw
          have hjv : j = v.1 := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt' | hgt'
            · have : (j : ℝ) + 1 ≤ (v.1 : ℝ) := by exact_mod_cast hlt'
              rw [redXOf_cast] at hbw; rw [redXOf_cast] at hw1
              nlinarith only [hw1, hbw.2.1, this, hη1, h1]
            · have : (v.1 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt'
              rw [redXOf_cast] at hbw; rw [redXOf_cast] at hw2
              nlinarith only [hw2, hbw.1, this, hη1, h1]
          subst j; exact hbw.2.2.2
        · have hbw := roundCeil_x_bounds hn hmw
          have hPr : (0 : ℝ) ≤ (redPOf n r' : ℝ) := by rw [redPOf_cast, redSPin_cast hn]; positivity
          nlinarith only [hw2, hbw.1, hPr, hXv.1, hη1, h1]
        · have hpos := redRightPt_x_pos (m := ψ.length) hn
          nlinarith only [hw2, hpos, hXv.1, hη1, h1]
      exact hgb.2.2.2.trans hcl_ub
  refine ⟨hg_x_lo, hg_bnd.2, hg_y_lo, hg_y_hi, hpkC.2, ?_⟩
  -- Mutual exclusion: `g` cannot see both `pD(0, k)` and `pF(0, k)` (`k = n - 1 - v`)
  rintro ⟨hD, hF⟩
  set k := n - 1 - v.1
  have hk : k < n := by omega
  have hv_eq : redVarAt n 0 k = v.1 := by simp [redVarAt_eq, k]; omega
  have hsub : n - 1 - k = v.1 := by omega
  have hbx0 : gadBx n 0 k = (redXOf n v.1 : ℝ) - 600 * (n : ℝ) := by
    simp only [gadBx_val]; rw [hsub, redPOf_cast]; simp
  have hvD := (gadgetMain_vertices_mem_roundMain (n := n) (ψ := ψ) (r := 0) hk).1
  have hpkD := halfSees_main_pocket_imp hn hm (by omega : 0 < ψ.length) hη0 hvD hD
  have hgx_lt_bx : g 0 < gadBx n 0 k := by nlinarith only [hg_bnd.2, hbx0, hXv.1, hη1, h1]
  have hgD := hpkD.2 hgx_lt_bx
  simp only [yLoc_eq, Nat.zero_mod, ↓reduceIte] at hgD
  -- Compute `gadSD n ψ 0 k` directly from `gadgetSrcQ n ψ 0 k`
  have hsrc2 : ((gadgetSrcQ n ψ 0 k).2.1 : ℝ) = -(redXOf n v.1 : ℝ) ∧
      ((gadgetSrcQ n ψ 0 k).2.2 : ℝ) = startHF n v.1 := by
    simp [gadgetSrcQ_eq, hv_eq, startHF_eq]
  have hdenD : 0 < gadBx n 0 k - -(redXOf n v.1 : ℝ) := by nlinarith only [hbx0, hXv.1, h1]
  have hsD_le2 : gadSD n ψ 0 k ≤ 2 := by
    dsimp only [gadSD]; rw [hsrc2.1, hsrc2.2, div_le_iff₀ hdenD]
    have hby := gadBy0_bounds hn hk; have hdt := gadDT_bounds (ψ := ψ) (r := 0) hn hk
    simp only [gadYT_eq, startHF_eq]; nlinarith only [hHF.2, hby.1, hdt.1, hbx0, hXv.1, hH, h1]
  have hsD_nn : 0 ≤ gadSD n ψ 0 k := by
    dsimp only [gadSD]; rw [hsrc2.1, hsrc2.2]
    have hby := gadBy0_bounds hn hk; have hdt := gadDT_bounds (ψ := ψ) (r := 0) hn hk
    exact div_nonneg
      (by simp only [gadYT_eq, startHF_eq]; nlinarith only [hHF.1, hby.2, hdt.2, hH, h1])
      hdenD.le
  have hg_ge_hF : startHF n v.1 - 2 * (redEta n : ℝ) ≤ g 1 := by
    have hident : gadYT n ψ 0 k + gadSD n ψ 0 k * (gadBx n 0 k - -(redXOf n v.1 : ℝ)) =
        startHF n v.1 := by
      dsimp only [gadSD]; rw [hsrc2.1, hsrc2.2, div_mul_cancel₀ _ hdenD.ne']; ring
    have hsplit : gadYT n ψ 0 k + gadSD n ψ 0 k * (gadBx n 0 k - g 0) =
        startHF n v.1 + gadSD n ψ 0 k * (-(redXOf n v.1 : ℝ) - g 0) := by
      linarith only [hident, (by ring : gadSD n ψ 0 k * (gadBx n 0 k - g 0) =
        gadSD n ψ 0 k * (gadBx n 0 k - -(redXOf n v.1 : ℝ)) +
          gadSD n ψ 0 k * (-(redXOf n v.1 : ℝ) - g 0))]
    have hlo_d : -(2 * (redEta n : ℝ)) ≤ gadSD n ψ 0 k * (-(redXOf n v.1 : ℝ) - g 0) := by
      have hm1 := mul_le_mul_of_nonneg_left (by linarith only [hg_bnd.2] :
        -(redEta n : ℝ) ≤ -(redXOf n v.1 : ℝ) - g 0) hsD_nn
      have hm2 := mul_le_mul_of_nonneg_right hsD_le2 hη0.le
      linarith only [hm1, hm2]
    linarith only [hgD, hsplit, hlo_d]
  -- Now apply pinhole blocker `(0, 30 * n) ∈ anchorOppQ n 0` to `hF`!
  have hpin : ((0 : ℝ), yLoc 0 (30 * (n : ℝ))) ∈ (roundOppQ n ψ 0).map qToR := by
    have h0 : redPtQ 0 (redPOf n 0) (30 * (n : ℚ)) ∈ roundOppQ n ψ 0 := by
      simp [roundOppQ_eq, anchorOppQ_eq]
    convert List.mem_map_of_mem h0 using 1; simp [qToR_redPtQ, redPOf_cast]
  have hg_lt0 : g 0 < 0 := by nlinarith only [hg_bnd.2, hXv.1, hη1, h1]
  have h0_ltF : (0 : ℝ) < (redPtF n ψ 0 k) 0 := by
    simp only [redPtF, mkPlane_zero]; nlinarith only [hbx0, hXv.1, hη0, h1]
  have hblk := halfSees_opp_blocker hn hm (by omega : 0 < ψ.length) hpin hF hg_lt0 h0_ltF
  simp only [redPtF, mkPlane_zero, mkPlane_one, yLoc_eq, Nat.zero_mod, ↓reduceIte] at hblk
  have hxF_eq : gadBx n 0 k + 600 * (n : ℝ) = (redXOf n v.1 : ℝ) := by linarith only [hbx0]
  rw [hxF_eq] at hblk
  have hdenF : 0 < (redXOf n v.1 : ℝ) + (redEta n : ℝ) - g 0 := by
    nlinarith only [hg_lt0, hXv.1, hη0, h1]
  have hby := gadBy0_bounds hn hk
  have hsF_le2 : gadSF n ψ 0 k ≤ 2 := by
    have hsrc1 : ((gadgetSrcQ n ψ 0 k).1.1 : ℝ) = -(redXOf n v.1 : ℝ) ∧
        ((gadgetSrcQ n ψ 0 k).1.2 : ℝ) = (redH n : ℝ) := by
      simp [gadgetSrcQ_eq, hv_eq]
    dsimp only [gadSF]; rw [hsrc1.1, hsrc1.2, hxF_eq, div_le_iff₀ (by nlinarith only [hXv.1, h1])]
    simp only [gadYF_eq]; nlinarith only [hby.1, hXv.1, hH, h1]
  have hsF_eta : gadSF n ψ 0 k * (redEta n : ℝ) ≤ 1 := by
    have hm1 := mul_le_mul_of_nonneg_right hsF_le2 hη0.le; linarith only [hm1, hη1]
  have hqF_ge : -(redH n : ℝ) - 1 ≤ gadYF n k - gadSF n ψ 0 k * (redEta n : ℝ) := by
    simp only [gadYF_eq]; linarith only [hby.1, hsF_eta]
  have hmul := mul_le_mul_of_nonneg_right hblk hdenF.le
  have hsimp : (g 1 + (gadYF n k - gadSF n ψ 0 k * (redEta n : ℝ) - g 1) *
      ((0 - g 0) / ((redXOf n v.1 : ℝ) + (redEta n : ℝ) - g 0))) *
      ((redXOf n v.1 : ℝ) + (redEta n : ℝ) - g 0) =
      g 1 * ((redXOf n v.1 : ℝ) + (redEta n : ℝ)) +
        (gadYF n k - gadSF n ψ 0 k * (redEta n : ℝ)) * (-g 0) := by
    field_simp [hdenF.ne']; ring
  have hneg_g0_le : -g 0 ≤ (redXOf n v.1 : ℝ) + 1 := by
    have h1n : 1 / (1000 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by linarith only [h1])]; linarith only [h1]
    linarith only [hg_x_lo, h1n]
  have h1' : ((redH n : ℝ) + 599 * (n : ℝ)) * (redXOf n v.1 : ℝ) ≤
      g 1 * ((redXOf n v.1 : ℝ) + (redEta n : ℝ)) := by
    have hg1_ge : (redH n : ℝ) + 599 * (n : ℝ) ≤ g 1 := by
      simp only [startHF_eq] at hg_ge_hF; linarith only [hg_ge_hF, hHF.1, hη1, h1]
    exact mul_le_mul hg1_ge (by linarith only [hη0]) (by nlinarith only [hXv.1, h1])
      (by nlinarith only [hg1_ge, hH, h1])
  have h2' : (-(redH n : ℝ) - 1) * ((redXOf n v.1 : ℝ) + 1) ≤
      (gadYF n k - gadSF n ψ 0 k * (redEta n : ℝ)) * (-g 0) := by
    have hstep1 := mul_le_mul_of_nonneg_right hqF_ge (by linarith only [hg_lt0] : 0 ≤ -g 0)
    have hstep2 := mul_le_mul_of_nonpos_left hneg_g0_le (by nlinarith only [hH, h1] :
      -(redH n : ℝ) - 1 ≤ 0)
    exact hstep2.trans hstep1
  nlinarith only [hmul, hsimp, h1', h2', hneg_g0_le, hXv.1, hXv.2, hH, hη1, h1]

/-- Vertical pinning of anchor guard `guardOf (.anc r)` (`yLoc r (g 1) ≤ yAncR n + 1 / 1000`). -/
theorem forced_anc_bounds {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcov : IsHalfGuardCover (redChains n ψ hn hm).toSimplePolygon G)
    (fc : ForcedCover hn hm G) (r : Fin ψ.length) :
    yLoc r.1 ((fc.guardOf (.anc r)) 1) ≤ yAncR n + 1 / 1000 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hSP := redSPin_cast hn
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hyA := yAncR_eq hn
  set P := (redPOf n r.1 : ℝ)
  set sAO := (-60 * (n : ℝ) - yAncR n) / (100 * (n : ℝ))
  have hAO1 : (P + 100 * (n : ℝ), yLoc r.1 (-60 * (n : ℝ))) ∈ (roundOppQ n ψ r.1).map qToR := by
    have h0 : redPtQ r.1 (redPOf n r.1 + 100 * (n : ℚ)) (-60 * (n : ℚ)) ∈ roundOppQ n ψ r.1 := by
      simp [roundOppQ_eq, anchorOppQ_eq]
    convert List.mem_map_of_mem h0 using 1; simp [P, qToR_redPtQ]
  have hAO2 : (P + 100 * (n : ℝ) + (redEta n : ℝ),
      yLoc r.1 (-60 * (n : ℝ) + sAO * (redEta n : ℝ))) ∈ (roundOppQ n ψ r.1).map qToR := by
    have h0 : redPtQ r.1 (redPOf n r.1 + 100 * (n : ℚ) + redEta n)
        (-60 * (n : ℚ) + (-60 * (n : ℚ) -
          (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ))) / (100 * (n : ℚ)) * redEta n) ∈
        roundOppQ n ψ r.1 := by simp [roundOppQ_eq, anchorOppQ_eq]
    convert List.mem_map_of_mem h0 using 1
    simp only [P, sAO, yAncR_val, qToR_redPtQ, Rat.cast_add, Rat.cast_sub, Rat.cast_neg,
      Rat.cast_mul,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    exact Prod.ext rfl (congrArg (yLoc r.1) (by ring))
  set qAO := mkPlane (P + 100 * (n : ℝ) + (redEta n : ℝ))
    (yLoc r.1 (-60 * (n : ℝ) + sAO * (redEta n : ℝ)))
  obtain ⟨g', hg'G, hg'sees⟩ := ((isHalfGuardCover_iff _ _).mp hcov).2 qAO
    ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸
      mem_region_of_mem_roundOpp hn hm r.2 hAO2)
  have hpk := halfSees_opp_pocket_imp hn hm r.2 hη0 hAO1 hg'sees
  obtain ⟨s', rfl⟩ := fc.surj g' hg'G
  have hs'_bnd := fc.x_bounds s'
  have hg'y := fc.guardOf_y_bounds s' r.1
  have hsAO_ge : 199 * (n : ℝ) ≤ sAO := by
    dsimp only [sAO]; rw [le_div_iff₀ (by linarith only [h1])]; nlinarith only [hyA, hH, h1]
  have hsAO_le : sAO ≤ 200 * (n : ℝ) := by
    dsimp only [sAO]; rw [div_le_iff₀ (by linarith only [h1])]; nlinarith only [hyA, hH, h1]
  have hg'_lo : P - (n : ℝ) - 5 < (fc.guardOf s') 0 := by
    by_contra hle; push Not at hle
    have h1' := hpk.2 (by linarith only [hle, h1])
    have hm1 := mul_le_mul_of_nonneg_right hsAO_ge
      (by linarith only [hle, h1] : 0 ≤ P + 100 * (n : ℝ) - (fc.guardOf s') 0)
    nlinarith only [h1', hm1, hg'y.1, hH, hle, h1]
  have hs'_eq : s' = .anc r := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (slotRank_injective h)) with hlt | hgt
    · cases s' with
      | left =>
        have hX0 := redX0_cast n
        have hPr : 0 ≤ P := by dsimp only [P]; rw [redPOf_cast, hSP]; positivity
        dsimp only [slotHi] at hs'_bnd; nlinarith only [hg'_lo, hs'_bnd.2, hPr, hX0, h1]
      | start v =>
        have hXv := redXOf_bounds v.2
        have hPr : 0 ≤ P := by dsimp only [P]; rw [redPOf_cast, hSP]; positivity
        dsimp only [slotHi] at hs'_bnd; nlinarith only [hg'_lo, hs'_bnd.2, hPr, hXv.1, hη1, h1]
      | anc r' =>
        simp only [slotRank] at hlt
        have hlt' : r'.1 < r.1 := by
          by_contra hge; push Not at hge
          have : (2 * n + 1) * r.1 ≤ (2 * n + 1) * r'.1 := Nat.mul_le_mul_left _ hge
          omega
        have hstep : (redPOf n r'.1 : ℝ) + (redSPin n : ℝ) ≤ P := by
          dsimp only [P]; rw [redPOf_cast, redPOf_cast]
          have : (r'.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hlt'
          nlinarith only [this, hSP, h1]
        dsimp only [slotHi] at hs'_bnd; nlinarith only [hg'_lo, hs'_bnd.2, hstep, hSP, hη1, h1]
      | g1 r' k' | g2 r' k' =>
        simp only [slotRank] at hlt
        have hlt' : r'.1 < r.1 := by
          by_contra hge; push Not at hge
          have : (2 * n + 1) * r.1 ≤ (2 * n + 1) * r'.1 := Nat.mul_le_mul_left _ hge
          omega
        have hstep : (redPOf n r'.1 : ℝ) + (redSPin n : ℝ) ≤ P := by
          dsimp only [P]; rw [redPOf_cast, redPOf_cast]
          have : (r'.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hlt'
          nlinarith only [this, hSP, h1]
        have hbx' := gadBx_eq (n := n) (r := r'.1) k'.2
        have hk_le : (k'.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k'.2
        dsimp only [slotHi] at hs'_bnd
        nlinarith only [hg'_lo, hs'_bnd.2, hstep, hbx', hk_le, hSP, hη1, h1]
    · cases s' with
      | left => simp only [slotRank] at hgt; omega
      | start _ => simp only [slotRank] at hgt; omega
      | anc r' =>
        simp only [slotRank] at hgt
        have hlt' : r.1 < r'.1 := by
          by_contra hge; push Not at hge
          have : (2 * n + 1) * r'.1 ≤ (2 * n + 1) * r.1 := Nat.mul_le_mul_left _ hge
          omega
        have hstep : P + (redSPin n : ℝ) ≤ (redPOf n r'.1 : ℝ) := by
          dsimp only [P]; rw [redPOf_cast, redPOf_cast]
          have : (r.1 : ℝ) + 1 ≤ (r'.1 : ℝ) := by exact_mod_cast hlt'
          nlinarith only [this, hSP, h1]
        dsimp only [slotLo] at hs'_bnd; nlinarith only [hpk.1, hs'_bnd.1, hstep, hSP, hη1, h1]
      | g1 r' k' | g2 r' k' =>
        simp only [slotRank] at hgt
        have hle' : r.1 ≤ r'.1 := by
          by_contra hlt'; push Not at hlt'
          have := mul_add_le_mul_of_lt (a := 2 * n + 1) hlt'
          have := k'.2; omega
        have hPr : P ≤ (redPOf n r'.1 : ℝ) := by
          dsimp only [P]; rw [redPOf_cast, redPOf_cast]
          have : (r.1 : ℝ) ≤ (r'.1 : ℝ) := by exact_mod_cast hle'
          nlinarith only [this, hSP, h1]
        have hbx' := gadBx_eq (n := n) (r := r'.1) k'.2
        have hk0 : (0 : ℝ) ≤ (k'.1 : ℝ) := Nat.cast_nonneg _
        dsimp only [slotLo] at hs'_bnd
        nlinarith only [hpk.1, hs'_bnd.1, hPr, hbx', hk0, hη1, h1]
  subst hs'_eq
  dsimp only [slotHi] at hs'_bnd
  have hlt100 : (fc.guardOf (.anc r)) 0 < P + 100 * (n : ℝ) := by
    linarith only [hs'_bnd.2, hη1, h1]
  have hle := hpk.2 hlt100
  have h1' : -60 * (n : ℝ) - sAO * (100 * (n : ℝ)) = yAncR n := by
    dsimp only [sAO]; field_simp [(by linarith only [h1] : 100 * (n : ℝ) ≠ 0)]; ring
  have h2' : sAO * (redEta n : ℝ) ≤ 1 / 1000 := by
    have hn1 : (n : ℝ) * (redEta n : ℝ) ≤ 1 / 200000 := by
      have : (redEta n : ℝ) * (redH n : ℝ) ≤ 1 / 100000 := by
        rw [redEta_mul_H hn, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [h1]
      nlinarith only [this, hH, h1]
    have hm1 := mul_le_mul_of_nonneg_right hsAO_le hη0.le
    linarith only [hm1, hn1]
  have h3' : sAO * (100 * (n : ℝ) - (redEta n : ℝ)) ≤
      sAO * (P + 100 * (n : ℝ) - (fc.guardOf (.anc r)) 0) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs'_bnd.2]) (by linarith only [hsAO_ge, h1])
  linarith only [hle, h1', h2', h3']


end

end Papers.arxiv_2204_13143
