module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, Neslihan Gügümcü, "K-color
   region select game", arXiv:2205.03200 (v1), https://arxiv.org/abs/2205.03200. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03200.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

/-!
# Section 2: The $k$-Color Region Select Game and Game Matrix Algebra

This module formalizes Section 2 of Ahmet Batal and Neslihan Gügümcü,
*K-color region select game* (`arXiv:2205.03200v1`), under standard Lean axioms.

## Main declarations

* `GameRing`, `ColorConfig`, `PushPattern`, `offColorConfig`, `incidenceMatrix`: color ring
  $\mathbb{Z}_k$ ($\mathbb{Z}/k\mathbb{Z}$ for finite $k$, $\mathbb{Z}$ for $k = \infty$),
  color configurations, push patterns, and the vertex-region incidence matrix $M_0(L)$.
* `GameVersion`, `GameVersion.standard`, `GameVersion.doubleCounting`, `GameVersion.modCast`,
  `gameMatrix`, `applyPushPattern`: game versions and their $n \times m$ game matrices $M(L, G)$.
* `IsSolvingPattern`, `IsSolvableConfig`, `IsAlwaysSolvable`, `matrixKer`, `matrixCol`,
  `IsNullPattern`: solvability and null-pattern predicates.
* `isSolvingPattern_iff_mulVec_eq_neg`, `isSolvableConfig_iff_mem_matrixCol`,
  `isAlwaysSolvable_iff_matrixCol_eq_top`, `card_solvingPatterns_eq_card_ker`: Facts 2.1–2.3.
* `isAlwaysSolvable_iff_card_ker_eq`: Proposition 2.4.
* `UnpushedNullPatterns`, `SolvableWithoutPushing`, `dvd_pow_card_unpushedNullPatterns`,
  `card_solvableWithoutPushing_eq`, `isAlwaysSolvable_and_unique_of_trivial_unpushed_ker`:
  Proposition 2.5.
* `trefoilPlanarDiagram`: canonical `PlanarLinkDiagram 3` benchmark on `rightHandedTrefoilPDCode`.

## Source correspondence

* Section 2 (, lines 142–303):
  * Definitions 7–10 & Equations `(1)`, `(2)`:
    `GameRing`, `ColorConfig`, `PushPattern`, `offColorConfig`, `IsSolvingPattern`,
    `IsSolvableConfig`, `IsAlwaysSolvable`, `incidenceMatrix`, `GameVersion`, `gameMatrix`,
    `applyPushPattern`, `IsNullPattern`.
  * Facts 2.1, 2.2, 2.3:
    `isSolvingPattern_iff_mulVec_eq_neg`, `isSolvableConfig_iff_mem_matrixCol`,
    `isAlwaysSolvable_iff_matrixCol_eq_top`, `card_solvingPatterns_eq_card_ker`.
  * Proposition 2.4: `isAlwaysSolvable_iff_card_ker_eq`.
  * Proposition 2.5: `dvd_pow_card_unpushedNullPatterns`,
    `card_solvableWithoutPushing_eq`, `isAlwaysSolvable_and_unique_of_trivial_unpushed_ker`.

## Formalization Notes

None for Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2205_03200

open Finset Matrix TauCeti

/-! ### Section 2: $k$-color region select game, game matrix, and algebraic characterizations -/

section RegionSelectGame

/-- Color ring $\mathbb{Z}_k$: $\mathbb{Z}/k\mathbb{Z}$ for finite $k$, and $\mathbb{Z}$ for
$k = \infty$ (`⊤ : ℕ∞`). -/
abbrev GameRing (k : ℕ∞) : Type :=
  match k with
  | ⊤ => ℤ
  | (m : ℕ) => ZMod m

instance instCommRingGameRing (k : ℕ∞) : CommRing (GameRing k) :=
  match k with
  | ⊤ => inferInstanceAs (CommRing ℤ)
  | (m : ℕ) => inferInstanceAs (CommRing (ZMod m))

instance instDecidableEqGameRing (k : ℕ∞) : DecidableEq (GameRing k) :=
  match k with
  | ⊤ => inferInstanceAs (DecidableEq ℤ)
  | (m : ℕ) => inferInstanceAs (DecidableEq (ZMod m))

instance instInhabitedGameRing (k : ℕ∞) : Inhabited (GameRing k) :=
  ⟨0⟩

theorem card_gameRing (k : ℕ) [NeZero k] : Fintype.card (GameRing (k : ℕ∞)) = k :=
  ZMod.card k

theorem natCard_gameRing (k : ℕ) [NeZero k] : Nat.card (GameRing (k : ℕ∞)) = k := by
  rw [Nat.card_eq_fintype_card, card_gameRing]

/-- A color configuration assigns a color in $\mathbb{Z}_k$ to each crossing of `L`. -/
abbrev ColorConfig {n : ℕ} (_L : PlanarLinkDiagram n) (k : ℕ∞) : Type :=
  Fin n → GameRing k

/-- A push pattern assigns a push multiplicity in $\mathbb{Z}_k$ to each region of `L`. -/
abbrev PushPattern {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞) : Type :=
  L.Region → GameRing k

/-- The all-zero **off color** configuration. -/
def offColorConfig {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞) : ColorConfig L k := 0

theorem offColorConfig_def {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞) :
    offColorConfig L k = 0 := rfl

/-- The $n \times m$ vertex-region incidence matrix $M_0(L)$ over $\mathbb{Z}_k$: entry `(v, r)`
is `1` if crossing `v` is incident to region `r`, and `0` otherwise. -/
noncomputable def incidenceMatrix {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞) :
    Matrix (Fin n) L.Region (GameRing k) :=
  Matrix.of fun v r ↦
    @ite (GameRing k) (L.VertexIncidentRegion v r) (Classical.propDecidable _) 1 0

theorem incidenceMatrix_apply {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞) (v : Fin n)
    (r : L.Region) :
    incidenceMatrix L k v r =
      @ite (GameRing k) (L.VertexIncidentRegion v r) (Classical.propDecidable _) 1 0 := rfl

theorem incidenceMatrix_apply_of_incident {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞) (v : Fin n)
    {r : L.Region} (hr : L.VertexIncidentRegion v r) :
    incidenceMatrix L k v r = 1 := by
  dsimp only [incidenceMatrix, Matrix.of_apply]
  simp only [hr, ↓reduceIte]

theorem incidenceMatrix_apply_of_not_incident {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞)
    (v : Fin n) {r : L.Region} (hr : ¬ L.VertexIncidentRegion v r) :
    incidenceMatrix L k v r = 0 := by
  dsimp only [incidenceMatrix, Matrix.of_apply]
  simp only [hr, ↓reduceIte]

/-- A version of the $k$-color region select game on a planar link diagram `L` over $\mathbb{Z}_k$:
each incident vertex-region pair `(v, r)` has an increment number `increment v r` obeying the
standard or modified increment rules at irreducible and reducible crossings. -/
structure GameVersion {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞) where
  /-- Increment added to the color of crossing `v` when region `r` is pushed once. -/
  increment : Fin n → L.Region → GameRing k
  /-- Non-incident vertex-region pairs have zero increment. -/
  zero_of_not_incident : ∀ v r, ¬ L.VertexIncidentRegion v r → increment v r = 0
  /-- At an irreducible crossing `v`, all incident regions share a single increment number `a`
  (equal to `1` when `k = ⊤`, and a non-zero-divisor when `k < ⊤`). -/
  irreducible_spec : ∀ v, L.IsIrreducibleCrossing v →
    ∃ a ∈ nonZeroDivisors (GameRing k),
      (k = ⊤ → a = 1) ∧ ∀ r, L.VertexIncidentRegion v r → increment v r = a
  /-- At a reducible crossing `v`, each incident region touching `v` from one side
  (`r ≠ L.doubleRegion v`) has an increment which is a non-zero-divisor (and equal to `1` when
  `k = ⊤`). -/
  reducible_oneSide_spec : ∀ v, L.IsReducibleCrossing v → ∀ r,
    L.VertexIncidentRegion v r → r ≠ L.doubleRegion v →
      increment v r ∈ nonZeroDivisors (GameRing k) ∧ (k = ⊤ → increment v r = 1)

namespace GameVersion

/-- The **standard** $k$-color region select game where every incident vertex-region pair has
increment `1`. -/
noncomputable def standard {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞) : GameVersion L k where
  increment v r :=
    @ite (GameRing k) (L.VertexIncidentRegion v r) (Classical.propDecidable _) 1 0
  zero_of_not_incident _ _ h := by simp only [h, ↓reduceIte]
  irreducible_spec _ _ :=
    ⟨1, one_mem _, fun _ ↦ rfl, fun _ hr ↦ by simp only [hr, ↓reduceIte]⟩
  reducible_oneSide_spec _ _ _ hr _ :=
    ⟨by simp only [hr, ↓reduceIte]; exact one_mem _, fun _ ↦ by simp only [hr, ↓reduceIte]⟩

/-- The Ahara–Suzuki **double counting** version over $\mathbb{Z}$ (`k = ⊤`), where the
two-side region `doubleRegion L v` of a reducible crossing has increment `2` and all other incident
pairs have increment `1`. -/
noncomputable def doubleCounting {n : ℕ} (L : PlanarLinkDiagram n) : GameVersion L ⊤ where
  increment v r :=
    @ite ℤ (L.VertexIncidentRegion v r) (Classical.propDecidable _)
      (@ite ℤ (L.IsReducibleCrossing v ∧ r = L.doubleRegion v) (Classical.propDecidable _) 2 1) 0
  zero_of_not_incident _ _ h := by simp only [h, ↓reduceIte]; rfl
  irreducible_spec v hv := by
    refine ⟨1, one_mem _, fun _ ↦ rfl, fun r hr ↦ ?_⟩
    have hnr : ¬ L.IsReducibleCrossing v := hv
    change @ite ℤ (L.VertexIncidentRegion v r) (Classical.propDecidable _)
      (@ite ℤ (L.IsReducibleCrossing v ∧ r = L.doubleRegion v)
        (Classical.propDecidable _) 2 1) 0 = 1
    simp only [hr, hnr, false_and, ↓reduceIte]
  reducible_oneSide_spec _ _ _ hr hne := by
    refine ⟨?_, fun _ ↦ ?_⟩
    · change @ite ℤ (L.VertexIncidentRegion _ _) (Classical.propDecidable _)
        (@ite ℤ (L.IsReducibleCrossing _ ∧ _ = L.doubleRegion _)
          (Classical.propDecidable _) 2 1) 0 ∈ nonZeroDivisors (GameRing ⊤)
      simp only [hr, hne, and_false, ↓reduceIte]
      exact one_mem _
    · change @ite ℤ (L.VertexIncidentRegion _ _) (Classical.propDecidable _)
        (@ite ℤ (L.IsReducibleCrossing _ ∧ _ = L.doubleRegion _)
          (Classical.propDecidable _) 2 1) 0 = 1
      simp only [hr, hne, and_false, ↓reduceIte]

/-- Reducing an integral (`k = ⊤`) game version modulo any `q : ℕ` yields a valid game version
over $\mathbb{Z}_q$. -/
def modCast {n : ℕ} {L : PlanarLinkDiagram n} (G : GameVersion L ⊤) (q : ℕ) :
    GameVersion L (q : ℕ∞) where
  increment v r := Int.cast (R := ZMod q) (G.increment v r)
  zero_of_not_incident v r h := by
    change Int.cast (R := ZMod q) (G.increment v r) = 0
    rw [G.zero_of_not_incident v r h]
    exact Int.cast_zero
  irreducible_spec v hv := by
    obtain ⟨a, _, ha1, ha⟩ := G.irreducible_spec v hv
    have ha' : a = 1 := ha1 rfl
    refine ⟨1, one_mem _, fun htop ↦ absurd htop WithTop.coe_ne_top, fun r hr ↦ ?_⟩
    change Int.cast (R := ZMod q) (G.increment v r) = 1
    rw [ha r hr, ha']
    exact Int.cast_one
  reducible_oneSide_spec v hv r hr hne := by
    have h1 := (G.reducible_oneSide_spec v hv r hr hne).2 rfl
    refine ⟨?_, fun htop ↦ absurd htop WithTop.coe_ne_top⟩
    change Int.cast (R := ZMod q) (G.increment v r) ∈ nonZeroDivisors (ZMod q)
    rw [h1]
    rw [show Int.cast (R := ZMod q) (1 : GameRing ⊤) = 1 from Int.cast_one]
    exact one_mem _

end GameVersion

/-- The **game matrix** $M(L, G)$ over $\mathbb{Z}_k$ associated to a game version `G`. -/
def gameMatrix {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞} (G : GameVersion L k) :
    Matrix (Fin n) L.Region (GameRing k) :=
  Matrix.of G.increment

@[simp]
theorem gameMatrix_apply {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞} (G : GameVersion L k)
    (v : Fin n) (r : L.Region) :
    gameMatrix G v r = G.increment v r := rfl

@[simp]
theorem gameMatrix_standard {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞) :
    gameMatrix (GameVersion.standard L k) = incidenceMatrix L k := rfl

/-- Applying push pattern `p` to initial color configuration `c` in game `G` yields final color
configuration `c + M(L, G) *ᵥ p`. -/
def applyPushPattern {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞} (G : GameVersion L k)
    (c : ColorConfig L k) (p : PushPattern L k) : ColorConfig L k :=
  c + gameMatrix G *ᵥ p

theorem applyPushPattern_def {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞} (G : GameVersion L k)
    (c : ColorConfig L k) (p : PushPattern L k) :
    applyPushPattern G c p = c + gameMatrix G *ᵥ p := rfl

/-- Push pattern `p` **solves** initial configuration `c` in game `G` when
`applyPushPattern G c p = 0`. -/
def IsSolvingPattern {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞} (G : GameVersion L k)
    (c : ColorConfig L k) (p : PushPattern L k) : Prop :=
  applyPushPattern G c p = offColorConfig L k

theorem isSolvingPattern_def {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞} (G : GameVersion L k)
    (c : ColorConfig L k) (p : PushPattern L k) :
    IsSolvingPattern G c p = (applyPushPattern G c p = offColorConfig L k) := rfl

/-- Color configuration `c` is **solvable** in game `G` when it admits at least one solving
pattern. -/
def IsSolvableConfig {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞} (G : GameVersion L k)
    (c : ColorConfig L k) : Prop :=
  ∃ p : PushPattern L k, IsSolvingPattern G c p

theorem isSolvableConfig_def {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞} (G : GameVersion L k)
    (c : ColorConfig L k) :
    IsSolvableConfig G c = ∃ p : PushPattern L k, IsSolvingPattern G c p := rfl

/-- Diagram `L` is **always solvable** in game `G` when every initial color configuration is
solvable. -/
def IsAlwaysSolvable {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞} (G : GameVersion L k) : Prop :=
  ∀ c : ColorConfig L k, IsSolvableConfig G c

theorem isAlwaysSolvable_def {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞} (G : GameVersion L k) :
    IsAlwaysSolvable G = ∀ c : ColorConfig L k, IsSolvableConfig G c := rfl

/-- The kernel $\mathrm{Ker}_k(A)$ of a matrix `A` over $\mathbb{Z}_k$. -/
abbrev matrixKer {I J : Type*} [Fintype J] {k : ℕ∞} (A : Matrix I J (GameRing k)) :
    Submodule (GameRing k) (J → GameRing k) :=
  LinearMap.ker A.mulVecLin

/-- The column space $\mathrm{Col}_k(A)$ of a matrix `A` over $\mathbb{Z}_k$. -/
abbrev matrixCol {I J : Type*} [Fintype J] {k : ℕ∞} (A : Matrix I J (GameRing k)) :
    Submodule (GameRing k) (I → GameRing k) :=
  LinearMap.range A.mulVecLin

/-- A push pattern `p` is a **null pattern** of `A` when `p ∈ Ker_k(A)` (equivalently
`A *ᵥ p = 0`). -/
def IsNullPattern {I J : Type*} [Fintype J] {k : ℕ∞} (A : Matrix I J (GameRing k))
    (p : J → GameRing k) : Prop :=
  p ∈ matrixKer A

theorem isNullPattern_def {I J : Type*} [Fintype J] {k : ℕ∞} (A : Matrix I J (GameRing k))
    (p : J → GameRing k) :
    IsNullPattern A p = (p ∈ matrixKer A) := rfl

@[simp, grind =]
theorem isNullPattern_iff {I J : Type*} [Fintype J] {k : ℕ∞} {A : Matrix I J (GameRing k)}
    {p : J → GameRing k} :
    IsNullPattern A p ↔ A *ᵥ p = 0 := Iff.rfl

/-- Push pattern `p` is a solving pattern for `c` in `G` if and only if `M *ᵥ p = -c`. -/
theorem isSolvingPattern_iff_mulVec_eq_neg {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) (c : ColorConfig L k) (p : PushPattern L k) :
    IsSolvingPattern G c p ↔ gameMatrix G *ᵥ p = -c := by
  rw [isSolvingPattern_def, applyPushPattern_def, offColorConfig_def, add_eq_zero_iff_eq_neg]
  exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩

/-- Color configuration `c` is solvable in `G` if and only if `c` belongs to the column space
`Col_k(M)`. -/
theorem isSolvableConfig_iff_mem_matrixCol {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) (c : ColorConfig L k) :
    IsSolvableConfig G c ↔ c ∈ matrixCol (gameMatrix G) := by
  rw [isSolvableConfig_def]
  simp only [isSolvingPattern_iff_mulVec_eq_neg, LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨-p, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨-p, ?_⟩⟩
  · rw [Matrix.mulVec_neg, hp, neg_neg]
  · rw [Matrix.mulVec_neg, hp]

/-- Diagram `L` is always solvable in `G` if and only if `Col_k(M)` spans all color
configurations. -/
theorem isAlwaysSolvable_iff_matrixCol_eq_top {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) :
    IsAlwaysSolvable G ↔ matrixCol (gameMatrix G) = ⊤ := by
  rw [isAlwaysSolvable_def, Submodule.eq_top_iff']
  simp only [isSolvableConfig_iff_mem_matrixCol]

/-- For finite `k` (`2 ≤ k`), every solvable configuration `c` has exactly `|Ker_k(M)|` solving
patterns. -/
theorem card_solvingPatterns_eq_card_ker {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ}
    (hk : 2 ≤ k) (G : GameVersion L (k : ℕ∞)) {c : ColorConfig L (k : ℕ∞)}
    (hc : IsSolvableConfig G c) :
    Nat.card {p : PushPattern L (k : ℕ∞) // IsSolvingPattern G c p} =
      Nat.card (matrixKer (gameMatrix G)) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨p₀, hp₀⟩ := hc
  rw [isSolvingPattern_iff_mulVec_eq_neg] at hp₀
  refine Nat.card_congr {
    toFun p := ⟨p.1 - p₀, by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
        (isSolvingPattern_iff_mulVec_eq_neg G c p.1).mp p.2, hp₀, sub_self]⟩
    invFun l := ⟨l.1 + p₀, by
      have hl : gameMatrix G *ᵥ l.1 = 0 := LinearMap.mem_ker.mp l.2
      rw [isSolvingPattern_iff_mulVec_eq_neg, Matrix.mulVec_add, hp₀, hl, zero_add]⟩
    left_inv p := Subtype.ext (sub_add_cancel p.1 p₀)
    right_inv l := Subtype.ext (add_sub_cancel_right l.1 p₀)
  }

private theorem card_ker_mul_card_range_linearMap {R M N : Type*} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) :
    Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) = Nat.card M := by
  have h1 : Nat.card (LinearMap.ker f) = Nat.card (AddMonoidHom.ker f.toAddMonoidHom) :=
    rfl
  have h2 : Nat.card (LinearMap.range f) = Nat.card (AddMonoidHom.range f.toAddMonoidHom) :=
    rfl
  rw [h1, h2]
  exact AddSubgroup.card_ker_mul_card_range f.toAddMonoidHom

/-- For finite `k` (`2 ≤ k`), `L` is always solvable in `G` if and only if
`|Ker_k(M)| = k ^ (m - n)`. -/
theorem isAlwaysSolvable_iff_card_ker_eq {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ}
    (hk : 2 ≤ k) (G : GameVersion L (k : ℕ∞)) :
    IsAlwaysSolvable G ↔
      Nat.card (matrixKer (gameMatrix G)) = k ^ (Fintype.card L.Region - n) := by
  have : NeZero k := ⟨by omega⟩
  have hmul := card_ker_mul_card_range_linearMap (gameMatrix G).mulVecLin
  have hM : Nat.card (PushPattern L (k : ℕ∞)) = k ^ Fintype.card L.Region := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      card_gameRing]
  have hN : Nat.card (ColorConfig L (k : ℕ∞)) = k ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, card_gameRing]
  have hmn : n ≤ Fintype.card L.Region := L.crossings_le_card_region
  have hpow : k ^ Fintype.card L.Region = k ^ (Fintype.card L.Region - n) * k ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have hpos_kn : 0 < k ^ n := pow_pos (by omega) n
  rw [isAlwaysSolvable_iff_matrixCol_eq_top]
  constructor
  · intro htop
    have hrange : Nat.card (matrixCol (gameMatrix G)) = k ^ n := by
      rw [htop]
      simp
    rw [hrange, hM, hpow] at hmul
    exact Nat.eq_of_mul_eq_mul_right hpos_kn hmul
  · intro hker
    rw [hker, hM, hpow] at hmul
    have hpos_ker : 0 < k ^ (Fintype.card L.Region - n) := pow_pos (by omega) _
    have hrange : Nat.card (matrixCol (gameMatrix G)) = Nat.card (ColorConfig L (k : ℕ∞)) := by
      rw [hN]; exact Nat.eq_of_mul_eq_mul_left hpos_ker hmul
    have hsub : (matrixCol (gameMatrix G)).toAddSubgroup = ⊤ :=
      AddSubgroup.eq_top_of_card_eq _ hrange
    exact Submodule.ext fun x ↦ SetLike.ext_iff.mp hsub x

/-- Null patterns of `M(L, G)` that vanish on every region in `S`. -/
abbrev UnpushedNullPatterns {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) (S : Finset L.Region) : Type :=
  {p : PushPattern L k // IsNullPattern (gameMatrix G) p ∧ ∀ r ∈ S, p r = 0}

/-- Initial color configurations solvable without pushing any region in `S`. -/
abbrev SolvableWithoutPushing {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) (S : Finset L.Region) : Type :=
  {c : ColorConfig L k // ∃ p : PushPattern L k, IsSolvingPattern G c p ∧ ∀ r ∈ S, p r = 0}

private noncomputable def unpushedExt {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞)
    (S : Finset L.Region) :
    ({r : L.Region // r ∉ S} → GameRing k) →ₗ[GameRing k] PushPattern L k where
  toFun p r := if hr : r ∈ S then 0 else p ⟨r, hr⟩
  map_add' p q := by
    ext r
    by_cases hr : r ∈ S <;> simp [hr]
  map_smul' a p := by
    ext r
    by_cases hr : r ∈ S <;> simp [hr]

private theorem unpushedExt_apply {n : ℕ} (L : PlanarLinkDiagram n) (k : ℕ∞)
    (S : Finset L.Region) (p : {r : L.Region // r ∉ S} → GameRing k) (r : L.Region) :
    unpushedExt L k S p r = if hr : r ∈ S then 0 else p ⟨r, hr⟩ := rfl

private noncomputable def unpushedLinearMap {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) (S : Finset L.Region) :
    ({r : L.Region // r ∉ S} → GameRing k) →ₗ[GameRing k] ColorConfig L k :=
  (gameMatrix G).mulVecLin.comp (unpushedExt L k S)

private theorem unpushedLinearMap_apply {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) (S : Finset L.Region)
    (p : {r : L.Region // r ∉ S} → GameRing k) :
    unpushedLinearMap G S p = gameMatrix G *ᵥ unpushedExt L k S p := rfl

private theorem card_unpushedNullPatterns_eq_card_ker {n : ℕ} {L : PlanarLinkDiagram n}
    {k : ℕ∞} (G : GameVersion L k) (S : Finset L.Region) :
    Nat.card (UnpushedNullPatterns G S) = Nat.card (LinearMap.ker (unpushedLinearMap G S)) := by
  refine Nat.card_congr {
    toFun p := ⟨fun r ↦ p.1 r.1, by
      rw [LinearMap.mem_ker, unpushedLinearMap_apply]
      have heq : unpushedExt L k S (fun r : {r : L.Region // r ∉ S} ↦ p.1 r.1) = p.1 := by
        ext r
        rw [unpushedExt_apply]
        by_cases hr : r ∈ S
        · simp [hr, p.2.2 r hr]
        · simp [hr]
      rw [heq]
      exact p.2.1⟩
    invFun q := ⟨unpushedExt L k S q.1, by
      refine ⟨?_, fun r hr ↦ by simp [unpushedExt_apply, hr]⟩
      rw [isNullPattern_iff, ← unpushedLinearMap_apply]
      exact LinearMap.mem_ker.mp q.2⟩
    left_inv p := by
      apply Subtype.ext
      ext r
      dsimp only
      rw [unpushedExt_apply]
      by_cases hr : r ∈ S
      · simp [hr, p.2.2 r hr]
      · simp [hr]
    right_inv q := by
      apply Subtype.ext
      ext ⟨r, hr⟩
      dsimp only
      rw [unpushedExt_apply]
      simp [hr]
  }

private theorem card_solvableWithoutPushing_eq_card_range {n : ℕ} {L : PlanarLinkDiagram n}
    {k : ℕ∞} (G : GameVersion L k) (S : Finset L.Region) :
    Nat.card (SolvableWithoutPushing G S) =
      Nat.card (LinearMap.range (unpushedLinearMap G S)) := by
  refine Nat.card_congr {
    toFun c := ⟨c.1, by
      obtain ⟨p, hp, hpS⟩ := c.2
      rw [isSolvingPattern_iff_mulVec_eq_neg] at hp
      refine ⟨fun r ↦ -p r.1, ?_⟩
      have heq : unpushedExt L k S (fun r : {r : L.Region // r ∉ S} ↦ -p r.1) = -p := by
        ext r
        rw [unpushedExt_apply]
        by_cases hr : r ∈ S
        · simp [hr, hpS r hr]
        · simp [hr]
      rw [unpushedLinearMap_apply, heq, Matrix.mulVec_neg, hp, neg_neg]⟩
    invFun c := ⟨c.1, by
      obtain ⟨q, hq⟩ := c.2
      refine ⟨-unpushedExt L k S q, ?_, fun r hr ↦ by simp [unpushedExt_apply, hr]⟩
      rw [isSolvingPattern_iff_mulVec_eq_neg, Matrix.mulVec_neg, ← unpushedLinearMap_apply, hq]⟩
    left_inv _ := Subtype.ext rfl
    right_inv _ := Subtype.ext rfl
  }

private theorem card_domain_unpushed {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ}
    (hk : 2 ≤ k) (S : Finset L.Region) :
    Nat.card ({r : L.Region // r ∉ S} → GameRing (k : ℕ∞)) =
      k ^ (Fintype.card L.Region - S.card) := by
  have : NeZero k := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_subtype_compl, Fintype.card_coe, card_gameRing]

/-- The number of unpushed null patterns is always positive (`0` is an unpushed null pattern). -/
theorem pos_card_unpushedNullPatterns {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ}
    (hk : 2 ≤ k) (G : GameVersion L (k : ℕ∞)) (S : Finset L.Region) :
    0 < Nat.card (UnpushedNullPatterns G S) := by
  have : NeZero k := ⟨by omega⟩
  have : Nonempty (UnpushedNullPatterns G S) := ⟨⟨0, by simp, fun _ _ ↦ rfl⟩⟩
  have : Finite (UnpushedNullPatterns G S) := Subtype.finite
  exact Nat.card_pos

/-- For finite `k` (`2 ≤ k`), the number of unpushed null patterns divides `k ^ (m - |S|)`. -/
theorem dvd_pow_card_unpushedNullPatterns {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ}
    (hk : 2 ≤ k) (G : GameVersion L (k : ℕ∞)) (S : Finset L.Region) :
    Nat.card (UnpushedNullPatterns G S) ∣ k ^ (Fintype.card L.Region - S.card) := by
  have hmul := card_ker_mul_card_range_linearMap (unpushedLinearMap G S)
  rw [← card_unpushedNullPatterns_eq_card_ker, card_domain_unpushed hk S] at hmul
  exact ⟨_, hmul.symm⟩

/-- For finite `k` (`2 ≤ k`), the number of initial configurations solvable without pushing any
region in `S` equals `k ^ (m - |S|) / |UnpushedNullPatterns G S|`. -/
theorem card_solvableWithoutPushing_eq {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ}
    (hk : 2 ≤ k) (G : GameVersion L (k : ℕ∞)) (S : Finset L.Region) :
    Nat.card (SolvableWithoutPushing G S) =
      k ^ (Fintype.card L.Region - S.card) / Nat.card (UnpushedNullPatterns G S) := by
  have hmul := card_ker_mul_card_range_linearMap (unpushedLinearMap G S)
  rw [← card_unpushedNullPatterns_eq_card_ker, ← card_solvableWithoutPushing_eq_card_range,
    card_domain_unpushed hk S] at hmul
  rw [← hmul, Nat.mul_div_cancel_left _ (pos_card_unpushedNullPatterns hk G S)]

/-- For finite `k` (`2 ≤ k`), if `S` has `m - n` regions and `0` is the only null pattern
vanishing on `S`, then `L` is always solvable in `G` and every color configuration has a unique
solving pattern vanishing on `S`. -/
theorem isAlwaysSolvable_and_unique_of_trivial_unpushed_ker {n : ℕ} {L : PlanarLinkDiagram n}
    {k : ℕ} (hk : 2 ≤ k) (G : GameVersion L (k : ℕ∞)) (S : Finset L.Region)
    (hcard : S.card = Fintype.card L.Region - n)
    (htriv : ∀ p : PushPattern L (k : ℕ∞),
      IsNullPattern (gameMatrix G) p → (∀ r ∈ S, p r = 0) → p = 0) :
    IsAlwaysSolvable G ∧
      ∀ c : ColorConfig L (k : ℕ∞),
        ∃! p : PushPattern L (k : ℕ∞), IsSolvingPattern G c p ∧ ∀ r ∈ S, p r = 0 := by
  have : NeZero k := ⟨by omega⟩
  have hker_bot : LinearMap.ker (unpushedLinearMap G S) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    let p : PushPattern L (k : ℕ∞) := unpushedExt L k S q
    have hp_null : IsNullPattern (gameMatrix G) p := by
      rw [isNullPattern_iff, ← unpushedLinearMap_apply G S q]
      exact LinearMap.mem_ker.mp hq
    have hp_S : ∀ r ∈ S, p r = 0 := fun r hr ↦ by
      dsimp only [p]
      rw [unpushedExt_apply]
      simp only [hr, ↓reduceDIte]
    have hp0 := htriv p hp_null hp_S
    ext ⟨r, hr⟩
    have hpr := congrFun hp0 r
    dsimp only [p] at hpr
    rw [unpushedExt_apply] at hpr
    simp only [hr, ↓reduceDIte] at hpr
    exact hpr
  have hinj : Function.Injective (unpushedLinearMap G S) :=
    LinearMap.ker_eq_bot.mp hker_bot
  have hcard_dom : Nat.card (ColorConfig L (k : ℕ∞)) ≤
      Nat.card ({r : L.Region // r ∉ S} → GameRing (k : ℕ∞)) := by
    rw [card_domain_unpushed hk S, hcard,
      Nat.sub_sub_self L.crossings_le_card_region, Nat.card_eq_fintype_card, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_gameRing]
  have hbij : Function.Bijective (unpushedLinearMap G S) :=
    hinj.bijective_of_nat_card_le hcard_dom
  have hsolve : ∀ c : ColorConfig L (k : ℕ∞),
      ∃! p : PushPattern L (k : ℕ∞), IsSolvingPattern G c p ∧ ∀ r ∈ S, p r = 0 := by
    intro c
    obtain ⟨q, hq⟩ := hbij.2 (-c)
    refine ⟨unpushedExt L k S q,
      ⟨?_, fun r hr ↦ by rw [unpushedExt_apply]; simp only [hr, ↓reduceDIte]⟩, ?_⟩
    · rw [isSolvingPattern_iff_mulVec_eq_neg, ← unpushedLinearMap_apply]
      exact hq
    · rintro p' ⟨hp', hp'S⟩
      rw [isSolvingPattern_iff_mulVec_eq_neg] at hp'
      have hq' : unpushedLinearMap G S (fun r ↦ p' r.1) = -c := by
        have heq : unpushedExt L k S (fun r : {r : L.Region // r ∉ S} ↦ p' r.1) = p' := by
          ext r
          rw [unpushedExt_apply]
          by_cases hr : r ∈ S
          · simp [hr, hp'S r hr]
          · simp [hr]
        rw [unpushedLinearMap_apply, heq, hp']
      have heq_q := hbij.1 (hq'.trans hq.symm)
      ext r
      rw [unpushedExt_apply]
      by_cases hr : r ∈ S
      · simp [hr, hp'S r hr]
      · simp only [hr, ↓reduceDIte]
        exact congrFun heq_q ⟨r, hr⟩
  refine ⟨fun c ↦ ?_, hsolve⟩
  obtain ⟨p, hp, _⟩ := hsolve c
  exact ⟨p, hp.1⟩

end RegionSelectGame

/-! ### Canonical benchmark witness on the right-handed trefoil -/

section BenchmarkWitness

/-- Canonical `PlanarLinkDiagram 3` instance for `rightHandedTrefoilPDCode`. -/
noncomputable def trefoilPlanarDiagram : PlanarLinkDiagram 3 :=
  PlanarLinkDiagram.ofPlanarKnot rightHandedTrefoilPDCode.toPDCode
    isPlanar_rightHandedTrefoilPDCode rightHandedTrefoilPDCode_componentCount

theorem trefoilPlanarDiagram_isKnotDiagram : trefoilPlanarDiagram.IsKnotDiagram :=
  PlanarLinkDiagram.isKnotDiagram_ofPlanarKnot _ _ _

theorem trefoilPlanarDiagram_isReduced : trefoilPlanarDiagram.IsReduced :=
  PDCode.isReduced_rightHandedTrefoilPDCode

theorem trefoilPlanarDiagram_card_region : Fintype.card trefoilPlanarDiagram.Region = 5 :=
  PlanarLinkDiagram.card_region_of_isKnotDiagram trefoilPlanarDiagram_isKnotDiagram

end BenchmarkWitness

end Papers.arxiv_2205_03200
