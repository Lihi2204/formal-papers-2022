module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.IncidenceStructure
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2211_14339.GeneralBounds
public import Papers.arxiv_2211_14339.ProjectiveSpace
public import Papers.arxiv_2211_14339.SemiBiplanes
public import Papers.arxiv_2211_14339.SemiBiplanesPG

import PaperLib.Combinatorics.Configuration.BlockDesign
import PaperLib.Combinatorics.Configuration.LeviGraph
import PaperLib.Combinatorics.Domination.EdgeDomination
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_14339.SymmetricMatching

/-!
# Divisible Semi-Biplanes from Elations in `PG(2, 2^h)`

Formalizes Case 1 of Section 6.3.2 of *Incidence-free sets and edge domination in incidence graphs*
(`arXiv:2211.14339v1`, `main.tex`, lines 1077–1132):

1. The canonical elation involution `(x₀, x₁, x₂) ↦ (x₀, x₁, x₂ + x₀)` on `PG(2, F)` in
   characteristic `2`, together with its coordinate model `(ElationPoint F, ElationBlock F)` and
   explicit incidence isomorphism `elationSBP_iso`.
2. Proof that the elation quotient is a divisible semi-biplane of order `(q ^ 2 / 2, q)`
   (`isDivisibleSemiBiplane_elationInvolution`).
3. Two-sided edge domination bounds for `q = 2 ^ h ≥ 128` (`7 ≤ h`):
   `q ^ 2 / 2 - q ^ 2 / (2 * (√q + 1)) ≤ γ_e(D) ≤ q ^ 2 / 2 - q * √q / 4` (if `q` is a square)
   and `q ^ 2 / 2 - q * √q / (4 * √2)` otherwise (`edgeDominationNumber_elationInvolution_bounds`,
   `edgeDominationNumber_elationInvolution_bounds_isSquare`).

## Main declarations

- **Elation involution and coordinate model**:
  `Papers.arxiv_2211_14339.elationInvolution`, `Papers.arxiv_2211_14339.elationPairSetoid`,
  `Papers.arxiv_2211_14339.ElationPoint`, `Papers.arxiv_2211_14339.ElationBlock`,
  `Papers.arxiv_2211_14339.elationSBP_iso`.
- **Divisible semi-biplane verification and edge domination bounds**:
  `Papers.arxiv_2211_14339.instIsDivisibleSemiBiplaneElation`,
  `Papers.arxiv_2211_14339.isDivisibleSemiBiplane_elationInvolution`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_elationInvolution_bounds`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_elationInvolution_bounds_isSquare`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_elationInvolution_bounds_galoisField_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 6.3.2 Case 1 (lines 1077–1132).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph

/-! ### Case 1: Elations in `PG(2, q)` (`q = 2 ^ h`) -/

section ElationSemiBiplane

private lemma char2_add_self {F : Type*} [Field F] [CharP F 2] (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero_iff F 2 2 |>.mpr dvd_rfl
  calc x + x = (2 : F) * x := (two_mul x).symm
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma char2_add_cancel_right {F : Type*} [Field F] [CharP F 2] (x y : F) :
    x + y + y = x := by rw [add_assoc, char2_add_self, add_zero]

private lemma char2_add_eq_zero_iff {F : Type*} [Field F] [CharP F 2] {x y : F} :
    x + y = 0 ↔ x = y :=
  ⟨fun h ↦ by have h' := congrArg (· + y) h; rwa [char2_add_cancel_right, zero_add] at h',
    fun h ↦ by rw [h, char2_add_self]⟩

private lemma char2_add_eq_one_iff {F : Type*} [Field F] [CharP F 2] {x y : F} :
    x + y = 1 ↔ x = y + 1 :=
  ⟨fun h ↦ by have h' := congrArg (· + y) h; rwa [char2_add_cancel_right, add_comm 1 y] at h',
    fun h ↦ by rw [h]; calc y + 1 + y = 1 + (y + y) := by ring
      _ = 1 := by rw [char2_add_self, add_zero]⟩

/-- Linear map `(x₀, x₁, x₂) ↦ (x₀, x₁, x₂ + x₀)` on `Fin 3 → F` defining the elation point
action. -/
def elationPointMap (F : Type*) [Field F] : (Fin 3 → F) →ₗ[F] (Fin 3 → F) where
  toFun v := ![v 0, v 1, v 2 + v 0]
  map_add' u v := by
    ext i; fin_cases i
    · simp
    · simp
    · simp; ring
  map_smul' c v := by
    ext i; fin_cases i
    · simp
    · simp
    · simp; ring

/-- Dual linear map `(b₀, b₁, b₂) ↦ (b₀ + b₂, b₁, b₂)` on `Fin 3 → F` defining the elation line
action. -/
def elationDualMap (F : Type*) [Field F] : (Fin 3 → F) →ₗ[F] (Fin 3 → F) where
  toFun b := ![b 0 + b 2, b 1, b 2]
  map_add' a b := by
    ext i; fin_cases i
    · simp; ring
    · simp
    · simp
  map_smul' c b := by
    ext i; fin_cases i
    · simp; ring
    · simp
    · simp

/-- Involution property of `elationPointMap F` in characteristic `2`. -/
lemma elationPointMap_invol {F : Type*} [Field F] [CharP F 2] (v : Fin 3 → F) :
    elationPointMap F (elationPointMap F v) = v := by
  ext i; fin_cases i <;> simp [elationPointMap, char2_add_cancel_right]

/-- Involution property of `elationDualMap F` in characteristic `2`. -/
lemma elationDualMap_invol {F : Type*} [Field F] [CharP F 2] (b : Fin 3 → F) :
    elationDualMap F (elationDualMap F b) = b := by
  ext i; fin_cases i <;> simp [elationDualMap, char2_add_cancel_right]

/-- Preservation of the bilinear dot pairing under `(elationPointMap F, elationDualMap F)` in
characteristic `2`. -/
lemma elation_dot {F : Type*} [Field F] [CharP F 2] (v b : Fin 3 → F) :
    (∑ i : Fin 3, elationPointMap F v i * elationDualMap F b i) =
      RingHom.id F (∑ i : Fin 3, v i * b i) := by
  simp only [RingHom.id_apply, Fin.sum_univ_three, elationPointMap, elationDualMap,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show v 0 * (b 0 + b 2) + v 1 * b 1 + (v 2 + v 0) * b 2 =
    v 0 * b 0 + v 1 * b 1 + v 2 * b 2 + (v 0 * b 2 + v 0 * b 2) by ring,
    char2_add_self, add_zero]

/-- The canonical elation involution `(x₀, x₁, x₂) ↦ (x₀, x₁, x₂ + x₀)` on `PG(2, F)` in
characteristic `2`. -/
noncomputable def elationInvolution (F : Type*) [Field F] [CharP F 2] :
    ProjPlaneInvolution F :=
  projPlaneInvolutionOfSemilinear (RingHom.id F) (elationPointMap F) (elationDualMap F)
    elationPointMap_invol elationDualMap_invol elation_dot

/-- Point action of `elationInvolution F` on homogeneous representatives. -/
@[simp]
lemma elationInvolution_pointMap_mk {F : Type*} [Field F] [CharP F 2]
    {v : Fin 3 → F} (hv : v ≠ 0) :
    (elationInvolution F).pointMap (Projectivization.mk F v hv) =
      Projectivization.mk F (elationPointMap F v)
        (map_zero (elationPointMap F) ▸
          (Function.Involutive.injective elationPointMap_invol).ne hv) :=
  rfl

/-- Line action of `elationInvolution F` on `lineOfPoint F (Projectivization.mk ...)`. -/
@[simp]
lemma elationInvolution_lineMap_lineOfPoint {F : Type*} [Field F] [CharP F 2]
    {b : Fin 3 → F} (hb : b ≠ 0) :
    (elationInvolution F).lineMap (lineOfPoint F (Projectivization.mk F b hb)) =
      lineOfPoint F (Projectivization.mk F (elationDualMap F b)
        (map_zero (elationDualMap F) ▸
          (Function.Involutive.injective elationDualMap_invol).ne hb)) :=
  projPlaneInvolutionOfSemilinear_lineMap_lineOfPoint _ _ _ _ _ _ hb

/-- Non-fixed points under `elationInvolution F` are those with nonzero `0`-th coordinate. -/
lemma elation_point_nonfixed_iff {F : Type*} [Field F] [CharP F 2]
    {v : Fin 3 → F} (hv : v ≠ 0) :
    (elationInvolution F).pointMap (Projectivization.mk F v hv) ≠ Projectivization.mk F v hv ↔
      v 0 ≠ 0 := by
  rw [elationInvolution_pointMap_mk, ne_eq, Projectivization.mk_eq_mk_iff F]
  constructor
  · intro hne hv0; apply hne; refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [elationPointMap, hv0]
  · intro hv0 ⟨c, hc⟩
    have hc0 : (c : F) * v 0 = v 0 := by
      simpa [elationPointMap, Units.smul_def, smul_eq_mul] using congrFun hc 0
    have hc1 : (c : F) = 1 := mul_right_cancel₀ hv0 (hc0.trans (one_mul (v 0)).symm)
    have hc2 : (c : F) * v 2 = v 2 + v 0 := by
      simpa [elationPointMap, Units.smul_def, smul_eq_mul] using congrFun hc 2
    rw [hc1, one_mul] at hc2
    have h := congrArg (v 2 + ·) hc2.symm
    rw [← add_assoc, char2_add_self, zero_add] at h; exact hv0 h

/-- Non-fixed lines under `elationInvolution F` are those with nonzero `2`-nd dual coordinate. -/
lemma elation_line_nonfixed_iff {F : Type*} [Field F] [CharP F 2]
    {b : Fin 3 → F} (hb : b ≠ 0) :
    (elationInvolution F).lineMap (lineOfPoint F (Projectivization.mk F b hb)) ≠
        lineOfPoint F (Projectivization.mk F b hb) ↔ b 2 ≠ 0 := by
  rw [elationInvolution_lineMap_lineOfPoint, ne_eq, (lineOfPoint F).injective.eq_iff,
    Projectivization.mk_eq_mk_iff F]
  constructor
  · intro hne hb2; apply hne; refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [elationDualMap, hb2]
  · intro hb2 ⟨c, hc⟩
    have hc2 : (c : F) * b 2 = b 2 := by
      simpa [elationDualMap, Units.smul_def, smul_eq_mul] using congrFun hc 2
    have hc1 : (c : F) = 1 := mul_right_cancel₀ hb2 (hc2.trans (one_mul (b 2)).symm)
    have hc0 : (c : F) * b 0 = b 0 + b 2 := by
      simpa [elationDualMap, Units.smul_def, smul_eq_mul] using congrFun hc 0
    rw [hc1, one_mul] at hc0
    have h := congrArg (b 0 + ·) hc0.symm
    rw [← add_assoc, char2_add_self, zero_add] at h; exact hb2 h

/-- Setoid on `F × F` identifying `(x₁, x₂)` with `(x₁, x₂ + 1)`. -/
def elationPairSetoid (F : Type*) [Field F] [CharP F 2] : Setoid (F × F) where
  r p q := q = p ∨ q = (p.1, p.2 + 1)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun {p q} h ↦ h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (Prod.ext
        (congrArg Prod.fst h).symm (by
          have h2 := congrArg Prod.snd h; dsimp at h2; rw [h2, char2_add_cancel_right]))
      trans := fun {p q r} hpq hqr ↦ by
        rcases hpq with rfl | hpq <;> rcases hqr with rfl | hqr
        · exact Or.inl rfl
        · exact Or.inr hqr
        · exact Or.inr hpq
        · exact Or.inl (by rw [hqr, hpq]; dsimp; rw [char2_add_cancel_right]) }

/-- Coordinate model of points of the elation semi-biplane over `F`: orbits
`{(x₁, x₂), (x₁, x₂ + 1)}` in `F × F`. -/
@[ext]
structure ElationPoint (F : Type*) [Field F] [CharP F 2] where
  /-- Underlying `elationPairSetoid F`-equivalence class in `F × F`. -/
  toQuot : Quotient (elationPairSetoid F)

/-- Coordinate model of blocks of the elation semi-biplane over `F`: orbits
`{(m, b), (m, b + 1)}` in `F × F`. -/
@[ext]
structure ElationBlock (F : Type*) [Field F] [CharP F 2] where
  /-- Underlying `elationPairSetoid F`-equivalence class in `F × F`. -/
  toQuot : Quotient (elationPairSetoid F)

/-- Finiteness of `ElationPoint F` when `F` is finite. -/
instance instFiniteElationPoint {F : Type*} [Field F] [CharP F 2] [Finite F] :
    Finite (ElationPoint F) :=
  Finite.of_surjective (fun p ↦ ⟨⟦p⟧⟩) fun ⟨q⟩ ↦
    Quotient.ind (motive := fun q ↦ ∃ p, (⟨⟦p⟧⟩ : ElationPoint F) = ⟨q⟩) (fun p ↦ ⟨p, rfl⟩) q

/-- Finiteness of `ElationBlock F` when `F` is finite. -/
instance instFiniteElationBlock {F : Type*} [Field F] [CharP F 2] [Finite F] :
    Finite (ElationBlock F) :=
  Finite.of_surjective (fun l ↦ ⟨⟦l⟧⟩) fun ⟨q⟩ ↦
    Quotient.ind (motive := fun q ↦ ∃ l, (⟨⟦l⟧⟩ : ElationBlock F) = ⟨q⟩) (fun l ↦ ⟨l, rfl⟩) q

/-- Classical `Fintype` instance on `ElationPoint F`. -/
noncomputable instance instFintypeElationPoint {F : Type*} [Field F] [CharP F 2] [Finite F] :
    Fintype (ElationPoint F) := Fintype.ofFinite _

/-- Classical `Fintype` instance on `ElationBlock F`. -/
noncomputable instance instFintypeElationBlock {F : Type*} [Field F] [CharP F 2] [Finite F] :
    Fintype (ElationBlock F) := Fintype.ofFinite _

/-- Classical `DecidableEq` instance on `ElationPoint F`. -/
noncomputable instance instDecidableEqElationPoint {F : Type*} [Field F] [CharP F 2] :
    DecidableEq (ElationPoint F) := Classical.decEq _

/-- Classical `DecidableEq` instance on `ElationBlock F`. -/
noncomputable instance instDecidableEqElationBlock {F : Type*} [Field F] [CharP F 2] :
    DecidableEq (ElationBlock F) := Classical.decEq _

/-- Point-block incidence in the elation coordinate model:
`[(x₁, x₂)] ∈ [(m, b)]` iff `x₂ + m * x₁ + b ∈ {0, 1}`. -/
instance instMembershipElation {F : Type*} [Field F] [CharP F 2] :
    Membership (ElationPoint F) (ElationBlock F) where
  mem l p := Quotient.liftOn₂ p.toQuot l.toQuot
    (fun p₀ l₀ ↦ p₀.2 + l₀.1 * p₀.1 + l₀.2 = 0 ∨ p₀.2 + l₀.1 * p₀.1 + l₀.2 = 1)
    (fun p₁ l₁ p₂ l₂ hp hl ↦ propext (by
      have step : ∀ z : F, (z + 1 = 0 ∨ z + 1 = 1) ↔ (z = 0 ∨ z = 1) := fun z ↦ by
        rw [char2_add_eq_zero_iff, char2_add_eq_one_iff, char2_add_self, or_comm]
      have h1 : (p₁.2 + l₁.1 * p₁.1 + l₁.2 = 0 ∨ p₁.2 + l₁.1 * p₁.1 + l₁.2 = 1) ↔
          (p₂.2 + l₁.1 * p₂.1 + l₁.2 = 0 ∨ p₂.2 + l₁.1 * p₂.1 + l₁.2 = 1) := by
        rcases hp with rfl | hp
        · rfl
        · rw [hp, show p₁.2 + 1 + l₁.1 * p₁.1 + l₁.2 = (p₁.2 + l₁.1 * p₁.1 + l₁.2) + 1 by ring,
            step]
      refine h1.trans ?_
      rcases hl with rfl | hl
      · rfl
      · rw [hl, show p₂.2 + l₁.1 * p₂.1 + (l₁.2 + 1) = (p₂.2 + l₁.1 * p₂.1 + l₁.2) + 1 by ring,
          step]))

/-- Classical decidability of incidence in the elation coordinate model. -/
noncomputable instance instDecidableMemElation {F : Type*} [Field F] [CharP F 2]
    (p : ElationPoint F) (l : ElationBlock F) : Decidable (p ∈ l) := Classical.propDecidable _

/-- Explicit incidence criterion for `ElationPoint F` and `ElationBlock F`. -/
@[simp]
lemma mem_elationBlock_mk_iff {F : Type*} [Field F] [CharP F 2] (x₁ x₂ m b : F) :
    (⟨⟦(x₁, x₂)⟧⟩ : ElationPoint F) ∈ (⟨⟦(m, b)⟧⟩ : ElationBlock F) ↔
      x₂ + m * x₁ + b = 0 ∨ x₂ + m * x₁ + b = 1 := Iff.rfl

/-- Explicit equivalence between the `PG(2, F)` elation point orbits and `ElationPoint F`. -/
noncomputable def elationPointEquiv (F : Type*) [Field F] [CharP F 2] :
    InvolutionOrbitPoint (elationInvolution F) ≃ ElationPoint F where
  toFun p := Quotient.liftOn p.toQuot
    (fun q ↦ (⟨⟦(q.1.rep 1 / q.1.rep 0, q.1.rep 2 / q.1.rep 0)⟧⟩ : ElationPoint F))
    (fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hrel ↦ by
      have hv₁ : q₁.rep 0 ≠ 0 := by
        rw [← elation_point_nonfixed_iff q₁.rep_ne_zero, Projectivization.mk_rep]; exact hq₁
      congr 1; apply Quotient.sound
      rcases hrel with h | h
      · have hmk : Projectivization.mk F q₂.rep q₂.rep_ne_zero =
            Projectivization.mk F q₁.rep q₁.rep_ne_zero := by
          simpa only [Projectivization.mk_rep] using h
        left; exact Prod.ext (proj_rep_div_eq hmk 0 1) (proj_rep_div_eq hmk 0 2)
      · have hne : elationPointMap F q₁.rep ≠ 0 :=
          map_zero (elationPointMap F) ▸
            (Function.Involutive.injective elationPointMap_invol).ne q₁.rep_ne_zero
        have hmk : Projectivization.mk F q₂.rep q₂.rep_ne_zero =
            Projectivization.mk F (elationPointMap F q₁.rep) hne := by
          rw [Projectivization.mk_rep]
          change q₂ = (elationInvolution F).pointMap q₁ at h
          rw [h]; nth_rw 1 [← Projectivization.mk_rep q₁]; rfl
        right; rw [proj_rep_div_eq hmk 0 1, proj_rep_div_eq hmk 0 2]
        simp only [elationPointMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, add_div, div_self hv₁])
  invFun p := Quotient.liftOn p.toQuot
    (fun q ↦ (⟨⟦⟨Projectivization.mk F ![1, q.1, q.2] (mk_fin3_0_ne_zero q.1 q.2),
      (elation_point_nonfixed_iff _).mpr (by simp)⟩⟧⟩ :
      InvolutionOrbitPoint (elationInvolution F)))
    (fun q₁ q₂ hrel ↦ by
      congr 1; apply Quotient.sound
      rcases hrel with rfl | h
      · exact Or.inl rfl
      · right; rw [h]
        change Projectivization.mk F ![1, q₁.1, q₁.2 + 1] _ =
          Projectivization.mk F (elationPointMap F ![1, q₁.1, q₁.2]) _
        congr 1)
  left_inv p := by
    obtain ⟨q⟩ := p; induction q using Quotient.ind with | _ r =>
    rcases r with ⟨r, hr⟩; induction r using Projectivization.ind with | h v hv =>
    have hv0 : v 0 ≠ 0 := (elation_point_nonfixed_iff hv).mp hr
    simp only [Quotient.liftOn_mk]
    refine InvolutionOrbitPoint.ext (Quotient.sound (Or.inl ?_))
    dsimp only; rw [proj_rep_div_mk hv 0 1, proj_rep_div_mk hv 0 2]
    exact (proj_mk_div_eq hv hv0 _ fun j ↦ by fin_cases j <;> simp [div_self hv0]).symm
  right_inv p := by
    obtain ⟨q⟩ := p; induction q using Quotient.ind with | _ r =>
    simp only [Quotient.liftOn_mk]
    rw [proj_rep_div_mk _ 0 1, proj_rep_div_mk _ 0 2]; simp

/-- Explicit equivalence between the `PG(2, F)` elation line orbits and `ElationBlock F`. -/
noncomputable def elationLineEquiv (F : Type*) [Field F] [CharP F 2] :
    InvolutionOrbitLine (elationInvolution F) ≃ ElationBlock F where
  toFun l := Quotient.liftOn l.toQuot
    (fun q ↦ let p₀ := (lineOfPoint F).symm q.1
      (⟨⟦(p₀.rep 1 / p₀.rep 2, p₀.rep 0 / p₀.rep 2)⟧⟩ : ElationBlock F))
    (fun ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ hrel ↦ by
      set q₁ := (lineOfPoint F).symm l₁; set q₂ := (lineOfPoint F).symm l₂
      have hl₁_eq : l₁ = lineOfPoint F q₁ := ((lineOfPoint F).apply_symm_apply l₁).symm
      have hl₂_eq : l₂ = lineOfPoint F q₂ := ((lineOfPoint F).apply_symm_apply l₂).symm
      have hb₁ : q₁.rep 2 ≠ 0 := by
        rw [← elation_line_nonfixed_iff q₁.rep_ne_zero, Projectivization.mk_rep, ← hl₁_eq]
        exact hl₁
      dsimp only; congr 1; apply Quotient.sound
      rcases hrel with h | h
      · have hmk : Projectivization.mk F q₂.rep q₂.rep_ne_zero =
            Projectivization.mk F q₁.rep q₁.rep_ne_zero := by
          rw [Projectivization.mk_rep, Projectivization.mk_rep]
          exact (lineOfPoint F).symm.congr_arg h
        left; exact Prod.ext (proj_rep_div_eq hmk 2 1) (proj_rep_div_eq hmk 2 0)
      · have hne : elationDualMap F q₁.rep ≠ 0 :=
          map_zero (elationDualMap F) ▸
            (Function.Involutive.injective elationDualMap_invol).ne q₁.rep_ne_zero
        have hmap : (elationInvolution F).lineMap l₁ =
            lineOfPoint F (Projectivization.mk F (elationDualMap F q₁.rep) hne) := by
          conv_lhs => rw [hl₁_eq, ← Projectivization.mk_rep q₁]
          exact elationInvolution_lineMap_lineOfPoint q₁.rep_ne_zero
        have hmk : Projectivization.mk F q₂.rep q₂.rep_ne_zero =
            Projectivization.mk F (elationDualMap F q₁.rep) hne := by
          rw [Projectivization.mk_rep]; apply (lineOfPoint F).injective
          rw [← hl₂_eq, ← hmap]; exact h
        right; rw [proj_rep_div_eq hmk 2 1, proj_rep_div_eq hmk 2 0]
        simp only [elationDualMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, add_div, div_self hb₁])
  invFun l := Quotient.liftOn l.toQuot
    (fun m ↦ (⟨⟦⟨lineOfPoint F (Projectivization.mk F ![m.2, m.1, 1]
        (mk_fin3_2_ne_zero m.2 m.1)),
      (elation_line_nonfixed_iff _).mpr (by simp)⟩⟧⟩ :
      InvolutionOrbitLine (elationInvolution F)))
    (fun m₁ m₂ hrel ↦ by
      congr 1; apply Quotient.sound
      rcases hrel with rfl | h
      · exact Or.inl rfl
      · right; rw [h]
        change lineOfPoint F (Projectivization.mk F ![m₁.2 + 1, m₁.1, 1] _) =
          (elationInvolution F).lineMap
            (lineOfPoint F (Projectivization.mk F ![m₁.2, m₁.1, 1] _))
        rw [elationInvolution_lineMap_lineOfPoint]
        congr 2)
  left_inv l := by
    obtain ⟨q⟩ := l; induction q using Quotient.ind with | _ r =>
    rcases r with ⟨r, hr⟩; obtain ⟨p, rfl⟩ := (lineOfPoint F).surjective r
    induction p using Projectivization.ind with | h b hb =>
    have hb2 : b 2 ≠ 0 := (elation_line_nonfixed_iff hb).mp hr
    simp only [Quotient.liftOn_mk]
    refine InvolutionOrbitLine.ext (Quotient.sound (Or.inl ?_))
    dsimp only
    rw [(lineOfPoint F).symm_apply_apply _, proj_rep_div_mk hb 2 1, proj_rep_div_mk hb 2 0]
    congr 1; exact (proj_mk_div_eq hb hb2 _ fun j ↦ by fin_cases j <;> simp [div_self hb2]).symm
  right_inv l := by
    obtain ⟨q⟩ := l; induction q using Quotient.ind with | _ m =>
    simp only [Quotient.liftOn_mk]
    rw [(lineOfPoint F).symm_apply_apply]
    rw [proj_rep_div_mk _ 2 1, proj_rep_div_mk _ 2 0]; simp

/-- Explicit incidence isomorphism between the `PG(2, F)` elation quotient and the coordinate
model `(ElationPoint F, ElationBlock F)`. -/
noncomputable def elationSBP_iso (F : Type*) [Field F] [CharP F 2] :
    Iso (InvolutionOrbitPoint (elationInvolution F))
        (InvolutionOrbitLine (elationInvolution F))
        (ElationPoint F) (ElationBlock F) where
  pointEquiv := elationPointEquiv F
  lineEquiv := elationLineEquiv F
  mem_iff' {p l} := by
    obtain ⟨p₀, rfl⟩ := (elationPointEquiv F).symm.surjective p
    obtain ⟨l₀, rfl⟩ := (elationLineEquiv F).symm.surjective l
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    obtain ⟨p₁⟩ := p₀; obtain ⟨l₁⟩ := l₀
    induction p₁ using Quotient.ind with | _ x =>
    induction l₁ using Quotient.ind with | _ m =>
    simp only [elationPointEquiv, elationLineEquiv, Equiv.coe_fn_symm_mk, Quotient.liftOn_mk,
      mem_involutionOrbitLine_mk_iff]
    rw [elationInvolution_pointMap_mk, mem_lineOfPoint_iff, mem_lineOfPoint_iff]
    simp only [Fin.sum_univ_three, elationPointMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, mul_one]
    have h1 : m.2 + x.1 * m.1 + x.2 = 0 ↔ x.2 + m.1 * x.1 + m.2 = 0 := by
      rw [show m.2 + x.1 * m.1 + x.2 = x.2 + m.1 * x.1 + m.2 by ring]
    have h2 : m.2 + x.1 * m.1 + (x.2 + 1) = 0 ↔ x.2 + m.1 * x.1 + m.2 = 1 := by
      rw [show m.2 + x.1 * m.1 + (x.2 + 1) = (x.2 + m.1 * x.1 + m.2) + 1 by ring,
        char2_add_eq_zero_iff]
    rw [h1, h2]; rfl

private lemma elation_pairLineCount_eq {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {x₁ x₂ y₁ y₂ : F} (hne : (⟨⟦(x₁, x₂)⟧⟩ : ElationPoint F) ≠ ⟨⟦(y₁, y₂)⟧⟩) :
    pairLineCount (ElationBlock F) ⟨⟦(x₁, x₂)⟧⟩ ⟨⟦(y₁, y₂)⟧⟩ =
      if x₁ = y₁ then 0 else 2 := by
  split_ifs with hx
  · subst hx
    have hdiff0 : x₂ + y₂ ≠ 0 := fun h ↦ hne (congrArg ElationPoint.mk (Quotient.sound (Or.inl
      (Prod.ext rfl (char2_add_eq_zero_iff.mp h).symm))))
    have hdiff1 : y₂ + x₂ ≠ 1 := fun h ↦ hne (congrArg ElationPoint.mk (Quotient.sound (Or.inr
      (Prod.ext rfl (char2_add_eq_one_iff.mp h)))))
    have hEmpty : IsEmpty {l : ElationBlock F //
        (⟨⟦(x₁, x₂)⟧⟩ : ElationPoint F) ∈ l ∧ (⟨⟦(x₁, y₂)⟧⟩ : ElationPoint F) ∈ l} := by
      refine ⟨fun ⟨⟨lq⟩, h1, h2⟩ ↦ ?_⟩
      induction lq using Quotient.ind with | _ mb =>
      obtain ⟨m, b⟩ := mb; rw [mem_elationBlock_mk_iff] at h1 h2
      have hsum : (x₂ + m * x₁ + b) + (y₂ + m * x₁ + b) = y₂ + x₂ := by
        rw [show (x₂ + m * x₁ + b) + (y₂ + m * x₁ + b) =
          (y₂ + x₂) + ((m * x₁ + b) + (m * x₁ + b)) by ring, char2_add_self, add_zero]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · apply hdiff0; rw [add_comm x₂ y₂, ← hsum, h1, h2, zero_add]
      · apply hdiff1; rw [← hsum, h1, h2, zero_add]
      · apply hdiff1; rw [← hsum, h1, h2, add_zero]
      · apply hdiff0; rw [add_comm x₂ y₂, ← hsum, h1, h2, char2_add_self]
    rw [pairLineCount_def]; exact Nat.card_eq_zero.mpr (Or.inl hEmpty)
  · have hxy : x₁ + y₁ ≠ 0 := fun h ↦ hx (char2_add_eq_zero_iff.mp h)
    let m₀ : F := (x₂ + y₂) / (x₁ + y₁)
    let m₁ : F := (x₂ + y₂ + 1) / (x₁ + y₁)
    have hm_ne : m₀ ≠ m₁ := fun h ↦ by
      have h' : x₂ + y₂ = x₂ + y₂ + 1 := by
        have := congrArg (· * (x₁ + y₁)) h; simp [m₀, m₁, div_mul_cancel₀ _ hxy] at this
      have h'' := congrArg (· + (x₂ + y₂)) h'
      simp only [char2_add_self, add_comm, ← add_assoc] at h''
      rw [zero_add] at h''; exact zero_ne_one h''
    let mkB : Bool → {l : ElationBlock F //
        (⟨⟦(x₁, x₂)⟧⟩ : ElationPoint F) ∈ l ∧ (⟨⟦(y₁, y₂)⟧⟩ : ElationPoint F) ∈ l}
      | false => ⟨⟨⟦(m₀, x₂ + m₀ * x₁)⟧⟩, by
          refine ⟨by rw [mem_elationBlock_mk_iff]; left; exact char2_add_self _, ?_⟩
          rw [mem_elationBlock_mk_iff]; left
          rw [show y₂ + m₀ * y₁ + (x₂ + m₀ * x₁) = (x₂ + y₂) + m₀ * (x₁ + y₁) by ring,
            div_mul_cancel₀ _ hxy, char2_add_self]⟩
      | true => ⟨⟨⟦(m₁, x₂ + m₁ * x₁)⟧⟩, by
          refine ⟨by rw [mem_elationBlock_mk_iff]; left; exact char2_add_self _, ?_⟩
          rw [mem_elationBlock_mk_iff]; right
          rw [show y₂ + m₁ * y₁ + (x₂ + m₁ * x₁) = (x₂ + y₂) + m₁ * (x₁ + y₁) by ring,
            div_mul_cancel₀ _ hxy, ← add_assoc, char2_add_self, zero_add]⟩
    let fstOf : ElationBlock F → F := fun l ↦
      Quotient.liftOn l.toQuot Prod.fst fun _ _ h ↦ h.elim (fun h ↦ h ▸ rfl) fun h ↦ by simp [h]
    have e : Bool ≃ {l : ElationBlock F //
        (⟨⟦(x₁, x₂)⟧⟩ : ElationPoint F) ∈ l ∧ (⟨⟦(y₁, y₂)⟧⟩ : ElationPoint F) ∈ l} :=
      { toFun := mkB
        invFun := fun l ↦ decide (fstOf l.1 = m₁)
        left_inv := fun b ↦ by cases b <;> simp [mkB, fstOf, hm_ne]
        right_inv := fun ⟨⟨lq⟩, h1, h2⟩ ↦ by
          induction lq using Quotient.ind with | _ mb =>
          rcases mb with ⟨m, b⟩; rw [mem_elationBlock_mk_iff] at h1 h2
          have hm_sol : m = m₀ ∨ m = m₁ := by
            have hsum : m * (x₁ + y₁) + (x₂ + y₂) = (x₂ + m * x₁ + b) + (y₂ + m * y₁ + b) := by
              rw [show (x₂ + m * x₁ + b) + (y₂ + m * y₁ + b) =
                m * (x₁ + y₁) + (x₂ + y₂) + (b + b) by ring, char2_add_self, add_zero]
            have h01 : m * (x₁ + y₁) = x₂ + y₂ ∨ m * (x₁ + y₁) = x₂ + y₂ + 1 := by
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · left; apply char2_add_eq_zero_iff.mp; rw [hsum, h1, h2, zero_add]
              · right; apply char2_add_eq_one_iff.mp; rw [hsum, h1, h2, zero_add]
              · right; apply char2_add_eq_one_iff.mp; rw [hsum, h1, h2, add_zero]
              · left; apply char2_add_eq_zero_iff.mp; rw [hsum, h1, h2, char2_add_self]
            exact h01.imp (fun hm ↦ (eq_div_iff hxy).mpr hm) (fun hm ↦ (eq_div_iff hxy).mpr hm)
          rcases hm_sol with rfl | rfl
          · simp only [fstOf, Quotient.liftOn_mk, hm_ne, decide_false, mkB]
            rw [show x₂ + m₀ * x₁ + b = b + (x₂ + m₀ * x₁) by ring] at h1
            ext : 2; apply Quotient.sound
            exact h1.imp (fun h ↦ Prod.ext rfl (char2_add_eq_zero_iff.mp h))
              (fun h ↦ Prod.ext rfl (char2_add_eq_one_iff.mp h))
          · simp only [fstOf, Quotient.liftOn_mk, decide_true, mkB]
            rw [show x₂ + m₁ * x₁ + b = b + (x₂ + m₁ * x₁) by ring] at h1
            ext : 2; apply Quotient.sound
            exact h1.imp (fun h ↦ Prod.ext rfl (char2_add_eq_zero_iff.mp h))
              (fun h ↦ Prod.ext rfl (char2_add_eq_one_iff.mp h)) }
    rw [pairLineCount_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The elation coordinate model `(ElationPoint F, ElationBlock F)` is a divisible semi-biplane
of order `(q ^ 2 / 2, q)` whenever `F` is a finite field of characteristic `2`. -/
instance instIsDivisibleSemiBiplaneElation (F : Type*) [Field F] [CharP F 2] [Fintype F] :
    IsDivisibleSemiBiplane (ElationPoint F) (ElationBlock F) (Fintype.card F ^ 2 / 2)
      (Fintype.card F) := by
  classical
  let fstP : ElationPoint F → F := fun p ↦
    Quotient.liftOn p.toQuot Prod.fst fun _ _ h ↦ h.elim (fun h ↦ h ▸ rfl) fun h ↦ by simp [h]
  have hcard : Nat.card (ElationPoint F) = Fintype.card F ^ 2 / 2 := by
    have he : ElationPoint F ≃ Quotient (elationPairSetoid F) :=
      ⟨ElationPoint.toQuot, ElationPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h2 := natCard_quotient_freeInvolution (elationPairSetoid F)
      (fun p : F × F ↦ (p.1, p.2 + 1))
      (fun p h ↦ (one_ne_zero : (1 : F) ≠ 0) (add_eq_left.mp (congrArg Prod.snd h)))
      (fun _ _ ↦ Iff.rfl)
    rw [← Nat.card_congr he, Nat.card_prod, Nat.card_eq_fintype_card (α := F), ← sq] at h2; omega
  have hlineEquiv : ∀ x₁ x₂ : F,
      F ≃ {l : ElationBlock F // (⟨⟦(x₁, x₂)⟧⟩ : ElationPoint F) ∈ l} := fun x₁ x₂ ↦
    { toFun := fun m ↦ ⟨⟨⟦(m, x₂ + m * x₁)⟧⟩, by
        rw [mem_elationBlock_mk_iff]; left; exact char2_add_self _⟩
      invFun := fun l ↦ Quotient.liftOn l.1.toQuot Prod.fst
        fun _ _ h ↦ h.elim (fun h ↦ h ▸ rfl) fun h ↦ by simp [h]
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨lq⟩, hl⟩ ↦ by
        induction lq using Quotient.ind with | _ mb =>
        rcases mb with ⟨m, b⟩; rw [mem_elationBlock_mk_iff] at hl
        rw [show x₂ + m * x₁ + b = b + (x₂ + m * x₁) by ring] at hl
        refine Subtype.ext (ElationBlock.ext (Quotient.sound ?_))
        dsimp only
        exact hl.imp (fun h ↦ Prod.ext rfl (char2_add_eq_zero_iff.mp h))
          (fun h ↦ Prod.ext rfl (char2_add_eq_one_iff.mp h)) }
  refine isDivisibleSemiBiplane_of_selfDual_proj
    (⟨fun p ↦ ⟨p.toQuot⟩, fun l ↦ ⟨l.toQuot⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      ElationPoint F ≃ ElationBlock F)
    (fun ⟨p₀⟩ ⟨q₀⟩ ↦ by
      induction p₀ using Quotient.ind with | _ u =>
      induction q₀ using Quotient.ind with | _ v =>
      change (u.2 + v.1 * u.1 + v.2 = 0 ∨ u.2 + v.1 * u.1 + v.2 = 1) ↔
        (v.2 + u.1 * v.1 + u.2 = 0 ∨ v.2 + u.1 * v.1 + u.2 = 1)
      rw [show u.2 + v.1 * u.1 + v.2 = v.2 + u.1 * v.1 + u.2 by ring])
    fstP Fintype.card_pos hcard (fun _ ↦ inferInstance) (fun ⟨q⟩ ↦ by
      induction q using Quotient.ind with | _ x =>
      rw [lineCount, ← Nat.card_congr (hlineEquiv x.1 x.2), Nat.card_eq_fintype_card])
    (fun _ ↦ inferInstance) (fun {p₁ p₂} hne ↦ by
      obtain ⟨q₁⟩ := p₁; obtain ⟨q₂⟩ := p₂
      induction q₁ using Quotient.ind with | _ u =>
      induction q₂ using Quotient.ind with | _ v =>
      exact elation_pairLineCount_eq hne)
    ⟨⟨⟦(0, 0)⟧⟩, ⟨⟦(1, 0)⟧⟩, zero_ne_one⟩

/-- The Hughes–Leonard–Wilson elation quotient of `PG(2, q)` (`CharP F 2`, `Fintype F`) is a
divisible semi-biplane of order `(q ^ 2 / 2, q)`. -/
theorem isDivisibleSemiBiplane_elationInvolution (F : Type*) [Field F] [CharP F 2] [Fintype F] :
    IsDivisibleSemiBiplane (InvolutionOrbitPoint (elationInvolution F))
      (InvolutionOrbitLine (elationInvolution F)) (Fintype.card F ^ 2 / 2) (Fintype.card F) :=
  (iso_isDivisibleSemiBiplane_iff (elationSBP_iso F)).mpr (instIsDivisibleSemiBiplaneElation F)

private lemma isSquare_two_pow_iff {h : ℕ} : IsSquare (2 ^ h) ↔ Even h :=
  ⟨fun ⟨m, hm⟩ ↦ by
      obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨m, hm⟩
      rw [← pow_add] at hm
      have heq := Nat.pow_right_injective (by decide : 1 < 2) hm
      exact ⟨k, by omega⟩,
    fun ⟨k, hk⟩ ↦ ⟨2 ^ k, by rw [hk, pow_add]⟩⟩

private lemma two_mul_dvd_two_pow_two_mul {h : ℕ} (hh : 1 ≤ h) :
    2 * 2 ^ (2 * h - 1) = (2 ^ h) ^ 2 := by
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * h), ← pow_mul, mul_comm h 2]

private lemma elation_deg_split {α : Type*} [Fintype α] [DecidableEq α] {q h xCard : ℕ}
    (S : Finset α) (P : α → Prop) [DecidablePred P]
    (htot : (Finset.univ.filter P).card = q)
    (hle : (Finset.univ.filter fun a ↦ a ∈ S ∧ P a).card ≤ 2 ^ (h / 2))
    (hq : 2 ^ (h / 2) ≤ q)
    (hcmp : 2 * (xCard : ℝ) / (q : ℝ) ≤ (q : ℝ) - (2 ^ (h / 2) : ℕ)) :
    2 * (xCard : ℝ) / (q : ℝ) ≤
      ((Finset.univ.filter fun a ↦ a ∉ S ∧ P a).card : ℝ) := by
  have hsplit : (Finset.univ.filter P).card =
      (Finset.univ.filter fun a ↦ a ∈ S ∧ P a).card +
        (Finset.univ.filter fun a ↦ a ∉ S ∧ P a).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · exact Finset.disjoint_left.mpr fun a h₁ h₂ ↦
        (Finset.mem_filter.mp h₂).2.1 (Finset.mem_filter.mp h₁).2.1
  have hge_r := (Nat.cast_le (α := ℝ)).mpr (show q - 2 ^ (h / 2) ≤
    (Finset.univ.filter fun a ↦ a ∉ S ∧ P a).card by omega)
  rw [Nat.cast_sub hq] at hge_r; exact hcmp.trans hge_r

/-- **Edge-domination bounds for elation semi-biplanes**: for a finite field `F` of even order
`q = 2 ^ h ≥ 128` (`7 ≤ h`), the edge domination number `γ_e(D)` of the `sbp(q ^ 2 / 2, q)`
arising from an elation in `PG(2, q)` satisfies
`q ^ 2 / 2 - q ^ 2 / (2 * (√q + 1)) ≤ γ_e(D) ≤ q ^ 2 / 2 - q * √q / 4` if `Even h`, and
`q ^ 2 / 2 - q * √q / (4 * √2)` otherwise. -/
theorem edgeDominationNumber_elationInvolution_bounds (F : Type*) [Field F] [CharP F 2]
    [Fintype F] {h : ℕ} (hh : 7 ≤ h) (hF : Fintype.card F = 2 ^ h) :
    let q : ℝ := (Fintype.card F : ℝ)
    let γ : ℝ := (edgeDominationNumber (InvolutionOrbitPoint (elationInvolution F))
      (InvolutionOrbitLine (elationInvolution F)) : ℝ)
    q ^ 2 / 2 - q ^ 2 / (2 * (Real.sqrt q + 1)) ≤ γ ∧
      γ ≤ if Even h then q ^ 2 / 2 - q * Real.sqrt q / 4
          else q ^ 2 / 2 - q * Real.sqrt q / (4 * Real.sqrt 2) := by
  classical
  dsimp only; set q : ℕ := Fintype.card F
  have hq_eq : q = 2 ^ h := hF
  have hv_eq : q ^ 2 / 2 = 2 ^ (2 * h - 1) := by
    rw [hq_eq, ← two_mul_dvd_two_pow_two_mul (by omega : 1 ≤ h), Nat.mul_div_right _ (by decide)]
  have hv_real : ((q ^ 2 / 2 : ℕ) : ℝ) = (q : ℝ) ^ 2 / 2 := by
    rw [hv_eq]
    have h2 : (2 : ℝ) * ((2 ^ (2 * h - 1) : ℕ) : ℝ) = (q : ℝ) ^ 2 := by
      exact_mod_cast (two_mul_dvd_two_pow_two_mul (by omega : 1 ≤ h)).trans
        (congrArg (· ^ 2) hq_eq.symm)
    linarith
  have hlower : (q : ℝ) ^ 2 / 2 - (q : ℝ) ^ 2 / (2 * (Real.sqrt (q : ℝ) + 1)) ≤
      (edgeDominationNumber (InvolutionOrbitPoint (elationInvolution F))
        (InvolutionOrbitLine (elationInvolution F)) : ℝ) := by
    have := isDivisibleSemiBiplane_elationInvolution F
    have hb := edgeDominationNumber_ge_of_isDivisibleSemiBiplane
      (P := InvolutionOrbitPoint (elationInvolution F))
      (L := InvolutionOrbitLine (elationInvolution F)) (v := q ^ 2 / 2) (k := q)
    rw [hv_real] at hb
    rwa [div_div] at hb
  refine ⟨hlower, ?_⟩
  rw [iso_edgeDominationNumber_eq (elationSBP_iso F)]
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hdim : Module.finrank (ZMod 2) F = h := finrank_zmod_of_fintypeCard_eq_prime_pow hF
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  let ω : F := (g : F)
  have hadj_top : Algebra.adjoin (ZMod 2) ({ω} : Set F) = ⊤ := by
    rw [eq_top_iff]; intro x _
    by_cases hx0 : x = 0
    · exact hx0 ▸ Subalgebra.zero_mem _
    · obtain ⟨k, hk⟩ := hg (Units.mk0 x hx0)
      dsimp only at hk
      have hmod : 0 ≤ k % (orderOf g : ℤ) :=
        Int.emod_nonneg k (Nat.cast_pos.mpr (orderOf_pos g)).ne'
      have hx_eq : x = ω ^ (k % (orderOf g : ℤ)).toNat := by
        have hpow : g ^ (k % (orderOf g : ℤ)).toNat = Units.mk0 x hx0 := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hmod, zpow_mod_orderOf, hk]
        simpa [ω] using (congrArg Units.val hpow).symm
      rw [hx_eq]; exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _
  let pb : PowerBasis (ZMod 2) F := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite (ZMod 2) ω)
    hadj_top
  let e : Module.Basis (Fin h) (ZMod 2) F :=
    pb.basis.reindex (finCongr (by rw [← pb.finrank, hdim]))
  have he_pow : ∀ i : Fin h, e i = ω ^ (i : ℕ) := fun i ↦ by
    simp only [e, Module.Basis.reindex_apply, PowerBasis.coe_basis, finCongr_symm,
      finCongr_apply, Fin.val_cast]
    dsimp only [pb]; rw [PowerBasis.ofAdjoinEqTop_gen]
  let i₀ : Fin h := ⟨0, by omega⟩
  let iLast : Fin h := ⟨h - 1, by omega⟩
  have hi_ne : i₀ ≠ iLast := fun h ↦ by
    have := congrArg Fin.val h; dsimp [i₀, iLast] at this; omega
  set f : ℕ := h / 2 - 1
  let Afun : (Fin (f + 1) → ZMod 2) → F := fun c ↦ ∑ j : Fin (f + 1), c j • e ⟨j.1, by omega⟩
  let Bfun : ZMod 2 → (Fin (h - 2) → ZMod 2) → F := fun t c ↦
    (∑ j : Fin (h - 2), c j • e ⟨j.1 + 1, by omega⟩) + t • e iLast
  have hrepr_sum : ∀ {m : ℕ} (idx : Fin m ↪ Fin h) (c : Fin m → ZMod 2) (i : Fin h),
      e.repr (∑ j : Fin m, c j • e (idx j)) i =
        if hj : ∃ j, idx j = i then c hj.choose else 0 := fun idx c i ↦ by
    simp only [map_sum, Finset.sum_apply', LinearEquiv.map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with hj
    · rw [Finset.sum_eq_single hj.choose]
      · simp [hj.choose_spec]
      · intro k _ hk
        have hne : idx k ≠ i := fun heq ↦ hk (idx.injective (heq.trans hj.choose_spec.symm))
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ⟨k, heq⟩ hj
  let idxA : Fin (f + 1) ↪ Fin h :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h' ↦ Fin.ext (by simpa using congrArg Fin.val h')⟩
  let idxB : Fin (h - 2) ↪ Fin h :=
    ⟨fun j ↦ ⟨j.1 + 1, by omega⟩, fun _ _ h' ↦ Fin.ext (by
      have := congrArg Fin.val h'; dsimp at this; omega)⟩
  have hAfun_inj : Function.Injective Afun := fun c₁ c₂ heq ↦ funext fun j ↦ by
    have h1 := congrArg (fun x ↦ e.repr x (idxA j)) heq
    have hj : ∃ k, idxA k = idxA j := ⟨j, rfl⟩
    dsimp only [Afun] at h1
    change (e.repr (∑ j : Fin (f + 1), c₁ j • e (idxA j))) (idxA j) =
      (e.repr (∑ j : Fin (f + 1), c₂ j • e (idxA j))) (idxA j) at h1
    rw [hrepr_sum idxA _ (idxA j), hrepr_sum idxA _ (idxA j)] at h1
    simp only [hj, ↓reduceDIte] at h1
    simpa [idxA.injective hj.choose_spec] using h1
  have hB_i0 : ∀ t c, e.repr (Bfun t c) i₀ = 0 := fun t c ↦ by
    have hn : ¬ ∃ j, idxB j = i₀ := fun ⟨j, hj⟩ ↦ by
      have hval : j.1 + 1 = 0 := congrArg Fin.val hj
      omega
    dsimp only [Bfun]
    rw [map_add, Finsupp.add_apply]
    change (e.repr (∑ j : Fin (h - 2), c j • e (idxB j))) i₀ + (e.repr (t • e iLast)) i₀ = 0
    rw [hrepr_sum idxB c i₀]
    simp [hn, hi_ne.symm]
  have hB_iLast : ∀ t c, e.repr (Bfun t c) iLast = t := fun t c ↦ by
    have hn : ¬ ∃ j, idxB j = iLast := fun ⟨j, hj⟩ ↦ by
      have hlt : j.1 < h - 2 := j.isLt
      have hval : j.1 + 1 = h - 1 := congrArg Fin.val hj
      omega
    dsimp only [Bfun]
    rw [map_add, Finsupp.add_apply]
    change (e.repr (∑ j : Fin (h - 2), c j • e (idxB j))) iLast +
      (e.repr (t • e iLast)) iLast = t
    rw [hrepr_sum idxB c iLast]
    simp [hn]
  have hBfun_inj : ∀ t, Function.Injective (Bfun t) := fun t c₁ c₂ heq ↦ funext fun j ↦ by
    have h1 := congrArg (fun x ↦ e.repr x (idxB j)) heq
    have hj : ∃ k, idxB k = idxB j := ⟨j, rfl⟩
    have hne : iLast ≠ idxB j := fun h' ↦ by
      have hlt : j.1 < h - 2 := j.isLt
      have hval : h - 1 = j.1 + 1 := congrArg Fin.val h'
      omega
    dsimp only [Bfun] at h1
    rw [map_add, Finsupp.add_apply, map_add, Finsupp.add_apply] at h1
    change (e.repr (∑ j : Fin (h - 2), c₁ j • e (idxB j))) (idxB j) +
        (e.repr (t • e iLast)) (idxB j) =
      (e.repr (∑ j : Fin (h - 2), c₂ j • e (idxB j))) (idxB j) +
        (e.repr (t • e iLast)) (idxB j) at h1
    rw [hrepr_sum idxB _ (idxB j), hrepr_sum idxB _ (idxB j)] at h1
    simp only [hj, ↓reduceDIte, LinearEquiv.map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, hne, ↓reduceIte,
      add_zero] at h1
    simpa [idxB.injective hj.choose_spec] using h1
  let A : Finset F := Finset.univ.image Afun
  let B₀ : Finset F := Finset.univ.image (Bfun 0)
  let B₁ : Finset F := Finset.univ.image (Bfun 1)
  have hA_card : A.card = 2 ^ (h / 2) := by
    rw [Finset.card_image_of_injective _ hAfun_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, show f + 1 = h / 2 by omega]
  have hB₀_card : B₀.card = 2 ^ (h - 2) := by
    rw [Finset.card_image_of_injective _ (hBfun_inj 0), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hB₁_card : B₁.card = 2 ^ (h - 2) := by
    rw [Finset.card_image_of_injective _ (hBfun_inj 1), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hmul_zero : ∀ m ∈ A, ∀ x ∈ A, e.repr (m * x) iLast = 0 := fun m hm x hx ↦ by
    obtain ⟨cm, -, rfl⟩ := Finset.mem_image.mp hm; obtain ⟨cx, -, rfl⟩ := Finset.mem_image.mp hx
    have hprod : Afun cm * Afun cx = ∑ i : Fin (f + 1), ∑ j : Fin (f + 1),
        (cm i * cx j) • e ⟨i.1 + j.1, by omega⟩ := by
      dsimp only [Afun]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [he_pow, he_pow, he_pow, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul,
        pow_add]; ring
    rw [hprod]
    simp only [map_sum, Finset.sum_apply', LinearEquiv.map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (⟨i.1 + j.1, by omega⟩ : Fin h) ≠ iLast := fun h ↦ by
      have := congrArg Fin.val h; dsimp [iLast] at this; omega
    simp [hne]
  have hrepr_one : ∀ i : Fin h, e.repr (1 : F) i = if i = i₀ then 1 else 0 := fun i ↦ by
    have h1 : (1 : F) = (1 : ZMod 2) • e i₀ := by rw [he_pow]; simp [i₀]
    rw [h1, LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply]
    by_cases hi : i = i₀ <;> simp [hi, eq_comm]
  let mkPt : F × F → ElationPoint F := fun p ↦ ⟨⟦p⟧⟩
  let mkBl : F × F → ElationBlock F := fun l ↦ ⟨⟦l⟧⟩
  have hadd_one_ne : ∀ t : ZMod 2, ∀ x ∈ Finset.univ.image (Bfun t),
      ∀ y ∈ Finset.univ.image (Bfun t), y ≠ x + 1 := fun t x hx y hy h2 ↦ by
    obtain ⟨cx, -, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨cy, -, rfl⟩ := Finset.mem_image.mp hy
    have h0 := congrArg (fun z ↦ e.repr z i₀) h2
    rw [hB_i0 t cy, map_add, Finsupp.add_apply, hB_i0 t cx, hrepr_one i₀] at h0
    simp only [↓reduceIte, zero_add] at h0; exact absurd h0.symm (by decide : (1 : ZMod 2) ≠ 0)
  have hmkPt_inj : Set.InjOn mkPt ((A ×ˢ B₀ : Finset (F × F)) : Set (F × F)) := by
    rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy heq
    have hx' := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_product.mp (Finset.mem_coe.mp hy)
    rcases Quotient.exact (ElationPoint.ext_iff.mp heq) with h | h
    · exact h.symm
    · exact absurd (congrArg Prod.snd h) (hadd_one_ne 0 x₂ hx'.2 y₂ hy'.2)
  have hmkBl_inj : Set.InjOn mkBl ((A ×ˢ B₁ : Finset (F × F)) : Set (F × F)) := by
    rintro ⟨m₁, b₁⟩ hx ⟨m₂, b₂⟩ hy heq
    have hx' := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_product.mp (Finset.mem_coe.mp hy)
    rcases Quotient.exact (ElationBlock.ext_iff.mp heq) with h | h
    · exact h.symm
    · exact absurd (congrArg Prod.snd h) (hadd_one_ne 1 b₁ hx'.2 b₂ hy'.2)
  let X : Finset (ElationPoint F) := (A ×ˢ B₀).image mkPt
  let Y : Finset (ElationBlock F) := (A ×ˢ B₁).image mkBl
  have hX_card : X.card = 2 ^ (h / 2) * 2 ^ (h - 2) := by
    rw [Finset.card_image_of_injOn hmkPt_inj, Finset.card_product, hA_card, hB₀_card]
  have hY_card : Y.card = 2 ^ (h / 2) * 2 ^ (h - 2) := by
    rw [Finset.card_image_of_injOn hmkBl_inj, Finset.card_product, hA_card, hB₁_card]
  have hXY : IsEquinumerousIncidenceFree X Y := by
    refine ⟨fun p hp l hl hmem ↦ ?_, hX_card.trans hY_card.symm⟩
    obtain ⟨⟨x₁, x₂⟩, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨⟨m, b⟩, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hl)
    have hx' := Finset.mem_product.mp hx; have hm' := Finset.mem_product.mp hm
    obtain ⟨cx, -, hx2⟩ := Finset.mem_image.mp hx'.2
    obtain ⟨cb, -, hb⟩ := Finset.mem_image.mp hm'.2
    dsimp only at hx2 hb
    have hsum : e.repr (x₂ + m * x₁ + b) iLast = 1 := by
      rw [map_add, Finsupp.add_apply, map_add, Finsupp.add_apply,
        hmul_zero m hm'.1 x₁ hx'.1, ← hx2, ← hb, hB_iLast 0 cx, hB_iLast 1 cb]
      simp
    have h1_last : e.repr (1 : F) iLast = 0 := by
      rw [hrepr_one, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi_ne]
    rw [mem_elationBlock_mk_iff] at hmem
    rcases hmem with h0 | h1
    · rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hsum
      exact absurd hsum (by decide : (0 : ZMod 2) ≠ 1)
    · rw [h1, h1_last] at hsum; exact absurd hsum (by decide : (0 : ZMod 2) ≠ 1)
  let fstB : ElationBlock F → F := fun l ↦
    Quotient.liftOn l.toQuot Prod.fst fun _ _ h ↦ h.elim (fun h ↦ h ▸ rfl) fun h ↦ by simp [h]
  let fstP : ElationPoint F → F := fun p ↦
    Quotient.liftOn p.toQuot Prod.fst fun _ _ h ↦ h.elim (fun h ↦ h ▸ rfl) fun h ↦ by simp [h]
  have h4_r : (4 : ℝ) * ((2 ^ (h - 2) : ℕ) : ℝ) = (q : ℝ) := by
    exact_mod_cast (show 4 * 2 ^ (h - 2) = q by
      rw [hq_eq, show 4 = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_cancel' (by omega : 2 ≤ h)])
  have hX_eq_r : (X.card : ℝ) = ((2 ^ (h / 2) : ℕ) : ℝ) * ((q : ℝ) / 4) := by
    rw [hX_card, Nat.cast_mul, show ((2 ^ (h - 2) : ℕ) : ℝ) = (q : ℝ) / 4 by linarith [h4_r]]
  have hqpos_nat : 0 < q := hq_eq ▸ pow_pos (by decide : 0 < 2) h
  have hsub_le : 2 ^ (h / 2) ≤ q := hq_eq ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hdeg_cmp : 2 * (X.card : ℝ) / (q : ℝ) ≤ (q : ℝ) - (2 ^ (h / 2) : ℕ) := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos_nat
    have h3 : 3 * 2 ^ (h / 2) ≤ 2 * q := by
      rw [hq_eq]
      calc 3 * 2 ^ (h / 2) ≤ 2 ^ 2 * 2 ^ (h / 2) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ (h / 2 + 2) := by rw [← pow_add, add_comm]
        _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        _ = 2 * 2 ^ h := by rw [pow_succ']
    have h3r : 3 * ((2 ^ (h / 2) : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast h3
    rw [div_le_iff₀ hqpos, hX_eq_r]; nlinarith
  have hdegP : ∀ p ∉ X, 2 * (X.card : ℝ) / (q : ℝ) ≤
      ((Finset.univ.filter fun l : ElationBlock F ↦ l ∉ Y ∧ p ∈ l).card : ℝ) := fun ⟨pq⟩ _ ↦ by
    induction pq using Quotient.ind with | _ x =>
    have hinj : Set.InjOn fstB ((Finset.univ.filter fun l : ElationBlock F ↦
        l ∈ Y ∧ (⟨⟦x⟧⟩ : ElationPoint F) ∈ l) : Set (ElationBlock F)) := by
      rintro ⟨lq₁⟩ h₁ ⟨lq₂⟩ h₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2.2
      induction lq₁ using Quotient.ind with | _ mb₁ =>
      induction lq₂ using Quotient.ind with | _ mb₂ =>
      change mb₁.1 = mb₂.1 at heq; rw [mem_elationBlock_mk_iff] at h1 h2
      have norm : ∀ mb : F × F, (x.2 + mb.1 * x.1 + mb.2 = 0 ∨ x.2 + mb.1 * x.1 + mb.2 = 1) →
          (⟨⟦mb⟧⟩ : ElationBlock F) = ⟨⟦(mb.1, x.2 + mb.1 * x.1)⟧⟩ := fun mb h ↦ by
        congr 1; apply Quotient.sound
        exact h.imp (fun h' ↦ Prod.ext rfl (char2_add_eq_zero_iff.mp h'))
          (fun h' ↦ Prod.ext rfl (char2_add_eq_one_iff.mp h'))
      rw [norm mb₁ h1, norm mb₂ h2, heq]
    have hsub : (Finset.univ.filter fun l : ElationBlock F ↦
        l ∈ Y ∧ (⟨⟦x⟧⟩ : ElationPoint F) ∈ l).image fstB ⊆ A := fun m hm ↦ by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨⟨m', b'⟩, hm', rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).2.1
      exact (Finset.mem_product.mp hm').1
    refine elation_deg_split Y (fun l ↦ (⟨⟦x⟧⟩ : ElationPoint F) ∈ l) ?_ ?_ hsub_le hdeg_cmp
    · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount]
      exact (IsIncidenceType.isTactical (P := ElationPoint F) (L := ElationBlock F)
        (v := q ^ 2 / 2) (b := q ^ 2 / 2) (k := q) (r := q) (lam := 2)).lineCount_eq _
    · rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card hsub).trans_eq hA_card
  have hdegL : ∀ l ∉ Y, 2 * (X.card : ℝ) / (q : ℝ) ≤
      ((Finset.univ.filter fun p : ElationPoint F ↦ p ∉ X ∧ p ∈ l).card : ℝ) := fun ⟨lq⟩ _ ↦ by
    induction lq using Quotient.ind with | _ mb =>
    have hinj : Set.InjOn fstP ((Finset.univ.filter fun p : ElationPoint F ↦
        p ∈ X ∧ p ∈ (⟨⟦mb⟧⟩ : ElationBlock F)) : Set (ElationPoint F)) := by
      rintro ⟨pq₁⟩ h₁ ⟨pq₂⟩ h₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2.2
      induction pq₁ using Quotient.ind with | _ x₁ =>
      induction pq₂ using Quotient.ind with | _ x₂ =>
      change x₁.1 = x₂.1 at heq; rw [mem_elationBlock_mk_iff] at h1 h2
      have norm : ∀ x : F × F, (x.2 + mb.1 * x.1 + mb.2 = 0 ∨ x.2 + mb.1 * x.1 + mb.2 = 1) →
          (⟨⟦x⟧⟩ : ElationPoint F) = ⟨⟦(x.1, mb.1 * x.1 + mb.2)⟧⟩ := fun x h ↦ by
        congr 1; apply Quotient.sound
        rcases h with h | h
        · left; refine Prod.ext rfl (char2_add_eq_zero_iff.mp ?_)
          rw [show mb.1 * x.1 + mb.2 + x.2 = x.2 + mb.1 * x.1 + mb.2 by ring]; exact h
        · right; refine Prod.ext rfl (char2_add_eq_one_iff.mp ?_)
          rw [show mb.1 * x.1 + mb.2 + x.2 = x.2 + mb.1 * x.1 + mb.2 by ring]; exact h
      rw [norm x₁ h1, norm x₂ h2, heq]
    have hsub : (Finset.univ.filter fun p : ElationPoint F ↦
        p ∈ X ∧ p ∈ (⟨⟦mb⟧⟩ : ElationBlock F)).image fstP ⊆ A := fun x₁ hx ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨x₁', x₂'⟩, hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).2.1
      exact (Finset.mem_product.mp hx').1
    refine elation_deg_split X (fun p ↦ p ∈ (⟨⟦mb⟧⟩ : ElationBlock F)) ?_ ?_ hsub_le hdeg_cmp
    · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← pointCount]
      exact (IsIncidenceType.isTactical (P := ElationPoint F) (L := ElationBlock F)
        (v := q ^ 2 / 2) (b := q ^ 2 / 2) (k := q) (r := q) (lam := 2)).pointCount_eq _
    · rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card hsub).trans_eq hA_card
  have h128 : 128 ≤ q := hq_eq ▸ le_trans (by decide : 128 ≤ 2 ^ 7)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  have hv_le : ((q ^ 2 / 2 : ℕ) : ℝ) ≤ 9 / 5 * ((q : ℝ) ^ 2 / (2 : ℕ)) := by
    rw [hv_real]; norm_num; linarith [sq_nonneg (q : ℝ)]
  have hX_le : (X.card : ℝ) ≤ (q : ℝ) ^ 2 / (10 * (2 : ℕ)) := by
    have hnat : X.card * 20 ≤ q ^ 2 := by
      rw [hX_card, hq_eq, ← pow_mul, mul_comm h 2]
      calc 2 ^ (h / 2) * 2 ^ (h - 2) * 20
          ≤ 2 ^ (h / 2) * 2 ^ (h - 2) * 2 ^ 5 := Nat.mul_le_mul_left _ (by decide)
        _ = 2 ^ (h / 2 + (h - 2) + 5) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hreal : (X.card : ℝ) * 20 ≤ (q : ℝ) ^ 2 := by exact_mod_cast hnat
    norm_num; linarith
  have hsis_le := edgeDominationNumber_le_card_sub_of_sis
    (P := ElationPoint F) (L := ElationBlock F) (v := q ^ 2 / 2) (k := q) (lam := 2)
    hv_le (by omega) hXY hX_le hdegP hdegL
  have hX_le_v : X.card ≤ q ^ 2 / 2 := by
    rw [hX_card, hv_eq, ← pow_add]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hle_real : (edgeDominationNumber (ElationPoint F) (ElationBlock F) : ℝ) ≤
      (q : ℝ) ^ 2 / 2 - (X.card : ℝ) := by
    have hcast : ((q ^ 2 / 2 - X.card : ℕ) : ℝ) = (q : ℝ) ^ 2 / 2 - (X.card : ℝ) := by
      rw [Nat.cast_sub hX_le_v, hv_real]
    rw [← hcast]; exact Nat.cast_le.mpr hsis_le
  refine hle_real.trans_eq ?_
  split_ifs with heven
  · obtain ⟨t, ht⟩ := heven; have hdiv2 : h / 2 = t := by omega
    have hsqrt_q : Real.sqrt (q : ℝ) = (2 : ℝ) ^ t := by
      rw [show (q : ℝ) = ((2 : ℝ) ^ t) ^ 2 by rw [hq_eq, ht]; push_cast; ring,
        Real.sqrt_sq (by positivity)]
    rw [hX_eq_r, hdiv2]; push_cast; rw [hsqrt_q]; ring
  · obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp heven; have hdiv2 : h / 2 = t := by omega
    have hsqrt_q : Real.sqrt (q : ℝ) = (2 : ℝ) ^ t * Real.sqrt 2 := by
      rw [show (q : ℝ) = ((2 : ℝ) ^ t) ^ 2 * 2 by rw [hq_eq, ht]; push_cast; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hX_eq_r, hdiv2]; push_cast; rw [hsqrt_q]; field_simp [hsqrt2_ne]

/-- Square-condition reformulation of `edgeDominationNumber_elationInvolution_bounds`, matching
the `IsSquare q` branch condition in the paper. -/
theorem edgeDominationNumber_elationInvolution_bounds_isSquare (F : Type*) [Field F] [CharP F 2]
    [Fintype F] {h : ℕ} (hh : 7 ≤ h) (hF : Fintype.card F = 2 ^ h) :
    let q : ℝ := (Fintype.card F : ℝ)
    let γ : ℝ := (edgeDominationNumber (InvolutionOrbitPoint (elationInvolution F))
      (InvolutionOrbitLine (elationInvolution F)) : ℝ)
    q ^ 2 / 2 - q ^ 2 / (2 * (Real.sqrt q + 1)) ≤ γ ∧
      γ ≤ if IsSquare (Fintype.card F) then q ^ 2 / 2 - q * Real.sqrt q / 4
          else q ^ 2 / 2 - q * Real.sqrt q / (4 * Real.sqrt 2) := by
  have hb := edgeDominationNumber_elationInvolution_bounds F hh hF
  dsimp only at hb ⊢
  have hsq : IsSquare (Fintype.card F) ↔ Even h := by rw [hF]; exact isSquare_two_pow_iff
  simpa only [hsq] using hb

/-- Concrete non-vacuity witness for `edgeDominationNumber_elationInvolution_bounds_isSquare`
on `GaloisField 2 7` (`h = 7`, non-square) and `GaloisField 2 8` (`h = 8`, square). -/
theorem edgeDominationNumber_elationInvolution_bounds_galoisField_witness :
    (let q₇ : ℝ := (2 : ℝ) ^ 7
     let γ₇ : ℝ := (edgeDominationNumber
       (InvolutionOrbitPoint (elationInvolution (GaloisField 2 7)))
       (InvolutionOrbitLine (elationInvolution (GaloisField 2 7))) : ℝ)
     q₇ ^ 2 / 2 - q₇ ^ 2 / (2 * (Real.sqrt q₇ + 1)) ≤ γ₇ ∧
       γ₇ ≤ q₇ ^ 2 / 2 - q₇ * Real.sqrt q₇ / (4 * Real.sqrt 2)) ∧
    (let q₈ : ℝ := (2 : ℝ) ^ 8
     let γ₈ : ℝ := (edgeDominationNumber
       (InvolutionOrbitPoint (elationInvolution (GaloisField 2 8)))
       (InvolutionOrbitLine (elationInvolution (GaloisField 2 8))) : ℝ)
     q₈ ^ 2 / 2 - q₈ ^ 2 / (2 * (Real.sqrt q₈ + 1)) ≤ γ₈ ∧
       γ₈ ≤ q₈ ^ 2 / 2 - q₈ * Real.sqrt q₈ / 4) := by
  let := Fintype.ofFinite (GaloisField 2 7)
  let := Fintype.ofFinite (GaloisField 2 8)
  have h7 : Fintype.card (GaloisField 2 7) = 2 ^ 7 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 7 (by decide)]
  have h8 : Fintype.card (GaloisField 2 8) = 2 ^ 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
  have hb7 := edgeDominationNumber_elationInvolution_bounds_isSquare
    (GaloisField 2 7) (by decide : 7 ≤ 7) h7
  have hb8 := edgeDominationNumber_elationInvolution_bounds_isSquare
    (GaloisField 2 8) (by decide : 7 ≤ 8) h8
  have hnsq7 : ¬ IsSquare (2 ^ 7) := by rw [isSquare_two_pow_iff]; decide
  have hsq8 : IsSquare (2 ^ 8) := by rw [isSquare_two_pow_iff]; decide
  dsimp only at hb7 hb8 ⊢
  rw [h7, ite_eq_right_iff.mpr fun h ↦ absurd h hnsq7] at hb7
  rw [h8, ite_eq_left_iff.mpr fun h ↦ absurd hsq8 h] at hb8
  norm_num at hb7 hb8 ⊢
  exact ⟨hb7, hb8⟩

end ElationSemiBiplane

end Papers.arxiv_2211_14339

end
