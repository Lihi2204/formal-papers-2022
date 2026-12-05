module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Non-Geometric
   Cospectral Mates of Line Graphs with a Linear Representation", arXiv:2204.09355,
   https://arxiv.org/abs/2204.09355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09355.PropSwitching
public import PaperLib.Combinatorics.FiniteFieldIncidence.DennistonArc
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Denniston Maximal Arcs, Generalized Quadrangles, and Non-Geometric SRGs (`cor:srg_appl`)

Formalization of the Section 1 Denniston arc application, `m = 1` generalized quadrangle
specialization, and main strongly regular graph non-geometricity corollary (`cor:srg_appl` and the
abstract `pointGraph` statement) of Ferdinand Ihringer, *"Non-Geometric Cospectral Mates of Line
Graphs with a Linear Representation"* (`arXiv:2204.09355`), proved under standard Lean axioms:

1. **Projective Denniston arc `dennistonProjSet`**: over any finite field `F` of characteristic `2`
   with `Algebra.trace (ZMod 2) F θ = 1` and `ZMod 2`-subspace `A ≤ F`, projecting
   `FiniteFieldIncidence.dennistonLift θ A` into `ℙ F (Fin 3 → F)` yields a set of size
   `(2 ^ h + 1) * (2 ^ m - 1) + 1` (for `finrank (ZMod 2) F = h`, `finrank (ZMod 2) A = m`; a
   maximal arc when `0 < m < h`), meeting every projective line in `0` or `Nat.card A` points.
2. **Partial geometry `T_2^*(dennistonProjSet θ A)` and `m = 1` generalized quadrangle**: for every
   anti-flag `(p, L)`, the lines connecting `p` to `L` match the secant intersection of
   `dennistonProjSet θ A` with a projective line through `L.directionPoint`, yielding
   `IsPartialGeometry (Fin 3 → F) (TStarLine (dennistonProjSet θ A)) (2 ^ h - 1)
   ((2 ^ h + 1) * (2 ^ m - 1)) (2 ^ m - 1)`. At `m = 1` (`h ≥ 2`), this specializes to a thick
   generalized quadrangle (`Configuration.IsGeneralizedQuadrangle`) of order `(2 ^ h - 1,
   2 ^ h + 1)`.
3. **Coordinate switching witness and Corollary `cor:srg_appl`**: over `F = GaloisField 2 h`
   (`h ≥ 2`, `0 < m < h`), constructing `θ` of trace `1`, `A` of dimension `m`, and explicit secant
   line `K_line = {v | v 1 = 0}` with external points `Q₁ = [![0, t, 1]]`, `Q₂ = [![t, t, 1]]`
   applies `propSwitching_dim_three` to produce a strongly regular graph `Γ'` with parameters
   `(2 ^ (2 * h) * (2 ^ (m + h) + 2 ^ m - 2 ^ h), 2 ^ h * (2 ^ h + 1) * (2 ^ m - 1),
   2 ^ h * (2 ^ (m + 1) - 3), 2 ^ h * (2 ^ m - 1))` that is not isomorphic to the line graph of
   any incomplete `(s', (2 ^ h + 1) * (2 ^ m - 1), α')`-geometry (in particular, not the line graph
   of a partial geometry of order `(2 ^ h - 1, (2 ^ h + 1) * (2 ^ m - 1), 2 ^ m - 1)` and not the
   point graph of a partial geometry of order `((2 ^ h + 1) * (2 ^ m - 1), 2 ^ h - 1, 2 ^ m - 1)`).

## Main declarations

- `Papers.«arxiv-2204.09355».dennistonProjSet`,
  `Papers.«arxiv-2204.09355».natCard_dennistonProjSet_eq`,
  `Papers.«arxiv-2204.09355».natCard_projLine_inter_dennistonProjSet`.
- `Papers.«arxiv-2204.09355».isPartialGeometry_dennistonProjSet`,
  `Papers.«arxiv-2204.09355».IsPartialGeometry.toIsGeneralizedQuadrangle`,
  `Papers.«arxiv-2204.09355».isGeneralizedQuadrangle_dennistonProjSet`.
- `Papers.«arxiv-2204.09355».cor_srg_appl_incomplete`,
  `Papers.«arxiv-2204.09355».cor_srg_appl`,
  `Papers.«arxiv-2204.09355».abstract_non_geometric_pointGraph`,
  `Papers.«arxiv-2204.09355».exists_denniston_partialGeometry`,
  `Papers.«arxiv-2204.09355».exists_denniston_generalizedQuadrangle`,
  `Papers.«arxiv-2204.09355».gq35_non_geometric_witness`.

## Source correspondence

Corresponds to `main.tex`, Abstract (lines 74–81) and Section 1
(lines 109–114 and Corollary `cor:srg_appl`, lines 165–181).

## Formalization notes

In `main.tex`, line 179 states that a line of `PG(2, q)` intersects a complete arc of size
`(2 ^ h + 1) * (2 ^ m - 1)` in `0` or `2 ^ m` points, omitting the `+ 1` from the arc size
`(2 ^ h + 1) * (2 ^ m - 1) + 1` given at line 110; the true cardinality
`(2 ^ h + 1) * (2 ^ m - 1) + 1` is formalized here in `natCard_dennistonProjSet_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2204_09355

open scoped LinearAlgebra.Projectivization

universe u v w

/-! ### 1. Projective Denniston Maximal Arcs and Intersection Dichotomy -/

section ProjectiveDennistonArc

variable {F : Type*} [Field F]

/-- The projective Denniston point set `dennistonProjSet θ A ⊆ ℙ F (Fin 3 → F)` obtained by
projectivizing `FiniteFieldIncidence.dennistonLift θ A`. -/
def dennistonProjSet [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F) :
    Set (ℙ F (Fin 3 → F)) :=
  { Q : ℙ F (Fin 3 → F) | ∃ v ∈ FiniteFieldIncidence.dennistonLift θ A,
    ∃ hv : v ≠ 0, Projectivization.mk F v hv = Q }

/-- Definitional unfolding of `dennistonProjSet`. -/
theorem dennistonProjSet_def [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F) :
    dennistonProjSet θ A =
      { Q : ℙ F (Fin 3 → F) | ∃ v ∈ FiniteFieldIncidence.dennistonLift θ A,
        ∃ hv : v ≠ 0, Projectivization.mk F v hv = Q } := rfl

/-- Characterization of projective membership `Projectivization.mk F w hw ∈ dennistonProjSet θ A`.
-/
@[simp, grind =]
theorem mk_mem_dennistonProjSet_iff [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F)
    {w : Fin 3 → F} (hw : w ≠ 0) :
    Projectivization.mk F w hw ∈ dennistonProjSet θ A ↔
      w 2 ≠ 0 ∧ (w 2)⁻¹ • w ∈ FiniteFieldIncidence.dennistonLift θ A := by
  constructor
  · rintro ⟨v, hvL, hv0, hmk⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F v w hv0 hw).mp hmk
    have ha2 : (a : F) * w 2 = 1 := by
      have h2 := congrFun ha 2
      simpa [Units.smul_def, hvL.1] using h2
    have hw2 : w 2 ≠ 0 := fun h ↦ by simp [h] at ha2
    have hainv : (a : F) = (w 2)⁻¹ := eq_inv_of_mul_eq_one_left ha2
    refine ⟨hw2, ?_⟩
    rwa [← hainv, ← Units.smul_def, ha]
  · rintro ⟨hw2, hmem⟩
    have hsm0 : (w 2)⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero hw2) hw
    refine ⟨(w 2)⁻¹ • w, hmem, hsm0, ?_⟩
    exact (Projectivization.mk_eq_mk_iff F ((w 2)⁻¹ • w) w hsm0 hw).mpr
      ⟨Units.mk0 (w 2)⁻¹ (inv_ne_zero hw2), rfl⟩

/-- Every vector `v ∈ FiniteFieldIncidence.dennistonLift θ A` is nonzero and projects into
`dennistonProjSet θ A`. -/
theorem mk_mem_dennistonProjSet_of_mem_lift [Algebra (ZMod 2) F] {θ : F}
    {A : Submodule (ZMod 2) F} {v : Fin 3 → F} (hv : v ∈ FiniteFieldIncidence.dennistonLift θ A)
    (hv0 : v ≠ 0) :
    Projectivization.mk F v hv0 ∈ dennistonProjSet θ A :=
  ⟨v, hv, hv0, rfl⟩

/-- Canonical equivalence between `FiniteFieldIncidence.dennistonLift θ A` and
`dennistonProjSet θ A`. -/
noncomputable def dennistonLiftEquivProjSet [Algebra (ZMod 2) F] (θ : F)
    (A : Submodule (ZMod 2) F) :
    FiniteFieldIncidence.dennistonLift θ A ≃ dennistonProjSet θ A where
  toFun v :=
    let hv0 : v.1 ≠ 0 := fun h ↦ by
      have h2 := v.2.1
      rw [h] at h2
      exact zero_ne_one h2
    ⟨Projectivization.mk F v.1 hv0, v.1, v.2, hv0, rfl⟩
  invFun Q := ⟨Classical.choose Q.2, (Classical.choose_spec Q.2).1⟩
  left_inv v := by
    apply Subtype.ext
    dsimp only
    have hv0 : v.1 ≠ 0 := fun h ↦ by
      have h2 := v.2.1
      rw [h] at h2
      exact zero_ne_one h2
    have hmem : Projectivization.mk F v.1 hv0 ∈ dennistonProjSet θ A := ⟨v.1, v.2, hv0, rfl⟩
    have hspec := Classical.choose_spec hmem
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F (Classical.choose hmem) v.1
      hspec.2.1 hv0).mp hspec.2.2
    have hc1 : (c : F) = 1 := by
      have h2 := congrFun hc 2
      simpa [Units.smul_def, hspec.1.1, v.2.1] using h2
    have hc' : (c : F) • v.1 = Classical.choose hmem := hc
    rw [hc1, one_smul] at hc'
    exact hc'.symm
  right_inv Q := Subtype.ext (Classical.choose_spec Q.2).2.2

/-- Cardinality of `dennistonProjSet θ A`: `(Nat.card A - 1) * Nat.card F + Nat.card A`. -/
theorem natCard_dennistonProjSet [Finite F] [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F) :
    Nat.card (dennistonProjSet θ A) = (Nat.card A - 1) * Nat.card F + Nat.card A := by
  rw [← Nat.card_congr (dennistonLiftEquivProjSet θ A),
    FiniteFieldIncidence.natCard_dennistonLift hθ]

/-- Denniston arc cardinality formula `(2 ^ h + 1) * (2 ^ m - 1) + 1` in terms of `ZMod 2`
dimensions `h = Module.finrank (ZMod 2) F` and `m = Module.finrank (ZMod 2) A`. -/
theorem natCard_dennistonProjSet_eq [Finite F] [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F) {h m : ℕ}
    (hh : Module.finrank (ZMod 2) F = h) (hm : Module.finrank (ZMod 2) A = m) :
    Nat.card (dennistonProjSet θ A) = (2 ^ h + 1) * (2 ^ m - 1) + 1 := by
  have hF : Nat.card F = 2 ^ h := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hh, Nat.card_zmod]
  have hA : Nat.card A = 2 ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hm, Nat.card_zmod]
  rw [natCard_dennistonProjSet hθ A, hF, hA]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  zify [h1]
  ring

/-- Exact size inequality showing the projective Denniston arc does not have cardinality
`(2 ^ h + 1) * (2 ^ m - 1)` (cf. `main.tex`, line 179, which omits `+ 1`). -/
theorem natCard_dennistonProjSet_ne [Finite F] [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F) {h m : ℕ}
    (hh : Module.finrank (ZMod 2) F = h) (hm : Module.finrank (ZMod 2) A = m) :
    Nat.card (dennistonProjSet θ A) ≠ (2 ^ h + 1) * (2 ^ m - 1) := by
  rw [natCard_dennistonProjSet_eq hθ A hh hm]
  omega

/-- Every projective line `ℓ` in `ℙ F (Fin 3 → F)` intersects `dennistonProjSet θ A` in either `0`
or `Nat.card A` points. -/
theorem natCard_projLine_inter_dennistonProjSet [Finite F] [Algebra (ZMod 2) F] {θ : F}
    (hθ : Algebra.trace (ZMod 2) F θ = 1) (A : Submodule (ZMod 2) F)
    (ℓ : Projectivization.Subspace F (Fin 3 → F)) (hℓ : Module.finrank F ℓ.submodule = 2) :
    Nat.card ↥((ℓ : Set (ℙ F (Fin 3 → F))) ∩ dennistonProjSet θ A) ∈ ({0, Nat.card A} : Set ℕ) := by
  classical
  let e : ↥(FiniteFieldIncidence.dennistonLift θ A ∩ (ℓ.submodule : Set (Fin 3 → F))) ≃
      ↥((ℓ : Set (ℙ F (Fin 3 → F))) ∩ dennistonProjSet θ A) :=
    ⟨fun v ↦
        let hv0 : v.1 ≠ 0 := fun h ↦ by
          have h2 := v.2.1.1
          rw [h] at h2
          exact zero_ne_one h2
        ⟨Projectivization.mk F v.1 hv0,
          (Projectivization.Subspace.mem_submodule_iff ℓ hv0).mp v.2.2,
          mk_mem_dennistonProjSet_of_mem_lift v.2.1 hv0⟩,
      fun Q ↦ ⟨(dennistonLiftEquivProjSet θ A).symm ⟨Q.1, Q.2.2⟩ |>.1,
        ((dennistonLiftEquivProjSet θ A).symm ⟨Q.1, Q.2.2⟩).2, by
          have hQ' := (Classical.choose_spec Q.2.2).2.2
          have hv0 := (Classical.choose_spec Q.2.2).2.1
          change Classical.choose Q.2.2 ∈ ℓ.submodule
          rw [Projectivization.Subspace.mem_submodule_iff ℓ hv0, hQ']
          exact Q.2.1⟩,
      fun v ↦ Subtype.ext <| by
        have h := (dennistonLiftEquivProjSet θ A).left_inv ⟨v.1, v.2.1⟩
        exact congrArg (fun x ↦ x.1) h,
      fun Q ↦ Subtype.ext (Classical.choose_spec Q.2.2).2.2⟩
  rw [← Nat.card_congr e]
  exact FiniteFieldIncidence.natCard_dennistonLift_inter_subspace_of_finrank_eq_two
    hθ A ℓ.submodule hℓ

end ProjectiveDennistonArc

/-! ### 2. Partial Geometry `T_2^*(dennistonProjSet θ A)` and `m = 1` GQ Specialization -/

section PartialGeometryAndGQ

private lemma natCard_subtype_ne_denniston {α : Type*} (P : α → Prop) [Finite {x : α // P x}]
    {a : α} (ha : P a) :
    Nat.card {x : α // P x ∧ x ≠ a} = Nat.card {x : α // P x} - 1 := by
  classical
  cases nonempty_fintype {x : α // P x}
  let e : {x : α // P x ∧ x ≠ a} ≃ {y : {x : α // P x} // y.1 ≠ a} :=
    ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl fun y : {x : α // P x} ↦ y.1 = a]
  have h1 : Fintype.card {y : {x : α // P x} // y.1 = a} = 1 := by
    convert Fintype.card_subtype_eq (⟨a, ha⟩ : {x : α // P x}) using 2
    simp [Subtype.ext_iff]
  rw [h1, Nat.card_eq_fintype_card]

private lemma smul_sub_eq_sub_imp_eq_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {D : Submodule F V} {p q₀ q₁ q₂ : V} (hp : p - q₀ ∉ D) (hq₁ : q₁ - q₀ ∈ D)
    (hq₂ : q₂ - q₀ ∈ D) {c : F} (hc : c • (p - q₂) = p - q₁) : c = 1 := by
  by_contra hc1
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have hid : (1 - c) • (p - q₀) = (q₁ - q₀) - c • (q₂ - q₀) := by
    have hdiff : (p - q₁) - c • (p - q₂) = 0 := sub_eq_zero.mpr hc.symm
    calc (1 - c) • (p - q₀)
        = (p - q₀) - c • (p - q₀) := by rw [sub_smul, one_smul]
      _ = ((p - q₁) - c • (p - q₂)) + ((q₁ - q₀) - c • (q₂ - q₀)) := by
          simp only [smul_sub]; abel
      _ = (q₁ - q₀) - c • (q₂ - q₀) := by rw [hdiff, zero_add]
  have hmem : p - q₀ ∈ D := by
    have hD : (1 - c) • (p - q₀) ∈ D := hid ▸ D.sub_mem hq₁ (D.smul_mem c hq₂)
    have := D.smul_mem (1 - c)⁻¹ hD
    rwa [smul_smul, inv_mul_cancel₀ h1c, one_smul] at this
  exact hp hmem

/-- General partial-geometry theorem for `T_2^*(dennistonProjSet θ A)` over any finite field `F`
of characteristic `2` with `Algebra.trace (ZMod 2) F θ = 1`. -/
theorem isPartialGeometry_dennistonProjSet_gen {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {θ : F} (hθ : Algebra.trace (ZMod 2) F θ = 1)
    (A : Submodule (ZMod 2) F) :
    IsPartialGeometry (Fin 3 → F) (TStarLine (dennistonProjSet θ A))
      (Nat.card F - 1) ((Nat.card A - 1) * Nat.card F + Nat.card A - 1) (Nat.card A - 1) := by
  classical
  have hcardK : Nat.card (dennistonProjSet θ A) = (Nat.card A - 1) * Nat.card F + Nat.card A :=
    natCard_dennistonProjSet hθ A
  have hKpos : 1 ≤ Nat.card (dennistonProjSet θ A) := by
    rw [hcardK]
    exact Nat.le_add_left_of_le Nat.card_pos
  have hFpos : 1 ≤ Nat.card F := Nat.card_pos
  refine
    { toPartialLinear := TStarLine.instPartialLinear
      toIsTactical := TStarLine.isTactical_of_eq
        (by rw [hcardK, Nat.sub_add_cancel (hcardK ▸ hKpos)])
        (by rw [Nat.sub_add_cancel hFpos])
      card_collinear_on_line_eq := fun p L hpL ↦ ?_ }
  obtain ⟨q₀, hq₀⟩ := L.exists_mem
  let D := L.directionPoint
  have hD_mem : D ∈ dennistonProjSet θ A := L.directionPoint_mem
  have hpq₀_not : p - q₀ ∉ D.submodule := by
    intro hmem
    rw [TStarLine.submodule_directionPoint] at hmem
    apply hpL
    simpa [TStarLine.mem_iff, vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction hmem hq₀
  let W : Submodule F (Fin 3 → F) := D.submodule ⊔ Submodule.span F {p - q₀}
  have hW_dim : Module.finrank F W = 2 := by
    have : Module.Finite F D.submodule := by
      rw [TStarLine.submodule_directionPoint]
      exact L.finite_direction
    rw [Submodule.finrank_sup_span_singleton hpq₀_not, D.finrank_submodule]
  let ℓ : Projectivization.Subspace F (Fin 3 → F) := W.projectivization
  have hℓ_sub : ℓ.submodule = W := by
    dsimp [ℓ]
    rw [Submodule.projectivization, OrderIso.apply_symm_apply]
  have hℓ_dim : Module.finrank F ℓ.submodule = 2 := by
    rw [hℓ_sub]
    exact hW_dim
  have hD_in_ℓ : D ∈ ℓ := by
    rw [← Projectivization.mk_rep D]
    refine (Submodule.mk_mem_projectivization_iff W D.rep_ne_zero).mpr ?_
    apply Submodule.mem_sup_left
    rw [Projectivization.submodule_eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hcard_ℓK : Nat.card ↥((ℓ : Set (ℙ F (Fin 3 → F))) ∩ dennistonProjSet θ A) = Nat.card A := by
    have : Finite (Fin 3 → F) := Pi.finite
    have hmem := natCard_projLine_inter_dennistonProjSet hθ A ℓ hℓ_dim
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | hA
    · exfalso
      have hpos : 0 < Nat.card ↥((ℓ : Set (ℙ F (Fin 3 → F))) ∩ dennistonProjSet θ A) :=
        Nat.card_pos_iff.mpr ⟨⟨D, hD_in_ℓ, hD_mem⟩, inferInstance⟩
      omega
    · exact hA
  have hpq_ne : ∀ {q : Fin 3 → F}, q ∈ L → p - q ≠ 0 := fun {q} hq ↦
    sub_ne_zero.mpr (fun h ↦ hpL (h ▸ hq))
  have hmap_in_ℓ : ∀ {q : Fin 3 → F} (hq : q ∈ L),
      Projectivization.mk F (p - q) (hpq_ne hq) ∈ ℓ := fun {q} hq ↦ by
    refine (Submodule.mk_mem_projectivization_iff W (hpq_ne hq)).mpr ?_
    have hsub : p - q = -(q - q₀) + (p - q₀) := by abel
    rw [hsub]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [TStarLine.submodule_directionPoint]
      exact L.toAffineSubspace.direction.neg_mem (AffineSubspace.vsub_mem_direction hq hq₀)
    · exact Submodule.mem_span_singleton_self (p - q₀)
  have hmap_ne_D : ∀ {q : Fin 3 → F} (hq : q ∈ L),
      Projectivization.mk F (p - q) (hpq_ne hq) ≠ D := fun {q} hq hD ↦ by
    have hmem : p - q ∈ D.submodule := by
      rw [← hD, Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self (p - q)
    rw [TStarLine.submodule_directionPoint] at hmem
    apply hpL
    simpa [TStarLine.mem_iff, vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction hmem hq
  let eL : {q : Fin 3 → F // q ∈ L} ≃ {R : ℙ F (Fin 3 → F) // R ∈ ℓ ∧ R ≠ D} :=
    { toFun := fun q ↦ ⟨Projectivization.mk F (p - q.1) (hpq_ne q.2),
        hmap_in_ℓ q.2, hmap_ne_D q.2⟩
      invFun := fun R ↦
        have hRrep : R.1.rep ∈ W := by
          have := R.2.1
          rwa [← Projectivization.mk_rep R.1, Submodule.mk_mem_projectivization_iff] at this
        let d := (Submodule.mem_sup.mp hRrep).choose
        have hd_spec := (Submodule.mem_sup.mp hRrep).choose_spec
        let c := (Submodule.mem_span_singleton.mp hd_spec.2.choose_spec.1).choose
        ⟨q₀ - c⁻¹ • d, by
          have hdD : d ∈ L.toAffineSubspace.direction := by
            rw [← TStarLine.submodule_directionPoint]
            exact hd_spec.1
          simpa [TStarLine.mem_iff, vadd_eq_add, sub_eq_add_neg, add_comm] using
            AffineSubspace.vadd_mem_of_mem_direction
              (L.toAffineSubspace.direction.neg_mem
                (L.toAffineSubspace.direction.smul_mem c⁻¹ hdD))
              hq₀⟩
      left_inv := fun ⟨q, hq⟩ ↦ by
        apply Subtype.ext
        dsimp only
        set R : {R : ℙ F (Fin 3 → F) // R ∈ ℓ ∧ R ≠ D} :=
          ⟨Projectivization.mk F (p - q) (hpq_ne hq), hmap_in_ℓ hq, hmap_ne_D hq⟩
        have hRrep : R.1.rep ∈ W := by
          have := R.2.1
          rwa [← Projectivization.mk_rep R.1, Submodule.mk_mem_projectivization_iff] at this
        let d := (Submodule.mem_sup.mp hRrep).choose
        have hd_spec := (Submodule.mem_sup.mp hRrep).choose_spec
        let z := hd_spec.2.choose
        have hz_spec := hd_spec.2.choose_spec
        let c := (Submodule.mem_span_singleton.mp hz_spec.1).choose
        have hc_spec : c • (p - q₀) = z :=
          (Submodule.mem_span_singleton.mp hz_spec.1).choose_spec
        have hReq : R.1.rep = d + c • (p - q₀) := hz_spec.2.symm.trans (by rw [hc_spec])
        have hc0 : c ≠ 0 := by
          intro hc0'
          rw [hc0', zero_smul, add_zero] at hReq
          apply R.2.2
          apply Projectivization.submodule_injective
          rw [← Projectivization.mk_rep R.1, Projectivization.submodule_mk]
          exact Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem _ _).mpr (hReq ▸ hd_spec.1))
            (by rw [finrank_span_singleton R.1.rep_ne_zero, D.finrank_submodule])
        let q' := q₀ - c⁻¹ • d
        have hq'L : q' ∈ L := by
          have hdD : d ∈ L.toAffineSubspace.direction := by
            rw [← TStarLine.submodule_directionPoint]; exact hd_spec.1
          simpa [q', TStarLine.mem_iff, vadd_eq_add, sub_eq_add_neg, add_comm] using
            AffineSubspace.vadd_mem_of_mem_direction
              (L.toAffineSubspace.direction.neg_mem
                (L.toAffineSubspace.direction.smul_mem c⁻¹ hdD))
              hq₀
        have hpq' : p - q' = c⁻¹ • R.1.rep := by
          rw [hReq, smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          simp only [q']
          abel
        have hmk_eq : Projectivization.mk F (p - q') (hpq_ne hq'L) =
            Projectivization.mk F (p - q) (hpq_ne hq) := by
          have h1 : Projectivization.mk F (p - q') (hpq_ne hq'L) = R.1 := by
            rw [← Projectivization.mk_rep R.1]
            exact (Projectivization.mk_eq_mk_iff F (p - q') R.1.rep (hpq_ne hq'L)
              R.1.rep_ne_zero).mpr ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), hpq'.symm⟩
          exact h1
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F (p - q') (p - q) (hpq_ne hq'L)
          (hpq_ne hq)).mp hmk_eq
        have ha1 : (a : F) = 1 := smul_sub_eq_sub_imp_eq_one hpq₀_not
          (by
            rw [TStarLine.submodule_directionPoint]
            exact AffineSubspace.vsub_mem_direction hq'L hq₀)
          (by
            rw [TStarLine.submodule_directionPoint]
            exact AffineSubspace.vsub_mem_direction hq hq₀)
          ha
        have ha' : (a : F) • (p - q) = p - q' := ha
        rw [ha1, one_smul] at ha'
        exact (sub_right_inj (a := p)).mp ha'.symm
      right_inv := fun R ↦ by
        apply Subtype.ext
        dsimp only
        have hRrep : R.1.rep ∈ W := by
          have := R.2.1
          rwa [← Projectivization.mk_rep R.1, Submodule.mk_mem_projectivization_iff] at this
        let d := (Submodule.mem_sup.mp hRrep).choose
        have hd_spec := (Submodule.mem_sup.mp hRrep).choose_spec
        let z := hd_spec.2.choose
        have hz_spec := hd_spec.2.choose_spec
        let c := (Submodule.mem_span_singleton.mp hz_spec.1).choose
        have hc_spec : c • (p - q₀) = z :=
          (Submodule.mem_span_singleton.mp hz_spec.1).choose_spec
        have hReq : R.1.rep = d + c • (p - q₀) := hz_spec.2.symm.trans (by rw [hc_spec])
        have hc0 : c ≠ 0 := by
          intro hc0'
          rw [hc0', zero_smul, add_zero] at hReq
          apply R.2.2
          apply Projectivization.submodule_injective
          rw [← Projectivization.mk_rep R.1, Projectivization.submodule_mk]
          exact Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem _ _).mpr (hReq ▸ hd_spec.1))
            (by rw [finrank_span_singleton R.1.rep_ne_zero, D.finrank_submodule])
        have hpq' : p - (q₀ - c⁻¹ • d) = c⁻¹ • R.1.rep := by
          rw [hReq, smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          abel
        conv_rhs => rw [← Projectivization.mk_rep R.1]
        exact (Projectivization.mk_eq_mk_iff F _ R.1.rep _ R.1.rep_ne_zero).mpr
          ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), hpq'.symm⟩ }
  have hcol_iff : ∀ q : {q : Fin 3 → F // q ∈ L},
      Configuration.Collinear (TStarLine (dennistonProjSet θ A)) p q.1 ↔
        (eL q).1 ∈ dennistonProjSet θ A := fun q ↦ by
    have hpq : p ≠ q.1 := fun h ↦ hpL (h ▸ q.2)
    rw [TStarLine.collinear_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨hpq, h⟩⟩
    rcases h with h | ⟨_, hmem⟩
    · exact absurd h.1 hpq
    · exact hmem
  let eCol :
      {q : Fin 3 → F // q ∈ L ∧
        Configuration.Collinear (TStarLine (dennistonProjSet θ A)) p q} ≃
      {R : ℙ F (Fin 3 → F) // (R ∈ ℓ ∧ R ∈ dennistonProjSet θ A) ∧ R ≠ D} :=
    { toFun := fun q ↦ ⟨(eL ⟨q.1, q.2.1⟩).1,
        ⟨(eL ⟨q.1, q.2.1⟩).2.1, (hcol_iff ⟨q.1, q.2.1⟩).mp q.2.2⟩, (eL ⟨q.1, q.2.1⟩).2.2⟩
      invFun := fun R ↦ ⟨(eL.symm ⟨R.1, R.2.1.1, R.2.2⟩).1,
        (eL.symm ⟨R.1, R.2.1.1, R.2.2⟩).2, by
          rw [hcol_iff, Equiv.apply_symm_apply]
          exact R.2.1.2⟩
      left_inv := fun q ↦ Subtype.ext <| by
        have h := eL.left_inv ⟨q.1, q.2.1⟩
        exact congrArg (fun x ↦ x.1) h
      right_inv := fun R ↦ Subtype.ext <| by
        have h := eL.right_inv ⟨R.1, R.2.1.1, R.2.2⟩
        exact congrArg (fun x ↦ x.1) h }
  rw [Nat.card_congr eCol,
    natCard_subtype_ne_denniston (fun R ↦ R ∈ ℓ ∧ R ∈ dennistonProjSet θ A) ⟨hD_in_ℓ, hD_mem⟩]
  change Nat.card ↥((ℓ : Set (ℙ F (Fin 3 → F))) ∩ dennistonProjSet θ A) - 1 = Nat.card A - 1
  rw [hcard_ℓK]

/-- **Section 1 Denniston partial geometry**: when `Module.finrank (ZMod 2) F = h`,
`Module.finrank (ZMod 2) A = m`, and `Algebra.trace (ZMod 2) F θ = 1`,
`(Fin 3 → F, TStarLine (dennistonProjSet θ A))` is a partial geometry of parameters
`(2 ^ h - 1, (2 ^ h + 1) * (2 ^ m - 1), 2 ^ m - 1)`. -/
theorem isPartialGeometry_dennistonProjSet {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {θ : F} (hθ : Algebra.trace (ZMod 2) F θ = 1)
    (A : Submodule (ZMod 2) F) {h m : ℕ} (hh : Module.finrank (ZMod 2) F = h)
    (hm : Module.finrank (ZMod 2) A = m) :
    IsPartialGeometry (Fin 3 → F) (TStarLine (dennistonProjSet θ A))
      (2 ^ h - 1) ((2 ^ h + 1) * (2 ^ m - 1)) (2 ^ m - 1) := by
  have hF : Nat.card F = 2 ^ h := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hh, Nat.card_zmod]
  have hA : Nat.card A = 2 ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hm, Nat.card_zmod]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have ht : (2 ^ m - 1) * 2 ^ h + 2 ^ m - 1 = (2 ^ h + 1) * (2 ^ m - 1) := by
    zify [h1, show 1 ≤ (2 ^ m - 1) * 2 ^ h + 2 ^ m by omega]
    ring
  have hpg := isPartialGeometry_dennistonProjSet_gen hθ A
  rwa [hF, hA, ht] at hpg

/-- Any nonempty partial geometry with `α = 1`, `2 ≤ s`, and `2 ≤ t` is a thick generalized
quadrangle (`Configuration.IsGeneralizedQuadrangle`). -/
theorem IsPartialGeometry.toIsGeneralizedQuadrangle {P L : Type*} [Membership P L] {s t : ℕ}
    [hPG : IsPartialGeometry P L s t 1] [Nonempty P] (hs : 2 ≤ s) (ht : 2 ≤ t) :
    Configuration.IsGeneralizedQuadrangle P L where
  toPartialLinear := hPG.toPartialLinear
  nonempty_points := ‹Nonempty P›
  existsUnique_proj {p l} hpl := by
    classical
    have : Finite {q : P // q ∈ l ∧ Configuration.Collinear L p q} :=
      finite_collinear_on_line_of_isLineRegular (k := s + 1) p l
    have hcard : Nat.card {q : P // q ∈ l ∧ Configuration.Collinear L p q} = 1 :=
      hPG.card_collinear_on_line_eq p l hpl
    cases nonempty_fintype {q : P // q ∈ l ∧ Configuration.Collinear L p q}
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff] at hcard
    obtain ⟨⟨q, hql, hcol⟩, huniq⟩ := hcard
    refine ⟨q, ⟨hql, hcol⟩, fun q' ⟨hq'l, hcol'⟩ ↦ ?_⟩
    exact congrArg Subtype.val (huniq ⟨q', hq'l, hcol'⟩)
  three_le_pointsOn l := by
    classical
    have : Finite {p : P // p ∈ l} :=
      Configuration.IsLineRegular.finite_pointsOn (P := P) (k := s + 1) l
    cases nonempty_fintype {p : P // p ∈ l}
    have h3 : 2 < Fintype.card {p : P // p ∈ l} := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount,
        Configuration.IsLineRegular.pointCount_eq (P := P) (k := s + 1) l]
      omega
    obtain ⟨p₁, p₂, p₃, _, _, _, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card_iff.mp
      (by simpa [Finset.card_univ] using h3 : 2 < (Finset.univ : Finset {p : P // p ∈ l}).card)
    exact ⟨p₁.1, p₂.1, p₃.1, p₁.2, p₂.2, p₃.2,
      fun h ↦ h₁₂ (Subtype.ext h), fun h ↦ h₁₃ (Subtype.ext h), fun h ↦ h₂₃ (Subtype.ext h)⟩
  three_le_linesThrough p := by
    classical
    have : Finite {l : L // p ∈ l} :=
      Configuration.IsPointRegular.finite_linesThrough (L := L) (r := t + 1) p
    cases nonempty_fintype {l : L // p ∈ l}
    have h3 : 2 < Fintype.card {l : L // p ∈ l} := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.lineCount,
        Configuration.IsPointRegular.lineCount_eq (L := L) (r := t + 1) p]
      omega
    obtain ⟨l₁, l₂, l₃, _, _, _, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card_iff.mp
      (by simpa [Finset.card_univ] using h3 : 2 < (Finset.univ : Finset {l : L // p ∈ l}).card)
    exact ⟨l₁.1, l₂.1, l₃.1, l₁.2, l₂.2, l₃.2,
      fun h ↦ h₁₂ (Subtype.ext h), fun h ↦ h₁₃ (Subtype.ext h), fun h ↦ h₂₃ (Subtype.ext h)⟩

/-- **Generalized quadrangle specialization (`m = 1`, `h ≥ 2`)**: when
`Module.finrank (ZMod 2) F = h` with `2 ≤ h`, `Module.finrank (ZMod 2) A = 1`, and
`Algebra.trace (ZMod 2) F θ = 1`, `(Fin 3 → F, TStarLine (dennistonProjSet θ A))` is a thick
generalized quadrangle (`IsPartialGeometry` of order `(2 ^ h - 1, 2 ^ h + 1, 1)`). -/
theorem isGeneralizedQuadrangle_dennistonProjSet {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {θ : F} (hθ : Algebra.trace (ZMod 2) F θ = 1)
    (A : Submodule (ZMod 2) F) {h : ℕ} (hh : Module.finrank (ZMod 2) F = h)
    (hm : Module.finrank (ZMod 2) A = 1) (hh2 : 2 ≤ h) :
    IsPartialGeometry (Fin 3 → F) (TStarLine (dennistonProjSet θ A))
        (2 ^ h - 1) (2 ^ h + 1) 1 ∧
      Configuration.IsGeneralizedQuadrangle (Fin 3 → F) (TStarLine (dennistonProjSet θ A)) := by
  have hPG : IsPartialGeometry (Fin 3 → F) (TStarLine (dennistonProjSet θ A))
      (2 ^ h - 1) (2 ^ h + 1) 1 := by
    simpa using isPartialGeometry_dennistonProjSet hθ A hh hm
  have h4 : 4 ≤ 2 ^ h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh2
  let _ : IsPartialGeometry (Fin 3 → F) (TStarLine (dennistonProjSet θ A))
      (2 ^ h - 1) (2 ^ h + 1) 1 := hPG
  exact ⟨hPG, IsPartialGeometry.toIsGeneralizedQuadrangle
    (P := Fin 3 → F) (L := TStarLine (dennistonProjSet θ A)) (s := 2 ^ h - 1) (t := 2 ^ h + 1)
    (by omega) (by omega)⟩

end PartialGeometryAndGQ

/-! ### 3. Coordinate Switching Witness and Corollary `cor:srg_appl` -/

section CorollarySRGAppl

private lemma exists_denniston_switching_witness (F : Type) [Field F] [Finite F]
    [Algebra (ZMod 2) F] (θ : F) (A : Submodule (ZMod 2) F) {h m : ℕ}
    (hh : 2 ≤ h) (hm0 : 0 < m) (hFdim : Module.finrank (ZMod 2) F = h)
    (hFcard : Nat.card F = 2 ^ h) (hAdim : Module.finrank (ZMod 2) A = m)
    (hAcard : Nat.card A = 2 ^ m) (hθ : Algebra.trace (ZMod 2) F θ = 1)
    [Fintype (TStarLine (dennistonProjSet θ A))]
    [DecidableEq (TStarLine (dennistonProjSet θ A))]
    [DecidableRel (lineGraph (Fin 3 → F) (TStarLine (dennistonProjSet θ A))).Adj] :
    ∃ (Γ' : SimpleGraph (TStarLine (dennistonProjSet θ A))) (dΓ' : DecidableRel Γ'.Adj),
      @SimpleGraph.AreCospectral (TStarLine (dennistonProjSet θ A))
          (TStarLine (dennistonProjSet θ A)) _ _ _ _
          (lineGraph (Fin 3 → F) (TStarLine (dennistonProjSet θ A))) Γ' _ dΓ' ∧
      (∀ {P' : Type v} {L' : Type w} [Membership P' L'] (s' α' : ℕ),
        [IsIncompleteGeometry P' L' s' ((2 ^ h + 1) * (2 ^ m - 1)) α'] →
        IsEmpty (Γ' ≃g lineGraph P' L')) ∧
      (∀ {P' : Type w} {L' : Type v} [Membership P' L'] (s' α' : ℕ),
        [IsIncompleteGeometry P' L' s' ((2 ^ h + 1) * (2 ^ m - 1)) α'] →
        IsEmpty (Γ' ≃g lineGraph P' L')) := by
  classical
  have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  let K : Set (ℙ F (Fin 3 → F)) := dennistonProjSet θ A
  have hPG := isPartialGeometry_dennistonProjSet hθ A hFdim hAdim
  let _ : IsPartialGeometry (Fin 3 → F) (TStarLine K) (2 ^ h - 1) ((2 ^ h + 1) * (2 ^ m - 1))
      (2 ^ m - 1) := hPG
  let _ : IsIncompleteGeometry (Fin 3 → F) (TStarLine K) (Nat.card F - 1)
      ((2 ^ h + 1) * (2 ^ m - 1)) (2 ^ m - 1) := by
    rw [hFcard]
    infer_instance
  have hθ0 : θ ≠ 0 := fun h0 ↦ by
    have htr : Algebra.trace (ZMod 2) F θ = 0 := by simp [h0]
    rw [hθ] at htr
    exact one_ne_zero htr
  have ha₁_ex : ∃ a₁ : F, a₁ ∈ A ∧ a₁ ≠ 0 := by
    have : Finite A := Subtype.finite
    have : Fintype A := Fintype.ofFinite A
    have h2 : 1 < Fintype.card A := by
      rw [← Nat.card_eq_fintype_card, hAcard]
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm0
    obtain ⟨a, ha0⟩ := Fintype.exists_ne_of_one_lt_card h2 0
    exact ⟨a.1, a.2, fun h ↦ ha0 (Subtype.ext h)⟩
  obtain ⟨a₁, ha₁A, ha₁0⟩ := ha₁_ex
  have hsq_surj : ∀ y : F, ∃ x : F, x ^ 2 = y := fun y ↦ by
    obtain ⟨x, hx⟩ := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F).surjective y
    refine ⟨x, ?_⟩
    simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card 2] using hx
  obtain ⟨x₁, hx₁⟩ := hsq_surj a₁
  obtain ⟨t, ht_sq⟩ := hsq_surj (a₁ / θ)
  have ht0 : t ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at ht_sq
    exact (div_ne_zero ha₁0 hθ0) ht_sq.symm
  have hθt2 : θ * t ^ 2 = a₁ := by
    rw [ht_sq, mul_div_cancel₀ _ hθ0]
  let proj1 : (Fin 3 → F) →ₗ[F] F := LinearMap.proj (R := F) (φ := fun _ : Fin 3 ↦ F) 1
  let K_line : Projectivization.Subspace F (Fin 3 → F) := (LinearMap.ker proj1).projectivization
  have hKl_dim : Module.finrank F K_line.submodule = 2 := by
    have hsub : K_line.submodule = LinearMap.ker proj1 := by simp [K_line]
    have hsurj : LinearMap.range proj1 = ⊤ := LinearMap.range_eq_top.mpr fun c ↦ ⟨fun _ ↦ c, rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker proj1
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    rw [hsub]
    omega
  let vP₀ : Fin 3 → F := ![0, 0, 1]
  let vP₁ : Fin 3 → F := ![x₁, 0, 1]
  have hvP₀ : vP₀ ≠ 0 := fun h ↦ by have h2 := congrFun h 2; simp [vP₀] at h2
  have hvP₁ : vP₁ ≠ 0 := fun h ↦ by have h2 := congrFun h 2; simp [vP₁] at h2
  let P₀ : ℙ F (Fin 3 → F) := Projectivization.mk F vP₀ hvP₀
  let P₁ : ℙ F (Fin 3 → F) := Projectivization.mk F vP₁ hvP₁
  have hP₀Kl : P₀ ∈ K_line :=
    (Submodule.mk_mem_projectivization_iff (LinearMap.ker proj1) hvP₀).mpr (by simp [proj1, vP₀])
  have hP₁Kl : P₁ ∈ K_line :=
    (Submodule.mk_mem_projectivization_iff (LinearMap.ker proj1) hvP₁).mpr (by simp [proj1, vP₁])
  have hP₀K : P₀ ∈ K := mk_mem_dennistonProjSet_of_mem_lift
    ⟨rfl, by simp [vP₀]⟩ hvP₀
  have hP₁K : P₁ ∈ K := mk_mem_dennistonProjSet_of_mem_lift
    ⟨rfl, by simpa [vP₁, hx₁] using ha₁A⟩ hvP₁
  have hP₀₁ : P₀ ≠ P₁ := fun heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F vP₀ vP₁ hvP₀ hvP₁).mp heq
    have hc1 : (c : F) = 1 := by simpa [Units.smul_def, vP₀, vP₁] using congrFun hc 2
    have hx0 : x₁ = 0 := by
      have h0 := congrFun hc 0
      simpa [Units.smul_def, vP₀, vP₁, hc1] using h0
    have ha0 : a₁ = 0 := by rw [← hx₁, hx0, zero_pow two_ne_zero]
    exact ha₁0 ha0
  have hKl_card : 2 ≤ Nat.card ((K_line : Set (ℙ F (Fin 3 → F))) ∩ K : Set (ℙ F (Fin 3 → F))) := by
    have : Finite (Fin 3 → F) := Pi.finite
    have : Fintype ↥((K_line : Set (ℙ F (Fin 3 → F))) ∩ K) := Fintype.ofFinite _
    let g : Fin 2 → ↥((K_line : Set (ℙ F (Fin 3 → F))) ∩ K) := fun i ↦
      if i = 0 then ⟨P₀, hP₀Kl, hP₀K⟩ else ⟨P₁, hP₁Kl, hP₁K⟩
    have hginj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; apply hP₀₁; simpa [g] using congrArg Subtype.val hij
      · exfalso; apply hP₀₁.symm; simpa [g] using congrArg Subtype.val hij
      · rfl
    rw [Nat.card_eq_fintype_card]
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ ≤ Fintype.card ↥((K_line : Set (ℙ F (Fin 3 → F))) ∩ K) :=
          Fintype.card_le_of_injective g hginj
  let vQ₁ : Fin 3 → F := ![0, t, 1]
  let vQ₂ : Fin 3 → F := ![t, t, 1]
  have hvQ₁ : vQ₁ ≠ 0 := fun h ↦ by have h2 := congrFun h 2; simp [vQ₁] at h2
  have hvQ₂ : vQ₂ ≠ 0 := fun h ↦ by have h2 := congrFun h 2; simp [vQ₂] at h2
  let Q₁ : ℙ F (Fin 3 → F) := Projectivization.mk F vQ₁ hvQ₁
  let Q₂ : ℙ F (Fin 3 → F) := Projectivization.mk F vQ₂ hvQ₂
  have hQ₁K : Q₁ ∈ K := mk_mem_dennistonProjSet_of_mem_lift
    ⟨rfl, by simpa [vQ₁, hθt2] using ha₁A⟩ hvQ₁
  have hQ₂K : Q₂ ∈ K := mk_mem_dennistonProjSet_of_mem_lift
    ⟨rfl, by
      have hform : FiniteFieldIncidence.dennistonQuadForm θ (t, t) = a₁ := by
        rw [FiniteFieldIncidence.dennistonQuadForm_apply, ← sq, CharTwo.add_self_eq_zero,
          zero_add, hθt2]
      simpa [vQ₂, hform] using ha₁A⟩ hvQ₂
  have hQ₁₂ : Q₁ ≠ Q₂ := fun heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F vQ₁ vQ₂ hvQ₁ hvQ₂).mp heq
    have hc1 : (c : F) = 1 := by simpa [Units.smul_def, vQ₁, vQ₂] using congrFun hc 2
    have h0 := congrFun hc 0
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hc1, one_mul, vQ₂, vQ₁,
      Matrix.cons_val_zero] at h0
    exact ht0 h0
  have hQ₁nKl : Q₁ ∉ K_line := fun hmem ↦ by
    have h1 := (Submodule.mk_mem_projectivization_iff (LinearMap.ker proj1) hvQ₁).mp hmem
    simp only [LinearMap.mem_ker, proj1, LinearMap.proj_apply, vQ₁, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    exact ht0 h1
  have hQ₂nKl : Q₂ ∉ K_line := fun hmem ↦ by
    have h1 := (Submodule.mk_mem_projectivization_iff (LinearMap.ker proj1) hvQ₂).mp hmem
    simp only [LinearMap.mem_ker, proj1, LinearMap.proj_apply, vQ₂, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    exact ht0 h1
  have hspan : ∀ R_pt : ℙ F (Fin 3 → F), R_pt ∈ K_line →
      R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂} → R_pt ∉ K := by
    intro R_pt hRKl hRspan hRK
    let S := Submodule.span F ({vQ₁, vQ₂} : Set (Fin 3 → F))
    have hle : Projectivization.Subspace.span {Q₁, Q₂} ≤ S.projectivization := by
      rw [Projectivization.Subspace.span_le_subspace_iff]
      rintro x (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert vQ₁ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem vQ₁ (Set.mem_singleton vQ₂))
    have hR_in_S : R_pt.rep ∈ S := by
      have hmem := hle hRspan
      rwa [← Projectivization.mk_rep R_pt, Submodule.mk_mem_projectivization_iff] at hmem
    have hR_in_Kl : R_pt.rep 1 = 0 := by
      have hmem := hRKl
      rw [← Projectivization.mk_rep R_pt] at hmem
      exact (Submodule.mk_mem_projectivization_iff (LinearMap.ker proj1) R_pt.rep_ne_zero).mp hmem
    have hR_2 : R_pt.rep 2 ≠ 0 := by
      have hmem := hRK
      rw [← Projectivization.mk_rep R_pt, mk_mem_dennistonProjSet_iff] at hmem
      exact hmem.1
    obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp hR_in_S
    have hc1 : (α + β) * t = 0 := by
      have h1 := congrFun hab 1
      simpa [vQ₁, vQ₂, hR_in_Kl, add_mul] using h1
    have hsum0 : α + β = 0 := (mul_eq_zero.mp hc1).resolve_right ht0
    have hc2 : R_pt.rep 2 = 0 := by
      have h2 := congrFun hab 2
      simpa [vQ₁, vQ₂, hsum0] using h2.symm
    exact hR_2 hc2
  have hlt_t : Nat.card F * (2 ^ m - 1 - 1) < (2 ^ h + 1) * (2 ^ m - 1) := by
    rw [hFcard]
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm0
    have hpos_h : 0 < 2 ^ h := Nat.two_pow_pos h
    have h2_le_h : 4 ≤ 2 ^ h := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
    zify [h2m, show 1 ≤ 2 ^ m - 1 by omega]
    nlinarith
  have hV : Module.finrank F (Fin 3 → F) = 3 := Module.finrank_fin_fun F
  have hplane : Module.finrank F (⊤ : Projectivization.Subspace F (Fin 3 → F)).submodule = 3 := by
    rw [Projectivization.Subspace.submodule.map_top, finrank_top, hV]
  have hKplane : K ⊆ ((⊤ : Projectivization.Subspace F (Fin 3 → F)) : Set (ℙ F (Fin 3 → F))) :=
    fun x _ ↦ Projectivization.Subspace.span_univ (K := F) (V := Fin 3 → F) ▸
      Projectivization.Subspace.subset_span _ (Set.mem_univ x)
  have hvplane : vQ₁ ∈ (⊤ : Projectivization.Subspace F (Fin 3 → F)).submodule := by
    rw [Projectivization.Subspace.submodule.map_top]
    exact Submodule.mem_top
  have hvKl : vQ₁ ∉ K_line.submodule := by
    simp [K_line, proj1, vQ₁, ht0]
  have hne : ((K_line : Set (ℙ F (Fin 3 → F))) ∩ K : Set (ℙ F (Fin 3 → F))).Nonempty := by
    have hpos : 0 < Nat.card ((K_line : Set (ℙ F (Fin 3 → F))) ∩ K : Set (ℙ F (Fin 3 → F))) := by
      omega
    obtain ⟨⟨P, hP⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨P, hP⟩
  obtain ⟨P, hPKl, hPK⟩ := hne
  let Γ' := propSwitchGraph K K_line vQ₁ P
  let dΓ' : DecidableRel Γ'.Adj := Classical.decRel Γ'.Adj
  let _ : DecidableRel Γ'.Adj := dΓ'
  refine ⟨Γ', dΓ',
    propSwitchGraph_areCospectral hplane hKplane hKl_dim le_top hvplane hvKl hPKl hPK,
    propSwitchGraph_non_geometric.{0, 0, v, w} K hlt_t ⊤ K_line hplane hKplane hKl_dim le_top
      hvplane hvKl hPKl hPK hKl_card hQ₁K hQ₂K hQ₁₂ hQ₁nKl hQ₂nKl hspan,
    propSwitchGraph_non_geometric.{0, 0, w, v} K hlt_t ⊤ K_line hplane hKplane hKl_dim le_top
      hvplane hvKl hPKl hPK hKl_card hQ₁K hQ₂K hQ₁₂ hQ₁nKl hQ₂nKl hspan⟩

private lemma denniston_srg_params {h m : ℕ} (hh : 2 ≤ h) (hm0 : 0 < m) :
    let s := 2 ^ h - 1
    let t := (2 ^ h + 1) * (2 ^ m - 1)
    let α := 2 ^ m - 1
    (t + 1) * (s * t + α) / α = 2 ^ (2 * h) * (2 ^ (m + h) + 2 ^ m - 2 ^ h) ∧
    t * (s + 1) = 2 ^ h * (2 ^ h + 1) * (2 ^ m - 1) ∧
    t - 1 + s * (α - 1) = 2 ^ h * (2 ^ (m + 1) - 3) ∧
    α * (s + 1) = 2 ^ h * (2 ^ m - 1) ∧
    1 ≤ s ∧ 1 ≤ t ∧ α ≤ t ∧ 0 < α := by
  intro s t α
  have h1h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have h4h : 4 ≤ 2 ^ h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm0
  have h1α : 1 ≤ α := by dsimp [α]; omega
  have hs1 : s + 1 = 2 ^ h := Nat.sub_add_cancel h1h
  have hstα : s * t + α = (2 ^ (2 * h)) * α := by
    have hpow : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [two_mul, pow_add]
    dsimp [s, t, α]
    rw [hpow]
    zify [h1h, h1α]
    ring
  have ht1 : t + 1 = 2 ^ (m + h) + 2 ^ m - 2 ^ h := by
    have hpow : 2 ^ (m + h) = 2 ^ m * 2 ^ h := pow_add 2 m h
    dsimp [t]
    rw [hpow]
    have hle' : 2 ^ h ≤ 2 ^ m * 2 ^ h + 2 ^ m := by nlinarith
    zify [Nat.one_le_two_pow, hle']
    ring
  have hv : (t + 1) * (s * t + α) / α = 2 ^ (2 * h) * (2 ^ (m + h) + 2 ^ m - 2 ^ h) := by
    rw [hstα, ht1, ← mul_assoc, Nat.mul_div_cancel _ h1α, mul_comm]
  have hk : t * (s + 1) = 2 ^ h * (2 ^ h + 1) * (2 ^ m - 1) := by
    rw [hs1]; dsimp [t]; ring
  have h1t : 1 ≤ t := by
    have : 5 ≤ t := by
      dsimp [t]
      nlinarith
    omega
  have h3m : 3 ≤ 2 ^ m * 2 := by omega
  have hlam : t - 1 + s * (α - 1) = 2 ^ h * (2 ^ (m + 1) - 3) := by
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    dsimp [s, t, α] at h1t h1α ⊢
    rw [hpow]
    zify [h1t, h1h, h1α, Nat.one_le_two_pow, h3m]
    ring
  have hmu : α * (s + 1) = 2 ^ h * (2 ^ m - 1) := by
    rw [hs1]; dsimp [α]; ring
  have hαt : α ≤ t := Nat.le_mul_of_pos_left α (by omega)
  exact ⟨hv, hk, hlam, hmu, by omega, h1t, hαt, h1α⟩

private lemma exists_denniston_datum {h m : ℕ} (hh : 1 ≤ h) (hm : m ≤ h) :
    ∃ (θ : GaloisField 2 h) (A : Submodule (ZMod 2) (GaloisField 2 h)),
      Algebra.trace (ZMod 2) (GaloisField 2 h) θ = 1 ∧
      Module.finrank (ZMod 2) A = m ∧
      Nat.card A = 2 ^ m := by
  have hne0 : h ≠ 0 := by omega
  have hfinrankF : Module.finrank (ZMod 2) (GaloisField 2 h) = h := GaloisField.finrank 2 hne0
  obtain ⟨θ, hθ⟩ := FiniteFieldIncidence.exists_trace_eq_one_zmod_two (GaloisField 2 h)
  obtain ⟨A, hAdim, hAcard⟩ := FiniteFieldIncidence.exists_zmod_two_submodule_finrank
    (F := GaloisField 2 h) (s := m) (by rw [hfinrankF]; exact hm)
  exact ⟨θ, A, hθ, hAdim, hAcard⟩

private lemma cor_srg_appl_incomplete_dual {h m : ℕ} (hh : 2 ≤ h) (hm0 : 0 < m) (hmh : m < h) :
    ∃ (W : Type) (_ : Fintype W) (Γ' : SimpleGraph W) (dΓ' : DecidableRel Γ'.Adj),
      (@SimpleGraph.IsSRGWith W _ Γ' dΓ'
        (2 ^ (2 * h) * (2 ^ (m + h) + 2 ^ m - 2 ^ h))
        (2 ^ h * (2 ^ h + 1) * (2 ^ m - 1))
        (2 ^ h * (2 ^ (m + 1) - 3))
        (2 ^ h * (2 ^ m - 1))) ∧
      Γ' ≠ ⊥ ∧ Γ' ≠ ⊤ ∧
      (∀ {P' : Type v} {L' : Type w} [Membership P' L'] (s' α' : ℕ),
        [IsIncompleteGeometry P' L' s' ((2 ^ h + 1) * (2 ^ m - 1)) α'] →
        IsEmpty (Γ' ≃g lineGraph P' L')) ∧
      (∀ {P' : Type w} {L' : Type v} [Membership P' L'] (s' α' : ℕ),
        [IsIncompleteGeometry P' L' s' ((2 ^ h + 1) * (2 ^ m - 1)) α'] →
        IsEmpty (Γ' ≃g lineGraph P' L')) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 h
  have hne0 : h ≠ 0 := by omega
  have hfinrankF : Module.finrank (ZMod 2) F = h := GaloisField.finrank 2 hne0
  have hcardF : Nat.card F = 2 ^ h := GaloisField.card 2 h hne0
  obtain ⟨θ, A, hθ, hAdim, hAcard⟩ := exists_denniston_datum (by omega) hmh.le
  let K : Set (ℙ F (Fin 3 → F)) := dennistonProjSet θ A
  have : Fintype (TStarLine K) := Fintype.ofFinite _
  obtain ⟨Γ', dΓ', hcos, hnon1, hnon2⟩ := exists_denniston_switching_witness.{v, w}
    F θ A hh hm0 hfinrankF hcardF hAdim hAcard hθ
  let _ : DecidableRel Γ'.Adj := dΓ'
  obtain ⟨hv, hk, hlam, hmu, hs1, ht1, hαt, hαpos⟩ := denniston_srg_params hh hm0
  have hPG := isPartialGeometry_dennistonProjSet hθ A hfinrankF hAdim
  let _ : IsPartialGeometry (Fin 3 → F) (TStarLine K)
      (2 ^ h - 1) ((2 ^ h + 1) * (2 ^ m - 1)) (2 ^ m - 1) := hPG
  have : Nonempty (TStarLine K) := nonempty_lines_of_nonempty_points
    (P := Fin 3 → F) (L := TStarLine K)
    (s := 2 ^ h - 1) (t := (2 ^ h + 1) * (2 ^ m - 1))
  have hsrgΓ := IsPartialGeometry.isSRGWith_lineGraph
    (P := Fin 3 → F) (L := TStarLine K)
    (s := 2 ^ h - 1) (t := (2 ^ h + 1) * (2 ^ m - 1)) (α := 2 ^ m - 1) hαpos
  rw [hv, hk, hlam, hmu] at hsrgΓ
  have hlt := IsPartialGeometry.lineGraph_add_one_lt_card
    (P := Fin 3 → F) (L := TStarLine K)
    (s := 2 ^ h - 1) (t := (2 ^ h + 1) * (2 ^ m - 1)) (α := 2 ^ m - 1) hs1 ht1 hαt
  rw [IsPartialGeometry.fintypeCard_lines_eq
    (P := Fin 3 → F) (L := TStarLine K)
    (s := 2 ^ h - 1) (t := (2 ^ h + 1) * (2 ^ m - 1)) (α := 2 ^ m - 1) hαpos, hv, hk] at hlt
  have hmu_pos : 0 < 2 ^ h * (2 ^ m - 1) := Nat.mul_pos (Nat.two_pow_pos h) hαpos
  have hsrgΓ' := isSRGWith_of_areCospectral hsrgΓ hmu_pos hlt hcos
  exact ⟨TStarLine K, inferInstance, Γ', dΓ', hsrgΓ', isSRGWith_ne_bot hsrgΓ' hmu_pos hlt,
    hsrgΓ'.ne_top hlt, fun s' α' _ ↦ hnon1 s' α', fun s' α' _ ↦ hnon2 s' α'⟩

/-- **Generalized Corollary `cor:srg_appl` (incomplete-geometry non-isomorphism)**: for every
`h ≥ 2` and `0 < m < h`, there exists a strongly regular graph `Γ'` with parameters
`(2 ^ (2 * h) * (2 ^ (m + h) + 2 ^ m - 2 ^ h), 2 ^ h * (2 ^ h + 1) * (2 ^ m - 1),
2 ^ h * (2 ^ (m + 1) - 3), 2 ^ h * (2 ^ m - 1))` (neither edgeless nor complete) that is not
isomorphic to the line graph of any incomplete `(s', (2 ^ h + 1) * (2 ^ m - 1), α')`-geometry. -/
theorem cor_srg_appl_incomplete {h m : ℕ} (hh : 2 ≤ h) (hm0 : 0 < m) (hmh : m < h) :
    ∃ (W : Type) (_ : Fintype W) (Γ' : SimpleGraph W) (dΓ' : DecidableRel Γ'.Adj),
      (@SimpleGraph.IsSRGWith W _ Γ' dΓ'
        (2 ^ (2 * h) * (2 ^ (m + h) + 2 ^ m - 2 ^ h))
        (2 ^ h * (2 ^ h + 1) * (2 ^ m - 1))
        (2 ^ h * (2 ^ (m + 1) - 3))
        (2 ^ h * (2 ^ m - 1))) ∧
      Γ' ≠ ⊥ ∧ Γ' ≠ ⊤ ∧
      ∀ {P' : Type v} {L' : Type w} [Membership P' L'] (s' α' : ℕ),
        [IsIncompleteGeometry P' L' s' ((2 ^ h + 1) * (2 ^ m - 1)) α'] →
        IsEmpty (Γ' ≃g lineGraph P' L') := by
  obtain ⟨W, _, Γ', dΓ', hsrg, hnb, hnt, hnon, _⟩ := cor_srg_appl_incomplete_dual.{v, w} hh hm0 hmh
  exact ⟨W, inferInstance, Γ', dΓ', hsrg, hnb, hnt, fun s' α' _ ↦ hnon s' α'⟩

/-- **Corollary `cor:srg_appl`**: for every `h ≥ 2` and `0 < m < h`, there exists a strongly regular
graph `Γ'` (neither edgeless nor complete) with parameters
`(2 ^ (2 * h) * (2 ^ (m + h) + 2 ^ m - 2 ^ h), 2 ^ h * (2 ^ h + 1) * (2 ^ m - 1),
2 ^ h * (2 ^ (m + 1) - 3), 2 ^ h * (2 ^ m - 1))` which is not isomorphic to the line graph of any
partial geometry of order `(2 ^ h - 1, (2 ^ h + 1) * (2 ^ m - 1), 2 ^ m - 1)`. -/
theorem cor_srg_appl {h m : ℕ} (hh : 2 ≤ h) (hm0 : 0 < m) (hmh : m < h) :
    ∃ (W : Type) (_ : Fintype W) (Γ' : SimpleGraph W) (dΓ' : DecidableRel Γ'.Adj),
      (@SimpleGraph.IsSRGWith W _ Γ' dΓ'
        (2 ^ (2 * h) * (2 ^ (m + h) + 2 ^ m - 2 ^ h))
        (2 ^ h * (2 ^ h + 1) * (2 ^ m - 1))
        (2 ^ h * (2 ^ (m + 1) - 3))
        (2 ^ h * (2 ^ m - 1))) ∧
      Γ' ≠ ⊥ ∧ Γ' ≠ ⊤ ∧
      ∀ {P' : Type v} {L' : Type w} [Membership P' L'],
        [IsPartialGeometry P' L' (2 ^ h - 1) ((2 ^ h + 1) * (2 ^ m - 1)) (2 ^ m - 1)] →
        IsEmpty (Γ' ≃g lineGraph P' L') := by
  obtain ⟨W, _, Γ', dΓ', hsrg, hnb, hnt, hnon⟩ := cor_srg_appl_incomplete.{v, w} hh hm0 hmh
  exact ⟨W, inferInstance, Γ', dΓ', hsrg, hnb, hnt,
    fun {P' L'} _ _ ↦ hnon (2 ^ h - 1) (2 ^ m - 1)⟩

/-- **Abstract `pointGraph` statement (`main.tex`, lines 74–81)**: for every `h ≥ 2` and
`0 < m < h`, there exists a strongly regular graph `Γ'` with parameters
`(2 ^ (2 * h) * (2 ^ (m + h) + 2 ^ m - 2 ^ h), 2 ^ h * (2 ^ h + 1) * (2 ^ m - 1),
2 ^ h * (2 ^ (m + 1) - 3), 2 ^ h * (2 ^ m - 1))` (neither edgeless nor complete) which is not
isomorphic to the point graph of any partial geometry of order
`((2 ^ h + 1) * (2 ^ m - 1), 2 ^ h - 1, 2 ^ m - 1)`. -/
theorem abstract_non_geometric_pointGraph {h m : ℕ} (hh : 2 ≤ h) (hm0 : 0 < m) (hmh : m < h) :
    ∃ (W : Type) (_ : Fintype W) (Γ' : SimpleGraph W) (dΓ' : DecidableRel Γ'.Adj),
      (@SimpleGraph.IsSRGWith W _ Γ' dΓ'
        (2 ^ (2 * h) * (2 ^ (m + h) + 2 ^ m - 2 ^ h))
        (2 ^ h * (2 ^ h + 1) * (2 ^ m - 1))
        (2 ^ h * (2 ^ (m + 1) - 3))
        (2 ^ h * (2 ^ m - 1))) ∧
      Γ' ≠ ⊥ ∧ Γ' ≠ ⊤ ∧
      ∀ {P' : Type v} {L' : Type w} [Membership P' L'],
        [IsPartialGeometry P' L' ((2 ^ h + 1) * (2 ^ m - 1)) (2 ^ h - 1) (2 ^ m - 1)] →
        IsEmpty (Γ' ≃g pointGraph P' L') := by
  obtain ⟨W, _, Γ', dΓ', hsrg, hnb, hnt, hnon⟩ := cor_srg_appl_incomplete.{w, v} hh hm0 hmh
  refine ⟨W, inferInstance, Γ', dΓ', hsrg, hnb, hnt, fun {P' L'} _ _ ↦ ⟨fun e ↦ ?_⟩⟩
  let _ : IsIncompleteGeometry (Configuration.Dual L') (Configuration.Dual P')
      (2 ^ h - 1) ((2 ^ h + 1) * (2 ^ m - 1)) (2 ^ m - 1) := inferInstance
  exact (hnon (2 ^ h - 1) (2 ^ m - 1)).false (e.trans (lineGraphDualIsoPointGraph P' L').symm)

/-- Unconditional existence of Denniston maximal-arc partial geometries `T_2^*(K)` over `GF(2^h)`
with parameters `(2 ^ h - 1, (2 ^ h + 1) * (2 ^ m - 1), 2 ^ m - 1)` for `1 ≤ h` and `m ≤ h`. -/
theorem exists_denniston_partialGeometry {h m : ℕ} (hh : 1 ≤ h) (hm : m ≤ h) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (K : Set (ℙ F (Fin 3 → F))),
      Nat.card F = 2 ^ h ∧
      Nat.card K = (2 ^ h + 1) * (2 ^ m - 1) + 1 ∧
      IsPartialGeometry (Fin 3 → F) (TStarLine K)
        (2 ^ h - 1) ((2 ^ h + 1) * (2 ^ m - 1)) (2 ^ m - 1) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfinrankF : Module.finrank (ZMod 2) (GaloisField 2 h) = h :=
    GaloisField.finrank 2 (by omega)
  obtain ⟨θ, A, hθ, hAdim, _⟩ := exists_denniston_datum hh hm
  exact ⟨GaloisField 2 h, inferInstance, Fintype.ofFinite _, dennistonProjSet θ A,
    GaloisField.card 2 h (by omega), natCard_dennistonProjSet_eq hθ A hfinrankF hAdim,
    isPartialGeometry_dennistonProjSet hθ A hfinrankF hAdim⟩

/-- Unconditional existence of Denniston `m = 1` thick generalized quadrangles `T_2^*(K)` over
`GF(2^h)` of order `(2 ^ h - 1, 2 ^ h + 1)` for `2 ≤ h`. -/
theorem exists_denniston_generalizedQuadrangle {h : ℕ} (hh : 2 ≤ h) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (K : Set (ℙ F (Fin 3 → F))),
      Nat.card F = 2 ^ h ∧
      IsPartialGeometry (Fin 3 → F) (TStarLine K) (2 ^ h - 1) (2 ^ h + 1) 1 ∧
      Configuration.IsGeneralizedQuadrangle (Fin 3 → F) (TStarLine K) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfinrankF : Module.finrank (ZMod 2) (GaloisField 2 h) = h :=
    GaloisField.finrank 2 (by omega)
  obtain ⟨θ, A, hθ, hAdim, _⟩ := exists_denniston_datum (by omega) (by omega : 1 ≤ h)
  obtain ⟨hPG, hGQ⟩ :=
    isGeneralizedQuadrangle_dennistonProjSet hθ A hfinrankF hAdim hh
  exact ⟨GaloisField 2 h, inferInstance, Fintype.ofFinite _, dennistonProjSet θ A,
    GaloisField.card 2 h (by omega), hPG, hGQ⟩

/-- Concrete non-vacuity witness (`(h, m) = (2, 1)`, `GQ(3, 5)`): there exists a strongly regular
graph `srg(96, 20, 4, 4)` (neither edgeless nor complete) that is neither the line graph of a
partial geometry of order `(3, 5, 1)` nor the point graph of a partial geometry of order
`(5, 3, 1)`. -/
theorem gq35_non_geometric_witness :
    ∃ (W : Type) (_ : Fintype W) (Γ' : SimpleGraph W) (dΓ' : DecidableRel Γ'.Adj),
      (@SimpleGraph.IsSRGWith W _ Γ' dΓ' 96 20 4 4) ∧
      Γ' ≠ ⊥ ∧ Γ' ≠ ⊤ ∧
      (∀ {P' : Type v} {L' : Type w} [Membership P' L'],
        [IsPartialGeometry P' L' 3 5 1] → IsEmpty (Γ' ≃g lineGraph P' L')) ∧
      (∀ {P' : Type v} {L' : Type w} [Membership P' L'],
        [IsPartialGeometry P' L' 5 3 1] → IsEmpty (Γ' ≃g pointGraph P' L')) := by
  obtain ⟨W, _, Γ', dΓ', hsrg, hnb, hnt, hnon1, hnon2⟩ :=
    cor_srg_appl_incomplete_dual.{v, w} (h := 2) (m := 1) (by omega) (by omega) (by omega)
  norm_num at hsrg
  have h5 : (2 ^ 2 + 1) * (2 ^ 1 - 1) = 5 := by norm_num
  rw [h5] at hnon1 hnon2
  refine ⟨W, inferInstance, Γ', dΓ', hsrg, hnb, hnt,
    fun {P' L'} _ _ ↦ hnon1 3 1, fun {P' L'} _ _ ↦ ⟨fun e ↦ ?_⟩⟩
  let _ : IsIncompleteGeometry (Configuration.Dual L') (Configuration.Dual P')
      3 5 1 := inferInstance
  exact (hnon2 3 1).false (e.trans (lineGraphDualIsoPointGraph P' L').symm)

end CorollarySRGAppl

end Papers.arxiv_2204_09355
end
