module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xueru Wu, Yao Ma, and Liangyun Chen, "Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems", arXiv:2210.04589 (v1), https://arxiv.org/abs/2210.04589. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_04589.NijenhuisDeformation
import Mathlib.Tactic.Abel

/-!
# Cohomology of Relative Rota–Baxter Operators on Leibniz Triple Systems

Formalization of the cohomology of relative Rota–Baxter operators in Section 4 of
*Deformations of relative Rota-Baxter operators on Leibniz Triple Systems* (`arXiv:2210.04589v1`),
together with the universal Bianchi identities for the Rota–Baxter defect:

- Coboundary operators `∂¹`, `∂³₁`, `∂³₂` (`relRBCoboundary1`, `relRBCoboundary3₁`,
  `relRBCoboundary3₂`), their expanded Section 4 formulas (`relRBCoboundary1_apply`,
  `relRBCoboundary3₁_apply`, `relRBCoboundary3₂_apply`), cocycle submodules `Z¹_T(V, L)` and
  `Z³_T(V, L)` (`relRBCocycle1`, `relRBCocycle3`), and cohomology modules `H¹_T(V, L)` and
  `H³_T(V, L)` (`RelRBCohomology1`, `RelRBCohomology3`).
- Inner `1`-cocycles `δ(a, b)` (`innerCocycle`) and Proposition 4.4
  (`innerCocycle_mem_cocycle1`), together with the submodule `innerCocycleSubmodule` and the
  reduced first cohomology quotient `ReducedCohomology1 = Z¹_T(V, L) / span_R {δ(a, b)}`
  (needed for the repaired statements in Section 5; see `README.md#formalization-notes`).
- The trilinear Rota–Baxter defect `D_S` (`rbDefectTriple`) of an arbitrary `R`-linear map
  `S : V →ₗ[R] L` and its universal Bianchi identities (`rbDefect_bianchi₁`,
  `rbDefect_bianchi₂`).

## Main declarations

- `Papers.arxiv_2210_04589.relRBCoboundary1`,
  `Papers.arxiv_2210_04589.relRBCoboundary3₁`,
  `Papers.arxiv_2210_04589.relRBCoboundary3₂`,
  `Papers.arxiv_2210_04589.relRBCocycle1`,
  `Papers.arxiv_2210_04589.relRBCocycle3`,
  `Papers.arxiv_2210_04589.RelRBCohomology1`,
  `Papers.arxiv_2210_04589.RelRBCohomology3`,
  `Papers.arxiv_2210_04589.mkRelRBCohomology3`.
- `Papers.arxiv_2210_04589.innerCocycle`,
  `Papers.arxiv_2210_04589.innerCocycle_mem_cocycle1`,
  `Papers.arxiv_2210_04589.innerCocycleSubmodule`,
  `Papers.arxiv_2210_04589.ReducedCohomology1`,
  `Papers.arxiv_2210_04589.mkReducedCohomology1`.
- `Papers.arxiv_2210_04589.rbDefectTriple`,
  `Papers.arxiv_2210_04589.rbDefect_bianchi₁`,
  `Papers.arxiv_2210_04589.rbDefect_bianchi₂`.

## Source correspondence

- `main.tex`, Section 4 (lines 521–589):
  `relRBCoboundary1`, `relRBCoboundary1_apply`, `relRBCoboundary3₁`,
  `relRBCoboundary3₁_apply`, `relRBCoboundary3₂`, `relRBCoboundary3₂_apply`,
  `relRBCocycle1`, `relRBCocycle3`, `RelRBCohomology1`, `RelRBCohomology3`.
- Section 4, Proposition 4.4 (lines 591–640): `innerCocycle`, `innerCocycle_mem_cocycle1`,
  `innerCocycleSubmodule`, `ReducedCohomology1`, `mkReducedCohomology1`.

## Formalization Notes

None (the reduced quotient `ReducedCohomology1` provides the ambient cohomology group used to
repair Theorems 5.4 and 5.10 in downstream deformation files; see `README.md#formalization-notes`).
-/

public section

universe u v w

namespace Papers.arxiv_2210_04589

open LeibnizTriple LeibnizTriple.Algebra

section Cohomology

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-! ### Coboundaries and cohomology of a relative Rota–Baxter operator -/

/-- `1`-coboundary operator `∂¹ : C¹_T(V, L) →ₗ[R] C³_T(V, L)` of the relative Rota–Baxter
operator `T`. -/
abbrev relRBCoboundary1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : Rep.Cochain1 R V L →ₗ[R] Rep.Cochain3 R V L :=
  (inducedRep ρ hT).coboundary1

/-- First component `∂³₁ : C³_T(V, L) →ₗ[R] C⁵_T(V, L)` of the `3`-coboundary operator of
`T`. -/
abbrev relRBCoboundary3₁ {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : Rep.Cochain3 R V L →ₗ[R] Rep.Cochain5 R V L :=
  (inducedRep ρ hT).coboundary3₁

/-- Second component `∂³₂ : C³_T(V, L) →ₗ[R] C⁵_T(V, L)` of the `3`-coboundary operator of
`T`. -/
abbrev relRBCoboundary3₂ {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : Rep.Cochain3 R V L →ₗ[R] Rep.Cochain5 R V L :=
  (inducedRep ρ hT).coboundary3₂

/-- Explicit formula for the `1`-coboundary `∂¹ f (v₁, v₂, v₃)`. -/
theorem relRBCoboundary1_apply {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (f : Rep.Cochain1 R V L) (v₁ v₂ v₃ : V) :
    relRBCoboundary1 ρ hT f v₁ v₂ v₃ =
      𝒯.triple (f v₁) (T v₂) (T v₃) - T (ρ.l (f v₁) (T v₂) v₃ + ρ.m (f v₁) (T v₃) v₂) +
      (𝒯.triple (T v₁) (f v₂) (T v₃) - T (ρ.l (T v₁) (f v₂) v₃ + ρ.r (f v₂) (T v₃) v₁)) +
      (𝒯.triple (T v₁) (T v₂) (f v₃) - T (ρ.m (T v₁) (f v₃) v₂ + ρ.r (T v₂) (f v₃) v₁)) -
      f (ρ.l (T v₁) (T v₂) v₃ + ρ.m (T v₁) (T v₃) v₂ + ρ.r (T v₂) (T v₃) v₁) := by
  rw [relRBCoboundary1, Rep.coboundary1_apply, inducedRep_r, inducedRep_m, inducedRep_l,
    inducedLTS_triple]
  simp only [map_add]
  abel

/-- Explicit expanded formula for the first `3`-coboundary component `∂³₁ g`. -/
theorem relRBCoboundary3₁_apply {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (g : Rep.Cochain3 R V L) (v₁ v₂ v₃ v₄ v₅ : V) :
    relRBCoboundary3₁ ρ hT g v₁ v₂ v₃ v₄ v₅ =
      g v₁ v₂ (ρ.l (T v₃) (T v₄) v₅) + g v₁ v₂ (ρ.m (T v₃) (T v₅) v₄) +
        g v₁ v₂ (ρ.r (T v₄) (T v₅) v₃) -
      g (ρ.l (T v₁) (T v₂) v₃) v₄ v₅ - g (ρ.m (T v₁) (T v₃) v₂) v₄ v₅ -
        g (ρ.r (T v₂) (T v₃) v₁) v₄ v₅ +
      g (ρ.l (T v₁) (T v₂) v₄) v₃ v₅ + g (ρ.m (T v₁) (T v₄) v₂) v₃ v₅ +
        g (ρ.r (T v₂) (T v₄) v₁) v₃ v₅ +
      g (ρ.l (T v₁) (T v₂) v₅) v₃ v₄ + g (ρ.m (T v₁) (T v₅) v₂) v₃ v₄ +
        g (ρ.r (T v₂) (T v₅) v₁) v₃ v₄ -
      g (ρ.l (T v₁) (T v₂) v₅) v₄ v₃ - g (ρ.m (T v₁) (T v₅) v₂) v₄ v₃ -
        g (ρ.r (T v₂) (T v₅) v₁) v₄ v₃ +
      𝒯.triple (T v₁) (T v₂) (g v₃ v₄ v₅) -
        T (ρ.r (T v₂) (g v₃ v₄ v₅) v₁ + ρ.m (T v₁) (g v₃ v₄ v₅) v₂) -
      𝒯.triple (g v₁ v₂ v₃) (T v₄) (T v₅) +
        T (ρ.l (g v₁ v₂ v₃) (T v₄) v₅ + ρ.m (g v₁ v₂ v₃) (T v₅) v₄) +
      𝒯.triple (g v₁ v₂ v₄) (T v₃) (T v₅) -
        T (ρ.l (g v₁ v₂ v₄) (T v₃) v₅ + ρ.m (g v₁ v₂ v₄) (T v₅) v₃) +
      𝒯.triple (g v₁ v₂ v₅) (T v₃) (T v₄) -
        T (ρ.l (g v₁ v₂ v₅) (T v₃) v₄ + ρ.m (g v₁ v₂ v₅) (T v₄) v₃) -
      𝒯.triple (g v₁ v₂ v₅) (T v₄) (T v₃) +
        T (ρ.l (g v₁ v₂ v₅) (T v₄) v₃ + ρ.m (g v₁ v₂ v₅) (T v₃) v₄) := by
  rw [relRBCoboundary3₁, Rep.coboundary3₁_apply]
  simp only [inducedLTS_triple, inducedRep_l, inducedRep_r, map_add, LinearMap.add_apply]
  abel

/-- Explicit expanded formula for the second `3`-coboundary component `∂³₂ g`. -/
theorem relRBCoboundary3₂_apply {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (g : Rep.Cochain3 R V L) (v₁ v₂ v₃ v₄ v₅ : V) :
    relRBCoboundary3₂ ρ hT g v₁ v₂ v₃ v₄ v₅ =
      g v₁ (ρ.l (T v₂) (T v₃) v₄) v₅ + g v₁ (ρ.m (T v₂) (T v₄) v₃) v₅ +
        g v₁ (ρ.r (T v₃) (T v₄) v₂) v₅ -
      g (ρ.l (T v₁) (T v₂) v₃) v₄ v₅ - g (ρ.m (T v₁) (T v₃) v₂) v₄ v₅ -
        g (ρ.r (T v₂) (T v₃) v₁) v₄ v₅ +
      g (ρ.l (T v₁) (T v₃) v₂) v₄ v₅ + g (ρ.m (T v₁) (T v₂) v₃) v₄ v₅ +
        g (ρ.r (T v₃) (T v₂) v₁) v₄ v₅ +
      g (ρ.l (T v₁) (T v₄) v₂) v₃ v₅ + g (ρ.m (T v₁) (T v₂) v₄) v₃ v₅ +
        g (ρ.r (T v₄) (T v₂) v₁) v₃ v₅ -
      g (ρ.l (T v₁) (T v₄) v₃) v₂ v₅ - g (ρ.m (T v₁) (T v₃) v₄) v₂ v₅ -
        g (ρ.r (T v₄) (T v₃) v₁) v₂ v₅ +
      𝒯.triple (T v₁) (g v₂ v₃ v₄) (T v₅) -
        T (ρ.l (T v₁) (g v₂ v₃ v₄) v₅ + ρ.r (g v₂ v₃ v₄) (T v₅) v₁) -
      𝒯.triple (g v₁ v₂ v₃) (T v₄) (T v₅) +
        T (ρ.l (g v₁ v₂ v₃) (T v₄) v₅ + ρ.m (g v₁ v₂ v₃) (T v₅) v₄) +
      𝒯.triple (g v₁ v₃ v₂) (T v₄) (T v₅) -
        T (ρ.l (g v₁ v₃ v₂) (T v₄) v₅ + ρ.m (g v₁ v₃ v₂) (T v₅) v₄) +
      𝒯.triple (g v₁ v₄ v₂) (T v₃) (T v₅) -
        T (ρ.l (g v₁ v₄ v₂) (T v₃) v₅ + ρ.m (g v₁ v₄ v₂) (T v₅) v₃) -
      𝒯.triple (g v₁ v₄ v₃) (T v₂) (T v₅) +
        T (ρ.l (g v₁ v₄ v₃) (T v₂) v₅ + ρ.m (g v₁ v₄ v₃) (T v₅) v₂) := by
  rw [relRBCoboundary3₂, Rep.coboundary3₂_apply]
  simp only [inducedLTS_triple, inducedRep_m, inducedRep_r, map_add, LinearMap.add_apply]
  abel

/-- Square-zero identity `∂³₁ ∘ ∂¹ = 0` for relative Rota–Baxter cohomology. -/
theorem relRBCoboundary3₁_coboundary1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) (f : Rep.Cochain1 R V L) :
    relRBCoboundary3₁ ρ hT (relRBCoboundary1 ρ hT f) = 0 :=
  (inducedRep ρ hT).coboundary3₁_coboundary1 f

/-- Square-zero identity `∂³₂ ∘ ∂¹ = 0` for relative Rota–Baxter cohomology. -/
theorem relRBCoboundary3₂_coboundary1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) (f : Rep.Cochain1 R V L) :
    relRBCoboundary3₂ ρ hT (relRBCoboundary1 ρ hT f) = 0 :=
  (inducedRep ρ hT).coboundary3₂_coboundary1 f

/-- Space of `1`-cocycles `Z¹_T(V, L)` of `T`. -/
abbrev relRBCocycle1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : Submodule R (Rep.Cochain1 R V L) :=
  (inducedRep ρ hT).cocycle1

/-- Membership characterization for `1`-cocycles of `T`. -/
theorem mem_relRBCocycle1_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) {f : Rep.Cochain1 R V L} :
    f ∈ relRBCocycle1 ρ hT ↔ relRBCoboundary1 ρ hT f = 0 :=
  Rep.mem_cocycle1_iff (inducedRep ρ hT)

/-- Space of `3`-cocycles `Z³_T(V, L)` of `T`. -/
abbrev relRBCocycle3 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : Submodule R (Rep.Cochain3 R V L) :=
  (inducedRep ρ hT).cocycle3

/-- Membership characterization for `3`-cocycles of `T`. -/
theorem mem_relRBCocycle3_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) {g : Rep.Cochain3 R V L} :
    g ∈ relRBCocycle3 ρ hT ↔
      relRBCoboundary3₁ ρ hT g = 0 ∧ relRBCoboundary3₂ ρ hT g = 0 :=
  Rep.mem_cocycle3_iff (inducedRep ρ hT)

/-- First cohomology module `H¹_T(V, L) = Z¹_T(V, L)` of `T`. -/
abbrev RelRBCohomology1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : Type (max v w) :=
  (inducedRep ρ hT).Cohomology1

/-- Third cohomology module `H³_T(V, L) = Z³_T(V, L) / B³_T(V, L)` of `T`. -/
abbrev RelRBCohomology3 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : Type (max v w) :=
  (inducedRep ρ hT).Cohomology3

/-- Quotient projection `Z³_T(V, L) →ₗ[R] H³_T(V, L)`. -/
abbrev mkRelRBCohomology3 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) :
    relRBCocycle3 ρ hT →ₗ[R] RelRBCohomology3 ρ hT :=
  (inducedRep ρ hT).mkCohomology3

/-- A `3`-cocycle of `T` represents zero in `H³_T(V, L)` if and only if it is a
`1`-coboundary. -/
theorem mkRelRBCohomology3_eq_zero_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) (g : relRBCocycle3 ρ hT) :
    mkRelRBCohomology3 ρ hT g = 0 ↔
      ∃ f : Rep.Cochain1 R V L, relRBCoboundary1 ρ hT f = g.1 :=
  Rep.mkCohomology3_eq_zero_iff (inducedRep ρ hT) g

/-- Two `3`-cocycles of `T` represent the same class in `H³_T(V, L)` if and only if their
difference is a `1`-coboundary. -/
theorem mkRelRBCohomology3_eq_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) (g₁ g₂ : relRBCocycle3 ρ hT) :
    mkRelRBCohomology3 ρ hT g₁ = mkRelRBCohomology3 ρ hT g₂ ↔
      ∃ f : Rep.Cochain1 R V L, relRBCoboundary1 ρ hT f = g₁.1 - g₂.1 :=
  Rep.mkCohomology3_eq_iff (inducedRep ρ hT) g₁ g₂

end Cohomology

section InnerCocycles

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-! ### Inner `1`-cocycles and reduced first cohomology -/

/-- The inner `1`-cochain `δ(a, b) : V →ₗ[R] L` defined for `a, b ∈ L` by
`δ(a, b) v = T (r(a, b) v) - T (r(b, a) v) - {T v, a, b} + {T v, b, a}`. -/
def innerCocycle {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L) (a b : L) :
    V →ₗ[R] L :=
  (𝒯.innerRightDeriv a b).comp T - T.comp (ρ.r b a - ρ.r a b)

/-- Definitional unfolding of `innerCocycle`. -/
theorem innerCocycle_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L)
    (a b : L) :
    innerCocycle ρ T a b = (𝒯.innerRightDeriv a b).comp T - T.comp (ρ.r b a - ρ.r a b) := by
  rfl

@[simp]
theorem innerCocycle_apply {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L)
    (a b : L) (v : V) :
    innerCocycle ρ T a b v =
      T (ρ.r a b v) - T (ρ.r b a v) - 𝒯.triple (T v) a b + 𝒯.triple (T v) b a := by
  simp only [innerCocycle, LinearMap.sub_apply, LinearMap.comp_apply, innerRightDeriv_apply,
    map_sub]
  abel

/-- For any relative Rota–Baxter operator `T` and any `a, b ∈ L`, the map `δ(a, b)` is a
`1`-cocycle in `Z¹_T(V, L)`. -/
theorem innerCocycle_mem_cocycle1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (a b : L) :
    innerCocycle ρ T a b ∈ relRBCocycle1 ρ hT := by
  rw [relRBCocycle1, Rep.mem_cocycle1_iff]
  ext v₁ v₂ v₃
  set DL : L →ₗ[R] L := 𝒯.innerRightDeriv a b
  set DV : V →ₗ[R] V := ρ.r b a - ρ.r a b
  have hdef : ∀ v : V, innerCocycle ρ T a b v = DL (T v) - T (DV v) := fun _ ↦ rfl
  simp only [Rep.coboundary1_apply, inducedRep_r, inducedRep_m, inducedRep_l, inducedLTS_triple,
    LinearMap.zero_apply, hdef, map_sub]
  have hderL : DL (𝒯.triple (T v₁) (T v₂) (T v₃)) =
      𝒯.triple (DL (T v₁)) (T v₂) (T v₃) + 𝒯.triple (T v₁) (DL (T v₂)) (T v₃) +
        𝒯.triple (T v₁) (T v₂) (DL (T v₃)) :=
    (𝒯.isDerivation_iff DL).mp (𝒯.isDerivation_innerRightDeriv a b) (T v₁) (T v₂) (T v₃)
  have hder_l := ρ.innerRightDeriv_l a b (T v₁) (T v₂) v₃
  have hder_m := ρ.innerRightDeriv_m a b (T v₁) (T v₃) v₂
  have hder_r := ρ.innerRightDeriv_r a b (T v₂) (T v₃) v₁
  have hT_iff := (isRelRotaBaxter_iff ρ T).mp hT
  have hT0 := hT_iff v₁ v₂ v₃
  have hT1 := hT_iff (DV v₁) v₂ v₃
  have hT2 := hT_iff v₁ (DV v₂) v₃
  have hT3 := hT_iff v₁ v₂ (DV v₃)
  have hDL_T :
      DL (T (ρ.l (T v₁) (T v₂) v₃ + ρ.m (T v₁) (T v₃) v₂ + ρ.r (T v₂) (T v₃) v₁)) =
        𝒯.triple (DL (T v₁)) (T v₂) (T v₃) + 𝒯.triple (T v₁) (DL (T v₂)) (T v₃) +
          𝒯.triple (T v₁) (T v₂) (DL (T v₃)) := by
    rw [← hT0, hderL]
  have hDV_sum :
      DV (ρ.l (T v₁) (T v₂) v₃ + ρ.m (T v₁) (T v₃) v₂ + ρ.r (T v₂) (T v₃) v₁) =
        (ρ.l (DL (T v₁)) (T v₂) v₃ + ρ.l (T v₁) (DL (T v₂)) v₃ +
          ρ.l (T v₁) (T v₂) (DV v₃)) +
        (ρ.m (DL (T v₁)) (T v₃) v₂ + ρ.m (T v₁) (DL (T v₃)) v₂ +
          ρ.m (T v₁) (T v₃) (DV v₂)) +
        (ρ.r (DL (T v₂)) (T v₃) v₁ + ρ.r (T v₂) (DL (T v₃)) v₁ +
          ρ.r (T v₂) (T v₃) (DV v₁)) := by
    simp only [map_add]
    rw [hder_l, hder_m, hder_r]
  rw [hDL_T, hDV_sum, hT1, hT2, hT3]
  simp only [map_add]
  abel

/-- The submodule of inner `1`-cocycles inside `Z¹_T(V, L)` generated by all `δ(a, b)` for
`a, b ∈ L`. -/
def innerCocycleSubmodule {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : Submodule R (relRBCocycle1 ρ hT) :=
  Submodule.span R { f : relRBCocycle1 ρ hT | ∃ a b : L, f.1 = innerCocycle ρ T a b }

/-- Definitional unfolding of `innerCocycleSubmodule`. -/
theorem innerCocycleSubmodule_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) :
    innerCocycleSubmodule ρ hT =
      Submodule.span R { f : relRBCocycle1 ρ hT | ∃ a b : L, f.1 = innerCocycle ρ T a b } := by
  rfl

/-- The reduced first cohomology module `Z¹_T(V, L) / span_R {δ(a, b) | a, b ∈ L}` obtained by
quotienting `1`-cocycles by inner `1`-cocycles. -/
@[expose]
def ReducedCohomology1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : Type (max v w) :=
  (relRBCocycle1 ρ hT) ⧸ innerCocycleSubmodule ρ hT

/-- Additive group structure on `ReducedCohomology1`. -/
instance instAddCommGroupReducedCohomology1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) : AddCommGroup (ReducedCohomology1 ρ hT) :=
  Submodule.Quotient.addCommGroup _

/-- `R`-module structure on `ReducedCohomology1`. -/
instance instModuleReducedCohomology1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) : Module R (ReducedCohomology1 ρ hT) :=
  Submodule.Quotient.module _

/-- Quotient projection `Z¹_T(V, L) →ₗ[R] ReducedCohomology1 ρ hT`. -/
def mkReducedCohomology1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) : relRBCocycle1 ρ hT →ₗ[R] ReducedCohomology1 ρ hT :=
  Submodule.mkQ (innerCocycleSubmodule ρ hT)

/-- A `1`-cocycle has trivial reduced class if and only if it belongs to
`innerCocycleSubmodule`. -/
theorem mkReducedCohomology1_eq_zero_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) (f : relRBCocycle1 ρ hT) :
    mkReducedCohomology1 ρ hT f = 0 ↔ f ∈ innerCocycleSubmodule ρ hT := by
  change Submodule.Quotient.mk f = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero _

/-- Two `1`-cocycles have the same reduced class if and only if their difference belongs to
`innerCocycleSubmodule`. -/
theorem mkReducedCohomology1_eq_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) (f₁ f₂ : relRBCocycle1 ρ hT) :
    mkReducedCohomology1 ρ hT f₁ = mkReducedCohomology1 ρ hT f₂ ↔
      f₁ - f₂ ∈ innerCocycleSubmodule ρ hT := by
  rw [← sub_eq_zero, ← map_sub, mkReducedCohomology1_eq_zero_iff]

/-- The quotient projection `mkReducedCohomology1` is surjective. -/
theorem mkReducedCohomology1_surjective {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) :
    Function.Surjective (mkReducedCohomology1 ρ hT) :=
  Submodule.mkQ_surjective (innerCocycleSubmodule ρ hT)

/-- Two `1`-cocycles whose difference equals `δ(a, b)` for some `a, b ∈ L` define the same class
in `ReducedCohomology1`. -/
theorem mkReducedCohomology1_eq_of_sub_eq_innerCocycle {𝒯 : LeibnizTriple.Algebra R L}
    (ρ : 𝒯.Rep V) {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T)
    (f₁ f₂ : relRBCocycle1 ρ hT) {a b : L} (h : f₂.1 - f₁.1 = innerCocycle ρ T a b) :
    mkReducedCohomology1 ρ hT f₁ = mkReducedCohomology1 ρ hT f₂ := by
  symm
  rw [mkReducedCohomology1_eq_iff, innerCocycleSubmodule_def]
  exact Submodule.subset_span ⟨a, b, h⟩

end InnerCocycles

section Bianchi

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-! ### Universal Bianchi identity for the Rota–Baxter defect -/

/-- The trilinear Rota–Baxter defect `D_S(u, v, w) = {S u, S v, S w} - S ({u, v, w}_S)` of an
arbitrary `R`-linear map `S : V →ₗ[R] L`. -/
def rbDefectTriple {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L) :
    Rep.Cochain3 R V L where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ 𝒯.triple (S u) (S v) (S w) - S (inducedTriple ρ S u v w)
          map_add' := fun _ _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ by simp [smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub]

/-- Definitional unfolding of `rbDefectTriple`. -/
theorem rbDefectTriple_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L) :
    (fun u v w ↦ rbDefectTriple ρ S u v w) = fun u v w ↦
      𝒯.triple (S u) (S v) (S w) - S (inducedTriple ρ S u v w) := by rfl

@[simp]
theorem rbDefectTriple_apply {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L)
    (u v w : V) :
    rbDefectTriple ρ S u v w =
      𝒯.triple (S u) (S v) (S w) - S (inducedTriple ρ S u v w) := by rfl

private theorem inducedTriple_right_defect {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (S : V →ₗ[R] L) (v₁ v₂ v₃ v₄ v₅ : V) :
    let B := inducedTriple ρ S
    let D := rbDefectTriple ρ S
    B v₁ v₂ (B v₃ v₄ v₅) - B (B v₁ v₂ v₃) v₄ v₅ + B (B v₁ v₂ v₄) v₃ v₅ +
        B (B v₁ v₂ v₅) v₃ v₄ - B (B v₁ v₂ v₅) v₄ v₃ =
      -(ρ.m (S v₁) (D v₃ v₄ v₅) v₂ + ρ.r (S v₂) (D v₃ v₄ v₅) v₁) +
      (ρ.l (D v₁ v₂ v₃) (S v₄) v₅ + ρ.m (D v₁ v₂ v₃) (S v₅) v₄) -
      (ρ.l (D v₁ v₂ v₄) (S v₃) v₅ + ρ.m (D v₁ v₂ v₄) (S v₅) v₃) -
      (ρ.l (D v₁ v₂ v₅) (S v₃) v₄ + ρ.m (D v₁ v₂ v₅) (S v₄) v₃) +
      (ρ.l (D v₁ v₂ v₅) (S v₄) v₃ + ρ.m (D v₁ v₂ v₅) (S v₃) v₄) := by
  dsimp only
  have hS : ∀ x y z : V,
      S (inducedTriple ρ S x y z) = 𝒯.triple (S x) (S y) (S z) - rbDefectTriple ρ S x y z :=
    fun x y z ↦ by simp only [rbDefectTriple_apply]; abel
  have ht1 : inducedTriple ρ S v₁ v₂ (inducedTriple ρ S v₃ v₄ v₅) =
      ρ.l (S v₁) (S v₂) (ρ.l (S v₃) (S v₄) v₅) +
      ρ.l (S v₁) (S v₂) (ρ.m (S v₃) (S v₅) v₄) +
      ρ.l (S v₁) (S v₂) (ρ.r (S v₄) (S v₅) v₃) +
      (ρ.m (S v₁) (𝒯.triple (S v₃) (S v₄) (S v₅)) v₂ -
        ρ.m (S v₁) (rbDefectTriple ρ S v₃ v₄ v₅) v₂) +
      (ρ.r (S v₂) (𝒯.triple (S v₃) (S v₄) (S v₅)) v₁ -
        ρ.r (S v₂) (rbDefectTriple ρ S v₃ v₄ v₅) v₁) := by
    rw [inducedTriple_apply, inducedTriple_apply (v := v₄), map_add, map_add]
    have hS345 := hS v₃ v₄ v₅
    have hm : ρ.m (S v₁) (S (ρ.l (S v₃) (S v₄) v₅ + ρ.m (S v₃) (S v₅) v₄ +
        ρ.r (S v₄) (S v₅) v₃)) v₂ =
        ρ.m (S v₁) (𝒯.triple (S v₃) (S v₄) (S v₅)) v₂ -
          ρ.m (S v₁) (rbDefectTriple ρ S v₃ v₄ v₅) v₂ := by
      rw [← inducedTriple_apply, hS345, map_sub, LinearMap.sub_apply]
    have hr : ρ.r (S v₂) (S (ρ.l (S v₃) (S v₄) v₅ + ρ.m (S v₃) (S v₅) v₄ +
        ρ.r (S v₄) (S v₅) v₃)) v₁ =
        ρ.r (S v₂) (𝒯.triple (S v₃) (S v₄) (S v₅)) v₁ -
          ρ.r (S v₂) (rbDefectTriple ρ S v₃ v₄ v₅) v₁ := by
      rw [← inducedTriple_apply, hS345, map_sub, LinearMap.sub_apply]
    rw [hm, hr]
  have h_left : ∀ a b c x y : V,
      inducedTriple ρ S (inducedTriple ρ S a b c) x y =
        ρ.l (𝒯.triple (S a) (S b) (S c)) (S x) y -
          ρ.l (rbDefectTriple ρ S a b c) (S x) y +
        ρ.m (𝒯.triple (S a) (S b) (S c)) (S y) x -
          ρ.m (rbDefectTriple ρ S a b c) (S y) x +
        ρ.r (S x) (S y) (ρ.l (S a) (S b) c) +
        ρ.r (S x) (S y) (ρ.m (S a) (S c) b) +
        ρ.r (S x) (S y) (ρ.r (S b) (S c) a) := by
    intro a b c x y
    rw [inducedTriple_apply, hS a b c, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      map_sub, LinearMap.sub_apply, LinearMap.sub_apply, inducedTriple_apply, map_add, map_add]
    abel
  rw [ht1, h_left v₁ v₂ v₃ v₄ v₅, h_left v₁ v₂ v₄ v₃ v₅, h_left v₁ v₂ v₅ v₃ v₄,
    h_left v₁ v₂ v₅ v₄ v₃]
  have h6 := ρ.ax6 (S v₁) (S v₂) (S v₃) (S v₄) v₅
  have h7 := ρ.ax7 (S v₁) (S v₂) (S v₃) (S v₅) v₄
  have h8 := ρ.ax8 (S v₁) (S v₂) (S v₄) (S v₅) v₃
  have h9 := ρ.ax9 (S v₁) (S v₃) (S v₄) (S v₅) v₂
  have h10 := ρ.ax10 (S v₂) (S v₃) (S v₄) (S v₅) v₁
  rw [h6, h7, h8, h9, h10]
  abel

private theorem inducedTriple_mid_defect {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (S : V →ₗ[R] L) (v₁ v₂ v₃ v₄ v₅ : V) :
    let B := inducedTriple ρ S
    let D := rbDefectTriple ρ S
    B v₁ (B v₂ v₃ v₄) v₅ - B (B v₁ v₂ v₃) v₄ v₅ + B (B v₁ v₃ v₂) v₄ v₅ +
        B (B v₁ v₄ v₂) v₃ v₅ - B (B v₁ v₄ v₃) v₂ v₅ =
      -(ρ.l (S v₁) (D v₂ v₃ v₄) v₅ + ρ.r (D v₂ v₃ v₄) (S v₅) v₁) +
      (ρ.l (D v₁ v₂ v₃) (S v₄) v₅ + ρ.m (D v₁ v₂ v₃) (S v₅) v₄) -
      (ρ.l (D v₁ v₃ v₂) (S v₄) v₅ + ρ.m (D v₁ v₃ v₂) (S v₅) v₄) -
      (ρ.l (D v₁ v₄ v₂) (S v₃) v₅ + ρ.m (D v₁ v₄ v₂) (S v₅) v₃) +
      (ρ.l (D v₁ v₄ v₃) (S v₂) v₅ + ρ.m (D v₁ v₄ v₃) (S v₅) v₂) := by
  dsimp only
  have hS : ∀ x y z : V,
      S (inducedTriple ρ S x y z) = 𝒯.triple (S x) (S y) (S z) - rbDefectTriple ρ S x y z :=
    fun x y z ↦ by simp only [rbDefectTriple_apply]; abel
  have ht1 : inducedTriple ρ S v₁ (inducedTriple ρ S v₂ v₃ v₄) v₅ =
      ρ.l (S v₁) (𝒯.triple (S v₂) (S v₃) (S v₄)) v₅ -
        ρ.l (S v₁) (rbDefectTriple ρ S v₂ v₃ v₄) v₅ +
      ρ.m (S v₁) (S v₅) (ρ.l (S v₂) (S v₃) v₄) +
      ρ.m (S v₁) (S v₅) (ρ.m (S v₂) (S v₄) v₃) +
      ρ.m (S v₁) (S v₅) (ρ.r (S v₃) (S v₄) v₂) +
      ρ.r (𝒯.triple (S v₂) (S v₃) (S v₄)) (S v₅) v₁ -
        ρ.r (rbDefectTriple ρ S v₂ v₃ v₄) (S v₅) v₁ := by
    rw [inducedTriple_apply, hS v₂ v₃ v₄, map_sub, LinearMap.sub_apply, inducedTriple_apply,
      map_add, map_add, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
    abel
  have h_left : ∀ a b c x y : V,
      inducedTriple ρ S (inducedTriple ρ S a b c) x y =
        ρ.l (𝒯.triple (S a) (S b) (S c)) (S x) y -
          ρ.l (rbDefectTriple ρ S a b c) (S x) y +
        ρ.m (𝒯.triple (S a) (S b) (S c)) (S y) x -
          ρ.m (rbDefectTriple ρ S a b c) (S y) x +
        ρ.r (S x) (S y) (ρ.l (S a) (S b) c) +
        ρ.r (S x) (S y) (ρ.m (S a) (S c) b) +
        ρ.r (S x) (S y) (ρ.r (S b) (S c) a) := by
    intro a b c x y
    rw [inducedTriple_apply, hS a b c, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      map_sub, LinearMap.sub_apply, LinearMap.sub_apply, inducedTriple_apply, map_add, map_add]
    abel
  rw [ht1, h_left v₁ v₂ v₃ v₄ v₅, h_left v₁ v₃ v₂ v₄ v₅, h_left v₁ v₄ v₂ v₃ v₅,
    h_left v₁ v₄ v₃ v₂ v₅]
  have h1 := ρ.ax1 (S v₁) (S v₂) (S v₃) (S v₄) v₅
  have h2 := ρ.ax2 (S v₁) (S v₂) (S v₃) (S v₅) v₄
  have h3 := ρ.ax3 (S v₁) (S v₂) (S v₄) (S v₅) v₃
  have h4 := ρ.ax4 (S v₁) (S v₃) (S v₄) (S v₅) v₂
  have h5 := ρ.ax5 (S v₂) (S v₃) (S v₄) (S v₅) v₁
  rw [h1, h2, h3, h4, h5]
  abel

/-- Universal first Bianchi identity for the Rota–Baxter defect `D_S` of an arbitrary `R`-linear
map `S : V →ₗ[R] L`: the formal `∂³₁`-expression evaluated on `D_S` vanishes identically. -/
theorem rbDefect_bianchi₁ {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L)
    (v₁ v₂ v₃ v₄ v₅ : V) :
    let B := inducedTriple ρ S
    let D := rbDefectTriple ρ S
    D v₁ v₂ (B v₃ v₄ v₅) - D (B v₁ v₂ v₃) v₄ v₅ + D (B v₁ v₂ v₄) v₃ v₅ +
      D (B v₁ v₂ v₅) v₃ v₄ - D (B v₁ v₂ v₅) v₄ v₃ + inducedL ρ S v₁ v₂ (D v₃ v₄ v₅) -
      inducedR ρ S v₄ v₅ (D v₁ v₂ v₃) + inducedR ρ S v₃ v₅ (D v₁ v₂ v₄) +
      inducedR ρ S v₃ v₄ (D v₁ v₂ v₅) - inducedR ρ S v₄ v₃ (D v₁ v₂ v₅) = 0 := by
  dsimp only
  have hS : ∀ x y z : V,
      S (inducedTriple ρ S x y z) = 𝒯.triple (S x) (S y) (S z) - rbDefectTriple ρ S x y z :=
    fun x y z ↦ by simp only [rbDefectTriple_apply]; abel
  have hV := congrArg S (inducedTriple_right_defect ρ S v₁ v₂ v₃ v₄ v₅)
  simp only [map_add, map_sub, map_neg] at hV
  have hV1 : S (inducedTriple ρ S v₁ v₂ (inducedTriple ρ S v₃ v₄ v₅)) =
      S (inducedTriple ρ S (inducedTriple ρ S v₁ v₂ v₃) v₄ v₅) -
      S (inducedTriple ρ S (inducedTriple ρ S v₁ v₂ v₄) v₃ v₅) -
      S (inducedTriple ρ S (inducedTriple ρ S v₁ v₂ v₅) v₃ v₄) +
      S (inducedTriple ρ S (inducedTriple ρ S v₁ v₂ v₅) v₄ v₃) -
      S (ρ.m (S v₁) (rbDefectTriple ρ S v₃ v₄ v₅) v₂ +
        ρ.r (S v₂) (rbDefectTriple ρ S v₃ v₄ v₅) v₁) +
      S (ρ.l (rbDefectTriple ρ S v₁ v₂ v₃) (S v₄) v₅ +
        ρ.m (rbDefectTriple ρ S v₁ v₂ v₃) (S v₅) v₄) -
      S (ρ.l (rbDefectTriple ρ S v₁ v₂ v₄) (S v₃) v₅ +
        ρ.m (rbDefectTriple ρ S v₁ v₂ v₄) (S v₅) v₃) -
      S (ρ.l (rbDefectTriple ρ S v₁ v₂ v₅) (S v₃) v₄ +
        ρ.m (rbDefectTriple ρ S v₁ v₂ v₅) (S v₄) v₃) +
      S (ρ.l (rbDefectTriple ρ S v₁ v₂ v₅) (S v₄) v₃ +
        ρ.m (rbDefectTriple ρ S v₁ v₂ v₅) (S v₃) v₄) := by
    rw [← sub_eq_zero]
    calc
      _ = (S (inducedTriple ρ S v₁ v₂ (inducedTriple ρ S v₃ v₄ v₅)) -
            S (inducedTriple ρ S (inducedTriple ρ S v₁ v₂ v₃) v₄ v₅) +
            S (inducedTriple ρ S (inducedTriple ρ S v₁ v₂ v₄) v₃ v₅) +
            S (inducedTriple ρ S (inducedTriple ρ S v₁ v₂ v₅) v₃ v₄) -
            S (inducedTriple ρ S (inducedTriple ρ S v₁ v₂ v₅) v₄ v₃)) -
          (-(S (ρ.m (S v₁) (rbDefectTriple ρ S v₃ v₄ v₅) v₂) +
              S (ρ.r (S v₂) (rbDefectTriple ρ S v₃ v₄ v₅) v₁)) +
            (S (ρ.l (rbDefectTriple ρ S v₁ v₂ v₃) (S v₄) v₅) +
              S (ρ.m (rbDefectTriple ρ S v₁ v₂ v₃) (S v₅) v₄)) -
            (S (ρ.l (rbDefectTriple ρ S v₁ v₂ v₄) (S v₃) v₅) +
              S (ρ.m (rbDefectTriple ρ S v₁ v₂ v₄) (S v₅) v₃)) -
            (S (ρ.l (rbDefectTriple ρ S v₁ v₂ v₅) (S v₃) v₄) +
              S (ρ.m (rbDefectTriple ρ S v₁ v₂ v₅) (S v₄) v₃)) +
            (S (ρ.l (rbDefectTriple ρ S v₁ v₂ v₅) (S v₄) v₃) +
              S (ρ.m (rbDefectTriple ρ S v₁ v₂ v₅) (S v₃) v₄))) := by
        simp only [map_add]; abel
      _ = 0 := sub_eq_zero.mpr hV
  simp only [rbDefectTriple_apply]
  rw [hS v₃ v₄ v₅, hS v₁ v₂ v₃, hS v₁ v₂ v₄, hS v₁ v₂ v₅]
  simp only [map_sub, LinearMap.sub_apply, 𝒯.triple_right, hV1, inducedL_apply, inducedR_apply,
    map_add]
  abel

/-- Universal second Bianchi identity for the Rota–Baxter defect `D_S` of an arbitrary `R`-linear
map `S : V →ₗ[R] L`: the formal `∂³₂`-expression evaluated on `D_S` vanishes identically. -/
theorem rbDefect_bianchi₂ {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S : V →ₗ[R] L)
    (v₁ v₂ v₃ v₄ v₅ : V) :
    let B := inducedTriple ρ S
    let D := rbDefectTriple ρ S
    D v₁ (B v₂ v₃ v₄) v₅ - D (B v₁ v₂ v₃) v₄ v₅ + D (B v₁ v₃ v₂) v₄ v₅ +
      D (B v₁ v₄ v₂) v₃ v₅ - D (B v₁ v₄ v₃) v₂ v₅ + inducedM ρ S v₁ v₅ (D v₂ v₃ v₄) -
      inducedR ρ S v₄ v₅ (D v₁ v₂ v₃) + inducedR ρ S v₄ v₅ (D v₁ v₃ v₂) +
      inducedR ρ S v₃ v₅ (D v₁ v₄ v₂) - inducedR ρ S v₂ v₅ (D v₁ v₄ v₃) = 0 := by
  dsimp only
  have hS : ∀ x y z : V,
      S (inducedTriple ρ S x y z) = 𝒯.triple (S x) (S y) (S z) - rbDefectTriple ρ S x y z :=
    fun x y z ↦ by simp only [rbDefectTriple_apply]; abel
  have hV := congrArg S (inducedTriple_mid_defect ρ S v₁ v₂ v₃ v₄ v₅)
  simp only [map_add, map_sub, map_neg] at hV
  have hV1 : S (inducedTriple ρ S v₁ (inducedTriple ρ S v₂ v₃ v₄) v₅) =
      S (inducedTriple ρ S (inducedTriple ρ S v₁ v₂ v₃) v₄ v₅) -
      S (inducedTriple ρ S (inducedTriple ρ S v₁ v₃ v₂) v₄ v₅) -
      S (inducedTriple ρ S (inducedTriple ρ S v₁ v₄ v₂) v₃ v₅) +
      S (inducedTriple ρ S (inducedTriple ρ S v₁ v₄ v₃) v₂ v₅) -
      S (ρ.l (S v₁) (rbDefectTriple ρ S v₂ v₃ v₄) v₅ +
        ρ.r (rbDefectTriple ρ S v₂ v₃ v₄) (S v₅) v₁) +
      S (ρ.l (rbDefectTriple ρ S v₁ v₂ v₃) (S v₄) v₅ +
        ρ.m (rbDefectTriple ρ S v₁ v₂ v₃) (S v₅) v₄) -
      S (ρ.l (rbDefectTriple ρ S v₁ v₃ v₂) (S v₄) v₅ +
        ρ.m (rbDefectTriple ρ S v₁ v₃ v₂) (S v₅) v₄) -
      S (ρ.l (rbDefectTriple ρ S v₁ v₄ v₂) (S v₃) v₅ +
        ρ.m (rbDefectTriple ρ S v₁ v₄ v₂) (S v₅) v₃) +
      S (ρ.l (rbDefectTriple ρ S v₁ v₄ v₃) (S v₂) v₅ +
        ρ.m (rbDefectTriple ρ S v₁ v₄ v₃) (S v₅) v₂) := by
    rw [← sub_eq_zero]
    calc
      _ = (S (inducedTriple ρ S v₁ (inducedTriple ρ S v₂ v₃ v₄) v₅) -
            S (inducedTriple ρ S (inducedTriple ρ S v₁ v₂ v₃) v₄ v₅) +
            S (inducedTriple ρ S (inducedTriple ρ S v₁ v₃ v₂) v₄ v₅) +
            S (inducedTriple ρ S (inducedTriple ρ S v₁ v₄ v₂) v₃ v₅) -
            S (inducedTriple ρ S (inducedTriple ρ S v₁ v₄ v₃) v₂ v₅)) -
          (-(S (ρ.l (S v₁) (rbDefectTriple ρ S v₂ v₃ v₄) v₅) +
              S (ρ.r (rbDefectTriple ρ S v₂ v₃ v₄) (S v₅) v₁)) +
            (S (ρ.l (rbDefectTriple ρ S v₁ v₂ v₃) (S v₄) v₅) +
              S (ρ.m (rbDefectTriple ρ S v₁ v₂ v₃) (S v₅) v₄)) -
            (S (ρ.l (rbDefectTriple ρ S v₁ v₃ v₂) (S v₄) v₅) +
              S (ρ.m (rbDefectTriple ρ S v₁ v₃ v₂) (S v₅) v₄)) -
            (S (ρ.l (rbDefectTriple ρ S v₁ v₄ v₂) (S v₃) v₅) +
              S (ρ.m (rbDefectTriple ρ S v₁ v₄ v₂) (S v₅) v₃)) +
            (S (ρ.l (rbDefectTriple ρ S v₁ v₄ v₃) (S v₂) v₅) +
              S (ρ.m (rbDefectTriple ρ S v₁ v₄ v₃) (S v₅) v₂))) := by
        simp only [map_add]; abel
      _ = 0 := sub_eq_zero.mpr hV
  simp only [rbDefectTriple_apply]
  rw [hS v₂ v₃ v₄, hS v₁ v₂ v₃, hS v₁ v₃ v₂, hS v₁ v₄ v₂, hS v₁ v₄ v₃]
  simp only [map_sub, LinearMap.sub_apply, 𝒯.triple_mid, hV1, inducedM_apply, inducedR_apply,
    map_add]
  abel

end Bianchi

attribute [nolint defsWithUnderscore]
  ReducedCohomology1 RelRBCohomology1 RelRBCohomology3 innerCocycle innerCocycleSubmodule
  instAddCommGroupReducedCohomology1 instModuleReducedCohomology1 mkReducedCohomology1
  mkRelRBCohomology3 rbDefectTriple relRBCoboundary1 relRBCoboundary3₁ relRBCoboundary3₂
  relRBCocycle1 relRBCocycle3

end Papers.arxiv_2210_04589
