module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goldwyn Millar, Michel Kulhandjian,
   Ayse Alaca, Saban Alaca, Claude D'Amours, Halim Yanikomeroglu, "Low-Density Spreading
   Design Based on an Algebraic Scheme for NOMA Systems", arXiv:2201.00204 (v1),
   https://arxiv.org/abs/2201.00204. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Configuration.ProjectiveQuadric
public import Papers.arxiv_2201_00204.Quadrics
public import Papers.arxiv_2201_00204.SingerProjectivePlane

import Mathlib.FieldTheory.Finite.Basic

/-!
# Projective Conic Realization of Arasu's Quadrics on $\mathbb{P}(\mathbb{F}_q^3)$

This module bridges the combinatorial Singer-index quadric results in
`Papers.arxiv_2201_00204.Quadrics` to genuine ternary quadratic forms
(`Configuration.IsNondegenerateConic`) in $\mathbb{P}(\mathbb{F}_q^3)$ for Section IV.C
(lines 698–764) of Millar, Kulhandjian, A. Alaca, S. Alaca, D'Amours, and Yanikomeroglu,
*Low-Density Spreading Design Based on an Algebraic Scheme for NOMA Systems*
(`arXiv:2201.00204v1`):

- `conicIndexSet` and `isProjectiveOval_conicIndexSet`: pullback of the projective zero locus
  `Projectivization.projectiveQuadric Qform` under `singerPointEquiv b hord`, proving that every
  non-degenerate projective conic induces a projective oval in the Singer incidence matrix.
- `theorem_intersectthm_projectiveConic`: **Theorem IV.3** (, lines 761–763)
  stated directly for non-degenerate projective conics in $\mathbb{P}(\mathbb{F}_q^3)$, with line
  intersection sizes in $\{0, 1, 2\}$ and exact multiplicities $A = (q^2 - q)/2$, $B = q + 1$,
  $C = (q^2 + q)/2$.
- `arasuQuadraticForm`, `isNondegenerateConic_arasuQuadraticForm`, and
  `arasu_theorem_projectiveConic`: **Theorem IV.2** (Arasu et al., lines 711–712) realizing the
  rescaled Singer trace set as the projective zero locus of a genuine non-degenerate ternary
  quadratic form over $\mathbb{F}_q$ in both even and odd characteristic.
- `i13_arasuQuadraticForm_witness`: concrete $q = 3, r = 7$ instantiation on `F27` and `f27Basis`
  recovering `i13QuadricSet = {0, 7, 8, 11}` and line multiplicities $(3, 4, 6)$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_00204.conicIndexSet`
- `Papers.arxiv_2201_00204.isProjectiveOval_conicIndexSet`
- `Papers.arxiv_2201_00204.theorem_intersectthm_projectiveConic`
- `Papers.arxiv_2201_00204.arasuQuadraticForm`
- `Papers.arxiv_2201_00204.isNondegenerateConic_arasuQuadraticForm`
- `Papers.arxiv_2201_00204.arasu_theorem_projectiveConic`
- `Papers.arxiv_2201_00204.i13_arasuQuadraticForm_witness`

## Source correspondence

- `LDS_Algebraic_Letters.tex`:
  - Section IV.C, Theorem IV.2 (lines 708–732): `arasuQuadraticForm`,
    `isNondegenerateConic_arasuQuadraticForm`,
    `singerPointEquiv_mem_conicSet_arasuQuadraticForm_iff`,
    `conicIndexSet_arasuQuadraticForm_eq`, `arasu_theorem_projectiveConic`,
    `i13_arasuQuadraticForm_witness`.
  - Section IV.C, Theorem IV.3  (lines 761–763): `conicIndexSet`,
    `conicLineInterSize_singerLineEquiv_eq`, `conicLineMultiplicity_eq_lineQuadricMultiplicity`,
    `isProjectiveOval_conicIndexSet`, `theorem_intersectthm_projectiveConic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_00204

open Finset
open scoped LinearAlgebra.Projectivization

/-! ### Connection to Genuine Projective Conics `Configuration.IsNondegenerateConic` -/

section ProjectiveConicBridge

private lemma card_base_gt_one' {F : Type*} [Field F] [Fintype F] : 1 < Fintype.card F :=
  Fintype.one_lt_card

private lemma card_ext_eq_cube' {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (b : Module.Basis (Fin 3) F E) :
    Fintype.card E = Fintype.card F ^ 3 := by
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]

private lemma exists_ringChar_pow_card' (F : Type*) [Field F] [Fintype F] :
    ∃ k : ℕ, Nat.Prime (ringChar F) ∧ 0 < k ∧ Fintype.card F = (ringChar F) ^ k := by
  rcases FiniteField.card F (ringChar F) with ⟨n, hp, hcard⟩
  have hpos : 0 < (n : ℕ) := by
    by_contra h0
    have hn0 : (n : ℕ) = 0 := by omega
    rw [hn0, pow_zero] at hcard
    have := card_base_gt_one' (F := F)
    omega
  exact ⟨n, hp, hpos, hcard⟩

private lemma singerTraceIncidenceMatrix_isProjectivePlane {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    IsProjectivePlaneIncidenceMatrix (Fintype.card F)
      (singerTraceIncidenceMatrix (Fintype.card F) α) := by
  classical
  cases nonempty_fintype E
  rcases exists_ringChar_pow_card' F with ⟨k, hp, hk, hq_eq⟩
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP E (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
  exact (singer_theorem_circulant_incidenceMatrix (ringChar F) hk hq_eq hord
    (card_ext_eq_cube' b)).2.1

/-- Singer index set in `ZMod (q ^ 2 + q + 1)` corresponding to the projective zero locus
`Projectivization.projectiveQuadric Qform` in $\mathbb{P}(\mathbb{F}_q^3)$ under
`singerPointEquiv b hord`. -/
noncomputable def conicIndexSet {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (Qform : QuadraticForm F (Fin 3 → F)) :
    Finset (ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) := by
  classical
  exact Finset.univ.filter
    (fun i ↦ singerPointEquiv b hord i ∈ Projectivization.projectiveQuadric Qform)

/-- Definitional unfolding of `conicIndexSet`. -/
lemma conicIndexSet_def {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (Qform : QuadraticForm F (Fin 3 → F)) :
    conicIndexSet b hord Qform =
      @Finset.filter _
        (fun i ↦ singerPointEquiv b hord i ∈ Projectivization.projectiveQuadric Qform)
        (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `conicIndexSet b hord Qform`. -/
@[simp, grind =]
lemma mem_conicIndexSet_iff {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    {Qform : QuadraticForm F (Fin 3 → F)}
    {i : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)} :
    i ∈ conicIndexSet b hord Qform ↔
      singerPointEquiv b hord i ∈ Projectivization.projectiveQuadric Qform := by
  simp [conicIndexSet]

private lemma card_conicIndexSet_eq_card_conicFinset {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (Qform : QuadraticForm F (Fin 3 → F)) :
    #(conicIndexSet b hord Qform) = (Configuration.conicFinset Qform).card := by
  refine Finset.card_bij (fun i _ ↦ singerPointEquiv b hord i) ?_ ?_ ?_
  · intro i hi
    rw [Configuration.mem_conicFinset_iff]
    exact (mem_conicIndexSet_iff b hord).mp hi
  · intro i₁ _ i₂ _ h
    exact (singerPointEquiv b hord).injective h
  · intro p hp
    refine ⟨(singerPointEquiv b hord).symm p, ?_, (singerPointEquiv b hord).apply_symm_apply p⟩
    rw [mem_conicIndexSet_iff, (singerPointEquiv b hord).apply_symm_apply]
    exact Configuration.mem_conicFinset_iff.mp hp

/-- The geometric intersection size of `singerLineEquiv b hord j` with
`Projectivization.projectiveQuadric Qform` in $\mathbb{P}(\mathbb{F}_q^3)$ coincides with the
combinatorial line-quadric intersection size `lineQuadricInterSize` for
`conicIndexSet b hord Qform`. -/
theorem conicLineInterSize_singerLineEquiv_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (Qform : QuadraticForm F (Fin 3 → F))
    (j : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    Configuration.conicLineInterSize Qform (singerLineEquiv b hord j) =
      lineQuadricInterSize (singerTraceIncidenceMatrix (Fintype.card F) α)
        (conicIndexSet b hord Qform) j := by
  classical
  rw [Configuration.conicLineInterSize_def, lineQuadricInterSize_def,
    singerTraceIncidenceMatrix_def]
  simp only [circulantIncidenceMatrix_apply, sum_boole, Nat.cast_id]
  symm
  refine Finset.card_bij (fun i _ ↦ singerPointEquiv b hord i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Configuration.mem_conicFinset_iff.mpr ((mem_conicIndexSet_iff b hord).mp hi.1), ?_⟩
    exact (singerPointEquiv_mem_singerLineEquiv_iff b hord i j).mpr hi.2
  · intro i₁ _ i₂ _ h
    exact (singerPointEquiv b hord).injective h
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨(singerPointEquiv b hord).symm p, ?_, (singerPointEquiv b hord).apply_symm_apply p⟩
    rw [Finset.mem_filter, mem_conicIndexSet_iff, (singerPointEquiv b hord).apply_symm_apply]
    refine ⟨Configuration.mem_conicFinset_iff.mp hp.1, ?_⟩
    exact (singerPointEquiv_mem_singerLineEquiv_iff b hord _ j).mp
      (by rw [(singerPointEquiv b hord).apply_symm_apply]; exact hp.2)

/-- Line intersection multiplicities of a ternary quadratic form `Qform` in
$\mathbb{P}(\mathbb{F}_q^3)$ agree with `lineQuadricMultiplicity` on `conicIndexSet b hord Qform`.
-/
theorem conicLineMultiplicity_eq_lineQuadricMultiplicity {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (Qform : QuadraticForm F (Fin 3 → F)) (m : ℕ) :
    Configuration.conicLineMultiplicity Qform m =
      lineQuadricMultiplicity (singerTraceIncidenceMatrix (Fintype.card F) α)
        (conicIndexSet b hord Qform) m := by
  let instF : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofEquiv _ (singerLineEquiv b hord)
  let _ : Fintype (ℙ F (Fin 3 → F)) := instF
  rw [Configuration.conicLineMultiplicity_eq_card_filter instF Qform m,
    lineQuadricMultiplicity_def]
  symm
  refine Finset.card_bij (fun j _ ↦ singerLineEquiv b hord j) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _,
      (conicLineInterSize_singerLineEquiv_eq b hord Qform j).trans hj.2⟩
  · intro j₁ _ j₂ _ h
    exact (singerLineEquiv b hord).injective h
  · intro l hl
    rw [Finset.mem_filter] at hl
    refine ⟨(singerLineEquiv b hord).symm l, ?_, (singerLineEquiv b hord).apply_symm_apply l⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← conicLineInterSize_singerLineEquiv_eq b hord Qform,
      (singerLineEquiv b hord).apply_symm_apply]
    exact hl.2

/-- Every non-degenerate projective conic `Qform` in $\mathbb{P}(\mathbb{F}_q^3)$ induces a
projective oval `IsProjectiveOval` in the Singer incidence matrix. -/
theorem isProjectiveOval_conicIndexSet {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    {Qform : QuadraticForm F (Fin 3 → F)} (hQ : Configuration.IsNondegenerateConic Qform) :
    IsProjectiveOval (Fintype.card F) (singerTraceIncidenceMatrix (Fintype.card F) α)
      (conicIndexSet b hord Qform) := by
  refine ⟨singerTraceIncidenceMatrix_isProjectivePlane b hord, ?_, ?_⟩
  · rw [card_conicIndexSet_eq_card_conicFinset b hord Qform, Configuration.card_conicFinset_eq hQ]
  · intro j
    change lineQuadricInterSize (singerTraceIncidenceMatrix (Fintype.card F) α)
      (conicIndexSet b hord Qform) j ≤ 2
    rw [← conicLineInterSize_singerLineEquiv_eq b hord Qform j]
    have hmem := Configuration.conicLineInterSize_mem_zero_one_two hQ (singerLineEquiv b hord j)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega

/-- **Theorem IV.3 (, lines 761–763) on $\mathbb{P}(\mathbb{F}_q^3)$**:
every line in $\mathbb{P}(\mathbb{F}_q^3)$ meets a non-degenerate projective conic `Qform` in `0`,
`1`, or `2` points, with multiplicities $A = (q^2 - q) / 2$, $B = q + 1$, and
$C = (q^2 + q) / 2$. -/
theorem theorem_intersectthm_projectiveConic {F : Type*} [Field F] [Fintype F]
    {Qform : QuadraticForm F (Fin 3 → F)} (hQ : Configuration.IsNondegenerateConic Qform) :
    (∀ l : ℙ F (Fin 3 → F), Configuration.conicLineInterSize Qform l ∈ ({0, 1, 2} : Finset ℕ)) ∧
      Configuration.conicLineMultiplicity Qform 0 = (Fintype.card F ^ 2 - Fintype.card F) / 2 ∧
      Configuration.conicLineMultiplicity Qform 1 = Fintype.card F + 1 ∧
      Configuration.conicLineMultiplicity Qform 2 = (Fintype.card F ^ 2 + Fintype.card F) / 2 :=
  ⟨Configuration.conicLineInterSize_mem_zero_one_two hQ,
   Configuration.conicLineMultiplicity_zero hQ,
   Configuration.conicLineMultiplicity_one hQ,
   Configuration.conicLineMultiplicity_two hQ⟩

private lemma galoisTraceBase_add {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (x y : E) :
    galoisTraceBase b hord (x + y) = galoisTraceBase b hord x + galoisTraceBase b hord y := by
  apply (algebraMap F E).injective
  rcases exists_ringChar_pow_card' F with ⟨k, hp, _, hq_eq⟩
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP E (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
  simp only [map_add, algebraMap_galoisTraceBase, hq_eq]
  exact galoisTrace_add (ringChar F) k x y

private lemma galoisTraceBase_smul {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (c : F) (x : E) :
    galoisTraceBase b hord (algebraMap F E c * x) = c * galoisTraceBase b hord x := by
  apply (algebraMap F E).injective
  simp only [map_mul, algebraMap_galoisTraceBase]
  exact galoisTrace_smul_subfield (by rw [← map_pow, FiniteField.pow_card]) x

private lemma ringChar_eq_two_of_even_card {F : Type*} [Field F] [Fintype F]
    (heven : Even (Fintype.card F)) : ringChar F = 2 := by
  rcases exists_ringChar_pow_card' F with ⟨k, hp, hk, hq_eq⟩
  rw [hq_eq] at heven
  exact hp.even_iff.mp ((Nat.even_pow' hk.ne').mp heven)

private lemma two_ne_zero_of_not_even_card {F : Type*} [Field F] [Fintype F]
    (hodd : ¬ Even (Fintype.card F)) : (2 : F) ≠ 0 := by
  rcases exists_ringChar_pow_card' F with ⟨k, hp, hk, hq_eq⟩
  have hp2 : ringChar F ≠ 2 := by
    rintro hp2
    apply hodd
    rw [hq_eq, hp2]
    exact (Nat.even_pow' hk.ne').mpr even_two
  have : CharP F (ringChar F) := ringChar.charP F
  rw [← Nat.cast_two, ne_eq, CharP.cast_eq_zero_iff F (ringChar F) 2]
  intro hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact hp.ne_one h1
  · exact hp2 h2

private lemma arasu_add_pow_q_add_one {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (heven : Even (Fintype.card F)) (x y : E) :
    (x + y) ^ (Fintype.card F + 1) =
      x ^ (Fintype.card F + 1) + y ^ (Fintype.card F + 1) +
        (x ^ Fintype.card F * y + x * y ^ Fintype.card F) := by
  rcases exists_ringChar_pow_card' F with ⟨k, hp, _, hq_eq⟩
  have hp2 := ringChar_eq_two_of_even_card heven
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP E (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
  calc (x + y) ^ (Fintype.card F + 1)
      = (x + y) ^ Fintype.card F * (x + y) := by rw [pow_succ]
    _ = (x ^ Fintype.card F + y ^ Fintype.card F) * (x + y) := by
          rw [hq_eq, add_pow_char_pow]
    _ = x ^ (Fintype.card F + 1) + y ^ (Fintype.card F + 1) +
          (x ^ Fintype.card F * y + x * y ^ Fintype.card F) := by
          simp only [pow_succ]; ring

private noncomputable def arasuCompanionEven {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] F where
  toFun u :=
    { toFun := fun v ↦
        let x := b.equivFun.symm u
        let y := b.equivFun.symm v
        galoisTraceBase b hord (x ^ Fintype.card F * y + x * y ^ Fintype.card F)
      map_add' := fun v₁ v₂ ↦ by
        rcases exists_ringChar_pow_card' F with ⟨k, hp, _, hq_eq⟩
        have : Fact (ringChar F).Prime := ⟨hp⟩
        have : CharP E (ringChar F) :=
          charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
        set x := b.equivFun.symm u
        set y₁ := b.equivFun.symm v₁
        set y₂ := b.equivFun.symm v₂
        have hy : b.equivFun.symm (v₁ + v₂) = y₁ + y₂ := map_add b.equivFun.symm v₁ v₂
        have hypow : (y₁ + y₂) ^ Fintype.card F = y₁ ^ Fintype.card F + y₂ ^ Fintype.card F := by
          rw [hq_eq, add_pow_char_pow]
        dsimp only
        rw [hy, hypow, ← galoisTraceBase_add b hord]
        congr 1
        ring
      map_smul' := fun c v ↦ by
        set x := b.equivFun.symm u
        set y := b.equivFun.symm v
        have hcy : b.equivFun.symm (c • v) = algebraMap F E c * y := by
          rw [map_smul, Algebra.smul_def]
        have hcpow : (algebraMap F E c * y) ^ Fintype.card F =
            algebraMap F E c * y ^ Fintype.card F := by
          rw [mul_pow, ← map_pow, FiniteField.pow_card]
        have harg : x ^ Fintype.card F * (algebraMap F E c * y) +
              x * (algebraMap F E c * y) ^ Fintype.card F =
            algebraMap F E c * (x ^ Fintype.card F * y + x * y ^ Fintype.card F) := by
          rw [hcpow]; ring
        dsimp only [RingHom.id_apply]
        rw [hcy, harg, galoisTraceBase_smul, smul_eq_mul] }
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    rcases exists_ringChar_pow_card' F with ⟨k, hp, _, hq_eq⟩
    have : Fact (ringChar F).Prime := ⟨hp⟩
    have : CharP E (ringChar F) :=
      charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
    set x₁ := b.equivFun.symm u₁
    set x₂ := b.equivFun.symm u₂
    set y := b.equivFun.symm v
    have hx : b.equivFun.symm (u₁ + u₂) = x₁ + x₂ := map_add b.equivFun.symm u₁ u₂
    have hxpow : (x₁ + x₂) ^ Fintype.card F = x₁ ^ Fintype.card F + x₂ ^ Fintype.card F := by
      rw [hq_eq, add_pow_char_pow]
    rw [LinearMap.add_apply]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hx, hxpow, ← galoisTraceBase_add b hord]
    congr 1
    ring
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    set x := b.equivFun.symm u
    set y := b.equivFun.symm v
    have hcx : b.equivFun.symm (c • u) = algebraMap F E c * x := by
      rw [map_smul, Algebra.smul_def]
    have hcpow : (algebraMap F E c * x) ^ Fintype.card F =
        algebraMap F E c * x ^ Fintype.card F := by
      rw [mul_pow, ← map_pow, FiniteField.pow_card]
    have harg : (algebraMap F E c * x) ^ Fintype.card F * y +
          (algebraMap F E c * x) * y ^ Fintype.card F =
        algebraMap F E c * (x ^ Fintype.card F * y + x * y ^ Fintype.card F) := by
      rw [hcpow]; ring
    simp only [RingHom.id_apply]
    rw [LinearMap.smul_apply, smul_eq_mul]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hcx, harg, galoisTraceBase_smul]

private noncomputable def arasuCompanionOdd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] F where
  toFun u :=
    { toFun := fun v ↦
        galoisTraceBase b hord (2 * (b.equivFun.symm u * b.equivFun.symm v))
      map_add' := fun v₁ v₂ ↦ by
        have hv : b.equivFun.symm (v₁ + v₂) = b.equivFun.symm v₁ + b.equivFun.symm v₂ :=
          map_add b.equivFun.symm v₁ v₂
        rw [hv, ← galoisTraceBase_add b hord]
        congr 1
        ring
      map_smul' := fun c v ↦ by
        have hcv : b.equivFun.symm (c • v) = algebraMap F E c * b.equivFun.symm v := by
          rw [map_smul, Algebra.smul_def]
        have harg : 2 * (b.equivFun.symm u * (algebraMap F E c * b.equivFun.symm v)) =
            algebraMap F E c * (2 * (b.equivFun.symm u * b.equivFun.symm v)) := by ring
        dsimp only [RingHom.id_apply]
        rw [hcv, harg, galoisTraceBase_smul, smul_eq_mul] }
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    have hu : b.equivFun.symm (u₁ + u₂) = b.equivFun.symm u₁ + b.equivFun.symm u₂ :=
      map_add b.equivFun.symm u₁ u₂
    rw [LinearMap.add_apply]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hu, ← galoisTraceBase_add b hord]
    congr 1
    ring
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    have hcu : b.equivFun.symm (c • u) = algebraMap F E c * b.equivFun.symm u := by
      rw [map_smul, Algebra.smul_def]
    have harg : 2 * ((algebraMap F E c * b.equivFun.symm u) * b.equivFun.symm v) =
        algebraMap F E c * (2 * (b.equivFun.symm u * b.equivFun.symm v)) := by ring
    simp only [RingHom.id_apply]
    rw [LinearMap.smul_apply, smul_eq_mul]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hcu, harg, galoisTraceBase_smul]

/-- The ternary quadratic form on `Fin 3 → F` realizing Arasu's quadric in
$\mathbb{P}(\mathbb{F}_q^3)$ (Theorem IV.2, lines 711–712):
$v \mapsto \mathrm{Tr}_{E/F}(x^{q+1})$ when $q$ is even, and
$v \mapsto \mathrm{Tr}_{E/F}(x^2)$ when $q$ is odd, where $x \in E$ has coordinate vector $v$ in
the basis `b`. -/
noncomputable def arasuQuadraticForm {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    QuadraticForm F (Fin 3 → F) where
  toFun v :=
    if Even (Fintype.card F) then
      galoisTraceBase b hord ((b.equivFun.symm v) ^ (Fintype.card F + 1))
    else
      galoisTraceBase b hord ((b.equivFun.symm v) ^ 2)
  toFun_smul a v := by
    have hav : b.equivFun.symm (a • v) = algebraMap F E a * b.equivFun.symm v := by
      rw [map_smul, Algebra.smul_def]
    by_cases heven : Even (Fintype.card F)
    · simp only [heven, ↓reduceIte, hav, mul_pow, smul_eq_mul]
      have hapow : (algebraMap F E a) ^ (Fintype.card F + 1) = algebraMap F E (a * a) := by
        rw [pow_succ, ← map_pow, FiniteField.pow_card, ← map_mul]
      rw [hapow, galoisTraceBase_smul]
    · simp only [heven, ↓reduceIte, hav, mul_pow, smul_eq_mul]
      have hapow : (algebraMap F E a) ^ 2 = algebraMap F E (a * a) := by
        rw [sq, ← map_mul]
      rw [hapow, galoisTraceBase_smul]
  exists_companion' := by
    by_cases heven : Even (Fintype.card F)
    · refine ⟨arasuCompanionEven b hord, fun u v ↦ ?_⟩
      simp only [heven, ↓reduceIte, arasuCompanionEven, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_add b.equivFun.symm, arasu_add_pow_q_add_one heven, galoisTraceBase_add b hord,
        galoisTraceBase_add b hord]
    · refine ⟨arasuCompanionOdd b hord, fun u v ↦ ?_⟩
      simp only [heven, ↓reduceIte, arasuCompanionOdd, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : (b.equivFun.symm (u + v)) ^ 2 =
          (b.equivFun.symm u) ^ 2 + (b.equivFun.symm v) ^ 2 +
            2 * (b.equivFun.symm u * b.equivFun.symm v) := by
        rw [map_add b.equivFun.symm]; ring
      rw [hsq, galoisTraceBase_add b hord, galoisTraceBase_add b hord]

/-- Definitional unfolding of `arasuQuadraticForm`. -/
lemma arasuQuadraticForm_def {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    (arasuQuadraticForm b hord : (Fin 3 → F) → F) = fun v ↦
      if Even (Fintype.card F) then
        galoisTraceBase b hord ((b.equivFun.symm v) ^ (Fintype.card F + 1))
      else
        galoisTraceBase b hord ((b.equivFun.symm v) ^ 2) := by
  rfl

/-- Pointwise evaluation of `arasuQuadraticForm`. -/
@[simp, grind =]
lemma arasuQuadraticForm_apply {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (v : Fin 3 → F) :
    arasuQuadraticForm b hord v =
      if Even (Fintype.card F) then
        galoisTraceBase b hord ((b.equivFun.symm v) ^ (Fintype.card F + 1))
      else
        galoisTraceBase b hord ((b.equivFun.symm v) ^ 2) := by
  rfl

private lemma polar_arasuQuadraticForm_even {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (heven : Even (Fintype.card F)) (u v : Fin 3 → F) :
    QuadraticMap.polar (arasuQuadraticForm b hord) u v =
      galoisTraceBase b hord
        ((b.equivFun.symm u) ^ Fintype.card F * b.equivFun.symm v +
          b.equivFun.symm u * (b.equivFun.symm v) ^ Fintype.card F) := by
  simp only [QuadraticMap.polar, arasuQuadraticForm_apply, heven, ↓reduceIte]
  rw [map_add b.equivFun.symm, arasu_add_pow_q_add_one heven, galoisTraceBase_add b hord,
    galoisTraceBase_add b hord]
  ring

private lemma polar_arasuQuadraticForm_odd {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    (hodd : ¬ Even (Fintype.card F)) (u v : Fin 3 → F) :
    QuadraticMap.polar (arasuQuadraticForm b hord) u v =
      galoisTraceBase b hord (2 * (b.equivFun.symm u * b.equivFun.symm v)) := by
  simp only [QuadraticMap.polar, arasuQuadraticForm_apply, hodd, ↓reduceIte]
  have hsq : (b.equivFun.symm (u + v)) ^ 2 =
      (b.equivFun.symm u) ^ 2 + (b.equivFun.symm v) ^ 2 +
        2 * (b.equivFun.symm u * b.equivFun.symm v) := by
    rw [map_add b.equivFun.symm]; ring
  rw [hsq, galoisTraceBase_add b hord, galoisTraceBase_add b hord]
  ring

/-- `arasuQuadraticForm b hord` defines a non-degenerate projective conic in
$\mathbb{P}(\mathbb{F}_q^3)$ in every characteristic (both $q$ even and $q$ odd). -/
theorem isNondegenerateConic_arasuQuadraticForm {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    Configuration.IsNondegenerateConic (arasuQuadraticForm b hord) := by
  classical
  cases nonempty_fintype E
  rcases exists_ringChar_pow_card' F with ⟨k, hp, hk, hq_eq⟩
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP E (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
  have hm : 1 < Fintype.card F ^ 2 + Fintype.card F + 1 := by
    have := card_base_gt_one' (F := F); nlinarith
  obtain ⟨z₀, hz₀⟩ :=
    exists_galoisTrace_ne_zero (card_base_gt_one' (F := F)) hm hord (card_ext_eq_cube' b)
  by_cases heven : Even (Fintype.card F)
  · have hp2 : ringChar F = 2 := ringChar_eq_two_of_even_card heven
    have hchar2 : ∀ z : E, z + z = 0 := fun z ↦ by
      have h20 : (2 : E) = 0 := by
        rw [← Nat.cast_two, CharP.cast_eq_zero_iff E (ringChar F) 2, hp2]
      calc z + z = (2 : E) * z := (two_mul z).symm
        _ = 0 := by rw [h20, zero_mul]
    let f : E → E := fun x ↦ x ^ Fintype.card F + x ^ (Fintype.card F ^ 2)
    have hf_zero_iff : ∀ x : E, f x = 0 ↔ x ^ Fintype.card F = x := by
      intro x
      dsimp [f]
      constructor
      · intro hfx
        have h1 : x ^ (Fintype.card F ^ 2) = x ^ Fintype.card F := by
          calc x ^ (Fintype.card F ^ 2)
              = (x ^ Fintype.card F + x ^ Fintype.card F) + x ^ (Fintype.card F ^ 2) := by
                rw [hchar2, zero_add]
            _ = x ^ Fintype.card F + (x ^ Fintype.card F + x ^ (Fintype.card F ^ 2)) := by ring
            _ = x ^ Fintype.card F := by rw [hfx, add_zero]
        have hx_q3 : x ^ (Fintype.card F ^ 3) = x :=
          card_ext_eq_cube' b ▸ FiniteField.pow_card x
        have h2 : (x ^ (Fintype.card F ^ 2)) ^ Fintype.card F = x := by
          rw [← pow_mul, show Fintype.card F ^ 2 * Fintype.card F = Fintype.card F ^ 3 by ring,
            hx_q3]
        have h3 : (x ^ Fintype.card F) ^ Fintype.card F = x ^ (Fintype.card F ^ 2) := by
          rw [← pow_mul, ← sq]
        calc x ^ Fintype.card F = (x ^ Fintype.card F) ^ Fintype.card F := by rw [h3, h1]
          _ = (x ^ (Fintype.card F ^ 2)) ^ Fintype.card F := by rw [h1]
          _ = x := h2
      · intro hxq
        have hxq2 : x ^ (Fintype.card F ^ 2) = x := by rw [sq, pow_mul, hxq, hxq]
        rw [hxq, hxq2]
        exact hchar2 x
    have htr_polar : ∀ x y : E,
        galoisTrace (Fintype.card F) (x ^ Fintype.card F * y + x * y ^ Fintype.card F) =
          galoisTrace (Fintype.card F) (f x * y) := by
      intro x y
      have hy_q3 : y ^ (Fintype.card F ^ 3) = y :=
        card_ext_eq_cube' b ▸ FiniteField.pow_card y
      have hpow_eq : (x * y ^ Fintype.card F) ^ (Fintype.card F ^ 2) =
          x ^ (Fintype.card F ^ 2) * y := by
        rw [mul_pow, ← pow_mul, show Fintype.card F * Fintype.card F ^ 2 = Fintype.card F ^ 3 by
          ring, hy_q3]
      have hxy_q3 : (x * y ^ Fintype.card F) ^ (Fintype.card F ^ 3) = x * y ^ Fintype.card F :=
        card_ext_eq_cube' b ▸ FiniteField.pow_card (x * y ^ Fintype.card F)
      have hxy_q4 : ((x * y ^ Fintype.card F) ^ Fintype.card F) ^ (Fintype.card F ^ 3) =
          (x * y ^ Fintype.card F) ^ Fintype.card F :=
        card_ext_eq_cube' b ▸ FiniteField.pow_card ((x * y ^ Fintype.card F) ^ Fintype.card F)
      have htr_eq : galoisTrace (Fintype.card F) (x ^ (Fintype.card F ^ 2) * y) =
          galoisTrace (Fintype.card F) (x * y ^ Fintype.card F) := by
        rw [← hpow_eq, sq, pow_mul, galoisTrace_pow_q hxy_q4, galoisTrace_pow_q hxy_q3]
      dsimp [f]
      rw [add_mul, hq_eq, galoisTrace_add (ringChar F) k, galoisTrace_add (ringChar F) k, ← hq_eq,
        htr_eq]
    rw [Configuration.isNondegenerateConic_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have hα_not_sub : ((α ^ 1 : Eˣ) : E) ∉ traceSubfield E (Fintype.card F) := by
        rw [pow_mem_traceSubfield_iff_dvd (card_base_gt_one' (F := F)) hord 1]
        exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hm
      have hfα : f ((α ^ 1 : Eˣ) : E) ≠ 0 := by
        intro hf0
        exact hα_not_sub (mem_traceSubfield.mpr ((hf_zero_iff _).mp hf0))
      have hpol0 := LinearMap.congr_fun (LinearMap.congr_fun h0
        (b.equivFun ((α ^ 1 : Eˣ) : E))) (b.equivFun ((f ((α ^ 1 : Eˣ) : E))⁻¹ * z₀))
      rw [(arasuQuadraticForm b hord).polarBilin_apply_apply,
        polar_arasuQuadraticForm_even b hord heven,
        b.equivFun.symm_apply_apply, b.equivFun.symm_apply_apply,
        LinearMap.zero_apply, LinearMap.zero_apply, galoisTraceBase_eq_zero_iff,
        htr_polar, mul_inv_cancel_left₀ hfα] at hpol0
      exact hz₀ hpol0
    · intro v hv hQv
      set x := b.equivFun.symm v
      have hfx : f x = 0 := by
        by_contra hfx0
        have hpol0 := hv (b.equivFun ((f x)⁻¹ * z₀))
        rw [polar_arasuQuadraticForm_even b hord heven, b.equivFun.symm_apply_apply,
          galoisTraceBase_eq_zero_iff, htr_polar, mul_inv_cancel_left₀ hfx0] at hpol0
        exact hz₀ hpol0
      have hxq : x ^ Fintype.card F = x := (hf_zero_iff x).mp hfx
      have hx_pow : x ^ (Fintype.card F + 1) = x ^ 2 := by rw [pow_succ, hxq, sq]
      have htr2 : galoisTrace (Fintype.card F) (x ^ 2) = x ^ 2 := by
        have h1 : (x ^ 2) ^ Fintype.card F = x ^ 2 := by rw [sq, mul_pow, hxq]
        have h2 : (x ^ 2) ^ (Fintype.card F ^ 2) = x ^ 2 := by
          rw [sq (Fintype.card F), pow_mul, h1, h1]
        rw [galoisTrace_def, h1, h2, hchar2 (x ^ 2), zero_add]
      simp only [arasuQuadraticForm_apply, heven, ↓reduceIte,
        galoisTraceBase_eq_zero_iff] at hQv
      change galoisTrace (Fintype.card F) (x ^ (Fintype.card F + 1)) = 0 at hQv
      rw [hx_pow, htr2] at hQv
      have hx0 : x = 0 := sq_eq_zero_iff.mp hQv
      exact b.equivFun.symm.injective (hx0.trans (map_zero b.equivFun.symm).symm)
  · have h2F : (2 : F) ≠ 0 := two_ne_zero_of_not_even_card heven
    have h2E : (2 : E) ≠ 0 := by
      have h2map : algebraMap F E 2 = (2 : E) := map_ofNat (algebraMap F E) 2
      rw [← h2map]
      exact (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr h2F
    rw [Configuration.isNondegenerateConic_iff_polarBilin_nondegenerate h2F]
    intro v hv
    set x := b.equivFun.symm v
    have hx0 : x = 0 := by
      by_contra hx_ne
      have h2x : 2 * x ≠ 0 := mul_ne_zero h2E hx_ne
      have hpol0 := hv (b.equivFun ((2 * x)⁻¹ * z₀))
      rw [polar_arasuQuadraticForm_odd b hord heven, b.equivFun.symm_apply_apply,
        galoisTraceBase_eq_zero_iff, ← mul_assoc, mul_inv_cancel_left₀ h2x] at hpol0
      exact hz₀ hpol0
    exact b.equivFun.symm.injective (hx0.trans (map_zero b.equivFun.symm).symm)

/-- Point `singerPointEquiv b hord i` lies on the projective conic defined by
`arasuQuadraticForm b hord` if and only if `i ∈ arasuQuadricSet r (singerTraceSet q α)`
(Theorem IV.2, lines 711–712). -/
theorem singerPointEquiv_mem_conicSet_arasuQuadraticForm_iff {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    {r : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)}
    (hr : r * arasuInv (Fintype.card F) = 1)
    (i : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) :
    singerPointEquiv b hord i ∈
        Projectivization.projectiveQuadric (arasuQuadraticForm b hord) ↔
      i ∈ arasuQuadricSet r (singerTraceSet (Fintype.card F) α) := by
  classical
  cases nonempty_fintype E
  rw [singerPointEquiv_apply, singerPoint_def, Projectivization.mk_mem_projectiveQuadric_iff,
    arasuQuadraticForm_apply, b.equivFun.symm_apply_apply]
  by_cases heven : Even (Fintype.card F)
  · simp only [heven, ↓reduceIte, galoisTraceBase_eq_zero_iff, ← mem_traceKernel]
    rw [pow_mem_traceKernel_iff_nsmul_mem_singerTraceSet (card_base_gt_one' (F := F)) hord
      (Fintype.card F + 1) i]
    have hInv : arasuInv (Fintype.card F) =
        ((Fintype.card F + 1 : ℕ) : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) := by
      rw [arasuInv_of_even heven]; push_cast; rfl
    rw [← hInv, ← mem_arasuQuadricSet_iff hr]
  · simp only [heven, ↓reduceIte, galoisTraceBase_eq_zero_iff, ← mem_traceKernel]
    rw [pow_mem_traceKernel_iff_nsmul_mem_singerTraceSet (card_base_gt_one' (F := F)) hord 2 i]
    have hInv : arasuInv (Fintype.card F) =
        ((2 : ℕ) : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)) := by
      rw [arasuInv_of_not_even heven, Nat.cast_two]
    rw [← hInv, ← mem_arasuQuadricSet_iff hr]

/-- The Singer index set of `arasuQuadraticForm b hord` equals
`arasuQuadricSet r (singerTraceSet (Fintype.card F) α)`. -/
theorem conicIndexSet_arasuQuadraticForm_eq {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    {r : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)}
    (hr : r * arasuInv (Fintype.card F) = 1) :
    conicIndexSet b hord (arasuQuadraticForm b hord) =
      arasuQuadricSet r (singerTraceSet (Fintype.card F) α) := by
  ext i
  rw [mem_conicIndexSet_iff, singerPointEquiv_mem_conicSet_arasuQuadraticForm_iff b hord hr i]

/-- **Theorem IV.2 (Arasu et al., lines 711–712) on $\mathbb{P}(\mathbb{F}_q^3)$**: for any
finite field $F$ of cardinality $q$, cubic extension $E/F$ with basis
`b : Module.Basis (Fin 3) F E`, primitive generator `α : Eˣ` of order
`(q - 1) * (q ^ 2 + q + 1)`, and `r : ZMod (q ^ 2 + q + 1)` with `r * arasuInv q = 1`, there
exists a non-degenerate ternary quadratic form `Qform : QuadraticForm F (Fin 3 → F)`
(`Configuration.IsNondegenerateConic Qform`) whose projective zero locus in
$\mathbb{P}(\mathbb{F}_q^3)$ under `singerPointEquiv b hord` has incidence vector
`quadricIncidenceVec (arasuQuadricSet r (singerTraceSet q α))` and satisfies the `r * i` row-entry
rule relative to the first column of `singerTraceIncidenceMatrix q α`. -/
theorem arasu_theorem_projectiveConic {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [DecidableEq E] [Algebra F E] (b : Module.Basis (Fin 3) F E) {α : Eˣ}
    (hord : orderOf α = (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1))
    {r : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1)}
    (hr : r * arasuInv (Fintype.card F) = 1) :
    ∃ Qform : QuadraticForm F (Fin 3 → F),
      Configuration.IsNondegenerateConic Qform ∧
      conicIndexSet b hord Qform = arasuQuadricSet r (singerTraceSet (Fintype.card F) α) ∧
      quadricIncidenceVec (conicIndexSet b hord Qform) =
        quadricIncidenceVec (arasuQuadricSet r (singerTraceSet (Fintype.card F) α)) ∧
      (∀ i : ZMod (Fintype.card F ^ 2 + Fintype.card F + 1),
        quadricIncidenceVec (conicIndexSet b hord Qform) (r * i) =
          singerTraceIncidenceMatrix (Fintype.card F) α i 0) := by
  refine ⟨arasuQuadraticForm b hord, isNondegenerateConic_arasuQuadraticForm b hord,
    conicIndexSet_arasuQuadraticForm_eq b hord hr, ?_, ?_⟩
  · rw [conicIndexSet_arasuQuadraticForm_eq b hord hr]
  · intro i
    rw [conicIndexSet_arasuQuadraticForm_eq b hord hr, singerTraceIncidenceMatrix_def]
    exact quadricIncidenceVec_arasuQuadricSet_mul hr (singerTraceSet (Fintype.card F) α) i

/-- Concrete instantiation of Theorem IV.2 (`arasuQuadraticForm`) for $q = 3, r = 7$ on `F27` and
`f27Basis`: `arasuQuadraticForm` is a non-degenerate conic in $\mathbb{P}(\mathbb{F}_3^3)$ whose
Singer index set is `i13QuadricSet = {0, 7, 8, 11}`, of cardinality `4`, with line intersection
multiplicities `(3, 4, 6)` (lines 732 and 761–763). -/
theorem i13_arasuQuadraticForm_witness :
    let hord26 : orderOf f27AlphaUnit =
        (Fintype.card (ZMod 3) - 1) *
          (Fintype.card (ZMod 3) ^ 2 + Fintype.card (ZMod 3) + 1) :=
      orderOf_f27AlphaUnit
    let Qform := arasuQuadraticForm f27Basis hord26
    Configuration.IsNondegenerateConic Qform ∧
      conicIndexSet f27Basis hord26 Qform = i13QuadricSet ∧
      (Configuration.conicFinset Qform).card = 4 ∧
      Configuration.conicLineMultiplicity Qform 0 = 3 ∧
      Configuration.conicLineMultiplicity Qform 1 = 4 ∧
      Configuration.conicLineMultiplicity Qform 2 = 6 := by
  intro hord26 Qform
  have hQ : Configuration.IsNondegenerateConic Qform :=
    isNondegenerateConic_arasuQuadraticForm f27Basis hord26
  have hr7 : (7 : ZMod (Fintype.card (ZMod 3) ^ 2 + Fintype.card (ZMod 3) + 1)) *
      arasuInv (Fintype.card (ZMod 3)) = 1 := by
    decide
  have hidx : conicIndexSet f27Basis hord26 Qform = i13QuadricSet := by
    rw [conicIndexSet_arasuQuadraticForm_eq f27Basis hord26 hr7, i13QuadricSet_def,
      ← singerTraceSet_f27_eq_i13FirstColSet]
    rfl
  refine ⟨hQ, hidx, ?_, ?_, ?_, ?_⟩
  · rw [Configuration.card_conicFinset_eq hQ, ZMod.card]
  · rw [Configuration.conicLineMultiplicity_zero hQ, ZMod.card]; norm_num
  · rw [Configuration.conicLineMultiplicity_one hQ, ZMod.card]
  · rw [Configuration.conicLineMultiplicity_two hQ, ZMod.card]; norm_num

end ProjectiveConicBridge

end Papers.arxiv_2201_00204
