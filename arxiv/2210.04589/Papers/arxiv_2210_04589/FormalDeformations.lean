module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xueru Wu, Yao Ma, and Liangyun Chen, "Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems", arXiv:2210.04589 (v1), https://arxiv.org/abs/2210.04589. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_04589.Cohomology
public import Papers.arxiv_2210_04589.FormalSeries
import Mathlib.Tactic.Abel

/-!
# Formal Deformations of Relative Rota–Baxter Operators on Leibniz Triple Systems

Formalization of Section 5.1 of *Deformations of relative Rota-Baxter operators on Leibniz Triple
Systems* (`arXiv:2210.04589v1`), built on `FormalSeriesModule`, `formalLTS`, `formalRep`, and
`extendFormal` from `Papers.arxiv_2210_04589.FormalSeries`:

- **Formal deformations** (Definition 5.5, Eq. (5.6)): `IsFormalDeformation`,
  coefficient equations `FormalRBCoeffEq`, defect extraction `coeff_formalDefect_inl`, and
  degree-by-degree equivalence `isFormalDeformation_iff_coeff` (Eq. (5.7)).
- **Induced deformed Leibniz triple system** (Proposition 5.6): `formalDeformationInducedLTS`
  together with coefficient formulas `coeff_formalDeformation_inducedLTS` and degree-`0`
  specialization `coeff_zero_formalDeformation_inducedLTS`.
- **Infinitesimal cocycle property** (Proposition 5.7):
  `infinitesimal_mem_relRBCocycle1`.
- **Equivalence of formal deformations** (Definition 5.9, Theorem 5.10):
  `FormalDeformationEquiv`, exact difference identity
  `sub_eq_innerCocycle_of_formalDeformationEquiv`, and invariance in the reduced cohomology
  quotient `mkReducedCohomology1_eq_of_formalDeformationEquiv`.

## Main declarations

- `Papers.arxiv_2210_04589.IsFormalDeformation`,
  `Papers.arxiv_2210_04589.isFormalDeformation_def`,
  `Papers.arxiv_2210_04589.isFormalDeformation_iff`.
- `Papers.arxiv_2210_04589.FormalRBCoeffEq`,
  `Papers.arxiv_2210_04589.formalRBCoeffEq_def`,
  `Papers.arxiv_2210_04589.formalRBCoeffEq_iff`,
  `Papers.arxiv_2210_04589.coeff_formalDefect_inl`,
  `Papers.arxiv_2210_04589.isFormalDeformation_iff_coeff`.
- `Papers.arxiv_2210_04589.formalDeformationInducedLTS`,
  `Papers.arxiv_2210_04589.coeff_formalDeformation_inducedLTS`,
  `Papers.arxiv_2210_04589.coeff_zero_formalDeformation_inducedLTS`.
- `Papers.arxiv_2210_04589.infinitesimal_mem_relRBCocycle1`.
- `Papers.arxiv_2210_04589.FormalDeformationEquiv`,
  `Papers.arxiv_2210_04589.formalDeformationEquiv_def`,
  `Papers.arxiv_2210_04589.formalDeformationEquiv_iff`,
  `Papers.arxiv_2210_04589.sub_eq_innerCocycle_of_formalDeformationEquiv`,
  `Papers.arxiv_2210_04589.mkReducedCohomology1_eq_of_formalDeformationEquiv`.

## Source correspondence

- `main.tex`, Section 5.1, Definition 5.5 (Eq. (5.6))
  and Eq. (5.7): `IsFormalDeformation`, `FormalRBCoeffEq`,
  `isFormalDeformation_iff_coeff`.
- Section 5.1, Proposition 5.6: `formalDeformationInducedLTS`,
  `coeff_formalDeformation_inducedLTS`, `coeff_zero_formalDeformation_inducedLTS`.
- Section 5.1, Proposition 5.7: `infinitesimal_mem_relRBCocycle1`.
- Section 5.1, Definition 5.9 and Theorem 5.10: `FormalDeformationEquiv`,
  `sub_eq_innerCocycle_of_formalDeformationEquiv`,
  `mkReducedCohomology1_eq_of_formalDeformationEquiv`.

## Formalization Notes

- Section 5.1, Theorem 5.10 (`arXiv:2210.04589v1`): Section 4 defines `H¹_T(V, L) = Z¹_T(V, L)`
  without quotienting by inner `1`-cocycles `δ(a, b)`. Under that unquotiented definition,
  equivalent formal deformations need not have equal infinitesimals in `Z¹_T(V, L)` (see
  `README.md#formalization-notes`). Their infinitesimals satisfy `Tseq' 1 - Tseq 1 = δ(x, y)`
  (`sub_eq_innerCocycle_of_formalDeformationEquiv`), so they define the same class in
  `ReducedCohomology1 = Z¹_T(V, L) / span{δ(a, b)}`
  (`mkReducedCohomology1_eq_of_formalDeformationEquiv`).
-/

public section

universe u v w

namespace Papers.arxiv_2210_04589

open LeibnizTriple hiding Algebra
open LeibnizTriple.Algebra Finset
open scoped PowerSeries

/-! ### Formal deformations (Section 5.1) -/

section FormalDeformations

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- Definition 5.5: a sequence `Tseq : ℕ → (V →ₗ[R] L)` with `Tseq 0 = T` generates a formal
deformation `T_t = ∑_{i=0}^∞ T_i t^i` of a relative Rota–Baxter operator `T` if `extendFormal Tseq`
is a relative Rota–Baxter operator on `formalLTS 𝒯` with respect to `formalRep ρ`
(Eq. (5.6)). -/
def IsFormalDeformation {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (Tseq : ℕ → (V →ₗ[R] L)) : Prop :=
  Tseq 0 = T ∧ IsRelRotaBaxter (formalRep ρ) (extendFormal Tseq)

/-- Definitional unfolding of `IsFormalDeformation`. -/
theorem isFormalDeformation_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (Tseq : ℕ → (V →ₗ[R] L)) :
    IsFormalDeformation ρ T Tseq =
      (Tseq 0 = T ∧ IsRelRotaBaxter (formalRep ρ) (extendFormal Tseq)) := by
  rfl

/-- Equivalence characterization of `IsFormalDeformation`. -/
@[simp, grind =]
theorem isFormalDeformation_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (Tseq : ℕ → (V →ₗ[R] L)) :
    IsFormalDeformation ρ T Tseq ↔
      (Tseq 0 = T ∧ IsRelRotaBaxter (formalRep ρ) (extendFormal Tseq)) := by
  rfl

/-- The degree-`s` Rota–Baxter equation (Eq. (5.7)) for a sequence
`Tseq : ℕ → (V →ₗ[R] L)` of `R`-linear maps. -/
def FormalRBCoeffEq {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (Tseq : ℕ → (V →ₗ[R] L)) (s : ℕ) : Prop :=
  ∀ u v w : V,
    (∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
      𝒯.triple (Tseq y.1 u) (Tseq y.2 v) (Tseq x.2 w)) =
    ∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
      Tseq y.1 (ρ.l (Tseq y.2 u) (Tseq x.2 v) w +
        ρ.m (Tseq x.2 u) (Tseq y.2 w) v + ρ.r (Tseq y.2 v) (Tseq x.2 w) u)

/-- Definitional unfolding of `FormalRBCoeffEq`. -/
theorem formalRBCoeffEq_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (Tseq : ℕ → (V →ₗ[R] L)) (s : ℕ) :
    FormalRBCoeffEq ρ Tseq s =
      ∀ u v w : V,
        (∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
          𝒯.triple (Tseq y.1 u) (Tseq y.2 v) (Tseq x.2 w)) =
        ∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
          Tseq y.1 (ρ.l (Tseq y.2 u) (Tseq x.2 v) w +
            ρ.m (Tseq x.2 u) (Tseq y.2 w) v + ρ.r (Tseq y.2 v) (Tseq x.2 w) u) := by
  rfl

/-- Equivalence characterization of `FormalRBCoeffEq`. -/
theorem formalRBCoeffEq_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (Tseq : ℕ → (V →ₗ[R] L)) (s : ℕ) :
    FormalRBCoeffEq ρ Tseq s ↔
      ∀ u v w : V,
        (∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
          𝒯.triple (Tseq y.1 u) (Tseq y.2 v) (Tseq x.2 w)) =
        ∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
          Tseq y.1 (ρ.l (Tseq y.2 u) (Tseq x.2 v) w +
            ρ.m (Tseq x.2 u) (Tseq y.2 w) v + ρ.r (Tseq y.2 v) (Tseq x.2 w) u) := by
  rfl

private theorem sum_antidiagonal_double_inl
    (Tseq : ℕ → (V →ₗ[R] L)) (F : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V)) (a b c : V) (k : ℕ) :
    (∑ x ∈ antidiagonal k, ∑ y ∈ antidiagonal x.1,
      F (Tseq y.1 a) (Tseq y.2 b) ((FormalSeriesModule.inl (R := R) c).coeff x.2)) =
      ∑ y ∈ antidiagonal k, F (Tseq y.1 a) (Tseq y.2 b) c := by
  refine Finset.sum_eq_single_of_mem (k, 0) (HasAntidiagonal.mem_antidiagonal.mpr (add_zero k))
    (fun ⟨i, j⟩ hij hne ↦ ?_) |>.trans (by simp)
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  have hj : j ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
  simp [hj]

/-- Coefficient extraction for the Rota–Baxter defect of `extendFormal Tseq` on constant vectors
`u, v, w ∈ V`. -/
theorem coeff_formalDefect_inl {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (Tseq : ℕ → (V →ₗ[R] L)) (u v w : V) (s : ℕ) :
    (rbDefectTriple (formalRep ρ) (extendFormal Tseq)
        (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
        (FormalSeriesModule.inl (R := R) w)).coeff s =
      (∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
        𝒯.triple (Tseq y.1 u) (Tseq y.2 v) (Tseq x.2 w)) -
      (∑ x ∈ antidiagonal s, ∑ y ∈ antidiagonal x.1,
        Tseq y.1 (ρ.l (Tseq y.2 u) (Tseq x.2 v) w +
          ρ.m (Tseq x.2 u) (Tseq y.2 w) v + ρ.r (Tseq y.2 v) (Tseq x.2 w) u)) := by
  rw [rbDefectTriple_apply, FormalSeriesModule.coeff_sub, formalLTS_triple_coeff]
  simp_rw [coeff_extendFormal_inl]
  congr 1
  rw [coeff_extendFormal]
  have hterm : ∀ k : ℕ,
      (inducedTriple (formalRep ρ) (extendFormal Tseq)
          (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
          (FormalSeriesModule.inl (R := R) w)).coeff k =
        ∑ y ∈ antidiagonal k,
          (ρ.l (Tseq y.1 u) (Tseq y.2 v) w +
            ρ.m (Tseq y.2 u) (Tseq y.1 w) v + ρ.r (Tseq y.1 v) (Tseq y.2 w) u) := by
    intro k
    rw [inducedTriple_apply]
    simp only [FormalSeriesModule.coeff_add, formalRep_l_coeff, formalRep_m_coeff,
      formalRep_r_coeff, coeff_extendFormal_inl]
    rw [sum_antidiagonal_double_inl Tseq ρ.l u v w k,
      sum_antidiagonal_double_inl Tseq ρ.m u w v k,
      sum_antidiagonal_double_inl Tseq ρ.r v w u k]
    have hm_swap :
        (∑ y ∈ antidiagonal k, ρ.m (Tseq y.1 u) (Tseq y.2 w) v) =
          ∑ y ∈ antidiagonal k, ρ.m (Tseq y.2 u) (Tseq y.1 w) v :=
      sum_antidiagonal_swap_fn (fun i j ↦ ρ.m (Tseq i u) (Tseq j w) v) k
    rw [hm_swap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [hterm, map_sum]
  exact sum_antidiagonal_assoc_left
    (fun i1 i2 i3 ↦ Tseq i1 (ρ.l (Tseq i2 u) (Tseq i3 v) w +
      ρ.m (Tseq i3 u) (Tseq i2 w) v + ρ.r (Tseq i2 v) (Tseq i3 w) u)) s

/-- Eq. (5.7): a sequence `Tseq : ℕ → (V →ₗ[R] L)` generates a formal deformation of `T`
if and only if `Tseq 0 = T` and `FormalRBCoeffEq ρ Tseq s` holds for every degree `s : ℕ`. -/
theorem isFormalDeformation_iff_coeff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} {Tseq : ℕ → (V →ₗ[R] L)} :
    IsFormalDeformation ρ T Tseq ↔
      Tseq 0 = T ∧ ∀ s : ℕ, FormalRBCoeffEq ρ Tseq s := by
  constructor
  · rintro ⟨h0, hRB⟩
    refine ⟨h0, fun s u v w ↦ ?_⟩
    have hd : (rbDefectTriple (formalRep ρ) (extendFormal Tseq)
        (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
        (FormalSeriesModule.inl (R := R) w)).coeff s = 0 := by
      have hsub := (isRelRotaBaxter_iff (formalRep ρ) (extendFormal Tseq)).mp hRB
        (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
        (FormalSeriesModule.inl (R := R) w)
      rw [rbDefectTriple_apply, inducedTriple_apply, sub_eq_zero.mpr hsub,
        FormalSeriesModule.coeff_zero]
    rw [coeff_formalDefect_inl] at hd
    exact sub_eq_zero.mp hd
  · rintro ⟨h0, hcoeff⟩
    refine ⟨h0, (isRelRotaBaxter_iff (formalRep ρ) (extendFormal Tseq)).mpr fun a b c ↦ ?_⟩
    apply eq_of_sub_eq_zero
    rw [← inducedTriple_apply, ← rbDefectTriple_apply]
    ext s
    rw [FormalSeriesModule.coeff_zero]
    exact coeff_trilinear_eq_zero_of_inl
      (rbDefectTriple (formalRep ρ) (extendFormal Tseq))
      (fun u v w k _ ↦ by
        rw [coeff_formalDefect_inl]
        exact sub_eq_zero.mpr (hcoeff k u v w))
      a b c

/-- Proposition 5.6: if `T_t` is a formal deformation of a relative Rota–Baxter operator `T`,
then the induced bracket `{u, v, w}_{T_t} = ∑_k ∑_{i+j=k} (l(T_i u, T_j v) w + ...) t^k`
defines a Leibniz triple system structure on `FormalSeriesModule R V` over `R⟦X⟧` whose
degree-`0` specialization is `(V, {·, ·, ·}_T)`. -/
noncomputable def formalDeformationInducedLTS {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} {Tseq : ℕ → (V →ₗ[R] L)} (hdef : IsFormalDeformation ρ T Tseq) :
    LeibnizTriple.Algebra R⟦X⟧ (FormalSeriesModule R V) :=
  inducedLTS (formalRep ρ) ((isFormalDeformation_iff ρ T Tseq).mp hdef).2

/-- Definitional unfolding of `formalDeformationInducedLTS`. -/
theorem formalDeformation_inducedLTS_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} {Tseq : ℕ → (V →ₗ[R] L)} (hdef : IsFormalDeformation ρ T Tseq) :
    formalDeformationInducedLTS ρ hdef =
      inducedLTS (formalRep ρ) ((isFormalDeformation_iff ρ T Tseq).mp hdef).2 := by
  rfl

/-- Ternary bracket evaluation for `formalDeformationInducedLTS`. -/
@[simp]
theorem formalDeformation_inducedLTS_triple {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} {Tseq : ℕ → (V →ₗ[R] L)} (hdef : IsFormalDeformation ρ T Tseq)
    (a b c : FormalSeriesModule R V) :
    (formalDeformationInducedLTS ρ hdef).triple a b c =
      (formalRep ρ).l (extendFormal Tseq a) (extendFormal Tseq b) c +
        (formalRep ρ).m (extendFormal Tseq a) (extendFormal Tseq c) b +
        (formalRep ρ).r (extendFormal Tseq b) (extendFormal Tseq c) a :=
  inducedLTS_triple (formalRep ρ) ((isFormalDeformation_iff ρ T Tseq).mp hdef).2 a b c

/-- Coefficient formula for the induced formal deformation bracket `{u, v, w}_{T_t}`. -/
theorem coeff_formalDeformation_inducedLTS {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} {Tseq : ℕ → (V →ₗ[R] L)} (hdef : IsFormalDeformation ρ T Tseq)
    (u v w : V) (k : ℕ) :
    ((formalDeformationInducedLTS ρ hdef).triple
        (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
        (FormalSeriesModule.inl (R := R) w)).coeff k =
      ∑ x ∈ antidiagonal k,
        (ρ.l (Tseq x.1 u) (Tseq x.2 v) w +
          ρ.m (Tseq x.2 u) (Tseq x.1 w) v + ρ.r (Tseq x.1 v) (Tseq x.2 w) u) := by
  simp only [formalDeformation_inducedLTS_triple, FormalSeriesModule.coeff_add,
    formalRep_l_coeff, formalRep_m_coeff, formalRep_r_coeff, coeff_extendFormal_inl]
  rw [sum_antidiagonal_double_inl Tseq ρ.l u v w k,
    sum_antidiagonal_double_inl Tseq ρ.m u w v k,
    sum_antidiagonal_double_inl Tseq ρ.r v w u k]
  have hm_swap :
      (∑ y ∈ antidiagonal k, ρ.m (Tseq y.1 u) (Tseq y.2 w) v) =
        ∑ y ∈ antidiagonal k, ρ.m (Tseq y.2 u) (Tseq y.1 w) v :=
    sum_antidiagonal_swap_fn (fun i j ↦ ρ.m (Tseq i u) (Tseq j w) v) k
  rw [hm_swap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- Degree-`0` specialization of the induced formal deformation bracket equals
`(V, {·, ·, ·}_T)`. -/
theorem coeff_zero_formalDeformation_inducedLTS {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T)
    {Tseq : ℕ → (V →ₗ[R] L)} (hdef : IsFormalDeformation ρ T Tseq) (u v w : V) :
    ((formalDeformationInducedLTS ρ hdef).triple
        (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)
        (FormalSeriesModule.inl (R := R) w)).coeff 0 =
      (inducedLTS ρ hT).triple u v w := by
  rw [coeff_formalDeformation_inducedLTS]
  have h0 : Tseq 0 = T := ((isFormalDeformation_iff ρ T Tseq).mp hdef).1
  have hanti0 : (antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} := by decide
  simp [hanti0, h0]

/-- Proposition 5.7: the infinitesimal `Tseq 1` of any formal deformation of
a relative Rota–Baxter operator `T` is a `1`-cocycle in `Z¹_T(V, L)`. -/
theorem infinitesimal_mem_relRBCocycle1 {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) {Tseq : ℕ → (V →ₗ[R] L)}
    (hdef : IsFormalDeformation ρ T Tseq) :
    Tseq 1 ∈ relRBCocycle1 ρ hT := by
  rw [mem_relRBCocycle1_iff]
  ext u v w
  simp only [relRBCoboundary1_apply, LinearMap.zero_apply]
  have h0 : Tseq 0 = T := ((isFormalDeformation_iff ρ T Tseq).mp hdef).1
  have h1 := ((isFormalDeformation_iff_coeff ρ).mp hdef).2 1 u v w
  have hanti1 : (antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by decide
  have hanti0 : (antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} := by decide
  simp only [hanti1, Finset.sum_pair (show (0, 1) ≠ (1, 0) by decide), hanti0,
    Finset.sum_singleton, h0, map_add] at h1
  have hdiff :
      𝒯.triple (T u) (T v) (Tseq 1 w) +
          (𝒯.triple (T u) (Tseq 1 v) (T w) + 𝒯.triple (Tseq 1 u) (T v) (T w)) -
        (T (ρ.l (T u) (Tseq 1 v) w) + T (ρ.m (Tseq 1 u) (T w) v) + T (ρ.r (T v) (Tseq 1 w) u) +
          (T (ρ.l (Tseq 1 u) (T v) w) + T (ρ.m (T u) (Tseq 1 w) v) + T (ρ.r (Tseq 1 v) (T w) u) +
            (Tseq 1 (ρ.l (T u) (T v) w) + Tseq 1 (ρ.m (T u) (T w) v) +
              Tseq 1 (ρ.r (T v) (T w) u)))) = 0 :=
    sub_eq_zero.mpr h1
  rw [← hdiff]
  simp only [map_add]
  abel

/-- Definition 5.9: two formal deformations `Tseq'` and `Tseq` of `T` are
equivalent if there exist `x, y ∈ L` and higher-order linear endomorphisms
`φ_t = id_L + t(R_{(x,y)} - R_{(y,x)}) + ∑_{i≥2} φ_i t^i` and
`ψ_t = id_V + t(r(x,y) - r(y,x)) + ∑_{i≥2} ψ_i t^i` such that `(φ_t, ψ_t)` is a homomorphism
from `Tseq'` to `Tseq` over `R⟦X⟧`. -/
def FormalDeformationEquiv {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (Tseq' Tseq : ℕ → (V →ₗ[R] L)) : Prop :=
  Tseq 0 = T ∧ Tseq' 0 = T ∧
  ∃ (x y : L) (φseq : ℕ → (L →ₗ[R] L)) (ψseq : ℕ → (V →ₗ[R] V)),
    φseq 0 = LinearMap.id ∧ φseq 1 = 𝒯.rightMul x y - 𝒯.rightMul y x ∧
    ψseq 0 = LinearMap.id ∧ ψseq 1 = ρ.r x y - ρ.r y x ∧
    (∀ a b c : FormalSeriesModule R L,
      (formalLTS 𝒯).triple (extendFormal φseq a) (extendFormal φseq b) (extendFormal φseq c) =
        extendFormal φseq ((formalLTS 𝒯).triple a b c)) ∧
    (∀ (a b : FormalSeriesModule R L) (u : FormalSeriesModule R V),
      extendFormal ψseq ((formalRep ρ).l a b u) =
        (formalRep ρ).l (extendFormal φseq a) (extendFormal φseq b) (extendFormal ψseq u)) ∧
    (∀ (a b : FormalSeriesModule R L) (u : FormalSeriesModule R V),
      extendFormal ψseq ((formalRep ρ).m a b u) =
        (formalRep ρ).m (extendFormal φseq a) (extendFormal φseq b) (extendFormal ψseq u)) ∧
    (∀ (a b : FormalSeriesModule R L) (u : FormalSeriesModule R V),
      extendFormal ψseq ((formalRep ρ).r a b u) =
        (formalRep ρ).r (extendFormal φseq a) (extendFormal φseq b) (extendFormal ψseq u)) ∧
    (extendFormal Tseq).comp (extendFormal ψseq) = (extendFormal φseq).comp (extendFormal Tseq')

/-- Definitional unfolding of `FormalDeformationEquiv`. -/
theorem formalDeformationEquiv_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (Tseq' Tseq : ℕ → (V →ₗ[R] L)) :
    FormalDeformationEquiv ρ T Tseq' Tseq =
      (Tseq 0 = T ∧ Tseq' 0 = T ∧
      ∃ (x y : L) (φseq : ℕ → (L →ₗ[R] L)) (ψseq : ℕ → (V →ₗ[R] V)),
        φseq 0 = LinearMap.id ∧ φseq 1 = 𝒯.rightMul x y - 𝒯.rightMul y x ∧
        ψseq 0 = LinearMap.id ∧ ψseq 1 = ρ.r x y - ρ.r y x ∧
        (∀ a b c : FormalSeriesModule R L,
          (formalLTS 𝒯).triple (extendFormal φseq a) (extendFormal φseq b)
              (extendFormal φseq c) =
            extendFormal φseq ((formalLTS 𝒯).triple a b c)) ∧
        (∀ (a b : FormalSeriesModule R L) (u : FormalSeriesModule R V),
          extendFormal ψseq ((formalRep ρ).l a b u) =
            (formalRep ρ).l (extendFormal φseq a) (extendFormal φseq b) (extendFormal ψseq u)) ∧
        (∀ (a b : FormalSeriesModule R L) (u : FormalSeriesModule R V),
          extendFormal ψseq ((formalRep ρ).m a b u) =
            (formalRep ρ).m (extendFormal φseq a) (extendFormal φseq b) (extendFormal ψseq u)) ∧
        (∀ (a b : FormalSeriesModule R L) (u : FormalSeriesModule R V),
          extendFormal ψseq ((formalRep ρ).r a b u) =
            (formalRep ρ).r (extendFormal φseq a) (extendFormal φseq b) (extendFormal ψseq u)) ∧
        (extendFormal Tseq).comp (extendFormal ψseq) =
          (extendFormal φseq).comp (extendFormal Tseq')) := by
  rfl

/-- Equivalence characterization of `FormalDeformationEquiv`. -/
theorem formalDeformationEquiv_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (Tseq' Tseq : ℕ → (V →ₗ[R] L)) :
    FormalDeformationEquiv ρ T Tseq' Tseq ↔
      (Tseq 0 = T ∧ Tseq' 0 = T ∧
      ∃ (x y : L) (φseq : ℕ → (L →ₗ[R] L)) (ψseq : ℕ → (V →ₗ[R] V)),
        φseq 0 = LinearMap.id ∧ φseq 1 = 𝒯.rightMul x y - 𝒯.rightMul y x ∧
        ψseq 0 = LinearMap.id ∧ ψseq 1 = ρ.r x y - ρ.r y x ∧
        (∀ a b c : FormalSeriesModule R L,
          (formalLTS 𝒯).triple (extendFormal φseq a) (extendFormal φseq b)
              (extendFormal φseq c) =
            extendFormal φseq ((formalLTS 𝒯).triple a b c)) ∧
        (∀ (a b : FormalSeriesModule R L) (u : FormalSeriesModule R V),
          extendFormal ψseq ((formalRep ρ).l a b u) =
            (formalRep ρ).l (extendFormal φseq a) (extendFormal φseq b) (extendFormal ψseq u)) ∧
        (∀ (a b : FormalSeriesModule R L) (u : FormalSeriesModule R V),
          extendFormal ψseq ((formalRep ρ).m a b u) =
            (formalRep ρ).m (extendFormal φseq a) (extendFormal φseq b) (extendFormal ψseq u)) ∧
        (∀ (a b : FormalSeriesModule R L) (u : FormalSeriesModule R V),
          extendFormal ψseq ((formalRep ρ).r a b u) =
            (formalRep ρ).r (extendFormal φseq a) (extendFormal φseq b) (extendFormal ψseq u)) ∧
        (extendFormal Tseq).comp (extendFormal ψseq) =
          (extendFormal φseq).comp (extendFormal Tseq')) := by
  rfl

/-- Theorem 5.10 (difference identity): if two formal deformations `Tseq'` and `Tseq` of `T` are
equivalent, then `Tseq' 1 - Tseq 1 = δ(x, y)` for some `x, y ∈ L`. -/
theorem sub_eq_innerCocycle_of_formalDeformationEquiv {𝒯 : LeibnizTriple.Algebra R L}
    (ρ : 𝒯.Rep V) {T : V →ₗ[R] L} {Tseq' Tseq : ℕ → (V →ₗ[R] L)}
    (heq : FormalDeformationEquiv ρ T Tseq' Tseq) :
    ∃ x y : L, Tseq' 1 - Tseq 1 = innerCocycle ρ T x y := by
  rcases heq with ⟨h0, h0', x, y, φseq, ψseq, hφ0, hφ1, hψ0, hψ1, _, _, _, _, hcomm⟩
  refine ⟨x, y, ?_⟩
  ext v
  have hcoeff :
      ((extendFormal Tseq).comp (extendFormal ψseq) (FormalSeriesModule.inl (R := R) v)).coeff 1 =
        ((extendFormal φseq).comp (extendFormal Tseq')
          (FormalSeriesModule.inl (R := R) v)).coeff 1 :=
    congrArg (fun f ↦ FormalSeriesModule.coeff f 1)
      (DFunLike.congr_fun hcomm (FormalSeriesModule.inl v))
  simp only [LinearMap.comp_apply, coeff_extendFormal_comp] at hcoeff
  have hanti1 : (antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by decide
  simp only [hanti1, Finset.sum_pair (show (0, 1) ≠ (1, 0) by decide), h0, h0', hφ0, hφ1, hψ0,
    hψ1, LinearMap.id_apply, LinearMap.sub_apply, rightMul_apply, innerCocycle_apply,
    map_sub] at hcoeff ⊢
  have hdiff : (Tseq' 1 v - Tseq 1 v) -
      (T (ρ.r x y v) - T (ρ.r y x v) - 𝒯.triple (T v) x y + 𝒯.triple (T v) y x) = 0 := by
    have hcoeff0 :
        (T (ρ.r x y v) - T (ρ.r y x v) + Tseq 1 v) -
          (Tseq' 1 v + (𝒯.triple (T v) x y - 𝒯.triple (T v) y x)) = 0 := sub_eq_zero.mpr hcoeff
    rw [← neg_zero, ← hcoeff0]
    abel
  exact sub_eq_zero.mp hdiff

/-- Theorem 5.10 (repaired in `ReducedCohomology1`): if two formal deformations `Tseq'` and `Tseq`
of `T` are equivalent, then their infinitesimals `Tseq' 1` and `Tseq 1` represent the same
cohomology class in `ReducedCohomology1 ρ hT = Z¹_T(V, L) / span{δ(a, b)}`. -/
theorem mkReducedCohomology1_eq_of_formalDeformationEquiv {𝒯 : LeibnizTriple.Algebra R L}
    (ρ : 𝒯.Rep V) {T : V →ₗ[R] L} (hT : IsRelRotaBaxter ρ T) {Tseq' Tseq : ℕ → (V →ₗ[R] L)}
    (hdef' : IsFormalDeformation ρ T Tseq') (hdef : IsFormalDeformation ρ T Tseq)
    (heq : FormalDeformationEquiv ρ T Tseq' Tseq) :
    mkReducedCohomology1 ρ hT ⟨Tseq 1, infinitesimal_mem_relRBCocycle1 ρ hT hdef⟩ =
      mkReducedCohomology1 ρ hT ⟨Tseq' 1, infinitesimal_mem_relRBCocycle1 ρ hT hdef'⟩ := by
  rcases sub_eq_innerCocycle_of_formalDeformationEquiv ρ heq with ⟨x, y, hxy⟩
  exact mkReducedCohomology1_eq_of_sub_eq_innerCocycle ρ hT
    ⟨Tseq 1, infinitesimal_mem_relRBCocycle1 ρ hT hdef⟩
    ⟨Tseq' 1, infinitesimal_mem_relRBCocycle1 ρ hT hdef'⟩ hxy

end FormalDeformations

attribute [nolint defsWithUnderscore]
  FormalDeformationEquiv FormalRBCoeffEq IsFormalDeformation formalDeformationInducedLTS

end Papers.arxiv_2210_04589
