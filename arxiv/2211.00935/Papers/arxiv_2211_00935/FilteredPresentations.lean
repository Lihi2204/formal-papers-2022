module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Be’eri Greenfeld, "Affine Noetherian
   algebras, filtrations and presentations", arXiv:2211.00935, https://arxiv.org/abs/2211.00935,
   DOI: https://doi.org/10.1090/proc/16230. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.FreeAlgebra.GeneratingSet
public import PaperLib.LinearAlgebra.FreeAlgebra.Presentation
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive
public import PaperLib.RingTheory.Poisson.AssociatedGraded.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2211_00935.GradedPresentations
public import TauCeti.Algebra.DirectSum.Internal

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Filtered Algebras with Finitely Presented Associated Graded Algebras

This module formalizes the filtered-to-graded presentation machinery of Section 1 and Section 2 of
Greenfeld (`arXiv:2211.00935`):

1. `AdmitsNoetherianFiltration F R`: existence of an exhaustive ascending finite-dimensional
   `F`-algebra filtration $\mathcal{F}_0 \subseteq \mathcal{F}_1 \subseteq \cdots$ whose
   associated graded algebra $\mathrm{gr}_{\mathcal{F}}(R)$ is left Noetherian, together with
   invariance under `F`-algebra isomorphism (`AdmitsNoetherianFiltration.of_algEquiv`,
   `AdmitsNoetherianFiltration.congr`).
2. `associatedGradedGradedAlgebra`: internal $\mathbb{N}$-grading on
   `Algebra.Filtration.AssociatedGraded ℱ` by
   `DirectSum.summand F (Algebra.Filtration.GradedPiece ℱ)` with finite-dimensional homogeneous
   components (`finiteDimensional_associatedGraded_grade`).
3. `initialIdeal` and `initialIdeal_injective_of_le`: McConnell–Robson Proposition 6.7 (`[MR]`,
   cited at line 171), establishing injectivity on comparable two-sided ideals of the weighted
   initial ideal map $J \mapsto \mathrm{gr}_{\mathcal{G}}(J)$ in
   $F\langle x_0, \dots, x_{n-1} \rangle$.
4. `isAssocFinitelyPresented_of_associatedGraded`: Lemma 2.4 (`\label{fp}`, lines 157–174): if
   $\mathcal{F}$ is an exhaustive ring filtration on $R$ and $\mathrm{gr}_{\mathcal{F}}(R)$ is
   associatively finitely presented over $F$, then $R$ is associatively finitely presented over $F$.
5. `isAssocFinitelyPresented_of_isNoetherianRing_associatedGraded`: Theorem 1.1 (`\label{noeth_fp}`,
   lines 96–98, 177–179): if $R$ admits a finite-dimensional filtration $\mathcal{F}$ whose
   associated graded algebra $\mathrm{gr}_{\mathcal{F}}(R)$ is left Noetherian, then $R$ is
   associatively finitely presented over $F$.

## Main declarations

- `Papers.arxiv_2211_00935.AdmitsNoetherianFiltration`,
  `Papers.arxiv_2211_00935.admitsNoetherianFiltration_def`,
  `Papers.arxiv_2211_00935.admitsNoetherianFiltration_iff`,
  `Papers.arxiv_2211_00935.AdmitsNoetherianFiltration.of_algEquiv`,
  `Papers.arxiv_2211_00935.AdmitsNoetherianFiltration.congr`.
- `Papers.arxiv_2211_00935.associatedGradedGradedAlgebra`,
  `Papers.arxiv_2211_00935.finiteDimensional_associatedGraded_grade`.
- `Papers.arxiv_2211_00935.initialIdeal`,
  `Papers.arxiv_2211_00935.initialIdeal_injective_of_le`,
  `Papers.arxiv_2211_00935.isAssocFinitelyPresented_of_associatedGraded`,
  `Papers.arxiv_2211_00935.isAssocFinitelyPresented_of_isNoetherianRing_associatedGraded`,
  `Papers.arxiv_2211_00935.AdmitsNoetherianFiltration.isAssocFinitelyPresented`.

## Source correspondence

- `main.tex` (`arXiv:2211.00935`):
  - Section 1 (`\label{noeth_fp}`, lines 90–98, 177–179): `AdmitsNoetherianFiltration`,
    `isAssocFinitelyPresented_of_isNoetherianRing_associatedGraded`,
    `AdmitsNoetherianFiltration.isAssocFinitelyPresented`.
  - Section 2 (`\label{fp}`, lines 157–174): `initialIdeal`, `initialIdeal_injective_of_le`,
    and `isAssocFinitelyPresented_of_associatedGraded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_00935

open Algebra.Filtration

section NoetherianFiltration

/-- An `F`-algebra `R` admits a finite-dimensional Noetherian filtration if there exists an
exhaustive ascending ring filtration `ℱ : ℕ → Submodule F R` with finite-dimensional filtered pieces
`ℱ n` whose associated graded algebra `Algebra.Filtration.AssociatedGraded ℱ` is left Noetherian. -/
def AdmitsNoetherianFiltration (F R : Type*) [Field F] [Ring R] [Algebra F R] : Prop :=
  ∃ (ℱ : ℕ → Submodule F R) (_ : IsRingFiltration ℱ (prev ℱ)) (_ : IsExhaustive ℱ),
    (∀ n : ℕ, FiniteDimensional F (ℱ n)) ∧ IsNoetherianRing (AssociatedGraded ℱ)

/-- Definitional expansion of `AdmitsNoetherianFiltration`. -/
theorem admitsNoetherianFiltration_def (F R : Type*) [Field F] [Ring R] [Algebra F R] :
    AdmitsNoetherianFiltration F R =
      ∃ (ℱ : ℕ → Submodule F R) (_ : IsRingFiltration ℱ (prev ℱ)) (_ : IsExhaustive ℱ),
        (∀ n : ℕ, FiniteDimensional F (ℱ n)) ∧ IsNoetherianRing (AssociatedGraded ℱ) := by
  unfold AdmitsNoetherianFiltration
  rfl

/-- Characterization of `AdmitsNoetherianFiltration`. -/
@[simp, grind =]
theorem admitsNoetherianFiltration_iff (F R : Type*) [Field F] [Ring R] [Algebra F R] :
    AdmitsNoetherianFiltration F R ↔
      ∃ (ℱ : ℕ → Submodule F R) (_ : IsRingFiltration ℱ (prev ℱ)) (_ : IsExhaustive ℱ),
        (∀ n : ℕ, FiniteDimensional F (ℱ n)) ∧ IsNoetherianRing (AssociatedGraded ℱ) :=
  Iff.rfl

private def mapFiltration {F R S : Type*} [Field F] [Ring R] [Algebra F R] [Ring S] [Algebra F S]
    (e : R ≃ₐ[F] S) (ℱ : ℕ → Submodule F R) (n : ℕ) : Submodule F S :=
  (ℱ n).map e.toLinearMap

private theorem mapFiltration_mono {F R S : Type*} [Field F] [Ring R] [Algebra F R] [Ring S]
    [Algebra F S] (e : R ≃ₐ[F] S) {ℱ : ℕ → Submodule F R} (hℱ : Monotone ℱ) :
    Monotone (mapFiltration e ℱ) :=
  fun _ _ hmn ↦ Submodule.map_mono (hℱ hmn)

private instance instGradedMonoidMapFiltration {F R S : Type*} [Field F] [Ring R] [Algebra F R]
    [Ring S] [Algebra F S] (e : R ≃ₐ[F] S) (ℱ : ℕ → Submodule F R)
    [IsRingFiltration ℱ (prev ℱ)] : SetLike.GradedMonoid (mapFiltration e ℱ) where
  one_mem := ⟨1, SetLike.one_mem_graded ℱ, map_one e⟩
  mul_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, SetLike.mul_mem_graded hx hy, map_mul e x y⟩

private noncomputable def mapFiltrationRingEquiv {F R S : Type*} [Field F] [Ring R] [Algebra F R]
    [Ring S] [Algebra F S] (e : R ≃ₐ[F] S) (ℱ : ℕ → Submodule F R)
    [IsRingFiltration ℱ (prev ℱ)]
    [IsRingFiltration (mapFiltration e ℱ) (prev (mapFiltration e ℱ))] :
    AssociatedGraded ℱ ≃ₐ[F] AssociatedGraded (mapFiltration e ℱ) := by
  have he : IsFilteredAlgHom ℱ (mapFiltration e ℱ) e.toAlgHom :=
    (isFilteredAlgHom_iff ℱ (mapFiltration e ℱ) e.toAlgHom).mpr fun n x hx ↦ ⟨x, hx, rfl⟩
  have hesym : IsFilteredAlgHom (mapFiltration e ℱ) ℱ e.symm.toAlgHom :=
    (isFilteredAlgHom_iff (mapFiltration e ℱ) ℱ e.symm.toAlgHom).mpr (by
      rintro n _ ⟨x, hx, rfl⟩
      simpa using hx)
  refine AlgEquiv.ofAlgHom (mapAssociatedGraded he) (mapAssociatedGraded hesym) ?_ ?_
  · rw [← mapAssociatedGraded_comp]
    have hcomp : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id F S := by ext x; simp
    simpa only [hcomp] using mapAssociatedGraded_id (mapFiltration e ℱ)
  · rw [← mapAssociatedGraded_comp]
    have hcomp : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id F R := by ext x; simp
    simpa only [hcomp] using mapAssociatedGraded_id ℱ

/-- Admitting a finite-dimensional Noetherian filtration transfers across `F`-algebra
isomorphisms. -/
theorem AdmitsNoetherianFiltration.of_algEquiv {F R S : Type*} [Field F] [Ring R] [Algebra F R]
    [Ring S] [Algebra F S] (e : R ≃ₐ[F] S) (hR : AdmitsNoetherianFiltration F R) :
    AdmitsNoetherianFiltration F S := by
  rcases hR with ⟨ℱ, hring, hexh, hfin, hnoeth⟩
  let 𝒢 : ℕ → Submodule F S := mapFiltration e ℱ
  let _ : SetLike.GradedMonoid 𝒢 := instGradedMonoidMapFiltration e ℱ
  let hring' : IsRingFiltration 𝒢 (prev 𝒢) :=
    Algebra.Filtration.isRingFiltration (mapFiltration_mono e (Algebra.Filtration.mono ℱ))
  have hexh' : IsExhaustive 𝒢 := by
    rw [isExhaustive_iff_forall_exists_mem (Algebra.Filtration.mono 𝒢)]
    intro s
    obtain ⟨n, hn⟩ := Algebra.Filtration.exists_mem ℱ (e.symm s)
    exact ⟨n, e.symm s, hn, by simp⟩
  have hfin' : ∀ n : ℕ, FiniteDimensional F (𝒢 n) := fun n ↦
    Module.Finite.map (ℱ n) e.toLinearMap
  have hequiv : AssociatedGraded ℱ ≃+* AssociatedGraded 𝒢 :=
    (mapFiltrationRingEquiv e ℱ).toRingEquiv
  exact ⟨𝒢, hring', hexh', hfin', isNoetherianRing_of_ringEquiv (AssociatedGraded ℱ) hequiv⟩

/-- `AdmitsNoetherianFiltration` is invariant under `F`-algebra isomorphism. -/
theorem AdmitsNoetherianFiltration.congr {F R S : Type*} [Field F] [Ring R] [Algebra F R]
    [Ring S] [Algebra F S] (e : R ≃ₐ[F] S) :
    AdmitsNoetherianFiltration F R ↔ AdmitsNoetherianFiltration F S :=
  ⟨AdmitsNoetherianFiltration.of_algEquiv e, AdmitsNoetherianFiltration.of_algEquiv e.symm⟩

end NoetherianFiltration

section AssociatedGradedStructure

open scoped DirectSum

variable {F R : Type*} [Field F] [Ring R] [Algebra F R]

private instance instGradedMonoidSummandAssociatedGraded (ℱ : ℕ → Submodule F R)
    [IsRingFiltration ℱ (prev ℱ)] :
    SetLike.GradedMonoid (DirectSum.summand F (GradedPiece ℱ)) where
  one_mem := by
    rw [DirectSum.mem_summand]
    refine ⟨principalSymbol ℱ 0 ⟨1, SetLike.one_mem_graded ℱ⟩, ?_⟩
    rw [← DirectSum.lof_eq_of F, lof_principalSymbol, symbol_one]
  mul_mem := by
    rintro i j x y hx hy
    rw [DirectSum.mem_summand] at hx hy ⊢
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    obtain ⟨u, rfl⟩ := principalSymbol_surjective ℱ i a
    obtain ⟨v, rfl⟩ := principalSymbol_surjective ℱ j b
    refine ⟨principalSymbol ℱ (i + j) ⟨u.1 * v.1, SetLike.mul_mem_graded u.2 v.2⟩, ?_⟩
    rw [← DirectSum.lof_eq_of F, ← DirectSum.lof_eq_of F, ← DirectSum.lof_eq_of F,
      lof_principalSymbol, lof_principalSymbol, lof_principalSymbol, symbol_mul_symbol]

/-- Canonical internal `ℕ`-grading on `Algebra.Filtration.AssociatedGraded ℱ` via the direct
sum summands `DirectSum.summand F (Algebra.Filtration.GradedPiece ℱ)`. -/
@[instance_reducible]
noncomputable def associatedGradedGradedAlgebra (ℱ : ℕ → Submodule F R)
    [IsRingFiltration ℱ (prev ℱ)] :
    GradedAlgebra (DirectSum.summand F (GradedPiece ℱ)) :=
  DirectSum.IsInternal.gradedAlgebra (DirectSum.isInternal_summand (R := F) (M := GradedPiece ℱ))

/-- Every homogeneous component of `AssociatedGraded ℱ` is finite-dimensional over `F` whenever
every filtered step `ℱ n` is finite-dimensional over `F`. -/
theorem finiteDimensional_associatedGraded_grade (ℱ : ℕ → Submodule F R)
    (hfin : ∀ n : ℕ, FiniteDimensional F (ℱ n)) (n : ℕ) :
    FiniteDimensional F (DirectSum.summand F (GradedPiece ℱ) n) := by
  let _ : FiniteDimensional F (ℱ n) := hfin n
  let _ : FiniteDimensional F (GradedPiece ℱ n) :=
    Module.Finite.quotient F _
  let e : GradedPiece ℱ n →ₗ[F] DirectSum.summand F (GradedPiece ℱ) n :=
    (DirectSum.lof F ℕ (GradedPiece ℱ) n).codRestrict
      (DirectSum.summand F (GradedPiece ℱ) n) (DirectSum.lof_mem_summand (R := F) n)
  have he : Function.Surjective e := by
    rintro ⟨x, hx⟩
    obtain ⟨m, rfl⟩ := (DirectSum.mem_summand (R := F) (M := GradedPiece ℱ)).mp hx
    refine ⟨m, Subtype.ext ?_⟩
    change DirectSum.lof F ℕ (GradedPiece ℱ) n m = DirectSum.of (GradedPiece ℱ) n m
    rw [DirectSum.lof_eq_of]
  exact Module.Finite.of_surjective e he

end AssociatedGradedStructure

section FilteredPresentation

variable {F R : Type*} [Field F] [Ring R] [Algebra F R]

private theorem eval_weightedGrade_mem {n : ℕ} (w : Fin n → ℕ) (a : Fin n → R)
    (ℱ : ℕ → Submodule F R) [IsRingFiltration ℱ (prev ℱ)] (ha : ∀ i, a i ∈ ℱ (w i)) {k : ℕ}
    {p : FreeAlgebra F (Fin n)} (hp : p ∈ FreeAlgebra.weightedGrade F w k) :
    FreeAlgebra.lift F a p ∈ ℱ k := by
  classical
  have hBu : ∀ u : FreeMonoid (Fin n),
      FreeAlgebra.lift F a (FreeAlgebra.basisFreeMonoid F (Fin n) u) ∈
        ℱ (FreeMonoid.weightedLength w u) := by
    intro u
    induction u using FreeMonoid.inductionOn' with
    | one =>
      have h1 : FreeAlgebra.basisFreeMonoid F (Fin n) 1 = 1 := by simp
      rw [h1, map_one, FreeMonoid.weightedLength_one]
      exact SetLike.one_mem_graded ℱ
    | of_mul i v ih =>
      have hmul : FreeAlgebra.basisFreeMonoid F (Fin n) (FreeMonoid.of i * v) =
          FreeAlgebra.ι F i * FreeAlgebra.basisFreeMonoid F (Fin n) v := by simp
      rw [hmul, map_mul, FreeAlgebra.lift_ι_apply, FreeMonoid.weightedLength_mul,
        FreeMonoid.weightedLength_of]
      exact SetLike.mul_mem_graded (ha i) ih
  let B := FreeAlgebra.basisFreeMonoid F (Fin n)
  have hrepr : p = ∑ u ∈ (B.repr p).support, FreeAlgebra.coeff F u p • B u := by
    conv_lhs => rw [← B.linearCombination_repr p]
    rfl
  rw [hrepr, map_sum]
  refine sum_mem fun u hu ↦ ?_
  have hwu : FreeMonoid.weightedLength w u = k := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hu) (hp u hne)
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hwu ▸ hBu u)

private theorem eval_weightedFiltration_mem {n : ℕ} (w : Fin n → ℕ) (a : Fin n → R)
    (ℱ : ℕ → Submodule F R) [IsRingFiltration ℱ (prev ℱ)] (ha : ∀ i, a i ∈ ℱ (w i))
    {d : ℕ} {p : FreeAlgebra F (Fin n)} (hp : p ∈ FreeAlgebra.weightedFiltration F w d) :
    FreeAlgebra.lift F a p ∈ ℱ d := by
  classical
  let B := FreeAlgebra.basisFreeMonoid F (Fin n)
  have hrepr : p = ∑ u ∈ (B.repr p).support, FreeAlgebra.coeff F u p • B u := by
    conv_lhs => rw [← B.linearCombination_repr p]
    rfl
  rw [hrepr, map_sum]
  refine sum_mem fun u hu ↦ ?_
  have hwu : FreeMonoid.weightedLength w u ≤ d := by
    by_contra hgt
    exact (Finsupp.mem_support_iff.mp hu) (hp u (Nat.lt_of_not_ge hgt))
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hmem := eval_weightedGrade_mem w a ℱ ha
    (FreeAlgebra.basisFreeMonoid_mem_weightedGrade F w rfl :
      B u ∈ FreeAlgebra.weightedGrade F w (FreeMonoid.weightedLength w u))
  exact Algebra.Filtration.mono ℱ hwu hmem

private theorem eval_prev_weightedFiltration_mem {n : ℕ} (w : Fin n → ℕ) (a : Fin n → R)
    (ℱ : ℕ → Submodule F R) [IsRingFiltration ℱ (prev ℱ)] (ha : ∀ i, a i ∈ ℱ (w i))
    {d : ℕ} {p : FreeAlgebra F (Fin n)}
    (hp : p ∈ prev (FreeAlgebra.weightedFiltration F w) d) :
    FreeAlgebra.lift F a p ∈ prev ℱ d := by
  cases d with
  | zero =>
    rw [prev_zero, Submodule.mem_bot] at hp
    rw [hp, map_zero, prev_zero]
    exact Submodule.zero_mem _
  | succ k =>
    rw [prev_succ] at hp ⊢
    exact eval_weightedFiltration_mem w a ℱ ha hp

private theorem gradedLift_weightedGrade {n : ℕ} (w : Fin n → ℕ) (a : Fin n → R)
    (ℱ : ℕ → Submodule F R) [IsRingFiltration ℱ (prev ℱ)] (ha : ∀ i, a i ∈ ℱ (w i))
    {k : ℕ} {p : FreeAlgebra F (Fin n)} (hp : p ∈ FreeAlgebra.weightedGrade F w k) :
    let φ : FreeAlgebra F (Fin n) →ₐ[F] AssociatedGraded ℱ :=
      FreeAlgebra.lift F fun i ↦ symbol ℱ (w i) ⟨a i, ha i⟩
    φ p = symbol ℱ k ⟨FreeAlgebra.lift F a p, eval_weightedGrade_mem w a ℱ ha hp⟩ := by
  classical
  intro φ
  let B := FreeAlgebra.basisFreeMonoid F (Fin n)
  have hsym : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) {x y : R} (hx : x ∈ ℱ d₁) (hy : y ∈ ℱ d₂),
      x = y → symbol ℱ d₁ ⟨x, hx⟩ = symbol ℱ d₂ ⟨y, hy⟩ := by
    intro d₁ d₂ hd x y hx hy hxy
    subst hd; subst hxy; rfl
  have hbasis : ∀ u : FreeMonoid (Fin n),
      φ (B u) = symbol ℱ (FreeMonoid.weightedLength w u)
        ⟨FreeAlgebra.lift F a (B u),
          eval_weightedGrade_mem w a ℱ ha
            (FreeAlgebra.basisFreeMonoid_mem_weightedGrade F w rfl)⟩ := by
    intro u
    induction u using FreeMonoid.inductionOn' with
    | one =>
      have h1 : B 1 = 1 := by simp [B]
      have hlen1 : FreeMonoid.weightedLength w 1 = 0 := FreeMonoid.weightedLength_one w
      calc
        φ (B 1) = φ 1 := by rw [h1]
        _ = 1 := map_one φ
        _ = symbol ℱ 0 ⟨1, SetLike.one_mem_graded ℱ⟩ := (symbol_one ℱ).symm
        _ = symbol ℱ (FreeMonoid.weightedLength w 1) _ :=
            hsym hlen1.symm _ _ (by rw [h1, map_one])
    | of_mul i v ih =>
      have hmul : B (FreeMonoid.of i * v) = FreeAlgebra.ι F i * B v := by simp [B]
      have hlenm : FreeMonoid.weightedLength w (FreeMonoid.of i * v) =
          w i + FreeMonoid.weightedLength w v := by
        rw [FreeMonoid.weightedLength_mul, FreeMonoid.weightedLength_of]
      calc
        φ (B (FreeMonoid.of i * v)) = φ (FreeAlgebra.ι F i) * φ (B v) := by rw [hmul, map_mul]
        _ = symbol ℱ (w i) ⟨a i, ha i⟩ *
            symbol ℱ (FreeMonoid.weightedLength w v) _ := by
            rw [ih]
            congr 1
            exact FreeAlgebra.lift_ι_apply _ i
        _ = symbol ℱ (w i + FreeMonoid.weightedLength w v) _ :=
            symbol_mul_symbol (F := ℱ) ⟨a i, ha i⟩
              ⟨FreeAlgebra.lift F a (B v), eval_weightedGrade_mem w a ℱ ha
                (FreeAlgebra.basisFreeMonoid_mem_weightedGrade F w rfl)⟩
        _ = symbol ℱ (FreeMonoid.weightedLength w (FreeMonoid.of i * v)) _ :=
            hsym hlenm.symm _ _ (by rw [hmul, map_mul, FreeAlgebra.lift_ι_apply])
  have hrepr : p = ∑ u ∈ (B.repr p).support, FreeAlgebra.coeff F u p • B u := by
    conv_lhs => rw [← B.linearCombination_repr p]
    rfl
  have hlen : ∀ u ∈ (B.repr p).support, FreeMonoid.weightedLength w u = k := fun u hu ↦ by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hu) (hp u hne)
  conv_lhs => rw [hrepr, map_sum, ← Finset.sum_attach (B.repr p).support]
  calc
    ∑ u ∈ (B.repr p).support.attach, φ (FreeAlgebra.coeff F u.1 p • B u.1)
        = ∑ u ∈ (B.repr p).support.attach,
            symbol ℱ k ⟨FreeAlgebra.coeff F u.1 p • FreeAlgebra.lift F a (B u.1),
              Submodule.smul_mem _ _ (eval_weightedGrade_mem w a ℱ ha
                (FreeAlgebra.basisFreeMonoid_mem_weightedGrade F w (hlen u.1 u.2)))⟩ := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [map_smul, hbasis u.1, ← map_smul]
          exact hsym (hlen u.1 u.2) _ _ rfl
    _ = symbol ℱ k ⟨∑ u ∈ (B.repr p).support.attach,
            FreeAlgebra.coeff F u.1 p • FreeAlgebra.lift F a (B u.1),
          Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _
            (eval_weightedGrade_mem w a ℱ ha
              (FreeAlgebra.basisFreeMonoid_mem_weightedGrade F w (hlen u.1 u.2)))⟩ := by
          rw [← map_sum]
          exact congrArg (symbol ℱ k) (Subtype.ext (by simp))
    _ = symbol ℱ k ⟨FreeAlgebra.lift F a p, eval_weightedGrade_mem w a ℱ ha hp⟩ :=
          congrArg (symbol ℱ k) <| Subtype.ext <| by
            calc
              ∑ u ∈ (B.repr p).support.attach,
                  FreeAlgebra.coeff F u.1 p • FreeAlgebra.lift F a (B u.1)
                  = ∑ u ∈ (B.repr p).support,
                      FreeAlgebra.coeff F u p • FreeAlgebra.lift F a (B u) :=
                    Finset.sum_attach (B.repr p).support
                      (fun u ↦ FreeAlgebra.coeff F u p • FreeAlgebra.lift F a (B u))
              _ = ∑ u ∈ (B.repr p).support,
                      FreeAlgebra.lift F a (FreeAlgebra.coeff F u p • B u) := by
                    refine Finset.sum_congr rfl fun u _ ↦ (map_smul _ _ _).symm
              _ = FreeAlgebra.lift F a
                    (∑ u ∈ (B.repr p).support, FreeAlgebra.coeff F u p • B u) :=
                  (map_sum (FreeAlgebra.lift F a) _ _).symm
              _ = FreeAlgebra.lift F a p := congrArg (FreeAlgebra.lift F a) hrepr.symm

private theorem gradedLift_decompose_eq {n : ℕ} (w : Fin n → ℕ) (a : Fin n → R)
    (ℱ : ℕ → Submodule F R) [IsRingFiltration ℱ (prev ℱ)] (ha : ∀ i, a i ∈ ℱ (w i))
    (q : FreeAlgebra F (Fin n)) (d : ℕ) :
    let φ : FreeAlgebra F (Fin n) →ₐ[F] AssociatedGraded ℱ :=
      FreeAlgebra.lift F fun i ↦ symbol ℱ (w i) ⟨a i, ha i⟩
    let _ := associatedGradedGradedAlgebra ℱ
    (DirectSum.decompose (DirectSum.summand F (GradedPiece ℱ)) (φ q) d : AssociatedGraded ℱ) =
      φ (FreeAlgebra.weightedProj F w d q) := by
  classical
  intro φ
  let _ := associatedGradedGradedAlgebra ℱ
  let 𝒮 := DirectSum.summand F (GradedPiece ℱ)
  have hsum : q = ∑ k ∈ (DirectSum.decompose (FreeAlgebra.weightedGrade F w) q).support,
      ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) q k :
        FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n)) :=
    (DirectSum.sum_support_decompose (FreeAlgebra.weightedGrade F w) q).symm
  have hmem_summand : ∀ k : ℕ,
      φ ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) q k :
        FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n)) ∈ 𝒮 k := fun k ↦ by
    rw [gradedLift_weightedGrade w a ℱ ha
      (DirectSum.decompose (FreeAlgebra.weightedGrade F w) q k).2]
    exact DirectSum.lof_mem_summand (R := F) k _
  have hdec : DirectSum.decompose 𝒮 (φ q) =
      ∑ k ∈ (DirectSum.decompose (FreeAlgebra.weightedGrade F w) q).support,
        DirectSum.of (fun m ↦ ↥(𝒮 m)) k
          ⟨φ ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) q k :
            FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n)), hmem_summand k⟩ := by
    have hφq : φ q = ∑ k ∈ (DirectSum.decompose (FreeAlgebra.weightedGrade F w) q).support,
        φ ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) q k :
          FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n)) := by
      conv_lhs => rw [hsum, map_sum]
    rw [hφq]
    rw [DirectSum.decompose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact DirectSum.decompose_of_mem 𝒮 (hmem_summand k)
  have hproj : ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) q d :
      FreeAlgebra.weightedGrade F w d) : FreeAlgebra F (Fin n)) =
      FreeAlgebra.weightedProj F w d q := by
    refine FreeAlgebra.ext_coeff fun u ↦ ?_
    rw [FreeAlgebra.coeff_decompose_weightedGrade, FreeAlgebra.coeff_weightedProj]
  rw [← hproj, hdec]
  have hcoe_sum :
      ((∑ k ∈ (DirectSum.decompose (FreeAlgebra.weightedGrade F w) q).support,
        DirectSum.of (fun m ↦ ↥(𝒮 m)) k
          ⟨φ ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) q k :
            FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n)), hmem_summand k⟩) d :
          AssociatedGraded ℱ) =
      ∑ k ∈ (DirectSum.decompose (FreeAlgebra.weightedGrade F w) q).support,
        ((DirectSum.of (fun m ↦ ↥(𝒮 m)) k
          ⟨φ ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) q k :
            FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n)), hmem_summand k⟩) d :
          AssociatedGraded ℱ) := by
    rw [DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [hcoe_sum]
  by_cases hmem : d ∈ (DirectSum.decompose (FreeAlgebra.weightedGrade F w) q).support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro k _ hkd
      simp [DirectSum.of_apply, hkd]
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · have hzero : DirectSum.decompose (FreeAlgebra.weightedGrade F w) q d = 0 :=
        DFinsupp.notMem_support_iff.mp hmem
      simp [hzero]
    · intro k hk
      have hkd : k ≠ d := fun h ↦ hmem (h ▸ hk)
      simp [DirectSum.of_apply, hkd]

end FilteredPresentation

section InitialIdeal

/-- The weighted initial two-sided ideal `initialIdeal F w J` associated to a two-sided ideal
`J : TwoSidedIdeal (FreeAlgebra F (Fin n))` under the ascending weighted filtration
`FreeAlgebra.weightedFiltration F w`, generated by all weighted leading projections
`weightedProj F w d y` of elements `y ∈ J ∩ weightedFiltration F w d`. -/
def initialIdeal (F : Type*) [Field F] {n : ℕ} (w : Fin n → ℕ)
    (J : TwoSidedIdeal (FreeAlgebra F (Fin n))) : TwoSidedIdeal (FreeAlgebra F (Fin n)) :=
  TwoSidedIdeal.span
    {p : FreeAlgebra F (Fin n) | ∃ (d : ℕ) (y : FreeAlgebra F (Fin n)),
      y ∈ J ∧ y ∈ FreeAlgebra.weightedFiltration F w d ∧ FreeAlgebra.weightedProj F w d y = p}

/-- Definitional expansion of `initialIdeal`. -/
theorem initialIdeal_def (F : Type*) [Field F] {n : ℕ} (w : Fin n → ℕ)
    (J : TwoSidedIdeal (FreeAlgebra F (Fin n))) :
    initialIdeal F w J = TwoSidedIdeal.span
      {p : FreeAlgebra F (Fin n) | ∃ (d : ℕ) (y : FreeAlgebra F (Fin n)),
        y ∈ J ∧ y ∈ FreeAlgebra.weightedFiltration F w d ∧
          FreeAlgebra.weightedProj F w d y = p} := by
  unfold initialIdeal
  rfl

/-- Every element `y ∈ J ∩ weightedFiltration F w d` has its degree-`d` weighted projection in
`initialIdeal F w J`. -/
theorem weightedProj_mem_initialIdeal (F : Type*) [Field F] {n : ℕ} (w : Fin n → ℕ)
    {J : TwoSidedIdeal (FreeAlgebra F (Fin n))} {d : ℕ} {y : FreeAlgebra F (Fin n)}
    (hy : y ∈ J) (hyd : y ∈ FreeAlgebra.weightedFiltration F w d) :
    FreeAlgebra.weightedProj F w d y ∈ initialIdeal F w J :=
  TwoSidedIdeal.subset_span ⟨d, y, hy, hyd, rfl⟩

/-- `initialIdeal F w` is monotone on two-sided ideals. -/
theorem initialIdeal_mono (F : Type*) [Field F] {n : ℕ} (w : Fin n → ℕ)
    {J₁ J₂ : TwoSidedIdeal (FreeAlgebra F (Fin n))} (hJ : J₁ ≤ J₂) :
    initialIdeal F w J₁ ≤ initialIdeal F w J₂ := by
  rw [initialIdeal_def, initialIdeal_def, TwoSidedIdeal.span_le]
  rintro p ⟨d, y, hy, hyd, rfl⟩
  exact TwoSidedIdeal.subset_span ⟨d, y, hJ hy, hyd, rfl⟩

private theorem weightedProj_mul_left_of_grade (F : Type*) [Field F] {n : ℕ} (w : Fin n → ℕ)
    {k d : ℕ} {c x : FreeAlgebra F (Fin n)} (hc : c ∈ FreeAlgebra.weightedGrade F w k) :
    FreeAlgebra.weightedProj F w (k + d) (c * x) = c * FreeAlgebra.weightedProj F w d x := by
  refine FreeAlgebra.ext_coeff fun u ↦ ?_
  rw [FreeAlgebra.coeff_weightedProj]
  by_cases hu : FreeMonoid.weightedLength w u = k + d
  · rw [ite_eq_left hu, FreeAlgebra.coeff_mul, FreeAlgebra.coeff_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsplit : FreeMonoid.ofList (u.toList.take j) *
        FreeMonoid.ofList (u.toList.drop j) = u :=
      FreeMonoid.ext (List.take_append_drop j u.toList)
    have hlen : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take j)) +
        FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop j)) = k + d := by
      rw [← FreeMonoid.weightedLength_mul, hsplit, hu]
    rw [FreeAlgebra.coeff_weightedProj]
    by_cases h1 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take j)) = k
    · have h2 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop j)) = d := by
        omega
      rw [ite_eq_left h2]
    · rw [hc _ h1, zero_mul, zero_mul]
  · rw [ite_eq_right hu]
    symm
    rw [FreeAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsplit : FreeMonoid.ofList (u.toList.take j) *
        FreeMonoid.ofList (u.toList.drop j) = u :=
      FreeMonoid.ext (List.take_append_drop j u.toList)
    have hlen : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take j)) +
        FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop j)) =
        FreeMonoid.weightedLength w u := by
      rw [← FreeMonoid.weightedLength_mul, hsplit]
    rw [FreeAlgebra.coeff_weightedProj]
    by_cases h1 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take j)) = k
    · have h2 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop j)) ≠ d := by
        omega
      rw [ite_eq_right h2, mul_zero]
    · rw [hc _ h1, zero_mul]

private theorem weightedProj_mul_right_of_grade (F : Type*) [Field F] {n : ℕ} (w : Fin n → ℕ)
    {k d : ℕ} {c x : FreeAlgebra F (Fin n)} (hc : c ∈ FreeAlgebra.weightedGrade F w k) :
    FreeAlgebra.weightedProj F w (d + k) (x * c) = FreeAlgebra.weightedProj F w d x * c := by
  refine FreeAlgebra.ext_coeff fun u ↦ ?_
  rw [FreeAlgebra.coeff_weightedProj]
  by_cases hu : FreeMonoid.weightedLength w u = d + k
  · rw [ite_eq_left hu, FreeAlgebra.coeff_mul, FreeAlgebra.coeff_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsplit : FreeMonoid.ofList (u.toList.take j) *
        FreeMonoid.ofList (u.toList.drop j) = u :=
      FreeMonoid.ext (List.take_append_drop j u.toList)
    have hlen : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take j)) +
        FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop j)) = d + k := by
      rw [← FreeMonoid.weightedLength_mul, hsplit, hu]
    rw [FreeAlgebra.coeff_weightedProj]
    by_cases h2 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop j)) = k
    · have h1 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take j)) = d := by
        omega
      rw [ite_eq_left h1]
    · rw [hc _ h2, mul_zero, mul_zero]
  · rw [ite_eq_right hu]
    symm
    rw [FreeAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsplit : FreeMonoid.ofList (u.toList.take j) *
        FreeMonoid.ofList (u.toList.drop j) = u :=
      FreeMonoid.ext (List.take_append_drop j u.toList)
    have hlen : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take j)) +
        FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop j)) =
        FreeMonoid.weightedLength w u := by
      rw [← FreeMonoid.weightedLength_mul, hsplit]
    rw [FreeAlgebra.coeff_weightedProj]
    by_cases h2 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.drop j)) = k
    · have h1 : FreeMonoid.weightedLength w (FreeMonoid.ofList (u.toList.take j)) ≠ d := by
        omega
      rw [ite_eq_right h1, zero_mul]
    · rw [hc _ h2, mul_zero]

private theorem weightedProj_of_mem_initialIdeal (F : Type*) [Field F] {n : ℕ} (w : Fin n → ℕ)
    {J : TwoSidedIdeal (FreeAlgebra F (Fin n))} {x : FreeAlgebra F (Fin n)}
    (hx : x ∈ initialIdeal F w J) (m : ℕ) :
    ∃ y ∈ J, y ∈ FreeAlgebra.weightedFiltration F w m ∧
      FreeAlgebra.weightedProj F w m y = FreeAlgebra.weightedProj F w m x := by
  classical
  rw [initialIdeal_def] at hx
  induction hx using TwoSidedIdeal.span_induction generalizing m with
  | mem p hp =>
    rcases hp with ⟨d, y, hy, hyd, rfl⟩
    by_cases hdm : d = m
    · subst hdm
      exact ⟨y, hy, hyd,
        (FreeAlgebra.weightedProj_of_mem_weightedGrade
          (FreeAlgebra.weightedProj_mem_weightedGrade w d y)).symm⟩
    · refine ⟨0, J.zero_mem, Submodule.zero_mem _, ?_⟩
      rw [map_zero]
      symm
      exact FreeAlgebra.weightedProj_of_mem_weightedGrade_ne
        (FreeAlgebra.weightedProj_mem_weightedGrade w d y) hdm
  | zero =>
    exact ⟨0, J.zero_mem, Submodule.zero_mem _, by simp⟩
  | add u v _ _ ihu ihv =>
    obtain ⟨yu, hyu, hyud, hpu⟩ := ihu m
    obtain ⟨yv, hyv, hyvd, hpv⟩ := ihv m
    exact ⟨yu + yv, J.add_mem hyu hyv, Submodule.add_mem _ hyud hyvd, by
      rw [map_add, map_add, hpu, hpv]⟩
  | neg u _ ihu =>
    obtain ⟨yu, hyu, hyud, hpu⟩ := ihu m
    exact ⟨-yu, J.neg_mem hyu, Submodule.neg_mem _ hyud, by
      rw [map_neg, map_neg, hpu]⟩
  | left_absorb a u _ ihu =>
    let S := (DirectSum.decompose (FreeAlgebra.weightedGrade F w) a).support
    have ha_sum : a = ∑ k ∈ S, ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) a k :
        FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n)) :=
      (DirectSum.sum_support_decompose (FreeAlgebra.weightedGrade F w) a).symm
    have hterm : ∀ k : ℕ, ∃ yk ∈ J, yk ∈ FreeAlgebra.weightedFiltration F w m ∧
        FreeAlgebra.weightedProj F w m yk =
          FreeAlgebra.weightedProj F w m
            (((DirectSum.decompose (FreeAlgebra.weightedGrade F w) a k :
              FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n)) * u) := by
      intro k
      by_cases hkm : k ≤ m
      · obtain ⟨yu, hyu, hyud, hpu⟩ := ihu (m - k)
        let ak := ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) a k :
          FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n))
        refine ⟨ak * yu, J.mul_mem_left ak yu hyu, ?_, ?_⟩
        · have hak_filt : ak ∈ FreeAlgebra.weightedFiltration F w k :=
            FreeAlgebra.weightedGrade_le_weightedFiltration F w le_rfl
              (DirectSum.decompose (FreeAlgebra.weightedGrade F w) a k).2
          have hprod : ak * yu ∈ FreeAlgebra.weightedFiltration F w (k + (m - k)) :=
            SetLike.mul_mem_graded hak_filt hyud
          simpa [Nat.add_sub_of_le hkm] using hprod
        · have hk_eq : k + (m - k) = m := Nat.add_sub_of_le hkm
          have h1 := weightedProj_mul_left_of_grade F w (x := yu)
            (DirectSum.decompose (FreeAlgebra.weightedGrade F w) a k).2 (d := m - k)
          have h2 := weightedProj_mul_left_of_grade F w (x := u)
            (DirectSum.decompose (FreeAlgebra.weightedGrade F w) a k).2 (d := m - k)
          rw [hk_eq] at h1 h2
          rw [h1, h2, hpu]
      · refine ⟨0, J.zero_mem, Submodule.zero_mem _, ?_⟩
        rw [map_zero]
        symm
        refine FreeAlgebra.ext_coeff fun w0 ↦ ?_
        rw [FreeAlgebra.coeff_weightedProj, map_zero]
        split_ifs with hw0
        · rw [FreeAlgebra.coeff_mul]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hsplit : FreeMonoid.ofList (w0.toList.take j) *
              FreeMonoid.ofList (w0.toList.drop j) = w0 :=
            FreeMonoid.ext (List.take_append_drop j w0.toList)
          have hlen : FreeMonoid.weightedLength w (FreeMonoid.ofList (w0.toList.take j)) +
              FreeMonoid.weightedLength w (FreeMonoid.ofList (w0.toList.drop j)) = m := by
            rw [← FreeMonoid.weightedLength_mul, hsplit, hw0]
          have hne : FreeMonoid.weightedLength w (FreeMonoid.ofList (w0.toList.take j)) ≠ k := by
            omega
          rw [(DirectSum.decompose (FreeAlgebra.weightedGrade F w) a k).2 _ hne, zero_mul]
        · rfl
    choose yk hyk_mem hyk_filt hyk_proj using hterm
    refine ⟨∑ k ∈ S, yk k, ?_, ?_, ?_⟩
    · clear hyk_filt hyk_proj
      induction S using Finset.induction with
      | empty => simp [J.zero_mem]
      | insert k s hk ih =>
        rw [Finset.sum_insert hk]
        exact J.add_mem (hyk_mem k) ih
    · exact sum_mem fun k _ ↦ hyk_filt k
    · rw [map_sum]
      conv_rhs => rw [ha_sum, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hyk_proj k
  | right_absorb b u _ ihu =>
    let S := (DirectSum.decompose (FreeAlgebra.weightedGrade F w) b).support
    have hb_sum : b = ∑ k ∈ S, ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) b k :
        FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n)) :=
      (DirectSum.sum_support_decompose (FreeAlgebra.weightedGrade F w) b).symm
    have hterm : ∀ k : ℕ, ∃ yk ∈ J, yk ∈ FreeAlgebra.weightedFiltration F w m ∧
        FreeAlgebra.weightedProj F w m yk =
          FreeAlgebra.weightedProj F w m
            (u * ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) b k :
              FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n))) := by
      intro k
      by_cases hkm : k ≤ m
      · obtain ⟨yu, hyu, hyud, hpu⟩ := ihu (m - k)
        let bk := ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) b k :
          FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n))
        refine ⟨yu * bk, J.mul_mem_right yu bk hyu, ?_, ?_⟩
        · have hbk_filt : bk ∈ FreeAlgebra.weightedFiltration F w k :=
            FreeAlgebra.weightedGrade_le_weightedFiltration F w le_rfl
              (DirectSum.decompose (FreeAlgebra.weightedGrade F w) b k).2
          have hprod : yu * bk ∈ FreeAlgebra.weightedFiltration F w ((m - k) + k) :=
            SetLike.mul_mem_graded hyud hbk_filt
          simpa [Nat.sub_add_cancel hkm] using hprod
        · have hk_eq : (m - k) + k = m := Nat.sub_add_cancel hkm
          have h1 := weightedProj_mul_right_of_grade F w (x := yu)
            (DirectSum.decompose (FreeAlgebra.weightedGrade F w) b k).2 (d := m - k)
          have h2 := weightedProj_mul_right_of_grade F w (x := u)
            (DirectSum.decompose (FreeAlgebra.weightedGrade F w) b k).2 (d := m - k)
          rw [hk_eq] at h1 h2
          rw [h1, h2, hpu]
      · refine ⟨0, J.zero_mem, Submodule.zero_mem _, ?_⟩
        rw [map_zero]
        symm
        refine FreeAlgebra.ext_coeff fun w0 ↦ ?_
        rw [FreeAlgebra.coeff_weightedProj, map_zero]
        split_ifs with hw0
        · rw [FreeAlgebra.coeff_mul]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hsplit : FreeMonoid.ofList (w0.toList.take j) *
              FreeMonoid.ofList (w0.toList.drop j) = w0 :=
            FreeMonoid.ext (List.take_append_drop j w0.toList)
          have hlen : FreeMonoid.weightedLength w (FreeMonoid.ofList (w0.toList.take j)) +
              FreeMonoid.weightedLength w (FreeMonoid.ofList (w0.toList.drop j)) = m := by
            rw [← FreeMonoid.weightedLength_mul, hsplit, hw0]
          have hne : FreeMonoid.weightedLength w (FreeMonoid.ofList (w0.toList.drop j)) ≠ k := by
            omega
          rw [(DirectSum.decompose (FreeAlgebra.weightedGrade F w) b k).2 _ hne, mul_zero]
        · rfl
    choose yk hyk_mem hyk_filt hyk_proj using hterm
    refine ⟨∑ k ∈ S, yk k, ?_, ?_, ?_⟩
    · clear hyk_filt hyk_proj
      induction S using Finset.induction with
      | empty => simp [J.zero_mem]
      | insert k s hk ih =>
        rw [Finset.sum_insert hk]
        exact J.add_mem (hyk_mem k) ih
    · exact sum_mem fun k _ ↦ hyk_filt k
    · rw [map_sum]
      conv_rhs => rw [hb_sum, Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hyk_proj k

/-- **McConnell–Robson Proposition 6.7**: comparable two-sided ideals of a weighted free algebra
having the same weighted initial ideal coincide. -/
theorem initialIdeal_injective_of_le (F : Type*) [Field F] {n : ℕ} (w : Fin n → ℕ)
    {J₁ J₂ : TwoSidedIdeal (FreeAlgebra F (Fin n))} (hle : J₁ ≤ J₂)
    (heq : initialIdeal F w J₁ = initialIdeal F w J₂) :
    J₁ = J₂ := by
  refine le_antisymm hle fun x hx ↦ ?_
  obtain ⟨d, hd⟩ := Algebra.Filtration.exists_mem (FreeAlgebra.weightedFiltration F w) x
  have hrec : ∀ m : ℕ, ∀ y ∈ J₂, y ∈ FreeAlgebra.weightedFiltration F w m → y ∈ J₁ := by
    intro m
    induction m with
    | zero =>
      intro y hy hyd
      have hp : FreeAlgebra.weightedProj F w 0 y = y := by
        refine FreeAlgebra.ext_coeff fun u ↦ ?_
        rw [FreeAlgebra.coeff_weightedProj]
        split_ifs with hu
        · rfl
        · exact (hyd u (Nat.pos_of_ne_zero hu)).symm
      have hproj_mem : FreeAlgebra.weightedProj F w 0 y ∈ initialIdeal F w J₁ := by
        rw [heq]
        exact weightedProj_mem_initialIdeal F w hy hyd
      obtain ⟨z, hzJ₁, hz0, hzp⟩ := weightedProj_of_mem_initialIdeal F w hproj_mem 0
      have hz_eq : FreeAlgebra.weightedProj F w 0 z = z := by
        refine FreeAlgebra.ext_coeff fun u ↦ ?_
        rw [FreeAlgebra.coeff_weightedProj]
        split_ifs with hu
        · rfl
        · exact (hz0 u (Nat.pos_of_ne_zero hu)).symm
      have hyz : z = y := by
        have hproj_idem : FreeAlgebra.weightedProj F w 0 (FreeAlgebra.weightedProj F w 0 y) =
            FreeAlgebra.weightedProj F w 0 y :=
          FreeAlgebra.weightedProj_of_mem_weightedGrade
            (FreeAlgebra.weightedProj_mem_weightedGrade w 0 y)
        rw [← hz_eq, hzp, hproj_idem, hp]
      exact hyz ▸ hzJ₁
    | succ m ih =>
      intro y hy hyd
      have hproj_mem : FreeAlgebra.weightedProj F w (m + 1) y ∈ initialIdeal F w J₁ := by
        rw [heq]
        exact weightedProj_mem_initialIdeal F w hy hyd
      obtain ⟨z, hzJ₁, hzm, hzp⟩ := weightedProj_of_mem_initialIdeal F w hproj_mem (m + 1)
      have hproj_idem : FreeAlgebra.weightedProj F w (m + 1)
          (FreeAlgebra.weightedProj F w (m + 1) y) =
          FreeAlgebra.weightedProj F w (m + 1) y :=
        FreeAlgebra.weightedProj_of_mem_weightedGrade
          (FreeAlgebra.weightedProj_mem_weightedGrade w (m + 1) y)
      rw [hproj_idem] at hzp
      have hdiff_filt : y - z ∈ FreeAlgebra.weightedFiltration F w m := by
        intro u hu
        rw [map_sub]
        by_cases hlen : FreeMonoid.weightedLength w u = m + 1
        · have hcu : FreeAlgebra.coeff F u (FreeAlgebra.weightedProj F w (m + 1) z) =
              FreeAlgebra.coeff F u (FreeAlgebra.weightedProj F w (m + 1) y) :=
            congrArg (FreeAlgebra.coeff F u) hzp
          rw [FreeAlgebra.coeff_weightedProj, FreeAlgebra.coeff_weightedProj,
            ite_eq_left hlen, ite_eq_left hlen] at hcu
          rw [hcu, sub_self]
        · have hgt : m + 1 < FreeMonoid.weightedLength w u := by omega
          rw [hyd u hgt, hzm u hgt, sub_self]
      have hdiff_mem : y - z ∈ J₁ := ih (y - z) (J₂.sub_mem hy (hle hzJ₁)) hdiff_filt
      have hsum : (y - z) + z = y := sub_add_cancel y z
      exact hsum ▸ J₁.add_mem hdiff_mem hzJ₁
  exact hrec d x hx hd

end InitialIdeal

section FilteredPresentation

variable {F R : Type*} [Field F] [Ring R] [Algebra F R]

/-- If an `F`-algebra `R` admits an exhaustive ring filtration `ℱ` whose associated graded algebra
`AssociatedGraded ℱ` is associatively finitely presented over `F`, then `R` itself is associatively
finitely presented over `F`. (Generalizes Lemma 2.4 of `arXiv:2211.00935` by dropping the unused
finite-dimensionality hypothesis on the filtered pieces.) -/
theorem isAssocFinitelyPresented_of_associatedGraded
    (ℱ : ℕ → Submodule F R) [IsRingFiltration ℱ (prev ℱ)] [IsExhaustive ℱ]
    (hfp : Algebra.IsAssocFinitelyPresented F (AssociatedGraded ℱ)) :
    Algebra.IsAssocFinitelyPresented F R := by
  classical
  let _ := associatedGradedGradedAlgebra ℱ
  let 𝒮 := DirectSum.summand F (GradedPiece ℱ)
  obtain ⟨S₀, hS₀fin, hS₀gen⟩ := hfp.exists_finite_isGeneratingSet
  obtain ⟨s₀, rfl⟩ := hS₀fin.exists_finset_coe
  have hS₀top : Algebra.adjoin F (s₀ : Set (AssociatedGraded ℱ)) = ⊤ :=
    Algebra.isGeneratingSet_iff_adjoin_eq_top.mp hS₀gen
  let comps : Finset (Σ d : ℕ, GradedPiece ℱ d) :=
    s₀.biUnion fun g ↦ (DirectSum.decompose 𝒮 g).support.image fun d ↦
      ⟨d, g d⟩
  let n : ℕ := comps.card
  let e : Fin n ≃ comps := (Fintype.equivFinOfCardEq (Fintype.card_coe comps)).symm
  let w : Fin n → ℕ := fun i ↦ (e i).1.1
  let piece : ∀ i : Fin n, GradedPiece ℱ (w i) := fun i ↦ (e i).1.2
  have hlift : ∀ i : Fin n, ∃ x : ℱ (w i), principalSymbol ℱ (w i) x = piece i :=
    fun i ↦ principalSymbol_surjective ℱ (w i) (piece i)
  choose a ha_sym using hlift
  let aR : Fin n → R := fun i ↦ (a i : R)
  have ha_mem : ∀ i : Fin n, aR i ∈ ℱ (w i) := fun i ↦ (a i).2
  let π : FreeAlgebra F (Fin n) →ₐ[F] R := FreeAlgebra.lift F aR
  let φ : FreeAlgebra F (Fin n) →ₐ[F] AssociatedGraded ℱ :=
    FreeAlgebra.lift F fun i ↦ symbol ℱ (w i) (a i)
  have hφ_surj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hS₀top, Algebra.adjoin_le_iff]
    intro g hg
    have hg_sum : g = ∑ d ∈ (DirectSum.decompose 𝒮 g).support,
        (DirectSum.decompose 𝒮 g d : AssociatedGraded ℱ) :=
      (DirectSum.sum_support_decompose 𝒮 g).symm
    rw [hg_sum]
    refine sum_mem fun d hd ↦ ?_
    have hcomp : (⟨d, g d⟩ : Σ k : ℕ, GradedPiece ℱ k) ∈ comps :=
      Finset.mem_biUnion.mpr ⟨g, Finset.mem_coe.mp hg,
        Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
    let i : Fin n := e.symm ⟨⟨d, g d⟩, hcomp⟩
    have hei : e i = ⟨⟨d, g d⟩, hcomp⟩ := e.apply_symm_apply _
    have hei1 : (e i).1 = ⟨d, g d⟩ := congrArg Subtype.val hei
    have hdw : w i = d := congrArg Sigma.fst hei1
    have hpi : ∀ (h : w i = d), (h ▸ piece i : GradedPiece ℱ d) = g d := fun h ↦ by
      rw [← heq_iff_eq]
      exact (eqRec_heq h (e i).1.2).trans (Sigma.ext_iff.mp hei1).2
    have hsym_eq : symbol ℱ (w i) (a i) =
        (DirectSum.decompose 𝒮 g d : AssociatedGraded ℱ) := by
      have hdec : (DirectSum.decompose 𝒮 g d : AssociatedGraded ℱ) =
          DirectSum.of (GradedPiece ℱ) d (g d) :=
        DirectSum.coe_decompose_summand g d
      rw [hdec, ← lof_principalSymbol, DirectSum.lof_eq_of, ha_sym i]
      have hof : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (x : GradedPiece ℱ d₁) (y : GradedPiece ℱ d₂),
          (hd ▸ x) = y →
          DirectSum.of (GradedPiece ℱ) d₁ x = DirectSum.of (GradedPiece ℱ) d₂ y := by
        intro d₁ d₂ hd x y hxy
        subst hd; subst hxy; rfl
      exact hof hdw (piece i) (g d) (hpi hdw)
    rw [← hsym_eq]
    exact ⟨FreeAlgebra.ι F i, FreeAlgebra.lift_ι_apply _ i⟩
  have hsurj_filt : ∀ d : ℕ, ∀ r ∈ ℱ d,
      ∃ p ∈ FreeAlgebra.weightedFiltration F w d, π p = r := by
    intro d
    induction d with
    | zero =>
      intro r hr
      obtain ⟨q, hq⟩ := hφ_surj (symbol ℱ 0 ⟨r, hr⟩)
      let p := FreeAlgebra.weightedProj F w 0 q
      have hp_grade : p ∈ FreeAlgebra.weightedGrade F w 0 :=
        FreeAlgebra.weightedProj_mem_weightedGrade w 0 q
      have hp_filt : p ∈ FreeAlgebra.weightedFiltration F w 0 :=
        FreeAlgebra.weightedGrade_le_weightedFiltration F w le_rfl hp_grade
      have hp_sym : φ p = symbol ℱ 0 ⟨r, hr⟩ := by
        have hdec : φ p = (DirectSum.decompose 𝒮 (φ q) 0 : AssociatedGraded ℱ) :=
          (gradedLift_decompose_eq w aR ℱ ha_mem q 0).symm
        rw [hdec, hq, DirectSum.coe_decompose_summand]
        have h0 : (symbol ℱ 0 ⟨r, hr⟩) 0 = principalSymbol ℱ 0 ⟨r, hr⟩ := by
          change DirectSum.lof F ℕ (GradedPiece ℱ) 0 (principalSymbol ℱ 0 ⟨r, hr⟩) 0 = _
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        rw [h0, ← lof_principalSymbol, DirectSum.lof_eq_of]
      rw [gradedLift_weightedGrade w aR ℱ ha_mem hp_grade] at hp_sym
      have hdiff_sym : symbol ℱ 0 ⟨π p - r, Submodule.sub_mem _
          (eval_weightedGrade_mem w aR ℱ ha_mem hp_grade) hr⟩ = 0 := by
        rw [show (⟨π p - r, Submodule.sub_mem _
            (eval_weightedGrade_mem w aR ℱ ha_mem hp_grade) hr⟩ : ℱ 0) =
            ⟨FreeAlgebra.lift F aR p, eval_weightedGrade_mem w aR ℱ ha_mem hp_grade⟩ -
            ⟨r, hr⟩ from rfl, map_sub, hp_sym, sub_self]
      rw [symbol_eq_zero_iff, prev_zero, Submodule.mem_bot] at hdiff_sym
      exact ⟨p, hp_filt, sub_eq_zero.mp hdiff_sym⟩
    | succ d ih =>
      intro r hr
      obtain ⟨q, hq⟩ := hφ_surj (symbol ℱ (d + 1) ⟨r, hr⟩)
      let p₁ := FreeAlgebra.weightedProj F w (d + 1) q
      have hp₁_grade : p₁ ∈ FreeAlgebra.weightedGrade F w (d + 1) :=
        FreeAlgebra.weightedProj_mem_weightedGrade w (d + 1) q
      have hp₁_filt : p₁ ∈ FreeAlgebra.weightedFiltration F w (d + 1) :=
        FreeAlgebra.weightedGrade_le_weightedFiltration F w le_rfl hp₁_grade
      have hp₁_sym : φ p₁ = symbol ℱ (d + 1) ⟨r, hr⟩ := by
        have hdec : φ p₁ = (DirectSum.decompose 𝒮 (φ q) (d + 1) : AssociatedGraded ℱ) :=
          (gradedLift_decompose_eq w aR ℱ ha_mem q (d + 1)).symm
        rw [hdec, hq, DirectSum.coe_decompose_summand]
        have h0 : (symbol ℱ (d + 1) ⟨r, hr⟩) (d + 1) =
            principalSymbol ℱ (d + 1) ⟨r, hr⟩ := by
          change DirectSum.lof F ℕ (GradedPiece ℱ) (d + 1)
            (principalSymbol ℱ (d + 1) ⟨r, hr⟩) (d + 1) = _
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        rw [h0, ← lof_principalSymbol, DirectSum.lof_eq_of]
      rw [gradedLift_weightedGrade w aR ℱ ha_mem hp₁_grade] at hp₁_sym
      have hdiff_sym : symbol ℱ (d + 1) ⟨r - π p₁, Submodule.sub_mem _
          hr (eval_weightedGrade_mem w aR ℱ ha_mem hp₁_grade)⟩ = 0 := by
        rw [show (⟨r - π p₁, Submodule.sub_mem _
            hr (eval_weightedGrade_mem w aR ℱ ha_mem hp₁_grade)⟩ : ℱ (d + 1)) =
            ⟨r, hr⟩ - ⟨FreeAlgebra.lift F aR p₁,
              eval_weightedGrade_mem w aR ℱ ha_mem hp₁_grade⟩ from rfl,
          map_sub, hp₁_sym, sub_self]
      rw [symbol_eq_zero_iff, prev_succ] at hdiff_sym
      obtain ⟨p₀, hp₀_filt, hp₀_eq⟩ := ih (r - π p₁) hdiff_sym
      refine ⟨p₁ + p₀, Submodule.add_mem _ hp₁_filt
        (FreeAlgebra.weightedFiltration_mono F w (Nat.le_succ d) hp₀_filt), ?_⟩
      rw [map_add, hp₀_eq, add_sub_cancel]
  have hπ_surj : Function.Surjective π := by
    intro r
    obtain ⟨d, hd⟩ := Algebra.Filtration.exists_mem ℱ r
    obtain ⟨p, _, hp⟩ := hsurj_filt d r hd
    exact ⟨p, hp⟩
  let I : TwoSidedIdeal (FreeAlgebra F (Fin n)) := TwoSidedIdeal.ker π
  have hker_eq : TwoSidedIdeal.ker φ = initialIdeal F w I := by
    refine le_antisymm ?_ ?_
    · intro x hx
      have hx0 : φ x = 0 := (TwoSidedIdeal.mem_ker φ).mp hx
      have hx_sum : x = ∑ k ∈ (DirectSum.decompose (FreeAlgebra.weightedGrade F w) x).support,
          ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) x k :
            FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n)) :=
        (DirectSum.sum_support_decompose (FreeAlgebra.weightedGrade F w) x).symm
      rw [hx_sum]
      refine sum_mem fun k _ ↦ ?_
      have hk_mem := (DirectSum.decompose (FreeAlgebra.weightedGrade F w) x k).2
      let xk := ((DirectSum.decompose (FreeAlgebra.weightedGrade F w) x k :
        FreeAlgebra.weightedGrade F w k) : FreeAlgebra F (Fin n))
      have hxk_proj : FreeAlgebra.weightedProj F w k xk = xk :=
        FreeAlgebra.weightedProj_of_mem_weightedGrade hk_mem
      have hφ_xk : φ xk = 0 := by
        have hdec : φ (FreeAlgebra.weightedProj F w k x) =
            (DirectSum.decompose 𝒮 (φ x) k : AssociatedGraded ℱ) :=
          (gradedLift_decompose_eq w aR ℱ ha_mem x k).symm
        have h0dec : DirectSum.decompose 𝒮 (0 : AssociatedGraded ℱ) = 0 := by
          exact map_zero (DirectSum.decomposeAddEquiv 𝒮)
        rw [hx0, h0dec, DFinsupp.zero_apply, ZeroMemClass.coe_zero] at hdec
        have hproj_eq : FreeAlgebra.weightedProj F w k x = xk := by
          refine FreeAlgebra.ext_coeff fun u ↦ ?_
          rw [FreeAlgebra.coeff_weightedProj, ← FreeAlgebra.coeff_decompose_weightedGrade]
        rw [hproj_eq] at hdec
        exact hdec
      rw [gradedLift_weightedGrade w aR ℱ ha_mem hk_mem, symbol_eq_zero_iff] at hφ_xk
      have hlift : ∃ q ∈ prev (FreeAlgebra.weightedFiltration F w) k, π q = π xk := by
        cases k with
        | zero =>
          rw [prev_zero, Submodule.mem_bot] at hφ_xk
          exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact hφ_xk.symm⟩
        | succ k' =>
          rw [prev_succ] at hφ_xk
          rw [prev_succ]
          exact hsurj_filt k' (π xk) hφ_xk
      obtain ⟨q, hq_prev, hq_eq⟩ := hlift
      have hsub_ker : xk - q ∈ I := by
        rw [TwoSidedIdeal.mem_ker, map_sub, hq_eq, sub_self]
      have hsub_filt : xk - q ∈ FreeAlgebra.weightedFiltration F w k :=
        Submodule.sub_mem _ (FreeAlgebra.weightedGrade_le_weightedFiltration F w le_rfl hk_mem)
          (IsFiltration.F_lt_le_F (FreeAlgebra.weightedFiltration F w)
            (prev (FreeAlgebra.weightedFiltration F w)) k hq_prev)
      have hproj_sub : FreeAlgebra.weightedProj F w k (xk - q) = xk := by
        rw [map_sub, hxk_proj]
        have hq0 : FreeAlgebra.weightedProj F w k q = 0 := by
          cases k with
          | zero =>
            rw [prev_zero, Submodule.mem_bot] at hq_prev
            rw [hq_prev, map_zero]
          | succ k' =>
            rw [prev_succ] at hq_prev
            refine FreeAlgebra.ext_coeff fun u ↦ ?_
            rw [FreeAlgebra.coeff_weightedProj, map_zero]
            split_ifs with hu
            · exact hq_prev u (by omega)
            · rfl
        rw [hq0, sub_zero]
      change xk ∈ initialIdeal F w I
      rw [← hproj_sub]
      exact weightedProj_mem_initialIdeal F w hsub_ker hsub_filt
    · rw [initialIdeal_def, TwoSidedIdeal.span_le]
      rintro p ⟨d, y, hyI, hyd, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      have hy0 : π y = 0 := (TwoSidedIdeal.mem_ker π).mp hyI
      have hproj_mem := FreeAlgebra.weightedProj_mem_weightedGrade w d y
      rw [gradedLift_weightedGrade w aR ℱ ha_mem hproj_mem, symbol_eq_zero_iff]
      have hdiff_filt : y - FreeAlgebra.weightedProj F w d y ∈
          prev (FreeAlgebra.weightedFiltration F w) d := by
        cases d with
        | zero =>
          rw [prev_zero, Submodule.mem_bot, sub_eq_zero]
          symm
          refine FreeAlgebra.ext_coeff fun u ↦ ?_
          rw [FreeAlgebra.coeff_weightedProj]
          split_ifs with hu
          · rfl
          · exact (hyd u (Nat.pos_of_ne_zero hu)).symm
        | succ d' =>
          rw [prev_succ]
          intro u hu
          rw [map_sub, FreeAlgebra.coeff_weightedProj]
          by_cases hlen : FreeMonoid.weightedLength w u = d' + 1
          · rw [ite_eq_left hlen, sub_self]
          · rw [ite_eq_right hlen, sub_zero]
            exact hyd u (by omega)
      have hdiff_eval : π (y - FreeAlgebra.weightedProj F w d y) ∈ prev ℱ d :=
        eval_prev_weightedFiltration_mem w aR ℱ ha_mem hdiff_filt
      rw [map_sub, hy0, zero_sub, neg_mem_iff] at hdiff_eval
      exact hdiff_eval
  obtain ⟨s, hs⟩ := hfp.exists_finset_ker_eq_span hφ_surj
  have hs_init : ∀ r ∈ s, r ∈ initialIdeal F w I := fun r hr ↦ by
    rw [← hker_eq, hs]
    exact TwoSidedIdeal.subset_span (Finset.mem_coe.mpr hr)
  let suppSet : FreeAlgebra F (Fin n) → Finset ℕ := fun r ↦
    (DirectSum.decompose (FreeAlgebra.weightedGrade F w) r).support
  have hcomp_lift : ∀ (r : FreeAlgebra F (Fin n)) (k : ℕ),
      r ∈ initialIdeal F w I →
        ∃ y : FreeAlgebra F (Fin n),
          y ∈ I ∧ y ∈ FreeAlgebra.weightedFiltration F w k ∧
            FreeAlgebra.weightedProj F w k y = FreeAlgebra.weightedProj F w k r :=
    fun r k hr ↦ weightedProj_of_mem_initialIdeal F w hr k
  have hs_comp : ∀ r : s, ∀ k : suppSet r.1, ∃ y : FreeAlgebra F (Fin n),
      y ∈ I ∧ y ∈ FreeAlgebra.weightedFiltration F w k.1 ∧
        FreeAlgebra.weightedProj F w k.1 y = FreeAlgebra.weightedProj F w k.1 r.1 :=
    fun r k ↦ hcomp_lift r.1 k.1 (hs_init r.1 r.2)
  choose yfin hyfin_I hyfin_filt hyfin_proj using hs_comp
  let t : Finset (FreeAlgebra F (Fin n)) :=
    Finset.univ.image fun p : Σ r : s, suppSet r.1 ↦ yfin p.1 p.2
  let J₁ : TwoSidedIdeal (FreeAlgebra F (Fin n)) := TwoSidedIdeal.span (t : Set _)
  have hJ₁_le : J₁ ≤ I := TwoSidedIdeal.span_le.mpr fun z hz ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨⟨r, k⟩, _, rfl⟩
    exact hyfin_I r k
  have hinit_eq : initialIdeal F w J₁ = initialIdeal F w I := by
    refine le_antisymm (initialIdeal_mono F w hJ₁_le) ?_
    rw [← hker_eq, hs, TwoSidedIdeal.span_le]
    intro r hr
    have hr_sum : r = ∑ k ∈ suppSet r,
        FreeAlgebra.weightedProj F w k r := by
      have hsum := (DirectSum.sum_support_decompose (FreeAlgebra.weightedGrade F w) r).symm
      conv_lhs => rw [hsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine FreeAlgebra.ext_coeff fun u ↦ ?_
      rw [FreeAlgebra.coeff_decompose_weightedGrade, FreeAlgebra.coeff_weightedProj]
    rw [SetLike.mem_coe, hr_sum]
    refine sum_mem fun k hk ↦ ?_
    let r' : s := ⟨r, Finset.mem_coe.mp hr⟩
    let k' : suppSet r'.1 := ⟨k, hk⟩
    have hy_J₁ : yfin r' k' ∈ J₁ := TwoSidedIdeal.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨r', k'⟩ :
        Σ r : s, suppSet r.1))))
    have hproj := weightedProj_mem_initialIdeal F w hy_J₁ (hyfin_filt r' k')
    rwa [hyfin_proj r' k'] at hproj
  have hI_eq : I = J₁ := (initialIdeal_injective_of_le F w hJ₁_le hinit_eq).symm
  exact ⟨n, π, t, hπ_surj, hI_eq⟩

/-- If an `F`-algebra `R` admits an exhaustive finite-dimensional ring filtration `ℱ` whose
associated graded algebra `AssociatedGraded ℱ` is left Noetherian, then `R` is associatively
finitely presented over `F`. -/
theorem isAssocFinitelyPresented_of_isNoetherianRing_associatedGraded
    (ℱ : ℕ → Submodule F R) [IsRingFiltration ℱ (prev ℱ)] [IsExhaustive ℱ]
    (hfin : ∀ n : ℕ, FiniteDimensional F (ℱ n))
    [hnoeth : IsNoetherianRing (AssociatedGraded ℱ)] :
    Algebra.IsAssocFinitelyPresented F R := by
  let _ := associatedGradedGradedAlgebra ℱ
  have hfp : Algebra.IsAssocFinitelyPresented F (AssociatedGraded ℱ) :=
    isAssocFinitelyPresented_of_graded_isNoetherianRing
      (DirectSum.summand F (GradedPiece ℱ))
      (finiteDimensional_associatedGraded_grade ℱ hfin)
  exact isAssocFinitelyPresented_of_associatedGraded ℱ hfp

/-- Every `F`-algebra admitting a finite-dimensional Noetherian filtration is associatively
finitely presented over `F`. -/
theorem AdmitsNoetherianFiltration.isAssocFinitelyPresented
    (h : AdmitsNoetherianFiltration F R) :
    Algebra.IsAssocFinitelyPresented F R := by
  rcases h with ⟨ℱ, _, _, hfin, _⟩
  exact isAssocFinitelyPresented_of_isNoetherianRing_associatedGraded ℱ hfin

end FilteredPresentation

end Papers.arxiv_2211_00935
