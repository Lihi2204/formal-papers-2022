module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V Gorbatsevich, "On maximal
   extensions of nilpotent Lie algebras", arXiv:2203.10271, https://arxiv.org/abs/2203.10271.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2203_10271.Defs
public import Papers.arxiv_2203_10271.FavreN7
public import Papers.arxiv_2203_10271.ProductExtensions
public import TauCeti.Algebra.Lie.Nilradical
public import TauCeti.Algebra.Lie.SemiDirect.Basic

import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.Solvable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_10271.MalcevSplitting
import Papers.arxiv_2203_10271.MaximalProductExtensions
import Papers.arxiv_2203_10271.Structure
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Solvable.Derived

/-!
# Counterexample to Šnobl's Conjecture via Malcev-Type Splitting Dimensions

This module formalizes Section 3 of V. V. Gorbatsevich, *On maximal extensions of nilpotent Lie
algebras* (`arXiv:2203.10271`), disproving L. Šnobl's conjecture on the uniqueness of
dimension-maximal solvable extensions of nilpotent Lie algebras over algebraically closed fields
of characteristic zero via the 8-dimensional nilpotent Lie algebra $N_8 = K \times \mathfrak{n}_7$.

## Main definitions

* `Papers.arxiv_2203_10271.N8`: the 8-dimensional nilpotent Lie algebra
  $K \times \mathfrak{n}_7$, where $\mathfrak{n}_7 = \mathrm{FavreN7}\ K$ is Favre's
  7-dimensional characteristically nilpotent Lie algebra.
* `Papers.arxiv_2203_10271.derivX`, `Papers.arxiv_2203_10271.derivD3`,
  `Papers.arxiv_2203_10271.derivD2`: derivations of `N8 K` acting diagonally on $K$ and via the
  zero, outer non-central ($e_2 \mapsto e_6,\, e_3 \mapsto e_7$), or outer central
  ($e_2 \mapsto e_7$) derivation on `FavreN7 K`.
* `Papers.arxiv_2203_10271.snoblR1`, `Papers.arxiv_2203_10271.snoblR2`,
  `Papers.arxiv_2203_10271.snoblR2Central`: the 9-dimensional dimension-maximal and
  inclusion-maximal solvable extensions of `N8 K`.
* `Papers.arxiv_2203_10271.snoblM2` and `Papers.arxiv_2203_10271.snoblR2ToSnoblM2`: the
  explicit 10-dimensional Malcev-type splitting of `snoblR2 K`.

## Main results

* `Papers.arxiv_2203_10271.finrank_le_nine_of_isSolvableExtension_N8`: every solvable extension
  of `N8 K` over a field of characteristic zero has dimension at most `9`.
* `Papers.arxiv_2203_10271.isDimensionMaximalSolvableExtension_snoblR1`,
  `Papers.arxiv_2203_10271.isDimensionMaximalSolvableExtension_snoblR2`,
  `Papers.arxiv_2203_10271.isDimensionMaximalSolvableExtension_snoblR2Central`: all three
  9-dimensional extensions are dimension-maximal and inclusion-maximal solvable extensions of
  `N8 K`.
* `Papers.arxiv_2203_10271.isEmpty_lieEquiv_snoblR1_snoblR2_via_malcevSplitting`: `snoblR1 K` and
  `snoblR2 K` are non-isomorphic because `snoblR1 K` is split (Malcev-type splitting dimension `9`)
  whereas `snoblR2 K` is non-split with Malcev-type splitting `snoblM2 K` of dimension `10`.
* `Papers.arxiv_2203_10271.not_snoblConjecture`: refutation of Šnobl's conjecture.
* `Papers.arxiv_2203_10271.exists_nonisomorphic_oneStep_solvableExtensions_prod_favreN7` and
  `Papers.arxiv_2203_10271.exists_nonisomorphic_solvableExtensions_prod_favreN7`: generalization
  to products $N_0 \times \mathfrak{n}_7$ where $N_0$ is not characteristically nilpotent,
  including dimension-maximality and inclusion-maximality over algebraically closed fields of
  characteristic zero.

## Source correspondence

* Section 3 of Gorbatsevich (`arXiv:2203.10271`): Šnobl's conjecture, counterexample using
  $k \oplus \mathfrak{n}_7$, Malcev-type splitting dimension comparison (`9 ≠ 10`), and product
  extensions $N_0 \oplus N_7$.

## Formalization Notes

None for the results in this module; the derivation-dimension comparison for `snoblR2` versus
`snoblR2Central` is formalized in `Papers.arxiv_2203_10271.OmirovDerivations`.
-/

public section

namespace Papers.arxiv_2203_10271

open LieAlgebra LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

local instance (priority := 100) instIsLieAbelianCommRingSnobl {R : Type*} [CommRing R] :
    IsLieAbelian R :=
  ⟨fun x y ↦ by rw [Ring.lie_def, mul_comm, sub_self]⟩

universe u v

/-! ### 1. The 8-dimensional nilpotent algebra `N8 K` and upper bound `dim R' ≤ 9` -/

/-- The 8-dimensional nilpotent Lie algebra $N_8 = K \times \mathfrak{n}_7$, where $\mathfrak{n}_7$
is Favre's 7-dimensional characteristically nilpotent Lie algebra `FavreN7 K`. -/
abbrev N8 (K : Type*) := K × FavreN7 K

/-- Over any field `K`, `N8 K` has dimension `8`. -/
theorem finrank_N8 (K : Type*) [Field K] : Module.finrank K (N8 K) = 8 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_favreN7]

/-- Over any commutative ring `K`, the nilradical of `N8 K` is the whole algebra `⊤`. -/
theorem nilradical_N8 (K : Type*) [CommRing K] :
    TauCeti.LieAlgebra.nilradical K (N8 K) = ⊤ := by
  have _ : LieRing.IsNilpotent (N8 K) := lieRing_isNilpotent_prod
  exact TauCeti.LieAlgebra.nilradical_eq_top_of_isNilpotent K (N8 K)

private theorem isNilpotent_derivation_N8_of_coord_zero {K : Type*} [Field K] [CharZero K]
    (D : LieDerivation K (N8 K) (N8 K)) (hD1 : (D (1, 0)).1 = 0) :
    IsNilpotent (D : Module.End K (N8 K)) := by
  let z₀ : FavreN7 K := (D (1, 0)).2
  have hz₀_cent : z₀ ∈ LieAlgebra.center K (FavreN7 K) := by
    rw [LieModule.mem_maxTrivSubmodule]; intro y
    have hbr : D ⁅((1 : K), (0 : FavreN7 K)), ((0 : K), y)⁆ = 0 := by
      have h0 : ⁅((1 : K), (0 : FavreN7 K)), ((0 : K), y)⁆ = 0 :=
        Prod.ext (trivial_lie_zero K K (1 : K) 0) (zero_lie y)
      rw [h0, map_zero]
    rw [D.apply_lie_eq_add] at hbr
    have hbr2 := congrArg Prod.snd hbr
    rw [Prod.snd_add, LieAlgebra.Prod.bracket_apply, LieAlgebra.Prod.bracket_apply] at hbr2
    rw [← lie_skew]; exact neg_eq_zero.mpr (by simpa [z₀] using hbr2)
  let D₇ : LieDerivation K (FavreN7 K) (FavreN7 K) :=
    { toLinearMap :=
        { toFun := fun y ↦ (D (0, y)).2,
          map_add' := fun y₁ y₂ ↦ by
            have h : ((0 : K), y₁ + y₂) = (0, y₁) + (0, y₂) := Prod.ext (add_zero 0).symm rfl
            rw [h, map_add, Prod.snd_add],
          map_smul' := fun c y ↦ by
            have h : ((0 : K), c • y) = c • ((0 : K), y) := Prod.ext (smul_zero c).symm rfl
            rw [h, map_smul]; rfl },
      leibniz' := fun y₁ y₂ ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hbr : ((0 : K), ⁅y₁, y₂⁆) = ⁅((0 : K), y₁), ((0 : K), y₂)⁆ :=
          Prod.ext (lie_zero (0 : K)).symm rfl
        rw [hbr, D.apply_lie_eq_sub]; rfl }
  have hD₇_ann_cent : ∀ w ∈ LieAlgebra.center K (FavreN7 K), D₇ w = 0 := by
    intro w hw; obtain ⟨c, rfl⟩ := (mem_center_favreN7_iff w).mp hw
    have he7 : D₇ (e7 K) = 0 := by
      rw [← (favreDerivEquiv K).symm_apply_apply D₇, favreDerivEquiv_symm_apply, favreDerivOfVec_e7]
    rw [map_smul, he7, smul_zero]
  have hD_cent_fst : ∀ w ∈ LieAlgebra.center K (FavreN7 K), (D (0, w)).1 = 0 := by
    intro w hw; obtain ⟨c, rfl⟩ := (mem_center_favreN7_iff w).mp hw
    have h1 : ((0 : K), c • e7 K) = c • ⁅((0 : K), e1 K), ((0 : K), e6 K)⁆ :=
      Prod.ext (by simp) (by simp [lie_e1_e6])
    rw [h1, map_smul, D.apply_lie_eq_add]
    simp only [Prod.smul_fst, Prod.fst_add, LieAlgebra.Prod.bracket_apply,
      trivial_lie_zero K K, add_zero, smul_zero]
  have hD_split : ∀ p : N8 K, D p = ((D (0, p.2)).1, p.1 • z₀ + D₇ p.2) := fun ⟨a, y⟩ ↦ by
    have hp : (a, y) = a • ((1 : K), (0 : FavreN7 K)) + (0, y) :=
      Prod.ext (by simp) (by simp)
    rw [hp, map_add, map_smul]; exact Prod.ext (by simp [hD1]) (by simp [z₀, D₇])
  obtain ⟨k, hk⟩ := forall_isNilpotent_derivation_of_isCharacteristicallyNilpotent
    (by rw [isCharacteristicallyNilpotent_iff]; infer_instance)
    (by rw [finrank_favreN7]; omega) D₇
  have hind : ∀ (m : ℕ) (p : N8 K),
      (((D : Module.End K (N8 K)) ^ m) p).2 - (((D₇ : Module.End K (FavreN7 K)) ^ m) p.2) ∈
        LieAlgebra.center K (FavreN7 K) := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro p; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change (D (((D : Module.End K (N8 K)) ^ m) p)).2 -
        D₇ (((D₇ : Module.End K (FavreN7 K)) ^ m) p.2) ∈ LieAlgebra.center K (FavreN7 K)
      rw [hD_split]
      have hrew : (((D : Module.End K (N8 K)) ^ m) p).1 • z₀ +
          D₇ (((D : Module.End K (N8 K)) ^ m) p).2 -
          D₇ (((D₇ : Module.End K (FavreN7 K)) ^ m) p.2) =
          (((D : Module.End K (N8 K)) ^ m) p).1 • z₀ +
            D₇ ((((D : Module.End K (N8 K)) ^ m) p).2 -
              (((D₇ : Module.End K (FavreN7 K)) ^ m) p.2)) := by rw [map_sub]; abel
      rw [hrew, hD₇_ann_cent _ (ih p), add_zero]
      exact (LieAlgebra.center K (FavreN7 K)).smul_mem _ hz₀_cent
  refine ⟨k + 2, LinearMap.ext fun p ↦ ?_⟩
  have hk_cent : (((D : Module.End K (N8 K)) ^ k) p).2 ∈ LieAlgebra.center K (FavreN7 K) := by
    have h := hind k p; rw [hk, LinearMap.zero_apply, sub_zero] at h; exact h
  have hstep1 : ((D : Module.End K (N8 K)) ^ (k + 1)) p =
      (0, (((D : Module.End K (N8 K)) ^ k) p).1 • z₀) := by
    rw [pow_succ', mul_apply_eq_comp]; change D (((D : Module.End K (N8 K)) ^ k) p) = _
    rw [hD_split, hD_cent_fst _ hk_cent, hD₇_ann_cent _ hk_cent, add_zero]
  rw [pow_succ', mul_apply_eq_comp, hstep1]
  change D (0, (((D : Module.End K (N8 K)) ^ k) p).1 • z₀) = 0
  have hz_smul : (((D : Module.End K (N8 K)) ^ k) p).1 • z₀ ∈ LieAlgebra.center K (FavreN7 K) :=
    (LieAlgebra.center K (FavreN7 K)).smul_mem _ hz₀_cent
  rw [hD_split, hD_cent_fst _ hz_smul, zero_smul, zero_add, hD₇_ann_cent _ hz_smul]; rfl

/-- Over any field `K` of characteristic zero, every solvable extension of `N8 K` has dimension
at most `9`. -/
theorem finrank_le_nine_of_isSolvableExtension_N8 {K R' : Type*} [Field K] [CharZero K]
    [LieRing R'] [LieAlgebra K R'] (hExt : IsSolvableExtension K (N8 K) R') :
    Module.finrank K R' ≤ 9 := by
  obtain ⟨⟨hfinR', ⟨φ⟩⟩, hsolR'⟩ := hExt
  let _ : FiniteDimensional K R' := hfinR'
  let N' := TauCeti.LieAlgebra.nilradical K R'
  let coordOne : LieDerivation K (N8 K) (N8 K) →ₗ[K] K :=
    { toFun := fun D ↦ (D ((1 : K), (0 : FavreN7 K))).1,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ψ : R' →ₗ[K] K :=
    coordOne.comp ((lieDerivationCongr φ).toLinearMap.comp (LieIdeal.ad N').toLinearMap)
  have hker : N'.toSubmodule ≤ LinearMap.ker ψ := by
    intro x hx; rw [LinearMap.mem_ker]
    change (lieDerivationCongr φ (LieIdeal.ad N' x) ((1 : K), (0 : FavreN7 K))).1 = 0
    let u₀ : N' := φ.symm ((1 : K), (0 : FavreN7 K))
    let xN : N' := ⟨x, hx⟩
    have hcomm : ⁅x, (u₀ : R')⁆ = 0 := by
      have h0 : ⁅((1 : K), (0 : FavreN7 K)), (φ xN : N8 K)⁆ = 0 :=
        Prod.ext (trivial_lie_zero K K _ _) (zero_lie _)
      have h1 : φ ⁅u₀, xN⁆ = 0 := by
        rw [LieEquiv.map_lie, φ.apply_symm_apply]; exact h0
      have h2 : ⁅u₀, xN⁆ = 0 :=
        φ.injective (h1.trans (map_zero φ).symm)
      have h3 : ⁅(u₀ : R'), x⁆ = 0 := congrArg Subtype.val h2
      rw [← lie_skew x (u₀ : R'), h3, neg_zero]
    have had0 : LieIdeal.ad N' x u₀ = 0 := by ext1; simp [hcomm]
    change (φ (LieIdeal.ad N' x u₀)).1 = 0
    rw [had0, map_zero]; rfl
  have hle_ker : LinearMap.ker ψ ≤ N'.toSubmodule := by
    intro x hx; rw [LinearMap.mem_ker] at hx
    change x ∈ TauCeti.LieAlgebra.nilradical K R'
    rw [mem_nilradical_iff_mem_radical_and_isNilpotent_ad]
    have htop_sol : LieAlgebra.IsSolvable (⊤ : LieIdeal K R') :=
      (LieAlgebra.solvable_iff_equiv_solvable (LieIdeal.topEquiv (R := K) (L := R'))).mpr hsolR'
    refine ⟨(le_sSup htop_sol : (⊤ : LieIdeal K R') ≤ LieAlgebra.radical K R')
      (LieSubmodule.mem_top x), ?_⟩
    let D₀ : LieDerivation K N' N' := LieIdeal.ad N' x
    let D : LieDerivation K (N8 K) (N8 K) := lieDerivationCongr φ D₀
    obtain ⟨k, hk⟩ := isNilpotent_derivation_N8_of_coord_zero D hx
    refine ⟨k + 1, LinearMap.ext fun y ↦ ?_⟩
    have hbr : ⁅x, y⁆ ∈ N' := TauCeti.derivedSeries_le_nilradical_of_isSolvable
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
    have hiter : ∀ (j : ℕ) (z : N'),
        (((LieAlgebra.ad K R' x : Module.End K R') ^ j) (z : R')) =
          (((D₀ : Module.End K N') ^ j) z : N') := fun j ↦ by
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro z; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
        simp [D₀, LieAlgebra.ad_apply]
    have hconj : ∀ (j : ℕ) (z : N'),
        ((D : Module.End K (N8 K)) ^ j) (φ z) = φ (((D₀ : Module.End K N') ^ j) z) := fun j ↦ by
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro z; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
        change φ (D₀ (φ.symm (φ (((D₀ : Module.End K N') ^ j) z)))) =
          φ (D₀ (((D₀ : Module.End K N') ^ j) z)); rw [φ.symm_apply_apply]
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, hiter k ⟨⁅x, y⁆, hbr⟩]
    have h0 : ((D : Module.End K (N8 K)) ^ k) (φ ⟨⁅x, y⁆, hbr⟩) = 0 := by
      rw [hk, LinearMap.zero_apply]
    rw [hconj k ⟨⁅x, y⁆, hbr⟩] at h0
    have h0' : ((D₀ : Module.End K N') ^ k) ⟨⁅x, y⁆, hbr⟩ = 0 :=
      φ.injective (h0.trans (map_zero φ).symm)
    simp [h0']
  let qMap : (R' ⧸ N'.toSubmodule) →ₗ[K] K := Submodule.liftQ N'.toSubmodule ψ hker
  have hq_inj : Function.Injective qMap :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot N'.toSubmodule ψ hker hle_ker)
  have hq_le : Module.finrank K (R' ⧸ N'.toSubmodule) ≤ 1 := by
    have h := LinearMap.finrank_le_finrank_of_injective hq_inj; rwa [Module.finrank_self] at h
  have hN'_eq : Module.finrank K N'.toSubmodule = 8 := by
    change Module.finrank K N' = 8; rw [φ.toLinearEquiv.finrank_eq, finrank_N8]
  have hadd := Submodule.finrank_quotient_add_finrank N'.toSubmodule; omega

/-! ### 2. Construction and maximality of `snoblR1`, `snoblR2`, and `snoblR2Central` -/

/-- Derivation of `N8 K = K × FavreN7 K` acting as the identity on `K` and `0` on `FavreN7 K`. -/
def derivX (K : Type*) [CommRing K] : LieDerivation K (N8 K) (N8 K) :=
  prodDeriv (idDeriv K K) 0

theorem derivX_def (K : Type*) [CommRing K] :
    (derivX K : N8 K → N8 K) = fun p ↦ (p.1, 0) :=
  funext fun p ↦ by simp [derivX]
@[simp, grind =] theorem derivX_apply {K : Type*} [CommRing K] (p : N8 K) :
    derivX K p = (p.1, 0) := by simp [derivX]

/-- Derivation of `N8 K = K × FavreN7 K` acting as `0` on `K` and `favreOuterNonCentralDeriv K`
($e_2 \mapsto e_6,\, e_3 \mapsto e_7$) on `FavreN7 K`. -/
def derivD3 (K : Type*) [CommRing K] : LieDerivation K (N8 K) (N8 K) :=
  prodDeriv 0 (favreOuterNonCentralDeriv K)

theorem derivD3_def (K : Type*) [CommRing K] :
    (derivD3 K : N8 K → N8 K) = fun p ↦ (0, favreOuterNonCentralDeriv K p.2) :=
  funext fun p ↦ by simp [derivD3]
@[simp, grind =] theorem derivD3_apply {K : Type*} [CommRing K] (p : N8 K) :
    derivD3 K p = (0, favreOuterNonCentralDeriv K p.2) := by simp [derivD3]

/-- Derivation of `N8 K = K × FavreN7 K` acting as `0` on `K` and `favreCentralDeriv2 K`
($e_2 \mapsto e_7$) on `FavreN7 K`. -/
def derivD2 (K : Type*) [CommRing K] : LieDerivation K (N8 K) (N8 K) :=
  prodDeriv 0 (favreCentralDeriv2 K)

theorem derivD2_def (K : Type*) [CommRing K] :
    (derivD2 K : N8 K → N8 K) = fun p ↦ (0, favreCentralDeriv2 K p.2) :=
  funext fun p ↦ by simp [derivD2]
@[simp, grind =] theorem derivD2_apply {K : Type*} [CommRing K] (p : N8 K) :
    derivD2 K p = (0, favreCentralDeriv2 K p.2) := by simp [derivD2]

/-- The 9-dimensional split maximal solvable extension $R_1 = \mathfrak{r}_2 \oplus \mathfrak{n}_7$
of `N8 K` induced by `derivX K`. -/
abbrev snoblR1 (K : Type*) [CommRing K] := (N8 K) ⋊⁅(derivX K).lineHom⁆ K

/-- The 9-dimensional non-split maximal solvable extension $R_2$ of `N8 K` induced by
`derivX K + derivD3 K`. -/
abbrev snoblR2 (K : Type*) [CommRing K] := (N8 K) ⋊⁅(derivX K + derivD3 K).lineHom⁆ K

/-- The 9-dimensional solvable extension $R_{2,\mathrm{central}}$ of `N8 K` induced by
`derivX K + derivD2 K` (using the outer central derivation $e_2 \mapsto e_7$). -/
abbrev snoblR2Central (K : Type*) [CommRing K] := (N8 K) ⋊⁅(derivX K + derivD2 K).lineHom⁆ K

private theorem derivX_eq_prodDeriv (K : Type*) [CommRing K] :
    derivX K = prodDeriv (idDeriv K K) 0 := rfl

private theorem derivD3_eq_prodDeriv (K : Type*) [CommRing K] :
    derivD3 K = prodDeriv 0 (favreOuterNonCentralDeriv K) := rfl

private theorem derivD2_eq_prodDeriv (K : Type*) [CommRing K] :
    derivD2 K = prodDeriv 0 (favreCentralDeriv2 K) := rfl

private theorem derivX_add_prodDeriv_eq (K : Type*) [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    derivX K + prodDeriv 0 D₇ = prodDeriv (idDeriv K K) D₇ :=
  LieDerivation.ext fun p ↦ by simp [derivX]

/-- Over any field `K`, `snoblR1 K` has dimension `9`. -/
theorem finrank_snoblR1 (K : Type*) [Field K] : Module.finrank K (snoblR1 K) = 9 := by
  have h := finrank_extProd (idDeriv K K) (0 : LieDerivation K (FavreN7 K) (FavreN7 K))
  rwa [Module.finrank_self] at h

/-- Over any field `K`, `snoblR1 K` is a solvable extension of `N8 K`. -/
theorem isSolvableExtension_snoblR1 (K : Type*) [Field K] :
    IsSolvableExtension K (N8 K) (snoblR1 K) :=
  isSolvableExtension_extProd (idDeriv_baseField_isSemisimple K) (idDeriv_baseField_ne_zero K) 0

/-- Over any field `K` of characteristic zero, `snoblR1 K` is a dimension-maximal solvable
extension of `N8 K`. -/
theorem isDimensionMaximalSolvableExtension_snoblR1 (K : Type*) [Field K] [CharZero K] :
    IsDimensionMaximalSolvableExtension K (N8 K) (snoblR1 K) :=
  ⟨isSolvableExtension_snoblR1 K, fun _ _ _ hL' ↦
    (finrank_le_nine_of_isSolvableExtension_N8 hL').trans_eq (finrank_snoblR1 K).symm⟩

/-- Over any field `K` of characteristic zero, `snoblR1 K` is an inclusion-maximal solvable
extension of `N8 K`. -/
theorem isInclusionMaximalSolvableExtension_snoblR1 (K : Type*) [Field K] [CharZero K] :
    IsInclusionMaximalSolvableExtension K (N8 K) (snoblR1 K) :=
  (isDimensionMaximalSolvableExtension_snoblR1 K).isInclusionMaximalSolvableExtension

/-- Over any field `K`, `snoblR2 K` has dimension `9`. -/
theorem finrank_snoblR2 (K : Type*) [Field K] : Module.finrank K (snoblR2 K) = 9 := by
  have h : derivX K + derivD3 K = prodDeriv (idDeriv K K) (favreOuterNonCentralDeriv K) :=
    derivX_add_prodDeriv_eq K (favreOuterNonCentralDeriv K)
  have h2 := finrank_extProd (idDeriv K K) (favreOuterNonCentralDeriv K)
  rw [Module.finrank_self] at h2
  exact (congrArg (fun D : LieDerivation K (N8 K) (N8 K) ↦
    Module.finrank K ((N8 K) ⋊⁅D.lineHom⁆ K)) h).trans h2

/-- Over any field `K`, `snoblR2 K` is a solvable extension of `N8 K`. -/
theorem isSolvableExtension_snoblR2 (K : Type*) [Field K] :
    IsSolvableExtension K (N8 K) (snoblR2 K) := by
  have h : derivX K + derivD3 K = prodDeriv (idDeriv K K) (favreOuterNonCentralDeriv K) :=
    derivX_add_prodDeriv_eq K (favreOuterNonCentralDeriv K)
  dsimp only [snoblR2]; rw [h]
  exact isSolvableExtension_extProd (idDeriv_baseField_isSemisimple K)
    (idDeriv_baseField_ne_zero K) (favreOuterNonCentralDeriv K)

/-- Over any field `K` of characteristic zero, `snoblR2 K` is a dimension-maximal solvable
extension of `N8 K`. -/
theorem isDimensionMaximalSolvableExtension_snoblR2 (K : Type*) [Field K] [CharZero K] :
    IsDimensionMaximalSolvableExtension K (N8 K) (snoblR2 K) :=
  ⟨isSolvableExtension_snoblR2 K, fun _ _ _ hL' ↦
    (finrank_le_nine_of_isSolvableExtension_N8 hL').trans_eq (finrank_snoblR2 K).symm⟩

/-- Over any field `K` of characteristic zero, `snoblR2 K` is an inclusion-maximal solvable
extension of `N8 K`. -/
theorem isInclusionMaximalSolvableExtension_snoblR2 (K : Type*) [Field K] [CharZero K] :
    IsInclusionMaximalSolvableExtension K (N8 K) (snoblR2 K) :=
  (isDimensionMaximalSolvableExtension_snoblR2 K).isInclusionMaximalSolvableExtension

/-- Over any field `K`, `snoblR2Central K` has dimension `9`. -/
theorem finrank_snoblR2Central (K : Type*) [Field K] : Module.finrank K (snoblR2Central K) = 9 := by
  have h : derivX K + derivD2 K = prodDeriv (idDeriv K K) (favreCentralDeriv2 K) :=
    derivX_add_prodDeriv_eq K (favreCentralDeriv2 K)
  have h2 := finrank_extProd (idDeriv K K) (favreCentralDeriv2 K)
  rw [Module.finrank_self] at h2
  exact (congrArg (fun D : LieDerivation K (N8 K) (N8 K) ↦
    Module.finrank K ((N8 K) ⋊⁅D.lineHom⁆ K)) h).trans h2

/-- Over any field `K`, `snoblR2Central K` is a solvable extension of `N8 K`. -/
theorem isSolvableExtension_snoblR2Central (K : Type*) [Field K] :
    IsSolvableExtension K (N8 K) (snoblR2Central K) := by
  have h : derivX K + derivD2 K = prodDeriv (idDeriv K K) (favreCentralDeriv2 K) :=
    derivX_add_prodDeriv_eq K (favreCentralDeriv2 K)
  dsimp only [snoblR2Central]; rw [h]
  exact isSolvableExtension_extProd (idDeriv_baseField_isSemisimple K)
    (idDeriv_baseField_ne_zero K) (favreCentralDeriv2 K)

/-- Over any field `K` of characteristic zero, `snoblR2Central K` is a dimension-maximal solvable
extension of `N8 K`. -/
theorem isDimensionMaximalSolvableExtension_snoblR2Central (K : Type*) [Field K] [CharZero K] :
    IsDimensionMaximalSolvableExtension K (N8 K) (snoblR2Central K) :=
  ⟨isSolvableExtension_snoblR2Central K, fun _ _ _ hL' ↦
    (finrank_le_nine_of_isSolvableExtension_N8 hL').trans_eq (finrank_snoblR2Central K).symm⟩

/-- Over any field `K` of characteristic zero, `snoblR2Central K` is an inclusion-maximal solvable
extension of `N8 K`. -/
theorem isInclusionMaximalSolvableExtension_snoblR2Central (K : Type*) [Field K] [CharZero K] :
    IsInclusionMaximalSolvableExtension K (N8 K) (snoblR2Central K) :=
  (isDimensionMaximalSolvableExtension_snoblR2Central K).isInclusionMaximalSolvableExtension

/-! ### 3. First proof of `snoblR1 ≄ snoblR2`: Malcev-type splitting dimensions (`9 ≠ 10`) -/

/-- `snoblR1 K` is a split Lie algebra (so its Malcev-type splitting has dimension `9`). -/
theorem isSplitLieAlgebra_snoblR1 (K : Type*) [Field K] :
    IsSplitLieAlgebra K (snoblR1 K) :=
  isSplitLieAlgebra_extProd_zero (idDeriv_baseField_isSemisimple K) (idDeriv_baseField_ne_zero K)

/-- Over any field `K` of characteristic zero, `snoblR2 K` is not a split Lie algebra. -/
theorem not_isSplitLieAlgebra_snoblR2 (K : Type*) [Field K] [CharZero K] :
    ¬ IsSplitLieAlgebra K (snoblR2 K) := by
  have h : derivX K + derivD3 K = prodDeriv (idDeriv K K) (favreOuterNonCentralDeriv K) :=
    derivX_add_prodDeriv_eq K (favreOuterNonCentralDeriv K)
  dsimp only [snoblR2]; rw [h]
  exact not_isSplitLieAlgebra_extProd_outer (idDeriv_baseField_isSemisimple K)
    (idDeriv_baseField_ne_zero K)

/-- Derivation of `snoblR2 K` acting as `derivX K` on `N8 K` and `0` on the `K`-factor, used to
construct the 10-dimensional Malcev-type splitting `snoblM2 K`. -/
def snoblM2Deriv (K : Type*) [CommRing K] : LieDerivation K (snoblR2 K) (snoblR2 K) where
  toLinearMap :=
    { toFun := fun z ↦ ⟨derivX K z.left, 0⟩,
      map_add' := fun z₁ z₂ ↦ LieAlgebra.SemiDirectSum.ext
        (map_add (derivX K) z₁.left z₂.left) (add_zero 0).symm,
      map_smul' := fun c z ↦ LieAlgebra.SemiDirectSum.ext
        (map_smul (derivX K) c z.left) (smul_zero c).symm }
  leibniz' z₁ z₂ := by
    refine LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.sub_eq_mk,
        map_zero, LieDerivation.coe_zero, Pi.zero_apply, add_zero, sub_zero,
        LieDerivation.lineHom_apply, LieDerivation.smul_apply, LieDerivation.add_apply,
        derivX_apply, derivD3_apply, LieAlgebra.Prod.bracket_apply, Prod.fst_sub, Prod.fst_add,
        Prod.smul_fst, smul_eq_mul, trivial_lie_zero K K, zero_add]
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.sub_eq_mk,
        map_zero, LieDerivation.coe_zero, Pi.zero_apply, add_zero, sub_zero,
        LieDerivation.lineHom_apply, LieDerivation.smul_apply, LieDerivation.add_apply,
        derivX_apply, derivD3_apply, LieAlgebra.Prod.bracket_apply, Prod.snd_sub, Prod.snd_add,
        Prod.smul_snd, lie_zero, smul_zero]
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.sub_eq_mk,
        trivial_lie_zero K K, sub_self]

/-- The explicit 10-dimensional Malcev-type splitting $M(R_2)$ of `snoblR2 K`. -/
abbrev snoblM2 (K : Type*) [CommRing K] := (snoblR2 K) ⋊⁅(snoblM2Deriv K).lineHom⁆ K

/-- Canonical embedding `snoblR2 K →ₗ⁅K⁆ snoblM2 K`. -/
def snoblR2ToSnoblM2 (K : Type*) [CommRing K] : snoblR2 K →ₗ⁅K⁆ snoblM2 K :=
  LieAlgebra.SemiDirectSum.inl (snoblM2Deriv K).lineHom

/-- Over any field `K`, `snoblM2 K` has dimension `10`. -/
theorem finrank_snoblM2 (K : Type*) [Field K] : Module.finrank K (snoblM2 K) = 10 := by
  rw [(LieAlgebra.SemiDirectSum.toProdl _).finrank_eq, Module.finrank_prod,
    finrank_snoblR2 K, Module.finrank_self K]

private def snoblR2EquivExtProd (K : Type*) [CommRing K] :
    snoblR2 K ≃ₗ⁅K⁆ ExtProd K K (idDeriv K K) (favreOuterNonCentralDeriv K) where
  toFun x := ⟨x.left, x.right⟩
  invFun x := ⟨x.left, x.right⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  map_lie' {x y} := by
    have hψ : (derivX K + derivD3 K).lineHom =
        (prodDeriv (idDeriv K K) (favreOuterNonCentralDeriv K)).lineHom := by
      rw [derivD3_eq_prodDeriv, derivX_add_prodDeriv_eq]
    simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, hψ]

private def snoblM2EquivExtProdM2 (K : Type*) [CommRing K] :
    snoblM2 K ≃ₗ⁅K⁆ ExtProdM2 K K (idDeriv K K) where
  toFun x := ⟨snoblR2EquivExtProd K x.left, x.right⟩
  invFun x := ⟨(snoblR2EquivExtProd K).symm x.left, x.right⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  map_lie' {x y} := by
    refine LieAlgebra.SemiDirectSum.ext ?_ ?_
    · have hbr := (snoblR2EquivExtProd K).map_lie (x := x.left) (y := y.left)
      simp only [LieAlgebra.SemiDirectSum.lie_eq_mk]
      change snoblR2EquivExtProd K (⁅x.left, y.left⁆ + (snoblM2Deriv K).lineHom x.right y.left -
        (snoblM2Deriv K).lineHom y.right x.left) =
        ⁅snoblR2EquivExtProd K x.left, snoblR2EquivExtProd K y.left⁆ +
          (extProdM2Deriv (idDeriv K K)).lineHom x.right (snoblR2EquivExtProd K y.left) -
          (extProdM2Deriv (idDeriv K K)).lineHom y.right (snoblR2EquivExtProd K x.left)
      rw [map_sub, map_add, hbr]
      refine congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl ?_) ?_
      · refine LieAlgebra.SemiDirectSum.ext ?_ ?_
        · dsimp only [snoblR2EquivExtProd, LieDerivation.lineHom_apply, LieDerivation.smul_apply,
            snoblM2Deriv]
          simp [extProdM2Deriv_apply, derivX_apply, idDeriv_apply]; rfl
        · dsimp only [snoblR2EquivExtProd, LieDerivation.lineHom_apply, LieDerivation.smul_apply,
            snoblM2Deriv]
          simp [extProdM2Deriv_apply]; rfl
      · refine LieAlgebra.SemiDirectSum.ext ?_ ?_
        · dsimp only [snoblR2EquivExtProd, LieDerivation.lineHom_apply, LieDerivation.smul_apply,
            snoblM2Deriv]
          simp [extProdM2Deriv_apply, derivX_apply, idDeriv_apply]; rfl
        · dsimp only [snoblR2EquivExtProd, LieDerivation.lineHom_apply, LieDerivation.smul_apply,
            snoblM2Deriv]
          simp [extProdM2Deriv_apply]; rfl
    · simp only [LieAlgebra.SemiDirectSum.lie_eq_mk]

/-- Over any field `K` of characteristic zero, `snoblR2ToSnoblM2 K` is a Malcev splitting of
`snoblR2 K`. -/
theorem isMalcevSplitting_snoblM2 (K : Type*) [Field K] [CharZero K] :
    IsMalcevSplitting K (snoblR2 K) (snoblM2 K) (snoblR2ToSnoblM2 K) := by
  have hcomp : snoblR2ToSnoblM2 K =
      (snoblM2EquivExtProdM2 K).symm.toLieHom.comp
        ((extProdToM2 (idDeriv K K)).comp (snoblR2EquivExtProd K).toLieHom) := by
    refine LieHom.ext fun x ↦ ?_
    change LieAlgebra.SemiDirectSum.inl (snoblM2Deriv K).lineHom x =
      (snoblM2EquivExtProdM2 K).symm (extProdToM2 (idDeriv K K) (snoblR2EquivExtProd K x))
    rw [extProdToM2_apply]
    rfl
  rw [hcomp]
  exact (isMalcevSplitting_congr (snoblR2EquivExtProd K)
    (snoblM2EquivExtProdM2 K).symm (extProdToM2 (idDeriv K K))).mpr
    (isMalcevSplitting_extProd_outer (idDeriv_baseField_isSemisimple K)
      (idDeriv_baseField_ne_zero K))

/-- Over any field `K` of characteristic zero, `snoblR2ToSnoblM2 K` is a Malcev-type splitting of
`snoblR2 K` of dimension `10`. -/
theorem isMalcevTypeSplitting_snoblM2 (K : Type*) [Field K] [CharZero K] :
    IsMalcevTypeSplitting K (snoblR2 K) (snoblM2 K) (snoblR2ToSnoblM2 K) :=
  isMalcevTypeSplitting_of_isMalcevSplitting_of_finrank_eq_succ
    (not_isSplitLieAlgebra_snoblR2 K) (isMalcevSplitting_snoblM2 K)
    (by rw [finrank_snoblM2, finrank_snoblR2])

/-- First proof that `snoblR1 K` and `snoblR2 K` are non-isomorphic over any field `K` of
characteristic zero: `snoblR1 K` is split (so its Malcev-type splitting has dimension `9`),
whereas `snoblR2 K` has Malcev-type splitting `snoblM2 K` of dimension `10`. -/
theorem isEmpty_lieEquiv_snoblR1_snoblR2_via_malcevSplitting (K : Type*) [Field K] [CharZero K] :
    IsEmpty (snoblR1 K ≃ₗ⁅K⁆ snoblR2 K) := by
  refine ⟨fun e ↦ ?_⟩
  have hsurj := surjective_of_isMalcevTypeSplitting_of_isSplit
    (isSplitLieAlgebra_of_equiv e (isSplitLieAlgebra_snoblR1 K)) (isMalcevTypeSplitting_snoblM2 K)
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [finrank_snoblM2 K, finrank_snoblR2 K] at hle; omega

/-! ### 4. Disproof of Šnobl's conjecture and generalization to `N₀ × FavreN7 K` -/

/-- Refutation of Šnobl's conjecture (`SnoblConjectureStatement`): over the algebraically closed
field `AlgebraicClosure ℚ` of characteristic zero, the 8-dimensional nilpotent Lie algebra `N8 K`
admits two non-isomorphic dimension-maximal solvable extensions `snoblR1 K` and `snoblR2 K` of
dimension `9`. -/
theorem not_snoblConjecture : ¬ SnoblConjectureStatement.{0} := by
  intro hConj
  rw [snoblConjectureStatement_def] at hConj
  have _ : LieRing.IsNilpotent (AlgebraicClosure ℚ × FavreN7 (AlgebraicClosure ℚ)) :=
    lieRing_isNilpotent_prod
  obtain ⟨e⟩ := hConj (AlgebraicClosure ℚ) (AlgebraicClosure ℚ × FavreN7 (AlgebraicClosure ℚ))
    (snoblR1 (AlgebraicClosure ℚ)) (snoblR2 (AlgebraicClosure ℚ))
    (isDimensionMaximalSolvableExtension_snoblR1 _)
    (isDimensionMaximalSolvableExtension_snoblR2 _)
  exact (isEmpty_lieEquiv_snoblR1_snoblR2_via_malcevSplitting _).false e

/-- One-step product extensions $N_0 \times \mathfrak{n}_7$ over any field `K` of characteristic
zero (Gorbatsevich, Section 3): for every finite-dimensional nilpotent Lie algebra `N₀` over `K`
that is not characteristically nilpotent, `N₀ × FavreN7 K` admits two non-isomorphic solvable
extensions `R₁` and `R₂` of dimension `Module.finrank K N₀ + 8`, where `R₁` is split and `R₂` is
non-split with a Malcev-type splitting of dimension `Module.finrank K N₀ + 9`. -/
theorem exists_nonisomorphic_oneStep_solvableExtensions_prod_favreN7
    {K : Type u} {N₀ : Type v} [Field K] [CharZero K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    (hNotCharNil : ¬ IsCharacteristicallyNilpotent K N₀) :
    ∃ (R₁ : Type max u v) (_ : LieRing R₁) (_ : LieAlgebra K R₁)
      (R₂ : Type max u v) (_ : LieRing R₂) (_ : LieAlgebra K R₂),
      IsSolvableExtension K (N₀ × FavreN7 K) R₁ ∧
      IsSolvableExtension K (N₀ × FavreN7 K) R₂ ∧
      Module.finrank K R₁ = Module.finrank K N₀ + 8 ∧
      Module.finrank K R₂ = Module.finrank K N₀ + 8 ∧
      IsSplitLieAlgebra K R₁ ∧
      ¬ IsSplitLieAlgebra K R₂ ∧
      (∃ (M₂ : Type max u v) (_ : LieRing M₂) (_ : LieAlgebra K M₂)
        (α₂ : R₂ →ₗ⁅K⁆ M₂),
        IsMalcevTypeSplitting K R₂ M₂ α₂ ∧
          Module.finrank K M₂ = Module.finrank K N₀ + 9) ∧
      IsEmpty (R₁ ≃ₗ⁅K⁆ R₂) := by
  obtain ⟨D₀, hD₀_ss, hD₀_ne⟩ := exists_nonzero_semisimple_derivation hNotCharNil
  let R₁ := ExtProd K N₀ D₀ 0
  let R₂ := ExtProd K N₀ D₀ (favreOuterNonCentralDeriv K)
  refine ⟨R₁, inferInstance, inferInstance, R₂, inferInstance, inferInstance,
    isSolvableExtension_extProd hD₀_ss hD₀_ne 0,
    isSolvableExtension_extProd hD₀_ss hD₀_ne (favreOuterNonCentralDeriv K),
    finrank_extProd D₀ 0,
    finrank_extProd D₀ (favreOuterNonCentralDeriv K),
    isSplitLieAlgebra_extProd_zero hD₀_ss hD₀_ne,
    not_isSplitLieAlgebra_extProd_outer hD₀_ss hD₀_ne,
    ⟨ExtProdM2 K N₀ D₀, inferInstance, inferInstance, extProdToM2 D₀,
      isMalcevTypeSplitting_extProd_outer hD₀_ss hD₀_ne, finrank_extProdM2 D₀⟩,
    ⟨fun e ↦ not_isSplitLieAlgebra_extProd_outer hD₀_ss hD₀_ne
      (isSplitLieAlgebra_of_equiv e (isSplitLieAlgebra_extProd_zero hD₀_ss hD₀_ne))⟩⟩

/-- Generalization to products $N_0 \times \mathfrak{n}_7$ (Gorbatsevich, Section 3): over any
algebraically closed field `K` of characteristic zero and for any finite-dimensional nilpotent Lie
algebra `N₀` over `K` that is not characteristically nilpotent, `N₀ × FavreN7 K` admits two
non-isomorphic dimension-maximal (and inclusion-maximal) solvable extensions `R₁` and `R₂` of
dimension `Module.finrank K N₀ + 7 + semisimpleDerivRank K N₀`, where `R₁` is split and `R₂` is
non-split with a Malcev-type splitting of dimension `Module.finrank K R₂ + 1`. -/
theorem exists_nonisomorphic_solvableExtensions_prod_favreN7
    {K : Type u} {N₀ : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    (hNotCharNil : ¬ IsCharacteristicallyNilpotent K N₀) :
    ∃ (R₁ : Type max u v) (_ : LieRing R₁) (_ : LieAlgebra K R₁)
      (R₂ : Type max u v) (_ : LieRing R₂) (_ : LieAlgebra K R₂),
      IsDimensionMaximalSolvableExtension K (N₀ × FavreN7 K) R₁ ∧
      IsDimensionMaximalSolvableExtension K (N₀ × FavreN7 K) R₂ ∧
      IsInclusionMaximalSolvableExtension K (N₀ × FavreN7 K) R₁ ∧
      IsInclusionMaximalSolvableExtension K (N₀ × FavreN7 K) R₂ ∧
      Module.finrank K R₁ = Module.finrank K N₀ + 7 + semisimpleDerivRank K N₀ ∧
      Module.finrank K R₂ = Module.finrank K N₀ + 7 + semisimpleDerivRank K N₀ ∧
      IsSplitLieAlgebra K R₁ ∧
      ¬ IsSplitLieAlgebra K R₂ ∧
      (∃ (M₂ : Type max u v) (_ : LieRing M₂) (_ : LieAlgebra K M₂)
        (α₂ : R₂ →ₗ⁅K⁆ M₂),
        IsMalcevTypeSplitting K R₂ M₂ α₂ ∧
          Module.finrank K M₂ = Module.finrank K R₂ + 1) ∧
      IsEmpty (R₁ ≃ₗ⁅K⁆ R₂) := by
  obtain ⟨T₀, hT₀, hT₀_dim⟩ := exists_isSemisimpleDerivSubalgebra_finrank_eq K N₀
  obtain ⟨hT₀_ab, hT₀_ss⟩ := isSemisimpleDerivSubalgebra_iff.mp hT₀
  have h1 : 1 ≤ Module.finrank K T₀ :=
    hT₀_dim.symm ▸ one_le_semisimpleDerivRank_of_not_isCharacteristicallyNilpotent hNotCharNil
  have _ : FiniteDimensional K T₀ := by
    let _ : FiniteDimensional K (LieDerivation K N₀ N₀) := FiniteDimensional.of_injective
      { toFun := fun D : LieDerivation K N₀ N₀ ↦ (D : Module.End K N₀)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (fun _ _ h ↦ LieDerivation.ext fun x ↦ LinearMap.congr_fun h x)
    exact inferInstance
  let b := Module.finBasis K T₀
  let i₀ : Fin (Module.finrank K T₀) := ⟨0, by omega⟩
  let b₀ : T₀ := b i₀
  let lam : T₀ →ₗ[K] K := b.coord i₀
  have hb₀ : lam b₀ = 1 := by simp [lam, b₀]
  let R₁ := ExtProdToric hT₀_ab lam 0
  let R₂ := ExtProdToric hT₀_ab lam (favreOuterNonCentralDeriv K)
  have hdim₁ : Module.finrank K R₁ = Module.finrank K N₀ + 7 + semisimpleDerivRank K N₀ := by
    rw [finrank_extProdToric, hT₀_dim]
  have hdim₂ : Module.finrank K R₂ = Module.finrank K N₀ + 7 + semisimpleDerivRank K N₀ := by
    rw [finrank_extProdToric, hT₀_dim]
  have hMax₁ : IsDimensionMaximalSolvableExtension K (N₀ × FavreN7 K) R₁ :=
    ⟨isSolvableExtension_extProdToric hT₀_ab hT₀_ss lam 0, fun _ _ _ hL' ↦
      (finrank_le_add_semisimpleDerivRank_of_isSolvableExtension_prod_favreN7 hL').trans_eq
        hdim₁.symm⟩
  have hMax₂ : IsDimensionMaximalSolvableExtension K (N₀ × FavreN7 K) R₂ :=
    ⟨isSolvableExtension_extProdToric hT₀_ab hT₀_ss lam (favreOuterNonCentralDeriv K),
      fun _ _ _ hL' ↦
        (finrank_le_add_semisimpleDerivRank_of_isSolvableExtension_prod_favreN7 hL').trans_eq
          hdim₂.symm⟩
  exact ⟨R₁, inferInstance, inferInstance, R₂, inferInstance, inferInstance,
    hMax₁, hMax₂, hMax₁.isInclusionMaximalSolvableExtension,
    hMax₂.isInclusionMaximalSolvableExtension, hdim₁, hdim₂,
    isSplitLieAlgebra_extProdToric_zero hT₀_ab hT₀_ss lam,
    not_isSplitLieAlgebra_extProdToric_outer hT₀_ab hT₀_ss hb₀,
    ⟨ExtProdToricM2 hT₀_ab lam b₀, inferInstance, inferInstance,
      extProdToricToM2 hT₀_ab lam b₀,
      isMalcevTypeSplitting_extProdToric_outer hT₀_ab hT₀_ss hb₀,
      finrank_extProdToricM2 hT₀_ab lam b₀⟩,
    ⟨fun e ↦ not_isSplitLieAlgebra_extProdToric_outer hT₀_ab hT₀_ss hb₀
      (isSplitLieAlgebra_of_equiv e (isSplitLieAlgebra_extProdToric_zero hT₀_ab hT₀_ss lam))⟩⟩

end Papers.arxiv_2203_10271

end
