module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Cohomology of
   modified Rota-Baxter Leibniz algebra of weight $\lambda$", arXiv:2211.07944,
   https://arxiv.org/abs/2211.07944. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07944.Cohomology
public import PaperLib.Algebra.Lie.Frobenius.Deformation

import TauCeti.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Module

/-!
# One-Parameter Formal Deformations of Modified Rota–Baxter Leibniz Algebras

This module formalizes Section 5 (`\label{sec5}`) of Bibhash Mondal and Ripan Saha, *"Cohomology
of modified Rota-Baxter Leibniz algebra of weight $\lambda$"* (`arXiv:2211.07944`): one-parameter
formal deformations `(μ_t, T_t)` of a modified Rota–Baxter Leibniz algebra `(𝔤, [·, ·], T)` of
weight `λ` on `FormalSeriesModule K 𝔤` over `K⟦X⟧`, the coefficient equations (5.1)–(5.2),
infinitesimal `2`-cocycles `(μ₁, T₁) ∈ Z^2_{mRBLA}(𝔤, 𝔤)` (Theorem 5.2, Definition 5.3), formal
isomorphisms `ψ_t` and Equations (5.3)–(5.6) (Definition 5.4), cohomology-class invariance of
infinitesimals under formal isomorphism (Theorem 5.5), and cohomological rigidity when
`H^2_{mRBLA}(𝔤, 𝔤) = 0` (Definition 5.6, Theorem 5.7).

## Main declarations

- `Papers.arxiv_2211_07944.MRBFormalDeformation`: one-parameter formal deformation `(μ_t, T_t)`
  of `(𝔤, [·, ·], T)` of weight `lam` on `FormalSeriesModule K 𝔤` (Definition 5.1).
- `Papers.arxiv_2211_07944.mrBFormalDeformation_iff_coeff`: equivalence between
  `MRBFormalDeformation` and the degree-by-degree antidiagonal Equations (5.1)–(5.2).
- `Papers.arxiv_2211_07944.MRBFormalDeformation.isModifiedRotaBaxterOp`: degree-`0` specialization
  showing any formal deformation implies `IsModifiedRotaBaxterOp lam T`.
- `Papers.arxiv_2211_07944.MRBFormalDeformation.infinitesimalCoeffs`,
  `Papers.arxiv_2211_07944.infinitesimal_mem_mrbCocycle`,
  `Papers.arxiv_2211_07944.MRBFormalDeformation.infinitesimal`: Theorem 5.2 and Definition 5.3,
  showing `(μ₁, T₁)` is a `2`-cocycle in `Z^2_{mRBLA}(𝔤, 𝔤)`.
- `Papers.arxiv_2211_07944.MRBFormalIso`,
  `Papers.arxiv_2211_07944.mrBFormalIso_iff_coeff`,
  `Papers.arxiv_2211_07944.infinitesimal_cohomology_eq_of_formalIso`: Definition 5.4,
  Equations (5.3)–(5.6), and Theorem 5.5.
- `Papers.arxiv_2211_07944.trivialBracketSeries`, `Papers.arxiv_2211_07944.trivialOpSeries`,
  `Papers.arxiv_2211_07944.mrBFormalDeformation_trivial`, `Papers.arxiv_2211_07944.IsMRBRigid`,
  `Papers.arxiv_2211_07944.isMRBRigid_of_subsingleton_mrbCohomology`: Definition 5.6 and
  Theorem 5.7 (cohomological rigidity).

## Source correspondence

- `main.tex`, Section 5 (`\label{sec5}`, lines 389–474):
  - Definition 5.1 & Equations (5.1)–(5.2) (lines 391–408): `MRBFormalDeformation`,
    `mrBFormalDeformation_iff_coeff`, `MRBFormalDeformation.isModifiedRotaBaxterOp`.
  - Theorem 5.2 (`\label{infy-co}`) & Definition 5.3 (lines 410–431):
    `MRBFormalDeformation.infinitesimalCoeffs`, `infinitesimal_mem_mrbCocycle`,
    `MRBFormalDeformation.infinitesimal`.
  - Definition 5.4, Equations (5.3)–(5.6), & Theorem 5.5 (lines 432–455): `MRBFormalIso`,
    `mrBFormalIso_iff_coeff`, `infinitesimalCoeffs_sub_eq_mrbDifferential`,
    `infinitesimal_cohomology_eq_of_formalIso`.
  - Definition 5.6 & Theorem 5.7 (lines 456–474) are formalized in
    `Papers/arxiv-2211.07944/Rigidity.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07944

open scoped PowerSeries

universe u v

noncomputable section

/-! ### Formal power-series coefficient helpers on `FormalSeriesModule` -/

section SeriesHelpers

variable {K : Type u} {𝔤 : Type v} [CommRing K] [AddCommGroup 𝔤] [Module K 𝔤]

private lemma coeff_C_smul (c : K) (x : FormalSeriesModule K 𝔤) (n : ℕ) :
    ((PowerSeries.C c : K⟦X⟧) • x).coeff n = c • x.coeff n := by
  rw [FormalSeriesModule.coeff_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [PowerSeries.coeff_C, hk]
  · simp

/-- Coefficient `n` of `seriesLinearMap φ x` depends only on `x.coeff k` for `k ≤ n`. -/
theorem coeff_seriesLinearMap_congr_of_le (φ : ℕ → (𝔤 →ₗ[K] 𝔤))
    {x x' : FormalSeriesModule K 𝔤} {N n : ℕ} (hn : n ≤ N)
    (hx : ∀ k ≤ N, x.coeff k = x'.coeff k) :
    (FormalSeriesModule.seriesLinearMap φ x).coeff n =
      (FormalSeriesModule.seriesLinearMap φ x').coeff n := by
  simp only [FormalSeriesModule.coeff_seriesLinearMap]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hx ij.2 (by omega)]

private lemma coeff_formalBracket_inl_left (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤))
    (a : 𝔤) (y : FormalSeriesModule K 𝔤) (n : ℕ) :
    (FormalSeriesModule.formalBracket μ (FormalSeriesModule.inl a) y).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 a (y.coeff ij.2) := by
  rw [FormalSeriesModule.coeff_formalBracket]
  refine Finset.sum_congr rfl fun pb _ ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single pb.1]
  · simp
  · intro k hk hkp
    have hsub : pb.1 - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
    simp [hsub]
  · simp

private lemma coeff_formalBracket_inl_right (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤))
    (x : FormalSeriesModule K 𝔤) (b : 𝔤) (n : ℕ) :
    (FormalSeriesModule.formalBracket μ x (FormalSeriesModule.inl b)).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 (x.coeff ij.2) b := by
  rw [FormalSeriesModule.coeff_formalBracket,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hsub : n - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
    simp [hsub]
  · simp

private lemma coeff_leibniz_lhs_inl (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (a b c : 𝔤) (n : ℕ) :
    (FormalSeriesModule.formalBracket μ (FormalSeriesModule.inl a)
      (FormalSeriesModule.formalBracket μ (FormalSeriesModule.inl b)
        (FormalSeriesModule.inl c))).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 a (μ ij.2 b c) := by
  rw [coeff_formalBracket_inl_left]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [FormalSeriesModule.coeff_formalBracket_inl]

private lemma coeff_leibniz_rhs₁_inl (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (a b c : 𝔤) (n : ℕ) :
    (FormalSeriesModule.formalBracket μ
      (FormalSeriesModule.formalBracket μ (FormalSeriesModule.inl a) (FormalSeriesModule.inl b))
      (FormalSeriesModule.inl c)).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 (μ ij.2 a b) c := by
  rw [coeff_formalBracket_inl_right]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [FormalSeriesModule.coeff_formalBracket_inl]

private lemma coeff_mrb_lhs_inl (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤))
    (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)) (a b : 𝔤) (n : ℕ) :
    (FormalSeriesModule.formalBracket μ
      (FormalSeriesModule.seriesLinearMap T_ser (FormalSeriesModule.inl a))
      (FormalSeriesModule.seriesLinearMap T_ser (FormalSeriesModule.inl b))).coeff n =
      ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2,
          μ ijk.1 (T_ser jk.1 a) (T_ser jk.2 b) := by
  rw [FormalSeriesModule.coeff_formalBracket]
  simp_rw [FormalSeriesModule.coeff_seriesLinearMap_inl]
  exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n
    (fun i j k ↦ μ i (T_ser j a) (T_ser k b))

private lemma coeff_mrb_rhs₁_inl (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤))
    (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)) (a b : 𝔤) (n : ℕ) :
    (FormalSeriesModule.seriesLinearMap T_ser
      (FormalSeriesModule.formalBracket μ (FormalSeriesModule.inl a)
        (FormalSeriesModule.seriesLinearMap T_ser (FormalSeriesModule.inl b)))).coeff n =
      ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2,
          T_ser ijk.1 (μ jk.1 a (T_ser jk.2 b)) := by
  rw [FormalSeriesModule.coeff_seriesLinearMap]
  refine Finset.sum_congr rfl fun ijk _ ↦ ?_
  rw [coeff_formalBracket_inl_left, map_sum]
  refine Finset.sum_congr rfl fun jk _ ↦ ?_
  rw [FormalSeriesModule.coeff_seriesLinearMap_inl]

private lemma coeff_mrb_rhs₂_inl (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤))
    (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)) (a b : 𝔤) (n : ℕ) :
    (FormalSeriesModule.seriesLinearMap T_ser
      (FormalSeriesModule.formalBracket μ
        (FormalSeriesModule.seriesLinearMap T_ser (FormalSeriesModule.inl a))
        (FormalSeriesModule.inl b))).coeff n =
      ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2,
          T_ser ijk.1 (μ jk.1 (T_ser jk.2 a) b) := by
  rw [FormalSeriesModule.coeff_seriesLinearMap]
  refine Finset.sum_congr rfl fun ijk _ ↦ ?_
  rw [coeff_formalBracket_inl_right, map_sum]
  refine Finset.sum_congr rfl fun jk _ ↦ ?_
  rw [FormalSeriesModule.coeff_seriesLinearMap_inl]

private lemma series_linear_eq_of_inl {F G : FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤}
    (hinl : ∀ a : 𝔤, F (FormalSeriesModule.inl a) = G (FormalSeriesModule.inl a))
    (hcongr : ∀ (n : ℕ) (x : FormalSeriesModule K 𝔤),
      (F x).coeff n = (F (FormalSeriesModule.trunc n x)).coeff n ∧
        (G x).coeff n = (G (FormalSeriesModule.trunc n x)).coeff n)
    (x : FormalSeriesModule K 𝔤) :
    F x = G x := by
  refine FormalSeriesModule.ext fun n ↦ ?_
  obtain ⟨hFx, hGx⟩ := hcongr n x
  rw [hFx, hGx]
  congr 1
  simp only [FormalSeriesModule.trunc_def, map_sum, map_smul, hinl]

/-- Two `K⟦X⟧`-bilinear maps on `FormalSeriesModule K 𝔤` whose `n`-th coefficient depends only
on degree-`≤ n` truncations agree everywhere whenever they agree on constant series `inl a`,
`inl b`. -/
theorem series_bilinear_eq_of_inl
    {F G : FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤}
    (hinl : ∀ a b : 𝔤,
      F (FormalSeriesModule.inl a) (FormalSeriesModule.inl b) =
        G (FormalSeriesModule.inl a) (FormalSeriesModule.inl b))
    (hcongr : ∀ (n : ℕ) (x y : FormalSeriesModule K 𝔤),
      (F x y).coeff n = (F (FormalSeriesModule.trunc n x) (FormalSeriesModule.trunc n y)).coeff n ∧
        (G x y).coeff n = (G (FormalSeriesModule.trunc n x) (FormalSeriesModule.trunc n y)).coeff n)
    (x y : FormalSeriesModule K 𝔤) :
    F x y = G x y := by
  refine FormalSeriesModule.ext fun n ↦ ?_
  obtain ⟨hFxy, hGxy⟩ := hcongr n x y
  rw [hFxy, hGxy]
  congr 1
  simp only [FormalSeriesModule.trunc_def, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, hinl]

private lemma series_trilinear_eq_of_inl
    {F G : FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧]
      FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤}
    (hinl : ∀ a b c : 𝔤,
      F (FormalSeriesModule.inl a) (FormalSeriesModule.inl b) (FormalSeriesModule.inl c) =
        G (FormalSeriesModule.inl a) (FormalSeriesModule.inl b) (FormalSeriesModule.inl c))
    (hcongr : ∀ (n : ℕ) (x y z : FormalSeriesModule K 𝔤),
      (F x y z).coeff n =
        (F (FormalSeriesModule.trunc n x) (FormalSeriesModule.trunc n y)
          (FormalSeriesModule.trunc n z)).coeff n ∧
      (G x y z).coeff n =
        (G (FormalSeriesModule.trunc n x) (FormalSeriesModule.trunc n y)
          (FormalSeriesModule.trunc n z)).coeff n)
    (x y z : FormalSeriesModule K 𝔤) :
    F x y z = G x y z := by
  refine FormalSeriesModule.ext fun n ↦ ?_
  obtain ⟨hFxyz, hGxyz⟩ := hcongr n x y z
  rw [hFxyz, hGxyz]
  congr 1
  simp only [FormalSeriesModule.trunc_def, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, hinl]

end SeriesHelpers

/-! ### Definition 5.1 and Equations (5.1)–(5.2) -/

section FormalDeformation

variable {K : Type u} {𝔤 : Type v} [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]

/-- Definition 5.1: a one-parameter formal deformation `(μ_t, T_t)` of a modified Rota–Baxter
Leibniz algebra `(𝔤, [·, ·], T)` of weight `lam` consists of power series
`μ_t = ∑_{i ≥ 0} μ_i t^i` and `T_t = ∑_{i ≥ 0} T_i t^i` with `(μ_0, T_0) = ([·, ·], T)` making
`(𝔤⟦t⟧, μ_t, T_t)` a modified Rota–Baxter Leibniz algebra of weight `lam`. -/
structure MRBFormalDeformation (lam : K) (T : 𝔤 →ₗ[K] 𝔤)
    (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)) : Prop where
  /-- Degree-`0` bracket equals the undeformed Leibniz bracket. -/
  zero_bracket : ∀ a b : 𝔤, μ 0 a b = ⁅a, b⁆
  /-- Degree-`0` operator equals the undeformed modified Rota–Baxter operator `T`. -/
  zero_op : T_ser 0 = T
  /-- Left Leibniz identity for the formal bracket `μ_t` on `FormalSeriesModule K 𝔤`. -/
  leibniz_series : ∀ x y z : FormalSeriesModule K 𝔤,
    FormalSeriesModule.formalBracket μ x (FormalSeriesModule.formalBracket μ y z) =
      FormalSeriesModule.formalBracket μ (FormalSeriesModule.formalBracket μ x y) z +
        FormalSeriesModule.formalBracket μ y (FormalSeriesModule.formalBracket μ x z)
  /-- Modified Rota–Baxter identity of weight `lam` for `(μ_t, T_t)` on `FormalSeriesModule K 𝔤`. -/
  mrb_series : ∀ x y : FormalSeriesModule K 𝔤,
    FormalSeriesModule.formalBracket μ (FormalSeriesModule.seriesLinearMap T_ser x)
        (FormalSeriesModule.seriesLinearMap T_ser y) =
      FormalSeriesModule.seriesLinearMap T_ser
        (FormalSeriesModule.formalBracket μ x (FormalSeriesModule.seriesLinearMap T_ser y) +
          FormalSeriesModule.formalBracket μ (FormalSeriesModule.seriesLinearMap T_ser x) y) +
        PowerSeries.C lam • FormalSeriesModule.formalBracket μ x y

/-- Characterization of `MRBFormalDeformation` in terms of degree-by-degree antidiagonal
Equations (5.1) and (5.2). -/
theorem mrBFormalDeformation_iff_coeff (lam : K) (T : 𝔤 →ₗ[K] 𝔤)
    (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)) :
    MRBFormalDeformation lam T μ T_ser ↔
      (∀ a b : 𝔤, μ 0 a b = ⁅a, b⁆) ∧
      T_ser 0 = T ∧
      (∀ (n : ℕ) (a b c : 𝔤),
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 a (μ ij.2 b c) =
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 (μ ij.2 a b) c +
            ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 b (μ ij.2 a c)) ∧
      (∀ (n : ℕ) (a b : 𝔤),
        ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2,
            μ ijk.1 (T_ser jk.1 a) (T_ser jk.2 b) =
          ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal n,
            ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2,
              T_ser ijk.1 (μ jk.1 (T_ser jk.2 a) b) +
            ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal n,
              ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2,
                T_ser ijk.1 (μ jk.1 a (T_ser jk.2 b)) +
            lam • μ n a b) := by
  constructor
  · intro hdef
    refine ⟨hdef.zero_bracket, hdef.zero_op, fun n a b c ↦ ?_, fun n a b ↦ ?_⟩
    · have h := congrArg (fun s : FormalSeriesModule K 𝔤 ↦ s.coeff n)
        (hdef.leibniz_series (FormalSeriesModule.inl a) (FormalSeriesModule.inl b)
          (FormalSeriesModule.inl c))
      simp only [FormalSeriesModule.coeff_add, coeff_leibniz_lhs_inl,
        coeff_leibniz_rhs₁_inl] at h
      exact h
    · have h := congrArg (fun s : FormalSeriesModule K 𝔤 ↦ s.coeff n)
        (hdef.mrb_series (FormalSeriesModule.inl a) (FormalSeriesModule.inl b))
      simp only [FormalSeriesModule.coeff_add, map_add, coeff_C_smul,
        FormalSeriesModule.coeff_formalBracket_inl, coeff_mrb_lhs_inl,
        coeff_mrb_rhs₁_inl, coeff_mrb_rhs₂_inl] at h
      rw [add_comm (∑ ijk ∈ _, _)] at h
      exact h
  · rintro ⟨h0μ, h0T, h51, h52⟩
    refine ⟨h0μ, h0T, ?_, ?_⟩
    · let L₃ : FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧]
          FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 :=
        { toFun x :=
            { toFun y :=
                (FormalSeriesModule.formalBracket μ x).comp
                  (FormalSeriesModule.formalBracket μ y)
              map_add' y₁ y₂ := by ext z; simp only [map_add, LinearMap.add_apply,
                LinearMap.comp_apply]
              map_smul' r y := by ext z; simp only [map_smul, LinearMap.smul_apply,
                LinearMap.comp_apply, RingHom.id_apply] }
          map_add' x₁ x₂ := by ext y z; simp only [map_add, LinearMap.add_apply,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
          map_smul' r x := by ext y z; simp only [map_smul, LinearMap.smul_apply,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, RingHom.id_apply] }
      let R₃ : FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧]
          FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 :=
        { toFun x :=
            { toFun y :=
                { toFun z :=
                    FormalSeriesModule.formalBracket μ
                      (FormalSeriesModule.formalBracket μ x y) z +
                    FormalSeriesModule.formalBracket μ y
                      (FormalSeriesModule.formalBracket μ x z)
                  map_add' z₁ z₂ := by simp only [map_add]; abel
                  map_smul' r z := by simp only [map_smul, smul_add, RingHom.id_apply] }
              map_add' y₁ y₂ := by
                ext z; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
                abel_nf
              map_smul' r y := by
                ext z; simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
                  RingHom.id_apply, smul_add] }
          map_add' x₁ x₂ := by
            ext y z; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
            abel_nf
          map_smul' r x := by
            ext y z; simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
              RingHom.id_apply, smul_add] }
      have hcongrB : ∀ (n : ℕ) (x y z : FormalSeriesModule K 𝔤),
          (FormalSeriesModule.formalBracket μ x
            (FormalSeriesModule.formalBracket μ y z)).coeff n =
            (FormalSeriesModule.formalBracket μ (FormalSeriesModule.trunc n x)
              (FormalSeriesModule.formalBracket μ (FormalSeriesModule.trunc n y)
                (FormalSeriesModule.trunc n z))).coeff n :=
        fun n x y z ↦ FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
          (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk x).symm)
          (fun k hk ↦ FormalSeriesModule.coeff_formalBracket_congr_of_le (N := n) hk
            (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj y).symm)
            (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj z).symm))
      have hcongrB₂ : ∀ (n : ℕ) (x y z : FormalSeriesModule K 𝔤),
          (FormalSeriesModule.formalBracket μ
            (FormalSeriesModule.formalBracket μ x y) z).coeff n =
            (FormalSeriesModule.formalBracket μ
              (FormalSeriesModule.formalBracket μ (FormalSeriesModule.trunc n x)
                (FormalSeriesModule.trunc n y))
              (FormalSeriesModule.trunc n z)).coeff n :=
        fun n x y z ↦ FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
          (fun k hk ↦ FormalSeriesModule.coeff_formalBracket_congr_of_le (N := n) hk
            (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj x).symm)
            (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj y).symm))
          (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk z).symm)
      exact series_trilinear_eq_of_inl (F := L₃) (G := R₃)
        (fun a b c ↦ FormalSeriesModule.ext fun n ↦ by
          dsimp only [L₃, R₃, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
          simp only [FormalSeriesModule.coeff_add, coeff_leibniz_lhs_inl, coeff_leibniz_rhs₁_inl]
          exact h51 n a b c)
        (fun n x y z ↦ ⟨by
          dsimp only [L₃, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
          exact hcongrB n x y z, by
          dsimp only [R₃, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [FormalSeriesModule.coeff_add]
          rw [hcongrB₂ n x y z, hcongrB n y x z]⟩)
    · let L₂ : FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧]
          FormalSeriesModule K 𝔤 :=
        { toFun x :=
            (FormalSeriesModule.formalBracket μ (FormalSeriesModule.seriesLinearMap T_ser x)).comp
              (FormalSeriesModule.seriesLinearMap T_ser)
          map_add' x₁ x₂ := by ext y; simp only [map_add, LinearMap.add_apply,
            LinearMap.comp_apply]
          map_smul' r x := by ext y; simp only [map_smul, LinearMap.smul_apply,
            LinearMap.comp_apply, RingHom.id_apply] }
      let R₂ : FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧]
          FormalSeriesModule K 𝔤 :=
        { toFun x :=
            { toFun y :=
                FormalSeriesModule.seriesLinearMap T_ser
                  (FormalSeriesModule.formalBracket μ x
                    (FormalSeriesModule.seriesLinearMap T_ser y) +
                  FormalSeriesModule.formalBracket μ
                    (FormalSeriesModule.seriesLinearMap T_ser x) y) +
                  PowerSeries.C lam • FormalSeriesModule.formalBracket μ x y
              map_add' y₁ y₂ := by
                simp only [map_add, smul_add]; abel
              map_smul' r y := by
                simp only [map_add, map_smul, smul_add, RingHom.id_apply,
                  smul_comm (PowerSeries.C lam) r] }
          map_add' x₁ x₂ := by
            ext y; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
              smul_add]
            abel_nf
          map_smul' r x := by
            ext y; simp only [map_add, map_smul, LinearMap.smul_apply, LinearMap.coe_mk,
              AddHom.coe_mk, RingHom.id_apply, smul_add, smul_comm (PowerSeries.C lam) r] }
      have hcongrT : ∀ {N n : ℕ} (hn : n ≤ N) (x : FormalSeriesModule K 𝔤),
          (FormalSeriesModule.seriesLinearMap T_ser x).coeff n =
            (FormalSeriesModule.seriesLinearMap T_ser (FormalSeriesModule.trunc N x)).coeff n :=
        fun hn x ↦ coeff_seriesLinearMap_congr_of_le T_ser hn
          (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk x).symm)
      exact series_bilinear_eq_of_inl (F := L₂) (G := R₂)
        (fun a b ↦ FormalSeriesModule.ext fun n ↦ by
          dsimp only [L₂, R₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
          simp only [FormalSeriesModule.coeff_add, map_add, coeff_C_smul,
            FormalSeriesModule.coeff_formalBracket_inl, coeff_mrb_lhs_inl,
            coeff_mrb_rhs₁_inl, coeff_mrb_rhs₂_inl]
          rw [add_comm (∑ ijk ∈ _, _)]
          exact h52 n a b)
        (fun n x y ↦ ⟨by
          dsimp only [L₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
          exact FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
            (fun k hk ↦ hcongrT hk x) (fun k hk ↦ hcongrT hk y), by
          dsimp only [R₂, LinearMap.coe_mk, AddHom.coe_mk]
          simp only [FormalSeriesModule.coeff_add, map_add, coeff_C_smul]
          congr 1
          · congr 1
            · refine coeff_seriesLinearMap_congr_of_le T_ser le_rfl fun k hk ↦ ?_
              exact FormalSeriesModule.coeff_formalBracket_congr_of_le (N := n) hk
                (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj x).symm)
                (fun j hj ↦ hcongrT hj y)
            · refine coeff_seriesLinearMap_congr_of_le T_ser le_rfl fun k hk ↦ ?_
              exact FormalSeriesModule.coeff_formalBracket_congr_of_le (N := n) hk
                (fun j hj ↦ hcongrT hj x)
                (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj y).symm)
          · congr 1
            exact FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
              (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk x).symm)
              (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk y).symm)⟩)

/-- Degree `n = 0` of Equation (5.2) implies that `T` is a modified Rota–Baxter operator of
weight `lam` on `(𝔤, [·, ·])`. -/
theorem MRBFormalDeformation.isModifiedRotaBaxterOp {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    {μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)}
    (hdef : MRBFormalDeformation lam T μ T_ser) :
    IsModifiedRotaBaxterOp lam T := by
  obtain ⟨h0μ, h0T, _, h52⟩ := (mrBFormalDeformation_iff_coeff lam T μ T_ser).mp hdef
  refine (isModifiedRotaBaxterOp_iff).mpr fun a b ↦ ?_
  have h0 := h52 0 a b
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0μ, h0T] at h0
  rwa [map_add, add_comm (T ⁅a, T b⁆) (T ⁅T a, b⁆)]

/-! ### Theorem 5.2 (`\label{infy-co}`) and Definition 5.3: Infinitesimal `2`-Cocycle -/

/-- Transport a `K`-linear endomorphism `f : 𝔤 →ₗ[K] 𝔤` along `InducedMRBLeibniz.ofInduced lam T`
to a `K`-linear map `InducedMRBLeibniz lam T →ₗ[K] 𝔤`. -/
def toInducedLinearMap (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (f : 𝔤 →ₗ[K] 𝔤) :
    InducedMRBLeibniz lam T →ₗ[K] 𝔤 where
  toFun x := f ((InducedMRBLeibniz.ofInduced lam T).symm x)
  map_add' x y := by simp only [InducedMRBLeibniz.symm_add, map_add]
  map_smul' r x := by simp only [InducedMRBLeibniz.symm_smul, map_smul, RingHom.id_apply]

@[simp] theorem toInducedLinearMap_apply (lam : K) (T : 𝔤 →ₗ[K] 𝔤) (f : 𝔤 →ₗ[K] 𝔤)
    (x : InducedMRBLeibniz lam T) :
    toInducedLinearMap lam T f x = f ((InducedMRBLeibniz.ofInduced lam T).symm x) := rfl

/-- Definition 5.3: the infinitesimal `2`-cochain `(μ₁, T₁) ∈ C^2_{mRBLA}(𝔤, 𝔤)` of a
one-parameter formal deformation `(μ_t, T_t)`. -/
def MRBFormalDeformation.infinitesimalCoeffs {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    [IsModifiedRotaBaxterOp lam T]
    (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)) :
    MRBCochain K lam T 𝔤 2 :=
  ((LeibnizBimodule.cochainTwoEquiv K 𝔤 𝔤).symm (μ 1),
    (LeibnizBimodule.cochainOneEquiv K (InducedMRBLeibniz lam T) 𝔤).symm
      (toInducedLinearMap lam T (T_ser 1)))

/-- Antidiagonal sum over `i + j = m` (`m ≥ 1`) reduces to `(0, m)` and `(m, 0)` when interior terms
vanish. -/
theorem sum_antidiagonal_eq_endpoints {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) {m : ℕ} (hm : 1 ≤ m)
    (hvan : ∀ i j, i + j = m → i ≠ 0 → j ≠ 0 → f i j = 0) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, f ij.1 ij.2 = f 0 m + f m 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f m,
    Finset.sum_eq_add 0 m (by omega)
      (fun k hk hkne ↦ hvan k (m - k) (by rw [Finset.mem_range_succ_iff] at hk; omega)
        hkne.1 (by rw [Finset.mem_range_succ_iff] at hk; omega))
      (fun h0 ↦ (h0 (Finset.mem_range.mpr (by omega))).elim)
      (fun hm' ↦ (hm' (Finset.mem_range.mpr (by omega))).elim),
    Nat.sub_zero, Nat.sub_self]

/-- Triple antidiagonal sum over `i + j + k = m` (`m ≥ 1`) reduces to the three corner terms
`(m, 0, 0)`, `(0, m, 0)`, `(0, 0, m)` when all other terms vanish. -/
theorem sum_triple_antidiagonal_eq_corners {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → ℕ → M) {m : ℕ} (hm : 1 ≤ m)
    (hvan : ∀ i j k, i + j + k = m →
      ¬ (i = m ∧ j = 0 ∧ k = 0) →
      ¬ (i = 0 ∧ j = m ∧ k = 0) →
      ¬ (i = 0 ∧ j = 0 ∧ k = m) → f i j k = 0) :
    ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal m,
      ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2, f ijk.1 jk.1 jk.2 =
        f m 0 0 + f 0 m 0 + f 0 0 m := by
  rw [sum_antidiagonal_eq_endpoints
      (fun i s ↦ ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal s, f i jk.1 jk.2) hm
      (fun i s his hi0 hs0 ↦ Finset.sum_eq_zero fun jk hjk ↦ by
        have hjk_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
        exact hvan i jk.1 jk.2 (by omega) (by omega) (by omega) (by omega)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ f m j k) 0,
    Finset.sum_range_one, Nat.sub_zero,
    sum_antidiagonal_eq_endpoints (fun j k ↦ f 0 j k) hm
      (fun j k hjk hj0 hk0 ↦ hvan 0 j k (by omega) (by omega) (by omega) (by omega))]
  abel

/-- If all deformation coefficients in degrees `1 ≤ i < m` vanish, then the leading degree-`m`
coefficient pair `(μ_m, T_m)` is a `2`-cocycle in `Z^2_{mRBLA}(𝔤, 𝔤)`. -/
theorem mem_mrbCocycle_two_of_vanish_lt {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    [IsModifiedRotaBaxterOp lam T]
    {μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)}
    (hdef : MRBFormalDeformation lam T μ T_ser)
    {m : ℕ} (hm : 1 ≤ m)
    (hvan : ∀ i, 1 ≤ i → i < m → μ i = 0 ∧ T_ser i = 0) :
    (((LeibnizBimodule.cochainTwoEquiv K 𝔤 𝔤).symm (μ m),
      (LeibnizBimodule.cochainOneEquiv K (InducedMRBLeibniz lam T) 𝔤).symm
        (toInducedLinearMap lam T (T_ser m))) :
        MRBCochain K lam T 𝔤 2) ∈
      MRBCocycle lam T (LeibnizBimodule.adjoint K 𝔤) T 2 := by
  obtain ⟨h0μ, h0T, h51, h52⟩ := (mrBFormalDeformation_iff_coeff lam T μ T_ser).mp hdef
  rw [mem_mrbCocycle_two_iff]
  refine ⟨?_, ?_⟩
  · refine MultilinearMap.ext fun x ↦ ?_
    have hx : ![x 0, x 1, x 2] = x := funext fun i ↦ by fin_cases i <;> rfl
    rw [← hx, LeibnizBimodule.coboundary_two_apply, zero_apply]
    simp only [LeibnizBimodule.adjoint_lact_apply, LeibnizBimodule.adjoint_ract_apply,
      LeibnizBimodule.cochainTwoEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hvan1 : ∀ i j, i + j = m → i ≠ 0 → j ≠ 0 →
        ∀ u v w : 𝔤, μ i u (μ j v w) = 0 := by
      intro i j hij hi0 hj0 u v w
      have hi : 1 ≤ i ∧ i < m := ⟨Nat.one_le_iff_ne_zero.mpr hi0, by omega⟩
      rw [(hvan i hi.1 hi.2).1]
      simp only [LinearMap.zero_apply]
    have hvan2 : ∀ i j, i + j = m → i ≠ 0 → j ≠ 0 →
        ∀ u v w : 𝔤, μ i (μ j u v) w = 0 := by
      intro i j hij hi0 hj0 u v w
      have hi : 1 ≤ i ∧ i < m := ⟨Nat.one_le_iff_ne_zero.mpr hi0, by omega⟩
      rw [(hvan i hi.1 hi.2).1]
      simp only [LinearMap.zero_apply]
    have hdeg := h51 m (x 0) (x 1) (x 2)
    rw [sum_antidiagonal_eq_endpoints (fun i j ↦ μ i (x 0) (μ j (x 1) (x 2))) hm
        (fun i j hij hi0 hj0 ↦ hvan1 i j hij hi0 hj0 _ _ _),
      sum_antidiagonal_eq_endpoints (fun i j ↦ μ i (μ j (x 0) (x 1)) (x 2)) hm
        (fun i j hij hi0 hj0 ↦ hvan2 i j hij hi0 hj0 _ _ _),
      sum_antidiagonal_eq_endpoints (fun i j ↦ μ i (x 1) (μ j (x 0) (x 2))) hm
        (fun i j hij hi0 hj0 ↦ hvan1 i j hij hi0 hj0 _ _ _)] at hdeg
    simp only [h0μ] at hdeg
    calc
      ⁅x 0, μ m (x 1) (x 2)⁆ - ⁅x 1, μ m (x 0) (x 2)⁆ - ⁅μ m (x 0) (x 1), x 2⁆ -
          μ m ⁅x 0, x 1⁆ (x 2) + μ m (x 0) ⁅x 1, x 2⁆ - μ m (x 1) ⁅x 0, x 2⁆
        = (⁅x 0, μ m (x 1) (x 2)⁆ + μ m (x 0) ⁅x 1, x 2⁆) -
            ((⁅μ m (x 0) (x 1), x 2⁆ + μ m ⁅x 0, x 1⁆ (x 2)) +
              (⁅x 1, μ m (x 0) (x 2)⁆ + μ m (x 1) ⁅x 0, x 2⁆)) := by abel
      _ = 0 := sub_eq_zero.mpr hdeg
  · refine MultilinearMap.ext fun x ↦ ?_
    set a := (InducedMRBLeibniz.ofInduced lam T).symm (x 0)
    set b := (InducedMRBLeibniz.ofInduced lam T).symm (x 1)
    have hx : ![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b] = x := by
      ext i; fin_cases i <;> rfl
    rw [← hx, sub_apply, neg_apply, zero_apply]
    have h1 := congrFun (congrArg DFunLike.coe
      (LeibnizBimodule.cochainTwoEquiv_coboundary_one
        (inducedLeibnizBimodule lam T (LeibnizBimodule.adjoint K 𝔤) T)
        ((LeibnizBimodule.cochainOneEquiv K (InducedMRBLeibniz lam T) 𝔤).symm
          (toInducedLinearMap lam T (T_ser m)))))
      (InducedMRBLeibniz.ofInduced lam T a)
    have h1' := congrArg (fun f : InducedMRBLeibniz lam T →ₗ[K] 𝔤 ↦
      f (InducedMRBLeibniz.ofInduced lam T b)) h1
    change ((inducedLeibnizBimodule lam T (LeibnizBimodule.adjoint K 𝔤) T).coboundary 1
        ((LeibnizBimodule.cochainOneEquiv K (InducedMRBLeibniz lam T) 𝔤).symm
          (toInducedLinearMap lam T (T_ser m))))
      ![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b] = _ at h1'
    simp only [LeibnizBimodule.d1_apply,
      inducedLeibnizBimodule_lact_apply, inducedLeibnizBimodule_ract_apply,
      LeibnizBimodule.adjoint_lact_apply, LeibnizBimodule.adjoint_ract_apply,
      LinearEquiv.apply_symm_apply, toInducedLinearMap_apply, Equiv.symm_apply_apply,
      InducedMRBLeibniz.symm_lie] at h1'
    have h2 := mrbChainMap_two lam T T ((LeibnizBimodule.cochainTwoEquiv K 𝔤 𝔤).symm (μ m)) a b
    simp only [LeibnizBimodule.cochainTwoEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h2
    rw [h1', h2]
    have hcorner : ∀ (g : ℕ → ℕ → ℕ → 𝔤)
        (hg : ∀ i j k, i + j + k = m →
          (i ≠ 0 → i ≠ m → g i j k = 0) ∧
          (j ≠ 0 → j ≠ m → g i j k = 0) ∧
          (k ≠ 0 → k ≠ m → g i j k = 0)),
        ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal m,
          ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2, g ijk.1 jk.1 jk.2 =
            g m 0 0 + g 0 m 0 + g 0 0 m := by
      intro g hg
      refine sum_triple_antidiagonal_eq_corners g hm fun i j k hsum hn1 hn2 hn3 ↦ ?_
      obtain ⟨hgi, hgj, hgk⟩ := hg i j k hsum
      by_cases hi0 : i = 0
      · by_cases hj0 : j = 0
        · exact hgk (by omega) (fun hkm ↦ hn3 ⟨hi0, hj0, hkm⟩)
        · by_cases hjm : j = m
          · exact False.elim (hn2 ⟨hi0, hjm, by omega⟩)
          · exact hgj hj0 hjm
      · by_cases him : i = m
        · exact False.elim (hn1 ⟨him, by omega, by omega⟩)
        · exact hgi hi0 him
    have hdeg := h52 m a b
    rw [hcorner (fun i j k ↦ μ i (T_ser j a) (T_ser k b)) (fun i j k hsum ↦ ⟨
          fun hi0 him ↦ by
            rw [(hvan i (Nat.one_le_iff_ne_zero.mpr hi0) (by omega)).1]
            simp only [LinearMap.zero_apply],
          fun hj0 hjm ↦ by
            rw [(hvan j (Nat.one_le_iff_ne_zero.mpr hj0) (by omega)).2]
            simp only [LinearMap.zero_apply, map_zero],
          fun hk0 hkm ↦ by
            rw [(hvan k (Nat.one_le_iff_ne_zero.mpr hk0) (by omega)).2]
            simp only [LinearMap.zero_apply, map_zero]⟩),
      hcorner (fun i j k ↦ T_ser i (μ j (T_ser k a) b)) (fun i j k hsum ↦ ⟨
          fun hi0 him ↦ by
            rw [(hvan i (Nat.one_le_iff_ne_zero.mpr hi0) (by omega)).2]
            simp only [LinearMap.zero_apply],
          fun hj0 hjm ↦ by
            rw [(hvan j (Nat.one_le_iff_ne_zero.mpr hj0) (by omega)).1]
            simp only [LinearMap.zero_apply, map_zero],
          fun hk0 hkm ↦ by
            rw [(hvan k (Nat.one_le_iff_ne_zero.mpr hk0) (by omega)).2]
            simp only [LinearMap.zero_apply, map_zero]⟩),
      hcorner (fun i j k ↦ T_ser i (μ j a (T_ser k b))) (fun i j k hsum ↦ ⟨
          fun hi0 him ↦ by
            rw [(hvan i (Nat.one_le_iff_ne_zero.mpr hi0) (by omega)).2]
            simp only [LinearMap.zero_apply],
          fun hj0 hjm ↦ by
            rw [(hvan j (Nat.one_le_iff_ne_zero.mpr hj0) (by omega)).1]
            simp only [LinearMap.zero_apply, map_zero],
          fun hk0 hkm ↦ by
            rw [(hvan k (Nat.one_le_iff_ne_zero.mpr hk0) (by omega)).2]
            simp only [LinearMap.zero_apply, map_zero]⟩)]
      at hdeg
    simp only [h0μ, h0T] at hdeg ⊢
    calc
      -(⁅T a, T_ser m b⁆ - T ⁅a, T_ser m b⁆ +
          (⁅T_ser m a, T b⁆ - T ⁅T_ser m a, b⁆) -
          T_ser m (⁅a, T b⁆ + ⁅T a, b⁆)) -
        (μ m (T a) (T b) - T (μ m a (T b)) - T (μ m (T a) b) - lam • μ m a b)
        = (T_ser m ⁅T a, b⁆ + T (μ m (T a) b) + T ⁅T_ser m a, b⁆ +
            (T_ser m ⁅a, T b⁆ + T (μ m a (T b)) + T ⁅a, T_ser m b⁆) + lam • μ m a b) -
          (μ m (T a) (T b) + ⁅T_ser m a, T b⁆ + ⁅T a, T_ser m b⁆) := by
            rw [map_add (T_ser m)]; abel
      _ = 0 := sub_eq_zero.mpr hdeg.symm

/-- Theorem 5.2 (`\label{infy-co}`): the infinitesimal `(μ₁, T₁)` of a one-parameter formal
deformation `(μ_t, T_t)` is a `2`-cocycle in `Z^2_{mRBLA}(𝔤, 𝔤)`. -/
theorem infinitesimal_mem_mrbCocycle {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    [IsModifiedRotaBaxterOp lam T]
    {μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)}
    (hdef : MRBFormalDeformation lam T μ T_ser) :
    MRBFormalDeformation.infinitesimalCoeffs μ T_ser ∈
      MRBCocycle lam T (LeibnizBimodule.adjoint K 𝔤) T 2 :=
  mem_mrbCocycle_two_of_vanish_lt hdef le_rfl (fun _ hi1 hi2 ↦ by omega)

/-- Definition 5.3: the infinitesimal `2`-cocycle `(μ₁, T₁) ∈ Z^2_{mRBLA}(𝔤, 𝔤)` bundled as an
element of `MRBCocycle`. -/
def MRBFormalDeformation.infinitesimal {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    [IsModifiedRotaBaxterOp lam T]
    {μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)}
    (hdef : MRBFormalDeformation lam T μ T_ser) :
    MRBCocycle lam T (LeibnizBimodule.adjoint K 𝔤) T 2 :=
  ⟨MRBFormalDeformation.infinitesimalCoeffs μ T_ser, infinitesimal_mem_mrbCocycle hdef⟩

/-! ### Definition 5.4, Equations (5.3)–(5.6), and Theorem 5.5 -/

/-- Definition 5.4: a formal isomorphism `ψ_t = ∑_{i ≥ 0} ψ_i t^i` (`ψ_0 = Id_𝔤`) from
`(μ_t', T_t')` to `(μ_t, T_t)` satisfies `ψ_t ∘ μ_t' = μ_t ∘ (ψ_t ⊗ ψ_t)` and
`ψ_t ∘ T_t' = T_t ∘ ψ_t` on `FormalSeriesModule K 𝔤`. -/
structure MRBFormalIso (lam : K) (T : 𝔤 →ₗ[K] 𝔤)
    (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤))
    (μ' : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (T_ser' : ℕ → (𝔤 →ₗ[K] 𝔤))
    (ψ : ℕ → (𝔤 →ₗ[K] 𝔤)) : Prop where
  /-- Constant term `ψ_0` equals `Id_𝔤`. -/
  zero_id : ψ 0 = LinearMap.id
  /-- Equation (5.3): `ψ_t` intertwines the formal brackets `μ_t'` and `μ_t`. -/
  map_bracket_series : ∀ x y : FormalSeriesModule K 𝔤,
    FormalSeriesModule.seriesLinearMap ψ (FormalSeriesModule.formalBracket μ' x y) =
      FormalSeriesModule.formalBracket μ
        (FormalSeriesModule.seriesLinearMap ψ x)
        (FormalSeriesModule.seriesLinearMap ψ y)
  /-- Equation (5.4): `ψ_t` intertwines the formal operators `T_t'` and `T_t`. -/
  map_op_series :
    (FormalSeriesModule.seriesLinearMap ψ).comp (FormalSeriesModule.seriesLinearMap T_ser') =
      (FormalSeriesModule.seriesLinearMap T_ser).comp (FormalSeriesModule.seriesLinearMap ψ)

/-- Equivalence between `MRBFormalIso` and the degree-by-degree antidiagonal
Equations (5.5) and (5.6). -/
theorem mrBFormalIso_iff_coeff (lam : K) (T : 𝔤 →ₗ[K] 𝔤)
    (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤))
    (μ' : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (T_ser' : ℕ → (𝔤 →ₗ[K] 𝔤))
    (ψ : ℕ → (𝔤 →ₗ[K] 𝔤)) :
    MRBFormalIso lam T μ T_ser μ' T_ser' ψ ↔
      ψ 0 = LinearMap.id ∧
      (∀ (n : ℕ) (a b : 𝔤),
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ψ ij.1 (μ' ij.2 a b) =
          ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal n,
            ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2,
              μ ijk.1 (ψ jk.1 a) (ψ jk.2 b)) ∧
      (∀ (n : ℕ) (a : 𝔤),
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ψ ij.1 (T_ser' ij.2 a) =
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, T_ser ij.1 (ψ ij.2 a)) := by
  constructor
  · intro hiso
    refine ⟨hiso.zero_id, fun n a b ↦ ?_, fun n a ↦ ?_⟩
    · have h := congrArg (fun s : FormalSeriesModule K 𝔤 ↦ s.coeff n)
        (hiso.map_bracket_series (FormalSeriesModule.inl a) (FormalSeriesModule.inl b))
      rw [FormalSeriesModule.coeff_seriesLinearMap,
        FormalSeriesModule.coeff_formalBracket] at h
      simp_rw [FormalSeriesModule.coeff_formalBracket_inl,
        FormalSeriesModule.coeff_seriesLinearMap_inl] at h
      exact h.trans (Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n
        (fun i j k ↦ μ i (ψ j a) (ψ k b)))
    · have h := congrArg (fun s : FormalSeriesModule K 𝔤 ↦ s.coeff n)
        (DFunLike.congr_fun hiso.map_op_series (FormalSeriesModule.inl a))
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        FormalSeriesModule.coeff_seriesLinearMap, FormalSeriesModule.coeff_seriesLinearMap] at h
      simp_rw [FormalSeriesModule.coeff_seriesLinearMap_inl] at h
      exact h
  · rintro ⟨h0, h55, h56⟩
    refine ⟨h0, ?_, ?_⟩
    · let L₂ : FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧]
          FormalSeriesModule K 𝔤 :=
        { toFun x :=
            (FormalSeriesModule.seriesLinearMap ψ).comp (FormalSeriesModule.formalBracket μ' x)
          map_add' x₁ x₂ := by ext y; simp only [map_add, LinearMap.add_apply,
            LinearMap.comp_apply]
          map_smul' r x := by ext y; simp only [map_smul, LinearMap.smul_apply,
            LinearMap.comp_apply, RingHom.id_apply] }
      let R₂ : FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧]
          FormalSeriesModule K 𝔤 :=
        { toFun x :=
            (FormalSeriesModule.formalBracket μ (FormalSeriesModule.seriesLinearMap ψ x)).comp
              (FormalSeriesModule.seriesLinearMap ψ)
          map_add' x₁ x₂ := by ext y; simp only [map_add, LinearMap.add_apply,
            LinearMap.comp_apply]
          map_smul' r x := by ext y; simp only [map_smul, LinearMap.smul_apply,
            LinearMap.comp_apply, RingHom.id_apply] }
      exact series_bilinear_eq_of_inl (F := L₂) (G := R₂)
        (fun a b ↦ FormalSeriesModule.ext fun n ↦ by
          dsimp only [L₂, R₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
          rw [FormalSeriesModule.coeff_seriesLinearMap,
            FormalSeriesModule.coeff_formalBracket]
          simp_rw [FormalSeriesModule.coeff_formalBracket_inl,
            FormalSeriesModule.coeff_seriesLinearMap_inl]
          exact (h55 n a b).trans (Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n
            (fun i j k ↦ μ i (ψ j a) (ψ k b))).symm)
        (fun n x y ↦ ⟨by
          dsimp only [L₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
          exact coeff_seriesLinearMap_congr_of_le ψ le_rfl fun k hk ↦
            FormalSeriesModule.coeff_formalBracket_congr_of_le (N := n) hk
              (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj x).symm)
              (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj y).symm), by
          dsimp only [R₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
          exact FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
            (fun k hk ↦ coeff_seriesLinearMap_congr_of_le ψ hk
              (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj x).symm))
            (fun k hk ↦ coeff_seriesLinearMap_congr_of_le ψ hk
              (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj y).symm))⟩)
    · refine LinearMap.ext fun x ↦ ?_
      exact series_linear_eq_of_inl
        (F := (FormalSeriesModule.seriesLinearMap ψ).comp
          (FormalSeriesModule.seriesLinearMap T_ser'))
        (G := (FormalSeriesModule.seriesLinearMap T_ser).comp
          (FormalSeriesModule.seriesLinearMap ψ))
        (fun a ↦ FormalSeriesModule.ext fun n ↦ by
          rw [LinearMap.comp_apply, LinearMap.comp_apply,
            FormalSeriesModule.coeff_seriesLinearMap, FormalSeriesModule.coeff_seriesLinearMap]
          simp_rw [FormalSeriesModule.coeff_seriesLinearMap_inl]
          exact h56 n a)
        (fun n x ↦
          ⟨coeff_seriesLinearMap_congr_of_le ψ le_rfl fun k hk ↦
              coeff_seriesLinearMap_congr_of_le T_ser' hk
                (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj x).symm),
            coeff_seriesLinearMap_congr_of_le T_ser le_rfl fun k hk ↦
              coeff_seriesLinearMap_congr_of_le ψ hk
                (fun j hj ↦ (FormalSeriesModule.coeff_trunc_of_le hj x).symm)⟩) x

/-- Degree-`1` coboundary relation between the infinitesimals of formally isomorphic deformations:
`(μ'₁, T'₁) - (μ₁, T₁) = d^1(ψ₁, 0)`. -/
theorem infinitesimalCoeffs_sub_eq_mrbDifferential {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    [IsModifiedRotaBaxterOp lam T]
    {μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)}
    {μ' : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser' : ℕ → (𝔤 →ₗ[K] 𝔤)}
    {ψ : ℕ → (𝔤 →ₗ[K] 𝔤)}
    (hdef : MRBFormalDeformation lam T μ T_ser)
    (hdef' : MRBFormalDeformation lam T μ' T_ser')
    (hiso : MRBFormalIso lam T μ T_ser μ' T_ser' ψ) :
    MRBFormalDeformation.infinitesimalCoeffs μ' T_ser' -
        MRBFormalDeformation.infinitesimalCoeffs μ T_ser =
      mrbDifferential lam T (LeibnizBimodule.adjoint K 𝔤) T 1
        ((LeibnizBimodule.cochainOneEquiv K 𝔤 𝔤).symm (ψ 1), 0) := by
  obtain ⟨h0ψ, h55, h56⟩ := (mrBFormalIso_iff_coeff lam T μ T_ser μ' T_ser' ψ).mp hiso
  rw [mrbDifferential_succ, map_zero, neg_zero, zero_sub,
    MRBFormalDeformation.infinitesimalCoeffs, MRBFormalDeformation.infinitesimalCoeffs]
  change (((LeibnizBimodule.cochainTwoEquiv K 𝔤 𝔤).symm (μ' 1),
      (LeibnizBimodule.cochainOneEquiv K (InducedMRBLeibniz lam T) 𝔤).symm
        (toInducedLinearMap lam T (T_ser' 1))) :
        MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) 𝔤 ×
          MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) 𝔤) -
    (((LeibnizBimodule.cochainTwoEquiv K 𝔤 𝔤).symm (μ 1),
      (LeibnizBimodule.cochainOneEquiv K (InducedMRBLeibniz lam T) 𝔤).symm
        (toInducedLinearMap lam T (T_ser 1))) :
        MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) 𝔤 ×
          MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) 𝔤) =
    ((LeibnizBimodule.adjoint K 𝔤).coboundary 1
        ((LeibnizBimodule.cochainOneEquiv K 𝔤 𝔤).symm (ψ 1)),
      -mrbChainMap lam T T 1 ((LeibnizBimodule.cochainOneEquiv K 𝔤 𝔤).symm (ψ 1)))
  refine Prod.ext ?_ ?_
  · refine MultilinearMap.ext fun x ↦ ?_
    have hx : ![x 0, x 1] = x := funext fun i ↦ by fin_cases i <;> rfl
    rw [← hx]
    have h1 := congrFun (congrArg DFunLike.coe
      (LeibnizBimodule.cochainTwoEquiv_coboundary_one (LeibnizBimodule.adjoint K 𝔤)
        ((LeibnizBimodule.cochainOneEquiv K 𝔤 𝔤).symm (ψ 1)))) (x 0)
    have h1' := congrArg (fun f : 𝔤 →ₗ[K] 𝔤 ↦ f (x 1)) h1
    simp only [LeibnizBimodule.cochainTwoEquiv_apply, LeibnizBimodule.d1_apply,
      LeibnizBimodule.adjoint_lact_apply, LeibnizBimodule.adjoint_ract_apply] at h1'
    rw [LinearEquiv.apply_symm_apply] at h1'
    rw [Prod.fst_sub, sub_apply]
    simp only [LeibnizBimodule.cochainTwoEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, h1']
    have hdeg := h55 1 (x 0) (x 1)
    have htr : ∀ g : ℕ → ℕ → ℕ → 𝔤,
        ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal 1,
          ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2, g ijk.1 jk.1 jk.2 =
            g 1 0 0 + g 0 1 0 + g 0 0 1 := by
      intro g
      rw [sum_triple_antidiagonal_eq_corners g le_rfl]
      intro i j k hsum hn1 hn2 hn3; omega
    rw [sum_antidiagonal_eq_endpoints (fun i j ↦ ψ i (μ' j (x 0) (x 1))) le_rfl
        (fun i j hij hi0 hj0 ↦ by omega),
      htr (fun i j k ↦ μ i (ψ j (x 0)) (ψ k (x 1)))] at hdeg
    simp only [h0ψ, LinearMap.id_apply, hdef.zero_bracket, hdef'.zero_bracket] at hdeg
    calc
      μ' 1 (x 0) (x 1) - μ 1 (x 0) (x 1)
        = (μ' 1 (x 0) (x 1) + ψ 1 ⁅x 0, x 1⁆) - ψ 1 ⁅x 0, x 1⁆ - μ 1 (x 0) (x 1) := by abel
      _ = ⁅x 0, ψ 1 (x 1)⁆ + ⁅ψ 1 (x 0), x 1⁆ - ψ 1 ⁅x 0, x 1⁆ := by rw [hdeg]; abel
  · refine MultilinearMap.ext fun x ↦ ?_
    set a := (InducedMRBLeibniz.ofInduced lam T).symm (x 0)
    have hx : (fun _ : Fin 1 ↦ InducedMRBLeibniz.ofInduced lam T a) = x :=
      funext fun i ↦ by fin_cases i; rfl
    rw [← hx, Prod.snd_sub, sub_apply, neg_apply, mrbChainMap_one]
    simp only [LeibnizBimodule.cochainOneEquiv_symm_apply, toInducedLinearMap_apply,
      Equiv.symm_apply_apply]
    have hdeg := h56 1 a
    rw [sum_antidiagonal_eq_endpoints (fun i j ↦ ψ i (T_ser' j a)) le_rfl
        (fun i j hij hi0 hj0 ↦ by omega),
      sum_antidiagonal_eq_endpoints (fun i j ↦ T_ser i (ψ j a)) le_rfl
        (fun i j hij hi0 hj0 ↦ by omega)] at hdeg
    simp only [h0ψ, LinearMap.id_apply, hdef.zero_op, hdef'.zero_op] at hdeg
    calc
      T_ser' 1 a - T_ser 1 a
        = (T_ser' 1 a + ψ 1 (T a)) - ψ 1 (T a) - T_ser 1 a := by abel
      _ = -(ψ 1 (T a) - T (ψ 1 a)) := by rw [hdeg]; abel

/-- Theorem 5.5: the infinitesimals of two formally isomorphic one-parameter formal deformations
define the same cohomology class in `H^2_{mRBLA}(𝔤, 𝔤)`. -/
theorem infinitesimal_cohomology_eq_of_formalIso {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    [IsModifiedRotaBaxterOp lam T]
    {μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)}
    {μ' : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser' : ℕ → (𝔤 →ₗ[K] 𝔤)}
    {ψ : ℕ → (𝔤 →ₗ[K] 𝔤)}
    (hdef : MRBFormalDeformation lam T μ T_ser)
    (hdef' : MRBFormalDeformation lam T μ' T_ser')
    (hiso : MRBFormalIso lam T μ T_ser μ' T_ser' ψ) :
    (Submodule.Quotient.mk hdef'.infinitesimal :
        MRBCohomology lam T (LeibnizBimodule.adjoint K 𝔤) T 2) =
      Submodule.Quotient.mk hdef.infinitesimal := by
  rw [Submodule.Quotient.eq]
  refine ⟨((LeibnizBimodule.cochainOneEquiv K 𝔤 𝔤).symm (ψ 1), 0), ?_⟩
  exact (infinitesimalCoeffs_sub_eq_mrbDifferential hdef hdef' hiso).symm

end FormalDeformation

end

end Papers.arxiv_2211_07944
