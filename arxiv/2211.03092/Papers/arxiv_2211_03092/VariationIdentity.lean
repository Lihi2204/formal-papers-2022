module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Hilbert's energy-momentum
   tensor extended", arXiv:2211.03092 (v1), https://arxiv.org/abs/2211.03092. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03092.FormVariation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Non-Dynamical Constitutive Maps and the Variation Commutator Identity

This module formalizes Section 2.4 ("Non-dynamical linear map and variation identity", `main.tex`
lines 311–376) of Yakov Itin, *Hilbert's energy-momentum tensor extended* (`arXiv:2211.03092v1`):

1. **Non-dynamical constitutive operator families**:
   `IsNonDynamicalUntwistedMap` and `IsNonDynamicalTwistedMap`, verified explicitly for the metric
   coframe Hodge dual `*` (`SmoothCoframe.isNonDynamicalTwistedMap_coframeHodgeDual`, Muench et al.
   1998).
2. **Commutator identity**:
   `⋄(δA) - δ(⋄A) = ⋄(∑_α δϑ^α ∧ (e_α ⌋ A)) - ∑_α δϑ^α ∧ (e_α ⌋ ⋄A)` for all degrees `p, q : ℕ`
   (both untwisted and twisted targets).
3. **Consequences**:
   specializations to scalar sources `p = 0`, scalar targets `q = 0`, matrix coframe variations
   `δϑ^α = ∑_β ε^α_β ϑ^β`, and scalar coframe variations `δϑ^α = ε • ϑ^α` (proving the exact
   weight `(p - q)` identity, commutativity for `p = q`, and a concrete counterexample for
   `p ≠ q`).

## Main declarations

- `Papers.arxiv_2211_03092.IsNonDynamicalUntwistedMap`,
  `Papers.arxiv_2211_03092.IsNonDynamicalTwistedMap`,
  `Papers.arxiv_2211_03092.nonDynamical_coframe_variation_twisted`,
  `Papers.arxiv_2211_03092.SmoothCoframe.isNonDynamicalTwistedMap_coframeHodgeDual`
- `Papers.arxiv_2211_03092.hasTwistedVariation_mapped`,
  `Papers.arxiv_2211_03092.variation_commutator_twisted`,
  `Papers.arxiv_2211_03092.variation_mapped_twisted`,
  `Papers.arxiv_2211_03092.hasUntwistedVariation_mapped`,
  `Papers.arxiv_2211_03092.variation_commutator_untwisted`,
  `Papers.arxiv_2211_03092.variation_mapped_untwisted`
- `Papers.arxiv_2211_03092.variation_mapped_zero_source_twisted`,
  `Papers.arxiv_2211_03092.variation_mapped_zero_target_twisted`,
  `Papers.arxiv_2211_03092.variation_mapped_matrix_coframe_twisted`
- `Papers.arxiv_2211_03092.variation_commutator_scalar_coframe_twisted`,
  `Papers.arxiv_2211_03092.variation_commutes_scalar_coframe_of_deg_eq_twisted`,
  `Papers.arxiv_2211_03092.variation_commutator_scalar_coframe_untwisted`,
  `Papers.arxiv_2211_03092.not_variation_commutes_scalar_coframe_untwisted`

## Source correspondence

- `main.tex` (`arXiv:2211.03092v1`):
  - Eq. (37), Eq. (38) (lines 314–320): `IsNonDynamicalTwistedMap`,
    `IsNonDynamicalUntwistedMap`, `nonDynamical_coframe_variation_twisted`,
    `SmoothCoframe.isNonDynamicalTwistedMap_coframeHodgeDual`.
  - Eq. (39), Eq. (42) (lines 323–349): `variation_commutator_twisted`,
    `variation_mapped_twisted`, `variation_commutator_untwisted`, `variation_mapped_untwisted`.
  - Eq. (43), Eq. (47) (lines 351–374):
    `variation_mapped_zero_source_twisted`, `variation_mapped_zero_target_twisted`,
    `variation_mapped_matrix_coframe_twisted`, `variation_commutator_scalar_coframe_twisted`,
    `variation_commutes_scalar_coframe_of_deg_eq_twisted`,
    `not_variation_commutes_scalar_coframe_untwisted`.

## Formalization Notes

1. In Eq. (37) (`main.tex` line 315), the `p = 1` coframe specialization of Eq. (38)
   is printed with transposed indices `δϑ^α ∧ (e_μ ⌋ ⋄ϑ^μ)` instead of `∑_μ δϑ^μ ∧ (e_μ ⌋ ⋄ϑ^α)`
   (`nonDynamical_coframe_variation_twisted`).
2. In Eq. (47) (`main.tex` lines 371–373), substituting `δϑ^α = ε • ϑ^α` into
   Eq. (46) and applying Eq. (17) gives `⋄(δA) - δ(⋄A) = (p - q) • (ε • ⋄A)`
   (`variation_commutator_scalar_coframe_twisted`); thus `⋄(δA) = δ(⋄A)` holds identically when
   `p = q` (`variation_commutes_scalar_coframe_of_deg_eq_twisted`), whereas for `p ≠ q` a non-zero
   `(p - q)` weight term appears (`not_variation_commutes_scalar_coframe_untwisted`).
-/

public section

noncomputable section

open Bundle Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_03092

section ConstitutiveCommutator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- **Non-dynamical untwisted constitutive family (`main.tex` Eq. (38)).**
The variation of `⋄(ϑ^{idx 0} ∧ ⋯ ∧ ϑ^{idx (p - 1)})` arises solely from the coframe variation:
`δ(⋄(ϑ^{idx})) = ∑_α δϑ^α ∧ (e_α ⌋ ⋄(ϑ^{idx}))`. -/
@[expose] def IsNonDynamicalUntwistedMap (C : ℝ → SmoothCoframe I M n)
    (δϑ : Fin n → SmoothForm I M ℝ 1) {p q : ℕ}
    (D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ q) : Prop :=
  ∀ idx : Fin p → Fin n,
    HasUntwistedVariation (fun s ↦ D s ((C s).basisForm idx))
      (∑ α : Fin n,
        wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (D 0 ((C 0).basisForm idx)))

/-- **Non-dynamical twisted constitutive family (`main.tex` Eq. (38)).**
The variation of `⋄(ϑ^{idx 0} ∧ ⋯ ∧ ϑ^{idx (p - 1)})` arises solely from the coframe variation:
`δ(⋄(ϑ^{idx})) = ∑_α δϑ^α ∧ (e_α ⌋ ⋄(ϑ^{idx}))`. -/
@[expose] def IsNonDynamicalTwistedMap (C : ℝ → SmoothCoframe I M n)
    (δϑ : Fin n → SmoothForm I M ℝ 1) {p q : ℕ}
    (D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q) : Prop :=
  ∀ idx : Fin p → Fin n,
    HasTwistedVariation (fun s ↦ D s ((C s).basisForm idx))
      (∑ α : Fin n,
        wedgeInteriorTwisted (δϑ α) ((C 0).frame α) (D 0 ((C 0).basisForm idx)))

/-- **Repaired `p = 1` specialization of Eq. (38) (`main.tex` Eq. (37)).**
For a non-dynamical constitutive map on `1`-forms,
`δ(⋄ϑ^α) = ∑_μ δϑ^μ ∧ (e_μ ⌋ ⋄ϑ^α)`. -/
theorem nonDynamical_coframe_variation_twisted {C : ℝ → SmoothCoframe I M n}
    {δϑ : Fin n → SmoothForm I M ℝ 1} {q : ℕ}
    {D : ℝ → SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q}
    (hD : IsNonDynamicalTwistedMap C δϑ D) (α : Fin n) :
    HasTwistedVariation (fun s ↦ D s ((C s).coframe α))
      (∑ μ : Fin n, wedgeInteriorTwisted (δϑ μ) ((C 0).frame μ) (D 0 ((C 0).coframe α))) := by
  have hb (s : ℝ) : (C s).basisForm (fun _ : Fin 1 ↦ α) = (C s).coframe α := by
    rw [SmoothCoframe.basisForm_succ, SmoothCoframe.basisForm_zero, wedge_ofFunction_right,
      one_smul, castUntwisted_rfl]
  simpa only [hb] using hD (fun _ : Fin 1 ↦ α)

namespace SmoothCoframe

private theorem cast_wedgeRight_zero_eq_wedgeLeft {k : ℕ} (ε₀ : TwistedForm I M ℝ 0)
    (φ : SmoothForm I M ℝ k) :
    TwistedForm.cast (Nat.zero_add k) (TwistedForm.wedgeRight ε₀ φ) =
      TwistedForm.wedgeLeft φ ε₀ := by
  rw [TwistedForm.wedgeRight_comm, zero_mul, pow_zero, one_smul, TwistedForm.cast_cast,
    TwistedForm.cast_rfl]

/-- Coframe-scaled twisted volume `n`-form `(C₀.twistedComponent vol₀ id) ∧ (C_s.basisForm id)`,
evolving along a coframe deformation `C_s` with fixed orientation pseudo-scalar density. -/
def coframeScaledVolume (C₀ C_s : SmoothCoframe I M n) (vol₀ : TwistedForm I M ℝ n) :
    TwistedForm I M ℝ n :=
  TwistedForm.cast (Nat.zero_add n)
    (TwistedForm.wedgeRight (C₀.twistedComponent vol₀ id) (C_s.basisForm id))

@[simp]
theorem coframeScaledVolume_self (C₀ : SmoothCoframe I M n) (vol₀ : TwistedForm I M ℝ n) :
    coframeScaledVolume C₀ C₀ vol₀ = vol₀ := by
  refine C₀.ext_twisted_of_frame fun p μ ↦ ?_
  have h1 := (vol₀.toCoverForm.1 p).toAlternatingMap.eq_smul_basis_det (C₀.coverFrameBasisAt p)
  let rhs := coframeScaledVolume C₀ C₀ vol₀
  have h2 := (rhs.toCoverForm.1 p).toAlternatingMap.eq_smul_basis_det (C₀.coverFrameBasisAt p)
  suffices htop : (rhs.toCoverForm.1 p).toAlternatingMap (C₀.coverFrameBasisAt p) =
      (vol₀.toCoverForm.1 p).toAlternatingMap (C₀.coverFrameBasisAt p) by
    have hu1 := congrArg (fun f : TangentSpace I p [⋀^Fin n]→ₗ[ℝ] ℝ ↦
      f (fun j ↦ TwistedForm.liftVectorField (C₀.frame (μ j)) p)) h2
    have hu2 := congrArg (fun f : TangentSpace I p [⋀^Fin n]→ₗ[ℝ] ℝ ↦
      f (fun j ↦ TwistedForm.liftVectorField (C₀.frame (μ j)) p)) h1
    simp only [smul_apply, smul_eq_mul] at hu1 hu2
    change (rhs.toCoverForm.1 p).toAlternatingMap _ = (vol₀.toCoverForm.1 p).toAlternatingMap _
    rw [hu1, hu2, htop]
  change rhs.toCoverForm.1 p (C₀.coverFrameBasisAt p) =
    vol₀.toCoverForm.1 p (C₀.coverFrameBasisAt p)
  have hc : (C₀.coverFrameBasisAt p : Fin n → TangentSpace I p) =
      fun j ↦ TwistedForm.liftVectorField (C₀.frame (id j)) p := by
    ext j; simp
  have hrhs_eq : rhs = TwistedForm.wedgeLeft (C₀.basisForm id) (C₀.twistedComponent vol₀ id) :=
    cast_wedgeRight_zero_eq_wedgeLeft (C₀.twistedComponent vol₀ id) (C₀.basisForm id)
  rw [hc, hrhs_eq, TwistedForm.toCoverForm_wedgeLeft, SmoothForm.wedge_apply_zero_right,
    C₀.liftUntwisted_apply_frame (C₀.basisForm id) id p, C₀.basisForm_apply_frame]
  have h1m : (Matrix.of fun r s : Fin n ↦ if id r = id s then (1 : ℝ) else 0) = 1 := by
    ext r s; simp [Matrix.one_apply]
  rw [h1m, Matrix.det_one, one_mul, C₀.twistedComponent_apply]

private theorem iteratedInterior_coframeScaledVolume (C₀ C_s : SmoothCoframe I M n)
    (vol₀ : TwistedForm I M ℝ n) :
    ∀ {k m : ℕ} (hkm : k + m = n) (μ : Fin m → Fin n),
      ∃ coeff : (Fin k → Fin n) → ℝ,
        (∀ C' : SmoothCoframe I M n,
          C'.iteratedInterior (TwistedForm.cast hkm.symm (coframeScaledVolume C₀ C' vol₀)) μ =
            ∑ ν : Fin k → Fin n,
              coeff ν •
                TwistedForm.cast (Nat.zero_add k)
                  (TwistedForm.wedgeRight (C₀.twistedComponent vol₀ id) (C'.basisForm ν)))
  | k, 0, hkm, μ => by
    cases hkm
    refine ⟨fun ν ↦ if ν = id then 1 else 0, fun C' ↦ ?_⟩
    rw [iteratedInterior_zero, TwistedForm.cast_rfl]
    symm
    refine (Fintype.sum_eq_single id fun ν hne ↦ ?_).trans ?_
    · simp [hne]
    · simp [coframeScaledVolume]
  | k, m + 1, hkm, μ => by
    obtain ⟨coeff, hcoeff⟩ :=
      iteratedInterior_coframeScaledVolume C₀ C_s vol₀ (k := k + 1) (m := m) (by omega)
        (μ ∘ Fin.succ)
    refine ⟨fun τ ↦ ∑ ν : Fin (k + 1) → Fin n, ∑ i : Fin (k + 1),
      coeff ν * (-1 : ℝ) ^ (i : ℕ) * (if μ 0 = ν i then 1 else 0) *
        (if ν ∘ i.succAbove = τ then 1 else 0), fun C' ↦ ?_⟩
    rw [iteratedInterior_succ, TwistedForm.cast_cast, hcoeff C']
    let intL : TwistedForm I M ℝ (k + 1) →ₗ[ℝ] TwistedForm I M ℝ k :=
      { toFun := fun ξ ↦ ξ.interior (C'.frame (μ 0))
        map_add' := fun a b ↦ TwistedForm.interior_add a b _
        map_smul' := fun c a ↦ TwistedForm.interior_smul c a _ }
    change intL _ = _
    rw [map_sum]
    have hterm (ν : Fin (k + 1) → Fin n) :
        intL (coeff ν • TwistedForm.cast (Nat.zero_add (k + 1))
            (TwistedForm.wedgeRight (C₀.twistedComponent vol₀ id) (C'.basisForm ν))) =
          ∑ i : Fin (k + 1),
            (coeff ν * (-1 : ℝ) ^ (i : ℕ) * (if μ 0 = ν i then 1 else 0)) •
              TwistedForm.cast (Nat.zero_add k)
                (TwistedForm.wedgeRight (C₀.twistedComponent vol₀ id)
                  (C'.basisForm (ν ∘ i.succAbove))) := by
      simp only [intL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.map_smul,
        TwistedForm.interior_wedgeRight_zero_left, C'.interior_basisForm, map_sum,
        TwistedForm.wedgeRight_smul_contMDiffMap_right, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hμ : μ 0 = ν i
      · simp [hμ, kroneckerFun_self, smul_smul]
      · simp [hμ, kroneckerFun_of_ne hμ]
    simp_rw [hterm]
    symm
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (ν ∘ i.succAbove)]
    · simp
    · intro τ _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem wedgeInteriorTwisted_wedgeRight_zero {k : ℕ} (θ : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (ε₀ : TwistedForm I M ℝ 0)
    (φ : SmoothForm I M ℝ k) :
    wedgeInteriorTwisted θ X (TwistedForm.cast (Nat.zero_add k) (TwistedForm.wedgeRight ε₀ φ)) =
      TwistedForm.cast (Nat.zero_add k)
        (TwistedForm.wedgeRight ε₀ (wedgeInteriorUntwisted θ X φ)) := by
  rw [cast_wedgeRight_zero_eq_wedgeLeft, cast_wedgeRight_zero_eq_wedgeLeft]
  cases k with
  | zero => simp
  | succ r =>
    rw [wedgeInteriorTwisted_succ, wedgeInteriorUntwisted_succ,
      TwistedForm.interior_wedgeLeft_zero_right, wedgeLeft_cast_left]
    have hw := TwistedForm.wedgeLeft_wedge θ (φ.interior X) ε₀
    rw [TwistedForm.cast_rfl] at hw
    rw [← hw]

/-- First-order variation of an iterated interior contraction `e_{μ 0} ⌋ ⋯ ⌋ vol_s` along a
coframe deformation `C_s` with `coframeScaledVolume (C 0) (C s) vol₀`. -/
theorem hasTwistedVariation_iteratedInterior_coframeScaledVolume (C : ℝ → SmoothCoframe I M n)
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    (vol₀ : TwistedForm I M ℝ n) {q p : ℕ} (hqp : q + p = n) (μ : Fin p → Fin n) :
    HasTwistedVariation
      (fun s ↦ (C s).iteratedInterior
        (TwistedForm.cast hqp.symm (coframeScaledVolume (C 0) (C s) vol₀)) μ)
      (∑ β : Fin n,
        wedgeInteriorTwisted (δϑ β) ((C 0).frame β)
          ((C 0).iteratedInterior
            (TwistedForm.cast hqp.symm (coframeScaledVolume (C 0) (C 0) vol₀)) μ)) := by
  obtain ⟨coeff, hcoeff⟩ := iteratedInterior_coframeScaledVolume (C 0) (C 0) vol₀ hqp μ
  let W : TwistedForm I M ℝ q →ₗ[ℝ] TwistedForm I M ℝ q :=
    { toFun := fun ξ ↦ ∑ β : Fin n, wedgeInteriorTwisted (δϑ β) ((C 0).frame β) ξ
      map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by simp [Finset.smul_sum] }
  have hterm_var (ν : Fin q → Fin n) :
      HasTwistedVariation
        (fun s ↦ TwistedForm.cast (Nat.zero_add q)
          (TwistedForm.wedgeRight ((C 0).twistedComponent vol₀ id) ((C s).basisForm ν)))
        (W (TwistedForm.cast (Nat.zero_add q)
          (TwistedForm.wedgeRight ((C 0).twistedComponent vol₀ id) ((C 0).basisForm ν)))) := by
    have hw := ((hasTwistedVariation_const ((C 0).twistedComponent vol₀ id)).wedgeRight
      (hasUntwistedVariation_basisForm C hϑ ν)).cast (Nat.zero_add q)
    refine Eq.subst (motive := HasTwistedVariation _) ?_ hw
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, map_zero, LinearMap.zero_apply, zero_add,
      map_sum, wedgeInteriorTwisted_wedgeRight_zero]
  have hfull :
      HasTwistedVariation
        (fun s ↦ (C s).iteratedInterior
          (TwistedForm.cast hqp.symm (coframeScaledVolume (C 0) (C s) vol₀)) μ)
        (∑ ν : Fin q → Fin n,
          coeff ν • W (TwistedForm.cast (Nat.zero_add q)
            (TwistedForm.wedgeRight ((C 0).twistedComponent vol₀ id) ((C 0).basisForm ν)))) := by
    simp_rw [hcoeff]
    exact HasTwistedVariation.sum Finset.univ fun ν _ ↦ (hterm_var ν).smul_real _
  rwa [show (∑ ν : Fin q → Fin n,
      coeff ν • W (TwistedForm.cast (Nat.zero_add q)
        (TwistedForm.wedgeRight ((C 0).twistedComponent vol₀ id) ((C 0).basisForm ν)))) =
    W ((C 0).iteratedInterior
      (TwistedForm.cast hqp.symm (coframeScaledVolume (C 0) (C 0) vol₀)) μ) by
      rw [hcoeff (C 0)]; simp only [map_sum, map_smul]] at hfull

/-- **The metric coframe Hodge dual `*` is a non-dynamical constitutive map (Eq. (38),
`main.tex` line 322, Muench et al. 1998).** -/
theorem isNonDynamicalTwistedMap_coframeHodgeDual (C : ℝ → SmoothCoframe I M n)
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol₀ : TwistedForm I M ℝ n)
    {p q : ℕ} (hpq : p + q = n) :
    IsNonDynamicalTwistedMap C δϑ
      (fun s ↦ (C s).coframeHodgeDual ηInv (coframeScaledVolume (C 0) (C s) vol₀) hpq) := by
  intro idx
  let hqp : q + p = n := Nat.add_comm p q ▸ hpq
  choose coeff hcoeff using fun μ : Fin p → Fin n ↦
    iteratedInterior_coframeScaledVolume (C 0) (C 0) vol₀ hqp (μ ∘ Fin.rev)
  let cDet (α : Fin p → Fin n) : ℝ :=
    Matrix.det (Matrix.of fun r c : Fin p ↦ if idx r = α c then (1 : ℝ) else 0)
  have hexp_all (C' : SmoothCoframe I M n) :
      C'.coframeHodgeDual ηInv (coframeScaledVolume (C 0) C' vol₀) hpq (C'.basisForm idx) =
        (p.factorial : ℝ)⁻¹ •
          ∑ α : Fin p → Fin n,
            cDet α •
              ∑ μ : Fin p → Fin n,
                (∏ r : Fin p, ηInv (α r) (μ r)) •
                  ∑ ν : Fin q → Fin n,
                    coeff μ ν •
                      TwistedForm.cast (Nat.zero_add q)
                        (TwistedForm.wedgeRight ((C 0).twistedComponent vol₀ id)
                          (C'.basisForm ν)) := by
    rw [C'.coframeHodgeDual_apply]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hc : C'.untwistedComponent (C'.basisForm idx) α = cDet α • (1 : C^∞⟮I, M; ℝ⟯) := by
      ext x
      rw [C'.untwistedComponent_apply, C'.basisForm_apply_frame]
      simp [cDet]
    rw [hc, smul_assoc, one_smul, C'.coframeHodgeBasis_def]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hcoeff μ C']
  have hterm_var (ν : Fin q → Fin n) :
      HasTwistedVariation
        (fun s ↦ TwistedForm.cast (Nat.zero_add q)
          (TwistedForm.wedgeRight ((C 0).twistedComponent vol₀ id) ((C s).basisForm ν)))
        (∑ β : Fin n,
          wedgeInteriorTwisted (δϑ β) ((C 0).frame β)
            (TwistedForm.cast (Nat.zero_add q)
              (TwistedForm.wedgeRight ((C 0).twistedComponent vol₀ id)
                ((C 0).basisForm ν)))) := by
    have hw := ((hasTwistedVariation_const ((C 0).twistedComponent vol₀ id)).wedgeRight
      (hasUntwistedVariation_basisForm C hϑ ν)).cast (Nat.zero_add q)
    refine Eq.subst (motive := HasTwistedVariation _) ?_ hw
    simp only [map_zero, LinearMap.zero_apply, zero_add, map_sum,
      wedgeInteriorTwisted_wedgeRight_zero]
  let W : TwistedForm I M ℝ q →ₗ[ℝ] TwistedForm I M ℝ q :=
    { toFun := fun ξ ↦ ∑ β : Fin n, wedgeInteriorTwisted (δϑ β) ((C 0).frame β) ξ
      map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by simp [Finset.smul_sum] }
  have hfull_var :
      HasTwistedVariation
        (fun s ↦ (C s).coframeHodgeDual ηInv (coframeScaledVolume (C 0) (C s) vol₀) hpq
          ((C s).basisForm idx))
        ((p.factorial : ℝ)⁻¹ •
          ∑ α : Fin p → Fin n,
            cDet α •
              ∑ μ : Fin p → Fin n,
                (∏ r : Fin p, ηInv (α r) (μ r)) •
                  ∑ ν : Fin q → Fin n,
                    coeff μ ν •
                      W (TwistedForm.cast (Nat.zero_add q)
                        (TwistedForm.wedgeRight ((C 0).twistedComponent vol₀ id)
                          ((C 0).basisForm ν)))) := by
    simp_rw [hexp_all]
    refine (HasTwistedVariation.sum Finset.univ fun α _ ↦ ?_).smul_real _
    refine (HasTwistedVariation.sum Finset.univ fun μ _ ↦ ?_).smul_real _
    refine (HasTwistedVariation.sum Finset.univ fun ν _ ↦ ?_).smul_real _
    exact (hterm_var ν).smul_real _
  have hW_eq :
      (p.factorial : ℝ)⁻¹ •
          (∑ α : Fin p → Fin n,
            cDet α •
              ∑ μ : Fin p → Fin n,
                (∏ r : Fin p, ηInv (α r) (μ r)) •
                  ∑ ν : Fin q → Fin n,
                    coeff μ ν •
                      W (TwistedForm.cast (Nat.zero_add q)
                        (TwistedForm.wedgeRight ((C 0).twistedComponent vol₀ id)
                          ((C 0).basisForm ν)))) =
        W ((C 0).coframeHodgeDual ηInv (coframeScaledVolume (C 0) (C 0) vol₀) hpq
          ((C 0).basisForm idx)) := by
    rw [hexp_all (C 0)]
    simp only [map_smul, map_sum]
  rwa [hW_eq] at hfull_var

end SmoothCoframe

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem map_real_smul_fun_linear {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module ℝ M₁] [Module C^∞⟮I, M; ℝ⟯ M₁] [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ M₁]
    [Module ℝ M₂] [Module C^∞⟮I, M; ℝ⟯ M₂] [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ M₂]
    (L : M₁ →ₗ[C^∞⟮I, M; ℝ⟯] M₂) (c : ℝ) (x : M₁) :
    L (c • x) = c • L x := by
  calc
    L (c • x) = L ((c • (1 : C^∞⟮I, M; ℝ⟯)) • x) := by rw [smul_assoc, one_smul]
    _ = (c • (1 : C^∞⟮I, M; ℝ⟯)) • L x := L.map_smul _ x
    _ = c • L x := by rw [smul_assoc, one_smul]

/-- Variation of a mapped `p`-form `s ↦ D_s(A_s)` under a non-dynamical twisted constitutive map
(`main.tex` Eq. (42)). -/
theorem hasTwistedVariation_mapped {C : ℝ → SmoothCoframe I M n}
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {p q : ℕ} {D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q}
    (hD : IsNonDynamicalTwistedMap C δϑ D)
    {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p}
    (hA : HasUntwistedVariation A δA) :
    HasTwistedVariation (fun s ↦ D s (A s))
      (D 0 δA - D 0 (∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0)) +
        ∑ α : Fin n, wedgeInteriorTwisted (δϑ α) ((C 0).frame α) (D 0 (A 0))) := by
  obtain ⟨δA_comp, hcomp, hδA_eq⟩ := SmoothCoframe.exists_untwistedComponent_variation C hϑ hA
  have hexp (s : ℝ) :
      D s (A s) =
        (p.factorial : ℝ)⁻¹ •
          ∑ idx : Fin p → Fin n,
            (C s).untwistedComponent (A s) idx • D s ((C s).basisForm idx) := by
    conv_lhs => rw [(C s).untwistedExpansion (A s)]
    rw [map_real_smul_fun_linear (D s), map_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ (D s).map_smul _ _
  have hvar :
      HasTwistedVariation (fun s ↦ D s (A s))
        ((p.factorial : ℝ)⁻¹ •
          ∑ idx : Fin p → Fin n,
            (δA_comp idx • D 0 ((C 0).basisForm idx) +
              (C 0).untwistedComponent (A 0) idx •
                ∑ α : Fin n,
                  wedgeInteriorTwisted (δϑ α) ((C 0).frame α) (D 0 ((C 0).basisForm idx)))) := by
    simp_rw [hexp]
    refine (HasTwistedVariation.sum Finset.univ fun idx _ ↦ ?_).smul_real _
    exact HasTwistedVariation.smul_fun (hcomp idx) (hD idx)
  refine Eq.subst (motive := HasTwistedVariation (fun s ↦ D s (A s))) ?_ hvar
  rw [Finset.sum_add_distrib, smul_add]
  have hfirst :
      (p.factorial : ℝ)⁻¹ •
          (∑ idx : Fin p → Fin n, δA_comp idx • D 0 ((C 0).basisForm idx)) =
        D 0 δA - D 0 (∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0)) := by
    have hD_δA := congrArg (D 0) hδA_eq
    rw [map_add, map_real_smul_fun_linear (D 0), map_sum] at hD_δA
    have hlin :
        (∑ idx : Fin p → Fin n, D 0 (δA_comp idx • (C 0).basisForm idx)) =
          ∑ idx : Fin p → Fin n, δA_comp idx • D 0 ((C 0).basisForm idx) :=
      Finset.sum_congr rfl fun idx _ ↦ (D 0).map_smul _ _
    rw [hlin] at hD_δA
    rw [hD_δA, add_sub_cancel_right]
  have hsecond :
      (p.factorial : ℝ)⁻¹ •
          (∑ idx : Fin p → Fin n,
            (C 0).untwistedComponent (A 0) idx •
              ∑ α : Fin n,
                wedgeInteriorTwisted (δϑ α) ((C 0).frame α) (D 0 ((C 0).basisForm idx))) =
        ∑ α : Fin n, wedgeInteriorTwisted (δϑ α) ((C 0).frame α) (D 0 (A 0)) := by
    let W (α : Fin n) : TwistedForm I M ℝ q →ₗ[ℝ] TwistedForm I M ℝ q :=
      { toFun := wedgeInteriorTwisted (δϑ α) ((C 0).frame α)
        map_add' := wedgeInteriorTwisted_add_right _ _
        map_smul' := fun c ξ ↦ wedgeInteriorTwisted_smul_right c _ _ ξ }
    simp_rw [Finset.smul_sum, Finset.sum_comm (s := Finset.univ (α := Fin p → Fin n))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.smul_sum]
    change (p.factorial : ℝ)⁻¹ • ∑ idx : Fin p → Fin n,
        (C 0).untwistedComponent (A 0) idx • W α (D 0 ((C 0).basisForm idx)) =
      W α (D 0 (A 0))
    rw [hexp 0, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    exact (wedgeInteriorTwisted_smul_contMDiffMap_right _ _ _ _).symm
  rw [hfirst, hsecond]

/-- **Commutator identity for variation of mapped forms (`main.tex` Eq. (39), twisted).**
`⋄(δA) - δ(⋄A) = ⋄(∑_α δϑ^α ∧ (e_α ⌋ A₀)) - ∑_α δϑ^α ∧ (e_α ⌋ ⋄A₀)`. -/
theorem variation_commutator_twisted {C : ℝ → SmoothCoframe I M n}
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {p q : ℕ} {D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q}
    (hD : IsNonDynamicalTwistedMap C δϑ D)
    {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p} (hA : HasUntwistedVariation A δA)
    {δDA : TwistedForm I M ℝ q} (hDA : HasTwistedVariation (fun s ↦ D s (A s)) δDA) :
    D 0 δA - δDA =
      D 0 (∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0)) -
        ∑ α : Fin n, wedgeInteriorTwisted (δϑ α) ((C 0).frame α) (D 0 (A 0)) := by
  rw [hDA.unique (hasTwistedVariation_mapped hϑ hD hA)]
  abel

/-- **Expanded variation formula for mapped forms (`main.tex` Eq. (42), twisted).**
`δ(⋄A) = ⋄(δA) - ⋄(∑_α δϑ^α ∧ (e_α ⌋ A₀)) + ∑_α δϑ^α ∧ (e_α ⌋ ⋄A₀)`. -/
theorem variation_mapped_twisted {C : ℝ → SmoothCoframe I M n}
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {p q : ℕ} {D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q}
    (hD : IsNonDynamicalTwistedMap C δϑ D)
    {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p} (hA : HasUntwistedVariation A δA)
    {δDA : TwistedForm I M ℝ q} (hDA : HasTwistedVariation (fun s ↦ D s (A s)) δDA) :
    δDA =
      D 0 δA - D 0 (∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0)) +
        ∑ α : Fin n, wedgeInteriorTwisted (δϑ α) ((C 0).frame α) (D 0 (A 0)) :=
  hDA.unique (hasTwistedVariation_mapped hϑ hD hA)

/-- Variation of a mapped `p`-form `s ↦ D_s(A_s)` under a non-dynamical untwisted constitutive map
(`main.tex` Eq. (42)). -/
theorem hasUntwistedVariation_mapped {C : ℝ → SmoothCoframe I M n}
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {p q : ℕ} {D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ q}
    (hD : IsNonDynamicalUntwistedMap C δϑ D)
    {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p}
    (hA : HasUntwistedVariation A δA) :
    HasUntwistedVariation (fun s ↦ D s (A s))
      (D 0 δA - D 0 (∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0)) +
        ∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (D 0 (A 0))) := by
  obtain ⟨δA_comp, hcomp, hδA_eq⟩ := SmoothCoframe.exists_untwistedComponent_variation C hϑ hA
  have hexp (s : ℝ) :
      D s (A s) =
        (p.factorial : ℝ)⁻¹ •
          ∑ idx : Fin p → Fin n,
            (C s).untwistedComponent (A s) idx • D s ((C s).basisForm idx) := by
    conv_lhs => rw [(C s).untwistedExpansion (A s)]
    rw [map_real_smul_fun_linear (D s), map_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ (D s).map_smul _ _
  have hvar :
      HasUntwistedVariation (fun s ↦ D s (A s))
        ((p.factorial : ℝ)⁻¹ •
          ∑ idx : Fin p → Fin n,
            (δA_comp idx • D 0 ((C 0).basisForm idx) +
              (C 0).untwistedComponent (A 0) idx •
                ∑ α : Fin n,
                  wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (D 0 ((C 0).basisForm idx)))) := by
    simp_rw [hexp]
    refine (HasUntwistedVariation.sum Finset.univ fun idx _ ↦ ?_).smul_real _
    exact HasUntwistedVariation.smul_fun (hcomp idx) (hD idx)
  refine Eq.subst (motive := HasUntwistedVariation (fun s ↦ D s (A s))) ?_ hvar
  rw [Finset.sum_add_distrib, smul_add]
  have hfirst :
      (p.factorial : ℝ)⁻¹ •
          (∑ idx : Fin p → Fin n, δA_comp idx • D 0 ((C 0).basisForm idx)) =
        D 0 δA - D 0 (∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0)) := by
    have hD_δA := congrArg (D 0) hδA_eq
    rw [map_add, map_real_smul_fun_linear (D 0), map_sum] at hD_δA
    have hlin :
        (∑ idx : Fin p → Fin n, D 0 (δA_comp idx • (C 0).basisForm idx)) =
          ∑ idx : Fin p → Fin n, δA_comp idx • D 0 ((C 0).basisForm idx) :=
      Finset.sum_congr rfl fun idx _ ↦ (D 0).map_smul _ _
    rw [hlin] at hD_δA
    rw [hD_δA, add_sub_cancel_right]
  have hsecond :
      (p.factorial : ℝ)⁻¹ •
          (∑ idx : Fin p → Fin n,
            (C 0).untwistedComponent (A 0) idx •
              ∑ α : Fin n,
                wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (D 0 ((C 0).basisForm idx))) =
        ∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (D 0 (A 0)) := by
    let W (α : Fin n) : SmoothForm I M ℝ q →ₗ[ℝ] SmoothForm I M ℝ q :=
      { toFun := wedgeInteriorUntwisted (δϑ α) ((C 0).frame α)
        map_add' := wedgeInteriorUntwisted_add_right _ _
        map_smul' := fun c ξ ↦ wedgeInteriorUntwisted_smul_right c _ _ ξ }
    simp_rw [Finset.smul_sum, Finset.sum_comm (s := Finset.univ (α := Fin p → Fin n))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.smul_sum]
    change (p.factorial : ℝ)⁻¹ • ∑ idx : Fin p → Fin n,
        (C 0).untwistedComponent (A 0) idx • W α (D 0 ((C 0).basisForm idx)) =
      W α (D 0 (A 0))
    rw [hexp 0, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    exact (wedgeInteriorUntwisted_smul_contMDiffMap_right _ _ _ _).symm
  rw [hfirst, hsecond]

/-- **Commutator identity for variation of mapped forms (`main.tex` Eq. (39),
untwisted).** -/
theorem variation_commutator_untwisted {C : ℝ → SmoothCoframe I M n}
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {p q : ℕ} {D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ q}
    (hD : IsNonDynamicalUntwistedMap C δϑ D)
    {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p} (hA : HasUntwistedVariation A δA)
    {δDA : SmoothForm I M ℝ q} (hDA : HasUntwistedVariation (fun s ↦ D s (A s)) δDA) :
    D 0 δA - δDA =
      D 0 (∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0)) -
        ∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (D 0 (A 0)) := by
  rw [hDA.unique (hasUntwistedVariation_mapped hϑ hD hA)]
  abel

/-- **Expanded variation formula for mapped forms (`main.tex` Eq. (42), untwisted).** -/
theorem variation_mapped_untwisted {C : ℝ → SmoothCoframe I M n}
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {p q : ℕ} {D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ q}
    (hD : IsNonDynamicalUntwistedMap C δϑ D)
    {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p} (hA : HasUntwistedVariation A δA)
    {δDA : SmoothForm I M ℝ q} (hDA : HasUntwistedVariation (fun s ↦ D s (A s)) δDA) :
    δDA =
      D 0 δA - D 0 (∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0)) +
        ∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (D 0 (A 0)) :=
  hDA.unique (hasUntwistedVariation_mapped hϑ hD hA)

/-- **Consequence (1): scalar source `p = 0` (`main.tex` Eq. (43)).**
When `A` is a `0`-form, `e_α ⌋ A = 0` and `δ(⋄A) = ⋄(δA) + ∑_α δϑ^α ∧ (e_α ⌋ ⋄A₀)`. -/
theorem variation_mapped_zero_source_twisted {C : ℝ → SmoothCoframe I M n}
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {q : ℕ} {D : ℝ → SmoothForm I M ℝ 0 →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q}
    (hD : IsNonDynamicalTwistedMap C δϑ D)
    {A : ℝ → SmoothForm I M ℝ 0} {δA : SmoothForm I M ℝ 0} (hA : HasUntwistedVariation A δA)
    {δDA : TwistedForm I M ℝ q} (hDA : HasTwistedVariation (fun s ↦ D s (A s)) δDA) :
    δDA = D 0 δA + ∑ α : Fin n, wedgeInteriorTwisted (δϑ α) ((C 0).frame α) (D 0 (A 0)) := by
  rw [variation_mapped_twisted hϑ hD hA hDA]
  simp

/-- **Consequence (2): scalar target `q = 0` (`main.tex` Eq. (44)).**
When `⋄A` is a `0`-form, `e_α ⌋ ⋄A = 0` and `δ(⋄A) = ⋄(δA) - ⋄(∑_α δϑ^α ∧ (e_α ⌋ A₀))`. -/
theorem variation_mapped_zero_target_twisted {C : ℝ → SmoothCoframe I M n}
    {δϑ : Fin n → SmoothForm I M ℝ 1}
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (δϑ α))
    {p : ℕ} {D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ 0}
    (hD : IsNonDynamicalTwistedMap C δϑ D)
    {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p} (hA : HasUntwistedVariation A δA)
    {δDA : TwistedForm I M ℝ 0} (hDA : HasTwistedVariation (fun s ↦ D s (A s)) δDA) :
    δDA = D 0 δA - D 0 (∑ α : Fin n, wedgeInteriorUntwisted (δϑ α) ((C 0).frame α) (A 0)) := by
  rw [variation_mapped_twisted hϑ hD hA hDA]
  simp

omit [FiniteDimensional ℝ E] in
private theorem wedgeInteriorUntwisted_sum_left {ι : Type*} (u : Finset ι) {k : ℕ}
    (θ : ι → SmoothForm I M ℝ 1) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : SmoothForm I M ℝ k) :
    wedgeInteriorUntwisted (∑ i ∈ u, θ i) X A = ∑ i ∈ u, wedgeInteriorUntwisted (θ i) X A := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem wedgeInteriorTwisted_sum_left {ι : Type*} (u : Finset ι) {k : ℕ}
    (θ : ι → SmoothForm I M ℝ 1) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (η : TwistedForm I M ℝ k) :
    wedgeInteriorTwisted (∑ i ∈ u, θ i) X η = ∑ i ∈ u, wedgeInteriorTwisted (θ i) X η := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Consequence (3): matrix coframe variation `δϑ^α = ∑_β ε^α_β ϑ^β`
(`main.tex` Eq. (46)).** -/
theorem variation_mapped_matrix_coframe_twisted {C : ℝ → SmoothCoframe I M n}
    (ε : Fin n → Fin n → C^∞⟮I, M; ℝ⟯)
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α)
      (∑ β : Fin n, ε α β • (C 0).coframe β))
    {p q : ℕ} {D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q}
    (hD : IsNonDynamicalTwistedMap C (fun α ↦ ∑ β : Fin n, ε α β • (C 0).coframe β) D)
    {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p} (hA : HasUntwistedVariation A δA)
    {δDA : TwistedForm I M ℝ q} (hDA : HasTwistedVariation (fun s ↦ D s (A s)) δDA) :
    δDA = D 0 δA -
      ∑ α : Fin n, ∑ β : Fin n,
        ε α β •
          (D 0 (wedgeInteriorUntwisted ((C 0).coframe β) ((C 0).frame α) (A 0)) -
            wedgeInteriorTwisted ((C 0).coframe β) ((C 0).frame α) (D 0 (A 0))) := by
  rw [variation_mapped_twisted hϑ hD hA hDA]
  simp_rw [wedgeInteriorUntwisted_sum_left, wedgeInteriorUntwisted_smul_contMDiffMap_left,
    wedgeInteriorTwisted_sum_left, wedgeInteriorTwisted_smul_contMDiffMap_left, map_sum,
    LinearMap.map_smul, smul_sub, Finset.sum_sub_distrib]
  abel

/-- **Consequence (4), exact general identity (`main.tex` Eq. (47)).**
Under a scalar coframe variation `δϑ^α = ε • ϑ^α`,
`⋄(δA) - δ(⋄A) = ((p : ℝ) - (q : ℝ)) • (ε • ⋄A₀)`. -/
theorem variation_commutator_scalar_coframe_twisted {C : ℝ → SmoothCoframe I M n}
    (ε : C^∞⟮I, M; ℝ⟯)
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (ε • (C 0).coframe α))
    {p q : ℕ} {D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q}
    (hD : IsNonDynamicalTwistedMap C (fun α ↦ ε • (C 0).coframe α) D)
    {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p} (hA : HasUntwistedVariation A δA)
    {δDA : TwistedForm I M ℝ q} (hDA : HasTwistedVariation (fun s ↦ D s (A s)) δDA) :
    D 0 δA - δDA = ((p : ℝ) - (q : ℝ)) • (ε • D 0 (A 0)) := by
  rw [variation_commutator_twisted hϑ hD hA hDA]
  simp_rw [wedgeInteriorUntwisted_smul_contMDiffMap_left,
    wedgeInteriorTwisted_smul_contMDiffMap_left, ← Finset.smul_sum,
    (C 0).sum_coframe_wedge_interior_untwisted, (C 0).sum_coframe_wedge_interior_twisted,
    (D 0).map_smul, map_real_smul_fun_linear (D 0), smul_comm ε, sub_smul]

/-- **Consequence (4), repaired commutativity for equal degrees (`main.tex` Eq. (47)).**
When `p = q` (in particular for middle-degree forms `p = q = n / 2`), scalar coframe variations
`δϑ^α = ε • ϑ^α` commute unconditionally with `⋄`: `⋄(δA) = δ(⋄A)`. -/
theorem variation_commutes_scalar_coframe_of_deg_eq_twisted {C : ℝ → SmoothCoframe I M n}
    (ε : C^∞⟮I, M; ℝ⟯)
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (ε • (C 0).coframe α))
    {p q : ℕ} (hpq_eq : p = q)
    {D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q}
    (hD : IsNonDynamicalTwistedMap C (fun α ↦ ε • (C 0).coframe α) D)
    {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p} (hA : HasUntwistedVariation A δA)
    {δDA : TwistedForm I M ℝ q} (hDA : HasTwistedVariation (fun s ↦ D s (A s)) δDA) :
    D 0 δA = δDA := by
  have h := variation_commutator_scalar_coframe_twisted ε hϑ hD hA hDA
  have hpq_r : (p : ℝ) - (q : ℝ) = 0 := by rw [hpq_eq, sub_self]
  rw [hpq_r, zero_smul] at h
  exact sub_eq_zero.mp h

/-- **Consequence (4), untwisted exact general identity (`main.tex` Eq. (47)).**
Under a scalar coframe variation `δϑ^α = ε • ϑ^α`,
`⋄(δA) - δ(⋄A) = ((p : ℝ) - (q : ℝ)) • (ε • ⋄A₀)`. -/
theorem variation_commutator_scalar_coframe_untwisted {C : ℝ → SmoothCoframe I M n}
    (ε : C^∞⟮I, M; ℝ⟯)
    (hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α) (ε • (C 0).coframe α))
    {p q : ℕ} {D : ℝ → SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ q}
    (hD : IsNonDynamicalUntwistedMap C (fun α ↦ ε • (C 0).coframe α) D)
    {A : ℝ → SmoothForm I M ℝ p} {δA : SmoothForm I M ℝ p} (hA : HasUntwistedVariation A δA)
    {δDA : SmoothForm I M ℝ q} (hDA : HasUntwistedVariation (fun s ↦ D s (A s)) δDA) :
    D 0 δA - δDA = ((p : ℝ) - (q : ℝ)) • (ε • D 0 (A 0)) := by
  rw [variation_commutator_untwisted hϑ hD hA hDA]
  simp_rw [wedgeInteriorUntwisted_smul_contMDiffMap_left, ← Finset.smul_sum,
    (C 0).sum_coframe_wedge_interior_untwisted, (D 0).map_smul,
    map_real_smul_fun_linear (D 0), smul_comm ε, sub_smul]

/-- **Counterexample to unguarded Eq. (47) when `p ≠ q`.**
On any nonempty smooth manifold `M` of positive dimension `n` with a smooth coframe `C₀`, there
exist a smooth coframe family `C` undergoing unit scalar dilation `δϑ^α = 1 • ϑ^α`, a
non-dynamical constitutive map `D : Ω^1(M) → Ω^0(M)`, and a `1`-form family `A` (`p = 1 ≠ 0 = q`)
for which `⋄(δA) ≠ δ(⋄A)`. -/
theorem not_variation_commutes_scalar_coframe_untwisted [Nonempty M] (hn : 0 < n)
    (C₀ : SmoothCoframe I M n) :
    ∃ (C : ℝ → SmoothCoframe I M n)
      (D : ℝ → SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 0)
      (A : ℝ → SmoothForm I M ℝ 1) (δA : SmoothForm I M ℝ 1) (δDA : SmoothForm I M ℝ 0),
      C 0 = C₀ ∧
      (∀ α,
        HasUntwistedVariation (fun s ↦ (C s).coframe α)
          ((1 : C^∞⟮I, M; ℝ⟯) • (C 0).coframe α)) ∧
      IsNonDynamicalUntwistedMap C (fun α ↦ (1 : C^∞⟮I, M; ℝ⟯) • (C 0).coframe α) D ∧
      HasUntwistedVariation A δA ∧
      HasUntwistedVariation (fun s ↦ D s (A s)) δDA ∧
      D 0 δA ≠ δDA := by
  let α₀ : Fin n := ⟨0, hn⟩
  let C : ℝ → SmoothCoframe I M n := fun s ↦
    { coframe := fun α ↦ Real.exp s • C₀.coframe α
      frame := fun α ↦ Real.exp (-s) • C₀.frame α
      dim_eq := C₀.dim_eq
      eval_duality := fun α β ↦ by
        ext x
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
          ContMDiffSection.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hlin : (C₀.coframe β).1 x ![Real.exp (-s) • C₀.frame α x] =
            Real.exp (-s) * (C₀.coframe β).1 x ![C₀.frame α x] := by
          have hd := (SmoothForm.degreeOneEquiv (C₀.coframe β) x).map_smul (Real.exp (-s))
            (C₀.frame α x)
          simpa only [SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul] using hd
        rw [hlin, C₀.coframe_apply_frame, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_mul, kroneckerFun_apply] }
  have hC0 : C 0 = C₀ := by
    cases C₀
    simp [C]
  have hϑ : ∀ α, HasUntwistedVariation (fun s ↦ (C s).coframe α)
      ((1 : C^∞⟮I, M; ℝ⟯) • (C 0).coframe α) := by
    intro α
    rw [hasUntwistedVariation_iff]
    intro x v
    rw [hC0, one_smul]
    have hd := (Real.hasDerivAt_exp 0).mul_const ((C₀.coframe α).1 x v : ℝ)
    rw [Real.exp_zero, one_mul] at hd
    simpa only [C, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] using hd
  let D : ℝ → SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 0 := fun s ↦
    { toFun := fun θ ↦ θ.interior ((C s).frame α₀)
      map_add' := fun a b ↦ SmoothForm.interior_add a b _
      map_smul' := fun f a ↦ SmoothForm.interior_smul_contMDiffMap f a _ }
  have hD : IsNonDynamicalUntwistedMap C (fun α ↦ (1 : C^∞⟮I, M; ℝ⟯) • (C 0).coframe α) D := by
    intro idx
    simp only [wedgeInteriorUntwisted_zero, Finset.sum_const_zero]
    have hconst (s : ℝ) : D s ((C s).basisForm idx) =
        SmoothForm.ofFunction (kroneckerFun α₀ (idx 0)) := by
      have hb : (C s).basisForm idx = (C s).coframe (idx 0) := by
        rw [SmoothCoframe.basisForm_succ, SmoothCoframe.basisForm_zero, wedge_ofFunction_right,
          one_smul, castUntwisted_rfl]
      rw [hb]
      exact (C s).interior_coframe α₀ (idx 0)
    simp_rw [hconst]
    exact hasUntwistedVariation_const _
  let A : ℝ → SmoothForm I M ℝ 1 := fun _ ↦ C₀.coframe α₀
  have hA : HasUntwistedVariation A 0 := hasUntwistedVariation_const _
  let δDA := D 0 0 -
      D 0 (∑ α : Fin n,
        wedgeInteriorUntwisted ((1 : C^∞⟮I, M; ℝ⟯) • (C 0).coframe α) ((C 0).frame α) (A 0)) +
    ∑ α : Fin n,
      wedgeInteriorUntwisted ((1 : C^∞⟮I, M; ℝ⟯) • (C 0).coframe α) ((C 0).frame α) (D 0 (A 0))
  have hDA : HasUntwistedVariation (fun s ↦ D s (A s)) δDA :=
    hasUntwistedVariation_mapped hϑ hD hA
  refine ⟨C, D, A, 0, δDA, hC0, hϑ, hD, hA, hDA, ?_⟩
  intro heq
  have hcomm := variation_commutator_scalar_coframe_untwisted 1 hϑ hD hA hDA
  rw [heq, sub_self] at hcomm
  norm_num at hcomm
  have hd0 : D 0 (A 0) = SmoothForm.ofFunction 1 := by
    change (C₀.coframe α₀).interior ((C 0).frame α₀) = SmoothForm.ofFunction 1
    rw [hC0, C₀.interior_coframe α₀ α₀, kroneckerFun_self]
  rw [hd0] at hcomm
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hx := congrArg (fun φ : SmoothForm I M ℝ 0 ↦ φ.1 x₀ 0) hcomm.symm
  simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] at hx

end ConstitutiveCommutator

end Papers.arxiv_2211_03092
