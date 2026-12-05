module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.CanonicalSpecial
public import Papers.arxiv_2203_13142.FrobeniusManifold
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope

/-!
# Canonical Coordinates, Eigenvector Completeness, and Diagonal Form of `𝒰`

This module formalizes the Wronskian nondegeneracy equivalence for `σ'(z)`, the generic
simple-critical-point condition, the discrete and continuous (generalized) eigenvectors of `𝒰`,
the completeness isomorphism `Ψ : T_{λ̂} M ≃ₗ[ℂ] ℋ(S¹) ⊕ ℂ^n ⊕ ℂ^{n̄}` with its explicit inverse
`Ψ⁻¹`, and the diagonal representation `U = Ψ 𝒰 Ψ⁻¹` under standard Lean axioms.

## Source correspondence

* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §3.1 (lines 334–337, `eq:nondeggg`).
* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §3.2 (lines 420–442, `prop:canonical`,
  `eq:isoooo`, `cor:representation`, `eqn:diagU`).
* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §3.5 (lines 617–678, `eqn:inversepsi1`,
  `eqn:inversepsi2`, `eqn:muY`, `eqn:dupdp`).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set TauCeti Topology TopologicalSpace
open scoped Real ENNReal

/-! ### §3.1 Nondegeneracy `eq:nondeggg` and generic simple-critical-point condition -/

/-- Wronskian nondegeneracy equivalence `λ' λ̄'' - λ'' λ̄' ≠ 0 ↔ σ' ≠ 0` along `unitCircle`. -/
theorem nondeggg_iff_deriv_sigma_ne_zero (pt : WCoordM0) {z : ℂ} (hz : z ∈ unitCircle) :
    evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) z *
        evalCircle (derivCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint))) z -
      evalCircle (derivCircle (derivCircle (wCoordLambda pt.toWCoordPoint))) z *
        evalCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) z ≠ 0 ↔
      evalCircle (derivCircle (wCoordSigma pt)) z ≠ 0 := by
  have hw0 : IsNonvanishingOnCircle (derivCircle pt.w ^ 2) :=
    isNonvanishingOnCircle_iff.mpr fun w hw ↦ by
      rw [evalCircle_pow _ _ hw]
      exact pow_ne_zero 2 (isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) w hw)
  have hsig := derivCircle_todaSigma (wCoordToManifold pt.toWCoordPoint)
    (isInM0_iff.mp pt.isInM0).2.1
  rw [← wCoordSigma_def, todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold,
    todaW_wCoordToManifold] at hsig
  rw [hsig, evalCircle_divCircle _ hw0 hz, div_ne_zero_iff,
    and_iff_left (isNonvanishingOnCircle_iff.mp hw0 z hz)]
  simp only [evalCircle_sub, evalCircle_mul]
  constructor <;> intro h heq <;> exact h (by linear_combination -heq)

/-- Nondegeneracy `λ' λ̄'' - λ'' λ̄' ≠ 0` holds everywhere on `unitCircle` for `pt : WCoordM0`. -/
theorem nondeggg_on_unitCircle (pt : WCoordM0) {z : ℂ} (hz : z ∈ unitCircle) :
    evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) z *
        evalCircle (derivCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint))) z -
      evalCircle (derivCircle (derivCircle (wCoordLambda pt.toWCoordPoint))) z *
        evalCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) z ≠ 0 :=
  (nondeggg_iff_deriv_sigma_ne_zero pt hz).mpr (by
    simpa [wCoordSigma_def] using condT4_iff.mp (isInM0_iff.mp pt.isInM0).2.2.2.1 z hz)

/-- Non-vanishing of `du_p / dp = w(p) σ'(p)` along `unitCircle`. -/
theorem evalCircle_derivCircle_continuousUCircle_ne_zero (pt : WCoordM0) {z : ℂ}
    (hz : z ∈ unitCircle) : evalCircle (derivCircle (continuousUCircle pt)) z ≠ 0 := by
  rw [derivCircle_continuousUCircle, evalCircle_mul]
  exact mul_ne_zero
    (by
      simpa [todaW_wCoordToManifold] using
        (condT3_iff.mp (isInM0_iff.mp pt.isInM0).2.2.1).2.1 z hz)
    (by simpa [wCoordSigma_def] using condT4_iff.mp (isInM0_iff.mp pt.isInM0).2.2.2.1 z hz)

/-- Generic nondegeneracy condition that all interior critical points of `λ` and `λ̄` are simple. -/
def SimpleCritPts (pt : WCoordM0) : Prop :=
  (∀ z ∈ lambdaCritSet pt, deriv (deriv (evalLambda pt)) z ≠ 0) ∧
    (∀ z ∈ barLambdaCritSet pt, deriv (deriv (evalBarLambda pt)) z ≠ 0)

@[simp] theorem simpleCritPts_iff {pt : WCoordM0} :
    SimpleCritPts pt ↔
      (∀ z ∈ lambdaCritSet pt, deriv (deriv (evalLambda pt)) z ≠ 0) ∧
        (∀ z ∈ barLambdaCritSet pt, deriv (deriv (evalBarLambda pt)) z ≠ 0) :=
  Iff.rfl

/-! ### §3.2 & §3.5 Generalized and standard eigenvectors of `𝒰` -/

private lemma derivLambda_add_bar (pt : WCoordM0) :
    derivCircle (wCoordLambda pt.toWCoordPoint) +
      derivCircle (wCoordBarLambda pt.toWCoordPoint) = derivCircle pt.w := by
  have hw := todaW_wCoordToManifold pt.toWCoordPoint
  rw [todaW_def, todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold] at hw
  rw [← map_add, hw]

/-- Exterior critical-point differential `du(z)` is a generalized eigenvector of `𝒰` with
eigenvalue `u(z) = -λ(z)`. -/
theorem duDiscrete_opU (pt : WCoordM0) {z : ℂ} (hz : z ∈ lambdaCritSet pt) (X : TodaWTangent) :
    duDiscrete pt z (mem_lambdaCritSet_iff.mp hz).1 (opU pt X) =
      critValU pt z * duDiscrete pt z (mem_lambdaCritSet_iff.mp hz).1 X := by
  have hz' := mem_lambdaCritSet_iff.mp hz
  simp only [duDiscrete_apply, critValU_apply]
  linear_combination -keyLemma_dLambda pt X z hz'.1 hz'.2

/-- Every exterior critical-point differential `du(z)` is metric-representable. -/
theorem duDiscrete_mem_representableCotangent (pt : WCoordM0) {z : ℂ}
    (hz : z ∈ lambdaCritSet pt) :
    duDiscrete pt z (mem_lambdaCritSet_iff.mp hz).1 ∈ representableCotangent pt :=
  mem_representableCotangent_iff.mpr
    ⟨duDiscreteRep pt z (lambdaCritSet_subset_one_lt_norm pt z hz),
      metricToCotangent_duDiscreteRep pt (lambdaCritSet_subset_one_lt_norm pt z hz)⟩

/-- Tangent representative of `du(z)` is a standard eigenvector of `𝒰` with eigenvalue `u(z)`. -/
theorem opU_duDiscreteRep (pt : WCoordM0) {z : ℂ} (hz : z ∈ lambdaCritSet pt) :
    opU pt (duDiscreteRep pt z (lambdaCritSet_subset_one_lt_norm pt z hz)) =
      critValU pt z • duDiscreteRep pt z (lambdaCritSet_subset_one_lt_norm pt z hz) := by
  apply metricToCotangent_injective pt; refine LinearMap.ext fun X ↦ ?_
  have hrep := metricToCotangent_duDiscreteRep pt (lambdaCritSet_subset_one_lt_norm pt z hz)
  rw [metricToCotangent_def, opU_symm, ← metricToCotangent_def, hrep, duDiscrete_opU pt hz X,
    map_smul, LinearMap.smul_apply, smul_eq_mul, hrep]

/-- Interior critical-point differential `dū(z)` is a generalized eigenvector of `𝒰` with
eigenvalue `ū(z) = λ̄(z)`. -/
theorem dBarUDiscrete_opU (pt : WCoordM0) {z : ℂ} (hz : z ∈ barLambdaCritSet pt)
    (X : TodaWTangent) :
    dBarUDiscrete pt z ⟨(mem_barLambdaCritSet_iff.mp hz).1, (mem_barLambdaCritSet_iff.mp hz).2.1⟩
        (opU pt X) =
      critValBarU pt z *
        dBarUDiscrete pt z
          ⟨(mem_barLambdaCritSet_iff.mp hz).1, (mem_barLambdaCritSet_iff.mp hz).2.1⟩ X := by
  have hz' := mem_barLambdaCritSet_iff.mp hz
  simp only [dBarUDiscrete_apply, critValBarU_apply]
  linear_combination keyLemma_dBarLambda pt X z ⟨hz'.1, hz'.2.1⟩ hz'.2.2

/-- Every interior critical-point differential `dū(z)` is metric-representable. -/
theorem dBarUDiscrete_mem_representableCotangent (pt : WCoordM0) {z : ℂ}
    (hz : z ∈ barLambdaCritSet pt) :
    dBarUDiscrete pt z ⟨(mem_barLambdaCritSet_iff.mp hz).1, (mem_barLambdaCritSet_iff.mp hz).2.1⟩ ∈
      representableCotangent pt :=
  mem_representableCotangent_iff.mpr
    ⟨dBarUDiscreteRep pt z
      ⟨(mem_barLambdaCritSet_iff.mp hz).1, (barLambdaCritSet_subset_norm_lt_one pt z hz).2⟩,
      metricToCotangent_dBarUDiscreteRep pt
        ⟨(mem_barLambdaCritSet_iff.mp hz).1, (barLambdaCritSet_subset_norm_lt_one pt z hz).2⟩⟩

/-- Tangent representative of `dū(z)` is a standard eigenvector of `𝒰` with eigenvalue `ū(z)`. -/
theorem opU_dBarUDiscreteRep (pt : WCoordM0) {z : ℂ} (hz : z ∈ barLambdaCritSet pt) :
    opU pt (dBarUDiscreteRep pt z
        ⟨(mem_barLambdaCritSet_iff.mp hz).1, (barLambdaCritSet_subset_norm_lt_one pt z hz).2⟩) =
      critValBarU pt z • dBarUDiscreteRep pt z
        ⟨(mem_barLambdaCritSet_iff.mp hz).1, (barLambdaCritSet_subset_norm_lt_one pt z hz).2⟩ := by
  apply metricToCotangent_injective pt; refine LinearMap.ext fun X ↦ ?_
  have hrep := metricToCotangent_dBarUDiscreteRep pt
    ⟨(mem_barLambdaCritSet_iff.mp hz).1, (barLambdaCritSet_subset_norm_lt_one pt z hz).2⟩
  rw [metricToCotangent_def, opU_symm, ← metricToCotangent_def, hrep, dBarUDiscrete_opU pt hz X,
    map_smul, LinearMap.smul_apply, smul_eq_mul, hrep]

/-- Criticality of `λ_{σ(p)}(z)` at `z = p ∈ unitCircle`. -/
theorem evalCircle_derivCircle_lambdaSigma_crit (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle) :
    evalCircle (derivCircle (lambdaSigma pt (evalCircle (wCoordSigma pt) p))) p = 0 := by
  have hw0 := derivW_nonvanishing pt
  have hlam : evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) p +
      evalCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) p =
      evalCircle (derivCircle pt.w) p := by
    simpa [evalCircle_add] using congrArg (fun f ↦ evalCircle f p) (derivLambda_add_bar pt)
  have hsig : evalCircle (wCoordSigma pt) p * evalCircle (derivCircle pt.w) p =
      evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) p := by
    rw [wCoordSigma_def, todaSigma_def, todaLambda_wCoordToManifold, todaW_wCoordToManifold,
      evalCircle_divCircle _ hw0 hp]
    exact div_mul_cancel₀ _ (isNonvanishingOnCircle_iff.mp hw0 p hp)
  have hblam := eq_sub_of_add_eq' hlam
  rw [lambdaSigma_def, map_add, derivCircle.map_smul, derivCircle.map_smul, evalCircle_add,
    evalCircle_smul, evalCircle_smul, hblam, ← hsig]; ring

/-- Continuous canonical-coordinate differential `du_p` is a generalized eigenvector of `𝒰` with
eigenvalue `u_p`. -/
theorem dCanonicalCoord_opU (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle) (X : TodaWTangent) :
    dCanonicalCoord pt p hp (opU pt X) = continuousU pt p * dCanonicalCoord pt p hp X := by
  have hk := keyLemma_circle pt (evalCircle (wCoordSigma pt) p) X hp
  rw [evalCircle_derivCircle_lambdaSigma_crit pt hp, mul_zero, zero_mul, zero_mul, add_zero,
    sub_eq_zero] at hk
  simpa [dCanonicalCoord_def, continuousU_apply] using hk

/-! ### §3.2 & §3.5 Canonical coordinate map `Ψ`, `dslope` helpers, and inverse `Ψ⁻¹` -/

/-- Target space `ℋ(S¹) ⊕ ℂ^n ⊕ ℂ^{n̄}` of the canonical coordinate representation `Ψ`. -/
abbrev PsiCodomain (pt : WCoordM0) : Type :=
  HolomorphicCircle × (lambdaCritSet pt → ℂ) × (barLambdaCritSet pt → ℂ)

private def psiFstMap (pt : WCoordM0) : TodaWTangent →ₗ[ℂ] HolomorphicCircle where
  toFun X := (wCoordSigma pt - 1) * X.1 + projGe 1 X.1 +
    algebraMap ℂ HolomorphicCircle X.2.1 + (Complex.exp pt.u * X.2.2) • coordZInv
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add, add_smul]; abel
  map_smul' _ _ := evalCircle_ext fun _ hz ↦ by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul,
      evalCircle_add, evalCircle_mul, evalCircle_smul, evalCircle_algebraMap _ hz]; ring

/-- Canonical coordinate representation `Ψ : T_{λ̂} M →ₗ[ℂ] ℋ(S¹) ⊕ ℂ^n ⊕ ℂ^{n̄}`. -/
def canonicalPsi (pt : WCoordM0) : TodaWTangent →ₗ[ℂ] PsiCodomain pt where
  toFun X :=
    (psiFstMap pt X, fun z ↦ duDiscrete pt z.1 (mem_lambdaCritSet_iff.mp z.2).1 X,
      fun z ↦ dBarUDiscrete pt z.1
        ⟨(mem_barLambdaCritSet_iff.mp z.2).1, (mem_barLambdaCritSet_iff.mp z.2).2.1⟩ X)
  map_add' X Y := Prod.ext (map_add (psiFstMap pt) X Y)
    (Prod.ext (funext fun _ ↦ map_add _ X Y) (funext fun _ ↦ map_add _ X Y))
  map_smul' c X := Prod.ext (map_smul (psiFstMap pt) c X)
    (Prod.ext (funext fun _ ↦ map_smul _ c X) (funext fun _ ↦ map_smul _ c X))

@[simp] theorem canonicalPsi_fst (pt : WCoordM0) (X : TodaWTangent) :
    (canonicalPsi pt X).1 = (wCoordSigma pt - 1) * X.1 + projGe 1 X.1 +
      algebraMap ℂ HolomorphicCircle X.2.1 + (Complex.exp pt.u * X.2.2) • coordZInv := (rfl)

@[simp] theorem canonicalPsi_snd_fst (pt : WCoordM0) (X : TodaWTangent) (z : lambdaCritSet pt) :
    (canonicalPsi pt X).2.1 z = duDiscrete pt z.1 (mem_lambdaCritSet_iff.mp z.2).1 X := (rfl)

@[simp] theorem canonicalPsi_snd_snd (pt : WCoordM0) (X : TodaWTangent)
    (z : barLambdaCritSet pt) :
    (canonicalPsi pt X).2.2 z = dBarUDiscrete pt z.1
      ⟨(mem_barLambdaCritSet_iff.mp z.2).1, (mem_barLambdaCritSet_iff.mp z.2).2.1⟩ X := (rfl)

/-- Pointwise evaluation of `(canonicalPsi pt X).1` on `unitCircle` recovers `du_p(X)`. -/
theorem evalCircle_canonicalPsi_fst (pt : WCoordM0) (X : TodaWTangent) {p : ℂ}
    (hp : p ∈ unitCircle) :
    evalCircle (canonicalPsi pt X).1 p = dCanonicalCoord pt p hp X := by
  rw [canonicalPsi_fst, dCanonicalCoord_apply]
  simp only [evalCircle_add, evalCircle_mul, evalCircle_sub, evalCircle_one hp,
    evalCircle_algebraMap _ hp, evalCircle_smul, evalCircle_coordZInv hp, div_eq_mul_inv]; ring

private lemma derivLambda_nonvanishing (pt : WCoordM0) :
    IsNonvanishingOnCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) :=
  isNonvanishingOnCircle_iff.mpr fun z hz ↦ by
    simpa [todaLambda_wCoordToManifold] using
      (condT5_iff.mp (isInM0_iff.mp pt.isInM0).2.2.2.2 z hz).1

private lemma derivBarLambda_nonvanishing (pt : WCoordM0) :
    IsNonvanishingOnCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) :=
  isNonvanishingOnCircle_iff.mpr fun z hz ↦ by
    simpa [todaBarLambda_wCoordToManifold] using
      (condT5_iff.mp (isInM0_iff.mp pt.isInM0).2.2.2.2 z hz).2

private lemma derivLambda_mul_derivBarLambda_nonvanishing (pt : WCoordM0) :
    IsNonvanishingOnCircle (derivCircle (wCoordLambda pt.toWCoordPoint) *
      derivCircle (wCoordBarLambda pt.toWCoordPoint)) :=
  isNonvanishingOnCircle_iff.mpr fun z hz ↦ by
    rw [evalCircle_mul]
    exact mul_ne_zero (isNonvanishingOnCircle_iff.mp (derivLambda_nonvanishing pt) z hz)
      (isNonvanishingOnCircle_iff.mp (derivBarLambda_nonvanishing pt) z hz)

private lemma derivCircle_w_mul_canonicalPsi_fst (pt : WCoordM0) (X : TodaWTangent) :
    derivCircle pt.w * (canonicalPsi pt X).1 =
      derivCircle (wCoordLambda pt.toWCoordPoint) * ((pairToWTangentEquiv pt.u).symm X).2.1 -
        derivCircle (wCoordBarLambda pt.toWCoordPoint) *
          ((pairToWTangentEquiv pt.u).symm X).1.1 := by
  have hdw := derivLambda_add_bar pt
  have hsig : (derivCircle (wCoordLambda pt.toWCoordPoint) +
      derivCircle (wCoordBarLambda pt.toWCoordPoint)) * wCoordSigma pt =
      derivCircle (wCoordLambda pt.toWCoordPoint) := by
    rw [hdw, wCoordSigma_def, todaSigma_def, todaLambda_wCoordToManifold, todaW_wCoordToManifold]
    exact mul_divCircle_cancel _ (derivW_nonvanishing pt)
  have hxm : ((pairToWTangentEquiv pt.u).symm X).1.1 =
      X.1 - ((pairToWTangentEquiv pt.u).symm X).2.1 := by
    have h := projGe_add_projLe_sub_one 1 X.1; simp only [sub_self] at h
    rw [pairToWTangentEquiv_symm_fst, pairToWTangentEquiv_symm_snd]; linear_combination h
  have hpsi : (canonicalPsi pt X).1 =
      (wCoordSigma pt - 1) * X.1 + ((pairToWTangentEquiv pt.u).symm X).2.1 := by
    rw [canonicalPsi_fst, pairToWTangentEquiv_symm_snd]; abel
  rw [hpsi, hxm, ← hdw]; linear_combination X.1 * hsig

private lemma ofFunCircle_mem_holomorphicD0 {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ closedUnitDisc) :
    ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc) ∈ holomorphicD0Submodule := by
  have h := (holomorphicD0AlgEquiv (holomorphicGerms.ofFun φ hφ)).2
  simpa [holomorphicD0AlgEquiv_apply_coe, holomorphicGerms.restrict_ofFun, ofFunCircle_def] using h

private lemma exists_ofFunCircle_of_mem_D0 {g : HolomorphicCircle}
    (hg : g ∈ holomorphicD0Submodule) :
    ∃ (φ : ℂ → ℂ) (hφ : AnalyticOnNhd ℂ φ closedUnitDisc),
      g = ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc) := by
  obtain ⟨φ, hφ, heq⟩ := holomorphicGerms.exists_ofFun_eq (holomorphicD0AlgEquiv.symm ⟨g, hg⟩)
  refine ⟨φ, hφ, ?_⟩
  have h := congrArg Subtype.val (holomorphicD0AlgEquiv.apply_symm_apply ⟨g, hg⟩)
  rw [← heq, holomorphicD0AlgEquiv_apply_coe, holomorphicGerms.restrict_ofFun,
    ← ofFunCircle_def] at h
  exact h.symm

private lemma ofFunCircle_dslope_zero {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ closedUnitDisc) :
    ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc) =
      algebraMap ℂ HolomorphicCircle (φ 0) +
        coordZ * ofFunCircle (dslope φ 0) ((hφ.dslope 0).mono unitCircle_subset_closedUnitDisc) :=
  evalCircle_ext fun z hz ↦ by
    simp only [evalCircle_ofFunCircle _ _ hz, evalCircle_add, evalCircle_algebraMap _ hz,
      evalCircle_mul, evalCircle_coordZ hz]
    have h := sub_smul_dslope φ 0 z; simp only [sub_zero, smul_eq_mul] at h
    linear_combination -h

private lemma laurentCoeff_zero_ofFunCircle {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ closedUnitDisc) :
    laurentCoeff 0 (ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc)) = φ 0 := by
  rw [ofFunCircle_dslope_zero hφ, map_add, laurentCoeff_algebraMap, ite_eq_left rfl,
    laurentCoeff_coordZ_mul, zero_sub,
    (mem_holomorphicD0Submodule_iff.mp (ofFunCircle_mem_holomorphicD0 (hφ.dslope 0))) (-1)
      (by omega), add_zero]

private lemma laurentCoeff_one_ofFunCircle {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ closedUnitDisc) :
    laurentCoeff 1 (ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc)) = deriv φ 0 := by
  rw [ofFunCircle_dslope_zero hφ, map_add, laurentCoeff_algebraMap, ite_eq_right one_ne_zero,
    zero_add, laurentCoeff_coordZ_mul, sub_self, laurentCoeff_zero_ofFunCircle (hφ.dslope 0),
    dslope_same]

private lemma laurentPosPart_ball (f : HolomorphicCircle) :
    ∃ R : ℝ, 1 < R ∧ AnalyticOnNhd ℂ (laurentPosPart (fun n ↦ laurentCoeff n f) 0) (ball 0 R) := by
  obtain ⟨_, R, _, _, _, _, hR1, _, hser⟩ := exists_annulus_hasLaurentSeries f
  refine ⟨R, hR1, hser.analyticOnNhd_laurentPosPart.mono fun z hz ↦ ?_⟩
  rw [mem_eball, edist_dist, dist_zero_right]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr (mem_ball_zero_iff.mp hz)

private lemma evalPoleD0_eq_inv_mul_ofFunCircle (f : poleD0Submodule) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ closedUnitDisc)
    (heq : coordZ * f.1 = ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc))
    {z : ℂ} (hz : z ≠ 0 ∧ ‖z‖ ≤ 1) : evalPoleD0 z hz f = z⁻¹ * φ z := by
  obtain ⟨_, R, _, _, _, _, hR1, _, hser⟩ := exists_annulus_hasLaurentSeries (coordZ * f.1)
  have hP : AnalyticOnNhd ℂ (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f.1)) 0)
      closedUnitDisc := hser.analyticOnNhd_laurentPosPart.mono fun w hw ↦ by
    rw [mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr
      ((mem_closedUnitDisc_iff.mp hw).trans_lt hR1)
  have hPeq : ofFunCircle (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f.1)) 0)
      (hP.mono unitCircle_subset_closedUnitDisc) = coordZ * f.1 := laurentCoeff_ext fun k ↦ by
    rw [laurentCoeff_ofFunCircle,
      hser.hasFPowerSeriesOnBall_laurentPosPart.hasLaurentSeriesOnAnnulus.circleLaurentCoeff_eq
        zero_lt_one ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr hR1) k]
    by_cases hk : 0 ≤ k
    · simp [hk, coeff_laurentPosPowerSeries, Int.toNat_of_nonneg hk]
    · simp [hk, (mem_holomorphicD0Submodule_iff.mp
        (mem_poleD0Submodule_iff_coordZ_mul.mp f.2)) k (by omega)]
  have hgerm :
      holomorphicGerms.ofFun (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f.1)) 0) hP =
        holomorphicGerms.ofFun φ hφ := holomorphicD0AlgEquiv.injective (Subtype.ext (by
    rw [holomorphicD0AlgEquiv_apply_coe, holomorphicD0AlgEquiv_apply_coe,
      holomorphicGerms.restrict_ofFun, holomorphicGerms.restrict_ofFun, ← ofFunCircle_def,
      ← ofFunCircle_def, hPeq, heq]))
  have hev := congrArg (holomorphicGerms.eval z (mem_closedUnitDisc_iff.mpr hz.2)) hgerm
  simp only [holomorphicGerms.eval_ofFun] at hev
  rw [evalPoleD0_apply, evalPoleD0Fun_def, hev]

private lemma evalHolomorphicDInfty_eq_ofFunCircle (f : holomorphicDInftySubmodule) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ closedUnitDisc)
    (heq : invCompCircle f.1 = ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc))
    {z : ℂ} (hz : 1 ≤ ‖z‖) : evalHolomorphicDInfty z hz f = φ z⁻¹ := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hzi : z⁻¹ ≠ 0 ∧ ‖z⁻¹‖ ≤ 1 :=
    ⟨inv_ne_zero hz0, by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz⟩
  have hcz : coordZ * invCompCircle f.1 = ofFunCircle (fun w ↦ w * φ w)
      ((analyticOnNhd_id.mul hφ).mono unitCircle_subset_closedUnitDisc) :=
    evalCircle_ext fun w hw ↦ by
      rw [evalCircle_mul, evalCircle_coordZ hw, heq, evalCircle_ofFunCircle _ _ hw,
        evalCircle_ofFunCircle _ _ hw]
  rw [evalHolomorphicDInfty_apply, evalSimplePoleDInftyFun_def, ← evalPoleD0_apply z⁻¹ hzi,
    evalPoleD0_eq_inv_mul_ofFunCircle _ (analyticOnNhd_id.mul hφ) hcz hzi,
    inv_mul_cancel_left₀ (inv_ne_zero hz0)]

private lemma analyticOnNhd_deriv_of {s : Set ℂ} {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ s) :
    AnalyticOnNhd ℂ (deriv φ) s := by
  have ho := isOpen_analyticAt ℂ φ
  have hd : DifferentiableOn ℂ φ {z : ℂ | AnalyticAt ℂ φ z} :=
    fun _ hz ↦ hz.differentiableAt.differentiableWithinAt
  exact ((hd.deriv ho).analyticOnNhd ho).mono hφ

private lemma exists_hol_derivLambda (pt : WCoordM0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G closedUnitDisc ∧ G 0 = 1 ∧
      (∀ z : ℂ, 1 ≤ ‖z‖ → deriv (evalLambda pt) z = G z⁻¹) ∧
      (∀ z ∈ lambdaCritSet pt,
        G z⁻¹ = 0 ∧ deriv G z⁻¹ = -z ^ 2 * deriv (deriv (evalLambda pt)) z) := by
  let f := invCompCircle (wCoordLambda pt.toWCoordPoint)
  obtain ⟨R, hR1, hH⟩ := laurentPosPart_ball (coordZ * f)
  let H := laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f)) 0
  let G : ℂ → ℂ := fun w ↦ H w - w * deriv H w
  have hG_ball : AnalyticOnNhd ℂ G (ball 0 R) :=
    hH.sub (analyticOnNhd_id.mul (analyticOnNhd_deriv_of hH))
  have heq : ∀ z : ℂ, z ≠ 0 → z⁻¹ ∈ ball (0 : ℂ) R → deriv (evalLambda pt) z = G z⁻¹ := by
    intro z hz0 hzb
    have hfun : evalLambda pt = fun ζ ↦ ζ * H ζ⁻¹ := funext fun ζ ↦ by
      rw [evalLambda_def, evalSimplePoleDInftyFun_def, evalPoleD0Fun_def, inv_inv]
    have hprod : HasDerivAt (fun ζ : ℂ ↦ ζ * H ζ⁻¹)
        (1 * H z⁻¹ + z * (deriv H z⁻¹ * -(z ^ 2)⁻¹)) z :=
      (hasDerivAt_id z).mul (HasDerivAt.comp z (hH z⁻¹ hzb).differentiableAt.hasDerivAt
        (hasDerivAt_inv hz0))
    rw [hfun, hprod.deriv]; dsimp [G]; field_simp [hz0]; ring
  refine ⟨G, hG_ball.mono (closedUnitDisc_def ▸ closedBall_subset_ball hR1),
    by simp [G, H, laurentPosPart_at_center, f, wCoordLambda_def], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
    exact heq z hz0 (mem_ball_zero_iff.mpr (by
      rw [norm_inv]; exact (inv_le_one_of_one_le₀ hz).trans_lt hR1))
  · have hz1 := lambdaCritSet_subset_one_lt_norm pt z hz
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz1
    have hzb : z⁻¹ ∈ ball (0 : ℂ) R :=
      mem_ball_zero_iff.mpr (by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hz1).trans hR1)
    have hev : deriv (evalLambda pt) =ᶠ[𝓝 z] fun ζ ↦ G ζ⁻¹ := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz1] with ζ hζ
      exact heq ζ (by rintro rfl; norm_num at hζ) (mem_ball_zero_iff.mpr (by
        rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hζ).trans hR1))
    have hd : HasDerivAt (fun ζ : ℂ ↦ G ζ⁻¹) (deriv G z⁻¹ * -(z ^ 2)⁻¹) z :=
      HasDerivAt.comp z (hG_ball z⁻¹ hzb).differentiableAt.hasDerivAt (hasDerivAt_inv hz0)
    refine ⟨by rw [← heq z hz0 hzb, (mem_lambdaCritSet_iff.mp hz).2], ?_⟩
    rw [hev.deriv_eq, hd.deriv]; field_simp [hz0]

private lemma exists_hol_sq_derivBarLambda (pt : WCoordM0) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F closedUnitDisc ∧ F 0 = -Complex.exp pt.u ∧ deriv F 0 = 0 ∧
      (∀ z ∈ closedUnitDisc \ {0}, z ^ 2 * deriv (evalBarLambda pt) z = F z) ∧
      (∀ z ∈ barLambdaCritSet pt,
        F z = 0 ∧ deriv F z = z ^ 2 * deriv (deriv (evalBarLambda pt)) z) := by
  let f := wCoordBarLambda pt.toWCoordPoint
  obtain ⟨R, hR1, hH⟩ := laurentPosPart_ball (coordZ * f)
  let H := laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f)) 0
  let F : ℂ → ℂ := fun z ↦ -H z + z * deriv H z
  have hF_ball : AnalyticOnNhd ℂ F (ball 0 R) :=
    hH.neg.add (analyticOnNhd_id.mul (analyticOnNhd_deriv_of hH))
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (zero_lt_one.trans hR1)
  have hdF0 : deriv F 0 = 0 := by
    have hd : HasDerivAt F (-deriv H 0 + (1 * deriv H 0 + 0 * deriv (deriv H) 0)) 0 :=
      (hH 0 h0R).differentiableAt.hasDerivAt.neg.add
        ((hasDerivAt_id 0).mul ((analyticOnNhd_deriv_of hH) 0 h0R).differentiableAt.hasDerivAt)
    rw [hd.deriv]; ring
  have heq : ∀ z : ℂ, z ≠ 0 → z ∈ ball (0 : ℂ) R → z ^ 2 * deriv (evalBarLambda pt) z = F z := by
    intro z hz0 hzb
    have hev : evalBarLambda pt = fun ζ ↦ ζ⁻¹ * H ζ := funext fun ζ ↦ by
      rw [evalBarLambda_def, evalPoleD0Fun_def]
    have hprod : HasDerivAt (fun ζ ↦ ζ⁻¹ * H ζ) ((-(z ^ 2)⁻¹) * H z + z⁻¹ * deriv H z) z :=
      (hasDerivAt_inv hz0).mul (hH z hzb).differentiableAt.hasDerivAt
    rw [hev, hprod.deriv]; dsimp [F]; field_simp [hz0]
  refine ⟨F, hF_ball.mono (closedUnitDisc_def ▸ closedBall_subset_ball hR1),
    by simp [F, H, laurentPosPart_at_center, f], hdF0,
    fun z ⟨hzD, hz0⟩ ↦ heq z hz0 ((closedUnitDisc_def ▸ closedBall_subset_ball hR1) hzD),
    fun z hz ↦ ?_⟩
  have hz' := mem_barLambdaCritSet_iff.mp hz
  have hz1 := (barLambdaCritSet_subset_norm_lt_one pt z hz).2
  have hev : F =ᶠ[𝓝 z] fun ζ ↦ ζ ^ 2 * deriv (evalBarLambda pt) ζ := by
    filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨mem_ball_zero_iff.mpr hz1, hz'.1⟩]
      with ζ ⟨hζ1, hζ0⟩
    exact (heq ζ hζ0 (ball_subset_ball hR1.le hζ1)).symm
  have hd : HasDerivAt (fun ζ : ℂ ↦ ζ ^ 2 * deriv (evalBarLambda pt) ζ)
      ((2 : ℂ) * z ^ 1 * deriv (evalBarLambda pt) z +
        z ^ 2 * deriv (deriv (evalBarLambda pt)) z) z :=
    (by simpa using hasDerivAt_pow 2 z : HasDerivAt (fun ζ : ℂ ↦ ζ ^ 2) _ z).mul
      (analyticOnNhd_deriv_of (analyticOnNhd_evalBarLambda pt) z
        ⟨mem_closedUnitDisc_iff.mpr hz'.2.1, hz'.1⟩).differentiableAt.hasDerivAt
  refine ⟨by rw [← heq z hz'.1 (mem_ball_zero_iff.mpr (hz1.trans hR1)), hz'.2.2, mul_zero], ?_⟩
  rw [hev.deriv_eq, hd.deriv, hz'.2.2]; ring

private def muY (pt : WCoordM0) (Y : PsiCodomain pt) : HolomorphicCircle :=
  (∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
    (-(i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
      Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩) •
      (coordZ * ratDivZSub i.1
        (lambdaCritSet_subset_one_lt_norm pt i.1
          ((finite_lambdaCritSet pt).mem_toFinset.mp i.2)).ne')) +
  (∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
    ((j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
      Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩) •
      (coordZ * ratDivZSub j.1
        (barLambdaCritSet_subset_norm_lt_one pt j.1
          ((finite_barLambdaCritSet pt).mem_toFinset.mp j.2)).2.ne))

private def psiQ (pt : WCoordM0) (Y : PsiCodomain pt) : HolomorphicCircle :=
  divCircle (derivCircle pt.w * Y.1)
    (derivCircle (wCoordLambda pt.toWCoordPoint) * derivCircle (wCoordBarLambda pt.toWCoordPoint))

private def psiInvFst (pt : WCoordM0) (Y : PsiCodomain pt) : HolomorphicCircle :=
  -derivCircle (wCoordLambda pt.toWCoordPoint) * (-muY pt Y + projLe 0 (psiQ pt Y))

private def psiInvSnd (pt : WCoordM0) (Y : PsiCodomain pt) : HolomorphicCircle :=
  derivCircle (wCoordBarLambda pt.toWCoordPoint) * (muY pt Y + projGe 1 (psiQ pt Y))

private lemma ofFunCircle_invComp_mem_DInfty {g : HolomorphicCircle} {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ closedUnitDisc)
    (hinv : invCompCircle g = ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc)) :
    g ∈ holomorphicDInftySubmodule :=
  mem_holomorphicDInftySubmodule_iff.mpr fun k hk ↦ by
    rw [show k = -(-k) by omega, ← laurentCoeff_invCompCircle, hinv]
    exact (mem_holomorphicD0Submodule_iff.mp (ofFunCircle_mem_holomorphicD0 hφ)) (-k) (by omega)

private lemma deriv_F_mul_rat_zero {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F closedUnitDisc)
    {u z₀ : ℂ} (hF0 : F 0 = -Complex.exp u) (hdF0 : deriv F 0 = 0) (hz₀ : z₀ ≠ 0) :
    deriv (fun p : ℂ ↦ F p * (z₀ / (p - z₀))) 0 = Complex.exp u / z₀ := by
  have hdiv :
      HasDerivAt (fun p : ℂ ↦ z₀ / (p - z₀)) ((0 * (0 - z₀) - z₀ * 1) / (0 - z₀) ^ 2) 0 :=
    (hasDerivAt_const (0 : ℂ) z₀).fun_div ((hasDerivAt_id 0).sub_const z₀) (by simp [hz₀])
  have hd := (hF 0 (mem_closedUnitDisc_iff.mpr (by simp))).differentiableAt.hasDerivAt.fun_mul
    hdiv
  rw [hd.deriv, hdF0, hF0]; field_simp [hz₀]; ring

private lemma lam'_mul_ratLambda (pt : WCoordM0) {i : ℂ} (hi : i ∈ lambdaCritSet pt) :
    let g := derivCircle (wCoordLambda pt.toWCoordPoint) *
      (coordZ * ratDivZSub i (lambdaCritSet_subset_one_lt_norm pt i hi).ne')
    ∃ hg : g ∈ holomorphicDInftySubmodule, ∀ k (hk : k ∈ lambdaCritSet pt),
      evalHolomorphicDInfty k (mem_lambdaCritSet_iff.mp hk).1 ⟨g, hg⟩ =
        if k = i then i ^ 2 * deriv (deriv (evalLambda pt)) i else 0 := by
  obtain ⟨G, hG, _, hG_eq, hG_crit⟩ := exists_hol_derivLambda pt
  have hi1 := lambdaCritSet_subset_one_lt_norm pt i hi
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi1
  let φ : ℂ → ℂ := fun w ↦ -dslope G i⁻¹ w
  have hφ : AnalyticOnNhd ℂ φ closedUnitDisc := (hG.dslope i⁻¹).neg
  have hinv : invCompCircle (derivCircle (wCoordLambda pt.toWCoordPoint) *
        (coordZ * ratDivZSub i hi1.ne')) =
      ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc) :=
    evalCircle_ext fun w hw ↦ by
      have hw0 := ne_zero_of_mem_unitCircle hw
      have hwi : w ≠ i⁻¹ := fun h ↦ hi1.ne' (by
        have := congrArg norm h; rw [mem_unitCircle_iff.mp hw, norm_inv] at this
        simpa using inv_eq_one.mp this.symm)
      rw [evalCircle_invCompCircle _ hw, evalCircle_mul, evalCircle_mul,
        evalCircle_coordZ (inv_mem_unitCircle_iff.mpr hw),
        evalCircle_ratDivZSub _ _ (inv_mem_unitCircle_iff.mpr hw),
        ← deriv_evalLambda_eq_evalCircle pt (inv_mem_unitCircle_iff.mpr hw),
        hG_eq w⁻¹ (by simp [mem_unitCircle_iff.mp hw]), inv_inv, evalCircle_ofFunCircle _ _ hw]
      dsimp only [φ]; rw [dslope_of_ne _ hwi, slope_def_field, (hG_crit i hi).1, sub_zero]
      have hwi' : w⁻¹ - i ≠ 0 := fun h ↦ hwi (by rw [← sub_eq_zero.mp h, inv_inv])
      have hwi1 : 1 - w * i ≠ 0 := fun h ↦ hwi' (mul_left_cancel₀ hw0 (by
        rw [mul_sub, mul_inv_cancel₀ hw0, mul_zero]; exact h))
      have hsub1 : w⁻¹ - i = (1 - w * i) / w := by field_simp [hw0]
      have hsub2 : w - i⁻¹ = -(1 - w * i) / i := by field_simp [hi0]; ring
      rw [hsub1, hsub2]
      field_simp [hw0, hi0, hwi1]
  have hg := ofFunCircle_invComp_mem_DInfty hφ hinv
  refine ⟨hg, fun k hk ↦ ?_⟩
  rw [evalHolomorphicDInfty_eq_ofFunCircle ⟨_, hg⟩ hφ hinv (mem_lambdaCritSet_iff.mp hk).1]
  dsimp only [φ]
  by_cases hki : k = i
  · subst hki; rw [ite_eq_left rfl, dslope_same, (hG_crit k hk).2]; ring
  · rw [ite_eq_right hki, dslope_of_ne _ (inv_injective.ne hki), slope_def_field,
      (hG_crit k hk).1, (hG_crit i hi).1, sub_self, zero_div, neg_zero]

private lemma lam'_mul_ratBarLambda (pt : WCoordM0) {j : ℂ} (hj : j ∈ barLambdaCritSet pt) :
    let g := derivCircle (wCoordLambda pt.toWCoordPoint) *
      (coordZ * ratDivZSub j (barLambdaCritSet_subset_norm_lt_one pt j hj).2.ne)
    ∃ hg : g ∈ holomorphicDInftySubmodule, ∀ k (hk : k ∈ lambdaCritSet pt),
      evalHolomorphicDInfty k (mem_lambdaCritSet_iff.mp hk).1 ⟨g, hg⟩ = 0 := by
  obtain ⟨G, hG, _, hG_eq, hG_crit⟩ := exists_hol_derivLambda pt
  have hj1 := (barLambdaCritSet_subset_norm_lt_one pt j hj).2
  let φ : ℂ → ℂ := fun w ↦ G w * (j / (1 - j * w))
  have hφ : AnalyticOnNhd ℂ φ closedUnitDisc :=
    hG.mul (analyticOnNhd_const.div (analyticOnNhd_const.sub (analyticOnNhd_const.mul
      analyticOnNhd_id)) fun w hw ↦ sub_ne_zero.mpr fun h ↦ by
        have h1 : ‖j * w‖ ≤ ‖j‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg j) (mem_closedUnitDisc_iff.mp hw)
        rw [← h, norm_one] at h1; linarith)
  have hinv : invCompCircle (derivCircle (wCoordLambda pt.toWCoordPoint) *
        (coordZ * ratDivZSub j hj1.ne)) =
      ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc) :=
    evalCircle_ext fun w hw ↦ by
      have hden1 : w⁻¹ - j ≠ 0 := sub_ne_zero.mpr fun h ↦ hj1.ne (by
        rw [← h, norm_inv, mem_unitCircle_iff.mp hw, inv_one])
      have hden2 : 1 - j * w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have h1 : ‖j * w‖ = 1 := by rw [← h, norm_one]
        rw [norm_mul, mem_unitCircle_iff.mp hw, mul_one] at h1; linarith
      rw [evalCircle_invCompCircle _ hw, evalCircle_mul, evalCircle_mul,
        evalCircle_coordZ (inv_mem_unitCircle_iff.mpr hw),
        evalCircle_ratDivZSub _ _ (inv_mem_unitCircle_iff.mpr hw),
        ← deriv_evalLambda_eq_evalCircle pt (inv_mem_unitCircle_iff.mpr hw),
        hG_eq w⁻¹ (by simp [mem_unitCircle_iff.mp hw]), inv_inv, evalCircle_ofFunCircle _ _ hw]
      dsimp only [φ]; field_simp [ne_zero_of_mem_unitCircle hw, hden1, hden2]
  have hg := ofFunCircle_invComp_mem_DInfty hφ hinv
  refine ⟨hg, fun k hk ↦ ?_⟩
  rw [evalHolomorphicDInfty_eq_ofFunCircle ⟨_, hg⟩ hφ hinv (mem_lambdaCritSet_iff.mp hk).1]
  dsimp only [φ]; rw [(hG_crit k hk).1, zero_mul]

private lemma blam'_mul_ratLambda (pt : WCoordM0) {i : ℂ} (hi : i ∈ lambdaCritSet pt) :
    let g := derivCircle (wCoordBarLambda pt.toWCoordPoint) *
      (coordZ * ratDivZSub i (lambdaCritSet_subset_one_lt_norm pt i hi).ne')
    ∃ hg : g ∈ poleD0Submodule,
      (∀ k (hk : k ∈ barLambdaCritSet pt),
        evalPoleD0 k ⟨(mem_barLambdaCritSet_iff.mp hk).1, (mem_barLambdaCritSet_iff.mp hk).2.1⟩
          ⟨g, hg⟩ = 0) ∧
      laurentCoeff (-1) g = Complex.exp pt.u ∧ laurentCoeff 0 g = Complex.exp pt.u / i := by
  obtain ⟨F, hF, hF0, hdF0, hF_eq, hF_crit⟩ := exists_hol_sq_derivBarLambda pt
  have hi1 := lambdaCritSet_subset_one_lt_norm pt i hi
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi1
  let φ : ℂ → ℂ := fun p ↦ F p * (i / (p - i))
  have hφ : AnalyticOnNhd ℂ φ closedUnitDisc :=
    hF.mul (analyticOnNhd_const.div (analyticOnNhd_id.sub analyticOnNhd_const) fun p hp ↦
      sub_ne_zero.mpr fun h ↦ by have := mem_closedUnitDisc_iff.mp hp; rw [h] at this; linarith)
  have hcz : coordZ * (derivCircle (wCoordBarLambda pt.toWCoordPoint) *
        (coordZ * ratDivZSub i hi1.ne')) =
      ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc) :=
    evalCircle_ext fun p hp ↦ by
      rw [evalCircle_mul, evalCircle_mul, evalCircle_mul, evalCircle_coordZ hp,
        evalCircle_ratDivZSub _ _ hp, ← deriv_evalBarLambda_eq_evalCircle pt hp,
        evalCircle_ofFunCircle _ _ hp]
      dsimp only [φ]
      rw [← hF_eq p ⟨unitCircle_subset_closedUnitDisc hp, ne_zero_of_mem_unitCircle hp⟩]; ring
  have hg : derivCircle (wCoordBarLambda pt.toWCoordPoint) *
      (coordZ * ratDivZSub i hi1.ne') ∈ poleD0Submodule := by
    rw [mem_poleD0Submodule_iff_coordZ_mul, hcz]; exact ofFunCircle_mem_holomorphicD0 hφ
  refine ⟨hg, fun k hk ↦ ?_, ?_, ?_⟩
  · rw [evalPoleD0_eq_inv_mul_ofFunCircle ⟨_, hg⟩ hφ hcz]
    dsimp only [φ]; rw [(hF_crit k hk).1, zero_mul, mul_zero]
  · rw [← show (0 - 1 : ℤ) = -1 by omega, ← laurentCoeff_coordZ_mul, hcz,
      laurentCoeff_zero_ofFunCircle hφ]
    dsimp only [φ]; rw [hF0, zero_sub, div_neg, div_self hi0]; ring
  · rw [← show (1 - 1 : ℤ) = 0 by omega, ← laurentCoeff_coordZ_mul, hcz,
      laurentCoeff_one_ofFunCircle hφ]
    exact deriv_F_mul_rat_zero hF hF0 hdF0 hi0

private lemma blam'_mul_ratBarLambda (pt : WCoordM0) {j : ℂ} (hj : j ∈ barLambdaCritSet pt) :
    let g := derivCircle (wCoordBarLambda pt.toWCoordPoint) *
      (coordZ * ratDivZSub j (barLambdaCritSet_subset_norm_lt_one pt j hj).2.ne)
    ∃ hg : g ∈ poleD0Submodule,
      (∀ k (hk : k ∈ barLambdaCritSet pt),
        evalPoleD0 k ⟨(mem_barLambdaCritSet_iff.mp hk).1, (mem_barLambdaCritSet_iff.mp hk).2.1⟩
          ⟨g, hg⟩ = if k = j then j ^ 2 * deriv (deriv (evalBarLambda pt)) j else 0) ∧
      laurentCoeff (-1) g = Complex.exp pt.u ∧ laurentCoeff 0 g = Complex.exp pt.u / j := by
  obtain ⟨F, hF, hF0, hdF0, hF_eq, hF_crit⟩ := exists_hol_sq_derivBarLambda pt
  have hj0 := (mem_barLambdaCritSet_iff.mp hj).1
  have hj1 := (barLambdaCritSet_subset_norm_lt_one pt j hj).2
  let φ : ℂ → ℂ := fun p ↦ j * dslope F j p
  have hφ : AnalyticOnNhd ℂ φ closedUnitDisc := analyticOnNhd_const.mul (hF.dslope j)
  have hcz : coordZ * (derivCircle (wCoordBarLambda pt.toWCoordPoint) *
        (coordZ * ratDivZSub j hj1.ne)) =
      ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc) :=
    evalCircle_ext fun p hp ↦ by
      have hpj : p ≠ j := fun h ↦ hj1.ne (h ▸ mem_unitCircle_iff.mp hp)
      rw [evalCircle_mul, evalCircle_mul, evalCircle_mul, evalCircle_coordZ hp,
        evalCircle_ratDivZSub _ _ hp, ← deriv_evalBarLambda_eq_evalCircle pt hp,
        evalCircle_ofFunCircle _ _ hp]
      dsimp only [φ]
      rw [dslope_of_ne _ hpj, slope_def_field, (hF_crit j hj).1, sub_zero,
        ← hF_eq p ⟨unitCircle_subset_closedUnitDisc hp, ne_zero_of_mem_unitCircle hp⟩]
      field_simp [sub_ne_zero.mpr hpj]
  have hg : derivCircle (wCoordBarLambda pt.toWCoordPoint) *
      (coordZ * ratDivZSub j hj1.ne) ∈ poleD0Submodule := by
    rw [mem_poleD0Submodule_iff_coordZ_mul, hcz]; exact ofFunCircle_mem_holomorphicD0 hφ
  refine ⟨hg, fun k hk ↦ ?_, ?_, ?_⟩
  · rw [evalPoleD0_eq_inv_mul_ofFunCircle ⟨_, hg⟩ hφ hcz]
    dsimp only [φ]
    by_cases hkj : k = j
    · subst hkj; rw [ite_eq_left rfl, dslope_same, (hF_crit k hk).2, inv_mul_cancel_left₀ hj0]
    · rw [ite_eq_right hkj, dslope_of_ne _ hkj, slope_def_field, (hF_crit k hk).1,
        (hF_crit j hj).1, sub_self, zero_div, mul_zero, mul_zero]
  · rw [← show (0 - 1 : ℤ) = -1 by omega, ← laurentCoeff_coordZ_mul, hcz,
      laurentCoeff_zero_ofFunCircle hφ]
    dsimp only [φ]
    rw [dslope_of_ne _ hj0.symm, slope_def_field, (hF_crit j hj).1, hF0, sub_zero, zero_sub]
    field_simp [hj0]
  · rw [← show (1 - 1 : ℤ) = 0 by omega, ← laurentCoeff_coordZ_mul, hcz,
      laurentCoeff_one_ofFunCircle hφ]
    have hev : φ =ᶠ[𝓝 (0 : ℂ)] fun p ↦ F p * (j / (p - j)) := by
      filter_upwards [isOpen_ne.mem_nhds hj0.symm] with p hp
      dsimp only [φ]; rw [dslope_of_ne _ hp, slope_def_field, (hF_crit j hj).1, sub_zero]; ring
    rw [hev.deriv_eq]; exact deriv_F_mul_rat_zero hF hF0 hdF0 hj0

private lemma lam'_mul_projLe (pt : WCoordM0) (q : HolomorphicCircle) :
    let g := derivCircle (wCoordLambda pt.toWCoordPoint) * projLe 0 q
    ∃ hg : g ∈ holomorphicDInftySubmodule, ∀ k (hk : k ∈ lambdaCritSet pt),
      evalHolomorphicDInfty k (mem_lambdaCritSet_iff.mp hk).1 ⟨g, hg⟩ = 0 := by
  obtain ⟨G, hG, _, hG_eq, hG_crit⟩ := exists_hol_derivLambda pt
  obtain ⟨Q, hQ, hQ_eq⟩ := exists_ofFunCircle_of_mem_D0 (g := invCompCircle (projLe 0 q))
    (mem_holomorphicD0Submodule_iff.mpr fun k hk ↦ by
      rw [laurentCoeff_invCompCircle, laurentCoeff_projLe, ite_eq_right (by omega)])
  have hinv : invCompCircle (derivCircle (wCoordLambda pt.toWCoordPoint) * projLe 0 q) =
      ofFunCircle (fun w ↦ G w * Q w) ((hG.mul hQ).mono unitCircle_subset_closedUnitDisc) :=
    evalCircle_ext fun w hw ↦ by
      rw [map_mul, evalCircle_mul, evalCircle_invCompCircle _ hw,
        ← deriv_evalLambda_eq_evalCircle pt (inv_mem_unitCircle_iff.mpr hw),
        hG_eq w⁻¹ (by simp [mem_unitCircle_iff.mp hw]), inv_inv, hQ_eq,
        evalCircle_ofFunCircle _ _ hw, evalCircle_ofFunCircle _ _ hw]
  have hg := ofFunCircle_invComp_mem_DInfty (hG.mul hQ) hinv
  refine ⟨hg, fun k hk ↦ ?_⟩
  rw [evalHolomorphicDInfty_eq_ofFunCircle ⟨_, hg⟩ (hG.mul hQ) hinv
    (mem_lambdaCritSet_iff.mp hk).1, (hG_crit k hk).1, zero_mul]

private lemma blam'_mul_projGe (pt : WCoordM0) (q : HolomorphicCircle) :
    let g := derivCircle (wCoordBarLambda pt.toWCoordPoint) * projGe 1 q
    ∃ hg : g ∈ poleD0Submodule, ∀ k (hk : k ∈ barLambdaCritSet pt),
      evalPoleD0 k ⟨(mem_barLambdaCritSet_iff.mp hk).1, (mem_barLambdaCritSet_iff.mp hk).2.1⟩
        ⟨g, hg⟩ = 0 := by
  obtain ⟨F, hF, _, _, hF_eq, hF_crit⟩ := exists_hol_sq_derivBarLambda pt
  obtain ⟨Q, hQ, hQ_eq⟩ := exists_ofFunCircle_of_mem_D0 (g := coordZInv * projGe 1 q)
    (mem_holomorphicD0Submodule_iff.mpr fun k hk ↦ by
      rw [laurentCoeff_coordZInv_mul, laurentCoeff_projGe, ite_eq_right (by omega)])
  have hcz : coordZ * (derivCircle (wCoordBarLambda pt.toWCoordPoint) * projGe 1 q) =
      ofFunCircle (fun p ↦ F p * Q p) ((hF.mul hQ).mono unitCircle_subset_closedUnitDisc) :=
    evalCircle_ext fun p hp ↦ by
      have hp0 := ne_zero_of_mem_unitCircle hp
      have hQp := congrArg (fun g ↦ evalCircle g p) hQ_eq
      rw [evalCircle_mul, evalCircle_coordZInv hp, evalCircle_ofFunCircle _ _ hp] at hQp
      rw [evalCircle_mul, evalCircle_mul, evalCircle_coordZ hp,
        ← deriv_evalBarLambda_eq_evalCircle pt hp, evalCircle_ofFunCircle _ _ hp,
        ← hF_eq p ⟨unitCircle_subset_closedUnitDisc hp, hp0⟩, ← hQp]; field_simp [hp0]
  have hg : derivCircle (wCoordBarLambda pt.toWCoordPoint) * projGe 1 q ∈ poleD0Submodule := by
    rw [mem_poleD0Submodule_iff_coordZ_mul, hcz]; exact ofFunCircle_mem_holomorphicD0 (hF.mul hQ)
  refine ⟨hg, fun k hk ↦ ?_⟩
  rw [evalPoleD0_eq_inv_mul_ofFunCircle ⟨_, hg⟩ (hF.mul hQ) hcz, (hF_crit k hk).1,
    zero_mul, mul_zero]

private lemma psiInvFst_mem (pt : WCoordM0) (Y : PsiCodomain pt) :
    psiInvFst pt Y ∈ holomorphicDInftySubmodule := by
  have heq : psiInvFst pt Y =
      (∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
        (-(i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
          Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩) •
          (derivCircle (wCoordLambda pt.toWCoordPoint) * (coordZ * ratDivZSub i.1
            (lambdaCritSet_subset_one_lt_norm pt i.1
              ((finite_lambdaCritSet pt).mem_toFinset.mp i.2)).ne'))) +
      (∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
        ((j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
          Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩) •
          (derivCircle (wCoordLambda pt.toWCoordPoint) * (coordZ * ratDivZSub j.1
            (barLambdaCritSet_subset_norm_lt_one pt j.1
              ((finite_barLambdaCritSet pt).mem_toFinset.mp j.2)).2.ne))) -
      derivCircle (wCoordLambda pt.toWCoordPoint) * projLe 0 (psiQ pt Y) := by
    rw [psiInvFst, muY, neg_mul, mul_add, mul_neg, neg_add, neg_neg, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    simp only [mul_smul_comm]; abel
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (lam'_mul_ratLambda pt ((finite_lambdaCritSet pt).mem_toFinset.mp i.2)).1)
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (lam'_mul_ratBarLambda pt ((finite_barLambdaCritSet pt).mem_toFinset.mp j.2)).1))
    (lam'_mul_projLe pt (psiQ pt Y)).1

private lemma psiInvSnd_mem (pt : WCoordM0) (Y : PsiCodomain pt) :
    psiInvSnd pt Y ∈ poleD0Submodule := by
  have heq : psiInvSnd pt Y =
      (∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
        (-(i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
          Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩) •
          (derivCircle (wCoordBarLambda pt.toWCoordPoint) * (coordZ * ratDivZSub i.1
            (lambdaCritSet_subset_one_lt_norm pt i.1
              ((finite_lambdaCritSet pt).mem_toFinset.mp i.2)).ne'))) +
      (∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
        ((j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
          Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩) •
          (derivCircle (wCoordBarLambda pt.toWCoordPoint) * (coordZ * ratDivZSub j.1
            (barLambdaCritSet_subset_norm_lt_one pt j.1
              ((finite_barLambdaCritSet pt).mem_toFinset.mp j.2)).2.ne))) +
      derivCircle (wCoordBarLambda pt.toWCoordPoint) * projGe 1 (psiQ pt Y) := by
    rw [psiInvSnd, muY, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_smul_comm]
  rw [heq]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (blam'_mul_ratLambda pt ((finite_lambdaCritSet pt).mem_toFinset.mp i.2)).1)
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (blam'_mul_ratBarLambda pt ((finite_barLambdaCritSet pt).mem_toFinset.mp j.2)).1))
    (blam'_mul_projGe pt (psiQ pt Y)).1

/-- Explicit inverse `Ψ⁻¹ : ℋ(S¹) ⊕ ℂ^n ⊕ ℂ^{n̄} →ₗ[ℂ] T_{λ̂} M` at generic points. -/
def canonicalPsiInv (pt : WCoordM0) (_hsim : SimpleCritPts pt) :
    PsiCodomain pt →ₗ[ℂ] TodaWTangent where
  toFun Y := pairToWTangentEquiv pt.u (⟨psiInvFst pt Y, psiInvFst_mem pt Y⟩,
    ⟨psiInvSnd pt Y, psiInvSnd_mem pt Y⟩)
  map_add' Y Z := by
    have hmu : muY pt (Y + Z) = muY pt Y + muY pt Z := by
      simp only [muY, Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add, add_smul,
        Finset.sum_add_distrib]; abel
    have hq : psiQ pt (Y + Z) = psiQ pt Y + psiQ pt Z := by
      simp only [psiQ, Prod.fst_add, mul_add, add_divCircle]
    rw [← map_add]; congr 1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [Prod.fst_add, Submodule.coe_add, psiInvFst, hmu, hq, map_add]; ring
    · simp only [Prod.snd_add, Submodule.coe_add, psiInvSnd, hmu, hq, map_add]; ring
  map_smul' c Y := by
    have hmu : muY pt (c • Y) = c • muY pt Y := by
      simp only [muY, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, smul_add,
        Finset.smul_sum, smul_smul]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
    have hq : psiQ pt (c • Y) = c • psiQ pt Y := by
      simp only [psiQ, Prod.smul_fst, mul_smul_comm, smul_divCircle]
    rw [RingHom.id_apply, ← map_smul]; congr 1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [Prod.smul_fst, SetLike.val_smul, psiInvFst, hmu, hq, map_smul]
      rw [← smul_neg, ← smul_add, mul_smul_comm]
    · simp only [Prod.smul_snd, SetLike.val_smul, psiInvSnd, hmu, hq, map_smul]
      rw [← smul_add, mul_smul_comm]

/-- Right-inverse identity `Ψ (Ψ⁻¹ Y) = Y` for all `Y ∈ PsiCodomain pt`. -/
@[simp] theorem canonicalPsi_comp_canonicalPsiInv (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (Y : PsiCodomain pt) : canonicalPsi pt (canonicalPsiInv pt hsim Y) = Y := by
  have hpair : (pairToWTangentEquiv pt.u).symm (canonicalPsiInv pt hsim Y) =
      (⟨psiInvFst pt Y, psiInvFst_mem pt Y⟩, ⟨psiInvSnd pt Y, psiInvSnd_mem pt Y⟩) :=
    LinearEquiv.symm_apply_apply _ _
  refine Prod.ext ?_ (Prod.ext (funext fun ⟨k, hk⟩ ↦ ?_) (funext fun ⟨k, hk⟩ ↦ ?_))
  · have hmul := derivCircle_w_mul_canonicalPsi_fst pt (canonicalPsiInv pt hsim Y)
    rw [hpair] at hmul; dsimp only at hmul
    have hproj : projLe 0 (psiQ pt Y) + projGe 1 (psiQ pt Y) = psiQ pt Y := by
      have h := projGe_add_projLe_sub_one 1 (psiQ pt Y); simp only [sub_self] at h
      linear_combination h
    have hrhs : derivCircle (wCoordLambda pt.toWCoordPoint) * psiInvSnd pt Y -
        derivCircle (wCoordBarLambda pt.toWCoordPoint) * psiInvFst pt Y =
        derivCircle pt.w * Y.1 := by
      rw [psiInvSnd, psiInvFst]
      calc _ = (derivCircle (wCoordLambda pt.toWCoordPoint) *
            derivCircle (wCoordBarLambda pt.toWCoordPoint)) *
            (projLe 0 (psiQ pt Y) + projGe 1 (psiQ pt Y)) := by ring
        _ = derivCircle pt.w * Y.1 := by
            rw [hproj, psiQ]
            exact mul_divCircle_cancel _ (derivLambda_mul_derivBarLambda_nonvanishing pt)
    rw [hrhs] at hmul
    exact evalCircle_ext fun z hz ↦ mul_left_cancel₀
      (isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz)
      (by simpa [evalCircle_mul] using congrArg (fun g ↦ evalCircle g z) hmul)
  · rw [canonicalPsi_snd_fst, duDiscrete_apply, dLambda_apply, hpair]; dsimp only
    have hsub : (⟨psiInvFst pt Y, psiInvFst_mem pt Y⟩ : holomorphicDInftySubmodule) =
        (∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
          (-(i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
            Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩) •
            ⟨_, (lam'_mul_ratLambda pt ((finite_lambdaCritSet pt).mem_toFinset.mp i.2)).1⟩) +
        (∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
          ((j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
            Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩) •
            ⟨_, (lam'_mul_ratBarLambda pt ((finite_barLambdaCritSet pt).mem_toFinset.mp j.2)).1⟩) -
        ⟨_, (lam'_mul_projLe pt (psiQ pt Y)).1⟩ := Subtype.ext (by
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul]
      rw [psiInvFst, muY, neg_mul, mul_add, mul_neg, neg_add, neg_neg, mul_add, Finset.mul_sum,
        Finset.mul_sum]
      simp only [mul_smul_comm]; abel)
    have hj0 :
        (∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
          (evalHolomorphicDInfty k (mem_lambdaCritSet_iff.mp hk).1)
            (((j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
              Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩) •
              ⟨_, (lam'_mul_ratBarLambda pt
                ((finite_barLambdaCritSet pt).mem_toFinset.mp j.2)).1⟩)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, (lam'_mul_ratBarLambda pt
          ((finite_barLambdaCritSet pt).mem_toFinset.mp j.2)).2 k hk, smul_zero]
    rw [hsub, map_sub, map_add, map_sum, map_sum, (lam'_mul_projLe pt (psiQ pt Y)).2 k hk,
      sub_zero, hj0, add_zero]
    rw [Finset.sum_eq_single_of_mem ⟨k, (finite_lambdaCritSet pt).mem_toFinset.mpr hk⟩
      (Finset.mem_attach _ _) (fun i _ hne ↦ by
        rw [map_smul, (lam'_mul_ratLambda pt
          ((finite_lambdaCritSet pt).mem_toFinset.mp i.2)).2 k hk,
          ite_eq_right (fun heq ↦ hne (Subtype.ext heq.symm)), smul_zero])]
    rw [map_smul, (lam'_mul_ratLambda pt hk).2 k hk, ite_eq_left rfl, smul_eq_mul]
    have hk0 : k ≠ 0 := by rintro rfl; have := (mem_lambdaCritSet_iff.mp hk).1; norm_num at this
    have hd0 := hsim.1 k hk; field_simp [hk0, hd0]
  · rw [canonicalPsi_snd_snd, dBarUDiscrete_apply, dBarLambda_apply, hpair]; dsimp only
    have hsub : (⟨psiInvSnd pt Y, psiInvSnd_mem pt Y⟩ : poleD0Submodule) =
        (∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
          (-(i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
            Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩) •
            ⟨_, (blam'_mul_ratLambda pt ((finite_lambdaCritSet pt).mem_toFinset.mp i.2)).1⟩) +
        (∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
          ((j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
            Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩) •
            ⟨_, (blam'_mul_ratBarLambda pt ((finite_barLambdaCritSet pt).mem_toFinset.mp j.2)).1⟩) +
        ⟨_, (blam'_mul_projGe pt (psiQ pt Y)).1⟩ := Subtype.ext (by
      simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, psiInvSnd, muY, mul_add,
        Finset.mul_sum, mul_smul_comm])
    rw [hsub, map_add, map_add, map_sum, map_sum, (blam'_mul_projGe pt (psiQ pt Y)).2 k hk,
      add_zero, Finset.sum_eq_zero (fun i _ ↦ by
        rw [map_smul, (blam'_mul_ratLambda pt
          ((finite_lambdaCritSet pt).mem_toFinset.mp i.2)).2.1 k hk, smul_zero]), zero_add]
    rw [Finset.sum_eq_single_of_mem ⟨k, (finite_barLambdaCritSet pt).mem_toFinset.mpr hk⟩
      (Finset.mem_attach _ _) (fun j _ hne ↦ by
        rw [map_smul, (blam'_mul_ratBarLambda pt
          ((finite_barLambdaCritSet pt).mem_toFinset.mp j.2)).2.1 k hk,
          ite_eq_right (fun heq ↦ hne (Subtype.ext heq.symm)), smul_zero])]
    rw [map_smul, (blam'_mul_ratBarLambda pt hk).2.1 k hk, ite_eq_left rfl, smul_eq_mul]
    have hk0 := (mem_barLambdaCritSet_iff.mp hk).1
    have hd0 := hsim.2 k hk; field_simp [hk0, hd0]

private lemma exists_analytic_quot_closedUnitDisc {S : Finset ℂ} :
    ∀ {N F : ℂ → ℂ}, AnalyticOnNhd ℂ N closedUnitDisc → AnalyticOnNhd ℂ F closedUnitDisc →
      (∀ z ∈ S, z ∈ closedUnitDisc) → (∀ z ∈ closedUnitDisc, F z = 0 → z ∈ S) →
      (∀ z ∈ S, N z = 0) → (∀ z ∈ S, F z = 0 ∧ deriv F z ≠ 0) →
      ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q closedUnitDisc ∧ ∀ z ∈ closedUnitDisc, F z * Q z = N z := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro N F hN hF _ hzeros _ _
    have hne : ∀ z ∈ closedUnitDisc, F z ≠ 0 := fun z hz h0 ↦ by simpa using hzeros z hz h0
    exact ⟨fun z ↦ N z / F z, hN.div hF hne, fun z hz ↦ mul_div_cancel₀ _ (hne z hz)⟩
  | @insert a s has ih =>
    intro N F hN hF hS hzeros hN0 hFsim
    have hrelN : ∀ z : ℂ, (z - a) * dslope N a z = N z := fun z ↦ by
      simpa [hN0 a (Finset.mem_insert_self a s), smul_eq_mul] using sub_smul_dslope N a z
    have hrelF : ∀ z : ℂ, (z - a) * dslope F a z = F z := fun z ↦ by
      simpa [(hFsim a (Finset.mem_insert_self a s)).1, smul_eq_mul] using sub_smul_dslope F a z
    obtain ⟨Q, hQ, hFQ⟩ := ih (hN.dslope a) (hF.dslope a)
      (fun z hz ↦ hS z (Finset.mem_insert_of_mem hz))
      (fun z hz h0 ↦ by
        by_cases hza : z = a
        · subst hza; rw [dslope_same] at h0
          exact absurd h0 (hFsim z (Finset.mem_insert_self z s)).2
        · exact (Finset.mem_insert.mp (hzeros z hz (by rw [← hrelF z, h0, mul_zero]))).resolve_left
            hza)
      (fun z hz ↦ (mul_eq_zero.mp (by rw [hrelN z, hN0 z (Finset.mem_insert_of_mem hz)])
        ).resolve_left (sub_ne_zero.mpr fun (h : z = a) ↦ has (h ▸ hz)))
      (fun z hz ↦ by
        have hza : z ≠ a := fun (h : z = a) ↦ has (h ▸ hz)
        have hFz : dslope F a z = 0 := (mul_eq_zero.mp (by
          rw [hrelF z, (hFsim z (Finset.mem_insert_of_mem hz)).1])).resolve_left
          (sub_ne_zero.mpr hza)
        have hd : HasDerivAt (fun ζ : ℂ ↦ (ζ - a) * dslope F a ζ)
            (1 * dslope F a z + (z - a) * deriv (dslope F a) z) z :=
          ((hasDerivAt_id z).sub_const a).mul
            ((hF.dslope a z (hS z (Finset.mem_insert_of_mem hz))).differentiableAt.hasDerivAt)
        have hdF : deriv F z = (z - a) * deriv (dslope F a) z := by
          conv_lhs => rw [show F = fun ζ ↦ (ζ - a) * dslope F a ζ from
            funext fun ζ ↦ (hrelF ζ).symm]
          rw [hd.deriv, hFz]; ring
        exact ⟨hFz, fun h0 ↦ (hFsim z (Finset.mem_insert_of_mem hz)).2 (by rw [hdF, h0, mul_zero])⟩)
    exact ⟨Q, hQ, fun z hz ↦ by rw [← hrelF z, ← hrelN z, mul_assoc, hFQ z hz]⟩

/-- Injectivity of `canonicalPsi pt` when all interior critical points are simple. -/
theorem canonicalPsi_injective (pt : WCoordM0) (hsim : SimpleCritPts pt) :
    Function.Injective (canonicalPsi pt) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro Δ hΔ; rw [LinearMap.mem_ker] at hΔ
  let Xm := ((pairToWTangentEquiv pt.u).symm Δ).1
  let Xp := ((pairToWTangentEquiv pt.u).symm Δ).2
  have h1 : (canonicalPsi pt Δ).1 = 0 := congrArg Prod.fst hΔ
  have h2 : ∀ z : lambdaCritSet pt, evalHolomorphicDInfty z.1 (mem_lambdaCritSet_iff.mp z.2).1 Xm =
      0 := fun z ↦ by
    have hz := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.1) hΔ) z
    simpa [canonicalPsi_snd_fst, duDiscrete_apply, dLambda_apply, Xm] using hz
  have h3 : ∀ z : barLambdaCritSet pt,
      evalPoleD0 z.1 ⟨(mem_barLambdaCritSet_iff.mp z.2).1,
        (mem_barLambdaCritSet_iff.mp z.2).2.1⟩ Xp = 0 := fun z ↦ by
    have hz := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.2) hΔ) z
    simpa [canonicalPsi_snd_snd, dBarUDiscrete_apply, dBarLambda_apply, Xp] using hz
  have hrel : derivCircle (wCoordLambda pt.toWCoordPoint) * Xp.1 =
      derivCircle (wCoordBarLambda pt.toWCoordPoint) * Xm.1 := by
    have hm := derivCircle_w_mul_canonicalPsi_fst pt Δ
    rw [h1, mul_zero] at hm; exact sub_eq_zero.mp hm.symm
  let H : HolomorphicCircle := divCircle Xp.1 (derivCircle (wCoordBarLambda pt.toWCoordPoint))
  have hH_eq : H = divCircle Xm.1 (derivCircle (wCoordLambda pt.toWCoordPoint)) :=
    evalCircle_ext fun z hz ↦ by
      dsimp only [H]
      rw [evalCircle_divCircle _ (derivBarLambda_nonvanishing pt) hz,
        evalCircle_divCircle _ (derivLambda_nonvanishing pt) hz,
        div_eq_div_iff (isNonvanishingOnCircle_iff.mp (derivBarLambda_nonvanishing pt) z hz)
          (isNonvanishingOnCircle_iff.mp (derivLambda_nonvanishing pt) z hz)]
      have hzrel := congrArg (fun g ↦ evalCircle g z) hrel
      simp only [evalCircle_mul] at hzrel; linear_combination hzrel
  have hH_DInfty : H ∈ holomorphicDInftySubmodule := by
    obtain ⟨G, hG, hG0, hG_eq, hG_crit⟩ := exists_hol_derivLambda pt
    obtain ⟨N, hN, hN_eq⟩ := exists_ofFunCircle_of_mem_D0 (g := invCompCircle Xm.1)
      (mem_holomorphicD0Submodule_iff.mpr fun k hk ↦ by
        rw [laurentCoeff_invCompCircle]
        exact (mem_holomorphicDInftySubmodule_iff.mp Xm.2) (-k) (by omega))
    classical
    obtain ⟨Q, hQ, hGQ⟩ := exists_analytic_quot_closedUnitDisc
      (S := (finite_lambdaCritSet pt).toFinset.image Inv.inv) hN hG
      (fun w hw ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        exact mem_closedUnitDisc_iff.mpr (by
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ (mem_lambdaCritSet_iff.mp
            ((finite_lambdaCritSet pt).mem_toFinset.mp hz)).1))
      (fun w hw h0 ↦ by
        have hw0 : w ≠ 0 := by rintro rfl; rw [hG0] at h0; exact one_ne_zero h0
        have hw1 : 1 ≤ ‖w⁻¹‖ := by
          rw [norm_inv]
          exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr (mem_closedUnitDisc_iff.mp hw)
        have hcrit : w⁻¹ ∈ lambdaCritSet pt :=
          mem_lambdaCritSet_iff.mpr ⟨hw1, by rw [hG_eq w⁻¹ hw1, inv_inv]; exact h0⟩
        exact Finset.mem_image.mpr
          ⟨w⁻¹, (finite_lambdaCritSet pt).mem_toFinset.mpr hcrit, inv_inv w⟩)
      (fun w hw ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        have hzc := (finite_lambdaCritSet pt).mem_toFinset.mp hz
        rw [← evalHolomorphicDInfty_eq_ofFunCircle Xm hN hN_eq (mem_lambdaCritSet_iff.mp hzc).1]
        exact h2 ⟨z, hzc⟩)
      (fun w hw ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        have hzc := (finite_lambdaCritSet pt).mem_toFinset.mp hz
        have hz0 : z ≠ 0 := by
          rintro rfl; have := (mem_lambdaCritSet_iff.mp hzc).1; norm_num at this
        exact ⟨(hG_crit z hzc).1, by
          rw [(hG_crit z hzc).2]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hz0))
            (hsim.1 z hzc)⟩)
    exact ofFunCircle_invComp_mem_DInfty hQ (evalCircle_ext fun w hw ↦ by
      have hGw : G w = evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) w⁻¹ := by
        rw [← deriv_evalLambda_eq_evalCircle pt (inv_mem_unitCircle_iff.mpr hw),
          hG_eq w⁻¹ (by simp [mem_unitCircle_iff.mp hw]), inv_inv]
      have hNw : N w = evalCircle Xm.1 w⁻¹ := by
        have h := congrArg (fun g ↦ evalCircle g w) hN_eq
        rw [evalCircle_invCompCircle _ hw, evalCircle_ofFunCircle _ _ hw] at h
        exact h.symm
      have hmul := hGQ w (unitCircle_subset_closedUnitDisc hw); rw [hGw, hNw] at hmul
      rw [evalCircle_invCompCircle _ hw, hH_eq,
        evalCircle_divCircle _ (derivLambda_nonvanishing pt) (inv_mem_unitCircle_iff.mpr hw),
        evalCircle_ofFunCircle _ _ hw]
      exact (div_eq_iff (isNonvanishingOnCircle_iff.mp (derivLambda_nonvanishing pt) w⁻¹
        (inv_mem_unitCircle_iff.mpr hw))).mpr (by linear_combination -hmul))
  have hH_D0 : coordZInv * H ∈ holomorphicD0Submodule := by
    obtain ⟨F, hF, hF0, _, hF_eq, hF_crit⟩ := exists_hol_sq_derivBarLambda pt
    obtain ⟨N, hN, hN_eq⟩ := exists_ofFunCircle_of_mem_D0
      (mem_poleD0Submodule_iff_coordZ_mul.mp Xp.2)
    obtain ⟨Q, hQ, hFQ⟩ := exists_analytic_quot_closedUnitDisc
      (S := (finite_barLambdaCritSet pt).toFinset) hN hF
      (fun z hz ↦ mem_closedUnitDisc_iff.mpr
        (mem_barLambdaCritSet_iff.mp ((finite_barLambdaCritSet pt).mem_toFinset.mp hz)).2.1)
      (fun z hz h0 ↦ by
        have hz0 : z ≠ 0 := by
          rintro rfl; rw [hF0] at h0; exact neg_ne_zero.mpr (Complex.exp_ne_zero pt.u) h0
        have hcrit : deriv (evalBarLambda pt) z = 0 :=
          (mul_eq_zero.mp (by rw [hF_eq z ⟨hz, hz0⟩, h0])).resolve_left (pow_ne_zero 2 hz0)
        exact (finite_barLambdaCritSet pt).mem_toFinset.mpr
          (mem_barLambdaCritSet_iff.mpr ⟨hz0, mem_closedUnitDisc_iff.mp hz, hcrit⟩))
      (fun z hz ↦ by
        have hzc := (finite_barLambdaCritSet pt).mem_toFinset.mp hz
        have h0 := h3 ⟨z, hzc⟩
        rw [evalPoleD0_eq_inv_mul_ofFunCircle Xp hN hN_eq] at h0
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (mem_barLambdaCritSet_iff.mp hzc).1))
      (fun z hz ↦ by
        have hzc := (finite_barLambdaCritSet pt).mem_toFinset.mp hz
        exact ⟨(hF_crit z hzc).1, by
          rw [(hF_crit z hzc).2]
          exact mul_ne_zero (pow_ne_zero 2 (mem_barLambdaCritSet_iff.mp hzc).1) (hsim.2 z hzc)⟩)
    have hH_of : coordZInv * H = ofFunCircle Q (hQ.mono unitCircle_subset_closedUnitDisc) :=
      evalCircle_ext fun z hz ↦ by
        have hz0 := ne_zero_of_mem_unitCircle hz
        have hbl := isNonvanishingOnCircle_iff.mp (derivBarLambda_nonvanishing pt) z hz
        have hFz : F z = z ^ 2 * evalCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) z := by
          rw [← hF_eq z ⟨unitCircle_subset_closedUnitDisc hz, hz0⟩,
            deriv_evalBarLambda_eq_evalCircle pt hz]
        have hNz : N z = z * evalCircle Xp.1 z := by
          have h := congrArg (fun g ↦ evalCircle g z) hN_eq
          rw [evalCircle_mul, evalCircle_coordZ hz, evalCircle_ofFunCircle _ _ hz] at h
          exact h.symm
        have hmul := hFQ z (unitCircle_subset_closedUnitDisc hz); rw [hFz, hNz] at hmul
        rw [evalCircle_mul, evalCircle_coordZInv hz,
          evalCircle_divCircle _ (derivBarLambda_nonvanishing pt) hz, evalCircle_ofFunCircle _ _ hz]
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hz0) hbl)
        rw [hmul]; field_simp [hz0, hbl]
    rw [hH_of]; exact ofFunCircle_mem_holomorphicD0 hQ
  have hH0 : H = 0 := laurentCoeff_ext fun k ↦ by
    rw [map_zero]
    by_cases hk : 0 < k
    · exact (mem_holomorphicDInftySubmodule_iff.mp hH_DInfty) k hk
    · have h := (mem_holomorphicD0Submodule_iff.mp hH_D0) (k - 1) (by omega)
      rwa [laurentCoeff_coordZInv_mul, sub_add_cancel] at h
  have hXp0 : Xp.1 = 0 := by
    have h := mul_divCircle_cancel Xp.1 (derivBarLambda_nonvanishing pt)
    change derivCircle (wCoordBarLambda pt.toWCoordPoint) * H = Xp.1 at h
    rw [hH0, mul_zero] at h; exact h.symm
  have hXm0 : Xm.1 = 0 := by
    have h := mul_divCircle_cancel Xm.1 (derivLambda_nonvanishing pt)
    rw [← hH_eq, hH0, mul_zero] at h; exact h.symm
  exact (pairToWTangentEquiv pt.u).symm.injective
    ((Prod.ext (Subtype.ext hXm0) (Subtype.ext hXp0)).trans (map_zero _).symm)

/-- Left-inverse identity `Ψ⁻¹ (Ψ X) = X` for all `X ∈ TodaWTangent`. -/
@[simp] theorem canonicalPsiInv_comp_canonicalPsi (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (X : TodaWTangent) : canonicalPsiInv pt hsim (canonicalPsi pt X) = X :=
  canonicalPsi_injective pt hsim (canonicalPsi_comp_canonicalPsiInv pt hsim (canonicalPsi pt X))

/-- Canonical coordinate linear isomorphism `Ψ : T_{λ̂} M ≃ₗ[ℂ] ℋ(S¹) ⊕ ℂ^n ⊕ ℂ^{n̄}`
(Proposition 3.3 / `prop:canonical`). -/
def canonicalPsiEquiv (pt : WCoordM0) (hsim : SimpleCritPts pt) :
    TodaWTangent ≃ₗ[ℂ] PsiCodomain pt :=
  LinearEquiv.ofLinearMap (canonicalPsi pt) (canonicalPsiInv pt hsim)
    (LinearMap.ext (canonicalPsi_comp_canonicalPsiInv pt hsim))
    (LinearMap.ext (canonicalPsiInv_comp_canonicalPsi pt hsim))

@[simp] theorem canonicalPsiEquiv_apply (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (X : TodaWTangent) : canonicalPsiEquiv pt hsim X = canonicalPsi pt X := (rfl)

@[simp] theorem canonicalPsiEquiv_symm_apply (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (Y : PsiCodomain pt) : (canonicalPsiEquiv pt hsim).symm Y = canonicalPsiInv pt hsim Y := (rfl)

private lemma canonicalPsiInv_single_aux (pt : WCoordM0) (hsim : SimpleCritPts pt)
    {Y : PsiCodomain pt} {z₀ α : ℂ} (hz₀ : ‖z₀‖ ≠ 1) (hQ : psiQ pt Y = 0)
    (hmu : muY pt Y = α • (coordZ * ratDivZSub z₀ hz₀))
    (hm1 : laurentCoeff (-1) (derivCircle (wCoordBarLambda pt.toWCoordPoint) *
      (coordZ * ratDivZSub z₀ hz₀)) = Complex.exp pt.u)
    (hm0 : laurentCoeff 0 (derivCircle (wCoordBarLambda pt.toWCoordPoint) *
      (coordZ * ratDivZSub z₀ hz₀)) = Complex.exp pt.u / z₀) :
    canonicalPsiInv pt hsim Y =
      α • (coordZ * derivCircle pt.w * ratDivZSub z₀ hz₀, Complex.exp pt.u / z₀, 1) := by
  have hSnd : psiInvSnd pt Y = α • (derivCircle (wCoordBarLambda pt.toWCoordPoint) *
      (coordZ * ratDivZSub z₀ hz₀)) := by
    rw [psiInvSnd, hQ, map_zero, add_zero, hmu, mul_smul_comm]
  have hf1 : psiInvFst pt Y + psiInvSnd pt Y =
      α • (coordZ * derivCircle pt.w * ratDivZSub z₀ hz₀) := by
    rw [psiInvFst, psiInvSnd, hQ, map_zero, map_zero, add_zero, add_zero, hmu]
    have h1 : -derivCircle (wCoordLambda pt.toWCoordPoint) *
          -(α • (coordZ * ratDivZSub z₀ hz₀)) =
        α • (derivCircle (wCoordLambda pt.toWCoordPoint) * (coordZ * ratDivZSub z₀ hz₀)) := by
      rw [neg_mul, mul_neg, neg_neg, mul_smul_comm]
    rw [h1, mul_smul_comm, ← smul_add, ← add_mul, derivLambda_add_bar pt]; congr 1; ring
  have hexp : Complex.exp (-pt.u) * Complex.exp pt.u = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  change pairToWTangentEquiv pt.u (⟨psiInvFst pt Y, psiInvFst_mem pt Y⟩,
    ⟨psiInvSnd pt Y, psiInvSnd_mem pt Y⟩) = _
  rw [pairToWTangentEquiv_apply]; dsimp only
  rw [hf1, hSnd]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [map_smul, smul_eq_mul, hm0, Prod.smul_snd, Prod.smul_fst]
  · simp only [map_smul, smul_eq_mul, hm1, Prod.smul_snd, mul_one]; linear_combination α * hexp

/-- Explicit inverse image of a discrete exterior basis vector under `Ψ⁻¹`. -/
theorem canonicalPsiInv_singleDiscrete (pt : WCoordM0) (hsim : SimpleCritPts pt)
    {i : ℂ} (hi : i ∈ lambdaCritSet pt) (c : ℂ) :
    canonicalPsiInv pt hsim (0, Function.update 0 ⟨i, hi⟩ c, 0) =
      (-(i ^ 2 * deriv (deriv (evalLambda pt)) i)⁻¹ * c) •
        duDiscreteRep pt i (lambdaCritSet_subset_one_lt_norm pt i hi) := by
  obtain ⟨_, _, hm1, hm0⟩ := blam'_mul_ratLambda pt hi
  rw [duDiscreteRep_def]
  refine canonicalPsiInv_single_aux pt hsim _ (by simp [psiQ]) ?_ hm1 hm0
  dsimp only [muY]
  have hsum2 :
      (∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
        ((j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
          (0 : barLambdaCritSet pt → ℂ)
            ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩) •
          (coordZ * ratDivZSub j.1
            (barLambdaCritSet_subset_norm_lt_one pt j.1
              ((finite_barLambdaCritSet pt).mem_toFinset.mp j.2)).2.ne)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp
  rw [hsum2, add_zero,
    Finset.sum_eq_single_of_mem ⟨i, (finite_lambdaCritSet pt).mem_toFinset.mpr hi⟩
      (Finset.mem_attach _ _) (fun k _ hne ↦ by
        have hne' :
            (⟨k.1, (finite_lambdaCritSet pt).mem_toFinset.mp k.2⟩ : lambdaCritSet pt) ≠
              ⟨i, hi⟩ :=
          fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : lambdaCritSet pt → ℂ) h))
        simp [Function.update_of_ne hne'])]
  simp

/-- Explicit inverse image of a discrete interior basis vector under `Ψ⁻¹`. -/
theorem canonicalPsiInv_singleBarDiscrete (pt : WCoordM0) (hsim : SimpleCritPts pt)
    {j : ℂ} (hj : j ∈ barLambdaCritSet pt) (c : ℂ) :
    canonicalPsiInv pt hsim (0, 0, Function.update 0 ⟨j, hj⟩ c) =
      ((j ^ 2 * deriv (deriv (evalBarLambda pt)) j)⁻¹ * c) •
        dBarUDiscreteRep pt j
          ⟨(mem_barLambdaCritSet_iff.mp hj).1,
            (barLambdaCritSet_subset_norm_lt_one pt j hj).2⟩ := by
  obtain ⟨_, _, hm1, hm0⟩ := blam'_mul_ratBarLambda pt hj
  rw [dBarUDiscreteRep_def]
  refine canonicalPsiInv_single_aux pt hsim _ (by simp [psiQ]) ?_ hm1 hm0
  dsimp only [muY]
  rw [Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add,
    Finset.sum_eq_single_of_mem ⟨j, (finite_barLambdaCritSet pt).mem_toFinset.mpr hj⟩
      (Finset.mem_attach _ _) (fun k _ hne ↦ by
        have hne' : (⟨k.1, (finite_barLambdaCritSet pt).mem_toFinset.mp k.2⟩ :
            barLambdaCritSet pt) ≠ ⟨j, hj⟩ :=
          fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : barLambdaCritSet pt → ℂ) h))
        simp [Function.update_of_ne hne'])]
  simp

/-! ### §3.2 & §3.5 Diagonal form `U = Ψ 𝒰 Ψ⁻¹` (Corollary 3.4 / `cor:representation`) -/

/-- Diagonal multiplication operator `U` on `PsiCodomain pt` with eigenvalues `(u_z, u_i, ū_j)`. -/
def canonicalU (pt : WCoordM0) : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt where
  toFun Y := (continuousUCircle pt * Y.1, fun z ↦ critValU pt z.1 * Y.2.1 z,
    fun z ↦ critValBarU pt z.1 * Y.2.2 z)
  map_add' _ _ := Prod.ext (mul_add _ _ _)
    (Prod.ext (funext fun _ ↦ mul_add _ _ _) (funext fun _ ↦ mul_add _ _ _))
  map_smul' _ _ := Prod.ext (mul_smul_comm _ _ _)
    (Prod.ext (funext fun _ ↦ by simp [mul_left_comm]) (funext fun _ ↦ by simp [mul_left_comm]))

@[simp] theorem canonicalU_apply (pt : WCoordM0) (Y : PsiCodomain pt) :
    canonicalU pt Y = (continuousUCircle pt * Y.1, fun z ↦ critValU pt z.1 * Y.2.1 z,
      fun z ↦ critValBarU pt z.1 * Y.2.2 z) := (rfl)

/-- Intertwining identity `Ψ (𝒰 X) = U (Ψ X)` on `TodaWTangent`. -/
theorem canonicalPsi_opU (pt : WCoordM0) (X : TodaWTangent) :
    canonicalPsi pt (opU pt X) = canonicalU pt (canonicalPsi pt X) := by
  refine Prod.ext (evalCircle_ext fun p hp ↦ ?_)
    (Prod.ext (funext fun z ↦ duDiscrete_opU pt z.2 X) (funext fun z ↦ dBarUDiscrete_opU pt z.2 X))
  rw [evalCircle_canonicalPsi_fst pt (opU pt X) hp, dCanonicalCoord_opU pt hp X,
    continuousU_eq_continuousUCircle pt p, canonicalU_apply, evalCircle_mul,
    evalCircle_canonicalPsi_fst pt X hp]

/-- Diagonalization `Ψ (𝒰 (Ψ⁻¹ Y)) = U Y` of the Euler multiplication operator `𝒰`
(Corollary 3.4 / `cor:representation`). -/
theorem cor_representation (pt : WCoordM0) (hsim : SimpleCritPts pt) (Y : PsiCodomain pt) :
    canonicalPsi pt (opU pt (canonicalPsiInv pt hsim Y)) = canonicalU pt Y := by
  rw [canonicalPsi_opU, canonicalPsi_comp_canonicalPsiInv]

/-- Equivalent intertwining form `𝒰 (Ψ⁻¹ Y) = Ψ⁻¹ (U Y)`. -/
theorem opU_canonicalPsiInv (pt : WCoordM0) (hsim : SimpleCritPts pt) (Y : PsiCodomain pt) :
    opU pt (canonicalPsiInv pt hsim Y) = canonicalPsiInv pt hsim (canonicalU pt Y) :=
  canonicalPsi_injective pt hsim (by rw [cor_representation, canonicalPsi_comp_canonicalPsiInv])

end Papers.arxiv_2203_13142
