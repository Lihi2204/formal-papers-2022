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

public import Papers.arxiv_2203_13142.CanonicalCoordinates
public import Papers.arxiv_2203_13142.CanonicalSpectrum
public import Papers.arxiv_2203_13142.CanonicalMetric
import Mathlib.Analysis.Calculus.DSlope

/-!
# Formal Exponential Solutions of the Dubrovin Equation

This module formalizes Section 5 (`sec:formalsolutions`) of `arXiv:2203.13142v1`:
1. Formal exponential series solutions to the generalized and representable Dubrovin equations
   at `ζ = ∞` and their compatibility via `η_*` (`Eq. (5.2)–(5.7)`, `(5.10)–(5.12)`,
   `(5.23)–(5.24)`).
2. Vanishing of the diagonal discrete entries of `V = Ψ 𝒱 Ψ⁻¹` (`Lemma 5.2`, `eqn:Vantidiag1`–
   `eqn:Vantidiag2`).
3. Existence and uniqueness of discrete representable formal solutions and explicit left-inverse
   parametrization of continuous formal solutions (`Proposition 5.1`, `Remarks 5.3–5.4`,
   `Eq. (5.20)–(5.28)`), including the sharp non-coalescence hypotheses.
   (Non-vacuity at `λ̂₀ = (z, 0, 1)` and the coalescence counterexample in `M₀` live in
   `Papers/arxiv_2203_13142/FormalCounterexample.lean`.)

## Source correspondence

* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §5 (`sec:formalsolutions`, lines 938–1103,
  `prop:formal`, `eqn:Vantidiag1`–`eqn:Vantidiag2`, `eqn:Ansatzformal`–`eqn:functionalsformal`,
  `eqn:solutionrecursivestep`, Remarks 5.3–5.4).

## Formalization notes

See `Papers/arxiv_2203_13142/README.md` (`## Formalization Notes`, Note 2).
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set TauCeti Topology TopologicalSpace
open scoped Real ENNReal

/-! ### §5.1 Formal exponential Dubrovin recursions and `η_*` compatibility -/

/-- Formal exponential series recursion `⟨r_0, (μ - 𝒰) X⟩ = 0` and
`⟨r_{k+1}, (μ - 𝒰) X⟩ = ⟨r_k, (k - 𝒱) X⟩` for `ξ(ζ) = e^{ζ μ} ∑_{k ≥ 0} r_k ζ^{-k}` in
`T*_{λ̂} M` (`Eq. (5.23)–(5.24)`). -/
def IsFormalDubrovinCotangent (pt : WCoordM0) (μ : ℂ) (r : ℕ → TodaCotangent) : Prop :=
  (∀ X : TodaWTangent,
    r 0 (((μ • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) X) = 0) ∧
    ∀ k : ℕ, ∀ X : TodaWTangent,
      r (k + 1) (((μ • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) X) =
        r k (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X)

theorem isFormalDubrovinCotangent_iff (pt : WCoordM0) (μ : ℂ) (r : ℕ → TodaCotangent) :
    IsFormalDubrovinCotangent pt μ r ↔
      (∀ X : TodaWTangent,
        r 0 (((μ • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) X) = 0) ∧
        ∀ k : ℕ, ∀ X : TodaWTangent,
          r (k + 1) (((μ • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) X) =
            r k (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) :=
  Iff.rfl

/-- Formal exponential series recursion `(μ - 𝒰) Y_0 = 0` and `(μ - 𝒰) Y_{k+1} = (k + 𝒱) Y_k`
for representable formal solutions `Y(ζ) = e^{ζ μ} ∑_{k ≥ 0} Y_k ζ^{-k}` (`Eq. (5.5)–(5.7)`). -/
def IsFormalRepDubrovin (pt : WCoordM0) (μ : ℂ) (Y : ℕ → TodaWTangent) : Prop :=
  ((μ • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) (Y 0) = 0 ∧
    ∀ k : ℕ, ((μ • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) (Y (k + 1)) =
      (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) + opV pt)) (Y k)

theorem isFormalRepDubrovin_iff (pt : WCoordM0) (μ : ℂ) (Y : ℕ → TodaWTangent) :
    IsFormalRepDubrovin pt μ Y ↔
      ((μ • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) (Y 0) = 0 ∧
        ∀ k : ℕ, ((μ • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) (Y (k + 1)) =
          (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) + opV pt)) (Y k) :=
  Iff.rfl

/-- Compatibility of formal cotangent and representable recursions via `η_*` (`opU_symm` and
`opV_antisymm`). -/
theorem isFormalDubrovinCotangent_metricToCotangent_iff (pt : WCoordM0) (μ : ℂ)
    (Y : ℕ → TodaWTangent) :
    IsFormalDubrovinCotangent pt μ (fun k ↦ metricToCotangent pt (Y k)) ↔
      IsFormalRepDubrovin pt μ Y := by
  rw [isFormalDubrovinCotangent_iff, isFormalRepDubrovin_iff]
  have hU : ∀ W X : TodaWTangent,
      metricToCotangent pt W (((μ • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) X) =
        todaMetric pt (((μ • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) W) X :=
    fun W X ↦ by
      simp only [metricToCotangent_def, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul, map_sub, map_smul]
      rw [opU_symm]
  have hV : ∀ (k : ℕ) (W X : TodaWTangent),
      metricToCotangent pt W
          (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt) X) =
        todaMetric pt
          (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) + opV pt) W) X :=
    fun k W X ↦ by
      simp only [metricToCotangent_def, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, map_sub, map_add, map_smul]
      linear_combination -opV_antisymm pt W X
  simp_rw [hU, hV]
  refine and_congr
    ⟨fun h0 ↦ todaMetric_nondegenerate pt h0, fun h0 X ↦ by rw [h0, map_zero, LinearMap.zero_apply]⟩
    (forall_congr' fun k ↦ ⟨fun hk ↦ sub_eq_zero.mp (todaMetric_nondegenerate pt fun X ↦ by
        rw [map_sub, LinearMap.sub_apply, hk X, sub_self]),
      fun hk X ↦ by rw [hk]⟩)

/-! ### §5.2 Canonical grading operator `V = Ψ 𝒱 Ψ⁻¹` and Lemma 5.2 -/

/-- Grading operator `V = Ψ 𝒱 Ψ⁻¹` in canonical coordinates `ℋ(S¹) ⊕ ℂ^n ⊕ ℂ^{n̄}`. -/
def canonicalV (pt : WCoordM0) (hsim : SimpleCritPts pt) :
    PsiCodomain pt →ₗ[ℂ] PsiCodomain pt :=
  (canonicalPsi pt).comp ((opV pt).comp (canonicalPsiInv pt hsim))

theorem canonicalV_def (pt : WCoordM0) (hsim : SimpleCritPts pt) :
    canonicalV pt hsim = (canonicalPsi pt).comp ((opV pt).comp (canonicalPsiInv pt hsim)) :=
  (rfl)

@[simp] theorem canonicalV_apply (pt : WCoordM0) (hsim : SimpleCritPts pt) (Y : PsiCodomain pt) :
    canonicalV pt hsim Y = canonicalPsi pt (opV pt (canonicalPsiInv pt hsim Y)) :=
  (rfl)

/-- Canonical-coordinate formal Dubrovin recursion `(μ - U) Z_0 = 0`,
`(μ - U) Z_{k+1} = (k + V) Z_k` (`Eq. (5.11)–(5.12)`). -/
def IsFormalCanonicalDubrovin (pt : WCoordM0) (hsim : SimpleCritPts pt) (μ : ℂ)
    (Z : ℕ → PsiCodomain pt) : Prop :=
  ((μ • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt)) (Z 0) = 0 ∧
    ∀ k : ℕ, ((μ • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
        (Z (k + 1)) =
      (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) + canonicalV pt hsim)) (Z k)

theorem isFormalCanonicalDubrovin_iff (pt : WCoordM0) (hsim : SimpleCritPts pt) (μ : ℂ)
    (Z : ℕ → PsiCodomain pt) :
    IsFormalCanonicalDubrovin pt hsim μ Z ↔
      ((μ • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt)) (Z 0) = 0 ∧
        ∀ k : ℕ, ((μ • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
            (Z (k + 1)) =
          (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
            canonicalV pt hsim)) (Z k) :=
  Iff.rfl

/-- Equivalence between `IsFormalRepDubrovin` on `TodaWTangent` and `IsFormalCanonicalDubrovin`
on `PsiCodomain pt` under `Ψ`. -/
theorem isFormalRepDubrovin_iff_canonical (pt : WCoordM0) (hsim : SimpleCritPts pt) (μ : ℂ)
    (Y : ℕ → TodaWTangent) :
    IsFormalRepDubrovin pt μ Y ↔
      IsFormalCanonicalDubrovin pt hsim μ (fun k ↦ canonicalPsi pt (Y k)) := by
  have hU : ∀ W : TodaWTangent,
      canonicalPsi pt (((μ • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) W) =
        ((μ • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
          (canonicalPsi pt W) := fun W ↦ by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      canonicalPsi_opU]
  have hV : ∀ (k : ℕ) (W : TodaWTangent),
      canonicalPsi pt
          (((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) + opV pt) W) =
        (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) + canonicalV pt hsim))
          (canonicalPsi pt W) := fun k W ↦ by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      canonicalV_apply, canonicalPsiInv_comp_canonicalPsi]
  rw [isFormalRepDubrovin_iff, isFormalCanonicalDubrovin_iff]
  refine and_congr
    ⟨fun h0 ↦ by rw [← hU, h0, map_zero],
      fun h0 ↦ canonicalPsi_injective pt hsim (by rw [hU, h0, map_zero])⟩
    (forall_congr' fun k ↦ ⟨fun hk ↦ by rw [← hU, hk, hV],
      fun hk ↦ canonicalPsi_injective pt hsim (by rw [hU, hk, hV])⟩)

private lemma todaMetric_self_opV_eq_zero (pt : WCoordM0) (R : TodaWTangent) :
    todaMetric pt R (opV pt R) = 0 := by
  have h1 := opV_antisymm pt R R
  rw [todaMetric_symm pt (opV pt R) R] at h1
  have h2 : (2 : ℂ) * todaMetric pt R (opV pt R) = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Lemma 5.2, part 1 (`eqn:Vantidiag1`): the `i`-th discrete exterior diagonal entry of
`V = Ψ 𝒱 Ψ⁻¹` vanishes: `(V(0, e_i, 0))_i = 0`. -/
theorem canonicalV_singleDiscrete_diag (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z : lambdaCritSet pt) :
    (canonicalV pt hsim (0, Function.update 0 z 1, 0)).2.1 z = 0 := by
  rw [canonicalV_apply, canonicalPsiInv_singleDiscrete pt hsim z.2 1, map_smul,
    canonicalPsi_snd_fst, map_smul, smul_eq_mul,
    ← metricToCotangent_duDiscreteRep pt (lambdaCritSet_subset_one_lt_norm pt z.1 z.2),
    metricToCotangent_def, todaMetric_self_opV_eq_zero, mul_zero]

/-- Lemma 5.2, part 2 (`eqn:Vantidiag2`): the `j`-th discrete interior diagonal entry of
`V = Ψ 𝒱 Ψ⁻¹` vanishes: `(V(0, 0, e_j))_j = 0`. -/
theorem canonicalV_singleBarDiscrete_diag (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z : barLambdaCritSet pt) :
    (canonicalV pt hsim (0, 0, Function.update 0 z 1)).2.2 z = 0 := by
  rw [canonicalV_apply, canonicalPsiInv_singleBarDiscrete pt hsim z.2 1, map_smul,
    canonicalPsi_snd_snd, map_smul, smul_eq_mul,
    ← metricToCotangent_dBarUDiscreteRep pt
      ⟨(mem_barLambdaCritSet_iff.mp z.2).1, (barLambdaCritSet_subset_norm_lt_one pt z.1 z.2).2⟩,
    metricToCotangent_def, todaMetric_self_opV_eq_zero, mul_zero]

/-! ### §5.3 Proposition 5.1(1)–(2): Discrete formal solutions (sharp non-coalescence repair) -/

/-- Non-coalescence condition for a discrete eigenvalue `μ`: `μ` is distinct from all continuous
eigenvalues `u_p` (`p ∈ S¹`), and occurs with multiplicity at most `1` among all discrete
eigenvalues `u_i` and `ū_j`. -/
def IsSimpleDiscreteEigenvalue (pt : WCoordM0) (μ : ℂ) : Prop :=
  (∀ p ∈ unitCircle, continuousU pt p ≠ μ) ∧
    (∀ z₁ ∈ lambdaCritSet pt, ∀ z₂ ∈ lambdaCritSet pt,
      critValU pt z₁ = μ → critValU pt z₂ = μ → z₁ = z₂) ∧
    (∀ w₁ ∈ barLambdaCritSet pt, ∀ w₂ ∈ barLambdaCritSet pt,
      critValBarU pt w₁ = μ → critValBarU pt w₂ = μ → w₁ = w₂) ∧
    (∀ z ∈ lambdaCritSet pt, ∀ w ∈ barLambdaCritSet pt,
      critValU pt z = μ → critValBarU pt w = μ → False)

theorem isSimpleDiscreteEigenvalue_iff (pt : WCoordM0) (μ : ℂ) :
    IsSimpleDiscreteEigenvalue pt μ ↔
      (∀ p ∈ unitCircle, continuousU pt p ≠ μ) ∧
        (∀ z₁ ∈ lambdaCritSet pt, ∀ z₂ ∈ lambdaCritSet pt,
          critValU pt z₁ = μ → critValU pt z₂ = μ → z₁ = z₂) ∧
        (∀ w₁ ∈ barLambdaCritSet pt, ∀ w₂ ∈ barLambdaCritSet pt,
          critValBarU pt w₁ = μ → critValBarU pt w₂ = μ → w₁ = w₂) ∧
        (∀ z ∈ lambdaCritSet pt, ∀ w ∈ barLambdaCritSet pt,
          critValU pt z = μ → critValBarU pt w = μ → False) :=
  Iff.rfl

private lemma nonvanishing_sub_continuousUCircle {pt : WCoordM0} {μ : ℂ}
    (hcont : ∀ p ∈ unitCircle, continuousU pt p ≠ μ) :
    IsNonvanishingOnCircle (algebraMap ℂ HolomorphicCircle μ - continuousUCircle pt) :=
  isNonvanishingOnCircle_iff.mpr fun p hp ↦ by
    rw [evalCircle_sub, evalCircle_algebraMap _ hp, ← continuousU_eq_continuousUCircle pt p]
    exact sub_ne_zero.mpr (hcont p hp).symm

private lemma divCircle_mul_cancel_left (f : HolomorphicCircle) {g : HolomorphicCircle}
    (hg : IsNonvanishingOnCircle g) : divCircle (g * f) g = f := by
  rw [mul_comm, divCircle_def, mul_assoc, mul_invCircle_cancel hg, mul_one]

private def basisLambdaPsi (pt : WCoordM0) (z_i : lambdaCritSet pt) : PsiCodomain pt :=
  ((0 : HolomorphicCircle), Function.update 0 z_i (1 : ℂ), (0 : barLambdaCritSet pt → ℂ))

private def basisBarLambdaPsi (pt : WCoordM0) (z_j : barLambdaCritSet pt) : PsiCodomain pt :=
  ((0 : HolomorphicCircle), (0 : lambdaCritSet pt → ℂ), Function.update 0 z_j (1 : ℂ))

private def discreteLambdaSection (pt : WCoordM0) (z_i : lambdaCritSet pt) (B : PsiCodomain pt) :
    PsiCodomain pt :=
  let μ := critValU pt z_i.1
  (divCircle B.1 (algebraMap ℂ HolomorphicCircle μ - continuousUCircle pt),
   fun z ↦ if z = z_i then 0 else (μ - critValU pt z.1)⁻¹ * B.2.1 z,
   fun w ↦ (μ - critValBarU pt w.1)⁻¹ * B.2.2 w)

private lemma discreteLambdaSection_coord (pt : WCoordM0) (z_i : lambdaCritSet pt)
    (B : PsiCodomain pt) : (discreteLambdaSection pt z_i B).2.1 z_i = 0 := by
  simp [discreteLambdaSection]

private lemma sub_canonicalU_discreteLambdaSection (pt : WCoordM0) (z_i : lambdaCritSet pt)
    (hdisc : IsSimpleDiscreteEigenvalue pt (critValU pt z_i.1)) {B : PsiCodomain pt}
    (hB : B.2.1 z_i = 0) :
    ((critValU pt z_i.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
      (discreteLambdaSection pt z_i B) = B := by
  classical
  refine Prod.ext ?_ (Prod.ext (funext fun z ↦ ?_) (funext fun w ↦ ?_))
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.fst_sub,
      Prod.smul_fst, canonicalU_apply, discreteLambdaSection, Algebra.smul_def, ← sub_mul]
    exact mul_divCircle_cancel B.1 (nonvanishing_sub_continuousUCircle hdisc.1)
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
      Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, canonicalU_apply,
      discreteLambdaSection, smul_eq_mul, ← sub_mul]
    dsimp only
    by_cases hz : z = z_i
    · subst hz; simp [hB]
    · have hne : critValU pt z_i.1 - critValU pt z.1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hz (Subtype.ext (hdisc.2.1 z.1 z.2 z_i.1 z_i.2 h.symm rfl))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
      Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, canonicalU_apply, discreteLambdaSection,
      smul_eq_mul]
    rw [← sub_mul]
    have hne : critValU pt z_i.1 - critValBarU pt w.1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hdisc.2.2.2 z_i.1 z_i.2 w.1 w.2 rfl h.symm
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private lemma eq_of_sub_canonicalU_lambda_eq {pt : WCoordM0} {z_i : lambdaCritSet pt}
    (hdisc : IsSimpleDiscreteEigenvalue pt (critValU pt z_i.1)) {W₁ W₂ : PsiCodomain pt}
    (heq : ((critValU pt z_i.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
        canonicalU pt)) W₁ =
      ((critValU pt z_i.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
        canonicalU pt)) W₂) :
    W₁ - W₂ = (W₁.2.1 z_i - W₂.2.1 z_i) • basisLambdaPsi pt z_i := by
  classical
  have h0 : ((critValU pt z_i.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
      canonicalU pt)) (W₁ - W₂) = 0 := by rw [map_sub, heq, sub_self]
  refine Prod.ext ?_ (Prod.ext (funext fun z ↦ ?_) (funext fun w ↦ ?_))
  · have hf := congrArg Prod.fst h0
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.fst_sub,
      Prod.smul_fst, canonicalU_apply, Prod.fst_zero, Algebra.smul_def, ← sub_mul] at hf
    have hmul := congrArg (fun g ↦ divCircle g (algebraMap ℂ HolomorphicCircle
      (critValU pt z_i.1) - continuousUCircle pt)) hf
    rw [divCircle_mul_cancel_left _ (nonvanishing_sub_continuousUCircle hdisc.1),
      zero_divCircle] at hmul
    simpa [basisLambdaPsi] using hmul
  · simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Prod.smul_snd, Prod.smul_fst,
      Pi.smul_apply, smul_eq_mul, basisLambdaPsi]
    by_cases hz : z = z_i
    · subst hz; simp
    · have hf := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.1) h0) z
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
        Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, canonicalU_apply,
        Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, smul_eq_mul, ← sub_mul] at hf
      have hne : critValU pt z_i.1 - critValU pt z.1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hz (Subtype.ext (hdisc.2.1 z.1 z.2 z_i.1 z_i.2 h.symm rfl))
      have hres := (mul_eq_zero.mp hf).resolve_left hne
      simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply] at hres
      simp [hz, hres]
  · simp only [Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      basisLambdaPsi, Pi.zero_apply, mul_zero]
    have hf := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.2) h0) w
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
      Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, canonicalU_apply, Prod.snd_zero, Pi.zero_apply,
      smul_eq_mul] at hf
    rw [← sub_mul] at hf
    have hne : critValU pt z_i.1 - critValBarU pt w.1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hdisc.2.2.2 z_i.1 z_i.2 w.1 w.2 rfl h.symm
    have hres := (mul_eq_zero.mp hf).resolve_left hne
    simpa only [Prod.snd_sub, Pi.sub_apply] using hres

private def canonicalLambdaFormalSeq (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z_i : lambdaCritSet pt) (c₀ : ℂ) : ℕ → PsiCodomain pt
  | 0 => c₀ • basisLambdaPsi pt z_i
  | k + 1 =>
    let prev := canonicalLambdaFormalSeq pt hsim z_i c₀ k
    let W := (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
      canonicalV pt hsim)) prev
    let R := discreteLambdaSection pt z_i W
    let a := -((k + 1 : ℂ))⁻¹ * (canonicalV pt hsim R).2.1 z_i
    R + a • basisLambdaPsi pt z_i

private lemma canonicalLambdaFormalSeq_zero (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z_i : lambdaCritSet pt) (c₀ : ℂ) :
    canonicalLambdaFormalSeq pt hsim z_i c₀ 0 = c₀ • basisLambdaPsi pt z_i := rfl

private lemma canonicalLambdaFormalSeq_succ (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z_i : lambdaCritSet pt) (c₀ : ℂ) (k : ℕ) :
    let prev := canonicalLambdaFormalSeq pt hsim z_i c₀ k
    let W := (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
      canonicalV pt hsim)) prev
    let R := discreteLambdaSection pt z_i W
    let a := -((k + 1 : ℂ))⁻¹ * (canonicalV pt hsim R).2.1 z_i
    canonicalLambdaFormalSeq pt hsim z_i c₀ (k + 1) = R + a • basisLambdaPsi pt z_i := rfl

private lemma canonicalLambdaFormalSeq_spec (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z_i : lambdaCritSet pt) (hdisc : IsSimpleDiscreteEigenvalue pt (critValU pt z_i.1))
    (c₀ : ℂ) :
    IsFormalCanonicalDubrovin pt hsim (critValU pt z_i.1)
        (canonicalLambdaFormalSeq pt hsim z_i c₀) ∧
      canonicalLambdaFormalSeq pt hsim z_i c₀ 0 = c₀ • basisLambdaPsi pt z_i := by
  let e_i : PsiCodomain pt := basisLambdaPsi pt z_i
  let Z := canonicalLambdaFormalSeq pt hsim z_i c₀
  have he_coord : e_i.2.1 z_i = 1 := by simp [e_i, basisLambdaPsi]
  have he_ker : ((critValU pt z_i.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
      canonicalU pt)) e_i = 0 := by
    refine Prod.ext (by simp [e_i, basisLambdaPsi, canonicalU_apply])
      (Prod.ext (funext fun z ↦ ?_)
        (funext fun _ ↦ by simp [e_i, basisLambdaPsi, canonicalU_apply]))
    simp only [e_i, basisLambdaPsi, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
      canonicalU_apply, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, smul_eq_mul]
    by_cases hz : z = z_i
    · subst hz; simp
    · simp [hz]
  have hcomp : ∀ k : ℕ,
      (k : ℂ) * (Z k).2.1 z_i +
        (canonicalV pt hsim (Z k - (Z k).2.1 z_i • e_i)).2.1 z_i = 0 := by
    intro k; cases k with
    | zero =>
      have hZ0 : Z 0 = c₀ • e_i := canonicalLambdaFormalSeq_zero pt hsim z_i c₀
      have hsub : Z 0 - (Z 0).2.1 z_i • e_i = 0 := by
        rw [hZ0]; simp [e_i, basisLambdaPsi]
      rw [Nat.cast_zero, zero_mul, zero_add, hsub, map_zero, Prod.snd_zero, Prod.fst_zero,
        Pi.zero_apply]
    | succ k =>
      let prev := Z k
      let W := (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
        canonicalV pt hsim)) prev
      let R := discreteLambdaSection pt z_i W
      let a := -((k + 1 : ℂ))⁻¹ * (canonicalV pt hsim R).2.1 z_i
      have hZk : Z (k + 1) = R + a • e_i := canonicalLambdaFormalSeq_succ pt hsim z_i c₀ k
      have hcoord : (Z (k + 1)).2.1 z_i = a := by
        rw [hZk]; simp [R, discreteLambdaSection_coord, he_coord]
      have hsub : Z (k + 1) - (Z (k + 1)).2.1 z_i • e_i = R := by
        rw [hcoord, hZk, add_sub_cancel_right]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [hcoord] at hsub
      rw [hcoord, hsub]; dsimp [a]; push_cast; field_simp [hk1]; ring
  refine ⟨⟨by rw [canonicalLambdaFormalSeq_zero, map_smul, he_ker, smul_zero], fun k ↦ ?_⟩,
    canonicalLambdaFormalSeq_zero pt hsim z_i c₀⟩
  let W := (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
    canonicalV pt hsim)) (Z k)
  have hW : W.2.1 z_i = 0 := by
    have hsplit : Z k = (Z k - (Z k).2.1 z_i • e_i) + (Z k).2.1 z_i • e_i :=
      (sub_add_cancel _ _).symm
    have hVW : (canonicalV pt hsim (Z k)).2.1 z_i =
        (canonicalV pt hsim (Z k - (Z k).2.1 z_i • e_i)).2.1 z_i := by
      conv_lhs => rw [hsplit, map_add, map_smul]
      have hdiag : (canonicalV pt hsim e_i).2.1 z_i = 0 :=
        canonicalV_singleDiscrete_diag pt hsim z_i
      rw [Prod.snd_add, Prod.fst_add, Pi.add_apply, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply,
        hdiag, smul_zero, add_zero]
    dsimp [W]
    rw [hVW]
    exact hcomp k
  have hsucc : Z (k + 1) = discreteLambdaSection pt z_i W +
      (-((k + 1 : ℂ))⁻¹ * (canonicalV pt hsim (discreteLambdaSection pt z_i W)).2.1 z_i) • e_i :=
    canonicalLambdaFormalSeq_succ pt hsim z_i c₀ k
  change ((critValU pt z_i.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
    canonicalU pt)) (Z (k + 1)) = W
  rw [hsucc, map_add, map_smul, he_ker, smul_zero, add_zero,
    sub_canonicalU_discreteLambdaSection pt z_i hdisc hW]

private def discreteBarLambdaSection (pt : WCoordM0) (z_j : barLambdaCritSet pt)
    (B : PsiCodomain pt) : PsiCodomain pt :=
  let μ := critValBarU pt z_j.1
  (divCircle B.1 (algebraMap ℂ HolomorphicCircle μ - continuousUCircle pt),
   fun z ↦ (μ - critValU pt z.1)⁻¹ * B.2.1 z,
   fun w ↦ if w = z_j then 0 else (μ - critValBarU pt w.1)⁻¹ * B.2.2 w)

private lemma discreteBarLambdaSection_coord (pt : WCoordM0) (z_j : barLambdaCritSet pt)
    (B : PsiCodomain pt) : (discreteBarLambdaSection pt z_j B).2.2 z_j = 0 := by
  simp [discreteBarLambdaSection]

private lemma sub_canonicalU_discreteBarLambdaSection (pt : WCoordM0) (z_j : barLambdaCritSet pt)
    (hdisc : IsSimpleDiscreteEigenvalue pt (critValBarU pt z_j.1)) {B : PsiCodomain pt}
    (hB : B.2.2 z_j = 0) :
    ((critValBarU pt z_j.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
      (discreteBarLambdaSection pt z_j B) = B := by
  classical
  refine Prod.ext ?_ (Prod.ext (funext fun z ↦ ?_) (funext fun w ↦ ?_))
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.fst_sub,
      Prod.smul_fst, canonicalU_apply, discreteBarLambdaSection, Algebra.smul_def, ← sub_mul]
    exact mul_divCircle_cancel B.1 (nonvanishing_sub_continuousUCircle hdisc.1)
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
      Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, canonicalU_apply,
      discreteBarLambdaSection, smul_eq_mul, ← sub_mul]
    have hne : critValBarU pt z_j.1 - critValU pt z.1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hdisc.2.2.2 z.1 z.2 z_j.1 z_j.2 h.symm rfl
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
      Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, canonicalU_apply, discreteBarLambdaSection,
      smul_eq_mul]
    rw [← sub_mul]
    by_cases hw : w = z_j
    · subst hw; simp [hB]
    · have hne : critValBarU pt z_j.1 - critValBarU pt w.1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hw (Subtype.ext (hdisc.2.2.1 w.1 w.2 z_j.1 z_j.2 h.symm rfl))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private lemma eq_of_sub_canonicalU_barLambda_eq {pt : WCoordM0} {z_j : barLambdaCritSet pt}
    (hdisc : IsSimpleDiscreteEigenvalue pt (critValBarU pt z_j.1)) {W₁ W₂ : PsiCodomain pt}
    (heq : ((critValBarU pt z_j.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
        canonicalU pt)) W₁ =
      ((critValBarU pt z_j.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
        canonicalU pt)) W₂) :
    W₁ - W₂ = (W₁.2.2 z_j - W₂.2.2 z_j) • basisBarLambdaPsi pt z_j := by
  classical
  have h0 : ((critValBarU pt z_j.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
      canonicalU pt)) (W₁ - W₂) = 0 := by rw [map_sub, heq, sub_self]
  refine Prod.ext ?_ (Prod.ext (funext fun z ↦ ?_) (funext fun w ↦ ?_))
  · have hf := congrArg Prod.fst h0
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.fst_sub,
      Prod.smul_fst, canonicalU_apply, Prod.fst_zero, Algebra.smul_def, ← sub_mul] at hf
    have hmul := congrArg (fun g ↦ divCircle g (algebraMap ℂ HolomorphicCircle
      (critValBarU pt z_j.1) - continuousUCircle pt)) hf
    rw [divCircle_mul_cancel_left _ (nonvanishing_sub_continuousUCircle hdisc.1),
      zero_divCircle] at hmul
    simpa [basisBarLambdaPsi] using hmul
  · simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Prod.smul_snd, Prod.smul_fst,
      Pi.smul_apply, smul_eq_mul, basisBarLambdaPsi, Pi.zero_apply, mul_zero]
    have hf := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.1) h0) z
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
      Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, canonicalU_apply,
      Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, smul_eq_mul, ← sub_mul] at hf
    have hne : critValBarU pt z_j.1 - critValU pt z.1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hdisc.2.2.2 z.1 z.2 z_j.1 z_j.2 h.symm rfl
    have hres := (mul_eq_zero.mp hf).resolve_left hne
    simpa only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply] using hres
  · simp only [Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      basisBarLambdaPsi]
    by_cases hw : w = z_j
    · subst hw; simp
    · have hf := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.2) h0) w
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
        Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, canonicalU_apply, Prod.snd_zero, Pi.zero_apply,
        smul_eq_mul] at hf
      rw [← sub_mul] at hf
      have hne : critValBarU pt z_j.1 - critValBarU pt w.1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hw (Subtype.ext (hdisc.2.2.1 w.1 w.2 z_j.1 z_j.2 h.symm rfl))
      have hres := (mul_eq_zero.mp hf).resolve_left hne
      simp [hw, hres]

private def canonicalBarLambdaFormalSeq (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z_j : barLambdaCritSet pt) (c₀ : ℂ) : ℕ → PsiCodomain pt
  | 0 => c₀ • basisBarLambdaPsi pt z_j
  | k + 1 =>
    let prev := canonicalBarLambdaFormalSeq pt hsim z_j c₀ k
    let W := (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
      canonicalV pt hsim)) prev
    let R := discreteBarLambdaSection pt z_j W
    let a := -((k + 1 : ℂ))⁻¹ * (canonicalV pt hsim R).2.2 z_j
    R + a • basisBarLambdaPsi pt z_j

private lemma canonicalBarLambdaFormalSeq_zero (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z_j : barLambdaCritSet pt) (c₀ : ℂ) :
    canonicalBarLambdaFormalSeq pt hsim z_j c₀ 0 = c₀ • basisBarLambdaPsi pt z_j := rfl

private lemma canonicalBarLambdaFormalSeq_succ (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z_j : barLambdaCritSet pt) (c₀ : ℂ) (k : ℕ) :
    let prev := canonicalBarLambdaFormalSeq pt hsim z_j c₀ k
    let W := (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
      canonicalV pt hsim)) prev
    let R := discreteBarLambdaSection pt z_j W
    let a := -((k + 1 : ℂ))⁻¹ * (canonicalV pt hsim R).2.2 z_j
    canonicalBarLambdaFormalSeq pt hsim z_j c₀ (k + 1) = R + a • basisBarLambdaPsi pt z_j := rfl

private lemma canonicalBarLambdaFormalSeq_spec (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z_j : barLambdaCritSet pt) (hdisc : IsSimpleDiscreteEigenvalue pt (critValBarU pt z_j.1))
    (c₀ : ℂ) :
    IsFormalCanonicalDubrovin pt hsim (critValBarU pt z_j.1)
        (canonicalBarLambdaFormalSeq pt hsim z_j c₀) ∧
      canonicalBarLambdaFormalSeq pt hsim z_j c₀ 0 = c₀ • basisBarLambdaPsi pt z_j := by
  let e_j : PsiCodomain pt := basisBarLambdaPsi pt z_j
  let Z := canonicalBarLambdaFormalSeq pt hsim z_j c₀
  have he_coord : e_j.2.2 z_j = 1 := by simp [e_j, basisBarLambdaPsi]
  have he_ker : ((critValBarU pt z_j.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
      canonicalU pt)) e_j = 0 := by
    refine Prod.ext (by simp [e_j, basisBarLambdaPsi, canonicalU_apply])
      (Prod.ext (funext fun _ ↦ by simp [e_j, basisBarLambdaPsi, canonicalU_apply])
        (funext fun w ↦ ?_))
    simp only [e_j, basisBarLambdaPsi, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply,
      canonicalU_apply, Prod.snd_zero, Pi.zero_apply, smul_eq_mul]
    by_cases hw : w = z_j
    · subst hw; simp
    · simp [hw]
  have hcomp : ∀ k : ℕ,
      (k : ℂ) * (Z k).2.2 z_j +
        (canonicalV pt hsim (Z k - (Z k).2.2 z_j • e_j)).2.2 z_j = 0 := by
    intro k; cases k with
    | zero =>
      have hZ0 : Z 0 = c₀ • e_j := canonicalBarLambdaFormalSeq_zero pt hsim z_j c₀
      have hsub : Z 0 - (Z 0).2.2 z_j • e_j = 0 := by
        rw [hZ0]; simp [e_j, basisBarLambdaPsi]
      simp only [Nat.cast_zero, zero_mul, zero_add, hsub, map_zero, Prod.snd_zero, Pi.zero_apply]
    | succ k =>
      let prev := Z k
      let W := (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
        canonicalV pt hsim)) prev
      let R := discreteBarLambdaSection pt z_j W
      let a := -((k + 1 : ℂ))⁻¹ * (canonicalV pt hsim R).2.2 z_j
      have hZk : Z (k + 1) = R + a • e_j := canonicalBarLambdaFormalSeq_succ pt hsim z_j c₀ k
      have hcoord : (Z (k + 1)).2.2 z_j = a := by
        rw [hZk]; simp [R, discreteBarLambdaSection_coord, he_coord]
      have hsub : Z (k + 1) - (Z (k + 1)).2.2 z_j • e_j = R := by
        rw [hcoord, hZk, add_sub_cancel_right]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [hcoord] at hsub
      rw [hcoord, hsub]; dsimp [a]; push_cast; field_simp [hk1]; ring
  refine ⟨⟨by rw [canonicalBarLambdaFormalSeq_zero, map_smul, he_ker, smul_zero], fun k ↦ ?_⟩,
    canonicalBarLambdaFormalSeq_zero pt hsim z_j c₀⟩
  let W := (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
    canonicalV pt hsim)) (Z k)
  have hW : W.2.2 z_j = 0 := by
    have hsplit : Z k = (Z k - (Z k).2.2 z_j • e_j) + (Z k).2.2 z_j • e_j :=
      (sub_add_cancel _ _).symm
    have hVW : (canonicalV pt hsim (Z k)).2.2 z_j =
        (canonicalV pt hsim (Z k - (Z k).2.2 z_j • e_j)).2.2 z_j := by
      conv_lhs => rw [hsplit, map_add, map_smul]
      have hdiag : (canonicalV pt hsim e_j).2.2 z_j = 0 :=
        canonicalV_singleBarDiscrete_diag pt hsim z_j
      simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, hdiag, smul_zero,
        add_zero]
    dsimp [W]
    rw [hVW]
    exact hcomp k
  have hsucc : Z (k + 1) = discreteBarLambdaSection pt z_j W +
      (-((k + 1 : ℂ))⁻¹ * (canonicalV pt hsim (discreteBarLambdaSection pt z_j W)).2.2 z_j) • e_j :=
    canonicalBarLambdaFormalSeq_succ pt hsim z_j c₀ k
  change ((critValBarU pt z_j.1 • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
    canonicalU pt)) (Z (k + 1)) = W
  rw [hsucc, map_add, map_smul, he_ker, smul_zero, add_zero,
    sub_canonicalU_discreteBarLambdaSection pt z_j hdisc hW]

/-- Proposition 5.1, item (1) (`prop:formal`, `item:propformal1`) with sharp non-coalescence
repair: for each exterior critical point `z_i ∈ lambdaCritSet pt` whose eigenvalue `u_i` is simple
(`IsSimpleDiscreteEigenvalue pt (critValU pt z_i)`), there exists a unique representable formal
solution `Y : ℕ → TodaWTangent` to the Dubrovin equation with `η_*(Y_0) = du_i`. -/
theorem existsUnique_formalRepDubrovin_lambda (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z_i : lambdaCritSet pt) (hdisc : IsSimpleDiscreteEigenvalue pt (critValU pt z_i.1)) :
    ∃! Y : ℕ → TodaWTangent,
      IsFormalRepDubrovin pt (critValU pt z_i.1) Y ∧
        metricToCotangent pt (Y 0) = duDiscrete pt z_i.1 (mem_lambdaCritSet_iff.mp z_i.2).1 := by
  let c₀ : ℂ := -(z_i.1 ^ 2 * deriv (deriv (evalLambda pt)) z_i.1)
  have hz0 : z_i.1 ≠ 0 := by
    intro h; have h1 := (mem_lambdaCritSet_iff.mp z_i.2).1; rw [h] at h1; norm_num at h1
  let Z₀ := canonicalLambdaFormalSeq pt hsim z_i c₀
  obtain ⟨hZ₀_form, hZ₀_0⟩ := canonicalLambdaFormalSeq_spec pt hsim z_i hdisc c₀
  have hY0_rep : canonicalPsiInv pt hsim (Z₀ 0) =
      duDiscreteRep pt z_i.1 (lambdaCritSet_subset_one_lt_norm pt z_i.1 z_i.2) := by
    change canonicalPsiInv pt hsim (canonicalLambdaFormalSeq pt hsim z_i c₀ 0) = _
    have hsm : c₀ • basisLambdaPsi pt z_i = ((0, Function.update 0 z_i c₀, 0) : PsiCodomain pt) :=
      by
      refine Prod.ext (by simp [basisLambdaPsi]) (Prod.ext (funext fun z ↦ ?_)
        (by simp [basisLambdaPsi]))
      by_cases hz : z = z_i
      · subst hz; simp [basisLambdaPsi]
      · simp [basisLambdaPsi, hz]
    rw [hZ₀_0, hsm, canonicalPsiInv_singleDiscrete pt hsim z_i.2 c₀]
    dsimp [c₀]; field_simp [hz0, (simpleCritPts_iff.mp hsim).1 z_i.1 z_i.2]; simp
  refine ⟨fun k ↦ canonicalPsiInv pt hsim (Z₀ k), ⟨?_, ?_⟩, ?_⟩
  · rw [isFormalRepDubrovin_iff_canonical pt hsim]
    simpa only [canonicalPsi_comp_canonicalPsiInv] using hZ₀_form
  · dsimp only; rw [hY0_rep, metricToCotangent_duDiscreteRep]
  · intro Y ⟨hY_form, hY_0⟩
    have hY0_eq : Y 0 = canonicalPsiInv pt hsim (Z₀ 0) := by
      rw [hY0_rep]
      apply metricToCotangent_injective pt
      rw [hY_0, metricToCotangent_duDiscreteRep]
    have hZY : ∀ k : ℕ, canonicalPsi pt (Y k) = Z₀ k := by
      have hPsi_form := (isFormalRepDubrovin_iff_canonical pt hsim _ Y).mp hY_form
      intro k; induction k with
      | zero => rw [hY0_eq, canonicalPsi_comp_canonicalPsiInv]
      | succ k ih =>
        have hstep1 : ((critValU pt z_i.1 •
            (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
            (canonicalPsi pt (Y (k + 1))) =
            (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
              canonicalV pt hsim)) (canonicalPsi pt (Y k)) := hPsi_form.2 k
        have hstep2 := hZ₀_form.2 k
        rw [ih] at hstep1
        have hdiff := eq_of_sub_canonicalU_lambda_eq hdisc (hstep1.trans hstep2.symm)
        have hnext1 : ((critValU pt z_i.1 •
            (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
            (canonicalPsi pt (Y (k + 1 + 1))) =
            ((((k + 1 : ℕ) : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
              canonicalV pt hsim)) (canonicalPsi pt (Y (k + 1))) := hPsi_form.2 (k + 1)
        have hnext2 := hZ₀_form.2 (k + 1)
        have hsplit : canonicalPsi pt (Y (k + 1)) =
            Z₀ (k + 1) + ((canonicalPsi pt (Y (k + 1))).2.1 z_i - (Z₀ (k + 1)).2.1 z_i) •
              basisLambdaPsi pt z_i :=
          (add_sub_cancel (Z₀ (k + 1)) _).symm.trans (by rw [hdiff, add_comm])
        have hcoord_eq : (canonicalPsi pt (Y (k + 1))).2.1 z_i = (Z₀ (k + 1)).2.1 z_i := by
          have hc1 := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.1) hnext1) z_i
          have hc2 := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.1) hnext2) z_i
          rw [hsplit] at hc1
          have hker_eval : (((critValU pt z_i.1 •
              (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
              (canonicalPsi pt (Y (k + 1 + 1)))).2.1 z_i = 0 := by
            rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
              Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
              canonicalU_apply, smul_eq_mul, sub_self]
          have hker_eval2 : (((critValU pt z_i.1 •
              (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
              (Z₀ (k + 1 + 1))).2.1 z_i = 0 := by
            rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
              Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
              canonicalU_apply, smul_eq_mul, sub_self]
          rw [hker_eval] at hc1
          rw [hker_eval2] at hc2
          have hdiag : (canonicalV pt hsim (basisLambdaPsi pt z_i)).2.1 z_i = 0 :=
            canonicalV_singleDiscrete_diag pt hsim z_i
          have hb : (basisLambdaPsi pt z_i).2.1 z_i = 1 := by simp [basisLambdaPsi]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.id_apply, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
            Pi.add_apply, Pi.smul_apply, hdiag, hb, smul_eq_mul, mul_one, add_zero] at hc1
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_add,
            Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul] at hc2
          have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have hmul : ((k + 1 : ℕ) : ℂ) *
              ((canonicalPsi pt (Y (k + 1))).2.1 z_i - (Z₀ (k + 1)).2.1 z_i) = 0 := by
            linear_combination hc2 - hc1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk1)
        rw [hsplit, hcoord_eq, sub_self, zero_smul, add_zero]
    funext k
    rw [← hZY k, canonicalPsiInv_comp_canonicalPsi]

/-- Proposition 5.1, item (2) (`prop:formal`, `item:propformal2`) with sharp
non-coalescence repair: for each interior critical point `z_j ∈ barLambdaCritSet pt` whose
eigenvalue `ū_j` is simple (`IsSimpleDiscreteEigenvalue pt (critValBarU pt z_j)`), there exists a
unique representable formal solution `Y : ℕ → TodaWTangent` to the Dubrovin equation with
`η_*(Y_0) = dū_j`. -/
theorem existsUnique_formalRepDubrovin_barLambda (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (z_j : barLambdaCritSet pt) (hdisc : IsSimpleDiscreteEigenvalue pt (critValBarU pt z_j.1)) :
    ∃! Y : ℕ → TodaWTangent,
      IsFormalRepDubrovin pt (critValBarU pt z_j.1) Y ∧
        metricToCotangent pt (Y 0) =
          dBarUDiscrete pt z_j.1
            ⟨(mem_barLambdaCritSet_iff.mp z_j.2).1, (mem_barLambdaCritSet_iff.mp z_j.2).2.1⟩ := by
  let c₀ : ℂ := z_j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) z_j.1
  have hz0 : z_j.1 ≠ 0 := (mem_barLambdaCritSet_iff.mp z_j.2).1
  let Z₀ := canonicalBarLambdaFormalSeq pt hsim z_j c₀
  obtain ⟨hZ₀_form, hZ₀_0⟩ := canonicalBarLambdaFormalSeq_spec pt hsim z_j hdisc c₀
  have hY0_rep : canonicalPsiInv pt hsim (Z₀ 0) =
      dBarUDiscreteRep pt z_j.1
        ⟨hz0, (barLambdaCritSet_subset_norm_lt_one pt z_j.1 z_j.2).2⟩ := by
    change canonicalPsiInv pt hsim (canonicalBarLambdaFormalSeq pt hsim z_j c₀ 0) = _
    have hsm : c₀ • basisBarLambdaPsi pt z_j =
        ((0, 0, Function.update 0 z_j c₀) : PsiCodomain pt) := by
      refine Prod.ext (by simp [basisBarLambdaPsi]) (Prod.ext (by simp [basisBarLambdaPsi])
        (funext fun w ↦ ?_))
      by_cases hw : w = z_j
      · subst hw; simp [basisBarLambdaPsi]
      · simp [basisBarLambdaPsi, hw]
    rw [hZ₀_0, hsm, canonicalPsiInv_singleBarDiscrete pt hsim z_j.2 c₀]
    dsimp [c₀]; field_simp [hz0, (simpleCritPts_iff.mp hsim).2 z_j.1 z_j.2]; simp
  refine ⟨fun k ↦ canonicalPsiInv pt hsim (Z₀ k), ⟨?_, ?_⟩, ?_⟩
  · rw [isFormalRepDubrovin_iff_canonical pt hsim]
    simpa only [canonicalPsi_comp_canonicalPsiInv] using hZ₀_form
  · dsimp only; rw [hY0_rep, metricToCotangent_dBarUDiscreteRep]
  · intro Y ⟨hY_form, hY_0⟩
    have hY0_eq : Y 0 = canonicalPsiInv pt hsim (Z₀ 0) := by
      rw [hY0_rep]
      apply metricToCotangent_injective pt
      rw [hY_0, metricToCotangent_dBarUDiscreteRep]
    have hZY : ∀ k : ℕ, canonicalPsi pt (Y k) = Z₀ k := by
      have hPsi_form := (isFormalRepDubrovin_iff_canonical pt hsim _ Y).mp hY_form
      intro k; induction k with
      | zero => rw [hY0_eq, canonicalPsi_comp_canonicalPsiInv]
      | succ k ih =>
        have hstep1 : ((critValBarU pt z_j.1 •
            (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
            (canonicalPsi pt (Y (k + 1))) =
            (((k : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
              canonicalV pt hsim)) (canonicalPsi pt (Y k)) := hPsi_form.2 k
        have hstep2 := hZ₀_form.2 k
        rw [ih] at hstep1
        have hdiff := eq_of_sub_canonicalU_barLambda_eq hdisc (hstep1.trans hstep2.symm)
        have hnext1 : ((critValBarU pt z_j.1 •
            (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
            (canonicalPsi pt (Y (k + 1 + 1))) =
            ((((k + 1 : ℕ) : ℂ) • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) +
              canonicalV pt hsim)) (canonicalPsi pt (Y (k + 1))) := hPsi_form.2 (k + 1)
        have hnext2 := hZ₀_form.2 (k + 1)
        have hsplit : canonicalPsi pt (Y (k + 1)) =
            Z₀ (k + 1) + ((canonicalPsi pt (Y (k + 1))).2.2 z_j - (Z₀ (k + 1)).2.2 z_j) •
              basisBarLambdaPsi pt z_j :=
          (add_sub_cancel (Z₀ (k + 1)) _).symm.trans (by rw [hdiff, add_comm])
        have hcoord_eq : (canonicalPsi pt (Y (k + 1))).2.2 z_j = (Z₀ (k + 1)).2.2 z_j := by
          have hc1 := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.2) hnext1) z_j
          have hc2 := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.2) hnext2) z_j
          rw [hsplit] at hc1
          have hker_eval : (((critValBarU pt z_j.1 •
              (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
              (canonicalPsi pt (Y (k + 1 + 1)))).2.2 z_j = 0 := by
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
              Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, canonicalU_apply, smul_eq_mul, sub_self]
          have hker_eval2 : (((critValBarU pt z_j.1 •
              (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) - canonicalU pt))
              (Z₀ (k + 1 + 1))).2.2 z_j = 0 := by
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
              Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, canonicalU_apply, smul_eq_mul, sub_self]
          rw [hker_eval] at hc1
          rw [hker_eval2] at hc2
          have hdiag : (canonicalV pt hsim (basisBarLambdaPsi pt z_j)).2.2 z_j = 0 :=
            canonicalV_singleBarDiscrete_diag pt hsim z_j
          have hb : (basisBarLambdaPsi pt z_j).2.2 z_j = 1 := by simp [basisBarLambdaPsi]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.id_apply, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, hdiag,
            hb, smul_eq_mul, mul_one, add_zero] at hc1
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_add,
            Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc2
          have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have hmul : ((k + 1 : ℕ) : ℂ) *
              ((canonicalPsi pt (Y (k + 1))).2.2 z_j - (Z₀ (k + 1)).2.2 z_j) = 0 := by
            linear_combination hc2 - hc1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk1)
        rw [hsplit, hcoord_eq, sub_self, zero_smul, add_zero]
    funext k
    rw [← hZY k, canonicalPsiInv_comp_canonicalPsi]

/-! ### §5.4 Proposition 5.1(3) and Remarks 5.3–5.4: Continuous formal solutions -/

/-- Non-coalescence condition for a continuous eigenvalue `u_p`: `p ∈ S¹`, `u_p` is distinct from
all discrete eigenvalues `u_i`, `ū_j`, and `u_p` is attained on `S¹` uniquely at `p`. -/
def IsSimpleContinuousEigenvalue (pt : WCoordM0) (p : ℂ) : Prop :=
  p ∈ unitCircle ∧
    continuousU pt p ∉ critValU pt '' lambdaCritSet pt ∧
    continuousU pt p ∉ critValBarU pt '' barLambdaCritSet pt ∧
    ∀ q ∈ unitCircle, continuousU pt q = continuousU pt p → q = p

theorem isSimpleContinuousEigenvalue_iff (pt : WCoordM0) (p : ℂ) :
    IsSimpleContinuousEigenvalue pt p ↔
      p ∈ unitCircle ∧
        continuousU pt p ∉ critValU pt '' lambdaCritSet pt ∧
        continuousU pt p ∉ critValBarU pt '' barLambdaCritSet pt ∧
        ∀ q ∈ unitCircle, continuousU pt q = continuousU pt p → q = p :=
  Iff.rfl

/-- Continuous canonical-coordinate functional `du_p : TodaCotangent` for `p ∈ unitCircle`. -/
def duContinuous (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle) : TodaCotangent :=
  dCanonicalCoord pt p hp

theorem duContinuous_def (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle) :
    duContinuous pt hp = dCanonicalCoord pt p hp := (rfl)

@[simp] theorem duContinuous_apply (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle)
    (X : TodaWTangent) : duContinuous pt hp X = dCanonicalCoord pt p hp X := (rfl)

private lemma duContinuous_apply_basisV (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle) :
    duContinuous pt hp (0, 1, 0) = 1 := by
  simp [duContinuous_apply, dCanonicalCoord_apply]

private lemma mul_eq_zero_of_sub_continuousUCircle (pt : WCoordM0) (μ : ℂ) {X : HolomorphicCircle}
    (h : (algebraMap ℂ HolomorphicCircle μ - continuousUCircle pt) * X = 0) : X = 0 := by
  obtain ⟨φ, hφ, hf⟩ := holomorphicGerms.exists_ofFun_eq
    (algebraMap ℂ HolomorphicCircle μ - continuousUCircle pt)
  obtain ⟨ψ, hψ, hX⟩ := holomorphicGerms.exists_ofFun_eq X
  have hprod : holomorphicGerms.ofFun (φ * ψ) (hφ.mul hψ) =
      holomorphicGerms.ofFun (fun _ ↦ (0 : ℂ)) analyticOnNhd_const := by
    have hmul : holomorphicGerms.ofFun φ hφ * holomorphicGerms.ofFun ψ hψ =
        holomorphicGerms.ofFun (φ * ψ) (hφ.mul hψ) :=
      (holomorphicGerms.ofFun_mul φ ψ hφ hψ).symm
    rw [← hmul, hf, hX, h, ← map_zero (algebraMap ℂ HolomorphicCircle),
      ← holomorphicGerms.ofFun_const]
  have hzero := eventually_nhdsSet_iff_forall.mp ((holomorphicGerms.ofFun_eq_iff _ _).mp hprod)
  refine evalCircle_ext fun p hp ↦ ?_
  have hdne : deriv φ p ≠ 0 := by
    have h1 := evalCircle_derivCircle_continuousUCircle_ne_zero pt hp
    have h2 : derivCircle (algebraMap ℂ HolomorphicCircle μ - continuousUCircle pt) =
        -derivCircle (continuousUCircle pt) := by rw [map_sub, derivCircle_algebraMap, zero_sub]
    have h3 : evalCircle (derivCircle (algebraMap ℂ HolomorphicCircle μ - continuousUCircle pt)) p =
        deriv φ p := by rw [← hf, ← ofFunCircle_def, evalCircle_derivCircle_ofFunCircle _ _ hp]
    rw [h2, evalCircle_neg] at h3
    exact fun h0 ↦ h1 (by linear_combination -h3.trans h0)
  have hnot : ¬ (φ =ᶠ[𝓝 p] 0) := fun hev ↦ hdne (by simpa using hev.deriv_eq)
  have hne : ∀ᶠ z in 𝓝[≠] p, φ z ≠ 0 :=
    ((hφ p hp).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot
  have hψ0 : ∀ᶠ z in 𝓝[≠] p, ψ z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hzero p hp), hne] with z hz hφz
    exact (mul_eq_zero.mp hz).resolve_left hφz
  have hψp : ψ p = 0 :=
    tendsto_nhds_unique ((hψ p hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hψ0.mono fun _ h ↦ h.symm))
  rw [← hX, ← ofFunCircle_def, evalCircle_ofFunCircle _ _ hp, evalCircle_zero, hψp]

/-- Injectivity of `u_p - 𝒰` for `p ∈ S¹` when `u_p` does not coalesce with any discrete
eigenvalue. -/
theorem injective_sub_opU_continuousU (pt : WCoordM0) (hsim : SimpleCritPts pt) {p : ℂ}
    (hp : p ∈ unitCircle)
    (hdisc : continuousU pt p ∉ critValU pt '' lambdaCritSet pt ∧
      continuousU pt p ∉ critValBarU pt '' barLambdaCritSet pt) :
    Function.Injective ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) -
      opU pt)) := by
  rw [continuousU_eq_legendre pt hp] at hdisc ⊢
  set μ : ℂ := evalCircle (wCoordSigma pt) p * evalCircle pt.w p - evalLambda pt p
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro X hX; rw [LinearMap.mem_ker] at hX
  have hU : ((μ • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
      canonicalU pt)) (canonicalPsi pt X) = 0 := by
    have h := congrArg (canonicalPsi pt) hX
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      canonicalPsi_opU, map_zero] at h
    exact h
  refine canonicalPsi_injective pt hsim ((Prod.ext ?_ (Prod.ext (funext fun z ↦ ?_)
    (funext fun w ↦ ?_))).trans (map_zero _).symm)
  · have hf := congrArg Prod.fst hU
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.fst_sub,
      Prod.smul_fst, canonicalU_apply, Prod.fst_zero, Algebra.smul_def, ← sub_mul] at hf
    exact mul_eq_zero_of_sub_continuousUCircle pt μ hf
  · have hf := congrFun (congrArg (fun q : PsiCodomain pt ↦ q.2.1) hU) z
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
      Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, canonicalU_apply,
      Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, smul_eq_mul, ← sub_mul] at hf
    have hne : μ - critValU pt z.1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hdisc.1 ⟨z.1, z.2, h.symm⟩
    exact (mul_eq_zero.mp hf).resolve_left hne
  · have hf := congrFun (congrArg (fun q : PsiCodomain pt ↦ q.2.2) hU) w
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
      Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, canonicalU_apply, Prod.snd_zero, Pi.zero_apply,
      smul_eq_mul] at hf
    rw [← sub_mul] at hf
    have hne : μ - critValBarU pt w.1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hdisc.2 ⟨w.1, w.2, h.symm⟩
    exact (mul_eq_zero.mp hf).resolve_left hne

/-- Characterization `im(u_p - 𝒰) = ker(du_p)` (`Eq. (5.20)`). -/
theorem range_sub_opU_continuousU_eq_ker (pt : WCoordM0) (hsim : SimpleCritPts pt) {p : ℂ}
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p) :
    LinearMap.range ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) -
      opU pt)) = LinearMap.ker (duContinuous pt hp) := by
  ext X₀
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨W, rfl⟩
    simp only [duContinuous_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, smul_eq_mul, dCanonicalCoord_opU pt hp W, sub_self]
  · intro hker
    let Y := canonicalPsi pt X₀
    have hYp : evalCircle Y.1 p = 0 := by
      rw [evalCircle_canonicalPsi_fst pt X₀ hp]; exact hker
    obtain ⟨φ, hφ, hφ_eq⟩ := holomorphicGerms.exists_ofFun_eq Y.1
    obtain ⟨ψ, hψ, hψ_eq⟩ := holomorphicGerms.exists_ofFun_eq (continuousUCircle pt)
    have hφp : φ p = 0 := by
      simpa [← hφ_eq, ← ofFunCircle_def, evalCircle_ofFunCircle _ _ hp] using hYp
    have hψp : ψ p = continuousU pt p := by
      have h := congrArg (fun g ↦ evalCircle g p) hψ_eq
      rw [← ofFunCircle_def, evalCircle_ofFunCircle _ _ hp,
        ← continuousU_eq_continuousUCircle pt p] at h
      exact h
    have hdψ_ne : ∀ z ∈ unitCircle, dslope ψ p z ≠ 0 := fun z hz ↦ by
      by_cases hzp : z = p
      · subst hzp; rw [dslope_same]
        have h1 := evalCircle_derivCircle_continuousUCircle_ne_zero pt hp
        rw [← hψ_eq, ← ofFunCircle_def, evalCircle_derivCircle_ofFunCircle _ _ hp] at h1
        exact h1
      · rw [dslope_of_ne _ hzp, slope_def_field, hψp]
        have hψz : ψ z = continuousU pt z := by
          have h := congrArg (fun g ↦ evalCircle g z) hψ_eq
          rw [← ofFunCircle_def, evalCircle_ofFunCircle _ _ hz,
            ← continuousU_eq_continuousUCircle pt z] at h
          exact h
        rw [hψz]
        exact div_ne_zero (sub_ne_zero.mpr fun h ↦ hzp (hsimp.2.2.2 z hz h)) (sub_ne_zero.mpr hzp)
    let Q₁ : HolomorphicCircle :=
      ofFunCircle (fun z ↦ -dslope φ p z / dslope ψ p z)
        (((hφ.dslope p).neg).div (hψ.dslope p) hdψ_ne)
    let Z : PsiCodomain pt :=
      (Q₁, fun z ↦ (continuousU pt p - critValU pt z.1)⁻¹ * Y.2.1 z,
       fun w ↦ (continuousU pt p - critValBarU pt w.1)⁻¹ * Y.2.2 w)
    have hUZ : ((continuousU pt p • (LinearMap.id : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt) -
        canonicalU pt)) Z = Y := by
      refine Prod.ext (evalCircle_ext fun z hz ↦ ?_) (Prod.ext (funext fun z ↦ ?_)
        (funext fun w ↦ ?_))
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.fst_sub,
          Prod.smul_fst, canonicalU_apply, evalCircle_sub, evalCircle_smul, evalCircle_mul]
        have hψz : evalCircle (continuousUCircle pt) z = ψ z := by
          rw [← hψ_eq, ← ofFunCircle_def, evalCircle_ofFunCircle _ _ hz]
        have hφz : evalCircle Y.1 z = φ z := by
          rw [← hφ_eq, ← ofFunCircle_def, evalCircle_ofFunCircle _ _ hz]
        have hQ1z : evalCircle Z.1 z = -dslope φ p z / dslope ψ p z :=
          evalCircle_ofFunCircle _ _ hz
        rw [hψz, hφz, hQ1z, ← hψp]
        by_cases hzp : z = p
        · subst hzp; rw [dslope_same, dslope_same, hφp]; ring
        · have h1 := sub_smul_dslope φ p z; rw [hφp, sub_zero, smul_eq_mul] at h1
          have h2 := sub_smul_dslope ψ p z; rw [smul_eq_mul] at h2
          have hsub : ψ z - ψ p = (z - p) * dslope ψ p z := h2.symm
          have hmul : ψ p * (-dslope φ p z / dslope ψ p z) -
              ψ z * (-dslope φ p z / dslope ψ p z) =
              (ψ z - ψ p) * (dslope φ p z / dslope ψ p z) := by ring
          rw [← h1, hmul, hsub]
          field_simp [hdψ_ne z hz]
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
          Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, canonicalU_apply,
          smul_eq_mul, ← sub_mul]
        have hne : continuousU pt p - critValU pt z.1 ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hsimp.2.1 ⟨z.1, z.2, h.symm⟩
        dsimp only [Z]
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.snd_sub,
          Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, canonicalU_apply, smul_eq_mul]
        rw [← sub_mul]
        have hne : continuousU pt p - critValBarU pt w.1 ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hsimp.2.2.1 ⟨w.1, w.2, h.symm⟩
        dsimp only [Z]
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    refine ⟨canonicalPsiInv pt hsim Z, canonicalPsi_injective pt hsim ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      canonicalPsi_opU, canonicalPsi_comp_canonicalPsiInv]
    exact hUZ

private lemma exists_preimage_sub_basisV (pt : WCoordM0) (hsim : SimpleCritPts pt) {p : ℂ}
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p) (X : TodaWTangent) :
    ∃ W : TodaWTangent,
      ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) W =
        X - duContinuous pt hp X • (0, 1, 0) := by
  rw [← LinearMap.mem_range, range_sub_opU_continuousU_eq_ker pt hsim hp hsimp, LinearMap.mem_ker,
    map_sub, map_smul, smul_eq_mul, duContinuous_apply_basisV, mul_one, sub_self]

/-- Canonical left-inverse `A_p : T_{λ̂} M →ₗ[ℂ] T_{λ̂} M` of `u_p - 𝒰` characterized by
`A_p ((u_p - 𝒰) X) = X` and `A_p (0, 1, 0) = 0` (`Eq. (5.20)–(5.22)`). -/
def leftInvContinuousU (pt : WCoordM0) (hsim : SimpleCritPts pt) (p : ℂ) (hp : p ∈ unitCircle)
    (hsimp : IsSimpleContinuousEigenvalue pt p) : TodaWTangent →ₗ[ℂ] TodaWTangent where
  toFun X := (exists_preimage_sub_basisV pt hsim hp hsimp X).choose
  map_add' X Y :=
    injective_sub_opU_continuousU pt hsim hp ⟨hsimp.2.1, hsimp.2.2.1⟩ (by
      have hXY := (exists_preimage_sub_basisV pt hsim hp hsimp (X + Y)).choose_spec
      have hX := (exists_preimage_sub_basisV pt hsim hp hsimp X).choose_spec
      have hY := (exists_preimage_sub_basisV pt hsim hp hsimp Y).choose_spec
      change ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt))
        ((exists_preimage_sub_basisV pt hsim hp hsimp (X + Y)).choose) =
        ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt))
          ((exists_preimage_sub_basisV pt hsim hp hsimp X).choose +
            (exists_preimage_sub_basisV pt hsim hp hsimp Y).choose)
      rw [hXY]
      conv_rhs => rw [map_add, hX, hY]
      rw [map_add, add_smul]
      abel)
  map_smul' c X :=
    injective_sub_opU_continuousU pt hsim hp ⟨hsimp.2.1, hsimp.2.2.1⟩ (by
      have hcX := (exists_preimage_sub_basisV pt hsim hp hsimp (c • X)).choose_spec
      have hX := (exists_preimage_sub_basisV pt hsim hp hsimp X).choose_spec
      change ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt))
        ((exists_preimage_sub_basisV pt hsim hp hsimp (c • X)).choose) =
        ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt))
          (c • (exists_preimage_sub_basisV pt hsim hp hsimp X).choose)
      rw [hcX]
      conv_rhs => rw [map_smul, hX]
      rw [map_smul, smul_eq_mul, smul_sub, smul_smul])

theorem sub_opU_leftInvContinuousU (pt : WCoordM0) (hsim : SimpleCritPts pt) {p : ℂ}
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p) (X : TodaWTangent) :
    ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt))
      (leftInvContinuousU pt hsim p hp hsimp X) = X - duContinuous pt hp X • (0, 1, 0) :=
  (exists_preimage_sub_basisV pt hsim hp hsimp X).choose_spec

/-- Left-inverse property `A_p ((u_p - 𝒰) X) = X`. -/
theorem leftInvContinuousU_apply_sub_opU (pt : WCoordM0) (hsim : SimpleCritPts pt) {p : ℂ}
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p) (X : TodaWTangent) :
    leftInvContinuousU pt hsim p hp hsimp
      (((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) X) = X :=
  injective_sub_opU_continuousU pt hsim hp ⟨hsimp.2.1, hsimp.2.2.1⟩ (by
    rw [sub_opU_leftInvContinuousU]
    have h0 : duContinuous pt hp
        (((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) X) =
          0 := by
      rw [duContinuous_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul, smul_eq_mul, dCanonicalCoord_opU pt hp X, sub_self]
    rw [h0, zero_smul, sub_zero])

/-- Normalization property `A_p (0, 1, 0) = 0`. -/
@[simp] theorem leftInvContinuousU_apply_basisV (pt : WCoordM0) (hsim : SimpleCritPts pt) {p : ℂ}
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p) :
    leftInvContinuousU pt hsim p hp hsimp (0, 1, 0) = 0 :=
  injective_sub_opU_continuousU pt hsim hp ⟨hsimp.2.1, hsimp.2.2.1⟩ (by
    rw [sub_opU_leftInvContinuousU, duContinuous_apply_basisV, one_smul, sub_self, map_zero])

/-- Uniqueness of the left-inverse `A_p` among all left-inverses of `u_p - 𝒰` vanishing on
`(0, 1, 0)` (`Eq. (5.21)–(5.22)`). -/
theorem leftInvContinuousU_unique (pt : WCoordM0) (hsim : SimpleCritPts pt) {p : ℂ}
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p)
    (B : TodaWTangent →ₗ[ℂ] TodaWTangent)
    (hleft : ∀ X : TodaWTangent,
      B (((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) X) = X)
    (hbasis : B (0, 1, 0) = 0) :
    B = leftInvContinuousU pt hsim p hp hsimp := LinearMap.ext fun X ↦ by
  have hX : X = ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt))
      (leftInvContinuousU pt hsim p hp hsimp X) + duContinuous pt hp X • (0, 1, 0) := by
    rw [sub_opU_leftInvContinuousU, sub_add_cancel]
  conv_lhs => rw [hX]
  rw [map_add, map_smul, hleft, hbasis, smul_zero, add_zero]

/-! #### Remark 5.4: Explicit formula for `A_p` at the special point `λ̂₀ = (z, v, u)` -/

/-- First component `(1/2) e^{-u} (p^{-1} - z^{-1})^{-1} (X(z) - X(p))` (extended analytically
across `z = p` via `p z dslope X p`) in Remark 5.4 (`Eq. (5.28)`). -/
def specialLeftInvFst (u p : ℂ) (X : TodaWTangent) : HolomorphicCircle :=
  let h := holomorphicGerms.exists_ofFun_eq X.1
  (2⁻¹ * Complex.exp (-u) * p) •
    (coordZ * ofFunCircle (dslope h.choose p) (h.choose_spec.1.dslope p))

theorem evalCircle_specialLeftInvFst (u : ℂ) {p : ℂ} (hp : p ∈ unitCircle)
    (X : TodaWTangent) {z : ℂ} (hz : z ∈ unitCircle) (hzp : z ≠ p) :
    evalCircle (specialLeftInvFst u p X) z =
      2⁻¹ * Complex.exp (-u) * (p⁻¹ - z⁻¹)⁻¹ * (evalCircle X.1 z - evalCircle X.1 p) := by
  let h := holomorphicGerms.exists_ofFun_eq X.1
  have hz0 : z ≠ 0 := ne_zero_of_mem_unitCircle hz
  have hp0 : p ≠ 0 := ne_zero_of_mem_unitCircle hp
  have hφz : h.choose z = evalCircle X.1 z := by
    have he := congrArg (fun g ↦ evalCircle g z) h.choose_spec.2
    rwa [← ofFunCircle_def, evalCircle_ofFunCircle _ _ hz] at he
  have hφp : h.choose p = evalCircle X.1 p := by
    have he := congrArg (fun g ↦ evalCircle g p) h.choose_spec.2
    rwa [← ofFunCircle_def, evalCircle_ofFunCircle _ _ hp] at he
  dsimp only [specialLeftInvFst]
  rw [evalCircle_smul, evalCircle_mul, evalCircle_coordZ hz, evalCircle_ofFunCircle _ _ hz,
    dslope_of_ne _ hzp, slope_def_field, hφz, hφp]
  field_simp [hz0, hp0, sub_ne_zero.mpr hzp]

private lemma laurentCoeff_zero_ofFunCircle_disc {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ closedUnitDisc) :
    laurentCoeff 0 (ofFunCircle φ (hφ.mono unitCircle_subset_closedUnitDisc)) = φ 0 := by
  have hd : DifferentiableOn ℂ φ (closedBall (0 : ℂ) ((1 : NNReal) : ℝ)) := fun z hz ↦
    (hφ z (by simpa [closedUnitDisc_def] using hz)).differentiableAt.differentiableWithinAt
  have hfps := hd.hasFPowerSeriesOnBall (R := (1 : NNReal)) zero_lt_one
  rw [NNReal.coe_one] at hfps
  rw [laurentCoeff_ofFunCircle, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, circleLaurentCoeff_natCast]
  change cauchyPowerSeries φ 0 1 0 (fun _ ↦ 1) = φ 0
  exact hfps.coeff_zero _

private lemma exists_analytic_ball_of_mem_D0 {g : HolomorphicCircle}
    (hg : g ∈ holomorphicD0Submodule) :
    ∃ R : ℝ, 1 < R ∧ ∃ φ : ℂ → ℂ, AnalyticOnNhd ℂ φ (ball 0 R) ∧
      (∀ w ∈ unitCircle, φ w = evalCircle g w) ∧ φ 0 = laurentCoeff 0 g := by
  obtain ⟨_, R, _, _, _, _, hR1, _, hser⟩ := exists_annulus_hasLaurentSeries g
  let φ := laurentPosPart (fun n ↦ laurentCoeff n g) 0
  have hφ : AnalyticOnNhd ℂ φ (ball 0 R) := hser.analyticOnNhd_laurentPosPart.mono fun z hz ↦ by
    rw [mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr (mem_ball_zero_iff.mp hz)
  have hsubR : unitCircle ⊆ ball (0 : ℂ) R := fun w hw ↦
    mem_ball_zero_iff.mpr ((mem_unitCircle_iff.mp hw).trans_lt hR1)
  have hge : ofFunCircle φ (hφ.mono hsubR) = g := laurentCoeff_ext fun k ↦ by
    rw [laurentCoeff_ofFunCircle,
      hser.hasFPowerSeriesOnBall_laurentPosPart.hasLaurentSeriesOnAnnulus.circleLaurentCoeff_eq
        zero_lt_one ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mpr hR1) k]
    by_cases hk : 0 ≤ k
    · simp [hk, coeff_laurentPosPowerSeries, Int.toNat_of_nonneg hk]
    · simp [hk, (mem_holomorphicD0Submodule_iff.mp hg) k (by omega)]
  refine ⟨R, hR1, φ, hφ, fun w hw ↦ ?_, by simp [φ, laurentPosPart_at_center]⟩
  rw [← hge, evalCircle_ofFunCircle _ _ hw]

private lemma laurentCoeff_dslope_projGe (f : HolomorphicCircle) {p : ℂ} (hp : p ∈ unitCircle)
    {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ unitCircle) (hφ_eq : ofFunCircle φ hφ = projGe 1 f) :
    laurentCoeff 0 (ofFunCircle (dslope φ p) (hφ.dslope p)) = p⁻¹ * evalCircle (projGe 1 f) p := by
  have hp0 := ne_zero_of_mem_unitCircle hp
  have hg_D0 : projGe 1 f ∈ holomorphicD0Submodule :=
    mem_holomorphicD0Submodule_iff.mpr fun k hk ↦ by
      rw [laurentCoeff_projGe]; simp [show ¬ 1 ≤ k by omega]
  obtain ⟨R, hR1, ψ, hψ, hψ_eq, hψ0⟩ := exists_analytic_ball_of_mem_D0 hg_D0
  have hψ0' : ψ 0 = 0 := by
    rw [hψ0, laurentCoeff_projGe]; simp [show ¬ (1 : ℤ) ≤ 0 by omega]
  have hsubR : unitCircle ⊆ ball (0 : ℂ) R := fun w hw ↦
    mem_ball_zero_iff.mpr ((mem_unitCircle_iff.mp hw).trans_lt hR1)
  have hsubD : closedUnitDisc ⊆ ball (0 : ℂ) R := fun w hw ↦
    mem_ball_zero_iff.mpr ((mem_closedUnitDisc_iff.mp hw).trans_lt hR1)
  have hψ_agree : ∀ z ∈ unitCircle, dslope φ p z = dslope ψ p z := fun z hz ↦ by
    have h1 : ∀ w ∈ unitCircle, φ w = ψ w := fun w hw ↦ by
      rw [hψ_eq w hw, ← hφ_eq, evalCircle_ofFunCircle _ _ hw]
    by_cases hzp : z = p
    · subst hzp; rw [dslope_same, dslope_same]
      have hd1 := evalCircle_derivCircle_ofFunCircle φ hφ hp
      have hd2 := evalCircle_derivCircle_ofFunCircle ψ (hψ.mono hsubR) hp
      have heq_germs : ofFunCircle φ hφ = ofFunCircle ψ (hψ.mono hsubR) :=
        evalCircle_ext fun w hw ↦ by
          rw [evalCircle_ofFunCircle _ _ hw, evalCircle_ofFunCircle _ _ hw]; exact h1 w hw
      rw [heq_germs] at hd1; exact hd1.symm.trans hd2
    · rw [dslope_of_ne _ hzp, dslope_of_ne _ hzp, slope_def_field, slope_def_field, h1 z hz,
        h1 p hp]
  have hgerm_eq : ofFunCircle (dslope φ p) (hφ.dslope p) =
      ofFunCircle (dslope ψ p)
        (((hψ.dslope p).mono hsubD).mono unitCircle_subset_closedUnitDisc) :=
    evalCircle_ext fun z hz ↦ by
      rw [evalCircle_ofFunCircle _ _ hz, evalCircle_ofFunCircle _ _ hz]; exact hψ_agree z hz
  rw [hgerm_eq, laurentCoeff_zero_ofFunCircle_disc ((hψ.dslope p).mono hsubD),
    dslope_of_ne _ hp0.symm, slope_def_field, hψ0', hψ_eq p hp, zero_sub]
  field_simp [hp0]; ring

private lemma laurentCoeff_dslope_projLe (f : HolomorphicCircle) {p : ℂ} (hp : p ∈ unitCircle)
    {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ unitCircle) (hφ_eq : ofFunCircle φ hφ = projLe 0 f) :
    laurentCoeff 0 (ofFunCircle (dslope φ p) (hφ.dslope p)) = 0 := by
  let g := invCompCircle (projLe 0 f)
  have hg_D0 : g ∈ holomorphicD0Submodule := mem_holomorphicD0Submodule_iff.mpr fun k hk ↦ by
    rw [laurentCoeff_invCompCircle, laurentCoeff_projLe]; simp [show ¬ (-k ≤ 0) by omega]
  obtain ⟨R, hR1, G, hG, hG_eq, _⟩ := exists_analytic_ball_of_mem_D0 hg_D0
  have hsubR : unitCircle ⊆ ball (0 : ℂ) R := fun w hw ↦
    mem_ball_zero_iff.mpr ((mem_unitCircle_iff.mp hw).trans_lt hR1)
  have hsubD : closedUnitDisc ⊆ ball (0 : ℂ) R := fun w hw ↦
    mem_ball_zero_iff.mpr ((mem_closedUnitDisc_iff.mp hw).trans_lt hR1)
  have hp_inv_ball : p⁻¹ ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_inv, mem_unitCircle_iff.mp hp, inv_one]; exact hR1
  have hG_dslope_mem : ofFunCircle (dslope G p⁻¹) ((hG.dslope p⁻¹).mono hsubR) ∈
      holomorphicD0Submodule := by
    have h := (holomorphicD0AlgEquiv
      (holomorphicGerms.ofFun (dslope G p⁻¹) ((hG.dslope p⁻¹).mono hsubD))).2
    rwa [← Subalgebra.mem_toSubmodule, holomorphicD0AlgEquiv_apply_coe,
      holomorphicGerms.restrict_ofFun, ← ofFunCircle_def] at h
  have hGinv_an : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ G ζ⁻¹) unitCircle := fun w hw ↦
    (hG w⁻¹ (mem_ball_zero_iff.mpr (by
      rw [norm_inv, mem_unitCircle_iff.mp hw, inv_one]; exact hR1))).comp
      (analyticAt_id.inv (ne_zero_of_mem_unitCircle hw))
  have hagree : ofFunCircle (dslope φ p) (hφ.dslope p) =
      (-p⁻¹) • (coordZInv * invCompCircle (ofFunCircle (dslope G p⁻¹)
        ((hG.dslope p⁻¹).mono hsubR))) := by
    refine evalCircle_ext fun z hz ↦ ?_
    have hz0 := ne_zero_of_mem_unitCircle hz
    have hp0 := ne_zero_of_mem_unitCircle hp
    have hφ_eval : ∀ w ∈ unitCircle, φ w = G w⁻¹ := fun w hw ↦ by
      rw [hG_eq w⁻¹ (inv_mem_unitCircle_iff.mpr hw), evalCircle_invCompCircle _
        (inv_mem_unitCircle_iff.mpr hw), inv_inv, ← hφ_eq, evalCircle_ofFunCircle _ _ hw]
    rw [evalCircle_ofFunCircle _ _ hz, evalCircle_smul, evalCircle_mul, evalCircle_coordZInv hz,
      evalCircle_invCompCircle _ hz, evalCircle_ofFunCircle _ _ (inv_mem_unitCircle_iff.mpr hz)]
    by_cases hzp : z = p
    · subst hzp; rw [dslope_same, dslope_same]
      have hcomp : HasDerivAt (fun ζ : ℂ ↦ G ζ⁻¹) (deriv G z⁻¹ * -(z ^ 2)⁻¹) z :=
        HasDerivAt.comp z (hG z⁻¹ hp_inv_ball).differentiableAt.hasDerivAt (hasDerivAt_inv hz0)
      have hderiv_eq : deriv φ z = deriv (fun ζ : ℂ ↦ G ζ⁻¹) z := by
        have hg1 := evalCircle_derivCircle_ofFunCircle φ hφ hz
        have hg2 := evalCircle_derivCircle_ofFunCircle (fun ζ : ℂ ↦ G ζ⁻¹) hGinv_an hz
        have heq_germs : ofFunCircle φ hφ = ofFunCircle (fun ζ : ℂ ↦ G ζ⁻¹) hGinv_an :=
          evalCircle_ext fun w hw ↦ by
            rw [evalCircle_ofFunCircle _ _ hw, evalCircle_ofFunCircle _ _ hw]; exact hφ_eval w hw
        rw [heq_germs] at hg1; exact hg1.symm.trans hg2
      rw [hderiv_eq, hcomp.deriv]; field_simp [hz0]
    · have hinv_ne : z⁻¹ ≠ p⁻¹ := inv_injective.ne hzp
      rw [dslope_of_ne _ hzp, dslope_of_ne _ hinv_ne, slope_def_field, slope_def_field,
        hφ_eval z hz, hφ_eval p hp]
      field_simp [hz0, hp0, sub_ne_zero.mpr hzp]; ring
  rw [hagree, map_smul, laurentCoeff_coordZInv_mul, show (0 : ℤ) + 1 = 1 by omega,
    laurentCoeff_invCompCircle, (mem_holomorphicD0Submodule_iff.mp hG_dslope_mem) (-1) (by omega),
    smul_zero]

private lemma laurentCoeff_specialLeftInvFst (u : ℂ) {p : ℂ} (hp : p ∈ unitCircle)
    (X : TodaWTangent) :
    laurentCoeff 1 (specialLeftInvFst u p X) =
      2⁻¹ * Complex.exp (-u) * evalCircle (projGe 1 X.1) p := by
  let h := holomorphicGerms.exists_ofFun_eq X.1
  obtain ⟨φ₁, hφ₁, hφ₁_eq⟩ := holomorphicGerms.exists_ofFun_eq (projGe 1 X.1)
  obtain ⟨φ₀, hφ₀, hφ₀_eq⟩ := holomorphicGerms.exists_ofFun_eq (projLe 0 X.1)
  rw [← ofFunCircle_def] at hφ₁_eq hφ₀_eq
  have hsum_germs : ofFunCircle (dslope h.choose p) (h.choose_spec.1.dslope p) =
      ofFunCircle (dslope φ₁ p) (hφ₁.dslope p) + ofFunCircle (dslope φ₀ p) (hφ₀.dslope p) := by
    refine evalCircle_ext fun z hz ↦ ?_
    have hsplit : ∀ w ∈ unitCircle, h.choose w = φ₁ w + φ₀ w := fun w hw ↦ by
      have hX := congrArg (fun g ↦ evalCircle g w) (projGe_add_projLe_sub_one 1 X.1)
      simp only [sub_self, evalCircle_add] at hX
      rw [← hφ₁_eq, ← hφ₀_eq, ← h.choose_spec.2, ← ofFunCircle_def, evalCircle_ofFunCircle _ _ hw,
        evalCircle_ofFunCircle _ _ hw, evalCircle_ofFunCircle _ _ hw] at hX
      exact hX.symm
    rw [evalCircle_add, evalCircle_ofFunCircle _ _ hz, evalCircle_ofFunCircle _ _ hz,
      evalCircle_ofFunCircle _ _ hz]
    by_cases hzp : z = p
    · subst hzp; simp only [dslope_same]
      have hd := evalCircle_derivCircle_ofFunCircle h.choose h.choose_spec.1 hz
      have hd' := evalCircle_derivCircle_ofFunCircle (fun w ↦ φ₁ w + φ₀ w) (hφ₁.add hφ₀) hz
      have heq : ofFunCircle h.choose h.choose_spec.1 =
          ofFunCircle (fun w ↦ φ₁ w + φ₀ w) (hφ₁.add hφ₀) :=
        evalCircle_ext fun w hw ↦ by
          rw [evalCircle_ofFunCircle _ _ hw, evalCircle_ofFunCircle _ _ hw]; exact hsplit w hw
      rw [heq] at hd
      have hderiv_add : deriv (fun w ↦ φ₁ w + φ₀ w) z = deriv φ₁ z + deriv φ₀ z :=
        ((hφ₁ z hz).differentiableAt.hasDerivAt.add (hφ₀ z hz).differentiableAt.hasDerivAt).deriv
      exact hd.symm.trans (hd'.trans hderiv_add)
    · rw [dslope_of_ne _ hzp, dslope_of_ne _ hzp, dslope_of_ne _ hzp, slope_def_field,
        slope_def_field, slope_def_field, hsplit z hz, hsplit p hp]
      ring
  dsimp only [specialLeftInvFst]
  rw [map_smul, laurentCoeff_coordZ_mul, show (1 : ℤ) - 1 = 0 by omega, hsum_germs, map_add,
    laurentCoeff_dslope_projGe X.1 hp hφ₁ hφ₁_eq,
    laurentCoeff_dslope_projLe X.1 hp hφ₀ hφ₀_eq, add_zero, smul_eq_mul]
  have hp0 := ne_zero_of_mem_unitCircle hp
  field_simp [hp0]

/-- Remark 5.4 (`Eq. (5.28)`): explicit formula for the left-inverse `A_p` at the special point
`λ̂₀ = (z, v, u)`. -/
theorem leftInvContinuousU_specialPoint (v u : ℂ) (hu : ‖Complex.exp u‖ ≠ 1)
    (hsim : SimpleCritPts (specialPoint v u hu)) {p : ℂ} (hp : p ∈ unitCircle)
    (hsimp : IsSimpleContinuousEigenvalue (specialPoint v u hu) p) (X : TodaWTangent) :
    leftInvContinuousU (specialPoint v u hu) hsim p hp hsimp X =
      (specialLeftInvFst u p X,
       -(2⁻¹ : ℂ) * (p⁻¹ * evalCircle X.1 p + X.2.2),
       -(2⁻¹ * Complex.exp (-u)) * evalCircle X.1 p) := by
  let pt := specialPoint v u hu
  let R : TodaWTangent :=
    (specialLeftInvFst u p X,
     -(2⁻¹ : ℂ) * (p⁻¹ * evalCircle X.1 p + X.2.2),
     -(2⁻¹ * Complex.exp (-u)) * evalCircle X.1 p)
  have hp0 := ne_zero_of_mem_unitCircle hp
  have hexp : Complex.exp u * Complex.exp (-u) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hp0_proj : projLe 0 coordZ = 0 := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projLe, laurentCoeff_coordZ, map_zero]
    split_ifs <;> first | omega | rfl
  have hlam : wCoordLambda pt.toWCoordPoint =
      coordZ - algebraMap ℂ HolomorphicCircle v - Complex.exp u • coordZInv := by
    rw [wCoordLambda_def]; dsimp only [pt]
    rw [specialPoint_w, specialPoint_v, specialPoint_u, hp0_proj, zero_add]
  have hup : continuousU pt p = v + 2 * Complex.exp u * p⁻¹ := by
    rw [continuousU_eq_continuousUCircle pt p, continuousUCircle_def, wCoordSigma_def,
      todaSigma_def,
      todaLambda_wCoordToManifold, todaW_wCoordToManifold, specialPoint_w, hlam, map_sub, map_sub,
      derivCircle_coordZ, derivCircle_algebraMap, sub_zero, derivCircle.map_smul,
      derivCircle_coordZInv, smul_neg, sub_neg_eq_add, divCircle_one]
    simp only [evalCircle_sub, evalCircle_mul, evalCircle_add, evalCircle_one hp, evalCircle_smul,
      evalCircle_pow _ _ hp, evalCircle_coordZ hp, evalCircle_coordZInv hp,
      evalCircle_algebraMap _ hp]
    field_simp [hp0]; ring
  have hdup : duContinuous pt hp X =
      Complex.exp u * p⁻¹ ^ 2 * evalCircle X.1 p + evalCircle (projGe 1 X.1) p +
        X.2.1 + Complex.exp u * p⁻¹ * X.2.2 := by
    rw [duContinuous_apply, dCanonicalCoord_apply, wCoordSigma_def, todaSigma_def,
      todaLambda_wCoordToManifold, todaW_wCoordToManifold, specialPoint_w, hlam, map_sub, map_sub,
      derivCircle_coordZ, derivCircle_algebraMap, sub_zero, derivCircle.map_smul,
      derivCircle_coordZInv, smul_neg, sub_neg_eq_add, divCircle_one, specialPoint_u]
    simp only [evalCircle_add, evalCircle_one hp, evalCircle_smul,
      evalCircle_pow _ _ hp, evalCircle_coordZInv hp, div_eq_mul_inv]
    ring
  have hLR : ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) R =
      X - duContinuous pt hp X • (0, 1, 0) := by
    dsimp only [pt] at hup hdup ⊢
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, opU_specialPoint]
    refine Prod.ext (evalCircle_ext fun z hz ↦ ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_sub, Prod.smul_fst, evalCircle_sub, evalCircle_smul, evalCircle_add,
        evalCircle_mul, evalCircle_algebraMap _ hz, evalCircle_coordZInv hz, evalCircle_zero,
        mul_zero, sub_zero, R, hup]
      by_cases hzp : z = p
      · subst hzp
        linear_combination evalCircle X.1 z * hexp
      · rw [evalCircle_specialLeftInvFst u hp X hz hzp]
        have hinv_ne : p⁻¹ - z⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne (Ne.symm hzp))
        have hmul_inv : (p⁻¹ - z⁻¹) * (p⁻¹ - z⁻¹)⁻¹ = 1 := mul_inv_cancel₀ hinv_ne
        calc
          (v + 2 * Complex.exp u * p⁻¹) *
                (2⁻¹ * Complex.exp (-u) * (p⁻¹ - z⁻¹)⁻¹ * (evalCircle X.1 z - evalCircle X.1 p)) -
              ((v + 2 * Complex.exp u * z⁻¹) *
                  (2⁻¹ * Complex.exp (-u) * (p⁻¹ - z⁻¹)⁻¹ *
                    (evalCircle X.1 z - evalCircle X.1 p)) +
                2 * Complex.exp u * (-(2⁻¹ * Complex.exp (-u)) * evalCircle X.1 p))
            = (Complex.exp u * Complex.exp (-u)) * ((p⁻¹ - z⁻¹) * (p⁻¹ - z⁻¹)⁻¹) *
                (evalCircle X.1 z - evalCircle X.1 p) +
              (Complex.exp u * Complex.exp (-u)) * evalCircle X.1 p := by ring
          _ = evalCircle X.1 z := by rw [hexp, hmul_inv]; ring
    · simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
        mul_one, R, hup, hdup, laurentCoeff_specialLeftInvFst u hp X]
      linear_combination -evalCircle (projGe 1 X.1) p * hexp
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, mul_zero, sub_zero, R, hup]
      linear_combination -(p⁻¹ * evalCircle X.1 p) * hexp
  have happly := congrArg (leftInvContinuousU pt hsim p hp hsimp) hLR
  rw [leftInvContinuousU_apply_sub_opU, map_sub, map_smul,
    leftInvContinuousU_apply_basisV, smul_zero, sub_zero] at happly
  exact happly.symm

/-! #### Explicit formula for continuous formal coefficients `r_p^k` (`Eq. (5.26)`) & Remark 5.3 -/

private noncomputable def continuousDualChain (pt : WCoordM0) (hsim : SimpleCritPts pt) (p : ℂ)
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p) (n : ℕ) :
    ℕ → TodaCotangent
  | 0 => duContinuous pt hp
  | m + 1 =>
    (leftInvContinuousU pt hsim p hp hsimp).dualMap
      ((((n + m : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt)).dualMap
        (continuousDualChain pt hsim p hp hsimp n m))

private lemma continuousDualChain_zero (pt : WCoordM0) (hsim : SimpleCritPts pt) (p : ℂ)
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p) (n : ℕ) :
    continuousDualChain pt hsim p hp hsimp n 0 = duContinuous pt hp := rfl

private lemma continuousDualChain_succ (pt : WCoordM0) (hsim : SimpleCritPts pt) (p : ℂ)
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p) (n m : ℕ) :
    continuousDualChain pt hsim p hp hsimp n (m + 1) =
      (leftInvContinuousU pt hsim p hp hsimp).dualMap
        ((((n + m : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt)).dualMap
          (continuousDualChain pt hsim p hp hsimp n m)) := rfl

/-- Explicit continuous formal coefficient functionals `r_p^k` in Proposition 5.1(3)
(`Eq. (5.26)`), parametrized by complex constants `a : ℕ → ℂ` with `a 0 = 1`. -/
def formalContinuousCoeff (pt : WCoordM0) (hsim : SimpleCritPts pt) (p : ℂ) (hp : p ∈ unitCircle)
    (hsimp : IsSimpleContinuousEigenvalue pt p) (a : ℕ → ℂ) (k : ℕ) : TodaCotangent :=
  ∑ n ∈ Finset.range (k + 1), a n • continuousDualChain pt hsim p hp hsimp n (k - n)

theorem formalContinuousCoeff_zero (pt : WCoordM0) (hsim : SimpleCritPts pt) (p : ℂ)
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p) (a : ℕ → ℂ) :
    formalContinuousCoeff pt hsim p hp hsimp a 0 = a 0 • duContinuous pt hp := by
  simp [formalContinuousCoeff, continuousDualChain_zero]

theorem formalContinuousCoeff_succ (pt : WCoordM0) (hsim : SimpleCritPts pt) (p : ℂ)
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p) (a : ℕ → ℂ) (k : ℕ) :
    formalContinuousCoeff pt hsim p hp hsimp a (k + 1) =
      (leftInvContinuousU pt hsim p hp hsimp).dualMap
        ((((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt)).dualMap
          (formalContinuousCoeff pt hsim p hp hsimp a k)) +
        a (k + 1) • duContinuous pt hp := by
  dsimp only [formalContinuousCoeff]
  rw [Finset.sum_range_succ, Nat.sub_self, continuousDualChain_zero]
  congr 1
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hsub : k + 1 - n = (k - n) + 1 := by omega
  have hcast : (n : ℂ) + ((k - n : ℕ) : ℂ) = (k : ℂ) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hnk]
  rw [hsub, continuousDualChain_succ, hcast]

/-- Proposition 5.1, item (3) (`prop:formal`, `item:propformal3`), existence: for any sequence
`a : ℕ → ℂ` with `a 0 = 1`, `formalContinuousCoeff ... a` solves the formal Dubrovin recursion
at `μ = u_p` with zeroth coefficient `du_p`. -/
theorem isFormalDubrovinCotangent_formalContinuousCoeff (pt : WCoordM0) (hsim : SimpleCritPts pt)
    {p : ℂ} (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p)
    {a : ℕ → ℂ} (ha0 : a 0 = 1) :
    IsFormalDubrovinCotangent pt (continuousU pt p)
        (formalContinuousCoeff pt hsim p hp hsimp a) ∧
      formalContinuousCoeff pt hsim p hp hsimp a 0 = duContinuous pt hp := by
  have hr0 : formalContinuousCoeff pt hsim p hp hsimp a 0 = duContinuous pt hp := by
    rw [formalContinuousCoeff_zero, ha0, one_smul]
  refine ⟨⟨fun X ↦ ?_, fun k X ↦ ?_⟩, hr0⟩
  · rw [hr0, duContinuous_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, smul_eq_mul, dCanonicalCoord_opU pt hp X, sub_self]
  · rw [formalContinuousCoeff_succ, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.dualMap_apply, leftInvContinuousU_apply_sub_opU, duContinuous_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      smul_eq_mul, smul_eq_mul, dCanonicalCoord_opU pt hp X, sub_self, mul_zero, add_zero,
      LinearMap.dualMap_apply]

/-- Remark 5.3 (`Eq. (5.27)`): evaluating `r_p^k` on `(0, 1, 0)` recovers the parameter `a_p^k`. -/
theorem formalContinuousCoeff_apply_basisV (pt : WCoordM0) (hsim : SimpleCritPts pt) {p : ℂ}
    (hp : p ∈ unitCircle) (hsimp : IsSimpleContinuousEigenvalue pt p) (a : ℕ → ℂ) (k : ℕ) :
    formalContinuousCoeff pt hsim p hp hsimp a k (0, 1, 0) = a k := by
  dsimp only [formalContinuousCoeff]
  rw [Finset.sum_range_succ, Nat.sub_self, continuousDualChain_zero, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, duContinuous_apply_basisV, mul_one,
    LinearMap.sum_apply, Finset.sum_eq_zero, zero_add]
  intro n hn
  have hnk : n < k := Finset.mem_range.mp hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k - n = m + 1 := ⟨k - n - 1, by omega⟩
  have hzero : continuousDualChain pt hsim p hp hsimp n (m + 1) (0, 1, 0) = 0 := by
    rw [continuousDualChain_succ, LinearMap.dualMap_apply, leftInvContinuousU_apply_basisV,
      map_zero]
  rw [hm, LinearMap.smul_apply, hzero, smul_zero]

/-- Proposition 5.1, item (3) (`prop:formal`, `item:propformal3`), completeness: every formal
cotangent solution `r` at `μ = u_p` with `r 0 = du_p` is given by `formalContinuousCoeff` with
`a n = r n (0, 1, 0)`. -/
theorem eq_formalContinuousCoeff_of_isFormalDubrovinCotangent (pt : WCoordM0)
    (hsim : SimpleCritPts pt) {p : ℂ} (hp : p ∈ unitCircle)
    (hsimp : IsSimpleContinuousEigenvalue pt p) {r : ℕ → TodaCotangent}
    (hr : IsFormalDubrovinCotangent pt (continuousU pt p) r) (hr0 : r 0 = duContinuous pt hp) :
    r = formalContinuousCoeff pt hsim p hp hsimp (fun n ↦ r n (0, 1, 0)) := by
  funext k; induction k with
  | zero =>
    rw [formalContinuousCoeff_zero, hr0, duContinuous_apply_basisV, one_smul]
  | succ k ih =>
    let rhs : TodaCotangent :=
      (leftInvContinuousU pt hsim p hp hsimp).dualMap
        ((((k : ℂ) • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opV pt)).dualMap (r k))
    have hker : ∀ X : TodaWTangent,
        (r (k + 1) - rhs)
          (((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt)) X) =
          0 := fun X ↦ by
      rw [LinearMap.sub_apply, hr.2 k X, LinearMap.dualMap_apply, leftInvContinuousU_apply_sub_opU,
        LinearMap.dualMap_apply, sub_self]
    have hstep : r (k + 1) = rhs + r (k + 1) (0, 1, 0) • duContinuous pt hp := by
      refine LinearMap.ext fun X ↦ ?_
      have hX : X = ((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt))
          (leftInvContinuousU pt hsim p hp hsimp X) + duContinuous pt hp X • (0, 1, 0) := by
        rw [sub_opU_leftInvContinuousU, sub_add_cancel]
      have h1 := hker (leftInvContinuousU pt hsim p hp hsimp X)
      have hrhs0 : rhs (0, 1, 0) = 0 := by
        dsimp only [rhs]
        rw [LinearMap.dualMap_apply, leftInvContinuousU_apply_basisV, map_zero]
      have hX_rhs : rhs X =
          rhs (((continuousU pt p • (LinearMap.id : TodaWTangent →ₗ[ℂ] TodaWTangent) - opU pt))
            (leftInvContinuousU pt hsim p hp hsimp X)) := by
        conv_lhs => rw [hX]
        rw [map_add, map_smul, hrhs0, smul_zero, add_zero]
      rw [LinearMap.sub_apply] at h1
      conv_lhs => rw [hX]
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hX_rhs, smul_eq_mul,
        smul_eq_mul]
      linear_combination h1
    rw [hstep, formalContinuousCoeff_succ]
    dsimp only [rhs]; rw [ih]


end Papers.arxiv_2203_13142

