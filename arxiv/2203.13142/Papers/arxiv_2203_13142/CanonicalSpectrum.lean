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
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope

/-!
# Spectrum, Generalized Eigenspaces, and Higher-Order Zero Remark

This module formalizes the standard and generalized spectrum of the diagonal operator `U` and the
Euler multiplication operator `𝒰`, the finite-dimensional generalized eigenspace dimension formula
via divided-difference (`dslope`) decompositions, and the higher-order zero remark when axioms
`(T3)` and `(T4)` (`item:T5`) are relaxed, all under standard Lean axioms.

## Source correspondence

* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §3.5 (lines 680–777, `eqn:defnev`–
  `eqn:Xdecomp`, Remarks and Lemmas on the spectrum and generalized eigenspace dimensions).
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set TauCeti Topology TopologicalSpace
open scoped Real ENNReal

/-! ### §3.5 Standard and generalized spectrum of `U` and `𝒰` -/

private lemma derivCircle_sub_algebraMap (f : HolomorphicCircle) (μ : ℂ) :
    derivCircle (f - algebraMap ℂ HolomorphicCircle μ) = derivCircle f := by
  rw [map_sub, derivCircle_algebraMap, sub_zero]

private lemma mul_eq_zero_of_sub_algebraMap_continuousUCircle (pt : WCoordM0) (μ : ℂ)
    {X : HolomorphicCircle}
    (h : (continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ) * X = 0) : X = 0 := by
  let f := continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ
  obtain ⟨φ, hφ, hf⟩ := holomorphicGerms.exists_ofFun_eq f
  obtain ⟨ψ, hψ, hX⟩ := holomorphicGerms.exists_ofFun_eq X
  have hprod : holomorphicGerms.ofFun (φ * ψ) (hφ.mul hψ) =
      holomorphicGerms.ofFun (fun _ ↦ (0 : ℂ)) analyticOnNhd_const := by
    have hmul : holomorphicGerms.ofFun φ hφ * holomorphicGerms.ofFun ψ hψ =
        holomorphicGerms.ofFun (φ * ψ) (hφ.mul hψ) := by
      rw [← holomorphicGerms.ofFun_mul]
    rw [← hmul, hf, hX, h, ← map_zero (algebraMap ℂ HolomorphicCircle),
      ← holomorphicGerms.ofFun_const]
  have hzero := eventually_nhdsSet_iff_forall.mp ((holomorphicGerms.ofFun_eq_iff _ _).mp hprod)
  refine evalCircle_ext fun p hp ↦ ?_
  have hdne : deriv φ p ≠ 0 := by
    have h1 := evalCircle_derivCircle_continuousUCircle_ne_zero pt hp
    rw [← derivCircle_sub_algebraMap (continuousUCircle pt) μ] at h1
    change evalCircle (derivCircle f) p ≠ 0 at h1
    rwa [← hf, ← ofFunCircle_def, evalCircle_derivCircle_ofFunCircle _ _ hp] at h1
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

/-- Characterization of the standard (point) spectrum of `U = canonicalU pt`. -/
theorem canonicalU_standardEigenpair_iff (pt : WCoordM0) (μ : ℂ) :
    (∃ Y : PsiCodomain pt, Y ≠ 0 ∧ canonicalU pt Y = μ • Y) ↔
      (∃ z ∈ lambdaCritSet pt, μ = critValU pt z) ∨
        (∃ z ∈ barLambdaCritSet pt, μ = critValBarU pt z) := by
  classical
  constructor
  · rintro ⟨Y, hY0, hUY⟩
    have h1 : (continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ) * Y.1 = 0 := by
      have hf := congrArg Prod.fst hUY
      simp only [canonicalU_apply, Prod.smul_fst] at hf
      rw [Algebra.smul_def] at hf
      rw [sub_mul, hf, sub_self]
    have hY1 : Y.1 = 0 := mul_eq_zero_of_sub_algebraMap_continuousUCircle pt μ h1
    by_cases h2 : Y.2.1 = 0
    · have h3 : Y.2.2 ≠ 0 := fun h3 ↦ hY0 (Prod.ext hY1 (Prod.ext h2 h3))
      obtain ⟨z, hz⟩ : ∃ z : barLambdaCritSet pt, Y.2.2 z ≠ 0 :=
        not_forall.mp fun hall ↦ h3 (funext hall)
      have heq := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.2) hUY) z
      simp only [canonicalU_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at heq
      exact Or.inr ⟨z.1, z.2, mul_right_cancel₀ hz heq.symm⟩
    · obtain ⟨z, hz⟩ : ∃ z : lambdaCritSet pt, Y.2.1 z ≠ 0 :=
        not_forall.mp fun hall ↦ h2 (funext hall)
      have heq := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.1) hUY) z
      simp only [canonicalU_apply, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at heq
      exact Or.inl ⟨z.1, z.2, mul_right_cancel₀ hz heq.symm⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · refine ⟨(0, Function.update 0 ⟨z, hz⟩ 1, 0), ?_, ?_⟩
      · intro h0
        have := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.1) h0) ⟨z, hz⟩
        simp at this
      · refine Prod.ext (by simp) (Prod.ext (funext fun w ↦ ?_) (funext fun _ ↦ by simp))
        by_cases hw : w = ⟨z, hz⟩
        · subst hw; simp
        · simp [hw]
    · refine ⟨(0, 0, Function.update 0 ⟨z, hz⟩ 1), ?_, ?_⟩
      · intro h0
        have := congrFun (congrArg (fun p : PsiCodomain pt ↦ p.2.2) h0) ⟨z, hz⟩
        simp at this
      · refine Prod.ext (by simp) (Prod.ext (funext fun _ ↦ by simp) (funext fun w ↦ ?_))
        by_cases hw : w = ⟨z, hz⟩
        · subst hw; simp
        · simp [hw]

/-- Characterization of the standard (point) spectrum of `𝒰 = opU pt` at simple critical points. -/
theorem opU_standardEigenpair_iff (pt : WCoordM0) (hsim : SimpleCritPts pt) (μ : ℂ) :
    (∃ X : TodaWTangent, X ≠ 0 ∧ opU pt X = μ • X) ↔
      (∃ z ∈ lambdaCritSet pt, μ = critValU pt z) ∨
        (∃ z ∈ barLambdaCritSet pt, μ = critValBarU pt z) := by
  rw [← canonicalU_standardEigenpair_iff pt μ]
  constructor
  · rintro ⟨X, hX0, hUX⟩
    refine ⟨canonicalPsi pt X, fun h0 ↦ hX0 (canonicalPsi_injective pt hsim (by simpa using h0)),
      ?_⟩
    rw [← canonicalPsi_opU, hUX, map_smul]
  · rintro ⟨Y, hY0, hUY⟩
    refine ⟨canonicalPsiInv pt hsim Y,
      fun h0 ↦ hY0 (by rw [← canonicalPsi_comp_canonicalPsiInv pt hsim Y, h0, map_zero]), ?_⟩
    rw [opU_canonicalPsiInv pt hsim Y, hUY, map_smul]

/-- Continuous evaluation functional `ev_p` on `PsiCodomain pt` for `p ∈ unitCircle`. -/
def evalPsiCotangent (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle) :
    Module.Dual ℂ (PsiCodomain pt) :=
  (evalCircleAlgHom p hp).toLinearMap.comp (LinearMap.fst ℂ _ _)

theorem evalPsiCotangent_def (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle) :
    evalPsiCotangent pt hp =
      (evalCircleAlgHom p hp).toLinearMap.comp (LinearMap.fst ℂ _ _) := (rfl)

@[simp] theorem evalPsiCotangent_apply (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle)
    (Y : PsiCodomain pt) : evalPsiCotangent pt hp Y = evalCircle Y.1 p := by
  rw [evalPsiCotangent_def, LinearMap.comp_apply, LinearMap.fst_apply, AlgHom.toLinearMap_apply,
    evalCircleAlgHom_apply]

/-- Discrete exterior coordinate functional on `PsiCodomain pt` at `z ∈ lambdaCritSet pt`. -/
def lambdaCritDual (pt : WCoordM0) (z : lambdaCritSet pt) : Module.Dual ℂ (PsiCodomain pt) where
  toFun Y := Y.2.1 z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lambdaCritDual_def (pt : WCoordM0) (z : lambdaCritSet pt) :
    lambdaCritDual pt z =
      (LinearMap.proj z).comp ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)) :=
  LinearMap.ext fun _ ↦ rfl

@[simp] theorem lambdaCritDual_apply (pt : WCoordM0) (z : lambdaCritSet pt)
    (Y : PsiCodomain pt) : lambdaCritDual pt z Y = Y.2.1 z := (rfl)

/-- Discrete interior coordinate functional on `PsiCodomain pt` at `z ∈ barLambdaCritSet pt`. -/
def barLambdaCritDual (pt : WCoordM0) (z : barLambdaCritSet pt) :
    Module.Dual ℂ (PsiCodomain pt) where
  toFun Y := Y.2.2 z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem barLambdaCritDual_def (pt : WCoordM0) (z : barLambdaCritSet pt) :
    barLambdaCritDual pt z =
      (LinearMap.proj z).comp ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)) :=
  LinearMap.ext fun _ ↦ rfl

@[simp] theorem barLambdaCritDual_apply (pt : WCoordM0) (z : barLambdaCritSet pt)
    (Y : PsiCodomain pt) : barLambdaCritDual pt z Y = Y.2.2 z := (rfl)

/-- Characterization of the generalized spectrum of `U = canonicalU pt`. -/
theorem canonicalU_generalizedEigenpair_iff (pt : WCoordM0) (μ : ℂ) :
    (∃ ξ : Module.Dual ℂ (PsiCodomain pt), ξ ≠ 0 ∧ ∀ Y, ξ (canonicalU pt Y) = μ * ξ Y) ↔
      (∃ p ∈ unitCircle, μ = continuousU pt p) ∨
        (∃ z ∈ lambdaCritSet pt, μ = critValU pt z) ∨
        (∃ z ∈ barLambdaCritSet pt, μ = critValBarU pt z) := by
  classical
  constructor
  · rintro ⟨ξ, hξ0, hξ⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2, h3⟩ := hnot
    have hnonv : IsNonvanishingOnCircle (continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ) :=
      isNonvanishingOnCircle_iff.mpr fun p hp ↦ by
        rw [evalCircle_sub, evalCircle_algebraMap _ hp, ← continuousU_eq_continuousUCircle pt p]
        exact sub_ne_zero.mpr (h1 p hp).symm
    refine hξ0 (LinearMap.ext fun Y ↦ ?_)
    let Z : PsiCodomain pt :=
      (divCircle Y.1 (continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ),
        fun z ↦ (critValU pt z.1 - μ)⁻¹ * Y.2.1 z,
        fun z ↦ (critValBarU pt z.1 - μ)⁻¹ * Y.2.2 z)
    have hZY : canonicalU pt Z - μ • Z = Y := by
      refine Prod.ext ?_ (Prod.ext (funext fun z ↦ ?_) (funext fun z ↦ ?_))
      · simp only [Prod.fst_sub, canonicalU_apply, Prod.smul_fst, Z]
        rw [Algebra.smul_def, ← sub_mul]
        exact mul_divCircle_cancel Y.1 hnonv
      · simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, canonicalU_apply, Prod.smul_snd,
          Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Z, ← sub_mul]
        rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (h2 z.1 z.2).symm), one_mul]
      · simp only [Prod.snd_sub, Pi.sub_apply, canonicalU_apply, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Z, ← sub_mul]
        rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (h3 z.1 z.2).symm), one_mul]
    rw [← hZY, map_sub, map_smul, smul_eq_mul, hξ Z, sub_self, LinearMap.zero_apply]
  · rintro (⟨p, hp, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · refine ⟨evalPsiCotangent pt hp, fun h0 ↦ by
          have h := congrArg (fun ξ : Module.Dual ℂ (PsiCodomain pt) ↦ ξ (1, 0, 0)) h0
          simp [hp] at h,
        fun Y ↦ by
          rw [evalPsiCotangent_apply, evalPsiCotangent_apply, canonicalU_apply, evalCircle_mul,
            continuousU_eq_continuousUCircle pt p]⟩
    · refine ⟨lambdaCritDual pt ⟨z, hz⟩, fun h0 ↦ by
          have h := congrArg (fun ξ : Module.Dual ℂ (PsiCodomain pt) ↦
            ξ (0, Function.update 0 ⟨z, hz⟩ 1, 0)) h0
          simp at h,
        fun Y ↦ by simp [canonicalU_apply]⟩
    · refine ⟨barLambdaCritDual pt ⟨z, hz⟩, fun h0 ↦ by
          have h := congrArg (fun ξ : Module.Dual ℂ (PsiCodomain pt) ↦
            ξ (0, 0, Function.update 0 ⟨z, hz⟩ 1)) h0
          simp at h,
        fun Y ↦ by simp [canonicalU_apply]⟩

/-- Characterization of the generalized spectrum of `𝒰 = opU pt` at simple critical points. -/
theorem opU_generalizedEigenpair_iff (pt : WCoordM0) (hsim : SimpleCritPts pt) (μ : ℂ) :
    (∃ ξ : TodaCotangent, ξ ≠ 0 ∧ ∀ X, ξ (opU pt X) = μ * ξ X) ↔
      (∃ p ∈ unitCircle, μ = continuousU pt p) ∨
        (∃ z ∈ lambdaCritSet pt, μ = critValU pt z) ∨
        (∃ z ∈ barLambdaCritSet pt, μ = critValBarU pt z) := by
  rw [← canonicalU_generalizedEigenpair_iff pt μ]
  constructor
  · rintro ⟨ξ, hξ0, hξ⟩
    refine ⟨ξ.comp (canonicalPsiInv pt hsim), fun h0 ↦ hξ0 (LinearMap.ext fun X ↦ ?_), fun Y ↦ ?_⟩
    · have := LinearMap.congr_fun h0 (canonicalPsi pt X)
      simpa using this
    · simp only [LinearMap.comp_apply, ← opU_canonicalPsiInv pt hsim Y, hξ]
  · rintro ⟨η, hη0, hη⟩
    refine ⟨η.comp (canonicalPsi pt), fun h0 ↦ hη0 (LinearMap.ext fun Y ↦ ?_), fun X ↦ ?_⟩
    · have := LinearMap.congr_fun h0 (canonicalPsiInv pt hsim Y)
      simpa using this
    · simp only [LinearMap.comp_apply, canonicalPsi_opU, hη]

/-! ### §3.5 Higher-order zero annihilators, `dslope` decomposition, and eigenspace dimensions -/

/-- Annihilator subspace `{ξ ∈ ℋ(S¹)* | ∀ X, ξ (f * X) = 0}` for a germ `f : HolomorphicCircle`. -/
def contAnnihilator (f : HolomorphicCircle) : Submodule ℂ (Module.Dual ℂ HolomorphicCircle) where
  carrier := {ξ | ∀ X : HolomorphicCircle, ξ (f * X) = 0}
  add_mem' h₁ h₂ X := by simp [h₁ X, h₂ X]
  zero_mem' _ := rfl
  smul_mem' c _ h X := by simp [h X]

@[simp] theorem mem_contAnnihilator_iff {f : HolomorphicCircle}
    {ξ : Module.Dual ℂ HolomorphicCircle} :
    ξ ∈ contAnnihilator f ↔ ∀ X : HolomorphicCircle, ξ (f * X) = 0 := Iff.rfl

/-- Derivative-evaluation functional `X ↦ ((∂_z)^m X)(p)` on `HolomorphicCircle`. -/
def evalDerivCircleCotangent (p : ℂ) (hp : p ∈ unitCircle) (m : ℕ) :
    Module.Dual ℂ HolomorphicCircle :=
  (evalCircleAlgHom p hp).toLinearMap.comp (iteratedDerivCircle m)

theorem evalDerivCircleCotangent_def (p : ℂ) (hp : p ∈ unitCircle) (m : ℕ) :
    evalDerivCircleCotangent p hp m =
      (evalCircleAlgHom p hp).toLinearMap.comp (iteratedDerivCircle m) := (rfl)

private lemma iteratedDerivCircle_eq_iterate (m : ℕ) (X : HolomorphicCircle) :
    iteratedDerivCircle m X = (derivCircle ^[m]) X := by
  induction m generalizing X with
  | zero => rw [iteratedDerivCircle_zero]; rfl
  | succ m ih =>
    rw [iteratedDerivCircle_succ, ih, Function.iterate_succ_apply']

@[simp] theorem evalDerivCircleCotangent_apply (p : ℂ) (hp : p ∈ unitCircle) (m : ℕ)
    (X : HolomorphicCircle) :
    evalDerivCircleCotangent p hp m X = evalCircle ((derivCircle ^[m]) X) p := by
  rw [evalDerivCircleCotangent_def, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    evalCircleAlgHom_apply, iteratedDerivCircle_eq_iterate]

private lemma holCircle_dslope_factor (X : HolomorphicCircle) {p : ℂ} (hp : p ∈ unitCircle) :
    ∃ Y : HolomorphicCircle,
      X = algebraMap ℂ HolomorphicCircle (evalCircle X p) +
        (coordZ - algebraMap ℂ HolomorphicCircle p) * Y := by
  obtain ⟨φ, hφ, rfl⟩ := holomorphicGerms.exists_ofFun_eq X
  refine ⟨ofFunCircle (dslope φ p) (hφ.dslope p), evalCircle_ext fun z hz ↦ ?_⟩
  rw [← ofFunCircle_def, evalCircle_add, evalCircle_algebraMap _ hz, evalCircle_mul, evalCircle_sub,
    evalCircle_coordZ hz, evalCircle_algebraMap _ hz, evalCircle_ofFunCircle _ _ hz,
    evalCircle_ofFunCircle _ _ hp, evalCircle_ofFunCircle _ _ hz]
  have h := sub_smul_dslope φ p z; simp only [smul_eq_mul] at h; linear_combination -h

/-- Finite divided-difference (`dslope`) decomposition on `HolomorphicCircle` for any finite
sequence `p : Fin s → ℂ` on `unitCircle`. -/
theorem holCircle_newton_decomp :
    ∀ {s : ℕ} (p : Fin s → ℂ), (∀ i, p i ∈ unitCircle) → ∀ X : HolomorphicCircle,
      ∃ (c : Fin s → ℂ) (Y : HolomorphicCircle),
        X = (∑ k : Fin s, c k • ∏ j : Fin k.1,
              (coordZ - algebraMap ℂ HolomorphicCircle (p ⟨j.1, j.2.trans k.2⟩))) +
            (∏ i : Fin s, (coordZ - algebraMap ℂ HolomorphicCircle (p i))) * Y := by
  intro s
  induction s with
  | zero =>
    intro _ _ X
    exact ⟨Fin.elim0, X, by simp⟩
  | succ s ih =>
    intro p hp X
    obtain ⟨c', Y', hX⟩ := ih (fun i ↦ p i.castSucc) (fun i ↦ hp i.castSucc) X
    obtain ⟨Y'', hY'⟩ := holCircle_dslope_factor Y' (hp (Fin.last s))
    refine ⟨Fin.snoc c' (evalCircle Y' (p (Fin.last s))), Y'', ?_⟩
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    have hlast : (∏ j : Fin s, (coordZ - algebraMap ℂ HolomorphicCircle (p ⟨j.1, j.2.trans
        (Nat.lt_succ_self s)⟩))) =
        ∏ i : Fin s, (coordZ - algebraMap ℂ HolomorphicCircle (p i.castSucc)) := rfl
    have hsum : (∑ k : Fin s, c' k • ∏ j : Fin k.1,
          (coordZ - algebraMap ℂ HolomorphicCircle
            (p (⟨j.1, j.2.trans k.2⟩ : Fin s).castSucc))) =
        ∑ k : Fin s, c' k • ∏ j : Fin k.1,
          (coordZ - algebraMap ℂ HolomorphicCircle (p ⟨j.1, j.2.trans k.castSucc.2⟩)) := rfl
    rw [hlast, hX, hsum]
    nth_rw 1 [hY']
    rw [mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    simp only [Algebra.smul_def]
    ring

private lemma derivCircle_pow_linear (p : ℂ) (n : ℕ) :
    derivCircle ((coordZ - algebraMap ℂ HolomorphicCircle p) ^ n) =
      (n : ℂ) • (coordZ - algebraMap ℂ HolomorphicCircle p) ^ (n - 1) := by
  induction n with
  | zero => simp [derivCircle.map_one_eq_zero]
  | succ n ih =>
    rw [pow_succ, derivCircle_mul, derivCircle_sub_algebraMap, derivCircle_coordZ, mul_one, ih]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, mul_smul_comm, ← pow_succ']
      nth_rw 1 [← one_smul ℂ ((coordZ - algebraMap ℂ HolomorphicCircle p) ^ (k + 1))]
      rw [← add_smul]; congr 1; push_cast; ring

private lemma evalCircle_iteratedDerivCircle_pow_mul_eq_zero {p : ℂ} (hp : p ∈ unitCircle) :
    ∀ {m n : ℕ} (R : HolomorphicCircle), m < n →
      evalCircle ((derivCircle ^[m]) ((coordZ - algebraMap ℂ HolomorphicCircle p) ^ n * R)) p =
        0 := by
  intro m
  induction m with
  | zero =>
    intro n R hmn
    cases n with
    | zero => omega
    | succ n =>
      simp [evalCircle_pow _ _ hp, evalCircle_coordZ hp, evalCircle_algebraMap _ hp]
  | succ m ih =>
    intro n R hmn
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply, derivCircle_mul, derivCircle_pow_linear,
        Nat.add_sub_cancel, pow_succ]
      have hrew : (coordZ - algebraMap ℂ HolomorphicCircle p) ^ n *
            (coordZ - algebraMap ℂ HolomorphicCircle p) * derivCircle R +
          R * (((n + 1 : ℕ) : ℂ) • (coordZ - algebraMap ℂ HolomorphicCircle p) ^ n) =
          (coordZ - algebraMap ℂ HolomorphicCircle p) ^ n *
            ((coordZ - algebraMap ℂ HolomorphicCircle p) * derivCircle R +
              ((n + 1 : ℕ) : ℂ) • R) := by
        simp only [Algebra.smul_def]; ring
      rw [hrew]
      exact ih _ (by omega)

private lemma evalCircle_iteratedDerivCircle_pow_mul_eq_factorial {p : ℂ} (hp : p ∈ unitCircle) :
    ∀ (k : ℕ) (Q : HolomorphicCircle),
      evalCircle ((derivCircle ^[k]) ((coordZ - algebraMap ℂ HolomorphicCircle p) ^ k * Q)) p =
        (k.factorial : ℂ) * evalCircle Q p := by
  intro k
  induction k with
  | zero => intro Q; simp
  | succ k ih =>
    intro Q
    rw [Function.iterate_succ_apply, derivCircle_mul, derivCircle_pow_linear, Nat.add_sub_cancel]
    have hsplit : (coordZ - algebraMap ℂ HolomorphicCircle p) ^ (k + 1) * derivCircle Q +
        Q * (((k + 1 : ℕ) : ℂ) • (coordZ - algebraMap ℂ HolomorphicCircle p) ^ k) =
        (coordZ - algebraMap ℂ HolomorphicCircle p) ^ (k + 1) * derivCircle Q +
          ((k + 1 : ℕ) : ℂ) • ((coordZ - algebraMap ℂ HolomorphicCircle p) ^ k * Q) := by
      simp only [Algebra.smul_def]; ring
    rw [hsplit, ← iteratedDerivCircle_eq_iterate, map_add, map_smul,
      iteratedDerivCircle_eq_iterate, iteratedDerivCircle_eq_iterate, evalCircle_add,
      evalCircle_smul, evalCircle_iteratedDerivCircle_pow_mul_eq_zero hp _ (Nat.lt_succ_self k),
      zero_add, ih Q, Nat.factorial_succ, Nat.cast_mul]; ring

private lemma contAnnihilator_eq_of_mul_nonvanishing {f g : HolomorphicCircle}
    (hg : IsNonvanishingOnCircle g) :
    contAnnihilator (f * g) = contAnnihilator f := by
  ext ξ; simp only [mem_contAnnihilator_iff]
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · have h1 := h (invCircle g * X)
    rwa [mul_assoc, ← mul_assoc g, mul_invCircle_cancel hg, one_mul] at h1
  · rw [mul_assoc]; exact h (g * X)

private lemma evalDerivCircleCotangent_mem_contAnnihilator {s : ℕ} {p : Fin s → ℂ}
    (hp : ∀ i, p i ∈ unitCircle) (N : Fin s → ℕ) (i : Fin s) (m : Fin (N i)) :
    evalDerivCircleCotangent (p i) (hp i) m.1 ∈
      contAnnihilator (∏ j : Fin s, (coordZ - algebraMap ℂ HolomorphicCircle (p j)) ^ N j) := by
  classical
  intro X
  rw [evalDerivCircleCotangent_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc]
  exact evalCircle_iteratedDerivCircle_pow_mul_eq_zero (hp i) _ m.2

private lemma linearIndependent_evalDerivCircleCotangent {s : ℕ} {p : Fin s → ℂ}
    (hp_inj : Function.Injective p) (hp : ∀ i, p i ∈ unitCircle) (N : Fin s → ℕ) :
    LinearIndependent ℂ
      (fun x : (i : Fin s) × Fin (N i) ↦ evalDerivCircleCotangent (p x.1) (hp x.1) x.2.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc x
  rcases x with ⟨i₀, ⟨k, hk⟩⟩
  suffices h : ∀ d : ℕ, ∀ m : ℕ, (hm : m < N i₀) → N i₀ - 1 - m ≤ d → c ⟨i₀, ⟨m, hm⟩⟩ = 0 from
    h (N i₀) k hk (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm hle
    have hmax : m = N i₀ - 1 := by omega
    let Q : HolomorphicCircle :=
      ∏ j ∈ Finset.univ.erase i₀, (coordZ - algebraMap ℂ HolomorphicCircle (p j)) ^ N j
    let T : HolomorphicCircle := (coordZ - algebraMap ℂ HolomorphicCircle (p i₀)) ^ m * Q
    have h0 := LinearMap.congr_fun hc T
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at h0
    rw [Finset.sum_eq_single ⟨i₀, ⟨m, hm⟩⟩] at h0
    · rw [evalDerivCircleCotangent_apply,
        evalCircle_iteratedDerivCircle_pow_mul_eq_factorial (hp i₀) m Q] at h0
      have hQ0 : evalCircle Q (p i₀) ≠ 0 := by
        rw [show evalCircle Q (p i₀) = ∏ j ∈ Finset.univ.erase i₀, (p i₀ - p j) ^ N j from by
          rw [← evalCircleAlgHom_apply _ (hp i₀), map_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [map_pow, evalCircleAlgHom_apply, evalCircle_sub, evalCircle_coordZ (hp i₀),
            evalCircle_algebraMap _ (hp i₀)]]
        exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ (sub_ne_zero.mpr
          fun heq ↦ (Finset.mem_erase.mp hj).1 (hp_inj heq.symm))
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero hfac hQ0)
    · rintro ⟨j, ⟨r, hr⟩⟩ _ hne
      by_cases hji : j = i₀
      · subst hji
        have hrm : r < m := by
          have : r ≠ m := fun heq ↦ hne (by subst heq; rfl)
          omega
        rw [evalDerivCircleCotangent_apply,
          evalCircle_iteratedDerivCircle_pow_mul_eq_zero (hp j) Q hrm, mul_zero]
      · have hmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hT : T = (coordZ - algebraMap ℂ HolomorphicCircle (p j)) ^ N j *
            ((coordZ - algebraMap ℂ HolomorphicCircle (p i₀)) ^ m *
              ∏ l ∈ (Finset.univ.erase i₀).erase j,
                (coordZ - algebraMap ℂ HolomorphicCircle (p l)) ^ N l) := by
          dsimp only [T, Q]
          rw [← Finset.mul_prod_erase _ _ hmem]; ring
        rw [evalDerivCircleCotangent_apply, hT,
          evalCircle_iteratedDerivCircle_pow_mul_eq_zero (hp j) _ hr, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | succ d ih =>
    intro m hm hle
    by_cases hlt : N i₀ - 1 - m ≤ d
    · exact ih m hm hlt
    · let Q : HolomorphicCircle :=
        ∏ j ∈ Finset.univ.erase i₀, (coordZ - algebraMap ℂ HolomorphicCircle (p j)) ^ N j
      let T : HolomorphicCircle := (coordZ - algebraMap ℂ HolomorphicCircle (p i₀)) ^ m * Q
      have h0 := LinearMap.congr_fun hc T
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at h0
      rw [Finset.sum_eq_single ⟨i₀, ⟨m, hm⟩⟩] at h0
      · rw [evalDerivCircleCotangent_apply,
          evalCircle_iteratedDerivCircle_pow_mul_eq_factorial (hp i₀) m Q] at h0
        have hQ0 : evalCircle Q (p i₀) ≠ 0 := by
          rw [show evalCircle Q (p i₀) = ∏ j ∈ Finset.univ.erase i₀, (p i₀ - p j) ^ N j from by
            rw [← evalCircleAlgHom_apply _ (hp i₀), map_prod]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [map_pow, evalCircleAlgHom_apply, evalCircle_sub, evalCircle_coordZ (hp i₀),
              evalCircle_algebraMap _ (hp i₀)]]
          exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ (sub_ne_zero.mpr
            fun heq ↦ (Finset.mem_erase.mp hj).1 (hp_inj heq.symm))
        exact (mul_eq_zero.mp h0).resolve_right
          (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) hQ0)
      · rintro ⟨j, ⟨r, hr⟩⟩ _ hne
        by_cases hji : j = i₀
        · subst hji
          by_cases hrm : r < m
          · rw [evalDerivCircleCotangent_apply,
              evalCircle_iteratedDerivCircle_pow_mul_eq_zero (hp j) Q hrm, mul_zero]
          · have hgt : m < r := by
              have : r ≠ m := fun heq ↦ hne (by subst heq; rfl)
              omega
            rw [ih r hr (by omega), zero_mul]
        · have hmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have hT : T = (coordZ - algebraMap ℂ HolomorphicCircle (p j)) ^ N j *
              ((coordZ - algebraMap ℂ HolomorphicCircle (p i₀)) ^ m *
                ∏ l ∈ (Finset.univ.erase i₀).erase j,
                  (coordZ - algebraMap ℂ HolomorphicCircle (p l)) ^ N l) := by
            dsimp only [T, Q]
            rw [← Finset.mul_prod_erase _ _ hmem]; ring
          rw [evalDerivCircleCotangent_apply, hT,
            evalCircle_iteratedDerivCircle_pow_mul_eq_zero (hp j) _ hr, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma finite_and_finrank_le_contAnnihilator_prod {s : ℕ} (p : Fin s → ℂ)
    (hp : ∀ i, p i ∈ unitCircle) :
    let W := contAnnihilator (∏ i : Fin s, (coordZ - algebraMap ℂ HolomorphicCircle (p i)))
    Module.Finite ℂ W ∧ Module.finrank ℂ W ≤ s := by
  intro W
  let B : Fin s → HolomorphicCircle := fun k ↦
    ∏ j : Fin k.1, (coordZ - algebraMap ℂ HolomorphicCircle (p ⟨j.1, j.2.trans k.2⟩))
  let Φ : W →ₗ[ℂ] (Fin s → ℂ) :=
    { toFun := fun ξ k ↦ ξ.1 (B k)
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    refine Subtype.ext (LinearMap.ext fun X ↦ ?_)
    obtain ⟨c, Y, hX⟩ := holCircle_newton_decomp p hp X
    rw [hX, map_add, map_sum, ξ.2 Y, add_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hk : ξ.1 (B k) = 0 := congrFun hξ k
      rw [map_smul, smul_eq_mul, hk, mul_zero]
  have hfin : Module.Finite ℂ W := Module.Finite.of_injective Φ hΦ
  exact ⟨hfin, by simpa using LinearMap.finrank_le_finrank_of_injective hΦ⟩

private lemma finite_and_finrank_le_contAnnihilator_prod_pow {s : ℕ} (p : Fin s → ℂ)
    (hp : ∀ i, p i ∈ unitCircle) (N : Fin s → ℕ) :
    let P := ∏ i : Fin s, (coordZ - algebraMap ℂ HolomorphicCircle (p i)) ^ N i
    Module.Finite ℂ (contAnnihilator P) ∧
      Module.finrank ℂ (contAnnihilator P) ≤ ∑ i : Fin s, N i := by
  intro P
  let e : ((i : Fin s) × Fin (N i)) ≃ Fin (∑ i : Fin s, N i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let q : Fin (∑ i : Fin s, N i) → ℂ := fun k ↦ p (e.symm k).1
  have hq : ∀ k, q k ∈ unitCircle := fun k ↦ hp _
  have hP :
      ∏ k : Fin (∑ i : Fin s, N i), (coordZ - algebraMap ℂ HolomorphicCircle (q k)) = P := by
    dsimp only [q, P]
    rw [Fintype.prod_equiv e.symm _
      (fun x : (i : Fin s) × Fin (N i) ↦ coordZ - algebraMap ℂ HolomorphicCircle (p x.1))
      fun _ ↦ rfl]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have res := finite_and_finrank_le_contAnnihilator_prod q hq
  rwa [hP] at res

/-- Basis of `contAnnihilator (u_hol - μ)` by derivative-evaluation functionals when `u_hol - μ`
factors into higher-order linear factors on `unitCircle` times a nonvanishing germ. -/
def contAnnihilatorBasisOfProdPow {u_hol g : HolomorphicCircle} {μ : ℂ} {s : ℕ}
    {p : Fin s → ℂ} (hp_inj : Function.Injective p) (hp : ∀ i, p i ∈ unitCircle)
    (N : Fin s → ℕ) (hg : IsNonvanishingOnCircle g)
    (hfac : u_hol - algebraMap ℂ HolomorphicCircle μ =
      (∏ i : Fin s, (coordZ - algebraMap ℂ HolomorphicCircle (p i)) ^ N i) * g) :
    Module.Basis ((i : Fin s) × Fin (N i)) ℂ
      (contAnnihilator (u_hol - algebraMap ℂ HolomorphicCircle μ)) := by
  let P : HolomorphicCircle := ∏ i : Fin s, (coordZ - algebraMap ℂ HolomorphicCircle (p i)) ^ N i
  have heq : contAnnihilator (u_hol - algebraMap ℂ HolomorphicCircle μ) = contAnnihilator P := by
    rw [hfac, contAnnihilator_eq_of_mul_nonvanishing hg]
  obtain ⟨hfinP, hleP⟩ := finite_and_finrank_le_contAnnihilator_prod_pow p hp N
  have hfin : Module.Finite ℂ (contAnnihilator (u_hol - algebraMap ℂ HolomorphicCircle μ)) := by
    rw [heq]; exact hfinP
  have hle : Module.finrank ℂ (contAnnihilator (u_hol - algebraMap ℂ HolomorphicCircle μ)) ≤
      ∑ i : Fin s, N i := by
    rw [heq]; exact hleP
  let v : (i : Fin s) × Fin (N i) →
      contAnnihilator (u_hol - algebraMap ℂ HolomorphicCircle μ) :=
    fun x ↦ ⟨evalDerivCircleCotangent (p x.1) (hp x.1) x.2.1,
      heq ▸ evalDerivCircleCotangent_mem_contAnnihilator hp N x.1 x.2⟩
  have hli : LinearIndependent ℂ v := by
    have hli0 := linearIndependent_evalDerivCircleCotangent hp_inj hp N
    exact hli0.of_comp (contAnnihilator (u_hol - algebraMap ℂ HolomorphicCircle μ)).subtype
  have hcard : Fintype.card ((i : Fin s) × Fin (N i)) =
      Module.finrank ℂ (contAnnihilator (u_hol - algebraMap ℂ HolomorphicCircle μ)) := by
    have h1 : Fintype.card ((i : Fin s) × Fin (N i)) ≤
        Module.finrank ℂ (contAnnihilator (u_hol - algebraMap ℂ HolomorphicCircle μ)) :=
      hli.fintype_card_le_finrank
    have h2 : Fintype.card ((i : Fin s) × Fin (N i)) = ∑ i : Fin s, N i := by
      simp [Fintype.card_sigma]
    omega
  exact Module.Basis.mk hli
    ((Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans hcard)).ge)

@[simp] theorem contAnnihilatorBasisOfProdPow_apply {u_hol g : HolomorphicCircle} {μ : ℂ} {s : ℕ}
    {p : Fin s → ℂ} (hp_inj : Function.Injective p) (hp : ∀ i, p i ∈ unitCircle)
    (N : Fin s → ℕ) (hg : IsNonvanishingOnCircle g)
    (hfac : u_hol - algebraMap ℂ HolomorphicCircle μ =
      (∏ i : Fin s, (coordZ - algebraMap ℂ HolomorphicCircle (p i)) ^ N i) * g)
    (x : (i : Fin s) × Fin (N i)) :
    (contAnnihilatorBasisOfProdPow hp_inj hp N hg hfac x : Module.Dual ℂ HolomorphicCircle) =
      evalDerivCircleCotangent (p x.1) (hp x.1) x.2.1 := by
  dsimp only [contAnnihilatorBasisOfProdPow]
  rw [Module.Basis.mk_apply]

/-- Finite-dimensionality of `contAnnihilator (u_hol - μ)` for higher-order zeros on `S¹`. -/
theorem finite_contAnnihilator_of_prod_pow {u_hol g : HolomorphicCircle} {μ : ℂ} {s : ℕ}
    {p : Fin s → ℂ} (hp_inj : Function.Injective p) (hp : ∀ i, p i ∈ unitCircle)
    (N : Fin s → ℕ) (hg : IsNonvanishingOnCircle g)
    (hfac : u_hol - algebraMap ℂ HolomorphicCircle μ =
      (∏ i : Fin s, (coordZ - algebraMap ℂ HolomorphicCircle (p i)) ^ N i) * g) :
    Module.Finite ℂ (contAnnihilator (u_hol - algebraMap ℂ HolomorphicCircle μ)) :=
  Module.Finite.of_basis (contAnnihilatorBasisOfProdPow hp_inj hp N hg hfac)

/-- Dimension formula `finrank = ∑ i, N i` for `contAnnihilator (u_hol - μ)` with higher-order
zeros on `unitCircle`. -/
theorem finrank_contAnnihilator_of_prod_pow {u_hol g : HolomorphicCircle} {μ : ℂ} {s : ℕ}
    {p : Fin s → ℂ} (hp_inj : Function.Injective p) (hp : ∀ i, p i ∈ unitCircle)
    (N : Fin s → ℕ) (hg : IsNonvanishingOnCircle g)
    (hfac : u_hol - algebraMap ℂ HolomorphicCircle μ =
      (∏ i : Fin s, (coordZ - algebraMap ℂ HolomorphicCircle (p i)) ^ N i) * g) :
    Module.finrank ℂ (contAnnihilator (u_hol - algebraMap ℂ HolomorphicCircle μ)) =
      ∑ i : Fin s, N i := by
  rw [Module.finrank_eq_card_basis (contAnnihilatorBasisOfProdPow hp_inj hp N hg hfac),
    Fintype.card_sigma]
  simp

/-- Preimage `{p ∈ unitCircle | u_p = μ}` of a spectral value `μ` under the continuous spectrum. -/
def contEigenPreimage (pt : WCoordM0) (μ : ℂ) : Set ℂ :=
  {p ∈ unitCircle | continuousU pt p = μ}

@[simp] theorem mem_contEigenPreimage_iff {pt : WCoordM0} {μ p : ℂ} :
    p ∈ contEigenPreimage pt μ ↔ p ∈ unitCircle ∧ continuousU pt p = μ := Iff.rfl

/-- For every `pt : WCoordM0` and `μ : ℂ`, the preimage `{p ∈ S¹ | u_p = μ}` is finite. -/
theorem finite_contEigenPreimage (pt : WCoordM0) (μ : ℂ) : (contEigenPreimage pt μ).Finite := by
  let f := continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ
  obtain ⟨φ, hφ, hf⟩ := holomorphicGerms.exists_ofFun_eq f
  by_contra hinf
  obtain ⟨p₀, hp₀, hacc⟩ := (Set.not_finite.mp hinf).exists_accPt_of_subset_isCompact
    isCompact_unitCircle fun _ hp ↦ hp.1
  have hfreq : ∃ᶠ z in 𝓝[≠] p₀, φ z = 0 :=
    (frequently_nhdsWithin_iff.mpr <| (accPt_iff_frequently.mp hacc).mono fun z hz ↦
      ⟨hz.2, hz.1⟩).mono fun z ⟨hzS, hzu⟩ ↦ by
        have h1 := congrArg (fun g ↦ evalCircle g z) hf
        rw [← ofFunCircle_def, evalCircle_ofFunCircle _ _ hzS] at h1
        rw [h1, evalCircle_sub, evalCircle_algebraMap _ hzS,
          ← continuousU_eq_continuousUCircle pt z, hzu, sub_self]
  have hev : φ =ᶠ[𝓝 p₀] 0 := by
    rcases (hφ p₀ hp₀).eventually_eq_zero_or_eventually_ne_zero with hev | hne
    · exact hev
    · obtain ⟨z, hz0, hzne⟩ := (hfreq.and_eventually hne).exists
      exact absurd hz0 hzne
  have hd0 : deriv φ p₀ = 0 := by simpa using hev.deriv_eq
  have hdne := evalCircle_derivCircle_continuousUCircle_ne_zero pt hp₀
  rw [← derivCircle_sub_algebraMap (continuousUCircle pt) μ] at hdne
  change evalCircle (derivCircle f) p₀ ≠ 0 at hdne
  rw [← hf, ← ofFunCircle_def, evalCircle_derivCircle_ofFunCircle _ _ hp₀] at hdne
  exact hdne hd0

private lemma holCircle_simple_factor_finset :
    ∀ (S : Finset ℂ) (f : HolomorphicCircle),
      (∀ z ∈ S, z ∈ unitCircle ∧ evalCircle f z = 0 ∧ evalCircle (derivCircle f) z ≠ 0) →
      (∀ z ∈ unitCircle, evalCircle f z = 0 → z ∈ S) →
      ∃ g : HolomorphicCircle, IsNonvanishingOnCircle g ∧
        f = (∏ p ∈ S, (coordZ - algebraMap ℂ HolomorphicCircle p)) * g := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
    intro f _ hzeros
    exact ⟨f, isNonvanishingOnCircle_iff.mpr fun z hz h0 ↦ by simpa using hzeros z hz h0,
      by simp⟩
  | @insert a s has ih =>
    intro f hS hzeros
    have ha := hS a (Finset.mem_insert_self a s)
    obtain ⟨f₁, hf₁⟩ := holCircle_dslope_factor f ha.1
    rw [ha.2.1, map_zero, zero_add] at hf₁
    have hderiv : derivCircle f = f₁ + (coordZ - algebraMap ℂ HolomorphicCircle a) *
        derivCircle f₁ := by
      rw [hf₁, derivCircle_mul, derivCircle_sub_algebraMap, derivCircle_coordZ, mul_one]; ring
    have hf₁_a : evalCircle f₁ a ≠ 0 := by
      have h1 := congrArg (fun g ↦ evalCircle g a) hderiv
      simp only [evalCircle_add, evalCircle_mul, evalCircle_sub, evalCircle_coordZ ha.1,
        evalCircle_algebraMap _ ha.1, sub_self, zero_mul, add_zero] at h1
      rw [← h1]; exact ha.2.2
    obtain ⟨g, hg, hf₁g⟩ := ih f₁ (fun z hz ↦ by
      have hzS := hS z (Finset.mem_insert_of_mem hz)
      have hza : z ≠ a := fun h ↦ has (h ▸ hz)
      have hfz : evalCircle f₁ z = 0 := by
        have h1 := congrArg (fun g ↦ evalCircle g z) hf₁
        simp only [evalCircle_mul, evalCircle_sub, evalCircle_coordZ hzS.1,
          evalCircle_algebraMap _ hzS.1, hzS.2.1] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (sub_ne_zero.mpr hza)
      have hdfz : evalCircle (derivCircle f₁) z ≠ 0 := by
        have h1 := congrArg (fun g ↦ evalCircle g z) hderiv
        simp only [evalCircle_add, evalCircle_mul, evalCircle_sub, evalCircle_coordZ hzS.1,
          evalCircle_algebraMap _ hzS.1, hfz, zero_add] at h1
        intro h0; rw [h0, mul_zero] at h1; exact hzS.2.2 h1
      exact ⟨hzS.1, hfz, hdfz⟩) (fun z hz h0 ↦ by
        have hza : z ≠ a := fun h ↦ hf₁_a (h ▸ h0)
        have hfz : evalCircle f z = 0 := by rw [hf₁, evalCircle_mul, h0, mul_zero]
        exact (Finset.mem_insert.mp (hzeros z hz hfz)).resolve_left hza)
    refine ⟨g, hg, ?_⟩
    rw [hf₁, hf₁g, Finset.prod_insert has, mul_assoc]

/-- Simple-root factorization of `u_z - μ` along `unitCircle` for `pt : WCoordM0`. -/
theorem continuousUCircle_sub_eq_prod_mul (pt : WCoordM0) (μ : ℂ) :
    ∃ g : HolomorphicCircle, IsNonvanishingOnCircle g ∧
      continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ =
        (∏ p ∈ (finite_contEigenPreimage pt μ).toFinset,
          (coordZ - algebraMap ℂ HolomorphicCircle p)) * g := by
  refine holCircle_simple_factor_finset (finite_contEigenPreimage pt μ).toFinset
    (continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ) ?_ ?_
  · intro z hz
    have hz' := (finite_contEigenPreimage pt μ).mem_toFinset.mp hz
    refine ⟨hz'.1, ?_, ?_⟩
    · rw [evalCircle_sub, evalCircle_algebraMap _ hz'.1, ← continuousU_eq_continuousUCircle pt z,
        hz'.2, sub_self]
    · rw [derivCircle_sub_algebraMap]
      exact evalCircle_derivCircle_continuousUCircle_ne_zero pt hz'.1
  · intro z hz h0
    rw [evalCircle_sub, evalCircle_algebraMap _ hz, ← continuousU_eq_continuousUCircle pt z,
      sub_eq_zero] at h0
    exact (finite_contEigenPreimage pt μ).mem_toFinset.mpr ⟨hz, h0⟩

/-- Generalized eigenspace `{ξ ∈ (PsiCodomain pt)* | ∀ Y, ξ (U Y) = μ * ξ Y}` of `U`. -/
def genEigenspaceU (pt : WCoordM0) (μ : ℂ) : Submodule ℂ (Module.Dual ℂ (PsiCodomain pt)) where
  carrier := {ξ | ∀ Y : PsiCodomain pt, ξ (canonicalU pt Y) = μ * ξ Y}
  add_mem' h₁ h₂ Y := by simp only [LinearMap.add_apply, h₁ Y, h₂ Y, mul_add]
  zero_mem' _ := by simp
  smul_mem' c _ h Y := by simp only [LinearMap.smul_apply, smul_eq_mul, h Y, mul_left_comm]

@[simp] theorem mem_genEigenspaceU_iff {pt : WCoordM0} {μ : ℂ}
    {ξ : Module.Dual ℂ (PsiCodomain pt)} :
    ξ ∈ genEigenspaceU pt μ ↔ ∀ Y : PsiCodomain pt, ξ (canonicalU pt Y) = μ * ξ Y := Iff.rfl

/-- Generalized eigenspace `{ξ ∈ T^*_{λ̂} M | ∀ X, ξ (𝒰 X) = μ * ξ X}` of `𝒰 = opU pt`. -/
def genEigenspaceOpU (pt : WCoordM0) (μ : ℂ) : Submodule ℂ TodaCotangent where
  carrier := {ξ | ∀ X : TodaWTangent, ξ (opU pt X) = μ * ξ X}
  add_mem' h₁ h₂ X := by simp [h₁ X, h₂ X, mul_add]
  zero_mem' _ := by simp
  smul_mem' c _ h X := by simp [h X, mul_left_comm]

@[simp] theorem mem_genEigenspaceOpU_iff {pt : WCoordM0} {μ : ℂ} {ξ : TodaCotangent} :
    ξ ∈ genEigenspaceOpU pt μ ↔ ∀ X : TodaWTangent, ξ (opU pt X) = μ * ξ X := Iff.rfl

private lemma genEigenspaceU_decomp_equiv (pt : WCoordM0) (μ : ℂ) :
    Nonempty (genEigenspaceU pt μ ≃ₗ[ℂ]
      contAnnihilator (continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ) ×
        ({z : lambdaCritSet pt | critValU pt z.1 = μ} → ℂ) ×
        ({z : barLambdaCritSet pt | critValBarU pt z.1 = μ} → ℂ)) := by
  classical
  have hfinL : Set.Finite {z : lambdaCritSet pt | critValU pt z.1 = μ} :=
    have : Finite (lambdaCritSet pt) := (finite_lambdaCritSet pt).to_subtype
    Set.toFinite _
  have hfinB : Set.Finite {z : barLambdaCritSet pt | critValBarU pt z.1 = μ} :=
    have : Finite (barLambdaCritSet pt) := (finite_barLambdaCritSet pt).to_subtype
    Set.toFinite _
  let sL := hfinL.toFinset
  let sB := hfinB.toFinset
  let fL : Fintype (lambdaCritSet pt) := (finite_lambdaCritSet pt).fintype
  let fB : Fintype (barLambdaCritSet pt) := (finite_barLambdaCritSet pt).fintype
  refine ⟨{
    toFun := fun ξ ↦
      (⟨ξ.1.comp (LinearMap.inl ℂ _ _), fun X ↦ by
          have hcanon : canonicalU pt (X, 0, 0) = (continuousUCircle pt * X, 0, 0) := by
            rw [canonicalU_apply]
            exact Prod.ext rfl
              (Prod.ext (funext fun _ ↦ mul_zero _) (funext fun _ ↦ mul_zero _))
          have hsub : ((continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ) * X,
              (0 : (lambdaCritSet pt → ℂ) × (barLambdaCritSet pt → ℂ))) =
              canonicalU pt (X, 0, 0) - μ • (X, 0, 0) := by
            rw [hcanon]
            refine Prod.ext (by simp [sub_mul, Algebra.smul_def])
              (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))
          rw [LinearMap.comp_apply, LinearMap.inl_apply, hsub, map_sub, map_smul, smul_eq_mul,
            ξ.2 (X, 0, 0), sub_self]⟩,
       fun z ↦ ξ.1 (0, Function.update 0 z.1 1, 0),
       fun z ↦ ξ.1 (0, 0, Function.update 0 z.1 1))
    invFun := fun p ↦
      ⟨{ toFun := fun Y ↦ p.1.1 Y.1 +
            (∑ z ∈ sL.attach, p.2.1 ⟨z.1, hfinL.mem_toFinset.mp z.2⟩ * Y.2.1 z.1) +
            (∑ z ∈ sB.attach, p.2.2 ⟨z.1, hfinB.mem_toFinset.mp z.2⟩ * Y.2.2 z.1)
         map_add' := fun Y₁ Y₂ ↦ by
           simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add,
             Finset.sum_add_distrib]
           ring
         map_smul' := fun c Y ↦ by
           simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
             map_smul, ← mul_left_comm c, ← Finset.mul_sum]; ring },
       fun Y ↦ by
         have h1 : p.1.1 (continuousUCircle pt * Y.1) = μ * p.1.1 Y.1 := by
           have h0 := p.1.2 Y.1
           rw [sub_mul, map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul, sub_eq_zero] at h0
           exact h0
         have h2 : (∑ z ∈ sL.attach, p.2.1 ⟨z.1, hfinL.mem_toFinset.mp z.2⟩ *
             (critValU pt z.1.1 * Y.2.1 z.1)) =
             μ * ∑ z ∈ sL.attach, p.2.1 ⟨z.1, hfinL.mem_toFinset.mp z.2⟩ * Y.2.1 z.1 := by
           rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
           rw [hfinL.mem_toFinset.mp z.2]; ring
         have h3 : (∑ z ∈ sB.attach, p.2.2 ⟨z.1, hfinB.mem_toFinset.mp z.2⟩ *
             (critValBarU pt z.1.1 * Y.2.2 z.1)) =
             μ * ∑ z ∈ sB.attach, p.2.2 ⟨z.1, hfinB.mem_toFinset.mp z.2⟩ * Y.2.2 z.1 := by
           rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
           rw [hfinB.mem_toFinset.mp z.2]; ring
         simp only [canonicalU_apply, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, h3]; ring⟩
    left_inv := fun ξ ↦ Subtype.ext (LinearMap.ext fun Y ↦ by
      have hdecomp : Y = (Y.1, 0, 0) +
          (∑ z ∈ fL.elems, Y.2.1 z • ((0, Function.update 0 z 1, 0) : PsiCodomain pt)) +
          (∑ z ∈ fB.elems, Y.2.2 z • ((0, 0, Function.update 0 z 1) : PsiCodomain pt)) := by
        refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_))
        · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Pi.zero_apply, zero_add,
            Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Prod.smul_snd, Prod.smul_fst,
            Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single w]
          · simp
          · intro z _ hzw; simp [Function.update_of_ne (Ne.symm hzw)]
          · intro hnot; exact absurd (fL.complete w) hnot
        · simp only [Prod.snd_add, Pi.add_apply, Pi.zero_apply, zero_add, Prod.snd_sum,
            Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single w]
          · simp
          · intro z _ hzw; simp [Function.update_of_ne (Ne.symm hzw)]
          · intro hnot; exact absurd (fB.complete w) hnot
      have hzeroL : ∀ z : lambdaCritSet pt, critValU pt z.1 ≠ μ →
          ξ.1 ((0, Function.update 0 z 1, 0) : PsiCodomain pt) = 0 := fun z hne ↦ by
        have h := ξ.2 ((0, Function.update 0 z 1, 0) : PsiCodomain pt)
        have hU : canonicalU pt ((0, Function.update 0 z 1, 0) : PsiCodomain pt) =
            critValU pt z.1 • ((0, Function.update 0 z 1, 0) : PsiCodomain pt) := by
          refine Prod.ext (by simp) (Prod.ext (funext fun w ↦ ?_) (funext fun _ ↦ by simp))
          by_cases hw : w = z
          · subst hw; simp
          · simp [hw]
        rw [hU, map_smul, smul_eq_mul] at h
        exact (mul_eq_zero.mp (by linear_combination h)).resolve_left (sub_ne_zero.mpr hne)
      have hzeroB : ∀ z : barLambdaCritSet pt, critValBarU pt z.1 ≠ μ →
          ξ.1 ((0, 0, Function.update 0 z 1) : PsiCodomain pt) = 0 := fun z hne ↦ by
        have h := ξ.2 ((0, 0, Function.update 0 z 1) : PsiCodomain pt)
        have hU : canonicalU pt ((0, 0, Function.update 0 z 1) : PsiCodomain pt) =
            critValBarU pt z.1 • ((0, 0, Function.update 0 z 1) : PsiCodomain pt) := by
          refine Prod.ext (by simp) (Prod.ext (funext fun _ ↦ by simp) (funext fun w ↦ ?_))
          by_cases hw : w = z
          · subst hw; simp
          · simp [hw]
        rw [hU, map_smul, smul_eq_mul] at h
        exact (mul_eq_zero.mp (by linear_combination h)).resolve_left (sub_ne_zero.mpr hne)
      conv_rhs => rw [hdecomp]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
        LinearMap.comp_apply, LinearMap.inl_apply]
      congr 1
      · congr 1
        symm
        rw [← Finset.sum_subset (fun z _ ↦ fL.complete z) (fun z _ hnot ↦ by
          rw [hzeroL z (fun heq ↦ hnot (hfinL.mem_toFinset.mpr heq)), mul_zero])]
        rw [← Finset.sum_attach sL (fun z ↦ Y.2.1 z * ξ.1 (0, Function.update 0 z 1, 0))]
        exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
      · symm
        rw [← Finset.sum_subset (fun z _ ↦ fB.complete z) (fun z _ hnot ↦ by
          rw [hzeroB z (fun heq ↦ hnot (hfinB.mem_toFinset.mpr heq)), mul_zero])]
        rw [← Finset.sum_attach sB (fun z ↦ Y.2.2 z * ξ.1 (0, 0, Function.update 0 z 1))]
        exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _)
    right_inv := fun ⟨η, a, b⟩ ↦ Prod.ext (Subtype.ext (LinearMap.ext fun X ↦ by simp))
      (Prod.ext (funext fun z ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single_of_mem ⟨z.1, hfinL.mem_toFinset.mpr z.2⟩ (Finset.mem_attach _ _)
          (fun w _ hne ↦ by
            have : w.1 ≠ z.1 := fun h ↦ hne (Subtype.ext h)
            simp [Function.update_of_ne this])]
        simp) (funext fun z ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero]
        rw [Finset.sum_eq_single_of_mem ⟨z.1, hfinB.mem_toFinset.mpr z.2⟩ (Finset.mem_attach _ _)
          (fun w _ hne ↦ by
            have : w.1 ≠ z.1 := fun h ↦ hne (Subtype.ext h)
            simp [Function.update_of_ne this])]
        simp))
    map_add' := fun _ _ ↦ Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ rfl))
      (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))
    map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext (LinearMap.ext fun _ ↦ rfl))
      (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)) }⟩

private lemma finite_and_finrank_contAnnihilator_continuousU (pt : WCoordM0) (μ : ℂ) :
    Module.Finite ℂ (contAnnihilator (continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ)) ∧
      Module.finrank ℂ
          (contAnnihilator (continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ)) =
        (contEigenPreimage pt μ).ncard := by
  classical
  obtain ⟨g, hg, hfac⟩ := continuousUCircle_sub_eq_prod_mul pt μ
  let S := (finite_contEigenPreimage pt μ).toFinset
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let p : Fin S.card → ℂ := fun i ↦ (e i).1
  have hp_inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hp : ∀ i, p i ∈ unitCircle := fun i ↦
    ((finite_contEigenPreimage pt μ).mem_toFinset.mp (e i).2).1
  have hfac' : continuousUCircle pt - algebraMap ℂ HolomorphicCircle μ =
      (∏ i : Fin S.card, (coordZ - algebraMap ℂ HolomorphicCircle (p i)) ^ (1 : ℕ)) * g := by
    rw [hfac]; congr 1
    simp only [pow_one]
    rw [← Finset.prod_coe_sort S (fun a ↦ coordZ - algebraMap ℂ HolomorphicCircle a)]
    exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
  refine ⟨finite_contAnnihilator_of_prod_pow hp_inj hp (fun _ ↦ 1) hg hfac', ?_⟩
  rw [finrank_contAnnihilator_of_prod_pow hp_inj hp (fun _ ↦ 1) hg hfac',
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card _ (finite_contEigenPreimage pt μ)]

/-- The generalized eigenspace of `U = canonicalU pt` for any eigenvalue `μ` is
finite-dimensional. -/
theorem finite_genEigenspaceU (pt : WCoordM0) (μ : ℂ) :
    Module.Finite ℂ (genEigenspaceU pt μ) := by
  obtain ⟨e⟩ := genEigenspaceU_decomp_equiv pt μ
  have h1 := (finite_and_finrank_contAnnihilator_continuousU pt μ).1
  have : Finite (lambdaCritSet pt) := (finite_lambdaCritSet pt).to_subtype
  have : Finite (barLambdaCritSet pt) := (finite_barLambdaCritSet pt).to_subtype
  exact Module.Finite.equiv e.symm

/-- Dimension formula for the generalized eigenspace of `U = canonicalU pt`:
`dim E_μ(U) = #{p ∈ S¹ | u_p = μ} + #{z_i | u_i = μ} + #{z̄_j | ū_j = μ}`. -/
theorem finrank_genEigenspaceU (pt : WCoordM0) (μ : ℂ) :
    Module.finrank ℂ (genEigenspaceU pt μ) =
      (contEigenPreimage pt μ).ncard +
        {z : lambdaCritSet pt | critValU pt z.1 = μ}.ncard +
        {z : barLambdaCritSet pt | critValBarU pt z.1 = μ}.ncard := by
  classical
  obtain ⟨e⟩ := genEigenspaceU_decomp_equiv pt μ
  obtain ⟨h1, hdim1⟩ := finite_and_finrank_contAnnihilator_continuousU pt μ
  let fL0 : Fintype (lambdaCritSet pt) := (finite_lambdaCritSet pt).fintype
  let fB0 : Fintype (barLambdaCritSet pt) := (finite_barLambdaCritSet pt).fintype
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod, hdim1,
    Module.finrank_pi, Module.finrank_pi,
    Set.ncard_eq_toFinset_card' {z : lambdaCritSet pt | critValU pt z.1 = μ},
    Set.ncard_eq_toFinset_card' {z : barLambdaCritSet pt | critValBarU pt z.1 = μ},
    Set.toFinset_card, Set.toFinset_card, ← Nat.add_assoc]

private def genEigenspaceEquiv (pt : WCoordM0) (hsim : SimpleCritPts pt) (μ : ℂ) :
    genEigenspaceU pt μ ≃ₗ[ℂ] genEigenspaceOpU pt μ where
  toFun ξ := ⟨ξ.1.comp (canonicalPsi pt), fun X ↦ by
    rw [LinearMap.comp_apply, canonicalPsi_opU, ξ.2 (canonicalPsi pt X), LinearMap.comp_apply]⟩
  invFun η := ⟨η.1.comp (canonicalPsiInv pt hsim), fun Y ↦ by
    rw [LinearMap.comp_apply, ← opU_canonicalPsiInv pt hsim Y, η.2 (canonicalPsiInv pt hsim Y),
      LinearMap.comp_apply]⟩
  left_inv ξ := Subtype.ext (LinearMap.ext fun Y ↦ by simp)
  right_inv η := Subtype.ext (LinearMap.ext fun X ↦ by simp)
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

/-- The generalized eigenspace of `𝒰 = opU pt` at a simple critical point is finite-dimensional. -/
theorem finite_genEigenspaceOpU (pt : WCoordM0) (hsim : SimpleCritPts pt) (μ : ℂ) :
    Module.Finite ℂ (genEigenspaceOpU pt μ) :=
  have := finite_genEigenspaceU pt μ
  Module.Finite.equiv (genEigenspaceEquiv pt hsim μ)

/-- Dimension formula for the generalized eigenspace of `𝒰 = opU pt` at a simple critical
point. -/
theorem finrank_genEigenspaceOpU (pt : WCoordM0) (hsim : SimpleCritPts pt) (μ : ℂ) :
    Module.finrank ℂ (genEigenspaceOpU pt μ) =
      (contEigenPreimage pt μ).ncard +
        {z : lambdaCritSet pt | critValU pt z.1 = μ}.ncard +
        {z : barLambdaCritSet pt | critValBarU pt z.1 = μ}.ncard := by
  rw [← (genEigenspaceEquiv pt hsim μ).finrank_eq, finrank_genEigenspaceU]

/-! ### §3.5 Relaxed `(T3)` / `(T4)` example with a double zero of `u_z` at `z = 1` -/

/-- Continuous canonical-coordinate germ `u_z = σ(z) w(z) - λ(z)` defined on any `WCoordPoint`. -/
def wCoordContinuousU (pt : WCoordPoint) : HolomorphicCircle :=
  todaSigma (wCoordToManifold pt) * pt.w - wCoordLambda pt

theorem wCoordContinuousU_def (pt : WCoordPoint) :
    wCoordContinuousU pt = todaSigma (wCoordToManifold pt) * pt.w - wCoordLambda pt := (rfl)

theorem wCoordContinuousU_eq_continuousUCircle (pt : WCoordM0) :
    wCoordContinuousU pt.toWCoordPoint = continuousUCircle pt := by
  rw [wCoordContinuousU_def, continuousUCircle_def, wCoordSigma_def]

/-- Explicit point `(z - 1, -e, 1)` satisfying `(T1)`, `(T2)`, `(T4)`, `(T5)` while relaxing `(T3)`
(`w(1) = 0`), whose continuous coordinate `u_z` has a double zero at `1 ∈ unitCircle`. -/
def relaxedT3T5Point : WCoordPoint := ⟨coordZ - 1, -Complex.exp 1, 1⟩

private lemma projLe_coordZ_sub_one : projLe 0 (coordZ - 1) = -1 := laurentCoeff_ext fun k ↦ by
  simp only [laurentCoeff_projLe, map_sub, laurentCoeff_coordZ, laurentCoeff_one, map_neg]
  split_ifs <;> first | omega | norm_num

private lemma wCoordContinuousU_relaxedT3T5Point :
    wCoordContinuousU relaxedT3T5Point =
      (coordZ - algebraMap ℂ HolomorphicCircle 1) ^ 2 *
        ((-Complex.exp 1) • coordZInv ^ 2) := by
  have hlam : wCoordLambda relaxedT3T5Point =
      coordZ + algebraMap ℂ HolomorphicCircle (Complex.exp 1 - 1) -
        Complex.exp 1 • coordZInv := evalCircle_ext fun z hz ↦ by
    rw [wCoordLambda_def, relaxedT3T5Point, projLe_coordZ_sub_one]
    simp [hz]; ring
  have hdlam : derivCircle (wCoordLambda relaxedT3T5Point) =
      1 + Complex.exp 1 • coordZInv ^ 2 := by
    rw [hlam, map_sub, map_add, derivCircle_coordZ, derivCircle_algebraMap, add_zero,
      derivCircle.map_smul, derivCircle_coordZInv, smul_neg, sub_neg_eq_add]
  have hdw : derivCircle (todaW (wCoordToManifold relaxedT3T5Point)) = 1 := by
    rw [todaW_wCoordToManifold, relaxedT3T5Point, map_sub, derivCircle_coordZ,
      derivCircle.map_one_eq_zero, sub_zero]
  have hsig : todaSigma (wCoordToManifold relaxedT3T5Point) =
      1 + Complex.exp 1 • coordZInv ^ 2 := by
    rw [todaSigma_def, todaLambda_wCoordToManifold, hdw, divCircle_one, hdlam]
  rw [wCoordContinuousU_def, hsig, hlam]
  refine evalCircle_ext fun z hz ↦ ?_
  have hz0 := ne_zero_of_mem_unitCircle hz
  simp only [relaxedT3T5Point, evalCircle_sub, evalCircle_mul, evalCircle_add, evalCircle_one hz,
    evalCircle_smul, evalCircle_pow _ _ hz, evalCircle_coordZ hz, evalCircle_coordZInv hz,
    evalCircle_algebraMap _ hz]
  field_simp [hz0]; ring

/-- `relaxedT3T5Point` satisfies `(T1)` and `(T2)` (while failing `(T3)` at `z = 1`), and its
continuous coordinate `u_z` has a double zero at `1 ∈ unitCircle` with 2-dimensional annihilator. -/
theorem relaxedT3T5Point_spec :
    CondT1 (wCoordToManifold relaxedT3T5Point) ∧
      CondT2 (wCoordToManifold relaxedT3T5Point) ∧
      ¬ CondT3 (wCoordToManifold relaxedT3T5Point) ∧
      evalCircle (wCoordContinuousU relaxedT3T5Point) 1 = 0 ∧
      evalCircle (derivCircle (wCoordContinuousU relaxedT3T5Point)) 1 = 0 ∧
      Module.finrank ℂ (contAnnihilator (wCoordContinuousU relaxedT3T5Point)) = 2 := by
  have h1S : (1 : ℂ) ∈ unitCircle := mem_unitCircle_iff.mpr norm_one
  have hT1 : CondT1 (wCoordToManifold relaxedT3T5Point) := by
    rw [condT1_iff, todaBarLambda_wCoordToManifold, laurentCoeff_neg_one_wCoordBarLambda]
    exact Complex.exp_ne_zero _
  have hT2 : CondT2 (wCoordToManifold relaxedT3T5Point) := condT2_iff.mpr fun z hz ↦ by
    rw [todaW_wCoordToManifold, relaxedT3T5Point, map_sub, derivCircle_coordZ,
      derivCircle.map_one_eq_zero, sub_zero, evalCircle_one hz]
    exact one_ne_zero
  have hnT3 : ¬ CondT3 (wCoordToManifold relaxedT3T5Point) := fun h3 ↦
    (condT3_iff.mp h3).2.1 1 h1S (by
      rw [todaW_wCoordToManifold, relaxedT3T5Point, evalCircle_sub, evalCircle_coordZ h1S,
        evalCircle_one h1S, sub_self])
  have hu1 : evalCircle (wCoordContinuousU relaxedT3T5Point) 1 = 0 := by
    rw [wCoordContinuousU_relaxedT3T5Point, evalCircle_mul, evalCircle_pow _ _ h1S,
      evalCircle_sub, evalCircle_coordZ h1S, evalCircle_algebraMap _ h1S, sub_self,
      zero_pow two_ne_zero, zero_mul]
  have hdu1 : evalCircle (derivCircle (wCoordContinuousU relaxedT3T5Point)) 1 = 0 := by
    rw [wCoordContinuousU_relaxedT3T5Point, derivCircle_mul, derivCircle_pow_linear]
    simp [h1S]
  have hg : IsNonvanishingOnCircle ((-Complex.exp 1) • coordZInv ^ 2) :=
    isNonvanishingOnCircle_iff.mpr fun z hz ↦ by
      rw [evalCircle_smul, evalCircle_pow _ _ hz, evalCircle_coordZInv hz]
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
        (pow_ne_zero 2 (inv_ne_zero (ne_zero_of_mem_unitCircle hz)))
  have hfac : wCoordContinuousU relaxedT3T5Point - algebraMap ℂ HolomorphicCircle 0 =
      (∏ i : Fin 1,
        (coordZ - algebraMap ℂ HolomorphicCircle ((fun _ : Fin 1 ↦ (1 : ℂ)) i)) ^
          (fun _ : Fin 1 ↦ (2 : ℕ)) i) * ((-Complex.exp 1) • coordZInv ^ 2) := by
    rw [map_zero, sub_zero, Fin.prod_univ_one, wCoordContinuousU_relaxedT3T5Point]
  have hdim := finrank_contAnnihilator_of_prod_pow
    (p := fun _ : Fin 1 ↦ (1 : ℂ)) (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ h1S)
    (fun _ ↦ 2) hg hfac
  rw [map_zero, sub_zero, Fin.sum_univ_one] at hdim
  exact ⟨hT1, hT2, hnT3, hu1, hdu1, hdim⟩

end Papers.arxiv_2203_13142
