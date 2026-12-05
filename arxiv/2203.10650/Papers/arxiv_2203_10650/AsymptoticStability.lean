module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehui Liang, Sergei Treil, "A Dynamical
   System Approach to the Inverse Spectral Problem for Hankel Operators: A Model Case",
   arXiv:2203.10650 (v1), https://arxiv.org/abs/2203.10650. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Papers.arxiv_2203_10650.ContractionStability
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal

/-!
# Structure of the Intertwining Contractions and Asymptotic Stability of $\Sigma^*$

Polar factorization of the modulus square-root intertwining contraction $A$, block structure of
the modulus square-root Douglas factor $Q$, cyclicity of $p$ for $R^2$, and strong asymptotic
stability of $\Sigma^*$, following Section 3 of Zhehui Liang and Sergei Treil, *A dynamical system
approach to the inverse spectral problem for Hankel operators: a model case* (`arXiv:2203.10650v1`),
proved under standard Lean axioms.

## Main declarations

* `selfAdjointPolarSign`, `modulusSqrtFactor`, `existsUnique_contraction_modulusSqrtFactor`:
  unitary polar sign $J$ and modulus square-root Douglas contraction $Q$.
* `modulusSqrtContraction_eq`, `modulusCyclicSubspace`, `structure_of_modulusSqrtFactor`,
  `isCyclicVector_sq_and_isAsymptoticallyStable_douglasSigmaAdj`: polar factorization, block
  decomposition of $Q$, cyclicity of $p$ for $R^2$, and strong asymptotic stability of $\Sigma^*$.

## Source correspondence

* Section 3.3 (, , ,
  –): `selfAdjointPolarSign`, `modulusSqrtFactor`,
  `existsUnique_contraction_modulusSqrtFactor`, `modulusSqrtContraction_eq`,
  `modulusCyclicSubspace`, `structure_of_modulusSqrtFactor`.
* Section 3, Proposition :
  `isCyclicVector_sq_and_isAsymptoticallyStable_douglasSigmaAdj`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_10650

open ContinuousLinearMap Filter
open scoped ComplexOrder InnerProduct InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Self-adjoint unitary polar sign `J` and modulus square-root factor `Q` -/

/-- The unitary polar sign operator `J = polarFactor T + P_{ker T}` extending `T.polarFactor` by
the identity on `ker T`. -/
def selfAdjointPolarSign (T : H →L[ℂ] H) : H →L[ℂ] H :=
  T.polarFactor + (LinearMap.ker (T : H →ₗ[ℂ] H)).starProjection

theorem selfAdjointPolarSign_def (T : H →L[ℂ] H) :
    selfAdjointPolarSign T =
      T.polarFactor + (LinearMap.ker (T : H →ₗ[ℂ] H)).starProjection := by rfl

@[simp, grind =]
theorem selfAdjointPolarSign_apply (T : H →L[ℂ] H) (x : H) :
    selfAdjointPolarSign T x =
      T.polarFactor x + (LinearMap.ker (T : H →ₗ[ℂ] H)).starProjection x := by rfl

private lemma isSelfAdjoint_starProjection (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    IsSelfAdjoint M.starProjection := by
  rw [isSelfAdjoint_iff']; ext x; refine ext_inner_left ℂ fun y ↦ ?_
  rw [adjoint_inner_right]; exact M.inner_starProjection_left_eq_right y x

/-- For a self-adjoint bounded operator `T`, `selfAdjointPolarSign T` is self-adjoint. -/
theorem isSelfAdjoint_selfAdjointPolarSign {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (selfAdjointPolarSign T) := by
  rw [selfAdjointPolarSign_def]; refine IsSelfAdjoint.add ?_ (isSelfAdjoint_starProjection _)
  rw [isSelfAdjoint_iff', ← polarFactor_adjoint, hT.adjoint_eq]

/-- For a self-adjoint bounded operator `T`, `selfAdjointPolarSign T` is an involution. -/
theorem selfAdjointPolarSign_comp_self {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    selfAdjointPolarSign T ∘L selfAdjointPolarSign T = 1 := by
  have hVad : T.polarFactor† = T.polarFactor := by rw [← polarFactor_adjoint, hT.adjoint_eq]
  have hVV : T.polarFactor ∘L T.polarFactor = 1 - T.ker.starProjection := by
    nth_rw 1 [← hVad]; rw [adjoint_polarFactor_comp_polarFactor, T.ker.starProjection_orthogonal']
  have hVP : T.polarFactor ∘L T.ker.starProjection = 0 := by
    ext x; exact polarFactor_apply_of_mem_ker (T := T) (T.ker.starProjection_apply_mem x)
  have hPV : T.ker.starProjection ∘L T.polarFactor = 0 := by
    simpa only [adjoint_comp, hVad, (isSelfAdjoint_starProjection T.ker).adjoint_eq, map_zero]
      using congrArg ContinuousLinearMap.adjoint hVP
  have hPP : T.ker.starProjection ∘L T.ker.starProjection = T.ker.starProjection :=
    T.ker.isIdempotentElem_starProjection.eq
  rw [selfAdjointPolarSign_def, comp_add, add_comp, add_comp, hVV, hPV, hVP, hPP]; abel

/-- For a self-adjoint bounded operator `T`, `selfAdjointPolarSign T` is isometric. -/
theorem norm_selfAdjointPolarSign_apply {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x : H) :
    ‖selfAdjointPolarSign T x‖ = ‖x‖ := by
  have hinner : ⟪selfAdjointPolarSign T x, selfAdjointPolarSign T x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← adjoint_inner_left (selfAdjointPolarSign T),
      (isSelfAdjoint_selfAdjointPolarSign hT).adjoint_eq, ← comp_apply,
      selfAdjointPolarSign_comp_self hT, one_apply_eq_self]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re hinner)

/-- Polar decomposition `selfAdjointPolarSign T ∘L T.modulus = T`. -/
theorem selfAdjointPolarSign_comp_modulus (T : H →L[ℂ] H) :
    selfAdjointPolarSign T ∘L T.modulus = T := by
  rw [selfAdjointPolarSign_def, add_comp, polarFactor_comp_modulus]
  have hzero : T.ker.starProjection ∘L T.modulus = 0 := by
    ext x; rw [comp_apply, zero_apply, Submodule.starProjection_apply, Submodule.coe_eq_zero]
    have hmem := Submodule.le_topologicalClosure T.modulus.range ⟨x, rfl⟩
    rw [topologicalClosure_range_modulus] at hmem
    exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hmem
  rw [hzero, add_zero]

/-- For a self-adjoint bounded operator `T`, `selfAdjointPolarSign T` commutes with `T.modulus`. -/
theorem commute_selfAdjointPolarSign_modulus {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    Commute (selfAdjointPolarSign T) T.modulus := by
  change selfAdjointPolarSign T ∘L T.modulus = T.modulus ∘L selfAdjointPolarSign T
  have hlhs := selfAdjointPolarSign_comp_modulus T
  have hrhs : T.modulus ∘L selfAdjointPolarSign T = T := by
    simpa only [adjoint_comp, adjoint_modulus, (isSelfAdjoint_selfAdjointPolarSign hT).adjoint_eq,
      hT.adjoint_eq] using congrArg ContinuousLinearMap.adjoint hlhs
  exact hlhs.trans hrhs.symm

private lemma commute_posSqrt_of_isSelfAdjoint_involution {U S : H →L[ℂ] H}
    (hU_sa : IsSelfAdjoint U) (hU_inv : U ∘L U = 1) (hS : 0 ≤ S) (hcomm : U ∘L S = S ∘L U) :
    U ∘L S.posSqrt = S.posSqrt ∘L U := by
  let W := U ∘L S.posSqrt ∘L U
  have hW_pos : 0 ≤ W := by
    have hstar : W = star U * S.posSqrt * U := by
      change U ∘L S.posSqrt ∘L U = (U† ∘L S.posSqrt) ∘L U; rw [hU_sa.adjoint_eq, comp_assoc]
    rw [hstar]; exact star_left_conjugate_nonneg (posSqrt_nonneg S) U
  have hW_sq : W ∘L W = S := by
    calc W ∘L W = U ∘L S.posSqrt ∘L (U ∘L U) ∘L S.posSqrt ∘L U := by simp only [W, comp_assoc]
      _ = U ∘L ((S.posSqrt ∘L S.posSqrt) ∘L U) := by rw [hU_inv, one_def, id_comp, comp_assoc]
      _ = S := by
          rw [posSqrt_comp_posSqrt hS, ← comp_assoc, hcomm, comp_assoc, hU_inv, one_def, comp_id]
  have hW_eq : W = S.posSqrt := (eq_posSqrt_iff hS).mpr ⟨hW_pos, hW_sq⟩
  calc U ∘L S.posSqrt = U ∘L S.posSqrt ∘L (U ∘L U) := by rw [hU_inv, one_def, comp_id]
    _ = W ∘L U := by simp only [W, comp_assoc]
    _ = S.posSqrt ∘L U := by rw [hW_eq]

/-- For a self-adjoint bounded operator `T`, `selfAdjointPolarSign T` commutes with
`T.modulus.posSqrt`. -/
theorem commute_selfAdjointPolarSign_posSqrt_modulus {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    Commute (selfAdjointPolarSign T) T.modulus.posSqrt :=
  commute_posSqrt_of_isSelfAdjoint_involution (isSelfAdjoint_selfAdjointPolarSign hT)
    (selfAdjointPolarSign_comp_self hT) T.modulus_nonneg (commute_selfAdjointPolarSign_modulus hT)

private lemma sq_eq_modulus_comp_modulus {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) :
    S ^ 2 = S.modulus ∘L S.modulus := by rw [S.modulus_comp_modulus, hS.adjoint_eq, sq, mul_def]
private lemma sq_nonneg_of_isSelfAdjoint {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) : 0 ≤ S ^ 2 := by
  rw [sq_eq_modulus_comp_modulus hS]; nth_rw 1 [← adjoint_modulus S]
  exact star_mul_self_nonneg S.modulus
private lemma modulus_eq_posSqrt_sq {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) :
    S.modulus = (S ^ 2).posSqrt :=
  (eq_posSqrt_iff (sq_nonneg_of_isSelfAdjoint hS)).mpr
    ⟨S.modulus_nonneg, (sq_eq_modulus_comp_modulus hS).symm⟩

/-- The canonical Douglas contraction `Q = |R₁|^{1/2}.factorThru |R|^{1/2}` satisfying
`Q ∘L |R|^{1/2} = |R₁|^{1/2}` when `|R₁| ≤ |R|`. -/
def modulusSqrtFactor (R R₁ : H →L[ℂ] H) : H →L[ℂ] H :=
  R₁.modulus.posSqrt.factorThru R.modulus.posSqrt

theorem modulusSqrtFactor_def (R R₁ : H →L[ℂ] H) :
    modulusSqrtFactor R R₁ = R₁.modulus.posSqrt.factorThru R.modulus.posSqrt := by rfl

/-- Löwner–Heinz modulus inequality `|R₁| ≤ |R|` under `R ^ 2 - R₁ ^ 2 = p p†`. -/
theorem modulus_le_modulus_of_sq_sub_sq_eq_rankOne {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) : R₁.modulus ≤ R.modulus := by
  have hsqrt_sq (S : H →L[ℂ] H) (hS : 0 ≤ S) : CFC.sqrt (S ^ 2) = S := by
    have hS2 : 0 ≤ S ^ 2 := by
      rw [sq]; nth_rw 1 [← (IsSelfAdjoint.of_nonneg hS).star_eq]; exact star_mul_self_nonneg S
    exact (CFC.sqrt_eq_iff (S ^ 2) S hS2 hS).mpr (sq S).symm
  have hle_sq : R₁.modulus ^ 2 ≤ R.modulus ^ 2 := by
    have hle := (forall_norm_le_iff_adjoint_comp_self_le_one R R₁).mp
      (norm_le_of_sq_sub_sq_eq_rankOne hR hR₁ hdiff)
    rwa [← R₁.modulus_comp_modulus, ← R.modulus_comp_modulus, ← mul_def, ← mul_def, ← sq, ← sq]
      at hle
  rw [← hsqrt_sq R₁.modulus R₁.modulus_nonneg, ← hsqrt_sq R.modulus R.modulus_nonneg]
  exact CFC.sqrt_le_sqrt (R₁.modulus ^ 2) (R.modulus ^ 2) hle_sq

/-- Pointwise norm majorization `‖|R₁|^{1/2} x‖ ≤ ‖|R|^{1/2} x‖` under `R ^ 2 - R₁ ^ 2 = p p†`. -/
theorem norm_posSqrt_modulus_le {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (x : H) :
    ‖R₁.modulus.posSqrt x‖ ≤ ‖R.modulus.posSqrt x‖ := by
  refine (forall_norm_le_iff_adjoint_comp_self_le_one R.modulus.posSqrt R₁.modulus.posSqrt).mpr
    ?_ x
  rw [adjoint_posSqrt, adjoint_posSqrt, posSqrt_comp_posSqrt R₁.modulus_nonneg,
    posSqrt_comp_posSqrt R.modulus_nonneg]
  exact modulus_le_modulus_of_sq_sub_sq_eq_rankOne hR hR₁ hdiff

/-- Under `R ^ 2 - R₁ ^ 2 = p p†` with self-adjoint `R, R₁`, `‖modulusSqrtFactor R R₁‖ ≤ 1`. -/
theorem opNorm_modulusSqrtFactor_le_one {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) :
    ‖modulusSqrtFactor R R₁‖ ≤ 1 :=
  R₁.modulus.posSqrt.norm_factorThru_le zero_le_one fun x ↦ by
    rw [one_mul]; exact norm_posSqrt_modulus_le hR hR₁ hdiff x

/-- Factorization identity `Q ∘L |R|^{1/2} = |R₁|^{1/2}` for `Q = modulusSqrtFactor R R₁`. -/
theorem modulusSqrtFactor_comp_posSqrt_modulus {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) :
    modulusSqrtFactor R R₁ ∘L R.modulus.posSqrt = R₁.modulus.posSqrt :=
  R₁.modulus.posSqrt.factorThru_comp ⟨1, fun x ↦ by
    rw [one_mul]; exact norm_posSqrt_modulus_le hR hR₁ hdiff x⟩

/-- Adjoint factorization identity `|R|^{1/2} ∘L Q† = |R₁|^{1/2}`. -/
theorem posSqrt_modulus_comp_adjoint_modulusSqrtFactor {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) :
    R.modulus.posSqrt ∘L (modulusSqrtFactor R R₁)† = R₁.modulus.posSqrt := by
  simpa only [adjoint_comp, adjoint_posSqrt] using
    congrArg ContinuousLinearMap.adjoint (modulusSqrtFactor_comp_posSqrt_modulus hR hR₁ hdiff)

/-- Existence and uniqueness of the contraction `Q` satisfying `Q ∘L |R|^{1/2} = |R₁|^{1/2}`. -/
theorem existsUnique_contraction_modulusSqrtFactor {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) :
    ∃! Q : H →L[ℂ] H, ‖Q‖ ≤ 1 ∧ Q ∘L R.modulus.posSqrt = R₁.modulus.posSqrt :=
  ⟨modulusSqrtFactor R R₁, ⟨opNorm_modulusSqrtFactor_le_one hR hR₁ hdiff,
    modulusSqrtFactor_comp_posSqrt_modulus hR hR₁ hdiff⟩,
    fun _ ⟨_, hQ⟩ ↦ eq_of_comp_eq_of_denseRange (denseRange_posSqrt_modulus hker)
      (hQ.trans (modulusSqrtFactor_comp_posSqrt_modulus hR hR₁ hdiff).symm)⟩

/-! ### Polar factorization `A = Q† ∘L J₁ ∘L Q ∘L J` -/

/-- **Polar factorization of `modulusSqrtContraction`.** For self-adjoint `R, R₁` with `ker R = ⊥`
and `R ^ 2 - R₁ ^ 2 = p p†`, `A = Q† ∘L J₁ ∘L Q ∘L J`. -/
theorem modulusSqrtContraction_eq {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) :
    modulusSqrtContraction R R₁ =
      (modulusSqrtFactor R R₁)† ∘L selfAdjointPolarSign R₁ ∘L
        modulusSqrtFactor R R₁ ∘L selfAdjointPolarSign R := by
  let J := selfAdjointPolarSign R; let J₁ := selfAdjointPolarSign R₁
  let Q := modulusSqrtFactor R R₁
  refine (eq_modulusSqrtContraction_of_intertwining hR hR₁ hker hdiff ?_).symm
  have hJR_sa : IsSelfAdjoint (J ∘L R.modulus.posSqrt) := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_posSqrt,
      (isSelfAdjoint_selfAdjointPolarSign hR).adjoint_eq]
    exact (commute_selfAdjointPolarSign_posSqrt_modulus hR).symm
  have hJR_ker : LinearMap.ker ((J ∘L R.modulus.posSqrt) : H →ₗ[ℂ] H) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker, coe_coe, comp_apply] at hx
    have hnorm : ‖R.modulus.posSqrt x‖ = 0 := by
      rw [← norm_selfAdjointPolarSign_apply hR (R.modulus.posSqrt x), hx, norm_zero]
    have hx' : x ∈ LinearMap.ker (R.modulus.posSqrt : H →ₗ[ℂ] H) := norm_eq_zero.mp hnorm
    rwa [ker_posSqrt_modulus_eq_bot hker, Submodule.mem_bot] at hx'
  refine eq_of_comp_eq_of_denseRange (denseRange_of_isSelfAdjoint_ker_eq_bot hJR_sa hJR_ker) ?_
  have hS_R (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) :
      S.modulus.posSqrt ∘L selfAdjointPolarSign S ∘L S.modulus.posSqrt = S := by
    have hc : S.modulus.posSqrt ∘L selfAdjointPolarSign S =
        selfAdjointPolarSign S ∘L S.modulus.posSqrt :=
      (commute_selfAdjointPolarSign_posSqrt_modulus hS).symm
    rw [← comp_assoc, hc, comp_assoc, posSqrt_comp_posSqrt S.modulus_nonneg,
      selfAdjointPolarSign_comp_modulus]
  have hlhs : (douglasSigmaAdj R R₁ ∘L R.modulus.posSqrt) ∘L (J ∘L R.modulus.posSqrt) = R₁ := by
    rw [comp_assoc, hS_R R hR, douglasSigmaAdj_comp_self hR hR₁ hdiff]
  have hrhs : (R.modulus.posSqrt ∘L (Q† ∘L J₁ ∘L Q ∘L J)) ∘L (J ∘L R.modulus.posSqrt) = R₁ := by
    calc (R.modulus.posSqrt ∘L (Q† ∘L J₁ ∘L Q ∘L J)) ∘L (J ∘L R.modulus.posSqrt)
        = (R.modulus.posSqrt ∘L Q†) ∘L J₁ ∘L Q ∘L (J ∘L J) ∘L R.modulus.posSqrt := by
          simp only [comp_assoc]
      _ = R₁ := by rw [posSqrt_modulus_comp_adjoint_modulusSqrtFactor hR hR₁ hdiff,
          selfAdjointPolarSign_comp_self hR, one_def, id_comp,
          modulusSqrtFactor_comp_posSqrt_modulus hR hR₁ hdiff, hS_R R₁ hR₁]
  exact hlhs.trans hrhs.symm

/-! ### Block decomposition and strict contractivity of `Q` on `ℋ₀` -/

/-- The smallest closed `|R|`-invariant subspace `ℋ₀` containing `J q = selfAdjointPolarSign R q`,
equal to the closure of `span {(|R| ^ n) (J q) | n : ℕ}`. -/
def modulusCyclicSubspace (R : H →L[ℂ] H) (q : H) : Submodule ℂ H :=
  (Submodule.span ℂ
    (Set.range fun n : ℕ ↦ (R.modulus ^ n) (selfAdjointPolarSign R q))).topologicalClosure

theorem modulusCyclicSubspace_def (R : H →L[ℂ] H) (q : H) :
    modulusCyclicSubspace R q = (Submodule.span ℂ
      (Set.range fun n : ℕ ↦ (R.modulus ^ n) (selfAdjointPolarSign R q))).topologicalClosure :=
  by rfl

private lemma commute_starProjection_of_isSelfAdjoint_invariant
    {M : Submodule ℂ H} [M.HasOrthogonalProjection] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hinv : ∀ x ∈ M, T x ∈ M) :
    M.starProjection ∘L T = T ∘L M.starProjection := by
  have hinv_orth : ∀ x ∈ Mᗮ, T x ∈ Mᗮ := fun x hx ↦ by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy; rw [← hT.adjoint_eq, adjoint_inner_right]; exact hx (T y) (hinv y hy)
  ext z; rw [comp_apply, comp_apply]
  have h1 : M.starProjection (T (M.starProjection z)) = T (M.starProjection z) :=
    M.starProjection_eq_self_iff.mpr (hinv _ (M.starProjection_apply_mem z))
  have h2 : M.starProjection (T (Mᗮ.starProjection z)) = 0 := by
    rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
    exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (hinv_orth _ (Mᗮ.starProjection_apply_mem z))
  conv_lhs => rw [← M.starProjection_add_starProjection_orthogonal z, map_add, map_add]
  rw [h1, h2, add_zero]

private lemma posSqrt_mem_of_nonneg_invariant
    {M : Submodule ℂ H} [M.HasOrthogonalProjection] {T : H →L[ℂ] H}
    (hT : 0 ≤ T) (hinv : ∀ x ∈ M, T x ∈ M) : ∀ x ∈ M, T.posSqrt x ∈ M := by
  let P := M.starProjection; let U : H →L[ℂ] H := (2 : ℂ) • P - 1
  have hU_sa : IsSelfAdjoint U := (IsSelfAdjoint.smul (by simp : IsSelfAdjoint (2 : ℂ))
    (isSelfAdjoint_starProjection M)).sub (IsSelfAdjoint.one (H →L[ℂ] H))
  have hU_inv : U ∘L U = 1 := by
    ext x; have hPx : P (P x) = P x := DFunLike.congr_fun M.isIdempotentElem_starProjection.eq x
    simp only [U, comp_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, hPx]
    module
  have hPT : P ∘L T = T ∘L P :=
    commute_starProjection_of_isSelfAdjoint_invariant (IsSelfAdjoint.of_nonneg hT) hinv
  have hUS : U ∘L T.posSqrt = T.posSqrt ∘L U :=
    commute_posSqrt_of_isSelfAdjoint_involution hU_sa hU_inv hT <| by
      simp only [U, sub_comp, comp_sub, smul_comp, comp_smul, one_def, id_comp, comp_id, hPT]
  have hPS : P ∘L T.posSqrt = T.posSqrt ∘L P := smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0) |>.mp
    (by simpa only [U, sub_comp, comp_sub, smul_comp, comp_smul, one_def, id_comp, comp_id,
      sub_left_inj] using hUS)
  intro x hx; rw [← M.starProjection_eq_self_iff, ← comp_apply, hPS, comp_apply,
    M.starProjection_eq_self_iff.mpr hx]

private lemma comp_posSqrt_eq_of_comp_eq {A B P : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP_sa : P† = P) (hP_idem : P ∘L P = P)
    (hPA : P ∘L A.posSqrt = A.posSqrt ∘L P) (hPB : P ∘L B.posSqrt = B.posSqrt ∘L P)
    (heq : A ∘L P = B ∘L P) : A.posSqrt ∘L P = B.posSqrt ∘L P := by
  have hpos (S : H →L[ℂ] H) (hPS : P ∘L S.posSqrt = S.posSqrt ∘L P) : 0 ≤ S.posSqrt ∘L P := by
    have hst : S.posSqrt ∘L P = star P * S.posSqrt * P := by
      change S.posSqrt ∘L P = (P† ∘L S.posSqrt) ∘L P; rw [hP_sa, hPS, comp_assoc, hP_idem]
    rw [hst]; exact star_left_conjugate_nonneg (posSqrt_nonneg S) P
  have hsq (S : H →L[ℂ] H) (hS : 0 ≤ S) (hPS : P ∘L S.posSqrt = S.posSqrt ∘L P) :
      (S.posSqrt ∘L P) ∘L (S.posSqrt ∘L P) = S ∘L P := by
    calc (S.posSqrt ∘L P) ∘L (S.posSqrt ∘L P)
        = (S.posSqrt ∘L S.posSqrt) ∘L (P ∘L P) := by
          simp only [comp_assoc]; rw [← comp_assoc P, hPS, comp_assoc]
      _ = S ∘L P := by rw [posSqrt_comp_posSqrt hS, hP_idem]
  have hBP_pos : 0 ≤ B ∘L P := by
    rw [← hsq B hB hPB]; nth_rw 1 [← (IsSelfAdjoint.of_nonneg (hpos B hPB)).star_eq]
    exact star_mul_self_nonneg (B.posSqrt ∘L P)
  exact ((eq_posSqrt_iff hBP_pos).mpr ⟨hpos A hPA, (hsq A hA hPA).trans heq⟩).trans
    ((eq_posSqrt_iff hBP_pos).mpr ⟨hpos B hPB, hsq B hB hPB⟩).symm

private lemma modulus_mem_modulusCyclicSubspace (R : H →L[ℂ] H) (q : H)
    {x : H} (hx : x ∈ modulusCyclicSubspace R q) : R.modulus x ∈ modulusCyclicSubspace R q := by
  have hsub : Submodule.span ℂ
      (Set.range fun n : ℕ ↦ (R.modulus ^ n) (selfAdjointPolarSign R q)) ≤
      (modulusCyclicSubspace R q).comap (R.modulus : H →ₗ[ℂ] H) := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
    change R.modulus ((R.modulus ^ n) (selfAdjointPolarSign R q)) ∈ modulusCyclicSubspace R q
    rw [← mul_apply_eq_comp, ← pow_succ', modulusCyclicSubspace_def]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n + 1, rfl⟩)
  exact Submodule.topologicalClosure_minimal _ hsub
    ((Submodule.isClosed_topologicalClosure _).preimage R.modulus.continuous) hx

private lemma modulus_defect_equation {R R₁ : H →L[ℂ] H} {p q : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q) :
    ((modulusSqrtFactor R R₁)† ∘L modulusSqrtFactor R R₁) ∘L R.modulus ∘L
      ((modulusSqrtFactor R R₁)† ∘L modulusSqrtFactor R R₁) =
      R.modulus - InnerProductSpace.rankOne ℂ (R.modulus.posSqrt (selfAdjointPolarSign R q))
        (R.modulus.posSqrt (selfAdjointPolarSign R q)) := by
  let Q := modulusSqrtFactor R R₁; let u := R.modulus.posSqrt (selfAdjointPolarSign R q)
  have hSu : R.modulus.posSqrt u = p := by
    have hc : R.modulus ∘L selfAdjointPolarSign R = selfAdjointPolarSign R ∘L R.modulus :=
      (commute_selfAdjointPolarSign_modulus hR).symm
    rw [posSqrt_posSqrt_apply R.modulus_nonneg, ← comp_apply, hc, comp_apply, ← comp_apply,
      selfAdjointPolarSign_comp_modulus, hp]
  have hSS (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) :
      S.modulus.posSqrt ∘L S.modulus ∘L S.modulus.posSqrt = S ^ 2 := by
    calc S.modulus.posSqrt ∘L S.modulus ∘L S.modulus.posSqrt
        = (S.modulus.posSqrt ∘L S.modulus.posSqrt) ∘L
            (S.modulus.posSqrt ∘L S.modulus.posSqrt) := by
          nth_rw 2 [← posSqrt_comp_posSqrt S.modulus_nonneg]; simp only [comp_assoc]
      _ = S ^ 2 := by rw [posSqrt_comp_posSqrt S.modulus_nonneg, ← sq_eq_modulus_comp_modulus hS]
  have hconj : R.modulus.posSqrt ∘L ((Q† ∘L Q) ∘L R.modulus ∘L (Q† ∘L Q)) ∘L R.modulus.posSqrt =
      R.modulus.posSqrt ∘L (R.modulus - InnerProductSpace.rankOne ℂ u u) ∘L R.modulus.posSqrt := by
    have hlhs : R.modulus.posSqrt ∘L ((Q† ∘L Q) ∘L R.modulus ∘L (Q† ∘L Q)) ∘L
        R.modulus.posSqrt = R₁ ^ 2 := by
      calc R.modulus.posSqrt ∘L ((Q† ∘L Q) ∘L R.modulus ∘L (Q† ∘L Q)) ∘L R.modulus.posSqrt
          = (R.modulus.posSqrt ∘L Q†) ∘L (Q ∘L R.modulus.posSqrt) ∘L
              (R.modulus.posSqrt ∘L Q†) ∘L (Q ∘L R.modulus.posSqrt) := by
            nth_rw 2 [← posSqrt_comp_posSqrt R.modulus_nonneg]; simp only [comp_assoc]
        _ = (R₁.modulus.posSqrt ∘L R₁.modulus.posSqrt) ∘L
              (R₁.modulus.posSqrt ∘L R₁.modulus.posSqrt) := by
            rw [posSqrt_modulus_comp_adjoint_modulusSqrtFactor hR hR₁ hdiff,
              modulusSqrtFactor_comp_posSqrt_modulus hR hR₁ hdiff]; simp only [comp_assoc]
        _ = R₁ ^ 2 := by
            rw [posSqrt_comp_posSqrt R₁.modulus_nonneg, ← sq_eq_modulus_comp_modulus hR₁]
    have hrk : R.modulus.posSqrt ∘L InnerProductSpace.rankOne ℂ u u ∘L R.modulus.posSqrt =
        InnerProductSpace.rankOne ℂ p p := by
      ext x; simp only [comp_apply, InnerProductSpace.rankOne_apply, map_smul]
      rw [← adjoint_inner_left, adjoint_posSqrt, hSu]
    rw [hlhs, sub_comp, comp_sub, hrk, hSS R hR, ← hdiff, sub_sub_cancel]
  have hinj : Function.Injective R.modulus.posSqrt :=
    LinearMap.ker_eq_bot.mp (ker_posSqrt_modulus_eq_bot hker)
  refine eq_of_comp_eq_of_denseRange (denseRange_posSqrt_modulus hker) ?_
  ext x; exact hinj (DFunLike.congr_fun hconj x)

/-- **Block decomposition and strict contractivity of `modulusSqrtFactor`.** Under self-adjoint
`R, R₁` with `ker R = ⊥`, `R ^ 2 - R₁ ^ 2 = p p†`, and `p = R q`, let
`ℋ₀ = modulusCyclicSubspace R q` and `Q = modulusSqrtFactor R R₁`. Then `ℋ₀` and `ℋ₀ᗮ` are
`Q`-invariant, `Q` is the identity on `ℋ₀ᗮ`, and `Q|_{ℋ₀}` is a strict contraction. -/
theorem structure_of_modulusSqrtFactor {R R₁ : H →L[ℂ] H} {p q : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q) :
    ∃ (hQ₀ : ∀ x ∈ modulusCyclicSubspace R q,
        modulusSqrtFactor R R₁ x ∈ modulusCyclicSubspace R q),
      (∀ x ∈ (modulusCyclicSubspace R q)ᗮ,
        modulusSqrtFactor R R₁ x ∈ (modulusCyclicSubspace R q)ᗮ) ∧
      (∀ x ∈ (modulusCyclicSubspace R q)ᗮ, modulusSqrtFactor R R₁ x = x) ∧
      IsStrictContraction ((modulusSqrtFactor R R₁).restrict hQ₀) := by
  let M := modulusCyclicSubspace R q
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Q := modulusSqrtFactor R R₁; let P₁ := Mᗮ.starProjection
  have hp_mem : p ∈ M := by
    have hc : selfAdjointPolarSign R ∘L R.modulus = R.modulus ∘L selfAdjointPolarSign R :=
      commute_selfAdjointPolarSign_modulus hR
    have hp_eq : p = (R.modulus ^ 1) (selfAdjointPolarSign R q) := by
      rw [pow_one, ← comp_apply, ← hc, selfAdjointPolarSign_comp_modulus, hp]
    rw [hp_eq]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, rfl⟩)
  have hmod_inv₀ : ∀ x ∈ M, R.modulus x ∈ M := fun _ hx ↦ modulus_mem_modulusCyclicSubspace R q hx
  have hmod_inv₁ : ∀ x ∈ Mᗮ, R.modulus x ∈ Mᗮ := fun x hx ↦ by
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy; rw [← adjoint_modulus R, adjoint_inner_right]; exact hx _ (hmod_inv₀ y hy)
  have hR1sq_eq_orth : ∀ y ∈ Mᗮ, (R₁ ^ 2) y = (R ^ 2) y := fun y hy ↦ by
    have hpy : ⟪p, y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hy p hp_mem
    have hsub := DFunLike.congr_fun hdiff y
    rw [sub_apply, InnerProductSpace.rankOne_apply, hpy, zero_smul] at hsub
    exact (sub_eq_zero.mp hsub).symm
  have hR₁mod_inv₁ : ∀ y ∈ Mᗮ, R₁.modulus y ∈ Mᗮ := by
    rw [modulus_eq_posSqrt_sq hR₁]
    refine posSqrt_mem_of_nonneg_invariant (sq_nonneg_of_isSelfAdjoint hR₁) fun y hy ↦ ?_
    rw [hR1sq_eq_orth y hy, sq_eq_modulus_comp_modulus hR, comp_apply]
    exact hmod_inv₁ _ (hmod_inv₁ y hy)
  have hP₁_Rsqrt : P₁ ∘L R.modulus.posSqrt = R.modulus.posSqrt ∘L P₁ :=
    commute_starProjection_of_isSelfAdjoint_invariant (isSelfAdjoint_posSqrt R.modulus)
      (posSqrt_mem_of_nonneg_invariant R.modulus_nonneg hmod_inv₁)
  have hP₁_R₁sqrt : P₁ ∘L R₁.modulus.posSqrt = R₁.modulus.posSqrt ∘L P₁ :=
    commute_starProjection_of_isSelfAdjoint_invariant (isSelfAdjoint_posSqrt R₁.modulus)
      (posSqrt_mem_of_nonneg_invariant R₁.modulus_nonneg hR₁mod_inv₁)
  have hP₁_sa : P₁† = P₁ := (isSelfAdjoint_starProjection _).adjoint_eq
  have hP₁_idem : P₁ ∘L P₁ = P₁ := Mᗮ.isIdempotentElem_starProjection.eq
  have hP₁_mod₁ : P₁ ∘L (R₁ ^ 2).posSqrt = (R₁ ^ 2).posSqrt ∘L P₁ := by
    rw [← modulus_eq_posSqrt_sq hR₁]
    exact commute_starProjection_of_isSelfAdjoint_invariant R₁.isSelfAdjoint_modulus hR₁mod_inv₁
  have hP₁_mod₀ : P₁ ∘L (R ^ 2).posSqrt = (R ^ 2).posSqrt ∘L P₁ := by
    rw [← modulus_eq_posSqrt_sq hR]
    exact commute_starProjection_of_isSelfAdjoint_invariant R.isSelfAdjoint_modulus hmod_inv₁
  have hP₁_mod_eq : R₁.modulus ∘L P₁ = R.modulus ∘L P₁ := by
    rw [modulus_eq_posSqrt_sq hR₁, modulus_eq_posSqrt_sq hR]
    refine comp_posSqrt_eq_of_comp_eq (sq_nonneg_of_isSelfAdjoint hR₁)
      (sq_nonneg_of_isSelfAdjoint hR) hP₁_sa hP₁_idem hP₁_mod₁ hP₁_mod₀ ?_
    ext z; exact hR1sq_eq_orth (P₁ z) (Mᗮ.starProjection_apply_mem z)
  have hP₁_sqrt_eq : R₁.modulus.posSqrt ∘L P₁ = R.modulus.posSqrt ∘L P₁ :=
    comp_posSqrt_eq_of_comp_eq R₁.modulus_nonneg R.modulus_nonneg hP₁_sa hP₁_idem
      hP₁_R₁sqrt hP₁_Rsqrt hP₁_mod_eq
  have hQP₁ : Q ∘L P₁ = P₁ := eq_of_comp_eq_of_denseRange (denseRange_posSqrt_modulus hker) <| by
    rw [comp_assoc, hP₁_Rsqrt, ← comp_assoc, modulusSqrtFactor_comp_posSqrt_modulus hR hR₁ hdiff,
      hP₁_sqrt_eq]
  have hP₁Q : P₁ ∘L Q = P₁ := eq_of_comp_eq_of_denseRange (denseRange_posSqrt_modulus hker) <| by
    rw [comp_assoc, modulusSqrtFactor_comp_posSqrt_modulus hR hR₁ hdiff, hP₁_R₁sqrt, hP₁_sqrt_eq,
      hP₁_Rsqrt]
  have hQ_id_orth : ∀ x ∈ Mᗮ, Q x = x := fun x hx ↦ by
    have hx' := Mᗮ.starProjection_eq_self_iff.mpr hx
    calc Q x = (Q ∘L P₁) x := by rw [comp_apply, hx']
      _ = x := by rw [hQP₁, hx']
  have hQ_inv₀ : ∀ x ∈ M, Q x ∈ M := fun x hx ↦ by
    have h1 : x + P₁ x = x := by
      simpa only [M.starProjection_eq_self_iff.mpr hx] using
        M.starProjection_add_starProjection_orthogonal x
    have hP₁x : P₁ x = 0 := add_left_cancel (h1.trans (add_zero x).symm)
    have hP₁Qx : Mᗮ.starProjection (Q x) = 0 := by
      change P₁ (Q x) = 0; rw [← comp_apply, hP₁Q, hP₁x]
    exact M.starProjection_eq_self_iff.mp <| by
      simpa only [hP₁Qx, add_zero] using M.starProjection_add_starProjection_orthogonal (Q x)
  refine ⟨hQ_inv₀, fun x hx ↦ (hQ_id_orth x hx).symm ▸ hx, hQ_id_orth,
    isStrictContraction_iff.mpr ?_⟩
  rintro ⟨x, hx₀⟩ hx_ne
  have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
  have hQ_le : ‖Q.restrict hQ_inv₀ ⟨x, hx₀⟩‖ ≤ ‖(⟨x, hx₀⟩ : M)‖ := by
    change ‖Q x‖ ≤ ‖x‖
    simpa only [one_mul] using Q.le_of_opNorm_le (opNorm_modulusSqrtFactor_le_one hR hR₁ hdiff) x
  refine lt_of_le_of_ne hQ_le fun hnorm_eq ↦ hx0 ?_
  change ‖Q x‖ = ‖x‖ at hnorm_eq
  let DQ : H →L[ℂ] H := 1 - Q† ∘L Q
  have hDQ_nonneg : 0 ≤ DQ := by
    rw [sub_nonneg]; have hle := (forall_norm_le_iff_adjoint_comp_self_le_one 1 Q).mp fun h ↦ by
      rw [one_apply_eq_self]
      simpa only [one_mul] using Q.le_of_opNorm_le (opNorm_modulusSqrtFactor_le_one hR hR₁ hdiff) h
    rwa [(IsSelfAdjoint.one (H →L[ℂ] H)).adjoint_eq, one_def, id_comp, ← one_def] at hle
  let H₁ : Submodule ℂ H := LinearMap.ker (DQ : H →ₗ[ℂ] H)
  have : CompleteSpace H₁ := DQ.isClosed_ker.completeSpace_coe
  have hx_H₁ : x ∈ H₁ := by
    have hre0 : RCLike.re ⟪DQ x, x⟫_ℂ = 0 := by
      simp only [DQ, sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
        adjoint_inner_left, inner_self_eq_norm_sq, hnorm_eq, sub_self]
    have hmem : DQ.posSqrt x = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_posSqrt_apply_sq hDQ_nonneg x, hre0]
    have hx_ker : x ∈ LinearMap.ker (DQ.posSqrt : H →ₗ[ℂ] H) := hmem
    rwa [ker_posSqrt hDQ_nonneg] at hx_ker
  let u := R.modulus.posSqrt (selfAdjointPolarSign R q)
  have hdef_z {z : H} (hz : z ∈ H₁) : (Q† ∘L Q) (R.modulus z) = R.modulus z - ⟪u, z⟫_ℂ • u := by
    have hz_eq : (Q† ∘L Q) z = z := (sub_eq_zero.mp hz).symm
    have h1 := DFunLike.congr_fun (modulus_defect_equation hR hR₁ hker hdiff hp) z
    change (Q† ∘L Q) (R.modulus ((Q† ∘L Q) z)) =
      R.modulus z - InnerProductSpace.rankOne ℂ u u z at h1
    rwa [hz_eq, InnerProductSpace.rankOne_apply] at h1
  have hu_orth : ∀ z ∈ H₁, ⟪u, z⟫_ℂ = 0 := fun z hz ↦ by
    have hz_eq : (Q† ∘L Q) z = z := (sub_eq_zero.mp hz).symm
    have h1 := congrArg (fun w ↦ ⟪w, z⟫_ℂ) (hdef_z hz)
    rw [← adjoint_inner_right (Q† ∘L Q), adjoint_comp, adjoint_adjoint, hz_eq, inner_sub_left] at h1
    have hrk0 : ⟪⟪u, z⟫_ℂ • u, z⟫_ℂ = 0 := sub_eq_self.mp h1.symm
    rwa [inner_smul_left, mul_comm, RCLike.mul_conj, sq_eq_zero_iff, RCLike.ofReal_eq_zero,
      norm_eq_zero] at hrk0
  have hH₁_mod_inv : ∀ z ∈ H₁, R.modulus z ∈ H₁ := fun z hz ↦ by
    have h1 := hdef_z hz; rw [hu_orth z hz, zero_smul, sub_zero] at h1
    exact sub_eq_zero.mpr h1.symm
  have hH₁_sqrt_inv := posSqrt_mem_of_nonneg_invariant R.modulus_nonneg hH₁_mod_inv
  have hH₁_pow : ∀ k : ℕ, (R.modulus ^ k) x ∈ H₁ := fun k ↦ by
    induction k with
    | zero => simpa using hx_H₁
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hH₁_mod_inv _ ih
  have hmodx_orth : R.modulus x ∈ Mᗮ := by
    have hgen : ∀ k : ℕ, ⟪(R.modulus ^ k) (selfAdjointPolarSign R q), R.modulus x⟫_ℂ = 0 :=
      fun k ↦ by
        have h0 := hu_orth (R.modulus.posSqrt ((R.modulus ^ k) x)) (hH₁_sqrt_inv _ (hH₁_pow k))
        have hcomm : (R.modulus ^ k) (R.modulus (selfAdjointPolarSign R q)) =
            R.modulus ((R.modulus ^ k) (selfAdjointPolarSign R q)) := by
          rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
        rw [← adjoint_inner_left R.modulus.posSqrt, adjoint_posSqrt,
          posSqrt_posSqrt_apply R.modulus_nonneg, ← adjoint_inner_left (R.modulus ^ k),
          (R.isSelfAdjoint_modulus.pow k).adjoint_eq, hcomm] at h0
        rw [← adjoint_inner_left R.modulus, adjoint_modulus]; exact h0
    have hspan : Submodule.span ℂ
        (Set.range fun k : ℕ ↦ (R.modulus ^ k) (selfAdjointPolarSign R q)) ≤
        (ℂ ∙ R.modulus x)ᗮ := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hgen k)
    have hcl := Submodule.topologicalClosure_minimal _ hspan (Submodule.isClosed_orthogonal _)
    rw [Submodule.mem_orthogonal]
    exact fun y hy ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hcl hy)
  have hmodx_mem : R.modulus x ∈ M ⊓ Mᗮ := ⟨hmod_inv₀ x hx₀, hmodx_orth⟩
  rw [M.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmodx_mem
  have hx_ker : x ∈ R.modulus.ker := hmodx_mem
  rwa [ker_modulus, hker, Submodule.mem_bot] at hx_ker

/-! ### Cyclicity of `p` for `R ^ 2` and strong asymptotic stability of `Σ*` -/

private lemma isCompactOperator_posSqrt {T : H →L[ℂ] H}
    (hT : 0 ≤ T) (hT_comp : IsCompactOperator T) : IsCompactOperator T.posSqrt := by
  change IsCompactOperator (T.posSqrt : H →ₗ[ℂ] H)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T.posSqrt : H →ₗ[ℂ] H) zero_lt_one]
  refine (TotallyBounded.closure ?_).isCompact_of_isClosed isClosed_closure
  rw [Metric.totallyBounded_iff]; intro ε hε
  have hTB : TotallyBounded (T '' Metric.closedBall (0 : H) 1) :=
    ((IsCompactOperator.isCompact_closure_image_closedBall
      (f := (T : H →ₗ[ℂ] H)) hT_comp 1).totallyBounded).subset subset_closure
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hTB (ε ^ 2 / 4) (by positivity)
  classical
  let B := Metric.closedBall (0 : H) 1
  let s : Set t := { z : t | ∃ x ∈ B, T x ∈ Metric.ball z.1 (ε ^ 2 / 4) }
  let pick : s → H := fun z ↦ z.2.choose; have : Finite t := ht_fin.to_subtype
  refine ⟨Set.range (fun z : s ↦ T.posSqrt (pick z)), Set.finite_range _, ?_⟩
  rintro _ ⟨x, hxB, rfl⟩
  obtain ⟨z₀, hz₀t, hTx_z₀⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨x, hxB, rfl⟩)
  let z' : s := ⟨⟨z₀, hz₀t⟩, ⟨x, hxB, hTx_z₀⟩⟩
  refine Set.mem_iUnion₂.mpr ⟨T.posSqrt (pick z'), ⟨z', rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm_x : ‖x‖ ≤ 1 := by simpa [B, Metric.mem_closedBall] using hxB
  have hnorm_p : ‖pick z'‖ ≤ 1 := by
    dsimp [pick]; simpa [B, Metric.mem_closedBall] using z'.2.choose_spec.1
  have hx_sub_le : ‖x - pick z'‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hT_sub_lt : ‖T (x - pick z')‖ < ε ^ 2 / 2 := by
    rw [map_sub, ← dist_eq_norm]
    linarith [Metric.mem_ball.mp hTx_z₀, Metric.mem_ball.mp z'.2.choose_spec.2,
      dist_triangle (T x) z₀ (T (pick z')), dist_comm z₀ (T (pick z'))]
  have hsq_lt : ‖T.posSqrt x - T.posSqrt (pick z')‖ ^ 2 < ε ^ 2 := by
    rw [← map_sub, norm_posSqrt_apply_sq hT (x - pick z')]
    calc RCLike.re ⟪T (x - pick z'), x - pick z'⟫_ℂ
        ≤ ‖T (x - pick z')‖ * ‖x - pick z'‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖T (x - pick z')‖ * 2 := mul_le_mul_of_nonneg_left hx_sub_le (norm_nonneg _)
      _ < (ε ^ 2 / 2) * 2 := mul_lt_mul_of_pos_right hT_sub_lt zero_lt_two
      _ = ε ^ 2 := by ring
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq_lt

private lemma inner_p_ne_zero_of_eigenvector {R R₁ : H →L[ℂ] H} {p : H} {lam μ : ℕ → ℝ}
    (hR₁ : IsSelfAdjoint R₁) (hR₁_comp : IsCompactOperator R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p)
    (hμ : HasNonzeroEigenvalues R₁ μ) (hinter : IsIntertwiningPair lam μ)
    {k : ℕ} {v : H} (hv_ec : R v = (lam k : ℂ) • v) (hv0 : v ≠ 0) : ⟪p, v⟫_ℂ ≠ 0 := fun hpv ↦ by
  have hR2v : (R ^ 2) v = ((lam k : ℂ) ^ 2) • v := by
    rw [sq, mul_apply_eq_comp, hv_ec, map_smul, hv_ec, smul_smul, ← sq]
  have hR1_sq : (R₁ ^ 2) v = ((lam k : ℂ) ^ 2) • v := by
    have hsub := DFunLike.congr_fun hdiff v
    rw [sub_apply, hR2v, InnerProductSpace.rankOne_apply, hpv, zero_smul, sub_eq_zero] at hsub
    exact hsub.symm
  obtain ⟨s₁, b₁, nu₁, hb₁_coe, hnu₁⟩ :=
    IsStarNormal.exists_hilbertBasis_forall_hasEigenvector hR₁.isStarNormal hR₁_comp
  obtain ⟨j, hj_ne⟩ : ∃ j : s₁, ⟪b₁ j, v⟫_ℂ ≠ 0 := by
    by_contra! hall
    have hvv0 : ⟪v, v⟫_ℂ = 0 := (b₁.hasSum_inner_mul_inner v v).unique <| by
      convert hasSum_zero (α := ℂ) (β := s₁) with j; rw [hall j, mul_zero]
    exact hv0 (inner_self_eq_zero.mp hvv0)
  have hR₁bj : R₁ (b₁ j) = nu₁ j • b₁ j := by rw [congrFun hb₁_coe j]; exact (hnu₁ j).apply_eq_smul
  have hR₁2bj : (R₁ ^ 2) (b₁ j) = (nu₁ j ^ 2) • b₁ j := by
    rw [sq, mul_apply_eq_comp, hR₁bj, map_smul, hR₁bj, smul_smul, ← sq]
  have heq_inner : ⟪(R₁ ^ 2) (b₁ j), v⟫_ℂ = ⟪b₁ j, (R₁ ^ 2) v⟫_ℂ := by
    rw [← adjoint_inner_left (R₁ ^ 2), (hR₁.pow 2).adjoint_eq]
  rw [hR₁2bj, hR1_sq, inner_smul_left, inner_smul_right] at heq_inner
  have hsq_c : starRingEnd ℂ (nu₁ j ^ 2) = (lam k : ℂ) ^ 2 := mul_right_cancel₀ hj_ne heq_inner
  have hnu_ne0 : nu₁ j ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, map_zero, eq_comm, sq_eq_zero_iff,
      Complex.ofReal_eq_zero] at hsq_c
    exact hinter.lam_ne_zero k hsq_c
  obtain ⟨m, hm⟩ := (hasNonzeroEigenvalues_iff.mp hμ (nu₁ j) hnu_ne0).mp
    (Module.End.hasEigenvalue_of_hasEigenvector (hnu₁ j))
  rw [hm, ← Complex.ofReal_pow, Complex.conj_ofReal, ← Complex.ofReal_pow] at hsq_c
  exact hinter.sq_lam_ne_sq_mu k m (Complex.ofReal_injective hsq_c).symm

private lemma isCyclicVector_sq_of_intertwining {R R₁ : H →L[ℂ] H} {p : H} {lam μ : ℕ → ℝ}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hR_comp : IsCompactOperator R) (hR₁_comp : IsCompactOperator R₁)
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p)
    (hlam : HasNonzeroEigenvalues R lam) (hμ : HasNonzeroEigenvalues R₁ μ)
    (hinter : IsIntertwiningPair lam μ) : IsCyclicVector (R ^ 2) p := by
  obtain ⟨s, b, nu, hb_coe, hnu⟩ :=
    IsStarNormal.exists_hilbertBasis_forall_hasEigenvector hR.isStarNormal hR_comp
  have hRbi_nu : ∀ i : s, R (b i) = nu i • b i := fun i ↦ by
    rw [congrFun hb_coe i]; exact (hnu i).apply_eq_smul
  have hnu_ex : ∀ i : s, ∃ k : ℕ, nu i = (lam k : ℂ) := fun i ↦ by
    have hnu_ne : nu i ≠ 0 := fun h0 ↦ b.orthonormal.ne_zero i <| by
      have hmem : b i ∈ LinearMap.ker (R : H →ₗ[ℂ] H) := by
        change R (b i) = 0; rw [hRbi_nu i, h0, zero_smul]
      rwa [hker, Submodule.mem_bot] at hmem
    exact (hasNonzeroEigenvalues_iff.mp hlam (nu i) hnu_ne).mp
      (Module.End.hasEigenvalue_of_hasEigenvector (hnu i))
  let idx : s → ℕ := fun i ↦ (hnu_ex i).choose
  have hRbi : ∀ i : s, R (b i) = (lam (idx i) : ℂ) • b i := fun i ↦ by
    rw [hRbi_nu i, (hnu_ex i).choose_spec]
  have hp_bi_ne : ∀ i : s, ⟪p, b i⟫_ℂ ≠ 0 := fun i ↦
    inner_p_ne_zero_of_eigenvector hR₁ hR₁_comp hdiff hμ hinter (hRbi i) (b.orthonormal.ne_zero i)
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    by_contra hne; let v : H := ⟪p, b j⟫_ℂ • b i - ⟪p, b i⟫_ℂ • b j
    have hRv : R v = (lam (idx i) : ℂ) • v := by
      simp only [v, map_sub, map_smul, hRbi i, hRbi j, hij, smul_sub]
      rw [smul_comm ⟪p, b j⟫_ℂ, smul_comm ⟪p, b i⟫_ℂ]
    have hpv : ⟪p, v⟫_ℂ = 0 := by simp only [v, inner_sub_right, inner_smul_right]; ring
    have hv0 : v = 0 := by
      by_contra hv_ne
      exact inner_p_ne_zero_of_eigenvector hR₁ hR₁_comp hdiff hμ hinter hRv hv_ne hpv
    have hinner0 : ⟪b i, v⟫_ℂ = 0 := by rw [hv0, inner_zero_right]
    have hnorm1 : ⟪b i, b i⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
    simp only [v, inner_sub_right, inner_smul_right, hnorm1, b.orthonormal.2 hne, mul_one,
      mul_zero, sub_zero] at hinner0
    exact hp_bi_ne j hinner0
  have hR2_pow_bi : ∀ (n : ℕ) (i : s),
      ((R ^ 2) ^ n) (b i) = (((lam (idx i) ^ 2) ^ n : ℝ) : ℂ) • b i := fun n i ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hR2bi : (R ^ 2) (b i) = ((lam (idx i) ^ 2 : ℝ) : ℂ) • b i := by
        rw [sq, mul_apply_eq_comp, hRbi i, map_smul, hRbi i, smul_smul, Complex.ofReal_pow, sq]
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hR2bi, smul_smul]; congr 1; push_cast; ring
  rw [isCyclicVector_iff_forall_inner_eq_zero]; intro x hx
  have hsum_g : Summable (fun i : s ↦ ‖⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (((b.orthonormal.inner_products_summable p).add
        (b.orthonormal.inner_products_summable x)).div_const 2)
    rw [norm_mul, ← inner_conj_symm p (b i), RCLike.norm_conj]
    linarith [sq_nonneg (‖⟪b i, p⟫_ℂ‖ - ‖⟪b i, x⟫_ℂ‖)]
  have hmain : ∀ k : ℕ, ∀ i : s, idx i = k → ⟪b i, x⟫_ℂ = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i₀ hi₀; let r : ℝ := lam (k + 1) ^ 2 / lam k ^ 2
      have hlamk_pos : 0 < lam k ^ 2 := hinter.sq_lam_pos k
      have hr_nonneg : 0 ≤ r := div_nonneg (sq_nonneg _) hlamk_pos.le
      have hr_lt_one : r < 1 :=
        (div_lt_one hlamk_pos).mpr (hinter.strictAnti_sq_lam (Nat.lt_succ_self k))
      let M : ℝ := ∑' i : s, ‖⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ‖
      have hbound_n : ∀ n : ℕ, ‖⟪p, b i₀⟫_ℂ * ⟪b i₀, x⟫_ℂ‖ ≤ r ^ n * M := fun n ↦ by
        have hhs0 : HasSum (fun i : s ↦ ⟪((R ^ 2) ^ n) p, b i⟫_ℂ * ⟪b i, x⟫_ℂ) 0 := by
          have h := b.hasSum_inner_mul_inner (((R ^ 2) ^ n) p) x; rwa [hx n] at h
        have hhs_scaled : HasSum (fun i : s ↦
            (((lam (idx i) ^ 2 / lam k ^ 2) ^ n : ℝ) : ℂ) * (⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ)) 0 := by
          have h1 := hhs0.mul_left ((((lam k ^ 2) ^ n)⁻¹ : ℝ) : ℂ)
          rw [mul_zero] at h1; refine h1.congr_fun fun i ↦ ?_
          rw [← adjoint_inner_right ((R ^ 2) ^ n), ((hR.pow 2).pow n).adjoint_eq,
            hR2_pow_bi n i, inner_smul_right]
          simp only [div_pow, Complex.ofReal_div, Complex.ofReal_inv]; ring
        classical
        let f : s → ℂ := fun i ↦
          (((lam (idx i) ^ 2 / lam k ^ 2) ^ n : ℝ) : ℂ) * (⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ)
        have hfi₀ : f i₀ = ⟪p, b i₀⟫_ℂ * ⟪b i₀, x⟫_ℂ := by
          simp only [f, hi₀, div_self hlamk_pos.ne', one_pow, Complex.ofReal_one, one_mul]
        let f_tail : s → ℂ := fun i ↦ f i - if i = i₀ then f i₀ else 0
        have hhs_tail : HasSum f_tail (-f i₀) := by
          simpa only [zero_sub] using hhs_scaled.sub (hasSum_ite_eq i₀ (f i₀))
        have htail_le : ∀ i : s, ‖f_tail i‖ ≤ r ^ n * ‖⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ‖ := fun i ↦ by
          by_cases hii₀ : i = i₀
          · subst hii₀; simp only [f_tail, ↓reduceIte, sub_self, norm_zero]
            exact mul_nonneg (pow_nonneg hr_nonneg n) (norm_nonneg _)
          · simp only [f_tail, ite_eq_right_iff.mpr (fun h ↦ absurd h hii₀), sub_zero, f,
              norm_mul, Complex.norm_real]
            rcases lt_trichotomy (idx i) k with hlt | heq | hgt
            · rw [ih (idx i) hlt i rfl, norm_zero, mul_zero, mul_zero, mul_zero]
            · exact absurd (hidx_inj (heq.trans hi₀.symm)) hii₀
            · have hle_r : lam (idx i) ^ 2 / lam k ^ 2 ≤ r := div_le_div_of_nonneg_right
                (hinter.strictAnti_sq_lam.antitone (Nat.succ_le_of_lt hgt)) hlamk_pos.le
              have hnn : 0 ≤ lam (idx i) ^ 2 / lam k ^ 2 := div_nonneg (sq_nonneg _) hlamk_pos.le
              rw [Real.norm_of_nonneg (pow_nonneg hnn n)]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle_r n)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have hsum_tail_norm : Summable (fun i : s ↦ ‖f_tail i‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le (hsum_g.mul_left (r ^ n))
        calc ‖⟪p, b i₀⟫_ℂ * ⟪b i₀, x⟫_ℂ‖ = ‖∑' i : s, f_tail i‖ := by
              rw [← hfi₀, ← norm_neg, hhs_tail.tsum_eq]
          _ ≤ ∑' i : s, ‖f_tail i‖ := norm_tsum_le_tsum_norm hsum_tail_norm
          _ ≤ ∑' i : s, r ^ n * ‖⟪p, b i⟫_ℂ * ⟪b i, x⟫_ℂ‖ :=
              hsum_tail_norm.tsum_le_tsum htail_le (hsum_g.mul_left (r ^ n))
          _ = r ^ n * M := tsum_mul_left
      have hlim_rhs : Tendsto (fun n : ℕ ↦ r ^ n * M) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).mul_const M
      have hle0 : ‖⟪p, b i₀⟫_ℂ * ⟪b i₀, x⟫_ℂ‖ ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (Eventually.of_forall hbound_n)
      exact (mul_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))).resolve_left
        (hp_bi_ne i₀)
  have hxx_eq0 : ⟪x, x⟫_ℂ = 0 := (b.hasSum_inner_mul_inner x x).unique <| by
    convert hasSum_zero (α := ℂ) (β := s) with i; rw [hmain (idx i) i rfl, mul_zero]
  exact inner_self_eq_zero.mp hxx_eq0

/-- **Cyclicity of `p` for `R ^ 2` and strong asymptotic stability of `Σ*`.** Let `R, R₁` be
compact self-adjoint operators on a complete complex Hilbert space `H` with `ker R = ⊥`,
`R ^ 2 - R₁ ^ 2 = p p†`, `p = R q`, and nonzero eigenvalue sequences `lam` and `μ` forming an
intertwining pair. Then `p` is a cyclic vector for `R ^ 2` and `douglasSigmaAdj R R₁` is strongly
asymptotically stable. -/
theorem isCyclicVector_sq_and_isAsymptoticallyStable_douglasSigmaAdj
    {R R₁ : H →L[ℂ] H} {p q : H} {lam μ : ℕ → ℝ}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hR_comp : IsCompactOperator R) (hR₁_comp : IsCompactOperator R₁)
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
    (hlam : HasNonzeroEigenvalues R lam) (hμ : HasNonzeroEigenvalues R₁ μ)
    (hinter : IsIntertwiningPair lam μ) :
    IsCyclicVector (R ^ 2) p ∧ IsAsymptoticallyStable (douglasSigmaAdj R R₁) := by
  have hcyc := isCyclicVector_sq_of_intertwining hR hR₁ hR_comp hR₁_comp hker hdiff hlam hμ hinter
  refine ⟨hcyc, ?_⟩
  have hH₀_top : modulusCyclicSubspace R q = ⊤ := by
    have hR2_mod : R ^ 2 = R.modulus ^ 2 := by rw [sq_eq_modulus_comp_modulus hR, sq, mul_def]
    have hc : selfAdjointPolarSign R ∘L R.modulus = R.modulus ∘L selfAdjointPolarSign R :=
      commute_selfAdjointPolarSign_modulus hR
    have hp_mod : p = R.modulus (selfAdjointPolarSign R q) := by
      rw [← comp_apply, ← hc, selfAdjointPolarSign_comp_modulus, hp]
    have hsub : Submodule.span ℂ (Set.range fun n : ℕ ↦ ((R ^ 2) ^ n) p) ≤
        modulusCyclicSubspace R q := by
      rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
      change ((R ^ 2) ^ n) p ∈ modulusCyclicSubspace R q
      rw [hR2_mod, ← pow_mul, hp_mod, ← mul_apply_eq_comp, ← pow_succ, modulusCyclicSubspace_def]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨2 * n + 1, rfl⟩)
    exact top_unique <| (isCyclicVector_iff.mp hcyc).symm.le.trans <|
      Submodule.topologicalClosure_minimal _ hsub (Submodule.isClosed_topologicalClosure _)
  obtain ⟨_, _, _, hQ₀_strict⟩ := structure_of_modulusSqrtFactor hR hR₁ hker hdiff hp
  have hQ_strict : IsStrictContraction (modulusSqrtFactor R R₁) := isStrictContraction_iff.mpr
    fun x hx0 ↦ hQ₀_strict.norm_lt (x := ⟨x, hH₀_top ▸ Submodule.mem_top⟩)
      (fun h ↦ hx0 (congrArg Subtype.val h))
  have hA_strict : IsStrictContraction (modulusSqrtContraction R R₁) := by
    rw [isStrictContraction_iff]; intro x hx0; rw [modulusSqrtContraction_eq hR hR₁ hker hdiff]
    let J := selfAdjointPolarSign R; let J₁ := selfAdjointPolarSign R₁
    let Q := modulusSqrtFactor R R₁; change ‖(Q†) (J₁ (Q (J x)))‖ < ‖x‖
    have hJx_norm : ‖J x‖ = ‖x‖ := norm_selfAdjointPolarSign_apply hR x
    have hJx_ne : J x ≠ 0 := fun h ↦ hx0 (norm_eq_zero.mp (by rw [← hJx_norm, h, norm_zero]))
    have hQJx_lt : ‖Q (J x)‖ < ‖x‖ := by simpa only [hJx_norm] using hQ_strict.norm_lt hJx_ne
    have hop : ‖Q†‖ ≤ 1 :=
      (LinearIsometryEquiv.norm_map _ _).trans_le (opNorm_modulusSqrtFactor_le_one hR hR₁ hdiff)
    have hQadj_le : ‖(Q†) (J₁ (Q (J x)))‖ ≤ ‖J₁ (Q (J x))‖ := by
      simpa only [one_mul] using (Q†).le_of_opNorm_le hop _
    exact (hQadj_le.trans_eq (norm_selfAdjointPolarSign_apply hR₁ _)).trans_lt hQJx_lt
  have hR2_comp : IsCompactOperator (R ^ 2 : H →L[ℂ] H) := by
    have heq : ⇑(R ^ 2 : H →L[ℂ] H) = R ∘ R := by rw [sq, mul_def]; rfl
    simpa only [heq] using hR_comp.clm_comp R
  have hRmod_comp : IsCompactOperator R.modulus :=
    modulus_eq_posSqrt_sq hR ▸ isCompactOperator_posSqrt (sq_nonneg_of_isSelfAdjoint hR) hR2_comp
  exact isAsymptoticallyStable_of_intertwining_compact (opNorm_douglasSigmaAdj_le_one hR hR₁ hdiff)
    (isCompactOperator_posSqrt R.modulus_nonneg hRmod_comp) (denseRange_posSqrt_modulus hker)
    (douglasSigmaAdj_comp_posSqrt_modulus hR hR₁ hdiff) hA_strict.isWeaklyAsymptoticallyStable

end Papers.arxiv_2203_10650

end
