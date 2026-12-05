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

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2203_10650.Basic
public import Papers.arxiv_2203_10650.SpectralDefs
public import TauCeti.Analysis.InnerProductSpace.Modulus

import PaperLib.Analysis.OperatorDilation.HerglotzNaimark
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Intertwining Contractions, Modulus Square-Root Factorization, and Weak Stability

Operator-theoretic preparation for asymptotic stability of the Douglas contraction $\Sigma^*$,
following Sections 3.1 and 3.2 of Zhehui Liang and Sergei Treil, *A dynamical system approach to
the inverse spectral problem for Hankel operators: a model case* (`arXiv:2203.10650v1`), proved
under standard Lean axioms.

## Main declarations

* **Strong stability from compact intertwining**: `isAsymptoticallyStable_of_intertwining_compact`,
  upgrading weak asymptotic stability of an operator $A$ to strong asymptotic stability of a
  contraction $T$ along a compact operator $K$ with dense range satisfying $T K = K A$.
* **Modulus square-root intertwining contraction $A$**: `modulusSqrtContraction`,
  `modulusSqrtContraction_def`, `opNorm_modulusSqrtContraction_le_one`,
  `douglasSigmaAdj_comp_posSqrt_modulus`, `adjoint_modulusSqrtContraction_comp_posSqrt_modulus`,
  `eq_modulusSqrtContraction_of_intertwining`, and
  `existsUnique_contraction_modulus_sqrt_intertwining`, constructing the unique contraction $A$
  satisfying $\Sigma^* |R|^{1/2} = |R|^{1/2} A$ via the Löwner–Heinz square-root inequality and
  Douglas contraction factorization.
* **Weak asymptotic stability of strict contractions**:
  `IsStrictContraction.isWeaklyAsymptoticallyStable`, proving that every strict contraction on a
  complete complex Hilbert space converges to $0$ in the weak operator topology via Sz.-Nagy
  unitary dilation and wandering defect orthogonality.

## Source correspondence

* Section 3.1, Lemma  and Equation :
  `isAsymptoticallyStable_of_intertwining_compact`.
* Section 3.1, Lemma : `modulusSqrtContraction`,
  `opNorm_modulusSqrtContraction_le_one`, `douglasSigmaAdj_comp_posSqrt_modulus`,
  `existsUnique_contraction_modulus_sqrt_intertwining`.
* Section 3.2, Lemma :
  `IsStrictContraction.isWeaklyAsymptoticallyStable`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_10650

open ContinuousLinearMap Filter
open scoped ComplexOrder InnerProduct InnerProductSpace Topology

/-! ### Strong asymptotic stability via compact dense-range intertwining -/

section CompactIntertwining
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma pow_comp_eq_comp_pow {T K A : H →L[ℂ] H}
    (hinter : T ∘L K = K ∘L A) (n : ℕ) : (T ^ n) ∘L K = K ∘L (A ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_def, id_comp, comp_id]
  | succ n ih =>
    have hpowA : A ∘L (A ^ n) = A ^ (n + 1) := by rw [pow_succ', mul_def]
    calc (T ^ (n + 1)) ∘L K
        = T ∘L ((T ^ n) ∘L K) := by rw [pow_succ', mul_def, comp_assoc]
      _ = (T ∘L K) ∘L (A ^ n) := by rw [ih, comp_assoc]
      _ = K ∘L (A ^ (n + 1)) := by rw [hinter, comp_assoc, hpowA]

omit [CompleteSpace H] in
private lemma norm_pow_apply_le_of_opNorm_le_one {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (n : ℕ) (x : H) : ‖(T ^ n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc ‖T ((T ^ n) x)‖ ≤ 1 * ‖(T ^ n) x‖ := T.le_of_opNorm_le hT _
      _ = ‖(T ^ n) x‖ := one_mul _
      _ ≤ ‖x‖ := ih

private lemma isBounded_range_of_weak_tendsto_zero {w : ℕ → H}
    (hw : ∀ y : H, Tendsto (fun n : ℕ ↦ ⟪y, w n⟫_ℂ) atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range w) := by
  let g : ℕ → StrongDual ℂ H := fun n ↦ innerSL ℂ (w n)
  have hpt : ∀ y : H, ∃ C : ℝ, ∀ n : ℕ, ‖g n y‖ ≤ C := fun y ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ ‖⟪y, w n⟫_ℂ‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using (hw y).norm
    obtain ⟨C, hC⟩ := hlim.bddAbove_range
    refine ⟨C, fun n ↦ ?_⟩
    have hn : ‖g n y‖ = ‖⟪y, w n⟫_ℂ‖ := by
      change ‖⟪w n, y⟫_ℂ‖ = ‖⟪y, w n⟫_ℂ‖
      rw [← inner_conj_symm (w n) y, RCLike.norm_conj]
    rw [hn]
    exact hC ⟨n, rfl⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← innerSL_apply_norm ℂ (w n)]
  exact hC n

private lemma tendsto_compact_apply_zero_of_weak_tendsto_zero {K : H →L[ℂ] H}
    (hK : IsCompactOperator K) {w : ℕ → H}
    (hw : ∀ y : H, Tendsto (fun n : ℕ ↦ ⟪y, w n⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ K (w n)) atTop (𝓝 0) := by
  have hbdd : Bornology.IsBounded (Set.range w) := isBounded_range_of_weak_tendsto_zero hw
  have hK' : IsCompactOperator (K : H →ₗ[ℂ] H) := hK
  have hcomp : IsCompact (closure (K '' Set.range w)) :=
    hK'.isCompact_closure_image_of_bounded hbdd
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n ↦ subset_closure ⟨w n, ⟨n, rfl⟩, rfl⟩) fun u _ hcl ↦ ?_
  refine ext_inner_left ℂ fun z ↦ ?_
  rw [inner_zero_right]
  have hcont : ContinuousAt (fun v : H ↦ ⟪z, v⟫_ℂ) u :=
    (innerSL ℂ z).continuous.tendsto u
  have hcl_inner : MapClusterPt ⟪z, u⟫_ℂ atTop (fun n : ℕ ↦ ⟪z, K (w n)⟫_ℂ) :=
    hcont.mapClusterPt hcl
  have hlim_inner : Tendsto (fun n : ℕ ↦ ⟪z, K (w n)⟫_ℂ) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ⟪z, K (w n)⟫_ℂ) = fun n : ℕ ↦ ⟪(K†) z, w n⟫_ℂ :=
      funext fun n ↦ (adjoint_inner_left K (w n) z).symm
    rw [heq]
    exact hw ((K†) z)
  exact eq_of_nhds_neBot (ClusterPt.mono hcl_inner hlim_inner)

/-- If a contraction `T` (`‖T‖ ≤ 1`) intertwines a weakly asymptotically stable operator `A`
through a compact operator `K` with dense range via `T ∘L K = K ∘L A`, then `T` is strongly
asymptotically stable (`‖(T ^ n) y‖ → 0` for every `y : H`). -/
theorem isAsymptoticallyStable_of_intertwining_compact
    {T K A : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (hK_comp : IsCompactOperator K)
    (hK_dense : DenseRange K) (hinter : T ∘L K = K ∘L A)
    (hA : IsWeaklyAsymptoticallyStable A) :
    IsAsymptoticallyStable T := by
  rw [isAsymptoticallyStable_iff]
  have hTK_pow : ∀ x : H, Tendsto (fun n : ℕ ↦ ‖(T ^ n) (K x)‖) atTop (𝓝 0) := fun x ↦ by
    have hKA : Tendsto (fun n : ℕ ↦ K ((A ^ n) x)) atTop (𝓝 0) :=
      tendsto_compact_apply_zero_of_weak_tendsto_zero hK_comp fun z ↦
        (isWeaklyAsymptoticallyStable_iff.mp hA) x z
    have heq : (fun n : ℕ ↦ (T ^ n) (K x)) = fun n : ℕ ↦ K ((A ^ n) x) :=
      funext fun n ↦ DFunLike.congr_fun (pow_comp_eq_comp_pow hinter n) x
    rw [← tendsto_zero_iff_norm_tendsto_zero, heq]
    exact hKA
  intro y
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hy_cl : y ∈ closure (Set.range K) := hK_dense y
  obtain ⟨z, ⟨x, rfl⟩, hyx⟩ := Metric.mem_closure_iff.mp hy_cl (ε / 2) hε2
  rw [dist_eq_norm] at hyx
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hTK_pow x)) (ε / 2) hε2
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hsub : (T ^ n) y = (T ^ n) (y - K x) + (T ^ n) (K x) := by
    rw [← map_add, sub_add_cancel]
  have h1 : ‖(T ^ n) (y - K x)‖ < ε / 2 :=
    (norm_pow_apply_le_of_opNorm_le_one hT n (y - K x)).trans_lt hyx
  have h2 : ‖(T ^ n) (K x)‖ < ε / 2 := by
    simpa only [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] using hN n hn
  calc ‖(T ^ n) y‖ = ‖(T ^ n) (y - K x) + (T ^ n) (K x)‖ := by rw [hsub]
    _ ≤ ‖(T ^ n) (y - K x)‖ + ‖(T ^ n) (K x)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε
end CompactIntertwining

/-! ### Modulus square-root intertwining contraction `A` -/

section ModulusSqrtContraction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The canonical contraction `A = ((|R|^{1/2} ∘L Σ).factorThru |R|^{1/2})†` intertwining
`douglasSigmaAdj R R₁` with `|R|^{1/2}` via `Σ* ∘L |R|^{1/2} = |R|^{1/2} ∘L A`. -/
def modulusSqrtContraction (R R₁ : H →L[ℂ] H) : H →L[ℂ] H :=
  ((R.modulus.posSqrt ∘L douglasSigma R R₁).factorThru R.modulus.posSqrt)†

theorem modulusSqrtContraction_def (R R₁ : H →L[ℂ] H) :
    modulusSqrtContraction R R₁ =
      ((R.modulus.posSqrt ∘L douglasSigma R R₁).factorThru R.modulus.posSqrt)† := by rfl

@[simp, grind =]
theorem adjoint_modulusSqrtContraction (R R₁ : H →L[ℂ] H) :
    (modulusSqrtContraction R R₁)† =
      (R.modulus.posSqrt ∘L douglasSigma R R₁).factorThru R.modulus.posSqrt := by
  rw [modulusSqrtContraction_def, adjoint_adjoint]

private lemma rankOne_self_nonneg (v : H) :
    0 ≤ InnerProductSpace.rankOne ℂ v v := by
  rw [nonneg_iff_isPositive]
  refine ⟨?_, fun x ↦ ?_⟩
  · refine isSelfAdjoint_iff_isSymmetric.mp ?_
    rw [isSelfAdjoint_iff']
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [adjoint_inner_right, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      inner_smul_right, inner_smul_left, inner_conj_symm y v]
    ring
  · rw [reApplyInnerSelf_apply, InnerProductSpace.rankOne_apply, inner_smul_left, mul_comm,
      RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact sq_nonneg _

private lemma modulus_sq_eq_sq_of_isSelfAdjoint {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) :
    R.modulus ^ 2 = R ^ 2 := by
  rw [sq, sq, mul_def, mul_def, R.modulus_comp_modulus, hR.adjoint_eq]

private lemma cfc_sqrt_sq_of_nonneg {S : H →L[ℂ] H} (hS : 0 ≤ S) :
    CFC.sqrt (S ^ 2) = S := by
  have hS2 : 0 ≤ S ^ 2 := by
    rw [sq]
    nth_rw 1 [← (IsSelfAdjoint.of_nonneg hS).star_eq]
    exact star_mul_self_nonneg S
  exact (CFC.sqrt_eq_iff (S ^ 2) S hS2 hS).mpr (sq S).symm

private lemma le_of_sq_le_sq_of_nonneg {S T : H →L[ℂ] H}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hsq : S ^ 2 ≤ T ^ 2) : S ≤ T := by
  rw [← cfc_sqrt_sq_of_nonneg hS, ← cfc_sqrt_sq_of_nonneg hT]
  exact CFC.sqrt_le_sqrt (S ^ 2) (T ^ 2) hsq

private lemma douglasSigmaAdj_comp_modulus_comp_douglasSigma_le
    {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) :
    douglasSigmaAdj R R₁ ∘L R.modulus ∘L douglasSigma R R₁ ≤ R.modulus := by
  let Sa := douglasSigmaAdj R R₁
  let S0 := douglasSigma R R₁
  let W₁ := Sa ∘L R.modulus ∘L S0
  have hW₁_nonneg : 0 ≤ W₁ := by
    have hstar : W₁ = star S0 * R.modulus * S0 := by
      change Sa ∘L R.modulus ∘L S0 = (S0† ∘L R.modulus) ∘L S0
      rw [adjoint_douglasSigma, comp_assoc]
    rw [hstar]
    exact star_left_conjugate_nonneg R.modulus_nonneg S0
  have hS_le_one : S0 ∘L Sa ≤ 1 := by
    have hnorm : ∀ h : H, ‖Sa h‖ ≤ ‖(1 : H →L[ℂ] H) h‖ := fun h ↦ by
      rw [one_apply_eq_self]
      simpa only [one_mul] using Sa.le_of_opNorm_le (opNorm_douglasSigmaAdj_le_one hR hR₁ hdiff) h
    have hle := (forall_norm_le_iff_adjoint_comp_self_le_one 1 Sa).mp hnorm
    have h1 : (1 : H →L[ℂ] H)† ∘L (1 : H →L[ℂ] H) = 1 := by
      rw [(IsSelfAdjoint.one (H →L[ℂ] H)).adjoint_eq, one_def, id_comp, ← one_def]
    simpa only [Sa, S0, adjoint_douglasSigmaAdj, h1] using hle
  have hW₁_sq_le : W₁ ^ 2 ≤ Sa ∘L (R.modulus ^ 2) ∘L S0 := by
    let B := R.modulus ∘L S0
    have hB_star : star B = Sa ∘L R.modulus := by
      change (R.modulus ∘L S0)† = Sa ∘L R.modulus
      rw [adjoint_comp, adjoint_douglasSigma, adjoint_modulus]
    have hconj : star B * (S0 ∘L Sa) * B ≤ star B * 1 * B :=
      star_left_conjugate_le_conjugate hS_le_one B
    have hlhs : star B * (S0 ∘L Sa) * B = W₁ ^ 2 := by
      rw [hB_star, sq]
      change ((Sa ∘L R.modulus) ∘L (S0 ∘L Sa)) ∘L (R.modulus ∘L S0) =
        (Sa ∘L R.modulus ∘L S0) ∘L (Sa ∘L R.modulus ∘L S0)
      simp only [comp_assoc]
    have hrhs : star B * 1 * B = Sa ∘L (R.modulus ^ 2) ∘L S0 := by
      rw [mul_one, hB_star, sq, mul_def]
      change (Sa ∘L R.modulus) ∘L (R.modulus ∘L S0) = Sa ∘L (R.modulus ∘L R.modulus) ∘L S0
      simp only [comp_assoc]
    rwa [hlhs, hrhs] at hconj
  have hR₁_sq_eq : Sa ∘L (R.modulus ^ 2) ∘L S0 = R₁ ^ 2 := by
    rw [modulus_sq_eq_sq_of_isSelfAdjoint hR, sq, mul_def]
    calc Sa ∘L (R ∘L R) ∘L S0
        = (Sa ∘L R) ∘L (R ∘L S0) := by simp only [comp_assoc]
      _ = R₁ ^ 2 := by
        rw [douglasSigmaAdj_comp_self hR hR₁ hdiff, self_comp_douglasSigma hR hR₁ hdiff,
          sq, mul_def]
  have hR₁_le_R : R₁ ^ 2 ≤ R.modulus ^ 2 := by
    rw [modulus_sq_eq_sq_of_isSelfAdjoint hR, ← sub_nonneg, hdiff]
    exact rankOne_self_nonneg p
  exact le_of_sq_le_sq_of_nonneg hW₁_nonneg R.modulus_nonneg
    (hW₁_sq_le.trans (hR₁_sq_eq.le.trans hR₁_le_R))

/-- Pointwise norm majorization `‖|R|^{1/2} (Σ x)‖ ≤ ‖|R|^{1/2} x‖` deduced from the
Löwner–Heinz square-root inequality. -/
theorem norm_posSqrt_modulus_douglasSigma_le
    {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (x : H) :
    ‖R.modulus.posSqrt (douglasSigma R R₁ x)‖ ≤ ‖R.modulus.posSqrt x‖ := by
  have hle : (R.modulus.posSqrt ∘L douglasSigma R R₁)† ∘L
      (R.modulus.posSqrt ∘L douglasSigma R R₁) ≤
      R.modulus.posSqrt† ∘L R.modulus.posSqrt := by
    have hlhs : (R.modulus.posSqrt ∘L douglasSigma R R₁)† ∘L
        (R.modulus.posSqrt ∘L douglasSigma R R₁) =
        douglasSigmaAdj R R₁ ∘L R.modulus ∘L douglasSigma R R₁ := by
      calc (R.modulus.posSqrt ∘L douglasSigma R R₁)† ∘L
            (R.modulus.posSqrt ∘L douglasSigma R R₁)
          = douglasSigmaAdj R R₁ ∘L (R.modulus.posSqrt ∘L R.modulus.posSqrt) ∘L
              douglasSigma R R₁ := by
            rw [adjoint_comp, adjoint_douglasSigma, adjoint_posSqrt]
            simp only [comp_assoc]
        _ = douglasSigmaAdj R R₁ ∘L R.modulus ∘L douglasSigma R R₁ := by
            rw [posSqrt_comp_posSqrt R.modulus_nonneg]
    rw [hlhs, adjoint_posSqrt, posSqrt_comp_posSqrt R.modulus_nonneg]
    exact douglasSigmaAdj_comp_modulus_comp_douglasSigma_le hR hR₁ hdiff
  exact (forall_norm_le_iff_adjoint_comp_self_le_one
    R.modulus.posSqrt (R.modulus.posSqrt ∘L douglasSigma R R₁)).mpr hle x

/-- When `ker R = ⊥`, `|R|^{1/2}` has trivial kernel. -/
theorem ker_posSqrt_modulus_eq_bot {R : H →L[ℂ] H}
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥) :
    LinearMap.ker (R.modulus.posSqrt : H →ₗ[ℂ] H) = ⊥ := by
  rw [ker_posSqrt R.modulus_nonneg, ker_modulus]
  exact hker

/-- When `ker R = ⊥`, `|R|^{1/2}` has dense range. -/
theorem denseRange_posSqrt_modulus {R : H →L[ℂ] H}
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥) :
    DenseRange R.modulus.posSqrt :=
  denseRange_of_isSelfAdjoint_ker_eq_bot
    (isSelfAdjoint_posSqrt R.modulus) (ker_posSqrt_modulus_eq_bot hker)

/-- Under `R ^ 2 - R₁ ^ 2 = p p†` with self-adjoint `R, R₁`,
`‖modulusSqrtContraction R R₁‖ ≤ 1`. -/
theorem opNorm_modulusSqrtContraction_le_one
    {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) :
    ‖modulusSqrtContraction R R₁‖ ≤ 1 := by
  rw [modulusSqrtContraction_def, LinearIsometryEquiv.norm_map]
  refine (R.modulus.posSqrt ∘L douglasSigma R R₁).norm_factorThru_le zero_le_one fun x ↦ ?_
  rw [one_mul, comp_apply]
  exact norm_posSqrt_modulus_douglasSigma_le hR hR₁ hdiff x

/-- Adjoint intertwining identity `A† ∘L |R|^{1/2} = |R|^{1/2} ∘L Σ`. -/
theorem adjoint_modulusSqrtContraction_comp_posSqrt_modulus
    {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) :
    (modulusSqrtContraction R R₁)† ∘L R.modulus.posSqrt =
      R.modulus.posSqrt ∘L douglasSigma R R₁ := by
  rw [adjoint_modulusSqrtContraction]
  exact (R.modulus.posSqrt ∘L douglasSigma R R₁).factorThru_comp ⟨1, fun x ↦ by
    rw [one_mul, comp_apply]
    exact norm_posSqrt_modulus_douglasSigma_le hR hR₁ hdiff x⟩

/-- Intertwining identity `Σ* ∘L |R|^{1/2} = |R|^{1/2} ∘L A` for
`A = modulusSqrtContraction R R₁`. -/
theorem douglasSigmaAdj_comp_posSqrt_modulus
    {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) :
    douglasSigmaAdj R R₁ ∘L R.modulus.posSqrt =
      R.modulus.posSqrt ∘L modulusSqrtContraction R R₁ := by
  simpa only [adjoint_comp, adjoint_posSqrt, adjoint_modulusSqrtContraction,
    adjoint_douglasSigma, ← modulusSqrtContraction_def] using
    (congrArg ContinuousLinearMap.adjoint
      (adjoint_modulusSqrtContraction_comp_posSqrt_modulus hR hR₁ hdiff)).symm

/-- When `R, R₁` are self-adjoint with `ker R = ⊥` and `R ^ 2 - R₁ ^ 2 = p p†`, any bounded
operator `A` satisfying `Σ* ∘L |R|^{1/2} = |R|^{1/2} ∘L A` equals `modulusSqrtContraction R R₁`. -/
theorem eq_modulusSqrtContraction_of_intertwining
    {R R₁ A : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p)
    (hinter : douglasSigmaAdj R R₁ ∘L R.modulus.posSqrt = R.modulus.posSqrt ∘L A) :
    A = modulusSqrtContraction R R₁ := by
  have hadj : A† ∘L R.modulus.posSqrt =
      (modulusSqrtContraction R R₁)† ∘L R.modulus.posSqrt := by
    have h1 : A† ∘L R.modulus.posSqrt = R.modulus.posSqrt ∘L douglasSigma R R₁ := by
      simpa only [adjoint_comp, adjoint_posSqrt, adjoint_douglasSigmaAdj] using
        (congrArg ContinuousLinearMap.adjoint hinter).symm
    exact h1.trans (adjoint_modulusSqrtContraction_comp_posSqrt_modulus hR hR₁ hdiff).symm
  have heq_adj : A† = (modulusSqrtContraction R R₁)† :=
    eq_of_comp_eq_of_denseRange (denseRange_posSqrt_modulus hker) hadj
  simpa only [adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint heq_adj

/-- **Existence and uniqueness of the modulus square-root intertwining contraction.** For
self-adjoint operators `R, R₁` with `ker R = ⊥` and `R ^ 2 - R₁ ^ 2 = p p†`, there exists a
unique contraction `A` (`‖A‖ ≤ 1`) such that `Σ* ∘L |R|^{1/2} = |R|^{1/2} ∘L A`. -/
theorem existsUnique_contraction_modulus_sqrt_intertwining
    {R R₁ : H →L[ℂ] H} {p : H}
    (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) :
    ∃! A : H →L[ℂ] H,
      ‖A‖ ≤ 1 ∧ douglasSigmaAdj R R₁ ∘L R.modulus.posSqrt = R.modulus.posSqrt ∘L A :=
  ⟨modulusSqrtContraction R R₁,
    ⟨opNorm_modulusSqrtContraction_le_one hR hR₁ hdiff,
      douglasSigmaAdj_comp_posSqrt_modulus hR hR₁ hdiff⟩,
    fun _ ⟨_, hinter⟩ ↦ eq_modulusSqrtContraction_of_intertwining hR hR₁ hker hdiff hinter⟩
end ModulusSqrtContraction

/-! ### Weak asymptotic stability of strict contractions -/

section StrictContractionWeakStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma unitary_pow_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : K ≃ₗᵢ[ℂ] K) (n : ℕ) (z : K) :
    (U.toLinearIsometry.toContinuousLinearMap ^ n) (U z) =
      U ((U.toLinearIsometry.toContinuousLinearMap ^ n) z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    rfl

private lemma norm_unitary_clm_pow_apply {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (U : K ≃ₗᵢ[ℂ] K) (n : ℕ) (z : K) :
    ‖(U.toLinearIsometry.toContinuousLinearMap ^ n) z‖ = ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (U.norm_map _).trans ih

private lemma inner_unitary_clm_pow_map {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (U : K ≃ₗᵢ[ℂ] K) (n : ℕ) (x y : K) :
    ⟪(U.toLinearIsometry.toContinuousLinearMap ^ n) x,
      (U.toLinearIsometry.toContinuousLinearMap ^ n) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (U.inner_map_map _ _).trans ih

private lemma inner_dilation_pow_apply
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : H →L[ℂ] H} (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K)
    (hpow : ∀ n : ℕ, I.toContinuousLinearMap.adjoint ∘L
      (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L I.toContinuousLinearMap = A ^ n)
    (u v : H) (n : ℕ) :
    ⟪I u, (U.toLinearIsometry.toContinuousLinearMap ^ n) (I v)⟫_ℂ = ⟪u, (A ^ n) v⟫_ℂ := by
  calc ⟪I u, (U.toLinearIsometry.toContinuousLinearMap ^ n) (I v)⟫_ℂ
      = ⟪u, I.toContinuousLinearMap.adjoint
          ((U.toLinearIsometry.toContinuousLinearMap ^ n) (I.toContinuousLinearMap v))⟫_ℂ :=
        (adjoint_inner_right I.toContinuousLinearMap u _).symm
    _ = ⟪u, (A ^ n) v⟫_ℂ := by rw [← hpow n]; rfl

private lemma tendsto_inner_unitary_pow_of_wandering
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : K ≃ₗᵢ[ℂ] K) {w : K}
    (hw : ∀ m : ℕ, ⟪w, (U.toLinearIsometry.toContinuousLinearMap ^ (m + 1)) w⟫_ℂ = 0)
    (y : K) :
    Tendsto (fun n : ℕ ↦ ⟪y, (U.toLinearIsometry.toContinuousLinearMap ^ n) w⟫_ℂ)
      atTop (𝓝 0) := by
  let Uc := U.toLinearIsometry.toContinuousLinearMap
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hnorm_ne : ‖w‖ ≠ 0 := hnorm_pos.ne'
    let e : ℕ → K := fun n ↦ ((‖w‖⁻¹ : ℝ) : ℂ) • (Uc ^ n) w
    have horth_lt : ∀ {i j : ℕ}, i < j → ⟪(Uc ^ i) w, (Uc ^ j) w⟫_ℂ = 0 := by
      intro i j hij
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
      have hpow_split : (Uc ^ (i + m + 1)) w = (Uc ^ i) ((Uc ^ (m + 1)) w) := by
        rw [show i + m + 1 = i + (m + 1) by omega, pow_add, mul_apply_eq_comp]
      rw [hpow_split, inner_unitary_clm_pow_map U i w ((Uc ^ (m + 1)) w)]
      exact hw m
    have he : Orthonormal ℂ e := by
      rw [orthonormal_iff_ite]
      intro i j
      split_ifs with hij
      · subst hij
        rw [inner_self_eq_norm_sq_to_K]
        have hn1 : ‖e i‖ = 1 := by
          dsimp only [e]
          rw [norm_smul, norm_unitary_clm_pow_apply U i w, Complex.norm_real,
            Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_ne]
        simp [hn1]
      · simp only [e, inner_smul_left, inner_smul_right]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [horth_lt hlt, mul_zero, mul_zero]
        · have hconj : ⟪(Uc ^ i) w, (Uc ^ j) w⟫_ℂ =
              starRingEnd ℂ ⟪(Uc ^ j) w, (Uc ^ i) w⟫_ℂ := (inner_conj_symm _ _).symm
          rw [hconj, horth_lt hgt, map_zero, mul_zero, mul_zero]
    have hsum : Summable (fun n : ℕ ↦ ‖⟪e n, y⟫_ℂ‖ ^ 2) := he.inner_products_summable y
    have hlim_sq : Tendsto (fun n : ℕ ↦ ‖⟪e n, y⟫_ℂ‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hlim_norm : Tendsto (fun n : ℕ ↦ ‖⟪e n, y⟫_ℂ‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
      simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    have hlim_ey : Tendsto (fun n : ℕ ↦ ⟪e n, y⟫_ℂ) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hlim_norm
    have hlim_ye : Tendsto (fun n : ℕ ↦ ⟪y, e n⟫_ℂ) atTop (𝓝 0) := by
      have hconj := (Complex.continuous_conj.tendsto 0).comp hlim_ey
      simpa only [map_zero, Function.comp_def, inner_conj_symm] using hconj
    have heq : (fun n : ℕ ↦ ⟪y, (Uc ^ n) w⟫_ℂ) = fun n : ℕ ↦ (‖w‖ : ℂ) * ⟪y, e n⟫_ℂ := by
      ext n
      simp only [e, inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hnorm_ne, Complex.ofReal_one, one_mul]
    rw [heq]
    simpa only [mul_zero] using hlim_ye.const_mul (‖w‖ : ℂ)

private lemma isWeaklyAsymptoticallyStable_of_unitary_dilation
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : H →L[ℂ] H} (hA : IsStrictContraction A)
    (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K)
    (hpow : ∀ n : ℕ, I.toContinuousLinearMap.adjoint ∘L
      (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L I.toContinuousLinearMap = A ^ n) :
    IsWeaklyAsymptoticallyStable A := by
  let Uc := U.toLinearIsometry.toContinuousLinearMap
  let Z : Set K := { z : K | ∀ y : K, Tendsto (fun n : ℕ ↦ ⟪y, (Uc ^ n) z⟫_ℂ) atTop (𝓝 0) }
  have hZ_add : ∀ {z₁ z₂ : K}, z₁ ∈ Z → z₂ ∈ Z → z₁ + z₂ ∈ Z := by
    intro z₁ z₂ hz₁ hz₂ y
    simpa only [map_add, inner_add_right, add_zero] using (hz₁ y).add (hz₂ y)
  have hZ_symm : ∀ {z : K}, z ∈ Z → U.symm z ∈ Z := by
    intro z hz y
    rw [← tendsto_add_atTop_iff_nat 1]
    have heq : (fun n : ℕ ↦ ⟪y, (Uc ^ (n + 1)) (U.symm z)⟫_ℂ) =
        fun n : ℕ ↦ ⟪y, (Uc ^ n) z⟫_ℂ := funext fun n ↦ by
      have hstep : (Uc ^ (n + 1)) (U.symm z) = (Uc ^ n) z := by
        rw [pow_succ, mul_apply_eq_comp]
        change (Uc ^ n) (U (U.symm z)) = (Uc ^ n) z
        rw [U.apply_symm_apply]
      rw [hstep]
    rw [heq]
    exact hz y
  have hZ_closed : IsClosed Z := by
    rw [← closure_subset_iff_isClosed]
    intro z hz y
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hδ : 0 < ε / (2 * ‖y‖) := div_pos hε (mul_pos zero_lt_two hy_pos)
      obtain ⟨z', hz'Z, hdist⟩ := Metric.mem_closure_iff.mp hz (ε / (2 * ‖y‖)) hδ
      rw [dist_eq_norm] at hdist
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hz'Z y)) (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_zero_right]
      have hdiff_le : ‖⟪y, (Uc ^ n) z⟫_ℂ - ⟪y, (Uc ^ n) z'⟫_ℂ‖ < ε / 2 := by
        rw [← inner_sub_right, ← map_sub]
        calc ‖⟪y, (Uc ^ n) (z - z')⟫_ℂ‖
            ≤ ‖y‖ * ‖(Uc ^ n) (z - z')‖ := norm_inner_le_norm _ _
          _ = ‖y‖ * ‖z - z'‖ := by rw [norm_unitary_clm_pow_apply U n (z - z')]
          _ < ‖y‖ * (ε / (2 * ‖y‖)) := mul_lt_mul_of_pos_left hdist hy_pos
          _ = ε / 2 := by field_simp [hy_pos.ne']
      have hz'_lt : ‖⟪y, (Uc ^ n) z'⟫_ℂ‖ < ε / 2 := by
        simpa only [dist_zero_right] using hN n hn
      calc ‖⟪y, (Uc ^ n) z⟫_ℂ‖
          = ‖(⟪y, (Uc ^ n) z⟫_ℂ - ⟪y, (Uc ^ n) z'⟫_ℂ) + ⟪y, (Uc ^ n) z'⟫_ℂ‖ := by ring_nf
        _ ≤ ‖⟪y, (Uc ^ n) z⟫_ℂ - ⟪y, (Uc ^ n) z'⟫_ℂ‖ + ‖⟪y, (Uc ^ n) z'⟫_ℂ‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hdiff_le hz'_lt
        _ = ε := add_halves ε
  have hw₁ : ∀ h : H, U (I h) - I (A h) ∈ Z := fun h ↦ by
    refine tendsto_inner_unitary_pow_of_wandering U (fun m ↦ ?_)
    have h1 : ⟪U (I h), (Uc ^ (m + 1)) (U (I h))⟫_ℂ = ⟪h, (A ^ (m + 1)) h⟫_ℂ := by
      rw [unitary_pow_apply U (m + 1) (I h), U.inner_map_map,
        inner_dilation_pow_apply I U hpow h h (m + 1)]
    have h2 : ⟪U (I h), (Uc ^ (m + 1)) (I (A h))⟫_ℂ = ⟪h, (A ^ (m + 1)) h⟫_ℂ := by
      rw [pow_succ', mul_apply_eq_comp]
      change ⟪U (I h), U ((Uc ^ m) (I (A h)))⟫_ℂ = ⟪h, (A ^ (m + 1)) h⟫_ℂ
      rw [U.inner_map_map, inner_dilation_pow_apply I U hpow h (A h) m,
        ← mul_apply_eq_comp, ← pow_succ]
    have h3 : ⟪I (A h), (Uc ^ (m + 1)) (U (I h))⟫_ℂ = ⟪A h, (A ^ (m + 2)) h⟫_ℂ := by
      have hstep : (Uc ^ (m + 1)) (U (I h)) = (Uc ^ (m + 2)) (I h) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, mul_apply_eq_comp]
        rfl
      rw [hstep, inner_dilation_pow_apply I U hpow (A h) h (m + 2)]
    have h4 : ⟪I (A h), (Uc ^ (m + 1)) (I (A h))⟫_ℂ = ⟪A h, (A ^ (m + 2)) h⟫_ℂ := by
      rw [inner_dilation_pow_apply I U hpow (A h) (A h) (m + 1),
        ← mul_apply_eq_comp, ← pow_succ]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4]
    ring
  have hw₂ : ∀ h : H, I h - U (I ((A†) h)) ∈ Z := fun h ↦ by
    refine tendsto_inner_unitary_pow_of_wandering U (fun m ↦ ?_)
    have h1 : ⟪I h, (Uc ^ (m + 1)) (I h)⟫_ℂ = ⟪h, (A ^ (m + 1)) h⟫_ℂ :=
      inner_dilation_pow_apply I U hpow h h (m + 1)
    have h2 : ⟪I h, (Uc ^ (m + 1)) (U (I ((A†) h)))⟫_ℂ = ⟪h, (A ^ (m + 2)) ((A†) h)⟫_ℂ := by
      have hstep : (Uc ^ (m + 1)) (U (I ((A†) h))) = (Uc ^ (m + 2)) (I ((A†) h)) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, mul_apply_eq_comp]
        rfl
      rw [hstep, inner_dilation_pow_apply I U hpow h ((A†) h) (m + 2)]
    have h3 : ⟪U (I ((A†) h)), (Uc ^ (m + 1)) (I h)⟫_ℂ = ⟪h, (A ^ (m + 1)) h⟫_ℂ := by
      rw [pow_succ', mul_apply_eq_comp]
      change ⟪U (I ((A†) h)), U ((Uc ^ m) (I h))⟫_ℂ = ⟪h, (A ^ (m + 1)) h⟫_ℂ
      rw [U.inner_map_map, inner_dilation_pow_apply I U hpow ((A†) h) h m,
        adjoint_inner_left, ← mul_apply_eq_comp, ← pow_succ']
    have h4 : ⟪U (I ((A†) h)), (Uc ^ (m + 1)) (U (I ((A†) h)))⟫_ℂ =
        ⟪h, (A ^ (m + 2)) ((A†) h)⟫_ℂ := by
      rw [unitary_pow_apply U (m + 1) (I ((A†) h)), U.inner_map_map,
        inner_dilation_pow_apply I U hpow ((A†) h) ((A†) h) (m + 1),
        adjoint_inner_left, ← mul_apply_eq_comp, ← pow_succ']
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4]
    ring
  let D : H →L[ℂ] H := 1 - A† ∘L A
  have hID_mem : ∀ h : H, I (D h) ∈ Z := fun h ↦ by
    have hsum_mem : (U (I h) - I (A h)) + (I (A h) - U (I ((A†) (A h)))) ∈ Z :=
      hZ_add (hw₁ h) (hw₂ (A h))
    have hsum_eq : (U (I h) - I (A h)) + (I (A h) - U (I ((A†) (A h)))) = U (I (D h)) := by
      simp only [D, sub_apply, one_apply_eq_self, comp_apply, map_sub]
      abel
    rw [hsum_eq] at hsum_mem
    simpa only [U.symm_apply_apply] using hZ_symm hsum_mem
  have hD_sa : IsSelfAdjoint D :=
    (IsSelfAdjoint.one (H →L[ℂ] H)).sub
      (isSelfAdjoint_iff'.mpr (by rw [adjoint_comp, adjoint_adjoint]))
  have hD_ker : LinearMap.ker (D : H →ₗ[ℂ] H) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, coe_coe] at hx
    have hx_eq : (A†) (A x) = x := (sub_eq_zero.mp hx).symm
    have hnorm_sq : ‖A x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ⟪A x, A x⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [← adjoint_inner_left, hx_eq]
      simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re h1
    have hnorm_eq : ‖A x‖ = ‖x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
    by_contra hx0
    exact (hA.norm_lt hx0).ne hnorm_eq
  have hD_dense : DenseRange D := denseRange_of_isSelfAdjoint_ker_eq_bot hD_sa hD_ker
  have hpre_closed : IsClosed { x : H | I x ∈ Z } := hZ_closed.preimage I.continuous
  have hpre_univ : ∀ x : H, I x ∈ Z := fun x ↦ by
    have hsub : Set.range D ⊆ { x : H | I x ∈ Z } := by
      rintro _ ⟨h, rfl⟩
      exact hID_mem h
    exact closure_minimal hsub hpre_closed (hD_dense x)
  rw [isWeaklyAsymptoticallyStable_iff]
  intro x y
  have hlim := hpre_univ x (I y)
  have heq : (fun n : ℕ ↦ ⟪I y, (Uc ^ n) (I x)⟫_ℂ) = fun n : ℕ ↦ ⟪y, (A ^ n) x⟫_ℂ :=
    funext fun n ↦ inner_dilation_pow_apply I U hpow y x n
  rwa [heq] at hlim

/-- Every strict contraction on a complete complex Hilbert space is weakly asymptotically stable:
`⟪y, (A ^ n) x⟫_ℂ → 0` as `n → ∞` for all `x, y : H`. -/
theorem IsStrictContraction.isWeaklyAsymptoticallyStable
    {A : H →L[ℂ] H} (hA : IsStrictContraction A) :
    IsWeaklyAsymptoticallyStable A := by
  obtain ⟨K, _, _, _, I, U, hpow, _, _⟩ :=
    OperatorDilation.szNagy_unitary_dilation hA.opNorm_le_one
  exact isWeaklyAsymptoticallyStable_of_unitary_dilation hA I U hpow
end StrictContractionWeakStability

end Papers.arxiv_2203_10650

end
