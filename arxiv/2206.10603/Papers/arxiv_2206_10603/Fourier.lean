module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Emanuele Viola, "Quasirandom
   groups enjoy interleaved mixing", arXiv:2206.10603v2, https://arxiv.org/abs/2206.10603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.RepresentationTheory.Compact.DegreeSum
public import TauCeti.RepresentationTheory.Compact.Finite

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.RepresentationTheory.Irreducible

/-!
# Non-Abelian Finite-Group Fourier Analysis and Tensor-Power Parseval Bounds

This module builds the non-abelian Fourier-analytic machinery on finite discrete groups needed
for the proof of interleaved mixing in Derksen–Viola (`arXiv:2206.10603v2`, `viola2023.tex`,
Proof of the statement in the abstract):

1. Identification of the trivial irreducible class `trivialIrrepClass` in `TauCeti.IrrepClass ℂ G`
   and characterization of non-trivial irreducible models (`irrepClass_eq_trivial_iff`).
2. Finite-sum formula for `TauCeti.IrrepModel.fourierOp` applied to a probability mass function
   `Z : PMF G`, evaluation of its trace at the trivial representation, and the Fourier inversion
   error bound `abs_pmf_one_sub_inv_card_le` (Equation (1)).
3. Tensor-power matrix Fourier coefficients `tensorFourierCoeff` and Frobenius squared norm
   `tensorFourierSqNorm` for distributions on `Fin t → G`, together with the orthonormal Bessel
   (Parseval) bound `sum_dim_pow_mul_tensorFourierSqNorm_le`.

## Main declarations

* `Papers.arxiv_2206_10603.trivialIrrepModel`, `Papers.arxiv_2206_10603.trivialIrrepClass`
* `Papers.arxiv_2206_10603.irrepClass_eq_trivial_iff`
* `Papers.arxiv_2206_10603.pmfToContinuous`
* `Papers.arxiv_2206_10603.trace_fourierOp_pmfToContinuous`
* `Papers.arxiv_2206_10603.abs_pmf_one_sub_inv_card_le`
* `Papers.arxiv_2206_10603.tensorFourierCoeff`, `Papers.arxiv_2206_10603.tensorFourierSqNorm`
* `Papers.arxiv_2206_10603.sum_dim_pow_mul_tensorFourierSqNorm_le`

## Source correspondence

* `viola2023.tex` (`arXiv:2206.10603v2`):
  * Equation (1) (lines 190–192): `abs_pmf_one_sub_inv_card_le`.
  * Parseval bound for $\rho^{\otimes t}$ (lines 215–219):
    `sum_dim_pow_mul_tensorFourierSqNorm_le`.
-/

public section

namespace Papers.arxiv_2206_10603

open MeasureTheory
open scoped InnerProductSpace

section TrivialModel

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The canonical `1`-dimensional trivial unitary irreducible model of `G` on
`EuclideanSpace ℂ (Fin 1)`. -/
noncomputable def trivialIrrepModel : TauCeti.IrrepModel ℂ G where
  dim := 1
  rep := _root_.ContRepresentation.trivial ℂ G (EuclideanSpace ℂ (Fin 1))
  continuous_rep := continuous_const
  isUnitary := _root_.ContRepresentation.isUnitary_trivial
  isIrreducible := by
    refine Representation.isIrreducible_of_finrank_eq_one _ ?_
    simp

/-- Canonical trivial irreducible class in `TauCeti.IrrepClass ℂ G`, chosen via the standard
Peter–Weyl skeleton `TauCeti.isIrrepSkeleton_model`. -/
noncomputable def trivialIrrepClass : TauCeti.IrrepClass ℂ G :=
  ((TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq 1 (trivialIrrepModel G).rep
    (trivialIrrepModel G).continuous_rep (trivialIrrepModel G).isUnitary
    (trivialIrrepModel G).isIrreducible).choose

private lemma trivialIrrepClass_spec :
    ∃ e : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv (trivialIrrepModel G).rep =
        (TauCeti.IrrepClass.model (trivialIrrepClass G)).rep :=
  ((TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq 1 (trivialIrrepModel G).rep
    (trivialIrrepModel G).continuous_rep (trivialIrrepModel G).isUnitary
    (trivialIrrepModel G).isIrreducible).choose_spec

variable {G}

private lemma dim_eq_one_of_isIrreducible_of_isTrivial {m : TauCeti.IrrepModel ℂ G}
    (htriv : m.rep.toRepresentation.IsTrivial) : m.dim = 1 := by
  have hpos : 0 < m.dim := m.dim_pos
  by_contra hne1
  have hgt1 : 1 < m.dim := by omega
  let i0 : Fin m.dim := ⟨0, hpos⟩
  let i1 : Fin m.dim := ⟨1, hgt1⟩
  have hi01 : i0 ≠ i1 := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [i0, i1] at hval
  let v0 : EuclideanSpace ℂ (Fin m.dim) := m.basis i0
  let v1 : EuclideanSpace ℂ (Fin m.dim) := m.basis i1
  let S : Subrepresentation m.rep.toRepresentation :=
    { toSubmodule := Submodule.span ℂ {v0}
      apply_mem_toSubmodule := by
        rintro g x hx
        have hact : (m.rep g) x = x := LinearMap.congr_fun (htriv.out g) x
        change (m.rep g) x ∈ Submodule.span ℂ {v0}
        rw [hact]
        exact hx }
  have hneBot : S ≠ ⊥ := by
    intro hbot
    have hv0S : v0 ∈ S := Submodule.subset_span (Set.mem_singleton v0)
    rw [hbot] at hv0S
    have hv0_zero : v0 = 0 := hv0S
    have hnorm := m.basis.orthonormal.norm_eq_one i0
    rw [show m.basis i0 = v0 from rfl, hv0_zero, norm_zero] at hnorm
    norm_num at hnorm
  have hneTop : S ≠ ⊤ := by
    intro htop
    have hv1S : v1 ∈ S := htop ▸ trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv1S
    have h0 : ⟪v0, v1⟫_ℂ = 0 :=
      (orthonormal_iff_ite.mp m.basis.orthonormal i0 i1).trans (ite_eq_right hi01)
    have hc0 : c = 0 := by
      have h1 : ⟪v0, c • v0⟫_ℂ = c := by
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, m.basis.orthonormal.norm_eq_one i0]
        simp
      rw [hc] at h1
      exact h1.symm.trans h0
    have hv1_zero : v1 = 0 := by rw [← hc, hc0, zero_smul]
    have hnorm := m.basis.orthonormal.norm_eq_one i1
    rw [show m.basis i1 = v1 from rfl, hv1_zero, norm_zero] at hnorm
    norm_num at hnorm
  rcases m.isIrreducible.eq_bot_or_eq_top S with h | h
  · exact hneBot h
  · exact hneTop h

/-- The chosen model of `trivialIrrepClass G` has dimension `1`. -/
@[simp]
theorem dim_model_trivialIrrepClass :
    (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim = 1 := by
  obtain ⟨e, -⟩ := trivialIrrepClass_spec G
  have hfin := e.toLinearEquiv.finrank_eq
  simpa [finrank_euclideanSpace_fin] using hfin.symm

/-- The chosen model of `trivialIrrepClass G` acts by the identity operator on every `g : G`. -/
@[simp]
theorem rep_model_trivialIrrepClass (g : G) :
    (TauCeti.IrrepClass.model (trivialIrrepClass G)).rep g = 1 := by
  obtain ⟨e, he⟩ := trivialIrrepClass_spec G
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hgv := congrArg
    (fun π : ContRepresentation ℂ G
        (EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim)) ↦
      π g v)
    he.symm
  have hcongr :
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv (trivialIrrepModel G).rep g v =
        e ((trivialIrrepModel G).rep g (e.symm v)) :=
    ContinuousLinearEquiv.congr_apply e.toContinuousLinearEquiv (trivialIrrepModel G).rep g v
  rw [hcongr, show (trivialIrrepModel G).rep g (e.symm v) = e.symm v from rfl,
    e.apply_symm_apply] at hgv
  exact hgv

/-- A class `i : TauCeti.IrrepClass ℂ G` equals `trivialIrrepClass G` if and only if its chosen
model is a trivial representation. -/
theorem irrepClass_eq_trivial_iff (i : TauCeti.IrrepClass ℂ G) :
    i = trivialIrrepClass G ↔ (TauCeti.IrrepClass.model i).rep.toRepresentation.IsTrivial := by
  constructor
  · rintro rfl
    refine ⟨fun g ↦ LinearMap.ext fun v ↦ ?_⟩
    change (TauCeti.IrrepClass.model (trivialIrrepClass G)).rep g v = v
    rw [rep_model_trivialIrrepClass, one_apply_eq_self]
  · intro htriv
    by_contra hne
    let m := TauCeti.IrrepClass.model i
    have hdim : m.dim = (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim :=
      (dim_eq_one_of_isIrreducible_of_isTrivial htriv).trans dim_model_trivialIrrepClass.symm
    let e : EuclideanSpace ℂ (Fin m.dim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim) :=
      (m.basis.reindex (finCongr hdim)).equiv
        (TauCeti.IrrepClass.model (trivialIrrepClass G)).basis (Equiv.refl _)
    have heq : _root_.ContRepresentation.Equiv m.rep
        (TauCeti.IrrepClass.model (trivialIrrepClass G)).rep := by
      refine _root_.ContRepresentation.Equiv.mk e.toContinuousLinearEquiv fun g ↦ ?_
      ext v j
      have hact : m.rep g v = v := LinearMap.congr_fun (htriv.out g) v
      simp only [ContinuousLinearMap.comp_apply, hact, rep_model_trivialIrrepClass,
        one_apply_eq_self]
    exact ((TauCeti.isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv hne).false heq

end TrivialModel

section FiniteFourier

/-- View a probability mass function `Z : PMF G` as a continuous complex-valued function on the
discrete group `G`. -/
noncomputable def pmfToContinuous {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    (Z : PMF G) : C(G, ℂ) where
  toFun g := ((Z g).toReal : ℂ)
  continuous_toFun := continuous_of_discreteTopology

@[simp]
lemma pmfToContinuous_apply {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    (Z : PMF G) (g : G) :
    pmfToContinuous Z g = ((Z g).toReal : ℂ) := by
  rw [pmfToContinuous]
  rfl

variable {G : Type*} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

lemma sum_toReal_pmf_eq_one {α : Type*} [Fintype α] (Z : PMF α) :
    ∑ a : α, (Z a).toReal = 1 := by
  have htsum : ∑ a : α, Z a = 1 := by
    simpa [tsum_fintype] using Z.tsum_coe
  have hreal : ∑ a : α, (Z a).toReal = (∑ a : α, Z a).toReal :=
    (ENNReal.toReal_sum fun a _ ↦ Z.apply_ne_top a).symm
  rw [hreal, htsum, ENNReal.toReal_one]

/-- Explicit finite-sum formula for `m.fourierOp (pmfToContinuous Z)`. -/
theorem fourierOp_pmfToContinuous_eq (m : TauCeti.IrrepModel ℂ G) (Z : PMF G) :
    m.fourierOp (pmfToContinuous Z) =
      (Fintype.card G : ℝ)⁻¹ • ∑ g : G, ((Z g).toReal : ℂ) • (m.rep g).adjoint := by
  rw [TauCeti.IrrepModel.fourierOp_def, TauCeti.integral_haarProb, Nat.card_eq_fintype_card]
  rfl

/-- Explicit finite-sum trace formula for `m.fourierOp (pmfToContinuous Z)`. -/
theorem trace_fourierOp_pmfToContinuous (m : TauCeti.IrrepModel ℂ G) (Z : PMF G) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
        (m.fourierOp (pmfToContinuous Z)).toLinearMap =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, ((Z g).toReal : ℂ) *
          ∑ i : Fin m.dim, ⟪m.rep g (m.basis i), m.basis i⟫_ℂ := by
  rw [LinearMap.trace_eq_sum_inner _ m.basis, fourierOp_pmfToContinuous_eq]
  have hterm : ∀ i : Fin m.dim,
      ⟪m.basis i,
          (((Fintype.card G : ℝ)⁻¹ •
              ∑ g : G, ((Z g).toReal : ℂ) • (m.rep g).adjoint).toLinearMap)
            (m.basis i)⟫_ℂ =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ g : G, ((Z g).toReal : ℂ) * ⟪m.rep g (m.basis i), m.basis i⟫_ℂ := by
    intro i
    change ⟪m.basis i,
        ((Fintype.card G : ℝ)⁻¹ •
            ∑ g : G, ((Z g).toReal : ℂ) • (m.rep g).adjoint) (m.basis i)⟫_ℂ = _
    rw [smul_apply, ← algebraMap_smul ℂ, sum_apply, inner_smul_right, inner_sum]
    simp only [Complex.coe_algebraMap, Complex.ofReal_inv, Complex.ofReal_natCast,
      smul_apply, inner_smul_right]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    congr 1
    exact ContinuousLinearMap.adjoint_inner_right (m.rep g) (m.basis i) (m.basis i)
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.mul_sum]

/-- At the trivial irreducible representation, the trace of `m.fourierOp Z` is `1 / |G|`. -/
theorem trace_fourierOp_pmfToContinuous_trivial (Z : PMF G) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim))
        ((TauCeti.IrrepClass.model (trivialIrrepClass G)).fourierOp
          (pmfToContinuous Z)).toLinearMap =
      (Fintype.card G : ℂ)⁻¹ := by
  rw [trace_fourierOp_pmfToContinuous]
  have hinner : ∀ g : G,
      ∑ i : Fin (TauCeti.IrrepClass.model (trivialIrrepClass G)).dim,
        ⟪(TauCeti.IrrepClass.model (trivialIrrepClass G)).rep g
            ((TauCeti.IrrepClass.model (trivialIrrepClass G)).basis i),
          (TauCeti.IrrepClass.model (trivialIrrepClass G)).basis i⟫_ℂ = 1 := by
    intro g
    rw [rep_model_trivialIrrepClass]
    simp [dim_model_trivialIrrepClass, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      (TauCeti.IrrepClass.model (trivialIrrepClass G)).basis.orthonormal.norm_eq_one]
  simp_rw [hinner, mul_one]
  have hsum : ∑ g : G, ((Z g).toReal : ℂ) = 1 := by
    have hs := sum_toReal_pmf_eq_one Z
    exact_mod_cast hs
  rw [hsum, mul_one]

/-- Fourier inversion error bound (Equation (1), `viola2023.tex` lines 190–192): for any probability
distribution `Z` on a finite discrete group `G`,
`|(Z 1).toReal - 1 / |G|| ≤ ∑_{ρ ≠ 1} d_ρ ‖tr(Ẑ(ρ))‖`. -/
theorem abs_pmf_one_sub_inv_card_le (Z : PMF G) :
    |(Z 1).toReal - (Fintype.card G : ℝ)⁻¹| ≤
      ∑' i : TauCeti.IrrepClass ℂ G,
        @ite _ (i = trivialIrrepClass G) (Classical.propDecidable _) 0
          (((TauCeti.IrrepClass.model i).dim : ℝ) *
            ‖LinearMap.trace ℂ _
              ((TauCeti.IrrepClass.model i).fourierOp (pmfToContinuous Z)).toLinearMap‖) := by
  classical
  have _ : Finite (TauCeti.IrrepClass ℂ G) := TauCeti.finite_irrepClass ℂ G
  let _ : Fintype (TauCeti.IrrepClass ℂ G) := Fintype.ofFinite _
  rw [tsum_eq_sum (s := Finset.univ) fun i hi ↦ (hi (Finset.mem_univ i)).elim,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (trivialIrrepClass G))]
  simp only [↓reduceIte, add_zero]
  have herase :
      (∑ i ∈ (Finset.univ : Finset (TauCeti.IrrepClass ℂ G)).erase (trivialIrrepClass G),
          @ite _ (i = trivialIrrepClass G) (Classical.propDecidable _) (0 : ℝ)
            (((TauCeti.IrrepClass.model i).dim : ℝ) *
              ‖LinearMap.trace ℂ _
                ((TauCeti.IrrepClass.model i).fourierOp (pmfToContinuous Z)).toLinearMap‖)) =
        ∑ i ∈ (Finset.univ : Finset (TauCeti.IrrepClass ℂ G)).erase (trivialIrrepClass G),
          ((TauCeti.IrrepClass.model i).dim : ℝ) *
            ‖LinearMap.trace ℂ _
              ((TauCeti.IrrepClass.model i).fourierOp (pmfToContinuous Z)).toLinearMap‖ :=
    Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
  rw [herase]
  have hinv := TauCeti.fourierSynthesis_fourierOp_eq
    (TauCeti.isIrrepSkeleton_model ℂ G) Finset.univ (pmfToContinuous Z)
    (fun i _ ↦ Finset.mem_univ i)
  have h1 := congrArg (fun f : C(G, ℂ) ↦ f 1) hinv
  rw [TauCeti.fourierSynthesis_apply, pmfToContinuous_apply] at h1
  have hcomp : ∀ i : TauCeti.IrrepClass ℂ G,
      ((TauCeti.IrrepClass.model i).rep 1 ∘L
        (TauCeti.IrrepClass.model i).fourierOp (pmfToContinuous Z)) =
      (TauCeti.IrrepClass.model i).fourierOp (pmfToContinuous Z) := fun i ↦
    ContinuousLinearMap.ext fun v ↦ by
      rw [ContinuousLinearMap.comp_apply, map_one, one_apply_eq_self]
  simp_rw [hcomp] at h1
  have hsplit :
      ∑ i : TauCeti.IrrepClass ℂ G,
          ((TauCeti.IrrepClass.model i).dim : ℂ) *
            LinearMap.trace ℂ _
              ((TauCeti.IrrepClass.model i).fourierOp (pmfToContinuous Z)).toLinearMap =
        (Fintype.card G : ℂ)⁻¹ +
          ∑ i ∈ Finset.univ.erase (trivialIrrepClass G),
            ((TauCeti.IrrepClass.model i).dim : ℂ) *
              LinearMap.trace ℂ _
                ((TauCeti.IrrepClass.model i).fourierOp (pmfToContinuous Z)).toLinearMap := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (trivialIrrepClass G)),
      trace_fourierOp_pmfToContinuous_trivial, dim_model_trivialIrrepClass, Nat.cast_one, one_mul]
  rw [hsplit] at h1
  have hsub : ((Z 1).toReal : ℂ) - (Fintype.card G : ℂ)⁻¹ =
      ∑ i ∈ Finset.univ.erase (trivialIrrepClass G),
        ((TauCeti.IrrepClass.model i).dim : ℂ) *
          LinearMap.trace ℂ _
            ((TauCeti.IrrepClass.model i).fourierOp (pmfToContinuous Z)).toLinearMap := by
    exact sub_eq_of_eq_add' h1.symm
  have hnorm : |(Z 1).toReal - (Fintype.card G : ℝ)⁻¹| =
      ‖((Z 1).toReal : ℂ) - (Fintype.card G : ℂ)⁻¹‖ := by
    calc
      |(Z 1).toReal - (Fintype.card G : ℝ)⁻¹|
          = ‖(((Z 1).toReal - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((Z 1).toReal : ℂ) - (Fintype.card G : ℂ)⁻¹‖ := by
        push_cast
        rfl
  rw [hnorm, hsub]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_mul, Complex.norm_natCast]

end FiniteFourier

section TensorFourier

variable {G : Type*} [Group G] [Fintype G] [TopologicalSpace G]

/-- Matrix coefficient of the tensor-power Fourier transform `X̂(m^{\otimes t})` of a distribution
`X : PMF (Fin t → G)` at multi-indices `a, b : Fin t → Fin m.dim`. -/
noncomputable def tensorFourierCoeff (m : TauCeti.IrrepModel ℂ G) (t : ℕ)
    (X : PMF (Fin t → G)) (a b : Fin t → Fin m.dim) : ℂ :=
  ((Fintype.card G : ℝ) ^ t : ℂ)⁻¹ *
    ∑ h : Fin t → G, ((X h).toReal : ℂ) *
      ∏ k : Fin t, ⟪m.rep (h k) (m.basis (b k)), m.basis (a k)⟫_ℂ

/-- Definitional unfolding of `tensorFourierCoeff`. -/
theorem tensorFourierCoeff_def (m : TauCeti.IrrepModel ℂ G) (t : ℕ)
    (X : PMF (Fin t → G)) (a b : Fin t → Fin m.dim) :
    tensorFourierCoeff m t X a b =
      ((Fintype.card G : ℝ) ^ t : ℂ)⁻¹ *
        ∑ h : Fin t → G, ((X h).toReal : ℂ) *
          ∏ k : Fin t, ⟪m.rep (h k) (m.basis (b k)), m.basis (a k)⟫_ℂ := by
  rw [tensorFourierCoeff]

/-- Squared Hilbert–Schmidt (Frobenius) norm `|X̂(m^{\otimes t})|_2^2` of the tensor-power
Fourier transform. -/
noncomputable def tensorFourierSqNorm (m : TauCeti.IrrepModel ℂ G) (t : ℕ)
    (X : PMF (Fin t → G)) : ℝ :=
  ∑ a : Fin t → Fin m.dim, ∑ b : Fin t → Fin m.dim, ‖tensorFourierCoeff m t X a b‖ ^ 2

/-- Definitional unfolding of `tensorFourierSqNorm`. -/
theorem tensorFourierSqNorm_def (m : TauCeti.IrrepModel ℂ G) (t : ℕ) (X : PMF (Fin t → G)) :
    tensorFourierSqNorm m t X =
      ∑ a : Fin t → Fin m.dim, ∑ b : Fin t → Fin m.dim, ‖tensorFourierCoeff m t X a b‖ ^ 2 := by
  rw [tensorFourierSqNorm]

lemma tensorFourierSqNorm_nonneg (m : TauCeti.IrrepModel ℂ G) (t : ℕ) (X : PMF (Fin t → G)) :
    0 ≤ tensorFourierSqNorm m t X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Orthonormality of normalized diagonal tensor-power matrix coefficients in
`EuclideanSpace ℂ (Fin t → G)`. -/
private lemma orthonormal_tensorMatrixCoeff [DiscreteTopology G] {t : ℕ} (ht : 0 < t) :
    Orthonormal ℂ (fun x : Σ i : TauCeti.IrrepClass ℂ G,
        (Fin t → Fin (TauCeti.IrrepClass.model i).dim) ×
          (Fin t → Fin (TauCeti.IrrepClass.model i).dim) ↦
      (WithLp.toLp 2 fun h : Fin t → G ↦
        ((Real.sqrt (((TauCeti.IrrepClass.model x.1).dim : ℝ) ^ t /
            (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ) *
          ∏ k : Fin t, ⟪(TauCeti.IrrepClass.model x.1).basis (x.2.1 k),
            (TauCeti.IrrepClass.model x.1).rep (h k)
              ((TauCeti.IrrepClass.model x.1).basis (x.2.2 k))⟫_ℂ)) := by
  classical
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  rw [orthonormal_iff_ite]
  rintro ⟨i, a, b⟩ ⟨j, a', b'⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  dsimp only
  have hprod_sum :
      ∑ h : Fin t → G,
        (starRingEnd ℂ)
          (((Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t /
              (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ) *
            ∏ k : Fin t, ⟪(TauCeti.IrrepClass.model i).basis (a k),
              (TauCeti.IrrepClass.model i).rep (h k)
                ((TauCeti.IrrepClass.model i).basis (b k))⟫_ℂ) *
          (((Real.sqrt (((TauCeti.IrrepClass.model j).dim : ℝ) ^ t /
              (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ) *
            ∏ k : Fin t, ⟪(TauCeti.IrrepClass.model j).basis (a' k),
              (TauCeti.IrrepClass.model j).rep (h k)
                ((TauCeti.IrrepClass.model j).basis (b' k))⟫_ℂ) =
      (((Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t /
            (Fintype.card G : ℝ) ^ t) *
          Real.sqrt (((TauCeti.IrrepClass.model j).dim : ℝ) ^ t /
            (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ)) *
        (Fintype.card G : ℂ) ^ t *
          ∏ k : Fin t, ((Fintype.card G : ℂ)⁻¹ *
            ∑ g : G,
              (starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model i).basis (a k),
                (TauCeti.IrrepClass.model i).rep g
                  ((TauCeti.IrrepClass.model i).basis (b k))⟫_ℂ *
                ⟪(TauCeti.IrrepClass.model j).basis (a' k),
                  (TauCeti.IrrepClass.model j).rep g
                    ((TauCeti.IrrepClass.model j).basis (b' k))⟫_ℂ) := by
    have hfactor : ∀ h : Fin t → G,
        (starRingEnd ℂ)
          (((Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t /
              (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ) *
            ∏ k : Fin t, ⟪(TauCeti.IrrepClass.model i).basis (a k),
              (TauCeti.IrrepClass.model i).rep (h k)
                ((TauCeti.IrrepClass.model i).basis (b k))⟫_ℂ) *
          (((Real.sqrt (((TauCeti.IrrepClass.model j).dim : ℝ) ^ t /
              (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ) *
            ∏ k : Fin t, ⟪(TauCeti.IrrepClass.model j).basis (a' k),
              (TauCeti.IrrepClass.model j).rep (h k)
                ((TauCeti.IrrepClass.model j).basis (b' k))⟫_ℂ) =
        (((Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t /
              (Fintype.card G : ℝ) ^ t) *
            Real.sqrt (((TauCeti.IrrepClass.model j).dim : ℝ) ^ t /
              (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ)) *
          ∏ k : Fin t,
            ((starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model i).basis (a k),
                (TauCeti.IrrepClass.model i).rep (h k)
                  ((TauCeti.IrrepClass.model i).basis (b k))⟫_ℂ *
              ⟪(TauCeti.IrrepClass.model j).basis (a' k),
                (TauCeti.IrrepClass.model j).rep (h k)
                  ((TauCeti.IrrepClass.model j).basis (b' k))⟫_ℂ) := by
      intro h
      rw [map_mul, Complex.conj_ofReal, map_prod, Complex.ofReal_mul, mul_mul_mul_comm,
        ← Finset.prod_mul_distrib]
    simp_rw [hfactor, ← Finset.mul_sum]
    have hps := Fintype.prod_sum
      (fun (k : Fin t) (g : G) ↦
        (starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model i).basis (a k),
            (TauCeti.IrrepClass.model i).rep g
              ((TauCeti.IrrepClass.model i).basis (b k))⟫_ℂ *
          ⟪(TauCeti.IrrepClass.model j).basis (a' k),
            (TauCeti.IrrepClass.model j).rep g
              ((TauCeti.IrrepClass.model j).basis (b' k))⟫_ℂ)
    have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hGt : (Fintype.card G : ℂ) ^ t ≠ 0 := pow_ne_zero t hG
    rw [← hps]
    symm
    calc
      _ = (((Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t /
                (Fintype.card G : ℝ) ^ t) *
              Real.sqrt (((TauCeti.IrrepClass.model j).dim : ℝ) ^ t /
                (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ)) *
            ((Fintype.card G : ℂ) ^ t * ((Fintype.card G : ℂ) ^ t)⁻¹) *
            ∏ k : Fin t, ∑ g : G,
              (starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model i).basis (a k),
                  (TauCeti.IrrepClass.model i).rep g
                    ((TauCeti.IrrepClass.model i).basis (b k))⟫_ℂ *
                ⟪(TauCeti.IrrepClass.model j).basis (a' k),
                  (TauCeti.IrrepClass.model j).rep g
                    ((TauCeti.IrrepClass.model j).basis (b' k))⟫_ℂ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, inv_pow]
          ring
      _ = _ := by rw [mul_inv_cancel₀ hGt, mul_one]
  have hcomm :
      (∑ i_1 : Fin t → G,
          (((Real.sqrt (((TauCeti.IrrepClass.model j).dim : ℝ) ^ t /
                (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ) *
              ∏ k : Fin t, ⟪(TauCeti.IrrepClass.model j).basis (a' k),
                (TauCeti.IrrepClass.model j).rep (i_1 k)
                  ((TauCeti.IrrepClass.model j).basis (b' k))⟫_ℂ) *
            star
              (((Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t /
                    (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ) *
                ∏ k : Fin t, ⟪(TauCeti.IrrepClass.model i).basis (a k),
                  (TauCeti.IrrepClass.model i).rep (i_1 k)
                    ((TauCeti.IrrepClass.model i).basis (b k))⟫_ℂ)) =
        ∑ h : Fin t → G,
          (starRingEnd ℂ)
            (((Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t /
                (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ) *
              ∏ k : Fin t, ⟪(TauCeti.IrrepClass.model i).basis (a k),
                (TauCeti.IrrepClass.model i).rep (h k)
                  ((TauCeti.IrrepClass.model i).basis (b k))⟫_ℂ) *
            (((Real.sqrt (((TauCeti.IrrepClass.model j).dim : ℝ) ^ t /
                (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ) *
              ∏ k : Fin t, ⟪(TauCeti.IrrepClass.model j).basis (a' k),
                (TauCeti.IrrepClass.model j).rep (h k)
                  ((TauCeti.IrrepClass.model j).basis (b' k))⟫_ℂ) := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [RCLike.star_def, mul_comm]
  simp only [Pi.star_apply]
  rw [hcomm, hprod_sum]
  rcases eq_or_ne i j with rfl | hij
  · have hschur : ∀ k : Fin t,
        (Fintype.card G : ℂ)⁻¹ *
          ∑ g : G,
            (starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model i).basis (a k),
                (TauCeti.IrrepClass.model i).rep g
                  ((TauCeti.IrrepClass.model i).basis (b k))⟫_ℂ *
              ⟪(TauCeti.IrrepClass.model i).basis (a' k),
                (TauCeti.IrrepClass.model i).rep g
                  ((TauCeti.IrrepClass.model i).basis (b' k))⟫_ℂ =
          ((TauCeti.IrrepClass.model i).dim : ℂ)⁻¹ *
            ((if b k = b' k then (1 : ℂ) else 0) * (if a k = a' k then (1 : ℂ) else 0)) := by
      intro k
      have hs := _root_.ContRepresentation.schur_orthogonality_basis_sum
        (TauCeti.IrrepClass.model i).rep (TauCeti.IrrepClass.model i).isUnitary
        (TauCeti.IrrepClass.model i).isIrreducible (TauCeti.IrrepClass.model i).basis
        (a k) (b k) (a' k) (b' k)
      have hconj := congrArg (starRingEnd ℂ) hs
      simp only [map_mul, map_inv₀, map_natCast, map_sum, apply_ite (starRingEnd ℂ),
        map_one, map_zero, RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj
      have hswap : ∀ g : G,
          (starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model i).basis (a k),
              (TauCeti.IrrepClass.model i).rep g
                ((TauCeti.IrrepClass.model i).basis (b k))⟫_ℂ *
            ⟪(TauCeti.IrrepClass.model i).basis (a' k),
              (TauCeti.IrrepClass.model i).rep g
                ((TauCeti.IrrepClass.model i).basis (b' k))⟫_ℂ =
          ⟪(TauCeti.IrrepClass.model i).rep g ((TauCeti.IrrepClass.model i).basis (b k)),
              (TauCeti.IrrepClass.model i).basis (a k)⟫_ℂ *
            (starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model i).rep g
                ((TauCeti.IrrepClass.model i).basis (b' k)),
              (TauCeti.IrrepClass.model i).basis (a' k)⟫_ℂ := by
        intro g
        rw [inner_conj_symm, inner_conj_symm ((TauCeti.IrrepClass.model i).basis (a' k))]
      simp_rw [hswap]
      simpa [Nat.card_eq_fintype_card, inner_conj_symm, mul_comm] using hconj
    simp_rw [hschur, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, inv_pow]
    have hdim_pos : (0 : ℝ) < (TauCeti.IrrepClass.model i).dim :=
      Nat.cast_pos.mpr (TauCeti.IrrepClass.model i).dim_pos
    have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    have hratio :
        Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t / (Fintype.card G : ℝ) ^ t) *
          Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t / (Fintype.card G : ℝ) ^ t) =
        ((TauCeti.IrrepClass.model i).dim : ℝ) ^ t / (Fintype.card G : ℝ) ^ t :=
      Real.mul_self_sqrt (by positivity)
    rw [hratio, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
    have hdim_ne : (((TauCeti.IrrepClass.model i).dim : ℂ) ^ t) ≠ 0 :=
      pow_ne_zero t (Nat.cast_ne_zero.mpr (TauCeti.IrrepClass.model i).dim_pos.ne')
    have hG_ne : ((Fintype.card G : ℂ) ^ t) ≠ 0 :=
      pow_ne_zero t (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [← mul_assoc, div_mul_cancel₀ _ hG_ne, mul_inv_cancel₀ hdim_ne, one_mul]
    split_ifs with heq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sigma.ext_iff.mp heq).2.eq
      simp
    · by_cases ha : a = a'
      · have hb : b ≠ b' := fun h ↦ heq (by subst ha; subst h; rfl)
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
        have hzero : ∏ x : Fin t, (if b x = b' x then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
        rw [hzero, zero_mul]
      · obtain ⟨k, hk⟩ := Function.ne_iff.mp ha
        have hzero : ∏ x : Fin t, (if a x = a' x then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
        rw [hzero, mul_zero]
  · have hkne : (⟨i, (a, b)⟩ : Σ r : TauCeti.IrrepClass ℂ G,
        (Fin t → Fin (TauCeti.IrrepClass.model r).dim) ×
          (Fin t → Fin (TauCeti.IrrepClass.model r).dim)) ≠ ⟨j, (a', b')⟩ := by
      intro h; exact hij (congrArg Sigma.fst h)
    rw [ite_eq_right hkne]
    let k0 : Fin t := ⟨0, ht⟩
    have hzero :
        (Fintype.card G : ℂ)⁻¹ *
          ∑ g : G,
            (starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model i).basis (a k0),
                (TauCeti.IrrepClass.model i).rep g
                  ((TauCeti.IrrepClass.model i).basis (b k0))⟫_ℂ *
              ⟪(TauCeti.IrrepClass.model j).basis (a' k0),
                (TauCeti.IrrepClass.model j).rep g
                  ((TauCeti.IrrepClass.model j).basis (b' k0))⟫_ℂ = 0 := by
      have hs := _root_.ContRepresentation.schur_orthogonality_sum
        (TauCeti.IrrepClass.model j).rep (TauCeti.IrrepClass.model i).rep
        (TauCeti.IrrepClass.model i).isUnitary (TauCeti.IrrepClass.model j).isIrreducible
        (TauCeti.IrrepClass.model i).isIrreducible
        ((TauCeti.isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv hij.symm)
        ((TauCeti.IrrepClass.model j).basis (b' k0))
        ((TauCeti.IrrepClass.model j).basis (a' k0))
        ((TauCeti.IrrepClass.model i).basis (b k0))
        ((TauCeti.IrrepClass.model i).basis (a k0))
      have hswap : ∀ g : G,
          (starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model i).basis (a k0),
              (TauCeti.IrrepClass.model i).rep g
                ((TauCeti.IrrepClass.model i).basis (b k0))⟫_ℂ *
            ⟪(TauCeti.IrrepClass.model j).basis (a' k0),
              (TauCeti.IrrepClass.model j).rep g
                ((TauCeti.IrrepClass.model j).basis (b' k0))⟫_ℂ =
          (starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model j).rep g
                ((TauCeti.IrrepClass.model j).basis (b' k0)),
              (TauCeti.IrrepClass.model j).basis (a' k0)⟫_ℂ *
            ⟪(TauCeti.IrrepClass.model i).rep g ((TauCeti.IrrepClass.model i).basis (b k0)),
              (TauCeti.IrrepClass.model i).basis (a k0)⟫_ℂ := by
        intro g
        rw [inner_conj_symm, inner_conj_symm, mul_comm]
      simp_rw [hswap]
      simpa [Nat.card_eq_fintype_card] using hs
    rw [Finset.prod_eq_zero (Finset.mem_univ k0) hzero, mul_zero]

/-- Bessel / Parseval inequality for diagonal tensor-power representations on `G^t`
(`viola2023.tex`, lines 215–219): for `0 < t` and any distribution `X : PMF (Fin t → G)`,
`∑_{ρ} d_ρ^t |X̂(ρ^{\otimes t})|_2^2 ≤ E_{h ∈ G^t} X(h)^2`. -/
theorem sum_dim_pow_mul_tensorFourierSqNorm_le [DiscreteTopology G]
    {t : ℕ} (ht : 0 < t) (X : PMF (Fin t → G)) :
    ∑' i : TauCeti.IrrepClass ℂ G,
        ((TauCeti.IrrepClass.model i).dim : ℝ) ^ t *
          tensorFourierSqNorm (TauCeti.IrrepClass.model i) t X ≤
      ((Fintype.card G : ℝ) ^ t)⁻¹ * ∑ h : Fin t → G, (X h).toReal ^ 2 := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : Finite (TauCeti.IrrepClass ℂ G) := TauCeti.finite_irrepClass ℂ G
  let _ : Fintype (TauCeti.IrrepClass ℂ G) := Fintype.ofFinite _
  rw [tsum_eq_sum (s := Finset.univ) fun i hi ↦ (hi (Finset.mem_univ i)).elim]
  let Φ : (Σ i : TauCeti.IrrepClass ℂ G,
      (Fin t → Fin (TauCeti.IrrepClass.model i).dim) ×
        (Fin t → Fin (TauCeti.IrrepClass.model i).dim)) → EuclideanSpace ℂ (Fin t → G) :=
    fun x ↦ WithLp.toLp 2 fun h : Fin t → G ↦
      ((Real.sqrt (((TauCeti.IrrepClass.model x.1).dim : ℝ) ^ t /
          (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ) *
        ∏ k : Fin t, ⟪(TauCeti.IrrepClass.model x.1).basis (x.2.1 k),
          (TauCeti.IrrepClass.model x.1).rep (h k)
            ((TauCeti.IrrepClass.model x.1).basis (x.2.2 k))⟫_ℂ
  have horth : Orthonormal ℂ Φ := orthonormal_tensorMatrixCoeff ht
  let xVec : EuclideanSpace ℂ (Fin t → G) := WithLp.toLp 2 fun h ↦ ((X h).toReal : ℂ)
  have hbessel := horth.sum_inner_products_le (s := Finset.univ) xVec
  have hinner_eq : ∀ y : (Σ i : TauCeti.IrrepClass ℂ G,
      (Fin t → Fin (TauCeti.IrrepClass.model i).dim) ×
        (Fin t → Fin (TauCeti.IrrepClass.model i).dim)),
      ‖⟪Φ y, xVec⟫_ℂ‖ ^ 2 =
        ((Fintype.card G : ℝ) ^ t) * (((TauCeti.IrrepClass.model y.1).dim : ℝ) ^ t) *
          ‖tensorFourierCoeff (TauCeti.IrrepClass.model y.1) t X y.2.1 y.2.2‖ ^ 2 := by
    rintro ⟨i, a, b⟩
    have hinner : ⟪Φ ⟨i, (a, b)⟩, xVec⟫_ℂ =
        ((Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t *
            (Fintype.card G : ℝ) ^ t) : ℝ) : ℂ) *
          tensorFourierCoeff (TauCeti.IrrepClass.model i) t X a b := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      dsimp only [Φ, xVec]
      rw [tensorFourierCoeff_def, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp only [Pi.star_apply, RCLike.star_def, map_mul, Complex.conj_ofReal, map_prod]
      have hprod :
          (∏ k : Fin t, (starRingEnd ℂ) ⟪(TauCeti.IrrepClass.model i).basis (a k),
            (TauCeti.IrrepClass.model i).rep (h k)
              ((TauCeti.IrrepClass.model i).basis (b k))⟫_ℂ) =
          ∏ k : Fin t, ⟪(TauCeti.IrrepClass.model i).rep (h k)
              ((TauCeti.IrrepClass.model i).basis (b k)),
            (TauCeti.IrrepClass.model i).basis (a k)⟫_ℂ :=
        Finset.prod_congr rfl fun k _ ↦ inner_conj_symm _ _
      rw [hprod]
      have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ t :=
        pow_pos (Nat.cast_pos.mpr Fintype.card_pos) t
      have hdim_nonneg : (0 : ℝ) ≤ ((TauCeti.IrrepClass.model i).dim : ℝ) ^ t := by positivity
      have hsqrt_eq :
          Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t / (Fintype.card G : ℝ) ^ t) =
            Real.sqrt (((TauCeti.IrrepClass.model i).dim : ℝ) ^ t * (Fintype.card G : ℝ) ^ t) *
              ((Fintype.card G : ℝ) ^ t)⁻¹ := by
        rw [Real.sqrt_div hdim_nonneg, Real.sqrt_mul hdim_nonneg, div_eq_mul_inv, mul_assoc]
        congr 1
        rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hG_pos.ne', eq_comm,
          inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hG_pos).ne', Real.mul_self_sqrt hG_pos.le]
      rw [hsqrt_eq]
      push_cast
      ring
    rw [hinner, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hnorm_x : ‖xVec‖ ^ 2 = ∑ h : Fin t → G, (X h).toReal ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp [xVec]
  have hGt_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ t :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) t
  have hsum_eq :
      ∑ y : (Σ i : TauCeti.IrrepClass ℂ G,
          (Fin t → Fin (TauCeti.IrrepClass.model i).dim) ×
            (Fin t → Fin (TauCeti.IrrepClass.model i).dim)),
        ‖⟪Φ y, xVec⟫_ℂ‖ ^ 2 =
      ((Fintype.card G : ℝ) ^ t) *
        ∑ i : TauCeti.IrrepClass ℂ G,
          ((TauCeti.IrrepClass.model i).dim : ℝ) ^ t *
            tensorFourierSqNorm (TauCeti.IrrepClass.model i) t X := by
    simp_rw [hinner_eq, Fintype.sum_sigma, Fintype.sum_prod_type, tensorFourierSqNorm_def,
      mul_assoc, ← Finset.mul_sum]
  rw [hsum_eq, hnorm_x] at hbessel
  exact (le_inv_mul_iff₀ hGt_pos).mpr (by simpa [mul_comm] using hbessel)

end TensorFourier

end Papers.arxiv_2206_10603
