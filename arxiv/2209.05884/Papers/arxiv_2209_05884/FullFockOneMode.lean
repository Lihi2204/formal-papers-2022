module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "On the
   Thermodynamics of the q-Particles", arXiv:2209.05884 (v1), https://arxiv.org/abs/2209.05884v1,
   DOI: https://doi.org/10.3390/e24020159. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FockSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Papers.arxiv_2209_05884.Defs

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Full Fock Grand Canonical Hamiltonian, Bounds, Low-Density Limit, and One-Mode Model

Formalizes Sections 2 and 3 of Ciolli and Fidaleo (*On the Thermodynamics of the $q$-Particles*,
`arXiv:2209.05884v1`, `main.tex:485-620`):

1. Diagonal self-adjoint operators (`diagPMap`, `natSeqOp`), nonnegativity, compact resolvent.
2. Proposition 2.1 Fermi/Bose upper bounds and $C^\infty$ parameter smoothness.
3. Full Fock Hilbert space completion `FullFockHilbert ℋ`, grand canonical Hamiltonian
   $K = \mathrm{d}\Gamma(H) - \mu N$, and Gibbs-paradox formulas `\eqref{gfip0}`-`\eqref{gfipp}`.
4. Low-density $(Z_q(\beta, z) - 1)/z \to \zeta(\beta)$ and $Z_q / Z_0 \to 1$ as $z \to 0^+$.
5. One-mode model $H = \varepsilon_0 I$ on `ℂ` (`\eqref{occq}`-`\eqref{occq1}`) and uniqueness.

## Main declarations

* `diagPMap`, `isSelfAdjoint_diagPMap`, `hasCompactResolvent_diagPMap`, `natSeqOp`: diagonal
  self-adjoint operators from a `HilbertBasis` and on `ℓ²(ℕ, ℂ)`.
* `grandPartitionFermi_le`, `grandPartitionBose_le`, `contDiff_partitionFunc_perturbEigenvalue`,
  `hasDerivAt_partitionFunc_beta`, `contDiffOn_grandPartition_z`: Prop. 2.1 and $C^\infty$
  smoothness.
* `FullFockHilbert`, `fullFockHilbertBasis`, `fullGrandCanonicalHam`,
  `isGibbsTraceClass_fullGrandCanonicalHam_iff`, `partitionFunc_fullGrandCanonicalHam_eq_inv`,
  `tsum_partitionFunc_pow_div_factorial_eq_boltzmann`: full Fock $K$ and `\eqref{gfip0}`-`p`.
* `tendsto_grandPartition_sub_one_div_nhdsGT_zero`,
  `tendsto_grandPartition_div_boltzmann_nhdsGT_zero`: low-density limit $z \to 0^+$.
* `oneModeHamiltonian`, `hasDerivAt_log_grandPartition_oneMode`,
  `mul_deriv_log_grandPartition_oneMode_eq_occNumSingle`,
  `exists_pos_mul_grandPartition_oneMode_of_deriv_log_eq`: one-mode model and uniqueness.

## Source correspondence

* Section 2 (`main.tex:485-576`): Prop. 2.1, smoothness,
  `\eqref{gfip0}`-`\eqref{gfipp}`, low-density asymptotics.
* Section 3 (`main.tex:577-620`): one-mode model (`\eqref{occq}`-`\eqref{occq1}`), uniqueness.

## Formalization Notes

None for Sections 2 and 3.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology InnerProductSpace
open scoped LinearPMap ENNReal lp

namespace Papers.arxiv_2209_05884

/-! ### Part 1: Diagonal Self-Adjoint Operators from a Hilbert Basis -/

section DiagPMap

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma memℓp_diagPMap_iff (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) (x : E) :
    Memℓp (fun i : ι => (Λ i : ℂ) * e.repr x i) 2 ↔
      Summable fun i : ι => (Λ i * ‖e.repr x i‖) ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact summable_congr fun i => by simp [ENNReal.toReal_ofNat, mul_pow]

/-- Maximal domain `{x : E | Summable (fun i => (Λ i * ‖e.repr x i‖) ^ 2)}` of `diagPMap e Λ`.
-/
@[expose]
def diagPMapDomain (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) : Submodule ℂ E where
  carrier := {x : E | Summable fun i : ι => (Λ i * ‖e.repr x i‖) ^ 2}
  zero_mem' := by simp
  add_mem' {x y} hx hy := ((hx.mul_left 2).add (hy.mul_left 2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) fun i => by
      have hna : ‖e.repr (x + y) i‖ ≤ ‖e.repr x i‖ + ‖e.repr y i‖ := by
        simpa [map_add] using norm_add_le (e.repr x i) (e.repr y i)
      have hsq : ‖e.repr (x + y) i‖ ^ 2 ≤ 2 * ‖e.repr x i‖ ^ 2 + 2 * ‖e.repr y i‖ ^ 2 := by
        nlinarith [norm_nonneg (e.repr (x + y) i), sq_nonneg (‖e.repr x i‖ - ‖e.repr y i‖)]
      rw [mul_pow, mul_pow, mul_pow]; nlinarith [sq_nonneg (Λ i)]
  smul_mem' c {x} hx := (hx.mul_left (‖c‖ ^ 2)).congr fun i => by simp [map_smul]; ring

@[simp]
theorem mem_diagPMapDomain_iff (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) (x : E) :
    x ∈ diagPMapDomain e Λ ↔ Summable fun i : ι => (Λ i * ‖e.repr x i‖) ^ 2 := Iff.rfl

theorem memℓp_diagPMapDomain {e : HilbertBasis ι ℂ E} {Λ : ι → ℝ} {x : E}
    (hx : x ∈ diagPMapDomain e Λ) :
    Memℓp (fun i : ι => (Λ i : ℂ) * e.repr x i) 2 :=
  (memℓp_diagPMap_iff e Λ x).mpr ((mem_diagPMapDomain_iff e Λ x).mp hx)

/-- Self-adjoint diagonal partial linear map acting on `e` with real eigenvalues `Λ`. -/
@[expose]
def diagPMap (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) : E →ₗ.[ℂ] E where
  domain := diagPMapDomain e Λ
  toFun :=
    { toFun := fun x =>
        e.repr.symm ⟨fun i => (Λ i : ℂ) * e.repr (x : E) i, memℓp_diagPMapDomain x.2⟩
      map_add' := fun x y => e.repr.injective <| by
        ext i; simp [Submodule.coe_add, map_add, mul_add]; rfl
      map_smul' := fun c x => e.repr.injective <| by
        ext i; simp [SetLike.val_smul, map_smul, mul_left_comm] }

@[simp]
theorem diagPMap_domain (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) :
    (diagPMap e Λ).domain = diagPMapDomain e Λ := rfl

theorem diagPMap_apply (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) (x : (diagPMap e Λ).domain) :
    diagPMap e Λ x = e.repr.symm ⟨fun i => (Λ i : ℂ) * e.repr (x : E) i,
      memℓp_diagPMapDomain ((diagPMap_domain e Λ) ▸ x.2)⟩ := rfl

theorem diagPMap_def (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) :
    diagPMap e Λ = { domain := diagPMapDomain e Λ, toFun :=
      { toFun := fun x => e.repr.symm
          ⟨fun i => (Λ i : ℂ) * e.repr (x : E) i, memℓp_diagPMapDomain x.2⟩
        map_add' := fun x y => e.repr.injective <| by
          ext i; simp [Submodule.coe_add, map_add, mul_add]; rfl
        map_smul' := fun c x => e.repr.injective <| by
          ext i; simp [SetLike.val_smul, map_smul, mul_left_comm] } } := rfl

@[simp]
theorem diagPMap_repr_apply (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) (x : (diagPMap e Λ).domain)
    (i : ι) :
    e.repr (diagPMap e Λ x) i = (Λ i : ℂ) * e.repr (x : E) i := by
  rw [diagPMap_apply, LinearIsometryEquiv.apply_symm_apply]

theorem basis_mem_diagPMapDomain (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) (i : ι) :
    e i ∈ (diagPMap e Λ).domain := by
  classical
  rw [diagPMap_domain, mem_diagPMapDomain_iff]
  refine summable_of_ne_finset_zero (s := {i}) fun j hj => ?_
  rw [e.repr_apply_apply, e.orthonormal.2 (Finset.notMem_singleton.mp hj)]; simp

@[simp]
theorem diagPMap_basis (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) (i : ι)
    (hi : e i ∈ (diagPMap e Λ).domain := basis_mem_diagPMapDomain e Λ i) :
    diagPMap e Λ ⟨e i, hi⟩ = (Λ i : ℂ) • e i := by
  classical
  apply e.repr.injective; ext j
  rw [diagPMap_repr_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  dsimp only; rw [e.repr_apply_apply]
  rcases eq_or_ne j i with rfl | hji <;> [simp [e.orthonormal.1]; simp [e.orthonormal.2 hji]]

theorem diagPMap_eigenbasis (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) (i : ι) :
    ∃ hi : e i ∈ (diagPMap e Λ).domain, diagPMap e Λ ⟨e i, hi⟩ = (Λ i : ℂ) • e i :=
  ⟨basis_mem_diagPMapDomain e Λ i, diagPMap_basis e Λ i _⟩

theorem dense_diagPMapDomain (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) :
    Dense ((diagPMap e Λ).domain : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← e.dense_span]
  exact Submodule.topologicalClosure_mono <| Submodule.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩; exact basis_mem_diagPMapDomain e Λ i

theorem isNonnegative_diagPMap_of_nonneg (e : HilbertBasis ι ℂ E) {Λ : ι → ℝ}
    (hΛ : ∀ i, 0 ≤ Λ i) : (diagPMap e Λ).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; intro x
  rw [← e.repr.inner_map_map (x : E) (diagPMap e Λ x), lp.inner_eq_tsum, RCLike.re_to_complex,
    ← Complex.reCLM_apply,
    Complex.reCLM.map_tsum (lp.summable_inner (e.repr (x : E)) (e.repr (diagPMap e Λ x)))]
  refine tsum_nonneg fun i => ?_
  rw [Complex.reCLM_apply, diagPMap_repr_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hΛ i) (sq_nonneg _)

private lemma norm_neg_I_sub_ofReal_inv_le_one (r : ℝ) : ‖(-Complex.I - (r : ℂ))⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ <|
    (by simp : (1 : ℝ) ≤ |(-Complex.I - (r : ℂ)).im|).trans (Complex.abs_im_le_norm _)

private lemma norm_ofReal_mul_neg_I_sub_inv_le_one (r : ℝ) :
    ‖(r : ℂ) * (-Complex.I - (r : ℂ))⁻¹‖ ≤ 1 := by
  rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one
    ((by simp : (0 : ℝ) < |(-Complex.I - (r : ℂ)).im|).trans_le (Complex.abs_im_le_norm _))]
  exact (by simp : ‖(r : ℂ)‖ = |(-Complex.I - (r : ℂ)).re|) ▸ Complex.abs_re_le_norm _

theorem resolvent_neg_I_diagPMap (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) (d : ℓ^∞(ι, ℂ))
    (hd : ∀ i, d i = (-Complex.I - (Λ i : ℂ))⁻¹) :
    (diagPMap e Λ).resolvent (-Complex.I) =
      e.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
        (lp.diagonalCLM (p := 2) d ∘L e.repr.toLinearIsometry.toContinuousLinearMap) := by
  set R : E →L[ℂ] E := e.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    (lp.diagonalCLM (p := 2) d ∘L e.repr.toLinearIsometry.toContinuousLinearMap)
  have hR : ∀ (y : E) (i : ι), e.repr (R y) i = (-Complex.I - (Λ i : ℂ))⁻¹ * e.repr y i :=
    fun y i => by simp [R, lp.diagonalCLM_apply, hd]
  have hmem : ∀ y : E, R y ∈ (diagPMap e Λ).domain := fun y => by
    rw [diagPMap_domain, mem_diagPMapDomain_iff]; refine (memℓp_diagPMap_iff e Λ (R y)).mp ?_
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff h2]
    refine ((lp.memℓp (e.repr y)).summable h2).of_nonneg_of_le
      (fun _ => by positivity) fun i => ?_
    rw [hR, ← mul_assoc, norm_mul]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (norm_ofReal_mul_neg_I_sub_inv_le_one (Λ i))) h2.le
  have hne : ∀ i : ι, -Complex.I - (Λ i : ℂ) ≠ 0 :=
    fun i h => by simpa using congrArg Complex.im h
  refine LinearPMap.resolvent_eq_of_isResolventAt ⟨hmem, fun y => ?_, fun x => ?_⟩ <;>
    (apply e.repr.injective; ext i; try rw [hR]
     rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
       smul_eq_mul, diagPMap_repr_apply])
  · dsimp only; rw [hR, ← sub_mul, ← mul_assoc, mul_inv_cancel₀ (hne i), one_mul]
  · rw [← sub_mul, ← mul_assoc, inv_mul_cancel₀ (hne i), one_mul]

variable [CompleteSpace E]

theorem isSelfAdjoint_diagPMap (e : HilbertBasis ι ℂ E) (Λ : ι → ℝ) :
    IsSelfAdjoint (diagPMap e Λ) := by
  have hdense := dense_diagPMapDomain e Λ
  have hsym : (diagPMap e Λ).IsFormalAdjoint (diagPMap e Λ) := fun x y => by
    rw [← e.repr.inner_map_map (diagPMap e Λ x) (y : E),
      ← e.repr.inner_map_map (x : E) (diagPMap e Λ y), lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun i => by simp [diagPMap_repr_apply, RCLike.inner_apply]; ring
  have hcoord : ∀ (y : (diagPMap e Λ)†.domain) (i : ι),
      e.repr ((diagPMap e Λ)† y) i = (Λ i : ℂ) * e.repr (y : E) i := fun y i => by
    have h := LinearPMap.adjoint_isFormalAdjoint hdense y ⟨e i, basis_mem_diagPMapDomain e Λ i⟩
    dsimp only at h
    rw [diagPMap_basis e Λ i (basis_mem_diagPMapDomain e Λ i), inner_smul_right] at h
    have hc := congrArg (starRingEnd ℂ) h
    simp only [inner_conj_symm, map_mul, Complex.conj_ofReal] at hc
    rw [e.repr_apply_apply, hc, ← e.repr_apply_apply, mul_comm]
  have hmem : ∀ y ∈ (diagPMap e Λ)†.domain, y ∈ (diagPMap e Λ).domain := fun y hy =>
    (mem_diagPMapDomain_iff e Λ y).mpr <| (memℓp_diagPMap_iff e Λ y).mp <| by
      simpa [show (↑(e.repr ((diagPMap e Λ)† ⟨y, hy⟩)) : ι → ℂ) =
          fun i => (Λ i : ℂ) * e.repr y i from funext (hcoord ⟨y, hy⟩)] using
        lp.memℓp (e.repr ((diagPMap e Λ)† ⟨y, hy⟩))
  have hge : (diagPMap e Λ)† ≤ diagPMap e Λ := ⟨hmem, fun y z hyz => e.repr.injective <| by
    ext i; rw [diagPMap_repr_apply, hcoord y i, hyz]⟩
  exact LinearPMap.isSelfAdjoint_def.mpr (le_antisymm hge (hsym.le_adjoint hdense))

theorem hasCompactResolvent_diagPMap (e : HilbertBasis ι ℂ E) {Λ : ι → ℝ}
    (hlim : Tendsto Λ cofinite atTop) : (diagPMap e Λ).HasCompactResolvent := by
  let d : ℓ^∞(ι, ℂ) := ⟨fun i => (-Complex.I - (Λ i : ℂ))⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩; exact norm_neg_I_sub_ofReal_inv_le_one (Λ i)⟩⟩
  have hd : Tendsto (fun i : ι => ‖d i‖) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    refine (Filter.tendsto_atTop.mp hlim (ε⁻¹ + 1)).mono fun i hi => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
      show ‖d i‖ = ‖(-Complex.I - (Λ i : ℂ))⁻¹‖ from rfl, norm_inv]
    exact inv_lt_of_inv_lt₀ hε <|
      (by rw [abs_of_pos ((inv_pos.mpr hε).trans (by linarith))]; linarith :
        ε⁻¹ < |(Λ i : ℝ)|).trans_le ((by simp : |(Λ i : ℝ)| =
        |(-Complex.I - (Λ i : ℂ)).re|) ▸ Complex.abs_re_le_norm _)
  have hcomp : IsCompactOperator ((diagPMap e Λ).resolvent (-Complex.I)) := by
    rw [resolvent_neg_I_diagPMap e Λ d (fun _ => rfl)]
    exact ((lp.isCompactOperator_diagonalCLM d hd).comp_clm
      e.repr.toLinearIsometry.toContinuousLinearMap).clm_comp
      e.repr.symm.toLinearIsometry.toContinuousLinearMap
  exact ((isSelfAdjoint_diagPMap e Λ).hasCompactResolvent_iff_isCompactOperator_resolvent
    (z := -Complex.I) (by simp)).mpr hcomp

/-- Diagonal self-adjoint operator on `ℓ²(ℕ, ℂ)` with eigenvalue sequence `lam : ℕ → ℝ`. -/
def natSeqOp (lam : ℕ → ℝ) : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) :=
  diagPMap (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) lam

theorem natSeqOp_def (lam : ℕ → ℝ) :
    natSeqOp lam = diagPMap (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) lam := by rw [natSeqOp]

theorem isSelfAdjoint_natSeqOp (lam : ℕ → ℝ) : IsSelfAdjoint (natSeqOp lam) :=
  isSelfAdjoint_diagPMap _ lam

theorem isNonnegative_natSeqOp {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) :
    (natSeqOp lam).IsNonnegative := isNonnegative_diagPMap_of_nonneg _ hlam

theorem hasCompactResolvent_natSeqOp {lam : ℕ → ℝ} (hlim : Tendsto lam atTop atTop) :
    (natSeqOp lam).HasCompactResolvent :=
  hasCompactResolvent_diagPMap _ (Nat.cofinite_eq_atTop ▸ hlim)

theorem natSeqOp_eigenbasis (lam : ℕ → ℝ) (n : ℕ) :
    ∃ hk : lp.single 2 n (1 : ℂ) ∈ (natSeqOp lam).domain,
      natSeqOp lam ⟨lp.single 2 n (1 : ℂ), hk⟩ = (lam n : ℂ) • lp.single 2 n (1 : ℂ) := by
  have he : (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) n = lp.single 2 n (1 : ℂ) := by
    rw [← HilbertBasis.repr_symm_single]; rfl
  have h1 : ∀ (T : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ))
      (_ : T = diagPMap (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) lam),
      ∃ hk : lp.single 2 n (1 : ℂ) ∈ T.domain,
        T ⟨lp.single 2 n (1 : ℂ), hk⟩ = (lam n : ℂ) • lp.single 2 n (1 : ℂ) := by
    rintro T rfl
    refine ⟨he ▸ basis_mem_diagPMapDomain _ lam n, ?_⟩
    rw [show (⟨lp.single 2 n (1 : ℂ), _⟩ : (diagPMap _ lam).domain) =
      ⟨(default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) n, basis_mem_diagPMapDomain _ lam n⟩ from
      Subtype.ext he.symm, diagPMap_basis, he]
  exact h1 (natSeqOp lam) (natSeqOp_def lam)

end DiagPMap

/-! ### Part 2: Proposition 2.1 and Smoothness -/

section Prop21AndSmoothness

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- **Proposition 2.1 (`\label{BFgp}`, Fermi case, `main.tex:516`)**:
$Z_{-1}(\beta, z) \le \exp(z \zeta(\beta))$ for all $\beta \ge 0$ and $z \ge 0$. -/
theorem grandPartitionFermi_le {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {β z : ℝ} (hβ : 0 ≤ β) (hz : 0 ≤ z) (htc : IsGibbsTraceClass H hH β) :
    grandPartitionFermi H hH β z ≤ Real.exp (z * partitionFunc H hH β) := by
  rw [grandPartitionFermi_def, Real.exp_le_exp]
  have hpos := neg_inv_smul_logOneSubOp_isPositive H hH (by norm_num : (-1 : ℝ) ≠ 0)
    ⟨hβ, hz, Or.inl (by norm_num)⟩
  have hle := neg_inv_smul_logOneSubOp_le_fermi H hH (by norm_num : (-1 : ℝ) < 0) hβ hz
  rw [show ((-(-1 : ℝ)⁻¹ : ℝ) : ℂ) = 1 by norm_num, one_smul] at hpos hle
  have htr := hpos.re_operatorTrace_le_of_le hle (Submodule.smul_mem _ (z : ℂ) htc)
  simp_rw [RCLike.re_to_complex, ContinuousLinearMap.operatorTrace_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← partitionFunc_def] at htr
  exact htr

/-- Chemical-potential form of Proposition 2.1 (`\label{BFgp}`, Fermi case):
$Z_{-1}(\beta, e^{\beta \mu}) \le \exp(\zeta(\beta) e^{\beta \mu})$ for all $\mu \in \mathbb{R}$.
-/
theorem grandPartitionFermi_exp_le {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {β : ℝ} (hβ : 0 ≤ β) (μ : ℝ) (htc : IsGibbsTraceClass H hH β) :
    grandPartitionFermi H hH β (Real.exp (β * μ)) ≤
      Real.exp (partitionFunc H hH β * Real.exp (β * μ)) := by
  simpa [mul_comm (Real.exp (β * μ))] using
    grandPartitionFermi_le hH hβ (Real.exp_pos (β * μ)).le htc

/-- **Proposition 2.1 (`\label{BFgp}`, Bose case, `main.tex:517`)**:
$Z_1(\beta, z) \le \exp\!\left(\frac{z \zeta(\beta)}{1 - z e^{-\beta \min \sigma(H)}}\right)$ for
$\beta \ge 0$ and $0 \le z < e^{\beta \min \sigma(H)}$. -/
theorem grandPartitionBose_le {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {β z : ℝ} (hβ : 0 ≤ β) (hz : 0 ≤ z) (hr : z * Real.exp (-β * minSpectrum H) < 1)
    (htc : IsGibbsTraceClass H hH β) :
    grandPartitionBose H hH β z ≤
      Real.exp (z * partitionFunc H hH β / (1 - z * Real.exp (-β * minSpectrum H))) := by
  rw [grandPartitionBose_def, Real.exp_le_exp]
  have hpos := neg_inv_smul_logOneSubOp_isPositive H hH one_ne_zero
    ⟨hβ, hz, Or.inr (by simpa using hr)⟩
  have hle := neg_inv_smul_logOneSubOp_le_bose H hH zero_lt_one hβ hz (by simpa using hr)
  rw [show ((-(1 : ℝ)⁻¹ : ℝ) : ℂ) = (-1 : ℝ) by norm_num] at hpos hle
  have htr := hpos.re_operatorTrace_le_of_le hle
    (Submodule.smul_mem _ ((z / (1 - z * 1 * Real.exp (-β * minSpectrum H)) : ℝ) : ℂ) htc)
  simp_rw [RCLike.re_to_complex, ContinuousLinearMap.operatorTrace_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htr
  simpa only [neg_one_mul, neg_neg, ← partitionFunc_def, mul_one, div_mul_eq_mul_div] using htr

/-- Chemical-potential form of Proposition 2.1 (`\label{BFgp}`, Bose case):
$Z_1(\beta, e^{\beta \mu}) \le \exp\!\left(\frac{\zeta(\beta) e^{\beta \mu}}{1 - e^{\beta(\mu -
\min \sigma(H))}}\right)$ for $\beta > 0$ and $\mu < \min \sigma(H)$. -/
theorem grandPartitionBose_exp_le {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {β : ℝ} (hβ : 0 < β) {μ : ℝ} (hμ : μ < minSpectrum H) (htc : IsGibbsTraceClass H hH β) :
    grandPartitionBose H hH β (Real.exp (β * μ)) ≤
      Real.exp (partitionFunc H hH β * Real.exp (β * μ) /
        (1 - Real.exp (β * (μ - minSpectrum H)))) := by
  have hexp_eq : Real.exp (β * μ) * Real.exp (-β * minSpectrum H) =
      Real.exp (β * (μ - minSpectrum H)) := by rw [← Real.exp_add]; congr 1; ring
  have hr : Real.exp (β * μ) * Real.exp (-β * minSpectrum H) < 1 := by
    rw [hexp_eq, Real.exp_lt_one_iff]; exact mul_neg_of_pos_of_neg hβ (sub_neg.mpr hμ)
  have hle := grandPartitionBose_le hH hβ.le (Real.exp_pos _).le hr htc
  rwa [hexp_eq, mul_comm (Real.exp (β * μ))] at hle

/-- Smoothness of `partitionFunc` with respect to perturbing a single eigenvalue `ε₀` to `x`. -/
theorem contDiff_partitionFunc_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent) (ε₀ : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    ContDiff ℝ ⊤ (fun x : ℝ =>
      partitionFunc (perturbEigenvalue H hH ε₀ x)
        (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β) := by
  obtain ⟨C, hC⟩ := partitionFunc_perturbEigenvalue_split hH hH_bd hH_cr (ε₀ := ε₀) hβ htc
  rw [show (fun x : ℝ => partitionFunc (perturbEigenvalue H hH ε₀ x)
      (isSelfAdjoint_perturbEigenvalue hH ε₀ x) β) =
      fun x : ℝ => (multiplicity H hH ε₀ : ℝ) * Real.exp (-β * x) + C from
    funext fun x => (hC x).2]
  exact ((contDiff_const (c := (multiplicity H hH ε₀ : ℝ))).mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).add contDiff_const

private lemma contDiffOn_tsum_Ioo_and_hasDerivAt {κ : Type*} {a b : ℝ} (hab : a < b)
    (F : ℕ → κ → ℝ → ℝ) (u : ℕ → κ → ℝ) (hu : ∀ m, Summable (u m))
    (hderiv : ∀ m k x, x ∈ Set.Ioo a b → HasDerivAt (F m k) (F (m + 1) k x) x)
    (hbd : ∀ m k x, x ∈ Set.Ioo a b → ‖F (m + 1) k x‖ ≤ u m k)
    (hsum0 : ∀ x ∈ Set.Ioo a b, Summable fun k => F 0 k x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑' k : κ, F 0 k x) (Set.Ioo a b) ∧
      ∀ x ∈ Set.Ioo a b, HasDerivAt (fun y => ∑' k : κ, F 0 k y) (∑' k : κ, F 1 k x) x := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hiter : ∀ m : ℕ, (∀ x ∈ Set.Ioo a b, Summable fun k => F m k x) ∧
      (∀ x ∈ Set.Ioo a b, HasDerivAt (fun y => ∑' k : κ, F m k y) (∑' k : κ, F (m + 1) k x) x) ∧
      Set.EqOn (iteratedDerivWithin m (fun y => ∑' k : κ, F 0 k y) (Set.Ioo a b))
        (fun x => ∑' k : κ, F m k x) (Set.Ioo a b) := by
    intro m; induction m with
    | zero => exact ⟨hsum0, fun x hx => hasDerivAt_tsum_of_isPreconnected (hu 0) isOpen_Ioo
        isPreconnected_Ioo (hderiv 0) (hbd 0) hmid (hsum0 _ hmid) hx,
        fun _ _ => by rw [iteratedDerivWithin_zero]⟩
    | succ m ih =>
      have hs : ∀ x ∈ Set.Ioo a b, Summable fun k => F (m + 1) k x := fun x hx =>
        .of_norm_bounded (hu m) fun k => hbd m k x hx
      refine ⟨hs, fun x hx => hasDerivAt_tsum_of_isPreconnected (hu (m + 1)) isOpen_Ioo
        isPreconnected_Ioo (hderiv (m + 1)) (hbd (m + 1)) hmid (hs _ hmid) hx, fun x hx => ?_⟩
      rw [iteratedDerivWithin_succ, derivWithin_congr ih.2.2 (ih.2.2 hx),
        (ih.2.1 x hx).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hx)]
  exact ⟨contDiffOn_of_differentiableOn_deriv fun m _ x hx =>
    ((hiter m).2.1 x hx).differentiableAt.differentiableWithinAt.congr
      (hiter m).2.2 ((hiter m).2.2 hx), (hiter 0).2.1⟩

private lemma rpow_mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ (m : ℕ) {x : ℝ}, 0 ≤ x → x ^ m * Real.exp (-δ * x) ≤ (m / δ) ^ m
  | 0, x, hx => by simp only [pow_zero, one_mul, Real.exp_le_one_iff]; nlinarith
  | m + 1, x, hx => by
    let n : ℕ := m + 1; have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hpow : (δ / n * x) ^ n ≤ Real.exp (δ * x) := by
      have h1 : (δ / n * x) ^ n ≤ (Real.exp (δ / n * x)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (δ / n * x)]) n
      rwa [← Real.exp_nat_mul, show (n : ℝ) * (δ / n * x) = δ * x by field_simp [hn.ne']] at h1
    have hmul : (δ / n) ^ n * (x ^ n * Real.exp (-δ * x)) ≤ 1 := by
      rw [show (δ / n) ^ n * (x ^ n * Real.exp (-δ * x)) =
        (δ / n * x) ^ n * Real.exp (-δ * x) by rw [mul_pow]; ring]
      exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq <| by
        rw [← Real.exp_add, show δ * x + -δ * x = 0 by ring, Real.exp_zero]
    have hinv : ((n : ℝ) / δ) ^ n * (δ / n) ^ n = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hδ.ne', div_self hn.ne', one_pow]
    have hle := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ ((n : ℝ) / δ) ^ n)
    rwa [← mul_assoc, hinv, one_mul, mul_one] at hle

private lemma summable_exp_neg_of_lt {κ : Type*} {lam : κ → ℝ}
    (hlim : Tendsto lam cofinite atTop) {β₀ β : ℝ} (hβ : β₀ < β)
    (hsum0 : Summable fun k : κ => Real.exp (-β₀ * lam k)) :
    Summable fun k : κ => Real.exp (-β * lam k) := by
  classical
  set s : Finset κ := (finite_eigenbasis_le hlim 0).toFinset
  have hfin : Summable fun k : κ => if k ∈ s then Real.exp (-β * lam k) else 0 :=
    summable_of_ne_finset_zero (s := s) fun k hk => ite_eq_right_iff.mpr fun h => absurd h hk
  refine (hfin.add hsum0).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => ?_
  split_ifs with hk
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · have hk0 : 0 < lam k :=
      not_le.mp fun h => hk (by simpa [s, Set.Finite.mem_toFinset] using h)
    rw [zero_add, Real.exp_le_exp]; nlinarith [hβ, hk0]

private lemma partitionFunc_smooth_at_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hlim : Tendsto lam cofinite atTop) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀)
    {β : ℝ} (hβ : β₀ < β) :
    HasDerivAt (partitionFunc H hH) (-∑' k : κ, lam k * Real.exp (-β * lam k)) β ∧
      ContDiffWithinAt ℝ (⊤ : ℕ∞) (partitionFunc H hH) (Set.Ioi β₀) β := by
  classical
  have hmin : ∀ k, minSpectrum H ≤ lam k := fun k =>
    minSpectrum_le_of_mem_realSpectrum_of_bddBelow hH_bd
      ((mem_realSpectrum_iff).mpr (eigenvalue_mem_spectrum (b.orthonormal.ne_zero k) (hev k)))
  have hsum0 : Summable fun k : κ => Real.exp (-β₀ * lam k) :=
    (isGibbsTraceClass_iff_summable hH b hev hmin hβ₀).mp htc
  set s : Finset κ := (finite_eigenbasis_le hlim 0).toFinset
  let β₁ : ℝ := (β₀ + β) / 2; let R : ℝ := β + 1; let δ : ℝ := β₁ - β₀
  have hδ : 0 < δ := by dsimp [δ, β₁]; linarith
  have hβ_mem : β ∈ Set.Ioo β₁ R := ⟨by dsimp [β₁]; linarith, by dsimp [R]; linarith⟩
  let F : ℕ → κ → ℝ → ℝ := fun m k x => (-lam k) ^ m * Real.exp (-x * lam k)
  let u : ℕ → κ → ℝ := fun m k =>
    (if k ∈ s then |lam k| ^ (m + 1) * Real.exp (-R * lam k) else 0) +
      (((m + 1 : ℕ) : ℝ) / δ) ^ (m + 1) * Real.exp (-β₀ * lam k)
  obtain ⟨hcd, hda⟩ := contDiffOn_tsum_Ioo_and_hasDerivAt (a := β₁) (b := R)
    (by dsimp [β₁, R]; linarith) F u
    (fun m => (summable_of_ne_finset_zero (s := s) fun k hk =>
      ite_eq_right_iff.mpr fun h => absurd h hk).add (hsum0.mul_left _))
    (fun m k x _ => (((((hasDerivAt_id' x).neg.mul_const (lam k)).exp).const_mul
      ((-lam k) ^ m)).congr_deriv <| by simp [F, pow_succ]; ring))
    (fun m k x hx => by
      dsimp only [F, u]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
      split_ifs with hk
      · have hk0 : lam k ≤ 0 := by simpa [s, Set.Finite.mem_toFinset] using hk
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by dsimp only [R] at hx ⊢; nlinarith [hx.2, hk0])) (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))
      · have hk0 : 0 < lam k :=
          not_le.mp fun h => hk (by simpa [s, Set.Finite.mem_toFinset] using h)
        have h3 : (lam k) ^ (m + 1) * Real.exp (-β₁ * lam k) =
            ((lam k) ^ (m + 1) * Real.exp (-δ * lam k)) * Real.exp (-β₀ * lam k) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [δ]; ring
        rw [zero_add, abs_of_pos hk0]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by dsimp only [β₁] at hx ⊢; nlinarith [hx.1, hk0.le])) (by positivity)).trans <|
          h3 ▸ mul_le_mul_of_nonneg_right (rpow_mul_exp_neg_le hδ (m + 1) hk0.le)
            (Real.exp_pos _).le)
    (fun x hx => by simpa only [F, pow_zero, one_mul] using
      summable_exp_neg_of_lt hlim (by dsimp only [β₁] at hx; linarith [hx.1, hβ]) hsum0)
  have hev_eq : (fun x => ∑' k : κ, Real.exp (-x * lam k)) =ᶠ[𝓝 β] partitionFunc H hH :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hβ_mem) fun x hx =>
      (partitionFunc_eq_tsum hH b hev hmin (by dsimp [β₁] at hx; linarith [hx.1, hβ, hβ₀])).symm
  exact ⟨by simpa [F, tsum_neg, neg_mul] using
      (by simpa [F] using hda β hβ_mem : HasDerivAt (fun y => ∑' k : κ, Real.exp (-y * lam k))
        (∑' k : κ, F 1 k β) β).congr_of_eventuallyEq hev_eq.symm,
    ((by simpa [F] using (hcd β hβ_mem).contDiffAt (isOpen_Ioo.mem_nhds hβ_mem) :
        ContDiffAt ℝ (⊤ : ℕ∞) (fun x => ∑' k : κ, Real.exp (-x * lam k)) β).congr_of_eventuallyEq
      hev_eq.symm).contDiffWithinAt⟩

/-- Differentiability of `partitionFunc H hH` in `β > β₀` with explicit eigenbasis derivative. -/
theorem hasDerivAt_partitionFunc_beta_of_eigenbasis {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hlim : Tendsto lam cofinite atTop) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀)
    {β : ℝ} (hβ : β₀ < β) :
    HasDerivAt (partitionFunc H hH) (-∑' k : κ, lam k * Real.exp (-β * lam k)) β :=
  (partitionFunc_smooth_at_beta hH hH_bd b hev hlim hβ₀ htc hβ).1

/-- `partitionFunc H hH` is $C^\infty$ on `(β₀, ∞)` under `IsGibbsTraceClass H hH β₀`. -/
theorem contDiffOn_partitionFunc_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) :
    ContDiffOn ℝ (⊤ : ℕ∞) (partitionFunc H hH) (Set.Ioi β₀) := by
  obtain ⟨κ, b, lam, -, -, hlim, hev⟩ := exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  exact fun _ hβ => (partitionFunc_smooth_at_beta hH hH_bd b hev hlim hβ₀ htc hβ).2

/-- Differentiability of `partitionFunc H hH` on `Set.Ioi β₀` (`main.tex:524`). -/
theorem differentiableOn_partitionFunc_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) :
    DifferentiableOn ℝ (partitionFunc H hH) (Set.Ioi β₀) :=
  (contDiffOn_partitionFunc_beta hH hH_bd hH_cr hβ₀ htc).differentiableOn (by simp)

/-- Differentiability of `partitionFunc H hH` at every `β > β₀` (`main.tex:524`). -/
theorem hasDerivAt_partitionFunc_beta {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (htc : IsGibbsTraceClass H hH β₀) {β : ℝ} (hβ : β₀ < β) :
    HasDerivAt (partitionFunc H hH) (deriv (partitionFunc H hH) β) β :=
  ((contDiffOn_partitionFunc_beta hH hH_bd hH_cr hβ₀ htc β hβ).contDiffAt
    (isOpen_Ioi.mem_nhds hβ) |>.differentiableAt (by simp)).hasDerivAt

/-- Smoothness of `grandPartitionBoltzmann H hH β` as a function of the fugacity `z`. -/
theorem contDiff_grandPartitionBoltzmann_z (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ => grandPartitionBoltzmann H hH β z) := by
  rw [show (fun z : ℝ => grandPartitionBoltzmann H hH β z) =
      fun z : ℝ => Real.exp (z * partitionFunc H hH β) from
    funext fun z => grandPartitionBoltzmann_def H hH β z]
  exact (Real.contDiff_exp.of_le le_top).comp (contDiff_id.mul contDiff_const)

private lemma contDiffOn_neg_log_one_sub_tsum {κ : Type*} {a b q δ C : ℝ} (hab : a < b)
    (hq : q ≠ 0) (hδ : 0 < δ) (c : κ → ℝ) (hc_nn : ∀ k, 0 ≤ c k) (hc_le : ∀ k, c k ≤ C)
    (hc_sum : Summable c) (hlow : ∀ k z, z ∈ Set.Ioo a b → δ ≤ 1 - z * q * c k)
    (hsum0 : ∀ z ∈ Set.Ioo a b, Summable fun k : κ => -(Real.log (1 - z * q * c k)) / q) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ∑' k : κ, -(Real.log (1 - z * q * c k)) / q)
      (Set.Ioo a b) := by
  let F : ℕ → κ → ℝ → ℝ
    | 0, k, z => -(Real.log (1 - z * q * c k)) / q
    | m + 1, k, z => (m.factorial : ℝ) * q ^ m * (c k / (1 - z * q * c k)) ^ (m + 1)
  let u : ℕ → κ → ℝ := fun m k => (m.factorial : ℝ) * (|q| * C / δ) ^ m * δ⁻¹ * c k
  have hderiv : ∀ m k z, z ∈ Set.Ioo a b → HasDerivAt (F m k) (F (m + 1) k z) z := by
    intro m k z hz; have hpos : 0 < 1 - z * q * c k := hδ.trans_le (hlow k z hz)
    have hbase : HasDerivAt (fun y => 1 - y * q * c k) (-q * c k) z := by
      simpa using ((hasDerivAt_id z).mul_const q |>.mul_const (c k)).const_sub 1
    cases m with
    | zero =>
      refine ((hbase.log hpos.ne').neg.div_const q).congr_deriv ?_
      dsimp only [F]; simp; field_simp [hq]
    | succ m =>
      rw [show F (m + 1) k = fun y => (m.factorial : ℝ) * q ^ m * c k ^ (m + 1) *
          ((1 - y * q * c k) ^ (m + 1))⁻¹ from
        funext fun y => by dsimp only [F]; rw [div_pow, div_eq_mul_inv]; ring]
      refine (((hbase.pow (m + 1)).inv (pow_ne_zero _ hpos.ne')).const_mul _).congr_deriv ?_
      dsimp only [F]; simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [div_pow, sq ((1 - z * q * c k) ^ (m + 1)), pow_succ (1 - z * q * c k) (m + 1),
        pow_succ (1 - z * q * c k) m]; field_simp [hpos.ne']; ring
  have hbd : ∀ m k z, z ∈ Set.Ioo a b → ‖F (m + 1) k z‖ ≤ u m k := fun m k z hz => by
    have hpos : 0 < 1 - z * q * c k := hδ.trans_le (hlow k z hz)
    have hdiv_nn : 0 ≤ c k / (1 - z * q * c k) := div_nonneg (hc_nn k) hpos.le
    have h1 := div_le_div_of_nonneg_left (hc_nn k) hδ (hlow k z hz)
    have h2 := h1.trans (div_le_div_of_nonneg_right (hc_le k) hδ.le)
    dsimp only [F, u]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
      abs_pow, abs_of_nonneg hdiv_nn, pow_succ]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hdiv_nn h2 m) h1 hdiv_nn
      (pow_nonneg (hdiv_nn.trans h2) m)) (by positivity)).trans_eq ?_
    rw [mul_div_assoc, mul_pow]; ring
  simpa [F] using
    (contDiffOn_tsum_Ioo_and_hasDerivAt hab F u (fun m => hc_sum.mul_left _) hderiv hbd hsum0).1

private lemma contDiffOn_grandPartition_z_of_ne_zero {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent) {q β : ℝ} (hq : q ≠ 0)
    (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hlow : ∀ r, minSpectrum H ≤ r → ∀ z ∈ Set.Ioo a b, δ ≤ 1 - z * q * Real.exp (-β * r))
    (hvalid : ∀ z ∈ Set.Ioo a b, ValidQuonRegion (minSpectrum H) q β z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ => grandPartition H hH q β z) (Set.Ioo a b) := by
  obtain ⟨κ, b₀, lam, -, -, -, hev⟩ := exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hmin : ∀ k, minSpectrum H ≤ lam k := fun k =>
    minSpectrum_le_of_mem_realSpectrum_of_bddBelow hH_bd
      ((mem_realSpectrum_iff).mpr (eigenvalue_mem_spectrum (b₀.orthonormal.ne_zero k) (hev k)))
  have hsum0 : ∀ z ∈ Set.Ioo a b,
      Summable fun k : κ => -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q := fun z hz =>
    (ContinuousLinearMap.summable_re_inner_of_mem_traceClass
      (neg_inv_smul_logOneSubOp_mem_traceClass H hH hq (hvalid z hz) htc) b₀).congr fun k => by
      rw [smul_apply, logOneSubOp_eigenbasis hH b₀ hev hmin (hvalid z hz) k, smul_smul,
        inner_smul_right, inner_self_eq_norm_sq_to_K, b₀.orthonormal.1 k, RCLike.re_to_complex,
        ← Complex.ofReal_mul]
      simp [Complex.coe_algebraMap]; ring
  have hcd_log := contDiffOn_neg_log_one_sub_tsum hab hq hδ (fun k => Real.exp (-β * lam k))
    (fun k => (Real.exp_pos _).le)
    (fun k => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hmin k) (neg_nonpos.mpr hβ)))
    ((isGibbsTraceClass_iff_summable hH b₀ hev hmin hβ).mp htc)
    (fun k z hz => hlow (lam k) (hmin k) z hz) hsum0
  refine ((Real.contDiff_exp.of_le le_top).comp_contDiffOn hcd_log).congr fun z hz => ?_
  have hlog_eq := log_grandPartition_eq_tsum hH b₀ hev hmin (hvalid z hz)
  rw [ite_eq_right hq] at hlog_eq
  dsimp only [Function.comp_def]; rw [← hlog_eq, Real.exp_log (grandPartition_pos H hH q β z)]

/-- Smoothness of `z ↦ grandPartition H hH q β z` on its natural fugacity domain: `(0, ∞)`
for `q ≤ 0` and `(0, exp (β * minSpectrum H) / q)` for `q > 0`. -/
theorem contDiffOn_grandPartition_z {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent) (q : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ => grandPartition H hH q β z)
      (if 0 < q then Set.Ioo 0 (Real.exp (β * minSpectrum H) / q) else Set.Ioi 0) := by
  by_cases hq0 : q = 0
  · subst hq0; simp only [lt_self_iff_false, ↓reduceIte, grandPartition_zero]
    exact (contDiff_grandPartitionBoltzmann_z H hH β).contDiffOn
  · split_ifs with hqp
    · intro z hz
      let a : ℝ := z / 2; let b : ℝ := (z + Real.exp (β * minSpectrum H) / q) / 2
      have hz_mem : z ∈ Set.Ioo a b :=
        ⟨by dsimp [a]; linarith [hz.1], by dsimp [b]; linarith [hz.2]⟩
      have hbR : b < Real.exp (β * minSpectrum H) / q := by dsimp [b]; linarith [hz.2]
      have hexp1 : Real.exp (β * minSpectrum H) * Real.exp (-β * minSpectrum H) = 1 := by
        rw [← Real.exp_add, show β * minSpectrum H + -β * minSpectrum H = 0 by ring,
          Real.exp_zero]
      have hcd := contDiffOn_grandPartition_z_of_ne_zero hH hH_bd hH_cr hq0 hβ htc
        (show a < b by dsimp [a, b]; linarith [hz.1, hz.2])
        (show 0 < 1 - b * q * Real.exp (-β * minSpectrum H) by
          linarith [(mul_lt_mul_of_pos_right ((lt_div_iff₀ hqp).mp hbR)
            (Real.exp_pos _)).trans_eq hexp1])
        (fun r hr w hw => by
          linarith [mul_le_mul (mul_le_mul_of_nonneg_right hw.2.le hqp.le)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr hβ)))
            (Real.exp_pos _).le (mul_nonneg (show 0 ≤ b by dsimp [b]; linarith [hz.1, hz.2])
              hqp.le)])
        (fun w hw => ⟨hβ, ((by dsimp [a]; linarith [hz.1] : 0 < a).trans hw.1).le,
          Or.inr <| (mul_lt_mul_of_pos_right ((lt_div_iff₀ hqp).mp (hw.2.trans hbR))
            (Real.exp_pos _)).trans_eq hexp1⟩)
      exact (hcd z hz_mem).contDiffAt (isOpen_Ioo.mem_nhds hz_mem) |>.contDiffWithinAt
    · have hqn : q < 0 := lt_of_le_of_ne (not_lt.mp hqp) hq0; intro z hz
      have hz_mem : z ∈ Set.Ioo (z / 2) (z + 1) := ⟨by linarith [hz.out], by linarith⟩
      have hcd := contDiffOn_grandPartition_z_of_ne_zero hH hH_bd hH_cr hq0 hβ htc
        (show z / 2 < z + 1 by linarith [hz.out]) zero_lt_one
        (fun r _ w hw => by
          have hnp : w * q * Real.exp (-β * r) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
              ((by linarith [hz.out] : 0 < z / 2).trans hw.1).le hqn.le) (Real.exp_pos _).le
          linarith)
        (fun w hw => ⟨hβ, ((by linarith [hz.out] : 0 < z / 2).trans hw.1).le, Or.inl hqn.le⟩)
      exact (hcd z hz_mem).contDiffAt (isOpen_Ioo.mem_nhds hz_mem) |>.contDiffWithinAt

/-- Smoothness of the Fermi grand partition function `z ↦ grandPartitionFermi H hH β z` on
`(0, ∞)` (`main.tex:528`). -/
theorem contDiffOn_grandPartitionFermi_z {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ => grandPartitionFermi H hH β z) (Set.Ioi 0) := by
  have h := contDiffOn_grandPartition_z hH hH_bd hH_cr (-1) hβ htc
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num))] at h
  simpa only [grandPartition_neg_one] using h

/-- Smoothness of the Bose grand partition function `z ↦ grandPartitionBose H hH β z` on
`(0, exp (β * minSpectrum H))` (`main.tex:528`). -/
theorem contDiffOn_grandPartitionBose_z {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent)
    {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ => grandPartitionBose H hH β z)
      (Set.Ioo 0 (Real.exp (β * minSpectrum H))) := by
  simpa using contDiffOn_grandPartition_z hH hH_bd hH_cr 1 hβ htc

end Prop21AndSmoothness

/-! ### Part 3: Full Fock Space and Gibbs Paradox (`\eqref{gfip0}`-`\eqref{gfipp}`) -/

section FullFockGibbs

/-- The Hilbert-space completion `FullFockHilbert ℋ` of the algebraic full Fock space
`InnerProductSpace.FullFock ℋ`. -/
abbrev FullFockHilbert (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] :=
  UniformSpace.Completion (InnerProductSpace.FullFock ℋ)

variable {κ ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Tensor-power orthonormal basis vector in degree `n` built from `b : HilbertBasis κ ℂ ℋ`. -/
def fullFockTensorBasisVec (b : HilbertBasis κ ℂ ℋ) :
    ∀ n : ℕ, (Fin n → κ) → TensorPower ℋ n
  | 0, _ => ULift.up (1 : ℂ)
  | n + 1, f =>
      fullFockTensorBasisVec b n (fun i => f i.castSucc) ⊗ₜ[ℂ] b (f (Fin.last n))

private lemma inner_self_fullFockTensorBasisVec (b : HilbertBasis κ ℂ ℋ) :
    ∀ (n : ℕ) (f : Fin n → κ), ⟪fullFockTensorBasisVec b n f, fullFockTensorBasisVec b n f⟫_ℂ = 1
  | 0, _ => by rw [fullFockTensorBasisVec, ulift_complex_inner]; simp
  | n + 1, f => by
    rw [fullFockTensorBasisVec, tensorPower_inner_tmul,
      inner_self_fullFockTensorBasisVec b n, inner_self_eq_norm_sq_to_K, b.orthonormal.1]; simp

private lemma inner_fullFockTensorBasisVec_of_ne (b : HilbertBasis κ ℂ ℋ) :
    ∀ (n : ℕ) {f g : Fin n → κ}, f ≠ g →
      ⟪fullFockTensorBasisVec b n f, fullFockTensorBasisVec b n g⟫_ℂ = 0
  | 0, f, g, hne => absurd (Subsingleton.elim f g) hne
  | n + 1, f, g, hne => by
    rw [fullFockTensorBasisVec, fullFockTensorBasisVec, tensorPower_inner_tmul]
    by_cases h2 : f (Fin.last n) = g (Fin.last n)
    · rw [inner_fullFockTensorBasisVec_of_ne b n
        (fun h => hne (funext (Fin.lastCases h2 fun j => congrFun h j))), zero_mul]
    · rw [b.orthonormal.2 h2, mul_zero]

/-- Orthonormal vector in `FullFockHilbert ℋ` indexed by `p : Σ n : ℕ, Fin n → κ`. -/
@[expose]
def fullFockVec (b : HilbertBasis κ ℂ ℋ) (p : Σ n : ℕ, Fin n → κ) : FullFockHilbert ℋ :=
  (DirectSum.lof ℂ ℕ (TensorPower ℋ) p.1 (fullFockTensorBasisVec b p.1 p.2) : FullFock ℋ)

theorem fullFockVec_def (b : HilbertBasis κ ℂ ℋ) (p : Σ n : ℕ, Fin n → κ) :
    fullFockVec b p =
      (DirectSum.lof ℂ ℕ (TensorPower ℋ) p.1 (fullFockTensorBasisVec b p.1 p.2) : FullFock ℋ) :=
  rfl

theorem orthonormal_fullFockVec (b : HilbertBasis κ ℂ ℋ) : Orthonormal ℂ (fullFockVec b) := by
  classical
  rw [orthonormal_iff_ite]; rintro ⟨m, f⟩ ⟨n, g⟩
  rw [fullFockVec_def, fullFockVec_def, UniformSpace.Completion.inner_coe, inner_fullFock_lof_lof]
  rcases eq_or_ne m n with rfl | hmn
  · rcases eq_or_ne f g with rfl | hfg
    · simpa using inner_self_fullFockTensorBasisVec b m f
    · have hne : (⟨m, f⟩ : Σ k, Fin k → κ) ≠ ⟨m, g⟩ :=
        fun h => hfg (eq_of_heq (Sigma.ext_iff.mp h).2)
      simpa [hne] using inner_fullFockTensorBasisVec_of_ne b m hfg
  · simp [hmn, show (⟨m, f⟩ : Σ k, Fin k → κ) ≠ ⟨n, g⟩ from fun h => hmn (congrArg Sigma.fst h)]

private lemma dense_span_tensorBasis (b : HilbertBasis κ ℂ ℋ) :
    ∀ n : ℕ, (Submodule.span ℂ (Set.range (fullFockTensorBasisVec b n))).topologicalClosure = ⊤
  | 0 => eq_top_iff.mpr fun c _ => Submodule.le_topologicalClosure _ <| by
    have hc : c.down • fullFockTensorBasisVec b 0 Fin.elim0 = c :=
      ULift.ext <| by rw [fullFockTensorBasisVec, ulift_complex_smul, mul_one]
    exact hc ▸ Submodule.smul_mem _ c.down (Submodule.subset_span ⟨Fin.elim0, rfl⟩)
  | n + 1 => by
    have ih := dense_span_tensorBasis b n
    let S := Submodule.span ℂ (Set.range (fullFockTensorBasisVec b (n + 1)))
    have hmem_right : ∀ (f₀ : Fin n → κ) (u : ℋ),
        fullFockTensorBasisVec b n f₀ ⊗ₜ[ℂ] u ∈ S.topologicalClosure := fun f₀ u => by
      let R := TensorProduct.mkL ℂ (TensorPower ℋ n) ℋ (fullFockTensorBasisVec b n f₀)
      have hmap : (Submodule.span ℂ (Set.range b)).map R.toLinearMap ≤ S := by
        rw [Submodule.map_span_le]; rintro _ ⟨k, rfl⟩
        have heq : fullFockTensorBasisVec b (n + 1) (Fin.snoc f₀ k : Fin (n + 1) → κ) =
            fullFockTensorBasisVec b n f₀ ⊗ₜ[ℂ] b k := by
          rw [fullFockTensorBasisVec, Fin.snoc_last]; congr 2; funext i; simp
        exact show fullFockTensorBasisVec b n f₀ ⊗ₜ[ℂ] b k ∈ S from
          heq ▸ Submodule.subset_span ⟨Fin.snoc f₀ k, rfl⟩
      exact (b.dense_span ▸ (Submodule.topologicalClosure_map R _).trans
        (Submodule.topologicalClosure_mono hmap)) ⟨u, Submodule.mem_top, rfl⟩
    refine eq_top_iff.mpr fun x _ => TensorProduct.inductionOn x (fun v u => ?_)
        (fun _ _ h₁ h₂ => S.topologicalClosure.add_mem h₁ h₂)
    let L : TensorPower ℋ n →L[ℂ] TensorPower ℋ (n + 1) :=
      (TensorProduct.commIsometry ℂ ℋ (TensorPower ℋ n)).toLinearIsometry.toContinuousLinearMap
        ∘L TensorProduct.mkL ℂ ℋ (TensorPower ℋ n) u
    have hmap : (Submodule.span ℂ (Set.range (fullFockTensorBasisVec b n))).map L.toLinearMap ≤
        S.topologicalClosure := by
      rw [Submodule.map_span_le]; rintro _ ⟨f₀, rfl⟩; simpa [L] using hmem_right f₀ u
    exact (ih ▸ (Submodule.topologicalClosure_map L _).trans <|
      (Submodule.topologicalClosure_mono hmap).trans
        S.isClosed_topologicalClosure.submodule_topologicalClosure_eq.le)
      ⟨v, Submodule.mem_top, by simp [L]⟩

private noncomputable def lofCLM (n : ℕ) : TensorPower ℋ n →L[ℂ] FullFock ℋ :=
  (DirectSum.lof ℂ ℕ (TensorPower ℋ) n).mkContinuous 1 fun v => by
    have hsq : ‖DirectSum.lof ℂ ℕ (TensorPower ℋ) n v‖ ^ 2 = ‖v‖ ^ 2 := by
      simpa only [inner_self_eq_norm_sq] using congrArg (RCLike.re (K := ℂ)) <|
        show ⟪DirectSum.lof ℂ ℕ (TensorPower ℋ) n v,
            DirectSum.lof ℂ ℕ (TensorPower ℋ) n v⟫_ℂ = ⟪v, v⟫_ℂ by
          rw [inner_fullFock_lof_lof]; simp only [↓reduceDIte]
    rw [one_mul]; exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

theorem dense_span_fullFockVec (b : HilbertBasis κ ℂ ℋ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (fullFockVec b))).topologicalClosure := by
  let S_alg := Submodule.span ℂ (Set.range fun p : Σ n : ℕ, Fin n → κ =>
    DirectSum.lof ℂ ℕ (TensorPower ℋ) p.1 (fullFockTensorBasisVec b p.1 p.2))
  have hmem_all : ∀ x : FullFock ℋ, x ∈ S_alg.topologicalClosure := fun x => by
    induction x using DirectSum.induction_on with
    | zero => exact S_alg.topologicalClosure.zero_mem
    | of n v =>
      have hmap : (Submodule.span ℂ (Set.range (fullFockTensorBasisVec b n))).map
          (lofCLM (ℋ := ℋ) n).toLinearMap ≤ S_alg := by
        rw [Submodule.map_span_le]; rintro _ ⟨f, rfl⟩; exact Submodule.subset_span ⟨⟨n, f⟩, rfl⟩
      exact (dense_span_tensorBasis b n ▸
        (Submodule.topologicalClosure_map (lofCLM (ℋ := ℋ) n) _).trans
          (Submodule.topologicalClosure_mono hmap)) ⟨v, Submodule.mem_top, rfl⟩
    | add _ _ hx hy => exact S_alg.topologicalClosure.add_mem hx hy
  have hmap_compl : S_alg.map (UniformSpace.Completion.toComplL :
      FullFock ℋ →L[ℂ] FullFockHilbert ℋ).toLinearMap ≤
      Submodule.span ℂ (Set.range (fullFockVec b)) := by
    rw [Submodule.map_span_le]; rintro _ ⟨p, rfl⟩; exact Submodule.subset_span ⟨p, rfl⟩
  exact (UniformSpace.Completion.denseRange_coe.topologicalClosure_map_submodule
    (eq_top_iff.mpr fun x _ => hmem_all x)).symm.le.trans
      (Submodule.topologicalClosure_mono hmap_compl)

/-- Orthonormal Hilbert basis of `FullFockHilbert ℋ` induced by `b : HilbertBasis κ ℂ ℋ`. -/
def fullFockHilbertBasis (b : HilbertBasis κ ℂ ℋ) :
    HilbertBasis (Σ n : ℕ, Fin n → κ) ℂ (FullFockHilbert ℋ) :=
  HilbertBasis.mk (orthonormal_fullFockVec b) (dense_span_fullFockVec b)

@[simp]
theorem fullFockHilbertBasis_apply (b : HilbertBasis κ ℂ ℋ) (p : Σ n : ℕ, Fin n → κ) :
    fullFockHilbertBasis b p = fullFockVec b p := by
  rw [fullFockHilbertBasis, HilbertBasis.coe_mk]

/-- Grand canonical Hamiltonian $K = \mathrm{d}\Gamma(H) - \mu N$ on `FullFockHilbert ℋ`,
diagonal in `fullFockHilbertBasis b` with eigenvalues $\sum_{i=1}^n (\lambda_{f(i)} - \mu)$. -/
@[expose]
def fullGrandCanonicalHam (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (μ : ℝ) :
    FullFockHilbert ℋ →ₗ.[ℂ] FullFockHilbert ℋ :=
  diagPMap (fullFockHilbertBasis b) (fun p => ∑ i : Fin p.1, (lam (p.2 i) - μ))

theorem fullGrandCanonicalHam_def (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (μ : ℝ) :
    fullGrandCanonicalHam b lam μ =
      diagPMap (fullFockHilbertBasis b) (fun p => ∑ i : Fin p.1, (lam (p.2 i) - μ)) := rfl

theorem fullGrandCanonicalHam_basis (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (μ : ℝ)
    (p : Σ n : ℕ, Fin n → κ) :
    ∃ hk : fullFockVec b p ∈ (fullGrandCanonicalHam b lam μ).domain,
      fullGrandCanonicalHam b lam μ ⟨fullFockVec b p, hk⟩ =
        ((∑ i : Fin p.1, (lam (p.2 i) - μ) : ℝ) : ℂ) • fullFockVec b p := by
  rw [fullGrandCanonicalHam_def]; simpa only [fullFockHilbertBasis_apply] using
    diagPMap_eigenbasis (fullFockHilbertBasis b) (fun p => ∑ i : Fin p.1, (lam (p.2 i) - μ)) p

theorem isSelfAdjoint_fullGrandCanonicalHam (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (μ : ℝ) :
    IsSelfAdjoint (fullGrandCanonicalHam b lam μ) :=
  fullGrandCanonicalHam_def b lam μ ▸ isSelfAdjoint_diagPMap _ _

theorem isNonnegative_fullGrandCanonicalHam (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ} {μ : ℝ}
    (hμ : ∀ k, μ ≤ lam k) : (fullGrandCanonicalHam b lam μ).IsNonnegative :=
  fullGrandCanonicalHam_def b lam μ ▸ isNonnegative_diagPMap_of_nonneg _ fun p =>
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hμ (p.2 i))

theorem hasCompactResolvent_fullGrandCanonicalHam (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hlim : Tendsto lam cofinite atTop) {m μ : ℝ} (hmin : ∀ k, m ≤ lam k) (hμ : μ < m) :
    (fullGrandCanonicalHam b lam μ).HasCompactResolvent := by
  classical
  rw [fullGrandCanonicalHam_def]
  refine hasCompactResolvent_diagPMap (fullFockHilbertBasis b)
    (Filter.tendsto_atTop.mpr fun R => ?_)
  let δ : ℝ := m - μ; have hδ : 0 < δ := sub_pos.mpr hμ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (R / δ)
  let s : Finset κ := (finite_eigenbasis_le hlim (R + μ)).toFinset
  rw [Filter.eventually_cofinite]
  refine (Set.finite_range fun q : Σ n : Fin N₀, (Fin n.1 → s) =>
      (⟨q.1.1, fun i => (q.2 i : κ)⟩ : Σ n : ℕ, Fin n → κ)).subset ?_
  rintro ⟨n, f⟩ hn; rw [Set.mem_ofPred_eq, not_le] at hn
  have hn_lt : n < N₀ := by
    by_contra hge
    have hsum_ge : (n : ℝ) * δ ≤ ∑ i : Fin n, (lam (f i) - μ) :=
      (by simp : (n : ℝ) * δ = ∑ _i : Fin n, δ) ▸
        Finset.sum_le_sum fun i _ => sub_le_sub_right (hmin (f i)) μ
    linarith [(div_lt_iff₀ hδ).mp hN₀,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hge)) hδ.le]
  refine ⟨⟨⟨n, hn_lt⟩, fun i => ⟨f i, ?_⟩⟩, rfl⟩
  by_contra hnot
  have hgt : R + μ < lam (f i) :=
    lt_of_not_ge fun hle => hnot (by simpa [s, Set.Finite.mem_toFinset] using hle)
  linarith [Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hμ.le.trans (hmin (f j))))
    (Finset.mem_univ i)]

private lemma summable_pi_prod {κ₀ : Type*} {a : κ₀ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha : Summable a) :
    ∀ n : ℕ,
      Summable (fun f : Fin n → κ₀ => ∏ i : Fin n, a (f i)) ∧
        (∑' f : Fin n → κ₀, ∏ i : Fin n, a (f i)) = (∑' k : κ₀, a k) ^ n
  | 0 => ⟨Summable.of_finite, by simp⟩
  | n + 1 => by
    obtain ⟨ih_sum, ih_eq⟩ := summable_pi_prod ha_nn ha n
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => κ₀)
    have hsum_prod : Summable fun p : κ₀ × (Fin n → κ₀) => a p.1 * ∏ i : Fin n, a (p.2 i) :=
      (summable_prod_of_nonneg fun p => mul_nonneg (ha_nn p.1)
        (Finset.prod_nonneg fun i _ => ha_nn _)).mpr
        ⟨fun k => ih_sum.mul_left (a k), by simp_rw [tsum_mul_left]; exact ha.mul_right _⟩
    refine ⟨e.summable_iff.mp <| hsum_prod.congr fun ⟨k, f⟩ => by simp [e, Fin.prod_univ_succ],
      ?_⟩
    rw [← e.tsum_eq (fun f => ∏ i : Fin (n + 1), a (f i)),
      show (fun p : κ₀ × (Fin n → κ₀) => ∏ i : Fin (n + 1), a (e p i)) =
        fun p => a p.1 * ∏ i : Fin n, a (p.2 i) from
        funext fun ⟨k, f⟩ => by simp [e, Fin.prod_univ_succ],
      ← ha.tsum_mul_tsum ih_sum hsum_prod, ih_eq, pow_succ']

variable [CompleteSpace ℋ]

private lemma fullGrandCanonicalHam_exp_eq (lam : κ → ℝ) (β μ : ℝ) (p : Σ n : ℕ, Fin n → κ) :
    Real.exp (-β * ∑ i : Fin p.1, (lam (p.2 i) - μ)) =
      ∏ i : Fin p.1, (Real.exp (-β * lam (p.2 i)) * Real.exp (β * μ)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [← Real.exp_add]; congr 1; ring

omit [CompleteSpace ℋ] in
private lemma fullGrandCanonicalHam_eigen_min {H : ℋ →ₗ.[ℂ] ℋ} {μ : ℝ} (hμ : μ < minSpectrum H)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ} (hmin : ∀ k, minSpectrum H ≤ lam k)
    (p : Σ n : ℕ, Fin n → κ) :
    minSpectrum (fullGrandCanonicalHam b lam μ) ≤ ∑ i : Fin p.1, (lam (p.2 i) - μ) := by
  obtain ⟨hk, heq⟩ := fullGrandCanonicalHam_basis b lam μ ⟨0, Fin.elim0⟩
  have hmem : (0 : ℝ) ∈ realSpectrum (fullGrandCanonicalHam b lam μ) :=
    mem_realSpectrum_iff.mpr <|
    eigenvalue_mem_spectrum ((orthonormal_fullFockVec b).ne_zero _) ⟨hk, by simpa using heq⟩
  exact (minSpectrum_le_of_mem_realSpectrum_of_bddBelow (isSpectralBddBelow_of_isNonnegative
    (isSelfAdjoint_fullGrandCanonicalHam b lam μ)
    (isNonnegative_fullGrandCanonicalHam b fun k => hμ.le.trans (hmin k))) hmem).trans
    (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hμ.le.trans (hmin (p.2 i))))

private lemma fullGrandCanonicalHam_gibbs_setup {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {β : ℝ} (hβ : 0 < β) {μ : ℝ} (htc : IsGibbsTraceClass H hH β)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) :
    let a : κ → ℝ := fun k => Real.exp (-β * lam k) * Real.exp (β * μ)
    (∀ n : ℕ, Summable (fun f : Fin n → κ => ∏ i : Fin n, a (f i)) ∧
      (∑' f : Fin n → κ, ∏ i : Fin n, a (f i)) =
        (partitionFunc H hH β * Real.exp (β * μ)) ^ n) ∧
      (Summable (fun p : Σ n : ℕ, Fin n → κ => ∏ i : Fin p.1, a (p.2 i)) ↔
        partitionFunc H hH β * Real.exp (β * μ) < 1) ∧
      ∀ p, ∃ hk : fullFockHilbertBasis b p ∈ (fullGrandCanonicalHam b lam μ).domain,
        fullGrandCanonicalHam b lam μ ⟨fullFockHilbertBasis b p, hk⟩ =
          ((∑ i : Fin p.1, (lam (p.2 i) - μ) : ℝ) : ℂ) • fullFockHilbertBasis b p := by
  have hs := (isGibbsTraceClass_iff_summable hH b hev hmin hβ.le).mp htc
  have ha_nn : ∀ k, 0 ≤ Real.exp (-β * lam k) * Real.exp (β * μ) := fun _ => by positivity
  have ha_tsum : (∑' k : κ, Real.exp (-β * lam k) * Real.exp (β * μ)) =
      partitionFunc H hH β * Real.exp (β * μ) := by
    rw [partitionFunc_eq_tsum hH b hev hmin hβ.le, ← hs.tsum_mul_right]
  have hpi := summable_pi_prod ha_nn (hs.mul_right _)
  refine ⟨fun n => ⟨(hpi n).1, by rw [(hpi n).2, ha_tsum]⟩, ?_, fun p => by
    simpa only [fullFockHilbertBasis_apply] using fullGrandCanonicalHam_basis b lam μ p⟩
  rw [summable_sigma_of_nonneg (fun p => Finset.prod_nonneg fun i _ => ha_nn _)]
  have hiff : (Summable fun n : ℕ => ∑' f : Fin n → κ, ∏ i : Fin n,
      Real.exp (-β * lam (f i)) * Real.exp (β * μ)) ↔
      partitionFunc H hH β * Real.exp (β * μ) < 1 := by
    simp_rw [fun n => (hpi n).2, ha_tsum, summable_geometric_iff_norm_lt_one,
      Real.norm_of_nonneg (mul_nonneg (partitionFunc_nonneg H hH hβ.le) (Real.exp_pos _).le)]
  exact ⟨fun h => hiff.mp h.2, fun h => ⟨fun n => (hpi n).1, hiff.mpr h⟩⟩

/-- **Threshold and series `\eqref{gfip}` (`main.tex:551`)**: for `0 < β`, `μ < minSpectrum H`,
and `IsGibbsTraceClass H hH β`, the Gibbs trace-class condition for `K = dΓ(H) - μ N` is
equivalent to `partitionFunc H hH β * Real.exp (β * μ) < 1`. -/
theorem isGibbsTraceClass_fullGrandCanonicalHam_iff {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {β : ℝ} (hβ : 0 < β) {μ : ℝ} (hμ : μ < minSpectrum H) (htc : IsGibbsTraceClass H hH β)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) :
    IsGibbsTraceClass (fullGrandCanonicalHam b lam μ)
        (isSelfAdjoint_fullGrandCanonicalHam b lam μ) β ↔
      partitionFunc H hH β * Real.exp (β * μ) < 1 := by
  obtain ⟨_, hiff, hK_ev⟩ := fullGrandCanonicalHam_gibbs_setup hH hβ htc b hev hmin
  rw [isGibbsTraceClass_iff_summable (isSelfAdjoint_fullGrandCanonicalHam b lam μ)
    (fullFockHilbertBasis b) hK_ev (fullGrandCanonicalHam_eigen_min hμ b hmin) hβ.le]
  simpa only [fullGrandCanonicalHam_exp_eq] using hiff

/-- **Series formula `\eqref{gfip}` (`main.tex:551`)**: under
`partitionFunc H hH β * Real.exp (β * μ) < 1`,
`partitionFunc K hK β = ∑' n : ℕ, partitionFunc H hH β ^ n * Real.exp (β * μ) ^ n`. -/
theorem partitionFunc_fullGrandCanonicalHam_eq_tsum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {β : ℝ} (hβ : 0 < β) {μ : ℝ} (hμ : μ < minSpectrum H) (htc : IsGibbsTraceClass H hH β)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k)
    (hlt : partitionFunc H hH β * Real.exp (β * μ) < 1) :
    partitionFunc (fullGrandCanonicalHam b lam μ)
        (isSelfAdjoint_fullGrandCanonicalHam b lam μ) β =
      ∑' n : ℕ, partitionFunc H hH β ^ n * Real.exp (β * μ) ^ n := by
  obtain ⟨hpi, hiff, hK_ev⟩ := fullGrandCanonicalHam_gibbs_setup hH hβ htc b hev hmin
  rw [partitionFunc_eq_tsum (isSelfAdjoint_fullGrandCanonicalHam b lam μ)
    (fullFockHilbertBasis b) hK_ev (fullGrandCanonicalHam_eigen_min hμ b hmin) hβ.le]
  simp_rw [fullGrandCanonicalHam_exp_eq]
  rw [(hiff.mpr hlt).tsum_sigma' (fun n => (hpi n).1)]
  exact tsum_congr fun n => by rw [(hpi n).2, mul_pow]

/-- **Closed-form formula `\eqref{gfip0}` (`main.tex:539`)**: under
`partitionFunc H hH β * Real.exp (β * μ) < 1`,
`partitionFunc K hK β = (1 - partitionFunc H hH β * Real.exp (β * μ))⁻¹`. -/
theorem partitionFunc_fullGrandCanonicalHam_eq_inv {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {β : ℝ} (hβ : 0 < β) {μ : ℝ} (hμ : μ < minSpectrum H) (htc : IsGibbsTraceClass H hH β)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k)
    (hlt : partitionFunc H hH β * Real.exp (β * μ) < 1) :
    partitionFunc (fullGrandCanonicalHam b lam μ)
        (isSelfAdjoint_fullGrandCanonicalHam b lam μ) β =
      (1 - partitionFunc H hH β * Real.exp (β * μ))⁻¹ := by
  rw [partitionFunc_fullGrandCanonicalHam_eq_tsum hH hβ hμ htc b hev hmin hlt]
  simp_rw [← mul_pow]
  exact tsum_geometric_of_lt_one
    (mul_nonneg (partitionFunc_nonneg H hH hβ.le) (Real.exp_pos _).le) hlt

/-- **Gibbs paradox $1/n!$ correction `\eqref{gfipp}` (`main.tex:557`)**:
`∑' n, (ζ(β)^n / n!) * z^n = Z₀(β, z)`. -/
theorem tsum_partitionFunc_pow_div_factorial_eq_boltzmann (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (β z : ℝ) :
    (∑' n : ℕ, (partitionFunc H hH β ^ n / (n.factorial : ℝ)) * z ^ n) =
      grandPartitionBoltzmann H hH β z := by
  rw [show (fun n : ℕ => (partitionFunc H hH β ^ n / (n.factorial : ℝ)) * z ^ n) =
      fun n : ℕ => (z * partitionFunc H hH β) ^ n / (n.factorial : ℝ) from funext fun n => by
        rw [mul_pow, div_mul_eq_mul_div, mul_comm (z ^ n)],
    ← congrFun NormedSpace.exp_eq_tsum_div (z * partitionFunc H hH β), ← Real.exp_eq_exp_ℝ,
    grandPartitionBoltzmann_def]

end FullFockGibbs

/-! ### Part 4: Low-Density Regime (`main.tex:572-575`) -/

section LowDensity

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- On a finite-dimensional complex Hilbert space, any self-adjoint operator has compact
resolvent. -/
theorem hasCompactResolvent_of_finiteDimensional [FiniteDimensional ℂ ℋ]
    {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H) : H.HasCompactResolvent :=
  (hH.hasCompactResolvent_iff_isCompactOperator_resolvent (z := -Complex.I) (by simp)).mpr <|
    ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := ℋ)).mpr inferInstance).comp_clm
      (H.resolvent (-Complex.I))

/-- On a finite-dimensional complex Hilbert space, any self-adjoint operator has lower-bounded
real spectrum. -/
theorem isSpectralBddBelow_of_finiteDimensional [FiniteDimensional ℂ ℋ]
    {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H) : IsSpectralBddBelow H := by
  obtain ⟨κ, b, lam, hev⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
    (hasCompactResolvent_of_finiteDimensional hH)
  have := b.orthonormal.linearIndependent.finite
  have hlim : Tendsto lam cofinite atTop := by simp [Filter.cofinite_eq_bot]
  rw [isSpectralBddBelow_iff, (spectrum_eq_ofReal_range_eigenvalues hH b hlim hev).2]
  exact (Set.finite_range lam).bddBelow

private lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f ((1 + t)⁻¹ - (1 - t)) t := fun t ht =>
    (by simpa using ((hasDerivAt_id' t).const_add 1).log (by linarith [Set.mem_Ici.mp ht]) :
      HasDerivAt (fun s => Real.log (1 + s)) (1 + t)⁻¹ t).fun_sub
      (by simpa using (hasDerivAt_id' t).fun_sub (((hasDerivAt_id' t).pow 2).div_const 2))
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by
      have ht0 : 0 < t := by simpa [interior_Ici] using ht
      rw [(hd t ht0.le).deriv, show (1 + t)⁻¹ - (1 - t) = t ^ 2 / (1 + t) by
        field_simp [(by linarith : 1 + t ≠ 0)]; ring]
      exact div_nonneg (sq_nonneg t) (by linarith)
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [f] at h0; norm_num at h0; linarith

private lemma neg_log_one_sub_div_bounds_of_neg {q z c C : ℝ} (hq : q < 0) (hz : 0 < z)
    (hc : 0 ≤ c) (hcC : c ≤ C) :
    (1 - z * (-q) * C / 2) * z * c ≤ -(Real.log (1 - z * q * c)) / q ∧
      0 ≤ -(Real.log (1 - z * q * c)) / q ∧ -(Real.log (1 - z * q * c)) / q ≤ 1 * z * c := by
  have hnq : 0 < -q := neg_pos.mpr hq
  have hpos : 0 < 1 - z * q * c := by nlinarith [mul_nonneg hz.le hc]
  have hinv_nn : 0 ≤ (-q)⁻¹ := (inv_pos.mpr hnq).le
  simp_rw [show -(Real.log (1 - z * q * c)) / q = (-q)⁻¹ * Real.log (1 - z * q * c) by ring]
  refine ⟨?_, mul_nonneg hinv_nn (Real.log_nonneg (by nlinarith [mul_nonneg hz.le hc])),
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hinv_nn).trans_eq
      (by field_simp [hq.ne]; ring)⟩
  let x : ℝ := z * (-q) * c
  have h2 : (-q)⁻¹ * (x - x ^ 2 / 2) ≤ (-q)⁻¹ * Real.log (1 - z * q * c) := by
    rw [show 1 - z * q * c = 1 + x by dsimp [x]; ring]
    exact mul_le_mul_of_nonneg_left
      (sub_sq_div_two_le_log_one_add (mul_nonneg (mul_nonneg hz.le hnq.le) hc)) hinv_nn
  have h3 : (-q)⁻¹ * (x - x ^ 2 / 2) = (1 - z * (-q) * c / 2) * z * c := by
    dsimp [x]; field_simp [hq.ne]; ring
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [show z * (-q) * c / 2 ≤ z * (-q) * C / 2 by gcongr]) hz.le) hc).trans (h3 ▸ h2)

private lemma neg_log_one_sub_div_bounds_of_pos {q z c C : ℝ} (hq : 0 < q) (hz : 0 < z)
    (hc : 0 ≤ c) (hcC : c ≤ C) (hzqC : z * q * C < 1) :
    1 * z * c ≤ -(Real.log (1 - z * q * c)) / q ∧
      0 ≤ -(Real.log (1 - z * q * c)) / q ∧
      -(Real.log (1 - z * q * c)) / q ≤ (1 - z * q * C)⁻¹ * z * c := by
  have hzq : 0 ≤ z * q := mul_nonneg hz.le hq.le
  have hpos : 0 < 1 - z * q * c := by linarith [mul_le_mul_of_nonneg_left hcC hzq]
  have hlow : 1 * z * c ≤ -(Real.log (1 - z * q * c)) / q :=
    (by field_simp [hq.ne'] : 1 * z * c = (z * q * c) / q).le.trans
      (div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hpos]) hq.le)
  refine ⟨hlow, (by positivity : 0 ≤ 1 * z * c).trans hlow, ?_⟩
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at h1
  have heq : (1 - z * q * c)⁻¹ - 1 = (z * q * c) / (1 - z * q * c) := by
    field_simp [hpos.ne']; ring
  have h3 : (z * q * c) / (1 - z * q * c) ≤ (z * q * c) / (1 - z * q * C) :=
    div_le_div_of_nonneg_left (mul_nonneg hzq hc) (sub_pos.mpr hzqC)
      (by linarith [mul_le_mul_of_nonneg_left hcC hzq])
  exact (div_le_div_of_nonneg_right (by linarith) hq.le).trans_eq (by field_simp [hq.ne'])

private lemma log_grandPartition_div_between {κ : Type*} {H : ℋ →ₗ.[ℂ] ℋ} {hH : IsSelfAdjoint H}
    {b : HilbertBasis κ ℂ ℋ} {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (hmin : ∀ k, minSpectrum H ≤ lam k) {q β z A B : ℝ} (hq : q ≠ 0) (hβ : 0 ≤ β) (hz : 0 < z)
    (hv : ValidQuonRegion (minSpectrum H) q β z)
    (hsum_c : Summable fun k : κ => Real.exp (-β * lam k))
    (hbd : ∀ k, A * z * Real.exp (-β * lam k) ≤
        -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q ∧
      0 ≤ -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q ∧
      -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q ≤ B * z * Real.exp (-β * lam k)) :
    A * partitionFunc H hH β ≤ Real.log (grandPartition H hH q β z) / z ∧
      Real.log (grandPartition H hH q β z) / z ≤ B * partitionFunc H hH β := by
  have hsum_log : Summable fun k : κ => -(Real.log (1 - z * q * Real.exp (-β * lam k))) / q :=
    (hsum_c.mul_left (B * z)).of_nonneg_of_le (fun k => (hbd k).2.1) (fun k => (hbd k).2.2)
  have hlog_eq := log_grandPartition_eq_tsum hH b hev hmin hv; rw [ite_eq_right hq] at hlog_eq
  have hzeta_eq := partitionFunc_eq_tsum hH b hev hmin hβ
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hz, mul_right_comm, hlog_eq, hzeta_eq, ← hsum_c.tsum_mul_left]
    exact (hsum_c.mul_left (A * z)).tsum_le_tsum (fun k => (hbd k).1) hsum_log
  · rw [div_le_iff₀ hz, mul_right_comm, hlog_eq, hzeta_eq, ← hsum_c.tsum_mul_left]
    exact hsum_log.tsum_le_tsum (fun k => (hbd k).2.2) (hsum_c.mul_left (B * z))

private lemma tendsto_log_grandPartition_div_nhdsGT_zero {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent) (q : ℝ) (hq : q ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    Tendsto (fun z => Real.log (grandPartition H hH q β z) / z)
      (𝓝[>] 0) (𝓝 (partitionFunc H hH β)) := by
  obtain ⟨κ, b, lam, -, -, -, hev⟩ := exists_eigenbasis_of_isSpectralBddBelow hH hH_bd hH_cr
  have hmin : ∀ k, minSpectrum H ≤ lam k := fun k =>
    minSpectrum_le_of_mem_realSpectrum_of_bddBelow hH_bd
      ((mem_realSpectrum_iff).mpr (eigenvalue_mem_spectrum (b.orthonormal.ne_zero k) (hev k)))
  have hsum_c : Summable fun k : κ => Real.exp (-β * lam k) :=
    (isGibbsTraceClass_iff_summable hH b hev hmin hβ).mp htc
  have hc_le : ∀ k, Real.exp (-β * lam k) ≤ Real.exp (-β * minSpectrum H) := fun k =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hmin k) (neg_nonpos.mpr hβ))
  let C : ℝ := Real.exp (-β * minSpectrum H)
  rcases lt_or_gt_of_ne hq with hqn | hqp
  · have hlow_lim : Tendsto (fun z => (1 - z * (-q) * C / 2) * partitionFunc H hH β)
        (𝓝[>] 0) (𝓝 (partitionFunc H hH β)) := by
      have hc : Continuous fun z : ℝ => (1 - z * (-q) * C / 2) * partitionFunc H hH β := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h_ev : ∀ᶠ z in 𝓝[>] 0,
        (1 - z * (-q) * C / 2) * partitionFunc H hH β ≤ Real.log (grandPartition H hH q β z) / z ∧
        Real.log (grandPartition H hH q β z) / z ≤ 1 * partitionFunc H hH β :=
      Filter.Eventually.mono self_mem_nhdsWithin fun z hz =>
        log_grandPartition_div_between hev hmin hq hβ hz ⟨hβ, hz.le, Or.inl hqn.le⟩
          hsum_c fun k =>
            neg_log_one_sub_div_bounds_of_neg hqn hz (Real.exp_pos _).le (hc_le k)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim (by simp)
      (h_ev.mono fun _ h => h.1) (h_ev.mono fun _ h => h.2)
  · have hC : 0 < C := Real.exp_pos _; let z₁ : ℝ := (2 * q * C)⁻¹
    have hupp_lim : Tendsto (fun z => (1 - z * q * C)⁻¹ * partitionFunc H hH β)
        (𝓝[>] 0) (𝓝 (partitionFunc H hH β)) := by
      have hc : ContinuousAt (fun z : ℝ => (1 - z * q * C)⁻¹ * partitionFunc H hH β) 0 := by
        fun_prop (disch := norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h_ev : ∀ᶠ z in 𝓝[>] 0,
        1 * partitionFunc H hH β ≤ Real.log (grandPartition H hH q β z) / z ∧
        Real.log (grandPartition H hH q β z) / z ≤ (1 - z * q * C)⁻¹ * partitionFunc H hH β := by
      filter_upwards [Ioo_mem_nhdsGT (by dsimp [z₁]; positivity : 0 < z₁)] with z hz
      have hzqC : z * q * C < 1 := by
        have h2 : z * (2 * q * C) < 1 :=
          (lt_div_iff₀ (by positivity : 0 < 2 * q * C)).mp (by simpa [z₁, one_div] using hz.2)
        nlinarith [mul_pos hz.1 hqp, hC]
      exact log_grandPartition_div_between hev hmin hq hβ hz.1 ⟨hβ, hz.1.le, Or.inr hzqC⟩ hsum_c
        fun k => neg_log_one_sub_div_bounds_of_pos hqp hz.1 (Real.exp_pos _).le (hc_le k) hzqC
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simp) hupp_lim
      (h_ev.mono fun _ h => h.1) (h_ev.mono fun _ h => h.2)

/-- **Low-density regime (`main.tex:574-575`)**:
$\lim_{z \to 0^+} \frac{Z_q(\beta, z) - 1}{z} = \zeta(\beta)$ for all $q \in \mathbb{R}$. -/
theorem tendsto_grandPartition_sub_one_div_nhdsGT_zero {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent) (q : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    Tendsto (fun z => (grandPartition H hH q β z - 1) / z)
      (𝓝[>] 0) (𝓝 (partitionFunc H hH β)) := by
  by_cases hq : q = 0
  · subst hq; simp only [grandPartition_zero, grandPartitionBoltzmann_def]
    have hd : HasDerivAt (fun z : ℝ => Real.exp (z * partitionFunc H hH β))
        (partitionFunc H hH β) 0 := by
      simpa using ((hasDerivAt_id 0).mul_const (partitionFunc H hH β)).exp
    refine (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun z _ => by simp [slope_def_field])
  · let L₀ : ℝ → ℝ := fun z => if z ≤ 0 then 0 else Real.log (grandPartition H hH q β z)
    have hIci : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
    have hL₀_deriv : HasDerivWithinAt L₀ (partitionFunc H hH β) (Set.Ici 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope, hIci]
      exact (tendsto_log_grandPartition_div_nhdsGT_zero hH hH_bd hH_cr q hq hβ htc).congr'
        (Filter.Eventually.mono self_mem_nhdsWithin fun z hz => by
          rw [slope_def_field]; simp [L₀, not_le_of_gt hz])
    have hexp_deriv : HasDerivWithinAt (fun z => Real.exp (L₀ z))
        (partitionFunc H hH β) (Set.Ici 0) 0 := by
      have hd := (Real.hasDerivAt_exp (L₀ 0)).comp_hasDerivWithinAt 0 hL₀_deriv
      rwa [show L₀ 0 = 0 by simp [L₀], Real.exp_zero, one_mul] at hd
    rw [hasDerivWithinAt_iff_tendsto_slope, hIci] at hexp_deriv
    refine hexp_deriv.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun z hz => ?_)
    rw [slope_def_field]
    simp [L₀, not_le_of_gt hz, Real.exp_log (grandPartition_pos H hH q β z)]

/-- **Low-density equivalence with Boltzmann (`main.tex:574-575`)**:
$Z_q(\beta, z) / Z_0(\beta, z) \to 1$ as $z \to 0^+$. -/
theorem tendsto_grandPartition_div_boltzmann_nhdsGT_zero {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_bd : IsSpectralBddBelow H) (hH_cr : H.HasCompactResolvent) (q : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (htc : IsGibbsTraceClass H hH β) :
    Tendsto (fun z => grandPartition H hH q β z / grandPartitionBoltzmann H hH β z)
      (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun z => grandPartition H hH q β z) (𝓝[>] 0) (𝓝 1) := by
    have hlim1 := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
        (tendsto_grandPartition_sub_one_div_nhdsGT_zero hH hH_bd hH_cr q hβ htc))
    rw [show 1 + 0 * partitionFunc H hH β = 1 by ring] at hlim1
    refine hlim1.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun z hz => ?_)
    simp only [id_eq]; field_simp [hz.ne']; ring
  have h0 : Tendsto (fun z => grandPartitionBoltzmann H hH β z) (𝓝[>] 0) (𝓝 1) := by
    simpa [grandPartitionBoltzmann_def] using ((contDiff_grandPartitionBoltzmann_z H hH
      β).continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hdiv := h1.div h0 one_ne_zero; rw [div_one] at hdiv; exact hdiv.congr fun _ => rfl

/-- Finite-dimensional corollary of `tendsto_grandPartition_sub_one_div_nhdsGT_zero`
(`main.tex:572-575`). -/
theorem tendsto_grandPartition_sub_one_div_nhdsGT_zero_of_finiteDimensional
    [FiniteDimensional ℂ ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H) (q : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) :
    Tendsto (fun z => (grandPartition H hH q β z - 1) / z) (𝓝[>] 0) (𝓝 (partitionFunc H hH β)) :=
  tendsto_grandPartition_sub_one_div_nhdsGT_zero hH (isSpectralBddBelow_of_finiteDimensional hH)
    (hasCompactResolvent_of_finiteDimensional hH) q hβ
    (isGibbsTraceClass_of_finiteDimensional H hH β)

/-- Finite-dimensional corollary of `tendsto_grandPartition_div_boltzmann_nhdsGT_zero`
(`main.tex:572-575`). -/
theorem tendsto_grandPartition_div_boltzmann_nhdsGT_zero_of_finiteDimensional
    [FiniteDimensional ℂ ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H) (q : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) :
    Tendsto (fun z => grandPartition H hH q β z / grandPartitionBoltzmann H hH β z)
      (𝓝[>] 0) (𝓝 1) :=
  tendsto_grandPartition_div_boltzmann_nhdsGT_zero hH (isSpectralBddBelow_of_finiteDimensional hH)
    (hasCompactResolvent_of_finiteDimensional hH) q hβ
    (isGibbsTraceClass_of_finiteDimensional H hH β)

end LowDensity

/-! ### Part 5: Section 3 — One-Mode Model (`main.tex:577-620`) -/

section OneModeModel

/-- One-mode Hamiltonian $H = \varepsilon_0 I$ acting on the one-dimensional Hilbert space `ℂ`
(`main.tex:594`). -/
@[expose]
def oneModeHamiltonian (ε₀ : ℝ) : ℂ →ₗ.[ℂ] ℂ :=
  (((ε₀ : ℂ) • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤

theorem oneModeHamiltonian_def (ε₀ : ℝ) :
    oneModeHamiltonian ε₀ =
      (((ε₀ : ℂ) • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤ := rfl

theorem isSelfAdjoint_oneModeHamiltonian (ε₀ : ℝ) : IsSelfAdjoint (oneModeHamiltonian ε₀) := by
  rw [oneModeHamiltonian_def]; refine LinearPMap.isSelfAdjoint_toPMap_top ?_
  change star ((ε₀ : ℂ) • ContinuousLinearMap.id ℂ ℂ) = (ε₀ : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hid : star (ContinuousLinearMap.id ℂ ℂ) = ContinuousLinearMap.id ℂ ℂ :=
    ContinuousLinearMap.adjoint_id
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, hid]

theorem isNonnegative_oneModeHamiltonian_of_nonneg {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) :
    (oneModeHamiltonian ε₀).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; intro x
  have hre : RCLike.re ⟪(x : ℂ), (oneModeHamiltonian ε₀ x : ℂ)⟫_ℂ = ε₀ * ‖(x : ℂ)‖ ^ 2 := by
    change RCLike.re ⟪(x : ℂ), (ε₀ : ℂ) • (x : ℂ)⟫_ℂ = _
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [hre]; positivity

theorem hasCompactResolvent_oneModeHamiltonian (ε₀ : ℝ) :
    (oneModeHamiltonian ε₀).HasCompactResolvent :=
  hasCompactResolvent_of_finiteDimensional (isSelfAdjoint_oneModeHamiltonian ε₀)

theorem isSpectralBddBelow_oneModeHamiltonian (ε₀ : ℝ) :
    IsSpectralBddBelow (oneModeHamiltonian ε₀) :=
  isSpectralBddBelow_of_finiteDimensional (isSelfAdjoint_oneModeHamiltonian ε₀)

private noncomputable def oneModeBasis : HilbertBasis Unit ℂ ℂ :=
  HilbertBasis.mk (v := fun _ : Unit => (1 : ℂ)) (orthonormal_iff_ite.mpr fun _ _ => by simp)
    (fun c _ => Submodule.le_topologicalClosure _
      (by rw [Set.range_const, Submodule.mem_span_singleton]; exact ⟨c, by simp⟩))

private lemma oneModeHamiltonian_eigenbasis (ε₀ : ℝ) (u : Unit) :
    ∃ hk : oneModeBasis u ∈ (oneModeHamiltonian ε₀).domain,
      oneModeHamiltonian ε₀ ⟨oneModeBasis u, hk⟩ = (ε₀ : ℂ) • oneModeBasis u :=
  ⟨trivial, by change (ε₀ : ℂ) • oneModeBasis u = _; rfl⟩

theorem realSpectrum_oneModeHamiltonian (ε₀ : ℝ) :
    realSpectrum (oneModeHamiltonian ε₀) = {ε₀} := by
  have hlim : Tendsto (fun _ : Unit => ε₀) cofinite atTop := by simp
  rw [(spectrum_eq_ofReal_range_eigenvalues (isSelfAdjoint_oneModeHamiltonian ε₀)
    oneModeBasis hlim (oneModeHamiltonian_eigenbasis ε₀)).2]; ext r; simp

theorem minSpectrum_oneModeHamiltonian (ε₀ : ℝ) : minSpectrum (oneModeHamiltonian ε₀) = ε₀ := by
  rw [minSpectrum_def, realSpectrum_oneModeHamiltonian, csInf_singleton]

theorem multiplicity_oneModeHamiltonian (ε₀ : ℝ) :
    multiplicity (oneModeHamiltonian ε₀) (isSelfAdjoint_oneModeHamiltonian ε₀) ε₀ = 1 := by
  have hlim : Tendsto (fun _ : Unit => ε₀) cofinite atTop := by simp
  rw [(spectralProj_eq_sum_rankOne (isSelfAdjoint_oneModeHamiltonian ε₀)
    oneModeBasis hlim (oneModeHamiltonian_eigenbasis ε₀) ε₀).2]; simp

theorem partitionFunc_oneModeHamiltonian (ε₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    partitionFunc (oneModeHamiltonian ε₀) (isSelfAdjoint_oneModeHamiltonian ε₀) β =
      Real.exp (-β * ε₀) := by
  rw [partitionFunc_eq_tsum (isSelfAdjoint_oneModeHamiltonian ε₀) oneModeBasis
    (oneModeHamiltonian_eigenbasis ε₀) (fun _ => (minSpectrum_oneModeHamiltonian ε₀).le) hβ]
  simp

theorem grandPartitionBoltzmann_oneModeHamiltonian (ε₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) :
    grandPartitionBoltzmann (oneModeHamiltonian ε₀) (isSelfAdjoint_oneModeHamiltonian ε₀) β z =
      Real.exp (z * Real.exp (-β * ε₀)) := by
  rw [grandPartitionBoltzmann_def, partitionFunc_oneModeHamiltonian ε₀ hβ]

theorem grandPartition_oneModeHamiltonian (ε₀ : ℝ) {q β z : ℝ}
    (hβ : 0 ≤ β) (hz : 0 ≤ z) (hq : q ≤ 0 ∨ z * q * Real.exp (-β * ε₀) < 1) :
    grandPartition (oneModeHamiltonian ε₀) (isSelfAdjoint_oneModeHamiltonian ε₀) q β z =
      if q = 0 then Real.exp (z * Real.exp (-β * ε₀))
      else Real.exp (-(Real.log (1 - z * q * Real.exp (-β * ε₀))) / q) := by
  have hv : ValidQuonRegion (minSpectrum (oneModeHamiltonian ε₀)) q β z := by
    rw [minSpectrum_oneModeHamiltonian]; exact ⟨hβ, hz, hq⟩
  have hlog := log_grandPartition_eq_tsum (isSelfAdjoint_oneModeHamiltonian ε₀) oneModeBasis
    (oneModeHamiltonian_eigenbasis ε₀) (fun _ => (minSpectrum_oneModeHamiltonian ε₀).le) hv
  rw [← Real.exp_log (grandPartition_pos _ _ q β z), hlog]; simp [apply_ite Real.exp]

theorem grandPartitionBose_oneModeHamiltonian (ε₀ : ℝ) {β z : ℝ}
    (hβ : 0 ≤ β) (hz : 0 ≤ z) (hr : z * Real.exp (-β * ε₀) < 1) :
    grandPartitionBose (oneModeHamiltonian ε₀) (isSelfAdjoint_oneModeHamiltonian ε₀) β z =
      (1 - z * Real.exp (-β * ε₀))⁻¹ := by
  rw [← grandPartition_one,
    grandPartition_oneModeHamiltonian ε₀ hβ hz (Or.inr (by simpa using hr)),
    ite_eq_right_iff.mpr (fun h => absurd h one_ne_zero), mul_one, div_one, ← Real.log_inv,
    Real.exp_log (inv_pos.mpr (sub_pos.mpr hr))]

theorem grandPartitionFermi_oneModeHamiltonian (ε₀ : ℝ) {β z : ℝ} (hβ : 0 ≤ β) (hz : 0 ≤ z) :
    grandPartitionFermi (oneModeHamiltonian ε₀) (isSelfAdjoint_oneModeHamiltonian ε₀) β z =
      1 + z * Real.exp (-β * ε₀) := by
  rw [← grandPartition_neg_one, grandPartition_oneModeHamiltonian ε₀ hβ hz (Or.inl (by norm_num)),
    ite_eq_right_iff.mpr (fun h => absurd h (by norm_num)),
    show 1 - z * (-1) * Real.exp (-β * ε₀) = 1 + z * Real.exp (-β * ε₀) by ring,
    show -(Real.log (1 + z * Real.exp (-β * ε₀))) / (-1 : ℝ) =
      Real.log (1 + z * Real.exp (-β * ε₀)) by ring, Real.exp_log (by positivity)]

/-- **One-mode logarithmic derivative `\eqref{occq1}` (`main.tex:611`, Boltzmann case `q = 0`)**:
$\partial_z \ln Z_0(\beta, z) = e^{-\beta \varepsilon_0}$ for $z > 0$. -/
theorem hasDerivAt_log_grandPartition_oneMode_zero (ε₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) :
    HasDerivAt (fun w => Real.log (grandPartition (oneModeHamiltonian ε₀)
        (isSelfAdjoint_oneModeHamiltonian ε₀) 0 β w)) (Real.exp (-β * ε₀)) z := by
  have heq : (fun w => Real.log (grandPartition (oneModeHamiltonian ε₀)
      (isSelfAdjoint_oneModeHamiltonian ε₀) 0 β w)) = fun w => w * Real.exp (-β * ε₀) :=
    funext fun w => by simp [grandPartitionBoltzmann_oneModeHamiltonian ε₀ hβ w]
  rw [heq]; simpa using (hasDerivAt_id z).mul_const (Real.exp (-β * ε₀))

private lemma hasDerivAt_neg_log_one_sub_div_oneMode (ε₀ q β z : ℝ) (hq : q ≠ 0)
    (hpos : 0 < 1 - z * q * Real.exp (-β * ε₀)) (hpos' : Real.exp (β * ε₀) - q * z ≠ 0) :
    HasDerivAt (fun w => -(Real.log (1 - w * q * Real.exp (-β * ε₀))) / q)
      ((Real.exp (β * ε₀) - q * z)⁻¹) z := by
  have hbase : HasDerivAt (fun w => 1 - w * q * Real.exp (-β * ε₀)) (-q * Real.exp (-β * ε₀)) z :=
    by simpa using ((hasDerivAt_id z).mul_const q |>.mul_const (Real.exp (-β * ε₀))).const_sub 1
  refine ((hbase.log hpos.ne').neg.div_const q).congr_deriv ?_
  rw [show Real.exp (-β * ε₀) = (Real.exp (β * ε₀))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
  field_simp [hq, (Real.exp_pos (β * ε₀)).ne', hpos']

/-- **One-mode logarithmic derivative `\eqref{occq1}` (`main.tex:612`, Fermi-like case `q < 0`)**:
$\partial_z \ln Z_q(\beta, z) = (e^{\beta \varepsilon_0} - q z)^{-1}$ for $z > 0$. -/
theorem hasDerivAt_log_grandPartition_oneMode_neg (ε₀ : ℝ) {q β z : ℝ}
    (hq : q < 0) (hβ : 0 ≤ β) (hz : 0 < z) :
    HasDerivAt (fun w => Real.log (grandPartition (oneModeHamiltonian ε₀)
        (isSelfAdjoint_oneModeHamiltonian ε₀) q β w))
      ((Real.exp (β * ε₀) - q * z)⁻¹) z := by
  have hev : (fun w => -(Real.log (1 - w * q * Real.exp (-β * ε₀))) / q) =ᶠ[𝓝 z]
      (fun w => Real.log (grandPartition (oneModeHamiltonian ε₀)
        (isSelfAdjoint_oneModeHamiltonian ε₀) q β w)) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hz) fun w hw => by
      dsimp only
      rw [grandPartition_oneModeHamiltonian ε₀ hβ hw.le (Or.inl hq.le),
        ite_eq_right_iff.mpr (fun h => absurd h hq.ne), Real.log_exp]
  exact (hasDerivAt_neg_log_one_sub_div_oneMode ε₀ q β z hq.ne
    (by nlinarith [mul_nonneg hz.le (Real.exp_pos (-β * ε₀)).le])
    (by nlinarith [Real.exp_pos (β * ε₀)])).congr_of_eventuallyEq hev.symm

/-- **One-mode logarithmic derivative `\eqref{occq1}` (`main.tex:613`, Bose-like case `0 < q`)**:
$\partial_z \ln Z_q(\beta, z) = (e^{\beta \varepsilon_0} - q z)^{-1}$ for
$0 < z < e^{\beta \varepsilon_0} / q$. -/
theorem hasDerivAt_log_grandPartition_oneMode_pos (ε₀ : ℝ) {q β z : ℝ}
    (hq : 0 < q) (hβ : 0 ≤ β) (hz : 0 < z) (hz_lt : z < Real.exp (β * ε₀) / q) :
    HasDerivAt (fun w => Real.log (grandPartition (oneModeHamiltonian ε₀)
        (isSelfAdjoint_oneModeHamiltonian ε₀) q β w))
      ((Real.exp (β * ε₀) - q * z)⁻¹) z := by
  have hlt1 : ∀ w, w < Real.exp (β * ε₀) / q → w * q * Real.exp (-β * ε₀) < 1 := fun w hw =>
    (mul_lt_mul_of_pos_right ((lt_div_iff₀ hq).mp hw) (Real.exp_pos _)).trans_eq <| by
      rw [← Real.exp_add, show β * ε₀ + -β * ε₀ = 0 by ring, Real.exp_zero]
  have hev : (fun w => -(Real.log (1 - w * q * Real.exp (-β * ε₀))) / q) =ᶠ[𝓝 z]
      (fun w => Real.log (grandPartition (oneModeHamiltonian ε₀)
        (isSelfAdjoint_oneModeHamiltonian ε₀) q β w)) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨hz, hz_lt⟩) fun w hw => by
      dsimp only
      rw [grandPartition_oneModeHamiltonian ε₀ hβ hw.1.le (Or.inr (hlt1 w hw.2)),
        ite_eq_right_iff.mpr (fun h => absurd h hq.ne'), Real.log_exp]
  have hq_lt : z * q < Real.exp (β * ε₀) := (lt_div_iff₀ hq).mp hz_lt
  exact (hasDerivAt_neg_log_one_sub_div_oneMode ε₀ q β z hq.ne' (sub_pos.mpr (hlt1 z hz_lt))
    (sub_ne_zero.mpr (by linarith [mul_comm z q]))).congr_of_eventuallyEq hev.symm

/-- Unified one-mode logarithmic derivative (`\eqref{occq1}`, `main.tex:609-615`):
$\partial_z \ln Z_q(\beta, z) = (e^{\beta \varepsilon_0} - q z)^{-1}$ for all $q \in \mathbb{R}$
and $z$ in the admissible domain. -/
theorem hasDerivAt_log_grandPartition_oneMode (ε₀ : ℝ) {q β z : ℝ} (hβ : 0 ≤ β)
    (hz : 0 < z) (hq : q ≤ 0 ∨ z < Real.exp (β * ε₀) / q) :
    HasDerivAt (fun w => Real.log (grandPartition (oneModeHamiltonian ε₀)
        (isSelfAdjoint_oneModeHamiltonian ε₀) q β w))
      ((Real.exp (β * ε₀) - q * z)⁻¹) z := by
  rcases lt_trichotomy q 0 with hqn | rfl | hqp
  · exact hasDerivAt_log_grandPartition_oneMode_neg ε₀ hqn hβ hz
  · simpa [Real.exp_neg] using hasDerivAt_log_grandPartition_oneMode_zero ε₀ hβ z
  · exact hasDerivAt_log_grandPartition_oneMode_pos ε₀ hqp hβ hz
      (hq.resolve_left (not_le_of_gt hqp))

/-- **One-mode occupation number identity `\eqref{occq0}` (`main.tex:603`)**:
$z \, \partial_z \ln Z_q(\beta, z) = n_q(\varepsilon_0) =
(z^{-1} e^{\beta \varepsilon_0} - q)^{-1}$. -/
theorem mul_deriv_log_grandPartition_oneMode_eq_occNumSingle (ε₀ : ℝ) {q β z : ℝ}
    (hβ : 0 ≤ β) (hz : 0 < z) (hq : q ≤ 0 ∨ z < Real.exp (β * ε₀) / q) :
    z * deriv (fun w => Real.log (grandPartition (oneModeHamiltonian ε₀)
        (isSelfAdjoint_oneModeHamiltonian ε₀) q β w)) z =
      occNumSingle q β z 1 ε₀ := by
  rw [(hasDerivAt_log_grandPartition_oneMode ε₀ hβ hz hq).deriv, occNumSingle_def]
  have hne : Real.exp (β * ε₀) - q * z ≠ 0 := by
    rcases le_or_gt q 0 with hq0 | hqp
    · linarith [mul_nonpos_of_nonpos_of_nonneg hq0 hz.le, Real.exp_pos (β * ε₀)]
    · linarith [(lt_div_iff₀ hqp).mp (hq.resolve_left (not_le_of_gt hqp)), mul_comm z q]
  push_cast; field_simp [hz.ne', hne]

/-- **Uniqueness of the one-mode grand partition function (`main.tex:469, 618`)**: any positive
differentiable solution `Z` on the admissible fugacity domain `(0, ∞)` (for `q ≤ 0`) or
`(0, exp (β * ε₀) / q)` (for `0 < q`) solving
`z * deriv (fun w => Real.log (Z w)) z = occNumSingle q β z 1 ε₀`
is a positive constant multiple of `grandPartition (oneModeHamiltonian ε₀) ... q β`. -/
theorem exists_pos_mul_grandPartition_oneMode_of_deriv_log_eq (ε₀ q β : ℝ) (hβ : 0 ≤ β)
    {Z : ℝ → ℝ}
    (hZ_pos : ∀ z ∈ (if 0 < q then Set.Ioo 0 (Real.exp (β * ε₀) / q) else Set.Ioi 0), 0 < Z z)
    (hZ_diff : DifferentiableOn ℝ Z
      (if 0 < q then Set.Ioo 0 (Real.exp (β * ε₀) / q) else Set.Ioi 0))
    (hZ_eq : ∀ z ∈ (if 0 < q then Set.Ioo 0 (Real.exp (β * ε₀) / q) else Set.Ioi 0),
      z * deriv (fun w => Real.log (Z w)) z = occNumSingle q β z 1 ε₀) :
    ∃ C > 0, ∀ z ∈ (if 0 < q then Set.Ioo 0 (Real.exp (β * ε₀) / q) else Set.Ioi 0),
      Z z = C * grandPartition (oneModeHamiltonian ε₀)
        (isSelfAdjoint_oneModeHamiltonian ε₀) q β z := by
  let dom : Set ℝ := if 0 < q then Set.Ioo 0 (Real.exp (β * ε₀) / q) else Set.Ioi 0
  let Z₀ := grandPartition (oneModeHamiltonian ε₀) (isSelfAdjoint_oneModeHamiltonian ε₀) q β
  have hdom_open : IsOpen dom := by
    dsimp [dom]; split_ifs <;> [exact isOpen_Ioo; exact isOpen_Ioi]
  have hdom_conn : IsPreconnected dom := by
    dsimp [dom]; split_ifs <;> [exact isPreconnected_Ioo; exact isPreconnected_Ioi]
  have hz_mem : ∀ z ∈ dom, 0 < z ∧ (q ≤ 0 ∨ z < Real.exp (β * ε₀) / q) := fun z hz => by
    dsimp only [dom] at hz; split_ifs at hz with hqp <;>
      [exact ⟨hz.1, Or.inr hz.2⟩; exact ⟨hz.out, Or.inl (not_lt.mp hqp)⟩]
  have hZlog : ∀ z ∈ dom, DifferentiableAt ℝ (fun w => Real.log (Z w)) z := fun z hz =>
    ((hZ_diff z hz).differentiableAt (hdom_open.mem_nhds hz)).log (hZ_pos z hz).ne'
  have hg_diff : DifferentiableOn ℝ (fun z => Real.log (Z z) - Real.log (Z₀ z)) dom := fun z hz =>
    ((hZlog z hz).sub (hasDerivAt_log_grandPartition_oneMode ε₀ hβ (hz_mem z hz).1
      (hz_mem z hz).2).differentiableAt).differentiableWithinAt
  have hg_deriv : Set.EqOn (deriv fun z => Real.log (Z z) - Real.log (Z₀ z)) 0 dom :=
    fun z hz => by
      obtain ⟨hz_pos, hq_cond⟩ := hz_mem z hz
      rw [deriv_fun_sub (hZlog z hz)
        (hasDerivAt_log_grandPartition_oneMode ε₀ hβ hz_pos hq_cond).differentiableAt]
      have hmul : z * (deriv (fun w => Real.log (Z w)) z -
          deriv (fun w => Real.log (Z₀ w)) z) = 0 := by
        linarith [hZ_eq z hz,
          mul_deriv_log_grandPartition_oneMode_eq_occNumSingle ε₀ hβ hz_pos hq_cond]
      exact (mul_eq_zero.mp hmul).resolve_left hz_pos.ne'
  obtain ⟨c, hc⟩ := hdom_open.exists_is_const_of_deriv_eq_zero hdom_conn hg_diff hg_deriv
  refine ⟨Real.exp c, Real.exp_pos c, fun z hz => ?_⟩
  rw [← Real.exp_log (hZ_pos z hz),
    show Real.log (Z z) = c + Real.log (Z₀ z) by linarith [hc z hz],
    Real.exp_add, Real.exp_log (grandPartition_pos _ _ q β z)]

end OneModeModel

end Papers.arxiv_2209_05884
