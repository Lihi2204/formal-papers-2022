module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Aguilera, C. Cabrelli, D. Carbajal, V.
   Paternostro, "Frames by orbits of two operators that commute", arXiv:2206.11660,
   https://arxiv.org/abs/2206.11660, DOI: https://doi.org/10.1016/j.acha.2023.04.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11660.UnilateralScalarCharacterization
public import PaperLib.Analysis.Fourier.RangeFunction.Commutant
public import PaperLib.Analysis.Complex.HardySpace.ModelCompression
import PaperLib.Analysis.Complex.HardySpace.Sarason
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Reducing Subspaces of $L^2(\mathbb{T}, H^2)$ and Hardy-Multiplier Representation

Formalizes Section 4 (`\label{thm:MI-spaces}`, `\eqref{range_func}`,
`\eqref{proj_Helson}`, `main.tex:761`, Remark `main.tex:763–773`,
and `\label{lem:prop_hatF}`) from Aguilera, Cabrelli, Carbajal, and Paternostro, *Frames by orbits
of two operators that commute* (`arXiv:2206.11660`, L715–800), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11660.reducingBilateralShift_iff_exists_rangeFunction`,
  `Papers.arxiv_2206_11660.reducingBilateralShift_rangeFunction_unique_ae`,
  `Papers.arxiv_2206_11660.rangeFunction_eq_span_closure_ae`,
  `Papers.arxiv_2206_11660.exists_countable_bilateralShift_span_rangeFunction`,
  `Papers.arxiv_2206_11660.starProjection_reducingBilateralShift_ae`: Helson / Bownik–Ross
  range-function and projection results (`\label{thm:MI-spaces}`,
  `\eqref{range_func}`, `\eqref{proj_Helson}`).
* `Papers.arxiv_2206_11660.opValuedMul_ae_eq_zero_of_eqOn_zero`,
  `Papers.arxiv_2206_11660.opValuedMul_ae_exists_equiv`: Bownik–Iverson fiberwise operator
  symbol lemmas.
* `Papers.arxiv_2206_11660.hardyMulSubmodule`,
  `Papers.arxiv_2206_11660.scalarPointwiseShift_eq_opValuedMul`,
  `Papers.arxiv_2206_11660.adjoint_scalarPointwiseShift_eq_opValuedMul`,
  `Papers.arxiv_2206_11660.ae_op_mem_of_opValuedMul_const_invariant`,
  `Papers.arxiv_2206_11660.isUnilateralBasicSubspaceScalar_iff_exists_inner`,
  `Papers.arxiv_2206_11660.rangeFunction_hardyMulSubmodule_eq_range_hardyInnerMul_ae`,
  `Papers.arxiv_2206_11660.IsUnilateralBasicSubspaceScalar.rangeFunction_backwardShift_mem`:
  Hardy-multiplier characterization of $U$-reducing, $\widehat{S}^*$-invariant subspaces of
  $L^2(\mathbb{T}, H^2)$ (`\label{thm:char_Mred_L2(T,H2)}`, `main.tex:761`, `763–773`).

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * `\label{thm:MI-spaces}`, `\eqref{range_func}`, `\eqref{proj_Helson}`
    (L721–745): `reducingBilateralShift_iff_exists_rangeFunction`,
    `reducingBilateralShift_rangeFunction_unique_ae`, `rangeFunction_eq_span_closure_ae`,
    `exists_countable_bilateralShift_span_rangeFunction`,
    `starProjection_reducingBilateralShift_ae`.
  * `\label{lem:prop_hatF}` (L789–800): `opValuedMul_ae_eq_zero_of_eqOn_zero`,
    `opValuedMul_ae_exists_equiv`.
  * `\label{thm:char_Mred_L2(T,H2)}` (L750–773): `hardyMulSubmodule`,
    `isUnilateralBasicSubspaceScalar_iff_exists_inner`,
    `rangeFunction_hardyMulSubmodule_eq_range_hardyInnerMul_ae`,
    `IsUnilateralBasicSubspaceScalar.rangeFunction_backwardShift_mem`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace TopologicalSpace TauCeti
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open RangeFunction HardyModel
open scoped ComplexConjugate ENNReal InnerProductSpace

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private lemma commute_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E →L[ℂ] E} (h : Commute A B) (x : E) : A (B x) = B (A x) := congrArg (· x) h.eq

private lemma bilateralShiftPow_starProjection_comm_of_isReducing {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : ClosedSubmodule ℂ (Lp K 2 μT)}
    (hRed : M.toSubmodule.IsReducing (bilateralShift (K := K) : Module.End ℂ _)) (k : ℤ) :
    Commute (bilateralShiftPow (K := K) k) M.toSubmodule.starProjection := by
  rw [← zpow_isUnit_bilateralShift (K := K) k, ← zpowCLM_def]
  exact commute_zpowCLM_left isUnit_bilateralShift
    ((Submodule.isReducing_coe_iff_commute_starProjection (U := M.toSubmodule)).mp hRed).symm k

private lemma bilateralShiftPow_mem_of_isReducing {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {M : ClosedSubmodule ℂ (Lp K 2 μT)}
    (hRed : M.toSubmodule.IsReducing (bilateralShift (K := K) : Module.End ℂ _))
    (k : ℤ) {u : Lp K 2 μT} (hu : u ∈ M.toSubmodule) :
    bilateralShiftPow k u ∈ M.toSubmodule := by
  have hc := commute_apply (bilateralShiftPow_starProjection_comm_of_isReducing hRed k) u
  rw [← M.toSubmodule.starProjection_eq_self_iff] at hu ⊢; exact hc.symm ▸ congrArg _ hu

/-! ### 1. Range Functions, Helson Projection, and Operator-Valued Multipliers -/

section RangeFunctionResults

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [SeparableSpace K]

/-- **Helson / Bownik–Ross theorem**: a closed subspace
$\mathcal{M} \subseteq L^2(\mathbb{T}, \mathcal{K})$ is $U$-reducing iff represented by $J$. -/
theorem reducingBilateralShift_iff_exists_rangeFunction
    (M : ClosedSubmodule ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1)))) :
    M.toSubmodule.IsReducing (bilateralShift (K := K) : Module.End ℂ _) ↔
      ∃ J : UnitAddCircle → ClosedSubmodule ℂ K,
        IsMeasurableRangeFunction J ∧ M.toSubmodule = rangeFunctionSubmodule J :=
  isReducing_bilateralShift_iff_exists_measurableRangeFunction M

/-- Measurable range functions are unique almost everywhere. -/
theorem reducingBilateralShift_rangeFunction_unique_ae
    {J₁ J₂ : UnitAddCircle → ClosedSubmodule ℂ K}
    (hJ₁ : IsMeasurableRangeFunction J₁) (hJ₂ : IsMeasurableRangeFunction J₂) :
    rangeFunctionSubmodule J₁ = rangeFunctionSubmodule J₂ ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), J₁ t = J₂ t :=
  rangeFunctionSubmodule_eq_iff_ae hJ₁ hJ₂

/-- **Countable-span range-function formula** (`\eqref{range_func}`): $J(\lambda) =
\overline{\mathrm{span}}\{A_i(\lambda)\}$ a.e. when `A` shift-generates $\mathcal{M}$. -/
theorem rangeFunction_eq_span_closure_ae {ι : Type*} [Countable ι]
    {M : ClosedSubmodule ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1)))}
    {J : UnitAddCircle → ClosedSubmodule ℂ K} (hJ : IsMeasurableRangeFunction J)
    (hMJ : M.toSubmodule = rangeFunctionSubmodule J)
    (A : ι → Lp K 2 (AddCircle.haarAddCircle (T := 1)))
    (hSpan : M.toSubmodule = (Submodule.span ℂ (Set.range fun p : ℤ × ι ↦
      bilateralShiftPow p.1 (A p.2))).topologicalClosure) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      J t = (Submodule.span ℂ (Set.range fun i ↦ A i t)).closure :=
  have h := rangeFunctionSubmodule_span_closure_eq_of_bilateralShift_span A hSpan
  (rangeFunctionSubmodule_eq_iff_ae hJ h.1).mp (hMJ.symm.trans h.2)

/-- Every $U$-reducing closed subspace $\mathcal{M} \subseteq L^2(\mathbb{T}, \mathcal{K})$
has a countable bilateral-shift generating family (`\eqref{range_func}`). -/
theorem exists_countable_bilateralShift_span_rangeFunction
    {M : ClosedSubmodule ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1)))}
    {J : UnitAddCircle → ClosedSubmodule ℂ K} (hJ : IsMeasurableRangeFunction J)
    (hMJ : M.toSubmodule = rangeFunctionSubmodule J) :
    ∃ A : ℕ → Lp K 2 (AddCircle.haarAddCircle (T := 1)),
      M.toSubmodule = (Submodule.span ℂ (Set.range fun p : ℤ × ℕ ↦
        bilateralShiftPow p.1 (A p.2))).topologicalClosure ∧
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        J t = (Submodule.span ℂ (Set.range fun i ↦ A i t)).closure := by
  have _ := separableSpace_lp_circle K
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense M.toSubmodule
  have hDne : D.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    have h0 : (0 : M.toSubmodule) ∈ closure D := hDd.closure_eq ▸ Set.mem_univ _; simp [h] at h0
  obtain ⟨A₀, hA₀⟩ := hDc.exists_eq_range hDne
  let A : ℕ → Lp K 2 μT := fun n ↦ (A₀ n : Lp K 2 μT)
  have hSpan : M.toSubmodule = (Submodule.span ℂ (Set.range fun p : ℤ × ℕ ↦
      bilateralShiftPow p.1 (A p.2))).topologicalClosure := le_antisymm
    (fun _ hx ↦ ((Submodule.isClosed_topologicalClosure _).preimage
      M.toSubmodule.subtypeL.continuous).closure_subset_iff.mpr (fun y hy ↦ by
        rcases hA₀ ▸ hy with ⟨n, rfl⟩
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(0, n), by simp [A]⟩))
      (hDd.closure_eq ▸ Set.mem_univ (⟨_, hx⟩ : M.toSubmodule)))
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr
      fun p ↦ bilateralShiftPow_mem_of_isReducing
        (hMJ ▸ isReducing_bilateralShift_rangeFunctionSubmodule J) p.1 (A₀ p.2).2)) M.isClosed)
  exact ⟨A, hSpan, rangeFunction_eq_span_closure_ae hJ hMJ A hSpan⟩

/-- **Helson's projection formula** (`\eqref{proj_Helson}`):
$(P_{\mathcal{M}} f)(\lambda) = P_{J(\lambda)}(f(\lambda))$ a.e. -/
theorem starProjection_reducingBilateralShift_ae
    {M : ClosedSubmodule ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1)))}
    {J : UnitAddCircle → ClosedSubmodule ℂ K} (hJ : IsMeasurableRangeFunction J)
    (hMJ : M.toSubmodule = rangeFunctionSubmodule J)
    (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (M.toSubmodule.starProjection f) t = (J t).toSubmodule.starProjection (f t) := by
  have _ := Submodule.HasOrthogonalProjection.ofCompleteSpace (rangeFunctionSubmodule J)
  exact ((Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := rangeFunctionSubmodule J)
    (hMJ ▸ M.toSubmodule.starProjection_apply_mem f) fun g hg ↦
      M.toSubmodule.starProjection_inner_eq_zero f g (hMJ ▸ hg)).symm) ▸
    starProjection_rangeFunctionSubmodule_ae hJ f

/-- **Bownik–Iverson lemma (part i)**: if
$\widehat{F}|_{\mathcal{M}} = 0$, then $F(\lambda)|_{J_{\mathcal{M}}(\lambda)} = 0$ a.e. -/
theorem opValuedMul_ae_eq_zero_of_eqOn_zero
    {M : ClosedSubmodule ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1)))}
    {J_M : UnitAddCircle → ClosedSubmodule ℂ K} (hJ_M : IsMeasurableRangeFunction J_M)
    (hM : M.toSubmodule = rangeFunctionSubmodule J_M)
    {F : UnitAddCircle → (K →L[ℂ] K)} (hF : IsOperatorValuedSymbol F)
    (hFM : ∀ f ∈ M, opValuedMul F f = 0) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ∀ x ∈ J_M t, F t x = 0 :=
  ae_apply_eq_zero_of_eqOn_rangeFunctionSubmodule hM hJ_M hF hFM

/-- **Bownik–Iverson lemma (part ii)**: if
$\widehat{F}|_{\mathcal{M}} : \mathcal{M} \to \mathcal{N}$ is an isomorphism, then
$F(\lambda)|_{J_{\mathcal{M}}(\lambda)} : J_{\mathcal{M}}(\lambda) \to J_{\mathcal{N}}(\lambda)$
is an isomorphism a.e. -/
theorem opValuedMul_ae_exists_equiv
    {M N : ClosedSubmodule ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1)))}
    {J_M J_N : UnitAddCircle → ClosedSubmodule ℂ K}
    (hJ_M : IsMeasurableRangeFunction J_M) (hM : M.toSubmodule = rangeFunctionSubmodule J_M)
    (hJ_N : IsMeasurableRangeFunction J_N) (hN : N.toSubmodule = rangeFunctionSubmodule J_N)
    {F : UnitAddCircle → (K →L[ℂ] K)} (hF : IsOperatorValuedSymbol F) (Ψ : M ≃L[ℂ] N)
    (hΨ : ∀ f : M, (Ψ f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) = opValuedMul F f) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ∃ e : J_M t ≃L[ℂ] J_N t, ∀ x : J_M t, (e x : K) = F t (x : K) :=
  ae_exists_continuousLinearEquiv_of_opValuedMul_equiv hM hJ_M hN hJ_N hF Ψ hΨ

end RangeFunctionResults

/-! ### 2. Characterization of Reducing and $\widehat{S}^*$-Invariant Subspaces -/

section MultiplierCharacterization

private lemma hardyMul_ae_smul_of {φ g₁ f₁ g₂ f₂ : L2Hardy} (c : UnitAddCircle → ℂ)
    (hf : ∀ᵐ t ∂μT, ∀ᵐ z ∂μT, ((g₁ t : HardySpace) : Lp ℂ 2 μT) z =
      ((φ t : HardySpace) : Lp ℂ 2 μT) z * ((f₁ t : HardySpace) : Lp ℂ 2 μT) z)
    (hg : ∀ᵐ t ∂μT, g₂ t = c t • g₁ t) (hf' : ∀ᵐ t ∂μT, f₂ t = c t • f₁ t) :
    ∀ᵐ t ∂μT, ∀ᵐ z ∂μT, ((g₂ t : HardySpace) : Lp ℂ 2 μT) z =
      ((φ t : HardySpace) : Lp ℂ 2 μT) z * ((f₂ t : HardySpace) : Lp ℂ 2 μT) z := by
  filter_upwards [hf, hg, hf'] with t ht hgt hft
  rw [hgt, hft, SetLike.val_smul, SetLike.val_smul]
  filter_upwards [ht, Lp.coeFn_smul (c t) (g₁ t : Lp ℂ 2 μT),
    Lp.coeFn_smul (c t) (f₁ t : Lp ℂ 2 μT)] with z hz hzg hzf
  simp only [hzg, hzf, Pi.smul_apply, smul_eq_mul, hz, mul_left_comm]

/-- The pointwise Hardy-multiplier submodule $\phi L^2(\mathbb{T}, H^2)$. -/
def hardyMulSubmodule (φ : L2Hardy) : Submodule ℂ L2Hardy where
  carrier := { g : L2Hardy | ∃ f : L2Hardy,
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ∀ᵐ z ∂AddCircle.haarAddCircle (T := 1),
      ((g t : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z =
        ((φ t : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z *
          ((f t : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z }
  zero_mem' := ⟨0, (Lp.coeFn_zero HardySpace 2 μT).mono fun _ ht ↦ by
    rw [ht, Pi.zero_apply, Submodule.coe_zero]
    exact (Lp.coeFn_zero ℂ 2 μT).mono fun _ hz ↦ by rw [hz, Pi.zero_apply, mul_zero]⟩
  add_mem' {g₁ g₂} := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦ ⟨f₁ + f₂, by
    filter_upwards [hf₁, hf₂, Lp.coeFn_add g₁ g₂, Lp.coeFn_add f₁ f₂] with t h1 h2 hg hf
    rw [hg, Pi.add_apply, hf, Pi.add_apply, Submodule.coe_add, Submodule.coe_add]
    filter_upwards [h1, h2, Lp.coeFn_add (g₁ t : Lp ℂ 2 μT) (g₂ t : Lp ℂ 2 μT),
      Lp.coeFn_add (f₁ t : Lp ℂ 2 μT) (f₂ t : Lp ℂ 2 μT)] with z hz1 hz2 hzg hzf
    rw [hzg, Pi.add_apply, hzf, Pi.add_apply, hz1, hz2, mul_add]⟩
  smul_mem' c {g} := fun ⟨f, hf⟩ ↦ ⟨c • f,
    hardyMul_ae_smul_of (fun _ ↦ c) hf (Lp.coeFn_smul c g) (Lp.coeFn_smul c f)⟩

theorem hardyMulSubmodule_def (φ : L2Hardy) :
    (hardyMulSubmodule φ : Set L2Hardy) = { g : L2Hardy | ∃ f : L2Hardy,
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ∀ᵐ z ∂AddCircle.haarAddCircle (T := 1),
        ((g t : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z =
          ((φ t : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z *
            ((f t : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z } := by
  ext g; exact Iff.rfl

@[simp, grind =]
theorem mem_hardyMulSubmodule_iff {φ g : L2Hardy} :
    g ∈ hardyMulSubmodule φ ↔ ∃ f : L2Hardy,
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ∀ᵐ z ∂AddCircle.haarAddCircle (T := 1),
        ((g t : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z =
          ((φ t : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z *
            ((f t : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) z := Iff.rfl

/-- Every $\phi \in L^2(\mathbb{T}, H^2)$ belongs to $\phi L^2(\mathbb{T}, H^2)$. -/
theorem self_mem_hardyMulSubmodule (φ : L2Hardy) : φ ∈ hardyMulSubmodule φ :=
  ⟨constCircleLp (hardyBasis 0), (coeFn_constCircleLp (hardyBasis 0)).mono fun _ ht ↦
    ht ▸ (coeFn_fourierLp (T := 1) 2 (0 : ℤ)).mono fun _ hz ↦ by
      rw [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, hz, fourier_zero, mul_one]⟩

/-- $\phi L^2(\mathbb{T}, H^2)$ is invariant under integer powers $U^k$ of the bilateral shift. -/
theorem bilateralShiftPow_mem_hardyMulSubmodule (φ : L2Hardy) (k : ℤ) {g : L2Hardy}
    (hg : g ∈ hardyMulSubmodule φ) : bilateralShiftPow k g ∈ hardyMulSubmodule φ :=
  ⟨bilateralShiftPow k hg.choose, hardyMul_ae_smul_of (fourier (T := (1 : ℝ)) k) hg.choose_spec
    (bilateralShiftPow_ae (K := HardySpace) k g) (bilateralShiftPow_ae (K := HardySpace) k _)⟩

/-- $\phi L^2(\mathbb{T}, H^2)$ is invariant under the bilateral shift $U$. -/
theorem bilateralShift_mem_hardyMulSubmodule (φ : L2Hardy) {g : L2Hardy}
    (hg : g ∈ hardyMulSubmodule φ) : bilateralShift g ∈ hardyMulSubmodule φ := by
  simpa only [bilateralShiftPow_one] using bilateralShiftPow_mem_hardyMulSubmodule φ 1 hg

/-- $\phi L^2(\mathbb{T}, H^2)$ is invariant under $U^*$. -/
theorem adjoint_bilateralShift_mem_hardyMulSubmodule (φ : L2Hardy) {g : L2Hardy}
    (hg : g ∈ hardyMulSubmodule φ) :
    (bilateralShift (K := HardySpace)).adjoint g ∈ hardyMulSubmodule φ :=
  adjoint_bilateralShift (K := HardySpace) ▸ bilateralShiftPow_mem_hardyMulSubmodule φ (-1) hg

/-- $\phi L^2(\mathbb{T}, H^2)$ is invariant under $\widehat{S}$. -/
theorem scalarPointwiseShift_mem_hardyMulSubmodule (φ : L2Hardy) {g : L2Hardy}
    (hg : g ∈ hardyMulSubmodule φ) : scalarPointwiseShift g ∈ hardyMulSubmodule φ := by
  rcases hg with ⟨f, hf⟩; refine ⟨scalarPointwiseShift f, ?_⟩
  have h1 := (fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr (by omega)
  filter_upwards [hf, scalarPointwiseShift_ae g, scalarPointwiseShift_ae f] with t ht hg_a hf_a
  rw [hg_a, hf_a, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra h1 (g t),
    coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra h1 (f t)]
  filter_upwards [ht, Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ 1) (g t : Lp ℂ 2 μT),
    Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ 1) (f t : Lp ℂ 2 μT)] with z hz hzg hzf
  rw [hzg, hzf, smul_eq_mul, smul_eq_mul, hz, mul_left_comm]

/-- Pointwise representation of `scalarPointwiseShift` as multiplication by the constant symbol
`fun _ ↦ hardyShift`. -/
theorem scalarPointwiseShift_eq_opValuedMul :
    scalarPointwiseShift = opValuedMul (fun _ : UnitAddCircle ↦ hardyShift) := by
  rw [scalarPointwiseShift_def, ← hardyShift_def, opValuedMul_const]

/-- Pointwise representation of `scalarPointwiseShift.adjoint` as multiplication by the constant
symbol `fun _ ↦ hardyBackwardShift`. -/
theorem adjoint_scalarPointwiseShift_eq_opValuedMul :
    scalarPointwiseShift.adjoint = opValuedMul (fun _ : UnitAddCircle ↦ hardyBackwardShift) := by
  rw [adjoint_scalarPointwiseShift, ← hardyShift_def, ← hardyBackwardShift_def, opValuedMul_const]

private lemma scalarPointwiseShift_pow_mem {M : Submodule ℂ L2Hardy}
    (hInv : ∀ g ∈ M, scalarPointwiseShift g ∈ M) (m : ℕ) {v : L2Hardy} (hv : v ∈ M) :
    (scalarPointwiseShift ^ m) v ∈ M := by
  induction m with | zero => simpa using hv | succ _ ih => rw [pow_succ']; exact hInv _ ih

private lemma clm_pow_succ' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (m : ℕ) (x : E) : (T ^ (m + 1)) x = T ((T ^ m) x) :=
  congrArg (fun S : E →L[ℂ] E ↦ S x) (pow_succ' T m)

private lemma scalarPointwiseShift_pow_ae (m : ℕ) (f : L2Hardy) :
    ((scalarPointwiseShift ^ m) f : UnitAddCircle → HardySpace) =ᵐ[μT]
      fun t ↦ (hardyShift ^ m) (f t) := by
  induction m generalizing f with
  | zero => simp
  | succ k ih =>
      filter_upwards [scalarPointwiseShift_ae ((scalarPointwiseShift ^ k) f), ih f] with
        t h1 h2; rw [clm_pow_succ', h1, ← hardyShift_def, h2, clm_pow_succ']

private lemma commute_bilateralShiftPow_scalarPointwiseShift (k : ℤ) :
    Commute (bilateralShiftPow (K := HardySpace) k) scalarPointwiseShift := by
  rw [← zpow_isUnit_bilateralShift (K := HardySpace) k, ← zpowCLM_def]
  exact commute_zpowCLM_left isUnit_bilateralShift commute_bilateralShift_scalarPointwiseShift k

/-- If a $U$-reducing closed subspace $\mathcal{M} \subseteq L^2(\mathbb{T}, H^2)$ with measurable
range function $J$ is invariant under the constant operator-valued multiplier $\widehat{T}$,
then $J(\lambda)$ is invariant under $T$ for almost every $\lambda \in \mathbb{T}$. -/
theorem ae_op_mem_of_opValuedMul_const_invariant (T : HardySpace →L[ℂ] HardySpace)
    {M : ClosedSubmodule ℂ L2Hardy} {J : UnitAddCircle → ClosedSubmodule ℂ HardySpace}
    (hJ : IsMeasurableRangeFunction J) (hMJ : M.toSubmodule = rangeFunctionSubmodule J)
    (hInv : ∀ g ∈ M, opValuedMul (fun _ : UnitAddCircle ↦ T) g ∈ M) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ∀ x ∈ J t, T x ∈ J t := by
  have _ := separableSpace_scalarHardySpace
  have hP := IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection hJ.orthogonal
  refine (ae_apply_eq_zero_of_eqOn_rangeFunctionSubmodule hMJ hJ
    (hP.comp (isOperatorValuedSymbol_const T)) fun g hg ↦ by
      rw [opValuedMul_comp hP (isOperatorValuedSymbol_const T), ContinuousLinearMap.comp_apply,
        ← rangeFunctionProjection_def (fun t ↦ (J t)ᗮ) hJ.orthogonal,
        rangeFunctionProjection_eq_starProjection, Submodule.starProjection_apply_eq_zero_iff,
        ← rangeFunctionSubmodule_orthogonal hJ, ← hMJ, Submodule.orthogonal_orthogonal]
      exact hInv g hg).mono fun t ht x hx ↦ by
    rw [← ClosedSubmodule.mem_toSubmodule_iff, ← (J t).toSubmodule.orthogonal_orthogonal]
    exact (Submodule.starProjection_apply_eq_zero_iff _).mp (ht x hx)

private lemma eq_of_le_of_orth_eq_bot {K R : ClosedSubmodule ℂ L2Hardy}
    (hRK : R.toSubmodule ≤ K.toSubmodule) (h : ∀ q ∈ K, q ∈ R.toSubmoduleᗮ → q = 0) :
    K.toSubmodule = R.toSubmodule := le_antisymm (fun f hf ↦ by
  have hs := Submodule.starProjection_add_starProjection_orthogonal (K := R.toSubmodule) f
  have hq : R.toSubmoduleᗮ.starProjection f = 0 := h _ (eq_sub_of_add_eq' hs ▸
    K.toSubmodule.sub_mem hf (hRK (Submodule.starProjection_apply_mem _ f)))
    (Submodule.starProjection_apply_mem _ f)
  rw [hq, add_zero] at hs; exact hs ▸ Submodule.starProjection_apply_mem _ f) hRK

private def shiftImage (M : ClosedSubmodule ℂ L2Hardy) : ClosedSubmodule ℂ L2Hardy :=
  ⟨M.toSubmodule.map scalarPointwiseShift.toLinearMap,
    isometry_scalarPointwiseShift.isClosedEmbedding.isClosedMap _ M.isClosed⟩

private def wanderingSubspace (M : ClosedSubmodule ℂ L2Hardy) : ClosedSubmodule ℂ L2Hardy :=
  ⟨M.toSubmodule ⊓ (shiftImage M).toSubmoduleᗮ, M.isClosed.inter (Submodule.isClosed_orthogonal _)⟩

private lemma scalarPointwiseShift_pow_inner (k : ℕ) (x y : L2Hardy) :
    ⟪(scalarPointwiseShift ^ k) x, (scalarPointwiseShift ^ k) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let S : L2Hardy →ₗᵢ[ℂ] L2Hardy :=
    ⟨scalarPointwiseShift.toLinearMap, norm_scalarPointwiseShift_apply⟩
  induction k with | zero => simp | succ _ ih =>
    rw [clm_pow_succ', clm_pow_succ']; exact (S.inner_map_map _ _).trans ih

private lemma wold_span_closure {M : ClosedSubmodule ℂ L2Hardy}
    (hInv : ∀ g ∈ M, scalarPointwiseShift g ∈ M) :
    M.toSubmodule = (Submodule.span ℂ (Set.range fun p : ℕ × wanderingSubspace M ↦
      (scalarPointwiseShift ^ p.1) p.2.1)).topologicalClosure := by
  let R : ClosedSubmodule ℂ L2Hardy := ⟨(Submodule.span ℂ (Set.range fun p :
    ℕ × wanderingSubspace M ↦ (scalarPointwiseShift ^ p.1) p.2.1)).topologicalClosure,
    Submodule.isClosed_topologicalClosure _⟩
  refine eq_of_le_of_orth_eq_bot (K := M) (R := R) (Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun p : ℕ × wanderingSubspace M ↦
      scalarPointwiseShift_pow_mem hInv p.1 p.2.2.1)) M.isClosed) fun g hg_M hg_orth ↦ ?_
  have hg_div : ∀ n : ℕ, ∃ y ∈ M.toSubmodule, (scalarPointwiseShift ^ n) y = g := fun n ↦ by
    induction n with | zero => exact ⟨g, hg_M, by simp⟩ | succ k ih =>
      obtain ⟨y, hy_M, hy_eq⟩ := ih; let SM := (shiftImage M).toSubmodule
      have hys := Submodule.starProjection_add_starProjection_orthogonal (K := SM) y
      set w0 := SMᗮ.starProjection y
      have hw0_W : w0 ∈ wanderingSubspace M := ⟨by
        rcases Submodule.starProjection_apply_mem SM y with ⟨z, hz, hzy⟩
        exact (eq_sub_of_add_eq' hys).symm ▸
          M.toSubmodule.sub_mem hy_M (hzy ▸ hInv z hz), Submodule.starProjection_apply_mem _ y⟩
      have hw0_zero : w0 = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp <| by
        have h1 := (Submodule.mem_orthogonal R.toSubmodule g).mp hg_orth _
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(k, ⟨w0, hw0_W⟩), rfl⟩))
        rwa [← hy_eq, scalarPointwiseShift_pow_inner, ← hys, inner_add_right,
          inner_eq_zero_symm.mp ((Submodule.mem_orthogonal SM w0).mp
            (Submodule.starProjection_apply_mem _ y) _ (Submodule.starProjection_apply_mem _ y)),
          zero_add] at h1
      rw [hw0_zero, add_zero] at hys
      rcases hys ▸ Submodule.starProjection_apply_mem SM y with ⟨z, hz_M, hz_eq⟩
      exact ⟨z, hz_M, by
        rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact (congrArg (scalarPointwiseShift ^ k)
          (show scalarPointwiseShift z = y from hz_eq)).trans hy_eq⟩
  have h_ae : ∀ᵐ t ∂μT, ∀ k : ℕ, ∃ u : HardySpace, (hardyShift ^ (k + 1)) u = g t :=
    ae_all_iff.mpr fun k ↦ by
      obtain ⟨y, _, hy⟩ := hg_div (k + 1)
      exact (scalarPointwiseShift_pow_ae (k + 1) y).mono fun t ht ↦ ⟨y t, ht.symm.trans
        (congrArg (fun u : L2Hardy ↦ (u : UnitAddCircle → HardySpace) t) hy)⟩
  refine Lp.ext <| (h_ae.and (Lp.coeFn_zero HardySpace 2 μT)).mono fun t ⟨ht, h0⟩ ↦ ?_
  rw [h0, Pi.zero_apply]; refine hardyBasis.repr.injective ?_; ext k; obtain ⟨u, hu⟩ := ht k
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, ← hu, hardyShift_pow,
    hardyBasis_repr_toeplitz_apply, TauCeti.fourierCoeff_fourierLp_smul]
  exact HardySpace.fourierCoeff_eq_zero u (by omega)

private lemma isInnerHardy_of_wandering_orth {J : ClosedSubmodule ℂ HardySpace}
    (hJ_ne : J ≠ ⊥) (hJ_inv : ∀ f ∈ J, hardyShift f ∈ J) {v : HardySpace} (hv_mem : v ∈ J)
    (hv_ne : v ≠ 0) (hv_orth : ∀ y ∈ J, ⟪hardyShift y, v⟫_ℂ = 0) :
    let φ : HardySpace := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    IsInnerHardy φ ∧
      (J : Submodule ℂ HardySpace) = LinearMap.range (hardyInnerMul φ).toLinearMap := by
  intro φ; obtain ⟨θ, hθ, hθ_ran⟩ := exists_isInnerMultiplier_range_eq_of_hardyShift_invariant
    J.toSubmodule (fun h ↦ hJ_ne (ClosedSubmodule.toSubmodule_injective h)) J.isClosed hJ_inv
  let ψ : HardySpace := toeplitz θ (hardyBasis 0)
  have hψ : IsInnerHardy ψ := isInnerHardy_toeplitz_hardyBasis_zero hθ
  obtain ⟨f, hf⟩ : v ∈ LinearMap.range (toeplitz θ).toLinearMap := hθ_ran ▸ hv_mem
  let y : HardySpace := toeplitz θ (hardyShift.adjoint f)
  have hy_mem : y ∈ J := (ClosedSubmodule.mem_toSubmodule_iff _ _).mp (hθ_ran ▸ ⟨_, rfl⟩)
  have hy_shift : hardyShift y = toeplitz θ (hardyShift (hardyShift.adjoint f)) := (commute_apply
    (hardyShift_def ▸ (commute_toeplitz_fourierLp_one_iff θ).mpr hθ.mem_hardyMultiplierAlgebra)
      _).symm
  let c : ℂ := ⟪hardyBasis 0, f⟫_ℂ
  have hv_eq : v = c • ψ + hardyShift y := (hf.symm.trans (congrArg (toeplitz θ)
    (eq_inner_hardyBasis_zero_add_hardyShift_adjoint f))).trans
      (by rw [map_add, map_smul, hy_shift])
  have hy_orth_ψ : ⟪hardyShift y, ψ⟫_ℂ = 0 := by
    let Tθ : HardySpace →ₗᵢ[ℂ] HardySpace :=
      ⟨(toeplitz θ).toLinearMap, norm_toeplitz_apply_eq_of_isInnerMultiplier hθ⟩
    rw [hy_shift]; change ⟪Tθ _, Tθ (hardyBasis 0)⟫_ℂ = 0
    rw [Tθ.inner_map_map, ← ContinuousLinearMap.adjoint_inner_right, ← hardyBackwardShift_def,
      hardyBackwardShift_hardyBasis_zero, inner_zero_right]
  have hy_zero : hardyShift y = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp <| by
    rw [show ⟪hardyShift y, hardyShift y⟫_ℂ = ⟪hardyShift y, v - c • ψ⟫_ℂ from
      congrArg _ (eq_sub_of_add_eq' hv_eq.symm), inner_sub_right,
      inner_smul_right (hardyShift y) ψ c, hv_orth y hy_mem, hy_orth_ψ, mul_zero, sub_zero]
  have hv_cψ : v = c • ψ := by rw [hv_eq, hy_zero, add_zero]
  let u : Circle := ⟨((‖c‖⁻¹ : ℝ) : ℂ) * c, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg c))]
    exact inv_mul_cancel₀
      (norm_ne_zero_iff.mpr fun hc0 ↦ hv_ne (by rw [hv_cψ, hc0, zero_smul]))⟩
  have hφ_eq : φ = (u : ℂ) • ψ := by
    dsimp only [φ]
    rw [show ‖v‖ = ‖c‖ by rw [hv_cψ, norm_smul, hψ.norm_eq_one, mul_one], hv_cψ, smul_smul]
  refine ⟨hφ_eq ▸ hψ.smul_circle u, ?_⟩
  rw [hardyInnerMul_eq_toeplitz (hθ.smul_circle u) (by rw [map_smul, smul_apply, hφ_eq]),
    ← hθ_ran]
  ext x; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, map_smul, smul_apply]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨(u : ℂ)⁻¹ • g, by
      rw [map_smul, smul_smul, mul_inv_cancel₀ (Circle.coe_ne_zero u), one_smul, hg]⟩,
    fun ⟨g, hg⟩ ↦ ⟨(u : ℂ) • g, by rw [map_smul, hg]⟩⟩

private lemma wandering_orth_ae {M : ClosedSubmodule ℂ L2Hardy}
    (hM_red : M.toSubmodule.IsReducing (bilateralShift (K := HardySpace) : Module.End ℂ _))
    (hM_inv : ∀ g ∈ M, scalarPointwiseShift g ∈ M)
    (w : ℕ → L2Hardy) (hw : ∀ n, w n ∈ wanderingSubspace M) :
    ∀ᵐ t ∂μT, ∀ m n r : ℕ,
      ⟪TauCeti.hardyShift ((TauCeti.hardyShift ^ m) (w n t)), w r t⟫_ℂ = 0 :=
  ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun r ↦ by
    let Am1 : L2Hardy := (scalarPointwiseShift ^ (m + 1)) (w n)
    let Am : L2Hardy := (scalarPointwiseShift ^ m) (w n)
    have hA_ae : (Am1 : UnitAddCircle → HardySpace) =ᵐ[μT]
        fun t ↦ TauCeti.hardyShift ((TauCeti.hardyShift ^ m) (w n t)) :=
      (scalarPointwiseShift_pow_ae (m + 1) (w n)).mono fun t ht ↦
        ht.trans (clm_pow_succ' TauCeti.hardyShift m (w n t))
    refine MeasureTheory.Integrable.ae_eq_zero_of_forall_fourierCoeff_eq_zero
      ((L2.integrable_inner Am1 (w r)).congr
        (hA_ae.mono fun t ht ↦ congrArg (⟪·, w r t⟫_ℂ) ht)) fun k ↦ ?_
    have hfc : fourierCoeff
        (fun t ↦ ⟪TauCeti.hardyShift ((TauCeti.hardyShift ^ m) (w n t)), w r t⟫_ℂ) k =
        ⟪bilateralShiftPow k Am1, w r⟫_ℂ := by
      rw [L2.inner_def, fourierCoeff]
      refine integral_congr_ae <| ((bilateralShiftPow_ae (K := HardySpace) k Am1).and
        hA_ae).mono fun t ⟨ht1, ht2⟩ ↦ ?_
      dsimp only at ht1 ht2 ⊢
      rw [ht1, ht2, inner_smul_left, smul_eq_mul, fourier_neg]
    have hcomm : bilateralShiftPow k Am1 = scalarPointwiseShift (bilateralShiftPow k Am) := by
      calc bilateralShiftPow k Am1
          = bilateralShiftPow k (scalarPointwiseShift Am) :=
            congrArg (bilateralShiftPow k) (clm_pow_succ' scalarPointwiseShift m (w n))
        _ = scalarPointwiseShift (bilateralShiftPow k Am) :=
            commute_apply (commute_bilateralShiftPow_scalarPointwiseShift k) _
    rw [hfc, hcomm]
    exact (Submodule.mem_orthogonal (shiftImage M).toSubmodule (w r)).mp (hw r).2 _
      ⟨_, bilateralShiftPow_mem_of_isReducing hM_red k
        (scalarPointwiseShift_pow_mem hM_inv m (hw n).1), rfl⟩

private lemma wandering_orth_and_span {M : ClosedSubmodule ℂ L2Hardy}
    (hM_red : M.toSubmodule.IsReducing (bilateralShift (K := HardySpace) : Module.End ℂ _))
    (hM_inv : ∀ g ∈ M, scalarPointwiseShift g ∈ M)
    {J : UnitAddCircle → ClosedSubmodule ℂ HardySpace}
    (hJ : IsMeasurableRangeFunction J) (hMJ : M.toSubmodule = rangeFunctionSubmodule J)
    (w : ℕ → L2Hardy) (hw : ∀ n,
      w n = (wanderingSubspace M).toSubmodule.starProjection (constCircleLp (hardyBasis n))) :
    (∀ᵐ t ∂μT, J t = (Submodule.span ℂ (Set.range fun p : ℕ × ℕ ↦
      (hardyShift ^ p.1) (w p.2 t))).closure) ∧
    (∀ᵐ t ∂μT, ∀ r : ℕ, ∀ y ∈ J t, ⟪hardyShift y, w r t⟫_ℂ = 0) := by
  let W := wanderingSubspace M
  have _ := separableSpace_scalarHardySpace; have _ := W.isClosed.completeSpace_coe
  have _ := Submodule.HasOrthogonalProjection.ofCompleteSpace W.toSubmodule
  have hM_adj := ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hM_red
  have hSM := ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp
    ((Submodule.isReducing_orthogonal_iff (shiftImage M).toSubmodule _).mpr
      (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
        ⟨(Module.End.mem_invtSubmodule _).mpr fun _ ⟨g, hg, hgx⟩ ↦ ⟨_, hM_adj.1 hg,
          (commute_apply commute_bilateralShift_scalarPointwiseShift g).symm.trans
            (congrArg _ hgx)⟩,
         (Module.End.mem_invtSubmodule _).mpr fun _ ⟨g, hg, hgx⟩ ↦ ⟨_, hM_adj.2 hg,
          (commute_apply (adjoint_bilateralShift (K := HardySpace) ▸
            commute_bilateralShiftPow_scalarPointwiseShift (-1)) g).symm.trans
            (congrArg _ hgx)⟩⟩))
  have hW_red :
      W.toSubmodule.IsReducing (bilateralShift (K := HardySpace) : Module.End ℂ _) :=
    ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨(Module.End.mem_invtSubmodule _).mpr fun _ hg ↦ ⟨hM_adj.1 hg.1, hSM.1 hg.2⟩,
       (Module.End.mem_invtSubmodule _).mpr fun _ hg ↦ ⟨hM_adj.2 hg.1, hSM.2 hg.2⟩⟩
  have hw_mem_W (n) : w n ∈ W := (hw n) ▸ Submodule.starProjection_apply_mem _ _
  let RW : ClosedSubmodule ℂ L2Hardy := ⟨(Submodule.span ℂ
    (Set.range fun p : ℤ × ℕ ↦ bilateralShiftPow p.1 (w p.2))).topologicalClosure,
    Submodule.isClosed_topologicalClosure _⟩
  have hW_span : W.toSubmodule = RW.toSubmodule := eq_of_le_of_orth_eq_bot (K := W) (R := RW)
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr
      fun p : ℤ × ℕ ↦ bilateralShiftPow_mem_of_isReducing hW_red p.1 (hw_mem_W p.2)))
      W.isClosed) fun q hq_W hq_orth ↦ (bilateralShiftHilbertBasis hardyBasis).repr.injective
    (by ext ⟨k, n⟩
        rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
          bilateralShiftHilbertBasis_apply, ← W.toSubmodule.starProjection_eq_self_iff.mpr hq_W,
          ← Submodule.inner_starProjection_left_eq_right _ _ _,
          (commute_apply (bilateralShiftPow_starProjection_comm_of_isReducing hW_red k)
            (constCircleLp (hardyBasis n))).symm, ← hw n]
        exact (Submodule.mem_orthogonal RW.toSubmodule q).mp hq_orth _
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(k, n), rfl⟩)))
  let A : ℕ × ℕ → L2Hardy := fun p ↦ (scalarPointwiseShift ^ p.1) (w p.2)
  let RM : ClosedSubmodule ℂ L2Hardy := ⟨(Submodule.span ℂ (Set.range fun q : ℤ × (ℕ × ℕ) ↦
    bilateralShiftPow q.1 (A q.2))).topologicalClosure, Submodule.isClosed_topologicalClosure _⟩
  have hM_span : M.toSubmodule = RM.toSubmodule := le_antisymm (by
    rw [wold_span_closure hM_inv]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) RM.isClosed
    rintro _ ⟨⟨m, v⟩, rfl⟩
    have h_le : RW.toSubmodule ≤ RM.toSubmodule.comap (scalarPointwiseShift ^ m).toLinearMap :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr
        fun p : ℤ × ℕ ↦ Submodule.mem_comap.mpr ((commute_apply
          ((commute_bilateralShiftPow_scalarPointwiseShift p.1).pow_right m) (w p.2)) ▸
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(p.1, (m, p.2)), rfl⟩))))
        (RM.isClosed.preimage (scalarPointwiseShift ^ m).continuous)
    exact h_le (by rw [← hW_span]; exact v.2))
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr
      fun q : ℤ × (ℕ × ℕ) ↦ bilateralShiftPow_mem_of_isReducing hM_red q.1
        (scalarPointwiseShift_pow_mem hM_inv q.2.1 (hw_mem_W q.2.2).1))) M.isClosed)
  have hJ_span : ∀ᵐ t ∂μT, J t = (Submodule.span ℂ (Set.range fun p : ℕ × ℕ ↦
      (hardyShift ^ p.1) (w p.2 t))).closure :=
    ((rangeFunction_eq_span_closure_ae hJ hMJ A hM_span).and
      (ae_all_iff.mpr fun p : ℕ × ℕ ↦ scalarPointwiseShift_pow_ae p.1 (w p.2))).mono
      fun t ⟨ht1, ht2⟩ ↦ ht1.trans (congrArg (fun S ↦ (Submodule.span ℂ S).closure)
        (by ext x; simp [A, ht2]))
  refine ⟨hJ_span, ?_⟩
  have h_gen := wandering_orth_ae hM_red hM_inv w hw_mem_W
  filter_upwards [hJ_span, h_gen] with t htJ ht_gen r y hy
  let K_orth : ClosedSubmodule ℂ HardySpace :=
    ⟨((innerSL ℂ (w r t)).comp TauCeti.hardyShift).ker,
      ((innerSL ℂ (w r t)).comp TauCeti.hardyShift).isClosed_ker⟩
  exact inner_eq_zero_symm.mp <| (htJ ▸ Submodule.closure_le.mpr (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr fun p : ℕ × ℕ ↦
      inner_eq_zero_symm.mp (ht_gen p.1 p.2 r))) : (J t).toSubmodule ≤ K_orth.toSubmodule) hy

private lemma exists_measurable_firstNonzeroNormalized (w : ℕ → L2Hardy) :
    let φ₀ : UnitAddCircle → HardySpace := by
      classical
      exact fun t ↦ if h : ∃ n : ℕ, w n t ≠ 0 then
        ((‖w (Nat.find h) t‖⁻¹ : ℝ) : ℂ) • w (Nat.find h) t else 0
    StronglyMeasurable φ₀ ∧ ∀ t : UnitAddCircle, ‖φ₀ t‖ ≤ 1 := by
  classical
  intro φ₀
  let E (n : ℕ) : Set UnitAddCircle := {t | ‖w n t‖ ≠ 0} ∩ ⋂ k : Fin n, {t | ‖w k t‖ = 0}
  have hm (n) : Measurable fun t ↦ ‖w n t‖ := (Lp.stronglyMeasurable (w n)).norm.measurable
  let term (n : ℕ) (t : UnitAddCircle) : HardySpace :=
    if t ∈ E n then ((‖w n t‖⁻¹ : ℝ) : ℂ) • w n t else 0
  have hterm (n) : StronglyMeasurable (term n) := ((Complex.continuous_ofReal.measurable.comp
    (hm n).inv).stronglyMeasurable.smul (Lp.stronglyMeasurable (w n))).ite
    (((measurableSet_singleton 0).preimage (hm n)).compl.inter
      (MeasurableSet.iInter fun k ↦ (measurableSet_singleton 0).preimage (hm k)))
    stronglyMeasurable_const
  have hsum (t) : HasSum (fun n ↦ term n t) (φ₀ t) := by
    by_cases h : ∃ n : ℕ, w n t ≠ 0
    · have hn₀ : t ∈ E (Nat.find h) := ⟨norm_ne_zero_iff.mpr (Nat.find_spec h),
        Set.mem_iInter.mpr fun k ↦ norm_eq_zero.mpr (not_not.mp (Nat.find_min h k.2))⟩
      rw [show φ₀ t = term (Nat.find h) t by simp [φ₀, term, h, hn₀]]
      refine hasSum_single (Nat.find h) fun m hm_ne ↦ ite_eq_right_iff.mpr fun ⟨hne, hlt⟩ ↦ ?_
      rcases Nat.lt_or_gt_of_ne hm_ne with hlt' | hgt
      · exact absurd (not_not.mp (Nat.find_min h hlt')) (norm_ne_zero_iff.mp hne)
      · exact absurd (norm_eq_zero.mp (Set.mem_iInter.mp hlt ⟨Nat.find h, hgt⟩))
          (Nat.find_spec h)
    · simp [φ₀, h, term, show ∀ n, t ∉ E n from fun n ⟨hn, _⟩ ↦ h ⟨n, norm_ne_zero_iff.mp hn⟩]
  refine ⟨StronglyMeasurable.hasSum (L := SummationFilter.unconditional ℕ) hterm hsum, fun t ↦ ?_⟩
  dsimp only [φ₀]; split_ifs with h
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Nat.find_spec h))]
  · simp

private lemma isOperatorValuedSymbol_piecewise_hardyInnerMul
    {φ : L2Hardy} {φ₀ : UnitAddCircle → HardySpace} (hφ₀_sm : StronglyMeasurable φ₀)
    {J : UnitAddCircle → ClosedSubmodule ℂ HardySpace} {G : Set UnitAddCircle}
    [DecidablePred (· ∈ G)] (hG_meas : MeasurableSet G)
    (hG_P : ∀ t ∈ G, φ t = φ₀ t ∧ (J t = ⊥ → φ t = 0) ∧ (J t ≠ ⊥ → IsInnerHardy (φ t))) :
    IsOperatorValuedSymbol (fun t ↦ if t ∈ G then hardyInnerMul (φ t) else 0) := by
  classical
  have _ := separableSpace_scalarHardySpace
  let F₀ : UnitAddCircle → (HardySpace →L[ℂ] HardySpace) :=
    fun t ↦ if t ∈ G then hardyInnerMul (φ t) else 0
  rw [isOperatorValuedSymbol_iff_stronglyMeasurable]
  refine ⟨fun x ↦ ?_, 1, zero_le_one, Eventually.of_forall fun t ↦ ?_⟩
  · refine StronglyMeasurable.hasSum (L := SummationFilter.unconditional ℕ) (fun k ↦ ?_)
      fun t ↦ by simpa only [smul_apply] using (hardyBasis.hasSum_repr x).mapL (F₀ t)
    have heq : (fun t ↦ F₀ t (hardyBasis k)) =
        fun t ↦ if t ∈ G then (hardyShift ^ k) (φ₀ t) else 0 := funext fun t ↦ by
      dsimp only [F₀]; split_ifs with htG
      · by_cases hJt : J t = ⊥
        · rw [← (hG_P t htG).1, (hG_P t htG).2.1 hJt, hardyInnerMul_zero, zero_apply, map_zero]
        · rw [hardyInnerMul_hardyBasis ((hG_P t htG).2.2 hJt) k, (hG_P t htG).1]
      · rfl
    rw [show (fun t ↦ F₀ t (hardyBasis.repr x k • hardyBasis k)) =
        fun t ↦ hardyBasis.repr x k • F₀ t (hardyBasis k) from funext fun t ↦ map_smul _ _ _]
    exact (continuous_const_smul (hardyBasis.repr x k)).comp_stronglyMeasurable <| heq ▸
      ((hardyShift ^ k).continuous.comp_stronglyMeasurable hφ₀_sm).ite hG_meas
        stronglyMeasurable_const
  · split_ifs
    · by_cases hin : IsInnerHardy (φ t)
      · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [one_mul, (isometry_hardyInnerMul hin).norm_map_of_map_zero (map_zero _)]
      · simp [hardyInnerMul_of_not_isInnerHardy hin]
    · simp

/-- **Characterization of scalar unilateral basic subspaces**:
a closed subspace $\mathcal{N} \subseteq L^2(\mathbb{T}, H^2)$ is $U$-reducing and
$\widehat{S}^*$-invariant iff $\mathcal{N}^\perp = \phi L^2(\mathbb{T}, H^2)$ for some $\phi$
inner a.e. on $\{\lambda \in \mathbb{T} : J_{\mathcal{N}^\perp}(\lambda) \neq \{0\}\}$. -/
theorem isUnilateralBasicSubspaceScalar_iff_exists_inner (N : ClosedSubmodule ℂ L2Hardy) :
    IsUnilateralBasicSubspaceScalar N ↔
      ∃ φ : L2Hardy, ∃ J : UnitAddCircle → ClosedSubmodule ℂ HardySpace,
        IsMeasurableRangeFunction J ∧ Nᗮ.toSubmodule = rangeFunctionSubmodule J ∧
        Nᗮ.toSubmodule = hardyMulSubmodule φ ∧
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), J t ≠ ⊥ → IsInnerHardy (φ t)) := by
  refine ⟨fun hN ↦ ?_, fun ⟨φ, J, _, hMJ, hMul, _⟩ ↦ isUnilateralBasicSubspaceScalar_iff.mpr
    ⟨(Submodule.isReducing_orthogonal_iff N.toSubmodule _).mp
      ((ClosedSubmodule.toSubmodule_orthogonal_eq N).symm ▸ hMJ ▸
        isReducing_bilateralShift_rangeFunctionSubmodule J), fun f hf ↦ ?_⟩⟩
  · have _ := separableSpace_scalarHardySpace; let M : ClosedSubmodule ℂ L2Hardy := Nᗮ
    have hM_red := (Submodule.isReducing_orthogonal_iff N.toSubmodule _).mpr hN.isReducing
    have hM_inv (g) (hg : g ∈ M) : scalarPointwiseShift g ∈ M := by
      rw [ClosedSubmodule.mem_orthogonal] at hg ⊢; intro x hx
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hg _ (hN.adjoint_scalarPointwiseShift_mem hx)
    obtain ⟨J, hJ, hMJ⟩ :=
      (isReducing_bilateralShift_iff_exists_measurableRangeFunction M).mp hM_red
    have hJ_shift := ae_op_mem_of_opValuedMul_const_invariant hardyShift hJ hMJ
      fun g hg ↦ scalarPointwiseShift_eq_opValuedMul ▸ hM_inv g hg
    let w (n : ℕ) : L2Hardy :=
      (wanderingSubspace M).toSubmodule.starProjection (constCircleLp (hardyBasis n))
    obtain ⟨hJ_span, h_orth_ae⟩ := wandering_orth_and_span hM_red hM_inv hJ hMJ w fun _ ↦ rfl
    classical
    let φ₀ : UnitAddCircle → HardySpace := fun t ↦
      if h : ∃ n : ℕ, w n t ≠ 0 then ((‖w (Nat.find h) t‖⁻¹ : ℝ) : ℂ) • w (Nat.find h) t else 0
    obtain ⟨hφ₀_sm, hφ₀_norm⟩ := exists_measurable_firstNonzeroNormalized w
    have hφ₀_memLp : MemLp φ₀ 2 μT :=
      MemLp.of_bound hφ₀_sm.aestronglyMeasurable 1 (Eventually.of_forall hφ₀_norm)
    let φ : L2Hardy := hφ₀_memLp.toLp φ₀
    have hP_ae : ∀ᵐ t ∂μT, φ t = φ₀ t ∧ (J t = ⊥ → φ t = 0) ∧ (J t ≠ ⊥ → IsInnerHardy (φ t)) ∧
        (J t).toSubmodule = LinearMap.range (hardyInnerMul (φ t)).toLinearMap := by
      filter_upwards [hφ₀_memLp.coeFn_toLp, hJ_shift, hJ_span, h_orth_ae] with
        t hφt ht_shift ht_span ht_orth
      have hw_mem (n) : w n t ∈ J t := (ClosedSubmodule.mem_toSubmodule_iff _ _).mp
        (ht_span ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(0, n), by simp⟩))
      refine ⟨hφt, ?_⟩
      by_cases hJt : J t = ⊥
      · have hno : ¬ ∃ n : ℕ, w n t ≠ 0 := fun ⟨n, hn⟩ ↦ hn (by simpa [hJt] using hw_mem n)
        have hφ0 : φ t = 0 := by rw [hφt]; simp only [φ₀, hno, ↓reduceDIte]
        exact ⟨fun _ ↦ hφ0, (absurd hJt ·), by simp [hφ0, hardyInnerMul_zero, hJt]⟩
      · have hex : ∃ n : ℕ, w n t ≠ 0 := by_contra fun hno ↦ hJt (ht_span ▸ le_bot_iff.mp
          (Submodule.closure_le.mpr (Submodule.span_le.mpr (Set.range_subset_iff.mpr
            fun p : ℕ × ℕ ↦ by simp [not_not.mp (not_exists.mp hno p.2)]))))
        have hφ_eq : φ t = ((‖w (Nat.find hex) t‖⁻¹ : ℝ) : ℂ) • w (Nat.find hex) t := by
          rw [hφt]; simp only [φ₀, hex, ↓reduceDIte]
        obtain ⟨h_in, h_ran⟩ := isInnerHardy_of_wandering_orth hJt ht_shift (hw_mem _)
          (Nat.find_spec hex) (ht_orth _)
        exact ⟨(absurd · hJt), fun _ ↦ hφ_eq.symm ▸ h_in, hφ_eq.symm ▸ h_ran⟩
    obtain ⟨E_null, hE_sub, hE_meas_null, hE_zero⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp hP_ae)
    let G : Set UnitAddCircle := E_nullᶜ
    have hG_meas : MeasurableSet G := hE_meas_null.compl
    have hG_ae : ∀ᵐ t ∂μT, t ∈ G := ae_iff.mpr (by simpa [G] using hE_zero)
    have hG_P : ∀ t ∈ G, φ t = φ₀ t ∧ (J t = ⊥ → φ t = 0) ∧ (J t ≠ ⊥ → IsInnerHardy (φ t)) ∧
        (J t).toSubmodule = LinearMap.range (hardyInnerMul (φ t)).toLinearMap :=
      fun t ht ↦ by_contra fun hnot ↦ ht (hE_sub hnot)
    have hMul_ae (t) (htG : t ∈ G) (u : HardySpace) : ∀ᵐ z ∂μT,
        ((hardyInnerMul (φ t) u : HardySpace) : Lp ℂ 2 μT) z =
          ((φ t : HardySpace) : Lp ℂ 2 μT) z * ((u : HardySpace) : Lp ℂ 2 μT) z := by
      by_cases hJt : J t = ⊥
      · rw [(hG_P t htG).2.1 hJt, hardyInnerMul_zero, zero_apply, Submodule.coe_zero]
        exact (Lp.coeFn_zero ℂ 2 μT).mono fun z hz ↦ by rw [hz, Pi.zero_apply, zero_mul]
      · exact coe_hardyInnerMul_ae ((hG_P t htG).2.2.1 hJt) u
    let F₀ : UnitAddCircle → (HardySpace →L[ℂ] HardySpace) :=
      fun t ↦ if t ∈ G then hardyInnerMul (φ t) else 0
    have hF₀_sym := isOperatorValuedSymbol_piecewise_hardyInnerMul hφ₀_sm hG_meas
      fun t ht ↦ ⟨(hG_P t ht).1, (hG_P t ht).2.1, (hG_P t ht).2.2.1⟩
    have hMul_eq : M.toSubmodule = hardyMulSubmodule φ := le_antisymm (fun g hg ↦ by
      let f : L2Hardy := opValuedMul (fun t ↦ (F₀ t).adjoint) g
      have hgf : ∀ᵐ t ∂μT, g t = hardyInnerMul (φ t) (f t) := by
        filter_upwards [opValuedMul_ae hF₀_sym.adjoint g, hG_ae,
          (mem_rangeFunctionSubmodule_iff J g).mp (hMJ ▸ hg)] with t ht2 htG hgt
        rw [ht2]; simp only [htG, ↓reduceIte]
        by_cases hJt : J t = ⊥
        · rw [hJt, ClosedSubmodule.mem_bot] at hgt; rw [hgt, map_zero, map_zero]
        · obtain ⟨y, hy⟩ : g t ∈ LinearMap.range (hardyInnerMul (φ t)).toLinearMap :=
            (hG_P t htG).2.2.2 ▸ hgt
          change hardyInnerMul (φ t) y = g t at hy; rw [← hy]
          exact congrArg (hardyInnerMul (φ t)) (congrArg (· y)
            ((ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mp
              (isometry_hardyInnerMul ((hG_P t htG).2.2.1 hJt)))).symm
      exact (mem_hardyMulSubmodule_iff).mpr ⟨f,
        (hgf.and hG_ae).mono fun t ⟨hgt, htG⟩ ↦ hgt ▸ hMul_ae t htG (f t)⟩) fun g hg ↦ by
      obtain ⟨f, hf⟩ := (mem_hardyMulSubmodule_iff).mp hg
      rw [hMJ, mem_rangeFunctionSubmodule_iff]
      filter_upwards [hf, hG_ae] with t htz htG
      rw [← ClosedSubmodule.mem_toSubmodule_iff, (hG_P t htG).2.2.2]
      exact ⟨f t, Subtype.ext (Lp.ext (htz.mp ((hMul_ae t htG (f t)).mono
        fun _ h2 h1 ↦ h2.trans h1.symm)))⟩
    exact ⟨φ, J, hJ, hMJ, hMul_eq, hP_ae.mono fun _ ht ↦ ht.2.2.1⟩
  · rw [← ClosedSubmodule.orthogonal_orthogonal_eq N, ClosedSubmodule.mem_orthogonal]
    intro g hg; rw [ContinuousLinearMap.adjoint_inner_right]
    exact (ClosedSubmodule.mem_orthogonal' N _).mp (show scalarPointwiseShift g ∈ Nᗮ from by
      change scalarPointwiseShift g ∈ Nᗮ.toSubmodule; rw [hMul]
      exact scalarPointwiseShift_mem_hardyMulSubmodule φ (hMul ▸ hg)) f hf

/-- **Range function of $\phi L^2(\mathbb{T}, H^2)$** (`main.tex:761`, `[ACCP22, Prop. 3.11]`):
$J(\lambda) = \phi(\lambda) H^2$ a.e. when $\phi$ is inner a.e. on $\{J \neq \{0\}\}$. -/
theorem rangeFunction_hardyMulSubmodule_eq_range_hardyInnerMul_ae
    {φ : L2Hardy} {J : UnitAddCircle → ClosedSubmodule ℂ HardySpace}
    (hJ : IsMeasurableRangeFunction J) (hJM : rangeFunctionSubmodule J = hardyMulSubmodule φ)
    (hφ : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), J t ≠ ⊥ → IsInnerHardy (φ t)) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (J t).toSubmodule = LinearMap.range (hardyInnerMul (φ t)).toLinearMap := by
  have _ := separableSpace_scalarHardySpace
  let M : ClosedSubmodule ℂ L2Hardy :=
    ⟨rangeFunctionSubmodule J, isClosed_rangeFunctionSubmodule J⟩
  obtain ⟨A, hSpan, hJ_span⟩ := exists_countable_bilateralShift_span_rangeFunction (M := M) hJ rfl
  choose f hf using fun n : ℕ ↦ (mem_hardyMulSubmodule_iff).mp (show A n ∈ hardyMulSubmodule φ
    from hJM ▸ show A n ∈ M.toSubmodule from
      hSpan ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(0, n), by simp⟩))
  have hShift_ae : ∀ᵐ t ∂μT, ∀ m : ℕ, (hardyShift ^ m) (φ t) ∈ J t := ae_all_iff.mpr fun m ↦
    ((scalarPointwiseShift_pow_ae m φ).and ((mem_rangeFunctionSubmodule_iff J _).mp (hJM ▸
      scalarPointwiseShift_pow_mem (fun _ ↦ scalarPointwiseShift_mem_hardyMulSubmodule φ) m
        (self_mem_hardyMulSubmodule φ)))).mono fun t ⟨ht1, ht2⟩ ↦ by
      dsimp only at ht1; rwa [← ht1]
  have hφ_mem : ∀ᵐ t ∂μT, φ t ∈ J t :=
    (mem_rangeFunctionSubmodule_iff J φ).mp (hJM ▸ self_mem_hardyMulSubmodule φ)
  filter_upwards [hφ, hJ_span, hφ_mem, hShift_ae, ae_all_iff.mpr hf] with
    t hφt ht_span hφ_Jt ht_shift ht_prod
  by_cases hJt : J t = ⊥
  · have hφ0 : φ t = 0 := by rwa [hJt, ClosedSubmodule.mem_bot] at hφ_Jt
    simp [hφ0, hardyInnerMul_zero, hJt]
  · have hin : IsInnerHardy (φ t) := hφt hJt
    let R : ClosedSubmodule ℂ HardySpace :=
      ⟨LinearMap.range (hardyInnerMul (φ t)).toLinearMap, hardyInnerMul_of_isInnerHardy hin ▸
        isClosed_range_toeplitz_of_isInnerMultiplier hin.isInnerMultiplier_innerMultiplier⟩
    have hR_le : (J t).toSubmodule ≤ R.toSubmodule := ht_span ▸ Submodule.closure_le.mpr
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun n : ℕ ↦
        (mem_range_hardyInnerMul_iff_ae hin (A n t)).mpr ⟨f n t, ht_prod n⟩))
    exact le_antisymm hR_le (by
      rw [range_hardyInnerMul_eq hin]
      exact Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun m : ℕ ↦ ht_shift m)) (J t).isClosed)

/-- **Model-space fiber remark** (`main.tex:763–773`): if $\mathcal{N} \subseteq
L^2(\mathbb{T}, H^2)$ is a scalar unilateral basic subspace ($U$-reducing and
$\widehat{S}^*$-invariant), then its measurable range function $J$ takes values in backward-shift
invariant subspaces (model spaces) of $H^2$ almost everywhere. -/
theorem IsUnilateralBasicSubspaceScalar.rangeFunction_backwardShift_mem
    {N : ClosedSubmodule ℂ L2Hardy} (hN : IsUnilateralBasicSubspaceScalar N)
    {J : UnitAddCircle → ClosedSubmodule ℂ HardySpace}
    (hJ : IsMeasurableRangeFunction J) (hNJ : N.toSubmodule = rangeFunctionSubmodule J) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ∀ f ∈ J t, hardyBackwardShift f ∈ J t :=
  ae_op_mem_of_opValuedMul_const_invariant hardyBackwardShift hJ hNJ fun _ hg ↦
    adjoint_scalarPointwiseShift_eq_opValuedMul ▸ hN.adjoint_scalarPointwiseShift_mem hg

end MultiplierCharacterization

end Papers.arxiv_2206_11660
