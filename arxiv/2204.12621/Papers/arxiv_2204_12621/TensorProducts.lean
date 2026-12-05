module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.KernelTensorPower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2204_12621.RKHSSetting
public import TauCeti.Topology.Order.DecreasingRearrangement

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Tensor-Product RKHS Embeddings, SVD Rearrangements, and Hyperbolic-Cross Counting

Preparation for Section 8 (`Example \ref{ex:tp}`, `main.tex` L1603--1639) of Dolbeault, Krieg, and
Ullrich (`arXiv:2204.12621v1`), proved under standard Lean axioms:

1. **Tensor-product Hilbert basis and separability**: `inner_finPureTensor`,
   `finTensorHilbertBasis`, and `separableSpace_finTensorProdSpace` on `RKHS.FinTensorProdSpace`.
2. **Product-measure $L^2(\mu^{\otimes d})$ embedding and ordered SVD**:
   `aestronglyMeasurable_finTensorProdSpace`, `rkhsFiniteTrace_finTensorProdSpace`,
   `integral_kernel_finTensorProdSpace`, `memLp_finTensorProdSpace`,
   `inner_rkhsToLpCLM_finPureTensor`, `rkhsSingVal_finTensorProdSpace`,
   `rkhsSingVal_finTensorProdSpace_le`, and `le_rkhsSingVal_finTensorProdSpace`.
3. **Hyperbolic-cross counting and width asymptotics (`d ≥ 1`)**:
   `hcSet`, `hcCount`, `hcCount_le`, `le_hcCount`, `decreasingRearrangement_prod_inv_pow_le`,
   `le_decreasingRearrangement_prod_inv_pow`, `rkhsSingVal_finTensorProdSpace_inv_pow_le`, and
   `le_rkhsSingVal_finTensorProdSpace_inv_pow`.

## Source correspondence

From `main.tex` (`arXiv:2204.12621v1`, Section 8,
 L1603--1639).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12621

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Tensor-Product RKHS Inner Products, Hilbert Bases, and Separability -/

section TensorHilbertBasis

private lemma kerFun_one_dense_span {D H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ] :
    (Submodule.span ℂ (Set.range fun x : D ↦ RKHS.kerFun H x (1 : ℂ))).topologicalClosure = ⊤ := by
  have hsub : Submodule.span ℂ {RKHS.kerFun H x c | (x : D) (c : ℂ)} ≤
      Submodule.span ℂ (Set.range fun x : D ↦ RKHS.kerFun H x (1 : ℂ)) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨x, c, rfl⟩
    rw [show RKHS.kerFun H x c = c • RKHS.kerFun H x (1 : ℂ) by
      rw [← map_smul, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x, rfl⟩)
  exact top_unique (RKHS.kerFun_dense (H := H) ▸ Submodule.topologicalClosure_mono hsub)

private lemma kerFun_finTensorProdSpace_eq_finPureTensor {d : ℕ} {D H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
    (y : Fin d → D) :
    RKHS.kerFun (RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H))
        y (1 : ℂ) =
      RKHS.finPureTensor (𝕜 := ℂ) (fun i ↦ RKHS.kerFun H (y i) (1 : ℂ)) := by
  refine RKHS.ext fun x ↦ ?_
  rw [RKHS.kerFun_apply, RKHS.kernel_finTensorProdSpace, RKHS.finPureTensor_apply]
  exact Finset.prod_congr rfl fun i _ ↦ (RKHS.kerFun_apply (H := H) (y i) 1 (x i)).symm

private lemma finPureTensor_update_apply {d : ℕ} {D H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
    (f : Fin d → H) (j : Fin d) (w : H) (x : Fin d → D) :
    RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) (Function.update f j w) x =
      w (x j) * ∏ i ∈ Finset.univ.erase j, f i (x i) := by
  rw [RKHS.finPureTensor_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Function.update_self]
  congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma finPureTensor_update_add {d : ℕ} {D H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ] (f : Fin d → H) (j : Fin d)
    (u v : H) :
    RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) (Function.update f j (u + v)) =
      RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) (Function.update f j u) +
        RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) (Function.update f j v) :=
  RKHS.ext fun x ↦ by simp only [RKHS.coe_add, Pi.add_apply, finPureTensor_update_apply, add_mul]

private lemma finPureTensor_update_smul {d : ℕ} {D H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ] (f : Fin d → H) (j : Fin d)
    (c : ℂ) (u : H) :
    RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) (Function.update f j (c • u)) =
      c • RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) (Function.update f j u) :=
  RKHS.ext fun x ↦ by
    simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, finPureTensor_update_apply, mul_assoc]

private noncomputable def finPureTensorUpdateCLM {d : ℕ} {D H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
    (f : Fin d → H) (j : Fin d) :
    H →L[ℂ] RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ RKHS.finPureTensor (𝕜 := ℂ) (Function.update f j u)
      map_add' := finPureTensor_update_add f j
      map_smul' := finPureTensor_update_smul f j }
    (∏ i ∈ Finset.univ.erase j, ‖f i‖) fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [RKHS.norm_finPureTensor, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        Function.update_self, mul_comm, Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]

private lemma forall_of_pi_dense_span {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Set H} (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    {P : (Fin d → H) → Prop} (h_base : ∀ f : Fin d → H, (∀ i, f i ∈ S) → P f)
    (h_sub : ∀ (f : Fin d → H) (j : Fin d),
      ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ ∀ u, u ∈ K ↔ P (Function.update f j u)) :
    ∀ f : Fin d → H, P f := by
  have hstep : ∀ (k : ℕ), k ≤ d → ∀ f : Fin d → H, (∀ i : Fin d, k ≤ i.1 → f i ∈ S) → P f := by
    intro k; induction k with
    | zero => exact fun _ f hf ↦ h_base f fun i ↦ hf i (Nat.zero_le _)
    | succ k ih =>
      intro hk f hf; let j : Fin d := ⟨k, hk⟩; obtain ⟨K, hK_closed, hK_iff⟩ := h_sub f j
      have hle : Submodule.span ℂ S ≤ K := Submodule.span_le.mpr fun s hs ↦
        (hK_iff s).mpr (ih (Nat.le_of_lt hk) (Function.update f j s) fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; simpa using hs
          · rw [Function.update_of_ne hij]
            exact hf i (by have hne : i.1 ≠ k := fun heq ↦ hij (Fin.ext heq); omega))
      have htop := (Submodule.span ℂ S).topologicalClosure_minimal hle hK_closed; rw [hS] at htop
      simpa using (hK_iff (f j)).mp ((SetLike.ext_iff.mp (top_unique htop) (f j)).mpr trivial)
  exact fun f ↦ hstep d le_rfl f fun i hi ↦ absurd i.2 (not_lt.mpr hi)

/-- Inner product of two pure tensors in `RKHS.FinTensorProdSpace`. -/
theorem inner_finPureTensor {d : ℕ} {D H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ] (f g : Fin d → H) :
    ⟪RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) f,
        RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) g⟫_ℂ = ∏ i : Fin d, ⟪f i, g i⟫_ℂ := by
  refine forall_of_pi_dense_span (H := H) (kerFun_one_dense_span (D := D) (H := H))
    (P := fun g ↦
      ⟪RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) f,
        RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) g⟫_ℂ = ∏ i : Fin d, ⟪f i, g i⟫_ℂ)
    ?_ ?_ g
  · intro g hg; choose y hy using hg
    rw [show g = fun i ↦ RKHS.kerFun H (y i) (1 : ℂ) from funext fun i ↦ (hy i).symm,
      ← kerFun_finTensorProdSpace_eq_finPureTensor]
    simp only [RKHS.inner_kerFun, RCLike.inner_apply, one_mul, RKHS.finPureTensor_apply, map_prod]
  · intro g j
    let L₁ : H →L[ℂ] ℂ := (innerSL ℂ (RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) f)).comp
      (finPureTensorUpdateCLM (D := D) g j)
    let L₂ : H →L[ℂ] ℂ := (∏ i ∈ Finset.univ.erase j, ⟪f i, g i⟫_ℂ) • innerSL ℂ (f j)
    refine ⟨(L₁ - L₂).ker, (L₁ - L₂).isClosed_ker, fun u ↦ ?_⟩
    rw [show u ∈ (L₁ - L₂).ker ↔ L₁ u = L₂ u by
      rw [LinearMap.mem_ker]; change (L₁ - L₂) u = 0 ↔ _; rw [sub_apply, sub_eq_zero]]
    suffices L₂ u = ∏ i : Fin d, ⟪f i, Function.update g j u i⟫_ℂ from this ▸ Iff.rfl
    dsimp only [L₂]; rw [smul_apply, innerSL_apply_apply, smul_eq_mul,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm, Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Hilbert basis of `RKHS.FinTensorProdSpace` induced by a Hilbert basis `e` of `H`. -/
noncomputable def finTensorHilbertBasis {d : ℕ} {D H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ] (e : HilbertBasis ι ℂ H) :
    HilbertBasis (Fin d → ι) ℂ
      (RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H)) := by
  classical
  refine HilbertBasis.mkOfOrthogonalEqBot
    (v := fun α : Fin d → ι ↦ RKHS.finPureTensor (𝕜 := ℂ) fun i ↦ e (α i)) ?_ ?_
  · rw [orthonormal_iff_ite]; intro α β; rw [inner_finPureTensor]
    by_cases hαβ : α = β
    · subst hαβ; rw [ite_eq_left rfl]; exact Finset.prod_eq_one fun i _ ↦ by
        rw [orthonormal_iff_ite.mp e.orthonormal (α i) (α i), ite_eq_left rfl]
    · rw [ite_eq_right hαβ]
      obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ β i := by by_contra! hall; exact hαβ (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [orthonormal_iff_ite.mp e.orthonormal (α i₀) (β i₀), ite_eq_right hi₀])
  · rw [Submodule.eq_bot_iff]; intro Ψ hΨ; rw [Submodule.mem_orthogonal] at hΨ
    have hzero : ∀ f : Fin d → H, ⟪RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) f, Ψ⟫_ℂ = 0 := by
      refine forall_of_pi_dense_span (H := H) e.dense_span ?_ ?_
      · intro f hf; choose α hα using hf
        rw [show f = fun i ↦ e (α i) from funext fun i ↦ (hα i).symm]
        exact hΨ _ (Submodule.subset_span ⟨α, rfl⟩)
      · intro f j; let φ := finPureTensorUpdateCLM (D := D) f j
        refine ⟨((innerSL ℂ Ψ).comp φ).ker, ((innerSL ℂ Ψ).comp φ).isClosed_ker, fun u ↦ ?_⟩
        simp only [LinearMap.mem_ker]
        change ⟪Ψ, RKHS.finPureTensor (𝕜 := ℂ) (Function.update f j u)⟫_ℂ = 0 ↔ _
        exact ⟨fun h ↦ by rw [← inner_conj_symm, h, map_zero],
          fun h ↦ by rw [← inner_conj_symm, h, map_zero]⟩
    refine RKHS.ext fun y ↦ ?_; have hy := hzero fun i ↦ RKHS.kerFun H (y i) (1 : ℂ)
    rw [← kerFun_finTensorProdSpace_eq_finPureTensor] at hy
    simpa [RKHS.inner_kerFun, RCLike.inner_apply] using hy

@[simp]
theorem finTensorHilbertBasis_apply {d : ℕ} {D H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ] (e : HilbertBasis ι ℂ H)
    (α : Fin d → ι) :
    finTensorHilbertBasis (d := d) (D := D) e α =
      RKHS.finPureTensor (𝕜 := ℂ) (fun i ↦ e (α i)) := by
  classical
  rw [finTensorHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Separability of `RKHS.FinTensorProdSpace` for any `d : ℕ` when `H` is separable. -/
theorem separableSpace_finTensorProdSpace (d : ℕ) (D H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℂ H D ℂ] :
    SeparableSpace
      (RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H)) := by
  obtain ⟨w, e, hw, _⟩ := exists_countable_hilbertBasis H; have : Countable w := hw
  let b := finTensorHilbertBasis (d := d) (D := D) e
  have : SeparableSpace (lp (fun _ : Fin d → w ↦ ℂ) 2) := lp.separableSpace ENNReal.ofNat_ne_top
  exact b.repr.symm.surjective.denseRange.separableSpace b.repr.symm.continuous

end TensorHilbertBasis

/-! ### 2. Product-Measure $L^2(\mu^{\otimes d})$ Embedding, Finite Trace, and Ordered SVD -/

section TensorSVD

private lemma re_kernel_finTensorProdSpace_diag {d : ℕ} {D H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ] (x : Fin d → D) :
    RCLike.re (RKHS.kernel
        (RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H))
        x x (1 : ℂ)) =
      ∏ i : Fin d, RCLike.re (RKHS.kernel H (x i) (x i) (1 : ℂ)) := by
  have hreal (y : D) :
      ((RCLike.re (RKHS.kernel H y y (1 : ℂ)) : ℝ) : ℂ) = RKHS.kernel H y y (1 : ℂ) := by
    have hinn : RKHS.kernel H y y (1 : ℂ) = ⟪RKHS.kerFun H y 1, RKHS.kerFun H y 1⟫_ℂ := by
      simpa [RKHS.kerFun_apply] using (RKHS.kerFun_inner (H := H) y 1 (RKHS.kerFun H y 1)).symm
    rw [hinn, inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq_to_K]; norm_cast
  have hprod : (∏ i : Fin d, RKHS.kernel H (x i) (x i) (1 : ℂ)) =
      ((∏ i : Fin d, RCLike.re (RKHS.kernel H (x i) (x i) (1 : ℂ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ ↦ (hreal (x i)).symm
  rw [RKHS.kernel_finTensorProdSpace, hprod, RCLike.re_to_complex, Complex.ofReal_re]

private lemma integrable_and_integral_pi_prod {E : Type*} [RCLike E] {D : Type*}
    {mD : MeasurableSpace D} {μ : Measure D} [SigmaFinite μ] :
    ∀ {d : ℕ} (g : Fin d → D → E), (∀ i, Integrable (g i) μ) →
      Integrable (fun x : Fin d → D ↦ ∏ i : Fin d, g i (x i)) (Measure.pi fun _ : Fin d ↦ μ) ∧
        ∫ x : Fin d → D, (∏ i : Fin d, g i (x i)) ∂(Measure.pi fun _ : Fin d ↦ μ) =
          ∏ i : Fin d, ∫ y, g i y ∂μ
  | 0, g, _ => by rw [Measure.pi_of_empty _]; simp
  | d + 1, g, hg => by
    let μd : Measure (Fin d → D) := Measure.pi fun _ : Fin d ↦ μ
    have : SigmaFinite μd := inferInstance
    obtain ⟨ih_int, ih_val⟩ :=
      integrable_and_integral_pi_prod (fun j : Fin d ↦ g j.succ) fun j ↦ hg j.succ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ D) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (d + 1) ↦ μ) (μ.prod μd) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ) 0
    let F : D × (Fin d → D) → E := fun p ↦ g 0 p.1 * ∏ j : Fin d, g j.succ (p.2 j)
    have hF_comp : (fun x : Fin (d + 1) → D ↦ ∏ i : Fin (d + 1), g i (x i)) = fun x ↦ F (e x) :=
      funext fun x ↦ by rw [Fin.prod_univ_succ]; rfl
    refine ⟨?_, ?_⟩
    · rw [hF_comp]
      exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr ((hg 0).mul_prod ih_int)
    · rw [hF_comp, hmp.integral_comp e.measurableEmbedding F]; dsimp only [F]
      rw [integral_prod_mul (g 0) (fun q : Fin d → D ↦ ∏ j : Fin d, g j.succ (q j)), ih_val,
        Fin.prod_univ_succ]

/-- Measurability of every function in `RKHS.FinTensorProdSpace` w.r.t. `Measure.pi`. -/
theorem aestronglyMeasurable_finTensorProdSpace (d : ℕ) {D H : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [SigmaFinite μ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)
    (f : RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H)) :
    AEStronglyMeasurable (f : (Fin d → D) → ℂ) (Measure.pi fun _ : Fin d ↦ μ) := by
  let μ_d := Measure.pi fun _ : Fin d ↦ μ
  obtain ⟨w, e, hw, _⟩ := exists_countable_hilbertBasis H; have : Countable w := hw
  let b := finTensorHilbertBasis (d := d) (D := D) e
  have hmeas_b (α : Fin d → w) : AEStronglyMeasurable (⇑(b α) : (Fin d → D) → ℂ) μ_d := by
    rw [show (⇑(b α) : (Fin d → D) → ℂ) = fun x ↦ ∏ i : Fin d, ((e (α i) : H) : D → ℂ) (x i) by
      ext x; rw [finTensorHilbertBasis_apply, RKHS.finPureTensor_apply]]
    exact Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
      (hmem (e (α i))).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ μ) i)
  have happrox : ∀ n : ℕ, ∃ s : Finset (Fin d → w),
      ‖(∑ α ∈ s, ⟪b α, f⟫_ℂ • b α) - f‖ < ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by
    have hs := b.hasSum_repr f; simp_rw [b.repr_apply_apply] at hs
    obtain ⟨s, hs⟩ := (hs.eventually
      (Metric.ball_mem_nhds f (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹))).exists
    exact ⟨s, by rw [dist_eq_norm] at hs; exact hs⟩
  choose s hs using happrox
  let fn : ℕ → RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H) :=
    fun n ↦ ∑ α ∈ s n, ⟪b α, f⟫_ℂ • b α
  have hfn_meas (n : ℕ) : AEStronglyMeasurable (⇑(fn n) : (Fin d → D) → ℂ) μ_d := by
    rw [show (⇑(fn n) : (Fin d → D) → ℂ) =
        fun x ↦ ∑ α ∈ s n, ⟪b α, f⟫_ℂ * (⇑(b α) : (Fin d → D) → ℂ) x by
      ext x; dsimp only [fn]; rw [← RKHS.eval_apply, map_sum]; simp [RKHS.eval_apply, smul_eq_mul]]
    exact Finset.aestronglyMeasurable_fun_sum (s n) fun α _ ↦ (hmeas_b α).const_mul _
  have hfn_tend : Tendsto fn atTop (𝓝 f) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hs n).le)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by simp [one_div])
  exact aestronglyMeasurable_of_tendsto_ae atTop hfn_meas (Eventually.of_forall fun x ↦ by
    simpa [Function.comp_def] using ((RKHS.eval _ x).continuous.tendsto f).comp hfn_tend)

/-- Finite kernel trace on `RKHS.FinTensorProdSpace` w.r.t. `Measure.pi`. -/
theorem rkhsFiniteTrace_finTensorProdSpace (d : ℕ) {D H : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [SigmaFinite μ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H D ℂ] (htrace : rkhsFiniteTrace H μ) :
    rkhsFiniteTrace
      (RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H))
      (Measure.pi fun _ : Fin d ↦ μ) := by
  rw [rkhsFiniteTrace_def] at htrace ⊢; rw [funext re_kernel_finTensorProdSpace_diag]
  exact (integrable_and_integral_pi_prod (μ := μ)
    (fun (_ : Fin d) (y : D) ↦ RCLike.re (RKHS.kernel H y y (1 : ℂ))) fun _ ↦ htrace).1

/-- Product trace formula $\int K_d(x, x)\, d\mu^{\otimes d}(x) = (\int K(x, x)\, d\mu(x))^d$. -/
theorem integral_kernel_finTensorProdSpace (d : ℕ) {D H : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [SigmaFinite μ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H D ℂ] (htrace : rkhsFiniteTrace H μ) :
    ∫ x : Fin d → D, RCLike.re (RKHS.kernel
        (RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H))
        x x (1 : ℂ)) ∂(Measure.pi fun _ : Fin d ↦ μ) =
      (∫ x, RCLike.re (RKHS.kernel H x x (1 : ℂ)) ∂μ) ^ d := by
  rw [rkhsFiniteTrace_def] at htrace
  rw [funext re_kernel_finTensorProdSpace_diag, (integrable_and_integral_pi_prod (μ := μ)
    (fun (_ : Fin d) (y : D) ↦ RCLike.re (RKHS.kernel H y y (1 : ℂ))) fun _ ↦ htrace).2]
  simp

/-- Continuous $L^2(\mu^{\otimes d})$ membership for every function in `RKHS.FinTensorProdSpace`. -/
theorem memLp_finTensorProdSpace (d : ℕ) {D H : Type*} {mD : MeasurableSpace D} {μ : Measure D}
    [SigmaFinite μ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)
    (htrace : rkhsFiniteTrace H μ)
    (f : RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H)) :
    MemLp (f : (Fin d → D) → ℂ) 2 (Measure.pi fun _ : Fin d ↦ μ) := by
  let Hd := RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H)
  have hmeas := aestronglyMeasurable_finTensorProdSpace d hmem f
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have htr : Integrable (fun x : Fin d → D ↦
      ‖f‖ ^ 2 * RCLike.re (RKHS.kernel Hd x x (1 : ℂ))) (Measure.pi fun _ : Fin d ↦ μ) :=
    ((rkhsFiniteTrace_def _ _).mp (rkhsFiniteTrace_finTensorProdSpace d htrace)).const_mul _
  refine htr.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hpt : ‖f x‖ ≤ ‖f‖ * Real.sqrt (RCLike.re (RKHS.kernel Hd x x (1 : ℂ))) := by
    rw [← norm_kernel_diag_eq_re (H := Hd) x]; exact RKHS.norm_apply_le f x
  have hk_nn : 0 ≤ RCLike.re (RKHS.kernel Hd x x (1 : ℂ)) := by
    rw [← norm_kernel_diag_eq_re (H := Hd) x]; exact norm_nonneg _
  exact (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hk_nn])

/-- Multiplicativity of the $L^2(\mu^{\otimes d})$ inner product on `RKHS.finPureTensor`. -/
theorem inner_rkhsToLpCLM_finPureTensor (d : ℕ) {D H : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [SigmaFinite μ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)
    (hmem_d : ∀ f : RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H),
      MemLp (f : (Fin d → D) → ℂ) 2 (Measure.pi fun _ : Fin d ↦ μ)) (f g : Fin d → H) :
    ⟪rkhsToLpCLM _ (Measure.pi fun _ : Fin d ↦ μ) hmem_d
        (RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) f),
      rkhsToLpCLM _ (Measure.pi fun _ : Fin d ↦ μ) hmem_d
        (RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) g)⟫_ℂ =
      ∏ i : Fin d, ⟪rkhsToLpCLM H μ hmem (f i), rkhsToLpCLM H μ hmem (g i)⟫_ℂ := by
  rw [rkhsToLpCLM_inner]
  have hint (i : Fin d) : Integrable (fun x : D ↦ star (f i x) * g i x) μ :=
    (hmem (f i)).star.integrable_mul (hmem (g i))
  rw [show (fun x : Fin d → D ↦ star (RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) f x) *
        RKHS.finPureTensor (𝕜 := ℂ) (X := fun _ ↦ D) g x) =
      fun x : Fin d → D ↦ ∏ i : Fin d, star (f i (x i)) * g i (x i) by
    ext x; simp only [RKHS.finPureTensor_apply, star_prod, Finset.prod_mul_distrib],
    (integrable_and_integral_pi_prod (μ := μ) (fun i x ↦ star (f i x) * g i x) hint).2]
  exact Finset.prod_congr rfl fun i _ ↦ (rkhsToLpCLM_inner (f i) (g i)).symm

private lemma decreasingRearrangement_comp_equiv {ι₁ ι₂ : Type*} (r : ι₂ → ℝ) (e : ι₁ ≃ ι₂)
    (n : ℕ) : TauCeti.decreasingRearrangement (r ∘ e) n = TauCeti.decreasingRearrangement r n := by
  classical
  rw [TauCeti.decreasingRearrangement_def, TauCeti.decreasingRearrangement_def]
  congr 2; ext a; simp only [Set.mem_ofPred_eq, Function.comp_apply]; constructor
  · rintro ⟨s, hsc, hs⟩
    refine ⟨s.map e.toEmbedding, by rw [Finset.card_map, hsc], fun i hi ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi; exact hs j hj
  · rintro ⟨s, hsc, hs⟩
    refine ⟨s.map e.symm.toEmbedding, by rw [Finset.card_map, hsc], fun i hi ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi; simpa using hs j hj

private lemma decreasingRearrangement_mono {ι : Type*} {r₁ r₂ : ι → ℝ}
    (hr₂ : BddAbove (Set.range r₂)) (hle : ∀ i, r₁ i ≤ r₂ i) (n : ℕ) :
    TauCeti.decreasingRearrangement r₁ n ≤ TauCeti.decreasingRearrangement r₂ n := by
  rw [TauCeti.decreasingRearrangement_def]; refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro a (rfl | ⟨s, hsc, hs⟩)
  · exact TauCeti.decreasingRearrangement_nonneg n
  · exact TauCeti.le_decreasingRearrangement hr₂ hsc fun i hi ↦ (hs i hi).trans (hle i)

private lemma decreasingRearrangement_const_mul {ι : Type*} {r : ι → ℝ}
    (hr : BddAbove (Set.range r)) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    TauCeti.decreasingRearrangement (fun i ↦ c * r i) n =
      c * TauCeti.decreasingRearrangement r n := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]; exact TauCeti.decreasingRearrangement_zero n
  have hbdd : BddAbove (Set.range fun i ↦ c * r i) := by
    obtain ⟨M, hM⟩ := hr
    exact ⟨c * M, fun _ ⟨i, hi⟩ ↦ hi ▸ mul_le_mul_of_nonneg_left (hM ⟨i, rfl⟩) hc⟩
  refine le_antisymm ?_ ?_
  · rw [TauCeti.decreasingRearrangement_def]; refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
    rintro a (rfl | ⟨s, hsc, hs⟩)
    · exact mul_nonneg hc (TauCeti.decreasingRearrangement_nonneg n)
    · have hle := TauCeti.le_decreasingRearrangement hr hsc fun i hi ↦
        (inv_mul_le_iff₀ hc_pos).mpr (hs i hi)
      exact (mul_le_mul_of_nonneg_left hle hc).trans_eq' (by field_simp [hc_pos.ne'])
  · have hle : TauCeti.decreasingRearrangement r n ≤
        c⁻¹ * TauCeti.decreasingRearrangement (fun i ↦ c * r i) n := by
      rw [TauCeti.decreasingRearrangement_def]; refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
      rintro b (rfl | ⟨s, hsc, hs⟩)
      · exact mul_nonneg (inv_nonneg.mpr hc) (TauCeti.decreasingRearrangement_nonneg n)
      · exact (le_inv_mul_iff₀ hc_pos).mpr (TauCeti.le_decreasingRearrangement hbdd hsc
          fun i hi ↦ mul_le_mul_of_nonneg_left (hs i hi) hc)
    exact (mul_le_mul_of_nonneg_left hle hc).trans_eq (by field_simp [hc_pos.ne'])

private lemma bddAbove_prod_rkhsSingVal (d : ℕ) {D H : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) :
    BddAbove (Set.range fun γ : Fin d → ℕ ↦ ∏ i : Fin d, rkhsSingVal H μ hmem (γ i)) :=
  ⟨rkhsSingVal H μ hmem 0 ^ d, by
    rintro _ ⟨γ, rfl⟩
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ rkhsSingVal_nonneg _) fun i _ ↦
      rkhsSingVal_antitone (Nat.zero_le _)).trans_eq (by simp)⟩

/-- Exact characterization of the singular values of `rkhsToLpCLM` on `RKHS.FinTensorProdSpace`
as the decreasing rearrangement of all `d`-fold products `∏ i, rkhsSingVal H μ hmem (α i)`. -/
theorem rkhsSingVal_finTensorProdSpace (d : ℕ) {D H : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [SigmaFinite μ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)
    (htrace : rkhsFiniteTrace H μ)
    (hmem_d : ∀ f : RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H),
      MemLp (f : (Fin d → D) → ℂ) 2 (Measure.pi fun _ : Fin d ↦ μ)) (n : ℕ) :
    rkhsSingVal
        (RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H))
        (Measure.pi fun _ : Fin d ↦ μ) hmem_d n =
      TauCeti.decreasingRearrangement
        (fun α : Fin d → ℕ ↦ ∏ i : Fin d, rkhsSingVal H μ hmem (α i)) n := by
  classical
  let hcomp := isCompactOperator_of_rkhsFiniteTrace hmem htrace; let T := rkhsToLpCLM H μ hmem
  let I := {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}
  let v : I → H := fun k ↦ rkhsRightSingVec H μ hmem hcomp k.1; let K := T.ker
  have : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  obtain ⟨κ, u, _⟩ := exists_hilbertBasis ℂ K
  let e_vec : I ⊕ κ → H := Sum.elim v (fun c ↦ (u c : H))
  have he_orth : Orthonormal ℂ e_vec := by
    rw [orthonormal_iff_ite]; rintro (i | a) (j | b)
    · simpa [e_vec] using orthonormal_iff_ite.mp (orthonormal_rkhsRightSingVec hcomp) i j
    · rw [ite_eq_right (by simp), ← inner_conj_symm]
      dsimp only [e_vec, Sum.elim_inl, Sum.elim_inr, v]
      rw [(rkhsRightSingVec_mem_orthogonal_ker hcomp i.2) _ (u b).2, map_zero]
    · rw [ite_eq_right (by simp)]; exact (rkhsRightSingVec_mem_orthogonal_ker hcomp j.2) _ (u a).2
    · simpa [e_vec, Submodule.coe_inner] using orthonormal_iff_ite.mp u.orthonormal a b
  have he_bot : (Submodule.span ℂ (Set.range e_vec))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro g hg; rw [Submodule.mem_orthogonal] at hg
    have hg_K : g ∈ K := by
      have hsub : Submodule.span ℂ (Set.range v) ≤ (innerSL ℂ g).ker := by
        refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩; change ⟪g, v k⟫_ℂ = 0
        rw [← inner_conj_symm, hg (v k) (Submodule.subset_span ⟨Sum.inl k, rfl⟩), map_zero]
      have htc := (Submodule.span ℂ (Set.range v)).topologicalClosure_minimal
        hsub (innerSL ℂ g).isClosed_ker
      rw [topologicalClosure_span_rkhsRightSingVec hcomp] at htc
      exact K.orthogonal_orthogonal ▸ fun x hx ↦ by
        have hx0 : ⟪g, x⟫_ℂ = 0 := htc hx; rw [← inner_conj_symm, hx0, map_zero]
    have hgu : ∀ a : κ, ⟪u a, ⟨g, hg_K⟩⟫_ℂ = 0 := fun a ↦
      hg (u a : H) (Submodule.subset_span ⟨Sum.inr a, rfl⟩)
    have hg0 : (⟨g, hg_K⟩ : K) = 0 := u.repr.injective (by
      rw [map_zero]; exact lp.ext <| funext fun a ↦ by
        rw [u.repr_apply_apply, hgu a, lp.coeFn_zero, Pi.zero_apply])
    exact congrArg Subtype.val hg0
  let e : HilbertBasis (I ⊕ κ) ℂ H := HilbertBasis.mkOfOrthogonalEqBot he_orth he_bot
  have he_apply (p : I ⊕ κ) : e p = e_vec p := by
    rw [show e = _ from rfl, HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hT_inr (c : κ) : T (e (Sum.inr c)) = 0 := by rw [he_apply]; exact (u c).2
  have hTe_inner : Pairwise fun p q : I ⊕ κ ↦ ⟪T (e p), T (e q)⟫_ℂ = 0 := by
    rintro (i | a) (j | b) hpq
    · rw [he_apply, he_apply]; dsimp only [e_vec, Sum.elim_inl]
      rw [rkhsToLpCLM_rightSingVec hcomp i.2, rkhsToLpCLM_rightSingVec hcomp j.2,
        inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp (orthonormal_rkhsToLpCLM_leftSingVec hcomp) i j,
        ite_eq_right (fun h ↦ hpq (congrArg Sum.inl h)), mul_zero, mul_zero]
    · rw [hT_inr b, inner_zero_right]
    all_goals rw [hT_inr a, inner_zero_left]
  have hTe_norm (p : I ⊕ κ) :
      ‖T (e p)‖ = match p with | Sum.inl i => rkhsSingVal H μ hmem i.1 | Sum.inr _ => 0 := by
    rcases p with i | a
    · rw [he_apply]; dsimp only [e_vec, Sum.elim_inl]
      rw [rkhsToLpCLM_rightSingVec hcomp i.2, norm_smul,
        (orthonormal_rkhsToLpCLM_leftSingVec hcomp).norm_eq_one i, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (rkhsSingVal_nonneg i.1)]
    · rw [hT_inr a, norm_zero]
  let B := finTensorHilbertBasis (d := d) (D := D) e
  let T_d := rkhsToLpCLM _ (Measure.pi fun _ : Fin d ↦ μ) hmem_d
  have hTd_inner : Pairwise fun α β : Fin d → I ⊕ κ ↦ ⟪T_d (B α), T_d (B β)⟫_ℂ = 0 := by
    intro α β hαβ; rw [finTensorHilbertBasis_apply, finTensorHilbertBasis_apply,
      inner_rkhsToLpCLM_finPureTensor d hmem hmem_d]
    obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ β i := by by_contra! hall; exact hαβ (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hTe_inner hi₀)
  have hTd_norm (α : Fin d → I ⊕ κ) : ‖T_d (B α)‖ = ∏ i : Fin d, ‖T (e (α i))‖ := by
    have hsq : ‖T_d (B α)‖ ^ 2 = (∏ i : Fin d, ‖T (e (α i))‖) ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (T_d (B α)), finTensorHilbertBasis_apply,
        inner_rkhsToLpCLM_finPureTensor d hmem hmem_d]
      have hp : (∏ i : Fin d, ⟪T (e (α i)), T (e (α i))⟫_ℂ) =
          (((∏ i : Fin d, ‖T (e (α i))‖) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, Complex.ofReal_prod, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hp, RCLike.re_to_complex, Complex.ofReal_re]
    exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).mp hsq
  rw [rkhsSingVal_def, B.singularValue_eq_decreasingRearrangement hTd_inner n]; simp_rw [hTd_norm]
  let φ₁ : (Fin d → I) → (Fin d → I ⊕ κ) := fun γ i ↦ Sum.inl (γ i)
  let φ₂ : (Fin d → I) → (Fin d → ℕ) := fun γ i ↦ (γ i).1
  have hφ₁_inj : Function.Injective φ₁ := fun _ _ h ↦ funext fun i ↦ Sum.inl.inj (congrFun h i)
  have hφ₂_inj : Function.Injective φ₂ := fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)
  have hbdd₁ : BddAbove (Set.range fun α : Fin d → I ⊕ κ ↦ ∏ i : Fin d, ‖T (e (α i))‖) :=
    ⟨‖T‖ ^ d, by
      rintro _ ⟨α, rfl⟩
      exact (Finset.prod_le_prod₀ (g := fun _ : Fin d ↦ ‖T‖) (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        by simpa [e.orthonormal.norm_eq_one (α i)] using T.le_opNorm (e (α i))).trans_eq
        (by simp)⟩
  have hS₁ : ∀ α : Fin d → I ⊕ κ,
      0 < ∏ i : Fin d, ‖T (e (α i))‖ → α ∈ Set.range φ₁ := fun α hpos ↦ by
    have hall : ∀ i, ∃ k : I, α i = Sum.inl k := fun i ↦ by
      rcases hα : α i with k | a
      · exact ⟨k, rfl⟩
      · exact absurd (Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [hTe_norm (α i), hα])) hpos.ne'
    choose γ hγ using hall; exact ⟨γ, funext fun i ↦ (hγ i).symm⟩
  have hS₂ : ∀ γ : Fin d → ℕ,
      0 < ∏ i : Fin d, rkhsSingVal H μ hmem (γ i) → γ ∈ Set.range φ₂ := fun γ hpos ↦ by
    have hall : ∀ i, (γ i : ℕ∞) < rkhsEffRank H μ hmem := fun i ↦ by
      rw [lt_rkhsEffRank_iff]; by_contra! hle
      exact hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i)
        (le_antisymm hle (rkhsSingVal_nonneg _)))
    exact ⟨fun i ↦ ⟨γ i, hall i⟩, rfl⟩
  rw [← TauCeti.decreasingRearrangement_comp_subtypeVal hS₁ n,
    ← TauCeti.decreasingRearrangement_comp_subtypeVal hS₂ n,
    ← decreasingRearrangement_comp_equiv _ (Equiv.ofInjective φ₁ hφ₁_inj) n,
    ← decreasingRearrangement_comp_equiv _ (Equiv.ofInjective φ₂ hφ₂_inj) n]
  congr 1; ext γ; exact Finset.prod_congr rfl fun i _ ↦ by simp [φ₁, φ₂, hTe_norm]

/-- Upper monotonicity bound for tensor-product singular values. -/
theorem rkhsSingVal_finTensorProdSpace_le (d : ℕ) {D H : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [SigmaFinite μ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)
    (htrace : rkhsFiniteTrace H μ)
    (hmem_d : ∀ f : RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H),
      MemLp (f : (Fin d → D) → ℂ) 2 (Measure.pi fun _ : Fin d ↦ μ)) {g : ℕ → ℝ}
    (hg_bdd : BddAbove (Set.range g)) (hle : ∀ k, rkhsSingVal H μ hmem k ≤ g k) (n : ℕ) :
    rkhsSingVal
        (RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H))
        (Measure.pi fun _ : Fin d ↦ μ) hmem_d n ≤
      TauCeti.decreasingRearrangement (fun α : Fin d → ℕ ↦ ∏ i : Fin d, g (α i)) n := by
  rw [rkhsSingVal_finTensorProdSpace d hmem htrace hmem_d n]; obtain ⟨M, hM⟩ := hg_bdd
  have hbdd : BddAbove (Set.range fun α : Fin d → ℕ ↦ ∏ i : Fin d, g (α i)) :=
    ⟨M ^ d, by
      rintro _ ⟨α, rfl⟩
      exact (Finset.prod_le_prod₀ (fun i _ ↦ (rkhsSingVal_nonneg _).trans (hle (α i)))
        fun i _ ↦ hM ⟨α i, rfl⟩).trans_eq (by simp)⟩
  exact decreasingRearrangement_mono hbdd (fun α ↦
    Finset.prod_le_prod₀ (fun _ _ ↦ rkhsSingVal_nonneg _) fun i _ ↦ hle (α i)) n

/-- Lower monotonicity bound for tensor-product singular values. -/
theorem le_rkhsSingVal_finTensorProdSpace (d : ℕ) {D H : Type*} {mD : MeasurableSpace D}
    {μ : Measure D} [SigmaFinite μ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)
    (htrace : rkhsFiniteTrace H μ)
    (hmem_d : ∀ f : RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H),
      MemLp (f : (Fin d → D) → ℂ) 2 (Measure.pi fun _ : Fin d ↦ μ)) {h : ℕ → ℝ}
    (hh_nonneg : ∀ k, 0 ≤ h k) (hle : ∀ k, h k ≤ rkhsSingVal H μ hmem k) (n : ℕ) :
    TauCeti.decreasingRearrangement (fun α : Fin d → ℕ ↦ ∏ i : Fin d, h (α i)) n ≤
      rkhsSingVal
        (RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H))
        (Measure.pi fun _ : Fin d ↦ μ) hmem_d n := by
  rw [rkhsSingVal_finTensorProdSpace d hmem htrace hmem_d n]
  exact decreasingRearrangement_mono (bddAbove_prod_rkhsSingVal d hmem) (fun α ↦
    Finset.prod_le_prod₀ (fun i _ ↦ hh_nonneg (α i)) fun i _ ↦ hle (α i)) n

end TensorSVD

/-! ### 3. Hyperbolic-Cross Counting and Polynomial-Logarithmic Width Asymptotics -/

section HyperbolicCross

/-- The hyperbolic-cross index set `{α : Fin d → ℕ | ∏ i, (α i + 1) ≤ T}`. -/
@[expose]
def hcSet (d : ℕ) (T : ℝ) : Set (Fin d → ℕ) :=
  {α | ∏ i : Fin d, ((α i : ℝ) + 1) ≤ T}

theorem hcSet_def (d : ℕ) (T : ℝ) : hcSet d T = {α | ∏ i : Fin d, ((α i : ℝ) + 1) ≤ T} := rfl

@[simp]
theorem mem_hcSet_iff (d : ℕ) (T : ℝ) (α : Fin d → ℕ) :
    α ∈ hcSet d T ↔ ∏ i : Fin d, ((α i : ℝ) + 1) ≤ T := Iff.rfl

/-- Every hyperbolic-cross index set `hcSet d T` is finite. -/
theorem finite_hcSet (d : ℕ) (T : ℝ) : (hcSet d T).Finite := by
  let N := ⌊max T 0⌋₊ + 1
  refine (Set.Finite.pi (fun _ : Fin d ↦ Set.finite_Iio N)).subset fun α hα i _ ↦ ?_
  have hprod_ge : 1 ≤ ∏ j ∈ Finset.univ.erase i, ((α j : ℝ) + 1) :=
    Finset.one_le_prod₀ fun j _ ↦ by linarith [Nat.cast_nonneg (α j) (α := ℝ)]
  have hm := Finset.mul_prod_erase Finset.univ (fun j ↦ ((α j : ℝ) + 1)) (Finset.mem_univ i)
  have hle : ((α i : ℝ) + 1) ≤ T :=
    ((le_mul_of_one_le_right (by positivity) hprod_ge).trans_eq hm).trans
      ((mem_hcSet_iff d T α).mp hα)
  exact Set.mem_Iio.mpr <| by
    exact_mod_cast (by linarith [le_max_left T 0,
      (by push_cast; exact Nat.lt_floor_add_one (max T 0) :
        max T 0 < ((⌊max T 0⌋₊ + 1 : ℕ) : ℝ))] : (α i : ℝ) < N)

/-- Cardinality of the hyperbolic-cross set `hcSet d T`. -/
@[expose]
noncomputable def hcCount (d : ℕ) (T : ℝ) : ℕ := (hcSet d T).ncard

theorem hcCount_def (d : ℕ) (T : ℝ) : hcCount d T = (hcSet d T).ncard := rfl

private lemma hcCount_one_eq {T : ℝ} (hT : 1 ≤ T) : hcCount 1 T = ⌊T⌋₊ := by
  have heq : hcSet 1 T = (fun m : ℕ ↦ (fun _ : Fin 1 ↦ m - 1)) '' Set.Icc 1 ⌊T⌋₊ := by
    ext α; simp only [mem_hcSet_iff, Fin.prod_univ_one, Set.mem_image, Set.mem_Icc]; constructor
    · intro hα; refine ⟨α 0 + 1, ⟨by omega, Nat.le_floor (by push_cast; exact hα)⟩,
        funext fun i ↦ by rw [Fin.eq_zero i]; omega⟩
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      have hsub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm1]; push_cast; ring
      simpa [hsub] using (Nat.le_floor_iff (by linarith)).mp hm2
  have hinj : Set.InjOn (fun m : ℕ ↦ (fun _ : Fin 1 ↦ m - 1)) (Set.Icc 1 ⌊T⌋₊) := by
    rintro a ⟨ha1, _⟩ b ⟨hb1, _⟩ hab
    have h0 : a - 1 = b - 1 := congrFun hab 0; omega
  rw [hcCount_def, heq, hinj.ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

private lemma hcCount_succ_eq (d : ℕ) {T : ℝ} (_hT : 1 ≤ T) :
    hcCount (d + 1) T = ∑ j ∈ Finset.Icc 1 ⌊T⌋₊, hcCount d (T / (j : ℝ)) := by
  classical
  have hfin_eq : (finite_hcSet (d + 1) T).toFinset =
      (Finset.Icc 1 ⌊T⌋₊).biUnion fun j ↦
        (finite_hcSet d (T / (j : ℝ))).toFinset.image (Fin.cons (α := fun _ ↦ ℕ) (j - 1)) := by
    ext α; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_Icc, mem_hcSet_iff, Fin.prod_univ_succ]; constructor
    · intro hα
      have h0_le : ((α 0 : ℝ) + 1) ≤ T := le_trans (le_mul_of_one_le_right (by positivity)
        (Finset.one_le_prod₀ fun i _ ↦ by linarith [Nat.cast_nonneg (α i.succ) (α := ℝ)])) hα
      refine ⟨α 0 + 1, ⟨by omega, Nat.le_floor (by push_cast; exact h0_le)⟩,
        fun i ↦ α i.succ, ?_, ?_⟩
      · rw [le_div_iff₀ (by positivity), mul_comm]; push_cast; exact hα
      · ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; simp
    · rintro ⟨j, ⟨hj1, _⟩, β, hβ, rfl⟩
      have hsub : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by rw [Nat.cast_sub hj1]; push_cast; ring
      simp only [Fin.cons_zero, Fin.cons_succ, hsub]
      exact (le_div_iff₀' (by exact_mod_cast Nat.succ_le_iff.mp hj1)).mp hβ
  have hdisj : Set.Pairwise (↑(Finset.Icc 1 ⌊T⌋₊) : Set ℕ) fun i j ↦
      Disjoint
        ((finite_hcSet d (T / i)).toFinset.image (Fin.cons (α := fun _ ↦ ℕ) (i - 1)))
        ((finite_hcSet d (T / j)).toFinset.image (Fin.cons (α := fun _ ↦ ℕ) (j - 1))) := by
    intro i hi j hj hij; rw [Finset.disjoint_left]; rintro _ h₁ h₂
    obtain ⟨β₁, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨β₂, _, heq⟩ := Finset.mem_image.mp h₂
    have h0 := congrArg (· 0) heq; simp only [Fin.cons_zero] at h0
    rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩; rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩; omega
  rw [hcCount_def, Set.ncard_eq_toFinset_card _ (finite_hcSet (d + 1) T), hfin_eq,
    Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinj : Function.Injective (Fin.cons (α := fun _ ↦ ℕ) (j - 1) : (Fin d → ℕ) → _) :=
    fun _ _ heq ↦ funext fun i ↦ by simpa using congrArg (· i.succ) heq
  rw [Finset.card_image_of_injective _ hinj,
    ← Set.ncard_eq_toFinset_card _ (finite_hcSet d (T / j)), hcCount_def]

private lemma sum_Icc_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹ ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]; have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hlog := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ))
    rw [Real.log_div (by positivity) hk_pos.ne'] at hlog
    have hlhs : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp; ring
    linarith

private lemma log_add_one_le_sum_Icc_inv (M : ℕ) :
    Real.log ((M : ℝ) + 1) ≤ ∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹ := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]; have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1))
    rw [Real.log_div (by positivity) hk1_pos.ne'] at hlog
    have hdiv : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) - 1 = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp; ring
    push_cast at ih hlog hdiv ⊢; linarith

/-- Hyperbolic-cross upper bound (`d ≥ 1`, `T ≥ 1`):
`hcCount d T ≤ T * (1 + log T) ^ (d - 1)`. -/
theorem hcCount_le {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 1 ≤ T) :
    ((hcCount d T : ℕ) : ℝ) ≤ T * (1 + Real.log T) ^ (d - 1) := by
  revert T; induction d, hd using Nat.le_induction with
  | base => intro T hT; rw [hcCount_one_eq hT]; simpa using Nat.floor_le (by linarith : 0 ≤ T)
  | succ k hk ih =>
    intro T hT; rw [hcCount_succ_eq k hT, Nat.cast_sum]
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT
    have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 ⌊T⌋₊) :
        ((hcCount k (T / (j : ℝ)) : ℕ) : ℝ) ≤ (T / (j : ℝ)) * (1 + Real.log T) ^ (k - 1) := by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
      have hTj : 1 ≤ T / (j : ℝ) :=
        (one_le_div hj_pos).mpr ((Nat.le_floor_iff (by linarith)).mp hj2)
      have hTj_le : T / (j : ℝ) ≤ T := div_le_self (by linarith) (by exact_mod_cast hj1)
      have hlog_le : 1 + Real.log (T / (j : ℝ)) ≤ 1 + Real.log T := by gcongr
      exact (ih hTj).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [Real.log_nonneg hTj]) hlog_le (k - 1)) (by positivity))
    have hfl1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using hT)
    have hs1 : ∑ j ∈ Finset.Icc 1 ⌊T⌋₊, ((hcCount k (T / (j : ℝ)) : ℕ) : ℝ) ≤
        T * (1 + Real.log T) ^ (k - 1) * ∑ j ∈ Finset.Icc 1 ⌊T⌋₊, (j : ℝ)⁻¹ :=
      (Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring)
    have hs2 : 1 + Real.log (⌊T⌋₊ : ℝ) ≤ 1 + Real.log T := add_le_add_right
      (Real.log_le_log (by exact_mod_cast Nat.succ_le_iff.mp hfl1) (Nat.floor_le (by linarith))) 1
    exact (hs1.trans (mul_le_mul_of_nonneg_left
      ((sum_Icc_inv_le_one_add_log hfl1).trans hs2) (by positivity))).trans_eq (by
      rw [show (k + 1) - 1 = (k - 1) + 1 by omega, pow_succ]; ring)

private lemma log_sqrt_eq {x : ℝ} (hx : 0 < x) :
    Real.log (Real.sqrt x) = (1 / 2 : ℝ) * Real.log x := by
  have h2 : Real.log (Real.sqrt x) + Real.log (Real.sqrt x) = Real.log x := by
    rw [← Real.log_mul (Real.sqrt_pos.mpr hx).ne' (Real.sqrt_pos.mpr hx).ne',
      Real.mul_self_sqrt hx.le]
  linarith

/-- Hyperbolic-cross lower bound (`d ≥ 1`):
`∃ c_d > 0, T_d ≥ 1` with `c_d * T * (log T) ^ (d - 1) ≤ hcCount d T` for all `T ≥ T_d`. -/
theorem le_hcCount {d : ℕ} (hd : 1 ≤ d) :
    ∃ (c_d T_d : ℝ), 0 < c_d ∧ 1 ≤ T_d ∧
      ∀ T ≥ T_d, c_d * T * (Real.log T) ^ (d - 1) ≤ ((hcCount d T : ℕ) : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨1 / 2, 1, by norm_num, le_rfl, fun T hT ↦ ?_⟩
    rw [hcCount_one_eq hT, Nat.sub_self, pow_zero, mul_one]
    have h1 : 1 ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_cast)
    linarith [Nat.lt_floor_add_one T]
  | succ k hk ih =>
    obtain ⟨c_k, T_k, hc_pos, hTk1, ih_bound⟩ := ih
    refine ⟨c_k * (1 / 2 : ℝ) ^ k, max (T_k ^ 2) 4, by positivity,
      le_trans (by norm_num) (le_max_right _ _), fun T hT ↦ ?_⟩
    have hT4 : 4 ≤ T := (le_max_right _ _).trans hT; have hT1 : 1 ≤ T := by linarith
    have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_ge_Tk : T_k ≤ Real.sqrt T := by
      conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ T_k)]
      exact Real.sqrt_le_sqrt ((le_max_left _ _).trans hT)
    have hsqrt_le_T : Real.sqrt T ≤ T := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
    have hsum_inv : (1 / 2 : ℝ) * Real.log T ≤ ∑ j ∈ Finset.Icc 1 ⌊Real.sqrt T⌋₊, (j : ℝ)⁻¹ :=
      ((Real.log_le_log hsqrt_pos (Nat.lt_floor_add_one _).le).trans
        (log_add_one_le_sum_Icc_inv _)).trans_eq' (log_sqrt_eq (by linarith))
    have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 ⌊Real.sqrt T⌋₊) :
        c_k * (1 / 2 : ℝ) ^ (k - 1) * (T / (j : ℝ)) * (Real.log T) ^ (k - 1) ≤
          ((hcCount k (T / (j : ℝ)) : ℕ) : ℝ) := by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
      have hTj_ge_sqrt : Real.sqrt T ≤ T / (j : ℝ) := (le_div_iff₀ hj_pos).mpr <|
        (mul_le_mul_of_nonneg_left ((Nat.le_floor_iff hsqrt_pos.le).mp hj2) hsqrt_pos.le).trans_eq
          (Real.mul_self_sqrt (by linarith))
      have hlog_ge : (1 / 2 : ℝ) * Real.log T ≤ Real.log (T / (j : ℝ)) := by
        rw [← log_sqrt_eq (by linarith)]; exact Real.log_le_log hsqrt_pos hTj_ge_sqrt
      have heq : c_k * (1 / 2 : ℝ) ^ (k - 1) * (T / (j : ℝ)) * (Real.log T) ^ (k - 1) =
          c_k * (T / (j : ℝ)) * ((1 / 2 : ℝ) * Real.log T) ^ (k - 1) := by rw [mul_pow]; ring
      exact heq ▸ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog_ge (k - 1))
        (by positivity)).trans (ih_bound _ (hsqrt_ge_Tk.trans hTj_ge_sqrt))
    rw [hcCount_succ_eq k hT1, Nat.cast_sum]
    have hhalf_pow : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2) := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hprod_eq : (c_k * (1 / 2 : ℝ) ^ k) * T * (Real.log T) ^ ((k + 1) - 1) =
        c_k * (1 / 2 : ℝ) ^ (k - 1) * T * (Real.log T) ^ (k - 1) *
          ((1 / 2 : ℝ) * Real.log T) := by
      rw [hhalf_pow, show (k + 1) - 1 = (k - 1) + 1 by omega, pow_succ]; ring
    have hsum_eq : (c_k * (1 / 2 : ℝ) ^ (k - 1) * T * (Real.log T) ^ (k - 1)) *
          ∑ j ∈ Finset.Icc 1 ⌊Real.sqrt T⌋₊, (j : ℝ)⁻¹ = ∑ j ∈ Finset.Icc 1 ⌊Real.sqrt T⌋₊,
        c_k * (1 / 2 : ℝ) ^ (k - 1) * (T / (j : ℝ)) * (Real.log T) ^ (k - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact (hprod_eq ▸ (mul_le_mul_of_nonneg_left hsum_inv (by positivity)).trans_eq hsum_eq).trans
      ((Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.floor_mono hsqrt_le_T)) fun _ _ _ ↦ Nat.cast_nonneg _))

private lemma prod_add_one_rpow_neg {d : ℕ} {α : ℝ} (γ : Fin d → ℕ) :
    (∏ i : Fin d, ((γ i : ℝ) + 1) ^ (-α)) = (∏ i : Fin d, ((γ i : ℝ) + 1)) ^ (-α) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ih (fun i ↦ γ i.succ),
      ← Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)]

private lemma bddAbove_prod_inv_pow (d : ℕ) {α : ℝ} (hα : 0 < α) :
    BddAbove (Set.range fun γ : Fin d → ℕ ↦ ∏ i : Fin d, ((γ i : ℝ) + 1) ^ (-α)) :=
  ⟨1, by
    rintro _ ⟨γ, rfl⟩; exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun i _ ↦
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (γ i) (α := ℝ)])
        (by linarith)⟩

private lemma one_le_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  exact h4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma exists_nat_log_pow_le_mul_sqrt (d : ℕ) (hd : 1 ≤ d) {B : ℝ} (hB : 0 < B) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (Real.log (n : ℝ)) ^ (d - 1) ≤ B * Real.sqrt (n : ℝ) := by
  have hd_pos : (0 : ℝ) < 4 * (d : ℝ) := by positivity
  let C : ℝ := (4 * (d : ℝ)) ^ (d - 1)
  refine ⟨max 4 (⌈(C / B) ^ 4⌉₊ + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_le : Real.log (n : ℝ) ≤ (4 * (d : ℝ)) * (n : ℝ) ^ (1 / (4 * (d : ℝ))) := by
    have hr_pos : 0 < (n : ℝ) ^ (1 / (4 * (d : ℝ))) := Real.rpow_pos_of_pos hn_pos _
    rw [show Real.log (n : ℝ) = (4 * (d : ℝ)) * Real.log ((n : ℝ) ^ (1 / (4 * (d : ℝ)))) by
      rw [Real.log_rpow hn_pos]; field_simp]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hr_pos).trans (by linarith))
      hd_pos.le
  have hpow_le : (Real.log (n : ℝ)) ^ (d - 1) ≤ C * ((n : ℝ) ^ (1 / (4 * (d : ℝ)))) ^ (d - 1) := by
    simpa only [C, mul_pow] using pow_le_pow_left₀ (Real.log_nonneg hn1) hlog_le (d - 1)
  have hexp : ((n : ℝ) ^ (1 / (4 * (d : ℝ)))) ^ (d - 1) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hn1 <|
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le d 1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ))
        (by positivity)).trans_eq (by field_simp)
  have hq : C / B ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hn_pow : (C / B) ^ 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_add_right _ 1).trans ((le_max_right _ _).trans hn))
    have hq_eq : C / B = ((C / B) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (C / B) 4, ← Real.rpow_mul (by positivity)]; norm_num
    exact hq_eq.le.trans (Real.rpow_le_rpow (by positivity) hn_pow (by norm_num))
  have hCB' : C ≤ B * (n : ℝ) ^ (1 / 4 : ℝ) := by simpa [mul_comm] using (div_le_iff₀ hB).mp hq
  have hCB : C * (n : ℝ) ^ (1 / 4 : ℝ) ≤ B * Real.sqrt (n : ℝ) := by
    rw [show Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num]
    exact (mul_le_mul_of_nonneg_right hCB' (by positivity)).trans_eq (by ring)
  exact hpow_le.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans hCB)

/-- Asymptotic upper bound for the decreasing rearrangement of `∏ i, (γ i + 1) ^ (-α)`. -/
theorem decreasingRearrangement_prod_inv_pow_le {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ (C_d : ℝ) (N₀ : ℕ), 0 < C_d ∧ ∀ n : ℕ, N₀ ≤ n →
      TauCeti.decreasingRearrangement
          (fun γ : Fin d → ℕ ↦ ∏ i : Fin d, ((γ i : ℝ) + 1) ^ (-α)) n ≤
        C_d * (n : ℝ) ^ (-α) * (Real.log (n : ℝ)) ^ (α * ((d - 1 : ℕ) : ℝ)) := by
  let B : ℝ := 1 / (2 : ℝ) ^ (d - 1)
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_nat_log_pow_le_mul_sqrt d hd (by positivity : 0 < B)
  refine ⟨(2 : ℝ) ^ (α * ((d - 1 : ℕ) : ℝ)), N₀, by positivity, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := hN₀_ge.trans hn; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le hn4
  have hpow_le : (2 * Real.log (n : ℝ)) ^ (d - 1) ≤ Real.sqrt (n : ℝ) := by
    rw [mul_pow, ← le_div_iff₀' (by positivity : (0 : ℝ) < 2 ^ (d - 1)), div_eq_mul_inv, mul_comm]
    simpa [B, one_div] using hN₀ n hn
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨hn_pos.le, by
    nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]⟩
  let D : ℝ := (2 * Real.log (n : ℝ)) ^ (d - 1); have hD_ge : 1 ≤ D := one_le_pow₀ (by linarith)
  let T : ℝ := (n : ℝ) / D
  have hT_ge : 1 ≤ T := (one_le_div (by positivity)).mpr (hpow_le.trans hsqrt_le)
  have hhc_le : hcCount d T ≤ n := by
    have hlogT : 1 + Real.log T ≤ 2 * Real.log (n : ℝ) := by
      linarith [Real.log_le_log (by linarith) (div_le_self hn_pos.le hD_ge)]
    have hle : ((hcCount d T : ℕ) : ℝ) ≤ (n : ℝ) :=
      ((hcCount_le hd hT_ge).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [Real.log_nonneg hT_ge]) hlogT (d - 1))
        (by linarith))).trans_eq (by dsimp [T, D]; field_simp)
    exact_mod_cast hle
  let s : Finset (Fin d → ℕ) := (finite_hcSet d T).toFinset
  have hs_card : s.card ≤ n := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_hcSet d T), ← hcCount_def]; exact hhc_le
  have hr_le : ∀ γ ∉ s, ∏ i : Fin d, ((γ i : ℝ) + 1) ^ (-α) ≤ T ^ (-α) := fun γ hγ ↦ by
    rw [prod_add_one_rpow_neg]
    exact Real.rpow_le_rpow_of_nonpos (by linarith)
      (lt_of_not_ge (by simpa [s, Set.Finite.mem_toFinset] using hγ)).le (by linarith)
  refine (TauCeti.decreasingRearrangement_le_of_card_le
    (Real.rpow_nonneg (by linarith) _) hs_card hr_le).trans_eq ?_
  dsimp only [T, D]
  rw [Real.rpow_neg (by positivity), Real.div_rpow hn_pos.le (by positivity), inv_div,
    div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast (2 * Real.log (n : ℝ)),
    ← Real.rpow_mul (by linarith), Real.mul_rpow (by norm_num) (by linarith), mul_comm _ α]
  ring

/-- Asymptotic lower bound for the decreasing rearrangement of `∏ i, (γ i + 1) ^ (-α)`. -/
theorem le_decreasingRearrangement_prod_inv_pow {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ (c_d : ℝ) (N₀ : ℕ), 0 < c_d ∧ ∀ n : ℕ, N₀ ≤ n →
      c_d * (n : ℝ) ^ (-α) * (Real.log (n : ℝ)) ^ (α * ((d - 1 : ℕ) : ℝ)) ≤
        TauCeti.decreasingRearrangement
          (fun γ : Fin d → ℕ ↦ ∏ i : Fin d, ((γ i : ℝ) + 1) ^ (-α)) n := by
  obtain ⟨c_hc, T_d, hc_pos, hTd1, hhc_lb⟩ := le_hcCount hd
  let A : ℝ := (2 : ℝ) ^ d / c_hc; have hA_pos : 0 < A := by positivity
  obtain ⟨N₁, hN₁_ge, hN₁⟩ := exists_nat_log_pow_le_mul_sqrt d hd hA_pos
  refine ⟨A ^ (-α), max N₁ (⌈T_d ^ 2⌉₊ + 1), Real.rpow_pos_of_pos hA_pos _, fun n hn ↦ ?_⟩
  have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans hn; have hn4 : 4 ≤ n := hN₁_ge.trans hn_N₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le hn4
  have hTd_le_sqrt : T_d ≤ Real.sqrt (n : ℝ) := by
    conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ T_d)]
    exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_add_right _ 1).trans ((le_max_right _ _).trans hn)))
  let D : ℝ := (Real.log (n : ℝ)) ^ (d - 1); have hD_pos : 0 < D := pow_pos (by linarith) _
  let T : ℝ := A * (n : ℝ) / D
  have hT_ge_sqrt : Real.sqrt (n : ℝ) ≤ T := (le_div_iff₀ hD_pos).mpr <|
    (mul_le_mul_of_nonneg_left (hN₁ n hn_N₁) hsqrt_pos.le).trans_eq
      (by rw [mul_left_comm, Real.mul_self_sqrt hn_pos.le])
  have hhc_ge : n + 1 ≤ hcCount d T := by
    have hc_prod : c_hc * A * (1 / 2 : ℝ) ^ (d - 1) = 2 := by
      dsimp [A]; rw [mul_div_cancel₀ _ hc_pos.ne',
        show (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 by rw [← pow_succ, show d - 1 + 1 = d by omega],
        mul_right_comm, ← mul_pow]; norm_num
    have hlogT_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log T := by
      rw [← log_sqrt_eq hn_pos]; exact Real.log_le_log hsqrt_pos hT_ge_sqrt
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ c_hc * T * ((1 / 2 : ℝ) * Real.log (n : ℝ)) ^ (d - 1) := by
      have hlhs : ((n + 1 : ℕ) : ℝ) ≤ (c_hc * A * (1 / 2 : ℝ) ^ (d - 1)) * (n : ℝ) := by
        rw [hc_prod]; push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]
      exact hlhs.trans_eq (by dsimp [T, D]; rw [mul_pow]; field_simp [hD_pos.ne'])
    exact_mod_cast h1.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hlogT_ge (d - 1)) (by positivity)).trans
      (hhc_lb T (hTd_le_sqrt.trans hT_ge_sqrt)))
  have hcard_ge : n + 1 ≤ (finite_hcSet d T).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_hcSet d T), ← hcCount_def]; exact hhc_ge
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard_ge
  have hle_rearr : T ^ (-α) ≤ TauCeti.decreasingRearrangement
      (fun γ : Fin d → ℕ ↦ ∏ i : Fin d, ((γ i : ℝ) + 1) ^ (-α)) n := by
    refine TauCeti.le_decreasingRearrangement (bddAbove_prod_inv_pow d hα) hs_card fun γ hγ ↦ ?_
    rw [prod_add_one_rpow_neg]
    exact Real.rpow_le_rpow_of_nonpos (Finset.prod_pos fun _ _ ↦ by positivity)
      ((mem_hcSet_iff d T γ).mp ((finite_hcSet d T).mem_toFinset.mp (hs_sub hγ))) (by linarith)
  refine le_trans (le_of_eq ?_) hle_rearr; dsimp only [T, D]
  rw [Real.div_rpow (by positivity) (pow_pos (by linarith) _).le,
    Real.mul_rpow hA_pos.le hn_pos.le, div_eq_mul_inv,
    ← Real.rpow_neg (pow_pos (by linarith) _).le, neg_neg,
    ← Real.rpow_natCast (Real.log (n : ℝ)), ← Real.rpow_mul (by linarith), mul_comm _ α]

private lemma decreasingRearrangement_const_mul_prod_inv_pow (d : ℕ) {c α : ℝ} (hc : 0 ≤ c)
    (hα : 0 < α) (n : ℕ) :
    TauCeti.decreasingRearrangement
        (fun γ : Fin d → ℕ ↦ ∏ i : Fin d, c * ((γ i : ℝ) + 1) ^ (-α)) n =
      c ^ d * TauCeti.decreasingRearrangement
        (fun γ : Fin d → ℕ ↦ ∏ i : Fin d, ((γ i : ℝ) + 1) ^ (-α)) n := by
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact decreasingRearrangement_const_mul (bddAbove_prod_inv_pow d hα) (pow_nonneg hc d) n

/-- Polynomial-logarithmic upper bound for singular values on `RKHS.FinTensorProdSpace`. -/
theorem rkhsSingVal_finTensorProdSpace_inv_pow_le {d : ℕ} (hd : 1 ≤ d) {D H : Type*}
    {mD : MeasurableSpace D} {μ : Measure D} [SigmaFinite μ] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℂ H D ℂ]
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (htrace : rkhsFiniteTrace H μ)
    (hmem_d : ∀ f : RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H),
      MemLp (f : (Fin d → D) → ℂ) 2 (Measure.pi fun _ : Fin d ↦ μ))
    {C α : ℝ} (hα : 0 < α) (h_ub : ∀ k : ℕ, rkhsSingVal H μ hmem k ≤ C * ((k : ℝ) + 1) ^ (-α)) :
    ∃ (C_d : ℝ) (N₀ : ℕ), 0 < C_d ∧ ∀ n : ℕ, N₀ ≤ n →
      rkhsSingVal
          (RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H))
          (Measure.pi fun _ : Fin d ↦ μ) hmem_d n ≤
        C_d * (n : ℝ) ^ (-α) * (Real.log (n : ℝ)) ^ (α * ((d - 1 : ℕ) : ℝ)) := by
  have hC0 : 0 ≤ C := by
    simpa using (rkhsSingVal_nonneg (H := H) (μ := μ) (hmem := hmem) 0).trans (h_ub 0)
  obtain ⟨C_d, N₀, _, hN₀⟩ := decreasingRearrangement_prod_inv_pow_le hd hα
  have hbdd_g : BddAbove (Set.range fun k : ℕ ↦ C * ((k : ℝ) + 1) ^ (-α)) :=
    ⟨C, by rintro _ ⟨k, rfl⟩; exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg k (α := ℝ)])
        (by linarith)) hC0).trans_eq (mul_one C)⟩
  refine ⟨max 1 (C ^ d * C_d), max 1 N₀, by positivity, fun n hn ↦ ?_⟩
  have h1 := rkhsSingVal_finTensorProdSpace_le d hmem htrace hmem_d hbdd_g h_ub n
  have h2 := decreasingRearrangement_const_mul_prod_inv_pow d hC0 hα n
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_max_left 1 N₀).trans hn)
  have h3 : C ^ d * TauCeti.decreasingRearrangement
      (fun γ : Fin d → ℕ ↦ ∏ i : Fin d, ((γ i : ℝ) + 1) ^ (-α)) n ≤
      (C ^ d * C_d) * (n : ℝ) ^ (-α) * (Real.log (n : ℝ)) ^ (α * ((d - 1 : ℕ) : ℝ)) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left
      (hN₀ n ((le_max_right _ _).trans hn)) (pow_nonneg hC0 d)
  exact ((h2 ▸ h1).trans h3).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

/-- Polynomial-logarithmic lower bound for singular values on `RKHS.FinTensorProdSpace`. -/
theorem le_rkhsSingVal_finTensorProdSpace_inv_pow {d : ℕ} (hd : 1 ≤ d) {D H : Type*}
    {mD : MeasurableSpace D} {μ : Measure D} [SigmaFinite μ] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℂ H D ℂ]
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (htrace : rkhsFiniteTrace H μ)
    (hmem_d : ∀ f : RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H),
      MemLp (f : (Fin d → D) → ℂ) 2 (Measure.pi fun _ : Fin d ↦ μ))
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (h_lb : ∀ k : ℕ, c * ((k : ℝ) + 1) ^ (-α) ≤ rkhsSingVal H μ hmem k) :
    ∃ (c_d : ℝ) (N₀ : ℕ), 0 < c_d ∧ ∀ n : ℕ, N₀ ≤ n →
      c_d * (n : ℝ) ^ (-α) * (Real.log (n : ℝ)) ^ (α * ((d - 1 : ℕ) : ℝ)) ≤
        rkhsSingVal
          (RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H))
          (Measure.pi fun _ : Fin d ↦ μ) hmem_d n := by
  obtain ⟨c_d, N₀, _, hN₀⟩ := le_decreasingRearrangement_prod_inv_pow hd hα
  refine ⟨c ^ d * c_d, N₀, by positivity, fun n hn ↦ ?_⟩
  have h1 := le_rkhsSingVal_finTensorProdSpace d hmem htrace hmem_d
    (fun k ↦ mul_nonneg hc.le (by positivity)) h_lb n
  have h2 := decreasingRearrangement_const_mul_prod_inv_pow d hc.le hα n
  exact ((mul_le_mul_of_nonneg_left (hN₀ n hn) (pow_nonneg hc.le d)).trans_eq'
    (by ring)).trans (h2 ▸ h1)

end HyperbolicCross

end Papers.arxiv_2204_12621
