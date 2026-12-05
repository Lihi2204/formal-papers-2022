module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.CemPartitionUnity

/-!
# Local and Global Coupled Bilinear and Spectral Weight Forms

Formalizes the positive spectral weight $\widetilde{\varkappa}_i(x, u_i) = \varkappa_i(x, u_i)
\sum_{k=1}^{N_v} |\nabla \chi_k(x)|^2$, local single-continuum diffusion and mass-exchange
bilinear forms $a_i^{(j)}, q_i^{(j)}, r_i^{(j)}$, coupled local bilinear forms $a_Q^{(j)},
r^{(j)}$ on coarse grid blocks $K_j$, global coupled spectral weight form $r$, symmetry and
gradient seminorm coercivity under reciprocal exchange, and exact coarse-grid partition additivity
$\sum_{j=1}^{N_c} a_Q^{(j)} = a_Q$ and $\sum_{j=1}^{N_c} r^{(j)} = r$ (`arXiv:2205.11294v1`,
Section 4.1) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_11294.tildeConductivity`: positive spectral weight conductivity
  $\widetilde{\varkappa}_i$.
- `Papers.arxiv_2205_11294.localDiffusionForm`,
  `Papers.arxiv_2205_11294.localSpectralWeightForm`,
  `Papers.arxiv_2205_11294.localExchangeForm`: local single-continuum bilinear forms on $K_j$.
- `Papers.arxiv_2205_11294.localCoupledWeightL2Form`,
  `Papers.arxiv_2205_11294.localCoupledWeightForm`,
  `Papers.arxiv_2205_11294.globalCoupledWeightL2Form`,
  `Papers.arxiv_2205_11294.sum_localCoupledWeightL2Form_restrict_eq_globalCoupledWeightL2Form`:
  local and global coupled spectral weight forms $r^{(j)}, r$ and partition additivity.
- `Papers.arxiv_2205_11294.localCoupledForm`,
  `Papers.arxiv_2205_11294.localCoupledForm_symm`,
  `Papers.arxiv_2205_11294.localCoupledForm_self_ge_gradNormSq`,
  `Papers.arxiv_2205_11294.sum_localCoupledForm_restrict_eq_coupledRichardsForm`: coupled local
  energy form $a_Q^{(j)}$, symmetry, gradient coercivity, and partition additivity.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Section 4.1 (, `\eqref{eq:bilinear_loc1}`, `\eqref{eq:bilinear_loc}`,
  `\eqref{bis}`, lines 845--885): local and global coupled bilinear and spectral weight forms.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Local & Global Coupled Bilinear and Spectral Weight Forms -/

section LocalAndGlobalForms

private theorem integrable_ae_weighted_inner {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : α → ℝ} (hw : AEStronglyMeasurable w μ) {C : ℝ} (hbdd : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (f g : Lp E 2 μ) : Integrable (fun x ↦ w x * ⟪f x, g x⟫_ℝ) μ :=
  (L2.integrable_inner (𝕜 := ℝ) f g).bdd_mul hw hbdd

private theorem norm_integral_ae_weighted_inner_le {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (f g : Lp E 2 μ) : ‖∫ x, w x * ⟪f x, g x⟫_ℝ ∂μ‖ ≤ C * ‖f‖ * ‖g‖ := by
  let nf : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let ng : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have hcs : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
    have hcongr : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = ⟪nf, ng⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hfx hgx
      simp [nf, ng, hfx, hgx, RCLike.inner_apply, mul_comm]
    have hnf : ‖nf‖ = ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm f (Lp.aestronglyMeasurable f)]
    have hng : ‖ng‖ = ‖g‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm g (Lp.aestronglyMeasurable g)]
    rw [hcongr, ← hnf, ← hng]; exact real_inner_le_norm nf ng
  have hint_fg : Integrable (fun x ↦ C * (‖f x‖ * ‖g x‖)) μ :=
    ((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm).const_mul C
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_fg
    (hbdd.mono fun x hx ↦ by
      dsimp only; rw [norm_mul]
      exact mul_le_mul hx (norm_inner_le_norm (f x) (g x)) (norm_nonneg _) hC)).trans ?_)
  rw [integral_const_mul]; nlinarith [hcs, hC]

private def aeWeightedInnerL2Form {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : α → ℝ) (hw : AEStronglyMeasurable w μ) (C : ℝ) (hC : 0 ≤ C) (hbdd : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun f g ↦ ∫ x, w x * ⟪f x, g x⟫_ℝ ∂μ)
      (fun f₁ f₂ g ↦ by
        rw [← integral_add (integrable_ae_weighted_inner hw hbdd f₁ g)
          (integrable_ae_weighted_inner hw hbdd f₂ g)]
        exact integral_congr_ae ((Lp.coeFn_add f₁ f₂).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.add_apply, inner_add_left, mul_add]))
      (fun c f g ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c f).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, real_inner_smul_left]; ring))
      (fun f g₁ g₂ ↦ by
        rw [← integral_add (integrable_ae_weighted_inner hw hbdd f g₁)
          (integrable_ae_weighted_inner hw hbdd f g₂)]
        exact integral_congr_ae ((Lp.coeFn_add g₁ g₂).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.add_apply, inner_add_right, mul_add]))
      (fun c f g ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c g).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, real_inner_smul_right]; ring)))
    C (fun f g ↦ norm_integral_ae_weighted_inner_le hC hbdd f g)

@[simp]
private theorem aeWeightedInnerL2Form_apply {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : α → ℝ) (hw : AEStronglyMeasurable w μ) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) (f g : Lp E 2 μ) :
    aeWeightedInnerL2Form w hw C hC hbdd f g = ∫ x, w x * ⟪f x, g x⟫_ℝ ∂μ := rfl

private def piLpCoordL {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin N) :
    PiLp 2 (fun _ : Fin N ↦ E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by rw [one_mul]; exact PiLp.norm_apply_le v i

@[simp]
private theorem piLpCoordL_apply {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin N) (v : PiLp 2 (fun _ : Fin N ↦ E)) : piLpCoordL i v = v i := rfl

private def weightedSumBilinear {ι X Y : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : ι → ℝ) (F : ι → X →L[ℝ] Y →L[ℝ] ℝ) : X →L[ℝ] Y →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun p ↦
        { toFun := fun v ↦ ∑ b : ι, w b * F b p v
          map_add' := fun v₁ v₂ ↦ (Finset.sum_congr rfl fun b _ ↦ by
            rw [map_add, mul_add]).trans Finset.sum_add_distrib
          map_smul' := fun c v ↦ (Finset.sum_congr rfl fun b _ ↦ by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm]).trans
            (Finset.mul_sum _ _ _).symm }
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun v ↦ (Finset.sum_congr rfl fun b _ ↦ by
        rw [(F b).map_add₂, mul_add]).trans Finset.sum_add_distrib
      map_smul' := fun c p ↦ LinearMap.ext fun v ↦ (Finset.sum_congr rfl fun b _ ↦ by
        simp only [(F b).map_smul₂, smul_eq_mul, RingHom.id_apply, mul_left_comm]).trans
        (Finset.mul_sum _ _ _).symm }
    (∑ b : ι, |w b| * ‖F b‖) fun p v ↦ (norm_sum_le Finset.univ _).trans <| by
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_assoc ‖F b‖ ‖p‖ ‖v‖ ▸ (F b).le_opNorm₂ p v)
        (abs_nonneg _)

@[simp]
private theorem weightedSumBilinear_apply {ι X Y : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (w : ι → ℝ) (F : ι → X →L[ℝ] Y →L[ℝ] ℝ) (p : X) (v : Y) :
    weightedSumBilinear w F p v = ∑ b : ι, w b * F b p v := rfl

private def mkDiagPiLpBilinear {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Fin N → E →L[ℝ] E →L[ℝ] ℝ) :
    PiLp 2 (fun _ : Fin N ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin N ↦ E) →L[ℝ] ℝ :=
  weightedSumBilinear (fun _ : Fin N ↦ 1) fun i ↦
    (F i).bilinearComp (piLpCoordL i) (piLpCoordL i)

@[simp]
private theorem mkDiagPiLpBilinear_apply {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Fin N → E →L[ℝ] E →L[ℝ] ℝ) (p v : PiLp 2 (fun _ : Fin N ↦ E)) :
    mkDiagPiLpBilinear F p v = ∑ i : Fin N, F i (p i) (v i) := by simp [mkDiagPiLpBilinear]

private theorem setIntegral_openBox_eq_sum_cellBox {d : ℕ} {a b : Fin d → ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (G : CartesianBoxGrid d a b)
    {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : Integrable f ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (FiniteElement.openBox a b))) :
    ∫ x in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))), f x =
      ∑ j : G.CellIndex, ∫ x in (G.cellBox j : Set (EuclideanSpace ℝ (Fin d))), f x := by
  rw [G.toOpenBlockPartition.setIntegral_eq_sum_blocks hf]
  exact Fintype.sum_equiv (Fintype.equivFin G.CellIndex).symm _ _ fun k ↦ by
    rw [G.toOpenBlockPartition_block]

variable {d N : ℕ} {a b : Fin d → ℝ}
variable {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
variable {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

/-- Spectral weight conductivity $\widetilde{\varkappa}_i(x, s) = \varkappa_i(x, s) \sum_k
|\nabla \chi_k(x)|^2$ on coarse grid `G`. -/
def tildeConductivity (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (G : CartesianBoxGrid d a b) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  κ i x s * coarseGradSumSq G x

/-- Definitional unfolding of `tildeConductivity`. -/
theorem tildeConductivity_def (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (G : CartesianBoxGrid d a b) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    tildeConductivity κ G i x s = κ i x s * coarseGradSumSq G x := by rfl

/-- Pointwise evaluation of `tildeConductivity`. -/
@[simp, grind =]
theorem tildeConductivity_apply (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (G : CartesianBoxGrid d a b) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    tildeConductivity κ G i x s = κ i x s * coarseGradSumSq G x := by rfl

/-- Local single-continuum diffusion bilinear form $a_i^{(j)}(p_i, v_i; u_i)$
(`\eqref{eq:bilinear_loc1}`). -/
def localDiffusionForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (i : Fin N)
    (u : TauCeti.W1p volume (G.cellBox j) 2) :
    TauCeti.W1p volume (G.cellBox j) 2 →L[ℝ] TauCeti.W1p volume (G.cellBox j) 2 →L[ℝ] ℝ :=
  (aeWeightedInnerL2Form (fun x ↦ κ i x (TauCeti.W1p.value u x))
    (hκ.aestronglyMeasurable_comp i (Lp.aestronglyMeasurable (TauCeti.W1p.value u)))
    κ_max (hκ.pos.le.trans ((hκ.bounds i 0 0).1.trans (hκ.bounds i 0 0).2))
    (Filter.Eventually.of_forall fun x ↦ hκ.norm_apply_le i x (TauCeti.W1p.value u x))).bilinearComp
    TauCeti.W1p.gradientL TauCeti.W1p.gradientL

/-- Evaluation of `localDiffusionForm`. -/
@[simp, grind =]
theorem localDiffusionForm_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (i : Fin N)
    (u p v : TauCeti.W1p volume (G.cellBox j) 2) :
    localDiffusionForm hκ G j i u p v = ∫ x in G.cellBox j,
      κ i x (TauCeti.W1p.value u x) *
        ⟪TauCeti.W1p.gradient p x, TauCeti.W1p.gradient v x⟫_ℝ := by
  delta localDiffusionForm; simp

private theorem localDiffusionForm_symm (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (i : Fin N)
    (u p v : TauCeti.W1p volume (G.cellBox j) 2) :
    localDiffusionForm hκ G j i u p v = localDiffusionForm hκ G j i u v p := by
  rw [localDiffusionForm_apply, localDiffusionForm_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [real_inner_comm])

private theorem aestronglyMeasurable_tildeConductivity (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) {μ : Measure (EuclideanSpace ℝ (Fin d))} (i : Fin N)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun x ↦ tildeConductivity κ G i x (w x)) μ :=
  (hκ.aestronglyMeasurable_comp i hw).mul (measurable_coarseGradSumSq G).aestronglyMeasurable

private theorem ae_norm_tildeConductivity_le (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (i : Fin N) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ᵐ x ∂volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))),
      ‖tildeConductivity κ G i x (w x)‖ ≤ κ_max * coarseGradUpperBound G :=
  (ae_coarseGradSumSq_le_upperBound G).mono fun x hx ↦ by
    rw [tildeConductivity_apply, norm_mul, Real.norm_eq_abs (coarseGradSumSq G x),
      abs_of_nonneg (coarseGradSumSq_nonneg G x)]
    exact mul_le_mul (hκ.norm_apply_le i x _) hx (coarseGradSumSq_nonneg G x)
      (hκ.pos.le.trans ((hκ.bounds i 0 0).1.trans (hκ.bounds i 0 0).2))

private def weightL2SingleOn (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) {D : Opens (EuclideanSpace ℝ (Fin d))}
    (hD : D ≤ FiniteElement.openBox a b) (i : Fin N) (u : TauCeti.W1p volume D 2) :
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D) →L[ℝ] ℝ :=
  aeWeightedInnerL2Form (fun x ↦ tildeConductivity κ G i x (TauCeti.W1p.value u x))
    (aestronglyMeasurable_tildeConductivity hκ G i
      (Lp.aestronglyMeasurable (TauCeti.W1p.value u)))
    (κ_max * coarseGradUpperBound G)
    (mul_nonneg (hκ.pos.le.trans ((hκ.bounds i 0 0).1.trans (hκ.bounds i 0 0).2))
      (coarseGradUpperBound_nonneg G))
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hD)
      (ae_norm_tildeConductivity_le hκ G i _))

@[simp]
private theorem weightL2SingleOn_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) {D : Opens (EuclideanSpace ℝ (Fin d))}
    (hD : D ≤ FiniteElement.openBox a b) (i : Fin N) (u : TauCeti.W1p volume D 2)
    (f g : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D)) :
    weightL2SingleOn hκ G hD i u f g =
      ∫ x in D, tildeConductivity κ G i x (TauCeti.W1p.value u x) * (f x) * (g x) := by
  delta weightL2SingleOn; rw [aeWeightedInnerL2Form_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; ring)

private theorem weightL2SingleOn_self_ge (hd : 0 < d) (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) {D : Opens (EuclideanSpace ℝ (Fin d))}
    (hD : D ≤ FiniteElement.openBox a b) (i : Fin N) (u : TauCeti.W1p volume D 2)
    (v : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D)) :
    κ_min * coarseGradLowerBound G * ‖v‖ ^ 2 ≤ weightL2SingleOn hκ G hD i u v v := by
  delta weightL2SingleOn; rw [aeWeightedInnerL2Form_apply]
  rw [show ‖v‖ ^ 2 = ∫ x in D, ⟪v x, v x⟫_ℝ by rw [← real_inner_self_eq_norm_sq, L2.inner_def],
    ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) v v).const_mul _)
    (integrable_ae_weighted_inner
      (aestronglyMeasurable_tildeConductivity hκ G i
        (Lp.aestronglyMeasurable (TauCeti.W1p.value u)))
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hD)
        (ae_norm_tildeConductivity_le hκ G i _)) v v) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hD)
    (ae_coarseGradLowerBound_le hd G)] with x hx
  rw [tildeConductivity_apply, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hκ.bounds i x _).1 hx
    (coarseGradLowerBound_pos hd G).le (hκ.pos.le.trans (hκ.bounds i x _).1)) (sq_nonneg _)

/-- Local single-continuum spectral weight bilinear form $r_i^{(j)}(p_i, v_i; u_i)$
(`\eqref{eq:bilinear_loc1}`). -/
def localSpectralWeightForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (i : Fin N)
    (u : TauCeti.W1p volume (G.cellBox j) 2) :
    TauCeti.W1p volume (G.cellBox j) 2 →L[ℝ] TauCeti.W1p volume (G.cellBox j) 2 →L[ℝ] ℝ :=
  (weightL2SingleOn hκ G (G.cellBox_le_openBox j) i u).bilinearComp
    TauCeti.W1p.valueL TauCeti.W1p.valueL

/-- Evaluation of `localSpectralWeightForm`. -/
@[simp, grind =]
theorem localSpectralWeightForm_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (i : Fin N)
    (u p v : TauCeti.W1p volume (G.cellBox j) 2) :
    localSpectralWeightForm hκ G j i u p v = ∫ x in G.cellBox j,
      tildeConductivity κ G i x (TauCeti.W1p.value u x) *
        TauCeti.W1p.value p x * TauCeti.W1p.value v x := by
  delta localSpectralWeightForm; simp

/-- Coupled local spectral weight form $r^{(j)}$ on `MultiContinuumL2 N (G.cellBox j)`. -/
def localCoupledWeightL2Form (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (u : LocalContinuumSpace N (G.cellBox j)) :
    MultiContinuumL2 N (G.cellBox j) →L[ℝ] MultiContinuumL2 N (G.cellBox j) →L[ℝ] ℝ :=
  mkDiagPiLpBilinear fun i ↦ weightL2SingleOn hκ G (G.cellBox_le_openBox j) i (u i)

/-- Evaluation of `localCoupledWeightL2Form`. -/
@[simp, grind =]
theorem localCoupledWeightL2Form_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (u : LocalContinuumSpace N (G.cellBox j)) (p v : MultiContinuumL2 N (G.cellBox j)) :
    localCoupledWeightL2Form hκ G j u p v = ∑ i : Fin N, ∫ x in G.cellBox j,
      tildeConductivity κ G i x (TauCeti.W1p.value (u i) x) * (p i x) * (v i x) := by
  delta localCoupledWeightL2Form; simp

/-- Symmetry of `localCoupledWeightL2Form`. -/
theorem localCoupledWeightL2Form_symm (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (u : LocalContinuumSpace N (G.cellBox j)) (p v : MultiContinuumL2 N (G.cellBox j)) :
    localCoupledWeightL2Form hκ G j u p v = localCoupledWeightL2Form hκ G j u v p := by
  simp only [localCoupledWeightL2Form_apply]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Positive lower bound for `localCoupledWeightL2Form` ($d > 0$). -/
theorem localCoupledWeightL2Form_self_ge (hd : 0 < d) (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (u : LocalContinuumSpace N (G.cellBox j)) (v : MultiContinuumL2 N (G.cellBox j)) :
    κ_min * coarseGradLowerBound G * ‖v‖ ^ 2 ≤ localCoupledWeightL2Form hκ G j u v v := by
  delta localCoupledWeightL2Form
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, mkDiagPiLpBilinear_apply]
  exact Finset.sum_le_sum fun i _ ↦
    weightL2SingleOn_self_ge hd hκ G (G.cellBox_le_openBox j) i (u i) (v i)

/-- Coupled local spectral weight form $r^{(j)}$ on `LocalContinuumSpace N (G.cellBox j)`
(`\eqref{eq:bilinear_loc}`). -/
def localCoupledWeightForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (u : LocalContinuumSpace N (G.cellBox j)) :
    LocalContinuumSpace N (G.cellBox j) →L[ℝ] LocalContinuumSpace N (G.cellBox j) →L[ℝ] ℝ :=
  (localCoupledWeightL2Form hκ G j u).bilinearComp
    localMultiContinuumValueL localMultiContinuumValueL

/-- Evaluation of `localCoupledWeightForm`. -/
@[simp, grind =]
theorem localCoupledWeightForm_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (u p v : LocalContinuumSpace N (G.cellBox j)) :
    localCoupledWeightForm hκ G j u p v =
      ∑ i : Fin N, localSpectralWeightForm hκ G j i (u i) (p i) (v i) := by
  delta localCoupledWeightForm; simp

/-- Global coupled spectral weight form $r(\mathbf{p}, \mathbf{v}; \mathbf{u})$ on
`MultiContinuumL2 N (FiniteElement.openBox a b)` (`\eqref{bis}`). -/
def globalCoupledWeightL2Form (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (u : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    MultiContinuumL2 N (FiniteElement.openBox a b) →L[ℝ]
      MultiContinuumL2 N (FiniteElement.openBox a b) →L[ℝ] ℝ :=
  mkDiagPiLpBilinear fun i ↦ weightL2SingleOn hκ G le_rfl i (u i).1

/-- Evaluation of `globalCoupledWeightL2Form`. -/
@[simp, grind =]
theorem globalCoupledWeightL2Form_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (u : MultiContinuumSpace N (FiniteElement.openBox a b))
    (p v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    globalCoupledWeightL2Form hκ G u p v = ∑ i : Fin N, ∫ x in FiniteElement.openBox a b,
      tildeConductivity κ G i x
        (TauCeti.W1p.value ((u i : RichardsSpace (FiniteElement.openBox a b)) :
          TauCeti.W1p volume (FiniteElement.openBox a b) 2) x) * (p i x) * (v i x) := by
  delta globalCoupledWeightL2Form; simp

/-- Symmetry of `globalCoupledWeightL2Form`. -/
theorem globalCoupledWeightL2Form_symm (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (u : MultiContinuumSpace N (FiniteElement.openBox a b))
    (p v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    globalCoupledWeightL2Form hκ G u p v = globalCoupledWeightL2Form hκ G u v p := by
  simp only [globalCoupledWeightL2Form_apply]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Positive lower bound for `globalCoupledWeightL2Form` ($d > 0$). -/
theorem globalCoupledWeightL2Form_self_ge (hd : 0 < d) (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b) (u : MultiContinuumSpace N (FiniteElement.openBox a b))
    (v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    κ_min * coarseGradLowerBound G * ‖v‖ ^ 2 ≤ globalCoupledWeightL2Form hκ G u v v := by
  delta globalCoupledWeightL2Form
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, mkDiagPiLpBilinear_apply]
  exact Finset.sum_le_sum fun i _ ↦ weightL2SingleOn_self_ge hd hκ G le_rfl i (u i).1 (v i)

/-- Exact coarse-grid partition additivity $\sum_{j=1}^{N_c} r^{(j)} = r$ (`\eqref{bis}`). -/
theorem sum_localCoupledWeightL2Form_restrict_eq_globalCoupledWeightL2Form
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid d a b)
    (u : MultiContinuumSpace N (FiniteElement.openBox a b))
    (p v : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    ∑ j : G.CellIndex, localCoupledWeightL2Form hκ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) u)
        (restrictMultiContinuumL2L (G.cellBox_le_openBox j) p)
        (restrictMultiContinuumL2L (G.cellBox_le_openBox j) v) =
      globalCoupledWeightL2Form hκ G u p v := by
  simp only [localCoupledWeightL2Form_apply, globalCoupledWeightL2Form_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint : Integrable (fun x ↦ tildeConductivity κ G i x
      (TauCeti.W1p.value (u i).1 x) * (p i x) * (v i x))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (FiniteElement.openBox a b)) :=
    (integrable_ae_weighted_inner
      (aestronglyMeasurable_tildeConductivity hκ G i
        (Lp.aestronglyMeasurable (TauCeti.W1p.value (u i).1)))
      (ae_norm_tildeConductivity_le hκ G i _) (p i) (v i)).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; ring)
  have hsplit := setIntegral_openBox_eq_sum_cellBox G hint
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsplit.symm
  rw [restrictMultiContinuumL_apply]; refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_restrictL_ae (G.cellBox_le_openBox j) (u i).1,
    restrictMultiContinuumL2L_coeFn_ae (G.cellBox_le_openBox j) p i,
    restrictMultiContinuumL2L_coeFn_ae (G.cellBox_le_openBox j) v i] with x hu hp hv
  rw [hu, hp, hv]

/-- Local single-continuum mass-exchange bilinear form $q_i^{(j)}(\mathbf{p}, v_i; \mathbf{u})$
(`\eqref{eq:bilinear_loc1}`). -/
def localExchangeForm (hQ : IsExchangeFamily Q β_min β_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (i : Fin N)
    (u : LocalContinuumSpace N (G.cellBox j)) :
    LocalContinuumSpace N (G.cellBox j) →L[ℝ] TauCeti.W1p volume (G.cellBox j) 2 →L[ℝ] ℝ :=
  let E := Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (G.cellBox j))
  (weightedSumBilinear (fun _ : Fin N ↦ (1 : ℝ)) fun l ↦ (aeWeightedInnerL2Form
    (fun x ↦ Q i l x (TauCeti.W1p.value (u i) x) (TauCeti.W1p.value (u l) x))
    (hQ.aestronglyMeasurable_comp i l (Lp.aestronglyMeasurable (TauCeti.W1p.value (u i)))
      (Lp.aestronglyMeasurable (TauCeti.W1p.value (u l))))
    β_max (hQ.pos.le.trans ((hQ.bounds i i 0 0 0).1.trans (hQ.bounds i i 0 0 0).2))
    (Filter.Eventually.of_forall fun x ↦ hQ.norm_apply_le i l x
      (TauCeti.W1p.value (u i) x) (TauCeti.W1p.value (u l) x))).bilinearComp
    (piLpCoordL i - piLpCoordL l) (ContinuousLinearMap.id ℝ E)).bilinearComp
    localMultiContinuumValueL TauCeti.W1p.valueL

/-- Evaluation of `localExchangeForm`. -/
@[simp, grind =]
theorem localExchangeForm_apply (hQ : IsExchangeFamily Q β_min β_max)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (i : Fin N)
    (u p : LocalContinuumSpace N (G.cellBox j)) (v : TauCeti.W1p volume (G.cellBox j) 2) :
    localExchangeForm hQ G j i u p v = ∑ l : Fin N, ∫ x in G.cellBox j,
      Q i l x (TauCeti.W1p.value (u i) x) (TauCeti.W1p.value (u l) x) *
        (TauCeti.W1p.value (p i) x - TauCeti.W1p.value (p l) x) *
        TauCeti.W1p.value v x := by
  delta localExchangeForm
  rw [ContinuousLinearMap.bilinearComp_apply, weightedSumBilinear_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [one_mul, ContinuousLinearMap.bilinearComp_apply, aeWeightedInnerL2Form_apply, sub_apply,
    piLpCoordL_apply, piLpCoordL_apply, ContinuousLinearMap.id_apply,
    localMultiContinuumValueL_apply, localMultiContinuumValueL_apply, TauCeti.W1p.valueL_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (p i)) (TauCeti.W1p.value (p l))] with x hx
  simp only [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Single-continuum decoupling ($N = 1$): `localExchangeForm` vanishes when `Fin N` is a
subsingleton. -/
theorem localExchangeForm_of_subsingleton [Subsingleton (Fin N)]
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (i : Fin N) (u : LocalContinuumSpace N (G.cellBox j)) :
    localExchangeForm hQ G j i u = 0 := by
  ext p v; rw [localExchangeForm_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
  obtain rfl : l = i := Subsingleton.elim l i; simp

/-- Coupled local bilinear form $a_Q^{(j)} = \sum_i (a_i^{(j)} + q_i^{(j)})$
(`\eqref{eq:bilinear_loc}`). -/
def localCoupledForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (u : LocalContinuumSpace N (G.cellBox j)) :
    LocalContinuumSpace N (G.cellBox j) →L[ℝ] LocalContinuumSpace N (G.cellBox j) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    ({ toFun := fun p ↦
        { toFun := fun v ↦ ∑ i : Fin N,
            (localDiffusionForm hκ G j i (u i) (p i) (v i) +
              localExchangeForm hQ G j i u p (v i))
          map_add' := fun v₁ v₂ ↦ (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ ↦
            (congrArg₂ (· + ·) (map_add (localDiffusionForm hκ G j i (u i) (p i)) (v₁ i) (v₂ i))
              (map_add (localExchangeForm hQ G j i u p) (v₁ i) (v₂ i))).trans
              (add_add_add_comm _ _ _ _)).trans Finset.sum_add_distrib
          map_smul' := fun c v ↦ (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ ↦
            (congrArg₂ (· + ·) (map_smul (localDiffusionForm hκ G j i (u i) (p i)) c (v i))
              (map_smul (localExchangeForm hQ G j i u p) c (v i))).trans
              (mul_add c _ _).symm).trans (Finset.mul_sum Finset.univ _ c).symm }
       map_add' := fun p₁ p₂ ↦ LinearMap.ext fun v ↦
         (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ ↦
           (congrArg₂ (· + ·)
             ((localDiffusionForm hκ G j i (u i)).map_add₂ (p₁ i) (p₂ i) (v i))
             ((localExchangeForm hQ G j i u).map_add₂ p₁ p₂ (v i))).trans
             (add_add_add_comm _ _ _ _)).trans Finset.sum_add_distrib
       map_smul' := fun c p ↦ LinearMap.ext fun v ↦
         (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun i _ ↦
           (congrArg₂ (· + ·) ((localDiffusionForm hκ G j i (u i)).map_smul₂ c (p i) (v i))
             ((localExchangeForm hQ G j i u).map_smul₂ c p (v i))).trans
             (mul_add c _ _).symm).trans (Finset.mul_sum Finset.univ _ c).symm } :
      LocalContinuumSpace N (G.cellBox j) →ₗ[ℝ] LocalContinuumSpace N (G.cellBox j) →ₗ[ℝ] ℝ)
    (∑ i : Fin N, (‖localDiffusionForm hκ G j i (u i)‖ + ‖localExchangeForm hQ G j i u‖))
    fun p v ↦ (norm_sum_le Finset.univ _).trans <| (Finset.sum_le_sum fun i _ ↦
      (norm_add_le _ _).trans <| ((add_le_add
        (((localDiffusionForm hκ G j i (u i)).le_opNorm₂ (p i) (v i)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le p i) (norm_nonneg _))
            (PiLp.norm_apply_le v i) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg p))))
        (((localExchangeForm hQ G j i u).le_opNorm₂ p (v i)).trans
          (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i)
            (mul_nonneg (norm_nonneg _) (norm_nonneg p))))).trans_eq
        ((add_mul _ _ ‖v‖).symm.trans (congrArg (· * ‖v‖) (add_mul _ _ ‖p‖).symm)))).trans_eq
      ((Finset.sum_mul Finset.univ _ ‖v‖).symm.trans
        (congrArg (· * ‖v‖) (Finset.sum_mul Finset.univ _ ‖p‖).symm))

/-- Evaluation of `localCoupledForm`. -/
@[simp, grind =]
theorem localCoupledForm_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (u p v : LocalContinuumSpace N (G.cellBox j)) :
    localCoupledForm hκ hQ G j u p v = ∑ i : Fin N,
      (localDiffusionForm hκ G j i (u i) (p i) (v i) + localExchangeForm hQ G j i u p (v i)) := by
  rfl

private theorem sum_localExchangeForm_eq_half_sum (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (u p v : LocalContinuumSpace N (G.cellBox j)) :
    ∑ i : Fin N, localExchangeForm hQ G j i u p (v i) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ l : Fin N, ∫ x in G.cellBox j,
        Q i l x (TauCeti.W1p.value (u i) x) (TauCeti.W1p.value (u l) x) *
          (TauCeti.W1p.value (p i) x - TauCeti.W1p.value (p l) x) *
          (TauCeti.W1p.value (v i) x - TauCeti.W1p.value (v l) x) := by
  have hQ_s := isSymmetricExchange_iff.mp hQ_symm
  let val (w : LocalContinuumSpace N (G.cellBox j)) (i : Fin N) := TauCeti.W1p.value (w i)
  have hint (i l z : Fin N) :
      Integrable (fun x ↦ Q i l x (val u i x) (val u l x) * (val p i x - val p l x) * val v z x)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (G.cellBox j)) := by
    have hm := hQ.aestronglyMeasurable_comp i l (Lp.aestronglyMeasurable (val u i))
      (Lp.aestronglyMeasurable (val u l))
    have hb : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (G.cellBox j),
        ‖Q i l x (val u i x) (val u l x)‖ ≤ β_max :=
      Filter.Eventually.of_forall fun x ↦ hQ.norm_apply_le i l x (val u i x) (val u l x)
    exact ((integrable_ae_weighted_inner hm hb (val p i) (val v z)).sub
      (integrable_ae_weighted_inner hm hb (val p l) (val v z))).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial]; ring)
  simp only [localExchangeForm_apply]
  have hswap : (∑ i : Fin N, ∑ l : Fin N, ∫ x in G.cellBox j,
      Q i l x (val u i x) (val u l x) * (val p i x - val p l x) * val v i x) =
    ∑ i : Fin N, ∑ l : Fin N, ∫ x in G.cellBox j,
      Q i l x (val u i x) (val u l x) * (val p l x - val p i x) * val v l x := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hQ_s l i x (val u l x) (val u i x)])
  have hdouble : 2 * (∑ i : Fin N, ∑ l : Fin N, ∫ x in G.cellBox j,
      Q i l x (val u i x) (val u l x) * (val p i x - val p l x) * val v i x) =
    ∑ i : Fin N, ∑ l : Fin N, ∫ x in G.cellBox j,
      Q i l x (val u i x) (val u l x) * (val p i x - val p l x) * (val v i x - val v l x) := by
    rw [two_mul]; nth_rewrite 2 [hswap]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show (∫ x in G.cellBox j,
        Q i l x (val u i x) (val u l x) * (val p l x - val p i x) * val v l x) =
      -∫ x in G.cellBox j,
        Q i l x (val u i x) (val u l x) * (val p i x - val p l x) * val v l x by
      rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; ring), ← sub_eq_add_neg, ← integral_sub (hint i l i) (hint i l l)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  linarith

private theorem localCoupledForm_eq_add_sum (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (u p v : LocalContinuumSpace N (G.cellBox j)) :
    localCoupledForm hκ hQ G j u p v =
      (∑ i : Fin N, localDiffusionForm hκ G j i (u i) (p i) (v i)) +
        (∑ i : Fin N, localExchangeForm hQ G j i u p (v i)) :=
  (localCoupledForm_apply hκ hQ G j u p v).trans
    (Finset.sum_add_distrib (f := fun i ↦ localDiffusionForm hκ G j i (u i) (p i) (v i))
      (g := fun i ↦ localExchangeForm hQ G j i u p (v i)))

/-- Symmetry of `localCoupledForm` under `IsSymmetricExchange Q`. -/
theorem localCoupledForm_symm (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (u p v : LocalContinuumSpace N (G.cellBox j)) :
    localCoupledForm hκ hQ G j u p v = localCoupledForm hκ hQ G j u v p := by
  have hdiff : (∑ i : Fin N, localDiffusionForm hκ G j i (u i) (p i) (v i)) =
      (∑ i : Fin N, localDiffusionForm hκ G j i (u i) (v i) (p i)) :=
    Finset.sum_congr rfl fun i _ ↦ localDiffusionForm_symm hκ G j i (u i) (p i) (v i)
  have hexch : (∑ i : Fin N, localExchangeForm hQ G j i u p (v i)) =
      (∑ i : Fin N, localExchangeForm hQ G j i u v (p i)) := by
    rw [sum_localExchangeForm_eq_half_sum hQ hQ_symm G j u p v,
      sum_localExchangeForm_eq_half_sum hQ hQ_symm G j u v p]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  exact (localCoupledForm_eq_add_sum hκ hQ G j u p v).trans
    ((congrArg₂ (· + ·) hdiff hexch).trans
      (localCoupledForm_eq_add_sum hκ hQ G j u v p).symm)

/-- Gradient seminorm lower bound $\underline{\varkappa} \|\nabla \mathbf{p}\|_{L^2(K_j)}^2 \le
a_Q^{(j)}(\mathbf{p}, \mathbf{p}; \mathbf{u})$ under `IsSymmetricExchange Q`. -/
theorem localCoupledForm_self_ge_gradNormSq (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (u p : LocalContinuumSpace N (G.cellBox j)) :
    κ_min * localContinuumGradNormSq p ≤ localCoupledForm hκ hQ G j u p p := by
  have hdiff : κ_min * localContinuumGradNormSq p ≤
      ∑ i : Fin N, localDiffusionForm hκ G j i (u i) (p i) (p i) := by
    rw [localContinuumGradNormSq_def, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [localDiffusionForm_apply,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (p i), ← integral_const_mul]
    refine integral_mono
      ((Lp.memLp (TauCeti.W1p.gradient (p i))).norm.integrable_sq.const_mul κ_min)
      (integrable_ae_weighted_inner
        (hκ.aestronglyMeasurable_comp i (Lp.aestronglyMeasurable (TauCeti.W1p.value (u i))))
        (Filter.Eventually.of_forall fun x ↦ hκ.norm_apply_le i x _)
        (TauCeti.W1p.gradient (p i)) (TauCeti.W1p.gradient (p i))) fun x ↦ ?_
    dsimp only; rw [real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (hκ.bounds i x _).1 (sq_nonneg _)
  have hexch : 0 ≤ ∑ i : Fin N, localExchangeForm hQ G j i u p (p i) := by
    rw [sum_localExchangeForm_eq_half_sum hQ hQ_symm G j u p p]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦
      integral_nonneg fun x ↦ ?_)
    dsimp only; rw [mul_assoc]
    exact mul_nonneg (hQ.pos.le.trans (hQ.bounds i l x _ _).1) (mul_self_nonneg _)
  exact ((add_zero (κ_min * localContinuumGradNormSq p)).symm.trans_le
    (add_le_add hdiff hexch)).trans_eq (localCoupledForm_eq_add_sum hκ hQ G j u p p).symm

private theorem sum_localDiffusionForm_restrict_eq_richardsDiffusionIntegral
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid d a b)
    (u p v : MultiContinuumSpace N (FiniteElement.openBox a b)) (i : Fin N) :
    (∑ j : G.CellIndex, localDiffusionForm hκ G j i
        (restrictMultiContinuumL (G.cellBox_le_openBox j) u i)
        (restrictMultiContinuumL (G.cellBox_le_openBox j) p i)
        (restrictMultiContinuumL (G.cellBox_le_openBox j) v i)) =
      richardsDiffusionIntegral κ (FiniteElement.openBox a b) i (u i) (p i) (v i) := by
  have hsplit := setIntegral_openBox_eq_sum_cellBox G
    (integrable_richardsDiffusionIntegrand hκ (FiniteElement.openBox a b) i (u i) (p i) (v i))
  rw [richardsDiffusionIntegral_def]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsplit.symm
  rw [localDiffusionForm_apply, restrictMultiContinuumL_apply, restrictMultiContinuumL_apply,
    restrictMultiContinuumL_apply]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_restrictL_ae (G.cellBox_le_openBox j) (u i).1,
    TauCeti.W1p.gradient_restrictL_ae (G.cellBox_le_openBox j) (p i).1,
    TauCeti.W1p.gradient_restrictL_ae (G.cellBox_le_openBox j) (v i).1] with x hu hp hv
  rw [hu, hp, hv]

private theorem sum_localExchangeForm_restrict_eq_richardsExchangeIntegral
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b)
    (u p v : MultiContinuumSpace N (FiniteElement.openBox a b)) (i : Fin N) :
    (∑ j : G.CellIndex, localExchangeForm hQ G j i
        (restrictMultiContinuumL (G.cellBox_le_openBox j) u)
        (restrictMultiContinuumL (G.cellBox_le_openBox j) p)
        (restrictMultiContinuumL (G.cellBox_le_openBox j) v i)) =
      richardsExchangeIntegral Q (FiniteElement.openBox a b) i u p (v i) := by
  simp only [localExchangeForm_apply, richardsExchangeIntegral_def]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hint : Integrable (fun x ↦ Q i l x
      (TauCeti.W1p.value (u i).1 x) (TauCeti.W1p.value (u l).1 x) *
      (TauCeti.W1p.value (p i).1 x - TauCeti.W1p.value (p l).1 x) *
      TauCeti.W1p.value (v i).1 x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (FiniteElement.openBox a b)) :=
    ((integrable_richardsExchangeIntegrand hQ (FiniteElement.openBox a b) i l u
      (TauCeti.W1p.value (p i).1) (TauCeti.W1p.value (v i).1)).sub
      (integrable_richardsExchangeIntegrand hQ (FiniteElement.openBox a b) i l u
        (TauCeti.W1p.value (p l).1) (TauCeti.W1p.value (v i).1))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
  have hsplit := setIntegral_openBox_eq_sum_cellBox G hint
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsplit.symm
  simp only [restrictMultiContinuumL_apply]; refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_restrictL_ae (G.cellBox_le_openBox j) (u i).1,
    TauCeti.W1p.value_restrictL_ae (G.cellBox_le_openBox j) (u l).1,
    TauCeti.W1p.value_restrictL_ae (G.cellBox_le_openBox j) (p i).1,
    TauCeti.W1p.value_restrictL_ae (G.cellBox_le_openBox j) (p l).1,
    TauCeti.W1p.value_restrictL_ae (G.cellBox_le_openBox j) (v i).1]
    with x hui hul hpi hpl hvi
  rw [hui, hul, hpi, hpl, hvi]

/-- Exact coarse-grid partition additivity $\sum_{j=1}^{N_c} a_Q^{(j)} = a_Q$ (`\eqref{bis}`). -/
theorem sum_localCoupledForm_restrict_eq_coupledRichardsForm
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (G : CartesianBoxGrid d a b) (u p v : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    ∑ j : G.CellIndex, localCoupledForm hκ hQ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) u)
        (restrictMultiContinuumL (G.cellBox_le_openBox j) p)
        (restrictMultiContinuumL (G.cellBox_le_openBox j) v) =
      coupledRichardsForm hκ hQ (FiniteElement.openBox a b) u p v := by
  have hlhs : (∑ j : G.CellIndex, localCoupledForm hκ hQ G j
        (restrictMultiContinuumL (G.cellBox_le_openBox j) u)
        (restrictMultiContinuumL (G.cellBox_le_openBox j) p)
        (restrictMultiContinuumL (G.cellBox_le_openBox j) v)) =
      ∑ i : Fin N, ((∑ j : G.CellIndex, localDiffusionForm hκ G j i
          (restrictMultiContinuumL (G.cellBox_le_openBox j) u i)
          (restrictMultiContinuumL (G.cellBox_le_openBox j) p i)
          (restrictMultiContinuumL (G.cellBox_le_openBox j) v i)) +
        (∑ j : G.CellIndex, localExchangeForm hQ G j i
          (restrictMultiContinuumL (G.cellBox_le_openBox j) u)
          (restrictMultiContinuumL (G.cellBox_le_openBox j) p)
          (restrictMultiContinuumL (G.cellBox_le_openBox j) v i))) := by
    calc (∑ j : G.CellIndex, localCoupledForm hκ hQ G j
            (restrictMultiContinuumL (G.cellBox_le_openBox j) u)
            (restrictMultiContinuumL (G.cellBox_le_openBox j) p)
            (restrictMultiContinuumL (G.cellBox_le_openBox j) v))
        = ∑ j : G.CellIndex, ∑ i : Fin N,
            (localDiffusionForm hκ G j i
              (restrictMultiContinuumL (G.cellBox_le_openBox j) u i)
              (restrictMultiContinuumL (G.cellBox_le_openBox j) p i)
              (restrictMultiContinuumL (G.cellBox_le_openBox j) v i) +
            localExchangeForm hQ G j i
              (restrictMultiContinuumL (G.cellBox_le_openBox j) u)
              (restrictMultiContinuumL (G.cellBox_le_openBox j) p)
              (restrictMultiContinuumL (G.cellBox_le_openBox j) v i)) :=
          Finset.sum_congr rfl fun j _ ↦ localCoupledForm_apply hκ hQ G j _ _ _
      _ = ∑ i : Fin N, ∑ j : G.CellIndex,
            (localDiffusionForm hκ G j i
              (restrictMultiContinuumL (G.cellBox_le_openBox j) u i)
              (restrictMultiContinuumL (G.cellBox_le_openBox j) p i)
              (restrictMultiContinuumL (G.cellBox_le_openBox j) v i) +
            localExchangeForm hQ G j i
              (restrictMultiContinuumL (G.cellBox_le_openBox j) u)
              (restrictMultiContinuumL (G.cellBox_le_openBox j) p)
              (restrictMultiContinuumL (G.cellBox_le_openBox j) v i)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
  refine hlhs.trans ((Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· + ·)
    (sum_localDiffusionForm_restrict_eq_richardsDiffusionIntegral hκ G u p v i)
    (sum_localExchangeForm_restrict_eq_richardsExchangeIntegral hQ G u p v i)).trans
    (coupledRichardsForm_apply hκ hQ (FiniteElement.openBox a b) u p v).symm)

end LocalAndGlobalForms

end Papers.arxiv_2205_11294
