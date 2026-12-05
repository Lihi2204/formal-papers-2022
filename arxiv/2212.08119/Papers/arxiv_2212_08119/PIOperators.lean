module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.SobolevSpace

/-!
# Separable Kernels, 3-PI Operators $\Pi_3$, and Partial Integral Equations (PIEs)

This module formalizes separable two-variable $L_\infty$ matrix kernels, bounded 3-PI operators
$\mathcal{P}_{\{R_i\}} \in [\Pi_3]_{p, q} \subset \mathcal{L}(L_2^q, L_2^p)$, positive definite
3-PI operators $[\Pi_3]_{n, n}^+$, the $\mathcal{T}$-seminorm, and PIE solutions
$\mathcal{T}\dot{\mathbf{x}}_f(t) = \mathcal{A}\mathbf{x}_f(t)$.

## Main declarations

- **Separable kernels**: `prodKernel`, `separableKernel`, `IsSeparableKernel`,
  `isSeparableKernel_prodKernel`, `isSeparableKernel_zero`, `isSeparableKernel_neg`,
  `isSeparableKernel_add`, `isSeparableKernel_sub`, `isSeparableKernel_prodContinuousOn`,
  `isSeparableKernel_const`.
- **Volterra and 3-PI operators**: `volterraLowerCLM`, `volterraUpperCLM`, `threePIOp`,
  `IsThreePIOp`, `IsPosDefThreePIOp`, `isThreePIOp_threePIOp`, `isThreePIOp_zero`,
  `isThreePIOp_id`, `isPosDefThreePIOp_id`.
- **$\mathcal{T}$-seminorm and PIE solutions**: `tSeminorm`, `HasTDerivAt`, `HasTDerivWithinAt`,
  `hasTDerivAt_iff_tSeminorm`, `IsPIESolution`, `SatisfiesPIE`, `IsClassicalPIESolution`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section III, Definition 1: separable matrix
    kernels $R(s, \theta) = F(s)^T G(\theta)$.
  - Section III, Definition 2 (`\label{def:3PI}`, `\eqref{eq:3pi}`): 3-PI
    operators $\mathcal{P}_{\{R_i\}} \in [\Pi_3]_{p, q}$ and positive definite class
    $[\Pi_3]_{n, n}^+$.
  - Subsection III.A, Definition 3 (`\label{def:piesolution}`,
    `\eqref{eq:Tnorm}` and `\eqref{eq:PIE_full}`): $\mathcal{T}$-seminorm and PIE solutions.

## Formalization notes

None in the definitions themselves; almost-everywhere differentiability in Definition 3 without
continuity or local absolute continuity admits jump or singular trajectories falsifying exponential
stability even for scalar exponential decay (see `Papers/arxiv_2212_08119/README.md`,
`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open scoped ENNReal Matrix
open MeasureTheory

/-! ### Two-variable $L_\infty$ kernels and separability -/

private lemma lp_top_ae_norm_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have hmeas := Lp.aestronglyMeasurable f
  filter_upwards [ae_le_eLpNormEssSup (f := (f : α → E)) (μ := μ)] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top hmeas]
  have hne : eLpNormEssSup (f : α → E) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hmeas]
    exact Lp.eLpNorm_ne_top f
  exact ENNReal.toReal_mono hne hx

private lemma ae_prod_fst_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {P : α → Prop}
    (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ z ∂μ.prod ν, P z.1 := by
  rw [ae_iff] at hP ⊢
  have hsub : {z : α × β | ¬P z.1} = {x : α | ¬P x} ×ˢ Set.univ := by
    ext z
    simp
  rw [hsub, Measure.prod_prod, hP, zero_mul]

private lemma ae_prod_snd_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {P : β → Prop}
    (hP : ∀ᵐ y ∂ν, P y) : ∀ᵐ z ∂μ.prod ν, P z.2 := by
  rw [ae_iff] at hP ⊢
  have hsub : {z : α × β | ¬P z.2} = Set.univ ×ˢ {y : β | ¬P y} := by
    ext z
    simp
  rw [hsub, Measure.prod_prod, hP, mul_zero]

private lemma prodKernel_memLp {a b : ℝ} {p q r : ℕ} (H : IntervalLinfty a b p r)
    (G : IntervalLinfty a b r q) :
    MemLp (fun z : ℝ × ℝ ↦ (H z.1).comp (G z.2)) ∞
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ (H z.1).comp (G z.2)) (μ.prod μ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin r))
      (EuclideanSpace ℝ (Fin p))).continuous₂.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable H).comp_fst.prodMk (Lp.aestronglyMeasurable G).comp_snd)
  refine memLp_top_of_bound hmeas (‖H‖ * ‖G‖) ?_
  filter_upwards [ae_prod_fst_of_ae (μ := μ) (ν := μ) (lp_top_ae_norm_le H),
    ae_prod_snd_of_ae (μ := μ) (ν := μ) (lp_top_ae_norm_le G)] with z h1 h2
  exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
    (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))

/-- Product kernel $(s, \theta) \mapsto H(s) \circ G(\theta)$ in $L_\infty^{p \times q}([a, b]^2)$
formed from $H \in L_\infty^{p \times r}[a, b]$ and $G \in L_\infty^{r \times q}[a, b]$. -/
def prodKernel {a b : ℝ} {p q r : ℕ} (H : IntervalLinfty a b p r)
    (G : IntervalLinfty a b r q) : IntervalLinfty2 a b p q :=
  MemLp.toLp (fun z : ℝ × ℝ ↦ (H z.1).comp (G z.2)) (prodKernel_memLp H G)

/-- Almost-everywhere evaluation of `prodKernel H G` on $(a, b) \times (a, b)$. -/
theorem coeFn_prodKernel {a b : ℝ} {p q r : ℕ} (H : IntervalLinfty a b p r)
    (G : IntervalLinfty a b r q) :
    (prodKernel H G :
      ℝ × ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) =ᵐ[
      (volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))]
      fun z ↦ (H z.1).comp (G z.2) :=
  MemLp.coeFn_toLp (prodKernel_memLp H G)

/-- Separable two-variable kernel $R(s, \theta) = F(s)^T G(\theta)$ in
$L_\infty^{p \times q}([a, b]^2)$ built from $F \in L_\infty^{r \times p}[a, b]$ and
$G \in L_\infty^{r \times q}[a, b]$. -/
def separableKernel {a b : ℝ} {p q r : ℕ} (F : IntervalLinfty a b r p)
    (G : IntervalLinfty a b r q) : IntervalLinfty2 a b p q :=
  prodKernel (IntervalLinfty.adjoint F) G

/-- Unfolding identity for `separableKernel`. -/
theorem separableKernel_def {a b : ℝ} {p q r : ℕ} (F : IntervalLinfty a b r p)
    (G : IntervalLinfty a b r q) :
    separableKernel F G = prodKernel (IntervalLinfty.adjoint F) G := by
  unfold separableKernel
  rfl

/-- Predicate stating that a kernel $R \in L_\infty^{p \times q}([a, b]^2)$ is separable, i.e.,
$R(s, \theta) = F(s)^T G(\theta)$ for some $r \in \mathbb{N}$, $F \in L_\infty^{r \times p}[a, b]$,
and $G \in L_\infty^{r \times q}[a, b]$. -/
def IsSeparableKernel {a b : ℝ} {p q : ℕ} (R : IntervalLinfty2 a b p q) : Prop :=
  ∃ (r : ℕ) (F : IntervalLinfty a b r p) (G : IntervalLinfty a b r q),
    R = separableKernel F G

/-- Unfolding equivalence for `IsSeparableKernel`. -/
theorem isSeparableKernel_iff {a b : ℝ} {p q : ℕ} (R : IntervalLinfty2 a b p q) :
    IsSeparableKernel R ↔
      ∃ (r : ℕ) (F : IntervalLinfty a b r p) (G : IntervalLinfty a b r q),
        R = separableKernel F G := by
  unfold IsSeparableKernel
  rfl

/-- Every product kernel `prodKernel H G` is separable. -/
theorem isSeparableKernel_prodKernel {a b : ℝ} {p q r : ℕ} (H : IntervalLinfty a b p r)
    (G : IntervalLinfty a b r q) :
    IsSeparableKernel (prodKernel H G) :=
  ⟨r, IntervalLinfty.adjoint H, G, by simp [separableKernel]⟩

private lemma matrixToEuclideanCLM_continuous {p q : ℕ} :
    Continuous (matrixToEuclideanCLM (p := p) (q := q)) :=
  matrixToEuclideanCLM.toLinearMap.continuous_of_finiteDimensional

private lemma intervalLinfty2_ofContinuousOn_memLp {a b : ℝ} {p q : ℕ}
    (M : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ)
    (hM : ContinuousOn (fun z : ℝ × ℝ ↦ M z.1 z.2) (Set.Icc a b ×ˢ Set.Icc a b)) :
    MemLp (fun z : ℝ × ℝ ↦ matrixToEuclideanCLM (M z.1 z.2)) ∞
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    fun z ↦ matrixToEuclideanCLM (M z.1 z.2)
  have hΦ_cont : ContinuousOn Φ (Set.Icc a b ×ˢ Set.Icc a b) :=
    matrixToEuclideanCLM_continuous.comp_continuousOn hM
  have hsub : Set.Ioo a b ×ˢ Set.Ioo a b ⊆ Set.Icc a b ×ˢ Set.Icc a b :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hS : MeasurableSet (Set.Ioo a b ×ˢ Set.Ioo a b) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hmeas : AEStronglyMeasurable Φ (μ.prod μ) := by
    have hprod : μ.prod μ = (volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b) :=
      Measure.prod_restrict _ _
    rw [hprod]
    exact (hΦ_cont.mono hsub).aestronglyMeasurable hS
  rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦ_cont with ⟨C, hC⟩
  refine memLp_top_of_bound hmeas C ?_
  have hmem : ∀ᵐ z ∂μ.prod μ, z ∈ Set.Ioo a b ×ˢ Set.Ioo a b := by
    rw [ae_iff]
    have hprod : μ.prod μ = (volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b) :=
      Measure.prod_restrict _ _
    have hcompl : {z : ℝ × ℝ | z ∉ Set.Ioo a b ×ˢ Set.Ioo a b} =
        (Set.Ioo a b ×ˢ Set.Ioo a b)ᶜ := rfl
    rw [hcompl, hprod, Measure.restrict_apply hS.compl, Set.compl_inter_self, measure_empty]
  filter_upwards [hmem] with z hz
  exact hC z (hsub hz)

/-- Embeds a jointly continuous matrix-valued kernel on $[a, b]^2$ into
`IntervalLinfty2 a b p q`. -/
def IntervalLinfty2.ofContinuousOn {a b : ℝ} {p q : ℕ}
    (M : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ)
    (hM : ContinuousOn (fun z : ℝ × ℝ ↦ M z.1 z.2) (Set.Icc a b ×ˢ Set.Icc a b)) :
    IntervalLinfty2 a b p q :=
  MemLp.toLp _ (intervalLinfty2_ofContinuousOn_memLp M hM)

/-- Almost-everywhere evaluation of `IntervalLinfty2.ofContinuousOn` on $(a, b) \times (a, b)$. -/
theorem IntervalLinfty2.coeFn_ofContinuousOn {a b : ℝ} {p q : ℕ}
    (M : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ)
    (hM : ContinuousOn (fun z : ℝ × ℝ ↦ M z.1 z.2) (Set.Icc a b ×ˢ Set.Icc a b)) :
    (IntervalLinfty2.ofContinuousOn M hM :
      ℝ × ℝ → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) =ᵐ[
      (volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))]
      fun z ↦ matrixToEuclideanCLM (M z.1 z.2) :=
  MemLp.coeFn_toLp _

/-- Constant matrix kernel in `IntervalLinfty2 a b p q`. -/
def IntervalLinfty2.const {a b : ℝ} {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    IntervalLinfty2 a b p q :=
  IntervalLinfty2.ofContinuousOn (fun _ _ ↦ M) continuousOn_const

private lemma intervalLinfty_ofContinuousOn_memLp {a b : ℝ} {p q : ℕ}
    (M : ℝ → Matrix (Fin p) (Fin q) ℝ) (hM : ContinuousOn M (Set.Icc a b)) :
    MemLp (fun s ↦ matrixToEuclideanCLM (M s)) ∞ (volume.restrict (Set.Ioo a b)) := by
  have hΦ : ContinuousOn (fun s ↦ matrixToEuclideanCLM (M s)) (Set.Icc a b) :=
    matrixToEuclideanCLM_continuous.comp_continuousOn hM
  rcases isCompact_Icc.exists_bound_of_continuousOn hΦ with ⟨C, hC⟩
  refine memLp_top_of_bound
    ((hΦ.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hC s (Set.Ioo_subset_Icc_self hs)

/-- Joint continuity on $[a, b]^2$ of the pointwise matrix product $H(s) G(\theta)$ for
continuous $H, G$ on $[a, b]$. -/
theorem continuousOn_matrix_prod {a b : ℝ} {p q r : ℕ}
    (H : ℝ → Matrix (Fin p) (Fin r) ℝ) (G : ℝ → Matrix (Fin r) (Fin q) ℝ)
    (hH : ContinuousOn H (Set.Icc a b)) (hG : ContinuousOn G (Set.Icc a b)) :
    ContinuousOn (fun z : ℝ × ℝ ↦ H z.1 * G z.2) (Set.Icc a b ×ˢ Set.Icc a b) := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hH_ik : ContinuousOn (fun s ↦ H s i k) (Set.Icc a b) :=
      (continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn hH)
    have hG_kj : ContinuousOn (fun θ ↦ G θ k j) (Set.Icc a b) :=
      (continuous_apply j).comp_continuousOn ((continuous_apply k).comp_continuousOn hG)
    exact ((hH_ik.comp continuousOn_fst (fun _ (hz : _ ∈ Set.Icc a b ×ˢ Set.Icc a b) ↦ hz.1)).mul
      (hG_kj.comp continuousOn_snd
        (fun _ (hz : _ ∈ Set.Icc a b ×ˢ Set.Icc a b) ↦ hz.2))).add ih

private lemma continuousOn_matrix_transpose {a b : ℝ} {p r : ℕ}
    (H : ℝ → Matrix (Fin p) (Fin r) ℝ) (hH : ContinuousOn H (Set.Icc a b)) :
    ContinuousOn (fun s ↦ (H s)ᵀ) (Set.Icc a b) := by
  refine continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun i ↦ ?_
  exact (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hH)

/-- Product of two continuous one-variable matrix functions on $[a, b]$ yields a separable
kernel in `IntervalLinfty2 a b p q`. -/
theorem isSeparableKernel_prodContinuousOn {a b : ℝ} {p q r : ℕ}
    (H : ℝ → Matrix (Fin p) (Fin r) ℝ) (G : ℝ → Matrix (Fin r) (Fin q) ℝ)
    (hH : ContinuousOn H (Set.Icc a b)) (hG : ContinuousOn G (Set.Icc a b)) :
    IsSeparableKernel (IntervalLinfty2.ofContinuousOn (fun s θ ↦ H s * G θ)
      (continuousOn_matrix_prod H G hH hG)) := by
  let F0 : IntervalLinfty a b r p :=
    MemLp.toLp (fun s ↦ matrixToEuclideanCLM (H s)ᵀ)
      (intervalLinfty_ofContinuousOn_memLp (fun s ↦ (H s)ᵀ) (continuousOn_matrix_transpose H hH))
  let G0 : IntervalLinfty a b r q :=
    MemLp.toLp (fun s ↦ matrixToEuclideanCLM (G s))
      (intervalLinfty_ofContinuousOn_memLp G hG)
  refine ⟨r, F0, G0, ?_⟩
  apply Lp.ext_iff.mpr
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  have h1 := MemLp.coeFn_toLp (intervalLinfty2_ofContinuousOn_memLp (fun s θ ↦ H s * G θ)
    (continuousOn_matrix_prod H G hH hG))
  have hF_ae : ∀ᵐ z ∂(volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)),
      (IntervalLinfty.adjoint F0) z.1 = matrixToEuclideanCLM (H z.1) := by
    refine ae_prod_fst_of_ae
      (μ := volume.restrict (Set.Ioo a b)) (ν := volume.restrict (Set.Ioo a b))
      (P := fun s ↦ (IntervalLinfty.adjoint F0) s = matrixToEuclideanCLM (H s)) ?_
    filter_upwards [IntervalLinfty.coeFn_adjoint F0,
      MemLp.coeFn_toLp (intervalLinfty_ofContinuousOn_memLp (fun s ↦ (H s)ᵀ)
        (continuousOn_matrix_transpose H hH))] with s hadj hF0
    rw [hadj]
    have hF0' : F0 s = matrixToEuclideanCLM (H s)ᵀ := hF0
    rw [hF0', ← matrixToEuclideanCLM_transpose, Matrix.transpose_transpose]
  have hG_ae : ∀ᵐ z ∂(volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)),
      G0 z.2 = matrixToEuclideanCLM (G z.2) :=
    ae_prod_snd_of_ae
      (μ := volume.restrict (Set.Ioo a b)) (ν := volume.restrict (Set.Ioo a b))
      (P := fun θ ↦ G0 θ = matrixToEuclideanCLM (G θ))
      (MemLp.coeFn_toLp (intervalLinfty_ofContinuousOn_memLp G hG))
  filter_upwards [h1, coeFn_prodKernel (IntervalLinfty.adjoint F0) G0, hF_ae, hG_ae] with z
    hz1 hz2 hF hG
  simp only [IntervalLinfty2.ofContinuousOn]
  rw [hz1, separableKernel, hz2, hF, hG, matrixToEuclideanCLM_mul]

/-- Every constant matrix kernel is separable. -/
theorem isSeparableKernel_const {a b : ℝ} {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    IsSeparableKernel (IntervalLinfty2.const (a := a) (b := b) M) := by
  have h := isSeparableKernel_prodContinuousOn (a := a) (b := b)
    (fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) (fun _ ↦ M) continuousOn_const continuousOn_const
  simpa [IntervalLinfty2.const, Matrix.one_mul] using h

/-- The zero kernel in `IntervalLinfty2 a b p q` is separable. -/
theorem isSeparableKernel_zero {a b : ℝ} {p q : ℕ} :
    IsSeparableKernel (0 : IntervalLinfty2 a b p q) := by
  have h0 : (0 : IntervalLinfty2 a b p q) = IntervalLinfty2.const (a := a) (b := b) 0 := by
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) ∞
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))),
      IntervalLinfty2.coeFn_ofContinuousOn (a := a) (b := b) (fun _ _ ↦ (0 : Matrix (Fin p)
        (Fin q) ℝ)) continuousOn_const] with z hz0 hzc
    rw [hz0]
    simpa [IntervalLinfty2.const, matrixToEuclideanCLM_zero] using hzc.symm
  rw [h0]
  exact isSeparableKernel_const 0

/-- Negation preserves kernel separability. -/
theorem isSeparableKernel_neg {a b : ℝ} {p q : ℕ} {R : IntervalLinfty2 a b p q}
    (hR : IsSeparableKernel R) : IsSeparableKernel (-R) := by
  rcases hR with ⟨r, F, G, rfl⟩
  refine ⟨r, -F, G, ?_⟩
  apply Lp.ext_iff.mpr
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hF : ∀ᵐ z ∂μ.prod μ,
      (IntervalLinfty.adjoint (-F)) z.1 = -((IntervalLinfty.adjoint F) z.1) := by
    refine ae_prod_fst_of_ae (μ := μ) (ν := μ)
      (P := fun s ↦ (IntervalLinfty.adjoint (-F)) s = -((IntervalLinfty.adjoint F) s)) ?_
    filter_upwards [IntervalLinfty.coeFn_adjoint (-F), IntervalLinfty.coeFn_adjoint F,
      Lp.coeFn_neg F] with s h1 h2 hneg
    rw [h1, h2, hneg, Pi.neg_apply, map_neg]
  filter_upwards [Lp.coeFn_neg (separableKernel F G),
    coeFn_prodKernel (IntervalLinfty.adjoint F) G,
    coeFn_prodKernel (IntervalLinfty.adjoint (-F)) G, hF] with z hneg hs1 hs2 hFz
  rw [hneg, Pi.neg_apply, separableKernel, separableKernel, hs1, hs2, hFz,
    ContinuousLinearMap.neg_comp]

/-- Sum of two separable kernels is separable. -/
theorem isSeparableKernel_add {a b : ℝ} {p q : ℕ} {R₁ R₂ : IntervalLinfty2 a b p q}
    (hR₁ : IsSeparableKernel R₁) (hR₂ : IsSeparableKernel R₂) :
    IsSeparableKernel (R₁ + R₂) := by
  rcases hR₁ with ⟨r₁, F₁, G₁, rfl⟩
  rcases hR₂ with ⟨r₂, F₂, G₂, rfl⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let inclF₁ :
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin r₁)) →L[ℝ]
        (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin (r₁ + r₂))) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin r₁))
      (EuclideanSpace ℝ (Fin (r₁ + r₂)))) euclidInclLeft
  let inclF₂ :
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin r₂)) →L[ℝ]
        (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin (r₁ + r₂))) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin r₂))
      (EuclideanSpace ℝ (Fin (r₁ + r₂)))) euclidInclRight
  let inclG₁ :
      (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r₁)) →L[ℝ]
        (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin (r₁ + r₂))) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin r₁))
      (EuclideanSpace ℝ (Fin (r₁ + r₂)))) euclidInclLeft
  let inclG₂ :
      (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin r₂)) →L[ℝ]
        (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin (r₁ + r₂))) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin r₂))
      (EuclideanSpace ℝ (Fin (r₁ + r₂)))) euclidInclRight
  let F : IntervalLinfty a b (r₁ + r₂) p := inclF₁.compLp F₁ + inclF₂.compLp F₂
  let G : IntervalLinfty a b (r₁ + r₂) q := inclG₁.compLp G₁ + inclG₂.compLp G₂
  refine ⟨r₁ + r₂, F, G, ?_⟩
  have hF_ae : ∀ᵐ z ∂μ.prod μ, (IntervalLinfty.adjoint F) z.1 =
      ((IntervalLinfty.adjoint F₁) z.1).comp euclidProjLeft +
        ((IntervalLinfty.adjoint F₂) z.1).comp euclidProjRight := by
    refine ae_prod_fst_of_ae (μ := μ) (ν := μ)
      (P := fun s ↦ (IntervalLinfty.adjoint F) s =
        ((IntervalLinfty.adjoint F₁) s).comp euclidProjLeft +
          ((IntervalLinfty.adjoint F₂) s).comp euclidProjRight) ?_
    filter_upwards [IntervalLinfty.coeFn_adjoint F, IntervalLinfty.coeFn_adjoint F₁,
      IntervalLinfty.coeFn_adjoint F₂, Lp.coeFn_add (inclF₁.compLp F₁) (inclF₂.compLp F₂),
      ContinuousLinearMap.coeFn_compLp' inclF₁ F₁,
      ContinuousLinearMap.coeFn_compLp' inclF₂ F₂] with s hadj h1 h2 hadd hc1 hc2
    rw [hadj, hadd, Pi.add_apply, hc1, hc2, h1, h2]
    change (euclidInclLeft.comp (F₁ s) + euclidInclRight.comp (F₂ s)).adjoint = _
    rw [map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_euclidInclLeft, adjoint_euclidInclRight]
  have hG_ae : ∀ᵐ z ∂μ.prod μ, G z.2 =
      euclidInclLeft.comp (G₁ z.2) + euclidInclRight.comp (G₂ z.2) := by
    refine ae_prod_snd_of_ae (μ := μ) (ν := μ)
      (P := fun θ ↦ G θ = euclidInclLeft.comp (G₁ θ) + euclidInclRight.comp (G₂ θ)) ?_
    filter_upwards [Lp.coeFn_add (inclG₁.compLp G₁) (inclG₂.compLp G₂),
      ContinuousLinearMap.coeFn_compLp' inclG₁ G₁,
      ContinuousLinearMap.coeFn_compLp' inclG₂ G₂] with θ hadd hc1 hc2
    rw [hadd, Pi.add_apply, hc1, hc2]
    rfl
  apply Lp.ext_iff.mpr
  filter_upwards [Lp.coeFn_add (separableKernel F₁ G₁) (separableKernel F₂ G₂),
    coeFn_prodKernel (IntervalLinfty.adjoint F₁) G₁,
    coeFn_prodKernel (IntervalLinfty.adjoint F₂) G₂,
    coeFn_prodKernel (IntervalLinfty.adjoint F) G, hF_ae, hG_ae] with z hadd hs1 hs2 hprod hFz hGz
  rw [hadd, Pi.add_apply, separableKernel, separableKernel, hs1, hs2, separableKernel, hprod, hFz,
    hGz, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_add]
  have h11 : ((IntervalLinfty.adjoint F₁ z.1).comp (euclidProjLeft (m₁ := r₁) (m₂ := r₂))).comp
      ((euclidInclLeft (m₁ := r₁) (m₂ := r₂)).comp (G₁ z.2)) =
      (IntervalLinfty.adjoint F₁ z.1).comp (G₁ z.2) := by
    rw [ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (euclidProjLeft (m₁ := r₁) (m₂ := r₂)),
      euclidProjLeft_comp_euclidInclLeft, ContinuousLinearMap.id_comp]
  have h12 : ((IntervalLinfty.adjoint F₁ z.1).comp (euclidProjLeft (m₁ := r₁) (m₂ := r₂))).comp
      ((euclidInclRight (m₁ := r₁) (m₂ := r₂)).comp (G₂ z.2)) = 0 := by
    rw [ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (euclidProjLeft (m₁ := r₁) (m₂ := r₂)),
      euclidProjLeft_comp_euclidInclRight, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  have h21 : ((IntervalLinfty.adjoint F₂ z.1).comp (euclidProjRight (m₁ := r₁) (m₂ := r₂))).comp
      ((euclidInclLeft (m₁ := r₁) (m₂ := r₂)).comp (G₁ z.2)) = 0 := by
    rw [ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (euclidProjRight (m₁ := r₁) (m₂ := r₂)),
      euclidProjRight_comp_euclidInclLeft, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  have h22 : ((IntervalLinfty.adjoint F₂ z.1).comp (euclidProjRight (m₁ := r₁) (m₂ := r₂))).comp
      ((euclidInclRight (m₁ := r₁) (m₂ := r₂)).comp (G₂ z.2)) =
      (IntervalLinfty.adjoint F₂ z.1).comp (G₂ z.2) := by
    rw [ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (euclidProjRight (m₁ := r₁) (m₂ := r₂)),
      euclidProjRight_comp_euclidInclRight, ContinuousLinearMap.id_comp]
  rw [h11, h12, h21, h22, add_zero, zero_add]

/-- Difference of two separable kernels is separable. -/
theorem isSeparableKernel_sub {a b : ℝ} {p q : ℕ} {R₁ R₂ : IntervalLinfty2 a b p q}
    (hR₁ : IsSeparableKernel R₁) (hR₂ : IsSeparableKernel R₂) :
    IsSeparableKernel (R₁ - R₂) := by
  rw [sub_eq_add_neg]
  exact isSeparableKernel_add hR₁ (isSeparableKernel_neg hR₂)

/-! ### Volterra integral operators and 3-PI operators $\mathcal{P}_{\{R_i\}}$ -/

private def oneVec1 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private def oneIntervalL2 (a b : ℝ) : IntervalL2 a b 1 :=
  MemLp.toLp (fun _ : ℝ ↦ oneVec1) (memLp_const oneVec1)

private lemma coeFn_oneIntervalL2 (a b : ℝ) :
    (oneIntervalL2 a b : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun _ ↦ oneVec1 :=
  MemLp.coeFn_toLp (memLp_const oneVec1)

private lemma integral_norm_le_const_mul_norm {a b : ℝ} {q : ℕ} (v : IntervalL2 a b q) :
    ∫ θ in Set.Ioo a b, ‖v θ‖ ≤ ‖oneIntervalL2 a b‖ * ‖v‖ := by
  have hv_norm_mem :
      MemLp (fun θ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ‖v θ‖)) 2 (volume.restrict (Set.Ioo a b)) := by
    have hmeas : AEStronglyMeasurable (fun θ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ‖v θ‖))
        (volume.restrict (Set.Ioo a b)) :=
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun _ : Fin 1 ↦ continuous_norm)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable v)
    refine (Lp.memLp v).mono hmeas (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq (norm_nonneg (v θ)), le_refl]
  let vN : IntervalL2 a b 1 := hv_norm_mem.toLp _
  have hvN_norm : ‖vN‖ = ‖v‖ := by
    simp only [vN, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable vN) (Lp.aestronglyMeasurable v) ?_
    filter_upwards [MemLp.coeFn_toLp hv_norm_mem] with θ hθ
    rw [hθ, PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq (norm_nonneg (v θ))]
  have hinner : ∫ θ in Set.Ioo a b, ‖v θ‖ = inner ℝ (oneIntervalL2 a b) vN := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have h2 : (vN : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[volume.restrict (Set.Ioo a b)]
        fun θ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ‖v θ‖) := MemLp.coeFn_toLp _
    filter_upwards [coeFn_oneIntervalL2 a b, h2] with θ h1θ h2θ
    rw [h1θ, h2θ, oneVec1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  rw [hinner, ← hvN_norm]
  exact real_inner_le_norm (oneIntervalL2 a b) vN

private lemma kernel_apply_aestronglyMeasurable {a b : ℝ} {p q : ℕ}
    (R : IntervalLinfty2 a b p q) (v : IntervalL2 a b q) :
    AEStronglyMeasurable (fun z : ℝ × ℝ ↦ R z (v z.2))
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
  have hcont : Continuous
      (fun u : (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) ×
        EuclideanSpace ℝ (Fin q) ↦ u.1 u.2) :=
    isBoundedBilinearMap_apply.continuous
  exact hcont.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable R).prodMk (Lp.aestronglyMeasurable v).comp_snd)

private lemma slice_integrable_of_kernel {a b : ℝ} {p q : ℕ}
    (R : IntervalLinfty2 a b p q) (v : IntervalL2 a b q) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      Integrable (fun θ ↦ S.indicator (fun z ↦ R z (v z.2)) (s, θ))
        (volume.restrict (Set.Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  have hmeas_prod : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ S.indicator (fun z ↦ R z (v z.2)) z)
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) :=
    (kernel_apply_aestronglyMeasurable R v).indicator hS
  filter_upwards [hmeas_prod.prodMk_left,
    Measure.ae_ae_of_ae_prod (lp_top_ae_norm_le R)] with s hs_meas hs_norm
  have hb : Integrable (fun θ ↦ ‖R‖ * ‖v θ‖) (volume.restrict (Set.Ioo a b)) :=
    ((Lp.memLp v).norm.integrable one_le_two).const_mul ‖R‖
  refine hb.mono' hs_meas ?_
  filter_upwards [hs_norm] with θ hθ
  by_cases hmem : (s, θ) ∈ S
  · simp only [hmem, Set.indicator_of_mem]
    exact le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))
  · simp only [hmem, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

private def volterraKernelFun {a b : ℝ} {p q : ℕ} (S : Set (ℝ × ℝ))
    (R : IntervalLinfty2 a b p q) (v : IntervalL2 a b q) (s : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  ∫ θ in Set.Ioo a b, S.indicator (fun z ↦ R z (v z.2)) (s, θ)

private lemma volterraKernelFun_ae_le {a b : ℝ} {p q : ℕ} (S : Set (ℝ × ℝ))
    (R : IntervalLinfty2 a b p q) (v : IntervalL2 a b q) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      ‖volterraKernelFun S R v s‖ ≤ ‖R‖ * (‖oneIntervalL2 a b‖ * ‖v‖) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (lp_top_ae_norm_le R)] with s hsR
  calc
    ‖volterraKernelFun S R v s‖
        ≤ ∫ θ in Set.Ioo a b, ‖S.indicator (fun z ↦ R z (v z.2)) (s, θ)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ θ in Set.Ioo a b, ‖R‖ * ‖v θ‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((Lp.memLp v).norm.integrable one_le_two).const_mul ‖R‖) ?_
          filter_upwards [hsR] with θ hθ
          by_cases hmem : (s, θ) ∈ S
          · simp only [hmem, Set.indicator_of_mem]
            exact le_trans (ContinuousLinearMap.le_opNorm _ _)
              (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))
          · simp only [hmem, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
            exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    _ = ‖R‖ * ∫ θ in Set.Ioo a b, ‖v θ‖ := integral_const_mul _ _
    _ ≤ ‖R‖ * (‖oneIntervalL2 a b‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_le_const_mul_norm v) (norm_nonneg _)

private lemma volterraKernelFun_memLp {a b : ℝ} {p q : ℕ} (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) (R : IntervalLinfty2 a b p q) (v : IntervalL2 a b q) :
    MemLp (volterraKernelFun S R v) 2 (volume.restrict (Set.Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  have hker_meas : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ S.indicator (fun z ↦ R z (v z.2)) z)
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) :=
    (kernel_apply_aestronglyMeasurable R v).indicator hS
  have hmeas : AEStronglyMeasurable (volterraKernelFun S R v) (volume.restrict (Set.Ioo a b)) :=
    hker_meas.integral_prod_right'
  exact (memLp_top_of_bound hmeas _ (volterraKernelFun_ae_le S R v)).mono_exponent le_top

private def volterraKernelCLM {a b : ℝ} {p q : ℕ} (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) (R : IntervalLinfty2 a b p q) :
    IntervalL2 a b q →L[ℝ] IntervalL2 a b p :=
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  LinearMap.mkContinuous
    { toFun := fun v ↦ (volterraKernelFun_memLp S hS R v).toLp _
      map_add' := fun u v ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [MemLp.coeFn_toLp (volterraKernelFun_memLp S hS R (u + v)),
          Lp.coeFn_add ((volterraKernelFun_memLp S hS R u).toLp _)
            ((volterraKernelFun_memLp S hS R v).toLp _),
          MemLp.coeFn_toLp (volterraKernelFun_memLp S hS R u),
          MemLp.coeFn_toLp (volterraKernelFun_memLp S hS R v),
          slice_integrable_of_kernel R u S hS,
          slice_integrable_of_kernel R v S hS] with s h1 h2 h3 h4 hint_u hint_v
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [volterraKernelFun]
        rw [← integral_add hint_u hint_v]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with θ hθ
        by_cases hmem : (s, θ) ∈ S
        · simp only [hmem, Set.indicator_of_mem, hθ, Pi.add_apply, map_add]
        · simp only [hmem, not_false_eq_true, Set.indicator_of_notMem, add_zero]
      map_smul' := fun c v ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [MemLp.coeFn_toLp (volterraKernelFun_memLp S hS R (c • v)),
          Lp.coeFn_smul c ((volterraKernelFun_memLp S hS R v).toLp _),
          MemLp.coeFn_toLp (volterraKernelFun_memLp S hS R v)] with s h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        simp only [volterraKernelFun, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c v] with θ hθ
        by_cases hmem : (s, θ) ∈ S
        · simp only [hmem, Set.indicator_of_mem, hθ, Pi.smul_apply, map_smul]
        · simp only [hmem, not_false_eq_true, Set.indicator_of_notMem, smul_zero] }
    (‖R‖ * ‖oneIntervalL2 a b‖ * ‖oneIntervalL2 a b‖)
    (fun v ↦ by
      let C : ℝ := ‖R‖ * (‖oneIntervalL2 a b‖ * ‖v‖)
      have hC_nonneg : 0 ≤ C :=
        mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
          ‖((volterraKernelFun_memLp S hS R v).toLp _) s‖ ≤ C * ‖(oneIntervalL2 a b) s‖ := by
        have h1 := MemLp.coeFn_toLp (volterraKernelFun_memLp S hS R v)
        filter_upwards [h1, coeFn_oneIntervalL2 a b, volterraKernelFun_ae_le S R v] with
          s hs1 hs2 hs3
        rw [hs1, hs2]
        have hnorm1 : ‖oneVec1‖ = 1 := by
          simp [oneVec1, EuclideanSpace.norm_eq]
        rw [hnorm1, mul_one]
        exact hs3
      have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (Lp.aestronglyMeasurable ((volterraKernelFun_memLp S hS R v).toLp _)) hae 2
      have hnorm_real : ‖(volterraKernelFun_memLp S hS R v).toLp _‖ ≤
          C * ‖oneIntervalL2 a b‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have hle := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (oneIntervalL2 a b))) hnorm
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nonneg] at hle
      calc
        ‖(volterraKernelFun_memLp S hS R v).toLp _‖ ≤ C * ‖oneIntervalL2 a b‖ := hnorm_real
        _ = ‖R‖ * ‖oneIntervalL2 a b‖ * ‖oneIntervalL2 a b‖ * ‖v‖ := by
              simp only [C]
              ring)

/-- Lower Volterra integral operator
$(\mathcal{V}_1 \mathbf{v})(s) = \int_a^s R_1(s, \theta)\mathbf{v}(\theta)\,d\theta$
as a bounded linear map $L_2^q[a, b] \to L_2^p[a, b]$. -/
def volterraLowerCLM {a b : ℝ} {p q : ℕ} (R₁ : IntervalLinfty2 a b p q) :
    IntervalL2 a b q →L[ℝ] IntervalL2 a b p :=
  volterraKernelCLM {z : ℝ × ℝ | z.2 < z.1}
    (isOpen_lt continuous_snd continuous_fst).measurableSet R₁

/-- Almost-everywhere evaluation of `volterraLowerCLM R₁ v` on `(a, b)` for `a ≤ b`. -/
theorem coeFn_volterraLowerCLM {a b : ℝ} {p q : ℕ}
    (R₁ : IntervalLinfty2 a b p q) (v : IntervalL2 a b q) :
    (volterraLowerCLM R₁ v : ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[
      volume.restrict (Set.Ioo a b)]
      fun s ↦ ∫ θ in a..s, R₁ (s, θ) (v θ) := by
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 < z.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  filter_upwards [MemLp.coeFn_toLp (volterraKernelFun_memLp S hS R₁ v),
    ae_restrict_mem measurableSet_Ioo] with s hs hmem
  rw [volterraLowerCLM, volterraKernelCLM, LinearMap.mkContinuous_apply]
  change ((volterraKernelFun_memLp S hS R₁ v).toLp _) s = _
  rw [hs, volterraKernelFun, intervalIntegral.integral_of_le hmem.1.le,
    integral_Ioc_eq_integral_Ioo]
  have hslice :
      (Set.Ioo a b).indicator (fun θ ↦ S.indicator (fun z ↦ R₁ z (v z.2)) (s, θ)) =
      (Set.Ioo a s).indicator (fun θ ↦ R₁ (s, θ) (v θ)) := by
    funext θ
    by_cases ha : a < θ
    · by_cases hlt : θ < s
      · have hθb : θ < b := lt_trans hlt hmem.2
        simp [Set.indicator_of_mem, Set.mem_Ioo, S, ha, hlt, hθb]
      · simp [Set.indicator_of_notMem, Set.mem_Ioo, S, ha, hlt]
    · simp [Set.indicator_of_notMem, Set.mem_Ioo, S, ha]
  rw [← integral_indicator measurableSet_Ioo, hslice, integral_indicator measurableSet_Ioo]

/-- Upper Volterra integral operator
$(\mathcal{V}_2 \mathbf{v})(s) = \int_s^b R_2(s, \theta)\mathbf{v}(\theta)\,d\theta$
as a bounded linear map $L_2^q[a, b] \to L_2^p[a, b]$. -/
def volterraUpperCLM {a b : ℝ} {p q : ℕ} (R₂ : IntervalLinfty2 a b p q) :
    IntervalL2 a b q →L[ℝ] IntervalL2 a b p :=
  volterraKernelCLM {z : ℝ × ℝ | z.1 < z.2}
    (isOpen_lt continuous_fst continuous_snd).measurableSet R₂

/-- Almost-everywhere evaluation of `volterraUpperCLM R₂ v` on `(a, b)` for `a ≤ b`. -/
theorem coeFn_volterraUpperCLM {a b : ℝ} {p q : ℕ}
    (R₂ : IntervalLinfty2 a b p q) (v : IntervalL2 a b q) :
    (volterraUpperCLM R₂ v : ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[
      volume.restrict (Set.Ioo a b)]
      fun s ↦ ∫ θ in s..b, R₂ (s, θ) (v θ) := by
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 < z.2}
  have hS : MeasurableSet S := (isOpen_lt continuous_fst continuous_snd).measurableSet
  filter_upwards [MemLp.coeFn_toLp (volterraKernelFun_memLp S hS R₂ v),
    ae_restrict_mem measurableSet_Ioo] with s hs hmem
  rw [volterraUpperCLM, volterraKernelCLM, LinearMap.mkContinuous_apply]
  change ((volterraKernelFun_memLp S hS R₂ v).toLp _) s = _
  rw [hs, volterraKernelFun, intervalIntegral.integral_of_le hmem.2.le,
    integral_Ioc_eq_integral_Ioo]
  have hslice :
      (Set.Ioo a b).indicator (fun θ ↦ S.indicator (fun z ↦ R₂ z (v z.2)) (s, θ)) =
      (Set.Ioo s b).indicator (fun θ ↦ R₂ (s, θ) (v θ)) := by
    funext θ
    by_cases hb : θ < b
    · by_cases hlt : s < θ
      · have haθ : a < θ := lt_trans hmem.1 hlt
        simp [Set.indicator_of_mem, Set.mem_Ioo, S, hb, hlt, haθ]
      · simp [Set.indicator_of_notMem, Set.mem_Ioo, S, hb, hlt]
    · simp [Set.indicator_of_notMem, Set.mem_Ioo, S, hb]
  rw [← integral_indicator measurableSet_Ioo, hslice, integral_indicator measurableSet_Ioo]

/-- The 3-PI operator $\mathcal{P}_{\{R_i\}} \in \mathcal{L}(L_2^q[a, b], L_2^p[a, b])$
parameterized by $(R_0, R_1, R_2)$:
$$(\mathcal{P}_{\{R_i\}}\mathbf{v})(s) = R_0(s)\mathbf{v}(s) +
\int_a^s R_1(s, \theta)\mathbf{v}(\theta)\,d\theta +
\int_s^b R_2(s, \theta)\mathbf{v}(\theta)\,d\theta.$$ -/
def threePIOp {a b : ℝ} {p q : ℕ} (R₀ : IntervalLinfty a b p q)
    (R₁ R₂ : IntervalLinfty2 a b p q) : IntervalL2 a b q →L[ℝ] IntervalL2 a b p :=
  IntervalLinfty.mulCLM R₀ + volterraLowerCLM R₁ + volterraUpperCLM R₂

/-- Almost-everywhere evaluation of `threePIOp R₀ R₁ R₂ v` on `(a, b)` for `a ≤ b`. -/
theorem coeFn_threePIOp {a b : ℝ} {p q : ℕ}
    (R₀ : IntervalLinfty a b p q) (R₁ R₂ : IntervalLinfty2 a b p q)
    (v : IntervalL2 a b q) :
    (threePIOp R₀ R₁ R₂ v : ℝ → EuclideanSpace ℝ (Fin p)) =ᵐ[
      volume.restrict (Set.Ioo a b)]
      fun s ↦ R₀ s (v s) + (∫ θ in a..s, R₁ (s, θ) (v θ)) +
        ∫ θ in s..b, R₂ (s, θ) (v θ) := by
  rw [threePIOp, add_apply, add_apply]
  filter_upwards [Lp.coeFn_add (IntervalLinfty.mulCLM R₀ v + volterraLowerCLM R₁ v)
      (volterraUpperCLM R₂ v),
    Lp.coeFn_add (IntervalLinfty.mulCLM R₀ v) (volterraLowerCLM R₁ v),
    IntervalLinfty.coeFn_mulCLM R₀ v,
    coeFn_volterraLowerCLM R₁ v,
    coeFn_volterraUpperCLM R₂ v] with s h1 h2 hm hl hu
  rw [h1, Pi.add_apply, h2, Pi.add_apply, hm, hl, hu]

private lemma volterraLowerCLM_zero {a b : ℝ} {p q : ℕ} :
    volterraLowerCLM (0 : IntervalLinfty2 a b p q) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext_iff.mpr
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hzero : ∀ᵐ s ∂μ, ∀ᵐ θ ∂μ,
      (0 : IntervalLinfty2 a b p q) (s, θ) = 0 :=
    Measure.ae_ae_of_ae_prod (Lp.coeFn_zero _ ∞ (μ.prod μ))
  filter_upwards [coeFn_volterraLowerCLM (0 : IntervalLinfty2 a b p q) v,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin p)) 2 μ, hzero,
    ae_restrict_mem measurableSet_Ioo] with s hs hz h0s hmem
  rw [hs, zero_apply, hz, Pi.zero_apply]
  have hint : ∫ θ in a..s, (0 : IntervalLinfty2 a b p q) (s, θ) (v θ) =
      ∫ _θ in a..s, (0 : EuclideanSpace ℝ (Fin p)) := by
    rw [intervalIntegral.integral_of_le hmem.1.le, intervalIntegral.integral_of_le hmem.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hsub : Set.Ioo a s ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo le_rfl hmem.2.le
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset hsub h0s)] with θ hθ hmemθ
    rw [hθ hmemθ]
    simp
  rw [hint, intervalIntegral.integral_zero]

private lemma volterraUpperCLM_zero {a b : ℝ} {p q : ℕ} :
    volterraUpperCLM (0 : IntervalLinfty2 a b p q) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext_iff.mpr
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hzero : ∀ᵐ s ∂μ, ∀ᵐ θ ∂μ,
      (0 : IntervalLinfty2 a b p q) (s, θ) = 0 :=
    Measure.ae_ae_of_ae_prod (Lp.coeFn_zero _ ∞ (μ.prod μ))
  filter_upwards [coeFn_volterraUpperCLM (0 : IntervalLinfty2 a b p q) v,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin p)) 2 μ, hzero,
    ae_restrict_mem measurableSet_Ioo] with s hs hz h0s hmem
  rw [hs, zero_apply, hz, Pi.zero_apply]
  have hint : ∫ θ in s..b, (0 : IntervalLinfty2 a b p q) (s, θ) (v θ) =
      ∫ _θ in s..b, (0 : EuclideanSpace ℝ (Fin p)) := by
    rw [intervalIntegral.integral_of_le hmem.2.le, intervalIntegral.integral_of_le hmem.2.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hsub : Set.Ioo s b ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hmem.1.le le_rfl
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset hsub h0s)] with θ hθ hmemθ
    rw [hθ hmemθ]
    simp
  rw [hint, intervalIntegral.integral_zero]

/-- Predicate $\mathcal{P} \in [\Pi_3]_{p, q}$: $\mathcal{P} = \mathcal{P}_{\{R_i\}}$ for some
$R_0 \in L_\infty^{p \times q}[a, b]$ and separable kernels $R_1, R_2$. -/
def IsThreePIOp {a b : ℝ} {p q : ℕ}
    (P : IntervalL2 a b q →L[ℝ] IntervalL2 a b p) : Prop :=
  ∃ (R₀ : IntervalLinfty a b p q) (R₁ R₂ : IntervalLinfty2 a b p q),
    IsSeparableKernel R₁ ∧ IsSeparableKernel R₂ ∧ P = threePIOp R₀ R₁ R₂

/-- Unfolding equivalence for `IsThreePIOp`. -/
theorem isThreePIOp_iff {a b : ℝ} {p q : ℕ}
    (P : IntervalL2 a b q →L[ℝ] IntervalL2 a b p) :
    IsThreePIOp P ↔
      ∃ (R₀ : IntervalLinfty a b p q) (R₁ R₂ : IntervalLinfty2 a b p q),
        IsSeparableKernel R₁ ∧ IsSeparableKernel R₂ ∧ P = threePIOp R₀ R₁ R₂ := by
  unfold IsThreePIOp
  rfl

/-- Predicate $\mathcal{P} \in [\Pi_3]_{n, n}^+$ of positive definite 3-PI operators. -/
def IsPosDefThreePIOp {a b : ℝ} {n : ℕ}
    (P : IntervalL2 a b n →L[ℝ] IntervalL2 a b n) : Prop :=
  IsThreePIOp P ∧ ∀ x : IntervalL2 a b n, x ≠ 0 → 0 < inner ℝ x (P x)

/-- Unfolding equivalence for `IsPosDefThreePIOp`. -/
theorem isPosDefThreePIOp_iff {a b : ℝ} {n : ℕ}
    (P : IntervalL2 a b n →L[ℝ] IntervalL2 a b n) :
    IsPosDefThreePIOp P ↔
      IsThreePIOp P ∧ ∀ x : IntervalL2 a b n, x ≠ 0 → 0 < inner ℝ x (P x) := by
  unfold IsPosDefThreePIOp
  rfl

/-- Any `threePIOp R₀ R₁ R₂` with separable kernels `R₁, R₂` belongs to $[\Pi_3]_{p, q}$. -/
theorem isThreePIOp_threePIOp {a b : ℝ} {p q : ℕ} (R₀ : IntervalLinfty a b p q)
    {R₁ R₂ : IntervalLinfty2 a b p q}
    (h₁ : IsSeparableKernel R₁) (h₂ : IsSeparableKernel R₂) :
    IsThreePIOp (threePIOp R₀ R₁ R₂) :=
  ⟨R₀, R₁, R₂, h₁, h₂, rfl⟩

/-- The zero operator belongs to $[\Pi_3]_{p, q}$. -/
theorem isThreePIOp_zero (a b : ℝ) (p q : ℕ) :
    IsThreePIOp (0 : IntervalL2 a b q →L[ℝ] IntervalL2 a b p) := by
  refine ⟨0, 0, 0, isSeparableKernel_zero, isSeparableKernel_zero, ?_⟩
  rw [threePIOp, IntervalLinfty.mulCLM_zero, volterraLowerCLM_zero, volterraUpperCLM_zero,
    add_zero, add_zero]

/-- The identity operator on $L_2^n[a, b]$ belongs to $[\Pi_3]_{n, n}$. -/
theorem isThreePIOp_id (a b : ℝ) (n : ℕ) :
    IsThreePIOp (ContinuousLinearMap.id ℝ (IntervalL2 a b n)) := by
  refine ⟨IntervalLinfty.const a b (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))),
    0, 0, isSeparableKernel_zero, isSeparableKernel_zero, ?_⟩
  rw [threePIOp, IntervalLinfty.mulCLM_const, volterraLowerCLM_zero, volterraUpperCLM_zero,
    add_zero, add_zero]
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext_iff.mpr
  exact ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).coeFn_compLpL v).symm

/-- The identity operator on $L_2^n[a, b]$ belongs to $[\Pi_3]_{n, n}^+$. -/
theorem isPosDefThreePIOp_id (a b : ℝ) (n : ℕ) :
    IsPosDefThreePIOp (ContinuousLinearMap.id ℝ (IntervalL2 a b n)) := by
  refine ⟨isThreePIOp_id a b n, fun x hx ↦ ?_⟩
  rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hx)

/-! ### $\mathcal{T}$-seminorm and Partial Integral Equation (PIE) solutions -/

/-- The $\mathcal{T}$-seminorm $\|\mathbf{x}_f\|_{\mathcal{T}} :=
\|\mathcal{T}\mathbf{x}_f\|_{L_2}$. -/
def tSeminorm {a b : ℝ} {n : ℕ} (T : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf : IntervalL2 a b n) : ℝ :=
  ‖T xf‖

/-- Nonnegativity of `tSeminorm`. -/
theorem tSeminorm_nonneg {a b : ℝ} {n : ℕ} (T : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf : IntervalL2 a b n) : 0 ≤ tSeminorm T xf :=
  norm_nonneg _

/-- Triangle inequality for `tSeminorm`. -/
theorem tSeminorm_add_le {a b : ℝ} {n : ℕ} (T : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf yf : IntervalL2 a b n) :
    tSeminorm T (xf + yf) ≤ tSeminorm T xf + tSeminorm T yf := by
  simp only [tSeminorm, map_add]
  exact norm_add_le _ _

/-- Positive homogeneity of `tSeminorm`. -/
theorem tSeminorm_smul {a b : ℝ} {n : ℕ} (T : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (c : ℝ) (xf : IntervalL2 a b n) :
    tSeminorm T (c • xf) = |c| * tSeminorm T xf := by
  simp only [tSeminorm, map_smul, norm_smul, Real.norm_eq_abs]

/-- Fréchet differentiability of $\mathbf{x}_f : \mathbb{R} \to L_2^n[a, b]$ with respect to the
$\mathcal{T}$-seminorm $\|\mathbf{x}_f\|_{\mathcal{T}} = \|\mathcal{T}\mathbf{x}_f\|_{L_2}$ at
time $t$ with derivative $\dot{\mathbf{x}}_f = \text{dxf}$. -/
def HasTDerivAt {a b : ℝ} {n : ℕ} (T : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf : ℝ → IntervalL2 a b n) (dxf : IntervalL2 a b n) (t : ℝ) : Prop :=
  HasDerivAt (fun τ ↦ T (xf τ)) (T dxf) t

/-- Unfolding equivalence for `HasTDerivAt`. -/
theorem HasTDerivAt_iff {a b : ℝ} {n : ℕ} (T : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf : ℝ → IntervalL2 a b n) (dxf : IntervalL2 a b n) (t : ℝ) :
    HasTDerivAt T xf dxf t ↔ HasDerivAt (fun τ ↦ T (xf τ)) (T dxf) t :=
  Iff.rfl

/-- Characterization of `HasTDerivAt` directly via the $\mathcal{T}$-seminorm remainder. -/
theorem hasTDerivAt_iff_tSeminorm {a b : ℝ} {n : ℕ}
    (T : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf : ℝ → IntervalL2 a b n) (dxf : IntervalL2 a b n) (t : ℝ) :
    HasTDerivAt T xf dxf t ↔
      Asymptotics.IsLittleO (nhds (0 : ℝ))
        (fun h : ℝ ↦ tSeminorm T (xf (t + h) - xf t - h • dxf)) id := by
  rw [HasTDerivAt_iff, hasDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : ℝ ↦ tSeminorm T (xf (t + h) - xf t - h • dxf)) =
      fun h : ℝ ↦ ‖T (xf (t + h)) - T (xf t) - h • T dxf‖ := by
    funext h
    simp only [tSeminorm, map_sub, map_smul]
  rw [heq]
  exact Asymptotics.isLittleO_norm_left.symm

/-- Fréchet differentiability within `s : Set ℝ` of $\mathbf{x}_f : \mathbb{R} \to L_2^n[a, b]$
with respect to the $\mathcal{T}$-seminorm at time $t$. -/
def HasTDerivWithinAt {a b : ℝ} {n : ℕ} (T : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf : ℝ → IntervalL2 a b n) (dxf : IntervalL2 a b n) (s : Set ℝ) (t : ℝ) : Prop :=
  HasDerivWithinAt (fun τ ↦ T (xf τ)) (T dxf) s t

/-- Unfolding equivalence for `HasTDerivWithinAt`. -/
theorem hasTDerivWithinAt_iff {a b : ℝ} {n : ℕ} (T : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf : ℝ → IntervalL2 a b n) (dxf : IntervalL2 a b n) (s : Set ℝ) (t : ℝ) :
    HasTDerivWithinAt T xf dxf s t ↔ HasDerivWithinAt (fun τ ↦ T (xf τ)) (T dxf) s t :=
  Iff.rfl

/-- Solution triple $(\mathbf{x}_f, \dot{\mathbf{x}}_f)$ to the PIE
$\mathcal{T}\dot{\mathbf{x}}_f(t) = \mathcal{A}\mathbf{x}_f(t)$ with initial condition
$\mathbf{x}_f(0) = \mathbf{x}_f^0 \in L_2^n[a, b]$. -/
structure IsPIESolution {a b : ℝ} {n : ℕ}
    (T A : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf0 : IntervalL2 a b n) (xf dxf : ℝ → IntervalL2 a b n) : Prop where
  /-- Initial condition $\mathbf{x}_f(0) = \mathbf{x}_f^0$. -/
  ic : xf 0 = xf0
  /-- Almost-everywhere $\mathcal{T}$-differentiability on $\mathbb{R}_+ = [0, \infty)$. -/
  ae_diff : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), HasTDerivAt T xf (dxf t) t
  /-- Almost-everywhere PIE identity $\mathcal{T}\dot{\mathbf{x}}_f(t) = \mathcal{A}\mathbf{x}_f(t)$
  on $\mathbb{R}_+ = [0, \infty)$. -/
  ae_eq : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), T (dxf t) = A (xf t)

/-- Existence form of `IsPIESolution`: $\mathbf{x}_f$ satisfies the PIE defined by
$\{\mathcal{T}, \mathcal{A}\}$ with initial condition $\mathbf{x}_f^0$. -/
def SatisfiesPIE {a b : ℝ} {n : ℕ}
    (T A : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf0 : IntervalL2 a b n) (xf : ℝ → IntervalL2 a b n) : Prop :=
  ∃ dxf : ℝ → IntervalL2 a b n, IsPIESolution T A xf0 xf dxf

/-- Unfolding equivalence for `SatisfiesPIE`. -/
theorem satisfiesPIE_iff {a b : ℝ} {n : ℕ}
    (T A : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf0 : IntervalL2 a b n) (xf : ℝ → IntervalL2 a b n) :
    SatisfiesPIE T A xf0 xf ↔ ∃ dxf : ℝ → IntervalL2 a b n, IsPIESolution T A xf0 xf dxf :=
  Iff.rfl

/-- Classical (everywhere differentiable within $[0, \infty)$) PIE solution used in Lyapunov
stability analysis. -/
structure IsClassicalPIESolution {a b : ℝ} {n : ℕ}
    (T A : IntervalL2 a b n →L[ℝ] IntervalL2 a b n)
    (xf0 : IntervalL2 a b n) (xf dxf : ℝ → IntervalL2 a b n) : Prop where
  /-- Initial condition $\mathbf{x}_f(0) = \mathbf{x}_f^0$. -/
  ic : xf 0 = xf0
  /-- Everywhere $\mathcal{T}$-differentiability within $[0, \infty)$ on $[0, \infty)$. -/
  everywhere_diff : ∀ t : ℝ, 0 ≤ t → HasTDerivWithinAt T xf (dxf t) (Set.Ici (0 : ℝ)) t
  /-- Everywhere PIE identity $\mathcal{T}\dot{\mathbf{x}}_f(t) = \mathcal{A}\mathbf{x}_f(t)$
  on $[0, \infty)$. -/
  everywhere_eq : ∀ t : ℝ, 0 ≤ t → T (dxf t) = A (xf t)

end Papers.arxiv_2212_08119
