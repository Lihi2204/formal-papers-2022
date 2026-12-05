module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Shambhavi Singh, Xianfu
   Wang, "On Carlier's inequality", arXiv:2206.14872 (v1), https://arxiv.org/abs/2206.14872.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14872.CarlierDuality

/-!
# Asymptotic Behaviour of Carlier's Bound

Formalization under standard Lean axioms of Section 5 (*Asymptotic behaviour*,
) of Heinz H. Bauschke, Shambhavi Singh, and Xianfu Wang,
*On Carlier's inequality* (`arXiv:2206.14872v1`). On a real Hilbert space $X$, we analyze the
small-step ($\gamma \to 0^+$) and large-step ($\gamma \to +\infty$) limits of Carlier's bound
$C_{A,\gamma}(x, x^*) = \gamma^{-1} \|x - J_{\gamma A}(x + \gamma x^*)\|^2$ for maximally monotone
$A : X \rightrightarrows X$, prove the effective-domain inclusion for
$\sup_{\gamma > 0} C_{A,\gamma}$, and specialize to convex subdifferentials on $\Gamma_0(X)$.

## Main declarations

- **Resolvent estimate and Yosida decomposition**: `norm_resolvent_sub_resolvent_add_smul_le`,
  `infDist_closure_effectiveDomain_sq_div_le_carlierBound`, `norm_sub_resolvent_add_smul_sq`,
  `carlierBound_eq_yosidaApprox`.
- **Small-step and large-step limits**: `tendsto_carlierBound_nhdsGT_zero_atTop`,
  `tendsto_coe_carlierBound_nhdsGT_zero_top`, `tendsto_carlierBound_nhdsGT_zero`,
  `tendsto_coe_carlierBound_nhdsGT_zero`, `tendsto_carlierBound_atTop_atTop`,
  `tendsto_coe_carlierBound_atTop_top`, `tendsto_carlierBound_atTop_zero`,
  `tendsto_coe_carlierBound_atTop_zero`.
- **Supremum Carlier bound**: `supCarlierBound`, `supCarlierBound_def`, `supCarlierBound_apply`,
  `le_supCarlierBound`, `supCarlierBound_le_iff`, `supCarlierBound_nonneg`, `supCarlierBound_opInv`,
  `supCarlierBound_le_fitzpatrick_sub_inner`, `supCarlierBound_eq_zero_iff`,
  `supCarlierBound_eq_top_of_notMem_closure_effectiveDomain`,
  `supCarlierBound_eq_top_of_notMem_closure_operatorRange`, `dom_supCarlierBound_subset`,
  `dom_fitzpatrick_subset_dom_supCarlierBound`.
- **Subdifferential specializations & witness**: `closure_effectiveDomain_subdifferential_eq`,
  `closure_operatorRange_subdifferential_eq`, `supCarlierBound_subdifferential_le_fenchelYoungGap`,
  `tendsto_carlierBound_subdifferential_nhdsGT_zero_atTop`,
  `tendsto_coe_carlierBound_subdifferential_nhdsGT_zero_top`,
  `tendsto_carlierBound_subdifferential_nhdsGT_zero_atTop_of_notMem_closure_dom`,
  `tendsto_coe_carlierBound_subdifferential_nhdsGT_zero_top_of_notMem_closure_dom`,
  `tendsto_carlierBound_subdifferential_nhdsGT_zero`,
  `tendsto_coe_carlierBound_subdifferential_nhdsGT_zero`,
  `tendsto_carlierBound_subdifferential_atTop_atTop`,
  `tendsto_coe_carlierBound_subdifferential_atTop_top`,
  `tendsto_carlierBound_subdifferential_atTop_zero`,
  `tendsto_coe_carlierBound_subdifferential_atTop_zero`,
  `dom_supCarlierBound_subdifferential_subset`,
  `exists_infiniteDimensional_carlierBound_asymptotics_witness`.

## Source correspondence

- `main.tex`, Section 5:
   (`norm_resolvent_sub_resolvent_add_smul_le`),
  (`norm_sub_resolvent_add_smul_sq`, `carlierBound_eq_yosidaApprox`), Theorem 5.1, Corollary
  5.2, and Corollary 5.3 (`supCarlierBound`, `dom_supCarlierBound_subset`).

## Formalization Notes

None. -/

@[expose] public section
open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2206_14872

private lemma tendsto_coe_ereal_atTop : Tendsto ((↑) : ℝ → EReal) atTop (𝓝 ⊤) :=
  tendsto_order.mpr ⟨fun y hy ↦ by
    induction y with
    | bot => exact Eventually.of_forall EReal.bot_lt_coe
    | coe r => exact (eventually_gt_atTop r).mono fun _ hx ↦ EReal.coe_lt_coe_iff.mpr hx
    | top => exact absurd hy (lt_irrefl ⊤), fun _ hy ↦ absurd hy (not_lt_of_ge le_top)⟩

/-! ### Section 5.1: Distance Lower Bound, Resolvent Estimate, and Yosida Identity -/

section YosidaDecomposition
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
/-- Distance-to-domain lower bound: $d_{\overline{\mathrm{dom}}\,A}(x)^2 / \gamma \le
C_{A,\gamma}(x, x^*)$ for maximally monotone $A$ on a real Hilbert space and $\gamma > 0$. -/
theorem infDist_closure_effectiveDomain_sq_div_le_carlierBound [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    Metric.infDist x (closure (MonotoneOperator.effectiveDomain A)) ^ 2 / γ ≤
      carlierBound A γ x xStar := by
  have hdist : Metric.infDist x (closure (MonotoneOperator.effectiveDomain A)) ≤
      ‖x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ := by
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (subset_closure
      (s := MonotoneOperator.effectiveDomain A) ⟨_, hA.sub_resolvent_mem hγ (x + γ • xStar)⟩)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ Metric.infDist_nonneg hdist 2) hγ.le
/-- Resolvent shift Lipschitz estimate: for maximally monotone $A$ on a real Hilbert space and
$\gamma > 0$, $\|J_{\gamma A}(x) - J_{\gamma A}(x + \gamma x^*)\| \le \gamma \|x^*\|$. -/
theorem norm_resolvent_sub_resolvent_add_smul_le [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    ‖MonotoneOperator.resolvent A γ x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ≤
      γ * ‖xStar‖ := by
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul,
    show x - (x + γ • xStar) = -(γ • xStar) by abel, norm_neg, norm_smul,
    Real.norm_of_nonneg hγ.le] using
    (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.dist_le_mul x (x + γ • xStar)
/-- Squared-norm expansion of $x - J_{\gamma A}(x + \gamma x^*)$ around $J_{\gamma A}(x)$:
$\|x - J_{\gamma A}(x + \gamma x^*)\|^2 = \|x - J_{\gamma A}(x)\|^2 +
\|J_{\gamma A}(x) - J_{\gamma A}(x + \gamma x^*)\|^2 +
2 \langle x - J_{\gamma A}(x), J_{\gamma A}(x) - J_{\gamma A}(x + \gamma x^*) \rangle$. -/
theorem norm_sub_resolvent_add_smul_sq (A : X → Set X) (γ : ℝ) (x xStar : X) :
    ‖x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ^ 2 =
      ‖x - MonotoneOperator.resolvent A γ x‖ ^ 2 +
        ‖MonotoneOperator.resolvent A γ x - MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ^ 2 +
        2 * ⟪x - MonotoneOperator.resolvent A γ x,
          MonotoneOperator.resolvent A γ x - MonotoneOperator.resolvent A γ (x + γ • xStar)⟫_ℝ := by
  rw [show x - MonotoneOperator.resolvent A γ (x + γ • xStar) =
    (x - MonotoneOperator.resolvent A γ x) +
      (MonotoneOperator.resolvent A γ x - MonotoneOperator.resolvent A γ (x + γ • xStar)) by abel,
    norm_add_sq_real]; ring
/-- Yosida approximation decomposition of the Carlier bound: for $\gamma > 0$,
$C_{A,\gamma}(x, x^*) = \gamma \|{}^\gamma A(x)\|^2 +
\gamma^{-1} \|J_{\gamma A}(x) - J_{\gamma A}(x + \gamma x^*)\|^2 +
2 \langle {}^\gamma A(x), J_{\gamma A}(x) - J_{\gamma A}(x + \gamma x^*) \rangle$. -/
theorem carlierBound_eq_yosidaApprox (A : X → Set X) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    carlierBound A γ x xStar =
      γ * ‖MonotoneOperator.yosidaApprox A γ x‖ ^ 2 +
        ‖MonotoneOperator.resolvent A γ x -
            MonotoneOperator.resolvent A γ (x + γ • xStar)‖ ^ 2 / γ +
        2 * ⟪MonotoneOperator.yosidaApprox A γ x,
          MonotoneOperator.resolvent A γ x - MonotoneOperator.resolvent A γ (x + γ • xStar)⟫_ℝ := by
  have hyos : x - MonotoneOperator.resolvent A γ x = γ • MonotoneOperator.yosidaApprox A γ x := by
    rw [MonotoneOperator.yosidaApprox_apply, smul_inv_smul₀ hγ.ne']
  rw [carlierBound_def, norm_sub_resolvent_add_smul_sq A γ x xStar, hyos, norm_smul,
    Real.norm_of_nonneg hγ.le, mul_pow, real_inner_smul_left]; field_simp [hγ.ne']
end YosidaDecomposition

/-! ### Section 5.2: Small-Step ($\gamma \to 0^+$) and Large-Step ($\gamma \to +\infty$) Limits -/

section AsymptoticLimits
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Small-step divergence of the Carlier bound outside the closed effective domain: for maximally
monotone $A$ on a real Hilbert space, if $x \notin \overline{\mathrm{dom}}\,A$, then
$\lim_{\gamma \to 0^+} C_{A,\gamma}(x, x^*) = +\infty$. -/
theorem tendsto_carlierBound_nhdsGT_zero_atTop {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {x : X}
    (hx : x ∉ closure (MonotoneOperator.effectiveDomain A)) (xStar : X) :
    Tendsto (fun γ : ℝ ↦ carlierBound A γ x xStar) (𝓝[>] 0) atTop := by
  obtain ⟨p₀, hp₀⟩ := hA.graph_nonempty
  let δ : ℝ := Metric.infDist x (closure (MonotoneOperator.effectiveDomain A))
  have hδ : 0 < δ := by
    change 0 < Metric.infDist x (closure (MonotoneOperator.effectiveDomain A))
    rw [Metric.infDist_closure]
    exact (Metric.infDist_pos_iff_notMem_closure
      (s := MonotoneOperator.effectiveDomain A) ⟨p₀.1, p₀.2, hp₀⟩).mp hx
  refine tendsto_atTop_mono' _ (f₁ := fun γ : ℝ ↦ δ ^ 2 / γ)
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hγ ↦
      infDist_closure_effectiveDomain_sq_div_le_carlierBound hA hγ x xStar) ?_
  simpa only [div_eq_mul_inv] using
    Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hδ) tendsto_inv_nhdsGT_zero
/-- Extended-real form of `tendsto_carlierBound_nhdsGT_zero_atTop`: if $A$ is maximally monotone on
a real Hilbert space and $x \notin \overline{\mathrm{dom}}\,A$, then
$(C_{A,\gamma}(x, x^*) : \overline{\mathbb{R}}) \to \top$ as $\gamma \to 0^+$. -/
theorem tendsto_coe_carlierBound_nhdsGT_zero_top {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {x : X}
    (hx : x ∉ closure (MonotoneOperator.effectiveDomain A)) (xStar : X) :
    Tendsto (fun γ : ℝ ↦ (carlierBound A γ x xStar : EReal)) (𝓝[>] 0) (𝓝 ⊤) :=
  tendsto_coe_ereal_atTop.comp (tendsto_carlierBound_nhdsGT_zero_atTop hA hx xStar)
/-- Small-step vanishing of the Carlier bound on the effective domain: for maximally monotone $A$
on a real Hilbert space, if $x \in \mathrm{dom}\,A$, then
$\lim_{\gamma \to 0^+} C_{A,\gamma}(x, x^*) = 0$. -/
theorem tendsto_carlierBound_nhdsGT_zero {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {x : X}
    (hx : x ∈ MonotoneOperator.effectiveDomain A) (xStar : X) :
    Tendsto (fun γ : ℝ ↦ carlierBound A γ x xStar) (𝓝[>] 0) (𝓝 0) := by
  have hyos := hA.tendsto_yosidaApprox_nhdsGT_zero hx
  have hγ0 : Tendsto (fun γ : ℝ ↦ γ) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  let d : ℝ → X := fun γ ↦
    MonotoneOperator.resolvent A γ x - MonotoneOperator.resolvent A γ (x + γ • xStar)
  have ht1 : Tendsto (fun γ : ℝ ↦ γ * ‖MonotoneOperator.yosidaApprox A γ x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by simpa using hγ0.mul (hyos.norm.pow 2)
  have ht2 : Tendsto (fun γ : ℝ ↦ ‖d γ‖ ^ 2 / γ) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero'
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ (hγ : (0 : ℝ) < _) ↦
        div_nonneg (sq_nonneg _) hγ.le)
      (Filter.Eventually.mono self_mem_nhdsWithin fun γ (hγ : (0 : ℝ) < γ) ↦ by
        have hle := norm_resolvent_sub_resolvent_add_smul_le hA hγ x xStar
        calc ‖d γ‖ ^ 2 / γ ≤ (γ * ‖xStar‖) ^ 2 / γ :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) hγ.le
          _ = γ * ‖xStar‖ ^ 2 := by field_simp [hγ.ne'])
      (by simpa using hγ0.mul_const (‖xStar‖ ^ 2))
  have hd : Tendsto d (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.mono self_mem_nhdsWithin fun _ hγ ↦
          norm_resolvent_sub_resolvent_add_smul_le hA hγ x xStar)
        (by simpa using hγ0.mul_const ‖xStar‖)
  have ht3 : Tendsto (fun γ : ℝ ↦ 2 * ⟪MonotoneOperator.yosidaApprox A γ x, d γ⟫_ℝ)
      (𝓝[>] 0) (𝓝 0) := by simpa using (hyos.inner hd).const_mul (2 : ℝ)
  have hsum : Tendsto
      (fun γ : ℝ ↦ γ * ‖MonotoneOperator.yosidaApprox A γ x‖ ^ 2 + ‖d γ‖ ^ 2 / γ +
        2 * ⟪MonotoneOperator.yosidaApprox A γ x, d γ⟫_ℝ)
      (𝓝[>] 0) (𝓝 0) := by simpa using (ht1.add ht2).add ht3
  exact hsum.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun _ hγ ↦
    (carlierBound_eq_yosidaApprox A hγ x xStar).symm)
/-- Extended-real form of `tendsto_carlierBound_nhdsGT_zero`: if $A$ is maximally monotone on a
real Hilbert space and $x \in \mathrm{dom}\,A$, then
$(C_{A,\gamma}(x, x^*) : \overline{\mathbb{R}}) \to 0$ as $\gamma \to 0^+$. -/
theorem tendsto_coe_carlierBound_nhdsGT_zero {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) {x : X}
    (hx : x ∈ MonotoneOperator.effectiveDomain A) (xStar : X) :
    Tendsto (fun γ : ℝ ↦ (carlierBound A γ x xStar : EReal)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Function.comp_def, EReal.coe_zero] using
    (continuous_coe_real_ereal.tendsto (0 : ℝ)).comp (tendsto_carlierBound_nhdsGT_zero hA hx xStar)
/-- Large-step divergence of the Carlier bound outside the closed operator range: for maximally
monotone $A$ on a real Hilbert space, if $x^* \notin \overline{\mathrm{ran}}\,A$, then
$\lim_{\gamma \to +\infty} C_{A,\gamma}(x, x^*) = +\infty$. -/
theorem tendsto_carlierBound_atTop_atTop {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x : X) {xStar : X}
    (hxStar : xStar ∉ closure (MonotoneOperator.operatorRange A)) :
    Tendsto (fun γ : ℝ ↦ carlierBound A γ x xStar) atTop atTop :=
  ((tendsto_carlierBound_nhdsGT_zero_atTop hA.opInv
      (by rwa [MonotoneOperator.effectiveDomain_opInv_eq_operatorRange]) x).comp
    tendsto_inv_atTop_nhdsGT_zero).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hγ ↦ (carlierBound_eq_opInv hA hγ x xStar).symm)
/-- Extended-real form of `tendsto_carlierBound_atTop_atTop`: if $A$ is maximally monotone on a
real Hilbert space and $x^* \notin \overline{\mathrm{ran}}\,A$, then
$(C_{A,\gamma}(x, x^*) : \overline{\mathbb{R}}) \to \top$ as $\gamma \to +\infty$. -/
theorem tendsto_coe_carlierBound_atTop_top {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x : X) {xStar : X}
    (hxStar : xStar ∉ closure (MonotoneOperator.operatorRange A)) :
    Tendsto (fun γ : ℝ ↦ (carlierBound A γ x xStar : EReal)) atTop (𝓝 ⊤) :=
  tendsto_coe_ereal_atTop.comp (tendsto_carlierBound_atTop_atTop hA x hxStar)
/-- Large-step vanishing of the Carlier bound on the operator range: for maximally monotone $A$ on
a real Hilbert space, if $x^* \in \mathrm{ran}\,A$, then
$\lim_{\gamma \to +\infty} C_{A,\gamma}(x, x^*) = 0$. -/
theorem tendsto_carlierBound_atTop_zero {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x : X) {xStar : X}
    (hxStar : xStar ∈ MonotoneOperator.operatorRange A) :
    Tendsto (fun γ : ℝ ↦ carlierBound A γ x xStar) atTop (𝓝 0) :=
  ((tendsto_carlierBound_nhdsGT_zero hA.opInv
      (by rwa [MonotoneOperator.effectiveDomain_opInv_eq_operatorRange]) x).comp
    tendsto_inv_atTop_nhdsGT_zero).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hγ ↦ (carlierBound_eq_opInv hA hγ x xStar).symm)
/-- Extended-real form of `tendsto_carlierBound_atTop_zero`: if $A$ is maximally monotone on a real
Hilbert space and $x^* \in \mathrm{ran}\,A$, then
$(C_{A,\gamma}(x, x^*) : \overline{\mathbb{R}}) \to 0$ as $\gamma \to +\infty$. -/
theorem tendsto_coe_carlierBound_atTop_zero {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x : X) {xStar : X}
    (hxStar : xStar ∈ MonotoneOperator.operatorRange A) :
    Tendsto (fun γ : ℝ ↦ (carlierBound A γ x xStar : EReal)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, EReal.coe_zero] using
    (continuous_coe_real_ereal.tendsto (0 : ℝ)).comp (tendsto_carlierBound_atTop_zero hA x hxStar)
end AsymptoticLimits

/-! ### Section 5.3: Pointwise Supremum of Carlier's Bound and Effective-Domain Inclusion -/

section SupCarlierBound
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The extended-real supremum $\sup_{\gamma > 0} C_{A,\gamma}(x, x^*)$ of Carlier's bound over all
positive step sizes $\gamma > 0$. -/
noncomputable def supCarlierBound (A : X → Set X) (x xStar : X) : EReal :=
  ⨆ (γ : ℝ) (_ : 0 < γ), (carlierBound A γ x xStar : EReal)
/-- Definitional unfolding of `supCarlierBound`. -/
theorem supCarlierBound_def (A : X → Set X) (x xStar : X) :
    supCarlierBound A x xStar = ⨆ (γ : ℝ) (_ : 0 < γ), (carlierBound A γ x xStar : EReal) := rfl
/-- Evaluation formula for `supCarlierBound`. -/
@[simp, grind =] theorem supCarlierBound_apply (A : X → Set X) (x xStar : X) :
    supCarlierBound A x xStar = ⨆ (γ : ℝ) (_ : 0 < γ), (carlierBound A γ x xStar : EReal) := rfl
/-- Every positive step size $\gamma > 0$ gives a lower bound on `supCarlierBound A x xStar`. -/
theorem le_supCarlierBound (A : X → Set X) {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    (carlierBound A γ x xStar : EReal) ≤ supCarlierBound A x xStar :=
  le_iSup₂ (f := fun (γ : ℝ) (_ : 0 < γ) ↦ (carlierBound A γ x xStar : EReal)) γ hγ
/-- Upper-bound characterization of `supCarlierBound`. -/
theorem supCarlierBound_le_iff {A : X → Set X} {x xStar : X} {a : EReal} :
    supCarlierBound A x xStar ≤ a ↔ ∀ γ : ℝ, 0 < γ → (carlierBound A γ x xStar : EReal) ≤ a := by
  simp only [supCarlierBound_def, iSup_le_iff]
/-- Nonnegativity of `supCarlierBound`: $0 \le \sup_{\gamma > 0} C_{A,\gamma}(x, x^*)$. -/
theorem supCarlierBound_nonneg (A : X → Set X) (x xStar : X) :
    (0 : EReal) ≤ supCarlierBound A x xStar :=
  (EReal.coe_nonneg.mpr (carlierBound_nonneg A zero_lt_one x xStar)).trans
    (le_supCarlierBound A zero_lt_one x xStar)
/-- Operator-inversion symmetry: $\sup_{\gamma > 0} C_{A^{-1},\gamma}(x^*, x) =
\sup_{\gamma > 0} C_{A,\gamma}(x, x^*)$ for maximally monotone $A$ on a real Hilbert space. -/
theorem supCarlierBound_opInv [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x xStar : X) :
    supCarlierBound (MonotoneOperator.opInv A) xStar x = supCarlierBound A x xStar := by
  refine le_antisymm (supCarlierBound_le_iff.mpr fun γ hγ ↦ ?_)
    (supCarlierBound_le_iff.mpr fun γ hγ ↦ ?_)
  · rw [← inv_inv γ, ← carlierBound_eq_opInv hA (inv_pos.mpr hγ) x xStar]
    exact le_supCarlierBound A (inv_pos.mpr hγ) x xStar
  · rw [carlierBound_eq_opInv hA hγ x xStar]
    exact le_supCarlierBound (MonotoneOperator.opInv A) (inv_pos.mpr hγ) xStar x
/-- Supremum Carlier-to-Fitzpatrick bound: for maximally monotone $A$ on a real Hilbert space,
$\sup_{\gamma > 0} C_{A,\gamma}(x, x^*) \le F_A(x, x^*) - \langle x, x^* \rangle$. -/
theorem supCarlierBound_le_fitzpatrick_sub_inner [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x xStar : X) :
    supCarlierBound A x xStar ≤
      MonotoneOperator.fitzpatrick A x xStar - (⟪x, xStar⟫_ℝ : EReal) :=
  supCarlierBound_le_iff.mpr fun _ hγ ↦ carlierBound_le_fitzpatrick_sub_inner hA hγ x xStar
/-- Vanishing characterization of `supCarlierBound`: for maximally monotone $A$ on a real Hilbert
space, $\sup_{\gamma > 0} C_{A,\gamma}(x, x^*) = 0 \iff x^* \in A x$. -/
theorem supCarlierBound_eq_zero_iff [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) (x xStar : X) :
    supCarlierBound A x xStar = 0 ↔ xStar ∈ A x := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ le_antisymm (supCarlierBound_le_iff.mpr fun γ hγ ↦ ?_)
    (supCarlierBound_nonneg A x xStar)⟩
  · have hle : carlierBound A 1 x xStar ≤ 0 := by
      exact_mod_cast (le_supCarlierBound A zero_lt_one x xStar).trans_eq h0
    exact (carlierBound_eq_zero_iff hA zero_lt_one x xStar).mp
      (le_antisymm hle (carlierBound_nonneg A zero_lt_one x xStar))
  · rw [(carlierBound_eq_zero_iff hA hγ x xStar).mpr hx, EReal.coe_zero]
/-- If $A$ is maximally monotone on a real Hilbert space and $x \notin \overline{\mathrm{dom}}\,A$,
then $\sup_{\gamma > 0} C_{A,\gamma}(x, x^*) = \top$. -/
theorem supCarlierBound_eq_top_of_notMem_closure_effectiveDomain [CompleteSpace X]
    {A : X → Set X} (hA : MonotoneOperator.IsMaximalMonotone A) {x : X}
    (hx : x ∉ closure (MonotoneOperator.effectiveDomain A)) (xStar : X) :
    supCarlierBound A x xStar = ⊤ :=
  top_unique <| le_of_tendsto (tendsto_coe_carlierBound_nhdsGT_zero_top hA hx xStar)
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hγ ↦ le_supCarlierBound A hγ x xStar)
/-- If $A$ is maximally monotone on a real Hilbert space and
$x^* \notin \overline{\mathrm{ran}}\,A$, then $\sup_{\gamma > 0} C_{A,\gamma}(x, x^*) = \top$. -/
theorem supCarlierBound_eq_top_of_notMem_closure_operatorRange [CompleteSpace X]
    {A : X → Set X} (hA : MonotoneOperator.IsMaximalMonotone A) (x : X) {xStar : X}
    (hxStar : xStar ∉ closure (MonotoneOperator.operatorRange A)) :
    supCarlierBound A x xStar = ⊤ :=
  top_unique <| le_of_tendsto (tendsto_coe_carlierBound_atTop_top hA x hxStar)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hγ ↦ le_supCarlierBound A hγ x xStar)
/-- Effective-domain inclusion for $\sup_{\gamma > 0} C_{A,\gamma}$: for maximally monotone $A$ on
a real Hilbert space, $\mathrm{dom}\bigl(\sup_{\gamma > 0} C_{A,\gamma}\bigr) \subseteq
\overline{\mathrm{dom}}\,A \times \overline{\mathrm{ran}}\,A$. -/
theorem dom_supCarlierBound_subset [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) :
    {p : X × X | supCarlierBound A p.1 p.2 ≠ ⊤} ⊆
      closure (MonotoneOperator.effectiveDomain A) ×ˢ
        closure (MonotoneOperator.operatorRange A) := fun ⟨x, xStar⟩ hp ↦
  ⟨by_contra fun hx ↦ hp (supCarlierBound_eq_top_of_notMem_closure_effectiveDomain hA hx xStar),
   by_contra fun hxStar ↦ hp (supCarlierBound_eq_top_of_notMem_closure_operatorRange hA x hxStar)⟩
/-- Effective-domain inclusion between the Fitzpatrick function and `supCarlierBound`: for
maximally monotone $A$ on a real Hilbert space,
$\mathrm{dom}\,F_A \subseteq \mathrm{dom}\bigl(\sup_{\gamma > 0} C_{A,\gamma}\bigr)$. -/
theorem dom_fitzpatrick_subset_dom_supCarlierBound [CompleteSpace X] {A : X → Set X}
    (hA : MonotoneOperator.IsMaximalMonotone A) :
    {p : X × X | MonotoneOperator.fitzpatrick A p.1 p.2 ≠ ⊤} ⊆
      {p : X × X | supCarlierBound A p.1 p.2 ≠ ⊤} := by
  rintro ⟨x, xStar⟩ hp
  refine ne_top_of_le_ne_top (fun htop ↦ ?_) (supCarlierBound_le_fitzpatrick_sub_inner hA x xStar)
  rcases eq_or_ne (MonotoneOperator.fitzpatrick A x xStar) ⊥ with hbot | hbot
  · exact top_ne_bot (by rwa [hbot] at htop : (⊥ : EReal) - _ = ⊤).symm
  · rw [← EReal.coe_toReal hp hbot, ← EReal.coe_sub] at htop; exact EReal.coe_ne_top _ htop
end SupCarlierBound

/-! ### Section 5.4: Subdifferential Specializations on $\Gamma_0(X)$ -/

section SubdifferentialAsymptotics
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma isMaxMono_subdiff {f : X → EReal} (hf : VariationalAnalysis.InGamma0 f) :
    MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ X) f) :=
  MonotoneOperator.isMaximalMonotone_subdifferential
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous

/-- Density of the subdifferential domain in the effective domain of $f \in \Gamma_0(X)$ on a real
Hilbert space: $\overline{\mathrm{dom}}\,\partial f = \overline{\mathrm{dom}}\,f$. -/
theorem closure_effectiveDomain_subdifferential_eq {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) :
    closure (MonotoneOperator.effectiveDomain (TauCeti.subdifferential (innerₗ X) f)) =
      closure {z : X | f z ≠ ⊤} := by
  refine Subset.antisymm (closure_mono fun z ⟨u, hu⟩ ↦
    TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hu)
    (closure_minimal (fun x hx ↦ ?_) isClosed_closure)
  obtain ⟨w₀, hw₀_top⟩ := (VariationalAnalysis.isProperPotential_fenchelConjugate_innerₗ
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous).exists_ne_top
  have hw₀_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ X) hx w₀
  let τSeq : ℕ → ℝ≥0 := fun n ↦ ⟨1 / (n + 1 : ℝ), by positivity⟩
  have hτ_pos : ∀ n, 0 < τSeq n := fun n ↦
    Subtype.mk_lt_mk.mpr (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))
  let pSeq : ℕ → X := fun n ↦ VariationalAnalysis.proximalOp f (τSeq n) x
  have hp_mem : ∀ n,
      pSeq n ∈ MonotoneOperator.effectiveDomain (TauCeti.subdifferential (innerₗ X) f) :=
    fun n ↦ ⟨_, VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous (hτ_pos n) x⟩
  set C : ℝ := max ((f x).toReal + (TauCeti.fenchelConjugate (innerₗ X) f w₀).toReal - ⟪x, w₀⟫_ℝ) 0
  have hnorm_sq : ∀ n,
      ‖x - pSeq n‖ ^ 2 ≤ 4 * (τSeq n : ℝ) * C + 4 * (τSeq n : ℝ) ^ 2 * ‖w₀‖ ^ 2 := fun n ↦ by
    have hp_top := VariationalAnalysis.apply_proximalOp_ne_top
      hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous (hτ_pos n) x
    have hfy := TauCeti.le_add_fenchelConjugate (innerₗ X) (hf.ne_bot (pSeq n)) hw₀_bot
    rw [innerₗ_apply_apply, ← EReal.coe_toReal hp_top (hf.ne_bot (pSeq n)),
      ← EReal.coe_toReal hw₀_top hw₀_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hfy
    have hmy_le : TauCeti.moreauYosida f (τSeq n) x ≤ f x := by
      simpa using TauCeti.moreauYosida_le f (τSeq n) (x := x) (y := x) (edist_ne_top x x)
    rw [← EReal.coe_toReal (VariationalAnalysis.moreauYosida_ne_top hf.isProperPotential
        (hτ_pos n) x) (VariationalAnalysis.moreauYosida_ne_bot hf.isProperPotential
        hf.convex_epigraph hf.lowerSemicontinuous (hτ_pos n) x),
      ← EReal.coe_toReal hx (hf.ne_bot x), EReal.coe_le_coe_iff,
      VariationalAnalysis.toReal_moreauYosida_eq hf.isProperPotential hf.convex_epigraph
        hf.lowerSemicontinuous (hτ_pos n) x] at hmy_le
    have hcs : ⟪x, w₀⟫_ℝ - ⟪pSeq n, w₀⟫_ℝ ≤ ‖x - pSeq n‖ * ‖w₀‖ := by
      rw [← inner_sub_left]; exact real_inner_le_norm (x - pSeq n) w₀
    have hτn : (0 : ℝ) < τSeq n := NNReal.coe_pos.mpr (hτ_pos n)
    have hdiv : ‖x - pSeq n‖ ^ 2 / (2 * (τSeq n : ℝ)) ≤ C + ‖x - pSeq n‖ * ‖w₀‖ := by
      linarith [le_max_left ((f x).toReal +
        (TauCeti.fenchelConjugate (innerₗ X) f w₀).toReal - ⟪x, w₀⟫_ℝ) 0]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (τSeq n : ℝ))).mp hdiv
    nlinarith [sq_nonneg (‖x - pSeq n‖ - 2 * (τSeq n : ℝ) * ‖w₀‖)]
  have hτ_lim : Tendsto (fun n : ℕ ↦ (τSeq n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrhs_lim : Tendsto
      (fun n : ℕ ↦ 4 * (τSeq n : ℝ) * C + 4 * (τSeq n : ℝ) ^ 2 * ‖w₀‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((hτ_lim.const_mul 4).mul_const C).add
      (((hτ_lim.pow 2).const_mul 4).mul_const (‖w₀‖ ^ 2))
  have hsq_lim : Tendsto (fun n : ℕ ↦ ‖pSeq n - x‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ by rw [norm_sub_rev]; exact hnorm_sq n) hrhs_lim
  have hp_lim : Tendsto pSeq atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  exact mem_closure_of_tendsto hp_lim (Eventually.of_forall hp_mem)
/-- Closure of the subdifferential range for $f \in \Gamma_0(X)$ on a real Hilbert space:
$\overline{\mathrm{ran}}\,\partial f = \overline{\mathrm{dom}}\,f^*$. -/
theorem closure_operatorRange_subdifferential_eq {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) :
    closure (MonotoneOperator.operatorRange (TauCeti.subdifferential (innerₗ X) f)) =
      closure {zStar : X | TauCeti.fenchelConjugate (innerₗ X) f zStar ≠ ⊤} := by
  rw [MonotoneOperator.operatorRange_eq_effectiveDomain_opInv, opInv_subdifferential_eq hf,
    closure_effectiveDomain_subdifferential_eq hf.fenchelConjugate]
/-- Supremum Carlier-to-Fenchel–Young bound: $\sup_{\gamma > 0} C_{\partial f, \gamma}(x, x^*) \le
G_f(x, x^*)$ for $f \in \Gamma_0(X)$ on a real Hilbert space. -/
theorem supCarlierBound_subdifferential_le_fenchelYoungGap {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (x xStar : X) :
    supCarlierBound (TauCeti.subdifferential (innerₗ X) f) x xStar ≤ fenchelYoungGap f x xStar :=
  supCarlierBound_le_iff.mpr fun _ hγ ↦
    carlierBound_subdifferential_le_fenchelYoungGap hf hγ x xStar
/-- Small-step divergence of $C_{\partial f, \gamma}(x, x^*)$ outside
$\overline{\mathrm{dom}}\,\partial f$ for $f \in \Gamma_0(X)$. -/
theorem tendsto_carlierBound_subdifferential_nhdsGT_zero_atTop {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {x : X}
    (hx : x ∉ closure (MonotoneOperator.effectiveDomain (TauCeti.subdifferential (innerₗ X) f)))
    (xStar : X) :
    Tendsto (fun γ : ℝ ↦ carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar)
      (𝓝[>] 0) atTop :=
  tendsto_carlierBound_nhdsGT_zero_atTop (isMaxMono_subdiff hf) hx xStar
/-- Extended-real small-step divergence of $C_{\partial f, \gamma}(x, x^*)$ outside
$\overline{\mathrm{dom}}\,\partial f$ for $f \in \Gamma_0(X)$. -/
theorem tendsto_coe_carlierBound_subdifferential_nhdsGT_zero_top {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {x : X}
    (hx : x ∉ closure (MonotoneOperator.effectiveDomain (TauCeti.subdifferential (innerₗ X) f)))
    (xStar : X) :
    Tendsto (fun γ : ℝ ↦ (carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar : EReal))
      (𝓝[>] 0) (𝓝 ⊤) :=
  tendsto_coe_carlierBound_nhdsGT_zero_top (isMaxMono_subdiff hf) hx xStar
/-- Small-step divergence of $C_{\partial f, \gamma}(x, x^*)$ outside $\overline{\mathrm{dom}}\,f$
for $f \in \Gamma_0(X)$. -/
theorem tendsto_carlierBound_subdifferential_nhdsGT_zero_atTop_of_notMem_closure_dom
    {f : X → EReal} (hf : VariationalAnalysis.InGamma0 f) {x : X}
    (hx : x ∉ closure {z : X | f z ≠ ⊤}) (xStar : X) :
    Tendsto (fun γ : ℝ ↦ carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar)
      (𝓝[>] 0) atTop :=
  tendsto_carlierBound_subdifferential_nhdsGT_zero_atTop hf
    (by rwa [closure_effectiveDomain_subdifferential_eq hf]) xStar
/-- Extended-real small-step divergence of $C_{\partial f, \gamma}(x, x^*)$ outside
$\overline{\mathrm{dom}}\,f$ for $f \in \Gamma_0(X)$. -/
theorem tendsto_coe_carlierBound_subdifferential_nhdsGT_zero_top_of_notMem_closure_dom
    {f : X → EReal} (hf : VariationalAnalysis.InGamma0 f) {x : X}
    (hx : x ∉ closure {z : X | f z ≠ ⊤}) (xStar : X) :
    Tendsto (fun γ : ℝ ↦ (carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar : EReal))
      (𝓝[>] 0) (𝓝 ⊤) :=
  tendsto_coe_carlierBound_subdifferential_nhdsGT_zero_top hf
    (by rwa [closure_effectiveDomain_subdifferential_eq hf]) xStar
/-- Small-step vanishing of $C_{\partial f, \gamma}(x, x^*)$ on $\mathrm{dom}\,\partial f$ for
$f \in \Gamma_0(X)$. -/
theorem tendsto_carlierBound_subdifferential_nhdsGT_zero {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {x : X}
    (hx : x ∈ MonotoneOperator.effectiveDomain (TauCeti.subdifferential (innerₗ X) f)) (xStar : X) :
    Tendsto (fun γ : ℝ ↦ carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_carlierBound_nhdsGT_zero (isMaxMono_subdiff hf) hx xStar
/-- Extended-real small-step vanishing of $C_{\partial f, \gamma}(x, x^*)$ on
$\mathrm{dom}\,\partial f$ for $f \in \Gamma_0(X)$. -/
theorem tendsto_coe_carlierBound_subdifferential_nhdsGT_zero {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {x : X}
    (hx : x ∈ MonotoneOperator.effectiveDomain (TauCeti.subdifferential (innerₗ X) f)) (xStar : X) :
    Tendsto (fun γ : ℝ ↦ (carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar : EReal))
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_coe_carlierBound_nhdsGT_zero (isMaxMono_subdiff hf) hx xStar
/-- Large-step divergence of $C_{\partial f, \gamma}(x, x^*)$ outside
$\overline{\mathrm{ran}}\,\partial f$ for $f \in \Gamma_0(X)$. -/
theorem tendsto_carlierBound_subdifferential_atTop_atTop {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (x : X) {xStar : X}
    (hxStar : xStar ∉ closure (MonotoneOperator.operatorRange
      (TauCeti.subdifferential (innerₗ X) f))) :
    Tendsto (fun γ : ℝ ↦ carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar)
      atTop atTop :=
  tendsto_carlierBound_atTop_atTop (isMaxMono_subdiff hf) x hxStar
/-- Extended-real large-step divergence of $C_{\partial f, \gamma}(x, x^*)$ outside
$\overline{\mathrm{ran}}\,\partial f$ for $f \in \Gamma_0(X)$. -/
theorem tendsto_coe_carlierBound_subdifferential_atTop_top {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (x : X) {xStar : X}
    (hxStar : xStar ∉ closure (MonotoneOperator.operatorRange
      (TauCeti.subdifferential (innerₗ X) f))) :
    Tendsto (fun γ : ℝ ↦ (carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar : EReal))
      atTop (𝓝 ⊤) :=
  tendsto_coe_carlierBound_atTop_top (isMaxMono_subdiff hf) x hxStar
/-- Large-step vanishing of $C_{\partial f, \gamma}(x, x^*)$ on $\mathrm{ran}\,\partial f$ for
$f \in \Gamma_0(X)$. -/
theorem tendsto_carlierBound_subdifferential_atTop_zero {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (x : X) {xStar : X}
    (hxStar : xStar ∈ MonotoneOperator.operatorRange (TauCeti.subdifferential (innerₗ X) f)) :
    Tendsto (fun γ : ℝ ↦ carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar)
      atTop (𝓝 0) :=
  tendsto_carlierBound_atTop_zero (isMaxMono_subdiff hf) x hxStar
/-- Extended-real large-step vanishing of $C_{\partial f, \gamma}(x, x^*)$ on
$\mathrm{ran}\,\partial f$ for $f \in \Gamma_0(X)$. -/
theorem tendsto_coe_carlierBound_subdifferential_atTop_zero {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (x : X) {xStar : X}
    (hxStar : xStar ∈ MonotoneOperator.operatorRange (TauCeti.subdifferential (innerₗ X) f)) :
    Tendsto (fun γ : ℝ ↦ (carlierBound (TauCeti.subdifferential (innerₗ X) f) γ x xStar : EReal))
      atTop (𝓝 0) :=
  tendsto_coe_carlierBound_atTop_zero (isMaxMono_subdiff hf) x hxStar
/-- Effective-domain inclusion for $\sup_{\gamma > 0} C_{\partial f, \gamma}$ when
$f \in \Gamma_0(X)$ on a real Hilbert space:
$\mathrm{dom}\bigl(\sup_{\gamma > 0} C_{\partial f, \gamma}\bigr) \subseteq
\overline{\mathrm{dom}}\,f \times \overline{\mathrm{dom}}\,f^*$. -/
theorem dom_supCarlierBound_subdifferential_subset {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) :
    {p : X × X | supCarlierBound (TauCeti.subdifferential (innerₗ X) f) p.1 p.2 ≠ ⊤} ⊆
      closure {z : X | f z ≠ ⊤} ×ˢ
        closure {zStar : X | TauCeti.fenchelConjugate (innerₗ X) f zStar ≠ ⊤} := by
  rw [← closure_effectiveDomain_subdifferential_eq hf,
    ← closure_operatorRange_subdifferential_eq hf]
  exact dom_supCarlierBound_subset (isMaxMono_subdiff hf)
end SubdifferentialAsymptotics

/-! ### Infinite-Dimensional Non-Vacuity Witness -/

section NonVacuity
/-- Genuine infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N})$ exhibiting a single
maximally monotone operator $A$ whose small-step ($\gamma \to 0^+$) and large-step
($\gamma \to +\infty$) Carlier-bound limits simultaneously inhabit all four divergence and
vanishing regimes with nonzero vectors. -/
theorem exists_infiniteDimensional_carlierBound_asymptotics_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2))
        (xIn xOut xStarIn xStarOut : lp (fun _ : ℕ ↦ ℝ) 2),
        MonotoneOperator.IsMaximalMonotone A ∧ xIn ≠ 0 ∧ xStarIn ≠ 0 ∧
        xIn ∈ MonotoneOperator.effectiveDomain A ∧
        xOut ∉ closure (MonotoneOperator.effectiveDomain A) ∧
        xStarIn ∈ MonotoneOperator.operatorRange A ∧
        xStarOut ∉ closure (MonotoneOperator.operatorRange A) ∧
        Tendsto (fun γ : ℝ ↦ carlierBound A γ xOut xStarIn) (𝓝[>] 0) atTop ∧
        Tendsto (fun γ : ℝ ↦ carlierBound A γ xIn xStarOut) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun γ : ℝ ↦ carlierBound A γ xIn xStarOut) atTop atTop ∧
        Tendsto (fun γ : ℝ ↦ carlierBound A γ xOut xStarIn) atTop (𝓝 0) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : H := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  let e₁ : H := lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ)
  let U : Set H := {z : H | ⟪z, e₀⟫_ℝ = 0}
  let A : H → Set H := VariationalAnalysis.convexNormalCone U
  have he₀_norm : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [lp.norm_single (by norm_num), norm_one]
  have he₁_norm : ‖e₁‖ = 1 := by dsimp only [e₁]; rw [lp.norm_single (by norm_num), norm_one]
  have horth : ⟪e₁, e₀⟫_ℝ = 0 := by
    dsimp only [e₀, e₁]
    rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne (by decide)]; simp
  have hU_cl : IsClosed U := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hU_conv : Convex ℝ U := fun x (hx : ⟪x, e₀⟫_ℝ = 0) y (hy : ⟪y, e₀⟫_ℝ = 0) a b _ _ _ ↦ by
    change ⟪a • x + b • y, e₀⟫_ℝ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy]; ring
  have hA := MonotoneOperator.isMaximalMonotone_convexNormalCone ⟨0, inner_zero_left e₀⟩
    hU_cl hU_conv
  have he₁_dom : e₁ ∈ MonotoneOperator.effectiveDomain A := ⟨0, horth, fun _ _ ↦ by simp⟩
  have he₀_not_cl_dom : e₀ ∉ closure (MonotoneOperator.effectiveDomain A) := fun hmem ↦ by
    have h0 : ⟪e₀, e₀⟫_ℝ = 0 :=
      (closure_minimal (s := MonotoneOperator.effectiveDomain A) (fun _ ⟨_, hu⟩ ↦ hu.1) hU_cl) hmem
    rw [real_inner_self_eq_norm_sq, he₀_norm] at h0; norm_num at h0
  have he₀_ran : e₀ ∈ MonotoneOperator.operatorRange A :=
    ⟨0, inner_zero_left e₀, fun y (hy : ⟪y, e₀⟫_ℝ = 0) ↦ by rw [sub_zero, real_inner_comm, hy]⟩
  have he₁_not_cl_ran : e₁ ∉ closure (MonotoneOperator.operatorRange A) := fun hmem ↦ by
    have hran : MonotoneOperator.operatorRange A ⊆ {u : H | ⟪u, e₁⟫_ℝ = 0} := by
      rintro u ⟨z, hz0 : ⟪z, e₀⟫_ℝ = 0, hzu⟩
      have hp := hzu (z + e₁) (show ⟪z + e₁, e₀⟫_ℝ = 0 by rw [inner_add_left, hz0, horth, add_zero])
      have hn := hzu (z - e₁) (show ⟪z - e₁, e₀⟫_ℝ = 0 by rw [inner_sub_left, hz0, horth, sub_self])
      rw [add_sub_cancel_left] at hp; rw [show z - e₁ - z = -e₁ by abel, inner_neg_right] at hn
      exact le_antisymm hp (by linarith)
    have h1 : ⟪e₁, e₁⟫_ℝ = 0 := (closure_minimal hran
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const)) hmem
    rw [real_inner_self_eq_norm_sq, he₁_norm] at h1; norm_num at h1
  exact ⟨MonotoneOperator.not_finiteDimensional_lp_two_nat, A, e₁, e₀, e₀, e₁, hA,
    fun h ↦ by norm_num [h] at he₁_norm, fun h ↦ by norm_num [h] at he₀_norm,
    he₁_dom, he₀_not_cl_dom, he₀_ran, he₁_not_cl_ran,
    tendsto_carlierBound_nhdsGT_zero_atTop hA he₀_not_cl_dom e₀,
    tendsto_carlierBound_nhdsGT_zero hA he₁_dom e₁,
    tendsto_carlierBound_atTop_atTop hA e₁ he₁_not_cl_ran,
    tendsto_carlierBound_atTop_zero hA e₀ he₀_ran⟩
end NonVacuity

end Papers.arxiv_2206_14872
