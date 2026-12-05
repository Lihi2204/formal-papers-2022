module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Beier Chen and Hui Zhang,
"On proximal gradient mapping and its minimization in norm via potential function-based
acceleration", arXiv:2212.07149 (v1), https://arxiv.org/abs/2212.07149v1.
Original paper copyright (c) 2022 Beier Chen and Hui Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2212_07149.Preliminaries

/-!
# New Properties on Proximal Gradient Mapping: Norm Monotonicity and Refined Descent

This module formalizes the proximal-gradient mapping theory and Appendix proofs of Beier Chen and
Hui Zhang, *On proximal gradient mapping and its minimization in norm via potential function-based
acceleration* (`arXiv:2212.07149v1`). Working on real Hilbert spaces `H` (and general real inner
product spaces where proximal completeness is not required), it establishes:

1. **Basic properties of proximal and proximal-gradient mappings**: the resolvent characterization
   $z = \mathbf{prox}_{tg}(y) \iff y \in (I + t \partial g)(z)$, the subgradient norm lower bound
   $\|\mathcal{G}(x, t)\| \le d(0, \partial \varphi(x))$ (both unconditionally in $\mathbb{R}_{\ge
   0}^\infty$ via `Metric.infEDist` so empty subdifferentials evaluate to $+\infty$, and in
   $\mathbb{R}$ via `Metric.infDist` when $\partial \varphi(x)$ is nonempty), and the strongly
   convex composite three-point inequality together with its $(1/L)$-smooth convex specialization.
2. **Norm monotonicity**: the contraction factor $\rho(t) := \max\{|1 - Lt|, |1 - \mu t|\}$, the
   subgradient witness $\nabla f(x^+) + (\mathcal{G}(x, t) - \nabla f(x)) \in \partial
   \varphi(x^+)$, the tight subgradient contraction bound $\|\nabla f(x^+) + s^+\| \le
   \rho(t)\|\mathcal{G}(x, t)\| \le \rho(t)\|\nabla f(x) + s\|$, and the four-term chain
   $\|\mathcal{G}(x^+, t)\| \le d(0, \partial \varphi(x^+)) \le \rho(t)\|\mathcal{G}(x, t)\| \le
   \rho(t) d(0, \partial \varphi(x))$ together with its nonexpansive specialization for smooth
   convex $f$ and $0 < t \le 2 / L$.
3. **Refined two-point descent**: the strongly convex refined descent inequality
   $\varphi(x^+) + \frac{t}{2}\|\mathcal{G}(x, t)\|^2 + \frac{t}{2(1 - \mu t)}\|\mathcal{G}(x^+,
   t)\|^2 \le \varphi(x)$ for $0 < t \le 1 / L$, its smooth convex composite and unconstrained
   gradient-descent specializations, and the recovery of the Nesterov projected-gradient and
   Beck–Teboulle proximal-gradient descent bounds.

## Main declarations

* `Papers.arxiv_2212_07149.isMinOn_proximalMap`,
  `Papers.arxiv_2212_07149.eq_proximalMap_iff_isMinOn`,
  `Papers.arxiv_2212_07149.eq_proximalMap_iff_mem_id_add_smul_subdifferential`: variational
  minimizer and resolvent subdifferential characterizations of `TauCeti.proximalMap`.
* `Papers.arxiv_2212_07149.norm_gradMapping_le_norm_of_mem_subdifferential`,
  `Papers.arxiv_2212_07149.ennreal_norm_gradMapping_le_infEdist_subdifferential`,
  `Papers.arxiv_2212_07149.norm_gradMapping_le_infDist_subdifferential`: upper bounds on the norm
  of `TauCeti.gradMapping` by composite subgradient norms and distance to zero.
* `Papers.arxiv_2212_07149.le_erealCompositeObj_sub_proxGradStep`,
  `Papers.arxiv_2212_07149.le_compositeObj_sub_proxGradStep`,
  `Papers.arxiv_2212_07149.le_erealCompositeObj_sub_proxGradStep_inv_lip`,
  `Papers.arxiv_2212_07149.le_compositeObj_sub_proxGradStep_inv_lip`: strongly convex and
  $(1/L)$-convex three-point proximal-gradient inequalities.
* `Papers.arxiv_2212_07149.proxContractionFactor`,
  `Papers.arxiv_2212_07149.add_gradMapping_sub_grad_mem_subdifferential`,
  `Papers.arxiv_2212_07149.norm_grad_proxGradStep_add_subgrad_le`,
  `Papers.arxiv_2212_07149.norm_grad_proxGradStep_add_subgrad_le_mul_norm_subgrad`,
  `Papers.arxiv_2212_07149.norm_gradMapping_proxGradStep_le_infDist_and_mul`,
  `Papers.arxiv_2212_07149.norm_gradMapping_proxGradStep_le_mul`,
  `Papers.arxiv_2212_07149.ennreal_norm_gradMapping_proxGradStep_chain`,
  `Papers.arxiv_2212_07149.norm_gradMapping_proxGradStep_chain`,
  `Papers.arxiv_2212_07149.norm_gradMapping_proxGradStep_le_of_isSmoothConvex`,
  `Papers.arxiv_2212_07149.ennreal_norm_gradMapping_proxGradStep_chain_of_isSmoothConvex`,
  `Papers.arxiv_2212_07149.norm_gradMapping_proxGradStep_chain_of_isSmoothConvex`,
  `Papers.arxiv_2212_07149.forall_subdifferential_norm_le_iff_infDist_le`,
  `Papers.arxiv_2212_07149.exists_proxContractionFactor_attained`,
  `Papers.arxiv_2212_07149.exists_proxContractionFactor_sub_lt`,
  `Papers.arxiv_2212_07149.exists_proxContractionFactor_eq`: contraction factor $\rho(t)$,
  proximal-gradient norm monotonicity chains, and exact attainment witnesses.
* `Papers.arxiv_2212_07149.one_sub_mul_pos_of_lt`,
  `Papers.arxiv_2212_07149.refined_descent_erealCompositeObj`,
  `Papers.arxiv_2212_07149.refined_descent_compositeObj`,
  `Papers.arxiv_2212_07149.refined_descent_compositeObj_of_eq_inv_lip`,
  `Papers.arxiv_2212_07149.refined_descent_erealCompositeObj_of_isSmoothConvex`,
  `Papers.arxiv_2212_07149.refined_descent_compositeObj_of_isSmoothConvex`,
  `Papers.arxiv_2212_07149.refined_descent_smooth`,
  `Papers.arxiv_2212_07149.projected_grad_descent_le`,
  `Papers.arxiv_2212_07149.beck_teboulle_proxGrad_descent_le`: refined descent inequalities and
  classical projected-gradient / proximal-gradient corollaries.

## Source correspondence

Read against `main.tex` (`arXiv:2212.07149v1`):

* `\label{def:PGM}`, `\label{lem:zero}` (and Appendix proof):
  `Papers.arxiv_2212_07149.isMinOn_proximalMap`,
  `Papers.arxiv_2212_07149.eq_proximalMap_iff_isMinOn`,
  `Papers.arxiv_2212_07149.eq_proximalMap_iff_mem_id_add_smul_subdifferential`.
* `\label{lem:UB}`, `\label{eq:UB}` (and Appendix proof):
  `Papers.arxiv_2212_07149.norm_gradMapping_le_norm_of_mem_subdifferential`,
  `Papers.arxiv_2212_07149.ennreal_norm_gradMapping_le_infEdist_subdifferential`,
  `Papers.arxiv_2212_07149.norm_gradMapping_le_infDist_subdifferential`.
* `\label{lem:OVG}`, `\label{eq:OVGL}` (and Appendix proof `\label{eq:upy}`):
  `Papers.arxiv_2212_07149.le_erealCompositeObj_sub_proxGradStep`,
  `Papers.arxiv_2212_07149.le_compositeObj_sub_proxGradStep`,
  `Papers.arxiv_2212_07149.le_erealCompositeObj_sub_proxGradStep_inv_lip`,
  `Papers.arxiv_2212_07149.le_compositeObj_sub_proxGradStep_inv_lip`.
* `\label{eq:splus}`,
  and optimality remark on $\rho(t)$:
  `Papers.arxiv_2212_07149.proxContractionFactor`,
  `Papers.arxiv_2212_07149.proxContractionFactor_def`,
  `Papers.arxiv_2212_07149.proxContractionFactor_nonneg`,
  `Papers.arxiv_2212_07149.proxContractionFactor_zero_mu_eq_one`,
  `Papers.arxiv_2212_07149.exists_mem_subdifferential_proxGradStep_eq`,
  `Papers.arxiv_2212_07149.add_gradMapping_sub_grad_mem_subdifferential`,
  `Papers.arxiv_2212_07149.nonempty_subdifferential_erealCompositeObj_proxGradStep`,
  `Papers.arxiv_2212_07149.norm_grad_proxGradStep_add_subgrad_le`,
  `Papers.arxiv_2212_07149.norm_grad_proxGradStep_add_subgrad_le_mul_norm_subgrad`,
  `Papers.arxiv_2212_07149.norm_gradMapping_proxGradStep_le_infDist_and_mul`,
  `Papers.arxiv_2212_07149.norm_gradMapping_proxGradStep_le_mul`,
  `Papers.arxiv_2212_07149.ennreal_norm_gradMapping_proxGradStep_chain`,
  `Papers.arxiv_2212_07149.norm_gradMapping_proxGradStep_chain`,
  `Papers.arxiv_2212_07149.norm_gradMapping_proxGradStep_le_of_isSmoothConvex`,
  `Papers.arxiv_2212_07149.ennreal_norm_gradMapping_proxGradStep_chain_of_isSmoothConvex`,
  `Papers.arxiv_2212_07149.norm_gradMapping_proxGradStep_chain_of_isSmoothConvex`,
  `Papers.arxiv_2212_07149.exists_proxContractionFactor_attained`,
  `Papers.arxiv_2212_07149.exists_proxContractionFactor_sub_lt`,
  `Papers.arxiv_2212_07149.forall_subdifferential_norm_le_iff_infDist_le`,
  `Papers.arxiv_2212_07149.exists_proxContractionFactor_eq`.
* `\label{lem:SDP}`,
  `\label{eq:compare2}`:
  `Papers.arxiv_2212_07149.one_sub_mul_pos_of_lt`,
  `Papers.arxiv_2212_07149.refined_descent_erealCompositeObj`,
  `Papers.arxiv_2212_07149.refined_descent_compositeObj`,
  `Papers.arxiv_2212_07149.refined_descent_compositeObj_of_eq_inv_lip`,
  `Papers.arxiv_2212_07149.refined_descent_erealCompositeObj_of_isSmoothConvex`,
  `Papers.arxiv_2212_07149.refined_descent_compositeObj_of_isSmoothConvex`,
  `Papers.arxiv_2212_07149.refined_descent_smooth`,
  `Papers.arxiv_2212_07149.projected_grad_descent_le`,
  `Papers.arxiv_2212_07149.beck_teboulle_proxGrad_descent_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_07149

open Set
open scoped ENNReal InnerProductSpace NNReal

/-! ### Basic properties of the proximal and proximal-gradient mappings -/

section BasicLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Variational minimizer property of the proximal mapping: for `g` in $\Gamma_0(H)$
(`IsProperClosedConvex g`), `0 < t`, and `x : H`, `TauCeti.proximalMap g (Real.toNNReal t) x`
globally minimizes `y ↦ g y + (((1 / (2 * t)) * ‖y - x‖ ^ 2 : ℝ) : EReal)` on `Set.univ`. -/
theorem isMinOn_proximalMap {g : H → EReal} {t : ℝ}
    (hg : IsProperClosedConvex g) (ht : 0 < t) (x : H) :
    IsMinOn (fun y : H ↦ g y + (((1 / (2 * t)) * ‖y - x‖ ^ 2 : ℝ) : EReal)) univ
      (TauCeti.proximalMap g (Real.toNNReal t) x) := by
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  set p := TauCeti.proximalMap g (Real.toNNReal t) x
  have hp_top : g p ≠ ⊤ :=
    TauCeti.apply_proximalMap_ne_top hg.isProper hg.convex_epigraph hg.lowerSemicontinuous hτ x
  have hp_bot : g p ≠ ⊥ := hg.isProper.ne_bot p
  rw [isMinOn_univ_iff]
  intro y
  rcases eq_or_ne (g y) ⊤ with hy_top | hy_top
  · rw [hy_top, EReal.top_add_coe]
    exact le_top
  · have hle := TauCeti.apply_proximalMap_add_add_le_apply_add hg.isProper hg.convex_epigraph
      hg.lowerSemicontinuous hτ x y
    change g p + ((‖x - p‖ ^ 2 / (2 * (Real.toNNReal t : ℝ)) : ℝ) : EReal) +
        ((‖y - p‖ ^ 2 / (2 * (Real.toNNReal t : ℝ)) : ℝ) : EReal) ≤
      g y + ((‖x - y‖ ^ 2 / (2 * (Real.toNNReal t : ℝ)) : ℝ) : EReal) at hle
    rw [hτ_coe, ← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_toReal hy_top (hg.isProper.ne_bot y),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    rw [← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_toReal hy_top (hg.isProper.ne_bot y),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [norm_sub_rev x p, norm_sub_rev x y] at hle
    have hnn : 0 ≤ ‖y - p‖ ^ 2 / (2 * t) := by positivity
    have hdiv : ∀ r : ℝ, r / (2 * t) = (1 / (2 * t)) * r := fun r ↦ by ring
    rw [hdiv (‖p - x‖ ^ 2), hdiv (‖y - x‖ ^ 2)] at hle
    linarith

/-- Variational characterization of the proximal mapping: for `g` in $\Gamma_0(H)$
(`IsProperClosedConvex g`), `0 < t`, and `x z : H`, `z = TauCeti.proximalMap g (Real.toNNReal t) x`
holds if and only if `z` is a global minimizer of
`y ↦ g y + (((1 / (2 * t)) * ‖y - x‖ ^ 2 : ℝ) : EReal)` on `Set.univ`. -/
theorem eq_proximalMap_iff_isMinOn {g : H → EReal} {t : ℝ}
    (hg : IsProperClosedConvex g) (ht : 0 < t) (x z : H) :
    z = TauCeti.proximalMap g (Real.toNNReal t) x ↔
      IsMinOn (fun y : H ↦ g y + (((1 / (2 * t)) * ‖y - x‖ ^ 2 : ℝ) : EReal)) univ z := by
  refine ⟨?_, fun hmin ↦ ?_⟩
  · rintro rfl
    exact isMinOn_proximalMap hg ht x
  · have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
    have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
    set p := TauCeti.proximalMap g (Real.toNNReal t) x
    have hp_top : g p ≠ ⊤ :=
      TauCeti.apply_proximalMap_ne_top hg.isProper hg.convex_epigraph hg.lowerSemicontinuous hτ x
    have hp_bot : g p ≠ ⊥ := hg.isProper.ne_bot p
    have hzp := isMinOn_univ_iff.mp hmin p
    have hz_top : g z ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_coe, ← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_add,
        top_le_iff] at hzp
      exact EReal.coe_ne_top _ hzp
    have hz_bot : g z ≠ ⊥ := hg.isProper.ne_bot z
    rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_toReal hp_top hp_bot,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hzp
    have hle := TauCeti.apply_proximalMap_add_add_le_apply_add hg.isProper hg.convex_epigraph
      hg.lowerSemicontinuous hτ x z
    change g p + ((‖x - p‖ ^ 2 / (2 * (Real.toNNReal t : ℝ)) : ℝ) : EReal) +
        ((‖z - p‖ ^ 2 / (2 * (Real.toNNReal t : ℝ)) : ℝ) : EReal) ≤
      g z + ((‖x - z‖ ^ 2 / (2 * (Real.toNNReal t : ℝ)) : ℝ) : EReal) at hle
    rw [hτ_coe, ← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_toReal hz_top hz_bot,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      norm_sub_rev x p, norm_sub_rev x z] at hle
    have hdiv : ∀ r : ℝ, r / (2 * t) = (1 / (2 * t)) * r := fun r ↦ by ring
    rw [hdiv (‖p - x‖ ^ 2), hdiv (‖z - x‖ ^ 2)] at hle
    have hsq_nonpos : ‖z - p‖ ^ 2 / (2 * t) ≤ 0 := by linarith
    have hsq_le : ‖z - p‖ ^ 2 ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_right hsq_nonpos (by positivity : 0 ≤ 2 * t)
      have h2t : 2 * t ≠ 0 := by positivity
      rwa [div_mul_cancel₀ _ h2t, zero_mul] at hmul
    have hsq0 : ‖z - p‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Subdifferential resolvent characterization of the proximal mapping: for `g` in $\Gamma_0(H)$
(`IsProperClosedConvex g`) and `0 < t`, `z = proximalMap g (Real.toNNReal t) y` holds if and only
if `y = z + t • s` for some subgradient `s ∈ ∂g(z)`. -/
theorem eq_proximalMap_iff_mem_id_add_smul_subdifferential {g : H → EReal} {t : ℝ}
    (hg : IsProperClosedConvex g) (ht : 0 < t) (y z : H) :
    z = TauCeti.proximalMap g (Real.toNNReal t) y ↔
      ∃ s ∈ TauCeti.subdifferential (innerₗ H) g z, y = z + t • s := by
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg.isProper hg.convex_epigraph
      hg.lowerSemicontinuous hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg.isProper hg.convex_epigraph hτ,
    hτ_coe]
  refine ⟨fun hsub ↦ ⟨t⁻¹ • (y - z), hsub, ?_⟩, ?_⟩
  · rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
  · rintro ⟨s, hs, rfl⟩
    rwa [add_sub_cancel_left, inv_smul_smul₀ ht.ne']

/-- Pointwise subgradient upper bound on the proximal-gradient mapping: for `f` in
$\mathcal{S}^{1,1}_{\mu, L}$, `g` in $\Gamma_0(H)$, `0 < t`, and any composite subgradient
`s ∈ ∂(f + g)(x)`, `‖gradMapping gradf g (Real.toNNReal t) x‖ ≤ ‖s‖`. -/
theorem norm_gradMapping_le_norm_of_mem_subdifferential
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    {x s : H}
    (hs : s ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x) :
    ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ≤ ‖s‖ := by
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  have hs_g : s - gradf x ∈ TauCeti.subdifferential (innerₗ H) g x :=
    (mem_subdifferential_erealCompositeObj_iff hf.convexOn hf.hasFDerivAt
      hg.isProper hg.convex_epigraph x s).mp hs
  have hx_prox : x = TauCeti.proximalMap g (Real.toNNReal t) (x - t • gradf x + t • s) := by
    rw [eq_proximalMap_iff_mem_id_add_smul_subdifferential hg ht]
    refine ⟨s - gradf x, hs_g, ?_⟩
    rw [smul_sub]
    abel
  have hlip := (TauCeti.lipschitzWith_proximalMap hg.isProper hg.convex_epigraph
    hg.lowerSemicontinuous hτ).dist_le_mul (x - t • gradf x + t • s) (x - t • gradf x)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left] at hlip
  rw [← hx_prox, norm_smul, Real.norm_of_nonneg ht.le] at hlip
  have hmul : t * ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ≤ t * ‖s‖ := by
    rw [TauCeti.gradMapping_of_pos gradf g hτ x, TauCeti.proxGradStep_def, hτ_coe,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_inv_cancel_left₀ ht.ne']
    exact hlip
  exact le_of_mul_le_mul_left hmul ht

/-- Extended-nonnegative-real distance upper bound on the proximal-gradient mapping: for `f` in
$\mathcal{S}^{1,1}_{\mu, L}$, `g` in $\Gamma_0(H)$, `0 < t`, and every `x : H`,
`ENNReal.ofReal ‖gradMapping gradf g (Real.toNNReal t) x‖` is bounded above by the extended
distance `Metric.infEDist 0 (∂(f + g)(x))` (evaluating to `⊤` whenever `∂(f + g)(x) = ∅`). -/
theorem ennreal_norm_gradMapping_le_infEdist_subdifferential
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    (x : H) :
    ENNReal.ofReal ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ≤
      Metric.infEDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x) := by
  refine Metric.le_infEDist.mpr fun s hs ↦ ?_
  rw [edist_dist, dist_zero_left]
  exact ENNReal.ofReal_le_ofReal (norm_gradMapping_le_norm_of_mem_subdifferential hf hg ht hs)

/-- Real `Metric.infDist` upper bound on the proximal-gradient mapping at any point `x : H` where
the composite subdifferential `∂(f + g)(x)` is nonempty. -/
theorem norm_gradMapping_le_infDist_subdifferential
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    {x : H}
    (hne : (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x).Nonempty) :
    ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ≤
      Metric.infDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x) := by
  refine (Metric.le_infDist hne).mpr fun s hs ↦ ?_
  rw [dist_zero_left]
  exact norm_gradMapping_le_norm_of_mem_subdifferential hf hg ht hs

/-- Real-valued strongly convex three-point inequality for the proximal-gradient mapping: for `f`
in $\mathcal{S}^{1,1}_{\mu, L}$, `g` in $\Gamma_0(H)$, `0 < t`, `x` in the effective domain
`g x ≠ ⊤`, and any `y : H`,
`t * (1 - L / 2 * t) * ‖G(y, t)‖ ^ 2 + ⟪G(y, t), x - y⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤
  (f + g)(x) - (f + g)(y - t • G(y, t))`. -/
theorem le_compositeObj_sub_proxGradStep
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    {x : H} (hx : g x ≠ ⊤) (y : H) :
    t * (1 - L / 2 * t) * ‖TauCeti.gradMapping gradf g (Real.toNNReal t) y‖ ^ 2 +
        ⟪TauCeti.gradMapping gradf g (Real.toNNReal t) y, x - y⟫_ℝ +
        μ / 2 * ‖x - y‖ ^ 2 ≤
      TauCeti.compositeObj f g x -
        TauCeti.compositeObj f g (y - t • TauCeti.gradMapping gradf g (Real.toNNReal t) y) := by
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  set G := TauCeti.gradMapping gradf g (Real.toNNReal t) y
  set yPlus := TauCeti.proxGradStep gradf g (Real.toNNReal t) y
  have hyPlus_eq : yPlus = y - t • G := by
    simpa only [yPlus, G, hτ_coe] using TauCeti.proxGradStep_eq_sub_smul_gradMapping gradf g hτ y
  rw [← hyPlus_eq]
  have hsm := hf.smooth_upper y yPlus
  have hst := hf.strong_lower y x
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (TauCeti.gradMapping_sub_mem_subdifferential gradf hg.isProper hg.lowerSemicontinuous
      hg.convex_epigraph hτ y) hx
  rw [innerₗ_apply_apply] at hsub
  change (g yPlus).toReal + ⟪x - yPlus, G - gradf y⟫_ℝ ≤ (g x).toReal at hsub
  rw [real_inner_comm (G - gradf y) (x - yPlus), inner_sub_left] at hsub
  have hgrad_cancel :
      ⟪gradf y, x - y⟫_ℝ - ⟪gradf y, yPlus - y⟫_ℝ - ⟪gradf y, x - yPlus⟫_ℝ = 0 := by
    rw [← inner_sub_right, ← inner_sub_right,
      show x - y - (yPlus - y) - (x - yPlus) = (0 : H) by abel, inner_zero_right]
  have hG_in : ⟪G, x - yPlus⟫_ℝ = ⟪G, x - y⟫_ℝ + t * ‖G‖ ^ 2 := by
    rw [show x - yPlus = (x - y) + t • G by rw [hyPlus_eq]; abel, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hy_norm : ‖yPlus - y‖ ^ 2 = t ^ 2 * ‖G‖ ^ 2 := by
    rw [show yPlus - y = -(t • G) by rw [hyPlus_eq]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le, mul_pow]
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]
  rw [hy_norm] at hsm
  rw [hG_in] at hsub
  linarith [show t * ‖G‖ ^ 2 - L / 2 * (t ^ 2 * ‖G‖ ^ 2) =
    t * (1 - L / 2 * t) * ‖G‖ ^ 2 by ring]

/-- Extended-real strongly convex three-point inequality for the proximal-gradient mapping, valid
for all `x y : H` without restricting `x` to the effective domain of `g`. -/
theorem le_erealCompositeObj_sub_proxGradStep
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    (x y : H) :
    ((t * (1 - L / 2 * t) * ‖TauCeti.gradMapping gradf g (Real.toNNReal t) y‖ ^ 2 +
        ⟪TauCeti.gradMapping gradf g (Real.toNNReal t) y, x - y⟫_ℝ +
        μ / 2 * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤
      TauCeti.erealCompositeObj f g x -
        TauCeti.erealCompositeObj f g
          (y - t • TauCeti.gradMapping gradf g (Real.toNNReal t) y) := by
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  set yPlus := TauCeti.proxGradStep gradf g (Real.toNNReal t) y
  have hyPlus_eq : yPlus = y - t • TauCeti.gradMapping gradf g (Real.toNNReal t) y := by
    simpa only [yPlus, hτ_coe] using TauCeti.proxGradStep_eq_sub_smul_gradMapping gradf g hτ y
  have hyPlus_top : g yPlus ≠ ⊤ :=
    TauCeti.apply_proxGradStep_ne_top gradf hg.isProper hg.lowerSemicontinuous
      hg.convex_epigraph hτ y
  rw [← hyPlus_eq, TauCeti.erealCompositeObj_eq_coe_compositeObj (hg.isProper.ne_bot yPlus)
    hyPlus_top]
  rcases eq_or_ne (g x) ⊤ with hx_top | hx_top
  · rw [TauCeti.erealCompositeObj_eq_top_iff.mpr hx_top]
    exact le_top
  · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg.isProper.ne_bot x) hx_top,
      ← EReal.coe_sub, EReal.coe_le_coe_iff, hyPlus_eq]
    exact le_compositeObj_sub_proxGradStep hf hg ht hx_top y

/-- Extended-real smooth convex three-point inequality at step size `t = 1 / L` and `μ = 0`. -/
theorem le_erealCompositeObj_sub_proxGradStep_inv_lip
    {L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf : IsSmoothConvex L f gradf) (hg : IsProperClosedConvex g) (x y : H) :
    ((1 / (2 * L) * ‖TauCeti.gradMapping gradf g (Real.toNNReal (1 / L)) y‖ ^ 2 +
        ⟪TauCeti.gradMapping gradf g (Real.toNNReal (1 / L)) y, x - y⟫_ℝ : ℝ) : EReal) ≤
      TauCeti.erealCompositeObj f g x -
        TauCeti.erealCompositeObj f g
          (y - (1 / L) • TauCeti.gradMapping gradf g (Real.toNNReal (1 / L)) y) := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  have hbase := le_erealCompositeObj_sub_proxGradStep (isSmoothStronglyConvex_zero_iff.mpr hf)
    hg (one_div_pos.mpr hL) x y
  have hcoeff : 1 / L * (1 - L / 2 * (1 / L)) = 1 / (2 * L) := by
    field_simp
    ring
  simpa only [hcoeff, zero_div, zero_mul, add_zero] using hbase

/-- Real-valued smooth convex three-point inequality at step size `t = 1 / L` and `μ = 0` for any
`x` in the effective domain `g x ≠ ⊤` and `y : H`. -/
theorem le_compositeObj_sub_proxGradStep_inv_lip
    {L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf : IsSmoothConvex L f gradf) (hg : IsProperClosedConvex g) {x : H} (hx : g x ≠ ⊤)
    (y : H) :
    1 / (2 * L) * ‖TauCeti.gradMapping gradf g (Real.toNNReal (1 / L)) y‖ ^ 2 +
        ⟪TauCeti.gradMapping gradf g (Real.toNNReal (1 / L)) y, x - y⟫_ℝ ≤
      TauCeti.compositeObj f g x -
        TauCeti.compositeObj f g
          (y - (1 / L) • TauCeti.gradMapping gradf g (Real.toNNReal (1 / L)) y) := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  have hbase := le_compositeObj_sub_proxGradStep (isSmoothStronglyConvex_zero_iff.mpr hf)
    hg (one_div_pos.mpr hL) hx y
  have hcoeff : 1 / L * (1 - L / 2 * (1 / L)) = 1 / (2 * L) := by
    field_simp
    ring
  simpa only [hcoeff, zero_div, zero_mul, add_zero] using hbase

end BasicLemmas

/-! ### Proximal-gradient contraction factor and norm monotonicity -/

section ContractionFactor

/-- Worst-case linear contraction factor $\rho(t) := \max\{|1 - Lt|, |1 - \mu t|\}$ of a
proximal-gradient step with step size `t` on $\mathcal{S}^{1,1}_{\mu, L}$. -/
def proxContractionFactor (μ L t : ℝ) : ℝ :=
  max |1 - L * t| |1 - μ * t|

/-- Defining formula for `Papers.arxiv_2212_07149.proxContractionFactor`. -/
theorem proxContractionFactor_def (μ L t : ℝ) :
    proxContractionFactor μ L t = max |1 - L * t| |1 - μ * t| := rfl

@[simp, grind .]
theorem proxContractionFactor_nonneg (μ L t : ℝ) :
    0 ≤ proxContractionFactor μ L t :=
  le_max_of_le_left (abs_nonneg _)

/-- At `μ = 0`, `0 < L`, and step size `0 < t ≤ 2 / L`, the contraction factor
`proxContractionFactor 0 L t` equals `1`. -/
theorem proxContractionFactor_zero_mu_eq_one {L t : ℝ}
    (hL : 0 < L) (ht : 0 < t) (htL : t ≤ 2 / L) :
    proxContractionFactor 0 L t = 1 := by
  rw [proxContractionFactor_def, zero_mul, sub_zero, abs_one, max_eq_right_iff, abs_le]
  have hLt_pos : 0 < L * t := mul_pos hL ht
  have htL' : t * L ≤ 2 := (le_div_iff₀ hL).mp htL
  exact ⟨by linarith, by linarith⟩

end ContractionFactor

section NormMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Existence of a regularizer subgradient `sPlus ∈ ∂g(x⁺)` at
`x⁺ = proxGradStep gradf g (Real.toNNReal t) x` (`0 < t`) satisfying the forward–backward update
identity `x⁺ = x - t • (gradf x + sPlus)`. -/
theorem exists_mem_subdifferential_proxGradStep_eq (gradf : H → H) {g : H → EReal} {t : ℝ}
    (hg : IsProperClosedConvex g) (ht : 0 < t) (x : H) :
    ∃ sPlus ∈ TauCeti.subdifferential (innerₗ H) g
        (TauCeti.proxGradStep gradf g (Real.toNNReal t) x),
      TauCeti.proxGradStep gradf g (Real.toNNReal t) x = x - t • (gradf x + sPlus) := by
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  refine ⟨TauCeti.gradMapping gradf g (Real.toNNReal t) x - gradf x,
    TauCeti.gradMapping_sub_mem_subdifferential gradf hg.isProper hg.lowerSemicontinuous
      hg.convex_epigraph hτ x, ?_⟩
  rw [add_sub_cancel]
  simpa only [hτ_coe] using TauCeti.proxGradStep_eq_sub_smul_gradMapping gradf g hτ x

/-- Explicit composite subgradient witness at the updated proximal-gradient point `x⁺`: for `f` in
$\mathcal{S}^{1,1}_{\mu, L}$, `g` in $\Gamma_0(H)$, and `0 < t`,
`gradf x⁺ + (gradMapping gradf g (Real.toNNReal t) x - gradf x)` belongs to `∂(f + g)(x⁺)`. -/
theorem add_gradMapping_sub_grad_mem_subdifferential
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    (x : H) :
    gradf (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) +
        (TauCeti.gradMapping gradf g (Real.toNNReal t) x - gradf x) ∈
      TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
        (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) := by
  rw [mem_subdifferential_erealCompositeObj_iff hf.convexOn hf.hasFDerivAt
    hg.isProper hg.convex_epigraph, add_sub_cancel_left]
  exact TauCeti.gradMapping_sub_mem_subdifferential gradf hg.isProper hg.lowerSemicontinuous
    hg.convex_epigraph (Real.toNNReal_pos.mpr ht) x

/-- For `f` in $\mathcal{S}^{1,1}_{\mu, L}$, `g` in $\Gamma_0(H)$, `0 < t`, and every `x : H`,
the composite subdifferential `∂(f + g)(x⁺)` at `x⁺ = proxGradStep gradf g (Real.toNNReal t) x` is
nonempty. -/
theorem nonempty_subdifferential_erealCompositeObj_proxGradStep
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    (x : H) :
    (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
      (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)).Nonempty :=
  ⟨_, add_gradMapping_sub_grad_mem_subdifferential hf hg ht x⟩

/-- Tight contraction bound on the composite subgradient witness at `x⁺`: for `f` in
$\mathcal{S}^{1,1}_{\mu, L}$, `g` in $\Gamma_0(H)$, `0 < t`, and `x : H`,
`‖gradf x⁺ + (G(x, t) - gradf x)‖ ≤ proxContractionFactor μ L t * ‖G(x, t)‖`. -/
theorem norm_grad_proxGradStep_add_subgrad_le
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    (x : H) :
    ‖gradf (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) +
        (TauCeti.gradMapping gradf g (Real.toNNReal t) x - gradf x)‖ ≤
      proxContractionFactor μ L t *
        ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ := by
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  obtain ⟨sPlus, _, hxPlus_eq⟩ := exists_mem_subdifferential_proxGradStep_eq gradf hg ht x
  set xPlus := TauCeti.proxGradStep gradf g (Real.toNNReal t) x
  set Gx := TauCeti.gradMapping gradf g (Real.toNNReal t) x
  have hGx_eq : Gx = gradf x + sPlus := by
    dsimp only [Gx]
    rw [TauCeti.gradMapping_of_pos gradf g hτ x, hτ_coe,
      show x - xPlus = t • (gradf x + sPlus) by rw [hxPlus_eq]; abel, inv_smul_smul₀ ht.ne']
  have hsPlus_eq : Gx - gradf x = sPlus := by rw [hGx_eq, add_sub_cancel_left]
  rw [hsPlus_eq]
  set Δx := xPlus - x
  set Δg := gradf xPlus - gradf x
  have hΔx_eq : Δx = -(t • (gradf x + sPlus)) := by
    dsimp only [Δx]
    rw [hxPlus_eq]
    abel
  have hΔx_norm : ‖Δx‖ ^ 2 = t ^ 2 * ‖Gx‖ ^ 2 := by
    rw [hΔx_eq, ← hGx_eq, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  have hvec_id : t • (gradf xPlus + sPlus) = -(Δx - t • Δg) := by
    dsimp only [Δg]
    rw [hΔx_eq]
    module
  have hlhs_sq : t ^ 2 * ‖gradf xPlus + sPlus‖ ^ 2 =
      ‖Δx‖ ^ 2 - 2 * t * ⟪Δg, Δx⟫_ℝ + t ^ 2 * ‖Δg‖ ^ 2 := by
    have h1 : t ^ 2 * ‖gradf xPlus + sPlus‖ ^ 2 = ‖t • (gradf xPlus + sPlus)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
    rw [h1, hvec_id, norm_neg, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.le,
      real_inner_smul_right, real_inner_comm Δx Δg, mul_pow]
    ring
  have hinterp : μ * L / (μ + L) * ‖Δx‖ ^ 2 + 1 / (μ + L) * ‖Δg‖ ^ 2 ≤ ⟪Δg, Δx⟫_ℝ :=
    hf.inner_grad_sub_ge xPlus x
  have hbds : μ * ‖Δx‖ ≤ ‖Δg‖ ∧ ‖Δg‖ ≤ L * ‖Δx‖ := hf.norm_grad_sub_bounds xPlus x
  have hlow_sq : μ ^ 2 * ‖Δx‖ ^ 2 ≤ ‖Δg‖ ^ 2 := by
    have hnn : 0 ≤ μ * ‖Δx‖ := mul_nonneg hf.nonneg_mu (norm_nonneg _)
    nlinarith [hbds.1, norm_nonneg Δg]
  have hupp_sq : ‖Δg‖ ^ 2 ≤ L ^ 2 * ‖Δx‖ ^ 2 := by
    nlinarith [hbds.2, norm_nonneg Δg, mul_nonneg hf.pos_lip.le (norm_nonneg Δx)]
  have hsum_pos : 0 < μ + L := add_pos_of_nonneg_of_pos hf.nonneg_mu hf.pos_lip
  have hsum_ne : μ + L ≠ 0 := hsum_pos.ne'
  have hstep1 : t ^ 2 * ‖gradf xPlus + sPlus‖ ^ 2 ≤
      (1 - 2 * t * (μ * L / (μ + L))) * ‖Δx‖ ^ 2 + t * (t - 2 / (μ + L)) * ‖Δg‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hinterp (by positivity : 0 ≤ 2 * t)
    have hdist : ‖Δx‖ ^ 2 - 2 * t * (μ * L / (μ + L) * ‖Δx‖ ^ 2 + 1 / (μ + L) * ‖Δg‖ ^ 2) +
        t ^ 2 * ‖Δg‖ ^ 2 =
        (1 - 2 * t * (μ * L / (μ + L))) * ‖Δx‖ ^ 2 + t * (t - 2 / (μ + L)) * ‖Δg‖ ^ 2 := by
      ring
    linarith [hlhs_sq, hdist]
  have hstep2 : (1 - 2 * t * (μ * L / (μ + L))) * ‖Δx‖ ^ 2 +
      t * (t - 2 / (μ + L)) * ‖Δg‖ ^ 2 ≤
      proxContractionFactor μ L t ^ 2 * ‖Δx‖ ^ 2 := by
    rcases le_or_gt (2 / (μ + L)) t with hge | hlt
    · have hc_nn : 0 ≤ t * (t - 2 / (μ + L)) := mul_nonneg ht.le (sub_nonneg.mpr hge)
      have hm := mul_le_mul_of_nonneg_left hupp_sq hc_nn
      have hid : 1 - 2 * t * (μ * L / (μ + L)) + t * (t - 2 / (μ + L)) * L ^ 2 =
          (1 - L * t) ^ 2 := by
        field_simp
        ring
      have hmax : (1 - L * t) ^ 2 ≤ proxContractionFactor μ L t ^ 2 := by
        rw [← sq_abs (1 - L * t), proxContractionFactor_def]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      nlinarith [sq_nonneg ‖Δx‖]
    · have hc_np : t * (t - 2 / (μ + L)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hlt.le)
      have hm := mul_le_mul_of_nonpos_left hlow_sq hc_np
      have hid : 1 - 2 * t * (μ * L / (μ + L)) + t * (t - 2 / (μ + L)) * μ ^ 2 =
          (1 - μ * t) ^ 2 := by
        field_simp
        ring
      have hmax : (1 - μ * t) ^ 2 ≤ proxContractionFactor μ L t ^ 2 := by
        rw [← sq_abs (1 - μ * t), proxContractionFactor_def]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      nlinarith [sq_nonneg ‖Δx‖]
  have hsq_le : ‖gradf xPlus + sPlus‖ ^ 2 ≤
      (proxContractionFactor μ L t * ‖Gx‖) ^ 2 := by
    have hcomb : t ^ 2 * ‖gradf xPlus + sPlus‖ ^ 2 ≤
        t ^ 2 * (proxContractionFactor μ L t * ‖Gx‖) ^ 2 := by
      have hrhs : proxContractionFactor μ L t ^ 2 * ‖Δx‖ ^ 2 =
          t ^ 2 * (proxContractionFactor μ L t * ‖Gx‖) ^ 2 := by
        rw [hΔx_norm]
        ring
      linarith
    exact le_of_mul_le_mul_left hcomb (sq_pos_of_pos ht)
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (proxContractionFactor_nonneg μ L t) (norm_nonneg _))).mp hsq_le

/-- Subgradient contraction inequality of Taylor–Hendrickx–Glineur recovered from
`norm_grad_proxGradStep_add_subgrad_le`: for any `s ∈ ∂g(x)`,
`‖gradf x⁺ + (G(x, t) - gradf x)‖ ≤ proxContractionFactor μ L t * ‖gradf x + s‖`. -/
theorem norm_grad_proxGradStep_add_subgrad_le_mul_norm_subgrad
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    {x s : H} (hs : s ∈ TauCeti.subdifferential (innerₗ H) g x) :
    ‖gradf (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) +
        (TauCeti.gradMapping gradf g (Real.toNNReal t) x - gradf x)‖ ≤
      proxContractionFactor μ L t * ‖gradf x + s‖ := by
  have hmem : gradf x + s ∈
      TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x := by
    rw [mem_subdifferential_erealCompositeObj_iff hf.convexOn hf.hasFDerivAt
      hg.isProper hg.convex_epigraph, add_sub_cancel_left]
    exact hs
  exact (norm_grad_proxGradStep_add_subgrad_le hf hg ht x).trans
    (mul_le_mul_of_nonneg_left
      (norm_gradMapping_le_norm_of_mem_subdifferential hf hg ht hmem)
      (proxContractionFactor_nonneg μ L t))

/-- Unconditional real-valued norm-monotonicity pair at
`x⁺ = proxGradStep gradf g (Real.toNNReal t) x`: for every `x : H` (since `∂(f + g)(x⁺)` is
always nonempty),
`‖G(x⁺, t)‖ ≤ infDist 0 (∂(f + g)(x⁺)) ≤ proxContractionFactor μ L t * ‖G(x, t)‖`. -/
theorem norm_gradMapping_proxGradStep_le_infDist_and_mul
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    (x : H) :
    ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
        (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ ≤
      Metric.infDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
          (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)) ∧
    Metric.infDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
          (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)) ≤
      proxContractionFactor μ L t *
        ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ := by
  refine ⟨norm_gradMapping_le_infDist_subdifferential hf hg ht
    (nonempty_subdifferential_erealCompositeObj_proxGradStep hf hg ht x), ?_⟩
  have hdist := Metric.infDist_le_dist_of_mem
    (add_gradMapping_sub_grad_mem_subdifferential hf hg ht x) (x := (0 : H))
  rw [dist_zero_left] at hdist
  exact hdist.trans (norm_grad_proxGradStep_add_subgrad_le hf hg ht x)

/-- Contraction of the proximal-gradient mapping norm across one step: for `f` in
$\mathcal{S}^{1,1}_{\mu, L}$, `g` in $\Gamma_0(H)$, `0 < t`, and every `x : H`,
`‖G(x⁺, t)‖ ≤ proxContractionFactor μ L t * ‖G(x, t)‖`. -/
theorem norm_gradMapping_proxGradStep_le_mul
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    (x : H) :
    ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
        (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ ≤
      proxContractionFactor μ L t *
        ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ := by
  have h := norm_gradMapping_proxGradStep_le_infDist_and_mul hf hg ht x
  exact h.1.trans h.2

/-- Full four-term norm-monotonicity chain in `ℝ≥0∞` via `Metric.infEDist`, valid unconditionally
for all `x : H` (including points where `∂(f + g)(x) = ∅`):
`‖G(x⁺, t)‖ ≤ d(0, ∂(f + g)(x⁺)) ≤ ρ(t) ‖G(x, t)‖ ≤ ρ(t) d(0, ∂(f + g)(x))`. -/
theorem ennreal_norm_gradMapping_proxGradStep_chain
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    (x : H) :
    ENNReal.ofReal ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
        (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ ≤
      Metric.infEDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
          (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)) ∧
    Metric.infEDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
          (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)) ≤
      ENNReal.ofReal (proxContractionFactor μ L t) *
        ENNReal.ofReal ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ∧
    ENNReal.ofReal (proxContractionFactor μ L t) *
        ENNReal.ofReal ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ≤
      ENNReal.ofReal (proxContractionFactor μ L t) *
        Metric.infEDist 0
          (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x) := by
  refine ⟨ennreal_norm_gradMapping_le_infEdist_subdifferential hf hg ht _, ?_, ?_⟩
  · have hed := Metric.infEDist_le_edist_of_mem
      (add_gradMapping_sub_grad_mem_subdifferential hf hg ht x) (x := (0 : H))
    rw [edist_dist, dist_zero_left] at hed
    exact hed.trans ((ENNReal.ofReal_le_ofReal
      (norm_grad_proxGradStep_add_subgrad_le hf hg ht x)).trans_eq
      (ENNReal.ofReal_mul (proxContractionFactor_nonneg μ L t)))
  · gcongr
    exact ennreal_norm_gradMapping_le_infEdist_subdifferential hf hg ht x

/-- Full four-term norm-monotonicity chain in `ℝ` via `Metric.infDist` whenever
`∂(f + g)(x)` is nonempty. -/
theorem norm_gradMapping_proxGradStep_chain
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    {x : H}
    (hne : (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x).Nonempty) :
    ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
        (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ ≤
      Metric.infDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
          (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)) ∧
    Metric.infDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
          (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)) ≤
      proxContractionFactor μ L t *
        ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ∧
    proxContractionFactor μ L t *
        ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ≤
      proxContractionFactor μ L t *
        Metric.infDist 0
          (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x) := by
  obtain ⟨h1, h2⟩ := norm_gradMapping_proxGradStep_le_infDist_and_mul hf hg ht x
  exact ⟨h1, h2, mul_le_mul_of_nonneg_left
    (norm_gradMapping_le_infDist_subdifferential hf hg ht hne)
    (proxContractionFactor_nonneg μ L t)⟩

/-- Monotonicity `‖G(x⁺, t)‖ ≤ ‖G(x, t)‖` of the proximal-gradient mapping norm for smooth convex
`f` in $\mathcal{F}^{1,1}_L$, `g` in $\Gamma_0(H)$, and step size `0 < t ≤ 2 / L`. -/
theorem norm_gradMapping_proxGradStep_le_of_isSmoothConvex
    {L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothConvex L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    (htL : t ≤ 2 / L) (x : H) :
    ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
        (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ ≤
      ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ := by
  have h := norm_gradMapping_proxGradStep_le_mul (isSmoothStronglyConvex_zero_iff.mpr hf) hg ht x
  rwa [proxContractionFactor_zero_mu_eq_one hf.pos_lip ht htL, one_mul] at h

/-- Full four-term smooth-convex norm-monotonicity chain in `ℝ≥0∞` for `f` in
$\mathcal{F}^{1,1}_L$, `g` in $\Gamma_0(H)$, `0 < t ≤ 2 / L`, and all `x : H`:
`‖G(x⁺, t)‖ ≤ d(0, ∂(f + g)(x⁺)) ≤ ‖G(x, t)‖ ≤ d(0, ∂(f + g)(x))`. -/
theorem ennreal_norm_gradMapping_proxGradStep_chain_of_isSmoothConvex
    {L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothConvex L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    (htL : t ≤ 2 / L) (x : H) :
    ENNReal.ofReal ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
        (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ ≤
      Metric.infEDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
          (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)) ∧
    Metric.infEDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
          (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)) ≤
      ENNReal.ofReal ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ∧
    ENNReal.ofReal ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ≤
      Metric.infEDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x) := by
  have h := ennreal_norm_gradMapping_proxGradStep_chain
    (isSmoothStronglyConvex_zero_iff.mpr hf) hg ht x
  rwa [proxContractionFactor_zero_mu_eq_one hf.pos_lip ht htL, ENNReal.ofReal_one,
    one_mul, one_mul] at h

/-- Full four-term smooth-convex norm-monotonicity chain in `ℝ` via `Metric.infDist` for `f` in
$\mathcal{F}^{1,1}_L$, `g` in $\Gamma_0(H)$, `0 < t ≤ 2 / L`, and `x` with `∂(f + g)(x)`
nonempty. -/
theorem norm_gradMapping_proxGradStep_chain_of_isSmoothConvex
    {L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothConvex L f gradf) (hg : IsProperClosedConvex g) (ht : 0 < t)
    (htL : t ≤ 2 / L) {x : H}
    (hne : (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x).Nonempty) :
    ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
        (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ ≤
      Metric.infDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
          (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)) ∧
    Metric.infDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g)
          (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)) ≤
      ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ∧
    ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ≤
      Metric.infDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x) := by
  have h := norm_gradMapping_proxGradStep_chain
    (isSmoothStronglyConvex_zero_iff.mpr hf) hg ht hne
  rwa [proxContractionFactor_zero_mu_eq_one hf.pos_lip ht htL, one_mul, one_mul] at h

/-- Exact attainment of the worst-case contraction factor $\rho(t) = \max\{|1 - Lt|, |1 - \mu t|\}$
(Remark 3.1): on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`), whenever `0 < μ` or
`|1 - μ * t| ≤ |1 - L * t|`, there exist `f ∈ S^{1,1}_{μ, L}` (`g = 0`) and `x` with
`‖G(x, t)‖ > 0` achieving exact equality `‖G(x⁺, t)‖ = ρ(t) * ‖G(x, t)‖`. -/
theorem exists_proxContractionFactor_attained {n : ℕ} [NeZero n] {μ L t : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 < L) (hμL : μ ≤ L) (ht : 0 < t)
    (hpos : 0 < μ ∨ |1 - μ * t| ≤ |1 - L * t|) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (x : EuclideanSpace ℝ (Fin n)),
      IsSmoothStronglyConvex μ L f gradf ∧
        TauCeti.gradMapping gradf (0 : EuclideanSpace ℝ (Fin n) → EReal)
          (Real.toNNReal t) x ≠ 0 ∧
        ‖TauCeti.gradMapping gradf (0 : EuclideanSpace ℝ (Fin n) → EReal) (Real.toNNReal t)
            (TauCeti.proxGradStep gradf (0 : EuclideanSpace ℝ (Fin n) → EReal)
              (Real.toNNReal t) x)‖ =
          proxContractionFactor μ L t *
            ‖TauCeti.gradMapping gradf (0 : EuclideanSpace ℝ (Fin n) → EReal)
              (Real.toNNReal t) x‖ := by
  let c : ℝ := if |1 - μ * t| ≤ |1 - L * t| then L else μ
  have hc_pos : 0 < c := by
    dsimp only [c]
    split_ifs with hle
    · exact hL
    · push Not at hle
      rcases hpos with hμ_pos | hle'
      · exact hμ_pos
      · linarith
  have hμc : μ ≤ c := by
    dsimp only [c]
    split_ifs <;> linarith
  have hcL : c ≤ L := by
    dsimp only [c]
    split_ifs <;> linarith
  have hc_rho : |1 - c * t| = proxContractionFactor μ L t := by
    rw [proxContractionFactor_def]
    dsimp only [c]
    split_ifs with hle
    · exact (max_eq_left hle).symm
    · push Not at hle
      exact (max_eq_right hle.le).symm
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (c / 2) * ‖z‖ ^ 2
  let gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ c • z
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have hd : ∀ z : EuclideanSpace ℝ (Fin n), HasFDerivAt f (innerSL ℝ (gradf z)) z := fun z ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hεc : 0 < 2 * ε / c := div_pos (mul_pos zero_lt_two hε) hc_pos
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hεc] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hdiff : f (z + v) - f z - ⟪gradf z, v⟫_ℝ = (c / 2) * ‖v‖ ^ 2 := by
      simp only [f, gradf, real_inner_smul_left, norm_add_sq_real]
      ring
    simp only [innerSL_apply_apply, hdiff, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (c / 2) * ‖v‖ ^ 2)]
    have hhc : (c / 2) * ‖v‖ ≤ ε := by
      have hmul := mul_le_mul_of_nonneg_left hv.le (by positivity : 0 ≤ c / 2)
      have hc_ne : c ≠ 0 := hc_pos.ne'
      have heq : c / 2 * (2 * ε / c) = ε := by field_simp
      linarith
    calc (c / 2) * ‖v‖ ^ 2 = ((c / 2) * ‖v‖) * ‖v‖ := by ring
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hhc (norm_nonneg v)
  have hf_sc : IsSmoothStronglyConvex μ L f gradf := by
    rw [isSmoothStronglyConvex_iff]
    refine ⟨hμ, hL, hd, fun u v ↦ ?_, fun u v ↦ ?_⟩
    · have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
      have hnn : 0 ≤ (c - μ) / 2 * ‖v - u‖ ^ 2 := by
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr hμc) zero_le_two) (sq_nonneg _)
      dsimp only [f, gradf]
      rw [hnsq, real_inner_smul_left]
      linarith
    · have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
      have hnn : 0 ≤ (L - c) / 2 * ‖v - u‖ ^ 2 := by
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr hcL) zero_le_two) (sq_nonneg _)
      dsimp only [f, gradf]
      rw [hnsq, real_inner_smul_left]
      linarith
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  have hx_ne : x ≠ 0 := by
    intro h0
    have hc0 := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z 0) h0
    simp [x] at hc0
  have hGx : TauCeti.gradMapping gradf (0 : EuclideanSpace ℝ (Fin n) → EReal)
      (Real.toNNReal t) x = c • x :=
    TauCeti.gradMapping_zero_regularizer gradf hτ x
  have hGx_ne : TauCeti.gradMapping gradf (0 : EuclideanSpace ℝ (Fin n) → EReal)
      (Real.toNNReal t) x ≠ 0 := by
    rw [hGx]
    exact smul_ne_zero hc_pos.ne' hx_ne
  have hxPlus : TauCeti.proxGradStep gradf (0 : EuclideanSpace ℝ (Fin n) → EReal)
      (Real.toNNReal t) x = (1 - c * t) • x := by
    rw [TauCeti.proxGradStep_eq_sub_smul_gradMapping gradf 0 hτ x, hτ_coe, hGx]
    module
  have hGxPlus : TauCeti.gradMapping gradf (0 : EuclideanSpace ℝ (Fin n) → EReal)
      (Real.toNNReal t)
      (TauCeti.proxGradStep gradf (0 : EuclideanSpace ℝ (Fin n) → EReal)
        (Real.toNNReal t) x) = (1 - c * t) • (c • x) := by
    rw [hxPlus, TauCeti.gradMapping_zero_regularizer gradf hτ]
    module
  refine ⟨f, gradf, x, hf_sc, hGx_ne, ?_⟩
  rw [hGxPlus, hGx, norm_smul, Real.norm_eq_abs, hc_rho]

/-- Arbitrarily sharp attainment of $\rho(t)$ across the entire parameter regime `0 ≤ μ ≤ L`,
`0 < L`, `0 < t` (including `μ = 0` and `0 < t < 2 / L`): for every `ε > 0`, there exist
`f ∈ S^{1,1}_{μ, L}` (`g = 0`) and `x` with `‖G(x, t)‖ > 0` such that
`(ρ(t) - ε) * ‖G(x, t)‖ < ‖G(x⁺, t)‖`. -/
theorem exists_proxContractionFactor_sub_lt {n : ℕ} [NeZero n] {μ L t ε : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 < L) (hμL : μ ≤ L) (ht : 0 < t) (hε : 0 < ε) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (x : EuclideanSpace ℝ (Fin n)),
      IsSmoothStronglyConvex μ L f gradf ∧
        TauCeti.gradMapping gradf (0 : EuclideanSpace ℝ (Fin n) → EReal)
          (Real.toNNReal t) x ≠ 0 ∧
        (proxContractionFactor μ L t - ε) *
            ‖TauCeti.gradMapping gradf (0 : EuclideanSpace ℝ (Fin n) → EReal)
              (Real.toNNReal t) x‖ <
          ‖TauCeti.gradMapping gradf (0 : EuclideanSpace ℝ (Fin n) → EReal) (Real.toNNReal t)
            (TauCeti.proxGradStep gradf (0 : EuclideanSpace ℝ (Fin n) → EReal)
              (Real.toNNReal t) x)‖ := by
  by_cases hpos : 0 < μ ∨ |1 - μ * t| ≤ |1 - L * t|
  · obtain ⟨f, gradf, x, hf_sc, hGx_ne, heq⟩ :=
      exists_proxContractionFactor_attained (n := n) hμ hL hμL ht hpos
    refine ⟨f, gradf, x, hf_sc, hGx_ne, ?_⟩
    rw [heq]
    exact mul_lt_mul_of_pos_right (sub_lt_self _ hε) (norm_pos_iff.mpr hGx_ne)
  · push Not at hpos
    obtain ⟨hμ0, hlt⟩ := hpos
    have hμ_eq : μ = 0 := le_antisymm hμ0 hμ
    subst hμ_eq
    have hlt_abs : |1 - L * t| < 1 := by simpa using hlt
    have hgap_pos : 0 < 1 - |1 - L * t| := sub_pos.mpr hlt_abs
    have htL : t ≤ 2 / L := by
      have hLt_lt : L * t < 2 := by linarith [(abs_lt.mp hlt_abs).1]
      rw [le_div_iff₀ hL]
      linarith [mul_comm t L]
    have hrho1 : proxContractionFactor 0 L t = 1 :=
      proxContractionFactor_zero_mu_eq_one hL ht htL
    let c : ℝ := min (L / 2) (min (ε / (2 * t)) ((1 - |1 - L * t|) / (2 * t)))
    have hc_pos : 0 < c := by
      dsimp only [c]
      positivity
    have hcL : c ≤ L := le_trans (min_le_left _ _) (by linarith)
    have hct_lt : c * t < ε := by
      have hc1 : c ≤ ε / (2 * t) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hmul := mul_le_mul_of_nonneg_right hc1 ht.le
      have ht_ne : t ≠ 0 := ht.ne'
      have heq : ε / (2 * t) * t = ε / 2 := by field_simp
      linarith
    have hct_gap : c * t ≤ 1 - |1 - L * t| := by
      have hc2 : c ≤ (1 - |1 - L * t|) / (2 * t) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hc2 ht.le
      have ht_ne : t ≠ 0 := ht.ne'
      have heq : (1 - |1 - L * t|) / (2 * t) * t = (1 - |1 - L * t|) / 2 := by field_simp
      linarith
    have hct_le1 : c * t ≤ 1 := by linarith [abs_nonneg (1 - L * t)]
    obtain ⟨f, gradf, x, hf_sc, hGx_ne, heq⟩ :=
      exists_proxContractionFactor_attained (n := n) hc_pos.le hL hcL ht (Or.inl hc_pos)
    refine ⟨f, gradf, x, hf_sc.mono le_rfl hc_pos.le le_rfl, hGx_ne, ?_⟩
    rw [heq, hrho1]
    have hrho_c : proxContractionFactor c L t = 1 - c * t := by
      rw [proxContractionFactor_def, abs_of_nonneg (sub_nonneg.mpr hct_le1)]
      exact max_eq_right (by linarith)
    rw [hrho_c]
    exact mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.mpr hGx_ne)

omit [CompleteSpace H] in
/-- Equivalence in Remark 3.1 between universal subdifferential contraction
`∀ s ∈ ∂g(x), ‖w‖ ≤ ρ * ‖gradf x + s‖` and distance contraction
`‖w‖ ≤ ρ * Metric.infDist 0 (∂(f + g)(x))` when `∂(f + g)(x)` is nonempty and `0 ≤ ρ`. -/
theorem forall_subdifferential_norm_le_iff_infDist_le
    {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf_conv : ConvexOn ℝ univ f)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hg : IsProperClosedConvex g) {x : H}
    (hne : (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x).Nonempty)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (w : H) :
    (∀ s ∈ TauCeti.subdifferential (innerₗ H) g x, ‖w‖ ≤ ρ * ‖gradf x + s‖) ↔
      ‖w‖ ≤ ρ * Metric.infDist 0
        (TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x) := by
  have hsum :=
    subdifferential_erealCompositeObj_eq hf_conv hf_deriv hg.isProper hg.convex_epigraph x
  constructor
  · intro hall
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · obtain ⟨v, hv⟩ := hne
      rw [hsum, Set.mem_image] at hv
      obtain ⟨s, hs, rfl⟩ := hv
      have hw0 := hall s hs
      simpa only [zero_mul] using hw0
    · rw [← div_le_iff₀' hρ_pos]
      refine (Metric.le_infDist hne).mpr fun v hv ↦ ?_
      rw [hsum, Set.mem_image] at hv
      obtain ⟨s, hs, rfl⟩ := hv
      rw [dist_zero_left, div_le_iff₀' hρ_pos]
      exact hall s hs
  · intro hinf s hs
    have hmem : gradf x + s ∈
        TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x := by
      rw [hsum]
      exact Set.mem_image_of_mem _ hs
    have hdist := Metric.infDist_le_dist_of_mem hmem (x := (0 : H))
    rw [dist_zero_left] at hdist
    exact hinf.trans (mul_le_mul_of_nonneg_left hdist hρ)

/-- Unconditional exact attainment of the worst-case contraction factor
$\rho(t) = \max\{|1 - Lt|, |1 - \mu t|\}$ (Remark 3.1) across the entire parameter regime
`0 ≤ μ ≤ L`, `0 < L`, `0 < t`: on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`), there exist
`f ∈ S^{1,1}_{μ, L}`, `g ∈ Γ₀`, and `x` with `G(x, t) ≠ 0` achieving exact equality
`‖G(x⁺, t)‖ = ρ(t) * ‖G(x, t)‖`. -/
theorem exists_proxContractionFactor_eq {n : ℕ} [NeZero n] {μ L t : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 < L) (hμL : μ ≤ L) (ht : 0 < t) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (g : EuclideanSpace ℝ (Fin n) → EReal)
      (x : EuclideanSpace ℝ (Fin n)),
      IsSmoothStronglyConvex μ L f gradf ∧
        IsProperClosedConvex g ∧
        TauCeti.gradMapping gradf g (Real.toNNReal t) x ≠ 0 ∧
        ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
            (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ =
          proxContractionFactor μ L t *
            ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ := by
  by_cases hpos : 0 < μ ∨ |1 - μ * t| ≤ |1 - L * t|
  · obtain ⟨f, gradf, x, hf_sc, hGx_ne, heq⟩ :=
      exists_proxContractionFactor_attained (n := n) hμ hL hμL ht hpos
    exact ⟨f, gradf, 0, x, hf_sc, isProperClosedConvex_zero, hGx_ne, heq⟩
  · push Not at hpos
    obtain ⟨hμ0, hlt⟩ := hpos
    have hμ_eq : μ = 0 := le_antisymm hμ0 hμ
    subst hμ_eq
    have hlt_abs : |1 - L * t| < 1 := by simpa using hlt
    have htL : t ≤ 2 / L := by
      have hLt_lt : L * t < 2 := by linarith [(abs_lt.mp hlt_abs).1]
      rw [le_div_iff₀ hL]
      linarith [mul_comm t L]
    have hrho1 : proxContractionFactor 0 L t = 1 :=
      proxContractionFactor_zero_mu_eq_one hL ht htL
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
    let g : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ (⟪e₀, z⟫_ℝ : EReal)
    have hg : IsProperClosedConvex g := by
      refine ⟨TauCeti.isProper_coe (fun z ↦ ⟪e₀, z⟫_ℝ),
        (continuous_coe_real_ereal.comp (innerSL ℝ e₀).continuous).lowerSemicontinuous, ?_⟩
      intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, g, EReal.coe_le_coe_iff] at hp hq ⊢
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        inner_add_right, real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]
    have hf_sc : IsSmoothStronglyConvex 0 L
        (0 : EuclideanSpace ℝ (Fin n) → ℝ) (0 : EuclideanSpace ℝ (Fin n) → _) := by
      rw [isSmoothStronglyConvex_zero_iff, isSmoothConvex_iff]
      refine ⟨hL, fun z ↦ ?_, fun (u v : EuclideanSpace ℝ (Fin n)) ↦ by simp,
        fun (u v : EuclideanSpace ℝ (Fin n)) ↦ ?_⟩
      · refine (hasFDerivAt_const (0 : ℝ) z).congr_fderiv ?_
        ext v
        simp
      · simp only [Pi.zero_apply, inner_zero_left, add_zero, zero_add]
        exact mul_nonneg (div_nonneg hL.le zero_le_two) (sq_nonneg _)
    have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
    have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
    have hprox : ∀ z : EuclideanSpace ℝ (Fin n),
        TauCeti.proximalMap g (Real.toNNReal t) z = z - t • e₀ := fun z ↦ by
      symm
      rw [eq_proximalMap_iff_mem_id_add_smul_subdifferential hg ht]
      refine ⟨e₀, ?_, ?_⟩
      · rw [TauCeti.mem_subdifferential_coe_iff]
        intro u
        rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm u e₀,
          real_inner_comm (z - t • e₀) e₀]
        linarith
      · abel
    have hstep : ∀ z : EuclideanSpace ℝ (Fin n),
        TauCeti.proxGradStep (0 : EuclideanSpace ℝ (Fin n) → _) g (Real.toNNReal t) z =
          z - t • e₀ := fun z ↦ by
      rw [TauCeti.proxGradStep_zero_grad, hprox]
    have hgrad : ∀ z : EuclideanSpace ℝ (Fin n),
        TauCeti.gradMapping (0 : EuclideanSpace ℝ (Fin n) → _) g (Real.toNNReal t) z = e₀ :=
      fun z ↦ by
        rw [TauCeti.gradMapping_of_pos _ g hτ z, hstep, hτ_coe, sub_sub_cancel,
          inv_smul_smul₀ ht.ne']
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have hc0 := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z 0) h0
      simp [e₀] at hc0
    refine ⟨0, 0, g, 0, hf_sc, hg, ?_, ?_⟩
    · rw [hgrad 0]
      exact he₀_ne
    · rw [hstep 0, hgrad _, hgrad 0, hrho1, one_mul]

end NormMonotonicity

/-! ### Refined descent inequalities and classical descent specializations -/

section RefinedDescentSmooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strict positivity of the denominator factor `1 - μ * t` on a nontrivial inner product space
whenever `f` belongs to $\mathcal{S}^{1,1}_{\mu, L}$, `0 < t ≤ 1 / L`, and either `μ < L` or
`t < 1 / L`. -/
theorem one_sub_mul_pos_of_lt [Nontrivial H]
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (ht : 0 < t) (htL : t ≤ 1 / L)
    (h : μ < L ∨ t < 1 / L) :
    0 < 1 - μ * t := by
  have hμL : μ ≤ L := hf.le_lip
  have htL_mul : t * L ≤ 1 := (le_div_iff₀ hf.pos_lip).mp htL
  rcases h with hlt | ht_lt
  · have hμt : μ * t < L * t := mul_lt_mul_of_pos_right hlt ht
    linarith
  · have htL_strict : t * L < 1 := (lt_div_iff₀ hf.pos_lip).mp ht_lt
    have hμt : μ * t ≤ L * t := mul_le_mul_of_nonneg_right hμL ht.le
    linarith

/-- Refined two-point gradient-descent inequality for smooth convex functions without regularizer:
for `f` in $\mathcal{F}^{1,1}_L$ on any real inner product space and `0 < t ≤ 1 / L`,
`f (x - t • gradf x) + t / 2 * ‖gradf x‖ ^ 2 + t / 2 * ‖gradf (x - t • gradf x)‖ ^ 2 ≤ f x`. -/
theorem refined_descent_smooth {L : ℝ} {f : H → ℝ} {gradf : H → H} {t : ℝ}
    (hf : IsSmoothConvex L f gradf) (ht : 0 < t) (htL : t ≤ 1 / L) (x : H) :
    f (x - t • gradf x) + t / 2 * ‖gradf x‖ ^ 2 + t / 2 * ‖gradf (x - t • gradf x)‖ ^ 2 ≤
      f x := by
  have hLL' : L ≤ t⁻¹ := by
    rw [le_inv_comm₀ hf.pos_lip ht]
    simpa only [one_div] using htL
  have hf' : IsSmoothConvex t⁻¹ f gradf := by
    refine ⟨inv_pos.mpr ht, hf.hasFDerivAt, hf.convex_lower, fun u v ↦ ?_⟩
    have hle : L / 2 * ‖v - u‖ ^ 2 ≤ t⁻¹ / 2 * ‖v - u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith [hf.smooth_upper u v]
  set xPlus := x - t • gradf x
  have hbreg := (isSmoothConvex_iff_bregman_ge (inv_pos.mpr ht) hf.hasFDerivAt).mp hf' xPlus x
  have hdiff : x - xPlus = t • gradf x := by
    dsimp only [xPlus]
    abel
  rw [hdiff, real_inner_smul_right, norm_sub_sq_real] at hbreg
  have ht_ne : t ≠ 0 := ht.ne'
  have halg : t * ⟪gradf xPlus, gradf x⟫_ℝ +
      1 / (2 * t⁻¹) * (‖gradf xPlus‖ ^ 2 - 2 * ⟪gradf xPlus, gradf x⟫_ℝ + ‖gradf x‖ ^ 2) =
      t / 2 * ‖gradf x‖ ^ 2 + t / 2 * ‖gradf xPlus‖ ^ 2 := by
    field_simp
    ring
  linarith

end RefinedDescentSmooth

section RefinedDescentComposite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Real-valued refined descent inequality for composite optimization on
$\mathcal{S}^{1,1}_{\mu, L}$: for `f` in $\mathcal{S}^{1,1}_{\mu, L}$, `g` in $\Gamma_0(H)$,
`0 < t ≤ 1 / L`, `μ * t < 1` (ensuring `0 < 1 - μ * t`; see `one_sub_mul_pos_of_lt` and
`refined_descent_compositeObj_of_eq_inv_lip` for the boundary `μ = L, t = 1 / L`), and `x` in the
effective domain `g x ≠ ⊤`,
`(f + g)(x⁺) + t / 2 * ‖G(x, t)‖ ^ 2 + t / (2 * (1 - μ * t)) * ‖G(x⁺, t)‖ ^ 2 ≤ (f + g)(x)`. -/
theorem refined_descent_compositeObj
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (ht : 0 < t) (htL : t ≤ 1 / L) (hμt : μ * t < 1) {x : H} (hx : g x ≠ ⊤) :
    TauCeti.compositeObj f g (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) +
        t / 2 * ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ^ 2 +
        t / (2 * (1 - μ * t)) *
          ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
            (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ ^ 2 ≤
      TauCeti.compositeObj f g x := by
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  set xPlus := TauCeti.proxGradStep gradf g (Real.toNNReal t) x
  set Gx := TauCeti.gradMapping gradf g (Real.toNNReal t) x
  set GxPlus := TauCeti.gradMapping gradf g (Real.toNNReal t) xPlus
  have hLL' : L ≤ t⁻¹ := by
    rw [le_inv_comm₀ hf.pos_lip ht]
    simpa only [one_div] using htL
  have hf' : IsSmoothStronglyConvex μ t⁻¹ f gradf := hf.mono hf.nonneg_mu le_rfl hLL'
  have hμL' : μ < t⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ ht).mpr hμt
  have hbreg := hf'.bregman_coercive_ge hμL' x xPlus
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (TauCeti.gradMapping_sub_mem_subdifferential gradf hg.isProper hg.lowerSemicontinuous
      hg.convex_epigraph hτ x) hx
  rw [innerₗ_apply_apply] at hsub
  change (g xPlus).toReal + ⟪x - xPlus, Gx - gradf x⟫_ℝ ≤ (g x).toReal at hsub
  rw [real_inner_comm (Gx - gradf x) (x - xPlus)] at hsub
  set vPlus := gradf xPlus + (Gx - gradf x)
  have hx_diff : x - xPlus = t • Gx := by
    have hstep := TauCeti.proxGradStep_eq_sub_smul_gradMapping gradf g hτ x
    rw [hτ_coe] at hstep
    dsimp only [xPlus, Gx]
    rw [hstep]
    abel
  have hcoerc_vec : (x - xPlus) - (1 / t⁻¹) • (gradf x - gradf xPlus) = t • vPlus := by
    rw [one_div, inv_inv, hx_diff, ← smul_sub]
    congr 1
    dsimp only [vPlus]
    abel
  have hgrad_diff : gradf x - gradf xPlus = Gx - vPlus := by
    dsimp only [vPlus]
    abel
  have hv_norm : ‖(x - xPlus) - (1 / t⁻¹) • (gradf x - gradf xPlus)‖ ^ 2 =
      t ^ 2 * ‖vPlus‖ ^ 2 := by
    rw [hcoerc_vec, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  have hin_sum : ⟪gradf xPlus, x - xPlus⟫_ℝ + ⟪Gx - gradf x, x - xPlus⟫_ℝ =
      t * ⟪vPlus, Gx⟫_ℝ := by
    rw [← inner_add_left, hx_diff, real_inner_smul_right]
  have hdiff_sq : ‖gradf x - gradf xPlus‖ ^ 2 =
      ‖Gx‖ ^ 2 - 2 * ⟪Gx, vPlus⟫_ℝ + ‖vPlus‖ ^ 2 := by
    rw [hgrad_diff, norm_sub_sq_real]
  have h1μt_pos : 0 < 1 - μ * t := sub_pos.mpr hμt
  have ht_ne : t ≠ 0 := ht.ne'
  have h1μt_ne : 1 - μ * t ≠ 0 := h1μt_pos.ne'
  have h1tμ_ne : 1 - t * μ ≠ 0 := by linarith
  have htinv_μ_ne : t⁻¹ - μ ≠ 0 := (sub_pos.mpr hμL').ne'
  have halg : t * ⟪vPlus, Gx⟫_ℝ +
      1 / (2 * t⁻¹) * (‖Gx‖ ^ 2 - 2 * ⟪Gx, vPlus⟫_ℝ + ‖vPlus‖ ^ 2) +
      μ * t⁻¹ / (2 * (t⁻¹ - μ)) * (t ^ 2 * ‖vPlus‖ ^ 2) =
      t / 2 * ‖Gx‖ ^ 2 + t / (2 * (1 - μ * t)) * ‖vPlus‖ ^ 2 := by
    rw [real_inner_comm vPlus Gx]
    field_simp
    ring
  have hv_ge : ‖GxPlus‖ ^ 2 ≤ ‖vPlus‖ ^ 2 := by
    have hle := norm_gradMapping_le_norm_of_mem_subdifferential hf hg ht
      (add_gradMapping_sub_grad_mem_subdifferential hf hg ht x)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hterm_le : t / (2 * (1 - μ * t)) * ‖GxPlus‖ ^ 2 ≤
      t / (2 * (1 - μ * t)) * ‖vPlus‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hv_ge (by positivity)
  rw [hv_norm, hdiff_sq] at hbreg
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]
  linarith

/-- Boundary case `μ = L` and `t = 1 / L` (where `1 - μ * t = 0`) of Theorem 3.2: the updated
proximal-gradient mapping vanishes identically (`G(x⁺, 1 / L) = 0`, so `x⁺` is already optimal)
and the two-term descent inequality `(f + g)(x⁺) + (t / 2) ‖G(x, t)‖ ^ 2 ≤ (f + g)(x)` holds. -/
theorem refined_descent_compositeObj_of_eq_inv_lip
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (hμL : μ = L) (htL : t = 1 / L) {x : H} (hx : g x ≠ ⊤) :
    TauCeti.gradMapping gradf g (Real.toNNReal t)
        (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) = 0 ∧
      TauCeti.compositeObj f g (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) +
          t / 2 * ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ^ 2 ≤
        TauCeti.compositeObj f g x := by
  have hL : 0 < L := hf.pos_lip
  have ht : 0 < t := htL ▸ one_div_pos.mpr hL
  have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hτ_coe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht.le
  have hLt_eq : L * t = 1 := by
    rw [htL, mul_one_div_cancel hL.ne']
  have hρ0 : proxContractionFactor μ L t = 0 := by
    rw [proxContractionFactor_def, hμL, hLt_eq, sub_self, abs_zero, max_self]
  have hGxPlus0 :
      TauCeti.gradMapping gradf g (Real.toNNReal t)
        (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) = 0 := by
    have hm := norm_gradMapping_proxGradStep_le_mul hf hg ht x
    rw [hρ0, zero_mul] at hm
    exact norm_eq_zero.mp (le_antisymm hm (norm_nonneg _))
  refine ⟨hGxPlus0, ?_⟩
  have hdesc := TauCeti.compositeObj_proxGradStep_le hg.isProper hg.lowerSemicontinuous
    hg.convex_epigraph hτ hf.smooth_upper hx
  change TauCeti.compositeObj f g (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) ≤
    TauCeti.compositeObj f g x - (Real.toNNReal t : ℝ) *
      (1 - (Real.toNNReal t : ℝ) * L / 2) *
      ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ^ 2 at hdesc
  rw [hτ_coe] at hdesc
  have hcoeff : t * (1 - t * L / 2) = t / 2 := by
    calc t * (1 - t * L / 2) = t * (1 - (L * t) / 2) := by ring
      _ = t / 2 := by rw [hLt_eq]; ring
  rw [hcoeff] at hdesc
  linarith

/-- Extended-real refined descent inequality for composite optimization on
$\mathcal{S}^{1,1}_{\mu, L}$, valid for every `x : H`, `0 < t ≤ 1 / L`, and `μ * t < 1`. -/
theorem refined_descent_erealCompositeObj
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hg : IsProperClosedConvex g)
    (ht : 0 < t) (htL : t ≤ 1 / L) (hμt : μ * t < 1) (x : H) :
    TauCeti.erealCompositeObj f g (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) +
        ((t / 2 * ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ^ 2 +
          t / (2 * (1 - μ * t)) *
            ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
              (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ ^ 2 : ℝ) : EReal) ≤
      TauCeti.erealCompositeObj f g x := by
  rcases eq_or_ne (g x) ⊤ with hx_top | hx_top
  · rw [TauCeti.erealCompositeObj_eq_top_iff.mpr hx_top]
    exact le_top
  · have hτ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
    have hxPlus_top : g (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) ≠ ⊤ :=
      TauCeti.apply_proxGradStep_ne_top gradf hg.isProper hg.lowerSemicontinuous
        hg.convex_epigraph hτ x
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg.isProper.ne_bot _) hxPlus_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hg.isProper.ne_bot x) hx_top,
      ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_assoc]
    exact refined_descent_compositeObj hf hg ht htL hμt hx_top

/-- Extended-real refined descent inequality for smooth convex composite optimization
($f \in \mathcal{F}^{1,1}_L$, $g \in \Gamma_0(H)$, $0 < t \le 1 / L$, and all $x \in H$). -/
theorem refined_descent_erealCompositeObj_of_isSmoothConvex
    {L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothConvex L f gradf) (hg : IsProperClosedConvex g)
    (ht : 0 < t) (htL : t ≤ 1 / L) (x : H) :
    TauCeti.erealCompositeObj f g (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) +
        ((t / 2 * ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ^ 2 +
          t / 2 * ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
            (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ ^ 2 : ℝ) : EReal) ≤
      TauCeti.erealCompositeObj f g x := by
  have h := refined_descent_erealCompositeObj (isSmoothStronglyConvex_zero_iff.mpr hf) hg ht htL
    (by norm_num : (0 : ℝ) * t < 1) x
  simpa only [zero_mul, sub_zero, mul_one] using h

/-- Real-valued refined descent inequality for smooth convex composite optimization
($f \in \mathcal{F}^{1,1}_L$, $g \in \Gamma_0(H)$, $0 < t \le 1 / L$, and `g x ≠ ⊤`). -/
theorem refined_descent_compositeObj_of_isSmoothConvex
    {L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hf : IsSmoothConvex L f gradf) (hg : IsProperClosedConvex g)
    (ht : 0 < t) (htL : t ≤ 1 / L) {x : H} (hx : g x ≠ ⊤) :
    TauCeti.compositeObj f g (TauCeti.proxGradStep gradf g (Real.toNNReal t) x) +
        t / 2 * ‖TauCeti.gradMapping gradf g (Real.toNNReal t) x‖ ^ 2 +
        t / 2 * ‖TauCeti.gradMapping gradf g (Real.toNNReal t)
          (TauCeti.proxGradStep gradf g (Real.toNNReal t) x)‖ ^ 2 ≤
      TauCeti.compositeObj f g x := by
  have h := refined_descent_compositeObj (isSmoothStronglyConvex_zero_iff.mpr hf) hg ht htL
    (by norm_num : (0 : ℝ) * t < 1) hx
  simpa only [zero_mul, sub_zero, mul_one] using h

/-- Nesterov's projected-gradient sufficient descent inequality recovered as a specialization of
`refined_descent_compositeObj` to `g = VariationalAnalysis.charIndicator Q` for a nonempty closed
convex constraint set `Q ⊆ H`, `0 < t ≤ 1 / L`, and `x ∈ Q`. -/
theorem projected_grad_descent_le
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} {Q : Set H} {t : ℝ}
    (hf : IsSmoothStronglyConvex μ L f gradf)
    (hQne : Q.Nonempty) (hQcl : IsClosed Q) (hQconv : Convex ℝ Q)
    (ht : 0 < t) (htL : t ≤ 1 / L) {x : H} (hx : x ∈ Q) :
    f (TauCeti.proxGradStep gradf (VariationalAnalysis.charIndicator Q) (Real.toNNReal t) x) +
        t / 2 * ‖TauCeti.gradMapping gradf (VariationalAnalysis.charIndicator Q)
          (Real.toNNReal t) x‖ ^ 2 ≤
      f x := by
  have hg : IsProperClosedConvex (VariationalAnalysis.charIndicator Q) :=
    isProperClosedConvex_charIndicator hQne hQcl hQconv
  have hx_top : VariationalAnalysis.charIndicator Q x ≠ ⊤ := by
    rw [VariationalAnalysis.charIndicator_of_mem hx]
    exact EReal.coe_ne_top 0
  set xPlus := TauCeti.proxGradStep gradf (VariationalAnalysis.charIndicator Q) (Real.toNNReal t) x
  have hxPlus_mem : xPlus ∈ Q := by
    dsimp only [xPlus]
    rw [TauCeti.proxGradStep_def]
    exact proximalMap_charIndicator_mem hQne hQcl hQconv ht _
  have hobj_x : TauCeti.compositeObj f (VariationalAnalysis.charIndicator Q) x = f x := by
    rw [TauCeti.compositeObj_def, VariationalAnalysis.charIndicator_of_mem hx,
      EReal.toReal_zero, add_zero]
  have hobj_xPlus :
      TauCeti.compositeObj f (VariationalAnalysis.charIndicator Q) xPlus = f xPlus := by
    rw [TauCeti.compositeObj_def, VariationalAnalysis.charIndicator_of_mem hxPlus_mem,
      EReal.toReal_zero, add_zero]
  by_cases hsub : Subsingleton H
  · rw [Subsingleton.elim xPlus x,
      Subsingleton.elim (TauCeti.gradMapping gradf (VariationalAnalysis.charIndicator Q)
        (Real.toNNReal t) x) 0]
    simp
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    have hμL : μ ≤ L := hf.le_lip
    have htL_mul : t * L ≤ 1 := (le_div_iff₀ hf.pos_lip).mp htL
    have hμt_le : μ * t ≤ 1 := by
      have h1 : μ * t ≤ L * t := mul_le_mul_of_nonneg_right hμL ht.le
      linarith
    rcases hμt_le.eq_or_lt with hμt_eq | hμt_lt
    · have hLt_eq : L * t = 1 := by
        have h1 : μ * t ≤ L * t := mul_le_mul_of_nonneg_right hμL ht.le
        linarith
      have hμ_eq_L : μ = L := mul_right_cancel₀ ht.ne' (hμt_eq.trans hLt_eq.symm)
      have ht_eq : t = 1 / L := eq_div_of_mul_eq hf.pos_lip.ne' (by linarith)
      have hbd := (refined_descent_compositeObj_of_eq_inv_lip hf hg hμ_eq_L ht_eq hx_top).2
      rwa [hobj_x, hobj_xPlus] at hbd
    · have href := refined_descent_compositeObj hf hg ht htL hμt_lt hx_top
      have hdrop : 0 ≤ t / (2 * (1 - μ * t)) *
          ‖TauCeti.gradMapping gradf (VariationalAnalysis.charIndicator Q)
            (Real.toNNReal t) xPlus‖ ^ 2 := by
        have h1μt : 0 < 1 - μ * t := sub_pos.mpr hμt_lt
        positivity
      rw [hobj_x, hobj_xPlus] at href
      linarith

/-- Beck–Teboulle proximal-gradient descent inequality at step size `t = 1 / L` recovered from
`refined_descent_compositeObj_of_isSmoothConvex`: for `f` in $\mathcal{F}^{1,1}_L$, `g` in
$\Gamma_0(H)$, and `x` with `g x ≠ ⊤`,
`(f + g)(x⁺) + L / 2 * ‖x⁺ - x‖ ^ 2 ≤ (f + g)(x)`. -/
theorem beck_teboulle_proxGrad_descent_le
    {L : ℝ} {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf : IsSmoothConvex L f gradf) (hg : IsProperClosedConvex g) {x : H} (hx : g x ≠ ⊤) :
    TauCeti.compositeObj f g (TauCeti.proxGradStep gradf g (Real.toNNReal (1 / L)) x) +
        L / 2 * ‖TauCeti.proxGradStep gradf g (Real.toNNReal (1 / L)) x - x‖ ^ 2 ≤
      TauCeti.compositeObj f g x := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  have ht : 0 < 1 / L := one_div_pos.mpr hL
  have hτ : 0 < Real.toNNReal (1 / L) := Real.toNNReal_pos.mpr ht
  have href := refined_descent_compositeObj_of_isSmoothConvex hf hg ht le_rfl hx
  have hdisp := TauCeti.norm_proxGradStep_sub_eq gradf g hτ x
  rw [Real.coe_toNNReal (1 / L) ht.le] at hdisp
  have hterm : L / 2 * ‖TauCeti.proxGradStep gradf g (Real.toNNReal (1 / L)) x - x‖ ^ 2 =
      (1 / L) / 2 * ‖TauCeti.gradMapping gradf g (Real.toNNReal (1 / L)) x‖ ^ 2 := by
    rw [hdisp, mul_pow]
    field_simp
  have hdrop : 0 ≤ (1 / L) / 2 *
      ‖TauCeti.gradMapping gradf g (Real.toNNReal (1 / L))
        (TauCeti.proxGradStep gradf g (Real.toNNReal (1 / L)) x)‖ ^ 2 := by positivity
  linarith

end RefinedDescentComposite

end Papers.arxiv_2212_07149
