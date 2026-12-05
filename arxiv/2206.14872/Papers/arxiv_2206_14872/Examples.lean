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

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2206_14872.Asymptotics

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Examples Illustrating Carlier's Bound and Its Asymptotics

Formalization under standard Lean axioms of Section 6 (*Examples*, )
of Heinz H. Bauschke, Shambhavi Singh, and Xianfu Wang, *On Carlier's inequality*
(`arXiv:2206.14872v1`). We derive closed-form Fitzpatrick functions, resolvents, proximal
operators, Carlier bounds $C_{A,\gamma}$, convexity/concavity regimes, global maximizers, and
$\gamma \to 0^+$ / $\gamma \to +\infty$ limits for five maximally monotone operators and $\Gamma_0$
potentials: (1) normal cones $N_U$ of closed subspaces on a real Hilbert space $X$, (2) the
quadratic energy $\frac{1}{2}\|\cdot\|^2$ ($\nabla f = \mathrm{Id}$) on $X$, (3) the $\pi/2$ skew
rotator on $\mathbb{R}^2$, (4) negative Burg entropy on $\mathbb{R}$, and (5) negative
Boltzmann–Shannon entropy on $\mathbb{R}$ via `Real.lambertW`.

## Main declarations

- **Subspace normal cone (`N_U`)**: `convexNormalCone_subspace_of_mem`,
  `convexNormalCone_subspace_of_notMem`, `convexNormalCone_subspace_apply`,
  `resolvent_convexNormalCone_subspace`, `fitzpatrick_convexNormalCone_subspace`,
  `fitzpatrick_convexNormalCone_subspace_sub_inner`, `carlierBound_convexNormalCone_subspace`,
  `convexOn_carlierBound_convexNormalCone_bot_real`,
  `convexOn_carlierBound_convexNormalCone_subspace_iff`,
  `not_convexOn_carlierBound_convexNormalCone_subspace`,
  `convexOn_carlierBound_convexNormalCone_subspace_prod`,
  `convexOn_carlierBound_convexNormalCone_subspace_step`,
  `strictMonoOn_carlierBound_convexNormalCone_subspace`,
  `strictAntiOn_carlierBound_convexNormalCone_subspace`,
  `strictAntiOn_and_strictMonoOn_carlierBound_convexNormalCone_subspace`,
  `carlierBound_convexNormalCone_subspace_eq_zero`,
  `tendsto_coe_carlierBound_convexNormalCone_subspace_nhdsGT_zero`,
  `tendsto_coe_carlierBound_convexNormalCone_subspace_atTop`,
  `supCarlierBound_convexNormalCone_subspace`.
- **Quadratic energy & skew rotator**: `fitzpatrick_ofFun_id`, `fitzpatrick_ofFun_id_sub_inner`,
  `proximalOp_halfNormSq`, `carlierBound_ofFun_id`, `carlierBound_subdifferential_halfNormSq`,
  `strictConcaveOn_carlierBound_ofFun_id`, `strictConvexOn_carlierBound_ofFun_id`,
  `carlierBound_ofFun_id_lt_one`, `carlierBound_ofFun_id_one`,
  `coe_carlierBound_ofFun_id_one_eq_fitzpatrick_sub_inner`,
  `coe_carlierBound_ofFun_id_one_eq_fitzpatrick_iff`,
  `exists_counterexample_carlierBound_ofFun_id_one_ne_fitzpatrick_real`,
  `fitzpatrick_ofFun_rot90Fun`, `fitzpatrick_ofFun_rot90Fun_sub_inner`,
  `resolvent_ofFun_rot90Fun`, `resolvent_ofFun_rot90Fun_apply_zero`,
  `resolvent_ofFun_rot90Fun_apply_one`, `carlierBound_ofFun_rot90Fun`,
  `strictConcaveOn_carlierBound_ofFun_rot90Fun`, `strictConvexOn_carlierBound_ofFun_rot90Fun`,
  `carlierBound_ofFun_rot90Fun_lt_one`, `carlierBound_ofFun_rot90Fun_one`.
- **Burg & Boltzmann–Shannon entropies**: `burgEntropy`, `inGamma0_burgEntropy`,
  `proximalOp_burgEntropy`, `carlierBound_subdifferential_burgEntropy`,
  `carlierBound_subdifferential_burgEntropy_zero`,
  `tendsto_carlierBound_subdifferential_burgEntropy_zero`, `burgZeroLimit`,
  `tendsto_coe_carlierBound_subdifferential_burgEntropy`, `convex_epigraph_burgZeroLimit`,
  `not_lowerSemicontinuous_burgZeroLimit`, `boltzmannShannonEntropy`,
  `inGamma0_boltzmannShannonEntropy`, `proximalOp_boltzmannShannonEntropy`,
  `eq_proximalOp_boltzmannShannonEntropy_iff`,
  `carlierBound_subdifferential_boltzmannShannonEntropy`,
  `carlierBound_subdifferential_boltzmannShannonEntropy_zero`, `deriv_lambertW_eq_one_div`,
  `tendsto_carlierBound_subdifferential_boltzmannShannonEntropy_zero`,
  `boltzmannShannonZeroLimit`, `boltzmannShannonZeroLimit_eq_indicatorEReal`,
  `tendsto_coe_carlierBound_subdifferential_boltzmannShannonEntropy`,
  `boundary_zero_limit_burg_vs_boltzmannShannon`.

## Source correspondence

- `main.tex`, Section 6:
  - Example 6.1 (lines 1316–1359): `fitzpatrick_convexNormalCone_subspace`,
    `carlierBound_convexNormalCone_subspace`, convexity/monotonicity regimes, and
    `supCarlierBound_convexNormalCone_subspace`.
  - Example 6.2: `fitzpatrick_ofFun_id`,
    `proximalOp_halfNormSq`, `carlierBound_ofFun_id`, concavity/convexity, and $\gamma = 1$.
  - Example 6.3 (lines 1387–1411): `fitzpatrick_ofFun_rot90Fun`, `resolvent_ofFun_rot90Fun`,
    `carlierBound_ofFun_rot90Fun`, and concavity/convexity on $(0, \sqrt{3}]$ and
    $[\sqrt{3}, \infty)$.
  - Example 6.4 (, lines 1419–1465): `burgEntropy`, `proximalOp_burgEntropy`,
    `carlierBound_subdifferential_burgEntropy`, and `burgZeroLimit`.
  - Example 6.5 & Remark 6.6 (, , lines 1470–1552):
    `boltzmannShannonEntropy`, `proximalOp_boltzmannShannonEntropy`, `boltzmannShannonZeroLimit`,
    and `boundary_zero_limit_burg_vs_boltzmannShannon`.

## Formalization Notes

1. **Joint convexity in Example 6.1 (`arXiv:2206.14872v1`, lines 1333–1334)**: For $U = \{0\}$
   ($U = \bot$), $C_{N_{\{0\}}, \gamma}(x, x^*) = \|x\|^2 / \gamma$ is jointly convex on
   $X \times X \times \mathbb{R}_{++}$ (`convexOn_carlierBound_convexNormalCone_bot_real`). Joint
   non-convexity holds if and only if $U \ne \bot$
   (`convexOn_carlierBound_convexNormalCone_subspace_iff`,
   `not_convexOn_carlierBound_convexNormalCone_subspace`).
2. **Maximizer value in Example 6.2 (`arXiv:2206.14872v1`, line 1383)**: At $\gamma = 1$,
   $C_{\mathrm{Id}, 1}(x, x^*) = \frac{1}{4}\|x - x^*\|^2$ equals $F_{\mathrm{Id}}(x, x^*) -
   \langle x, x^* \rangle$ (`coe_carlierBound_ofFun_id_one_eq_fitzpatrick_sub_inner`), whereas
   equality with $F_{\mathrm{Id}}(x, x^*) = \frac{1}{4}\|x + x^*\|^2$ holds iff
   $\langle x, x^* \rangle = 0$ (`coe_carlierBound_ofFun_id_one_eq_fitzpatrick_iff`,
   `exists_counterexample_carlierBound_ofFun_id_one_ne_fitzpatrick_real`). -/

@[expose] public section
open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2206_14872

private lemma real_inner_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  conv_lhs => rw [show a = a • (1 : ℝ) by simp, show b = b • (1 : ℝ) by simp]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_one]; ring

private lemma innerₗ_real_apply (a b : ℝ) : innerₗ ℝ a b = a * b := by
  rw [innerₗ_apply_apply, real_inner_eq_mul]

private lemma fitzpatrick_eq_top_of_unbounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H → Set H} {x xStar : H}
    (hne : (MonotoneOperator.graph A).Nonempty)
    (hunb : ∀ r : ℝ, ∃ a aStar : H, aStar ∈ A a ∧ r < ⟪x, aStar⟫_ℝ + ⟪a, xStar⟫_ℝ - ⟪a, aStar⟫_ℝ) :
    MonotoneOperator.fitzpatrick A x xStar = ⊤ := by
  rw [eq_top_iff]; by_contra hlt; push Not at hlt
  have hbot := MonotoneOperator.fitzpatrick_ne_bot hne x xStar
  obtain ⟨a, aStar, hmem, hgt⟩ := hunb (MonotoneOperator.fitzpatrick A x xStar).toReal
  have hle := (MonotoneOperator.le_fitzpatrick (x := x) (u := xStar) hmem).trans_eq
    (EReal.coe_toReal hlt.ne hbot).symm
  linarith [EReal.coe_le_coe_iff.mp hle]

private lemma strictConcaveOn_mul_const {D : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ D f) {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ D (fun γ ↦ f γ * c) :=
  ⟨hf.1, fun _ hx _ hy hxy _ _ ha hb hab ↦ by
    have h := hf.2 hx hy hxy ha hb hab; simp only [smul_eq_mul] at h ⊢; nlinarith⟩

private lemma strictConvexOn_mul_const {D : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ D f) {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ D (fun γ ↦ f γ * c) :=
  ⟨hf.1, fun _ hx _ hy hxy _ _ ha hb hab ↦ by
    have h := hf.2 hx hy hxy ha hb hab; simp only [smul_eq_mul] at h ⊢; nlinarith⟩

private lemma lsc_of_isClosed_sublevel {f : ℝ → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hsub : ∀ r : ℝ, IsClosed (f ⁻¹' Set.Iic (r : EReal))) : LowerSemicontinuous f := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
  induction a with
  | top => convert isClosed_univ using 1; ext x; simp
  | bot =>
    rw [show f ⁻¹' Set.Iic (⊥ : EReal) = ∅ from
      Set.eq_empty_of_forall_notMem fun x hx ↦ hbot x (le_bot_iff.mp hx)]
    exact isClosed_empty
  | coe r => exact hsub r

/-! ### Subspace Normal Cone and Indicator Example -/
section SubspaceNormalCone
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- At any point $x \in U$ of a linear subspace $U \subseteq X$, $N_U(x) = U^\perp$. -/
theorem convexNormalCone_subspace_of_mem {U : Submodule ℝ X} {x : X} (hx : x ∈ U) :
    VariationalAnalysis.convexNormalCone (U : Set X) x = (Uᗮ : Set X) := by
  ext v; simp only [VariationalAnalysis.mem_convexNormalCone_iff, SetLike.mem_coe, hx, true_and,
    Submodule.mem_orthogonal']
  refine ⟨fun hv u hu ↦ ?_, fun hv y hy ↦ by rw [hv (y - x) (U.sub_mem hy hx)]⟩
  have hpos : ⟪v, u⟫_ℝ ≤ 0 := by simpa [add_sub_cancel_left] using hv (x + u) (U.add_mem hx hu)
  have hneg : ⟪v, -u⟫_ℝ ≤ 0 := by
    simpa [sub_eq_add_neg, add_sub_cancel_left] using hv (x - u) (U.sub_mem hx hu)
  rw [inner_neg_right] at hneg; linarith
/-- Outside a linear subspace $U \subseteq X$, $N_U(x) = \emptyset$. -/
theorem convexNormalCone_subspace_of_notMem {U : Submodule ℝ X} {x : X} (hx : x ∉ U) :
    VariationalAnalysis.convexNormalCone (U : Set X) x = ∅ :=
  VariationalAnalysis.convexNormalCone_of_notMem hx
/-- Pointwise evaluation of $N_U(x)$ for a linear subspace $U \subseteq X$. -/
theorem convexNormalCone_subspace_apply (U : Submodule ℝ X) (x : X) :
    (x ∈ U → VariationalAnalysis.convexNormalCone (U : Set X) x = (Uᗮ : Set X)) ∧
      (x ∉ U → VariationalAnalysis.convexNormalCone (U : Set X) x = ∅) :=
  ⟨convexNormalCone_subspace_of_mem, convexNormalCone_subspace_of_notMem⟩

private lemma isClosed_subspace_of_hasOrthogonalProjection (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] : IsClosed (U : Set X) := by
  rw [show (U : Set X) = {x : X | U.starProjection x = x} from
    Set.ext fun _ ↦ U.starProjection_eq_self_iff.symm]
  exact isClosed_eq U.starProjection.continuous continuous_id

private lemma isMaxMono_convexNormalCone_subspace [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] :
    MonotoneOperator.IsMaximalMonotone (VariationalAnalysis.convexNormalCone (U : Set X)) :=
  MonotoneOperator.isMaximalMonotone_convexNormalCone ⟨0, U.zero_mem⟩
    (isClosed_subspace_of_hasOrthogonalProjection U) U.convex

private lemma starProjection_orthogonal_eq_zero_iff (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {x : X} : Uᗮ.starProjection x = 0 ↔ x ∈ U := by
  rw [U.starProjection_orthogonal_val, sub_eq_zero, eq_comm, U.starProjection_eq_self_iff]

/-- For an orthogonally complemented subspace $U$ of a real Hilbert space and $\gamma > 0$,
$J_{\gamma N_U} = P_U$ (`U.starProjection`). -/
theorem resolvent_convexNormalCone_subspace [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {γ : ℝ} (hγ : 0 < γ) (z : X) :
    MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (U : Set X)) γ z =
      U.starProjection z := by
  symm; rw [(isMaxMono_convexNormalCone_subspace U).eq_resolvent_iff_mem hγ,
    convexNormalCone_subspace_of_mem (Submodule.starProjection_apply_mem U z)]
  exact Uᗮ.smul_mem γ⁻¹ (U.sub_starProjection_mem_orthogonal z)
/-- Fitzpatrick function of $N_U$: $F_{N_U}(x, x^*) = \iota_U(x) + \iota_{U^\perp}(x^*)$. -/
theorem fitzpatrick_convexNormalCone_subspace (U : Submodule ℝ X) [U.HasOrthogonalProjection]
    (x xStar : X) :
    MonotoneOperator.fitzpatrick (VariationalAnalysis.convexNormalCone (U : Set X)) x xStar =
      MonotoneOperator.indicatorEReal (U : Set X) x +
        MonotoneOperator.indicatorEReal (Uᗮ : Set X) xStar := by
  have hmem_graph : ∀ a aStar : X,
      aStar ∈ VariationalAnalysis.convexNormalCone (U : Set X) a ↔ a ∈ U ∧ aStar ∈ Uᗮ :=
    fun a _ ↦ by
      by_cases ha : a ∈ U <;>
        simp [convexNormalCone_subspace_of_mem, convexNormalCone_subspace_of_notMem, ha]
  have hne : (MonotoneOperator.graph (VariationalAnalysis.convexNormalCone (U : Set X))).Nonempty :=
    ⟨(0, 0), MonotoneOperator.mem_graph_iff.mpr ((hmem_graph 0 0).mpr ⟨U.zero_mem, Uᗮ.zero_mem⟩)⟩
  by_cases hx : x ∈ U
  · by_cases hxS : xStar ∈ Uᗮ
    · rw [MonotoneOperator.indicatorEReal_of_mem hx, MonotoneOperator.indicatorEReal_of_mem hxS,
        add_zero]
      refine le_antisymm (MonotoneOperator.fitzpatrick_le_iff.mpr fun a aStar h ↦ ?_) ?_
      · obtain ⟨ha, haS⟩ := (hmem_graph a aStar).mp h
        simp [(U.mem_orthogonal aStar).mp haS x hx, (U.mem_orthogonal xStar).mp hxS a ha,
          (U.mem_orthogonal aStar).mp haS a ha]
      · have h0 := (hmem_graph 0 0).mpr ⟨U.zero_mem, Uᗮ.zero_mem⟩
        simpa using MonotoneOperator.le_fitzpatrick (x := x) (u := xStar) h0
    · rw [MonotoneOperator.indicatorEReal_of_mem hx, MonotoneOperator.indicatorEReal_of_notMem hxS,
        zero_add]
      refine fitzpatrick_eq_top_of_unbounded hne fun r ↦ ?_
      let u : X := U.starProjection xStar
      have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
        hxS (U.starProjection_apply_eq_zero_iff.mp h0))
      let t : ℝ := (max r 0 + 1) / ‖u‖ ^ 2
      refine ⟨t • u, 0, (hmem_graph (t • u) 0).mpr
        ⟨U.smul_mem t (Submodule.starProjection_apply_mem U xStar), Uᗮ.zero_mem⟩, ?_⟩
      have hproj : ⟪u, xStar⟫_ℝ = ‖u‖ ^ 2 := by
        calc ⟪u, xStar⟫_ℝ = ⟪U.starProjection u, xStar⟫_ℝ := by
              rw [U.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U xStar)]
          _ = ⟪u, u⟫_ℝ := U.inner_starProjection_left_eq_right u xStar
          _ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
      simp only [t, inner_zero_right, zero_add, sub_zero, real_inner_smul_left, hproj,
        div_mul_cancel₀ _ hu_pos.ne']
      linarith [le_max_left r 0]
  · have htop : MonotoneOperator.indicatorEReal (U : Set X) x +
        MonotoneOperator.indicatorEReal (Uᗮ : Set X) xStar = ⊤ := by
      rw [MonotoneOperator.indicatorEReal_of_notMem hx]
      by_cases hxS : xStar ∈ Uᗮ <;>
        simp [MonotoneOperator.indicatorEReal_of_mem, MonotoneOperator.indicatorEReal_of_notMem,
          hxS]
    rw [htop]; refine fitzpatrick_eq_top_of_unbounded hne fun r ↦ ?_
    let w : X := Uᗮ.starProjection x
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
      hx ((starProjection_orthogonal_eq_zero_iff U).mp h0))
    let t : ℝ := (max r 0 + 1) / ‖w‖ ^ 2
    refine ⟨0, t • w, (hmem_graph 0 (t • w)).mpr
      ⟨U.zero_mem, Uᗮ.smul_mem t (Submodule.starProjection_apply_mem Uᗮ x)⟩, ?_⟩
    have hproj : ⟪x, w⟫_ℝ = ‖w‖ ^ 2 := by
      calc ⟪x, w⟫_ℝ = ⟪w, x⟫_ℝ := real_inner_comm w x
        _ = ⟪Uᗮ.starProjection w, x⟫_ℝ := by
            rw [Uᗮ.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Uᗮ x)]
        _ = ⟪w, w⟫_ℝ := Uᗮ.inner_starProjection_left_eq_right w x
        _ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    simp only [t, inner_zero_left, add_zero, sub_zero, real_inner_smul_right, hproj,
      div_mul_cancel₀ _ hw_pos.ne']
    linarith [le_max_left r 0]
/-- Fitzpatrick gap of $N_U$: $F_{N_U}(x, x^*) - \langle x, x^* \rangle = \iota_U(x) +
\iota_{U^\perp}(x^*) - \langle x, x^* \rangle = \iota_U(x) + \iota_{U^\perp}(x^*)$. -/
theorem fitzpatrick_convexNormalCone_subspace_sub_inner (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] (x xStar : X) :
    MonotoneOperator.fitzpatrick (VariationalAnalysis.convexNormalCone (U : Set X)) x xStar -
        (⟪x, xStar⟫_ℝ : EReal) =
      MonotoneOperator.indicatorEReal (U : Set X) x +
        MonotoneOperator.indicatorEReal (Uᗮ : Set X) xStar - (⟪x, xStar⟫_ℝ : EReal) ∧
    MonotoneOperator.indicatorEReal (U : Set X) x +
        MonotoneOperator.indicatorEReal (Uᗮ : Set X) xStar - (⟪x, xStar⟫_ℝ : EReal) =
      MonotoneOperator.indicatorEReal (U : Set X) x +
        MonotoneOperator.indicatorEReal (Uᗮ : Set X) xStar := by
  refine ⟨by rw [fitzpatrick_convexNormalCone_subspace], ?_⟩
  by_cases hx : x ∈ U
  · by_cases hxS : xStar ∈ Uᗮ
    · simp [MonotoneOperator.indicatorEReal_of_mem hx,
        MonotoneOperator.indicatorEReal_of_mem hxS, (U.mem_orthogonal xStar).mp hxS x hx]
    · simp [MonotoneOperator.indicatorEReal_of_mem hx,
        MonotoneOperator.indicatorEReal_of_notMem hxS]
  · rw [MonotoneOperator.indicatorEReal_of_notMem hx]
    by_cases hxS : xStar ∈ Uᗮ <;>
      simp [MonotoneOperator.indicatorEReal_of_mem, MonotoneOperator.indicatorEReal_of_notMem, hxS]
/-- Orthogonal-projection formula for $C_{N_U, \gamma}(x, x^*)$ ($\gamma > 0$):
$C_{N_U, \gamma}(x, x^*) = \frac{1}{\gamma} \|P_{U^\perp} x\|^2 + \gamma \|P_U x^*\|^2$. -/
theorem carlierBound_convexNormalCone_subspace [CompleteSpace X] (U : Submodule ℝ X)
    [U.HasOrthogonalProjection] {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) γ x xStar =
      (1 / γ) * ‖(Uᗮ.starProjection x : X)‖ ^ 2 + γ * ‖(U.starProjection xStar : X)‖ ^ 2 := by
  rw [carlierBound_def, resolvent_convexNormalCone_subspace U hγ, map_add, map_smul,
    show x - (U.starProjection x + γ • U.starProjection xStar) =
      Uᗮ.starProjection x - γ • U.starProjection xStar by
      rw [U.starProjection_orthogonal_val]; abel,
    norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
    (U.mem_orthogonal (Uᗮ.starProjection x)).mp (Submodule.starProjection_apply_mem Uᗮ x)
      (U.starProjection xStar) (Submodule.starProjection_apply_mem U xStar),
    mul_zero, mul_zero, sub_zero, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  field_simp [hγ.ne']

private lemma convexOn_perspective_norm_sq :
    ConvexOn ℝ (Set.univ ×ˢ (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
      (fun p : X × X × ℝ ↦ (1 / p.2.2) * ‖p.1‖ ^ 2) := by
  refine ⟨convex_univ.prod (convex_univ.prod (convex_Ioi 0)), ?_⟩
  rintro ⟨x₁, y₁, γ₁⟩ ⟨-, -, hγ₁⟩ ⟨x₂, y₂, γ₂⟩ ⟨-, -, hγ₂⟩ a b ha hb hab
  simp only [mem_Ioi] at hγ₁ hγ₂; simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hγ : 0 < a * γ₁ + b * γ₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rwa [hab, one_mul]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hγ₁) (mul_nonneg hb hγ₂.le)
  have hsq : ‖a • x₁ + b • x₂‖ ^ 2 ≤ (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) 2
  have hcs : (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 * (γ₁ * γ₂) ≤
      (a * γ₁ + b * γ₂) * (a * ‖x₁‖ ^ 2 * γ₂ + b * ‖x₂‖ ^ 2 * γ₁) := by
    have hid : (a * γ₁ + b * γ₂) * (a * ‖x₁‖ ^ 2 * γ₂ + b * ‖x₂‖ ^ 2 * γ₁) -
        (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 * (γ₁ * γ₂) = a * b * (γ₂ * ‖x₁‖ - γ₁ * ‖x₂‖) ^ 2 := by ring
    nlinarith [sq_nonneg (γ₂ * ‖x₁‖ - γ₁ * ‖x₂‖), mul_nonneg ha hb]
  rw [one_div_mul_eq_div, one_div_mul_eq_div, one_div_mul_eq_div, div_le_iff₀ hγ,
    show (a * (‖x₁‖ ^ 2 / γ₁) + b * (‖x₂‖ ^ 2 / γ₂)) * (a * γ₁ + b * γ₂) =
      ((a * γ₁ + b * γ₂) * (a * ‖x₁‖ ^ 2 * γ₂ + b * ‖x₂‖ ^ 2 * γ₁)) / (γ₁ * γ₂) by
      field_simp [hγ₁.ne', hγ₂.ne'], le_div_iff₀ (mul_pos hγ₁ hγ₂)]
  exact (mul_le_mul_of_nonneg_right hsq (mul_pos hγ₁ hγ₂).le).trans hcs

/-- Repaired joint non-convexity of $(x, x^*, \gamma) \mapsto C_{N_U, \gamma}(x, x^*)$ on
$X \times X \times (0, \infty)$ for any nonzero orthogonally complemented subspace $U \ne \bot$. -/
theorem not_convexOn_carlierBound_convexNormalCone_subspace [CompleteSpace X]
    {U : Submodule ℝ X} [U.HasOrthogonalProjection] (hU : U ≠ ⊥) :
    ¬ ConvexOn ℝ (Set.univ ×ˢ (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
        (fun p : X × X × ℝ ↦
          carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) p.2.2 p.1 p.2.1) := by
  intro hconv
  obtain ⟨u, huU, hu_ne⟩ := (Submodule.ne_bot_iff U).mp hU
  have hu_proj : U.starProjection u = u := U.starProjection_eq_self_iff.mpr huU
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hineq := hconv.2 (x := (0, (2 : ℝ) • u, 1)) ⟨trivial, trivial, by norm_num⟩
    (y := (0, 0, 5)) ⟨trivial, trivial, by norm_num⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_smul, smul_eq_mul] at hineq
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 5 = 3 by norm_num,
    show ((1 / 2 : ℝ) * 2) • u = u by norm_num,
    carlierBound_convexNormalCone_subspace U (by norm_num : (0 : ℝ) < 3),
    carlierBound_convexNormalCone_subspace U (by norm_num : (0 : ℝ) < 1),
    carlierBound_convexNormalCone_subspace U (by norm_num : (0 : ℝ) < 5)] at hineq
  simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add, map_smul, hu_proj, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hineq
  nlinarith
/-- Sharp characterization of joint convexity: $(x, x^*, \gamma) \mapsto C_{N_U, \gamma}(x, x^*)$
is convex on $X \times X \times (0, \infty)$ if and only if $U = \bot$. -/
theorem convexOn_carlierBound_convexNormalCone_subspace_iff [CompleteSpace X]
    (U : Submodule ℝ X) [U.HasOrthogonalProjection] :
    ConvexOn ℝ (Set.univ ×ˢ (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
        (fun p : X × X × ℝ ↦
          carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) p.2.2 p.1 p.2.1) ↔
      U = ⊥ := by
  refine ⟨fun hconv ↦ by_contra fun hne ↦
    not_convexOn_carlierBound_convexNormalCone_subspace hne hconv, fun hU ↦ ?_⟩
  refine convexOn_perspective_norm_sq.congr ?_
  rintro ⟨x, xStar, γ⟩ ⟨-, -, hγ : 0 < γ⟩; dsimp only
  rw [carlierBound_convexNormalCone_subspace U hγ x xStar]
  have hproj_bot : ∀ z : X, U.starProjection z = 0 := fun z ↦ by
    have hz : U.starProjection z ∈ (⊥ : Submodule ℝ X) :=
      hU ▸ Submodule.starProjection_apply_mem U z
    rwa [Submodule.mem_bot] at hz
  rw [U.starProjection_orthogonal_val, hproj_bot x, hproj_bot xStar]; simp
/-- Concrete counterexample on $X = \mathbb{R}$ and $U = \bot$: $(x, x^*, \gamma) \mapsto
C_{N_{\{0\}}, \gamma}(x, x^*)$ is jointly convex on $\mathbb{R} \times \mathbb{R} \times
(0, \infty)$. -/
theorem convexOn_carlierBound_convexNormalCone_bot_real :
    ConvexOn ℝ (Set.univ ×ˢ (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
      (fun p : ℝ × ℝ × ℝ ↦
        carlierBound (VariationalAnalysis.convexNormalCone ((⊥ : Submodule ℝ ℝ) : Set ℝ))
          p.2.2 p.1 p.2.1) :=
  (convexOn_carlierBound_convexNormalCone_subspace_iff (⊥ : Submodule ℝ ℝ)).mpr rfl
/-- Separate convexity in $(x, x^*)$: for fixed $\gamma > 0$,
$(x, x^*) \mapsto C_{N_U, \gamma}(x, x^*)$ is convex on $X \times X$. -/
theorem convexOn_carlierBound_convexNormalCone_subspace_prod [CompleteSpace X]
    (U : Submodule ℝ X) [U.HasOrthogonalProjection] {γ : ℝ} (hγ : 0 < γ) :
    ConvexOn ℝ Set.univ (fun p : X × X ↦
      carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) γ p.1 p.2) := by
  refine ⟨convex_univ, fun ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, carlierBound_def,
    resolvent_convexNormalCone_subspace U hγ]
  set z₁ : X := x₁ - U.starProjection (x₁ + γ • y₁)
  set z₂ : X := x₂ - U.starProjection (x₂ + γ • y₂)
  have hlin : (a • x₁ + b • x₂) -
      U.starProjection ((a • x₁ + b • x₂) + γ • (a • y₁ + b • y₂)) = a • z₁ + b • z₂ := by
    simp only [z₁, z₂, map_add, map_smul]; rw [smul_add, smul_comm γ a, smul_comm γ b]; module
  have hsq : ‖a • z₁ + b • z₂‖ ^ 2 ≤ a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 := by
    have htri : ‖a • z₁ + b • z₂‖ ≤ a * ‖z₁‖ + b * ‖z₂‖ :=
      (norm_add_le (a • z₁) (b • z₂)).trans_eq
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hd : a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 - (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 =
        a * b * (‖z₁‖ - ‖z₂‖) ^ 2 := by linear_combination (a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2) * hab.symm
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), mul_nonneg ha hb]
  rw [hlin]
  exact (div_le_div_of_nonneg_right hsq hγ.le).trans_eq (by ring)
/-- Separate convexity in $\gamma$: for fixed $x, x^* \in X$,
$\gamma \mapsto C_{N_U, \gamma}(x, x^*)$ is convex on $(0, \infty)$. -/
theorem convexOn_carlierBound_convexNormalCone_subspace_step [CompleteSpace X]
    (U : Submodule ℝ X) [U.HasOrthogonalProjection] (x xStar : X) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun γ : ℝ ↦
      carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) γ x xStar) := by
  refine ⟨convex_Ioi 0, fun γ₁ (hγ₁ : 0 < γ₁) γ₂ (hγ₂ : 0 < γ₂) a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hγ : 0 < a * γ₁ + b * γ₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rwa [hab, one_mul]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hγ₁) (mul_nonneg hb hγ₂.le)
  rw [carlierBound_convexNormalCone_subspace U hγ,
    carlierBound_convexNormalCone_subspace U hγ₁,
    carlierBound_convexNormalCone_subspace U hγ₂]
  have hinv : 1 / (a * γ₁ + b * γ₂) ≤ a * (1 / γ₁) + b * (1 / γ₂) := by
    rw [div_le_iff₀ hγ, show (a * (1 / γ₁) + b * (1 / γ₂)) * (a * γ₁ + b * γ₂) =
      ((a * γ₂ + b * γ₁) * (a * γ₁ + b * γ₂)) / (γ₁ * γ₂) by field_simp [hγ₁.ne', hγ₂.ne'],
      le_div_iff₀ (mul_pos hγ₁ hγ₂)]
    have hid : (a * γ₂ + b * γ₁) * (a * γ₁ + b * γ₂) - (a + b) ^ 2 * (γ₁ * γ₂) =
        a * b * (γ₁ - γ₂) ^ 2 := by ring
    rw [hab, one_pow, one_mul] at hid; nlinarith [sq_nonneg (γ₁ - γ₂), mul_nonneg ha hb]
  linarith [mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖Uᗮ.starProjection x‖)]
/-- Monotonicity regime (i): if $x \in U$ and $x^* \notin U^\perp$, then
$\gamma \mapsto C_{N_U, \gamma}(x, x^*)$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_carlierBound_convexNormalCone_subspace [CompleteSpace X]
    (U : Submodule ℝ X) [U.HasOrthogonalProjection] {x xStar : X}
    (hx : x ∈ U) (hxStar : xStar ∉ Uᗮ) :
    StrictMonoOn (fun γ : ℝ ↦
      carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) γ x xStar) (Set.Ioi 0) := by
  intro α (hα : 0 < α) β (hβ : 0 < β) hαβ; dsimp only
  have hc₂ : 0 < ‖U.starProjection xStar‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hxStar (U.starProjection_apply_eq_zero_iff.mp h0))
  rw [carlierBound_convexNormalCone_subspace U hα, carlierBound_convexNormalCone_subspace U hβ,
    (starProjection_orthogonal_eq_zero_iff U).mpr hx]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add]
  exact mul_lt_mul_of_pos_right hαβ hc₂
/-- Monotonicity regime (ii): if $x \notin U$ and $x^* \in U^\perp$, then
$\gamma \mapsto C_{N_U, \gamma}(x, x^*)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_carlierBound_convexNormalCone_subspace [CompleteSpace X]
    (U : Submodule ℝ X) [U.HasOrthogonalProjection] {x xStar : X}
    (hx : x ∉ U) (hxStar : xStar ∈ Uᗮ) :
    StrictAntiOn (fun γ : ℝ ↦
      carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) γ x xStar) (Set.Ioi 0) := by
  intro α (hα : 0 < α) β (hβ : 0 < β) hαβ; dsimp only
  have hc₁ : 0 < ‖Uᗮ.starProjection x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
    hx ((starProjection_orthogonal_eq_zero_iff U).mp h0))
  rw [carlierBound_convexNormalCone_subspace U hα, carlierBound_convexNormalCone_subspace U hβ,
    U.starProjection_apply_eq_zero_iff.mpr hxStar]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero]
  exact mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hα hαβ) hc₁
/-- Monotonicity regime (iii): if $x \notin U$ and $x^* \notin U^\perp$, then
$\gamma_0 = \|P_{U^\perp} x\| / \|P_U x^*\| > 0$, and $\gamma \mapsto C_{N_U, \gamma}(x, x^*)$ is
strictly decreasing on $(0, \gamma_0]$ and strictly increasing on $[\gamma_0, \infty)$. -/
theorem strictAntiOn_and_strictMonoOn_carlierBound_convexNormalCone_subspace [CompleteSpace X]
    (U : Submodule ℝ X) [U.HasOrthogonalProjection] {x xStar : X}
    (hx : x ∉ U) (hxStar : xStar ∉ Uᗮ) :
    let γ₀ : ℝ := ‖(Uᗮ.starProjection x : X)‖ / ‖(U.starProjection xStar : X)‖
    0 < γ₀ ∧
      StrictAntiOn (fun γ : ℝ ↦
        carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) γ x xStar)
        (Set.Ioc 0 γ₀) ∧
      StrictMonoOn (fun γ : ℝ ↦
        carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) γ x xStar)
        (Set.Ici γ₀) := by
  set a : ℝ := ‖Uᗮ.starProjection x‖; set b : ℝ := ‖U.starProjection xStar‖
  have ha : 0 < a := norm_pos_iff.mpr fun h0 ↦ hx ((starProjection_orthogonal_eq_zero_iff U).mp h0)
  have hb : 0 < b := norm_pos_iff.mpr fun h0 ↦ hxStar (U.starProjection_apply_eq_zero_iff.mp h0)
  set γ₀ : ℝ := a / b
  have hγ₀ : 0 < γ₀ := div_pos ha hb
  have ha_eq : a ^ 2 = γ₀ ^ 2 * b ^ 2 := by dsimp only [γ₀]; field_simp [hb.ne']
  have hdiff : ∀ {α β : ℝ}, 0 < α → 0 < β →
      carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) β x xStar -
        carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) α x xStar =
      (β - α) * b ^ 2 * (α * β - γ₀ ^ 2) / (α * β) := fun {α β} hα hβ ↦ by
    rw [carlierBound_convexNormalCone_subspace U hβ, carlierBound_convexNormalCone_subspace U hα]
    change (1 / β) * a ^ 2 + β * b ^ 2 - ((1 / α) * a ^ 2 + α * b ^ 2) = _
    rw [ha_eq]; field_simp [hα.ne', hβ.ne']; ring
  refine ⟨hγ₀, fun α ⟨hα, _⟩ β ⟨hβ, hβγ⟩ hαβ ↦ ?_, fun α (hα : γ₀ ≤ α) β _ hαβ ↦ ?_⟩
  · dsimp only
    have hprod_lt : α * β < γ₀ ^ 2 := by
      linarith [mul_lt_mul_of_pos_right (lt_of_lt_of_le hαβ hβγ) hβ,
        mul_le_mul_of_nonneg_left hβγ hγ₀.le, sq γ₀]
    linarith [hdiff hα hβ, div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr hαβ) (sq_pos_of_pos hb)) (sub_neg.mpr hprod_lt)) (mul_pos hα hβ)]
  · dsimp only
    have hα_pos : 0 < α := lt_of_lt_of_le hγ₀ hα
    have hβ_pos : 0 < β := hα_pos.trans hαβ
    have hprod_gt : γ₀ ^ 2 < α * β := (pow_le_pow_left₀ hγ₀.le hα 2).trans_lt
      (by rw [sq]; exact mul_lt_mul_of_pos_left hαβ hα_pos)
    linarith [hdiff hα_pos hβ_pos, div_pos
      (mul_pos (mul_pos (sub_pos.mpr hαβ) (sq_pos_of_pos hb)) (sub_pos.mpr hprod_gt))
      (mul_pos hα_pos hβ_pos)]
/-- Monotonicity regime (iv): if $x \in U$ and $x^* \in U^\perp$, then
$C_{N_U, \gamma}(x, x^*) = 0$ for every $\gamma > 0$. -/
theorem carlierBound_convexNormalCone_subspace_eq_zero [CompleteSpace X]
    (U : Submodule ℝ X) [U.HasOrthogonalProjection] {x xStar : X}
    (hx : x ∈ U) (hxStar : xStar ∈ Uᗮ) {γ : ℝ} (hγ : 0 < γ) :
    carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) γ x xStar = 0 := by
  rw [carlierBound_convexNormalCone_subspace U hγ,
    (starProjection_orthogonal_eq_zero_iff U).mpr hx,
    U.starProjection_apply_eq_zero_iff.mpr hxStar]; simp

private lemma effectiveDomain_convexNormalCone_subspace (U : Submodule ℝ X) :
    MonotoneOperator.effectiveDomain (VariationalAnalysis.convexNormalCone (U : Set X)) =
      (U : Set X) :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hv⟩ ↦ hv.1,
    fun hx ↦ ⟨0, VariationalAnalysis.zero_mem_convexNormalCone hx⟩⟩

private lemma operatorRange_convexNormalCone_subspace (U : Submodule ℝ X) :
    MonotoneOperator.operatorRange (VariationalAnalysis.convexNormalCone (U : Set X)) =
      (Uᗮ : Set X) :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hv⟩ ↦ by
      have hx := hv.1; rwa [convexNormalCone_subspace_of_mem hx] at hv,
    fun hxS ↦ ⟨0, by rwa [convexNormalCone_subspace_of_mem U.zero_mem]⟩⟩

/-- Small-step ($\gamma \to 0^+$) asymptotic limit:
$\lim_{\gamma \to 0^+} C_{N_U, \gamma}(x, x^*) = \iota_U(x)$. -/
theorem tendsto_coe_carlierBound_convexNormalCone_subspace_nhdsGT_zero [CompleteSpace X]
    (U : Submodule ℝ X) [U.HasOrthogonalProjection] (x xStar : X) :
    Tendsto (fun γ : ℝ ↦
      (carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) γ x xStar : EReal))
      (𝓝[>] 0) (𝓝 (MonotoneOperator.indicatorEReal (U : Set X) x)) := by
  have hA := isMaxMono_convexNormalCone_subspace U
  by_cases hx : x ∈ U
  · rw [MonotoneOperator.indicatorEReal_of_mem hx]
    exact tendsto_coe_carlierBound_nhdsGT_zero hA
      (by rwa [effectiveDomain_convexNormalCone_subspace]) xStar
  · rw [MonotoneOperator.indicatorEReal_of_notMem hx]
    exact tendsto_coe_carlierBound_nhdsGT_zero_top hA
      (by rw [effectiveDomain_convexNormalCone_subspace,
          (isClosed_subspace_of_hasOrthogonalProjection U).closure_eq]; exact hx) xStar
/-- Large-step ($\gamma \to +\infty$) asymptotic limit:
$\lim_{\gamma \to +\infty} C_{N_U, \gamma}(x, x^*) = \iota_{U^\perp}(x^*)$. -/
theorem tendsto_coe_carlierBound_convexNormalCone_subspace_atTop [CompleteSpace X]
    (U : Submodule ℝ X) [U.HasOrthogonalProjection] (x xStar : X) :
    Tendsto (fun γ : ℝ ↦
      (carlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) γ x xStar : EReal))
      atTop (𝓝 (MonotoneOperator.indicatorEReal (Uᗮ : Set X) xStar)) := by
  have hA := isMaxMono_convexNormalCone_subspace U
  by_cases hxS : xStar ∈ Uᗮ
  · rw [MonotoneOperator.indicatorEReal_of_mem hxS]
    exact tendsto_coe_carlierBound_atTop_zero hA x
      (by rwa [operatorRange_convexNormalCone_subspace])
  · rw [MonotoneOperator.indicatorEReal_of_notMem hxS]
    exact tendsto_coe_carlierBound_atTop_top hA x
      (by rw [operatorRange_convexNormalCone_subspace, U.isClosed_orthogonal.closure_eq]; exact hxS)
/-- Supremum of Carlier's bound for $N_U$: $\sup_{\gamma > 0} C_{N_U, \gamma}(x, x^*) =
\iota_U(x) + \iota_{U^\perp}(x^*) = F_{N_U}(x, x^*) - \langle x, x^* \rangle$. -/
theorem supCarlierBound_convexNormalCone_subspace [CompleteSpace X]
    (U : Submodule ℝ X) [U.HasOrthogonalProjection] (x xStar : X) :
    supCarlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) x xStar =
      MonotoneOperator.indicatorEReal (U : Set X) x +
        MonotoneOperator.indicatorEReal (Uᗮ : Set X) xStar ∧
    supCarlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) x xStar =
      MonotoneOperator.fitzpatrick (VariationalAnalysis.convexNormalCone (U : Set X)) x xStar -
        (⟪x, xStar⟫_ℝ : EReal) := by
  have hA := isMaxMono_convexNormalCone_subspace U
  have hfitz := fitzpatrick_convexNormalCone_subspace_sub_inner U x xStar
  have hsup : supCarlierBound (VariationalAnalysis.convexNormalCone (U : Set X)) x xStar =
      MonotoneOperator.indicatorEReal (U : Set X) x +
        MonotoneOperator.indicatorEReal (Uᗮ : Set X) xStar := by
    refine le_antisymm (by rw [← hfitz.2, ← hfitz.1]; exact
      supCarlierBound_le_fitzpatrick_sub_inner hA x xStar) ?_
    by_cases hx : x ∈ U
    · by_cases hxS : xStar ∈ Uᗮ
      · rw [MonotoneOperator.indicatorEReal_of_mem hx,
          MonotoneOperator.indicatorEReal_of_mem hxS, add_zero]
        exact supCarlierBound_nonneg _ x xStar
      · rw [supCarlierBound_eq_top_of_notMem_closure_operatorRange hA x
          (by rw [operatorRange_convexNormalCone_subspace, U.isClosed_orthogonal.closure_eq]
              exact hxS)]; exact le_top
    · rw [supCarlierBound_eq_top_of_notMem_closure_effectiveDomain hA
        (by rw [effectiveDomain_convexNormalCone_subspace,
              (isClosed_subspace_of_hasOrthogonalProjection U).closure_eq]; exact hx) xStar]
      exact le_top
  exact ⟨hsup, hsup.trans (hfitz.1.trans hfitz.2).symm⟩
end SubspaceNormalCone

/-! ### Quadratic Energy and Identity Operator Example -/

section EnergyIdentity
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Fitzpatrick function of $\mathrm{Id}$: $F_{\mathrm{Id}}(x, x^*) = \frac{1}{4}\|x + x^*\|^2$. -/
theorem fitzpatrick_ofFun_id (x xStar : X) :
    MonotoneOperator.fitzpatrick (MonotoneOperator.ofFun (id : X → X)) x xStar =
      (((1 / 4 : ℝ) * ‖x + xStar‖ ^ 2 : ℝ) : EReal) := by
  have hquad : ∀ a : X, ⟪x, a⟫_ℝ + ⟪a, xStar⟫_ℝ - ⟪a, a⟫_ℝ =
      (1 / 4 : ℝ) * ‖x + xStar‖ ^ 2 - ‖a - (1 / 2 : ℝ) • (x + xStar)‖ ^ 2 := fun a ↦ by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      real_inner_smul_right, inner_add_right, real_inner_comm x a, real_inner_self_eq_norm_sq]; ring
  refine le_antisymm (MonotoneOperator.fitzpatrick_le_iff.mpr fun a v hv ↦ ?_) ?_
  · rw [MonotoneOperator.mem_ofFun_iff, id_eq] at hv; rw [hv, hquad a, EReal.coe_le_coe_iff]
    linarith [sq_nonneg ‖a - (1 / 2 : ℝ) • (x + xStar)‖]
  · have hmem : (1 / 2 : ℝ) • (x + xStar) ∈
        MonotoneOperator.ofFun (id : X → X) ((1 / 2 : ℝ) • (x + xStar)) := rfl
    have hle := MonotoneOperator.le_fitzpatrick (x := x) (u := xStar) hmem
    rwa [hquad ((1 / 2 : ℝ) • (x + xStar)), sub_self, norm_zero, zero_pow two_ne_zero,
      sub_zero] at hle
/-- Fitzpatrick gap of $\mathrm{Id}$:
$F_{\mathrm{Id}}(x, x^*) - \langle x, x^* \rangle = \frac{1}{4}\|x - x^*\|^2$. -/
theorem fitzpatrick_ofFun_id_sub_inner (x xStar : X) :
    MonotoneOperator.fitzpatrick (MonotoneOperator.ofFun (id : X → X)) x xStar -
        (⟪x, xStar⟫_ℝ : EReal) = (((1 / 4 : ℝ) * ‖x - xStar‖ ^ 2 : ℝ) : EReal) := by
  rw [fitzpatrick_ofFun_id, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
    norm_add_sq_real, norm_sub_sq_real]; ring
/-- Proximal mapping of $f = \frac{1}{2}\|\cdot\|^2$ (`halfNormSq`) on a real Hilbert space: for
$\gamma > 0$, $\mathrm{prox}_{\gamma f}(z) = (1 + \gamma)^{-1} z$. -/
theorem proximalOp_halfNormSq [CompleteSpace X] {γ : ℝ} (hγ : 0 < γ) (z : X) :
    VariationalAnalysis.proximalOp VariationalAnalysis.halfNormSq ⟨γ, hγ.le⟩ z =
      (1 + γ)⁻¹ • z := by
  have h1γ : 0 < 1 + γ := by linarith
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    VariationalAnalysis.inGamma0_halfNormSq.isProperPotential
    VariationalAnalysis.inGamma0_halfNormSq.convex_epigraph
    VariationalAnalysis.inGamma0_halfNormSq.lowerSemicontinuous
    (Subtype.mk_lt_mk.mpr hγ), VariationalAnalysis.subdifferential_halfNormSq,
    Set.mem_singleton_iff]
  change γ⁻¹ • (z - (1 + γ)⁻¹ • z) = (1 + γ)⁻¹ • z
  rw [show z - (1 + γ)⁻¹ • z = ((1 : ℝ) - (1 + γ)⁻¹) • z by rw [sub_smul, one_smul], smul_smul]
  congr 1; field_simp [hγ.ne', h1γ.ne']; ring

private lemma resolvent_ofFun_id [CompleteSpace X] {γ : ℝ} (hγ : 0 < γ) (z : X) :
    MonotoneOperator.resolvent (MonotoneOperator.ofFun (id : X → X)) γ z = (1 + γ)⁻¹ • z := by
  have hsub : MonotoneOperator.ofFun (id : X → X) =
      TauCeti.subdifferential (innerₗ X) VariationalAnalysis.halfNormSq := by
    funext w; rw [VariationalAnalysis.subdifferential_halfNormSq, MonotoneOperator.ofFun_def, id_eq]
  rw [hsub, MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos
    VariationalAnalysis.inGamma0_halfNormSq.isProperPotential
    VariationalAnalysis.inGamma0_halfNormSq.convex_epigraph
    VariationalAnalysis.inGamma0_halfNormSq.lowerSemicontinuous hγ, proximalOp_halfNormSq hγ]

/-- Carlier bound of $\mathrm{Id}$ on a real Hilbert space ($\gamma > 0$):
$C_{\mathrm{Id}, \gamma}(x, x^*) = \frac{\gamma}{(1 + \gamma)^2} \|x - x^*\|^2$. -/
theorem carlierBound_ofFun_id [CompleteSpace X] {γ : ℝ} (hγ : 0 < γ) (x xStar : X) :
    carlierBound (MonotoneOperator.ofFun (id : X → X)) γ x xStar =
      (γ / (1 + γ) ^ 2) * ‖x - xStar‖ ^ 2 := by
  have h1γ : 0 < 1 + γ := by linarith
  rw [carlierBound_def, resolvent_ofFun_id hγ]
  have hdiff : x - (1 + γ)⁻¹ • (x + γ • xStar) = (γ / (1 + γ)) • (x - xStar) := by
    have hcoeff : (1 : ℝ) - (1 + γ)⁻¹ = γ / (1 + γ) := by field_simp [h1γ.ne']; ring
    calc x - (1 + γ)⁻¹ • (x + γ • xStar)
        = (1 : ℝ) • x - (1 + γ)⁻¹ • x - ((1 + γ)⁻¹ * γ) • xStar := by
          rw [one_smul, smul_add, smul_smul]; abel
      _ = ((1 : ℝ) - (1 + γ)⁻¹) • x - (γ / (1 + γ)) • xStar := by
          rw [← sub_smul, show (1 + γ)⁻¹ * γ = γ / (1 + γ) by ring]
      _ = (γ / (1 + γ)) • (x - xStar) := by rw [hcoeff, smul_sub]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hγ.le h1γ.le), mul_pow]
  field_simp [hγ.ne', h1γ.ne']
/-- Subdifferential form of `carlierBound_ofFun_id` for $f = \frac{1}{2}\|\cdot\|^2$. -/
theorem carlierBound_subdifferential_halfNormSq [CompleteSpace X] {γ : ℝ} (hγ : 0 < γ)
    (x xStar : X) :
    carlierBound (TauCeti.subdifferential (innerₗ X) VariationalAnalysis.halfNormSq) γ x xStar =
      (γ / (1 + γ) ^ 2) * ‖x - xStar‖ ^ 2 := by
  have hsub : TauCeti.subdifferential (innerₗ X) (VariationalAnalysis.halfNormSq : X → EReal) =
      MonotoneOperator.ofFun (id : X → X) := by
    funext w; rw [VariationalAnalysis.subdifferential_halfNormSq, MonotoneOperator.ofFun_def, id_eq]
  rw [hsub, carlierBound_ofFun_id hγ]

private lemma energyFactor_jensen_num {x y a b : ℝ} (hab : a + b = 1) :
    let u := 1 + x; let v := 1 + y; let w := 1 + (a * x + b * y)
    a * x * v ^ 2 * w ^ 2 + b * y * u ^ 2 * w ^ 2 - (a * x + b * y) * u ^ 2 * v ^ 2 =
      a * b * (x - y) ^ 2 *
        (a * u * ((u - 2) * (v - 1) - 2) + b * v * ((v - 2) * (u - 1) - 2)) := by
  have hb : b = 1 - a := by linarith
  subst hb; ring

private lemma energyFactor_aux_neg {s t : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2)
    (ht0 : 0 < t) (ht2 : t ≤ 2) (hst : s ≠ t) :
    (1 + s - 2) * (1 + t - 1) - 2 < 0 := by
  rcases le_or_gt s 1 with hs1 | hs1
  · nlinarith
  · rcases lt_or_eq_of_le ht2 with hlt | rfl
    · nlinarith [mul_le_mul_of_nonneg_right (by linarith : s - 1 ≤ 1) ht0.le]
    · have hs_lt : s < 2 := lt_of_le_of_ne hs2 hst; nlinarith

/-- When $x \ne x^*$, $\gamma \mapsto C_{\mathrm{Id}, \gamma}(x, x^*)$ is strictly concave on
$(0, 2]$. -/
theorem strictConcaveOn_carlierBound_ofFun_id [CompleteSpace X] {x xStar : X} (hxy : x ≠ xStar) :
    StrictConcaveOn ℝ (Set.Ioc 0 2)
      (fun γ : ℝ ↦ carlierBound (MonotoneOperator.ofFun (id : X → X)) γ x xStar) := by
  have hc : 0 < ‖x - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hconc : StrictConcaveOn ℝ (Set.Ioc 0 2) (fun γ : ℝ ↦ γ / (1 + γ) ^ 2) := by
    refine ⟨convex_Ioc 0 2, fun s ⟨hs0, hs2⟩ t ⟨ht0, ht2⟩ hst a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; set u := 1 + s; set v := 1 + t; set w := 1 + (a * s + b * t)
    have hu : 0 < u := by dsimp [u]; linarith
    have hv : 0 < v := by dsimp [v]; linarith
    have hw : 0 < w := by dsimp [w]; nlinarith
    have hnum_neg : a * s * v ^ 2 * w ^ 2 + b * t * u ^ 2 * w ^ 2 -
        (a * s + b * t) * u ^ 2 * v ^ 2 < 0 := by
      rw [energyFactor_jensen_num hab]
      exact mul_neg_of_pos_of_neg
        (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hst)))
        (add_neg (mul_neg_of_pos_of_neg (by positivity) (energyFactor_aux_neg hs0 hs2 ht0 ht2 hst))
          (mul_neg_of_pos_of_neg (by positivity) (energyFactor_aux_neg ht0 ht2 hs0 hs2 hst.symm)))
    have hfrac : (a * (s / u ^ 2) + b * (t / v ^ 2) - (a * s + b * t) / w ^ 2) *
        (u ^ 2 * v ^ 2 * w ^ 2) =
        a * s * v ^ 2 * w ^ 2 + b * t * u ^ 2 * w ^ 2 - (a * s + b * t) * u ^ 2 * v ^ 2 := by
      field_simp [hu.ne', hv.ne', hw.ne']
    nlinarith [show 0 < u ^ 2 * v ^ 2 * w ^ 2 by positivity]
  refine (strictConcaveOn_mul_const hconc hc).congr fun γ ⟨hγ, _⟩ ↦ ?_
  dsimp only; rw [carlierBound_ofFun_id hγ]
/-- When $x \ne x^*$, $\gamma \mapsto C_{\mathrm{Id}, \gamma}(x, x^*)$ is strictly convex on
$[2, \infty)$. -/
theorem strictConvexOn_carlierBound_ofFun_id [CompleteSpace X] {x xStar : X} (hxy : x ≠ xStar) :
    StrictConvexOn ℝ (Set.Ici 2)
      (fun γ : ℝ ↦ carlierBound (MonotoneOperator.ofFun (id : X → X)) γ x xStar) := by
  have hc : 0 < ‖x - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hconv : StrictConvexOn ℝ (Set.Ici 2) (fun γ : ℝ ↦ γ / (1 + γ) ^ 2) := by
    refine ⟨convex_Ici 2, fun s (hs : 2 ≤ s) t (ht : 2 ≤ t) hst a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; set u := 1 + s; set v := 1 + t; set w := 1 + (a * s + b * t)
    have hu : 3 ≤ u := by dsimp [u]; linarith
    have hv : 3 ≤ v := by dsimp [v]; linarith
    have hw : 0 < w := by dsimp [w]; nlinarith
    have huv_ne : u ≠ v := fun h ↦ hst (by dsimp [u, v] at h; linarith)
    have hpos : ∀ {p q : ℝ}, 3 ≤ p → 3 ≤ q → p ≠ q → 0 < (p - 2) * (q - 1) - 2 :=
      fun {p q} hp hq hpq ↦ by
        rcases lt_or_eq_of_le hp with hgt | rfl
        · nlinarith [mul_lt_mul_of_pos_right (by linarith : 1 < p - 2) (by linarith : 0 < q - 1)]
        · have := lt_of_le_of_ne hq hpq; nlinarith
    have hnum_pos : 0 < a * s * v ^ 2 * w ^ 2 + b * t * u ^ 2 * w ^ 2 -
        (a * s + b * t) * u ^ 2 * v ^ 2 := by
      rw [energyFactor_jensen_num hab]
      exact mul_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hst)))
        (add_pos (mul_pos (by positivity) (hpos hu hv huv_ne))
          (mul_pos (by positivity) (hpos hv hu huv_ne.symm)))
    have hfrac : (a * (s / u ^ 2) + b * (t / v ^ 2) - (a * s + b * t) / w ^ 2) *
        (u ^ 2 * v ^ 2 * w ^ 2) =
        a * s * v ^ 2 * w ^ 2 + b * t * u ^ 2 * w ^ 2 - (a * s + b * t) * u ^ 2 * v ^ 2 := by
      field_simp [(by linarith : u ≠ 0), (by linarith : v ≠ 0), hw.ne']
    nlinarith [show 0 < u ^ 2 * v ^ 2 * w ^ 2 by positivity]
  refine (strictConvexOn_mul_const hconv hc).congr fun γ (hγ : 2 ≤ γ) ↦ ?_
  dsimp only; rw [carlierBound_ofFun_id (by linarith)]
/-- Value of $C_{\mathrm{Id}, \gamma}(x, x^*)$ at $\gamma = 1$:
$C_{\mathrm{Id}, 1}(x, x^*) = \frac{1}{4}\|x - x^*\|^2$. -/
theorem carlierBound_ofFun_id_one [CompleteSpace X] (x xStar : X) :
    carlierBound (MonotoneOperator.ofFun (id : X → X)) 1 x xStar =
      (1 / 4 : ℝ) * ‖x - xStar‖ ^ 2 := by
  rw [carlierBound_ofFun_id zero_lt_one]; norm_num
/-- Unique global maximizer of $\gamma \mapsto C_{\mathrm{Id}, \gamma}(x, x^*)$ on $(0, \infty)$ at
$\gamma = 1$ when $x \ne x^*$: for $\gamma > 0$ with $\gamma \ne 1$,
$C_{\mathrm{Id}, \gamma}(x, x^*) < C_{\mathrm{Id}, 1}(x, x^*)$. -/
theorem carlierBound_ofFun_id_lt_one [CompleteSpace X] {x xStar : X} (hxy : x ≠ xStar)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) :
    carlierBound (MonotoneOperator.ofFun (id : X → X)) γ x xStar <
      carlierBound (MonotoneOperator.ofFun (id : X → X)) 1 x xStar := by
  have hc : 0 < ‖x - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have h1γ : 0 < 1 + γ := by linarith
  rw [carlierBound_ofFun_id hγ, carlierBound_ofFun_id_one]
  refine mul_lt_mul_of_pos_right ?_ hc
  have hdiff : (1 / 4 : ℝ) - γ / (1 + γ) ^ 2 = (γ - 1) ^ 2 / (4 * (1 + γ) ^ 2) := by
    field_simp [h1γ.ne']; ring
  linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hγ1))
    (by positivity : 0 < 4 * (1 + γ) ^ 2)]
/-- At $\gamma = 1$, $C_{\mathrm{Id}, 1}(x, x^*) = F_{\mathrm{Id}}(x, x^*) - \langle x, x^* \rangle$
for all $x, x^* \in X$. -/
theorem coe_carlierBound_ofFun_id_one_eq_fitzpatrick_sub_inner [CompleteSpace X] (x xStar : X) :
    (carlierBound (MonotoneOperator.ofFun (id : X → X)) 1 x xStar : EReal) =
      MonotoneOperator.fitzpatrick (MonotoneOperator.ofFun (id : X → X)) x xStar -
        (⟪x, xStar⟫_ℝ : EReal) := by
  rw [carlierBound_ofFun_id_one, fitzpatrick_ofFun_id_sub_inner]
/-- Exact criterion for $C_{\mathrm{Id}, 1}(x, x^*) = F_{\mathrm{Id}}(x, x^*)$: equality holds iff
$\langle x, x^* \rangle = 0$. -/
theorem coe_carlierBound_ofFun_id_one_eq_fitzpatrick_iff [CompleteSpace X] (x xStar : X) :
    (carlierBound (MonotoneOperator.ofFun (id : X → X)) 1 x xStar : EReal) =
        MonotoneOperator.fitzpatrick (MonotoneOperator.ofFun (id : X → X)) x xStar ↔
      ⟪x, xStar⟫_ℝ = 0 := by
  rw [carlierBound_ofFun_id_one, fitzpatrick_ofFun_id, EReal.coe_eq_coe_iff,
    norm_sub_sq_real, norm_add_sq_real]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Concrete counterexample on $X = \mathbb{R}$ at $x = 1$ and $x^* = 2$:
$C_{\mathrm{Id}, 1}(1, 2) = \frac{1}{4} \ne \frac{9}{4} = F_{\mathrm{Id}}(1, 2)$. -/
theorem exists_counterexample_carlierBound_ofFun_id_one_ne_fitzpatrick_real :
    (1 : ℝ) ≠ (2 : ℝ) ∧
      (carlierBound (MonotoneOperator.ofFun (id : ℝ → ℝ)) 1 (1 : ℝ) (2 : ℝ) : EReal) ≠
        MonotoneOperator.fitzpatrick (MonotoneOperator.ofFun (id : ℝ → ℝ)) (1 : ℝ) (2 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  rw [ne_eq, coe_carlierBound_ofFun_id_one_eq_fitzpatrick_iff, real_inner_eq_mul]; norm_num
end EnergyIdentity

/-! ### Skew Rotator on $\mathbb{R}^2$ -/

section SkewRotator

private lemma rot90Fun_inner_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, MonotoneOperator.rot90Fun x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, MonotoneOperator.rot90Fun_apply_zero,
    MonotoneOperator.rot90Fun_apply_one]; ring

private lemma rot90Fun_skew (a b : EuclideanSpace ℝ (Fin 2)) :
    ⟪a, MonotoneOperator.rot90Fun b⟫_ℝ = -⟪MonotoneOperator.rot90Fun a, b⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, MonotoneOperator.rot90Fun_apply_zero,
    MonotoneOperator.rot90Fun_apply_one]; ring

private lemma norm_rot90Fun_sq (a : EuclideanSpace ℝ (Fin 2)) :
    ‖MonotoneOperator.rot90Fun a‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, MonotoneOperator.rot90Fun_apply_zero,
    MonotoneOperator.rot90Fun_apply_one]; ring

/-- Fitzpatrick function of the $\pi/2$ skew rotator $A(x_0, x_1) = (-x_1, x_0)$ on $\mathbb{R}^2$:
$F_A(x, x^*) = \iota_{\mathrm{gra}\,A}(x, x^*)$. -/
theorem fitzpatrick_ofFun_rot90Fun (x xStar : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOperator.fitzpatrick (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) x xStar =
      MonotoneOperator.indicatorEReal
        (MonotoneOperator.graph (MonotoneOperator.ofFun MonotoneOperator.rot90Fun)) (x, xStar) := by
  have hexpr : ∀ a : EuclideanSpace ℝ (Fin 2),
      ⟪x, MonotoneOperator.rot90Fun a⟫_ℝ + ⟪a, xStar⟫_ℝ - ⟪a, MonotoneOperator.rot90Fun a⟫_ℝ =
        ⟪a, xStar - MonotoneOperator.rot90Fun x⟫_ℝ := fun a ↦ by
    rw [rot90Fun_inner_eq_zero, sub_zero, rot90Fun_skew x a, inner_sub_right,
      real_inner_comm a (MonotoneOperator.rot90Fun x)]; ring
  by_cases hmem : (x, xStar) ∈
      MonotoneOperator.graph (MonotoneOperator.ofFun MonotoneOperator.rot90Fun)
  · rw [MonotoneOperator.indicatorEReal_of_mem hmem]
    have hxS : xStar = MonotoneOperator.rot90Fun x := hmem
    refine le_antisymm (MonotoneOperator.fitzpatrick_le_iff.mpr fun a v hv ↦ ?_) ?_
    · rw [MonotoneOperator.mem_ofFun_iff] at hv
      rw [hv, hexpr a, hxS, sub_self, inner_zero_right, EReal.coe_zero]
    · have h0 : MonotoneOperator.rot90Fun 0 ∈
          MonotoneOperator.ofFun MonotoneOperator.rot90Fun 0 := rfl
      have hle := MonotoneOperator.le_fitzpatrick (x := x) (u := xStar) h0
      rwa [hexpr 0, inner_zero_left, EReal.coe_zero] at hle
  · rw [MonotoneOperator.indicatorEReal_of_notMem hmem]
    refine fitzpatrick_eq_top_of_unbounded
      ⟨(0, MonotoneOperator.rot90Fun 0), MonotoneOperator.mem_graph_iff.mpr rfl⟩ fun r ↦ ?_
    let w : EuclideanSpace ℝ (Fin 2) := xStar - MonotoneOperator.rot90Fun x
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hmem (sub_eq_zero.mp h0))
    let t : ℝ := (max r 0 + 1) / ‖w‖ ^ 2
    refine ⟨t • w, MonotoneOperator.rot90Fun (t • w), rfl, ?_⟩
    rw [hexpr (t • w), real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hw_pos.ne']
    linarith [le_max_left r 0]
/-- Fitzpatrick gap identity for the skew rotator on $\mathbb{R}^2$:
$F_A(x, x^*) = \iota_{\mathrm{gra}\,A}(x, x^*) = F_A(x, x^*) - \langle x, x^* \rangle$. -/
theorem fitzpatrick_ofFun_rot90Fun_sub_inner (x xStar : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOperator.fitzpatrick (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) x xStar =
      MonotoneOperator.fitzpatrick (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) x xStar -
        (⟪x, xStar⟫_ℝ : EReal) := by
  rw [fitzpatrick_ofFun_rot90Fun]
  by_cases hmem : (x, xStar) ∈
      MonotoneOperator.graph (MonotoneOperator.ofFun MonotoneOperator.rot90Fun)
  · have hxS : xStar = MonotoneOperator.rot90Fun x := hmem
    rw [MonotoneOperator.indicatorEReal_of_mem hmem, hxS, rot90Fun_inner_eq_zero,
      EReal.coe_zero, sub_zero]
  · rw [MonotoneOperator.indicatorEReal_of_notMem hmem, EReal.top_sub_coe]
/-- Resolvent of $A = \mathrm{rot90Fun}$ on $\mathbb{R}^2$ ($\gamma > 0$):
$J_{\gamma A}(x) = (1 + \gamma^2)^{-1}(x - \gamma A x)$. -/
theorem resolvent_ofFun_rot90Fun {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOperator.resolvent (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) γ x =
      (1 + γ ^ 2)⁻¹ • (x - γ • MonotoneOperator.rot90Fun x) := by
  have h1γ : 0 < 1 + γ ^ 2 := by positivity
  symm
  rw [MonotoneOperator.isMaximalMonotone_ofFun_rot90Fun.eq_resolvent_iff hγ]
  let p := (1 + γ ^ 2)⁻¹ • (x - γ • MonotoneOperator.rot90Fun x)
  refine ⟨MonotoneOperator.rot90Fun p, rfl, ?_⟩
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [p, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, MonotoneOperator.rot90Fun_apply_zero,
      MonotoneOperator.rot90Fun_apply_one]; field_simp [h1γ.ne']; ring
  · simp only [p, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, MonotoneOperator.rot90Fun_apply_zero,
      MonotoneOperator.rot90Fun_apply_one]; field_simp [h1γ.ne']; ring
/-- First coordinate of $J_{\gamma A}(x)$ for the skew rotator ($\gamma > 0$). -/
theorem resolvent_ofFun_rot90Fun_apply_zero {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (MonotoneOperator.resolvent (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) γ x).ofLp 0 =
      (1 + γ ^ 2)⁻¹ * (x.ofLp 0 + γ * x.ofLp 1) := by
  rw [resolvent_ofFun_rot90Fun hγ]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    MonotoneOperator.rot90Fun_apply_zero]; ring
/-- Second coordinate of $J_{\gamma A}(x)$ for the skew rotator ($\gamma > 0$). -/
theorem resolvent_ofFun_rot90Fun_apply_one {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (MonotoneOperator.resolvent (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) γ x).ofLp 1 =
      (1 + γ ^ 2)⁻¹ * (-γ * x.ofLp 0 + x.ofLp 1) := by
  rw [resolvent_ofFun_rot90Fun hγ]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    MonotoneOperator.rot90Fun_apply_one]; ring
/-- Carlier bound of $A = \mathrm{rot90Fun}$ on $\mathbb{R}^2$ ($\gamma > 0$):
$C_{A, \gamma}(x, x^*) = \frac{\gamma}{1 + \gamma^2}\|A x - x^*\|^2$. -/
theorem carlierBound_ofFun_rot90Fun {γ : ℝ} (hγ : 0 < γ) (x xStar : EuclideanSpace ℝ (Fin 2)) :
    carlierBound (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) γ x xStar =
      (γ / (1 + γ ^ 2)) * ‖MonotoneOperator.rot90Fun x - xStar‖ ^ 2 := by
  have h1γ : 0 < 1 + γ ^ 2 := by positivity
  rw [carlierBound_def, resolvent_ofFun_rot90Fun hγ]
  set u : EuclideanSpace ℝ (Fin 2) := MonotoneOperator.rot90Fun x - xStar
  have hdiff : x - (1 + γ ^ 2)⁻¹ • ((x + γ • xStar) -
      γ • MonotoneOperator.rot90Fun (x + γ • xStar)) =
      (γ / (1 + γ ^ 2)) • (u - γ • MonotoneOperator.rot90Fun u) := by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [u, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, MonotoneOperator.rot90Fun_apply_zero,
        MonotoneOperator.rot90Fun_apply_one]; field_simp [h1γ.ne']; ring
    · simp only [u, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, MonotoneOperator.rot90Fun_apply_zero,
        MonotoneOperator.rot90Fun_apply_one]; field_simp [h1γ.ne']; ring
  have hnorm : ‖u - γ • MonotoneOperator.rot90Fun u‖ ^ 2 = (1 + γ ^ 2) * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, rot90Fun_inner_eq_zero, mul_zero, mul_zero,
      sub_zero, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow, norm_rot90Fun_sq]; ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hγ.le h1γ.le), mul_pow, hnorm]
  field_simp [hγ.ne', h1γ.ne']

private lemma rotFactor_jensen_num {x y a b : ℝ} (hab : a + b = 1) :
    let w := a * x + b * y
    a * x * (1 + y ^ 2) * (1 + w ^ 2) + b * y * (1 + x ^ 2) * (1 + w ^ 2) -
        w * (1 + x ^ 2) * (1 + y ^ 2) =
      a * b * (x - y) ^ 2 *
        (a * ((x ^ 2 - 1) * y - 2 * x) + b * ((y ^ 2 - 1) * x - 2 * y)) := by
  have hb : b = 1 - a := by linarith
  subst hb; ring

private lemma rotFactor_aux_neg {x y : ℝ} (hx0 : 0 < x) (hx3 : x ≤ Real.sqrt 3)
    (hy0 : 0 < y) (hy3 : y ≤ Real.sqrt 3) (hxy : x ≠ y) :
    (x ^ 2 - 1) * y - 2 * x < 0 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases le_or_gt (x ^ 2 - 1) 0 with hle | hgt
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hy0.le]
  · have hbound : (x ^ 2 - 1) * Real.sqrt 3 - 2 * x =
        (x - Real.sqrt 3) * (Real.sqrt 3 * x + 1) := by nlinarith [hsq3]
    have hpos_f : 0 < Real.sqrt 3 * x + 1 := by positivity
    rcases lt_or_eq_of_le hx3 with hx_lt | rfl
    · linarith [mul_le_mul_of_nonneg_left hy3 hgt.le,
        mul_neg_of_neg_of_pos (by linarith : x - Real.sqrt 3 < 0) hpos_f]
    · linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hy3 hxy.symm) hgt]

private lemma rotFactor_aux_pos {x y : ℝ} (hx3 : Real.sqrt 3 ≤ x)
    (hy3 : Real.sqrt 3 ≤ y) (hxy : x ≠ y) :
    0 < (x ^ 2 - 1) * y - 2 * x := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgt : 0 < x ^ 2 - 1 := by linarith [pow_le_pow_left₀ hs3.le hx3 2]
  have hbound : (x ^ 2 - 1) * Real.sqrt 3 - 2 * x =
      (x - Real.sqrt 3) * (Real.sqrt 3 * x + 1) := by nlinarith [hsq3]
  have hpos_f : 0 < Real.sqrt 3 * x + 1 := by nlinarith [hs3, hx3]
  rcases lt_or_eq_of_le hx3 with hx_gt | rfl
  · linarith [mul_le_mul_of_nonneg_left hy3 hgt.le,
      mul_pos (by linarith : 0 < x - Real.sqrt 3) hpos_f]
  · linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hy3 hxy) hgt]

/-- If $A x \ne x^*$, $\gamma \mapsto C_{A, \gamma}(x, x^*)$ for the skew rotator is strictly
concave on $(0, \sqrt{3}]$. -/
theorem strictConcaveOn_carlierBound_ofFun_rot90Fun {x xStar : EuclideanSpace ℝ (Fin 2)}
    (h : MonotoneOperator.rot90Fun x ≠ xStar) :
    StrictConcaveOn ℝ (Set.Ioc 0 (Real.sqrt 3))
      (fun γ : ℝ ↦ carlierBound (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) γ x xStar) := by
  have hc : 0 < ‖MonotoneOperator.rot90Fun x - xStar‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have hconc : StrictConcaveOn ℝ (Set.Ioc 0 (Real.sqrt 3)) (fun γ : ℝ ↦ γ / (1 + γ ^ 2)) := by
    refine ⟨convex_Ioc 0 (Real.sqrt 3), fun s ⟨hs0, hs3⟩ t ⟨ht0, ht3⟩ hst a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; set w := a * s + b * t
    have hnum_neg : a * s * (1 + t ^ 2) * (1 + w ^ 2) + b * t * (1 + s ^ 2) * (1 + w ^ 2) -
        w * (1 + s ^ 2) * (1 + t ^ 2) < 0 := by
      rw [rotFactor_jensen_num hab]
      exact mul_neg_of_pos_of_neg
        (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hst)))
        (add_neg (mul_neg_of_pos_of_neg ha (rotFactor_aux_neg hs0 hs3 ht0 ht3 hst))
          (mul_neg_of_pos_of_neg hb (rotFactor_aux_neg ht0 ht3 hs0 hs3 hst.symm)))
    have hfrac : (a * (s / (1 + s ^ 2)) + b * (t / (1 + t ^ 2)) - w / (1 + w ^ 2)) *
        ((1 + s ^ 2) * (1 + t ^ 2) * (1 + w ^ 2)) =
        a * s * (1 + t ^ 2) * (1 + w ^ 2) + b * t * (1 + s ^ 2) * (1 + w ^ 2) -
          w * (1 + s ^ 2) * (1 + t ^ 2) := by
      field_simp [(by positivity : 1 + s ^ 2 ≠ 0), (by positivity : 1 + t ^ 2 ≠ 0),
        (by positivity : 1 + w ^ 2 ≠ 0)]
    nlinarith [show 0 < (1 + s ^ 2) * (1 + t ^ 2) * (1 + w ^ 2) by positivity]
  refine (strictConcaveOn_mul_const hconc hc).congr fun γ ⟨hγ, _⟩ ↦ ?_
  dsimp only; rw [carlierBound_ofFun_rot90Fun hγ]
/-- If $A x \ne x^*$, $\gamma \mapsto C_{A, \gamma}(x, x^*)$ for the skew rotator is strictly
convex on $[\sqrt{3}, \infty)$. -/
theorem strictConvexOn_carlierBound_ofFun_rot90Fun {x xStar : EuclideanSpace ℝ (Fin 2)}
    (h : MonotoneOperator.rot90Fun x ≠ xStar) :
    StrictConvexOn ℝ (Set.Ici (Real.sqrt 3))
      (fun γ : ℝ ↦ carlierBound (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) γ x xStar) := by
  have hc : 0 < ‖MonotoneOperator.rot90Fun x - xStar‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hconv : StrictConvexOn ℝ (Set.Ici (Real.sqrt 3)) (fun γ : ℝ ↦ γ / (1 + γ ^ 2)) := by
    refine ⟨convex_Ici (Real.sqrt 3), fun s (hs : Real.sqrt 3 ≤ s) t (ht : Real.sqrt 3 ≤ t)
      hst a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; set w := a * s + b * t
    have hnum_pos : 0 < a * s * (1 + t ^ 2) * (1 + w ^ 2) + b * t * (1 + s ^ 2) * (1 + w ^ 2) -
        w * (1 + s ^ 2) * (1 + t ^ 2) := by
      rw [rotFactor_jensen_num hab]
      exact mul_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hst)))
        (add_pos (mul_pos ha (rotFactor_aux_pos hs ht hst))
          (mul_pos hb (rotFactor_aux_pos ht hs hst.symm)))
    have hfrac : (a * (s / (1 + s ^ 2)) + b * (t / (1 + t ^ 2)) - w / (1 + w ^ 2)) *
        ((1 + s ^ 2) * (1 + t ^ 2) * (1 + w ^ 2)) =
        a * s * (1 + t ^ 2) * (1 + w ^ 2) + b * t * (1 + s ^ 2) * (1 + w ^ 2) -
          w * (1 + s ^ 2) * (1 + t ^ 2) := by
      field_simp [(by positivity : 1 + s ^ 2 ≠ 0), (by positivity : 1 + t ^ 2 ≠ 0),
        (by positivity : 1 + w ^ 2 ≠ 0)]
    nlinarith [show 0 < (1 + s ^ 2) * (1 + t ^ 2) * (1 + w ^ 2) by positivity]
  refine (strictConvexOn_mul_const hconv hc).congr fun γ (hγ : Real.sqrt 3 ≤ γ) ↦ ?_
  dsimp only; rw [carlierBound_ofFun_rot90Fun (lt_of_lt_of_le hs3_pos hγ)]
/-- Value of $C_{A, \gamma}(x, x^*)$ at $\gamma = 1$ for the skew rotator. -/
theorem carlierBound_ofFun_rot90Fun_one (x xStar : EuclideanSpace ℝ (Fin 2)) :
    carlierBound (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) 1 x xStar =
      (1 / 2 : ℝ) * ‖MonotoneOperator.rot90Fun x - xStar‖ ^ 2 := by
  rw [carlierBound_ofFun_rot90Fun zero_lt_one]; norm_num
/-- Unique global maximizer of $\gamma \mapsto C_{A, \gamma}(x, x^*)$ on $(0, \infty)$ at
$\gamma = 1$ when $A x \ne x^*$. -/
theorem carlierBound_ofFun_rot90Fun_lt_one {x xStar : EuclideanSpace ℝ (Fin 2)}
    (h : MonotoneOperator.rot90Fun x ≠ xStar) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) :
    carlierBound (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) γ x xStar <
      carlierBound (MonotoneOperator.ofFun MonotoneOperator.rot90Fun) 1 x xStar := by
  have hc : 0 < ‖MonotoneOperator.rot90Fun x - xStar‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have h1γ : 0 < 1 + γ ^ 2 := by positivity
  rw [carlierBound_ofFun_rot90Fun hγ, carlierBound_ofFun_rot90Fun_one]
  refine mul_lt_mul_of_pos_right ?_ hc
  have hdiff : (1 / 2 : ℝ) - γ / (1 + γ ^ 2) = (γ - 1) ^ 2 / (2 * (1 + γ ^ 2)) := by
    field_simp [h1γ.ne']; ring
  linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hγ1))
    (by positivity : 0 < 2 * (1 + γ ^ 2))]
end SkewRotator

/-! ### Negative Burg Entropy on $\mathbb{R}$ -/

section BurgEntropy
/-- The (negative) Burg entropy $f(x) = -\ln x$ for $x > 0$ and $+\infty$ for $x \le 0$. -/
noncomputable def burgEntropy (x : ℝ) : EReal :=
  if 0 < x then ((-Real.log x : ℝ) : EReal) else ⊤
/-- Definitional unfolding of `burgEntropy`. -/
theorem burgEntropy_def (x : ℝ) :
    burgEntropy x = if 0 < x then ((-Real.log x : ℝ) : EReal) else ⊤ := rfl
/-- Evaluation of `burgEntropy` on $(0, \infty)$. -/
@[simp, grind =] theorem burgEntropy_of_pos {x : ℝ} (hx : 0 < x) :
    burgEntropy x = ((-Real.log x : ℝ) : EReal) := by simp [burgEntropy_def, hx]
/-- Evaluation of `burgEntropy` on $(-\infty, 0]$. -/
@[simp, grind =] theorem burgEntropy_of_nonpos {x : ℝ} (hx : x ≤ 0) : burgEntropy x = ⊤ := by
  rw [burgEntropy_def]; split_ifs <;> first | rfl | linarith

private lemma burgEntropy_ne_bot (z : ℝ) : burgEntropy z ≠ ⊥ := by
  by_cases hz : 0 < z
  · rw [burgEntropy_of_pos hz]; exact EReal.coe_ne_bot _
  · rw [burgEntropy_of_nonpos (le_of_not_gt hz)]; exact top_ne_bot

/-- `burgEntropy` belongs to $\Gamma_0(\mathbb{R})$. -/
theorem inGamma0_burgEntropy : VariationalAnalysis.InGamma0 burgEntropy := by
  refine ⟨⟨burgEntropy_ne_bot, 1, by rw [burgEntropy_of_pos zero_lt_one]; exact EReal.coe_ne_top _⟩,
    lsc_of_isClosed_sublevel burgEntropy_ne_bot fun r ↦ ?_, ?_⟩
  · rw [show burgEntropy ⁻¹' Set.Iic (r : EReal) = Set.Ici (Real.exp (-r)) from Set.ext fun x ↦ by
      simp only [mem_preimage, mem_Iic, mem_Ici]
      by_cases hx : 0 < x
      · rw [burgEntropy_of_pos hx, EReal.coe_le_coe_iff, ← Real.le_log_iff_exp_le hx]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · rw [burgEntropy_of_nonpos (le_of_not_gt hx)]
        exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.coe_lt_top r)),
          fun h ↦ absurd ((Real.exp_pos (-r)).trans_le h) hx⟩]
    exact isClosed_Ici
  · rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have hx₁ : 0 < x₁ := by_contra fun hle ↦ EReal.coe_ne_top r₁
      (top_le_iff.mp (by rwa [burgEntropy_of_nonpos (le_of_not_gt hle)] at h₁))
    have hx₂ : 0 < x₂ := by_contra fun hle ↦ EReal.coe_ne_top r₂
      (top_le_iff.mp (by rwa [burgEntropy_of_nonpos (le_of_not_gt hle)] at h₂))
    rw [burgEntropy_of_pos hx₁, EReal.coe_le_coe_iff] at h₁
    rw [burgEntropy_of_pos hx₂, EReal.coe_le_coe_iff] at h₂
    have hx : 0 < a * x₁ + b * x₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢; rwa [hab, one_mul]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx₁) (mul_nonneg hb hx₂.le)
    rw [burgEntropy_of_pos hx, EReal.coe_le_coe_iff]
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx₁ hx₂ ha hb hab
    simp only [smul_eq_mul] at hlog; nlinarith

private lemma neg_inv_mem_subdifferential_burgEntropy {p : ℝ} (hp : 0 < p) :
    -p⁻¹ ∈ TauCeti.subdifferential (innerₗ ℝ) burgEntropy p := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨burgEntropy_ne_bot p,
    by rw [burgEntropy_of_pos hp]; exact EReal.coe_ne_top _, fun y ↦ ?_⟩
  by_cases hy : 0 < y
  · rw [burgEntropy_of_pos hp, burgEntropy_of_pos hy, innerₗ_real_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hp)
    rw [Real.log_div hy.ne' hp.ne'] at hlog
    have hprod : (y - p) * (-p⁻¹) = 1 - y / p := by field_simp [hp.ne']; ring
    linarith
  · rw [burgEntropy_of_nonpos (le_of_not_gt hy)]; exact le_top

/-- Proximal mapping of `burgEntropy` ($\gamma > 0$):
$\mathrm{prox}_{\gamma f}(z) = \frac{z + \sqrt{z^2 + 4\gamma}}{2}$. -/
theorem proximalOp_burgEntropy {γ : ℝ} (hγ : 0 < γ) (z : ℝ) :
    VariationalAnalysis.proximalOp burgEntropy ⟨γ, hγ.le⟩ z =
      (z + Real.sqrt (z ^ 2 + 4 * γ)) / 2 := by
  set s : ℝ := Real.sqrt (z ^ 2 + 4 * γ); set p : ℝ := (z + s) / 2
  have hs_sq : s ^ 2 = z ^ 2 + 4 * γ := Real.sq_sqrt (by positivity)
  have hs_gt : |z| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith)
  have hp_pos : 0 < p := by have := neg_le_abs z; dsimp only [p]; linarith
  have hp_quad : p * (z - p) = -γ := by
    calc p * (z - p) = (z ^ 2 - s ^ 2) / 4 := by dsimp only [p]; ring
      _ = -γ := by rw [hs_sq]; ring
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    inGamma0_burgEntropy.isProperPotential inGamma0_burgEntropy.convex_epigraph
    inGamma0_burgEntropy.lowerSemicontinuous (Subtype.mk_lt_mk.mpr hγ)]
  have hcast : ((⟨γ, hγ.le⟩ : ℝ≥0) : ℝ)⁻¹ • (z - p) = -p⁻¹ := by
    change γ⁻¹ * (z - p) = -p⁻¹; field_simp [hγ.ne', hp_pos.ne']; linarith [hp_quad]
  exact hcast ▸ neg_inv_mem_subdifferential_burgEntropy hp_pos
/-- Closed-form Carlier bound of $\partial f$ for `burgEntropy` ($\gamma > 0$). -/
theorem carlierBound_subdifferential_burgEntropy {γ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    carlierBound (TauCeti.subdifferential (innerₗ ℝ) burgEntropy) γ x y =
      ((x - γ * y) - Real.sqrt ((x + γ * y) ^ 2 + 4 * γ)) ^ 2 / (4 * γ) := by
  rw [carlierBound_subdifferential_eq_proximalOp inGamma0_burgEntropy hγ x y,
    smul_eq_mul, proximalOp_burgEntropy hγ (x + γ * y), Real.norm_eq_abs, sq_abs,
    show x - (x + γ * y + Real.sqrt ((x + γ * y) ^ 2 + 4 * γ)) / 2 =
      ((x - γ * y) - Real.sqrt ((x + γ * y) ^ 2 + 4 * γ)) / 2 by ring]
  field_simp [hγ.ne']; ring
/-- Boundary evaluation at $x = 0$ for `burgEntropy` ($\gamma > 0$). -/
theorem carlierBound_subdifferential_burgEntropy_zero {γ : ℝ} (hγ : 0 < γ) (y : ℝ) :
    carlierBound (TauCeti.subdifferential (innerₗ ℝ) burgEntropy) γ 0 y =
      ((Real.sqrt γ * y + Real.sqrt (γ * y ^ 2 + 4)) / 2) ^ 2 := by
  rw [carlierBound_subdifferential_burgEntropy hγ 0 y, zero_sub, zero_add,
    show (γ * y) ^ 2 + 4 * γ = γ * (γ * y ^ 2 + 4) by ring, Real.sqrt_mul hγ.le]
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hnum : (-(γ * y) - Real.sqrt γ * Real.sqrt (γ * y ^ 2 + 4)) ^ 2 =
      γ * (Real.sqrt γ * y + Real.sqrt (γ * y ^ 2 + 4)) ^ 2 := by
    calc (-(γ * y) - Real.sqrt γ * Real.sqrt (γ * y ^ 2 + 4)) ^ 2
        = (-(Real.sqrt γ ^ 2 * y) - Real.sqrt γ * Real.sqrt (γ * y ^ 2 + 4)) ^ 2 := by rw [hsq]
      _ = Real.sqrt γ ^ 2 * (Real.sqrt γ * y + Real.sqrt (γ * y ^ 2 + 4)) ^ 2 := by ring
      _ = γ * (Real.sqrt γ * y + Real.sqrt (γ * y ^ 2 + 4)) ^ 2 := by rw [hsq]
  rw [hnum]; field_simp [hγ.ne']; ring
/-- Nonzero boundary small-step limit $\lim_{\gamma \to 0^+} C_{\partial f, \gamma}(0, y) = 1$ for
`burgEntropy`. -/
theorem tendsto_carlierBound_subdifferential_burgEntropy_zero (y : ℝ) :
    Tendsto (fun γ : ℝ ↦ carlierBound (TauCeti.subdifferential (innerₗ ℝ) burgEntropy) γ 0 y)
      (𝓝[>] 0) (𝓝 1) := by
  let g : ℝ → ℝ := fun γ ↦ ((Real.sqrt γ * y + Real.sqrt (γ * y ^ 2 + 4)) / 2) ^ 2
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg0 : g 0 = 1 := by
    dsimp only [g]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact (hg0 ▸ (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun γ hγ ↦
      (carlierBound_subdifferential_burgEntropy_zero hγ y).symm)
/-- Small-step ($\gamma \to 0^+$) limit function of `burgEntropy`: $+\infty$ for $x < 0$, $1$ at
$x = 0$, and $0$ for $x > 0$. -/
noncomputable def burgZeroLimit (x : ℝ) : EReal := if x < 0 then ⊤ else if x = 0 then 1 else 0
/-- Definitional unfolding of `burgZeroLimit`. -/
theorem burgZeroLimit_def (x : ℝ) :
    burgZeroLimit x = if x < 0 then ⊤ else if x = 0 then 1 else 0 := rfl
/-- Evaluation of `burgZeroLimit` on $(-\infty, 0)$. -/
@[simp, grind =] theorem burgZeroLimit_of_neg {x : ℝ} (hx : x < 0) : burgZeroLimit x = ⊤ := by
  simp [burgZeroLimit_def, hx]
/-- Evaluation of `burgZeroLimit` at $0$. -/
@[simp, grind =] theorem burgZeroLimit_zero : burgZeroLimit 0 = 1 := by simp [burgZeroLimit_def]
/-- Evaluation of `burgZeroLimit` on $(0, \infty)$. -/
@[simp, grind =] theorem burgZeroLimit_of_pos {x : ℝ} (hx : 0 < x) : burgZeroLimit x = 0 := by
  rw [burgZeroLimit_def]; split_ifs <;> first | rfl | linarith
/-- Full small-step ($\gamma \to 0^+$) limit of $C_{\partial f, \gamma}(x, y)$ for `burgEntropy`. -/
theorem tendsto_coe_carlierBound_subdifferential_burgEntropy (x y : ℝ) :
    Tendsto (fun γ : ℝ ↦
      (carlierBound (TauCeti.subdifferential (innerₗ ℝ) burgEntropy) γ x y : EReal))
      (𝓝[>] 0) (𝓝 (burgZeroLimit x)) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [burgZeroLimit_of_neg hx]
    refine tendsto_coe_carlierBound_subdifferential_nhdsGT_zero_top_of_notMem_closure_dom
      inGamma0_burgEntropy ?_ y
    have hdom : {z : ℝ | burgEntropy z ≠ ⊤} = Set.Ioi 0 := by
      ext z; simp only [Set.mem_ofPred_eq, mem_Ioi]
      exact ⟨fun h ↦ by_contra fun hz ↦ h (burgEntropy_of_nonpos (le_of_not_gt hz)),
        fun hz ↦ by rw [burgEntropy_of_pos hz]; exact EReal.coe_ne_top _⟩
    rw [hdom, closure_Ioi, mem_Ici, not_le]; exact hx
  · rw [burgZeroLimit_zero]
    simpa only [Function.comp_def, EReal.coe_one] using
      (continuous_coe_real_ereal.tendsto (1 : ℝ)).comp
        (tendsto_carlierBound_subdifferential_burgEntropy_zero y)
  · rw [burgZeroLimit_of_pos hx]
    exact tendsto_coe_carlierBound_subdifferential_nhdsGT_zero inGamma0_burgEntropy
      ⟨-x⁻¹, neg_inv_mem_subdifferential_burgEntropy hx⟩ y
/-- The small-step Burg limit `burgZeroLimit` is convex (has convex real epigraph). -/
theorem convex_epigraph_burgZeroLimit :
    Convex ℝ {p : ℝ × ℝ | burgZeroLimit p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hx₁ : 0 ≤ x₁ := by_contra fun hlt ↦ EReal.coe_ne_top r₁
    (top_le_iff.mp (by rwa [burgZeroLimit_of_neg (lt_of_not_ge hlt)] at h₁))
  have hx₂ : 0 ≤ x₂ := by_contra fun hlt ↦ EReal.coe_ne_top r₂
    (top_le_iff.mp (by rwa [burgZeroLimit_of_neg (lt_of_not_ge hlt)] at h₂))
  have hr₁ : 0 ≤ r₁ := by
    rcases eq_or_lt_of_le hx₁ with rfl | hpos
    · rw [burgZeroLimit_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at h₁; linarith
    · rw [burgZeroLimit_of_pos hpos, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h₁; exact h₁
  have hr₂ : 0 ≤ r₂ := by
    rcases eq_or_lt_of_le hx₂ with rfl | hpos
    · rw [burgZeroLimit_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at h₂; linarith
    · rw [burgZeroLimit_of_pos hpos, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h₂; exact h₂
  rcases eq_or_lt_of_le (by positivity : 0 ≤ a * x₁ + b * x₂) with hx0 | hx_pos
  · rw [← hx0, burgZeroLimit_zero]
    have h1_le : 1 ≤ a * r₁ + b * r₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab hx0 ⊢; rw [hab, one_mul] at hx0 ⊢
        subst hx0; rw [burgZeroLimit_zero] at h₂; exact_mod_cast h₂
      · have hx₁0 : x₁ = 0 := by nlinarith [mul_nonneg hb hx₂]
        subst hx₁0; rw [burgZeroLimit_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at h₁
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · simp only [zero_mul, add_zero] at hab ⊢; rwa [hab, one_mul]
        · have hx₂0 : x₂ = 0 := by nlinarith
          subst hx₂0; rw [burgZeroLimit_zero, ← EReal.coe_one, EReal.coe_le_coe_iff] at h₂
          nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
    exact_mod_cast h1_le
  · rw [burgZeroLimit_of_pos hx_pos]; exact_mod_cast (by positivity : 0 ≤ a * r₁ + b * r₂)
/-- The small-step Burg limit `burgZeroLimit` is *not* lower semicontinuous. -/
theorem not_lowerSemicontinuous_burgZeroLimit : ¬ LowerSemicontinuous burgZeroLimit := by
  intro hlsc
  have hcl := (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc) (((1 / 2 : ℝ) : EReal))
  have hmem0 : (0 : ℝ) ∈ burgZeroLimit ⁻¹' Set.Iic (((1 / 2 : ℝ) : EReal)) :=
    hcl.mem_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat <| Eventually.of_forall fun n ↦ by
      simp only [mem_preimage, mem_Iic, burgZeroLimit_of_pos (by positivity : 0 < 1 / (n + 1 : ℝ))]
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [mem_preimage, mem_Iic, burgZeroLimit_zero] at hmem0
  have hbad : (1 : ℝ) ≤ 1 / 2 := by exact_mod_cast hmem0
  norm_num at hbad
end BurgEntropy

/-! ### Negative Boltzmann–Shannon Entropy on $\mathbb{R}$ -/

section BoltzmannShannonEntropy
/-- The (negative) Boltzmann–Shannon entropy on $\mathbb{R}$: $+\infty$ for $x < 0$, $0$ at $x = 0$,
and $x \ln x - x$ for $x > 0$. -/
noncomputable def boltzmannShannonEntropy (x : ℝ) : EReal :=
  if x < 0 then ⊤ else if x = 0 then 0 else ((x * Real.log x - x : ℝ) : EReal)
/-- Definitional unfolding of `boltzmannShannonEntropy`. -/
theorem boltzmannShannonEntropy_def (x : ℝ) :
    boltzmannShannonEntropy x =
      if x < 0 then ⊤ else if x = 0 then 0 else ((x * Real.log x - x : ℝ) : EReal) := rfl
/-- Evaluation of `boltzmannShannonEntropy` on $(-\infty, 0)$. -/
@[simp, grind =] theorem boltzmannShannonEntropy_of_neg {x : ℝ} (hx : x < 0) :
    boltzmannShannonEntropy x = ⊤ := by simp [boltzmannShannonEntropy_def, hx]
/-- Evaluation of `boltzmannShannonEntropy` at $0$. -/
@[simp, grind =] theorem boltzmannShannonEntropy_zero : boltzmannShannonEntropy 0 = 0 := by
  simp [boltzmannShannonEntropy_def]
/-- Evaluation of `boltzmannShannonEntropy` on $(0, \infty)$. -/
@[simp, grind =] theorem boltzmannShannonEntropy_of_pos {x : ℝ} (hx : 0 < x) :
    boltzmannShannonEntropy x = ((x * Real.log x - x : ℝ) : EReal) := by
  rw [boltzmannShannonEntropy_def]; split_ifs <;> first | rfl | linarith
/-- Unified evaluation of `boltzmannShannonEntropy` on $[0, \infty)$. -/
theorem boltzmannShannonEntropy_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    boltzmannShannonEntropy x = ((x * Real.log x - x : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact boltzmannShannonEntropy_of_pos hpos

private lemma dom_boltzmannShannonEntropy :
    {z : ℝ | boltzmannShannonEntropy z ≠ ⊤} = Set.Ici 0 := by
  ext z; simp only [Set.mem_ofPred_eq, mem_Ici]
  exact ⟨fun h ↦ by_contra fun hz ↦ h (boltzmannShannonEntropy_of_neg (lt_of_not_ge hz)),
    fun hz ↦ by rw [boltzmannShannonEntropy_of_nonneg hz]; exact EReal.coe_ne_top _⟩

private lemma boltzmannShannonEntropy_ne_bot (z : ℝ) : boltzmannShannonEntropy z ≠ ⊥ := by
  by_cases hz : z < 0
  · rw [boltzmannShannonEntropy_of_neg hz]; exact top_ne_bot
  · rw [boltzmannShannonEntropy_of_nonneg (le_of_not_gt hz)]; exact EReal.coe_ne_bot _

/-- `boltzmannShannonEntropy` belongs to $\Gamma_0(\mathbb{R})$. -/
theorem inGamma0_boltzmannShannonEntropy :
    VariationalAnalysis.InGamma0 boltzmannShannonEntropy := by
  refine ⟨⟨boltzmannShannonEntropy_ne_bot, 0, by simp⟩,
    lsc_of_isClosed_sublevel boltzmannShannonEntropy_ne_bot fun r ↦ ?_, ?_⟩
  · rw [show boltzmannShannonEntropy ⁻¹' Set.Iic (r : EReal) =
        Set.Ici 0 ∩ {x : ℝ | x * Real.log x - x ≤ r} from Set.ext fun x ↦ by
      simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_Ici, Set.mem_ofPred_eq]
      by_cases hx : x < 0
      · rw [boltzmannShannonEntropy_of_neg hx]
        exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.coe_lt_top r)),
          fun ⟨h0, _⟩ ↦ absurd h0 (not_le_of_gt hx)⟩
      · have hx0 : 0 ≤ x := le_of_not_gt hx
        rw [boltzmannShannonEntropy_of_nonneg hx0, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨hx0, h⟩, fun ⟨_, h⟩ ↦ h⟩]
    exact isClosed_Ici.inter
      (isClosed_le (Real.continuous_mul_log.sub continuous_id) continuous_const)
  · rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have hx₁ : 0 ≤ x₁ := by_contra fun hlt ↦ EReal.coe_ne_top r₁
      (top_le_iff.mp (by rwa [boltzmannShannonEntropy_of_neg (lt_of_not_ge hlt)] at h₁))
    have hx₂ : 0 ≤ x₂ := by_contra fun hlt ↦ EReal.coe_ne_top r₂
      (top_le_iff.mp (by rwa [boltzmannShannonEntropy_of_neg (lt_of_not_ge hlt)] at h₂))
    rw [boltzmannShannonEntropy_of_nonneg hx₁, EReal.coe_le_coe_iff] at h₁
    rw [boltzmannShannonEntropy_of_nonneg hx₂, EReal.coe_le_coe_iff] at h₂
    rw [boltzmannShannonEntropy_of_nonneg (by positivity : 0 ≤ a * x₁ + b * x₂),
      EReal.coe_le_coe_iff]
    have hc := Real.convexOn_mul_log.2 hx₁ hx₂ ha hb hab
    simp only [smul_eq_mul] at hc; nlinarith

private lemma log_mem_subdifferential_boltzmannShannonEntropy {p : ℝ} (hp : 0 < p) :
    Real.log p ∈ TauCeti.subdifferential (innerₗ ℝ) boltzmannShannonEntropy p := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨boltzmannShannonEntropy_ne_bot p,
    by rw [boltzmannShannonEntropy_of_pos hp]; exact EReal.coe_ne_top _, fun y ↦ ?_⟩
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [boltzmannShannonEntropy_of_neg hy]; exact le_top
  · rw [boltzmannShannonEntropy_of_pos hp, boltzmannShannonEntropy_zero, innerₗ_real_apply,
      ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith
  · rw [boltzmannShannonEntropy_of_pos hp, boltzmannShannonEntropy_of_pos hy, innerₗ_real_apply,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp hy)
    rw [Real.log_div hp.ne' hy.ne'] at hlog
    have hmul : y * (Real.log p - Real.log y) ≤ y * (p / y - 1) :=
      mul_le_mul_of_nonneg_left hlog hy.le
    have hrhs : y * (p / y - 1) = p - y := by field_simp [hy.ne']
    linarith

/-- Proximal mapping of `boltzmannShannonEntropy` ($\gamma > 0$). -/
theorem proximalOp_boltzmannShannonEntropy {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    VariationalAnalysis.proximalOp boltzmannShannonEntropy ⟨γ, hγ.le⟩ x =
      γ * Real.lambertW ((1 / γ) * Real.exp (x / γ)) := by
  set q : ℝ := γ * Real.lambertW ((1 / γ) * Real.exp (x / γ))
  have hq_pos : 0 < q := mul_pos hγ
    (Real.lambertW_pos (mul_pos (one_div_pos.mpr hγ) (Real.exp_pos _)))
  have hq_eq : 1 * q + γ * Real.log q = x :=
    (Real.lambertW_exp_mul_eq_iff zero_lt_one hγ hq_pos).mpr (by simp [q])
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    inGamma0_boltzmannShannonEntropy.isProperPotential
    inGamma0_boltzmannShannonEntropy.convex_epigraph
    inGamma0_boltzmannShannonEntropy.lowerSemicontinuous (Subtype.mk_lt_mk.mpr hγ)]
  have hcast : ((⟨γ, hγ.le⟩ : ℝ≥0) : ℝ)⁻¹ • (x - q) = Real.log q := by
    change γ⁻¹ * (x - q) = Real.log q; field_simp [hγ.ne']; linarith
  exact hcast ▸ log_mem_subdifferential_boltzmannShannonEntropy hq_pos
/-- Optimality characterization of the Boltzmann–Shannon proximal mapping ($\gamma > 0$):
$p = \mathrm{prox}_{\gamma f}(x) \iff p > 0 \land \gamma \ln p + p = x$. -/
theorem eq_proximalOp_boltzmannShannonEntropy_iff {γ : ℝ} (hγ : 0 < γ) (x p : ℝ) :
    p = VariationalAnalysis.proximalOp boltzmannShannonEntropy ⟨γ, hγ.le⟩ x ↔
      0 < p ∧ γ * Real.log p + p = x := by
  rw [proximalOp_boltzmannShannonEntropy hγ x]
  have harg : 0 < (1 / γ) * Real.exp (x / γ) := mul_pos (one_div_pos.mpr hγ) (Real.exp_pos _)
  refine ⟨?_, fun ⟨hp, heq⟩ ↦ by
    simpa using (Real.lambertW_exp_mul_eq_iff zero_lt_one hγ hp).mp (by linarith : 1 * p + _ = x)⟩
  rintro rfl
  have hp_pos : 0 < γ * Real.lambertW ((1 / γ) * Real.exp (x / γ)) :=
    mul_pos hγ (Real.lambertW_pos harg)
  have heq := (Real.lambertW_exp_mul_eq_iff zero_lt_one hγ hp_pos).mpr (by ring)
  exact ⟨hp_pos, by linarith⟩
/-- Closed-form Carlier bound of $\partial f$ for `boltzmannShannonEntropy` ($\gamma > 0$). -/
theorem carlierBound_subdifferential_boltzmannShannonEntropy {γ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    carlierBound (TauCeti.subdifferential (innerₗ ℝ) boltzmannShannonEntropy) γ x y =
      (x - γ * Real.lambertW ((1 / γ) * Real.exp ((x + γ * y) / γ))) ^ 2 / γ := by
  rw [carlierBound_subdifferential_eq_proximalOp inGamma0_boltzmannShannonEntropy hγ x y,
    smul_eq_mul, proximalOp_boltzmannShannonEntropy hγ (x + γ * y), Real.norm_eq_abs, sq_abs]
/-- Boundary evaluation at $x = 0$ for `boltzmannShannonEntropy` ($\gamma > 0$). -/
theorem carlierBound_subdifferential_boltzmannShannonEntropy_zero {γ : ℝ} (hγ : 0 < γ) (y : ℝ) :
    carlierBound (TauCeti.subdifferential (innerₗ ℝ) boltzmannShannonEntropy) γ 0 y =
      γ * (Real.lambertW ((1 / γ) * Real.exp y)) ^ 2 := by
  rw [carlierBound_subdifferential_boltzmannShannonEntropy hγ 0 y, zero_add,
    mul_div_cancel_left₀ y hγ.ne', zero_sub, neg_sq, mul_pow]
  field_simp [hγ.ne']
/-- Derivative of `Real.lambertW` in reciprocal-exponential form ($z > -e^{-1}$). -/
theorem deriv_lambertW_eq_one_div {z : ℝ} (hz : -Real.exp (-1) < z) :
    deriv Real.lambertW z = 1 / ((1 + Real.lambertW z) * Real.exp (Real.lambertW z)) := by
  have h1 : 1 + Real.lambertW z ≠ 0 := by linarith [Real.lambertW_neg_one_lt hz]
  rw [Real.deriv_lambertW hz, Real.exp_neg]; field_simp [h1, Real.exp_ne_zero]
/-- Asymptotic limit $\lim_{u \to +\infty} \frac{2 u \exp y}{\exp u \cdot (1 + u)} = 0$. -/
theorem tendsto_two_mul_exp_div_exp_mul_one_add_atTop (y : ℝ) :
    Tendsto (fun u : ℝ ↦ 2 * u * Real.exp y / (Real.exp u * (1 + u))) atTop (𝓝 0) := by
  have hu_exp : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine squeeze_zero' ?_ ?_ (by simpa using hu_exp.const_mul (2 * Real.exp y))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu; positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have h1u : 1 ≤ 1 + u := by linarith
    calc 2 * u * Real.exp y / (Real.exp u * (1 + u))
        ≤ 2 * u * Real.exp y / (Real.exp u * 1) := by gcongr
      _ = 2 * Real.exp y * (u * Real.exp (-u)) := by rw [mul_one, Real.exp_neg]; ring
/-- Vanishing boundary small-step limit for the negative Boltzmann–Shannon entropy: for every
$y \in \mathbb{R}$, $\lim_{\gamma \to 0^+} C_{\partial f, \gamma}(0, y) = 0$. -/
theorem tendsto_carlierBound_subdifferential_boltzmannShannonEntropy_zero (y : ℝ) :
    Tendsto (fun γ : ℝ ↦
      carlierBound (TauCeti.subdifferential (innerₗ ℝ) boltzmannShannonEntropy) γ 0 y)
      (𝓝[>] 0) (𝓝 0) := by
  have harg_top : Tendsto (fun γ : ℝ ↦ (1 / γ) * Real.exp y) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero.atTop_mul_const (Real.exp_pos y)
  have hu_div_exp : Tendsto (fun u : ℝ ↦ Real.exp y * (u / Real.exp u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u / Real.exp u) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa using h1.const_mul (Real.exp y)
  refine (hu_div_exp.comp (Real.tendsto_lambertW_atTop.comp harg_top)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  rw [Function.comp_apply, carlierBound_subdifferential_boltzmannShannonEntropy_zero hγ y]
  set z : ℝ := (1 / γ) * Real.exp y; set u : ℝ := Real.lambertW z
  have hz_pos : 0 < z := mul_pos (one_div_pos.mpr hγ) (Real.exp_pos y)
  have hmul : u * Real.exp u = z :=
    Real.lambertW_mul_exp ((neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hz_pos.le)
  have hexp_ne : Real.exp u ≠ 0 := Real.exp_ne_zero u
  dsimp only [z] at hmul
  apply mul_right_cancel₀ hexp_ne
  calc Real.exp y * (u / Real.exp u) * Real.exp u = Real.exp y * u := by field_simp [hexp_ne]
    _ = γ * ((1 / γ) * Real.exp y) * u := by
        rw [show γ * ((1 / γ) * Real.exp y) = Real.exp y by field_simp [hγ.ne']]
    _ = γ * u ^ 2 * Real.exp u := by rw [← hmul]; ring
/-- The small-step ($\gamma \to 0^+$) limit function of the negative Boltzmann–Shannon entropy
Carlier bound: $+\infty$ for $x < 0$ and $0$ for $x \ge 0$. -/
noncomputable def boltzmannShannonZeroLimit (x : ℝ) : EReal :=
  if x < 0 then ⊤ else 0
/-- Definitional unfolding of `boltzmannShannonZeroLimit`. -/
theorem boltzmannShannonZeroLimit_def (x : ℝ) :
    boltzmannShannonZeroLimit x = if x < 0 then ⊤ else 0 := rfl
/-- Evaluation of `boltzmannShannonZeroLimit` on $(-\infty, 0)$. -/
@[simp, grind =] theorem boltzmannShannonZeroLimit_of_neg {x : ℝ} (hx : x < 0) :
    boltzmannShannonZeroLimit x = ⊤ := by simp [boltzmannShannonZeroLimit_def, hx]
/-- Evaluation of `boltzmannShannonZeroLimit` on $[0, \infty)$. -/
@[simp, grind =] theorem boltzmannShannonZeroLimit_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    boltzmannShannonZeroLimit x = 0 := by
  rw [boltzmannShannonZeroLimit_def]; split_ifs <;> first | rfl | linarith
/-- `boltzmannShannonZeroLimit` coincides with $\iota_{[0, \infty)}$. -/
theorem boltzmannShannonZeroLimit_eq_indicatorEReal (x : ℝ) :
    boltzmannShannonZeroLimit x = MonotoneOperator.indicatorEReal (Set.Ici 0) x := by
  by_cases hx : x < 0
  · rw [boltzmannShannonZeroLimit_of_neg hx,
      MonotoneOperator.indicatorEReal_of_notMem (by simpa using hx)]
  · have hx0 : 0 ≤ x := le_of_not_gt hx
    rw [boltzmannShannonZeroLimit_of_nonneg hx0, MonotoneOperator.indicatorEReal_of_mem hx0]
/-- Full small-step ($\gamma \to 0^+$) limit of $C_{\partial f, \gamma}(x, y)$ for the negative
Boltzmann–Shannon entropy across all $x, y \in \mathbb{R}$. -/
theorem tendsto_coe_carlierBound_subdifferential_boltzmannShannonEntropy (x y : ℝ) :
    Tendsto (fun γ : ℝ ↦
      (carlierBound (TauCeti.subdifferential (innerₗ ℝ) boltzmannShannonEntropy) γ x y : EReal))
      (𝓝[>] 0) (𝓝 (boltzmannShannonZeroLimit x)) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [boltzmannShannonZeroLimit_of_neg hx]
    refine tendsto_coe_carlierBound_subdifferential_nhdsGT_zero_top_of_notMem_closure_dom
      inGamma0_boltzmannShannonEntropy ?_ y
    rw [dom_boltzmannShannonEntropy, isClosed_Ici.closure_eq, mem_Ici, not_le]; exact hx
  · rw [boltzmannShannonZeroLimit_of_nonneg le_rfl]
    simpa only [Function.comp_def, EReal.coe_zero] using
      (continuous_coe_real_ereal.tendsto (0 : ℝ)).comp
        (tendsto_carlierBound_subdifferential_boltzmannShannonEntropy_zero y)
  · rw [boltzmannShannonZeroLimit_of_nonneg hx.le]
    exact tendsto_coe_carlierBound_subdifferential_nhdsGT_zero inGamma0_boltzmannShannonEntropy
      ⟨Real.log x, log_mem_subdifferential_boltzmannShannonEntropy hx⟩ y
/-- Boundary asymptotic contrast at $x = 0$: `burgEntropy` and `boltzmannShannonEntropy` share the
closed effective domain $[0, \infty)$ with $0 \notin \mathrm{dom}\,\partial f$, yet for every
$y \in \mathbb{R}$ their small-step Carlier-bound limits at $x = 0$ differ ($1$ vs $0$). -/
theorem boundary_zero_limit_burg_vs_boltzmannShannon (y : ℝ) :
    closure {z : ℝ | burgEntropy z ≠ ⊤} = Set.Ici 0 ∧
      closure {z : ℝ | boltzmannShannonEntropy z ≠ ⊤} = Set.Ici 0 ∧
      (0 : ℝ) ∉ MonotoneOperator.effectiveDomain
        (TauCeti.subdifferential (innerₗ ℝ) burgEntropy) ∧
      (0 : ℝ) ∉ MonotoneOperator.effectiveDomain
        (TauCeti.subdifferential (innerₗ ℝ) boltzmannShannonEntropy) ∧
      Tendsto (fun γ : ℝ ↦ carlierBound (TauCeti.subdifferential (innerₗ ℝ) burgEntropy) γ 0 y)
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun γ : ℝ ↦
        carlierBound (TauCeti.subdifferential (innerₗ ℝ) boltzmannShannonEntropy) γ 0 y)
        (𝓝[>] 0) (𝓝 0) := by
  have hdom_burg : {z : ℝ | burgEntropy z ≠ ⊤} = Set.Ioi 0 := by
    ext z; simp only [Set.mem_ofPred_eq, mem_Ioi]
    exact ⟨fun h ↦ by_contra fun hz ↦ h (burgEntropy_of_nonpos (le_of_not_gt hz)),
      fun hz ↦ by rw [burgEntropy_of_pos hz]; exact EReal.coe_ne_top _⟩
  refine ⟨by rw [hdom_burg, closure_Ioi],
    by rw [dom_boltzmannShannonEntropy, isClosed_Ici.closure_eq], ?_, ?_,
    tendsto_carlierBound_subdifferential_burgEntropy_zero y,
    tendsto_carlierBound_subdifferential_boltzmannShannonEntropy_zero y⟩
  · rintro ⟨v, hv⟩
    exact TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hv (burgEntropy_of_nonpos le_rfl)
  · rintro ⟨v, hv⟩; rw [TauCeti.mem_subdifferential_iff] at hv
    have hineq := hv.2.2 (Real.exp v)
    rw [boltzmannShannonEntropy_zero, boltzmannShannonEntropy_of_pos (Real.exp_pos v),
      innerₗ_real_apply, sub_zero, zero_add, EReal.coe_le_coe_iff, Real.log_exp v] at hineq
    linarith [Real.exp_pos v]
end BoltzmannShannonEntropy
end Papers.arxiv_2206_14872
