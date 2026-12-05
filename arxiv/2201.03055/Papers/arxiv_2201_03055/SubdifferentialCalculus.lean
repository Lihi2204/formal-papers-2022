module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Grover, Sushil Singla,
   "Subdifferential set of the joint numerical radius of a tuple of matrices", arXiv:2201.03055v2,
   https://arxiv.org/abs/2201.03055, DOI: https://doi.org/10.1080/03081087.2022.2119194.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Papers.arxiv_2201_03055.Basic
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Subdifferential Calculus for Matrix and Hilbert-Space Convex Functions

Foundational subdifferential calculus tools for Grover and Singla, *Subdifferential set of the
joint numerical radius of a tuple of matrices* (`arXiv:2201.03055v2`,
`Subdifferential_of_the_joint_numerical_radius.tex`):

1. **Affine-composition chain rule (Proposition 2.1)**: exact formula
   `∂(g ∘ (T₁ + B))(A) = T₁* (∂g(T₁ A + B))` on finite-dimensional real inner product spaces and
   complex matrix spaces endowed with the Frobenius inner product
   (`Papers.arxiv_2201_03055.matrixAdjoint`).
2. **Compact upper-semicontinuous Danskin subdifferential theorem (Proposition 2.2)**: exact
   convex-hull characterization `∂(sup_{j ∈ J} f_j)(A) = conv(⋃_{j ∈ J(A)} ∂f_j(A))` for a
   family of globally convex real-valued functions indexed by a nonempty compact topological space
   `J` with `j ↦ f_j(A)` upper semicontinuous on `J`, together with its continuous-index and
   complex-matrix specializations.
3. **Right directional derivative max-formula (eq. (1.1))**: convergence of
   `(f(A + t • B) - f(A)) / t` as `t → 0⁺` to `max {⟪C, B⟫_ℝ | C ∈ ∂f(A)}`, specialized to
   `Re trace(Cᴴ * B)` on complex matrices.
4. **Complex modulus subdifferential**: exact singleton subdifferential `{z / ‖z‖}` of `w ↦ ‖w‖`
   on `ℂ` away from the origin.

## Main declarations

* `Papers.arxiv_2201_03055.subdifferential_innerₗ_comp_affine_eq`,
  `Papers.arxiv_2201_03055.matrixAdjoint`,
  `Papers.arxiv_2201_03055.matrixAdjoint_inner_left`,
  `Papers.arxiv_2201_03055.matrixAdjoint_inner_right`,
  `Papers.arxiv_2201_03055.subdifferential_matrix_comp_affine_eq`.
* `Papers.arxiv_2201_03055.subdifferential_innerₗ_sup_compact_usc_eq_convexHull`,
  `Papers.arxiv_2201_03055.subdifferential_innerₗ_sup_compact_continuous_eq_convexHull`,
  `Papers.arxiv_2201_03055.subdifferential_matrix_sup_compact_usc_eq_convexHull`.
* `Papers.arxiv_2201_03055.tendsto_rightSlope_innerₗ_eq_sSup_subdifferential`,
  `Papers.arxiv_2201_03055.tendsto_rightSlope_matrix_eq_sSup_subdifferential`.
* `Papers.arxiv_2201_03055.subdifferential_innerₗ_norm_complex_of_ne_zero`.

## Source correspondence

Formalizes the preliminary subdifferential calculus of
`Subdifferential_of_the_joint_numerical_radius.tex`,
Section 1 (eq. (1.1), `\label{chap5:7898}`) and Section 2 (Proposition 2.1 `\label{chainrule}`,
Proposition 2.2 `\label{maxsubdifferential}`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Pointwise

namespace Papers.arxiv_2201_03055

/-! ### Private epigraph, translation, and upper-semicontinuous envelope helpers -/

section PrivateHelpers

private lemma convex_epigraph_coe {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
  classical
  simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := f)).1 hf

private lemma nonempty_subdifferential_innerₗ_coe {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : H) :
    (TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x).Nonempty := by
  obtain ⟨⟨ℓ, hℓ, -⟩, -⟩ :=
    TauCeti.isGreatest_eval_subdifferential_coe hf
      hf.locallyLipschitz.continuous.continuousAt (0 : H)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, ?_⟩
  rw [← TauCeti.mem_subdifferential_topDualPairing_toDual_iff,
    (InnerProductSpace.toDual ℝ H).apply_symm_apply]
  exact hℓ

private lemma subdifferential_innerₗ_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x₀ : H) :
    TauCeti.subdifferential (innerₗ H) (fun _ : H ↦ (0 : EReal)) x₀ = {0} := by
  ext u
  rw [show (fun _ : H ↦ (0 : EReal)) = fun _ : H ↦ ((0 : ℝ) : EReal) from rfl,
    TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hu y ↦ by simp [hu]⟩
  have h1 := h (x₀ + u)
  rw [add_sub_cancel_left, zero_add, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h1
  exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg u]) (norm_nonneg u))

private lemma subdifferential_innerₗ_comp_add_right {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (g : H → ℝ) (B x₀ : H) :
    TauCeti.subdifferential (innerₗ H) (fun y ↦ (g (y + B) : EReal)) x₀ =
      TauCeti.subdifferential (innerₗ H) (fun y ↦ (g y : EReal)) (x₀ + B) := by
  ext u
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hy := h (y - B)
    rwa [sub_add_cancel, sub_sub, add_comm B x₀] at hy
  · have hy := h (y + B)
    rwa [add_sub_add_right_eq_sub] at hy

private lemma neBot_inf_comap_of_clusterPt {ι α : Type*} [TopologicalSpace α] {l : Filter ι}
    {f : ι → α} {a : α} (h : ClusterPt a (Filter.map f l)) :
    (l ⊓ Filter.comap f (𝓝 a)).NeBot := by
  have : (𝓝 a ⊓ Filter.map f l).NeBot := h
  refine Filter.inf_neBot_iff.2 fun {U} hU {V} hV ↦ ?_
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 hV
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdisj : U ⊆ f ⁻¹' Wᶜ := fun x hx hfx ↦ by
    have hmem : x ∈ U ∩ V := ⟨hx, hWV hfx⟩; rwa [hemp] at hmem
  have hWc : Wᶜ ∈ Filter.map f l := Filter.mem_map.2 (Filter.mem_of_superset hU hdisj)
  exact Filter.empty_notMem (𝓝 a ⊓ Filter.map f l)
    (by simpa [Set.inter_compl_self] using Filter.inter_mem_inf hW hWc)

private lemma exists_strict_sep_margin_of_notMem_compact_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Set H} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {g : H} (hg : g ∉ K) :
    ∃ v : H, ∃ ε > 0, ∀ u ∈ K, ⟪u, v⟫_ℝ ≤ ⟪g, v⟫_ℝ - ε := by
  obtain ⟨y₀, hy₀K, hmin⟩ := hK_comp.exists_isMinOn hK_ne
    ((continuous_const.sub continuous_id).norm.pow 2).continuousOn
  have hv_pos : 0 < ‖g - y₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hg (h ▸ hy₀K)))
  refine ⟨g - y₀, ‖g - y₀‖ ^ 2, hv_pos, fun u huK ↦ ?_⟩
  have hproj : ⟪g - y₀, u - y₀⟫_ℝ ≤ 0 := by
    by_contra hpos; push Not at hpos
    set t := min (1 : ℝ) (⟪g - y₀, u - y₀⟫_ℝ / (‖u - y₀‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
    have hle : ‖g - y₀‖ ^ 2 ≤ ‖g - ((1 - t) • y₀ + t • u)‖ ^ 2 :=
      hmin (hK_conv hy₀K huK (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (by ring))
    rw [show g - ((1 - t) • y₀ + t • u) = (g - y₀) - t • (u - y₀) by module,
      norm_sub_sq_real (g - y₀) (t • (u - y₀)), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow] at hle
    have htb : t * (‖u - y₀‖ ^ 2 + 1) ≤ ⟪g - y₀, u - y₀⟫_ℝ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [sq_nonneg ‖u - y₀‖]
  have hid : ⟪g, g - y₀⟫_ℝ - ⟪u, g - y₀⟫_ℝ = ‖g - y₀‖ ^ 2 - ⟪g - y₀, u - y₀⟫_ℝ := by
    rw [← inner_sub_left, show g - u = (g - y₀) - (u - y₀) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm (u - y₀) (g - y₀)]
  linarith

private lemma le_supEnvelope_usc {α H : Type*} [TopologicalSpace α] {J : Set α}
    (hJ_comp : IsCompact J) {f : α → H → ℝ} {x : H}
    (husc : UpperSemicontinuousOn (fun j ↦ f j x) J) {j : α} (hj : j ∈ J) :
    f j x ≤ Optimization.supEnvelope J f x :=
  le_csSup (LowerSemicontinuousOn.bddBelow_of_isCompact (β := ℝᵒᵈ) hJ_comp husc) ⟨j, hj, rfl⟩

private lemma supEnvelope_le_iff_usc {α H : Type*} [TopologicalSpace α] {J : Set α}
    (hJ_ne : J.Nonempty) (hJ_comp : IsCompact J) {f : α → H → ℝ} {x : H}
    (husc : UpperSemicontinuousOn (fun j ↦ f j x) J) {b : ℝ} :
    Optimization.supEnvelope J f x ≤ b ↔ ∀ j ∈ J, f j x ≤ b := by
  refine ⟨fun h j hj ↦ (le_supEnvelope_usc hJ_comp husc hj).trans h,
    fun h ↦ csSup_le (hJ_ne.image _) ?_⟩
  rintro _ ⟨k, hk, rfl⟩; exact h k hk

private lemma nonempty_activeSupSet_usc {α H : Type*} [TopologicalSpace α] {J : Set α}
    (hJ_ne : J.Nonempty) (hJ_comp : IsCompact J) {f : α → H → ℝ} {x : H}
    (husc : UpperSemicontinuousOn (fun j ↦ f j x) J) :
    (Optimization.activeSupSet J f x).Nonempty := by
  obtain ⟨j, hjJ, hmax⟩ := LowerSemicontinuousOn.exists_isMinOn (β := ℝᵒᵈ) hJ_ne hJ_comp husc
  exact ⟨j, hjJ, le_antisymm (le_supEnvelope_usc hJ_comp husc hjJ)
    ((supEnvelope_le_iff_usc hJ_ne hJ_comp husc).2 fun _ hk ↦ hmax hk)⟩

private lemma isCompact_activeSupSet_usc {α H : Type*} [TopologicalSpace α] {J : Set α}
    (hJ_comp : IsCompact J) {f : α → H → ℝ} {x : H}
    (husc : UpperSemicontinuousOn (fun j ↦ f j x) J) :
    IsCompact (Optimization.activeSupSet J f x) := by
  have heq : Optimization.activeSupSet J f x =
      J ∩ (fun j ↦ f j x) ⁻¹' Set.Ici (Optimization.supEnvelope J f x) := by
    ext j
    simp only [Optimization.mem_activeSupSet_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun ⟨hj, h⟩ ↦ ⟨hj, h.ge⟩,
      fun ⟨hj, h⟩ ↦ ⟨hj, le_antisymm (le_supEnvelope_usc hJ_comp husc hj) h⟩⟩
  rw [heq]
  exact husc.isCompact_inter_preimage_Ici hJ_comp (Optimization.supEnvelope J f x)

private lemma continuous_supEnvelope_usc {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : Set α}
    (hJ_ne : J.Nonempty) (hJ_comp : IsCompact J) {f : α → E → ℝ}
    (hconv : ∀ j ∈ J, ConvexOn ℝ Set.univ (f j))
    (husc : ∀ x : E, UpperSemicontinuousOn (fun j ↦ f j x) J) :
    Continuous (Optimization.supEnvelope J f) := by
  have hconv_env : ConvexOn ℝ Set.univ (Optimization.supEnvelope J f) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [supEnvelope_le_iff_usc hJ_ne hJ_comp (husc _)]
    intro j hj
    have h1 := (hconv j hj).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    nlinarith [le_supEnvelope_usc hJ_comp (husc x) hj, le_supEnvelope_usc hJ_comp (husc y) hj]
  exact hconv_env.locallyLipschitz.continuous

private lemma norm_le_two_div_of_active_subgrad_usc {α H : Type*} [TopologicalSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : Set α} (hJ_comp : IsCompact J)
    {f : α → H → ℝ} (husc : ∀ x : H, UpperSemicontinuousOn (fun j ↦ f j x) J) {x₀ : H} {r : ℝ}
    (hr : 0 < r)
    (hosc : ∀ y ∈ Metric.closedBall x₀ (2 * r),
      |Optimization.supEnvelope J f y - Optimization.supEnvelope J f x₀| ≤ 1)
    {x : H} (hx : x ∈ Metric.closedBall x₀ r) {j : α} (hj : j ∈ Optimization.activeSupSet J f x)
    {g : H} (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f j z : EReal)) x) :
    ‖g‖ ≤ 2 / r := by
  by_cases hg0 : g = 0
  · rw [hg0, norm_zero]; positivity
  · have hgn_pos : 0 < ‖g‖ := norm_pos_iff.2 hg0
    set y : H := x + (r / ‖g‖) • g
    have hyx : dist y x = r := by
      rw [dist_eq_norm, show y - x = (r / ‖g‖) • g by simp [y], norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le hgn_pos.le), div_mul_cancel₀ _ hgn_pos.ne']
    have hx2 : x ∈ Metric.closedBall x₀ (2 * r) := by rw [Metric.mem_closedBall] at hx ⊢; linarith
    have hy2 : y ∈ Metric.closedBall x₀ (2 * r) := by
      rw [Metric.mem_closedBall] at hx ⊢; linarith [dist_triangle y x x₀]
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f j)).1 hg y
    rw [show y - x = (r / ‖g‖) • g by simp [y], innerₗ_apply_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hj.2] at hsub
    have hinner : r / ‖g‖ * ‖g‖ ^ 2 = r * ‖g‖ := by field_simp [hgn_pos.ne']
    have hle_env : f j y ≤ Optimization.supEnvelope J f y :=
      le_supEnvelope_usc hJ_comp (husc y) hj.1
    have hox := abs_le.1 (hosc x hx2); have hoy := abs_le.1 (hosc y hy2)
    rw [le_div_iff₀ hr, mul_comm]; linarith

private lemma isClosed_biUnion_active_subdifferential_usc {α H : Type*} [TopologicalSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : Set α} (hJ_comp : IsCompact J)
    {f : α → H → ℝ} (husc : ∀ x : H, UpperSemicontinuousOn (fun j ↦ f j x) J) (x₀ : H) :
    IsClosed (⋃ j ∈ Optimization.activeSupSet J f x₀,
      TauCeti.subdifferential (innerₗ H) (fun x ↦ (f j x : EReal)) x₀) := by
  classical
  set A := Optimization.activeSupSet J f x₀
  set U := ⋃ j ∈ A, TauCeti.subdifferential (innerₗ H) (fun x ↦ (f j x : EReal)) x₀
  rw [← closure_subset_iff_isClosed]; intro g hg
  have hF_ne : (𝓝 g ⊓ 𝓟 U).NeBot := mem_closure_iff_clusterPt.1 hg
  let 𝓕' : Filter U := Filter.comap Subtype.val (𝓝 g ⊓ 𝓟 U)
  have hF'_ne : 𝓕'.NeBot := Filter.comap_neBot_iff.2 fun {t} ht ↦ by
    obtain ⟨w, hwt, hwU⟩ := hF_ne.nonempty_of_mem
      (Filter.inter_mem ht (Filter.mem_inf_of_right (Filter.mem_principal_self U)))
    exact ⟨⟨w, hwU⟩, hwt⟩
  have hsel_ex : ∀ u : U, ∃ j ∈ A,
      u.1 ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f j x : EReal)) x₀ := fun u ↦
    let ⟨j, hj, hsub⟩ := Set.mem_iUnion₂.1 u.2; ⟨j, hj, hsub⟩
  choose sel hselA hselSub using hsel_ex
  have hact_comp : IsCompact A := isCompact_activeSupSet_usc hJ_comp (husc x₀)
  obtain ⟨pstar, hpstarA, hcl⟩ := hact_comp (f := Filter.map sel 𝓕')
    (Filter.tendsto_principal.2 (Filter.Eventually.of_forall hselA))
  let 𝓖 : Filter U := 𝓕' ⊓ Filter.comap sel (𝓝 pstar)
  have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_clusterPt hcl
  have htend_val : Tendsto (fun u : U ↦ u.1) 𝓖 (𝓝 g) :=
    (Filter.tendsto_comap.mono_right inf_le_left).mono_left inf_le_left
  have htend_selJ : Tendsto sel 𝓖 (𝓝[J] pstar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sel
      (Filter.tendsto_comap.mono_left inf_le_right)
      (Filter.Eventually.of_forall fun u ↦ (hselA u).1)
  refine Set.mem_iUnion₂.2 ⟨pstar, hpstarA, (TauCeti.mem_subdifferential_coe_iff (innerₗ H) _).2
    fun y ↦ ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  have hev_b : ∀ᶠ u : U in 𝓖, f (sel u) y < b :=
    htend_selJ.eventually (husc y pstar hpstarA.1 b hb)
  have hev_le : ∀ᶠ u : U in 𝓖, f pstar x₀ + ⟪y - x₀, u.1⟫_ℝ ≤ b := by
    refine hev_b.mono fun u hu ↦ ?_
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f (sel u))).1 (hselSub u) y
    simp only [innerₗ_apply_apply, (hselA u).2, ← hpstarA.2] at hsub
    exact hsub.trans hu.le
  simpa only [innerₗ_apply_apply] using le_of_tendsto
    (tendsto_const_nhds.add (tendsto_const_nhds.inner htend_val)) hev_le

private def matrixToEuclidean (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin p × Fin q) where
  toFun A := WithLp.toLp 2 (fun ij : Fin p × Fin q ↦ A ij.1 ij.2)
  invFun v i j := v.ofLp (i, j)
  left_inv A := by ext i j; rfl
  right_inv v := by ext ij; rfl
  map_add' A B := by ext ij; rfl
  map_smul' c A := by ext ij; rfl

private lemma matrixToEuclidean_inner (p q : ℕ) (A B : Matrix (Fin p) (Fin q) ℂ) :
    ⟪matrixToEuclidean p q A, matrixToEuclidean p q B⟫_ℂ = ⟪A, B⟫_ℂ := by
  rw [PiLp.inner_apply, Matrix.frobenius_inner_eq_sum_conj_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply', mul_comm]
  rfl

private lemma complex_real_inner_eq_re (u v : ℂ) : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  simp [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]

private lemma matrixToEuclidean_real_inner (p q : ℕ) (A B : Matrix (Fin p) (Fin q) ℂ) :
    ⟪matrixToEuclidean p q A, matrixToEuclidean p q B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_inner_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

private lemma real_inner_matrix_eq_re_trace_conjTranspose_mul {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) ℂ) :
    ⟪A, B⟫_ℝ = ((Aᴴ * B).trace).re := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp [Matrix.frobenius_inner_def, real_inner_eq_re_inner]

private lemma mem_subdifferential_matrix_iff {p q : ℕ} (f : Matrix (Fin p) (Fin q) ℂ → ℝ)
    (A C : Matrix (Fin p) (Fin q) ℂ) :
    C ∈ matrixSubdifferential f A ↔
      matrixToEuclidean p q C ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℂ (Fin p × Fin q)))
          (fun u ↦ (f ((matrixToEuclidean p q).symm u) : EReal)) (matrixToEuclidean p q A) := by
  rw [mem_matrixSubdifferential_iff, TauCeti.mem_subdifferential_coe_iff]
  refine ⟨fun h u ↦ ?_, fun h B ↦ ?_⟩
  · have hB := h ((matrixToEuclidean p q).symm u)
    rw [innerₗ_apply_apply, ← (matrixToEuclidean p q).apply_symm_apply u, ← map_sub,
      matrixToEuclidean_real_inner, real_inner_matrix_eq_re_trace_conjTranspose_mul]
    exact hB
  · have hu := h (matrixToEuclidean p q B)
    simpa only [LinearEquiv.symm_apply_apply, innerₗ_apply_apply, ← map_sub,
      matrixToEuclidean_real_inner, real_inner_matrix_eq_re_trace_conjTranspose_mul] using hu

end PrivateHelpers

/-! ### Affine-composition subdifferential chain rule -/

section AffineChainRule

/-- **Affine-composition subdifferential chain rule** on finite-dimensional real inner product
spaces: for `T₁ : H₁ →L[ℝ] H₂`, `B : H₂`, `g : H₂ → ℝ` convex on `Set.univ`, and `A : H₁`,
`∂(g ∘ (T₁ + B))(A) = T₁* (∂g(T₁ A + B))`. -/
theorem subdifferential_innerₗ_comp_affine_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (T₁ : H₁ →L[ℝ] H₂) (B : H₂) {g : H₂ → ℝ} (hg : ConvexOn ℝ Set.univ g) (A : H₁) :
    TauCeti.subdifferential (innerₗ H₁) (fun x ↦ (g (T₁ x + B) : EReal)) A =
      ContinuousLinearMap.adjoint T₁ ''
        TauCeti.subdifferential (innerₗ H₂) (fun y ↦ (g y : EReal)) (T₁ A + B) := by
  have hg_shift : ConvexOn ℝ Set.univ (fun y ↦ g (y + B)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hcomb : a • x + b • y + B = a • (x + B) + b • (y + B) := by
      calc a • x + b • y + B = a • x + b • y + (a + b) • B := by rw [hab, one_smul]
        _ = a • (x + B) + b • (y + B) := by rw [add_smul, smul_add, smul_add]; abel
    rw [hcomb]
    exact hg.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hzero_conv : Convex ℝ {p : H₁ × ℝ | (0 : EReal) ≤ p.2} := by
    intro p hp q hq a b ha hb _
    simp only [Set.mem_ofPred_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    nlinarith
  have hcont : ContinuousAt (fun w ↦ g (w + B)) (T₁ A) :=
    hg_shift.locallyLipschitz.continuous.continuousAt
  have hqual : ∃ x₀ : H₁, (0 : EReal) ≠ ⊤ ∧ (g (T₁ x₀ + B) : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (T₁ x₀), (g (w + B) : EReal) ≤ M :=
    ⟨A, EReal.zero_ne_top, EReal.coe_ne_top _, g (T₁ A + B) + 1,
      (hcont.eventually (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun _ hw ↦
        EReal.coe_le_coe_iff.2 hw.le⟩
  have hmr := TauCeti.subdifferential_innerₗ_add_comp_eq
    (f := fun _ : H₁ ↦ (0 : EReal)) (g := fun y : H₂ ↦ (g (y + B) : EReal)) T₁ hzero_conv
    (convex_epigraph_coe hg_shift) (fun _ ↦ EReal.zero_ne_bot)
    (fun _ ↦ EReal.coe_ne_bot _) hqual A
  have hsum : (fun z : H₁ ↦ (0 : EReal) + (g (T₁ z + B) : EReal)) =
      fun z : H₁ ↦ (g (T₁ z + B) : EReal) := funext fun _ ↦ zero_add _
  rw [hsum, subdifferential_innerₗ_zero, subdifferential_innerₗ_comp_add_right] at hmr
  simpa using hmr

/-- Hilbert-space adjoint `T₁* : Matrix (Fin r) (Fin s) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ` of a
`ℂ`-linear map `T₁ : Matrix (Fin p) (Fin q) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin s) ℂ` with respect to the
Frobenius inner product `⟪A, B⟫_ℂ = (Aᴴ * B).trace`. -/
def matrixAdjoint {p q r s : ℕ}
    (T₁ : Matrix (Fin p) (Fin q) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin s) ℂ) :
    Matrix (Fin r) (Fin s) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ :=
  (matrixToEuclidean p q).symm.toLinearMap ∘ₗ
    LinearMap.adjoint ((matrixToEuclidean r s).toLinearMap ∘ₗ T₁ ∘ₗ
      (matrixToEuclidean p q).symm.toLinearMap) ∘ₗ
    (matrixToEuclidean r s).toLinearMap

/-- Left inner-product characterization `((matrixAdjoint T₁ Y)ᴴ * X).trace = (Yᴴ * T₁ X).trace`
of the matrix adjoint. -/
theorem matrixAdjoint_inner_left {p q r s : ℕ}
    (T₁ : Matrix (Fin p) (Fin q) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin s) ℂ)
    (X : Matrix (Fin p) (Fin q) ℂ) (Y : Matrix (Fin r) (Fin s) ℂ) :
    ((matrixAdjoint T₁ Y)ᴴ * X).trace = (Yᴴ * T₁ X).trace := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    ← matrixToEuclidean_inner, ← matrixToEuclidean_inner]
  simp only [matrixAdjoint, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, LinearMap.adjoint_inner_left]

/-- Right inner-product characterization `(Xᴴ * matrixAdjoint T₁ Y).trace = ((T₁ X)ᴴ * Y).trace`
of the matrix adjoint. -/
theorem matrixAdjoint_inner_right {p q r s : ℕ}
    (T₁ : Matrix (Fin p) (Fin q) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin s) ℂ)
    (X : Matrix (Fin p) (Fin q) ℂ) (Y : Matrix (Fin r) (Fin s) ℂ) :
    (Xᴴ * matrixAdjoint T₁ Y).trace = ((T₁ X)ᴴ * Y).trace := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    ← matrixToEuclidean_inner, ← matrixToEuclidean_inner]
  simp only [matrixAdjoint, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, LinearMap.adjoint_inner_right]

/-- **Complex-matrix affine-composition subdifferential chain rule**: for a `ℂ`-linear map
`T₁ : Matrix (Fin p) (Fin q) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin s) ℂ`, `B : Matrix (Fin r) (Fin s) ℂ`,
and convex `g : Matrix (Fin r) (Fin s) ℂ → ℝ`, `∂(g ∘ (T₁ + B))(A) = T₁* (∂g(T₁ A + B))` with
respect to the Frobenius inner product. -/
theorem subdifferential_matrix_comp_affine_eq {p q r s : ℕ}
    (T₁ : Matrix (Fin p) (Fin q) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin s) ℂ)
    (B : Matrix (Fin r) (Fin s) ℂ) {g : Matrix (Fin r) (Fin s) ℂ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (A : Matrix (Fin p) (Fin q) ℂ) :
    matrixSubdifferential (fun x ↦ g (T₁ x + B)) A =
      matrixAdjoint T₁ '' matrixSubdifferential g (T₁ A + B) := by
  let e₁ := matrixToEuclidean p q
  let e₂ := matrixToEuclidean r s
  let T₁E : EuclideanSpace ℂ (Fin p × Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin s) :=
    e₂.toLinearMap ∘ₗ T₁ ∘ₗ e₁.symm.toLinearMap
  let T₁ℝ : EuclideanSpace ℂ (Fin p × Fin q) →L[ℝ] EuclideanSpace ℂ (Fin r × Fin s) :=
    (T₁E.restrictScalars ℝ).toContinuousLinearMap
  let gE : EuclideanSpace ℂ (Fin r × Fin s) → ℝ := fun u ↦ g (e₂.symm u)
  have hgE : ConvexOn ℝ Set.univ gE :=
    hg.comp_linearMap ((e₂.symm.restrictScalars ℝ).toLinearMap)
  have hchain := subdifferential_innerₗ_comp_affine_eq T₁ℝ (e₂ B) hgE (e₁ A)
  have hT₁_apply (u : EuclideanSpace ℂ (Fin p × Fin q)) :
      T₁ℝ u + e₂ B = e₂ (T₁ (e₁.symm u) + B) := by
    simp [T₁ℝ, T₁E, map_add]
  have hadj_apply (v : EuclideanSpace ℂ (Fin r × Fin s)) :
      ContinuousLinearMap.adjoint T₁ℝ v = e₁ (matrixAdjoint T₁ (e₂.symm v)) := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hT₁u : T₁ℝ u = matrixToEuclidean r s (T₁ ((matrixToEuclidean p q).symm u)) := by
      simp [T₁ℝ, T₁E, e₁, e₂]
    dsimp only [e₁, e₂]
    rw [hT₁u, ← (matrixToEuclidean r s).apply_symm_apply v,
      ← (matrixToEuclidean p q).apply_symm_apply u, matrixToEuclidean_real_inner,
      matrixToEuclidean_real_inner, real_inner_matrix_eq_re_trace_conjTranspose_mul,
      real_inner_matrix_eq_re_trace_conjTranspose_mul, matrixAdjoint_inner_right,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  ext C
  rw [mem_subdifferential_matrix_iff]
  have hrew : (fun u ↦ (g (T₁ ((matrixToEuclidean p q).symm u) + B) : EReal)) =
      fun u ↦ (gE (T₁ℝ u + e₂ B) : EReal) := by
    ext u; simp [gE, hT₁_apply, e₁]
  rw [hrew, hchain]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨v, hv, hvc⟩
    refine ⟨e₂.symm v, (mem_subdifferential_matrix_iff g (T₁ A + B) (e₂.symm v)).2 ?_, ?_⟩
    · simpa [gE, e₂, hT₁_apply (e₁ A)] using hv
    · apply e₁.injective
      rw [← hadj_apply, hvc]
  · rintro ⟨D, hD, rfl⟩
    refine ⟨e₂ D, ?_, (hadj_apply (e₂ D)).trans (by simp [e₁, e₂])⟩
    have hD' := (mem_subdifferential_matrix_iff g (T₁ A + B) D).1 hD
    simpa [gE, e₂, hT₁_apply (e₁ A)] using hD'

end AffineChainRule

/-! ### Compact upper-semicontinuous Danskin subdifferential theorem -/

section CompactUpperSemicontinuousDanskin

/-- **Compact upper-semicontinuous Danskin subdifferential theorem** on finite-dimensional real
inner product spaces: for a nonempty compact index set `J`, globally convex functions
`f_j : H → ℝ` (`j ∈ J`) such that `j ↦ f_j(x)` is upper semicontinuous on `J` for each `x : H`,
`∂(sup_{j ∈ J} f_j)(A) = conv(⋃_{j ∈ J(A)} ∂f_j(A))`. -/
theorem subdifferential_innerₗ_sup_compact_usc_eq_convexHull {α H : Type*} [TopologicalSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {J : Set α} (hJ_ne : J.Nonempty) (hJ_comp : IsCompact J) {f : α → H → ℝ}
    (hconv : ∀ j ∈ J, ConvexOn ℝ Set.univ (f j))
    (husc : ∀ A : H, UpperSemicontinuousOn (fun j ↦ f j A) J) (A : H) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ (Optimization.supEnvelope J f x : EReal)) A =
      convexHull ℝ (⋃ j ∈ Optimization.activeSupSet J f A,
        TauCeti.subdifferential (innerₗ H) (fun x ↦ (f j x : EReal)) A) := by
  classical
  set f_env := Optimization.supEnvelope J f
  set U := ⋃ j ∈ Optimization.activeSupSet J f A,
    TauCeti.subdifferential (innerₗ H) (fun x ↦ (f j x : EReal)) A
  set K := convexHull ℝ U
  have hsub_supset : K ⊆ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f_env x : EReal)) A := by
    refine convexHull_min ?_ (TauCeti.convex_subdifferential (innerₗ H) _ A)
    intro g hg; obtain ⟨j, hjA, hgj⟩ := Set.mem_iUnion₂.1 hg
    rw [TauCeti.mem_subdifferential_coe_iff] at hgj ⊢
    exact fun y ↦ (hjA.2 ▸ hgj y).trans (le_supEnvelope_usc hJ_comp (husc y) hjA.1)
  refine Set.Subset.antisymm ?_ hsub_supset
  have hf_cont : Continuous f_env := continuous_supEnvelope_usc hJ_ne hJ_comp hconv husc
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.1 (hf_cont.continuousAt (x := A)) 1 zero_lt_one
  set r : ℝ := δ / 3; have hr_pos : 0 < r := by positivity
  have hosc : ∀ y ∈ Metric.closedBall A (2 * r), |f_env y - f_env A| ≤ 1 := fun y hy ↦ by
    rw [Metric.mem_closedBall] at hy
    have hlt : dist y A < δ := by dsimp only [r] at hy; linarith
    exact le_of_lt (by simpa [Real.dist_eq] using hδ_ball hlt)
  have hU_ne : U.Nonempty := by
    obtain ⟨j, hjA⟩ := nonempty_activeSupSet_usc hJ_ne hJ_comp (husc A)
    obtain ⟨g, hg⟩ := nonempty_subdifferential_innerₗ_coe (hconv j hjA.1) A
    exact ⟨g, Set.mem_iUnion₂.2 ⟨j, hjA, hg⟩⟩
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
    refine ⟨2 / r, fun g hg ↦ ?_⟩
    obtain ⟨j, hjA, hgj⟩ := Set.mem_iUnion₂.1 hg
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_two_div_of_active_subgrad_usc hJ_comp husc hr_pos hosc
      (Metric.mem_closedBall_self hr_pos.le) hjA hgj
  have hK_comp : IsCompact K := (Metric.isCompact_of_isClosed_isBounded
    (isClosed_biUnion_active_subdifferential_usc hJ_comp husc A) hU_bdd).convexHull
  intro g₀ hg₀; by_contra hg₀K
  obtain ⟨v, ε, hε_pos, hsep⟩ := exists_strict_sep_margin_of_notMem_compact_convex
    hU_ne.convexHull hK_comp (convex_convexHull ℝ U) hg₀K
  let t : ℕ → ℝ := fun n ↦ r / ((‖v‖ + 1) * ((n : ℝ) + 1))
  let x : ℕ → H := fun n ↦ A + t n • v
  have ht_pos (n : ℕ) : 0 < t n := by dsimp only [t]; positivity
  have hx_ball (n : ℕ) : x n ∈ Metric.closedBall A r := by
    rw [Metric.mem_closedBall, dist_eq_norm, show x n - A = t n • v by simp [x], norm_smul,
      Real.norm_of_nonneg (ht_pos n).le]
    have hden : ‖v‖ ≤ (‖v‖ + 1) * ((n : ℝ) + 1) := by
      nlinarith [norm_nonneg v, Nat.cast_nonneg (α := ℝ) n]
    calc t n * ‖v‖ = r * (‖v‖ / ((‖v‖ + 1) * ((n : ℝ) + 1))) := by dsimp only [t]; ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hden) hr_pos.le
      _ = r := mul_one r
  choose p hpA using fun n ↦ nonempty_activeSupSet_usc hJ_ne hJ_comp (husc (x n))
  choose u huSub using fun n ↦ nonempty_subdifferential_innerₗ_coe (hconv (p n) (hpA n).1) (x n)
  have hu_ball (n : ℕ) : u n ∈ Metric.closedBall (0 : H) (2 / r) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_two_div_of_active_subgrad_usc hJ_comp husc hr_pos hosc (hx_ball n) (hpA n)
      (huSub n)
  have hstep_lower (n : ℕ) : f_env (x n) - t n * ⟪u n, v⟫_ℝ ≤ f (p n) A := by
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f (p n))).1 (huSub n) A
    rw [show A - x n = -(t n • v) by simp [x], innerₗ_apply_apply, inner_neg_left,
      real_inner_smul_left, real_inner_comm (u n) v, (hpA n).2] at h1
    linarith
  have hinner_ge (n : ℕ) : ⟪g₀, v⟫_ℝ ≤ ⟪u n, v⟫_ℝ := by
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f_env).1 hg₀ (x n)
    rw [show x n - A = t n • v by simp [x], innerₗ_apply_apply,
      real_inner_smul_left, real_inner_comm g₀ v] at h1
    have h2 : f (p n) A ≤ f_env A := le_supEnvelope_usc hJ_comp (husc A) (hpA n).1
    nlinarith [ht_pos n, hstep_lower n]
  obtain ⟨⟨pstar, ustar⟩, ⟨hpstarJ, _⟩, hcl⟩ :=
    (hJ_comp.prod (isCompact_closedBall (0 : H) (2 / r)))
      (f := Filter.map (fun n ↦ (p n, u n)) Filter.atTop)
      (Filter.tendsto_principal.2 (Filter.Eventually.of_forall fun n ↦ ⟨(hpA n).1, hu_ball n⟩))
  let 𝓖 : Filter ℕ := Filter.atTop ⊓ Filter.comap (fun n ↦ (p n, u n)) (𝓝 (pstar, ustar))
  have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_clusterPt hcl
  have ht_lim : Tendsto t 𝓖 (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (r / (‖v‖ + 1)) * (1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht_eq : t = fun n : ℕ ↦ (r / (‖v‖ + 1)) * (1 / ((n : ℝ) + 1)) := funext fun n ↦
      (div_mul_eq_div_div r (‖v‖ + 1) ((n : ℝ) + 1)).trans (mul_one_div _ _).symm
    exact (ht_eq ▸ h0).mono_left inf_le_left
  have hx_lim : Tendsto x 𝓖 (𝓝 A) := by
    simpa [x] using tendsto_const_nhds.add (ht_lim.smul_const v)
  have hf_lim : Tendsto (fun n ↦ f_env (x n)) 𝓖 (𝓝 (f_env A)) :=
    hf_cont.continuousAt.tendsto.comp hx_lim
  have hpair_lim : Tendsto (fun n ↦ (p n, u n)) 𝓖 (𝓝 (pstar, ustar)) :=
    Filter.tendsto_comap.mono_left inf_le_right
  have hp_limJ : Tendsto p 𝓖 (𝓝[J] pstar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within p
      (continuous_fst.continuousAt.tendsto.comp hpair_lim)
      (Filter.Eventually.of_forall fun n ↦ (hpA n).1)
  have hu_lim : Tendsto u 𝓖 (𝓝 ustar) := continuous_snd.continuousAt.tendsto.comp hpair_lim
  have hpstar_act : pstar ∈ Optimization.activeSupSet J f A := by
    refine ⟨hpstarJ, le_antisymm (le_supEnvelope_usc hJ_comp (husc A) hpstarJ) ?_⟩
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hev_b : ∀ᶠ n : ℕ in 𝓖, f (p n) A < b := hp_limJ.eventually (husc A pstar hpstarJ b hb)
    have hlim_l : Tendsto (fun n ↦ f_env (x n) - t n * ⟪u n, v⟫_ℝ) 𝓖 (𝓝 (f_env A)) := by
      simpa using hf_lim.sub (ht_lim.mul (hu_lim.inner tendsto_const_nhds))
    exact le_of_tendsto hlim_l (hev_b.mono fun n hn ↦ (hstep_lower n).trans hn.le)
  have hustar_sub :
      ustar ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f pstar z : EReal)) A := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro y
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hev_b : ∀ᶠ n : ℕ in 𝓖, f (p n) y < b := hp_limJ.eventually (husc y pstar hpstarJ b hb)
    have hev_le : ∀ᶠ n : ℕ in 𝓖, f_env (x n) + ⟪y - x n, u n⟫_ℝ ≤ b := by
      refine hev_b.mono fun n hn ↦ ?_
      have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f (p n))).1 (huSub n) y
      simp only [innerₗ_apply_apply, (hpA n).2] at hsub
      exact hsub.trans hn.le
    simpa only [innerₗ_apply_apply, hpstar_act.2] using le_of_tendsto
      (hf_lim.add ((tendsto_const_nhds.sub hx_lim).inner hu_lim)) hev_le
  have hge_lim : ⟪g₀, v⟫_ℝ ≤ ⟪ustar, v⟫_ℝ := le_of_tendsto_of_tendsto tendsto_const_nhds
    (hu_lim.inner tendsto_const_nhds) (Filter.Eventually.of_forall hinner_ge)
  linarith [hsep ustar (subset_convexHull ℝ U (Set.mem_iUnion₂.2 ⟨pstar, hpstar_act, hustar_sub⟩))]

/-- **Continuous-index specialization** of the compact Danskin subdifferential theorem on
finite-dimensional real inner product spaces. -/
theorem subdifferential_innerₗ_sup_compact_continuous_eq_convexHull {α H : Type*}
    [TopologicalSpace α] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {J : Set α} (hJ_ne : J.Nonempty) (hJ_comp : IsCompact J) {f : α → H → ℝ}
    (hconv : ∀ j ∈ J, ConvexOn ℝ Set.univ (f j))
    (hcont : ∀ A : H, ContinuousOn (fun j ↦ f j A) J) (A : H) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ (Optimization.supEnvelope J f x : EReal)) A =
      convexHull ℝ (⋃ j ∈ Optimization.activeSupSet J f A,
        TauCeti.subdifferential (innerₗ H) (fun x ↦ (f j x : EReal)) A) :=
  Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull hJ_ne hJ_comp hconv hcont A

/-- **Complex-matrix compact upper-semicontinuous Danskin subdifferential theorem**: exact
convex-hull representation for the subdifferential of a pointwise supremum of convex functions
on `Matrix (Fin p) (Fin q) ℂ` indexed by a nonempty compact topological space `J`. -/
theorem subdifferential_matrix_sup_compact_usc_eq_convexHull {α : Type*} [TopologicalSpace α]
    {p q : ℕ} {J : Set α} (hJ_ne : J.Nonempty) (hJ_comp : IsCompact J)
    {f : α → Matrix (Fin p) (Fin q) ℂ → ℝ}
    (hconv : ∀ j ∈ J, ConvexOn ℝ Set.univ (f j))
    (husc : ∀ A : Matrix (Fin p) (Fin q) ℂ, UpperSemicontinuousOn (fun j ↦ f j A) J)
    (A : Matrix (Fin p) (Fin q) ℂ) :
    matrixSubdifferential (Optimization.supEnvelope J f) A =
      convexHull ℝ (⋃ j ∈ Optimization.activeSupSet J f A,
        matrixSubdifferential (f j) A) := by
  let e := matrixToEuclidean p q
  let fE : α → EuclideanSpace ℂ (Fin p × Fin q) → ℝ := fun j u ↦ f j (e.symm u)
  have hconvE : ∀ j ∈ J, ConvexOn ℝ Set.univ (fE j) := fun j hj ↦
    (hconv j hj).comp_linearMap ((e.symm.restrictScalars ℝ).toLinearMap)
  have huscE : ∀ u : EuclideanSpace ℂ (Fin p × Fin q),
      UpperSemicontinuousOn (fun j ↦ fE j u) J := fun u ↦ husc (e.symm u)
  have hsup_eq (x : Matrix (Fin p) (Fin q) ℂ) :
      Optimization.supEnvelope J f x = Optimization.supEnvelope J fE (e x) := by
    simp [Optimization.supEnvelope_def, fE, e]
  have hact_eq : Optimization.activeSupSet J f A = Optimization.activeSupSet J fE (e A) := by
    ext j; simp [Optimization.mem_activeSupSet_iff, fE, e, hsup_eq A]
  have hdanskin := subdifferential_innerₗ_sup_compact_usc_eq_convexHull hJ_ne hJ_comp hconvE
    huscE (e A)
  have hlin_hull :
      (e.symm.restrictScalars ℝ).toLinearMap ''
        convexHull ℝ (⋃ j ∈ Optimization.activeSupSet J fE (e A),
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℂ (Fin p × Fin q)))
            (fun u ↦ (fE j u : EReal)) (e A)) =
      convexHull ℝ (⋃ j ∈ Optimization.activeSupSet J f A,
        matrixSubdifferential (f j) A) := by
    rw [LinearMap.image_convexHull, hact_eq]
    congr 1; ext C
    simp only [Set.mem_image, Set.mem_iUnion, exists_prop, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, ⟨j, hjA, hw⟩, rfl⟩
      exact ⟨j, hjA, (mem_subdifferential_matrix_iff (f j) A (e.symm w)).2
        (by simpa [e, fE] using hw)⟩
    · rintro ⟨j, hjA, hC⟩
      exact ⟨e C, ⟨j, hjA, (mem_subdifferential_matrix_iff (f j) A C).1 hC⟩, e.symm_apply_apply C⟩
  ext C
  rw [mem_subdifferential_matrix_iff, ← hlin_hull]
  have hsupE_eq :
      (fun u ↦ (Optimization.supEnvelope J f ((matrixToEuclidean p q).symm u) : EReal)) =
      fun u ↦ (Optimization.supEnvelope J fE u : EReal) := by
    ext u; rw [hsup_eq]; simp [e]
  rw [hsupE_eq, hdanskin]
  simp only [Set.mem_image, LinearEquiv.coe_coe]
  exact ⟨fun h ↦ ⟨e C, h, e.symm_apply_apply C⟩,
    fun ⟨w, hw, hwc⟩ ↦ hwc ▸ (e.apply_symm_apply w).symm ▸ hw⟩

end CompactUpperSemicontinuousDanskin

/-! ### Right directional derivative support-function formula -/

section RightDirectionalDerivative

/-- **Right-hand directional derivative support formula** on finite-dimensional real inner product
spaces: for `f : H → ℝ` convex on `Set.univ` and `A, B : H`, the forward difference quotient
`(f(A + t • B) - f(A)) / t` converges as `t → 0⁺` to the attained maximum
`max {⟪C, B⟫_ℝ | C ∈ ∂f(A)}`. -/
theorem tendsto_rightSlope_innerₗ_eq_sSup_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) (A B : H) :
    Filter.Tendsto (fun t : ℝ ↦ (f (A + t • B) - f A) / t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sSup ((fun C : H ↦ ⟪C, B⟫_ℝ) ''
          TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) A))) ∧
      IsGreatest ((fun C : H ↦ ⟪C, B⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) A)
        (sSup ((fun C : H ↦ ⟪C, B⟫_ℝ) ''
          TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) A)) := by
  have hmax_dual := TauCeti.isGreatest_eval_subdifferential_coe hf
    (hf.locallyLipschitz.continuous.continuousAt (x := A)) B
  have himg_eq :
      ((fun ℓ : StrongDual ℝ H ↦ ℓ B) ''
        TauCeti.subdifferential (topDualPairing ℝ H).flip (fun x ↦ (f x : EReal)) A) =
      ((fun C : H ↦ ⟪C, B⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) A) := by
    ext r; simp only [Set.mem_image]; constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      refine ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, ?_, ?_⟩
      · rw [← TauCeti.mem_subdifferential_topDualPairing_toDual_iff,
          (InnerProductSpace.toDual ℝ H).apply_symm_apply]
        exact hℓ
      · rw [← InnerProductSpace.toDual_apply_apply,
          (InnerProductSpace.toDual ℝ H).apply_symm_apply]
    · rintro ⟨C, hC, rfl⟩
      refine ⟨InnerProductSpace.toDual ℝ H C,
        TauCeti.mem_subdifferential_topDualPairing_toDual_iff.2 hC, ?_⟩
      rw [InnerProductSpace.toDual_apply_apply]
  rw [himg_eq] at hmax_dual
  have hsup_eq : sSup ((fun C : H ↦ ⟪C, B⟫_ℝ) ''
      TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) A) =
      TauCeti.rightDirDeriv f A B := hmax_dual.csSup_eq
  have hdir := TauCeti.tendsto_rightDirDerivOn hf (Set.mem_univ A)
    (u := B) ⟨1, zero_lt_one, Set.mem_univ _, Set.mem_univ _⟩
  rw [TauCeti.rightDirDerivOn_univ, ← hsup_eq] at hdir
  rw [← hsup_eq] at hmax_dual
  exact ⟨hdir, hmax_dual⟩

/-- **Complex-matrix right-hand directional derivative support formula**: for `f` convex on
`Matrix (Fin p) (Fin q) ℂ` and `A, B : Matrix (Fin p) (Fin q) ℂ`, `(f(A + t • B) - f(A)) / t`
converges as `t → 0⁺` to the attained maximum `max {Re trace(Cᴴ * B) | C ∈ ∂f(A)}`. -/
theorem tendsto_rightSlope_matrix_eq_sSup_subdifferential {p q : ℕ}
    {f : Matrix (Fin p) (Fin q) ℂ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (A B : Matrix (Fin p) (Fin q) ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ (f (A + t • B) - f A) / t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sSup ((fun C : Matrix (Fin p) (Fin q) ℂ ↦ ((Cᴴ * B).trace).re) ''
          matrixSubdifferential f A))) ∧
      IsGreatest ((fun C : Matrix (Fin p) (Fin q) ℂ ↦ ((Cᴴ * B).trace).re) ''
        matrixSubdifferential f A)
        (sSup ((fun C : Matrix (Fin p) (Fin q) ℂ ↦ ((Cᴴ * B).trace).re) ''
          matrixSubdifferential f A)) := by
  let e := matrixToEuclidean p q
  let fE : EuclideanSpace ℂ (Fin p × Fin q) → ℝ := fun u ↦ f (e.symm u)
  have hfE : ConvexOn ℝ Set.univ fE :=
    hf.comp_linearMap ((e.symm.restrictScalars ℝ).toLinearMap)
  have himg_eq :
      ((fun u : EuclideanSpace ℂ (Fin p × Fin q) ↦ ⟪u, e B⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℂ (Fin p × Fin q)))
          (fun x ↦ (fE x : EReal)) (e A)) =
      ((fun C : Matrix (Fin p) (Fin q) ℂ ↦ ((Cᴴ * B).trace).re) ''
        matrixSubdifferential f A) := by
    ext r; simp only [Set.mem_image]; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨e.symm u,
        (mem_subdifferential_matrix_iff f A (e.symm u)).2 (by simpa [e, fE] using hu), ?_⟩
      dsimp only [e]
      rw [← (matrixToEuclidean p q).apply_symm_apply u, matrixToEuclidean_real_inner,
        real_inner_matrix_eq_re_trace_conjTranspose_mul, LinearEquiv.apply_symm_apply]
    · rintro ⟨C, hC, rfl⟩
      refine ⟨e C, (mem_subdifferential_matrix_iff f A C).1 hC, ?_⟩
      simp only [e, matrixToEuclidean_real_inner, real_inner_matrix_eq_re_trace_conjTranspose_mul]
  have hslope_eq : (fun t : ℝ ↦ (fE (e A + t • e B) - fE (e A)) / t) =
      fun t : ℝ ↦ (f (A + t • B) - f A) / t := by
    ext t
    have hlin : e.symm (e A + t • e B) = A + t • B := by
      have hsmul : e.symm (t • e B) = t • B :=
        ((e.symm.restrictScalars ℝ).map_smul t (e B)).trans (by simp [e])
      rw [map_add, e.symm_apply_apply, hsmul]
    simp only [fE, hlin, e.symm_apply_apply]
  have hmain := tendsto_rightSlope_innerₗ_eq_sSup_subdifferential hfE (e A) (e B)
  rwa [himg_eq, hslope_eq] at hmain

end RightDirectionalDerivative

/-! ### Subdifferential of the complex modulus away from zero -/

section ComplexNormSubdifferential

/-- **Subdifferential of the complex modulus away from zero**: for any `z ≠ 0` in `ℂ`,
`∂(‖·‖)(z) = {z / ‖z‖}` with respect to the real inner product `⟪u, v⟫_ℝ = Re(conj u * v)`. -/
theorem subdifferential_innerₗ_norm_complex_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    TauCeti.subdifferential (innerₗ ℂ) (fun w : ℂ ↦ (‖w‖ : EReal)) z = {z / (‖z‖ : ℂ)} := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  set u₀ : ℂ := z / (‖z‖ : ℂ)
  have hu₀_smul : u₀ = (‖z‖)⁻¹ • z := by
    simp [u₀, Complex.real_smul, div_eq_inv_mul, mul_comm]
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [hu₀_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg z)),
      inv_mul_cancel₀ hzn]
  have hu₀_inner_z : ⟪u₀, z⟫_ℝ = ‖z‖ := by
    rw [hu₀_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hzn]
  ext u
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun hu w ↦ ?_⟩
  · have h0 := hu 0
    rw [zero_sub, norm_zero, innerₗ_apply_apply, inner_neg_left] at h0
    have h2 := hu ((2 : ℝ) • z)
    rw [show (2 : ℝ) • z - z = z by module, norm_smul, Real.norm_of_nonneg (by positivity),
      innerₗ_apply_apply] at h2
    have hzu : ⟪z, u⟫_ℝ = ‖z‖ := by linarith
    have hu_self := hu (z + u)
    rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hu_self
    have hun_le : ‖u‖ ≤ 1 := by nlinarith [norm_add_le z u, norm_nonneg u]
    have huu₀ : ⟪u, u₀⟫_ℝ = 1 := by
      rw [hu₀_smul, real_inner_smul_right, real_inner_comm z u, hzu, inv_mul_cancel₀ hzn]
    have hsq : ‖u - u₀‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, huu₀, hu₀_norm]
      nlinarith [norm_nonneg u]
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (u - u₀)])
      (norm_nonneg _)))
  · rw [hu, innerₗ_apply_apply, inner_sub_left, real_inner_comm u₀ z, hu₀_inner_z]
    have hle : ⟪w, u₀⟫_ℝ ≤ ‖w‖ * ‖u₀‖ := real_inner_le_norm w u₀
    rw [hu₀_norm, mul_one] at hle
    linarith

end ComplexNormSubdifferential

end Papers.arxiv_2201_03055

end

end
