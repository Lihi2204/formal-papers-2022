module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruzhansky, Anjali Shriwastawa,
   Bankteshwar Tiwari, "Hardy inequalities on metric measure spaces, IV: The case $p=1$",
   arXiv:2212.07236 (v1), https://arxiv.org/abs/2212.07236, DOI:
   https://doi.org/10.1515/forum-2023-0319. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HomogeneousGroup.QuasiNormPolar
public import PaperLib.MeasureTheory.Integral.PolarHardy.Endpoint
public import PaperLib.MeasureTheory.Integral.PolarHardy.HomogeneousGroup

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Homogeneous Lie Group Polar Decomposition and Endpoint Hardy Inequalities (Sections 2.1, 3.2(a))

Formalizes Sections 2.1 and 3.2(a) of Ruzhansky, Shriwastawa, and Tiwari (`arXiv:2212.07236v1`):

- **Section 2.1 (Basics on Homogeneous Lie Groups)**:
  - Anisotropic dilation automorphisms $D_\lambda$ (`HomogeneousGroup.dilation`), homogeneous
    dimension $Q = \sum_{i=1}^N v_i > 0$ (`HomogeneousGroup.homDim`), Haar measure scaling
    $|D_\lambda(\omega)| = \lambda^Q |\omega|$ (`homogeneous_group_haar_dilation_measure`) and
    change of variables
    $\int_{\mathbb{G}} f(\lambda x)\,dx = \lambda^{-Q} \int_{\mathbb{G}} f(x)\,dx$
    (`homogeneous_group_lintegral_dilation`, `homogeneous_group_integral_dilation`, Eq. (2.3)).
  - Quasi-norms $|\cdot|$ (`HomogeneousGroup.IsHomogQuasiNorm`), unit sphere $\mathfrak{S}$
    (`HomogeneousGroup.unitQuasiSphere`), unique finite Radon surface measure $\sigma$
    (`HomogeneousGroup.quasiSphereMeasure`, `homogeneous_group_quasiSphereMeasure_unique`),
    and polar decomposition (`homogeneous_group_polar_lintegral`,
    `homogeneous_group_polar_integral`, Eq. (2.4)).
- **Section 3.2(a) (Power-Weight Endpoint Hardy Inequality on Homogeneous Lie Groups)**:
  - Explicit evaluation of the outer radial integral $U(R)$, inner essential supremum $V(R)$,
    and $R$-slice product in Eqs. (3.14)–(3.15) (`homogeneous_power_outer_integral_eq`,
    `homogeneous_power_inner_essSup_eq`, `homogeneous_power_endpointConst_lt_top_iff`,
    `homogeneous_power_endpointConst_eq`).
  - **Corollary 3.3**: for $1 \le q < \infty$ and
    $\alpha, \beta \in \mathbb{R}$ on a nontrivial homogeneous Lie group $\mathbb{G}$ of
    homogeneous dimension $Q$, the weighted $p = 1$ radial Hardy inequality with weights
    $u(x) = |x|^{-\beta q}$ and $v(x) = |x|^\alpha$ holds for all measurable
    $f : \mathbb{G} \to \mathbb{C}$ if and only if
    $$\beta q > Q, \quad \alpha < 0, \quad \text{and} \quad \alpha + \beta = \frac{Q}{q},$$
    and the sharp best constant (`IsLeast`) is $C = |\mathfrak{S}|^{1/q} |\beta q - Q|^{-1/q}$
    (`corollary3_3_complex_iff`, `corollary3_3_lintegral_iff`,
    `corollary3_3_bestConstant_complex`, `corollary3_3_bestConstant`).
  - Concrete instantiations on Euclidean space `Multiplicative (Fin d → ℝ)` ($d \ge 1$, $Q = d$,
    `euclidean_corollary3_3`) and the real Heisenberg group `TauCeti.HeisenbergGroup ℝ` ($Q = 4$)
    with Korányi quasi-norm `TauCeti.HeisenbergGroup.koranyiNorm` (`heisenberg_corollary3_3`).

## Source correspondence

- `main.tex` (compiled lines 216–378):
  - Section 2.1 (lines 216–242): Eq. (2.3), Eq. (2.4).
  - Section 3.2(a) (lines 350–378): Eqs. (3.14)–(3.15), Corollary 3.3 (Eq. (3.16)).
-/

public section

namespace Papers.arxiv_2212_07236

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 2.1: Basics on Homogeneous Lie Groups -/

section Section2_1

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- **Haar measure scaling under dilations** (Eq. (2.3), `main.tex:229`, first identity):
for $\lambda > 0$ and any set $\omega \subseteq \mathbb{G}$,
$|D_\lambda(\omega)| = \lambda^Q |\omega|$. -/
theorem homogeneous_group_haar_dilation_measure {r : ℝ} (hr : 0 < r) (ω : Set G) :
    HomogeneousGroup.haarMeasure G (HomogeneousGroup.dilation r '' ω) =
      ENNReal.ofReal (r ^ HomogeneousGroup.homDim G) * HomogeneousGroup.haarMeasure G ω :=
  HomogeneousGroup.haarMeasure_image_dilation hr ω

/-- **Change of variables under dilations** (Eq. (2.3), `main.tex:229`, second identity,
`ℝ≥0∞` form): for $\lambda > 0$ and $f : \mathbb{G} \to [0, \infty]$,
$$\int_{\mathbb{G}} f(\lambda x)\,dx = \lambda^{-Q} \int_{\mathbb{G}} f(x)\,dx.$$ -/
theorem homogeneous_group_lintegral_dilation {r : ℝ} (hr : 0 < r) (f : G → ℝ≥0∞) :
    ∫⁻ x : G, f (HomogeneousGroup.dilation r x) ∂HomogeneousGroup.haarMeasure G =
      ENNReal.ofReal (r ^ (-HomogeneousGroup.homDim G)) *
        ∫⁻ x : G, f x ∂HomogeneousGroup.haarMeasure G :=
  HomogeneousGroup.lintegral_comp_dilation hr f

/-- **Change of variables under dilations** (Eq. (2.3), `main.tex:229`, second identity, Bochner
form): for $\lambda > 0$ and $f : \mathbb{G} \to E$,
$$\int_{\mathbb{G}} f(\lambda x)\,dx = \lambda^{-Q} \int_{\mathbb{G}} f(x)\,dx.$$ -/
theorem homogeneous_group_integral_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (f : G → E) :
    ∫ x : G, f (HomogeneousGroup.dilation r x) ∂HomogeneousGroup.haarMeasure G =
      r ^ (-HomogeneousGroup.homDim G) • ∫ x : G, f x ∂HomogeneousGroup.haarMeasure G :=
  HomogeneousGroup.integral_comp_dilation hr f

/-- **Uniqueness of the spherical surface Radon measure $\sigma$**: any finite Borel measure $\nu$
on $\mathfrak{S} = \{y \in \mathbb{G} : |y| = 1\}$ satisfying the polar decomposition formula for
all $f \in L^1(\mathbb{G}; \mathbb{R})$ coincides with `HomogeneousGroup.quasiSphereMeasure hN`. -/
theorem homogeneous_group_quasiSphereMeasure_unique [Nontrivial G] {N : G → ℝ}
    (hN : HomogeneousGroup.IsHomogQuasiNorm N)
    {ν : Measure (HomogeneousGroup.unitQuasiSphere N)} [IsFiniteMeasure ν]
    (hν : ∀ f : G → ℝ, Integrable f (HomogeneousGroup.haarMeasure G) →
      ∫ x, f x ∂HomogeneousGroup.haarMeasure G =
        ∫ r in Ioi (0 : ℝ),
          r ^ (HomogeneousGroup.homDim G - 1) *
            ∫ y : HomogeneousGroup.unitQuasiSphere N, f (HomogeneousGroup.dilation r y.1) ∂ν) :
    ν = HomogeneousGroup.quasiSphereMeasure hN :=
  HomogeneousGroup.eq_quasiSphereMeasure_of_integral_polar hN hν

/-- **Polar decomposition on homogeneous Lie groups** (Eq. (2.4), `main.tex:239-240`, `ℝ≥0∞` form):
$$\int_{\mathbb{G}} f(x)\,dx = \int_0^\infty \int_{\mathfrak{S}} f(ry) r^{Q-1}\,d\sigma(y)\,dr.$$ -/
theorem homogeneous_group_polar_lintegral [Nontrivial G] {N : G → ℝ}
    (hN : HomogeneousGroup.IsHomogQuasiNorm N) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂HomogeneousGroup.haarMeasure G =
      ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ y : HomogeneousGroup.unitQuasiSphere N,
          f (HomogeneousGroup.dilation r y.1) *
            ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1))
          ∂HomogeneousGroup.quasiSphereMeasure hN :=
  HomogeneousGroup.lintegral_eq_polar_quasiSphere' hN hf

/-- **Polar decomposition on homogeneous Lie groups** (Eq. (2.4), `main.tex:239-240`, Bochner
form): for $f \in L^1(\mathbb{G}; E)$,
$$\int_{\mathbb{G}} f(x)\,dx = \int_0^\infty r^{Q-1} \int_{\mathfrak{S}} f(ry)\,d\sigma(y)\,dr.$$ -/
theorem homogeneous_group_polar_integral [Nontrivial G] {N : G → ℝ}
    (hN : HomogeneousGroup.IsHomogQuasiNorm N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : Integrable f (HomogeneousGroup.haarMeasure G)) :
    ∫ x, f x ∂HomogeneousGroup.haarMeasure G =
      ∫ r in Ioi (0 : ℝ),
        r ^ (HomogeneousGroup.homDim G - 1) •
          ∫ y : HomogeneousGroup.unitQuasiSphere N,
            f (HomogeneousGroup.dilation r y.1)
            ∂HomogeneousGroup.quasiSphereMeasure hN :=
  HomogeneousGroup.integral_eq_polar_quasiSphere hN hf

end Section2_1

/-! ### Section 3.2(a): Power-Weight Endpoint Hardy Inequality on Homogeneous Lie Groups -/

section Section3_2a

private lemma lintegral_Ioi_rpow_eq_ofReal_hom {R a : ℝ} (hR : 0 < R) (ha : a < -1) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ a) = ENNReal.ofReal (-R ^ (a + 1) / (a + 1)) := by
  have hint := integrableOn_Ioi_rpow_of_lt ha hR
  have hnn : ∀ᵐ r ∂volume.restrict (Ioi R), 0 ≤ r ^ a :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ Real.rpow_nonneg (hR.trans hr).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt ha hR]

private lemma lintegral_Ioi_inv_eq_top {R : ℝ} (hR : 0 < R) :
    ∫⁻ r in Ioi R, ENNReal.ofReal r⁻¹ = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * c.toReal)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0; simp at hN; linarith [ENNReal.toReal_nonneg (a := c)]
  have hshell (k : ℕ) :
      ENNReal.ofReal (1 / 2) ≤ ∫⁻ r in Ioc (R * (2 : ℝ) ^ k) (R * (2 : ℝ) ^ (k + 1)),
        ENNReal.ofReal r⁻¹ := by
    have ha : 0 < R * (2 : ℝ) ^ k := mul_pos hR (pow_pos zero_lt_two k)
    have hb_pos : 0 < R * (2 : ℝ) ^ (k + 1) := mul_pos hR (pow_pos zero_lt_two (k + 1))
    have hm : MeasurableSet (Ioc (R * (2 : ℝ) ^ k) (R * (2 : ℝ) ^ (k + 1))) := measurableSet_Ioc
    calc ENNReal.ofReal (1 / 2)
        = ENNReal.ofReal (R * (2 : ℝ) ^ (k + 1))⁻¹ *
            ENNReal.ofReal (R * (2 : ℝ) ^ (k + 1) - R * (2 : ℝ) ^ k) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hb_pos.le)]
          congr 1
          have hsub : R * (2 : ℝ) ^ (k + 1) - R * (2 : ℝ) ^ k = R * (2 : ℝ) ^ k := by
            rw [pow_succ]; ring
          rw [hsub, pow_succ]
          field_simp [hR.ne']
      _ = ∫⁻ _ in Ioc (R * (2 : ℝ) ^ k) (R * (2 : ℝ) ^ (k + 1)),
            ENNReal.ofReal (R * (2 : ℝ) ^ (k + 1))⁻¹ := by
          rw [setLIntegral_const, Real.volume_Ioc]
      _ ≤ ∫⁻ r in Ioc (R * (2 : ℝ) ^ k) (R * (2 : ℝ) ^ (k + 1)), ENNReal.ofReal r⁻¹ := by
          refine setLIntegral_mono_ae' hm (ae_of_all _ fun r hr ↦ ENNReal.ofReal_le_ofReal ?_)
          exact inv_anti₀ (ha.trans hr.1) hr.2
  have hsum : ∑ k ∈ Finset.range N,
      ∫⁻ r in Ioc (R * (2 : ℝ) ^ k) (R * (2 : ℝ) ^ (k + 1)), ENNReal.ofReal r⁻¹ ≤
      ∫⁻ r in Ioi R, ENNReal.ofReal r⁻¹ := by
    have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint
        (fun k ↦ Ioc (R * (2 : ℝ) ^ k) (R * (2 : ℝ) ^ (k + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro r hri hrj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : R * (2 : ℝ) ^ (i + 1) ≤ R * (2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)) hR.le
        linarith [hri.2, hrj.1]
      · have hle : R * (2 : ℝ) ^ (j + 1) ≤ R * (2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)) hR.le
        linarith [hrj.2, hri.1]
    rw [← lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
    refine lintegral_mono_set ?_
    intro r hr
    simp only [Finset.mem_range, mem_iUnion] at hr
    obtain ⟨k, _, hrk⟩ := hr
    have hle : R ≤ R * (2 : ℝ) ^ k :=
      le_mul_of_one_le_right hR.le (one_le_pow₀ one_le_two)
    exact lt_of_le_of_lt hle hrk.1
  have hlow : (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤ ∫⁻ r in Ioi R, ENNReal.ofReal r⁻¹ := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
        = ∑ _ ∈ Finset.range N, ENNReal.ofReal (1 / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N,
            ∫⁻ r in Ioc (R * (2 : ℝ) ^ k) (R * (2 : ℝ) ^ (k + 1)), ENNReal.ofReal r⁻¹ :=
          Finset.sum_le_sum fun k _ ↦ hshell k
      _ ≤ ∫⁻ r in Ioi R, ENNReal.ofReal r⁻¹ := hsum
  have hc_lt : c < (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_toReal hc.ne, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Nat.cast_pos.mpr hN_pos) (by norm_num))).mpr
      (by linarith)
  exact hc_lt.trans_le hlow

private lemma lintegral_Ioi_rpow_eq_top_of_ge {R a : ℝ} (ha : -1 ≤ a) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ a) = ⊤ := by
  let R₁ := max R 1
  have hR₁ : 1 ≤ R₁ := le_max_right R 1
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans_le hR₁
  have hsub : Ioi R₁ ⊆ Ioi R := Ioi_subset_Ioi (le_max_left (a := R) (b := 1))
  have hm_Ioi : MeasurableSet (Ioi R₁) := measurableSet_Ioi
  have hmono : ∫⁻ r in Ioi R₁, ENNReal.ofReal r⁻¹ ≤ ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ a) := by
    refine (setLIntegral_mono_ae' hm_Ioi (ae_of_all _ fun r hr ↦ ENNReal.ofReal_le_ofReal ?_)).trans
      (lintegral_mono_set hsub)
    have hr1 : 1 ≤ r := hR₁.trans hr.le
    calc r⁻¹ = r ^ (-1 : ℝ) := (Real.rpow_neg_one r).symm
      _ ≤ r ^ a := Real.rpow_le_rpow_of_exponent_le hr1 ha
  rw [lintegral_Ioi_inv_eq_top hR₁_pos] at hmono
  exact top_le_iff.mp hmono

private lemma essSup_Ioo_rpow_neg_eq_ofReal {α R : ℝ} (hα : α ≤ 0) (hR : 0 < R) :
    essSup (fun r : ℝ ↦ (ENNReal.ofReal (r ^ α))⁻¹) (volume.restrict (Ioo 0 R)) =
      ENNReal.ofReal (R ^ (-α)) := by
  have hm_Ioo : MeasurableSet (Ioo (0 : ℝ) R) := measurableSet_Ioo
  have hae : ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      (ENNReal.ofReal (r ^ α))⁻¹ = ENNReal.ofReal (r ^ (-α)) := by
    refine (ae_restrict_mem hm_Ioo).mono fun r hr ↦ ?_
    rw [Real.rpow_neg hr.1.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr.1 _)]
  rw [essSup_congr_ae hae]
  have hneg_nn : 0 ≤ -α := neg_nonneg.mpr hα
  refine le_antisymm (essSup_le_of_ae_le _ ((ae_restrict_mem hm_Ioo).mono fun r hr ↦
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.1.le hr.2.le hneg_nn))) ?_
  rcases hα.eq_or_lt with rfl | hα_lt
  · have h1 : (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-(0 : ℝ)))) = fun _ ↦ 1 := by ext; simp
    rw [h1, essSup_const]
    · simp
    · rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos]
      exact hR.not_ge
  · have hpos : 0 < -α := neg_pos.mpr hα_lt
    by_contra hlt; rw [not_le] at hlt
    set c := essSup (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-α))) (volume.restrict (Ioo 0 R))
    set t := c.toReal
    have ht_nn : 0 ≤ t := ENNReal.toReal_nonneg
    have ht_lt : t < R ^ (-α) := by
      rw [← ENNReal.ofReal_toReal (lt_trans hlt ENNReal.ofReal_lt_top).ne] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hR _)).mp hlt
    have htp_lt : t ^ (-α)⁻¹ < R := by
      calc t ^ (-α)⁻¹ < (R ^ (-α)) ^ (-α)⁻¹ :=
            Real.rpow_lt_rpow ht_nn ht_lt (inv_pos.mpr hpos)
        _ = R := by rw [← Real.rpow_mul hR.le, mul_inv_cancel₀ hpos.ne', Real.rpow_one]
    set r₀ := max (R / 2) (t ^ (-α)⁻¹)
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (half_pos hR) (le_max_left _ _)
    have hr₀_lt : r₀ < R := max_lt (half_lt_self hR) htp_lt
    have hsub : Ioo r₀ R ⊆ Ioo 0 R ∩ {r : ℝ | c < ENNReal.ofReal (r ^ (-α))} := by
      intro r hr; refine ⟨⟨hr₀_pos.trans hr.1, hr.2⟩, ?_⟩
      have hr_gt : t ^ (-α)⁻¹ < r := (le_max_right _ _).trans_lt hr.1
      have ht_lt_r : t < r ^ (-α) := by
        calc t = (t ^ (-α)⁻¹) ^ (-α) := by
              rw [← Real.rpow_mul ht_nn, inv_mul_cancel₀ hpos.ne', Real.rpow_one]
          _ < r ^ (-α) := Real.rpow_lt_rpow (Real.rpow_nonneg ht_nn _) hr_gt hpos
      rw [← ENNReal.ofReal_toReal (lt_trans hlt ENNReal.ofReal_lt_top).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (hr₀_pos.trans hr.1) _)).mpr ht_lt_r
    have hmeas0 : volume (Ioo r₀ R) = 0 := by
      have h0 : (volume.restrict (Ioo 0 R)) {r : ℝ | c < ENNReal.ofReal (r ^ (-α))} = 0 :=
        meas_essSup_lt (f := fun r : ℝ ↦ ENNReal.ofReal (r ^ (-α)))
          (μ := volume.restrict (Ioo 0 R))
      rw [Measure.restrict_apply' hm_Ioo, inter_comm] at h0
      exact measure_mono_null hsub h0
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hmeas0; exact hr₀_lt.not_ge hmeas0

private lemma essSup_Ioo_rpow_neg_eq_top {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    essSup (fun r : ℝ ↦ (ENNReal.ofReal (r ^ α))⁻¹) (volume.restrict (Ioo 0 R)) = ⊤ := by
  have hm_Ioo : MeasurableSet (Ioo (0 : ℝ) R) := measurableSet_Ioo
  have hae : ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      (ENNReal.ofReal (r ^ α))⁻¹ = ENNReal.ofReal (r ^ (-α)) := by
    refine (ae_restrict_mem hm_Ioo).mono fun r hr ↦ ?_
    rw [Real.rpow_neg hr.1.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr.1 _)]
  rw [essSup_congr_ae hae, eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  set M := max (c.toReal + 1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set δ := min (R / 2) (M ^ (-α⁻¹))
  have hδ_pos : 0 < δ := lt_min (half_pos hR) (Real.rpow_pos_of_pos hM_pos _)
  have hδ_lt : δ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have hc_lt_M : c < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hc.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr
      (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _))
  refine hc_lt_M.trans_le ?_
  by_contra hlt
  rw [not_le] at hlt
  have hsub : Ioo 0 δ ⊆
      Ioo 0 R ∩ {r : ℝ | essSup (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-α)))
        (volume.restrict (Ioo 0 R)) < ENNReal.ofReal (r ^ (-α))} := by
    intro r hr
    refine ⟨⟨hr.1, hr.2.trans hδ_lt⟩, hlt.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
    have hr_le : r ≤ M ^ (-α⁻¹) := hr.2.le.trans (min_le_right _ _)
    calc M = (M ^ (-α⁻¹)) ^ (-α) := by
          rw [← Real.rpow_mul hM_pos.le, neg_mul_neg, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ r ^ (-α) := Real.rpow_le_rpow_of_nonpos hr.1 hr_le (neg_nonpos.mpr hα.le)
  have h0 := meas_essSup_lt (f := fun s : ℝ ↦ ENNReal.ofReal (s ^ (-α)))
    (μ := volume.restrict (Ioo 0 R))
  rw [Measure.restrict_apply' hm_Ioo, inter_comm] at h0
  have h0' := measure_mono_null hsub h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h0'
  exact hδ_pos.not_ge h0'

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] [Nontrivial G]

/-- **Outer radial integral for power weights on homogeneous groups** (Eq. (3.14), first factor,
convergent regime $\beta q > Q$): for $R > 0$ and $\beta q > Q$,
$$\int_{\mathbb{G} \setminus \mathbb{B}(0, R)} |y|^{-\beta q}\,dy =
  |\mathfrak{S}| \frac{R^{-\beta q + Q}}{\beta q - Q}.$$ -/
theorem homogeneous_power_outer_integral_eq {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N)
    {q β R : ℝ} (hR : 0 < R) (hβ : HomogeneousGroup.homDim G < β * q) :
    ∫⁻ y in (HomogeneousGroup.closedQuasiBall N R)ᶜ,
        ENNReal.ofReal (N y ^ (-β * q)) ∂HomogeneousGroup.haarMeasure G =
      HomogeneousGroup.quasiSphereMeasure hN Set.univ *
        ENNReal.ofReal (R ^ (-β * q + HomogeneousGroup.homDim G) /
          (β * q - HomogeneousGroup.homDim G)) := by
  have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-β * q))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [HomogeneousGroup.setLIntegral_compl_closedQuasiBall_comp_quasiNorm hN hm hR.le]
  congr 1
  have hcongr : ∫⁻ r in Ioi R,
      ENNReal.ofReal (r ^ (-β * q)) * ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1)) =
      ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (-β * q + HomogeneousGroup.homDim G - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hR.trans hr
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _), ← Real.rpow_add hr0]
    congr 2; ring
  rw [hcongr, lintegral_Ioi_rpow_eq_ofReal_hom hR (by linarith)]
  congr 1
  have hneg : -β * q + HomogeneousGroup.homDim G - 1 + 1 =
      -(β * q - HomogeneousGroup.homDim G) := by ring
  rw [hneg, div_neg, neg_div, neg_neg]
  congr 1; ring

/-- **Divergence of the outer radial integral** when $\beta q \le Q$: for every $R > 0$,
$$\int_{\mathbb{G} \setminus \mathbb{B}(0, R)} |y|^{-\beta q}\,dy = \infty.$$ -/
theorem homogeneous_power_outer_integral_eq_top {N : G → ℝ}
    (hN : HomogeneousGroup.IsHomogQuasiNorm N)
    {q β R : ℝ} (hR : 0 < R) (hβ : β * q ≤ HomogeneousGroup.homDim G) :
    ∫⁻ y in (HomogeneousGroup.closedQuasiBall N R)ᶜ,
        ENNReal.ofReal (N y ^ (-β * q)) ∂HomogeneousGroup.haarMeasure G = ⊤ := by
  have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-β * q))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [HomogeneousGroup.setLIntegral_compl_closedQuasiBall_comp_quasiNorm hN hm hR.le]
  have hcongr : ∫⁻ r in Ioi R,
      ENNReal.ofReal (r ^ (-β * q)) * ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1)) =
      ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (-β * q + HomogeneousGroup.homDim G - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hR.trans hr
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _), ← Real.rpow_add hr0]
    congr 2; ring
  rw [hcongr, lintegral_Ioi_rpow_eq_top_of_ge (by linarith),
    ENNReal.mul_top (HomogeneousGroup.quasiSphereMeasure_univ_pos hN).ne']

/-- **Inner essential supremum for power weights on homogeneous groups** (Eq. (3.14), second
factor, regime $\alpha \le 0$): for $R > 0$ and $\alpha \le 0$,
$$\mathrm{ess\,sup}_{y \in \mathbb{B}(0, R)} |y|^{-\alpha} = R^{-\alpha}.$$ -/
theorem homogeneous_power_inner_essSup_eq {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N)
    {α R : ℝ} (hα : α ≤ 0) (hR : 0 < R) :
    essSup (fun y : G ↦ (ENNReal.ofReal (N y ^ α))⁻¹)
        ((HomogeneousGroup.haarMeasure G).restrict (HomogeneousGroup.closedQuasiBall N R)) =
      ENNReal.ofReal (R ^ (-α)) := by
  have hm : Measurable (fun r : ℝ ↦ (ENNReal.ofReal (r ^ α))⁻¹) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).inv
  have hW : ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      0 < (quasiNormPolarDecomposition hN).radialWeight r :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hr ↦
      quasiNormPolarDecomposition_radialWeight_pos hN hr.1
  rw [HomogeneousGroup.closedQuasiBall_def,
    (quasiNormPolarDecomposition hN).essSup_radial_eq_ball hm R hW,
    essSup_Ioo_rpow_neg_eq_ofReal hα hR]

/-- **Divergence of the inner essential supremum** when $\alpha > 0$: for every $R > 0$,
$$\mathrm{ess\,sup}_{y \in \mathbb{B}(0, R)} |y|^{-\alpha} = \infty.$$ -/
theorem homogeneous_power_inner_essSup_eq_top {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N)
    {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    essSup (fun y : G ↦ (ENNReal.ofReal (N y ^ α))⁻¹)
        ((HomogeneousGroup.haarMeasure G).restrict (HomogeneousGroup.closedQuasiBall N R)) =
      ⊤ := by
  have hm : Measurable (fun r : ℝ ↦ (ENNReal.ofReal (r ^ α))⁻¹) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).inv
  have hW : ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      0 < (quasiNormPolarDecomposition hN).radialWeight r :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hr ↦
      quasiNormPolarDecomposition_radialWeight_pos hN hr.1
  rw [HomogeneousGroup.closedQuasiBall_def,
    (quasiNormPolarDecomposition hN).essSup_radial_eq_ball hm R hW,
    essSup_Ioo_rpow_neg_eq_top hα hR]

/-- **Explicit $R$-slice evaluation** (Eq. (3.15)): for $1 \le q < \infty$, $\beta q > Q$,
$\alpha \le 0$, and every $R > 0$,
$$\left(\int_{\mathbb{G} \setminus \mathbb{B}(0, R)} |y|^{-\beta q}\,dy\right)^{1/q}
  \left(\mathrm{ess\,sup}_{y \in \mathbb{B}(0, R)} |y|^{-\alpha}\right) =
  |\mathfrak{S}|^{1/q} |\beta q - Q|^{-1/q} R^{\frac{Q}{q} - (\alpha + \beta)}.$$ -/
theorem homogeneous_power_endpointConst_slice_eq {N : G → ℝ}
    (hN : HomogeneousGroup.IsHomogQuasiNorm N) {q α β R : ℝ} (hq : 1 ≤ q)
    (hβ : HomogeneousGroup.homDim G < β * q) (hα : α ≤ 0) (hR : 0 < R) :
    (∫⁻ y in {y : G | R < N y}, ENNReal.ofReal (N y ^ (-β * q))
        ∂HomogeneousGroup.haarMeasure G) ^ (1 / q) *
      essSup (fun y : G ↦ (ENNReal.ofReal (N y ^ α))⁻¹)
        ((HomogeneousGroup.haarMeasure G).restrict {y : G | N y ≤ R}) =
      HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q) *
        ENNReal.ofReal ((|β * q - HomogeneousGroup.homDim G| ^ (1 / q))⁻¹ *
          R ^ (HomogeneousGroup.homDim G / q - (α + β))) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hdiff_pos : 0 < β * q - HomogeneousGroup.homDim G := sub_pos.mpr hβ
  have hset1 : {y : G | R < N y} = (HomogeneousGroup.closedQuasiBall N R)ᶜ := by
    ext y; simp [HomogeneousGroup.mem_closedQuasiBall]
  rw [hset1, ← HomogeneousGroup.closedQuasiBall_def,
    homogeneous_power_outer_integral_eq hN hR hβ,
    homogeneous_power_inner_essSup_eq hN hα hR,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le, mul_assoc]
  congr 1
  have hnum_pos : 0 < R ^ (-β * q + HomogeneousGroup.homDim G) := Real.rpow_pos_of_pos hR _
  rw [ENNReal.ofReal_rpow_of_pos (div_pos hnum_pos hdiff_pos),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hnum_pos hdiff_pos).le _)]
  congr 1
  rw [abs_of_pos hdiff_pos, Real.div_rpow hnum_pos.le hdiff_pos.le,
    ← Real.rpow_mul hR.le, div_eq_mul_inv,
    mul_comm _ (((β * q - HomogeneousGroup.homDim G) ^ (1 / q))⁻¹),
    mul_assoc, ← Real.rpow_add hR]
  congr 2
  have hexp : (-β * q + HomogeneousGroup.homDim G) * (1 / q) + -α =
      HomogeneousGroup.homDim G / q - (α + β) := by
    field_simp [hq0.ne']; ring
  exact hexp

/-- **Finiteness characterization of the power-weight endpoint Hardy constant** on a nontrivial
homogeneous Lie group $\mathbb{G}$ of homogeneous dimension $Q$: for $1 \le q < \infty$ and
$\alpha, \beta \in \mathbb{R}$,
$$A < \infty \iff \beta q > Q, \quad \alpha < 0, \quad \text{and} \quad
  \alpha + \beta = \frac{Q}{q}.$$ -/
theorem homogeneous_power_endpointConst_lt_top_iff {N : G → ℝ}
    (hN : HomogeneousGroup.IsHomogQuasiNorm N) {q α β : ℝ} (hq : 1 ≤ q) :
    radialHardyEndpointConst (HomogeneousGroup.haarMeasure G) N q
        (fun x ↦ ENNReal.ofReal (N x ^ (-β * q)))
        (fun x ↦ ENNReal.ofReal (N x ^ α)) < ⊤ ↔
      HomogeneousGroup.homDim G < β * q ∧ α < 0 ∧
        α + β = HomogeneousGroup.homDim G / q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hS_pos : 0 < HomogeneousGroup.quasiSphereMeasure hN Set.univ :=
    HomogeneousGroup.quasiSphereMeasure_univ_pos hN
  have hS_ne_top : HomogeneousGroup.quasiSphereMeasure hN Set.univ ≠ ⊤ :=
    HomogeneousGroup.quasiSphereMeasure_univ_ne_top hN
  constructor
  · intro hfin
    by_cases hβ : HomogeneousGroup.homDim G < β * q
    · by_cases hα : α ≤ 0
      · have heq_sum : α + β = HomogeneousGroup.homDim G / q := by
          by_contra hne
          set δ := HomogeneousGroup.homDim G / q - (α + β)
          have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          have hdiff_pos : 0 < β * q - HomogeneousGroup.homDim G := sub_pos.mpr hβ
          have hcoeff_pos : 0 < (|β * q - HomogeneousGroup.homDim G| ^ (1 / q))⁻¹ :=
            inv_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hdiff_pos.ne') _)
          have hS_rpow_pos : 0 < HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q) :=
            ENNReal.rpow_pos hS_pos hS_ne_top
          have hS_rpow_ne_top : HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q) ≠ ⊤ :=
            (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hq0).le hS_ne_top).ne
          set M := (radialHardyEndpointConst (HomogeneousGroup.haarMeasure G) N q
            (fun x ↦ ENNReal.ofReal (N x ^ (-β * q)))
            (fun x ↦ ENNReal.ofReal (N x ^ α)) /
              (HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q))).toReal + 1
          have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
          set K := M * |β * q - HomogeneousGroup.homDim G| ^ (1 / q) + 1
          have hK_pos : 0 < K := add_pos_of_nonneg_of_pos
            (mul_nonneg hM_pos.le (Real.rpow_nonneg (abs_nonneg _) _)) zero_lt_one
          set R := K ^ δ⁻¹
          have hR_pos : 0 < R := Real.rpow_pos_of_pos hK_pos _
          have hslice := mul_le_radialHardyEndpointConst (HomogeneousGroup.haarMeasure G) N
            (q := q) (u := fun x ↦ ENNReal.ofReal (N x ^ (-β * q)))
            (v := fun x ↦ ENNReal.ofReal (N x ^ α)) hR_pos
          rw [homogeneous_power_endpointConst_slice_eq hN hq hβ hα hR_pos] at hslice
          have hval : (|β * q - HomogeneousGroup.homDim G| ^ (1 / q))⁻¹ * R ^ δ =
              M + (|β * q - HomogeneousGroup.homDim G| ^ (1 / q))⁻¹ := by
            have hRδ : R ^ δ = K := by
              rw [← Real.rpow_mul hK_pos.le, inv_mul_cancel₀ hδ_ne, Real.rpow_one]
            rw [hRδ]
            dsimp only [K]
            rw [mul_add, mul_left_comm ((|β * q - HomogeneousGroup.homDim G| ^ (1 / q))⁻¹) M,
              inv_mul_cancel₀
                (Real.rpow_pos_of_pos (abs_pos.mpr hdiff_pos.ne') _).ne', mul_one, mul_one]
          rw [hval] at hslice
          rw [mul_comm] at hslice
          have hdiv := (ENNReal.le_div_iff_mul_le (Or.inl hS_rpow_pos.ne')
            (Or.inl hS_rpow_ne_top)).mpr hslice
          have hlt_M : radialHardyEndpointConst (HomogeneousGroup.haarMeasure G) N q
              (fun x ↦ ENNReal.ofReal (N x ^ (-β * q)))
              (fun x ↦ ENNReal.ofReal (N x ^ α)) /
                (HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q)) <
              ENNReal.ofReal (M + (|β * q - HomogeneousGroup.homDim G| ^ (1 / q))⁻¹) := by
            have hdiv_lt : radialHardyEndpointConst (HomogeneousGroup.haarMeasure G) N q
                (fun x ↦ ENNReal.ofReal (N x ^ (-β * q)))
                (fun x ↦ ENNReal.ofReal (N x ^ α)) /
                  (HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q)) < ⊤ :=
              ENNReal.div_lt_top hfin.ne hS_rpow_pos.ne'
            rw [← ENNReal.ofReal_toReal hdiv_lt.ne]
            exact (ENNReal.ofReal_lt_ofReal_iff (add_pos hM_pos hcoeff_pos)).mpr (by linarith)
          exact not_le.mpr hlt_M hdiv
        have hα_lt : α < 0 := by
          have hQ : 0 < HomogeneousGroup.homDim G := HomogeneousGroup.homDim_pos (G := G)
          have hβ_pos : 0 < β := by nlinarith
          nlinarith [(div_lt_iff₀ hq0).mpr hβ]
        exact ⟨hβ, hα_lt, heq_sum⟩
      · push Not at hα
        exfalso
        have hslice := mul_le_radialHardyEndpointConst (HomogeneousGroup.haarMeasure G) N
          (q := q) (u := fun x ↦ ENNReal.ofReal (N x ^ (-β * q)))
          (v := fun x ↦ ENNReal.ofReal (N x ^ α)) one_pos
        have hset1 : {y : G | (1 : ℝ) < N y} = (HomogeneousGroup.closedQuasiBall N 1)ᶜ := by
          ext y; simp [HomogeneousGroup.mem_closedQuasiBall]
        rw [hset1, ← HomogeneousGroup.closedQuasiBall_def,
          homogeneous_power_outer_integral_eq hN one_pos hβ,
          homogeneous_power_inner_essSup_eq_top hN hα one_pos] at hslice
        have hpos1 : 0 < (HomogeneousGroup.quasiSphereMeasure hN Set.univ *
            ENNReal.ofReal ((1 : ℝ) ^ (-β * q + HomogeneousGroup.homDim G) /
              (β * q - HomogeneousGroup.homDim G))) ^ (1 / q) :=
          ENNReal.rpow_pos (ENNReal.mul_pos hS_pos.ne' (ENNReal.ofReal_pos.mpr
            (div_pos (Real.rpow_pos_of_pos zero_lt_one _) (sub_pos.mpr hβ))).ne')
            (ENNReal.mul_ne_top hS_ne_top ENNReal.ofReal_ne_top)
        rw [ENNReal.mul_top hpos1.ne'] at hslice
        exact not_lt.mpr hslice hfin
    · push Not at hβ
      exfalso
      have hslice := mul_le_radialHardyEndpointConst (HomogeneousGroup.haarMeasure G) N
        (q := q) (u := fun x ↦ ENNReal.ofReal (N x ^ (-β * q)))
        (v := fun x ↦ ENNReal.ofReal (N x ^ α)) one_pos
      have hset1 : {y : G | (1 : ℝ) < N y} = (HomogeneousGroup.closedQuasiBall N 1)ᶜ := by
        ext y; simp [HomogeneousGroup.mem_closedQuasiBall]
      rw [hset1, homogeneous_power_outer_integral_eq_top hN one_pos hβ,
        ENNReal.top_rpow_of_pos (one_div_pos.mpr hq0)] at hslice
      have hV_pos : 0 < essSup (fun y : G ↦ (ENNReal.ofReal (N y ^ α))⁻¹)
          ((HomogeneousGroup.haarMeasure G).restrict {y : G | N y ≤ 1}) := by
        by_cases hα : α ≤ 0
        · rw [← HomogeneousGroup.closedQuasiBall_def,
            homogeneous_power_inner_essSup_eq hN hα one_pos]
          exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_one _)
        · push Not at hα
          rw [← HomogeneousGroup.closedQuasiBall_def,
            homogeneous_power_inner_essSup_eq_top hN hα one_pos]
          exact ENNReal.zero_lt_top
      rw [ENNReal.top_mul hV_pos.ne'] at hslice
      exact not_lt.mpr hslice hfin
  · rintro ⟨hβ, hα, heq⟩
    have hle : radialHardyEndpointConst (HomogeneousGroup.haarMeasure G) N q
        (fun x ↦ ENNReal.ofReal (N x ^ (-β * q)))
        (fun x ↦ ENNReal.ofReal (N x ^ α)) ≤
        HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q) *
          ENNReal.ofReal ((|β * q - HomogeneousGroup.homDim G| ^ (1 / q))⁻¹) := by
      rw [radialHardyEndpointConst_le_iff]
      intro R hR
      rw [homogeneous_power_endpointConst_slice_eq hN hq hβ hα.le hR, heq, sub_self,
        Real.rpow_zero, mul_one]
    exact hle.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hq0).le hS_ne_top) ENNReal.ofReal_lt_top)

/-- **Exact evaluation of the power-weight endpoint Hardy constant** (Corollary 3.3 best
constant): when $1 \le q < \infty$, $\beta q > Q$, $\alpha < 0$, and $\alpha + \beta = Q / q$,
$$A = |\mathfrak{S}|^{1/q} |\beta q - Q|^{-1/q}.$$ -/
theorem homogeneous_power_endpointConst_eq {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N)
    {q α β : ℝ} (hq : 1 ≤ q) (hβ : HomogeneousGroup.homDim G < β * q) (hα : α < 0)
    (heq : α + β = HomogeneousGroup.homDim G / q) :
    radialHardyEndpointConst (HomogeneousGroup.haarMeasure G) N q
        (fun x ↦ ENNReal.ofReal (N x ^ (-β * q)))
        (fun x ↦ ENNReal.ofReal (N x ^ α)) =
      HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q) *
        ENNReal.ofReal ((|β * q - HomogeneousGroup.homDim G| ^ (1 / q))⁻¹) := by
  refine le_antisymm ?_ ?_
  · rw [radialHardyEndpointConst_le_iff]
    intro R hR
    rw [homogeneous_power_endpointConst_slice_eq hN hq hβ hα.le hR, heq, sub_self,
      Real.rpow_zero, mul_one]
  · have h1 := mul_le_radialHardyEndpointConst (HomogeneousGroup.haarMeasure G) N
      (q := q) (u := fun x ↦ ENNReal.ofReal (N x ^ (-β * q)))
      (v := fun x ↦ ENNReal.ofReal (N x ^ α)) one_pos
    rwa [homogeneous_power_endpointConst_slice_eq hN hq hβ hα.le one_pos, heq, sub_self,
      Real.rpow_zero, mul_one] at h1

private lemma ae_pos_power_weight {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N) (α : ℝ) :
    ∀ᵐ x ∂HomogeneousGroup.haarMeasure G, 0 < ENNReal.ofReal (N x ^ α) := by
  have h1 : ∀ᵐ x ∂HomogeneousGroup.haarMeasure G, x ≠ (1 : G) := by
    rw [ae_iff]; push Not
    exact HomogeneousGroup.haarMeasure_singleton_one_eq_zero (G := G)
  refine h1.mono fun x hx ↦ ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hN.pos_iff.mpr hx) _)

omit [Nontrivial G] in
private lemma aemeasurable_power_weight {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N)
    (γ : ℝ) :
    AEMeasurable (fun x : G ↦ ENNReal.ofReal (N x ^ γ)) (HomogeneousGroup.haarMeasure G) :=
  (ENNReal.measurable_ofReal.comp (hN.measurable.pow_const _)).aemeasurable

/-- **Corollary 3.3** (Eq. (3.16), `main.tex:367-378`, complex-valued `f : G → ℂ` characterization):
for $1 \le q < \infty$ and $\alpha, \beta \in \mathbb{R}$ on a nontrivial homogeneous Lie group
$\mathbb{G}$ of homogeneous dimension $Q$ with quasi-norm $|\cdot|$, the weighted $p = 1$ radial
Hardy inequality holds for all measurable $f : \mathbb{G} \to \mathbb{C}$ if and only if
$$\beta q > Q, \quad \alpha < 0, \quad \text{and} \quad \alpha + \beta = \frac{Q}{q}.$$ -/
theorem corollary3_3_complex_iff {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N)
    {q α β : ℝ} (hq : 1 ≤ q) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : G → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in HomogeneousGroup.closedQuasiBall N (N x),
          f z ∂HomogeneousGroup.haarMeasure G‖ₑ ^ q *
          ENNReal.ofReal (N x ^ (-β * q)) ∂HomogeneousGroup.haarMeasure G) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (N x ^ α) ∂HomogeneousGroup.haarMeasure G) ↔
      HomogeneousGroup.homDim G < β * q ∧ α < 0 ∧
        α + β = HomogeneousGroup.homDim G / q := by
  simp_rw [HomogeneousGroup.closedQuasiBall_def]
  rw [exists_complex_radialHardy_bound_iff (quasiNormPolarDecomposition hN) hq
    (aemeasurable_power_weight hN _) (aemeasurable_power_weight hN _)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact homogeneous_power_endpointConst_lt_top_iff hN hq

/-- **Corollary 3.3** (Eq. (3.16), `main.tex:367-378`, `ℝ≥0∞` characterization):
for $1 \le q < \infty$ and $\alpha, \beta \in \mathbb{R}$, the weighted $p = 1$ radial Hardy
inequality holds for all a.e. measurable $f : \mathbb{G} \to [0, \infty]$ if and only if
$\beta q > Q$, $\alpha < 0$, and $\alpha + \beta = Q / q$. -/
theorem corollary3_3_lintegral_iff {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N)
    {q α β : ℝ} (hq : 1 ≤ q) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : G → ℝ≥0∞, AEMeasurable f (HomogeneousGroup.haarMeasure G) →
      (∫⁻ x, (∫⁻ z in HomogeneousGroup.closedQuasiBall N (N x),
          f z ∂HomogeneousGroup.haarMeasure G) ^ q *
          ENNReal.ofReal (N x ^ (-β * q)) ∂HomogeneousGroup.haarMeasure G) ^ (1 / q) ≤
        C * ∫⁻ x, f x * ENNReal.ofReal (N x ^ α) ∂HomogeneousGroup.haarMeasure G) ↔
      HomogeneousGroup.homDim G < β * q ∧ α < 0 ∧
        α + β = HomogeneousGroup.homDim G / q := by
  simp_rw [HomogeneousGroup.closedQuasiBall_def, ← radialHardyOp_def]
  rw [exists_radialHardyOp_bound_iff (quasiNormPolarDecomposition hN) hq
    (aemeasurable_power_weight hN _) (aemeasurable_power_weight hN _)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact homogeneous_power_endpointConst_lt_top_iff hN hq

/-- **Corollary 3.3, sharp best constant** (complex `f : G → ℂ` form): when $1 \le q < \infty$,
$\beta q > Q$, $\alpha < 0$, and $\alpha + \beta = Q / q$, the sharp best constant (`IsLeast`) in
Eq. (3.16) is
$$C = |\mathfrak{S}|^{1/q} |\beta q - Q|^{-1/q}.$$ -/
theorem corollary3_3_bestConstant_complex {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N)
    {q α β : ℝ} (hq : 1 ≤ q) (hβ : HomogeneousGroup.homDim G < β * q) (hα : α < 0)
    (heq : α + β = HomogeneousGroup.homDim G / q) :
    IsLeast {C : ℝ≥0∞ | ∀ f : G → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in HomogeneousGroup.closedQuasiBall N (N x),
          f z ∂HomogeneousGroup.haarMeasure G‖ₑ ^ q *
          ENNReal.ofReal (N x ^ (-β * q)) ∂HomogeneousGroup.haarMeasure G) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (N x ^ α) ∂HomogeneousGroup.haarMeasure G}
      (HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q) *
        ENNReal.ofReal ((|β * q - HomogeneousGroup.homDim G| ^ (1 / q))⁻¹)) := by
  rw [← homogeneous_power_endpointConst_eq hN hq hβ hα heq]
  simp_rw [HomogeneousGroup.closedQuasiBall_def]
  exact isLeast_radialHardyEndpointConst_complex (quasiNormPolarDecomposition hN) hq
    (aemeasurable_power_weight hN _) (aemeasurable_power_weight hN _)
    (ae_pos_power_weight hN α) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)

/-- **Corollary 3.3, sharp best constant** (`ℝ≥0∞` form): when $1 \le q < \infty$,
$\beta q > Q$, $\alpha < 0$, and $\alpha + \beta = Q / q$, the sharp best constant (`IsLeast`) is
$C = |\mathfrak{S}|^{1/q} |\beta q - Q|^{-1/q}$. -/
theorem corollary3_3_bestConstant {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N)
    {q α β : ℝ} (hq : 1 ≤ q) (hβ : HomogeneousGroup.homDim G < β * q) (hα : α < 0)
    (heq : α + β = HomogeneousGroup.homDim G / q) :
    IsLeast {C : ℝ≥0∞ | ∀ f : G → ℝ≥0∞, Measurable f →
      (∫⁻ x, (∫⁻ z in HomogeneousGroup.closedQuasiBall N (N x),
          f z ∂HomogeneousGroup.haarMeasure G) ^ q *
          ENNReal.ofReal (N x ^ (-β * q)) ∂HomogeneousGroup.haarMeasure G) ^ (1 / q) ≤
        C * ∫⁻ x, f x * ENNReal.ofReal (N x ^ α) ∂HomogeneousGroup.haarMeasure G}
      (HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q) *
        ENNReal.ofReal ((|β * q - HomogeneousGroup.homDim G| ^ (1 / q))⁻¹)) := by
  rw [← homogeneous_power_endpointConst_eq hN hq hβ hα heq]
  simp_rw [HomogeneousGroup.closedQuasiBall_def, ← radialHardyOp_def]
  exact isLeast_radialHardyEndpointConst (quasiNormPolarDecomposition hN) hq
    (aemeasurable_power_weight hN _) (aemeasurable_power_weight hN _)
    (ae_pos_power_weight hN α) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)

end Section3_2a

/-! ### Concrete Witnesses of Corollary 3.3: Euclidean Space & Heisenberg Group -/

section ConcreteWitnesses

/-- **Euclidean instantiation of Corollary 3.3:** on `Multiplicative (Fin d → ℝ)` ($d \ge 1$,
homogeneous dimension $Q = d$) equipped with the Euclidean $\ell^2$ norm, the weighted $p = 1$
radial Hardy inequality holds iff $\beta q > d$, $\alpha < 0$, and $\alpha + \beta = d / q$,
with sharp best constant $C = |\mathfrak{S}_{\ell^2}|^{1/q} |\beta q - d|^{-1/q}$. -/
theorem euclidean_corollary3_3 {d : ℕ} (hd : 0 < d) {q α β : ℝ} (hq : 1 ≤ q) :
    let _ := HomogeneousGroup.nontrivial_multiplicative_pi hd
    let N : Multiplicative (Fin d → ℝ) → ℝ :=
      fun x ↦ ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖
    let hN := HomogeneousGroup.isQuasiNorm_euclideanNorm d
    ((∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : Multiplicative (Fin d → ℝ) → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in HomogeneousGroup.closedQuasiBall N (N x),
          f z ∂HomogeneousGroup.haarMeasure (Multiplicative (Fin d → ℝ))‖ₑ ^ q *
          ENNReal.ofReal (N x ^ (-β * q))
          ∂HomogeneousGroup.haarMeasure (Multiplicative (Fin d → ℝ))) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (N x ^ α)
          ∂HomogeneousGroup.haarMeasure (Multiplicative (Fin d → ℝ))) ↔
      (d : ℝ) < β * q ∧ α < 0 ∧ α + β = (d : ℝ) / q) ∧
    ((d : ℝ) < β * q → α < 0 → α + β = (d : ℝ) / q →
      IsLeast {C : ℝ≥0∞ | ∀ f : Multiplicative (Fin d → ℝ) → ℂ, Measurable f →
        (∫⁻ x, ‖∫ z in HomogeneousGroup.closedQuasiBall N (N x),
            f z ∂HomogeneousGroup.haarMeasure (Multiplicative (Fin d → ℝ))‖ₑ ^ q *
            ENNReal.ofReal (N x ^ (-β * q))
            ∂HomogeneousGroup.haarMeasure (Multiplicative (Fin d → ℝ))) ^ (1 / q) ≤
          C * ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (N x ^ α)
            ∂HomogeneousGroup.haarMeasure (Multiplicative (Fin d → ℝ))}
        (HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q) *
          ENNReal.ofReal ((|β * q - (d : ℝ)| ^ (1 / q))⁻¹))) := by
  let _ := HomogeneousGroup.nontrivial_multiplicative_pi hd
  let hN := HomogeneousGroup.isQuasiNorm_euclideanNorm d
  refine ⟨?_, ?_⟩
  · simpa only [HomogeneousGroup.homDim_multiplicative_pi] using
      corollary3_3_complex_iff hN hq (α := α) (β := β)
  · intro hβ hα heq
    have hβ' : HomogeneousGroup.homDim (Multiplicative (Fin d → ℝ)) < β * q := by
      simpa [HomogeneousGroup.homDim_multiplicative_pi] using hβ
    have heq' : α + β = HomogeneousGroup.homDim (Multiplicative (Fin d → ℝ)) / q := by
      simpa [HomogeneousGroup.homDim_multiplicative_pi] using heq
    simpa only [HomogeneousGroup.homDim_multiplicative_pi] using
      corollary3_3_bestConstant_complex hN hq hβ' hα heq'

/-- **Heisenberg group instantiation of Corollary 3.3:** on the real Heisenberg group
`TauCeti.HeisenbergGroup ℝ` (homogeneous dimension $Q = 4$) equipped with the Korányi gauge
`TauCeti.HeisenbergGroup.koranyiNorm`, the weighted $p = 1$ radial Hardy inequality holds iff
$\beta q > 4$, $\alpha < 0$, and $\alpha + \beta = 4 / q$, with sharp best constant
$C = |\mathfrak{S}_{\mathrm{K}}|^{1/q} |\beta q - 4|^{-1/q}$. -/
theorem heisenberg_corollary3_3 {q α β : ℝ} (hq : 1 ≤ q) :
    let _ := HomogeneousGroup.nontrivial_heisenberg
    let N := TauCeti.HeisenbergGroup.koranyiNorm
    let hN := HomogeneousGroup.isQuasiNorm_koranyiNorm
    ((∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : TauCeti.HeisenbergGroup ℝ → ℂ, Measurable f →
      (∫⁻ x, ‖∫ z in HomogeneousGroup.closedQuasiBall N (N x),
          f z ∂HomogeneousGroup.haarMeasure (TauCeti.HeisenbergGroup ℝ)‖ₑ ^ q *
          ENNReal.ofReal (N x ^ (-β * q))
          ∂HomogeneousGroup.haarMeasure (TauCeti.HeisenbergGroup ℝ)) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (N x ^ α)
          ∂HomogeneousGroup.haarMeasure (TauCeti.HeisenbergGroup ℝ)) ↔
      (4 : ℝ) < β * q ∧ α < 0 ∧ α + β = (4 : ℝ) / q) ∧
    ((4 : ℝ) < β * q → α < 0 → α + β = (4 : ℝ) / q →
      IsLeast {C : ℝ≥0∞ | ∀ f : TauCeti.HeisenbergGroup ℝ → ℂ, Measurable f →
        (∫⁻ x, ‖∫ z in HomogeneousGroup.closedQuasiBall N (N x),
            f z ∂HomogeneousGroup.haarMeasure (TauCeti.HeisenbergGroup ℝ)‖ₑ ^ q *
            ENNReal.ofReal (N x ^ (-β * q))
            ∂HomogeneousGroup.haarMeasure (TauCeti.HeisenbergGroup ℝ)) ^ (1 / q) ≤
          C * ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (N x ^ α)
            ∂HomogeneousGroup.haarMeasure (TauCeti.HeisenbergGroup ℝ)}
        (HomogeneousGroup.quasiSphereMeasure hN Set.univ ^ (1 / q) *
          ENNReal.ofReal ((|β * q - (4 : ℝ)| ^ (1 / q))⁻¹))) := by
  let _ := HomogeneousGroup.nontrivial_heisenberg
  let hN := HomogeneousGroup.isQuasiNorm_koranyiNorm
  refine ⟨?_, ?_⟩
  · simpa only [HomogeneousGroup.homDim_heisenberg] using
      corollary3_3_complex_iff hN hq (α := α) (β := β)
  · intro hβ hα heq
    have hβ' : HomogeneousGroup.homDim (TauCeti.HeisenbergGroup ℝ) < β * q := by
      simpa [HomogeneousGroup.homDim_heisenberg] using hβ
    have heq' : α + β = HomogeneousGroup.homDim (TauCeti.HeisenbergGroup ℝ) / q := by
      simpa [HomogeneousGroup.homDim_heisenberg] using heq
    simpa only [HomogeneousGroup.homDim_heisenberg] using
      corollary3_3_bestConstant_complex hN hq hβ' hα heq'

end ConcreteWitnesses

end Papers.arxiv_2212_07236
