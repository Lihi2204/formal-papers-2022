module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "On differential
   inclusions arising from some discontinuous systems", arXiv:2204.11266v2,
   https://arxiv.org/abs/2204.11266. Copyright © 2022–2023 Alexander Fominyh, licensed under CC
   BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Papers.arxiv_2204_11266.Basic
public import Papers.arxiv_2204_11266.VariationalReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Segment

/-!
# Planar and Coordinate Superdifferential Calculus

Formalization of the finite-dimensional superdifferential calculus in Section 6 of Alexander
Fominyh, *"On differential inclusions arising from some discontinuous systems"*
(`arXiv:2204.11266v2`, `sl_m.tex`) under standard Lean axioms, together with counterexamples for
Formalization Note 2.

## Main declarations

* **2D planar superdifferentials (`Planar2DSuperdiff`)**: `h1Planar`, `h1PlanarPsiStar`,
  `abs_h1PlanarPsiStar_eq_one`, `h1PlanarSuperdiff`, `hasSuperdiffAt_h1Planar_of_pos`,
  `sInf_inner_h1PlanarSuperdiff`, `directionalDeriv_h1Planar_of_pos`,
  `hasSuperdiffAt_h1Planar_sq_of_pos`, `hasFDerivAt_h1Planar_sq_of_eq_zero`,
  `hasSuperdiffAt_h1Planar_sq_of_eq_zero`.
* **General $n$-dimensional superdifferentials & Erratum 2 (`GeneralSuperdiff`)**: `HXZ`,
  `coordPsiStar`, `abs_coordPsiStar_eq_one`, `hCoordBaseGrad`, `hCoordTermSet`, `hCoordSuperdiff`,
  `hCoordSqSuperdiff`, `hNormSqSuperdiff`, `hasSuperdiffAt_hCoord`,
  `hasFDerivAt_hCoord_sq_of_eq_zero`, `hasSuperdiffAt_hCoord_sq`, `hasSuperdiffAt_hNormSq`,
  `hCoordSuperdiff_nonempty_isCompact`, `hNormSqMinElem`, `inner_hNormSqMinElem_eq_sInf`,
  `measurable_hNormSqMinElem`, `aestronglyMeasurable_hNormSqMinElem_comp`,
  `norm_hNormSqSuperdiff_le`, `erratum2_literal_formula_false`, `erratum2_zero_locus_not_superdiff`.

## Source correspondence

* Section 6 (`arXiv:2204.11266v2`): finite-dimensional superdifferentials of $h_1$ (2D), $h_i$,
  $h_i^2$, and $h^2$.
* **Formalization Note 2**: `sl_m.tex` (`v2`) already omits the extraneous $x_j$ factor in
  $\overline{\partial}(-\overline{a}_i |x_j| |\psi_i^*|)$, retaining only the omitted
  $h_i(x, z) > 0$ qualifier (`erratum2_zero_locus_not_superdiff`). `hCoordLiteralTermSet`,
  `hCoordLiteralSuperdiff`, and `erratum2_literal_formula_false` are preserved as a formal check
  against the earlier `x_j`-scaled variant.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2204_11266

/-! ### Shared Private Helpers -/

section PrivateHelpers

private lemma planar_inner_toLp (u₁ v₁ : EuclideanSpace ℝ (Fin 2)) (u₂ v₂ : ℝ) :
    inner ℝ (WithLp.toLp 2 (u₁, u₂)) (WithLp.toLp 2 (v₁, v₂)) = inner ℝ u₁ v₁ + u₂ * v₂ := by
  simp [WithLp.prod_inner_apply, mul_comm]

private lemma hasSuperdiffAt_congr_of_eventuallyEq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f₁ f₂ : H → ℝ} {S : Set H} {p : H}
    (hS : HasSuperdiffAt f₁ S p) (h_eq : f₁ =ᶠ[𝓝 p] f₂) : HasSuperdiffAt f₂ S p := by
  refine ⟨hS.1, hS.2.1, hS.2.2.1, fun d ↦ ?_⟩
  have hc : Continuous (fun α : ℝ ↦ p + α • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline : Tendsto (fun α : ℝ ↦ p + α • d) (𝓝[>] 0) (𝓝 p) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (hS.2.2.2 d).congr'
    ((hline.eventually h_eq).mono fun α hα ↦ by dsimp only; rw [hα, h_eq.eq_of_nhds])

private lemma singleton_add_convexHull_pair {H : Type*} [AddCommGroup H] [Module ℝ H]
    (w u v : H) : ({w} : Set H) + convexHull ℝ {u, v} = convexHull ℝ {w + u, w + v} := by
  rw [Set.singleton_add]
  simpa only [AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply,
    vadd_eq_add, Set.image_pair] using
    (AffineEquiv.constVAdd ℝ H w).toAffineMap.image_convexHull {u, v}

private lemma finset_sum_mem_finset_sum {H ι : Type*} [AddCommMonoid H]
    (s : Finset ι) {f : ι → H} {S : ι → Set H} (hf : ∀ i ∈ s, f i ∈ S i) :
    (∑ i ∈ s, f i) ∈ ∑ i ∈ s, S i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Set.add_mem_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_mem_of_mem_finset_sum {H ι : Type*} [AddCommMonoid H]
    (s : Finset ι) {S : ι → Set H} {w : H} (hw : w ∈ ∑ i ∈ s, S i) :
    ∃ f : ι → H, (∀ i ∈ s, f i ∈ S i) ∧ w = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero] at hw
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), hw⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw; rcases hw with ⟨u, hu, v, hv, rfl⟩
    obtain ⟨f, hf, rfl⟩ := ih hv
    have hne : ∀ {x y : ι}, x ∈ s → y ∉ s → x ≠ y := fun hx hy h ↦ hy (h ▸ hx)
    refine ⟨Function.update f a u, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simp [hu]
      · rw [Function.update_of_ne (hne his ha)]; exact hf i his
    · rw [Finset.sum_insert ha, Function.update_self]
      congr 1; refine Finset.sum_congr rfl fun i his ↦ ?_
      rw [Function.update_of_ne (hne his ha)]

private lemma finset_sum_nonempty_isCompact {H ι : Type*} [NormedAddCommGroup H]
    (s : Finset ι) {S : ι → Set H}
    (hS : ∀ i ∈ s, (S i).Nonempty ∧ IsCompact (S i)) :
    (∑ i ∈ s, S i).Nonempty ∧ IsCompact (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' := hS a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    exact ⟨ha'.1.add ih'.1, ha'.2.add ih'.2⟩

private lemma hasFDerivAt_sq_zero_of_lipschitz_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {g : H → ℝ} {p : H} {K : ℝ}
    (hg_nn : ∀ q, 0 ≤ g q) (hg0 : g p = 0) (hlip : ∀ q, |g q - g p| ≤ K * ‖q - p‖) :
    HasFDerivAt (fun q ↦ g q ^ 2) (0 : H →L[ℝ] ℝ) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
    Metric.eventually_nhds_iff.mpr ⟨c / (K ^ 2 + 1), by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hgh : g (p + h) ≤ K * ‖h‖ := by
    have h1 := hlip (p + h)
    rwa [hg0, sub_zero, abs_of_nonneg (hg_nn (p + h)), add_sub_cancel_left] at h1
  have hsq : g (p + h) ^ 2 ≤ K ^ 2 * ‖h‖ ^ 2 :=
    (pow_le_pow_left₀ (hg_nn (p + h)) hgh 2).trans_eq (mul_pow K ‖h‖ 2)
  have h1 : K ^ 2 * ‖h‖ ≤ c :=
    (mul_le_mul_of_nonneg_left hh.le (sq_nonneg K)).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  have hbound : K ^ 2 * ‖h‖ ^ 2 ≤ c * ‖h‖ :=
    (by ring : K ^ 2 * ‖h‖ ^ 2 = (K ^ 2 * ‖h‖) * ‖h‖) ▸
      mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
  simpa [hg0, Real.norm_eq_abs] using hsq.trans hbound

private lemma sInf_inner_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S₁ S₂ : Set H} (h1_ne : S₁.Nonempty) (h1_cpt : IsCompact S₁)
    (h2_ne : S₂.Nonempty) (h2_cpt : IsCompact S₂) (d : H) :
    sInf ((fun w ↦ inner ℝ w d) '' (S₁ + S₂)) =
      sInf ((fun w ↦ inner ℝ w d) '' S₁) + sInf ((fun w ↦ inner ℝ w d) '' S₂) := by
  have hcont : Continuous (fun w : H ↦ inner ℝ w d) :=
    (continuous_id : Continuous (fun w : H ↦ w)).inner continuous_const
  obtain ⟨w₁, hw₁, hmin₁⟩ := h1_cpt.exists_isMinOn h1_ne hcont.continuousOn
  obtain ⟨w₂, hw₂, hmin₂⟩ := h2_cpt.exists_isMinOn h2_ne hcont.continuousOn
  have hl₁ : IsLeast ((fun w ↦ inner ℝ w d) '' S₁) (inner ℝ w₁ d) :=
    ⟨⟨w₁, hw₁, rfl⟩, fun _ ⟨_, hu, hueq⟩ ↦ hueq ▸ hmin₁ hu⟩
  have hl₂ : IsLeast ((fun w ↦ inner ℝ w d) '' S₂) (inner ℝ w₂ d) :=
    ⟨⟨w₂, hw₂, rfl⟩, fun _ ⟨_, hu, hueq⟩ ↦ hueq ▸ hmin₂ hu⟩
  have hl12 : IsLeast ((fun w ↦ inner ℝ w d) '' (S₁ + S₂)) (inner ℝ w₁ d + inner ℝ w₂ d) := by
    refine ⟨⟨w₁ + w₂, Set.add_mem_add hw₁ hw₂, by simp [inner_add_left]⟩, ?_⟩
    rintro _ ⟨_, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩; dsimp only; rw [inner_add_left]
    exact add_le_add (hmin₁ hu₁) (hmin₂ hu₂)
  rw [hl12.csInf_eq, hl₁.csInf_eq, hl₂.csInf_eq]

private lemma sInf_inner_finset_sum {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : Finset ι) {S : ι → Set H}
    (hS : ∀ i ∈ s, (S i).Nonempty ∧ IsCompact (S i)) (d : H) :
    sInf ((fun w ↦ inner ℝ w d) '' ∑ i ∈ s, S i) =
      ∑ i ∈ s, sInf ((fun w ↦ inner ℝ w d) '' S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' := hS a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, (S i).Nonempty ∧ IsCompact (S i) :=
      fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    have hsum := finset_sum_nonempty_isCompact s hs'
    rw [Finset.sum_insert ha, sInf_inner_add ha'.1 ha'.2 hsum.1 hsum.2 d,
      Finset.sum_insert ha, ih hs']

private lemma sInf_inner_smul_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} (h_ne : S.Nonempty) (h_cpt : IsCompact S) {c : ℝ} (hc : 0 ≤ c) (d : H) :
    sInf ((fun w ↦ inner ℝ w d) '' (c • S)) = c * sInf ((fun w ↦ inner ℝ w d) '' S) := by
  have hcont : Continuous (fun w : H ↦ inner ℝ w d) :=
    (continuous_id : Continuous (fun w : H ↦ w)).inner continuous_const
  obtain ⟨w₀, hw₀, hmin⟩ := h_cpt.exists_isMinOn h_ne hcont.continuousOn
  have hleast : IsLeast ((fun w ↦ inner ℝ w d) '' S) (inner ℝ w₀ d) :=
    ⟨⟨w₀, hw₀, rfl⟩, fun _ ⟨_, hu, hueq⟩ ↦ hueq ▸ hmin hu⟩
  have hleast_smul : IsLeast ((fun w ↦ inner ℝ w d) '' (c • S)) (c * inner ℝ w₀ d) := by
    refine ⟨⟨c • w₀, Set.smul_mem_smul_set hw₀, real_inner_smul_left w₀ d c⟩, ?_⟩
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; dsimp only; rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hmin hu) hc
  rw [hleast_smul.csInf_eq, hleast.csInf_eq]

end PrivateHelpers

/-! ### 2D Superdifferentiability Along Zero-Coordinate Intervals -/

section Planar2DSuperdiff

/-- Planar 2D coordinate residual
$h_1(x_1, x_2, z_1) = \max\{0, |z_1 - a_1 x_1 - a_2 x_2| - b(|x_1| + |x_2|)\}$
on `WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)`. -/
noncomputable def h1Planar (a₁ a₂ b : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) : ℝ :=
  max 0 (|p.snd - a₁ * p.fst 0 - a₂ * p.fst 1| - b * (|p.fst 0| + |p.fst 1|))

/-- Definitional unfolding of `h1Planar`. -/
theorem h1Planar_def (a₁ a₂ b : ℝ) (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    h1Planar a₁ a₂ b p =
      max 0 (|p.snd - a₁ * p.fst 0 - a₂ * p.fst 1| - b * (|p.fst 0| + |p.fst 1|)) := rfl

/-- Active unit multiplier $\psi_1^*(0, x_2, 0) = \mathrm{sign}(-a_2 x_2) \in \{\pm 1\}$ for
`h1Planar` at $(0, x_2, 0)$ when $h_1(0, x_2, 0) > 0$. -/
noncomputable def h1PlanarPsiStar (a₂ x₂ : ℝ) : ℝ :=
  if 0 < -a₂ * x₂ then 1 else -1

/-- The active multiplier `h1PlanarPsiStar a₂ x₂` has absolute value `1`. -/
@[simp]
theorem abs_h1PlanarPsiStar_eq_one (a₂ x₂ : ℝ) : |h1PlanarPsiStar a₂ x₂| = 1 := by
  rw [h1PlanarPsiStar]; split_ifs <;> norm_num

/-- Explicit superdifferential segment
$\mathrm{co}\{(-a_1 \psi_1^* - b|\psi_1^*|, -a_2 \psi_1^* - b|\psi_1^*|, \psi_1^*),\;
(-a_1 \psi_1^* + b|\psi_1^*|, -a_2 \psi_1^* - b|\psi_1^*|, \psi_1^*)\}$
of `h1Planar a₁ a₂ b` at $((0, x_2), 0)$ when $x_2 > 0$, $b \ge 0$, and $h_1(0, x_2, 0) > 0$. -/
noncomputable def h1PlanarSuperdiff (a₁ a₂ b x₂ : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  let ψ₁ : ℝ := h1PlanarPsiStar a₂ x₂
  convexHull ℝ
    {WithLp.toLp 2 (WithLp.toLp 2 ![-a₁ * ψ₁ - b * |ψ₁|, -a₂ * ψ₁ - b * |ψ₁|], ψ₁),
     WithLp.toLp 2 (WithLp.toLp 2 ![-a₁ * ψ₁ + b * |ψ₁|, -a₂ * ψ₁ - b * |ψ₁|], ψ₁)}

/-- Definitional unfolding of `h1PlanarSuperdiff`. -/
theorem h1PlanarSuperdiff_def (a₁ a₂ b x₂ : ℝ) :
    h1PlanarSuperdiff a₁ a₂ b x₂ =
      let ψ₁ : ℝ := h1PlanarPsiStar a₂ x₂
      convexHull ℝ
        {WithLp.toLp 2 (WithLp.toLp 2 ![-a₁ * ψ₁ - b * |ψ₁|, -a₂ * ψ₁ - b * |ψ₁|], ψ₁),
         WithLp.toLp 2 (WithLp.toLp 2 ![-a₁ * ψ₁ + b * |ψ₁|, -a₂ * ψ₁ - b * |ψ₁|], ψ₁)} := rfl

/-- Superdifferentiability of `h1Planar a₁ a₂ b` at $p_0 = ((0, x_2), 0)$ when $0 < x_2$,
$0 \le b$, and $0 < \mathrm{h1Planar}\; a_1\; a_2\; b\; p_0$. -/
theorem hasSuperdiffAt_h1Planar_of_pos (a₁ a₂ b x₂ : ℝ) (hx₂ : 0 < x₂) (hb : 0 ≤ b)
    (hpos : 0 < h1Planar a₁ a₂ b (WithLp.toLp 2 (WithLp.toLp 2 ![0, x₂], 0))) :
    HasSuperdiffAt (h1Planar a₁ a₂ b) (h1PlanarSuperdiff a₁ a₂ b x₂)
      (WithLp.toLp 2 (WithLp.toLp 2 ![0, x₂], 0)) := by
  set p₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) := WithLp.toLp 2 (WithLp.toLp 2 ![0, x₂], 0)
  set ψ₁ : ℝ := h1PlanarPsiStar a₂ x₂
  have habs_ψ₁ : |ψ₁| = 1 := abs_h1PlanarPsiStar_eq_one a₂ x₂
  have hinner0 : 0 < |0 - a₁ * 0 - a₂ * x₂| - b * (|0| + |x₂|) := by
    simpa [h1Planar_def, p₀] using hpos
  have ha2_ne : -a₂ * x₂ ≠ 0 := fun h0 ↦ by
    have hle : |0 - a₁ * 0 - a₂ * x₂| - b * (|0| + |x₂|) ≤ 0 := by
      rw [show 0 - a₁ * 0 - a₂ * x₂ = -a₂ * x₂ by ring, h0, abs_zero, abs_of_pos hx₂]; nlinarith
    linarith
  have hψ₁_pos : 0 < ψ₁ * (-a₂ * x₂) := by
    rw [show ψ₁ = h1PlanarPsiStar a₂ x₂ from rfl, h1PlanarPsiStar]; split_ifs with hlt
    · simpa using hlt
    · have hneg : -a₂ * x₂ < 0 := lt_of_le_of_ne (not_lt.mp hlt) ha2_ne; nlinarith
  set wBase : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    WithLp.toLp 2 (WithLp.toLp 2 ![-a₁ * ψ₁, -a₂ * ψ₁ - b * |ψ₁|], ψ₁)
  set e₁ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) := WithLp.toLp 2 (WithLp.toLp 2 ![1, 0], 0)
  have hgrad : HasSuperdiffAt (fun q ↦ inner ℝ wBase q) {wBase} p₀ := by
    have hfd : HasGradientAt (fun q ↦ inner ℝ wBase q) wBase p₀ :=
      (InnerProductSpace.toDual ℝ _ wBase).hasFDerivAt
    exact hasSuperdiffAt_of_hasGradientAt hfd
  have he₁_inner : inner ℝ e₁ p₀ = 0 := by simp [e₁, p₀, PiLp.inner_apply]
  have habs_e₁ : HasSuperdiffAt (fun q ↦ -(b * |ψ₁|) * |inner ℝ e₁ q|)
      (convexHull ℝ {-(b * |ψ₁|) • e₁, (b * |ψ₁|) • e₁}) p₀ := by
    simpa [he₁_inner] using hasSuperdiffAt_neg_abs_inner (mul_nonneg hb (abs_nonneg ψ₁)) e₁ p₀
  have hset_eq : ({wBase} + convexHull ℝ {-(b * |ψ₁|) • e₁, (b * |ψ₁|) • e₁}) =
      h1PlanarSuperdiff a₁ a₂ b x₂ := by
    rw [singleton_add_convexHull_pair, h1PlanarSuperdiff_def]
    have hw1 : wBase + -(b * |ψ₁|) • e₁ =
        WithLp.toLp 2 (WithLp.toLp 2 ![-a₁ * ψ₁ - b * |ψ₁|, -a₂ * ψ₁ - b * |ψ₁|], ψ₁) := by
      rw [WithLp.ext_iff, Prod.ext_iff]; constructor
      · ext i; fin_cases i <;> simp [wBase, e₁]; ring
      · simp [wBase, e₁]
    have hw2 : wBase + (b * |ψ₁|) • e₁ =
        WithLp.toLp 2 (WithLp.toLp 2 ![-a₁ * ψ₁ + b * |ψ₁|, -a₂ * ψ₁ - b * |ψ₁|], ψ₁) := by
      rw [WithLp.ext_iff, Prod.ext_iff]; constructor
      · ext i; fin_cases i <;> simp [wBase, e₁]
      · simp [wBase, e₁]
    rw [hw1, hw2]
  refine hasSuperdiffAt_congr_of_eventuallyEq (hset_eq ▸ hgrad.add habs_e₁) ?_
  have hev1 : ∀ᶠ q in 𝓝 p₀,
      0 < |q.snd - a₁ * q.fst 0 - a₂ * q.fst 1| - b * (|q.fst 0| + |q.fst 1|) :=
    (by fun_prop : Continuous fun q : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      |q.snd - a₁ * q.fst 0 - a₂ * q.fst 1| - b * (|q.fst 0| + |q.fst 1|)).tendsto p₀
      |>.eventually (lt_mem_nhds (by simpa [p₀] using hinner0))
  have hev2 : ∀ᶠ q in 𝓝 p₀, 0 < ψ₁ * (q.snd - a₁ * q.fst 0 - a₂ * q.fst 1) :=
    (by fun_prop : Continuous fun q : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      ψ₁ * (q.snd - a₁ * q.fst 0 - a₂ * q.fst 1)).tendsto p₀
      |>.eventually (lt_mem_nhds (by simpa [p₀] using hψ₁_pos))
  have hev3 : ∀ᶠ q in 𝓝 p₀, 0 < q.fst 1 :=
    (by fun_prop : Continuous fun q : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      q.fst 1).tendsto p₀ |>.eventually (lt_mem_nhds (by simpa [p₀] using hx₂))
  filter_upwards [hev1, hev2, hev3] with q hq1 hq2 hq3
  have habs_lin : |q.snd - a₁ * q.fst 0 - a₂ * q.fst 1| =
      ψ₁ * (q.snd - a₁ * q.fst 0 - a₂ * q.fst 1) := by
    rw [← one_mul |q.snd - a₁ * q.fst 0 - a₂ * q.fst 1|, ← habs_ψ₁, ← abs_mul, abs_of_pos hq2]
  have hwBase_q : inner ℝ wBase q =
      (-a₁ * ψ₁) * q.fst 0 + (-a₂ * ψ₁ - b * |ψ₁|) * q.fst 1 + ψ₁ * q.snd := by
    simp [wBase, PiLp.inner_apply, Fin.sum_univ_two]; ring
  rw [h1Planar_def, max_eq_right hq1.le, habs_lin, abs_of_pos hq3, hwBase_q,
    show inner ℝ e₁ q = q.fst 0 by simp [e₁, PiLp.inner_apply, Fin.sum_univ_two], habs_ψ₁]
  ring

/-- Minimum inner-product formula over `h1PlanarSuperdiff a₁ a₂ b x₂` for any direction $d$. -/
theorem sInf_inner_h1PlanarSuperdiff (a₁ a₂ b x₂ : ℝ) (hb : 0 ≤ b)
    (d : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    sInf ((fun w ↦ inner ℝ w d) '' h1PlanarSuperdiff a₁ a₂ b x₂) =
      let ψ₁ : ℝ := h1PlanarPsiStar a₂ x₂
      d.snd * ψ₁ - a₁ * d.fst 0 * ψ₁ - a₂ * d.fst 1 * ψ₁ -
        b * |d.fst 0| * |ψ₁| - b * d.fst 1 * |ψ₁| := by
  set ψ₁ : ℝ := h1PlanarPsiStar a₂ x₂
  set w₁ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    WithLp.toLp 2 (WithLp.toLp 2 ![-a₁ * ψ₁ - b * |ψ₁|, -a₂ * ψ₁ - b * |ψ₁|], ψ₁)
  set w₂ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    WithLp.toLp 2 (WithLp.toLp 2 ![-a₁ * ψ₁ + b * |ψ₁|, -a₂ * ψ₁ - b * |ψ₁|], ψ₁)
  have hw₁_inner : inner ℝ w₁ d = d.snd * ψ₁ - a₁ * d.fst 0 * ψ₁ - a₂ * d.fst 1 * ψ₁ -
      b * d.fst 0 * |ψ₁| - b * d.fst 1 * |ψ₁| := by
    simp [w₁, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hw₂_inner : inner ℝ w₂ d = d.snd * ψ₁ - a₁ * d.fst 0 * ψ₁ - a₂ * d.fst 1 * ψ₁ +
      b * d.fst 0 * |ψ₁| - b * d.fst 1 * |ψ₁| := by
    simp [w₂, PiLp.inner_apply, Fin.sum_univ_two]; ring
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · rcases le_total 0 (d.fst 0) with hd0 | hd0
    · exact ⟨w₁, subset_convexHull ℝ _ (Set.mem_insert _ _),
        by dsimp only; rw [hw₁_inner, abs_of_nonneg hd0]⟩
    · exact ⟨w₂, subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
        by dsimp only; rw [hw₂_inner, abs_of_nonpos hd0]; ring⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [h1PlanarSuperdiff_def, convexHull_pair, segment_eq_image] at hw
    rcases hw with ⟨t, ht, rfl⟩; dsimp only
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hw₁_inner, hw₂_inner]
    have hbψ : 0 ≤ b * |ψ₁| := mul_nonneg hb (abs_nonneg ψ₁)
    have h1 : -(b * |d.fst 0| * |ψ₁|) ≤ -(b * d.fst 0 * |ψ₁|) := by
      nlinarith [le_abs_self (d.fst 0)]
    have h2 : -(b * |d.fst 0| * |ψ₁|) ≤ b * d.fst 0 * |ψ₁| := by nlinarith [neg_le_abs (d.fst 0)]
    nlinarith [ht.1, ht.2]

/-- Explicit directional derivative formula (line 622) for `h1Planar a₁ a₂ b` at $((0, x_2), 0)$
when $x_2 > 0$, $b \ge 0$, and $h_1(0, x_2, 0) > 0$. -/
theorem directionalDeriv_h1Planar_of_pos (a₁ a₂ b x₂ : ℝ) (hx₂ : 0 < x₂) (hb : 0 ≤ b)
    (hpos : 0 < h1Planar a₁ a₂ b (WithLp.toLp 2 (WithLp.toLp 2 ![0, x₂], 0)))
    (d : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Tendsto
      (fun α : ℝ ↦
        (h1Planar a₁ a₂ b (WithLp.toLp 2 (WithLp.toLp 2 ![0, x₂], 0) + α • d) -
          h1Planar a₁ a₂ b (WithLp.toLp 2 (WithLp.toLp 2 ![0, x₂], 0))) / α)
      (𝓝[>] 0)
      (𝓝 (let ψ₁ : ℝ := h1PlanarPsiStar a₂ x₂
        d.snd * ψ₁ - a₁ * d.fst 0 * ψ₁ - a₂ * d.fst 1 * ψ₁ -
          b * |d.fst 0| * |ψ₁| - b * d.fst 1 * |ψ₁|)) := by
  have h := (hasSuperdiffAt_h1Planar_of_pos a₁ a₂ b x₂ hx₂ hb hpos).2.2.2 d
  rwa [sInf_inner_h1PlanarSuperdiff a₁ a₂ b x₂ hb d] at h

/-- Superdifferentiability of `h1Planar^2` at $p_0 = ((0, x_2), 0)$ when $x_2 > 0$, $b \ge 0$,
and $h_1(0, x_2, 0) > 0$ (line 625). -/
theorem hasSuperdiffAt_h1Planar_sq_of_pos (a₁ a₂ b x₂ : ℝ) (hx₂ : 0 < x₂) (hb : 0 ≤ b)
    (hpos : 0 < h1Planar a₁ a₂ b (WithLp.toLp 2 (WithLp.toLp 2 ![0, x₂], 0))) :
    HasSuperdiffAt (fun q ↦ h1Planar a₁ a₂ b q ^ 2)
      ((2 * h1Planar a₁ a₂ b (WithLp.toLp 2 (WithLp.toLp 2 ![0, x₂], 0))) •
        h1PlanarSuperdiff a₁ a₂ b x₂)
      (WithLp.toLp 2 (WithLp.toLp 2 ![0, x₂], 0)) :=
  (hasSuperdiffAt_h1Planar_of_pos a₁ a₂ b x₂ hx₂ hb hpos).sq_of_nonneg hpos.le

/-- Fréchet differentiability of `h1Planar^2` with derivative `0` at any point $p$ where
`h1Planar a₁ a₂ b p = 0` (line 627). -/
theorem hasFDerivAt_h1Planar_sq_of_eq_zero (a₁ a₂ b : ℝ)
    {p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)} (hp : h1Planar a₁ a₂ b p = 0) :
    HasFDerivAt (fun q ↦ h1Planar a₁ a₂ b q ^ 2)
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ) p := by
  let f : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ :=
    fun q ↦ |q.snd - a₁ * q.fst 0 - a₂ * q.fst 1| - b * (|q.fst 0| + |q.fst 1|)
  refine hasFDerivAt_sq_zero_of_lipschitz_zero (K := 1 + |a₁| + |a₂| + 2 * |b|)
    (fun q ↦ le_max_left 0 _) hp fun q ↦ ?_
  have hfst : ∀ i : Fin 2, |(q - p).fst i| ≤ ‖q - p‖ := by
    intro i
    have h1 : |(q - p).fst i| ≤ ‖(q - p).fst‖ := by
      simpa [WithLp.sub_fst, PiLp.sub_apply] using PiLp.norm_apply_le (q.fst - p.fst) i
    have h2 : ‖(q - p).fst‖ ≤ ‖q - p‖ := le_of_sq_le_sq
      (by rw [WithLp.prod_norm_sq_eq_of_L2 (q - p)]
          exact le_add_of_nonneg_right (sq_nonneg _))
      (norm_nonneg _)
    exact h1.trans h2
  have hsnd : |(q - p).snd| ≤ ‖q - p‖ := by
    simpa [Real.norm_eq_abs] using le_of_sq_le_sq
      (by rw [WithLp.prod_norm_sq_eq_of_L2 (q - p), WithLp.sub_snd]
          exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
  have h1 : |(|q.snd - a₁ * q.fst 0 - a₂ * q.fst 1| -
      |p.snd - a₁ * p.fst 0 - a₂ * p.fst 1|)| ≤ (1 + |a₁| + |a₂|) * ‖q - p‖ := by
    have htri := abs_abs_sub_abs_le_abs_sub
      (q.snd - a₁ * q.fst 0 - a₂ * q.fst 1) (p.snd - a₁ * p.fst 0 - a₂ * p.fst 1)
    rw [show (q.snd - a₁ * q.fst 0 - a₂ * q.fst 1) - (p.snd - a₁ * p.fst 0 - a₂ * p.fst 1) =
      (q - p).snd - a₁ * (q - p).fst 0 - a₂ * (q - p).fst 1 by simp; ring] at htri
    have ha := abs_sub ((q - p).snd - a₁ * (q - p).fst 0) (a₂ * (q - p).fst 1)
    have hb := abs_sub (q - p).snd (a₁ * (q - p).fst 0)
    have h1' := mul_le_mul_of_nonneg_left (hfst 0) (abs_nonneg a₁)
    have h2' := mul_le_mul_of_nonneg_left (hfst 1) (abs_nonneg a₂)
    rw [abs_mul] at ha hb; linarith [hsnd]
  have h2 : |b * (|q.fst 0| + |q.fst 1|) - b * (|p.fst 0| + |p.fst 1|)| ≤ (2 * |b|) * ‖q - p‖ := by
    rw [← mul_sub, abs_mul]
    have htri0 := abs_abs_sub_abs_le_abs_sub (q.fst 0) (p.fst 0)
    have htri1 := abs_abs_sub_abs_le_abs_sub (q.fst 1) (p.fst 1)
    have hsum : |(|q.fst 0| + |q.fst 1|) - (|p.fst 0| + |p.fst 1|)| ≤ 2 * ‖q - p‖ := by
      rw [show (|q.fst 0| + |q.fst 1|) - (|p.fst 0| + |p.fst 1|) =
        (|q.fst 0| - |p.fst 0|) + (|q.fst 1| - |p.fst 1|) by ring]
      have ha := abs_add_le (|q.fst 0| - |p.fst 0|) (|q.fst 1| - |p.fst 1|)
      simp only [WithLp.sub_fst, PiLp.sub_apply] at ha hfst ⊢; linarith [hfst 0, hfst 1]
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg b)).trans_eq (by ring)
  have hmax : |h1Planar a₁ a₂ b q - h1Planar a₁ a₂ b p| ≤ |f q - f p| := by
    rw [h1Planar_def, h1Planar_def, max_comm 0 (f q), max_comm 0 (f p)]
    exact abs_max_sub_max_le_abs (f q) (f p) 0
  have hf_sub : |f q - f p| ≤ |(|q.snd - a₁ * q.fst 0 - a₂ * q.fst 1| -
      |p.snd - a₁ * p.fst 0 - a₂ * p.fst 1|)| +
      |b * (|q.fst 0| + |q.fst 1|) - b * (|p.fst 0| + |p.fst 1|)| := by
    dsimp only [f]
    rw [show (|q.snd - a₁ * q.fst 0 - a₂ * q.fst 1| - b * (|q.fst 0| + |q.fst 1|)) -
      (|p.snd - a₁ * p.fst 0 - a₂ * p.fst 1| - b * (|p.fst 0| + |p.fst 1|)) =
      (|q.snd - a₁ * q.fst 0 - a₂ * q.fst 1| - |p.snd - a₁ * p.fst 0 - a₂ * p.fst 1|) -
      (b * (|q.fst 0| + |q.fst 1|) - b * (|p.fst 0| + |p.fst 1|)) by ring]
    exact abs_sub _ _
  linarith

/-- Superdifferentiability of `h1Planar^2` with singleton superdifferential `{0}` at any point
$p$ where `h1Planar a₁ a₂ b p = 0` (line 627). -/
theorem hasSuperdiffAt_h1Planar_sq_of_eq_zero (a₁ a₂ b : ℝ)
    {p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)} (hp : h1Planar a₁ a₂ b p = 0) :
    HasSuperdiffAt (fun q ↦ h1Planar a₁ a₂ b q ^ 2) {0} p := by
  have hg : HasGradientAt (fun q ↦ h1Planar a₁ a₂ b q ^ 2) 0 p := by
    have h := hasFDerivAt_h1Planar_sq_of_eq_zero a₁ a₂ b hp
    rwa [← map_zero (InnerProductSpace.toDual ℝ _)] at h
  exact hasSuperdiffAt_of_hasGradientAt hg

end Planar2DSuperdiff

/-! ### General Coordinate and Squared-Residual Superdifferentials -/

section GeneralSuperdiff

/-- Ambient Hilbert product space $\mathbb{R}^n \times \mathbb{R}^n$ equipped with the $\ell^2$
norm and inner product. -/
abbrev HXZ (n : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Active unit multiplier $\psi_i^*(x, z) = \mathrm{sign}(z_i - \langle A_i, x \rangle) \in
\{\pm 1\}$ for coordinate $i$. -/
noncomputable def coordPsiStar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 < z i - inner ℝ (rowVec A i) x then 1 else -1

/-- Definitional unfolding of `coordPsiStar`. -/
theorem coordPsiStar_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) :
    coordPsiStar A i x z = if 0 < z i - inner ℝ (rowVec A i) x then 1 else -1 := rfl

/-- The active multiplier `coordPsiStar A i x z` has absolute value `1`. -/
@[simp]
theorem abs_coordPsiStar_eq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) : |coordPsiStar A i x z| = 1 := by
  rw [coordPsiStar]
  split_ifs <;> norm_num

/-- Smooth base gradient $\psi_i^* \mathbf{e}_{i+n} - \psi_i^* [A_i', \mathbf{0}_n]$ of
$h_i(x, z)$ when $h_i(x, z) > 0$. -/
noncomputable def hCoordBaseGrad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) : HXZ n :=
  WithLp.toLp 2 (-(coordPsiStar A i x z) • rowVec A i,
    (coordPsiStar A i x z) • EuclideanSpace.single i 1)

/-- Definitional unfolding of `hCoordBaseGrad`. -/
theorem hCoordBaseGrad_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) :
    hCoordBaseGrad A i x z =
      WithLp.toLp 2 (-(coordPsiStar A i x z) • rowVec A i,
        (coordPsiStar A i x z) • EuclideanSpace.single i 1) := rfl

/-- $j$-th nonsmooth summand $\overline{\partial}(-c |x_j|)$ in $\mathbb{R}^n \times
\mathbb{R}^n$ matching the `sl_m.tex` (`v2`) formula $\pm c \mathbf{e}_j$ /
$\mathrm{co}\{-c \mathbf{e}_j, c \mathbf{e}_j\}$. -/
noncomputable def hCoordTermSet {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : Set (HXZ n) :=
  let ej : HXZ n := WithLp.toLp 2 (EuclideanSpace.single j 1, 0)
  if 0 < x j then {(-c) • ej}
  else if x j < 0 then {c • ej}
  else convexHull ℝ {(-c) • ej, c • ej}

/-- Definitional unfolding of `hCoordTermSet`. -/
theorem hCoordTermSet_def {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    hCoordTermSet c x j =
      let ej : HXZ n := WithLp.toLp 2 (EuclideanSpace.single j 1, 0)
      if 0 < x j then {(-c) • ej}
      else if x j < 0 then {c • ej}
      else convexHull ℝ {(-c) • ej, c • ej} := rfl

/-- Repaired superdifferential $\overline{\partial} h_i(x, z) \subset \mathbb{R}^n \times
\mathbb{R}^n$ for $h_i(x, z) > 0$. -/
noncomputable def hCoordSuperdiff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) : Set (HXZ n) :=
  if hi : (i : ℕ) < m then
    let idx : Fin m := ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq hi (Nat.min_eq_left hm).symm)
      (Nat.min_le_left m n)⟩
    {hCoordBaseGrad A i x z} + ∑ j : Fin n, hCoordTermSet (aBar idx) x j
  else
    {hCoordBaseGrad A i x z}

/-- Definitional unfolding of `hCoordSuperdiff`. -/
theorem hCoordSuperdiff_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) :
    hCoordSuperdiff hm A aBar i x z =
      if hi : (i : ℕ) < m then
        {hCoordBaseGrad A i x z} + ∑ j : Fin n, hCoordTermSet (aBar ⟨i, hi⟩) x j
      else
        {hCoordBaseGrad A i x z} := rfl

/-- Superdifferential $\overline{\partial}(h_i^2)(x, z) \subset \mathbb{R}^n \times \mathbb{R}^n$:
equal to $\{0\}$ when $h_i(x, z) = 0$ and $2 h_i(x, z) \overline{\partial} h_i(x, z)$ when
$h_i(x, z) > 0$. -/
noncomputable def hCoordSqSuperdiff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) : Set (HXZ n) :=
  if hCoord hm A aBar i x z = 0 then {0}
  else (2 * hCoord hm A aBar i x z) • hCoordSuperdiff hm A aBar i x z

/-- Definitional unfolding of `hCoordSqSuperdiff`. -/
theorem hCoordSqSuperdiff_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) :
    hCoordSqSuperdiff hm A aBar i x z =
      if hCoord hm A aBar i x z = 0 then {0}
      else (2 * hCoord hm A aBar i x z) • hCoordSuperdiff hm A aBar i x z := rfl

/-- Superdifferential $\overline{\partial}(h^2)(x, z) =
\sum_{i=1}^n \overline{\partial}(h_i^2)(x, z)$ on $\mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def hNormSqSuperdiff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x z : EuclideanSpace ℝ (Fin n)) : Set (HXZ n) :=
  ∑ i : Fin n, hCoordSqSuperdiff hm A aBar i x z

/-- Definitional unfolding of `hNormSqSuperdiff`. -/
theorem hNormSqSuperdiff_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (x z : EuclideanSpace ℝ (Fin n)) :
    hNormSqSuperdiff hm A aBar x z = ∑ i : Fin n, hCoordSqSuperdiff hm A aBar i x z := rfl

private lemma continuous_hxz_fst {n : ℕ} :
    Continuous (fun p : HXZ n ↦ p.fst) :=
  (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).continuous

private lemma continuous_hxz_snd {n : ℕ} :
    Continuous (fun p : HXZ n ↦ p.snd) :=
  (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).continuous

/-- Superdifferentiability of $h_i(x, z)$ on $\mathbb{R}^n \times \mathbb{R}^n$ whenever
$\overline{a}_k \ge 0$ for all $k$ and $h_i(x, z) > 0$. -/
theorem hasSuperdiffAt_hCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) (hpos : 0 < hCoord hm A aBar i x z) :
    HasSuperdiffAt (fun p : HXZ n ↦ hCoord hm A aBar i p.fst p.snd)
      (hCoordSuperdiff hm A aBar i x z) (WithLp.toLp 2 (x, z)) := by
  set p₀ : HXZ n := WithLp.toLp 2 (x, z)
  set ψ : ℝ := coordPsiStar A i x z
  have habs_ψ : |ψ| = 1 := abs_coordPsiStar_eq_one A i x z
  have hinner0 : 0 < |z i - inner ℝ (rowVec A i) x| - filippovRadius hm aBar i x := by
    rw [hCoord_def] at hpos; by_contra hle
    rw [max_eq_left (not_lt.mp hle)] at hpos; exact lt_irrefl 0 hpos
  have hr_nn : 0 ≤ filippovRadius hm aBar i x := filippovRadius_nonneg hm haBar i x
  have hdiff_ne : z i - inner ℝ (rowVec A i) x ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hinner0; linarith
  have hψ_pos : 0 < ψ * (z i - inner ℝ (rowVec A i) x) := by
    rw [show ψ = coordPsiStar A i x z from rfl, coordPsiStar]; split_ifs with hlt
    · simpa using hlt
    · have hneg : z i - inner ℝ (rowVec A i) x < 0 := lt_of_le_of_ne (not_lt.mp hlt) hdiff_ne
      nlinarith
  have hgrad : HasSuperdiffAt (fun p : HXZ n ↦ inner ℝ (hCoordBaseGrad A i x z) p)
      {hCoordBaseGrad A i x z} p₀ := by
    have hfd : HasGradientAt (fun p : HXZ n ↦ inner ℝ (hCoordBaseGrad A i x z) p)
        (hCoordBaseGrad A i x z) p₀ :=
      (InnerProductSpace.toDual ℝ (HXZ n) (hCoordBaseGrad A i x z)).hasFDerivAt
    exact hasSuperdiffAt_of_hasGradientAt hfd
  have hcomb : HasSuperdiffAt
      (fun p : HXZ n ↦ inner ℝ (hCoordBaseGrad A i x z) p +
        if hi : (i : ℕ) < m then
          ∑ j : Fin n, -(aBar ⟨i, hi⟩) *
            |inner ℝ (WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0)) p|
        else 0)
      (hCoordSuperdiff hm A aBar i x z) p₀ := by
    by_cases hi : (i : ℕ) < m
    · have hsum_rule : HasSuperdiffAt
          (fun p : HXZ n ↦ ∑ j : Fin n, -(aBar ⟨i, hi⟩) *
            |inner ℝ (WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0)) p|)
          (∑ j : Fin n, hCoordTermSet (aBar ⟨i, hi⟩) x j) p₀ := by
        refine HasSuperdiffAt.finset_sum fun j _ ↦ ?_
        have hj_inner :
            inner ℝ (WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0)) p₀ = x j := by
          simp [p₀, EuclideanSpace.inner_single_left]
        simpa only [hj_inner, hCoordTermSet_def] using hasSuperdiffAt_neg_abs_inner (haBar ⟨i, hi⟩)
          (WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0)) p₀
      simpa only [hCoordSuperdiff_def, dite_eq_left hi] using hgrad.add hsum_rule
    · simpa only [hCoordSuperdiff_def, dite_eq_right hi, add_zero] using hgrad
  refine hasSuperdiffAt_congr_of_eventuallyEq hcomb ?_
  have hev1 : ∀ᶠ p : HXZ n in 𝓝 p₀,
      0 < |p.snd i - inner ℝ (rowVec A i) p.fst| - filippovRadius hm aBar i p.fst :=
    ((((EuclideanSpace.proj i).continuous.comp continuous_hxz_snd).sub
      (continuous_const.inner continuous_hxz_fst)).abs.sub
      ((continuous_filippovRadius hm aBar i).comp continuous_hxz_fst)).tendsto p₀
      |>.eventually (lt_mem_nhds (by simpa [p₀] using hinner0))
  have hev2 : ∀ᶠ p : HXZ n in 𝓝 p₀, 0 < ψ * (p.snd i - inner ℝ (rowVec A i) p.fst) :=
    (continuous_const.mul (((EuclideanSpace.proj i).continuous.comp continuous_hxz_snd).sub
      (continuous_const.inner continuous_hxz_fst))).tendsto p₀
      |>.eventually (lt_mem_nhds (by simpa [p₀] using hψ_pos))
  filter_upwards [hev1, hev2] with p hp1 hp2
  have habs_lin : |p.snd i - inner ℝ (rowVec A i) p.fst| =
      ψ * (p.snd i - inner ℝ (rowVec A i) p.fst) := by
    rw [← one_mul |p.snd i - inner ℝ (rowVec A i) p.fst|, ← habs_ψ, ← abs_mul, abs_of_pos hp2]
  have hbase_p : inner ℝ (hCoordBaseGrad A i x z) p =
      ψ * (p.snd i - inner ℝ (rowVec A i) p.fst) := by
    simp [hCoordBaseGrad_def, WithLp.prod_inner_apply, real_inner_smul_left,
      EuclideanSpace.inner_single_left]; ring
  have hrad_p : -filippovRadius hm aBar i p.fst =
      if hi : (i : ℕ) < m then
        ∑ j : Fin n, -(aBar ⟨i, hi⟩) *
          |inner ℝ (WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0)) p|
      else 0 := by
    rw [filippovRadius_def]; split_ifs with hi
    · rw [l1Norm_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show inner ℝ (WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0)) p = p.fst j by
        simp [WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]]; ring
    · simp
  rw [hCoord_def, max_eq_right hp1.le, habs_lin, sub_eq_add_neg, hbase_p, hrad_p]

/-- Fréchet differentiability of $h_i(x, z)^2$ with derivative `0` at any point $(x, z)$ where
$h_i(x, z) = 0$. -/
theorem hasFDerivAt_hCoord_sq_of_eq_zero {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n))
    (hz : hCoord hm A aBar i x z = 0) :
    HasFDerivAt (fun p : HXZ n ↦ hCoord hm A aBar i p.fst p.snd ^ 2)
      (0 : HXZ n →L[ℝ] ℝ) (WithLp.toLp 2 (x, z)) := by
  obtain ⟨K, hK⟩ := lipschitzWith_hCoord hm A aBar i
  refine hasFDerivAt_sq_zero_of_lipschitz_zero (K := (K : ℝ))
    (fun p ↦ hCoord_nonneg hm A aBar i p.fst p.snd) (by simpa using hz) fun p ↦ ?_
  have hdist := hK.dist_le_mul (p.fst, p.snd) (x, z)
  change |hCoord hm A aBar i p.fst p.snd - hCoord hm A aBar i x z| ≤
    (K : ℝ) * dist (p.fst, p.snd) (x, z) at hdist
  have hprod_le : dist (p.fst, p.snd) (x, z) ≤ ‖p - WithLp.toLp 2 (x, z)‖ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_le_iff]; constructor
    · exact le_of_sq_le_sq (by
        rw [WithLp.prod_norm_sq_eq_of_L2 (p - WithLp.toLp 2 (x, z)), WithLp.sub_fst,
          WithLp.toLp_fst]
        exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
    · exact le_of_sq_le_sq (by
        rw [WithLp.prod_norm_sq_eq_of_L2 (p - WithLp.toLp 2 (x, z)), WithLp.sub_snd,
          WithLp.toLp_snd]
        exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
  exact hdist.trans (mul_le_mul_of_nonneg_left hprod_le K.2)

/-- Superdifferentiability of $h_i(x, z)^2$ at every $(x, z) \in \mathbb{R}^n \times \mathbb{R}^n$
whenever $\overline{a}_k \ge 0$ for all $k$. -/
theorem hasSuperdiffAt_hCoord_sq {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) :
    HasSuperdiffAt (fun p : HXZ n ↦ hCoord hm A aBar i p.fst p.snd ^ 2)
      (hCoordSqSuperdiff hm A aBar i x z) (WithLp.toLp 2 (x, z)) := by
  rw [hCoordSqSuperdiff_def]; split_ifs with hz
  · have hg : HasGradientAt (fun p : HXZ n ↦ hCoord hm A aBar i p.fst p.snd ^ 2) 0
        (WithLp.toLp 2 (x, z)) := by
      have h := hasFDerivAt_hCoord_sq_of_eq_zero hm A aBar i x z hz
      rwa [← map_zero (InnerProductSpace.toDual ℝ (HXZ n))] at h
    exact hasSuperdiffAt_of_hasGradientAt hg
  · have hpos : 0 < hCoord hm A aBar i x z :=
      lt_of_le_of_ne (hCoord_nonneg hm A aBar i x z) (Ne.symm hz)
    exact (hasSuperdiffAt_hCoord hm A haBar i x z hpos).sq_of_nonneg hpos.le

/-- Superdifferentiability of $h^2(x, z) = \sum_{i=1}^n h_i(x, z)^2$ at every $(x, z) \in
\mathbb{R}^n \times \mathbb{R}^n$ whenever $\overline{a}_k \ge 0$ for all $k$. -/
theorem hasSuperdiffAt_hNormSq {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) (x z : EuclideanSpace ℝ (Fin n)) :
    HasSuperdiffAt (fun p : HXZ n ↦ hNormSq hm A aBar p.fst p.snd)
      (hNormSqSuperdiff hm A aBar x z) (WithLp.toLp 2 (x, z)) := by
  rw [show (fun p : HXZ n ↦ hNormSq hm A aBar p.fst p.snd) =
      fun p : HXZ n ↦ ∑ i : Fin n, hCoord hm A aBar i p.fst p.snd ^ 2 from
    funext fun p ↦ hNormSq_def hm A aBar p.fst p.snd, hNormSqSuperdiff_def]
  exact HasSuperdiffAt.finset_sum fun i _ ↦ hasSuperdiffAt_hCoord_sq hm A haBar i x z

/-! #### Explicit Measurable Minimizing Selector and Growth Bound for `hNormSqSuperdiff` -/

/-- Explicit minimizing element of `hCoordTermSet c y j` in direction `d₁`. -/
noncomputable def hCoordTermMinElem {n : ℕ} (c : ℝ) (y d₁ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : HXZ n :=
  (if 0 < y j then -c
   else if y j < 0 then c
   else if 0 ≤ d₁ j then -c else c) • WithLp.toLp 2 (EuclideanSpace.single j 1, 0)

/-- Explicit minimizing element of `hCoordSuperdiff hm A aBar i y v` in direction `d₁`. -/
noncomputable def hCoordMinElem {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (y v d₁ : EuclideanSpace ℝ (Fin n)) : HXZ n :=
  if hi : (i : ℕ) < m then
    let idx : Fin m := ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq hi (Nat.min_eq_left hm).symm)
      (Nat.min_le_left m n)⟩
    hCoordBaseGrad A i y v + ∑ j : Fin n, hCoordTermMinElem (aBar idx) y d₁ j
  else
    hCoordBaseGrad A i y v

/-- Explicit minimizing element of `hNormSqSuperdiff hm A aBar y v` in direction `d₁`. -/
noncomputable def hNormSqMinElem {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (y v d₁ : EuclideanSpace ℝ (Fin n)) : HXZ n :=
  ∑ i : Fin n,
    if hCoord hm A aBar i y v = 0 then 0
    else (2 * hCoord hm A aBar i y v) • hCoordMinElem hm A aBar i y v d₁

private lemma hCoordTermMinElem_mem {n : ℕ} (c : ℝ) (y d₁ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : hCoordTermMinElem c y d₁ j ∈ hCoordTermSet c y j := by
  rw [hCoordTermMinElem, hCoordTermSet_def]
  split_ifs
  · exact Set.mem_singleton _
  · exact Set.mem_singleton _
  · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private lemma hCoordMinElem_mem {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (y v d₁ : EuclideanSpace ℝ (Fin n)) :
    hCoordMinElem hm A aBar i y v d₁ ∈ hCoordSuperdiff hm A aBar i y v := by
  rw [hCoordMinElem, hCoordSuperdiff_def]
  split_ifs with hi
  · exact Set.add_mem_add (Set.mem_singleton _)
      (finset_sum_mem_finset_sum Finset.univ fun j _ ↦ hCoordTermMinElem_mem _ y d₁ j)
  · exact Set.mem_singleton _

/-- Membership of `hNormSqMinElem hm A aBar y v d₁` in `hNormSqSuperdiff hm A aBar y v`. -/
theorem hNormSqMinElem_mem {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (y v d₁ : EuclideanSpace ℝ (Fin n)) :
    hNormSqMinElem hm A aBar y v d₁ ∈ hNormSqSuperdiff hm A aBar y v := by
  rw [hNormSqMinElem, hNormSqSuperdiff_def]
  refine finset_sum_mem_finset_sum Finset.univ fun i _ ↦ ?_
  rw [hCoordSqSuperdiff_def]
  split_ifs
  · exact Set.mem_singleton 0
  · exact Set.smul_mem_smul_set (hCoordMinElem_mem hm A aBar i y v d₁)

private lemma hCoordTermSet_nonempty_isCompact {n : ℕ} (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (hCoordTermSet c y j).Nonempty ∧ IsCompact (hCoordTermSet c y j) := by
  rw [hCoordTermSet_def]
  split_ifs
  · exact ⟨Set.singleton_nonempty _, isCompact_singleton⟩
  · exact ⟨Set.singleton_nonempty _, isCompact_singleton⟩
  · set ej : HXZ n := WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0)
    refine ⟨⟨(-c) • ej, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩, ?_⟩
    rw [convexHull_pair, segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

/-- Nonemptiness and compactness of the coordinate superdifferential `hCoordSuperdiff`. -/
theorem hCoordSuperdiff_nonempty_isCompact {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) (i : Fin n)
    (y v : EuclideanSpace ℝ (Fin n)) :
    (hCoordSuperdiff hm A aBar i y v).Nonempty ∧ IsCompact (hCoordSuperdiff hm A aBar i y v) := by
  rw [hCoordSuperdiff_def]
  split_ifs with hi
  · have hsum := finset_sum_nonempty_isCompact (Finset.univ : Finset (Fin n))
      fun j _ ↦ hCoordTermSet_nonempty_isCompact (aBar ⟨i, hi⟩) y j
    exact ⟨(Set.singleton_nonempty _).add hsum.1, isCompact_singleton.add hsum.2⟩
  · exact ⟨Set.singleton_nonempty _, isCompact_singleton⟩

private lemma sInf_inner_neg_abs_pair {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (j : Fin n) (d : HXZ n) :
    let ej : HXZ n := WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0)
    sInf ((fun w ↦ inner ℝ w d) '' convexHull ℝ {(-c) • ej, c • ej}) = -c * |d.fst j| := by
  intro ej
  have hej_d : inner ℝ ej d = d.fst j := by
    simp [ej, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]
  have hleast : IsLeast ((fun w ↦ inner ℝ w d) '' convexHull ℝ {(-c) • ej, c • ej})
      (-c * |d.fst j|) := by
    refine ⟨?_, ?_⟩
    · rcases le_total 0 (d.fst j) with hd | hd
      · exact ⟨(-c) • ej, subset_convexHull ℝ _ (Set.mem_insert _ _),
          by dsimp only; rw [real_inner_smul_left, hej_d, abs_of_nonneg hd]⟩
      · exact ⟨c • ej, subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
          by dsimp only; rw [real_inner_smul_left, hej_d, abs_of_nonpos hd]; ring⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [convexHull_pair, segment_eq_image] at hw; rcases hw with ⟨t, ht, rfl⟩; dsimp only
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hej_d]
      have h1 : -c * |d.fst j| ≤ -c * d.fst j := by nlinarith [le_abs_self (d.fst j)]
      have h2 : -c * |d.fst j| ≤ c * d.fst j := by nlinarith [neg_le_abs (d.fst j)]
      nlinarith [ht.1, ht.2]
  exact hleast.csInf_eq

private lemma inner_hCoordTermMinElem_eq_sInf {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) (d : HXZ n) :
    inner ℝ (hCoordTermMinElem c y d.fst j) d =
      sInf ((fun w ↦ inner ℝ w d) '' hCoordTermSet c y j) := by
  set ej : HXZ n := WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0)
  have hej_d : inner ℝ ej d = d.fst j := by
    simp [ej, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]
  rw [hCoordTermMinElem, hCoordTermSet_def]
  split_ifs with hp hn hd
  · simp
  · simp
  · rw [sInf_inner_neg_abs_pair hc j d, real_inner_smul_left, hej_d, abs_of_nonneg hd]
  · rw [sInf_inner_neg_abs_pair hc j d, real_inner_smul_left, hej_d,
      abs_of_neg (lt_of_not_ge hd)]
    ring

private lemma inner_hCoordMinElem_eq_sInf {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k)
    (i : Fin n) (y v : EuclideanSpace ℝ (Fin n)) (d : HXZ n) :
    inner ℝ (hCoordMinElem hm A aBar i y v d.fst) d =
      sInf ((fun w ↦ inner ℝ w d) '' hCoordSuperdiff hm A aBar i y v) := by
  rw [hCoordMinElem, hCoordSuperdiff_def]; split_ifs with hi
  · have hsum_ne_cpt := finset_sum_nonempty_isCompact (Finset.univ : Finset (Fin n))
      fun j _ ↦ hCoordTermSet_nonempty_isCompact (aBar ⟨i, hi⟩) y j
    have hsum_sInf := sInf_inner_finset_sum (Finset.univ : Finset (Fin n))
      (fun j _ ↦ hCoordTermSet_nonempty_isCompact (aBar ⟨i, hi⟩) y j) d
    rw [sInf_inner_add (Set.singleton_nonempty _) isCompact_singleton hsum_ne_cpt.1 hsum_ne_cpt.2 d,
      hsum_sInf, inner_add_left, sum_inner]
    simp only [Set.image_singleton, csInf_singleton]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
      inner_hCoordTermMinElem_eq_sInf (haBar ⟨i, hi⟩) y j d)
  · simp

/-- Exact minimum inner-product identity for `hNormSqMinElem hm A aBar y v d₁`. -/
theorem inner_hNormSqMinElem_eq_sInf {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k)
    (y v d₁ d₂ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (hNormSqMinElem hm A aBar y v d₁) (WithLp.toLp 2 (d₁, d₂)) =
      sInf ((fun w ↦ inner ℝ w (WithLp.toLp 2 (d₁, d₂))) ''
        hNormSqSuperdiff hm A aBar y v) := by
  set d : HXZ n := WithLp.toLp 2 (d₁, d₂)
  have hsq_ne_cpt : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (hCoordSqSuperdiff hm A aBar i y v).Nonempty ∧
      IsCompact (hCoordSqSuperdiff hm A aBar i y v) := fun i _ ↦ by
    rw [hCoordSqSuperdiff_def]; split_ifs
    · exact ⟨Set.singleton_nonempty 0, isCompact_singleton⟩
    · have hci := hCoordSuperdiff_nonempty_isCompact hm A aBar i y v
      exact ⟨hci.1.smul_set, hci.2.smul _⟩
  rw [hNormSqSuperdiff_def, sInf_inner_finset_sum Finset.univ hsq_ne_cpt d,
    hNormSqMinElem, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hCoordSqSuperdiff_def]; split_ifs
  · simp
  · have hci := hCoordSuperdiff_nonempty_isCompact hm A aBar i y v
    rw [sInf_inner_smul_nonneg hci.1 hci.2
      (mul_nonneg zero_le_two (hCoord_nonneg hm A aBar i y v)) d, real_inner_smul_left,
      ← inner_hCoordMinElem_eq_sInf hm A haBar i y v d]; rfl

/-- Borel measurability of `(y, v, d₁) ↦ hNormSqMinElem hm A aBar y v d₁`. -/
theorem measurable_hNormSqMinElem {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦
      hNormSqMinElem hm A aBar q.1 q.2.1 q.2.2) := by
  let Q := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  have h1 : Measurable (fun q : Q ↦ q.1) := measurable_fst
  have h2 : Measurable (fun q : Q ↦ q.2.1) := measurable_fst.comp measurable_snd
  have h3 : Measurable (fun q : Q ↦ q.2.2) := measurable_snd.comp measurable_snd
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hc_h : Measurable (fun q : Q ↦ hCoord hm A aBar i q.1 q.2.1) :=
    (continuous_hCoord hm A aBar i).measurable.comp (h1.prodMk h2)
  refine Measurable.ite (measurableSet_eq_fun hc_h measurable_const) measurable_const ?_
  have hdiff : Measurable (fun q : Q ↦ q.2.1 i - inner ℝ (rowVec A i) q.1) :=
    ((EuclideanSpace.proj i).continuous.measurable.comp h2).sub
      ((continuous_const.inner continuous_id).measurable.comp h1)
  have hpsi : Measurable (fun q : Q ↦ coordPsiStar A i q.1 q.2.1) :=
    Measurable.ite (measurableSet_lt measurable_const hdiff) measurable_const measurable_const
  have hbase : Measurable (fun q : Q ↦ hCoordBaseGrad A i q.1 q.2.1) :=
    (WithLp.measurable_toLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).comp
      ((hpsi.neg.smul measurable_const).prodMk (hpsi.smul measurable_const))
  have hmin : Measurable (fun q : Q ↦ hCoordMinElem hm A aBar i q.1 q.2.1 q.2.2) := by
    by_cases hi : (i : ℕ) < m
    · simp only [hCoordMinElem, dite_eq_left hi]
      refine hbase.add (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      have hyj : Measurable (fun q : Q ↦ q.1 j) :=
        (EuclideanSpace.proj j).continuous.measurable.comp h1
      have hdj : Measurable (fun q : Q ↦ q.2.2 j) :=
        (EuclideanSpace.proj j).continuous.measurable.comp h3
      have hcoeff : Measurable (fun q : Q ↦
          (if 0 < q.1 j then -(aBar ⟨i, hi⟩)
           else if q.1 j < 0 then aBar ⟨i, hi⟩
           else if 0 ≤ q.2.2 j then -(aBar ⟨i, hi⟩) else aBar ⟨i, hi⟩ : ℝ)) :=
        Measurable.ite (measurableSet_lt measurable_const hyj) measurable_const
          (Measurable.ite (measurableSet_lt hyj measurable_const) measurable_const
            (Measurable.ite (measurableSet_le measurable_const hdj)
              measurable_const measurable_const))
      exact hcoeff.smul measurable_const
    · simp only [hCoordMinElem, dite_eq_right hi]; exact hbase
  exact (measurable_const.mul hc_h).smul hmin

private lemma aestronglyMeasurable_ite {E : Type*} [TopologicalSpace E] {μ : Measure ℝ}
    {P : ℝ → Prop} [DecidablePred P] (hP : MeasurableSet {t | P t})
    {f g : ℝ → E} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun t ↦ if P t then f t else g t) μ :=
  hf.restrict.piecewise hP.nullMeasurableSet hg.restrict

/-- Composition of `hNormSqMinElem` with a.e. strongly measurable curves is a.e. strongly
measurable. -/
theorem aestronglyMeasurable_hNormSqMinElem_comp {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin m → ℝ) {μ : Measure ℝ}
    {y v d : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy : AEStronglyMeasurable y μ) (hv : AEStronglyMeasurable v μ)
    (hd : AEStronglyMeasurable d μ) :
    AEStronglyMeasurable (fun t ↦ hNormSqMinElem hm A aBar (y t) (v t) (d t)) μ := by
  classical
  have hterm : ∀ i : Fin n, AEStronglyMeasurable (fun t ↦
      if hCoord hm A aBar i (y t) (v t) = 0 then (0 : HXZ n)
      else (2 * hCoord hm A aBar i (y t) (v t)) •
        hCoordMinElem hm A aBar i (y t) (v t) (d t)) μ := fun i ↦ by
    have hc_ae : AEStronglyMeasurable (fun t ↦ hCoord hm A aBar i (y t) (v t)) μ :=
      (continuous_hCoord hm A aBar i :
        Continuous (Function.uncurry (hCoord hm A aBar i))).comp_aestronglyMeasurable₂ hy hv
    have hdiff_ae : AEStronglyMeasurable (fun t ↦ v t i - inner ℝ (rowVec A i) (y t)) μ :=
      ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hv).sub
        ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hy)
    let c0 := hc_ae.mk (fun t ↦ hCoord hm A aBar i (y t) (v t))
    let diff0 := hdiff_ae.mk (fun t ↦ v t i - inner ℝ (rowVec A i) (y t))
    have hc0_m : Measurable c0 := hc_ae.stronglyMeasurable_mk.measurable
    have hdiff0_m : Measurable diff0 := hdiff_ae.stronglyMeasurable_mk.measurable
    have hpsi_ae : AEStronglyMeasurable (fun t ↦ coordPsiStar A i (y t) (v t)) μ := by
      have hp0 : AEStronglyMeasurable (fun t ↦ if 0 < diff0 t then (1 : ℝ) else -1) μ :=
        aestronglyMeasurable_ite (measurableSet_lt measurable_const hdiff0_m)
          aestronglyMeasurable_const aestronglyMeasurable_const
      refine hp0.congr ?_
      filter_upwards [hdiff_ae.ae_eq_mk] with t ht
      change (if 0 < hdiff_ae.mk _ t then (1 : ℝ) else -1) =
        if 0 < (v t).ofLp i - ⟪rowVec A i, y t⟫ then 1 else -1
      rw [← ht]
    have hbase_ae : AEStronglyMeasurable (fun t ↦ hCoordBaseGrad A i (y t) (v t)) μ := by
      have hcont : Continuous (Function.uncurry
          (fun a b : EuclideanSpace ℝ (Fin n) ↦ (WithLp.toLp 2 (a, b) : HXZ n))) :=
        (WithLp.homeomorphProd 2 (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))).symm.continuous
      exact hcont.comp_aestronglyMeasurable₂
        (hpsi_ae.neg.smul aestronglyMeasurable_const) (hpsi_ae.smul aestronglyMeasurable_const)
    have hmin_ae :
        AEStronglyMeasurable (fun t ↦ hCoordMinElem hm A aBar i (y t) (v t) (d t)) μ := by
      by_cases hi : (i : ℕ) < m
      · have hsub : ∀ j : Fin n, AEStronglyMeasurable (fun t ↦
            (if 0 < y t j then -(aBar ⟨i, hi⟩)
             else if y t j < 0 then aBar ⟨i, hi⟩
             else if 0 ≤ d t j then -(aBar ⟨i, hi⟩) else aBar ⟨i, hi⟩ : ℝ) •
            (WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0) : HXZ n)) μ := fun j ↦ by
          have hyj_ae : AEStronglyMeasurable (fun t ↦ y t j) μ :=
            (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hy
          have hdj_ae : AEStronglyMeasurable (fun t ↦ d t j) μ :=
            (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hd
          let yj0 := hyj_ae.mk (fun t ↦ y t j)
          let dj0 := hdj_ae.mk (fun t ↦ d t j)
          have hyj0_m : Measurable yj0 := hyj_ae.stronglyMeasurable_mk.measurable
          have hdj0_m : Measurable dj0 := hdj_ae.stronglyMeasurable_mk.measurable
          have hcoeff0 : AEStronglyMeasurable (fun t ↦
              (if 0 < yj0 t then -(aBar ⟨i, hi⟩)
               else if yj0 t < 0 then aBar ⟨i, hi⟩
               else if 0 ≤ dj0 t then -(aBar ⟨i, hi⟩) else aBar ⟨i, hi⟩ : ℝ)) μ :=
            aestronglyMeasurable_ite (measurableSet_lt measurable_const hyj0_m)
              aestronglyMeasurable_const
              (aestronglyMeasurable_ite (measurableSet_lt hyj0_m measurable_const)
                aestronglyMeasurable_const
                (aestronglyMeasurable_ite (measurableSet_le measurable_const hdj0_m)
                  aestronglyMeasurable_const aestronglyMeasurable_const))
          let ej : HXZ n := WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0)
          have hej : AEStronglyMeasurable (fun _ : ℝ ↦ ej) μ := aestronglyMeasurable_const
          refine (hcoeff0.smul hej).congr ?_
          filter_upwards [hyj_ae.ae_eq_mk, hdj_ae.ae_eq_mk] with t h1 h2
          change (if 0 < hyj_ae.mk _ t then -(aBar ⟨i, hi⟩)
            else if hyj_ae.mk _ t < 0 then aBar ⟨i, hi⟩
            else if 0 ≤ hdj_ae.mk _ t then -(aBar ⟨i, hi⟩) else aBar ⟨i, hi⟩ : ℝ) • ej =
            (if 0 < y t j then -(aBar ⟨i, hi⟩)
             else if y t j < 0 then aBar ⟨i, hi⟩
             else if 0 ≤ d t j then -(aBar ⟨i, hi⟩) else aBar ⟨i, hi⟩ : ℝ) • ej
          rw [← h1, ← h2]
        refine (hbase_ae.add (Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ hsub j)).congr
          (Eventually.of_forall fun t ↦ ?_)
        simp only [Pi.add_apply, Finset.sum_apply, hCoordMinElem, dite_eq_left hi]; rfl
      · simp only [hCoordMinElem, dite_eq_right hi]; exact hbase_ae
    have hite0 : AEStronglyMeasurable (fun t ↦ if c0 t = 0 then (0 : HXZ n) else
        (2 * hCoord hm A aBar i (y t) (v t)) • hCoordMinElem hm A aBar i (y t) (v t) (d t)) μ :=
      aestronglyMeasurable_ite (measurableSet_eq_fun hc0_m measurable_const)
        aestronglyMeasurable_const ((aestronglyMeasurable_const.mul hc_ae).smul hmin_ae)
    refine hite0.congr ?_
    filter_upwards [hc_ae.ae_eq_mk] with t ht
    change (if hc_ae.mk _ t = 0 then (0 : HXZ n) else _) =
      (if hCoord hm A aBar i (y t) (v t) = 0 then (0 : HXZ n) else _)
    rw [← ht]
  refine (Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ hterm i).congr
    (Eventually.of_forall fun t ↦ ?_)
  simp only [Finset.sum_apply, hNormSqMinElem]

private lemma norm_euclideanSingle_one_le {n : ℕ} (j : Fin n) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by
  have h1 : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [PiLp.single_apply]
  exact le_of_sq_le_sq (by rw [h1, one_pow]) zero_le_one

private lemma norm_hCoordTermSet_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) {w : HXZ n} (hw : w ∈ hCoordTermSet c y j) :
    ‖w‖ ≤ c := by
  set ej : HXZ n := WithLp.toLp 2 (EuclideanSpace.single j (1 : ℝ), 0)
  have hej_norm : ‖ej‖ ≤ 1 := by
    have hsq : ‖ej‖ ^ 2 ≤ 1 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2 ej, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
        sq (0 : ℝ), mul_zero, add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_euclideanSingle_one_le j) 2
    exact le_of_sq_le_sq hsq zero_le_one
  have hmem_conv : w ∈ convexHull ℝ ({(-c) • ej, c • ej} : Set (HXZ n)) := by
    rw [hCoordTermSet_def] at hw; split_ifs at hw
    · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff] at hw; rw [hw]
      exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact hw
  rw [convexHull_pair, segment_eq_image] at hmem_conv; rcases hmem_conv with ⟨t, ht, rfl⟩
  have hsmul : ∀ {r s : ℝ}, 0 ≤ r → |s| = c → ‖r • (s • ej)‖ ≤ r * c := fun {r s} hr hs ↦ by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr, hs]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hej_norm hc).trans_eq (mul_one c)) hr
  calc ‖(1 - t) • ((-c) • ej) + t • (c • ej)‖
      ≤ ‖(1 - t) • ((-c) • ej)‖ + ‖t • (c • ej)‖ := norm_add_le _ _
    _ ≤ (1 - t) * c + t * c := add_le_add
        (hsmul (sub_nonneg.mpr ht.2) (by rw [abs_neg, abs_of_nonneg hc]))
        (hsmul ht.1 (abs_of_nonneg hc))
    _ = c := by ring

/-- Linear growth bound `‖w‖ ≤ C * (‖x‖ + ‖z‖)` for all `w ∈ hNormSqSuperdiff hm A aBar x z`. -/
theorem norm_hNormSqSuperdiff_le {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {aBar : Fin m → ℝ} (haBar : ∀ k, 0 ≤ aBar k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z : EuclideanSpace ℝ (Fin n),
      ∀ w ∈ hNormSqSuperdiff hm A aBar x z, ‖w‖ ≤ C * (‖x‖ + ‖z‖) := by
  let Mi : Fin n → ℝ := fun i ↦
    (‖rowVec A i‖ + 1) + (if hi : (i : ℕ) < m then (n : ℝ) * aBar ⟨i, hi⟩ else 0)
  have hMi_nn : ∀ i : Fin n, 0 ≤ Mi i := fun i ↦ by
    dsimp only [Mi]; refine add_nonneg (by positivity) ?_
    split_ifs with hi
    · exact mul_nonneg (Nat.cast_nonneg n) (haBar ⟨i, hi⟩)
    · exact le_rfl
  let C : ℝ := ∑ i : Fin n, 2 * Mi i * (‖rowVec A i‖ + 1)
  refine ⟨C, Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg zero_le_two (hMi_nn i)) (by positivity), fun x z w hw ↦ ?_⟩
  rw [hNormSqSuperdiff_def] at hw
  obtain ⟨wi, hwi, rfl⟩ := exists_mem_of_mem_finset_sum Finset.univ hw
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ‖wi i‖ ≤ 2 * Mi i * (‖rowVec A i‖ + 1) * (‖x‖ + ‖z‖) := by
    intro i hi_mem; have hwi_mem := hwi i hi_mem; rw [hCoordSqSuperdiff_def] at hwi_mem
    split_ifs at hwi_mem
    · rw [Set.mem_singleton_iff] at hwi_mem; rw [hwi_mem, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hMi_nn i)) (by positivity))
        (add_nonneg (norm_nonneg x) (norm_nonneg z))
    · rcases hwi_mem with ⟨ui, hui, hwi_eq⟩; rw [← hwi_eq]
      have hbase_norm : ‖hCoordBaseGrad A i x z‖ ≤ ‖rowVec A i‖ + 1 := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [hCoordBaseGrad_def, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst,
          WithLp.toLp_snd, norm_smul, norm_neg, Real.norm_eq_abs, abs_coordPsiStar_eq_one,
          one_mul, norm_smul, Real.norm_eq_abs, abs_coordPsiStar_eq_one, one_mul]
        nlinarith [norm_euclideanSingle_one_le i, norm_nonneg (rowVec A i),
          norm_nonneg (EuclideanSpace.single i (1 : ℝ))]
      have hui_norm : ‖ui‖ ≤ Mi i := by
        rw [hCoordSuperdiff_def] at hui; split_ifs at hui with hi
        · rcases hui with ⟨b0, hb0, s0, hs0, rfl⟩; rw [Set.mem_singleton_iff] at hb0
          obtain ⟨tj, htj, rfl⟩ := exists_mem_of_mem_finset_sum Finset.univ hs0
          have hsum_le : ‖∑ j : Fin n, tj j‖ ≤ (n : ℝ) * aBar ⟨i, hi⟩ :=
            (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj ↦
              norm_hCoordTermSet_le (haBar ⟨i, hi⟩) x j (htj j hj)).trans_eq
              (by simp [Finset.card_univ]))
          calc ‖b0 + ∑ j : Fin n, tj j‖ ≤ ‖b0‖ + ‖∑ j : Fin n, tj j‖ := norm_add_le _ _
            _ ≤ (‖rowVec A i‖ + 1) + (n : ℝ) * aBar ⟨i, hi⟩ := add_le_add (hb0 ▸ hbase_norm) hsum_le
            _ = Mi i := by simp [Mi, hi]
        · rw [Set.mem_singleton_iff] at hui; rw [hui]; exact hbase_norm.trans (by simp [Mi, hi])
      have hcoord_le : hCoord hm A aBar i x z ≤ (‖rowVec A i‖ + 1) * (‖x‖ + ‖z‖) := by
        rw [hCoord_def]
        have hr_nn := filippovRadius_nonneg hm haBar i x
        have habs_le : |z i - inner ℝ (rowVec A i) x| ≤ ‖z‖ + ‖rowVec A i‖ * ‖x‖ :=
          (abs_sub _ _).trans (add_le_add (PiLp.norm_apply_le z i)
            (abs_real_inner_le_norm (rowVec A i) x))
        exact max_le (mul_nonneg (by positivity) (add_nonneg (norm_nonneg x) (norm_nonneg z)))
          (by nlinarith [norm_nonneg x, norm_nonneg z, norm_nonneg (rowVec A i)])
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg zero_le_two (hCoord_nonneg hm A aBar i x z))]
      calc (2 * hCoord hm A aBar i x z) * ‖ui‖
          ≤ (2 * ((‖rowVec A i‖ + 1) * (‖x‖ + ‖z‖))) * Mi i :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcoord_le zero_le_two) hui_norm
              (norm_nonneg ui) (mul_nonneg zero_le_two (mul_nonneg (by positivity)
                (add_nonneg (norm_nonneg x) (norm_nonneg z))))
        _ = 2 * Mi i * (‖rowVec A i‖ + 1) * (‖x‖ + ‖z‖) := by ring
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.sum_mul]))

/-! #### Erratum 2 Counterexamples (Coordinate Superdifferential Display) -/

/-- Variant $j$-th summand containing an extraneous factor of $x_j$ inside each branch (from an
earlier preprint draft; `sl_m.tex` `v2` already omits $x_j$). -/
noncomputable def hCoordLiteralTermSet {n : ℕ} (c xj : ℝ) (j : Fin n) : Set (HXZ n) :=
  let ej : HXZ n := WithLp.toLp 2 (EuclideanSpace.single j 1, 0)
  if 0 < xj then {(-c * xj) • ej}
  else if xj < 0 then {(c * xj) • ej}
  else convexHull ℝ {(-c * xj) • ej, (c * xj) • ej}

/-- Definitional unfolding of `hCoordLiteralTermSet`. -/
theorem hCoordLiteralTermSet_def {n : ℕ} (c xj : ℝ) (j : Fin n) :
    hCoordLiteralTermSet c xj j =
      let ej : HXZ n := WithLp.toLp 2 (EuclideanSpace.single j 1, 0)
      if 0 < xj then {(-c * xj) • ej}
      else if xj < 0 then {(c * xj) • ej}
      else convexHull ℝ {(-c * xj) • ej, (c * xj) • ej} := rfl

/-- Variant superdifferential formula $\overline{\partial} h_i(x, z)$ with an extraneous factor
$x_j$ and without the positivity hypothesis $h_i(x, z) > 0$ (`sl_m.tex` `v2` already omits $x_j$
but retains the omitted $h_i(x, z) > 0$ qualifier). -/
noncomputable def hCoordLiteralSuperdiff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) : Set (HXZ n) :=
  if hi : (i : ℕ) < m then
    let idx : Fin m := ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq hi (Nat.min_eq_left hm).symm)
      (Nat.min_le_left m n)⟩
    {hCoordBaseGrad A i x z} +
      ∑ j : Fin n, hCoordLiteralTermSet (aBar idx * |coordPsiStar A i x z|) (x j) j
  else {hCoordBaseGrad A i x z}

/-- Definitional unfolding of `hCoordLiteralSuperdiff`. -/
theorem hCoordLiteralSuperdiff_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin m → ℝ) (i : Fin n) (x z : EuclideanSpace ℝ (Fin n)) :
    hCoordLiteralSuperdiff hm A aBar i x z =
      if hi : (i : ℕ) < m then
        {hCoordBaseGrad A i x z} +
          ∑ j : Fin n, hCoordLiteralTermSet (aBar ⟨i, hi⟩ * |coordPsiStar A i x z|) (x j) j
      else {hCoordBaseGrad A i x z} := rfl

/-- **Note 2a Counterexample** (for the earlier `x_j`-scaled variant, already omitted in
`sl_m.tex` `v2`): at $n = 2, m = 1$,
$A = \bigl(\begin{smallmatrix} 0 & 2 \\ 0 & 0 \end{smallmatrix}\bigr)$, $\overline{a}_1 = 1$,
$x = (0, 1)$, and $z = (0, 0)$, we have $h_1(x, z) = 1 > 0$, yet `hCoordLiteralSuperdiff` fails
to be a superdifferential of $h_1$ at $(x, z)$ (because $x_1 = 0$ collapses the $j = 1$ segment to
$\{0\}$, giving directional derivative $0$ instead of $-1$ along $d = ((1, 0), (0, 0))$). -/
theorem erratum2_literal_formula_false :
    let hm : 1 ≤ 2 := by decide
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
    let aBar : Fin 1 → ℝ := fun _ ↦ 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let z : EuclideanSpace ℝ (Fin 2) := 0
    0 < hCoord hm A aBar 0 x z ∧
      ¬ HasSuperdiffAt (fun p : HXZ 2 ↦ hCoord hm A aBar 0 p.fst p.snd)
        (hCoordLiteralSuperdiff hm A aBar 0 x z) (WithLp.toLp 2 (x, z)) := by
  intro hm A aBar x z
  have hrow0 : rowVec A 0 = WithLp.toLp 2 ![0, 2] := by ext j; fin_cases j <;> simp [A, rowVec_def]
  have hinn0 : inner ℝ (rowVec A 0) x = 2 := by
    rw [hrow0, PiLp.inner_apply, Fin.sum_univ_two]; simp [x]
  have hrad0 : filippovRadius hm aBar 0 x = 1 := by
    rw [filippovRadius_lt hm aBar (by decide : (0 : ℕ) < 1), l1Norm_def, Fin.sum_univ_two]
    simp [aBar, x]
  have hh0 : hCoord hm A aBar 0 x z = 1 := by rw [hCoord_def, hinn0, hrad0]; norm_num [z]
  refine ⟨by rw [hh0]; exact zero_lt_one, fun hsup ↦ ?_⟩
  have hpsi : coordPsiStar A 0 x z = -1 := by rw [coordPsiStar, hinn0]; simp [z]
  have hterm0 : hCoordLiteralTermSet (aBar (0 : Fin 1) * |coordPsiStar A 0 x z|) (x 0) (0 : Fin 2) =
      {0} := by rw [hCoordLiteralTermSet_def, show x 0 = 0 by simp [x]]; simp
  have hterm1 : hCoordLiteralTermSet (aBar (0 : Fin 1) * |coordPsiStar A 0 x z|) (x 1) (1 : Fin 2) =
      {-WithLp.toLp 2 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ), 0)} := by
    rw [hCoordLiteralTermSet_def, show x 1 = 1 by simp [x]]; simp [hpsi, aBar]
  have hlit_eq : hCoordLiteralSuperdiff hm A aBar 0 x z =
      {WithLp.toLp 2 (WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-1, 0])} := by
    rw [hCoordLiteralSuperdiff_def, dite_eq_left (by decide : ((0 : Fin 2) : ℕ) < 1),
      Fin.sum_univ_two, hterm0, hterm1]
    simp only [Set.singleton_add, Set.image_singleton]
    congr 1; rw [WithLp.ext_iff, Prod.ext_iff]; constructor
    · ext i; fin_cases i <;> simp [hCoordBaseGrad_def, hpsi, hrow0]; ring
    · ext i; fin_cases i <;> simp [hCoordBaseGrad_def, hpsi]
  let d : HXZ 2 := WithLp.toLp 2 (WithLp.toLp 2 ![1, 0], 0)
  have htend := hsup.2.2.2 d
  rw [hlit_eq, show sInf ((fun w ↦ inner ℝ w d) ''
      ({WithLp.toLp 2 (WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-1, 0])} : Set (HXZ 2))) = 0 by
    simp [d, PiLp.inner_apply, Fin.sum_univ_two]] at htend
  have hev : (fun α : ℝ ↦
      (hCoord hm A aBar 0 (WithLp.toLp 2 (x, z) + α • d).fst
        (WithLp.toLp 2 (x, z) + α • d).snd - hCoord hm A aBar 0 x z) / α) =ᶠ[𝓝[>] 0]
      fun _ ↦ (-1 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    have hfst0 : (WithLp.toLp 2 (x, z) + α • d).fst 0 = α := by simp [x, d]
    have hfst1 : (WithLp.toLp 2 (x, z) + α • d).fst 1 = 1 := by simp [x, d]
    have hinn_α : inner ℝ (rowVec A 0) (WithLp.toLp 2 (x, z) + α • d).fst = 2 := by
      rw [hrow0, PiLp.inner_apply, Fin.sum_univ_two, hfst0, hfst1]; simp
    have hrad_α : filippovRadius hm aBar 0 (WithLp.toLp 2 (x, z) + α • d).fst = α + 1 := by
      rw [filippovRadius_lt hm aBar (by decide : (0 : ℕ) < 1), l1Norm_def, Fin.sum_univ_two,
        hfst0, hfst1, abs_of_pos hα.1, abs_of_pos zero_lt_one]; simp [aBar]
    have hh_α : hCoord hm A aBar 0 (WithLp.toLp 2 (x, z) + α • d).fst
        (WithLp.toLp 2 (x, z) + α • d).snd = 1 - α := by
      rw [hCoord_def, show (WithLp.toLp 2 (x, z) + α • d).snd 0 = 0 by simp [z, d],
        hinn_α, hrad_α]
      norm_num [abs_of_neg (by norm_num : (-2 : ℝ) < 0),
        max_eq_right (by linarith [hα.2] : 0 ≤ 2 - (α + 1))]; ring
    rw [hh_α, hh0]; field_simp [hα.1.ne']; ring
  have h01 : (0 : ℝ) = -1 := tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
  norm_num at h01

/-- **Note 2b Counterexample**: the positivity condition $h_i(x, z) > 0$ omitted in the general
Section 6 display of `sl_m.tex` (`v2`) is necessary; at $n = 2, m = 1$,
$A = \bigl(\begin{smallmatrix} 0 & 2 \\ 0 & 0 \end{smallmatrix}\bigr)$, $\overline{a}_1 = 1$,
$x = (0, 0)$, and $z = (0, 0)$, we have $h_1(x, z) = 0$ and $h_1$ is not superdifferentiable
at $(x, z)$ at all. -/
theorem erratum2_zero_locus_not_superdiff :
    let hm : 1 ≤ 2 := by decide
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![0, 0]]
    let aBar : Fin 1 → ℝ := fun _ ↦ 1
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let z : EuclideanSpace ℝ (Fin 2) := 0
    hCoord hm A aBar 0 x z = 0 ∧
      ¬ IsSuperdiffAt (fun p : HXZ 2 ↦ hCoord hm A aBar 0 p.fst p.snd)
        (WithLp.toLp 2 (x, z)) := by
  intro hm A aBar x z
  have hh0 : hCoord hm A aBar 0 x z = 0 := by
    rw [hCoord_def, filippovRadius_lt hm aBar (by decide : (0 : ℕ) < 1)]; simp [x, z]
  refine ⟨hh0, fun ⟨S, hS⟩ ↦ ?_⟩
  obtain ⟨w, hwS⟩ := hS.1
  let d : HXZ 2 := WithLp.toLp 2 (0, WithLp.toLp 2 ![1, 0])
  have hd_val : ∀ {c : ℝ}, c = 1 ∨ c = -1 →
      (fun α : ℝ ↦
        (hCoord hm A aBar 0 (WithLp.toLp 2 (x, z) + α • (c • d)).fst
          (WithLp.toLp 2 (x, z) + α • (c • d)).snd - hCoord hm A aBar 0 x z) / α) =ᶠ[𝓝[>] 0]
        fun _ ↦ (1 : ℝ) := by
    intro c hc
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have habs_c : |c| = 1 := by rcases hc with rfl | rfl <;> simp
    have hh_α : hCoord hm A aBar 0 (WithLp.toLp 2 (x, z) + α • (c • d)).fst
        (WithLp.toLp 2 (x, z) + α • (c • d)).snd = α := by
      rw [hCoord_def, show (WithLp.toLp 2 (x, z) + α • (c • d)).fst = 0 by ext j; simp [x, d],
        filippovRadius_lt hm aBar (by decide : (0 : ℕ) < 1), l1Norm_zero, mul_zero, sub_zero,
        inner_zero_right, sub_zero,
        show (WithLp.toLp 2 (x, z) + α • (c • d)).snd 0 = α * c by simp [z, d],
        abs_mul, abs_of_pos hα, habs_c, mul_one, max_eq_right hα.le]
    rw [hh_α, hh0, sub_zero, div_self hα.ne']
  have hsInf1 : sInf ((fun u ↦ inner ℝ u d) '' S) = 1 :=
    tendsto_nhds_unique (hS.2.2.2 d)
      (tendsto_const_nhds.congr' (by simpa using (hd_val (.inl rfl)).symm))
  have hsInf2 : sInf ((fun u ↦ inner ℝ u (-d)) '' S) = 1 :=
    tendsto_nhds_unique (hS.2.2.2 (-d))
      (tendsto_const_nhds.congr' (by simpa [neg_one_smul] using (hd_val (.inr rfl)).symm))
  have hle1 : 1 ≤ inner ℝ w d :=
    hsInf1 ▸ csInf_le (hS.2.2.1.image (continuous_id.inner continuous_const)).bddBelow ⟨w, hwS, rfl⟩
  have hle2 : 1 ≤ inner ℝ w (-d) :=
    hsInf2 ▸ csInf_le (hS.2.2.1.image (continuous_id.inner continuous_const)).bddBelow ⟨w, hwS, rfl⟩
  rw [inner_neg_right] at hle2; linarith

end GeneralSuperdiff

end Papers.arxiv_2204_11266
