module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, Saurabh
   Verma, "Vector-valued fractal functions: Fractal dimension and Fractional calculus",
   arXiv:2205.00892, https://arxiv.org/abs/2205.00892. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00892.Setup
public import Papers.arxiv_2205_00892.GraphAndMeasureBounds
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Dynamics.IteratedFunctionSystem.DimensionBounds.RandomMeasures
public import PaperLib.MeasureTheory.Geometric.GraphDimension.BoundedVariation
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Riemann–Liouville Fractional Integral of Vector-Valued Fractal Functions

Formalizes Section 4 (lines 893–958) of Manuj Verma, Amit Priyadarshi, and Saurabh Verma,
*"Vector-valued fractal functions: Fractal dimension and Fractional calculus"*
(`arXiv:2205.00892`):

- `rlIntegral` (Section 4, Definition): left-sided Riemann–Liouville fractional integral
  ${}_a\mathfrak{I}^\beta \mathbf{f}$ of order $\beta > 0$ anchored at $a \in \mathbb{R}$ for
  vector-valued maps $\mathbf{f} : \mathbb{R} \to \mathbb{R}^M$, together with its componentwise
  characterization `rlIntegral_apply`.
- `theorem_MT1` (Section 4, Theorem `\ref{MT1}`): invariance of
  $\mathcal{C}([a, b], \mathbb{R}^M) \cap \mathcal{BV}([a, b], \mathbb{R}^M)$ under
  ${}_a\mathfrak{I}^\beta$.
- `remark_4_2` (Section 4, Remark): coordinate graph dimension bounds
  $1 \le \dim_H(G({}_a\mathfrak{I}^\beta f_i)) \le \overline{\dim}_B(G({}_a\mathfrak{I}^\beta f_i))
  \le 2 - \beta$ for $0 < \beta < 1$, and exact vector graph dimension $1$ for $\beta \ge 1$.
- `FIFSetup.rlSetup` and `theorem_4_3` (Section 4, Theorem): ${}_{x_0}\mathfrak{I}^\beta h$ is the
  unique fractal interpolation function of the rescaled IFS with vertical scaling factors
  $a_k^\beta \alpha_k$ and perturbations $Q_k$, carrying a unique invariant Borel probability
  measure $\mu^*$ on $G({}_{x_0}\mathfrak{I}^\beta h)$ (both in the sheared metric $d_0$ and in
  the ambient Euclidean space $\mathbb{R} \times \mathbb{R}^M$, with $\mathrm{supp}(\mu^*) =
  G({}_{x_0}\mathfrak{I}^\beta h)$ whenever $p_k > 0$ for all $k$).
- `example_4_4` (Section 4, Example): explicit fractional integral $t^\beta / \Gamma(\beta + 1)$ of
  $f \equiv 1$ on $[0, 1]$ and mutual singularity ($\mu_1(G(f)) = \mu_2(G(t)) = 1$,
  $\mu_1(G(t)) = \mu_2(G(f)) = 0$) of non-degenerate invariant probability measures on $G(f)$ and
  $G({}_0\mathfrak{I}^1 f)$.

## Main declarations

- `Papers.«arxiv-2205.00892».rlIntegral`
- `Papers.«arxiv-2205.00892».rlIntegral_apply`
- `Papers.«arxiv-2205.00892».theorem_MT1`
- `Papers.«arxiv-2205.00892».remark_4_2`
- `Papers.«arxiv-2205.00892».FIFSetup.rlSetup`
- `Papers.«arxiv-2205.00892».theorem_4_3`
- `Papers.«arxiv-2205.00892».example_4_4`

## Source correspondence

- `main.tex`:
  - Section 4, Definition (lines 897–901): `rlIntegral`, `rlIntegral_apply`.
  - Section 4, Theorem `\label{MT1}` (lines 903–906): `theorem_MT1`.
  - Section 4, Remark (lines 910–916): `remark_4_2`.
  - Section 4, Theorem (lines 920–949): `FIFSetup.rlSetup`, `theorem_4_3`.
  - Section 4, Example (lines 951–956): `example_4_4`.

## Formalization notes

- In Section 4, Example (lines 951–956), the graphs $G(1)$ and $G(t)$ on $[0, 1]$ intersect at the
  single point $(1, 1)$, so arbitrary Borel probability measures supported on $G(1)$ and $G(t)$
  could both equal $\delta_{(1, 1)}$; for non-degenerate IFS invariant probability measures
  ($p_k \in (0, 1)$, matching the surrounding $\mu_*$ vs. $\mu^*$ discussion in line 950), atoms
  have measure zero so $\mu_1(G(t)) = \mu_2(G(1)) = 0$ holds as stated (`example_4_4`).
-/

@[expose] public section

namespace Papers.arxiv_2205_00892

open Dynamics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 4, Definition: Vector-Valued Riemann–Liouville Fractional Integral -/

/-- Left-sided Riemann–Liouville fractional integral ${}_a\mathfrak{I}^\beta \mathbf{f}(t)$ of
order $\beta$ anchored at $a \in \mathbb{R}$ for a vector-valued function
$\mathbf{f} : \mathbb{R} \to \mathbb{R}^M$. -/
noncomputable def rlIntegral {M : ℕ} (β a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin M)) (t : ℝ) :
    EuclideanSpace ℝ (Fin M) :=
  riemannLiouvilleIntegral β a f t

lemma rlIntegral_def {M : ℕ} (β a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin M)) (t : ℝ) :
    rlIntegral β a f t = riemannLiouvilleIntegral β a f t := rfl

@[simp]
lemma rlIntegral_same {M : ℕ} (β a : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin M)) :
    rlIntegral β a f a = 0 :=
  riemannLiouvilleIntegral_same β a f

lemma rlIntegral_of_le {M : ℕ} {β a t : ℝ} (h : t ≤ a) (f : ℝ → EuclideanSpace ℝ (Fin M)) :
    rlIntegral β a f t = 0 :=
  riemannLiouvilleIntegral_of_le h f

/-- Componentwise evaluation of `rlIntegral` on Riemann–Liouville integrable functions. -/
theorem rlIntegral_apply_of_integrable {M : ℕ} {β a t : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin M)}
    (hf : RiemannLiouvilleIntegrable β a f t) (i : Fin M) :
    rlIntegral β a f t i = riemannLiouvilleIntegral β a (fun s ↦ f s i) t := by
  let L : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomm := L.integral_comp_comm hf
  simpa [rlIntegral_def, riemannLiouvilleIntegral_def, L] using hcomm.symm

/-- Componentwise characterization of the vector-valued Riemann–Liouville fractional integral for
$\beta > 0$ and $\mathbf{f}$ continuous on $[a, t]$:
$({}_a\mathfrak{I}^\beta \mathbf{f}(t))_i = {}_a\mathfrak{I}^\beta f_i(t)$. -/
theorem rlIntegral_apply {M : ℕ} {β a t : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin M)}
    (hβ : 0 < β) (hf : ContinuousOn f (Icc a t)) (i : Fin M) :
    rlIntegral β a f t i = riemannLiouvilleIntegral β a (fun s ↦ f s i) t :=
  rlIntegral_apply_of_integrable (ContinuousOn.riemannLiouvilleIntegrable hβ hf) i

/-! ### Section 4, Theorem `MT1`: Continuity and Bounded Variation of `rlIntegral` -/

private lemma eVariationOn_zero_left_ext {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hab : a ≤ b) :
    eVariationOn (fun s ↦ if s ≤ a then (0 : E) else f s - f a) (Iic b) ≤
      eVariationOn f (Icc a b) := by
  let g : ℝ → E := fun s ↦ if s ≤ a then 0 else f s - f a
  refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
  let v : ℕ → ℝ := fun j ↦ max a (u j)
  have hv_mono : Monotone v := fun i j hij ↦ max_le_max le_rfl (hu_mono hij)
  have hv_mem : ∀ j, v j ∈ Icc a b := fun j ↦ ⟨le_max_left _ _, max_le hab (hu_mem j)⟩
  have hterm : ∀ j ∈ Finset.range m,
      edist (g (u (j + 1))) (g (u j)) ≤ edist (f (v (j + 1))) (f (v j)) := fun j _ ↦ by
    dsimp only [g, v]
    by_cases h1 : u (j + 1) ≤ a <;> by_cases h0 : u j ≤ a <;> simp only [h1, h0, ↓reduceIte]
    · rw [max_eq_left h1, max_eq_left h0, edist_self, edist_self]
    · exfalso; exact h0 ((hu_mono (Nat.le_succ j)).trans h1)
    · rw [max_eq_right (le_of_not_ge h1), max_eq_left h0, edist_dist, edist_dist, dist_eq_norm,
        dist_eq_norm, sub_zero]
    · rw [max_eq_right (le_of_not_ge h1), max_eq_right (le_of_not_ge h0), edist_dist, edist_dist,
        dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
  exact (Finset.sum_le_sum hterm).trans (eVariationOn.sum_le hv_mono hv_mem)

private lemma eVariationOn_congr_on {E : Type*} [PseudoEMetricSpace E] {f₁ f₂ : ℝ → E}
    {s : Set ℝ} (h : EqOn f₁ f₂ s) : eVariationOn f₁ s = eVariationOn f₂ s := by
  unfold eVariationOn
  refine iSup_congr fun ⟨m, u, _, hu⟩ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h (hu (i + 1)), h (hu i)]

private lemma eVariationOn_add_le_aux {E : Type*} [NormedAddCommGroup E] (f₁ f₂ : ℝ → E)
    (s : Set ℝ) : eVariationOn (fun t ↦ f₁ t + f₂ t) s ≤ eVariationOn f₁ s + eVariationOn f₂ s := by
  refine iSup_le ?_
  rintro ⟨m, u, hu_mono, hu_mem⟩
  have hterm : ∀ i ∈ Finset.range m,
      edist (f₁ (u (i + 1)) + f₂ (u (i + 1))) (f₁ (u i) + f₂ (u i)) ≤
        edist (f₁ (u (i + 1))) (f₁ (u i)) + edist (f₂ (u (i + 1))) (f₂ (u i)) := fun i _ ↦ by
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, add_sub_add_comm]
    exact norm_add_le _ _
  calc ∑ i ∈ Finset.range m, edist (f₁ (u (i + 1)) + f₂ (u (i + 1))) (f₁ (u i) + f₂ (u i))
      ≤ ∑ i ∈ Finset.range m,
          (edist (f₁ (u (i + 1))) (f₁ (u i)) + edist (f₂ (u (i + 1))) (f₂ (u i))) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range m, edist (f₁ (u (i + 1))) (f₁ (u i))) +
          ∑ i ∈ Finset.range m, edist (f₂ (u (i + 1))) (f₂ (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f₁ s + eVariationOn f₂ s :=
        add_le_add (eVariationOn.sum_le hu_mono hu_mem) (eVariationOn.sum_le hu_mono hu_mem)

private lemma rlIntegral_sub_left_eq_fixed_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β a b t : ℝ} {f : ℝ → E} (ht : t ∈ Icc a b) :
    riemannLiouvilleIntegral β a (fun s ↦ f s - f a) t =
      ∫ u in Ioo 0 (b - a),
        (u ^ (β - 1) / Real.Gamma β) • (if t - u ≤ a then (0 : E) else f (t - u) - f a) := by
  let g : ℝ → E := fun s ↦ if s ≤ a then 0 else f s - f a
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [riemannLiouvilleIntegral_same]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    have hle : a - u ≤ a := by linarith [hu.1]
    simp [hle]
  · have hsub : Ioo 0 (t - a) ⊆ Ioo 0 (b - a) := Ioo_subset_Ioo_right (sub_le_sub_right ht.2 a)
    have hind : (∫ u in Ioo 0 (b - a), (u ^ (β - 1) / Real.Gamma β) • g (t - u)) =
        ∫ u in Ioo 0 (b - a),
          (Ioo 0 (t - a)).indicator (fun u ↦ (u ^ (β - 1) / Real.Gamma β) • (f (t - u) - f a)) u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        by_cases hut : u < t - a
        · have hmem : u ∈ Ioo 0 (t - a) := ⟨hu.1, hut⟩
          have hgt : ¬ t - u ≤ a := by linarith
          simp [g, indicator_of_mem hmem, hgt]
        · have hnot : u ∉ Ioo 0 (t - a) := fun h ↦ hut h.2
          have hle : t - u ≤ a := by linarith
          simp [g, indicator_of_notMem hnot, hle]
    rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ (u ^ (β - 1) / Real.Gamma β) • (f (t - u) - f a)) t (a := a) (b := t)
    simp only [sub_self, sub_sub_cancel] at hcomp
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
      ← intervalIntegral.integral_of_le (sub_pos.mpr hlt).le, ← hcomp]

/-- If $\beta > 0$, $a \le b$, and $\mathbf{f} : \mathbb{R} \to \mathbb{R}^M$ is continuous and of
bounded variation on $[a, b]$, then ${}_a\mathfrak{I}^\beta \mathbf{f}$ is continuous and of
bounded variation on $[a, b]$. -/
theorem boundedVariationOn_rlIntegral {M : ℕ} {β a b : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin M)}
    (hβ : 0 < β) (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b))
    (hf_bv : BoundedVariationOn f (Icc a b)) :
    ContinuousOn (rlIntegral β a f) (Icc a b) ∧
      BoundedVariationOn (rlIntegral β a f) (Icc a b) := by
  refine ⟨continuousOn_riemannLiouvilleIntegral hβ hab hf_cont, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [BoundedVariationOn, Icc_self, eVariationOn.subsingleton _
      (fun _ hx _ hy ↦ (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm)]
    exact ENNReal.zero_ne_top
  · let c_fn : ℝ → EuclideanSpace ℝ (Fin M) := fun _ ↦ f a
    let d_fn : ℝ → EuclideanSpace ℝ (Fin M) := fun s ↦ f s - f a
    have heq_on : EqOn (rlIntegral β a f)
        (fun t ↦ ((t - a) ^ β / Real.Gamma (β + 1)) • f a + rlIntegral β a d_fn t) (Icc a b) := by
      intro t ht
      have h1 : RiemannLiouvilleIntegrable β a c_fn t :=
        ContinuousOn.riemannLiouvilleIntegrable hβ continuousOn_const
      have h2 : RiemannLiouvilleIntegrable β a d_fn t :=
        ContinuousOn.riemannLiouvilleIntegrable hβ
          ((hf_cont.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const)
      have hf_eq : f = c_fn + d_fn := by funext s; simp [c_fn, d_fn]
      calc rlIntegral β a f t
          = riemannLiouvilleIntegral β a (c_fn + d_fn) t := by rw [rlIntegral_def, hf_eq]
        _ = ((t - a) ^ β / Real.Gamma (β + 1)) • f a + rlIntegral β a d_fn t := by
            rw [riemannLiouvilleIntegral_add h1 h2, riemannLiouvilleIntegral_const hβ ht.1 (f a),
              rlIntegral_def]
    have hbv_const : BoundedVariationOn
        (fun t : ℝ ↦ ((t - a) ^ β / Real.Gamma (β + 1)) • f a) (Icc a b) := by
      let scalar_fn : ℝ → ℝ := fun t ↦ (t - a) ^ β / Real.Gamma (β + 1)
      have hmono : MonotoneOn scalar_fn (Icc a b) := fun x hx y _ hxy ↦
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (sub_le_sub_right hxy a) hβ.le)
          (Real.Gamma_pos_of_pos (by linarith)).le
      have hbdd : ∀ x ∈ Icc a b, |scalar_fn x| ≤ (b - a) ^ β / Real.Gamma (β + 1) := fun x hx ↦ by
        dsimp [scalar_fn]
        rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.1) β)
          (Real.Gamma_pos_of_pos (by linarith)).le)]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (sub_le_sub_right hx.2 a) hβ.le)
          (Real.Gamma_pos_of_pos (by linarith)).le
      have hscalar_bv : BoundedVariationOn scalar_fn (Icc a b) := hmono.boundedVariationOn hbdd
      have hlip : LipschitzWith (‖f a‖₊) (fun r : ℝ ↦ r • f a) :=
        LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm]
          rfl
      exact hlip.comp_boundedVariationOn hscalar_bv
    have hbv_d : BoundedVariationOn (rlIntegral β a d_fn) (Icc a b) := by
      let g : ℝ → EuclideanSpace ℝ (Fin M) := fun s ↦ if s ≤ a then 0 else f s - f a
      let V : ℝ := (eVariationOn f (Icc a b)).toReal
      have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
      have hV_eq : ENNReal.ofReal V = eVariationOn f (Icc a b) := ENNReal.ofReal_toReal hf_bv
      have hg_eq : g = fun s ↦ f (max a s) - f a := by
        funext s; dsimp [g]; split_ifs with hs
        · rw [max_eq_left hs, sub_self]
        · rw [max_eq_right (le_of_not_ge hs)]
      have hg_cont : ContinuousOn g (Iic b) := by
        rw [hg_eq]
        exact (hf_cont.comp (continuousOn_const.sup continuousOn_id)
          fun s hs ↦ ⟨le_max_left a s, max_le hab hs⟩).sub continuousOn_const
      have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
      have hpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (β - 1)) (Ioo 0 (b - a)) := by
        have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 (b - a) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hlt).le).mp h0
      have hdom : IntegrableOn (fun u : ℝ ↦ (V / Real.Gamma β) * u ^ (β - 1)) (Ioo 0 (b - a)) :=
        hpow_int.const_mul _
      have hvar_le : eVariationOn (rlIntegral β a d_fn) (Icc a b) ≤
          ENNReal.ofReal ((V / Real.Gamma β) * ((b - a) ^ β / β)) := by
        refine iSup_le ?_
        rintro ⟨m, t, ht_mono, ht_mem⟩
        have h_int_t : ∀ j, IntegrableOn
            (fun u : ℝ ↦ (u ^ (β - 1) / Real.Gamma β) • g (t j - u)) (Ioo 0 (b - a)) := fun j ↦ by
          obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
          have hdom_B : IntegrableOn
              (fun u : ℝ ↦ ((B + ‖f a‖) / Real.Gamma β) * u ^ (β - 1)) (Ioo 0 (b - a)) :=
            hpow_int.const_mul _
          have hcont_j : ContinuousOn (fun u ↦ (u ^ (β - 1) / Real.Gamma β) • g (t j - u))
              (Ioo 0 (b - a)) := by
            have hc1 : ContinuousOn (fun u : ℝ ↦ u ^ (β - 1) / Real.Gamma β) (Ioo 0 (b - a)) :=
              (ContinuousOn.rpow_const continuousOn_id
                fun u (hu : u ∈ Ioo 0 (b - a)) ↦ Or.inl hu.1.ne').div_const _
            exact hc1.smul (hg_cont.comp (continuousOn_const.sub continuousOn_id)
              fun u hu ↦ mem_Iic.mpr (by linarith [(ht_mem j).2, hu.1]))
          refine hdom_B.mono' (hcont_j.aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hu_pos : 0 < u := hu.1
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu_pos _),
            abs_of_pos hG]
          have hgu : ‖g (t j - u)‖ ≤ B + ‖f a‖ := by
            dsimp [g]
            split_ifs with hle
            · rw [norm_zero]; exact add_nonneg
                ((norm_nonneg (f a)).trans (hB a ⟨le_rfl, hlt.le⟩)) (norm_nonneg _)
            · exact (norm_sub_le _ _).trans (add_le_add
                (hB _ ⟨(not_le.mp hle).le, by linarith [(ht_mem j).2, hu_pos]⟩) le_rfl)
          calc u ^ (β - 1) / Real.Gamma β * ‖g (t j - u)‖
              ≤ u ^ (β - 1) / Real.Gamma β * (B + ‖f a‖) :=
                mul_le_mul_of_nonneg_left hgu
                  (div_nonneg (Real.rpow_pos_of_pos hu_pos _).le hG.le)
            _ = (B + ‖f a‖) / Real.Gamma β * u ^ (β - 1) := by ring
        have h_diff_int : ∀ j, IntegrableOn
            (fun u ↦ (u ^ (β - 1) / Real.Gamma β) * ‖g (t (j + 1) - u) - g (t j - u)‖)
            (Ioo 0 (b - a)) := fun j ↦ by
          refine ((h_int_t (j + 1)).sub (h_int_t j)).norm.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          change ‖(u ^ (β - 1) / Real.Gamma β) • g (t (j + 1) - u) -
              (u ^ (β - 1) / Real.Gamma β) • g (t j - u)‖ = _
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos hu.1 _), abs_of_pos hG]
        have h_sum_int : ∀ k, IntegrableOn
            (fun u ↦ ∑ j ∈ Finset.range k,
              (u ^ (β - 1) / Real.Gamma β) * ‖g (t (j + 1) - u) - g (t j - u)‖)
            (Ioo 0 (b - a)) ∧
            (∑ j ∈ Finset.range k, ∫ u in Ioo 0 (b - a),
              (u ^ (β - 1) / Real.Gamma β) * ‖g (t (j + 1) - u) - g (t j - u)‖) =
            ∫ u in Ioo 0 (b - a), ∑ j ∈ Finset.range k,
              (u ^ (β - 1) / Real.Gamma β) * ‖g (t (j + 1) - u) - g (t j - u)‖ := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            simp only [Finset.sum_range_succ]
            exact ⟨ih.1.add (h_diff_int k), by rw [ih.2, ← integral_add ih.1 (h_diff_int k)]⟩
        have hsum_real : ∑ j ∈ Finset.range m,
            dist (rlIntegral β a d_fn (t (j + 1))) (rlIntegral β a d_fn (t j)) ≤
            (V / Real.Gamma β) * ((b - a) ^ β / β) := by
          have hstep_j : ∀ j ∈ Finset.range m,
              dist (rlIntegral β a d_fn (t (j + 1))) (rlIntegral β a d_fn (t j)) ≤
                ∫ u in Ioo 0 (b - a),
                  (u ^ (β - 1) / Real.Gamma β) * ‖g (t (j + 1) - u) - g (t j - u)‖ := by
            intro j _
            rw [dist_eq_norm, rlIntegral_def, rlIntegral_def,
              rlIntegral_sub_left_eq_fixed_Ioo (ht_mem (j + 1)),
              rlIntegral_sub_left_eq_fixed_Ioo (ht_mem j),
              ← integral_sub (h_int_t (j + 1)) (h_int_t j)]
            refine norm_integral_le_of_norm_le (h_diff_int j) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            change ‖(u ^ (β - 1) / Real.Gamma β) • g (t (j + 1) - u) -
                (u ^ (β - 1) / Real.Gamma β) • g (t j - u)‖ ≤ _
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos hu.1 _), abs_of_pos hG]
          calc ∑ j ∈ Finset.range m,
                dist (rlIntegral β a d_fn (t (j + 1))) (rlIntegral β a d_fn (t j))
              ≤ ∑ j ∈ Finset.range m, ∫ u in Ioo 0 (b - a),
                  (u ^ (β - 1) / Real.Gamma β) * ‖g (t (j + 1) - u) - g (t j - u)‖ :=
                Finset.sum_le_sum hstep_j
            _ = ∫ u in Ioo 0 (b - a), ∑ j ∈ Finset.range m,
                  (u ^ (β - 1) / Real.Gamma β) * ‖g (t (j + 1) - u) - g (t j - u)‖ :=
                (h_sum_int m).2
            _ ≤ ∫ u in Ioo 0 (b - a), (V / Real.Gamma β) * u ^ (β - 1) := by
                refine integral_mono_ae (h_sum_int m).1 hdom ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
                have hu_pos : 0 < u := hu.1
                rw [← Finset.mul_sum]
                have hvar_u : ∑ j ∈ Finset.range m, ‖g (t (j + 1) - u) - g (t j - u)‖ ≤ V := by
                  let z : ℕ → ℝ := fun k ↦ t k - u
                  have hz_mono : Monotone z := fun i j hij ↦ sub_le_sub_right (ht_mono hij) u
                  have hz_mem : ∀ k, z k ∈ Iic b := fun k ↦
                    mem_Iic.mpr (by linarith [(ht_mem k).2, hu_pos])
                  have hed_sum : ENNReal.ofReal
                      (∑ j ∈ Finset.range m, ‖g (t (j + 1) - u) - g (t j - u)‖) ≤
                      ENNReal.ofReal V := by
                    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _, hV_eq]
                    have heq_ed : (∑ j ∈ Finset.range m,
                        ENNReal.ofReal ‖g (t (j + 1) - u) - g (t j - u)‖) =
                        ∑ j ∈ Finset.range m, edist (g (z (j + 1))) (g (z j)) :=
                      Finset.sum_congr rfl fun j _ ↦ by
                        dsimp [z]; rw [edist_dist, dist_eq_norm]
                    rw [heq_ed]
                    exact (eVariationOn.sum_le hz_mono hz_mem).trans
                      (eVariationOn_zero_left_ext hab)
                  exact (ENNReal.ofReal_le_ofReal_iff hV_nn).mp hed_sum
                calc u ^ (β - 1) / Real.Gamma β *
                      ∑ j ∈ Finset.range m, ‖g (t (j + 1) - u) - g (t j - u)‖
                    ≤ u ^ (β - 1) / Real.Gamma β * V :=
                      mul_le_mul_of_nonneg_left hvar_u
                        (div_nonneg (Real.rpow_pos_of_pos hu_pos _).le hG.le)
                  _ = V / Real.Gamma β * u ^ (β - 1) := by ring
            _ = (V / Real.Gamma β) * ((b - a) ^ β / β) := by
                rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
                  ← intervalIntegral.integral_of_le (sub_pos.mpr hlt).le,
                  integral_rpow (Or.inl (by linarith)), sub_add_cancel,
                  Real.zero_rpow hβ.ne', sub_zero]
        calc ∑ j ∈ Finset.range m,
              edist (rlIntegral β a d_fn (t (j + 1))) (rlIntegral β a d_fn (t j))
            = ENNReal.ofReal (∑ j ∈ Finset.range m,
                dist (rlIntegral β a d_fn (t (j + 1))) (rlIntegral β a d_fn (t j))) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
              exact Finset.sum_congr rfl fun _ _ ↦ edist_dist _ _
          _ ≤ ENNReal.ofReal ((V / Real.Gamma β) * ((b - a) ^ β / β)) :=
              ENNReal.ofReal_le_ofReal hsum_real
      exact (hvar_le.trans_lt ENNReal.ofReal_lt_top).ne
    rw [BoundedVariationOn, eVariationOn_congr_on heq_on]
    exact ((eVariationOn_add_le_aux _ _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hbv_const.lt_top, hbv_d.lt_top⟩)).ne

/-- For $0 < a < b$ and $0 < \beta < 1$, if $\mathbf{f} : \mathbb{R} \to \mathbb{R}^M$ is
continuous and of bounded variation on $[a, b]$, then ${}_a\mathfrak{I}^\beta \mathbf{f}$ is
continuous and of bounded variation on $[a, b]$. -/
theorem theorem_MT1 {M : ℕ} {β a b : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin M)}
    (hβ0 : 0 < β) (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b))
    (hf_bv : BoundedVariationOn f (Icc a b)) :
    ContinuousOn (rlIntegral β a f) (Icc a b) ∧
      BoundedVariationOn (rlIntegral β a f) (Icc a b) :=
  boundedVariationOn_rlIntegral hβ0 hab hf_cont hf_bv

/-! ### Section 4, Remark 4.2: Graph Dimension of Fractional Integrals of Continuous Functions -/

/-- For $0 < \beta \le 1$ and $\mathbf{f} : \mathbb{R} \to \mathbb{R}^M$ continuous on $[a, b]$
with $\|\mathbf{f}(s)\| \le B$ on $[a, b]$, ${}_a\mathfrak{I}^\beta \mathbf{f}$ is $\beta$-Hölder
continuous on $[a, b]$ with constant $2B / \Gamma(\beta + 1)$. -/
theorem holderOnWith_rlIntegral_of_norm_le {M : ℕ} {β a b B : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin M)} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hf_cont : ContinuousOn f (Icc a b)) (hB_nn : 0 ≤ B) (hB : ∀ s ∈ Icc a b, ‖f s‖ ≤ B) :
    HolderOnWith (Real.toNNReal (2 * B / Real.Gamma (β + 1))) (Real.toNNReal β)
      (rlIntegral β a f) (Icc a b) := by
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hG1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hK_nn : 0 ≤ 2 * B / Real.Gamma (β + 1) := div_nonneg (by linarith) hG1.le
  have hwlog : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc a b → t₂ ∈ Icc a b → t₁ ≤ t₂ →
      ‖rlIntegral β a f t₂ - rlIntegral β a f t₁‖ ≤
        (2 * B / Real.Gamma (β + 1)) * (t₂ - t₁) ^ β := by
    intro t₁ t₂ ht₁ ht₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt12
    · simp [Real.zero_rpow hβ0.ne']
    · have hint_sub : ∀ {u v w : ℝ}, a ≤ u → u ≤ v → v ≤ w → w ≤ b →
          IntervalIntegrable (fun s ↦ ((w - s) ^ (β - 1) / Real.Gamma β) • f s) volume u v := by
        intro u v w hau huv hvw hwb
        rcases eq_or_lt_of_le huv with rfl | hlt_uv
        · exact IntervalIntegrable.refl
        · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv]
          have hsub : Ioo u v ⊆ Ioo a w := fun s hs ↦ ⟨hau.trans_lt hs.1, hs.2.trans_le hvw⟩
          exact (ContinuousOn.riemannLiouvilleIntegrable hβ0
            (hf_cont.mono (Icc_subset_Icc_right hwb))).mono_set hsub
      have hrl_eq : ∀ {w : ℝ}, w ∈ Icc a b → rlIntegral β a f w =
          ∫ s in a..w, ((w - s) ^ (β - 1) / Real.Gamma β) • f s := fun {w} hw ↦ by
        rw [rlIntegral_def, riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hw.1,
          integral_Ioc_eq_integral_Ioo]
      rw [hrl_eq ht₂, hrl_eq ht₁, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl ht₁.1 hlt12.le ht₂.2) (hint_sub ht₁.1 hlt12.le le_rfl ht₂.2)]
      have hsplit : (∫ s in a..t₁, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • f s) +
            (∫ s in t₁..t₂, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • f s) -
            (∫ s in a..t₁, ((t₁ - s) ^ (β - 1) / Real.Gamma β) • f s) =
          (∫ s in Ioo a t₁,
              (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • f s) +
            ∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • f s := by
        rw [add_sub_right_comm, ← intervalIntegral.integral_sub
          (hint_sub le_rfl ht₁.1 hlt12.le ht₂.2) (hint_sub le_rfl ht₁.1 le_rfl ht₁.2),
          intervalIntegral.integral_of_le ht₁.1, intervalIntegral.integral_of_le hlt12.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [sub_div, sub_smul]
      rw [hsplit]
      have hb1 : ‖∫ s in Ioo a t₁,
          (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • f s‖ ≤
          (B / Real.Gamma (β + 1)) * (t₂ - t₁) ^ β := by
        rcases eq_or_lt_of_le ht₁.1 with rfl | hat₁
        · rw [Ioo_self, setIntegral_empty, norm_zero]
          exact mul_nonneg (div_nonneg hB_nn hG1.le) (Real.rpow_nonneg (sub_nonneg.mpr hlt12.le) _)
        · have hi1 : IntervalIntegrable (fun s : ℝ ↦ (t₁ - s) ^ (β - 1)) volume a t₁ := by
            have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 (t₁ - a) :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            simpa [sub_self] using (h0.comp_sub_left t₁).symm
          have hi2 : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (β - 1)) volume a t₁ := by
            have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume (t₂ - t₁) (t₂ - a) :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            simpa [sub_sub_cancel] using (h0.comp_sub_left t₂).symm
          have hdom : IntegrableOn
              (fun s : ℝ ↦ (B / Real.Gamma β) * ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)))
              (Ioo a t₁) :=
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hat₁.le).mp (hi1.sub hi2)).const_mul _
          have hle_int : ‖∫ s in Ioo a t₁,
              (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • f s‖ ≤
              ∫ s in Ioo a t₁,
                (B / Real.Gamma β) * ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) := by
            refine norm_integral_le_of_norm_le hdom ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hs1 : 0 < t₁ - s := sub_pos.mpr hs.2
            have hs2 : t₁ - s ≤ t₂ - s := sub_le_sub_right hlt12.le s
            have hrp : (t₂ - s) ^ (β - 1) ≤ (t₁ - s) ^ (β - 1) :=
              Real.rpow_le_rpow_of_nonpos hs1 hs2 (by linarith)
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hG,
              abs_of_nonpos (sub_nonpos.mpr hrp), neg_sub]
            calc ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) / Real.Gamma β * ‖f s‖
                ≤ ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) / Real.Gamma β * B :=
                  mul_le_mul_of_nonneg_left
                    (hB s ⟨hs.1.le, hs.2.le.trans ht₁.2⟩) (div_nonneg (sub_nonneg.mpr hrp) hG.le)
              _ = (B / Real.Gamma β) * ((t₁ - s) ^ (β - 1) - (t₂ - s) ^ (β - 1)) := by ring
          have heval1 : (∫ s in a..t₁, (t₁ - s) ^ (β - 1)) = (t₁ - a) ^ β / β := by
            rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 1)) t₁, sub_self,
              integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ0.ne',
              sub_zero]
          have heval2 : (∫ s in a..t₁, (t₂ - s) ^ (β - 1)) =
              ((t₂ - a) ^ β - (t₂ - t₁) ^ β) / β := by
            rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 1)) t₂,
              integral_rpow (Or.inl (by linarith)), sub_add_cancel]
          refine hle_int.trans ?_
          rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hat₁.le, intervalIntegral.integral_sub hi1 hi2,
            heval1, heval2]
          have hmono_a : (t₁ - a) ^ β ≤ (t₂ - a) ^ β :=
            Real.rpow_le_rpow (sub_nonneg.mpr hat₁.le) (sub_le_sub_right hlt12.le a) hβ0.le
          have hsub_le : (t₁ - a) ^ β / β - ((t₂ - a) ^ β - (t₂ - t₁) ^ β) / β ≤
              (t₂ - t₁) ^ β / β := by
            rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hβ0.le
          calc B / Real.Gamma β * ((t₁ - a) ^ β / β - ((t₂ - a) ^ β - (t₂ - t₁) ^ β) / β)
              ≤ B / Real.Gamma β * ((t₂ - t₁) ^ β / β) :=
                mul_le_mul_of_nonneg_left hsub_le (div_nonneg hB_nn hG.le)
            _ = (B / Real.Gamma (β + 1)) * (t₂ - t₁) ^ β := by
                rw [Real.Gamma_add_one hβ0.ne']; field_simp [hβ0.ne', hG.ne']
      have hb2 : ‖∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • f s‖ ≤
          (B / Real.Gamma (β + 1)) * (t₂ - t₁) ^ β := by
        have h := norm_riemannLiouvilleIntegral_le (a := t₁) (x := t₂) (M := B) hβ0 hlt12.le
          fun s hs ↦ hB s ⟨ht₁.1.trans hs.1.le, hs.2.le.trans ht₂.2⟩
        simpa [riemannLiouvilleIntegral_def, mul_div_assoc', div_mul_eq_mul_div] using h
      calc ‖(∫ s in Ioo a t₁,
              (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • f s) +
            ∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • f s‖
          ≤ ‖∫ s in Ioo a t₁,
              (((t₂ - s) ^ (β - 1) - (t₁ - s) ^ (β - 1)) / Real.Gamma β) • f s‖ +
            ‖∫ s in Ioo t₁ t₂, ((t₂ - s) ^ (β - 1) / Real.Gamma β) • f s‖ := norm_add_le _ _
        _ ≤ (B / Real.Gamma (β + 1)) * (t₂ - t₁) ^ β +
              (B / Real.Gamma (β + 1)) * (t₂ - t₁) ^ β := add_le_add hb1 hb2
        _ = (2 * B / Real.Gamma (β + 1)) * (t₂ - t₁) ^ β := by ring
  intro t₁ ht₁ t₂ ht₂
  rw [edist_dist, edist_dist]
  have hd : dist (rlIntegral β a f t₁) (rlIntegral β a f t₂) ≤
      (2 * B / Real.Gamma (β + 1)) * dist t₁ t₂ ^ β := by
    rcases le_total t₁ t₂ with h12 | h21
    · rw [dist_comm (rlIntegral _ _ _ _), dist_eq_norm, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hwlog ht₁ ht₂ h12
    · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hwlog ht₂ ht₁ h21
  refine (ENNReal.ofReal_le_ofReal hd).trans_eq ?_
  symm
  rw [ENNReal.ofReal_mul hK_nn, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hK_nn, Real.coe_toNNReal β hβ0.le,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ0.le]

private lemma lipschitzOnWith_rlIntegral_of_one_le {M : ℕ} {β a b : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin M)} (hβ : 1 ≤ β) (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (rlIntegral β a f) (Icc a b) := by
  have hlip1 : ∀ {g : ℝ → EuclideanSpace ℝ (Fin M)}, ContinuousOn g (Icc a b) →
      ∃ K : ℝ≥0, LipschitzOnWith K (rlIntegral 1 a g) (Icc a b) := by
    intro g hg
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨0, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [Set.Icc_self] at hx hy; subst hx; subst hy; simp⟩
    · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
      have hB_nn : 0 ≤ B := (norm_nonneg (g a)).trans (hB a ⟨le_rfl, hab⟩)
      refine ⟨Real.toNNReal B, LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      rw [Real.coe_toNNReal B hB_nn]
      have hwlog : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
          ‖rlIntegral 1 a g v - rlIntegral 1 a g u‖ ≤ B * (v - u) := by
        intro u v hu hv huv
        have hint : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b →
            IntervalIntegrable g volume x y := fun {x y} hax hxy hyb ↦
          (hg.mono (Icc_subset_Icc hax hyb)).intervalIntegrable_of_Icc hxy
        rw [rlIntegral_def, rlIntegral_def, riemannLiouvilleIntegral_one,
          riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.1,
          ← intervalIntegral.integral_of_le hu.1,
          ← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hu.1 hu.2)
            (hint hu.1 huv hv.2), add_sub_cancel_left, intervalIntegral.integral_of_le huv,
          integral_Ioc_eq_integral_Ioo]
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ B) (Ioo u v) :=
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ B) (Icc u v)).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        refine (norm_integral_le_of_norm_le hconst_int ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact hB s ⟨hu.1.trans hs.1.le, hs.2.le.trans hv.2⟩
        · rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.mpr huv), smul_eq_mul, mul_comm]
      rcases le_total t₁ t₂ with h12 | h21
      · rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr h12)]
        exact hwlog ht₁ ht₂ h12
      · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h21)]
        exact hwlog ht₂ ht₁ h21
  rcases eq_or_lt_of_le hβ with rfl | hgt
  · exact hlip1 hf_cont
  · have hg_cont : ContinuousOn (rlIntegral (β - 1) a f) (Icc a b) :=
      continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hgt) hab hf_cont
    obtain ⟨K, hK⟩ := hlip1 hg_cont
    have heq : ∀ {t : ℝ}, t ∈ Icc a b →
        rlIntegral β a f t = rlIntegral 1 a (rlIntegral (β - 1) a f) t := fun ht ↦ by
      unfold rlIntegral
      have hcomp := riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (sub_pos.mpr hgt)
        hf_cont ht
      rw [add_sub_cancel] at hcomp
      exact hcomp.symm
    refine ⟨K, fun x hx y hy ↦ ?_⟩
    rw [heq hx, heq hy]
    exact hK hx hy

/-- **Section 4, Remark 4.2**: for $a < b$ and $\mathbf{f} : \mathbb{R} \to \mathbb{R}^M$
continuous on $[a, b]$:
1. If $0 < \beta < 1$, then for every coordinate $i \in \mathrm{Fin}\,M$,
   $1 \le \dim_H(G({}_a\mathfrak{I}^\beta f_i)) \le
   \overline{\dim}_B(G({}_a\mathfrak{I}^\beta f_i)) \le 2 - \beta$.
2. If $1 \le \beta$, then $\dim_H(G({}_a\mathfrak{I}^\beta \mathbf{f})) =
   \underline{\dim}_B(G({}_a\mathfrak{I}^\beta \mathbf{f})) =
   \overline{\dim}_B(G({}_a\mathfrak{I}^\beta \mathbf{f})) = 1$. -/
theorem remark_4_2 {M : ℕ} {a b : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin M)}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    (∀ {β : ℝ}, 0 < β → β < 1 → ∀ i : Fin M,
      1 ≤ dimH (Set.graphOn (fun t ↦ rlIntegral β a f t i) (Icc a b)) ∧
        dimH (Set.graphOn (fun t ↦ rlIntegral β a f t i) (Icc a b)) ≤
          Metric.upperBoxDim (Set.graphOn (fun t ↦ rlIntegral β a f t i) (Icc a b)) ∧
        Metric.upperBoxDim (Set.graphOn (fun t ↦ rlIntegral β a f t i) (Icc a b)) ≤
          ENNReal.ofReal (2 - β)) ∧
      (∀ {β : ℝ}, 1 ≤ β →
        dimH (Set.graphOn (rlIntegral β a f) (Icc a b)) = 1 ∧
          Metric.lowerBoxDim (Set.graphOn (rlIntegral β a f) (Icc a b)) = 1 ∧
          Metric.upperBoxDim (Set.graphOn (rlIntegral β a f) (Icc a b)) = 1) := by
  refine ⟨fun {β} hβ0 hβ1 i ↦ ?_, fun {β} hβ1 ↦ ?_⟩
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hB_nn : 0 ≤ B := (norm_nonneg (f a)).trans (hB a ⟨le_rfl, hab.le⟩)
    have hhold_vec := holderOnWith_rlIntegral_of_norm_le hβ0 hβ1.le hf hB_nn hB
    have hhold_i : HolderOnWith (Real.toNNReal (2 * B / Real.Gamma (β + 1))) (Real.toNNReal β)
        (fun t ↦ rlIntegral β a f t i) (Icc a b) := fun x hx y hy ↦ by
      have hcoord : edist (rlIntegral β a f x i) (rlIntegral β a f y i) ≤
          edist (rlIntegral β a f x) (rlIntegral β a f y) := by
        rw [edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal
          (by simpa [Real.dist_eq, dist_eq_norm] using
            PiLp.norm_apply_le (rlIntegral β a f x - rlIntegral β a f y) i)
      exact hcoord.trans (hhold_vec x hx y hy)
    have hbox := upperBoxDim_graphOn_Icc_le_of_holderOnWith
      (Real.toNNReal_pos.mpr hβ0) (Real.toNNReal_le_one.mpr hβ1.le) hhold_i
    rw [Real.coe_toNNReal β hβ0.le] at hbox
    exact ⟨one_le_dimH_graphOn_Icc hab, Metric.dimH_le_upperBoxDim _, hbox⟩
  · obtain ⟨K, hK⟩ := lipschitzOnWith_rlIntegral_of_one_le hβ1 hab.le hf
    have hbv : BoundedVariationOn (rlIntegral β a f) (Icc a b) := by
      have hid_bv : BoundedVariationOn (id : ℝ → ℝ) (Icc a b) := by
        rw [BoundedVariationOn, eVariationOn_id_Icc]; exact ENNReal.ofReal_ne_top
      exact hK.comp_boundedVariationOn (mapsTo_id _) hid_bv
    exact ⟨dimH_graphOn_Icc_eq_one_of_boundedVariationOn hab hbv,
      lowerBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn hab hbv,
      upperBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn hab hbv⟩

/-! ### Section 4, Theorem 4.3: Fractional Integral of a Vector-Valued FIF and Invariant Measure -/

namespace FIFSetup

variable {N M : ℕ} [NeZero N] (S : FIFSetup N M)

/-- Upper bound $a_k \le 1$ on the horizontal scaling factor for any $N \ge 1$. -/
lemma a_le_one (k : Fin N) : S.a k ≤ 1 := by
  rw [S.a_def k, fifScaleCoeff_apply, div_le_one (sub_pos.mpr S.x_zero_lt_last)]
  exact sub_le_sub (S.hx_strict.monotone (Fin.le_last _)) (S.hx_strict.monotone (Fin.zero_le _))

/-- Perturbation function
$Q_k(t) = \frac{1}{\Gamma(\beta)} \int_{x_0}^{P_k(x_0)} (P_k(t) - \eta)^{\beta - 1} h(\eta)
\,\mathrm{d}\eta + a_k^\beta \,{}_{x_0}\mathfrak{I}^\beta q_k(t)$ of the Riemann–Liouville
rescaled IFS. -/
noncomputable def rlPerturb (β : ℝ) (k : Fin N) (t : ℝ) : EuclideanSpace ℝ (Fin M) :=
  (∫ s in Ioo (S.x 0) (S.P k (S.x 0)), ((S.P k t - s) ^ (β - 1) / Real.Gamma β) • S.h s) +
    (S.a k) ^ β • rlIntegral β (S.x 0) (S.q k) t

/-- Functional equation for ${}_{x_0}\mathfrak{I}^\beta h$: for $\beta > 0$,
$k \in \mathrm{Fin}\,N$, and $t \in J$,
${}_{x_0}\mathfrak{I}^\beta h(P_k(t)) = (a_k^\beta \alpha_k) \,{}_{x_0}\mathfrak{I}^\beta h(t) +
Q_k(t)$. -/
theorem rlIntegral_P_eq {β : ℝ} (hβ : 0 < β) (k : Fin N) {t : ℝ} (ht : t ∈ S.domain) :
    rlIntegral β (S.x 0) S.h (S.P k t) =
      ((S.a k) ^ β * S.α k) • rlIntegral β (S.x 0) S.h t + S.rlPerturb β k t := by
  rcases eq_or_lt_of_le ht.1 with htx0 | htx0_lt
  · rw [← htx0, rlIntegral_same, smul_zero, zero_add]
    dsimp [rlPerturb]
    rw [rlIntegral_same, smul_zero, add_zero, rlIntegral_def, riemannLiouvilleIntegral_def]
  · have ha_pos : 0 < S.a k := S.a_pos k
    have hx0_Pk0 : S.x 0 ≤ S.P k (S.x 0) := by
      rw [S.P_zero k]; exact S.hx_strict.monotone (Fin.zero_le _)
    have hPk0_Pkt : S.P k (S.x 0) < S.P k t := by
      rw [S.P_apply k, S.P_apply k, fifSubMap_apply, fifSubMap_apply, ← S.a_def k]
      nlinarith
    have hPkt_mem : S.P k t ∈ S.domain := S.P_mem_domain k ht
    have hint_part : ∀ {u v : ℝ}, S.x 0 ≤ u → u ≤ v → v ≤ S.P k t →
        IntervalIntegrable (fun s ↦ ((S.P k t - s) ^ (β - 1) / Real.Gamma β) • S.h s)
          volume u v := by
      intro u v hu huv hv
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact IntervalIntegrable.refl
      · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv]
        exact (ContinuousOn.riemannLiouvilleIntegrable hβ
          (S.continuousOn_h.mono (Icc_subset_Icc_right hPkt_mem.2))).mono_set
            (fun s hs ↦ ⟨hu.trans_lt hs.1, hs.2.trans_le hv⟩)
    have hsplit : rlIntegral β (S.x 0) S.h (S.P k t) =
        (∫ s in Ioo (S.x 0) (S.P k (S.x 0)),
          ((S.P k t - s) ^ (β - 1) / Real.Gamma β) • S.h s) +
        ∫ s in (S.P k (S.x 0))..(S.P k t),
          ((S.P k t - s) ^ (β - 1) / Real.Gamma β) • S.h s := by
      rw [rlIntegral_def, riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (hx0_Pk0.trans hPk0_Pkt.le),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_part le_rfl hx0_Pk0 hPk0_Pkt.le) (hint_part hx0_Pk0 hPk0_Pkt.le le_rfl),
        intervalIntegral.integral_of_le hx0_Pk0, integral_Ioc_eq_integral_Ioo]
    have hchg : (∫ s in (S.P k (S.x 0))..(S.P k t),
          ((S.P k t - s) ^ (β - 1) / Real.Gamma β) • S.h s) =
        ((S.a k) ^ β * S.α k) • rlIntegral β (S.x 0) S.h t +
          (S.a k) ^ β • rlIntegral β (S.x 0) (S.q k) t := by
      have hcomp := intervalIntegral.integral_comp_mul_add
        (fun s ↦ ((S.P k t - s) ^ (β - 1) / Real.Gamma β) • S.h s)
        (a := S.x 0) (b := t) ha_pos.ne' (S.d k)
      have hP_def : ∀ u : ℝ, S.a k * u + S.d k = S.P k u := fun u ↦ by
        rw [S.P_apply k, fifSubMap_apply, S.a_def k, S.d_def k]
      rw [hP_def (S.x 0), hP_def t] at hcomp
      have hcomp' : (∫ s in (S.P k (S.x 0))..(S.P k t),
            ((S.P k t - s) ^ (β - 1) / Real.Gamma β) • S.h s) =
          S.a k • ∫ u in (S.x 0)..t,
            ((S.P k t - S.P k u) ^ (β - 1) / Real.Gamma β) • S.h (S.P k u) := by
        have h1 : S.a k • ∫ u in (S.x 0)..t,
              ((S.P k t - (S.a k * u + S.d k)) ^ (β - 1) / Real.Gamma β) •
                S.h (S.a k * u + S.d k) =
            ∫ s in (S.P k (S.x 0))..(S.P k t),
              ((S.P k t - s) ^ (β - 1) / Real.Gamma β) • S.h s := by
          rw [hcomp, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
        rw [← h1]
        exact congrArg (S.a k • ·) (intervalIntegral.integral_congr fun u _ ↦ by rw [hP_def u])
      rw [hcomp', intervalIntegral.integral_of_le htx0_lt.le, integral_Ioc_eq_integral_Ioo,
        ← integral_smul]
      have hcongr : (∫ u in Ioo (S.x 0) t,
            S.a k • (((S.P k t - S.P k u) ^ (β - 1) / Real.Gamma β) • S.h (S.P k u))) =
          ∫ u in Ioo (S.x 0) t,
            ((t - u) ^ (β - 1) / Real.Gamma β) •
              (((S.a k) ^ β * S.α k) • S.h u + (S.a k) ^ β • S.q k u) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have htu : 0 < t - u := sub_pos.mpr hu.2
        have hdiff_P : S.P k t - S.P k u = S.a k * (t - u) := by
          rw [S.P_apply k, S.P_apply k, fifSubMap_apply, fifSubMap_apply, ← S.a_def k]; ring
        have hrpow : S.a k * (S.a k * (t - u)) ^ (β - 1) = (S.a k) ^ β * (t - u) ^ (β - 1) := by
          rw [Real.mul_rpow ha_pos.le htu.le, ← mul_assoc]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one (S.a k)]
          rw [← Real.rpow_add ha_pos]; congr 1; ring
        have hu_mem : u ∈ S.domain := ⟨hu.1.le, hu.2.le.trans ht.2⟩
        rw [hdiff_P, S.h_functional k hu_mem, smul_smul, mul_div_assoc', hrpow,
          smul_add, smul_smul, smul_add, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> ring
      have hint1 : RiemannLiouvilleIntegrable β (S.x 0)
          (((S.a k) ^ β * S.α k) • S.h) t :=
        (ContinuousOn.riemannLiouvilleIntegrable hβ
          (S.continuousOn_h.mono (Icc_subset_Icc_right ht.2))).smul _
      have hint2 : RiemannLiouvilleIntegrable β (S.x 0)
          ((S.a k) ^ β • S.q k) t :=
        (ContinuousOn.riemannLiouvilleIntegrable hβ
          ((S.hq_cont k).mono (Icc_subset_Icc_right ht.2))).smul _
      rw [hcongr]
      change riemannLiouvilleIntegral β (S.x 0)
        ((((S.a k) ^ β * S.α k) • S.h) + ((S.a k) ^ β • S.q k)) t = _
      rw [riemannLiouvilleIntegral_add hint1 hint2, riemannLiouvilleIntegral_const_smul,
        riemannLiouvilleIntegral_const_smul, rlIntegral_def, rlIntegral_def]
    rw [hsplit, hchg, rlPerturb]
    abel

/-- Componentwise formula for `S.rlPerturb` matching $Q_{k, i}(t)$ in Theorem 4.3. -/
theorem rlPerturb_apply {β : ℝ} (hβ : 0 < β) (k : Fin N) {t : ℝ} (ht : t ∈ S.domain)
    (i : Fin M) :
    S.rlPerturb β k t i =
      (∫ s in Ioo (S.x 0) (S.P k (S.x 0)),
        ((S.P k t - s) ^ (β - 1) / Real.Gamma β) * S.h s i) +
      (S.a k) ^ β * riemannLiouvilleIntegral β (S.x 0) (fun s ↦ S.q k s i) t := by
  dsimp [rlPerturb]
  rw [rlIntegral_apply hβ ((S.hq_cont k).mono (Icc_subset_Icc_right ht.2)) i]
  congr 1
  have hint : IntegrableOn
      (fun s ↦ ((S.P k t - s) ^ (β - 1) / Real.Gamma β) • S.h s)
      (Ioo (S.x 0) (S.P k (S.x 0))) := by
    have hle : S.P k (S.x 0) ≤ S.P k t := by
      rw [S.P_apply k, S.P_apply k, fifSubMap_apply, fifSubMap_apply, ← S.a_def k]
      nlinarith [S.a_pos k, ht.1]
    exact (ContinuousOn.riemannLiouvilleIntegrable hβ
      (S.continuousOn_h.mono (Icc_subset_Icc_right (S.P_mem_domain k ht).2))).mono_set
        (Ioo_subset_Ioo_right hle)
  let L : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ := EuclideanSpace.proj i
  simpa [L, smul_eq_mul] using (L.integral_comp_comm hint).symm

/-- The rescaled `FIFSetup` generating ${}_{x_0}\mathfrak{I}^\beta h$ with vertical scaling
$a_k^\beta \alpha_k$ and perturbations $Q_k(t)$. -/
noncomputable def rlSetup (β : ℝ) (hβ : 0 < β) : FIFSetup N M where
  x := S.x
  y := fun i ↦ rlIntegral β (S.x 0) S.h (S.x i)
  α := fun k ↦ (S.a k) ^ β * S.α k
  q := S.rlPerturb β
  hx_strict := S.hx_strict
  hα_contr := by
    rw [isRBVerticallyContractive_iff]
    intro k
    have ha_pos : 0 < S.a k := S.a_pos k
    have ha_pow_le : (S.a k) ^ β ≤ 1 := Real.rpow_le_one ha_pos.le (S.a_le_one k) hβ.le
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha_pos β)]
    calc (S.a k) ^ β * |S.α k| ≤ 1 * |S.α k| :=
          mul_le_mul_of_nonneg_right ha_pow_le (abs_nonneg _)
      _ < 1 := by rw [one_mul]; exact S.hα_contr.abs_lt_one k
  hq_cont := fun k ↦ by
    have hrl_cont : ContinuousOn (rlIntegral β (S.x 0) S.h) S.domain :=
      continuousOn_riemannLiouvilleIntegral hβ S.x_zero_lt_last.le S.continuousOn_h
    have hcomp_cont : ContinuousOn (fun t ↦ rlIntegral β (S.x 0) S.h (S.P k t) -
        ((S.a k) ^ β * S.α k) • rlIntegral β (S.x 0) S.h t) S.domain :=
      (hrl_cont.comp (continuous_fifSubMap S.x k).continuousOn fun _ ht ↦ S.P_mem_domain k ht).sub
        ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (S.a k) ^ β * S.α k) S.domain).smul
          hrl_cont)
    refine hcomp_cont.congr fun t ht ↦ ?_
    dsimp only
    rw [S.rlIntegral_P_eq hβ k ht, add_sub_cancel_left]
  hq_join := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have h0 := S.rlIntegral_P_eq hβ k ⟨le_rfl, S.x_zero_lt_last.le⟩
      rw [S.P_zero k] at h0; exact h0.symm
    · have hN := S.rlIntegral_P_eq hβ k ⟨S.x_zero_lt_last.le, le_rfl⟩
      rw [S.P_last k] at hN; exact hN.symm

@[simp]
lemma rlSetup_domain (β : ℝ) (hβ : 0 < β) : (S.rlSetup β hβ).domain = S.domain := rfl

@[simp]
lemma rlSetup_x (β : ℝ) (hβ : 0 < β) : (S.rlSetup β hβ).x = S.x := rfl

@[simp]
lemma rlSetup_a (β : ℝ) (hβ : 0 < β) (k : Fin N) : (S.rlSetup β hβ).a k = S.a k := rfl

@[simp]
lemma rlSetup_P (β : ℝ) (hβ : 0 < β) (k : Fin N) : (S.rlSetup β hβ).P k = S.P k := rfl

@[simp]
lemma rlSetup_α (β : ℝ) (hβ : 0 < β) (k : Fin N) :
    (S.rlSetup β hβ).α k = (S.a k) ^ β * S.α k := rfl

/-- Hyperbolicity of the sheared branch family `(S.rlSetup β hβ).shearedW` for $N \ge 2$. -/
theorem isHyperbolicIFSWith_rlSetup_shearedW {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) :
    IsHyperbolicIFSWith
      (Finset.univ.sup fun k : Fin N ↦
        Real.toNNReal (max (fifScaleCoeff S.x k) |(S.a k) ^ β * S.α k|))
      (S.rlSetup β hβ).shearedW :=
  isHyperbolicIFSWith_shearedFIFBranch (S.rlSetup β hβ).hx_strict
    (fun k ↦ fifScaleCoeff_lt_one_of_two_le hN (S.rlSetup β hβ).hx_strict k)
    (S.rlSetup β hβ).hα_contr
    fun k t ↦ (S.rlSetup β hβ).h_functional k t.2

end FIFSetup

/-- **Section 4, Theorem 4.3**: for any `S : FIFSetup N M` and $\beta > 0$:
1. ${}_{x_0}\mathfrak{I}^\beta h$ coincides on $J = [x_0, x_N]$ with the fractal interpolation
   function `(S.rlSetup β hβ).h` of the rescaled IFS `(S.rlSetup β hβ)`.
2. When $N \ge 2$ and $p : \mathrm{Fin}\,N \to \mathbb{R}$ is a probability vector, there exists a
   unique invariant Borel probability measure $\mu^*$ on `(S.rlSetup β hβ).shearedSpace`
   satisfying $\mu^* = \sum_{k \in \mathrm{Fin}\,N} p_k \mu^* \circ H_k^{-1}$. Its Euclidean
   pushforward $\nu$ on $\mathbb{R} \times \mathbb{R}^M$ is a probability measure concentrated on
   $G({}_{x_0}\mathfrak{I}^\beta h)$ ($\nu(G) = 1$, $\nu(G^c) = 0$) satisfying the Euclidean
   invariance equation $\nu = \sum_k p_k (W_k)_* \nu$, is the unique Euclidean Borel probability
   measure concentrated on $G({}_{x_0}\mathfrak{I}^\beta h)$ satisfying this invariance equation,
   and when $p_k > 0$ for all $k$, has topological support $\mathrm{supp}(\nu) =
   G({}_{x_0}\mathfrak{I}^\beta h)$ (as well as sheared-ball support on $G$). -/
theorem theorem_4_3 {N M : ℕ} [NeZero N] (S : FIFSetup N M) {β : ℝ} (hβ : 0 < β) :
    let _ : MeasurableSpace (S.rlSetup β hβ).shearedSpace := borel (S.rlSetup β hβ).shearedSpace
    EqOn (rlIntegral β (S.x 0) S.h) (S.rlSetup β hβ).h S.domain ∧
      (2 ≤ N → ∀ {p : Fin N → ℝ}, (∀ k, 0 ≤ p k) → ∑ k, p k = 1 →
        (∃! μ : Measure (S.rlSetup β hβ).shearedSpace,
            IsIFSInvariantMeasure (S.rlSetup β hβ).shearedW p μ) ∧
          ∀ μ : Measure (S.rlSetup β hβ).shearedSpace,
            IsIFSInvariantMeasure (S.rlSetup β hβ).shearedW p μ →
              let ν : Measure (ℝ × EuclideanSpace ℝ (Fin M)) :=
                μ.map (fun r : (S.rlSetup β hβ).shearedSpace ↦ (r.toProd.1.1, r.toProd.2))
              let G : Set (ℝ × EuclideanSpace ℝ (Fin M)) :=
                Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain
              IsProbabilityMeasure ν ∧
                ν G = 1 ∧
                ν Gᶜ = 0 ∧
                IsIFSInvariantMeasure (S.rlSetup β hβ).W p ν ∧
                ((∀ k, 0 < p k) → ν.support = G) ∧
                (∀ ν' : Measure (ℝ × EuclideanSpace ℝ (Fin M)),
                  ν' Gᶜ = 0 → IsIFSInvariantMeasure (S.rlSetup β hβ).W p ν' → ν' = ν) ∧
                ((∀ k, 0 < p k) → ∀ r : (S.rlSetup β hβ).shearedSpace,
                  (∀ ε > 0, 0 < μ (Metric.ball r ε)) ↔ (r.toProd.1.1, r.toProd.2) ∈ G)) := by
  let S' := S.rlSetup β hβ
  let _ : MeasurableSpace S'.shearedSpace := borel S'.shearedSpace
  have _ : BorelSpace S'.shearedSpace := ⟨rfl⟩
  have heq : EqOn (rlIntegral β (S.x 0) S.h) S'.h S.domain := by
    change EqOn (rlIntegral β (S.x 0) S.h) S'.h S'.domain
    have hcont_rl : ContinuousOn (rlIntegral β (S.x 0) S.h) S'.domain :=
      continuousOn_riemannLiouvilleIntegral hβ S.x_zero_lt_last.le S.continuousOn_h
    rw [S'.eqOn_h_iff hcont_rl]
    intro k t ht
    exact S.rlIntegral_P_eq hβ k ht
  have hgraph_eq : Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain = S'.graph := by
    rw [S'.graph_def, S.rlSetup_domain β hβ]
    ext ⟨t, z⟩
    simp only [Set.mem_graphOn]
    exact and_congr_right fun ht ↦ by rw [heq ht]
  refine ⟨heq, fun hN {p} hp0 hp1 ↦ ?_⟩
  have _ : Nonempty (Icc (S'.x 0) (S'.x (Fin.last N))) :=
    ⟨⟨S.x 0, left_mem_Icc.mpr S.x_zero_lt_last.le⟩⟩
  have _ : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  let hw := S.isHyperbolicIFSWith_rlSetup_shearedW hβ hN
  have huniq_sh := existsUnique_isIFSInvariantMeasure hw hp0 hp1
  refine ⟨huniq_sh, fun μ hμ ↦ ?_⟩
  let proj : S'.shearedSpace → ℝ × EuclideanSpace ℝ (Fin M) :=
    fun r ↦ (r.toProd.1.1, r.toProd.2)
  have hcont_h : Continuous (fun t : Icc (S'.x 0) (S'.x (Fin.last N)) ↦ S'.h t.1) :=
    (continuous_univariateBanachFIF S'.hx_strict S'.hα_contr S'.hq_cont S'.hq_join).comp
      continuous_subtype_val
  have hproj_cont : Continuous proj := by
    have h1 := (ShearedGraphSpace.toProdHomeomorph hcont_h).continuous
    exact (continuous_subtype_val.comp (continuous_fst.comp h1)).prodMk (continuous_snd.comp h1)
  have _ : IsProbabilityMeasure μ := hμ.1
  have hprob_map : IsProbabilityMeasure (μ.map proj) :=
    (Measure.isProbabilityMeasure_map_iff hproj_cont.measurable.aemeasurable).mpr hμ.1
  have hattr_pair := shearedBanachFIFAttractor_eq S'.hx_strict S'.hα_contr S'.hq_cont S'.hq_join
    hw.isHyperbolicIFS
  have hattr_pair1 : (hw.isHyperbolicIFS.attractor : Set S'.shearedSpace) =
      (fun t : Icc (S'.x 0) (S'.x (Fin.last N)) ↦
        ({ toProd := (t, S'.h t.1) } : S'.shearedSpace)) '' univ :=
    hattr_pair.1
  have hattr_pair2 : proj '' (hw.isHyperbolicIFS.attractor : Set S'.shearedSpace) =
      univariateBanachFIFGraph S'.hx_strict S'.hα_contr S'.hq_cont S'.hq_join :=
    hattr_pair.2
  have hattr_eq : (hw.attractor : Set S'.shearedSpace) =
      (hw.isHyperbolicIFS.attractor : Set S'.shearedSpace) :=
    congrArg SetLike.coe hw.attractor_eq
  have hG_comp : IsCompact S'.graph :=
    graphOn_Icc_compact S'.continuousOn_h
  have hfull : (μ.map proj) (Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain) = 1 := by
    rw [hgraph_eq, Measure.map_apply hproj_cont.measurable hG_comp.isClosed.measurableSet]
    have hsub : (hw.attractor : Set S'.shearedSpace) ⊆ proj ⁻¹' S'.graph := by
      intro r hr
      rw [mem_preimage, S'.graph_eq_univariateBanachFIFGraph, ← hattr_pair2, ← hattr_eq]
      exact mem_image_of_mem proj hr
    have hcompl0 : μ (proj ⁻¹' S'.graph)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsub) (measure_compl_attractor_eq_zero hw hμ)
    have hadd := measure_add_measure_compl
      (hproj_cont.measurable hG_comp.isClosed.measurableSet) (μ := μ)
    rw [hcompl0, add_zero, measure_univ] at hadd
    exact hadd
  have h39_sh := theorem_3_9_sheared S' hN hp0 hp1
  have hμ_eq_choose : μ = h39_sh.choose :=
    huniq_sh.unique hμ h39_sh.choose_spec.1.1
  have hν_eq_inv : μ.map proj = S'.graphInvariantMeasure hN hp0 hp1 := by
    rw [S'.graphInvariantMeasure_def hN hp0 hp1, hμ_eq_choose]
    rfl
  obtain ⟨h39_compl, h39_inv, h39_supp, h39_uniq⟩ := theorem_3_9 S' hN hp0 hp1
  refine ⟨hprob_map, hfull, ?_, ?_, ?_, ?_, fun hp_pos r ↦ ?_⟩
  · change (μ.map proj) (Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain)ᶜ = 0
    rw [hν_eq_inv, hgraph_eq]
    exact h39_compl
  · change IsIFSInvariantMeasure (S.rlSetup β hβ).W p (μ.map proj)
    rw [hν_eq_inv]
    exact h39_inv
  · intro hp_pos
    change (μ.map proj).support = Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain
    rw [hν_eq_inv, hgraph_eq]
    exact h39_supp hp_pos
  · intro ν' hν'_compl hν'_inv
    change ν' = μ.map proj
    rw [hgraph_eq] at hν'_compl
    exact (h39_uniq ν' hν'_compl hν'_inv).trans hν_eq_inv.symm
  · have hsupp := support_eq_attractor_of_isIFSInvariantMeasure hw hp_pos hμ r
    rw [hsupp, hattr_eq, hattr_pair1, hgraph_eq, S'.graph_def, S'.domain_def]
    simp only [mem_image, mem_univ, true_and, Set.mem_graphOn]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.2, rfl⟩
    · rintro ⟨_, hsr⟩
      exact ⟨r.toProd.1, ShearedGraphSpace.ext (Prod.ext rfl hsr)⟩

/-! ### Section 4, Example 4.4: Explicit Fractional Integral of `1` and Mutual Singularity -/

/-- Two-branch `FIFSetup` on $[0, 1]$ generating the constant function $f(t) = 1$ in
$\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`). -/
noncomputable def example44Setup : FIFSetup 2 1 where
  x := ![0, 1 / 2, 1]
  y := fun _ ↦ WithLp.toLp 2 ![1]
  α := ![0, 0]
  q := fun _ _ ↦ WithLp.toLp 2 ![1]
  hx_strict := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  hα_contr := by
    rw [isRBVerticallyContractive_iff]; intro k; fin_cases k <;> norm_num
  hq_cont := fun _ ↦ continuousOn_const
  hq_join := ⟨fun k ↦ by fin_cases k <;> simp, fun k ↦ by fin_cases k <;> simp⟩

@[simp]
lemma example44Setup_domain : example44Setup.domain = Icc (0 : ℝ) 1 := by
  rw [example44Setup.domain_def]
  simp [example44Setup, Fin.last]

@[simp]
lemma example44Setup_q (k : Fin 2) (t : ℝ) : example44Setup.q k t = WithLp.toLp 2 ![1] := rfl

lemma example44Setup_α_zero (k : Fin 2) : example44Setup.α k = 0 := by
  fin_cases k <;> rfl

lemma eqOn_example44Setup_h :
    EqOn example44Setup.h (fun _ ↦ WithLp.toLp 2 ![1]) (Icc (0 : ℝ) 1) := by
  symm
  rw [← example44Setup_domain, example44Setup.eqOn_h_iff continuousOn_const]
  intro k _ _
  fin_cases k <;> simp [example44Setup]

/-- **Section 4, Example 4.4**: for the constant function $f(t) = 1$ on $[0, 1]$:
1. For every $\beta > 0$ and $t \in [0, 1]$,
   ${}_0\mathfrak{I}^\beta f(t) = t^\beta / \Gamma(\beta + 1)$ (and for $\beta = 1$,
   ${}_0\mathfrak{I}^1 f(t) = t$).
2. For any positive probability weights $p : \mathrm{Fin}\,2 \to \mathbb{R}$ ($p_0, p_1 > 0$,
   $p_0 + p_1 = 1$), the Euclidean pushforwards $\mu_1, \mu_2$ of the unique IFS invariant
   measures on $G(f)$ and $G({}_0\mathfrak{I}^1 f)$ satisfy
   $\mu_1(G(f)) = 1$, $\mu_2(G({}_0\mathfrak{I}^1 f)) = 1$,
   $\mu_1(G({}_0\mathfrak{I}^1 f)) = 0$, $\mu_2(G(f)) = 0$, $\neg(\mu_1 \ll \mu_2)$, and
   $\neg(\mu_2 \ll \mu_1)$. -/
theorem example_4_4 :
    let _ : MeasurableSpace example44Setup.shearedSpace := borel example44Setup.shearedSpace
    let _ : MeasurableSpace (example44Setup.rlSetup 1 zero_lt_one).shearedSpace :=
      borel (example44Setup.rlSetup 1 zero_lt_one).shearedSpace
    (∀ {β t : ℝ}, 0 < β → t ∈ Icc (0 : ℝ) 1 →
      rlIntegral β 0 example44Setup.h t =
        WithLp.toLp 2 ![t ^ β / Real.Gamma (β + 1)]) ∧
    (∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      rlIntegral 1 0 example44Setup.h t = WithLp.toLp 2 ![t]) ∧
    (∀ {p : Fin 2 → ℝ}, (∀ k, 0 < p k) → ∑ k, p k = 1 →
      ∀ (μ₁ : Measure example44Setup.shearedSpace)
        (μ₂ : Measure (example44Setup.rlSetup 1 zero_lt_one).shearedSpace),
        IsIFSInvariantMeasure example44Setup.shearedW p μ₁ →
        IsIFSInvariantMeasure (example44Setup.rlSetup 1 zero_lt_one).shearedW p μ₂ →
        let ν₁ := μ₁.map (fun r ↦ (r.toProd.1.1, r.toProd.2))
        let ν₂ := μ₂.map (fun r ↦ (r.toProd.1.1, r.toProd.2))
        let G₁ := Set.graphOn example44Setup.h (Icc (0 : ℝ) 1)
        let G₂ := Set.graphOn (rlIntegral 1 0 example44Setup.h) (Icc (0 : ℝ) 1)
        ν₁ G₁ = 1 ∧ ν₂ G₂ = 1 ∧ ν₁ G₂ = 0 ∧ ν₂ G₁ = 0 ∧ ¬ (ν₁ ≪ ν₂) ∧ ¬ (ν₂ ≪ ν₁)) := by
  let _ : MeasurableSpace example44Setup.shearedSpace := borel example44Setup.shearedSpace
  have _ : BorelSpace example44Setup.shearedSpace := ⟨rfl⟩
  let _ : MeasurableSpace (example44Setup.rlSetup 1 zero_lt_one).shearedSpace :=
    borel (example44Setup.rlSetup 1 zero_lt_one).shearedSpace
  have _ : BorelSpace (example44Setup.rlSetup 1 zero_lt_one).shearedSpace := ⟨rfl⟩
  have hrl_β : ∀ {β t : ℝ}, 0 < β → t ∈ Icc (0 : ℝ) 1 →
      rlIntegral β 0 example44Setup.h t = WithLp.toLp 2 ![t ^ β / Real.Gamma (β + 1)] := by
    intro β t hβ ht
    have hcongr : rlIntegral β 0 example44Setup.h t =
        riemannLiouvilleIntegral β 0 (fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦
        eqOn_example44Setup_h ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [hcongr, riemannLiouvilleIntegral_const hβ ht.1, sub_zero]
    ext i; fin_cases i; simp
  have hrl_1 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      rlIntegral 1 0 example44Setup.h t = WithLp.toLp 2 ![t] := by
    intro t ht
    have hG2 : Real.Gamma (1 + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hrl_β zero_lt_one ht, Real.rpow_one, hG2, div_one]
  refine ⟨hrl_β, hrl_1, fun {p} hp_pos hp1 μ₁ μ₂ hμ₁ hμ₂ ↦ ?_⟩
  intro ν₁ ν₂ G₁ G₂
  have hp0 : ∀ k, 0 ≤ p k := fun k ↦ (hp_pos k).le
  have hp1_lt1 : p 1 < 1 := by
    rw [Fin.sum_univ_two] at hp1; linarith [hp_pos 0]
  have hx0 : example44Setup.x 0 = 0 := rfl
  have hν₂_G₂ : ν₂ G₂ = 1 := by
    have h := ((theorem_4_3 example44Setup zero_lt_one).2 le_rfl hp0 hp1).2 μ₂ hμ₂
    simpa [ν₂, G₂, hx0] using h.2.1
  have hν₁_G₁ : ν₁ G₁ = 1 := by
    have _ : Nonempty (Icc (example44Setup.x 0) (example44Setup.x (Fin.last 2))) :=
      ⟨⟨0, by simp [example44Setup, Fin.last]⟩⟩
    let hw₁ := isHyperbolicIFSWith_shearedFIFBranch
      (h := fun t : Icc (example44Setup.x 0) (example44Setup.x (Fin.last 2)) ↦ example44Setup.h t.1)
      example44Setup.hx_strict
      (fun k ↦ fifScaleCoeff_lt_one_of_two_le le_rfl example44Setup.hx_strict k)
      example44Setup.hα_contr (fun k t ↦ example44Setup.h_functional k t.2)
    have hcont₁ : Continuous (fun t : Icc (example44Setup.x 0) (example44Setup.x (Fin.last 2)) ↦
        example44Setup.h t.1) :=
      (continuous_univariateBanachFIF example44Setup.hx_strict example44Setup.hα_contr
        example44Setup.hq_cont example44Setup.hq_join).comp continuous_subtype_val
    have hproj₁ :
        Continuous (fun r : example44Setup.shearedSpace ↦ (r.toProd.1.1, r.toProd.2)) := by
      have hc := (ShearedGraphSpace.toProdHomeomorph hcont₁).continuous
      exact (continuous_subtype_val.comp (continuous_fst.comp hc)).prodMk (continuous_snd.comp hc)
    have hG₁_comp : IsCompact G₁ :=
      graphOn_Icc_compact (example44Setup_domain ▸ example44Setup.continuousOn_h)
    have _ : IsProbabilityMeasure μ₁ := hμ₁.1
    dsimp [ν₁]
    rw [Measure.map_apply hproj₁.measurable hG₁_comp.isClosed.measurableSet]
    have hattr₁ := example44Setup.sheared_ifs_attractor_eq le_rfl
    have hattr_eq : (hw₁.attractor : Set example44Setup.shearedSpace) =
        (hw₁.isHyperbolicIFS.attractor : Set example44Setup.shearedSpace) :=
      congrArg SetLike.coe hw₁.attractor_eq
    have hsub : (hw₁.attractor : Set example44Setup.shearedSpace) ⊆
        (fun r : example44Setup.shearedSpace ↦ (r.toProd.1.1, r.toProd.2)) ⁻¹' G₁ := by
      intro r hr
      rw [mem_preimage]
      have hG₁_eq : G₁ = example44Setup.graph := by
        rw [example44Setup.graph_def, example44Setup_domain]
      rw [hG₁_eq, ← hattr₁, ← hattr_eq]
      exact mem_image_of_mem _ hr
    have hcompl0 : μ₁ ((fun r : example44Setup.shearedSpace ↦ (r.toProd.1.1, r.toProd.2)) ⁻¹'
        G₁)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsub) (measure_compl_attractor_eq_zero hw₁ hμ₁)
    have hadd := measure_add_measure_compl
      (hproj₁.measurable hG₁_comp.isClosed.measurableSet) (μ := μ₁)
    rw [hcompl0, add_zero, measure_univ] at hadd
    exact hadd
  have hno_atom_right : ∀ (S : FIFSetup 2 1), S.x = ![0, 1 / 2, 1] →
      ∀ [mS : MeasurableSpace S.shearedSpace], mS = borel S.shearedSpace →
      ∀ (μ : Measure S.shearedSpace), IsIFSInvariantMeasure S.shearedW p μ →
      μ {r : S.shearedSpace | r.toProd.1.1 = 1} = 0 := by
    intro S hSx _ hmS μ hμ
    have _ : BorelSpace S.shearedSpace := ⟨hmS⟩
    have _ : IsProbabilityMeasure μ := hμ.1
    let E : Set S.shearedSpace := {r | r.toProd.1.1 = 1}
    have hcont_S : Continuous (fun t : Icc (S.x 0) (S.x (Fin.last 2)) ↦ S.h t.1) :=
      (continuous_univariateBanachFIF S.hx_strict S.hα_contr S.hq_cont S.hq_join).comp
        continuous_subtype_val
    have hfst_cont : Continuous (fun r : S.shearedSpace ↦ r.toProd.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp
        (ShearedGraphSpace.toProdHomeomorph hcont_S).continuous)
    have hE_meas : MeasurableSet E := (isClosed_eq hfst_cont continuous_const).measurableSet
    have hW_meas : ∀ k : Fin 2, Measurable (S.shearedW k) := fun k ↦
      (S.theorem_W_K le_rfl k).2.continuous.measurable
    have hx0' : S.x 0 = 0 := by rw [hSx]; rfl
    have hx_last : S.x (Fin.last 2) = 1 := by rw [hSx]; rfl
    have hx_cs0 : S.x (Fin.castSucc (0 : Fin 2)) = 0 := by rw [hSx]; rfl
    have hx_su0 : S.x (Fin.succ (0 : Fin 2)) = 1 / 2 := by rw [hSx]; rfl
    have hx_cs1 : S.x (Fin.castSucc (1 : Fin 2)) = 1 / 2 := by rw [hSx]; rfl
    have hx_su1 : S.x (Fin.succ (1 : Fin 2)) = 1 := by rw [hSx]; rfl
    have hpre0 : S.shearedW 0 ⁻¹' E = ∅ := by
      ext r; simp only [mem_preimage, E, mem_empty_iff_false, iff_false]
      let t₀ : ℝ := r.toProd.1.1
      have hr2 : t₀ ≤ 1 := by
        have h : t₀ ≤ S.x (Fin.last 2) := r.toProd.1.2.2
        rwa [hx_last] at h
      change fifSubMap S.x 0 t₀ ≠ 1
      rw [fifSubMap_apply, fifScaleCoeff_apply, fifShiftCoeff_apply, fifScaleCoeff_apply,
        hx_last, hx_cs0, hx_su0, hx0']
      linarith
    have hpre1 : S.shearedW 1 ⁻¹' E ⊆ E := by
      intro r hr
      let t₀ : ℝ := r.toProd.1.1
      have hr' : fifSubMap S.x 1 t₀ = 1 := hr
      change t₀ = 1
      rw [fifSubMap_apply, fifScaleCoeff_apply, fifShiftCoeff_apply, fifScaleCoeff_apply,
        hx_last, hx_cs1, hx_su1, hx0'] at hr'
      linarith
    have heq_m := congrArg (fun m : Measure S.shearedSpace ↦ m E) hμ.2.2.2
    rw [finset_sum_measure_apply, Fin.sum_univ_two] at heq_m
    simp only [smul_apply, smul_eq_mul, Measure.map_apply (hW_meas 0) hE_meas,
      Measure.map_apply (hW_meas 1) hE_meas, hpre0, measure_empty, mul_zero, zero_add] at heq_m
    have hle : (μ E).toReal ≤ p 1 * (μ E).toReal := by
      have h1 : μ E ≤ ENNReal.ofReal (p 1) * μ E :=
        heq_m.le.trans (mul_le_mul_of_nonneg_left (measure_mono hpre1) zero_le)
      have htop : ENNReal.ofReal (p 1) * μ E ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ E)
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 1)] using ENNReal.toReal_mono htop h1
    have hto0 : (μ E).toReal = 0 :=
      le_antisymm (by nlinarith [ENNReal.toReal_nonneg (a := μ E)]) ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (μ E)).mp hto0 |>.resolve_right (measure_ne_top μ E)
  have hinter_G : G₁ ∩ G₂ ⊆ {q : ℝ × EuclideanSpace ℝ (Fin 1) | q.1 = 1} := by
    rintro ⟨t, z⟩ ⟨h1, h2⟩
    rw [Set.mem_graphOn] at h1 h2
    rcases h1 with ⟨hs₁, hz₁⟩
    rcases h2 with ⟨hs₂, hz₂⟩
    rw [eqOn_example44Setup_h hs₁] at hz₁
    rw [hrl_1 hs₂, ← hz₁] at hz₂
    simpa using (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hz₂)
  have hG₁_comp : IsCompact G₁ :=
    graphOn_Icc_compact (example44Setup_domain ▸ example44Setup.continuousOn_h)
  have hG₂_comp : IsCompact G₂ :=
    graphOn_Icc_compact (continuousOn_riemannLiouvilleIntegral zero_lt_one zero_le_one
      (example44Setup_domain ▸ example44Setup.continuousOn_h))
  have hν₁_line : ν₁ {q : ℝ × EuclideanSpace ℝ (Fin 1) | q.1 = 1} = 0 := by
    have hcont₁ : Continuous (fun t : Icc (example44Setup.x 0) (example44Setup.x (Fin.last 2)) ↦
        example44Setup.h t.1) :=
      (continuous_univariateBanachFIF example44Setup.hx_strict example44Setup.hα_contr
        example44Setup.hq_cont example44Setup.hq_join).comp continuous_subtype_val
    have hproj₁ :
        Continuous (fun r : example44Setup.shearedSpace ↦ (r.toProd.1.1, r.toProd.2)) := by
      have hc := (ShearedGraphSpace.toProdHomeomorph hcont₁).continuous
      exact (continuous_subtype_val.comp (continuous_fst.comp hc)).prodMk (continuous_snd.comp hc)
    dsimp [ν₁]
    rw [Measure.map_apply hproj₁.measurable
      (isClosed_eq continuous_fst continuous_const).measurableSet]
    exact hno_atom_right example44Setup rfl rfl μ₁ hμ₁
  have hν₂_line : ν₂ {q : ℝ × EuclideanSpace ℝ (Fin 1) | q.1 = 1} = 0 := by
    let S' := example44Setup.rlSetup 1 zero_lt_one
    have hcont₂ : Continuous (fun t : Icc (S'.x 0) (S'.x (Fin.last 2)) ↦ S'.h t.1) :=
      (continuous_univariateBanachFIF S'.hx_strict S'.hα_contr S'.hq_cont S'.hq_join).comp
        continuous_subtype_val
    have hproj₂ : Continuous (fun r : S'.shearedSpace ↦ (r.toProd.1.1, r.toProd.2)) := by
      have hc := (ShearedGraphSpace.toProdHomeomorph hcont₂).continuous
      exact (continuous_subtype_val.comp (continuous_fst.comp hc)).prodMk (continuous_snd.comp hc)
    dsimp [ν₂]
    rw [Measure.map_apply hproj₂.measurable
      (isClosed_eq continuous_fst continuous_const).measurableSet]
    exact hno_atom_right S' rfl rfl μ₂ hμ₂
  have hν₁_prob : IsProbabilityMeasure ν₁ := by
    have hcont₁ : Continuous (fun t : Icc (example44Setup.x 0) (example44Setup.x (Fin.last 2)) ↦
        example44Setup.h t.1) :=
      (continuous_univariateBanachFIF example44Setup.hx_strict example44Setup.hα_contr
        example44Setup.hq_cont example44Setup.hq_join).comp continuous_subtype_val
    have hproj₁ :
        Continuous (fun r : example44Setup.shearedSpace ↦ (r.toProd.1.1, r.toProd.2)) := by
      have hc := (ShearedGraphSpace.toProdHomeomorph hcont₁).continuous
      exact (continuous_subtype_val.comp (continuous_fst.comp hc)).prodMk (continuous_snd.comp hc)
    have _ : IsProbabilityMeasure μ₁ := hμ₁.1
    exact (Measure.isProbabilityMeasure_map_iff hproj₁.measurable.aemeasurable).mpr hμ₁.1
  have hν₂_prob : IsProbabilityMeasure ν₂ :=
    (((theorem_4_3 example44Setup zero_lt_one).2 le_rfl hp0 hp1).2 μ₂ hμ₂).1
  have hν₁_G₁c : ν₁ G₁ᶜ = 0 := by
    have hadd := measure_add_measure_compl hG₁_comp.isClosed.measurableSet (μ := ν₁)
    rw [hν₁_G₁, measure_univ] at hadd
    simpa using hadd
  have hν₂_G₂c : ν₂ G₂ᶜ = 0 := by
    have hadd := measure_add_measure_compl hG₂_comp.isClosed.measurableSet (μ := ν₂)
    rw [hν₂_G₂, measure_univ] at hadd
    simpa using hadd
  have hν₁_G₂ : ν₁ G₂ = 0 := by
    classical
    have hsub : G₂ ⊆ (G₁ ∩ G₂) ∪ G₁ᶜ := fun q hq ↦
      if hq1 : q ∈ G₁ then Or.inl ⟨hq1, hq⟩ else Or.inr hq1
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
      (by rw [measure_mono_null hinter_G hν₁_line, hν₁_G₁c, add_zero]))) zero_le
  have hν₂_G₁ : ν₂ G₁ = 0 := by
    classical
    have hsub : G₁ ⊆ (G₁ ∩ G₂) ∪ G₂ᶜ := fun q hq ↦
      if hq2 : q ∈ G₂ then Or.inl ⟨hq, hq2⟩ else Or.inr hq2
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
      (by rw [measure_mono_null hinter_G hν₂_line, hν₂_G₂c, add_zero]))) zero_le
  refine ⟨hν₁_G₁, hν₂_G₂, hν₁_G₂, hν₂_G₁, fun hac1 ↦ ?_, fun hac2 ↦ ?_⟩
  · have h := hac1 hν₂_G₁; rw [hν₁_G₁] at h; exact one_ne_zero h
  · have h := hac2 hν₁_G₂; rw [hν₂_G₂] at h; exact one_ne_zero h

end Papers.arxiv_2205_00892
