module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Comerford, Anca Radulescu, Kieran
   Cavanagh, "Mandelbrot sets for fixed template iterations", arXiv:2206.03605,
   https://arxiv.org/abs/2206.03605v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03605.Defs

import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
import PaperLib.Dynamics.Complex.PolynomialLemniscate
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2206_03605.Connectedness
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Topology.ConnectedComponents

/-!
# Boundedness and Compactness of the Fixed-Template Mandelbrot Set

This module formalizes Section 2 of Comerford, Rădulescu, and Cavanagh (`arXiv:2206.03605`):

1. **Unboundedness for non-full templates**: when $2 \le d$ and $s$ omits at least one index
   $i_0 \in \mathrm{Fin}\,D$, the fixed-template Mandelbrot set $\mathcal{M}^s$ is unbounded in
   $\mathbb{C}^D \times \{2, \dots, d\}^D$.
2. **Diameter bound $\mathrm{diam}(\mathcal{K}^s_m) \le 4$**: for $(c, \mathrm{deg}) \in
   \mathcal{M}^s$, conformal inversion of the closed polynomial lemniscate
   $K_n = (Q^s_{m, m+n})^{-1}(\overline{D}(0, R_c))$, the maximum modulus principle applied to the
   reversed monic composition polynomial, and Koebe's one-quarter theorem yield $\lVert z - z_0
   \rVert \le 4$ on $\mathcal{K}^s_m$.
3. **Lemma 2.1 (`iteratedFilledJulia_subset_closedBall_two_of_mem_fixedTemplateMandelbrot`)**:
   combining $\mathrm{diam}(\mathcal{K}^s_m) \le 4$ with rotational symmetry of $z^{d_{s_m}} +
   c_{s_m}$ gives $\mathcal{K}^s_m \subseteq \overline{D}(0, 4/\sqrt{3})$, $|c_{s_m}| \le
   4/\sqrt{3}$, and hence $\mathcal{K}^s_m \subseteq \overline{D}(0, 2)$ for all $m \ge 0$.
4. **Lemma 2.2 (`isCompact_fixedTemplateMandelbrot`)**: when $s$ is a full template, every index
   $i \in \mathrm{Fin}\,D$ occurs at some step $m_i$, so $c_i \in \mathcal{K}^s_{m_i + 1}
   \subseteq \overline{D}(0, 2)$ and $\mathcal{M}^s$ is a compact subset of
   $\overline{D}(0, 2)^D \times \{2, \dots, d\}^D$.

## Main declarations

- `Papers.arxiv_2206_03605.not_isBounded_fixedTemplateMandelbrot_of_not_isFullTemplate`
- `Papers.arxiv_2206_03605.diam_iteratedFilledJulia_le_four_of_mem_fixedTemplateMandelbrot`
- `Papers.arxiv_2206_03605
  .iteratedFilledJulia_subset_closedBall_two_of_mem_fixedTemplateMandelbrot`
- `Papers.arxiv_2206_03605.fixedTemplateMandelbrot_subset_closedDiscParamBox_two`
- `Papers.arxiv_2206_03605.isCompact_fixedTemplateMandelbrot`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.03605v1`):
- Section 2, line 167 (unboundedness for non-full templates):
  `not_isBounded_fixedTemplateMandelbrot_of_not_isFullTemplate`.
- Section 2, Lemma 2.1 (`\label{boundedness1}`, lines 175–192):
  `diam_iteratedFilledJulia_le_four_of_mem_fixedTemplateMandelbrot`,
  `iteratedFilledJulia_subset_closedBall_two_of_mem_fixedTemplateMandelbrot`.
- Section 2, Lemma 2.2 (`\label{boundedness2}`, lines 195–202):
  `fixedTemplateMandelbrot_subset_closedDiscParamBox_two`, `isCompact_fixedTemplateMandelbrot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_03605

open Bornology Filter Function Metric Polynomial Set
open scoped Polynomial Topology

/-! ### Unboundedness for Non-Full Templates -/

private lemma templateComp_zero_const' {D : ℕ} {deg : Fin D → ℕ} (hdeg : ∀ i, 1 ≤ deg i)
    (s : ℕ → Fin D) (m n : ℕ) : templateComp (fun _ ↦ 0) deg s m n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [templateComp_succ_of_le _ deg s hmn, ih, templateStepMap_zero _ s (hdeg (s n))]
    · exact templateComp_of_le _ deg s (by omega) 0

/-- When $2 \le d$ and $s : \mathbb{N} \to \mathrm{Fin}\,D$ is not a full template, the
fixed-template Mandelbrot set $\mathcal{M}^s$ is unbounded in
$(\mathrm{Fin}\,D \to \mathbb{C}) \times (\mathrm{Fin}\,D \to \mathbb{N})$. -/
theorem not_isBounded_fixedTemplateMandelbrot_of_not_isFullTemplate {D d : ℕ} (hd : 2 ≤ d)
    {s : ℕ → Fin D} (hnot : ¬ IsFullTemplate s) :
    ¬ Bornology.IsBounded (fixedTemplateMandelbrot d s) := by
  intro hbdd
  rw [isFullTemplate_iff, not_forall] at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  push Not at hi₀
  let deg₀ : Fin D → ℕ := fun _ ↦ 2
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall ((fun _ : Fin D ↦ (0 : ℂ)), deg₀)
  let c₁ : Fin D → ℂ := fun i ↦ if i = i₀ then ((|R| + 1 : ℝ) : ℂ) else 0
  have hp₁ : (c₁, deg₀) ∈ fixedTemplateMandelbrot d s := by
    rw [mem_fixedTemplateMandelbrot_iff]
    refine ⟨fun _ ↦ ⟨le_rfl, hd⟩, (isBounded_singleton (x := (0 : ℂ))).subset ?_⟩
    rintro _ ⟨m, n, _, rfl⟩
    have hcongr : templateComp c₁ deg₀ s m n 0 = templateComp (fun _ ↦ 0) deg₀ s m n 0 :=
      templateComp_congr
        (fun k _ _ ↦ by
          dsimp only [c₁]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (hi₀ k))
        (fun _ _ _ ↦ rfl) 0
    rw [hcongr, templateComp_zero_const' (fun _ ↦ by norm_num) s m n]
    exact mem_singleton 0
  have hdist_le : dist (c₁, deg₀) ((fun _ : Fin D ↦ (0 : ℂ)), deg₀) ≤ R := by
    simpa [Metric.mem_closedBall, dist_comm] using hR hp₁
  have hcoord : ‖c₁ i₀‖ ≤ dist (c₁, deg₀) ((fun _ : Fin D ↦ (0 : ℂ)), deg₀) := by
    calc
      ‖c₁ i₀‖ = dist (c₁ i₀) 0 := (dist_zero_right _).symm
      _ ≤ dist c₁ (fun _ : Fin D ↦ (0 : ℂ)) :=
          dist_le_pi_dist c₁ (fun _ : Fin D ↦ (0 : ℂ)) i₀
      _ ≤ dist (c₁, deg₀) ((fun _ : Fin D ↦ (0 : ℂ)), deg₀) := le_max_left _ _
  have hc₁_norm : ‖c₁ i₀‖ = |R| + 1 := by
    simp only [c₁, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg (abs_nonneg R) zero_le_one)]
  linarith [le_abs_self R]

/-! ### Conformal Inversion and Koebe Diameter Bound $\mathrm{diam}(\mathcal{K}^s_m) \le 4$ -/

private lemma norm_templateComp_lt_escapeRadius_of_mem_iteratedFilledJulia {D : ℕ}
    {c : Fin D → ℂ} {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i) {s : ℕ → Fin D} {m : ℕ}
    {z : ℂ} (hz : z ∈ iteratedFilledJulia c deg s m) {n : ℕ} (hmn : m ≤ n) :
    ‖templateComp c deg s m n z‖ < templateEscapeRadius c := by
  have hle := (mem_iteratedFilledJulia_iff_forall_norm_le hdeg).mp hz n hmn
  by_contra hnot; push Not at hnot
  have hle' := (mem_iteratedFilledJulia_iff_forall_norm_le hdeg).mp hz (n + 1) (by omega)
  rw [templateComp_succ_of_le c deg s hmn, templateStepMap_def, unicriticalStepMap_def] at hle'
  have hz3 : 3 ≤ ‖templateComp c deg s m n z‖ := (three_le_templateEscapeRadius c).trans hnot
  have hc_le : ‖c (s n)‖ ≤ ‖templateComp c deg s m n z‖ := by
    linarith [norm_add_one_le_templateEscapeRadius c (s n)]
  have hpow : ‖templateComp c deg s m n z‖ ^ 2 ≤ ‖templateComp c deg s m n z‖ ^ deg (s n) :=
    pow_le_pow_right₀ (by linarith) (hdeg (s n))
  have htri : ‖templateComp c deg s m n z‖ ^ deg (s n) - ‖c (s n)‖ ≤
      ‖templateComp c deg s m n z ^ deg (s n) + c (s n)‖ := by
    simpa only [norm_pow, sub_neg_eq_add, norm_neg] using
      norm_sub_norm_le (templateComp c deg s m n z ^ deg (s n)) (-c (s n))
  nlinarith [templateEscapeRadius_pos c]

private noncomputable def revPoly (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff (P.natDegree - k)) * Polynomial.X ^ k

private lemma eval_revPoly_zero_eq_one {P : ℂ[X]} (hP : P.Monic) :
    (revPoly P).eval 0 = 1 := by
  dsimp only [revPoly]
  rw [← Polynomial.coe_evalRingHom, map_sum,
    Finset.sum_eq_single 0 (fun k _ hk0 ↦ by simp [zero_pow hk0]) (fun h0 ↦ by simp at h0)]
  simp only [Nat.sub_zero, pow_zero, mul_one, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  exact hP.leadingCoeff

private lemma eval_revPoly_of_ne_zero (P : ℂ[X]) {w : ℂ} (hw : w ≠ 0) :
    (revPoly P).eval w = w ^ P.natDegree * P.eval w⁻¹ := by
  dsimp only [revPoly]
  rw [← Polynomial.coe_evalRingHom, map_sum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _), Finset.mul_sum,
    ← Finset.sum_range_reflect (fun k ↦ (Polynomial.evalRingHom w)
      (Polynomial.C (P.coeff (P.natDegree - k)) * Polynomial.X ^ k)) (P.natDegree + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hsub : P.natDegree + 1 - 1 - k = P.natDegree - k := by omega
  simp only [hsub, Nat.sub_sub_self hk_le, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, inv_pow]
  rw [← mul_assoc, mul_comm (w ^ P.natDegree), mul_assoc]
  congr 1
  have hpow : w ^ (P.natDegree - k) * w ^ k = w ^ P.natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  calc
    w ^ (P.natDegree - k) = w ^ (P.natDegree - k) * w ^ k * (w ^ k)⁻¹ :=
      (mul_inv_cancel_right₀ (pow_ne_zero k hw) _).symm
    _ = w ^ P.natDegree * (w ^ k)⁻¹ := by rw [hpow]

private lemma invertedClosedDomain_props {K : Set ℂ} (hKcpt : IsCompact K) (hKc : IsConnected K)
    (hKcompl : IsConnected Kᶜ) (h0_int : (0 : ℂ) ∈ interior K) :
    let Ω : Set ℂ := {w : ℂ | w = 0 ∨ w⁻¹ ∈ Kᶜ}
    IsOpen Ω ∧ IsConnected Ω ∧ IsBounded Ω ∧ Ω ≠ Set.univ ∧ TauCeti.filledHull Ω ⊆ Ω := by
  intro Ω
  have h0K : (0 : ℂ) ∈ K := interior_subset h0_int
  have hΩ_sdiff : Ω \ {0} = (fun w : ℂ ↦ w⁻¹) '' Kᶜ := by
    ext u
    simp only [Ω, Set.mem_sdiff, mem_image, mem_compl_iff]
    constructor
    · rintro ⟨h0 | hu, hne⟩
      · exact absurd h0 hne
      · exact ⟨u⁻¹, hu, inv_inv u⟩
    · rintro ⟨w, hwK, rfl⟩
      have hw0 : w ≠ 0 := fun h ↦ by subst h; exact hwK h0K
      exact ⟨Or.inr (by rwa [inv_inv]), inv_ne_zero hw0⟩
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      obtain ⟨M, hM_pos, hM⟩ := hKcpt.isBounded.exists_pos_norm_le
      refine Metric.mem_nhds_iff.mpr ⟨M⁻¹, inv_pos.mpr hM_pos, fun u hu ↦ ?_⟩
      by_cases hu0 : u = 0
      · exact Or.inl hu0
      · right
        intro huK
        have hle : ‖u⁻¹‖ ≤ M := hM u⁻¹ huK
        rw [norm_inv] at hle
        rw [Metric.mem_ball, dist_zero_right] at hu
        have hgt : M < ‖u‖⁻¹ := (lt_inv_comm₀ (norm_pos_iff.mpr hu0) hM_pos).mp hu
        linarith
    · have hwinv : w⁻¹ ∈ Kᶜ := hw.resolve_left hw0
      have hnhds : (fun u : ℂ ↦ u⁻¹) ⁻¹' Kᶜ ∈ 𝓝 w :=
        (continuousAt_inv₀ hw0).preimage_mem_nhds (hKcpt.isClosed.isOpen_compl.mem_nhds hwinv)
      filter_upwards [hnhds, isOpen_ne.mem_nhds hw0] with u hu _
      exact Or.inr hu
  obtain ⟨r₀, hr₀_pos, hr₀K⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  have hΩ_bdd : IsBounded Ω := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := r₀⁻¹)).subset fun u hu ↦ ?_
    rw [mem_closedBall, dist_zero_right]
    by_cases hu0 : u = 0
    · subst hu0; simp [hr₀_pos.le]
    · have huinv : u⁻¹ ∉ K := hu.resolve_left hu0
      have hle : r₀ ≤ ‖u⁻¹‖ := by
        by_contra hlt; push Not at hlt
        exact huinv (hr₀K (by simpa [Metric.mem_ball, dist_zero_right] using hlt))
      rw [norm_inv] at hle
      exact (le_inv_comm₀ hr₀_pos (norm_pos_iff.mpr hu0)).mp hle
  have hΩ_ne_univ : Ω ≠ Set.univ := fun huniv ↦
    NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ hΩ_bdd)
  have hΩ_conn : IsConnected Ω := by
    have hcont : ContinuousOn (fun w : ℂ ↦ w⁻¹) Kᶜ := fun w hw ↦
      (continuousAt_inv₀ (fun h0 ↦ by subst h0; exact hw h0K)).continuousWithinAt
    have hsc : IsConnected (Ω \ {0}) := hΩ_sdiff ▸ hKcompl.image _ hcont
    obtain ⟨M, hM_pos, hM⟩ := hKcpt.isBounded.exists_pos_norm_le
    have h0_cl : (0 : ℂ) ∈ closure (Ω \ {0}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (ε / 2) (M⁻¹ / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (inv_pos.mpr hM_pos))
      refine ⟨(δ : ℂ), ⟨Or.inr fun hK ↦ ?_, by simp [hδ_pos.ne']⟩, ?_⟩
      · have hle : ‖((δ : ℂ))⁻¹‖ ≤ M := hM _ hK
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] at hle
        have hlt : δ < M⁻¹ := (min_le_right _ _).trans_lt (half_lt_self (inv_pos.mpr hM_pos))
        have hgt : M < δ⁻¹ := (lt_inv_comm₀ hδ_pos hM_pos).mp hlt
        linarith
      · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    refine ⟨⟨0, Or.inl rfl⟩, hsc.isPreconnected.subset_closure (fun u hu ↦ hu.1) ?_⟩
    intro u hu
    rcases eq_or_ne u 0 with rfl | hne
    · exact h0_cl
    · exact subset_closure ⟨hu, hne⟩
  have hΩ_hull : TauCeti.filledHull Ω ⊆ Ω := by
    intro a ha
    by_contra haΩ
    have ha0 : a ≠ 0 := fun h0 ↦ haΩ (Or.inl h0)
    have hainvK : a⁻¹ ∈ K := by
      by_contra hnot; exact haΩ (Or.inr hnot)
    obtain ⟨V₀, hV₀_open, haV₀, hV₀_cpt, hfr₀⟩ :=
      hΩ_open.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
        (Metric.isCompact_of_isClosed_isBounded hΩ_open.isClosed_compl.connectedComponentIn
          (TauCeti.mem_filledHull_iff.mp ha))
    let V : Set ℂ := V₀ \ {0}
    have hV_open : IsOpen V := hV₀_open.sdiff isClosed_singleton
    have haV : a ∈ V := ⟨haV₀ (mem_connectedComponentIn haΩ), ha0⟩
    have hV_cpt : IsCompact (closure V) :=
      hV₀_cpt.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
    have hfrV : frontier V ⊆ Ω := fun u hu ↦ by
      by_cases hu0 : u = 0
      · exact Or.inl hu0
      · have hu_cl : u ∈ closure V₀ := closure_mono sdiff_subset hu.1
        have hu_not : u ∉ V₀ := fun h ↦ hu.2 (hV_open.interior_eq.symm ▸ ⟨h, hu0⟩)
        by_contra huΩ
        exact disjoint_left.mp hfr₀ ⟨hu_cl, hV₀_open.interior_eq.symm ▸ hu_not⟩ huΩ
    let U : Set ℂ := {u : ℂ | u ≠ 0 ∧ u⁻¹ ∈ V}
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro u hu
      filter_upwards [isOpen_ne.mem_nhds hu.1,
        (continuousAt_inv₀ hu.1).preimage_mem_nhds (hV_open.mem_nhds hu.2)] with x hx0 hxV
      exact ⟨hx0, hxV⟩
    obtain ⟨C, hC_pos, hC⟩ := hV_cpt.isBounded.exists_pos_norm_le
    have h0_not_clU : (0 : ℂ) ∉ closure U := by
      rw [Metric.mem_closure_iff, not_forall]
      refine ⟨C⁻¹, ?_⟩
      push Not
      refine ⟨inv_pos.mpr hC_pos, fun u hu ↦ ?_⟩
      have hle : ‖u⁻¹‖ ≤ C := hC u⁻¹ (subset_closure hu.2)
      rw [norm_inv] at hle
      rw [dist_zero_left]
      exact (inv_le_comm₀ (norm_pos_iff.mpr hu.1) hC_pos).mp hle
    have hainvU : a⁻¹ ∈ U := ⟨inv_ne_zero ha0, by rwa [inv_inv]⟩
    have hfrU : frontier U ⊆ Kᶜ := fun u hu ↦ by
      have hu0 : u ≠ 0 := fun h0 ↦ h0_not_clU (h0 ▸ hu.1)
      have hu_clV : u⁻¹ ∈ closure V :=
        (continuousAt_inv₀ hu0).continuousWithinAt.mem_closure hu.1 fun x hx ↦ hx.2
      have hu_notV : u⁻¹ ∉ V := fun h ↦ hu.2 (hU_open.interior_eq.symm ▸ ⟨hu0, h⟩)
      have huΩ : u⁻¹ ∈ Ω := hfrV ⟨hu_clV, hV_open.interior_eq.symm ▸ hu_notV⟩
      have huinv0 : u⁻¹ ≠ 0 := inv_ne_zero hu0
      have hres := huΩ.resolve_left huinv0
      rwa [inv_inv] at hres
    have hK_sub : K ⊆ U ∪ (closure U)ᶜ := fun x hxK ↦ by
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · right; intro hx_cl
        exact hfrU ⟨hx_cl, hU_open.interior_eq.symm ▸ hxU⟩ hxK
    have hdisj : Disjoint (K ∩ U) (K ∩ (closure U)ᶜ) :=
      Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_compl_right.mono_left subset_closure)
    obtain ⟨w, hwK, hwU, hw_not⟩ := hKc.isPreconnected U (closure U)ᶜ hU_open
      isClosed_closure.isOpen_compl hK_sub ⟨a⁻¹, hainvK, hainvU⟩ ⟨0, h0K, h0_not_clU⟩
    exact disjoint_left.mp hdisj ⟨hwK, hwU⟩ ⟨hwK, hw_not⟩
  exact ⟨hΩ_open, hΩ_conn, hΩ_bdd, hΩ_ne_univ, hΩ_hull⟩

private lemma conformally_bounded_diam_step {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) {m : ℕ}
    (h0 : ∀ k, m ≤ k → (0 : ℂ) ∈ iteratedFilledJulia c deg s k)
    {z z₀ : ℂ} (hz : z ∈ iteratedFilledJulia c deg s m)
    (hz₀ : z₀ ∈ iteratedFilledJulia c deg s m) (hne : z ≠ z₀) (n : ℕ) :
    ‖z - z₀‖ ^ (templateCompPoly c deg s m (m + n)).natDegree ≤
      4 ^ (templateCompPoly c deg s m (m + n)).natDegree * templateEscapeRadius c := by
  let N : ℕ := m + n
  let R : ℝ := templateEscapeRadius c
  let P : ℂ[X] := templateCompPoly c deg s m N
  let f : ℂ → ℂ := templateComp c deg s m N
  let D_n : ℕ := P.natDegree
  have hR_pos : 0 < R := templateEscapeRadius_pos c
  have hP_monic : P.Monic := monic_templateCompPoly c (fun i ↦ Nat.one_le_of_lt (hdeg i)) s m N
  have hdegP : 0 < D_n := natDegree_templateCompPoly_pos c (fun i ↦ Nat.one_le_of_lt (hdeg i)) s m N
  have hev : P.eval = f := funext (eval_templateCompPoly c deg s m N)
  have hf_cont : Continuous f := continuous_templateComp c deg s m N
  have hf_open : IsOpenMap f := isOpenMap_templateComp (fun i ↦ Nat.one_le_of_lt (hdeg i)) s m N
  have h0_ball : (0 : ℂ) ∈ f ⁻¹' Metric.ball 0 R := by
    rw [mem_preimage, Metric.mem_ball, dist_zero_right]
    exact norm_templateComp_lt_escapeRadius_of_mem_iteratedFilledJulia hdeg (h0 m le_rfl)
      (Nat.le_add_right m n)
  have hz_ball : z ∈ f ⁻¹' Metric.ball 0 R := by
    rw [mem_preimage, Metric.mem_ball, dist_zero_right]
    exact norm_templateComp_lt_escapeRadius_of_mem_iteratedFilledJulia hdeg hz
      (Nat.le_add_right m n)
  have hz₀_ball : z₀ ∈ f ⁻¹' Metric.ball 0 R := by
    rw [mem_preimage, Metric.mem_ball, dist_zero_right]
    exact norm_templateComp_lt_escapeRadius_of_mem_iteratedFilledJulia hdeg hz₀
      (Nat.le_add_right m n)
  let W_open : Set ℂ := f ⁻¹' Metric.ball 0 R
  let K_n : Set ℂ := f ⁻¹' Metric.closedBall 0 R
  have hW_conn : IsConnected W_open := isConnected_preimage_ball_escapeRadius hdeg s h0 n
  have hKn_eq_cl : K_n = closure W_open := by
    have hcl : closure (Metric.ball (0 : ℂ) R) = Metric.closedBall 0 R :=
      closure_ball (0 : ℂ) hR_pos.ne'
    dsimp only [K_n, W_open]
    rw [← hcl]
    exact hf_open.preimage_closure_eq_closure_preimage hf_cont _
  have hKn_cpt : IsCompact K_n := by
    have hb : IsBounded (P.eval ⁻¹' Metric.closedBall (0 : ℂ) R) :=
      Polynomial.isBounded_preimage_eval_of_isBounded hdegP isBounded_closedBall
    rw [hev] at hb
    exact Metric.isCompact_of_isClosed_isBounded (isClosed_closedBall.preimage hf_cont) hb
  have hKn_conn : IsConnected K_n := hKn_eq_cl ▸ hW_conn.closure
  have hKn_compl : IsConnected K_nᶜ := by
    have hc := Polynomial.isConnected_compl_preimage_closedBall hdegP R
    rwa [hev] at hc
  have h0_int : (0 : ℂ) ∈ interior K_n :=
    mem_interior.mpr ⟨W_open, preimage_mono ball_subset_closedBall,
      isOpen_ball.preimage hf_cont, h0_ball⟩
  have hzK : z ∈ K_n := preimage_mono ball_subset_closedBall hz_ball
  have hz₀K : z₀ ∈ K_n := preimage_mono ball_subset_closedBall hz₀_ball
  let Ω : Set ℂ := {w : ℂ | w = 0 ∨ w⁻¹ ∈ K_nᶜ}
  obtain ⟨hΩo, hΩc, hΩb, hΩ_ne, hΩ_hull⟩ :=
    invertedClosedDomain_props hKn_cpt hKn_conn hKn_compl h0_int
  have hΩ_sc : IsSimplyConnected Ω :=
    TauCeti.isSimplyConnected_of_filledHull_subset hΩo hΩc hΩ_hull
  obtain ⟨Ψ, hΨ⟩ := TauCeti.exists_isNormalizedRiemannMapOn hΩo hΩ_sc hΩ_ne (Or.inl rfl)
  let Φ : ℂ → ℂ := Function.invFunOn Ψ Ω
  have hΦ_bij : BijOn Φ (Metric.ball 0 1) Ω := by
    refine ⟨fun ζ hζ ↦ Function.invFunOn_mem (hΨ.surjOn hζ),
      fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ ?_, fun w hw ↦ ⟨Ψ w, hΨ.mapsTo hw, ?_⟩⟩
    · rw [← hΨ.surjOn.rightInvOn_invFunOn hζ₁, ← hΨ.surjOn.rightInvOn_invFunOn hζ₂]
      exact congr_arg Ψ heq
    · have h0' := hΨ.injOn.leftInvOn_invFunOn hw
      simpa only [Φ] using h0'
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 1) := by
    have hinv := DifferentiableOn.invFunOn hΨ.differentiableOn hΩo hΨ.injOn
    rw [hΨ.image_eq] at hinv
    exact hinv
  have hΦ0 : Φ 0 = 0 := by
    have h0' := hΨ.injOn.leftInvOn_invFunOn hΨ.base_mem
    simpa only [Φ, hΨ.map_base] using h0'
  have h0Ω : Φ 0 ∈ Ω := by rw [hΦ0]; exact hΨ.base_mem
  have hΦ_deriv_ne : deriv Φ 0 ≠ 0 := by
    have hev_id : Ψ ∘ Φ =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with ζ hζ
      exact hΨ.surjOn.rightInvOn_invFunOn hζ
    have hchain : deriv (Ψ ∘ Φ) 0 = deriv id 0 := hev_id.deriv_eq
    rw [deriv_comp 0 (hΨ.differentiableOn.differentiableAt (hΩo.mem_nhds h0Ω))
      (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))),
      hΦ0, deriv_id (0 : ℂ)] at hchain
    exact right_ne_zero_of_mul_eq_one hchain
  have hΦ_ne_zero : ∀ {ζ : ℂ}, ζ ∈ Metric.ball 0 1 → ζ ≠ 0 → Φ ζ ≠ 0 := fun hζ hζ0 h0' ↦
    hζ0 (hΦ_bij.injOn hζ (mem_ball_self one_pos) (h0'.trans hΦ0.symm))
  have hdslope_ne : ∀ ζ ∈ Metric.ball 0 1, dslope Φ 0 ζ ≠ 0 := by
    intro ζ hζ
    by_cases hζ0 : ζ = 0
    · subst hζ0; rw [dslope_same]; exact hΦ_deriv_ne
    · rw [dslope_of_ne Φ hζ0, slope_def_field, sub_zero, hΦ0, sub_zero]
      exact div_ne_zero (hΦ_ne_zero hζ hζ0) hζ0
  let g : ℂ → ℂ := fun ζ ↦ (revPoly P).eval (Φ ζ) / (dslope Φ 0 ζ) ^ D_n
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    ((revPoly P).differentiable.comp_differentiableOn hΦ_diff).div
      (((Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hΦ_diff).pow D_n)
      fun ζ hζ ↦ pow_ne_zero D_n (hdslope_ne ζ hζ)
  have hg0 : g 0 = 1 / (deriv Φ 0) ^ D_n := by
    dsimp only [g]
    rw [hΦ0, eval_revPoly_zero_eq_one hP_monic, dslope_same]
  have hg_ne : ∀ {ζ : ℂ}, ζ ∈ Metric.ball 0 1 → ζ ≠ 0 → g ζ = ζ ^ D_n * f (Φ ζ)⁻¹ := by
    intro ζ hζ hζ0
    have hΦζ0 : Φ ζ ≠ 0 := hΦ_ne_zero hζ hζ0
    dsimp only [g]
    rw [eval_revPoly_of_ne_zero P hΦζ0, eval_templateCompPoly, dslope_of_ne Φ hζ0,
      slope_def_field, sub_zero, hΦ0, sub_zero, div_pow]
    field_simp [pow_ne_zero D_n hΦζ0, pow_ne_zero D_n hζ0]
    rfl
  have hg0_le : ‖g 0‖ ≤ R := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hKn_sub : K_n ⊆ f ⁻¹' Metric.ball 0 (R + ε) :=
      preimage_mono (Metric.closedBall_subset_ball (by linarith))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      hKn_cpt.exists_thickening_subset_open (isOpen_ball.preimage hf_cont) hKn_sub
    let L : Set ℂ := {w : ℂ | w = 0 ∨ w⁻¹ ∉ Metric.thickening δ K_n}
    have hL_sub_Ω : L ⊆ Ω := fun w hw ↦ hw.imp_right fun hnot hwK ↦
      hnot (Metric.self_subset_thickening hδ_pos _ hwK)
    have hL_closed : IsClosed L := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro w hw
      have hw0 : w ≠ 0 := fun h0 ↦ hw (Or.inl h0)
      have hwinv : w⁻¹ ∈ Metric.thickening δ K_n := by
        by_contra hnot; exact hw (Or.inr hnot)
      filter_upwards [isOpen_ne.mem_nhds hw0,
        (continuousAt_inv₀ hw0).preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds hwinv)] with u
        hu0 huT hL
      rcases hL with rfl | hnot
      · exact hu0 rfl
      · exact hnot huT
    have hL_cpt : IsCompact L :=
      Metric.isCompact_of_isClosed_isBounded hL_closed (hΩb.subset hL_sub_Ω)
    have hΨL_cpt : IsCompact (Ψ '' L) := hL_cpt.image_of_continuousOn
      (hΨ.differentiableOn.continuousOn.mono hL_sub_Ω)
    have hΨL_ne : (Ψ '' L).Nonempty := ⟨Ψ 0, 0, Or.inl rfl, rfl⟩
    obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := hΨL_cpt.exists_isMaxOn hΨL_ne continuous_norm.continuousOn
    have hu₀_lt : ‖u₀‖ < 1 := by
      rcases hu₀_mem with ⟨w, hwL, rfl⟩
      simpa [Metric.mem_ball, dist_zero_right] using hΨ.mapsTo (hL_sub_Ω hwL)
    let r : ℝ := (‖u₀‖ + 1) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg u₀]
    have hr_lt : r < 1 := by dsimp [r]; linarith
    have hfr_le : ∀ ζ ∈ frontier (Metric.closedBall (0 : ℂ) r), ‖g ζ‖ ≤ R + ε := by
      intro ζ hζ
      rw [frontier_closedBall (0 : ℂ) hr_pos.ne', mem_sphere_zero_iff_norm] at hζ
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hζ]; exact hr_lt
      have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ; linarith
      have hΦζL : Φ ζ ∉ L := fun hmem ↦ by
        have hΨΦ : Ψ (Φ ζ) = ζ := hΨ.surjOn.rightInvOn_invFunOn hζ_ball
        have hle : ‖ζ‖ ≤ ‖u₀‖ := hu₀_max ⟨Φ ζ, hmem, hΨΦ⟩
        dsimp [r] at hζ; linarith
      have hinv_th : (Φ ζ)⁻¹ ∈ Metric.thickening δ K_n := by
        by_contra hnot; exact hΦζL (Or.inr hnot)
      have hf_lt : ‖f (Φ ζ)⁻¹‖ < R + ε := by
        simpa [mem_preimage, mem_ball, dist_zero_right] using hδ_sub hinv_th
      rw [hg_ne hζ_ball hζ0, norm_mul, norm_pow, hζ]
      calc
        r ^ D_n * ‖f (Φ ζ)⁻¹‖ ≤ 1 * (R + ε) :=
          mul_le_mul (pow_le_one₀ hr_pos.le hr_lt.le) hf_lt.le (norm_nonneg _) zero_le_one
        _ = R + ε := one_mul _
    have hg_dc : DiffContOnCl ℂ g (Metric.closedBall (0 : ℂ) r) :=
      (hg_diff.mono (by
        rw [isClosed_closedBall.closure_eq]
        exact Metric.closedBall_subset_ball hr_lt)).diffContOnCl
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hg_dc hfr_le
      (subset_closure (Metric.mem_closedBall_self hr_pos.le))
  rw [hg0, norm_div, norm_one, norm_pow] at hg0_le
  have hderiv_pow_pos : 0 < ‖deriv Φ 0‖ ^ D_n := pow_pos (norm_pos_iff.mpr hΦ_deriv_ne) D_n
  have hcap : 1 ≤ R * ‖deriv Φ 0‖ ^ D_n := by
    have hmul := (div_le_iff₀ hderiv_pow_pos).mp hg0_le
    linarith [mul_comm R (‖deriv Φ 0‖ ^ D_n)]
  let h : ℂ → ℂ := fun ζ ↦ Φ ζ / (deriv Φ 0 * (1 - z₀ * Φ ζ))
  have hden_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 - z₀ * Φ ζ ≠ 0 := by
    intro ζ hζ
    by_cases hζ0 : ζ = 0
    · subst hζ0; simp [hΦ0]
    · have hΦζ0 : Φ ζ ≠ 0 := hΦ_ne_zero hζ hζ0
      have hinvK : (Φ ζ)⁻¹ ∉ K_n := (hΦ_bij.mapsTo hζ).resolve_left hΦζ0
      intro hsub
      have hmul1 : z₀ * Φ ζ = 1 := (sub_eq_zero.mp hsub).symm
      have hz₀_eq : z₀ = (Φ ζ)⁻¹ := eq_inv_of_mul_eq_one_left hmul1
      exact hinvK (hz₀_eq ▸ hz₀K)
  have hh_sch : Complex.IsSchlicht h := by
    have hd_h : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt h (deriv Φ ζ / (deriv Φ 0 * (1 - z₀ * Φ ζ) ^ 2)) ζ := by
      intro ζ hζ
      have hdΦ := (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
      have h1 : HasDerivAt (fun ζ : ℂ ↦ deriv Φ 0 * (1 - z₀ * Φ ζ))
          (deriv Φ 0 * (-(z₀ * deriv Φ ζ))) ζ :=
        ((hdΦ.const_mul z₀).const_sub (1 : ℂ)).const_mul (deriv Φ 0)
      have hden := mul_ne_zero hΦ_deriv_ne (hden_ne ζ hζ)
      refine (hdΦ.div h1 hden).congr_deriv ?_
      field_simp [hΦ_deriv_ne, hden_ne ζ hζ]
      ring
    refine Complex.isSchlicht_iff.mpr
      ⟨fun ζ hζ ↦ (hd_h ζ hζ).differentiableAt.differentiableWithinAt, ?_,
        by simp [h, hΦ0], ?_⟩
    · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
      dsimp only [h] at heq
      have hd1 := mul_ne_zero hΦ_deriv_ne (hden_ne ζ₁ hζ₁)
      have hd2 := mul_ne_zero hΦ_deriv_ne (hden_ne ζ₂ hζ₂)
      rw [div_eq_div_iff hd1 hd2] at heq
      have hΦeq : Φ ζ₁ = Φ ζ₂ := by
        have h1 : deriv Φ 0 * (Φ ζ₁ - Φ ζ₂) = 0 := by
          calc
            deriv Φ 0 * (Φ ζ₁ - Φ ζ₂) =
                Φ ζ₁ * (deriv Φ 0 * (1 - z₀ * Φ ζ₂)) -
                  Φ ζ₂ * (deriv Φ 0 * (1 - z₀ * Φ ζ₁)) := by ring
            _ = 0 := sub_eq_zero.mpr heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hΦ_deriv_ne)
      exact hΦ_bij.injOn hζ₁ hζ₂ hΦeq
    · rw [(hd_h 0 (mem_ball_self one_pos)).deriv, hΦ0]
      field_simp [hΦ_deriv_ne]
      ring
  let w₀ : ℂ := (deriv Φ 0 * (z - z₀))⁻¹
  have hw₀_not : w₀ ∉ h '' Metric.ball (0 : ℂ) 1 := by
    rintro ⟨ζ, hζ, heq⟩
    have hdiff_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
    have hw₀_ne : w₀ ≠ 0 := inv_ne_zero (mul_ne_zero hΦ_deriv_ne hdiff_ne)
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h, h0, hΦ0] at heq; exact hw₀_ne heq.symm
    have hΦζ0 : Φ ζ ≠ 0 := hΦ_ne_zero hζ hζ0
    dsimp only [h, w₀] at heq
    have hd1 := mul_ne_zero hΦ_deriv_ne (hden_ne ζ hζ)
    have hd2 := mul_ne_zero hΦ_deriv_ne hdiff_ne
    have hcross : Φ ζ * (deriv Φ 0 * (z - z₀)) = deriv Φ 0 * (1 - z₀ * Φ ζ) := by
      have hmul := congr_arg (fun u ↦ u * (deriv Φ 0 * (1 - z₀ * Φ ζ)) *
        (deriv Φ 0 * (z - z₀))) heq
      rw [div_mul_cancel₀ _ hd1] at hmul
      rw [hmul]
      field_simp [hd2]
    have hmul1 : Φ ζ * z = 1 := by
      have h1 : deriv Φ 0 * (Φ ζ * z - 1) = 0 := by
        calc
          deriv Φ 0 * (Φ ζ * z - 1) =
              Φ ζ * (deriv Φ 0 * (z - z₀)) - deriv Φ 0 * (1 - z₀ * Φ ζ) := by ring
          _ = 0 := sub_eq_zero.mpr hcross
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hΦ_deriv_ne)
    have hz_eq : z = (Φ ζ)⁻¹ := eq_inv_of_mul_eq_one_right hmul1
    exact ((hΦ_bij.mapsTo hζ).resolve_left hΦζ0) (hz_eq ▸ hzK)
  have hkoebe : (1 / 4 : ℝ) ≤ ‖w₀‖ := by
    calc
      (1 / 4 : ℝ) ≤ Complex.koebeRadius (h '' Metric.ball 0 1) :=
        Complex.quarter_le_koebeRadius_of_isSchlicht hh_sch
      _ = Metric.infDist 0 (h '' Metric.ball 0 1)ᶜ := Complex.koebeRadius_def _
      _ ≤ dist 0 w₀ := Metric.infDist_le_dist_of_mem hw₀_not
      _ = ‖w₀‖ := dist_zero_left w₀
  rw [norm_inv, norm_mul] at hkoebe
  have hderiv_pos : 0 < ‖deriv Φ 0‖ := norm_pos_iff.mpr hΦ_deriv_ne
  have hdist_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hkoebe' : ‖z - z₀‖ ≤ 4 / ‖deriv Φ 0‖ := by
    have h1 : ‖deriv Φ 0‖ * ‖z - z₀‖ ≤ 4 := by
      have hinv := (le_inv_comm₀ (by norm_num) (mul_pos hderiv_pos hdist_pos)).mp hkoebe
      linarith
    exact (le_div_iff₀' hderiv_pos).mpr h1
  calc
    ‖z - z₀‖ ^ D_n ≤ (4 / ‖deriv Φ 0‖) ^ D_n := pow_le_pow_left₀ (norm_nonneg _) hkoebe' D_n
    _ = 4 ^ D_n / ‖deriv Φ 0‖ ^ D_n := div_pow 4 _ D_n
    _ ≤ 4 ^ D_n * R := by
      rw [div_le_iff₀ hderiv_pow_pos]
      calc
        (4 : ℝ) ^ D_n = 4 ^ D_n * 1 := (mul_one _).symm
        _ ≤ 4 ^ D_n * (R * ‖deriv Φ 0‖ ^ D_n) :=
          mul_le_mul_of_nonneg_left hcap (by positivity)
        _ = 4 ^ D_n * R * ‖deriv Φ 0‖ ^ D_n := by ring

/-- **Diameter bound $\mathrm{diam}(\mathcal{K}^s_m) \le 4$**: for any $(c, \mathrm{deg}) \in
\mathcal{M}^s$ and any $m \ge 0$, every pair of points $z, z_0 \in \mathcal{K}^s_m$ satisfies
$\lVert z - z_0 \rVert \le 4$. -/
theorem diam_iteratedFilledJulia_le_four_of_mem_fixedTemplateMandelbrot {D d : ℕ} {s : ℕ → Fin D}
    {p : (Fin D → ℂ) × (Fin D → ℕ)} (hp : p ∈ fixedTemplateMandelbrot d s) (m : ℕ)
    {z z₀ : ℂ} (hz : z ∈ iteratedFilledJulia p.1 p.2 s m)
    (hz₀ : z₀ ∈ iteratedFilledJulia p.1 p.2 s m) : ‖z - z₀‖ ≤ 4 := by
  by_cases h4 : ‖z - z₀‖ ≤ 4
  · exact h4
  · push Not at h4
    obtain ⟨hdeg_mem, h0⟩ :=
      mem_fixedTemplateMandelbrot_iff_forall_zero_mem_iteratedFilledJulia.mp hp
    have hdeg : ∀ i, 2 ≤ p.2 i := fun i ↦ (hdeg_mem i).1
    have hne : z ≠ z₀ := fun h ↦ absurd (by simp [h] : ‖z - z₀‖ ≤ 4) (not_le.mpr h4)
    let q : ℝ := ‖z - z₀‖ / 4
    have hq_gt : 1 < q := by dsimp [q]; linarith
    have hbound : ∀ n : ℕ, q ^ (2 ^ n) ≤ templateEscapeRadius p.1 := by
      intro n
      have hstep := conformally_bounded_diam_step hdeg s (fun k _ ↦ h0 k) hz hz₀ hne n
      have hdeg_ge : 2 ^ n ≤ (templateCompPoly p.1 p.2 s m (m + n)).natDegree := by
        simpa using two_pow_le_natDegree_templateCompPoly p.1 hdeg s m (m + n)
      calc
        q ^ (2 ^ n) ≤ q ^ (templateCompPoly p.1 p.2 s m (m + n)).natDegree :=
          pow_le_pow_right₀ hq_gt.le hdeg_ge
        _ = ‖z - z₀‖ ^ (templateCompPoly p.1 p.2 s m (m + n)).natDegree /
              4 ^ (templateCompPoly p.1 p.2 s m (m + n)).natDegree := div_pow _ _ _
        _ ≤ templateEscapeRadius p.1 := by
          rw [div_le_iff₀ (by positivity), mul_comm]
          exact hstep
    have htend : Tendsto (fun n : ℕ ↦ q ^ (2 ^ n)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hq_gt).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (htend.eventually_gt_atTop (templateEscapeRadius p.1))
    linarith [hbound (N + 1), hN (N + 1) (by omega)]

/-! ### Rotational Symmetry and Lemma 2.1 ($\mathcal{K}^s_m \subseteq \overline{D}(0, 2)$) -/

private noncomputable def halfTurnRoot (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((q / 2 : ℕ) : ℂ) / (q : ℂ))

private lemma rootOfUnity_mem_iteratedFilledJulia {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) {z : ℂ}
    (hz : z ∈ iteratedFilledJulia c deg s m) :
    halfTurnRoot (deg (s m)) * z ∈ iteratedFilledJulia c deg s m := by
  let q : ℕ := deg (s m)
  let ζ : ℂ := halfTurnRoot q
  have hq2 : 2 ≤ q := hdeg (s m)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_pow : ζ ^ q = 1 := by
    dsimp only [ζ, halfTurnRoot]
    rw [← Complex.exp_nat_mul,
      show (q : ℂ) * (2 * Real.pi * Complex.I * ((q / 2 : ℕ) : ℂ) / (q : ℂ)) =
        ((q / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hq_ne],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hstep : templateStepMap c deg s m (ζ * z) = templateStepMap c deg s m z := by
    rw [templateStepMap_def, unicriticalStepMap_def, templateStepMap_def, unicriticalStepMap_def,
      mul_pow, hζ_pow, one_mul]
  rw [mem_iteratedFilledJulia_iff] at hz ⊢
  obtain ⟨R, _, hR⟩ := hz.exists_pos_norm_le
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := max R ‖ζ * z‖)).subset ?_
  rintro _ ⟨n, hmn, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · rw [templateComp_self]; exact le_max_right _ _
  · have hcomp : templateComp c deg s m n (ζ * z) = templateComp c deg s m n z := by
      rw [← templateComp_comp c deg s (Nat.le_succ m) hlt (ζ * z),
        ← templateComp_comp c deg s (Nat.le_succ m) hlt z,
        templateComp_succ_self, templateComp_succ_self, hstep]
    rw [hcomp]
    exact (hR _ ⟨n, hmn, rfl⟩).trans (le_max_left _ _)

private lemma norm_halfTurnRoot_sub_one_ge_sqrt_three {q : ℕ} (hq : 2 ≤ q) :
    Real.sqrt 3 ≤ ‖halfTurnRoot q - 1‖ := by
  let k : ℕ := q / 2
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / (q : ℝ)
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hq_le : q ≤ 2 * k + 1 := by dsimp [k]; omega
  have hk2_le : 2 * k ≤ q := by dsimp [k]; omega
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ) = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  have hnorm_sq : ‖halfTurnRoot q - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
    dsimp only [halfTurnRoot]
    rw [harg, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add, Complex.one_im, sub_zero, Complex.normSq_apply]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hcos : Real.cos θ ≤ -(1 / 2 : ℝ) := by
    have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hq_le_r : (q : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hq_le
    have hk2_le_r : 2 * (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hk2_le
    have hθ_ge : 0 ≤ θ := by dsimp [θ]; positivity
    have hθ_le : θ ≤ Real.pi := by
      dsimp [θ]
      rw [div_le_iff₀ hq_pos]
      nlinarith [Real.pi_pos]
    have htwo_thirds : 2 * Real.pi / 3 ≤ θ := by
      dsimp [θ]
      rw [div_le_div_iff₀ (by norm_num) hq_pos]
      nlinarith [Real.pi_pos]
    have hanti := Real.strictAntiOn_cos.antitoneOn
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
        2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi)
      ⟨hθ_ge, hθ_le⟩ htwo_thirds
    have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    linarith
  have hsq : 3 ≤ ‖halfTurnRoot q - 1‖ ^ 2 := by
    rw [hnorm_sq]; linarith
  calc
    Real.sqrt 3 ≤ Real.sqrt (‖halfTurnRoot q - 1‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖halfTurnRoot q - 1‖ := Real.sqrt_sq (norm_nonneg _)

/-- **Lemma 2.1 (`boundedness1`)**: for any template $s : \mathbb{N} \to \mathrm{Fin}\,D$ and any
parameter $(c, \mathrm{deg}) \in \mathcal{M}^s$, the iterated filled Julia sets satisfy
$\mathcal{K}^{s,c,\mathrm{deg}}_m \subseteq \overline{D}(0, 2)$ for all $m \ge 0$. -/
theorem iteratedFilledJulia_subset_closedBall_two_of_mem_fixedTemplateMandelbrot {D d : ℕ}
    {s : ℕ → Fin D} {p : (Fin D → ℂ) × (Fin D → ℕ)} (hp : p ∈ fixedTemplateMandelbrot d s)
    (m : ℕ) : iteratedFilledJulia p.1 p.2 s m ⊆ Metric.closedBall 0 2 := by
  obtain ⟨hdeg_mem, hcrit⟩ :=
    mem_fixedTemplateMandelbrot_iff_forall_critVal_mem_iteratedFilledJulia.mp hp
  have hdeg : ∀ i, 2 ≤ p.2 i := fun i ↦ (hdeg_mem i).1
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hprelim : ∀ k, ∀ w ∈ iteratedFilledJulia p.1 p.2 s k, ‖w‖ ≤ 4 / Real.sqrt 3 := by
    intro k w hw
    let ζ : ℂ := halfTurnRoot (p.2 (s k))
    have hζw := rootOfUnity_mem_iteratedFilledJulia hdeg s k hw
    have hdiam := diam_iteratedFilledJulia_le_four_of_mem_fixedTemplateMandelbrot hp k hζw hw
    have hsub : ζ * w - w = (ζ - 1) * w := by ring
    rw [hsub, norm_mul] at hdiam
    have hζ1 : Real.sqrt 3 ≤ ‖ζ - 1‖ := norm_halfTurnRoot_sub_one_ge_sqrt_three (hdeg (s k))
    have hmul : Real.sqrt 3 * ‖w‖ ≤ 4 :=
      (mul_le_mul_of_nonneg_right hζ1 (norm_nonneg w)).trans hdiam
    exact (le_div_iff₀' hsqrt3_pos).mpr hmul
  have hc_le : ∀ k, ‖p.1 (s k)‖ ≤ 4 / Real.sqrt 3 := fun k ↦ hprelim (k + 1) _ (hcrit k)
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  rcases eq_or_lt_of_le (hdeg (s m)) with hd2 | hd3
  · have hζ_neg1 : halfTurnRoot (p.2 (s m)) = -1 := by
      dsimp only [halfTurnRoot]
      rw [← hd2]
      norm_num
      rw [show 2 * Real.pi * Complex.I / 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
    have hζw := rootOfUnity_mem_iteratedFilledJulia hdeg s m hz
    have hdiam := diam_iteratedFilledJulia_le_four_of_mem_fixedTemplateMandelbrot hp m hζw hz
    rw [hζ_neg1, show (-1 : ℂ) * z - z = (-2 : ℂ) * z by ring, norm_mul,
      show ‖(-2 : ℂ)‖ = 2 by norm_num] at hdiam
    linarith
  · have hstep_mem : templateStepMap p.1 p.2 s m z ∈ iteratedFilledJulia p.1 p.2 s (m + 1) := by
      have him := image_templateComp_iteratedFilledJulia (c := p.1) hdeg s (Nat.le_succ m)
      have hfun : templateComp p.1 p.2 s m (m + 1) = templateStepMap p.1 p.2 s m :=
        funext (templateComp_succ_self p.1 p.2 s m)
      rw [hfun] at him
      exact him ▸ mem_image_of_mem _ hz
    have hstep_le : ‖templateStepMap p.1 p.2 s m z‖ ≤ 4 / Real.sqrt 3 :=
      hprelim (m + 1) _ hstep_mem
    have hpow : ‖z‖ ^ 3 ≤ ‖z‖ ^ p.2 (s m) := pow_le_pow_right₀ (by linarith) hd3
    have hcube : 8 < ‖z‖ ^ 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ < ‖z‖ ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have htri : ‖z‖ ^ p.2 (s m) - ‖p.1 (s m)‖ ≤ ‖z ^ p.2 (s m) + p.1 (s m)‖ := by
      simpa only [norm_pow, sub_neg_eq_add, norm_neg] using
        norm_sub_norm_le (z ^ p.2 (s m)) (-p.1 (s m))
    have hsqrt_gt : 3 / 2 < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4sqrt : 4 / Real.sqrt 3 < 8 / 3 := by
      rw [div_lt_div_iff₀ hsqrt3_pos (by norm_num)]; linarith
    rw [templateStepMap_def, unicriticalStepMap_def] at hstep_le
    have hcm := hc_le m
    linarith

/-! ### Lemma 2.2: Compactness of $\mathcal{M}^s$ for Full Templates -/

/-- **Lemma 2.2 (Inclusion)**: if $s : \mathbb{N} \to \mathrm{Fin}\,D$ is a full template, then
$\mathcal{M}^s \subseteq \overline{D}(0, 2)^D \times \{2, \dots, d\}^D$. -/
theorem fixedTemplateMandelbrot_subset_closedDiscParamBox_two {D d : ℕ} {s : ℕ → Fin D}
    (hs : IsFullTemplate s) :
    fixedTemplateMandelbrot d s ⊆ closedDiscParamBox D d 2 := by
  intro p hp
  obtain ⟨hdeg_mem, hcrit⟩ :=
    mem_fixedTemplateMandelbrot_iff_forall_critVal_mem_iteratedFilledJulia.mp hp
  refine ⟨fun i ↦ ?_, hdeg_mem⟩
  obtain ⟨m, rfl⟩ := hs i
  exact iteratedFilledJulia_subset_closedBall_two_of_mem_fixedTemplateMandelbrot hp (m + 1)
    (hcrit m)

/-- **Lemma 2.2 (`boundedness2`)**: if $s : \mathbb{N} \to \mathrm{Fin}\,D$ is a full template,
then $\mathcal{M}^s$ is a compact subset of $\overline{D}(0, 2)^D \times \{2, \dots, d\}^D$. -/
theorem isCompact_fixedTemplateMandelbrot {D d : ℕ} {s : ℕ → Fin D} (hs : IsFullTemplate s) :
    IsCompact (fixedTemplateMandelbrot d s) :=
  (isCompact_closedDiscParamBox D d 2).of_isClosed_subset (isClosed_fixedTemplateMandelbrot d s)
    (fixedTemplateMandelbrot_subset_closedDiscParamBox_two hs)

end Papers.arxiv_2206_03605
