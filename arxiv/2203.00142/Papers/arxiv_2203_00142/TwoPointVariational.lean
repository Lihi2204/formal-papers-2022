module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Hansol Park, "Mean field
   Kuramoto models on graphs", arXiv:2203.00142v1, https://arxiv.org/abs/2203.00142. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00142.TwoPointAction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Point Euler–Lagrange Critical Points and Two-Node Hamiltonian Lift

Formalization of the variational first-variation, `C¹` Euler–Lagrange, `C²` critical-point
equivalence, local-minimizer implication, and two-node discrete Hamiltonian reduction/lift parts
of Proposition 4.1 (`\eqref{F-17-0}`, `\eqref{A}`) in Section 4 of `arXiv:2203.00142v1` (*Mean
field Kuramoto models on graphs* by Wuchen Li and Hansol Park) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00142.SolvesDiscreteHamiltonianOn`,
  `Papers.arxiv_2203_00142.SolvesDiscreteHamiltonian.on`: interval-restricted discrete
  Wasserstein Hamiltonian ODE system (`\eqref{D-10}`) on `Icc 0 T`.
* `Papers.arxiv_2203_00142.proposition_4_1_firstVariation`: Gâteaux first variation of
  `twoPointAction` along `C¹` variations.
* `Papers.arxiv_2203_00142.proposition_4_1_c1_euler_lagrange`: `C¹` Euler–Lagrange
  characterization via du Bois–Reymond and integration by parts.
* `Papers.arxiv_2203_00142.proposition_4_1_critical_point_iff`: `C²` critical-point equivalence
  with `SolvesTwoPointHamODEOn 1`.
* `Papers.arxiv_2203_00142.proposition_4_1_local_min`: minimizer implication for `C¹` and `C²`
  competitors.
* `Papers.arxiv_2203_00142.solvesDiscreteHamiltonianOn_top_finTwo_to_twoPoint`,
  `Papers.arxiv_2203_00142.proposition_4_1_lift_finTwo`,
  `Papers.arxiv_2203_00142.proposition_4_1_nonvacuity`: equivalence between the reduced
  two-point Hamiltonian ODE and the two-node `\eqref{F-17-0}` system, plus joint non-vacuity.

## Source correspondence

- Source file: `perturbation_220301_.tex` (`arXiv:2203.00142v1`).
- Section 4 (, `\eqref{F-17-0}`, `\eqref{A}`, Proposition 4.1, lines 927–1001).
-/

public section

namespace Papers.arxiv_2203_00142

open Set Filter Topology MeasureTheory
open scoped BigOperators Interval

section VariationalEulerLagrange

private lemma const_of_hasDerivAt_zero_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt g 0 t) : g b = g a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hlt
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
    rcases div_eq_zero_iff.mp hc.symm with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 (sub_ne_zero.mpr hlt.ne')

private lemma const_of_hasDerivWithinAt_zero_Icc01 {g : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t = g 0 := by
  rcases ht.1.eq_or_lt with rfl | hlt
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hlt
      (fun u hu ↦ (hderiv u ⟨hu.1, hu.2.trans ht.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right ht.2))
      (fun u hu ↦ (hderiv u (Ioo_subset_Icc_self ⟨hu.1, hu.2.trans_le ht.2⟩)).hasDerivAt
        (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
    rcases div_eq_zero_iff.mp hc.symm with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 (sub_ne_zero.mpr hlt.ne')

private lemma intervalIntegrable_Icc01 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 :=
  (hf.mono (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).subset).intervalIntegrable

/-- Interval-restricted discrete Wasserstein Hamiltonian ODE system (`\eqref{D-10}`) on
`Icc 0 T`. -/
structure SolvesDiscreteHamiltonianOn {V : Type*} [Fintype V] [DecidableEq V]
    (T : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → V → ℝ) (θ : ℝ → ℝ → ℝ)
    (F : (V → ℝ) → ℝ) (ρ S : ℝ → V → ℝ) : Prop where
  deriv_rho : ∀ t ∈ Icc 0 T, ∀ j : V,
    HasDerivAt (fun s ↦ ρ s j)
      (∑ l ∈ G.neighborFinset j, ω j l * (S t j - S t l) * θ (ρ t j) (ρ t l)) t
  deriv_S : ∀ t ∈ Icc 0 T, ∀ j : V,
    HasDerivAt (fun s ↦ S s j)
      (-(1 / 2 : ℝ) * ∑ l ∈ G.neighborFinset j,
          ω j l * (S t j - S t l) ^ 2 * partialTheta1 θ (ρ t j) (ρ t l) +
        partialDeriv (fun η ↦
          (1 / 2 : ℝ) * ∑ k : V, ∑ l ∈ G.neighborFinset k,
            (ω k l / 2) * (partialDeriv F η k - partialDeriv F η l) ^ 2 * θ (η k) (η l))
          (ρ t) j) t

lemma SolvesDiscreteHamiltonian.on {V : Type*} [Fintype V] [DecidableEq V]
    {T : ℝ} {G : SimpleGraph V} [DecidableRel G.Adj] {ω : V → V → ℝ} {θ : ℝ → ℝ → ℝ}
    {F : (V → ℝ) → ℝ} {ρ S : ℝ → V → ℝ}
    (hsol : SolvesDiscreteHamiltonian G ω θ F ρ S) :
    SolvesDiscreteHamiltonianOn T G ω θ F ρ S :=
  ⟨fun t ht ↦ hsol.deriv_rho t ht.1, fun t ht ↦ hsol.deriv_S t ht.1⟩

private lemma open_contDiffOn_deriv {I : Set ℝ} {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hI : IsOpen I) (hf : ContDiffOn ℝ n f I) (hn : (1 : WithTop ℕ∞) ≤ n) :
    (∀ u ∈ I, DifferentiableAt ℝ f u) ∧ ContinuousOn (deriv f) I := by
  have hn0 : n ≠ 0 := by
    intro h0; subst h0; exact absurd hn (by decide)
  have hdiff : ∀ u ∈ I, DifferentiableAt ℝ f u := fun u hu ↦
    (hf.differentiableOn hn0 u hu).differentiableAt (hI.mem_nhds hu)
  have hcont : ContinuousOn (deriv f) I :=
    (hf.continuousOn_derivWithin hI.uniqueDiffOn hn).congr fun u hu ↦
      (derivWithin_of_mem_nhds (hI.mem_nhds hu)).symm
  exact ⟨hdiff, hcont⟩

private lemma open_contDiffOn_potential {I : Set ℝ} {θ F : ℝ → ℝ} (hI : IsOpen I)
    (hθ : ContDiffOn ℝ 1 θ I) (hF : ContDiffOn ℝ 2 F I) :
    let V : ℝ → ℝ := fun u ↦ (θ u / 2) * deriv F u ^ 2
    ContDiffOn ℝ 1 V I ∧ (∀ u ∈ I, DifferentiableAt ℝ V u) ∧ ContinuousOn (deriv V) I := by
  intro V
  have hF1 : ContDiffOn ℝ 1 (deriv F) I :=
    (hF.derivWithin hI.uniqueDiffOn (by norm_num)).congr fun u hu ↦
      (derivWithin_of_mem_nhds (hI.mem_nhds hu)).symm
  have hV : ContDiffOn ℝ 1 V I := (hθ.div_const 2).mul (hF1.pow 2)
  obtain ⟨hVd, hVc⟩ := open_contDiffOn_deriv hI hV le_rfl
  exact ⟨hV, hVd, hVc⟩

private lemma exists_variation_band {I : Set ℝ} {r η : ℝ → ℝ} (hI : IsOpen I)
    (hr_mem : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ I) (hr_c : ContinuousOn r (Icc 0 1))
    (hη_c : ContinuousOn η (Icc 0 1)) :
    ∃ δ > 0, ∀ ε ∈ Icc (-δ) δ, ∀ t ∈ Icc (0 : ℝ) 1, r t + ε * η t ∈ I := by
  have hcomp : IsCompact (r '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hr_c
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ :=
    hcomp.exists_thickening_subset_open hI (image_subset_iff.mpr hr_mem)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hη_c.norm
  have hM_nn : 0 ≤ M := (norm_nonneg (η 0)).trans
    (hM (mem_image_of_mem (fun t ↦ ‖η t‖) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)))
  let δ : ℝ := ρ₀ / (2 * (M + 1))
  have hδ : 0 < δ := div_pos hρ₀_pos (by positivity)
  refine ⟨δ, hδ, fun ε hε t ht ↦ hρ₀ ?_⟩
  refine Metric.mem_thickening_iff.mpr ⟨r t, mem_image_of_mem r ht, ?_⟩
  have hηt : ‖η t‖ ≤ M := hM (mem_image_of_mem (fun s ↦ ‖η s‖) ht)
  have hεt : |ε| ≤ δ := abs_le.mpr hε
  rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
  calc |ε| * |η t| ≤ δ * M :=
        mul_le_mul hεt (by simpa [Real.norm_eq_abs] using hηt) (abs_nonneg _) hδ.le
    _ < δ * (M + 1) := mul_lt_mul_of_pos_left (lt_add_one M) hδ
    _ = ρ₀ / 2 := by dsimp [δ]; field_simp [show (0 : ℝ) < M + 1 by positivity]
    _ < ρ₀ := half_lt_self hρ₀_pos

private noncomputable def fvG (θ V dr dη r η : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  (dr t + ε * dη t) ^ 2 / (2 * θ (r t + ε * η t)) + V (r t + ε * η t)

private noncomputable def fvG' (θ dθ dV dr dη r η : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  (-(dr t + ε * dη t) ^ 2 / (2 * θ (r t + ε * η t) ^ 2) * dθ (r t + ε * η t) +
      dV (r t + ε * η t)) * η t +
    ((dr t + ε * dη t) / θ (r t + ε * η t)) * dη t

private lemma fvG_continuousOn {I : Set ℝ} {θ V dr dη r η : ℝ → ℝ} {δ : ℝ}
    (hθ_c : ContinuousOn θ I) (hθ_pos : ∀ u ∈ I, 0 < θ u) (hV_c : ContinuousOn V I)
    (hr_c : ContinuousOn r (Icc 0 1)) (hη_c : ContinuousOn η (Icc 0 1))
    (hdr_c : ContinuousOn dr (Icc 0 1)) (hdη_c : ContinuousOn dη (Icc 0 1))
    (hband : ∀ ε ∈ Icc (-δ) δ, ∀ t ∈ Icc (0 : ℝ) 1, r t + ε * η t ∈ I) :
    ContinuousOn (fvG θ V dr dη r η).uncurry (Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1) := by
  let K : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ r p.2 + p.1 * η p.2) K I := fun p hp ↦
    hband p.1 hp.1 p.2 hp.2
  have hpos_c : ContinuousOn (fun p : ℝ × ℝ ↦ r p.2 + p.1 * η p.2) K :=
    (hr_c.comp (continuousOn_snd : ContinuousOn Prod.snd K) fun _ hp ↦ hp.2).add
      ((continuousOn_fst : ContinuousOn Prod.fst K).mul
        (hη_c.comp (continuousOn_snd : ContinuousOn Prod.snd K) fun _ hp ↦ hp.2))
  have hvel_c : ContinuousOn (fun p : ℝ × ℝ ↦ dr p.2 + p.1 * dη p.2) K :=
    (hdr_c.comp (continuousOn_snd : ContinuousOn Prod.snd K) fun _ hp ↦ hp.2).add
      ((continuousOn_fst : ContinuousOn Prod.fst K).mul
        (hdη_c.comp (continuousOn_snd : ContinuousOn Prod.snd K) fun _ hp ↦ hp.2))
  have hθ_K := hθ_c.comp hpos_c hmaps
  have hV_K := hV_c.comp hpos_c hmaps
  change ContinuousOn (fun p : ℝ × ℝ ↦ (dr p.2 + p.1 * dη p.2) ^ 2 /
    (2 * θ (r p.2 + p.1 * η p.2)) + V (r p.2 + p.1 * η p.2)) K
  exact ((hvel_c.pow 2).div (continuousOn_const.mul hθ_K) fun p hp ↦
    (mul_pos two_pos (hθ_pos _ (hmaps hp))).ne').add hV_K

private lemma fvG'_continuousOn {I : Set ℝ} {θ dθ dV dr dη r η : ℝ → ℝ} {δ : ℝ}
    (hθ_c : ContinuousOn θ I) (hθ_pos : ∀ u ∈ I, 0 < θ u)
    (hdθ_c : ContinuousOn dθ I) (hdV_c : ContinuousOn dV I)
    (hr_c : ContinuousOn r (Icc 0 1)) (hη_c : ContinuousOn η (Icc 0 1))
    (hdr_c : ContinuousOn dr (Icc 0 1)) (hdη_c : ContinuousOn dη (Icc 0 1))
    (hband : ∀ ε ∈ Icc (-δ) δ, ∀ t ∈ Icc (0 : ℝ) 1, r t + ε * η t ∈ I) :
    ContinuousOn (fvG' θ dθ dV dr dη r η).uncurry (Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1) := by
  let K : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ r p.2 + p.1 * η p.2) K I := fun p hp ↦
    hband p.1 hp.1 p.2 hp.2
  have hpos_c : ContinuousOn (fun p : ℝ × ℝ ↦ r p.2 + p.1 * η p.2) K :=
    (hr_c.comp (continuousOn_snd : ContinuousOn Prod.snd K) fun _ hp ↦ hp.2).add
      ((continuousOn_fst : ContinuousOn Prod.fst K).mul
        (hη_c.comp (continuousOn_snd : ContinuousOn Prod.snd K) fun _ hp ↦ hp.2))
  have hvel_c : ContinuousOn (fun p : ℝ × ℝ ↦ dr p.2 + p.1 * dη p.2) K :=
    (hdr_c.comp (continuousOn_snd : ContinuousOn Prod.snd K) fun _ hp ↦ hp.2).add
      ((continuousOn_fst : ContinuousOn Prod.fst K).mul
        (hdη_c.comp (continuousOn_snd : ContinuousOn Prod.snd K) fun _ hp ↦ hp.2))
  have hθ_K := hθ_c.comp hpos_c hmaps
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦
      -(dr p.2 + p.1 * dη p.2) ^ 2 / (2 * θ (r p.2 + p.1 * η p.2) ^ 2)) K :=
    (hvel_c.pow 2).neg.div (continuousOn_const.mul (hθ_K.pow 2)) fun p hp ↦
      (mul_pos two_pos (sq_pos_of_pos (hθ_pos _ (hmaps hp)))).ne'
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
      (dr p.2 + p.1 * dη p.2) / θ (r p.2 + p.1 * η p.2)) K :=
    hvel_c.div hθ_K fun p hp ↦ (hθ_pos _ (hmaps hp)).ne'
  have hη_K := hη_c.comp (continuousOn_snd : ContinuousOn Prod.snd K) fun _ hp ↦ hp.2
  have hdη_K := hdη_c.comp (continuousOn_snd : ContinuousOn Prod.snd K) fun _ hp ↦ hp.2
  change ContinuousOn (fun p : ℝ × ℝ ↦
    (-(dr p.2 + p.1 * dη p.2) ^ 2 / (2 * θ (r p.2 + p.1 * η p.2) ^ 2) *
      dθ (r p.2 + p.1 * η p.2) + dV (r p.2 + p.1 * η p.2)) * η p.2 +
      ((dr p.2 + p.1 * dη p.2) / θ (r p.2 + p.1 * η p.2)) * dη p.2) K
  exact (((h1.mul (hdθ_c.comp hpos_c hmaps)).add
    (hdV_c.comp hpos_c hmaps)).mul hη_K).add (h2.mul hdη_K)

private lemma fvG_hasDerivAt {I : Set ℝ} {θ V dr dη r η : ℝ → ℝ}
    (hθ_diff : ∀ u ∈ I, DifferentiableAt ℝ θ u) (hθ_pos : ∀ u ∈ I, 0 < θ u)
    (hV_diff : ∀ u ∈ I, DifferentiableAt ℝ V u) {ε t : ℝ} (hmem : r t + ε * η t ∈ I) :
    HasDerivAt (fun x ↦ fvG θ V dr dη r η x t)
      (fvG' θ (deriv θ) (deriv V) dr dη r η ε t) ε := by
  have hpos : HasDerivAt (fun x ↦ r t + x * η t) (η t) ε := by
    simpa using ((hasDerivAt_id ε).mul_const (η t)).const_add (r t)
  have hvel : HasDerivAt (fun x ↦ dr t + x * dη t) (dη t) ε := by
    simpa using ((hasDerivAt_id ε).mul_const (dη t)).const_add (dr t)
  have hθx : HasDerivAt (fun x ↦ θ (r t + x * η t)) (deriv θ (r t + ε * η t) * η t) ε :=
    (hθ_diff _ hmem).hasDerivAt.comp ε hpos
  have hVx : HasDerivAt (fun x ↦ V (r t + x * η t)) (deriv V (r t + ε * η t) * η t) ε :=
    (hV_diff _ hmem).hasDerivAt.comp ε hpos
  have hkin := (hvel.fun_pow 2).div (hθx.const_mul 2) (mul_pos two_pos (hθ_pos _ hmem)).ne'
  change HasDerivAt (fun x ↦ (dr t + x * dη t) ^ 2 / (2 * θ (r t + x * η t)) + V (r t + x * η t))
    (fvG' θ (deriv θ) (deriv V) dr dη r η ε t) ε
  refine (hkin.fun_add hVx).congr_deriv ?_
  dsimp only [fvG']
  have hθne : θ (r t + ε * η t) ≠ 0 := (hθ_pos _ hmem).ne'
  field_simp [hθne]
  ring

private lemma firstVariation_core {G G' : ℝ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hG_cont : ContinuousOn G.uncurry (Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1))
    (hG'_cont : ContinuousOn G'.uncurry (Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (-δ) δ, HasDerivAt (fun x ↦ G x t) (G' ε t) ε) :
    HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..1, G ε t) (∫ t in (0 : ℝ)..1, G' 0 t) 0 := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hG'_cont.norm
  have hs_nhds : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hG_slice : ∀ ε ∈ Icc (-δ) δ, ContinuousOn (G ε) (Icc 0 1) := fun ε hε ↦ by
    have hp : ContinuousOn (fun t : ℝ ↦ (ε, t)) (Icc 0 1) :=
      continuousOn_const.prodMk continuousOn_id
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hG_cont.comp hp fun t ht ↦ ⟨hε, ht⟩
  have hG_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (G ε) (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [hs_nhds] with ε hε
    simpa only [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      (intervalIntegrable_Icc01 (hG_slice ε hε)).1.aestronglyMeasurable
  have hG0_int : IntervalIntegrable (G 0) volume 0 1 :=
    intervalIntegrable_Icc01 (hG_slice 0 ⟨(neg_lt_zero.mpr hδ).le, hδ.le⟩)
  have hG'0_meas : AEStronglyMeasurable (G' 0) (volume.restrict (Ι (0 : ℝ) 1)) := by
    have hp : ContinuousOn (fun t : ℝ ↦ ((0 : ℝ), t)) (Icc 0 1) :=
      continuousOn_const.prodMk continuousOn_id
    have hslice : ContinuousOn (G' 0) (Icc 0 1) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hG'_cont.comp hp fun t ht ↦ ⟨⟨(neg_lt_zero.mpr hδ).le, hδ.le⟩, ht⟩
    simpa only [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      (intervalIntegrable_Icc01 hslice).1.aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ ε ∈ Icc (-δ) δ, ‖G' ε t‖ ≤ B :=
    Eventually.of_forall fun t ht ε hε ↦ by
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact hB ⟨(ε, t), ⟨hε, Ioc_subset_Icc_self ht⟩, rfl⟩
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ∀ ε ∈ Icc (-δ) δ, HasDerivAt (fun x ↦ G x t) (G' ε t) ε :=
    Eventually.of_forall fun t ht ε hε ↦ by
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact hdiff t (Ioc_subset_Icc_self ht) ε hε
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hG_meas
    hG0_int hG'0_meas h_bound intervalIntegrable_const h_diff).2

/-- **Proposition 4.1 (first variation of `twoPointAction`)**: for open `I ⊆ ℝ`, positive `C¹`
weight `θ` on `I`, `C²` potential `F` on `I`, a `C¹` curve `r` in `I`, and a `C¹` variation `η`,
the Gâteaux derivative of `ε ↦ twoPointAction θ F (r + ε η)` at `ε = 0` equals the Euler–Lagrange
pairing with `S(t) = r'(t) / θ(r(t))`. -/
theorem proposition_4_1_firstVariation {I : Set ℝ} {θ F r η : ℝ → ℝ} (hI : IsOpen I)
    (hθ_c1 : ContDiffOn ℝ 1 θ I) (hθ_pos : ∀ u ∈ I, 0 < θ u) (hF_c2 : ContDiffOn ℝ 2 F I)
    (hr_mem : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ I)
    (hr_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ r t)
    (hr'_c : ContinuousOn (deriv r) (Icc 0 1))
    (hη_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ η t)
    (hη'_c : ContinuousOn (deriv η) (Icc 0 1)) :
    let S : ℝ → ℝ := fun t ↦ deriv r t / θ (r t)
    HasDerivAt (fun ε ↦ twoPointAction θ F (fun t ↦ r t + ε * η t))
      (∫ t in (0 : ℝ)..1,
        ((-(1 / 2 : ℝ) * S t ^ 2 * deriv θ (r t) +
          deriv (fun u ↦ (θ u / 2) * deriv F u ^ 2) (r t)) * η t +
          S t * deriv η t)) 0 := by
  intro S
  have hr_c : ContinuousOn r (Icc 0 1) := fun t ht ↦ (hr_diff t ht).continuousAt.continuousWithinAt
  have hη_c : ContinuousOn η (Icc 0 1) := fun t ht ↦ (hη_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨hθ_diff, hθ'_c⟩ := open_contDiffOn_deriv hI hθ_c1 le_rfl
  obtain ⟨_, hV_diff, hV'_c⟩ := open_contDiffOn_potential hI hθ_c1 hF_c2
  let V : ℝ → ℝ := fun u ↦ (θ u / 2) * deriv F u ^ 2
  obtain ⟨δ, hδ, hband⟩ := exists_variation_band hI hr_mem hr_c hη_c
  have hmain := firstVariation_core hδ
    (fvG_continuousOn hθ_c1.continuousOn hθ_pos
      (fun u hu ↦ (hV_diff u hu).continuousAt.continuousWithinAt) hr_c hη_c hr'_c hη'_c hband)
    (fvG'_continuousOn hθ_c1.continuousOn hθ_pos hθ'_c hV'_c hr_c hη_c hr'_c hη'_c hband)
    (fun t ht ε hε ↦ fvG_hasDerivAt hθ_diff hθ_pos hV_diff (hband ε hε t ht))
  have hact_eq : (fun ε ↦ ∫ t in (0 : ℝ)..1, fvG θ V (deriv r) (deriv η) r η ε t) =
      fun ε ↦ twoPointAction θ F (fun t ↦ r t + ε * η t) := by
    ext ε
    rw [twoPointAction_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
    have hd_sum : deriv (fun s ↦ r s + ε * η s) t = deriv r t + ε * deriv η t :=
      ((hr_diff t htI).hasDerivAt.fun_add ((hη_diff t htI).hasDerivAt.const_mul ε)).deriv
    dsimp only [fvG, V]
    rw [hd_sum]
  have hderiv_eq : (∫ t in (0 : ℝ)..1, fvG' θ (deriv θ) (deriv V) (deriv r) (deriv η) r η 0 t) =
      ∫ t in (0 : ℝ)..1,
        ((-(1 / 2 : ℝ) * S t ^ 2 * deriv θ (r t) + deriv V (r t)) * η t + S t * deriv η t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
    have hθne : θ (r t) ≠ 0 := (hθ_pos _ (hr_mem t htI)).ne'
    dsimp only [fvG', S]
    simp only [zero_mul, add_zero]
    field_simp [hθne]
  rw [hact_eq, hderiv_eq] at hmain
  exact hmain

private lemma du_bois_reymond_deriv_zero_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∀ η : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ η t) →
      ContinuousOn (deriv η) (Icc 0 1) → η 0 = 0 → η 1 = 0 →
      ∫ t in (0 : ℝ)..1, f t * deriv η t = 0) ↔
    ∃ c : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, f t = c := by
  constructor
  · intro h
    let c : ℝ := ∫ s in (0 : ℝ)..1, f s
    let g : ℝ → ℝ := fun t ↦ f (max 0 (min 1 t)) - c
    have hg_map : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t ↦
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
    have hg_clamp : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min 1 t) = t := fun t ht ↦ by
      rw [min_eq_right ht.2, max_eq_right ht.1]
    have hg_cont : Continuous g :=
      (hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        hg_map).sub continuous_const
    let η : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
    have hη_deriv : ∀ t : ℝ, HasDerivAt η (g t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
    have hη_deriv_Icc : ∀ t ∈ Icc (0 : ℝ) 1, deriv η t = f t - c := fun t ht ↦ by
      rw [(hη_deriv t).deriv]; dsimp only [g]; rw [hg_clamp t ht]
    have hη0 : η 0 = 0 := intervalIntegral.integral_same
    have hη1 : η 1 = 0 := by
      dsimp only [η]
      rw [intervalIntegral.integral_congr (fun t ht ↦ by
          have htI : t ∈ Icc (0 : ℝ) 1 := by
            simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
          dsimp only [g]; rw [hg_clamp t htI] :
          ∀ t ∈ Set.uIcc (0 : ℝ) 1, g t = f t - c),
        intervalIntegral.integral_sub (intervalIntegrable_Icc01 hf) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, sub_self]
    have h0 := h η (fun t _ ↦ (hη_deriv t).differentiableAt)
      (continuousOn_congr hη_deriv_Icc |>.mpr (hf.sub continuousOn_const)) hη0 hη1
    have h1 : ∫ t in (0 : ℝ)..1, f t * (f t - c) = 0 := by
      have heq : ∫ t in (0 : ℝ)..1, f t * (f t - c) = ∫ t in (0 : ℝ)..1, f t * deriv η t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          have htI : t ∈ Icc (0 : ℝ) 1 := by
            simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
          rw [hη_deriv_Icc t htI]
      rw [heq, h0]
    have h2 : ∫ t in (0 : ℝ)..1, c * (f t - c) = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (intervalIntegrable_Icc01 hf) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, sub_self, mul_zero]
    have hsq : ∫ t in (0 : ℝ)..1, (f t - c) ^ 2 = 0 := by
      have hsub := intervalIntegral.integral_sub
        (f := fun t ↦ f t * (f t - c)) (g := fun t ↦ c * (f t - c))
        (intervalIntegrable_Icc01 (hf.mul (hf.sub continuousOn_const)))
        (intervalIntegrable_Icc01 (continuousOn_const.mul (hf.sub continuousOn_const)))
      rw [h1, h2, sub_zero] at hsub
      have heq : ∫ t in (0 : ℝ)..1, (f t - c) ^ 2 =
          ∫ t in (0 : ℝ)..1, (f t * (f t - c) - c * (f t - c)) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [heq, hsub]
    refine ⟨c, fun t ht ↦ ?_⟩
    by_contra hne
    have hpos : 0 < ∫ t in (0 : ℝ)..1, (f t - c) ^ 2 :=
      intervalIntegral.integral_pos zero_lt_one ((hf.sub continuousOn_const).pow 2)
        (fun s _ ↦ sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
    linarith
  · rintro ⟨c, hc⟩ η hη_diff hη'_c hη0 hη1
    have hint : IntervalIntegrable (fun t ↦ c * deriv η t) volume 0 1 :=
      intervalIntegrable_Icc01 (continuousOn_const.mul hη'_c)
    have hval : ∫ t in (0 : ℝ)..1, c * deriv η t = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ c * η t)
        (fun t ht ↦ by
          have htI : t ∈ Icc (0 : ℝ) 1 := by
            simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
          exact (hη_diff t htI).hasDerivAt.const_mul c) hint,
        hη1, hη0, mul_zero, sub_self]
    have heq : ∫ t in (0 : ℝ)..1, f t * deriv η t = ∫ t in (0 : ℝ)..1, c * deriv η t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        have htI : t ∈ Icc (0 : ℝ) 1 := by
          simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
        rw [hc t htI]
    rw [heq, hval]

private lemma hamiltonian_euler_lagrange_ibp {g S η : ℝ → ℝ}
    (hg_c : ContinuousOn g (Icc 0 1)) (hS_c : ContinuousOn S (Icc 0 1))
    (hη_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ η t)
    (hη'_c : ContinuousOn (deriv η) (Icc 0 1)) (hη0 : η 0 = 0) (hη1 : η 1 = 0) :
    ∫ t in (0 : ℝ)..1, (g t * η t + S t * deriv η t) =
      ∫ t in (0 : ℝ)..1, (S t - ∫ s in (0 : ℝ)..t, g s) * deriv η t := by
  let P : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let gext : ℝ → ℝ := fun t ↦ g (max 0 (min 1 t))
  have hg_map : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hg_clamp : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min 1 t) = t := fun t ht ↦ by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hgext_cont : Continuous gext :=
    hg_c.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hg_map
  let Pext : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, gext s
  have hPext_d : ∀ t : ℝ, HasDerivAt Pext (gext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hgext_cont.intervalIntegrable 0 t)
      (hgext_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgext_cont.continuousAt
  have hP_eq : ∀ t ∈ Icc (0 : ℝ) 1, Pext t = P t := fun t ht ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      have hsI : s ∈ Icc (0 : ℝ) t := by simpa [Set.uIcc_of_le ht.1] using hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hsI.1, hsI.2.trans ht.2⟩
      dsimp only [gext]; rw [hg_clamp s hs01]
  have hP_c : ContinuousOn P (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hPext_d t).continuousAt).continuousOn.congr
      fun t ht ↦ (hP_eq t ht).symm
  have hη_c : ContinuousOn η (Icc 0 1) := fun t ht ↦ (hη_diff t ht).continuousAt.continuousWithinAt
  have hibp : ∫ t in (0 : ℝ)..1, (g t * η t + P t * deriv η t) = 0 := by
    have hprod_d : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Pext s * η s) (g t * η t + P t * deriv η t) t := fun t ht ↦ by
      have htI : t ∈ Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
      have hd := (hPext_d t).fun_mul (hη_diff t htI).hasDerivAt
      refine hd.congr_deriv ?_
      dsimp only [gext]; rw [hg_clamp t htI, hP_eq t htI]
    have hint := intervalIntegrable_Icc01 ((hg_c.mul hη_c).add (hP_c.mul hη'_c))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d hint, hη1, hη0, mul_zero, mul_zero,
      sub_zero]
  have hint1 : IntervalIntegrable (fun t ↦ g t * η t + S t * deriv η t) volume 0 1 :=
    intervalIntegrable_Icc01 ((hg_c.mul hη_c).add (hS_c.mul hη'_c))
  have hint2 : IntervalIntegrable (fun t ↦ (S t - P t) * deriv η t) volume 0 1 :=
    intervalIntegrable_Icc01 ((hS_c.sub hP_c).mul hη'_c)
  have hdiff := intervalIntegral.integral_sub hint1 hint2
  have hsub_fn : (fun t ↦ (g t * η t + S t * deriv η t) - (S t - P t) * deriv η t) =
      fun t ↦ g t * η t + P t * deriv η t := by ext t; ring
  rw [hsub_fn, hibp] at hdiff
  linarith

/-- **Proposition 4.1 (`C¹` Euler–Lagrange characterization of `\eqref{A}`)**: for a `C¹` path `r`
into an open set `I`, vanishing first variation of `twoPointAction θ F` along all fixed-endpoint
`C¹` variations `η` (`η 0 = η 1 = 0`) holds iff `S(t) = r'(t) / θ(r(t))` is `C¹` on `[0, 1]` and
solves the reduced Hamiltonian ODE (via `HasDerivWithinAt` on `[0, 1]` and two-sided `HasDerivAt`
on `(0, 1)`). -/
theorem proposition_4_1_c1_euler_lagrange {I : Set ℝ} {θ F r : ℝ → ℝ} (hI : IsOpen I)
    (hθ_c1 : ContDiffOn ℝ 1 θ I) (hθ_pos : ∀ u ∈ I, 0 < θ u) (hF_c2 : ContDiffOn ℝ 2 F I)
    (hr_mem : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ I)
    (hr_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ r t)
    (hr'_c : ContinuousOn (deriv r) (Icc 0 1)) :
    let S : ℝ → ℝ := fun t ↦ deriv r t / θ (r t)
    let rhs : ℝ → ℝ := fun t ↦
      -(1 / 2 : ℝ) * S t ^ 2 * deriv θ (r t) +
        deriv (fun u ↦ (θ u / 2) * deriv F u ^ 2) (r t)
    (∀ η : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ η t) →
      ContinuousOn (deriv η) (Icc 0 1) → η 0 = 0 → η 1 = 0 →
      HasDerivAt (fun ε ↦ twoPointAction θ F (fun t ↦ r t + ε * η t)) 0 0) ↔
    ((∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt r (S t * θ (r t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt S (rhs t) (Icc 0 1) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt S (rhs t) t)) := by
  intro S rhs
  have hr_c : ContinuousOn r (Icc 0 1) := fun t ht ↦ (hr_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨_, hθ'_c⟩ := open_contDiffOn_deriv hI hθ_c1 le_rfl
  obtain ⟨_, _, hV'_c⟩ := open_contDiffOn_potential hI hθ_c1 hF_c2
  have hS_c : ContinuousOn S (Icc 0 1) :=
    hr'_c.div (hθ_c1.continuousOn.comp hr_c hr_mem) fun t ht ↦ (hθ_pos _ (hr_mem t ht)).ne'
  have hrhs_c : ContinuousOn rhs (Icc 0 1) :=
    ((continuousOn_const.mul (hS_c.pow 2)).mul (hθ'_c.comp hr_c hr_mem)).add
      (hV'_c.comp hr_c hr_mem)
  have hr_S : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt r (S t * θ (r t)) t := fun t ht ↦ by
    refine (hr_diff t ht).hasDerivAt.congr_deriv ?_
    dsimp only [S]; exact (div_mul_cancel₀ _ (hθ_pos _ (hr_mem t ht)).ne').symm
  have hstat_iff : (∀ η : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ η t) →
      ContinuousOn (deriv η) (Icc 0 1) → η 0 = 0 → η 1 = 0 →
      HasDerivAt (fun ε ↦ twoPointAction θ F (fun t ↦ r t + ε * η t)) 0 0) ↔
      ∃ c : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, S t - ∫ s in (0 : ℝ)..t, rhs s = c := by
    have hvar : ∀ η : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ η t) →
        ContinuousOn (deriv η) (Icc 0 1) → η 0 = 0 → η 1 = 0 →
        (HasDerivAt (fun ε ↦ twoPointAction θ F (fun t ↦ r t + ε * η t)) 0 0 ↔
          ∫ t in (0 : ℝ)..1, (S t - ∫ s in (0 : ℝ)..t, rhs s) * deriv η t = 0) :=
      fun η hη_d hη'_c hη0 hη1 ↦ by
        have hd : HasDerivAt (fun ε ↦ twoPointAction θ F (fun t ↦ r t + ε * η t))
            (∫ t in (0 : ℝ)..1, (rhs t * η t + S t * deriv η t)) 0 := by
          simpa only [S, rhs] using
            proposition_4_1_firstVariation hI hθ_c1 hθ_pos hF_c2 hr_mem hr_diff hr'_c hη_d hη'_c
        have hibp := hamiltonian_euler_lagrange_ibp hrhs_c hS_c hη_d hη'_c hη0 hη1
        rw [← hibp]
        exact ⟨fun h0 ↦ hd.unique h0, fun h0 ↦ hd.congr_deriv h0⟩
    have hf_cont : ContinuousOn (fun t ↦ S t - ∫ s in (0 : ℝ)..t, rhs s) (Icc 0 1) := by
      let gr : ℝ → ℝ := fun t ↦ rhs (max 0 (min 1 t))
      have hmap : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t ↦
        ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
      have hclamp : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min 1 t) = t := fun t ht ↦ by
        rw [min_eq_right ht.2, max_eq_right ht.1]
      have hgr_c : Continuous gr := hrhs_c.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id)) hmap
      have hPext_d : ∀ t : ℝ, HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, gr s) (gr t) t := fun t ↦
        intervalIntegral.integral_hasDerivAt_right (hgr_c.intervalIntegrable 0 t)
          (hgr_c.stronglyMeasurableAtFilter volume (𝓝 t)) hgr_c.continuousAt
      have hP_c : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, rhs s) (Icc 0 1) :=
        (continuous_iff_continuousAt.mpr fun t ↦ (hPext_d t).continuousAt).continuousOn.congr
          fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ by
            have hsI : s ∈ Icc (0 : ℝ) t := by simpa [Set.uIcc_of_le ht.1] using hs
            dsimp only [gr]; rw [hclamp s ⟨hsI.1, hsI.2.trans ht.2⟩]
      exact hS_c.sub hP_c
    rw [← du_bois_reymond_deriv_zero_iff hf_cont]
    exact ⟨fun h η hηd hηc h0 h1 ↦ (hvar η hηd hηc h0 h1).mp (h η hηd hηc h0 h1),
      fun h η hηd hηc h0 h1 ↦ (hvar η hηd hηc h0 h1).mpr (h η hηd hηc h0 h1)⟩
  rw [hstat_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hS_eq : ∀ t ∈ Icc (0 : ℝ) 1, S t = c + ∫ s in (0 : ℝ)..t, rhs s := fun t ht ↦
      eq_add_of_sub_eq (hc t ht)
    let gr : ℝ → ℝ := fun t ↦ rhs (max 0 (min 1 t))
    have hmap : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t ↦
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
    have hclamp : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min 1 t) = t := fun t ht ↦ by
      rw [min_eq_right ht.2, max_eq_right ht.1]
    have hgr_c : Continuous gr := hrhs_c.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) hmap
    let Pext : ℝ → ℝ := fun t ↦ c + ∫ s in (0 : ℝ)..t, gr s
    have hPext_d : ∀ t : ℝ, HasDerivAt Pext (gr t) t := fun t ↦ by
      have hd := (hasDerivAt_const t c).add
        (intervalIntegral.integral_hasDerivAt_right (hgr_c.intervalIntegrable 0 t)
          (hgr_c.stronglyMeasurableAtFilter volume (𝓝 t)) hgr_c.continuousAt)
      change HasDerivAt Pext _ t at hd
      exact hd.congr_deriv (zero_add (gr t))
    have hP_eq : ∀ t ∈ Icc (0 : ℝ) 1, Pext t = S t := fun t ht ↦ by
      rw [hS_eq t ht]; dsimp only [Pext]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsI : s ∈ Icc (0 : ℝ) t := by simpa [Set.uIcc_of_le ht.1] using hs
      dsimp only [gr]; rw [hclamp s ⟨hsI.1, hsI.2.trans ht.2⟩]
    have hwithin : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt S (rhs t) (Icc 0 1) t := fun t ht ↦ by
      have hd := ((hPext_d t).hasDerivWithinAt.congr
        (fun s hs ↦ (hP_eq s hs).symm) (hP_eq t ht).symm)
      exact hd.congr_deriv (congrArg rhs (hclamp t ht))
    have hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt S (rhs t) t := fun t ht ↦
      (hwithin t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact ⟨hr_S, hwithin, hIoo⟩
  · rintro ⟨_, hwithin, _⟩
    refine ⟨S 0, fun t ht ↦ ?_⟩
    let gr : ℝ → ℝ := fun s ↦ rhs (max 0 (min 1 s))
    have hmap : ∀ s : ℝ, max 0 (min 1 s) ∈ Icc (0 : ℝ) 1 := fun s ↦
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩
    have hclamp : ∀ s ∈ Icc (0 : ℝ) 1, max 0 (min 1 s) = s := fun s hs ↦ by
      rw [min_eq_right hs.2, max_eq_right hs.1]
    have hgr_c : Continuous gr := hrhs_c.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) hmap
    let Q : ℝ → ℝ := fun u ↦ S u - ∫ s in (0 : ℝ)..u, gr s
    have hQ_d : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Q 0 (Icc 0 1) u := fun u hu ↦ by
      have hP_d : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, gr s) (gr u) u :=
        intervalIntegral.integral_hasDerivAt_right (hgr_c.intervalIntegrable 0 u)
          (hgr_c.stronglyMeasurableAtFilter volume (𝓝 u)) hgr_c.continuousAt
      exact ((hwithin u hu).sub hP_d.hasDerivWithinAt).congr_deriv
        (by dsimp only [gr]; rw [hclamp u hu, sub_self])
    have hQt : Q t = Q 0 := const_of_hasDerivWithinAt_zero_Icc01 hQ_d ht
    have hQ0 : Q 0 = S 0 := by simp [Q]
    have hP_eq : ∫ s in (0 : ℝ)..t, gr s = ∫ s in (0 : ℝ)..t, rhs s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hsI : s ∈ Icc (0 : ℝ) t := by simpa [Set.uIcc_of_le ht.1] using hs
        dsimp only [gr]; rw [hclamp s ⟨hsI.1, hsI.2.trans ht.2⟩]
    rw [hQ0] at hQt; dsimp only [Q] at hQt; rw [hP_eq] at hQt; exact hQt

/-- **Proposition 4.1 (`C²` critical-point characterization of `\eqref{A}`)**: a `C²` curve
`r : [0, 1] → I` into an open set `I` (with positive `C¹` weight `θ` and `C²` potential `F`) is a
critical point of `twoPointAction θ F` under fixed-endpoint `C¹` variations `η` (`η 0 = η 1 = 0`)
if and only if `(r, t ↦ deriv r t / θ (r t))` satisfies `SolvesTwoPointHamODEOn 1 θ F r S`. -/
theorem proposition_4_1_critical_point_iff {I : Set ℝ} {θ F r : ℝ → ℝ} (hI : IsOpen I)
    (hθ_c1 : ContDiffOn ℝ 1 θ I) (hθ_pos : ∀ u ∈ I, 0 < θ u) (hF_c2 : ContDiffOn ℝ 2 F I)
    (hr_mem : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ I)
    (hr_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ r t)
    (hr'_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv r) t)
    (hr''_c : ContinuousOn (deriv (deriv r)) (Icc 0 1)) :
    (∀ η : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ η t) →
      ContinuousOn (deriv η) (Icc 0 1) → η 0 = 0 → η 1 = 0 →
      HasDerivAt (fun ε ↦ twoPointAction θ F (fun t ↦ r t + ε * η t)) 0 0) ↔
    SolvesTwoPointHamODEOn 1 θ F r (fun t ↦ deriv r t / θ (r t)) := by
  have hr_c : ContinuousOn r (Icc 0 1) := fun t ht ↦ (hr_diff t ht).continuousAt.continuousWithinAt
  have hr'_c : ContinuousOn (deriv r) (Icc 0 1) := fun t ht ↦
    (hr'_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨hθ_diff, hθ'_c⟩ := open_contDiffOn_deriv hI hθ_c1 le_rfl
  obtain ⟨_, _, hV'_c⟩ := open_contDiffOn_potential hI hθ_c1 hF_c2
  let S : ℝ → ℝ := fun t ↦ deriv r t / θ (r t)
  let rhs : ℝ → ℝ := fun t ↦
    -(1 / 2 : ℝ) * S t ^ 2 * deriv θ (r t) +
      deriv (fun u ↦ (θ u / 2) * deriv F u ^ 2) (r t)
  have hS_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ S t := fun t ht ↦
    (hr'_diff t ht).div ((hθ_diff _ (hr_mem t ht)).comp t (hr_diff t ht))
      (hθ_pos _ (hr_mem t ht)).ne'
  have hS_d_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      deriv S t = (deriv (deriv r) t * θ (r t) - deriv r t * (deriv θ (r t) * deriv r t)) /
        θ (r t) ^ 2 := fun t ht ↦ by
    have hd := (hr'_diff t ht).hasDerivAt.div
      ((hθ_diff _ (hr_mem t ht)).hasDerivAt.comp t (hr_diff t ht).hasDerivAt)
      (hθ_pos _ (hr_mem t ht)).ne'
    change HasDerivAt S _ t at hd
    rw [hd.deriv]
    rfl
  have hS'_c : ContinuousOn (deriv S) (Icc 0 1) := (continuousOn_congr hS_d_eq).mpr <|
    ((hr''_c.mul (hθ_c1.continuousOn.comp hr_c hr_mem)).sub
      (hr'_c.mul ((hθ'_c.comp hr_c hr_mem).mul hr'_c))).div
      ((hθ_c1.continuousOn.comp hr_c hr_mem).pow 2) fun t ht ↦
        sq_pos_of_pos (hθ_pos _ (hr_mem t ht)) |>.ne'
  have hS_c : ContinuousOn S (Icc 0 1) := fun t ht ↦ (hS_diff t ht).continuousAt.continuousWithinAt
  have hrhs_c : ContinuousOn rhs (Icc 0 1) :=
    ((continuousOn_const.mul (hS_c.pow 2)).mul (hθ'_c.comp hr_c hr_mem)).add
      (hV'_c.comp hr_c hr_mem)
  have hc1 := proposition_4_1_c1_euler_lagrange hI hθ_c1 hθ_pos hF_c2 hr_mem hr_diff hr'_c
  dsimp only at hc1
  rw [hc1]
  constructor
  · rintro ⟨hr_S, _, hIoo⟩
    refine ⟨hr_S, fun t ht ↦ ?_⟩
    have hdiff_eq : EqOn (deriv S) rhs (Ioo 0 1) := fun s hs ↦ (hIoo s hs).deriv
    have hclos : t ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
      exact ht
    have : NeBot (𝓝[Ioo (0 : ℝ) 1] t) := mem_closure_iff_nhdsWithin_neBot.mp hclos
    have ht1 : Tendsto (deriv S) (𝓝[Ioo (0 : ℝ) 1] t) (𝓝 (deriv S t)) :=
      (hS'_c t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
    have ht2 : Tendsto rhs (𝓝[Ioo (0 : ℝ) 1] t) (𝓝 (rhs t)) :=
      (hrhs_c t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
    have hEq_Icc : deriv S t = rhs t :=
      tendsto_nhds_unique (ht1.congr' (eventually_nhdsWithin_of_forall hdiff_eq)) ht2
    change HasDerivAt S _ t
    exact (hS_diff t ht).hasDerivAt.congr_deriv hEq_Icc
  · intro hsol
    exact ⟨hsol.deriv_r, fun t ht ↦ (hsol.deriv_S t ht).hasDerivWithinAt,
      fun t ht ↦ hsol.deriv_S t (Ioo_subset_Icc_self ht)⟩

/-- **Proposition 4.1 (minimizer implication)**: any `C²` minimizer (or fixed-endpoint local
minimizer) `r` of problem `\eqref{A}` in open `I` satisfies `SolvesTwoPointHamODEOn 1 θ F r S`
with `S(t) = r'(t) / θ(r(t))` (and a `C¹` minimizer satisfies the Euler–Lagrange equation via
`HasDerivWithinAt` on `[0, 1]` and `HasDerivAt` on `(0, 1)`). -/
theorem proposition_4_1_local_min {I : Set ℝ} {θ F r : ℝ → ℝ} (hI : IsOpen I)
    (hθ_c1 : ContDiffOn ℝ 1 θ I) (hθ_pos : ∀ u ∈ I, 0 < θ u) (hF_c2 : ContDiffOn ℝ 2 F I)
    (hr_mem : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ I)
    (hr_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ r t)
    (hr'_c : ContinuousOn (deriv r) (Icc 0 1))
    (hmin : ∀ y : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, y t ∈ I) →
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ y t) → ContinuousOn (deriv y) (Icc 0 1) →
      y 0 = r 0 → y 1 = r 1 → twoPointAction θ F r ≤ twoPointAction θ F y) :
    let S : ℝ → ℝ := fun t ↦ deriv r t / θ (r t)
    let rhs : ℝ → ℝ := fun t ↦
      -(1 / 2 : ℝ) * S t ^ 2 * deriv θ (r t) +
        deriv (fun u ↦ (θ u / 2) * deriv F u ^ 2) (r t)
    ((∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt r (S t * θ (r t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt S (rhs t) (Icc 0 1) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt S (rhs t) t)) ∧
    ((∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv r) t) →
      ContinuousOn (deriv (deriv r)) (Icc 0 1) → SolvesTwoPointHamODEOn 1 θ F r S) := by
  intro S rhs
  have hr_c : ContinuousOn r (Icc 0 1) := fun t ht ↦ (hr_diff t ht).continuousAt.continuousWithinAt
  have hcrit : ∀ η : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ η t) →
      ContinuousOn (deriv η) (Icc 0 1) → η 0 = 0 → η 1 = 0 →
      HasDerivAt (fun ε ↦ twoPointAction θ F (fun t ↦ r t + ε * η t)) 0 0 := by
    intro η hη_diff hη'_c hη0 hη1
    have hη_c : ContinuousOn η (Icc 0 1) := fun t ht ↦
      (hη_diff t ht).continuousAt.continuousWithinAt
    obtain ⟨δ, hδ, hband⟩ := exists_variation_band hI hr_mem hr_c hη_c
    have hloc : IsLocalMin (fun ε ↦ twoPointAction θ F (fun t ↦ r t + ε * η t)) 0 := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun ε hε ↦ ?_
      have hle := hmin (fun t ↦ r t + ε * η t) (fun t ht ↦ hband ε ⟨hε.1.le, hε.2.le⟩ t ht)
        (fun t ht ↦ (hr_diff t ht).add ((hη_diff t ht).const_mul ε))
        ((continuousOn_congr fun t ht ↦
          ((hr_diff t ht).hasDerivAt.fun_add ((hη_diff t ht).hasDerivAt.const_mul ε)).deriv).mpr
          (hr'_c.add (continuousOn_const.mul hη'_c)))
        (by simp [hη0]) (by simp [hη1])
      simpa using hle
    have hd : HasDerivAt (fun ε ↦ twoPointAction θ F (fun t ↦ r t + ε * η t))
        (∫ t in (0 : ℝ)..1, (rhs t * η t + S t * deriv η t)) 0 := by
      simpa only [S, rhs] using
        proposition_4_1_firstVariation hI hθ_c1 hθ_pos hF_c2 hr_mem hr_diff hr'_c hη_diff hη'_c
    exact hd.congr_deriv (hloc.hasDerivAt_eq_zero hd)
  exact ⟨(proposition_4_1_c1_euler_lagrange hI hθ_c1 hθ_pos hF_c2 hr_mem hr_diff hr'_c).mp hcrit,
    fun hr'_diff hr''_c ↦
      (proposition_4_1_critical_point_iff hI hθ_c1 hθ_pos hF_c2 hr_mem hr_diff hr'_diff hr''_c).mp
        hcrit⟩

private lemma hasDerivAt_pairLine (u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (![w, 1 - w] : Fin 2 → ℝ))
      ((Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) -
        (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)) u := by
  have hlin : (fun w : ℝ ↦ (![w, 1 - w] : Fin 2 → ℝ)) =
      fun w ↦ w • (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) +
        (1 - w) • (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) := by
    ext w i; fin_cases i <;> simp
  rw [hlin]
  exact (((hasDerivAt_id u).smul_const (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)).fun_add
    ((HasDerivAt.sub (hasDerivAt_const u (1 : ℝ)) (hasDerivAt_id u)).smul_const
      (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ))).congr_deriv (by simp [sub_eq_add_neg])

private lemma deriv_theta_diag_of_symm {Θ : ℝ → ℝ → ℝ} (hΘsym : ∀ x y, Θ x y = Θ y x)
    (hΘc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Θ p.1 p.2)) (u : ℝ) :
    deriv (fun w : ℝ ↦ Θ w (1 - w)) u =
      partialTheta1 Θ u (1 - u) - partialTheta1 Θ (1 - u) u := by
  have hdiff := hΘc1.differentiable one_ne_zero (u, 1 - u)
  have hd := hasDerivAt_theta_comp hdiff (hasDerivAt_id u)
    (HasDerivAt.sub (hasDerivAt_const u (1 : ℝ)) (hasDerivAt_id u))
  change HasDerivAt (fun w : ℝ ↦ Θ w (1 - w)) _ u at hd
  rw [hd.deriv]
  simp only [id_eq, Pi.sub_apply]
  rw [partialTheta2_eq_partialTheta1_swap hΘsym u (1 - u)]
  ring

/-- **Section 4 reduction from `\eqref{F-17-0}` to `SolvesTwoPointHamODEOn`**: any `Fin 2`
Hamiltonian solution `(ρ, S)` on `[0, 1]` with `ρ 0 0 + ρ 0 1 = 1` reduces via `r = ρ · 0` and
`S_diff = S · 0 - S · 1` to `SolvesTwoPointHamODEOn 1 θ F r S_diff` (L940–951). -/
theorem solvesDiscreteHamiltonianOn_top_finTwo_to_twoPoint {Θ : ℝ → ℝ → ℝ} {F₂ : (Fin 2 → ℝ) → ℝ}
    {ρ S : ℝ → Fin 2 → ℝ} (hΘsym : ∀ x y, Θ x y = Θ y x)
    (hΘc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Θ p.1 p.2)) (hF₂c2 : ContDiff ℝ 2 F₂)
    (hsum0 : ρ 0 0 + ρ 0 1 = 1)
    (hsol : SolvesDiscreteHamiltonianOn 1 (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) Θ F₂ ρ S) :
    (∀ t ∈ Icc (0 : ℝ) 1, ρ t 0 + ρ t 1 = 1) ∧
      SolvesTwoPointHamODEOn 1 (fun u ↦ Θ u (1 - u)) (fun u ↦ F₂ ![u, 1 - u])
        (fun t ↦ ρ t 0) (fun t ↦ S t 0 - S t 1) := by
  classical
  have hn0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by ext j; fin_cases j <;> simp
  have hn1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by ext j; fin_cases j <;> simp
  have hsum : ∀ t ∈ Icc (0 : ℝ) 1, ρ t 0 + ρ t 1 = 1 := fun t ht ↦ by
    rw [← hsum0]
    refine const_of_hasDerivAt_zero_Icc (g := fun s ↦ ρ s 0 + ρ s 1) ht.1 fun s hs ↦ ?_
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    refine ((hsol.deriv_rho s hs1 0).fun_add (hsol.deriv_rho s hs1 1)).congr_deriv ?_
    rw [hn0, hn1]; simp [hΘsym (ρ s 1) (ρ s 0)]; ring
  let θ : ℝ → ℝ := fun u ↦ Θ u (1 - u)
  let F : ℝ → ℝ := fun u ↦ F₂ ![u, 1 - u]
  let Ψ : (Fin 2 → ℝ) → ℝ := fun η ↦
    (1 / 2 : ℝ) * ∑ k : Fin 2, ∑ l ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset k,
      ((1 : ℝ) / 2) * (partialDeriv F₂ η k - partialDeriv F₂ η l) ^ 2 * Θ (η k) (η l)
  have hΨ_c1 : ContDiff ℝ 1 Ψ := by
    have hpd_c1 : ∀ k : Fin 2, ContDiff ℝ 1 (fun η : Fin 2 → ℝ ↦ partialDeriv F₂ η k) := fun k ↦ by
      have hfd : ContDiff ℝ 1 (fderiv ℝ F₂) := hF₂c2.fderiv_right (by norm_num)
      have heval : (fun η : Fin 2 → ℝ ↦ partialDeriv F₂ η k) =
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))) ∘ fderiv ℝ F₂ := by
        ext η; rw [Function.comp_apply, ContinuousLinearMap.apply_apply, partialDeriv_def]
      rw [heval]
      exact (ContinuousLinearMap.contDiff _).comp hfd
    have hΘ_comp : ∀ k l : Fin 2, ContDiff ℝ 1 (fun η : Fin 2 → ℝ ↦ Θ (η k) (η l)) := fun k l ↦
      hΘc1.comp ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) k).prodMk
        (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) l))
    exact contDiff_const.mul (ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦
      ((contDiff_const.mul (((hpd_c1 k).sub (hpd_c1 l)).pow 2)).mul (hΘ_comp k l)))
  have hΨ_eq : ∀ u : ℝ, Ψ ![u, 1 - u] = (θ u / 2) * deriv F u ^ 2 := fun u ↦ by
    have hFd : HasDerivAt F
        (partialDeriv F₂ ![u, 1 - u] 0 - partialDeriv F₂ ![u, 1 - u] 1) u := by
      have hc := (hF₂c2.differentiable (by norm_num) ![u, 1 - u]).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_pairLine u)
      simpa [F, partialDeriv_def, ContinuousLinearMap.map_sub, Function.comp_def] using hc
    have hΨ0 : Ψ ![u, 1 - u] = (1 / 2 : ℝ) *
        ((partialDeriv F₂ ![u, 1 - u] 0 - partialDeriv F₂ ![u, 1 - u] 1) ^ 2 * Θ u (1 - u)) := by
      dsimp only [Ψ]
      rw [Fin.sum_univ_two, hn0, hn1]
      simp [hΘsym (1 - u) u]; ring
    rw [hΨ0, hFd.deriv]; dsimp only [θ]; ring
  have hV_deriv : ∀ u : ℝ,
      deriv (fun w ↦ (θ w / 2) * deriv F w ^ 2) u =
        partialDeriv Ψ ![u, 1 - u] 0 - partialDeriv Ψ ![u, 1 - u] 1 := fun u ↦ by
    have hfun : (fun w ↦ (θ w / 2) * deriv F w ^ 2) = Ψ ∘ fun w : ℝ ↦ (![w, 1 - w] : Fin 2 → ℝ) :=
      funext fun w ↦ (hΨ_eq w).symm
    have hc := (hΨ_c1.differentiable one_ne_zero ![u, 1 - u]).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_pairLine u)
    rw [hfun, hc.deriv, partialDeriv_def, partialDeriv_def, ContinuousLinearMap.map_sub]
  have hθ_deriv : ∀ u : ℝ,
      deriv θ u = partialTheta1 Θ u (1 - u) - partialTheta1 Θ (1 - u) u :=
    deriv_theta_diag_of_symm hΘsym hΘc1
  refine ⟨hsum, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hr1 : ρ t 1 = 1 - ρ t 0 := by linarith [hsum t ht]
    refine (hsol.deriv_rho t ht 0).congr_deriv ?_
    rw [hn0]; simp [hr1]
  · have hr1 : ρ t 1 = 1 - ρ t 0 := by linarith [hsum t ht]
    have hvec : ρ t = ![ρ t 0, 1 - ρ t 0] := by ext i; fin_cases i <;> simp [hr1]
    refine ((hsol.deriv_S t ht 0).sub (hsol.deriv_S t ht 1)).congr_deriv ?_
    rw [hn0, hn1]; simp only [Finset.sum_singleton, one_mul]
    rw [hV_deriv (ρ t 0), hθ_deriv (ρ t 0)]
    dsimp only [Ψ] at *
    rw [← hvec, hr1]
    ring

/-- **Proposition 4.1 (lift to two-node Hamiltonian system `\eqref{F-17-0}`)**: any solution
`(r, S)` of the reduced system `SolvesTwoPointHamODEOn 1 θ F r S` (with `θ(u) = Θ(u, 1 - u)` and
`F(u) = F₂ ![u, 1 - u]`, symmetric `C¹` `Θ`, `C²` `F₂`) lifts to a solution `(ρ₂, S₂)` of the
two-node system `SolvesDiscreteHamiltonianOn 1 (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) Θ F₂ ρ₂ S₂`
satisfying `ρ₂ t = ![r t, 1 - r t]` and `S₂ t 0 - S₂ t 1 = S t`. -/
theorem proposition_4_1_lift_finTwo {Θ : ℝ → ℝ → ℝ} {F₂ : (Fin 2 → ℝ) → ℝ} {r S : ℝ → ℝ}
    (hΘsym : ∀ x y, Θ x y = Θ y x) (hΘc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Θ p.1 p.2))
    (hF₂c2 : ContDiff ℝ 2 F₂)
    (hsol : SolvesTwoPointHamODEOn 1 (fun u ↦ Θ u (1 - u)) (fun u ↦ F₂ ![u, 1 - u]) r S) :
    ∃ ρ₂ S₂ : ℝ → Fin 2 → ℝ,
      (∀ t : ℝ, ρ₂ t = ![r t, 1 - r t]) ∧ (∀ t : ℝ, S₂ t 0 - S₂ t 1 = S t) ∧
      SolvesDiscreteHamiltonianOn 1 (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) Θ F₂ ρ₂ S₂ := by
  classical
  have hn0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by ext j; fin_cases j <;> simp
  have hn1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by ext j; fin_cases j <;> simp
  let θ : ℝ → ℝ := fun u ↦ Θ u (1 - u)
  let F : ℝ → ℝ := fun u ↦ F₂ ![u, 1 - u]
  let Ψ : (Fin 2 → ℝ) → ℝ := fun η ↦
    (1 / 2 : ℝ) * ∑ k : Fin 2, ∑ l ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset k,
      ((1 : ℝ) / 2) * (partialDeriv F₂ η k - partialDeriv F₂ η l) ^ 2 * Θ (η k) (η l)
  have hpd_c1 : ∀ k : Fin 2, ContDiff ℝ 1 (fun η : Fin 2 → ℝ ↦ partialDeriv F₂ η k) := fun k ↦ by
    have hfd : ContDiff ℝ 1 (fderiv ℝ F₂) := hF₂c2.fderiv_right (by norm_num)
    have heval : (fun η : Fin 2 → ℝ ↦ partialDeriv F₂ η k) =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))) ∘ fderiv ℝ F₂ := by
      ext η; rw [Function.comp_apply, ContinuousLinearMap.apply_apply, partialDeriv_def]
    rw [heval]; exact (ContinuousLinearMap.contDiff _).comp hfd
  have hΨ_c1 : ContDiff ℝ 1 Ψ :=
    contDiff_const.mul (ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦
      ((contDiff_const.mul (((hpd_c1 k).sub (hpd_c1 l)).pow 2)).mul
        (hΘc1.comp ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) k).prodMk
          (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) l)))))
  have hpartialPsi_cont : Continuous (fun η : Fin 2 → ℝ ↦ partialDeriv Ψ η 0) := by
    have heval : (fun η : Fin 2 → ℝ ↦ partialDeriv Ψ η 0) =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single (0 : Fin 2) (1 : ℝ))) ∘ fderiv ℝ Ψ := by
      ext η; rw [Function.comp_apply, ContinuousLinearMap.apply_apply, partialDeriv_def]
    rw [heval]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single (0 : Fin 2) (1 : ℝ))).continuous.comp
      (hΨ_c1.continuous_fderiv one_ne_zero)
  have hpartialTheta_cont : Continuous (fun p : ℝ × ℝ ↦ partialTheta1 Θ p.1 p.2) := by
    have heval : (fun p : ℝ × ℝ ↦ partialTheta1 Θ p.1 p.2) =
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘
          fderiv ℝ (fun p : ℝ × ℝ ↦ Θ p.1 p.2) := by
      ext p
      have hdiff := hΘc1.differentiable one_ne_zero p
      have hp : HasDerivAt (fun u : ℝ ↦ (u, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hx1 := hdiff.hasFDerivAt.comp_hasDerivAt p.1 hp
      rw [Function.comp_apply, ContinuousLinearMap.apply_apply, partialTheta1_def]
      exact hx1.deriv
    rw [heval]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hΘc1.continuous_fderiv one_ne_zero)
  have hr_c : ContinuousOn r (Icc 0 1) := fun t ht ↦
    (hsol.deriv_r t ht).continuousAt.continuousWithinAt
  have hS_c : ContinuousOn S (Icc 0 1) := fun t ht ↦
    (hsol.deriv_S t ht).continuousAt.continuousWithinAt
  let rhs0 : ℝ → ℝ := fun t ↦
    -(1 / 2 : ℝ) * S t ^ 2 * partialTheta1 Θ (r t) (1 - r t) +
      partialDeriv Ψ ![r t, 1 - r t] 0
  have hrhs0_c : ContinuousOn rhs0 (Icc 0 1) := by
    have hvec_c : ContinuousOn (fun t ↦ (![r t, 1 - r t] : Fin 2 → ℝ)) (Icc 0 1) :=
      continuousOn_pi.mpr fun i ↦ by
        fin_cases i
        · exact hr_c
        · exact continuousOn_const.sub hr_c
    have hpair_c : ContinuousOn (fun t ↦ (r t, 1 - r t)) (Icc 0 1) :=
      hr_c.prodMk (continuousOn_const.sub hr_c)
    exact ((continuousOn_const.mul (hS_c.pow 2)).mul
      (hpartialTheta_cont.comp_continuousOn hpair_c)).add
      (hpartialPsi_cont.comp_continuousOn hvec_c)
  let gr : ℝ → ℝ := fun t ↦ rhs0 (max 0 (min 1 t))
  have hmap : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hclamp : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min 1 t) = t := fun t ht ↦ by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hgr_c : Continuous gr := hrhs0_c.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) hmap
  let S₁ : ℝ → ℝ := fun t ↦ S 0 + ∫ s in (0 : ℝ)..t, gr s
  let ρ₂ : ℝ → Fin 2 → ℝ := fun t ↦ ![r t, 1 - r t]
  let S₂ : ℝ → Fin 2 → ℝ := fun t ↦ ![S₁ t, S₁ t - S t]
  have hΨ_eq : ∀ u : ℝ, Ψ ![u, 1 - u] = (θ u / 2) * deriv F u ^ 2 := fun u ↦ by
    have hFd : HasDerivAt F
        (partialDeriv F₂ ![u, 1 - u] 0 - partialDeriv F₂ ![u, 1 - u] 1) u := by
      have hc := (hF₂c2.differentiable (by norm_num) ![u, 1 - u]).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_pairLine u)
      simpa [F, partialDeriv_def, ContinuousLinearMap.map_sub, Function.comp_def] using hc
    have hΨ0 : Ψ ![u, 1 - u] = (1 / 2 : ℝ) *
        ((partialDeriv F₂ ![u, 1 - u] 0 - partialDeriv F₂ ![u, 1 - u] 1) ^ 2 * Θ u (1 - u)) := by
      dsimp only [Ψ]; rw [Fin.sum_univ_two, hn0, hn1]; simp [hΘsym (1 - u) u]; ring
    rw [hΨ0, hFd.deriv]; dsimp only [θ]; ring
  have hV_deriv : ∀ u : ℝ,
      deriv (fun w ↦ (θ w / 2) * deriv F w ^ 2) u =
        partialDeriv Ψ ![u, 1 - u] 0 - partialDeriv Ψ ![u, 1 - u] 1 := fun u ↦ by
    have hfun : (fun w ↦ (θ w / 2) * deriv F w ^ 2) = Ψ ∘ fun w : ℝ ↦ (![w, 1 - w] : Fin 2 → ℝ) :=
      funext fun w ↦ (hΨ_eq w).symm
    have hc := (hΨ_c1.differentiable one_ne_zero ![u, 1 - u]).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_pairLine u)
    rw [hfun, hc.deriv, partialDeriv_def, partialDeriv_def, ContinuousLinearMap.map_sub]
  have hθ_deriv : ∀ u : ℝ,
      deriv θ u = partialTheta1 Θ u (1 - u) - partialTheta1 Θ (1 - u) u :=
    deriv_theta_diag_of_symm hΘsym hΘc1
  have hS₁_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt S₁ (rhs0 t) t := fun t ht ↦ by
    have hd := (hasDerivAt_const t (S 0)).add
      (intervalIntegral.integral_hasDerivAt_right (hgr_c.intervalIntegrable 0 t)
        (hgr_c.stronglyMeasurableAtFilter volume (𝓝 t)) hgr_c.continuousAt)
    change HasDerivAt S₁ _ t at hd
    refine hd.congr_deriv ?_
    dsimp only [gr]; rw [hclamp t ht, zero_add]
  refine ⟨ρ₂, S₂, fun _ ↦ rfl, fun t ↦ by simp [S₂], ⟨fun t ht j ↦ ?_, fun t ht j ↦ ?_⟩⟩
  · rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> decide) with rfl | rfl
    · rw [hn0]; simpa [ρ₂, S₂, θ] using hsol.deriv_r t ht
    · rw [hn1]
      have hd := (hasDerivAt_const t (1 : ℝ)).fun_sub (hsol.deriv_r t ht)
      refine hd.congr_deriv ?_
      simp [ρ₂, S₂, hΘsym (1 - r t) (r t)]
  · rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> decide) with rfl | rfl
    · rw [hn0]
      refine (hS₁_d t ht).congr_deriv ?_
      simp [ρ₂, S₂, rhs0, Ψ]
      ring
    · rw [hn1]
      have hd := (hS₁_d t ht).sub (hsol.deriv_S t ht)
      refine hd.congr_deriv ?_
      simp only [Finset.sum_singleton, one_mul]
      simp only [ρ₂, S₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [rhs0]
      rw [hθ_deriv (r t), hV_deriv (r t)]
      dsimp only [Ψ]
      ring

/-- Joint non-vacuity witness for Proposition 4.1: with `Θ ≡ 1`, quadratic two-node potential
`F₂ ![u, v] = (u - v)^2 / 8` (giving `F(u) = (u - 1/2)^2 / 2` along `u + v = 1`), and any
endpoints `r₀, r₁ ∈ ℝ`, the curve `r(t) = xBVP (r₀ - 1/2) (r₁ - 1/2) t + 1/2` is `C²`, minimizes
`twoPointAction`, satisfies the vanishing-first-variation critical-point condition, solves
`SolvesTwoPointHamODEOn 1`, and lifts to the two-node `\eqref{F-17-0}` Hamiltonian flow. -/
theorem proposition_4_1_nonvacuity (r₀ r₁ : ℝ) :
    let Θ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let θ : ℝ → ℝ := fun u ↦ Θ u (1 - u)
    let F₂ : (Fin 2 → ℝ) → ℝ := fun η ↦ (η 0 - η 1) ^ 2 / 8
    let F : ℝ → ℝ := fun u ↦ F₂ ![u, 1 - u]
    let r : ℝ → ℝ := fun t ↦ xBVP (r₀ - 1 / 2) (r₁ - 1 / 2) t + 1 / 2
    r 0 = r₀ ∧ r 1 = r₁ ∧
      (∀ η : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ η t) →
        ContinuousOn (deriv η) (Icc 0 1) → η 0 = 0 → η 1 = 0 →
        HasDerivAt (fun ε ↦ twoPointAction θ F (fun t ↦ r t + ε * η t)) 0 0) ∧
      SolvesTwoPointHamODEOn 1 θ F r (fun t ↦ deriv r t / θ (r t)) ∧
      (∃ ρ₂ S₂ : ℝ → Fin 2 → ℝ,
        (∀ t : ℝ, ρ₂ t = ![r t, 1 - r t]) ∧
        (∀ t : ℝ, S₂ t 0 - S₂ t 1 = deriv r t / θ (r t)) ∧
        SolvesDiscreteHamiltonianOn 1 (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) Θ F₂ ρ₂ S₂) := by
  intro Θ θ F₂ F r
  have hΘsym : ∀ x y, Θ x y = Θ y x := fun _ _ ↦ rfl
  have hΘc1_prod : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Θ p.1 p.2) := contDiff_const
  have hθc1 : ContDiffOn ℝ 1 θ univ := contDiff_const.contDiffOn
  have hF₂c2 : ContDiff ℝ 2 F₂ :=
    (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).sub
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).pow 2).div_const 8
  have hFc2 : ContDiffOn ℝ 2 F univ := by
    have h1 : ContDiff ℝ 2 (fun u : ℝ ↦ (u - (1 - u)) ^ 2 / 8) :=
      ((contDiff_id.sub (contDiff_const.sub contDiff_id)).pow 2).div_const 8
    exact h1.contDiffOn.congr fun u _ ↦ by simp [F, F₂]
  have hs1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  have hr0 : r 0 = r₀ := by
    simp [r, xBVP_def, Real.sinh_zero, hs1]
  have hr1 : r 1 = r₁ := by
    simp [r, xBVP_def, Real.sinh_zero, hs1]
  have hr_d : ∀ t : ℝ, HasDerivAt r
      ((-(r₀ - 1 / 2) * Real.cosh (1 - t) + (r₁ - 1 / 2) * Real.cosh t) / Real.sinh 1) t :=
    fun t ↦ (hasDerivAt_xBVP (r₀ - 1 / 2) (r₁ - 1 / 2) t).add_const (1 / 2 : ℝ)
  have hr'_d : ∀ t : ℝ, HasDerivAt (deriv r) (xBVP (r₀ - 1 / 2) (r₁ - 1 / 2) t) t := fun t ↦
    (hasDerivAt_xBVP' (r₀ - 1 / 2) (r₁ - 1 / 2) t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hr_d s).deriv)
  have hF_eq : F = fun u ↦ (u - 1 / 2) ^ 2 / 2 := by
    ext u; dsimp only [F, F₂]; simp; ring
  have hVF_d : ∀ u : ℝ, HasDerivAt (fun w ↦ (θ w / 2) * deriv F w ^ 2) (u - 1 / 2) u := fun u ↦ by
    have hF_d : ∀ w : ℝ, deriv F w = w - 1 / 2 := fun w ↦ by
      rw [hF_eq]
      exact ((HasDerivAt.fun_pow ((hasDerivAt_id w).sub_const (1 / 2 : ℝ)) 2).div_const 2
        |>.congr_deriv (by simp)).deriv
    simp_rw [hF_d]; dsimp only [θ, Θ]
    exact ((HasDerivAt.fun_pow ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)) 2).const_mul
      (1 / 2 : ℝ)).congr_deriv (by simp)
  have hsol : SolvesTwoPointHamODEOn 1 θ F r (fun t ↦ deriv r t / θ (r t)) := by
    refine ⟨fun t _ ↦ (hr_d t).congr_deriv (by simp [θ, Θ, (hr_d t).deriv]), fun t _ ↦ ?_⟩
    have hS : (fun s ↦ deriv r s / θ (r s)) = deriv r := by ext s; simp [θ, Θ]
    rw [hS]
    refine (hr'_d t).congr_deriv ?_
    rw [(hVF_d (r t)).deriv]
    simp [θ, Θ, r]
  have hr''_c : ContinuousOn (deriv (deriv r)) (Icc 0 1) := by
    rw [show deriv (deriv r) = xBVP (r₀ - 1 / 2) (r₁ - 1 / 2) from
      funext fun t ↦ (hr'_d t).deriv]
    have hc : Continuous (xBVP (r₀ - 1 / 2) (r₁ - 1 / 2)) := by
      rw [show xBVP (r₀ - 1 / 2) (r₁ - 1 / 2) =
          fun t ↦ ((r₀ - 1 / 2) * Real.sinh (1 - t) + (r₁ - 1 / 2) * Real.sinh t) /
            Real.sinh 1 from funext (xBVP_def _ _)]
      exact ((continuous_const.mul
        (Real.continuous_sinh.comp (continuous_const.sub continuous_id))).add
        (continuous_const.mul Real.continuous_sinh)).div_const _
    exact hc.continuousOn
  have hcrit := (proposition_4_1_critical_point_iff isOpen_univ hθc1 (fun _ _ ↦ zero_lt_one)
    hFc2 (fun _ _ ↦ mem_univ _) (fun t _ ↦ (hr_d t).differentiableAt)
    (fun t _ ↦ (hr'_d t).differentiableAt) hr''_c).mpr hsol
  exact ⟨hr0, hr1, hcrit, hsol, proposition_4_1_lift_finTwo hΘsym hΘc1_prod hF₂c2 hsol⟩

end VariationalEulerLagrange

end Papers.arxiv_2203_00142
