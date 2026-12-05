module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, "On weak convergence of
   quasi-infinitely divisible laws", arXiv:2204.13667 (v1), https://arxiv.org/abs/2204.13667,
   DOI: https://doi.org/10.2140/pjm.2023.322.341. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13667.StieltjesIntegral

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Sequences
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Helly's Theorems and Pointwise Convergence of Fourier–Stieltjes Transforms

Helly's selection and convergence theorems in $\mathbf{V}$ (`IsRightContBVZeroAtBot`), uniform
variation boundedness under weak convergence, and almost-everywhere convergence criteria for
Fourier–Stieltjes transforms (`arXiv:2204.13667v1`, Sections 2 and 4).

## Main declarations

* `Papers.arxiv_2204_13667.helly_first_theorem`, `helly_second_theorem_c0`.
* `Papers.arxiv_2204_13667.exists_bv_of_ae_tendsto_fourierStieltjes`.
* `Papers.arxiv_2204_13667.WeaklyConvergesBV.isBoundedUnder_totalVariationReal`,
  `WeaklyConvergesBV.convergesBasically`.
* `Papers.arxiv_2204_13667.proposition_fourierStieltjes_zero`,
  `exists_bv_of_ae_tendsto_fourierStieltjes_of_neg_bdd`.

## Source correspondence

* `arXiv:2204.13667v1`, Sections 2 & 4 (`main.tex` lines 178, 238–275, 411–517): Theorems 1–2,
  Proposition 1, Helly I–II.
-/

public section

namespace Papers.arxiv_2204_13667

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Helly's first and second theorems and right-continuous $\mathbf{V}$-normalization -/

section Helly

private lemma totalVariationReal_le_of_eVariationOn_le {H : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hev : eVariationOn H Set.univ ≤ ENNReal.ofReal B) : totalVariationReal H ≤ B :=
  totalVariationReal_def H ▸
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hev).trans_eq (ENNReal.toReal_ofReal hB)

private lemma totalVariationReal_le_of_forall_sum_le {H : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ N : ℕ, 0 < N → ∀ u : ℕ → ℝ, Monotone u →
      ∑ i ∈ Finset.range N, |H (u (i + 1)) - H (u i)| ≤ B) : totalVariationReal H ≤ B := by
  refine totalVariationReal_le_of_eVariationOn_le hB (iSup_le fun ⟨N, u, hu, _⟩ ↦ ?_)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [show ∑ i ∈ Finset.range N, edist (H (u (i + 1))) (H (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range N, |H (u (i + 1)) - H (u i)|) by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [edist_dist, Real.dist_eq]]
  exact ENNReal.ofReal_le_ofReal (h N hN u hu)

private lemma exists_subseq_tendsto_monotone {M_seq : ℕ → ℝ → ℝ} {B₀ : ℝ}
    (hmono : ∀ n, Monotone (M_seq n)) (hbdd : ∀ n x, M_seq n x ∈ Set.Icc 0 B₀) :
    ∃ (ψ : ℕ → ℕ) (M_star : ℝ → ℝ), StrictMono ψ ∧ Monotone M_star ∧
      ∀ x : ℝ, Filter.Tendsto (fun k ↦ M_seq (ψ k) x) Filter.atTop (nhds (M_star x)) := by
  obtain ⟨m_rat, hm_rat, φ₁, hφ₁, hlim₁⟩ :=
    (isCompact_univ_pi fun _ : ℚ ↦ isCompact_Icc (a := (0 : ℝ)) (b := B₀)).tendsto_subseq
      (x := fun n (q : ℚ) ↦ M_seq n q) fun n q _ ↦ hbdd n q
  have hlim_rat (q : ℚ) : Tendsto (fun k ↦ M_seq (φ₁ k) q) atTop (nhds (m_rat q)) :=
    ((continuous_apply q).tendsto m_rat).comp hlim₁
  have hm_mono : Monotone m_rat := fun q₁ q₂ hq ↦ le_of_tendsto_of_tendsto
    (hlim_rat q₁) (hlim_rat q₂) (Eventually.of_forall fun k ↦ hmono (φ₁ k) (Rat.cast_mono hq))
  let S (x : ℝ) : Set ℝ := m_rat '' {q : ℚ | x < (q : ℝ)}
  have hne (x : ℝ) : (S x).Nonempty := let ⟨q, hq⟩ := exists_rat_gt x; ⟨m_rat q, q, hq, rfl⟩
  have hlow (x : ℝ) : BddBelow (S x) := ⟨0, by rintro _ ⟨q, _, rfl⟩; exact (hm_rat q trivial).1⟩
  let M_rc (x : ℝ) : ℝ := sInf (S x)
  have hM_rc_mono : Monotone M_rc := fun x y hxy ↦
    csInf_le_csInf (hlow x) (hne y) (Set.image_mono fun _ (hq : y < _) ↦ hxy.trans_lt hq)
  have hconv_cont {x : ℝ} (hcont : ContinuousAt M_rc x) :
      Tendsto (fun k ↦ M_seq (φ₁ k) x) atTop (nhds (M_rc x)) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨δ, hδ, hball⟩ :=
        Metric.eventually_nhds_iff.mp ((tendsto_order.mp hcont.tendsto).1 a ha)
      obtain ⟨q₁, hyq₁, hq₁x⟩ := exists_rat_btwn (by linarith : x - δ / 2 < x)
      have haq₁ : a < m_rat q₁ := (hball (y := x - δ / 2)
        (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)).trans_le
        (csInf_le (hlow (x - δ / 2)) ⟨q₁, hyq₁, rfl⟩)
      exact ((tendsto_order.mp (hlim_rat q₁)).1 a haq₁).mono fun k hk ↦
        hk.trans_le (hmono (φ₁ k) hq₁x.le)
    · obtain ⟨δ, hδ, hball⟩ :=
        Metric.eventually_nhds_iff.mp ((tendsto_order.mp hcont.tendsto).2 b hb)
      obtain ⟨q₂, hxq₂, hq₂y⟩ := exists_rat_btwn (by linarith : x < x + δ / 2)
      have hq₂b : m_rat q₂ < b := (le_csInf (hne (x + δ / 2)) (by
        rintro _ ⟨q, hq : x + δ / 2 < (q : ℝ), rfl⟩
        exact hm_mono (Rat.cast_le.mp (hq₂y.trans hq).le))).trans_lt
        (hball (y := x + δ / 2) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith))
      exact ((tendsto_order.mp (hlim_rat q₂)).2 b hq₂b).mono fun k hk ↦
        (hmono (φ₁ k) hxq₂.le).trans_lt hk
  let E : Set ℝ := {x : ℝ | ¬ ContinuousAt M_rc x}
  have _ : Countable E := hM_rc_mono.countable_not_continuousAt.to_subtype
  obtain ⟨m_disc, _, φ₂, hφ₂, hlim₂⟩ :=
    (isCompact_univ_pi fun _ : E ↦ isCompact_Icc (a := (0 : ℝ)) (b := B₀)).tendsto_subseq
      (x := fun k (d : E) ↦ M_seq (φ₁ k) d.1) fun k d _ ↦ hbdd (φ₁ k) d.1
  classical
  let M_star (x : ℝ) : ℝ := if hx : x ∈ E then m_disc ⟨x, hx⟩ else M_rc x
  have hlim_all (x : ℝ) : Tendsto (fun k ↦ M_seq (φ₁ (φ₂ k)) x) atTop (nhds (M_star x)) := by
    by_cases hx : x ∈ E
    · simpa only [M_star, hx, ↓reduceDIte, Function.comp_def] using
        ((continuous_apply ⟨x, hx⟩).tendsto m_disc).comp hlim₂
    · simpa only [M_star, hx, ↓reduceDIte, Function.comp_def] using
        (hconv_cont (Classical.not_not.mp hx)).comp hφ₂.tendsto_atTop
  exact ⟨φ₁ ∘ φ₂, M_star, hφ₁.comp hφ₂, fun x y hxy ↦ le_of_tendsto_of_tendsto (hlim_all x)
    (hlim_all y) (Eventually.of_forall fun k ↦ hmono (φ₁ (φ₂ k)) hxy), hlim_all⟩

private lemma eVariationOn_rightLim_sub_const_le (G_star : ℝ → ℝ) (c : ℝ) :
    eVariationOn (fun x ↦ Function.rightLim G_star x - c) Set.univ ≤
      eVariationOn G_star Set.univ :=
  (eVariationOn.comp_eq_of_edist_eq (g := fun y : ℝ ↦ y - c) (f := Function.rightLim G_star)
    fun _ _ _ _ ↦ by simp [edist_dist]).trans_le (eVariationOn.eVariationOn_rightLim_le isOpen_univ)

/-- Helly's first selection theorem and right-continuous $\mathbf{V}$-normalization. -/
theorem helly_first_theorem {G_seq : ℕ → ℝ → ℝ} {B₀ : ℝ}
    (hGn : ∀ n, IsRightContBVZeroAtBot (G_seq n))
    (hB₀ : ∀ n, totalVariationReal (G_seq n) ≤ B₀) :
    ∃ (ψ : ℕ → ℕ) (G_star G : ℝ → ℝ) (D : Set ℝ),
      StrictMono ψ ∧ BoundedVariationOn G_star Set.univ ∧
      (∀ x : ℝ, Filter.Tendsto (fun k ↦ G_seq (ψ k) x) Filter.atTop (nhds (G_star x))) ∧
      (∀ x : ℝ, G x = Function.rightLim G_star x - limUnder Filter.atBot G_star) ∧
      IsRightContBVZeroAtBot G ∧ totalVariationReal G ≤ B₀ ∧ D.Countable ∧
      (∀ x ∉ D, G x = G_star x - limUnder Filter.atBot G_star) ∧
      (∀ x₁ ∉ D, ∀ x₂ ∉ D, Filter.Tendsto (fun k ↦ G_seq (ψ k) x₂ - G_seq (ψ k) x₁)
        Filter.atTop (nhds (G x₂ - G x₁))) := by
  have hB₀_nn : 0 ≤ B₀ := (totalVariationReal_nonneg (G_seq 0)).trans (hB₀ 0)
  have hPN (n : ℕ) (x : ℝ) : hahnJordanPos (G_seq n) x ∈ Set.Icc 0 B₀ ∧
      hahnJordanNeg (G_seq n) x ∈ Set.Icc 0 B₀ := by
    have hp := nonneg_of_monotone (hGn n).bv_hahnJordanPos (monotone_hahnJordanPos _) x
    have hn := nonneg_of_monotone (hGn n).bv_hahnJordanNeg (monotone_hahnJordanNeg _) x
    have hsum := (hGn n).prefixVariationReal_eq_hahnJordanPos_add_hahnJordanNeg x
    have hle := ((hGn n).prefixVariationReal_le_totalVariationReal x).trans (hB₀ n)
    exact ⟨⟨hp, by linarith⟩, ⟨hn, by linarith⟩⟩
  obtain ⟨ψ₁, P_star, hψ₁, hP_mono, hP_lim⟩ :=
    exists_subseq_tendsto_monotone (fun n ↦ monotone_hahnJordanPos (G_seq n)) fun n x ↦ (hPN n x).1
  obtain ⟨ψ₂, N_star, hψ₂, hN_mono, hN_lim⟩ := exists_subseq_tendsto_monotone
    (fun k ↦ monotone_hahnJordanNeg (G_seq (ψ₁ k))) fun k x ↦ (hPN (ψ₁ k) x).2
  let ψ := ψ₁ ∘ ψ₂; let G_star (x : ℝ) : ℝ := P_star x - N_star x
  have hG_lim (x : ℝ) : Tendsto (fun k ↦ G_seq (ψ k) x) atTop (nhds (G_star x)) := by
    rw [show (fun k ↦ G_seq (ψ k) x) =
      fun k ↦ hahnJordanPos (G_seq (ψ k)) x - hahnJordanNeg (G_seq (ψ k)) x from
      funext fun k ↦ (hGn (ψ k)).eq_hahnJordanPos_sub_hahnJordanNeg x]
    exact ((hP_lim x).comp hψ₂.tendsto_atTop).sub (hN_lim x)
  have hev_le : eVariationOn G_star Set.univ ≤ ENNReal.ofReal B₀ :=
    (TauCeti.eVariationOn_le_liminf_of_eventually_le (Eventually.of_forall fun k ↦ by
      rw [← ENNReal.ofReal_toReal (hGn (ψ k)).1, ← totalVariationReal_def]
      exact ENNReal.ofReal_le_ofReal (hB₀ (ψ k))) fun x _ ↦ hG_lim x).trans_eq (liminf_const _)
  have hG_star_bv : BoundedVariationOn G_star Set.univ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hev_le
  let G (x : ℝ) : ℝ := Function.rightLim G_star x - limUnder Filter.atBot G_star
  have hev_G := eVariationOn_rightLim_sub_const_le G_star (limUnder Filter.atBot G_star)
  have hG_bv : IsRightContBVZeroAtBot G :=
    ⟨ne_top_of_le_ne_top hG_star_bv hev_G,
      fun _ ↦ hG_star_bv.continuousWithinAt_rightLim.sub continuousWithinAt_const, by
        simpa using (tendsto_rightLim_atBot_of_tendsto hG_star_bv.tendsto_atBot_limUnder).sub
          (tendsto_const_nhds (x := limUnder Filter.atBot G_star))⟩
  let D : Set ℝ := {x : ℝ | ¬ ContinuousAt P_star x} ∪ {x : ℝ | ¬ ContinuousAt N_star x}
  have hG_eq_on {x : ℝ} (hx : x ∉ D) : G x = G_star x - limUnder Filter.atBot G_star := by
    have hcG : ContinuousAt G_star x :=
      (Classical.not_not.mp fun h ↦ hx (Or.inl h)).sub (Classical.not_not.mp fun h ↦ hx (Or.inr h))
    dsimp only [G]; rw [hcG.continuousWithinAt.rightLim_eq]
  refine ⟨ψ, G_star, G, D, hψ₁.comp hψ₂, hG_star_bv, hG_lim, fun _ ↦ rfl, hG_bv,
    totalVariationReal_le_of_eVariationOn_le hB₀_nn (hev_G.trans hev_le),
    hP_mono.countable_not_continuousAt.union hN_mono.countable_not_continuousAt,
    fun _ hx ↦ hG_eq_on hx, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [show G x₂ - G x₁ = G_star x₂ - G_star x₁ by rw [hG_eq_on hx₁, hG_eq_on hx₂]; ring]
  exact (hG_lim x₂).sub (hG_lim x₁)

private lemma stieltjesIntegral_indicator_Ioc_const {W : ℝ → ℝ} (hW : IsRightContBVZeroAtBot W)
    {a b : ℝ} (hab : a ≤ b) (c : ℂ) :
    stieltjesIntegral W ((Set.Ioc a b).indicator fun _ ↦ c) = ((W b - W a : ℝ) : ℂ) * c := by
  rw [stieltjesIntegral_def, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc, integral_const, integral_const]
  simp only [measureReal_def, Measure.restrict_apply_univ, Complex.real_smul, ← sub_mul,
    ← Complex.ofReal_sub]
  rw [← measureReal_def, ← measureReal_def,
    ← (signedStieltjesMeasure W).apply_eq_posPart_real_sub_negPart_real measurableSet_Ioc,
    signedStieltjesMeasure_Ioc hW hab]

private lemma stieltjesIntegral_sum_indicator_Ioc {W : ℝ → ℝ} (hW : IsRightContBVZeroAtBot W)
    (N : ℕ) {u : ℕ → ℝ} (hu : Monotone u) (c : ℕ → ℂ) :
    (signedStieltjesMeasure W).Integrable
      (fun x ↦ ∑ j ∈ Finset.range N, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ ↦ c j) x) ∧
    stieltjesIntegral W
      (fun x ↦ ∑ j ∈ Finset.range N, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ ↦ c j) x) =
      ∑ j ∈ Finset.range N, ((W (u (j + 1)) - W (u j) : ℝ) : ℂ) * c j := by
  induction N with
  | zero => exact ⟨by simp, by simp [stieltjesIntegral_def]⟩
  | succ n ih =>
    have hn := (integrable_signedStieltjesMeasure_of_bound W aestronglyMeasurable_const ‖c n‖
      fun _ ↦ le_rfl).indicator (s := Set.Ioc (u n) (u (n + 1))) measurableSet_Ioc
    rcases integrable_signedStieltjesMeasure_iff.mp ih.1 with ⟨p₁, n₁⟩
    rcases integrable_signedStieltjesMeasure_iff.mp hn with ⟨p₂, n₂⟩
    rw [show (fun x ↦ ∑ j ∈ Finset.range (n + 1),
          (Set.Ioc (u j) (u (j + 1))).indicator (fun _ ↦ c j) x) =
        (fun x ↦ ∑ j ∈ Finset.range n, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ ↦ c j) x) +
          (Set.Ioc (u n) (u (n + 1))).indicator fun _ ↦ c n from
      funext fun _ ↦ Finset.sum_range_succ _ n]
    refine ⟨integrable_signedStieltjesMeasure_iff.mpr ⟨p₁.add p₂, n₁.add n₂⟩, ?_⟩
    rw [stieltjesIntegral_add ih.1 hn, ih.2,
      stieltjesIntegral_indicator_Ioc_const hW (hu (Nat.le_succ n)) (c n), Finset.sum_range_succ]

private lemma tendsto_finset_sum_atTop {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {l : ι → E}
    (hf : ∀ j ∈ s, Tendsto (f j) atTop (nhds (l j))) :
    Tendsto (fun k ↦ ∑ j ∈ s, f j k) atTop (nhds (∑ j ∈ s, l j)) := by
  classical induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Helly's second theorem on $C_0(\mathbb{R}, \mathbb{C})$. -/
theorem helly_second_theorem_c0 {H_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {B₀ : ℝ} {D : Set ℝ}
    {φ : ℝ → ℂ} (hHn : ∀ k, IsRightContBVZeroAtBot (H_seq k))
    (hB₀ : ∀ k, totalVariationReal (H_seq k) ≤ B₀) (hG : IsRightContBVZeroAtBot G)
    (hD : D.Countable)
    (hinc : ∀ x₁ ∉ D, ∀ x₂ ∉ D,
      Filter.Tendsto (fun k ↦ H_seq k x₂ - H_seq k x₁) Filter.atTop (nhds (G x₂ - G x₁)))
    (hφ_cont : Continuous φ) (hφ_bot : Filter.Tendsto φ Filter.atBot (nhds 0))
    (hφ_top : Filter.Tendsto φ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ stieltjesIntegral (H_seq k) φ) Filter.atTop
      (nhds (stieltjesIntegral G φ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let M : ℝ := max B₀ (totalVariationReal G) + 1
  have hM_pos : 0 < M := by
    linarith [totalVariationReal_nonneg G, le_max_right B₀ (totalVariationReal G)]
  let η : ℝ := ε / (4 * M); have hη_pos : 0 < η := div_pos hε (mul_pos (by norm_num) hM_pos)
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.mp
    ((tendsto_order.mp ((continuous_norm.tendsto 0).comp hφ_bot)).2 η (by simpa using hη_pos))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    ((tendsto_order.mp ((continuous_norm.tendsto 0).comp hφ_top)).2 η (by simpa using hη_pos))
  let a : ℝ := R₁ - 1; let b : ℝ := max (R₂ + 1) (a + 1)
  have hab : a < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨δ₀, hδ₀_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc
    (a := a - 1) (b := b + 1) |>.uniformContinuousOn_of_continuous hφ_cont.continuousOn) η hη_pos
  let δ := min δ₀ 1; have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (b - a) / δ)
  let N : ℕ := N₀ + 1; have hN_pos : (0 : ℝ) < N := by positivity
  let step : ℝ := (b - a) / N; have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab) hN_pos
  have h2step_lt : 2 * step < δ := by
    have hN_gt : 2 * (b - a) / δ < N := hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
    dsimp [step]; rw [mul_div_assoc', div_lt_iff₀ hN_pos]; linarith [(div_lt_iff₀ hδ_pos).mp hN_gt]
  have hstep_lt_one : step < 1 := by linarith [min_le_right δ₀ 1]
  have hex_u (i : ℕ) : ∃ y : ℝ, y ∉ D ∧ |y - (a + (i : ℝ) * step)| ≤ step / 3 := by
    let g_i := a + (i : ℝ) * step
    obtain ⟨y, hyI, hyD⟩ := (Set.Countable.dense_compl ℝ hD).inter_open_nonempty
      (Set.Ioo (g_i - step / 3) (g_i + step / 3)) isOpen_Ioo ⟨g_i, by linarith, by linarith⟩
    exact ⟨y, hyD, (abs_sub_lt_iff.mpr ⟨by linarith [hyI.2], by linarith [hyI.1]⟩).le⟩
  choose u huD hu_dist using hex_u
  have hu_step (j : ℕ) : u j < u (j + 1) ∧ u (j + 1) - u j < δ := by
    have h1 := abs_le.mp (hu_dist j); have h2 := abs_le.mp (hu_dist (j + 1)); push_cast at h2
    exact ⟨by linarith, by linarith⟩
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun j ↦ (hu_step j).1.le
  have hu0_bd := abs_le.mp (hu_dist 0); simp only [CharP.cast_eq_zero, zero_mul, add_zero] at hu0_bd
  have huN_bd := abs_le.mp (hu_dist N)
  rw [show a + (N : ℝ) * step = b by simp [step, mul_div_cancel₀ _ hN_pos.ne']] at huN_bd
  let ψ_step (x : ℝ) : ℂ :=
    ∑ j ∈ Finset.range N, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ ↦ φ (u (j + 1))) x
  have hdiff_le (x : ℝ) : ‖φ x - ψ_step x‖ ≤ η := by
    by_cases hx : x ∈ Set.Ioc (u 0) (u N)
    · have haux (m : ℕ) : u m < x ∨ ∃ j < m, x ∈ Set.Ioc (u j) (u (j + 1)) := by
        induction m with
        | zero => exact Or.inl hx.1
        | succ k ih =>
          rcases ih with hlt | ⟨j, hjk, hj⟩
          · exact if hle : x ≤ u (k + 1) then Or.inr ⟨k, Nat.lt_succ_self k, hlt, hle⟩
              else Or.inl (lt_of_not_ge hle)
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
      obtain ⟨j₀, hj₀N, hj₀⟩ := (haux N).resolve_left hx.2.not_gt
      have hstep_eq : ψ_step x = φ (u (j₀ + 1)) := by
        dsimp only [ψ_step]; rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ ?_)
          fun h ↦ absurd (Finset.mem_range.mpr hj₀N) h]
        · exact Set.indicator_of_mem hj₀ _
        · refine Set.indicator_of_notMem (fun hj ↦ ?_) _
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hj₀.1.not_ge (hj.2.trans (hu_mono (Nat.succ_le_of_lt hlt)))
          · exact hj.1.not_ge (hj₀.2.trans (hu_mono (Nat.succ_le_of_lt hgt)))
      have hdist : dist x (u (j₀ + 1)) < δ₀ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hj₀.2)]
        exact ((sub_lt_sub_left hj₀.1 _).trans (hu_step j₀).2).trans_le (min_le_left _ _)
      rw [hstep_eq, ← dist_eq_norm]
      exact (hδ x ⟨by linarith [hu0_bd.1, hx.1], by linarith [huN_bd.2, hx.2]⟩ (u (j₀ + 1))
        ⟨by linarith [hu0_bd.1, hu_mono (Nat.zero_le (j₀ + 1))],
          by linarith [huN_bd.2, hu_mono (Nat.succ_le_of_lt hj₀N)]⟩ hdist).le
    · rw [show ψ_step x = 0 from Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem
        (fun (h : x ∈ Set.Ioc _ _) ↦ hx ⟨(hu_mono (Nat.zero_le j)).trans_lt h.1,
          h.2.trans (hu_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))⟩) _, sub_zero]
      rcases not_and_or.mp hx with hxa | hbx
      · exact (hR₁ x (by linarith [not_lt.mp hxa, hu0_bd.2])).le
      · exact (hR₂ x (by linarith [not_le.mp hbx, huN_bd.1, le_max_left (R₂ + 1) (a + 1)])).le
  have hint_φ (W : ℝ → ℝ) : (signedStieltjesMeasure W).Integrable φ :=
    integrable_signedStieltjesMeasure_of_bound W hφ_cont.aestronglyMeasurable
      (η + ∑ j ∈ Finset.range N, ‖φ (u (j + 1))‖) fun x ↦ by
        have hψ_b : ‖ψ_step x‖ ≤ ∑ j ∈ Finset.range N, ‖φ (u (j + 1))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_indicator_le_norm_self _ _)
        have h1 := norm_add_le (φ x - ψ_step x) (ψ_step x); simp only [sub_add_cancel] at h1
        linarith [hdiff_le x]
  have herr {W : ℝ → ℝ} (hW : IsRightContBVZeroAtBot W) (hWM : totalVariationReal W ≤ M) :
      dist (stieltjesIntegral W φ) (stieltjesIntegral W ψ_step) ≤ η * M := by
    rw [dist_eq_norm, ← stieltjesIntegral_sub (hint_φ W)
      (stieltjesIntegral_sum_indicator_Ioc hW N hu_mono fun j ↦ φ (u (j + 1))).1]
    exact (norm_stieltjesIntegral_le_mul_totalVariationReal hW hdiff_le).trans
      (mul_le_mul_of_nonneg_left hWM hη_pos.le)
  have hst {W : ℝ → ℝ} (hW : IsRightContBVZeroAtBot W) : stieltjesIntegral W ψ_step =
      ∑ j ∈ Finset.range N, ((W (u (j + 1)) - W (u j) : ℝ) : ℂ) * φ (u (j + 1)) :=
    (stieltjesIntegral_sum_indicator_Ioc hW N hu_mono fun j ↦ φ (u (j + 1))).2
  have hlim_step : Tendsto (fun k ↦ stieltjesIntegral (H_seq k) ψ_step) atTop
      (nhds (stieltjesIntegral G ψ_step)) := by
    simp only [fun k ↦ hst (hHn k), hst hG]
    exact tendsto_finset_sum_atTop (Finset.range N) fun j _ ↦
      ((Complex.continuous_ofReal.tendsto _).comp
        (hinc (u j) (huD j) (u (j + 1)) (huD (j + 1)))).mul_const _
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim_step (η * M) (mul_pos hη_pos hM_pos)
  refine ⟨K, fun k hk ↦ ?_⟩
  have he₁ := herr (hHn k) ((hB₀ k).trans ((le_max_left _ _).trans (by linarith)))
  have he₂ := dist_comm (stieltjesIntegral G ψ_step) (stieltjesIntegral G φ) ▸
    herr hG ((le_max_right _ _).trans (by linarith))
  have htri := dist_triangle4 (stieltjesIntegral (H_seq k) φ) (stieltjesIntegral (H_seq k) ψ_step)
    (stieltjesIntegral G ψ_step) (stieltjesIntegral G φ)
  have h4 : 3 * (η * M) = 3 / 4 * ε := by dsimp [η]; field_simp [hM_pos.ne']
  linarith [hK k hk]

end Helly

/-! ### Pointwise convergence of Fourier–Stieltjes transforms -/

section FourierStieltjesConvergence

private lemma fourier_test_continuous_c0 {ρ : ℝ → ℂ} (hρ : Integrable ρ volume) :
    Continuous (fun x : ℝ ↦ ∫ t : ℝ, Complex.exp (↑t * ↑x * Complex.I) * ρ t) ∧
      Tendsto (fun x : ℝ ↦ ∫ t : ℝ, Complex.exp (↑t * ↑x * Complex.I) * ρ t) atBot (nhds 0) ∧
      Tendsto (fun x : ℝ ↦ ∫ t : ℝ, Complex.exp (↑t * ↑x * Complex.I) * ρ t) atTop (nhds 0) := by
  refine ⟨continuous_of_dominated
    (fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hρ.aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun t ↦ by
      rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    hρ.norm (Eventually.of_forall fun _ ↦ by fun_prop), ?_⟩
  have hrl := Real.tendsto_integral_exp_smul_cocompact ρ
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have heq : (fun x : ℝ ↦ ∫ t : ℝ, Complex.exp (↑t * ↑x * Complex.I) * ρ t) =
      (fun w : ℝ ↦ ∫ v : ℝ, (Real.fourierChar (-(v * w))) • ρ v) ∘
        fun x : ℝ ↦ -x / (2 * Real.pi) := funext fun x ↦
    integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [Circle.smul_def, Real.fourierChar_apply]
      congr 2; push_cast; field_simp [hpi_pos.ne'])
  have hw_cc {l : Filter ℝ} (hl : Tendsto (fun x : ℝ ↦ |x| / (2 * Real.pi)) l atTop) :
      Tendsto (fun x : ℝ ↦ -x / (2 * Real.pi)) l (cocompact ℝ) := by
    rw [← comap_dist_left_atTop_eq_cocompact (0 : ℝ), tendsto_comap_iff]
    simpa [Function.comp_def, Real.dist_eq, abs_div, abs_of_pos hpi_pos] using hl
  rw [heq]
  exact ⟨hrl.comp (hw_cc (tendsto_abs_atBot_atTop.atTop_div_const hpi_pos)),
    hrl.comp (hw_cc (tendsto_abs_atTop_atTop.atTop_div_const hpi_pos))⟩

private lemma integral_fourierStieltjes_mul_eq (W : ℝ → ℝ) {ρ : ℝ → ℂ}
    (hρ : Integrable ρ volume) :
    ∫ t : ℝ, fourierStieltjes W t * ρ t =
      stieltjesIntegral W (fun x : ℝ ↦ ∫ t : ℝ, Complex.exp (↑t * ↑x * Complex.I) * ρ t) := by
  let Φ (t x : ℝ) : ℂ := Complex.exp (↑t * ↑x * Complex.I) * ρ t
  have hprod (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Integrable (Function.uncurry Φ) (volume.prod μ) := by
    have hdom := hρ.mul_prod (integrable_const (1 : ℂ) (μ := μ))
    have hexp : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (↑p.1 * ↑p.2 * Complex.I)) := by fun_prop
    refine hdom.mono (hexp.aestronglyMeasurable.mul
      (hdom.aestronglyMeasurable.congr (Eventually.of_forall fun p ↦ mul_one (ρ p.1))))
      (Eventually.of_forall fun p ↦ by
        dsimp [Function.uncurry, Φ]; rw [norm_mul, norm_mul, norm_one, mul_one,
          ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [← integral_stieltjesIntegral_swap volume W (hprod _) (hprod _)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
  rw [show (fun x : ℝ ↦ Φ t x) = fun x : ℝ ↦ ρ t * Complex.exp (↑t * ↑x * Complex.I) from
    funext fun _ ↦ mul_comm _ _, stieltjesIntegral_const_mul, fourierStieltjes_def, mul_comm]

private lemma ae_eq_fourierStieltjes_of_helly_limit {H_seq : ℕ → ℝ → ℝ} {H : ℝ → ℝ} {g : ℝ → ℂ}
    {B₀ : ℝ} {D : Set ℝ} (hHn : ∀ k, IsRightContBVZeroAtBot (H_seq k))
    (hB₀ : ∀ k, totalVariationReal (H_seq k) ≤ B₀) (hH : IsRightContBVZeroAtBot H)
    (hD : D.Countable)
    (hinc : ∀ x₁ ∉ D, ∀ x₂ ∉ D,
      Tendsto (fun k ↦ H_seq k x₂ - H_seq k x₁) atTop (nhds (H x₂ - H x₁)))
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ᵐ t ∂volume, ‖g t‖ ≤ B₀)
    (hae : ∀ᵐ t ∂volume, Tendsto (fun k ↦ fourierStieltjes (H_seq k) t) atTop (nhds (g t))) :
    ∀ᵐ t ∂volume, g t = fourierStieltjes H t := by
  have hL1 {ρ : ℝ → ℂ} (hρ : Integrable ρ volume) :
      ∫ t : ℝ, g t * ρ t = ∫ t : ℝ, fourierStieltjes H t * ρ t := by
    obtain ⟨hφ_cont, hφ_bot, hφ_top⟩ := fourier_test_continuous_c0 hρ
    have hdct := tendsto_integral_of_dominated_convergence
      (F := fun k t ↦ fourierStieltjes (H_seq k) t * ρ t) (fun t ↦ B₀ * ‖ρ t‖)
      (fun k ↦ (continuous_fourierStieltjes (H_seq k)).aestronglyMeasurable.mul
        hρ.aestronglyMeasurable) (hρ.norm.const_mul B₀)
      (fun k ↦ Eventually.of_forall fun t ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right
          ((norm_fourierStieltjes_le_totalVariationReal (hHn k) t).trans (hB₀ k)) (norm_nonneg _))
      (hae.mono fun _ ht ↦ ht.mul tendsto_const_nhds)
    simp only [fun k ↦ integral_fourierStieltjes_mul_eq (H_seq k) hρ] at hdct
    exact tendsto_nhds_unique hdct (integral_fourierStieltjes_mul_eq H hρ ▸
      helly_second_theorem_c0 hHn hB₀ hH hD hinc hφ_cont hφ_bot hφ_top)
  have hfin {s : Set ℝ} (hμs : volume s < ∞) : IsFiniteMeasure (volume.restrict s) :=
    ⟨by simpa using hμs⟩
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := volume)
    (fun s _ hμs ↦ let _ := hfin hμs; Integrable.of_bound hg_meas.restrict B₀
      (ae_restrict_of_ae hg_bdd))
    (fun s _ hμs ↦ let _ := hfin hμs; Integrable.of_bound
      (continuous_fourierStieltjes H).aestronglyMeasurable.restrict (totalVariationReal H)
      (Eventually.of_forall fun t ↦ norm_fourierStieltjes_le_totalVariationReal hH t))
    fun s hs hμs ↦ ?_
  let _ := hfin hμs
  have heq := hL1 ((integrable_indicator_iff hs).mpr (integrable_const (1 : ℂ)))
  have hmul_ind (f : ℝ → ℂ) : (fun t ↦ f t * s.indicator (fun _ ↦ (1 : ℂ)) t) = s.indicator f :=
    funext fun t ↦ by by_cases ht : t ∈ s <;> simp [ht]
  rwa [hmul_ind, hmul_ind, integral_indicator hs, integral_indicator hs] at heq

private lemma dense_of_ae_volume {P : ℝ → Prop} (hae : ∀ᵐ t ∂volume, P t) : Dense {t : ℝ | P t} :=
  dense_iff_inter_open.mpr fun U hU hne ↦ by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hU.measure_ne_zero volume hne (measure_mono_null (t := {t | P t}ᶜ)
      (fun x hxU hxP ↦ Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxU, hxP⟩) (ae_iff.mp hae))

private lemma isCoboundedUnder_of_nonneg {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) :
    IsCoboundedUnder (· ≤ ·) atTop u :=
  ⟨0, fun _ ha ↦ let ⟨n, hn⟩ := (eventually_map.mp ha).exists; (h0 n).trans hn⟩

private lemma nonneg_limsup_of_nonneg {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) : 0 ≤ limsup u atTop :=
  le_limsup_of_le hbdd fun _ ha ↦ let ⟨n, hn⟩ := ha.exists; (h0 n).trans hn

private lemma exists_forall_le_of_isBoundedUnder {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) : ∃ B₀ : ℝ, ∀ n, u n ≤ B₀ := by
  obtain ⟨C, hC⟩ := hbdd; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_map.mp hC)
  exact ⟨max C (∑ i ∈ Finset.range N₀, u i), fun n ↦ if hn : N₀ ≤ n then
    (hN₀ n hn).trans (le_max_left _ _) else (Finset.single_le_sum (fun i _ ↦ h0 i)
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))).trans (le_max_right _ _)⟩

/-- Pointwise a.e. convergence of Fourier–Stieltjes transforms. -/
theorem exists_bv_of_ae_tendsto_fourierStieltjes {G_seq : ℕ → ℝ → ℝ} {g : ℝ → ℂ} {B : ℝ}
    (hGn : ∀ n, IsRightContBVZeroAtBot (G_seq n))
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)))
    (hB : Filter.limsup (fun n ↦ totalVariationReal (G_seq n)) Filter.atTop ≤ B)
    (hae : ∀ᵐ t ∂MeasureTheory.volume,
      Filter.Tendsto (fun n ↦ fourierStieltjes (G_seq n) t) Filter.atTop (nhds (g t))) :
    ∃ G : ℝ → ℝ, IsRightContBVZeroAtBot G ∧ totalVariationReal G ≤ B ∧
      (∀ᵐ t ∂MeasureTheory.volume, g t = fourierStieltjes G t) ∧
      (∀ t : ℝ, ContinuousAt g t → g t = fourierStieltjes G t) ∧
      (∀ H : ℝ → ℝ, IsRightContBVZeroAtBot H →
        (∀ᵐ t ∂MeasureTheory.volume, g t = fourierStieltjes H t) → H = G) ∧
      ConvergesBasically G_seq G ∧
      (Filter.Tendsto (fun n ↦ fourierStieltjes (G_seq n) 0) Filter.atTop (nhds (g 0)) →
        ContinuousAt g 0 →
        Filter.Tendsto (fun n ↦ limAtTop (G_seq n)) Filter.atTop (nhds (limAtTop G))) := by
  obtain ⟨B₀, hB₀⟩ :=
    exists_forall_le_of_isBoundedUnder (fun n ↦ totalVariationReal_nonneg (G_seq n)) hbdd
  have hg_meas : AEStronglyMeasurable g volume := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (continuous_fourierStieltjes (G_seq n)).aestronglyMeasurable) hae
  have hg_bdd : ∀ᵐ t ∂volume, ‖g t‖ ≤ B₀ := hae.mono fun t ht ↦
    le_of_tendsto ((continuous_norm.tendsto _).comp ht) (Eventually.of_forall fun n ↦
      (norm_fourierStieltjes_le_totalVariationReal (hGn n) t).trans (hB₀ n))
  obtain ⟨ψ, G_star, G, D, hψ, _, hG_lim, hG_def, hG, _, hD, _, hinc⟩ := helly_first_theorem hGn hB₀
  have hG_tv : totalVariationReal G ≤ B := le_of_forall_pos_le_add fun ε hε ↦ by
    have hBε : 0 ≤ B + ε := add_nonneg
      ((nonneg_limsup_of_nonneg (fun n ↦ totalVariationReal_nonneg _) hbdd).trans hB) hε.le
    have hev : ∀ᶠ k in atTop, eVariationOn (G_seq (ψ k)) Set.univ ≤ ENNReal.ofReal (B + ε) :=
      (hψ.tendsto_atTop.eventually (eventually_lt_of_limsup_lt (lt_add_of_le_of_pos hB hε)
        hbdd)).mono fun k hk ↦ by
        rw [← ENNReal.ofReal_toReal (hGn (ψ k)).1, ← totalVariationReal_def]
        exact ENNReal.ofReal_le_ofReal hk.le
    exact totalVariationReal_le_of_eVariationOn_le hBε (funext hG_def ▸
      (eVariationOn_rightLim_sub_const_le G_star _).trans
        ((TauCeti.eVariationOn_le_liminf_of_eventually_le hev fun x _ ↦ hG_lim x).trans_eq
          (liminf_const _)))
  have hae_G : ∀ᵐ t ∂volume, g t = fourierStieltjes G t :=
    ae_eq_fourierStieltjes_of_helly_limit (fun k ↦ hGn (ψ k)) (fun k ↦ hB₀ (ψ k)) hG hD hinc
      hg_meas hg_bdd (hae.mono fun _ ht ↦ ht.comp hψ.tendsto_atTop)
  have hcont_eq {f₁ f₂ : ℝ → ℂ} (h_ae : ∀ᵐ t ∂volume, f₁ t = f₂ t) {t₀ : ℝ}
      (hc₁ : ContinuousAt f₁ t₀) (hc₂ : ContinuousAt f₂ t₀) : f₁ t₀ = f₂ t₀ := by
    let S : Set ℝ := {t : ℝ | f₁ t = f₂ t}
    have _ : (nhdsWithin t₀ S).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (dense_of_ae_volume h_ae t₀)
    exact tendsto_nhds_unique (hc₁.continuousWithinAt.congr'
      (eventually_nhdsWithin_of_forall (s := S) fun _ ht ↦ ht)) hc₂.continuousWithinAt
  have huniq (H : ℝ → ℝ) (hH : IsRightContBVZeroAtBot H)
      (h_ae : ∀ᵐ t ∂volume, g t = fourierStieltjes H t) : H = G :=
    hH.eq_of_fourierStieltjes_eq hG fun t ↦ hcont_eq
      ((h_ae.and hae_G).mono fun _ ⟨hs₁, hs₂⟩ ↦ hs₁.symm.trans hs₂)
      (continuous_fourierStieltjes H).continuousAt (continuous_fourierStieltjes G).continuousAt
  have hbasic : ConvergesBasically G_seq G := by
    rw [convergesBasically_def]; refine ⟨hGn, hG, fun φ hφ ↦ ?_⟩
    obtain ⟨ψ', _, H, D', hψ', _, _, _, hH, _, hD', _, hinc'⟩ :=
      helly_first_theorem (fun k ↦ hGn (φ k)) (fun k ↦ hB₀ (φ k))
    have hae_H := ae_eq_fourierStieltjes_of_helly_limit (fun k ↦ hGn (φ (ψ' k)))
      (fun k ↦ hB₀ (φ (ψ' k))) hH hD' hinc' hg_meas hg_bdd
      (hae.mono fun _ ht ↦ ht.comp (hφ.comp hψ').tendsto_atTop)
    exact ⟨ψ', hψ', D', hD', huniq H hH hae_H ▸ hinc'⟩
  refine ⟨G, hG, hG_tv, hae_G,
    fun t hct ↦ hcont_eq hae_G hct (continuous_fourierStieltjes G).continuousAt, huniq, hbasic,
    fun h0 hct0 ↦ ?_⟩
  have hg0 : g 0 = (limAtTop G : ℂ) :=
    (hcont_eq hae_G hct0 (continuous_fourierStieltjes G).continuousAt).trans
      (fourierStieltjes_zero hG)
  rw [hg0] at h0; simp only [fun n ↦ fourierStieltjes_zero (hGn n)] at h0
  simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp h0

end FourierStieltjesConvergence

/-! ### Banach–Steinhaus variation bound and basic convergence from weak convergence -/

section WeakToBasic

private noncomputable def stieltjesBcfCLM (H : ℝ → ℝ) (hH : IsRightContBVZeroAtBot H) :
    (ℝ →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ stieltjesIntegralReal H f
      map_add' := fun f₁ f₂ ↦ stieltjesIntegralReal_add
        (integrable_signedStieltjesMeasure_of_continuous_bounded H f₁.continuous f₁.isBounded_range)
        (integrable_signedStieltjesMeasure_of_continuous_bounded H f₂.continuous f₂.isBounded_range)
      map_smul' := fun c f ↦ by simp [Pi.smul_def, stieltjesIntegralReal_const_mul] }
    (totalVariationReal H) fun f ↦ by
      change ‖stieltjesIntegralReal H f‖ ≤ totalVariationReal H * ‖f‖
      rw [← Complex.norm_real, ← stieltjesIntegral_ofReal, mul_comm (totalVariationReal H)]
      exact norm_stieltjesIntegral_le_mul_totalVariationReal hH fun x ↦ by
        rw [Complex.norm_real]; exact BoundedContinuousFunction.norm_coe_le_norm f x

private lemma clampedRamp_tendsto (a x : ℝ) :
    Tendsto (fun k : ℕ ↦ max (0 : ℝ) (min 1 (((k : ℝ) + 1) * (x - a)))) atTop
      (nhds ((Set.Ioi a).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  by_cases hax : a < x
  · rw [Set.indicator_of_mem hax]; obtain ⟨K, hK⟩ := exists_nat_gt (1 / (x - a))
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
    have hge1 : 1 ≤ ((k : ℝ) + 1) * (x - a) := ((div_lt_iff₀ (sub_pos.mpr hax)).mp
      (hK.trans (by exact_mod_cast Nat.lt_succ_of_le hk))).le
    simp [min_eq_left hge1]
  · rw [indicator_of_notMem hax]; refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
    have hle0 : ((k : ℝ) + 1) * (x - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (not_lt.mp hax))
    simp [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

private lemma totalVariationReal_le_norm_stieltjesBcfCLM {H : ℝ → ℝ}
    (hH : IsRightContBVZeroAtBot H) : totalVariationReal H ≤ ‖stieltjesBcfCLM H hH‖ := by
  refine totalVariationReal_le_of_forall_sum_le (ContinuousLinearMap.opNorm_nonneg _)
    fun N _ u hu ↦ ?_
  let s (i : ℕ) : ℝ := if 0 ≤ H (u (i + 1)) - H (u i) then 1 else -1
  let ramp (a : ℝ) (k : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (((k : ℝ) + 1) * (x - a)))
  have hramp_anti {a b : ℝ} (hab : a ≤ b) (k : ℕ) (x : ℝ) : ramp b k x ≤ ramp a k x :=
    max_le_max le_rfl (min_le_min le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hab x) (by positivity)))
  let g_fn (k : ℕ) (x : ℝ) : ℝ :=
    ∑ i ∈ Finset.range N, s i * (ramp (u i) k x - ramp (u (i + 1)) k x)
  have hg_cont (k : ℕ) : Continuous (g_fn k) := by dsimp only [g_fn, ramp]; fun_prop
  have hg_bdd (k : ℕ) (x : ℝ) : ‖g_fn k x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    calc |g_fn k x|
        ≤ ∑ i ∈ Finset.range N, (ramp (u i) k x - ramp (u (i + 1)) k x) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            have hs_abs : |s i| = 1 := by dsimp only [s]; split_ifs <;> norm_num
            rw [abs_mul, hs_abs, one_mul,
              abs_of_nonneg (sub_nonneg.mpr (hramp_anti (hu (Nat.le_succ i)) k x))])
      _ = ramp (u 0) k x - ramp (u N) k x := Finset.sum_range_sub' (fun i ↦ ramp (u i) k x) N
      _ ≤ 1 := by linarith [max_le zero_le_one (min_le_left 1 (((k : ℝ) + 1) * (x - u 0))),
          le_max_left (0 : ℝ) (min 1 (((k : ℝ) + 1) * (x - u N)))]
  let f_bcf (k : ℕ) : ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (g_fn k) (hg_cont k) 1 (hg_bdd k)
  have hf_le (k : ℕ) : stieltjesBcfCLM H hH (f_bcf k) ≤ ‖stieltjesBcfCLM H hH‖ :=
    (le_abs_self _).trans (((stieltjesBcfCLM H hH).le_opNorm (f_bcf k)).trans
      (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _)
        ((BoundedContinuousFunction.norm_le zero_le_one).mpr (hg_bdd k))))
  let g_lim (x : ℝ) : ℝ :=
    ∑ i ∈ Finset.range N, s i * (Set.Ioc (u i) (u (i + 1))).indicator (fun _ ↦ (1 : ℝ)) x
  have hg_ptwise (x : ℝ) : Tendsto (fun k ↦ g_fn k x) atTop (nhds (g_lim x)) :=
    tendsto_finset_sum_atTop (Finset.range N) fun i _ ↦ by
      have hdiff_ind : (Set.Ioi (u i)).indicator (fun _ ↦ (1 : ℝ)) x -
          (Set.Ioi (u (i + 1))).indicator (fun _ ↦ (1 : ℝ)) x =
          (Set.Ioc (u i) (u (i + 1))).indicator (fun _ ↦ (1 : ℝ)) x := by
        by_cases ha : u i < x
        · by_cases hb : u (i + 1) < x <;> simp [Set.mem_Ioc, ha, hb, le_of_not_gt]
        · simp [Set.mem_Ioc, ha, not_lt_of_ge ((not_lt.mp ha).trans (hu (Nat.le_succ i)))]
      simpa only [hdiff_ind] using
        ((clampedRamp_tendsto (u i) x).sub (clampedRamp_tendsto (u (i + 1)) x)).const_mul (s i)
  have hint_mu (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Tendsto (fun k ↦ ∫ x, g_fn k x ∂μ) atTop (nhds (∫ x, g_lim x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hg_cont k).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun k ↦ Eventually.of_forall (hg_bdd k)) (Eventually.of_forall hg_ptwise)
  have hlim_eval : Tendsto (fun k ↦ stieltjesBcfCLM H hH (f_bcf k)) atTop
      (nhds (stieltjesIntegralReal H g_lim)) := by
    change Tendsto (fun k ↦ stieltjesIntegralReal H (g_fn k)) atTop (nhds _)
    simp only [stieltjesIntegralReal_def]; exact (hint_mu _).sub (hint_mu _)
  have hg_lim_eval : stieltjesIntegralReal H g_lim =
      ∑ i ∈ Finset.range N, |H (u (i + 1)) - H (u i)| :=
    Complex.ofReal_inj.mp (by
      rw [← stieltjesIntegral_ofReal, show (fun x : ℝ ↦ (g_lim x : ℂ)) = fun x ↦
          ∑ i ∈ Finset.range N, (Set.Ioc (u i) (u (i + 1))).indicator (fun _ ↦ (s i : ℂ)) x from
        funext fun x ↦ by
          dsimp only [g_lim]; push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hx : x ∈ Set.Ioc (u i) (u (i + 1)) <;> simp [hx],
        (stieltjesIntegral_sum_indicator_Ioc hH N hu fun i ↦ (s i : ℂ)).2, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_mul]; congr 1; dsimp only [s]; split_ifs with hpos
      · rw [mul_one, abs_of_nonneg hpos]
      · rw [mul_neg_one, abs_of_neg (not_le.mp hpos)])
  exact le_of_tendsto (hg_lim_eval ▸ hlim_eval) (Eventually.of_forall hf_le)

/-- Weak convergence in `IsRightContBVZeroAtBot` implies uniform boundedness of total variations. -/
theorem WeaklyConvergesBV.isBoundedUnder_totalVariationReal {G_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hw : WeaklyConvergesBV G_seq G) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)) := by
  rcases weaklyConvergesBV_iff_bcf.mp hw with ⟨hGn, _, hbcf⟩
  let L (n : ℕ) : (ℝ →ᵇ ℝ) →L[ℝ] ℝ := stieltjesBcfCLM (G_seq n) (hGn n)
  obtain ⟨C', hC'⟩ := banach_steinhaus fun f : ℝ →ᵇ ℝ ↦ by
    have hlim : Tendsto (fun n ↦ ‖L n f‖) atTop (nhds ‖stieltjesIntegralReal G f‖) :=
      (continuous_norm.tendsto _).comp (hbcf f)
    exact exists_forall_le_of_isBoundedUnder (fun _ ↦ norm_nonneg _) hlim.isBoundedUnder_le
  exact isBoundedUnder_of ⟨C', fun n ↦
    (totalVariationReal_le_norm_stieltjesBcfCLM (hGn n)).trans (hC' n)⟩

/-- Weak convergence in `IsRightContBVZeroAtBot` implies basic convergence. -/
theorem WeaklyConvergesBV.convergesBasically {G_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hw : WeaklyConvergesBV G_seq G) : ConvergesBasically G_seq G := by
  rcases (weaklyConvergesBV_def G_seq G).mp hw with ⟨hGn, hG, _⟩
  obtain ⟨G', _, _, _, _, huniq, hbasic, _⟩ :=
    exists_bv_of_ae_tendsto_fourierStieltjes hGn hw.isBoundedUnder_totalVariationReal le_rfl
      (Eventually.of_forall hw.tendsto_fourierStieltjes)
  exact huniq G hG (Eventually.of_forall fun _ ↦ rfl) ▸ hbasic

end WeakToBasic

/-! ### Monotone decomposition criteria -/

section MonotoneDecompCriteria

/-- Total-variation bound from negative-part `+∞` limits and convergence of `fourierStieltjes` at
`0`. -/
theorem proposition_fourierStieltjes_zero {G_seq G_pos G_neg : ℕ → ℝ → ℝ} {M c : ℝ}
    (hdecomp : ∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n))
    (hbdd_neg : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_neg n)))
    (hM : Filter.limsup (fun n ↦ limAtTop (G_neg n)) Filter.atTop ≤ M)
    (h0 : Filter.Tendsto (fun n ↦ fourierStieltjes (G_seq n) 0) Filter.atTop (nhds (c : ℂ))) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ Filter.limsup (fun n ↦ totalVariationReal (G_seq n)) Filter.atTop = B ∧
        B ≤ c + 2 * M := by
  have hGn (n : ℕ) : IsRightContBVZeroAtBot (G_seq n) :=
    funext (hdecomp n).eq_sub ▸ (hdecomp n).bv_pos.sub (hdecomp n).bv_neg
  have hlim_top : Tendsto (fun n ↦ limAtTop (G_seq n)) atTop (nhds c) := by
    simpa only [Function.comp_def, fun n ↦ fourierStieltjes_zero (hGn n), Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (c : ℂ)).comp h0
  have hbdd_tv : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ totalVariationReal (G_seq n)) := by
    obtain ⟨C_neg, hC_neg⟩ := hbdd_neg
    refine ⟨c + 1 + 2 * C_neg, Filter.eventually_map.mpr ?_⟩
    filter_upwards [(tendsto_order.mp hlim_top).2 (c + 1) (by linarith),
      Filter.eventually_map.mp hC_neg] with n hn₁ hn₂
    linarith [(hdecomp n).totalVariationReal_le]
  let B := Filter.limsup (fun n ↦ totalVariationReal (G_seq n)) Filter.atTop
  have hB_le : B ≤ c + 2 * M := le_of_forall_pos_le_add fun ε hε ↦ by
    refine limsup_le_of_le (isCoboundedUnder_of_nonneg fun n ↦ totalVariationReal_nonneg _) ?_
    filter_upwards [(tendsto_order.mp hlim_top).2 (c + ε / 2) (by linarith),
      eventually_lt_of_limsup_lt
        (lt_add_of_le_of_pos hM (show 0 < ε / 4 by positivity)) hbdd_neg] with n hn₁ hn₂
    linarith [(hdecomp n).totalVariationReal_le]
  exact ⟨hbdd_tv, B, nonneg_limsup_of_nonneg (fun n ↦ totalVariationReal_nonneg _) hbdd_tv,
    rfl, hB_le⟩

/-- Pointwise a.e. convergence of Fourier–Stieltjes transforms including `t = 0` under bounded
negative-part `+∞` limits. -/
theorem exists_bv_of_ae_tendsto_fourierStieltjes_of_neg_bdd
    {G_seq G_pos G_neg : ℕ → ℝ → ℝ} {g : ℝ → ℂ} {M : ℝ}
    (hdecomp : ∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n))
    (hbdd_neg : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_neg n)))
    (hM : Filter.limsup (fun n ↦ limAtTop (G_neg n)) Filter.atTop ≤ M)
    (hae : ∀ᵐ t ∂MeasureTheory.volume,
      Filter.Tendsto (fun n ↦ fourierStieltjes (G_seq n) t) Filter.atTop (nhds (g t)))
    (h0 : Filter.Tendsto (fun n ↦ fourierStieltjes (G_seq n) 0) Filter.atTop (nhds (g 0))) :
    (g 0).im = 0 ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)) ∧
      Filter.limsup (fun n ↦ totalVariationReal (G_seq n)) Filter.atTop ≤ (g 0).re + 2 * M ∧
      ∃ G : ℝ → ℝ, IsRightContBVZeroAtBot G ∧
        totalVariationReal G ≤
          Filter.limsup (fun n ↦ totalVariationReal (G_seq n)) Filter.atTop ∧
        (∀ᵐ t ∂MeasureTheory.volume, g t = fourierStieltjes G t) ∧
        (∀ t : ℝ, ContinuousAt g t → g t = fourierStieltjes G t) ∧
        (∀ H : ℝ → ℝ, IsRightContBVZeroAtBot H →
          (∀ᵐ t ∂MeasureTheory.volume, g t = fourierStieltjes H t) → H = G) ∧
        ConvergesBasically G_seq G ∧
        (ContinuousAt g 0 →
          Filter.Tendsto (fun n ↦ limAtTop (G_seq n)) Filter.atTop (nhds (limAtTop G))) := by
  have hGn (n : ℕ) : IsRightContBVZeroAtBot (G_seq n) :=
    funext (hdecomp n).eq_sub ▸ (hdecomp n).bv_pos.sub (hdecomp n).bv_neg
  have him0 : (g 0).im = 0 := tendsto_nhds_unique (by
    simpa only [Function.comp_def, fun n ↦ fourierStieltjes_zero (hGn n), Complex.ofReal_im] using
      (Complex.continuous_im.tendsto (g 0)).comp h0) tendsto_const_nhds
  obtain ⟨hbdd_tv, B, _, hB_eq, hB_le⟩ := proposition_fourierStieltjes_zero hdecomp hbdd_neg hM
    ((Complex.ext rfl (by simp [him0]) : g 0 = ((g 0).re : ℂ)) ▸ h0)
  obtain ⟨G, hG, htv, hae_G, hcont_G, huniq, hbasic, hlim_top⟩ :=
    exists_bv_of_ae_tendsto_fourierStieltjes hGn hbdd_tv le_rfl hae
  exact ⟨him0, hbdd_tv, hB_eq ▸ hB_le, G, hG, htv, hae_G, hcont_G, huniq, hbasic,
    fun hct0 ↦ hlim_top h0 hct0⟩

end MonotoneDecompCriteria

end Papers.arxiv_2204_13667
