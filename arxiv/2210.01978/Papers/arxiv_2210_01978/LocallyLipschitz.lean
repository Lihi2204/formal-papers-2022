module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinzhuang Yi, Shumon Koga, Bogdan Gavrea,
   Nikolay Atanasov, "Control Synthesis for Stability and Safety by Differential Complementarity
   Problem", arXiv:2210.01978 (v3), https://arxiv.org/abs/2210.01978, DOI:
   https://doi.org/10.1109/LCSYS.2022.3228726. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local Lipschitz Continuity Calculus

Closure properties for `VariationalAnalysis.LocallyLipschitzAt` (subtraction, scalar/ring
multiplication, reciprocals and quotients away from zero, positive part `max · 0`, composition with
`LocallyLipschitzOn`, inner products, continuous linear map evaluation, Hilbert adjoints, and
`Fin 2 → ℝ` coordinates) used to prove local Lipschitz regularity of the triangular DCP and
CLF-CBF-DCP control laws in `arXiv:2210.01978v3`.

## Main declarations

* `Papers.arxiv_2210_01978.locallyLipschitzAt_of_locallyLipschitzOn_open`,
  `Papers.arxiv_2210_01978.locallyLipschitzOn_open_iff`,
  `Papers.arxiv_2210_01978.locallyLipschitzAt_exists_open_nhds`:
  bridge between `VariationalAnalysis.LocallyLipschitzAt` and `LocallyLipschitzOn` on open sets.
* `Papers.arxiv_2210_01978.locallyLipschitzAt_sub`, `locallyLipschitzAt_smul`,
  `locallyLipschitzAt_mul`, `locallyLipschitzAt_inv_real`, `locallyLipschitzAt_div_real`,
  `locallyLipschitzAt_max_zero`, `locallyLipschitzAt_comp_locallyLipschitzOn`,
  `locallyLipschitzAt_inner_real`, `locallyLipschitzAt_clm_apply`, `locallyLipschitzAt_adjoint`,
  `locallyLipschitzAt_prodMk`, `locallyLipschitzAt_fin_two_iff`:
  closure rules for pointwise local Lipschitz continuity on pseudo-metric and Hilbert spaces.

## Source correspondence

* `tex/DCP_intro.tex` (`arXiv:2210.01978v3`, proof of
  `\label{prop: DCP_uniqueness}`): closure of local Lipschitz continuity under reciprocals,
  positive part `max · 0`, sums, products, and compositions.
* `tex/DCP_control.tex` (`arXiv:2210.01978v3`,
  `\label{assumption: lipschitz}` and `\label{trem: sol_DCP-BQ}`): propagation of local Lipschitz
  regularity from system data to Lie derivatives and closed-form control laws.

## Formalization notes

None.
-/

public section

open Filter Metric Set Topology VariationalAnalysis
open scoped NNReal

namespace Papers.arxiv_2210_01978

/-! ### Open-Set Bridge and Basic Combinators -/

section Basic

variable {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace γ]

/-- A `LocallyLipschitzOn` map on an open set `U` is `LocallyLipschitzAt` every `x₀ ∈ U`. -/
theorem locallyLipschitzAt_of_locallyLipschitzOn_open {f : α → β} {U : Set α} (hU : IsOpen U)
    (hf : LocallyLipschitzOn U f) {x₀ : α} (hx₀ : x₀ ∈ U) :
    LocallyLipschitzAt f x₀ := by
  obtain ⟨K, t, ht, hKt⟩ := hf hx₀
  rw [hU.nhdsWithin_eq hx₀] at ht
  exact locallyLipschitzAt_iff.mpr ⟨K, t, ht, hKt⟩

/-- On an open set `U`, `LocallyLipschitzOn U f` is equivalent to
`∀ x ∈ U, LocallyLipschitzAt f x`. -/
theorem locallyLipschitzOn_open_iff {f : α → β} {U : Set α} (hU : IsOpen U) :
    LocallyLipschitzOn U f ↔ ∀ x ∈ U, LocallyLipschitzAt f x := by
  constructor
  · intro hf x hx
    exact locallyLipschitzAt_of_locallyLipschitzOn_open hU hf hx
  · intro hf x hx
    obtain ⟨K, t, ht, hKt⟩ := locallyLipschitzAt_iff.mp (hf x hx)
    exact ⟨K, t, by rwa [hU.nhdsWithin_eq hx], hKt⟩

/-- A `LocallyLipschitzAt` map is `LocallyLipschitzOn` some open neighborhood of `x₀`. -/
theorem locallyLipschitzAt_exists_open_nhds {f : α → β} {x₀ : α}
    (hf : LocallyLipschitzAt f x₀) :
    ∃ V : Set α, IsOpen V ∧ x₀ ∈ V ∧ LocallyLipschitzOn V f := by
  obtain ⟨K, s, hs, hKs⟩ := locallyLipschitzAt_iff.mp hf
  obtain ⟨V, hVs, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hs
  refine ⟨V, hVopen, hxV, (locallyLipschitzOn_open_iff hVopen).mpr fun x hx ↦ ?_⟩
  exact locallyLipschitzAt_iff.mpr ⟨K, V, hVopen.mem_nhds hx, hKs.mono hVs⟩

/-- Product pairing preserves `LocallyLipschitzAt`. -/
theorem locallyLipschitzAt_prodMk {f : α → β} {g : α → γ} {x₀ : α}
    (hf : LocallyLipschitzAt f x₀) (hg : LocallyLipschitzAt g x₀) :
    LocallyLipschitzAt (fun x ↦ (f x, g x)) x₀ := by
  obtain ⟨Kf, s, hs, hKf⟩ := locallyLipschitzAt_iff.mp hf
  obtain ⟨Kg, t, ht, hKg⟩ := locallyLipschitzAt_iff.mp hg
  exact locallyLipschitzAt_iff.mpr ⟨max Kf Kg, s ∩ t, inter_mem hs ht,
    (hKf.mono inter_subset_left).prodMk (hKg.mono inter_subset_right)⟩

/-- Composition with a `LocallyLipschitzOn` outer map on an arbitrary set `t`, when `f` maps a
neighborhood of `x₀` into `t`. -/
theorem locallyLipschitzAt_comp_locallyLipschitzOn {g : β → γ} {f : α → β} {t : Set β} {x₀ : α}
    (hg : LocallyLipschitzOn t g) (hf : LocallyLipschitzAt f x₀)
    (hmem : f x₀ ∈ t) (hmaps : ∀ᶠ x in 𝓝 x₀, f x ∈ t) :
    LocallyLipschitzAt (g ∘ f) x₀ := by
  have hcont : ContinuousAt f x₀ := hf.continuousAt
  obtain ⟨Kg, u, hu, hKg⟩ := hg hmem
  obtain ⟨Kf, s, hs, hKf⟩ := locallyLipschitzAt_iff.mp hf
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hu
  obtain ⟨v, hv, hvu⟩ := hu
  have hpre : f ⁻¹' v ∈ 𝓝 x₀ := hcont.preimage_mem_nhds hv
  refine locallyLipschitzAt_iff.mpr ⟨Kg * Kf, s ∩ (f ⁻¹' v ∩ {x | f x ∈ t}),
    inter_mem hs (inter_mem hpre hmaps), ?_⟩
  exact hKg.comp (hKf.mono inter_subset_left) fun x hx ↦ hvu ⟨hx.2.1, hx.2.2⟩

end Basic

/-! ### Algebraic and Hilbert-Space Operations -/

section Algebraic

variable {α : Type*} [PseudoMetricSpace α]

/-- Pointwise subtraction of `LocallyLipschitzAt` maps. -/
theorem locallyLipschitzAt_sub {E : Type*} [SeminormedAddCommGroup E] {f g : α → E} {x₀ : α}
    (hf : LocallyLipschitzAt f x₀) (hg : LocallyLipschitzAt g x₀) :
    LocallyLipschitzAt (fun x ↦ f x - g x) x₀ := by
  have h : LocallyLipschitzAt (fun x ↦ f x + -g x) x₀ := hf.add hg.neg
  simpa only [sub_eq_add_neg] using h

/-- Boundedness of a `LocallyLipschitzAt` map on a neighborhood of `x₀`. -/
theorem locallyLipschitzAt_exists_nhds_bounded {E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} {x₀ : α} (hf : LocallyLipschitzAt f x₀) :
    ∃ M : ℝ≥0, ∃ s ∈ 𝓝 x₀, ∀ x ∈ s, ‖f x‖ ≤ M := by
  have hcont : ContinuousAt (fun x ↦ ‖f x‖) x₀ := continuous_norm.continuousAt.comp hf.continuousAt
  have hev : ∀ᶠ x in 𝓝 x₀, ‖f x‖ < ‖f x₀‖ + 1 :=
    hcont.eventually (Iio_mem_nhds (by linarith))
  refine ⟨⟨‖f x₀‖ + 1, by positivity⟩, {x | ‖f x‖ < ‖f x₀‖ + 1}, hev, fun x hx ↦ le_of_lt hx⟩

/-- Scalar multiplication `x ↦ c x • v x` of `LocallyLipschitzAt` maps is `LocallyLipschitzAt`. -/
theorem locallyLipschitzAt_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : α → ℝ} {v : α → E} {x₀ : α}
    (hc : LocallyLipschitzAt c x₀) (hv : LocallyLipschitzAt v x₀) :
    LocallyLipschitzAt (fun x ↦ c x • v x) x₀ := by
  obtain ⟨Mc, bsc, hbsc, hMc⟩ := locallyLipschitzAt_exists_nhds_bounded hc
  obtain ⟨Mv, bsv, hbsv, hMv⟩ := locallyLipschitzAt_exists_nhds_bounded hv
  obtain ⟨Kc, sc, hsc, hKc⟩ := locallyLipschitzAt_iff.mp hc
  obtain ⟨Kv, sv, hsv, hKv⟩ := locallyLipschitzAt_iff.mp hv
  refine locallyLipschitzAt_iff.mpr ⟨Kc * Mv + Mc * Kv, (sc ∩ sv) ∩ (bsc ∩ bsv),
    inter_mem (inter_mem hsc hsv) (inter_mem hbsc hbsv), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h1 : dist (c x) (c y) ≤ Kc * dist x y :=
    lipschitzOnWith_iff_dist_le_mul.mp hKc x hx.1.1 y hy.1.1
  have h2 : dist (v x) (v y) ≤ Kv * dist x y :=
    lipschitzOnWith_iff_dist_le_mul.mp hKv x hx.1.2 y hy.1.2
  have hcy : ‖c y‖ ≤ Mc := hMc y hy.2.1
  have hvx : ‖v x‖ ≤ Mv := hMv x hx.2.2
  rw [dist_eq_norm]
  have hsplit : c x • v x - c y • v y = (c x - c y) • v x + c y • (v x - v y) := by
    rw [sub_smul, smul_sub]
    abel
  rw [hsplit]
  calc
    ‖(c x - c y) • v x + c y • (v x - v y)‖
        ≤ ‖(c x - c y) • v x‖ + ‖c y • (v x - v y)‖ := norm_add_le _ _
    _ = ‖c x - c y‖ * ‖v x‖ + ‖c y‖ * ‖v x - v y‖ := by rw [norm_smul, norm_smul]
    _ = dist (c x) (c y) * ‖v x‖ + ‖c y‖ * dist (v x) (v y) := by
          rw [dist_eq_norm, dist_eq_norm]
    _ ≤ (Kc * dist x y) * Mv + Mc * (Kv * dist x y) := by
          gcongr
    _ = ↑(Kc * Mv + Mc * Kv) * dist x y := by
          push_cast
          ring

/-- Pointwise multiplication of real-valued `LocallyLipschitzAt` functions. -/
theorem locallyLipschitzAt_mul {f g : α → ℝ} {x₀ : α}
    (hf : LocallyLipschitzAt f x₀) (hg : LocallyLipschitzAt g x₀) :
    LocallyLipschitzAt (fun x ↦ f x * g x) x₀ := by
  simpa only [smul_eq_mul] using locallyLipschitzAt_smul hf hg

/-- Pointwise reciprocal of a real-valued `LocallyLipschitzAt` function that is nonzero at `x₀`. -/
theorem locallyLipschitzAt_inv_real {f : α → ℝ} {x₀ : α}
    (hf : LocallyLipschitzAt f x₀) (h0 : f x₀ ≠ 0) :
    LocallyLipschitzAt (fun x ↦ (f x)⁻¹) x₀ := by
  have hcont : ContinuousAt (fun x ↦ |f x|) x₀ := continuous_abs.continuousAt.comp hf.continuousAt
  obtain ⟨Kf, s, hs, hKf⟩ := locallyLipschitzAt_iff.mp hf
  have hpos : 0 < |f x₀| / 2 := half_pos (abs_pos.mpr h0)
  have hlow : ∀ᶠ x in 𝓝 x₀, |f x₀| / 2 < |f x| :=
    hcont.eventually (Ioi_mem_nhds (by linarith))
  let δ : ℝ≥0 := ⟨|f x₀| / 2, hpos.le⟩
  have hδ_pos : (0 : ℝ) < δ := hpos
  refine locallyLipschitzAt_iff.mpr ⟨Kf / (δ * δ), s ∩ {x | |f x₀| / 2 < |f x|},
    inter_mem hs hlow, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hfx_ne : f x ≠ 0 := abs_pos.mp (hpos.trans hx.2)
  have hfy_ne : f y ≠ 0 := abs_pos.mp (hpos.trans hy.2)
  have hlip : |f y - f x| ≤ Kf * dist x y := by
    simpa [Real.dist_eq, abs_sub_comm] using
      lipschitzOnWith_iff_dist_le_mul.mp hKf x hx.1 y hy.1
  rw [Real.dist_eq, inv_sub_inv hfx_ne hfy_ne, abs_div, abs_mul]
  have hdenom : (δ : ℝ) * δ ≤ |f x| * |f y| :=
    mul_le_mul hx.2.le hy.2.le hpos.le (abs_nonneg _)
  calc
    |f y - f x| / (|f x| * |f y|)
        ≤ (Kf * dist x y) / ((δ : ℝ) * δ) := by
          exact div_le_div₀ (by positivity) hlip (mul_pos hδ_pos hδ_pos) hdenom
    _ = ↑(Kf / (δ * δ)) * dist x y := by
          push_cast
          ring

/-- Pointwise division of real-valued `LocallyLipschitzAt` functions when the denominator is
nonzero at `x₀`. -/
theorem locallyLipschitzAt_div_real {f g : α → ℝ} {x₀ : α}
    (hf : LocallyLipschitzAt f x₀) (hg : LocallyLipschitzAt g x₀) (h0 : g x₀ ≠ 0) :
    LocallyLipschitzAt (fun x ↦ f x / g x) x₀ := by
  simpa only [div_eq_mul_inv] using locallyLipschitzAt_mul hf (locallyLipschitzAt_inv_real hg h0)

/-- The positive-part map `r ↦ max r 0` is 1-Lipschitz on `ℝ`. -/
theorem lipschitzWith_max_zero : LipschitzWith 1 (fun r : ℝ ↦ max r 0) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_max_sub_max_le_abs x y 0

/-- Positive part `x ↦ max (f x) 0` preserves `LocallyLipschitzAt`. -/
theorem locallyLipschitzAt_max_zero {f : α → ℝ} {x₀ : α} (hf : LocallyLipschitzAt f x₀) :
    LocallyLipschitzAt (fun x ↦ max (f x) 0) x₀ :=
  (lipschitzWith_max_zero.locallyLipschitzAt (f x₀)).comp hf

/-- Real inner product of two `LocallyLipschitzAt` maps into an inner product space. -/
theorem locallyLipschitzAt_inner_real {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : α → H} {x₀ : α}
    (hu : LocallyLipschitzAt u x₀) (hv : LocallyLipschitzAt v x₀) :
    LocallyLipschitzAt (fun x ↦ inner ℝ (u x) (v x)) x₀ := by
  obtain ⟨Mu, bsu, hbsu, hMu⟩ := locallyLipschitzAt_exists_nhds_bounded hu
  obtain ⟨Mv, bsv, hbsv, hMv⟩ := locallyLipschitzAt_exists_nhds_bounded hv
  obtain ⟨Ku, su, hsu, hKu⟩ := locallyLipschitzAt_iff.mp hu
  obtain ⟨Kv, sv, hsv, hKv⟩ := locallyLipschitzAt_iff.mp hv
  refine locallyLipschitzAt_iff.mpr ⟨Ku * Mv + Mu * Kv, (su ∩ sv) ∩ (bsu ∩ bsv),
    inter_mem (inter_mem hsu hsv) (inter_mem hbsu hbsv), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h1 : ‖u x - u y‖ ≤ Ku * dist x y := by
    simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hKu x hx.1.1 y hy.1.1
  have h2 : ‖v x - v y‖ ≤ Kv * dist x y := by
    simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hKv x hx.1.2 y hy.1.2
  have huy : ‖u y‖ ≤ Mu := hMu y hy.2.1
  have hvx : ‖v x‖ ≤ Mv := hMv x hx.2.2
  rw [Real.dist_eq]
  have hsplit : inner ℝ (u x) (v x) - inner ℝ (u y) (v y) =
      inner ℝ (u x - u y) (v x) + inner ℝ (u y) (v x - v y) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [hsplit]
  calc
    |inner ℝ (u x - u y) (v x) + inner ℝ (u y) (v x - v y)|
        ≤ |inner ℝ (u x - u y) (v x)| + |inner ℝ (u y) (v x - v y)| := abs_add_le _ _
    _ ≤ ‖u x - u y‖ * ‖v x‖ + ‖u y‖ * ‖v x - v y‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (Ku * dist x y) * Mv + Mu * (Kv * dist x y) := by
          gcongr
    _ = ↑(Ku * Mv + Mu * Kv) * dist x y := by
          push_cast
          ring

/-- Continuous linear map evaluation `x ↦ G x (v x)` preserves `LocallyLipschitzAt`. -/
theorem locallyLipschitzAt_clm_apply {U F : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {G : α → (U →L[ℝ] F)} {v : α → U} {x₀ : α}
    (hG : LocallyLipschitzAt G x₀) (hv : LocallyLipschitzAt v x₀) :
    LocallyLipschitzAt (fun x ↦ G x (v x)) x₀ := by
  obtain ⟨MG, bsG, hbsG, hMG⟩ := locallyLipschitzAt_exists_nhds_bounded hG
  obtain ⟨Mv, bsv, hbsv, hMv⟩ := locallyLipschitzAt_exists_nhds_bounded hv
  obtain ⟨KG, sG, hsG, hKG⟩ := locallyLipschitzAt_iff.mp hG
  obtain ⟨Kv, sv, hsv, hKv⟩ := locallyLipschitzAt_iff.mp hv
  refine locallyLipschitzAt_iff.mpr ⟨KG * Mv + MG * Kv, (sG ∩ sv) ∩ (bsG ∩ bsv),
    inter_mem (inter_mem hsG hsv) (inter_mem hbsG hbsv), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h1 : ‖G x - G y‖ ≤ KG * dist x y := by
    simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hKG x hx.1.1 y hy.1.1
  have h2 : ‖v x - v y‖ ≤ Kv * dist x y := by
    simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hKv x hx.1.2 y hy.1.2
  have hGy : ‖G y‖ ≤ MG := hMG y hy.2.1
  have hvx : ‖v x‖ ≤ Mv := hMv x hx.2.2
  rw [dist_eq_norm]
  have hsplit : G x (v x) - G y (v y) = (G x - G y) (v x) + G y (v x - v y) := by
    rw [sub_apply, map_sub]
    abel
  rw [hsplit]
  calc
    ‖(G x - G y) (v x) + G y (v x - v y)‖
        ≤ ‖(G x - G y) (v x)‖ + ‖G y (v x - v y)‖ := norm_add_le _ _
    _ ≤ ‖G x - G y‖ * ‖v x‖ + ‖G y‖ * ‖v x - v y‖ :=
          add_le_add ((G x - G y).le_opNorm _) ((G y).le_opNorm _)
    _ ≤ (KG * dist x y) * Mv + MG * (Kv * dist x y) := by
          gcongr
    _ = ↑(KG * Mv + MG * Kv) * dist x y := by
          push_cast
          ring

/-- Taking Hilbert-space adjoints preserves `LocallyLipschitzAt`. -/
theorem locallyLipschitzAt_adjoint {U F : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {G : α → (U →L[ℝ] F)} {x₀ : α} (hG : LocallyLipschitzAt G x₀) :
    LocallyLipschitzAt (fun x ↦ (G x).adjoint) x₀ := by
  have hadj : LipschitzWith 1 (ContinuousLinearMap.adjoint : (U →L[ℝ] F) → (F →L[ℝ] U)) :=
    (ContinuousLinearMap.adjoint : (U →L[ℝ] F) ≃ₗᵢ[ℝ] (F →L[ℝ] U)).isometry.lipschitzWith
  exact (hadj.locallyLipschitzAt (G x₀)).comp hG

/-- A function into `Fin 2 → ℝ` is `LocallyLipschitzAt x₀` iff both coordinate projections are. -/
theorem locallyLipschitzAt_fin_two_iff {z : α → (Fin 2 → ℝ)} {x₀ : α} :
    LocallyLipschitzAt z x₀ ↔
      LocallyLipschitzAt (fun x ↦ z x 0) x₀ ∧ LocallyLipschitzAt (fun x ↦ z x 1) x₀ := by
  constructor
  · intro hz
    have h0 := (LipschitzWith.eval 0).locallyLipschitzAt (z x₀)
    have h1 := (LipschitzWith.eval 1).locallyLipschitzAt (z x₀)
    exact ⟨h0.comp hz, h1.comp hz⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨K0, s0, hs0, hK0⟩ := locallyLipschitzAt_iff.mp h0
    obtain ⟨K1, s1, hs1, hK1⟩ := locallyLipschitzAt_iff.mp h1
    refine locallyLipschitzAt_iff.mpr ⟨max K0 K1, s0 ∩ s1, inter_mem hs0 hs1, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_pi_le_iff (by positivity)]
    intro i
    fin_cases i
    · exact (lipschitzOnWith_iff_dist_le_mul.mp hK0 x hx.1 y hy.1).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left K0 K1)) dist_nonneg)
    · exact (lipschitzOnWith_iff_dist_le_mul.mp hK1 x hx.2 y hy.2).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right K0 K1)) dist_nonneg)

end Algebraic

end Papers.arxiv_2210_01978
