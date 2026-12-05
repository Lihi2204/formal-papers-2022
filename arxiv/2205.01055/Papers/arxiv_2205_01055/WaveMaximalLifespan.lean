module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01055.MildMTypeBlowup
public import Papers.arxiv_2205_01055.WaveConeExtension

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximal Cone-Union Gluing, Lifespan Dichotomy, and Blowup Specialization

Glues local mild and classical backward-cone solutions to their maximal cone-union domains
`D_max` and `D_cl`, establishes the maximal global vs. $(1/\sqrt{\beta})$-Lipschitz
cone-lifespan dichotomy for all $\alpha \in \mathbb{R}$ and $\beta > 0$
(`exists_maximal_mild_coneLifespan_or_global`,
`exists_maximal_classical_coneLifespan_or_global`), and specializes to finite-time M-type
cone-lifespan blowup both for general positive-moment compactly supported data
(`exists_maximal_mild_coneLifespan_of_pos_generalEdgeWaveMoment`,
`exists_maximal_classical_coneLifespan_of_pos_generalEdgeWaveMoment`) and for
`compactGaussianBump` (`exists_maximal_classical_coneLifespan_compactGaussianBump`).

## Source correspondence

`main.tex` (`arXiv:2205.01055`):
- Section 1 (lines 308–317) and Appendix B (lines 745–766):
  `exists_maximal_mild_coneLifespan_or_global`,
  `exists_maximal_classical_coneLifespan_or_global`.
- Theorem B.1 (`\label{thm:t1}`, Appendix B lines 774–783):
  `exists_maximal_mild_coneLifespan_of_pos_generalEdgeWaveMoment`,
  `exists_maximal_classical_coneLifespan_of_pos_generalEdgeWaveMoment`,
  `exists_maximal_classical_coneLifespan_compactGaussianBump`.

## Formalization notes

The maximal cone-union domains are glued directly from local backward-cone uniqueness and slice
extensions using `Wave1D.IsConeUnionDomain` (`PaperLib.Analysis.PDE.Wave1D.ConeLifespan`),
yielding exact $(1 / \sqrt{\beta})$-Lipschitz cone-lifespan graphs without extra global
boundedness assumptions.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set TauCeti TauCeti.PDE intervalIntegral
open scoped Topology

/-! ### Maximal Cone-Union Gluing, General Dichotomy, and Blowup Specialization -/

section MaximalConeUnionDichotomy

private lemma coneLifespanDomain_eq_unique {T₁ T₂ : ℝ → ℝ}
    (hT₁ : ∀ x, 0 < T₁ x) (hT₂ : ∀ x, 0 < T₂ x)
    (heq : Wave1D.coneLifespanDomain T₁ = Wave1D.coneLifespanDomain T₂) :
    T₁ = T₂ := by
  ext x
  have hle : ∀ a b : ℝ → ℝ, (∀ z, 0 < b z) →
      Wave1D.coneLifespanDomain a = Wave1D.coneLifespanDomain b → a x ≤ b x := fun a b hb hab ↦ by
    by_contra! hlt
    have hmem : (b x, x) ∈ Wave1D.coneLifespanDomain b := by
      rw [← hab, Wave1D.mem_coneLifespanDomain_iff]; exact ⟨(hb x).le, hlt⟩
    exact lt_irrefl (b x) (Wave1D.mem_coneLifespanDomain_iff.1 hmem).2
  exact le_antisymm (hle T₁ T₂ hT₂ heq) (hle T₂ T₁ hT₁ heq.symm)

private lemma isConeUnionDomain_rescale_iff {sβ : ℝ} (hs_pos : 0 < sβ) (D : Set (ℝ × ℝ)) :
    Wave1D.IsConeUnionDomain sβ D ↔
      Wave1D.IsConeUnionDomain 1 ((fun p : ℝ × ℝ ↦ (p.1, sβ * p.2)) ⁻¹' D) := by
  have hs : sβ ≠ 0 := hs_pos.ne'
  have hscale : ∀ z w : ℝ, sβ * |z - w / sβ| = |sβ * z - w| := fun z w ↦ by
    calc sβ * |z - w / sβ| = |sβ| * |z - w / sβ| := by rw [abs_of_pos hs_pos]
      _ = |sβ * (z - w / sβ)| := (abs_mul _ _).symm
      _ = |sβ * z - w| := by rw [mul_sub, mul_div_cancel₀ w hs]
  have hscale2 : ∀ z w : ℝ, sβ * |z / sβ - w| = |z - sβ * w| := fun z w ↦ by
    calc sβ * |z / sβ - w| = |sβ| * |z / sβ - w| := by rw [abs_of_pos hs_pos]
      _ = |sβ * (z / sβ - w)| := (abs_mul _ _).symm
      _ = |z - sβ * w| := by rw [mul_sub, mul_div_cancel₀ z hs]
  constructor
  · intro hD
    refine Wave1D.IsConeUnionDomain.mk' (fun p hp ↦ ⟨(hD.subset_Ici_prod hp).1, trivial⟩)
      (fun x ↦ hD.zero_mem (sβ * x)) fun p hp ↦ ?_
    rcases hD.exists_cone hp with ⟨t₀, y₀, hpc, hsub⟩
    refine ⟨t₀, y₀ / sβ, ?_, ?_⟩
    · rw [Wave1D.mem_backwardLightCone_iff] at hpc ⊢
      refine ⟨hpc.1, lt_of_mul_lt_mul_left ?_ hs_pos.le⟩
      calc sβ * (1 * p.1 + |p.2 - y₀ / sβ|) = sβ * p.1 + |sβ * p.2 - y₀| := by
            rw [one_mul, mul_add, hscale]
        _ < sβ * (1 * t₀) := by simpa only [one_mul] using hpc.2
    · intro q hq; rw [Wave1D.mem_backwardLightCone_iff] at hq
      refine hsub ⟨hq.1, ?_⟩
      calc sβ * q.1 + |sβ * q.2 - y₀| = sβ * (1 * q.1 + |q.2 - y₀ / sβ|) := by
            rw [one_mul, mul_add, hscale]
        _ < sβ * t₀ := mul_lt_mul_of_pos_left (by simpa using hq.2) hs_pos
  · intro hD
    refine Wave1D.IsConeUnionDomain.mk'
      (fun ⟨t, x⟩ hp ↦ ⟨(hD.subset_Ici_prod (show (t, x / sβ) ∈ _ from by
        simpa [mul_div_cancel₀ x hs] using hp)).1, trivial⟩)
      (fun y ↦ by simpa [mul_div_cancel₀ y hs] using hD.zero_mem (y / sβ)) fun ⟨t, x⟩ hp ↦ ?_
    rcases hD.exists_cone (p := (t, x / sβ)) (by simpa [mul_div_cancel₀ x hs] using hp) with
      ⟨t₀, x₀, hpc, hsub⟩
    refine ⟨t₀, sβ * x₀, ?_, ?_⟩
    · rw [Wave1D.mem_backwardLightCone_iff] at hpc ⊢
      refine ⟨hpc.1, ?_⟩
      calc sβ * t + |x - sβ * x₀| = sβ * (1 * t + |x / sβ - x₀|) := by
            rw [one_mul, mul_add, hscale2]
        _ < sβ * t₀ := mul_lt_mul_of_pos_left (by simpa using hpc.2) hs_pos
    · intro ⟨s, y⟩ hq; rw [Wave1D.mem_backwardLightCone_iff] at hq
      have hmem : (s, y / sβ) ∈ Wave1D.backwardLightCone 1 t₀ x₀ := by
        refine ⟨hq.1, lt_of_mul_lt_mul_left ?_ hs_pos.le⟩
        calc sβ * (1 * s + |y / sβ - x₀|) = sβ * s + |y - sβ * x₀| := by
              rw [one_mul, mul_add, hscale2]
          _ < sβ * (1 * t₀) := by simpa only [one_mul] using hq.2
      simpa [mul_div_cancel₀ y hs] using hsub hmem

private lemma isConeUnionDomain_Ico {c T₀ : ℝ} (hc : 0 < c) (hT₀ : 0 < T₀) :
    Wave1D.IsConeUnionDomain c (Ico 0 T₀ ×ˢ univ) :=
  Wave1D.IsConeUnionDomain.mk' (prod_mono Ico_subset_Ici_self Subset.rfl)
    (fun _ ↦ ⟨⟨le_rfl, hT₀⟩, trivial⟩) fun p hp ↦ ⟨(p.1 + T₀) / 2, p.2,
      ⟨hp.1.1, by simp [mul_lt_mul_of_pos_left (by linarith [hp.1.2] : p.1 < (p.1 + T₀) / 2) hc]⟩,
      fun q hq ↦ ⟨⟨hq.1, by
        have := abs_nonneg (q.2 - p.2)
        have hlt : c * q.1 < c * ((p.1 + T₀) / 2) := by linarith [hq.2]
        exact (lt_of_mul_lt_mul_left hlt hc.le).trans (by linarith [hp.1.2])⟩, trivial⟩⟩

private lemma eq_of_isNormalizedMildWaveSolOn_cone_overlap {α t₁ x₁ t₂ x₂ : ℝ}
    {f g : ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ}
    (h₁ : IsNormalizedMildWaveSolOn α (Wave1D.backwardLightCone 1 t₁ x₁) f g u₁ v₁)
    (h₂ : IsNormalizedMildWaveSolOn α (Wave1D.backwardLightCone 1 t₂ x₂) f g u₂ v₂)
    {q : ℝ × ℝ}
    (hq : q ∈ Wave1D.backwardLightCone 1 t₁ x₁ ∩ Wave1D.backwardLightCone 1 t₂ x₂) :
    u₁ q.1 q.2 = u₂ q.1 q.2 ∧ v₁ q.1 q.2 = v₂ q.1 q.2 := by
  let D₁₂ := Wave1D.backwardLightCone 1 t₁ x₁ ∩ Wave1D.backwardLightCone 1 t₂ x₂
  have hcone₁₂ : ∀ p ∈ D₁₂, Wave1D.closedBackwardLightCone 1 p.1 p.2 ⊆ D₁₂ := fun p hp r hr ↦
    ⟨Wave1D.backwardLightCone_downward_closed hp.1 hr.1 hr.2.2,
      Wave1D.backwardLightCone_downward_closed hp.2 hr.1 hr.2.2⟩
  have hq1 := hq.1; have hq2 := hq.2
  rw [Wave1D.mem_backwardLightCone_iff, one_mul, one_mul] at hq1 hq2
  set ε : ℝ := min (t₁ - (q.1 + |q.2 - x₁|)) (t₂ - (q.1 + |q.2 - x₂|))
  have hε : 0 < ε := lt_min (sub_pos.2 hq1.2) (sub_pos.2 hq2.2)
  let r : ℝ × ℝ := (q.1 + ε / 2, q.2)
  have hr_mem : r ∈ D₁₂ := ⟨⟨by dsimp [r]; linarith [hq1.1, hε], by
    dsimp [r]; rw [one_mul, one_mul]; linarith [min_le_left (t₁ - (q.1 + |q.2 - x₁|))
      (t₂ - (q.1 + |q.2 - x₂|))]⟩,
    ⟨by dsimp [r]; linarith [hq2.1, hε], by
    dsimp [r]; rw [one_mul, one_mul]; linarith [min_le_right (t₁ - (q.1 + |q.2 - x₁|))
      (t₂ - (q.1 + |q.2 - x₂|))]⟩⟩
  have heq := eq_of_isNormalizedMildWaveSolOn_cone (h₁.mono inter_subset_left hcone₁₂)
    (h₂.mono inter_subset_right hcone₁₂) hr_mem q
    ⟨hq1.1, by dsimp [r]; linarith,
      by dsimp [r]; rw [sub_self, abs_zero, one_mul]; linarith [hε]⟩
  exact ⟨heq.1, heq.2 (by dsimp [r]; linarith [hq1.1])⟩

/-- **Maximal cone-union mild gluing and dichotomy ($\beta = 1$)**: for any `α : ℝ` and locally
$C^1 \times C^0$ initial data `(f, f', g)`, the union `D_max` of all backward light cones
supporting a normalized mild solution is a cone-union domain carrying a unique maximal glued
normalized mild solution `(u, v)`, and either `D_max = Ici 0 ×ˢ univ` or `D_max` is the lifespan
domain of a unique positive `1`-Lipschitz profile `T : ℝ → ℝ`. -/
theorem exists_maximal_coneUnion_isNormalizedMildWaveSolOn (α : ℝ) {f f' g : ℝ → ℝ}
    (hf_deriv : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (hg : Continuous g) :
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧
      ∃ u v, IsNormalizedMildWaveSolOn α (Wave1D.backwardLightCone 1 p.1 p.2) f g u v}
    let D_max : Set (ℝ × ℝ) := ⋃ p ∈ S, Wave1D.backwardLightCone 1 p.1 p.2
    Wave1D.IsConeUnionDomain 1 D_max ∧
      (∃ u v : ℝ → ℝ → ℝ, IsNormalizedMildWaveSolOn α D_max f g u v ∧
        (∀ D' u' v', Wave1D.IsConeUnionDomain 1 D' →
          IsNormalizedMildWaveSolOn α D' f g u' v' →
          D' ⊆ D_max ∧ ∀ q ∈ D', u' q.1 q.2 = u q.1 q.2 ∧ v' q.1 q.2 = v q.1 q.2)) ∧
      (D_max = Ici 0 ×ˢ univ ∨
        ∃! T : ℝ → ℝ, (∀ x, 0 < T x) ∧ (∀ x y, |T x - T y| ≤ |x - y|) ∧
          D_max = Wave1D.coneLifespanDomain T) := by
  intro S D_max
  classical
  have hD_max : Wave1D.IsConeUnionDomain 1 D_max :=
    Wave1D.isConeUnionDomain_iUnion_cones fun x ↦ by
      obtain ⟨t₀, ht₀, u₀, v₀, hm₀⟩ := exists_isNormalizedMildWaveSolOn_cone_of_locC1 α x
        hf_deriv hf' hg
      exact ⟨(t₀, x), ⟨ht₀, u₀, v₀, hm₀⟩, by simpa⟩
  have hwit : ∀ p ∈ S, ∃ uv : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ),
      IsNormalizedMildWaveSolOn α (Wave1D.backwardLightCone 1 p.1 p.2) f g uv.1 uv.2 :=
    fun _ hp ↦ let ⟨u, v, huv⟩ := hp.2; ⟨(u, v), huv⟩
  let u_cone : ∀ p ∈ S, ℝ → ℝ → ℝ := fun p hp ↦ (Classical.choose (hwit p hp)).1
  let v_cone : ∀ p ∈ S, ℝ → ℝ → ℝ := fun p hp ↦ (Classical.choose (hwit p hp)).2
  have huv_cone : ∀ p (hp : p ∈ S),
      IsNormalizedMildWaveSolOn α (Wave1D.backwardLightCone 1 p.1 p.2) f g
        (u_cone p hp) (v_cone p hp) := fun p hp ↦ Classical.choose_spec (hwit p hp)
  let u : ℝ → ℝ → ℝ := fun t x ↦ if hq : (t, x) ∈ D_max then
    u_cone (Classical.choose (mem_iUnion₂.1 hq))
      (Classical.choose_spec (mem_iUnion₂.1 hq)).1 t x else 0
  let v : ℝ → ℝ → ℝ := fun t x ↦ if hq : (t, x) ∈ D_max then
    v_cone (Classical.choose (mem_iUnion₂.1 hq))
      (Classical.choose_spec (mem_iUnion₂.1 hq)).1 t x else 0
  have hagree : ∀ p (hp : p ∈ S) u' v',
      IsNormalizedMildWaveSolOn α (Wave1D.backwardLightCone 1 p.1 p.2) f g u' v' →
      ∀ q ∈ Wave1D.backwardLightCone 1 p.1 p.2,
        u' q.1 q.2 = u q.1 q.2 ∧ v' q.1 q.2 = v q.1 q.2 := by
    intro p hp u' v' hm' q hqp
    have hq_mem : q ∈ D_max := mem_iUnion₂.2 ⟨p, hp, hqp⟩
    have hspec := Classical.choose_spec (mem_iUnion₂.1 hq_mem)
    set p₀ := Classical.choose (mem_iUnion₂.1 hq_mem)
    rw [show u q.1 q.2 = u_cone p₀ hspec.1 q.1 q.2 from by simp [u, hq_mem, p₀],
      show v q.1 q.2 = v_cone p₀ hspec.1 q.1 q.2 from by simp [v, hq_mem, p₀]]
    exact eq_of_isNormalizedMildWaveSolOn_cone_overlap hm' (huv_cone p₀ hspec.1) ⟨hqp, hspec.2⟩
  have hm_max : IsNormalizedMildWaveSolOn α D_max f g u v := by
    refine ⟨hD_max.subset_Ici_prod, fun p hp q hq ↦
        hD_max.downward_closed hp hq.1 hq.2.2, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨p₀, hp₀, hpp₀⟩ := mem_iUnion₂.1 hp
      exact ((huv_cone p₀ hp₀).2.2.1 p hpp₀).congr fun q hq ↦
        (hagree p₀ hp₀ _ _ (huv_cone p₀ hp₀) q
          (Wave1D.backwardLightCone_downward_closed hpp₀ hq.1 hq.2.2)).2.symm
    · intro q hq
      obtain ⟨p₀, hp₀, hqp₀⟩ := mem_iUnion₂.1 hq
      have heq := hagree p₀ hp₀ _ _ (huv_cone p₀ hp₀) q hqp₀
      rw [← heq.1, (huv_cone p₀ hp₀).2.2.2.1 q hqp₀]; congr 2
      refine intervalIntegral.integral_congr fun s hs ↦
        intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (hD_max.subset_Ici_prod hq).1] at hs
      rw [uIcc_of_le (by linarith [hs.2])] at hy
      have hr := Wave1D.backwardLightCone_downward_closed (q := (s, y)) hqp₀ hs.1
        (by rw [one_mul]; exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      rw [(hagree p₀ hp₀ _ _ (huv_cone p₀ hp₀) (s, y) hr).2]
    · intro t a b hab hsub
      have hderiv_pt : ∀ y ∈ Icc a b, HasDerivAt (u t) (v t y) y ∧ ContinuousAt (v t) y := by
        intro y hy
        obtain ⟨p₀, hp₀, hty⟩ := mem_iUnion₂.1 (hsub (show (t, y) ∈ {t} ×ˢ Icc a b from ⟨rfl, hy⟩))
        have hty' : 0 ≤ t ∧ t + |y - p₀.2| < p₀.1 := by
          simpa [Wave1D.mem_backwardLightCone_iff] using hty
        set δ : ℝ := (p₀.1 - (t + |y - p₀.2|)) / 2 with hδ_def
        have hδ : 0 < δ := div_pos (sub_pos.2 hty'.2) two_pos
        have hball : ∀ z ∈ Ioo (y - δ) (y + δ),
            (t, z) ∈ Wave1D.backwardLightCone 1 p₀.1 p₀.2 := fun z hz ↦ by
          refine ⟨hty'.1, ?_⟩
          have htri := abs_sub_le z y p₀.2
          have hzy : |z - y| < δ := abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
          dsimp only; rw [one_mul, one_mul]; linarith [hδ_def]
        have hvc_near : ContinuousOn (v_cone p₀ hp₀ t) (Icc (y - δ / 2) (y + δ / 2)) :=
          ((huv_cone p₀ hp₀).2.2.1 (t + δ, y) ⟨by linarith [hty'.1, hδ], by
              dsimp only; rw [one_mul, one_mul]; linarith [hty'.2, hδ_def]⟩).comp
            (continuousOn_const.prodMk continuousOn_id) fun z hz ↦
              ⟨hty'.1, by linarith [hδ], by
                dsimp only [id]
                rw [one_mul, show t + δ - t = δ by ring]
                exact abs_le.2 ⟨by linarith [hz.1, hδ], by linarith [hz.2, hδ]⟩⟩
        have heq_u : u t =ᶠ[𝓝 y] u_cone p₀ hp₀ t := by
          filter_upwards [Ioo_mem_nhds (by linarith : y - δ < y) (by linarith : y < y + δ)]
            with z hz; exact (hagree p₀ hp₀ _ _ (huv_cone p₀ hp₀) (t, z) (hball z hz)).1.symm
        have heq_v : v t =ᶠ[𝓝 y] v_cone p₀ hp₀ t := by
          filter_upwards [Ioo_mem_nhds (by linarith : y - δ < y) (by linarith : y < y + δ)]
            with z hz; exact (hagree p₀ hp₀ _ _ (huv_cone p₀ hp₀) (t, z) (hball z hz)).2.symm
        have hftc_loc : ∀ z ∈ Ioo (y - δ / 2) (y + δ / 2),
            u_cone p₀ hp₀ t z = u_cone p₀ hp₀ t (y - δ / 2) +
              ∫ w in (y - δ / 2)..z, v_cone p₀ hp₀ t w := fun z hz ↦ by
          have h1 := (huv_cone p₀ hp₀).2.2.2.2 t (y - δ / 2) z (by linarith [hz.1])
            fun ⟨t', w⟩ ⟨ht', hw⟩ ↦ by
              rw [mem_singleton_iff] at ht'; subst ht'
              exact hball w ⟨by linarith [hw.1], by linarith [hw.2, hz.2]⟩
          linarith
        have hy_oo : y ∈ Ioo (y - δ / 2) (y + δ / 2) := ⟨by linarith, by linarith⟩
        have hdu : HasDerivAt (u_cone p₀ hp₀ t) (v_cone p₀ hp₀ t y) y :=
          (((intervalIntegral.integral_hasStrictDerivAt_right
            ((hvc_near.mono (Icc_subset_Icc_right hy_oo.2.le)).intervalIntegrable_of_Icc
              (by linarith))
            ((hvc_near.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy_oo)
            (hvc_near.continuousAt (Icc_mem_nhds hy_oo.1 hy_oo.2))).hasDerivAt.const_add
            (u_cone p₀ hp₀ t (y - δ / 2))).congr_of_eventuallyEq
            (eventually_of_mem (Ioo_mem_nhds hy_oo.1 hy_oo.2) hftc_loc))
        exact ⟨(hdu.congr_of_eventuallyEq heq_u).congr_deriv heq_v.eq_of_nhds.symm,
          (hvc_near.continuousAt (Icc_mem_nhds hy_oo.1 hy_oo.2)).congr heq_v.symm⟩
      have hv_cont : ContinuousOn (v t) (Icc a b) :=
        fun y hy ↦ (hderiv_pt y hy).2.continuousWithinAt
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (fun y hy ↦ (hderiv_pt y hy).1.continuousAt.continuousWithinAt)
        (fun y hy ↦ (hderiv_pt y (Ioo_subset_Icc_self hy)).1)
        (hv_cont.intervalIntegrable_of_Icc hab)).symm
  have hmaximality : ∀ D' u' v', Wave1D.IsConeUnionDomain 1 D' →
      IsNormalizedMildWaveSolOn α D' f g u' v' →
      D' ⊆ D_max ∧ ∀ q ∈ D', u' q.1 q.2 = u q.1 q.2 ∧ v' q.1 q.2 = v q.1 q.2 := by
    intro D' u' v' hD' hm'
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rcases hD'.exists_cone hq with ⟨t₀, x₀, hqc, hsub⟩
      have ht₀ : 0 < t₀ := (Wave1D.backwardLightCone_nonempty_iff zero_lt_one).1 ⟨q, hqc⟩
      exact mem_iUnion₂.2 ⟨(t₀, x₀), ⟨ht₀, u', v', hm'.mono hsub fun p hp r hr ↦
        Wave1D.backwardLightCone_downward_closed hp hr.1 hr.2.2⟩, hqc⟩
    · rcases hD'.exists_cone hq with ⟨t₀, x₀, hqc, hsub⟩
      have ht₀ : 0 < t₀ := (Wave1D.backwardLightCone_nonempty_iff zero_lt_one).1 ⟨q, hqc⟩
      have hm_cone := hm'.mono hsub fun p hp r hr ↦
        Wave1D.backwardLightCone_downward_closed hp hr.1 hr.2.2
      exact hagree (t₀, x₀) ⟨ht₀, u', v', hm_cone⟩ u' v' hm_cone q hqc
  refine ⟨hD_max, ⟨u, v, hm_max, hmaximality⟩, ?_⟩
  rcases Wave1D.eq_Ici_or_existsUnique_lipschitz_coneLifespanDomain zero_lt_one hD_max with
    hglob | ⟨T, ⟨hT_pos, hT_lip, hD_eq⟩, hT_uniq⟩
  · exact Or.inl hglob
  · refine Or.inr ⟨T, ⟨hT_pos, fun x y ↦ by simpa using hT_lip x y, hD_eq⟩, ?_⟩
    rintro T' ⟨hT'_pos, hT'_lip, hD_eq'⟩
    exact hT_uniq T' ⟨hT'_pos, fun x y ↦ by simpa using hT'_lip x y, hD_eq'⟩

/-- **General $(\alpha \in \mathbb{R}, \beta > 0)$ maximal mild dichotomy**: for any `α : ℝ`,
`0 < β`, and locally $C^1 \times C^0$ initial data `(f, f', g)`, there exist a maximal
speed-$\sqrt{\beta}$ cone-union domain `D` and solution `(u, v)` maximizing and uniquely agreeing
with every mild slab, global, and cone-lifespan solution. -/
theorem exists_maximal_mild_coneLifespan_or_global (α : ℝ) {β : ℝ} (hβ : 0 < β)
    {f f' g : ℝ → ℝ} (hf_deriv : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (hg : Continuous g) :
    ∃ D : Set (ℝ × ℝ), ∃ u v : ℝ → ℝ → ℝ,
      Wave1D.IsConeUnionDomain (Real.sqrt β) D ∧
      IsNormalizedMildWaveSolOn (α / β)
        ((fun p : ℝ × ℝ ↦ (p.1, Real.sqrt β * p.2)) ⁻¹' D)
        (fun x ↦ f (Real.sqrt β * x)) (fun x ↦ g (Real.sqrt β * x))
        (fun t x ↦ u t (Real.sqrt β * x)) v ∧
      (∀ T₀ u', IsMildCosmologicalWaveSolBefore α β T₀ f g u' →
        Ico 0 T₀ ×ˢ univ ⊆ D ∧ ∀ t ∈ Ico 0 T₀, ∀ y, u' t y = u t y) ∧
      (∀ u', IsMildGlobalCosmologicalWaveSol α β f g u' →
        D = Ici 0 ×ˢ univ ∧ ∀ t ≥ 0, ∀ y, u' t y = u t y) ∧
      (∀ T' u', IsMildConeLifespanWaveSol α β T' f g u' →
        Wave1D.coneLifespanDomain T' ⊆ D ∧
          ∀ p ∈ Wave1D.coneLifespanDomain T', u' p.1 p.2 = u p.1 p.2) ∧
      (D = Ici 0 ×ˢ univ ∨
        ∃! T : ℝ → ℝ, (∀ x, 0 < T x) ∧ (∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y|) ∧
          D = Wave1D.coneLifespanDomain T ∧ IsMildConeLifespanWaveSol α β T f g u) := by
  set sβ := Real.sqrt β
  have hs_pos : 0 < sβ := Real.sqrt_pos.2 hβ
  have hs : sβ ≠ 0 := hs_pos.ne'
  have hsqrt_div : ∀ y : ℝ, Real.sqrt β * (y / sβ) = y := fun y ↦ mul_div_cancel₀ y hs
  let fs : ℝ → ℝ := fun x ↦ f (sβ * x)
  let fs' : ℝ → ℝ := fun x ↦ sβ * f' (sβ * x)
  let gs : ℝ → ℝ := fun x ↦ g (sβ * x)
  obtain ⟨hD_norm, ⟨u_n, v_n, hm_n, hmax_n⟩, hdich_n⟩ :=
    exists_maximal_coneUnion_isNormalizedMildWaveSolOn (α / β) (f := fs) (f' := fs') (g := gs)
      (fun x ↦ ((hf_deriv (sβ * x)).comp x ((hasDerivAt_id x).const_mul sβ)).congr_deriv
        (by dsimp [fs']; ring))
      (continuous_const.mul (hf'.comp (continuous_const.mul continuous_id)))
      (hg.comp (continuous_const.mul continuous_id))
  let D_norm := ⋃ p ∈ {p : ℝ × ℝ | 0 < p.1 ∧
    ∃ u v, IsNormalizedMildWaveSolOn (α / β) (Wave1D.backwardLightCone 1 p.1 p.2) fs gs u v},
    Wave1D.backwardLightCone 1 p.1 p.2
  change Wave1D.IsConeUnionDomain 1 D_norm at hD_norm
  change IsNormalizedMildWaveSolOn (α / β) D_norm fs gs u_n v_n at hm_n
  let D : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.1, p.2 / sβ)) ⁻¹' D_norm
  let u : ℝ → ℝ → ℝ := fun t y ↦ u_n t (y / sβ)
  have hpre_D : (fun p : ℝ × ℝ ↦ (p.1, sβ * p.2)) ⁻¹' D = D_norm := by
    ext ⟨_, x⟩; simp [D, mul_div_cancel_left₀ x hs]
  have hD_cone : Wave1D.IsConeUnionDomain sβ D :=
    (isConeUnionDomain_rescale_iff hs_pos D).2 (hpre_D.symm ▸ hD_norm)
  have hm_pre : IsNormalizedMildWaveSolOn (α / β)
      ((fun p : ℝ × ℝ ↦ (p.1, sβ * p.2)) ⁻¹' D) fs gs (fun t x ↦ u t (sβ * x)) v_n := by
    rw [hpre_D, show (fun t x ↦ u t (sβ * x)) = u_n from by ext t x; simp [u, mul_div_cancel_left₀
      x hs]]
    exact hm_n
  refine ⟨D, u, v_n, hD_cone, hm_pre, ?_, ?_, ?_, ?_⟩
  · intro T₀ u' h'
    obtain ⟨v', hm'⟩ := isNormalizedMildWaveSolOn_of_isMildBefore h'
    obtain ⟨hsub, heq⟩ := hmax_n _ _ _ (isConeUnionDomain_Ico zero_lt_one h'.1) hm'
    exact ⟨fun ⟨t, y⟩ ht ↦ hsub ⟨ht.1, trivial⟩, fun t ht y ↦ by
      have h1 := (heq (t, y / sβ) ⟨ht, trivial⟩).1
      dsimp only at h1; simpa [u, hsqrt_div y] using h1⟩
  · intro u' h'
    obtain ⟨v', hm'⟩ := isNormalizedMildWaveSolOn_of_isMildGlobal h'
    obtain ⟨hsub, heq⟩ := hmax_n _ _ _ (Wave1D.isConeUnionDomain_global_witness zero_lt_one) hm'
    exact ⟨Subset.antisymm hD_cone.subset_Ici_prod fun ⟨t, y⟩ ⟨ht, _⟩ ↦ hsub ⟨ht, trivial⟩,
      fun t ht y ↦ by
        have h1 := (heq (t, y / sβ) ⟨ht, trivial⟩).1
        dsimp only at h1; simpa [u, hsqrt_div y] using h1⟩
  · intro T' u' h'
    rcases h' with ⟨_, hT'_pos, hT'_lip, v', hm'⟩
    have hD'_c := Wave1D.isConeUnionDomain_coneLifespanDomain zero_lt_one
      (fun x ↦ hT'_pos (sβ * x)) fun x y ↦ by
        rw [one_mul]
        have h1 := hT'_lip (sβ * x) (sβ * y)
        rw [← mul_sub, abs_mul, abs_of_pos hs_pos] at h1
        exact le_of_mul_le_mul_left h1 hs_pos
    obtain ⟨hsub, heq⟩ := hmax_n _ _ _ hD'_c hm'
    exact ⟨fun ⟨t, y⟩ hp ↦ hsub (by simpa [mul_div_cancel₀ y hs] using hp), fun ⟨t, y⟩ hp ↦ by
      have h1 := (heq (t, y / sβ) (by simpa [mul_div_cancel₀ y hs] using hp)).1
      dsimp only at h1; simpa [u, hsqrt_div y] using h1⟩
  · rcases hdich_n with hglob | ⟨T_n, ⟨hTn_pos, hTn_lip, hDn_eq⟩, _⟩
    · left
      change (fun p : ℝ × ℝ ↦ (p.1, p.2 / sβ)) ⁻¹' D_norm = Ici 0 ×ˢ univ
      dsimp only [D_norm]; rw [hglob]; ext ⟨_, _⟩; simp
    · right
      let T : ℝ → ℝ := fun y ↦ T_n (y / sβ)
      have hT_pos : ∀ y, 0 < T y := fun y ↦ hTn_pos (y / sβ)
      have hT_lip : ∀ y₁ y₂, sβ * |T y₁ - T y₂| ≤ |y₁ - y₂| := fun y₁ y₂ ↦
        (mul_le_mul_of_nonneg_left (hTn_lip (y₁ / sβ) (y₂ / sβ)) hs_pos.le).trans_eq
          (by rw [← sub_div, abs_div, abs_of_pos hs_pos, mul_div_cancel₀ _ hs])
      have hD_eq : D = Wave1D.coneLifespanDomain T := by
        change (fun p : ℝ × ℝ ↦ (p.1, p.2 / sβ)) ⁻¹' D_norm = Wave1D.coneLifespanDomain T
        dsimp only [D_norm]; rw [hDn_eq]; ext ⟨_, _⟩; simp [T]
      have hm_cone : IsMildConeLifespanWaveSol α β T f g u := by
        refine ⟨hβ, hT_pos, hT_lip, v_n, ?_⟩
        rw [show (fun x ↦ T (sβ * x)) = T_n from by ext x; simp [T, mul_div_cancel_left₀ x hs],
          ← hDn_eq, show (fun t x ↦ u t (sβ * x)) = u_n from by ext t x; simp [u,
            mul_div_cancel_left₀ x hs]]
        exact hm_n
      exact ⟨T, ⟨hT_pos, hT_lip, hD_eq, hm_cone⟩, fun T' ⟨hT'_pos, _, hD_eq', _⟩ ↦
        coneLifespanDomain_eq_unique hT'_pos hT_pos (hD_eq'.symm.trans hD_eq)⟩

private lemma exists_maximal_coneUnion_classicalConeSol (α : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ∃ D_cl : Set (ℝ × ℝ), ∃ u_cl : ℝ → ℝ → ℝ,
      Wave1D.IsConeUnionDomain 1 D_cl ∧
      IsClassicalConeWaveSol α 1 D_cl f g u_cl ∧
      (∀ D' u', Wave1D.IsConeUnionDomain 1 D' → IsClassicalConeWaveSol α 1 D' f g u' →
        D' ⊆ D_cl ∧ ∀ q ∈ D', u' q.1 q.2 = u_cl q.1 q.2) ∧
      ((D_cl = Ici 0 ×ˢ univ ∧ IsGlobalCosmologicalWaveSol α 1 f g u_cl) ∨
        ∃! T : ℝ → ℝ, D_cl = Wave1D.coneLifespanDomain T ∧
          IsConeLifespanWaveSol α 1 T f g u_cl) := by
  classical
  let S_cl : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧
    ∃ u, IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 p.1 p.2) f g u}
  let D_cl : Set (ℝ × ℝ) := ⋃ p ∈ S_cl, Wave1D.backwardLightCone 1 p.1 p.2
  have hD_cl : Wave1D.IsConeUnionDomain 1 D_cl :=
    Wave1D.isConeUnionDomain_iUnion_cones fun x ↦ by
      obtain ⟨t₀, ht₀, u₀, hu₀⟩ := exists_classicalConeSol_of_locC2C1 α x hf hg
      exact ⟨(t₀, x), ⟨ht₀, u₀, hu₀⟩, by simpa⟩
  have hwit : ∀ p ∈ S_cl, ∃ u,
    IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 p.1 p.2) f g u :=
    fun _ hp ↦ hp.2
  let u_cone : ∀ p ∈ S_cl, ℝ → ℝ → ℝ := fun p hp ↦ Classical.choose (hwit p hp)
  have hu_cone : ∀ p (hp : p ∈ S_cl),
      IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 p.1 p.2) f g (u_cone p hp) :=
    fun p hp ↦ Classical.choose_spec (hwit p hp)
  let u_cl : ℝ → ℝ → ℝ := fun t x ↦ if hq : (t, x) ∈ D_cl then
    u_cone (Classical.choose (mem_iUnion₂.1 hq)) (Classical.choose_spec (mem_iUnion₂.1 hq)).1 t x
    else 0
  have hagree : ∀ p (hp : p ∈ S_cl) u',
      IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 p.1 p.2) f g u' →
      ∀ q ∈ Wave1D.backwardLightCone 1 p.1 p.2, u' q.1 q.2 = u_cl q.1 q.2 := by
    intro p hp u' hu' q hqp
    have hq_mem : q ∈ D_cl := mem_iUnion₂.2 ⟨p, hp, hqp⟩
    have hspec := Classical.choose_spec (mem_iUnion₂.1 hq_mem)
    set p₀ := Classical.choose (mem_iUnion₂.1 hq_mem)
    rw [show u_cl q.1 q.2 = u_cone p₀ hspec.1 q.1 q.2 from by simp [u_cl, hq_mem, p₀]]
    exact eq_of_isClassicalConeWaveSol_cone hu' (hu_cone p₀ hspec.1) ⟨hqp, hspec.2⟩
  have hsol_cl : IsClassicalConeWaveSol α 1 D_cl f g u_cl := by
    refine ⟨hD_cl.subset_Ici_prod, ?_, ?_, ?_, ?_⟩
    · intro q hq; obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
      have hU_open : IsOpen {z : ℝ × ℝ | 1 * z.1 + |z.2 - p.2| < 1 * p.1} :=
        isOpen_lt ((continuous_const.mul continuous_fst).add (continuous_snd.sub
          continuous_const).abs) continuous_const
      have hC_nhds : Wave1D.backwardLightCone 1 p.1 p.2 ∈ 𝓝[D_cl] q :=
        mem_nhdsWithin.2 ⟨_, hU_open, hqp.2, fun z hz ↦ ⟨(hD_cl.subset_Ici_prod hz.2).1, hz.1⟩⟩
      exact (((hu_cone p hp).2.1 q hqp).congr_of_eventuallyEq_of_mem
        (eventually_nhdsWithin_of_forall fun z hz ↦ (hagree p hp _ (hu_cone p hp) z hz).symm)
        hqp).mono_of_mem_nhdsWithin hC_nhds
    · intro q ⟨hq, hq0⟩; obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
      let C₀ := Wave1D.backwardLightCone 1 p.1 p.2 ∩ (Ioi 0 ×ˢ univ)
      have hC₀_open : IsOpen C₀ := Wave1D.isOpen_backwardLightCone_inter_Ioi 1 p.1 p.2
      have hev : uncurry u_cl =ᶠ[𝓝 q] uncurry (u_cone p hp) := by
        filter_upwards [hC₀_open.mem_nhds ⟨hqp, hq0⟩] with z hz
        exact (hagree p hp _ (hu_cone p hp) z hz.1).symm
      exact (((hu_cone p hp).2.2.1 q ⟨hqp, hq0⟩).congr_of_eventuallyEq_of_mem
        (hev.filter_mono nhdsWithin_le_nhds) ⟨hqp, hq0⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hC₀_open.mem_nhds ⟨hqp, hq0⟩))
    · intro x hx; obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
      have hxp' := hxp; rw [Wave1D.mem_backwardLightCone_iff, mul_zero, zero_add, one_mul] at hxp'
      have hev : (fun t ↦ u_cl t x) =ᶠ[𝓝[Ici 0] 0] fun t ↦ u_cone p hp t x :=
        mem_nhdsWithin.2 ⟨Iio (p.1 - |x - p.2|), isOpen_Iio, sub_pos.2 hxp'.2, fun t ⟨ht, ht0⟩ ↦
          (hagree p hp _ (hu_cone p hp) (t, x) ⟨ht0, by
            dsimp only; rw [one_mul, one_mul]; linarith [mem_Iio.1 ht]⟩).symm⟩
      have h0 := (hu_cone p hp).2.2.2.1 x hxp
      exact ⟨(hagree p hp _ (hu_cone p hp) (0, x) hxp).symm.trans h0.1,
        h0.2.congr_of_eventuallyEq hev (hagree p hp _ (hu_cone p hp) (0, x) hxp).symm⟩
    · intro q ⟨hq, hq0⟩; obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
      have hC₀_open := Wave1D.isOpen_backwardLightCone_inter_Ioi 1 p.1 p.2
      have hev_x : u_cl q.1 =ᶠ[𝓝 q.2] u_cone p hp q.1 := by
        filter_upwards [(hC₀_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds
          ⟨hqp, hq0⟩] with y hy; exact (hagree p hp _ (hu_cone p hp) (q.1, y) hy.1).symm
      have h_dt : deriv (fun r ↦ u_cl r q.2) =ᶠ[𝓝 q.1] deriv (fun r ↦ u_cone p hp r q.2) := by
        filter_upwards [(hC₀_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds
          ⟨hqp, hq0⟩] with s hs
        exact (Filter.EventuallyEq.deriv_eq (by
          filter_upwards [(hC₀_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds
            hs] with r hr; exact (hagree p hp _ (hu_cone p hp) (r, q.2) hr.1).symm))
      rw [h_dt.deriv_eq, hev_x.deriv_eq, hev_x.deriv.deriv_eq]
      exact (hu_cone p hp).2.2.2.2 q ⟨hqp, hq0⟩
  have hmax_cl : ∀ D' u', Wave1D.IsConeUnionDomain 1 D' → IsClassicalConeWaveSol α 1 D' f g u' →
      D' ⊆ D_cl ∧ ∀ q ∈ D', u' q.1 q.2 = u_cl q.1 q.2 := fun D' u' hD' hu' ↦
    ⟨fun q hq ↦ by
      rcases hD'.exists_cone hq with ⟨t₀, x₀, hqc, hsub⟩
      exact mem_iUnion₂.2 ⟨(t₀, x₀), ⟨(Wave1D.backwardLightCone_nonempty_iff zero_lt_one).1
        ⟨q, hqc⟩, u', hu'.mono hsub⟩, hqc⟩,
     fun q hq ↦ by
      rcases hD'.exists_cone hq with ⟨t₀, x₀, hqc, hsub⟩
      exact hagree (t₀, x₀) ⟨(Wave1D.backwardLightCone_nonempty_iff zero_lt_one).1 ⟨q, hqc⟩,
        u', hu'.mono hsub⟩ u' (hu'.mono hsub) q hqc⟩
  refine ⟨D_cl, u_cl, hD_cl, hsol_cl, hmax_cl, ?_⟩
  rcases Wave1D.eq_Ici_or_existsUnique_lipschitz_coneLifespanDomain zero_lt_one hD_cl with
    hglob | ⟨T, ⟨hT_pos, hT_lip, hD_eq⟩, _⟩
  · exact Or.inl ⟨hglob, isClassicalConeWaveSol_Ici_iff.1 (hglob ▸ hsol_cl)⟩
  · have hcone_sol := (isClassicalConeWaveSol_lifespanDomain_iff hT_pos
      (fun x y ↦ by simpa using hT_lip x y)).1 (hD_eq ▸ hsol_cl)
    exact Or.inr ⟨T, ⟨hD_eq, hcone_sol⟩, fun T' ⟨hD_eq', hcone'⟩ ↦
      coneLifespanDomain_eq_unique (isConeLifespanWaveSol_iff.1 hcone').1 hT_pos
        (hD_eq'.symm.trans hD_eq)⟩

/-- **General $(\alpha \in \mathbb{R}, \beta > 0)$ maximal classical dichotomy**: for any `α : ℝ`,
`0 < β`, `ContDiff ℝ 2 f`, and `ContDiff ℝ 1 g` (no boundedness assumed), there exist a maximal
speed-$\sqrt{\beta}$ cone-union domain `D_cl` and classical solution `u_cl` maximizing and
uniquely agreeing with every classical cone-union, slab, global, and cone-lifespan solution. -/
theorem exists_maximal_classical_coneLifespan_or_global (α : ℝ) {β : ℝ} (hβ : 0 < β)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ∃ D_cl : Set (ℝ × ℝ), ∃ u_cl : ℝ → ℝ → ℝ,
      Wave1D.IsConeUnionDomain (Real.sqrt β) D_cl ∧
      IsClassicalConeWaveSol α β D_cl f g u_cl ∧
      (∀ D' u', Wave1D.IsConeUnionDomain (Real.sqrt β) D' →
        IsClassicalConeWaveSol α β D' f g u' →
        D' ⊆ D_cl ∧ ∀ q ∈ D', u' q.1 q.2 = u_cl q.1 q.2) ∧
      (∀ T₀ u', IsCosmologicalWaveSolBefore α β T₀ f g u' →
        Ico 0 T₀ ×ˢ univ ⊆ D_cl ∧ ∀ t ∈ Ico 0 T₀, ∀ y, u' t y = u_cl t y) ∧
      (∀ u', IsGlobalCosmologicalWaveSol α β f g u' →
        D_cl = Ici 0 ×ˢ univ ∧ ∀ t ≥ 0, ∀ y, u' t y = u_cl t y) ∧
      (∀ T' u', IsConeLifespanWaveSol α β T' f g u' →
        Wave1D.coneLifespanDomain T' ⊆ D_cl ∧
          ∀ p ∈ Wave1D.coneLifespanDomain T', u' p.1 p.2 = u_cl p.1 p.2) ∧
      ((D_cl = Ici 0 ×ˢ univ ∧ IsGlobalCosmologicalWaveSol α β f g u_cl) ∨
        ∃! T : ℝ → ℝ, D_cl = Wave1D.coneLifespanDomain T ∧
          IsConeLifespanWaveSol α β T f g u_cl) := by
  set sβ := Real.sqrt β
  have hs_pos : 0 < sβ := Real.sqrt_pos.2 hβ
  have hs : sβ ≠ 0 := hs_pos.ne'
  have hsqrt_div : ∀ y : ℝ, Real.sqrt β * (y / sβ) = y := fun y ↦ mul_div_cancel₀ y hs
  obtain ⟨D_n, u_n, hDn_cone, hsol_n, hmax_n, hdich_n⟩ :=
    exists_maximal_coneUnion_classicalConeSol (α / β)
      (f := fun x ↦ f (Real.sqrt β * x)) (g := fun x ↦ g (Real.sqrt β * x))
      (hf.comp (contDiff_const.mul contDiff_id)) (hg.comp (contDiff_const.mul contDiff_id))
  let D_cl : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.1, p.2 / sβ)) ⁻¹' D_n
  let u_cl : ℝ → ℝ → ℝ := fun t y ↦ u_n t (y / sβ)
  have hpre_D : (fun p : ℝ × ℝ ↦ (p.1, sβ * p.2)) ⁻¹' D_cl = D_n := by
    ext ⟨_, x⟩; simp [D_cl, mul_div_cancel_left₀ x hs]
  have hD_cl_cone : Wave1D.IsConeUnionDomain sβ D_cl :=
    (isConeUnionDomain_rescale_iff hs_pos D_cl).2 (hpre_D.symm ▸ hDn_cone)
  have hsol_cl : IsClassicalConeWaveSol α β D_cl f g u_cl := by
    rw [← isClassicalConeWaveSol_scale_iff hβ, hpre_D,
      show (fun t x ↦ u_cl t (Real.sqrt β * x)) = u_n from by
        ext t x; simp only [u_cl]; rw [show Real.sqrt β = sβ from rfl, mul_div_cancel_left₀ x hs]]
    exact hsol_n
  have hmax_cl : ∀ D' u', Wave1D.IsConeUnionDomain sβ D' →
      IsClassicalConeWaveSol α β D' f g u' →
      D' ⊆ D_cl ∧ ∀ q ∈ D', u' q.1 q.2 = u_cl q.1 q.2 := fun D' u' hD' hu' ↦ by
    obtain ⟨hsub_n, heq_n⟩ := hmax_n _ (fun t x ↦ u' t (Real.sqrt β * x))
      ((isConeUnionDomain_rescale_iff hs_pos D').1 hD')
      ((isClassicalConeWaveSol_scale_iff hβ).2 hu')
    exact ⟨fun ⟨t, y⟩ hp ↦ hsub_n (by simpa [mul_div_cancel₀ y hs] using hp), fun ⟨t, y⟩ hp ↦ by
      have h1 := heq_n (t, y / sβ) (by simpa [mul_div_cancel₀ y hs] using hp)
      dsimp only at h1; simpa [u_cl, hsqrt_div y] using h1⟩
  refine ⟨D_cl, u_cl, hD_cl_cone, hsol_cl, hmax_cl, ?_, ?_, ?_, ?_⟩
  · intro T₀ u' h'
    have hT₀ : 0 < T₀ := (isCosmologicalWaveSolBefore_iff.1 h').1
    obtain ⟨hsub, heq⟩ := hmax_cl _ u' (isConeUnionDomain_Ico hs_pos hT₀)
      ((isClassicalConeWaveSol_Ico_iff hT₀).2 h')
    exact ⟨hsub, fun t ht y ↦ heq (t, y) ⟨ht, trivial⟩⟩
  · intro u' h'
    obtain ⟨hsub, heq⟩ := hmax_cl _ u' (Wave1D.isConeUnionDomain_global_witness hs_pos)
      (isClassicalConeWaveSol_Ici_iff.2 h')
    exact ⟨Subset.antisymm hD_cl_cone.subset_Ici_prod hsub,
      fun t ht y ↦ heq (t, y) ⟨ht, trivial⟩⟩
  · intro T' u' h'
    have hT' := isConeLifespanWaveSol_iff.1 h'
    exact hmax_cl _ u' (Wave1D.isConeUnionDomain_coneLifespanDomain hs_pos hT'.1 hT'.2.1)
      ((isClassicalConeWaveSol_lifespanDomain_iff hT'.1 hT'.2.1).2 h')
  · rcases hdich_n with ⟨hDn_glob, _⟩ | ⟨T_n, ⟨hDn_eq, hcone_n⟩, _⟩
    · left
      have hD_glob : D_cl = Ici 0 ×ˢ univ := by
        change (fun p : ℝ × ℝ ↦ (p.1, p.2 / sβ)) ⁻¹' D_n = Ici 0 ×ˢ univ
        rw [hDn_glob]; ext ⟨_, _⟩; simp
      exact ⟨hD_glob, isClassicalConeWaveSol_Ici_iff.1 (hD_glob ▸ hsol_cl)⟩
    · right
      have hcn := isConeLifespanWaveSol_iff.1 hcone_n
      let T : ℝ → ℝ := fun y ↦ T_n (y / sβ)
      have hT_pos : ∀ y, 0 < T y := fun y ↦ hcn.1 (y / sβ)
      have hT_lip : ∀ y₁ y₂, sβ * |T y₁ - T y₂| ≤ |y₁ - y₂| := fun y₁ y₂ ↦
        (mul_le_mul_of_nonneg_left (by simpa using hcn.2.1 (y₁ / sβ) (y₂ / sβ))
          hs_pos.le).trans_eq (by rw [← sub_div, abs_div, abs_of_pos hs_pos, mul_div_cancel₀ _ hs])
      have hD_eq : D_cl = Wave1D.coneLifespanDomain T := by
        change (fun p : ℝ × ℝ ↦ (p.1, p.2 / sβ)) ⁻¹' D_n = Wave1D.coneLifespanDomain T
        rw [hDn_eq]; ext ⟨_, _⟩; simp [T]
      exact ⟨T, ⟨hD_eq, (isClassicalConeWaveSol_lifespanDomain_iff hT_pos hT_lip).1
        (hD_eq ▸ hsol_cl)⟩, fun T' ⟨hD_eq', hcone'⟩ ↦
        coneLifespanDomain_eq_unique (isConeLifespanWaveSol_iff.1 hcone').1 hT_pos
          (hD_eq'.symm.trans hD_eq)⟩

/-- **General mild cone-lifespan blowup specialization
(`exists_maximal_mild_coneLifespan_of_pos_generalEdgeWaveMoment`)**: for any `α > 0`, `β > 0`,
$0 < Y_0 < Y$, and locally $C^1 \times C^0$ initial data `(f, g)` supported in `[-Y, Y]` with
positive integrated `generalEdgeWaveMoment` on `[Y₀, Y]`, the maximal speed-$\sqrt{\beta}$
mild cone-union solution `(D, u, v)` strictly selects the finite cone-lifespan case with a
unique $(1 / \sqrt{\beta})$-Lipschitz lifespan profile `T` dipping below the rescaled
`mTypeBlowupHorizon` at some `y₀` and satisfying the cone-Lipschitz upper bound everywhere. -/
theorem exists_maximal_mild_coneLifespan_of_pos_generalEdgeWaveMoment
    {α β Y₀ Y : ℝ} {f f' g : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf_deriv : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f') (hg : Continuous g)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) :
    ∃ D : Set (ℝ × ℝ), ∃ u v : ℝ → ℝ → ℝ,
      Wave1D.IsConeUnionDomain (Real.sqrt β) D ∧
      IsNormalizedMildWaveSolOn (α / β)
        ((fun p : ℝ × ℝ ↦ (p.1, Real.sqrt β * p.2)) ⁻¹' D)
        (fun x ↦ f (Real.sqrt β * x)) (fun x ↦ g (Real.sqrt β * x))
        (fun t x ↦ u t (Real.sqrt β * x)) v ∧
      (∀ T₀ u', IsMildCosmologicalWaveSolBefore α β T₀ f g u' →
        Ico 0 T₀ ×ˢ univ ⊆ D ∧ ∀ t ∈ Ico 0 T₀, ∀ y, u' t y = u t y) ∧
      (∀ T' u', IsMildConeLifespanWaveSol α β T' f g u' →
        Wave1D.coneLifespanDomain T' ⊆ D ∧
          ∀ p ∈ Wave1D.coneLifespanDomain T', u' p.1 p.2 = u p.1 p.2) ∧
      ∃! T : ℝ → ℝ,
        (∀ x, 0 < T x) ∧ (∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y|) ∧
        D = Wave1D.coneLifespanDomain T ∧ IsMildConeLifespanWaveSol α β T f g u ∧
        ∃ y₀ : ℝ,
          T y₀ < mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
            ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) ∧
          ∀ y : ℝ, T y < mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
            ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) +
            |y - y₀| / Real.sqrt β := by
  obtain ⟨D, u, v, hD_cone, hm_pre, hslab, _, hcone_max, hdich⟩ :=
    exists_maximal_mild_coneLifespan_or_global α hβ hf_deriv hf' hg
  refine ⟨D, u, v, hD_cone, hm_pre, hslab, hcone_max, ?_⟩
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  let TStar : ℝ := mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
    ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
  rcases hdich with hD_glob | ⟨T, ⟨hT_pos, hT_lip, hD_eq, hm_cone⟩, hT_uniq⟩
  · have hs : Real.sqrt β ≠ 0 := hs_pos.ne'
    have hpre_eq : (fun p : ℝ × ℝ ↦ (p.1, Real.sqrt β * p.2)) ⁻¹' D = Ici 0 ×ˢ univ := by
      rw [hD_glob]; ext ⟨_, _⟩; simp
    have hm_slab : IsNormalizedMildWaveSolOn (α / β) (Ico 0 TStar ×ˢ univ)
        (fun x ↦ f (Real.sqrt β * x)) (fun x ↦ g (Real.sqrt β * x))
        (fun t x ↦ u t (Real.sqrt β * x)) v :=
      (hpre_eq ▸ hm_pre).mono (prod_mono Ico_subset_Ici_self Subset.rfl)
        fun ⟨t, _⟩ ⟨ht, _⟩ ⟨s, _⟩ ⟨hs0, hst, _⟩ ↦ ⟨⟨hs0, hst.trans_lt ht.2⟩, trivial⟩
    have hm_one := isNormalizedMildWaveSolOn_one_mul (α / β) hm_slab
    have hf_supp_s : ∀ x, Y / Real.sqrt β ≤ |x| → (α / β) * f (Real.sqrt β * x) = 0 :=
      fun x hx ↦ by
        have hy : Y ≤ |Real.sqrt β * x| := by
          rw [abs_mul, abs_of_pos hs_pos]
          exact (div_le_iff₀' hs_pos).1 hx
        rw [hf_supp _ hy, mul_zero]
    have hg_supp_s : ∀ x, Y / Real.sqrt β ≤ |x| → (α / β) * g (Real.sqrt β * x) = 0 :=
      fun x hx ↦ by
        have hy : Y ≤ |Real.sqrt β * x| := by
          rw [abs_mul, abs_of_pos hs_pos]
          exact (div_le_iff₀' hs_pos).1 hx
        rw [hg_supp _ hy, mul_zero]
    have hg_loc_s : LocallyIntegrable (fun x ↦ (α / β) * g (Real.sqrt β * x)) volume :=
      (continuous_const.mul (hg.comp (continuous_const.mul continuous_id))).locallyIntegrable
    have hI_eq :
        (∫ x in (Y₀ / Real.sqrt β)..(Y / Real.sqrt β),
          edgeWaveMoment (fun x ↦ (α / β) * f (Real.sqrt β * x))
            (fun x ↦ (α / β) * g (Real.sqrt β * x)) (Y / Real.sqrt β) x) =
          (α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y := by
      have hpt : ∀ x : ℝ,
          edgeWaveMoment (fun x ↦ (α / β) * f (Real.sqrt β * x))
              (fun x ↦ (α / β) * g (Real.sqrt β * x)) (Y / Real.sqrt β) x =
            (α / β) * generalEdgeWaveMoment β f g Y (Real.sqrt β * x) := fun x ↦ by
        rw [edgeWaveMoment_def, generalEdgeWaveMoment_def, intervalIntegral.integral_const_mul,
          integral_comp_mul_left (fun y ↦ g y) hs, mul_div_cancel₀ Y hs, smul_eq_mul]
        field_simp
      simp_rw [hpt]
      rw [intervalIntegral.integral_const_mul,
        integral_comp_mul_left (fun y ↦ generalEdgeWaveMoment β f g Y y) hs,
        mul_div_cancel₀ Y₀ hs, mul_div_cancel₀ Y hs, smul_eq_mul]
      ring
    have hε : 0 < ∫ x in (Y₀ / Real.sqrt β)..(Y / Real.sqrt β),
        edgeWaveMoment (fun x ↦ (α / β) * f (Real.sqrt β * x))
          (fun x ↦ (α / β) * g (Real.sqrt β * x)) (Y / Real.sqrt β) x := by
      rw [hI_eq]; positivity
    have hlt := lifespan_lt_mTypeBlowupHorizon_of_isNormalizedMild (div_pos hY₀ hs_pos)
      (div_lt_div_of_pos_right hY hs_pos) hf_supp_s hg_supp_s hg_loc_s hε hm_one
    rw [hI_eq] at hlt
    exact False.elim (lt_irrefl TStar hlt)
  · obtain ⟨y₀, hy₀⟩ := exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol_general
      hα hβ hY₀ hY hf_supp hg_supp hg.locallyIntegrable hI hm_cone
    have hy₀' : T y₀ < TStar := hy₀
    have hbound : ∀ y : ℝ, T y < TStar + |y - y₀| / Real.sqrt β := fun y ↦ by
      have hsub : T y - T y₀ ≤ |y - y₀| / Real.sqrt β :=
        (le_div_iff₀' hs_pos).2
          ((mul_le_mul_of_nonneg_left (le_abs_self _) hs_pos.le).trans (hT_lip y y₀))
      linarith
    exact ⟨T, ⟨hT_pos, hT_lip, hD_eq, hm_cone, y₀, hy₀, hbound⟩,
      fun T' ⟨hT'_pos, hT'_lip, hD_eq', hm_cone', _⟩ ↦
        hT_uniq T' ⟨hT'_pos, hT'_lip, hD_eq', hm_cone'⟩⟩

/-- **General classical cone-lifespan blowup specialization
(`exists_maximal_classical_coneLifespan_of_pos_generalEdgeWaveMoment`)**: for any `α > 0`,
`β > 0`, $0 < Y_0 < Y$, and $C^2 \times C^1$ initial data `(f, g)` supported in `[-Y, Y]` with
positive integrated `generalEdgeWaveMoment` on `[Y₀, Y]`, the maximal speed-$\sqrt{\beta}$
classical cone-union solution `(D_cl, u_cl)` strictly selects the finite cone-lifespan case
with a unique $(1 / \sqrt{\beta})$-Lipschitz lifespan profile `T` dipping below the rescaled
`mTypeBlowupHorizon` at some `y₀` and satisfying the cone-Lipschitz upper bound everywhere. -/
theorem exists_maximal_classical_coneLifespan_of_pos_generalEdgeWaveMoment
    {α β Y₀ Y : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) :
    ∃ D_cl : Set (ℝ × ℝ), ∃ u_cl : ℝ → ℝ → ℝ,
      Wave1D.IsConeUnionDomain (Real.sqrt β) D_cl ∧
      IsClassicalConeWaveSol α β D_cl f g u_cl ∧
      (∀ D' u', Wave1D.IsConeUnionDomain (Real.sqrt β) D' →
        IsClassicalConeWaveSol α β D' f g u' →
        D' ⊆ D_cl ∧ ∀ q ∈ D', u' q.1 q.2 = u_cl q.1 q.2) ∧
      ∃! T : ℝ → ℝ, D_cl = Wave1D.coneLifespanDomain T ∧
        IsConeLifespanWaveSol α β T f g u_cl ∧
        ∃ y₀ : ℝ,
          T y₀ < mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
            ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) ∧
          ∀ y : ℝ, T y < mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
            ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) +
            |y - y₀| / Real.sqrt β := by
  obtain ⟨D_cl, u_cl, hD_cone, hsol, hmax, _, _, _, hdich⟩ :=
    exists_maximal_classical_coneLifespan_or_global α hβ hf hg
  refine ⟨D_cl, u_cl, hD_cone, hsol, hmax, ?_⟩
  rcases hdich with ⟨_, hglob⟩ | ⟨T, ⟨hD_eq, hcone⟩, hT_uniq⟩
  · exact False.elim (not_isGlobalCosmologicalWaveSol_of_pos_generalEdgeWaveMoment
      hα hβ hY₀ hY hf_supp hg_supp hI ⟨u_cl, hglob⟩)
  · obtain ⟨y₀, hy₀⟩ := exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol_general
      hα hβ hY₀ hY hf_supp hg_supp hI hcone
    have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
    let TStar : ℝ := mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
      ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
    have hy₀' : T y₀ < TStar := hy₀
    have hT_lip := (isConeLifespanWaveSol_iff.1 hcone).2.1
    have hbound : ∀ y : ℝ, T y < TStar + |y - y₀| / Real.sqrt β := fun y ↦ by
      have hsub : T y - T y₀ ≤ |y - y₀| / Real.sqrt β :=
        (le_div_iff₀' hs_pos).2
          ((mul_le_mul_of_nonneg_left (le_abs_self _) hs_pos.le).trans (hT_lip y y₀))
      linarith
    exact ⟨T, ⟨hD_eq, hcone, y₀, hy₀, hbound⟩,
      fun T' ⟨hD_eq', hcone', _⟩ ↦ hT_uniq T' ⟨hD_eq', hcone'⟩⟩

/-- **Blowup specialization (`exists_maximal_classical_coneLifespan_compactGaussianBump`)**:
for any `α > 0`, `β > 0`, and Cauchy data `(0, compactGaussianBump)`, the maximal classical
cone-union solution `(D_cl, u_cl)` strictly selects the finite cone-lifespan case (ii) with a
unique $(1 / \sqrt{\beta})$-Lipschitz lifespan profile `T` dipping strictly below the rescaled
`mTypeBlowupHorizon`. -/
theorem exists_maximal_classical_coneLifespan_compactGaussianBump {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    ∃ D_cl : Set (ℝ × ℝ), ∃ u_cl : ℝ → ℝ → ℝ,
      Wave1D.IsConeUnionDomain (Real.sqrt β) D_cl ∧
      IsClassicalConeWaveSol α β D_cl 0 compactGaussianBump u_cl ∧
      (∀ D' u', Wave1D.IsConeUnionDomain (Real.sqrt β) D' →
        IsClassicalConeWaveSol α β D' 0 compactGaussianBump u' →
        D' ⊆ D_cl ∧ ∀ q ∈ D', u' q.1 q.2 = u_cl q.1 q.2) ∧
      ∃! T : ℝ → ℝ, D_cl = Wave1D.coneLifespanDomain T ∧
        IsConeLifespanWaveSol α β T 0 compactGaussianBump u_cl ∧
        ∃ y : ℝ, T y < mTypeBlowupHorizon ((1 / 8 : ℝ) / Real.sqrt β) (1 / Real.sqrt β)
          ((α / (β * Real.sqrt β)) *
            ∫ z in (1 / 8 : ℝ)..1, generalEdgeWaveMoment β 0 compactGaussianBump 1 z) := by
  obtain ⟨D_cl, u_cl, hD_cone, hsol, hmax, _, _, _, hdich⟩ :=
    exists_maximal_classical_coneLifespan_or_global α hβ
      (contDiff_const : ContDiff ℝ 2 (0 : ℝ → ℝ)) (contDiff_compactGaussianBump.of_le (by simp))
  refine ⟨D_cl, u_cl, hD_cone, hsol, hmax, ?_⟩
  rcases hdich with ⟨_, hglob⟩ | ⟨T, ⟨hD_eq, hcone⟩, hT_uniq⟩
  · exact False.elim ((not_isGlobalCosmologicalWaveSol_compactGaussianBump hα hβ).2.2
      ⟨u_cl, hglob⟩)
  · have hI := (not_isGlobalCosmologicalWaveSol_compactGaussianBump hα hβ).2.1
    have hlt := exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol_general
      hα hβ (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)
      (fun _ _ ↦ rfl) compactGaussianBump_eq_zero_of_one_le_abs hI hcone
    exact ⟨T, ⟨hD_eq, hcone, hlt⟩, fun T' ⟨hD_eq', hcone', _⟩ ↦ hT_uniq T' ⟨hD_eq', hcone'⟩⟩

end MaximalConeUnionDichotomy

end Papers.arxiv_2205_01055

end

end
