module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Jack M. Hughes, Stefanie
   Sonner, Hermann J. Eberl, Jack D. Dockery, "Travelling waves in a PDE-ODE coupled system with
   nonlinear diffusion", arXiv:2202.07748, https://arxiv.org/abs/2202.07748. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07748.PhasePlane

/-!
# Interior Phase-Plane Orbit Classification

Forward and backward trajectory classification inside `phaseRect` starting from an interior
point $(m_0, s_0) \in (0, 1) \times (s_{-\infty}, 1)$ for Mitra, Hughes, Sonner, Eberl, and
Dockery (`arXiv:2202.07748`, Sections 3.1--3.3).

## Main declarations

* `Papers.arxiv_2202_07748.phaseOrbit_m_pos_of_Ioo_S`
* `Papers.arxiv_2202_07748.phaseOrbit_ne_eqm_of_ne`
* `Papers.arxiv_2202_07748.phaseOrbit_snd_strictMono_of_interior`
* `Papers.arxiv_2202_07748.interior_orbit_forward`
* `Papers.arxiv_2202_07748.interior_orbit_backward`

## Source correspondence

- `ms.tex`:
  - Section 3.1--3.2: strict monotonicity of $S$,
    non-collision with equilibria, and exact domain/positivity/exit dichotomies from interior
    initial data.

## Formalization Notes

None in this module.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2202_07748

section InteriorOrbits

/-- Positivity of $M(\tau)$ on an open time interval inside `phaseOrbitDom` where
$S(\tau) \in (s_{-\infty}, 1)$. -/
lemma phaseOrbit_m_pos_of_Ioo_S {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {p₀ : ℝ × ℝ} {u₁ u₂ : ℝ} (hsub : Icc u₁ u₂ ⊆ phaseOrbitDom D f lam γ v p₀)
    (hS : ∀ τ ∈ Ioo u₁ u₂, (phaseOrbit D f lam γ v p₀ τ).2 ∈ Ioo (sMinusInf f lam) 1)
    {τ : ℝ} (hτ : τ ∈ Ioo u₁ u₂) : 0 < (phaseOrbit D f lam γ v p₀ τ).1 := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  by_contra hle
  have hm0 : (phaseOrbit D f lam γ v p₀ τ).1 = 0 :=
    le_antisymm (not_lt.mp hle) (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect
      (hsub (Ioo_subset_Icc_self hτ)))).1.1
  have hxt := ((phaseOrbit_hasDerivWithinAt hD hf (hsub (Ioo_subset_Icc_self hτ))).mono
    hsub).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  have hd1 : HasDerivAt (fun t ↦ (phaseOrbit D f lam γ v p₀ t).1)
      (v * ell f lam γ (phaseOrbit D f lam γ v p₀ τ).2) τ := by
    refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hxt).congr_deriv ?_
    change (geField D f lam γ v (phaseOrbit D f lam γ v p₀ τ)).1 = _
    rw [← Prod.eta (phaseOrbit D f lam γ v p₀ τ), geField_apply,
      ellExt_eq_ell f lam γ (hS τ hτ).2.le, hm0, sub_zero]
  obtain ⟨u, ⟨hu_sl, hu_gt⟩, hu_lt⟩ := (((hasDerivAt_iff_tendsto_slope.mp hd1).mono_left
    (nhdsWithin_mono τ fun _ (hu : _ ∈ Iio τ) ↦ ne_of_lt hu)).eventually
      (Ioi_mem_nhds (mul_pos hv (hf.ell_pos_on_Ioo hγ _ (hS τ hτ))))
      |>.and (Ioo_mem_nhdsLT hτ.1) |>.and self_mem_nhdsWithin).exists
  rw [slope_def_field, hm0, sub_zero, lt_div_iff_of_neg (sub_neg.mpr hu_lt)] at hu_sl
  linarith [(mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect
    (hsub ⟨hu_gt.1.le, hu_gt.2.le.trans hτ.2.le⟩))).1.1,
    show (phaseOrbit D f lam γ v p₀ u).1 < 0 by nlinarith [sub_neg.mpr hu_lt]]

/-- A trajectory starting away from the equilibria $(0, s_{-\infty})$ and $(0, 1)$ never
reaches either equilibrium in finite time. -/
lemma phaseOrbit_ne_eqm_of_ne {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {p₀ c : ℝ × ℝ} (hp₀_rect : p₀ ∈ phaseRect (sMinusInf f lam))
    (hc : c = (0, sMinusInf f lam) ∨ c = (0, 1)) (hne : p₀ ≠ c)
    {t₀ : ℝ} (ht₀ : t₀ ∈ phaseOrbitDom D f lam γ v p₀) :
    phaseOrbit D f lam γ v p₀ t₀ ≠ c := by
  intro heq
  have hc_rect : c ∈ phaseRect (sMinusInf f lam) := by
    rcases hc with rfl | rfl
    · exact mem_phaseRect_iff.mpr
        ⟨⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, hf.sMinusInf_mem_Ioo_one.2.le⟩⟩
    · exact mem_phaseRect_iff.mpr
        ⟨⟨le_rfl, zero_lt_one⟩, ⟨hf.sMinusInf_mem_Ioo_one.2.le, le_rfl⟩⟩
  let u₁ := min t₀ 0; let u₂ := max t₀ 0
  have hsub : Icc u₁ u₂ ⊆ phaseOrbitDom D f lam γ v p₀ := fun t ht ↦ by
    rcases le_total t₀ 0 with h | h
    · refine convex_phaseOrbitDom.segment_subset ht₀ (zero_mem_phaseOrbitDom hp₀_rect) ?_
      rw [segment_eq_Icc h]
      exact ⟨min_eq_left h ▸ ht.1, max_eq_right h ▸ ht.2⟩
    · refine convex_phaseOrbitDom.segment_subset (zero_mem_phaseOrbitDom hp₀_rect) ht₀ ?_
      rw [segment_eq_Icc h]
      exact ⟨min_eq_right h ▸ ht.1, max_eq_left h ▸ ht.2⟩
  have hsol : ODE.IsLocalODESolIcc (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) u₁ u₂
      (phaseOrbit D f lam γ v p₀) :=
    ⟨min_le_max, fun t ht ↦ let h := mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hsub ht))
      ⟨h.1.2, hf.sMinusInf_mem_Ioo.1.trans_le h.2.1⟩,
     fun t ht ↦ (phaseOrbit_hasDerivWithinAt hD hf (hsub ht)).mono hsub⟩
  have hc_sol : ODE.IsLocalODESolIcc (geField D f lam γ v) (Iio 1 ×ˢ Ioi 0) u₁ u₂ (fun _ ↦ c) :=
    ⟨min_le_max, fun _ _ ↦ ⟨(mem_phaseRect_iff.mp hc_rect).1.2,
      hf.sMinusInf_mem_Ioo.1.trans_le (mem_phaseRect_iff.mp hc_rect).2.1⟩,
     fun t _ ↦ ((geField_eq_zero_iff hD hf hreg hv hc_rect).mpr hc) ▸
       hasDerivWithinAt_const t (Icc u₁ u₂) c⟩
  have hLip := locallyLipschitzOn_geField hD hf.base lam γ v
  have hcon := ODE.eqOn_Icc_of_locallyLipschitzOn_mem hLip hsol hc_sol
    ⟨min_le_left _ _, le_max_left _ _⟩ heq ⟨min_le_right _ _, le_max_right _ _⟩
  rw [phaseOrbit_zero hD hf hp₀_rect] at hcon
  exact hne hcon

/-- Strict monotonicity of $S(\tau)$ along a convex subinterval $K \subseteq
\mathrm{dom}(M, S)$ whenever $M(\tau) > 0$ on $\mathrm{int}(K)$. -/
lemma phaseOrbit_snd_strictMono_of_interior {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hv : 0 < v)
    {p₀ : ℝ × ℝ} {K : Set ℝ} (hK : Convex ℝ K) (hsub : K ⊆ phaseOrbitDom D f lam γ v p₀)
    (hm_pos : ∀ τ ∈ interior K, 0 < (phaseOrbit D f lam γ v p₀ τ).1) :
    StrictMonoOn (fun τ ↦ (phaseOrbit D f lam γ v p₀ τ).2) K :=
  strictMonoOn_of_deriv_pos hK (fun τ hτ ↦
    continuous_snd.continuousAt.comp_continuousWithinAt
      ((phaseOrbit_hasDerivWithinAt hD hf (hsub hτ)).continuousWithinAt.mono hsub)) fun τ hτ ↦ by
    have hxt := ((phaseOrbit_hasDerivWithinAt hD hf (hsub (interior_subset hτ))).mono
      hsub).hasDerivAt (mem_interior_iff_mem_nhds.mp hτ)
    have hd : HasDerivAt (fun t ↦ (phaseOrbit D f lam γ v p₀ t).2)
        (geField D f lam γ v (phaseOrbit D f lam γ v p₀ τ)).2 τ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hxt).congr_deriv rfl
    have hrect := mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hsub (interior_subset hτ)))
    rw [hd.deriv, ← Prod.eta (phaseOrbit D f lam γ v p₀ τ), geField_apply,
      fExt_of_le_one f hrect.2.2, dExt_of_pos D (hm_pos τ hτ)]
    exact mul_pos (mul_pos (mul_pos (div_pos hγ hv)
      (hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1.trans_le hrect.2.1, hrect.2.2⟩)) (hm_pos τ hτ))
      (hD.pos _ ⟨hm_pos τ hτ, hrect.1.2⟩)

/-- Forward-time classification of the phase-plane orbit from an interior initial point
`p₀ ∈ (0, 1) × (s_{-∞}, 1)`. -/
theorem interior_orbit_forward {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {p₀ : ℝ × ℝ} (hp₀_m : p₀.1 ∈ Ioo 0 1)
    (hp₀_s : p₀.2 ∈ Ioo (sMinusInf f lam) 1) :
    let J := phaseOrbitDom D f lam γ v p₀
    let orb := phaseOrbit D f lam γ v p₀
    StrictMonoOn (fun τ ↦ (orb τ).2) (J ∩ Ici 0) ∧
    (∀ s ∈ Ico p₀.2 1, ∃ τ ∈ J ∩ Ici 0, (orb τ).2 = s ∧ (orb τ).1 ∈ Ioo 0 1 ∧
      (∀ t ∈ Icc 0 τ, t ∈ J ∧ (orb t).1 ∈ Ioo 0 1 ∧ (orb t).2 ∈ Icc p₀.2 s)) ∧
    ((∃ τ₁ > (0 : ℝ), J ∩ Ici 0 = Icc 0 τ₁ ∧ (orb τ₁).2 = 1 ∧ (orb τ₁).1 ∈ Ioo 0 1) ∨
      (Ici 0 ⊆ J ∧ Tendsto orb atTop (𝓝 (0, 1)) ∧
        ∀ τ ≥ (0 : ℝ), (orb τ).1 ∈ Ioo 0 1 ∧ (orb τ).2 ∈ Ico p₀.2 1)) := by
  intro J orb
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hp₀ : p₀ ∈ phaseRect (sMinusInf f lam) :=
    mem_phaseRect_iff.mpr ⟨⟨hp₀_m.1.le, hp₀_m.2⟩, ⟨hp₀_s.1.le, hp₀_s.2.le⟩⟩
  have hp₀_ne : p₀ ≠ (0, sMinusInf f lam) ∧ p₀ ≠ (0, 1) :=
    ⟨fun h ↦ hp₀_m.1.ne' (congrArg Prod.fst h), fun h ↦ hp₀_m.1.ne' (congrArg Prod.fst h)⟩
  rcases lemma_orbit_exists_forward hD hf hreg hv hp₀ hp₀_ne with
    ⟨τ₁, hτ₁_le, hτ₁_dom, hτ₁_s1, hτ₁_lt1, hτ₁_moo⟩ | ⟨hIci_sub, hlim⟩
  · have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁_le fun h0 ↦
      hp₀_s.2.ne (by rw [← hτ₁_s1, ← h0, phaseOrbit_zero hD hf hp₀])
    have hτ₁_sub : Icc 0 τ₁ ⊆ J := by
      have h := convex_phaseOrbitDom.segment_subset (zero_mem_phaseOrbitDom hp₀) hτ₁_dom
      rwa [segment_eq_Icc hτ₁_pos.le] at h
    have hm_pos_all : ∀ τ ∈ Ico 0 τ₁, (orb τ).1 ∈ Ioo 0 1 := fun τ hτ ↦
      (eq_or_lt_of_le hτ.1).elim (fun h0 ↦ h0 ▸ by
        simpa [orb, phaseOrbit_zero hD hf hp₀] using hp₀_m) fun hpos ↦ hτ₁_moo τ ⟨hpos, hτ.2⟩
    have hm1_oo : (orb τ₁).1 ∈ Ioo 0 1 := by
      have hrect1 := mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect hτ₁_dom)
      exact ⟨lt_of_le_of_ne hrect1.1.1 fun h0 ↦
        phaseOrbit_ne_eqm_of_ne hD hf hreg hv hp₀ (Or.inr rfl) hp₀_ne.2 hτ₁_dom
          (Prod.ext h0.symm hτ₁_s1), hrect1.1.2⟩
    have h_max : ∀ τ ∈ J ∩ Ici 0, τ ≤ τ₁ := fun τ ⟨hτJ, hτ0⟩ ↦ by
      by_contra hgt; push Not at hgt
      have hτ_sub : Icc 0 τ ⊆ J := by
        have h := convex_phaseOrbitDom.segment_subset (zero_mem_phaseOrbitDom hp₀) hτJ
        rwa [segment_eq_Icc hτ0] at h
      have hxt := ((phaseOrbit_hasDerivWithinAt hD hf hτ₁_dom).mono hτ_sub).hasDerivAt
        (Icc_mem_nhds hτ₁_pos hgt)
      have hdS : HasDerivAt (fun t ↦ (orb t).2)
          ((γ / v) * f 1 * (orb τ₁).1 * D (orb τ₁).1) τ₁ := by
        refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ₁ hxt).congr_deriv ?_
        change (geField D f lam γ v (orb τ₁)).2 = _
        rw [← Prod.eta (orb τ₁), geField_apply, hτ₁_s1, fExt_of_le_one f le_rfl,
          dExt_of_pos D hm1_oo.1]
      have hdS_pos : 0 < (γ / v) * f 1 * (orb τ₁).1 * D (orb τ₁).1 :=
        mul_pos (mul_pos (mul_pos (div_pos hγ hv) (hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩))
          hm1_oo.1) (hD.pos _ hm1_oo)
      obtain ⟨u, ⟨hu_sl, hu_lt⟩, hu_gt⟩ := (((hasDerivAt_iff_tendsto_slope.mp hdS).mono_left
        (nhdsWithin_mono τ₁ fun _ (hu : _ ∈ Ioi τ₁) ↦ ne_of_gt hu)).eventually
          (Ioi_mem_nhds hdS_pos) |>.and (Ioo_mem_nhdsGT hgt) |>.and self_mem_nhdsWithin).exists
      rw [slope_def_field, hτ₁_s1, lt_div_iff₀ (sub_pos.mpr hu_gt)] at hu_sl
      linarith [(mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect
        (hτ_sub ⟨hτ₁_pos.le.trans hu_gt.le, hu_lt.2.le⟩))).2.2]
    have hJ_eq : J ∩ Ici 0 = Icc 0 τ₁ :=
      Subset.antisymm (fun τ hτ ↦ ⟨hτ.2, h_max τ hτ⟩) (fun τ hτ ↦ ⟨hτ₁_sub hτ, hτ.1⟩)
    have hS_strict : StrictMonoOn (fun τ ↦ (orb τ).2) (J ∩ Ici 0) := by
      rw [hJ_eq]
      exact phaseOrbit_snd_strictMono_of_interior hD hf hγ hv (convex_Icc 0 τ₁) hτ₁_sub
        fun τ hτ ↦ by rw [interior_Icc] at hτ; exact (hτ₁_moo τ hτ).1
    refine ⟨hS_strict, fun s hs ↦ ?_, Or.inl ⟨τ₁, hτ₁_pos, hJ_eq, hτ₁_s1, hm1_oo⟩⟩
    have hc2 : ContinuousOn (fun τ ↦ (orb τ).2) (Icc 0 τ₁) := fun τ hτ ↦
      continuous_snd.continuousAt.comp_continuousWithinAt
        ((phaseOrbit_hasDerivWithinAt hD hf (hτ₁_sub hτ)).continuousWithinAt.mono hτ₁_sub)
    obtain ⟨τ, hτ, hSτ⟩ := intermediate_value_Icc hτ₁_pos.le hc2
      (by simp only [orb, phaseOrbit_zero hD hf hp₀, hτ₁_s1]; exact ⟨hs.1, hs.2.le⟩)
    have hτ_lt : τ < τ₁ := lt_of_le_of_ne hτ.2 fun h ↦ hs.2.ne (hSτ.symm.trans (h ▸ hτ₁_s1))
    refine ⟨τ, hJ_eq ▸ hτ, hSτ, hm_pos_all τ ⟨hτ.1, hτ_lt⟩, fun t ht ↦
      ⟨hτ₁_sub ⟨ht.1, ht.2.trans hτ.2⟩, hm_pos_all t ⟨ht.1, ht.2.trans_lt hτ_lt⟩, ?_, ?_⟩⟩
    · simpa only [orb, phaseOrbit_zero hD hf hp₀] using
        hS_strict.monotoneOn (hJ_eq ▸ ⟨le_rfl, hτ₁_pos.le⟩)
          (hJ_eq ▸ ⟨ht.1, ht.2.trans hτ.2⟩) ht.1
    · exact hSτ ▸ hS_strict.monotoneOn (hJ_eq ▸ ⟨ht.1, ht.2.trans hτ.2⟩) (hJ_eq ▸ hτ) ht.2
  · have hS_mono : MonotoneOn (fun τ ↦ (orb τ).2) (Ici 0) := monotoneOn_of_deriv_nonneg
      (convex_Ici 0) (fun t ht ↦ continuous_snd.continuousAt.comp_continuousWithinAt
        ((phaseOrbit_hasDerivWithinAt hD hf (hIci_sub ht)).continuousWithinAt.mono hIci_sub))
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        have hxt := ((phaseOrbit_hasDerivWithinAt hD hf (hIci_sub ht.le)).mono
          hIci_sub).hasDerivAt (Ici_mem_nhds ht)
        have hd : HasDerivAt (fun τ ↦ (orb τ).2) (geField D f lam γ v (orb t)).2 t :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).congr_deriv rfl
        exact hd.differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        have hxt := ((phaseOrbit_hasDerivWithinAt hD hf (hIci_sub ht.le)).mono hIci_sub).hasDerivAt
          (Ici_mem_nhds ht)
        have hd : HasDerivAt (fun τ ↦ (orb τ).2) (geField D f lam γ v (orb t)).2 t :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).congr_deriv rfl
        have hrect := mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIci_sub ht.le))
        rw [hd.deriv, ← Prod.eta (orb t), geField_apply, fExt_of_le_one f hrect.2.2]
        exact mul_nonneg (mul_nonneg (mul_pos (div_pos hγ hv)
          (hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1.trans_le hrect.2.1, hrect.2.2⟩)).le hrect.1.1)
          (hD.dExt_nonneg hrect.1.2)
    have hS_lt1 : ∀ τ ≥ (0 : ℝ), (orb τ).2 < 1 := fun τ hτ ↦ by
      by_contra hge
      have hs1 : (orb τ).2 = 1 :=
        le_antisymm (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIci_sub hτ))).2.2
          (not_lt.mp hge)
      have hs_const : ∀ t ≥ τ, (orb t).2 = 1 := fun t ht ↦ le_antisymm
        (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIci_sub (hτ.trans ht)))).2.2
        (hs1 ▸ hS_mono hτ (hτ.trans ht) ht)
      have hdS_0 : deriv (fun t ↦ (orb t).2) (τ + 1) = 0 :=
        ((hasDerivAt_const (τ + 1) (1 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
          (Ioi_mem_nhds (by linarith : τ < τ + 1)) fun t ht ↦ hs_const t ht.le)).deriv
      have hτ1_mem : τ + 1 ∈ Ici (0 : ℝ) := by change (0 : ℝ) ≤ τ + 1; linarith
      have hxt := ((phaseOrbit_hasDerivWithinAt hD hf (hIci_sub hτ1_mem)).mono
        hIci_sub).hasDerivAt (Ici_mem_nhds (by change (0 : ℝ) < τ + 1; linarith))
      have hrect := mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIci_sub hτ1_mem))
      have hm0 : (orb (τ + 1)).1 = 0 := by
        by_contra hm_ne
        have hm_pos : 0 < (orb (τ + 1)).1 := lt_of_le_of_ne hrect.1.1 (Ne.symm hm_ne)
        have hd : HasDerivAt (fun t ↦ (orb t).2) (geField D f lam γ v (orb (τ + 1))).2 (τ + 1) :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (τ + 1) hxt).congr_deriv rfl
        have hdeq := hd.deriv
        rw [hdS_0, ← Prod.eta (orb (τ + 1)), geField_apply, fExt_of_le_one f hrect.2.2,
          dExt_of_pos D hm_pos] at hdeq
        have hf_pos := hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1.trans_le hrect.2.1, hrect.2.2⟩
        linarith [mul_pos (mul_pos (mul_pos (div_pos hγ hv) hf_pos) hm_pos)
          (hD.pos _ ⟨hm_pos, hrect.1.2⟩)]
      exact phaseOrbit_ne_eqm_of_ne hD hf hreg hv hp₀ (Or.inr rfl) hp₀_ne.2 (hIci_sub hτ1_mem)
        (Prod.ext hm0 (hs_const (τ + 1) (by linarith)))
    have hS_ge : ∀ τ ≥ (0 : ℝ), p₀.2 ≤ (orb τ).2 := fun τ hτ ↦ by
      simpa [orb, phaseOrbit_zero hD hf hp₀] using hS_mono le_rfl hτ hτ
    have hm_pos : ∀ τ ≥ (0 : ℝ), (orb τ).1 ∈ Ioo 0 1 := fun τ hτ ↦
      ⟨(eq_or_lt_of_le hτ).elim (fun h0 ↦ h0 ▸ by
          simpa [orb, phaseOrbit_zero hD hf hp₀] using hp₀_m.1) fun hpos ↦
          phaseOrbit_m_pos_of_Ioo_S hD hf hreg hv (fun _ hu ↦ hIci_sub hu.1)
            (fun t ht ↦ ⟨hp₀_s.1.trans_le (hS_ge t ht.1.le), hS_lt1 t ht.1.le⟩)
            (⟨hpos, by linarith⟩ : τ ∈ Ioo 0 (τ + 1)),
       (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIci_sub hτ))).1.2⟩
    have hJ_eq : J ∩ Ici 0 = Ici 0 := inter_eq_right.mpr hIci_sub
    have hS_strict : StrictMonoOn (fun τ ↦ (orb τ).2) (J ∩ Ici 0) := by
      rw [hJ_eq]
      exact phaseOrbit_snd_strictMono_of_interior hD hf hγ hv (convex_Ici 0) hIci_sub
        fun τ hτ ↦ (hm_pos τ (interior_subset hτ)).1
    refine ⟨hS_strict, fun s hs ↦ ?_, Or.inr ⟨hIci_sub, hlim, fun τ hτ ↦ ⟨hm_pos τ hτ,
      ⟨hS_ge τ hτ, hS_lt1 τ hτ⟩⟩⟩⟩
    obtain ⟨R, hR⟩ := eventually_atTop.mp ((continuous_snd.continuousAt.tendsto.comp
      hlim).eventually (Ioi_mem_nhds hs.2))
    let T := max R 0
    have hST : s < (orb T).2 := hR T (le_max_left R 0)
    have hc2 : ContinuousOn (fun τ ↦ (orb τ).2) (Icc 0 T) := fun τ hτ ↦
      continuous_snd.continuousAt.comp_continuousWithinAt
        ((phaseOrbit_hasDerivWithinAt hD hf (hIci_sub hτ.1)).continuousWithinAt.mono
          fun _ hu ↦ hIci_sub hu.1)
    obtain ⟨τ, hτ, hSτ⟩ := intermediate_value_Icc (le_max_right R 0) hc2
      (by simp only [orb, phaseOrbit_zero hD hf hp₀]; exact ⟨hs.1, hST.le⟩)
    exact ⟨τ, ⟨hIci_sub hτ.1, hτ.1⟩, hSτ, hm_pos τ hτ.1, fun t ht ↦
      ⟨hIci_sub ht.1, hm_pos t ht.1, hS_ge t ht.1,
       hSτ ▸ hS_strict.monotoneOn ⟨hIci_sub ht.1, ht.1⟩ ⟨hIci_sub hτ.1, hτ.1⟩ ht.2⟩⟩

/-- Backward-time classification of the phase-plane orbit from an interior initial point
`p₀ ∈ (0, 1) × (s_{-∞}, 1)`. -/
theorem interior_orbit_backward {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {p₀ : ℝ × ℝ} (hp₀_m : p₀.1 ∈ Ioo 0 1)
    (hp₀_s : p₀.2 ∈ Ioo (sMinusInf f lam) 1) :
    let J := phaseOrbitDom D f lam γ v p₀
    let orb := phaseOrbit D f lam γ v p₀
    StrictMonoOn (fun τ ↦ (orb τ).2) (J ∩ Iic 0) ∧
    ((∃ τ₀ < (0 : ℝ), J ∩ Iic 0 = Icc τ₀ 0 ∧
        (∀ τ ∈ Ioc τ₀ 0, (orb τ).1 ∈ Ioo 0 1 ∧ (orb τ).2 ∈ Ioo (sMinusInf f lam) 1) ∧
        (((orb τ₀).1 = 0 ∧ (orb τ₀).2 ∈ Ioo (sMinusInf f lam) p₀.2) ∨
          ((orb τ₀).2 = sMinusInf f lam ∧ (orb τ₀).1 ∈ Ico 0 1))) ∨
      (Iic 0 ⊆ J ∧ Tendsto orb atBot (𝓝 (0, sMinusInf f lam)) ∧
        ∀ τ ≤ (0 : ℝ), (orb τ).1 ∈ Ioo 0 1 ∧ (orb τ).2 ∈ Ioo (sMinusInf f lam) 1)) := by
  intro J orb
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hp₀ : p₀ ∈ phaseRect (sMinusInf f lam) :=
    mem_phaseRect_iff.mpr ⟨⟨hp₀_m.1.le, hp₀_m.2⟩, ⟨hp₀_s.1.le, hp₀_s.2.le⟩⟩
  have hp₀_ne : p₀ ≠ (0, sMinusInf f lam) ∧ p₀ ≠ (0, 1) :=
    ⟨fun h ↦ hp₀_m.1.ne' (congrArg Prod.fst h), fun h ↦ hp₀_m.1.ne' (congrArg Prod.fst h)⟩
  rcases lemma_orbit_exists_backward hD hf hreg hv hp₀ hp₀_ne with
    ⟨τ₀, hτ₀_le, hτ₀_dom, hτ₀_bd, hτ₀_oo⟩ | ⟨hIic_sub, hlim⟩
  · have hτ₀_neg : τ₀ < 0 := lt_of_le_of_ne hτ₀_le fun h0 ↦ by
      rw [h0, phaseOrbit_zero hD hf hp₀] at hτ₀_bd
      rcases hτ₀_bd with ⟨hm0, _⟩ | ⟨hs0, _⟩
      · exact hp₀_m.1.ne' hm0
      · exact hp₀_s.1.ne' hs0
    have hτ₀_sub : Icc τ₀ 0 ⊆ J := by
      have h := convex_phaseOrbitDom.segment_subset hτ₀_dom (zero_mem_phaseOrbitDom hp₀)
      rwa [segment_eq_Icc hτ₀_neg.le] at h
    have hS_strict : StrictMonoOn (fun τ ↦ (orb τ).2) (Icc τ₀ 0) :=
      phaseOrbit_snd_strictMono_of_interior hD hf hγ hv (convex_Icc τ₀ 0) hτ₀_sub
        fun τ hτ ↦ by rw [interior_Icc] at hτ; exact (hτ₀_oo τ hτ).1.1
    have h_min : ∀ τ ∈ J ∩ Iic 0, τ₀ ≤ τ := fun τ ⟨hτJ, hτ0⟩ ↦ by
      by_contra hlt; push Not at hlt
      have hτ0_sub : Icc τ 0 ⊆ J := by
        have h := convex_phaseOrbitDom.segment_subset hτJ (zero_mem_phaseOrbitDom hp₀)
        rwa [segment_eq_Icc (hlt.trans hτ₀_neg).le] at h
      rcases hτ₀_bd with ⟨hm0, hs_cc⟩ | ⟨hs0, hm_co⟩
      · have hs_gt : sMinusInf f lam < (orb τ₀).2 := lt_of_le_of_ne hs_cc.1 fun hsi ↦
          phaseOrbit_ne_eqm_of_ne hD hf hreg hv hp₀ (Or.inl rfl) hp₀_ne.1 hτ₀_dom
            (Prod.ext hm0 hsi.symm)
        have hxt := ((phaseOrbit_hasDerivWithinAt hD hf hτ₀_dom).mono hτ0_sub).hasDerivAt
          (Icc_mem_nhds hlt hτ₀_neg)
        have hd1 : HasDerivAt (fun t ↦ (orb t).1) (v * ell f lam γ (orb τ₀).2) τ₀ := by
          refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ₀ hxt).congr_deriv ?_
          change (geField D f lam γ v (orb τ₀)).1 = _
          rw [← Prod.eta (orb τ₀), geField_apply, ellExt_eq_ell f lam γ hs_cc.2, hm0, sub_zero]
        have hs_lt1 : (orb τ₀).2 < 1 := (show (orb τ₀).2 < p₀.2 by
          simpa [orb, phaseOrbit_zero hD hf hp₀] using
            hS_strict ⟨le_rfl, hτ₀_neg.le⟩ ⟨hτ₀_neg.le, le_rfl⟩ hτ₀_neg).trans hp₀_s.2
        obtain ⟨u, ⟨hu_sl, hu_gt⟩, hu_lt⟩ := (((hasDerivAt_iff_tendsto_slope.mp hd1).mono_left
          (nhdsWithin_mono τ₀ fun _ (hu : _ ∈ Iio τ₀) ↦ ne_of_lt hu)).eventually
            (Ioi_mem_nhds (mul_pos hv (hf.ell_pos_on_Ioo hγ _ ⟨hs_gt, hs_lt1⟩)))
            |>.and (Ioo_mem_nhdsLT hlt) |>.and self_mem_nhdsWithin).exists
        rw [slope_def_field, hm0, sub_zero, lt_div_iff_of_neg (sub_neg.mpr hu_lt)] at hu_sl
        linarith [(mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect
          (hτ0_sub ⟨hu_gt.1.le, hu_gt.2.le.trans hτ₀_neg.le⟩))).1.1,
          show (orb u).1 < 0 by nlinarith [sub_neg.mpr hu_lt]]
      · have hm_pos : 0 < (orb τ₀).1 := lt_of_le_of_ne hm_co.1 fun hm0 ↦
          phaseOrbit_ne_eqm_of_ne hD hf hreg hv hp₀ (Or.inl rfl) hp₀_ne.1 hτ₀_dom
            (Prod.ext hm0.symm hs0)
        have hxt := ((phaseOrbit_hasDerivWithinAt hD hf hτ₀_dom).mono hτ0_sub).hasDerivAt
          (Icc_mem_nhds hlt hτ₀_neg)
        have hd2 : HasDerivAt (fun t ↦ (orb t).2)
            ((γ / v) * f (sMinusInf f lam) * (orb τ₀).1 * D (orb τ₀).1) τ₀ := by
          refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ₀ hxt).congr_deriv ?_
          change (geField D f lam γ v (orb τ₀)).2 = _
          rw [← Prod.eta (orb τ₀), geField_apply, hs0,
            fExt_of_le_one f hf.sMinusInf_mem_Ioo_one.2.le, dExt_of_pos D hm_pos]
        have hd2_pos : 0 < (γ / v) * f (sMinusInf f lam) * (orb τ₀).1 * D (orb τ₀).1 :=
          mul_pos (mul_pos (mul_pos (div_pos hγ hv)
            (hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1, hf.sMinusInf_mem_Ioo_one.2.le⟩)) hm_pos)
            (hD.pos _ ⟨hm_pos, hm_co.2⟩)
        obtain ⟨u, ⟨hu_sl, hu_gt⟩, hu_lt⟩ := (((hasDerivAt_iff_tendsto_slope.mp hd2).mono_left
          (nhdsWithin_mono τ₀ fun _ (hu : _ ∈ Iio τ₀) ↦ ne_of_lt hu)).eventually
            (Ioi_mem_nhds hd2_pos) |>.and (Ioo_mem_nhdsLT hlt) |>.and self_mem_nhdsWithin).exists
        rw [slope_def_field, hs0, lt_div_iff_of_neg (sub_neg.mpr hu_lt)] at hu_sl
        linarith [(mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect
          (hτ0_sub ⟨hu_gt.1.le, hu_gt.2.le.trans hτ₀_neg.le⟩))).2.1]
    have hJ_eq : J ∩ Iic 0 = Icc τ₀ 0 :=
      Subset.antisymm (fun τ hτ ↦ ⟨h_min τ hτ, hτ.2⟩) (fun τ hτ ↦ ⟨hτ₀_sub hτ, hτ.2⟩)
    have hs_lt_p₀ : (orb τ₀).2 < p₀.2 := by
      simpa [orb, phaseOrbit_zero hD hf hp₀] using
        hS_strict ⟨le_rfl, hτ₀_neg.le⟩ ⟨hτ₀_neg.le, le_rfl⟩ hτ₀_neg
    have hbd_strict : ((orb τ₀).1 = 0 ∧ (orb τ₀).2 ∈ Ioo (sMinusInf f lam) p₀.2) ∨
        ((orb τ₀).2 = sMinusInf f lam ∧ (orb τ₀).1 ∈ Ico 0 1) :=
      hτ₀_bd.imp (fun ⟨hm0, hs_cc⟩ ↦ ⟨hm0, lt_of_le_of_ne hs_cc.1 fun hsi ↦
        phaseOrbit_ne_eqm_of_ne hD hf hreg hv hp₀ (Or.inl rfl) hp₀_ne.1 hτ₀_dom
          (Prod.ext hm0 hsi.symm), hs_lt_p₀⟩) id
    refine ⟨by rw [hJ_eq]; exact hS_strict,
      Or.inl ⟨τ₀, hτ₀_neg, hJ_eq, fun τ hτ ↦ ?_, hbd_strict⟩⟩
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · simp only [orb, phaseOrbit_zero hD hf hp₀]; exact ⟨hp₀_m, hp₀_s⟩
    · exact hτ₀_oo τ ⟨hτ.1, hlt⟩
  · have hS_mono : MonotoneOn (fun τ ↦ (orb τ).2) (Iic 0) := monotoneOn_of_deriv_nonneg
      (convex_Iic 0) (fun t ht ↦ continuous_snd.continuousAt.comp_continuousWithinAt
        ((phaseOrbit_hasDerivWithinAt hD hf (hIic_sub ht)).continuousWithinAt.mono hIic_sub))
      (fun t ht ↦ by
        rw [interior_Iic] at ht
        have hxt := ((phaseOrbit_hasDerivWithinAt hD hf (hIic_sub ht.le)).mono
          hIic_sub).hasDerivAt (Iic_mem_nhds ht)
        have hd : HasDerivAt (fun τ ↦ (orb τ).2) (geField D f lam γ v (orb t)).2 t :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).congr_deriv rfl
        exact hd.differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Iic] at ht
        have hxt := ((phaseOrbit_hasDerivWithinAt hD hf (hIic_sub ht.le)).mono hIic_sub).hasDerivAt
          (Iic_mem_nhds ht)
        have hd : HasDerivAt (fun τ ↦ (orb τ).2) (geField D f lam γ v (orb t)).2 t :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).congr_deriv rfl
        have hrect := mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIic_sub ht.le))
        rw [hd.deriv, ← Prod.eta (orb t), geField_apply, fExt_of_le_one f hrect.2.2]
        exact mul_nonneg (mul_nonneg (mul_pos (div_pos hγ hv)
          (hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1.trans_le hrect.2.1, hrect.2.2⟩)).le hrect.1.1)
          (hD.dExt_nonneg hrect.1.2)
    have hS_lt1 : ∀ τ ≤ (0 : ℝ), (orb τ).2 < 1 := fun τ hτ ↦
      (hS_mono hτ le_rfl hτ).trans_lt (by simpa [orb, phaseOrbit_zero hD hf hp₀] using hp₀_s.2)
    have hS_gt : ∀ τ ≤ (0 : ℝ), sMinusInf f lam < (orb τ).2 := fun τ hτ ↦ by
      by_contra hle
      have hs0 : (orb τ).2 = sMinusInf f lam :=
        le_antisymm (not_lt.mp hle) (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect
          (hIic_sub hτ))).2.1
      have hs_const : ∀ t ≤ τ, (orb t).2 = sMinusInf f lam := fun t ht ↦ le_antisymm
        (hs0 ▸ hS_mono (ht.trans hτ) hτ ht)
        (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIic_sub (ht.trans hτ)))).2.1
      have hdS_0 : deriv (fun t ↦ (orb t).2) (τ - 1) = 0 :=
        ((hasDerivAt_const (τ - 1) (sMinusInf f lam)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Iio_mem_nhds (by linarith : τ - 1 < τ))
            fun t ht ↦ hs_const t ht.le)).deriv
      have hτm1_mem : τ - 1 ∈ Iic (0 : ℝ) := by change τ - 1 ≤ 0; linarith
      have hxt := ((phaseOrbit_hasDerivWithinAt hD hf (hIic_sub hτm1_mem)).mono
        hIic_sub).hasDerivAt (Iic_mem_nhds (by change τ - 1 < 0; linarith))
      have hrect := mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIic_sub hτm1_mem))
      have hm0 : (orb (τ - 1)).1 = 0 := by
        by_contra hm_ne
        have hm_pos : 0 < (orb (τ - 1)).1 := lt_of_le_of_ne hrect.1.1 (Ne.symm hm_ne)
        have hd : HasDerivAt (fun t ↦ (orb t).2) (geField D f lam γ v (orb (τ - 1))).2 (τ - 1) :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (τ - 1) hxt).congr_deriv rfl
        have hdeq := hd.deriv
        rw [hdS_0, ← Prod.eta (orb (τ - 1)), geField_apply, fExt_of_le_one f hrect.2.2,
          dExt_of_pos D hm_pos] at hdeq
        have hf_pos := hf.base.pos _ ⟨hf.sMinusInf_mem_Ioo.1.trans_le hrect.2.1, hrect.2.2⟩
        linarith [mul_pos (mul_pos (mul_pos (div_pos hγ hv) hf_pos) hm_pos)
          (hD.pos _ ⟨hm_pos, hrect.1.2⟩)]
      exact phaseOrbit_ne_eqm_of_ne hD hf hreg hv hp₀ (Or.inl rfl) hp₀_ne.1 (hIic_sub hτm1_mem)
        (Prod.ext hm0 (hs_const (τ - 1) (by linarith)))
    have hm_pos : ∀ τ ≤ (0 : ℝ), (orb τ).1 ∈ Ioo 0 1 := fun τ hτ ↦
      ⟨(eq_or_lt_of_le hτ).elim
        (fun h0 ↦ by rw [h0]; simpa [orb, phaseOrbit_zero hD hf hp₀] using hp₀_m.1)
        fun hτ_lt ↦ phaseOrbit_m_pos_of_Ioo_S hD hf hreg hv (fun _ hu ↦ hIic_sub hu.2)
          (fun t ht ↦ ⟨hS_gt t ht.2.le, hS_lt1 t ht.2.le⟩)
          (⟨by linarith, hτ_lt⟩ : τ ∈ Ioo (τ - 1) 0),
       (mem_phaseRect_iff.mp (phaseOrbit_mem_phaseRect (hIic_sub hτ))).1.2⟩
    have hJ_eq : J ∩ Iic 0 = Iic 0 := inter_eq_right.mpr hIic_sub
    have hS_strict : StrictMonoOn (fun τ ↦ (orb τ).2) (J ∩ Iic 0) := by
      rw [hJ_eq]
      exact phaseOrbit_snd_strictMono_of_interior hD hf hγ hv (convex_Iic 0) hIic_sub
        fun τ hτ ↦ (hm_pos τ (interior_subset hτ)).1
    exact ⟨hS_strict, Or.inr ⟨hIic_sub, hlim, fun τ hτ ↦ ⟨hm_pos τ hτ, hS_gt τ hτ, hS_lt1 τ hτ⟩⟩⟩

end InteriorOrbits

end Papers.arxiv_2202_07748
