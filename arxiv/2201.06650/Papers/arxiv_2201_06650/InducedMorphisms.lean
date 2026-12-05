module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Burak Gulen, Alexander McCleary,
   "Galois Connections in Persistent Homology", arXiv:2201.06650,
   https://arxiv.org/abs/2201.06650. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06650.DownsetInterpolation

import Mathlib.Data.Finset.Max

/-!
# Induced Morphisms Between Interpolation Slices (Proposition 7.2 and Example 7.3)

This module formalizes Proposition 7.2 (, `main.tex:1249–1274`) and
Example 7.3 (, `main.tex:1276–1284`, `bottleneck.pdf`) of Gülen and
McCleary, *Galois Connections in Persistent Homology* (`arXiv:2201.06650`), under standard Lean
axioms:

- **Order preservation along non-critical interpolation segments**: `interpFun_le_of_no_critical`
  and `interpLeft_le_of_no_critical`.
- **Proposition 7.2**: `interpSliceMap` ($\alpha_{t,c} : S_t \to S_c$),
  `interpSliceRightAdj` ($\beta_{c,t} : S_c \to S_t$), `interpSliceMap_galoisConnection`
  ($\alpha_{t,c} \dashv \beta_{c,t}$), `interpSliceRight_comp_rightAdj` ($g_t' \circ \beta_{c,t} =
  g_c'$), `interpSliceMorphism` ($K_t \to K_c$), `interpSliceToModuleMorphism` ($K_t \to M_c$),
  and the displacement bound `edist_interpSliceMap_le`.
- **Example 7.3 (, `bottleneck.pdf`)**: explicit evaluation of
  $(\alpha_{0.25, 0.5}, \beta_{0.5, 0.25})$ and $K_{0.25} \circ \beta_{0.5, 0.25} \cong K_{0.5}$
  on `ex62Interleaving`.

## Source correspondence

- `main.tex:1249–1284` (`arXiv:2201.06650`) and `bottleneck.pdf`.
-/

public section

namespace Papers.arxiv_2201_06650

open CategoryTheory CategoryTheory.Limits
open scoped ENNReal NNReal

universe u

/-! ### 1. Monotonicity and Well-Definedness Along Non-Critical Segments -/

section NonCriticalSegments

private theorem interpFun_eq_top_of_left_top {R : Type*} {f₀ f₁ : R → ℝ≥0∞}
    {c : ℝ} (hc1 : c < 1) {r : R} (h0 : f₀ r = ⊤) :
    interpFun f₀ f₁ c r = ⊤ := by
  have hne : (ENNReal.ofReal (1 - c) : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  simp [interpFun_def, h0, ENNReal.mul_top hne]

private theorem interpFun_eq_top_of_right_top {R : Type*} {f₀ f₁ : R → ℝ≥0∞}
    {c : ℝ} (hc0 : 0 < c) {r : R} (h1 : f₁ r = ⊤) :
    interpFun f₀ f₁ c r = ⊤ := by
  have hne : (ENNReal.ofReal c : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  simp [interpFun_def, h1, ENNReal.mul_top hne]

private theorem eq_top_right_of_top_zero_no_critical {R : Type*} [PartialOrder R]
    {f₀ f₁ : R → ℝ≥0∞} {g₀ g₁ : ℝ≥0∞ → R}
    (gc₀ : GaloisConnection f₀ g₀) (gc₁ : GaloisConnection f₁ g₁)
    (hnt : ¬ IsCollisionCriticalPoint f₀ f₁ 0)
    {a b : R} (hle : f₀ a ≤ f₀ b) (ha1 : f₁ a = ⊤) :
    f₁ b = ⊤ := by
  by_contra hb1
  let m : R := g₀ (f₀ b)
  have hbm : b ≤ m := (gc₀ b (f₀ b)).mp le_rfl
  have hfm0 : f₀ m = f₀ b := le_antisymm (gc₀.l_u_le _) (gc₀.monotone_l hbm)
  have ham : a ≤ m := (gc₀ a (f₀ b)).mp hle
  have hfm1 : f₁ m = ⊤ := top_le_iff.mp (ha1 ▸ gc₁.monotone_l ham)
  have hpair : (f₀ m, f₁ m) ≠ (f₀ b, f₁ b) := fun h ↦
    hb1 ((congrArg Prod.snd h).symm.trans hfm1)
  exact hnt ⟨le_rfl, zero_le_one, m, b, hpair, by simpa using hfm0⟩

private theorem eq_top_left_of_top_one_no_critical {R : Type*} [PartialOrder R]
    {f₀ f₁ : R → ℝ≥0∞} {g₀ g₁ : ℝ≥0∞ → R}
    (gc₀ : GaloisConnection f₀ g₀) (gc₁ : GaloisConnection f₁ g₁)
    (hnt : ¬ IsCollisionCriticalPoint f₀ f₁ 1)
    {a b : R} (hle : f₁ a ≤ f₁ b) (ha0 : f₀ a = ⊤) :
    f₀ b = ⊤ := by
  by_contra hb0
  let m : R := g₁ (f₁ b)
  have hbm : b ≤ m := (gc₁ b (f₁ b)).mp le_rfl
  have hfm1 : f₁ m = f₁ b := le_antisymm (gc₁.l_u_le _) (gc₁.monotone_l hbm)
  have ham : a ≤ m := (gc₁ a (f₁ b)).mp hle
  have hfm0 : f₀ m = ⊤ := top_le_iff.mp (ha0 ▸ gc₀.monotone_l ham)
  have hpair : (f₀ m, f₁ m) ≠ (f₀ b, f₁ b) := fun h ↦
    hb0 ((congrArg Prod.fst h).symm.trans hfm0)
  exact hnt ⟨zero_le_one, le_rfl, m, b, hpair, by simpa using hfm1⟩

/-- Two-point order preservation along a non-critical segment: if $t \in [0, 1]$ is not
collision-critical and no collision-critical points lie strictly between $t$ and $c \in [0, 1]$,
then $\ell_a(t) \le \ell_b(t) \implies \ell_a(c) \le \ell_b(c)$. -/
theorem interpFun_le_of_no_critical {R : Type*} [PartialOrder R]
    {f₀ f₁ : R → ℝ≥0∞} {g₀ g₁ : ℝ≥0∞ → R}
    (gc₀ : GaloisConnection f₀ g₀) (gc₁ : GaloisConnection f₁ g₁)
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint f₀ f₁ t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c → ¬ IsCollisionCriticalPoint f₀ f₁ s)
    {a b : R} (hle : interpFun f₀ f₁ t a ≤ interpFun f₀ f₁ t b) :
    interpFun f₀ f₁ c a ≤ interpFun f₀ f₁ c b := by
  by_cases hpair : (f₀ a, f₁ a) = (f₀ b, f₁ b)
  · have h0 : f₀ a = f₀ b := congrArg Prod.fst hpair
    have h1 : f₁ a = f₁ b := congrArg Prod.snd hpair
    simp [interpFun_def, h0, h1]
  have hne : interpFun f₀ f₁ t a ≠ interpFun f₀ f₁ t b := fun heq ↦
    hnt ⟨ht0, ht1, a, b, hpair, heq⟩
  have hlt : interpFun f₀ f₁ t a < interpFun f₀ f₁ t b := lt_of_le_of_ne hle hne
  by_cases hc_eq : c = t
  · subst hc_eq; exact hle
  by_cases ha0 : f₀ a = ⊤
  · have ht1_eq : t = 1 := by
      by_contra ht1'
      exact hlt.ne_top (interpFun_eq_top_of_left_top (lt_of_le_of_ne ht1 ht1') ha0)
    subst ht1_eq
    simp only [interpFun_one] at hlt
    have hb0 : f₀ b = ⊤ := eq_top_left_of_top_one_no_critical gc₀ gc₁ hnt hlt.le ha0
    by_cases hc1' : c = 1
    · subst hc1'; simp only [interpFun_one]; exact hlt.le
    · rw [interpFun_eq_top_of_left_top (lt_of_le_of_ne hc1 hc1') hb0]; exact le_top
  by_cases ha1 : f₁ a = ⊤
  · have ht0_eq : t = 0 := by
      by_contra ht0'
      exact hlt.ne_top (interpFun_eq_top_of_right_top (lt_of_le_of_ne ht0 (Ne.symm ht0')) ha1)
    subst ht0_eq
    simp only [interpFun_zero] at hlt
    have hb1 : f₁ b = ⊤ := eq_top_right_of_top_zero_no_critical gc₀ gc₁ hnt hlt.le ha1
    by_cases hc0' : c = 0
    · subst hc0'; simp only [interpFun_zero]; exact hlt.le
    · rw [interpFun_eq_top_of_right_top (lt_of_le_of_ne hc0 (Ne.symm hc0')) hb1]; exact le_top
  by_cases hb0 : f₀ b = ⊤
  · by_cases hc1' : c < 1
    · rw [interpFun_eq_top_of_left_top hc1' hb0]; exact le_top
    · have hc1_eq : c = 1 := le_antisymm hc1 (not_lt.mp hc1')
      subst hc1_eq
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 (Ne.symm hc_eq)
      let s : ℝ := (t + 1) / 2
      have hts : t < s := by dsimp [s]; linarith
      have hs1 : s < 1 := by dsimp [s]; linarith
      have hmin : min t 1 < s := by rwa [min_eq_left ht1]
      have hmax : s < max t 1 := by rwa [max_eq_right ht1]
      have hns := hbetween s hmin hmax
      let x : R := g₁ ⊤
      have hax : a ≤ x := (gc₁ a ⊤).mp le_top
      have hbx : b ≤ x := (gc₁ b ⊤).mp le_top
      have hf0x : f₀ x = ⊤ := top_le_iff.mp (hb0 ▸ gc₀.monotone_l hbx)
      have hf1x : f₁ x = f₁ b := by
        by_contra hne_fx
        have hpair_xb : (f₀ x, f₁ x) ≠ (f₀ b, f₁ b) := fun h ↦
          hne_fx (congrArg Prod.snd h)
        have hs0 : 0 ≤ s := ht0.trans hts.le
        have heq_xb : interpFun f₀ f₁ s x = interpFun f₀ f₁ s b := by
          rw [interpFun_eq_top_of_left_top hs1 hf0x, interpFun_eq_top_of_left_top hs1 hb0]
        exact hns ⟨hs0, hs1.le, x, b, hpair_xb, heq_xb⟩
      simp only [interpFun_one]
      exact hf1x ▸ gc₁.monotone_l hax
  · by_cases hb1 : f₁ b = ⊤
    · by_cases hc0' : 0 < c
      · rw [interpFun_eq_top_of_right_top hc0' hb1]; exact le_top
      · have hc0_eq : c = 0 := le_antisymm (not_lt.mp hc0') hc0
        subst hc0_eq
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 hc_eq
        let s : ℝ := t / 2
        have hs0 : 0 < s := by dsimp [s]; linarith
        have hst : s < t := by dsimp [s]; linarith
        have hmin : min t 0 < s := by rwa [min_eq_right ht0]
        have hmax : s < max t 0 := by rwa [max_eq_left ht0]
        have hns := hbetween s hmin hmax
        let x : R := g₀ ⊤
        have hax : a ≤ x := (gc₀ a ⊤).mp le_top
        have hbx : b ≤ x := (gc₀ b ⊤).mp le_top
        have hf1x : f₁ x = ⊤ := top_le_iff.mp (hb1 ▸ gc₁.monotone_l hbx)
        have hf0x : f₀ x = f₀ b := by
          by_contra hne_fx
          have hpair_xb : (f₀ x, f₁ x) ≠ (f₀ b, f₁ b) := fun h ↦
            hne_fx (congrArg Prod.fst h)
          have heq_xb : interpFun f₀ f₁ s x = interpFun f₀ f₁ s b := by
            rw [interpFun_eq_top_of_right_top hs0 hf1x, interpFun_eq_top_of_right_top hs0 hb1]
          exact hns ⟨hs0.le, hst.le.trans ht1, x, b, hpair_xb, heq_xb⟩
        simp only [interpFun_zero]
        exact hf0x ▸ gc₀.monotone_l hax
    · by_contra hnot
      rw [not_le] at hnot
      rw [interpFun_eq_ofReal ha0 ha1 ht0 ht1, interpFun_eq_ofReal hb0 hb1 ht0 ht1] at hlt
      rw [interpFun_eq_ofReal hb0 hb1 hc0 hc1, interpFun_eq_ofReal ha0 ha1 hc0 hc1] at hnot
      have hy_t : 0 < (1 - t) * (f₀ b).toReal + t * (f₁ b).toReal :=
        ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hlt)
      have hlt_r : (1 - t) * (f₀ a).toReal + t * (f₁ a).toReal <
          (1 - t) * (f₀ b).toReal + t * (f₁ b).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hy_t).mp hlt
      have hy_c : 0 < (1 - c) * (f₀ a).toReal + c * (f₁ a).toReal :=
        ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hnot)
      have hnot_r : (1 - c) * (f₀ b).toReal + c * (f₁ b).toReal <
          (1 - c) * (f₀ a).toReal + c * (f₁ a).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hy_c).mp hnot
      let dt : ℝ := ((1 - t) * (f₀ b).toReal + t * (f₁ b).toReal) -
        ((1 - t) * (f₀ a).toReal + t * (f₁ a).toReal)
      let dc : ℝ := ((1 - c) * (f₀ a).toReal + c * (f₁ a).toReal) -
        ((1 - c) * (f₀ b).toReal + c * (f₁ b).toReal)
      have hdt : 0 < dt := sub_pos.mpr hlt_r
      have hdc : 0 < dc := sub_pos.mpr hnot_r
      have hden : 0 < dc + dt := add_pos hdc hdt
      let s : ℝ := (dc * t + dt * c) / (dc + dt)
      have hs0 : 0 ≤ s :=
        div_nonneg (add_nonneg (mul_nonneg hdc.le ht0) (mul_nonneg hdt.le hc0)) hden.le
      have hs1 : s ≤ 1 := (div_le_one hden).mpr (by nlinarith)
      have htc : t ≠ c := Ne.symm hc_eq
      have hmin : min t c < s := by
        rcases lt_or_gt_of_ne htc with hlt_tc | hlt_ct
        · rw [min_eq_left hlt_tc.le, lt_div_iff₀ hden]; nlinarith
        · rw [min_eq_right hlt_ct.le, lt_div_iff₀ hden]; nlinarith
      have hmax : s < max t c := by
        rcases lt_or_gt_of_ne htc with hlt_tc | hlt_ct
        · rw [max_eq_right hlt_tc.le, div_lt_iff₀ hden]; nlinarith
        · rw [max_eq_left hlt_ct.le, div_lt_iff₀ hden]; nlinarith
      have heq_r : (1 - s) * (f₀ a).toReal + s * (f₁ a).toReal =
          (1 - s) * (f₀ b).toReal + s * (f₁ b).toReal := by
        have hdiff_s : ((1 - s) * (f₀ a).toReal + s * (f₁ a).toReal) -
            ((1 - s) * (f₀ b).toReal + s * (f₁ b).toReal) = 0 := by
          have hcalc : (dc + dt) * (((1 - s) * (f₀ a).toReal + s * (f₁ a).toReal) -
              ((1 - s) * (f₀ b).toReal + s * (f₁ b).toReal)) = 0 := by
            have hs_mul : s * (dc + dt) = dc * t + dt * c := div_mul_cancel₀ _ hden.ne'
            calc (dc + dt) * (((1 - s) * (f₀ a).toReal + s * (f₁ a).toReal) -
                  ((1 - s) * (f₀ b).toReal + s * (f₁ b).toReal))
                = ((dc + dt) - s * (dc + dt)) * ((f₀ a).toReal - (f₀ b).toReal) +
                    (s * (dc + dt)) * ((f₁ a).toReal - (f₁ b).toReal) := by ring
              _ = ((dc + dt) - (dc * t + dt * c)) * ((f₀ a).toReal - (f₀ b).toReal) +
                    (dc * t + dt * c) * ((f₁ a).toReal - (f₁ b).toReal) := by rw [hs_mul]
              _ = dc * (((1 - t) * (f₀ a).toReal + t * (f₁ a).toReal) -
                    ((1 - t) * (f₀ b).toReal + t * (f₁ b).toReal)) +
                  dt * (((1 - c) * (f₀ a).toReal + c * (f₁ a).toReal) -
                    ((1 - c) * (f₀ b).toReal + c * (f₁ b).toReal)) := by ring
              _ = dc * (-dt) + dt * dc := by dsimp only [dt, dc]; ring
              _ = 0 := by ring
          exact (mul_eq_zero.mp hcalc).resolve_left hden.ne'
        linarith
      have heq_s : interpFun f₀ f₁ s a = interpFun f₀ f₁ s b := by
        rw [interpFun_eq_ofReal ha0 ha1 hs0 hs1, interpFun_eq_ofReal hb0 hb1 hs0 hs1, heq_r]
      exact hbetween s hmin hmax ⟨hs0, hs1, a, b, hpair, heq_s⟩

/-- Downset left-adjoint order preservation along a non-critical segment: $f_t(A) \le f_t(B)
\implies f_c(A) \le f_c(B)$. -/
theorem interpLeft_le_of_no_critical {R : Type*} [PartialOrder R] [Finite R]
    {f₀ f₁ : R → ℝ≥0∞} {g₀ g₁ : ℝ≥0∞ → R}
    (gc₀ : GaloisConnection f₀ g₀) (gc₁ : GaloisConnection f₁ g₁)
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint f₀ f₁ t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c → ¬ IsCollisionCriticalPoint f₀ f₁ s)
    {A B : LowerSet R} (hle : interpLeft f₀ f₁ t A ≤ interpLeft f₀ f₁ t B) :
    interpLeft f₀ f₁ c A ≤ interpLeft f₀ f₁ c B := by
  classical
  rw [interpLeft_def, iSup₂_le_iff]
  intro a ha
  by_cases ha0 : interpFun f₀ f₁ t a = 0
  · obtain ⟨h0, h1⟩ := eq_zero_of_interpFun_eq_zero gc₀ gc₁ ht0 ht1 hnt ha0
    have hca : interpFun f₀ f₁ c a = 0 := by simp [interpFun_def, h0, h1]
    rw [hca]; exact bot_le
  · have hpos_a : 0 < interpFun f₀ f₁ t a := pos_iff_ne_zero.mpr ha0
    have hpos_B : 0 < interpLeft f₀ f₁ t B :=
      lt_of_lt_of_le (hpos_a.trans_le (le_iSup₂_of_le a ha le_rfl)) hle
    have hBne : (B : Set R).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hB0 : interpLeft f₀ f₁ t B = 0 := by simp [interpLeft_def, hne]
      exact hpos_B.ne' hB0
    let _ : Fintype R := Fintype.ofFinite R
    let sB : Finset R := (B : Set R).toFinset
    have hsB : sB.Nonempty := Set.toFinset_nonempty.mpr hBne
    obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image sB (interpFun f₀ f₁ t) hsB
    have hb : b ∈ B := Set.mem_toFinset.mp hb_mem
    have hB_le : interpLeft f₀ f₁ t B ≤ interpFun f₀ f₁ t b :=
      iSup₂_le fun x hx ↦ hb_max x (Set.mem_toFinset.mpr hx)
    have hab : interpFun f₀ f₁ t a ≤ interpFun f₀ f₁ t b :=
      (le_iSup₂_of_le a ha le_rfl).trans (hle.trans hB_le)
    exact (interpFun_le_of_no_critical gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween hab).trans
      (le_iSup₂_of_le b hb le_rfl)

end NonCriticalSegments

/-! ### 2. Induced Morphisms Between Interpolation Slices (Proposition 7.2) -/

section InducedMorphisms

/-- Canonical map $\alpha_{t,c} : S_t \to S_c$ sending $f_t(A) \mapsto f_c(A)$ (`main.tex:1259`). -/
@[expose] noncomputable def interpSliceMap {R : Type*} [Preorder R]
    (f₀ f₁ : R → ℝ≥0∞) (t c : ℝ) (x : InterpSlice R f₀ f₁ t) : InterpSlice R f₀ f₁ c :=
  interpSliceLeft f₀ f₁ c (Classical.choose x.2)

theorem interpSliceMap_interpSliceLeft {R : Type*} [PartialOrder R] [Finite R]
    {f₀ f₁ : R → ℝ≥0∞} {g₀ g₁ : ℝ≥0∞ → R}
    (gc₀ : GaloisConnection f₀ g₀) (gc₁ : GaloisConnection f₁ g₁)
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint f₀ f₁ t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c → ¬ IsCollisionCriticalPoint f₀ f₁ s)
    (A : LowerSet R) :
    interpSliceMap f₀ f₁ t c (interpSliceLeft f₀ f₁ t A) = interpSliceLeft f₀ f₁ c A := by
  let x := interpSliceLeft f₀ f₁ t A
  have hspec : interpLeft f₀ f₁ t (Classical.choose x.2) = interpLeft f₀ f₁ t A :=
    Classical.choose_spec x.2
  apply Subtype.ext
  exact le_antisymm
    (interpLeft_le_of_no_critical gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween hspec.le)
    (interpLeft_le_of_no_critical gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween hspec.symm.le)

theorem interpSliceMap_mono {R : Type*} [PartialOrder R] [Finite R]
    {f₀ f₁ : R → ℝ≥0∞} {g₀ g₁ : ℝ≥0∞ → R}
    (gc₀ : GaloisConnection f₀ g₀) (gc₁ : GaloisConnection f₁ g₁)
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint f₀ f₁ t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c → ¬ IsCollisionCriticalPoint f₀ f₁ s) :
    Monotone (interpSliceMap f₀ f₁ t c) := by
  intro x y hxy
  rcases x with ⟨xv, A, rfl⟩
  rcases y with ⟨yv, B, rfl⟩
  change interpSliceMap f₀ f₁ t c (interpSliceLeft f₀ f₁ t A) ≤
    interpSliceMap f₀ f₁ t c (interpSliceLeft f₀ f₁ t B)
  rw [interpSliceMap_interpSliceLeft gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween A,
    interpSliceMap_interpSliceLeft gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween B]
  exact interpLeft_le_of_no_critical gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween hxy

theorem interpSliceMap_zero {R : Type*} [PartialOrder R] [Finite R]
    {f₀ f₁ : R → ℝ≥0∞} {g₀ g₁ : ℝ≥0∞ → R}
    (gc₀ : GaloisConnection f₀ g₀) (gc₁ : GaloisConnection f₁ g₁)
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint f₀ f₁ t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c → ¬ IsCollisionCriticalPoint f₀ f₁ s) :
    (interpSliceMap f₀ f₁ t c ⟨0, mem_interpSlice_zero f₀ f₁ t⟩).1 = 0 := by
  have hz : (⟨0, mem_interpSlice_zero f₀ f₁ t⟩ : InterpSlice R f₀ f₁ t) =
      interpSliceLeft f₀ f₁ t ⊥ := Subtype.ext (interpLeft_bot f₀ f₁ t).symm
  rw [hz, interpSliceMap_interpSliceLeft gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween ⊥,
    interpSliceLeft_val, interpLeft_bot]

/-- Order-preserving map $\alpha_{t,c} : S_t \to_o S_c$. -/
noncomputable def interpSliceOrderHom {R : Type*} [PartialOrder R] [Finite R]
    {f₀ f₁ : R → ℝ≥0∞} {g₀ g₁ : ℝ≥0∞ → R}
    (gc₀ : GaloisConnection f₀ g₀) (gc₁ : GaloisConnection f₁ g₁)
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint f₀ f₁ t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c → ¬ IsCollisionCriticalPoint f₀ f₁ s) :
    InterpSlice R f₀ f₁ t →o InterpSlice R f₀ f₁ c :=
  ⟨interpSliceMap f₀ f₁ t c,
    interpSliceMap_mono gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween⟩

/-- Right adjoint $\beta_{c,t} : S_c \to S_t$, $\beta_{c,t}(y) = \max \{x \in S_t \mid
\alpha_{t,c}(x) \le y\}$ (`main.tex:1266`). -/
@[expose] noncomputable def interpSliceRightAdj {R : Type*} [PartialOrder R] [Finite R]
    (f₀ f₁ : R → ℝ≥0∞) (t c : ℝ) (y : InterpSlice R f₀ f₁ c) : InterpSlice R f₀ f₁ t := by
  classical
  let _ : Fintype (InterpSlice R f₀ f₁ t) := Fintype.ofFinite _
  let F : Finset (InterpSlice R f₀ f₁ t) :=
    Finset.univ.filter fun x ↦ interpSliceMap f₀ f₁ t c x ≤ y
  exact if hF : F.Nonempty then F.max' hF else ⟨0, mem_interpSlice_zero f₀ f₁ t⟩

/-- Galois connection $\alpha_{t,c} \dashv \beta_{c,t}$ (`main.tex:1266`). -/
theorem interpSliceMap_galoisConnection {R : Type*} [PartialOrder R] [Finite R]
    {f₀ f₁ : R → ℝ≥0∞} {g₀ g₁ : ℝ≥0∞ → R}
    (gc₀ : GaloisConnection f₀ g₀) (gc₁ : GaloisConnection f₁ g₁)
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint f₀ f₁ t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c → ¬ IsCollisionCriticalPoint f₀ f₁ s) :
    GaloisConnection (interpSliceMap f₀ f₁ t c) (interpSliceRightAdj f₀ f₁ t c) := by
  classical
  intro x y
  let _ : Fintype (InterpSlice R f₀ f₁ t) := Fintype.ofFinite _
  let F : Finset (InterpSlice R f₀ f₁ t) :=
    Finset.univ.filter fun u ↦ interpSliceMap f₀ f₁ t c u ≤ y
  have hz0 : interpSliceMap f₀ f₁ t c ⟨0, mem_interpSlice_zero f₀ f₁ t⟩ ≤ y := by
    change (interpSliceMap f₀ f₁ t c ⟨0, mem_interpSlice_zero f₀ f₁ t⟩).1 ≤ y.1
    rw [interpSliceMap_zero gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween]
    exact bot_le
  have hF : F.Nonempty := ⟨⟨0, mem_interpSlice_zero f₀ f₁ t⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩⟩
  have hdef : interpSliceRightAdj f₀ f₁ t c y = F.max' hF := by
    change (if h : F.Nonempty then F.max' h else ⟨0, mem_interpSlice_zero f₀ f₁ t⟩) = F.max' hF
    rw [dite_eq_left_of_eq_true (eq_true hF)]
  rw [hdef]
  constructor
  · intro hxy
    exact Finset.le_max' F x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
  · intro hx
    have hmax := (Finset.mem_filter.mp (Finset.max'_mem F hF)).2
    exact (interpSliceMap_mono gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween hx).trans hmax

/-- Key adjoint identity $g_t'(\beta_{c,t}(y)) = g_c'(y)$ (`main.tex:1267–1272`). -/
theorem interpSliceRight_comp_rightAdj {R : Type*} [PartialOrder R] [Finite R]
    {f₀ f₁ : R → ℝ≥0∞} {g₀ g₁ : ℝ≥0∞ → R}
    (gc₀ : GaloisConnection f₀ g₀) (gc₁ : GaloisConnection f₁ g₁)
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint f₀ f₁ t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c → ¬ IsCollisionCriticalPoint f₀ f₁ s)
    (y : InterpSlice R f₀ f₁ c) :
    interpSliceRight f₀ f₁ gc₀.monotone_l gc₁.monotone_l t
      (interpSliceRightAdj f₀ f₁ t c y) =
    interpSliceRight f₀ f₁ gc₀.monotone_l gc₁.monotone_l c y := by
  ext r
  change interpFun f₀ f₁ t r ≤ (interpSliceRightAdj f₀ f₁ t c y).1 ↔ interpFun f₀ f₁ c r ≤ y.1
  have hr_t : interpFun f₀ f₁ t r ≤ (interpSliceRightAdj f₀ f₁ t c y).1 ↔
      interpSliceLeft f₀ f₁ t (LowerSet.Iic r) ≤ interpSliceRightAdj f₀ f₁ t c y := by
    change interpFun f₀ f₁ t r ≤ (interpSliceRightAdj f₀ f₁ t c y).1 ↔
      interpLeft f₀ f₁ t (LowerSet.Iic r) ≤ (interpSliceRightAdj f₀ f₁ t c y).1
    rw [interpLeft_Iic gc₀.monotone_l gc₁.monotone_l t r]
  have hr_c : interpFun f₀ f₁ c r ≤ y.1 ↔
      interpSliceLeft f₀ f₁ c (LowerSet.Iic r) ≤ y := by
    change interpFun f₀ f₁ c r ≤ y.1 ↔ interpLeft f₀ f₁ c (LowerSet.Iic r) ≤ y.1
    rw [interpLeft_Iic gc₀.monotone_l gc₁.monotone_l c r]
  rw [hr_t, hr_c]
  have hadj := interpSliceMap_galoisConnection gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween
    (interpSliceLeft f₀ f₁ t (LowerSet.Iic r)) y
  rw [interpSliceMap_interpSliceLeft gc₀ gc₁ ht0 ht1 hc0 hc1 hnt hbetween
    (LowerSet.Iic r)] at hadj
  exact hadj.symm

/-- **Proposition 7.2 (, `main.tex:1249–1274`)**: morphism $K_t \to K_c$ in
$\mathsf{PMod}$ induced by $\alpha_{t,c} \dashv \beta_{c,t}$ when $t \in [0, 1]$ is non-critical
and no critical points lie strictly between $t$ and $c \in [0, 1]$. -/
@[expose] noncomputable def interpSliceMorphism {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    [Finite Γ.apex.Poset]
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c →
      ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj s) :
    interpSliceModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l t ⟶
      interpSliceModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l c where
  leftAdj := interpSliceMap Γ.leftHom.leftAdj Γ.rightHom.leftAdj t c
  rightAdj := interpSliceRightAdj Γ.leftHom.leftAdj Γ.rightHom.leftAdj t c
  gc := interpSliceMap_galoisConnection Γ.leftHom.gc Γ.rightHom.gc ht0 ht1 hc0 hc1
    hnt hbetween
  iso_exists := by
    have hfun : (interpSliceMap_galoisConnection Γ.leftHom.gc Γ.rightHom.gc
          ht0 ht1 hc0 hc1 hnt hbetween).monotone_u.functor ⋙
        (interpSlice_galoisConnection Γ.leftHom.gc.monotone_l
          Γ.rightHom.gc.monotone_l t).monotone_u.functor =
        (interpSlice_galoisConnection Γ.leftHom.gc.monotone_l
          Γ.rightHom.gc.monotone_l c).monotone_u.functor :=
      CategoryTheory.Functor.ext
        (interpSliceRight_comp_rightAdj Γ.leftHom.gc Γ.rightHom.gc
          ht0 ht1 hc0 hc1 hnt hbetween)
        fun _ _ _ ↦ Subsingleton.elim _ _
    have hcomp : (interpSliceMap_galoisConnection Γ.leftHom.gc Γ.rightHom.gc
          ht0 ht1 hc0 hc1 hnt hbetween).monotone_u.functor ⋙
        (interpSliceModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l t).functor ≅
        (interpSliceModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l c).functor :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (eqToIso hfun) (downsetColimFunctor Γ.apex.functor)
    exact ⟨hcomp⟩

@[simp]
theorem interpSliceMorphism_leftAdj {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    [Finite Γ.apex.Poset]
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c →
      ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj s) :
    (interpSliceMorphism Γ ht0 ht1 hc0 hc1 hnt hbetween).leftAdj =
      interpSliceMap Γ.leftHom.leftAdj Γ.rightHom.leftAdj t c := rfl

@[simp]
theorem interpSliceMorphism_rightAdj {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    [Finite Γ.apex.Poset]
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c →
      ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj s) :
    (interpSliceMorphism Γ ht0 ht1 hc0 hc1 hnt hbetween).rightAdj =
      interpSliceRightAdj Γ.leftHom.leftAdj Γ.rightHom.leftAdj t c := rfl

/-- Induced morphism $K_t \to M_c$ into the $[0, \infty]$-indexed interpolated module $M_c$
obtained by composing `interpSliceMorphism` with `interpSliceToModuleHom`. -/
noncomputable def interpSliceToModuleMorphism {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    [Finite Γ.apex.Poset]
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c →
      ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj s) :
    interpSliceModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l t ⟶
      interpModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l c :=
  interpSliceMorphism Γ ht0 ht1 hc0 hc1 hnt hbetween ≫
    interpSliceToModuleHom Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l c

@[simp]
theorem interpSliceToModuleMorphism_leftAdj {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    [Finite Γ.apex.Poset]
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hnt : ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t)
    (hbetween : ∀ s : ℝ, min t c < s → s < max t c →
      ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj s)
    (x : InterpSlice Γ.apex.Poset Γ.leftHom.leftAdj Γ.rightHom.leftAdj t) :
    (interpSliceToModuleMorphism Γ ht0 ht1 hc0 hc1 hnt hbetween).leftAdj x =
      (interpSliceMap Γ.leftHom.leftAdj Γ.rightHom.leftAdj t c x).1 := by
  dsimp only [interpSliceToModuleMorphism]
  rw [PersistenceModule.comp_leftAdj]
  rfl

/-- Quantitative displacement bound for $\alpha_{t,c}$: for every $x \in S_t$,
$d_{[0,\infty]}(x, \alpha_{t,c}(x)) \le \|\Gamma\| \cdot |t - c|$. -/
theorem edist_interpSliceMap_le {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    (htop : ∀ r : Γ.apex.Poset, Γ.leftHom.leftAdj r = ⊤ ↔ Γ.rightHom.leftAdj r = ⊤)
    {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (x : InterpSlice Γ.apex.Poset Γ.leftHom.leftAdj Γ.rightHom.leftAdj t) :
    edist x.1 (interpSliceMap Γ.leftHom.leftAdj Γ.rightHom.leftAdj t c x).1 ≤
      interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ * ENNReal.ofReal |t - c| := by
  let A := Classical.choose x.2
  have hA : interpLeft Γ.leftHom.leftAdj Γ.rightHom.leftAdj t A = x.1 :=
    Classical.choose_spec x.2
  change edist x.1 (interpLeft Γ.leftHom.leftAdj Γ.rightHom.leftAdj c A) ≤ _
  rw [← hA, interleavingCost_def]
  exact edist_interpLeft_le
    (fun r ↦ le_iSup (fun y ↦ edist (Γ.leftHom.leftAdj y) (Γ.rightHom.leftAdj y)) r)
    htop ht0 ht1 hc0 hc1 A

end InducedMorphisms

/-! ### 3. Example 7.3 (, `bottleneck.pdf`) -/

section Example73

private theorem ex62_left_eq_top_iff (K : Type u) [Field K]
    (r : (ex62Interleaving K).apex.Poset) :
    (ex62Interleaving K).leftHom.leftAdj r = (⊤ : ℝ≥0∞) ↔
      (ex62Interleaving K).rightHom.leftAdj r = (⊤ : ℝ≥0∞) := by
  by_contra hiff
  let a : ℝ≥0∞ := (ex62Interleaving K).leftHom.leftAdj r
  let b : ℝ≥0∞ := (ex62Interleaving K).rightHom.leftAdj r
  change ¬ (a = ⊤ ↔ b = ⊤) at hiff
  have hcost : interleavingCost (X := ℝ≥0∞) _root_.id _root_.id (ex62Interleaving K) ≤ 1 :=
    (ex62Interleaving_cost K).le
  have h1 : edist a b ≤ 1 :=
    (interleavingCost_le_iff (X := ℝ≥0∞) _root_.id _root_.id (ex62Interleaving K) 1).mp hcost r
  have hne : a ≠ b := fun h ↦ hiff (by simp [h])
  have hor : a = ⊤ ∨ b = ⊤ := by
    by_cases hL : a = ⊤
    · exact Or.inl hL
    · exact Or.inr (by_contra fun hR ↦ hiff ⟨fun h ↦ absurd h hL, fun h ↦ absurd h hR⟩)
  have htop : edist a b = ⊤ := (ENNReal.edist_eq_top_iff _ _).mpr ⟨hne, hor⟩
  rw [htop] at h1
  exact ENNReal.one_lt_top.not_ge h1

private theorem ex62_no_collision_open_half (K : Type u) [Field K] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ¬ IsCollisionCriticalPoint
      (fun r ↦ ((ex62Interleaving K).leftHom.leftAdj r : ℝ≥0∞))
      (fun r ↦ ((ex62Interleaving K).rightHom.leftAdj r : ℝ≥0∞)) s := by
  intro hcol
  have hsharp : s ∈ {t : ℝ | IsSharpCriticalPoint (ex62Interleaving K).leftHom.leftAdj
      (ex62Interleaving K).rightHom.leftAdj t} :=
    isCollisionCriticalPoint_imp_sharp hcol
  rw [ex62_sharpCriticalPoints K] at hsharp
  rcases (by simpa using hsharp : s = 0 ∨ s = 1 / 2 ∨ s = 1) with rfl | rfl | rfl <;> linarith

/-- **Example 7.3 (, `bottleneck.pdf`)**: the induced morphism
$(\alpha_{0.25, 0.5}, \beta_{0.5, 0.25}) : K_{0.25} \to K_{0.5}$ for the interpolation of
Example 6.12 (`ex62Interleaving`). -/
noncomputable def ex73InducedMorphism (K : Type u) [Field K] :
    @interpSliceModule K _ (ex62Module0 K) (ex62Module1 K) (ex62Interleaving K)
        (ex62Interleaving_finite K) _ _
        (ex62Interleaving K).leftHom.gc.monotone_l
        (ex62Interleaving K).rightHom.gc.monotone_l (1 / 4) ⟶
      @interpSliceModule K _ (ex62Module0 K) (ex62Module1 K) (ex62Interleaving K)
        (ex62Interleaving_finite K) _ _
        (ex62Interleaving K).leftHom.gc.monotone_l
        (ex62Interleaving K).rightHom.gc.monotone_l (1 / 2) :=
  @interpSliceMorphism K _ (ex62Module0Functor K) (ex62Module1Functor K)
    (ex62Module0_constructible K) (ex62Module1_constructible K) (ex62Interleaving K)
    (ex62Interleaving_finite K) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (ex62_no_collision_open_half K (by norm_num) (by norm_num))
    (fun s hs0 hs1 ↦ by
      rw [min_eq_left (by norm_num)] at hs0
      rw [max_eq_right (by norm_num)] at hs1
      exact ex62_no_collision_open_half K (by linarith) hs1)

theorem ex73InducedMorphism_leftAdj (K : Type u) [Field K] :
    (ex73InducedMorphism K).leftAdj =
      @interpSliceMap (ex62Interleaving K).apex.Poset inferInstance
        (ex62Interleaving K).leftHom.leftAdj
        (ex62Interleaving K).rightHom.leftAdj (1 / 4) (1 / 2) := by
  let _ : Finite (ex62Interleaving K).apex.Poset := ex62Interleaving_finite K
  dsimp only [ex73InducedMorphism]
  exact interpSliceMorphism_leftAdj _ _ _ _ _ _ _

private theorem ex62_exists_pair (K : Type u) [Field K] {a₀ a₁ : ℝ≥0∞}
    (ha : (a₀, a₁) ∈ ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3), (⊤, ⊤)} :
      Set (ℝ≥0∞ × ℝ≥0∞))) :
    ∃ r : (ex62Interleaving K).apex.Poset,
      ((ex62Interleaving K).leftHom.leftAdj r : ℝ≥0∞) = a₀ ∧
      ((ex62Interleaving K).rightHom.leftAdj r : ℝ≥0∞) = a₁ := by
  have hr : (a₀, a₁) ∈ Set.range (fun r : (ex62Interleaving K).apex.Poset ↦
      (((ex62Interleaving K).leftHom.leftAdj r : ℝ≥0∞),
       ((ex62Interleaving K).rightHom.leftAdj r : ℝ≥0∞))) :=
    (ex62Interleaving_pair_range K) ▸ ha
  rcases hr with ⟨r, hr_eq⟩
  exact ⟨r, congrArg Prod.fst hr_eq, congrArg Prod.snd hr_eq⟩

private noncomputable def ex62PtSlice (K : Type u) [Field K] (t : ℝ)
    (r : (ex62Interleaving K).apex.Poset) :
    InterpSlice (ex62Interleaving K).apex.Poset
      (ex62Interleaving K).leftHom.leftAdj (ex62Interleaving K).rightHom.leftAdj t :=
  interpSliceLeft (ex62Interleaving K).leftHom.leftAdj
    (ex62Interleaving K).rightHom.leftAdj t (LowerSet.Iic r)

private theorem ex62PtSlice_val (K : Type u) [Field K] (t : ℝ)
    (r : (ex62Interleaving K).apex.Poset) :
    (ex62PtSlice K t r).1 =
      interpFun (R := (ex62Interleaving K).apex.Poset)
        ((ex62Interleaving K).leftHom.leftAdj : (ex62Interleaving K).apex.Poset → ℝ≥0∞)
        ((ex62Interleaving K).rightHom.leftAdj : (ex62Interleaving K).apex.Poset → ℝ≥0∞)
        t r :=
  interpLeft_Iic (ex62Interleaving K).leftHom.gc.monotone_l
    (ex62Interleaving K).rightHom.gc.monotone_l t r

/-- **Example 7.3 (, `bottleneck.pdf`)**: explicit action of
$\alpha_{0.25, 0.5} : S_{0.25} \to S_{0.5}$ and its right adjoint $\beta_{0.5, 0.25} : S_{0.5} \to
S_{0.25}$ on the marked points $\{0.25, 0.75, 1.25, 1.75, 2.25, 2.75\} \subseteq S_{0.25}$ and
$\{0.5, 1.5, 2.5\} \subseteq S_{0.5}$. -/
theorem ex73_alpha_beta_values (K : Type u) [Field K] :
    ∃ (p25 p75 p125 p175 p225 p275 :
        InterpSlice (ex62Interleaving K).apex.Poset
          (ex62Interleaving K).leftHom.leftAdj (ex62Interleaving K).rightHom.leftAdj (1 / 4))
      (q5 q15 q25 :
        InterpSlice (ex62Interleaving K).apex.Poset
          (ex62Interleaving K).leftHom.leftAdj (ex62Interleaving K).rightHom.leftAdj (1 / 2)),
      p25.1 = ENNReal.ofReal (1 / 4) ∧ p75.1 = ENNReal.ofReal (3 / 4) ∧
      p125.1 = ENNReal.ofReal (5 / 4) ∧ p175.1 = ENNReal.ofReal (7 / 4) ∧
      p225.1 = ENNReal.ofReal (9 / 4) ∧ p275.1 = ENNReal.ofReal (11 / 4) ∧
      q5.1 = ENNReal.ofReal (1 / 2) ∧ q15.1 = ENNReal.ofReal (3 / 2) ∧
      q25.1 = ENNReal.ofReal (5 / 2) ∧
      (ex73InducedMorphism K).leftAdj p25 = q5 ∧
      (ex73InducedMorphism K).leftAdj p75 = q5 ∧
      (ex73InducedMorphism K).leftAdj p125 = q15 ∧
      (ex73InducedMorphism K).leftAdj p175 = q15 ∧
      (ex73InducedMorphism K).leftAdj p225 = q25 ∧
      (ex73InducedMorphism K).leftAdj p275 = q25 ∧
      (ex73InducedMorphism K).rightAdj q5 = p75 ∧
      (ex73InducedMorphism K).rightAdj q15 = p175 ∧
      (ex73InducedMorphism K).rightAdj q25 = p275 := by
  let _ : Finite (ex62Interleaving K).apex.Poset := ex62Interleaving_finite K
  obtain ⟨r01, hr01a, hr01b⟩ := ex62_exists_pair K (a₀ := 0) (a₁ := 1) (by simp)
  obtain ⟨r10, hr10a, hr10b⟩ := ex62_exists_pair K (a₀ := 1) (a₁ := 0) (by simp)
  obtain ⟨r12, hr12a, hr12b⟩ := ex62_exists_pair K (a₀ := 1) (a₁ := 2) (by simp)
  obtain ⟨r21, hr21a, hr21b⟩ := ex62_exists_pair K (a₀ := 2) (a₁ := 1) (by simp)
  obtain ⟨r23, hr23a, hr23b⟩ := ex62_exists_pair K (a₀ := 2) (a₁ := 3) (by simp)
  obtain ⟨r32, hr32a, hr32b⟩ := ex62_exists_pair K (a₀ := 3) (a₁ := 2) (by simp)
  let p25 := ex62PtSlice K (1 / 4) r01
  let p75 := ex62PtSlice K (1 / 4) r10
  let p125 := ex62PtSlice K (1 / 4) r12
  let p175 := ex62PtSlice K (1 / 4) r21
  let p225 := ex62PtSlice K (1 / 4) r23
  let p275 := ex62PtSlice K (1 / 4) r32
  let q5 := ex62PtSlice K (1 / 2) r01
  let q15 := ex62PtSlice K (1 / 2) r12
  let q25 := ex62PtSlice K (1 / 2) r23
  have evalPt : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : (ex62Interleaving K).apex.Poset)
      (a b : ℕ), ((ex62Interleaving K).leftHom.leftAdj r : ℝ≥0∞) = (a : ℝ≥0∞) →
      ((ex62Interleaving K).rightHom.leftAdj r : ℝ≥0∞) = (b : ℝ≥0∞) →
      (ex62PtSlice K t r).1 = ENNReal.ofReal ((1 - t) * a + t * b) := by
    intro t ht0 ht1 r a b ha hb
    rw [ex62PtSlice_val]
    have ha' : ((ex62Interleaving K).leftHom.leftAdj r : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by
      rw [ha]; exact ENNReal.natCast_ne_top a
    have hb' : ((ex62Interleaving K).rightHom.leftAdj r : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by
      rw [hb]; exact ENNReal.natCast_ne_top b
    rw [interpFun_eq_ofReal
      (f₀ := ((ex62Interleaving K).leftHom.leftAdj : (ex62Interleaving K).apex.Poset → ℝ≥0∞))
      (f₁ := ((ex62Interleaving K).rightHom.leftAdj : (ex62Interleaving K).apex.Poset → ℝ≥0∞))
      ha' hb' ht0 ht1, ha, hb]
    simp
  have hp25 : p25.1 = ENNReal.ofReal (1 / 4) := by
    rw [evalPt (1 / 4) (by norm_num) (by norm_num) r01 0 1 (by simpa using hr01a)
      (by simpa using hr01b)]
    norm_num
  have hp75 : p75.1 = ENNReal.ofReal (3 / 4) := by
    rw [evalPt (1 / 4) (by norm_num) (by norm_num) r10 1 0 (by simpa using hr10a)
      (by simpa using hr10b)]
    norm_num
  have hp125 : p125.1 = ENNReal.ofReal (5 / 4) := by
    rw [evalPt (1 / 4) (by norm_num) (by norm_num) r12 1 2 (by simpa using hr12a)
      (by simpa using hr12b)]
    norm_num
  have hp175 : p175.1 = ENNReal.ofReal (7 / 4) := by
    rw [evalPt (1 / 4) (by norm_num) (by norm_num) r21 2 1 (by simpa using hr21a)
      (by simpa using hr21b)]
    norm_num
  have hp225 : p225.1 = ENNReal.ofReal (9 / 4) := by
    rw [evalPt (1 / 4) (by norm_num) (by norm_num) r23 2 3 (by simpa using hr23a)
      (by simpa using hr23b)]
    norm_num
  have hp275 : p275.1 = ENNReal.ofReal (11 / 4) := by
    rw [evalPt (1 / 4) (by norm_num) (by norm_num) r32 3 2 (by simpa using hr32a)
      (by simpa using hr32b)]
    norm_num
  have hq5 : q5.1 = ENNReal.ofReal (1 / 2) := by
    rw [evalPt (1 / 2) (by norm_num) (by norm_num) r01 0 1 (by simpa using hr01a)
      (by simpa using hr01b)]
    norm_num
  have hq15 : q15.1 = ENNReal.ofReal (3 / 2) := by
    rw [evalPt (1 / 2) (by norm_num) (by norm_num) r12 1 2 (by simpa using hr12a)
      (by simpa using hr12b)]
    norm_num
  have hq25 : q25.1 = ENNReal.ofReal (5 / 2) := by
    rw [evalPt (1 / 2) (by norm_num) (by norm_num) r23 2 3 (by simpa using hr23a)
      (by simpa using hr23b)]
    norm_num
  have hmap : ∀ r, (ex73InducedMorphism K).leftAdj (ex62PtSlice K (1 / 4) r) =
      ex62PtSlice K (1 / 2) r := fun r ↦ by
    change interpSliceMap _ _ (1 / 4) (1 / 2) (interpSliceLeft _ _ (1 / 4) (LowerSet.Iic r)) =
      interpSliceLeft _ _ (1 / 2) (LowerSet.Iic r)
    exact interpSliceMap_interpSliceLeft
      (ex62Interleaving K).leftHom.gc (ex62Interleaving K).rightHom.gc
      (t := 1 / 4) (c := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ex62_no_collision_open_half K (by norm_num) (by norm_num))
      (fun s hs0 hs1 ↦ by
        rw [min_eq_left (by norm_num)] at hs0
        rw [max_eq_right (by norm_num)] at hs1
        exact ex62_no_collision_open_half K (by linarith) hs1)
      (LowerSet.Iic r)
  have hq5_r10 : ex62PtSlice K (1 / 2) r10 = q5 := by
    apply Subtype.ext
    rw [hq5, evalPt (1 / 2) (by norm_num) (by norm_num) r10 1 0 (by simpa using hr10a)
      (by simpa using hr10b)]
    norm_num
  have hq15_r21 : ex62PtSlice K (1 / 2) r21 = q15 := by
    apply Subtype.ext
    rw [hq15, evalPt (1 / 2) (by norm_num) (by norm_num) r21 2 1 (by simpa using hr21a)
      (by simpa using hr21b)]
    norm_num
  have hq25_r32 : ex62PtSlice K (1 / 2) r32 = q25 := by
    apply Subtype.ext
    rw [hq25, evalPt (1 / 2) (by norm_num) (by norm_num) r32 3 2 (by simpa using hr32a)
      (by simpa using hr32b)]
    norm_num
  have hgc : GaloisConnection (ex73InducedMorphism K).leftAdj (ex73InducedMorphism K).rightAdj :=
    (ex73InducedMorphism K).gc
  have hupper_le : ∀ (q : InterpSlice (ex62Interleaving K).apex.Poset
      (ex62Interleaving K).leftHom.leftAdj (ex62Interleaving K).rightHom.leftAdj (1 / 2)),
      q.1 ≤ ENNReal.ofReal (5 / 2) →
      ∀ (x : InterpSlice (ex62Interleaving K).apex.Poset
        (ex62Interleaving K).leftHom.leftAdj (ex62Interleaving K).rightHom.leftAdj (1 / 4)),
        (ex73InducedMorphism K).leftAdj x ≤ q → x.1 ≤ q.1 + ENNReal.ofReal (1 / 4) := by
    intro q _ x hx
    have hdisp := edist_interpSliceMap_le (ex62Interleaving K) (ex62_left_eq_top_iff K)
      (t := 1 / 4) (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
    have hcost : interleavingCost (X := ℝ≥0∞) _root_.id _root_.id (ex62Interleaving K) ≤ 1 :=
      (ex62Interleaving_cost K).le
    have habs : |(1 / 4 : ℝ) - 1 / 2| = 1 / 4 := by norm_num
    rw [habs] at hdisp
    have hmul : interleavingCost (X := ℝ≥0∞) _root_.id _root_.id (ex62Interleaving K) *
        ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (1 / 4) :=
      (mul_le_mul_left hcost (ENNReal.ofReal (1 / 4))).trans (by rw [one_mul])
    have hed : edist x.1 ((ex73InducedMorphism K).leftAdj x).1 ≤ ENNReal.ofReal (1 / 4) :=
      (show edist x.1 (interpSliceMap _ _ (1 / 4) (1 / 2) x).1 ≤ _ from hdisp).trans hmul
    have hle_add := (ENNReal.edist_le_iff_le_add_right _ _ _).mp hed
    exact hle_add.1.trans (add_le_add_left (show ((ex73InducedMorphism K).leftAdj x).1 ≤
      q.1 from hx) _)
  have hr_upper : ∀ (q : InterpSlice (ex62Interleaving K).apex.Poset
      (ex62Interleaving K).leftHom.leftAdj (ex62Interleaving K).rightHom.leftAdj (1 / 2)),
      q.1 ≤ ENNReal.ofReal (5 / 2) →
      ((ex73InducedMorphism K).rightAdj q).1 ≤ q.1 + ENNReal.ofReal (1 / 4) := by
    intro q hq
    exact hupper_le q hq ((ex73InducedMorphism K).rightAdj q) ((hgc _ q).mpr le_rfl)
  have hbeta5 : (ex73InducedMorphism K).rightAdj q5 = p75 := by
    apply le_antisymm
    · change ((ex73InducedMorphism K).rightAdj q5).1 ≤ p75.1
      have h1 := hr_upper q5 (hq5 ▸ ENNReal.ofReal_le_ofReal (by norm_num))
      rw [hq5, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
      have hsum : ENNReal.ofReal ((1 / 2 : ℝ) + 1 / 4) = ENNReal.ofReal (3 / 4) := by norm_num
      exact h1.trans (hsum.trans hp75.symm).le
    · exact (hgc p75 q5).mp (by rw [hmap r10, hq5_r10]; exact le_rfl)
  have hbeta15 : (ex73InducedMorphism K).rightAdj q15 = p175 := by
    apply le_antisymm
    · change ((ex73InducedMorphism K).rightAdj q15).1 ≤ p175.1
      have h1 := hr_upper q15 (hq15 ▸ ENNReal.ofReal_le_ofReal (by norm_num))
      rw [hq15, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
      have hsum : ENNReal.ofReal ((3 / 2 : ℝ) + 1 / 4) = ENNReal.ofReal (7 / 4) := by norm_num
      exact h1.trans (hsum.trans hp175.symm).le
    · exact (hgc p175 q15).mp (by rw [hmap r21, hq15_r21]; exact le_rfl)
  have hbeta25 : (ex73InducedMorphism K).rightAdj q25 = p275 := by
    apply le_antisymm
    · change ((ex73InducedMorphism K).rightAdj q25).1 ≤ p275.1
      have h1 := hr_upper q25 (hq25 ▸ le_rfl)
      rw [hq25, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 5 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
      have hsum : ENNReal.ofReal ((5 / 2 : ℝ) + 1 / 4) = ENNReal.ofReal (11 / 4) := by norm_num
      exact h1.trans (hsum.trans hp275.symm).le
    · exact (hgc p275 q25).mp (by rw [hmap r32, hq25_r32]; exact le_rfl)
  refine ⟨p25, p75, p125, p175, p225, p275, q5, q15, q25,
    hp25, hp75, hp125, hp175, hp225, hp275, hq5, hq15, hq25,
    hmap r01, ?_, hmap r12, ?_, hmap r23, ?_, hbeta5, hbeta15, hbeta25⟩
  · rw [hmap r10, hq5_r10]
  · rw [hmap r21, hq15_r21]
  · rw [hmap r32, hq25_r32]

end Example73

end Papers.arxiv_2201_06650
