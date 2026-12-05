module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audie Warren, "Incidences of Cubic Curves
   in Finite Fields", arXiv:2211.09465, https://arxiv.org/abs/2211.09465. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09465.PlaneCurve

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Positivity
import Papers.arxiv_2211_09465.RichPoints

/-!
# Line-Curve Stevens–de Zeeuw Bridges, KST Crossover Regime, and Canonical Cubic Graph Curves

This module bridges the prime-field Stevens–de Zeeuw point–line incidence and $t$-rich point bounds
onto degree-`1` families in `AffinePlaneCurve (ZMod p)`, establishes the real-exponent crossover and
improvement inequalities comparing the main cubic curve bounds against Kővári–Sós–Turán, and
constructs the canonical depressed cubic graph family $Y = X^3 + a X + b$ together with a concrete
prime-field witness over `ZMod 11` for Audie Warren's *Incidences of Cubic Curves in Finite Fields*
(`arxiv-2211.09465`).

## Main declarations

- `AffinePlaneCurve.richCurvePoints`, `AffinePlaneCurve.richCurvePoints_def`,
  `AffinePlaneCurve.mem_richCurvePoints_iff`, `AffinePlaneCurve.richCurvePoints_empty_of_pos`,
  `AffinePlaneCurve.richCurvePoints_anti_right`, `AffinePlaneCurve.richCurvePoints_mono_left`:
  $t$-rich point set in `F × F` with respect to a curve family in `AffinePlaneCurve F`.
- `AffinePlaneCurve.exists_const_curveIncidences_lines_le_stevensDeZeeuw_of_le_mul`,
  `AffinePlaneCurve.exists_const_curveIncidences_lines_le_stevensDeZeeuw`:
  Stevens–de Zeeuw point–line incidence bound on line families in `AffinePlaneCurve (ZMod p)`.
- `AffinePlaneCurve.exists_const_card_richCurvePoints_le_stevensDeZeeuw_of_le_mul`,
  `AffinePlaneCurve.exists_const_card_richCurvePoints_le_stevensDeZeeuw`:
  Stevens–de Zeeuw $t$-rich point bound on line families in `AffinePlaneCurve (ZMod p)`.
- `AffinePlaneCurve.cubic_main2_or_kst_half_le_main1_term`,
  `AffinePlaneCurve.cubic_incidence_improvement_regime`:
  crossover inequalities at $|P|^{32/11}$ and strict improvement regime
  $|P|^{35/8} \le |C| \le |P|^{40/3}$ over the Kővári–Sós–Turán bounds.
- `AffinePlaneCurve.cubicGraphPoly`, `AffinePlaneCurve.totalDegree_cubicGraphPoly`,
  `AffinePlaneCurve.cubicGraphPoly_ne_zero`, `AffinePlaneCurve.irreducible_cubicGraphPoly`:
  canonical bivariate polynomial $X_1 - X_0^3 - a X_0 - b$ of total degree `3` and its
  irreducibility over any field `F`.
- `AffinePlaneCurve.cubicGraphCurve`, `AffinePlaneCurve.mem_cubicGraphCurve_iff`,
  `AffinePlaneCurve.isCubic_cubicGraphCurve`, `AffinePlaneCurve.isIrreducible_cubicGraphCurve`,
  `AffinePlaneCurve.cubicGraphCurve_injective`, `AffinePlaneCurve.cubicGraphPoints`,
  `AffinePlaneCurve.card_cubicGraphPoints`, `AffinePlaneCurve.mem_cubicGraphPoints_iff`,
  `AffinePlaneCurve.card_filter_mem_cubicGraphCurve`:
  irreducible cubic graph curves $Y = X^3 + a X + b$ and their rational point sets over finite
  fields.
- `AffinePlaneCurve.witness_zmod11_cubicGraph`:
  concrete non-vacuity witness over `ZMod 11` certifying $|P| = 11 \le 11^{15/13}$, two distinct
  irreducible cubics, a $7$-point subset $S \subseteq P$, nonemptiness of `richCurvesThrough` and
  `richCurves` at richness $k = 11$, and `12 ≤ curveIncidences P C`.

## Source correspondence

All references below correspond to `cubicpaper.tex`:
-  (line 56):
  `AffinePlaneCurve.exists_const_curveIncidences_lines_le_stevensDeZeeuw_of_le_mul`,
  `AffinePlaneCurve.exists_const_curveIncidences_lines_le_stevensDeZeeuw`.
- Section 1, lines 80–82 (comparison with Kővári–Sós–Turán bounds and range
  $|P|^{35/8} \le |C| \le |P|^{40/3}$):
  `AffinePlaneCurve.cubic_main2_or_kst_half_le_main1_term`,
  `AffinePlaneCurve.cubic_incidence_improvement_regime`.
-  (line 136):
  `AffinePlaneCurve.richCurvePoints`,
  `AffinePlaneCurve.exists_const_card_richCurvePoints_le_stevensDeZeeuw_of_le_mul`,
  `AffinePlaneCurve.exists_const_card_richCurvePoints_le_stevensDeZeeuw`.
- Section 1 & Section 2.1 (, , lines 67–96, intended-domain
  witness):
  `AffinePlaneCurve.cubicGraphPoly`, `AffinePlaneCurve.cubicGraphCurve`,
  `AffinePlaneCurve.cubicGraphPoints`, `AffinePlaneCurve.witness_zmod11_cubicGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_09465

namespace AffinePlaneCurve

/-! ### 1. Stevens–de Zeeuw Point–Line Incidence and $t$-Rich Point Bounds on `AffinePlaneCurve` -/

section RichCurvePointsAPI

variable {F : Type*} [Field F] [Fintype F]

/-- The finite set of $t$-rich points in `F × F` with respect to a curve family `L` in
`AffinePlaneCurve F`, consisting of all points `q : F × F` incident to at least `t` curves of `L`.
-/
noncomputable def richCurvePoints (L : Finset (AffinePlaneCurve F)) (t : ℕ) : Finset (F × F) := by
  classical exact Finset.univ.filter fun q ↦ t ≤ (L.filter (q ∈ ·)).card

@[simp, grind =] theorem mem_richCurvePoints_iff {L : Finset (AffinePlaneCurve F)} {t : ℕ}
    {q : F × F} [DecidablePred fun γ : AffinePlaneCurve F ↦ q ∈ γ] :
    q ∈ richCurvePoints L t ↔ t ≤ (L.filter (q ∈ ·)).card := by
  unfold richCurvePoints; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hflt :
      @Finset.filter (AffinePlaneCurve F) (q ∈ ·) (Classical.decPred _) L = L.filter (q ∈ ·) :=
    Subsingleton.elim (Classical.decPred _) _ ▸ rfl
  rw [hflt]

/-- Definitional expansion of `AffinePlaneCurve.richCurvePoints`. -/
theorem richCurvePoints_def (L : Finset (AffinePlaneCurve F)) (t : ℕ)
    [∀ q : F × F, DecidablePred fun γ : AffinePlaneCurve F ↦ q ∈ γ] :
    richCurvePoints L t = Finset.univ.filter fun q ↦ t ≤ (L.filter (q ∈ ·)).card := by ext q; simp

@[simp, grind =] theorem richCurvePoints_empty_of_pos {t : ℕ} (ht : 0 < t) :
    richCurvePoints (∅ : Finset (AffinePlaneCurve F)) t = ∅ := by
  classical ext q; simp [ht.not_ge]

/-- Antitonicity of `richCurvePoints` in the richness threshold `t`. -/
theorem richCurvePoints_anti_right {L : Finset (AffinePlaneCurve F)} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    richCurvePoints L t₂ ⊆ richCurvePoints L t₁ := by
  classical exact fun _ hq ↦ mem_richCurvePoints_iff.mpr (ht.trans (mem_richCurvePoints_iff.mp hq))

/-- Monotonicity of `richCurvePoints` in the curve family `L`. -/
theorem richCurvePoints_mono_left {L₁ L₂ : Finset (AffinePlaneCurve F)} {t : ℕ} (hL : L₁ ⊆ L₂) :
    richCurvePoints L₁ t ⊆ richCurvePoints L₂ t := by
  classical
  intro _ hq
  exact mem_richCurvePoints_iff.mpr
    ((mem_richCurvePoints_iff.mp hq).trans (Finset.card_le_card (Finset.filter_subset_filter _ hL)))

private lemma richCurvePoints_image_ofAffineLine_eq [DecidableEq F]
    [DecidableEq (AffinePlaneCurve F)] (L : Finset (FiniteFieldIncidence.AffineLine F)) (t : ℕ) :
    richCurvePoints (L.image ofAffineLine) t = richPoints L t := by
  classical
  ext q
  rw [mem_richCurvePoints_iff, mem_richPoints_iff]
  have hflt :
      (L.image ofAffineLine).filter (q ∈ ·) =
        (L.filter fun ℓ ↦ ℓ.mem q).image ofAffineLine := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨fun ⟨⟨ℓ, hℓ, hγ⟩, hq⟩ ↦ ⟨ℓ, ⟨hℓ, ?_⟩, hγ⟩, fun ⟨ℓ, ⟨hℓ, hq⟩, hγ⟩ ↦ ⟨⟨ℓ, hℓ, hγ⟩, ?_⟩⟩
    · rwa [← mem_ofAffineLine_iff, hγ]
    · rwa [← hγ, mem_ofAffineLine_iff]
  rw [hflt, Finset.card_image_of_injective _ ofAffineLine_injective]

end RichCurvePointsAPI

section StevensDeZeeuwLines

private lemma exists_finset_affineLine_image_eq {F : Type*} [Field F]
    [DecidableEq (AffinePlaneCurve F)] {L : Finset (AffinePlaneCurve F)} (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    ∃ L' : Finset (FiniteFieldIncidence.AffineLine F),
      L'.card = L.card ∧ L'.image ofAffineLine = L := by
  classical
  let φ : ↥L → FiniteFieldIncidence.AffineLine F :=
    fun ℓ ↦ (affineLineEquiv F).symm ⟨ℓ.1, hL ℓ.1 ℓ.2⟩
  have hφ_inj : Function.Injective φ := fun a b h ↦ by
    have heq : (⟨a.1, hL a.1 a.2⟩ : {γ : AffinePlaneCurve F // γ.IsLine}) = ⟨b.1, hL b.1 b.2⟩ :=
      (affineLineEquiv F).symm.injective h
    exact Subtype.ext (Subtype.mk.inj heq)
  refine ⟨L.attach.image φ,
    (Finset.card_image_of_injective _ hφ_inj).trans Finset.card_attach, ?_⟩
  rw [Finset.image_image]
  have hcomp : ofAffineLine ∘ φ = Subtype.val :=
    funext fun x ↦ congrArg Subtype.val ((affineLineEquiv F).apply_symm_apply ⟨x.1, hL x.1 x.2⟩)
  rw [hcomp, Finset.attach_image_val]

/-- **Stevens–de Zeeuw point–line incidence bound on `AffinePlaneCurve (ZMod p)` (parameterized
cutoff)**: for every `C₀ ≥ 0`, there exists `C > 0` such that for every prime `p`, point set
`P ⊆ ZMod p × ZMod p` with `|P| ≤ C₀ * p^(15/13)`, and finite line family
`L ⊆ AffinePlaneCurve (ZMod p)` (`∀ ℓ ∈ L, ℓ.IsLine`),
`curveIncidences P L ≤ C * ((|P| * |L|)^(11/15) + |P| + |L|)`. -/
theorem exists_const_curveIncidences_lines_le_stevensDeZeeuw_of_le_mul {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
        (L : Finset (AffinePlaneCurve (ZMod p))),
        (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) →
        (∀ ℓ ∈ L, ℓ.IsLine) →
        (curveIncidences P L : ℝ) ≤
          C * (((P.card : ℝ) * (L.card : ℝ)) ^ (11 / 15 : ℝ) +
            (P.card : ℝ) + (L.card : ℝ)) := by
  obtain ⟨C, hCpos, hSdZ⟩ :=
    exists_const_pointLineIncidences_le_stevensDeZeeuw_of_le_mul hC₀
  refine ⟨C, hCpos, fun p _ P L hcut hL ↦ ?_⟩
  classical
  obtain ⟨L', _, himg⟩ := exists_finset_affineLine_image_eq hL
  rw [← himg, curveIncidences_image_ofAffineLine_eq,
    Finset.card_image_of_injective _ ofAffineLine_injective]
  exact hSdZ p P L' hcut

/-- **Stevens–de Zeeuw point–line incidence bound on `AffinePlaneCurve (ZMod p)`**: there exists an
absolute constant `C > 0` such that for every prime `p`, point set `P ⊆ ZMod p × ZMod p` with
`|P| ≤ p^(15/13)`, and finite line family `L ⊆ AffinePlaneCurve (ZMod p)` (`∀ ℓ ∈ L, ℓ.IsLine`),
`curveIncidences P L ≤ C * ((|P| * |L|)^(11/15) + |P| + |L|)`. -/
theorem exists_const_curveIncidences_lines_le_stevensDeZeeuw :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
        (L : Finset (AffinePlaneCurve (ZMod p))),
        (P.card : ℝ) ≤ (p : ℝ) ^ (15 / 13 : ℝ) →
        (∀ ℓ ∈ L, ℓ.IsLine) →
        (curveIncidences P L : ℝ) ≤
          C * (((P.card : ℝ) * (L.card : ℝ)) ^ (11 / 15 : ℝ) +
            (P.card : ℝ) + (L.card : ℝ)) := by
  obtain ⟨C, hCpos, hbound⟩ :=
    exists_const_curveIncidences_lines_le_stevensDeZeeuw_of_le_mul (C₀ := 1) zero_le_one
  exact ⟨C, hCpos, fun p _ P L hcut hL ↦ hbound p P L (by simpa using hcut) hL⟩

/-- **Stevens–de Zeeuw $t$-rich point bound on `AffinePlaneCurve (ZMod p)` (parameterized cutoff)**:
for every `C₀ ≥ 0`, there exists `C > 0` such that for every prime `p`, finite line family
`L ⊆ AffinePlaneCurve (ZMod p)` (`∀ ℓ ∈ L, ℓ.IsLine`) with `|L| ≤ C₀ * p^(15/13)`, and integer
`t ≥ 2`, `|richCurvePoints L t| ≤ C * (|L|^(11/4) / t^(15/4) + |L| / t)`. -/
theorem exists_const_card_richCurvePoints_le_stevensDeZeeuw_of_le_mul {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Finset (AffinePlaneCurve (ZMod p))) (t : ℕ),
        (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) →
        (∀ ℓ ∈ L, ℓ.IsLine) →
        2 ≤ t →
        ((richCurvePoints L t).card : ℝ) ≤
          C * ((L.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) +
            (L.card : ℝ) / (t : ℝ)) := by
  obtain ⟨C, hCpos, hSdZ⟩ :=
    exists_const_card_richPoints_le_stevensDeZeeuw_of_le_mul hC₀
  refine ⟨C, hCpos, fun p _ L t hcut hL ht ↦ ?_⟩
  classical
  obtain ⟨L', hcard, himg⟩ := exists_finset_affineLine_image_eq hL
  have hcut' : (L'.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) := hcard.symm ▸ hcut
  rw [← himg, richCurvePoints_image_ofAffineLine_eq,
    Finset.card_image_of_injective _ ofAffineLine_injective]
  exact hSdZ p L' t hcut' ht

/-- **Stevens–de Zeeuw $t$-rich point bound on `AffinePlaneCurve (ZMod p)`**: there exists an
absolute constant `C > 0` such that for every prime `p`, finite line family
`L ⊆ AffinePlaneCurve (ZMod p)` (`∀ ℓ ∈ L, ℓ.IsLine`) with `|L| ≤ p^(15/13)`, and integer `t ≥ 2`,
`|richCurvePoints L t| ≤ C * (|L|^(11/4) / t^(15/4) + |L| / t)`. -/
theorem exists_const_card_richCurvePoints_le_stevensDeZeeuw :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Finset (AffinePlaneCurve (ZMod p))) (t : ℕ),
        (L.card : ℝ) ≤ (p : ℝ) ^ (15 / 13 : ℝ) →
        (∀ ℓ ∈ L, ℓ.IsLine) →
        2 ≤ t →
        ((richCurvePoints L t).card : ℝ) ≤
          C * ((L.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) +
            (L.card : ℝ) / (t : ℝ)) := by
  obtain ⟨C, hCpos, hbound⟩ :=
    exists_const_card_richCurvePoints_le_stevensDeZeeuw_of_le_mul (C₀ := 1) zero_le_one
  exact ⟨C, hCpos, fun p _ L t hcut hL ht ↦ hbound p L t (by simpa using hcut) hL ht⟩

end StevensDeZeeuwLines

/-! ### 2. Kővári–Sós–Turán Crossover and Improvement Regime -/

section CrossoverRegime

/-- **Crossover comparison at `M = N^(32/11)`**: for any reals `N ≥ 1` and `M ≥ 1`, if
`N^(32/11) ≤ M` then the secondary dualized cubic term `N^(71/43) * M^(28/43)` is dominated by
`(N * M)^(39/43)`, whereas if `M ≤ N^(32/11)` then the Kővári–Sós–Turán term `N^(1/2) * M` is
dominated by `(N * M)^(39/43)`. -/
theorem cubic_main2_or_kst_half_le_main1_term {N M : ℝ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (N ^ (32 / 11 : ℝ) ≤ M →
      N ^ (71 / 43 : ℝ) * M ^ (28 / 43 : ℝ) ≤ (N * M) ^ (39 / 43 : ℝ)) ∧
    (M ≤ N ^ (32 / 11 : ℝ) →
      N ^ (1 / 2 : ℝ) * M ≤ (N * M) ^ (39 / 43 : ℝ)) := by
  have hNpos : 0 < N := by linarith
  have hMpos : 0 < M := by linarith
  refine ⟨fun hge ↦ ?_, fun hle ↦ ?_⟩
  · have hpow : N ^ (32 / 43 : ℝ) ≤ M ^ (11 / 43 : ℝ) := by
      calc N ^ (32 / 43 : ℝ)
          = (N ^ (32 / 11 : ℝ)) ^ (11 / 43 : ℝ) := by
            rw [← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ M ^ (11 / 43 : ℝ) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
    calc N ^ (71 / 43 : ℝ) * M ^ (28 / 43 : ℝ)
        = (N ^ (39 / 43 : ℝ) * N ^ (32 / 43 : ℝ)) * M ^ (28 / 43 : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ (N ^ (39 / 43 : ℝ) * M ^ (11 / 43 : ℝ)) * M ^ (28 / 43 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = N ^ (39 / 43 : ℝ) * (M ^ (11 / 43 : ℝ) * M ^ (28 / 43 : ℝ)) := by ring
      _ = N ^ (39 / 43 : ℝ) * M ^ (39 / 43 : ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
      _ = (N * M) ^ (39 / 43 : ℝ) := (Real.mul_rpow hNpos.le hMpos.le).symm
  · have hle' : M ≤ N ^ (35 / 8 : ℝ) :=
      hle.trans (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
    have hpow : M ^ (4 / 43 : ℝ) ≤ N ^ (35 / 86 : ℝ) := by
      calc M ^ (4 / 43 : ℝ)
          ≤ (N ^ (35 / 8 : ℝ)) ^ (4 / 43 : ℝ) :=
            Real.rpow_le_rpow hMpos.le hle' (by norm_num)
        _ = N ^ (35 / 86 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
    calc N ^ (1 / 2 : ℝ) * M
        = N ^ (1 / 2 : ℝ) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = N ^ (1 / 2 : ℝ) * (M ^ (4 / 43 : ℝ) * M ^ (39 / 43 : ℝ)) := by
          rw [← Real.rpow_add hMpos]; norm_num
      _ ≤ N ^ (1 / 2 : ℝ) * (N ^ (35 / 86 : ℝ) * M ^ (39 / 43 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
      _ = (N ^ (1 / 2 : ℝ) * N ^ (35 / 86 : ℝ)) * M ^ (39 / 43 : ℝ) := by ring
      _ = N ^ (39 / 43 : ℝ) * M ^ (39 / 43 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      _ = (N * M) ^ (39 / 43 : ℝ) := (Real.mul_rpow hNpos.le hMpos.le).symm

/-- **Cubic incidence improvement regime (`N^(35/8) ≤ M ≤ N^(40/3)`)**: for any reals `N ≥ 1` and
`M` satisfying `N^(35/8) ≤ M ≤ N^(40/3)`, the main exponent term `(N * M)^(39/43)` improves upon
both Kővári–Sós–Turán terms `N * M^(9/10)` and `N^(1/2) * M` while simultaneously dominating the
secondary term `N^(71/43) * M^(28/43)`. -/
theorem cubic_incidence_improvement_regime {N M : ℝ} (hN : 1 ≤ N)
    (hM_low : N ^ (35 / 8 : ℝ) ≤ M) (hM_high : M ≤ N ^ (40 / 3 : ℝ)) :
    (N * M) ^ (39 / 43 : ℝ) ≤ min (N * M ^ (9 / 10 : ℝ)) (N ^ (1 / 2 : ℝ) * M) ∧
      N ^ (71 / 43 : ℝ) * M ^ (28 / 43 : ℝ) ≤ (N * M) ^ (39 / 43 : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hM : 1 ≤ M := (Real.one_le_rpow hN (by norm_num)).trans hM_low
  have hMpos : 0 < M := by linarith
  refine ⟨le_min ?_ ?_, (cubic_main2_or_kst_half_le_main1_term hN hM).1
    ((Real.rpow_le_rpow_of_exponent_le hN (by norm_num)).trans hM_low)⟩
  · have hpow : M ^ (3 / 430 : ℝ) ≤ N ^ (4 / 43 : ℝ) := by
      calc M ^ (3 / 430 : ℝ)
          ≤ (N ^ (40 / 3 : ℝ)) ^ (3 / 430 : ℝ) :=
            Real.rpow_le_rpow hMpos.le hM_high (by norm_num)
        _ = N ^ (4 / 43 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
    calc (N * M) ^ (39 / 43 : ℝ)
        = N ^ (39 / 43 : ℝ) * M ^ (39 / 43 : ℝ) := Real.mul_rpow hNpos.le hMpos.le
      _ = N ^ (39 / 43 : ℝ) * (M ^ (3 / 430 : ℝ) * M ^ (9 / 10 : ℝ)) := by
          rw [← Real.rpow_add hMpos]; norm_num
      _ ≤ N ^ (39 / 43 : ℝ) * (N ^ (4 / 43 : ℝ) * M ^ (9 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
      _ = (N ^ (39 / 43 : ℝ) * N ^ (4 / 43 : ℝ)) * M ^ (9 / 10 : ℝ) := by ring
      _ = N ^ (1 : ℝ) * M ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      _ = N * M ^ (9 / 10 : ℝ) := by rw [Real.rpow_one]
  · have hpow : N ^ (35 / 86 : ℝ) ≤ M ^ (4 / 43 : ℝ) := by
      calc N ^ (35 / 86 : ℝ)
          = (N ^ (35 / 8 : ℝ)) ^ (4 / 43 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ M ^ (4 / 43 : ℝ) := Real.rpow_le_rpow (by positivity) hM_low (by norm_num)
    calc (N * M) ^ (39 / 43 : ℝ)
        = N ^ (39 / 43 : ℝ) * M ^ (39 / 43 : ℝ) := Real.mul_rpow hNpos.le hMpos.le
      _ = (N ^ (1 / 2 : ℝ) * N ^ (35 / 86 : ℝ)) * M ^ (39 / 43 : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ (N ^ (1 / 2 : ℝ) * M ^ (4 / 43 : ℝ)) * M ^ (39 / 43 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = N ^ (1 / 2 : ℝ) * (M ^ (4 / 43 : ℝ) * M ^ (39 / 43 : ℝ)) := by ring
      _ = N ^ (1 / 2 : ℝ) * M ^ (1 : ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
      _ = N ^ (1 / 2 : ℝ) * M := by rw [Real.rpow_one]

end CrossoverRegime

/-! ### 3. Canonical Irreducible Cubic Graph Curves `Y = X^3 + a X + b` and `ZMod 11` Witness -/

section CubicGraphCurve

variable {F : Type*} [Field F]

/-- Canonical defining bivariate polynomial `X_1 - X_0^3 - a X_0 - b` of the depressed cubic graph
curve `Y = X^3 + a X + b` over `F`. -/
noncomputable def cubicGraphPoly (a b : F) : MvPolynomial (Fin 2) F :=
  MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C b

/-- Definitional expansion of `AffinePlaneCurve.cubicGraphPoly`. -/
theorem cubicGraphPoly_def (a b : F) :
    cubicGraphPoly a b =
      MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C a * MvPolynomial.X 0 -
        MvPolynomial.C b := rfl

private lemma coeff_cubicGraphPoly (a b : F) (s : Fin 2 →₀ ℕ) :
    (cubicGraphPoly a b).coeff s =
      (if Finsupp.single 1 1 = s then 1 else 0) -
        (if Finsupp.single 0 3 = s then 1 else 0) -
        a * (if Finsupp.single 0 1 = s then 1 else 0) -
        (if 0 = s then b else 0) := by
  rw [cubicGraphPoly_def, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_X, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C]

private lemma coeff_cubicGraphPoly_single_one_one (a b : F) :
    (cubicGraphPoly a b).coeff (Finsupp.single 1 1) = 1 := by
  rw [coeff_cubicGraphPoly]
  simp [Finsupp.single_eq_single_iff, Finsupp.single_eq_zero, eq_comm (a := (0 : Fin 2 →₀ ℕ))]

private lemma coeff_cubicGraphPoly_single_zero_three (a b : F) :
    (cubicGraphPoly a b).coeff (Finsupp.single 0 3) = -1 := by
  rw [coeff_cubicGraphPoly]
  simp [Finsupp.single_eq_single_iff, Finsupp.single_eq_zero, eq_comm (a := (0 : Fin 2 →₀ ℕ))]

private lemma coeff_cubicGraphPoly_single_zero_one (a b : F) :
    (cubicGraphPoly a b).coeff (Finsupp.single 0 1) = -a := by
  rw [coeff_cubicGraphPoly]
  simp [Finsupp.single_eq_single_iff, Finsupp.single_eq_zero, eq_comm (a := (0 : Fin 2 →₀ ℕ))]

private lemma coeff_cubicGraphPoly_zero (a b : F) : (cubicGraphPoly a b).coeff 0 = -b := by
  rw [coeff_cubicGraphPoly]; simp [Finsupp.single_eq_zero]

@[simp, grind =]
theorem totalDegree_cubicGraphPoly (a b : F) : (cubicGraphPoly a b).totalDegree = 3 := by
  refine le_antisymm ?_ ?_
  · rw [cubicGraphPoly_def]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
          (by rw [MvPolynomial.totalDegree_X_pow])))
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp))))
      (by simp))
  · have hcoeff : (cubicGraphPoly a b).coeff (Finsupp.single 0 3) ≠ 0 := by
      rw [coeff_cubicGraphPoly_single_zero_three]
      exact neg_ne_zero.mpr one_ne_zero
    simpa [Finsupp.sum_single_index] using
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)

/-- The bivariate polynomial `cubicGraphPoly a b` is nonzero over every field `F`. -/
theorem cubicGraphPoly_ne_zero (a b : F) : cubicGraphPoly a b ≠ 0 := fun h0 ↦ by
  have h := totalDegree_cubicGraphPoly a b
  rw [h0, MvPolynomial.totalDegree_zero] at h
  omega

variable (F) in
private noncomputable def cubicGraphAlgEquiv :
    MvPolynomial (Fin 2) F ≃ₐ[F] Polynomial (MvPolynomial (Fin 1) F) :=
  (MvPolynomial.renameEquiv F (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv F 1)

/-- The bivariate polynomial `cubicGraphPoly a b = X_1 - X_0^3 - a X_0 - b` is irreducible in
`MvPolynomial (Fin 2) F` over every field `F`, since under the variable-swapped `finSuccEquiv`
isomorphism `F[X_0, X_1] ≃+* (F[X_0])[T]` it is the monic linear polynomial
`T - (X_0^3 + a X_0 + b)` over the integral domain `F[X_0]`. -/
theorem irreducible_cubicGraphPoly (a b : F) : Irreducible (cubicGraphPoly a b) := by
  have heX1 : cubicGraphAlgEquiv F (MvPolynomial.X 1) = Polynomial.X := by
    dsimp only [cubicGraphAlgEquiv]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_right, MvPolynomial.finSuccEquiv_X_zero]
  have heX0 : cubicGraphAlgEquiv F (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
    dsimp only [cubicGraphAlgEquiv]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_left]
    exact MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have heC : ∀ c : F, cubicGraphAlgEquiv F (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c ↦ by
    dsimp only [cubicGraphAlgEquiv]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
      MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  have himg : cubicGraphAlgEquiv F (cubicGraphPoly a b) =
      Polynomial.X - Polynomial.C
        (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) := by
    rw [cubicGraphPoly_def, map_sub, map_sub, map_sub, map_pow, map_mul, heX1, heX0, heC, heC,
      ← map_pow, ← map_mul, map_add Polynomial.C, map_add Polynomial.C, sub_sub, sub_sub,
      ← add_assoc]
  rw [← MulEquiv.irreducible_iff (cubicGraphAlgEquiv F).toRingEquiv.toMulEquiv]
  exact himg.symm ▸ Polynomial.irreducible_X_sub_C _

/-- The affine plane curve `Y = X^3 + a X + b` in `AffinePlaneCurve F` defined by
`cubicGraphPoly a b`. -/
noncomputable def cubicGraphCurve (a b : F) : AffinePlaneCurve F :=
  ofPoly (cubicGraphPoly a b) (cubicGraphPoly_ne_zero a b)

/-- Definitional expansion of `AffinePlaneCurve.cubicGraphCurve`. -/
theorem cubicGraphCurve_def (a b : F) :
    cubicGraphCurve a b = ofPoly (cubicGraphPoly a b) (cubicGraphPoly_ne_zero a b) := rfl

@[simp, grind =]
theorem mem_cubicGraphCurve_iff {p : F × F} {a b : F} :
    p ∈ cubicGraphCurve a b ↔ p.2 = p.1 ^ 3 + a * p.1 + b := by
  rw [cubicGraphCurve_def, mem_ofPoly_iff, cubicGraphPoly_def]
  simp only [map_sub, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

@[simp, grind =]
theorem degree_cubicGraphCurve (a b : F) : (cubicGraphCurve a b).degree = 3 := by
  rw [cubicGraphCurve_def, degree_ofPoly, totalDegree_cubicGraphPoly]

/-- Every `cubicGraphCurve a b` is a cubic curve (`IsCubic`, degree `3`). -/
theorem isCubic_cubicGraphCurve (a b : F) : (cubicGraphCurve a b).IsCubic := by
  rw [isCubic_iff, degree_cubicGraphCurve]

/-- Every `cubicGraphCurve a b` is irreducible over `F`. -/
theorem isIrreducible_cubicGraphCurve (a b : F) : (cubicGraphCurve a b).IsIrreducible := by
  rw [cubicGraphCurve_def, isIrreducible_ofPoly_iff]
  exact irreducible_cubicGraphPoly a b

/-- Distinct parameter pairs `(a, b) : F × F` define distinct `AffinePlaneCurve`s via
`cubicGraphCurve`. -/
theorem cubicGraphCurve_injective :
    Function.Injective (fun ab : F × F ↦ cubicGraphCurve ab.1 ab.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
  dsimp only at heq
  rw [cubicGraphCurve_def, cubicGraphCurve_def, ofPoly_eq_ofPoly_iff] at heq
  obtain ⟨u, hu⟩ := heq
  have hcoeff : ∀ s : Fin 2 →₀ ℕ,
      (u : F) * (cubicGraphPoly a₁ b₁).coeff s = (cubicGraphPoly a₂ b₂).coeff s := fun s ↦ by
    simpa [Units.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq] using
      congrArg (fun f : MvPolynomial (Fin 2) F ↦ f.coeff s) hu
  have hu1 : (u : F) = 1 := by
    have h1 := hcoeff (Finsupp.single 1 1)
    rwa [coeff_cubicGraphPoly_single_one_one, coeff_cubicGraphPoly_single_one_one, mul_one] at h1
  have ha : a₁ = a₂ := by
    have h01 := hcoeff (Finsupp.single 0 1)
    rw [hu1, one_mul, coeff_cubicGraphPoly_single_zero_one,
      coeff_cubicGraphPoly_single_zero_one] at h01
    exact neg_inj.mp h01
  have hb : b₁ = b₂ := by
    have h0 := hcoeff 0
    rw [hu1, one_mul, coeff_cubicGraphPoly_zero, coeff_cubicGraphPoly_zero] at h0
    exact neg_inj.mp h0
  exact Prod.ext ha hb

end CubicGraphCurve

section FiniteCubicGraphPoints

/-- The finite set of all `F`-rational points `{(x, x^3 + a x + b) | x ∈ F}` on the cubic graph
curve `Y = X^3 + a X + b` over a finite field `F`. -/
noncomputable def cubicGraphPoints (F : Type*) [Field F] [Fintype F] (a b : F) :
    Finset (F × F) := by
  classical exact Finset.univ.image fun x : F ↦ (x, x ^ 3 + a * x + b)

/-- Definitional expansion of `AffinePlaneCurve.cubicGraphPoints`. -/
theorem cubicGraphPoints_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a b : F) :
    cubicGraphPoints F a b = Finset.univ.image fun x : F ↦ (x, x ^ 3 + a * x + b) := by
  ext p
  unfold cubicGraphPoints
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

@[simp, grind =]
theorem card_cubicGraphPoints (F : Type*) [Field F] [Fintype F] (a b : F) :
    (cubicGraphPoints F a b).card = Fintype.card F := by
  classical
  rw [cubicGraphPoints_def,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]

@[simp, grind =]
theorem mem_cubicGraphPoints_iff {F : Type*} [Field F] [Fintype F] {a b : F} {p : F × F} :
    p ∈ cubicGraphPoints F a b ↔ p.2 = p.1 ^ 3 + a * p.1 + b := by
  classical
  rw [cubicGraphPoints_def, Finset.mem_image]
  refine ⟨fun ⟨x, _, hx⟩ ↦ by rw [← hx], fun hp ↦ ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.symm⟩⟩

/-- Every point of `cubicGraphPoints F a b` lies on `cubicGraphCurve a b`, so filtering by curve
membership preserves cardinality `Fintype.card F`. -/
theorem card_filter_mem_cubicGraphCurve (F : Type*) [Field F] [Fintype F] (a b : F)
    [DecidablePred fun p : F × F ↦ p ∈ cubicGraphCurve a b] :
    ((cubicGraphPoints F a b).filter (· ∈ cubicGraphCurve a b)).card = Fintype.card F := by
  rw [Finset.filter_true_of_mem fun p hp ↦ mem_cubicGraphCurve_iff.mpr
    (mem_cubicGraphPoints_iff.mp hp), card_cubicGraphPoints]

/-- Concrete prime-field witness on `ZMod 11` certifying joint non-vacuity of the prime-field cubic
incidence hypotheses (`Nat.Prime 11`, `|P| = 11 ≤ 11^(15/13)`, two distinct irreducible cubic
curves, a `7`-point subset `S ⊆ P`, nonemptiness of `richCurvesThrough P C 11 S` and
`richCurves P C 11` at richness threshold `k = 11`, and `12 ≤ curveIncidences P C`). -/
theorem witness_zmod11_cubicGraph :
    let hprime : Fact (Nat.Prime 11) := ⟨by decide⟩
    let P : Finset (ZMod 11 × ZMod 11) := cubicGraphPoints (ZMod 11) 0 0
    let C : Finset (AffinePlaneCurve (ZMod 11)) := by
      classical exact {cubicGraphCurve 0 0, cubicGraphCurve 1 0}
    let S : Finset (ZMod 11 × ZMod 11) :=
      (Finset.range 7).image fun n : ℕ ↦ ((n : ZMod 11), (n : ZMod 11) ^ 3)
    Nat.Prime 11 ∧
      P.card = 11 ∧
      (P.card : ℝ) ≤ (11 : ℝ) ^ (15 / 13 : ℝ) ∧
      C.card = 2 ∧
      (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) ∧
      S ⊆ P ∧
      S.card = 7 ∧
      cubicGraphCurve 0 0 ∈ richCurvesThrough P C 11 S ∧
      (richCurves P C 11).Nonempty ∧
      12 ≤ curveIncidences P C := by
  intro hprime P C S
  classical
  have hPcard : P.card = 11 := by dsimp only [P]; rw [card_cubicGraphPoints, ZMod.card]
  have hPcut : (P.card : ℝ) ≤ (11 : ℝ) ^ (15 / 13 : ℝ) := by
    rw [hPcard, Nat.cast_ofNat]
    calc (11 : ℝ) = (11 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 11).symm
      _ ≤ (11 : ℝ) ^ (15 / 13 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hne : (cubicGraphCurve (0 : ZMod 11) 0) ≠ cubicGraphCurve 1 0 := fun h ↦
    zero_ne_one (Prod.mk.inj (cubicGraphCurve_injective h)).1
  have hC_eq : C = {cubicGraphCurve 0 0, cubicGraphCurve 1 0} := rfl
  have hCcard : C.card = 2 := by rw [hC_eq, Finset.card_pair hne]
  have hC_cubics : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic := fun γ hγ ↦ by
    rw [hC_eq, Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl <;>
      exact ⟨isIrreducible_cubicGraphCurve _ _, isCubic_cubicGraphCurve _ _⟩
  have hSP : S ⊆ P := fun q hq ↦ by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hq
    dsimp only [P]; rw [mem_cubicGraphPoints_iff]; ring
  have hScard : S.card = 7 := by
    dsimp only [S]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have ha11 : a < 11 := lt_trans (Finset.mem_range.mp ha) (by omega)
    have hb11 : b < 11 := lt_trans (Finset.mem_range.mp hb) (by omega)
    have hval := congrArg ZMod.val (Prod.mk.inj hab).1
    rwa [ZMod.val_natCast_of_lt ha11, ZMod.val_natCast_of_lt hb11] at hval
  have hfilt0 : (P.filter (· ∈ cubicGraphCurve 0 0)).card = 11 := by
    dsimp only [P]; rw [card_filter_mem_cubicGraphCurve, ZMod.card]
  have hrich0 : cubicGraphCurve 0 0 ∈ richCurves P C 11 := by
    rw [mem_richCurves_iff, hC_eq, hfilt0]
    exact ⟨Finset.mem_insert_self _ _, le_rfl, by omega⟩
  have hrichThrough : cubicGraphCurve 0 0 ∈ richCurvesThrough P C 11 S :=
    mem_richCurvesThrough_iff.mpr ⟨hrich0,
      fun _ hq ↦ mem_cubicGraphCurve_iff.mpr (mem_cubicGraphPoints_iff.mp (hSP hq))⟩
  have hinc : 12 ≤ curveIncidences P C := by
    rw [curveIncidences_eq_sum_curves, hC_eq, Finset.sum_pair hne, hfilt0]
    have h0_mem : ((0 : ZMod 11), (0 : ZMod 11)) ∈ P.filter (· ∈ cubicGraphCurve 1 0) :=
      Finset.mem_filter.mpr ⟨by dsimp only [P]; rw [mem_cubicGraphPoints_iff]; ring,
        by rw [mem_cubicGraphCurve_iff]; ring⟩
    have hpos : 1 ≤ (P.filter (· ∈ cubicGraphCurve 1 0)).card :=
      Finset.card_pos.mpr ⟨(0, 0), h0_mem⟩
    omega
  exact ⟨hprime.out, hPcard, hPcut, hCcard, hC_cubics, hSP, hScard, hrichThrough,
    ⟨cubicGraphCurve 0 0, hrich0⟩, hinc⟩

end FiniteCubicGraphPoints

end AffinePlaneCurve

end Papers.arxiv_2211_09465
