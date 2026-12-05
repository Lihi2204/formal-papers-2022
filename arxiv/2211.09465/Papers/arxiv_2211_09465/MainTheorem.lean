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

public import Papers.arxiv_2211_09465.CayleyBacharach
public import Papers.arxiv_2211_09465.CubicGraph

import Mathlib.Tactic.Positivity
import Papers.arxiv_2211_09465.RichPoints

/-!
# Cubic Curve Incidence Bounds over Prime Fields

This module completes the formalization of Audie Warren's *Incidences of Cubic Curves in Finite
Fields* (`arxiv-2211.09465`) over prime fields `ZMod p`, combining projective dualization and dual
line multiplicity (`CayleyBacharach.lean`), the Stevens–de Zeeuw projective $2$-flat $t$-rich point
bound (`RichPoints.lean`), and the Kővári–Sós–Turán bounds and crossover regime (`PlaneCurve.lean`,
`CubicGraph.lean`) into the local and global $k$-rich cubic curve bounds, the dyadic incidence
decomposition, the two main point–cubic incidence bounds, and a full `ZMod 11` witness.

## Main declarations

- `AffinePlaneCurve.exists_const_card_richCurvesThrough_le_of_le_mul`,
  `AffinePlaneCurve.exists_const_card_richCurvesThrough_le`:
  local $7$-point $k$-rich cubic curve bound `|C_{k, S}| ≪ |P|^(11/4) / k^(15/4) + |P| / k`.
- `AffinePlaneCurve.exists_const_card_richCurves_le_of_le_mul`,
  `AffinePlaneCurve.exists_const_card_richCurves_le`:
  global $k$-rich cubic curve bound `|C_k| ≪ |P|^(39/4) / k^(43/4) + |P|^8 / k^8`.
- `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_dyadic_of_le_mul`,
  `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_dyadic`:
  dyadic decomposition bound `I(P, C) ≪ Δ |C| + |P|^(39/4) / Δ^(39/4) + |P|^8 / Δ^7` (`Δ ≥ 11`).
- `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_main2_of_le_mul`,
  `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_main2`:
  dualized cubic incidence bound `I(P, C) ≪ (|P| |C|)^(39/43) + |P|^(71/43) |C|^(28/43) + |C|`.
- `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_main1_of_le_mul`,
  `AffinePlaneCurve.exists_const_curveIncidences_cubics_le_main1`:
  augmented cubic incidence bound
  `I(P, C) ≪ min {(|P| |C|)^(39/43), |P| |C|^(9/10), |P|^(1/2) |C|} + |P| + |C|`.
- `AffinePlaneCurve.witness_zmod11_full_cubic_incidences`:
  joint non-vacuity witness on `ZMod 11` certifying all main-theorem and dual-geometry properties.

## Source correspondence

`cubicpaper.tex`:
-  (lines 67–70, 78–82):
  `exists_const_curveIncidences_cubics_le_main1_of_le_mul`,
  `exists_const_curveIncidences_cubics_le_main1`.
-  (lines 74–77, 154–156):
  `exists_const_curveIncidences_cubics_le_main2_of_le_mul`,
  `exists_const_curveIncidences_cubics_le_main2`.
- Section 2.2, line 143: `exists_const_card_richCurvesThrough_le_of_le_mul`,
  `exists_const_card_richCurvesThrough_le`.
- Section 2.3, lines 146 & 148–153: `exists_const_card_richCurves_le_of_le_mul`,
  `exists_const_card_richCurves_le`, `exists_const_curveIncidences_cubics_le_dyadic_of_le_mul`,
  `exists_const_curveIncidences_cubics_le_dyadic`.
- Intended-domain joint witness: `witness_zmod11_full_cubic_incidences`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_09465

open scoped Papers.arxiv_2211_09465.AffinePlaneCurve

namespace AffinePlaneCurve

/-! ### 1. Local $7$-Point $k$-Rich Cubic Curve Bound -/

/-- **Local $7$-point $k$-rich cubic curve bound (parameterized cutoff)**: for every `C₀ ≥ 0`,
there exists `c > 0` such that for every prime `p`, `P ⊆ ZMod p × ZMod p` with
`|P| ≤ C₀ * p^(15/13)`, finite family `C` of irreducible cubics over `ZMod p`, `k ≥ 11`, and
`7`-point subset `S ⊆ P`, `|richCurvesThrough P C k S| ≤ c * (|P|^(11/4) / k^(15/4) + |P| / k)`. -/
theorem exists_const_card_richCurvesThrough_le_of_le_mul {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (C : Finset (AffinePlaneCurve (ZMod p))) {k : ℕ} (S : Finset (ZMod p × ZMod p)),
      (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) → (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) →
      11 ≤ k → S ⊆ P → S.card = 7 → ((richCurvesThrough P C k S).card : ℝ) ≤
        c * ((P.card : ℝ) ^ (11 / 4 : ℝ) / (k : ℝ) ^ (15 / 4 : ℝ) + (P.card : ℝ) / (k : ℝ)) := by
  obtain ⟨C_proj, hC_proj_pos, hProj⟩ :=
    exists_const_card_richProjPoints_in_twoFlat_le hC₀
  let c : ℝ := C_proj * (6 : ℝ) ^ (15 / 4 : ℝ)
  refine ⟨c, by positivity, fun p _inst P C {k} S hcut hC hk hSP hScard ↦ ?_⟩
  classical
  rcases (richCurvesThrough P C k S).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · have hW : Module.finrank (ZMod p) (pointsSubspace S).submodule = 3 :=
      (finrank_pointsSubspace_eq_three_or_richCurvesThrough_eq_empty hC k hSP hScard).resolve_right
        hne.ne_empty
    have hdeg : ∀ γ : ↥(richCurvesThrough P C k S), γ.1.degree ≤ 3 := fun γ ↦
      (isCubic_iff.mp
        (hC γ.1 (richCurves_subset P C k (richCurvesThrough_subset_richCurves P C k S γ.2))).2).le
    let φ : ↥(richCurvesThrough P C k S) → Projectivization (ZMod p) (CubicCoeffSpace (ZMod p)) :=
      fun γ ↦ dualPoint γ.1 (hdeg γ)
    have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (dualPoint_injective h)
    let X := (richCurvesThrough P C k S).attach.image φ
    have hX_card : X.card = (richCurvesThrough P C k S).card :=
      (Finset.card_image_of_injective _ hφ_inj).trans Finset.card_attach
    let ℒ := dualLineFamily P C k S; let t : ℕ := (k - 7) / 2
    have hℒ_le_P : (ℒ.card : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr (card_dualLineFamily_le P C k S)
    have hX_le := hProj p (pointsSubspace S) ℒ X t hW
      (dualLineFamily_le_and_finrank_eq_two hC k hSP hScard)
      (fun x hx ↦ let ⟨γ, _, hγ⟩ := Finset.mem_image.mp hx
        hγ ▸ dualPoint_mem_pointsSubspace_of_mem_richCurvesThrough γ.2 (hdeg γ))
      (hℒ_le_P.trans hcut) (by omega : 2 ≤ t)
      (fun x hx ↦ let ⟨γ, _, hγ⟩ := Finset.mem_image.mp hx
        hγ ▸ richness_dualPoint_in_dualLineFamily hC hSP hScard γ.2 (hdeg γ))
    rw [hX_card] at hX_le
    set N : ℝ := (P.card : ℝ); set L : ℝ := (ℒ.card : ℝ)
    set kr : ℝ := (k : ℝ); set tr : ℝ := (t : ℝ)
    have hkr_pos : 0 < kr := Nat.cast_pos.mpr (by omega)
    have htr_pos : 0 < tr := Nat.cast_pos.mpr (by omega)
    have hkr_le : kr ≤ 6 * tr := by dsimp only [kr, tr]; exact_mod_cast (by omega : k ≤ 6 * t)
    have ht15_inv : 1 / tr ^ (15 / 4 : ℝ) ≤ (6 : ℝ) ^ (15 / 4 : ℝ) / kr ^ (15 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← Real.mul_rpow (by norm_num) htr_pos.le]
      exact Real.rpow_le_rpow hkr_pos.le hkr_le (by norm_num)
    have hterm1 : L ^ (11 / 4 : ℝ) / tr ^ (15 / 4 : ℝ) ≤
        (6 : ℝ) ^ (15 / 4 : ℝ) * (N ^ (11 / 4 : ℝ) / kr ^ (15 / 4 : ℝ)) := by
      calc L ^ (11 / 4 : ℝ) / tr ^ (15 / 4 : ℝ)
          = L ^ (11 / 4 : ℝ) * (1 / tr ^ (15 / 4 : ℝ)) := div_eq_mul_one_div _ _
        _ ≤ N ^ (11 / 4 : ℝ) * ((6 : ℝ) ^ (15 / 4 : ℝ) / kr ^ (15 / 4 : ℝ)) :=
            mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hℒ_le_P (by norm_num))
              ht15_inv (by positivity) (by positivity)
        _ = (6 : ℝ) ^ (15 / 4 : ℝ) * (N ^ (11 / 4 : ℝ) / kr ^ (15 / 4 : ℝ)) := by ring
    have h6_le : (6 : ℝ) ≤ (6 : ℝ) ^ (15 / 4 : ℝ) :=
      (Real.rpow_one 6).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    have hterm2 : L / tr ≤ (6 : ℝ) ^ (15 / 4 : ℝ) * (N / kr) := by
      have ht_inv : 1 / tr ≤ 6 / kr := (div_le_div_iff₀ htr_pos hkr_pos).mpr (by linarith)
      calc L / tr = L * (1 / tr) := div_eq_mul_one_div _ _
        _ ≤ N * (6 / kr) := mul_le_mul hℒ_le_P ht_inv (by positivity) (Nat.cast_nonneg _)
        _ = 6 * (N / kr) := by ring
        _ ≤ (6 : ℝ) ^ (15 / 4 : ℝ) * (N / kr) := mul_le_mul_of_nonneg_right h6_le (by positivity)
    exact hX_le.trans <|
      (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC_proj_pos.le).trans_eq
        (by dsimp only [c]; ring)

/-- **Local $7$-point $k$-rich cubic curve bound**: there exists an absolute constant `c > 0` such
that for every prime `p`, `P ⊆ ZMod p × ZMod p` with `|P| ≤ p^(15/13)`, family `C` of irreducible
cubics, `k ≥ 11`, and `S ⊆ P` with `|S| = 7`,
`|richCurvesThrough P C k S| ≤ c * (|P|^(11/4) / k^(15/4) + |P| / k)`. -/
theorem exists_const_card_richCurvesThrough_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (C : Finset (AffinePlaneCurve (ZMod p))) {k : ℕ} (S : Finset (ZMod p × ZMod p)),
      (P.card : ℝ) ≤ (p : ℝ) ^ (15 / 13 : ℝ) → (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) →
      11 ≤ k → S ⊆ P → S.card = 7 → ((richCurvesThrough P C k S).card : ℝ) ≤
        c * ((P.card : ℝ) ^ (11 / 4 : ℝ) / (k : ℝ) ^ (15 / 4 : ℝ) + (P.card : ℝ) / (k : ℝ)) := by
  obtain ⟨c, hc_pos, hbound⟩ :=
    exists_const_card_richCurvesThrough_le_of_le_mul (C₀ := 1) zero_le_one
  exact ⟨c, hc_pos, fun p _inst P C {k} S hcut ↦ hbound p P C S (by simpa using hcut)⟩

/-! ### 2. Global $k$-Rich Cubic Curve Bound -/

private lemma card_powersetCard_seven_le_pow {α : Type*} (P : Finset α) :
    (P.powersetCard 7).card ≤ P.card ^ 7 := by
  rw [Finset.card_powersetCard]
  refine (Nat.descFactorial_eq_factorial_mul_choose P.card 7 ▸
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos 7)).trans ?_
  rw [Nat.descFactorial_eq_prod_range]
  exact (Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _).trans_eq (by simp)

/-- **Global $k$-rich cubic curve bound (parameterized cutoff)**: for every `C₀ ≥ 0`, there exists
`c > 0` such that for every prime `p`, `P ⊆ ZMod p × ZMod p` with `|P| ≤ C₀ * p^(15/13)`, family
`C` of irreducible cubics over `ZMod p`, and `k ≥ 11`,
`|richCurves P C k| ≤ c * (|P|^(39/4) / k^(43/4) + |P|^8 / k^8)`. -/
theorem exists_const_card_richCurves_le_of_le_mul {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (C : Finset (AffinePlaneCurve (ZMod p))) {k : ℕ},
      (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) → (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) →
      11 ≤ k → ((richCurves P C k).card : ℝ) ≤
        c * ((P.card : ℝ) ^ (39 / 4 : ℝ) / (k : ℝ) ^ (43 / 4 : ℝ) +
          (P.card : ℝ) ^ 8 / (k : ℝ) ^ 8) := by
  obtain ⟨c₁, hc₁_pos, hloc⟩ := exists_const_card_richCurvesThrough_le_of_le_mul hC₀
  let K₇ : ℝ := (7 ^ 7 * Nat.factorial 7 : ℝ)
  have hK₇_pos : 0 < K₇ := mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos 7))
  refine ⟨K₇ * c₁, mul_pos hK₇_pos hc₁_pos, fun p _inst P C {k} hcut hC hk ↦ ?_⟩
  set N : ℝ := (P.card : ℝ); set kr : ℝ := (k : ℝ)
  have hN_nonneg : 0 ≤ N := Nat.cast_nonneg _
  have hkr_pos : 0 < kr := Nat.cast_pos.mpr (by omega)
  have hdouble := card_richCurves_le_sum_powersetCard_seven P C (by omega : 7 ≤ k)
  have hsum_le : ∑ S ∈ P.powersetCard 7, ((richCurvesThrough P C k S).card : ℝ) ≤
      N ^ 7 * (c₁ * (N ^ (11 / 4 : ℝ) / kr ^ (15 / 4 : ℝ) + N / kr)) := by
    calc ∑ S ∈ P.powersetCard 7, ((richCurvesThrough P C k S).card : ℝ)
        ≤ ∑ _S ∈ P.powersetCard 7, c₁ * (N ^ (11 / 4 : ℝ) / kr ^ (15 / 4 : ℝ) + N / kr) :=
          Finset.sum_le_sum fun S hS ↦ hloc p P C S hcut hC hk
            (Finset.mem_powersetCard.mp hS).1 (Finset.mem_powersetCard.mp hS).2
      _ = ((P.powersetCard 7).card : ℝ) *
            (c₁ * (N ^ (11 / 4 : ℝ) / kr ^ (15 / 4 : ℝ) + N / kr)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N ^ 7 * (c₁ * (N ^ (11 / 4 : ℝ) / kr ^ (15 / 4 : ℝ) + N / kr)) :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [N]; exact_mod_cast card_powersetCard_seven_le_pow P) (by positivity)
  have halg :
      K₇ * ((1 / kr ^ 7) * (N ^ 7 * (c₁ * (N ^ (11 / 4 : ℝ) / kr ^ (15 / 4 : ℝ) + N / kr)))) =
        (K₇ * c₁) * (N ^ (39 / 4 : ℝ) / kr ^ (43 / 4 : ℝ) + N ^ 8 / kr ^ 8) := by
    rcases eq_or_lt_of_le hN_nonneg with hN0 | hNpos
    · rw [← hN0, zero_pow (by norm_num), Real.zero_rpow (by norm_num), zero_pow (by norm_num)]; ring
    · have hN_num : N ^ 7 * N ^ (11 / 4 : ℝ) = N ^ (39 / 4 : ℝ) := by
        rw [← Real.rpow_natCast N 7, ← Real.rpow_add hNpos]; norm_num
      have hkr_den : kr ^ 7 * kr ^ (15 / 4 : ℝ) = kr ^ (43 / 4 : ℝ) := by
        rw [← Real.rpow_natCast kr 7, ← Real.rpow_add hkr_pos]; norm_num
      have h1 : (1 / kr ^ 7) * (N ^ 7 * (N ^ (11 / 4 : ℝ) / kr ^ (15 / 4 : ℝ))) =
          N ^ (39 / 4 : ℝ) / kr ^ (43 / 4 : ℝ) := by rw [← hN_num, ← hkr_den]; ring
      have h2 : (1 / kr ^ 7) * (N ^ 7 * (N / kr)) = N ^ 8 / kr ^ 8 := by ring
      calc K₇ * ((1 / kr ^ 7) * (N ^ 7 * (c₁ * (N ^ (11 / 4 : ℝ) / kr ^ (15 / 4 : ℝ) + N / kr))))
          = (K₇ * c₁) * ((1 / kr ^ 7) * (N ^ 7 * (N ^ (11 / 4 : ℝ) / kr ^ (15 / 4 : ℝ))) +
              (1 / kr ^ 7) * (N ^ 7 * (N / kr))) := by ring
        _ = (K₇ * c₁) * (N ^ (39 / 4 : ℝ) / kr ^ (43 / 4 : ℝ) + N ^ 8 / kr ^ 8) := by rw [h1, h2]
  exact hdouble.trans <|
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hK₇_pos.le).trans_eq halg

/-- **Global $k$-rich cubic curve bound**: there exists an absolute constant `c > 0` such that for
every prime `p`, `P ⊆ ZMod p × ZMod p` with `|P| ≤ p^(15/13)`, family `C` of irreducible cubics
over `ZMod p`, and `k ≥ 11`, `|richCurves P C k| ≤ c * (|P|^(39/4) / k^(43/4) + |P|^8 / k^8)`. -/
theorem exists_const_card_richCurves_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (C : Finset (AffinePlaneCurve (ZMod p))) {k : ℕ},
      (P.card : ℝ) ≤ (p : ℝ) ^ (15 / 13 : ℝ) → (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) →
      11 ≤ k → ((richCurves P C k).card : ℝ) ≤
        c * ((P.card : ℝ) ^ (39 / 4 : ℝ) / (k : ℝ) ^ (43 / 4 : ℝ) +
          (P.card : ℝ) ^ 8 / (k : ℝ) ^ 8) := by
  obtain ⟨c, hc_pos, hbound⟩ := exists_const_card_richCurves_le_of_le_mul (C₀ := 1) zero_le_one
  exact ⟨c, hc_pos, fun p _inst P C {k} hcut ↦ hbound p P C (by simpa using hcut)⟩

/-! ### 3. Dyadic Incidence Decomposition -/

private lemma pairwiseDisjoint_preciseRichCurves {F : Type*} [Field F]
    (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (preciseRichCurves P C) := by
  classical
  exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_preciseRichCurves_iff.mp h₁).2.symm.trans (mem_preciseRichCurves_iff.mp h₂).2)

private lemma sum_card_preciseRichCurves_le {F : Type*} [Field F]
    (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)) (S : Finset ℕ) :
    ∑ k ∈ S, (preciseRichCurves P C k).card ≤ C.card := by
  classical
  rw [← Finset.card_biUnion (pairwiseDisjoint_preciseRichCurves P C S)]
  exact Finset.card_le_card fun _ hγ ↦
    let ⟨_, _, hk⟩ := Finset.mem_biUnion.mp hγ; (mem_preciseRichCurves_iff.mp hk).1

private lemma sum_card_preciseRichCurves_Ico_le_richCurves {F : Type*} [Field F]
    (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F)) (m : ℕ) :
    ∑ k ∈ Finset.Ico m (2 * m), (preciseRichCurves P C k).card ≤ (richCurves P C m).card := by
  classical
  rw [← Finset.card_biUnion (pairwiseDisjoint_preciseRichCurves P C (Finset.Ico m (2 * m)))]
  exact Finset.card_le_card fun _ hγ ↦
    let ⟨_, hk_mem, hk⟩ := Finset.mem_biUnion.mp hγ
    preciseRichCurves_subset_richCurves P C
      (Finset.mem_Ico.mp hk_mem).1 (Finset.mem_Ico.mp hk_mem).2 hk

private lemma exists_nat_dyadic_shell {n D k : ℕ} (hD : 1 ≤ D) (hDk : D ≤ k) (hkn : k ≤ n) :
    ∃ i ∈ Finset.range (n + 1), k ∈ Finset.Ico (2 ^ i * D) (2 * (2 ^ i * D)) := by
  let A := (Finset.range (n + 2)).filter fun j ↦ 2 ^ j * D ≤ k
  have h0 : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hDk⟩
  have hn1_not : n + 1 ∉ A := fun hmem ↦ by
    have hle : 2 ^ (n + 1) * D ≤ k := (Finset.mem_filter.mp hmem).2
    have hpow : n + 1 < 2 ^ (n + 1) := Nat.lt_pow_self (by norm_num)
    have hmul : 2 ^ (n + 1) ≤ 2 ^ (n + 1) * D := Nat.le_mul_of_pos_right _ hD; omega
  let i := A.max' ⟨0, h0⟩
  have hiA : i ∈ A := Finset.max'_mem A ⟨0, h0⟩
  obtain ⟨hir, hilow⟩ := Finset.mem_filter.mp hiA
  have hilt : i < n + 1 := by
    have := Finset.mem_range.mp hir; have : i ≠ n + 1 := fun e ↦ hn1_not (e ▸ hiA); omega
  refine ⟨i, Finset.mem_range.mpr hilt, Finset.mem_Ico.mpr ⟨hilow, ?_⟩⟩
  by_contra! hge
  have hi1 : i + 1 ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rw [pow_succ', mul_assoc]; exact hge⟩
  have := Finset.le_max' A (i + 1) hi1; omega

private lemma sum_biUnion_range_le (f : ℕ → ℕ) (S : ℕ → Finset ℕ) :
    ∀ K : ℕ, ∑ k ∈ (Finset.range K).biUnion S, f k ≤ ∑ i ∈ Finset.range K, ∑ k ∈ S i, f k
  | 0 => by simp
  | K + 1 => by
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self,
      ← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint]
    exact Nat.add_le_add (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
      (sum_biUnion_range_le f S K)

private lemma geom_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ i ∈ Finset.range K, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne, show r ^ K - 1 = -(1 - r ^ K) by ring,
    show r - 1 = -(1 - r) by ring, neg_div_neg_eq, div_le_div_iff_of_pos_right (sub_pos.mpr hr1)]
  linarith [pow_nonneg hr0 K]

/-- **Dyadic incidence decomposition for irreducible cubics (parameterized cutoff)**: for every
`C₀ ≥ 0`, there exists `c > 0` such that for every prime `p`, `P ⊆ ZMod p × ZMod p` with
`|P| ≤ C₀ * p^(15/13)`, family `C` of irreducible cubics over `ZMod p`, and real `Δ ≥ 11`,
`curveIncidences P C ≤ c * (Δ * |C| + |P|^(39/4) / Δ^(39/4) + |P|^8 / Δ^7)`. -/
theorem exists_const_curveIncidences_cubics_le_dyadic_of_le_mul {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (C : Finset (AffinePlaneCurve (ZMod p))) {Δ : ℝ},
      (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) → (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) →
      11 ≤ Δ → (curveIncidences P C : ℝ) ≤
        c * (Δ * (C.card : ℝ) + (P.card : ℝ) ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ) +
          (P.card : ℝ) ^ 8 / Δ ^ 7) := by
  obtain ⟨c₂, hc₂_pos, hrich⟩ := exists_const_card_richCurves_le_of_le_mul hC₀
  let r₁ : ℝ := (2 : ℝ) ^ (-39 / 4 : ℝ); let r₂ : ℝ := 1 / (2 : ℝ) ^ 7
  have hr₁_lt1 : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hr₂_lt1 : r₂ < 1 := by dsimp only [r₂]; norm_num
  have h1mr₁_pos : 0 < 1 - r₁ := sub_pos.mpr hr₁_lt1
  have h1mr₂_pos : 0 < 1 - r₂ := sub_pos.mpr hr₂_lt1
  let c : ℝ := 2 + 2 * c₂ / (1 - r₁) + 2 * c₂ / (1 - r₂)
  refine ⟨c, by positivity, fun p _inst P C {Δ} hcut hC hΔ ↦ ?_⟩
  have hΔ_pos : 0 < Δ := by linarith
  let D : ℕ := ⌈Δ⌉₊
  have hD11 : 11 ≤ D := by simpa [D] using Nat.ceil_mono hΔ
  have hΔ_le_D : Δ ≤ (D : ℝ) := Nat.le_ceil Δ
  have hD_le_2Δ : (D : ℝ) ≤ 2 * Δ := by linarith [Nat.ceil_lt_add_one hΔ_pos.le]
  set N : ℝ := (P.card : ℝ); set M : ℝ := (C.card : ℝ)
  let w : ℕ → ℕ := fun k ↦ (preciseRichCurves P C k).card * k
  let I_low := (Finset.Icc 1 P.card).filter (· < D)
  let I_high := (Finset.Icc 1 P.card).filter fun k ↦ ¬ k < D
  have hsplit_nat : curveIncidences P C = ∑ k ∈ I_low, w k + ∑ k ∈ I_high, w k := by
    rw [curveIncidences_eq_sum_preciseRichCurves]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 P.card) (· < D) w).symm
  have hlow_real : ((∑ k ∈ I_low, w k : ℕ) : ℝ) ≤ 2 * Δ * M := by
    have hlow_nat : ∑ k ∈ I_low, w k ≤ C.card * D :=
      (Finset.sum_le_sum fun _ hk ↦ Nat.mul_le_mul_left _ (Finset.mem_filter.mp hk).2.le).trans
        ((Finset.sum_mul ..).symm.trans_le
          (Nat.mul_le_mul_right D (sum_card_preciseRichCurves_le P C I_low)))
    calc ((∑ k ∈ I_low, w k : ℕ) : ℝ) ≤ M * (D : ℝ) := by dsimp only [M]; exact_mod_cast hlow_nat
      _ ≤ 2 * Δ * M := by linarith [mul_le_mul_of_nonneg_left hD_le_2Δ (Nat.cast_nonneg C.card)]
  let shell : ℕ → Finset ℕ := fun i ↦ Finset.Ico (2 ^ i * D) (2 * (2 ^ i * D))
  have hcov : I_high ⊆ (Finset.range (P.card + 1)).biUnion shell := fun k hk ↦ by
    obtain ⟨hkIcc, hnotlt⟩ := Finset.mem_filter.mp hk
    obtain ⟨i, hir, hiIco⟩ := exists_nat_dyadic_shell (by omega : 1 ≤ D) (by omega : D ≤ k)
      (Finset.mem_Icc.mp hkIcc).2
    exact Finset.mem_biUnion.mpr ⟨i, hir, hiIco⟩
  have hshell_bound : ∀ i ∈ Finset.range (P.card + 1), ((∑ k ∈ shell i, w k : ℕ) : ℝ) ≤
      2 * c₂ * (N ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ)) * r₁ ^ i +
        2 * c₂ * (N ^ 8 / Δ ^ 7) * r₂ ^ i := by
    intro i _
    set ki : ℕ := 2 ^ i * D
    have hki11 : 11 ≤ ki := (by norm_num : 11 = 1 * 11).trans_le
      (Nat.mul_le_mul Nat.one_le_two_pow hD11)
    have hki_pos : (0 : ℝ) < (ki : ℝ) := Nat.cast_pos.mpr (by omega)
    have hki_ge : (2 : ℝ) ^ i * Δ ≤ (ki : ℝ) :=
      (mul_le_mul_of_nonneg_left hΔ_le_D (by positivity)).trans_eq
        (by dsimp only [ki]; push_cast; rfl)
    have hshell_nat : ∑ k ∈ shell i, w k ≤ (richCurves P C ki).card * (2 * ki) :=
      (Finset.sum_le_sum fun _ hk ↦ Nat.mul_le_mul_left _ (Finset.mem_Ico.mp hk).2.le).trans
        ((Finset.sum_mul ..).symm.trans_le
          (Nat.mul_le_mul_right _ (sum_card_preciseRichCurves_Ico_le_richCurves P C ki)))
    have ht1 : (N ^ (39 / 4 : ℝ) / (ki : ℝ) ^ (43 / 4 : ℝ)) * (ki : ℝ) ≤
        (N ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ)) * r₁ ^ i := by
      have hki_split : (ki : ℝ) ^ (43 / 4 : ℝ) = (ki : ℝ) ^ (39 / 4 : ℝ) * (ki : ℝ) := by
        calc (ki : ℝ) ^ (43 / 4 : ℝ) = (ki : ℝ) ^ (39 / 4 : ℝ) * (ki : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_add hki_pos]; norm_num
          _ = (ki : ℝ) ^ (39 / 4 : ℝ) * (ki : ℝ) := by rw [Real.rpow_one]
      have hden1 : (((2 : ℝ) ^ i) ^ (39 / 4 : ℝ) * Δ ^ (39 / 4 : ℝ)) ≤ (ki : ℝ) ^ (39 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) hΔ_pos.le]
        exact Real.rpow_le_rpow (by positivity) hki_ge (by norm_num)
      have hr₁_pow : (((2 : ℝ) ^ i) ^ (39 / 4 : ℝ))⁻¹ = r₁ ^ i := by
        dsimp only [r₁]; rw [← Real.rpow_natCast 2 i, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          show -((i : ℝ) * (39 / 4 : ℝ)) = (-39 / 4 : ℝ) * (i : ℝ) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      calc (N ^ (39 / 4 : ℝ) / (ki : ℝ) ^ (43 / 4 : ℝ)) * (ki : ℝ)
          = N ^ (39 / 4 : ℝ) / (ki : ℝ) ^ (39 / 4 : ℝ) := by
            rw [hki_split]; field_simp [hki_pos.ne']
        _ ≤ N ^ (39 / 4 : ℝ) / (((2 : ℝ) ^ i) ^ (39 / 4 : ℝ) * Δ ^ (39 / 4 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden1
        _ = (N ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ)) * r₁ ^ i := by rw [← hr₁_pow]; ring
    have ht2 : (N ^ 8 / (ki : ℝ) ^ 8) * (ki : ℝ) ≤ (N ^ 8 / Δ ^ 7) * r₂ ^ i := by
      have hden2 : ((2 : ℝ) ^ 7) ^ i * Δ ^ 7 ≤ (ki : ℝ) ^ 7 := by
        have hpow : ((2 : ℝ) ^ 7) ^ i * Δ ^ 7 = ((2 : ℝ) ^ i * Δ) ^ 7 := by
          rw [← pow_mul, mul_comm 7 i, pow_mul, ← mul_pow]
        exact hpow.trans_le (pow_le_pow_left₀ (by positivity) hki_ge 7)
      have hr₂_pow : (((2 : ℝ) ^ 7) ^ i)⁻¹ = r₂ ^ i := by dsimp only [r₂]; rw [one_div, inv_pow]
      calc (N ^ 8 / (ki : ℝ) ^ 8) * (ki : ℝ) = N ^ 8 / (ki : ℝ) ^ 7 := by field_simp [hki_pos.ne']
        _ ≤ N ^ 8 / (((2 : ℝ) ^ 7) ^ i * Δ ^ 7) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
        _ = (N ^ 8 / Δ ^ 7) * r₂ ^ i := by rw [← hr₂_pow]; ring
    calc ((∑ k ∈ shell i, w k : ℕ) : ℝ)
        ≤ ((richCurves P C ki).card : ℝ) * (2 * (ki : ℝ)) := by exact_mod_cast hshell_nat
      _ ≤ (c₂ * (N ^ (39 / 4 : ℝ) / (ki : ℝ) ^ (43 / 4 : ℝ) + N ^ 8 / (ki : ℝ) ^ 8)) *
            (2 * (ki : ℝ)) :=
          mul_le_mul_of_nonneg_right (hrich p P C (k := ki) hcut hC hki11) (by positivity)
      _ = 2 * c₂ * ((N ^ (39 / 4 : ℝ) / (ki : ℝ) ^ (43 / 4 : ℝ)) * (ki : ℝ)) +
            2 * c₂ * ((N ^ 8 / (ki : ℝ) ^ 8) * (ki : ℝ)) := by ring
      _ ≤ 2 * c₂ * (N ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ)) * r₁ ^ i +
            2 * c₂ * (N ^ 8 / Δ ^ 7) * r₂ ^ i := by
          linarith [mul_le_mul_of_nonneg_left ht1 (show 0 ≤ 2 * c₂ by positivity),
            mul_le_mul_of_nonneg_left ht2 (show 0 ≤ 2 * c₂ by positivity)]
  have hhigh_real : ((∑ k ∈ I_high, w k : ℕ) : ℝ) ≤
      (2 * c₂ / (1 - r₁)) * (N ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ)) +
        (2 * c₂ / (1 - r₂)) * (N ^ 8 / Δ ^ 7) := by
    have hcov_sum : ∑ k ∈ I_high, w k ≤ ∑ i ∈ Finset.range (P.card + 1), ∑ k ∈ shell i, w k :=
      (Finset.sum_le_sum_of_subset hcov).trans (sum_biUnion_range_le w shell (P.card + 1))
    have hg₁ := geom_sum_range_le (by positivity) hr₁_lt1 (P.card + 1)
    have hg₂ := geom_sum_range_le (by positivity) hr₂_lt1 (P.card + 1)
    calc ((∑ k ∈ I_high, w k : ℕ) : ℝ)
        ≤ ∑ i ∈ Finset.range (P.card + 1), ((∑ k ∈ shell i, w k : ℕ) : ℝ) := by
          exact_mod_cast hcov_sum
      _ ≤ ∑ i ∈ Finset.range (P.card + 1),
            (2 * c₂ * (N ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ)) * r₁ ^ i +
              2 * c₂ * (N ^ 8 / Δ ^ 7) * r₂ ^ i) := Finset.sum_le_sum hshell_bound
      _ = 2 * c₂ * (N ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ)) *
              (∑ i ∈ Finset.range (P.card + 1), r₁ ^ i) +
            2 * c₂ * (N ^ 8 / Δ ^ 7) * (∑ i ∈ Finset.range (P.card + 1), r₂ ^ i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * c₂ * (N ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ)) * (1 / (1 - r₁)) +
            2 * c₂ * (N ^ 8 / Δ ^ 7) * (1 / (1 - r₂)) :=
          add_le_add (mul_le_mul_of_nonneg_left hg₁ (by positivity))
            (mul_le_mul_of_nonneg_left hg₂ (by positivity))
      _ = (2 * c₂ / (1 - r₁)) * (N ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ)) +
            (2 * c₂ / (1 - r₂)) * (N ^ 8 / Δ ^ 7) := by ring
  rw [hsplit_nat, Nat.cast_add]
  have hex1 : 0 ≤ (2 * c₂ / (1 - r₁) + 2 * c₂ / (1 - r₂)) * (Δ * M) := by positivity
  have hex2 : 0 ≤ (2 + 2 * c₂ / (1 - r₂)) * (N ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ)) := by positivity
  have hex3 : 0 ≤ (2 + 2 * c₂ / (1 - r₁)) * (N ^ 8 / Δ ^ 7) := by positivity
  dsimp only [c]; linarith

/-- **Dyadic incidence decomposition for irreducible cubics**: there exists an absolute constant
`c > 0` such that for every prime `p`, `P ⊆ ZMod p × ZMod p` with `|P| ≤ p^(15/13)`, family `C` of
irreducible cubics over `ZMod p`, and real `Δ ≥ 11`,
`curveIncidences P C ≤ c * (Δ * |C| + |P|^(39/4) / Δ^(39/4) + |P|^8 / Δ^7)`. -/
theorem exists_const_curveIncidences_cubics_le_dyadic :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (C : Finset (AffinePlaneCurve (ZMod p))) {Δ : ℝ},
      (P.card : ℝ) ≤ (p : ℝ) ^ (15 / 13 : ℝ) → (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) →
      11 ≤ Δ → (curveIncidences P C : ℝ) ≤
        c * (Δ * (C.card : ℝ) + (P.card : ℝ) ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ) +
          (P.card : ℝ) ^ 8 / Δ ^ 7) := by
  obtain ⟨c, hc_pos, hbound⟩ :=
    exists_const_curveIncidences_cubics_le_dyadic_of_le_mul (C₀ := 1) zero_le_one
  exact ⟨c, hc_pos, fun p _inst P C {Δ} hcut ↦ hbound p P C (by simpa using hcut)⟩

/-! ### 4. Dualized Prime-Field Cubic Incidence Bound -/

private lemma dyadic_eval_at_optimal_delta {N M : ℝ} (hN : 0 < N) (hM : 0 < M) :
    let Δ₀ := N ^ (39 / 43 : ℝ) / M ^ (4 / 43 : ℝ)
    Δ₀ * M + N ^ (39 / 4 : ℝ) / Δ₀ ^ (39 / 4 : ℝ) + N ^ 8 / Δ₀ ^ 7 =
      2 * (N * M) ^ (39 / 43 : ℝ) + N ^ (71 / 43 : ℝ) * M ^ (28 / 43 : ℝ) := by
  intro Δ₀
  have h1 : Δ₀ * M = (N * M) ^ (39 / 43 : ℝ) := by
    have hM_mul : M ^ (-4 / 43 : ℝ) * M = M ^ (39 / 43 : ℝ) := by
      calc M ^ (-4 / 43 : ℝ) * M = M ^ (-4 / 43 : ℝ) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = M ^ (39 / 43 : ℝ) := by rw [← Real.rpow_add hM]; norm_num
    calc Δ₀ * M = N ^ (39 / 43 : ℝ) * ((M ^ (4 / 43 : ℝ))⁻¹ * M) := by dsimp only [Δ₀]; ring
      _ = N ^ (39 / 43 : ℝ) * (M ^ (-4 / 43 : ℝ) * M) := by rw [← Real.rpow_neg hM.le]; norm_num
      _ = (N * M) ^ (39 / 43 : ℝ) := by rw [hM_mul, ← Real.mul_rpow hN.le hM.le]
  have h2 : N ^ (39 / 4 : ℝ) / Δ₀ ^ (39 / 4 : ℝ) = (N * M) ^ (39 / 43 : ℝ) := by
    have hΔ_pow : Δ₀ ^ (39 / 4 : ℝ) = N ^ (1521 / 172 : ℝ) / M ^ (39 / 43 : ℝ) := by
      dsimp only [Δ₀]; rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hN.le,
        ← Real.rpow_mul hM.le]; norm_num
    calc N ^ (39 / 4 : ℝ) / Δ₀ ^ (39 / 4 : ℝ)
        = (N ^ (39 / 4 : ℝ) / N ^ (1521 / 172 : ℝ)) * M ^ (39 / 43 : ℝ) := by
          rw [hΔ_pow, div_div_eq_mul_div, mul_div_right_comm]
      _ = N ^ (39 / 43 : ℝ) * M ^ (39 / 43 : ℝ) := by rw [← Real.rpow_sub hN]; norm_num
      _ = (N * M) ^ (39 / 43 : ℝ) := (Real.mul_rpow hN.le hM.le).symm
  have h3 : N ^ 8 / Δ₀ ^ 7 = N ^ (71 / 43 : ℝ) * M ^ (28 / 43 : ℝ) := by
    have hΔ_pow : Δ₀ ^ 7 = N ^ (273 / 43 : ℝ) / M ^ (28 / 43 : ℝ) := by
      dsimp only [Δ₀]; rw [← Real.rpow_natCast _ 7, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hN.le, ← Real.rpow_mul hM.le]; norm_num
    calc N ^ 8 / Δ₀ ^ 7 = (N ^ (8 : ℝ) / N ^ (273 / 43 : ℝ)) * M ^ (28 / 43 : ℝ) := by
          rw [hΔ_pow, ← Real.rpow_natCast N 8, div_div_eq_mul_div, mul_div_right_comm]; norm_num
      _ = N ^ (71 / 43 : ℝ) * M ^ (28 / 43 : ℝ) := by rw [← Real.rpow_sub hN]; norm_num
  rw [h1, h2, h3]; ring

private lemma dyadic_eval_at_eleven_le {N M : ℝ} (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hle : N ^ (39 / 43 : ℝ) / M ^ (4 / 43 : ℝ) ≤ 11) :
    11 * M + N ^ (39 / 4 : ℝ) / (11 : ℝ) ^ (39 / 4 : ℝ) + N ^ 8 / (11 : ℝ) ^ 7 ≤
      (22 + (11 : ℝ) ^ (43 / 4 : ℝ)) * M := by
  have hN_pos : 0 < N := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_small : N ^ (39 / 43 : ℝ) ≤ 11 * M ^ (4 / 43 : ℝ) := (div_le_iff₀ (by positivity)).mp hle
  have hN39_4 : N ^ (39 / 4 : ℝ) ≤ (11 : ℝ) ^ (43 / 4 : ℝ) * M := by
    calc N ^ (39 / 4 : ℝ)
        = (N ^ (39 / 43 : ℝ)) ^ (43 / 4 : ℝ) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
      _ ≤ (11 * M ^ (4 / 43 : ℝ)) ^ (43 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hN_small (by norm_num)
      _ = (11 : ℝ) ^ (43 / 4 : ℝ) * M := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hM_pos.le]; norm_num
  have ht2 : N ^ (39 / 4 : ℝ) / (11 : ℝ) ^ (39 / 4 : ℝ) ≤ 11 * M := by
    have h11_split : (11 : ℝ) ^ (43 / 4 : ℝ) = 11 * (11 : ℝ) ^ (39 / 4 : ℝ) := by
      calc (11 : ℝ) ^ (43 / 4 : ℝ) = (11 : ℝ) ^ (1 : ℝ) * (11 : ℝ) ^ (39 / 4 : ℝ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 11)]; norm_num
        _ = 11 * (11 : ℝ) ^ (39 / 4 : ℝ) := by rw [Real.rpow_one]
    calc N ^ (39 / 4 : ℝ) / (11 : ℝ) ^ (39 / 4 : ℝ)
        ≤ ((11 : ℝ) ^ (43 / 4 : ℝ) * M) / (11 : ℝ) ^ (39 / 4 : ℝ) :=
          div_le_div_of_nonneg_right hN39_4 (by positivity)
      _ = 11 * M := by rw [h11_split]; field_simp [show (11 : ℝ) ^ (39 / 4 : ℝ) ≠ 0 by positivity]
  have ht3 : N ^ 8 / (11 : ℝ) ^ 7 ≤ (11 : ℝ) ^ (43 / 4 : ℝ) * M := by
    have hN8 : N ^ 8 ≤ N ^ (39 / 4 : ℝ) := by
      rw [← Real.rpow_natCast N 8]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact (div_le_self (by positivity) (by norm_num)).trans (hN8.trans hN39_4)
  linarith

/-- **Dualized prime-field cubic incidence bound (parameterized cutoff)**: for every `C₀ ≥ 0`,
there exists `c > 0` such that for every prime `p`, `P ⊆ ZMod p × ZMod p` with
`|P| ≤ C₀ * p^(15/13)`, and family `C` of irreducible cubics over `ZMod p`,
`curveIncidences P C ≤ c * ((|P| * |C|)^(39/43) + |P|^(71/43) * |C|^(28/43) + |C|)`. -/
theorem exists_const_curveIncidences_cubics_le_main2_of_le_mul {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (C : Finset (AffinePlaneCurve (ZMod p))),
      (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) → (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) →
      (curveIncidences P C : ℝ) ≤
        c * (((P.card : ℝ) * (C.card : ℝ)) ^ (39 / 43 : ℝ) +
          (P.card : ℝ) ^ (71 / 43 : ℝ) * (C.card : ℝ) ^ (28 / 43 : ℝ) + (C.card : ℝ)) := by
  obtain ⟨c₃, hc₃_pos, hdyad⟩ := exists_const_curveIncidences_cubics_le_dyadic_of_le_mul hC₀
  let K₂ : ℝ := 22 + (11 : ℝ) ^ (43 / 4 : ℝ)
  have hK₂_ge2 : (2 : ℝ) ≤ K₂ := by
    dsimp only [K₂]; linarith [show (0 : ℝ) ≤ (11 : ℝ) ^ (43 / 4 : ℝ) by positivity]
  refine ⟨c₃ * K₂, by positivity, fun p _inst P C hcut hC ↦ ?_⟩
  by_cases hP0 : P.card = 0
  · rw [Finset.card_eq_zero.mp hP0, curveIncidences_empty_left, Nat.cast_zero]; positivity
  by_cases hC0 : C.card = 0
  · rw [Finset.card_eq_zero.mp hC0, curveIncidences_empty_right, Nat.cast_zero]; positivity
  set N : ℝ := (P.card : ℝ); set M : ℝ := (C.card : ℝ)
  have hN1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast Nat.pos_of_ne_zero hP0
  have hM1 : 1 ≤ M := by dsimp only [M]; exact_mod_cast Nat.pos_of_ne_zero hC0
  have hN_pos : 0 < N := by linarith
  have hM_pos : 0 < M := by linarith
  let Δ₀ : ℝ := N ^ (39 / 43 : ℝ) / M ^ (4 / 43 : ℝ); let Δ : ℝ := max 11 Δ₀
  have hmain := hdyad p P C (Δ := Δ) hcut hC (le_max_left 11 Δ₀)
  have hinner : Δ * M + N ^ (39 / 4 : ℝ) / Δ ^ (39 / 4 : ℝ) + N ^ 8 / Δ ^ 7 ≤
      K₂ * ((N * M) ^ (39 / 43 : ℝ) + N ^ (71 / 43 : ℝ) * M ^ (28 / 43 : ℝ) + M) := by
    rcases le_total 11 Δ₀ with hge | hle
    · rw [show Δ = Δ₀ from max_eq_right hge, dyadic_eval_at_optimal_delta hN_pos hM_pos]
      nlinarith [show 0 ≤ (N * M) ^ (39 / 43 : ℝ) by positivity,
        show 0 ≤ N ^ (71 / 43 : ℝ) * M ^ (28 / 43 : ℝ) by positivity]
    · rw [show Δ = 11 from max_eq_left hle]
      have h11_le := dyadic_eval_at_eleven_le hN1 hM1 hle
      have hx1 : 0 ≤ K₂ * ((N * M) ^ (39 / 43 : ℝ) + N ^ (71 / 43 : ℝ) * M ^ (28 / 43 : ℝ)) := by
        positivity
      dsimp only [K₂] at h11_le ⊢; linarith
  exact (hmain.trans (mul_le_mul_of_nonneg_left hinner hc₃_pos.le)).trans_eq (by ring)

/-- **Dualized prime-field cubic incidence bound**: there exists an absolute constant `c > 0` such
that for every prime `p`, `P ⊆ ZMod p × ZMod p` with `|P| ≤ p^(15/13)`, and family `C` of
irreducible cubics over `ZMod p`,
`curveIncidences P C ≤ c * ((|P| * |C|)^(39/43) + |P|^(71/43) * |C|^(28/43) + |C|)`. -/
theorem exists_const_curveIncidences_cubics_le_main2 :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (C : Finset (AffinePlaneCurve (ZMod p))),
      (P.card : ℝ) ≤ (p : ℝ) ^ (15 / 13 : ℝ) → (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) →
      (curveIncidences P C : ℝ) ≤
        c * (((P.card : ℝ) * (C.card : ℝ)) ^ (39 / 43 : ℝ) +
          (P.card : ℝ) ^ (71 / 43 : ℝ) * (C.card : ℝ) ^ (28 / 43 : ℝ) + (C.card : ℝ)) := by
  obtain ⟨c, hc_pos, hbound⟩ :=
    exists_const_curveIncidences_cubics_le_main2_of_le_mul (C₀ := 1) zero_le_one
  exact ⟨c, hc_pos, fun p _inst P C hcut ↦ hbound p P C (by simpa using hcut)⟩

/-! ### 5. Augmented Prime-Field Cubic Incidence Bound -/

/-- **Augmented prime-field cubic incidence bound (parameterized cutoff)**: for every `C₀ ≥ 0`,
there exists `c > 0` such that for every prime `p`, `P ⊆ ZMod p × ZMod p` with
`|P| ≤ C₀ * p^(15/13)`, and family `C` of irreducible cubics over `ZMod p`,
`curveIncidences P C ≤ c * (min {(|P| |C|)^(39/43), |P| |C|^(9/10), |P|^(1/2) |C|} + |P| + |C|)`. -/
theorem exists_const_curveIncidences_cubics_le_main1_of_le_mul {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (C : Finset (AffinePlaneCurve (ZMod p))),
      (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) → (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) →
      (curveIncidences P C : ℝ) ≤
        c * (min (((P.card : ℝ) * (C.card : ℝ)) ^ (39 / 43 : ℝ))
              (min ((P.card : ℝ) * (C.card : ℝ) ^ (9 / 10 : ℝ))
                ((P.card : ℝ) ^ (1 / 2 : ℝ) * (C.card : ℝ))) +
          (P.card : ℝ) + (C.card : ℝ)) := by
  obtain ⟨c₂, hc₂_pos, hmain2⟩ := exists_const_curveIncidences_cubics_le_main2_of_le_mul hC₀
  let c : ℝ := 2 * c₂ + 9
  refine ⟨c, by positivity, fun p _inst P C hcut hC ↦ ?_⟩
  by_cases hP0 : P.card = 0
  · rw [Finset.card_eq_zero.mp hP0, curveIncidences_empty_left, Nat.cast_zero]; positivity
  by_cases hC0 : C.card = 0
  · rw [Finset.card_eq_zero.mp hC0, curveIncidences_empty_right, Nat.cast_zero]; positivity
  set N : ℝ := (P.card : ℝ); set M : ℝ := (C.card : ℝ)
  have hN1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast Nat.pos_of_ne_zero hP0
  have hM1 : 1 ≤ M := by dsimp only [M]; exact_mod_cast Nat.pos_of_ne_zero hC0
  have hcross := cubic_main2_or_kst_half_le_main1_term hN1 hM1
  have hkst9 := curveIncidences_cubics_le_kst_nine_tenths P C hC
  have hkst2 := curveIncidences_cubics_le_kst_half P C hC
  have hb1 : (curveIncidences P C : ℝ) ≤ c * ((N * M) ^ (39 / 43 : ℝ) + N + M) := by
    rcases le_total (N ^ (32 / 11 : ℝ)) M with hge | hle
    · have hdom := hcross.1 hge; have hm2 := hmain2 p P C hcut hC
      dsimp only [c]; nlinarith [show 0 ≤ (N * M) ^ (39 / 43 : ℝ) by positivity]
    · have hdom := hcross.2 hle
      dsimp only [c]; nlinarith [show 0 ≤ (N * M) ^ (39 / 43 : ℝ) by positivity]
  have hb2 : (curveIncidences P C : ℝ) ≤ c * (N * M ^ (9 / 10 : ℝ) + N + M) := by
    have h9 : (9 : ℝ) ^ (1 / 10 : ℝ) ≤ 9 := by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 9) (by norm_num : (1 / 10 : ℝ) ≤ 1)
    have hmul := mul_le_mul_of_nonneg_right h9 (show 0 ≤ N * M ^ (9 / 10 : ℝ) by positivity)
    dsimp only [c]; nlinarith [show 0 ≤ N * M ^ (9 / 10 : ℝ) by positivity]
  have hb3 : (curveIncidences P C : ℝ) ≤ c * (N ^ (1 / 2 : ℝ) * M + N + M) := by
    dsimp only [c]; nlinarith [show 0 ≤ N ^ (1 / 2 : ℝ) * M by positivity]
  rcases min_choice ((N * M) ^ (39 / 43 : ℝ))
      (min (N * M ^ (9 / 10 : ℝ)) (N ^ (1 / 2 : ℝ) * M)) with hmin1 | hmin1
  · rw [hmin1]; exact hb1
  · rw [hmin1]
    rcases min_choice (N * M ^ (9 / 10 : ℝ)) (N ^ (1 / 2 : ℝ) * M) with hmin2 | hmin2 <;>
      rw [hmin2]
    · exact hb2
    · exact hb3

/-- **Augmented prime-field cubic incidence bound**: there exists an absolute constant `c > 0` such
that for every prime `p`, `P ⊆ ZMod p × ZMod p` with `|P| ≤ p^(15/13)`, and family `C` of
irreducible cubics over `ZMod p`,
`curveIncidences P C ≤ c * (min {(|P| |C|)^(39/43), |P| |C|^(9/10), |P|^(1/2) |C|} + |P| + |C|)`. -/
theorem exists_const_curveIncidences_cubics_le_main1 :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
      (C : Finset (AffinePlaneCurve (ZMod p))),
      (P.card : ℝ) ≤ (p : ℝ) ^ (15 / 13 : ℝ) → (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) →
      (curveIncidences P C : ℝ) ≤
        c * (min (((P.card : ℝ) * (C.card : ℝ)) ^ (39 / 43 : ℝ))
              (min ((P.card : ℝ) * (C.card : ℝ) ^ (9 / 10 : ℝ))
                ((P.card : ℝ) ^ (1 / 2 : ℝ) * (C.card : ℝ))) +
          (P.card : ℝ) + (C.card : ℝ)) := by
  obtain ⟨c, hc_pos, hbound⟩ :=
    exists_const_curveIncidences_cubics_le_main1_of_le_mul (C₀ := 1) zero_le_one
  exact ⟨c, hc_pos, fun p _inst P C hcut ↦ hbound p P C (by simpa using hcut)⟩

/-! ### 6. Full Joint Intended-Domain Non-Vacuity Witness -/

/-- Full joint prime-field witness on `ZMod 11` (`P = cubicGraphPoints (ZMod 11) 0 0`,
`C = {cubicGraphCurve 0 0, cubicGraphCurve 1 0}`, `S` of size `7` on `Y = X^3`) simultaneously
certifying all hypotheses and intermediate geometric invariants of the cubic incidence theorems:
`Nat.Prime 11`, `|P| = 11 ≤ 11^(15/13)`, `|C| = 2`, irreducibility and degree `3` for every curve
in `C`, `S ⊆ P`, `|S| = 7`, nonemptiness of `richCurvesThrough P C 11 S` and `richCurves P C 11`,
`finrank (pointsSubspace S).submodule = 3`, `2 ≤ (dualLineFamily P C 11 S).card`, and
`12 ≤ curveIncidences P C`. -/
theorem witness_zmod11_full_cubic_incidences :
    let hprime : Fact (Nat.Prime 11) := ⟨by decide⟩
    let P : Finset (ZMod 11 × ZMod 11) := cubicGraphPoints (ZMod 11) 0 0
    let C : Finset (AffinePlaneCurve (ZMod 11)) := by
      classical exact {cubicGraphCurve 0 0, cubicGraphCurve 1 0}
    let S : Finset (ZMod 11 × ZMod 11) :=
      (Finset.range 7).image fun n : ℕ ↦ ((n : ZMod 11), (n : ZMod 11) ^ 3)
    Nat.Prime 11 ∧ P.card = 11 ∧ (P.card : ℝ) ≤ (11 : ℝ) ^ (15 / 13 : ℝ) ∧ C.card = 2 ∧
      (∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) ∧ S ⊆ P ∧ S.card = 7 ∧
      (richCurvesThrough P C 11 S).Nonempty ∧ (richCurves P C 11).Nonempty ∧
      Module.finrank (ZMod 11) (pointsSubspace S).submodule = 3 ∧
      2 ≤ (dualLineFamily P C 11 S).card ∧ 12 ≤ curveIncidences P C := by
  intro hprime P C S
  obtain ⟨hp, hPcard, hPcut, hCcard, hC_cubics, hSP, hScard, hmemThrough, hrichNe, hinc⟩ :=
    witness_zmod11_cubicGraph
  have hThroughNe : (richCurvesThrough P C 11 S).Nonempty := ⟨cubicGraphCurve 0 0, hmemThrough⟩
  have hfin3 : Module.finrank (ZMod 11) (pointsSubspace S).submodule = 3 :=
    (finrank_pointsSubspace_eq_three_or_richCurvesThrough_eq_empty hC_cubics 11 hSP
      hScard).resolve_right hThroughNe.ne_empty
  have hdualCard : 2 ≤ (dualLineFamily P C 11 S).card := by
    have hdeg0 : (cubicGraphCurve (0 : ZMod 11) 0).degree ≤ 3 := (degree_cubicGraphCurve 0 0).le
    have hrichDual : 2 ≤
        {ℓ | ℓ ∈ dualLineFamily P C 11 S ∧ dualPoint (cubicGraphCurve 0 0) hdeg0 ∈ ℓ}.ncard :=
      richness_dualPoint_in_dualLineFamily hC_cubics hSP hScard hmemThrough hdeg0
    have hnc_le :
        {ℓ | ℓ ∈ dualLineFamily P C 11 S ∧ dualPoint (cubicGraphCurve 0 0) hdeg0 ∈ ℓ}.ncard ≤
          (dualLineFamily P C 11 S).card := by
      rw [← Set.ncard_coe_finset (dualLineFamily P C 11 S)]
      exact Set.ncard_le_ncard (fun _ h ↦ h.1) (dualLineFamily P C 11 S).finite_toSet
    exact hrichDual.trans hnc_le
  exact ⟨hp, hPcard, hPcut, hCcard, hC_cubics, hSP, hScard, hThroughNe, hrichNe, hfin3,
    hdualCard, hinc⟩

end AffinePlaneCurve

end Papers.arxiv_2211_09465
