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

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import PaperLib.Combinatorics.FiniteFieldIncidence.StevensDeZeeuw
import PaperLib.Combinatorics.PointPlaneIncidence.AffineChart
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Stevens–de Zeeuw Point–Line Incidence and $t$-Rich Point Bounds over Prime Fields

This module develops $t$-rich point sets in finite affine planes, proves the Stevens–de Zeeuw
$t$-rich point bound and general point–line incidence bound over prime fields `ZMod p`, and
establishes the projective $2$-flat $t$-rich point corollary used in the dualized cubic curve
incidence argument of Audie Warren, *Incidences of Cubic Curves in Finite Fields*
(`cubicpaper.tex`).

## Main declarations

- `FiniteFieldIncidence.richPoints`, `FiniteFieldIncidence.richPoints_def`,
  `FiniteFieldIncidence.mem_richPoints_iff`, `FiniteFieldIncidence.richPoints_empty_of_pos`,
  `FiniteFieldIncidence.richPoints_anti_right`, `FiniteFieldIncidence.richPoints_mono_left`:
  finite set of $t$-rich points in `F × F` with respect to an affine line family `L` and basic
  monotonicity properties.
- `FiniteFieldIncidence.exists_const_card_richPoints_le_stevensDeZeeuw_of_le_mul`,
  `FiniteFieldIncidence.exists_const_card_richPoints_le_stevensDeZeeuw`:
  Stevens–de Zeeuw $t$-rich point upper bound `|P_t| ≪ |L|^(11/4) / t^(15/4) + |L| / t` for
  `t ≥ 2` and `|L| ≪ p^(15/13)` over `ZMod p`.
- `FiniteFieldIncidence.exists_const_pointLineIncidences_le_stevensDeZeeuw_of_le_mul`,
  `FiniteFieldIncidence.exists_const_pointLineIncidences_le_stevensDeZeeuw`:
  Stevens–de Zeeuw point–line incidence bound `I(P, L) ≪ (|P| |L|)^(11/15) + |P| + |L|` for
  `|P| ≪ p^(15/13)` over `ZMod p`.
- `FiniteFieldIncidence.exists_const_card_richProjPoints_in_twoFlat_le`:
  projective $2$-flat $t$-rich point bound inside any ambient module `V` over `ZMod p`.
- `FiniteFieldIncidence.witness_zmod3_richPoints`:
  concrete prime-field witness on `ZMod 3` certifying joint non-vacuity of the hypotheses with
  positive rich-point and incidence counts.

## Source correspondence

`cubicpaper.tex`:
- :
  `FiniteFieldIncidence.exists_const_pointLineIncidences_le_stevensDeZeeuw_of_le_mul`,
  `FiniteFieldIncidence.exists_const_pointLineIncidences_le_stevensDeZeeuw`.
- :
  `FiniteFieldIncidence.richPoints`,
  `FiniteFieldIncidence.exists_const_card_richPoints_le_stevensDeZeeuw_of_le_mul`,
  `FiniteFieldIncidence.exists_const_card_richPoints_le_stevensDeZeeuw`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_09465

open FiniteFieldIncidence Finset Real
open scoped LinearAlgebra.Projectivization

/-! ### 1. $t$-rich points and basic API -/

section RichPointsAPI

variable {F : Type*} [Mul F] [Add F] [Fintype F] [DecidableEq F]

/-- The finite set of $t$-rich points in `F × F` with respect to a family `L` of affine lines:
points incident to at least `t` lines of `L`. -/
def richPoints (L : Finset (AffineLine F)) (t : ℕ) : Finset (F × F) :=
  Finset.univ.filter fun q ↦ t ≤ (L.filter fun ℓ ↦ ℓ.mem q).card

theorem richPoints_def (L : Finset (AffineLine F)) (t : ℕ) :
    richPoints L t = Finset.univ.filter fun q ↦ t ≤ (L.filter fun ℓ ↦ ℓ.mem q).card :=
  rfl

@[simp, grind =]
theorem mem_richPoints_iff {L : Finset (AffineLine F)} {t : ℕ} {q : F × F} :
    q ∈ richPoints L t ↔ t ≤ (L.filter fun ℓ ↦ ℓ.mem q).card := by
  simp [richPoints_def]

@[simp, grind =]
theorem richPoints_empty_of_pos {t : ℕ} (ht : 0 < t) :
    richPoints (∅ : Finset (AffineLine F)) t = ∅ := by
  ext q; simp [ht.not_ge]

/-- Antitonicity of `richPoints` in the richness threshold `t`. -/
theorem richPoints_anti_right {L : Finset (AffineLine F)} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    richPoints L t₂ ⊆ richPoints L t₁ := fun _ hq ↦
  mem_richPoints_iff.mpr (ht.trans (mem_richPoints_iff.mp hq))

/-- Monotonicity of `richPoints` in the line family `L`. -/
theorem richPoints_mono_left {L₁ L₂ : Finset (AffineLine F)} {t : ℕ} (hL : L₁ ⊆ L₂) :
    richPoints L₁ t ⊆ richPoints L₂ t := fun _ hq ↦
  mem_richPoints_iff.mpr
    ((mem_richPoints_iff.mp hq).trans (Finset.card_le_card (Finset.filter_subset_filter _ hL)))

end RichPointsAPI

/-! ### 2. Stevens–de Zeeuw $t$-rich point bound over prime fields -/

section RichPointsBound

private lemma rpow_cutoff_term_le {N C₀ pr : ℝ} (hN0 : 0 ≤ N) (hC₀ : 0 ≤ C₀) (hp : 0 < pr)
    (hcut : N ≤ C₀ * pr ^ (15 / 13 : ℝ)) :
    N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) ≤ C₀ ^ (13 / 2 : ℝ) := by
  have h1 : N ^ (13 / 2 : ℝ) ≤ C₀ ^ (13 / 2 : ℝ) * pr ^ (15 / 2 : ℝ) :=
    (Real.rpow_le_rpow hN0 hcut (by norm_num)).trans_eq <| by
      rw [Real.mul_rpow hC₀ (by positivity), ← Real.rpow_mul hp.le]; norm_num
  have h2 : pr ^ (15 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hp]; norm_num
  calc N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ)
      ≤ (C₀ ^ (13 / 2 : ℝ) * pr ^ (15 / 2 : ℝ)) * pr ^ (-15 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C₀ ^ (13 / 2 : ℝ) := by rw [mul_assoc, h2, mul_one]

private lemma card_richPoints_two_mul_two_le_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (L : Finset (AffineLine F)) :
    2 * (richPoints L 2).card ≤ L.card ^ 2 := by
  set S := richPoints L 2
  have hlow : 2 * S.card ≤ ∑ q ∈ S, ((L.filter fun ℓ ↦ ℓ.mem q).offDiag).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have h2 : 2 ≤ (L.filter fun ℓ ↦ ℓ.mem q).card := mem_richPoints_iff.mp hq
    rw [Finset.offDiag_card, ← Nat.mul_sub_one]
    simpa using Nat.mul_le_mul h2 (by omega : 1 ≤ (L.filter fun ℓ ↦ ℓ.mem q).card - 1)
  have hswap :
      ∑ q ∈ S, ((L.filter fun ℓ ↦ ℓ.mem q).offDiag).card =
        ∑ pair ∈ L.offDiag, (S.filter fun q ↦ pair.1.mem q ∧ pair.2.mem q).card := by
    calc ∑ q ∈ S, ((L.filter fun ℓ ↦ ℓ.mem q).offDiag).card
        = ∑ q ∈ S, ∑ pair ∈ L.offDiag, if pair.1.mem q ∧ pair.2.mem q then 1 else 0 := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← Finset.card_filter]; congr 1; ext ⟨ℓ₁, ℓ₂⟩
          simp only [Finset.mem_offDiag, Finset.mem_filter]; tauto
      _ = ∑ pair ∈ L.offDiag, ∑ q ∈ S, if pair.1.mem q ∧ pair.2.mem q then 1 else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter ..).symm
  have hup :
      ∑ pair ∈ L.offDiag, (S.filter fun q ↦ pair.1.mem q ∧ pair.2.mem q).card ≤ L.card ^ 2 := by
    calc ∑ pair ∈ L.offDiag, (S.filter fun q ↦ pair.1.mem q ∧ pair.2.mem q).card
        ≤ ∑ _pair ∈ L.offDiag, 1 := Finset.sum_le_sum fun pair hpair ↦ by
          rcases Finset.mem_offDiag.mp hpair with ⟨_, _, hne⟩
          refine (Finset.card_le_card fun q hq ↦ ?_).trans (card_inter_lineFinset_le_one hne)
          rcases Finset.mem_filter.mp hq with ⟨_, h1, h2⟩
          exact Finset.mem_inter.mpr ⟨mem_lineFinset_iff.mpr h1, mem_lineFinset_iff.mpr h2⟩
      _ ≤ L.card ^ 2 := by simp [Finset.offDiag_card, sq]
  exact hlow.trans (hswap.trans_le hup)

private def dualPointSet {F : Type*} [Fintype F] [DecidableEq F]
    (L : Finset (AffineLine F)) : Finset (F × F) :=
  Finset.univ.filter fun mb ↦ AffineLine.nonVertical mb.1 mb.2 ∈ L

private def dualAffineLine {F : Type*} [Neg F] (q : F × F) : AffineLine F :=
  AffineLine.nonVertical (-q.1) q.2

private lemma card_dualPointSet_le {F : Type*} [Fintype F] [DecidableEq F]
    (L : Finset (AffineLine F)) : (dualPointSet L).card ≤ L.card := by
  have hinj : Function.Injective (fun mb : F × F ↦ AffineLine.nonVertical mb.1 mb.2) :=
    fun _ _ h ↦ Prod.ext (AffineLine.nonVertical.inj h).1 (AffineLine.nonVertical.inj h).2
  rw [← Finset.card_image_of_injective _ hinj]
  refine Finset.card_le_card fun ℓ hℓ ↦ ?_
  obtain ⟨mb, hmb, rfl⟩ := Finset.mem_image.mp hℓ
  exact (Finset.mem_filter.mp hmb).2

private lemma dualAffineLine_injective {F : Type*} [AddGroup F] :
    Function.Injective (dualAffineLine (F := F)) := fun _ _ h ↦ by
  rcases AffineLine.nonVertical.inj h with ⟨h1, h2⟩
  exact Prod.ext (neg_inj.mp h1) h2

private lemma sub_one_le_card_inter_dualAffineLine {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {L : Finset (AffineLine F)} {t : ℕ} {q : F × F} (hq : q ∈ richPoints L t) :
    t - 1 ≤ (dualPointSet L ∩ lineFinset (dualAffineLine q)).card := by
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := L.filter fun ℓ ↦ ℓ.mem q)
      (p := fun ℓ ↦ ℓ.direction = .vertical)
  have hvert :
      ((L.filter fun ℓ ↦ ℓ.mem q).filter fun ℓ ↦ ℓ.direction = .vertical).card ≤ 1 := by
    refine (Finset.card_le_card (t := {AffineLine.vertical q.1}) fun ℓ hℓ ↦ ?_).trans (by simp)
    rcases Finset.mem_filter.mp hℓ with ⟨hmemL, hdir⟩
    rw [Finset.mem_singleton, eq_lineAtDir_of_mem (Finset.mem_filter.mp hmemL).2, hdir]; rfl
  have hbij :
      ((L.filter fun ℓ ↦ ℓ.mem q).filter fun ℓ ↦ ¬ ℓ.direction = .vertical) =
        (dualPointSet L ∩ lineFinset (dualAffineLine q)).image
          (fun mb ↦ AffineLine.nonVertical mb.1 mb.2) := by
    ext ℓ; cases ℓ with
    | vertical x₀ => simp
    | nonVertical m b =>
      simp only [Finset.mem_filter, AffineLine.direction_nonVertical, reduceCtorEq,
        not_false_eq_true, and_true, Finset.mem_image, Finset.mem_inter, dualPointSet,
        Finset.mem_univ, true_and, mem_lineFinset_iff, dualAffineLine, AffineLine.mem_nonVertical]
      refine ⟨fun ⟨hmL, hmem⟩ ↦ ⟨(m, b), ⟨hmL, by linear_combination -hmem⟩, rfl⟩, ?_⟩
      rintro ⟨⟨m', b'⟩, ⟨hmL, hdual⟩, hinj⟩
      rcases AffineLine.nonVertical.inj hinj with ⟨rfl, rfl⟩
      exact ⟨hmL, by linear_combination -hdual⟩
  have hinj : Function.Injective (fun mb : F × F ↦ AffineLine.nonVertical mb.1 mb.2) :=
    fun _ _ h ↦ Prod.ext (AffineLine.nonVertical.inj h).1 (AffineLine.nonVertical.inj h).2
  have hcard_nv :
      ((L.filter fun ℓ ↦ ℓ.mem q).filter fun ℓ ↦ ¬ ℓ.direction = .vertical).card =
        (dualPointSet L ∩ lineFinset (dualAffineLine q)).card := by
    rw [hbij, Finset.card_image_of_injective _ hinj]
  have htot : t ≤ (L.filter fun ℓ ↦ ℓ.mem q).card := mem_richPoints_iff.mp hq
  omega

/-- **Stevens–de Zeeuw $t$-rich point bound over prime fields (parameterized cutoff)**: for every
`C₀ ≥ 0`, there exists `C > 0` such that for every prime `p`, line family
`L ⊆ AffineLine (ZMod p)` with `|L| ≤ C₀ * p^(15/13)`, and integer `t ≥ 2`, the number of
$t$-rich points satisfies `|richPoints L t| ≤ C * (|L|^(11/4) / t^(15/4) + |L| / t)`. -/
theorem exists_const_card_richPoints_le_stevensDeZeeuw_of_le_mul {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Finset (AffineLine (ZMod p))) (t : ℕ),
        (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) →
        2 ≤ t →
        ((richPoints L t).card : ℝ) ≤
          C * ((L.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) +
            (L.card : ℝ) / (t : ℝ)) := by
  obtain ⟨C₁, hC₁pos, hSdZ⟩ := exists_const_card_richLines_le_stevensDeZeeuw
  let K₀ : ℝ := (2 : ℝ) ^ (15 / 4 : ℝ) + 2 + C₀ ^ (13 / 2 : ℝ)
  let C : ℝ := max ((2 : ℝ) ^ (15 / 4 : ℝ)) (C₁ * K₀)
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hCpos, fun p _ L t hcut ht ↦ ?_⟩
  set M : ℝ := (L.card : ℝ)
  set tr : ℝ := (t : ℝ)
  set R : ℝ := M ^ (11 / 4 : ℝ) / tr ^ (15 / 4 : ℝ) + M / tr
  have hR_nonneg : 0 ≤ R := by positivity
  by_cases hemp : (richPoints L t).card = 0
  · rw [hemp, Nat.cast_zero]; positivity
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
  have ht_le_M_nat : t ≤ L.card :=
    (mem_richPoints_iff.mp hq₀).trans (Finset.card_filter_le _ _)
  have hM1 : 1 ≤ M := by dsimp only [M]; exact_mod_cast (by omega : 1 ≤ L.card)
  have htr_pos : 0 < tr := by dsimp only [tr]; exact_mod_cast (by omega : 0 < t)
  have htr_le_M : tr ≤ M := by dsimp only [tr, M]; exact_mod_cast ht_le_M_nat
  have hone_le_div : 1 ≤ M / tr := (one_le_div htr_pos).mpr htr_le_M
  by_cases ht2 : t = 2
  · subst ht2
    have hsq_real : 2 * ((richPoints L 2).card : ℝ) ≤ M ^ 2 := by
      dsimp only [M]; exact_mod_cast card_richPoints_two_mul_two_le_sq L
    have hpow_le : M ^ 2 ≤ M ^ (11 / 4 : ℝ) := by
      rw [← Real.rpow_natCast M 2]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hcard_le : ((richPoints L 2).card : ℝ) ≤ (2 : ℝ) ^ (15 / 4 : ℝ) * R := by
      have htr2 : tr = 2 := Nat.cast_two
      have hden : (2 : ℝ) ^ (15 / 4 : ℝ) ≠ 0 := by positivity
      have h2 : M ^ (11 / 4 : ℝ) =
          (2 : ℝ) ^ (15 / 4 : ℝ) * (M ^ (11 / 4 : ℝ) / tr ^ (15 / 4 : ℝ)) := by
        rw [htr2]; field_simp [hden]
      have h3 : 0 ≤ (2 : ℝ) ^ (15 / 4 : ℝ) * (M / tr) :=
        mul_nonneg (by positivity) (by linarith)
      dsimp only [R]; linarith
    exact hcard_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR_nonneg)
  · set k : ℕ := t - 1
    have hk2 : 2 ≤ k := by omega
    have hkr_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h2k_ge : tr ≤ 2 * (k : ℝ) := by
      dsimp only [tr]; exact_mod_cast (by omega : t ≤ 2 * k)
    let P_dual := dualPointSet L
    let L_dual := (richPoints L t).image dualAffineLine
    have hmain := hSdZ p P_dual L_dual k hk2 fun ℓ' hℓ' ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hℓ'
      exact sub_one_le_card_inter_dualAffineLine hq
    rw [Finset.card_image_of_injective _ dualAffineLine_injective] at hmain
    set Nd : ℝ := (P_dual.card : ℝ)
    have hNd_nonneg : 0 ≤ Nd := Nat.cast_nonneg _
    have hNd_le_M : Nd ≤ M := by dsimp only [Nd, M]; exact_mod_cast card_dualPointSet_le L
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hterm1 :
        Nd ^ (11 / 4 : ℝ) * (k : ℝ) ^ (-15 / 4 : ℝ) ≤
          (2 : ℝ) ^ (15 / 4 : ℝ) * (M ^ (11 / 4 : ℝ) / tr ^ (15 / 4 : ℝ)) := by
      have hN11 : Nd ^ (11 / 4 : ℝ) ≤ M ^ (11 / 4 : ℝ) :=
        Real.rpow_le_rpow hNd_nonneg hNd_le_M (by norm_num)
      have hk_inv :
          (k : ℝ) ^ (-15 / 4 : ℝ) ≤ (2 : ℝ) ^ (15 / 4 : ℝ) / tr ^ (15 / 4 : ℝ) := by
        rw [show (-15 / 4 : ℝ) = -(15 / 4 : ℝ) by norm_num, Real.rpow_neg hkr_pos.le,
          ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
          ← Real.mul_rpow (by positivity) hkr_pos.le]
        exact Real.rpow_le_rpow htr_pos.le h2k_ge (by norm_num)
      exact (mul_le_mul hN11 hk_inv (by positivity) (by positivity)).trans_eq (by ring)
    have hterm2 : Nd * (k : ℝ) ^ (-1 : ℝ) ≤ 2 * (M / tr) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hkr_pos,
        show 2 * (M / tr) * (k : ℝ) = M * (2 * (k : ℝ) / tr) by ring]
      have hratio : 1 ≤ 2 * (k : ℝ) / tr := (one_le_div htr_pos).mpr h2k_ge
      nlinarith
    have hterm3 :
        Nd ^ (13 / 2 : ℝ) * (p : ℝ) ^ (-15 / 2 : ℝ) ≤ C₀ ^ (13 / 2 : ℝ) * (M / tr) :=
      (rpow_cutoff_term_le hNd_nonneg hC₀ hp_pos (hNd_le_M.trans hcut)).trans
        (le_mul_of_one_le_right (Real.rpow_nonneg hC₀ _) hone_le_div)
    have hsum_le :
        Nd ^ (11 / 4 : ℝ) * (k : ℝ) ^ (-15 / 4 : ℝ) + Nd * (k : ℝ) ^ (-1 : ℝ) +
            Nd ^ (13 / 2 : ℝ) * (p : ℝ) ^ (-15 / 2 : ℝ) ≤ K₀ * R := by
      have hC₀13 : 0 ≤ C₀ ^ (13 / 2 : ℝ) := Real.rpow_nonneg hC₀ _
      have hx1 : 0 ≤ C₀ ^ (13 / 2 : ℝ) * (M ^ (11 / 4 : ℝ) / tr ^ (15 / 4 : ℝ)) := by positivity
      have hx2 : 0 ≤ ((2 : ℝ) ^ (15 / 4 : ℝ) + 2) * (M ^ (11 / 4 : ℝ) / tr ^ (15 / 4 : ℝ)) := by
        positivity
      have hx3 : 0 ≤ (2 : ℝ) ^ (15 / 4 : ℝ) * (M / tr) := by positivity
      have hx4 : 0 ≤ M ^ (11 / 4 : ℝ) / tr ^ (15 / 4 : ℝ) := by positivity
      dsimp only [K₀, R]; linarith
    exact (hmain.trans (mul_le_mul_of_nonneg_left hsum_le hC₁pos.le)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hR_nonneg)

/-- **Stevens–de Zeeuw $t$-rich point bound over prime fields**: there exists an absolute constant
`C > 0` such that for every prime `p`, line family `L ⊆ AffineLine (ZMod p)` with
`|L| ≤ p^(15/13)`, and integer `t ≥ 2`, the number of $t$-rich points satisfies
`|richPoints L t| ≤ C * (|L|^(11/4) / t^(15/4) + |L| / t)`. -/
theorem exists_const_card_richPoints_le_stevensDeZeeuw :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Finset (AffineLine (ZMod p))) (t : ℕ),
        (L.card : ℝ) ≤ (p : ℝ) ^ (15 / 13 : ℝ) →
        2 ≤ t →
        ((richPoints L t).card : ℝ) ≤
          C * ((L.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) +
            (L.card : ℝ) / (t : ℝ)) := by
  obtain ⟨C, hCpos, hbound⟩ :=
    exists_const_card_richPoints_le_stevensDeZeeuw_of_le_mul (C₀ := 1) zero_le_one
  exact ⟨C, hCpos, fun p _ L t hcut ht ↦ hbound p L t (by simpa using hcut) ht⟩

end RichPointsBound

/-! ### 3. Stevens–de Zeeuw point–line incidence bound over prime fields -/

section PointLineIncidenceBound

private lemma pointLineIncidences_biUnion_range_le {F : Type*} [Mul F] [Add F] [Fintype F]
    [DecidableEq F] (P : Finset (F × F)) (S : ℕ → Finset (AffineLine F)) :
    ∀ K : ℕ, pointLineIncidences P ((Finset.range K).biUnion S) ≤
      ∑ i ∈ Finset.range K, pointLineIncidences P (S i)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
    exact (pointLineIncidences_union_right_le P _ _).trans
      (Nat.add_le_add_left (pointLineIncidences_biUnion_range_le P S k) _)

private lemma pointLineIncidences_high_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Finset (F × F)) (L : Finset (AffineLine F)) :
    (pointLineIncidences P
        (L.filter fun ℓ ↦ 2 * Real.sqrt (P.card : ℝ) ≤ ((P ∩ lineFinset ℓ).card : ℝ)) : ℝ) ≤
      2 * (P.card : ℝ) := by
  set Lh := L.filter fun ℓ ↦ 2 * Real.sqrt (P.card : ℝ) ≤ ((P ∩ lineFinset ℓ).card : ℝ)
  have hlow : 2 * Real.sqrt (P.card : ℝ) * (Lh.card : ℝ) ≤ (pointLineIncidences P Lh : ℝ) := by
    rw [pointLineIncidences_def, Nat.cast_sum]
    calc 2 * Real.sqrt (P.card : ℝ) * (Lh.card : ℝ)
        = ∑ _ℓ ∈ Lh, 2 * Real.sqrt (P.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ℓ ∈ Lh, ((P ∩ lineFinset ℓ).card : ℝ) :=
          Finset.sum_le_sum fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
  linarith [pointLineIncidences_le_cs_left P Lh]

private lemma exists_dyadic_shell {n : ℕ} {Δ x : ℝ} (hΔ : 2 ≤ Δ) (hx_low : Δ ≤ x)
    (hx_up : x ≤ (n : ℝ)) :
    ∃ i ∈ Finset.range (n + 1), (2 : ℝ) ^ i * Δ ≤ x ∧ x < (2 : ℝ) ^ (i + 1) * Δ := by
  let A := (Finset.range (n + 2)).filter fun j ↦ (2 : ℝ) ^ j * Δ ≤ x
  have h0 : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hx_low⟩
  have hn1_not : n + 1 ∉ A := fun hmem ↦ by
    have hle : (2 : ℝ) ^ (n + 1) * Δ ≤ x := (Finset.mem_filter.mp hmem).2
    have hpow_real : (n : ℝ) + 1 < (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num) : n + 1 < 2 ^ (n + 1))
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (n + 1) by positivity]
  let i := A.max' ⟨0, h0⟩
  have hiA : i ∈ A := Finset.max'_mem A ⟨0, h0⟩
  rcases Finset.mem_filter.mp hiA with ⟨hirange, hilow⟩
  have hilt : i < n + 1 := by
    have := Finset.mem_range.mp hirange
    have : i ≠ n + 1 := fun heq ↦ hn1_not (heq ▸ hiA)
    omega
  refine ⟨i, Finset.mem_range.mpr hilt, hilow, ?_⟩
  by_contra! hge
  have := Finset.le_max' A (i + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩)
  omega

private lemma sdz_dyadic_absorb_lower_terms {N tr pr C₀ : ℝ} (hN1 : 1 ≤ N) (htr_pos : 0 < tr)
    (htr_le_N : tr ≤ N) (htr_sqrt : tr ≤ 2 * Real.sqrt N) (hC₀ : 0 ≤ C₀) (hp_pos : 0 < pr)
    (hcut : N ≤ C₀ * pr ^ (15 / 13 : ℝ)) :
    N ^ (11 / 4 : ℝ) * tr ^ (-15 / 4 : ℝ) + N * tr ^ (-1 : ℝ) +
        N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) ≤
      (1 + (1 + C₀ ^ (13 / 2 : ℝ)) * (2 : ℝ) ^ (11 / 4 : ℝ)) *
        (N ^ (11 / 4 : ℝ) * tr ^ (-15 / 4 : ℝ)) := by
  have hN_pos : 0 < N := by linarith
  have h1_le_Ntr : 1 ≤ N * tr ^ (-1 : ℝ) := by
    rwa [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div htr_pos]
  have hcut_term :
      N ^ (13 / 2 : ℝ) * pr ^ (-15 / 2 : ℝ) ≤ C₀ ^ (13 / 2 : ℝ) * (N * tr ^ (-1 : ℝ)) :=
    (rpow_cutoff_term_le hN_pos.le hC₀ hp_pos hcut).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hC₀ _) h1_le_Ntr)
  have hNtr_le :
      N * tr ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (11 / 4 : ℝ) * (N ^ (11 / 4 : ℝ) * tr ^ (-15 / 4 : ℝ)) := by
    have htr_rpow : tr ^ (11 / 4 : ℝ) ≤ (2 : ℝ) ^ (11 / 4 : ℝ) * N ^ (7 / 4 : ℝ) := by
      have hsqrt_eq : 2 * Real.sqrt N = 2 * N ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
      calc tr ^ (11 / 4 : ℝ)
          ≤ (2 * N ^ (1 / 2 : ℝ)) ^ (11 / 4 : ℝ) :=
            Real.rpow_le_rpow htr_pos.le (htr_sqrt.trans_eq hsqrt_eq) (by norm_num)
        _ = (2 : ℝ) ^ (11 / 4 : ℝ) * N ^ (11 / 8 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN_pos.le]; norm_num
        _ ≤ (2 : ℝ) ^ (11 / 4 : ℝ) * N ^ (7 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by positivity)
    have hmul :=
      mul_le_mul_of_nonneg_right htr_rpow (by positivity : 0 ≤ N * tr ^ (-15 / 4 : ℝ))
    have hlhs : tr ^ (11 / 4 : ℝ) * (N * tr ^ (-15 / 4 : ℝ)) = N * tr ^ (-1 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add htr_pos]; norm_num
    have hN_add : N ^ (7 / 4 : ℝ) * N = N ^ (11 / 4 : ℝ) := by
      calc N ^ (7 / 4 : ℝ) * N = N ^ (7 / 4 : ℝ) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = N ^ (11 / 4 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hrhs :
        (2 : ℝ) ^ (11 / 4 : ℝ) * N ^ (7 / 4 : ℝ) * (N * tr ^ (-15 / 4 : ℝ)) =
          (2 : ℝ) ^ (11 / 4 : ℝ) * (N ^ (11 / 4 : ℝ) * tr ^ (-15 / 4 : ℝ)) := by
      calc (2 : ℝ) ^ (11 / 4 : ℝ) * N ^ (7 / 4 : ℝ) * (N * tr ^ (-15 / 4 : ℝ))
          = (2 : ℝ) ^ (11 / 4 : ℝ) * ((N ^ (7 / 4 : ℝ) * N) * tr ^ (-15 / 4 : ℝ)) := by ring
        _ = (2 : ℝ) ^ (11 / 4 : ℝ) * (N ^ (11 / 4 : ℝ) * tr ^ (-15 / 4 : ℝ)) := by rw [hN_add]
    linarith
  have hC₀_nonneg : 0 ≤ C₀ ^ (13 / 2 : ℝ) := Real.rpow_nonneg hC₀ _
  nlinarith [show 0 ≤ N ^ (11 / 4 : ℝ) * tr ^ (-15 / 4 : ℝ) by positivity]

private lemma sdz_delta_rpow_le {N M Δ : ℝ} (hN_pos : 0 < N) (hM_pos : 0 < M)
    (hΔ_ge : N ^ (11 / 15 : ℝ) / M ^ (4 / 15 : ℝ) ≤ Δ) :
    N ^ (11 / 4 : ℝ) * Δ ^ (-11 / 4 : ℝ) ≤ (N * M) ^ (11 / 15 : ℝ) := by
  have hΔ_inv :
      Δ ^ (-11 / 4 : ℝ) ≤ (N ^ (11 / 15 : ℝ) / M ^ (4 / 15 : ℝ)) ^ (-11 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hΔ_ge (by norm_num)
  have hdiv :
      (N ^ (11 / 15 : ℝ) / M ^ (4 / 15 : ℝ)) ^ (-11 / 4 : ℝ) =
        N ^ (-121 / 60 : ℝ) * M ^ (11 / 15 : ℝ) := by
    rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg (by positivity), ← Real.rpow_mul hM_pos.le]
    norm_num
  calc N ^ (11 / 4 : ℝ) * Δ ^ (-11 / 4 : ℝ)
      ≤ N ^ (11 / 4 : ℝ) * (N ^ (-121 / 60 : ℝ) * M ^ (11 / 15 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hΔ_inv.trans_eq hdiv) (by positivity)
    _ = (N ^ (11 / 4 : ℝ) * N ^ (-121 / 60 : ℝ)) * M ^ (11 / 15 : ℝ) := by ring
    _ = N ^ (11 / 15 : ℝ) * M ^ (11 / 15 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    _ = (N * M) ^ (11 / 15 : ℝ) := (Real.mul_rpow hN_pos.le hM_pos.le).symm

/-- **Stevens–de Zeeuw point–line incidence bound over prime fields (parameterized cutoff)**:
for every `C₀ ≥ 0`, there exists `C > 0` such that for every prime `p`, point set
`P ⊆ (ZMod p)²` with `|P| ≤ C₀ * p^(15/13)`, and line family `L ⊆ AffineLine (ZMod p)`,
`pointLineIncidences P L ≤ C * ((|P| * |L|)^(11/15) + |P| + |L|)`. -/
theorem exists_const_pointLineIncidences_le_stevensDeZeeuw_of_le_mul {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
        (L : Finset (AffineLine (ZMod p))),
        (P.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) →
        (pointLineIncidences P L : ℝ) ≤
          C * (((P.card : ℝ) * (L.card : ℝ)) ^ (11 / 15 : ℝ) +
            (P.card : ℝ) + (L.card : ℝ)) := by
  obtain ⟨C₁, hC₁pos, hSdZ⟩ := exists_const_card_richLines_le_stevensDeZeeuw
  let K₁ : ℝ := 1 + (1 + C₀ ^ (13 / 2 : ℝ)) * (2 : ℝ) ^ (11 / 4 : ℝ)
  have hK₁pos : 0 < K₁ := by
    have : 0 ≤ C₀ ^ (13 / 2 : ℝ) := Real.rpow_nonneg hC₀ _; positivity
  let r : ℝ := (2 : ℝ) ^ (-11 / 4 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  let C : ℝ := 2 + 2 * C₁ * K₁ / (1 - r)
  refine ⟨C, by positivity, fun p _ P L hcut ↦ ?_⟩
  set N : ℝ := (P.card : ℝ)
  set M : ℝ := (L.card : ℝ)
  by_cases hP0 : P.card = 0
  · rw [Finset.card_eq_zero.mp hP0, pointLineIncidences_empty_left, Nat.cast_zero]; positivity
  by_cases hL0 : L.card = 0
  · rw [Finset.card_eq_zero.mp hL0, pointLineIncidences_empty_right, Nat.cast_zero]; positivity
  have hN1 : 1 ≤ N := by dsimp only [N]; exact_mod_cast Nat.pos_of_ne_zero hP0
  have hM1 : 1 ≤ M := by dsimp only [M]; exact_mod_cast Nat.pos_of_ne_zero hL0
  have hN_pos : 0 < N := by linarith
  have hM_pos : 0 < M := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let deg : AffineLine (ZMod p) → ℕ := fun ℓ ↦ (P ∩ lineFinset ℓ).card
  set Δ : ℝ := max 2 (N ^ (11 / 15 : ℝ) / M ^ (4 / 15 : ℝ))
  have hΔ2 : 2 ≤ Δ := le_max_left _ _
  have hΔ_pos : 0 < Δ := by linarith
  set L_high := L.filter fun ℓ ↦ 2 * Real.sqrt N ≤ (deg ℓ : ℝ)
  set L_rem := L.filter fun ℓ ↦ ¬ (2 * Real.sqrt N ≤ (deg ℓ : ℝ))
  set L_low := L_rem.filter fun ℓ ↦ (deg ℓ : ℝ) < Δ
  set L_mid := L_rem.filter fun ℓ ↦ ¬ ((deg ℓ : ℝ) < Δ)
  have hsplit_main :
      (pointLineIncidences P L : ℝ) =
        (pointLineIncidences P L_high : ℝ) + (pointLineIncidences P L_low : ℝ) +
          (pointLineIncidences P L_mid : ℝ) := by
    simp only [pointLineIncidences_def, Nat.cast_sum]
    linarith [Finset.sum_filter_add_sum_filter_not L
        (fun ℓ ↦ 2 * Real.sqrt N ≤ (deg ℓ : ℝ)) (fun ℓ ↦ (deg ℓ : ℝ)),
      Finset.sum_filter_add_sum_filter_not L_rem
        (fun ℓ ↦ (deg ℓ : ℝ) < Δ) (fun ℓ ↦ (deg ℓ : ℝ))]
  have hhigh : (pointLineIncidences P L_high : ℝ) ≤ 2 * N := pointLineIncidences_high_le P L
  have hlow : (pointLineIncidences P L_low : ℝ) ≤ (N * M) ^ (11 / 15 : ℝ) + 2 * M := by
    have h1 : (pointLineIncidences P L_low : ℝ) ≤ Δ * (L_low.card : ℝ) := by
      rw [pointLineIncidences_def, Nat.cast_sum]
      calc ∑ ℓ ∈ L_low, (deg ℓ : ℝ)
          ≤ ∑ _ℓ ∈ L_low, Δ := Finset.sum_le_sum fun ℓ hℓ ↦ le_of_lt (Finset.mem_filter.mp hℓ).2
        _ = Δ * (L_low.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_low : (L_low.card : ℝ) ≤ M := by
      dsimp only [M]
      exact_mod_cast Finset.card_le_card
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hΔ_le : Δ ≤ 2 + N ^ (11 / 15 : ℝ) / M ^ (4 / 15 : ℝ) := by
      have : 0 ≤ N ^ (11 / 15 : ℝ) / M ^ (4 / 15 : ℝ) := by positivity
      exact max_le (by linarith) (by linarith)
    have hM_eq : (M ^ (4 / 15 : ℝ))⁻¹ * M = M ^ (11 / 15 : ℝ) := by
      calc (M ^ (4 / 15 : ℝ))⁻¹ * M
          = M ^ (-4 / 15 : ℝ) * M ^ (1 : ℝ) := by
            rw [← Real.rpow_neg hM_pos.le, Real.rpow_one]; norm_num
        _ = M ^ (11 / 15 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
    have hprod_eq : N ^ (11 / 15 : ℝ) / M ^ (4 / 15 : ℝ) * M = (N * M) ^ (11 / 15 : ℝ) := by
      rw [div_eq_mul_inv, mul_assoc, hM_eq, ← Real.mul_rpow hN_pos.le hM_pos.le]
    calc (pointLineIncidences P L_low : ℝ)
        ≤ Δ * M := h1.trans (mul_le_mul_of_nonneg_left hcard_low hΔ_pos.le)
      _ ≤ (2 + N ^ (11 / 15 : ℝ) / M ^ (4 / 15 : ℝ)) * M :=
          mul_le_mul_of_nonneg_right hΔ_le hM_pos.le
      _ = (N * M) ^ (11 / 15 : ℝ) + 2 * M := by rw [add_mul, hprod_eq]; ring
  let S : ℕ → Finset (AffineLine (ZMod p)) := fun i ↦
    L_mid.filter fun ℓ ↦ (2 : ℝ) ^ i * Δ ≤ (deg ℓ : ℝ) ∧ (deg ℓ : ℝ) < (2 : ℝ) ^ (i + 1) * Δ
  have hcover : L_mid ⊆ (Finset.range (P.card + 1)).biUnion S := fun ℓ hℓ ↦ by
    rcases Finset.mem_filter.mp hℓ with ⟨_, hnotlt⟩
    push Not at hnotlt
    obtain ⟨i, hir, hilow, hiup⟩ := exists_dyadic_shell hΔ2 hnotlt
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
    exact Finset.mem_biUnion.mpr ⟨i, hir, Finset.mem_filter.mpr ⟨hℓ, hilow, hiup⟩⟩
  have hshell_bound :
      ∀ i ∈ Finset.range (P.card + 1),
        (pointLineIncidences P (S i) : ℝ) ≤
          2 * C₁ * K₁ * (N * M) ^ (11 / 15 : ℝ) * r ^ i := by
    intro i _
    by_cases hSi0 : (S i).card = 0
    · rw [Finset.card_eq_zero.mp hSi0, pointLineIncidences_empty_right, Nat.cast_zero]; positivity
    obtain ⟨ℓ₀, hℓ₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hSi0)
    rcases Finset.mem_filter.mp hℓ₀ with ⟨hℓ₀_mid, hℓ₀_low, _⟩
    have hℓ₀_sqrt : (deg ℓ₀ : ℝ) < 2 * Real.sqrt N :=
      lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ₀_mid).1).2
    let ti : ℕ := ⌈(2 : ℝ) ^ i * Δ⌉₊
    have hti2 : 2 ≤ ti := by
      have h2i_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      simpa using Nat.ceil_mono (by nlinarith : (2 : ℝ) ≤ (2 : ℝ) ^ i * Δ)
    have hti_le_deg0 : ti ≤ deg ℓ₀ := Nat.ceil_le.mpr hℓ₀_low
    have hti_le_N : (ti : ℝ) ≤ N := by
      dsimp only [N]
      exact_mod_cast hti_le_deg0.trans (Finset.card_le_card Finset.inter_subset_left)
    have hti_sqrt : (ti : ℝ) ≤ 2 * Real.sqrt N :=
      (Nat.cast_le.mpr hti_le_deg0).trans hℓ₀_sqrt.le
    have hti_pos : 0 < (ti : ℝ) := by exact_mod_cast (by omega : 0 < ti)
    have hcard_Si := hSdZ p P (S i) ti hti2 fun ℓ hℓ ↦
      Nat.ceil_le.mpr (Finset.mem_filter.mp hℓ).2.1
    have habsorb := sdz_dyadic_absorb_lower_terms hN1 hti_pos hti_le_N hti_sqrt hC₀ hp_pos hcut
    have hcard_Si' :
        ((S i).card : ℝ) ≤ C₁ * K₁ * (N ^ (11 / 4 : ℝ) * (ti : ℝ) ^ (-15 / 4 : ℝ)) :=
      (hcard_Si.trans (mul_le_mul_of_nonneg_left habsorb hC₁pos.le)).trans_eq (by ring)
    have hti_rpow : (ti : ℝ) ^ (-15 / 4 : ℝ) ≤ ((2 : ℝ) ^ i * Δ) ^ (-15 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.le_ceil _) (by norm_num)
    have hinc_Si :
        (pointLineIncidences P (S i) : ℝ) ≤ 2 * ((2 : ℝ) ^ i * Δ) * ((S i).card : ℝ) := by
      rw [pointLineIncidences_def, Nat.cast_sum]
      calc ∑ ℓ ∈ S i, (deg ℓ : ℝ)
          ≤ ∑ _ℓ ∈ S i, (2 : ℝ) ^ (i + 1) * Δ :=
            Finset.sum_le_sum fun ℓ hℓ ↦ le_of_lt (Finset.mem_filter.mp hℓ).2.2
        _ = 2 * ((2 : ℝ) ^ i * Δ) * ((S i).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, pow_succ]; ring
    have halg_shell :
        ((2 : ℝ) ^ i * Δ) * ((2 : ℝ) ^ i * Δ) ^ (-15 / 4 : ℝ) = Δ ^ (-11 / 4 : ℝ) * r ^ i := by
      calc ((2 : ℝ) ^ i * Δ) * ((2 : ℝ) ^ i * Δ) ^ (-15 / 4 : ℝ)
          = ((2 : ℝ) ^ i * Δ) ^ (1 : ℝ) * ((2 : ℝ) ^ i * Δ) ^ (-15 / 4 : ℝ) := by
            rw [Real.rpow_one]
        _ = ((2 : ℝ) ^ i * Δ) ^ (-11 / 4 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
        _ = Δ ^ (-11 / 4 : ℝ) * r ^ i := by
            rw [Real.mul_rpow (by positivity) hΔ_pos.le, ← Real.rpow_natCast 2 i,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (i : ℝ) (-11 / 4 : ℝ),
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, mul_comm]
    have hdelta_prod := sdz_delta_rpow_le hN_pos hM_pos (le_max_right 2 _)
    calc (pointLineIncidences P (S i) : ℝ)
        ≤ 2 * ((2 : ℝ) ^ i * Δ) *
            (C₁ * K₁ * (N ^ (11 / 4 : ℝ) * ((2 : ℝ) ^ i * Δ) ^ (-15 / 4 : ℝ))) :=
          hinc_Si.trans <| mul_le_mul_of_nonneg_left
            (hcard_Si'.trans <| mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hti_rpow (by positivity)) (by positivity))
            (by positivity)
      _ = 2 * C₁ * K₁ * (N ^ (11 / 4 : ℝ) * Δ ^ (-11 / 4 : ℝ)) * r ^ i := by
          have := congrArg (2 * C₁ * K₁ * N ^ (11 / 4 : ℝ) * ·) halg_shell
          linarith
      _ ≤ 2 * C₁ * K₁ * (N * M) ^ (11 / 15 : ℝ) * r ^ i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdelta_prod (by positivity)) (by positivity)
  have hmid :
      (pointLineIncidences P L_mid : ℝ) ≤
        2 * C₁ * K₁ / (1 - r) * (N * M) ^ (11 / 15 : ℝ) := by
    have hbiUnion_le :
        pointLineIncidences P L_mid ≤
          ∑ i ∈ Finset.range (P.card + 1), pointLineIncidences P (S i) :=
      (pointLineIncidences_mono Subset.rfl hcover).trans
        (pointLineIncidences_biUnion_range_le P S (P.card + 1))
    have hgeom : ∑ i ∈ Finset.range (P.card + 1), r ^ i ≤ 1 / (1 - r) := by
      rw [geom_sum_eq (ne_of_lt hr_lt_one),
        show r ^ (P.card + 1) - 1 = -(1 - r ^ (P.card + 1)) by ring,
        show r - 1 = -(1 - r) by ring, neg_div_neg_eq, div_le_div_iff_of_pos_right h1mr_pos]
      linarith [show 0 ≤ r ^ (P.card + 1) by positivity]
    calc (pointLineIncidences P L_mid : ℝ)
        ≤ ∑ i ∈ Finset.range (P.card + 1), (pointLineIncidences P (S i) : ℝ) := by
          exact_mod_cast hbiUnion_le
      _ ≤ ∑ i ∈ Finset.range (P.card + 1),
            2 * C₁ * K₁ * (N * M) ^ (11 / 15 : ℝ) * r ^ i := Finset.sum_le_sum hshell_bound
      _ = 2 * C₁ * K₁ * (N * M) ^ (11 / 15 : ℝ) *
            ∑ i ∈ Finset.range (P.card + 1), r ^ i := (Finset.mul_sum ..).symm
      _ ≤ 2 * C₁ * K₁ * (N * M) ^ (11 / 15 : ℝ) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * C₁ * K₁ / (1 - r) * (N * M) ^ (11 / 15 : ℝ) := by ring
  rw [hsplit_main]
  have : 0 ≤ 2 * C₁ * K₁ / (1 - r) * (N + M) := by positivity
  have : 0 ≤ (N * M) ^ (11 / 15 : ℝ) := by positivity
  dsimp only [C]; linarith

/-- **Stevens–de Zeeuw point–line incidence bound over prime fields**: there exists an absolute
constant `C > 0` such that for every prime `p`, point set `P ⊆ (ZMod p)²` with `|P| ≤ p^(15/13)`,
and line family `L ⊆ AffineLine (ZMod p)`,
`pointLineIncidences P L ≤ C * ((|P| * |L|)^(11/15) + |P| + |L|)`. -/
theorem exists_const_pointLineIncidences_le_stevensDeZeeuw :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (P : Finset (ZMod p × ZMod p))
        (L : Finset (AffineLine (ZMod p))),
        (P.card : ℝ) ≤ (p : ℝ) ^ (15 / 13 : ℝ) →
        (pointLineIncidences P L : ℝ) ≤
          C * (((P.card : ℝ) * (L.card : ℝ)) ^ (11 / 15 : ℝ) +
            (P.card : ℝ) + (L.card : ℝ)) := by
  obtain ⟨C, hCpos, hbound⟩ :=
    exists_const_pointLineIncidences_le_stevensDeZeeuw_of_le_mul (C₀ := 1) zero_le_one
  exact ⟨C, hCpos, fun p _ P L hcut ↦ hbound p P L (by simpa using hcut)⟩

end PointLineIncidenceBound

/-! ### 4. Projective $2$-flat rich-points corollary and prime-field witness -/

section ProjectiveTwoFlat

private def pairChartEmb (K : Type*) [DivisionRing K] (i : Fin 3) (q : K × K) :
    ℙ K (Fin 3 → K) :=
  Projectivization.affineChartEmbedding K i ![q.1, q.2]

private lemma pairChartEmb_injective {K : Type*} [DivisionRing K] (i : Fin 3) :
    Function.Injective (pairChartEmb K i) := fun _ _ h ↦ by
  have hxy := (Projectivization.affineChartEmbedding K i).injective h
  exact Prod.ext (congr_fun hxy 0) (congr_fun hxy 1)

private lemma range_pairChartEmb {K : Type*} [DivisionRing K] (i : Fin 3) :
    Set.range (pairChartEmb K i) = Projectivization.affineOpen i := by
  ext y; rw [← Projectivization.range_affineChartEmbedding i]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨![q.1, q.2], hq⟩, fun ⟨z, hz⟩ ↦ ⟨(z 0, z 1), ?_⟩⟩
  rw [← hz]; simp only [pairChartEmb]; congr 1; ext j; fin_cases j <;> rfl

private def affineLineOfLinearEq {F : Type*} [Field F] [DecidableEq F] (A B C : F) :
    AffineLine F :=
  if B = 0 then .vertical (-C / A) else .nonVertical (-A / B) (-C / B)

private lemma mem_affineLineOfLinearEq_iff {F : Type*} [Field F] [DecidableEq F] {A B C : F}
    (hAB : A ≠ 0 ∨ B ≠ 0) (q : F × F) :
    (affineLineOfLinearEq A B C).mem q ↔ A * q.1 + B * q.2 + C = 0 := by
  unfold affineLineOfLinearEq; split_ifs with hB
  · have hA : A ≠ 0 := hAB.resolve_right (not_not.mpr hB)
    simp only [AffineLine.mem_vertical, hB, zero_mul, add_zero]
    exact ⟨fun hq ↦ by rw [hq]; field_simp [hA]; ring,
      fun h ↦ by field_simp [hA]; linear_combination h⟩
  · simp only [AffineLine.mem_nonVertical]
    exact ⟨fun hq ↦ by have h := congrArg (B * ·) hq; field_simp [hB] at h; linear_combination h,
      fun h ↦ by field_simp [hB]; linear_combination h⟩

private lemma affineLine_eq_of_forall_mem_iff {F : Type*} [Field F] {ℓ₁ ℓ₂ : AffineLine F}
    (h : ∀ q : F × F, ℓ₁.mem q ↔ ℓ₂.mem q) : ℓ₁ = ℓ₂ := by
  cases ℓ₁ with
  | vertical x₀ =>
    exact eq_of_mem_of_mem_of_ne (fun e ↦ zero_ne_one (Prod.mk.inj e).2)
      rfl rfl ((h (x₀, 0)).mp rfl) ((h (x₀, 1)).mp rfl)
  | nonVertical m b =>
    exact eq_of_mem_of_mem_of_ne (fun e ↦ zero_ne_one (Prod.mk.inj e).1)
      (by simp) (by simp) ((h (0, b)).mp (by simp)) ((h (1, m + b)).mp (by simp))

private lemma exists_normal_of_finrank_two {F : Type*} [Field F]
    {M : Submodule F (Fin 3 → F)} (hM : Module.finrank F M = 2) :
    ∃ c : Fin 3 → F, c ≠ 0 ∧ ∀ v : Fin 3 → F, v ∈ M ↔ ∑ j : Fin 3, c j * v j = 0 := by
  classical
  have hquot : Module.finrank F ((Fin 3 → F) ⧸ M) = 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank M
    rw [hM, Module.finrank_fin_fun] at hsum; omega
  have : Module.Finite F ((Fin 3 → F) ⧸ M) :=
    Module.finite_of_finrank_pos (by rw [hquot]; norm_num)
  let α : ((Fin 3 → F) ⧸ M) ≃ₗ[F] F :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hquot, Module.finrank_self])
  let f : (Fin 3 → F) →ₗ[F] F := α.toLinearMap.comp M.mkQ
  let c : Fin 3 → F := fun j ↦ f (Pi.single j 1)
  have hf_eq : ∀ v : Fin 3 → F, f v = ∑ j : Fin 3, c j * v j := fun v ↦ by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    obtain ⟨q, hq⟩ := α.surjective 1
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective M q
    have hfv1 : f v = 1 := hq
    rw [hf_eq, hc0] at hfv1; simp at hfv1
  refine ⟨c, hc_ne, fun v ↦ ?_⟩
  rw [← hf_eq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_eq_zero_iff α α.injective,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

private lemma exists_affineLine_iff_mem_of_finrank_two {F : Type*} [Field F]
    (i : Fin 3) {ℓ' : Projectivization.Subspace F (Fin 3 → F)}
    (hfin : Module.finrank F ℓ'.submodule = 2) {q₀ : F × F}
    (hq₀ : pairChartEmb F i q₀ ∈ ℓ') :
    ∃ ℓ_aff : AffineLine F, ∀ q : F × F, ℓ_aff.mem q ↔ pairChartEmb F i q ∈ ℓ' := by
  classical
  obtain ⟨c, hc_ne, hc_mem⟩ := exists_normal_of_finrank_two hfin
  let A : F := c (i.succAbove 0)
  let B : F := c (i.succAbove 1)
  let C : F := c i
  have hchart : ∀ q : F × F, pairChartEmb F i q ∈ ℓ' ↔ A * q.1 + B * q.2 + C = 0 := fun q ↦ by
    rw [pairChartEmb, Projectivization.affineChartEmbedding_apply,
      ← Projectivization.Subspace.mem_submodule_iff ℓ' (Fin.insertNth_one_ne_zero i _),
      hc_mem, Fin.sum_univ_succAbove _ i, Fin.sum_univ_two]
    simp only [Fin.insertNth_apply_same, mul_one, Fin.insertNth_apply_succAbove,
      Matrix.cons_val_zero, Matrix.cons_val_one, A, B, C]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h0; rcases h0 with ⟨hA0, hB0⟩
    have hC0 : C = 0 := by
      have := (hchart q₀).mp hq₀; rw [hA0, hB0] at this; linear_combination this
    apply hc_ne; ext l
    refine i.succAboveCases hC0 (fun j ↦ ?_) l; fin_cases j <;> assumption
  exact ⟨affineLineOfLinearEq A B C, fun q ↦
    (mem_affineLineOfLinearEq_iff hAB q).trans (hchart q).symm⟩

private lemma projSubspace_eq_of_finrank_two_of_mem_pair {F : Type*} [Field F]
    {ℓ₁ ℓ₂ : Projectivization.Subspace F (Fin 3 → F)}
    (h₁ : Module.finrank F ℓ₁.submodule = 2) (h₂ : Module.finrank F ℓ₂.submodule = 2)
    {y₁ y₂ : ℙ F (Fin 3 → F)} (hne : y₁ ≠ y₂)
    (hy₁₁ : y₁ ∈ ℓ₁) (hy₂₁ : y₂ ∈ ℓ₁) (hy₁₂ : y₁ ∈ ℓ₂) (hy₂₂ : y₂ ∈ ℓ₂) :
    ℓ₁ = ℓ₂ := by
  let S : Submodule F (Fin 3 → F) := Submodule.span F (Set.range ![y₁.rep, y₂.rep])
  have hS_fin : Module.finrank F S = 2 := by
    simpa [S] using finrank_span_eq_card (Projectivization.linearIndependent_pair_iff_ne.mpr hne)
  have hmem_sub : ∀ {y : ℙ F (Fin 3 → F)} {ℓ : Projectivization.Subspace F (Fin 3 → F)},
      y ∈ ℓ → y.rep ∈ ℓ.submodule := fun {y ℓ} hy ↦ by
    rwa [Projectivization.Subspace.mem_submodule_iff ℓ y.rep_ne_zero, y.mk_rep]
  have hS_le₁ : S ≤ ℓ₁.submodule := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    fin_cases j; · exact hmem_sub hy₁₁
    · exact hmem_sub hy₂₁
  have hS_le₂ : S ≤ ℓ₂.submodule := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    fin_cases j; · exact hmem_sub hy₁₂
    · exact hmem_sub hy₂₂
  exact Projectivization.Subspace.submodule.injective
    ((Submodule.eq_of_le_of_finrank_eq hS_le₁ (hS_fin.trans h₁.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq hS_le₂ (hS_fin.trans h₂.symm)))

private lemma card_richProjPoints_fin3_le {C_aff : ℝ} (hC_aff_pos : 0 < C_aff)
    {p : ℕ} [Fact p.Prime] {C₀ : ℝ}
    (h_aff : ∀ (L : Finset (AffineLine (ZMod p))) (t : ℕ),
      (L.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) → 2 ≤ t →
        ((richPoints L t).card : ℝ) ≤
          C_aff * ((L.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) +
            (L.card : ℝ) / (t : ℝ)))
    (ℒ' : Finset (Projectivization.Subspace (ZMod p) (Fin 3 → ZMod p)))
    (Y : Finset (ℙ (ZMod p) (Fin 3 → ZMod p))) (t : ℕ)
    (hfin : ∀ ℓ' ∈ ℒ', Module.finrank (ZMod p) ℓ'.submodule = 2)
    (hcut : (ℒ'.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ)) (ht : 2 ≤ t)
    (hrich : ∀ y ∈ Y, t ≤
      {ℓ' : Projectivization.Subspace (ZMod p) (Fin 3 → ZMod p) | ℓ' ∈ ℒ' ∧ y ∈ ℓ'}.ncard) :
    (Y.card : ℝ) ≤
      (3 * C_aff) * ((ℒ'.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) +
        (ℒ'.card : ℝ) / (t : ℝ)) := by
  classical
  let P_chart : Fin 3 → Finset (ZMod p × ZMod p) :=
    fun i ↦ Finset.univ.filter fun q ↦ pairChartEmb (ZMod p) i q ∈ Y
  have hY_le_sum : Y.card ≤ ∑ i : Fin 3, (P_chart i).card := by
    have hcov : Y ⊆ Finset.univ.biUnion
        fun i : Fin 3 ↦ (P_chart i).image (pairChartEmb (ZMod p) i) := fun y hy ↦ by
      obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen y
      rw [← range_pairChartEmb i] at hi
      obtain ⟨q, rfl⟩ := hi
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hy⟩, rfl⟩⟩
    exact (Finset.card_le_card hcov).trans <| Finset.card_biUnion_le.trans_eq <|
      Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _ (pairChartEmb_injective i)
  have hchart_bound :
      ∀ i : Fin 3, ((P_chart i).card : ℝ) ≤
        C_aff * ((ℒ'.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) +
          (ℒ'.card : ℝ) / (t : ℝ)) := fun i ↦ by
    let rel (ℓ_aff : AffineLine (ZMod p))
        (ℓ' : Projectivization.Subspace (ZMod p) (Fin 3 → ZMod p)) : Prop :=
      ∀ q : ZMod p × ZMod p, ℓ_aff.mem q ↔ pairChartEmb (ZMod p) i q ∈ ℓ'
    let L_i : Finset (AffineLine (ZMod p)) :=
      Finset.univ.filter fun ℓ_aff ↦ ∃ ℓ' ∈ ℒ', rel ℓ_aff ℓ'
    have hLi_card : L_i.card ≤ ℒ'.card :=
      Finset.card_le_card_of_forall_subsingleton rel
        (fun _ hmem ↦ (Finset.mem_filter.mp hmem).2)
        fun _ _ _ h₁ _ h₂ ↦ affineLine_eq_of_forall_mem_iff fun q ↦ (h₁.2 q).trans (h₂.2 q).symm
    have hPi_sub : P_chart i ⊆ richPoints L_i t := fun q hq ↦ by
      have hyY : pairChartEmb (ZMod p) i q ∈ Y := (Finset.mem_filter.mp hq).2
      have hrich_fin : t ≤ (ℒ'.filter fun ℓ' ↦ pairChartEmb (ZMod p) i q ∈ ℓ').card := by
        have h := hrich _ hyY
        rwa [show {ℓ' | ℓ' ∈ ℒ' ∧ pairChartEmb (ZMod p) i q ∈ ℓ'} =
          ((ℒ'.filter fun ℓ' ↦ pairChartEmb (ZMod p) i q ∈ ℓ') : Set _) by ext; simp,
          Set.ncard_coe_finset] at h
      rw [mem_richPoints_iff]
      refine hrich_fin.trans (Finset.card_le_card_of_forall_subsingleton' rel ?_ ?_)
      · intro ℓ' hℓ'
        rcases Finset.mem_filter.mp hℓ' with ⟨hℓ'ℒ, hyℓ'⟩
        obtain ⟨ℓ_aff, hrel⟩ := exists_affineLine_iff_mem_of_finrank_two i (hfin ℓ' hℓ'ℒ) hyℓ'
        exact ⟨ℓ_aff, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ℓ', hℓ'ℒ, hrel⟩, (hrel q).mpr hyℓ'⟩, hrel⟩
      · intro ℓ_aff _ ℓ₁ h₁ ℓ₂ h₂
        have h₁ℒ : ℓ₁ ∈ ℒ' := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁.1)).1
        have h₂ℒ : ℓ₂ ∈ ℒ' := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂.1)).1
        have htwo : ∃ q₁ q₂ : ZMod p × ZMod p, q₁ ≠ q₂ ∧ ℓ_aff.mem q₁ ∧ ℓ_aff.mem q₂ := by
          cases ℓ_aff with
          | vertical x₀ => exact ⟨(x₀, 0), (x₀, 1), fun e ↦ zero_ne_one (Prod.mk.inj e).2, rfl, rfl⟩
          | nonVertical m b =>
            exact ⟨(0, b), (1, m + b), fun e ↦ zero_ne_one (Prod.mk.inj e).1, by simp, by simp⟩
        obtain ⟨q₁, q₂, hne_q, hq₁, hq₂⟩ := htwo
        exact projSubspace_eq_of_finrank_two_of_mem_pair (hfin ℓ₁ h₁ℒ) (hfin ℓ₂ h₂ℒ)
          ((pairChartEmb_injective i).ne hne_q)
          ((h₁.2 q₁).mp hq₁) ((h₁.2 q₂).mp hq₂) ((h₂.2 q₁).mp hq₁) ((h₂.2 q₂).mp hq₂)
    have hLi_real : (L_i.card : ℝ) ≤ (ℒ'.card : ℝ) := Nat.cast_le.mpr hLi_card
    have htr_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hmono_rhs :
        (L_i.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) + (L_i.card : ℝ) / (t : ℝ) ≤
          (ℒ'.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) +
            (ℒ'.card : ℝ) / (t : ℝ) :=
      add_le_add
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hLi_real (by norm_num)) (by positivity))
        (div_le_div_of_nonneg_right hLi_real htr_pos.le)
    exact ((Nat.cast_le.mpr (Finset.card_le_card hPi_sub)).trans
      (h_aff L_i t (hLi_real.trans hcut) ht)).trans
      (mul_le_mul_of_nonneg_left hmono_rhs hC_aff_pos.le)
  calc (Y.card : ℝ)
      ≤ ∑ i : Fin 3, ((P_chart i).card : ℝ) := by exact_mod_cast hY_le_sum
    _ ≤ ∑ _i : Fin 3, C_aff * ((ℒ'.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) +
          (ℒ'.card : ℝ) / (t : ℝ)) := Finset.sum_le_sum fun i _ ↦ hchart_bound i
    _ = (3 * C_aff) * ((ℒ'.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) +
          (ℒ'.card : ℝ) / (t : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Stevens–de Zeeuw $t$-rich point bound inside a projective $2$-flat**: for every `C₀ ≥ 0`,
there exists `C > 0` such that for every prime `p`, `(ZMod p)`-module `V`, projective $2$-flat
`W : Projectivization.Subspace (ZMod p) V` (`finrank W.submodule = 3`), family `ℒ` of projective
lines contained in `W` (`finrank = 2`) with `|ℒ| ≤ C₀ * p^(15/13)`, finite point set `X ⊆ W`,
and integer `t ≥ 2` such that every `x ∈ X` lies on at least `t` lines of `ℒ`,
`|X| ≤ C * (|ℒ|^(11/4) / t^(15/4) + |ℒ| / t)`. -/
theorem exists_const_card_richProjPoints_in_twoFlat_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
        (W : Projectivization.Subspace (ZMod p) V)
        (ℒ : Finset (Projectivization.Subspace (ZMod p) V))
        (X : Finset (Projectivization (ZMod p) V)) (t : ℕ),
        Module.finrank (ZMod p) (Projectivization.Subspace.submodule W) = 3 →
        (∀ ℓ ∈ ℒ, ℓ ≤ W ∧
          Module.finrank (ZMod p) (Projectivization.Subspace.submodule ℓ) = 2) →
        (∀ x ∈ X, x ∈ W) →
        (ℒ.card : ℝ) ≤ C₀ * (p : ℝ) ^ (15 / 13 : ℝ) →
        2 ≤ t →
        (∀ x ∈ X, t ≤ {ℓ : Projectivization.Subspace (ZMod p) V | ℓ ∈ ℒ ∧ x ∈ ℓ}.ncard) →
        (X.card : ℝ) ≤
          C * ((ℒ.card : ℝ) ^ (11 / 4 : ℝ) / (t : ℝ) ^ (15 / 4 : ℝ) +
            (ℒ.card : ℝ) / (t : ℝ)) := by
  obtain ⟨C_aff, hC_aff_pos, h_aff⟩ :=
    exists_const_card_richPoints_le_stevensDeZeeuw_of_le_mul hC₀
  refine ⟨3 * C_aff, by positivity, fun p _ {V} _ _ W ℒ X t hW hℒ hX hcut ht hrich ↦ ?_⟩
  classical
  have : Module.Finite (ZMod p) W.submodule :=
    Module.finite_of_finrank_pos (by rw [hW]; norm_num)
  let e : W.submodule ≃ₗ[ZMod p] (Fin 3 → ZMod p) :=
    LinearEquiv.ofFinrankEq W.submodule (Fin 3 → ZMod p) (by rw [hW, Module.finrank_fin_fun])
  let φ : (Fin 3 → ZMod p) →ₗ[ZMod p] V := W.submodule.subtype.comp e.symm.toLinearMap
  have hφ_inj : Function.Injective φ := Subtype.val_injective.comp e.symm.injective
  have hφ_range : LinearMap.range φ = W.submodule := by
    ext v; simp only [LinearMap.mem_range, φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.coe_subtype]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e.symm u).2, fun hv ↦ ⟨e ⟨v, hv⟩, by simp⟩⟩
  let pullSub (ℓ : Projectivization.Subspace (ZMod p) V) :
      Projectivization.Subspace (ZMod p) (Fin 3 → ZMod p) :=
    (ℓ.submodule.comap φ).projectivization
  have hmem_pullSub :
      ∀ (y : ℙ (ZMod p) (Fin 3 → ZMod p)) (ℓ : Projectivization.Subspace (ZMod p) V),
        y ∈ pullSub ℓ ↔ Projectivization.map φ hφ_inj y ∈ ℓ := fun y ℓ ↦ by
    dsimp only [pullSub]
    rw [Submodule.mem_projectivization_iff_submodule_le, ← Submodule.map_le_iff_le_comap,
      ← Projectivization.submodule_map φ hφ_inj y,
      ← Submodule.mem_projectivization_iff_submodule_le,
      Projectivization.Subspace.submodule.symm_apply_apply]
  have hmap_comap_eq :
      ∀ {ℓ : Projectivization.Subspace (ZMod p) V}, ℓ ≤ W →
        (ℓ.submodule.comap φ).map φ = ℓ.submodule := fun {ℓ} hle ↦ by
    rw [Submodule.map_comap_eq,
      inf_of_le_right (hφ_range.symm ▸ Projectivization.Subspace.submodule.monotone hle)]
  have hpull_injOn : Set.InjOn pullSub (ℒ : Set _) := fun ℓ₁ h₁ ℓ₂ h₂ heq ↦ by
    have hsub : ℓ₁.submodule.comap φ = ℓ₂.submodule.comap φ := by
      simpa [pullSub] using congrArg Projectivization.Subspace.submodule heq
    have hm := congrArg (Submodule.map φ) hsub
    rw [hmap_comap_eq (hℒ ℓ₁ h₁).1, hmap_comap_eq (hℒ ℓ₂ h₂).1] at hm
    exact Projectivization.Subspace.submodule.injective hm
  have hpull_finrank : ∀ ℓ ∈ ℒ, Module.finrank (ZMod p) (pullSub ℓ).submodule = 2 := fun ℓ hℓ ↦ by
    dsimp only [pullSub]; rw [Projectivization.Subspace.submodule.apply_symm_apply]
    exact ((Submodule.equivMapOfInjective φ hφ_inj (ℓ.submodule.comap φ)).trans
      (LinearEquiv.ofEq _ _ (hmap_comap_eq (hℒ ℓ hℓ).1))).finrank_eq.trans (hℒ ℓ hℓ).2
  let _ : Fintype (ℙ (ZMod p) (Fin 3 → ZMod p)) :=
    Fintype.ofFinite (ℙ (ZMod p) (Fin 3 → ZMod p))
  let Y : Finset (ℙ (ZMod p) (Fin 3 → ZMod p)) :=
    Finset.univ.filter fun y ↦ Projectivization.map φ hφ_inj y ∈ X
  have hY_card : Y.card = X.card := by
    have himg : Y.image (Projectivization.map φ hφ_inj) = X := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Y]
      refine ⟨fun ⟨_, hyX, hyx⟩ ↦ hyx ▸ hyX, fun hxX ↦ ?_⟩
      have hxW : x.rep ∈ LinearMap.range φ := by
        rw [hφ_range, Projectivization.Subspace.mem_submodule_iff W x.rep_ne_zero, x.mk_rep]
        exact hX x hxX
      obtain ⟨u, hu⟩ := hxW
      have hu_ne : u ≠ 0 := fun h0 ↦ x.rep_ne_zero (by rw [← hu, h0, map_zero])
      have hmk_eq : Projectivization.map φ hφ_inj (Projectivization.mk (ZMod p) u hu_ne) = x := by
        rw [Projectivization.map_mk]
        exact ((Projectivization.mk_eq_mk_iff' (ZMod p) (φ u) x.rep _ x.rep_ne_zero).mpr
          ⟨1, by simp [hu]⟩).trans x.mk_rep
      exact ⟨Projectivization.mk (ZMod p) u hu_ne, hmk_eq.symm ▸ hxX, hmk_eq⟩
    rw [← himg, Finset.card_image_of_injective _ (Projectivization.map_injective φ hφ_inj)]
  let ℒ' := ℒ.image pullSub
  have hℒ'_card : ℒ'.card = ℒ.card := Finset.card_image_of_injOn hpull_injOn
  have hℒ'_fin : ∀ ℓ' ∈ ℒ', Module.finrank (ZMod p) ℓ'.submodule = 2 := fun ℓ' hℓ' ↦ by
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hℓ'
    exact hpull_finrank ℓ hℓ
  have hY_rich : ∀ y ∈ Y, t ≤ {ℓ' | ℓ' ∈ ℒ' ∧ y ∈ ℓ'}.ncard := fun y hy ↦ by
    have hncard := hrich _ (Finset.mem_filter.mp hy).2
    rw [show {ℓ | ℓ ∈ ℒ ∧ Projectivization.map φ hφ_inj y ∈ ℓ} =
      ((ℒ.filter fun ℓ ↦ Projectivization.map φ hφ_inj y ∈ ℓ) : Set _) by ext; simp,
      Set.ncard_coe_finset] at hncard
    rw [show {ℓ' | ℓ' ∈ ℒ' ∧ y ∈ ℓ'} = ((ℒ'.filter fun ℓ' ↦ y ∈ ℓ') : Set _) by ext; simp,
      Set.ncard_coe_finset, show (ℒ'.filter fun ℓ' ↦ y ∈ ℓ') =
        (ℒ.filter fun ℓ ↦ Projectivization.map φ hφ_inj y ∈ ℓ).image pullSub by
        ext ℓ'; simp only [ℒ', Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨⟨ℓ, hℓ, h1⟩, hyℓ⟩ ↦ ⟨ℓ, ⟨hℓ, (hmem_pullSub y ℓ).mp (h1 ▸ hyℓ)⟩, h1⟩,
          fun ⟨ℓ, ⟨hℓ, hxℓ⟩, h1⟩ ↦ ⟨⟨ℓ, hℓ, h1⟩, h1 ▸ (hmem_pullSub y ℓ).mpr hxℓ⟩⟩,
      Finset.card_image_of_injOn
        (hpull_injOn.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    exact hncard
  rw [← hY_card, ← hℒ'_card]
  exact card_richProjPoints_fin3_le hC_aff_pos (h_aff p) ℒ' Y t hℒ'_fin
    (by rwa [hℒ'_card]) ht hY_rich

/-- Concrete prime-field witness on `ZMod 3` certifying joint non-vacuity of the cutoff hypotheses
`|L| ≤ p^(15/13)` and `|P| ≤ p^(15/13)` with positive $t$-rich point and incidence counts. -/
theorem witness_zmod3_richPoints :
    let P : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 0), (0, 1)}
    let L : Finset (AffineLine (ZMod 3)) :=
      {.nonVertical 0 0, .nonVertical 1 0, .vertical 0}
    Nat.Prime 3 ∧
      (L.card : ℝ) ≤ (3 : ℝ) ^ (15 / 13 : ℝ) ∧
      (P.card : ℝ) ≤ (3 : ℝ) ^ (15 / 13 : ℝ) ∧
      (richPoints L 3).card = 1 ∧
      (richPoints L 2).card = 1 ∧
      pointLineIncidences P L = 5 := by
  intro P L
  have hL : L.card = 3 := by decide
  have hP : P.card = 3 := by decide
  have h3le : (3 : ℝ) ≤ (3 : ℝ) ^ (15 / 13 : ℝ) := by
    calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
      _ ≤ (3 : ℝ) ^ (15 / 13 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine ⟨by decide, ?_, ?_, by decide, by decide, by decide⟩
  · rw [hL]; exact_mod_cast h3le
  · rw [hP]; exact_mod_cast h3le

end ProjectiveTwoFlat

end Papers.arxiv_2211_09465
