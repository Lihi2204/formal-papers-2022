module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
"Skew Dyck paths with catastrophes", arXiv:2201.02518 (v1),
https://arxiv.org/abs/2201.02518. Original paper copyright (c) 2022 Helmut Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_02518.SkewLayer
public import Papers.arxiv_2201_02518.SkewPath
public import Papers.arxiv_2201_02518.SkewRadical

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Generating Functions and Kernel Method for Skew Dyck Paths with Catastrophes

This module connects the combinatorial three-layer automaton walks in `SkewLayer`, the geometric
and decorated skew Dyck walks in `SkewPath`, and the formal radical and kernel roots in
`SkewRadical`, proving the generating-function recursions, bivariate functional equations, kernel
cancellation, and level-by-level closed forms `f_j`, `g_j`, `h_j` from Section 3 of Helmut
Prodinger, *Skew Dyck paths with catastrophes* (`arXiv:2201.02518v1`).

## Main declarations

- `Papers.arxiv_2201_02518.skewCatastropheFreeEquivDecorated`,
  `Papers.arxiv_2201_02518.skewGenLayerWalkEmptyEquivGeo`,
  `Papers.arxiv_2201_02518.skewGenExcursionCount_empty_eq`: canonical height-preserving
  bijections identifying catastrophe-free skew walks (`C = ∅`) with geometric and decorated skew
  Dyck paths.
- `Papers.arxiv_2201_02518.skewFSeries`, `Papers.arxiv_2201_02518.skewGSeries`,
  `Papers.arxiv_2201_02518.skewHSeries`, `Papers.arxiv_2201_02518.skewExcursionSeries`,
  `Papers.arxiv_2201_02518.skewOpenSeries`: univariate generating series `f_j(z)`, `g_j(z)`,
  `h_j(z)`, return-to-zero excursions, and open-ended walks in `ℚ⟦X⟧`.
- `Papers.arxiv_2201_02518.skewFSeries_zero_eq`,
  `Papers.arxiv_2201_02518.skewFSeries_succ_eq`, `Papers.arxiv_2201_02518.skewGSeries_eq`,
  `Papers.arxiv_2201_02518.skewHSeries_eq`: formal generating-function recursions.
- `Papers.arxiv_2201_02518.skewBivariateF`, `Papers.arxiv_2201_02518.skewBivariateG`,
  `Papers.arxiv_2201_02518.skewBivariateH`, `Papers.arxiv_2201_02518.skewBivariateF_eq`,
  `Papers.arxiv_2201_02518.skewBivariateF_ne_printed_line512`,
  `Papers.arxiv_2201_02518.skewBivariateG_eq`, `Papers.arxiv_2201_02518.skewBivariateH_eq`,
  `Papers.arxiv_2201_02518.skewBivariateF_kernel_eq`: bivariate functional equations,
  elimination of `G` and `H`, and counterexample to the missing `z` factor on `f_0` in the
  source display.
- `Papers.arxiv_2201_02518.skewGSeries_zero_relation`,
  `Papers.arxiv_2201_02518.skewBivariateF_reduced_eq`,
  `Papers.arxiv_2201_02518.skewFSeries_one_eq`, `Papers.arxiv_2201_02518.skewFSeries_eq`,
  `Papers.arxiv_2201_02518.skewGSeries_eq_closed`,
  `Papers.arxiv_2201_02518.skewHSeries_eq_closed`: kernel cancellation and closed-form
  expressions for `f_j`, `g_j`, `h_j` in `ℚ⟦X⟧` in terms of `f_0`, `r_1⁻¹`, and `r_2`.

## Source correspondence

Source file: `main.tex` (`arXiv:2201.02518v1`):

- Section 3, catastrophe-free specialization (lines 489–491):
  `skewCatastropheFreeEquivDecorated`, `skewGenLayerWalkEmptyEquivGeo`,
  `skewGenExcursionCount_empty_eq`, `skewGenExcursionCount_empty_six`,
  `map_skewGenExcursionCount_empty_even_range`.
- Section 3, layer generating functions and recursions (lines 496–501): `skewFSeries`,
  `skewGSeries`, `skewHSeries`, `skewExcursionSeries`, `skewOpenSeries`,
  `skewFSeries_zero_eq`, `skewFSeries_succ_eq`, `skewGSeries_eq`, `skewHSeries_eq`.
- Section 3, bivariate equations and elimination (lines 503–544): `skewBivariateF`,
  `skewBivariateG`, `skewBivariateH`, `skewBivariateF_eq`, `skewBivariateG_eq`,
  `skewBivariateH_eq`, `C_X_mul_skewBivariateG_eq`, `skewBivariateH_eq_sub`,
  `skewBivariateF_eliminated_eq`, `skewBivariateF_kernel_eq`.
- Section 3, kernel cancellation and level formulas (lines 549–584) and Theorem 1 (lines
  623–625): `skewGSeries_zero_relation`, `skewBivariateF_reduced_eq`, `skewFSeries_one_eq`,
  `skewBivariateF_eq_mul_inv`, `skewFSeries_eq`, `skewGSeries_eq_closed`,
  `skewHSeries_eq_closed`.

## Formalization Notes

* In Section 3 (`main.tex`, line 512 of `arXiv:2201.02518v1`), the displayed bivariate equation
  prints $F(u) = f_0 + u z F(u) + z G(u)$ instead of $F(u) = z f_0 + u z F(u) + z G(u)$
  (`skewBivariateF_ne_printed_line512`), whereas the preceding sum on line 508 and the eliminated
  formula for $G$ on line 528 use the true constant term $z f_0$ (`skewBivariateF_eq`).
-/

public section

namespace Papers.arxiv_2201_02518

noncomputable section

open Finset
open PowerSeries (X coeff constantCoeff)
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Catastrophe-Free Skew Walks and Geometric Skew Dyck Paths -/

private def decoratedToCatStep : SkewDecoratedStep → SkewCatastropheStep
  | .up => .up
  | .downBlack => .downBlack
  | .downRed => .downRed

private theorem decoratedToCatStep_ne_catastrophe (s : SkewDecoratedStep) :
    decoratedToCatStep s ≠ .catastrophe := by
  cases s <;> decide

private theorem nextHeight?_decoratedToCatStep (y : ℕ) (s : SkewDecoratedStep) :
    (decoratedToCatStep s).nextHeight? y = s.nextHeight? y := by
  cases s <;> cases y <;> simp [decoratedToCatStep]

private theorem allowedAdj_decoratedToCatStep_iff (s₁ s₂ : SkewDecoratedStep) :
    SkewCatastropheStep.AllowedAdj (decoratedToCatStep s₁) (decoratedToCatStep s₂) ↔
      SkewDecoratedStep.AllowedAdj s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp [decoratedToCatStep]

private def catStepToDecorated : ∀ s : SkewCatastropheStep, s ≠ .catastrophe → SkewDecoratedStep
  | .up, _ => .up
  | .downBlack, _ => .downBlack
  | .downRed, _ => .downRed
  | .catastrophe, h => False.elim (h rfl)

private theorem decoratedToCatStep_catStepToDecorated {s : SkewCatastropheStep}
    (hs : s ≠ .catastrophe) :
    decoratedToCatStep (catStepToDecorated s hs) = s := by
  cases s <;> first | rfl | exact absurd rfl hs

private theorem catStepToDecorated_decoratedToCatStep (s : SkewDecoratedStep) :
    catStepToDecorated (decoratedToCatStep s) (decoratedToCatStep_ne_catastrophe s) = s := by
  cases s <;> rfl

private theorem nextHeight?_catStepToDecorated (y : ℕ) {s : SkewCatastropheStep}
    (hs : s ≠ .catastrophe) :
    (catStepToDecorated s hs).nextHeight? y = s.nextHeight? y := by
  cases s with
  | catastrophe => exact absurd rfl hs
  | up | downBlack | downRed => cases y <;> simp [catStepToDecorated]

private theorem allowedAdj_catStepToDecorated {s₁ s₂ : SkewCatastropheStep}
    (h₁ : s₁ ≠ .catastrophe) (h₂ : s₂ ≠ .catastrophe)
    (hadj : SkewCatastropheStep.AllowedAdj s₁ s₂) :
    SkewDecoratedStep.AllowedAdj (catStepToDecorated s₁ h₁) (catStepToDecorated s₂ h₂) := by
  cases s₁ <;> cases s₂ <;>
    first | exact absurd rfl h₁ | exact absurd rfl h₂ | simp_all [catStepToDecorated]

/-- Canonical height-preserving bijection between catastrophe-free decorated skew Dyck walks
with catastrophes (`SkewCatastropheWalk n` satisfying `IsCatastropheFree`) and decorated skew
Dyck walks (`SkewDecoratedWalk n`). -/
def skewCatastropheFreeEquivDecorated (n : ℕ) :
    { w : SkewCatastropheWalk n // w.IsCatastropheFree } ≃ SkewDecoratedWalk n where
  toFun w :=
    { steps := fun k ↦
        catStepToDecorated (w.1.steps k) ((SkewCatastropheWalk.isCatastropheFree_iff _).mp w.2 k)
      height := w.1.height
      height_zero := w.1.height_zero
      step_valid := fun k ↦ by
        rw [nextHeight?_catStepToDecorated]
        exact w.1.step_valid k
      adj_valid := fun k hk ↦ allowedAdj_catStepToDecorated
        ((SkewCatastropheWalk.isCatastropheFree_iff _).mp w.2 k)
        ((SkewCatastropheWalk.isCatastropheFree_iff _).mp w.2 ⟨k.val + 1, hk⟩)
        (w.1.adj_valid k hk) }
  invFun d :=
    ⟨{ steps := fun k ↦ decoratedToCatStep (d.steps k)
       height := d.height
       height_zero := d.height_zero
       step_valid := fun k ↦ by
         rw [nextHeight?_decoratedToCatStep]
         exact d.step_valid k
       adj_valid := fun k hk ↦
         (allowedAdj_decoratedToCatStep_iff _ _).mpr (d.adj_valid k hk) },
      (SkewCatastropheWalk.isCatastropheFree_iff _).mpr fun k ↦
        decoratedToCatStep_ne_catastrophe (d.steps k)⟩
  left_inv w := by
    apply Subtype.ext; ext k
    exact decoratedToCatStep_catStepToDecorated
      ((SkewCatastropheWalk.isCatastropheFree_iff _).mp w.2 k)
  right_inv d := by
    ext k
    exact catStepToDecorated_decoratedToCatStep (d.steps k)

@[simp, grind =]
theorem skewCatastropheFreeEquivDecorated_height {n : ℕ}
    (w : { w : SkewCatastropheWalk n // w.IsCatastropheFree }) (j : Fin (n + 1)) :
    (skewCatastropheFreeEquivDecorated n w).height j = w.1.height j := by rfl

@[simp, grind =]
theorem skewCatastropheFreeEquivDecorated_endHeight {n : ℕ}
    (w : { w : SkewCatastropheWalk n // w.IsCatastropheFree }) :
    (skewCatastropheFreeEquivDecorated n w).endHeight = w.1.endHeight := by
  rw [SkewDecoratedWalk.endHeight_def, SkewCatastropheWalk.endHeight_def,
    skewCatastropheFreeEquivDecorated_height]

@[simp, grind =]
theorem skewCatastropheFreeEquivDecorated_symm_endHeight {n : ℕ} (d : SkewDecoratedWalk n) :
    ((skewCatastropheFreeEquivDecorated n).symm d).1.endHeight = d.endHeight := by
  rw [SkewCatastropheWalk.endHeight_def, SkewDecoratedWalk.endHeight_def]; rfl

/-- Canonical height-preserving bijection between generalized three-layer automaton walks with
empty catastrophe set (`C = ∅`) and geometric self-avoiding skew Dyck walks `SkewGeoWalk n`. -/
def skewGenLayerWalkEmptyEquivGeo (n : ℕ) : SkewGenLayerWalk ∅ n ≃ SkewGeoWalk n :=
  (skewGenLayerWalkEmptyEquivCatastropheFree n).trans
    ((skewCatastropheFreeEquivDecorated n).trans (skewGeoWalkEquivDecorated n).symm)

@[simp, grind =]
theorem skewGenLayerWalkEmptyEquivGeo_endHeight {n : ℕ} (w : SkewGenLayerWalk ∅ n) :
    (skewGenLayerWalkEmptyEquivGeo n w).endHeight = w.endHeight := by
  rw [skewGenLayerWalkEmptyEquivGeo, Equiv.trans_apply, Equiv.trans_apply,
    endHeight_skewGeoWalkEquivDecorated_symm, skewCatastropheFreeEquivDecorated_endHeight,
    SkewCatastropheWalk.endHeight_def, skewGenLayerWalkEmptyEquivCatastropheFree_height,
    SkewGenLayerWalk.endHeight_def, SkewGenLayerWalk.endState_def]

/-- Generalized excursions with `C = ∅` equal the number of geometric skew Dyck excursions. -/
theorem skewGenExcursionCount_empty_eq (n : ℕ) :
    skewGenExcursionCount ∅ n = Fintype.card (SkewGeoExcursion n) := by
  rw [skewGenExcursionCount_def]
  refine Fintype.card_congr ?_
  exact Equiv.subtypeEquiv (skewGenLayerWalkEmptyEquivGeo n) fun w ↦ by
    rw [skewGenLayerWalkEmptyEquivGeo_endHeight]

/-- With `C = ∅`, there are `10` skew Dyck excursions of length `6` (matching Figure 3). -/
theorem skewGenExcursionCount_empty_six : skewGenExcursionCount ∅ 6 = 10 := by
  rw [skewGenExcursionCount_empty_eq, card_skewGeoExcursion_six]

/-- With `C = ∅`, the even-length excursion counts for `0 ≤ k ≤ 4` are `[1, 1, 3, 10, 36]`. -/
theorem map_skewGenExcursionCount_empty_even_range :
    (List.range 5).map (fun k ↦ skewGenExcursionCount ∅ (2 * k)) = [1, 1, 3, 10, 36] := by
  rw [List.map_congr_left fun k _ ↦ skewGenExcursionCount_empty_eq (2 * k),
    map_card_skewGeoExcursion_even_range]

/-! ### 2. Univariate Generating Series and Layer Recursions -/

/-- Generating series $f_j(z) = \sum_{n \ge 0} \mathrm{skewFCount}(n, j) z^n$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
def skewFSeries (j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewFCount n j : ℚ)

/-- Unfolding identity for `skewFSeries`. -/
theorem skewFSeries_def (j : ℕ) :
    skewFSeries j = PowerSeries.mk fun n ↦ (skewFCount n j : ℚ) := by rfl

@[simp, grind =]
theorem coeff_skewFSeries (n j : ℕ) : coeff n (skewFSeries j) = (skewFCount n j : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_skewFSeries (j : ℕ) :
    constantCoeff (skewFSeries j) = if j = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewFSeries, skewFCount_zero]
  split_ifs <;> simp

/-- Generating series $g_j(z) = \sum_{n \ge 0} \mathrm{skewGCount}(n, j) z^n$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
def skewGSeries (j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewGCount n j : ℚ)

/-- Unfolding identity for `skewGSeries`. -/
theorem skewGSeries_def (j : ℕ) :
    skewGSeries j = PowerSeries.mk fun n ↦ (skewGCount n j : ℚ) := by rfl

@[simp, grind =]
theorem coeff_skewGSeries (n j : ℕ) : coeff n (skewGSeries j) = (skewGCount n j : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_skewGSeries (j : ℕ) : constantCoeff (skewGSeries j) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewGSeries, skewGCount_zero,
    Nat.cast_zero]

/-- Generating series $h_j(z) = \sum_{n \ge 0} \mathrm{skewHCount}(n, j) z^n$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
def skewHSeries (j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewHCount n j : ℚ)

/-- Unfolding identity for `skewHSeries`. -/
theorem skewHSeries_def (j : ℕ) :
    skewHSeries j = PowerSeries.mk fun n ↦ (skewHCount n j : ℚ) := by rfl

@[simp, grind =]
theorem coeff_skewHSeries (n j : ℕ) : coeff n (skewHSeries j) = (skewHCount n j : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_skewHSeries (j : ℕ) : constantCoeff (skewHSeries j) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewHSeries, skewHCount_zero,
    Nat.cast_zero]

/-- Generating series $\sum_{n \ge 0} \mathrm{skewExcursionCount}(n) z^n$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
def skewExcursionSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewExcursionCount n : ℚ)

/-- Unfolding identity for `skewExcursionSeries`. -/
theorem skewExcursionSeries_def :
    skewExcursionSeries = PowerSeries.mk fun n ↦ (skewExcursionCount n : ℚ) := by rfl

@[simp, grind =]
theorem coeff_skewExcursionSeries (n : ℕ) :
    coeff n skewExcursionSeries = (skewExcursionCount n : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_skewExcursionSeries : constantCoeff skewExcursionSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewExcursionSeries,
    skewExcursionCount_eq]
  simp

/-- Partition identity $f_0(z) + g_0(z) + h_0(z)$ for the excursion generating series. -/
theorem skewExcursionSeries_eq :
    skewExcursionSeries = skewFSeries 0 + skewGSeries 0 + skewHSeries 0 := by
  ext n
  simp [skewExcursionCount_eq]

/-- Generating series $\sum_{n \ge 0} \mathrm{skewOpenCount}(n) z^n$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
def skewOpenSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewOpenCount n : ℚ)

/-- Unfolding identity for `skewOpenSeries`. -/
theorem skewOpenSeries_def :
    skewOpenSeries = PowerSeries.mk fun n ↦ (skewOpenCount n : ℚ) := by rfl

@[simp, grind =]
theorem coeff_skewOpenSeries (n : ℕ) : coeff n skewOpenSeries = (skewOpenCount n : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_skewOpenSeries : constantCoeff skewOpenSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewOpenSeries, skewOpenCount_eq_sum]
  simp

section SummabilityHelpers

private theorem summable_mk_of_eq_zero_of_lt (c : ℕ → ℕ → ℕ)
    (hc : ∀ n j : ℕ, n < j → c n j = 0) :
    Summable (fun j : ℕ ↦ PowerSeries.mk fun n ↦ (c n j : ℚ)) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro n
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  simp [hc n j (Nat.lt_of_succ_le hj)]

private theorem coeff_tsum_mk_of_eq_zero_of_lt (c : ℕ → ℕ → ℕ)
    (hc : ∀ n j : ℕ, n < j → c n j = 0) (n : ℕ) :
    coeff n (∑' j : ℕ, PowerSeries.mk fun m ↦ (c m j : ℚ)) =
      ∑ j ∈ Finset.range (n + 1), (c n j : ℚ) := by
  have hsum := (summable_mk_of_eq_zero_of_lt c hc).hasSum
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hsum
  have hn : HasSum (fun j : ℕ ↦ coeff n (PowerSeries.mk fun m ↦ (c m j : ℚ)))
      (∑ j ∈ Finset.range (n + 1), (c n j : ℚ)) := by
    have hsum_fin : HasSum (fun j : ℕ ↦ (c n j : ℚ))
        (∑ j ∈ Finset.range (n + 1), (c n j : ℚ)) := by
      refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      rw [hc n j (Nat.lt_of_succ_le hj), Nat.cast_zero]
    simpa only [PowerSeries.coeff_mk] using hsum_fin
  exact (hsum n).unique hn

private theorem coeff_tsum_add_two_mk_of_eq_zero_of_lt (c : ℕ → ℕ → ℕ)
    (hc : ∀ n j : ℕ, n < j → c n j = 0) (n : ℕ) :
    coeff n (∑' i : ℕ, PowerSeries.mk fun m ↦ (c m (i + 2) : ℚ)) =
      ∑ i ∈ Finset.Icc 2 (n + 1), (c n i : ℚ) := by
  have hs : Summable (fun i : ℕ ↦ PowerSeries.mk fun m ↦ (c m (i + 2) : ℚ)) :=
    (summable_nat_add_iff 2).mpr (summable_mk_of_eq_zero_of_lt c hc)
  have hsum := hs.hasSum
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hsum
  have hn : HasSum (fun i : ℕ ↦ (c n (i + 2) : ℚ))
      (∑ i ∈ Finset.range n, (c n (i + 2) : ℚ)) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [hc n (i + 2) (by omega), Nat.cast_zero]
  have hn' : HasSum (fun i : ℕ ↦ coeff n (PowerSeries.mk fun m ↦ (c m (i + 2) : ℚ)))
      (∑ i ∈ Finset.range n, (c n (i + 2) : ℚ)) := by
    simpa only [PowerSeries.coeff_mk] using hn
  rw [(hsum n).unique hn']
  have heq : Finset.Icc 2 (n + 1) = (Finset.range n).map ⟨(· + 2), add_left_injective 2⟩ := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    exact ⟨fun h ↦ ⟨i - 2, by omega, by dsimp; omega⟩, fun ⟨k, hk, hi⟩ ↦ by dsimp at hi; omega⟩
  rw [heq, Finset.sum_map]; rfl

end SummabilityHelpers

/-- The family `j ↦ f_j(z)` is summable in `ℚ⟦X⟧`. -/
theorem summable_skewFSeries : Summable skewFSeries :=
  summable_mk_of_eq_zero_of_lt skewFCount fun _ _ h ↦ skewFCount_eq_zero_of_lt h

/-- The family `j ↦ g_j(z)` is summable in `ℚ⟦X⟧`. -/
theorem summable_skewGSeries : Summable skewGSeries :=
  summable_mk_of_eq_zero_of_lt skewGCount fun _ _ h ↦ skewGCount_eq_zero_of_lt h

/-- The family `j ↦ h_j(z)` is summable in `ℚ⟦X⟧`. -/
theorem summable_skewHSeries : Summable skewHSeries :=
  summable_mk_of_eq_zero_of_lt skewHCount fun _ _ h ↦ skewHCount_eq_zero_of_lt h

/-- The shifted family `i ↦ f_{i + 2}(z)` is summable in `ℚ⟦X⟧`. -/
theorem summable_skewFSeries_add_two : Summable (fun i : ℕ ↦ skewFSeries (i + 2)) :=
  (summable_nat_add_iff 2).mpr summable_skewFSeries

/-- The shifted family `i ↦ g_{i + 2}(z)` is summable in `ℚ⟦X⟧`. -/
theorem summable_skewGSeries_add_two : Summable (fun i : ℕ ↦ skewGSeries (i + 2)) :=
  (summable_nat_add_iff 2).mpr summable_skewGSeries

/-- The shifted family `i ↦ h_{i + 2}(z)` is summable in `ℚ⟦X⟧`. -/
theorem summable_skewHSeries_add_two : Summable (fun i : ℕ ↦ skewHSeries (i + 2)) :=
  (summable_nat_add_iff 2).mpr summable_skewHSeries

/-- Open-ended generating series expressed as the infinite sum over all heights and layers:
$\sum_{j \ge 0} f_j + \sum_{j \ge 0} g_j + \sum_{j \ge 0} h_j$. -/
theorem skewOpenSeries_eq_tsum :
    skewOpenSeries =
      (∑' j : ℕ, skewFSeries j) + (∑' j : ℕ, skewGSeries j) + (∑' j : ℕ, skewHSeries j) := by
  ext n
  simp only [map_add, coeff_skewOpenSeries, skewOpenCount_eq_sum, skewFSeries_def,
    skewGSeries_def, skewHSeries_def]
  rw [coeff_tsum_mk_of_eq_zero_of_lt skewFCount (fun _ _ h ↦ skewFCount_eq_zero_of_lt h) n]
  rw [coeff_tsum_mk_of_eq_zero_of_lt skewGCount (fun _ _ h ↦ skewGCount_eq_zero_of_lt h) n]
  rw [coeff_tsum_mk_of_eq_zero_of_lt skewHCount (fun _ _ h ↦ skewHCount_eq_zero_of_lt h) n]
  simp only [Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib]

/-- Formal generating-function recursion at level `0`:
$f_0 = 1 + z \sum_{i \ge 2} f_i + z \sum_{i \ge 2} g_i + z \sum_{i \ge 2} h_i$. -/
theorem skewFSeries_zero_eq :
    skewFSeries 0 =
      1 + X * (∑' i : ℕ, skewFSeries (i + 2)) + X * (∑' i : ℕ, skewGSeries (i + 2)) +
        X * (∑' i : ℕ, skewHSeries (i + 2)) := by
  ext (_ | n)
  · simp
  · simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
      PowerSeries.coeff_succ_X_mul, coeff_skewFSeries, skewFCount_succ_zero]
    simp only [skewFSeries_def, skewGSeries_def, skewHSeries_def]
    rw [coeff_tsum_add_two_mk_of_eq_zero_of_lt skewFCount
      (fun _ _ h ↦ skewFCount_eq_zero_of_lt h) n]
    rw [coeff_tsum_add_two_mk_of_eq_zero_of_lt skewGCount
      (fun _ _ h ↦ skewGCount_eq_zero_of_lt h) n]
    rw [coeff_tsum_add_two_mk_of_eq_zero_of_lt skewHCount
      (fun _ _ h ↦ skewHCount_eq_zero_of_lt h) n]
    simp only [Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib]

/-- Formal generating-function recursion at `(.upLayer, i + 1)`:
$f_{i + 1} = z f_i + z g_i$. -/
theorem skewFSeries_succ_eq (i : ℕ) :
    skewFSeries (i + 1) = X * skewFSeries i + X * skewGSeries i := by
  ext (_ | n)
  · simp
  · simp [PowerSeries.coeff_succ_X_mul, skewFCount_succ_succ]

/-- Formal generating-function recursion at `(.downBlackLayer, i)`:
$g_i = z f_{i + 1} + z g_{i + 1} + z h_{i + 1}$. -/
theorem skewGSeries_eq (i : ℕ) :
    skewGSeries i =
      X * skewFSeries (i + 1) + X * skewGSeries (i + 1) + X * skewHSeries (i + 1) := by
  ext (_ | n)
  · simp
  · simp [PowerSeries.coeff_succ_X_mul, skewGCount_succ]

/-- Formal generating-function recursion at `(.downRedLayer, i)`:
$h_i = z h_{i + 1} + z g_{i + 1}$. -/
theorem skewHSeries_eq (i : ℕ) :
    skewHSeries i = X * skewHSeries (i + 1) + X * skewGSeries (i + 1) := by
  ext (_ | n)
  · simp
  · simp [PowerSeries.coeff_succ_X_mul, skewHCount_succ]

/-! ### 3. Bivariate Generating Functions, Elimination, and Kernel Cancellation -/

/-- Bivariate generating series $F(u) = \sum_{i \ge 1} u^{i - 1} f_i(z)$ in `(ℚ⟦X⟧)⟦X⟧`. -/
def skewBivariateF : (ℚ⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun i ↦ skewFSeries (i + 1)

/-- Unfolding identity for `skewBivariateF`. -/
theorem skewBivariateF_def : skewBivariateF = PowerSeries.mk fun i ↦ skewFSeries (i + 1) := by rfl

@[simp, grind =]
theorem coeff_skewBivariateF (i : ℕ) :
    PowerSeries.coeff i skewBivariateF = skewFSeries (i + 1) :=
  PowerSeries.coeff_mk i _

@[simp, grind =]
theorem constantCoeff_skewBivariateF :
    PowerSeries.constantCoeff skewBivariateF = skewFSeries 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewBivariateF]

/-- Bivariate generating series $G(u) = \sum_{i \ge 0} u^i g_i(z)$ in `(ℚ⟦X⟧)⟦X⟧`. -/
def skewBivariateG : (ℚ⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun i ↦ skewGSeries i

/-- Unfolding identity for `skewBivariateG`. -/
theorem skewBivariateG_def : skewBivariateG = PowerSeries.mk fun i ↦ skewGSeries i := by rfl

@[simp, grind =]
theorem coeff_skewBivariateG (i : ℕ) : PowerSeries.coeff i skewBivariateG = skewGSeries i :=
  PowerSeries.coeff_mk i _

@[simp, grind =]
theorem constantCoeff_skewBivariateG :
    PowerSeries.constantCoeff skewBivariateG = skewGSeries 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewBivariateG]

/-- Bivariate generating series $H(u) = \sum_{i \ge 0} u^i h_i(z)$ in `(ℚ⟦X⟧)⟦X⟧`. -/
def skewBivariateH : (ℚ⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun i ↦ skewHSeries i

/-- Unfolding identity for `skewBivariateH`. -/
theorem skewBivariateH_def : skewBivariateH = PowerSeries.mk fun i ↦ skewHSeries i := by rfl

@[simp, grind =]
theorem coeff_skewBivariateH (i : ℕ) : PowerSeries.coeff i skewBivariateH = skewHSeries i :=
  PowerSeries.coeff_mk i _

@[simp, grind =]
theorem constantCoeff_skewBivariateH :
    PowerSeries.constantCoeff skewBivariateH = skewHSeries 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewBivariateH]

/-- Repaired bivariate functional equation for $F(u)$:
$F(u) = z f_0 + u z F(u) + z G(u)$ in `(ℚ⟦X⟧)⟦X⟧`. -/
theorem skewBivariateF_eq :
    skewBivariateF =
      PowerSeries.C (X * skewFSeries 0) +
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X * skewBivariateF +
        PowerSeries.C (X : ℚ⟦X⟧) * skewBivariateG := by
  refine PowerSeries.ext fun i ↦ ?_
  cases i with
  | zero =>
    simp only [map_add, PowerSeries.coeff_C, ↓reduceIte, PowerSeries.coeff_C_mul, mul_assoc,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
      zero_mul, mul_zero, add_zero, constantCoeff_skewBivariateF, constantCoeff_skewBivariateG]
    exact skewFSeries_succ_eq 0
  | succ i =>
    simp only [map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add,
      PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, coeff_skewBivariateF,
      coeff_skewBivariateG]
    exact skewFSeries_succ_eq (i + 1)

/-- Counterexample showing that omitting the factor `z` on `f_0` (as printed in line 512 of
`main.tex`) violates the bivariate equation at constant order `u^0 z^0`. -/
theorem skewBivariateF_ne_printed_line512 :
    skewBivariateF ≠
      PowerSeries.C (skewFSeries 0) +
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X * skewBivariateF +
        PowerSeries.C (X : ℚ⟦X⟧) * skewBivariateG := by
  intro h
  have hc := congrArg (fun S ↦ constantCoeff (PowerSeries.constantCoeff S)) h
  simp at hc

/-- Cleared bivariate functional equation for $G(u)$:
$u G(u) = z u F(u) + z (G(u) - g_0) + z (H(u) - h_0)$ in `(ℚ⟦X⟧)⟦X⟧`. -/
theorem skewBivariateG_eq :
    PowerSeries.X * skewBivariateG =
      PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X * skewBivariateF +
        PowerSeries.C (X : ℚ⟦X⟧) * (skewBivariateG - PowerSeries.C (skewGSeries 0)) +
        PowerSeries.C (X : ℚ⟦X⟧) * (skewBivariateH - PowerSeries.C (skewHSeries 0)) := by
  refine PowerSeries.ext fun k ↦ ?_
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ i =>
    simp only [PowerSeries.coeff_succ_X_mul, coeff_skewBivariateG, map_add, map_sub,
      PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
      sub_zero, coeff_skewBivariateF, coeff_skewBivariateH]
    exact skewGSeries_eq i

/-- Cleared bivariate functional equation for $H(u)$:
$u H(u) = z (G(u) - g_0) + z (H(u) - h_0)$ in `(ℚ⟦X⟧)⟦X⟧`. -/
theorem skewBivariateH_eq :
    PowerSeries.X * skewBivariateH =
      PowerSeries.C (X : ℚ⟦X⟧) * (skewBivariateG - PowerSeries.C (skewGSeries 0)) +
        PowerSeries.C (X : ℚ⟦X⟧) * (skewBivariateH - PowerSeries.C (skewHSeries 0)) := by
  refine PowerSeries.ext fun k ↦ ?_
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ i =>
    simp only [PowerSeries.coeff_succ_X_mul, coeff_skewBivariateH, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero,
      coeff_skewBivariateG]
    rw [skewHSeries_eq i, add_comm]

/-- Elimination formula for $G(u)$:
$z G(u) = -(z f_0 + z u F(u) - F(u))$. -/
theorem C_X_mul_skewBivariateG_eq :
    PowerSeries.C (X : ℚ⟦X⟧) * skewBivariateG =
      -(PowerSeries.C (X * skewFSeries 0) +
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X * skewBivariateF - skewBivariateF) := by
  linear_combination -skewBivariateF_eq

/-- Elimination formula for $H(u)$:
$H(u) = G(u) - z F(u)$ in `(ℚ⟦X⟧)⟦X⟧`. -/
theorem skewBivariateH_eq_sub :
    skewBivariateH = skewBivariateG - PowerSeries.C (X : ℚ⟦X⟧) * skewBivariateF := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ⟦X⟧))
  linear_combination skewBivariateH_eq - skewBivariateG_eq

private theorem skewHSeries_zero_eq :
    skewHSeries 0 = skewGSeries 0 - X * skewFSeries 1 := by
  have hc := congrArg PowerSeries.constantCoeff skewBivariateH_eq_sub
  simpa only [map_sub, map_mul, PowerSeries.constantCoeff_C, constantCoeff_skewBivariateH,
    constantCoeff_skewBivariateG, constantCoeff_skewBivariateF] using hc

/-- Eliminated equation for $F(u)$:
$-u z f_0 - z u^2 F + u F = -z^2 F u - 2 z^2 f_0 + 2 z F - 2 g_0 z^2 - z^3 F + z^3 f_1$. -/
theorem skewBivariateF_eliminated_eq :
    -PowerSeries.X * PowerSeries.C (X * skewFSeries 0) -
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X ^ 2 * skewBivariateF +
        PowerSeries.X * skewBivariateF =
      -PowerSeries.C (X ^ 2 : ℚ⟦X⟧) * skewBivariateF * PowerSeries.X -
        2 * PowerSeries.C (X ^ 2 * skewFSeries 0) +
        2 * PowerSeries.C (X : ℚ⟦X⟧) * skewBivariateF -
        2 * PowerSeries.C (X ^ 2 * skewGSeries 0) -
        PowerSeries.C (X ^ 3 : ℚ⟦X⟧) * skewBivariateF +
        PowerSeries.C (X ^ 3 * skewFSeries 1) := by
  have hG := congrArg (PowerSeries.C (X : ℚ⟦X⟧) * ·) skewBivariateG_eq
  have hH := skewBivariateH_eq_sub
  have hh0 : (PowerSeries.C (skewHSeries 0) : (ℚ⟦X⟧)⟦X⟧) =
      PowerSeries.C (skewGSeries 0) - PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.C (skewFSeries 1) := by
    rw [skewHSeries_zero_eq, map_sub, map_mul]
  have hCG := C_X_mul_skewBivariateG_eq
  have hC2 : (PowerSeries.C (X ^ 2 : ℚ⟦X⟧) : (ℚ⟦X⟧)⟦X⟧) = PowerSeries.C (X : ℚ⟦X⟧) ^ 2 :=
    map_pow _ _ _
  have hC3 : (PowerSeries.C (X ^ 3 : ℚ⟦X⟧) : (ℚ⟦X⟧)⟦X⟧) = PowerSeries.C (X : ℚ⟦X⟧) ^ 3 :=
    map_pow _ _ _
  have hC2f0 : PowerSeries.C (X ^ 2 * skewFSeries 0) =
      PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.C (X * skewFSeries 0) := by
    rw [← map_mul]; congr 1; ring
  have hC2g0 : PowerSeries.C (X ^ 2 * skewGSeries 0) =
      PowerSeries.C (X : ℚ⟦X⟧) ^ 2 * PowerSeries.C (skewGSeries 0) := by
    rw [← map_pow, ← map_mul]
  have hC3f1 : PowerSeries.C (X ^ 3 * skewFSeries 1) =
      PowerSeries.C (X : ℚ⟦X⟧) ^ 3 * PowerSeries.C (skewFSeries 1) := by
    rw [← map_pow, ← map_mul]
  rw [hC2, hC3, hC2f0, hC2g0, hC3f1]
  linear_combination
    -PowerSeries.X * hCG + hG + 2 * PowerSeries.C (X : ℚ⟦X⟧) * hCG +
      PowerSeries.C (X : ℚ⟦X⟧) ^ 2 * hH - PowerSeries.C (X : ℚ⟦X⟧) ^ 2 * hh0

/-- Quadratic kernel equation for $F(u)$ in `(ℚ⟦X⟧)⟦X⟧`:
$(-z^2 u + 2z - z^3 + z u^2 - u) F(u) = (2 z^2 f_0 + 2 z^2 g_0 - z^3 f_1) - z f_0 u$. -/
theorem skewBivariateF_kernel_eq :
    (-PowerSeries.C (X ^ 2 : ℚ⟦X⟧) * PowerSeries.X + PowerSeries.C (2 * X - X ^ 3) +
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X ^ 2 - PowerSeries.X) * skewBivariateF =
      PowerSeries.C (2 * X ^ 2 * skewFSeries 0 + 2 * X ^ 2 * skewGSeries 0 -
        X ^ 3 * skewFSeries 1) - PowerSeries.C (X * skewFSeries 0) * PowerSeries.X := by
  have hClin : PowerSeries.C (2 * X - X ^ 3) =
      2 * PowerSeries.C (X : ℚ⟦X⟧) - PowerSeries.C (X ^ 3 : ℚ⟦X⟧) := by
    rw [map_sub, map_mul, map_ofNat]
  have hCrhs : PowerSeries.C (2 * X ^ 2 * skewFSeries 0 + 2 * X ^ 2 * skewGSeries 0 -
        X ^ 3 * skewFSeries 1) =
      2 * PowerSeries.C (X ^ 2 * skewFSeries 0) + 2 * PowerSeries.C (X ^ 2 * skewGSeries 0) -
        PowerSeries.C (X ^ 3 * skewFSeries 1) := by
    simp only [map_sub, map_add, map_mul, map_ofNat]; ring
  rw [hClin, hCrhs]
  linear_combination -skewBivariateF_eliminated_eq

private theorem eq_C_of_C_sub_X_mul_eq {r a b : ℚ⟦X⟧} (hr : constantCoeff r = 0)
    {H : (ℚ⟦X⟧)⟦X⟧}
    (hH : (PowerSeries.C r - PowerSeries.X) * H =
      PowerSeries.C a - PowerSeries.C b * PowerSeries.X) :
    H = PowerSeries.C b ∧ a = r * b := by
  have hrec (k : ℕ) : PowerSeries.coeff (k + 1) H = r * PowerSeries.coeff (k + 2) H := by
    have hk := congrArg (PowerSeries.coeff (k + 2)) hH
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      map_sub, PowerSeries.coeff_C, ite_eq_right (by omega), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero, sub_self, sub_eq_zero] at hk
    exact hk.symm
  have hpow (k m : ℕ) :
      PowerSeries.coeff (k + 1) H = r ^ m * PowerSeries.coeff (k + 1 + m) H := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      rw [hrec k, ih (k + 1), pow_succ', mul_assoc]
      exact congrArg (fun d ↦ r * (r ^ m * PowerSeries.coeff d H)) (by omega)
  have hzero (k : ℕ) : PowerSeries.coeff (k + 1) H = 0 := by
    ext n
    have hdvd : X ^ (n + 1) ∣ PowerSeries.coeff (k + 1) H := by
      rw [hpow k (n + 1)]
      exact (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hr) (n + 1)).mul_right _
    simpa using PowerSeries.X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)
  have hH_eq : H = PowerSeries.C (PowerSeries.coeff 0 H) := by
    ext (_ | k)
    · simp
    · simp [hzero k]
  have hc1 := congrArg (PowerSeries.coeff 1) hH
  rw [hH_eq] at hc1
  simp only [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C, one_ne_zero, ↓reduceIte, mul_zero, zero_sub, PowerSeries.coeff_X,
    mul_one, neg_inj] at hc1
  have hc0 := congrArg PowerSeries.constantCoeff hH
  rw [hH_eq, hc1] at hc0
  simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    mul_zero, sub_zero] at hc0
  exact ⟨hH_eq.trans (congrArg PowerSeries.C hc1), hc0.symm⟩

private theorem kernel_cancel_pair :
    (PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series) -
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X) * skewBivariateF =
      PowerSeries.C (X * skewFSeries 0) ∧
    2 * X ^ 2 * skewFSeries 0 + 2 * X ^ 2 * skewGSeries 0 - X ^ 3 * skewFSeries 1 =
      skewRoot2Series * (X * skewFSeries 0) := by
  have hker := skewBivariateF_kernel_eq
  rw [bivariate_skewKernel_factor] at hker
  have hassoc : (PowerSeries.C skewRoot2Series - PowerSeries.X) *
      ((PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series) -
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X) * skewBivariateF) =
      PowerSeries.C (2 * X ^ 2 * skewFSeries 0 + 2 * X ^ 2 * skewGSeries 0 -
        X ^ 3 * skewFSeries 1) - PowerSeries.C (X * skewFSeries 0) * PowerSeries.X := by
    linear_combination hker
  exact eq_C_of_C_sub_X_mul_eq constantCoeff_skewRoot2Series hassoc

/-- Kernel divisibility relation for $g_0$:
$2 z g_0 = -2 z f_0 + z^2 f_1 + r_2 f_0$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem skewGSeries_zero_relation :
    2 * X * skewGSeries 0 =
      -2 * X * skewFSeries 0 + X ^ 2 * skewFSeries 1 + skewRoot2Series * skewFSeries 0 := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ))
  linear_combination kernel_cancel_pair.2

/-- Reduced bivariate equation after cancelling $u - r_2$:
$(1 + z^2 - z r_2 - z u) F(u) = z f_0$ in `(ℚ⟦X⟧)⟦X⟧`. -/
theorem skewBivariateF_reduced_eq :
    (PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series) -
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X) * skewBivariateF =
      PowerSeries.C (X * skewFSeries 0) :=
  kernel_cancel_pair.1

/-- Evaluation of `skewFSeries 1`:
$f_1 = f_0 r_1^{-1}$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem skewFSeries_one_eq : skewFSeries 1 = skewFSeries 0 * skewInvRoot1Series := by
  have hc := congrArg PowerSeries.constantCoeff skewBivariateF_reduced_eq
  simp only [map_mul, map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    mul_zero, sub_zero, constantCoeff_skewBivariateF] at hc
  have hmul := congrArg ((1 + X ^ 2 - X * skewRoot2Series)⁻¹ * ·) hc
  rw [← mul_assoc, PowerSeries.inv_mul_cancel _
    constantCoeff_one_add_X_sq_sub_X_mul_skewRoot2Series_ne_zero, one_mul] at hmul
  rw [hmul, ← X_mul_inv_one_add_X_sq_sub_X_mul_skewRoot2Series]
  ring

/-- Normalized reduced bivariate equation for $F(u)$:
$(1 - r_1^{-1} u) F(u) = f_0 r_1^{-1}$ in `(ℚ⟦X⟧)⟦X⟧`. -/
theorem skewBivariateF_eq_mul_inv :
    (1 - PowerSeries.C skewInvRoot1Series * PowerSeries.X) * skewBivariateF =
      PowerSeries.C (skewFSeries 0 * skewInvRoot1Series) := by
  have h := congrArg (PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series)⁻¹ * ·)
    skewBivariateF_reduced_eq
  have h1 : (1 + X ^ 2 - X * skewRoot2Series)⁻¹ * (1 + X ^ 2 - X * skewRoot2Series) = 1 :=
    PowerSeries.inv_mul_cancel _ constantCoeff_one_add_X_sq_sub_X_mul_skewRoot2Series_ne_zero
  have h2 : (1 + X ^ 2 - X * skewRoot2Series)⁻¹ * X = skewInvRoot1Series := by
    rw [mul_comm, X_mul_inv_one_add_X_sq_sub_X_mul_skewRoot2Series]
  have hC1 : PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series)⁻¹ *
      PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series) = (1 : (ℚ⟦X⟧)⟦X⟧) := by
    rw [← map_mul, h1, map_one]
  have hC2 : PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series)⁻¹ * PowerSeries.C (X : ℚ⟦X⟧) =
      PowerSeries.C skewInvRoot1Series := by
    rw [← map_mul, h2]
  have hC3 : PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series)⁻¹ *
      PowerSeries.C (X * skewFSeries 0) =
      PowerSeries.C (skewFSeries 0 * skewInvRoot1Series) := by
    rw [← map_mul]; congr 1; linear_combination skewFSeries 0 * h2
  rw [← mul_assoc, mul_sub, hC1, ← mul_assoc, hC2, hC3] at h
  exact h

/-- Closed-form power series for the top layer (`f_j`):
$f_j = f_0 r_1^{-j}$ for all $j \ge 0$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem skewFSeries_eq (j : ℕ) :
    skewFSeries j = skewFSeries 0 * skewInvRoot1Series ^ j := by
  cases j with
  | zero => simp
  | succ k =>
    have hgeom := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one skewInvRoot1Series
    have hsol : skewBivariateF =
        PowerSeries.mk (fun m ↦ skewInvRoot1Series ^ m) *
          PowerSeries.C (skewFSeries 0 * skewInvRoot1Series) := by
      rw [← skewBivariateF_eq_mul_inv, ← mul_assoc, hgeom, one_mul]
    have hk := congrArg (PowerSeries.coeff k) hsol
    rw [coeff_skewBivariateF, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] at hk
    rw [hk, pow_succ', mul_assoc]

/-- Closed-form power series for the middle layer (`g_j`):
$g_j = (r_2 - z) f_0 r_1^{-(j + 1)}$ for all $j \ge 0$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem skewGSeries_eq_closed (j : ℕ) :
    skewGSeries j =
      (skewRoot2Series - X) * skewFSeries 0 * skewInvRoot1Series ^ (j + 1) := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ))
  have hrec := skewFSeries_succ_eq j
  rw [skewFSeries_eq j, skewFSeries_eq (j + 1)] at hrec
  have hsub : X * skewGSeries j =
      skewFSeries 0 * skewInvRoot1Series ^ j * (skewInvRoot1Series - X) := by
    rw [pow_succ] at hrec
    linear_combination -hrec
  rw [hsub, skewInvRoot1Series_sub_X, pow_succ]
  ring

/-- Closed-form power series for the bottom layer (`h_j`):
$h_j = (r_2 - 2z) f_0 r_1^{-(j + 1)}$ for all $j \ge 0$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem skewHSeries_eq_closed (j : ℕ) :
    skewHSeries j =
      (skewRoot2Series - 2 * X) * skewFSeries 0 * skewInvRoot1Series ^ (j + 1) := by
  have hcoeff := congrArg (PowerSeries.coeff j) skewBivariateH_eq_sub
  rw [coeff_skewBivariateH, map_sub, PowerSeries.coeff_C_mul, coeff_skewBivariateG,
    coeff_skewBivariateF, skewGSeries_eq_closed j, skewFSeries_eq (j + 1)] at hcoeff
  rw [hcoeff]
  ring

end

end Papers.arxiv_2201_02518

end
