module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, Neslihan Gügümcü, "K-color
   region select game", arXiv:2205.03200 (v1), https://arxiv.org/abs/2205.03200. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03200.ReducedGame

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Reduced Alternating Sign Knot Diagrams and the $k$-Color Region Select Game

This module formalizes the null-pattern parametrization, unique solvability, and counting formulas
on reduced knot diagrams admitting an alternating signing of their unshaded (or shaded) regions for
Ahmet Batal and Neslihan Gügümcü, *K-color region select game* (`arXiv:2205.03200v1`), under
standard Lean axioms.

## Main declarations

* `card_le_add_one_of_all_shaded`, `card_le_add_one_of_all_unshaded`: checkerboard region-subset
  bounds.
* `alternatingNullPattern`, `isNullPattern_alternatingNullPattern`, `alternatingNullPatternEquiv`:
  explicit family $\boldsymbol{\ell}_{a,b}$ and bijection
  $\mathbb{Z}_k \times \mathbb{Z}_k \simeq \mathrm{Ker}_k(M)$ for all $k \le \infty$.
* `eq_zero_of_isNullPattern_alternating_shaded_unshaded`,
  `eq_zero_of_isNullPattern_alternating_unshaded_opp_odd`, and
  `card_unpushedNullPatterns_alternating_*`: triviality and exact `UnpushedNullPatterns` counts.
* `existsUnique_solvingPattern_alternating_shaded_unshaded`,
  `existsUnique_solvingPattern_alternating_unshaded_opp_odd`,
  `two_dvd_pow_of_alternating_unshaded_opp_even`, and
  `card_solvableWithoutPushing_alternating_*`: unique solvability, solvable-configuration counts,
  symmetric `true`-subset corollaries, and the `trefoilPlanarDiagram` integral benchmark.

## Source correspondence

* Section 4.1 (, lines 600–692):
  * Explicit null patterns $\boldsymbol{\ell}_{a,b}$ and exhaustiveness via Proposition 3.8
    (, lines 670 & 680): `alternatingNullPattern`,
    `isNullPattern_alternatingNullPattern`, `alternatingNullPatternEquiv`.
  * Theorem 4.6 (, parts 1–3, lines 653–692):
    `existsUnique_solvingPattern_alternating_shaded_unshaded`,
    `existsUnique_solvingPattern_of_isAlternatingShadingSubset_false`,
    `existsUnique_solvingPattern_of_isAlternatingShadingSubset_true`,
    `existsUnique_solvingPattern_alternating_unshaded_opp_odd`,
    `existsUnique_solvingPattern_alternating_shaded_opp_odd`,
    `card_solvableWithoutPushing_alternating_mixed`,
    `card_solvableWithoutPushing_alternating_shaded`,
    `card_solvableWithoutPushing_alternating_unshaded_same_sign`,
    `card_solvableWithoutPushing_alternating_unshaded_opp_odd`,
    `two_dvd_pow_of_alternating_unshaded_opp_even`,
    `card_solvableWithoutPushing_alternating_unshaded_opp_even`, and
    `card_solvableWithoutPushing_alternating_shaded_true_cases`.

## Formalization Notes

None for Section 4.1.
-/

public section

namespace Papers.arxiv_2205_03200

open Finset Matrix TauCeti

section AlternatingGameTheory

variable {n : ℕ} {L : PlanarLinkDiagram n} {shaded sign : L.Region → Bool}

/-! ### Checkerboard region-subset bounds and explicit null-pattern parametrization -/

/-- Any subset of shaded regions on an `n`-crossing knot diagram has size at most `n + 1`. -/
theorem card_le_add_one_of_all_shaded (hKnot : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) {S : Finset L.Region} (hS : ∀ r ∈ S, shaded r = true) :
    S.card ≤ n + 1 := by
  obtain ⟨_, r₂, _, _, hr₂⟩ := exists_regionAdj_shaded_unshaded hKnot hSh
  have hnot : r₂ ∉ S := fun hm ↦ by have := hS r₂ hm; simp_all
  have hle := Finset.card_le_card (s := S) (t := Finset.univ.erase r₂) fun r hr ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hr), Finset.mem_univ r⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ r₂), Finset.card_univ,
    L.card_region_of_isKnotDiagram hKnot] at hle; omega

/-- Any subset of unshaded regions on an `n`-crossing knot diagram has size at most `n + 1`. -/
theorem card_le_add_one_of_all_unshaded (hKnot : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) {S : Finset L.Region} (hS : ∀ r ∈ S, shaded r = false) :
    S.card ≤ n + 1 :=
  card_le_add_one_of_all_shaded hKnot hSh.flip fun r hr ↦ by rw [hS r hr]; rfl

/-- Explicit push pattern assigning `a` to shaded regions, `b` to `+`-signed (`true`) unshaded
regions, and `-b - 2 * a` to `-`-signed (`false`) unshaded regions. -/
def alternatingNullPattern {k : ℕ∞} (shaded sign : L.Region → Bool) (a b : GameRing k) :
    PushPattern L k := fun r ↦ if shaded r then a else if sign r then b else -b - 2 * a

/-- Unapplied definitional equation for `alternatingNullPattern`. -/
theorem alternatingNullPattern_def {k : ℕ∞} (shaded sign : L.Region → Bool) (a b : GameRing k) :
    alternatingNullPattern shaded sign a b =
      fun r ↦ if shaded r then a else if sign r then b else -b - 2 * a := by rfl

private theorem alternatingNullPattern_apply {k : ℕ∞} (shaded sign : L.Region → Bool)
    (a b : GameRing k) (r : L.Region) :
    alternatingNullPattern shaded sign a b r =
      if shaded r then a else if sign r then b else -b - 2 * a := by rfl

/-- `alternatingNullPattern` evaluates to `a` on every shaded region. -/
@[simp]
theorem alternatingNullPattern_of_shaded {k : ℕ∞} (shaded sign : L.Region → Bool)
    (a b : GameRing k) {r : L.Region} (hr : shaded r = true) :
    alternatingNullPattern shaded sign a b r = a := by rw [alternatingNullPattern_apply, hr]; rfl

/-- `alternatingNullPattern` evaluates to `b` on every `+`-signed unshaded region. -/
@[simp]
theorem alternatingNullPattern_of_unshaded_true {k : ℕ∞} (shaded sign : L.Region → Bool)
    (a b : GameRing k) {r : L.Region} (hr : shaded r = false) (hs : sign r = true) :
    alternatingNullPattern shaded sign a b r = b := by
  rw [alternatingNullPattern_apply, hr, hs]; rfl

/-- `alternatingNullPattern` evaluates to `-b - 2 * a` on every `-`-signed unshaded region. -/
@[simp]
theorem alternatingNullPattern_of_unshaded_false {k : ℕ∞} (shaded sign : L.Region → Bool)
    (a b : GameRing k) {r : L.Region} (hr : shaded r = false) (hs : sign r = false) :
    alternatingNullPattern shaded sign a b r = -b - 2 * a := by
  rw [alternatingNullPattern_apply, hr, hs]; rfl

/-- For `(a, b) = (0, 0)`, `alternatingNullPattern` is the zero push pattern. -/
@[simp]
theorem alternatingNullPattern_zero_zero {k : ℕ∞} (shaded sign : L.Region → Bool) :
    alternatingNullPattern shaded sign (0 : GameRing k) 0 = 0 := by
  ext r; rw [alternatingNullPattern_apply, Pi.zero_apply]; cases shaded r <;> cases sign r <;> simp

private theorem sum_unshaded_opp {k : ℕ∞} (a b : GameRing k) {u₁ u₂ : L.Region}
    (hu₁ : shaded u₁ = false) (hu₂ : shaded u₂ = false) (hopp : sign u₁ ≠ sign u₂) :
    alternatingNullPattern shaded sign a b u₁ + alternatingNullPattern shaded sign a b u₂ =
      -2 * a := by
  cases hs1 : sign u₁ <;> cases hs2 : sign u₂
  · exact absurd (hs1.trans hs2.symm) hopp
  · rw [alternatingNullPattern_of_unshaded_false _ _ _ _ hu₁ hs1,
      alternatingNullPattern_of_unshaded_true _ _ _ _ hu₂ hs2]; ring
  · rw [alternatingNullPattern_of_unshaded_true _ _ _ _ hu₁ hs1,
      alternatingNullPattern_of_unshaded_false _ _ _ _ hu₂ hs2]; ring
  · exact absurd (hs1.trans hs2.symm) hopp

private theorem isBalancedVertex_alternatingNullPattern {k : ℕ∞}
    (hSh : L.IsCheckerboardShading shaded) (hSign : L.IsAlternatingSigning shaded false sign)
    (a b : GameRing k) {v : Fin n} (hv : L.IsIrreducibleCrossing v) :
    L.IsBalancedVertex (alternatingNullPattern shaded sign a b) v := by
  rw [L.isBalancedVertex_iff_sum_cornerRegion hv, Fin.sum_univ_four]
  have h1 : shaded (L.cornerRegion v 1) = !shaded (L.cornerRegion v 0) := hSh.cornerRegion_succ v 0
  have h2 : shaded (L.cornerRegion v 2) = shaded (L.cornerRegion v 0) :=
    hSh.cornerRegion_add_two v 0
  have h3 : shaded (L.cornerRegion v 3) = shaded (L.cornerRegion v 1) :=
    hSh.cornerRegion_add_two v 1
  cases h0 : shaded (L.cornerRegion v 0) <;> rw [h0] at h1 h2
  · simp only [Bool.not_false] at h1; rw [h1] at h3
    have hu := sum_unshaded_opp a b h0 h2 (L.isAlternatingSigning_iff.mp hSign v 0 h0)
    rw [alternatingNullPattern_of_shaded _ _ _ _ h1, alternatingNullPattern_of_shaded _ _ _ _ h3]
    linear_combination hu
  · simp only [Bool.not_true] at h1; rw [h1] at h3
    have hu := sum_unshaded_opp a b h1 h3 (L.isAlternatingSigning_iff.mp hSign v 1 h1)
    rw [alternatingNullPattern_of_shaded _ _ _ _ h0, alternatingNullPattern_of_shaded _ _ _ _ h2]
    linear_combination hu

/-- On any reduced planar link diagram with a checkerboard shading and alternatingly signed
unshaded regions, `alternatingNullPattern shaded sign a b` is a null pattern of every game matrix.
-/
theorem isNullPattern_alternatingNullPattern {k : ℕ∞} (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (hSign : L.IsAlternatingSigning shaded false sign)
    (G : GameVersion L k) (a b : GameRing k) :
    IsNullPattern (gameMatrix G) (alternatingNullPattern shaded sign a b) := by
  rw [isNullPattern_iff]; ext v
  have hirr : L.IsIrreducibleCrossing v := L.isReduced_iff.mp hRed v
  obtain ⟨c, _, _, hinc⟩ := G.irreducible_spec v hirr
  have hbal := L.isBalancedVertex_iff.mp
    (isBalancedVertex_alternatingNullPattern hSh hSign a b hirr)
  change (∑ r : L.Region, gameMatrix G v r * alternatingNullPattern shaded sign a b r) = 0
  have hsum : ∑ r : L.Region, gameMatrix G v r * alternatingNullPattern shaded sign a b r =
      c * ∑ r ∈ L.vertexIncidentRegions v, alternatingNullPattern shaded sign a b r := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (L.vertexIncidentRegions v))]
    · exact Finset.sum_congr rfl fun r hr ↦ by
        rw [gameMatrix_apply, hinc r (L.mem_vertexIncidentRegions.mp hr)]
    · intro r _ hr
      rw [gameMatrix_apply, G.zero_of_not_incident v r (mt L.mem_vertexIncidentRegions.mpr hr),
        zero_mul]
  rw [hsum, hbal, mul_zero]

/-- Bijection between `GameRing k × GameRing k` and the null patterns of `gameMatrix G` on a
reduced knot diagram with alternatingly signed unshaded regions, for every `k : ℕ∞`. -/
noncomputable def alternatingNullPatternEquiv {k : ℕ∞} (hKnot : L.IsKnotDiagram)
    (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L k) :
    (GameRing k × GameRing k) ≃ {ℓ : PushPattern L k // IsNullPattern (gameMatrix G) ℓ} := by
  classical
  have hex := exists_regionAdj_shaded_unshaded hKnot hSh
  let r₁ : L.Region := hex.choose; let r₂ : L.Region := hex.choose_spec.choose
  have hr : L.RegionAdj r₁ r₂ ∧ shaded r₁ = true ∧ shaded r₂ = false :=
    hex.choose_spec.choose_spec
  refine
    { toFun p := ⟨alternatingNullPattern shaded sign p.1 p.2,
        isNullPattern_alternatingNullPattern hRed hSh hSign G p.1 p.2⟩
      invFun ℓ := (ℓ.1 r₁, if sign r₂ then ℓ.1 r₂ else -ℓ.1 r₂ - 2 * ℓ.1 r₁)
      left_inv := fun ⟨a, b⟩ ↦
        Prod.ext (alternatingNullPattern_of_shaded shaded sign a b hr.2.1) <| by
          dsimp only; rw [alternatingNullPattern_of_shaded shaded sign a b hr.2.1]
          cases hs : sign r₂
          · simp only [Bool.false_eq_true, ↓reduceIte,
              alternatingNullPattern_of_unshaded_false shaded sign a b hr.2.2 hs]; ring
          · simp only [↓reduceIte,
              alternatingNullPattern_of_unshaded_true shaded sign a b hr.2.2 hs]
      right_inv := fun ⟨ℓ, hℓ⟩ ↦ Subtype.ext <| by
        dsimp only
        refine nullPattern_eq_of_eq_on_regionAdj hKnot G
          (isNullPattern_alternatingNullPattern hRed hSh hSign G _ _) hℓ hr.1
          (alternatingNullPattern_of_shaded shaded sign _ _ hr.2.1) ?_
        cases hs : sign r₂
        · simp only [Bool.false_eq_true, ↓reduceIte,
            alternatingNullPattern_of_unshaded_false shaded sign _ _ hr.2.2 hs]; ring
        · simp only [↓reduceIte,
            alternatingNullPattern_of_unshaded_true shaded sign _ _ hr.2.2 hs] }

/-- Coercion of `alternatingNullPatternEquiv ... p` to `PushPattern L k`. -/
@[simp]
theorem alternatingNullPatternEquiv_apply_coe {k : ℕ∞} (hKnot : L.IsKnotDiagram)
    (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L k)
    (p : GameRing k × GameRing k) :
    (alternatingNullPatternEquiv hKnot hRed hSh hSign G p).1 =
      alternatingNullPattern shaded sign p.1 p.2 := by rfl

/-- Every null pattern on a reduced knot diagram with alternatingly signed unshaded regions equals
`alternatingNullPattern shaded sign a b` for some `a, b : GameRing k`. -/
theorem exists_alternatingNullPattern_eq {k : ℕ∞} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (hSign : L.IsAlternatingSigning shaded false sign)
    (G : GameVersion L k) {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ) :
    ∃ a b : GameRing k, ℓ = alternatingNullPattern shaded sign a b := by
  let e := alternatingNullPatternEquiv hKnot hRed hSh hSign G
  exact ⟨(e.symm ⟨ℓ, hℓ⟩).1, (e.symm ⟨ℓ, hℓ⟩).2,
    (congrArg Subtype.val (e.apply_symm_apply ⟨ℓ, hℓ⟩)).symm⟩

/-! ### Exact `UnpushedNullPatterns` triviality and counts -/

private noncomputable def unpushedAlternatingParamsEquiv {k : ℕ∞} (hKnot : L.IsKnotDiagram)
    (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L k) (S : Finset L.Region) :
    {p : GameRing k × GameRing k //
      ∀ r ∈ S, alternatingNullPattern shaded sign p.1 p.2 r = 0} ≃ UnpushedNullPatterns G S :=
  let e := alternatingNullPatternEquiv hKnot hRed hSh hSign G
  { toFun x := ⟨(e x.1).1, (e x.1).2, x.2⟩
    invFun y := ⟨e.symm ⟨y.1, y.2.1⟩, fun r hr ↦ by
      have hy := congrArg Subtype.val (e.apply_symm_apply ⟨y.1, y.2.1⟩)
      rw [alternatingNullPatternEquiv_apply_coe] at hy; rw [hy]; exact y.2.2 r hr⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x.1)
    right_inv y := by
      apply Subtype.ext; dsimp only; exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1, y.2.1⟩) }

private theorem eq_zero_and_two_mul_eq_zero_of_unshaded_opp {k : ℕ∞} {a b : GameRing k}
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = false) (hr₂ : shaded r₂ = false)
    (hopp : sign r₁ ≠ sign r₂) (h₁ : alternatingNullPattern shaded sign a b r₁ = 0)
    (h₂ : alternatingNullPattern shaded sign a b r₂ = 0) : b = 0 ∧ 2 * a = 0 := by
  cases hs1 : sign r₁ <;> cases hs2 : sign r₂
  · exact absurd (hs1.trans hs2.symm) hopp
  · have hb : b = 0 := by simpa [hr₂, hs2] using h₂
    rw [alternatingNullPattern_of_unshaded_false _ _ _ _ hr₁ hs1, hb, neg_zero, zero_sub,
      neg_eq_zero] at h₁; exact ⟨hb, h₁⟩
  · have hb : b = 0 := by simpa [hr₁, hs1] using h₁
    rw [alternatingNullPattern_of_unshaded_false _ _ _ _ hr₂ hs2, hb, neg_zero, zero_sub,
      neg_eq_zero] at h₂; exact ⟨hb, h₂⟩
  · exact absurd (hs1.trans hs2.symm) hopp

private theorem zmod_eq_zero_of_two_mul_eq_zero_of_odd {k : ℕ} (hOdd : Odd k)
    {a : ZMod k} (ha : 2 * a = 0) : a = 0 := by
  obtain ⟨m, rfl⟩ := hOdd
  have h2m1 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  calc a = (((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) + 1) * a := by rw [h2m1, zero_add, one_mul]
    _ = ((m : ZMod (2 * m + 1)) + 1) * (2 * a) := by push_cast; ring
    _ = 0 := by rw [ha, mul_zero]

private theorem zmod_two_mul_eq_zero_iff_of_even {m : ℕ} (hm : 1 ≤ m) (a : ZMod (m + m)) :
    (2 * a = 0 ↔ a = 0 ∨ a = (m : ZMod (m + m))) ∧ (m : ZMod (m + m)) ≠ 0 := by
  have : NeZero (m + m) := ⟨by omega⟩
  refine ⟨⟨fun h2a ↦ ?_, fun hor ↦ ?_⟩, fun hm0 ↦ ?_⟩
  · let x : ℕ := a.val; have hx_lt : x < m + m := a.val_lt
    have hx_cast : (x : ZMod (m + m)) = a := ZMod.natCast_zmod_val a
    have hcast0 : ((x + x : ℕ) : ZMod (m + m)) = 0 := calc
      ((x + x : ℕ) : ZMod (m + m)) = a + a := by rw [Nat.cast_add, hx_cast]
      _ = 2 * a := (two_mul a).symm
      _ = 0 := h2a
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff (x + x) (m + m)).mp hcast0
    rcases c with _ | _ | c
    · left; rw [← hx_cast, show x = 0 by omega, Nat.cast_zero]
    · right; rw [← hx_cast, show x = m by omega]
    · have hlin : (m + m) * (c + 2) = (m + m) * c + m + m + m + m := by ring
      rw [hlin] at hc; omega
  · rcases hor with rfl | rfl
    · exact mul_zero 2
    · rw [two_mul, ← Nat.cast_add, ZMod.natCast_self]
  · have hval := congrArg ZMod.val hm0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- Any null pattern over `GameRing k` (`k : ℕ∞`) on a reduced knot diagram with alternatingly
signed unshaded regions that vanishes on one shaded and one unshaded region is `0`. -/
theorem eq_zero_of_isNullPattern_alternating_shaded_unshaded {k : ℕ∞} (hKnot : L.IsKnotDiagram)
    (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ) {r₁ r₂ : L.Region}
    (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false) (h₁ : ℓ r₁ = 0) (h₂ : ℓ r₂ = 0) :
    ℓ = 0 := by
  obtain ⟨a, b, rfl⟩ := exists_alternatingNullPattern_eq hKnot hRed hSh hSign G hℓ
  have ha : a = 0 := by simpa [hr₁] using h₁
  have hb : b = 0 := by
    cases hs : sign r₂
    · rw [alternatingNullPattern_of_unshaded_false _ _ _ _ hr₂ hs, ha, mul_zero, sub_zero,
        neg_eq_zero] at h₂; exact h₂
    · simpa [hr₂, hs] using h₂
  rw [ha, hb, alternatingNullPattern_zero_zero]

/-- Wrapper of `eq_zero_of_isNullPattern_alternating_shaded_unshaded` for
`L.IsAlternatingShadingSubset shaded false`. -/
theorem eq_zero_of_isNullPattern_of_isAlternatingShadingSubset_false {k : ℕ∞}
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hAlt : L.IsAlternatingShadingSubset shaded false) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ) {r₁ r₂ : L.Region}
    (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false) (h₁ : ℓ r₁ = 0) (h₂ : ℓ r₂ = 0) :
    ℓ = 0 := by
  obtain ⟨s, hs⟩ := L.isAlternatingShadingSubset_iff.mp hAlt
  exact eq_zero_of_isNullPattern_alternating_shaded_unshaded hKnot hRed hSh hs G hℓ hr₁ hr₂ h₁ h₂

/-- Symmetric shaded-subset triviality corollary for `L.IsAlternatingShadingSubset shaded true`. -/
theorem eq_zero_of_isNullPattern_of_isAlternatingShadingSubset_true {k : ℕ∞}
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hAlt : L.IsAlternatingShadingSubset shaded true) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ) {r₁ r₂ : L.Region}
    (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false) (h₁ : ℓ r₁ = 0) (h₂ : ℓ r₂ = 0) :
    ℓ = 0 :=
  eq_zero_of_isNullPattern_of_isAlternatingShadingSubset_false hKnot hRed hSh.flip
    ((L.isAlternatingShadingSubset_flip_iff shaded true).mpr hAlt) G hℓ
    (by simp [hr₂]) (by simp [hr₁]) h₂ h₁

/-- For odd finite `k`, any null pattern vanishing on two unshaded regions of opposite sign is `0`.
-/
theorem eq_zero_of_isNullPattern_alternating_unshaded_opp_odd {k : ℕ} (hOdd : Odd k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L (k : ℕ∞))
    {ℓ : PushPattern L (k : ℕ∞)} (hℓ : IsNullPattern (gameMatrix G) ℓ) {r₁ r₂ : L.Region}
    (hr₁ : shaded r₁ = false) (hr₂ : shaded r₂ = false) (hopp : sign r₁ ≠ sign r₂)
    (h₁ : ℓ r₁ = 0) (h₂ : ℓ r₂ = 0) : ℓ = 0 := by
  obtain ⟨a, b, rfl⟩ := exists_alternatingNullPattern_eq hKnot hRed hSh hSign G hℓ
  obtain ⟨hb, h2a⟩ := eq_zero_and_two_mul_eq_zero_of_unshaded_opp hr₁ hr₂ hopp h₁ h₂
  rw [zmod_eq_zero_of_two_mul_eq_zero_of_odd hOdd h2a, hb, alternatingNullPattern_zero_zero]

/-- If `S` contains both a shaded and an unshaded region, `|UnpushedNullPatterns G S| = 1`. -/
theorem card_unpushedNullPatterns_alternating_mixed {k : ℕ∞} (hKnot : L.IsKnotDiagram)
    (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L k) {S : Finset L.Region}
    (hShS : ∃ r₁ ∈ S, shaded r₁ = true) (hUnS : ∃ r₂ ∈ S, shaded r₂ = false) :
    Nat.card (UnpushedNullPatterns G S) = 1 := by
  obtain ⟨r₁, hr₁S, hr₁⟩ := hShS; obtain ⟨r₂, hr₂S, hr₂⟩ := hUnS
  have : Unique (UnpushedNullPatterns G S) := ⟨⟨0, by simp, fun _ _ ↦ rfl⟩, fun p ↦ Subtype.ext
    (eq_zero_of_isNullPattern_alternating_shaded_unshaded hKnot hRed hSh hSign G p.2.1 hr₁ hr₂
      (p.2.2 r₁ hr₁S) (p.2.2 r₂ hr₂S))⟩
  exact Nat.card_unique

/-- For finite `2 ≤ k` and nonempty all-shaded `S`, `|UnpushedNullPatterns G S| = k`. -/
theorem card_unpushedNullPatterns_alternating_shaded {k : ℕ} (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram)
    (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L (k : ℕ∞))
    {S : Finset L.Region} (hS_ne : S.Nonempty) (hS_sh : ∀ r ∈ S, shaded r = true) :
    Nat.card (UnpushedNullPatterns G S) = k := by
  have : NeZero k := ⟨by omega⟩; obtain ⟨r₀, hr₀⟩ := hS_ne
  let eParam : GameRing (k : ℕ∞) ≃ {p : GameRing (k : ℕ∞) × GameRing (k : ℕ∞) //
      ∀ r ∈ S, alternatingNullPattern shaded sign p.1 p.2 r = 0} :=
    { toFun b := ⟨(0, b), fun r hr ↦ alternatingNullPattern_of_shaded shaded sign 0 b (hS_sh r hr)⟩
      invFun p := p.1.2, left_inv _ := rfl
      right_inv := fun ⟨⟨a, b⟩, hp⟩ ↦ by
        have ha : a = 0 := by simpa [hS_sh r₀ hr₀] using hp r₀ hr₀
        subst ha; rfl }
  rw [← Nat.card_congr (eParam.trans (unpushedAlternatingParamsEquiv hKnot hRed hSh hSign G S)),
    natCard_gameRing]

/-- For finite `2 ≤ k` and nonempty unshaded `S` with common sign, `|UnpushedNullPatterns G S| = k`.
-/
theorem card_unpushedNullPatterns_alternating_unshaded_same_sign {k : ℕ} (hk : 2 ≤ k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L (k : ℕ∞))
    {S : Finset L.Region} (hS_ne : S.Nonempty) (hS_un : ∀ r ∈ S, shaded r = false)
    (hS_same : ∃ b₀ : Bool, ∀ r ∈ S, sign r = b₀) :
    Nat.card (UnpushedNullPatterns G S) = k := by
  have : NeZero k := ⟨by omega⟩; obtain ⟨r₀, hr₀⟩ := hS_ne; obtain ⟨b₀, hb₀⟩ := hS_same
  let eParam : GameRing (k : ℕ∞) ≃ {p : GameRing (k : ℕ∞) × GameRing (k : ℕ∞) //
      ∀ r ∈ S, alternatingNullPattern shaded sign p.1 p.2 r = 0} :=
    { toFun a := ⟨(a, if b₀ then 0 else -2 * a), fun r hr ↦ by
        cases b₀
        · simp only [Bool.false_eq_true, ↓reduceIte, alternatingNullPattern_of_unshaded_false
            shaded sign a (-2 * a) (hS_un r hr) (hb₀ r hr)]; ring
        · simp only [↓reduceIte, alternatingNullPattern_of_unshaded_true
            shaded sign a 0 (hS_un r hr) (hb₀ r hr)]⟩
      invFun p := p.1.1, left_inv _ := rfl
      right_inv := fun ⟨⟨a, b⟩, hp⟩ ↦ by
        apply Subtype.ext; dsimp only; refine Prod.ext rfl ?_; have h0 := hp r₀ hr₀
        cases b₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [alternatingNullPattern_of_unshaded_false shaded sign a b (hS_un r₀ hr₀)
            (hb₀ r₀ hr₀)] at h0
          calc -2 * a = -(-b - 2 * a) - 2 * a := by rw [h0]; ring
            _ = b := by ring
        · simp only [↓reduceIte]
          rw [alternatingNullPattern_of_unshaded_true shaded sign a b (hS_un r₀ hr₀)
            (hb₀ r₀ hr₀)] at h0; exact h0.symm }
  rw [← Nat.card_congr (eParam.trans (unpushedAlternatingParamsEquiv hKnot hRed hSh hSign G S)),
    natCard_gameRing]

/-- For odd finite `k` and unshaded `S` with opposite signs, `|UnpushedNullPatterns G S| = 1`. -/
theorem card_unpushedNullPatterns_alternating_unshaded_opp_odd {k : ℕ} (hOdd : Odd k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L (k : ℕ∞))
    {S : Finset L.Region} (hS_un : ∀ r ∈ S, shaded r = false)
    (hS_opp : ∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) :
    Nat.card (UnpushedNullPatterns G S) = 1 := by
  obtain ⟨r₁, hr₁S, r₂, hr₂S, hopp⟩ := hS_opp
  have : Unique (UnpushedNullPatterns G S) := ⟨⟨0, by simp, fun _ _ ↦ rfl⟩, fun p ↦ Subtype.ext
    (eq_zero_of_isNullPattern_alternating_unshaded_opp_odd hOdd hKnot hRed hSh hSign G p.2.1
      (hS_un r₁ hr₁S) (hS_un r₂ hr₂S) hopp (p.2.2 r₁ hr₁S) (p.2.2 r₂ hr₂S))⟩
  exact Nat.card_unique

/-- For even `2 ≤ k` and unshaded `S` with opposite signs, `|UnpushedNullPatterns G S| = 2`. -/
theorem card_unpushedNullPatterns_alternating_unshaded_opp_even {k : ℕ} (hk : 2 ≤ k)
    (hEven : Even k) (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (hSign : L.IsAlternatingSigning shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region} (hS_un : ∀ r ∈ S, shaded r = false)
    (hS_opp : ∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) :
    Nat.card (UnpushedNullPatterns G S) = 2 := by
  obtain ⟨m, rfl⟩ := hEven; obtain ⟨r₁, hr₁S, r₂, hr₂S, hopp⟩ := hS_opp
  have hm : 1 ≤ m := by omega
  let half : GameRing ((m + m : ℕ) : ℕ∞) := (m : ZMod (m + m))
  have hhalf := zmod_two_mul_eq_zero_iff_of_even hm
  have h2half : 2 * half = 0 := (hhalf half).1.mpr (Or.inr rfl)
  have hhalf_ne : half ≠ 0 := (hhalf half).2
  let eParam : Bool ≃ {p : GameRing ((m + m : ℕ) : ℕ∞) × GameRing ((m + m : ℕ) : ℕ∞) //
      ∀ r ∈ S, alternatingNullPattern shaded sign p.1 p.2 r = 0} :=
    { toFun c := ⟨(if c then half else 0, 0), fun r hr ↦ by
        cases hs : sign r
        · rw [alternatingNullPattern_of_unshaded_false shaded sign _ 0 (hS_un r hr) hs,
            neg_zero, zero_sub, neg_eq_zero]; cases c <;> [simp; exact h2half]
        · exact alternatingNullPattern_of_unshaded_true shaded sign _ 0 (hS_un r hr) hs⟩
      invFun p := decide (p.1.1 ≠ 0), left_inv c := by cases c <;> simp [hhalf_ne]
      right_inv := fun ⟨⟨a, b⟩, hp⟩ ↦ by
        obtain ⟨hb, h2a⟩ := eq_zero_and_two_mul_eq_zero_of_unshaded_opp
          (hS_un r₁ hr₁S) (hS_un r₂ hr₂S) hopp (hp r₁ hr₁S) (hp r₂ hr₂S)
        apply Subtype.ext; dsimp only; apply Prod.ext
        · rcases (hhalf a).1.mp h2a with rfl | ha
          · simp
          · change (if decide (a ≠ 0) = true then half else 0) = a
            have ha' : a = half := ha; rw [ha']; simp [hhalf_ne]
        · exact hb.symm }
  rw [← Nat.card_congr (eParam.trans (unpushedAlternatingParamsEquiv hKnot hRed hSh hSign G S)),
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-! ### Unique solvability and solvable-configuration counts -/

/-- For all `2 ≤ k ≤ ∞` (including `k = ⊤`), every initial configuration on a reduced knot diagram
with alternatingly signed unshaded regions has a unique solving pattern avoiding any shaded `r₁`
and unshaded `r₂`. -/
theorem existsUnique_solvingPattern_alternating_shaded_unshaded {k : ℕ∞} (hk : 2 ≤ k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L k)
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false) (c : ColorConfig L k) :
    ∃! p : PushPattern L k, IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  classical
  have hne : r₁ ≠ r₂ := fun h ↦ by rw [h, hr₂] at hr₁; cases hr₁
  let S : Finset L.Region := {r₁, r₂}; have hS : S.card = 2 := Finset.card_pair hne
  have hmem (p : PushPattern L k) : (∀ r ∈ S, p r = 0) ↔ p r₁ = 0 ∧ p r₂ = 0 := by simp [S]
  have hu := unique_solvingPattern_without_pushing_pair hk hKnot G hS
    (fun p hp hpS ↦ eq_zero_of_isNullPattern_alternating_shaded_unshaded hKnot hRed hSh hSign G
      hp hr₁ hr₂ (hpS r₁ (by simp [S])) (hpS r₂ (by simp [S])))
    (fun htop q _ p hp hpS ↦ eq_zero_of_isNullPattern_alternating_shaded_unshaded hKnot hRed hSh
      hSign ((htop ▸ G : GameVersion L ⊤).modCast q) hp hr₁ hr₂
      (hpS r₁ (by simp [S])) (hpS r₂ (by simp [S]))) c
  simpa only [hmem] using hu

/-- Wrapper of `existsUnique_solvingPattern_alternating_shaded_unshaded` for
`L.IsAlternatingShadingSubset shaded false`. -/
theorem existsUnique_solvingPattern_of_isAlternatingShadingSubset_false {k : ℕ∞} (hk : 2 ≤ k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hAlt : L.IsAlternatingShadingSubset shaded false) (G : GameVersion L k)
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false) (c : ColorConfig L k) :
    ∃! p : PushPattern L k, IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  obtain ⟨s, hs⟩ := L.isAlternatingShadingSubset_iff.mp hAlt
  exact existsUnique_solvingPattern_alternating_shaded_unshaded hk hKnot hRed hSh hs G hr₁ hr₂ c

/-- Symmetric shaded-subset corollary: if `L.IsAlternatingShadingSubset shaded true`, every initial
configuration has a unique solving pattern avoiding any shaded `r₁` and unshaded `r₂`. -/
theorem existsUnique_solvingPattern_of_isAlternatingShadingSubset_true {k : ℕ∞} (hk : 2 ≤ k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hAlt : L.IsAlternatingShadingSubset shaded true) (G : GameVersion L k)
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false) (c : ColorConfig L k) :
    ∃! p : PushPattern L k, IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  obtain ⟨p, ⟨hp, h2, h1⟩, huniq⟩ := existsUnique_solvingPattern_of_isAlternatingShadingSubset_false
    hk hKnot hRed hSh.flip ((L.isAlternatingShadingSubset_flip_iff shaded true).mpr hAlt) G
    (r₁ := r₂) (r₂ := r₁) (by simp [hr₂]) (by simp [hr₁]) c
  exact ⟨p, ⟨hp, h1, h2⟩, fun q ⟨hq, hq1, hq2⟩ ↦ huniq q ⟨hq, hq2, hq1⟩⟩

/-- For odd finite `2 ≤ k`, every initial configuration on a reduced knot diagram with
alternatingly signed unshaded regions has a unique solving pattern avoiding any two unshaded
regions of opposite sign. -/
theorem existsUnique_solvingPattern_alternating_unshaded_opp_odd {k : ℕ} (hk : 2 ≤ k)
    (hOdd : Odd k) (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (hSign : L.IsAlternatingSigning shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = false)
    (hr₂ : shaded r₂ = false) (hopp : sign r₁ ≠ sign r₂) (c : ColorConfig L (k : ℕ∞)) :
    ∃! p : PushPattern L (k : ℕ∞), IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  classical
  have hne : r₁ ≠ r₂ := fun h ↦ hopp (congrArg sign h); let S : Finset L.Region := {r₁, r₂}
  have hcard : S.card = Fintype.card L.Region - n := by
    rw [Finset.card_pair hne, L.card_region_of_isKnotDiagram hKnot]; omega
  have hmem (p : PushPattern L (k : ℕ∞)) : (∀ r ∈ S, p r = 0) ↔ p r₁ = 0 ∧ p r₂ = 0 := by simp [S]
  have hu := (isAlwaysSolvable_and_unique_of_trivial_unpushed_ker hk G S hcard fun p hp hpS ↦
    eq_zero_of_isNullPattern_alternating_unshaded_opp_odd hOdd hKnot hRed hSh hSign G hp
      hr₁ hr₂ hopp (hpS r₁ (by simp [S])) (hpS r₂ (by simp [S]))).2 c
  simpa only [hmem] using hu

/-- Symmetric shaded-signing corollary for odd `2 ≤ k`: unique solving pattern avoiding any two
shaded regions of opposite sign. -/
theorem existsUnique_solvingPattern_alternating_shaded_opp_odd {k : ℕ} (hk : 2 ≤ k) (hOdd : Odd k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded true sign) (G : GameVersion L (k : ℕ∞))
    {r₁ r₂ : L.Region} (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = true)
    (hopp : sign r₁ ≠ sign r₂) (c : ColorConfig L (k : ℕ∞)) :
    ∃! p : PushPattern L (k : ℕ∞), IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 :=
  existsUnique_solvingPattern_alternating_unshaded_opp_odd hk hOdd hKnot hRed hSh.flip
    ((L.isAlternatingSigning_flip_iff shaded true sign).mpr hSign) G
    (by simp [hr₁]) (by simp [hr₂]) hopp c

/-- For finite `2 ≤ k` and `S` containing both a shaded and an unshaded region,
`|SolvableWithoutPushing G S| = k ^ (n + 2 - S.card)`. -/
theorem card_solvableWithoutPushing_alternating_mixed {k : ℕ} (hk : 2 ≤ k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L (k : ℕ∞))
    {S : Finset L.Region} (hShS : ∃ r₁ ∈ S, shaded r₁ = true)
    (hUnS : ∃ r₂ ∈ S, shaded r₂ = false) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 2 - S.card) := by
  rw [card_solvableWithoutPushing_eq hk G S, L.card_region_of_isKnotDiagram hKnot,
    card_unpushedNullPatterns_alternating_mixed hKnot hRed hSh hSign G hShS hUnS, Nat.div_one]

/-- For finite `2 ≤ k` and nonempty all-shaded `S`,
`|SolvableWithoutPushing G S| = k ^ (n + 1 - S.card)`. -/
theorem card_solvableWithoutPushing_alternating_shaded {k : ℕ} (hk : 2 ≤ k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L (k : ℕ∞))
    {S : Finset L.Region} (hS_ne : S.Nonempty) (hS_sh : ∀ r ∈ S, shaded r = true) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 1 - S.card) := by
  have hle : S.card ≤ n + 1 := card_le_add_one_of_all_shaded hKnot hSh hS_sh
  rw [card_solvableWithoutPushing_eq hk G S, L.card_region_of_isKnotDiagram hKnot,
    card_unpushedNullPatterns_alternating_shaded hk hKnot hRed hSh hSign G hS_ne hS_sh,
    show n + 2 - S.card = (n + 1 - S.card) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by omega)]

/-- For finite `2 ≤ k` and nonempty unshaded `S` sharing a common sign,
`|SolvableWithoutPushing G S| = k ^ (n + 1 - S.card)`. -/
theorem card_solvableWithoutPushing_alternating_unshaded_same_sign {k : ℕ} (hk : 2 ≤ k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L (k : ℕ∞))
    {S : Finset L.Region} (hS_ne : S.Nonempty) (hS_un : ∀ r ∈ S, shaded r = false)
    (hS_same : ∃ b₀ : Bool, ∀ r ∈ S, sign r = b₀) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 1 - S.card) := by
  have hle : S.card ≤ n + 1 := card_le_add_one_of_all_unshaded hKnot hSh hS_un
  rw [card_solvableWithoutPushing_eq hk G S, L.card_region_of_isKnotDiagram hKnot,
    card_unpushedNullPatterns_alternating_unshaded_same_sign hk hKnot hRed hSh hSign G hS_ne
      hS_un hS_same,
    show n + 2 - S.card = (n + 1 - S.card) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by omega)]

/-- For odd finite `2 ≤ k` and unshaded `S` containing opposite signs,
`|SolvableWithoutPushing G S| = k ^ (n + 2 - S.card)`. -/
theorem card_solvableWithoutPushing_alternating_unshaded_opp_odd {k : ℕ} (hk : 2 ≤ k)
    (hOdd : Odd k) (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (hSign : L.IsAlternatingSigning shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region} (hS_un : ∀ r ∈ S, shaded r = false)
    (hS_opp : ∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 2 - S.card) := by
  rw [card_solvableWithoutPushing_eq hk G S, L.card_region_of_isKnotDiagram hKnot,
    card_unpushedNullPatterns_alternating_unshaded_opp_odd hOdd hKnot hRed hSh hSign G
      hS_un hS_opp, Nat.div_one]

/-- Exact divisibility `2 ∣ k ^ (n + 2 - S.card)` for even `2 ≤ k` when `S` consists of unshaded
regions containing two regions of opposite sign. -/
theorem two_dvd_pow_of_alternating_unshaded_opp_even {k : ℕ} (hk : 2 ≤ k) (hEven : Even k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded false sign) (G : GameVersion L (k : ℕ∞))
    {S : Finset L.Region} (hS_un : ∀ r ∈ S, shaded r = false)
    (hS_opp : ∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) : 2 ∣ k ^ (n + 2 - S.card) := by
  have hdvd := dvd_pow_card_unpushedNullPatterns hk G S
  rwa [card_unpushedNullPatterns_alternating_unshaded_opp_even hk hEven hKnot hRed hSh hSign G
    hS_un hS_opp, L.card_region_of_isKnotDiagram hKnot] at hdvd

/-- For even finite `2 ≤ k` and unshaded `S` containing opposite signs,
`|SolvableWithoutPushing G S| = k ^ (n + 2 - S.card) / 2`. -/
theorem card_solvableWithoutPushing_alternating_unshaded_opp_even {k : ℕ} (hk : 2 ≤ k)
    (hEven : Even k) (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced)
    (hSh : L.IsCheckerboardShading shaded) (hSign : L.IsAlternatingSigning shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region} (hS_un : ∀ r ∈ S, shaded r = false)
    (hS_opp : ∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 2 - S.card) / 2 := by
  rw [card_solvableWithoutPushing_eq hk G S, L.card_region_of_isKnotDiagram hKnot,
    card_unpushedNullPatterns_alternating_unshaded_opp_even hk hEven hKnot hRed hSh hSign G
      hS_un hS_opp]

/-- Symmetric shaded-signing counting formulas for finite `2 ≤ k` when `shaded` carries an
alternating signing `L.IsAlternatingSigning shaded true sign`. -/
theorem card_solvableWithoutPushing_alternating_shaded_true_cases {k : ℕ} (hk : 2 ≤ k)
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (hSh : L.IsCheckerboardShading shaded)
    (hSign : L.IsAlternatingSigning shaded true sign) (G : GameVersion L (k : ℕ∞))
    (S : Finset L.Region) :
    ((∃ r₁ ∈ S, shaded r₁ = true) → (∃ r₂ ∈ S, shaded r₂ = false) →
      Nat.card (SolvableWithoutPushing G S) = k ^ (n + 2 - S.card)) ∧
    (S.Nonempty → (∀ r ∈ S, shaded r = false) →
      Nat.card (SolvableWithoutPushing G S) = k ^ (n + 1 - S.card)) ∧
    (S.Nonempty → (∀ r ∈ S, shaded r = true) → (∃ b₀ : Bool, ∀ r ∈ S, sign r = b₀) →
      Nat.card (SolvableWithoutPushing G S) = k ^ (n + 1 - S.card)) ∧
    (Odd k → (∀ r ∈ S, shaded r = true) → (∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) →
      Nat.card (SolvableWithoutPushing G S) = k ^ (n + 2 - S.card)) ∧
    (Even k → (∀ r ∈ S, shaded r = true) → (∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) →
      2 ∣ k ^ (n + 2 - S.card) ∧
      Nat.card (SolvableWithoutPushing G S) = k ^ (n + 2 - S.card) / 2) := by
  have hSign' := (L.isAlternatingSigning_flip_iff shaded true sign).mpr hSign
  refine ⟨fun ⟨r₁, hr₁S, hr₁⟩ ⟨r₂, hr₂S, hr₂⟩ ↦
    card_solvableWithoutPushing_alternating_mixed hk hKnot hRed hSh.flip hSign' G
      ⟨r₂, hr₂S, by simp [hr₂]⟩ ⟨r₁, hr₁S, by simp [hr₁]⟩,
    fun hne hun ↦ card_solvableWithoutPushing_alternating_shaded hk hKnot hRed hSh.flip hSign' G
      hne fun r hr ↦ by simp [hun r hr],
    fun hne hsh hsame ↦ card_solvableWithoutPushing_alternating_unshaded_same_sign hk hKnot hRed
      hSh.flip hSign' G hne (fun r hr ↦ by simp [hsh r hr]) hsame,
    fun hOdd hsh hopp ↦ card_solvableWithoutPushing_alternating_unshaded_opp_odd hk hOdd hKnot hRed
      hSh.flip hSign' G (fun r hr ↦ by simp [hsh r hr]) hopp,
    fun hEven hsh hopp ↦
      ⟨two_dvd_pow_of_alternating_unshaded_opp_even hk hEven hKnot hRed hSh.flip hSign' G
          (fun r hr ↦ by simp [hsh r hr]) hopp,
       card_solvableWithoutPushing_alternating_unshaded_opp_even hk hEven hKnot hRed hSh.flip
          hSign' G (fun r hr ↦ by simp [hsh r hr]) hopp⟩⟩

end AlternatingGameTheory

/-! ### Benchmark instantiation on the right-handed trefoil diagram -/

/-- Under `!trefoilShading`, the unshaded regions of `trefoilPlanarDiagram` are alternating. -/
theorem trefoilPlanarDiagram_isAlternatingShadingSubset_flip_false :
    trefoilPlanarDiagram.IsAlternatingShadingSubset (fun r ↦ !trefoilShading r) false :=
  (trefoilPlanarDiagram.isAlternatingShadingSubset_flip_iff trefoilShading true).mpr
    trefoilPlanarDiagram_isAlternatingShadingSubset_true

/-- Concrete benchmark over `ℤ` (`k = ⊤`) in the Ahara–Suzuki double-counting game on
`trefoilPlanarDiagram`: for any `!trefoilShading`-shaded `r₁` and `!trefoilShading`-unshaded `r₂`,
every integral color configuration has a unique solving pattern avoiding `r₁` and `r₂`, and such
region pairs exist. -/
theorem trefoilPlanarDiagram_existsUnique_solvingPattern_doubleCounting :
    (∀ (r₁ r₂ : trefoilPlanarDiagram.Region),
      (!trefoilShading r₁) = true → (!trefoilShading r₂) = false →
      ∀ c : ColorConfig trefoilPlanarDiagram ⊤,
        ∃! p : PushPattern trefoilPlanarDiagram ⊤,
          IsSolvingPattern (GameVersion.doubleCounting trefoilPlanarDiagram) c p ∧
            p r₁ = 0 ∧ p r₂ = 0) ∧
    (∃ r₁ r₂ : trefoilPlanarDiagram.Region,
      (!trefoilShading r₁) = true ∧ (!trefoilShading r₂) = false) := by
  refine ⟨fun r₁ r₂ hr₁ hr₂ c ↦
    existsUnique_solvingPattern_of_isAlternatingShadingSubset_false le_top
      trefoilPlanarDiagram_isKnotDiagram trefoilPlanarDiagram_isReduced
      trefoilPlanarDiagram_isCheckerboardShading.flip
      trefoilPlanarDiagram_isAlternatingShadingSubset_flip_false
      (GameVersion.doubleCounting trefoilPlanarDiagram) hr₁ hr₂ c, ?_⟩
  obtain ⟨r₁, r₂, _, hr₁, hr₂⟩ := exists_regionAdj_shaded_unshaded
    trefoilPlanarDiagram_isKnotDiagram trefoilPlanarDiagram_isCheckerboardShading.flip
  exact ⟨r₁, r₂, hr₁, hr₂⟩

end Papers.arxiv_2205_03200
