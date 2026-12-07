module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "Duality theory and
   characterizations of optimal solutions for a class of conic linear problems",
   arXiv:2211.02522 (v1), https://arxiv.org/abs/2211.02522. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02522.ConicSetup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Minimum-Norm Separation and Generalized Farkas Alternatives

This module formalizes the geometric separation results and non-closed cone Farkas alternatives of
Section 3 of `arXiv:2211.02522v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_02522.min_bilin_imp_variational`,
  `Papers.arxiv_2211_02522.variational_imp_min_bilin`,
  `Papers.arxiv_2211_02522.min_bilin_iff_variational`: variational inequality characterization of
  minimum attainment for a symmetric bilinear form on a shifted convex set.
- `Papers.arxiv_2211_02522.errata_lemma33_converse_counterexample`: counterexample on
  `EuclideanSpace ℝ (Fin 2)` showing that positive-definiteness on `C - b` alone does not suffice
  for the `(ii) ⇒ (i)` direction of Lemma 3.3 without nonnegativity on `C - C`.
- `Papers.arxiv_2211_02522.exists_strict_separating_of_min_bilin`: strict hyperplane separation
  of `b ∉ C` from a convex set `C` via a minimum-norm element `α = γ - b ∈ C - b`.
- `Papers.arxiv_2211_02522.farkas_first`, `Papers.arxiv_2211_02522.farkas_second`: first and
  second generalized Farkas alternatives without cone-closure hypotheses.
- `Papers.arxiv_2211_02522.AttainsMaxBilinOn`,
  `Papers.arxiv_2211_02522.attainsMinBilinOn_of_attainsMaxBilinOn`: maximum-attainment variant
  and its implication of minimum attainment on shifted cone images.

## Source correspondence

- `Lemma 3.3` (`arXiv:2211.02522v2`, `main.tex` lines 213–232): `min_bilin_imp_variational`,
  `variational_imp_min_bilin`, `min_bilin_iff_variational`,
  `errata_lemma33_converse_counterexample`.
- `Proposition 3.4` (`arXiv:2211.02522v2`, `main.tex` lines 233–242):
  `exists_strict_separating_of_min_bilin`.
- `Theorem 3.5` (`arXiv:2211.02522v2`, `main.tex` lines 244–267): `farkas_first_not_both`,
  `farkas_first`.
- `Theorem 3.6` (`arXiv:2211.02522v2`, `main.tex` lines 284–294): `farkas_second_not_both`,
  `farkas_second`.
- Conditions `(1.2)a–c` (`arXiv:2211.02522v2`, `main.tex` lines 137, 179):
  `AttainsMaxBilinOn`, `attainsMinBilinOn_of_attainsMaxBilinOn`.

## Formalization Notes

- In `Lemma 3.3` (`main.tex` lines 213–232), the forward implication `(i) ⇒ (ii)` holds for any
  symmetric bilinear form on a convex set `C` (which is the only direction used in
  `Proposition 3.4` and `Theorem 3.5`). However, the converse `(ii) ⇒ (i)` invokes `0 ≤ B (x - c)
  (x - c)` for `x, c ∈ C`, which requires nonnegativity on `C - C` rather than merely
  positive-definiteness on `C - b`; `errata_lemma33_converse_counterexample` exhibits an explicit
  indefinite symmetric bilinear form on `ℝ²` where `IsBilinPosDefOn B (C - b)` and `(ii)` hold
  while `(i)` fails. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2211_02522

section MinimumBilinSeparation

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

private lemma bilin_add_smul_self {B : LinearMap.BilinForm ℝ X} (hB : B.IsSymm) (u v : X)
    (t : ℝ) :
    B (u + t • v) (u + t • v) - B u u = 2 * t * B u v + t ^ 2 * B v v := by
  have huv : B v u = B u v := hB.eq v u
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, huv]
  ring

/-- If `c ∈ C` minimizes `z ↦ B z z` over `C - b` for a convex set `C` and symmetric bilinear form
`B`, then `0 ≤ B (c - b) (x - c)` for all `x ∈ C`. -/
theorem min_bilin_imp_variational {B : LinearMap.BilinForm ℝ X} (hB : B.IsSymm)
    {C : Set X} (hC : Convex ℝ C) {b c : X} (hc : c ∈ C)
    (hmin : ∀ z ∈ (fun x ↦ x - b) '' C, B (c - b) (c - b) ≤ B z z) :
    ∀ x ∈ C, 0 ≤ B (c - b) (x - c) := by
  intro x hx
  have hseq : ∀ n : ℕ, 0 ≤ 2 * B (c - b) (x - c) + (1 / ((n : ℝ) + 1)) * B (x - c) (x - c) := by
    intro n
    set t : ℝ := 1 / ((n : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hy_mem : (1 - t) • c + t • x ∈ C := hC hc hx (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
    have hy_eq : (1 - t) • c + t • x - b = (c - b) + t • (x - c) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hle := hmin _ ⟨(1 - t) • c + t • x, hy_mem, rfl⟩
    dsimp only at hle
    rw [hy_eq] at hle
    have hexp := bilin_add_smul_self hB (c - b) (x - c) t
    have hdiff : 0 ≤ t * (2 * B (c - b) (x - c) + t * B (x - c) (x - c)) := by linarith
    exact nonneg_of_mul_nonneg_right hdiff ht_pos
  have htend : Tendsto
      (fun n : ℕ ↦ 2 * B (c - b) (x - c) + (1 / ((n : ℝ) + 1)) * B (x - c) (x - c))
      atTop (𝓝 (2 * B (c - b) (x - c) + 0 * B (x - c) (x - c))) :=
    tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul tendsto_const_nhds)
  rw [zero_mul, add_zero] at htend
  have htwo : 0 ≤ 2 * B (c - b) (x - c) :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hseq
  linarith

/-- When `B` is symmetric and positive-semidefinite on `C - C`, the variational inequality
`∀ x ∈ C, 0 ≤ B (c - b) (x - c)` implies that `c - b` minimizes `z ↦ B z z` on `C - b`. -/
theorem variational_imp_min_bilin {B : LinearMap.BilinForm ℝ X} (hB : B.IsSymm)
    {C : Set X} (hpsd : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ B (x - y) (x - y)) {b c : X} (hc : c ∈ C)
    (hvar : ∀ x ∈ C, 0 ≤ B (c - b) (x - c)) :
    ∀ z ∈ (fun x ↦ x - b) '' C, B (c - b) (c - b) ≤ B z z := by
  rintro _ ⟨x, hx, rfl⟩
  have hdecomp : x - b = (c - b) + (1 : ℝ) • (x - c) := by rw [one_smul]; abel
  have hexp := bilin_add_smul_self hB (c - b) (x - c) 1
  rw [← hdecomp, mul_one, one_pow, one_mul] at hexp
  have h1 := hpsd x hx c hc
  have h2 := hvar x hx
  linarith

/-- Equivalence between quadratic minimum attainment on `C - b` and the variational inequality
`∀ x ∈ C, 0 ≤ B (c - b) (x - c)` when `C` is convex and `B` is symmetric and nonnegative on
`C - C`. -/
theorem min_bilin_iff_variational {B : LinearMap.BilinForm ℝ X} (hB : B.IsSymm)
    {C : Set X} (hC : Convex ℝ C) (hpsd : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ B (x - y) (x - y))
    {b c : X} (hc : c ∈ C) :
    (∀ z ∈ (fun x ↦ x - b) '' C, B (c - b) (c - b) ≤ B z z) ↔
      ∀ x ∈ C, 0 ≤ B (c - b) (x - c) :=
  ⟨min_bilin_imp_variational hB hC hc, variational_imp_min_bilin hB hpsd hc⟩

/-- If `C` is convex, `b ∉ C`, and `B` is symmetric, positive-definite on `C - b`, and attains a
minimum on `C - b`, then there exists `α ∈ C - b` strictly separating `b` from `C`
(`∀ x ∈ C, B α b < B α x`). -/
theorem exists_strict_separating_of_min_bilin {B : LinearMap.BilinForm ℝ X} (hB : B.IsSymm)
    {C : Set X} (hC : Convex ℝ C) {b : X} (hb : b ∉ C)
    (hpd : IsBilinPosDefOn B ((fun x ↦ x - b) '' C))
    (hmin : AttainsMinBilinOn B ((fun x ↦ x - b) '' C)) :
    ∃ α ∈ (fun x ↦ x - b) '' C, ∀ x ∈ C, B α b < B α x := by
  obtain ⟨z₀, ⟨γ, hγ, rfl⟩, hz₀⟩ := hmin
  refine ⟨γ - b, ⟨γ, hγ, rfl⟩, fun x hx ↦ ?_⟩
  have hne : γ - b ≠ 0 := sub_ne_zero.mpr fun h ↦ hb (h ▸ hγ)
  have hpos : 0 < B (γ - b) (γ - b) := hpd (γ - b) ⟨γ, hγ, rfl⟩ hne
  have hsub1 : B (γ - b) (γ - b) = B (γ - b) γ - B (γ - b) b := by
    rw [LinearMap.BilinForm.sub_right]
  have hvar : 0 ≤ B (γ - b) (x - γ) := min_bilin_imp_variational hB hC hγ hz₀ x hx
  have hsub2 : B (γ - b) (x - γ) = B (γ - b) x - B (γ - b) γ := by
    rw [LinearMap.BilinForm.sub_right]
  linarith

end MinimumBilinSeparation

section GeneralizedFarkas

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

private lemma nonneg_of_lt_nat_mul {a b : ℝ} (h : ∀ n : ℕ, a < ((n : ℝ) + 1) * b) :
    0 ≤ b := by
  by_contra hb
  push Not at hb
  obtain ⟨n, hn⟩ := exists_nat_gt (-a / (-b))
  have hnb : 0 < -b := neg_pos.mpr hb
  have h1 : -a < (n : ℝ) * (-b) := (div_lt_iff₀ hnb).mp hn
  have h2 : ((n : ℝ) + 1) * b ≤ a := by nlinarith
  exact (h n).not_ge h2

/-- Mutual exclusivity of the primal cone system `∃ x ∈ S, A x = b` and the homogeneous dual
separation system `∃ y, -A_adj y ∈ S^* ∧ B_Y y (-b) < 0`. -/
theorem farkas_first_not_both {S : PointedCone ℝ X}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y} :
    ¬ ((∃ x ∈ S, A x = b) ∧
      (∃ y : Y, -A_adj y ∈ posDualCone B_X (S : Set X) ∧ B_Y y (-b) < 0)) := by
  rintro ⟨⟨x, hxS, rfl⟩, ⟨y, hyS, hyb⟩⟩
  have h1 : 0 ≤ B_X (-A_adj y) x := hyS x hxS
  have h2 : B_X (-A_adj y) x = B_Y y (-A x) := by
    rw [LinearMap.BilinForm.neg_left, LinearMap.BilinForm.neg_right, hBX.eq, ← hadj x y, hBY.eq]
  linarith

/-- First generalized Farkas alternative without cone-closure hypotheses: if `B_Y` is positive
definite and attains a minimum on `coneImageShift A S b`, then exactly one of `∃ x ∈ S, A x = b`
or `∃ y : Y, -A_adj y ∈ S^* ∧ B_Y y (-b) < 0` holds. -/
theorem farkas_first {S : PointedCone ℝ X}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {b : Y}
    (hF2 : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hF3 : AttainsMinBilinOn B_Y (coneImageShift A (S : Set X) b)) :
    Xor (∃ x ∈ S, A x = b)
      (∃ y : Y, -A_adj y ∈ posDualCone B_X (S : Set X) ∧ B_Y y (-b) < 0) := by
  by_cases hI : ∃ x ∈ S, A x = b
  · exact Or.inl ⟨hI, fun hII ↦ farkas_first_not_both hBX hBY hadj ⟨hI, hII⟩⟩
  · refine Or.inr ⟨?_, hI⟩
    let C : Set Y := A '' (S : Set X)
    have hC_conv : Convex ℝ C := S.convex.linear_image A
    have hbC : b ∉ C := by rintro ⟨x, hx, rfl⟩; exact hI ⟨x, hx, rfl⟩
    have himg : (fun y ↦ y - b) '' C = coneImageShift A (S : Set X) b := by
      rw [coneImageShift_def, Set.image_image]
    rw [← himg] at hF2 hF3
    obtain ⟨α, _, hsep⟩ := exists_strict_separating_of_min_bilin hBY hC_conv hbC hF2 hF3
    refine ⟨-α, fun x hxS ↦ ?_, ?_⟩
    · have hlt : ∀ n : ℕ, B_Y α b < ((n : ℝ) + 1) * B_X (-A_adj (-α)) x := by
        intro n
        have hnx : ((n : ℝ) + 1) • x ∈ S := S.smul_mem (by positivity) hxS
        have hsep_n := hsep (A (((n : ℝ) + 1) • x)) ⟨((n : ℝ) + 1) • x, hnx, rfl⟩
        rw [map_smul, LinearMap.BilinForm.smul_right] at hsep_n
        have heq : B_Y α (A x) = B_X (-A_adj (-α)) x := by
          simp only [map_neg, neg_neg]
          rw [hBY.eq, hadj x α, hBX.eq]
        rwa [heq] at hsep_n
      exact nonneg_of_lt_nat_mul hlt
    · have hsep0 := hsep (A 0) ⟨0, S.zero_mem, rfl⟩
      rw [map_zero, LinearMap.BilinForm.zero_right] at hsep0
      simpa only [LinearMap.BilinForm.neg_left, LinearMap.BilinForm.neg_right, neg_neg] using hsep0

/-- Mutual exclusivity of the dual cone system `∃ y ∈ T, A_adj y = c` and the homogeneous primal
separation system `∃ x, A x ∈ T^* ∧ B_X x c < 0`. -/
theorem farkas_second_not_both {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {c : X} :
    ¬ ((∃ y ∈ T, A_adj y = c) ∧
      (∃ x : X, A x ∈ posDualCone B_Y (T : Set Y) ∧ B_X x c < 0)) := by
  rintro ⟨⟨y, hyT, rfl⟩, ⟨x, hxT, hxc⟩⟩
  have h1 : 0 ≤ B_Y (A x) y := hxT y hyT
  have h2 : B_Y (A x) y = B_X x (A_adj y) := hadj x y
  rw [hBX.eq x (A_adj y)] at hxc
  rw [hBX.eq x (A_adj y)] at h2
  linarith

/-- Second generalized Farkas alternative without cone-closure hypotheses: if `B_X` is positive
definite and attains a minimum on `coneImageShift A_adj T c`, then exactly one of
`∃ y ∈ T, A_adj y = c` or `∃ x : X, A x ∈ T^* ∧ B_X x c < 0` holds. -/
theorem farkas_second {T : PointedCone ℝ Y}
    {B_X : LinearMap.BilinForm ℝ X} {B_Y : LinearMap.BilinForm ℝ Y}
    (hBX : B_X.IsSymm) (hBY : B_Y.IsSymm)
    {A : X →ₗ[ℝ] Y} {A_adj : Y →ₗ[ℝ] X}
    (hadj : ∀ x y, B_Y (A x) y = B_X x (A_adj y)) {c : X}
    (hF2 : IsBilinPosDefOn B_X (coneImageShift A_adj (T : Set Y) c))
    (hF3 : AttainsMinBilinOn B_X (coneImageShift A_adj (T : Set Y) c)) :
    Xor (∃ y ∈ T, A_adj y = c)
      (∃ x : X, A x ∈ posDualCone B_Y (T : Set Y) ∧ B_X x c < 0) := by
  have hadj' : ∀ y x, B_X (A_adj y) x = B_Y y (A x) := fun y x ↦ by
    rw [hBX.eq, ← hadj x y, hBY.eq]
  rcases farkas_first hBY hBX hadj' hF2 hF3 with ⟨hI, _⟩ | ⟨⟨x, hxT, hxc⟩, hnotI⟩
  · exact Or.inl ⟨hI, fun hII ↦ farkas_second_not_both hBX hadj ⟨hI, hII⟩⟩
  · refine Or.inr ⟨⟨-x, ?_, ?_⟩, hnotI⟩
    · simpa only [map_neg, neg_neg] using hxT
    · simpa only [LinearMap.BilinForm.neg_left, LinearMap.BilinForm.neg_right, neg_neg] using hxc

/-- Maximum-attainment predicate: the quadratic functional `z ↦ B z z` attains a maximum on `K`. -/
def AttainsMaxBilinOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (K : Set E) : Prop :=
  ∃ z₀ ∈ K, ∀ z ∈ K, B z z ≤ B z₀ z₀

/-- Defining formula for `AttainsMaxBilinOn`. -/
lemma attainsMaxBilinOn_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (K : Set E) :
    AttainsMaxBilinOn B K = (∃ z₀ ∈ K, ∀ z ∈ K, B z z ≤ B z₀ z₀) := rfl

/-- Characterization of `AttainsMaxBilinOn`. -/
@[simp, grind =]
lemma attainsMaxBilinOn_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : LinearMap.BilinForm ℝ E} {K : Set E} :
    AttainsMaxBilinOn B K ↔ ∃ z₀ ∈ K, ∀ z ∈ K, B z z ≤ B z₀ z₀ := .rfl

/-- If `B_Y` is symmetric, positive-definite on `coneImageShift A S b`, and attains a maximum on
`coneImageShift A S b`, then `B_Y` also attains a minimum on `coneImageShift A S b`. -/
theorem attainsMinBilinOn_of_attainsMaxBilinOn {S : PointedCone ℝ X}
    {B_Y : LinearMap.BilinForm ℝ Y} (hBY : B_Y.IsSymm) (A : X →ₗ[ℝ] Y) (b : Y)
    (hF2 : IsBilinPosDefOn B_Y (coneImageShift A (S : Set X) b))
    (hmax : AttainsMaxBilinOn B_Y (coneImageShift A (S : Set X) b)) :
    AttainsMinBilinOn B_Y (coneImageShift A (S : Set X) b) := by
  by_cases hno : ∃ x ∈ S, A x = b
  · obtain ⟨x₀, hx₀S, hAx₀⟩ := hno
    refine ⟨0, ⟨x₀, hx₀S, sub_eq_zero.mpr hAx₀⟩, fun z hz ↦ ?_⟩
    rw [LinearMap.BilinForm.zero_left]
    by_cases hz0 : z = 0
    · rw [hz0, LinearMap.BilinForm.zero_left]
    · exact (hF2 z hz hz0).le
  obtain ⟨z₀, _, hz₀⟩ := hmax
  set M : ℝ := B_Y z₀ z₀
  refine ⟨-b, ⟨0, S.zero_mem, by simp⟩, fun z hz ↦ ?_⟩
  rcases hz with ⟨x, hxS, rfl⟩
  set p : ℝ := B_Y (A x) (A x)
  set q : ℝ := B_Y (A x) b
  set r : ℝ := B_Y b b
  have hquad : ∀ t : ℝ, 0 ≤ t → 0 < p * t ^ 2 - 2 * q * t + r ∧
      p * t ^ 2 - 2 * q * t + r ≤ M := by
    intro t ht
    have hmem : t • A x - b ∈ coneImageShift A (S : Set X) b :=
      ⟨t • x, S.smul_mem ht hxS, by dsimp only; rw [map_smul]⟩
    have hne : t • A x - b ≠ 0 := by
      intro h0
      exact hno ⟨t • x, S.smul_mem ht hxS, sub_eq_zero.mp (map_smul A t x ▸ h0)⟩
    have heval : B_Y (t • A x - b) (t • A x - b) = p * t ^ 2 - 2 * q * t + r := by
      have hsym : B_Y b (A x) = q := hBY.eq b (A x)
      simp only [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hsym, p, q, r]
      ring
    rw [← heval]
    exact ⟨hF2 _ hmem hne, hz₀ _ hmem⟩
  have hp : p = 0 := by
    rcases lt_trichotomy p 0 with hp_neg | hp0 | hp_pos
    · set t : ℝ := max 1 ((2 * |q| + |r| + 1) / (-p))
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have h1 := (hquad t ht_pos.le).1
      have ht_ge : (2 * |q| + |r| + 1) / (-p) ≤ t := le_max_right _ _
      have h2 : 2 * |q| + |r| + 1 ≤ (-p) * t := (div_le_iff₀' (neg_pos.mpr hp_neg)).mp ht_ge
      have hmul1 : t * (2 * |q| + |r| + 1) ≤ t * ((-p) * t) :=
        mul_le_mul_of_nonneg_left h2 ht_pos.le
      have hdist : t * (2 * |q| + |r| + 1) = 2 * (t * |q|) + t * |r| + t := by ring
      have hrn : r ≤ |r| := le_abs_self r
      have hr_mul : |r| ≤ t * |r| := le_mul_of_one_le_left (abs_nonneg r) ht1
      have hq_mul : t * (-q) ≤ t * |q| := mul_le_mul_of_nonneg_left (neg_le_abs q) ht_pos.le
      have hsq : p * t ^ 2 = -(t * ((-p) * t)) := by ring
      have hq2 : -2 * q * t = 2 * (t * (-q)) := by ring
      linarith
    · exact hp0
    · set t : ℝ := max 1 ((2 * |q| + |M - r| + 1) / p)
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have h1 := (hquad t ht_pos.le).2
      have ht_ge : (2 * |q| + |M - r| + 1) / p ≤ t := le_max_right _ _
      have h2 : 2 * |q| + |M - r| + 1 ≤ p * t := (div_le_iff₀' hp_pos).mp ht_ge
      have hmul1 : t * (2 * |q| + |M - r| + 1) ≤ t * (p * t) :=
        mul_le_mul_of_nonneg_left h2 ht_pos.le
      have hdist : t * (2 * |q| + |M - r| + 1) = 2 * (t * |q|) + t * |M - r| + t := by ring
      have hMrn : M - r ≤ |M - r| := le_abs_self (M - r)
      have hMr_mul : |M - r| ≤ t * |M - r| := le_mul_of_one_le_left (abs_nonneg (M - r)) ht1
      have hq_mul : t * q ≤ t * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) ht_pos.le
      have hsq : p * t ^ 2 = t * (p * t) := by ring
      have hq2 : -2 * q * t = -(2 * (t * q)) := by ring
      linarith
  have hq : q = 0 := by
    rcases lt_trichotomy q 0 with hq_neg | hq0 | hq_pos
    · obtain ⟨n, hn⟩ := exists_nat_gt ((M - r) / (-2 * q))
      have ht_nonneg : 0 ≤ max (n : ℝ) 0 := le_max_right _ _
      have h1 := (hquad (max (n : ℝ) 0) ht_nonneg).2
      have h2 : M - r < (n : ℝ) * (-2 * q) := (div_lt_iff₀ (by linarith)).mp hn
      have hn_le : (n : ℝ) ≤ max (n : ℝ) 0 := le_max_left _ _
      rw [hp, zero_mul, zero_sub] at h1
      nlinarith
    · exact hq0
    · obtain ⟨n, hn⟩ := exists_nat_gt (r / (2 * q))
      have ht_nonneg : 0 ≤ max (n : ℝ) 0 := le_max_right _ _
      have h1 := (hquad (max (n : ℝ) 0) ht_nonneg).1
      have h2 : r < (n : ℝ) * (2 * q) := (div_lt_iff₀ (by linarith)).mp hn
      have hn_le : (n : ℝ) ≤ max (n : ℝ) 0 := le_max_left _ _
      rw [hp, zero_mul, zero_sub] at h1
      nlinarith
  have heval1 : B_Y (A x - b) (A x - b) = r := by
    have hsym : B_Y b (A x) = q := hBY.eq b (A x)
    simp only [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right, hsym]
    dsimp only [p, q, r] at hp hq ⊢
    rw [hp, hq]
    ring
  have heval0 : B_Y (-b) (-b) = r := by simp [r]
  rw [heval0, heval1]

end GeneralizedFarkas

section Lemma33Counterexample

/-- Counterexample showing that positive-definiteness of a symmetric bilinear form `B` on `C - b`
(`b ∉ C`) for a convex set `C ⊆ ℝ²` does not suffice for the converse variational implication
`(∀ x ∈ C, 0 ≤ B (c - b) (x - c)) → (∀ z ∈ C - b, B (c - b) (c - b) ≤ B z z)`: for
`B u v = u 0 * v 0 - u 1 * v 1`, `C = {x | x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / 2}`, `b = 0`, and
`c = (1, 0) ∈ C`, `B` is strictly positive on `C - b` and `B (c - b) (x - c) = 0` for all `x ∈ C`,
yet `B ((1, 1 / 2) - b) ((1, 1 / 2) - b) = 3 / 4 < 1 = B (c - b) (c - b)`. -/
theorem errata_lemma33_converse_counterexample :
    ∃ (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)))
      (C : Set (EuclideanSpace ℝ (Fin 2))) (b c : EuclideanSpace ℝ (Fin 2)),
      B.IsSymm ∧ Convex ℝ C ∧ b ∉ C ∧ c ∈ C ∧
      IsBilinPosDefOn B ((fun x ↦ x - b) '' C) ∧
      (∀ x ∈ C, 0 ≤ B (c - b) (x - c)) ∧
      ¬ (∀ z ∈ (fun x ↦ x - b) '' C, B (c - b) (c - b) ≤ B z z) := by
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ u 0 * v 0 - u 1 * v 1
          map_add' := fun v w ↦ by simp; ring
          map_smul' := fun r v ↦ by simp; ring }
      map_add' := fun u₁ u₂ ↦ by ext v; simp; ring
      map_smul' := fun r u ↦ by ext v; simp; ring }
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / 2}
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨B, C, b, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun u v ↦ by simp only [B, LinearMap.coe_mk, AddHom.coe_mk]; ring⟩
  · rintro x ⟨hx0, hx1_lo, hx1_hi⟩ y ⟨hy0, hy1_lo, hy1_hi⟩ a d ha hd had
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, hy0]; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
  · rintro ⟨h0, _, _⟩
    simp [b] at h0
  · refine ⟨by simp [c], by simp [c], by simp [c]⟩
  · rintro _ ⟨x, ⟨hx0, hx1_lo, hx1_hi⟩, rfl⟩ _
    simp only [b, sub_zero, B, LinearMap.coe_mk, AddHom.coe_mk, hx0]
    nlinarith
  · rintro x ⟨hx0, _, _⟩
    simp [B, b, c, hx0]
  · intro hmin
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    have hx₁C : x₁ ∈ C := ⟨by simp [x₁], by simp [x₁], by simp [x₁]⟩
    have hle := hmin (x₁ - b) ⟨x₁, hx₁C, rfl⟩
    simp only [B, b, c, x₁, sub_zero, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle

end Lemma33Counterexample

end Papers.arxiv_2211_02522
