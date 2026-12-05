module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarek Kędra, "On Lipschitz functions on
   groups equipped with conjugation-invariant norms", arXiv:2204.09373,
   https://arxiv.org/abs/2204.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09373.AsymptoticCone
public import Papers.arxiv_2204_09373.Defs
public import Papers.arxiv_2204_09373.Homogenisation

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasimorphisms and Homomorphisms on Asymptotic Cones

Formalization of Propositions  and , Example , and
Examples  (1D abelian cone and commutator-length cone) from Jarek Kędra,
*On Lipschitz functions on groups equipped with conjugation-invariant norms* (`arXiv:2204.09373`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09373.evenLinearMap`,
  `refutation_coneMap_wellDefined_of_normLipschitz_only`: counterexample showing that
  `|f g| ≤ C ‖g‖` alone does not guarantee well-definedness of `F_ω[g_n] = lim_ω f(g_n) / n` on
  `AsymptoticCone`.
* `Papers.arxiv_2204_09373.conePreMap`, `coneInducedMap`,
  `conePreMap_eq_of_coneMk_eq_of_isPartialQuasimorphism`,
  `conePreMap_eq_of_coneMk_eq_of_sublinear`, `proposition_Fomega_part1_pqm`,
  `proposition_Fomega_part1_homogeneous`, `proposition_Fomega_part2_hom`,
  `proposition_Fomega_part3_comp_eta`: well-definedness and all three parts of
  Proposition .
* `Papers.arxiv_2204_09373.proposition_F_f_isPartialQuasimorphism_of_biInvariantMetric`,
  `proposition_F_f_isPartialQuasimorphism`: Proposition , showing that `F ∘ η` is
  a partial quasimorphism whenever `F : Cone_ω(G) → ℝ` is Lipschitz with `F 1 = 0`.
* `Papers.arxiv_2204_09373.commutatorLengthMetricSpace`,
  `commutatorLength_isBiInvariantMetric`, `example_acone_commutatorLength_abelian`,
  `example_commutatorLength_cone_hom_isQuasimorphism`, `aconeIntEquiv`,
  `example_acone_int_isometry`: commutator-length asymptotic cone, abelianness
  (Example (5)), Example , and the 1D isometric isomorphism
  `Cone_ω(ℤ) ≃ᵢ ℝ` (Example (1)).

## Source correspondence

Source: `2023-08-03-lqm-lipschitz.tex` (`arXiv:2204.09373`).

* Section 1 & Section 3 (L283–307, L687–700): `evenLinearMap`,
  `refutation_coneMap_wellDefined_of_normLipschitz_only`, `conePreMap`, `coneInducedMap`,
  `proposition_Fomega_part1_pqm`, `proposition_Fomega_part1_homogeneous`,
  `proposition_Fomega_part2_hom`, `proposition_Fomega_part3_comp_eta`.
* Proposition  (L309–313, L703–729):
  `proposition_F_f_isPartialQuasimorphism_of_biInvariantMetric`,
  `proposition_F_f_isPartialQuasimorphism`.
* Example  (L320–326): `example_commutatorLength_cone_hom_isQuasimorphism`.
* Example  (L442–479): `example_acone_int_isometry` (Item 1) and
  `example_acone_commutatorLength_abelian` (Item 5).

## Formalization notes

* Before Proposition  (`2023-08-03-lqm-lipschitz.tex:288-293`), the paper
  defines `F_ω[g_n] = lim_ω f(g_n) / n` under the sole hypothesis `|f(g)| ≤ C ‖g‖`, which does
  not ensure independence of the representative
  (`refutation_coneMap_wellDefined_of_normLipschitz_only` via `evenLinearMap`). Well-definedness
  holds under the exact hypotheses of Items 1 and 2 of Proposition
  (`conePreMap_eq_of_coneMk_eq_of_isPartialQuasimorphism` and
  `conePreMap_eq_of_coneMk_eq_of_sublinear`).
-/

public section

open Filter Set
open scoped Topology commutatorElement

namespace Papers.arxiv_2204_09373

/-! ### 1. Proposition  and well-definedness counterexample -/

section PropositionFomega

/-- Function on `Multiplicative ℤ` equal to `k` on even integers `k` and `0` on odd integers;
satisfies `|f g| ≤ ‖g‖` yet fails to descend to `AsymptoticCone`. -/
def evenLinearMap (x : Multiplicative ℤ) : ℝ :=
  if Even (Multiplicative.toAdd x) then ((Multiplicative.toAdd x : ℤ) : ℝ) else 0

/-- Definitional unfolding of `evenLinearMap`. -/
theorem evenLinearMap_def (x : Multiplicative ℤ) :
    evenLinearMap x =
      if Even (Multiplicative.toAdd x) then ((Multiplicative.toAdd x : ℤ) : ℝ) else 0 := by
  rfl

/-- Counterexample: `|f g| ≤ C ‖g‖` alone does not imply well-definedness of
`[g_n] ↦ lim_ω f(g_n) / n` on `AsymptoticCone`. -/
theorem refutation_coneMap_wellDefined_of_normLipschitz_only
    (ω : Ultrafilter ℕ) (hω : ω.IsFree) :
    IsNormLipschitz (biInvariantNorm (G := Multiplicative ℤ)) evenLinearMap ∧
      ∃ x y :
        linearGrowthSubgroup isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric,
        coneMk isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric ω hω x =
          coneMk isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric ω hω y ∧
        (ω : Filter ℕ).limUnder (fun n : ℕ ↦ evenLinearMap (x.1 n) / (n : ℝ)) ≠
          (ω : Filter ℕ).limUnder (fun n : ℕ ↦ evenLinearMap (y.1 n) / (n : ℝ)) := by
  let hbi := isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric
  refine ⟨isNormLipschitz_iff.mpr ⟨1, zero_lt_one, fun g ↦ ?_⟩, ?_⟩
  · rw [one_mul, biInvariantNorm_multiplicative_int, evenLinearMap_def]
    split_ifs <;> simp
  · let x : linearGrowthSubgroup hbi :=
      ⟨fun n ↦ Multiplicative.ofAdd (2 * (n : ℤ)),
        mem_linearGrowthSubgroup_iff.mpr ⟨2, by norm_num, fun n _ ↦ by
          rw [biInvariantNorm_multiplicative_int, toAdd_ofAdd]; push_cast
          rw [abs_of_nonneg (by positivity)]⟩⟩
    let y : linearGrowthSubgroup hbi :=
      ⟨fun n ↦ Multiplicative.ofAdd (2 * (n : ℤ) + 1),
        mem_linearGrowthSubgroup_iff.mpr ⟨3, by norm_num, fun n hn ↦ by
          rw [biInvariantNorm_multiplicative_int, toAdd_ofAdd]; push_cast
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          rw [abs_of_nonneg (by positivity)]; linarith⟩⟩
    refine ⟨x, y, ?_, ?_⟩
    · rw [coneMk_eq_coneMk_iff, conePreNorm_def]
      have hfun : (fun n : ℕ ↦ biInvariantNorm ((x * y⁻¹).1 n) / (n : ℝ)) =
          fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) := by
        ext n; change biInvariantNorm (x.1 n * (y.1 n)⁻¹) / (n : ℝ) = _
        rw [biInvariantNorm_multiplicative_int, toAdd_mul, toAdd_inv]
        simp only [x, y, toAdd_ofAdd]
        rw [show 2 * (n : ℤ) + -(2 * (n : ℤ) + 1) = -1 by ring]; norm_num
      rw [hfun]
      exact (tendsto_one_div_atTop_nhds_zero_nat.mono_left hω.le_atTop).limUnder_eq
    · have hlimx : (ω : Filter ℕ).limUnder (fun n : ℕ ↦ evenLinearMap (x.1 n) / (n : ℝ)) = 2 := by
        refine (tendsto_const_nhds.congr' ?_).limUnder_eq
        filter_upwards [hω.le_atTop (Filter.eventually_ge_atTop 1)] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
        have hev : Even (Multiplicative.toAdd (x.1 n)) := ⟨(n : ℤ), by simp [x]; ring⟩
        rw [evenLinearMap_def, ite_eq_left_iff.mpr fun h ↦ absurd hev h]
        simp only [x, toAdd_ofAdd]; push_cast; field_simp
      have hlimy : (ω : Filter ℕ).limUnder (fun n : ℕ ↦ evenLinearMap (y.1 n) / (n : ℝ)) = 0 := by
        have hfun : (fun n : ℕ ↦ evenLinearMap (y.1 n) / (n : ℝ)) = fun _ ↦ (0 : ℝ) := by
          ext n
          have hodd : ¬ Even (Multiplicative.toAdd (y.1 n)) := by
            simp only [y, toAdd_ofAdd, Even]; rintro ⟨k, hk⟩; omega
          simp [evenLinearMap_def, hodd]
        rw [hfun]; exact tendsto_const_nhds.limUnder_eq
      rw [hlimx, hlimy]; norm_num

variable {G : Type*} [Group G] [MetricSpace G]

/-- Pre-descent ultralimit `lim_ω f(x_n) / n` on `linearGrowthSubgroup`. -/
noncomputable def conePreMap (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ) (f : G → ℝ)
    (x : linearGrowthSubgroup hbi) : ℝ :=
  (ω : Filter ℕ).limUnder (fun n : ℕ ↦ f (x.1 n) / (n : ℝ))

/-- Definitional unfolding of `conePreMap`. -/
theorem conePreMap_def (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ) (f : G → ℝ)
    (x : linearGrowthSubgroup hbi) :
    conePreMap hbi ω f x = (ω : Filter ℕ).limUnder (fun n : ℕ ↦ f (x.1 n) / (n : ℝ)) := by
  rfl

/-- Boundedness of `n ↦ f(x_n) / n` when `f` is norm-Lipschitz and `x` has linear growth. -/
theorem conePreMap_isBounded (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    (hf_norm : IsNormLipschitz (biInvariantNorm (G := G)) f) (x : linearGrowthSubgroup hbi) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ f (x.1 n) / (n : ℝ)) := by
  obtain ⟨Cf, hCf, hf⟩ := isNormLipschitz_iff.mp hf_norm
  obtain ⟨Cx, hCx, hx⟩ := mem_linearGrowthSubgroup_iff.mp x.2
  refine Bornology.isBounded_range_of_forall_norm_le_of_ge (N := 1) (M := Cf * Cx) fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  nlinarith [hf (x.1 n), hx n hn]

/-- Convergence of `n ↦ f(x_n) / n` along `ω` to `conePreMap hbi ω f x`. -/
theorem tendsto_conePreMap (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ) {f : G → ℝ}
    (hf_norm : IsNormLipschitz (biInvariantNorm (G := G)) f) (x : linearGrowthSubgroup hbi) :
    Tendsto (fun n : ℕ ↦ f (x.1 n) / (n : ℝ)) (ω : Filter ℕ) (𝓝 (conePreMap hbi ω f x)) :=
  (conePreMap_isBounded hbi hf_norm x).tendsto_limUnder_ultrafilter ω

/-- Descent invariance of `conePreMap` for norm-Lipschitz partial quasimorphisms. -/
theorem conePreMap_eq_of_coneMk_eq_of_isPartialQuasimorphism (hbi : IsBiInvariantMetric G)
    (ω : Ultrafilter ℕ) (hω : ω.IsFree) {f : G → ℝ}
    (hf_norm : IsNormLipschitz (biInvariantNorm (G := G)) f)
    (hf_pqm : Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) f)
    (x y : linearGrowthSubgroup hbi) (hxy : coneMk hbi ω hω x = coneMk hbi ω hω y) :
    conePreMap hbi ω f x = conePreMap hbi ω f y := by
  obtain ⟨C, hC, hf⟩ := isNormLipschitz_iff.mp hf_norm
  obtain ⟨D, hD, hpqm⟩ := Group.isPartialQuasimorphism_iff.mp hf_pqm
  let k : linearGrowthSubgroup hbi := x * y⁻¹
  have hk0 : conePreNorm hbi ω k = 0 := coneMk_eq_coneMk_iff.mp hxy
  have hle : |conePreMap hbi ω f x - conePreMap hbi ω f y| ≤ (D + C) * conePreNorm hbi ω k := by
    refine le_of_tendsto_of_tendsto
      ((tendsto_conePreMap hbi ω hf_norm x).sub (tendsto_conePreMap hbi ω hf_norm y)).abs
      (tendsto_const_nhds.mul (conePreNorm_tendsto hbi ω k)) ?_
    filter_upwards [hω.le_atTop (Filter.eventually_ge_atTop 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hmul : k.1 n * y.1 n = x.1 n := by
      change (x.1 n * (y.1 n)⁻¹) * y.1 n = x.1 n; group
    have htri : |f (x.1 n) - f (y.1 n)| ≤
        |f (k.1 n * y.1 n) - f (k.1 n) - f (y.1 n)| + |f (k.1 n)| := by
      rw [hmul]; simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        abs_add_le (f (x.1 n) - f (k.1 n) - f (y.1 n)) (f (k.1 n))
    rw [← sub_div, abs_div, abs_of_pos hn_pos, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    nlinarith [hpqm (k.1 n) (y.1 n),
      min_le_left (biInvariantNorm (k.1 n)) (biInvariantNorm (y.1 n)), hf (k.1 n)]
  rw [hk0, mul_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

private theorem eventually_min_phi_linear_div_nat_le {φ : ℝ → ℝ}
    (hφ_lim : Tendsto (fun t : ℝ ↦ φ t / t) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) {u : ℕ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hu_lin : ∀ n : ℕ, 1 ≤ n → u n ≤ M * (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, min (φ (u n)) (2 * C * u n) / (n : ℝ) ≤ ε := by
  have hδ : 0 < ε / (M + 1) := div_pos hε (by linarith)
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hφ_lim) (ε / (M + 1)) hδ
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let B : ℝ := 2 * C * R
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (B / ε) + 1))] with n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  rw [div_le_iff₀ hn_pos]
  rcases le_or_gt (u n) R with hle | hgt
  · have hlin : min (φ (u n)) (2 * C * u n) ≤ B :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hle (by linarith))
    have hBn : B / ε ≤ (n : ℝ) :=
      (Nat.le_ceil (B / ε)).trans
        (by exact_mod_cast (by have := (le_max_right 1 _).trans hn; omega))
    have hmul : B ≤ ε * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hBn hε.le; field_simp at this ⊢; linarith
    exact hlin.trans hmul
  · have hu_pos : 0 < u n := hR_pos.trans hgt
    have hlt := hR₀ (u n) ((le_max_left R₀ 1).trans hgt.le)
    rw [Real.dist_eq, sub_zero] at hlt
    have hφu : φ (u n) ≤ (ε / (M + 1)) * u n :=
      (div_le_iff₀ hu_pos).mp ((le_abs_self _).trans hlt.le)
    have hM_le : (ε / (M + 1)) * M ≤ ε := by
      have := mul_le_mul_of_nonneg_left (show M ≤ M + 1 by linarith) hδ.le
      rw [div_mul_cancel₀ _ (by linarith)] at this; exact this
    calc min (φ (u n)) (2 * C * u n) ≤ φ (u n) := min_le_left _ _
      _ ≤ (ε / (M + 1)) * u n := hφu
      _ ≤ (ε / (M + 1)) * (M * (n : ℝ)) := mul_le_mul_of_nonneg_left (hu_lin n hn1) hδ.le
      _ = ((ε / (M + 1)) * M) * (n : ℝ) := by ring
      _ ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_right hM_le hn_pos.le

private theorem abs_coboundary_le_min_phi (hbi : IsBiInvariantMetric G) {f : G → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ g : G, |f g| ≤ C * biInvariantNorm g) {φ : ℝ → ℝ}
    (hφ : ∀ g h : G, |f g - f (g * h) + f h| ≤ φ (biInvariantNorm g + biInvariantNorm h))
    (g h : G) :
    |f g - f (g * h) + f h| ≤
      min (φ (biInvariantNorm g + biInvariantNorm h))
        (2 * C * (biInvariantNorm g + biInvariantNorm h)) := by
  refine le_min (hφ g h) ?_
  have h1 : |f g - f (g * h) + f h| ≤ |f g| + |f (g * h)| + |f h| := by
    have htri := abs_add_le (f g - f (g * h)) (f h)
    have hsub := abs_sub (f g) (f (g * h))
    linarith
  have hmul : biInvariantNorm (g * h) ≤ biInvariantNorm g + biInvariantNorm h :=
    hbi.norm_mul_le g h
  nlinarith [hf g, hf (g * h), hf h]

/-- Descent invariance of `conePreMap` under a sublinear defect bound
`|f g - f (g * h) + f h| ≤ φ (‖g‖ + ‖h‖)` with `φ t / t → 0`. -/
theorem conePreMap_eq_of_coneMk_eq_of_sublinear (hbi : IsBiInvariantMetric G)
    (ω : Ultrafilter ℕ) (hω : ω.IsFree) {f : G → ℝ}
    (hf_norm : IsNormLipschitz (biInvariantNorm (G := G)) f) {φ : ℝ → ℝ}
    (hφ_lim : Tendsto (fun t : ℝ ↦ φ t / t) atTop (𝓝 0))
    (hφ : ∀ g h : G, |f g - f (g * h) + f h| ≤ φ (biInvariantNorm g + biInvariantNorm h))
    (x y : linearGrowthSubgroup hbi) (hxy : coneMk hbi ω hω x = coneMk hbi ω hω y) :
    conePreMap hbi ω f x = conePreMap hbi ω f y := by
  obtain ⟨C, hC, hf⟩ := isNormLipschitz_iff.mp hf_norm
  let k : linearGrowthSubgroup hbi := x * y⁻¹
  have hk0 : conePreNorm hbi ω k = 0 := coneMk_eq_coneMk_iff.mp hxy
  obtain ⟨Ck, hCk, hklin⟩ := mem_linearGrowthSubgroup_iff.mp k.2
  obtain ⟨Cy, hCy, hylin⟩ := mem_linearGrowthSubgroup_iff.mp y.2
  have hle_eps : ∀ ε : ℝ, 0 < ε → |conePreMap hbi ω f x - conePreMap hbi ω f y| ≤ ε := by
    intro ε hε
    have hφ_ev := eventually_min_phi_linear_div_nat_le hφ_lim hC.le
      (u := fun n ↦ biInvariantNorm (k.1 n) + biInvariantNorm (y.1 n))
      (add_nonneg hCk hCy) (fun n hn ↦ by linarith [hklin n hn, hylin n hn]) hε
    have hbound : |conePreMap hbi ω f x - conePreMap hbi ω f y| ≤
        ε + C * conePreNorm hbi ω k := by
      refine le_of_tendsto_of_tendsto
        ((tendsto_conePreMap hbi ω hf_norm x).sub (tendsto_conePreMap hbi ω hf_norm y)).abs
        (tendsto_const_nhds.add (tendsto_const_nhds.mul (conePreNorm_tendsto hbi ω k))) ?_
      filter_upwards [hω.le_atTop hφ_ev, hω.le_atTop (Filter.eventually_ge_atTop 1)] with n hφn hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hmul : k.1 n * y.1 n = x.1 n := by
        change (x.1 n * (y.1 n)⁻¹) * y.1 n = x.1 n; group
      have htri : |f (x.1 n) - f (y.1 n)| ≤
          |f (k.1 n) - f (k.1 n * y.1 n) + f (y.1 n)| + |f (k.1 n)| := by
        rw [hmul, show f (x.1 n) - f (y.1 n) =
          -(f (k.1 n) - f (x.1 n) + f (y.1 n)) + f (k.1 n) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      have hstep := htri.trans (add_le_add
        (abs_coboundary_le_min_phi hbi hC.le hf hφ (k.1 n) (y.1 n)) (hf (k.1 n)))
      rw [← sub_div, abs_div, abs_of_pos hn_pos]
      exact ((div_le_div_of_nonneg_right hstep hn_pos.le).trans_eq
        (by rw [add_div, mul_div_assoc])).trans (add_le_add hφn le_rfl)
    simpa [hk0] using hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle_eps ε hε))

/-- Induced map `F_ω : Cone_ω(G, d) → ℝ` defined by `F_ω[g_n] = lim_ω f(g_n) / n` whenever
`conePreMap` is invariant on equivalence classes in `AsymptoticCone`. -/
noncomputable def coneInducedMap (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ) (hω : ω.IsFree)
    (f : G → ℝ)
    (hinv : ∀ x y : linearGrowthSubgroup hbi,
      coneMk hbi ω hω x = coneMk hbi ω hω y → conePreMap hbi ω f x = conePreMap hbi ω f y) :
    AsymptoticCone hbi ω hω → ℝ :=
  coneInd (conePreMap hbi ω f) fun x y h ↦ hinv x y (coneMk_eq_coneMk_iff.mpr h)

/-- Definitional unfolding of `coneInducedMap`. -/
theorem coneInducedMap_def (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ) (hω : ω.IsFree)
    (f : G → ℝ)
    (hinv : ∀ x y : linearGrowthSubgroup hbi,
      coneMk hbi ω hω x = coneMk hbi ω hω y → conePreMap hbi ω f x = conePreMap hbi ω f y) :
    coneInducedMap hbi ω hω f hinv =
      coneInd (conePreMap hbi ω f) fun x y h ↦ hinv x y (coneMk_eq_coneMk_iff.mpr h) := by
  rfl

/-- Evaluation of `coneInducedMap` on a representative `coneMk x`. -/
@[simp]
theorem coneInducedMap_coneMk (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ) (hω : ω.IsFree)
    (f : G → ℝ)
    (hinv : ∀ x y : linearGrowthSubgroup hbi,
      coneMk hbi ω hω x = coneMk hbi ω hω y → conePreMap hbi ω f x = conePreMap hbi ω f y)
    (x : linearGrowthSubgroup hbi) :
    coneInducedMap hbi ω hω f hinv (coneMk hbi ω hω x) = conePreMap hbi ω f x := by
  rw [coneInducedMap_def, coneInd_coneMk]

/-- Proposition  (Item 1, partial quasimorphism): if `f` is norm-Lipschitz and
a partial quasimorphism on `G`, then `F_ω` is a partial quasimorphism on `Cone_ω(G, d)`. -/
theorem proposition_Fomega_part1_pqm (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ)
    (hω : ω.IsFree) {f : G → ℝ} (hf_norm : IsNormLipschitz (biInvariantNorm (G := G)) f)
    (hf_pqm : Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) f) :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := AsymptoticCone hbi ω hω))
      (coneInducedMap hbi ω hω f
        (conePreMap_eq_of_coneMk_eq_of_isPartialQuasimorphism hbi ω hω hf_norm hf_pqm)) := by
  obtain ⟨D, hD, hpqm⟩ := Group.isPartialQuasimorphism_iff.mp hf_pqm
  rw [Group.isPartialQuasimorphism_iff]
  refine ⟨D, hD, fun u v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := coneMk_surjective hbi ω hω u
  obtain ⟨y, rfl⟩ := coneMk_surjective hbi ω hω v
  rw [← (coneMk hbi ω hω).map_mul, coneInducedMap_coneMk, coneInducedMap_coneMk,
    coneInducedMap_coneMk, asymptoticCone_biInvariantNorm_eq, asymptoticCone_biInvariantNorm_eq,
    coneNorm_coneMk, coneNorm_coneMk]
  refine le_of_tendsto_of_tendsto
    ((((tendsto_conePreMap hbi ω hf_norm (x * y)).sub
      (tendsto_conePreMap hbi ω hf_norm x)).sub (tendsto_conePreMap hbi ω hf_norm y)).abs)
    (tendsto_const_nhds.mul ((conePreNorm_tendsto hbi ω x).min (conePreNorm_tendsto hbi ω y))) ?_
  filter_upwards [hω.le_atTop (Filter.eventually_ge_atTop 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [← sub_div, ← sub_div, abs_div, abs_of_pos hn_pos, min_div_div_right hn_pos.le,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hpqm (x.1 n) (y.1 n)) hn_pos.le

/-- Proposition  (Item 1, homogeneity): if `f` is norm-Lipschitz and
semi-homogeneous (`f(g^k) = k * f(g)`), then `F_ω` is semi-homogeneous on `Cone_ω(G, d)`. -/
theorem proposition_Fomega_part1_homogeneous (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ)
    (hω : ω.IsFree) {f : G → ℝ} (hf_norm : IsNormLipschitz (biInvariantNorm (G := G)) f)
    (hinv : ∀ x y : linearGrowthSubgroup hbi,
      coneMk hbi ω hω x = coneMk hbi ω hω y → conePreMap hbi ω f x = conePreMap hbi ω f y)
    (hf_hom : Group.IsSemiHomogeneous f) :
    Group.IsSemiHomogeneous (coneInducedMap hbi ω hω f hinv) := by
  rw [Group.isSemiHomogeneous_iff] at hf_hom ⊢
  intro u k
  obtain ⟨x, rfl⟩ := coneMk_surjective hbi ω hω u
  rw [← (coneMk hbi ω hω).map_pow, coneInducedMap_coneMk, coneInducedMap_coneMk, conePreMap_def]
  have hfun : (fun n : ℕ ↦ f ((x ^ k).1 n) / (n : ℝ)) =
      fun n : ℕ ↦ (k : ℝ) * (f (x.1 n) / (n : ℝ)) := by
    ext n; change f ((x.1 n) ^ k) / (n : ℝ) = _; rw [hf_hom (x.1 n) k, mul_div_assoc]
  rw [hfun]
  exact ((tendsto_conePreMap hbi ω hf_norm x).const_mul (k : ℝ)).limUnder_eq

/-- Proposition  (Item 2): if `|f g - f (g * h) + f h| ≤ φ (‖g‖ + ‖h‖)` with
`φ t / t → 0`, then `F_ω` is a homomorphism. -/
theorem proposition_Fomega_part2_hom (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ)
    (hω : ω.IsFree) {f : G → ℝ} (hf_norm : IsNormLipschitz (biInvariantNorm (G := G)) f)
    {φ : ℝ → ℝ} (hφ_lim : Tendsto (fun t : ℝ ↦ φ t / t) atTop (𝓝 0))
    (hφ : ∀ g h : G, |f g - f (g * h) + f h| ≤ φ (biInvariantNorm g + biInvariantNorm h)) :
    ∀ u v : AsymptoticCone hbi ω hω,
      coneInducedMap hbi ω hω f
        (conePreMap_eq_of_coneMk_eq_of_sublinear hbi ω hω hf_norm hφ_lim hφ) (u * v) =
      coneInducedMap hbi ω hω f
        (conePreMap_eq_of_coneMk_eq_of_sublinear hbi ω hω hf_norm hφ_lim hφ) u +
      coneInducedMap hbi ω hω f
        (conePreMap_eq_of_coneMk_eq_of_sublinear hbi ω hω hf_norm hφ_lim hφ) v := by
  obtain ⟨C, hC, hf⟩ := isNormLipschitz_iff.mp hf_norm
  intro u v
  obtain ⟨x, rfl⟩ := coneMk_surjective hbi ω hω u
  obtain ⟨y, rfl⟩ := coneMk_surjective hbi ω hω v
  rw [← (coneMk hbi ω hω).map_mul, coneInducedMap_coneMk, coneInducedMap_coneMk,
    coneInducedMap_coneMk]
  obtain ⟨Cx, hCx, hxlin⟩ := mem_linearGrowthSubgroup_iff.mp x.2
  obtain ⟨Cy, hCy, hylin⟩ := mem_linearGrowthSubgroup_iff.mp y.2
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      |conePreMap hbi ω f x - conePreMap hbi ω f (x * y) + conePreMap hbi ω f y| ≤ ε := by
    intro ε hε
    have hφ_ev := eventually_min_phi_linear_div_nat_le hφ_lim hC.le
      (u := fun n ↦ biInvariantNorm (x.1 n) + biInvariantNorm (y.1 n))
      (add_nonneg hCx hCy) (fun n hn ↦ by linarith [hxlin n hn, hylin n hn]) hε
    refine le_of_tendsto
      ((((tendsto_conePreMap hbi ω hf_norm x).sub
        (tendsto_conePreMap hbi ω hf_norm (x * y))).add (tendsto_conePreMap hbi ω hf_norm y)).abs)
      ?_
    filter_upwards [hω.le_atTop hφ_ev, hω.le_atTop (Filter.eventually_ge_atTop 1)] with n hφn hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [← sub_div, ← add_div, abs_div, abs_of_pos hn_pos]
    exact (div_le_div_of_nonneg_right
      (abs_coboundary_le_min_phi hbi hC.le hf hφ (x.1 n) (y.1 n)) hn_pos.le).trans hφn
  have h0 : |conePreMap hbi ω f x - conePreMap hbi ω f (x * y) + conePreMap hbi ω f y| ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle_eps ε hε
  linarith [abs_nonpos_iff.mp h0]

/-- Proposition  (Item 3): `F_ω ∘ η = f_ω`. -/
theorem proposition_Fomega_part3_comp_eta (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ)
    (hω : ω.IsFree) {f : G → ℝ}
    (hinv : ∀ x y : linearGrowthSubgroup hbi,
      coneMk hbi ω hω x = coneMk hbi ω hω y → conePreMap hbi ω f x = conePreMap hbi ω f y)
    (g : G) :
    coneInducedMap hbi ω hω f hinv (coneEta hbi ω hω g) = ultraHomogenisation ω f g := by
  rw [coneEta_def, coneInducedMap_coneMk, conePreMap_def, ultraHomogenisation_def]

end PropositionFomega

/-! ### 2. Proposition  -/

section PropositionFf

variable {G : Type*} [Group G] [MetricSpace G]

private def powSeq (hbi : IsBiInvariantMetric G) (g : G) : linearGrowthSubgroup hbi :=
  ⟨fun n ↦ g ^ n, mem_linearGrowthSubgroup_iff.mpr
    ⟨biInvariantNorm g, biInvariantNorm_nonneg g, fun n _ ↦ by
      simpa [mul_comm] using hbi.norm_pow_le g n⟩⟩

private theorem coneEta_eq_coneMk_powSeq (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ)
    (hω : ω.IsFree) (g : G) :
    coneEta hbi ω hω g = coneMk hbi ω hω (powSeq hbi g) :=
  coneEta_def hbi ω hω g

/-- General form of Proposition : for any bi-invariant metric on `G`, if
`F : Cone_ω(G, d) → ℝ` is Lipschitz with `F 1 = 0`, then `F ∘ η` is a partial quasimorphism on `G`
(with constant `4 * C`). -/
theorem proposition_F_f_isPartialQuasimorphism_of_biInvariantMetric
    (hbi : IsBiInvariantMetric G) (ω : Ultrafilter ℕ) (hω : ω.IsFree)
    {F : AsymptoticCone hbi ω hω → ℝ} (hF : IsLipschitzOnGroup F) (hF1 : F 1 = 0) :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) (F ∘ coneEta hbi ω hω) := by
  obtain ⟨C, hC, hFlip⟩ := isLipschitzOnGroup_iff.mp hF
  have hbiCone := asymptoticCone_isBiInvariantMetric hbi ω hω
  rw [Group.isPartialQuasimorphism_iff]
  refine ⟨4 * C, by linarith, fun g h ↦ ?_⟩
  let u := coneEta hbi ω hω g
  let v := coneEta hbi ω hω h
  let w := coneEta hbi ω hω (g * h)
  have hdist_uv_w : dist (u * v) w ≤ 2 * min (biInvariantNorm g) (biInvariantNorm h) := by
    rw [show u * v = coneMk hbi ω hω (powSeq hbi g * powSeq hbi h) by
        rw [(coneMk hbi ω hω).map_mul, ← coneEta_eq_coneMk_powSeq, ← coneEta_eq_coneMk_powSeq],
      show w = coneMk hbi ω hω (powSeq hbi (g * h)) from coneEta_eq_coneMk_powSeq hbi ω hω _]
    refine le_of_tendsto (asymptoticCone_dist_tendsto (hbi := hbi) (ω := ω) (hω := hω)
      (powSeq hbi g * powSeq hbi h) (powSeq hbi (g * h))) ?_
    filter_upwards [hω.le_atTop (Filter.eventually_ge_atTop 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hmin_nn : 0 ≤ min (biInvariantNorm g) (biInvariantNorm h) :=
      le_min (biInvariantNorm_nonneg g) (biInvariantNorm_nonneg h)
    rw [div_le_iff₀ hn_pos]
    change dist (g ^ n * h ^ n) ((g * h) ^ n) ≤ _
    nlinarith [commutator_trick_dist_le hbi g h n]
  have hFuv_le_g : |F (u * v) - F u - F v| ≤ 2 * C * biInvariantNorm g := by
    have htri : |F (u * v) - F u - F v| ≤ |F (u * v) - F v| + |F u - F 1| := by
      rw [show F (u * v) - F u - F v = (F (u * v) - F v) + (-(F u - F 1)) by rw [hF1]; ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have h1 : dist (u * v) v = coneNorm u := by
      rw [show dist (u * v) v = dist (u * v) (1 * v) by rw [one_mul], hbiCone.dist_mul_right,
        ← biInvariantNorm_def, asymptoticCone_biInvariantNorm_eq]
    have h2 : dist u 1 = coneNorm u := by
      rw [← biInvariantNorm_def, asymptoticCone_biInvariantNorm_eq]
    nlinarith [hFlip (u * v) v, hFlip u 1, coneNorm_coneEta_le hbi ω hω g]
  have hFuv_le_h : |F (u * v) - F u - F v| ≤ 2 * C * biInvariantNorm h := by
    have htri : |F (u * v) - F u - F v| ≤ |F (u * v) - F u| + |F v - F 1| := by
      rw [show F (u * v) - F u - F v = (F (u * v) - F u) + (-(F v - F 1)) by rw [hF1]; ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have h1 : dist (u * v) u = coneNorm v := by
      rw [show dist (u * v) u = dist (u * v) (u * 1) by rw [mul_one], hbiCone.dist_mul_left,
        ← biInvariantNorm_def, asymptoticCone_biInvariantNorm_eq]
    have h2 : dist v 1 = coneNorm v := by
      rw [← biInvariantNorm_def, asymptoticCone_biInvariantNorm_eq]
    nlinarith [hFlip (u * v) u, hFlip v 1, coneNorm_coneEta_le hbi ω hω h]
  have hFuv_min : |F (u * v) - F u - F v| ≤
      2 * C * min (biInvariantNorm g) (biInvariantNorm h) := by
    rw [mul_min_of_nonneg _ _ (by linarith)]; exact le_min hFuv_le_g hFuv_le_h
  have htri_main : |F w - F u - F v| ≤ |F w - F (u * v)| + |F (u * v) - F u - F v| := by
    rw [show F w - F u - F v = (F w - F (u * v)) + (F (u * v) - F u - F v) by ring]
    exact abs_add_le _ _
  have hFw : |F w - F (u * v)| ≤ C * dist (u * v) w := by rw [dist_comm]; exact hFlip w (u * v)
  change |F w - F u - F v| ≤ 4 * C * min (biInvariantNorm g) (biInvariantNorm h)
  nlinarith

/-- Proposition  (word-metric statement): if `G` is equipped with a bi-invariant
word metric and `F : Cone_ω(G) → ℝ` is Lipschitz with `F 1 = 0`, then `F ∘ η` is a partial
quasimorphism on `G`. -/
theorem proposition_F_f_isPartialQuasimorphism {S : Set G} (hW : IsBiInvariantWordMetric G S)
    (ω : Ultrafilter ℕ) (hω : ω.IsFree) {F : AsymptoticCone hW.isBiInvariantMetric ω hω → ℝ}
    (hF : IsLipschitzOnGroup F) (hF1 : F 1 = 0) :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := G))
      (F ∘ coneEta hW.isBiInvariantMetric ω hω) :=
  proposition_F_f_isPartialQuasimorphism_of_biInvariantMetric
    hW.isBiInvariantMetric ω hω hF hF1

end PropositionFf

/-! ### 3. Commutator-length cone, Example , and Example  -/

section Examples

/-- The commutator-length metric `d(x, y) = cl(x⁻¹ y)` on the commutator subgroup `[G, G]`. -/
@[instance_reducible]
noncomputable def commutatorLengthMetricSpace (G : Type*) [Group G] :
    MetricSpace (_root_.commutator G) where
  dist x y := (Group.commutatorLength (x⁻¹ * y) : ℝ)
  dist_self x := by simp [Group.commutatorLength_one]
  dist_comm x y := by
    rw [← Group.commutatorLength_inv (x⁻¹ * y), show (x⁻¹ * y)⁻¹ = y⁻¹ * x by group]
  dist_triangle x y z := by
    rw [show x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) by group]
    exact_mod_cast Group.commutatorLength_mul_le (x⁻¹ * y) (y⁻¹ * z)
  eq_of_dist_eq_zero {x y} h := by
    rw [Nat.cast_eq_zero, Group.commutatorLength_eq_zero_iff] at h
    exact inv_mul_eq_one.mp h

/-- Distance formula for `commutatorLengthMetricSpace`. -/
theorem commutatorLengthMetricSpace_dist {G : Type*} [Group G] (x y : _root_.commutator G) :
    let : MetricSpace (_root_.commutator G) := commutatorLengthMetricSpace G
    dist x y = (Group.commutatorLength (x⁻¹ * y) : ℝ) := by
  rfl

/-- Norm formula for `commutatorLengthMetricSpace`. -/
theorem commutatorLength_biInvariantNorm_eq {G : Type*} [Group G] (x : _root_.commutator G) :
    let : MetricSpace (_root_.commutator G) := commutatorLengthMetricSpace G
    biInvariantNorm x = (Group.commutatorLength x : ℝ) := by
  intro inst
  rw [biInvariantNorm_def, commutatorLengthMetricSpace_dist, mul_one, Group.commutatorLength_inv]

/-- The commutator-length metric on `[G, G]` is bi-invariant. -/
theorem commutatorLength_isBiInvariantMetric (G : Type*) [Group G] :
    let : MetricSpace (_root_.commutator G) := commutatorLengthMetricSpace G
    IsBiInvariantMetric (_root_.commutator G) := by
  intro inst
  rw [isBiInvariantMetric_iff]
  refine ⟨fun k x y ↦ ?_, fun k x y ↦ ?_⟩
  · rw [commutatorLengthMetricSpace_dist, commutatorLengthMetricSpace_dist,
      show (k * x)⁻¹ * (k * y) = x⁻¹ * y by group]
  · rw [commutatorLengthMetricSpace_dist, commutatorLengthMetricSpace_dist]
    have h : (x * k)⁻¹ * (y * k) = Group.conjCommutator (k⁻¹ : G) (x⁻¹ * y) := by
      ext; simp only [Group.coe_conjCommutator, Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [h, Group.commutatorLength_conj]

/-- Example  (Item 5): the asymptotic cone of `[G, G]` equipped with the
commutator-length metric is abelian. -/
theorem example_acone_commutatorLength_abelian (G : Type*) [Group G]
    (ω : Ultrafilter ℕ) (hω : ω.IsFree) :
    let : MetricSpace (_root_.commutator G) := commutatorLengthMetricSpace G
    ∀ u v : AsymptoticCone (commutatorLength_isBiInvariantMetric G) ω hω, u * v = v * u := by
  intro inst u v
  let hbi := commutatorLength_isBiInvariantMetric G
  obtain ⟨x, rfl⟩ := coneMk_surjective hbi ω hω u
  obtain ⟨y, rfl⟩ := coneMk_surjective hbi ω hω v
  have hcomm1 : coneMk hbi ω hω (x * y * x⁻¹ * y⁻¹) = 1 := by
    rw [coneMk_eq_one_iff]
    refine le_antisymm (le_of_tendsto_of_tendsto (conePreNorm_tendsto hbi ω _)
      (tendsto_one_div_atTop_nhds_zero_nat.mono_left hω.le_atTop) ?_) (conePreNorm_nonneg hbi ω _)
    filter_upwards [hω.le_atTop (Filter.eventually_ge_atTop 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hcl_le : Group.commutatorLength ((x * y * x⁻¹ * y⁻¹).1 n) ≤ 1 := by
      have heq : (x * y * x⁻¹ * y⁻¹).1 n =
          ⟨⁅(x.1 n : G), (y.1 n : G)⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ := by
        ext; simp only [commutatorElement_def]; rfl
      rw [heq]; exact Group.commutatorLength_commutatorElement_le_one (x.1 n : G) (y.1 n : G)
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    rw [commutatorLength_biInvariantNorm_eq]; exact_mod_cast hcl_le
  have hmul_comm : coneMk hbi ω hω x * coneMk hbi ω hω y *
      (coneMk hbi ω hω x)⁻¹ * (coneMk hbi ω hω y)⁻¹ = 1 := by
    simpa [map_mul, map_inv] using hcomm1
  have hrew : coneMk hbi ω hω x * coneMk hbi ω hω y =
      (coneMk hbi ω hω x * coneMk hbi ω hω y * (coneMk hbi ω hω x)⁻¹ *
        (coneMk hbi ω hω y)⁻¹) * (coneMk hbi ω hω y * coneMk hbi ω hω x) := by group
  rw [hrew, hmul_comm, one_mul]

/-- Example : if `F : Cone_ω([G, G], cl) → ℝ` is a Lipschitz homomorphism, then
`F ∘ η : [G, G] → ℝ` is a quasimorphism (with defect at most `C / 2`). -/
theorem example_commutatorLength_cone_hom_isQuasimorphism (G : Type*) [Group G]
    (ω : Ultrafilter ℕ) (hω : ω.IsFree) :
    let : MetricSpace (_root_.commutator G) := commutatorLengthMetricSpace G
    ∀ {F : AsymptoticCone (commutatorLength_isBiInvariantMetric G) ω hω → ℝ},
      IsLipschitzOnGroup F →
      (∀ u v, F (u * v) = F u + F v) →
      Group.IsQuasimorphism (F ∘ coneEta (commutatorLength_isBiInvariantMetric G) ω hω) := by
  intro inst F hF hFhom
  let hbi := commutatorLength_isBiInvariantMetric G
  obtain ⟨C, hC, hFlip⟩ := isLipschitzOnGroup_iff.mp hF
  rw [Group.isQuasimorphism_iff]
  refine ⟨C / 2, by linarith, fun g h ↦ ?_⟩
  let u := coneEta hbi ω hω g
  let v := coneEta hbi ω hω h
  let w := coneEta hbi ω hω (g * h)
  have hdist_le : dist w (u * v) ≤ 1 / 2 := by
    rw [show u * v = coneMk hbi ω hω (powSeq hbi g * powSeq hbi h) by
        rw [(coneMk hbi ω hω).map_mul, ← coneEta_eq_coneMk_powSeq, ← coneEta_eq_coneMk_powSeq],
      show w = coneMk hbi ω hω (powSeq hbi (g * h)) from coneEta_eq_coneMk_powSeq hbi ω hω _]
    refine le_of_tendsto (asymptoticCone_dist_tendsto (hbi := hbi) (ω := ω) (hω := hω)
      (powSeq hbi (g * h)) (powSeq hbi g * powSeq hbi h)) ?_
    filter_upwards [hω.le_atTop (Filter.eventually_ge_atTop 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hcl : Group.commutatorLength ((g * h) ^ n * (g ^ n * h ^ n)⁻¹) ≤ n / 2 :=
      Group.commutatorLength_le_of_isCommutatorProduct
        (by simpa using Group.isCommutatorProduct_mul_pow_mul_inv (g : G) (h : G) n)
    have hcl_r : (Group.commutatorLength ((g * h) ^ n * (g ^ n * h ^ n)⁻¹) : ℝ) ≤
        ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hcl
    have h2 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    rw [div_le_iff₀ hn_pos]
    change dist ((g * h) ^ n) (g ^ n * h ^ n) ≤ _
    rw [hbi.dist_eq_norm_mul_inv, commutatorLength_biInvariantNorm_eq]
    linarith
  change |F w - F u - F v| ≤ C / 2
  rw [show F w - F u - F v = F w - F (u * v) by rw [hFhom u v]; ring]
  nlinarith [hFlip w (u * v)]

private theorem aconeIntPre_isBounded
    (x : linearGrowthSubgroup isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric) :
    Bornology.IsBounded
      (Set.range fun n : ℕ ↦ ((Multiplicative.toAdd (x.1 n) : ℤ) : ℝ) / (n : ℝ)) := by
  obtain ⟨C, _, hx⟩ := mem_linearGrowthSubgroup_iff.mp x.2
  refine Bornology.isBounded_range_of_forall_norm_le_of_ge (N := 1) (M := C) fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos,
    ← biInvariantNorm_multiplicative_int]
  exact hx n hn

private theorem aconeIntPre_dist_eq (ω : Ultrafilter ℕ) (hω : ω.IsFree)
    (x y : linearGrowthSubgroup isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric) :
    |(ω : Filter ℕ).limUnder (fun n : ℕ ↦ ((Multiplicative.toAdd (x.1 n) : ℤ) : ℝ) / (n : ℝ)) -
      (ω : Filter ℕ).limUnder (fun n : ℕ ↦ ((Multiplicative.toAdd (y.1 n) : ℤ) : ℝ) / (n : ℝ))| =
      dist (coneMk isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric ω hω x)
        (coneMk isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric ω hω y) := by
  have hsub := ((aconeIntPre_isBounded x).tendsto_limUnder_ultrafilter ω |>.sub
    ((aconeIntPre_isBounded y).tendsto_limUnder_ultrafilter ω)).abs
  have hd := asymptoticCone_dist_tendsto
    (hbi := isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric)
    (ω := ω) (hω := hω) x y
  refine tendsto_nhds_unique hsub (hd.congr' ?_)
  filter_upwards [hω.le_atTop (Filter.eventually_ge_atTop 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [dist_multiplicative_int, ← sub_div, abs_div, abs_of_pos hn_pos]

/-- Explicit isometric equivalence between `Cone_ω(ℤ)` and `ℝ` (Example (1),
1D case). -/
noncomputable def aconeIntEquiv (ω : Ultrafilter ℕ) (hω : ω.IsFree) :
    AsymptoticCone isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric ω hω ≃ᵢ ℝ := by
  let hbi := isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric
  let φ : linearGrowthSubgroup hbi → ℝ := fun x ↦
    (ω : Filter ℕ).limUnder (fun n : ℕ ↦ ((Multiplicative.toAdd (x.1 n) : ℤ) : ℝ) / (n : ℝ))
  let toFun : AsymptoticCone hbi ω hω → ℝ :=
    coneInd φ fun x y h ↦ by
      have hdist := aconeIntPre_dist_eq ω hω x y
      rw [coneMk_eq_coneMk_iff.mpr h, dist_self] at hdist
      exact sub_eq_zero.mp (abs_eq_zero.mp hdist)
  have hisom : Isometry toFun := Isometry.of_dist_eq fun u v ↦ by
    obtain ⟨x, rfl⟩ := coneMk_surjective hbi ω hω u
    obtain ⟨y, rfl⟩ := coneMk_surjective hbi ω hω v
    rw [Real.dist_eq]; dsimp only [toFun]; rw [coneInd_coneMk, coneInd_coneMk]
    exact aconeIntPre_dist_eq ω hω x y
  let invSeq : ℝ → linearGrowthSubgroup hbi := fun r ↦
    ⟨fun n ↦ Multiplicative.ofAdd (Int.floor (r * (n : ℝ))),
      mem_linearGrowthSubgroup_iff.mpr ⟨|r| + 1, by positivity, fun n hn ↦ by
        rw [biInvariantNorm_multiplicative_int, toAdd_ofAdd, abs_le]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have habs_rn : |r * (n : ℝ)| = |r| * (n : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        constructor <;>
          nlinarith [Int.floor_le (r * (n : ℝ)), Int.lt_floor_add_one (r * (n : ℝ)),
            le_abs_self (r * (n : ℝ)), neg_abs_le (r * (n : ℝ))]⟩⟩
  let invFun : ℝ → AsymptoticCone hbi ω hω := fun r ↦ coneMk hbi ω hω (invSeq r)
  have hright : ∀ r : ℝ, toFun (invFun r) = r := by
    intro r
    dsimp only [toFun, invFun]; rw [coneInd_coneMk]
    dsimp only [φ, invSeq]; simp only [toAdd_ofAdd]
    have htend : Tendsto (fun n : ℕ ↦ ((Int.floor (r * (n : ℝ)) : ℤ) : ℝ) / (n : ℝ))
        atTop (𝓝 r) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
        show ((Int.floor (r * (n : ℝ)) : ℤ) : ℝ) / (n : ℝ) - r =
          (((Int.floor (r * (n : ℝ)) : ℤ) : ℝ) - r * (n : ℝ)) / (n : ℝ) by field_simp,
        abs_div, abs_of_pos hn_pos]
      refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hn_pos.le <;>
        linarith [Int.floor_le (r * (n : ℝ)), Int.lt_floor_add_one (r * (n : ℝ))]
    exact (htend.mono_left hω.le_atTop).limUnder_eq
  exact ⟨⟨toFun, invFun, fun u ↦ hisom.injective (hright (toFun u)), hright⟩, hisom⟩

/-- Evaluation of `aconeIntEquiv` on a representative `coneMk x`. -/
@[simp]
theorem aconeIntEquiv_coneMk (ω : Ultrafilter ℕ) (hω : ω.IsFree)
    (x : linearGrowthSubgroup isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric) :
    aconeIntEquiv ω hω
        (coneMk isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric ω hω x) =
      (ω : Filter ℕ).limUnder
        (fun n : ℕ ↦ ((Multiplicative.toAdd (x.1 n) : ℤ) : ℝ) / (n : ℝ)) := by
  dsimp only [aconeIntEquiv, IsometryEquiv.coe_mk, Equiv.coe_fn_mk]
  exact coneInd_coneMk _ _ x

/-- `aconeIntEquiv` is a group homomorphism from `Cone_ω(ℤ)` to `(ℝ, +)`. -/
theorem aconeIntEquiv_mul (ω : Ultrafilter ℕ) (hω : ω.IsFree)
    (u v : AsymptoticCone isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric ω hω) :
    aconeIntEquiv ω hω (u * v) = aconeIntEquiv ω hω u + aconeIntEquiv ω hω v := by
  let hbi := isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric
  obtain ⟨x, rfl⟩ := coneMk_surjective hbi ω hω u
  obtain ⟨y, rfl⟩ := coneMk_surjective hbi ω hω v
  rw [← (coneMk hbi ω hω).map_mul, aconeIntEquiv_coneMk, aconeIntEquiv_coneMk,
    aconeIntEquiv_coneMk]
  have hfun : (fun n : ℕ ↦ ((Multiplicative.toAdd ((x * y).1 n) : ℤ) : ℝ) / (n : ℝ)) =
      fun n : ℕ ↦ ((Multiplicative.toAdd (x.1 n) : ℤ) : ℝ) / (n : ℝ) +
        ((Multiplicative.toAdd (y.1 n) : ℤ) : ℝ) / (n : ℝ) := by
    ext n; change ((Multiplicative.toAdd (x.1 n * y.1 n) : ℤ) : ℝ) / (n : ℝ) = _
    rw [toAdd_mul, Int.cast_add, add_div]
  rw [hfun]
  exact ((aconeIntPre_isBounded x).tendsto_limUnder_ultrafilter ω |>.add
    ((aconeIntPre_isBounded y).tendsto_limUnder_ultrafilter ω)).limUnder_eq

/-- Example  (Item 1, 1D case): the asymptotic cone of `Multiplicative ℤ` with
its standard word metric is isometrically isomorphic to `(ℝ, +)`. -/
theorem example_acone_int_isometry (ω : Ultrafilter ℕ) (hω : ω.IsFree) :
    ∃ Φ : AsymptoticCone
        isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric ω hω ≃ᵢ ℝ,
      (∀ u v, Φ (u * v) = Φ u + Φ v) ∧
      ∀ x, Φ (coneMk isBiInvariantWordMetric_multiplicative_int.isBiInvariantMetric ω hω x) =
        (ω : Filter ℕ).limUnder
          (fun n : ℕ ↦ ((Multiplicative.toAdd (x.1 n) : ℤ) : ℝ) / (n : ℝ)) :=
  ⟨aconeIntEquiv ω hω, aconeIntEquiv_mul ω hω, aconeIntEquiv_coneMk ω hω⟩

end Examples

end Papers.arxiv_2204_09373
