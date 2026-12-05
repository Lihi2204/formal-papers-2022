module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_22.Reduction
public import Papers.lipics_itcs_2022_22.SmoothLabelCover
public import Papers.lipics_itcs_2022_22.PerturbedLTF
public import Papers.lipics_itcs_2022_22.LTFAnalysis
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness, Completeness, and NP-Hardness of the Grothendieck Problem (Sections 3.2–3.3)

This module completes the formalization of Sections 3.2–3.3 of Bhattiprolu–Lee–Tulsiani
(ITCS 2022), establishing `(π / 2 + ε₀)`-inapproximability of the Grothendieck optimization
problem `‖·‖_{ℓ_∞ → ℓ_1}` under standard Lean axioms:

- **Maximizer characterization** (`maximizer_eq_sgn_davieReedsOp`): any `±1`-valued maximizers
  `(f, g)` of `⟨f, A g⟩` satisfy `g_v(x) = sgn(⟨(P f̂)_v, x⟩ - λ f_v(x))` and symmetrically
  `f_v(x) = sgn(⟨(P ĝ)_v, x⟩ - λ g_v(x))` whenever the argument is nonzero.
- **Lemma 3.2** (`davieReeds_goodVertices_lower_bound`): under repaired smoothness
  `J ≥ 2 · T⁴ / ξ`, the fraction of vertices outside the regular large-norm set `V̄_3` is at most
  `1005 · δ + (2 π)^(5/4) · √λ + 65000 · ξ^(1/10000)`.
- **Repaired Lemma 3.3** (`davieReeds_maximizer_inner_ge`): closeness of `±1`-valued maximizers
  `⟨f, g⟩ ≥ 1 - 2^(9/4) π^(5/4) √λ - 16 √(2 π) λ - 4 π √2 √δ - 2010 δ - 132000 ξ^(1/10000)`.
- **Completeness & Soundness** (`davieReeds_completeness`, `davieReeds_soundness`).
- **Headline Theorem 3.4** (`grothendieck_inapprox_npHard`): existence of an explicit constant
  `ε₀ ∈ (0, 1)` such that `GapGrothendieckRatio (π / 2 + ε₀)` is `NP`-hard on multi-tape Turing
  machines.
- **Joint Non-Vacuity Witness** (`grothendieck_hardness_nonvacuous`): explicit non-degenerate
  yes- and no-instances of `GapGrothendieckRatio (π / 2 + ε₀)` witnessing the full hypotheses of
  completeness and soundness.

## Main definitions

* `Papers.lipics_itcs_2022_22.goodVerticesV3Bar`: the set `V̄_3` of regular, bounded-norm
  vertices with `‖(P f̂)_v‖_{ℓ_2} ≥ 1 / (4 π)` and `‖(P ĝ)_v‖_{ℓ_2} ≥ 1 / (2 π)`.

## Main results

* `Papers.lipics_itcs_2022_22.maximizer_eq_sgn_davieReedsOp`: pointwise optimality of maximizers.
* `Papers.lipics_itcs_2022_22.davieReeds_goodVertices_lower_bound`: Lemma 3.2.
* `Papers.lipics_itcs_2022_22.davieReeds_maximizer_inner_ge`: repaired Lemma 3.3.
* `Papers.lipics_itcs_2022_22.davieReeds_completeness`: completeness `1 - λ`.
* `Papers.lipics_itcs_2022_22.davieReeds_soundness`: soundness upper bound.
* `Papers.lipics_itcs_2022_22.grothendieck_inapprox_npHard`: Theorem 3.4.
* `Papers.lipics_itcs_2022_22.grothendieck_hardness_nonvacuous`: unconditional non-vacuity.
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset Real Cslib.BitString Cslib.LinearAlgebra Cslib.Complexity Cslib.Logic.PL
  Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

/-! ### Elementary Norm, Sign, and Exponent Helpers -/

private lemma abs_eq_one_of_pmOne {x : ℝ} (h : x = 1 ∨ x = -1) : |x| = 1 := by
  rcases h with rfl | rfl <;> norm_num

private lemma sq_eq_one_of_pmOne {x : ℝ} (h : x = 1 ∨ x = -1) : x ^ 2 = 1 := by
  rcases h with rfl | rfl <;> norm_num

private lemma ellPNorm_two_rev_triangle {R : ℕ} (a b : Fin R → ℝ) :
    ellPNorm 2 b - ellPNorm 2 a ≤ ellPNorm 2 (a - b) := by
  have h1 : normHF1 b - normHF1 a ≤ normHF1 (a - b) := by
    have hadd : b = a + (b - a) := by abel
    have htri : normHF1 b ≤ normHF1 a + normHF1 (b - a) := by
      have hsq : normHF1 b ^ 2 ≤ (normHF1 a + normHF1 (b - a)) ^ 2 := by
        rw [normHF1_sq, add_sq, normHF1_sq, normHF1_sq]
        have hexp : innerHF1 b b = innerHF1 a a + 2 * innerHF1 a (b - a) +
            innerHF1 (b - a) (b - a) := by
          simp_rw [innerHF1_eq_sum, Pi.sub_apply]
          have hpt (i : Fin R) : b i * b i = a i * a i + 2 * (a i * (b i - a i)) +
              (b i - a i) * (b i - a i) := by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hcs := innerHF1_le_mul_norm a (b - a)
        linarith
      nlinarith [normHF1_nonneg b, normHF1_nonneg a, normHF1_nonneg (b - a)]
    have hsym : normHF1 (b - a) = normHF1 (a - b) := by
      rw [normHF1_eq_ellPNorm_two, normHF1_eq_ellPNorm_two, ellPNorm_two, ellPNorm_two]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; simp only [Pi.sub_apply]; ring
    linarith
  rwa [normHF1_eq_ellPNorm_two, normHF1_eq_ellPNorm_two, normHF1_eq_ellPNorm_two] at h1

private lemma levelWeight_one_le_one_of_pmOne {R : ℕ} {f : (Fin R → Bool) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) : levelWeight 1 f ≤ 1 := by
  have hsum := sum_levelWeight f
  have hsq : ∀ x, f x ^ 2 = 1 := fun x => sq_eq_one_of_pmOne (hf x)
  have hle : levelWeight 1 f ≤ ∑ k ∈ Finset.range (Fintype.card (Fin R) + 1), levelWeight k f := by
    by_cases h1 : 1 ∈ Finset.range (Fintype.card (Fin R) + 1)
    · exact Finset.single_le_sum (fun k _ => levelWeight_nonneg k f) h1
    · rw [levelWeight_eq_zero_of_card_lt
        (by simp only [Finset.mem_range, Fintype.card_fin] at h1 ⊢; omega)]
      exact Finset.sum_nonneg fun k _ => levelWeight_nonneg k f
  calc levelWeight 1 f ≤ ∑ k ∈ Finset.range (Fintype.card (Fin R) + 1), levelWeight k f := hle
    _ = 𝔼 x, f x ^ 2 := hsum
    _ = 1 := by simp [hsq]

private lemma sqrt_le_one_add_half_sub {t : ℝ} (ht : 0 ≤ t) : √t ≤ 1 + (t - 1) / 2 := by
  have hsq : 0 ≤ (√t - 1) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt ht] at hsq
  linarith

private lemma normConcatHF1_sub_sq {R L : ℕ} {G : SmoothLabelCover R L}
    (a b : Fin G.vertices → Fin R → ℝ) :
    normConcatHF1 (a - b) ^ 2 =
      normConcatHF1 a ^ 2 + normConcatHF1 b ^ 2 - 2 * innerConcatHF1 a b := by
  rw [normConcatHF1_sq, normConcatHF1_sq, normConcatHF1_sq, innerConcatHF1_sub_left,
    innerConcatHF1_sub_right, innerConcatHF1_sub_right, innerConcatHF1_comm b a]
  ring

private lemma sum_ellPNorm_two_sq_div {R L : ℕ} {G : SmoothLabelCover R L} (hn : 0 < G.vertices)
    (w : Fin G.vertices → Fin R → ℝ) :
    (∑ v : Fin G.vertices, ellPNorm 2 (w v) ^ 2) / (G.vertices : ℝ) = normConcatHF1 w ^ 2 := by
  have : Nonempty (Fin G.vertices) := ⟨⟨0, hn⟩⟩
  rw [normConcatHF1_sq, innerConcatHF1_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← normHF1_eq_ellPNorm_two, normHF1_sq]

/-! ### Maximizer Characterization -/

/-- **Pointwise Optimality of Maximizers**: if `±1`-valued `f, g` maximize
`⟨f', davieReedsOp lam G g'⟩` over all `±1`-valued pairs `(f', g')`, then wherever
`⟨(P f̂)_v, x⟩ - lam · f_v(x) ≠ 0` we have `g_v(x) = sgn(⟨(P f̂)_v, x⟩ - lam · f_v(x))`,
and symmetrically for `f_v(x)`. -/
theorem maximizer_eq_sgn_davieReedsOp {R L : ℕ} {lam : ℝ} {G : SmoothLabelCover R L}
    (hwf : G.WellFormed)
    {f g : Fin G.vertices → (Fin R → Bool) → ℝ}
    (hf : ∀ v x, f v x = 1 ∨ f v x = -1) (hg : ∀ v x, g v x = 1 ∨ g v x = -1)
    (hmax : ∀ f' g' : Fin G.vertices → (Fin R → Bool) → ℝ,
      (∀ v x, f' v x = 1 ∨ f' v x = -1) → (∀ v x, g' v x = 1 ∨ g' v x = -1) →
      innerConcatHE f' (davieReedsOp lam G g') ≤ innerConcatHE f (davieReedsOp lam G g)) :
    (∀ v x, ∑ j : Fin R, consistencyProj G (concatF1 f) v j * signVal (x j) - lam * f v x ≠ 0 →
      g v x = sgn (∑ j : Fin R, consistencyProj G (concatF1 f) v j * signVal (x j) -
        lam * f v x)) ∧
    (∀ v x, ∑ j : Fin R, consistencyProj G (concatF1 g) v j * signVal (x j) - lam * g v x ≠ 0 →
      f v x = sgn (∑ j : Fin R, consistencyProj G (concatF1 g) v j * signVal (x j) -
        lam * g v x)) := by
  have hsingle : ∀ (a b : Fin G.vertices → (Fin R → Bool) → ℝ),
      (∀ v x, a v x = 1 ∨ a v x = -1) →
      (∀ a' : Fin G.vertices → (Fin R → Bool) → ℝ,
        (∀ v x, a' v x = 1 ∨ a' v x = -1) →
        innerConcatHE a' (davieReedsOp lam G b) ≤ innerConcatHE a (davieReedsOp lam G b)) →
      ∀ v₀ x₀,
        ∑ j : Fin R, consistencyProj G (concatF1 b) v₀ j * signVal (x₀ j) - lam * b v₀ x₀ ≠ 0 →
        a v₀ x₀ = sgn (∑ j : Fin R, consistencyProj G (concatF1 b) v₀ j * signVal (x₀ j) -
          lam * b v₀ x₀) := by
    intro a b ha hmax_a v₀ x₀ hne
    have : Nonempty (Fin G.vertices) := ⟨⟨0, hwf.1⟩⟩
    let a' : Fin G.vertices → (Fin R → Bool) → ℝ :=
      fun v x => if v = v₀ ∧ x = x₀ then -a v₀ x₀ else a v x
    have ha' : ∀ v x, a' v x = 1 ∨ a' v x = -1 := fun v x => by
      dsimp only [a']
      split_ifs
      · rcases ha v₀ x₀ with h1 | h1 <;> simp [h1]
      · exact ha v x
    have hle := hmax_a a' ha'
    have hdiff : innerConcatHE a' (davieReedsOp lam G b) - innerConcatHE a (davieReedsOp lam G b) =
        (-2 * a v₀ x₀ * davieReedsOp lam G b v₀ x₀) /
          ((G.vertices : ℝ) * ((2 ^ R : ℕ) : ℝ)) := by
      rw [innerConcatHE_eq_expect, innerConcatHE_eq_expect, Fintype.expect_eq_sum_div_card,
        Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sub_div, ← Finset.sum_sub_distrib]
      have hterm (v : Fin G.vertices) :
          innerHE (a' v) (davieReedsOp lam G b v) - innerHE (a v) (davieReedsOp lam G b v) =
          if v = v₀ then
            (-2 * a v₀ x₀ * davieReedsOp lam G b v₀ x₀) / ((2 ^ R : ℕ) : ℝ)
          else 0 := by
        rw [innerHE_eq_expect, innerHE_eq_expect, Fintype.expect_eq_sum_div_card,
          Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          ← sub_div, ← Finset.sum_sub_distrib]
        by_cases hv : v = v₀
        · subst hv
          simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single x₀]
          · simp only [a', and_self, ↓reduceIte]; ring
          · intro x _ hx; simp only [a', true_and, hx, ↓reduceIte, sub_self]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hv, ↓reduceIte]
          refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun x _ => ?_))
          simp only [a', hv, false_and, ↓reduceIte, sub_self]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_div, mul_comm]
    have hden_pos : (0 : ℝ) < (G.vertices : ℝ) * ((2 ^ R : ℕ) : ℝ) := by
      have := hwf.1; positivity
    have hnonpos : (-2 * a v₀ x₀ * davieReedsOp lam G b v₀ x₀) /
        ((G.vertices : ℝ) * ((2 ^ R : ℕ) : ℝ)) ≤ 0 := by linarith
    have hprod_nn : 0 ≤ a v₀ x₀ * davieReedsOp lam G b v₀ x₀ := by
      have hnum : -2 * a v₀ x₀ * davieReedsOp lam G b v₀ x₀ ≤ 0 :=
        ((div_nonpos_iff.mp hnonpos).resolve_left (fun h => by linarith [h.2, hden_pos])).1
      linarith
    rw [davieReedsOp_apply] at hprod_nn
    set s := ∑ j : Fin R, consistencyProj G (concatF1 b) v₀ j * signVal (x₀ j) - lam * b v₀ x₀
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [sgn_of_neg hlt]
      rcases ha v₀ x₀ with h1 | h1
      · rw [h1, one_mul] at hprod_nn; linarith
      · exact h1
    · rw [sgn_of_nonneg hgt.le]
      rcases ha v₀ x₀ with h1 | h1
      · exact h1
      · rw [h1, neg_one_mul] at hprod_nn; linarith
  refine ⟨hsingle g f hg (fun g' hg' => ?_), hsingle f g hf (fun f' hf' => hmax f' g hf' hg)⟩
  rw [innerConcatHE_davieReedsOp_comm, innerConcatHE_davieReedsOp_comm lam G g f]
  exact hmax f g' hf hg'

/-! ### Vertex Partition `V̄_3` and Lemma 3.2 -/

/-- The good vertex set `V̄_3` of Section 3.2: vertices `v` where both projected vectors
`wf_v = (P f̂)_v` and `wg_v = (P ĝ)_v` satisfy the `ℓ_2` upper bound `≤ ξ^(-1/28)`, the `ℓ_∞`
regularity bound `≤ ξ^(1/14)`, and the `ℓ_2` lower bounds `‖wf_v‖_{ℓ_2} ≥ 1 / (4 π)` and
`‖wg_v‖_{ℓ_2} ≥ 1 / (2 π)`. -/
noncomputable def goodVerticesV3Bar {R L : ℕ} (G : SmoothLabelCover R L) (ξ : ℝ)
    (f g : Fin G.vertices → (Fin R → Bool) → ℝ) : Finset (Fin G.vertices) :=
  let wf := consistencyProj G (concatF1 f)
  let wg := consistencyProj G (concatF1 g)
  Finset.univ.filter fun v =>
    ellPNorm 2 (wf v) ≤ ξ ^ (-(1 : ℝ) / 28) ∧
    ellPNorm 2 (wg v) ≤ ξ ^ (-(1 : ℝ) / 28) ∧
    ellPNorm ⊤ (wf v) ≤ ξ ^ ((1 : ℝ) / 14) ∧
    ellPNorm ⊤ (wg v) ≤ ξ ^ ((1 : ℝ) / 14) ∧
    1 / (2 * π) ≤ ellPNorm 2 (wg v) ∧
    1 / (4 * π) ≤ ellPNorm 2 (wf v)

private lemma mem_goodVerticesV3Bar_iff {R L : ℕ} (G : SmoothLabelCover R L) (ξ : ℝ)
    (f g : Fin G.vertices → (Fin R → Bool) → ℝ) (v : Fin G.vertices) :
    v ∈ goodVerticesV3Bar G ξ f g ↔
      ellPNorm 2 (consistencyProj G (concatF1 f) v) ≤ ξ ^ (-(1 : ℝ) / 28) ∧
      ellPNorm 2 (consistencyProj G (concatF1 g) v) ≤ ξ ^ (-(1 : ℝ) / 28) ∧
      ellPNorm ⊤ (consistencyProj G (concatF1 f) v) ≤ ξ ^ ((1 : ℝ) / 14) ∧
      ellPNorm ⊤ (consistencyProj G (concatF1 g) v) ≤ ξ ^ ((1 : ℝ) / 14) ∧
      1 / (2 * π) ≤ ellPNorm 2 (consistencyProj G (concatF1 g) v) ∧
      1 / (4 * π) ≤ ellPNorm 2 (consistencyProj G (concatF1 f) v) := by
  simp [goodVerticesV3Bar]

private lemma davieReeds_main_sum_bound {R L : ℕ} {ξ lam : ℝ} {G : SmoothLabelCover R L}
    (hwf : G.WellFormed) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g : Fin G.vertices → (Fin R → Bool) → ℝ}
    (hf : ∀ v x, f v x = 1 ∨ f v x = -1) (hg : ∀ v x, g v x = 1 ∨ g v x = -1)
    (hmax_opt : ∀ v x,
      ∑ j : Fin R, consistencyProj G (concatF1 f) v j * signVal (x j) - lam * f v x ≠ 0 →
      g v x = sgn (∑ j : Fin R, consistencyProj G (concatF1 f) v j * signVal (x j) -
        lam * f v x))
    (hwg_norm : normConcatHF1 (consistencyProj G (concatF1 g)) ≤
      √(2 / π) + ξ ^ ((1 : ℝ) / 10000))
    (V1Bar V2 V3 : Finset (Fin G.vertices))
    (hV2_sub : V2 ⊆ V1Bar) (hV3_sub : V3 ⊆ V1Bar \ V2)
    (hV2_le : ∀ v ∈ V2, ellPNorm 2 (consistencyProj G (concatF1 g) v) ≤ 1 / (2 * π))
    (hV3Bar_eq : (V1Bar \ V2) \ V3 = goodVerticesV3Bar G ξ f g) :
    let c : ℝ := 1 / 10000
    (∑ v ∈ V1Bar, √(levelWeight 1 (g v)) * ellPNorm 2 (consistencyProj G (concatF1 g) v)) /
        (G.vertices : ℝ) ≤
      2 / π - (V2.card : ℝ) / (2 * π * (G.vertices : ℝ)) +
      (1 / 2 - 1 / π) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
      (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 10001 * ξ ^ c := by
  intro c
  have hn_pos : (0 : ℝ) < (G.vertices : ℝ) := Nat.cast_pos.mpr hwf.1
  set wf := consistencyProj G (concatF1 f)
  set wg := consistencyProj G (concatF1 g)
  set V2Bar := V1Bar \ V2
  set V3Bar := V2Bar \ V3
  have hξc_pos : 0 < ξ ^ c := Real.rpow_pos_of_pos hξ0 c
  have hξ28_le : ξ ^ ((1 : ℝ) / 28) ≤ ξ ^ c :=
    Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num [c])
  have hpart2 : V1Bar = V2 ∪ V2Bar := (Finset.union_sdiff_of_subset hV2_sub).symm
  have hdisj2 : Disjoint V2 V2Bar := disjoint_sdiff_self_right
  rw [hpart2, Finset.sum_union hdisj2, add_div]
  have hV2_sum : (∑ v ∈ V2, √(levelWeight 1 (g v)) * ellPNorm 2 (wg v)) / (G.vertices : ℝ) ≤
      (V2.card : ℝ) / (2 * π * (G.vertices : ℝ)) := by
    have hs : ∑ v ∈ V2, √(levelWeight 1 (g v)) * ellPNorm 2 (wg v) ≤
        (V2.card : ℝ) * (1 / (2 * π)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v hv => ?_
      have hW1 : √(levelWeight 1 (g v)) ≤ 1 := by
        have := Real.sqrt_le_sqrt (levelWeight_one_le_one_of_pmOne (hg v))
        rwa [Real.sqrt_one] at this
      exact (mul_le_of_le_one_left (ellPNorm_nonneg 2 _) hW1).trans (hV2_le v hv)
    have hdiv := div_le_div_of_nonneg_right hs hn_pos.le
    calc (∑ v ∈ V2, √(levelWeight 1 (g v)) * ellPNorm 2 (wg v)) / (G.vertices : ℝ)
        ≤ (V2.card : ℝ) * (1 / (2 * π)) / (G.vertices : ℝ) := hdiv
      _ = (V2.card : ℝ) / (2 * π * (G.vertices : ℝ)) := by ring
  set S : ℝ := (∑ v ∈ V2Bar, levelWeight 1 (g v)) / (G.vertices : ℝ)
  have hS_nn : 0 ≤ S := div_nonneg (Finset.sum_nonneg fun v _ => levelWeight_nonneg 1 _) hn_pos.le
  have hS_le1 : S ≤ 1 := by
    have h1 : ∑ v ∈ V2Bar, levelWeight 1 (g v) ≤ (G.vertices : ℝ) := by
      calc ∑ v ∈ V2Bar, levelWeight 1 (g v)
          ≤ ∑ _v ∈ V2Bar, (1 : ℝ) := Finset.sum_le_sum fun v _ =>
            levelWeight_one_le_one_of_pmOne (hg v)
        _ = (V2Bar.card : ℝ) := by simp
        _ ≤ (G.vertices : ℝ) := by
            exact_mod_cast (Finset.card_le_univ V2Bar).trans_eq (Fintype.card_fin G.vertices)
    exact (div_le_one hn_pos).mpr h1
  have hcs_V2Bar : (∑ v ∈ V2Bar, √(levelWeight 1 (g v)) * ellPNorm 2 (wg v)) / (G.vertices : ℝ) ≤
      √S * (√(2 / π) + ξ ^ c) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq V2Bar
      (fun v => √(levelWeight 1 (g v))) (fun v => ellPNorm 2 (wg v))
    have h1 : ∑ v ∈ V2Bar, √(levelWeight 1 (g v)) ^ 2 = (G.vertices : ℝ) * S := by
      dsimp only [S]
      rw [mul_div_cancel₀ _ hn_pos.ne']
      exact Finset.sum_congr rfl fun v _ => Real.sq_sqrt (levelWeight_nonneg 1 _)
    have h2 : ∑ v ∈ V2Bar, ellPNorm 2 (wg v) ^ 2 ≤ (G.vertices : ℝ) * normConcatHF1 wg ^ 2 := by
      rw [← sum_ellPNorm_two_sq_div hwf.1 wg, mul_div_cancel₀ _ hn_pos.ne']
      exact Finset.sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
    rw [h1] at hcs
    have hsq : ((∑ v ∈ V2Bar, √(levelWeight 1 (g v)) * ellPNorm 2 (wg v)) /
        (G.vertices : ℝ)) ^ 2 ≤ (√S * normConcatHF1 wg) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hS_nn, div_le_iff₀ (pow_pos hn_pos 2)]
      have hle2 : (G.vertices : ℝ) * S * (∑ v ∈ V2Bar, ellPNorm 2 (wg v) ^ 2) ≤
          (G.vertices : ℝ) * S * ((G.vertices : ℝ) * normConcatHF1 wg ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hn_pos.le hS_nn)
      nlinarith only [hcs, hle2]
    have hnnL : 0 ≤ (∑ v ∈ V2Bar, √(levelWeight 1 (g v)) * ellPNorm 2 (wg v)) /
        (G.vertices : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun v _ =>
        mul_nonneg (Real.sqrt_nonneg _) (ellPNorm_nonneg 2 _)) hn_pos.le
    have hnnR : 0 ≤ √S * normConcatHF1 wg :=
      mul_nonneg (Real.sqrt_nonneg _) (normConcatHF1_nonneg wg)
    have hroot : (∑ v ∈ V2Bar, √(levelWeight 1 (g v)) * ellPNorm 2 (wg v)) / (G.vertices : ℝ) ≤
        √S * normConcatHF1 wg := by nlinarith only [hsq, hnnL, hnnR]
    exact hroot.trans (mul_le_mul_of_nonneg_left hwg_norm (Real.sqrt_nonneg _))
  have hS_ub : S ≤ (2 / π) * (1 - (V2.card : ℝ) / (G.vertices : ℝ) +
      (π / 2 - 1) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
      (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((5 : ℝ) / 4) * √lam +
      10000 * π * ξ ^ c) := by
    have hpart3 : V2Bar = V3 ∪ V3Bar := (Finset.union_sdiff_of_subset hV3_sub).symm
    have hdisj3 : Disjoint V3 V3Bar := disjoint_sdiff_self_right
    have hsum_V3_W : ∑ v ∈ V3, levelWeight 1 (g v) ≤ (V3.card : ℝ) := by
      calc ∑ v ∈ V3, levelWeight 1 (g v)
          ≤ ∑ _v ∈ V3, (1 : ℝ) := Finset.sum_le_sum fun v _ =>
            levelWeight_one_le_one_of_pmOne (hg v)
        _ = (V3.card : ℝ) := by simp
    have hsum_V3Bar_W : ∑ v ∈ V3Bar, levelWeight 1 (g v) ≤
        (V3Bar.card : ℝ) * (2 / π + (2 : ℝ) ^ ((5 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam +
          20000 * ξ ^ c) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [hV3Bar_eq, mem_goodVerticesV3Bar_iff] at hv
      have hlem := perturbedLTF_levelWeight_one_le (wf v)
        (Real.rpow_nonneg hξ0.le ((1 : ℝ) / 14)) hlam0 hlam1 hv.2.2.2.2.2 hv.2.2.1
        (f v) (g v) (fun x => abs_eq_one_of_pmOne (hf v x))
        (fun x => abs_eq_one_of_pmOne (hg v x)) (hmax_opt v)
      have hsqrt14 : √(ξ ^ ((1 : ℝ) / 14)) = ξ ^ ((1 : ℝ) / 28) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hξ0.le]; congr 1; norm_num
      rw [hsqrt14] at hlem
      linarith only [hlem, hξ28_le]
    have hcard_le_n : (V3Bar.card : ℝ) + (V2.card : ℝ) + (V3.card : ℝ) ≤ (G.vertices : ℝ) := by
      have hd1 : Disjoint V2 V3 := Disjoint.mono_right hV3_sub hdisj2
      have hd2 : Disjoint V2 V3Bar := Disjoint.mono_right Finset.sdiff_subset hdisj2
      have hd3 : Disjoint (V2 ∪ V3) V3Bar := Finset.disjoint_union_left.mpr ⟨hd2, hdisj3⟩
      have hnat : V3Bar.card + V2.card + V3.card ≤ G.vertices := by
        have hc := Finset.card_le_univ ((V2 ∪ V3) ∪ V3Bar)
        rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1,
          Fintype.card_fin] at hc
        omega
      exact_mod_cast hnat
    have hV3Bar_div_le : (V3Bar.card : ℝ) / (G.vertices : ℝ) ≤
        1 - (V2.card : ℝ) / (G.vertices : ℝ) - (V3.card : ℝ) / (G.vertices : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hcard_le_n hn_pos.le
      rw [add_div, add_div, div_self hn_pos.ne'] at h1
      linarith only [h1]
    have hV3Bar_div_le1 : (V3Bar.card : ℝ) / (G.vertices : ℝ) ≤ 1 := by
      have h2nn := div_nonneg (Nat.cast_nonneg (α := ℝ) V2.card) hn_pos.le
      have h3nn := div_nonneg (Nat.cast_nonneg (α := ℝ) V3.card) hn_pos.le
      linarith only [hV3Bar_div_le, h2nn, h3nn]
    have hS_step : S ≤ (V3.card : ℝ) / (G.vertices : ℝ) +
        ((V3Bar.card : ℝ) / (G.vertices : ℝ)) *
          (2 / π + (2 : ℝ) ^ ((5 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 20000 * ξ ^ c) := by
      dsimp only [S]
      rw [hpart3, Finset.sum_union hdisj3, add_div]
      refine add_le_add (div_le_div_of_nonneg_right hsum_V3_W hn_pos.le) ?_
      rw [← mul_div_right_comm]
      exact div_le_div_of_nonneg_right hsum_V3Bar_W hn_pos.le
    have hlam_term : ((V3Bar.card : ℝ) / (G.vertices : ℝ)) *
          ((2 : ℝ) ^ ((5 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 20000 * ξ ^ c) ≤
        (2 : ℝ) ^ ((5 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 20000 * ξ ^ c :=
      mul_le_of_le_one_left (by positivity) hV3Bar_div_le1
    have h2pi_term : ((V3Bar.card : ℝ) / (G.vertices : ℝ)) * (2 / π) ≤
        (1 - (V2.card : ℝ) / (G.vertices : ℝ) - (V3.card : ℝ) / (G.vertices : ℝ)) * (2 / π) :=
      mul_le_mul_of_nonneg_right hV3Bar_div_le (by positivity)
    have halg : (V3.card : ℝ) / (G.vertices : ℝ) +
        (1 - (V2.card : ℝ) / (G.vertices : ℝ) - (V3.card : ℝ) / (G.vertices : ℝ)) * (2 / π) +
        ((2 : ℝ) ^ ((5 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 20000 * ξ ^ c) =
        (2 / π) * (1 - (V2.card : ℝ) / (G.vertices : ℝ) +
          (π / 2 - 1) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
          (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((5 : ℝ) / 4) * √lam + 10000 * π * ξ ^ c) := by
      have h2pow : (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((5 : ℝ) / 4) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; norm_num
      have hpipow : π ^ ((5 : ℝ) / 4) / π = π ^ ((1 : ℝ) / 4) := by
        conv_lhs => arg 2; rw [← Real.rpow_one π]
        rw [← Real.rpow_sub Real.pi_pos]; congr 1; norm_num
      have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
      calc (V3.card : ℝ) / (G.vertices : ℝ) +
            (1 - (V2.card : ℝ) / (G.vertices : ℝ) - (V3.card : ℝ) / (G.vertices : ℝ)) * (2 / π) +
            ((2 : ℝ) ^ ((5 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 20000 * ξ ^ c)
          = (V3.card : ℝ) / (G.vertices : ℝ) +
            (1 - (V2.card : ℝ) / (G.vertices : ℝ) - (V3.card : ℝ) / (G.vertices : ℝ)) * (2 / π) +
            ((2 * (2 : ℝ) ^ ((1 : ℝ) / 4)) * (π ^ ((5 : ℝ) / 4) / π) * √lam + 20000 * ξ ^ c) := by
            rw [h2pow, hpipow]
        _ = (2 / π) * (1 - (V2.card : ℝ) / (G.vertices : ℝ) +
              (π / 2 - 1) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
              (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((5 : ℝ) / 4) * √lam + 10000 * π * ξ ^ c) := by
            field_simp [hpi_ne]; ring
    linarith only [hS_step, hlam_term, h2pi_term, halg]
  set t : ℝ := 1 - (V2.card : ℝ) / (G.vertices : ℝ) +
      (π / 2 - 1) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
      (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((5 : ℝ) / 4) * √lam + 10000 * π * ξ ^ c
  have ht_nn : 0 ≤ t := by
    have hV2_le1 : (V2.card : ℝ) / (G.vertices : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast (Finset.card_le_univ V2).trans_eq (Fintype.card_fin G.vertices)
    have hpi2 : 0 ≤ π / 2 - 1 := by linarith only [Real.pi_gt_three]
    have h3nn : 0 ≤ (π / 2 - 1) * ((V3.card : ℝ) / (G.vertices : ℝ)) :=
      mul_nonneg hpi2 (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    have h4nn : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((5 : ℝ) / 4) * √lam := by positivity
    have h5nn : 0 ≤ 10000 * π * ξ ^ c := by positivity
    dsimp only [t]; linarith only [hV2_le1, h3nn, h4nn, h5nn]
  have hsqrtS_le : √S ≤ √(2 / π) * (1 + (t - 1) / 2) := by
    calc √S ≤ √((2 / π) * t) := Real.sqrt_le_sqrt hS_ub
      _ = √(2 / π) * √t := Real.sqrt_mul (by positivity) t
      _ ≤ √(2 / π) * (1 + (t - 1) / 2) :=
          mul_le_mul_of_nonneg_left (sqrt_le_one_add_half_sub ht_nn) (Real.sqrt_nonneg _)
  have hsqrtS_le1 : √S ≤ 1 := (Real.sqrt_le_sqrt hS_le1).trans_eq Real.sqrt_one
  have hprod_ub : √S * (√(2 / π) + ξ ^ c) ≤
      2 / π - (V2.card : ℝ) / (π * (G.vertices : ℝ)) +
      (1 / 2 - 1 / π) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
      (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 10001 * ξ ^ c := by
    have h1 : √S * √(2 / π) ≤ (2 / π) * (1 + (t - 1) / 2) := by
      have h1a := mul_le_mul_of_nonneg_right hsqrtS_le (Real.sqrt_nonneg (2 / π))
      have hsq : √(2 / π) * (1 + (t - 1) / 2) * √(2 / π) = (2 / π) * (1 + (t - 1) / 2) := by
        have hmul : √(2 / π) * √(2 / π) = 2 / π := Real.mul_self_sqrt (by positivity)
        calc √(2 / π) * (1 + (t - 1) / 2) * √(2 / π)
            = (√(2 / π) * √(2 / π)) * (1 + (t - 1) / 2) := by ring
          _ = (2 / π) * (1 + (t - 1) / 2) := by rw [hmul]
      linarith only [h1a, hsq]
    have h2 : √S * ξ ^ c ≤ ξ ^ c := mul_le_of_le_one_left hξc_pos.le hsqrtS_le1
    have hpipow : π ^ ((5 : ℝ) / 4) / π = π ^ ((1 : ℝ) / 4) := by
      conv_lhs => arg 2; rw [← Real.rpow_one π]
      rw [← Real.rpow_sub Real.pi_pos]; congr 1; norm_num
    have halg2 : (2 / π) * (1 + (t - 1) / 2) =
        2 / π - (V2.card : ℝ) / (π * (G.vertices : ℝ)) +
        (1 / 2 - 1 / π) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
        (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 10000 * ξ ^ c := by
      dsimp only [t]
      rw [← hpipow]
      have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne]; ring
    rw [mul_add]; linarith only [h1, h2, halg2]
  have hV2_sub : (V2.card : ℝ) / (2 * π * (G.vertices : ℝ)) -
      (V2.card : ℝ) / (π * (G.vertices : ℝ)) =
      -((V2.card : ℝ) / (2 * π * (G.vertices : ℝ))) := by
    set y : ℝ := π * (G.vertices : ℝ)
    have hy : y ≠ 0 := mul_ne_zero Real.pi_pos.ne' hn_pos.ne'
    have h2y : 2 * π * (G.vertices : ℝ) = 2 * y := by dsimp only [y]; ring
    rw [h2y, div_sub_div _ _ (mul_ne_zero two_ne_zero hy) hy, ← neg_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hy) hy) (mul_ne_zero two_ne_zero hy)]
    ring
  linarith only [hV2_sum, hcs_V2Bar, hprod_ub, hV2_sub]

/-- **Lemma 3.2 (Lower Bound on `|V̄_3|`)**: under repaired smoothness `J ≥ 2 · T⁴ / ξ`
(`R > 0`, `T > 0`, `0 < ξ ≤ 1`, `G.opt ≤ ξ`) and `lam ∈ (0, 1)`, for any `±1`-valued maximizers
`f, g` of `⟨f, davieReedsOp lam G g⟩`, setting `c := 1 / 10000` and
`δ := 2 / π + 3 · ξ^c - ⟨F₁ f, P F₁ g⟩`, the fraction of vertices outside `goodVerticesV3Bar`
satisfies `|V \ V̄_3| / n ≤ 1005 · δ + (2 π)^(5/4) · √lam + 65000 · ξ^c`. -/
theorem davieReeds_goodVertices_lower_bound {R L d T : ℕ} {J ξ lam : ℝ}
    {G : SmoothLabelCover R L} (hR : 0 < R) (hT : 0 < T)
    (hvalid : G.IsValid d T J) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hopt : G.opt ≤ ξ) (hJ : 2 * (T : ℝ) ^ 4 / ξ ≤ J)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g : Fin G.vertices → (Fin R → Bool) → ℝ}
    (hf : ∀ v x, f v x = 1 ∨ f v x = -1) (hg : ∀ v x, g v x = 1 ∨ g v x = -1)
    (hmax : ∀ f' g' : Fin G.vertices → (Fin R → Bool) → ℝ,
      (∀ v x, f' v x = 1 ∨ f' v x = -1) → (∀ v x, g' v x = 1 ∨ g' v x = -1) →
      innerConcatHE f' (davieReedsOp lam G g') ≤ innerConcatHE f (davieReedsOp lam G g)) :
    let c : ℝ := 1 / 10000
    let δ : ℝ := 2 / π + 3 * ξ ^ c - innerConcatHF1 (concatF1 f) (consistencyProj G (concatF1 g))
    ((Finset.univ \ goodVerticesV3Bar G ξ f g).card : ℝ) / (G.vertices : ℝ) ≤
      1005 * δ + (2 * π) ^ ((5 : ℝ) / 4) * √lam + 65000 * ξ ^ c := by
  intro c δ
  have hwf := hvalid.1
  have hn_pos : (0 : ℝ) < (G.vertices : ℝ) := Nat.cast_pos.mpr hwf.1
  have : Nonempty (Fin G.vertices) := ⟨⟨0, hwf.1⟩⟩
  set wf := consistencyProj G (concatF1 f)
  set wg := consistencyProj G (concatF1 g)
  have hf_abs : ∀ v x, |f v x| ≤ 1 := fun v x => (abs_eq_one_of_pmOne (hf v x)).le
  have hg_abs : ∀ v x, |g v x| ≤ 1 := fun v x => (abs_eq_one_of_pmOne (hg v x)).le
  -- Monotonicity of powers of ξ ∈ (0, 1]
  have hξc_pos : 0 < ξ ^ c := Real.rpow_pos_of_pos hξ0 c
  have hξc_le1 : ξ ^ c ≤ 1 := Real.rpow_le_one hξ0.le hξ1 (by positivity)
  have hξ14_le : ξ ^ ((1 : ℝ) / 14) ≤ ξ ^ c :=
    Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num [c])
  have hξ28_le : ξ ^ ((1 : ℝ) / 28) ≤ ξ ^ c :=
    Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num [c])
  -- Equation (6): ‖wf‖_H, ‖wg‖_H ≤ √(2/π) + ξ^c and squares ≤ 2/π + 3 ξ^c
  have hwf_norm : normConcatHF1 wf ≤ √(2 / π) + ξ ^ c :=
    consistencyProj_norm_le hR hT hvalid hξ0 hξ1 hopt hJ hf_abs
  have hwg_norm : normConcatHF1 wg ≤ √(2 / π) + ξ ^ c :=
    consistencyProj_norm_le hR hT hvalid hξ0 hξ1 hopt hJ hg_abs
  have hwf_le1 : normConcatHF1 wf ≤ 1 := normConcatHF1_consistencyProj_concatF1_le_one G hf_abs
  have hwg_le1 : normConcatHF1 wg ≤ 1 := normConcatHF1_consistencyProj_concatF1_le_one G hg_abs
  have hsqrt2pi_lt1 : √(2 / π) < 1 := by
    rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hsq_bound : (√(2 / π) + ξ ^ c) ^ 2 ≤ 2 / π + 3 * ξ ^ c := by
    rw [add_sq, Real.sq_sqrt (by positivity)]
    have hsqc : (ξ ^ c) ^ 2 ≤ ξ ^ c := by nlinarith
    nlinarith [Real.sqrt_nonneg (2 / π)]
  have hwf_sq : normConcatHF1 wf ^ 2 ≤ 2 / π + 3 * ξ ^ c :=
    (pow_le_pow_left₀ (normConcatHF1_nonneg wf) hwf_norm 2).trans hsq_bound
  have hwg_sq : normConcatHF1 wg ^ 2 ≤ 2 / π + 3 * ξ ^ c :=
    (pow_le_pow_left₀ (normConcatHF1_nonneg wg) hwg_norm 2).trans hsq_bound
  have hinner_eq : innerConcatHF1 wf wg = 2 / π + 3 * ξ ^ c - δ := by
    dsimp only [δ, wf, wg]
    rw [innerConcatHF1_consistencyProj_self]; ring
  have hδ_nn : 0 ≤ δ := by
    have hcs := innerConcatHF1_le_mul_norm wf wg
    have hprod : normConcatHF1 wf * normConcatHF1 wg ≤ (√(2 / π) + ξ ^ c) ^ 2 := by
      rw [sq]
      exact mul_le_mul hwf_norm hwg_norm (normConcatHF1_nonneg wg) (by positivity)
    linarith
  -- Equation (7): ‖wf - wg‖_H^2 ≤ 2 δ
  have hdiff_sq : normConcatHF1 (wf - wg) ^ 2 ≤ 2 * δ := by
    rw [normConcatHF1_sub_sq]; linarith
  -- Equation (11): ⟨F₁ g, P F₁ g⟩ = ‖wg‖_H^2 ≥ 2/π + 3 ξ^c - 2 δ
  have hwg_sq_lb : 2 / π + 3 * ξ ^ c - 2 * δ ≤ innerConcatHF1 (concatF1 g) wg := by
    have hge0 : 0 ≤ normConcatHF1 (wf - wg) ^ 2 := sq_nonneg _
    rw [normConcatHF1_sub_sq] at hge0
    have hproj : innerConcatHF1 (concatF1 g) wg = normConcatHF1 wg ^ 2 := by
      rw [normConcatHF1_sq, innerConcatHF1_consistencyProj_self]
    linarith
  -- Define vertex partition sets V0, V1, V1Bar, V2, V2Bar, V3, V3Bar
  let V0f := Finset.univ.filter fun v : Fin G.vertices => ξ ^ (-(1 : ℝ) / 28) < ellPNorm 2 (wf v)
  let V0g := Finset.univ.filter fun v : Fin G.vertices => ξ ^ (-(1 : ℝ) / 28) < ellPNorm 2 (wg v)
  let V0 := V0f ∪ V0g
  let V1f := (Finset.univ \ V0).filter fun v => ξ ^ ((1 : ℝ) / 14) < ellPNorm ⊤ (wf v)
  let V1g := (Finset.univ \ V0).filter fun v => ξ ^ ((1 : ℝ) / 14) < ellPNorm ⊤ (wg v)
  let V1 := V1f ∪ V1g
  let V1Bar := Finset.univ \ (V0 ∪ V1)
  let V2 := V1Bar.filter fun v => ellPNorm 2 (wg v) < 1 / (2 * π)
  let V2Bar := V1Bar \ V2
  let V3 := V2Bar.filter fun v => ellPNorm 2 (wf v) < 1 / (4 * π)
  let V3Bar := V2Bar \ V3
  have hV3Bar_eq : V3Bar = goodVerticesV3Bar G ξ f g := by
    ext v
    simp only [V3Bar, V3, V2Bar, V2, V1Bar, V1, V1f, V1g, V0, V0f, V0g, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, mem_goodVerticesV3Bar_iff,
      not_or, not_and, not_lt]
    constructor
    · rintro ⟨⟨⟨⟨h0f, h0g⟩, h1f, h1g⟩, h2⟩, h3⟩
      exact ⟨h0f, h0g, h1f ⟨h0f, h0g⟩, h1g ⟨h0f, h0g⟩, h2 ⟨⟨h0f, h0g⟩, h1f, h1g⟩,
        h3 ⟨⟨⟨h0f, h0g⟩, h1f, h1g⟩, h2⟩⟩
    · rintro ⟨h0f, h0g, h1f, h1g, h2, h3⟩
      exact ⟨⟨⟨⟨h0f, h0g⟩, fun _ => h1f, fun _ => h1g⟩, fun _ => h2⟩, fun _ => h3⟩
  -- Equation (10): |V0f| / n ≤ ξ^(1/14), |V0g| / n ≤ ξ^(1/14)
  have hV0_bound : ∀ (w : Fin G.vertices → Fin R → ℝ), normConcatHF1 w ≤ 1 →
      ((Finset.univ.filter fun v => ξ ^ (-(1 : ℝ) / 28) < ellPNorm 2 (w v)).card : ℝ) /
        (G.vertices : ℝ) ≤ ξ ^ ((1 : ℝ) / 14) := by
    intro w hw1
    let S := Finset.univ.filter fun v : Fin G.vertices => ξ ^ (-(1 : ℝ) / 28) < ellPNorm 2 (w v)
    have hpow_sq : (ξ ^ (-(1 : ℝ) / 28)) ^ 2 = ξ ^ (-(1 : ℝ) / 14) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]; congr 1; norm_num
    have hsum_le : (S.card : ℝ) * ξ ^ (-(1 : ℝ) / 14) ≤
        ∑ v : Fin G.vertices, ellPNorm 2 (w v) ^ 2 := by
      calc (S.card : ℝ) * ξ ^ (-(1 : ℝ) / 14)
          = ∑ _v ∈ S, (ξ ^ (-(1 : ℝ) / 28)) ^ 2 := by
            rw [hpow_sq, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ S, ellPNorm 2 (w v) ^ 2 := Finset.sum_le_sum fun v hv => by
            have hlt : ξ ^ (-(1 : ℝ) / 28) < ellPNorm 2 (w v) := (Finset.mem_filter.mp hv).2
            exact pow_le_pow_left₀ (Real.rpow_nonneg hξ0.le _) hlt.le 2
        _ ≤ ∑ v : Fin G.vertices, ellPNorm 2 (w v) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
    have hdiv := div_le_div_of_nonneg_right hsum_le hn_pos.le
    rw [sum_ellPNorm_two_sq_div hwf.1 w, mul_div_right_comm] at hdiv
    have hsq1 : normConcatHF1 w ^ 2 ≤ 1 := by nlinarith [normConcatHF1_nonneg w]
    have hmul := mul_le_mul_of_nonneg_right (hdiv.trans hsq1)
      (Real.rpow_nonneg hξ0.le ((1 : ℝ) / 14))
    have hcancel : ξ ^ (-(1 : ℝ) / 14) * ξ ^ ((1 : ℝ) / 14) = 1 := by
      rw [← Real.rpow_add hξ0]; norm_num
    rw [mul_assoc, hcancel, mul_one, one_mul] at hmul
    exact hmul
  have hV0f_le : (V0f.card : ℝ) / (G.vertices : ℝ) ≤ ξ ^ ((1 : ℝ) / 14) := hV0_bound wf hwf_le1
  have hV0g_le : (V0g.card : ℝ) / (G.vertices : ℝ) ≤ ξ ^ ((1 : ℝ) / 14) := hV0_bound wg hwg_le1
  have hV0_le : (V0.card : ℝ) / (G.vertices : ℝ) ≤ 2 * ξ ^ ((1 : ℝ) / 14) := by
    have hu : (V0.card : ℝ) ≤ (V0f.card : ℝ) + (V0g.card : ℝ) := by
      exact_mod_cast Finset.card_union_le V0f V0g
    have := div_le_div_of_nonneg_right hu hn_pos.le
    rw [add_div] at this; linarith
  -- Lemma 2.8 bound on |V1f| / n and |V1g| / n
  have hV1f_le : (V1f.card : ℝ) / (G.vertices : ℝ) ≤ 32 * ξ ^ ((1 : ℝ) / 14) := by
    have hsub : V1f ⊆ Finset.univ.filter fun v : Fin G.vertices =>
        ξ ^ ((1 : ℝ) / 14) < ellPNorm ⊤ (wf v) ∧ ellPNorm 2 (wf v) ≤ ξ ^ (-(1 : ℝ) / 28) := by
      intro v hv
      simp only [V1f, V0, V0f, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_univ, true_and, not_or, not_lt] at hv ⊢
      exact ⟨hv.2, hv.1.1⟩
    have hcard : (V1f.card : ℝ) ≤ 32 * ξ ^ ((1 : ℝ) / 14) * (G.vertices : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (consistencyProj_influential_card_le hR hT hvalid hξ0 hξ1 hopt hJ f)
    exact (div_le_iff₀ hn_pos).mpr hcard
  have hV1g_le : (V1g.card : ℝ) / (G.vertices : ℝ) ≤ 32 * ξ ^ ((1 : ℝ) / 14) := by
    have hsub : V1g ⊆ Finset.univ.filter fun v : Fin G.vertices =>
        ξ ^ ((1 : ℝ) / 14) < ellPNorm ⊤ (wg v) ∧ ellPNorm 2 (wg v) ≤ ξ ^ (-(1 : ℝ) / 28) := by
      intro v hv
      simp only [V1g, V0, V0g, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_univ, true_and, not_or, not_lt] at hv ⊢
      exact ⟨hv.2, hv.1.2⟩
    have hcard : (V1g.card : ℝ) ≤ 32 * ξ ^ ((1 : ℝ) / 14) * (G.vertices : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (consistencyProj_influential_card_le hR hT hvalid hξ0 hξ1 hopt hJ g)
    exact (div_le_iff₀ hn_pos).mpr hcard
  have hV1_le : (V1.card : ℝ) / (G.vertices : ℝ) ≤ 64 * ξ ^ ((1 : ℝ) / 14) := by
    have hu : (V1.card : ℝ) ≤ (V1f.card : ℝ) + (V1g.card : ℝ) := by
      exact_mod_cast Finset.card_union_le V1f V1g
    have := div_le_div_of_nonneg_right hu hn_pos.le
    rw [add_div] at this; linarith
  -- Equation (9): |V3| / n ≤ 32 π^2 δ
  have hV3_le : (V3.card : ℝ) / (G.vertices : ℝ) ≤ 32 * π ^ 2 * δ := by
    have hsum_V3 : (V3.card : ℝ) / (16 * π ^ 2) ≤
        ∑ v : Fin G.vertices, ellPNorm 2 ((wf - wg) v) ^ 2 := by
      calc (V3.card : ℝ) / (16 * π ^ 2)
          = ∑ _v ∈ V3, (1 / (4 * π)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ v ∈ V3, ellPNorm 2 ((wf - wg) v) ^ 2 := Finset.sum_le_sum fun v hv => by
            have hv2 : 1 / (2 * π) ≤ ellPNorm 2 (wg v) := by
              have hmem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
              simp only [V2, Finset.mem_filter, not_and, not_lt] at hmem
              exact hmem (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
            have hv3 : ellPNorm 2 (wf v) < 1 / (4 * π) := (Finset.mem_filter.mp hv).2
            have hdiff_v : 1 / (4 * π) ≤ ellPNorm 2 ((wf - wg) v) := by
              have htri : ellPNorm 2 (wg v) - ellPNorm 2 (wf v) ≤ ellPNorm 2 ((wf - wg) v) :=
                ellPNorm_two_rev_triangle (wf v) (wg v)
              have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
              have hsub : 1 / (2 * π) - 1 / (4 * π) = 1 / (4 * π) := by field_simp; ring
              linarith only [hv2, hv3, htri, hsub]
            exact pow_le_pow_left₀ (by positivity) hdiff_v 2
        _ ≤ ∑ v : Fin G.vertices, ellPNorm 2 ((wf - wg) v) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
    have hdiv := div_le_div_of_nonneg_right hsum_V3 hn_pos.le
    rw [sum_ellPNorm_two_sq_div hwf.1 (wf - wg), div_right_comm] at hdiv
    have hle2 : ((V3.card : ℝ) / (G.vertices : ℝ)) / (16 * π ^ 2) ≤ 2 * δ := hdiv.trans hdiff_sq
    have hmul := mul_le_mul_of_nonneg_right hle2 (by positivity : (0 : ℝ) ≤ 16 * π ^ 2)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    linarith only [hmul]
  -- Equation (12): split ⟨F₁ g, wg⟩ into V1Bar and V0 ∪ V1
  have hsplit_inner : innerConcatHF1 (concatF1 g) wg ≤
      (∑ v ∈ V1Bar, √(levelWeight 1 (g v)) * ellPNorm 2 (wg v)) / (G.vertices : ℝ) +
      (∑ v ∈ V0 ∪ V1, ellPNorm 2 (wg v)) / (G.vertices : ℝ) := by
    rw [innerConcatHF1_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hpart : (Finset.univ : Finset (Fin G.vertices)) = V1Bar ∪ (V0 ∪ V1) :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
    have hdisj : Disjoint V1Bar (V0 ∪ V1) := disjoint_sdiff_self_left
    rw [hpart, Finset.sum_union hdisj]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun v _ => ?_
      rw [concatF1_apply]
      have hcs := innerHF1_le_mul_norm (linearFourier (g v)) (wg v)
      rw [normHF1_eq_ellPNorm_two (wg v), ← Real.sqrt_sq (normHF1_nonneg (linearFourier (g v))),
        ← levelWeight_one_eq_normHF1_sq] at hcs
      exact hcs
    · refine Finset.sum_le_sum fun v _ => ?_
      rw [concatF1_apply]
      have hcs := innerHF1_le_mul_norm (linearFourier (g v)) (wg v)
      have hW1 : normHF1 (linearFourier (g v)) ≤ 1 := by
        have h1 := levelWeight_one_le_one_of_pmOne (hg v)
        rw [levelWeight_one_eq_normHF1_sq] at h1
        nlinarith only [h1, normHF1_nonneg (linearFourier (g v))]
      rw [normHF1_eq_ellPNorm_two (wg v)] at hcs
      exact hcs.trans (mul_le_of_le_one_left (ellPNorm_nonneg 2 _) hW1)
  -- Equation (13): error sum over V0 ∪ V1 ≤ 66 ξ^c
  have herr_sum : (∑ v ∈ V0 ∪ V1, ellPNorm 2 (wg v)) / (G.vertices : ℝ) ≤ 66 * ξ ^ c := by
    have hpt (v : Fin G.vertices) (hv : v ∈ V0 ∪ V1) :
        ellPNorm 2 (wg v) ≤
          (if v ∈ V0g then ξ ^ ((1 : ℝ) / 28) * ellPNorm 2 (wg v) ^ 2 else 0) +
          (if v ∈ V1 ∪ V0f then ξ ^ (-(1 : ℝ) / 28) else 0) := by
      by_cases hvg : v ∈ V0g
      · simp only [hvg, ↓reduceIte]
        have hgt : ξ ^ (-(1 : ℝ) / 28) < ellPNorm 2 (wg v) := (Finset.mem_filter.mp hvg).2
        have hmul1 : 1 ≤ ξ ^ ((1 : ℝ) / 28) * ellPNorm 2 (wg v) := by
          have h1 := mul_le_mul_of_nonneg_left hgt.le (Real.rpow_nonneg hξ0.le ((1 : ℝ) / 28))
          have hc : ξ ^ ((1 : ℝ) / 28) * ξ ^ (-(1 : ℝ) / 28) = 1 := by
            rw [← Real.rpow_add hξ0]; norm_num
          linarith only [h1, hc]
        have hle : ellPNorm 2 (wg v) ≤ ξ ^ ((1 : ℝ) / 28) * ellPNorm 2 (wg v) ^ 2 := by
          have h2 := mul_le_mul_of_nonneg_right hmul1 (ellPNorm_nonneg 2 (wg v))
          nlinarith only [h2]
        have hnn2 : 0 ≤ (if v ∈ V1 ∪ V0f then ξ ^ (-(1 : ℝ) / 28) else 0) := by
          split_ifs <;> positivity
        linarith only [hle, hnn2]
      · simp only [hvg, ↓reduceIte, zero_add]
        have hv_in : v ∈ V1 ∪ V0f := by
          simp only [V0, Finset.mem_union] at hv ⊢
          rcases hv with (h | h) | h
          · exact Or.inr h
          · exact absurd h hvg
          · exact Or.inl h
        simp only [hv_in, ↓reduceIte]
        have hle : ellPNorm 2 (wg v) ≤ ξ ^ (-(1 : ℝ) / 28) := by
          simpa [V0g] using hvg
        exact hle
    have hsum1 : ∑ v ∈ V0 ∪ V1, ellPNorm 2 (wg v) ≤
        ξ ^ ((1 : ℝ) / 28) * (∑ v : Fin G.vertices, ellPNorm 2 (wg v) ^ 2) +
        ((V1.card : ℝ) + (V0f.card : ℝ)) * ξ ^ (-(1 : ℝ) / 28) := by
      calc ∑ v ∈ V0 ∪ V1, ellPNorm 2 (wg v)
          ≤ ∑ v ∈ V0 ∪ V1, ((if v ∈ V0g then ξ ^ ((1 : ℝ) / 28) * ellPNorm 2 (wg v) ^ 2 else 0) +
              (if v ∈ V1 ∪ V0f then ξ ^ (-(1 : ℝ) / 28) else 0)) := Finset.sum_le_sum hpt
        _ = (∑ v ∈ V0 ∪ V1, if v ∈ V0g then ξ ^ ((1 : ℝ) / 28) * ellPNorm 2 (wg v) ^ 2 else 0) +
            (∑ v ∈ V0 ∪ V1, if v ∈ V1 ∪ V0f then ξ ^ (-(1 : ℝ) / 28) else 0) :=
            Finset.sum_add_distrib
        _ ≤ (∑ v : Fin G.vertices, ξ ^ ((1 : ℝ) / 28) * ellPNorm 2 (wg v) ^ 2) +
            (∑ _v ∈ V1 ∪ V0f, ξ ^ (-(1 : ℝ) / 28)) := by
            refine add_le_add ?_ ?_
            · refine (Finset.sum_le_sum fun v _ => ?_).trans
                (Finset.sum_le_univ_sum_of_nonneg fun v => by positivity)
              split_ifs
              · exact le_rfl
              · positivity
            · rw [Finset.sum_ite_mem]
              exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                fun _ _ _ => by positivity
        _ ≤ ξ ^ ((1 : ℝ) / 28) * (∑ v : Fin G.vertices, ellPNorm 2 (wg v) ^ 2) +
            ((V1.card : ℝ) + (V0f.card : ℝ)) * ξ ^ (-(1 : ℝ) / 28) := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact_mod_cast Finset.card_union_le V1 V0f
    have hdiv := div_le_div_of_nonneg_right hsum1 hn_pos.le
    rw [add_div, mul_div_assoc, sum_ellPNorm_two_sq_div hwf.1 wg, mul_div_right_comm,
      add_div] at hdiv
    have hwg_sq1 : normConcatHF1 wg ^ 2 ≤ 1 := by nlinarith only [hwg_le1, normConcatHF1_nonneg wg]
    have ht1 : ξ ^ ((1 : ℝ) / 28) * normConcatHF1 wg ^ 2 ≤ ξ ^ ((1 : ℝ) / 28) := by
      nlinarith only [hwg_sq1, Real.rpow_nonneg hξ0.le ((1 : ℝ) / 28)]
    have hpow28 : ξ ^ ((1 : ℝ) / 14) * ξ ^ (-(1 : ℝ) / 28) = ξ ^ ((1 : ℝ) / 28) := by
      rw [← Real.rpow_add hξ0]; congr 1; norm_num
    have ht2 : ((V1.card : ℝ) / (G.vertices : ℝ) + (V0f.card : ℝ) / (G.vertices : ℝ)) *
        ξ ^ (-(1 : ℝ) / 28) ≤ 65 * ξ ^ ((1 : ℝ) / 28) := by
      have h1 : (V1.card : ℝ) / (G.vertices : ℝ) + (V0f.card : ℝ) / (G.vertices : ℝ) ≤
          65 * ξ ^ ((1 : ℝ) / 14) := by linarith only [hV1_le, hV0f_le]
      calc ((V1.card : ℝ) / (G.vertices : ℝ) + (V0f.card : ℝ) / (G.vertices : ℝ)) *
            ξ ^ (-(1 : ℝ) / 28)
          ≤ (65 * ξ ^ ((1 : ℝ) / 14)) * ξ ^ (-(1 : ℝ) / 28) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 65 * (ξ ^ ((1 : ℝ) / 14) * ξ ^ (-(1 : ℝ) / 28)) := by ring
        _ = 65 * ξ ^ ((1 : ℝ) / 28) := by rw [hpow28]
    linarith only [hdiv, ht1, ht2, hξ28_le]
  -- Equation (14): main sum over V1Bar = V2 ∪ V2Bar
  have hmain_sum : (∑ v ∈ V1Bar, √(levelWeight 1 (g v)) * ellPNorm 2 (wg v)) / (G.vertices : ℝ) ≤
      2 / π - (V2.card : ℝ) / (2 * π * (G.vertices : ℝ)) +
      (1 / 2 - 1 / π) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
      (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 10001 * ξ ^ c :=
    davieReeds_main_sum_bound hwf hξ0 hξ1 hlam0 hlam1 hf hg
      (maximizer_eq_sgn_davieReedsOp hwf hf hg hmax).1 hwg_norm V1Bar V2 V3
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun v hv => (Finset.mem_filter.mp hv).2.le) hV3Bar_eq
  -- Combine lower bound (11) with upper bounds (12), (13), (14) to bound |V2| / n
  have hV2_le : (V2.card : ℝ) / (G.vertices : ℝ) ≤
      4 * π * δ + (π - 2) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
      (2 * π) ^ ((5 : ℝ) / 4) * √lam + 20134 * π * ξ ^ c := by
    have hraw : (V2.card : ℝ) / (2 * π * (G.vertices : ℝ)) ≤
        2 * δ + (1 / 2 - 1 / π) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
        (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 10067 * ξ ^ c := by
      linarith only [hwg_sq_lb, hsplit_inner, herr_sum, hmain_sum, hξc_pos]
    have hmul := mul_le_mul_of_nonneg_left hraw (by positivity : (0 : ℝ) ≤ 2 * π)
    have hL : 2 * π * ((V2.card : ℝ) / (2 * π * (G.vertices : ℝ))) =
        (V2.card : ℝ) / (G.vertices : ℝ) := by
      have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne, hn_pos.ne']
    have h2pi_pow : 2 * π * ((2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((1 : ℝ) / 4)) =
        (2 * π) ^ ((5 : ℝ) / 4) := by
      rw [Real.mul_rpow (by positivity) Real.pi_pos.le]
      have h2p : (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((5 : ℝ) / 4) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; norm_num
      have hpp : π * π ^ ((1 : ℝ) / 4) = π ^ ((5 : ℝ) / 4) := by
        conv_lhs => arg 1; rw [← Real.rpow_one π]
        rw [← Real.rpow_add Real.pi_pos]; congr 1; norm_num
      calc 2 * π * ((2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((1 : ℝ) / 4))
          = (2 * (2 : ℝ) ^ ((1 : ℝ) / 4)) * (π * π ^ ((1 : ℝ) / 4)) := by ring
        _ = (2 : ℝ) ^ ((5 : ℝ) / 4) * π ^ ((5 : ℝ) / 4) := by rw [h2p, hpp]
    have hR : 2 * π * (2 * δ + (1 / 2 - 1 / π) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
        (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 10067 * ξ ^ c) =
        4 * π * δ + (π - 2) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
        (2 * π) ^ ((5 : ℝ) / 4) * √lam + 20134 * π * ξ ^ c := by
      have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
      calc 2 * π * (2 * δ + (1 / 2 - 1 / π) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
              (2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((1 : ℝ) / 4) * √lam + 10067 * ξ ^ c)
          = 4 * π * δ + (2 * π * (1 / 2 - 1 / π)) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
            (2 * π * ((2 : ℝ) ^ ((1 : ℝ) / 4) * π ^ ((1 : ℝ) / 4))) * √lam +
            20134 * π * ξ ^ c := by ring
        _ = 4 * π * δ + (π - 2) * ((V3.card : ℝ) / (G.vertices : ℝ)) +
            (2 * π) ^ ((5 : ℝ) / 4) * √lam + 20134 * π * ξ ^ c := by
            rw [h2pi_pow]; field_simp [hpi_ne]
    linarith only [hmul, hL, hR]
  -- Combine |V \ V̄_3| ≤ |V0| + |V1| + |V2| + |V3|
  have hcover : Finset.univ \ goodVerticesV3Bar G ξ f g ⊆ V0 ∪ V1 ∪ V2 ∪ V3 := by
    rw [← hV3Bar_eq]
    intro v hv
    have hnot : v ∉ V3Bar := (Finset.mem_sdiff.mp hv).2
    by_cases h3 : v ∈ V3
    · exact Finset.mem_union_right _ h3
    · have hnot2b : v ∉ V2Bar := fun h => hnot (Finset.mem_sdiff.mpr ⟨h, h3⟩)
      by_cases h2 : v ∈ V2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      · have hnot1b : v ∉ V1Bar := fun h => hnot2b (Finset.mem_sdiff.mpr ⟨h, h2⟩)
        have h01 : v ∈ V0 ∪ V1 :=
          by_contra fun h => hnot1b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ h01)
  have hcard_bad : ((Finset.univ \ goodVerticesV3Bar G ξ f g).card : ℝ) / (G.vertices : ℝ) ≤
      (V0.card : ℝ) / (G.vertices : ℝ) + (V1.card : ℝ) / (G.vertices : ℝ) +
      (V2.card : ℝ) / (G.vertices : ℝ) + (V3.card : ℝ) / (G.vertices : ℝ) := by
    have hnat : (Finset.univ \ goodVerticesV3Bar G ξ f g).card ≤
        V0.card + V1.card + V2.card + V3.card :=
      (Finset.card_le_card hcover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            (Finset.card_union_le _ _) _)) _))
    have hcast : ((Finset.univ \ goodVerticesV3Bar G ξ f g).card : ℝ) ≤
        (V0.card : ℝ) + (V1.card : ℝ) + (V2.card : ℝ) + (V3.card : ℝ) := by
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hcast hn_pos.le
    simpa only [add_div] using hdiv
  have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_lt : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_m1_nn : 0 ≤ π - 1 := by linarith only [hpi_gt]
  have hV3_mul : (π - 1) * ((V3.card : ℝ) / (G.vertices : ℝ)) ≤ (π - 1) * (32 * π ^ 2 * δ) :=
    mul_le_mul_of_nonneg_left hV3_le hpi_m1_nn
  have hcoeff_δ : 4 * π + (π - 1) * (32 * π ^ 2) ≤ 1005 := by nlinarith only [hpi_gt, hpi_lt]
  have hcoeff_ξ : 66 + 20134 * π ≤ 65000 := by linarith only [hpi_lt]
  have hδ_term : (4 * π + (π - 1) * (32 * π ^ 2)) * δ ≤ 1005 * δ :=
    mul_le_mul_of_nonneg_right hcoeff_δ hδ_nn
  have hξ_term : (66 + 20134 * π) * ξ ^ c ≤ 65000 * ξ ^ c :=
    mul_le_mul_of_nonneg_right hcoeff_ξ hξc_pos.le
  linarith only [hcard_bad, hV0_le, hV1_le, hV2_le, hV3_mul, hδ_term, hξ_term, hξ14_le]

/-! ### Repaired Lemma 3.3 (Closeness of Maximizers `f, g`) -/

/-- **Repaired Lemma 3.3 (Closeness of Maximizers)**: under repaired smoothness `J ≥ 2 · T⁴ / ξ`
(`R > 0`, `T > 0`, `0 < ξ ≤ 1`, `G.opt ≤ ξ`) and `lam ∈ (0, 1)`, any `±1`-valued maximizers
`f, g` of `⟨f, davieReedsOp lam G g⟩` satisfy
`1 - 2^(9/4) π^(5/4) √lam - 16 √(2 π) lam - 4 π √2 √δ - 2010 δ - 132000 ξ^(1/10000) ≤ ⟨f, g⟩`,
where `δ := 2 / π + 3 ξ^(1/10000) - ⟨F₁ f, P F₁ g⟩`. -/
theorem davieReeds_maximizer_inner_ge {R L d T : ℕ} {J ξ lam : ℝ}
    {G : SmoothLabelCover R L} (hR : 0 < R) (hT : 0 < T)
    (hvalid : G.IsValid d T J) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hopt : G.opt ≤ ξ) (hJ : 2 * (T : ℝ) ^ 4 / ξ ≤ J)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g : Fin G.vertices → (Fin R → Bool) → ℝ}
    (hf : ∀ v x, f v x = 1 ∨ f v x = -1) (hg : ∀ v x, g v x = 1 ∨ g v x = -1)
    (hmax : ∀ f' g' : Fin G.vertices → (Fin R → Bool) → ℝ,
      (∀ v x, f' v x = 1 ∨ f' v x = -1) → (∀ v x, g' v x = 1 ∨ g' v x = -1) →
      innerConcatHE f' (davieReedsOp lam G g') ≤ innerConcatHE f (davieReedsOp lam G g)) :
    let c : ℝ := 1 / 10000
    let δ : ℝ := 2 / π + 3 * ξ ^ c - innerConcatHF1 (concatF1 f) (consistencyProj G (concatF1 g))
    1 - (2 : ℝ) ^ ((9 : ℝ) / 4) * π ^ ((5 : ℝ) / 4) * √lam - 16 * √(2 * π) * lam -
      4 * π * √2 * √δ - 2010 * δ - 132000 * ξ ^ c ≤ innerConcatHE f g := by
  intro c δ
  have hwf := hvalid.1
  have hn_pos : (0 : ℝ) < (G.vertices : ℝ) := Nat.cast_pos.mpr hwf.1
  have : Nonempty (Fin G.vertices) := ⟨⟨0, hwf.1⟩⟩
  set wf := consistencyProj G (concatF1 f)
  set wg := consistencyProj G (concatF1 g)
  set V3Bar := goodVerticesV3Bar G ξ f g
  set Bad := Finset.univ \ V3Bar
  have hξc_pos : 0 < ξ ^ c := Real.rpow_pos_of_pos hξ0 c
  have hξ14_le : ξ ^ ((1 : ℝ) / 14) ≤ ξ ^ c :=
    Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num [c])
  have hξ84_le : (ξ ^ ((1 : ℝ) / 14)) ^ ((1 : ℝ) / 6) ≤ ξ ^ c := by
    rw [← Real.rpow_mul hξ0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num [c])
  -- Lemma 3.2 bound on |Bad| / n
  have hBad := davieReeds_goodVertices_lower_bound hR hT hvalid hξ0 hξ1 hopt hJ hlam0 hlam1
    hf hg hmax
  -- Eq. (7): ‖wf - wg‖_H^2 ≤ 2 δ
  have hdiff_sq : normConcatHF1 (wf - wg) ^ 2 ≤ 2 * δ := by
    have hf_abs : ∀ v x, |f v x| ≤ 1 := fun v x => (abs_eq_one_of_pmOne (hf v x)).le
    have hg_abs : ∀ v x, |g v x| ≤ 1 := fun v x => (abs_eq_one_of_pmOne (hg v x)).le
    have hwf_norm := consistencyProj_norm_le hR hT hvalid hξ0 hξ1 hopt hJ hf_abs
    have hwg_norm := consistencyProj_norm_le hR hT hvalid hξ0 hξ1 hopt hJ hg_abs
    have hsqrt2pi_lt1 : √(2 / π) < 1 := by
      rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
    have hξc_le1 : ξ ^ c ≤ 1 := Real.rpow_le_one hξ0.le hξ1 (by positivity)
    have hsq_bound : (√(2 / π) + ξ ^ c) ^ 2 ≤ 2 / π + 3 * ξ ^ c := by
      rw [add_sq, Real.sq_sqrt (by positivity)]
      have hsqc : (ξ ^ c) ^ 2 ≤ ξ ^ c := by nlinarith only [hξc_pos, hξc_le1]
      nlinarith only [hsqrt2pi_lt1, hξc_pos, hsqc, Real.sqrt_nonneg (2 / π)]
    have hwf_sq : normConcatHF1 wf ^ 2 ≤ 2 / π + 3 * ξ ^ c :=
      (pow_le_pow_left₀ (normConcatHF1_nonneg wf) hwf_norm 2).trans hsq_bound
    have hwg_sq : normConcatHF1 wg ^ 2 ≤ 2 / π + 3 * ξ ^ c :=
      (pow_le_pow_left₀ (normConcatHF1_nonneg wg) hwg_norm 2).trans hsq_bound
    have hinner_eq : innerConcatHF1 wf wg = 2 / π + 3 * ξ ^ c - δ := by
      dsimp only [δ, wf, wg]; rw [innerConcatHF1_consistencyProj_self]; ring
    rw [normConcatHF1_sub_sq]; linarith only [hwf_sq, hwg_sq, hinner_eq]
  have hδ_nn : 0 ≤ δ := by linarith only [hdiff_sq, sq_nonneg (normConcatHF1 (wf - wg))]
  -- Split ⟨f, g⟩ into V3Bar and Bad
  have hfg_split : 1 - 2 * ((Bad.card : ℝ) / (G.vertices : ℝ)) -
      2 * ((∑ v ∈ V3Bar, (dens {x : Fin R → Bool | f v x ≠ g v x} : ℝ)) / (G.vertices : ℝ)) ≤
      innerConcatHE f g := by
    rw [innerConcatHE_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    have hpart : (Finset.univ : Finset (Fin G.vertices)) = V3Bar ∪ Bad := by
      ext v; simp only [Bad, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and]; tauto
    have hdisj : Disjoint V3Bar Bad := disjoint_sdiff_self_right
    rw [hpart, Finset.sum_union hdisj, add_div]
    have hBad_ge : -(Bad.card : ℝ) ≤ ∑ v ∈ Bad, innerHE (f v) (g v) := by
      calc -(Bad.card : ℝ) = ∑ _v ∈ Bad, (-1 : ℝ) := by simp
        _ ≤ ∑ v ∈ Bad, innerHE (f v) (g v) := Finset.sum_le_sum fun v _ => by
            rw [innerHE_eq_expect]
            calc (-1 : ℝ) = 𝔼 _x : Fin R → Bool, (-1 : ℝ) := by simp
              _ ≤ 𝔼 x : Fin R → Bool, f v x * g v x := Finset.expect_le_expect fun x _ => by
                  rcases hf v x with h1 | h1 <;> rcases hg v x with h2 | h2 <;> simp [h1, h2]
    have hV3_eq : ∑ v ∈ V3Bar, innerHE (f v) (g v) =
        (V3Bar.card : ℝ) - 2 * ∑ v ∈ V3Bar, (dens {x : Fin R → Bool | f v x ≠ g v x} : ℝ) := by
      have hpt (v : Fin G.vertices) :
          innerHE (f v) (g v) = 1 - 2 * (dens {x : Fin R → Bool | f v x ≠ g v x} : ℝ) := by
        rw [innerHE_eq_expect, ← Fintype.expect_boole]
        have heq : ∀ x : Fin R → Bool,
            f v x * g v x = 1 - 2 * (if f v x ≠ g v x then (1 : ℝ) else 0) := fun x => by
          rcases hf v x with h1 | h1 <;> rcases hg v x with h2 | h2 <;> simp [h1, h2] <;> norm_num
        simp_rw [heq, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
          ← Finset.mul_expect]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum]
    have hcard_sum :
        (V3Bar.card : ℝ) / (G.vertices : ℝ) + (Bad.card : ℝ) / (G.vertices : ℝ) = 1 := by
      rw [← add_div]
      have hnat : V3Bar.card + Bad.card = G.vertices := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hpart, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_add, hnat, div_self hn_pos.ne']
    have hBad_div : -((Bad.card : ℝ) / (G.vertices : ℝ)) ≤
        (∑ v ∈ Bad, innerHE (f v) (g v)) / (G.vertices : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hBad_ge hn_pos.le
    rw [hV3_eq, sub_div, mul_div_assoc]
    linarith only [hBad_div, hcard_sum]
  -- Bound the disagreement sum over V3Bar using Lemma 2.12 Part 1 and Repaired Lemma 2.13
  have ⟨hopt_g, hopt_f⟩ := maximizer_eq_sgn_davieReedsOp hwf hf hg hmax
  have hdis_v (v : Fin G.vertices) (hv : v ∈ V3Bar) :
      (dens {x : Fin R → Bool | f v x ≠ g v x} : ℝ) ≤
        8 * √(2 * π) * lam + 2 * π * ellPNorm 2 ((wf - wg) v) + (160 * π + 45) * ξ ^ c := by
    rw [mem_goodVerticesV3Bar_iff] at hv
    have htri : (dens {x : Fin R → Bool | f v x ≠ g v x} : ℝ) ≤
        (dens {x : Fin R → Bool | f v x ≠ ltf (wg v) 0 x ∨
          f v x ≠ sgn (∑ j, wg v j * signVal (x j) - lam * g v x) ∨
          ∑ j, wg v j * signVal (x j) - lam * g v x = 0} : ℝ) +
        (dens {x : Fin R → Bool | g v x ≠ ltf (wf v) 0 x ∨
          g v x ≠ sgn (∑ j, wf v j * signVal (x j) - lam * f v x) ∨
          ∑ j, wf v j * signVal (x j) - lam * f v x = 0} : ℝ) +
        (dens {x : Fin R → Bool | ltf (wg v) 0 x ≠ ltf (wf v) 0 x} : ℝ) := by
      simp_rw [← Fintype.expect_boole]
      rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
      refine Finset.expect_le_expect fun x _ => ?_
      by_cases h1 : f v x = ltf (wg v) 0 x
      · by_cases h2 : g v x = ltf (wf v) 0 x
        · by_cases h3 : ltf (wg v) 0 x = ltf (wf v) 0 x
          · have heq : f v x = g v x := h1.trans (h3.trans h2.symm)
            simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte]
            split_ifs <;> norm_num
          · simp only [h3, ne_eq, not_false_eq_true, ↓reduceIte]
            split_ifs <;> norm_num
        · simp only [h2, ne_eq, not_false_eq_true, true_or, ↓reduceIte]
          split_ifs <;> norm_num
      · simp only [h1, ne_eq, not_false_eq_true, true_or, ↓reduceIte]
        split_ifs <;> norm_num
    have hwg_lb4 : 1 / (4 * π) ≤ ellPNorm 2 (wg v) := by
      have : 1 / (4 * π) ≤ 1 / (2 * π) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [Real.pi_pos]
      exact this.trans hv.2.2.2.2.1
    have h212_f := perturbedLTF_disagreement_le (wg v)
      (Real.rpow_nonneg hξ0.le ((1 : ℝ) / 14)) hlam0 hlam1 hwg_lb4 hv.2.2.2.1
      (g v) (f v) (fun x => abs_eq_one_of_pmOne (hg v x))
      (fun x => abs_eq_one_of_pmOne (hf v x)) (hopt_f v)
    have h212_g := perturbedLTF_disagreement_le (wf v)
      (Real.rpow_nonneg hξ0.le ((1 : ℝ) / 14)) hlam0 hlam1 hv.2.2.2.2.2 hv.2.2.1
      (f v) (g v) (fun x => abs_eq_one_of_pmOne (hf v x))
      (fun x => abs_eq_one_of_pmOne (hg v x)) (hopt_g v)
    have h213 := regularLTF_disagreement_le (wg v) (wf v)
      (Real.rpow_nonneg hξ0.le ((1 : ℝ) / 14)) hwg_lb4 hv.2.2.2.2.2 hv.2.2.2.1 hv.2.2.1
    have hsym : ellPNorm 2 (wg v - wf v) = ellPNorm 2 ((wf - wg) v) := by
      rw [ellPNorm_two, ellPNorm_two]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_; simp only [Pi.sub_apply]; ring
    rw [hsym] at h213
    have hpi_nn : 0 ≤ π := Real.pi_pos.le
    nlinarith
  have hdis_avg : (∑ v ∈ V3Bar, (dens {x : Fin R → Bool | f v x ≠ g v x} : ℝ)) / (G.vertices : ℝ) ≤
      8 * √(2 * π) * lam + 2 * π * √2 * √δ + (160 * π + 45) * ξ ^ c := by
    have hV3_le_n : (V3Bar.card : ℝ) / (G.vertices : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast (Finset.card_le_univ V3Bar).trans_eq (Fintype.card_fin G.vertices)
    have hcs_diff : (∑ v ∈ V3Bar, ellPNorm 2 ((wf - wg) v)) / (G.vertices : ℝ) ≤ √2 * √δ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq V3Bar (fun _ => (1 : ℝ))
        (fun v => ellPNorm 2 ((wf - wg) v))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hV3_le : (V3Bar.card : ℝ) ≤ (G.vertices : ℝ) := by
        exact_mod_cast (Finset.card_le_univ V3Bar).trans_eq (Fintype.card_fin G.vertices)
      have hsum2 : ∑ v ∈ V3Bar, ellPNorm 2 ((wf - wg) v) ^ 2 ≤
          (G.vertices : ℝ) * normConcatHF1 (wf - wg) ^ 2 := by
        rw [← sum_ellPNorm_two_sq_div hwf.1 (wf - wg), mul_div_cancel₀ _ hn_pos.ne']
        exact Finset.sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
      have hsq : ((∑ v ∈ V3Bar, ellPNorm 2 ((wf - wg) v)) / (G.vertices : ℝ)) ^ 2 ≤
          (√2 * √δ) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hδ_nn,
          div_le_iff₀ (pow_pos hn_pos 2)]
        have h1 : (V3Bar.card : ℝ) * (∑ v ∈ V3Bar, ellPNorm 2 ((wf - wg) v) ^ 2) ≤
            (G.vertices : ℝ) * ((G.vertices : ℝ) * (2 * δ)) := by
          refine mul_le_mul hV3_le (hsum2.trans (mul_le_mul_of_nonneg_left hdiff_sq hn_pos.le))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn_pos.le
        linarith
      have hnnL : 0 ≤ (∑ v ∈ V3Bar, ellPNorm 2 ((wf - wg) v)) / (G.vertices : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => ellPNorm_nonneg 2 _) hn_pos.le
      nlinarith [mul_nonneg (Real.sqrt_nonneg (2 : ℝ)) (Real.sqrt_nonneg δ)]
    have hsum_le : ∑ v ∈ V3Bar, (dens {x : Fin R → Bool | f v x ≠ g v x} : ℝ) ≤
        (V3Bar.card : ℝ) * (8 * √(2 * π) * lam + (160 * π + 45) * ξ ^ c) +
        2 * π * ∑ v ∈ V3Bar, ellPNorm 2 ((wf - wg) v) := by
      calc ∑ v ∈ V3Bar, (dens {x : Fin R → Bool | f v x ≠ g v x} : ℝ)
          ≤ ∑ v ∈ V3Bar, ((8 * √(2 * π) * lam + (160 * π + 45) * ξ ^ c) +
              2 * π * ellPNorm 2 ((wf - wg) v)) := Finset.sum_le_sum fun v hv => by
              linarith [hdis_v v hv]
        _ = (V3Bar.card : ℝ) * (8 * √(2 * π) * lam + (160 * π + 45) * ξ ^ c) +
            2 * π * ∑ v ∈ V3Bar, ellPNorm 2 ((wf - wg) v) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hdiv := div_le_div_of_nonneg_right hsum_le hn_pos.le
    rw [add_div, mul_div_right_comm, mul_div_assoc] at hdiv
    have ht1 : (V3Bar.card : ℝ) / (G.vertices : ℝ) *
        (8 * √(2 * π) * lam + (160 * π + 45) * ξ ^ c) ≤
        8 * √(2 * π) * lam + (160 * π + 45) * ξ ^ c :=
      mul_le_of_le_one_left (by positivity) hV3_le_n
    have ht2 : 2 * π * ((∑ v ∈ V3Bar, ellPNorm 2 ((wf - wg) v)) / (G.vertices : ℝ)) ≤
        2 * π * (√2 * √δ) := mul_le_mul_of_nonneg_left hcs_diff (by positivity)
    linarith
  -- Combine hfg_split, hBad, and hdis_avg
  have hBad' : (Bad.card : ℝ) / (G.vertices : ℝ) ≤
      1005 * δ + (2 * π) ^ ((5 : ℝ) / 4) * √lam + 65000 * ξ ^ c := hBad
  have h2pow94 : 2 * ((2 * π) ^ ((5 : ℝ) / 4) * √lam) =
      (2 : ℝ) ^ ((9 : ℝ) / 4) * π ^ ((5 : ℝ) / 4) * √lam := by
    rw [Real.mul_rpow (by positivity) Real.pi_pos.le, ← mul_assoc, ← mul_assoc]
    congr 2
    conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; norm_num
  have hξ_coeff : 130000 + 2 * (160 * π + 45) ≤ 132000 := by
    have := Real.pi_lt_four; linarith
  have hξ_comb : (130000 + 2 * (160 * π + 45)) * ξ ^ c ≤ 132000 * ξ ^ c :=
    mul_le_mul_of_nonneg_right hξ_coeff hξc_pos.le
  linarith only [hfg_split, hBad', hdis_avg, h2pow94, hξ_comb]

/-! ### Completeness and Soundness of the Davie–Reeds Reduction -/

/-- **Completeness of the Davie–Reeds Reduction** (Section 3.3): if `G` is well-formed with `R > 0`
and `G.opt = 1`, then there exists a `±1`-valued dictator function `f` such that
`⟨f, davieReedsOp lam G f⟩ = 1 - lam`. -/
theorem davieReeds_completeness {R L : ℕ} (lam : ℝ) {G : SmoothLabelCover R L}
    (hR : 0 < R) (hwf : G.WellFormed) (hopt : G.opt = 1) :
    ∃ f : Fin G.vertices → (Fin R → Bool) → ℝ,
      (∀ v x, f v x = 1 ∨ f v x = -1) ∧
      innerConcatHE f (davieReedsOp lam G f) = 1 - lam := by
  have : NeZero R := ⟨hR.ne'⟩
  have : Nonempty (Fin G.vertices) := ⟨⟨0, hwf.1⟩⟩
  obtain ⟨ℓ, hℓ⟩ := (SmoothLabelCover.opt_eq_one_iff hwf).mp hopt
  let f : Fin G.vertices → (Fin R → Bool) → ℝ := fun v x => signVal (x (ℓ v))
  refine ⟨f, fun v x => by cases hx : x (ℓ v) <;> simp [f, hx, Cslib.BitString.signVal], ?_⟩
  have hf1 (v : Fin G.vertices) (j : Fin R) :
      concatF1 f v j = if j = ℓ v then 1 else 0 := by
    rw [concatF1_apply, linearFourier_apply]
    have hchi : f v = chi ℝ ({ℓ v} : Finset (Fin R)) := by
      funext x; simp [f, chi_singleton]
    rw [hchi, fourierCoeff_chi]
    by_cases hj : j = ℓ v
    · simp [hj]
    · simp [hj, Ne.symm hj]
  have hmem : concatF1 f ∈ consistencySubspace G := by
    intro e he hu hv i
    have hsat := hℓ e he hu hv
    have hsum_dir (v : Fin G.vertices) (πe : Fin R → Fin L) :
        ∑ j ∈ Finset.univ.filter (fun j : Fin R => πe j = i), concatF1 f v j =
          if πe (ℓ v) = i then 1 else 0 := by
      simp_rw [hf1, Finset.sum_ite_eq']
      by_cases h : πe (ℓ v) = i <;> simp [h]
    rw [hsum_dir ⟨e.src, hu⟩ e.constraint.1, hsum_dir ⟨e.dst, hv⟩ e.constraint.2, hsat]
  rw [innerConcatHE_davieReedsOp, consistencyProj_eq_self hmem]
  have h1 : innerConcatHF1 (concatF1 f) (concatF1 f) = 1 := by
    rw [innerConcatHF1_eq_expect]
    have hv (v : Fin G.vertices) : innerHF1 (concatF1 f v) (concatF1 f v) = 1 := by
      rw [innerHF1_eq_sum]
      simp_rw [hf1]
      rw [Finset.sum_eq_single (ℓ v)]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hv]
  have h2 : innerConcatHE f f = 1 := by
    rw [innerConcatHE_eq_expect]
    have hv (v : Fin G.vertices) : innerHE (f v) (f v) = 1 := by
      rw [innerHE_eq_expect]
      have hx (x : Fin R → Bool) : f v x * f v x = 1 := by
        cases hxv : x (ℓ v) <;> simp [f, hxv, Cslib.BitString.signVal]
      simp [hx]
    simp [hv]
  rw [h1, h2, mul_one]

/-- **Soundness of the Davie–Reeds Reduction** (Section 3.3): under repaired smoothness
`J ≥ 2 · T⁴ / ξ` (`R > 0`, `T > 0`, `0 < ξ ≤ 1`, `G.opt ≤ ξ`) and `0 < lam ≤ 1 / 4020`, for every
pair of `±1`-valued functions `f₀, g₀`,
`⟨f₀, davieReedsOp lam G g₀⟩ ≤ 2 / π - lam + 100 · lam · √lam + 200 · lam² + 40 · ξ^(1/10000)`. -/
theorem davieReeds_soundness {R L d T : ℕ} {J ξ lam : ℝ}
    {G : SmoothLabelCover R L} (hR : 0 < R) (hT : 0 < T)
    (hvalid : G.IsValid d T J) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hopt : G.opt ≤ ξ) (hJ : 2 * (T : ℝ) ^ 4 / ξ ≤ J)
    (hlam0 : 0 < lam) (hlam_le : lam ≤ 1 / 4020)
    {f₀ g₀ : Fin G.vertices → (Fin R → Bool) → ℝ}
    (hf₀ : ∀ v x, f₀ v x = 1 ∨ f₀ v x = -1) (hg₀ : ∀ v x, g₀ v x = 1 ∨ g₀ v x = -1) :
    innerConcatHE f₀ (davieReedsOp lam G g₀) ≤
      2 / π - lam + 100 * lam * √lam + 200 * lam ^ 2 + 40 * ξ ^ ((1 : ℝ) / 10000) := by
  have hwf := hvalid.1
  have hlam1 : lam < 1 := by linarith
  -- Obtain ±1-valued maximizers (f, g) attaining the maximum over all ±1-valued pairs
  let F : ((Fin G.vertices → (Fin R → Bool) → Bool) ×
           (Fin G.vertices → (Fin R → Bool) → Bool)) → ℝ :=
    fun p => innerConcatHE (fun v x => signVal (p.1 v x))
      (davieReedsOp lam G (fun v x => signVal (p.2 v x)))
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F
  let f : Fin G.vertices → (Fin R → Bool) → ℝ := fun v x => signVal (p.1 v x)
  let g : Fin G.vertices → (Fin R → Bool) → ℝ := fun v x => signVal (p.2 v x)
  have hf : ∀ v x, f v x = 1 ∨ f v x = -1 := fun v x => by
    cases h : p.1 v x <;> simp [f, h, Cslib.BitString.signVal]
  have hg : ∀ v x, g v x = 1 ∨ g v x = -1 := fun v x => by
    cases h : p.2 v x <;> simp [g, h, Cslib.BitString.signVal]
  have hmax : ∀ f' g' : Fin G.vertices → (Fin R → Bool) → ℝ,
      (∀ v x, f' v x = 1 ∨ f' v x = -1) → (∀ v x, g' v x = 1 ∨ g' v x = -1) →
      innerConcatHE f' (davieReedsOp lam G g') ≤ innerConcatHE f (davieReedsOp lam G g) := by
    intro f' g' hf' hg'
    let fb : Fin G.vertices → (Fin R → Bool) → Bool := fun v x => decide (f' v x = -1)
    let gb : Fin G.vertices → (Fin R → Bool) → Bool := fun v x => decide (g' v x = -1)
    have hfb : (fun v x => signVal (fb v x)) = f' := funext fun v => funext fun x => by
      rcases hf' v x with h1 | h1
      · simp [fb, h1, Cslib.BitString.signVal]; norm_num
      · simp [fb, h1, Cslib.BitString.signVal]
    have hgb : (fun v x => signVal (gb v x)) = g' := funext fun v => funext fun x => by
      rcases hg' v x with h1 | h1
      · simp [gb, h1, Cslib.BitString.signVal]; norm_num
      · simp [gb, h1, Cslib.BitString.signVal]
    have hval : innerConcatHE f' (davieReedsOp lam G g') = F (fb, gb) := by
      dsimp only [F]; rw [hfb, hgb]
    rw [hval]
    exact (Finset.le_sup' F (Finset.mem_univ (fb, gb))).trans_eq hp
  refine (hmax f₀ g₀ hf₀ hg₀).trans ?_
  -- Apply Eq. (5) + Repaired Lemma 3.3 + uniform AM-GM bound on δ
  set c : ℝ := 1 / 10000
  set δ : ℝ := 2 / π + 3 * ξ ^ c - innerConcatHF1 (concatF1 f) (consistencyProj G (concatF1 g))
  have h33 := davieReeds_maximizer_inner_ge hR hT hvalid hξ0 hξ1 hopt hJ hlam0 hlam1 hf hg hmax
  have hδ_nn : 0 ≤ δ := by
    have hwf_norm := consistencyProj_norm_le hR hT hvalid hξ0 hξ1 hopt hJ
      (fun v x => (abs_eq_one_of_pmOne (hf v x)).le)
    have hwg_norm := consistencyProj_norm_le hR hT hvalid hξ0 hξ1 hopt hJ
      (fun v x => (abs_eq_one_of_pmOne (hg v x)).le)
    have hsqrt2pi_lt1 : √(2 / π) < 1 := by
      rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
    have hξc_le1 : ξ ^ c ≤ 1 := Real.rpow_le_one hξ0.le hξ1 (by positivity)
    have hsq_bound : (√(2 / π) + ξ ^ c) ^ 2 ≤ 2 / π + 3 * ξ ^ c := by
      rw [add_sq, Real.sq_sqrt (by positivity)]
      have hsqc : (ξ ^ c) ^ 2 ≤ ξ ^ c := by nlinarith only [Real.rpow_pos_of_pos hξ0 c, hξc_le1]
      nlinarith only [hsqrt2pi_lt1, Real.rpow_pos_of_pos hξ0 c, hsqc, Real.sqrt_nonneg (2 / π)]
    have hcs := innerConcatHF1_le_mul_norm (consistencyProj G (concatF1 f))
      (consistencyProj G (concatF1 g))
    rw [innerConcatHF1_consistencyProj_self] at hcs
    have hprod : normConcatHF1 (consistencyProj G (concatF1 f)) *
        normConcatHF1 (consistencyProj G (concatF1 g)) ≤ (√(2 / π) + ξ ^ c) ^ 2 := by
      rw [sq]
      exact mul_le_mul hwf_norm hwg_norm (normConcatHF1_nonneg _) (by positivity)
    dsimp only [δ]; linarith only [hcs, hprod, hsq_bound]
  have hA_eq : innerConcatHE f (davieReedsOp lam G g) =
      (2 / π + 3 * ξ ^ c - δ) - lam * innerConcatHE f g := by
    rw [innerConcatHE_davieReedsOp]; dsimp only [δ]; ring
  rw [hA_eq]
  have hlam_inner : -lam * innerConcatHE f g ≤
      -lam + (2 : ℝ) ^ ((9 : ℝ) / 4) * π ^ ((5 : ℝ) / 4) * lam * √lam +
      16 * √(2 * π) * lam ^ 2 + 4 * π * √2 * lam * √δ +
      2010 * lam * δ + 132000 * lam * ξ ^ c := by
    have hmul := mul_le_mul_of_nonneg_left h33 hlam0.le
    linarith only [hmul]
  -- Numerical bounds on constants
  have hpi_lt : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hK1_le : (2 : ℝ) ^ ((9 : ℝ) / 4) * π ^ ((5 : ℝ) / 4) ≤ 100 := by
    have h4 : ((2 : ℝ) ^ ((9 : ℝ) / 4) * π ^ ((5 : ℝ) / 4)) ^ (4 : ℝ) ≤ (100 : ℝ) ^ (4 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul Real.pi_pos.le]
      have h9 : ((9 : ℝ) / 4) * 4 = (9 : ℝ) := by norm_num
      have h5 : ((5 : ℝ) / 4) * 4 = (5 : ℝ) := by norm_num
      rw [h9, h5]
      norm_num
      have hpi5 : π ^ (5 : ℕ) ≤ (3.1416 : ℝ) ^ (5 : ℕ) :=
        pow_le_pow_left₀ Real.pi_pos.le hpi_lt.le 5
      norm_num at hpi5 ⊢
      linarith only [hpi5]
    by_contra hgt; push Not at hgt
    have := Real.rpow_lt_rpow (by norm_num) hgt (by norm_num : (0 : ℝ) < 4)
    linarith only [h4, this]
  have hK1_lin : 16 * √(2 * π) ≤ 41 := by
    have hsq : √(2 * π) ≤ 2.51 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith only [hpi_lt]
    linarith only [hsq]
  have hK2_sq : (4 * π * √2) ^ 2 / 2 ≤ 159 := by
    have : (4 * π * √2) ^ 2 / 2 = 16 * π ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [this]; nlinarith only [Real.pi_pos, hpi_lt]
  -- AM-GM: -δ + 2010 lam δ + (4 π √2) lam √δ ≤ ((4 π √2)^2 / 2) lam^2
  have hamgm : -δ + 2010 * lam * δ + 4 * π * √2 * lam * √δ ≤
      ((4 * π * √2) ^ 2 / 2) * lam ^ 2 := by
    have hsq : 0 ≤ (√δ - 4 * π * √2 * lam) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hδ_nn] at hsq
    have h2010 : 2010 * lam * δ ≤ (1 / 2) * δ := by nlinarith only [hlam_le, hδ_nn]
    nlinarith only [hsq, h2010]
  have hξ_bound : (3 + 132000 * lam) * ξ ^ c ≤ 40 * ξ ^ c := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hξ0.le c)
    linarith only [hlam_le]
  have hterm_sqrt : (2 : ℝ) ^ ((9 : ℝ) / 4) * π ^ ((5 : ℝ) / 4) * lam * √lam ≤
      100 * lam * √lam := by
    have hnn : 0 ≤ lam * √lam := by positivity
    nlinarith only [hK1_le, hnn]
  have hterm_sq : (16 * √(2 * π) + (4 * π * √2) ^ 2 / 2) * lam ^ 2 ≤ 200 * lam ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hK1_lin, hK2_sq]) (sq_nonneg lam)
  linarith only [hlam_inner, hamgm, hξ_bound, hterm_sqrt, hterm_sq]

/-! ### Headline Theorem 3.4 (`π / 2 + ε₀` NP-Hardness of Grothendieck Optimization) -/

/-- Exact rational parameters and verified soundness/completeness separation for Theorem 3.4. -/
private def thm34Lam : ℚ := 1 / 160000
private def thm34SRat : ℚ := 6366154 / 10000000
private noncomputable def thm34Eps0 : ℝ := 1 / 2000000
private noncomputable def thm34Xi : ℝ := (4000000000 : ℝ) ^ (-(10000 : ℝ))

private lemma thm34_params_spec :
    0 < (thm34Lam : ℝ) ∧ (thm34Lam : ℝ) ≤ 1 / 4020 ∧
    0 < thm34SRat ∧ 0 < thm34Eps0 ∧ thm34Eps0 < 1 ∧
    0 < thm34Xi ∧ thm34Xi ≤ 1 ∧
    2 / π - (thm34Lam : ℝ) + 100 * (thm34Lam : ℝ) * √(thm34Lam : ℝ) +
      200 * (thm34Lam : ℝ) ^ 2 + 40 * thm34Xi ^ ((1 : ℝ) / 10000) ≤ (thm34SRat : ℝ) ∧
    (π / 2 + thm34Eps0) * (thm34SRat : ℝ) ≤ 1 - (thm34Lam : ℝ) := by
  have hlam : (thm34Lam : ℝ) = 1 / 160000 := by simp [thm34Lam]
  have hsrat : (thm34SRat : ℝ) = 6366154 / 10000000 := by simp [thm34SRat]
  have hsqrt_lam : √(thm34Lam : ℝ) = 1 / 400 := by
    rw [hlam, show (1 : ℝ) / 160000 = (1 / 400) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hxi0 : 0 < thm34Xi := Real.rpow_pos_of_pos (by norm_num) _
  have hxi1 : thm34Xi ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hxi_pow : thm34Xi ^ ((1 : ℝ) / 10000) = 1 / 4000000000 := by
    dsimp only [thm34Xi]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4000000000)]
    have hexp : (-(10000 : ℝ)) * ((1 : ℝ) / 10000) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, one_div]
  have hpi_gt : (3141592 / 1000000 : ℝ) < π := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith only [this]
  have hpi_lt : π < (3141593 / 1000000 : ℝ) := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith only [this]
  have h2pi_lt : 2 / π < 63662 / 100000 := by
    rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith only [hpi_gt]
  refine ⟨by rw [hlam]; norm_num, by rw [hlam]; norm_num, by norm_num [thm34SRat],
    by norm_num [thm34Eps0], by norm_num [thm34Eps0], hxi0, hxi1, ?_, ?_⟩
  · rw [hsqrt_lam, hlam, hsrat, hxi_pow]; linarith only [h2pi_lt]
  · rw [hlam, hsrat]; dsimp only [thm34Eps0]; linarith only [hpi_lt]

private lemma isPolyTime_grothendieckReduction {R L : ℕ} (lam s_rat : ℚ)
    {red : CNF ℕ → SmoothLabelCover R L}
    (hred : ComputableInPolyTime red Cslib.Complexity.encCNF (SmoothLabelCover.enc R L)) :
    ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (grothendieckMatrix R L lam (red φ),
          (((red φ).vertices * 2 ^ R : ℕ) : ℚ) * s_rat))
      Cslib.Complexity.encCNF (encPair RatTable.enc encRat) := by
  have hmat : ComputableInPolyTime (fun φ => grothendieckMatrix R L lam (red φ))
      Cslib.Complexity.encCNF RatTable.enc :=
    (isPolyTime_grothendieckMatrix R L lam).comp hred
  have hn_unary : ComputableInPolyTime (fun φ => (red φ).vertices)
      Cslib.Complexity.encCNF encUnary :=
    (Graph.isPolyTime_vertices
      (ComputableInPolyTime.id' (encIn := SmoothLabelCover.enc R L))).comp hred
  have hN_unary : ComputableInPolyTime (fun φ => (red φ).vertices * 2 ^ R)
      Cslib.Complexity.encCNF encUnary :=
    ComputableInPolyTime.unary_mul' hn_unary
      (ComputableInPolyTime.const (encIn := Cslib.Complexity.encCNF) (encOut := encUnary) (2 ^ R))
  have hN_bin : ComputableInPolyTime (fun φ => (red φ).vertices * 2 ^ R)
      Cslib.Complexity.encCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp hN_unary
  have hN_rat : ComputableInPolyTime (fun φ => (((red φ).vertices * 2 ^ R : ℕ) : ℚ))
      Cslib.Complexity.encCNF encRat :=
    ComputableInPolyTime.rat_natCast.comp hN_bin
  have hθ : ComputableInPolyTime (fun φ => (((red φ).vertices * 2 ^ R : ℕ) : ℚ) * s_rat)
      Cslib.Complexity.encCNF encRat :=
    ComputableInPolyTime.rat_mul' hN_rat
      (ComputableInPolyTime.const (encIn := Cslib.Complexity.encCNF) (encOut := encRat) s_rat)
  exact hmat.prod hθ

/-- **Theorem 3.4 (`π / 2 + ε₀` NP-Hardness of the Grothendieck Optimization Problem)**:
there exists an explicit constant `ε₀ ∈ (0, 1)` such that approximating the Grothendieck norm
`‖·‖_{ℓ_∞ → ℓ_1}` on rational matrices within a factor of `π / 2 + ε₀` (formally, the ratio gap
promise problem `GapGrothendieckRatio (π / 2 + ε₀)`) is `NP`-hard on multi-tape Turing machines. -/
theorem grothendieck_inapprox_npHard :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      PromiseProblem.NPHard (encPair RatTable.enc encRat)
        (GapGrothendieckRatio (π / 2 + ε₀)) := by
  obtain ⟨hlam0, hlam_le, hsrat0, heps0, heps1, hxi0, hxi1, hsound_num, hcomp_num⟩ :=
    thm34_params_spec
  obtain ⟨T, hT, hSLC⟩ := smoothLabelCover_hardness hxi0
  let Jnat : ℕ := Nat.ceil (2 * (T : ℝ) ^ 4 / thm34Xi) + 1
  have hJnat_pos : 0 < Jnat := by omega
  have hJ_ge : 2 * (T : ℝ) ^ 4 / thm34Xi ≤ (Jnat : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (show Nat.ceil (2 * (T : ℝ) ^ 4 / thm34Xi) ≤ Jnat by omega))
  obtain ⟨R, L, d, red, hR, _hL, hpoly_red, hvalid_red, hcomp_red, hsound_red⟩ :=
    hSLC Jnat hJnat_pos
  let Φ : CNF ℕ → RatTable × ℚ := fun φ =>
    (grothendieckMatrix R L thm34Lam (red φ),
      (((red φ).vertices * 2 ^ R : ℕ) : ℚ) * thm34SRat)
  refine ⟨thm34Eps0, heps0, heps1, PromiseProblem.npHard_of_polyTimeReducible_SAT ?_⟩
  refine ⟨Φ, isPolyTime_grothendieckReduction thm34Lam thm34SRat hpoly_red, ?_, ?_⟩
  · -- Completeness: SAT → yes-instances of GapGrothendieckRatio (π / 2 + ε₀)
    intro φ hsat
    have hsat' : φ.Satisfiable := hsat
    have hwf := (hvalid_red φ).1
    have hN_posQ : (0 : ℚ) < (((red φ).vertices * 2 ^ R : ℕ) : ℚ) := by
      have h1 : 0 < (red φ).vertices * 2 ^ R := Nat.mul_pos hwf.1 (by positivity)
      exact_mod_cast h1
    have hθ_posQ : 0 < (Φ φ).2 := mul_pos hN_posQ hsrat0
    obtain ⟨f, hf, hval⟩ := davieReeds_completeness (thm34Lam : ℝ) hR hwf (hcomp_red φ hsat')
    have hnorm_ge := mul_innerConcatHE_le_ratTableGrothendieckNorm thm34Lam hwf hf hf
    rw [hval] at hnorm_ge
    rw [mem_yes_gapGrothendieckRatio]
    refine ⟨?_, hθ_posQ⟩
    have hθ_cast : ((Φ φ).2 : ℝ) = (((red φ).vertices * 2 ^ R : ℕ) : ℝ) * (thm34SRat : ℝ) := by
      simp [Φ]
    rw [hθ_cast]
    calc (π / 2 + thm34Eps0) * ((((red φ).vertices * 2 ^ R : ℕ) : ℝ) * (thm34SRat : ℝ))
        = (((red φ).vertices * 2 ^ R : ℕ) : ℝ) * ((π / 2 + thm34Eps0) * (thm34SRat : ℝ)) := by ring
      _ ≤ (((red φ).vertices * 2 ^ R : ℕ) : ℝ) * (1 - (thm34Lam : ℝ)) :=
          mul_le_mul_of_nonneg_left hcomp_num (Nat.cast_nonneg _)
      _ ≤ ratTableGrothendieckNorm (Φ φ).1 := hnorm_ge
  · -- Soundness: ¬SAT → no-instances of GapGrothendieckRatio (π / 2 + ε₀)
    intro φ hunsat
    have hunsat' : ¬ φ.Satisfiable := hunsat
    have hwf := (hvalid_red φ).1
    have hN_posQ : (0 : ℚ) < (((red φ).vertices * 2 ^ R : ℕ) : ℚ) := by
      have h1 : 0 < (red φ).vertices * 2 ^ R := Nat.mul_pos hwf.1 (by positivity)
      exact_mod_cast h1
    have hθ_posQ : 0 < (Φ φ).2 := mul_pos hN_posQ hsrat0
    obtain ⟨f, g, hf, hg, _, hnorm_eq⟩ := exists_pmOne_maximizer_grothendieckMatrix thm34Lam hwf
    have hsound := davieReeds_soundness hR hT (hvalid_red φ) hxi0 hxi1 (hsound_red φ hunsat')
      hJ_ge hlam0 hlam_le hf hg
    have hle_srat : innerConcatHE f (davieReedsOp (thm34Lam : ℝ) (red φ) g) ≤ (thm34SRat : ℝ) :=
      hsound.trans hsound_num
    rw [mem_no_gapGrothendieckRatio]
    refine ⟨?_, hθ_posQ⟩
    have hθ_cast : ((Φ φ).2 : ℝ) = (((red φ).vertices * 2 ^ R : ℕ) : ℝ) * (thm34SRat : ℝ) := by
      simp [Φ]
    have hθ_posR : (0 : ℝ) < ((Φ φ).2 : ℝ) := by exact_mod_cast hθ_posQ
    have hratio_gt1 : 1 < π / 2 + thm34Eps0 := by linarith [Real.pi_gt_three]
    refine ⟨?_, by nlinarith only [hθ_posR, hratio_gt1]⟩
    change ratTableGrothendieckNorm (grothendieckMatrix R L thm34Lam (red φ)) ≤ ((Φ φ).2 : ℝ)
    rw [hnorm_eq, hθ_cast]
    exact mul_le_mul_of_nonneg_left hle_srat (Nat.cast_nonneg _)

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witness -/

/-- **Unconditional Joint Non-Vacuity Witness**: for the gap constant `ε₀ = 1 / 2000000` of
Theorem 3.4, `GapGrothendieckRatio (π / 2 + ε₀)` possesses both a non-degenerate yes-instance and a
non-degenerate no-instance (`numRows ≥ 2`, `numCols = numRows`, `0 < θ`), and the joint hypotheses
of `davieReeds_soundness` / `consistencyProj_norm_le` are inhabited by a genuine smooth Label Cover
instance. -/
theorem grothendieck_hardness_nonvacuous :
    ∃ (pYes pNo : RatTable × ℚ),
      2 ≤ pYes.1.numRows ∧ pYes.1.numCols = pYes.1.numRows ∧ 0 < pYes.2 ∧
      pYes ∈ (GapGrothendieckRatio (π / 2 + (1 / 2000000 : ℝ))).yes ∧
      2 ≤ pNo.1.numRows ∧ pNo.1.numCols = pNo.1.numRows ∧ 0 < pNo.2 ∧
      pNo ∈ (GapGrothendieckRatio (π / 2 + (1 / 2000000 : ℝ))).no := by
  obtain ⟨hlam0, hlam_le, hsrat0, heps0, _, hxi0, hxi1, hsound_num, hcomp_num⟩ :=
    thm34_params_spec
  obtain ⟨T, hT, hSLC⟩ := smoothLabelCover_hardness hxi0
  let Jnat : ℕ := Nat.ceil (2 * (T : ℝ) ^ 4 / thm34Xi) + 1
  have hJnat_pos : 0 < Jnat := by omega
  have hJ_ge : 2 * (T : ℝ) ^ 4 / thm34Xi ≤ (Jnat : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (show Nat.ceil (2 * (T : ℝ) ^ 4 / thm34Xi) ≤ Jnat by omega))
  obtain ⟨R, L, d, red, hR, _hL, _, hvalid_red, hcomp_red, hsound_red⟩ :=
    hSLC Jnat hJnat_pos
  let φYes : CNF ℕ := [[(0, true)]]
  let φNo : CNF ℕ := [[(0, true)], [(0, false)]]
  have hYes_sat : φYes.Satisfiable :=
    ⟨fun _ => true, by simp [φYes, CNF.eval, Clause.eval]⟩
  have hNo_unsat : ¬ φNo.Satisfiable := by
    rintro ⟨α, hα⟩
    simp only [φNo, CNF.eval, Clause.eval, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true] at hα
    cases h : α 0 <;> simp [h] at hα
  let pYes : RatTable × ℚ :=
    (grothendieckMatrix R L thm34Lam (red φYes),
      (((red φYes).vertices * 2 ^ R : ℕ) : ℚ) * thm34SRat)
  let pNo : RatTable × ℚ :=
    (grothendieckMatrix R L thm34Lam (red φNo),
      (((red φNo).vertices * 2 ^ R : ℕ) : ℚ) * thm34SRat)
  have hwfYes := (hvalid_red φYes).1
  have hwfNo := (hvalid_red φNo).1
  have h2R_ge2 : 2 ≤ 2 ^ R := by
    have : 2 ^ 1 ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) hR
    simpa using this
  have hrowsYes : 2 ≤ pYes.1.numRows := by
    dsimp only [pYes]
    rw [grothendieckMatrix_numRows]
    have h1 := hwfYes.1
    nlinarith
  have hrowsNo : 2 ≤ pNo.1.numRows := by
    dsimp only [pNo]
    rw [grothendieckMatrix_numRows]
    have h1 := hwfNo.1
    nlinarith
  have hsqYes : pYes.1.numCols = pYes.1.numRows := by
    dsimp only [pYes]; rw [grothendieckMatrix_numCols, grothendieckMatrix_numRows]
  have hsqNo : pNo.1.numCols = pNo.1.numRows := by
    dsimp only [pNo]; rw [grothendieckMatrix_numCols, grothendieckMatrix_numRows]
  have hθYes_pos : 0 < pYes.2 :=
    mul_pos (by exact_mod_cast Nat.mul_pos hwfYes.1 (by positivity)) hsrat0
  have hθNo_pos : 0 < pNo.2 :=
    mul_pos (by exact_mod_cast Nat.mul_pos hwfNo.1 (by positivity)) hsrat0
  refine ⟨pYes, pNo, hrowsYes, hsqYes, hθYes_pos, ?_, hrowsNo, hsqNo, hθNo_pos, ?_⟩
  · obtain ⟨f, hf, hval⟩ :=
      davieReeds_completeness (thm34Lam : ℝ) hR hwfYes (hcomp_red φYes hYes_sat)
    have hnorm_ge := mul_innerConcatHE_le_ratTableGrothendieckNorm thm34Lam hwfYes hf hf
    rw [hval] at hnorm_ge
    rw [mem_yes_gapGrothendieckRatio]
    refine ⟨?_, hθYes_pos⟩
    have hθ_cast : (pYes.2 : ℝ) = (((red φYes).vertices * 2 ^ R : ℕ) : ℝ) * (thm34SRat : ℝ) := by
      simp [pYes]
    rw [hθ_cast]
    change (π / 2 + thm34Eps0) * ((((red φYes).vertices * 2 ^ R : ℕ) : ℝ) * (thm34SRat : ℝ)) ≤ _
    calc (π / 2 + thm34Eps0) * ((((red φYes).vertices * 2 ^ R : ℕ) : ℝ) * (thm34SRat : ℝ))
        = (((red φYes).vertices * 2 ^ R : ℕ) : ℝ) *
            ((π / 2 + thm34Eps0) * (thm34SRat : ℝ)) := by ring
      _ ≤ (((red φYes).vertices * 2 ^ R : ℕ) : ℝ) * (1 - (thm34Lam : ℝ)) :=
          mul_le_mul_of_nonneg_left hcomp_num (Nat.cast_nonneg _)
      _ ≤ ratTableGrothendieckNorm pYes.1 := hnorm_ge
  · obtain ⟨f, g, hf, hg, _, hnorm_eq⟩ := exists_pmOne_maximizer_grothendieckMatrix thm34Lam hwfNo
    have hsound := davieReeds_soundness hR hT (hvalid_red φNo) hxi0 hxi1 (hsound_red φNo hNo_unsat)
      hJ_ge hlam0 hlam_le hf hg
    rw [mem_no_gapGrothendieckRatio]
    refine ⟨?_, hθNo_pos⟩
    have hθ_cast : (pNo.2 : ℝ) = (((red φNo).vertices * 2 ^ R : ℕ) : ℝ) * (thm34SRat : ℝ) := by
      simp [pNo]
    have hθ_posR : (0 : ℝ) < (pNo.2 : ℝ) := by exact_mod_cast hθNo_pos
    have hratio_gt1 : 1 < π / 2 + (1 / 2000000 : ℝ) := by linarith [Real.pi_gt_three]
    refine ⟨?_, by nlinarith only [hθ_posR, hratio_gt1]⟩
    change ratTableGrothendieckNorm (grothendieckMatrix R L thm34Lam (red φNo)) ≤ (pNo.2 : ℝ)
    rw [hnorm_eq, hθ_cast]
    exact mul_le_mul_of_nonneg_left (hsound.trans hsound_num) (Nat.cast_nonneg _)

end Papers.lipics_itcs_2022_22
