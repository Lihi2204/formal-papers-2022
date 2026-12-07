/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Eshan Chattopadhyay, Jesse
   Goodman, Xin Li, and João Ribeiro, "Low-Degree Polynomials Extract From Local Sources",
   lipics-icalp-2022-10, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.10. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2022_10.Barrier
public import Papers.lipics_icalp_2022_10.PolyDecomp
public import Papers.lipics_icalp_2022_10.ReductionLocal
public import Papers.lipics_icalp_2022_10.Reduction
public import Papers.lipics_icalp_2022_10.LowWeightCW
public import Papers.lipics_icalp_2022_10.LowerBound
public import Papers.lipics_icalp_2022_10.ReedMullerConcentrate
public import Papers.lipics_icalp_2022_10.UpperBound
public import Papers.lipics_icalp_2022_10.Disperser
public import Papers.lipics_icalp_2022_10.AffineTightness
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.AffineSubspace
import CslibFrontier.Probability.MinEntropy
import Papers.lipics_icalp_2022_10.Defs
import Papers.lipics_icalp_2022_10.LowWeightCWBound
import Papers.lipics_icalp_2022_10.LowerBoundArith
import Papers.lipics_icalp_2022_10.ReedMullerBias

/-!
# Low-Degree Polynomials Extract From Local Sources

Complete Lean 4 formalization of Omar Alrabiah, Eshan Chattopadhyay, Jesse Goodman, Xin Li, and
João Ribeiro, *"Low-Degree Polynomials Extract From Local Sources"* (ICALP 2022, LIPIcs vol. 229,
Article No. 10), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Definitions & Structural Primitives** (`Defs.lean`): `IsExtractor`, `IsDisperser`,
  `InConvexHull`, `DependsOn`, `IsLocalSource`, `IsBiasedLocalNOBFSource`, `IsLocalNOBFSource`,
  `IsLocalDegreeNOBFSource`, `IsLocalSubspace`, `IsLocalAffineSource`, `polyEval`, `evalZMod`,
  `hammingWeight`, `cumulativeDegree`, `nonlinearDegree`.
* **Affine-Convex-Hull Barrier** (`Barrier.lean`): `theorem_0` showing the `2`-local clique source
  has statistical distance `≥ 1 - 2^(2 - ℓ'/2)` from any convex combination of affine sources of
  dimension `≥ ℓ'`.
* **Polynomial Decomposition & Local Reduction** (`PolyDecomp.lean`, `ReductionLocal.lean`,
  `Reduction.lean`): `polynomialDecomposition_section_2_1_2`, `lemma_4_5`, `lemma_4_6`,
  `theorem_4_1`, and `theorem_2`.
* **Low-Weight Chevalley-Warning** (`LowWeightCWBound.lean`, `LowWeightCW.lean`): `theorem_5_1`,
  `lemma_5_4`, `lemma_5_3`, `theorem_5_2`, repaired `theorem_4_repaired` (with `+ 2` additive
  offset), and counterexample `theorem_4_counterexample` (`n = 5, D = 1, Δ = 0`).
* **Lower Bounds** (`LowerBoundArith.lean`, `LowerBound.lean`): `theorem_3_main` and
  `theorem_1_2_repaired` (for `1 ≤ d`, `2 ≤ r`), with impossibility witnesses
  `theorem_3_counterexample_r_eq_one` and `theorem_1_2_counterexample_r_eq_one` at `r = 1`.
* **Reed-Muller Bias Concentration & Upper Bounds** (`ReedMullerBias.lean`,
  `ReedMullerConcentrate.lean`, `UpperBound.lean`): `behl_bias_concentration`,
  `finrank_lowDegree_restrict_ge`, `exists_linearIndependent_eval_of_card_ge`, `theorem_4_2`,
  `theorem_1_1`, `theorem_1_upper_repaired`, `theorem_1_counterexample_r_eq_zero` (degree-`0`
  impossibility), and combined headline theorem `theorem_1_repaired`.
* **Dispersers & Affine Tightness** (`Disperser.lean`, `AffineTightness.lean`):
  `remark_1_3_general`, `remark_1_3`, `remark_1_3_r_eq_one`, `remark_1_3_asymp`, and
  `theorem_3_tightness`.
-/

public section

namespace Papers.lipics_icalp_2022_10

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Cslib.AffineDisperser.Li
open Finset

-- Non-vacuity witness for `IsLocalSource`, `IsLocalNOBFSource`, `IsLocalAffineSource`,
-- and `minEntropy` on `BitString 2` (`d = 1, k = 2`).
example : IsLocalSource 1 (PMF.uniformOfFintype (BitString 2)) ∧
    IsLocalNOBFSource 1 2 (PMF.uniformOfFintype (BitString 2)) ∧
    IsLocalAffineSource 1 2 (PMF.uniformOfFintype (BitString 2)) ∧
    (2 : ℝ) ≤ minEntropy (PMF.uniformOfFintype (BitString 2)) := by
  classical
  have hloc : IsLocalSource 1 (PMF.uniformOfFintype (BitString 2)) :=
    ⟨2, id, (PMF.map_id _).symm, fun i => ⟨{i}, by simp, fun _ _ hy =>
      hy i (Finset.mem_singleton_self i)⟩⟩
  have hnobf : IsLocalNOBFSource 1 2 (PMF.uniformOfFintype (BitString 2)) := by
    rw [isLocalNOBFSource_iff_uniform]
    refine ⟨Finset.univ, fun y i => y ⟨i, Finset.mem_univ i⟩, by simp, fun _ _ => rfl,
      fun j hj => absurd (Finset.mem_univ j) hj, ?_⟩
    let eqv : (Finset.univ → Bool) ≃ BitString 2 :=
      { toFun := fun y i => y ⟨i, Finset.mem_univ i⟩
        invFun := fun x i => x i.1
        left_inv := fun _ => funext fun ⟨_, _⟩ => rfl
        right_inv := fun _ => funext fun _ => rfl }
    exact (PMF.uniformOfFintype_map_equiv eqv).symm
  have haff : IsLocalAffineSource 1 2 (PMF.uniformOfFintype (BitString 2)) := by
    let hne : ((⊤ : AffineSubspace Bool (BitString 2)) : Set (BitString 2)).Nonempty :=
      ⟨0, trivial⟩
    let v : Fin 2 → BitString 2 := fun j i => j == i
    have hli : LinearIndependent Bool v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hc0' := congrFun hc 0
      have hc1' := congrFun hc 1
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, v] at hc0' hc1'
      have h0 : c 0 = 0 := by
        cases ha : c 0 <;> cases hb : c 1 <;> rw [ha, hb] at hc0' <;>
          first | rfl | exact absurd hc0' (by decide)
      have h1 : c 1 = 0 := by
        cases ha : c 0 <;> cases hb : c 1 <;> rw [ha, hb] at hc1' <;>
          first | rfl | exact absurd hc1' (by decide)
      fin_cases j
      · exact h0
      · exact h1
    have hspan : Submodule.span Bool (Set.range v) =
        (⊤ : AffineSubspace Bool (BitString 2)).direction := by
      rw [AffineSubspace.direction_top]
      refine eq_top_iff.mpr fun x _ => ?_
      have hx : x = x 0 • v 0 + x 1 • v 1 := by
        funext i
        have h0 : x 0 = (x 0 • v 0 + x 1 • v 1) 0 := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
          cases hx0 : x 0 <;> cases hx1 : x 1 <;> decide
        have h1 : x 1 = (x 0 • v 0 + x 1 • v 1) 1 := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
          cases hx0 : x 0 <;> cases hx1 : x 1 <;> decide
        fin_cases i
        · exact h0
        · exact h1
      rw [hx]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hlocSub : IsLocalSubspace 1 2 (⊤ : AffineSubspace Bool (BitString 2)) := by
      refine ⟨hne, v, hli, hspan, fun i => ?_⟩
      have hf : Finset.univ.filter (fun j : Fin 2 => v j i = true) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, v,
          beq_iff_eq]
      rw [hf, Finset.card_singleton]
    refine ⟨⊤, hne, hlocSub, ?_⟩
    ext x
    rw [uniformAffine_apply, PMF.uniformOfFintype_apply]
    have hfin : Module.finrank Bool (⊤ : AffineSubspace Bool (BitString 2)).direction = 2 :=
      hlocSub.finrank_eq
    have hcard : Fintype.card (BitString 2) = 2 ^ 2 := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp [hfin, hcard]
  have hent : (2 : ℝ) ≤ minEntropy (PMF.uniformOfFintype (BitString 2)) := by
    rw [minEntropy_uniformOfFintype, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
    norm_num
  exact ⟨hloc, hnobf, haff, hent⟩

-- Witness instantiating `theorem_4_repaired` on `n = 3` and `f(x) = x₀`.
example : ∃ x : BitString 3, x ≠ 0 ∧
    IsCommonSolution (fun _ : Fin 1 => (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod 2))) x ∧
    (hammingWeight x : ℝ) ≤
      24 * (nonlinearDegree (fun _ : Fin 1 =>
          (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod 2))) : ℝ) +
        2 * (cumulativeDegree (fun _ : Fin 1 =>
            (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod 2))) : ℝ) /
          Real.logb 2 ((3 : ℝ) / cumulativeDegree (fun _ : Fin 1 =>
            (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod 2)))) + 2 := by
  refine theorem_4_repaired (n := 3) (by norm_num)
    (fun _ : Fin 1 => MvPolynomial.X 0) (fun _ => by simp [evalZMod_X, bitVal]) ?_ ?_
  · have hdeg : (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod 2)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_X 0).le
    simp only [cumulativeDegree_eq_sum, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    omega
  · have hdeg : (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod 2)).totalDegree = 1 :=
      MvPolynomial.totalDegree_X 0
    simp only [cumulativeDegree_eq_sum, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hdeg]
    omega

-- Witness instantiating `remark_1_3` at `n = 2, d = 1, r = 1` and `theorem_1_repaired` at `d = 1, r
-- = 2`.
example :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
      (∀ k : ℝ, C * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) ≤ k →
        ∃ f : MvPolynomial (Fin n) (ZMod 2), f.totalDegree ≤ 2 ∧
          IsExtractor (polyEval f) {X : PMF (BitString n) | IsLocalSource 1 X ∧ k ≤ minEntropy X}
            ((2 : ℝ) ^ (-c * k))) ∧
      (∀ g : MvPolynomial (Fin n) (ZMod 2), g.totalDegree ≤ 2 →
        ∃ X : PMF (BitString n), IsLocalSource 1 X ∧
          c * ((n : ℝ) * Real.logb 2 n) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) ≤ minEntropy X ∧
          ∃ a : Bool, ∀ x ∈ X.support, polyEval g x = a)) ∧
    (∃ inst : Fintype (lowDegree (ZMod 2) (Fin 2) 1),
      (#(@Finset.filter (lowDegree (ZMod 2) (Fin 2) 1)
          (fun P => ∀ k : ℝ, 256 * ((1 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) *
              (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * Real.logb 2 ((2 : ℕ) : ℝ)) ^
                ((1 : ℝ) / ((1 : ℕ) : ℝ)) ≤ k →
            IsDisperser (fun x => decide (P.1 x = 1))
              {X : PMF (BitString 2) | IsLocalSource 1 X ∧ k ≤ minEntropy X})
          (Classical.decPred _) Finset.univ) : ℝ) /
        (@Fintype.card _ inst : ℝ) ≥ 99 / 100) := by
  classical
  exact ⟨theorem_1_repaired 1 2 (le_refl 1) (le_refl 2), inferInstance,
    by simpa using remark_1_3_r_eq_one (n := 2) (d := 1) (le_refl 2) (le_refl 1)⟩

end Papers.lipics_icalp_2022_10
