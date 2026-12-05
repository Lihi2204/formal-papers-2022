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

public import Papers.lipics_icalp_2022_10.Defs
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.AffineSource
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Barrier against extracting from 2-local sources via affine extractors (Theorem 0)

Formalizes the barrier result (`Theorem 0` and Section 2.3): the `2`-local clique source
`cliqueSource ℓ` of length `n = ℓ + ℓ.choose 2` has min-entropy `ℓ ≥ √n`, yet its statistical
distance from any convex combination of affine sources of dimension `≥ ℓ'` is at least
`1 - 2 ^ (2 - ℓ' / 2)`.
-/

public section

namespace Papers.lipics_icalp_2022_10

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Cslib.AffineDisperser.Li
open Finset Matrix Module
open scoped ENNReal

/-- Ambient length `n = ℓ + C(ℓ, 2)` of the `2`-local clique source. -/
@[expose] def cliqueLength (ℓ : ℕ) : ℕ := ℓ + ℓ.choose 2

/-- Unordered pairs of vertices in `Fin ℓ`. -/
def cliquePairs (ℓ : ℕ) : Finset (Finset (Fin ℓ)) :=
  (Finset.univ : Finset (Fin ℓ)).powersetCard 2

/-- Indexing equivalence for unordered pairs of vertices in `Fin ℓ`. -/
noncomputable def cliquePairEquiv (ℓ : ℕ) : cliquePairs ℓ ≃ Fin (ℓ.choose 2) :=
  Finset.equivFinOfCardEq (by simp [cliquePairs])

/-- Generator map `q ↦ (q, (qᵢ ∧ qⱼ)_{i < j})` of the `2`-local clique source. -/
@[expose] noncomputable def cliqueMap {ℓ : ℕ} (q : BitString ℓ) :
    BitString (cliqueLength ℓ) :=
  Fin.addCases q fun k =>
    let s := ((cliquePairEquiv ℓ).symm k).1
    decide (∀ i ∈ s, q i = true)

/-- The `2`-local clique source of parameter `ℓ` (Section 2.3). -/
@[expose] noncomputable def cliqueSource (ℓ : ℕ) : PMF (BitString (cliqueLength ℓ)) :=
  (PMF.uniformOfFintype (BitString ℓ)).map cliqueMap

/-- Support of the clique source. -/
@[expose] noncomputable def cliqueSupport (ℓ : ℕ) : Finset (BitString (cliqueLength ℓ)) :=
  Finset.univ.image cliqueMap

theorem cliqueMap_injective (ℓ : ℕ) : Function.Injective (@cliqueMap ℓ) := by
  intro q₁ q₂ h
  funext i
  have hi := congrFun h (Fin.castAdd (ℓ.choose 2) i)
  simpa only [cliqueMap, Fin.addCases_left] using hi

theorem mem_support_cliqueSource_iff {ℓ : ℕ} {x : BitString (cliqueLength ℓ)} :
    x ∈ (cliqueSource ℓ).support ↔ x ∈ cliqueSupport ℓ := by
  simp only [cliqueSource, PMF.support_map, Set.mem_image, PMF.mem_support_iff,
    PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top,
    not_false_eq_true, true_and, cliqueSupport, Finset.mem_image, Finset.mem_univ]

theorem isLocalSource_two_cliqueSource (ℓ : ℕ) : IsLocalSource 2 (cliqueSource ℓ) := by
  refine ⟨ℓ, cliqueMap, rfl, fun i => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · refine ⟨{j}, by simp, fun q₁ q₂ h => ?_⟩
    dsimp only [cliqueMap]
    rw [Fin.addCases_left, Fin.addCases_left]
    exact h j (Finset.mem_singleton_self j)
  · refine ⟨((cliquePairEquiv ℓ).symm k).1, ?_, fun q₁ q₂ h => ?_⟩
    · have hs := (Finset.mem_powersetCard.mp ((cliquePairEquiv ℓ).symm k).2).2
      omega
    · dsimp only [cliqueMap]
      rw [Fin.addCases_right, Fin.addCases_right, decide_eq_decide]
      exact ⟨fun hq r hr => by rw [← h r hr]; exact hq r hr,
        fun hq r hr => by rw [h r hr]; exact hq r hr⟩

theorem minEntropy_cliqueSource (ℓ : ℕ) : minEntropy (cliqueSource ℓ) = (ℓ : ℝ) := by
  apply le_antisymm
  · refine (minEntropy_le_surprisal _ (mem_support_cliqueSource_iff.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))).trans_eq ?_
    have hval : cliqueSource ℓ (cliqueMap 0) = ((2 ^ ℓ : ℕ) : ENNReal)⁻¹ := by
      rw [cliqueSource, PMF.map_apply, tsum_eq_single (0 : BitString ℓ)]
      · simp [PMF.uniformOfFintype_apply]
      · intro q hq
        have hne : cliqueMap 0 ≠ cliqueMap q := fun h => hq ((cliqueMap_injective ℓ) h).symm
        simp [hne]
    rw [surprisal, hval, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_inv, neg_neg, Real.logb_two_pow]
  · refine le_trans ?_ (le_minEntropy_map_of_injOn _ (cliqueMap_injective ℓ).injOn le_rfl)
    rw [minEntropy_uniformOfFintype, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp [Real.logb_two_pow]

theorem cliqueLength_le_sq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : cliqueLength ℓ ≤ ℓ ^ 2 := by
  have hcho : (ℓ - 1) * ℓ = 2 * ℓ.choose 2 := by
    simpa [Nat.descFactorial_succ, Nat.descFactorial_one] using
      Nat.descFactorial_eq_factorial_mul_choose ℓ 2
  have h1 : ℓ.choose 2 ≤ ℓ * (ℓ - 1) := by nlinarith
  have h2 : ℓ + ℓ * (ℓ - 1) = ℓ ^ 2 := by
    calc
      ℓ + ℓ * (ℓ - 1) = ℓ * 1 + ℓ * (ℓ - 1) := by ring
      _ = ℓ * (1 + (ℓ - 1)) := by rw [Nat.mul_add]
      _ = ℓ * ℓ := by rw [Nat.add_sub_of_le hℓ]
      _ = ℓ ^ 2 := by ring
  unfold cliqueLength
  omega

/-- Linear embedding of `BitString (cliqueLength ℓ)` into symmetric `ℓ × ℓ` matrices over `ZMod 2`.
-/
private noncomputable def embedMat {ℓ : ℕ} (x : BitString (cliqueLength ℓ)) :
    Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) :=
  Matrix.of fun i j =>
    if h : i = j then
      bitVal (ZMod 2) (x (Fin.castAdd (ℓ.choose 2) i))
    else
      bitVal (ZMod 2) (x (Fin.natAdd ℓ (cliquePairEquiv ℓ
        ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair h⟩⟩)))

private theorem embedMat_add {ℓ : ℕ} (x y : BitString (cliqueLength ℓ)) :
    embedMat (x + y) = embedMat x + embedMat y := by
  ext i j
  simp only [embedMat, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> exact bitVal_xor_of_char_two _ _

private theorem embedMat_cliqueMap {ℓ : ℕ} (q : BitString ℓ) :
    embedMat (cliqueMap q) = Matrix.of fun i j =>
      bitVal (ZMod 2) (q i) * bitVal (ZMod 2) (q j) := by
  ext i j
  simp only [embedMat, Matrix.of_apply]
  split_ifs with hij
  · subst hij
    rw [cliqueMap, Fin.addCases_left]
    cases q i <;> simp [bitVal]
  · rw [cliqueMap, Fin.addCases_right]
    have hs : ((cliquePairEquiv ℓ).symm (cliquePairEquiv ℓ ⟨{i, j},
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩⟩)).1 =
        ({i, j} : Finset (Fin ℓ)) :=
      congrArg Subtype.val (Equiv.symm_apply_apply (cliquePairEquiv ℓ)
        ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩⟩)
    dsimp only
    rw [hs]
    have hdec : decide (∀ r ∈ ({i, j} : Finset (Fin ℓ)), q r = true) = (q i && q j) := by
      cases hi : q i <;> cases hj : q j <;> simp [hi, hj]
    rw [hdec]
    cases q i <;> cases q j <;> simp [bitVal]

private theorem zmod_two_eq (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem exists_dotProduct_one_zero {ℓ : ℕ} {a b : Fin ℓ → ZMod 2}
    (ha : a ≠ 0) (hab : a ≠ b) : ∃ w : Fin ℓ → ZMod 2, a ⬝ᵥ w = 1 ∧ b ⬝ᵥ w = 0 := by
  classical
  have hne : ∃ i, a i ≠ b i := Function.ne_iff.mp hab
  obtain ⟨i, hi⟩ := hne
  by_cases hai : a i = 1
  · have hbi : b i = 0 := by
      rcases zmod_two_eq (b i) with h | h
      · exact h
      · exact False.elim (hi (hai.trans h.symm))
    refine ⟨Pi.single i 1, ?_, ?_⟩
    · simp [dotProduct, Pi.single_apply, hai]
    · simp [dotProduct, Pi.single_apply, hbi]
  · have hai0 : a i = 0 := by
      rcases zmod_two_eq (a i) with h | h
      · exact h
      · exact False.elim (hai h)
    have hbi1 : b i = 1 := by
      rcases zmod_two_eq (b i) with h | h
      · exact False.elim (hi (hai0.trans h.symm))
      · exact h
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := Function.ne_iff.mp ha
    have haj : a j = 1 := by
      rcases zmod_two_eq (a j) with h | h
      · exact False.elim (hj h)
      · exact h
    by_cases hbj : b j = 0
    · refine ⟨Pi.single j 1, ?_, ?_⟩
      · simp [dotProduct, Pi.single_apply, haj]
      · simp [dotProduct, Pi.single_apply, hbj]
    · have hbj1 : b j = 1 := by
        rcases zmod_two_eq (b j) with h | h
        · exact False.elim (hbj h)
        · exact h
      have hij : i ≠ j := fun h => by subst h; rw [hai0] at haj; exact zero_ne_one haj
      refine ⟨Pi.single j 1 + Pi.single i 1, ?_, ?_⟩
      · rw [dotProduct_add]
        simp [dotProduct, Pi.single_apply, haj, hai0]
      · rw [dotProduct_add]
        simp [dotProduct, Pi.single_apply, hbj1, hbi1, show (1 + 1 : ZMod 2) = 0 by decide]

private theorem exists_dotProduct_one {ℓ : ℕ} {a : Fin ℓ → ZMod 2} (ha : a ≠ 0) :
    ∃ w : Fin ℓ → ZMod 2, a ⬝ᵥ w = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have hai : a i = 1 := by
    rcases zmod_two_eq (a i) with h | h
    · exact False.elim (hi h)
    · exact h
  exact ⟨Pi.single i 1, by simp [dotProduct, Pi.single_apply, hai]⟩

private theorem rankOne_mulVec {ℓ : ℕ} (v w : Fin ℓ → ZMod 2) :
    (Matrix.of fun i j => v i * v j) *ᵥ w = (v ⬝ᵥ w) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

private theorem sidon_rankOneSum {ℓ : ℕ} {v₁ v₂ v₃ v₄ : Fin ℓ → ZMod 2} (h12 : v₁ ≠ v₂)
    (heq : (fun i j => v₁ i * v₁ j + v₂ i * v₂ j) = fun i j => v₃ i * v₃ j + v₄ i * v₄ j) :
    (v₃ = v₁ ∧ v₄ = v₂) ∨ (v₃ = v₂ ∧ v₄ = v₁) := by
  have hmat : Matrix.of (fun i j => v₁ i * v₁ j) + Matrix.of (fun i j => v₂ i * v₂ j) =
      Matrix.of (fun i j => v₃ i * v₃ j) + Matrix.of (fun i j => v₄ i * v₄ j) := by
    ext i j
    exact congrFun (congrFun heq i) j
  have hmv : ∀ w : Fin ℓ → ZMod 2,
      (v₁ ⬝ᵥ w) • v₁ + (v₂ ⬝ᵥ w) • v₂ = (v₃ ⬝ᵥ w) • v₃ + (v₄ ⬝ᵥ w) • v₄ := by
    intro w
    have h := congrArg (· *ᵥ w) hmat
    simpa only [Matrix.add_mulVec, rankOne_mulVec] using h
  have h34 : v₃ ≠ v₄ := by
    intro h
    subst h
    have h0 : ∀ w, (v₁ ⬝ᵥ w) • v₁ + (v₂ ⬝ᵥ w) • v₂ = 0 := by
      intro w
      rw [hmv w, ← two_smul (ZMod 2) ((v₃ ⬝ᵥ w) • v₃)]
      simp [show (2 : ZMod 2) = 0 by decide]
    by_cases hv1 : v₁ = 0
    · subst hv1
      have hv2 : v₂ ≠ 0 := h12.symm
      obtain ⟨w, hw⟩ := exists_dotProduct_one hv2
      have := h0 w
      simp only [zero_dotProduct, zero_smul, zero_add, hw, one_smul] at this
      exact hv2 this
    · obtain ⟨w, hw1, hw2⟩ := exists_dotProduct_one_zero hv1 h12
      have := h0 w
      simp only [hw1, one_smul, hw2, zero_smul, add_zero] at this
      exact hv1 this
  by_cases hv1 : v₁ = 0
  · subst hv1
    have hv2 : v₂ ≠ 0 := h12.symm
    have hsub34 : ∀ w, (v₃ ⬝ᵥ w) • v₃ + (v₄ ⬝ᵥ w) • v₄ ∈ ({0, v₂} : Set (Fin ℓ → ZMod 2)) := by
      intro w
      rw [← hmv w]
      simp only [zero_dotProduct, zero_smul, zero_add]
      rcases zmod_two_eq (v₂ ⬝ᵥ w) with h | h <;>
        simp [h, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hv3_mem : v₃ = 0 ∨ v₃ = v₂ := by
      by_cases hv3 : v₃ = 0
      · exact Or.inl hv3
      · obtain ⟨w, hw3, hw4⟩ := exists_dotProduct_one_zero hv3 h34
        have := hsub34 w
        simp only [hw3, one_smul, hw4, zero_smul, add_zero, Set.mem_insert_iff,
          Set.mem_singleton_iff] at this
        exact this
    have hv4_mem : v₄ = 0 ∨ v₄ = v₂ := by
      by_cases hv4 : v₄ = 0
      · exact Or.inl hv4
      · obtain ⟨w, hw4, hw3⟩ := exists_dotProduct_one_zero hv4 h34.symm
        have := hsub34 w
        simp only [hw3, zero_smul, zero_add, hw4, one_smul, Set.mem_insert_iff,
          Set.mem_singleton_iff] at this
        exact this
    rcases hv3_mem with rfl | rfl <;> rcases hv4_mem with rfl | rfl
    · exact False.elim (h34 rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (h34 rfl)
  · by_cases hv2 : v₂ = 0
    · subst hv2
      have hsub34 : ∀ w, (v₃ ⬝ᵥ w) • v₃ + (v₄ ⬝ᵥ w) • v₄ ∈ ({0, v₁} : Set (Fin ℓ → ZMod 2)) := by
        intro w
        rw [← hmv w]
        simp only [zero_dotProduct, zero_smul, add_zero]
        rcases zmod_two_eq (v₁ ⬝ᵥ w) with h | h <;>
          simp [h, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hv3_mem : v₃ = 0 ∨ v₃ = v₁ := by
        by_cases hv3 : v₃ = 0
        · exact Or.inl hv3
        · obtain ⟨w, hw3, hw4⟩ := exists_dotProduct_one_zero hv3 h34
          have := hsub34 w
          simp only [hw3, one_smul, hw4, zero_smul, add_zero, Set.mem_insert_iff,
            Set.mem_singleton_iff] at this
          exact this
      have hv4_mem : v₄ = 0 ∨ v₄ = v₁ := by
        by_cases hv4 : v₄ = 0
        · exact Or.inl hv4
        · obtain ⟨w, hw4, hw3⟩ := exists_dotProduct_one_zero hv4 h34.symm
          have := hsub34 w
          simp only [hw3, zero_smul, zero_add, hw4, one_smul, Set.mem_insert_iff,
            Set.mem_singleton_iff] at this
          exact this
      rcases hv3_mem with rfl | rfl <;> rcases hv4_mem with rfl | rfl
      · exact False.elim (h34 rfl)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim (h34 rfl)
    · -- Both `v₁` and `v₂` are nonzero and distinct.
      have hv3 : v₃ ≠ 0 := by
        intro h
        subst h
        obtain ⟨w1, hw1a, hw1b⟩ := exists_dotProduct_one_zero hv1 h12
        obtain ⟨w2, hw2a, hw2b⟩ := exists_dotProduct_one_zero hv2 h12.symm
        have h1 := hmv w1
        have h2 := hmv w2
        simp only [hw1a, one_smul, hw1b, zero_smul, add_zero, zero_dotProduct, zero_add] at h1
        simp only [hw2a, one_smul, hw2b, zero_smul, zero_add, zero_dotProduct] at h2
        have hv1_eq : v₁ = v₄ := by
          rcases zmod_two_eq (v₄ ⬝ᵥ w1) with h | h
          · rw [h, zero_smul] at h1; exact False.elim (hv1 h1)
          · rw [h, one_smul] at h1; exact h1
        have hv2_eq : v₂ = v₄ := by
          rcases zmod_two_eq (v₄ ⬝ᵥ w2) with h | h
          · rw [h, zero_smul] at h2; exact False.elim (hv2 h2)
          · rw [h, one_smul] at h2; exact h2
        exact h12 (hv1_eq.trans hv2_eq.symm)
      have hv4 : v₄ ≠ 0 := by
        intro h
        subst h
        obtain ⟨w1, hw1a, hw1b⟩ := exists_dotProduct_one_zero hv1 h12
        obtain ⟨w2, hw2a, hw2b⟩ := exists_dotProduct_one_zero hv2 h12.symm
        have h1 := hmv w1
        have h2 := hmv w2
        simp only [hw1a, one_smul, hw1b, zero_smul, add_zero, zero_dotProduct] at h1
        simp only [hw2a, one_smul, hw2b, zero_smul, zero_add, zero_dotProduct, add_zero] at h2
        have hv1_eq : v₁ = v₃ := by
          rcases zmod_two_eq (v₃ ⬝ᵥ w1) with h | h
          · rw [h, zero_smul] at h1; exact False.elim (hv1 h1)
          · rw [h, one_smul] at h1; exact h1
        have hv2_eq : v₂ = v₃ := by
          rcases zmod_two_eq (v₃ ⬝ᵥ w2) with h | h
          · rw [h, zero_smul] at h2; exact False.elim (hv2 h2)
          · rw [h, one_smul] at h2; exact h2
        exact h12 (hv1_eq.trans hv2_eq.symm)
      have hspan12 : ∀ u ∈ ({v₃, v₄} : Set (Fin ℓ → ZMod 2)),
          u = v₁ ∨ u = v₂ ∨ u = v₁ + v₂ := by
        intro u hu
        have him : ∀ w, (v₃ ⬝ᵥ w) • v₃ + (v₄ ⬝ᵥ w) • v₄ ∈
            ({0, v₁, v₂, v₁ + v₂} : Set (Fin ℓ → ZMod 2)) := by
          intro w
          rw [← hmv w]
          rcases zmod_two_eq (v₁ ⬝ᵥ w) with ha | ha <;>
            rcases zmod_two_eq (v₂ ⬝ᵥ w) with hb | hb <;>
            simp [ha, hb]
        rcases hu with rfl | rfl
        · obtain ⟨w, hw3, hw4⟩ := exists_dotProduct_one_zero hv3 h34
          have himw := him w
          simp only [hw3, one_smul, hw4, zero_smul, add_zero, Set.mem_insert_iff,
            Set.mem_singleton_iff] at himw
          rcases himw with h0 | h1 | h2 | h12_eq
          · exact False.elim (hv3 h0)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h12_eq)
        · obtain ⟨w, hw4, hw3⟩ := exists_dotProduct_one_zero hv4 h34.symm
          have himw := him w
          simp only [hw3, zero_smul, zero_add, hw4, one_smul, Set.mem_insert_iff,
            Set.mem_singleton_iff] at himw
          rcases himw with h0 | h1 | h2 | h12_eq
          · exact False.elim (hv4 h0)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h12_eq)
      have h3m := hspan12 v₃ (Or.inl rfl)
      have h4m := hspan12 v₄ (Or.inr rfl)
      have hnot_add : v₃ ≠ v₁ + v₂ ∧ v₄ ≠ v₁ + v₂ := by
        have hcheck : ∀ a ∈ ({v₁, v₂} : Set (Fin ℓ → ZMod 2)),
            (fun i j => a i * a j + (v₁ + v₂) i * (v₁ + v₂) j) ≠
              fun i j => v₁ i * v₁ j + v₂ i * v₂ j := by
          rintro a (ha | ha) heq'
          · rw [ha] at heq'
            have hmat' : Matrix.of (fun i j => v₁ i * v₁ j) +
                Matrix.of (fun i j => (v₁ + v₂) i * (v₁ + v₂) j) =
                Matrix.of (fun i j => v₁ i * v₁ j) + Matrix.of (fun i j => v₂ i * v₂ j) := by
              ext i j; exact congrFun (congrFun heq' i) j
            obtain ⟨w, hw1, hw2⟩ := exists_dotProduct_one_zero hv1 h12
            have hmw := congrArg (· *ᵥ w) hmat'
            simp only [Matrix.add_mulVec, rankOne_mulVec, add_dotProduct, hw1, hw2, add_zero,
              one_smul, zero_smul] at hmw
            have : v₁ + (v₁ + v₂) = v₁ := hmw
            have hv2_eq : v₁ + v₂ = 0 := add_left_cancel (this.trans (add_zero v₁).symm)
            have : v₁ = v₂ := by
              calc
                v₁ = v₁ + (v₁ + v₂) := by rw [hv2_eq, add_zero]
                _ = (v₁ + v₁) + v₂ := by abel
                _ = v₂ := by
                  rw [← two_smul (ZMod 2) v₁]
                  simp [show (2 : ZMod 2) = 0 by decide]
            exact h12 this
          · rw [ha] at heq'
            have hmat' : Matrix.of (fun i j => v₂ i * v₂ j) +
                Matrix.of (fun i j => (v₁ + v₂) i * (v₁ + v₂) j) =
                Matrix.of (fun i j => v₁ i * v₁ j) + Matrix.of (fun i j => v₂ i * v₂ j) := by
              ext i j; exact congrFun (congrFun heq' i) j
            obtain ⟨w, hw2, hw1⟩ := exists_dotProduct_one_zero hv2 h12.symm
            have hmw := congrArg (· *ᵥ w) hmat'
            simp only [Matrix.add_mulVec, rankOne_mulVec, add_dotProduct, hw1, hw2, zero_add,
              one_smul, zero_smul] at hmw
            have : v₂ + (v₁ + v₂) = v₂ := hmw
            have hv12 : v₁ + v₂ = 0 := add_left_cancel (this.trans (add_zero v₂).symm)
            have : v₁ = v₂ := by
              funext i
              have hi := congrFun hv12 i
              rcases zmod_two_eq (v₁ i) with h1 | h1 <;>
                rcases zmod_two_eq (v₂ i) with h2 | h2 <;>
                simp_all
            exact h12 this
        constructor
        · intro h3
          rcases h4m with h4 | h4 | h4
          · refine hcheck v₁ (Or.inl rfl) ?_
            ext i j
            have hij := congrFun (congrFun heq i) j
            rw [h3, h4, add_comm ((v₁ + v₂) i * (v₁ + v₂) j)] at hij
            exact hij.symm
          · refine hcheck v₂ (Or.inr rfl) ?_
            ext i j
            have hij := congrFun (congrFun heq i) j
            rw [h3, h4, add_comm ((v₁ + v₂) i * (v₁ + v₂) j)] at hij
            exact hij.symm
          · exact h34 (h3.trans h4.symm)
        · intro h4
          rcases h3m with h3 | h3 | h3
          · refine hcheck v₁ (Or.inl rfl) ?_
            ext i j
            have hij := congrFun (congrFun heq i) j
            rw [h3, h4] at hij
            exact hij.symm
          · refine hcheck v₂ (Or.inr rfl) ?_
            ext i j
            have hij := congrFun (congrFun heq i) j
            rw [h3, h4] at hij
            exact hij.symm
          · exact h34 (h3.trans h4.symm)
      rcases h3m with rfl | rfl | h3 <;> rcases h4m with rfl | rfl | h4
      · exact False.elim (h34 rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact False.elim (hnot_add.2 h4)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (h34 rfl)
      · exact False.elim (hnot_add.2 h4)
      · exact False.elim (hnot_add.1 h3)
      · exact False.elim (hnot_add.1 h3)
      · exact False.elim (hnot_add.1 h3)

/-- The Sidon property for the clique support (`Section 2.3`). -/
theorem sidon_cliqueSupport {ℓ : ℕ} {u₁ u₂ u₃ u₄ : BitString (cliqueLength ℓ)}
    (hu1 : u₁ ∈ cliqueSupport ℓ) (hu2 : u₂ ∈ cliqueSupport ℓ)
    (hu3 : u₃ ∈ cliqueSupport ℓ) (hu4 : u₄ ∈ cliqueSupport ℓ)
    (h12 : u₁ ≠ u₂) (hsum : u₁ + u₂ = u₃ + u₄) :
    (u₃ = u₁ ∧ u₄ = u₂) ∨ (u₃ = u₂ ∧ u₄ = u₁) := by
  simp only [cliqueSupport, Finset.mem_image, Finset.mem_univ, true_and] at hu1 hu2 hu3 hu4
  obtain ⟨q₁, rfl⟩ := hu1
  obtain ⟨q₂, rfl⟩ := hu2
  obtain ⟨q₃, rfl⟩ := hu3
  obtain ⟨q₄, rfl⟩ := hu4
  have hmat := congrArg embedMat hsum
  rw [embedMat_add, embedMat_add, embedMat_cliqueMap, embedMat_cliqueMap,
    embedMat_cliqueMap, embedMat_cliqueMap] at hmat
  have heq : (fun i j => bitVal (ZMod 2) (q₁ i) * bitVal (ZMod 2) (q₁ j) +
      bitVal (ZMod 2) (q₂ i) * bitVal (ZMod 2) (q₂ j)) =
      fun i j => bitVal (ZMod 2) (q₃ i) * bitVal (ZMod 2) (q₃ j) +
        bitVal (ZMod 2) (q₄ i) * bitVal (ZMod 2) (q₄ j) := by
    ext i j
    exact congrArg (fun m : Matrix _ _ _ => m i j) hmat
  have hv12 : (fun i => bitVal (ZMod 2) (q₁ i)) ≠ (fun i => bitVal (ZMod 2) (q₂ i)) := by
    intro hv
    apply h12
    congr 1
    funext i
    have hi := congrFun hv i
    cases h1 : q₁ i <;> cases h2 : q₂ i <;> simp_all [bitVal]
  have hsid := sidon_rankOneSum hv12 heq
  rcases hsid with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have hq3 : q₃ = q₁ := funext fun i => by
      have hi := congrFun h3 i
      cases a : q₃ i <;> cases b : q₁ i <;> simp_all [bitVal]
    have hq4 : q₄ = q₂ := funext fun i => by
      have hi := congrFun h4 i
      cases a : q₄ i <;> cases b : q₂ i <;> simp_all [bitVal]
    subst hq3; subst hq4
    exact Or.inl ⟨rfl, rfl⟩
  · have hq3 : q₃ = q₂ := funext fun i => by
      have hi := congrFun h3 i
      cases a : q₃ i <;> cases b : q₂ i <;> simp_all [bitVal]
    have hq4 : q₄ = q₁ := funext fun i => by
      have hi := congrFun h4 i
      cases a : q₄ i <;> cases b : q₁ i <;> simp_all [bitVal]
    subst hq3; subst hq4
    exact Or.inr ⟨rfl, rfl⟩

/-- Subspace evasiveness of the clique support (`Section 2.3`): `|Q ∩ A| ≤ 2 ^ (ℓ' / 2 + 2)`. -/
theorem cliqueSupport_evasive (ℓ : ℕ) (A : AffineSubspace Bool (BitString (cliqueLength ℓ)))
    (_hA : (A : Set (BitString (cliqueLength ℓ))).Nonempty) :
    (#(cliqueSupport ℓ ∩ (Set.toFinite (A : Set (BitString (cliqueLength ℓ)))).toFinset) : ℝ) ≤
      2 ^ ((finrank Bool A.direction : ℝ) / 2 + 2) := by
  classical
  let Q' := cliqueSupport ℓ ∩ (Set.toFinite (A : Set (BitString (cliqueLength ℓ)))).toFinset
  let Vfin := (Set.toFinite (A.direction : Set (BitString (cliqueLength ℓ)))).toFinset
  have hVcard : Vfin.card = 2 ^ finrank Bool A.direction := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    have e : A.direction ≃ Vfin :=
      { toFun := fun v => ⟨v.1, (Set.Finite.mem_toFinset _).mpr v.2⟩
        invFun := fun v => ⟨v.1, (Set.Finite.mem_toFinset _).mp v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr e, natCard_submodule_bool]
  let pairSum : Finset (BitString (cliqueLength ℓ)) → BitString (cliqueLength ℓ) :=
    fun s => ∑ u ∈ s, u
  have hinj : Set.InjOn pairSum (Q'.powersetCard 2 : Finset _) := by
    intro s₁ hs1 s₂ hs2 hsum
    obtain ⟨hs1_sub, hs1_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs1)
    obtain ⟨hs2_sub, hs2_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs2)
    rw [Finset.card_eq_two] at hs1_card hs2_card
    obtain ⟨u₁, u₂, hu12, rfl⟩ := hs1_card
    obtain ⟨u₃, u₄, hu34, rfl⟩ := hs2_card
    have hps1 : pairSum {u₁, u₂} = u₁ + u₂ := by simp [pairSum, Finset.sum_pair hu12]
    have hps2 : pairSum {u₃, u₄} = u₃ + u₄ := by simp [pairSum, Finset.sum_pair hu34]
    rw [hps1, hps2] at hsum
    have hmem (x) (hx : x ∈ ({u₁, u₂} : Finset _)) : x ∈ cliqueSupport ℓ :=
      (Finset.mem_inter.mp (hs1_sub hx)).1
    have hmem2 (x) (hx : x ∈ ({u₃, u₄} : Finset _)) : x ∈ cliqueSupport ℓ :=
      (Finset.mem_inter.mp (hs2_sub hx)).1
    rcases sidon_cliqueSupport
        (hmem u₁ (Finset.mem_insert_self _ _))
        (hmem u₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (hmem2 u₃ (Finset.mem_insert_self _ _))
        (hmem2 u₄ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        hu12 hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm _ _
  have hmaps : ∀ s ∈ Q'.powersetCard 2, pairSum s ∈ Vfin := by
    intro s hs
    obtain ⟨hs_sub, hs_card⟩ := Finset.mem_powersetCard.mp hs
    rw [Finset.card_eq_two] at hs_card
    obtain ⟨u, v, huv, rfl⟩ := hs_card
    have huA : u ∈ A := (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp
      (hs_sub (Finset.mem_insert_self _ _))).2
    have hvA : v ∈ A := (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp
      (hs_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
    have hneg : -v = v := funext fun i => by rw [Pi.neg_apply]; cases v i <;> rfl
    have hdir : u + v ∈ A.direction := by
      simpa only [vsub_eq_sub, sub_eq_add_neg, hneg] using
        AffineSubspace.vsub_mem_direction huA hvA
    exact (Set.Finite.mem_toFinset _).mpr (by simpa [pairSum, Finset.sum_pair huv] using hdir)
  have hchoose : Q'.card.choose 2 ≤ 2 ^ finrank Bool A.direction := by
    rw [← hVcard, ← Finset.card_powersetCard]
    exact Finset.card_le_card_of_injOn pairSum (fun s hs => Finset.mem_coe.mpr (hmaps s hs)) hinj
  have hsq_nat : (Q'.card - 1) ^ 2 ≤ 2 ^ (finrank Bool A.direction + 1) := by
    have hc : (Q'.card - 1) * Q'.card = 2 * Q'.card.choose 2 := by
      simpa [Nat.descFactorial_succ, Nat.descFactorial_one] using
        Nat.descFactorial_eq_factorial_mul_choose Q'.card 2
    have hmul : (Q'.card - 1) * Q'.card ≤ 2 ^ (finrank Bool A.direction + 1) := by
      rw [pow_succ]
      omega
    rw [sq]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le Q'.card 1)).trans hmul
  have hreal_sub : ((Q'.card : ℝ) - 1) ≤
      2 ^ (((finrank Bool A.direction : ℝ) + 1) / 2) := by
    rcases le_or_gt Q'.card 1 with hle1 | hgt1
    · have : (Q'.card : ℝ) - 1 ≤ 0 := by exact_mod_cast (by linarith : (Q'.card : ℤ) - 1 ≤ 0)
      exact this.trans (by positivity)
    · have hsub : ((Q'.card - 1 : ℕ) : ℝ) = (Q'.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hsq_real : ((Q'.card : ℝ) - 1) ^ 2 ≤
          (2 : ℝ) ^ (finrank Bool A.direction + 1) := by
        rw [← hsub]
        exact_mod_cast hsq_nat
      have h2eq : (2 : ℝ) ^ (finrank Bool A.direction + 1) =
          (2 ^ (((finrank Bool A.direction : ℝ) + 1) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast ((2 : ℝ) ^ _),
          ← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        ring
      rw [h2eq] at hsq_real
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_real
  have h1le : (1 : ℝ) ≤ 2 ^ (((finrank Bool A.direction : ℝ) + 1) / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have h2pow : 2 * (2 : ℝ) ^ (((finrank Bool A.direction : ℝ) + 1) / 2) ≤
      (2 : ℝ) ^ ((finrank Bool A.direction : ℝ) / 2 + 2) := by
    rw [show (2 : ℝ) * 2 ^ (((finrank Bool A.direction : ℝ) + 1) / 2) =
        (2 : ℝ) ^ (1 : ℝ) * 2 ^ (((finrank Bool A.direction : ℝ) + 1) / 2) by simp,
      ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

/-- **Theorem 0 (Barrier result)**: the `2`-local clique source `cliqueSource ℓ` (with min-entropy
`ℓ ≥ √(cliqueLength ℓ)`) is at statistical distance at least `1 - 2 ^ (2 - ℓ' / 2)` from any
convex combination of affine sources of dimension at least `ℓ'`. -/
theorem theorem_0 (ℓ ℓ' : ℕ) {ι : Type} [Finite ι] (μ : PMF ι)
    (F : ι → PMF (BitString (cliqueLength ℓ)))
    (hF : ∀ i ∈ μ.support, ∃ k ≥ ℓ', IsAffineSource (F i) k) :
    1 - (2 : ℝ) ^ (2 - (ℓ' : ℝ) / 2) ≤ dist (cliqueSource ℓ) (μ.bind F) := by
  let : Fintype ι := Fintype.ofFinite ι
  let Q := cliqueSupport ℓ
  let Qs : Set (BitString (cliqueLength ℓ)) := Q
  have hmeas (p : PMF (BitString (cliqueLength ℓ))) :
      (p.toOuterMeasure Qs).toReal = ∑ x : BitString (cliqueLength ℓ),
        if x ∈ Q then (p x).toReal else 0 := by
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Q <;> simp [hx, Qs]
  have hprob_Q : ((cliqueSource ℓ).toOuterMeasure Qs).toReal = 1 := by
    rw [hmeas]
    calc
      ∑ x ∈ Finset.univ, (if x ∈ Q then (cliqueSource ℓ x).toReal else 0)
        = ∑ x ∈ Finset.univ, (cliqueSource ℓ x).toReal := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ Q
          · simp [hx]
          · have hnot : x ∉ (cliqueSource ℓ).support := fun h =>
              hx (mem_support_cliqueSource_iff.mp h)
            simp [hx, (cliqueSource ℓ).apply_eq_zero_iff x |>.mpr hnot]
      _ = 1 := sum_toReal (cliqueSource ℓ)
  have hprob_comp : ∀ i ∈ μ.support,
      ((F i).toOuterMeasure Qs).toReal ≤ (2 : ℝ) ^ (2 - (ℓ' : ℝ) / 2) := by
    intro i hi
    obtain ⟨k, hkℓ', A, hA, hdim, hFi⟩ := hF i hi
    rw [hFi, hmeas]
    have hsum : ∑ x ∈ Finset.univ, (if x ∈ Q then (uniformAffine A hA x).toReal else 0) =
        ((Q ∩ (Set.toFinite (A : Set (BitString (cliqueLength ℓ)))).toFinset).card : ℝ) /
          (2 ^ k : ℝ) := by
      have hterm (x : BitString (cliqueLength ℓ)) :
          (if x ∈ Q then (uniformAffine A hA x).toReal else 0) =
          if x ∈ Q ∩ (Set.toFinite (A : Set (BitString (cliqueLength ℓ)))).toFinset then
            ((2 ^ k : ℕ) : ℝ)⁻¹ else 0 := by
        by_cases hxQ : x ∈ Q <;> by_cases hxA : x ∈ A
        · have hxmem : x ∈ Q ∩ (Set.toFinite (A : Set _)).toFinset :=
            Finset.mem_inter.mpr ⟨hxQ, (Set.Finite.mem_toFinset _).mpr hxA⟩
          simp [hxQ, hxmem, uniformAffine_apply, hxA, hdim]
        · have hxnot : x ∉ Q ∩ (Set.toFinite (A : Set _)).toFinset := by simp [hxA]
          simp [hxQ, hxA, hxnot, uniformAffine_apply]
        · have hxnot : x ∉ Q ∩ (Set.toFinite (A : Set _)).toFinset := by simp [hxQ]
          simp [hxQ, hxnot]
        · have hxnot : x ∉ Q ∩ (Set.toFinite (A : Set _)).toFinset := by simp [hxQ]
          simp [hxQ, hxnot]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsum]
    have hev := cliqueSupport_evasive ℓ A hA
    rw [hdim] at hev
    have hdiv : ((Q ∩ (Set.toFinite (A : Set _)).toFinset).card : ℝ) / (2 ^ k : ℝ) ≤
        2 ^ ((k : ℝ) / 2 + 2) / (2 : ℝ) ^ (k : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) k]
      exact div_le_div_of_nonneg_right hev (by positivity)
    refine hdiv.trans ?_
    rw [← Real.rpow_sub (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hkreal : (ℓ' : ℝ) ≤ k := by exact_mod_cast hkℓ'
    linarith
  have hprob_bind :
      ((μ.bind F).toOuterMeasure Qs).toReal ≤ (2 : ℝ) ^ (2 - (ℓ' : ℝ) / 2) := by
    rw [hmeas]
    have hterm : ∀ x : BitString (cliqueLength ℓ),
        (if x ∈ Q then (μ.bind F x).toReal else 0) =
          ∑ i ∈ Finset.univ, (μ i).toReal * (if x ∈ Q then (F i x).toReal else 0) := by
      intro x
      by_cases hx : x ∈ Q
      · simp only [hx, ite_true, PMF.bind_apply, tsum_fintype]
        rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (μ.apply_ne_top i)
          ((F i).apply_ne_top x))]
        exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul
      · simp only [hx, ite_false, mul_zero, Finset.sum_const_zero]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    calc
      ∑ i, ∑ x, (μ i).toReal * (if x ∈ Q then (F i x).toReal else 0)
        = ∑ i, (μ i).toReal * ∑ x, (if x ∈ Q then (F i x).toReal else 0) := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i, (μ i).toReal * (2 : ℝ) ^ (2 - (ℓ' : ℝ) / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : i ∈ μ.support
          · have hc := hprob_comp i hi
            rw [hmeas] at hc
            exact mul_le_mul_of_nonneg_left hc ENNReal.toReal_nonneg
          · rw [(μ.apply_eq_zero_iff i).mpr hi, ENNReal.toReal_zero, zero_mul, zero_mul]
      _ = (2 : ℝ) ^ (2 - (ℓ' : ℝ) / 2) := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hdiff : ((cliqueSource ℓ).toOuterMeasure Qs).toReal -
      ((μ.bind F).toOuterMeasure Qs).toReal ≤ dist (cliqueSource ℓ) (μ.bind F) := by
    have h := abs_sum_mul_sub_le (cliqueSource ℓ) (μ.bind F)
      (fun x => if x ∈ Q then (1 / 2 : ℝ) else (-1 / 2 : ℝ))
      (bound := 1 / 2) (fun x => by split_ifs <;> norm_num)
    have hid (p : PMF (BitString (cliqueLength ℓ))) :
        ∑ a, (p a).toReal * (if a ∈ Q then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) =
          (p.toOuterMeasure Qs).toReal - 1 / 2 := by
      have ht (a : BitString (cliqueLength ℓ)) :
          (p a).toReal * (if a ∈ Q then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) =
            (if a ∈ Q then (p a).toReal else 0) - 1 / 2 * (p a).toReal := by
        split_ifs <;> ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal, mul_one]
      rw [hmeas]
    rw [hid, hid, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] at h
    exact (le_abs_self _).trans (by simpa only [sub_sub_sub_cancel_right] using h)
  linarith

end Papers.lipics_icalp_2022_10
