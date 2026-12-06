module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Costa, Garud N. Iyengar,
   "Distributionally Robust End-to-End Portfolio Construction", arXiv:2206.05134 (v1),
   https://arxiv.org/abs/2206.05134. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05134.Defs

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dualization and Joint Convexity of the Distributionally Robust Layer

Formalization of Section 2.2.2 and Appendix C of Costa and Iyengar, *Distributionally Robust
End-to-End Portfolio Construction* under standard Lean axioms:

1. **Minimax exchange for the DR layer**:
   - `Papers.arxiv_2206_05134.convexOn_weightedDeviationObj_pair` and
     `Papers.arxiv_2206_05134.convexOn_weightedDeviationObj_left`: convexity of
     `weightedDeviationObj` in `(c, z)` and in `c` for fixed `p ∈ probSimplex τ`.
   - `Papers.arxiv_2206_05134.concaveOn_weightedDeviationObj_right` and
     `Papers.arxiv_2206_05134.continuous_weightedDeviationObj_right`: concavity and continuity
     of `weightedDeviationObj` in `p`.
   - `Papers.arxiv_2206_05134.drWorstCaseRisk_eq_iInf_iSup`: exchange of `sup_{p ∈ P(δ)}` and
     `inf_{c ∈ ℝ}` via Sion's minimax theorem
     (`Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn`).

2. **Lagrangian dualization of the inner maximization**:
   - `Papers.arxiv_2206_05134.drDualRisk_eq_perspective_sum`: closed-form perspective conjugate
     formula `ξ + δ * λ + (λ / T) * ∑ j, φ*((R(ε_j ⬝ᵥ z - c) - ξ) / λ)` for `0 < λ`.
   - `Papers.arxiv_2206_05134.drDualRisk_zero_eq_of_domain`: exact recession perspective
     evaluation of `drDualRisk` at `λ = 0`.
   - `Papers.arxiv_2206_05134.exists_isMinOn_drDualRisk_of_pos` and
     `Papers.arxiv_2206_05134.drDualRisk_strong_duality_of_pos`: primal-dual attainment and
     strong duality for `0 < δ`.
   - `Papers.arxiv_2206_05134.drDualRisk_strong_duality_of_zero`: zero-radius strong duality
     for `δ = 0`.

3. **Joint epigraph convexity of the dualized DR objective**:
   - `Papers.arxiv_2206_05134.convex_epigraph_drDualRisk` and
     `Papers.arxiv_2206_05134.convex_epigraph_drDualRisk_on_simplex`: joint convexity of
     `(z, c, λ, ξ) ↦ drDualRisk φ R ε δ z c λ ξ` in `((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ`.
   - `Papers.arxiv_2206_05134.convex_epigraph_drDualObj` and
     `Papers.arxiv_2206_05134.convex_epigraph_drDualObj_on_simplex`: joint convexity of
     `(z, c, λ, ξ) ↦ drDualObj φ R ε δ γ yhat z c λ ξ`.

4. **Equivalence of the DR minimax problem and the dualized minimization problem**:
   - `Papers.arxiv_2206_05134.drWorstCaseRisk_eq_iInf_drDualRisk_of_pos`,
     `Papers.arxiv_2206_05134.drMinimaxObj_eq_iInf_drDualObj_of_pos`, and
     `Papers.arxiv_2206_05134.drMinimax_eq_drDual_of_pos` (`0 < δ`).
   - `Papers.arxiv_2206_05134.drWorstCaseRisk_eq_iInf_drDualRisk_of_zero`,
     `Papers.arxiv_2206_05134.drMinimaxObj_eq_iInf_drDualObj_of_zero`, and
     `Papers.arxiv_2206_05134.drMinimax_eq_drDual_of_zero` (`δ = 0`).
   - `Papers.arxiv_2206_05134.drDualLayer_nonvacuity_witness` and
     `Papers.arxiv_2206_05134.drDualRisk_zero_radius_nonattainment_witness`: explicit
     positive-radius attainment witness and zero-radius dual non-attainment witness.
-/

public section

noncomputable section

open Finset Matrix ProbabilityTheory Set Optimization

namespace Papers.arxiv_2206_05134

/-! ### Private algebraic and `EReal` helpers -/

private lemma isProbDist_uniformDist {τ : Type*} [Fintype τ] [Nonempty τ] :
    ProbabilityTheory.IsProbDist (uniformDist τ) := by
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp [uniformDist_apply, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

private lemma uniformDist_pos {τ : Type*} [Fintype τ] [Nonempty τ] (j : τ) :
    0 < uniformDist τ j :=
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

private lemma coe_mul_add_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a b : EReal) :
    (c : EReal) * (a + b) = (c : EReal) * a + (c : EReal) * b := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp
  · induction a <;> induction b <;>
      simp [EReal.coe_mul_bot_of_pos hc', EReal.coe_mul_top_of_pos hc',
        ← EReal.coe_mul, ← EReal.coe_add, mul_add]

private lemma coe_mul_finset_sum {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (f : ι → EReal) :
    (c : EReal) * (∑ j ∈ s, f j) = ∑ j ∈ s, (c : EReal) * f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, coe_mul_add_of_nonneg hc, ih]

private lemma coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ j ∈ s, f j : ℝ) : EReal) = ∑ j ∈ s, (f j : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, EReal.coe_add, ih]

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

private lemma finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ j ∈ s, f j ≠ ⊥) :
    (∑ j ∈ s, f j) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact ereal_add_ne_bot (hf j (Finset.mem_insert_self j s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma finset_sum_eq_top_of_mem {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ j ∈ s, f j ≠ ⊥) {j₀ : ι} (hj₀ : j₀ ∈ s) (htop : f j₀ = ⊤) :
    (∑ j ∈ s, f j) = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hj₀, htop]
  exact EReal.top_add_of_ne_bot (finset_sum_ne_bot (s.erase j₀) fun k hk ↦
    hf k (Finset.mem_of_mem_erase hk))

private lemma coe_ciInf_eq_iInf_coe {g : ℝ → ℝ} (hbdd : BddBelow (Set.range g)) :
    ((⨅ c : ℝ, g c : ℝ) : EReal) = ⨅ c : ℝ, (g c : EReal) := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun c ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hbdd c)
  · have htop : (⨅ c : ℝ, (g c : EReal)) ≠ ⊤ :=
      (lt_of_le_of_lt (iInf_le (fun c ↦ (g c : EReal)) 0) (EReal.coe_lt_top _)).ne
    obtain ⟨b, hb⟩ := hbdd
    have hbot : (⨅ c : ℝ, (g c : EReal)) ≠ ⊥ := by
      have hge : (b : EReal) ≤ ⨅ c : ℝ, (g c : EReal) :=
        le_iInf fun c ↦ EReal.coe_le_coe_iff.mpr (hb ⟨c, rfl⟩)
      exact (lt_of_lt_of_le (EReal.bot_lt_coe b) hge).ne'
    have hm : (((⨅ c : ℝ, (g c : EReal)).toReal : ℝ) : EReal) = ⨅ c : ℝ, (g c : EReal) :=
      EReal.coe_toReal htop hbot
    rw [← hm]
    refine EReal.coe_le_coe_iff.mpr (le_ciInf fun c ↦ ?_)
    exact EReal.coe_le_coe_iff.mp (hm.trans_le (iInf_le (fun c ↦ (g c : EReal)) c))

private def subRealOrderIso (r : ℝ) : EReal ≃o EReal where
  toFun x := x - (r : EReal)
  invFun x := x + (r : EReal)
  left_inv x := by
    dsimp only
    induction x with
    | bot => simp
    | coe x => rw [← EReal.coe_sub, ← EReal.coe_add, sub_add_cancel]
    | top => simp
  right_inv x := by
    dsimp only
    induction x with
    | bot => simp
    | coe x => rw [← EReal.coe_add, ← EReal.coe_sub, add_sub_cancel_right]
    | top => simp
  map_rel_iff' {a b} := by
    induction a with
    | bot => simp
    | coe x =>
      induction b with
      | bot => simp [← EReal.coe_sub]
      | coe y => simp [← EReal.coe_sub]
      | top => simp [← EReal.coe_sub]
    | top =>
      induction b with
      | bot => simp
      | coe y => simp [← EReal.coe_sub]
      | top => simp

private lemma iInf_sub_coe {α : Sort*} (f : α → EReal) (r : ℝ) :
    (⨅ x : α, f x) - (r : EReal) = ⨅ x : α, (f x - (r : EReal)) :=
  (subRealOrderIso r).map_iInf f

private lemma ereal_sub_coe_le_coe_iff (a : EReal) (r t : ℝ) :
    a - (r : EReal) ≤ (t : EReal) ↔ a ≤ ((t + r : ℝ) : EReal) := by
  induction a with
  | bot => simp
  | coe x =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add
  | top => simp

/-! ### 1. Minimax exchange for the DR layer (Appendix C) -/

section MinimaxExchange

/-- Joint convexity of `(c, z) ↦ weightedDeviationObj R ε c z p` on `ℝ × (ι → ℝ)` for fixed
`p ∈ probSimplex τ` when `R` is convex on `Set.univ`. -/
theorem convexOn_weightedDeviationObj_pair {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (ε : τ → ι → ℝ)
    {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    ConvexOn ℝ Set.univ (fun cz : ℝ × (ι → ℝ) ↦ weightedDeviationObj R ε cz.1 cz.2 p) := by
  refine ⟨convex_univ, fun cz₁ _ cz₂ _ a b ha hb hab ↦ ?_⟩
  simp only [weightedDeviationObj_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hid : dotProduct (ε j) (a • cz₁.2 + b • cz₂.2) - (a * cz₁.1 + b * cz₂.1) =
      a * (dotProduct (ε j) cz₁.2 - cz₁.1) + b * (dotProduct (ε j) cz₂.2 - cz₂.1) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hid]
  have hconv : R (a * (dotProduct (ε j) cz₁.2 - cz₁.1) + b * (dotProduct (ε j) cz₂.2 - cz₂.1)) ≤
      a * R (dotProduct (ε j) cz₁.2 - cz₁.1) + b * R (dotProduct (ε j) cz₂.2 - cz₂.1) := by
    simpa [smul_eq_mul] using hR.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hconv (hp.nonneg j)
  linarith

/-- Convexity of `c ↦ weightedDeviationObj R ε c z p` on `Set.univ` for fixed
`p ∈ probSimplex τ` and `z : ι → ℝ` when `R` is convex on `Set.univ`. -/
theorem convexOn_weightedDeviationObj_left {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (ε : τ → ι → ℝ) (z : ι → ℝ)
    {p : τ → ℝ} (hp : p ∈ probSimplex τ) :
    ConvexOn ℝ Set.univ (fun c ↦ weightedDeviationObj R ε c z p) := by
  refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab ↦ ?_⟩
  have hpair := (convexOn_weightedDeviationObj_pair hR ε hp).2
    (Set.mem_univ (c₁, z)) (Set.mem_univ (c₂, z)) ha hb hab
  have hcomb : a • (c₁, z) + b • (c₂, z) = (a * c₁ + b * c₂, a • z + b • z) := rfl
  have hz : a • z + b • z = z := by
    rw [← add_smul, hab, one_smul]
  rw [hcomb, hz] at hpair
  simpa [smul_eq_mul] using hpair

/-- Continuity of `c ↦ weightedDeviationObj R ε c z p` on `ℝ` whenever `R` is convex on
`Set.univ`. -/
theorem continuous_weightedDeviationObj_left {τ ι : Type*} [Fintype τ] [Fintype ι]
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (ε : τ → ι → ℝ) (z : ι → ℝ) (p : τ → ℝ) :
    Continuous (fun c ↦ weightedDeviationObj R ε c z p) := by
  have hR_cont : Continuous R := continuousOn_univ.mp (hR.continuousOn isOpen_univ)
  simp only [weightedDeviationObj_def]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (hR_cont.comp (continuous_const.sub continuous_id))

/-- Concavity of `p ↦ weightedDeviationObj R ε c z p` on `Set.univ` for fixed `c : ℝ` and
`z : ι → ℝ`. -/
theorem concaveOn_weightedDeviationObj_right {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (c : ℝ) (z : ι → ℝ) :
    ConcaveOn ℝ Set.univ (fun p ↦ weightedDeviationObj R ε c z p) := by
  let L : (τ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ weightedDeviationObj R ε c z p
      map_add' := fun p₁ p₂ ↦ by
        simp only [weightedDeviationObj_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a p ↦ by
        simp only [weightedDeviationObj_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, Finset.mul_sum] }
  exact L.concaveOn convex_univ

/-- Continuity of `p ↦ weightedDeviationObj R ε c z p` on `τ → ℝ` for fixed `c : ℝ` and
`z : ι → ℝ`. -/
theorem continuous_weightedDeviationObj_right {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (c : ℝ) (z : ι → ℝ) :
    Continuous (fun p ↦ weightedDeviationObj R ε c z p) := by
  simp only [weightedDeviationObj_def]
  exact continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const

/-- **Minimax exchange for the DR layer (Appendix C)**: when `R : ℝ → ℝ` is convex and
nonnegative, `φ` is a proper lower semicontinuous convex divergence generator with `φ 1 = 0`,
and `0 ≤ δ`, the worst-case deviation risk over `ambiguitySet φ δ` exchanges `sup_{p ∈ P(δ)}`
and `inf_{c ∈ ℝ}`:
`drWorstCaseRisk φ R ε δ z =`
`  ⨅ c : ℝ, ⨆ p ∈ ambiguitySet φ δ, ((weightedDeviationObj R ε c z p : ℝ) : EReal)`. -/
theorem drWorstCaseRisk_eq_iInf_iSup {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    {φ : ℝ → EReal} (hφ1 : φ 1 = 0) (hφ_bot : ∀ w, 0 ≤ w → φ w ≠ ⊥)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (Optimization.posExtend φ))
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (hR_nn : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (z : ι → ℝ) :
    drWorstCaseRisk φ R ε δ z =
      ⨅ c : ℝ, ⨆ p ∈ ambiguitySet φ δ, ((weightedDeviationObj R ε c z p : ℝ) : EReal) := by
  have hq_prob : ProbabilityTheory.IsProbDist (uniformDist τ) := isProbDist_uniformDist
  have hY_ne : (ambiguitySet φ δ).Nonempty :=
    ⟨uniformDist τ, Optimization.mem_phiDivAmbiguityBall_self hφ1 hq_prob hδ⟩
  have hY_conv : Convex ℝ (ambiguitySet φ δ) :=
    Optimization.convex_phiDivAmbiguityBall hφ_conv hφ_bot hq_prob.nonneg δ
  have hY_comp : IsCompact (ambiguitySet φ δ) :=
    Optimization.isCompact_phiDivAmbiguityBall hφ_lsc hq_prob.nonneg δ
  have hinner : ∀ p ∈ ambiguitySet φ δ,
      ((deviationRisk R ε z p : ℝ) : EReal) =
        ⨅ c : ℝ, ((weightedDeviationObj R ε c z p : ℝ) : EReal) := fun p hp ↦ by
    rw [deviationRisk_def]
    refine coe_ciInf_eq_iInf_coe ⟨0, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.1.nonneg j) (hR_nn _)
  have hsion := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    (X := (Set.univ : Set ℝ)) (Y := ambiguitySet φ δ)
    (L := fun c p ↦ weightedDeviationObj R ε c z p)
    hY_ne hY_conv hY_comp
    (fun p _ ↦ (continuous_weightedDeviationObj_left hR ε z p).continuousOn)
    (fun p hp ↦ convexOn_weightedDeviationObj_left hR ε z hp.1)
    (fun c _ ↦ (continuous_weightedDeviationObj_right R ε c z).continuousOn)
    (fun c _ ↦ (concaveOn_weightedDeviationObj_right R ε c z).subset (Set.subset_univ _) hY_conv)
  rw [drWorstCaseRisk_def]
  have hsup_congr :
      (⨆ p ∈ ambiguitySet φ δ, ((deviationRisk R ε z p : ℝ) : EReal)) =
        ⨆ p ∈ ambiguitySet φ δ, ⨅ c ∈ (Set.univ : Set ℝ),
          ((weightedDeviationObj R ε c z p : ℝ) : EReal) := by
    refine iSup_congr fun p ↦ iSup_congr fun hp ↦ ?_
    rw [hinner p hp, iInf_univ]
  rw [hsup_congr, hsion, iInf_univ]

end MinimaxExchange

/-! ### 2. Lagrangian dualization of the inner maximization (Appendix C) -/

section InnerDualization

/-- Closed-form perspective conjugate expression for `drDualRisk` when `0 < lam`
(Appendix C, eq. (12)):
`drDualRisk φ R ε δ z c lam xi = ξ + δ * lam + (lam / T) * ∑ j, φ*((R(ε_j ⬝ᵥ z - c) - ξ) / lam)`. -/
theorem drDualRisk_eq_perspective_sum {τ ι : Type*} [Fintype τ] [Fintype ι]
    {φ : ℝ → EReal} (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ : ℝ) (z : ι → ℝ) (c : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (xi : ℝ) :
    drDualRisk φ R ε δ z c lam xi =
      ((xi + δ * lam : ℝ) : EReal) +
        (((lam / (Fintype.card τ : ℝ) : ℝ) : EReal) *
          ∑ j, Optimization.posFenchelConjugate φ
            ((R (dotProduct (ε j) z - c) - xi) / lam)) := by
  rw [drDualRisk_apply]
  congr 1
  have hcoeff_nn : 0 ≤ lam / (Fintype.card τ : ℝ) :=
    div_nonneg hlam.le (Nat.cast_nonneg _)
  rw [coe_mul_finset_sum Finset.univ hcoeff_nn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Optimization.posPerspConjugate_eq_mul_of_pos hφ_nn hlam, uniformDist_apply,
    ← mul_assoc, ← EReal.coe_mul, inv_mul_eq_div]

/-- Recession perspective evaluation of `drDualRisk` at `lam = 0` when `φ 0 ≠ ⊤` and the effective
domain of `φ` is unbounded above (Appendix C, eq. (12)):
`drDualRisk φ R ε δ z c 0 xi` equals `(xi : EReal)` if `R (ε j ⬝ᵥ z - c) ≤ xi` for all `j`,
and `⊤` otherwise. -/
theorem drDualRisk_zero_eq_of_domain {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    {φ : ℝ → EReal} (hφ0 : φ 0 ≠ ⊤) (hinf : ∀ M : ℝ, ∃ s, M ≤ s ∧ φ s ≠ ⊤)
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ : ℝ) (z : ι → ℝ) (c xi : ℝ) :
    drDualRisk φ R ε δ z c 0 xi =
      if ∀ j : τ, R (dotProduct (ε j) z - c) ≤ xi then (xi : EReal) else ⊤ := by
  rw [drDualRisk_apply]
  simp only [mul_zero, add_zero]
  split_ifs with h
  · have hsum : (∑ j : τ, ((uniformDist τ j : ℝ) : EReal) *
        Optimization.posPerspConjugate φ 0 (R (dotProduct (ε j) z - c) - xi)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Optimization.posPerspConjugate_zero_of_nonpos_of_ne_top hφ0 (sub_nonpos.mpr (h j)),
        mul_zero]
    rw [hsum, add_zero]
  · push Not at h
    obtain ⟨j₀, hj₀⟩ := h
    have hnbot : ∀ j ∈ Finset.univ,
        ((uniformDist τ j : ℝ) : EReal) *
          Optimization.posPerspConjugate φ 0 (R (dotProduct (ε j) z - c) - xi) ≠ ⊥ :=
      fun j _ ↦ (EReal.mul_ne_bot _ _).2
        ⟨.inl (EReal.coe_ne_bot _),
          .inr (Optimization.posPerspConjugate_ne_bot ⟨0, le_rfl, hφ0⟩ _ _),
          .inl (EReal.coe_ne_top _),
          .inl (EReal.coe_nonneg.mpr (uniformDist_pos j).le)⟩
    have htop0 :
        ((uniformDist τ j₀ : ℝ) : EReal) *
          Optimization.posPerspConjugate φ 0 (R (dotProduct (ε j₀) z - c) - xi) = ⊤ := by
      rw [Optimization.posPerspConjugate_zero_of_pos hinf (sub_pos.mpr hj₀),
        EReal.coe_mul_top_of_pos (uniformDist_pos j₀)]
    have hsum_top := finset_sum_eq_top_of_mem Finset.univ hnbot (Finset.mem_univ j₀) htop0
    rw [hsum_top, EReal.coe_add_top]

/-- Primal–dual attainment for the inner maximization over `ambiguitySet φ δ` when `0 < δ`
(Appendix C, eq. (12) via Slater's condition). -/
theorem exists_isMinOn_drDualRisk_of_pos {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    {φ : ℝ → EReal} (hφ1 : φ 1 = 0) (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (Optimization.posExtend φ))
    (hw₁ : ∃ w₁, 0 ≤ w₁ ∧ w₁ < 1 ∧ φ w₁ ≠ ⊤)
    (hw₂ : ∃ w₂, 1 < w₂ ∧ φ w₂ ≠ ⊤)
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ι → ℝ) (c : ℝ) :
    ∃ pStar ∈ ambiguitySet φ δ, ∃ lamStar : ℝ, 0 ≤ lamStar ∧ ∃ xiStar : ℝ,
      drDualRisk φ R ε δ z c lamStar xiStar =
        ((weightedDeviationObj R ε c z pStar : ℝ) : EReal) := by
  simp only [weightedDeviationObj_apply, drDualRisk_def]
  exact Optimization.exists_isMinOn_phiDivDualObj_of_pos
    hφ1 hφ_nn hφ_conv hφ_lsc hw₁ hw₂ isProbDist_uniformDist uniformDist_pos hδ
    (fun j ↦ R (dotProduct (ε j) z - c))

/-- Strong Lagrangian duality for the inner maximization over `ambiguitySet φ δ` when `0 < δ`
(Appendix C, eq. (12) via Slater's condition). -/
theorem drDualRisk_strong_duality_of_pos {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    {φ : ℝ → EReal} (hφ1 : φ 1 = 0) (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (Optimization.posExtend φ))
    (hw₁ : ∃ w₁, 0 ≤ w₁ ∧ w₁ < 1 ∧ φ w₁ ≠ ⊤)
    (hw₂ : ∃ w₂, 1 < w₂ ∧ φ w₂ ≠ ⊤)
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ι → ℝ) (c : ℝ) :
    (⨆ p ∈ ambiguitySet φ δ, ((weightedDeviationObj R ε c z p : ℝ) : EReal)) =
      ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, drDualRisk φ R ε δ z c lam xi := by
  simp only [weightedDeviationObj_apply, drDualRisk_def]
  exact Optimization.iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj
    hφ1 hφ_nn hφ_conv hφ_lsc hw₁ hw₂ isProbDist_uniformDist uniformDist_pos hδ
    (fun j ↦ R (dotProduct (ε j) z - c))

/-- Zero-radius strong duality for the inner maximization over `ambiguitySet φ 0` (`δ = 0`)
under strict positivity of `φ` away from `1`. -/
theorem drDualRisk_strong_duality_of_zero {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    {φ : ℝ → EReal} (hφ1 : φ 1 = 0)
    (hφ_strict : ∀ w, 0 ≤ w → w ≠ 1 → 0 < φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (Optimization.posExtend φ))
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (z : ι → ℝ) (c : ℝ) :
    (⨆ p ∈ ambiguitySet φ 0, ((weightedDeviationObj R ε c z p : ℝ) : EReal)) =
      ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, drDualRisk φ R ε 0 z c lam xi := by
  simp only [weightedDeviationObj_apply, drDualRisk_def]
  exact Optimization.iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj_of_zero
    hφ1 hφ_strict hφ_conv hφ_lsc isProbDist_uniformDist uniformDist_pos
    (fun j ↦ R (dotProduct (ε j) z - c))

end InnerDualization

/-! ### 3. Joint epigraph convexity of the dualized DR objective (Appendix C) -/

section JointConvexity

private lemma convex_epigraph_drDualRisk_unconstrained {τ ι : Type*} [Fintype τ] [Fintype ι]
    {φ : ℝ → EReal} (hdom : ∃ s, 0 ≤ s ∧ φ s ≠ ⊤)
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (ε : τ → ι → ℝ) (δ : ℝ) :
    Convex ℝ
      {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
        drDualRisk φ R ε δ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change drDualRisk φ R ε δ p₁.1.1 p₁.1.2.1 p₁.1.2.2.1 p₁.1.2.2.2 ≤ (p₁.2 : EReal) at hp₁
  change drDualRisk φ R ε δ p₂.1.1 p₂.1.2.1 p₂.1.2.2.1 p₂.1.2.2.2 ≤ (p₂.2 : EReal) at hp₂
  change drDualRisk φ R ε δ
      (a • p₁.1.1 + b • p₂.1.1) (a * p₁.1.2.1 + b * p₂.1.2.1)
      (a * p₁.1.2.2.1 + b * p₂.1.2.2.1) (a * p₁.1.2.2.2 + b * p₂.1.2.2.2) ≤
    ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · simp only [drDualRisk_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    nlinarith
  · have hq_pos : ∀ j : τ, 0 < uniformDist τ j := uniformDist_pos
    let lamMap : ((ι → ℝ) × ℝ × ℝ × ℝ) →ᵃ[ℝ] ℝ :=
      { toFun := fun x ↦ x.2.2.1
        linear :=
          { toFun := fun x ↦ x.2.2.1
            map_add' := fun x y ↦ rfl
            map_smul' := fun c x ↦ rfl }
        map_vadd' := fun p v ↦ rfl }
    let g : τ → ((ι → ℝ) × ℝ × ℝ × ℝ) → ℝ :=
      fun j x ↦ R (dotProduct (ε j) x.1 - x.2.1) - x.2.2.2
    have hg_conv : ∀ j : τ, ConvexOn ℝ Set.univ (g j) := fun j ↦ by
      refine ⟨convex_univ, fun x₁ _ x₂ _ c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩
      simp only [g, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hid : dotProduct (ε j) (c₁ • x₁.1 + c₂ • x₂.1) - (c₁ * x₁.2.1 + c₂ * x₂.2.1) =
          c₁ * (dotProduct (ε j) x₁.1 - x₁.2.1) + c₂ * (dotProduct (ε j) x₂.1 - x₂.2.1) := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hid]
      have hR_le : R (c₁ * (dotProduct (ε j) x₁.1 - x₁.2.1) +
          c₂ * (dotProduct (ε j) x₂.1 - x₂.2.1)) ≤
          c₁ * R (dotProduct (ε j) x₁.1 - x₁.2.1) +
            c₂ * R (dotProduct (ε j) x₂.1 - x₂.2.1) := by
        simpa [smul_eq_mul] using hR.2 (Set.mem_univ _) (Set.mem_univ _) hc₁ hc₂ hcomb
      linarith
    let G : τ → ((ι → ℝ) × ℝ × ℝ × ℝ) → EReal :=
      fun j x ↦ Optimization.posPerspConjugate φ (lamMap x) (g j x)
    have hG_ne_bot : ∀ j x, G j x ≠ ⊥ := fun j x ↦
      Optimization.posPerspConjugate_ne_bot hdom (lamMap x) (g j x)
    have hterm_ne_bot : ∀ x, ∀ j ∈ Finset.univ, (uniformDist τ j : EReal) * G j x ≠ ⊥ :=
      fun x j _ ↦ (EReal.mul_ne_bot _ _).2
        ⟨.inl (EReal.coe_ne_bot _), .inr (hG_ne_bot j x),
          .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.mpr (hq_pos j).le)⟩
    have hfinite_of_le : ∀ (x : (ι → ℝ) × ℝ × ℝ × ℝ) (t : ℝ),
        drDualRisk φ R ε δ x.1 x.2.1 x.2.2.1 x.2.2.2 ≤ (t : EReal) →
        ∀ j : τ, G j x ≠ ⊤ := by
      intro x t hle j htop
      have hmul_top : (uniformDist τ j : EReal) * G j x = ⊤ := by
        rw [htop]
        exact EReal.coe_mul_top_of_pos (hq_pos j)
      have hsum_top := finset_sum_eq_top_of_mem Finset.univ (hterm_ne_bot x)
        (Finset.mem_univ j) hmul_top
      rw [drDualRisk_apply] at hle
      change ((x.2.2.2 + δ * x.2.2.1 : ℝ) : EReal) + ∑ k, (uniformDist τ k : EReal) * G k x ≤
        (t : EReal) at hle
      rw [hsum_top, EReal.coe_add_top] at hle
      exact EReal.coe_ne_top t (top_le_iff.mp hle)
    have hp₁_ne_top : ∀ j : τ, G j p₁.1 ≠ ⊤ := hfinite_of_le p₁.1 p₁.2 hp₁
    have hp₂_ne_top : ∀ j : τ, G j p₂.1 ≠ ⊤ := hfinite_of_le p₂.1 p₂.2 hp₂
    have hG_combo : ∀ j : τ,
        G j (a • p₁.1 + b • p₂.1) ≤
          ((a * (G j p₁.1).toReal + b * (G j p₂.1).toReal : ℝ) : EReal) := fun j ↦ by
      have hconv := Optimization.convex_epigraph_posPerspConjugate_comp φ lamMap (hg_conv j)
      have hm₁ : (p₁.1, (G j p₁.1).toReal) ∈
          {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
            Optimization.posPerspConjugate φ (lamMap p.1) (g j p.1) ≤ (p.2 : EReal)} := by
        simp only [Set.mem_ofPred_eq, EReal.coe_toReal (hp₁_ne_top j) (hG_ne_bot j p₁.1)]
        exact le_rfl
      have hm₂ : (p₂.1, (G j p₂.1).toReal) ∈
          {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
            Optimization.posPerspConjugate φ (lamMap p.1) (g j p.1) ≤ (p.2 : EReal)} := by
        simp only [Set.mem_ofPred_eq, EReal.coe_toReal (hp₂_ne_top j) (hG_ne_bot j p₂.1)]
        exact le_rfl
      simpa [G, smul_eq_mul] using hconv hm₁ hm₂ ha hb hab
    have hsum_le :
        (∑ j : τ, (uniformDist τ j : EReal) * G j (a • p₁.1 + b • p₂.1)) ≤
          ((∑ j : τ, uniformDist τ j *
            (a * (G j p₁.1).toReal + b * (G j p₂.1).toReal) : ℝ) : EReal) := by
      rw [coe_finset_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (hG_combo j) (EReal.coe_nonneg.mpr (hq_pos j).le)
    have hp₁_real :
        p₁.1.2.2.2 + δ * p₁.1.2.2.1 + ∑ j : τ, uniformDist τ j * (G j p₁.1).toReal ≤ p₁.2 := by
      rw [drDualRisk_apply] at hp₁
      change ((p₁.1.2.2.2 + δ * p₁.1.2.2.1 : ℝ) : EReal) +
          ∑ j : τ, (uniformDist τ j : EReal) * G j p₁.1 ≤ (p₁.2 : EReal) at hp₁
      have hsum1 : (∑ j : τ, (uniformDist τ j : EReal) * G j p₁.1) =
          ((∑ j : τ, uniformDist τ j * (G j p₁.1).toReal : ℝ) : EReal) := by
        rw [coe_finset_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EReal.coe_mul, EReal.coe_toReal (hp₁_ne_top j) (hG_ne_bot j p₁.1)]
      rw [hsum1, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁
      exact hp₁
    have hp₂_real :
        p₂.1.2.2.2 + δ * p₂.1.2.2.1 + ∑ j : τ, uniformDist τ j * (G j p₂.1).toReal ≤ p₂.2 := by
      rw [drDualRisk_apply] at hp₂
      change ((p₂.1.2.2.2 + δ * p₂.1.2.2.1 : ℝ) : EReal) +
          ∑ j : τ, (uniformDist τ j : EReal) * G j p₂.1 ≤ (p₂.2 : EReal) at hp₂
      have hsum2 : (∑ j : τ, (uniformDist τ j : EReal) * G j p₂.1) =
          ((∑ j : τ, uniformDist τ j * (G j p₂.1).toReal : ℝ) : EReal) := by
        rw [coe_finset_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EReal.coe_mul, EReal.coe_toReal (hp₂_ne_top j) (hG_ne_bot j p₂.1)]
      rw [hsum2, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₂
      exact hp₂
    rw [drDualRisk_apply]
    change (((a * p₁.1.2.2.2 + b * p₂.1.2.2.2) +
        δ * (a * p₁.1.2.2.1 + b * p₂.1.2.2.1) : ℝ) : EReal) +
        ∑ j : τ, (uniformDist τ j : EReal) * G j (a • p₁.1 + b • p₂.1) ≤
      ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
    refine (add_le_add le_rfl hsum_le).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsum_split :
        (∑ j : τ, uniformDist τ j * (a * (G j p₁.1).toReal + b * (G j p₂.1).toReal)) =
          a * (∑ j : τ, uniformDist τ j * (G j p₁.1).toReal) +
            b * (∑ j : τ, uniformDist τ j * (G j p₂.1).toReal) := by
      have hterm : ∀ j : τ,
          uniformDist τ j * (a * (G j p₁.1).toReal + b * (G j p₂.1).toReal) =
            a * (uniformDist τ j * (G j p₁.1).toReal) +
              b * (uniformDist τ j * (G j p₂.1).toReal) := fun j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_split]
    nlinarith

/-- **Joint epigraph convexity of `drDualRisk` (Appendix C)**: when `R` is convex on `Set.univ`
and the effective domain of `φ` on `[0, ∞)` is nonempty, the epigraph
`{p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |`
`  p.1.2.2.1 ≥ 0 ∧ drDualRisk φ R ε δ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)}`
is convex. -/
theorem convex_epigraph_drDualRisk {τ ι : Type*} [Fintype τ] [Fintype ι]
    {φ : ℝ → EReal} (hdom : ∃ s, 0 ≤ s ∧ φ s ≠ ⊤)
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (ε : τ → ι → ℝ) (δ : ℝ) :
    Convex ℝ
      {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
        p.1.2.2.1 ≥ 0 ∧
          drDualRisk φ R ε δ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)} := by
  have hlam : Convex ℝ {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ | (0 : ℝ) ≤ p.1.2.2.1} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    change (0 : ℝ) ≤ p₁.1.2.2.1 at hp₁
    change (0 : ℝ) ≤ p₂.1.2.2.1 at hp₂
    change (0 : ℝ) ≤ a * p₁.1.2.2.1 + b * p₂.1.2.2.1
    nlinarith
  exact hlam.inter (convex_epigraph_drDualRisk_unconstrained hdom hR ε δ)

private lemma convex_portfolioSimplex_preimage {ι : Type*} [Fintype ι] :
    Convex ℝ {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ | p.1.1 ∈ portfolioSimplex ι} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hp₁.nonneg j)) (mul_nonneg hb (hp₂.nonneg j)), ?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hp₁.sum_eq_one, hp₂.sum_eq_one]
  linarith

/-- Joint epigraph convexity of `drDualRisk` restricted to the portfolio simplex
`p.1.1 ∈ portfolioSimplex ι` and `p.1.2.2.1 ≥ 0`. -/
theorem convex_epigraph_drDualRisk_on_simplex {τ ι : Type*} [Fintype τ] [Fintype ι]
    {φ : ℝ → EReal} (hdom : ∃ s, 0 ≤ s ∧ φ s ≠ ⊤)
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (ε : τ → ι → ℝ) (δ : ℝ) :
    Convex ℝ
      {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
        p.1.1 ∈ portfolioSimplex ι ∧ p.1.2.2.1 ≥ 0 ∧
          drDualRisk φ R ε δ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)} := by
  have heq :
      {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
        p.1.1 ∈ portfolioSimplex ι ∧ p.1.2.2.1 ≥ 0 ∧
          drDualRisk φ R ε δ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)} =
      {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ | p.1.1 ∈ portfolioSimplex ι} ∩
        {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
          p.1.2.2.1 ≥ 0 ∧
            drDualRisk φ R ε δ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)} := by
    ext p
    simp [and_assoc]
  rw [heq]
  exact convex_portfolioSimplex_preimage.inter (convex_epigraph_drDualRisk hdom hR ε δ)

/-- **Joint epigraph convexity of `drDualObj` (Appendix C)**: adding the linear return term
`-γ * (yhat ⬝ᵥ z)` preserves joint epigraph convexity in `(z, c, λ, ξ)`. -/
theorem convex_epigraph_drDualObj {τ ι : Type*} [Fintype τ] [Fintype ι]
    {φ : ℝ → EReal} (hdom : ∃ s, 0 ≤ s ∧ φ s ≠ ⊤)
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (ε : τ → ι → ℝ) (δ γ : ℝ) (yhat : ι → ℝ) :
    Convex ℝ
      {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
        p.1.2.2.1 ≥ 0 ∧
          drDualObj φ R ε δ γ yhat p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)} := by
  have hconv := convex_epigraph_drDualRisk hdom hR ε δ
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hp₁' :
      (p₁.1, p₁.2 + γ * dotProduct yhat p₁.1.1) ∈
        {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
          p.1.2.2.1 ≥ 0 ∧
            drDualRisk φ R ε δ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)} := by
    rw [Set.mem_ofPred_eq, drDualObj_def, ereal_sub_coe_le_coe_iff] at hp₁
    exact hp₁
  have hp₂' :
      (p₂.1, p₂.2 + γ * dotProduct yhat p₂.1.1) ∈
        {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
          p.1.2.2.1 ≥ 0 ∧
            drDualRisk φ R ε δ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)} := by
    rw [Set.mem_ofPred_eq, drDualObj_def, ereal_sub_coe_le_coe_iff] at hp₂
    exact hp₂
  have hcomb := hconv hp₁' hp₂' ha hb hab
  have hfst : (a • (p₁.1, p₁.2 + γ * dotProduct yhat p₁.1.1) +
      b • (p₂.1, p₂.2 + γ * dotProduct yhat p₂.1.1)).1 =
      (a • p₁ + b • p₂).1 := rfl
  have hsnd : (a • (p₁.1, p₁.2 + γ * dotProduct yhat p₁.1.1) +
      b • (p₂.1, p₂.2 + γ * dotProduct yhat p₂.1.1)).2 =
      (a • p₁ + b • p₂).2 + γ * dotProduct yhat (a • p₁ + b • p₂).1.1 := by
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    ring
  change (a • p₁ + b • p₂).1.2.2.1 ≥ 0 ∧
    drDualObj φ R ε δ γ yhat (a • p₁ + b • p₂).1.1 (a • p₁ + b • p₂).1.2.1
      (a • p₁ + b • p₂).1.2.2.1 (a • p₁ + b • p₂).1.2.2.2 ≤ ((a • p₁ + b • p₂).2 : EReal)
  rw [drDualObj_def, ereal_sub_coe_le_coe_iff]
  rw [Set.mem_ofPred_eq, hfst, hsnd] at hcomb
  exact hcomb

/-- Joint epigraph convexity of `drDualObj` restricted to `p.1.1 ∈ portfolioSimplex ι` and
`p.1.2.2.1 ≥ 0`. -/
theorem convex_epigraph_drDualObj_on_simplex {τ ι : Type*} [Fintype τ] [Fintype ι]
    {φ : ℝ → EReal} (hdom : ∃ s, 0 ≤ s ∧ φ s ≠ ⊤)
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (ε : τ → ι → ℝ) (δ γ : ℝ) (yhat : ι → ℝ) :
    Convex ℝ
      {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
        p.1.1 ∈ portfolioSimplex ι ∧ p.1.2.2.1 ≥ 0 ∧
          drDualObj φ R ε δ γ yhat p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)} := by
  have heq :
      {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
        p.1.1 ∈ portfolioSimplex ι ∧ p.1.2.2.1 ≥ 0 ∧
          drDualObj φ R ε δ γ yhat p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)} =
      {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ | p.1.1 ∈ portfolioSimplex ι} ∩
        {p : ((ι → ℝ) × ℝ × ℝ × ℝ) × ℝ |
          p.1.2.2.1 ≥ 0 ∧
            drDualObj φ R ε δ γ yhat p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ≤ (p.2 : EReal)} := by
    ext p
    simp [and_assoc]
  rw [heq]
  exact convex_portfolioSimplex_preimage.inter (convex_epigraph_drDualObj hdom hR ε δ γ yhat)

end JointConvexity

/-! ### 4. Equivalence of the DR minimax and dualized minimization problems -/

section MinimaxDualEquivalence

/-- **Dual representation of `drWorstCaseRisk` (`0 < δ`, Appendix C)**:
`drWorstCaseRisk φ R ε δ z = ⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, drDualRisk φ R ε δ z c lam xi`. -/
theorem drWorstCaseRisk_eq_iInf_drDualRisk_of_pos {τ ι : Type*} [Fintype τ] [Nonempty τ]
    [Fintype ι] {φ : ℝ → EReal} (hφ1 : φ 1 = 0) (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (Optimization.posExtend φ))
    (hw₁ : ∃ w₁, 0 ≤ w₁ ∧ w₁ < 1 ∧ φ w₁ ≠ ⊤)
    (hw₂ : ∃ w₂, 1 < w₂ ∧ φ w₂ ≠ ⊤)
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (hR_nn : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ι → ℝ) :
    drWorstCaseRisk φ R ε δ z =
      ⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, drDualRisk φ R ε δ z c lam xi := by
  have hφ_bot : ∀ w, 0 ≤ w → φ w ≠ ⊥ := fun w hw ↦
    ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hφ_nn w hw))
  rw [drWorstCaseRisk_eq_iInf_iSup hφ1 hφ_bot hφ_conv hφ_lsc hR hR_nn ε hδ.le]
  refine iInf_congr fun c ↦ ?_
  exact drDualRisk_strong_duality_of_pos hφ1 hφ_nn hφ_conv hφ_lsc hw₁ hw₂ R ε hδ z c

/-- Pointwise equality between the DR minimax objective and the infimum of the dualized DR
objective for every portfolio `z` when `0 < δ`. -/
theorem drMinimaxObj_eq_iInf_drDualObj_of_pos {τ ι : Type*} [Fintype τ] [Nonempty τ]
    [Fintype ι] {φ : ℝ → EReal} (hφ1 : φ 1 = 0) (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (Optimization.posExtend φ))
    (hw₁ : ∃ w₁, 0 ≤ w₁ ∧ w₁ < 1 ∧ φ w₁ ≠ ⊤)
    (hw₂ : ∃ w₂, 1 < w₂ ∧ φ w₂ ≠ ⊤)
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (hR_nn : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) (yhat z : ι → ℝ) :
    drMinimaxObj φ R ε δ γ yhat z =
      ⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, drDualObj φ R ε δ γ yhat z c lam xi := by
  rw [drMinimaxObj_def,
    drWorstCaseRisk_eq_iInf_drDualRisk_of_pos hφ1 hφ_nn hφ_conv hφ_lsc hw₁ hw₂ hR hR_nn ε hδ z]
  simp only [drDualObj_def, iInf_sub_coe]

/-- **Equivalence of eq. (3) and eq. (4) (`0 < δ`, Section 2.2.2 & Appendix C)**:
minimizing `drMinimaxObj` over `z ∈ portfolioSimplex ι` equals jointly minimizing
`drDualObj` over `z ∈ portfolioSimplex ι`, `c : ℝ`, `lam ≥ 0`, and `xi : ℝ`. -/
theorem drMinimax_eq_drDual_of_pos {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    {φ : ℝ → EReal} (hφ1 : φ 1 = 0) (hφ_nn : ∀ w, 0 ≤ w → 0 ≤ φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (Optimization.posExtend φ))
    (hw₁ : ∃ w₁, 0 ≤ w₁ ∧ w₁ < 1 ∧ φ w₁ ≠ ⊤)
    (hw₂ : ∃ w₂, 1 < w₂ ∧ φ w₂ ≠ ⊤)
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (hR_nn : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) (yhat : ι → ℝ) :
    (⨅ z ∈ portfolioSimplex ι, drMinimaxObj φ R ε δ γ yhat z) =
      ⨅ z ∈ portfolioSimplex ι, ⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ,
        drDualObj φ R ε δ γ yhat z c lam xi := by
  refine iInf_congr fun z ↦ iInf_congr fun _ ↦ ?_
  exact drMinimaxObj_eq_iInf_drDualObj_of_pos
    hφ1 hφ_nn hφ_conv hφ_lsc hw₁ hw₂ hR hR_nn ε hδ γ yhat z

/-- Dual representation of `drWorstCaseRisk` at zero radius (`δ = 0`). -/
theorem drWorstCaseRisk_eq_iInf_drDualRisk_of_zero {τ ι : Type*} [Fintype τ] [Nonempty τ]
    [Fintype ι] {φ : ℝ → EReal} (hφ1 : φ 1 = 0)
    (hφ_strict : ∀ w, 0 ≤ w → w ≠ 1 → 0 < φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (Optimization.posExtend φ))
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (hR_nn : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) (z : ι → ℝ) :
    drWorstCaseRisk φ R ε 0 z =
      ⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, drDualRisk φ R ε 0 z c lam xi := by
  have hφ_bot : ∀ w, 0 ≤ w → φ w ≠ ⊥ := fun w hw ↦ by
    rcases eq_or_ne w 1 with rfl | hw1
    · simp [hφ1]
    · exact ne_bot_of_gt ((EReal.bot_lt_coe 0).trans (hφ_strict w hw hw1))
  rw [drWorstCaseRisk_eq_iInf_iSup hφ1 hφ_bot hφ_conv hφ_lsc hR hR_nn ε le_rfl]
  refine iInf_congr fun c ↦ ?_
  exact drDualRisk_strong_duality_of_zero hφ1 hφ_strict hφ_conv hφ_lsc R ε z c

/-- Pointwise equality between the DR minimax objective and the dual infimum at zero radius
(`δ = 0`). -/
theorem drMinimaxObj_eq_iInf_drDualObj_of_zero {τ ι : Type*} [Fintype τ] [Nonempty τ]
    [Fintype ι] {φ : ℝ → EReal} (hφ1 : φ 1 = 0)
    (hφ_strict : ∀ w, 0 ≤ w → w ≠ 1 → 0 < φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (Optimization.posExtend φ))
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (hR_nn : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) (γ : ℝ) (yhat z : ι → ℝ) :
    drMinimaxObj φ R ε 0 γ yhat z =
      ⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, drDualObj φ R ε 0 γ yhat z c lam xi := by
  rw [drMinimaxObj_def,
    drWorstCaseRisk_eq_iInf_drDualRisk_of_zero hφ1 hφ_strict hφ_conv hφ_lsc hR hR_nn ε z]
  simp only [drDualObj_def, iInf_sub_coe]

/-- **Equivalence of eq. (3) and eq. (4) at zero radius (`δ = 0`)**:
note that at `δ = 0`, the dual value is an infimum rather than necessarily attained, with
`drDualRisk` using the recession perspective conjugate at `lam = 0`. -/
theorem drMinimax_eq_drDual_of_zero {τ ι : Type*} [Fintype τ] [Nonempty τ] [Fintype ι]
    {φ : ℝ → EReal} (hφ1 : φ 1 = 0)
    (hφ_strict : ∀ w, 0 ≤ w → w ≠ 1 → 0 < φ w)
    (hφ_conv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous (Optimization.posExtend φ))
    {R : ℝ → ℝ} (hR : ConvexOn ℝ Set.univ R) (hR_nn : ∀ x, 0 ≤ R x)
    (ε : τ → ι → ℝ) (γ : ℝ) (yhat : ι → ℝ) :
    (⨅ z ∈ portfolioSimplex ι, drMinimaxObj φ R ε 0 γ yhat z) =
      ⨅ z ∈ portfolioSimplex ι, ⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ,
        drDualObj φ R ε 0 γ yhat z c lam xi := by
  refine iInf_congr fun z ↦ iInf_congr fun _ ↦ ?_
  exact drMinimaxObj_eq_iInf_drDualObj_of_zero hφ1 hφ_strict hφ_conv hφ_lsc hR hR_nn ε γ yhat z

/-- **Non-vacuity and exact value witness for the DR dual layer**: on `τ = Fin 2`, `ι = Fin 2`,
with `φ = Optimization.hellingerPhi`, `R = fun x ↦ x ^ 2`, `δ = 2 / 5`, `γ = 1 / 2`,
`yhat = ![1, 2]`, and `ε = ![![0, 1], ![1, 0]]`, all hypotheses of `drMinimax_eq_drDual_of_pos`
hold simultaneously; at `z = ![1 / 2, 1 / 2] ∈ portfolioSimplex (Fin 2)`, both the minimax
objective and the dual infimum equal `-3 / 4`; and over `portfolioSimplex (Fin 2)`, both the
minimax infimum and dual infimum equal `-13 / 16` (attained at `zStar = ![1 / 4, 3 / 4]`). -/
theorem drDualLayer_nonvacuity_witness :
    let φ : ℝ → EReal := Optimization.hellingerPhi
    let R : ℝ → ℝ := fun x ↦ x ^ 2
    let δ : ℝ := 2 / 5
    let γ : ℝ := 1 / 2
    let yhat : Fin 2 → ℝ := ![1, 2]
    let ε : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
    let z : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    z ∈ portfolioSimplex (Fin 2) ∧
      drMinimaxObj φ R ε δ γ yhat z = ((-3 / 4 : ℝ) : EReal) ∧
      (⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, drDualObj φ R ε δ γ yhat z c lam xi) =
        ((-3 / 4 : ℝ) : EReal) ∧
      (⨅ z' ∈ portfolioSimplex (Fin 2), drMinimaxObj φ R ε δ γ yhat z') =
        ((-13 / 16 : ℝ) : EReal) ∧
      (⨅ z' ∈ portfolioSimplex (Fin 2), ⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ,
        drDualObj φ R ε δ γ yhat z' c lam xi) = ((-13 / 16 : ℝ) : EReal) := by
  intro φ R δ γ yhat ε z
  have hR_conv : ConvexOn ℝ Set.univ R := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    dsimp [R]
    nlinarith
  have hR_nn : ∀ x : ℝ, 0 ≤ R x := fun x ↦ sq_nonneg x
  have hw₁ : ∃ w₁, 0 ≤ w₁ ∧ w₁ < 1 ∧ φ w₁ ≠ ⊤ := by
    refine ⟨0, le_rfl, zero_lt_one, ?_⟩
    dsimp only [φ]
    rw [Optimization.hellingerPhi_of_nonneg le_rfl]
    exact EReal.coe_ne_top _
  have hw₂ : ∃ w₂, 1 < w₂ ∧ φ w₂ ≠ ⊤ := by
    refine ⟨2, one_lt_two, ?_⟩
    dsimp only [φ]
    rw [Optimization.hellingerPhi_of_nonneg (by norm_num)]
    exact EReal.coe_ne_top _
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hz_mem : z ∈ portfolioSimplex (Fin 2) := by
    refine ⟨fun j ↦ ?_, by simp [z, Fin.sum_univ_two]; norm_num⟩
    fin_cases j <;> norm_num [z]
  have hdot_z : ∀ j : Fin 2, dotProduct (ε j) z = 1 / 2 := fun j ↦ by
    fin_cases j <;> simp [ε, z, dotProduct, Fin.sum_univ_two]
  have hrisk_z : drWorstCaseRisk φ R ε δ z = 0 := by
    rw [drWorstCaseRisk_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun p hp ↦ ?_
      change ((deviationRisk R ε z p : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff, deviationRisk_def]
      refine ciInf_le_of_le ⟨0, by
        rintro _ ⟨c, rfl⟩
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.1.nonneg j) (hR_nn _)⟩ (1 / 2) ?_
      simp [weightedDeviationObj_apply, hdot_z, R]
    · refine le_iSup₂_of_le (uniformDist (Fin 2))
        (Optimization.mem_phiDivAmbiguityBall_self Optimization.hellingerPhi_one
          isProbDist_uniformDist hδ_pos.le) ?_
      rw [EReal.coe_nonneg, deviationRisk_def]
      refine le_ciInf fun c ↦ ?_
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (isProbDist_uniformDist.nonneg j) (hR_nn _)
  have hminimax_z : drMinimaxObj φ R ε δ γ yhat z = ((-3 / 4 : ℝ) : EReal) := by
    rw [drMinimaxObj_def, hrisk_z]
    have hyz : γ * dotProduct yhat z = 3 / 4 := by
      simp [γ, yhat, z, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hyz]
    norm_num
  have hdual_z :
      (⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, drDualObj φ R ε δ γ yhat z c lam xi) =
        ((-3 / 4 : ℝ) : EReal) := by
    have heq := drMinimaxObj_eq_iInf_drDualObj_of_pos
      Optimization.hellingerPhi_one Optimization.hellingerPhi_nonneg
      Optimization.convex_epigraph_hellingerPhi
      Optimization.lowerSemicontinuous_posExtend_hellingerPhi
      hw₁ hw₂ hR_conv hR_nn ε hδ_pos γ yhat z
    exact heq.symm.trans hminimax_z
  let zStar : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hzStar_mem : zStar ∈ portfolioSimplex (Fin 2) := by
    refine ⟨fun j ↦ ?_, by simp [zStar, Fin.sum_univ_two]; norm_num⟩
    fin_cases j <;> norm_num [zStar]
  have hrisk_zStar : drWorstCaseRisk φ R ε δ zStar ≤ ((1 / 16 : ℝ) : EReal) := by
    rw [drWorstCaseRisk_def]
    refine iSup₂_le fun p hp ↦ ?_
    rw [EReal.coe_le_coe_iff, deviationRisk_def]
    have hbdd : BddBelow (Set.range fun c : ℝ ↦ weightedDeviationObj R ε c zStar p) :=
      ⟨0, by
        rintro _ ⟨c, rfl⟩
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.1.nonneg j) (hR_nn _)⟩
    let cStar : ℝ := p 0 * (3 / 4) + p 1 * (1 / 4)
    refine (ciInf_le hbdd cStar).trans ?_
    rw [weightedDeviationObj_apply, Fin.sum_univ_two]
    have hd0 : dotProduct (ε 0) zStar = 3 / 4 := by
      simp [ε, zStar, dotProduct, Fin.sum_univ_two]
    have hd1 : dotProduct (ε 1) zStar = 1 / 4 := by
      simp [ε, zStar, dotProduct, Fin.sum_univ_two]
    rw [hd0, hd1]
    have hp_sum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.1.sum_eq_one
    have hp01 : p 0 * p 1 ≤ 1 / 4 := by nlinarith [sq_nonneg (p 0 - p 1)]
    have hid : p 0 * R (3 / 4 - cStar) + p 1 * R (1 / 4 - cStar) = p 0 * p 1 * (1 / 4) := by
      have hp1_eq : p 1 = 1 - p 0 := by linarith
      dsimp [cStar, R]
      rw [hp1_eq]
      ring
    rw [hid]
    linarith
  have hminimax_zStar : drMinimaxObj φ R ε δ γ yhat zStar ≤ ((-13 / 16 : ℝ) : EReal) := by
    rw [drMinimaxObj_def]
    have hyzStar : γ * dotProduct yhat zStar = 7 / 8 := by
      simp [γ, yhat, zStar, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hyzStar]
    refine (EReal.sub_le_sub hrisk_zStar le_rfl).trans ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    norm_num
  have hminimax_le :
      (⨅ z' ∈ portfolioSimplex (Fin 2), drMinimaxObj φ R ε δ γ yhat z') ≤
        ((-13 / 16 : ℝ) : EReal) :=
    iInf₂_le_of_le zStar hzStar_mem hminimax_zStar
  have hminimax_ge :
      ((-13 / 16 : ℝ) : EReal) ≤
        ⨅ z' ∈ portfolioSimplex (Fin 2), drMinimaxObj φ R ε δ γ yhat z' := by
    refine le_iInf₂ fun z' hz' ↦ ?_
    have hq_mem : uniformDist (Fin 2) ∈ ambiguitySet φ δ :=
      Optimization.mem_phiDivAmbiguityBall_self Optimization.hellingerPhi_one
        isProbDist_uniformDist hδ_pos.le
    have hrisk_ge : ((deviationRisk R ε z' (uniformDist (Fin 2)) : ℝ) : EReal) ≤
        drWorstCaseRisk φ R ε δ z' :=
      le_iSup₂_of_le (uniformDist (Fin 2)) hq_mem le_rfl
    have hdev_ge : -13 / 16 + γ * dotProduct yhat z' ≤
        deviationRisk R ε z' (uniformDist (Fin 2)) := by
      rw [deviationRisk_def]
      refine le_ciInf fun c ↦ ?_
      rw [weightedDeviationObj_apply, Fin.sum_univ_two]
      have hz'_sum : z' 0 + z' 1 = 1 := by simpa [Fin.sum_univ_two] using hz'.sum_eq_one
      have hq0 : uniformDist (Fin 2) 0 = 1 / 2 := by simp [uniformDist_apply]
      have hq1 : uniformDist (Fin 2) 1 = 1 / 2 := by simp [uniformDist_apply]
      have hd0 : dotProduct (ε 0) z' = z' 1 := by simp [ε, dotProduct, Fin.sum_univ_two]
      have hd1 : dotProduct (ε 1) z' = z' 0 := by simp [ε, dotProduct, Fin.sum_univ_two]
      have hyz' : dotProduct yhat z' = z' 0 + 2 * z' 1 := by
        simp [yhat, dotProduct, Fin.sum_univ_two]
      rw [hq0, hq1, hd0, hd1, hyz']
      dsimp [R, γ]
      have hz'1_eq : z' 1 = 1 - z' 0 := by linarith
      rw [hz'1_eq]
      nlinarith [sq_nonneg (c - 1 / 2), sq_nonneg (z' 0 - 1 / 4)]
    have hdev_ereal : ((-13 / 16 + γ * dotProduct yhat z' : ℝ) : EReal) ≤
        drWorstCaseRisk φ R ε δ z' :=
      (EReal.coe_le_coe_iff.mpr hdev_ge).trans hrisk_ge
    rw [drMinimaxObj_def]
    refine le_trans ?_ (EReal.sub_le_sub hdev_ereal le_rfl)
    rw [← EReal.coe_sub]
    ring_nf
    exact le_rfl
  have hminimax_inf :
      (⨅ z' ∈ portfolioSimplex (Fin 2), drMinimaxObj φ R ε δ γ yhat z') =
        ((-13 / 16 : ℝ) : EReal) :=
    le_antisymm hminimax_le hminimax_ge
  have hdual_inf :
      (⨅ z' ∈ portfolioSimplex (Fin 2), ⨅ c : ℝ, ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ,
        drDualObj φ R ε δ γ yhat z' c lam xi) = ((-13 / 16 : ℝ) : EReal) := by
    have heq := drMinimax_eq_drDual_of_pos
      Optimization.hellingerPhi_one Optimization.hellingerPhi_nonneg
      Optimization.convex_epigraph_hellingerPhi
      Optimization.lowerSemicontinuous_posExtend_hellingerPhi
      hw₁ hw₂ hR_conv hR_nn ε hδ_pos γ yhat
    exact heq.symm.trans hminimax_inf
  exact ⟨hz_mem, hminimax_z, hdual_z, hminimax_inf, hdual_inf⟩

/-- **Zero-radius (`δ = 0`) dual non-attainment witness (`MyBib.tex:707-713, 1884-1892`)**:
for `φ = Optimization.hellingerPhi`, `R = fun x ↦ x ^ 2` (satisfying all Proposition 2.1
hypotheses), `ε = ![![0], ![1]]`, `z = ![1] ∈ portfolioSimplex (Fin 1)`, `c = 0`, and `δ = 0`,
both the inner worst-case objective and the dual infimum equal `1 / 2`, yet `drDualRisk` is
strictly greater than `1 / 2` for every `lam ≥ 0` and `xi : ℝ` (so the dual `min` is not
attained). -/
theorem drDualRisk_zero_radius_nonattainment_witness :
    let φ : ℝ → EReal := Optimization.hellingerPhi
    let R : ℝ → ℝ := fun x ↦ x ^ 2
    let ε : Fin 2 → Fin 1 → ℝ := ![![0], ![1]]
    let z : Fin 1 → ℝ := ![1]
    z ∈ portfolioSimplex (Fin 1) ∧
      (⨆ p ∈ ambiguitySet φ 0, ((weightedDeviationObj R ε 0 z p : ℝ) : EReal)) =
        ((1 / 2 : ℝ) : EReal) ∧
      (⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, drDualRisk φ R ε 0 z 0 lam xi) =
        ((1 / 2 : ℝ) : EReal) ∧
      ∀ lam : ℝ, 0 ≤ lam → ∀ xi : ℝ,
        ((1 / 2 : ℝ) : EReal) < drDualRisk φ R ε 0 z 0 lam xi := by
  intro φ R ε z
  have hz_mem : z ∈ portfolioSimplex (Fin 1) := by
    refine ⟨fun i ↦ ?_, by simp [z]⟩
    fin_cases i
    norm_num [z]
  have hq : uniformDist (Fin 2) = ![1 / 2, 1 / 2] := by
    ext j
    fin_cases j <;> norm_num [uniformDist_apply]
  have hu : (fun j : Fin 2 ↦ R (dotProduct (ε j) z - 0)) = ![0, 1] := by
    ext j
    fin_cases j <;> simp [R, ε, z, dotProduct]
  have hsum_eq : ∀ p : Fin 2 → ℝ,
      weightedDeviationObj R ε 0 z p = ∑ j : Fin 2, p j * (![0, 1] : Fin 2 → ℝ) j := fun p ↦ by
    rw [weightedDeviationObj_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hu]
  have hball_eq : ambiguitySet φ 0 =
      Optimization.phiDivAmbiguityBall Optimization.hellingerPhi ![1 / 2, 1 / 2] 0 := by
    rw [← hq]
  have hdual_eq : ∀ lam xi : ℝ,
      drDualRisk φ R ε 0 z 0 lam xi =
        Optimization.phiDivDualObj Optimization.hellingerPhi ![1 / 2, 1 / 2] 0 ![0, 1] lam xi :=
    fun lam xi ↦ by rw [drDualRisk_def, hq, hu]
  obtain ⟨h1, h2, h3⟩ := Optimization.hellinger_zero_radius_nonattainment_witness
  refine ⟨hz_mem, ?_, ?_, ?_⟩
  · simp_rw [hsum_eq, hball_eq]
    exact h1
  · simp_rw [hdual_eq]
    exact h2
  · intro lam hlam xi
    rw [hdual_eq]
    exact h3 lam hlam xi

end MinimaxDualEquivalence

end Papers.arxiv_2206_05134

end
