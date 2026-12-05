module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards,
   "Hoffmann-J{\o}rgensen Inequalities for Random Walks on the Cone of Positive Definite
   Matrices", arXiv:2206.10138, https://arxiv.org/abs/2206.10138. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10138.WishartBounds
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Appendix A: Martingale Properties of `S_n`, Submartingale Properties of `M_n` and `U_n`

This module formalizes Appendix A (`\label{appendix}`, lines 959–1038) of Bagyan and Richards
(`arXiv:2206.10138`) together with self-contained counterexamples for the formalization
notes documented in `Papers/arxiv_2206_10138/README.md`:

* The norm-to-trace domination `‖A‖ ≤ tr(A)` for positive definite matrices (`norm_posDef_le_trace`,
  line 982) and integrability of `S_n` (`integrable_partialConeProd`, line 986).
* **Proposition A.1** (`\label{martingale_Sn}`, lines 964–1025):
  - `{S_n}` is a martingale with respect to the natural filtration of `{X_k}`
    (`martingale_partialConeProd`, lines 988–994);
  - `{M_n}` and `{U_n}` are submartingales with respect to the natural filtration of `{X_k}`
    under the repaired finite-first-distance condition `E[d_R(I_m, X_0)] < ∞`
    (`submartingale_maxStepDist` and `submartingale_maxWalkDist`, lines 996–1025).
* **Kolmogorov = Markov equivalence** for nonnegative increasing submartingales (lines 1029–1038,
  `kolmogorov_eq_markov_nonneg`).
* **Formalization note counterexamples**:
  - `erratum_prop2_3_right_translation_counterexample` and
    `erratum_prop2_3_right_translation_stochastic_counterexample`: explicit `2 × 2` positive
    definite matrices `A, B, X` with `d_R(A ∘ X, B ∘ X) ≠ d_R(A, B)` and a Haar-orbit family of
    mutually independent orthogonally invariant random matrices in `𝒫_2` disproving the second
    distributional identity in Proposition 2.3 (`\label{prop:invariancemetrics}`, line 277).
  - `erratum_propA1_unbounded_log_moment_counterexample`: an orthogonally invariant `1 × 1`
    positive definite random variable `X_0` with `E[X_0] = I_1` and `E[d_R(I_1, X_0)] = +∞`
    (disproving the unstated `E[M_n] < ∞` and `E[U_n] < ∞` deductions in Proposition A.1,
    lines 1004 and 1018).

## Source correspondence

* `main.tex`, Appendix A, lines 959–1038, plus Section 2
  lines 273–314.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2206_10138

variable {m : ℕ}

private def posDefPi (A : TauCeti.PosDefMatrix m) : Fin m → Fin m → ℝ :=
  Matrix.of.symm (posDefVal A)

private theorem measurable_posDefPi :
    Measurable (posDefPi : TauCeti.PosDefMatrix m → Fin m → Fin m → ℝ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp measurable_posDefVal

/-! ### Norm-to-trace bound and integrability of `S_n` -/

/-- **Norm-to-trace domination** (Appendix A, line 982): for every `A ∈ 𝒫_m`, the entrywise sup-norm
`‖Matrix.of.symm (posDefVal A)‖` is bounded above by `tr(A)`. -/
theorem norm_posDef_le_trace (A : TauCeti.PosDefMatrix m) :
    ‖Matrix.of.symm (posDefVal A)‖ ≤ (A : Matrix (Fin m) (Fin m) ℝ).trace := by
  have hdiag_nonneg : ∀ k : Fin m, 0 ≤ (A : Matrix (Fin m) (Fin m) ℝ) k k := by
    intro k
    have hq := A.2.posSemidef.re_dotProduct_nonneg (Pi.single k (1 : ℝ))
    simp only [RCLike.re_to_real, star_trivial, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hq
    exact hq
  have htr_nonneg : 0 ≤ (A : Matrix (Fin m) (Fin m) ℝ).trace :=
    Finset.sum_nonneg fun k _ ↦ hdiag_nonneg k
  rw [pi_norm_le_iff_of_nonneg htr_nonneg]
  intro i
  rw [pi_norm_le_iff_of_nonneg htr_nonneg]
  intro j
  rw [Real.norm_eq_abs]
  by_cases hij : i = j
  · subst hij
    change |(A : Matrix (Fin m) (Fin m) ℝ) i i| ≤ (A : Matrix (Fin m) (Fin m) ℝ).trace
    rw [abs_of_nonneg (hdiag_nonneg i)]
    exact Finset.single_le_sum (fun k _ ↦ hdiag_nonneg k) (Finset.mem_univ i)
  · have hsymm : (A : Matrix (Fin m) (Fin m) ℝ) j i = (A : Matrix (Fin m) (Fin m) ℝ) i j := by
      simpa using A.2.1.apply i j
    have hplus : 0 ≤ (A : Matrix (Fin m) (Fin m) ℝ) i i +
        2 * (A : Matrix (Fin m) (Fin m) ℝ) i j + (A : Matrix (Fin m) (Fin m) ℝ) j j := by
      have hq := A.2.posSemidef.re_dotProduct_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
      simp only [RCLike.re_to_real, star_trivial, Pi.add_apply, Matrix.mulVec, dotProduct,
        Pi.single_apply, mul_add, add_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hq
      linarith
    have hminus : 0 ≤ (A : Matrix (Fin m) (Fin m) ℝ) i i -
        2 * (A : Matrix (Fin m) (Fin m) ℝ) i j + (A : Matrix (Fin m) (Fin m) ℝ) j j := by
      have hq := A.2.posSemidef.re_dotProduct_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
      simp only [RCLike.re_to_real, star_trivial, Pi.sub_apply, Matrix.mulVec, dotProduct,
        Pi.single_apply, mul_sub, sub_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hq
      linarith
    have habs : |(A : Matrix (Fin m) (Fin m) ℝ) i j| ≤
        (A : Matrix (Fin m) (Fin m) ℝ) i i + (A : Matrix (Fin m) (Fin m) ℝ) j j := by
      rw [abs_le]
      constructor <;> linarith [hdiag_nonneg i, hdiag_nonneg j]
    have hsum2 : (A : Matrix (Fin m) (Fin m) ℝ) i i + (A : Matrix (Fin m) (Fin m) ℝ) j j ≤
        (A : Matrix (Fin m) (Fin m) ℝ).trace := by
      calc
        (A : Matrix (Fin m) (Fin m) ℝ) i i + (A : Matrix (Fin m) (Fin m) ℝ) j j
          = ∑ k ∈ ({i, j} : Finset (Fin m)), (A : Matrix (Fin m) (Fin m) ℝ) k k := by
            rw [Finset.sum_pair hij]
        _ ≤ ∑ k ∈ Finset.univ, (A : Matrix (Fin m) (Fin m) ℝ) k k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun k _ _ ↦ hdiag_nonneg k
    exact habs.trans hsum2

/-- **Trace submultiplicativity under cone product**: `tr(A ∘ B) = tr(A B) ≤ m^2 ‖A‖ ‖B‖`. -/
theorem trace_coneConv_le (A B : TauCeti.PosDefMatrix m) :
    (coneConv A B : Matrix (Fin m) (Fin m) ℝ).trace ≤
      (m : ℝ) ^ 2 * ‖Matrix.of.symm (posDefVal A)‖ *
        ‖Matrix.of.symm (posDefVal B)‖ := by
  have htr : (coneConv A B : Matrix (Fin m) (Fin m) ℝ).trace =
      ((A : Matrix (Fin m) (Fin m) ℝ) * (B : Matrix (Fin m) (Fin m) ℝ)).trace := by
    simp only [coe_coneConv]
    calc
      ((posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) * (B : Matrix (Fin m) (Fin m) ℝ) *
          (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)).trace
        = (((posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
            (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)) * (B : Matrix (Fin m) (Fin m) ℝ)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = ((A : Matrix (Fin m) (Fin m) ℝ) * (B : Matrix (Fin m) (Fin m) ℝ)).trace := by
          rw [posDefSqrt_mul_self]
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  calc
    ∑ i : Fin m, ∑ j : Fin m,
        (A : Matrix (Fin m) (Fin m) ℝ) i j * (B : Matrix (Fin m) (Fin m) ℝ) j i
      ≤ ∑ i : Fin m, ∑ _j : Fin m,
          ‖Matrix.of.symm (posDefVal A)‖ * ‖Matrix.of.symm (posDefVal B)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have ha : |(A : Matrix (Fin m) (Fin m) ℝ) i j| ≤ ‖Matrix.of.symm (posDefVal A)‖ := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm (Matrix.of.symm (posDefVal A) i) j).trans
            (norm_le_pi_norm (Matrix.of.symm (posDefVal A)) i)
        have hb : |(B : Matrix (Fin m) (Fin m) ℝ) j i| ≤ ‖Matrix.of.symm (posDefVal B)‖ := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm (Matrix.of.symm (posDefVal B) j) i).trans
            (norm_le_pi_norm (Matrix.of.symm (posDefVal B)) j)
        calc
          (A : Matrix (Fin m) (Fin m) ℝ) i j * (B : Matrix (Fin m) (Fin m) ℝ) j i
            ≤ |(A : Matrix (Fin m) (Fin m) ℝ) i j * (B : Matrix (Fin m) (Fin m) ℝ) j i| :=
              le_abs_self _
          _ = |(A : Matrix (Fin m) (Fin m) ℝ) i j| * |(B : Matrix (Fin m) (Fin m) ℝ) j i| :=
              abs_mul _ _
          _ ≤ ‖Matrix.of.symm (posDefVal A)‖ * ‖Matrix.of.symm (posDefVal B)‖ :=
              mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) ^ 2 * ‖Matrix.of.symm (posDefVal A)‖ *
          ‖Matrix.of.symm (posDefVal B)‖ := by
        simp [sq]
        ring

private theorem indepFun_next_partialConeProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P) (n : ℕ) :
    IndepFun (X (n + 1)) (fun ω ↦ partialConeProd (fun k ↦ X k ω) n) P := by
  have hdisj : Disjoint {n + 1} (Finset.range (n + 1)) := by simp
  have hf := hindep.indepFun_finset {n + 1} (Finset.range (n + 1)) hdisj hX
  let g1 : (∀ i : ({n + 1} : Finset ℕ), TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m :=
    fun f ↦ f ⟨n + 1, Finset.mem_singleton_self _⟩
  let g2 : (∀ i : Finset.range (n + 1), TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m :=
    fun f ↦ partialConeProd
      (fun k ↦ if hk : k ∈ Finset.range (n + 1) then f ⟨k, hk⟩ else posDefOne m) n
  have hg1 : Measurable g1 :=
    measurable_pi_apply (X := fun _ : ({n + 1} : Finset ℕ) ↦ TauCeti.PosDefMatrix m)
      ⟨n + 1, Finset.mem_singleton_self _⟩
  have hg2 : Measurable g2 := by
    have aux : ∀ r ≤ n, Measurable (fun f : ∀ i : Finset.range (n + 1), TauCeti.PosDefMatrix m ↦
        partialConeProd (fun k ↦ if hk : k ∈ Finset.range (n + 1) then f ⟨k, hk⟩
          else posDefOne m) r) := by
      intro r
      induction r with
      | zero =>
        intro _
        have hk0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        simpa only [partialConeProd_zero, hk0, ↓reduceDIte] using
          measurable_pi_apply (X := fun _ : Finset.range (n + 1) ↦ TauCeti.PosDefMatrix m)
            ⟨0, hk0⟩
      | succ r ih =>
        intro hr
        have hkr : r + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
        have hlast : Measurable (fun f : ∀ i : Finset.range (n + 1), TauCeti.PosDefMatrix m ↦
            if hk : r + 1 ∈ Finset.range (n + 1) then f ⟨r + 1, hk⟩ else posDefOne m) := by
          simpa only [hkr, ↓reduceDIte] using
            measurable_pi_apply (X := fun _ : Finset.range (n + 1) ↦ TauCeti.PosDefMatrix m)
              ⟨r + 1, hkr⟩
        have hstep_eq : (fun f : ∀ i : Finset.range (n + 1), TauCeti.PosDefMatrix m ↦
            partialConeProd (fun k ↦ if hk : k ∈ Finset.range (n + 1) then f ⟨k, hk⟩
              else posDefOne m) (r + 1)) =
            fun f ↦ coneConv
              (partialConeProd (fun k ↦ if hk : k ∈ Finset.range (n + 1) then f ⟨k, hk⟩
                else posDefOne m) r)
              (if hk : r + 1 ∈ Finset.range (n + 1) then f ⟨r + 1, hk⟩ else posDefOne m) := by
          funext f
          exact partialConeProd_succ _ r
        rw [hstep_eq]
        exact measurable_coneConv.comp ((ih (Nat.le_of_succ_le hr)).prodMk hlast)
    exact aux n le_rfl
  have hcomp := hf.comp hg1 hg2
  have h_eq1 : (g1 ∘ fun ω (i : ({n + 1} : Finset ℕ)) ↦ X i.1 ω) = X (n + 1) := rfl
  have h_eq2 : (g2 ∘ fun ω (i : Finset.range (n + 1)) ↦ X i.1 ω) =
      fun ω ↦ partialConeProd (fun k ↦ X k ω) n := by
    funext ω
    have h_agree : ∀ r ≤ n,
        partialConeProd (fun k ↦ if hk : k ∈ Finset.range (n + 1) then X k ω
          else posDefOne m) r =
        partialConeProd (fun k ↦ X k ω) r := by
      intro r
      induction r with
      | zero =>
        intro _
        have hk0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        simp only [partialConeProd_zero, hk0, ↓reduceDIte]
      | succ r ih =>
        intro hr
        have hkr : r + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
        simp only [partialConeProd_succ, ih (Nat.le_of_succ_le hr), hkr, ↓reduceDIte]
    exact h_agree n le_rfl
  rwa [h_eq1, h_eq2] at hcomp

/-- **Integrability of `S_n`** (Appendix A, line 986): for i.i.d. orthogonally invariant
`X_k` with `E[‖X_0‖] < ∞`, each partial cone product `S_n` is Bochner-integrable. -/
theorem integrable_partialConeProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (hint0 : Integrable (fun ω ↦ Matrix.of.symm (posDefVal (X 0 ω))) P) :
    ∀ n : ℕ, Integrable (fun ω ↦ Matrix.of.symm (posDefVal (partialConeProd (fun k ↦ X k ω) n))) P
  | 0 => by
    simpa only [partialConeProd_zero] using hint0
  | n + 1 => by
    have ih := integrable_partialConeProd hX hindep hident hinv hint0 n
    have hid_next : IdentDistrib (fun ω ↦ posDefPi (X (n + 1) ω))
        (fun ω ↦ posDefPi (X 0 ω)) P P :=
      (hident (n + 1)).comp measurable_posDefPi
    have hint_next : Integrable (fun ω ↦ posDefPi (X (n + 1) ω)) P :=
      hid_next.integrable_iff.mpr hint0
    have hind_pair : IndepFun (fun ω ↦ ‖posDefPi (X (n + 1) ω)‖)
        (fun ω ↦ ‖posDefPi (partialConeProd (fun k ↦ X k ω) n)‖) P :=
      (indepFun_next_partialConeProd hX hindep n).comp
        (continuous_norm.measurable.comp measurable_posDefPi)
        (continuous_norm.measurable.comp measurable_posDefPi)
    have hint_prod : Integrable (fun ω ↦
        (m : ℝ) ^ 2 * (‖posDefPi (X (n + 1) ω)‖ *
          ‖posDefPi (partialConeProd (fun k ↦ X k ω) n)‖)) P :=
      (ProbabilityTheory.IndepFun.integrable_mul hind_pair hint_next.norm ih.norm).const_mul _
    have hint_conv : Integrable (fun ω ↦
        posDefPi (coneConv (X (n + 1) ω) (partialConeProd (fun k ↦ X k ω) n))) P := by
      refine hint_prod.mono' ((measurable_posDefPi.comp (measurable_coneConv.comp
        ((hX (n + 1)).prodMk (measurable_partialConeProd hX n)))).aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have h1 := norm_posDef_le_trace (coneConv (X (n + 1) ω) (partialConeProd (fun k ↦ X k ω) n))
      have h2 := trace_coneConv_le (X (n + 1) ω) (partialConeProd (fun k ↦ X k ω) n)
      calc
        ‖posDefPi (coneConv (X (n + 1) ω) (partialConeProd (fun k ↦ X k ω) n))‖
          ≤ (coneConv (X (n + 1) ω) (partialConeProd (fun k ↦ X k ω) n) :
              Matrix (Fin m) (Fin m) ℝ).trace := h1
        _ ≤ (m : ℝ) ^ 2 * ‖posDefPi (X (n + 1) ω)‖ *
              ‖posDefPi (partialConeProd (fun k ↦ X k ω) n)‖ := h2
        _ = (m : ℝ) ^ 2 * (‖posDefPi (X (n + 1) ω)‖ *
              ‖posDefPi (partialConeProd (fun k ↦ X k ω) n)‖) := by ring
    have hid_S := (partialConeProd_succ_identDistrib hX hindep hinv n).comp measurable_posDefPi
    exact hid_S.integrable_iff.mpr hint_conv

/-! ### Proposition A.1: Martingale and submartingale theorems -/

/-- Natural filtration generated by the matrix sequence `{X_k}`. -/
def walkFiltration {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → TauCeti.PosDefMatrix m) (hX : ∀ k, Measurable (X k)) :
    Filtration ℕ ‹MeasurableSpace Ω› :=
  Filtration.natural (fun k ω ↦ posDefPi (X k ω))
    (fun k ↦ (measurable_posDefPi.comp (hX k)).stronglyMeasurable)

private theorem measurable_walkFiltration_step {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k)) {k n : ℕ} (hk : k ≤ n) :
    Measurable[walkFiltration X hX n] (X k) := by
  have hcomp_eq : walkFiltration X hX n =
      MeasurableSpace.comap (fun ω (j : Set.Iic n) ↦ posDefPi (X j.1 ω)) inferInstance :=
    Filtration.natural_eq_comap (fun r ω ↦ posDefPi (X r ω))
      (fun r ↦ (measurable_posDefPi.comp (hX r)).stronglyMeasurable) n
  have hval : Measurable[walkFiltration X hX n] (posDefVal ∘ X k) := by
    rw [hcomp_eq]
    exact (measurable_pi_apply (X := fun _ : Set.Iic n ↦ Fin m → Fin m → ℝ) ⟨k, hk⟩).comp
      (comap_measurable _)
  exact measurableEmbedding_posDefVal.measurable_comp_iff.mp hval

private theorem measurable_partialConeProd_walkFiltration {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    ∀ r ≤ n, Measurable[walkFiltration X hX n] (fun ω ↦ partialConeProd (fun k ↦ X k ω) r)
  | 0, _ => by
    simpa only [partialConeProd_zero] using measurable_walkFiltration_step hX (Nat.zero_le n)
  | r + 1, hr => by
    have hstep : (fun ω ↦ partialConeProd (fun k ↦ X k ω) (r + 1)) =
        fun ω ↦ coneConv (partialConeProd (fun k ↦ X k ω) r) (X (r + 1) ω) :=
      funext fun ω ↦ partialConeProd_succ _ r
    rw [hstep]
    exact measurable_coneConv.comp
      ((measurable_partialConeProd_walkFiltration hX n r (Nat.le_of_succ_le hr)).prodMk
        (measurable_walkFiltration_step hX hr))

private theorem stronglyMeasurable_partialConeProd_walkFiltration {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    StronglyMeasurable[walkFiltration X hX n]
      (fun ω ↦ partialConeProd (fun k ↦ X k ω) n) :=
  (measurable_partialConeProd_walkFiltration hX n n le_rfl).stronglyMeasurable

/-- **Proposition A.1 (martingale property of `S_n`)** (`\label{martingale_Sn}`, lines 964–994):
for i.i.d. orthogonally invariant random matrices `{X_k}` in `𝒫_m` with `E[X_0] = I_m` and
`E[‖X_0‖] < ∞`, the sequence `{S_n}` is a martingale with respect to `walkFiltration X hX`. -/
theorem martingale_partialConeProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (hint0 : Integrable (fun ω ↦ Matrix.of.symm (posDefVal (X 0 ω))) P)
    (hmean : expectedMatrix P (X 0) = 1) :
    MeasureTheory.Martingale
      (fun n ω ↦ Matrix.of.symm (posDefVal (partialConeProd (fun k ↦ X k ω) n)))
      (walkFiltration X hX) P := by
  have hadp : StronglyAdapted (walkFiltration X hX)
      (fun n ω ↦ Matrix.of.symm (posDefVal (partialConeProd (fun k ↦ X k ω) n))) := fun n ↦
    (measurable_posDefPi.comp
      (measurable_partialConeProd_walkFiltration hX n n le_rfl)).stronglyMeasurable
  have hint : ∀ n, Integrable
      (fun ω ↦ Matrix.of.symm (posDefVal (partialConeProd (fun k ↦ X k ω) n))) P :=
    integrable_partialConeProd hX hindep hident hinv hint0
  refine martingale_nat hadp hint fun n ↦ ?_
  have hind_nat : Indep
      (MeasurableSpace.comap (fun ω ↦ posDefPi (X (n + 1) ω)) inferInstance)
      (walkFiltration X hX n) P := by
    have hind_val : iIndepFun (fun k ω ↦ posDefPi (X k ω)) P :=
      hindep.comp (fun _ A ↦ posDefPi A) (fun _ ↦ measurable_posDefPi)
    exact hind_val.indep_comap_natural_of_lt
      (fun k ↦ (measurable_posDefPi.comp (hX k)).stronglyMeasurable) (Nat.lt_succ_self n)
  have hle_filt : walkFiltration X hX n ≤ ‹MeasurableSpace Ω› :=
    (walkFiltration X hX).le n
  have hle_comap : MeasurableSpace.comap
      (fun ω ↦ posDefPi (X (n + 1) ω)) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (measurable_posDefPi.comp (hX (n + 1))).comap_le
  have hint_next : Integrable (fun ω ↦ posDefPi (X (n + 1) ω)) P :=
    ((hident (n + 1)).comp measurable_posDefPi).integrable_iff.mpr hint0
  let ev : Fin m → Fin m → (Fin m → Fin m → ℝ) →L[ℝ] ℝ := fun r c ↦
    { toFun := fun M ↦ M r c
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_apply_apply r c }
  have hce_X : P[(fun ω ↦ posDefPi (X (n + 1) ω)) | walkFiltration X hX n] =ᵐ[P]
      fun _ ↦ Matrix.of.symm (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have h1 := condExp_indep_eq hle_comap hle_filt
      (comap_measurable (fun ω ↦ posDefPi (X (n + 1) ω))).stronglyMeasurable hind_nat
    have hid_next : IdentDistrib (fun ω ↦ posDefPi (X (n + 1) ω))
        (fun ω ↦ posDefPi (X 0 ω)) P P :=
      (hident (n + 1)).comp measurable_posDefPi
    have hmean_next : ∫ ω, posDefPi (X (n + 1) ω) ∂P =
        Matrix.of.symm (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [hid_next.integral_eq]
      ext i j
      have hev := (ev i j).integral_comp_comm hint0
      change (ev i j) (∫ ω, posDefPi (X 0 ω) ∂P) = Matrix.of.symm 1 i j
      dsimp only [posDefPi]
      rw [← hev]
      change (∫ x, (X 0 x : Matrix (Fin m) (Fin m) ℝ) i j ∂P) = (1 : Matrix (Fin m) (Fin m) ℝ) i j
      rw [← expectedMatrix_apply]
      exact congrFun (congrFun hmean i) j
    filter_upwards [h1] with ω hω
    rw [hω, hmean_next]
  have hint_entry : ∀ a b : Fin m, Integrable (fun ω' ↦ posDefVal (X (n + 1) ω') a b) P :=
    fun a b ↦ (ev a b).integrable_comp hint_next
  have hce_X_ab : ∀ a b : Fin m,
      P[(fun ω' ↦ posDefVal (X (n + 1) ω') a b) | walkFiltration X hX n] =ᵐ[P]
      fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) a b := by
    intro a b
    have hcomm := (ev a b).comp_condExp_comm (m := walkFiltration X hX n) hint_next
    filter_upwards [hcomm, hce_X] with ω hω1 hω2
    have h_eval := congrFun (congrFun hω2 a) b
    change (ev a b) (P[(fun ω' ↦ posDefPi (X (n + 1) ω')) | walkFiltration X hX n] ω) =
      P[(fun ω' ↦ posDefVal (X (n + 1) ω') a b) | walkFiltration X hX n] ω at hω1
    rw [← hω1]
    exact h_eval
  have hsqrt_sm : StronglyMeasurable[walkFiltration X hX n]
      (fun ω ↦ posDefPi (posDefSqrt (partialConeProd (fun k ↦ X k ω) n))) :=
    ((measurable_posDefPi.comp measurable_posDefSqrt).comp
      (measurable_partialConeProd_walkFiltration hX n n le_rfl)).stronglyMeasurable
  have h_ae_entry : ∀ i j : Fin m,
      (fun ω ↦ posDefVal (partialConeProd (fun k ↦ X k ω) n) i j) =ᵐ[P]
      (fun ω ↦ P[(fun ω' ↦ Matrix.of.symm (posDefVal (partialConeProd (fun k ↦ X k ω') (n + 1)))) |
        walkFiltration X hX n] ω i j) := by
    intro i j
    have hce_eval : P[(fun ω' ↦ posDefVal (partialConeProd (fun k ↦ X k ω') (n + 1)) i j) |
        walkFiltration X hX n] =ᵐ[P]
        fun ω ↦ P[(fun ω' ↦ Matrix.of.symm (posDefVal (partialConeProd (fun k ↦ X k ω') (n + 1)))) |
          walkFiltration X hX n] ω i j :=
      ((ev i j).comp_condExp_comm (hint (n + 1))).symm
    have hsum_eq : (fun ω' ↦ posDefVal (partialConeProd (fun k ↦ X k ω') (n + 1)) i j) =
        fun ω' ↦ ∑ a : Fin m, ∑ b : Fin m,
          ((posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) i a *
            (posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) b j) *
            posDefVal (X (n + 1) ω') a b := by
      funext ω'
      change (partialConeProd (fun k ↦ X k ω') (n + 1) : Matrix (Fin m) (Fin m) ℝ) i j = _
      simp only [partialConeProd_succ, coe_coneConv, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      change _ =
        ((posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) i a *
          (posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) b j) *
          (X (n + 1) ω' : Matrix (Fin m) (Fin m) ℝ) a b
      ring
    have h_abs_entry_prod : ∀ (A : TauCeti.PosDefMatrix m) (a b : Fin m),
        |(posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) i a *
          (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) b j| ≤
          (A : Matrix (Fin m) (Fin m) ℝ).trace := by
      intro A a b
      set R := (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)
      have hR_symm : ∀ r c : Fin m, R r c = R c r := fun r c ↦ by
        simpa [R] using ((posDefSqrt A).2.1.apply r c).symm
      have hR_sq : R * R = (A : Matrix (Fin m) (Fin m) ℝ) := posDefSqrt_mul_self A
      have hdiag_nonneg : ∀ k : Fin m, 0 ≤ (A : Matrix (Fin m) (Fin m) ℝ) k k := by
        intro k
        have hq := A.2.posSemidef.re_dotProduct_nonneg (Pi.single k (1 : ℝ))
        simp only [RCLike.re_to_real, star_trivial, Matrix.mulVec, dotProduct, Pi.single_apply,
          mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at hq
        exact hq
      have hia_sq : (R i a) ^ 2 ≤ (A : Matrix (Fin m) (Fin m) ℝ) i i := by
        have h_eq : (A : Matrix (Fin m) (Fin m) ℝ) i i = ∑ c : Fin m, (R i c) ^ 2 := by
          rw [← hR_sq, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hR_symm c i, sq]
        rw [h_eq]
        exact Finset.single_le_sum (fun c _ ↦ sq_nonneg _) (Finset.mem_univ a)
      have hbj_sq : (R b j) ^ 2 ≤ (A : Matrix (Fin m) (Fin m) ℝ) j j := by
        have h_eq : (A : Matrix (Fin m) (Fin m) ℝ) j j = ∑ c : Fin m, (R j c) ^ 2 := by
          rw [← hR_sq, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hR_symm c j, sq]
        rw [h_eq, hR_symm b j]
        exact Finset.single_le_sum (fun c _ ↦ sq_nonneg _) (Finset.mem_univ b)
      have h2ab : 2 * |R i a * R b j| ≤ (R i a) ^ 2 + (R b j) ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|R i a| - |R b j|), sq_abs (R i a), sq_abs (R b j)]
      have hsum_diag : (A : Matrix (Fin m) (Fin m) ℝ) i i + (A : Matrix (Fin m) (Fin m) ℝ) j j ≤
          2 * (A : Matrix (Fin m) (Fin m) ℝ).trace := by
        have hi_le : (A : Matrix (Fin m) (Fin m) ℝ) i i ≤ (A : Matrix (Fin m) (Fin m) ℝ).trace :=
          Finset.single_le_sum (fun k _ ↦ hdiag_nonneg k) (Finset.mem_univ i)
        have hj_le : (A : Matrix (Fin m) (Fin m) ℝ) j j ≤ (A : Matrix (Fin m) (Fin m) ℝ).trace :=
          Finset.single_le_sum (fun k _ ↦ hdiag_nonneg k) (Finset.mem_univ j)
        linarith
      linarith
    let trPi : (Fin m → Fin m → ℝ) →L[ℝ] ℝ := ∑ k : Fin m, ev k k
    have hterm_int : ∀ a b : Fin m, Integrable (fun ω' ↦
        ((posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) i a *
          (posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) b j) *
          posDefVal (X (n + 1) ω') a b) P := by
      intro a b
      have hint_ab := hint_entry a b
      have hint_tr : Integrable (fun ω' ↦
          (posDefVal (partialConeProd (fun k ↦ X k ω') n)).trace) P := by
        have htr_eq : (fun ω' ↦ (posDefVal (partialConeProd (fun k ↦ X k ω') n)).trace) =
            fun ω' ↦ trPi (Matrix.of.symm (posDefVal (partialConeProd (fun k ↦ X k ω') n))) := by
          funext ω'
          simp [trPi, ev, Matrix.trace]
        rw [htr_eq]
        exact trPi.integrable_comp (hint n)
      have hind_tr_ab : IndepFun
          (fun ω' ↦ (posDefVal (partialConeProd (fun k ↦ X k ω') n)).trace)
          (fun ω' ↦ ‖posDefVal (X (n + 1) ω') a b‖) P := by
        have hcomp := (indepFun_next_partialConeProd hX hindep n).symm.comp
          (trPi.continuous.measurable.comp measurable_posDefPi)
          (continuous_norm.measurable.comp
            ((ev a b).continuous.measurable.comp measurable_posDefPi))
        have h_eq1 : (fun ω' ↦ trPi (posDefPi (partialConeProd (fun k ↦ X k ω') n))) =
            fun ω' ↦ (posDefVal (partialConeProd (fun k ↦ X k ω') n)).trace := by
          funext ω'
          simp [trPi, ev, posDefPi, Matrix.trace]
        have h_eq2 : (fun ω' ↦ ‖(ev a b) (posDefPi (X (n + 1) ω'))‖) =
            fun ω' ↦ ‖posDefVal (X (n + 1) ω') a b‖ := rfl
        simpa only [Function.comp_def, h_eq1, h_eq2] using hcomp
      have hint_dom : Integrable (fun ω' ↦
          (posDefVal (partialConeProd (fun k ↦ X k ω') n)).trace *
            ‖posDefVal (X (n + 1) ω') a b‖) P :=
        ProbabilityTheory.IndepFun.integrable_mul hind_tr_ab hint_tr hint_ab.norm
      have h_meas_term : Measurable (fun ω' ↦
          ((posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) i a *
            (posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) b j) *
            posDefVal (X (n + 1) ω') a b) := by
        have h1 : Measurable (fun ω' ↦ (posDefSqrt (partialConeProd (fun k ↦ X k ω') n) :
            Matrix (Fin m) (Fin m) ℝ) i a) :=
          (ev i a).continuous.measurable.comp
            (measurable_posDefVal.comp
              (measurable_posDefSqrt.comp (measurable_partialConeProd hX n)))
        have h2 : Measurable (fun ω' ↦ (posDefSqrt (partialConeProd (fun k ↦ X k ω') n) :
            Matrix (Fin m) (Fin m) ℝ) b j) :=
          (ev b j).continuous.measurable.comp
            (measurable_posDefVal.comp
              (measurable_posDefSqrt.comp (measurable_partialConeProd hX n)))
        have h3 : Measurable (fun ω' ↦ posDefVal (X (n + 1) ω') a b) :=
          (ev a b).continuous.measurable.comp (measurable_posDefVal.comp (hX (n + 1)))
        exact (h1.mul h2).mul h3
      refine hint_dom.mono' h_meas_term.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun ω' ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (h_abs_entry_prod (partialConeProd (fun k ↦ X k ω') n) a b) (abs_nonneg _)
    let fterm : Fin m → Fin m → Ω → ℝ := fun a b ω'' ↦
      ((posDefSqrt (partialConeProd (fun k ↦ X k ω'') n) : Matrix (Fin m) (Fin m) ℝ) i a *
        (posDefSqrt (partialConeProd (fun k ↦ X k ω'') n) : Matrix (Fin m) (Fin m) ℝ) b j) *
        posDefVal (X (n + 1) ω'') a b
    have hsum_eq' : (fun ω' ↦ posDefVal (partialConeProd (fun k ↦ X k ω') (n + 1)) i j) =
        fun ω' ↦ ∑ a : Fin m, ∑ b : Fin m, fterm a b ω' :=
      funext fun ω' ↦ congrFun hsum_eq ω'
    have hce_sum : P[(fun ω' ↦ posDefVal (partialConeProd (fun k ↦ X k ω') (n + 1)) i j) |
        walkFiltration X hX n] =ᵐ[P]
        fun ω' ↦ ∑ a : Fin m, ∑ b : Fin m, P[fterm a b | walkFiltration X hX n] ω' := by
      rw [hsum_eq']
      have h_int_a : ∀ a : Fin m, Integrable (fun ω'' ↦ ∑ b : Fin m, fterm a b ω'') P :=
        fun a ↦ integrable_finsetSum Finset.univ fun b _ ↦ hterm_int a b
      have heq_outer : (∑ a : Fin m, fun ω'' ↦ ∑ b : Fin m, fterm a b ω'') =
          fun ω'' ↦ ∑ a : Fin m, ∑ b : Fin m, fterm a b ω'' :=
        funext fun ω'' ↦ Finset.sum_apply ω'' Finset.univ _
      have h_outer := condExp_finsetSum (s := (Finset.univ : Finset (Fin m)))
        (f := fun a ω'' ↦ ∑ b : Fin m, fterm a b ω'') (fun a _ ↦ h_int_a a) (walkFiltration X hX n)
      rw [heq_outer] at h_outer
      have h_inner : ∀ a : Fin m,
          P[(fun ω'' ↦ ∑ b : Fin m, fterm a b ω'') | walkFiltration X hX n] =ᵐ[P]
          fun ω' ↦ ∑ b : Fin m, P[fterm a b | walkFiltration X hX n] ω' := fun a ↦ by
        have heq_a : (∑ b : Fin m, fterm a b) = fun ω'' ↦ ∑ b : Fin m, fterm a b ω'' :=
          funext fun ω'' ↦ Finset.sum_apply ω'' Finset.univ (fterm a)
        have h1 := condExp_finsetSum (s := (Finset.univ : Finset (Fin m)))
          (f := fterm a) (fun b _ ↦ hterm_int a b) (walkFiltration X hX n)
        rw [heq_a] at h1
        filter_upwards [h1] with ω' hω'
        rw [hω']
        exact Finset.sum_apply ω' Finset.univ _
      have h_all_a : ∀ᵐ ω' ∂P, ∀ a : Fin m,
          P[(fun ω'' ↦ ∑ b : Fin m, fterm a b ω'') | walkFiltration X hX n] ω' =
          ∑ b : Fin m, P[fterm a b | walkFiltration X hX n] ω' :=
        ae_all_iff.mpr h_inner
      filter_upwards [h_outer, h_all_a] with ω' ho ha
      rw [ho, Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ ↦ ha a
    have h_pull : ∀ a b : Fin m,
        P[fterm a b | walkFiltration X hX n] =ᵐ[P]
        fun ω' ↦
          ((posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) i a *
            (posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) b j) *
            (1 : Matrix (Fin m) (Fin m) ℝ) a b := by
      intro a b
      have hint_ab := hint_entry a b
      have h_meas_L : StronglyMeasurable[walkFiltration X hX n] (fun ω' ↦
          (posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) i a *
            (posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) b j) :=
        ((continuous_apply_apply i a).comp_stronglyMeasurable hsqrt_sm).mul
          ((continuous_apply_apply b j).comp_stronglyMeasurable hsqrt_sm)
      have h_pull1 := condExp_mul_of_stronglyMeasurable_left h_meas_L (hterm_int a b) hint_ab
      filter_upwards [h_pull1, hce_X_ab a b] with ω' h1 h2
      have h1' : P[fterm a b | walkFiltration X hX n] ω' =
          ((posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) i a *
            (posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) b j) *
            P[(fun ω'' ↦ posDefVal (X (n + 1) ω'') a b) | walkFiltration X hX n] ω' := h1
      rw [h1', h2]
    have h_all_ab : ∀ᵐ ω' ∂P, ∀ a b : Fin m,
        P[fterm a b | walkFiltration X hX n] ω' =
        ((posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) i a *
          (posDefSqrt (partialConeProd (fun k ↦ X k ω') n) : Matrix (Fin m) (Fin m) ℝ) b j) *
          (1 : Matrix (Fin m) (Fin m) ℝ) a b :=
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ h_pull a b
    filter_upwards [hce_eval, hce_sum, h_all_ab] with ω h1 h2 h3
    rw [← h1, h2]
    simp only [h3, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h_mat : ∑ a : Fin m,
        (posDefSqrt (partialConeProd (fun k ↦ X k ω) n) : Matrix (Fin m) (Fin m) ℝ) i a *
        (posDefSqrt (partialConeProd (fun k ↦ X k ω) n) : Matrix (Fin m) (Fin m) ℝ) a j =
        (partialConeProd (fun k ↦ X k ω) n : Matrix (Fin m) (Fin m) ℝ) i j := by
      conv_rhs => rw [← posDefSqrt_mul_self (partialConeProd (fun k ↦ X k ω) n)]
      simp only [Matrix.mul_apply]
    exact h_mat.symm
  have h_all_ij : ∀ᵐ ω ∂P, ∀ i j : Fin m,
      posDefVal (partialConeProd (fun k ↦ X k ω) n) i j =
      P[(fun ω' ↦ Matrix.of.symm (posDefVal (partialConeProd (fun k ↦ X k ω') (n + 1)))) |
        walkFiltration X hX n] ω i j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ h_ae_entry i j
  filter_upwards [h_all_ij] with ω hω
  ext i j
  exact hω i j

private theorem integrable_sum_riemannianDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hdist_int : Integrable (fun ω ↦ riemannianDist (posDefOne m) (X 0 ω)) P) (n : ℕ) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range (n + 1), riemannianDist (posDefOne m) (X j ω)) P := by
  have hterm : ∀ j ∈ Finset.range (n + 1),
      Integrable (fun ω ↦ riemannianDist (posDefOne m) (X j ω)) P := fun j _ ↦
    ((hident j).comp (measurable_riemannianDist.comp
      ((measurable_const (a := posDefOne m)).prodMk measurable_id))).integrable_iff.mpr hdist_int
  exact (integrable_finsetSum (Finset.range (n + 1)) hterm).congr
    (Filter.Eventually.of_forall fun ω ↦ by simp)

/-- **Proposition A.1 (submartingale property of `M_n`)** (`\label{martingale_Sn}`,
lines 996–1010): assuming `E[d_R(I_m, X_0)] < ∞`, `{M_n}` is a submartingale with respect to
`walkFiltration X hX`. -/
theorem submartingale_maxStepDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hdist_int : Integrable (fun ω ↦ riemannianDist (posDefOne m) (X 0 ω)) P) :
    MeasureTheory.Submartingale
      (fun n ω ↦ maxStepDist (fun k ↦ X k ω) n)
      (walkFiltration X hX) P := by
  have hadp : StronglyAdapted (walkFiltration X hX)
      (fun n ω ↦ maxStepDist (fun k ↦ X k ω) n) := by
    intro n
    have aux : ∀ r ≤ n, Measurable[walkFiltration X hX n]
        (fun ω ↦ maxStepDist (fun k ↦ X k ω) r) := by
      intro r
      induction r with
      | zero =>
        intro _
        have h0 : (fun ω ↦ maxStepDist (fun k ↦ X k ω) 0) =
            fun ω ↦ riemannianDist (posDefOne m) (X 0 ω) := by
          funext ω
          refine le_antisymm ((maxStepDist_le_iff (fun k ↦ X k ω) 0 _).mpr fun j hj ↦ ?_)
            (riemannianDist_le_maxStepDist (fun k ↦ X k ω) le_rfl)
          simp only [zero_add, Finset.range_one, Finset.mem_singleton] at hj
          subst hj
          exact le_rfl
        rw [h0]
        exact measurable_riemannianDist.comp
          (measurable_const.prodMk (measurable_walkFiltration_step hX (Nat.zero_le n)))
      | succ r ih =>
        intro hr
        have hstep : (fun ω ↦ maxStepDist (fun k ↦ X k ω) (r + 1)) =
            fun ω ↦ max (maxStepDist (fun k ↦ X k ω) r)
              (riemannianDist (posDefOne m) (X (r + 1) ω)) := by
          funext ω
          refine le_antisymm ((maxStepDist_le_iff (fun k ↦ X k ω) (r + 1) _).mpr fun j hj ↦ ?_)
            (max_le (maxStepDist_mono (fun k ↦ X k ω) (Nat.le_succ r))
              (riemannianDist_le_maxStepDist (fun k ↦ X k ω) le_rfl))
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
          · exact (riemannianDist_le_maxStepDist (fun k ↦ X k ω) (Nat.lt_succ_iff.mp hlt)).trans
              (le_max_left _ _)
          · exact le_max_right _ _
        rw [hstep]
        exact (ih (Nat.le_of_succ_le hr)).max
          (measurable_riemannianDist.comp
            (measurable_const.prodMk (measurable_walkFiltration_step hX hr)))
    exact (aux n le_rfl).stronglyMeasurable
  have hint : ∀ n, Integrable (fun ω ↦ maxStepDist (fun k ↦ X k ω) n) P := by
    intro n
    have hdom : ∀ ω, maxStepDist (fun k ↦ X k ω) n ≤
        ∑ j ∈ Finset.range (n + 1), riemannianDist (posDefOne m) (X j ω) := by
      intro ω
      rw [maxStepDist_le_iff]
      intro j hj
      exact Finset.single_le_sum (f := fun k ↦ riemannianDist (posDefOne m) (X k ω))
        (fun k _ ↦ riemannianDist_nonneg _ _) hj
    refine (integrable_sum_riemannianDist hident hdist_int n).mono'
      (measurable_maxStepDist hX n).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (maxStepDist_nonneg _ n)]
    exact hdom ω
  refine submartingale_nat hadp hint fun n ↦ ?_
  have hce_self : P[fun ω ↦ maxStepDist (fun k ↦ X k ω) n | walkFiltration X hX n] =
      fun ω ↦ maxStepDist (fun k ↦ X k ω) n :=
    condExp_of_stronglyMeasurable (walkFiltration X hX |>.le n) (hadp n) (hint n)
  have hmono_ae : (fun ω ↦ maxStepDist (fun k ↦ X k ω) n) ≤ᵐ[P]
      fun ω ↦ maxStepDist (fun k ↦ X k ω) (n + 1) :=
    Filter.Eventually.of_forall fun ω ↦ maxStepDist_mono (fun k ↦ X k ω) (Nat.le_succ n)
  have hce_mono := condExp_mono (hint n) (hint (n + 1)) hmono_ae (m := walkFiltration X hX n)
  rwa [hce_self] at hce_mono

/-- **Subadditivity of distance along cone walks**:
`d_R(I_m, S_j) ≤ ∑_{k=0}^j d_R(I_m, X_k)`. -/
theorem riemannianDist_partialConeProd_le_sum (X : ℕ → TauCeti.PosDefMatrix m) :
    ∀ j : ℕ, riemannianDist (posDefOne m) (partialConeProd X j) ≤
      ∑ k ∈ Finset.range (j + 1), riemannianDist (posDefOne m) (X k)
  | 0 => by simp
  | j + 1 => by
    rw [partialConeProd_succ, Finset.sum_range_succ]
    calc
      riemannianDist (posDefOne m) (coneConv (partialConeProd X j) (X (j + 1)))
        ≤ riemannianDist (posDefOne m) (partialConeProd X j) +
            riemannianDist (partialConeProd X j) (coneConv (partialConeProd X j) (X (j + 1))) :=
          riemannianDist_triangle _ _ _
      _ = riemannianDist (posDefOne m) (partialConeProd X j) +
            riemannianDist (coneConv (partialConeProd X j) (posDefOne m))
              (coneConv (partialConeProd X j) (X (j + 1))) := by
          rw [coneConv_posDefOne_right]
      _ = riemannianDist (posDefOne m) (partialConeProd X j) +
            riemannianDist (posDefOne m) (X (j + 1)) := by
          rw [riemannianDist_coneConv_left]
      _ ≤ (∑ k ∈ Finset.range (j + 1), riemannianDist (posDefOne m) (X k)) +
            riemannianDist (posDefOne m) (X (j + 1)) :=
          add_le_add_left (riemannianDist_partialConeProd_le_sum X j) _

/-- **Proposition A.1 (submartingale property of `U_n`)** (`\label{martingale_Sn}`,
lines 1012–1025): assuming `E[d_R(I_m, X_0)] < ∞`, `{U_n}` is a submartingale with respect to
`walkFiltration X hX`. -/
theorem submartingale_maxWalkDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hdist_int : Integrable (fun ω ↦ riemannianDist (posDefOne m) (X 0 ω)) P) :
    MeasureTheory.Submartingale
      (fun n ω ↦ maxWalkDist (fun k ↦ X k ω) n)
      (walkFiltration X hX) P := by
  have hadp : StronglyAdapted (walkFiltration X hX)
      (fun n ω ↦ maxWalkDist (fun k ↦ X k ω) n) := by
    intro n
    have aux : ∀ r ≤ n, Measurable[walkFiltration X hX n]
        (fun ω ↦ maxWalkDist (fun k ↦ X k ω) r) := by
      intro r
      induction r with
      | zero =>
        intro _
        have h0 : (fun ω ↦ maxWalkDist (fun k ↦ X k ω) 0) =
            fun ω ↦ riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) 0) := by
          funext ω
          rw [maxWalkDist_eq_sup']
          simp
        rw [h0]
        exact measurable_riemannianDist.comp
          (measurable_const.prodMk
            (measurable_partialConeProd_walkFiltration hX n 0 (Nat.zero_le n)))
      | succ r ih =>
        intro hr
        have hstep : (fun ω ↦ maxWalkDist (fun k ↦ X k ω) (r + 1)) =
            fun ω ↦ max (maxWalkDist (fun k ↦ X k ω) r)
              (riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) (r + 1))) := by
          funext ω
          refine le_antisymm ?_
            (max_le (maxWalkDist_mono (fun k ↦ X k ω) (Nat.le_succ r))
              (riemannianDist_partialConeProd_le_maxWalkDist (fun k ↦ X k ω) le_rfl))
          rw [maxWalkDist_eq_sup', Finset.sup'_le_iff]
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
          · exact (riemannianDist_partialConeProd_le_maxWalkDist (fun k ↦ X k ω)
              (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)
          · exact le_max_right _ _
        rw [hstep]
        exact (ih (Nat.le_of_succ_le hr)).max
          (measurable_riemannianDist.comp
            (measurable_const.prodMk
              (measurable_partialConeProd_walkFiltration hX n (r + 1) hr)))
    exact (aux n le_rfl).stronglyMeasurable
  have hint : ∀ n, Integrable (fun ω ↦ maxWalkDist (fun k ↦ X k ω) n) P := by
    intro n
    have hdom : ∀ ω, maxWalkDist (fun k ↦ X k ω) n ≤
        ∑ j ∈ Finset.range (n + 1), riemannianDist (posDefOne m) (X j ω) := by
      intro ω
      rw [maxWalkDist_eq_sup', Finset.sup'_le_iff]
      intro j hj
      calc
        riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j)
          ≤ ∑ k ∈ Finset.range (j + 1), riemannianDist (posDefOne m) (X k ω) :=
            riemannianDist_partialConeProd_le_sum (fun k ↦ X k ω) j
        _ ≤ ∑ k ∈ Finset.range (n + 1), riemannianDist (posDefOne m) (X k ω) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.add_le_add_right
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) 1))
              fun k _ _ ↦ riemannianDist_nonneg _ _
    refine (integrable_sum_riemannianDist hident hdist_int n).mono'
      (measurable_maxWalkDist hX n).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (maxWalkDist_nonneg _ n)]
    exact hdom ω
  refine submartingale_nat hadp hint fun n ↦ ?_
  have hce_self : P[fun ω ↦ maxWalkDist (fun k ↦ X k ω) n | walkFiltration X hX n] =
      fun ω ↦ maxWalkDist (fun k ↦ X k ω) n :=
    condExp_of_stronglyMeasurable (walkFiltration X hX |>.le n) (hadp n) (hint n)
  have hmono_ae : (fun ω ↦ maxWalkDist (fun k ↦ X k ω) n) ≤ᵐ[P]
      fun ω ↦ maxWalkDist (fun k ↦ X k ω) (n + 1) :=
    Filter.Eventually.of_forall fun ω ↦ maxWalkDist_mono (fun k ↦ X k ω) (Nat.le_succ n)
  have hce_mono := condExp_mono (hint n) (hint (n + 1)) hmono_ae (m := walkFiltration X hX n)
  rwa [hce_self] at hce_mono

/-- **Kolmogorov / Markov inequality for nonnegative submartingales**
(Appendix A, lines 1029–1038): for any nonnegative integrable `Y : Ω → ℝ` and `t > 0`,
`Pr(Y ≥ t) ≤ t⁻¹ E[Y]`. -/
theorem kolmogorov_eq_markov_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ}
    (hY_nonneg : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ Y ω} ≤ t⁻¹ * ∫ ω, Y ω ∂P := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall hY_nonneg) hY_int t
  calc
    P.real {ω | t ≤ Y ω}
      = t⁻¹ * (t * P.real {ω | t ≤ Y ω}) := by rw [inv_mul_cancel_left₀ ht.ne']
    _ ≤ t⁻¹ * ∫ ω, Y ω ∂P := mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr ht.le)

/-! ### Formalization Note Counterexamples (see `Papers/arxiv_2206_10138/README.md`) -/

private theorem fin2_posDef_of_symm_quad (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hsymm : M.IsHermitian)
    (hquad : ∀ x0 x1 : ℝ, x0 ≠ 0 ∨ x1 ≠ 0 →
      0 < x0 * (M 0 0 * x0 + M 0 1 * x1) + x1 * (M 1 0 * x0 + M 1 1 * x1)) :
    M.PosDef := by
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h])
  rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
  have hinner : ∀ i : Fin 2, (x.sum fun j xj ↦ star (x i) * M i j * xj) =
      x i * (M i 0 * x 0 + M i 1 * x 1) := by
    intro i
    rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
    simp [Fin.sum_univ_two]
    ring
  simp only [hinner, Fin.sum_univ_two]
  exact hquad (x 0) (x 1) hx01

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Explicit `2 × 2` positive definite matrix `A = diag(4, 1)` for Proposition 2.3 note. -/
def erratumMatA_raw : Matrix (Fin 2) (Fin 2) ℝ := mat2 4 0 0 1

/-- Explicit `2 × 2` positive definite matrix `X = [[5, 4], [4, 5]]` for Proposition 2.3 note. -/
def erratumMatX_raw : Matrix (Fin 2) (Fin 2) ℝ := mat2 5 4 4 5

/-- Positive definiteness of `erratumMatA_raw`. -/
theorem erratumMatA_posDef : erratumMatA_raw.PosDef := by
  refine fin2_posDef_of_symm_quad erratumMatA_raw ?_ fun x0 x1 hx01 ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [erratumMatA_raw, mat2]
  · norm_num [erratumMatA_raw, mat2]
    rcases hx01 with h0 | h1
    · have : 0 < x0 * x0 := mul_self_pos.mpr h0
      nlinarith [sq_nonneg x1]
    · have : 0 < x1 * x1 := mul_self_pos.mpr h1
      nlinarith [sq_nonneg x0]

/-- Positive definiteness of `erratumMatX_raw`. -/
theorem erratumMatX_posDef : erratumMatX_raw.PosDef := by
  refine fin2_posDef_of_symm_quad erratumMatX_raw ?_ fun x0 x1 hx01 ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [erratumMatX_raw, mat2]
  · norm_num [erratumMatX_raw, mat2]
    rcases hx01 with h0 | h1
    · have : 0 < x0 * x0 := mul_self_pos.mpr h0
      nlinarith [sq_nonneg (x0 + x1), sq_nonneg x1]
    · have : 0 < x1 * x1 := mul_self_pos.mpr h1
      nlinarith [sq_nonneg (x0 + x1), sq_nonneg x0]

/-- **Proposition 2.3 right-translation counterexample (line 277)**:
for `A = diag(4, 1)`, `B = I_2`, and `X = [[5, 4], [4, 5]]` in `𝒫_2`,
`d_R(A ∘ X, B ∘ X) ≠ d_R(A, B)`. -/
theorem erratum_prop2_3_right_translation_counterexample :
    let A : TauCeti.PosDefMatrix 2 := mkPosDef erratumMatA_raw erratumMatA_posDef
    let B : TauCeti.PosDefMatrix 2 := posDefOne 2
    let X : TauCeti.PosDefMatrix 2 := mkPosDef erratumMatX_raw erratumMatX_posDef
    riemannianDist (coneConv A X) (coneConv B X) ≠ riemannianDist A B := by
  intro A B X heq
  have hsqrtA_raw : (mat2 2 0 0 1).PosDef := by
    refine fin2_posDef_of_symm_quad _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [mat2])
      fun x0 x1 hx01 ↦ ?_
    norm_num [mat2]
    rcases hx01 with h0 | h1
    · have : 0 < x0 * x0 := mul_self_pos.mpr h0; nlinarith [sq_nonneg x1]
    · have : 0 < x1 * x1 := mul_self_pos.mpr h1; nlinarith [sq_nonneg x0]
  have hsqrtA : posDefSqrt A = mkPosDef (mat2 2 0 0 1) hsqrtA_raw := by
    refine (posDefSqrt_unique (A := A) (B := mkPosDef (mat2 2 0 0 1) hsqrtA_raw) ?_).symm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, erratumMatA_raw, mat2, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hAX_val : (coneConv A X : Matrix (Fin 2) (Fin 2) ℝ) = mat2 20 8 8 5 := by
    rw [coe_coneConv, hsqrtA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, erratumMatX_raw, mat2, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hBX_val : (coneConv B X : Matrix (Fin 2) (Fin 2) ℝ) = mat2 5 4 4 5 := by
    rw [coneConv_posDefOne_left X]; simp [X, erratumMatX_raw]
  let M2 := relPosDef (coneConv A X) (coneConv B X)
  have hd1_sq : (riemannianDist A B) ^ 2 = (Real.log 4) ^ 2 := by
    rw [riemannianDist_comm A B, show B = posDefOne 2 from rfl, riemannianDist_posDefOne_left,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
    set l0 := A.2.1.eigenvalues 0
    set l1 := A.2.1.eigenvalues 1
    have hprod : l0 * l1 = 4 := by
      have h := A.2.1.det_eq_prod_eigenvalues
      simp only [Fin.prod_univ_two, RCLike.ofReal_real_eq_id, id_eq] at h
      have hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det = 4 := by
        simp [A, erratumMatA_raw, mat2, Matrix.det_fin_two]
      linarith
    have hsum : l0 + l1 = 5 := by
      have h := A.2.1.trace_eq_sum_eigenvalues
      simp only [Fin.sum_univ_two, RCLike.ofReal_real_eq_id, id_eq] at h
      have htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace = 5 := by
        simp [A, erratumMatA_raw, mat2, Matrix.trace, Fin.sum_univ_two]; norm_num
      linarith
    have hquad : (l0 - 4) * (l0 - 1) = 0 := by
      have hl1 : l1 = 5 - l0 := by linarith
      rw [hl1] at hprod
      linarith [show (l0 - 4) * (l0 - 1) = -(l0 * (5 - l0) - 4) by ring]
    rcases mul_eq_zero.mp hquad with h4 | h1
    · have r0 : l0 = 4 := sub_eq_zero.mp h4
      have r1 : l1 = 1 := by linarith
      rw [r0, r1, Real.log_one]; ring
    · have r0 : l0 = 1 := sub_eq_zero.mp h1
      have r1 : l1 = 4 := by linarith
      rw [r0, r1, Real.log_one]; ring
  have hM2_det : (M2 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 / 4 := by
    have hAX_det : (coneConv A X : Matrix (Fin 2) (Fin 2) ℝ).det = 36 := by
      rw [hAX_val, Matrix.det_fin_two]; simp [mat2]; norm_num
    have hBX_det : (coneConv B X : Matrix (Fin 2) (Fin 2) ℝ).det = 9 := by
      rw [hBX_val, Matrix.det_fin_two]; simp [mat2]; norm_num
    have hS2_det : (posDefSqrt (posDefInv (coneConv A X)) : Matrix (Fin 2) (Fin 2) ℝ).det ^ 2 =
        1 / 36 := by
      rw [sq, ← Matrix.det_mul, posDefSqrt_mul_self, coe_posDefInv, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv, hAX_det]; norm_num
    dsimp only [M2]
    rw [relPosDef_eq (coneConv A X) (coneConv B X), coe_coneConv]
    simp only [Matrix.det_mul]
    nlinarith [hS2_det, hBX_det]
  have hM2_tr : (M2 : Matrix (Fin 2) (Fin 2) ℝ).trace = 61 / 36 := by
    have hM2_eq : M2 = coneConv (posDefInv (coneConv A X)) (coneConv B X) :=
      relPosDef_eq (coneConv A X) (coneConv B X)
    rw [hM2_eq, coe_coneConv]
    calc
      ((posDefSqrt (posDefInv (coneConv A X)) : Matrix (Fin 2) (Fin 2) ℝ) *
          (coneConv B X : Matrix (Fin 2) (Fin 2) ℝ) *
          (posDefSqrt (posDefInv (coneConv A X)) : Matrix (Fin 2) (Fin 2) ℝ)).trace
        = (((posDefSqrt (posDefInv (coneConv A X)) : Matrix (Fin 2) (Fin 2) ℝ) *
            (posDefSqrt (posDefInv (coneConv A X)) : Matrix (Fin 2) (Fin 2) ℝ)) *
            (coneConv B X : Matrix (Fin 2) (Fin 2) ℝ)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = ((coneConv A X : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
            (coneConv B X : Matrix (Fin 2) (Fin 2) ℝ)).trace := by
          rw [posDefSqrt_mul_self, coe_posDefInv]
      _ = 61 / 36 := by
          have hAX_inv : (coneConv A X : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
              mat2 (5 / 36) (-8 / 36) (-8 / 36) (20 / 36) := by
            refine Matrix.inv_eq_right_inv ?_
            rw [hAX_val]
            ext i j
            fin_cases i <;> fin_cases j <;>
              (simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
          rw [hAX_inv, hBX_val]
          simp [mat2, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]
          norm_num
  have hd2_sq : (riemannianDist (coneConv A X) (coneConv B X)) ^ 2 = (Real.log 4) ^ 2 := by
    rw [heq, hd1_sq]
  rw [riemannianDist_eq_sqrt_sum_log_eigenvalues,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two] at hd2_sq
  set m0 := M2.2.1.eigenvalues 0
  set m1 := M2.2.1.eigenvalues 1
  have hm0 : 0 < m0 := M2.2.eigenvalues_pos 0
  have hm1 : 0 < m1 := M2.2.eigenvalues_pos 1
  have hm_prod : m0 * m1 = 1 / 4 := by
    have h := M2.2.1.det_eq_prod_eigenvalues
    simp only [Fin.prod_univ_two, RCLike.ofReal_real_eq_id, id_eq] at h
    linarith
  have hm_sum : m0 + m1 = 61 / 36 := by
    have h := M2.2.1.trace_eq_sum_eigenvalues
    simp only [Fin.sum_univ_two, RCLike.ofReal_real_eq_id, id_eq] at h
    linarith
  have hlog_sum : Real.log m0 + Real.log m1 = -Real.log 4 := by
    rw [← Real.log_mul hm0.ne' hm1.ne', hm_prod, Real.log_div one_ne_zero (by norm_num),
      Real.log_one, zero_sub]
  have hlog_prod_zero : Real.log m0 * Real.log m1 = 0 := by
    have hsq_eq : (Real.log m0 + Real.log m1) ^ 2 =
        Real.log m0 ^ 2 + Real.log m1 ^ 2 + 2 * (Real.log m0 * Real.log m1) := by ring
    rw [hlog_sum, hd2_sq, neg_sq] at hsq_eq
    linarith
  rcases mul_eq_zero.mp hlog_prod_zero with h0 | h1
  · have hm0_eq : m0 = 1 := (Real.log_eq_zero.mp h0).resolve_left hm0.ne' |>.resolve_right
      (by linarith)
    rw [hm0_eq] at hm_prod hm_sum
    linarith
  · have hm1_eq : m1 = 1 := (Real.log_eq_zero.mp h1).resolve_left hm1.ne' |>.resolve_right
      (by linarith)
    rw [hm1_eq] at hm_prod hm_sum
    linarith

section StochasticErratum

local instance instCompactSpaceOrthogonalGroupFin2 :
    CompactSpace (Matrix.orthogonalGroup (Fin 2) ℝ) := by
  let _ : TopologicalSpace (Matrix (Fin 2) (Fin 2) ℝ) := Pi.topologicalSpace
  refine ⟨(@Topology.IsEmbedding.subtypeVal (Matrix (Fin 2) (Fin 2) ℝ) _
    (· ∈ Matrix.orthogonalGroup (Fin 2) ℝ)).isCompact_iff.mpr ?_⟩
  have hclosed :
      IsClosed (Matrix.orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
    have heq : (Matrix.orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) =
        {M | M * Mᵀ = 1} ∩ {M | Mᵀ * M = 1} := by
      ext M
      exact ⟨fun h ↦ ⟨(Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp h,
        (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp h⟩,
        fun h ↦ (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mpr h.1⟩
    have : T2Space (Matrix (Fin 2) (Fin 2) ℝ) :=
      @Pi.t2Space _ _ _ fun _ ↦ @Pi.t2Space _ _ _ fun _ ↦ inferInstance
    rw [heq]
    exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose)
      continuous_const).inter
      (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const)
  have hbox : IsCompact
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  rw [Set.image_univ, Subtype.range_coe_subtype]
  refine hbox.of_isClosed_subset hclosed fun (M : Matrix (Fin 2) (Fin 2) ℝ) hM i _ j _ ↦ ?_
  have hrow : (M * Mᵀ) i i = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hM, Matrix.one_apply_eq]
  have hsum : ∑ r : Fin 2, M i r * M i r = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hrow
  have hsq_le : M i j ^ 2 ≤ 1 := by
    calc M i j ^ 2 = M i j * M i j := sq (M i j)
      _ ≤ ∑ r : Fin 2, M i r * M i r := Finset.single_le_sum
          (fun r _ ↦ mul_self_nonneg (M i r)) (Finset.mem_univ j)
      _ = 1 := hsum
  exact abs_le.mp (by nlinarith [abs_nonneg (M i j), sq_abs (M i j)])

local instance instIsTopologicalGroupOrthogonalGroupFin2 :
    IsTopologicalGroup (Matrix.orthogonalGroup (Fin 2) ℝ) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    have heq : (fun k : Matrix.orthogonalGroup (Fin 2) ℝ ↦
        ((k⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) =
        Matrix.transpose ∘ Subtype.val := funext coe_inv_orthogonalGroup
    change Continuous (fun k : Matrix.orthogonalGroup (Fin 2) ℝ ↦
      ((k⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
    rw [heq]
    exact continuous_subtype_val.matrix_transpose

private lemma continuous_orthConj_group (M : TauCeti.PosDefMatrix 2) :
    Continuous (fun k : Matrix.orthogonalGroup (Fin 2) ℝ ↦ orthConj k M) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have h : Continuous (fun k : Matrix.orthogonalGroup (Fin 2) ℝ ↦
      (k : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ) *
        (k : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) :=
    (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.matrix_transpose
  simpa only [coe_orthConj] using h

private lemma measurable_orthConj_group (M : TauCeti.PosDefMatrix 2) :
    Measurable (fun k : Matrix.orthogonalGroup (Fin 2) ℝ ↦ orthConj k M) := by
  refine measurableEmbedding_posDefVal.measurable_comp_iff.mp ?_
  have heq : (posDefVal ∘ fun k : Matrix.orthogonalGroup (Fin 2) ℝ ↦ orthConj k M) =
      fun k : Matrix.orthogonalGroup (Fin 2) ℝ ↦
        (k : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ) *
          (k : Matrix (Fin 2) (Fin 2) ℝ)ᵀ :=
    funext fun k ↦ coe_orthConj k M
  rw [heq]
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum _ fun r _ ↦ Measurable.mul ?_ ?_
  · refine Finset.measurable_sum _ fun s _ ↦ Measurable.mul ?_ measurable_const
    exact (measurable_pi_apply s).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  · exact (measurable_pi_apply r).comp ((measurable_pi_apply j).comp measurable_subtype_coe)

/-- **Proposition 2.3 stochastic counterexample (right-translation invariance, line 277)**:
there exist a probability space `(Ω, P)` and mutually independent, orthogonally invariant random
matrices `A, B, X : Ω → 𝒫_2` (taking `A` and `X` to be independent Haar-random orthogonal orbits
of `diag(4, 1)` and `[[5, 4], [4, 5]]` and `B = I_2`) such that
`d_R(A ∘ X, B ∘ X)` and `d_R(A, B)` do not have the same distribution. -/
theorem erratum_prop2_3_right_translation_stochastic_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A B X : Ω → TauCeti.PosDefMatrix 2),
      Measurable A ∧ Measurable B ∧ Measurable X ∧
      iIndepFun ![A, B, X] P ∧
      IsOrthogonallyInvariant P A ∧
      IsOrthogonallyInvariant P B ∧
      IsOrthogonallyInvariant P X ∧
      ¬ IdentDistrib (fun ω ↦ riemannianDist (coneConv (A ω) (X ω)) (coneConv (B ω) (X ω)))
        (fun ω ↦ riemannianDist (A ω) (B ω)) P P := by
  let G := Matrix.orthogonalGroup (Fin 2) ℝ
  let K₀ : TopologicalSpace.PositiveCompacts G :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by simp }
  let γ : Measure G := Measure.haarMeasure K₀
  have hγ_prob : IsProbabilityMeasure γ := ⟨Measure.haarMeasure_self⟩
  have hγ_haar : γ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K₀
  let P : Measure (G × G) := γ.prod γ
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let A₀ : TauCeti.PosDefMatrix 2 := mkPosDef erratumMatA_raw erratumMatA_posDef
  let B₀ : TauCeti.PosDefMatrix 2 := posDefOne 2
  let X₀ : TauCeti.PosDefMatrix 2 := mkPosDef erratumMatX_raw erratumMatX_posDef
  let A : G × G → TauCeti.PosDefMatrix 2 := fun ω ↦ orthConj ω.1 A₀
  let B : G × G → TauCeti.PosDefMatrix 2 := fun _ ↦ B₀
  let X : G × G → TauCeti.PosDefMatrix 2 := fun ω ↦ orthConj ω.2 X₀
  have hA_cont : Continuous A := (continuous_orthConj_group A₀).comp continuous_fst
  have hX_cont : Continuous X := (continuous_orthConj_group X₀).comp continuous_snd
  have hA_meas : Measurable A := (measurable_orthConj_group A₀).comp measurable_fst
  have hB_meas : Measurable B := measurable_const
  have hX_meas : Measurable X := (measurable_orthConj_group X₀).comp measurable_snd
  have hindep : iIndepFun ![A, B, X] P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _hsets
    by_cases hB_fail : (1 : Fin 3) ∈ S ∧ B₀ ∉ sets 1
    · have hinter : (⋂ i ∈ S, ![A, B, X] i ⁻¹' sets i) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω ↦ hB_fail.2 ?_
        exact Set.mem_iInter₂.mp hω 1 hB_fail.1
      have hB_empty : B ⁻¹' sets 1 = ∅ := by ext ω; simp [B, hB_fail.2]
      rw [hinter, measure_empty]
      symm
      refine Finset.prod_eq_zero hB_fail.1 ?_
      simp [Matrix.cons_val_one, hB_empty]
    · have hB_ok : (1 : Fin 3) ∈ S → B₀ ∈ sets 1 := fun h1 ↦ by_contra fun hn ↦ hB_fail ⟨h1, hn⟩
      let U₀ : Set G := if (0 : Fin 3) ∈ S then (fun k : G ↦ orthConj k A₀) ⁻¹' sets 0
        else Set.univ
      let U₂ : Set G := if (2 : Fin 3) ∈ S then (fun k : G ↦ orthConj k X₀) ⁻¹' sets 2
        else Set.univ
      have hinter : (⋂ i ∈ S, ![A, B, X] i ⁻¹' sets i) = U₀ ×ˢ U₂ := by
        ext ⟨k₁, k₂⟩
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, U₀, U₂]
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · split_ifs with h0
            · exact h 0 h0
            · trivial
          · split_ifs with h2
            · exact h 2 h2
            · trivial
        · rintro ⟨hk₁, hk₂⟩ i hi
          fin_cases i
          · by_cases h0 : (0 : Fin 3) ∈ S
            · simp only [h0, ↓reduceIte] at hk₁; exact hk₁
            · exact absurd hi h0
          · exact hB_ok hi
          · by_cases h2 : (2 : Fin 3) ∈ S
            · simp only [h2, ↓reduceIte] at hk₂; exact hk₂
            · exact absurd hi h2
      have h0 : P (A ⁻¹' sets 0) = γ ((fun k : G ↦ orthConj k A₀) ⁻¹' sets 0) := by
        rw [show A ⁻¹' sets 0 = ((fun k : G ↦ orthConj k A₀) ⁻¹' sets 0) ×ˢ Set.univ by
          ext ⟨_, _⟩; simp [A], Measure.prod_prod, measure_univ, mul_one]
      have h2 : P (X ⁻¹' sets 2) = γ ((fun k : G ↦ orthConj k X₀) ⁻¹' sets 2) := by
        rw [show X ⁻¹' sets 2 = Set.univ ×ˢ ((fun k : G ↦ orthConj k X₀) ⁻¹' sets 2) by
          ext ⟨_, _⟩; simp [X], Measure.prod_prod, measure_univ, one_mul]
      have hP0_ite : (if (0 : Fin 3) ∈ S then P (A ⁻¹' sets 0) else 1) = γ U₀ := by
        dsimp only [U₀]; split_ifs <;> simp [h0, measure_univ]
      have hP1 : (if (1 : Fin 3) ∈ S then P (B ⁻¹' sets 1) else 1) = 1 := by
        split_ifs with h1
        · rw [show B ⁻¹' sets 1 = Set.univ by ext _; simp [B, hB_ok h1], measure_univ]
        · rfl
      have hP2_ite : (if (2 : Fin 3) ∈ S then P (X ⁻¹' sets 2) else 1) = γ U₂ := by
        dsimp only [U₂]; split_ifs <;> simp [h2, measure_univ]
      have hprod_S : ∏ i ∈ S, P (![A, B, X] i ⁻¹' sets i) =
          ∏ i : Fin 3, if i ∈ S then P (![A, B, X] i ⁻¹' sets i) else 1 := by
        rw [← Finset.prod_filter]
        exact Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl
      have h0_val : ![A, B, X] (0 : Fin 3) = A := rfl
      have h1_val : ![A, B, X] (1 : Fin 3) = B := rfl
      have h2_val : ![A, B, X] (2 : Fin 3) = X := rfl
      rw [hinter, Measure.prod_prod, hprod_S, Fin.prod_univ_three,
        h0_val, h1_val, h2_val, hP0_ite, hP1, hP2_ite, mul_one]
  have hA_inv : IsOrthogonallyInvariant P A := by
    intro k
    have hmp : MeasurePreserving (Prod.map (k * ·) id) P P :=
      (measurePreserving_mul_left γ k).prod (MeasurePreserving.id γ)
    rw [show (fun ω : G × G ↦ orthConj k (A ω)) = A ∘ Prod.map (k * ·) id from
      funext fun ⟨k₁, _⟩ ↦ (orthConj_mul k k₁ A₀).symm]
    exact ⟨hA_meas.aemeasurable, (hA_meas.comp hmp.measurable).aemeasurable,
      by rw [← Measure.map_map hA_meas hmp.measurable, hmp.map_eq]⟩
  have hB_inv : IsOrthogonallyInvariant P B := fun k ↦ by
    rw [show (fun ω : G × G ↦ orthConj k (B ω)) = B from funext fun _ ↦ orthConj_posDefOne k]
    exact IdentDistrib.refl hB_meas.aemeasurable
  have hX_inv : IsOrthogonallyInvariant P X := by
    intro k
    have hmp : MeasurePreserving (Prod.map id (k * ·)) P P :=
      (MeasurePreserving.id γ).prod (measurePreserving_mul_left γ k)
    rw [show (fun ω : G × G ↦ orthConj k (X ω)) = X ∘ Prod.map id (k * ·) from
      funext fun ⟨_, k₂⟩ ↦ (orthConj_mul k k₂ X₀).symm]
    exact ⟨hX_meas.aemeasurable, (hX_meas.comp hmp.measurable).aemeasurable,
      by rw [← Measure.map_map hX_meas hmp.measurable, hmp.map_eq]⟩
  refine ⟨G × G, inferInstance, P, hP_prob, A, B, X, hA_meas, hB_meas, hX_meas, hindep,
    hA_inv, hB_inv, hX_inv, ?_⟩
  let f : G × G → ℝ := fun ω ↦ riemannianDist (coneConv (A ω) (X ω)) (coneConv (B ω) (X ω))
  let g : G × G → ℝ := fun ω ↦ riemannianDist (A ω) (B ω)
  have hBX_eq : (fun ω : G × G ↦ coneConv (B ω) (X ω)) = X :=
    funext fun ω ↦ coneConv_posDefOne_left (X ω)
  have hf_cont : Continuous f := by
    have hAX_cont : Continuous (fun ω : G × G ↦ coneConv (A ω) (X ω)) := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have hmat_eq : (fun ω : G × G ↦ (coneConv (A ω) (X ω) : Matrix (Fin 2) (Fin 2) ℝ)) =
          fun ω ↦ (orthConj ω.1 (posDefSqrt A₀) : Matrix (Fin 2) (Fin 2) ℝ) *
            (X ω : Matrix (Fin 2) (Fin 2) ℝ) *
            (orthConj ω.1 (posDefSqrt A₀) : Matrix (Fin 2) (Fin 2) ℝ) := by
        funext ω; simp only [coe_coneConv, A, posDefSqrt_orthConj]
      rw [hmat_eq]
      have hS_cont : Continuous (fun ω : G × G ↦
          (orthConj ω.1 (posDefSqrt A₀) : Matrix (Fin 2) (Fin 2) ℝ)) :=
        continuous_posDefVal.comp
          ((continuous_orthConj_group (posDefSqrt A₀)).comp continuous_fst)
      exact (hS_cont.mul (continuous_posDefVal.comp hX_cont)).mul hS_cont
    exact continuous_riemannianDist.comp (hAX_cont.prodMk (by simpa only [hBX_eq] using hX_cont))
  have hf_meas : Measurable f :=
    measurable_riemannianDist.comp ((measurable_coneConv.comp (hA_meas.prodMk hX_meas)).prodMk
      (measurable_coneConv.comp (hB_meas.prodMk hX_meas)))
  have hg_const : ∀ ω : G × G, g ω = riemannianDist A₀ B₀ := fun ω ↦ by
    calc riemannianDist (A ω) (B ω)
        = riemannianDist (orthConj ω.1 A₀) (orthConj ω.1 B₀) := by simp [A, B, B₀]
      _ = riemannianDist A₀ B₀ := riemannianDist_orthConj ω.1 A₀ B₀
  have hg_meas : Measurable g := by
    have hg_eq : g = fun _ ↦ riemannianDist A₀ B₀ := funext hg_const
    rw [hg_eq]
    exact measurable_const
  intro hid
  let V : Set ℝ := {r : ℝ | r ≠ riemannianDist A₀ B₀}
  have hV_open : IsOpen V := isOpen_ne
  let U : Set (G × G) := f ⁻¹' V
  have hU_open : IsOpen U := hV_open.preimage hf_cont
  have h11 : (1, 1) ∈ U := by
    change riemannianDist (coneConv (orthConj 1 A₀) (orthConj 1 X₀))
      (coneConv B₀ (orthConj 1 X₀)) ≠ riemannianDist A₀ B₀
    simp only [orthConj_one]
    exact erratum_prop2_3_right_translation_counterexample
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, h1U₁, h1U₂, hsub⟩ := isOpen_prod_iff.mp hU_open 1 1 h11
  have hγ₁ : 0 < γ U₁ := hU₁_open.measure_pos γ ⟨1, h1U₁⟩
  have hγ₂ : 0 < γ U₂ := hU₂_open.measure_pos γ ⟨1, h1U₂⟩
  have hP_pos : 0 < P U := by
    calc (0 : ENNReal) < γ U₁ * γ U₂ := ENNReal.mul_pos hγ₁.ne' hγ₂.ne'
      _ = P (U₁ ×ˢ U₂) := (Measure.prod_prod U₁ U₂).symm
      _ ≤ P U := measure_mono hsub
  have hg_empty : g ⁻¹' V = ∅ := by ext ω; simp [V, hg_const ω]
  have heq_map := congrArg (fun μ : Measure ℝ ↦ μ V) hid.map_eq
  rw [Measure.map_apply hf_meas hV_open.measurableSet,
    Measure.map_apply hg_meas hV_open.measurableSet,
    hg_empty, measure_empty] at heq_map
  exact absurd heq_map hP_pos.ne'

end StochasticErratum

/-- Geometric probability measure `P({n}) = 2^{-(n+1)}` on `ℕ` for the Appendix A counterexample. -/
def erratumGeomMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac n

/-- `erratumGeomMeasure` is a probability measure on `ℕ`. -/
theorem erratumGeomMeasure_isProb : IsProbabilityMeasure erratumGeomMeasure := by
  refine ⟨?_⟩
  rw [erratumGeomMeasure, Measure.sum_apply_of_countable]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  have hsum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum]
  have hval : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
    have h0 : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    simp only [pow_succ', tsum_mul_left, h0]
    norm_num
  rw [hval, ENNReal.ofReal_one]

private def erratumTailSeries : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * Real.exp (-(2 : ℝ) ^ (n + 2))

private theorem erratumTailSeries_bounds : 0 < erratumTailSeries ∧ erratumTailSeries < 1 / 2 := by
  have hsum_dom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h ↦ Nat.succ.inj (Nat.succ.inj h))
  have hsum_tail :
      Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2) * Real.exp (-(2 : ℝ) ^ (n + 2))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_dom
    have hexp_le : Real.exp (-(2 : ℝ) ^ (n + 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) by positivity]
  have hpos : 0 < erratumTailSeries := by
    dsimp only [erratumTailSeries]
    refine Summable.tsum_pos hsum_tail (fun _ ↦ by positivity) 0 ?_
    positivity
  have hlt : erratumTailSeries < 1 / 2 := by
    have hlt_dom : erratumTailSeries < ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) := by
      refine Summable.tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_ hsum_tail hsum_dom
      · have hexp_le : Real.exp (-(2 : ℝ) ^ (n + 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) by positivity]
      · have hexp_lt : Real.exp (-(2 : ℝ) ^ (0 + 2)) < 1 :=
          Real.exp_lt_one_iff.mpr (by norm_num)
        norm_num at hexp_lt ⊢
    have hgeom : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) = 1 / 2 := by
      have h0 : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      have hpow : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
        intro n
        ring
      simp only [hpow, tsum_mul_left, h0]
      norm_num
    linarith
  exact ⟨hpos, hlt⟩

private def erratum1DVal : ℕ → ℝ
  | 0 => 2 * (1 - erratumTailSeries)
  | n + 1 => Real.exp (-(2 : ℝ) ^ (n + 2))

private theorem erratum1DVal_pos (n : ℕ) : 0 < erratum1DVal n := by
  cases n with
  | zero =>
    have := erratumTailSeries_bounds.2
    simp only [erratum1DVal]
    linarith
  | succ n =>
    simp only [erratum1DVal]
    exact Real.exp_pos _

/-- Explicit `1 × 1` positive definite random matrix on `(ℕ, erratumGeomMeasure)` with unit mean
and infinite expected Riemannian distance from `I_1`. -/
def erratum1DWalk (n : ℕ) : TauCeti.PosDefMatrix 1 :=
  mkPosDef (Matrix.of fun _ _ ↦ erratum1DVal n) (by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      simp
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (Finsupp.ext fun i ↦ by fin_cases i; exact h)
      rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
      have hinner : ∀ i : Fin 1, (x.sum fun j xj ↦ star (x i) *
          (Matrix.of fun _ _ ↦ erratum1DVal n) i j * xj) =
          x i * erratum1DVal n * x 0 := by
        intro i
        rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
        simp
      simp only [hinner, Fin.sum_univ_one]
      have hpos2 : 0 < x 0 * x 0 * erratum1DVal n :=
        mul_pos (mul_self_pos.mpr hx0) (erratum1DVal_pos n)
      linarith [show x 0 * erratum1DVal n * x 0 = x 0 * x 0 * erratum1DVal n by ring])

/-- **Erratum 2 counterexample (Proposition A.1 unbounded logarithmic moments, lines 1004 & 1018)**:
there exists an orthogonally invariant `1 × 1` positive definite random matrix `X_0` with
`E[X_0] = I_1` such that `E[d_R(I_1, X_0)] = +∞` (so `M_n` and `U_n` fail to be integrable). -/
theorem erratum_propA1_unbounded_log_moment_counterexample :
    let : IsProbabilityMeasure erratumGeomMeasure := erratumGeomMeasure_isProb
    IsOrthogonallyInvariant erratumGeomMeasure erratum1DWalk ∧
    expectedMatrix erratumGeomMeasure erratum1DWalk = 1 ∧
    ¬ Integrable (fun n : ℕ ↦ riemannianDist (posDefOne 1) (erratum1DWalk n))
      erratumGeomMeasure := by
  let : IsProbabilityMeasure erratumGeomMeasure := erratumGeomMeasure_isProb
  have horth_inv : IsOrthogonallyInvariant erratumGeomMeasure erratum1DWalk := by
    intro k
    have horth_eq : (fun n : ℕ ↦ orthConj k (erratum1DWalk n)) = erratum1DWalk := by
      funext n
      apply posDefMatrix_ext
      ext i j
      fin_cases i; fin_cases j
      have hk := Unitary.mem_iff.mp k.2
      have hk1 : (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
        have h := congrFun (congrFun hk.1 0) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_one] using h
      simp only [coe_orthConj, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
      calc
        (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (erratum1DWalk n : Matrix (Fin 1) (Fin 1) ℝ) 0 0 *
            (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0
          = ((k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0) *
              (erratum1DWalk n : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by ring
        _ = (erratum1DWalk n : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by rw [hk1, one_mul]
    rw [horth_eq]
    exact IdentDistrib.refl (Measurable.of_discrete (f := erratum1DWalk)).aemeasurable
  refine ⟨horth_inv, ?_, ?_⟩
  · have h_entry : ∀ n : ℕ, (erratum1DWalk n : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = erratum1DVal n :=
      fun n ↦ congrFun (congrFun (coe_mkPosDef (Matrix.of fun _ _ ↦ erratum1DVal n) _) 0) 0
    have hsum_all : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * erratum1DVal n) := by
      have hsum_dom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ)) :=
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (fun _ _ h ↦ Nat.succ.inj h)).mul_right 2
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity)
        (erratum1DVal_pos n).le) (fun n ↦ ?_) hsum_dom
      cases n with
      | zero =>
        have hbound := erratumTailSeries_bounds.1
        simp only [erratum1DVal]
        nlinarith
      | succ n =>
        have hexp_le : Real.exp (-(2 : ℝ) ^ (n + 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        simp only [erratum1DVal]
        nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1 + 1) by positivity]
    have hsum_bochner : Summable (fun n : ℕ ↦
        ∫ x : ℕ, ‖erratum1DVal x‖ ∂
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac n)) := by
      convert hsum_all using 1
      ext n
      simp only [integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _),
        Real.norm_eq_abs, abs_of_pos (erratum1DVal_pos n), smul_eq_mul]
    ext i j
    fin_cases i; fin_cases j
    simp only [expectedMatrix_apply, Matrix.one_apply_eq]
    have hint_eq : (∫ ω : ℕ, (erratum1DWalk ω : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ∂erratumGeomMeasure) =
        ∫ n : ℕ, erratum1DVal n ∂erratumGeomMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall h_entry)
    change (∫ ω : ℕ, (erratum1DWalk ω : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ∂erratumGeomMeasure) = 1
    rw [hint_eq, erratumGeomMeasure, integral_sum_measure]
    · simp only [integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _), smul_eq_mul]
      rw [Summable.tsum_eq_zero_add hsum_all]
      simp only [erratum1DVal, zero_add, pow_one]
      change 1 / 2 * (2 * (1 - erratumTailSeries)) + erratumTailSeries = 1
      ring
    · exact integrable_sum_measure
        (fun n ↦ (integrable_dirac (a := n) (f := erratum1DVal) eNorm_lt_top).smul_measure
          ENNReal.ofReal_ne_top)
        hsum_bochner
  · intro hint
    have h_entry : ∀ n : ℕ, (erratum1DWalk n : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = erratum1DVal n :=
      fun n ↦ congrFun (congrFun (coe_mkPosDef (Matrix.of fun _ _ ↦ erratum1DVal n) _) 0) 0
    have hdist_val : ∀ n : ℕ,
        riemannianDist (posDefOne 1) (erratum1DWalk n) = |Real.log (erratum1DVal n)| := by
      intro n
      rw [riemannianDist_posDefOne_left, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      congr 1
      have hdet := (erratum1DWalk n).2.1.det_eq_prod_eigenvalues
      simp only [Fin.prod_univ_one, RCLike.ofReal_real_eq_id, id_eq, Matrix.det_fin_one] at hdet
      rw [← h_entry n, hdet]
    have h_hasFinite := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm, erratumGeomMeasure, lintegral_sum_measure] at h_hasFinite
    have h_term_ge : ∀ n : ℕ, (1 : ENNReal) ≤
        ∫⁻ x : ℕ, ‖riemannianDist (posDefOne 1) (erratum1DWalk x)‖ₑ ∂
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)) • Measure.dirac (n + 1)) := by
      intro n
      simp only [lintegral_smul_measure, lintegral_dirac, hdist_val, erratum1DVal,
        Real.log_exp, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 2)),
        Real.eNorm_eq_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 2)), smul_eq_mul]
      rw [← ENNReal.ofReal_mul (by positivity)]
      have hmul : (1 / 2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (n + 2) = 1 := by
        rw [← mul_pow]
        norm_num
      rw [hmul, ENNReal.ofReal_one]
    have h_top : (∑' n : ℕ, ∫⁻ x : ℕ, ‖riemannianDist (posDefOne 1) (erratum1DWalk x)‖ₑ ∂
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac n)) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [ENNReal.tsum_eq_iSup_nat, ← ENNReal.iSup_natCast]
      refine iSup_le fun N ↦ ?_
      have hN : (N : ENNReal) ≤ ∑ n ∈ Finset.range (N + 1),
          ∫⁻ x : ℕ, ‖riemannianDist (posDefOne 1) (erratum1DWalk x)‖ₑ ∂
            (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac n) := by
        calc
          (N : ENNReal) = ∑ _n ∈ Finset.range N, (1 : ENNReal) := by simp
          _ ≤ ∑ n ∈ Finset.range N,
                ∫⁻ x : ℕ, ‖riemannianDist (posDefOne 1) (erratum1DWalk x)‖ₑ ∂
                  (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)) • Measure.dirac (n + 1)) :=
              Finset.sum_le_sum fun n _ ↦ h_term_ge n
          _ ≤ (∑ n ∈ Finset.range N,
                ∫⁻ x : ℕ, ‖riemannianDist (posDefOne 1) (erratum1DWalk x)‖ₑ ∂
                  (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)) • Measure.dirac (n + 1))) +
              (∫⁻ x : ℕ, ‖riemannianDist (posDefOne 1) (erratum1DWalk x)‖ₑ ∂
                (ENNReal.ofReal ((1 / 2 : ℝ) ^ 1) • Measure.dirac 0)) :=
              le_self_add
          _ = ∑ n ∈ Finset.range (N + 1),
                ∫⁻ x : ℕ, ‖riemannianDist (posDefOne 1) (erratum1DWalk x)‖ₑ ∂
                  (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac n) := by
              rw [Finset.sum_range_succ']
      exact hN.trans (le_iSup (fun k ↦ ∑ n ∈ Finset.range k,
        ∫⁻ x : ℕ, ‖riemannianDist (posDefOne 1) (erratum1DWalk x)‖ₑ ∂
          (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac n)) (N + 1))
    simp only [Real.eNorm_eq_ofReal (riemannianDist_nonneg _ _)] at h_top
    simp only [Real.norm_eq_abs, abs_of_nonneg (riemannianDist_nonneg _ _)] at h_hasFinite
    exact absurd h_top h_hasFinite.ne

end Papers.arxiv_2206_10138
