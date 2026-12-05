module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James G Ronan, "Markov Kernels in Optimal
   Transport via Extending c-Cyclic Monotonicity", arXiv:2210.03776 (v1),
   https://arxiv.org/abs/2210.03776. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03776.OneDimOT
public import Papers.arxiv_2210_03776.SignedOptimalTransport

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# One-Dimensional Signed Optimal Transport

This module formalizes Subsection 5.3 ("One-Dimensional Signed Optimal Transport",
`main.tex` lines 741–820) of James G. Ronan, *Markov Kernels in Optimal Transport via Extending
$c$-Cyclic Monotonicity* (`arXiv:2210.03776v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_03776.SignaturePartition` and
  `Papers.arxiv_2210_03776.HasFiniteSignature` — finite-length alternating signature partitions
  (Definition 5.2) together with their net-integral, total-variation, and cumulative ray
  identities.
* `finiteMonotoneCoupling_compl_halfOpenBlockUnion_eq_zero_of_same_signature` and
  `support_finiteMonotoneCoupling_subset_closedBlockUnion_of_same_signature` — Lemma 5.2
  (`lem:signedmeasuremonotonestructure`): block concentration and closed-block support inclusion
  for the monotone coupling between total-variation measures of signed measures sharing a
  signature.
* `condKernel_finiteMonotoneCoupling_sends_signedMeasure_of_same_signature`,
  `isOptimalSignedCouplingOn_of_same_signature`, and
  `areConnectedByOptimalTransportKernelOn_of_same_signature` — Theorem 5.4
  (`thm:signedcouplingskernel`): for any nonnegative convex difference cost $c(x, y) = h(y - x)$,
  the conditional kernel of the monotone coupling between $\|a\|$ and $\|b\|$ pushes $a$ to $b$
  and defines an optimal signed coupling whenever $a$ and $b$ have the same finite-length
  signature.
* `Papers.arxiv_2210_03776.not_areConnectedByOptimalTransportKernelOn_of_different_signature` —
  Theorem 5.5 (`thm:differentsignatures`): for any strictly convex nonnegative difference cost
  $c(x, y) = h(y - x)$, no optimal transport kernel connects two signed measures on $\mathbb{R}$
  that have equal mass and equal net integral but distinct finite-length signatures.
* `Papers.arxiv_2210_03776.massDestruction_diracKernel_example` — the mass-destruction example
  $K(x, \cdot) = \delta_1$ sending $\chi_{[0, 2]}$ to $2\delta_1$ and
  $a = \chi_{[0, 1]} - \chi_{(1, 2]}$ to $0$ without violating $c$-cyclic monotonicity.

## Source correspondence

* Definition 5.2 and signature properties (lines 743–755) ↔ `SignaturePartition`,
  `HasFiniteSignature`, `SignaturePartition.apply_univ_eq_sum`,
  `SignaturePartition.totalVariation_univ_eq_sum`, `SignaturePartition.apply_Iic_eq_sum`,
  `SignaturePartition.totalVariation_Iic_eq_sum`.
* Lemma 5.2 (`lem:signedmeasuremonotonestructure`, lines 758–763) ↔
  `finiteMonotoneCoupling_compl_halfOpenBlockUnion_eq_zero_of_same_signature`,
  `support_finiteMonotoneCoupling_subset_closedBlockUnion_of_same_signature`.
* Theorem 5.4 (`thm:signedcouplingskernel`, lines 767–788) ↔
  `condKernel_finiteMonotoneCoupling_sends_signedMeasure_of_same_signature`,
  `isOptimalSignedCouplingOn_of_same_signature`,
  `areConnectedByOptimalTransportKernelOn_of_same_signature`.
* Theorem 5.5 (`thm:differentsignatures`, lines 792–809) ↔
  `not_areConnectedByOptimalTransportKernelOn_of_different_signature`.
* Mass-destruction example (lines 813–819) ↔ `massDestruction_diracKernel_example`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2210_03776

/-! ### Definition 5.2: Finite-Length Signature and Signature Properties -/

/-- A finite-length alternating signature decomposition of a nonzero signed measure `a` on `ℝ`
into `n + 1` signature intervals `halfOpenIntervalAt p i` determined by `n` strictly increasing
interior cut points `p : Fin n → ℝ`, with nonzero alternating block masses `z : Fin (n + 1) → ℝ`
such that `a` is purely positive on blocks with `0 < z i` and purely negative on blocks with
`z i < 0`. -/
structure SignaturePartition (a : SignedMeasure ℝ) (n : ℕ) where
  /-- Interior cut points `p_0 < p_1 < ⋯ < p_{n-1}` partitioning `ℝ` into `n + 1` intervals. -/
  p : Fin n → ℝ
  /-- Signature entries `(z_0, …, z_n)` giving the signed mass `a (halfOpenIntervalAt p i)`. -/
  z : Fin (n + 1) → ℝ
  /-- The interior cut points are strictly increasing. -/
  strictMono_cutPoints : StrictMono p
  /-- Every signature interval carries nonzero net mass. -/
  signature_ne_zero : ∀ i : Fin (n + 1), z i ≠ 0
  /-- Adjacent signature entries have strictly opposite signs. -/
  alternating_signs : ∀ j : Fin n, z j.castSucc * z j.succ < 0
  /-- The signed measure of the `i`-th signature interval equals `z i`. -/
  apply_interval_eq : ∀ i : Fin (n + 1), a (halfOpenIntervalAt p i) = z i
  /-- On positive-signature intervals (`0 < z i`), the negative Jordan part vanishes. -/
  negPart_eq_zero_of_pos : ∀ i : Fin (n + 1),
    0 < z i → a.toJordanDecomposition.negPart (halfOpenIntervalAt p i) = 0
  /-- On negative-signature intervals (`z i < 0`), the positive Jordan part vanishes. -/
  posPart_eq_zero_of_neg : ∀ i : Fin (n + 1),
    z i < 0 → a.toJordanDecomposition.posPart (halfOpenIntervalAt p i) = 0

/-- Monotonicity of the cut points of a `SignaturePartition`. -/
theorem SignaturePartition.monotone_cutPoints {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) : Monotone S.p :=
  S.strictMono_cutPoints.monotone

/-- On the `i`-th signature interval, `a⁺` has mass `ENNReal.ofReal |S.z i|` when `0 < S.z i`
and `0` otherwise. -/
theorem SignaturePartition.posPart_interval_eq {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) (i : Fin (n + 1)) :
    a.toJordanDecomposition.posPart (halfOpenIntervalAt S.p i) =
      if 0 < S.z i then ENNReal.ofReal |S.z i| else 0 := by
  have hm := measurableSet_halfOpenIntervalAt S.p i
  have hdiff := a.apply_eq_posPart_real_sub_negPart_real hm
  rw [S.apply_interval_eq i] at hdiff
  rcases lt_trichotomy (S.z i) 0 with hneg | hzero | hpos
  · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (not_lt.2 hneg.le h))]
    exact S.posPart_eq_zero_of_neg i hneg
  · exact False.elim (S.signature_ne_zero i hzero)
  · rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hpos)), abs_of_pos hpos]
    have hneg0 : a.toJordanDecomposition.negPart.real (halfOpenIntervalAt S.p i) = 0 := by
      simp [measureReal_def, S.negPart_eq_zero_of_pos i hpos]
    have hpos_real : a.toJordanDecomposition.posPart.real (halfOpenIntervalAt S.p i) = S.z i := by
      linarith
    rw [← hpos_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- On the `i`-th signature interval, `a⁻` has mass `ENNReal.ofReal |S.z i|` when `S.z i < 0`
and `0` otherwise. -/
theorem SignaturePartition.negPart_interval_eq {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) (i : Fin (n + 1)) :
    a.toJordanDecomposition.negPart (halfOpenIntervalAt S.p i) =
      if S.z i < 0 then ENNReal.ofReal |S.z i| else 0 := by
  have hm := measurableSet_halfOpenIntervalAt S.p i
  have hdiff := a.apply_eq_posPart_real_sub_negPart_real hm
  rw [S.apply_interval_eq i] at hdiff
  rcases lt_trichotomy (S.z i) 0 with hneg | hzero | hpos
  · rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hneg)), abs_of_neg hneg]
    have hpos0 : a.toJordanDecomposition.posPart.real (halfOpenIntervalAt S.p i) = 0 := by
      simp [measureReal_def, S.posPart_eq_zero_of_neg i hneg]
    have hneg_real : a.toJordanDecomposition.negPart.real (halfOpenIntervalAt S.p i) = -S.z i := by
      linarith
    rw [← hneg_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · exact False.elim (S.signature_ne_zero i hzero)
  · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (not_lt.2 hpos.le h))]
    exact S.negPart_eq_zero_of_pos i hpos

/-- Total variation of `a` on the `i`-th signature interval equals `ENNReal.ofReal |S.z i|`. -/
theorem SignaturePartition.totalVariation_interval_eq {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) (i : Fin (n + 1)) :
    a.totalVariation (halfOpenIntervalAt S.p i) = ENNReal.ofReal |S.z i| := by
  rw [SignedMeasure.totalVariation, add_apply, S.posPart_interval_eq i, S.negPart_interval_eq i]
  rcases lt_trichotomy (S.z i) 0 with hneg | hzero | hpos
  · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (not_lt.2 hneg.le h)),
      ite_eq_left_iff.2 (fun h ↦ False.elim (h hneg)), zero_add]
  · exact False.elim (S.signature_ne_zero i hzero)
  · rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hpos)),
      ite_eq_right_iff.2 (fun h ↦ False.elim (not_lt.2 hpos.le h)), add_zero]

/-- Real-valued total variation of `a` on the `i`-th signature interval equals `|S.z i|`. -/
theorem SignaturePartition.totalVariation_real_interval_eq {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) (i : Fin (n + 1)) :
    a.totalVariation.real (halfOpenIntervalAt S.p i) = |S.z i| := by
  rw [measureReal_def, S.totalVariation_interval_eq i, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Signed measure of a finite union of signature intervals indexed by
`s : Finset (Fin (n + 1))`. -/
theorem SignaturePartition.apply_biUnion_eq_sum {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) (s : Finset (Fin (n + 1))) :
    a (⋃ i ∈ s, halfOpenIntervalAt S.p i) = ∑ i ∈ s, S.z i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, VectorMeasure.of_union,
      S.apply_interval_eq i, ih]
    · exact Set.disjoint_iUnion_right.2 fun j ↦ Set.disjoint_iUnion_right.2 fun hj ↦
        pairwise_disjoint_halfOpenIntervalAt S.monotone_cutPoints (fun h ↦ hi (h ▸ hj))
    · exact measurableSet_halfOpenIntervalAt S.p i
    · exact MeasurableSet.biUnion (Finset.countable_toSet s) fun j _ ↦
        measurableSet_halfOpenIntervalAt S.p j

/-- Total variation of a finite union of signature intervals indexed by
`s : Finset (Fin (n + 1))`. -/
theorem SignaturePartition.totalVariation_biUnion_eq_sum {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) (s : Finset (Fin (n + 1))) :
    a.totalVariation (⋃ i ∈ s, halfOpenIntervalAt S.p i) =
      ∑ i ∈ s, ENNReal.ofReal |S.z i| := by
  rw [measure_biUnion_finset
    (fun i _ j _ hij ↦ pairwise_disjoint_halfOpenIntervalAt S.monotone_cutPoints hij)
    (fun i _ ↦ measurableSet_halfOpenIntervalAt S.p i)]
  exact Finset.sum_congr rfl fun i _ ↦ S.totalVariation_interval_eq i

/-- Signature property 1: the net integral `a(ℝ)` equals the sum `∑ i, z_i` of the signature. -/
theorem SignaturePartition.apply_univ_eq_sum {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) :
    a Set.univ = ∑ i : Fin (n + 1), S.z i := by
  have huniv :
      (⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), halfOpenIntervalAt S.p i) = Set.univ := by
    simpa using iUnion_halfOpenIntervalAt S.p
  rw [← huniv, S.apply_biUnion_eq_sum Finset.univ]

/-- Signature property 2 (`ℝ≥0∞` form): total variation mass `‖a‖(ℝ)` equals
`∑ i, ofReal |z_i|`. -/
theorem SignaturePartition.totalVariation_univ_eq_sum {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) :
    a.totalVariation Set.univ = ∑ i : Fin (n + 1), ENNReal.ofReal |S.z i| := by
  have huniv :
      (⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), halfOpenIntervalAt S.p i) = Set.univ := by
    simpa using iUnion_halfOpenIntervalAt S.p
  rw [← huniv, S.totalVariation_biUnion_eq_sum Finset.univ]

/-- Signature property 2 (`ℝ` form): total variation mass `‖a‖.real(ℝ)` equals `∑ i, |z_i|`. -/
theorem SignaturePartition.totalVariation_real_univ_eq_sum {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) :
    a.totalVariation.real Set.univ = ∑ i : Fin (n + 1), |S.z i| := by
  rw [measureReal_def, S.totalVariation_univ_eq_sum,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (abs_nonneg _)

/-- Signature property 3 (signed cumulative ray): `a (-∞, p_k] = ∑_{i ≤ k} z_i`. -/
theorem SignaturePartition.apply_Iic_eq_sum {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) (k : Fin n) :
    a (Set.Iic (S.p k)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ (k : ℕ)), S.z i := by
  have hIic : (⋃ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ (k : ℕ)),
      halfOpenIntervalAt S.p i) = Set.Iic (S.p k) := by
    simpa using biUnion_le_halfOpenIntervalAt_eq_Iic S.monotone_cutPoints k
  rw [← hIic, S.apply_biUnion_eq_sum]

/-- Signature property 3 (total-variation cumulative ray):
`‖a‖ (-∞, p_k] = ∑_{i ≤ k} ofReal |z_i|`. -/
theorem SignaturePartition.totalVariation_Iic_eq_sum {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) (k : Fin n) :
    a.totalVariation (Set.Iic (S.p k)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ (k : ℕ)),
        ENNReal.ofReal |S.z i| := by
  have hIic : (⋃ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ (k : ℕ)),
      halfOpenIntervalAt S.p i) = Set.Iic (S.p k) := by
    simpa using biUnion_le_halfOpenIntervalAt_eq_Iic S.monotone_cutPoints k
  rw [← hIic, S.totalVariation_biUnion_eq_sum]

/-- Both Jordan parts of the zero signed measure vanish. -/
private theorem jordanDecomposition_zero_eq :
    (0 : SignedMeasure ℝ).toJordanDecomposition.posPart = 0 ∧
      (0 : SignedMeasure ℝ).toJordanDecomposition.negPart = 0 := by
  have hsub : (0 : SignedMeasure ℝ).toJordanDecomposition.posPart.toSignedMeasure -
      (0 : SignedMeasure ℝ).toJordanDecomposition.negPart.toSignedMeasure = 0 :=
    (0 : SignedMeasure ℝ).toSignedMeasure_toJordanDecomposition
  have heq : (0 : SignedMeasure ℝ).toJordanDecomposition.posPart =
      (0 : SignedMeasure ℝ).toJordanDecomposition.negPart :=
    Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 (sub_eq_zero.1 hsub)
  have hms : (0 : SignedMeasure ℝ).toJordanDecomposition.posPart ⟂ₘ
      (0 : SignedMeasure ℝ).toJordanDecomposition.posPart := by
    have h := (0 : SignedMeasure ℝ).toJordanDecomposition.mutuallySingular
    rwa [← heq] at h
  have hpos0 : (0 : SignedMeasure ℝ).toJordanDecomposition.posPart = 0 :=
    (Measure.MutuallySingular.self_iff _).1 hms
  exact ⟨hpos0, heq.symm.trans hpos0⟩

/-- The total variation of the zero signed measure is zero. -/
private theorem totalVariation_zero_eq : (0 : SignedMeasure ℝ).totalVariation = 0 := by
  rw [SignedMeasure.totalVariation, jordanDecomposition_zero_eq.1, jordanDecomposition_zero_eq.2,
    add_zero]

/-- Definition 5.2 (`HasFiniteSignature a z`): a signed measure `a` on `ℝ` has finite-length
signature `z : List ℝ` if either `a = 0` with empty signature `[]`, or `a` admits an alternating
signature partition `S : SignaturePartition a n` with `z = List.ofFn S.z`. -/
def HasFiniteSignature (a : SignedMeasure ℝ) (z : List ℝ) : Prop :=
  (z = [] ∧ a = 0) ∨ ∃ (n : ℕ) (S : SignaturePartition a n), z = List.ofFn S.z

/-- Defining formula for `HasFiniteSignature`. -/
theorem hasFiniteSignature_def (a : SignedMeasure ℝ) (z : List ℝ) :
    HasFiniteSignature a z ↔
      (z = [] ∧ a = 0) ∨ ∃ (n : ℕ) (S : SignaturePartition a n), z = List.ofFn S.z :=
  Iff.rfl

/-- Unfolding equivalence for `HasFiniteSignature`. -/
@[simp, grind =]
theorem hasFiniteSignature_iff {a : SignedMeasure ℝ} {z : List ℝ} :
    HasFiniteSignature a z ↔
      (z = [] ∧ a = 0) ∨ ∃ (n : ℕ) (S : SignaturePartition a n), z = List.ofFn S.z :=
  Iff.rfl

/-- The zero signed measure has the empty signature `[]`. -/
theorem hasFiniteSignature_zero_nil : HasFiniteSignature 0 [] :=
  Or.inl ⟨rfl, rfl⟩

/-- Any `SignaturePartition a n` witnesses `HasFiniteSignature a (List.ofFn S.z)`. -/
theorem SignaturePartition.hasFiniteSignature {a : SignedMeasure ℝ} {n : ℕ}
    (S : SignaturePartition a n) : HasFiniteSignature a (List.ofFn S.z) :=
  Or.inr ⟨n, S, rfl⟩

/-- An empty signature forces the signed measure to be zero. -/
theorem HasFiniteSignature.eq_zero_of_nil {a : SignedMeasure ℝ}
    (h : HasFiniteSignature a []) : a = 0 := by
  rcases h with ⟨_, ha⟩ | ⟨n, S, hlist⟩
  · exact ha
  · have hlen := congrArg List.length hlist
    simp at hlen

/-- The zero signed measure can only have the empty signature `[]`. -/
theorem HasFiniteSignature.nil_of_eq_zero {z : List ℝ}
    (h : HasFiniteSignature 0 z) : z = [] := by
  rcases h with ⟨hz, _⟩ | ⟨n, S, _⟩
  · exact hz
  · have hz0 : S.z 0 = 0 := by simpa using (S.apply_interval_eq 0).symm
    exact False.elim (S.signature_ne_zero 0 hz0)

/-- A nonempty finite signature yields a `SignaturePartition`. -/
theorem HasFiniteSignature.exists_partition_of_ne_nil {a : SignedMeasure ℝ} {z : List ℝ}
    (h : HasFiniteSignature a z) (hz : z ≠ []) :
    ∃ (n : ℕ) (S : SignaturePartition a n), z = List.ofFn S.z := by
  rcases h with ⟨hnil, _⟩ | hpart
  · exact False.elim (hz hnil)
  · exact hpart

/-- Net integral of a signed measure with finite signature `z` equals `z.sum`. -/
theorem HasFiniteSignature.apply_univ_eq_sum {a : SignedMeasure ℝ} {z : List ℝ}
    (h : HasFiniteSignature a z) : a Set.univ = z.sum := by
  rcases h with ⟨rfl, rfl⟩ | ⟨n, S, rfl⟩
  · simp
  · rw [S.apply_univ_eq_sum, List.sum_ofFn]

/-- Total-variation mass of a signed measure with finite signature `z` equals
`(z.map (fun x ↦ ENNReal.ofReal |x|)).sum`. -/
theorem HasFiniteSignature.totalVariation_univ_eq_sum {a : SignedMeasure ℝ} {z : List ℝ}
    (h : HasFiniteSignature a z) :
    a.totalVariation Set.univ = (z.map (fun x ↦ ENNReal.ofReal |x|)).sum := by
  rcases h with ⟨rfl, rfl⟩ | ⟨n, S, rfl⟩
  · simp [totalVariation_zero_eq]
  · rw [S.totalVariation_univ_eq_sum, List.map_ofFn, List.sum_ofFn]
    rfl

/-- Real total-variation mass of a signed measure with finite signature `z` equals
`(z.map abs).sum`. -/
theorem HasFiniteSignature.totalVariation_real_univ_eq_sum {a : SignedMeasure ℝ} {z : List ℝ}
    (h : HasFiniteSignature a z) :
    a.totalVariation.real Set.univ = (z.map abs).sum := by
  rcases h with ⟨rfl, rfl⟩ | ⟨n, S, rfl⟩
  · simp [totalVariation_zero_eq]
  · rw [S.totalVariation_real_univ_eq_sum, List.map_ofFn, List.sum_ofFn]
    rfl

/-! ### Lemma 5.2: Monotone Plan Structure for Equal Signatures -/

/-- Lemma 5.2 (measure concentration form): when signed measures `a` and `b` share the same
finite-length signature vector `Sa.z = Sb.z`, no mass of `finiteMonotoneCoupling ‖a‖ ‖b‖` lies
outside the diagonal half-open block union `halfOpenBlockUnion Sa.p Sb.p`. -/
theorem finiteMonotoneCoupling_compl_halfOpenBlockUnion_eq_zero_of_same_signature
    {a b : SignedMeasure ℝ} {n : ℕ} (Sa : SignaturePartition a n) (Sb : SignaturePartition b n)
    (hz : Sa.z = Sb.z) :
    finiteMonotoneCoupling a.totalVariation b.totalVariation
      (halfOpenBlockUnion Sa.p Sb.p)ᶜ = 0 := by
  have hmass : a.totalVariation Set.univ = b.totalVariation Set.univ := by
    rw [Sa.totalVariation_univ_eq_sum, Sb.totalVariation_univ_eq_sum, hz]
  refine finiteMonotoneCoupling_compl_halfOpenBlockUnion_eq_zero
    a.totalVariation b.totalVariation hmass Sa.monotone_cutPoints Sb.monotone_cutPoints
    fun k ↦ ?_
  rw [Sa.totalVariation_Iic_eq_sum k, Sb.totalVariation_Iic_eq_sum k, hz]

/-- Lemma 5.2 (topological support form): when signed measures `a` and `b` share the same
finite-length signature vector `Sa.z = Sb.z`, the topological support of
`finiteMonotoneCoupling ‖a‖ ‖b‖` is contained in `closedBlockUnion Sa.p Sb.p`. -/
theorem support_finiteMonotoneCoupling_subset_closedBlockUnion_of_same_signature
    {a b : SignedMeasure ℝ} {n : ℕ} (Sa : SignaturePartition a n) (Sb : SignaturePartition b n)
    (hz : Sa.z = Sb.z) :
    (finiteMonotoneCoupling a.totalVariation b.totalVariation).support ⊆
      closedBlockUnion Sa.p Sb.p := by
  have hmass : a.totalVariation Set.univ = b.totalVariation Set.univ := by
    rw [Sa.totalVariation_univ_eq_sum, Sb.totalVariation_univ_eq_sum, hz]
  refine support_finiteMonotoneCoupling_subset_closedBlockUnion
    a.totalVariation b.totalVariation hmass Sa.monotone_cutPoints Sb.monotone_cutPoints
    fun k ↦ ?_
  rw [Sa.totalVariation_Iic_eq_sum k, Sb.totalVariation_Iic_eq_sum k, hz]

/-! ### Theorem 5.4: Monotone Coupling Kernel Connects Equal-Signature Signed Measures -/

/-- When `List.ofFn z₁ = List.ofFn z₂` for `z₁ : Fin (n + 1) → ℝ` and `z₂ : Fin (m + 1) → ℝ`,
the dimensions `n` and `m` are equal. -/
private theorem eq_of_list_ofFn_eq {n m : ℕ} {z₁ : Fin (n + 1) → ℝ} {z₂ : Fin (m + 1) → ℝ}
    (h : List.ofFn z₁ = List.ofFn z₂) : n = m := by
  have hlen := congrArg List.length h
  simp only [List.length_ofFn] at hlen
  omega

/-- Pointwise equality of equal-length vectors whose `List.ofFn` representations coincide. -/
private theorem fun_eq_of_list_ofFn_eq {n : ℕ} {z₁ z₂ : Fin (n + 1) → ℝ}
    (h : List.ofFn z₁ = List.ofFn z₂) : z₁ = z₂ :=
  List.ofFn_injective h

/-- Identifying Jordan marginals of two measures whose sum has marginal `a.totalVariation` when
each measure is supported on the corresponding sign blocks of `Sa`. -/
private theorem jordan_marginals_of_sign_block_support
    {a : SignedMeasure ℝ} {n : ℕ} (Sa : SignaturePartition a n)
    {μPos μNeg : Measure ℝ}
    (hsum : μPos + μNeg = a.toJordanDecomposition.posPart + a.toJordanDecomposition.negPart)
    (hPos_neg : μPos (⋃ i ∈ {i : Fin (n + 1) | Sa.z i < 0}, halfOpenIntervalAt Sa.p i) = 0)
    (hNeg_pos : μNeg (⋃ i ∈ {i : Fin (n + 1) | 0 < Sa.z i}, halfOpenIntervalAt Sa.p i) = 0) :
    μPos = a.toJordanDecomposition.posPart ∧ μNeg = a.toJordanDecomposition.negPart := by
  let Apos : Set ℝ := ⋃ i ∈ {i : Fin (n + 1) | 0 < Sa.z i}, halfOpenIntervalAt Sa.p i
  let Aneg : Set ℝ := ⋃ i ∈ {i : Fin (n + 1) | Sa.z i < 0}, halfOpenIntervalAt Sa.p i
  have hAneg_m : MeasurableSet Aneg :=
    MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ measurableSet_halfOpenIntervalAt Sa.p i
  have hA_disj : Disjoint Apos Aneg := by
    refine Set.disjoint_left.2 fun x hxpos hxneg ↦ ?_
    simp only [Apos, Aneg, Set.mem_iUnion, Set.mem_ofPred_eq] at hxpos hxneg
    obtain ⟨i, hipos, hxi⟩ := hxpos
    obtain ⟨j, hjneg, hxj⟩ := hxneg
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1
        (pairwise_disjoint_halfOpenIntervalAt Sa.monotone_cutPoints hne) hxi hxj
    subst hij
    linarith
  have hA_union : Apos ∪ Aneg = Set.univ := by
    ext x
    simp only [Apos, Aneg, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hx_univ : x ∈ ⋃ i : Fin (n + 1), halfOpenIntervalAt Sa.p i := by
      rw [iUnion_halfOpenIntervalAt]; trivial
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hx_univ
    rcases lt_trichotomy (Sa.z i) 0 with hneg | hzero | hpos
    · exact Or.inr ⟨i, hneg, hxi⟩
    · exact False.elim (Sa.signature_ne_zero i hzero)
    · exact Or.inl ⟨i, hpos, hxi⟩
  have hapos_Aneg : a.toJordanDecomposition.posPart Aneg = 0 := by
    rw [measure_biUnion_null_iff (Set.to_countable _)]
    exact fun i hi ↦ Sa.posPart_eq_zero_of_neg i hi
  have haneg_Apos : a.toJordanDecomposition.negPart Apos = 0 := by
    rw [measure_biUnion_null_iff (Set.to_countable _)]
    exact fun i hi ↦ Sa.negPart_eq_zero_of_pos i hi
  have hPos_eq : μPos = a.toJordanDecomposition.posPart := by
    ext E hE
    have hsplit : E = (E ∩ Apos) ∪ (E ∩ Aneg) := by
      rw [← Set.inter_union_distrib_left, hA_union, Set.inter_univ]
    have hdisjE : Disjoint (E ∩ Apos) (E ∩ Aneg) :=
      hA_disj.mono inter_subset_right inter_subset_right
    have hNegE : μNeg (E ∩ Apos) = 0 := measure_mono_null inter_subset_right hNeg_pos
    have hanegE : a.toJordanDecomposition.negPart (E ∩ Apos) = 0 :=
      measure_mono_null inter_subset_right haneg_Apos
    have hPosE : μPos (E ∩ Aneg) = 0 := measure_mono_null inter_subset_right hPos_neg
    have haposE : a.toJordanDecomposition.posPart (E ∩ Aneg) = 0 :=
      measure_mono_null inter_subset_right hapos_Aneg
    have hsumE := congrArg (fun ρ : Measure ℝ ↦ ρ (E ∩ Apos)) hsum
    simp only [add_apply, hNegE, hanegE, add_zero] at hsumE
    rw [hsplit, measure_union hdisjE (hE.inter hAneg_m),
      measure_union hdisjE (hE.inter hAneg_m), hPosE, haposE, add_zero, add_zero, hsumE]
  have hNeg_eq : μNeg = a.toJordanDecomposition.negPart := by
    ext E hE
    have hsumE := congrArg (fun ρ : Measure ℝ ↦ ρ E) hsum
    simp only [add_apply, hPos_eq] at hsumE
    exact (ENNReal.add_right_inj (measure_ne_top _ E)).1 hsumE
  exact ⟨hPos_eq, hNeg_eq⟩

/-- Decomposition of the monotone coupling between `‖a‖` and `‖b‖` into positive-block and
negative-block restrictions when `Sa.z = Sb.z`. -/
private theorem exists_jordan_split_of_same_signature
    {a b : SignedMeasure ℝ} {n : ℕ} (Sa : SignaturePartition a n) (Sb : SignaturePartition b n)
    (hz : Sa.z = Sb.z) :
    let γ := finiteMonotoneCoupling a.totalVariation b.totalVariation
    ∃ (γPos γNeg : Measure (ℝ × ℝ)),
      IsFiniteMeasure γPos ∧ IsFiniteMeasure γNeg ∧
      γPos + γNeg = γ ∧
      γPos.fst = a.toJordanDecomposition.posPart ∧
      γPos.snd = b.toJordanDecomposition.posPart ∧
      γNeg.fst = a.toJordanDecomposition.negPart ∧
      γNeg.snd = b.toJordanDecomposition.negPart := by
  intro γ
  have hmass : a.totalVariation Set.univ = b.totalVariation Set.univ := by
    rw [Sa.totalVariation_univ_eq_sum, Sb.totalVariation_univ_eq_sum, hz]
  have hγ_coup : TauCeti.IsCoupling γ a.totalVariation b.totalVariation :=
    isCoupling_finiteMonotoneCoupling a.totalVariation b.totalVariation hmass
  let Upos : Set (ℝ × ℝ) :=
    ⋃ i ∈ {i : Fin (n + 1) | 0 < Sa.z i},
      halfOpenIntervalAt Sa.p i ×ˢ halfOpenIntervalAt Sb.p i
  let Uneg : Set (ℝ × ℝ) :=
    ⋃ i ∈ {i : Fin (n + 1) | Sa.z i < 0},
      halfOpenIntervalAt Sa.p i ×ˢ halfOpenIntervalAt Sb.p i
  have hUneg_m : MeasurableSet Uneg :=
    MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦
      (measurableSet_halfOpenIntervalAt Sa.p i).prod (measurableSet_halfOpenIntervalAt Sb.p i)
  have hU_disj : Disjoint Upos Uneg := by
    refine Set.disjoint_left.2 fun x hxpos hxneg ↦ ?_
    simp only [Upos, Uneg, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_prod] at hxpos hxneg
    obtain ⟨i, hipos, hxi_a, _⟩ := hxpos
    obtain ⟨j, hjneg, hxj_a, _⟩ := hxneg
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1
        (pairwise_disjoint_halfOpenIntervalAt Sa.monotone_cutPoints hne) hxi_a hxj_a
    subst hij
    linarith
  have hU_union : Upos ∪ Uneg = halfOpenBlockUnion Sa.p Sb.p := by
    ext x
    simp only [Upos, Uneg, halfOpenBlockUnion_def, Set.mem_union, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    constructor
    · rintro (⟨i, _, hmem⟩ | ⟨i, _, hmem⟩) <;> exact ⟨i, hmem⟩
    · rintro ⟨i, hmem⟩
      rcases lt_trichotomy (Sa.z i) 0 with hneg | hzero | hpos
      · exact Or.inr ⟨i, hneg, hmem⟩
      · exact False.elim (Sa.signature_ne_zero i hzero)
      · exact Or.inl ⟨i, hpos, hmem⟩
  let γPos : Measure (ℝ × ℝ) := γ.restrict Upos
  let γNeg : Measure (ℝ × ℝ) := γ.restrict Uneg
  have hγ_sum : γPos + γNeg = γ := by
    dsimp [γPos, γNeg]
    rw [← Measure.restrict_union hU_disj hUneg_m, hU_union]
    exact Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.2 (finiteMonotoneCoupling_compl_halfOpenBlockUnion_eq_zero_of_same_signature
        Sa Sb hz))
  have hfst_sum : γPos.fst + γNeg.fst =
      a.toJordanDecomposition.posPart + a.toJordanDecomposition.negPart := by
    rw [← Measure.fst_add, hγ_sum, hγ_coup.fst_eq, SignedMeasure.totalVariation]
  have hsnd_sum : γPos.snd + γNeg.snd =
      b.toJordanDecomposition.posPart + b.toJordanDecomposition.negPart := by
    rw [← Measure.snd_add, hγ_sum, hγ_coup.snd_eq, SignedMeasure.totalVariation]
  have hdisj_sign : ∀ {c : SignedMeasure ℝ} (Sc : SignaturePartition c n),
      Disjoint (⋃ i ∈ {i : Fin (n + 1) | 0 < Sc.z i}, halfOpenIntervalAt Sc.p i)
        (⋃ i ∈ {i : Fin (n + 1) | Sc.z i < 0}, halfOpenIntervalAt Sc.p i) := by
    intro c Sc
    refine Set.disjoint_left.2 fun x hxpos hxneg ↦ ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hxpos hxneg
    obtain ⟨i, hipos, hxi⟩ := hxpos
    obtain ⟨j, hjneg, hxj⟩ := hxneg
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1
        (pairwise_disjoint_halfOpenIntervalAt Sc.monotone_cutPoints hne) hxi hxj
    subst hij; linarith
  have hm_int : ∀ {c : SignedMeasure ℝ} (Sc : SignaturePartition c n) (P : Fin (n + 1) → Prop),
      MeasurableSet (⋃ i ∈ {i : Fin (n + 1) | P i}, halfOpenIntervalAt Sc.p i) :=
    fun Sc _ ↦ MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦
      measurableSet_halfOpenIntervalAt Sc.p i
  obtain ⟨hγPos_fst, hγNeg_fst⟩ := jordan_marginals_of_sign_block_support Sa hfst_sum
    (by
      rw [Measure.fst_apply (hm_int Sa _),
        Measure.restrict_apply ((hm_int Sa _).preimage measurable_fst)]
      have hemp : Prod.fst ⁻¹'
          (⋃ i ∈ {i : Fin (n + 1) | Sa.z i < 0}, halfOpenIntervalAt Sa.p i) ∩ Upos = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z ⟨hz1, hz2⟩ ↦ ?_
        simp only [Upos, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_prod] at hz2
        obtain ⟨i, hipos, hzi, _⟩ := hz2
        exact Set.disjoint_left.1 (hdisj_sign Sa) (Set.mem_biUnion hipos hzi) hz1
      rw [hemp, measure_empty])
    (by
      rw [Measure.fst_apply (hm_int Sa _),
        Measure.restrict_apply ((hm_int Sa _).preimage measurable_fst)]
      have hemp : Prod.fst ⁻¹'
          (⋃ i ∈ {i : Fin (n + 1) | 0 < Sa.z i}, halfOpenIntervalAt Sa.p i) ∩ Uneg = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z ⟨hz1, hz2⟩ ↦ ?_
        simp only [Uneg, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_prod] at hz2
        obtain ⟨i, hjneg, hzi, _⟩ := hz2
        exact Set.disjoint_left.1 (hdisj_sign Sa) hz1 (Set.mem_biUnion hjneg hzi)
      rw [hemp, measure_empty])
  obtain ⟨hγPos_snd, hγNeg_snd⟩ := jordan_marginals_of_sign_block_support Sb hsnd_sum
    (by
      rw [Measure.snd_apply (hm_int Sb _),
        Measure.restrict_apply ((hm_int Sb _).preimage measurable_snd)]
      have hemp : Prod.snd ⁻¹'
          (⋃ i ∈ {i : Fin (n + 1) | Sb.z i < 0}, halfOpenIntervalAt Sb.p i) ∩ Upos = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z ⟨hz1, hz2⟩ ↦ ?_
        simp only [Upos, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_prod] at hz2
        obtain ⟨i, hipos, _, hzi⟩ := hz2
        rw [hz] at hipos
        exact Set.disjoint_left.1 (hdisj_sign Sb) (Set.mem_biUnion hipos hzi) hz1
      rw [hemp, measure_empty])
    (by
      rw [Measure.snd_apply (hm_int Sb _),
        Measure.restrict_apply ((hm_int Sb _).preimage measurable_snd)]
      have hemp : Prod.snd ⁻¹'
          (⋃ i ∈ {i : Fin (n + 1) | 0 < Sb.z i}, halfOpenIntervalAt Sb.p i) ∩ Uneg = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z ⟨hz1, hz2⟩ ↦ ?_
        simp only [Uneg, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_prod] at hz2
        obtain ⟨i, hjneg, _, hzi⟩ := hz2
        rw [hz] at hjneg
        exact Set.disjoint_left.1 (hdisj_sign Sb) hz1 (Set.mem_biUnion hjneg hzi)
      rw [hemp, measure_empty])
  exact ⟨γPos, γNeg, inferInstance, inferInstance, hγ_sum,
    hγPos_fst, hγPos_snd, hγNeg_fst, hγNeg_snd⟩

/-- Theorem 5.4 (optimal signed coupling part): when `a` and `b` have the same finite-length
signature `z` and `γ := finiteMonotoneCoupling a.totalVariation b.totalVariation` has finite
Kantorovich cost for a nonnegative convex difference cost `c(x, y) = h(y - x)`, the signed
composition product `signedCompProd a γ.condKernel` is an optimal signed coupling on
`{η | η ≪ a.totalVariation}`. -/
theorem isOptimalSignedCouplingOn_of_same_signature
    {a b : SignedMeasure ℝ} {z : List ℝ}
    (ha : HasFiniteSignature a z) (hb : HasFiniteSignature b z)
    {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h) (h0 : ∀ t, 0 ≤ h t)
    (hfin : kantorovichFunctional (fun p : ℝ × ℝ ↦ h (p.2 - p.1))
      (finiteMonotoneCoupling a.totalVariation b.totalVariation) ≠ ⊤) :
    IsOptimalSignedCouplingOn (fun p : ℝ × ℝ ↦ h (p.2 - p.1))
      {η | η ≪ a.totalVariation}
      (signedCompProd a
        (finiteMonotoneCoupling a.totalVariation b.totalVariation).condKernel) a b := by
  let c : ℝ × ℝ → ℝ := fun p ↦ h (p.2 - p.1)
  let γ := finiteMonotoneCoupling a.totalVariation b.totalVariation
  rcases eq_or_ne z [] with rfl | hzne
  · have ha0 : a = 0 := ha.eq_zero_of_nil
    have hb0 : b = 0 := hb.eq_zero_of_nil
    subst ha0 hb0
    rw [isOptimalSignedCouplingOn_iff]
    refine ⟨γ.condKernel, inferInstance, ?_, Measure.AbsolutelyContinuous.rfl, ?_, ?_, rfl⟩
    · rw [isOptimalTransportKernelOn_iff]
      refine ⟨inferInstance, fun η hημ _ _ ↦ ?_⟩
      rw [totalVariation_zero_eq] at hημ
      have hη0 : η = 0 := by ext s _; exact hημ (by simp)
      subst hη0
      have hbind0 : γ.condKernel ∘ₘ (0 : Measure ℝ) = 0 := by ext s _; simp
      have hcomp0 : (0 : Measure ℝ) ⊗ₘ γ.condKernel = 0 := by ext s _; simp
      rw [hbind0, hcomp0]
      exact TauCeti.isOptimalCoupling_iff.2 ⟨TauCeti.isCoupling_zero, fun _ _ ↦ by simp⟩
    · have hcomp0 : (0 : SignedMeasure ℝ).totalVariation ⊗ₘ γ.condKernel = 0 := by
        ext s _; simp [totalVariation_zero_eq]
      rw [hcomp0, kantorovichFunctional_zero]
      exact ENNReal.zero_ne_top
    · ext s
      simp [signedKernelBind_def, jordanDecomposition_zero_eq.1, jordanDecomposition_zero_eq.2]
  · obtain ⟨n, Sa, rfl⟩ := ha.exists_partition_of_ne_nil hzne
    obtain ⟨m, Sb, hlist⟩ := hb.exists_partition_of_ne_nil hzne
    have hnm : n = m := eq_of_list_ofFn_eq hlist
    subst hnm
    have hz : Sa.z = Sb.z := fun_eq_of_list_ofFn_eq hlist
    have hmass : a.totalVariation Set.univ = b.totalVariation Set.univ := by
      rw [Sa.totalVariation_univ_eq_sum, Sb.totalVariation_univ_eq_sum, hz]
    have hh_cont : Continuous h := hh.locallyLipschitz.continuous
    have hc_cont : Continuous c := hh_cont.comp (continuous_snd.sub continuous_fst)
    have hγ_coup : TauCeti.IsCoupling γ a.totalVariation b.totalVariation :=
      isCoupling_finiteMonotoneCoupling a.totalVariation b.totalVariation hmass
    have hγ_opt :
        TauCeti.IsOptimalCoupling (ennrealCost c) γ a.totalVariation b.totalVariation := by
      rw [ennrealCost_def]
      exact isOptimalCoupling_finiteMonotoneCoupling_of_convexOn
        a.totalVariation b.totalVariation hmass hh h0
    have hK_opt : IsOptimalTransportKernelOn (ennrealCost c) γ.condKernel
        {η | η ≪ a.totalVariation} :=
      isOptimalTransportKernelOn_condKernel hc_cont (fun p ↦ h0 (p.2 - p.1)) hγ_opt hfin
    have hdis : a.totalVariation ⊗ₘ γ.condKernel = γ := by
      have h1 : γ.fst ⊗ₘ γ.condKernel = γ := Measure.disintegrate γ γ.condKernel
      rwa [hγ_coup.fst_eq] at h1
    have hfin' : kantorovichFunctional c (a.totalVariation ⊗ₘ γ.condKernel) ≠ ⊤ := by
      rwa [hdis]
    obtain ⟨γPos, γNeg, hfinPos, hfinNeg, hγ_sum, hPos_fst, hPos_snd, hNeg_fst, hNeg_snd⟩ :=
      exists_jordan_split_of_same_signature Sa Sb hz
    have hperp : γPos.fst ⟂ₘ γNeg.fst := by
      rw [hPos_fst, hNeg_fst]
      exact a.toJordanDecomposition.mutuallySingular
    obtain ⟨hcp_pos, hcp_neg⟩ := compProd_add_condKernel_of_mutuallySingular hperp
    have hck_eq : (γPos + γNeg).condKernel = γ.condKernel := by
      congr 1
    rw [hck_eq, hPos_fst] at hcp_pos
    rw [hck_eq, hNeg_fst] at hcp_neg
    have hbind_pos : γ.condKernel ∘ₘ a.toJordanDecomposition.posPart =
        b.toJordanDecomposition.posPart := by
      rw [← Measure.snd_compProd, hcp_pos, hPos_snd]
    have hbind_neg : γ.condKernel ∘ₘ a.toJordanDecomposition.negPart =
        b.toJordanDecomposition.negPart := by
      rw [← Measure.snd_compProd, hcp_neg, hNeg_snd]
    have hbind : signedKernelBind a γ.condKernel = b := by
      rw [signedKernelBind_def, Measure.toSignedMeasure_congr hbind_pos,
        Measure.toSignedMeasure_congr hbind_neg]
      exact b.toSignedMeasure_toJordanDecomposition
    rw [isOptimalSignedCouplingOn_iff]
    exact ⟨γ.condKernel, inferInstance, hK_opt, Measure.AbsolutelyContinuous.rfl, hfin',
      hbind, rfl⟩

/-- Theorem 5.4 (kernel pushforward part): when `a` and `b` have the same finite-length
signature `z` and `γ := finiteMonotoneCoupling a.totalVariation b.totalVariation` has finite
Kantorovich cost for a nonnegative convex difference cost `c(x, y) = h(y - x)`, the conditional
kernel `γ.condKernel` sends `a` to `b`. -/
theorem condKernel_finiteMonotoneCoupling_sends_signedMeasure_of_same_signature
    {a b : SignedMeasure ℝ} {z : List ℝ}
    (ha : HasFiniteSignature a z) (hb : HasFiniteSignature b z)
    {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h) (h0 : ∀ t, 0 ≤ h t)
    (hfin : kantorovichFunctional (fun p : ℝ × ℝ ↦ h (p.2 - p.1))
      (finiteMonotoneCoupling a.totalVariation b.totalVariation) ≠ ⊤) :
    signedKernelBind a
      (finiteMonotoneCoupling a.totalVariation b.totalVariation).condKernel = b := by
  have hopt := isOptimalSignedCouplingOn_of_same_signature ha hb hh h0 hfin
  rw [isOptimalSignedCouplingOn_iff] at hopt
  obtain ⟨K, _, _, _, _, hbind, hg⟩ := hopt
  set γ := finiteMonotoneCoupling a.totalVariation b.totalVariation
  have hbind_eq : signedKernelBind a γ.condKernel = signedKernelBind a K := by
    ext s hs
    have hsnd_real : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (κ : Kernel ℝ ℝ) [IsMarkovKernel κ],
        (μ ⊗ₘ κ).real (Set.univ ×ˢ s) = (κ ∘ₘ μ).real s := by
      intro μ _ κ _
      rw [Set.univ_prod, measureReal_def, ← Measure.snd_apply hs, Measure.snd_compProd,
        ← measureReal_def]
    have htot := congrArg (fun ρ : SignedMeasure (ℝ × ℝ) ↦ ρ (Set.univ ×ˢ s)) hg
    rw [signedCompProd_apply_measurable a γ.condKernel (MeasurableSet.univ.prod hs),
      signedCompProd_apply_measurable a K (MeasurableSet.univ.prod hs),
      hsnd_real, hsnd_real, hsnd_real, hsnd_real] at htot
    rw [signedKernelBind_apply_measurable a γ.condKernel hs,
      signedKernelBind_apply_measurable a K hs]
    exact htot
  exact hbind_eq.trans hbind

/-- Theorem 5.4 (kernel connectedness part): two signed measures on `ℝ` with the same
finite-length signature and finite monotone Kantorovich cost are connected by an optimal transport
kernel on `{η | η ≪ a.totalVariation}`. -/
theorem areConnectedByOptimalTransportKernelOn_of_same_signature
    {a b : SignedMeasure ℝ} {z : List ℝ}
    (ha : HasFiniteSignature a z) (hb : HasFiniteSignature b z)
    {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h) (h0 : ∀ t, 0 ≤ h t)
    (hfin : kantorovichFunctional (fun p : ℝ × ℝ ↦ h (p.2 - p.1))
      (finiteMonotoneCoupling a.totalVariation b.totalVariation) ≠ ⊤) :
    AreConnectedByOptimalTransportKernelOn (fun p : ℝ × ℝ ↦ h (p.2 - p.1))
      {η | η ≪ a.totalVariation} a b :=
  (isOptimalSignedCouplingOn_of_same_signature
    ha hb hh h0 hfin).areConnectedByOptimalTransportKernelOn

/-! ### Theorem 5.5: Obstruction for Distinct Finite-Length Signatures -/

/-- When `a` and `b` have equal total variation, equal net integral, and `signedKernelBind a K = b`
for a Markov kernel `K`, `K` pushes `a⁺` to `b⁺` and `a⁻` to `b⁻`. -/
private theorem bind_posPart_and_negPart_eq_of_signedKernelBind
    {a b : SignedMeasure ℝ} {K : Kernel ℝ ℝ} [IsMarkovKernel K]
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hint : a Set.univ = b Set.univ)
    (hbind : signedKernelBind a K = b) :
    K ∘ₘ a.toJordanDecomposition.posPart = b.toJordanDecomposition.posPart ∧
      K ∘ₘ a.toJordanDecomposition.negPart = b.toJordanDecomposition.negPart := by
  have hbind_bal : (K ∘ₘ a.toJordanDecomposition.posPart) + b.toJordanDecomposition.negPart =
      (K ∘ₘ a.toJordanDecomposition.negPart) + b.toJordanDecomposition.posPart := by
    have hs :
        ((K ∘ₘ a.toJordanDecomposition.posPart) +
          b.toJordanDecomposition.negPart).toSignedMeasure =
          (b.toJordanDecomposition.posPart +
            (K ∘ₘ a.toJordanDecomposition.negPart)).toSignedMeasure := by
      rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
      refine sub_eq_sub_iff_add_eq_add.1 ?_
      calc
        (K ∘ₘ a.toJordanDecomposition.posPart).toSignedMeasure -
            (K ∘ₘ a.toJordanDecomposition.negPart).toSignedMeasure
            = signedKernelBind a K := (signedKernelBind_def a K).symm
        _ = b := hbind
        _ = b.toJordanDecomposition.posPart.toSignedMeasure -
              b.toJordanDecomposition.negPart.toSignedMeasure :=
            b.toSignedMeasure_toJordanDecomposition.symm
    have hs' :
        ((K ∘ₘ a.toJordanDecomposition.posPart) +
          b.toJordanDecomposition.negPart).toSignedMeasure =
          ((K ∘ₘ a.toJordanDecomposition.negPart) +
            b.toJordanDecomposition.posPart).toSignedMeasure :=
      hs.trans (Measure.toSignedMeasure_congr
        (add_comm b.toJordanDecomposition.posPart (K ∘ₘ a.toJordanDecomposition.negPart)))
    exact Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 hs'
  obtain ⟨E, hEm, hbE, hbEc⟩ := b.toJordanDecomposition.mutuallySingular
  have hneg_le : b.toJordanDecomposition.negPart ≤ K ∘ₘ a.toJordanDecomposition.negPart := by
    refine Measure.le_iff.2 fun B hB ↦ ?_
    have hsplit : B = (B ∩ E) ∪ (B ∩ Eᶜ) := (inter_union_compl B E).symm
    have hdisj : Disjoint (B ∩ E) (B ∩ Eᶜ) :=
      Set.disjoint_iff.2 fun y ⟨hy1, hy2⟩ ↦ hy2.2 hy1.2
    have hEc_zero : b.toJordanDecomposition.negPart (B ∩ Eᶜ) = 0 :=
      measure_mono_null inter_subset_right hbEc
    have hbpos_zero : b.toJordanDecomposition.posPart (B ∩ E) = 0 :=
      measure_mono_null inter_subset_right hbE
    have hbal_eval := congrArg (fun ρ : Measure ℝ ↦ ρ (B ∩ E)) hbind_bal
    simp only [add_apply, hbpos_zero, add_zero] at hbal_eval
    calc
      b.toJordanDecomposition.negPart B
          = b.toJordanDecomposition.negPart (B ∩ E) +
              b.toJordanDecomposition.negPart (B ∩ Eᶜ) := by
            rw [← measure_union hdisj (hB.inter hEm.compl), ← hsplit]
      _ = b.toJordanDecomposition.negPart (B ∩ E) := by rw [hEc_zero, add_zero]
      _ ≤ (K ∘ₘ a.toJordanDecomposition.posPart) (B ∩ E) +
            b.toJordanDecomposition.negPart (B ∩ E) := le_add_self
      _ = (K ∘ₘ a.toJordanDecomposition.negPart) (B ∩ E) := hbal_eval
      _ ≤ (K ∘ₘ a.toJordanDecomposition.negPart) B := measure_mono inter_subset_left
  have hneg_univ : (K ∘ₘ a.toJordanDecomposition.negPart) Set.univ =
      b.toJordanDecomposition.negPart Set.univ := by
    rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable]
    simp [negPart_univ_eq_of_eq_mass_eq_integral hmass hint]
  have hbind_neg : K ∘ₘ a.toJordanDecomposition.negPart = b.toJordanDecomposition.negPart := by
    have : IsFiniteMeasure (K ∘ₘ a.toJordanDecomposition.negPart) := by
      refine ⟨?_⟩
      rw [hneg_univ]
      exact measure_lt_top _ Set.univ
    ext B hB
    have h1 : b.toJordanDecomposition.negPart B + b.toJordanDecomposition.negPart Bᶜ =
        (K ∘ₘ a.toJordanDecomposition.negPart) B +
          (K ∘ₘ a.toJordanDecomposition.negPart) Bᶜ := by
      rw [measure_add_measure_compl hB, measure_add_measure_compl hB, hneg_univ]
    have h1r : (b.toJordanDecomposition.negPart B).toReal +
        (b.toJordanDecomposition.negPart Bᶜ).toReal =
          ((K ∘ₘ a.toJordanDecomposition.negPart) B).toReal +
            ((K ∘ₘ a.toJordanDecomposition.negPart) Bᶜ).toReal := by
      have h := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    have hle1 : (b.toJordanDecomposition.negPart B).toReal ≤
        ((K ∘ₘ a.toJordanDecomposition.negPart) B).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hneg_le B)
    have hle2 : (b.toJordanDecomposition.negPart Bᶜ).toReal ≤
        ((K ∘ₘ a.toJordanDecomposition.negPart) Bᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hneg_le Bᶜ)
    have heqr : (b.toJordanDecomposition.negPart B).toReal =
        ((K ∘ₘ a.toJordanDecomposition.negPart) B).toReal := by linarith
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 heqr).symm
  have hbind_pos : K ∘ₘ a.toJordanDecomposition.posPart = b.toJordanDecomposition.posPart := by
    rw [hbind_neg] at hbind_bal
    ext B hB
    have h := congrArg (fun ρ : Measure ℝ ↦ ρ B) hbind_bal
    simp only [add_apply] at h
    rw [add_comm (b.toJordanDecomposition.negPart B) (b.toJordanDecomposition.posPart B)] at h
    exact (ENNReal.add_left_inj (measure_ne_top _ B)).1 h
  exact ⟨hbind_pos, hbind_neg⟩

/-- Swapping coordinates exchanges `finiteMonotoneCoupling μ ν` and
`finiteMonotoneCoupling ν μ` for equal-mass finite measures `μ, ν` on `ℝ`. -/
private theorem map_swap_finiteMonotoneCoupling (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ Set.univ = ν Set.univ) :
    (finiteMonotoneCoupling μ ν).map Prod.swap = finiteMonotoneCoupling ν μ := by
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · rw [finiteMonotoneCoupling_of_measure_univ_eq_zero h0,
      finiteMonotoneCoupling_of_measure_univ_eq_zero (hμν.symm.trans h0), Measure.map_zero]
  · have hμtop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    have hν0 : ν Set.univ ≠ 0 := hμν ▸ h0
    have hνtop : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
    rw [finiteMonotoneCoupling_eq_smul h0 hμtop, finiteMonotoneCoupling_eq_smul hν0 hνtop,
      Measure.map_smul _ measurable_swap.aemeasurable, Measure.map_swap_quantileCoupling, hμν]

private theorem fst_map_swap (γ : Measure (ℝ × ℝ)) : (γ.map Prod.swap).fst = γ.snd := by
  ext s hs
  rw [Measure.fst_apply hs, Measure.map_apply measurable_swap (hs.preimage measurable_fst),
    Measure.snd_apply hs]; rfl

private theorem snd_map_swap (γ : Measure (ℝ × ℝ)) : (γ.map Prod.swap).snd = γ.fst := by
  ext s hs
  rw [Measure.snd_apply hs, Measure.map_apply measurable_swap (hs.preimage measurable_snd),
    Measure.fst_apply hs]; rfl

/-- Union of `halfOpenIntervalAt p i` over indices `i ≤ r` (for `r < n + 1`) equals
`Set.Iic (p ⟨r, hr⟩)` when `r < n` and `Set.univ` when `r = n`. -/
private theorem biUnion_le_halfOpenIntervalAt_eq {n : ℕ} {p : Fin n → ℝ} (hp : Monotone p)
    (r : ℕ) (hr : r < n + 1) :
    (⋃ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ r), halfOpenIntervalAt p i) =
      if hrn : r < n then Set.Iic (p ⟨r, hrn⟩) else Set.univ := by
  split_ifs with hrn
  · simpa using biUnion_le_halfOpenIntervalAt_eq_Iic hp ⟨r, hrn⟩
  · have hn_eq : n = r := by omega
    subst hn_eq
    have hall : Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ n) = Finset.univ := by
      ext i; simp [Nat.le_of_lt_succ i.isLt]
    rw [hall]; simpa using iUnion_halfOpenIntervalAt p

/-- Partial sums of `|Sa.z i|` and `|Sb.z i|` below `k` agree when `Sa.z` and `Sb.z` agree
at all indices `< k`. -/
private theorem sum_abs_lt_eq_of_prev_eq {a b : SignedMeasure ℝ} {n m k : ℕ}
    (Sa : SignaturePartition a n) (Sb : SignaturePartition b m)
    (hkn : k ≤ n + 1) (hkm : k ≤ m + 1)
    (hprev : ∀ j < k, ∀ (hjn : j < n + 1) (hjm : j < m + 1), Sa.z ⟨j, hjn⟩ = Sb.z ⟨j, hjm⟩) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) < k), |Sa.z i| =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < k), |Sb.z i| := by
  refine Finset.sum_bij (fun (i : Fin (n + 1)) (hi : i ∈ Finset.univ.filter _) ↦
    (⟨(i : ℕ), by have := (Finset.mem_filter.1 hi).2; omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
  · intro i hi; simp [(Finset.mem_filter.1 hi).2]
  · intro i₁ _ i₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
  · intro j hj
    have hlt := (Finset.mem_filter.1 hj).2
    exact ⟨⟨(j : ℕ), by omega⟩, by simp [hlt], rfl⟩
  · intro i hi
    have hlt := (Finset.mem_filter.1 hi).2
    rw [hprev (i : ℕ) hlt i.isLt (by omega)]

/-- If `a` and `b` have equal total variation, `k < m + 1`, and `Sa.z`, `Sb.z` agree below `k`,
then `k < n + 1`. -/
private theorem lt_succ_of_prev_eq
    {a b : SignedMeasure ℝ} {n m k : ℕ}
    (Sa : SignaturePartition a n) (Sb : SignaturePartition b m)
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hkm : k < m + 1)
    (hprev : ∀ j < k, ∀ (hjn : j < n + 1) (hjm : j < m + 1), Sa.z ⟨j, hjn⟩ = Sb.z ⟨j, hjm⟩) :
    k < n + 1 := by
  by_contra hge
  have hprev_sum := sum_abs_lt_eq_of_prev_eq Sa Sb (k := n + 1) le_rfl (by omega)
    (fun j hj hjn hjm ↦ hprev j (by omega) hjn hjm)
  have hallA : Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) < n + 1) = Finset.univ := by
    ext i; simp [Nat.le_of_lt_succ i.isLt]
  rw [hallA] at hprev_sum
  have hb_gt : ∑ i : Fin (n + 1), |Sa.z i| < b.totalVariation.real Set.univ := by
    rw [Sb.totalVariation_real_univ_eq_sum, hprev_sum]
    let S_sub := insert ⟨k, hkm⟩ (Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < n + 1))
    have hsub_le : ∑ i ∈ S_sub, |Sb.z i| ≤ ∑ i : Fin (m + 1), |Sb.z i| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    rw [Finset.sum_insert (by simp; omega), add_comm] at hsub_le
    linarith [abs_pos.2 (Sb.signature_ne_zero ⟨k, hkm⟩)]
  have ha_real := Sa.totalVariation_real_univ_eq_sum
  have hreal_eq : a.totalVariation.real Set.univ = b.totalVariation.real Set.univ := by
    simp [measureReal_def, hmass]
  linarith

/-- If `a` and `b` have equal total variation and `Sa.z`, `Sb.z` agree below `k` while
`|Sa.z k| < |Sb.z k|`, then `k < n`. -/
private theorem lt_of_prev_eq_of_abs_lt
    {a b : SignedMeasure ℝ} {n m k : ℕ}
    (Sa : SignaturePartition a n) (Sb : SignaturePartition b m)
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hkn : k < n + 1) (hkm : k < m + 1)
    (hprev : ∀ j < k, ∀ (hjn : j < n + 1) (hjm : j < m + 1), Sa.z ⟨j, hjn⟩ = Sb.z ⟨j, hjm⟩)
    (habs : |Sa.z ⟨k, hkn⟩| < |Sb.z ⟨k, hkm⟩|) :
    k < n := by
  by_contra hge
  let prevA := Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) < k)
  let prevB := Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < k)
  have hprev_sum := sum_abs_lt_eq_of_prev_eq Sa Sb (by omega) (by omega) hprev
  have ha_real : a.totalVariation.real Set.univ =
      (∑ i ∈ prevA, |Sa.z i|) + |Sa.z ⟨k, hkn⟩| := by
    rw [Sa.totalVariation_real_univ_eq_sum]
    have hsplit : (Finset.univ : Finset (Fin (n + 1))) = insert ⟨k, hkn⟩ prevA := by
      ext i; simp only [prevA, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter,
        true_and, Fin.ext_iff, true_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp [prevA]), add_comm]
  have hb_ge : (∑ i ∈ prevA, |Sa.z i|) + |Sb.z ⟨k, hkm⟩| ≤ b.totalVariation.real Set.univ := by
    rw [Sb.totalVariation_real_univ_eq_sum]
    have hsub_le : ∑ i ∈ insert ⟨k, hkm⟩ prevB, |Sb.z i| ≤ ∑ i : Fin (m + 1), |Sb.z i| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    rw [Finset.sum_insert (by simp [prevB]), add_comm, ← hprev_sum] at hsub_le
    exact hsub_le
  have hreal_eq : a.totalVariation.real Set.univ = b.totalVariation.real Set.univ := by
    simp [measureReal_def, hmass]
  linarith

/-- Any product block `I_a(ia) ×ˢ I_b(ib)` on which `Sa.z ia` and `Sb.z ib` have opposite signs
has zero measure under `γPos + γNeg` whenever `(γPos, γNeg)` have Jordan marginals. -/
private theorem measure_block_eq_zero_of_opp_sign
    {a b : SignedMeasure ℝ} {n m : ℕ}
    (Sa : SignaturePartition a n) (Sb : SignaturePartition b m)
    (ia : Fin (n + 1)) (ib : Fin (m + 1)) (hopp : Sa.z ia * Sb.z ib < 0)
    {γPos γNeg : Measure (ℝ × ℝ)}
    (hPos_fst : γPos.fst = a.toJordanDecomposition.posPart)
    (hPos_snd : γPos.snd = b.toJordanDecomposition.posPart)
    (hNeg_fst : γNeg.fst = a.toJordanDecomposition.negPart)
    (hNeg_snd : γNeg.snd = b.toJordanDecomposition.negPart)
    (hsum : γPos + γNeg = finiteMonotoneCoupling a.totalVariation b.totalVariation) :
    finiteMonotoneCoupling a.totalVariation b.totalVariation
      (halfOpenIntervalAt Sa.p ia ×ˢ halfOpenIntervalAt Sb.p ib) = 0 := by
  have hsum_eval := congrArg
    (fun ρ : Measure (ℝ × ℝ) ↦ ρ (halfOpenIntervalAt Sa.p ia ×ˢ halfOpenIntervalAt Sb.p ib)) hsum
  simp only [add_apply] at hsum_eval
  rw [← hsum_eval]
  rcases lt_trichotomy (Sa.z ia) 0 with ha_neg | ha_z | ha_pos
  · have hb_pos : 0 < Sb.z ib := by nlinarith
    have hPos0 : γPos (halfOpenIntervalAt Sa.p ia ×ˢ halfOpenIntervalAt Sb.p ib) = 0 := by
      refine measure_mono_null (Set.prod_mono Subset.rfl (subset_univ _)) ?_
      rw [Set.prod_univ, ← Measure.fst_apply (measurableSet_halfOpenIntervalAt Sa.p _), hPos_fst]
      exact Sa.posPart_eq_zero_of_neg ia ha_neg
    have hNeg0 : γNeg (halfOpenIntervalAt Sa.p ia ×ˢ halfOpenIntervalAt Sb.p ib) = 0 := by
      refine measure_mono_null (Set.prod_mono (subset_univ _) Subset.rfl) ?_
      rw [Set.univ_prod, ← Measure.snd_apply (measurableSet_halfOpenIntervalAt Sb.p _), hNeg_snd]
      exact Sb.negPart_eq_zero_of_pos ib hb_pos
    rw [hPos0, hNeg0, add_zero]
  · exact False.elim (Sa.signature_ne_zero ia ha_z)
  · have hb_neg : Sb.z ib < 0 := by nlinarith
    have hPos0 : γPos (halfOpenIntervalAt Sa.p ia ×ˢ halfOpenIntervalAt Sb.p ib) = 0 := by
      refine measure_mono_null (Set.prod_mono (subset_univ _) Subset.rfl) ?_
      rw [Set.univ_prod, ← Measure.snd_apply (measurableSet_halfOpenIntervalAt Sb.p _), hPos_snd]
      exact Sb.posPart_eq_zero_of_neg ib hb_neg
    have hNeg0 : γNeg (halfOpenIntervalAt Sa.p ia ×ˢ halfOpenIntervalAt Sb.p ib) = 0 := by
      refine measure_mono_null (Set.prod_mono Subset.rfl (subset_univ _)) ?_
      rw [Set.prod_univ, ← Measure.fst_apply (measurableSet_halfOpenIntervalAt Sa.p _), hNeg_fst]
      exact Sa.negPart_eq_zero_of_pos ia ha_pos
    rw [hPos0, hNeg0, add_zero]

/-- Measure of `I_a ×ˢ I_b` under `finiteMonotoneCoupling a.totalVariation b.totalVariation`
is strictly positive at the first index `k` where `Sa.z` and `Sb.z` agree in sign and
`|Sa.z k| < |Sb.z k|`. -/
private theorem pos_finiteMonotoneCoupling_next_block_of_lt_abs
    {a b : SignedMeasure ℝ} {n m k : ℕ}
    (Sa : SignaturePartition a n) (Sb : SignaturePartition b m)
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hkn : k < n + 1) (hkm : k < m + 1) (hk_lt_n : k < n)
    (hprev : ∀ j < k, ∀ (hjn : j < n + 1) (hjm : j < m + 1), Sa.z ⟨j, hjn⟩ = Sb.z ⟨j, hjm⟩)
    (habs : |Sa.z ⟨k, hkn⟩| < |Sb.z ⟨k, hkm⟩|) :
    0 < finiteMonotoneCoupling a.totalVariation b.totalVariation
      (halfOpenIntervalAt Sa.p ⟨k + 1, by omega⟩ ×ˢ halfOpenIntervalAt Sb.p ⟨k, hkm⟩) := by
  let γ := finiteMonotoneCoupling a.totalVariation b.totalVariation
  have hγ_coup : TauCeti.IsCoupling γ a.totalVariation b.totalVariation :=
    isCoupling_finiteMonotoneCoupling a.totalVariation b.totalVariation hmass
  let Ia := halfOpenIntervalAt Sa.p ⟨k + 1, by omega⟩
  let Ib := halfOpenIntervalAt Sb.p ⟨k, hkm⟩
  let La := Set.Iic (Sa.p ⟨k, hk_lt_n⟩)
  let Ua := La ∪ Ia
  let Lb := ⋃ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < k),
    halfOpenIntervalAt Sb.p i
  let Ub := Lb ∪ Ib
  have hUa_eq : Ua = if hk1 : k + 1 < n then Set.Iic (Sa.p ⟨k + 1, hk1⟩) else Set.univ := by
    have h1 := biUnion_le_halfOpenIntervalAt_eq Sa.monotone_cutPoints k hkn
    have h2 := biUnion_le_halfOpenIntervalAt_eq Sa.monotone_cutPoints (k + 1) (by omega)
    split_ifs at h1
    have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k + 1) =
        insert ⟨k + 1, by omega⟩ (Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.set_biUnion_insert, Set.union_comm, h1] at h2; exact h2
  have hUb_eq : Ub = if hkm' : k < m then Set.Iic (Sb.p ⟨k, hkm'⟩) else Set.univ := by
    have h2 := biUnion_le_halfOpenIntervalAt_eq Sb.monotone_cutPoints k hkm
    have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ k) =
        insert ⟨k, hkm⟩ (Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.set_biUnion_insert, Set.union_comm] at h2; exact h2
  have hUb_m : MeasurableSet Ub := by
    rw [hUb_eq]; split_ifs <;> [exact measurableSet_Iic; exact MeasurableSet.univ]
  have hγ_Ua_Ub : γ (Ua ×ˢ Ub) = min (a.totalVariation Ua) (b.totalVariation Ub) := by
    rw [hUa_eq, hUb_eq]
    split_ifs with hk1 hkm'
    · exact finiteMonotoneCoupling_Iic_prod_Iic a.totalVariation b.totalVariation hmass _ _
    · rw [hγ_coup.measure_prod_univ measurableSet_Iic, ← hmass,
        min_eq_left (measure_mono (subset_univ _))]
    · rw [hγ_coup.measure_univ_prod measurableSet_Iic, hmass,
        min_eq_right (measure_mono (subset_univ _))]
    · rw [Set.univ_prod_univ, hγ_coup.measure_univ_left.symm, hmass, min_self]
  have hγ_La_Ub : γ (La ×ˢ Ub) = min (a.totalVariation La) (b.totalVariation Ub) := by
    dsimp [La]; rw [hUb_eq]
    split_ifs with hkm'
    · exact finiteMonotoneCoupling_Iic_prod_Iic a.totalVariation b.totalVariation hmass _ _
    · rw [hγ_coup.measure_prod_univ measurableSet_Iic, ← hmass,
        min_eq_left (measure_mono (subset_univ _))]
  have hγ_Ia_Lb : γ (Ia ×ˢ Lb) = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hLb0 : Lb = ∅ := by simp [Lb]
      rw [hLb0, Set.prod_empty, measure_empty]
    · have hkm_prev : k - 1 < m := by omega
      have hkn_prev : k - 1 < n := by omega
      have hLb_Iic : Lb = Set.Iic (Sb.p ⟨k - 1, hkm_prev⟩) := by
        have h1 := biUnion_le_halfOpenIntervalAt_eq Sb.monotone_cutPoints (k - 1) (by omega)
        split_ifs at h1
        have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < k) =
            Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ k - 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [← h1]; dsimp [Lb]; rw [hfilt]
      have hcd : a.totalVariation (Set.Iic (Sa.p ⟨k - 1, hkn_prev⟩)) =
          b.totalVariation (Set.Iic (Sb.p ⟨k - 1, hkm_prev⟩)) := by
        rw [Sa.totalVariation_Iic_eq_sum ⟨k - 1, hkn_prev⟩,
          Sb.totalVariation_Iic_eq_sum ⟨k - 1, hkm_prev⟩]
        have hfiltA : Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k - 1) =
            Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) < k) := by
          ext i; simp; omega
        have hfiltB : Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ k - 1) =
            Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < k) := by
          ext i; simp; omega
        rw [hfiltA, hfiltB, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
          sum_abs_lt_eq_of_prev_eq Sa Sb (by omega) (by omega) hprev]
      have hIa_sub : Ia ⊆ Set.Ioi (Sa.p ⟨k - 1, hkn_prev⟩) := by
        intro x hx; rw [mem_halfOpenIntervalAt_iff] at hx
        exact lt_of_le_of_lt (Sa.monotone_cutPoints (Fin.mk_le_mk.2 (Nat.sub_le k 1)))
          (hx.1 (Nat.succ_pos k))
      rw [hLb_Iic]
      exact measure_mono_null (Set.prod_mono hIa_sub Subset.rfl)
        (finiteMonotoneCoupling_Ioi_prod_Iic_eq_zero a.totalVariation b.totalVariation hmass hcd)
  have hLa_disj_Ia : Disjoint La Ia := Set.disjoint_left.2 fun x hx1 hx2 ↦ by
    rw [mem_halfOpenIntervalAt_iff] at hx2; exact not_lt_of_ge hx1 (hx2.1 (Nat.succ_pos k))
  have hLb_disj_Ib : Disjoint Lb Ib := Set.disjoint_left.2 fun x hx1 hx2 ↦ by
    simp only [Lb, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion] at hx1
    obtain ⟨j, hjk, hxj⟩ := hx1
    exact Set.disjoint_left.1 (pairwise_disjoint_halfOpenIntervalAt Sb.monotone_cutPoints
      (Fin.ne_of_lt (Fin.mk_lt_mk.2 hjk))) hxj hx2
  let Mprev := ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) < k), |Sa.z i|
  have hMprev_nn : 0 ≤ Mprev := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMprev_eq_b :=
    (sum_abs_lt_eq_of_prev_eq Sa Sb (by omega) (by omega) hprev).symm
  have ha_La : a.totalVariation La = ENNReal.ofReal (Mprev + |Sa.z ⟨k, hkn⟩|) := by
    dsimp [La]; rw [Sa.totalVariation_Iic_eq_sum ⟨k, hk_lt_n⟩]
    have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ k) =
        insert ⟨k, hkn⟩ (Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_comm,
      ENNReal.ofReal_add hMprev_nn (abs_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  have ha_Ua : a.totalVariation Ua =
      ENNReal.ofReal (Mprev + |Sa.z ⟨k, hkn⟩| + |Sa.z ⟨k + 1, by omega⟩|) := by
    dsimp [Ua]
    rw [measure_union hLa_disj_Ia (measurableSet_halfOpenIntervalAt Sa.p _), ha_La,
      Sa.totalVariation_interval_eq ⟨k + 1, by omega⟩,
      ← ENNReal.ofReal_add (add_nonneg hMprev_nn (abs_nonneg _)) (abs_nonneg _)]
  have hb_Ub : b.totalVariation Ub = ENNReal.ofReal (Mprev + |Sb.z ⟨k, hkm⟩|) := by
    rw [hUb_eq]
    split_ifs with hkm'
    · rw [Sb.totalVariation_Iic_eq_sum ⟨k, hkm'⟩]
      have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ k) =
          insert ⟨k, hkm⟩ (Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), add_comm,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), hMprev_eq_b,
        ENNReal.ofReal_add hMprev_nn (abs_nonneg _)]
    · rw [Sb.totalVariation_univ_eq_sum]
      have hfilt : (Finset.univ : Finset (Fin (m + 1))) =
          insert ⟨k, hkm⟩ (Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < k)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), add_comm,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), hMprev_eq_b,
        ENNReal.ofReal_add hMprev_nn (abs_nonneg _)]
  have hLa_lt_Ua : a.totalVariation La < a.totalVariation Ua := by
    rw [ha_La, ha_Ua]
    refine (ENNReal.ofReal_lt_ofReal_iff (by
      linarith [abs_pos.2 (Sa.signature_ne_zero ⟨k + 1, by omega⟩),
        abs_nonneg (Sa.z ⟨k, hkn⟩)])).2 ?_
    linarith [abs_pos.2 (Sa.signature_ne_zero ⟨k + 1, by omega⟩)]
  have hLa_lt_Ub : a.totalVariation La < b.totalVariation Ub := by
    rw [ha_La, hb_Ub]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (by linarith [abs_pos.2 (Sb.signature_ne_zero ⟨k, hkm⟩)])).2 (by linarith)
  have hγ_Ua_Ub_gt : a.totalVariation La < γ (Ua ×ˢ Ub) := by
    rw [hγ_Ua_Ub]; exact lt_min hLa_lt_Ua hLa_lt_Ub
  have hdisj1 : Disjoint (La ×ˢ Ub) (Ia ×ˢ Ub) :=
    Set.disjoint_left.2 fun z hz1 hz2 ↦ Set.disjoint_left.1 hLa_disj_Ia hz1.1 hz2.1
  have hdisj2 : Disjoint (Ia ×ˢ Lb) (Ia ×ˢ Ib) :=
    Set.disjoint_left.2 fun z hz1 hz2 ↦ Set.disjoint_left.1 hLb_disj_Ib hz1.2 hz2.2
  have hsum_all : γ (Ua ×ˢ Ub) = a.totalVariation La + γ (Ia ×ˢ Ib) := by
    have hs1 : Ua ×ˢ Ub = (La ×ˢ Ub) ∪ (Ia ×ˢ Ub) := by dsimp [Ua]; rw [Set.union_prod]
    have hs2 : Ia ×ˢ Ub = (Ia ×ˢ Lb) ∪ (Ia ×ˢ Ib) := by dsimp [Ub]; rw [Set.prod_union]
    rw [hs1, measure_union hdisj1 ((measurableSet_halfOpenIntervalAt Sa.p _).prod hUb_m),
      hγ_La_Ub, min_eq_left hLa_lt_Ub.le, hs2,
      measure_union hdisj2 ((measurableSet_halfOpenIntervalAt Sa.p _).prod
        (measurableSet_halfOpenIntervalAt Sb.p _)), hγ_Ia_Lb, zero_add]
  by_contra hzero
  rw [nonpos_iff_eq_zero.1 (not_lt.1 hzero), add_zero] at hsum_all
  exact (ne_of_gt hγ_Ua_Ub_gt) hsum_all

/-- Contradiction in the same-sign, strictly smaller `|Sa.z k| < |Sb.z k|` regime. -/
private theorem contradiction_of_same_sign_lt_abs
    {a b : SignedMeasure ℝ} {n m k : ℕ}
    (Sa : SignaturePartition a n) (Sb : SignaturePartition b m)
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hkn : k < n + 1) (hkm : k < m + 1)
    (hprev : ∀ j < k, ∀ (hjn : j < n + 1) (hjm : j < m + 1), Sa.z ⟨j, hjn⟩ = Sb.z ⟨j, hjm⟩)
    (hsame_sign : 0 < Sa.z ⟨k, hkn⟩ * Sb.z ⟨k, hkm⟩)
    (habs : |Sa.z ⟨k, hkn⟩| < |Sb.z ⟨k, hkm⟩|)
    {γPos γNeg : Measure (ℝ × ℝ)}
    (hPos_fst : γPos.fst = a.toJordanDecomposition.posPart)
    (hPos_snd : γPos.snd = b.toJordanDecomposition.posPart)
    (hNeg_fst : γNeg.fst = a.toJordanDecomposition.negPart)
    (hNeg_snd : γNeg.snd = b.toJordanDecomposition.negPart)
    (hsum : γPos + γNeg = finiteMonotoneCoupling a.totalVariation b.totalVariation) :
    False := by
  have hk_lt_n : k < n := lt_of_prev_eq_of_abs_lt Sa Sb hmass hkn hkm hprev habs
  have hpos := pos_finiteMonotoneCoupling_next_block_of_lt_abs
    Sa Sb hmass hkn hkm hk_lt_n hprev habs
  have halt' : Sa.z ⟨k, hkn⟩ * Sa.z ⟨k + 1, by omega⟩ < 0 := by
    simpa [Fin.castSucc, Fin.succ] using Sa.alternating_signs ⟨k, hk_lt_n⟩
  have hopp_next : Sa.z ⟨k + 1, by omega⟩ * Sb.z ⟨k, hkm⟩ < 0 := by
    have hmul := mul_neg_of_neg_of_pos halt' hsame_sign
    have hsq : 0 < (Sa.z ⟨k, hkn⟩) ^ 2 := sq_pos_of_ne_zero (Sa.signature_ne_zero ⟨k, hkn⟩)
    have hrew : (Sa.z ⟨k, hkn⟩ * Sa.z ⟨k + 1, by omega⟩) *
        (Sa.z ⟨k, hkn⟩ * Sb.z ⟨k, hkm⟩) =
        (Sa.z ⟨k, hkn⟩) ^ 2 * (Sa.z ⟨k + 1, by omega⟩ * Sb.z ⟨k, hkm⟩) := by ring
    rw [hrew] at hmul; nlinarith
  exact (ne_of_gt hpos) (measure_block_eq_zero_of_opp_sign Sa Sb
    ⟨k + 1, by omega⟩ ⟨k, hkm⟩ hopp_next hPos_fst hPos_snd hNeg_fst hNeg_snd hsum)

/-- Core contradiction: if `a` and `b` have equal total variation and distinct finite-length
signatures `za ≠ zb`, then `finiteMonotoneCoupling ‖a‖ ‖b‖` cannot split into positive and
negative Jordan couplings `(γPos, γNeg)`. -/
private theorem not_exists_jordan_couplings_of_different_signature
    {a b : SignedMeasure ℝ} {za zb : List ℝ}
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (ha : HasFiniteSignature a za) (hb : HasFiniteSignature b zb)
    (hne : za ≠ zb)
    {γPos γNeg : Measure (ℝ × ℝ)}
    (hPos_fst : γPos.fst = a.toJordanDecomposition.posPart)
    (hPos_snd : γPos.snd = b.toJordanDecomposition.posPart)
    (hNeg_fst : γNeg.fst = a.toJordanDecomposition.negPart)
    (hNeg_snd : γNeg.snd = b.toJordanDecomposition.negPart)
    (hsum : γPos + γNeg = finiteMonotoneCoupling a.totalVariation b.totalVariation) :
    False := by
  classical
  have hpos_of_part : ∀ {c : SignedMeasure ℝ} {l : ℕ} (Sc : SignaturePartition c l),
      0 < c.totalVariation Set.univ := by
    intro c l Sc
    rw [Sc.totalVariation_univ_eq_sum]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (abs_pos.2 (Sc.signature_ne_zero 0)))
      (Finset.single_le_sum (f := fun i : Fin (l + 1) ↦ ENNReal.ofReal |Sc.z i|)
        (fun _ _ ↦ bot_le) (Finset.mem_univ (0 : Fin (l + 1))))
  rcases eq_or_ne za [] with rfl | hza_ne
  · obtain ⟨m, Sb, rfl⟩ := hb.exists_partition_of_ne_nil hne.symm
    have htv0 : a.totalVariation Set.univ = 0 := by simp [ha.eq_zero_of_nil, totalVariation_zero_eq]
    rw [hmass] at htv0; exact (ne_of_gt (hpos_of_part Sb)) htv0
  · rcases eq_or_ne zb [] with rfl | hzb_ne
    · obtain ⟨n, Sa, rfl⟩ := ha.exists_partition_of_ne_nil hza_ne
      have htv0 : b.totalVariation Set.univ = 0 := by
        simp [hb.eq_zero_of_nil, totalVariation_zero_eq]
      rw [← hmass] at htv0; exact (ne_of_gt (hpos_of_part Sa)) htv0
    · obtain ⟨n, Sa, rfl⟩ := ha.exists_partition_of_ne_nil hza_ne
      obtain ⟨m, Sb, rfl⟩ := hb.exists_partition_of_ne_nil hzb_ne
      let zA : ℕ → ℝ := fun k ↦ if hk : k < n + 1 then Sa.z ⟨k, hk⟩ else 0
      let zB : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then Sb.z ⟨k, hk⟩ else 0
      have hzA_lt : ∀ {j : ℕ} (hj : j < n + 1), zA j = Sa.z ⟨j, hj⟩ := by
        intro j hj; dsimp [zA]; split_ifs; rfl
      have hzB_lt : ∀ {j : ℕ} (hj : j < m + 1), zB j = Sb.z ⟨j, hj⟩ := by
        intro j hj; dsimp [zB]; split_ifs; rfl
      have hex_diff : ∃ k : ℕ, zA k ≠ zB k := by
        by_contra hall; push Not at hall
        have hnm : n = m := by
          rcases lt_trichotomy n m with hlt | heq | hgt
          · have h0 := hall (n + 1)
            have hA0 : zA (n + 1) = 0 := by dsimp [zA]; split_ifs <;> first | omega | rfl
            rw [hA0, hzB_lt (Nat.succ_lt_succ hlt)] at h0
            exact False.elim (Sb.signature_ne_zero ⟨n + 1, Nat.succ_lt_succ hlt⟩ h0.symm)
          · exact heq
          · have h0 := hall (m + 1)
            have hB0 : zB (m + 1) = 0 := by dsimp [zB]; split_ifs <;> first | omega | rfl
            rw [hzA_lt (Nat.succ_lt_succ hgt), hB0] at h0
            exact False.elim (Sa.signature_ne_zero ⟨m + 1, Nat.succ_lt_succ hgt⟩ h0)
        subst hnm
        exact hne (congrArg List.ofFn (funext fun i ↦ by
          have hi := hall (i : ℕ); rwa [hzA_lt i.isLt, hzB_lt i.isLt] at hi))
      let k : ℕ := Nat.find hex_diff
      have hk_ne : zA k ≠ zB k := Nat.find_spec hex_diff
      have hprev : ∀ j < k, ∀ (hjn : j < n + 1) (hjm : j < m + 1),
          Sa.z ⟨j, hjn⟩ = Sb.z ⟨j, hjm⟩ := by
        intro j hj hjn hjm
        have h := not_not.mp (Nat.find_min hex_diff hj)
        rwa [hzA_lt hjn, hzB_lt hjm] at h
      have hkn_or_km : k < n + 1 ∨ k < m + 1 := by
        by_contra hboth; push Not at hboth
        have hA0 : zA k = 0 := by dsimp [zA]; split_ifs <;> first | omega | rfl
        have hB0 : zB k = 0 := by dsimp [zB]; split_ifs <;> first | omega | rfl
        exact hk_ne (hA0.trans hB0.symm)
      have hkn : k < n + 1 := hkn_or_km.elim id fun hkm ↦
        lt_succ_of_prev_eq Sa Sb hmass hkm hprev
      have hkm : k < m + 1 := hkn_or_km.elim
        (fun hkn' ↦ lt_succ_of_prev_eq Sb Sa hmass.symm hkn'
          fun j hj hjm hjn ↦ (hprev j hj hjn hjm).symm) id
      have hzk_ne : Sa.z ⟨k, hkn⟩ ≠ Sb.z ⟨k, hkm⟩ := by rwa [← hzA_lt hkn, ← hzB_lt hkm]
      let γ := finiteMonotoneCoupling a.totalVariation b.totalVariation
      have hγ_coup := isCoupling_finiteMonotoneCoupling a.totalVariation b.totalVariation hmass
      rcases lt_trichotomy (Sa.z ⟨k, hkn⟩ * Sb.z ⟨k, hkm⟩) 0 with hopp | hzero_prod | hsame_sign
      · have hk0 : k = 0 := by
          by_contra hkpos
          have hprev0 := hprev (k - 1) (by omega) (by omega) (by omega)
          have h1 : Sa.z ⟨k - 1, by omega⟩ * Sa.z ⟨k, hkn⟩ < 0 := by
            convert Sa.alternating_signs ⟨k - 1, by omega⟩ using 3
            · ext; simp
            · ext; simp; omega
          have h2 : Sa.z ⟨k - 1, by omega⟩ * Sb.z ⟨k, hkm⟩ < 0 := by
            rw [hprev0]
            convert Sb.alternating_signs ⟨k - 1, by omega⟩ using 3
            · ext; simp
            · ext; simp; omega
          have hmul := mul_pos_of_neg_of_neg h1 h2
          have hsq : 0 < (Sa.z ⟨k - 1, by omega⟩) ^ 2 :=
            sq_pos_of_ne_zero (Sa.signature_ne_zero ⟨k - 1, by omega⟩)
          have hrew : (Sa.z ⟨k - 1, by omega⟩ * Sa.z ⟨k, hkn⟩) *
              (Sa.z ⟨k - 1, by omega⟩ * Sb.z ⟨k, hkm⟩) =
              (Sa.z ⟨k - 1, by omega⟩) ^ 2 * (Sa.z ⟨k, hkn⟩ * Sb.z ⟨k, hkm⟩) := by ring
          rw [hrew] at hmul; nlinarith
        let Ia0 := halfOpenIntervalAt Sa.p ⟨0, Nat.zero_lt_succ n⟩
        let Ib0 := halfOpenIntervalAt Sb.p ⟨0, Nat.zero_lt_succ m⟩
        have hγ_R0 : γ (Ia0 ×ˢ Ib0) = min (a.totalVariation Ia0) (b.totalVariation Ib0) := by
          have hIa0 : Ia0 = if hn : 0 < n then Set.Iic (Sa.p ⟨0, hn⟩) else Set.univ := by
            simp [Ia0, halfOpenIntervalAt_def]
          have hIb0 : Ib0 = if hm : 0 < m then Set.Iic (Sb.p ⟨0, hm⟩) else Set.univ := by
            simp [Ib0, halfOpenIntervalAt_def]
          rw [hIa0, hIb0]
          split_ifs with hn hm
          · exact finiteMonotoneCoupling_Iic_prod_Iic a.totalVariation b.totalVariation hmass _ _
          · rw [hγ_coup.measure_prod_univ measurableSet_Iic, ← hmass,
              min_eq_left (measure_mono (subset_univ _))]
          · rw [hγ_coup.measure_univ_prod measurableSet_Iic, hmass,
              min_eq_right (measure_mono (subset_univ _))]
          · rw [Set.univ_prod_univ, hγ_coup.measure_univ_left.symm, hmass, min_self]
        have hγ_R0_pos : 0 < γ (Ia0 ×ˢ Ib0) := by
          rw [hγ_R0, Sa.totalVariation_interval_eq _, Sb.totalVariation_interval_eq _]
          exact lt_min
            (ENNReal.ofReal_pos.2 (abs_pos.2 (Sa.signature_ne_zero _)))
            (ENNReal.ofReal_pos.2 (abs_pos.2 (Sb.signature_ne_zero _)))
        have h0a : (⟨k, hkn⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hk0
        have h0b : (⟨k, hkm⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hk0
        rw [h0a, h0b] at hopp
        exact (ne_of_gt hγ_R0_pos) (measure_block_eq_zero_of_opp_sign Sa Sb
          ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ m⟩ hopp
          hPos_fst hPos_snd hNeg_fst hNeg_snd hsum)
      · rcases mul_eq_zero.1 hzero_prod with hz1 | hz2
        · exact Sa.signature_ne_zero ⟨k, hkn⟩ hz1
        · exact Sb.signature_ne_zero ⟨k, hkm⟩ hz2
      · have habs_ne : |Sa.z ⟨k, hkn⟩| ≠ |Sb.z ⟨k, hkm⟩| := by
          intro habs_eq
          rcases abs_eq_abs.1 habs_eq with heq | hopp_eq
          · exact hzk_ne heq
          · rw [hopp_eq] at hsame_sign
            nlinarith [sq_nonneg (Sb.z ⟨k, hkm⟩)]
        rcases lt_or_gt_of_ne habs_ne with habs_lt | habs_gt
        · exact contradiction_of_same_sign_lt_abs Sa Sb hmass hkn hkm hprev
            hsame_sign habs_lt hPos_fst hPos_snd hNeg_fst hNeg_snd hsum
        · have hsum' : γPos.map Prod.swap + γNeg.map Prod.swap =
              finiteMonotoneCoupling b.totalVariation a.totalVariation := by
            rw [← Measure.map_add _ _ measurable_swap, hsum,
              map_swap_finiteMonotoneCoupling a.totalVariation b.totalVariation hmass]
          exact contradiction_of_same_sign_lt_abs Sb Sa hmass.symm hkm hkn
            (fun j hj hjm hjn ↦ (hprev j hj hjn hjm).symm) (by linarith) habs_gt
            (by rw [fst_map_swap, hPos_snd]) (by rw [snd_map_swap, hPos_fst])
            (by rw [fst_map_swap, hNeg_snd]) (by rw [snd_map_swap, hNeg_fst]) hsum'

/-- Theorem 5.5 (`thm:differentsignatures`): if `a` and `b` are signed measures on `ℝ` with equal
total-variation mass, equal net integral, and distinct finite-length signatures `za ≠ zb`, then for
any strictly convex nonnegative difference cost `c(x, y) = h(y - x)` there is no optimal transport
kernel connecting `a` to `b` on any domain `S`. -/
theorem not_areConnectedByOptimalTransportKernelOn_of_different_signature
    {a b : SignedMeasure ℝ} {za zb : List ℝ}
    (hmass : a.totalVariation Set.univ = b.totalVariation Set.univ)
    (hint : a Set.univ = b Set.univ)
    (ha : HasFiniteSignature a za) (hb : HasFiniteSignature b zb)
    (hne : za ≠ zb)
    {h : ℝ → ℝ} (hh : StrictConvexOn ℝ Set.univ h) (h0 : ∀ t, 0 ≤ h t) :
    ∀ S, ¬ AreConnectedByOptimalTransportKernelOn
      (fun p : ℝ × ℝ ↦ h (p.2 - p.1)) S a b := by
  intro S hconn
  rw [areConnectedByOptimalTransportKernelOn_iff] at hconn
  obtain ⟨K, hMarkov, hK_opt, haS, hfin_k, hbind⟩ := hconn
  let c : ℝ × ℝ → ℝ := fun p ↦ h (p.2 - p.1)
  obtain ⟨hbind_pos, hbind_neg⟩ :=
    bind_posPart_and_negPart_eq_of_signedKernelBind hmass hint hbind
  have hbind_tot : K ∘ₘ a.totalVariation = b.totalVariation := by
    rw [SignedMeasure.totalVariation, Measure.comp_add, hbind_pos, hbind_neg,
      SignedMeasure.totalVariation]
  let γ := a.totalVariation ⊗ₘ K
  have hfin_k' : ∫⁻ z, ennrealCost c z ∂γ ≠ ⊤ := by
    rwa [← kantorovichFunctional_def]
  have htc_K : TauCeti.transportCost (ennrealCost c)
      a.totalVariation (K ∘ₘ a.totalVariation) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_k'
      (TauCeti.transportCost_le_lintegral
        (TauCeti.isCoupling_compProd a.totalVariation K) (ennrealCost c))
  rw [isOptimalTransportKernelOn_iff] at hK_opt
  have hopt_K := hK_opt.2 a.totalVariation haS htc_K
  rw [hbind_tot] at hopt_K htc_K
  have hγ_mon : γ = finiteMonotoneCoupling a.totalVariation b.totalVariation := by
    rw [ennrealCost_def] at hopt_K htc_K
    exact eq_finiteMonotoneCoupling_of_isOptimalCoupling_of_strictConvexOn
      a.totalVariation b.totalVariation hmass hh h0 htc_K hopt_K
  let γPos := a.toJordanDecomposition.posPart ⊗ₘ K
  let γNeg := a.toJordanDecomposition.negPart ⊗ₘ K
  have hPos_fst : γPos.fst = a.toJordanDecomposition.posPart := Measure.fst_compProd _ _
  have hPos_snd : γPos.snd = b.toJordanDecomposition.posPart := by
    rw [Measure.snd_compProd, hbind_pos]
  have hNeg_fst : γNeg.fst = a.toJordanDecomposition.negPart := Measure.fst_compProd _ _
  have hNeg_snd : γNeg.snd = b.toJordanDecomposition.negPart := by
    rw [Measure.snd_compProd, hbind_neg]
  have hsum : γPos + γNeg = finiteMonotoneCoupling a.totalVariation b.totalVariation := by
    dsimp [γPos, γNeg]
    rw [← Measure.compProd_add_left, SignedMeasure.totalVariation]
    exact hγ_mon
  exact not_exists_jordan_couplings_of_different_signature
    hmass ha hb hne hPos_fst hPos_snd hNeg_fst hNeg_snd hsum

/-! ### Mass-Destruction Example -/

/-- Mass-destruction example (`main.tex` lines 813–819): the constant Dirac kernel
`K(x, ·) = δ_1` is an optimal transport kernel for every nonnegative real cost `c` (since every
coupling of `μ` and `K ∘ₘ μ` equals `μ ⊗ₘ K`), sends `μ₀ = \mathscr{L}\restriction_{[0, 2]}` to
`2 δ_1`, and maps the signed measure `a = \mathscr{L}\restriction_{[0, 1]} -
\mathscr{L}\restriction_{(1, 2]}` of total variation `2` and net integral `0` to `0`. -/
theorem massDestruction_diracKernel_example :
    let K : Kernel ℝ ℝ := Kernel.const ℝ (Measure.dirac (1 : ℝ))
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 2)
    let a : SignedMeasure ℝ :=
      (volume.restrict (Set.Icc (0 : ℝ) 1)).toSignedMeasure -
        (volume.restrict (Set.Ioc (1 : ℝ) 2)).toSignedMeasure
    (∀ c : ℝ × ℝ → ℝ, (∀ z, 0 ≤ c z) → IsOptimalTransportKernel (ennrealCost c) K) ∧
      K ∘ₘ μ₀ = (2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) ∧
      a.totalVariation Set.univ = 2 ∧
      a Set.univ = 0 ∧
      signedKernelBind a K = 0 := by
  intro K μ₀ a
  have hbind_const : ∀ μ : Measure ℝ, K ∘ₘ μ = (μ Set.univ) • Measure.dirac (1 : ℝ) := by
    intro μ
    ext B hB
    rw [Measure.bind_apply hB (Kernel.aemeasurable _), smul_apply, smul_eq_mul]
    simp [K, lintegral_const, mul_comm]
  have hopt_all : ∀ c : ℝ × ℝ → ℝ, (∀ z, 0 ≤ c z) →
      IsOptimalTransportKernel (ennrealCost c) K := by
    intro c _
    rw [isOptimalTransportKernel_iff]
    refine ⟨inferInstance, fun μ _ _ ↦ ?_⟩
    rw [TauCeti.isOptimalCoupling_iff]
    refine ⟨TauCeti.isCoupling_compProd μ K, fun π hπ ↦ ?_⟩
    have : IsFiniteMeasure (K ∘ₘ μ) := by
      rw [hbind_const μ]
      exact ⟨by simp [measure_lt_top μ Set.univ]⟩
    have : IsFiniteMeasure π := hπ.isFiniteMeasure
    have hπ_eq : π = μ ⊗ₘ K := by
      refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
      by_cases h1B : (1 : ℝ) ∈ B
      · have hBc_zero : (K ∘ₘ μ) Bᶜ = 0 := by
          simp [hbind_const μ, Measure.dirac_apply' (1 : ℝ) hB.compl, h1B]
        have hπ_Bc : π (A ×ˢ Bᶜ) = 0 := by
          refine measure_mono_null (Set.prod_mono (subset_univ A) Subset.rfl) ?_
          rw [Set.univ_prod, ← Measure.snd_apply hB.compl, hπ.snd_eq, hBc_zero]
        have hsplit : A ×ˢ Set.univ = (A ×ˢ B) ∪ (A ×ˢ Bᶜ) := by
          rw [← Set.prod_union, Set.union_compl_self]
        have hdisj : Disjoint (A ×ˢ B) (A ×ˢ Bᶜ) :=
          Set.disjoint_left.2 fun z ⟨_, hz1⟩ ⟨_, hz2⟩ ↦ hz2 hz1
        have hπ_AB : π (A ×ˢ B) = μ A := by
          have hu := hπ.measure_prod_univ hA
          rw [hsplit, measure_union hdisj (hA.prod hB.compl), hπ_Bc, add_zero] at hu
          exact hu
        rw [hπ_AB, Measure.compProd_apply_prod hA hB]
        simp [K, Measure.dirac_apply' (1 : ℝ) hB, h1B]
      · have hB_zero : (K ∘ₘ μ) B = 0 := by
          simp [hbind_const μ, Measure.dirac_apply' (1 : ℝ) hB, h1B]
        have hπ_AB : π (A ×ˢ B) = 0 := by
          refine measure_mono_null (Set.prod_mono (subset_univ A) Subset.rfl) ?_
          rw [Set.univ_prod, ← Measure.snd_apply hB, hπ.snd_eq, hB_zero]
        rw [hπ_AB, Measure.compProd_apply_prod hA hB]
        simp [K, Measure.dirac_apply' (1 : ℝ) hB, h1B]
    rw [hπ_eq]
  have hμ₀_univ : μ₀ Set.univ = 2 := by simp [μ₀, Real.volume_Icc]
  have hbind_μ₀ : K ∘ₘ μ₀ = (2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
    rw [hbind_const μ₀, hμ₀_univ]
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μ₂ : Measure ℝ := volume.restrict (Set.Ioc (1 : ℝ) 2)
  have hμ₁_univ : μ₁ Set.univ = 1 := by simp [μ₁, Real.volume_Icc]
  have hμ₂_univ : μ₂ Set.univ = 1 := by simp [μ₂, Real.volume_Ioc]; norm_num
  have : IsFiniteMeasure μ₁ := ⟨by simp [hμ₁_univ]⟩
  have : IsFiniteMeasure μ₂ := ⟨by simp [hμ₂_univ]⟩
  have ha_univ : a Set.univ = 0 := by
    dsimp [a]
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      measureReal_def, measureReal_def, hμ₁_univ, hμ₂_univ]
    norm_num
  have hbind_a : signedKernelBind a K = 0 := by
    have h1 : (K ∘ₘ μ₁).toSignedMeasure = (Measure.dirac (1 : ℝ)).toSignedMeasure :=
      Measure.toSignedMeasure_congr (by rw [hbind_const μ₁, hμ₁_univ, one_smul])
    have h2 : (K ∘ₘ μ₂).toSignedMeasure = (Measure.dirac (1 : ℝ)).toSignedMeasure :=
      Measure.toSignedMeasure_congr (by rw [hbind_const μ₂, hμ₂_univ, one_smul])
    dsimp [a]
    rw [signedKernelBind_toSignedMeasure_sub μ₁ μ₂ K, h1, h2, sub_self]
  have ha_tv : a.totalVariation Set.univ = 2 := by
    have hbal_sm : (μ₁ + a.toJordanDecomposition.negPart).toSignedMeasure =
        (μ₂ + a.toJordanDecomposition.posPart).toSignedMeasure := by
      rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, add_comm μ₂.toSignedMeasure]
      exact (sub_eq_sub_iff_add_eq_add.1 a.toSignedMeasure_toJordanDecomposition).symm
    have hbal : μ₁ + a.toJordanDecomposition.negPart = μ₂ + a.toJordanDecomposition.posPart :=
      Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 hbal_sm
    have huniv_bal := congrArg (fun ρ : Measure ℝ ↦ ρ Set.univ) hbal
    simp only [add_apply, hμ₁_univ, hμ₂_univ] at huniv_bal
    have hpos_eq_neg : a.toJordanDecomposition.posPart Set.univ =
        a.toJordanDecomposition.negPart Set.univ :=
      (ENNReal.add_right_inj (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).1 huniv_bal.symm
    obtain ⟨F, hFm, hposF, hnegFc⟩ := a.toJordanDecomposition.mutuallySingular
    have hpos_le1 : a.toJordanDecomposition.posPart Set.univ ≤ 1 := by
      have hbal_Fc := congrArg (fun ρ : Measure ℝ ↦ ρ Fᶜ) hbal
      simp only [add_apply, hnegFc, add_zero] at hbal_Fc
      rw [← measure_add_measure_compl hFm (μ := a.toJordanDecomposition.posPart), hposF, zero_add]
      exact le_trans le_add_self (hbal_Fc.symm.trans_le (hμ₁_univ ▸ measure_mono (subset_univ _)))
    have hpos_ge1 : (1 : ℝ≥0∞) ≤ a.toJordanDecomposition.posPart Set.univ := by
      have hbal_Icc := congrArg (fun ρ : Measure ℝ ↦ ρ (Set.Icc (0 : ℝ) 1)) hbal
      have hμ₂_Icc : μ₂ (Set.Icc (0 : ℝ) 1) = 0 := by
        have hemp : Set.Icc (0 : ℝ) 1 ∩ Set.Ioc (1 : ℝ) 2 = ∅ :=
          Set.eq_empty_of_forall_notMem fun x ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ not_lt_of_ge h1 h2
        rw [Measure.restrict_apply measurableSet_Icc, hemp, measure_empty]
      have hμ₁_Icc : μ₁ (Set.Icc (0 : ℝ) 1) = 1 := by simp [μ₁, Real.volume_Icc]
      simp only [add_apply, hμ₂_Icc, hμ₁_Icc, zero_add] at hbal_Icc
      exact (self_le_add_right _ _).trans
        (hbal_Icc.trans_le (measure_mono (subset_univ _)))
    rw [SignedMeasure.totalVariation, add_apply, ← hpos_eq_neg, le_antisymm hpos_le1 hpos_ge1]
    norm_num
  exact ⟨hopt_all, hbind_μ₀, ha_tv, ha_univ, hbind_a⟩

end Papers.arxiv_2210_03776
