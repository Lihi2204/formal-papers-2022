module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v2), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.Framework

/-!
# The $I_{\BROJA}$ and $I_{\dep}$ Bivariate Information Decompositions

Formalizes the Bertschinger–Rauh–Olbrich–Jost–Ay ($I_{\BROJA}$, ) and
James–Emenheiser–Crutchfield ($I_{\dep}$, ) bivariate information decompositions
from Section 2 of `arXiv:2204.10982v2`.

## Main declarations

- **Marginal-preserving polytopes & conditional-independence coupling**: `deltaSet`,
  `isClosed_deltaSet`, `isCompact_deltaSet`, `pmfConvexComb_mem_deltaSet`, `condIndepTriple`,
  `condIndepTriple_mem_deltaSet`, `entropy_le_entropy_condIndepTriple`, `cmiSYZ_condIndepTriple`.
- **The $I_{\BROJA}$ decomposition**: `uIYBROJA`, `uIZBROJA`,
  `exists_isMin_uIYBROJA`, `isConsistentUI_broja`, `sIBROJA`, `cIBROJA`, `pidBROJA`,
  `isNonnegBivariatePID_broja`.
- **The $I_{\dep}$ decomposition**: `delta2Set`, `isClosed_delta2Set`,
  `isCompact_delta2Set`, `pmfConvexComb_mem_delta2Set`, `pDelta`, `pDelta_mem_delta2Set`,
  `entropy_le_entropy_pDelta`, `pDelta_swapYZ`, `cmiSYZ_pDelta_le_cmiSYZ`, `uIYDep`, `uIZDep`,
  `isConsistentUI_dep`, `sIDep`, `cIDep`, `pidDep`, `isNonnegBivariatePID_dep`.

## Source correspondence

- `CAD-PID.tex` (Section 2  and
  ).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section MarginalPolytopes

/-- The polytope `Δ_P = {Q : Q(S, Y) = P(S, Y) ∧ Q(S, Z) = P(S, Z)}`. -/
def deltaSet {S Y Z : Type*} (P : PMF (S × Y × Z)) : Set (PMF (S × Y × Z)) :=
  { Q : PMF (S × Y × Z) | margSY Q = margSY P ∧ margSZ Q = margSZ P }

lemma deltaSet_def {S Y Z : Type*} (P : PMF (S × Y × Z)) :
    deltaSet P = { Q : PMF (S × Y × Z) | margSY Q = margSY P ∧ margSZ Q = margSZ P } := rfl

lemma self_mem_deltaSet {S Y Z : Type*} (P : PMF (S × Y × Z)) : P ∈ deltaSet P := ⟨rfl, rfl⟩

lemma swapYZ_mem_deltaSet_iff {S Y Z : Type*} {P Q : PMF (S × Y × Z)} :
    swapYZ Q ∈ deltaSet (swapYZ P) ↔ Q ∈ deltaSet P := by
  simp only [deltaSet_def, Set.mem_ofPred_eq, margSY_swapYZ, margSZ_swapYZ, and_comm]

lemma isClosed_deltaSet {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : IsClosed (deltaSet P) :=
  (isClosed_eq continuous_margSY continuous_const).inter
    (isClosed_eq continuous_margSZ continuous_const)

lemma isCompact_deltaSet {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : IsCompact (deltaSet P) :=
  (isClosed_deltaSet P).isCompact

lemma pmfConvexComb_mem_deltaSet {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    {P Q₁ Q₂ : PMF (S × Y × Z)} (hQ₁ : Q₁ ∈ deltaSet P) (hQ₂ : Q₂ ∈ deltaSet P)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pmfConvexComb t ht0 ht1 Q₁ Q₂ ∈ deltaSet P := by
  refine ⟨pmf_ext_prob fun ⟨s, y⟩ ↦ ?_, pmf_ext_prob fun ⟨s, z⟩ ↦ ?_⟩
  · rw [prob_margSY, prob_margSY]
    simp_rw [prob_pmfConvexComb, Finset.sum_add_distrib, ← Finset.mul_sum, ← prob_margSY,
      hQ₁.1, hQ₂.1]
    ring
  · rw [prob_margSZ, prob_margSZ]
    simp_rw [prob_pmfConvexComb, Finset.sum_add_distrib, ← Finset.mul_sum, ← prob_margSZ,
      hQ₁.2, hQ₂.2]
    ring

lemma margS_eq_of_mem_deltaSet {S Y Z : Type*} {P Q : PMF (S × Y × Z)} (hQ : Q ∈ deltaSet P) :
    margS Q = margS P := by
  rw [← margSY_fst Q, hQ.1, margSY_fst P]

lemma miSY_eq_of_mem_deltaSet {S Y Z : Type*} [Fintype S] [Fintype Y] [Finite Z]
    {P Q : PMF (S × Y × Z)} (hQ : Q ∈ deltaSet P) : miSY Q = miSY P := by
  let _ := Fintype.ofFinite Z
  rw [miSY_def, hQ.1, miSY_def]

lemma miSZ_eq_of_mem_deltaSet {S Y Z : Type*} [Fintype S] [Finite Y] [Fintype Z]
    {P Q : PMF (S × Y × Z)} (hQ : Q ∈ deltaSet P) : miSZ Q = miSZ P := by
  let _ := Fintype.ofFinite Y
  rw [miSZ_def, hQ.2, miSZ_def]

/-- Conditional-independence coupling `P_{Y-S-Z}(s, y, z) = P(s, y) P(s, z) / P(s)`. -/
def condIndepTriple {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : PMF (S × Y × Z) :=
  pmfOfReal (fun x : S × Y × Z ↦
      prob (margSY P) (x.1, x.2.1) * prob (margSZ P) (x.1, x.2.2) / prob (margS P) x.1)
    (fun x ↦ div_nonneg (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _)) (prob_nonneg _ _))
    (by
      rw [Fintype.sum_prod_type]
      calc ∑ s : S, ∑ x : Y × Z,
              prob (margSY P) (s, x.1) * prob (margSZ P) (s, x.2) / prob (margS P) s
          = ∑ s : S, (∑ y : Y, prob (margSY P) (s, y)) *
              (∑ z : Z, prob (margSZ P) (s, z)) / prob (margS P) s := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [Fintype.sum_prod_type]
                simp_rw [← Finset.sum_div]
                rw [Finset.sum_mul_sum]
        _ = ∑ s : S, prob (margS P) s := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                have hy : ∑ y : Y, prob (margSY P) (s, y) = prob (margS P) s := by
                  rw [← margSY_fst P, prob_map_fst]
                have hz : ∑ z : Z, prob (margSZ P) (s, z) = prob (margS P) s := by
                  rw [← margSZ_fst P, prob_map_fst]
                rw [hy, hz]
                by_cases hs : prob (margS P) s = 0
                · simp [hs]
                · exact mul_div_cancel_right₀ _ hs
        _ = 1 := sum_prob_eq_one _)

@[simp, grind =]
lemma prob_condIndepTriple {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) (s : S) (y : Y) (z : Z) :
    prob (condIndepTriple P) (s, y, z) =
      prob (margSY P) (s, y) * prob (margSZ P) (s, z) / prob (margS P) s := by
  rw [condIndepTriple, prob_pmfOfReal]

lemma condIndepTriple_swapYZ {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    condIndepTriple (swapYZ P) = swapYZ (condIndepTriple P) := by
  refine pmf_ext_prob fun ⟨s, z, y⟩ ↦ ?_
  rw [prob_swapYZ, prob_condIndepTriple, prob_condIndepTriple, margSY_swapYZ, margSZ_swapYZ,
    margS_swapYZ, mul_comm (prob (margSZ P) (s, z)) (prob (margSY P) (s, y))]

lemma margSY_condIndepTriple {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : margSY (condIndepTriple P) = margSY P := by
  refine pmf_ext_prob fun ⟨s, y⟩ ↦ ?_
  rw [prob_margSY]
  simp_rw [prob_condIndepTriple, ← Finset.sum_div, ← Finset.mul_sum]
  have hz : ∑ z : Z, prob (margSZ P) (s, z) = prob (margS P) s := by
    rw [← margSZ_fst P, prob_map_fst]
  rw [hz]
  by_cases hs : prob (margS P) s = 0
  · have hsy0 : prob (margSY P) (s, y) = 0 := by
      rw [← margSY_fst P] at hs
      exact prob_eq_zero_of_map_fst_eq_zero hs y
    simp [hs, hsy0]
  · exact mul_div_cancel_right₀ _ hs

lemma margSZ_condIndepTriple {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : margSZ (condIndepTriple P) = margSZ P := by
  have h := margSY_condIndepTriple (swapYZ P)
  rwa [condIndepTriple_swapYZ, margSY_swapYZ, margSY_swapYZ] at h

lemma condIndepTriple_mem_deltaSet {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : condIndepTriple P ∈ deltaSet P :=
  ⟨margSY_condIndepTriple P, margSZ_condIndepTriple P⟩

/-- `P_{Y-S-Z}` uniquely maximizes Shannon entropy over `deltaSet P`. -/
theorem entropy_le_entropy_condIndepTriple {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    {P Q : PMF (S × Y × Z)} (hQ : Q ∈ deltaSet P) :
    entropy Q ≤ entropy (condIndepTriple P) := by
  let M := condIndepTriple P
  have hmSY : margSY M = margSY P := margSY_condIndepTriple P
  have hmSZ : margSZ M = margSZ P := margSZ_condIndepTriple P
  have hmS : margS M = margS P := margS_eq_of_mem_deltaSet (condIndepTriple_mem_deltaSet P)
  have hqS : margS Q = margS P := margS_eq_of_mem_deltaSet hQ
  have hac : ∀ x : S × Y × Z, prob M x = 0 → prob Q x = 0 := by
    rintro ⟨s, y, z⟩ hMx
    rw [prob_condIndepTriple, div_eq_zero_iff, mul_eq_zero] at hMx
    rcases hMx with (hsy | hsz) | hs
    · rw [← hQ.1, prob_margSY] at hsy
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦ prob_nonneg Q (s, y, z')).1 hsy z
        (Finset.mem_univ z)
    · rw [← hQ.2, prob_margSZ] at hsz
      exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ prob_nonneg Q (s, y', z)).1 hsz y
        (Finset.mem_univ y)
    · rw [← hqS, prob_margS] at hs
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
        Finset.sum_nonneg fun z' _ ↦ prob_nonneg Q (s, y', z')).1 hs y (Finset.mem_univ y)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦ prob_nonneg Q (s, y, z')).1 hy0 z
        (Finset.mem_univ z)
  have hcross : ∀ R ∈ deltaSet P,
      (∑ x : S × Y × Z, prob R x * Real.log (prob M x)) =
        (∑ p : S × Y, prob (margSY P) p * Real.log (prob (margSY P) p)) +
          (∑ p : S × Z, prob (margSZ P) p * Real.log (prob (margSZ P) p)) -
          ∑ s : S, prob (margS P) s * Real.log (prob (margS P) s) := by
    intro R hR
    have hrS : margS R = margS P := margS_eq_of_mem_deltaSet hR
    have hsplit : ∀ s : S, ∀ y : Y, ∀ z : Z,
        prob R (s, y, z) * Real.log (prob M (s, y, z)) =
          prob R (s, y, z) * Real.log (prob (margSY P) (s, y)) +
            prob R (s, y, z) * Real.log (prob (margSZ P) (s, z)) -
            prob R (s, y, z) * Real.log (prob (margS P) s) := fun s y z ↦ by
      by_cases hR0 : prob R (s, y, z) = 0
      · simp [hR0]
      · have hR_pos : 0 < prob R (s, y, z) := lt_of_le_of_ne (prob_nonneg R _) (Ne.symm hR0)
        have hsy_pos : 0 < prob (margSY P) (s, y) := by
          rw [← hR.1, prob_margSY]
          exact lt_of_lt_of_le hR_pos (Finset.single_le_sum
            (fun z' _ ↦ prob_nonneg R (s, y, z')) (Finset.mem_univ z))
        have hsz_pos : 0 < prob (margSZ P) (s, z) := by
          rw [← hR.2, prob_margSZ]
          exact lt_of_lt_of_le hR_pos (Finset.single_le_sum
            (fun y' _ ↦ prob_nonneg R (s, y', z)) (Finset.mem_univ y))
        have hs_pos : 0 < prob (margS P) s := by
          rw [← hrS, margS_def]
          exact lt_of_lt_of_le hR_pos (prob_le_prob_map_fst R s (y, z))
        rw [prob_condIndepTriple, Real.log_div (mul_pos hsy_pos hsz_pos).ne' hs_pos.ne',
          Real.log_mul hsy_pos.ne' hsz_pos.ne']
        ring
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ s : S, ∑ y : Y, ∑ z : Z, prob R (s, y, z) * Real.log (prob (margSY P) (s, y))) =
        ∑ p : S × Y, prob (margSY P) p * Real.log (prob (margSY P) p) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, ← prob_margSY R s y, hR.1]
    have h2 : (∑ s : S, ∑ y : Y, ∑ z : Z, prob R (s, y, z) * Real.log (prob (margSZ P) (s, z))) =
        ∑ p : S × Z, prob (margSZ P) p * Real.log (prob (margSZ P) p) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.sum_mul, ← prob_margSZ R s z, hR.2]
    have h3 : (∑ s : S, ∑ y : Y, ∑ z : Z, prob R (s, y, z) * Real.log (prob (margS P) s)) =
        ∑ s : S, prob (margS P) s * Real.log (prob (margS P) s) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp_rw [← Finset.sum_mul]
      rw [← prob_margS R s, hrS]
    rw [h1, h2, h3, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hkl_nn : 0 ≤ klDivReal Q M := klDivReal_nonneg_of_ac Q M hac
  have hkl_eq : klDivReal Q M = entropy M - entropy Q := by
    rw [klDivReal_def, entropy_def, entropy_def]
    have htermQ : ∀ x : S × Y × Z, prob Q x * Real.log (prob Q x / prob M x) =
        prob Q x * Real.log (prob Q x) - prob Q x * Real.log (prob M x) := fun x ↦ by
      by_cases hx0 : prob Q x = 0
      · simp [hx0]
      · have hx_pos : 0 < prob Q x := lt_of_le_of_ne (prob_nonneg Q x) (Ne.symm hx0)
        have hm_pos : 0 < prob M x := by
          by_contra hm0
          push Not at hm0
          exact hx0 (hac x (le_antisymm hm0 (prob_nonneg M x)))
        rw [Real.log_div hx_pos.ne' hm_pos.ne', mul_sub]
    simp_rw [htermQ, Finset.sum_sub_distrib, hcross Q hQ,
      ← hcross M (condIndepTriple_mem_deltaSet P)]
    simp_rw [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
    ring
  linarith

private lemma cmiSYZ_eq_sum_log_triple {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (Q : PMF (S × Y × Z)) :
    cmiSYZ Q = ∑ z : Z, ∑ y : Y, ∑ s : S, prob Q (s, y, z) *
      Real.log (prob Q (s, y, z) * prob (margZ Q) z /
        (prob (margSZ Q) (s, z) * prob (margYZ Q) (y, z))) := by
  rw [cmiSYZ_def, condMutualInfo_def, condEntropy_def, condEntropy_def, condEntropy_def]
  have hmap1 : (Q.map fun x : S × Y × Z ↦ (x.1, x.2.2)).map Prod.snd = margZ Q := by
    rw [PMF.map_comp]; rfl
  have hmap2 : (Q.map fun x : S × Y × Z ↦ (x.2.1, x.2.2)).map Prod.snd = margZ Q := by
    rw [PMF.map_comp]; rfl
  have hmap12 : (Q.map fun x : S × Y × Z ↦ ((x.1, x.2.1), x.2.2)).map Prod.snd = margZ Q := by
    rw [PMF.map_comp]; rfl
  have hp1 : Q.map (fun x : S × Y × Z ↦ (x.1, x.2.2)) = margSZ Q := (margSZ_def Q).symm
  have hp2 : Q.map (fun x : S × Y × Z ↦ (x.2.1, x.2.2)) = margYZ Q := (margYZ_def Q).symm
  rw [hmap1, hmap2, hmap12, hp1, hp2]
  have hs1 : ∑ z : Z, ∑ s : S, prob (margSZ Q) (s, z) *
      Real.log (prob (margZ Q) z / prob (margSZ Q) (s, z)) =
      ∑ z : Z, ∑ y : Y, ∑ s : S, prob Q (s, y, z) *
        Real.log (prob (margZ Q) z / prob (margSZ Q) (s, z)) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_mul, ← prob_margSZ Q s z]
  have hs2 : ∑ z : Z, ∑ y : Y, prob (margYZ Q) (y, z) *
      Real.log (prob (margZ Q) z / prob (margYZ Q) (y, z)) =
      ∑ z : Z, ∑ y : Y, ∑ s : S, prob Q (s, y, z) *
        Real.log (prob (margZ Q) z / prob (margYZ Q) (y, z)) := by
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← prob_margYZ Q y z]
  have hs12 : ∑ z : Z, ∑ x : S × Y,
      prob (Q.map fun w : S × Y × Z ↦ ((w.1, w.2.1), w.2.2)) (x, z) *
      Real.log (prob (margZ Q) z /
        prob (Q.map fun w : S × Y × Z ↦ ((w.1, w.2.1), w.2.2)) (x, z)) =
      ∑ z : Z, ∑ y : Y, ∑ s : S, prob Q (s, y, z) *
        Real.log (prob (margZ Q) z / prob Q (s, y, z)) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have heq : prob (Q.map fun w : S × Y × Z ↦ ((w.1, w.2.1), w.2.2)) ((s, y), z) =
        prob Q (s, y, z) := by
      classical
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
      simp
    rw [heq]
  rw [hs1, hs2, hs12]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hp0 : prob Q (s, y, z) = 0
  · simp [hp0]
  · have hp_pos : 0 < prob Q (s, y, z) := lt_of_le_of_ne (prob_nonneg Q _) (Ne.symm hp0)
    have hsz_pos : 0 < prob (margSZ Q) (s, z) := by
      rw [prob_margSZ]
      exact lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun y' _ ↦ prob_nonneg Q (s, y', z))
        (Finset.mem_univ y))
    have hyz_pos : 0 < prob (margYZ Q) (y, z) := by
      rw [prob_margYZ]
      exact lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun s' _ ↦ prob_nonneg Q (s', y, z))
        (Finset.mem_univ s))
    have hz_pos : 0 < prob (margZ Q) z := by
      rw [← margSZ_snd Q]
      exact lt_of_lt_of_le hsz_pos (prob_le_prob_map_snd (margSZ Q) s z)
    rw [Real.log_div hz_pos.ne' hsz_pos.ne', Real.log_div hz_pos.ne' hyz_pos.ne',
      Real.log_div hz_pos.ne' hp0,
      Real.log_div (mul_pos hp_pos hz_pos).ne' (mul_pos hsz_pos hyz_pos).ne',
      Real.log_mul hp0 hz_pos.ne', Real.log_mul hsz_pos.ne' hyz_pos.ne']
    ring

lemma cmiSYZ_condIndepTriple {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    cmiSYZ (condIndepTriple P) = miSY P - mutualInfo (margYZ (condIndepTriple P)) := by
  let M := condIndepTriple P
  have hmSY : margSY M = margSY P := margSY_condIndepTriple P
  have hmSZ : margSZ M = margSZ P := margSZ_condIndepTriple P
  have hmS : margS M = margS P := by rw [← margSY_fst M, hmSY, margSY_fst P]
  have hmY : margY M = margY P := by rw [← margSY_snd M, hmSY, margSY_snd P]
  have hmZ : margZ M = margZ P := by rw [← margSZ_snd M, hmSZ, margSZ_snd P]
  have h1 : miSY P = ∑ z : Z, ∑ y : Y, ∑ s : S, prob M (s, y, z) *
      Real.log (prob (margSY P) (s, y) / (prob (margS P) s * prob (margY P) y)) := by
    rw [miSY_def, mutualInfo_eq_klDiv_prod, Fintype.sum_prod_type, margSY_fst, margSY_snd,
      Finset.sum_comm]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    calc ∑ s : S, ∑ y : Y, prob (margSY P) (s, y) *
            Real.log (prob (margSY P) (s, y) / (prob (margS P) s * prob (margY P) y))
        = ∑ y : Y, ∑ s : S, (∑ z : Z, prob M (s, y, z)) *
            Real.log (prob (margSY P) (s, y) / (prob (margS P) s * prob (margY P) y)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              rw [← prob_margSY M s y, hmSY]
      _ = ∑ z : Z, ∑ y : Y, ∑ s : S, prob M (s, y, z) *
            Real.log (prob (margSY P) (s, y) / (prob (margS P) s * prob (margY P) y)) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm (f := fun s z ↦
                prob M (s, y, z) * Real.log (prob (margSY P) (s, y) /
                  (prob (margS P) s * prob (margY P) y)))]
              rw [Finset.sum_comm (f := fun y z ↦ ∑ s : S, prob M (s, y, z) *
                Real.log (prob (margSY P) (s, y) / (prob (margS P) s * prob (margY P) y)))]
  have h2 : mutualInfo (margYZ M) = ∑ z : Z, ∑ y : Y, ∑ s : S, prob M (s, y, z) *
      Real.log (prob (margYZ M) (y, z) / (prob (margY P) y * prob (margZ P) z)) := by
    rw [mutualInfo_eq_klDiv_prod, Fintype.sum_prod_type, margYZ_fst, margYZ_snd, hmY, hmZ,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← prob_margYZ M y z]
  rw [cmiSYZ_eq_sum_log_triple M, h1, h2, hmSZ, hmZ]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hm0 : prob M (s, y, z) = 0
  · simp [hm0]
  · have hm_pos : 0 < prob M (s, y, z) := lt_of_le_of_ne (prob_nonneg M _) (Ne.symm hm0)
    have hM_def : prob M (s, y, z) =
        prob (margSY P) (s, y) * prob (margSZ P) (s, z) / prob (margS P) s :=
      prob_condIndepTriple P s y z
    have hs_pos : 0 < prob (margS P) s := by
      rw [← hmS, margS_def]
      exact lt_of_lt_of_le hm_pos (prob_le_prob_map_fst M s (y, z))
    have hsy_pos : 0 < prob (margSY P) (s, y) := by
      rw [← hmSY, prob_margSY]
      exact lt_of_lt_of_le hm_pos (Finset.single_le_sum
        (fun z' _ ↦ prob_nonneg M (s, y, z')) (Finset.mem_univ z))
    have hy_pos : 0 < prob (margY P) y := by
      rw [← margSY_snd P]
      exact lt_of_lt_of_le hsy_pos (prob_le_prob_map_snd (margSY P) s y)
    have hsz_pos : 0 < prob (margSZ P) (s, z) := by
      rw [← hmSZ, prob_margSZ]
      exact lt_of_lt_of_le hm_pos (Finset.single_le_sum
        (fun y' _ ↦ prob_nonneg M (s, y', z)) (Finset.mem_univ y))
    have hz_pos : 0 < prob (margZ P) z := by
      rw [← margSZ_snd P]
      exact lt_of_lt_of_le hsz_pos (prob_le_prob_map_snd (margSZ P) s z)
    have hyz_pos : 0 < prob (margYZ M) (y, z) :=
      lt_of_lt_of_le hm_pos (prob_le_prob_map_snd M s (y, z))
    rw [hM_def, ← mul_sub]
    congr 1
    rw [← Real.log_div
      (div_pos hsy_pos (mul_pos hs_pos hy_pos)).ne'
      (div_pos hyz_pos (mul_pos hy_pos hz_pos)).ne']
    congr 1
    field_simp [hs_pos.ne', hy_pos.ne', hz_pos.ne', hsy_pos.ne', hsz_pos.ne', hyz_pos.ne']

lemma cmiSYZ_condIndepTriple_le_miSY {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : cmiSYZ (condIndepTriple P) ≤ miSY P := by
  linarith [cmiSYZ_condIndepTriple P, mutualInfo_nonneg (margYZ (condIndepTriple P))]

end MarginalPolytopes

section BROJA

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Unique information `UI_BROJA(S; Y \ Z) = min_{Q ∈ Δ_P} I_Q(S; Y | Z)`. -/
def uIYBROJA (P : PMF (S × Y × Z)) : ℝ :=
  sInf ((fun Q : PMF (S × Y × Z) ↦ cmiSYZ Q) '' deltaSet P)

lemma uIYBROJA_def (P : PMF (S × Y × Z)) :
    uIYBROJA P = sInf ((fun Q : PMF (S × Y × Z) ↦ cmiSYZ Q) '' deltaSet P) := rfl

/-- Unique information `UI_BROJA(S; Z \ Y) = min_{Q ∈ Δ_P} I_Q(S; Z | Y)`. -/
def uIZBROJA (P : PMF (S × Y × Z)) : ℝ := uIYBROJA (swapYZ P)

lemma uIZBROJA_def (P : PMF (S × Y × Z)) : uIZBROJA P = uIYBROJA (swapYZ P) := rfl

@[simp]
lemma uIYBROJA_swapYZ (P : PMF (S × Y × Z)) : uIYBROJA (swapYZ P) = uIZBROJA P := rfl

@[simp]
lemma uIZBROJA_swapYZ (P : PMF (S × Y × Z)) : uIZBROJA (swapYZ P) = uIYBROJA P := by
  rw [uIZBROJA_def, swapYZ_swapYZ]

/-- Attainment of the minimum in `UI_BROJA(S; Y \ Z)` over the compact polytope `Δ_P`. -/
theorem exists_isMin_uIYBROJA (P : PMF (S × Y × Z)) :
    ∃ Q ∈ deltaSet P, cmiSYZ Q = uIYBROJA P := by
  obtain ⟨Q, hQmem, hQmin⟩ :=
    (isCompact_deltaSet P).exists_isMinOn ⟨P, self_mem_deltaSet P⟩ continuous_cmiSYZ.continuousOn
  refine ⟨Q, hQmem, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨cmiSYZ P, P, self_mem_deltaSet P, rfl⟩ ?_
    rintro _ ⟨R, hRmem, rfl⟩
    exact hQmin hRmem
  · exact csInf_le ⟨0, by rintro _ ⟨R, _, rfl⟩; exact cmiSYZ_nonneg R⟩ ⟨Q, hQmem, rfl⟩

lemma uIYBROJA_le_cmiSYZ_of_mem {P Q : PMF (S × Y × Z)} (hQ : Q ∈ deltaSet P) :
    uIYBROJA P ≤ cmiSYZ Q :=
  csInf_le ⟨0, by rintro _ ⟨R, _, rfl⟩; exact cmiSYZ_nonneg R⟩ ⟨Q, hQ, rfl⟩

lemma uIYBROJA_le_cmiSYZ (P : PMF (S × Y × Z)) : uIYBROJA P ≤ cmiSYZ P :=
  uIYBROJA_le_cmiSYZ_of_mem (self_mem_deltaSet P)

lemma uIYBROJA_nonneg (P : PMF (S × Y × Z)) : 0 ≤ uIYBROJA P := by
  obtain ⟨Q, _, hQeq⟩ := exists_isMin_uIYBROJA P
  rw [← hQeq]
  exact cmiSYZ_nonneg Q

lemma uIZBROJA_nonneg (P : PMF (S × Y × Z)) : 0 ≤ uIZBROJA P :=
  uIYBROJA_nonneg (swapYZ P)

private lemma miSY_add_uIZBROJA_le (P : PMF (S × Y × Z)) :
    miSY P + uIZBROJA P ≤ miSZ P + uIYBROJA P := by
  obtain ⟨Q, hQmem, hQeq⟩ := exists_isMin_uIYBROJA P
  have hswap_mem : swapYZ Q ∈ deltaSet (swapYZ P) := swapYZ_mem_deltaSet_iff.2 hQmem
  have hle : uIZBROJA P ≤ cmiSZY Q := by
    rw [uIZBROJA_def, ← cmiSYZ_swapYZ]
    exact uIYBROJA_le_cmiSYZ_of_mem hswap_mem
  have hchain : miSY Q + cmiSZY Q = miSZ Q + cmiSYZ Q := by
    linarith [miSYZ_eq_miSZ_add_cmiSYZ Q, miSYZ_eq_miSY_add_cmiSZY Q]
  rw [miSY_eq_of_mem_deltaSet hQmem, miSZ_eq_of_mem_deltaSet hQmem, hQeq] at hchain
  linarith

/-- The `I_BROJA` unique informations satisfy consistency. -/
theorem isConsistentUI_broja : IsConsistentUI S Y Z uIYBROJA uIZBROJA := by
  intro P
  refine le_antisymm (miSY_add_uIZBROJA_le P) ?_
  have hswap := miSY_add_uIZBROJA_le (swapYZ P)
  simpa using hswap

/-- Shared information `SI_BROJA(S; Y, Z) = I(S; Y) - UI_BROJA(S; Y \ Z)`. -/
def sIBROJA (P : PMF (S × Y × Z)) : ℝ := miSY P - uIYBROJA P

lemma sIBROJA_def (P : PMF (S × Y × Z)) : sIBROJA P = miSY P - uIYBROJA P := rfl

/-- Complementary information `CI_BROJA(S; Y, Z) = I(S; Y | Z) - UI_BROJA(S; Y \ Z)`. -/
def cIBROJA (P : PMF (S × Y × Z)) : ℝ := cmiSYZ P - uIYBROJA P

lemma cIBROJA_def (P : PMF (S × Y × Z)) : cIBROJA P = cmiSYZ P - uIYBROJA P := rfl

end BROJA

/-- Bundled `I_BROJA` bivariate information decomposition. -/
def pidBROJA (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] : BivariatePID S Y Z where
  sI := sIBROJA
  cI := cIBROJA
  uIY := uIYBROJA
  uIZ := uIZBROJA

section BROJAProps

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

@[simp]
lemma sIBROJA_swapYZ (P : PMF (S × Y × Z)) : sIBROJA (swapYZ P) = sIBROJA P := by
  have hcons := isConsistentUI_broja (S := S) (Y := Y) (Z := Z) P
  rw [sIBROJA_def, sIBROJA_def, miSY_swapYZ, uIYBROJA_swapYZ]
  linarith

@[simp]
lemma cIBROJA_swapYZ (P : PMF (S × Y × Z)) : cIBROJA (swapYZ P) = cIBROJA P := by
  have hcons := isConsistentUI_broja (S := S) (Y := Y) (Z := Z) P
  have hdiff := miSY_sub_miSZ_eq_cmiSYZ_sub_cmiSZY P
  rw [cIBROJA_def, cIBROJA_def, cmiSYZ_swapYZ, uIYBROJA_swapYZ]
  linarith

lemma sIBROJA_nonneg (P : PMF (S × Y × Z)) : 0 ≤ sIBROJA P := by
  rw [sIBROJA_def, sub_nonneg]
  exact (uIYBROJA_le_cmiSYZ_of_mem (condIndepTriple_mem_deltaSet P)).trans
    (cmiSYZ_condIndepTriple_le_miSY P)

lemma cIBROJA_nonneg (P : PMF (S × Y × Z)) : 0 ≤ cIBROJA P :=
  sub_nonneg.2 (uIYBROJA_le_cmiSYZ P)

end BROJAProps

/-- The `I_BROJA` decomposition forms a valid nonnegative bivariate PID. -/
theorem isNonnegBivariatePID_broja (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    IsNonnegBivariatePID S Y Z sIBROJA cIBROJA uIYBROJA uIZBROJA :=
  ⟨isBivariatePID_of_consistent_uI (isConsistentUI_broja (S := S) (Y := Y) (Z := Z)),
    fun P ↦ ⟨sIBROJA_nonneg P, cIBROJA_nonneg P, uIYBROJA_nonneg P, uIZBROJA_nonneg P⟩⟩

section Dep

/-- Pairwise marginal-preserving polytope
`{Q : Q(S, Y) = P(S, Y) ∧ Q(S, Z) = P(S, Z) ∧ Q(Y, Z) = P(Y, Z)}`. -/
def delta2Set {S Y Z : Type*} (P : PMF (S × Y × Z)) : Set (PMF (S × Y × Z)) :=
  { Q : PMF (S × Y × Z) | margSY Q = margSY P ∧ margSZ Q = margSZ P ∧ margYZ Q = margYZ P }

lemma delta2Set_def {S Y Z : Type*} (P : PMF (S × Y × Z)) :
    delta2Set P =
      { Q : PMF (S × Y × Z) | margSY Q = margSY P ∧ margSZ Q = margSZ P ∧ margYZ Q = margYZ P } :=
  rfl

lemma self_mem_delta2Set {S Y Z : Type*} (P : PMF (S × Y × Z)) : P ∈ delta2Set P := ⟨rfl, rfl, rfl⟩

lemma delta2Set_subset_deltaSet {S Y Z : Type*} {P Q : PMF (S × Y × Z)} (hQ : Q ∈ delta2Set P) :
    Q ∈ deltaSet P :=
  ⟨hQ.1, hQ.2.1⟩

private lemma margYZ_swapYZ_apply {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    (Q : PMF (S × Y × Z)) (z : Z) (y : Y) :
    prob (margYZ (swapYZ Q)) (z, y) = prob (margYZ Q) (y, z) := by
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite Z
  rw [prob_margYZ, prob_margYZ]
  exact Finset.sum_congr rfl fun s _ ↦ prob_swapYZ Q s z y

lemma swapYZ_mem_delta2Set_iff {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P Q : PMF (S × Y × Z)} :
    swapYZ Q ∈ delta2Set (swapYZ P) ↔ Q ∈ delta2Set P := by
  simp only [delta2Set_def, Set.mem_ofPred_eq, margSY_swapYZ, margSZ_swapYZ]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, pmf_ext_prob fun ⟨y, z⟩ ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, pmf_ext_prob fun ⟨z, y⟩ ↦ ?_⟩⟩
  · rw [← margYZ_swapYZ_apply Q z y, ← margYZ_swapYZ_apply P z y, h3]
  · rw [margYZ_swapYZ_apply Q z y, margYZ_swapYZ_apply P z y, h3]

section

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

lemma isClosed_delta2Set (P : PMF (S × Y × Z)) : IsClosed (delta2Set P) :=
  (isClosed_eq continuous_margSY continuous_const).inter
    ((isClosed_eq continuous_margSZ continuous_const).inter
      (isClosed_eq continuous_margYZ continuous_const))

lemma isCompact_delta2Set (P : PMF (S × Y × Z)) : IsCompact (delta2Set P) :=
  (isClosed_delta2Set P).isCompact

lemma pmfConvexComb_mem_delta2Set {P Q₁ Q₂ : PMF (S × Y × Z)}
    (hQ₁ : Q₁ ∈ delta2Set P) (hQ₂ : Q₂ ∈ delta2Set P)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pmfConvexComb t ht0 ht1 Q₁ Q₂ ∈ delta2Set P := by
  have h1 := pmfConvexComb_mem_deltaSet (delta2Set_subset_deltaSet hQ₁)
    (delta2Set_subset_deltaSet hQ₂) ht0 ht1
  refine ⟨h1.1, h1.2, pmf_ext_prob fun ⟨y, z⟩ ↦ ?_⟩
  rw [prob_margYZ, prob_margYZ]
  simp_rw [prob_pmfConvexComb, Finset.sum_add_distrib, ← Finset.mul_sum, ← prob_margYZ,
    hQ₁.2.2, hQ₂.2.2]
  ring

/-- Existence and uniqueness of the maximum-entropy distribution `P_Δ` on `delta2Set P`. -/
theorem exists_unique_maxEntropy_delta2Set (P : PMF (S × Y × Z)) :
    ∃! Q ∈ delta2Set P, ∀ R ∈ delta2Set P, entropy R ≤ entropy Q := by
  obtain ⟨Q, hQmem, hQmax⟩ :=
    (isCompact_delta2Set P).exists_isMaxOn ⟨P, self_mem_delta2Set P⟩ continuous_entropy.continuousOn
  refine ⟨Q, ⟨hQmem, fun R hR ↦ hQmax hR⟩, ?_⟩
  rintro R ⟨hRmem, hRmax⟩
  by_contra hne
  let M := pmfConvexComb (1 / 2) (by norm_num) (by norm_num) Q R
  have hMmem : M ∈ delta2Set P :=
    pmfConvexComb_mem_delta2Set hQmem hRmem (by norm_num) (by norm_num)
  have hstrict : entropy M > (1 - (1 / 2 : ℝ)) * entropy Q + (1 / 2 : ℝ) * entropy R :=
    entropy_strictConcave (by norm_num) (by norm_num) (Ne.symm hne)
  have hle1 : entropy M ≤ entropy Q := hQmax hMmem
  have hle2 : entropy Q ≤ entropy R := hRmax Q hQmem
  linarith

/-- The maximum-entropy distribution `P_Δ` matching all pairwise marginals of `P`. -/
def pDelta (P : PMF (S × Y × Z)) : PMF (S × Y × Z) :=
  Classical.choose (exists_unique_maxEntropy_delta2Set P)

lemma pDelta_mem_delta2Set (P : PMF (S × Y × Z)) : pDelta P ∈ delta2Set P :=
  (Classical.choose_spec (exists_unique_maxEntropy_delta2Set P)).1.1

lemma pDelta_mem_deltaSet (P : PMF (S × Y × Z)) : pDelta P ∈ deltaSet P :=
  delta2Set_subset_deltaSet (pDelta_mem_delta2Set P)

lemma entropy_le_entropy_pDelta {P Q : PMF (S × Y × Z)} (hQ : Q ∈ delta2Set P) :
    entropy Q ≤ entropy (pDelta P) :=
  (Classical.choose_spec (exists_unique_maxEntropy_delta2Set P)).1.2 Q hQ

lemma pDelta_eq_of_isMax {P Q : PMF (S × Y × Z)} (hQ : Q ∈ delta2Set P)
    (hmax : ∀ R ∈ delta2Set P, entropy R ≤ entropy Q) : pDelta P = Q :=
  ((Classical.choose_spec (exists_unique_maxEntropy_delta2Set P)).2 Q ⟨hQ, hmax⟩).symm

private lemma entropy_swapYZ (Q : PMF (S × Y × Z)) : entropy (swapYZ Q) = entropy Q := by
  rw [entropy_def, entropy_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [prob_swapYZ]

@[simp]
lemma pDelta_swapYZ (P : PMF (S × Y × Z)) : pDelta (swapYZ P) = swapYZ (pDelta P) := by
  refine pDelta_eq_of_isMax (swapYZ_mem_delta2Set_iff.2 (pDelta_mem_delta2Set P)) fun R hR ↦ ?_
  have hR' : swapYZ R ∈ delta2Set P := swapYZ_mem_delta2Set_iff.1 (by simpa using hR)
  rw [← entropy_swapYZ R, entropy_swapYZ (pDelta P)]
  exact entropy_le_entropy_pDelta hR'

lemma cmiSYZ_pDelta_le_cmiSYZ (P : PMF (S × Y × Z)) : cmiSYZ (pDelta P) ≤ cmiSYZ P := by
  have hmem := pDelta_mem_delta2Set P
  have h1 : miSYZ (pDelta P) = entropy (margS P) + entropy (margYZ P) - entropy (pDelta P) := by
    rw [miSYZ_def, mutualInfo_def]
    have hfst : (pDelta P).map Prod.fst = margS P :=
      margS_eq_of_mem_deltaSet (delta2Set_subset_deltaSet (pDelta_mem_delta2Set P))
    have hsnd : (pDelta P).map Prod.snd = margYZ P := hmem.2.2
    rw [hfst, hsnd]
  have h2 : miSYZ P = entropy (margS P) + entropy (margYZ P) - entropy P := by
    rw [miSYZ_def, mutualInfo_def]
    have hfst : P.map Prod.fst = margS P := (margS_def P).symm
    have hsnd : P.map Prod.snd = margYZ P := rfl
    rw [hfst, hsnd]
  have hchain1 := miSYZ_eq_miSZ_add_cmiSYZ (pDelta P)
  have hchain2 := miSYZ_eq_miSZ_add_cmiSYZ P
  have hmSZ : miSZ (pDelta P) = miSZ P :=
    miSZ_eq_of_mem_deltaSet (delta2Set_subset_deltaSet (pDelta_mem_delta2Set P))
  have hent : entropy P ≤ entropy (pDelta P) := entropy_le_entropy_pDelta (self_mem_delta2Set P)
  linarith

/-- Unique information `UI_dep(S; Y \ Z) = min(I_{P_{Y-S-Z}}(S; Y | Z), I_{P_Δ}(S; Y | Z))`. -/
def uIYDep (P : PMF (S × Y × Z)) : ℝ :=
  min (cmiSYZ (condIndepTriple P)) (cmiSYZ (pDelta P))

lemma uIYDep_def (P : PMF (S × Y × Z)) :
    uIYDep P = min (cmiSYZ (condIndepTriple P)) (cmiSYZ (pDelta P)) := rfl

/-- Unique information `UI_dep(S; Z \ Y) = min(I_{P_{Y-S-Z}}(S; Z | Y), I_{P_Δ}(S; Z | Y))`. -/
def uIZDep (P : PMF (S × Y × Z)) : ℝ :=
  min (cmiSZY (condIndepTriple P)) (cmiSZY (pDelta P))

lemma uIZDep_def (P : PMF (S × Y × Z)) :
    uIZDep P = min (cmiSZY (condIndepTriple P)) (cmiSZY (pDelta P)) := rfl

@[simp]
lemma uIYDep_swapYZ (P : PMF (S × Y × Z)) : uIYDep (swapYZ P) = uIZDep P := by
  rw [uIYDep_def, uIZDep_def, condIndepTriple_swapYZ, pDelta_swapYZ, cmiSYZ_swapYZ, cmiSYZ_swapYZ]

@[simp]
lemma uIZDep_swapYZ (P : PMF (S × Y × Z)) : uIZDep (swapYZ P) = uIYDep P := by
  rw [← uIYDep_swapYZ, swapYZ_swapYZ]

/-- The `I_dep` unique informations satisfy consistency. -/
theorem isConsistentUI_dep : IsConsistentUI S Y Z uIYDep uIZDep := by
  intro P
  have hM : cmiSZY (condIndepTriple P) = cmiSYZ (condIndepTriple P) + miSZ P - miSY P := by
    have h1 := miSY_sub_miSZ_eq_cmiSYZ_sub_cmiSZY (condIndepTriple P)
    rw [miSY_eq_of_mem_deltaSet (condIndepTriple_mem_deltaSet P),
      miSZ_eq_of_mem_deltaSet (condIndepTriple_mem_deltaSet P)] at h1
    linarith
  have hD : cmiSZY (pDelta P) = cmiSYZ (pDelta P) + miSZ P - miSY P := by
    have h1 := miSY_sub_miSZ_eq_cmiSYZ_sub_cmiSZY (pDelta P)
    rw [miSY_eq_of_mem_deltaSet (pDelta_mem_deltaSet P),
      miSZ_eq_of_mem_deltaSet (pDelta_mem_deltaSet P)] at h1
    linarith
  rw [uIYDep_def, uIZDep_def, hM, hD]
  rcases le_total (cmiSYZ (condIndepTriple P)) (cmiSYZ (pDelta P)) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_right (by linarith)]
    ring

/-- Shared information `SI_dep(S; Y, Z) = I(S; Y) - UI_dep(S; Y \ Z)`. -/
def sIDep (P : PMF (S × Y × Z)) : ℝ := miSY P - uIYDep P

lemma sIDep_def (P : PMF (S × Y × Z)) : sIDep P = miSY P - uIYDep P := rfl

/-- Complementary information `CI_dep(S; Y, Z) = I(S; Y | Z) - UI_dep(S; Y \ Z)`. -/
def cIDep (P : PMF (S × Y × Z)) : ℝ := cmiSYZ P - uIYDep P

lemma cIDep_def (P : PMF (S × Y × Z)) : cIDep P = cmiSYZ P - uIYDep P := rfl

end

/-- Bundled James–Emenheiser–Crutchfield `I_dep` bivariate information decomposition. -/
def pidDep (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] : BivariatePID S Y Z where
  sI := sIDep
  cI := cIDep
  uIY := uIYDep
  uIZ := uIZDep

section

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

@[simp]
lemma sIDep_swapYZ (P : PMF (S × Y × Z)) : sIDep (swapYZ P) = sIDep P := by
  have hcons := isConsistentUI_dep (S := S) (Y := Y) (Z := Z) P
  rw [sIDep_def, sIDep_def, miSY_swapYZ, uIYDep_swapYZ]
  linarith

@[simp]
lemma cIDep_swapYZ (P : PMF (S × Y × Z)) : cIDep (swapYZ P) = cIDep P := by
  have hcons := isConsistentUI_dep (S := S) (Y := Y) (Z := Z) P
  have hdiff := miSY_sub_miSZ_eq_cmiSYZ_sub_cmiSZY P
  rw [cIDep_def, cIDep_def, cmiSYZ_swapYZ, uIYDep_swapYZ]
  linarith

lemma uIYDep_nonneg (P : PMF (S × Y × Z)) : 0 ≤ uIYDep P :=
  le_min (cmiSYZ_nonneg _) (cmiSYZ_nonneg _)

lemma uIZDep_nonneg (P : PMF (S × Y × Z)) : 0 ≤ uIZDep P :=
  le_min (cmiSZY_nonneg _) (cmiSZY_nonneg _)

lemma sIDep_nonneg (P : PMF (S × Y × Z)) : 0 ≤ sIDep P := by
  rw [sIDep_def, sub_nonneg]
  exact (min_le_left _ _).trans (cmiSYZ_condIndepTriple_le_miSY P)

lemma cIDep_nonneg (P : PMF (S × Y × Z)) : 0 ≤ cIDep P := by
  rw [cIDep_def, sub_nonneg]
  exact (min_le_right _ _).trans (cmiSYZ_pDelta_le_cmiSYZ P)

end

/-- The `I_dep` decomposition forms a valid nonnegative bivariate PID. -/
theorem isNonnegBivariatePID_dep (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    IsNonnegBivariatePID S Y Z sIDep cIDep uIYDep uIZDep :=
  ⟨isBivariatePID_of_consistent_uI (isConsistentUI_dep (S := S) (Y := Y) (Z := Z)),
    fun P ↦ ⟨sIDep_nonneg P, cIDep_nonneg P, uIYDep_nonneg P, uIZDep_nonneg P⟩⟩

end Dep

end Papers.arxiv_2204_10982
