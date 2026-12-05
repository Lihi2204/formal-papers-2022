module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaohong Zhang, Mei Wang,
Benjamín Bedregal, Mengyuan Li, and Rong Liang, "Semi-overlap Functions and Novel Fuzzy
Reasoning Algorithms with Applications", arXiv:2203.00437 (v1),
https://arxiv.org/abs/2203.00437. Original paper copyright (c) 2022 Xiaohong Zhang,
Mei Wang, Benjamín Bedregal, Mengyuan Li, and Rong Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/
public import PaperLib.Logic.ManyValued.FuzzyInteraction
public import Papers.arxiv_2203_00437.QuintupleImplication
public import Papers.arxiv_2203_00437.ResidualImplication

/-!
# Fuzzy Rule-Based Classification via Semi-Overlap Functions and Quintuple Implication

Formalizes Section 5 of Xiaohong Zhang, Mei Wang, Benjamín Bedregal, Mengyuan Li, and Rong Liang,
*Semi-overlap Functions and Novel Fuzzy Reasoning Algorithms with Applications*
(`arXiv:2203.00437v1`), covering $\mathbf{FARC\text{-}HD}$ and $\mathbf{SO5I\text{-}FRC}$, the
13-rule Banana rule bases and trapezoidal/triangular fuzzifiers, experimental overlap and
semi-overlap families, the exact residual implication of $SO_4$, and Banana classifier guarantees.

## Main declarations
- **Section 5.1**: `Papers.arxiv_2203_00437.FARCHDRule`,
  `Papers.arxiv_2203_00437.farcMatchingDegree`,
  `Papers.arxiv_2203_00437.farcAssociationDegree`,
  `Papers.arxiv_2203_00437.farcClassConfidence`,
  `Papers.arxiv_2203_00437.IsFARCHDPrediction`,
  `Papers.arxiv_2203_00437.exists_isFARCHDPrediction`, `Papers.arxiv_2203_00437.SO5IFRCRule`,
  `Papers.arxiv_2203_00437.prodMinFuzzySet`, `Papers.arxiv_2203_00437.so5iMatchingDegree`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.so5iMatchingDegree_eq`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.so5iMatchingDegree_self`,
  `Papers.arxiv_2203_00437.IsSO5IFRCPrediction`,
  `Papers.arxiv_2203_00437.exists_isSO5IFRCPrediction`.
- **Section 5.2**: `Papers.arxiv_2203_00437.bananaU1Interval`,
  `Papers.arxiv_2203_00437.bananaU2Interval`, `Papers.arxiv_2203_00437.bananaRuleClass`,
  `Papers.arxiv_2203_00437.bananaRuleIntervals_width_ge`,
  `Papers.arxiv_2203_00437.majorPremiseTrapezoid`,
  `Papers.arxiv_2203_00437.coe_majorPremiseTrapezoid_piecewise`,
  `Papers.arxiv_2203_00437.printedStep3RisingRamp_ne_one`,
  `Papers.arxiv_2203_00437.printedStep3FallingDomain_rule1_empty`,
  `Papers.arxiv_2203_00437.bananaTable3Params_eq`,
  `Papers.arxiv_2203_00437.bananaConsequentDegree`,
  `Papers.arxiv_2203_00437.bananaFARCHDRules`,
  `Papers.arxiv_2203_00437.bananaSO5IFRCRules`,
  `Papers.arxiv_2203_00437.minorPremiseTriangle`,
  `Papers.arxiv_2203_00437.coe_minorPremiseTriangle_piecewise`.
- **Section 5.3**: `Papers.arxiv_2203_00437.overlapOa`, `Papers.arxiv_2203_00437.overlapOb`,
  `Papers.arxiv_2203_00437.overlapOc`, `Papers.arxiv_2203_00437.overlapOd`,
  `Papers.arxiv_2203_00437.overlapOe`, `Papers.arxiv_2203_00437.bananaOverlapChoice`,
  `Papers.arxiv_2203_00437.so1Op`, `Papers.arxiv_2203_00437.so2Op`,
  `Papers.arxiv_2203_00437.so3Op`, `Papers.arxiv_2203_00437.so4Op`,
  `Papers.arxiv_2203_00437.isOverlap_so4Op`, `Papers.arxiv_2203_00437.not_assoc_so4Op`,
  `Papers.arxiv_2203_00437.so4PrintedResid`,
  `Papers.arxiv_2203_00437.so4PrintedResid_ne_residualImplication`,
  `Papers.arxiv_2203_00437.coe_residualImplication_so4Op`,
  `Papers.arxiv_2203_00437.coe_residualImplication_so4Op_eq_ite`,
  `Papers.arxiv_2203_00437.bananaSemiOverlapChoice`,
  `Papers.arxiv_2203_00437.bananaSO5I_matchingDegree_eq`,
  `Papers.arxiv_2203_00437.bananaSO5I_matchingDegree_self`,
  `Papers.arxiv_2203_00437.bananaSO5I_matchingDegree_sample_rule0_pos`.
## Source correspondence
Anchors refer to `3-1.tex` (Section 5, lines 1093–1560):
- Section 5.1, Algorithm 2 ($\mathbf{FARC\text{-}HD}$, lines 1101–1145):
  `Papers.arxiv_2203_00437.FARCHDRule`, `Papers.arxiv_2203_00437.farcMatchingDegree`,
  `Papers.arxiv_2203_00437.farcAssociationDegree`,
  `Papers.arxiv_2203_00437.farcAssociationDegree_nonneg`,
  `Papers.arxiv_2203_00437.farcClassConfidence`,
  `Papers.arxiv_2203_00437.farcClassConfidence_eq_sum`,
  `Papers.arxiv_2203_00437.farcClassConfidence_nonneg`,
  `Papers.arxiv_2203_00437.IsFARCHDPrediction`,
  `Papers.arxiv_2203_00437.exists_isFARCHDPrediction`.
- Section 5.1, Algorithm 3 ($\mathbf{SO5I\text{-}FRC}$, lines 1147–1177):
  `Papers.arxiv_2203_00437.SO5IFRCRule`, `Papers.arxiv_2203_00437.prodMinFuzzySet`,
  `Papers.arxiv_2203_00437.SO5IFRCRule.antecedent2D`,
  `Papers.arxiv_2203_00437.isNormalFuzzySet_prodMinFuzzySet_iff`,
  `Papers.arxiv_2203_00437.so5iMatchingDegree`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.so5iMatchingDegree_eq`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.so5iMatchingDegree_eq_of_le`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.so5iMatchingDegree_self`,
  `Papers.arxiv_2203_00437.IsSO5IFRCPrediction`,
  `Papers.arxiv_2203_00437.exists_isSO5IFRCPrediction`.
- Section 5.2, Step 2 (Rule Sets (I) & (II), lines 1214–1248):
  `Papers.arxiv_2203_00437.bananaU1Interval`, `Papers.arxiv_2203_00437.bananaU2Interval`,
  `Papers.arxiv_2203_00437.bananaRuleClass`,
  `Papers.arxiv_2203_00437.bananaRuleIntervals_width_ge`,
  `Papers.arxiv_2203_00437.bananaRuleIntervals_knots_lt`.
- Section 5.2, Step 3 & Tables 3, 6 (Rule Set (III) & fuzzifiers, lines 1250–1306, 1330–1378,
  1492–1527): `Papers.arxiv_2203_00437.majorPremiseTrapezoid`,
  `Papers.arxiv_2203_00437.coe_majorPremiseTrapezoid_of_mem_core`,
  `Papers.arxiv_2203_00437.coe_majorPremiseTrapezoid_of_mem_rising`,
  `Papers.arxiv_2203_00437.coe_majorPremiseTrapezoid_of_mem_falling`,
  `Papers.arxiv_2203_00437.coe_majorPremiseTrapezoid_of_outside`,
  `Papers.arxiv_2203_00437.coe_majorPremiseTrapezoid_piecewise`,
  `Papers.arxiv_2203_00437.isNormalFuzzySet_majorPremiseTrapezoid`,
  `Papers.arxiv_2203_00437.printedStep3RisingRamp`,
  `Papers.arxiv_2203_00437.printedStep3RisingRamp_at_core_left`,
  `Papers.arxiv_2203_00437.printedStep3RisingRamp_ne_one`,
  `Papers.arxiv_2203_00437.printedStep3FallingDomain_rule1_empty`,
  `Papers.arxiv_2203_00437.bananaTable3U1Params`,
  `Papers.arxiv_2203_00437.bananaTable3U2Params`,
  `Papers.arxiv_2203_00437.bananaTable3Params_eq`,
  `Papers.arxiv_2203_00437.bananaConsequentDegree`,
  `Papers.arxiv_2203_00437.bananaConsequentDegree_pos`,
  `Papers.arxiv_2203_00437.bananaFARCWeight`, `Papers.arxiv_2203_00437.bananaFARCWeight_pos`,
  `Papers.arxiv_2203_00437.bananaFARCHDRules`,
  `Papers.arxiv_2203_00437.bananaSO5IFRCRules`,
  `Papers.arxiv_2203_00437.isNormalFuzzySet_bananaSO5IFRCRules_ant1`,
  `Papers.arxiv_2203_00437.isNormalFuzzySet_bananaSO5IFRCRules_ant2`,
  `Papers.arxiv_2203_00437.isNormalFuzzySet_bananaSO5IFRCRules_antecedent2D`,
  `Papers.arxiv_2203_00437.minorPremiseTriangle`,
  `Papers.arxiv_2203_00437.coe_minorPremiseTriangle_of_mem_left`,
  `Papers.arxiv_2203_00437.coe_minorPremiseTriangle_of_mem_right`,
  `Papers.arxiv_2203_00437.coe_minorPremiseTriangle_of_outside`,
  `Papers.arxiv_2203_00437.coe_minorPremiseTriangle_piecewise`,
  `Papers.arxiv_2203_00437.minorPremiseTriangle_self`,
  `Papers.arxiv_2203_00437.isNormalFuzzySet_minorPremiseTriangle`,
  `Papers.arxiv_2203_00437.minorPremiseTriangle_le_majorPremiseTrapezoid`.
- Section 5.3, Overlap functions $O_a\text{--}O_e$ (lines 1310–1326) & Tables 4–5:
  `Papers.arxiv_2203_00437.overlapOa`, `Papers.arxiv_2203_00437.isOverlap_overlapOa`,
  `Papers.arxiv_2203_00437.overlapOb`, `Papers.arxiv_2203_00437.isOverlap_overlapOb`,
  `Papers.arxiv_2203_00437.overlapOc`, `Papers.arxiv_2203_00437.coe_overlapOc`,
  `Papers.arxiv_2203_00437.isOverlap_overlapOc`, `Papers.arxiv_2203_00437.overlapOd`,
  `Papers.arxiv_2203_00437.coe_overlapOd`, `Papers.arxiv_2203_00437.isOverlap_overlapOd`,
  `Papers.arxiv_2203_00437.overlapOe`, `Papers.arxiv_2203_00437.coe_overlapOe`,
  `Papers.arxiv_2203_00437.isOverlap_overlapOe`,
  `Papers.arxiv_2203_00437.bananaOverlapChoice`,
  `Papers.arxiv_2203_00437.isOverlap_bananaOverlapChoice`,
  `Papers.arxiv_2203_00437.bananaFARCHD_classConfidence_nonneg`,
  `Papers.arxiv_2203_00437.exists_bananaFARCHD_prediction`.
- Section 5.3, Semi-overlap pairs $SO_1\text{--}SO_4$ (lines 1436–1488) & Table 7:
  `Papers.arxiv_2203_00437.so1Op`, `Papers.arxiv_2203_00437.isSemiOverlap_so1Op`,
  `Papers.arxiv_2203_00437.isNeutral_one_so1Op`,
  `Papers.arxiv_2203_00437.coe_residualImplication_so1Op`, `Papers.arxiv_2203_00437.so2Op`,
  `Papers.arxiv_2203_00437.coe_so2Op_eq_max`,
  `Papers.arxiv_2203_00437.isGeneralOverlap_so2Op`,
  `Papers.arxiv_2203_00437.isSemiOverlap_so2Op`,
  `Papers.arxiv_2203_00437.isNeutral_one_so2Op`,
  `Papers.arxiv_2203_00437.coe_residualImplication_so2Op`, `Papers.arxiv_2203_00437.so3Op`,
  `Papers.arxiv_2203_00437.isOverlap_so3Op`, `Papers.arxiv_2203_00437.isSemiOverlap_so3Op`,
  `Papers.arxiv_2203_00437.isNeutral_one_so3Op`,
  `Papers.arxiv_2203_00437.coe_residualImplication_so3Op`, `Papers.arxiv_2203_00437.so4Op`,
  `Papers.arxiv_2203_00437.coe_so4Op`, `Papers.arxiv_2203_00437.isOverlap_so4Op`,
  `Papers.arxiv_2203_00437.isSemiOverlap_so4Op`,
  `Papers.arxiv_2203_00437.isNeutral_one_so4Op`, `Papers.arxiv_2203_00437.not_assoc_so4Op`,
  `Papers.arxiv_2203_00437.so4PrintedResid`,
  `Papers.arxiv_2203_00437.so4PrintedResid_one_threeQuarters`,
  `Papers.arxiv_2203_00437.coe_residualImplication_so4Op_one_threeQuarters`,
  `Papers.arxiv_2203_00437.so4PrintedResid_ne_residualImplication`,
  `Papers.arxiv_2203_00437.coe_residualImplication_so4Op`,
  `Papers.arxiv_2203_00437.coe_residualImplication_so4Op_eq_ite`,
  `Papers.arxiv_2203_00437.bananaSemiOverlapChoice`,
  `Papers.arxiv_2203_00437.isSemiOverlap_bananaSemiOverlapChoice`,
  `Papers.arxiv_2203_00437.isNeutral_one_bananaSemiOverlapChoice`,
  `Papers.arxiv_2203_00437.bananaSO5I_matchingDegree_eq`,
  `Papers.arxiv_2203_00437.bananaSO5I_matchingDegree_self`,
  `Papers.arxiv_2203_00437.exists_bananaSO5IFRC_prediction`,
  `Papers.arxiv_2203_00437.bananaSO5I_matchingDegree_sample_rule0_eq`,
  `Papers.arxiv_2203_00437.bananaSO5I_matchingDegree_sample_rule0_pos`.
## Formalization notes
- **Section 5.2, Step 3 (`3-1.tex`, lines 1256–1263,
  `arXiv:2203.00437v1`) — statement discrepancy in the printed trapezoidal fuzzifier formula**:
  For $[a, b]$, the display prints $\frac{2(u - a + 0.25)}{7}$ on $a - 0.25 \le u_i \le a + 0.1$
  and $\frac{-2(u - b - 0.25)}{7}$ on $b - 0.1 \le u_i \le a + 0.25$. Because $(a + 0.1) -
  (a - 0.25) = 7 / 20$, the printed rising ramp evaluates at $u = a + 0.1$ to $1 / 10 \ne 1$
  (`Papers.arxiv_2203_00437.printedStep3RisingRamp_ne_one`), and on Rule 1's interval
  $[-2.41, -1.26]$ the printed third-branch domain $\{u \mid b - 0.1 \le u \le a + 0.25\}$ is empty
  (`Papers.arxiv_2203_00437.printedStep3FallingDomain_rule1_empty`). Tables 3 and 6 list
  $\mathrm{Tra}(a - 0.25, a + 0.1, b - 0.1, b + 0.25)$
  (`Papers.arxiv_2203_00437.bananaTable3U1Params`,
  `Papers.arxiv_2203_00437.bananaTable3U2Params`,
  `Papers.arxiv_2203_00437.bananaTable3Params_eq`), matching
  `Papers.arxiv_2203_00437.majorPremiseTrapezoid`
  (`Papers.arxiv_2203_00437.coe_majorPremiseTrapezoid_piecewise`).
- **Section 5.3, $SO_4$ residual implication $\to_4$ (`3-1.tex`,
  lines 1479–1487, `arXiv:2203.00437v1`) — statement discrepancy in the upper-right residual
  branch**:
  For $u \in (0.5, 1], v \in [0.5, 1]$, $\to_4$ is printed as
  $\min\left\{1, \max\left\{\frac{\sqrt{2v - 1}}{2\sqrt{2u - 1}},
  \frac{v}{2(2u - 1)^2}\right\} + \frac{1}{2}\right\}$
  (`Papers.arxiv_2203_00437.so4PrintedResid`). Because
  $\min(x, y)\max(x^2, y^2) = \max(x^2 y, x y^2) \le t$ requires both $y \le \sqrt{t / x}$ and
  $y \le t / x^2$ for $t = 2v - 1$, the inner operator is $\min$ rather than $\max$ and the second
  numerator is $2v - 1$ rather than $v$. At $(1, 3/4)$, neutrality of $1$ for $SO_4$
  (`Papers.arxiv_2203_00437.isNeutral_one_so4Op`) gives $I_{SO_4}(1, 3/4) = 3/4$, whereas the
  printed formula gives $7 / 8 \ne 3 / 4$
  (`Papers.arxiv_2203_00437.so4PrintedResid_ne_residualImplication`). The exact closed form is
  proved in `Papers.arxiv_2203_00437.coe_residualImplication_so4Op` and
  `Papers.arxiv_2203_00437.coe_residualImplication_so4Op_eq_ite`.
-/

@[expose] public section
namespace Papers.arxiv_2203_00437
open unitInterval

/-! ### Private residuation and real-arithmetic helpers -/

private lemma coe_mul_eq_zero_iff_or {u v : I} : (u : ℝ) * v = 0 ↔ u = 0 ∨ v = 0 := by
  rw [mul_eq_zero, Subtype.ext_iff, Subtype.ext_iff, Set.Icc.coe_zero]
private lemma coe_mul_eq_one_iff_and {u v : I} : (u : ℝ) * v = 1 ↔ u = 1 ∧ v = 1 := by
  rw [Subtype.ext_iff, Subtype.ext_iff, Set.Icc.coe_one]
  refine ⟨fun h ↦ ⟨by nlinarith [u.2.1, u.2.2, v.2.1, v.2.2],
    by nlinarith [u.2.1, u.2.2, v.2.1, v.2.2]⟩, fun ⟨hu, hv⟩ ↦ by rw [hu, hv, mul_one]⟩
private lemma residualImplication_eq_one_of_le_neutral {SO : I → I → I} (hSO : IsSemiOverlap SO)
    (h1 : IsNeutral SO 1) {u v : I} (huv : u ≤ v) : residualImplication SO u v = 1 :=
  le_antisymm (le_one _)
    ((hSO.le_residualImplication_iff u v 1).mp ((hSO.isNeutral_one_iff.mp h1 u).trans_le huv))
private lemma one_residualImplication_eq_of_neutral {SO : I → I → I} (h1 : IsNeutral SO 1)
    (v : I) : residualImplication SO 1 v = v :=
  hasLeftNeutrality_iff.mp
    (hasLeftNeutrality_residualImplication_of_isLeftNeutral_one (isNeutral_iff.mp h1).1) v
private lemma residualImplication_eq_of_isSemiOverlap_iff {SO : I → I → I} (hSO : IsSemiOverlap SO)
    {u v r : I} (hiff : ∀ w : I, SO u w ≤ v ↔ w ≤ r) : residualImplication SO u v = r :=
  le_antisymm ((hiff _).mp (hSO.isGreatest_residualImplication u v).1)
    (le_residualImplication_of_le ((hiff r).mpr le_rfl))
private lemma min_mul_max_sq_eq_max {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y * max (x ^ 2) (y ^ 2) = max (x ^ 2 * y) (x * y ^ 2) := by
  have hxy0 : 0 ≤ x * y := mul_nonneg hx hy
  rcases le_total x y with hxy | hyx
  · have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    rw [min_eq_left hxy, max_eq_right hsq, max_eq_right (by nlinarith)]
  · have hsq : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy hyx 2
    rw [min_eq_right hyx, max_eq_left hsq, max_eq_left (by nlinarith), mul_comm]

/-! ### Section 5.1 — Fuzzy rule-based classification algorithms (FARC-HD and SO5I-FRC) -/

section ClassificationAlgorithms

/-- A two-attribute fuzzy association classification rule: if $u_1$ belongs to `ant1` and $u_2$
belongs to `ant2`, then the sample is assigned `classLabel` with real certainty weight
`ruleWeight`. -/
@[ext]
structure FARCHDRule (U₁ U₂ C : Type*) where
  /-- First-attribute antecedent fuzzy set $A_{j1} : U_1 \to [0, 1]$. -/
  ant1 : U₁ → I
  /-- Second-attribute antecedent fuzzy set $A_{j2} : U_2 \to [0, 1]$. -/
  ant2 : U₂ → I
  /-- Predicted class label $C_j$ of the rule. -/
  classLabel : C
  /-- Real-valued rule weight $RW_j$. -/
  ruleWeight : ℝ

section FARCHD
variable {ι U₁ U₂ C : Type*}
/-- Antecedent matching degree $\mu_{A_j}(u^*) = O(\mu_{A_{j1}}(u^*_1), \mu_{A_{j2}}(u^*_2))$
between a sample $u = (u_1, u_2)$ and a two-attribute fuzzy association rule `R` under `O`. -/
def farcMatchingDegree (O : I → I → I) (R : FARCHDRule U₁ U₂ C) (u : U₁ × U₂) : I :=
  O (R.ant1 u.1) (R.ant2 u.2)
lemma farcMatchingDegree_def (O : I → I → I) (R : FARCHDRule U₁ U₂ C) :
    farcMatchingDegree O R = fun u ↦ O (R.ant1 u.1) (R.ant2 u.2) := rfl
@[simp, grind =] lemma farcMatchingDegree_apply (O : I → I → I) (R : FARCHDRule U₁ U₂ C)
    (u : U₁ × U₂) : farcMatchingDegree O R u = O (R.ant1 u.1) (R.ant2 u.2) := rfl
/-- Rule association degree $b_j(u^*) = \mu_{A_j}(u^*) \cdot RW_j$ weighting the antecedent
matching degree by `R.ruleWeight`. -/
def farcAssociationDegree (O : I → I → I) (R : FARCHDRule U₁ U₂ C) (u : U₁ × U₂) : ℝ :=
  (farcMatchingDegree O R u : ℝ) * R.ruleWeight
lemma farcAssociationDegree_def (O : I → I → I) (R : FARCHDRule U₁ U₂ C) :
    farcAssociationDegree O R = fun u ↦ (farcMatchingDegree O R u : ℝ) * R.ruleWeight := rfl
@[simp, grind =] lemma farcAssociationDegree_apply (O : I → I → I) (R : FARCHDRule U₁ U₂ C)
    (u : U₁ × U₂) :
    farcAssociationDegree O R u = (O (R.ant1 u.1) (R.ant2 u.2) : ℝ) * R.ruleWeight := rfl
/-- When `R.ruleWeight ≥ 0`, `farcAssociationDegree O R u` is nonnegative. -/
theorem farcAssociationDegree_nonneg (O : I → I → I) {R : FARCHDRule U₁ U₂ C}
    (hRW : 0 ≤ R.ruleWeight) (u : U₁ × U₂) : 0 ≤ farcAssociationDegree O R u :=
  mul_nonneg (nonneg _) hRW
/-- Class confidence degree $\mathrm{conf}_c(u^*) = \sum_{C_j = c} b_j(u^*)$ summing the
association degrees of all rules predicting class `c`, allowing per-rule overlap functions `Os`. -/
noncomputable def farcClassConfidence [Fintype ι] (Os : ι → I → I → I)
    (rules : ι → FARCHDRule U₁ U₂ C) (u : U₁ × U₂) (c : C) : ℝ := by
  classical
  exact ∑ j : ι, if (rules j).classLabel = c then farcAssociationDegree (Os j) (rules j) u else 0
lemma farcClassConfidence_def [Fintype ι] (Os : ι → I → I → I)
    (rules : ι → FARCHDRule U₁ U₂ C) (u : U₁ × U₂) (c : C) :
    farcClassConfidence Os rules u c = by
      classical
      exact ∑ j : ι,
        if (rules j).classLabel = c then farcAssociationDegree (Os j) (rules j) u else 0 := rfl
/-- Evaluation of `farcClassConfidence` over any explicit `Finset` of rule indices matching class
`c`. -/
theorem farcClassConfidence_eq_sum [Fintype ι] (Os : ι → I → I → I)
    (rules : ι → FARCHDRule U₁ U₂ C) (u : U₁ × U₂) (c : C) (s : Finset ι)
    (hs : ∀ j : ι, j ∈ s ↔ (rules j).classLabel = c) :
    farcClassConfidence Os rules u c = ∑ j ∈ s, farcAssociationDegree (Os j) (rules j) u := by
  classical
  rw [farcClassConfidence_def, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j), ← hs j]
/-- When all rules predicting class `c` have nonnegative weights, `farcClassConfidence` is
nonnegative. -/
theorem farcClassConfidence_nonneg [Fintype ι] (Os : ι → I → I → I)
    {rules : ι → FARCHDRule U₁ U₂ C} (u : U₁ × U₂) {c : C}
    (hRW : ∀ j : ι, (rules j).classLabel = c → 0 ≤ (rules j).ruleWeight) :
    0 ≤ farcClassConfidence Os rules u c := by
  classical
  rw [farcClassConfidence_def]; refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs with hj <;> [exact farcAssociationDegree_nonneg (Os j) (hRW j hj) u; exact le_rfl]

/-- Class `c` is a predicted class under $\mathbf{FARC\text{-}HD}$ if its confidence degree
dominates that of every class `c' : C`. -/
def IsFARCHDPrediction [Fintype ι] (Os : ι → I → I → I) (rules : ι → FARCHDRule U₁ U₂ C)
    (u : U₁ × U₂) (c : C) : Prop :=
  ∀ c' : C, farcClassConfidence Os rules u c' ≤ farcClassConfidence Os rules u c
lemma isFARCHDPrediction_def [Fintype ι] (Os : ι → I → I → I) (rules : ι → FARCHDRule U₁ U₂ C)
    (u : U₁ × U₂) (c : C) :
    IsFARCHDPrediction Os rules u c =
      ∀ c' : C, farcClassConfidence Os rules u c' ≤ farcClassConfidence Os rules u c := rfl
@[simp, grind =] lemma isFARCHDPrediction_iff [Fintype ι] {Os : ι → I → I → I}
    {rules : ι → FARCHDRule U₁ U₂ C} {u : U₁ × U₂} {c : C} :
    IsFARCHDPrediction Os rules u c ↔
      ∀ c' : C, farcClassConfidence Os rules u c' ≤ farcClassConfidence Os rules u c := Iff.rfl
/-- On any finite nonempty set of classes `C`, every sample `u` admits at least one
$\mathbf{FARC\text{-}HD}$ predicted class maximizing `farcClassConfidence`. -/
theorem exists_isFARCHDPrediction [Fintype ι] [Finite C] [Nonempty C]
    (Os : ι → I → I → I) (rules : ι → FARCHDRule U₁ U₂ C) (u : U₁ × U₂) :
    ∃ c : C, IsFARCHDPrediction Os rules u c := by
  cases nonempty_fintype C
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (farcClassConfidence Os rules u)
  exact ⟨c₀, fun c' ↦
    (Finset.le_sup' (farcClassConfidence Os rules u) (Finset.mem_univ c')).trans_eq hc₀⟩
end FARCHD

/-- A two-attribute fuzzy classification rule in $\mathbf{SO5I\text{-}FRC}$: if $u_1$ is `ant1` and
$u_2$ is `ant2`, then `classLabel` has consequent membership fuzzy set `consequent`. -/
@[ext]
structure SO5IFRCRule (U₁ U₂ V C : Type*) where
  /-- First-attribute antecedent fuzzy set $A_{j1} : U_1 \to [0, 1]$. -/
  ant1 : U₁ → I
  /-- Second-attribute antecedent fuzzy set $A_{j2} : U_2 \to [0, 1]$. -/
  ant2 : U₂ → I
  /-- Consequent fuzzy set $B_j : V \to [0, 1]$ (typically a singleton universe $V$). -/
  consequent : V → I
  /-- Predicted class label $C_j$ associated with the rule. -/
  classLabel : C

section SO5IFRC
variable {ι U₁ U₂ V C : Type*}

/-- Two-dimensional conjunctive fuzzy set $A(u_1, u_2) = \min(A_1(u_1), A_2(u_2))$ on $U_1 \times
U_2$ formed from one-dimensional attribute fuzzy sets $A_1$ and $A_2$. -/
def prodMinFuzzySet (A₁ : U₁ → I) (A₂ : U₂ → I) (u : U₁ × U₂) : I := min (A₁ u.1) (A₂ u.2)
lemma prodMinFuzzySet_def (A₁ : U₁ → I) (A₂ : U₂ → I) :
    prodMinFuzzySet A₁ A₂ = fun u ↦ min (A₁ u.1) (A₂ u.2) := rfl
@[simp, grind =] lemma prodMinFuzzySet_apply (A₁ : U₁ → I) (A₂ : U₂ → I) (u : U₁ × U₂) :
    prodMinFuzzySet A₁ A₂ u = min (A₁ u.1) (A₂ u.2) := rfl
/-- Two-dimensional antecedent fuzzy set $A_j(u_1, u_2) = \min(A_{j1}(u_1), A_{j2}(u_2))$ of `R`.
-/
def SO5IFRCRule.antecedent2D (R : SO5IFRCRule U₁ U₂ V C) : U₁ × U₂ → I :=
  prodMinFuzzySet R.ant1 R.ant2
lemma SO5IFRCRule.antecedent2D_def (R : SO5IFRCRule U₁ U₂ V C) :
    R.antecedent2D = prodMinFuzzySet R.ant1 R.ant2 := rfl
@[simp, grind =] lemma SO5IFRCRule.antecedent2D_apply (R : SO5IFRCRule U₁ U₂ V C) (u : U₁ × U₂) :
    R.antecedent2D u = min (R.ant1 u.1) (R.ant2 u.2) := rfl
/-- `prodMinFuzzySet A₁ A₂` is normal on $U_1 \times U_2$ iff both marginals $A_1, A_2$ are normal.
-/
theorem isNormalFuzzySet_prodMinFuzzySet_iff {A₁ : U₁ → I} {A₂ : U₂ → I} :
    IsNormalFuzzySet (prodMinFuzzySet A₁ A₂) ↔ IsNormalFuzzySet A₁ ∧ IsNormalFuzzySet A₂ := by
  simp only [isNormalFuzzySet_iff, prodMinFuzzySet_apply]
  refine ⟨fun ⟨⟨u₁, u₂⟩, h1⟩ ↦ ⟨⟨u₁, le_antisymm (le_one _) (h1 ▸ min_le_left _ _)⟩,
    ⟨u₂, le_antisymm (le_one _) (h1 ▸ min_le_right _ _)⟩⟩,
    fun ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ ↦ ⟨(u₁, u₂), by rw [hu₁, hu₂, min_self]⟩⟩

/-- Whole-rule QIP matching degree $B^*_j(v)$ between fuzzified input marginals $(A^*_1, A^*_2)$
and rule `R` under a semi-overlap operator `SO` and its residual implication. -/
noncomputable def so5iMatchingDegree (SO : I → I → I) (R : SO5IFRCRule U₁ U₂ V C)
    (A_star1 : U₁ → I) (A_star2 : U₂ → I) (v : V) : I :=
  qipFMP (residualImplication SO) R.antecedent2D R.consequent (prodMinFuzzySet A_star1 A_star2) v
lemma so5iMatchingDegree_def (SO : I → I → I) (R : SO5IFRCRule U₁ U₂ V C)
    (A_star1 : U₁ → I) (A_star2 : U₂ → I) :
    so5iMatchingDegree SO R A_star1 A_star2 =
      qipFMP (residualImplication SO) R.antecedent2D R.consequent
        (prodMinFuzzySet A_star1 A_star2) := rfl
@[simp, grind =] lemma so5iMatchingDegree_apply (SO : I → I → I) (R : SO5IFRCRule U₁ U₂ V C)
    (A_star1 : U₁ → I) (A_star2 : U₂ → I) (v : V) :
    so5iMatchingDegree SO R A_star1 A_star2 v =
      qipFMP (residualImplication SO) R.antecedent2D R.consequent
        (prodMinFuzzySet A_star1 A_star2) v := rfl
/-- Closed-form supremum formula for `so5iMatchingDegree` under any semi-overlap function `SO` with
neutral element $1$. -/
theorem IsSemiOverlap.so5iMatchingDegree_eq {SO : I → I → I} (hSO : IsSemiOverlap SO)
    (h1 : IsNeutral SO 1) (R : SO5IFRCRule U₁ U₂ V C) (A_star1 : U₁ → I) (A_star2 : U₂ → I)
    (v : V) :
    so5iMatchingDegree SO R A_star1 A_star2 v =
      ⨆ u : U₁ × U₂,
        SO (prodMinFuzzySet A_star1 A_star2 u)
          (SO (residualImplication SO (prodMinFuzzySet A_star1 A_star2 u) (R.antecedent2D u))
            (residualImplication SO (R.antecedent2D u) (R.consequent v))) :=
  hSO.qipFMP_residualImplication_eq h1 R.antecedent2D R.consequent
    (prodMinFuzzySet A_star1 A_star2) v
/-- Whenever normal input marginals $(A^*_1, A^*_2)$ satisfy $A^*_1 \le R.\mathrm{ant1}$ and
$A^*_2 \le R.\mathrm{ant2}$, `so5iMatchingDegree` under any semi-overlap `SO` with neutral element
$1$ recovers `R.consequent` exactly. -/
theorem IsSemiOverlap.so5iMatchingDegree_eq_of_le {SO : I → I → I} (hSO : IsSemiOverlap SO)
    (h1 : IsNeutral SO 1) {R : SO5IFRCRule U₁ U₂ V C} {A_star1 : U₁ → I} {A_star2 : U₂ → I}
    (hnorm1 : IsNormalFuzzySet A_star1) (hnorm2 : IsNormalFuzzySet A_star2)
    (hle1 : A_star1 ≤ R.ant1) (hle2 : A_star2 ≤ R.ant2) :
    so5iMatchingDegree SO R A_star1 A_star2 = R.consequent := by
  funext v; rw [hSO.so5iMatchingDegree_eq h1 R A_star1 A_star2 v]
  have hle2D : ∀ u : U₁ × U₂, prodMinFuzzySet A_star1 A_star2 u ≤ R.antecedent2D u :=
    fun u ↦ min_le_min (hle1 u.1) (hle2 u.2)
  refine le_antisymm (iSup_le fun u ↦ ?_) ?_
  · rw [residualImplication_eq_one_of_le_neutral hSO h1 (hle2D u), hSO.isNeutral_one_iff_left.mp h1]
    exact (hSO.mono (hle2D u) le_rfl).trans
      (hSO.isResidualAdjoint_residualImplication.apply_upper_le (R.antecedent2D u) (R.consequent v))
  · obtain ⟨u₀, hu₀⟩ := isNormalFuzzySet_iff.mp
      (isNormalFuzzySet_prodMinFuzzySet_iff.mpr ⟨hnorm1, hnorm2⟩)
    have hAu₀ : R.antecedent2D u₀ = 1 := le_antisymm (le_one _) (hu₀ ▸ hle2D u₀)
    have hterm :
        SO (prodMinFuzzySet A_star1 A_star2 u₀)
          (SO (residualImplication SO (prodMinFuzzySet A_star1 A_star2 u₀) (R.antecedent2D u₀))
            (residualImplication SO (R.antecedent2D u₀) (R.consequent v))) = R.consequent v := by
      rw [hu₀, hAu₀, residualImplication_one_right,
        one_residualImplication_eq_of_neutral h1 (R.consequent v),
        hSO.isNeutral_one_iff_left.mp h1, hSO.isNeutral_one_iff_left.mp h1]
    exact hterm.symm.trans_le (le_iSup (fun u : U₁ × U₂ ↦
      SO (prodMinFuzzySet A_star1 A_star2 u)
        (SO (residualImplication SO (prodMinFuzzySet A_star1 A_star2 u) (R.antecedent2D u))
          (residualImplication SO (R.antecedent2D u) (R.consequent v)))) u₀)
/-- Normal-rule consequent recovery for $\mathbf{SO5I\text{-}FRC}$ at `(R.ant1, R.ant2)`. -/
theorem IsSemiOverlap.so5iMatchingDegree_self {SO : I → I → I} (hSO : IsSemiOverlap SO)
    (h1 : IsNeutral SO 1) {R : SO5IFRCRule U₁ U₂ V C}
    (h1_norm : IsNormalFuzzySet R.ant1) (h2_norm : IsNormalFuzzySet R.ant2) :
    so5iMatchingDegree SO R R.ant1 R.ant2 = R.consequent :=
  hSO.qipFMP_residualImplication_self h1
    (isNormalFuzzySet_prodMinFuzzySet_iff.mpr ⟨h1_norm, h2_norm⟩) R.consequent

/-- Class `c` is a predicted class under $\mathbf{SO5I\text{-}FRC}$ at evaluation point `v` if it
is the class label of some rule `j₀` achieving the highest QIP matching degree across all rules. -/
def IsSO5IFRCPrediction (SOs : ι → I → I → I) (rules : ι → SO5IFRCRule U₁ U₂ V C)
    (A_star1 : U₁ → I) (A_star2 : U₂ → I) (v : V) (c : C) : Prop :=
  ∃ j₀ : ι, (rules j₀).classLabel = c ∧
    ∀ j : ι, so5iMatchingDegree (SOs j) (rules j) A_star1 A_star2 v ≤
      so5iMatchingDegree (SOs j₀) (rules j₀) A_star1 A_star2 v
lemma isSO5IFRCPrediction_def (SOs : ι → I → I → I) (rules : ι → SO5IFRCRule U₁ U₂ V C)
    (A_star1 : U₁ → I) (A_star2 : U₂ → I) (v : V) (c : C) :
    IsSO5IFRCPrediction SOs rules A_star1 A_star2 v c =
      ∃ j₀ : ι, (rules j₀).classLabel = c ∧
        ∀ j : ι, so5iMatchingDegree (SOs j) (rules j) A_star1 A_star2 v ≤
          so5iMatchingDegree (SOs j₀) (rules j₀) A_star1 A_star2 v := rfl
@[simp, grind =] lemma isSO5IFRCPrediction_iff {SOs : ι → I → I → I}
    {rules : ι → SO5IFRCRule U₁ U₂ V C} {A_star1 : U₁ → I} {A_star2 : U₂ → I} {v : V} {c : C} :
    IsSO5IFRCPrediction SOs rules A_star1 A_star2 v c ↔
      ∃ j₀ : ι, (rules j₀).classLabel = c ∧
        ∀ j : ι, so5iMatchingDegree (SOs j) (rules j) A_star1 A_star2 v ≤
          so5iMatchingDegree (SOs j₀) (rules j₀) A_star1 A_star2 v := Iff.rfl
/-- Over any nonempty finite rule index set `ι`, every fuzzified sample `(A_star1, A_star2)` admits
at least one $\mathbf{SO5I\text{-}FRC}$ predicted class at `v`. -/
theorem exists_isSO5IFRCPrediction [Finite ι] [Nonempty ι] (SOs : ι → I → I → I)
    (rules : ι → SO5IFRCRule U₁ U₂ V C) (A_star1 : U₁ → I) (A_star2 : U₂ → I) (v : V) :
    ∃ c : C, IsSO5IFRCPrediction SOs rules A_star1 A_star2 v c := by
  cases nonempty_fintype ι
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : ι ↦ so5iMatchingDegree (SOs j) (rules j) A_star1 A_star2 v)
  exact ⟨(rules j₀).classLabel, j₀, rfl, fun j ↦
    (Finset.le_sup' (fun k : ι ↦ so5iMatchingDegree (SOs k) (rules k) A_star1 A_star2 v)
      (Finset.mem_univ j)).trans_eq hj₀⟩
end SO5IFRC

end ClassificationAlgorithms

/-! ### Section 5.2 — Banana rule sets (I), (II), (III) and major/minor premise fuzzification -/

section BananaRuleSetAndFuzzification

/-- First-attribute crisp intervals $[a_{j1}, b_{j1}]$ for the 13 rules of the Banana rule base. -/
noncomputable def bananaU1Interval : Fin 13 → ℝ × ℝ
  | ⟨0, _⟩ => (-241 / 100, -126 / 100) | ⟨1, _⟩ => (-9 / 10, 6 / 10)
  | ⟨2, _⟩ => (-126 / 100, 9 / 10) | ⟨3, _⟩ => (9 / 10, 123 / 100)
  | ⟨4, _⟩ => (56 / 100, 16 / 10) | ⟨5, _⟩ => (13 / 10, 281 / 100)
  | ⟨6, _⟩ => (-241 / 100, -9 / 10) | ⟨7, _⟩ => (-9 / 10, 6 / 10)
  | ⟨8, _⟩ => (6 / 10, 13 / 10) | ⟨9, _⟩ => (9 / 10, 123 / 100)
  | ⟨10, _⟩ => (-126 / 100, 56 / 100) | ⟨11, _⟩ => (123 / 100, 281 / 100)
  | ⟨_ + 12, _⟩ => (16 / 10, 281 / 100)
/-- Second-attribute crisp intervals $[a_{j2}, b_{j2}]$ for the 13 rules of the Banana rule base. -/
noncomputable def bananaU2Interval : Fin 13 → ℝ × ℝ
  | ⟨0, _⟩ => (-19 / 10, 52 / 100) | ⟨1, _⟩ => (52 / 100, 8 / 10)
  | ⟨2, _⟩ => (-65 / 100, 52 / 100) | ⟨3, _⟩ => (-65 / 100, -15 / 100)
  | ⟨4, _⟩ => (-19 / 10, -65 / 100) | ⟨5, _⟩ => (81 / 100, 22 / 10)
  | ⟨6, _⟩ => (52 / 100, 22 / 10) | ⟨7, _⟩ => (8 / 10, 22 / 10)
  | ⟨8, _⟩ => (52 / 100, 22 / 10) | ⟨9, _⟩ => (-15 / 100, 52 / 100)
  | ⟨10, _⟩ => (-19 / 10, -65 / 100) | ⟨11, _⟩ => (-65 / 100, 81 / 100)
  | ⟨_ + 12, _⟩ => (-19 / 10, -65 / 100)
/-- Binary class label `Fin 2` of each Banana rule (`0` for rules `0..5`, `1` for rules `6..12`). -/
def bananaRuleClass (j : Fin 13) : Fin 2 := if j.val < 6 then 0 else 1
lemma bananaRuleClass_def : bananaRuleClass = fun j : Fin 13 ↦ if j.val < 6 then 0 else 1 := rfl
@[simp, grind =] lemma bananaRuleClass_apply (j : Fin 13) :
    bananaRuleClass j = if j.val < 6 then 0 else 1 := rfl
/-- Every crisp attribute interval in the 13-rule Banana rule base has width $\ge 7 / 25 = 0.28$. -/
theorem bananaRuleIntervals_width_ge (j : Fin 13) :
    7 / 25 ≤ (bananaU1Interval j).2 - (bananaU1Interval j).1 ∧
      7 / 25 ≤ (bananaU2Interval j).2 - (bananaU2Interval j).1 := by
  fin_cases j <;> norm_num [bananaU1Interval, bananaU2Interval]
/-- All 26 fuzzified Banana rule intervals satisfy $a - 1 / 4 < a + 1 / 10 < b - 1 / 10 < b + 1/4$.
-/
theorem bananaRuleIntervals_knots_lt (j : Fin 13) :
    ((bananaU1Interval j).1 - 1 / 4 < (bananaU1Interval j).1 + 1 / 10 ∧
      (bananaU1Interval j).1 + 1 / 10 < (bananaU1Interval j).2 - 1 / 10 ∧
      (bananaU1Interval j).2 - 1 / 10 < (bananaU1Interval j).2 + 1 / 4) ∧
    ((bananaU2Interval j).1 - 1 / 4 < (bananaU2Interval j).1 + 1 / 10 ∧
      (bananaU2Interval j).1 + 1 / 10 < (bananaU2Interval j).2 - 1 / 10 ∧
      (bananaU2Interval j).2 - 1 / 10 < (bananaU2Interval j).2 + 1 / 4) := by
  rcases bananaRuleIntervals_width_ge j with ⟨h1, h2⟩
  exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩

/-- Major-premise trapezoidal fuzzifier $T(a, b) : \mathbb{R} \to [0, 1]$ with support
$[a - 1/4, b + 1/4]$ and core $[a + 1/10, b - 1/10]$. -/
noncomputable def majorPremiseTrapezoid (a b u : ℝ) : I :=
  ⟨FuzzySet.trapezoidalMembership (a - 1 / 4) (a + 1 / 10) (b - 1 / 10) (b + 1 / 4) u,
    (FuzzySet.isUnitIntervalValued_trapezoidalMembership
      (a - 1 / 4) (a + 1 / 10) (b - 1 / 10) (b + 1 / 4) Set.univ).mem_Icc (Set.mem_univ u)⟩
lemma majorPremiseTrapezoid_def (a b : ℝ) :
    majorPremiseTrapezoid a b = fun u ↦
      ⟨FuzzySet.trapezoidalMembership (a - 1 / 4) (a + 1 / 10) (b - 1 / 10) (b + 1 / 4) u,
        (majorPremiseTrapezoid a b u).2⟩ := rfl
@[simp, grind =] lemma coe_majorPremiseTrapezoid (a b u : ℝ) :
    (majorPremiseTrapezoid a b u : ℝ) =
      FuzzySet.trapezoidalMembership (a - 1 / 4) (a + 1 / 10) (b - 1 / 10) (b + 1 / 4) u := rfl
private lemma majorPremiseTrapezoid_ramps_eq (a b u : ℝ) :
    (u - (a - 1 / 4)) / ((a + 1 / 10) - (a - 1 / 4)) = 20 * (u - a + 1 / 4) / 7 ∧
      ((b + 1 / 4) - u) / ((b + 1 / 4) - (b - 1 / 10)) = -20 * (u - b - 1 / 4) / 7 :=
  ⟨by ring, by ring⟩
/-- On the core $[a + 1/10, b - 1/10]$, `majorPremiseTrapezoid a b u` evaluates to $1$. -/
theorem coe_majorPremiseTrapezoid_of_mem_core {a b u : ℝ}
    (hu : u ∈ Set.Icc (a + 1 / 10) (b - 1 / 10)) : (majorPremiseTrapezoid a b u : ℝ) = 1 :=
  FuzzySet.trapezoidalMembership_eq_one_of_mem_Icc (by linarith) (by linarith) hu
/-- On the rising ramp $[a - 1/4, a + 1/10]$ (when $a + 1/10 \le b - 1/10$),
`majorPremiseTrapezoid a b u` equals $20 (u - a + 1/4) / 7$. -/
theorem coe_majorPremiseTrapezoid_of_mem_rising {a b u : ℝ} (hab : a + 1 / 10 ≤ b - 1 / 10)
    (hu : u ∈ Set.Icc (a - 1 / 4) (a + 1 / 10)) :
    (majorPremiseTrapezoid a b u : ℝ) = 20 * (u - a + 1 / 4) / 7 := by
  rcases majorPremiseTrapezoid_ramps_eq a b u with ⟨hrise, hfall⟩
  rw [coe_majorPremiseTrapezoid, FuzzySet.trapezoidalMembership_apply, hrise, hfall]
  have h1 : 20 * (u - a + 1 / 4) / 7 ≤ 1 := by linarith [hu.2]
  have h2 : 20 * (u - a + 1 / 4) / 7 ≤ -20 * (u - b - 1 / 4) / 7 := by linarith [hu.2]
  rw [min_eq_left h1, min_eq_left h2, max_eq_right (by linarith [hu.1])]
/-- On the falling ramp $[b - 1/10, b + 1/4]$ (when $a + 1/10 \le b - 1/10$),
`majorPremiseTrapezoid a b u` equals $-20 (u - b - 1/4) / 7$. -/
theorem coe_majorPremiseTrapezoid_of_mem_falling {a b u : ℝ} (hab : a + 1 / 10 ≤ b - 1 / 10)
    (hu : u ∈ Set.Icc (b - 1 / 10) (b + 1 / 4)) :
    (majorPremiseTrapezoid a b u : ℝ) = -20 * (u - b - 1 / 4) / 7 := by
  rcases majorPremiseTrapezoid_ramps_eq a b u with ⟨hrise, hfall⟩
  rw [coe_majorPremiseTrapezoid, FuzzySet.trapezoidalMembership_apply, hrise, hfall]
  have h1 : 1 ≤ 20 * (u - a + 1 / 4) / 7 := by linarith [hu.1]
  have h2 : -20 * (u - b - 1 / 4) / 7 ≤ 1 := by linarith [hu.1]
  rw [min_eq_right h1, min_eq_right h2, max_eq_right (by linarith [hu.2])]
/-- Outside $(a - 1/4, b + 1/4)$, `majorPremiseTrapezoid a b u` vanishes. -/
theorem coe_majorPremiseTrapezoid_of_outside {a b u : ℝ} (hu : u ≤ a - 1 / 4 ∨ b + 1 / 4 ≤ u) :
    (majorPremiseTrapezoid a b u : ℝ) = 0 := by
  rcases majorPremiseTrapezoid_ramps_eq a b u with ⟨hrise, hfall⟩
  rw [coe_majorPremiseTrapezoid, FuzzySet.trapezoidalMembership_apply, hrise, hfall]
  rcases hu with hleft | hright
  · exact max_eq_left (((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith))
  · exact max_eq_left ((min_le_right _ _).trans (by linarith))
/-- Complete four-branch piecewise formula for `majorPremiseTrapezoid a b u` whenever
$a + 1/10 \le b - 1/10$. -/
theorem coe_majorPremiseTrapezoid_piecewise {a b : ℝ} (hab : a + 1 / 10 ≤ b - 1 / 10) (u : ℝ)
    [Decidable (u ∈ Set.Icc (a + 1 / 10) (b - 1 / 10))]
    [Decidable (u ∈ Set.Icc (a - 1 / 4) (a + 1 / 10))]
    [Decidable (u ∈ Set.Icc (b - 1 / 10) (b + 1 / 4))] :
    (majorPremiseTrapezoid a b u : ℝ) =
      if u ∈ Set.Icc (a + 1 / 10) (b - 1 / 10) then 1
      else if u ∈ Set.Icc (a - 1 / 4) (a + 1 / 10) then 20 * (u - a + 1 / 4) / 7
      else if u ∈ Set.Icc (b - 1 / 10) (b + 1 / 4) then -20 * (u - b - 1 / 4) / 7
      else 0 := by
  split_ifs with hc hr hf
  · exact coe_majorPremiseTrapezoid_of_mem_core hc
  · exact coe_majorPremiseTrapezoid_of_mem_rising hab hr
  · exact coe_majorPremiseTrapezoid_of_mem_falling hab hf
  · refine coe_majorPremiseTrapezoid_of_outside ?_
    by_contra hout; push Not at hout
    rcases lt_trichotomy u (a + 1 / 10) with hlt | heq | hgt
    · exact hr ⟨hout.1.le, hlt.le⟩
    · exact hr ⟨by linarith, heq.le⟩
    · rcases le_or_gt u (b - 1 / 10) with hle | hgt' <;>
        [exact hc ⟨hgt.le, hle⟩; exact hf ⟨hgt'.le, hout.2.le⟩]
/-- Whenever $a + 1/10 \le b - 1/10$, `majorPremiseTrapezoid a b` is normal on $\mathbb{R}$. -/
theorem isNormalFuzzySet_majorPremiseTrapezoid {a b : ℝ} (hab : a + 1 / 10 ≤ b - 1 / 10) :
    IsNormalFuzzySet (majorPremiseTrapezoid a b) :=
  isNormalFuzzySet_iff.mpr ⟨a + 1 / 10,
    Subtype.ext (coe_majorPremiseTrapezoid_of_mem_core ⟨le_rfl, hab⟩)⟩

/-- Rising-ramp expression $2 (u - a + 1/4) / 7$ printed in the major-premise fuzzifier display. -/
noncomputable def printedStep3RisingRamp (a u : ℝ) : ℝ := 2 * (u - a + 1 / 4) / 7
lemma printedStep3RisingRamp_def :
    printedStep3RisingRamp = fun a u ↦ 2 * (u - a + 1 / 4) / 7 := rfl
@[simp, grind =] lemma printedStep3RisingRamp_apply (a u : ℝ) :
    printedStep3RisingRamp a u = 2 * (u - a + 1 / 4) / 7 := rfl
/-- At the left core endpoint $u = a + 1/10$, `printedStep3RisingRamp a` evaluates to $1 / 10$. -/
theorem printedStep3RisingRamp_at_core_left (a : ℝ) :
    printedStep3RisingRamp a (a + 1 / 10) = 1 / 10 := by rw [printedStep3RisingRamp_apply]; ring
/-- At the left core endpoint $u = a + 1/10$, `printedStep3RisingRamp a (a + 1/10) ≠ 1`. -/
theorem printedStep3RisingRamp_ne_one (a : ℝ) : printedStep3RisingRamp a (a + 1 / 10) ≠ 1 := by
  rw [printedStep3RisingRamp_at_core_left]; norm_num
/-- On the initial Banana rule's first-attribute interval $[-2.41, -1.26]$ (`bananaU1Interval 0`),
the printed falling-ramp domain $\{u \in \mathbb{R} \mid b - 1/10 \le u \le a + 1/4\}$ is empty
($-1.36 > -2.16$). -/
theorem printedStep3FallingDomain_rule1_empty :
    {u : ℝ | (bananaU1Interval 0).2 - 1 / 10 ≤ u ∧ u ≤ (bananaU1Interval 0).1 + 1 / 4} = ∅ := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, bananaU1Interval]
  intro h; linarith
/-- Tabulated four-knot trapezoidal membership parameters
$(a_{j1} - 1/4, a_{j1} + 1/10, b_{j1} - 1/10, b_{j1} + 1/4)$ for the first attribute across all
13 Banana rules. -/
noncomputable def bananaTable3U1Params : Fin 13 → ℝ × ℝ × ℝ × ℝ
  | ⟨0, _⟩ => (-2.66, -2.31, -1.36, -1.01) | ⟨1, _⟩ => (-1.15, -0.8, 0.5, 0.85)
  | ⟨2, _⟩ => (-1.51, -1.16, 0.8, 1.15) | ⟨3, _⟩ => (0.65, 1.0, 1.13, 1.48)
  | ⟨4, _⟩ => (0.31, 0.66, 1.5, 1.85) | ⟨5, _⟩ => (1.05, 1.4, 2.71, 3.06)
  | ⟨6, _⟩ => (-2.66, -2.31, -1.0, -0.65) | ⟨7, _⟩ => (-1.15, -0.8, 0.5, 0.85)
  | ⟨8, _⟩ => (0.35, 0.7, 1.2, 1.55) | ⟨9, _⟩ => (0.65, 1.0, 1.13, 1.48)
  | ⟨10, _⟩ => (-1.51, -1.16, 0.46, 0.81) | ⟨11, _⟩ => (0.98, 1.33, 2.71, 3.06)
  | ⟨_ + 12, _⟩ => (1.35, 1.7, 2.71, 3.06)
/-- Tabulated four-knot trapezoidal membership parameters
$(a_{j2} - 1/4, a_{j2} + 1/10, b_{j2} - 1/10, b_{j2} + 1/4)$ for the second attribute across all
13 Banana rules. -/
noncomputable def bananaTable3U2Params : Fin 13 → ℝ × ℝ × ℝ × ℝ
  | ⟨0, _⟩ => (-2.15, -1.8, 0.42, 0.77) | ⟨1, _⟩ => (0.27, 0.62, 0.7, 1.05)
  | ⟨2, _⟩ => (-0.9, -0.55, 0.42, 0.77) | ⟨3, _⟩ => (-0.9, -0.55, -0.25, 0.1)
  | ⟨4, _⟩ => (-2.15, -1.8, -0.75, -0.4) | ⟨5, _⟩ => (0.56, 0.91, 2.1, 2.45)
  | ⟨6, _⟩ => (0.27, 0.62, 2.1, 2.45) | ⟨7, _⟩ => (0.55, 0.9, 2.1, 2.45)
  | ⟨8, _⟩ => (0.27, 0.62, 2.1, 2.45) | ⟨9, _⟩ => (-0.4, -0.05, 0.42, 0.77)
  | ⟨10, _⟩ => (-2.15, -1.8, -0.75, -0.4) | ⟨11, _⟩ => (-0.9, -0.55, 0.71, 1.06)
  | ⟨_ + 12, _⟩ => (-2.15, -1.8, -0.75, -0.4)
/-- For every `j : Fin 13`, applying $(a - 1/4, a + 1/10, b - 1/10, b + 1/4)$ to
`bananaU1Interval j` and `bananaU2Interval j` agrees with `bananaTable3U1Params j` and
`bananaTable3U2Params j`. -/
theorem bananaTable3Params_eq (j : Fin 13) :
    ((bananaU1Interval j).1 - 1 / 4, (bananaU1Interval j).1 + 1 / 10,
      (bananaU1Interval j).2 - 1 / 10, (bananaU1Interval j).2 + 1 / 4) =
        bananaTable3U1Params j ∧
    ((bananaU2Interval j).1 - 1 / 4, (bananaU2Interval j).1 + 1 / 10,
      (bananaU2Interval j).2 - 1 / 10, (bananaU2Interval j).2 + 1 / 4) =
        bananaTable3U2Params j := by
  fin_cases j <;>
    norm_num [bananaU1Interval, bananaU2Interval, bananaTable3U1Params, bananaTable3U2Params]

/-- Consequent singleton membership grades $B_1, \dots, B_{13} \in [0, 1]$ representing regional
classification accuracies of the 13 Banana rules. -/
noncomputable def bananaConsequentDegree : Fin 13 → I
  | ⟨0, _⟩ => ⟨0.891, by norm_num, by norm_num⟩ | ⟨1, _⟩ => ⟨0.941, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨0.896, by norm_num, by norm_num⟩ | ⟨3, _⟩ => ⟨0.923, by norm_num, by norm_num⟩
  | ⟨4, _⟩ => ⟨0.958, by norm_num, by norm_num⟩ | ⟨5, _⟩ => ⟨0.637, by norm_num, by norm_num⟩
  | ⟨6, _⟩ => ⟨0.996, by norm_num, by norm_num⟩ | ⟨7, _⟩ => ⟨0.778, by norm_num, by norm_num⟩
  | ⟨8, _⟩ => ⟨0.795, by norm_num, by norm_num⟩ | ⟨9, _⟩ => ⟨0.968, by norm_num, by norm_num⟩
  | ⟨10, _⟩ => ⟨0.794, by norm_num, by norm_num⟩ | ⟨11, _⟩ => ⟨0.987, by norm_num, by norm_num⟩
  | ⟨_ + 12, _⟩ => ⟨0.983, by norm_num, by norm_num⟩
/-- Every Banana rule consequent singleton degree is strictly positive. -/
theorem bananaConsequentDegree_pos (j : Fin 13) : 0 < bananaConsequentDegree j := by
  fin_cases j <;> exact Subtype.coe_lt_coe.mp (by norm_num [bananaConsequentDegree])

/-- Rule weights for $\mathbf{FARC\text{-}HD}$ on the 13-rule Banana rule base ($1/6$ vs $1/7$). -/
noncomputable def bananaFARCWeight (j : Fin 13) : ℝ := if j.val < 6 then 1 / 6 else 1 / 7
lemma bananaFARCWeight_def :
    bananaFARCWeight = fun j : Fin 13 ↦ if j.val < 6 then (1 / 6 : ℝ) else 1 / 7 := rfl
@[simp, grind =] lemma bananaFARCWeight_apply (j : Fin 13) :
    bananaFARCWeight j = if j.val < 6 then 1 / 6 else 1 / 7 := rfl
/-- Every $\mathbf{FARC\text{-}HD}$ rule weight in the Banana rule base is strictly positive. -/
theorem bananaFARCWeight_pos (j : Fin 13) : 0 < bananaFARCWeight j := by
  rw [bananaFARCWeight_apply]; split_ifs <;> norm_num

/-- Concrete 13-rule fuzzified Banana rule set for $\mathbf{FARC\text{-}HD}$. -/
noncomputable def bananaFARCHDRules (j : Fin 13) : FARCHDRule ℝ ℝ (Fin 2) where
  ant1 := majorPremiseTrapezoid (bananaU1Interval j).1 (bananaU1Interval j).2
  ant2 := majorPremiseTrapezoid (bananaU2Interval j).1 (bananaU2Interval j).2
  classLabel := bananaRuleClass j
  ruleWeight := bananaFARCWeight j
/-- Concrete 13-rule fuzzified Banana rule set for $\mathbf{SO5I\text{-}FRC}$. -/
noncomputable def bananaSO5IFRCRules (j : Fin 13) : SO5IFRCRule ℝ ℝ Unit (Fin 2) where
  ant1 := majorPremiseTrapezoid (bananaU1Interval j).1 (bananaU1Interval j).2
  ant2 := majorPremiseTrapezoid (bananaU2Interval j).1 (bananaU2Interval j).2
  consequent := fun _ ↦ bananaConsequentDegree j
  classLabel := bananaRuleClass j
/-- Every rule in `bananaSO5IFRCRules` has a normal first-attribute antecedent fuzzy set. -/
theorem isNormalFuzzySet_bananaSO5IFRCRules_ant1 (j : Fin 13) :
    IsNormalFuzzySet (bananaSO5IFRCRules j).ant1 :=
  isNormalFuzzySet_majorPremiseTrapezoid (bananaRuleIntervals_knots_lt j).1.2.1.le
/-- Every rule in `bananaSO5IFRCRules` has a normal second-attribute antecedent fuzzy set. -/
theorem isNormalFuzzySet_bananaSO5IFRCRules_ant2 (j : Fin 13) :
    IsNormalFuzzySet (bananaSO5IFRCRules j).ant2 :=
  isNormalFuzzySet_majorPremiseTrapezoid (bananaRuleIntervals_knots_lt j).2.2.1.le
/-- Every rule in `bananaSO5IFRCRules` has a normal two-dimensional antecedent fuzzy set. -/
theorem isNormalFuzzySet_bananaSO5IFRCRules_antecedent2D (j : Fin 13) :
    IsNormalFuzzySet (bananaSO5IFRCRules j).antecedent2D :=
  isNormalFuzzySet_prodMinFuzzySet_iff.mpr
    ⟨isNormalFuzzySet_bananaSO5IFRCRules_ant1 j, isNormalFuzzySet_bananaSO5IFRCRules_ant2 j⟩

/-- Minor-premise symmetric triangular fuzzifier $A^*_a : \mathbb{R} \to [0, 1]$ centered at a
crisp attribute value $a \in \mathbb{R}$ with support $[a - 1/4, a + 1/4]$. -/
noncomputable def minorPremiseTriangle (a u : ℝ) : I :=
  ⟨FuzzySet.triangularMembership (a - 1 / 4) a (a + 1 / 4) u,
    (FuzzySet.trapezoidalMembership_eq_triangularMembership
      (by linarith : a - 1 / 4 < a) (by linarith : a < a + 1 / 4)) ▸
      (FuzzySet.isUnitIntervalValued_trapezoidalMembership
        (a - 1 / 4) a a (a + 1 / 4) Set.univ).mem_Icc (Set.mem_univ u)⟩
lemma minorPremiseTriangle_def (a : ℝ) :
    minorPremiseTriangle a = fun u ↦
      ⟨FuzzySet.triangularMembership (a - 1 / 4) a (a + 1 / 4) u,
        (minorPremiseTriangle a u).2⟩ := rfl
@[simp, grind =] lemma coe_minorPremiseTriangle (a u : ℝ) :
    (minorPremiseTriangle a u : ℝ) =
      FuzzySet.triangularMembership (a - 1 / 4) a (a + 1 / 4) u := rfl
private lemma minorPremiseTriangle_slopes_eq (a u : ℝ) :
    (u - (a - 1 / 4)) / (a - (a - 1 / 4)) = 4 * u - 4 * a + 1 ∧
      ((a + 1 / 4) - u) / ((a + 1 / 4) - a) = -4 * u + 4 * a + 1 := ⟨by ring, by ring⟩
/-- On the left ramp $[a - 1/4, a]$, `minorPremiseTriangle a u` equals $4 u - 4 a + 1$. -/
theorem coe_minorPremiseTriangle_of_mem_left {a u : ℝ} (hu : u ∈ Set.Icc (a - 1 / 4) a) :
    (minorPremiseTriangle a u : ℝ) = 4 * u - 4 * a + 1 := by
  rcases minorPremiseTriangle_slopes_eq a u with ⟨hl, hr⟩
  rw [coe_minorPremiseTriangle, FuzzySet.triangularMembership_apply, hl, hr,
    min_eq_left (by linarith [hu.2]), max_eq_right (by linarith [hu.1])]
/-- On the right ramp $[a, a + 1/4]$, `minorPremiseTriangle a u` equals $-4 u + 4 a + 1$. -/
theorem coe_minorPremiseTriangle_of_mem_right {a u : ℝ} (hu : u ∈ Set.Icc a (a + 1 / 4)) :
    (minorPremiseTriangle a u : ℝ) = -4 * u + 4 * a + 1 := by
  rcases minorPremiseTriangle_slopes_eq a u with ⟨hl, hr⟩
  rw [coe_minorPremiseTriangle, FuzzySet.triangularMembership_apply, hl, hr,
    min_eq_right (by linarith [hu.1]), max_eq_right (by linarith [hu.2])]
/-- Outside $(a - 1/4, a + 1/4)$, `minorPremiseTriangle a u` equals $0$. -/
theorem coe_minorPremiseTriangle_of_outside {a u : ℝ} (hu : u ≤ a - 1 / 4 ∨ a + 1 / 4 ≤ u) :
    (minorPremiseTriangle a u : ℝ) = 0 := by
  rcases minorPremiseTriangle_slopes_eq a u with ⟨hl, hr⟩
  rw [coe_minorPremiseTriangle, FuzzySet.triangularMembership_apply, hl, hr]
  rcases hu with hleft | hright
  · exact max_eq_left ((min_le_left _ _).trans (by linarith))
  · exact max_eq_left ((min_le_right _ _).trans (by linarith))
/-- Three-branch piecewise formula for `minorPremiseTriangle a u` on $\mathbb{R}$. -/
theorem coe_minorPremiseTriangle_piecewise (a u : ℝ)
    [Decidable (u ∈ Set.Icc (a - 1 / 4) a)] [Decidable (u ∈ Set.Icc a (a + 1 / 4))] :
    (minorPremiseTriangle a u : ℝ) =
      if u ∈ Set.Icc (a - 1 / 4) a then 4 * u - 4 * a + 1
      else if u ∈ Set.Icc a (a + 1 / 4) then -4 * u + 4 * a + 1 else 0 := by
  split_ifs with hl hr
  · exact coe_minorPremiseTriangle_of_mem_left hl
  · exact coe_minorPremiseTriangle_of_mem_right hr
  · refine coe_minorPremiseTriangle_of_outside ?_
    by_contra hout; push Not at hout
    rcases le_total u a with hle | hge <;> [exact hl ⟨hout.1.le, hle⟩; exact hr ⟨hge, hout.2.le⟩]
/-- At its center $u = a$, `minorPremiseTriangle a a` equals $1$. -/
@[simp, grind =] theorem minorPremiseTriangle_self (a : ℝ) : minorPremiseTriangle a a = 1 :=
  Subtype.ext <| (coe_minorPremiseTriangle_of_mem_left ⟨by linarith, le_rfl⟩).trans
    (by rw [Set.Icc.coe_one]; ring)
/-- For every $a \in \mathbb{R}$, `minorPremiseTriangle a` is normal on $\mathbb{R}$. -/
theorem isNormalFuzzySet_minorPremiseTriangle (a : ℝ) :
    IsNormalFuzzySet (minorPremiseTriangle a) :=
  isNormalFuzzySet_iff.mpr ⟨a, minorPremiseTriangle_self a⟩
/-- Whenever $[c - 1/4, c + 1/4] \subseteq [a + 1/10, b - 1/10]$, `minorPremiseTriangle c` is
pointwise bounded above by `majorPremiseTrapezoid a b`. -/
theorem minorPremiseTriangle_le_majorPremiseTrapezoid {c a b : ℝ}
    (ha : a + 1 / 10 ≤ c - 1 / 4) (hb : c + 1 / 4 ≤ b - 1 / 10) :
    minorPremiseTriangle c ≤ majorPremiseTrapezoid a b := fun w ↦ by
  by_cases hw : w ≤ c - 1 / 4 ∨ c + 1 / 4 ≤ w
  · exact Subtype.coe_le_coe.mp (by rw [coe_minorPremiseTriangle_of_outside hw]; exact nonneg _)
  · push Not at hw
    exact Subtype.coe_le_coe.mp (by
      rw [coe_majorPremiseTrapezoid_of_mem_core ⟨by linarith, by linarith⟩]; exact le_one _)

end BananaRuleSetAndFuzzification

/-! ### Section 5.3 — Experimental overlap functions, semi-overlap pairs, and $SO_4$ residual -/

section ExperimentalOperatorsAndClassifiers

/-! #### Overlap functions $O_a, O_b, O_c, O_d, O_e$ -/

/-- Overlap function $O_a(u, v) = \min(u, v)$ (Gödel t-norm). -/
def overlapOa : I → I → I := _root_.TNorm.godel
lemma overlapOa_def : overlapOa = ⇑_root_.TNorm.godel := rfl
@[simp, grind =] lemma overlapOa_apply (u v : I) : overlapOa u v = min u v := rfl
/-- `overlapOa` is an overlap function on $[0, 1]$. -/
theorem isOverlap_overlapOa : IsOverlap overlapOa := isOverlap_godel

/-- Overlap function $O_b(u, v) = u v$ (product t-norm). -/
def overlapOb : I → I → I := _root_.TNorm.product
lemma overlapOb_def : overlapOb = ⇑_root_.TNorm.product := rfl
@[simp, grind =] lemma overlapOb_apply (u v : I) : overlapOb u v = u * v := rfl
/-- `overlapOb` is an overlap function on $[0, 1]$. -/
theorem isOverlap_overlapOb : IsOverlap overlapOb := isOverlap_product

/-- Cubic polynomial overlap function $O_c(u, v) = \frac{u v (u + v)}{2}$ on $[0, 1]$. -/
noncomputable def overlapOc (u v : I) : I :=
  ⟨(u : ℝ) * v * ((u : ℝ) + v) / 2,
    div_nonneg (mul_nonneg (mul_nonneg (nonneg u) (nonneg v)) (add_nonneg (nonneg u) (nonneg v)))
      zero_le_two, by
      have hprod := (mul_le_of_le_one_right (nonneg u) (le_one v)).trans (le_one u)
      have hm := mul_le_mul hprod (by linarith [le_one u, le_one v] : (u : ℝ) + v ≤ 2)
        (add_nonneg (nonneg u) (nonneg v)) zero_le_one
      linarith⟩
lemma overlapOc_def :
    overlapOc = fun u v ↦ ⟨(u : ℝ) * v * ((u : ℝ) + v) / 2, (overlapOc u v).2⟩ := rfl
/-- Real evaluation `(overlapOc u v : ℝ) = u * v * (u + v) / 2`. -/
@[simp, grind =] lemma coe_overlapOc (u v : I) :
    (overlapOc u v : ℝ) = (u : ℝ) * v * ((u : ℝ) + v) / 2 := rfl
/-- `overlapOc` ($O_c(u, v) = u v (u + v) / 2$) is an overlap function on $[0, 1]$. -/
theorem isOverlap_overlapOc : IsOverlap overlapOc := by
  refine isOverlap_iff.mpr ⟨fun u v ↦ Subtype.ext (by simp only [coe_overlapOc]; ring),
    fun u v ↦ ?_, fun u v ↦ ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ Subtype.coe_le_coe.mp ?_, ?_⟩
  · rw [Subtype.ext_iff, coe_overlapOc, Set.Icc.coe_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_mul, zero_div]⟩
    rcases mul_eq_zero.mp (div_eq_zero_iff.mp h |>.resolve_right two_ne_zero) with hmul | hsum
    · exact hmul
    · rw [(by linarith [nonneg u, nonneg v] : (u : ℝ) = 0), zero_mul]
  · rw [Subtype.ext_iff, coe_overlapOc, Set.Icc.coe_one, coe_mul_eq_one_iff_and]
    refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ by rw [hu, hv, Set.Icc.coe_one]; norm_num⟩
    have hprod : (u : ℝ) * v ≤ 1 :=
      (mul_le_of_le_one_right (nonneg u) (le_one v)).trans (le_one u)
    have hsum : (u : ℝ) + v ≤ 2 := by linarith [le_one u, le_one v]
    refine coe_mul_eq_one_iff_and.mp (by_contra fun hne ↦ ?_)
    have hlt : (u : ℝ) * v < 1 := lt_of_le_of_ne hprod hne
    have hm : (u : ℝ) * v * ((u : ℝ) + v) < 2 := by
      by_cases hs : (u : ℝ) + v = 0
      · rw [hs, mul_zero]; norm_num
      · have hs_pos := lt_of_le_of_ne (add_nonneg (nonneg u) (nonneg v)) (Ne.symm hs); nlinarith
    linarith
  · simp only [coe_overlapOc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul hu hv (nonneg v₁) (nonneg u₂)) (add_le_add hu hv)
        (add_nonneg (nonneg u₁) (nonneg v₁)) (mul_nonneg (nonneg u₂) (nonneg v₂))) zero_le_two
  · exact Continuous.subtype_mk
      (((((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).mul
        ((continuous_subtype_val.comp continuous_fst).add
          (continuous_subtype_val.comp continuous_snd))).div_const 2)) _

/-- Square-root minimum overlap function $O_d(u, v) = \min(\sqrt{u}, \sqrt{v})$ on $[0, 1]$. -/
noncomputable def overlapOd : I → I → I := minPowSemiOverlap (1 / 2)
lemma overlapOd_def : overlapOd = minPowSemiOverlap (1 / 2) := rfl
/-- Real evaluation $(O_d(u, v) : \mathbb{R}) = \min(\sqrt{u}, \sqrt{v})$. -/
@[simp, grind =] theorem coe_overlapOd (u v : I) :
    (overlapOd u v : ℝ) = min (Real.sqrt u) (Real.sqrt v) := by
  rw [overlapOd_def, coe_minPowSemiOverlap_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
/-- `overlapOd` is an overlap function on $[0, 1]$. -/
theorem isOverlap_overlapOd : IsOverlap overlapOd := isOverlap_minPowSemiOverlap (by norm_num)
/-- Quadratic minimum overlap function $O_e(u, v) = \min(u^2, v^2)$ on $[0, 1]$. -/
noncomputable def overlapOe : I → I → I := minPowSemiOverlap 2
lemma overlapOe_def : overlapOe = minPowSemiOverlap 2 := rfl
/-- Real evaluation $(O_e(u, v) : \mathbb{R}) = \min(u^2, v^2)$. -/
@[simp, grind =] theorem coe_overlapOe (u v : I) :
    (overlapOe u v : ℝ) = min ((u : ℝ) ^ 2) ((v : ℝ) ^ 2) := by
  rw [overlapOe_def, coe_minPowSemiOverlap_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_two, Real.rpow_two]
/-- `overlapOe` is an overlap function on $[0, 1]$. -/
theorem isOverlap_overlapOe : IsOverlap overlapOe := isOverlap_minPowSemiOverlap (by norm_num)
/-- Five-element indexing `{O_a, O_b, O_c, O_d, O_e}` of the experimental overlap functions. -/
noncomputable def bananaOverlapChoice : Fin 5 → I → I → I
  | ⟨0, _⟩ => overlapOa | ⟨1, _⟩ => overlapOb | ⟨2, _⟩ => overlapOc
  | ⟨3, _⟩ => overlapOd | ⟨_ + 4, _⟩ => overlapOe
/-- Every member of `bananaOverlapChoice` is an overlap function on $[0, 1]$. -/
theorem isOverlap_bananaOverlapChoice (c : Fin 5) : IsOverlap (bananaOverlapChoice c) := by
  fin_cases c <;> [exact isOverlap_overlapOa; exact isOverlap_overlapOb; exact isOverlap_overlapOc;
    exact isOverlap_overlapOd; exact isOverlap_overlapOe]

/-! #### Semi-overlap operators $SO_1, SO_2, SO_3, SO_4$ and residual implications -/

/-- First experimental semi-overlap operator $SO_1$ (`cutoffProdSemiOverlap`). -/
noncomputable def so1Op : I → I → I := cutoffProdSemiOverlap
lemma so1Op_def : so1Op = cutoffProdSemiOverlap := rfl
@[simp, grind =] lemma so1Op_apply (u v : I) [Decidable ((u : ℝ) + v ≤ 1)] :
    so1Op u v = if (u : ℝ) + v ≤ 1 then 0 else u * v := cutoffProdSemiOverlap_apply u v
/-- `so1Op` is a semi-overlap function on $[0, 1]$. -/
theorem isSemiOverlap_so1Op : IsSemiOverlap so1Op := isSemiOverlap_cutoffProdSemiOverlap
/-- $1$ is a two-sided neutral element of `so1Op`. -/
theorem isNeutral_one_so1Op : IsNeutral so1Op 1 := isNeutral_one_cutoffProdSemiOverlap
/-- Closed-form residual implication $\to_1$ of `so1Op`. -/
theorem coe_residualImplication_so1Op (u v : I) [Decidable (u ≤ v)] :
    (residualImplication so1Op u v : ℝ) =
      if u ≤ v then 1 else max (1 - (u : ℝ)) ((v : ℝ) / u) :=
  coe_residualImplication_cutoffProdSemiOverlap u v
/-- Second experimental semi-overlap operator $SO_2$ (`hamacherZeroSemiOverlap`). -/
noncomputable def so2Op : I → I → I := hamacherZeroSemiOverlap
lemma so2Op_def : so2Op = hamacherZeroSemiOverlap := rfl
/-- Real formula $(SO_2(u, v) : \mathbb{R}) =
\max\left(\frac{u + v - 1}{u + v - u v}, 0\right)$ away from $(0, 0)$. -/
theorem coe_so2Op_eq_max {u v : I} (h : ¬ (u = 0 ∧ v = 0)) :
    (so2Op u v : ℝ) = max (((u : ℝ) + v - 1) / ((u : ℝ) + v - (u : ℝ) * v)) 0 :=
  coe_hamacherZeroSemiOverlap_eq_max h
/-- `so2Op` is a binary general overlap function on $[0, 1]$. -/
theorem isGeneralOverlap_so2Op : IsGeneralOverlap so2Op := isGeneralOverlap_hamacherZeroSemiOverlap
/-- `so2Op` is a semi-overlap function on $[0, 1]$. -/
theorem isSemiOverlap_so2Op : IsSemiOverlap so2Op := isSemiOverlap_hamacherZeroSemiOverlap
/-- $1$ is a two-sided neutral element of `so2Op`. -/
theorem isNeutral_one_so2Op : IsNeutral so2Op 1 := isNeutral_one_hamacherZeroSemiOverlap
/-- Closed-form residual implication $\to_2$ of `so2Op`. -/
theorem coe_residualImplication_so2Op (u v : I) [Decidable (u ≤ v)] :
    (residualImplication so2Op u v : ℝ) =
      if u ≤ v then 1 else ((u : ℝ) * v + 1 - u) / ((u : ℝ) * v + 1 - v) :=
  coe_residualImplication_hamacherZeroSemiOverlap u v
/-- Third experimental semi-overlap operator $SO_3(u, v) = \min(u, v)$ (Gödel t-norm). -/
def so3Op : I → I → I := _root_.TNorm.godel
lemma so3Op_def : so3Op = ⇑_root_.TNorm.godel := rfl
@[simp, grind =] lemma so3Op_apply (u v : I) : so3Op u v = min u v := rfl
/-- `so3Op` is an overlap function on $[0, 1]$. -/
theorem isOverlap_so3Op : IsOverlap so3Op := isOverlap_godel
/-- `so3Op` is a semi-overlap function on $[0, 1]$. -/
theorem isSemiOverlap_so3Op : IsSemiOverlap so3Op := isSemiOverlap_godel
/-- $1$ is a two-sided neutral element of `so3Op`. -/
theorem isNeutral_one_so3Op : IsNeutral so3Op 1 :=
  isNeutral_iff.mpr ⟨isLeftNeutral_iff.mpr _root_.TNorm.godel.one_left,
    isRightNeutral_iff.mpr _root_.TNorm.godel.one_right⟩
/-- Closed-form residual implication $\to_3$ of `so3Op`: $1$ if $u \le v$ and $v$ otherwise. -/
theorem coe_residualImplication_so3Op (u v : I) [Decidable (u ≤ v)] :
    (residualImplication so3Op u v : ℝ) = if u ≤ v then 1 else (v : ℝ) :=
  coe_residualImplication_godel u v

/-- Fourth experimental semi-overlap operator $SO_4$: equal to
$\frac{1 + \min(2u - 1, 2v - 1)\max((2u - 1)^2, (2v - 1)^2)}{2}$ when $u, v \in (1/2, 1]$, and
$\min(u, v)$ otherwise. -/
noncomputable def so4Op (u v : I) : I := by
  classical
  exact ⟨if 1 / 2 < (u : ℝ) ∧ 1 / 2 < (v : ℝ) then
      (1 + min (2 * (u : ℝ) - 1) (2 * (v : ℝ) - 1) *
        max ((2 * (u : ℝ) - 1) ^ 2) ((2 * (v : ℝ) - 1) ^ 2)) / 2
    else min (u : ℝ) (v : ℝ), by
    split_ifs with h
    · have hmin0 : 0 ≤ min (2 * (u : ℝ) - 1) (2 * (v : ℝ) - 1) :=
        le_min (by linarith [h.1]) (by linarith [h.2])
      have hmin1 : min (2 * (u : ℝ) - 1) (2 * (v : ℝ) - 1) ≤ 1 :=
        (min_le_left _ _).trans (by linarith [le_one u])
      have hmax0 : 0 ≤ max ((2 * (u : ℝ) - 1) ^ 2) ((2 * (v : ℝ) - 1) ^ 2) :=
        (sq_nonneg _).trans (le_max_left _ _)
      have hmax1 : max ((2 * (u : ℝ) - 1) ^ 2) ((2 * (v : ℝ) - 1) ^ 2) ≤ 1 :=
        max_le (by nlinarith [h.1, le_one u]) (by nlinarith [h.2, le_one v])
      have hprod1 := (mul_le_of_le_one_right hmin0 hmax1).trans hmin1
      exact ⟨div_nonneg (by linarith [mul_nonneg hmin0 hmax0]) zero_le_two, by linarith⟩
    · exact ⟨le_min (nonneg u) (nonneg v), (min_le_left _ _).trans (le_one u)⟩⟩
lemma so4Op_def :
    so4Op = fun u v ↦ by
      classical
      exact ⟨if 1 / 2 < (u : ℝ) ∧ 1 / 2 < (v : ℝ) then
          (1 + min (2 * (u : ℝ) - 1) (2 * (v : ℝ) - 1) *
            max ((2 * (u : ℝ) - 1) ^ 2) ((2 * (v : ℝ) - 1) ^ 2)) / 2
        else min (u : ℝ) (v : ℝ), (so4Op u v).2⟩ := rfl
/-- Real evaluation of `so4Op u v`: equal to
$\frac{1 + \min(2u - 1, 2v - 1)\max((2u - 1)^2, (2v - 1)^2)}{2}$ when $u, v > 1/2$, and $\min(u, v)$
otherwise. -/
@[simp, grind =] lemma coe_so4Op (u v : I) [Decidable (1 / 2 < (u : ℝ) ∧ 1 / 2 < (v : ℝ))] :
    (so4Op u v : ℝ) =
      if 1 / 2 < (u : ℝ) ∧ 1 / 2 < (v : ℝ) then
        (1 + min (2 * (u : ℝ) - 1) (2 * (v : ℝ) - 1) *
          max ((2 * (u : ℝ) - 1) ^ 2) ((2 * (v : ℝ) - 1) ^ 2)) / 2
      else min (u : ℝ) (v : ℝ) := by dsimp only [so4Op]; split_ifs <;> rfl
private lemma coe_so4Op_eq_add (u v : I) :
    (so4Op u v : ℝ) =
      min (min (u : ℝ) v) (1 / 2) +
        min (max 0 (2 * (u : ℝ) - 1)) (max 0 (2 * (v : ℝ) - 1)) *
          max (max 0 (2 * (u : ℝ) - 1) ^ 2) (max 0 (2 * (v : ℝ) - 1) ^ 2) / 2 := by
  classical
  rw [coe_so4Op]; split_ifs with h
  · have hx : max (0 : ℝ) (2 * (u : ℝ) - 1) = 2 * (u : ℝ) - 1 := max_eq_right (by linarith [h.1])
    have hy : max (0 : ℝ) (2 * (v : ℝ) - 1) = 2 * (v : ℝ) - 1 := max_eq_right (by linarith [h.2])
    rw [min_eq_right (le_min h.1.le h.2.le), hx, hy]; ring
  · have hmin_le : min (u : ℝ) v ≤ 1 / 2 := by
      by_contra hgt; have hlt : 1 / 2 < min (u : ℝ) v := not_le.mp hgt
      exact h ⟨hlt.trans_le (min_le_left _ _), hlt.trans_le (min_le_right _ _)⟩
    have hzero : min (max 0 (2 * (u : ℝ) - 1)) (max 0 (2 * (v : ℝ) - 1)) = 0 := by
      rcases not_and_or.mp h with hu | hv
      · rw [max_eq_left (by linarith : 2 * (u : ℝ) - 1 ≤ 0), min_eq_left (le_max_left _ _)]
      · rw [max_eq_left (by linarith : 2 * (v : ℝ) - 1 ≤ 0), min_eq_right (le_max_left _ _)]
    rw [min_eq_left hmin_le, hzero, zero_mul, zero_div, add_zero]
/-- `so4Op` ($SO_4$) is a jointly continuous overlap function on $[0, 1]$. -/
theorem isOverlap_so4Op : IsOverlap so4Op := by
  classical
  refine isOverlap_iff.mpr ⟨fun u v ↦ Subtype.ext ?_, fun u v ↦ ?_, fun u v ↦ ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ Subtype.coe_le_coe.mp ?_, ?_⟩
  · simp only [coe_so4Op_eq_add, min_comm (u : ℝ) v,
      min_comm (max 0 (2 * (u : ℝ) - 1)) (max 0 (2 * (v : ℝ) - 1)),
      max_comm (max 0 (2 * (u : ℝ) - 1) ^ 2) (max 0 (2 * (v : ℝ) - 1) ^ 2)]
  · rw [Subtype.ext_iff, coe_so4Op, Set.Icc.coe_zero, coe_mul_eq_zero_iff_or]
    split_ifs with h
    · have hprod0 : 0 ≤ min (2 * (u : ℝ) - 1) (2 * (v : ℝ) - 1) *
          max ((2 * (u : ℝ) - 1) ^ 2) ((2 * (v : ℝ) - 1) ^ 2) :=
        mul_nonneg (le_min (by linarith [h.1]) (by linarith [h.2]))
          ((sq_nonneg _).trans (le_max_left _ _))
      refine ⟨fun heq ↦ by linarith, fun hor ↦ ?_⟩
      rcases hor with rfl | rfl <;> [linarith [h.1, Set.Icc.coe_zero (R := ℝ)];
        linarith [h.2, Set.Icc.coe_zero (R := ℝ)]]
    · exact (show ((min u v : I) : ℝ) = (0 : I) ↔ u = 0 ∨ v = 0 from
        Subtype.coe_inj.trans unitInterval.min_eq_zero_iff)
  · rw [Subtype.ext_iff, coe_so4Op, Set.Icc.coe_one, coe_mul_eq_one_iff_and]
    split_ifs with h
    · refine ⟨fun heq ↦ ?_, fun ⟨hu, hv⟩ ↦ by rw [hu, hv, Set.Icc.coe_one]; norm_num⟩
      have hmin0 : 0 ≤ min (2 * (u : ℝ) - 1) (2 * (v : ℝ) - 1) :=
        le_min (by linarith [h.1]) (by linarith [h.2])
      have hmax1 : max ((2 * (u : ℝ) - 1) ^ 2) ((2 * (v : ℝ) - 1) ^ 2) ≤ 1 :=
        max_le (by nlinarith [h.1, le_one u]) (by nlinarith [h.2, le_one v])
      have hmin_ge : 1 ≤ min (2 * (u : ℝ) - 1) (2 * (v : ℝ) - 1) := by
        nlinarith [mul_le_of_le_one_right hmin0 hmax1]
      have hu1 : (1 : ℝ) ≤ u := by linarith [hmin_ge.trans (min_le_left _ _)]
      have hv1 : (1 : ℝ) ≤ v := by linarith [hmin_ge.trans (min_le_right _ _)]
      exact ⟨Subtype.ext (by rw [Set.Icc.coe_one]; exact le_antisymm (le_one u) hu1),
        Subtype.ext (by rw [Set.Icc.coe_one]; exact le_antisymm (le_one v) hv1)⟩
    · refine ⟨fun heq ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
      · have hu1 := heq.symm.trans_le (min_le_left (u : ℝ) v)
        have hv1 := heq.symm.trans_le (min_le_right (u : ℝ) v)
        exact False.elim (h ⟨by linarith, by linarith⟩)
      · rw [hu, hv, Set.Icc.coe_one] at h; exact False.elim (h ⟨by norm_num, by norm_num⟩)
  · rw [coe_so4Op_eq_add, coe_so4Op_eq_add]
    have hu' : (u₁ : ℝ) ≤ u₂ := hu; have hv' : (v₁ : ℝ) ≤ v₂ := hv
    have hx : max 0 (2 * (u₁ : ℝ) - 1) ≤ max 0 (2 * (u₂ : ℝ) - 1) := max_le_max le_rfl (by linarith)
    have hy : max 0 (2 * (v₁ : ℝ) - 1) ≤ max 0 (2 * (v₂ : ℝ) - 1) := max_le_max le_rfl (by linarith)
    refine add_le_add (min_le_min (min_le_min hu' hv') le_rfl)
      (div_le_div_of_nonneg_right (mul_le_mul (min_le_min hx hy)
        (max_le_max (pow_le_pow_left₀ (le_max_left _ _) hx 2)
          (pow_le_pow_left₀ (le_max_left _ _) hy 2))
        ((sq_nonneg _).trans (le_max_left _ _))
        (le_min (le_max_left _ _) (le_max_left _ _))) zero_le_two)
  · rw [Topology.IsInducing.subtypeVal.continuous_iff]
    have hfun : (Subtype.val ∘ fun q : I × I ↦ so4Op q.1 q.2) = fun q : I × I ↦
        min (min (q.1 : ℝ) q.2) (1 / 2) +
          min (max 0 (2 * (q.1 : ℝ) - 1)) (max 0 (2 * (q.2 : ℝ) - 1)) *
            max (max 0 (2 * (q.1 : ℝ) - 1) ^ 2) (max 0 (2 * (q.2 : ℝ) - 1) ^ 2) / 2 :=
      funext fun q ↦ coe_so4Op_eq_add q.1 q.2
    rw [hfun]
    have hx : Continuous (fun q : I × I ↦ max (0 : ℝ) (2 * (q.1 : ℝ) - 1)) :=
      continuous_const.max
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
    have hy : Continuous (fun q : I × I ↦ max (0 : ℝ) (2 * (q.2 : ℝ) - 1)) :=
      continuous_const.max
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
    exact (((continuous_subtype_val.comp continuous_fst).min
      (continuous_subtype_val.comp continuous_snd)).min continuous_const).add
      (((hx.min hy).mul ((hx.pow 2).max (hy.pow 2))).div_const 2)

/-- `so4Op` ($SO_4$) is a semi-overlap function on $[0, 1]$. -/
theorem isSemiOverlap_so4Op : IsSemiOverlap so4Op := isOverlap_so4Op.isSemiOverlap
/-- $1$ is a two-sided neutral element of `so4Op` ($SO_4$). -/
theorem isNeutral_one_so4Op : IsNeutral so4Op 1 := by
  classical
  rw [isSemiOverlap_so4Op.isNeutral_one_iff]; intro u; apply Subtype.ext
  rw [coe_so4Op, Set.Icc.coe_one]; split_ifs with h
  · have hmin : min (2 * (u : ℝ) - 1) (2 * (1 : ℝ) - 1) = 2 * (u : ℝ) - 1 :=
      min_eq_left (by linarith [le_one u])
    have hmax : max ((2 * (u : ℝ) - 1) ^ 2) ((2 * (1 : ℝ) - 1) ^ 2) = 1 := by
      have hsq : (2 * (u : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [h.1, le_one u]
      have hone : (2 * (1 : ℝ) - 1) ^ 2 = 1 := by norm_num
      rw [hone, max_eq_right hsq]
    rw [hmin, hmax]; ring
  · exact min_eq_left (le_one u)
/-- `so4Op` ($SO_4$) is genuinely non-associative on $[0, 1]$ (witnessed at $(3/4, 7/8, 7/8)$). -/
theorem not_assoc_so4Op : ¬ ∀ u v w : I, so4Op u (so4Op v w) = so4Op (so4Op u v) w := by
  classical
  intro hassoc
  let u : I := threeQuartersUnitInterval; let v : I := ⟨7 / 8, by norm_num, by norm_num⟩
  have hval := congrArg Subtype.val (hassoc u v v)
  simp only [coe_so4Op, u, v, coe_threeQuartersUnitInterval] at hval; norm_num at hval

/-- Real-valued formula printed for the residual implication $\to_4$ of $SO_4$. -/
noncomputable def so4PrintedResid (u v : I) : ℝ := by
  classical
  exact if 1 / 2 < (u : ℝ) ∧ 1 / 2 ≤ (v : ℝ) then
      min 1 (max (Real.sqrt (2 * (v : ℝ) - 1) / (2 * Real.sqrt (2 * (u : ℝ) - 1)))
        ((v : ℝ) / (2 * (2 * (u : ℝ) - 1) ^ 2)) + 1 / 2)
    else if (v : ℝ) < 1 / 2 ∧ v < u then (v : ℝ) else 1
lemma so4PrintedResid_def :
    so4PrintedResid = fun u v ↦ by
      classical
      exact if 1 / 2 < (u : ℝ) ∧ 1 / 2 ≤ (v : ℝ) then
          min 1 (max (Real.sqrt (2 * (v : ℝ) - 1) / (2 * Real.sqrt (2 * (u : ℝ) - 1)))
            ((v : ℝ) / (2 * (2 * (u : ℝ) - 1) ^ 2)) + 1 / 2)
        else if (v : ℝ) < 1 / 2 ∧ v < u then (v : ℝ) else 1 := rfl
@[simp, grind =] lemma so4PrintedResid_apply (u v : I)
    [Decidable (1 / 2 < (u : ℝ) ∧ 1 / 2 ≤ (v : ℝ))] [Decidable ((v : ℝ) < 1 / 2 ∧ v < u)] :
    so4PrintedResid u v =
      if 1 / 2 < (u : ℝ) ∧ 1 / 2 ≤ (v : ℝ) then
        min 1 (max (Real.sqrt (2 * (v : ℝ) - 1) / (2 * Real.sqrt (2 * (u : ℝ) - 1)))
          ((v : ℝ) / (2 * (2 * (u : ℝ) - 1) ^ 2)) + 1 / 2)
      else if (v : ℝ) < 1 / 2 ∧ v < u then (v : ℝ) else 1 := by
  dsimp only [so4PrintedResid]; split_ifs <;> rfl
/-- At $(u, v) = (1, 3/4)$, `so4PrintedResid` evaluates to $7 / 8$. -/
theorem so4PrintedResid_one_threeQuarters :
    so4PrintedResid 1 threeQuartersUnitInterval = 7 / 8 := by
  classical
  rw [so4PrintedResid_apply, Set.Icc.coe_one, coe_threeQuartersUnitInterval,
    ite_eq_left (by norm_num)]
  have h1 : (2 * (1 : ℝ) - 1) = 1 := by norm_num
  have h2 : (2 * (3 / 4 : ℝ) - 1) = 1 / 2 := by norm_num
  rw [h1, h2, Real.sqrt_one, mul_one]
  have hsq : Real.sqrt (1 / 2) ≤ 3 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [max_eq_right (by linarith : Real.sqrt (1 / 2) / 2 ≤ (3 / 4 : ℝ) / (2 * 1 ^ 2))]; norm_num
/-- At $(u, v) = (1, 3/4)$, `residualImplication so4Op` evaluates to $3 / 4$ by neutrality of $1$.
-/
theorem coe_residualImplication_so4Op_one_threeQuarters :
    (residualImplication so4Op 1 threeQuartersUnitInterval : ℝ) = 3 / 4 := by
  rw [one_residualImplication_eq_of_neutral isNeutral_one_so4Op, coe_threeQuartersUnitInterval]
/-- Statement discrepancy witness for $\to_4$: at $(1, 3/4)$, `so4PrintedResid` equals $7 / 8$,
whereas `residualImplication so4Op` equals $3 / 4$. -/
theorem so4PrintedResid_ne_residualImplication :
    so4PrintedResid 1 threeQuartersUnitInterval ≠
      (residualImplication so4Op 1 threeQuartersUnitInterval : ℝ) := by
  rw [so4PrintedResid_one_threeQuarters, coe_residualImplication_so4Op_one_threeQuarters]; norm_num

/-- Sharp closed-form evaluation of `residualImplication so4Op` across $[0, 1]^2$: on
$u \in (1/2, 1], v \in [1/2, 1]$, equal to
$\min\left(1, \min\left(\frac{\sqrt{2v - 1}}{2\sqrt{2u - 1}},
\frac{2v - 1}{2(2u - 1)^2}\right) + \frac{1}{2}\right)$; on $v < 1/2 \land v < u$, equal to $v$;
and equal to $1$ otherwise. -/
theorem coe_residualImplication_so4Op (u v : I)
    [Decidable (1 / 2 < (u : ℝ) ∧ 1 / 2 ≤ (v : ℝ))] [Decidable ((v : ℝ) < 1 / 2 ∧ v < u)] :
    (residualImplication so4Op u v : ℝ) =
      if 1 / 2 < (u : ℝ) ∧ 1 / 2 ≤ (v : ℝ) then
        min 1 (min (Real.sqrt (2 * (v : ℝ) - 1) / (2 * Real.sqrt (2 * (u : ℝ) - 1)))
          ((2 * (v : ℝ) - 1) / (2 * (2 * (u : ℝ) - 1) ^ 2)) + 1 / 2)
      else if (v : ℝ) < 1 / 2 ∧ v < u then (v : ℝ) else 1 := by
  classical
  split_ifs with h1 h2
  · set x : ℝ := 2 * (u : ℝ) - 1; set t : ℝ := 2 * (v : ℝ) - 1
    have hx_pos : 0 < x := by dsimp [x]; linarith [h1.1]
    have ht_nonneg : 0 ≤ t := by dsimp [t]; linarith [h1.2]
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    let b : ℝ := min (Real.sqrt t / (2 * Real.sqrt x)) (t / (2 * x ^ 2)) + 1 / 2
    have hb_ge_half : 1 / 2 ≤ b := by
      have hm : 0 ≤ min (Real.sqrt t / (2 * Real.sqrt x)) (t / (2 * x ^ 2)) :=
        le_min (div_nonneg (Real.sqrt_nonneg _) (by positivity))
          (div_nonneg ht_nonneg (by positivity))
      dsimp [b]; linarith
    let r : I := ⟨min 1 b, le_min zero_le_one (by linarith), min_le_left _ _⟩
    suffices residualImplication so4Op u v = r by rw [this]
    refine residualImplication_eq_of_isSemiOverlap_iff isSemiOverlap_so4Op fun w ↦ ?_
    rw [← Subtype.coe_le_coe, coe_so4Op, ← Subtype.coe_le_coe]
    dsimp [r]; rw [le_min_iff, and_iff_right (le_one w)]
    by_cases hw : 1 / 2 < (w : ℝ)
    · rw [ite_eq_left ⟨h1.1, hw⟩]
      set y : ℝ := 2 * (w : ℝ) - 1
      have hy_pos : 0 < y := by dsimp [y]; linarith
      have hrewrite : (1 + min x y * max (x ^ 2) (y ^ 2)) / 2 ≤ (v : ℝ) ↔
          max (x ^ 2 * y) (x * y ^ 2) ≤ t := by
        rw [min_mul_max_sq_eq_max hx_pos.le hy_pos.le]; dsimp [t]; constructor <;> intro h <;>
          linarith
      rw [hrewrite, max_le_iff]
      have hlin1 : x ^ 2 * y ≤ t ↔ (w : ℝ) ≤ t / (2 * x ^ 2) + 1 / 2 := by
        rw [mul_comm (x ^ 2) y, ← le_div_iff₀ hx2_pos]; dsimp [y]; ring_nf
        constructor <;> intro h <;> linarith
      have hlin2 : x * y ^ 2 ≤ t ↔ (w : ℝ) ≤ Real.sqrt t / (2 * Real.sqrt x) + 1 / 2 := by
        rw [mul_comm x (y ^ 2), ← le_div_iff₀ hx_pos, ← Real.le_sqrt hy_pos.le (div_nonneg
          ht_nonneg hx_pos.le), Real.sqrt_div ht_nonneg]
        dsimp [y]; ring_nf; constructor <;> intro h <;> linarith
      rw [hlin1, hlin2]; dsimp [b]
      exact ⟨fun ⟨ha, hb'⟩ ↦ by
          rcases min_choice (Real.sqrt t / (2 * Real.sqrt x)) (t / (2 * x ^ 2)) with hm | hm <;>
            [rw [hm]; rw [hm]] <;> linarith,
        fun hle ↦ ⟨le_trans hle (add_le_add_left (min_le_right _ _) _),
          le_trans hle (add_le_add_left (min_le_left _ _) _)⟩⟩
    · have hw_le : (w : ℝ) ≤ 1 / 2 := not_lt.mp hw
      rw [ite_eq_right (not_and_of_not_right _ hw)]
      exact ⟨fun _ ↦ hw_le.trans hb_ge_half, fun _ ↦ (min_le_right _ _).trans (hw_le.trans h1.2)⟩
  · suffices residualImplication so4Op u v = v by rw [this]
    refine residualImplication_eq_of_isSemiOverlap_iff isSemiOverlap_so4Op fun w ↦ ?_
    rw [← Subtype.coe_le_coe, coe_so4Op, ← Subtype.coe_le_coe]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · split_ifs at hw with hgt
      · have hprod0 : 0 ≤ min (2 * (u : ℝ) - 1) (2 * (w : ℝ) - 1) *
            max ((2 * (u : ℝ) - 1) ^ 2) ((2 * (w : ℝ) - 1) ^ 2) :=
          mul_nonneg (le_min (by linarith [hgt.1]) (by linarith [hgt.2]))
            ((sq_nonneg _).trans (le_max_left _ _))
        linarith [h2.1]
      · exact (min_le_iff.mp hw).resolve_left (Subtype.coe_lt_coe.mpr h2.2).not_ge
    · have hw_lt : ¬ (1 / 2 < (w : ℝ)) := by linarith [h2.1]
      rw [ite_eq_right (not_and_of_not_right _ hw_lt)]; exact (min_le_right _ _).trans hw
  · have huv : u ≤ v := by
      by_contra hnot
      have hvu : v < u := lt_of_not_ge hnot
      have hvu' : (v : ℝ) < u := Subtype.coe_lt_coe.mpr hvu
      rcases lt_or_ge (v : ℝ) (1 / 2) with hv_lt | hv_ge <;>
        [exact h2 ⟨hv_lt, hvu⟩; exact h1 ⟨hv_ge.trans_lt hvu', hv_ge⟩]
    rw [residualImplication_eq_one_of_le_neutral isSemiOverlap_so4Op isNeutral_one_so4Op huv,
      Set.Icc.coe_one]

/-- Simplified ordering-property form of `coe_residualImplication_so4Op`: $1$ if $u \le v$, $v$ if
$v < u \land v < 1/2$, and $\min\left(\frac{\sqrt{2v - 1}}{2\sqrt{2u - 1}},
\frac{2v - 1}{2(2u - 1)^2}\right) + \frac{1}{2}$ when $1/2 \le v < u$. -/
theorem coe_residualImplication_so4Op_eq_ite (u v : I) [Decidable (u ≤ v)]
    [Decidable ((v : ℝ) < 1 / 2)] :
    (residualImplication so4Op u v : ℝ) =
      if u ≤ v then 1 else if (v : ℝ) < 1 / 2 then (v : ℝ)
      else min (Real.sqrt (2 * (v : ℝ) - 1) / (2 * Real.sqrt (2 * (u : ℝ) - 1)))
        ((2 * (v : ℝ) - 1) / (2 * (2 * (u : ℝ) - 1) ^ 2)) + 1 / 2 := by
  classical
  split_ifs with huv hv_lt
  · rw [residualImplication_eq_one_of_le_neutral isSemiOverlap_so4Op isNeutral_one_so4Op huv,
      Set.Icc.coe_one]
  · have hvu : v < u := lt_of_not_ge huv
    rw [coe_residualImplication_so4Op,
      ite_eq_right (not_and_of_not_right _ (not_le_of_gt hv_lt)), ite_eq_left ⟨hv_lt, hvu⟩]
  · have hvu : (v : ℝ) < u := Subtype.coe_lt_coe.mpr (lt_of_not_ge huv)
    have hv_ge : 1 / 2 ≤ (v : ℝ) := not_lt.mp hv_lt
    rw [coe_residualImplication_so4Op, ite_eq_left ⟨hv_ge.trans_lt hvu, hv_ge⟩]
    have hsqrt_lt : Real.sqrt (2 * (v : ℝ) - 1) < Real.sqrt (2 * (u : ℝ) - 1) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hpos : 0 < 2 * Real.sqrt (2 * (u : ℝ) - 1) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (by linarith))
    have hdiv_lt : Real.sqrt (2 * (v : ℝ) - 1) / (2 * Real.sqrt (2 * (u : ℝ) - 1)) < 1 / 2 := by
      rw [div_lt_iff₀ hpos]; linarith
    have hmle := min_le_left (Real.sqrt (2 * (v : ℝ) - 1) / (2 * Real.sqrt (2 * (u : ℝ) - 1)))
      ((2 * (v : ℝ) - 1) / (2 * (2 * (u : ℝ) - 1) ^ 2))
    exact min_eq_right (by linarith)

/-! #### End-to-end instantiation on the 13-rule Banana classifiers -/

/-- Four-element indexing `{SO_1, SO_2, SO_3, SO_4}` of the experimental semi-overlap operators. -/
noncomputable def bananaSemiOverlapChoice : Fin 4 → I → I → I
  | ⟨0, _⟩ => so1Op | ⟨1, _⟩ => so2Op | ⟨2, _⟩ => so3Op | ⟨_ + 3, _⟩ => so4Op
/-- Every operator in `bananaSemiOverlapChoice` is a semi-overlap function on $[0, 1]$. -/
theorem isSemiOverlap_bananaSemiOverlapChoice (c : Fin 4) :
    IsSemiOverlap (bananaSemiOverlapChoice c) := by
  fin_cases c <;> [exact isSemiOverlap_so1Op; exact isSemiOverlap_so2Op; exact isSemiOverlap_so3Op;
    exact isSemiOverlap_so4Op]
/-- Every operator in `bananaSemiOverlapChoice` has $1$ as a two-sided neutral element. -/
theorem isNeutral_one_bananaSemiOverlapChoice (c : Fin 4) :
    IsNeutral (bananaSemiOverlapChoice c) 1 := by
  fin_cases c <;> [exact isNeutral_one_so1Op; exact isNeutral_one_so2Op; exact isNeutral_one_so3Op;
    exact isNeutral_one_so4Op]

/-- Explicit $\mathbf{SO5I\text{-}FRC}$ supremum formula for rule `j` of `bananaSO5IFRCRules` under
any per-rule assignment `choice : Fin 13 → Fin 4`. -/
theorem bananaSO5I_matchingDegree_eq (choice : Fin 13 → Fin 4) (j : Fin 13)
    (A_star1 A_star2 : ℝ → I) :
    so5iMatchingDegree (bananaSemiOverlapChoice (choice j)) (bananaSO5IFRCRules j)
        A_star1 A_star2 () =
      ⨆ u : ℝ × ℝ,
        bananaSemiOverlapChoice (choice j) (prodMinFuzzySet A_star1 A_star2 u)
          (bananaSemiOverlapChoice (choice j)
            (residualImplication (bananaSemiOverlapChoice (choice j))
              (prodMinFuzzySet A_star1 A_star2 u) ((bananaSO5IFRCRules j).antecedent2D u))
            (residualImplication (bananaSemiOverlapChoice (choice j))
              ((bananaSO5IFRCRules j).antecedent2D u) (bananaConsequentDegree j))) :=
  (isSemiOverlap_bananaSemiOverlapChoice (choice j)).so5iMatchingDegree_eq
    (isNeutral_one_bananaSemiOverlapChoice (choice j)) (bananaSO5IFRCRules j) A_star1 A_star2 ()
/-- When the input fuzzy sets match rule `j`'s trapezoidal antecedents, `so5iMatchingDegree`
recovers `bananaConsequentDegree j`. -/
theorem bananaSO5I_matchingDegree_self (choice : Fin 13 → Fin 4) (j : Fin 13) :
    so5iMatchingDegree (bananaSemiOverlapChoice (choice j)) (bananaSO5IFRCRules j)
        (bananaSO5IFRCRules j).ant1 (bananaSO5IFRCRules j).ant2 () =
      bananaConsequentDegree j :=
  congrFun ((isSemiOverlap_bananaSemiOverlapChoice (choice j)).so5iMatchingDegree_self
    (isNeutral_one_bananaSemiOverlapChoice (choice j))
    (isNormalFuzzySet_bananaSO5IFRCRules_ant1 j) (isNormalFuzzySet_bananaSO5IFRCRules_ant2 j)) ()
/-- Nonnegativity of `farcClassConfidence` on `bananaFARCHDRules` for every `choice : Fin 13 →
Fin 5`. -/
theorem bananaFARCHD_classConfidence_nonneg (choice : Fin 13 → Fin 5) (u : ℝ × ℝ) (c : Fin 2) :
    0 ≤ farcClassConfidence (fun j ↦ bananaOverlapChoice (choice j)) bananaFARCHDRules u c :=
  farcClassConfidence_nonneg _ u fun j _ ↦ (bananaFARCWeight_pos j).le
/-- Prediction existence for `bananaFARCHDRules` for every `choice : Fin 13 → Fin 5` and crisp
sample `u : ℝ × ℝ`. -/
theorem exists_bananaFARCHD_prediction (choice : Fin 13 → Fin 5) (u : ℝ × ℝ) :
    ∃ c : Fin 2,
      IsFARCHDPrediction (fun j ↦ bananaOverlapChoice (choice j)) bananaFARCHDRules u c :=
  exists_isFARCHDPrediction _ bananaFARCHDRules u
/-- Prediction existence for `bananaSO5IFRCRules` for every `choice : Fin 13 → Fin 4` and crisp
sample `(u₁, u₂)` fuzzified via `minorPremiseTriangle`. -/
theorem exists_bananaSO5IFRC_prediction (choice : Fin 13 → Fin 4) (u₁ u₂ : ℝ) :
    ∃ c : Fin 2,
      IsSO5IFRCPrediction (fun j ↦ bananaSemiOverlapChoice (choice j)) bananaSO5IFRCRules
        (minorPremiseTriangle u₁) (minorPremiseTriangle u₂) () c :=
  exists_isSO5IFRCPrediction _ bananaSO5IFRCRules
    (minorPremiseTriangle u₁) (minorPremiseTriangle u₂) ()
/-- At the interior sample $(-2, -1)$ of `bananaSO5IFRCRules 0`'s crisp region $[-2.41, -1.26]
\times [-1.9, 0.52]$, `so5iMatchingDegree` on `bananaSO5IFRCRules 0` evaluates to
`bananaConsequentDegree 0` ($891 / 1000$) for every `choice : Fin 13 → Fin 4`. -/
theorem bananaSO5I_matchingDegree_sample_rule0_eq (choice : Fin 13 → Fin 4) :
    so5iMatchingDegree (bananaSemiOverlapChoice (choice 0)) (bananaSO5IFRCRules 0)
        (minorPremiseTriangle (-2)) (minorPremiseTriangle (-1)) () =
      bananaConsequentDegree 0 :=
  congrFun ((isSemiOverlap_bananaSemiOverlapChoice (choice 0)).so5iMatchingDegree_eq_of_le
    (isNeutral_one_bananaSemiOverlapChoice (choice 0))
    (isNormalFuzzySet_minorPremiseTriangle (-2)) (isNormalFuzzySet_minorPremiseTriangle (-1))
    (minorPremiseTriangle_le_majorPremiseTrapezoid (by norm_num [bananaU1Interval])
      (by norm_num [bananaU1Interval]))
    (minorPremiseTriangle_le_majorPremiseTrapezoid (by norm_num [bananaU2Interval])
      (by norm_num [bananaU2Interval]))) ()
/-- At $(-2, -1)$, `bananaSO5IFRCRules 0` achieves strictly positive QIP matching degree for every
`choice : Fin 13 → Fin 4`. -/
theorem bananaSO5I_matchingDegree_sample_rule0_pos (choice : Fin 13 → Fin 4) :
    0 < so5iMatchingDegree (bananaSemiOverlapChoice (choice 0)) (bananaSO5IFRCRules 0)
      (minorPremiseTriangle (-2)) (minorPremiseTriangle (-1)) () := by
  rw [bananaSO5I_matchingDegree_sample_rule0_eq]; exact bananaConsequentDegree_pos 0
end ExperimentalOperatorsAndClassifiers
end Papers.arxiv_2203_00437
