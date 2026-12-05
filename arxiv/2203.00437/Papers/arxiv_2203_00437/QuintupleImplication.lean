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
public import PaperLib.Logic.ManyValued.QuintupleImplication
public import Papers.arxiv_2203_00437.SemiOverlap

/-!
# Quintuple Implication Principle, FITA, and Similarity-Based Multi-Rule Reasoning

Formalizes Section 4 of Xiaohong Zhang, Mei Wang, Benjamín Bedregal, Mengyuan Li, and Rong Liang,
*Semi-overlap Functions and Novel Fuzzy Reasoning Algorithms with Applications*
(`arXiv:2203.00437v1`), on `unitInterval` ($[0, 1]$), reusing
`PaperLib.Logic.ManyValued.QuintupleImplication` and `Papers.arxiv_2203_00437.SemiOverlap`.

## Main declarations

- **Section 4.1 (Single-rule QIP of FMP)**:
  `Papers.arxiv_2203_00437.isQIPFMPMaximizer_residualImplication_iff_eq_one`,
  `Papers.arxiv_2203_00437.isQIPFMPSolution_residualImplication_iff`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.isQIPFMPMaximizer_residualImplication_iff`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.isQIPFMPSolution_residualImplication`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.qipFMP_residualImplication_eq`,
  `Papers.arxiv_2203_00437.qipFMP_residualImplication_minMaxSqSemiOverlap_eq`,
  `Papers.arxiv_2203_00437.exists_nonassoc_isSemiOverlap_qipFMP`,
  `Papers.arxiv_2203_00437.ex43A`, `Papers.arxiv_2203_00437.ex43B`,
  `Papers.arxiv_2203_00437.ex43AStar`, `Papers.arxiv_2203_00437.ex43Step1`,
  `Papers.arxiv_2203_00437.ex43ExpectedBStar`, `Papers.arxiv_2203_00437.qipFMP_ex43`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.qipFMP_residualImplication_self_le`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.qipFMP_residualImplication_self`,
  `Papers.arxiv_2203_00437.isNormalFuzzySet_ex43A`, `Papers.arxiv_2203_00437.qipFMP_ex45`.
- **Section 4.2 (Multiple-rule QIP, FITA, Bustince similarity, Algorithm 1, and Theorem 4.9)**:
  `Papers.arxiv_2203_00437.model1AntecedentFold`,
  `Papers.arxiv_2203_00437.fitaMultiRuleQIP`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.fitaMultiRuleQIP_eq`,
  `Papers.arxiv_2203_00437.ex46A`, `Papers.arxiv_2203_00437.ex46B`,
  `Papers.arxiv_2203_00437.ex46Rule2Out`, `Papers.arxiv_2203_00437.ex46FitaOut`,
  `Papers.arxiv_2203_00437.isNormalFuzzySet_ex46A_zero`,
  `Papers.arxiv_2203_00437.qipFMP_ex46_rule1`, `Papers.arxiv_2203_00437.qipFMP_ex46_rule2`,
  `Papers.arxiv_2203_00437.fitaMultiRuleQIP_ex46_eq`,
  `Papers.arxiv_2203_00437.fitaMultiRuleQIP_ex46_ne`,
  `Papers.arxiv_2203_00437.IsLiteralDef47Similarity`,
  `Papers.arxiv_2203_00437.not_isLiteralDef47Similarity`,
  `Papers.arxiv_2203_00437.IsBustinceSimilarity`,
  `Papers.arxiv_2203_00437.hammingFuzzySimilarity`,
  `Papers.arxiv_2203_00437.isBustinceSimilarity_hammingFuzzySimilarity`,
  `Papers.arxiv_2203_00437.alg1ComponentOutput`, `Papers.arxiv_2203_00437.alg1RuleOutput`,
  `Papers.arxiv_2203_00437.alg1AvgSimilarity`, `Papers.arxiv_2203_00437.alg1MaxSimilarity`,
  `Papers.arxiv_2203_00437.alg1Weight`, `Papers.arxiv_2203_00437.alg1Output`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_iSup`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_iff`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_of_distinct_antecedents`,
  `Papers.arxiv_2203_00437.exists_alg1Output_at_rule_ne`,
  `Papers.arxiv_2203_00437.alg1Output_ex46_eq`.

## Source correspondence

Anchors refer to `3-1.tex` (Section 4, lines 681–1090):

- Section 4.1, Def. 4.1 (lines 698–706):
  `Papers.arxiv_2203_00437.isQIPFMPMaximizer_residualImplication_iff_eq_one`,
  `Papers.arxiv_2203_00437.isQIPFMPSolution_residualImplication_iff` (with `qipFMPObjective`,
  `IsQIPFMPMaximizer`, `IsQIPFMPSolution`, `qipFMP`).
- Section 4.1, Thm. 4.2 (, lines 708–756):
  `Papers.arxiv_2203_00437.IsSemiOverlap.isQIPFMPMaximizer_residualImplication_iff`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.isQIPFMPSolution_residualImplication`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.qipFMP_residualImplication_eq`,
  `Papers.arxiv_2203_00437.qipFMP_residualImplication_minMaxSqSemiOverlap_eq`,
  `Papers.arxiv_2203_00437.exists_nonassoc_isSemiOverlap_qipFMP`.
- Section 4.1, Ex. 4.3 (, lines 758–841): `Papers.arxiv_2203_00437.ex43A`,
  `Papers.arxiv_2203_00437.ex43B`, `Papers.arxiv_2203_00437.ex43AStar`,
  `Papers.arxiv_2203_00437.ex43Step1`, `Papers.arxiv_2203_00437.ex43ExpectedBStar`,
  `Papers.arxiv_2203_00437.ex43_step1_eq`, `Papers.arxiv_2203_00437.qipFMP_ex43`.
- Section 4.1, Thm. 4.4 (, lines 845–879) & Ex. 4.5 (lines 881–895):
  `Papers.arxiv_2203_00437.IsSemiOverlap.qipFMP_residualImplication_self_le`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.qipFMP_residualImplication_self`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.satisfiesGMP4_qipFMP_residualImplication`,
  `Papers.arxiv_2203_00437.isNormalFuzzySet_ex43A`, `Papers.arxiv_2203_00437.qipFMP_ex45`.
- Section 4.2, Models 1–2 & FITA (lines 901–979) and Ex. 4.6 (lines 982–1028):
  `Papers.arxiv_2203_00437.model1AntecedentFold`,
  `Papers.arxiv_2203_00437.fitaMultiRuleQIP`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.fitaMultiRuleQIP_eq`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.le_fitaMultiRuleQIP_at_rule`,
  `Papers.arxiv_2203_00437.ex46A`, `Papers.arxiv_2203_00437.ex46B`,
  `Papers.arxiv_2203_00437.ex46Rule2Out`, `Papers.arxiv_2203_00437.ex46FitaOut`,
  `Papers.arxiv_2203_00437.isNormalFuzzySet_ex46A_zero`,
  `Papers.arxiv_2203_00437.qipFMP_ex46_rule1`, `Papers.arxiv_2203_00437.qipFMP_ex46_rule2`,
  `Papers.arxiv_2203_00437.fitaMultiRuleQIP_ex46_eq`,
  `Papers.arxiv_2203_00437.fitaMultiRuleQIP_ex46_ne`.
- Section 4.2, Def. 4.7 (lines 1032–1044) & Ex. 4.8 (lines 1046–1053):
  `Papers.arxiv_2203_00437.IsLiteralDef47Similarity`,
  `Papers.arxiv_2203_00437.not_isLiteralDef47Similarity`,
  `Papers.arxiv_2203_00437.IsBustinceSimilarity`,
  `Papers.arxiv_2203_00437.IsBustinceSimilarity.isMatchingFunction`,
  `Papers.arxiv_2203_00437.hammingFuzzySimilarity`,
  `Papers.arxiv_2203_00437.coe_hammingFuzzySimilarity_of_nonempty`,
  `Papers.arxiv_2203_00437.isBustinceSimilarity_hammingFuzzySimilarity`.
- Section 4.2, Algorithm 1 (lines 1057–1082) & Thm. 4.9 (lines 1084–1090):
  `Papers.arxiv_2203_00437.alg1ComponentOutput`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.alg1ComponentOutput_eq`,
  `Papers.arxiv_2203_00437.alg1RuleOutput`, `Papers.arxiv_2203_00437.alg1AvgSimilarity`,
  `Papers.arxiv_2203_00437.alg1AvgSimilarity_eq_one_iff`,
  `Papers.arxiv_2203_00437.alg1MaxSimilarity`,
  `Papers.arxiv_2203_00437.alg1MaxSimilarity_eq_sup'`, `Papers.arxiv_2203_00437.alg1Weight`,
  `Papers.arxiv_2203_00437.alg1Output`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_iSup`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_iff`,
  `Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_of_distinct_antecedents`,
  `Papers.arxiv_2203_00437.exists_alg1Output_at_rule_ne`,
  `Papers.arxiv_2203_00437.alg1Output_ex46_eq`.

## Formalization Notes

- **Section 4.2, Definition 4.7 (`3-1.tex`, lines 1032–1044,
  `arXiv:2203.00437v1`) — statement discrepancy in condition `(4)`**:
  Condition `(4)` is printed as $A \le B \le C \le D \implies S(A, B) \le S(C, D)$ rather than the
  subinterval inclusion inequality $A \le B \le C \le D \implies S(A, D) \le S(B, C)$ of Bustince
  et al. (2008). On every nonempty universe $U$, instantiating printed `(4)` at
  $A = B = C = \bot$ and $D = \top$ together with `(3)` yields $1 = S(\bot, \bot) \le S(\bot, \top)$
  and hence $\bot = \top$, so no function satisfies the literal axioms
  (`Papers.arxiv_2203_00437.not_isLiteralDef47Similarity`). Replacing `(4)` by
  $S(A, D) \le S(B, C)$ (`Papers.arxiv_2203_00437.IsBustinceSimilarity`) restores consistency and
  validates Example 4.8 (`Papers.arxiv_2203_00437.isBustinceSimilarity_hammingFuzzySimilarity`).
- **Section 4.2, Algorithm 1 & Theorem 4.9 (`3-1.tex`,
  lines 1057–1090, `arXiv:2203.00437v1`) — statement discrepancy under duplicate rule antecedents**:
  In Algorithm 1, the supremum in $B^*_{ij}$ ranges over $U_j$ (printed $x \in X$), the union in
  $B^*_i$ aggregates the $n$ attribute outputs $j \in \{1, \dots, n\}$ (printed "$m$ results"), and
  $S = \max_i S_i$ and $I = \{i \mid S_i = S\}$ range over rules $1 \le i \le m$ (printed $n$ on
  line 1078). In the proof of Theorem 4.9 (line 1089), $S = S_{i_0} = 1$ is used to infer $w_i = 0$
  for all $i \ne i_0$; however, any rule $i$ sharing rule $i_0$'s antecedent tuple
  ($\forall j,\, A_{ij} = A_{i_0 j}$) also has $S_i = 1 = S$ and $w_i = 1$, giving
  $B^* = \bigsqcup_{\{i \mid \forall j,\, A_{ij} = A_{i_0 j}\}} B_i$
  (`Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_iSup`), which equals $B_{i_0}$ iff
  $B_i \le B_{i_0}$ for every rule sharing rule $i_0$'s antecedents
  (`Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_iff`, counterexample
  `Papers.arxiv_2203_00437.exists_alg1Output_at_rule_ne`, and distinct-antecedent repair
  `Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_of_distinct_antecedents`).
-/

@[expose] public section

namespace Papers.arxiv_2203_00437

open unitInterval

/-! ### Private residuation, finite-supremum, and arithmetic helpers -/

private lemma residualImplication_eq_one_iff_le {SO : I → I → I} (hSO : IsSemiOverlap SO)
    (h1 : IsNeutral SO 1) (x y : I) : residualImplication SO x y = 1 ↔ x ≤ y := by
  have hx1 : SO x 1 = x := hSO.isNeutral_one_iff.mp h1 x
  exact ⟨fun heq ↦ hx1 ▸ (hSO.le_residualImplication_iff x y 1).mpr heq.symm.le,
    fun hxy ↦ le_antisymm (le_one _) ((hSO.le_residualImplication_iff x y 1).mp (hx1.trans_le hxy))⟩
private lemma one_residualImplication_eq {SO : I → I → I} (h1 : IsNeutral SO 1) (y : I) :
    residualImplication SO 1 y = y :=
  hasLeftNeutrality_iff.mp
    (hasLeftNeutrality_residualImplication_of_isLeftNeutral_one (isNeutral_iff.mp h1).1) y
private lemma isNeutral_one_godel : IsNeutral _root_.TNorm.godel 1 :=
  isNeutral_iff.mpr ⟨isLeftNeutral_iff.mpr _root_.TNorm.godel.one_left,
    isRightNeutral_iff.mpr _root_.TNorm.godel.one_right⟩
private lemma residualImplication_godel_eq :
    residualImplication _root_.TNorm.godel = godelImplication :=
  (_root_.TNorm.resid_eq_residualImplication _root_.TNorm.godel).symm.trans _root_.TNorm.resid_godel
private lemma fin_three_ext {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext ⟨i, hi⟩; rcases i with _ | _ | _ | k <;> [exact h0; exact h1; exact h2; omega]
private lemma fin_four_ext {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | k <;> [exact h0; exact h1; exact h2; exact h3; omega]
private lemma iSup_fin_two (f : Fin 2 → I) : (⨆ i : Fin 2, f i) = max (f 0) (f 1) := by
  refine le_antisymm (iSup_le fun ⟨i, hi⟩ ↦ ?_) (max_le (le_iSup f 0) (le_iSup f 1))
  rcases i with _ | _ | k <;> [exact le_max_left _ _; exact le_max_right _ _; omega]
private lemma iSup_fin_three (f : Fin 3 → I) :
    (⨆ i : Fin 3, f i) = max (max (f 0) (f 1)) (f 2) := by
  refine le_antisymm (iSup_le fun ⟨i, hi⟩ ↦ ?_)
    (max_le (max_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2))
  rcases i with _ | _ | _ | k
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _
  · omega
private lemma iSup_fin_four (f : Fin 4 → I) :
    (⨆ i : Fin 4, f i) = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
  refine le_antisymm (iSup_le fun ⟨i, hi⟩ ↦ ?_)
    (max_le (max_le (le_iSup f 0) (le_iSup f 1)) (max_le (le_iSup f 2) (le_iSup f 3)))
  rcases i with _ | _ | _ | _ | k
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · omega
private lemma one_sub_abs_sub_nonneg (a b : I) : 0 ≤ 1 - |(a : ℝ) - b| := by
  have hab : |(a : ℝ) - b| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [nonneg b, le_one a], by linarith [nonneg a, le_one b]⟩
  linarith
private lemma one_sub_abs_sub_le_one (a b : I) : 1 - |(a : ℝ) - b| ≤ 1 := by
  linarith [abs_nonneg ((a : ℝ) - b)]

/-! ### Section 4.1 — Single-rule quintuple implication principle of FMP -/

section SingleRuleQIP

variable {U V : Type*}

/-- For the residual operator `residualImplication SO` of any binary operation `SO` on $[0, 1]$, a
fuzzy set $C : V \to [0, 1]$ maximizes the FMP quintuple implication objective iff that objective
equals $1$ at every $(u, v) \in U \times V$. -/
theorem isQIPFMPMaximizer_residualImplication_iff_eq_one (SO : I → I → I)
    {A A_star : U → I} {B C : V → I} :
    IsQIPFMPMaximizer (residualImplication SO) A B A_star C ↔
      ∀ u v, qipFMPObjective (residualImplication SO) A B A_star C u v = 1 :=
  isQIPFMPMaximizer_iff_eq_one (fun a _ _ h ↦ residualImplication_mono_right a h)
    (residualImplication_one_right SO)
/-- For the residual operator `residualImplication SO` of any binary operation `SO` on $[0, 1]$,
$B^*$ is the QIP FMP solution iff $B^*$ is the least fuzzy set on $V$ at which `qipFMPObjective`
takes the maximum value $1$ everywhere on $U \times V$. -/
theorem isQIPFMPSolution_residualImplication_iff (SO : I → I → I)
    {A A_star : U → I} {B B_star : V → I} :
    IsQIPFMPSolution (residualImplication SO) A B A_star B_star ↔
      IsLeast {C : V → I |
        ∀ u v, qipFMPObjective (residualImplication SO) A B A_star C u v = 1} B_star := by
  rw [isQIPFMPSolution_iff]
  have hset : {C : V → I | IsQIPFMPMaximizer (residualImplication SO) A B A_star C} =
      {C : V → I | ∀ u v, qipFMPObjective (residualImplication SO) A B A_star C u v = 1} :=
    Set.ext fun _ ↦ isQIPFMPMaximizer_residualImplication_iff_eq_one SO
  rw [hset]
/-- For any semi-overlap function `SO` with neutral element $1$ (without assuming associativity), a
candidate consequent $C : V \to [0, 1]$ is a pointwise QIP FMP maximizer for `residualImplication
SO` iff $C(v) \ge \sup_{u \in U} SO(A^*(u), SO(I_{SO}(A^*(u), A(u)), I_{SO}(A(u), B(v))))$ for all
$v \in V$. -/
theorem IsSemiOverlap.isQIPFMPMaximizer_residualImplication_iff {SO : I → I → I}
    (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1) {A : U → I} {B : V → I} {A_star : U → I}
    {C : V → I} :
    IsQIPFMPMaximizer (residualImplication SO) A B A_star C ↔
      (fun v ↦ ⨆ u : U, SO (A_star u) (SO (residualImplication SO (A_star u) (A u))
        (residualImplication SO (A u) (B v)))) ≤ C := by
  rw [isQIPFMPMaximizer_residualImplication_iff_eq_one SO]
  have hstep : ∀ u v, qipFMPObjective (residualImplication SO) A B A_star C u v = 1 ↔
      SO (A_star u) (SO (residualImplication SO (A_star u) (A u))
        (residualImplication SO (A u) (B v))) ≤ C v := fun u v ↦ by
    rw [qipFMPObjective_apply, residualImplication_eq_one_iff_le hSO h1,
      ← hSO.le_residualImplication_iff, ← hSO.le_residualImplication_iff]
  simp only [hstep]
  exact ⟨fun h v ↦ iSup_le fun u ↦ h u v,
    fun h u v ↦ (le_iSup (fun u' ↦ SO (A_star u')
      (SO (residualImplication SO (A_star u') (A u'))
        (residualImplication SO (A u') (B v)))) u).trans (h v)⟩
/-- For any semi-overlap function `SO` with neutral element $1$, the supremum formula
$v \mapsto \sup_{u \in U} SO(A^*(u), SO(I_{SO}(A^*(u), A(u)), I_{SO}(A(u), B(v))))$ is the QIP FMP
solution for `residualImplication SO`. -/
theorem IsSemiOverlap.isQIPFMPSolution_residualImplication {SO : I → I → I}
    (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1) (A : U → I) (B : V → I) (A_star : U → I) :
    IsQIPFMPSolution (residualImplication SO) A B A_star
      (fun v ↦ ⨆ u : U, SO (A_star u) (SO (residualImplication SO (A_star u) (A u))
        (residualImplication SO (A u) (B v)))) :=
  isQIPFMPSolution_iff.mpr ⟨(hSO.isQIPFMPMaximizer_residualImplication_iff h1).mpr le_rfl,
    fun _ hC ↦ (hSO.isQIPFMPMaximizer_residualImplication_iff h1).mp hC⟩
/-- Explicit QIP FMP closed-form solution for the residual implication of any semi-overlap function
`SO` with neutral element $1$:
$B^*(v) = \sup_{u \in U} SO(A^*(u), SO(I_{SO}(A^*(u), A(u)), I_{SO}(A(u), B(v))))$. -/
theorem IsSemiOverlap.qipFMP_residualImplication_eq {SO : I → I → I}
    (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1) (A : U → I) (B : V → I) (A_star : U → I)
    (v : V) :
    qipFMP (residualImplication SO) A B A_star v =
      ⨆ u : U, SO (A_star u) (SO (residualImplication SO (A_star u) (A u))
        (residualImplication SO (A u) (B v))) :=
  congrFun ((isQIPFMPSolution_iff_eq_qipFMP
    hSO.isResidualAdjoint_residualImplication.monotone_right_right
    hSO.isResidualAdjoint_residualImplication.isRightContinuousSecond_right).mp
    (hSO.isQIPFMPSolution_residualImplication h1 A B A_star)).symm v
/-- Instantiation of the QIP FMP closed-form formula on the genuinely non-associative overlap
function `minMaxSqSemiOverlap` ($SO(u, v) = \min(u, v) \max(u^2, v^2)$). -/
theorem qipFMP_residualImplication_minMaxSqSemiOverlap_eq
    (A : U → I) (B : V → I) (A_star : U → I) (v : V) :
    qipFMP (residualImplication minMaxSqSemiOverlap) A B A_star v =
      ⨆ u : U, minMaxSqSemiOverlap (A_star u)
        (minMaxSqSemiOverlap (residualImplication minMaxSqSemiOverlap (A_star u) (A u))
          (residualImplication minMaxSqSemiOverlap (A u) (B v))) :=
  isSemiOverlap_minMaxSqSemiOverlap.qipFMP_residualImplication_eq
    isNeutral_one_minMaxSqSemiOverlap A B A_star v
/-- Without assuming normality of $A$, the single-rule QIP FMP output at input $A^* = A$ is bounded
above by the rule consequent $B$ for every semi-overlap function `SO` with neutral element $1$. -/
theorem IsSemiOverlap.qipFMP_residualImplication_self_le {SO : I → I → I}
    (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1) (A : U → I) (B : V → I) :
    qipFMP (residualImplication SO) A B A ≤ B := fun v ↦ by
  rw [hSO.qipFMP_residualImplication_eq h1 A B A v]
  refine iSup_le fun u ↦ ?_
  rw [(residualImplication_eq_one_iff_le hSO h1 (A u) (A u)).mpr le_rfl,
    hSO.isNeutral_one_iff_left.mp h1]
  exact hSO.isResidualAdjoint_residualImplication.apply_upper_le (A u) (B v)
/-- Reversibility of single-rule QIP FMP: for any semi-overlap function `SO` with neutral element
$1$ and any normal antecedent fuzzy set $A : U \to [0, 1]$, the QIP FMP solution at input $A^* = A$
recovers $B$. -/
theorem IsSemiOverlap.qipFMP_residualImplication_self {SO : I → I → I}
    (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1) {A : U → I} (hA : IsNormalFuzzySet A)
    (B : V → I) : qipFMP (residualImplication SO) A B A = B := by
  refine le_antisymm (hSO.qipFMP_residualImplication_self_le h1 A B) fun v ↦ ?_
  rcases isNormalFuzzySet_iff.mp hA with ⟨u₀, hu₀⟩
  rw [hSO.qipFMP_residualImplication_eq h1 A B A v]
  have hterm : SO (A u₀) (SO (residualImplication SO (A u₀) (A u₀))
      (residualImplication SO (A u₀) (B v))) = B v := by
    rw [hu₀, residualImplication_one_right, one_residualImplication_eq h1 (B v),
      hSO.isNeutral_one_iff_left.mp h1, hSO.isNeutral_one_iff_left.mp h1]
  exact hterm.symm.trans_le (le_iSup (fun u ↦ SO (A u)
    (SO (residualImplication SO (A u) (A u)) (residualImplication SO (A u) (B v)))) u₀)
/-- `SatisfiesGMP4` form of single-rule QIP FMP reversibility on normal antecedents. -/
theorem IsSemiOverlap.satisfiesGMP4_qipFMP_residualImplication {SO : I → I → I}
    (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1) {A : U → I} (hA : IsNormalFuzzySet A)
    (B : V → I) : SatisfiesGMP4 A B (qipFMP (residualImplication SO) A B) :=
  satisfiesGMP4_iff.mpr (hSO.qipFMP_residualImplication_self h1 hA B)

end SingleRuleQIP

/-- Intended-domain witness showing that the semi-overlap QIP FMP closed form applies to a
non-associative semi-overlap function with neutral element $1$. -/
theorem exists_nonassoc_isSemiOverlap_qipFMP :
    ∃ SO : I → I → I, IsSemiOverlap SO ∧ IsNeutral SO 1 ∧
      (¬ ∀ u v w : I, SO u (SO v w) = SO (SO u v) w) ∧
      ∀ (A B A_star : Fin 2 → I) (v : Fin 2),
        qipFMP (residualImplication SO) A B A_star v =
          ⨆ u : Fin 2, SO (A_star u) (SO (residualImplication SO (A_star u) (A u))
            (residualImplication SO (A u) (B v))) :=
  ⟨minMaxSqSemiOverlap, isSemiOverlap_minMaxSqSemiOverlap, isNeutral_one_minMaxSqSemiOverlap,
    not_assoc_minMaxSqSemiOverlap,
    fun A B A_star v ↦ qipFMP_residualImplication_minMaxSqSemiOverlap_eq A B A_star v⟩

/-! ### Section 4.1 — Worked single-rule calculation and reversibility check -/

/-- Rule antecedent fuzzy set $A = [0, 0.4, 0.7, 1]$ on `Fin 4`. -/
noncomputable def ex43A : Fin 4 → I
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => ⟨4 / 10, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨7 / 10, by norm_num, by norm_num⟩ | ⟨_ + 3, _⟩ => 1
lemma ex43A_def : ex43A = fun
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => ⟨4 / 10, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨7 / 10, by norm_num, by norm_num⟩ | ⟨_ + 3, _⟩ => 1 := rfl
@[simp, grind =] lemma ex43A_zero : ex43A 0 = 0 := rfl
@[simp, grind =] lemma ex43A_one : ex43A 1 = ⟨4 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43A_two : ex43A 2 = ⟨7 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43A_three : ex43A 3 = 1 := rfl

/-- Rule consequent fuzzy set $B = [0.2, 0.5, 0.9, 1]$ on `Fin 4`. -/
noncomputable def ex43B : Fin 4 → I
  | ⟨0, _⟩ => ⟨2 / 10, by norm_num, by norm_num⟩ | ⟨1, _⟩ => ⟨5 / 10, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨9 / 10, by norm_num, by norm_num⟩ | ⟨_ + 3, _⟩ => 1
lemma ex43B_def : ex43B = fun
  | ⟨0, _⟩ => ⟨2 / 10, by norm_num, by norm_num⟩ | ⟨1, _⟩ => ⟨5 / 10, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨9 / 10, by norm_num, by norm_num⟩ | ⟨_ + 3, _⟩ => 1 := rfl
@[simp, grind =] lemma ex43B_zero : ex43B 0 = ⟨2 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43B_one : ex43B 1 = ⟨5 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43B_two : ex43B 2 = ⟨9 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43B_three : ex43B 3 = 1 := rfl

/-- Input fuzzy set $A^* = [0.1, 0.3, 0.5, 0.9]$ on `Fin 4`. -/
noncomputable def ex43AStar : Fin 4 → I
  | ⟨0, _⟩ => ⟨1 / 10, by norm_num, by norm_num⟩ | ⟨1, _⟩ => ⟨3 / 10, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨5 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 3, _⟩ => ⟨9 / 10, by norm_num, by norm_num⟩
lemma ex43AStar_def : ex43AStar = fun
  | ⟨0, _⟩ => ⟨1 / 10, by norm_num, by norm_num⟩ | ⟨1, _⟩ => ⟨3 / 10, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨5 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 3, _⟩ => ⟨9 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43AStar_zero : ex43AStar 0 = ⟨1 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43AStar_one : ex43AStar 1 = ⟨3 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43AStar_two : ex43AStar 2 = ⟨5 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43AStar_three : ex43AStar 3 = ⟨9 / 10, by norm_num, by norm_num⟩ := rfl

/-- Intermediate implication vector $[0, 1, 1, 1]$ representing $u \mapsto (A^*(u) \to A(u))$ for
`ex43AStar` and `ex43A` under the Gödel residual implication. -/
def ex43Step1 : Fin 4 → I | ⟨0, _⟩ => 0 | ⟨_ + 1, _⟩ => 1
lemma ex43Step1_def : ex43Step1 = (fun | ⟨0, _⟩ => 0 | ⟨_ + 1, _⟩ => 1) := rfl
@[simp, grind =] lemma ex43Step1_zero : ex43Step1 0 = 0 := rfl
@[simp, grind =] lemma ex43Step1_one : ex43Step1 1 = 1 := rfl
@[simp, grind =] lemma ex43Step1_two : ex43Step1 2 = 1 := rfl
@[simp, grind =] lemma ex43Step1_three : ex43Step1 3 = 1 := rfl

/-- Inferred QIP FMP output $B^* = [0.2, 0.5, 0.9, 0.9]$ on `Fin 4` for `ex43A`, `ex43B`, and
`ex43AStar` under the Gödel t-norm and its residual implication. -/
noncomputable def ex43ExpectedBStar : Fin 4 → I
  | ⟨0, _⟩ => ⟨2 / 10, by norm_num, by norm_num⟩ | ⟨1, _⟩ => ⟨5 / 10, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨9 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 3, _⟩ => ⟨9 / 10, by norm_num, by norm_num⟩
lemma ex43ExpectedBStar_def : ex43ExpectedBStar = fun
  | ⟨0, _⟩ => ⟨2 / 10, by norm_num, by norm_num⟩ | ⟨1, _⟩ => ⟨5 / 10, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨9 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 3, _⟩ => ⟨9 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43ExpectedBStar_zero :
    ex43ExpectedBStar 0 = ⟨2 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43ExpectedBStar_one :
    ex43ExpectedBStar 1 = ⟨5 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43ExpectedBStar_two :
    ex43ExpectedBStar 2 = ⟨9 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex43ExpectedBStar_three :
    ex43ExpectedBStar 3 = ⟨9 / 10, by norm_num, by norm_num⟩ := rfl

/-- Pointwise evaluation of $u \mapsto I_{\min}(A^*(u), A(u))$ on `ex43AStar` and `ex43A`,
yielding `[0, 1, 1, 1]`. -/
theorem ex43_step1_eq :
    (fun u ↦ residualImplication _root_.TNorm.godel (ex43AStar u) (ex43A u)) = ex43Step1 := by
  classical rw [residualImplication_godel_eq]
  refine fin_four_ext ?_ ?_ ?_ ?_ <;> apply Subtype.ext <;>
    simp only [godelImplication_apply, ← Subtype.coe_le_coe, ex43AStar_zero, ex43AStar_one,
      ex43AStar_two, ex43AStar_three, ex43A_zero, ex43A_one, ex43A_two, ex43A_three,
      ex43Step1_zero, ex43Step1_one, ex43Step1_two, ex43Step1_three, Set.Icc.coe_zero,
      Set.Icc.coe_one] <;> norm_num
/-- Verification that the QIP FMP solution for `(ex43A, ex43B, ex43AStar)` under the Gödel t-norm
equals `[0.2, 0.5, 0.9, 0.9]`. -/
theorem qipFMP_ex43 :
    qipFMP (residualImplication _root_.TNorm.godel) ex43A ex43B ex43AStar =
      ex43ExpectedBStar := by
  classical
  have hSO := TNorm.IsResiduated.isSemiOverlap _root_.TNorm.isResiduated_godel
  have hform : ∀ v : Fin 4,
      qipFMP (residualImplication _root_.TNorm.godel) ex43A ex43B ex43AStar v =
        ⨆ u : Fin 4, min (ex43AStar u) (min (ex43Step1 u)
          (godelImplication (ex43A u) (ex43B v))) := fun v ↦ by
    rw [hSO.qipFMP_residualImplication_eq isNeutral_one_godel]
    refine iSup_congr fun u ↦ ?_
    rw [congrFun ex43_step1_eq u, residualImplication_godel_eq,
      _root_.TNorm.godel_apply, _root_.TNorm.godel_apply]
  have hmin : ∀ a b : I, ((min a b : I) : ℝ) = min (a : ℝ) (b : ℝ) := fun _ _ ↦ rfl
  have hmax : ∀ a b : I, ((max a b : I) : ℝ) = max (a : ℝ) (b : ℝ) := fun _ _ ↦ rfl
  refine fin_four_ext ?_ ?_ ?_ ?_ <;> rw [hform, iSup_fin_four] <;> apply Subtype.ext <;>
    simp only [hmax, hmin, godelImplication_apply, ← Subtype.coe_le_coe,
      ex43A_zero, ex43A_one, ex43A_two, ex43A_three, ex43B_zero, ex43B_one, ex43B_two, ex43B_three,
      ex43AStar_zero, ex43AStar_one, ex43AStar_two, ex43AStar_three,
      ex43Step1_zero, ex43Step1_one, ex43Step1_two, ex43Step1_three, ex43ExpectedBStar_zero,
      ex43ExpectedBStar_one, ex43ExpectedBStar_two, ex43ExpectedBStar_three,
      Set.Icc.coe_zero, Set.Icc.coe_one] <;> norm_num
/-- The antecedent fuzzy set `ex43A` is normal (attaining $1$ at index $3$). -/
theorem isNormalFuzzySet_ex43A : IsNormalFuzzySet ex43A :=
  isNormalFuzzySet_iff.mpr ⟨3, ex43A_three⟩
/-- Reversibility check on `(ex43A, ex43B)`: when $A^* = A$, the Gödel QIP FMP output equals
`ex43B`. -/
theorem qipFMP_ex45 :
    qipFMP (residualImplication _root_.TNorm.godel) ex43A ex43B ex43A = ex43B :=
  (TNorm.IsResiduated.isSemiOverlap _root_.TNorm.isResiduated_godel).qipFMP_residualImplication_self
    isNeutral_one_godel isNormalFuzzySet_ex43A ex43B

/-! ### Section 4.2 — Multi-rule reduction, FITA, and failure of multi-rule FITA reversibility -/

section MultiRuleFITA

/-- Left-associated conjunctive reduction $A_{i1}(u_1) \odot \dots \odot A_{in}(u_n)$ converting a
multi-attribute antecedent tuple `As : ∀ j : Fin n, U j → I` on $\prod_{j=1}^n U_j$ into a single
fuzzy set on the product space (`1` for $n = 0$ and `As 0 (u 0)` for $n = 1$). -/
def model1AntecedentFold : {n : ℕ} → {U : Fin n → Type*} → (I → I → I) →
    (∀ j : Fin n, U j → I) → (∀ j : Fin n, U j) → I
  | 0, _, _, _, _ => 1
  | 1, _, _, As, u => As 0 (u 0)
  | n + 2, U, SO, As, u =>
      SO (model1AntecedentFold (n := n + 1) (U := fun j ↦ U j.castSucc) SO
            (fun j ↦ As j.castSucc) (fun j ↦ u j.castSucc))
        (As (Fin.last (n + 1)) (u (Fin.last (n + 1))))
@[simp, grind =] lemma model1AntecedentFold_zero {U : Fin 0 → Type*} (SO : I → I → I)
    (As : ∀ j : Fin 0, U j → I) (u : ∀ j : Fin 0, U j) : model1AntecedentFold SO As u = 1 := rfl
@[simp, grind =] lemma model1AntecedentFold_one {U : Fin 1 → Type*} (SO : I → I → I)
    (As : ∀ j : Fin 1, U j → I) (u : ∀ j : Fin 1, U j) :
    model1AntecedentFold SO As u = As 0 (u 0) := rfl
@[simp, grind =] lemma model1AntecedentFold_two {U : Fin 2 → Type*} (SO : I → I → I)
    (As : ∀ j : Fin 2, U j → I) (u : ∀ j : Fin 2, U j) :
    model1AntecedentFold SO As u = SO (As 0 (u 0)) (As 1 (u 1)) := rfl
lemma model1AntecedentFold_succ_succ {n : ℕ} {U : Fin (n + 2) → Type*} (SO : I → I → I)
    (As : ∀ j : Fin (n + 2), U j → I) (u : ∀ j : Fin (n + 2), U j) :
    model1AntecedentFold SO As u =
      SO (model1AntecedentFold (n := n + 1) (U := fun j ↦ U j.castSucc) SO
            (fun j ↦ As j.castSucc) (fun j ↦ u j.castSucc))
        (As (Fin.last (n + 1)) (u (Fin.last (n + 1)))) := rfl

/-- First-Inference-Then-Aggregation (FITA) multi-rule QIP operator: evaluates `qipFMP` with
`residualImplication SO` on each rule $(A_i, B_i)$ and aggregates by pointwise supremum over
$i \in \iota$. -/
noncomputable def fitaMultiRuleQIP {ι U V : Type*} (SO : I → I → I)
    (A : ι → U → I) (B : ι → V → I) (A_star : U → I) (v : V) : I :=
  ⨆ i : ι, qipFMP (residualImplication SO) (A i) (B i) A_star v
lemma fitaMultiRuleQIP_def {ι U V : Type*} (SO : I → I → I)
    (A : ι → U → I) (B : ι → V → I) (A_star : U → I) :
    fitaMultiRuleQIP SO A B A_star =
      fun v ↦ ⨆ i : ι, qipFMP (residualImplication SO) (A i) (B i) A_star v := rfl
@[simp, grind =] lemma fitaMultiRuleQIP_apply {ι U V : Type*} (SO : I → I → I)
    (A : ι → U → I) (B : ι → V → I) (A_star : U → I) (v : V) :
    fitaMultiRuleQIP SO A B A_star v =
      ⨆ i : ι, qipFMP (residualImplication SO) (A i) (B i) A_star v := rfl
/-- Explicit double-supremum closed form of `fitaMultiRuleQIP` for any semi-overlap function `SO`
with neutral element $1$. -/
theorem IsSemiOverlap.fitaMultiRuleQIP_eq {ι U V : Type*} {SO : I → I → I}
    (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1)
    (A : ι → U → I) (B : ι → V → I) (A_star : U → I) (v : V) :
    fitaMultiRuleQIP SO A B A_star v =
      ⨆ i : ι, ⨆ u : U, SO (A_star u) (SO (residualImplication SO (A_star u) (A i u))
        (residualImplication SO (A i u) (B i v))) := by
  rw [fitaMultiRuleQIP_apply]
  exact iSup_congr fun i ↦ hSO.qipFMP_residualImplication_eq h1 (A i) (B i) A_star v
/-- When rule $i_0$ has a normal antecedent $A_{i_0}$, the FITA multi-rule QIP output at input
$A^* = A_{i_0}$ dominates $B_{i_0}$. -/
theorem IsSemiOverlap.le_fitaMultiRuleQIP_at_rule {ι U V : Type*} {SO : I → I → I}
    (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1)
    {A : ι → U → I} (B : ι → V → I) {i₀ : ι} (hA : IsNormalFuzzySet (A i₀)) :
    B i₀ ≤ fitaMultiRuleQIP SO A B (A i₀) := fun v ↦ by
  rw [fitaMultiRuleQIP_apply]
  exact (congrFun (hSO.qipFMP_residualImplication_self h1 hA (B i₀)).symm v).trans_le
    (le_iSup (fun i ↦ qipFMP (residualImplication SO) (A i) (B i) (A i₀) v) i₀)

/-- Two-rule antecedent family on `Fin 3` with $A_1 = [0.1, 0.6, 1]$ and
$A_2 = [0.2, 0.4, 0.8]$. -/
noncomputable def ex46A : Fin 2 → Fin 3 → I
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1 / 10, by norm_num, by norm_num⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨6 / 10, by norm_num, by norm_num⟩ | ⟨0, _⟩, ⟨_ + 2, _⟩ => 1
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => ⟨2 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 1, _⟩, ⟨1, _⟩ => ⟨4 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 1, _⟩, ⟨_ + 2, _⟩ => ⟨8 / 10, by norm_num, by norm_num⟩
lemma ex46A_def : ex46A = fun
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1 / 10, by norm_num, by norm_num⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨6 / 10, by norm_num, by norm_num⟩ | ⟨0, _⟩, ⟨_ + 2, _⟩ => 1
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => ⟨2 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 1, _⟩, ⟨1, _⟩ => ⟨4 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 1, _⟩, ⟨_ + 2, _⟩ => ⟨8 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46A_zero_zero : ex46A 0 0 = ⟨1 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46A_zero_one : ex46A 0 1 = ⟨6 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46A_zero_two : ex46A 0 2 = 1 := rfl
@[simp, grind =] lemma ex46A_one_zero : ex46A 1 0 = ⟨2 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46A_one_one : ex46A 1 1 = ⟨4 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46A_one_two : ex46A 1 2 = ⟨8 / 10, by norm_num, by norm_num⟩ := rfl

/-- Two-rule consequent family on `Fin 3` with $B_1 = [0.3, 0.7, 1]$ and
$B_2 = [0.1, 0.8, 1]$. -/
noncomputable def ex46B : Fin 2 → Fin 3 → I
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨3 / 10, by norm_num, by norm_num⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨7 / 10, by norm_num, by norm_num⟩ | ⟨0, _⟩, ⟨_ + 2, _⟩ => 1
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => ⟨1 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 1, _⟩, ⟨1, _⟩ => ⟨8 / 10, by norm_num, by norm_num⟩ | ⟨_ + 1, _⟩, ⟨_ + 2, _⟩ => 1
lemma ex46B_def : ex46B = fun
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨3 / 10, by norm_num, by norm_num⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨7 / 10, by norm_num, by norm_num⟩ | ⟨0, _⟩, ⟨_ + 2, _⟩ => 1
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => ⟨1 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 1, _⟩, ⟨1, _⟩ => ⟨8 / 10, by norm_num, by norm_num⟩ | ⟨_ + 1, _⟩, ⟨_ + 2, _⟩ => 1 := rfl
@[simp, grind =] lemma ex46B_zero_zero : ex46B 0 0 = ⟨3 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46B_zero_one : ex46B 0 1 = ⟨7 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46B_zero_two : ex46B 0 2 = 1 := rfl
@[simp, grind =] lemma ex46B_one_zero : ex46B 1 0 = ⟨1 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46B_one_one : ex46B 1 1 = ⟨8 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46B_one_two : ex46B 1 2 = 1 := rfl

/-- Second-rule individual QIP output $B^*_2 = [0.1, 0.8, 0.8]$ at input $A^* = A_1$. -/
noncomputable def ex46Rule2Out : Fin 3 → I
  | ⟨0, _⟩ => ⟨1 / 10, by norm_num, by norm_num⟩ | ⟨1, _⟩ => ⟨8 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 2, _⟩ => ⟨8 / 10, by norm_num, by norm_num⟩
lemma ex46Rule2Out_def : ex46Rule2Out = fun
  | ⟨0, _⟩ => ⟨1 / 10, by norm_num, by norm_num⟩ | ⟨1, _⟩ => ⟨8 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 2, _⟩ => ⟨8 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46Rule2Out_zero :
    ex46Rule2Out 0 = ⟨1 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46Rule2Out_one :
    ex46Rule2Out 1 = ⟨8 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46Rule2Out_two :
    ex46Rule2Out 2 = ⟨8 / 10, by norm_num, by norm_num⟩ := rfl

/-- Aggregated FITA multi-rule QIP output $B^* = [0.3, 0.8, 1]$ at input $A^* = A_1$. -/
noncomputable def ex46FitaOut : Fin 3 → I
  | ⟨0, _⟩ => ⟨3 / 10, by norm_num, by norm_num⟩ | ⟨1, _⟩ => ⟨8 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 2, _⟩ => 1
lemma ex46FitaOut_def : ex46FitaOut = fun
  | ⟨0, _⟩ => ⟨3 / 10, by norm_num, by norm_num⟩ | ⟨1, _⟩ => ⟨8 / 10, by norm_num, by norm_num⟩
  | ⟨_ + 2, _⟩ => 1 := rfl
@[simp, grind =] lemma ex46FitaOut_zero : ex46FitaOut 0 = ⟨3 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46FitaOut_one : ex46FitaOut 1 = ⟨8 / 10, by norm_num, by norm_num⟩ := rfl
@[simp, grind =] lemma ex46FitaOut_two : ex46FitaOut 2 = 1 := rfl

/-- The first rule antecedent `ex46A 0` ($[0.1, 0.6, 1]$) is a normal fuzzy set. -/
theorem isNormalFuzzySet_ex46A_zero : IsNormalFuzzySet (ex46A 0) :=
  isNormalFuzzySet_iff.mpr ⟨2, ex46A_zero_two⟩
/-- First-rule QIP FMP evaluation $B^*_1 = [0.3, 0.7, 1] = B_1$ at input $A^* = A_1$. -/
theorem qipFMP_ex46_rule1 :
    qipFMP (residualImplication _root_.TNorm.godel) (ex46A 0) (ex46B 0) (ex46A 0) = ex46B 0 :=
  (TNorm.IsResiduated.isSemiOverlap _root_.TNorm.isResiduated_godel).qipFMP_residualImplication_self
    isNeutral_one_godel isNormalFuzzySet_ex46A_zero (ex46B 0)
/-- Second-rule QIP FMP evaluation $B^*_2 = [0.1, 0.8, 0.8]$ at input $A^* = A_1$. -/
theorem qipFMP_ex46_rule2 :
    qipFMP (residualImplication _root_.TNorm.godel) (ex46A 1) (ex46B 1) (ex46A 0) =
      ex46Rule2Out := by
  classical
  have hSO := TNorm.IsResiduated.isSemiOverlap _root_.TNorm.isResiduated_godel
  have hform : ∀ v : Fin 3,
      qipFMP (residualImplication _root_.TNorm.godel) (ex46A 1) (ex46B 1) (ex46A 0) v =
        ⨆ u : Fin 3, min (ex46A 0 u) (min (godelImplication (ex46A 0 u) (ex46A 1 u))
          (godelImplication (ex46A 1 u) (ex46B 1 v))) := fun v ↦ by
    rw [hSO.qipFMP_residualImplication_eq isNeutral_one_godel]
    exact iSup_congr fun u ↦ by
      rw [residualImplication_godel_eq, _root_.TNorm.godel_apply, _root_.TNorm.godel_apply]
  have hmin : ∀ a b : I, ((min a b : I) : ℝ) = min (a : ℝ) (b : ℝ) := fun _ _ ↦ rfl
  have hmax : ∀ a b : I, ((max a b : I) : ℝ) = max (a : ℝ) (b : ℝ) := fun _ _ ↦ rfl
  refine fin_three_ext ?_ ?_ ?_ <;> rw [hform, iSup_fin_three] <;> apply Subtype.ext <;>
    simp only [hmax, hmin, godelImplication_apply, ← Subtype.coe_le_coe,
      ex46A_zero_zero, ex46A_zero_one, ex46A_zero_two,
      ex46A_one_zero, ex46A_one_one, ex46A_one_two,
      ex46B_one_zero, ex46B_one_one, ex46B_one_two,
      ex46Rule2Out_zero, ex46Rule2Out_one, ex46Rule2Out_two, Set.Icc.coe_one] <;> norm_num
/-- Aggregated FITA QIP output $B^* = B^*_1 \vee B^*_2 = [0.3, 0.8, 1]$ at input $A^* = A_1$. -/
theorem fitaMultiRuleQIP_ex46_eq :
    fitaMultiRuleQIP _root_.TNorm.godel ex46A ex46B (ex46A 0) = ex46FitaOut := by
  have hmax : ∀ a b : I, ((max a b : I) : ℝ) = max (a : ℝ) (b : ℝ) := fun _ _ ↦ rfl
  refine fin_three_ext ?_ ?_ ?_ <;>
    rw [fitaMultiRuleQIP_apply, iSup_fin_two,
      congrFun qipFMP_ex46_rule1, congrFun qipFMP_ex46_rule2] <;>
    apply Subtype.ext <;>
    simp only [hmax, ex46B_zero_zero, ex46B_zero_one, ex46B_zero_two,
      ex46Rule2Out_zero, ex46Rule2Out_one, ex46Rule2Out_two,
      ex46FitaOut_zero, ex46FitaOut_one, ex46FitaOut_two, Set.Icc.coe_one] <;> norm_num
/-- Multi-rule FITA QIP fails reversibility even when the matched rule antecedent `ex46A 0` is
normal: `fitaMultiRuleQIP` at `ex46A 0` does not equal `ex46B 0`. -/
theorem fitaMultiRuleQIP_ex46_ne :
    fitaMultiRuleQIP _root_.TNorm.godel ex46A ex46B (ex46A 0) ≠ ex46B 0 := fun heq ↦ by
  have h1 := congrArg Subtype.val (congrFun (fitaMultiRuleQIP_ex46_eq.symm.trans heq) 1)
  simp only [ex46FitaOut_one, ex46B_zero_one] at h1; norm_num at h1

end MultiRuleFITA

/-! ### Section 4.2 — Bustince similarity measures and normalized Hamming similarity -/

section BustinceSimilarity

variable {U : Type*}

/-- Literal similarity-measure axioms with the four-chain monotonicity axiom written as
$A \le B \le C \le D \implies S(A, B) \le S(C, D)$. On any nonempty universe $U$, these literal
axioms are mutually inconsistent (`not_isLiteralDef47Similarity`). -/
def IsLiteralDef47Similarity (S : (U → I) → (U → I) → I) : Prop :=
  (∀ A B, S A B = S B A) ∧ (∀ A, S A (fuzzyCompl A) = 0 ↔ IsCrispFuzzySet A) ∧
  (∀ A B, S A B = 1 ↔ A = B) ∧ (∀ ⦃A B C D⦄, A ≤ B → B ≤ C → C ≤ D → S A B ≤ S C D) ∧
  (∀ A B, S A B = S (fuzzyCompl A) (fuzzyCompl B))
lemma isLiteralDef47Similarity_def (S : (U → I) → (U → I) → I) :
    IsLiteralDef47Similarity S =
      ((∀ A B, S A B = S B A) ∧ (∀ A, S A (fuzzyCompl A) = 0 ↔ IsCrispFuzzySet A) ∧
      (∀ A B, S A B = 1 ↔ A = B) ∧ (∀ ⦃A B C D⦄, A ≤ B → B ≤ C → C ≤ D → S A B ≤ S C D) ∧
      (∀ A B, S A B = S (fuzzyCompl A) (fuzzyCompl B))) := rfl
@[simp, grind =] lemma isLiteralDef47Similarity_iff {S : (U → I) → (U → I) → I} :
    IsLiteralDef47Similarity S ↔
      (∀ A B, S A B = S B A) ∧ (∀ A, S A (fuzzyCompl A) = 0 ↔ IsCrispFuzzySet A) ∧
      (∀ A B, S A B = 1 ↔ A = B) ∧ (∀ ⦃A B C D⦄, A ≤ B → B ≤ C → C ≤ D → S A B ≤ S C D) ∧
      (∀ A B, S A B = S (fuzzyCompl A) (fuzzyCompl B)) := Iff.rfl
/-- Impossibility of `IsLiteralDef47Similarity` on any nonempty universe $U$: instantiating
$A = B = C = \bot$ and $D = \top$ forces $1 = S(\bot, \bot) \le S(\bot, \top)$ and $\bot = \top$. -/
theorem not_isLiteralDef47Similarity [Nonempty U] (S : (U → I) → (U → I) → I) :
    ¬ IsLiteralDef47Similarity S := fun h ↦ by
  rcases ‹Nonempty U› with ⟨u₀⟩
  have h1 : S ⊥ ⊥ = 1 := (h.2.2.1 ⊥ ⊥).mpr rfl
  have hle : S ⊥ ⊥ ≤ S ⊥ ⊤ :=
    h.2.2.2.1 (le_rfl : (⊥ : U → I) ≤ ⊥) (le_rfl : (⊥ : U → I) ≤ ⊥) (bot_le : (⊥ : U → I) ≤ ⊤)
  exact zero_ne_one (congrFun ((h.2.2.1 ⊥ ⊤).mp (le_antisymm (le_one _) (h1 ▸ hle))) u₀)

/-- Bustince et al. (2008) fuzzy similarity axioms on $(U \to [0, 1])$: symmetry, crisp-only
complement vanishing $S(A, A^c) = 0 \iff \mathrm{IsCrispFuzzySet}\;A$, identity of indiscernibles
$S(A, B) = 1 \iff A = B$, subinterval monotonicity $A \le B \le C \le D \implies S(A, D) \le
S(B, C)$, and complement invariance $S(A, B) = S(A^c, B^c)$. -/
def IsBustinceSimilarity (S : (U → I) → (U → I) → I) : Prop :=
  (∀ A B, S A B = S B A) ∧ (∀ A, S A (fuzzyCompl A) = 0 ↔ IsCrispFuzzySet A) ∧
  (∀ A B, S A B = 1 ↔ A = B) ∧ (∀ ⦃A B C D⦄, A ≤ B → B ≤ C → C ≤ D → S A D ≤ S B C) ∧
  (∀ A B, S A B = S (fuzzyCompl A) (fuzzyCompl B))
lemma isBustinceSimilarity_def (S : (U → I) → (U → I) → I) :
    IsBustinceSimilarity S =
      ((∀ A B, S A B = S B A) ∧ (∀ A, S A (fuzzyCompl A) = 0 ↔ IsCrispFuzzySet A) ∧
      (∀ A B, S A B = 1 ↔ A = B) ∧ (∀ ⦃A B C D⦄, A ≤ B → B ≤ C → C ≤ D → S A D ≤ S B C) ∧
      (∀ A B, S A B = S (fuzzyCompl A) (fuzzyCompl B))) := rfl
@[simp, grind =] lemma isBustinceSimilarity_iff {S : (U → I) → (U → I) → I} :
    IsBustinceSimilarity S ↔
      (∀ A B, S A B = S B A) ∧ (∀ A, S A (fuzzyCompl A) = 0 ↔ IsCrispFuzzySet A) ∧
      (∀ A B, S A B = 1 ↔ A = B) ∧ (∀ ⦃A B C D⦄, A ≤ B → B ≤ C → C ≤ D → S A D ≤ S B C) ∧
      (∀ A B, S A B = S (fuzzyCompl A) (fuzzyCompl B)) := Iff.rfl
/-- Symmetry $S(A, B) = S(B, A)$ of a Bustince similarity measure. -/
theorem IsBustinceSimilarity.symm {S : (U → I) → (U → I) → I} (hS : IsBustinceSimilarity S)
    (A B : U → I) : S A B = S B A := hS.1 A B
/-- Complement vanishing equivalence $S(A, A^c) = 0 \iff \mathrm{IsCrispFuzzySet}\;A$. -/
theorem IsBustinceSimilarity.map_fuzzyCompl_eq_zero_iff {S : (U → I) → (U → I) → I}
    (hS : IsBustinceSimilarity S) {A : U → I} :
    S A (fuzzyCompl A) = 0 ↔ IsCrispFuzzySet A := hS.2.1 A
/-- Identity of indiscernibles $S(A, B) = 1 \iff A = B$ of a Bustince similarity measure. -/
theorem IsBustinceSimilarity.eq_one_iff {S : (U → I) → (U → I) → I}
    (hS : IsBustinceSimilarity S) {A B : U → I} : S A B = 1 ↔ A = B := hS.2.2.1 A B
/-- Reflexivity $S(A, A) = 1$ of a Bustince similarity measure. -/
theorem IsBustinceSimilarity.refl {S : (U → I) → (U → I) → I}
    (hS : IsBustinceSimilarity S) (A : U → I) : S A A = 1 := hS.eq_one_iff.mpr rfl
/-- Subinterval monotonicity $A \le B \le C \le D \implies S(A, D) \le S(B, C)$ of a Bustince
similarity measure. -/
theorem IsBustinceSimilarity.subinterval_mono {S : (U → I) → (U → I) → I}
    (hS : IsBustinceSimilarity S) {A B C D : U → I}
    (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D) : S A D ≤ S B C := hS.2.2.2.1 hAB hBC hCD
/-- Complement invariance $S(A, B) = S(A^c, B^c)$ of a Bustince similarity measure. -/
theorem IsBustinceSimilarity.map_fuzzyCompl_fuzzyCompl {S : (U → I) → (U → I) → I}
    (hS : IsBustinceSimilarity S) (A B : U → I) :
    S A B = S (fuzzyCompl A) (fuzzyCompl B) := hS.2.2.2.2 A B
/-- Any universe admitting a Bustince similarity measure is nonempty, since on an empty universe
$\bot$ is crisp yet equals its own complement. -/
theorem IsBustinceSimilarity.nonempty {S : (U → I) → (U → I) → I}
    (hS : IsBustinceSimilarity S) : Nonempty U := by
  by_contra hemp; rw [not_nonempty_iff] at hemp
  have h0 : S ⊥ (fuzzyCompl ⊥) = 0 := hS.map_fuzzyCompl_eq_zero_iff.mpr isCrispFuzzySet_bot
  have h1 : S ⊥ (fuzzyCompl ⊥) = 1 := hS.eq_one_iff.mpr (funext fun u ↦ hemp.elim u)
  exact zero_ne_one (h0.symm.trans h1)
/-- Every Bustince similarity measure satisfies the Turksen–Zhong `IsMatchingFunction` axioms. -/
theorem IsBustinceSimilarity.isMatchingFunction {S : (U → I) → (U → I) → I}
    (hS : IsBustinceSimilarity S) : IsMatchingFunction S :=
  isMatchingFunction_iff.mpr ⟨fun _ hD ↦ hS.map_fuzzyCompl_eq_zero_iff.mpr hD,
    hS.symm, hS.refl, fun _ _ _ h₁ h₂ ↦ hS.subinterval_mono le_rfl h₁ h₂⟩

/-- Normalized Hamming fuzzy similarity measure on a finite universe $U$:
$S(A, B) = \frac{1}{|U|} \sum_{u \in U} (1 - |A(u) - B(u)|)$ when $|U| > 0$, and $1$ when $U$ is
empty. -/
noncomputable def hammingFuzzySimilarity [Fintype U] (A B : U → I) : I :=
  ⟨if Fintype.card U = 0 then 1
    else (∑ u : U, (1 - |(A u : ℝ) - B u|)) / Fintype.card U, by
    split_ifs
    · exact unitInterval.one_mem
    · exact unitInterval.div_mem
        (Finset.sum_nonneg fun u _ ↦ one_sub_abs_sub_nonneg (A u) (B u)) (Nat.cast_nonneg _)
        ((Finset.sum_le_sum fun u _ ↦ one_sub_abs_sub_le_one (A u) (B u)).trans_eq (by simp))⟩
lemma hammingFuzzySimilarity_def [Fintype U] :
    hammingFuzzySimilarity (U := U) = fun A B ↦
      ⟨if Fintype.card U = 0 then 1 else (∑ u : U, (1 - |(A u : ℝ) - B u|)) / Fintype.card U,
        (hammingFuzzySimilarity A B).2⟩ := rfl
@[simp, grind =] lemma coe_hammingFuzzySimilarity [Fintype U] (A B : U → I) :
    (hammingFuzzySimilarity A B : ℝ) = if Fintype.card U = 0 then 1
      else (∑ u : U, (1 - |(A u : ℝ) - B u|)) / Fintype.card U := rfl
/-- On any nonempty finite universe $U$, `hammingFuzzySimilarity` evaluates in $\mathbb{R}$ to
$\frac{1}{|U|} \sum_{u \in U} (1 - |A(u) - B(u)|)$. -/
@[grind =] theorem coe_hammingFuzzySimilarity_of_nonempty [Fintype U] [Nonempty U]
    (A B : U → I) :
    (hammingFuzzySimilarity A B : ℝ) = (∑ u : U, (1 - |(A u : ℝ) - B u|)) / Fintype.card U := by
  rw [coe_hammingFuzzySimilarity, ite_eq_right Fintype.card_ne_zero]
/-- On every nonempty finite universe $U$, `hammingFuzzySimilarity` is a Bustince similarity
measure. -/
theorem isBustinceSimilarity_hammingFuzzySimilarity [Fintype U] [Nonempty U] :
    IsBustinceSimilarity (hammingFuzzySimilarity (U := U)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card U : ℝ) ≠ 0 := hcard_pos.ne'
  refine ⟨fun A B ↦ Subtype.ext ?_, fun A ↦ ?_, fun A B ↦ ?_,
    fun A B C D hAB hBC hCD ↦ Subtype.coe_le_coe.mp ?_, fun A B ↦ Subtype.ext ?_⟩
  · rw [coe_hammingFuzzySimilarity_of_nonempty, coe_hammingFuzzySimilarity_of_nonempty]
    exact congrArg (· / (Fintype.card U : ℝ))
      (Finset.sum_congr rfl fun _ _ ↦ by rw [abs_sub_comm])
  · rw [← Subtype.coe_inj, coe_hammingFuzzySimilarity_of_nonempty, Set.Icc.coe_zero,
      div_eq_zero_iff, or_iff_left hcard_ne,
      Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ one_sub_abs_sub_nonneg (A u) (fuzzyCompl A u),
      isCrispFuzzySet_iff]
    refine ⟨fun h u ↦ ?_, fun h u _ ↦ ?_⟩
    · have hu := h u (Finset.mem_univ u)
      rw [fuzzyCompl_apply, coe_symm_eq] at hu
      have habs : |2 * (A u : ℝ) - 1| = 1 := by
        have hrew : (A u : ℝ) - (1 - (A u : ℝ)) = 2 * (A u : ℝ) - 1 := by ring
        linarith [hrew ▸ hu]
      rcases le_total (2 * (A u : ℝ) - 1) 0 with hle | hge
      · rw [abs_of_nonpos hle] at habs
        exact Or.inl (Subtype.ext (by rw [Set.Icc.coe_zero]; linarith))
      · rw [abs_of_nonneg hge] at habs
        exact Or.inr (Subtype.ext (by rw [Set.Icc.coe_one]; linarith))
    · rcases h u with hu | hu <;> simp [hu]
  · rw [← Subtype.coe_inj, coe_hammingFuzzySimilarity_of_nonempty, Set.Icc.coe_one,
      div_eq_one_iff_eq hcard_ne]
    have hcard_sum : (Fintype.card U : ℝ) = ∑ _u : U, (1 : ℝ) := by simp
    refine ⟨fun h ↦ funext fun u ↦ Subtype.ext ?_, fun h ↦ by subst h; simp⟩
    have hdiff : ∑ v : U, |(A v : ℝ) - B v| = 0 := by
      have hsub : (∑ v : U, (1 : ℝ)) - ∑ v : U, |(A v : ℝ) - B v| =
          ∑ v : U, (1 - |(A v : ℝ) - B v|) := (Finset.sum_sub_distrib _ _).symm
      linarith [hcard_sum]
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hdiff u (Finset.mem_univ u)))
  · rw [coe_hammingFuzzySimilarity_of_nonempty, coe_hammingFuzzySimilarity_of_nonempty]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ ↦ ?_) hcard_pos.le
    have h1 : (A u : ℝ) ≤ B u := hAB u
    have h2 : (B u : ℝ) ≤ C u := hBC u
    have h3 : (C u : ℝ) ≤ D u := hCD u
    rw [abs_of_nonpos (by linarith : (A u : ℝ) - D u ≤ 0),
      abs_of_nonpos (by linarith : (B u : ℝ) - C u ≤ 0)]; linarith
  · rw [coe_hammingFuzzySimilarity_of_nonempty, coe_hammingFuzzySimilarity_of_nonempty]
    refine congrArg (· / (Fintype.card U : ℝ)) (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [fuzzyCompl_apply, fuzzyCompl_apply, coe_symm_eq, coe_symm_eq]
    have hneg : (1 - (A u : ℝ)) - (1 - (B u : ℝ)) = -((A u : ℝ) - B u) := by ring
    rw [hneg, abs_neg]

end BustinceSimilarity

/-! ### Section 4.2 — Similarity-weighted multi-rule QIP reasoning (Algorithm 1 & Theorem 4.9) -/

section SimilarityWeightedAlgorithm

section RuleOutputs

variable {ι κ : Type*} {U : κ → Type*} {V : Type*}

/-- Per-rule, per-attribute single-rule QIP FMP component $B^*_{ij}$ in similarity-weighted
multi-rule reasoning: $B^*_{ij} = \mathrm{qipFMP}(I_{SO}, A_{ij}, B_i, A^*_j)$. -/
noncomputable def alg1ComponentOutput (SO : I → I → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (B : ι → V → I)
    (A_star : ∀ j : κ, U j → I) (i : ι) (j : κ) : V → I :=
  qipFMP (residualImplication SO) (A i j) (B i) (A_star j)
lemma alg1ComponentOutput_def (SO : I → I → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (B : ι → V → I)
    (A_star : ∀ j : κ, U j → I) (i : ι) (j : κ) :
    alg1ComponentOutput SO A B A_star i j =
      qipFMP (residualImplication SO) (A i j) (B i) (A_star j) := rfl
@[simp, grind =] lemma alg1ComponentOutput_apply (SO : I → I → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (B : ι → V → I)
    (A_star : ∀ j : κ, U j → I) (i : ι) (j : κ) (v : V) :
    alg1ComponentOutput SO A B A_star i j v =
      qipFMP (residualImplication SO) (A i j) (B i) (A_star j) v := rfl
/-- Explicit supremum formula for `alg1ComponentOutput` when `SO` is a semi-overlap function with
neutral element $1$. -/
theorem IsSemiOverlap.alg1ComponentOutput_eq {SO : I → I → I}
    (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1)
    (A : ∀ (_ : ι) (j : κ), U j → I) (B : ι → V → I)
    (A_star : ∀ j : κ, U j → I) (i : ι) (j : κ) (v : V) :
    alg1ComponentOutput SO A B A_star i j v =
      ⨆ u : U j, SO (A_star j u) (SO (residualImplication SO (A_star j u) (A i j u))
        (residualImplication SO (A i j u) (B i v))) :=
  hSO.qipFMP_residualImplication_eq h1 (A i j) (B i) (A_star j) v

/-- Rule-level union $B^*_i = \bigsqcup_{j \in \kappa} B^*_{ij}$ aggregating attribute QIP outputs
for rule $i$. -/
noncomputable def alg1RuleOutput (SO : I → I → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (B : ι → V → I)
    (A_star : ∀ j : κ, U j → I) (i : ι) : V → I :=
  ⨆ j : κ, alg1ComponentOutput SO A B A_star i j
lemma alg1RuleOutput_def (SO : I → I → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (B : ι → V → I)
    (A_star : ∀ j : κ, U j → I) (i : ι) :
    alg1RuleOutput SO A B A_star i = ⨆ j : κ, alg1ComponentOutput SO A B A_star i j := rfl
@[simp, grind =] lemma alg1RuleOutput_apply (SO : I → I → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (B : ι → V → I)
    (A_star : ∀ j : κ, U j → I) (i : ι) (v : V) :
    alg1RuleOutput SO A B A_star i v =
      ⨆ j : κ, qipFMP (residualImplication SO) (A i j) (B i) (A_star j) v := by
  rw [alg1RuleOutput_def, iSup_apply]; rfl

end RuleOutputs

section WeightsAndAggregation

variable {ι κ : Type*} [Fintype κ] {U : κ → Type*}

/-- Average attribute similarity $S_i = \frac{1}{|\kappa|} \sum_{j \in \kappa} S_j(A_{ij}, A^*_j)$
for rule $i$ (returning $1$ if $\kappa$ is empty). -/
noncomputable def alg1AvgSimilarity (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (A_star : ∀ j : κ, U j → I) (i : ι) : I :=
  ⟨if Fintype.card κ = 0 then 1
    else (∑ j : κ, (Sim j (A i j) (A_star j) : ℝ)) / Fintype.card κ, by
    split_ifs
    · exact unitInterval.one_mem
    · exact unitInterval.div_mem (Finset.sum_nonneg fun _ _ ↦ nonneg _) (Nat.cast_nonneg _)
        ((Finset.sum_le_sum fun _ _ ↦ le_one _).trans_eq (by simp))⟩
lemma alg1AvgSimilarity_def (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (A_star : ∀ j : κ, U j → I) :
    alg1AvgSimilarity Sim A A_star = fun i ↦
      ⟨if Fintype.card κ = 0 then 1
        else (∑ j : κ, (Sim j (A i j) (A_star j) : ℝ)) / Fintype.card κ,
        (alg1AvgSimilarity Sim A A_star i).2⟩ := rfl
@[simp, grind =] lemma coe_alg1AvgSimilarity (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (A_star : ∀ j : κ, U j → I) (i : ι) :
    (alg1AvgSimilarity Sim A A_star i : ℝ) = if Fintype.card κ = 0 then 1
      else (∑ j : κ, (Sim j (A i j) (A_star j) : ℝ)) / Fintype.card κ := rfl
/-- On a nonempty finite attribute index type $\kappa$, `alg1AvgSimilarity` evaluates in
$\mathbb{R}$ to $\frac{1}{|\kappa|} \sum_{j \in \kappa} S_j(A_{ij}, A^*_j)$. -/
@[grind =] theorem coe_alg1AvgSimilarity_of_nonempty [Nonempty κ]
    (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (A_star : ∀ j : κ, U j → I) (i : ι) :
    (alg1AvgSimilarity Sim A A_star i : ℝ) =
      (∑ j : κ, (Sim j (A i j) (A_star j) : ℝ)) / Fintype.card κ := by
  rw [coe_alg1AvgSimilarity, ite_eq_right Fintype.card_ne_zero]
/-- Under Bustince similarity measures on each attribute $j \in \kappa$ (`[Nonempty κ]`), the
average similarity $S_i$ equals $1$ iff rule $i$'s antecedent matches $A^*$ in every attribute. -/
theorem alg1AvgSimilarity_eq_one_iff [Nonempty κ]
    {Sim : ∀ j : κ, (U j → I) → (U j → I) → I} (hSim : ∀ j, IsBustinceSimilarity (Sim j))
    (A : ∀ (_ : ι) (j : κ), U j → I) (A_star : ∀ j : κ, U j → I) (i : ι) :
    alg1AvgSimilarity Sim A A_star i = 1 ↔ ∀ j : κ, A i j = A_star j := by
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hcard_sum : (Fintype.card κ : ℝ) = ∑ _j : κ, (1 : ℝ) := by simp
  rw [← Subtype.coe_inj, coe_alg1AvgSimilarity_of_nonempty, Set.Icc.coe_one,
    div_eq_one_iff_eq hcard_ne]
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have hdiff : ∑ k : κ, (1 - (Sim k (A i k) (A_star k) : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← hcard_sum, h, sub_self]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (le_one (Sim k (A i k) (A_star k)))).mp hdiff j (Finset.mem_univ j)
    exact (hSim j).eq_one_iff.mp (Subtype.ext (by rw [Set.Icc.coe_one]; linarith))
  · exact (Finset.sum_congr rfl fun k _ ↦ by rw [h k, (hSim k).refl, Set.Icc.coe_one]).trans
      hcard_sum.symm

/-- Maximum average similarity $S = \bigsqcup_{i \in \iota} S_i$ across all rules. -/
noncomputable def alg1MaxSimilarity (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (A_star : ∀ j : κ, U j → I) : I :=
  ⨆ i : ι, alg1AvgSimilarity Sim A A_star i
lemma alg1MaxSimilarity_def (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (A_star : ∀ j : κ, U j → I) :
    alg1MaxSimilarity Sim A A_star = ⨆ i : ι, alg1AvgSimilarity Sim A A_star i := rfl
/-- On a nonempty finite rule set $\iota$, `alg1MaxSimilarity` coincides with the finite maximum
`Finset.univ.sup'` over all rules. -/
theorem alg1MaxSimilarity_eq_sup' [Fintype ι] [Nonempty ι]
    (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (A_star : ∀ j : κ, U j → I) :
    alg1MaxSimilarity Sim A A_star =
      Finset.univ.sup' Finset.univ_nonempty (alg1AvgSimilarity Sim A A_star) :=
  le_antisymm
    (iSup_le fun i ↦ Finset.le_sup' (alg1AvgSimilarity Sim A A_star) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ le_iSup (alg1AvgSimilarity Sim A A_star) i)

/-- Similarity-based rule weight $w_i$ in multi-rule reasoning: equals $(1 + S)/2$ when $S_i = S$,
and $(1 - S)/2$ when $S_i \ne S$, where $S = \bigsqcup_{k \in \iota} S_k$. -/
noncomputable def alg1Weight (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (A_star : ∀ j : κ, U j → I) (i : ι) : I :=
  ⟨by classical exact
    if alg1AvgSimilarity Sim A A_star i = alg1MaxSimilarity Sim A A_star then
      (1 + (alg1MaxSimilarity Sim A A_star : ℝ)) / 2
    else (1 - (alg1MaxSimilarity Sim A A_star : ℝ)) / 2, by
    classical split_ifs <;> refine ⟨?_, ?_⟩ <;>
      linarith [nonneg (alg1MaxSimilarity Sim A A_star), le_one (alg1MaxSimilarity Sim A A_star)]⟩
lemma alg1Weight_def (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (A_star : ∀ j : κ, U j → I) :
    alg1Weight Sim A A_star = fun i ↦
      ⟨by classical exact
        if alg1AvgSimilarity Sim A A_star i = alg1MaxSimilarity Sim A A_star then
          (1 + (alg1MaxSimilarity Sim A A_star : ℝ)) / 2
        else (1 - (alg1MaxSimilarity Sim A A_star : ℝ)) / 2,
        (alg1Weight Sim A A_star i).2⟩ := rfl
@[simp, grind =] lemma coe_alg1Weight (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (A_star : ∀ j : κ, U j → I) (i : ι)
    [Decidable (alg1AvgSimilarity Sim A A_star i = alg1MaxSimilarity Sim A A_star)] :
    (alg1Weight Sim A A_star i : ℝ) =
      if alg1AvgSimilarity Sim A A_star i = alg1MaxSimilarity Sim A A_star then
        (1 + (alg1MaxSimilarity Sim A A_star : ℝ)) / 2
      else (1 - (alg1MaxSimilarity Sim A A_star : ℝ)) / 2 := by
  dsimp only [alg1Weight]; split_ifs <;> rfl
/-- When rule $i$ attains the maximum similarity $S$, its weight evaluates to $(1 + S) / 2$. -/
theorem alg1Weight_of_eq {Sim : ∀ j : κ, (U j → I) → (U j → I) → I}
    {A : ∀ (_ : ι) (j : κ), U j → I} {A_star : ∀ j : κ, U j → I} {i : ι}
    (h : alg1AvgSimilarity Sim A A_star i = alg1MaxSimilarity Sim A A_star) :
    (alg1Weight Sim A A_star i : ℝ) = (1 + (alg1MaxSimilarity Sim A A_star : ℝ)) / 2 := by
  classical rw [coe_alg1Weight, ite_eq_left h]
/-- When rule $i$ does not attain the maximum similarity $S$, its weight evaluates to
$(1 - S) / 2$. -/
theorem alg1Weight_of_ne {Sim : ∀ j : κ, (U j → I) → (U j → I) → I}
    {A : ∀ (_ : ι) (j : κ), U j → I} {A_star : ∀ j : κ, U j → I} {i : ι}
    (h : alg1AvgSimilarity Sim A A_star i ≠ alg1MaxSimilarity Sim A A_star) :
    (alg1Weight Sim A A_star i : ℝ) = (1 - (alg1MaxSimilarity Sim A A_star : ℝ)) / 2 := by
  classical rw [coe_alg1Weight, ite_eq_right h]

/-- Final aggregated reasoning output $B^*(v) = \bigsqcup_{i \in \iota} w_i B^*_i(v)$ of
similarity-weighted multi-rule QIP reasoning. -/
noncomputable def alg1Output {V : Type*} (SO : I → I → I)
    (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (B : ι → V → I)
    (A_star : ∀ j : κ, U j → I) (v : V) : I :=
  ⨆ i : ι, alg1Weight Sim A A_star i * alg1RuleOutput SO A B A_star i v
lemma alg1Output_def {V : Type*} (SO : I → I → I)
    (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (B : ι → V → I) (A_star : ∀ j : κ, U j → I) :
    alg1Output SO Sim A B A_star =
      fun v ↦ ⨆ i : ι, alg1Weight Sim A A_star i * alg1RuleOutput SO A B A_star i v := rfl
@[simp, grind =] lemma alg1Output_apply {V : Type*} (SO : I → I → I)
    (Sim : ∀ j : κ, (U j → I) → (U j → I) → I)
    (A : ∀ (_ : ι) (j : κ), U j → I) (B : ι → V → I)
    (A_star : ∀ j : κ, U j → I) (v : V) :
    alg1Output SO Sim A B A_star v =
      ⨆ i : ι, alg1Weight Sim A A_star i * alg1RuleOutput SO A B A_star i v := rfl

private lemma alg1MaxSimilarity_at_rule_eq_one [Nonempty κ]
    {Sim : ∀ j : κ, (U j → I) → (U j → I) → I} (hSim : ∀ j, IsBustinceSimilarity (Sim j))
    (A : ∀ (_ : ι) (j : κ), U j → I) (i₀ : ι) : alg1MaxSimilarity Sim A (A i₀) = 1 := by
  have hi₀ : alg1AvgSimilarity Sim A (A i₀) i₀ = 1 :=
    (alg1AvgSimilarity_eq_one_iff hSim A (A i₀) i₀).mpr fun _ ↦ rfl
  exact le_antisymm (le_one _) (hi₀ ▸ le_iSup (alg1AvgSimilarity Sim A (A i₀)) i₀)
private lemma alg1Weight_at_rule_of_eq [Nonempty κ]
    {Sim : ∀ j : κ, (U j → I) → (U j → I) → I} (hSim : ∀ j, IsBustinceSimilarity (Sim j))
    (A : ∀ (_ : ι) (j : κ), U j → I) {i i₀ : ι} (heq : ∀ j, A i j = A i₀ j) :
    alg1Weight Sim A (A i₀) i = 1 := by
  have hmax := alg1MaxSimilarity_at_rule_eq_one hSim A i₀
  have havg : alg1AvgSimilarity Sim A (A i₀) i = 1 :=
    (alg1AvgSimilarity_eq_one_iff hSim A (A i₀) i).mpr heq
  apply Subtype.ext; rw [alg1Weight_of_eq (havg.trans hmax.symm), hmax, Set.Icc.coe_one]; norm_num
private lemma alg1Weight_at_rule_of_ne [Nonempty κ]
    {Sim : ∀ j : κ, (U j → I) → (U j → I) → I} (hSim : ∀ j, IsBustinceSimilarity (Sim j))
    (A : ∀ (_ : ι) (j : κ), U j → I) {i i₀ : ι} (hne : ¬ ∀ j, A i j = A i₀ j) :
    alg1Weight Sim A (A i₀) i = 0 := by
  have hmax := alg1MaxSimilarity_at_rule_eq_one hSim A i₀
  have havg_ne : alg1AvgSimilarity Sim A (A i₀) i ≠ alg1MaxSimilarity Sim A (A i₀) := by
    rw [hmax]; exact mt (alg1AvgSimilarity_eq_one_iff hSim A (A i₀) i).mp hne
  apply Subtype.ext; rw [alg1Weight_of_ne havg_ne, hmax, Set.Icc.coe_one, Set.Icc.coe_zero]
  norm_num

/-- Unconditional closed form of `alg1Output` at rule antecedent $A^* = A_{i_0}$: when `SO` is a
semi-overlap function with neutral element $1$, each `Sim j` is a Bustince similarity measure, and
every rule antecedent $A_{ij}$ is normal, `alg1Output` at $A_{i_0}$ equals the pointwise supremum
of $B_i$ over all rules $i$ whose antecedent tuple equals $A_{i_0}$. -/
theorem IsSemiOverlap.alg1Output_at_rule_eq_iSup [Nonempty κ] {V : Type*} {SO : I → I → I}
    {Sim : ∀ j : κ, (U j → I) → (U j → I) → I} (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1)
    (hSim : ∀ j, IsBustinceSimilarity (Sim j)) {A : ∀ (_ : ι) (j : κ), U j → I}
    (hnorm : ∀ i j, IsNormalFuzzySet (A i j)) (B : ι → V → I) (i₀ : ι) (v : V) :
    alg1Output SO Sim A B (A i₀) v = ⨆ (i : {i : ι // ∀ j, A i j = A i₀ j}), B i.1 v := by
  have hterm_eq : ∀ (i : ι) (hi : ∀ j, A i j = A i₀ j),
      alg1Weight Sim A (A i₀) i * alg1RuleOutput SO A B (A i₀) i v = B i v := fun i hi ↦ by
    rw [alg1Weight_at_rule_of_eq hSim A hi, one_mul, alg1RuleOutput_apply]
    have hcomp : ∀ j : κ, qipFMP (residualImplication SO) (A i j) (B i) (A i₀ j) v = B i v :=
      fun j ↦ by rw [← hi j, hSO.qipFMP_residualImplication_self h1 (hnorm i j) (B i)]
    simp only [hcomp, iSup_const]
  rw [alg1Output_apply]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun ⟨i, hi⟩ ↦ ?_)
  · by_cases hi : ∀ j, A i j = A i₀ j
    · rw [hterm_eq i hi]; exact le_iSup (fun k : {k : ι // ∀ j, A k j = A i₀ j} ↦ B k.1 v) ⟨i, hi⟩
    · rw [alg1Weight_at_rule_of_ne hSim A hi, zero_mul]; exact nonneg _
  · rw [← hterm_eq i hi]
    exact le_iSup (fun k ↦ alg1Weight Sim A (A i₀) k * alg1RuleOutput SO A B (A i₀) k v) i
/-- Exact necessary and sufficient condition for `alg1Output` to recover $B_{i_0}$ at input
$A^* = A_{i_0}$: equality holds iff every rule $i$ sharing rule $i_0$'s antecedent tuple satisfies
$B_i \le B_{i_0}$. -/
theorem IsSemiOverlap.alg1Output_at_rule_eq_iff [Nonempty κ] {V : Type*} {SO : I → I → I}
    {Sim : ∀ j : κ, (U j → I) → (U j → I) → I} (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1)
    (hSim : ∀ j, IsBustinceSimilarity (Sim j)) {A : ∀ (_ : ι) (j : κ), U j → I}
    (hnorm : ∀ i j, IsNormalFuzzySet (A i j)) (B : ι → V → I) (i₀ : ι) :
    alg1Output SO Sim A B (A i₀) = B i₀ ↔ ∀ i : ι, (∀ j, A i j = A i₀ j) → B i ≤ B i₀ := by
  have hfun : alg1Output SO Sim A B (A i₀) =
      fun v ↦ ⨆ (i : {i : ι // ∀ j, A i j = A i₀ j}), B i.1 v :=
    funext (hSO.alg1Output_at_rule_eq_iSup h1 hSim hnorm B i₀)
  rw [hfun]
  refine ⟨fun heq i hi v ↦ (le_iSup (fun k : {k : ι // ∀ j, A k j = A i₀ j} ↦ B k.1 v)
      ⟨i, hi⟩).trans_eq (congrFun heq v),
    fun hle ↦ funext fun v ↦ le_antisymm (iSup_le fun ⟨i, hi⟩ ↦ hle i hi v)
      (le_iSup (fun k : {k : ι // ∀ j, A k j = A i₀ j} ↦ B k.1 v) ⟨i₀, fun _ ↦ rfl⟩)⟩

private lemma alg1Output_at_rule_eq_of_isNormal_at [Nonempty κ] {V : Type*} {SO : I → I → I}
    {Sim : ∀ j : κ, (U j → I) → (U j → I) → I} (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1)
    (hSim : ∀ j, IsBustinceSimilarity (Sim j)) {A : ∀ (_ : ι) (j : κ), U j → I}
    (B : ι → V → I) {i₀ : ι} (hnorm₀ : ∀ j, IsNormalFuzzySet (A i₀ j))
    (hdist : ∀ i, i ≠ i₀ → ∃ j, A i j ≠ A i₀ j) : alg1Output SO Sim A B (A i₀) = B i₀ := by
  funext v; rw [alg1Output_apply]
  have hi₀_eq : alg1Weight Sim A (A i₀) i₀ * alg1RuleOutput SO A B (A i₀) i₀ v = B i₀ v := by
    rw [alg1Weight_at_rule_of_eq hSim A (fun _ ↦ rfl), one_mul, alg1RuleOutput_apply]
    have hcomp : ∀ j : κ, qipFMP (residualImplication SO) (A i₀ j) (B i₀) (A i₀ j) v = B i₀ v :=
      fun j ↦ by rw [hSO.qipFMP_residualImplication_self h1 (hnorm₀ j) (B i₀)]
    simp only [hcomp, iSup_const]
  refine le_antisymm (iSup_le fun i ↦ ?_)
    (hi₀_eq ▸ le_iSup (fun k ↦ alg1Weight Sim A (A i₀) k * alg1RuleOutput SO A B (A i₀) k v) i₀)
  by_cases hi : i = i₀
  · subst hi; exact hi₀_eq.le
  · have hne : ¬ ∀ j, A i j = A i₀ j := fun hall ↦ let ⟨j, hj⟩ := hdist i hi; hj (hall j)
    rw [alg1Weight_at_rule_of_ne hSim A hne, zero_mul]; exact nonneg _
/-- Multi-rule reversibility of `alg1Output` under distinct antecedents: when all rule antecedents
are normal and no other rule $i \ne i_0$ shares rule $i_0$'s antecedent tuple, `alg1Output` at
input $A^* = A_{i_0}$ recovers $B_{i_0}$. -/
theorem IsSemiOverlap.alg1Output_at_rule_eq_of_distinct_antecedents [Nonempty κ]
    {V : Type*} {SO : I → I → I} {Sim : ∀ j : κ, (U j → I) → (U j → I) → I}
    (hSO : IsSemiOverlap SO) (h1 : IsNeutral SO 1) (hSim : ∀ j, IsBustinceSimilarity (Sim j))
    {A : ∀ (_ : ι) (j : κ), U j → I} (hnorm : ∀ i j, IsNormalFuzzySet (A i j))
    (B : ι → V → I) {i₀ : ι} (hdist : ∀ i, i ≠ i₀ → ∃ j, A i j ≠ A i₀ j) :
    alg1Output SO Sim A B (A i₀) = B i₀ :=
  (hSO.alg1Output_at_rule_eq_iff h1 hSim hnorm B i₀).mpr fun i hi ↦ by
    by_cases heq : i = i₀
    · subst heq; exact le_rfl
    · rcases hdist i heq with ⟨j, hj⟩; exact False.elim (hj (hi j))

end WeightsAndAggregation

/-- Concrete two-rule counterexample on nonempty finite universes satisfying every standing
hypothesis of multi-rule QIP reasoning (`IsSemiOverlap SO`, `IsNeutral SO 1`,
`IsBustinceSimilarity`, and normal antecedents $A_{ij}$ for all $i, j$), yet failing
`alg1Output SO Sim A B (A 0) = B 0` when two rules share identical antecedents with $B_1 \not\le
B_0$. -/
theorem exists_alg1Output_at_rule_ne :
    ∃ (SO : I → I → I) (Sim : ∀ _ : Fin 1, (Fin 2 → I) → (Fin 2 → I) → I)
      (A : ∀ (_ : Fin 2) (_ : Fin 1), Fin 2 → I) (B : Fin 2 → Fin 2 → I),
      IsSemiOverlap SO ∧ IsNeutral SO 1 ∧ (∀ j, IsBustinceSimilarity (Sim j)) ∧
      (∀ i j, IsNormalFuzzySet (A i j)) ∧ alg1Output SO Sim A B (A 0) ≠ B 0 := by
  let A : ∀ (_ : Fin 2) (_ : Fin 1), Fin 2 → I := fun _ _ ↦ crispFuzzySet {0}
  let B : Fin 2 → Fin 2 → I := fun i _ ↦
    if i = 0 then quarterUnitInterval else threeQuartersUnitInterval
  have hSO : IsSemiOverlap _root_.TNorm.godel :=
    TNorm.IsResiduated.isSemiOverlap _root_.TNorm.isResiduated_godel
  have hSim : ∀ _ : Fin 1, IsBustinceSimilarity (hammingFuzzySimilarity (U := Fin 2)) :=
    fun _ ↦ isBustinceSimilarity_hammingFuzzySimilarity
  have hnorm : ∀ (i : Fin 2) (j : Fin 1), IsNormalFuzzySet (A i j) := fun _ _ ↦
    isNormalFuzzySet_crispFuzzySet_iff.mpr (Set.singleton_nonempty 0)
  refine ⟨_root_.TNorm.godel, fun _ ↦ hammingFuzzySimilarity, A, B,
    hSO, isNeutral_one_godel, hSim, hnorm, fun heq ↦ ?_⟩
  have hle := ((hSO.alg1Output_at_rule_eq_iff isNeutral_one_godel hSim hnorm B 0).mp heq)
    1 (fun _ ↦ rfl) 0
  have hval : (threeQuartersUnitInterval : ℝ) ≤ quarterUnitInterval := by
    simpa [B] using Subtype.coe_le_coe.mpr hle
  rw [coe_threeQuartersUnitInterval, coe_quarterUnitInterval] at hval; norm_num at hval
/-- Resolution of the two-rule non-reversibility witness `(ex46A, ex46B)`: unlike
`fitaMultiRuleQIP_ex46_ne`, `alg1Output` with Gödel semi-overlap and `hammingFuzzySimilarity`
recovers `ex46B 0` exactly at input $A^* = A_1$. -/
theorem alg1Output_ex46_eq :
    alg1Output _root_.TNorm.godel (fun _ : Fin 1 ↦ hammingFuzzySimilarity)
      (fun (i : Fin 2) (_ : Fin 1) ↦ ex46A i) ex46B (fun _ : Fin 1 ↦ ex46A 0) = ex46B 0 := by
  refine alg1Output_at_rule_eq_of_isNormal_at
    (TNorm.IsResiduated.isSemiOverlap _root_.TNorm.isResiduated_godel) isNeutral_one_godel
    (fun _ ↦ isBustinceSimilarity_hammingFuzzySimilarity)
    (A := fun (i : Fin 2) (_ : Fin 1) ↦ ex46A i) ex46B (i₀ := 0)
    (fun _ ↦ isNormalFuzzySet_ex46A_zero) ?_
  rintro ⟨i, hi⟩ hne
  rcases i with _ | _ | k
  · exact False.elim (hne rfl)
  · refine ⟨0, fun h ↦ ?_⟩
    have h0 := congrArg Subtype.val (congrFun h 0)
    simp only [ex46A_zero_zero] at h0; norm_num at h0
  · omega

end SimilarityWeightedAlgorithm

end Papers.arxiv_2203_00437
