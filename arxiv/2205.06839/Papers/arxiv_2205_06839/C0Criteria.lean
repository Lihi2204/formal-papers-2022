module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "On Weighted Greedy-type
   Bases", arXiv:2205.06839 (v3), https://arxiv.org/abs/2205.06839. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06839.Characterizations

/-!
# `c₀`-Equivalence Transfers, Unweighted Reductions, and Sequence-Weight Trichotomy

Transfers of weighted greedy-type properties from the canonical basis of `c₀`, exact reductions
between `cardSetWeight` and unweighted greedy/almost-greedy/partially-greedy characterizations,
extreme-point convexity bounds over sign vectors, and the sequence-weight trichotomy lemmas
(`0 < inf ≤ sup < ∞`, `¬ BddAbove`, `inf = 0`) needed in Sections 3–6 of `arXiv:2205.06839v3`,
proved directly under standard Lean axioms.

## Main declarations

- `c₀` basis transfers: `c0Basis_isNormalized`, `c0Basis_isSeminormalized`,
  `isSeminormalized_subsequence`, `c0Basis_isSuppressionUnconditionalWith_one`,
  `hasOmegaPropertyAWith_c0Basis_one`, `IsEquivalentToC0.isUnconditional`,
  `IsEquivalentToC0.hasOmegaPropertyA`, `IsEquivalentToC0.isOmegaSuperDemocratic`,
  `IsEquivalentToC0.isOmegaDisjointSuperDemocratic`, `IsEquivalentToC0.isOmegaGreedy`,
  `IsEquivalentToC0.isAlmostGreedy`, `IsEquivalentToC0.isPartiallyGreedy`,
  `IsEquivalentToC0.isQuasiGreedy`, `IsEquivalentToC0.isOmegaAlmostGreedy`.
- Extreme-point convexity bounds: `norm_add_sum_le_of_sup_signedIndicator`,
  `norm_sum_le_mul_sup_signedIndicator`.
- Unweighted `cardSetWeight` & classical equivalences:
  `omegaSigmaError_cardSetWeight`, `isOmegaGreedyWith_cardSetWeight_iff`,
  `isOmegaGreedy_cardSetWeight_iff`, `omegaProjSigmaError_cardSetWeight`,
  `isOmegaAlmostGreedyWith_cardSetWeight_iff`, `isOmegaAlmostGreedy_cardSetWeight_iff`,
  `hasOmegaPropertyAWith_cardSetWeight_iff_hasSeqPropertyAWith_one`,
  `hasOmegaPropertyA_cardSetWeight_iff_hasPropertyA`,
  `isGreedy_iff_isUnconditional_and_hasPropertyA`,
  `isAlmostGreedy_iff_isQuasiGreedy_and_hasPropertyA`,
  `isAlmostGreedy_iff_isQuasiGreedy_and_isDemocratic`,
  `isPartiallyGreedy_iff_isQuasiGreedy_and_isConservative`.
- Sequence-weight trichotomy lemmas:
  `zero_lt_iInf_iff_exists_pos_le`, `isOmegaDisjointDemocratic_cardSetWeight_of_hasSeqPropertyA`,
  `isConservative_of_isOmegaConservative_bdd`,
  `isEquivalentToC0_of_isOmegaConservative_not_bddAbove`,
  `hasSubseqEquivalentToC0_of_hasSeqPropertyA_iInf_zero`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (`\label{m0}`, lines 350–376): `isGreedy_iff_isUnconditional_and_hasPropertyA`,
  `isOmegaDisjointDemocratic_cardSetWeight_of_hasSeqPropertyA`,
  `isEquivalentToC0_of_isOmegaConservative_not_bddAbove`,
  `hasSubseqEquivalentToC0_of_hasSeqPropertyA_iInf_zero`.
- Section 4 & 6: `IsEquivalentToC0.*`,
  `norm_sum_le_mul_sup_signedIndicator`.
- Section 5 (`\label{m9}`, lines 588–632): `norm_add_sum_le_of_sup_signedIndicator`,
  `isConservative_of_isOmegaConservative_bdd`,
  `isPartiallyGreedy_iff_isQuasiGreedy_and_isConservative`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Papers.arxiv_2205_06839

/-! ### Section 1: `c₀`-equivalence transfers -/

section C0Transfers

/-- The canonical basis of `C₀(ℕ, 𝕜)` is normalized. -/
theorem c0Basis_isNormalized (𝕜 : Type*) [RCLike 𝕜] :
    (c0Basis 𝕜).IsNormalized :=
  GeneralSchauderBasis.isNormalized_iff.mpr fun n ↦ by
    rw [c0Basis_apply, ZeroAtInftyContinuousMap.norm_single, norm_one]

/-- The canonical basis of `C₀(ℕ, 𝕜)` is semi-normalized. -/
theorem c0Basis_isSeminormalized (𝕜 : Type*) [RCLike 𝕜] :
    (c0Basis 𝕜).IsSeminormalized :=
  (c0Basis_isNormalized 𝕜).isSeminormalized

/-- The canonical basis of `C₀(ℕ, 𝕜)` is `1`-suppression unconditional. -/
theorem c0Basis_isSuppressionUnconditionalWith_one (𝕜 : Type*) [RCLike 𝕜] :
    IsSuppressionUnconditionalWith (c0Basis 𝕜) 1 := by
  classical
  refine (isSuppressionUnconditionalWith_iff_finset (c0Basis 𝕜) 1).mpr ⟨le_rfl, fun F x ↦ ?_⟩
  rw [one_mul]
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).mpr fun k ↦ ?_
  have heval : (finsetProj (c0Basis 𝕜) F x) k = if k ∈ F then x k else 0 := by
    simp only [finsetProj_apply, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, c0Basis_apply, c0Basis_coord,
      ZeroAtInftyContinuousMap.evalCLM_apply, ZeroAtInftyContinuousMap.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rw [heval]
  split_ifs
  · exact ZeroAtInftyContinuousMap.norm_coe_le_norm x k
  · simp

/-- For every set weight `ω`, the canonical basis of `c₀` satisfies `1`-`ω`-Property (A). -/
theorem hasOmegaPropertyAWith_c0Basis_one (𝕜 : Type*) [RCLike 𝕜] {ω : Set ℕ → ℝ≥0∞}
    (hω : IsSetWeight ω) :
    HasOmegaPropertyAWith (c0Basis 𝕜) ω 1 := by
  classical
  have hω' := (isSetWeight_iff ω).mp hω
  refine (hasOmegaPropertyAWith_iff (c0Basis 𝕜) ω 1).mpr
    ⟨le_rfl, fun x A B ε δ _ hw hdisj hε hδ ↦ ?_⟩
  rw [one_mul]
  obtain ⟨_, hAx, hBx⟩ := (areDisjointWithSupp_iff (c0Basis 𝕜) A B x).mp hdisj
  have hcoord_supp : ∀ n : ℕ, n ∉ supp (c0Basis 𝕜) x → x n = 0 := by
    intro n hn
    by_contra hne
    exact hn ((mem_supp (c0Basis 𝕜)).mpr (by simpa [c0Basis_coord] using hne))
  have heval_ind : ∀ (η : ℕ → 𝕜) (S : Finset ℕ) (k : ℕ),
      (signedIndicatorVec (c0Basis 𝕜) η S) k = if k ∈ S then η k else 0 := by
    intro η S k
    simp only [signedIndicatorVec_def, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, c0Basis_apply, ZeroAtInftyContinuousMap.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun k ↦ ?_
  rw [add_apply, heval_ind ε A k]
  by_cases hkA : k ∈ A
  · have hkx : x k = 0 := hcoord_supp k fun hmem ↦ Set.disjoint_left.mp hAx hkA hmem
    rw [ite_eq_left hkA, hkx, zero_add, (isSignSeq_iff ε).mp hε k]
    have hAne : (A : Set ℕ).Nonempty := ⟨k, hkA⟩
    have hBne : (B : Set ℕ).Nonempty := by
      by_contra hBe
      rw [Set.not_nonempty_iff_eq_empty] at hBe
      have hpos : 0 < ω (A : Set ℕ) := hω'.2 (A : Set ℕ) hAne
      rw [hBe, hω'.1] at hw
      exact not_lt_of_ge hw hpos
    obtain ⟨j, hjB⟩ := hBne
    have hjB' : j ∈ B := Finset.mem_coe.mp hjB
    have hjx : x j = 0 := hcoord_supp j fun hmem ↦ Set.disjoint_left.mp hBx hjB hmem
    have hnormj : ‖(x + signedIndicatorVec (c0Basis 𝕜) δ B) j‖ = 1 := by
      rw [add_apply, heval_ind δ B j, ite_eq_left hjB', hjx, zero_add, (isSignSeq_iff δ).mp hδ j]
    rw [← hnormj]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm _ j
  · rw [ite_eq_right hkA, add_zero]
    by_cases hkB : k ∈ B
    · have hkx : x k = 0 := hcoord_supp k fun hmem ↦ Set.disjoint_left.mp hBx hkB hmem
      rw [hkx, norm_zero]
      exact norm_nonneg _
    · have heq : (x + signedIndicatorVec (c0Basis 𝕜) δ B) k = x k := by
        rw [add_apply, heval_ind δ B k, ite_eq_right hkB, add_zero]
      rw [← heq]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm _ k

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Any Schauder basis equivalent to `c₀` is semi-normalized. -/
theorem IsEquivalentToC0.isSeminormalized {b : SchauderBasis 𝕜 X} (h : IsEquivalentToC0 b) :
    b.IsSeminormalized := by
  have heq : (c0Basis 𝕜).IsEquivalent b := ((isEquivalentToC0_iff b).mp h).symm
  have hmap : (c0Basis 𝕜).map heq.equiv = b := heq.map_equiv_eq
  rw [← hmap]
  exact (c0Basis_isSeminormalized 𝕜).map heq.equiv

/-- Any subsequence of a semi-normalized Schauder basis is semi-normalized. -/
theorem isSeminormalized_subsequence {b : SchauderBasis 𝕜 X} (hb : b.IsSeminormalized)
    (u : ℕ → ℕ) (hu : StrictMono u) :
    (b.subsequence u hu).IsSeminormalized := by
  obtain ⟨⟨δ, hδ, hlow⟩, ⟨M, hupp⟩⟩ := (GeneralSchauderBasis.isSeminormalized_iff).mp hb
  refine (GeneralSchauderBasis.isSeminormalized_iff).mpr ⟨⟨δ, hδ, fun i ↦ ?_⟩, ⟨M, fun i ↦ ?_⟩⟩
  · change δ ≤ ‖((b.subsequence u hu i : _) : X)‖
    rw [SchauderBasis.coe_subsequence_apply]; exact hlow (u i)
  · change ‖((b.subsequence u hu i : _) : X)‖ ≤ M
    rw [SchauderBasis.coe_subsequence_apply]; exact hupp (u i)

/-- Any basis equivalent to `c₀` is unconditional. -/
theorem IsEquivalentToC0.isUnconditional {b : SchauderBasis 𝕜 X} (h : IsEquivalentToC0 b) :
    IsUnconditional b := by
  classical
  have heq : b.IsEquivalent (c0Basis 𝕜) := (isEquivalentToC0_iff b).mp h
  let T := heq.equiv
  have hT_symm : ∀ i : ℕ, T.symm (c0Basis 𝕜 i) = b i := fun i ↦
    T.symm_apply_eq.mpr (heq.equiv_apply_basis i).symm
  let C : ℝ := max 1 (‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖)
  refine (isUnconditional_iff b).mpr ⟨C, (isSuppressionUnconditionalWith_iff b C).mpr
    ⟨le_max_left 1 _, fun A x ↦ ?_⟩⟩
  obtain ⟨_, hc0⟩ := (isSuppressionUnconditionalWith_iff (c0Basis 𝕜) 1).mp
    (c0Basis_isSuppressionUnconditionalWith_one 𝕜)
  obtain ⟨z, hz_sum, hz_norm⟩ := hc0 A (T x)
  refine ⟨T.symm z, ?_, ?_⟩
  · have hmap := (T.symm : C₀(ℕ, 𝕜) →L[𝕜] X).hasSum hz_sum
    have hfun : (fun n : ℕ ↦ (T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)
          (@ite C₀(ℕ, 𝕜) (n ∈ A) (Classical.propDecidable _)
            ((c0Basis 𝕜).coord n (T x) • c0Basis 𝕜 n) 0)) =
        fun n : ℕ ↦ @ite X (n ∈ A) (Classical.propDecidable _) (b.coord n x • b n) 0 := by
      ext n
      split_ifs
      · rw [ContinuousLinearEquiv.coe_coe, map_smul, heq.coord_equiv n x, hT_symm n]
      · simp
    rwa [hfun] at hmap
  · rw [one_mul] at hz_norm
    calc ‖T.symm z‖ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖z‖ :=
          (T.symm : C₀(ℕ, 𝕜) →L[𝕜] X).le_opNorm z
      _ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖T x‖ :=
          mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)
      _ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * (‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((T : X →L[𝕜] C₀(ℕ, 𝕜)).le_opNorm x) (norm_nonneg _)
      _ = (‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖) * ‖x‖ := by ring
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg x)

/-- Any basis equivalent to `c₀` satisfies `ω`-Property (A) for every set weight `ω`. -/
theorem IsEquivalentToC0.hasOmegaPropertyA {b : SchauderBasis 𝕜 X} (h : IsEquivalentToC0 b)
    {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) :
    HasOmegaPropertyA b ω := by
  have heq : b.IsEquivalent (c0Basis 𝕜) := (isEquivalentToC0_iff b).mp h
  let T := heq.equiv
  let C : ℝ := max 1 (‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖)
  refine (hasOmegaPropertyA_iff b ω).mpr ⟨C, (hasOmegaPropertyAWith_iff b ω C).mpr
    ⟨le_max_left 1 _, fun x A B ε δ hx hw hdisj hε hδ ↦ ?_⟩⟩
  have hT_ind : ∀ (η : ℕ → 𝕜) (S : Finset ℕ),
      T (signedIndicatorVec b η S) = signedIndicatorVec (c0Basis 𝕜) η S := fun η S ↦ by
    rw [signedIndicatorVec_def, signedIndicatorVec_def, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul]
    exact congrArg (η n • ·) (heq.equiv_apply_basis n)
  have hTx_sup : coordSupNorm (c0Basis 𝕜) (T x) ≤ 1 := by
    have hcoord : (fun n : ℕ ↦ ‖(c0Basis 𝕜).coord n (T x)‖) = fun n ↦ ‖b.coord n x‖ :=
      funext fun n ↦ by rw [heq.coord_equiv n x]
    rwa [coordSupNorm_def, hcoord, ← coordSupNorm_def]
  have hTx_disj : AreDisjointWithSupp (c0Basis 𝕜) A B (T x) := by
    have hsupp : supp (c0Basis 𝕜) (T x) = supp b x := by
      ext n
      rw [mem_supp, mem_supp, heq.coord_equiv n x]
    rwa [areDisjointWithSupp_iff, hsupp, ← areDisjointWithSupp_iff]
  have hc0A := ((hasOmegaPropertyAWith_iff (c0Basis 𝕜) ω 1).mp
    (hasOmegaPropertyAWith_c0Basis_one 𝕜 hω)).2 (T x) A B ε δ hTx_sup hw hTx_disj hε hδ
  rw [one_mul] at hc0A
  calc ‖x + signedIndicatorVec b ε A‖
      = ‖T.symm (T (x + signedIndicatorVec b ε A))‖ := by
          rw [ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖T x + signedIndicatorVec (c0Basis 𝕜) ε A‖ := by
          rw [map_add, hT_ind]; exact (T.symm : C₀(ℕ, 𝕜) →L[𝕜] X).le_opNorm _
    _ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖T x + signedIndicatorVec (c0Basis 𝕜) δ B‖ :=
          mul_le_mul_of_nonneg_left hc0A (norm_nonneg _)
    _ = ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖T (x + signedIndicatorVec b δ B)‖ := by
          rw [map_add, hT_ind]
    _ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ *
          (‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖ * ‖x + signedIndicatorVec b δ B‖) :=
          mul_le_mul_of_nonneg_left ((T : X →L[𝕜] C₀(ℕ, 𝕜)).le_opNorm _) (norm_nonneg _)
    _ = (‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖) *
          ‖x + signedIndicatorVec b δ B‖ := by ring
    _ ≤ C * ‖x + signedIndicatorVec b δ B‖ :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _)

/-- Any basis equivalent to `c₀` is `ω`-disjoint superdemocratic for every set weight `ω`. -/
theorem IsEquivalentToC0.isOmegaDisjointSuperDemocratic {b : SchauderBasis 𝕜 X}
    (h : IsEquivalentToC0 b) {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) :
    IsOmegaDisjointSuperDemocratic b ω := by
  obtain ⟨C, hA⟩ := (hasOmegaPropertyA_iff b ω).mp (h.hasOmegaPropertyA hω)
  have hA' := (hasOmegaPropertyAWith_iff b ω C).mp hA
  refine (isOmegaDisjointSuperDemocratic_iff b ω).mpr ⟨C,
    (isOmegaDisjointSuperDemocraticWith_iff b ω C).mpr ⟨hA'.1, fun A B ε δ hw hdisj hε hδ ↦ ?_⟩⟩
  have hsupp0 : supp b (0 : X) = ∅ := by ext n; simp [mem_supp]
  have hdisj0 : AreDisjointWithSupp b A B (0 : X) :=
    (areDisjointWithSupp_iff b A B 0).mpr
      ⟨hdisj, by rw [hsupp0]; exact Set.disjoint_empty _,
        by rw [hsupp0]; exact Set.disjoint_empty _⟩
  simpa only [zero_add] using hA'.2 0 A B ε δ (by simp) hw hdisj0 hε hδ

/-- Any basis equivalent to `c₀` is `ω`-superdemocratic for every set weight `ω`
(even without disjointness). -/
theorem IsEquivalentToC0.isOmegaSuperDemocratic {b : SchauderBasis 𝕜 X} (h : IsEquivalentToC0 b)
    {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) :
    IsOmegaSuperDemocratic b ω := by
  classical
  have heq : b.IsEquivalent (c0Basis 𝕜) := (isEquivalentToC0_iff b).mp h
  let T := heq.equiv
  let C : ℝ := max 1 (‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖)
  refine (isOmegaSuperDemocratic_iff b ω).mpr ⟨C,
    (isOmegaSuperDemocraticWith_iff b ω C).mpr ⟨le_max_left 1 _, fun A B ε δ hw hε hδ ↦ ?_⟩⟩
  have hω' := (isSetWeight_iff ω).mp hω
  by_cases hAne : A.Nonempty
  · have hBne : B.Nonempty := by
      by_contra hBe
      rw [Finset.not_nonempty_iff_eq_empty] at hBe
      have hpos : 0 < ω (A : Set ℕ) := hω'.2 (A : Set ℕ) hAne
      rw [hBe, Finset.coe_empty, hω'.1] at hw
      exact not_lt_of_ge hw hpos
    have hc0_A : ‖signedIndicatorVec (c0Basis 𝕜) ε A‖ ≤ 1 := by
      refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun k ↦ ?_
      have heval : (signedIndicatorVec (c0Basis 𝕜) ε A) k = if k ∈ A then ε k else 0 := by
        simp only [signedIndicatorVec_def, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, c0Basis_apply, ZeroAtInftyContinuousMap.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      rw [heval]
      split_ifs
      · simp [(isSignSeq_iff ε).mp hε k]
      · simp
    obtain ⟨j, hjB⟩ := hBne
    have hc0_B : 1 ≤ ‖signedIndicatorVec (c0Basis 𝕜) δ B‖ := by
      have heval : (signedIndicatorVec (c0Basis 𝕜) δ B) j = δ j := by
        simp only [signedIndicatorVec_def, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, c0Basis_apply, ZeroAtInftyContinuousMap.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hjB, ↓reduceIte]
      calc (1 : ℝ) = ‖(signedIndicatorVec (c0Basis 𝕜) δ B) j‖ := by
            rw [heval, (isSignSeq_iff δ).mp hδ j]
        _ ≤ ‖signedIndicatorVec (c0Basis 𝕜) δ B‖ :=
            ZeroAtInftyContinuousMap.norm_coe_le_norm _ j
    have hT_ind : ∀ (η : ℕ → 𝕜) (S : Finset ℕ),
        T (signedIndicatorVec b η S) = signedIndicatorVec (c0Basis 𝕜) η S := fun η S ↦ by
      rw [signedIndicatorVec_def, signedIndicatorVec_def, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul]
      exact congrArg (η n • ·) (heq.equiv_apply_basis n)
    calc ‖signedIndicatorVec b ε A‖
        = ‖T.symm (T (signedIndicatorVec b ε A))‖ := by
            rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖signedIndicatorVec (c0Basis 𝕜) ε A‖ := by
            rw [hT_ind]; exact (T.symm : C₀(ℕ, 𝕜) →L[𝕜] X).le_opNorm _
      _ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖signedIndicatorVec (c0Basis 𝕜) δ B‖ :=
            mul_le_mul_of_nonneg_left (hc0_A.trans hc0_B) (norm_nonneg _)
      _ ≤ ‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ *
            (‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖ * ‖signedIndicatorVec b δ B‖) := by
            rw [← hT_ind]
            exact mul_le_mul_of_nonneg_left ((T : X →L[𝕜] C₀(ℕ, 𝕜)).le_opNorm _) (norm_nonneg _)
      _ = (‖(T.symm : C₀(ℕ, 𝕜) →L[𝕜] X)‖ * ‖(T : X →L[𝕜] C₀(ℕ, 𝕜))‖) *
            ‖signedIndicatorVec b δ B‖ := by ring
      _ ≤ C * ‖signedIndicatorVec b δ B‖ :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, signedIndicatorVec_empty, norm_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (norm_nonneg _)

/-- Any basis equivalent to `c₀` is `ω`-greedy for every set weight `ω`. -/
theorem IsEquivalentToC0.isOmegaGreedy {b : SchauderBasis 𝕜 X} [CompleteSpace X]
    (h : IsEquivalentToC0 b) {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) :
    IsOmegaGreedy b ω := by
  have h21 : (IsUnconditional b ∧ HasOmegaPropertyA b ω) ↔ IsOmegaGreedy b ω :=
    (isOmegaGreedy_tfae b h.isSeminormalized hω).out 2 1
  exact h21.mp ⟨h.isUnconditional, h.hasOmegaPropertyA hω⟩

/-- Every `C`-greedy basis is `C`-almost greedy. -/
theorem IsGreedyWith.isAlmostGreedyWith {b : SchauderBasis 𝕜 X} {C : ℝ} (hg : IsGreedyWith b C) :
    IsAlmostGreedyWith b C := by
  have hg' := (isGreedyWith_iff b C).mp hg
  refine (isAlmostGreedyWith_iff b C).mpr ⟨hg'.1, fun x m A hA ↦ ?_⟩
  have hle : sigmaError b m x ≤ projSigmaError b m x := by
    rw [sigmaError_def, projSigmaError_def]
    refine le_csInf ⟨‖x - finsetProj b (Finset.range m) x‖, Finset.range m,
      Finset.card_range m, rfl⟩ fun _ ⟨B, hBc, hr⟩ ↦ ?_
    refine csInf_le ⟨0, fun _ ⟨_, _, _, hr'⟩ ↦ hr' ▸ norm_nonneg _⟩
      ⟨B, fun n ↦ b.coord n x, hBc, ?_⟩
    rwa [← finsetProj_apply]
  exact (hg'.2 x m A hA).trans (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hg'.1))

/-- Every `C`-greedy basis is `C`-partially greedy. -/
theorem IsGreedyWith.isPartiallyGreedyWith {b : SchauderBasis 𝕜 X} {C : ℝ}
    (hg : IsGreedyWith b C) :
    IsPartiallyGreedyWith b C := by
  have hg' := (isGreedyWith_iff b C).mp hg
  refine (isPartiallyGreedyWith_iff b C).mpr ⟨hg'.1, fun x m A hA ↦ ?_⟩
  have hle : sigmaError b m x ≤ ‖x - b.proj m x‖ := by
    rw [sigmaError_def]
    refine csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
      ⟨Finset.range m, fun n ↦ b.coord n x, Finset.card_range m, ?_⟩
    rw [SchauderBasis.proj_apply]
  exact (hg'.2 x m A hA).trans (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hg'.1))

/-- Any basis equivalent to `c₀` is almost greedy. -/
theorem IsEquivalentToC0.isAlmostGreedy {b : SchauderBasis 𝕜 X} (h : IsEquivalentToC0 b) :
    IsAlmostGreedy b :=
  let ⟨C, hg⟩ := (isGreedy_iff b).mp h.isGreedy
  (isAlmostGreedy_iff b).mpr ⟨C, hg.isAlmostGreedyWith⟩

/-- Any basis equivalent to `c₀` is partially greedy. -/
theorem IsEquivalentToC0.isPartiallyGreedy {b : SchauderBasis 𝕜 X} (h : IsEquivalentToC0 b) :
    IsPartiallyGreedy b :=
  let ⟨C, hg⟩ := (isGreedy_iff b).mp h.isGreedy
  (isPartiallyGreedy_iff b).mpr ⟨C, hg.isPartiallyGreedyWith⟩

/-- Any basis equivalent to `c₀` is quasi-greedy. -/
theorem IsEquivalentToC0.isQuasiGreedy {b : SchauderBasis 𝕜 X} [CompleteSpace X]
    (h : IsEquivalentToC0 b) :
    IsQuasiGreedy b := by
  obtain ⟨K_s, hu⟩ := (isUnconditional_iff b).mp h.isUnconditional
  have hu' := (isSuppressionUnconditionalWith_iff_finset b K_s).mp hu
  refine (isQuasiGreedy_iff b).mpr
    ⟨1 + K_s, (isSuppressionQuasiGreedyWith_iff b (1 + K_s)).mpr ⟨by linarith [hu'.1],
      fun x m A _ ↦ ?_⟩⟩
  calc ‖x - finsetProj b A x‖ ≤ ‖x‖ + ‖finsetProj b A x‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + K_s * ‖x‖ := add_le_add le_rfl (hu'.2 A x)
    _ = (1 + K_s) * ‖x‖ := by ring

/-- Any basis equivalent to `c₀` is `ω`-almost greedy for every set weight `ω`. -/
theorem IsEquivalentToC0.isOmegaAlmostGreedy {b : SchauderBasis 𝕜 X} [CompleteSpace X]
    (h : IsEquivalentToC0 b) {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) :
    IsOmegaAlmostGreedy b ω := by
  have h21 : (IsQuasiGreedy b ∧ HasOmegaPropertyA b ω) ↔ IsOmegaAlmostGreedy b ω :=
    (isOmegaAlmostGreedy_tfae b h.isSeminormalized hω).out 2 1
  exact h21.mp ⟨h.isQuasiGreedy, h.hasOmegaPropertyA hω⟩

end C0Transfers

/-! ### Section 2: Extreme-point convexity bounds over sign vectors -/

section ExtremePointConvexity

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Extreme-point convexity bound: if `‖c n‖ ≤ 1` on `S` and `‖v + 1_{δ S}‖ ≤ M` for every sign
sequence `δ`, then `‖v + ∑ n ∈ S, c n • b n‖ ≤ M`. -/
theorem norm_add_sum_le_of_sup_signedIndicator (b : SchauderBasis 𝕜 X) (v : X) (S : Finset ℕ)
    (c : ℕ → 𝕜) (hc : ∀ n ∈ S, ‖c n‖ ≤ 1) {M : ℝ}
    (hM : ∀ δ : ℕ → 𝕜, IsSignSeq δ → ‖v + signedIndicatorVec b δ S‖ ≤ M) :
    ‖v + ∑ n ∈ S, c n • b n‖ ≤ M := by
  classical
  have hrec : ∀ (T : Finset ℕ) (w : X) (f : ℕ → 𝕜),
      (∀ n ∈ T, ‖f n‖ ≤ 1) →
      (∀ δ : ℕ → 𝕜, IsSignSeq δ → ‖w + signedIndicatorVec b δ T‖ ≤ M) →
      ‖w + ∑ n ∈ T, f n • b n‖ ≤ M := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro w f _ hbase
      simpa only [Finset.sum_empty, signedIndicatorVec_empty] using
        hbase (fun _ ↦ 1) isSignSeq_const_one
    | @insert a T' ha ih =>
      intro w f hf hwM
      let u₁ : 𝕜 := scalarSign (f a)
      let u₂ : 𝕜 := -u₁
      let p : ℝ := (1 + ‖f a‖) / 2
      let q : ℝ := (1 - ‖f a‖) / 2
      have hfa : ‖f a‖ ≤ 1 := hf a (Finset.mem_insert_self a T')
      have hp0 : 0 ≤ p := by dsimp only [p]; have := norm_nonneg (f a); linarith
      have hq0 : 0 ≤ q := by dsimp only [q]; linarith
      have hpq : p + q = 1 := by dsimp only [p, q]; ring
      have hconv : f a = ((p : ℝ) : 𝕜) * u₁ + ((q : ℝ) : 𝕜) * u₂ := by
        dsimp only [p, q, u₂, u₁]
        rw [mul_neg, ← sub_eq_add_neg, ← sub_mul, ← RCLike.ofReal_sub]
        have hdiff : (1 + ‖f a‖) / 2 - (1 - ‖f a‖) / 2 = ‖f a‖ := by ring
        rw [hdiff, mul_comm, scalarSign_mul_norm]
      have hu₁_norm : ‖u₁‖ = 1 := norm_scalarSign (f a)
      have hu₂_norm : ‖u₂‖ = 1 := by rw [norm_neg]; exact hu₁_norm
      have h1 : ‖(w + u₁ • b a) + ∑ n ∈ T', f n • b n‖ ≤ M := by
        refine ih (w + u₁ • b a) f (fun n hn ↦ hf n (Finset.mem_insert_of_mem hn))
          fun δ hδ ↦ ?_
        let δ' : ℕ → 𝕜 := fun n ↦ if n = a then u₁ else δ n
        have hδ' : IsSignSeq δ' := (isSignSeq_iff δ').mpr fun n ↦ by
          dsimp only [δ']; split_ifs
          · exact hu₁_norm
          · exact (isSignSeq_iff δ).mp hδ n
        have heq : (w + u₁ • b a) + signedIndicatorVec b δ T' =
            w + signedIndicatorVec b δ' (insert a T') := by
          rw [signedIndicatorVec_def, signedIndicatorVec_def, Finset.sum_insert ha]
          have hfa' : δ' a = u₁ := by simp [δ']
          have hsum' : ∑ n ∈ T', δ' n • b n = ∑ n ∈ T', δ n • b n :=
            Finset.sum_congr rfl fun n hn ↦ by
              have hne : n ≠ a := ne_of_mem_of_not_mem hn ha
              simp [δ', hne]
          rw [hfa', hsum', add_assoc]
        rw [heq]
        exact hwM δ' hδ'
      have h2 : ‖(w + u₂ • b a) + ∑ n ∈ T', f n • b n‖ ≤ M := by
        refine ih (w + u₂ • b a) f (fun n hn ↦ hf n (Finset.mem_insert_of_mem hn))
          fun δ hδ ↦ ?_
        let δ' : ℕ → 𝕜 := fun n ↦ if n = a then u₂ else δ n
        have hδ' : IsSignSeq δ' := (isSignSeq_iff δ').mpr fun n ↦ by
          dsimp only [δ']; split_ifs
          · exact hu₂_norm
          · exact (isSignSeq_iff δ).mp hδ n
        have heq : (w + u₂ • b a) + signedIndicatorVec b δ T' =
            w + signedIndicatorVec b δ' (insert a T') := by
          rw [signedIndicatorVec_def, signedIndicatorVec_def, Finset.sum_insert ha]
          have hfa' : δ' a = u₂ := by simp [δ']
          have hsum' : ∑ n ∈ T', δ' n • b n = ∑ n ∈ T', δ n • b n :=
            Finset.sum_congr rfl fun n hn ↦ by
              have hne : n ≠ a := ne_of_mem_of_not_mem hn ha
              simp [δ', hne]
          rw [hfa', hsum', add_assoc]
        rw [heq]
        exact hwM δ' hδ'
      have hsplit : w + ∑ n ∈ insert a T', f n • b n =
          ((p : ℝ) : 𝕜) • ((w + u₁ • b a) + ∑ n ∈ T', f n • b n) +
            ((q : ℝ) : 𝕜) • ((w + u₂ • b a) + ∑ n ∈ T', f n • b n) := by
        have hw_split : ((p : ℝ) : 𝕜) • w + ((q : ℝ) : 𝕜) • w = w := by
          rw [← add_smul, ← RCLike.ofReal_add, hpq, RCLike.ofReal_one, one_smul]
        have hs_split : ((p : ℝ) : 𝕜) • (∑ n ∈ T', f n • b n) +
            ((q : ℝ) : 𝕜) • (∑ n ∈ T', f n • b n) = ∑ n ∈ T', f n • b n := by
          rw [← add_smul, ← RCLike.ofReal_add, hpq, RCLike.ofReal_one, one_smul]
        rw [Finset.sum_insert ha, smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul]
        calc w + (f a • b a + ∑ n ∈ T', f n • b n)
            = (((p : ℝ) : 𝕜) • w + ((q : ℝ) : 𝕜) • w) +
                (((((p : ℝ) : 𝕜) * u₁) • b a + (((q : ℝ) : 𝕜) * u₂) • b a) +
                  (((p : ℝ) : 𝕜) • ∑ n ∈ T', f n • b n +
                    ((q : ℝ) : 𝕜) • ∑ n ∈ T', f n • b n)) := by
                rw [hw_split, hs_split, ← add_smul, ← hconv]
          _ = (((p : ℝ) : 𝕜) • w + (((p : ℝ) : 𝕜) * u₁) • b a +
                  ((p : ℝ) : 𝕜) • ∑ n ∈ T', f n • b n) +
                (((q : ℝ) : 𝕜) • w + (((q : ℝ) : 𝕜) * u₂) • b a +
                  ((q : ℝ) : 𝕜) • ∑ n ∈ T', f n • b n) := by abel
      rw [hsplit]
      calc ‖((p : ℝ) : 𝕜) • ((w + u₁ • b a) + ∑ n ∈ T', f n • b n) +
              ((q : ℝ) : 𝕜) • ((w + u₂ • b a) + ∑ n ∈ T', f n • b n)‖
          ≤ ‖((p : ℝ) : 𝕜) • ((w + u₁ • b a) + ∑ n ∈ T', f n • b n)‖ +
              ‖((q : ℝ) : 𝕜) • ((w + u₂ • b a) + ∑ n ∈ T', f n • b n)‖ := norm_add_le _ _
        _ = p * ‖(w + u₁ • b a) + ∑ n ∈ T', f n • b n‖ +
              q * ‖(w + u₂ • b a) + ∑ n ∈ T', f n • b n‖ := by
            rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
              abs_of_nonneg hp0, abs_of_nonneg hq0]
        _ ≤ p * M + q * M := add_le_add (mul_le_mul_of_nonneg_left h1 hp0)
              (mul_le_mul_of_nonneg_left h2 hq0)
        _ = M := by rw [← add_mul, hpq, one_mul]
  exact hrec S v c hc hM

/-- Extreme-point bound for finite sums without passing to subsets `G ⊆ S`: if `‖c n‖ ≤ M`
(`0 ≤ M`) on `S` and `‖1_{δ S}‖ ≤ C` for all sign sequences `δ`, then
`‖∑ n ∈ S, c n • b n‖ ≤ M * C`. -/
theorem norm_sum_le_mul_sup_signedIndicator (b : SchauderBasis 𝕜 X) (S : Finset ℕ) (c : ℕ → 𝕜)
    {M C : ℝ} (hM : ∀ n ∈ S, ‖c n‖ ≤ M) (hM0 : 0 ≤ M)
    (hC : ∀ δ : ℕ → 𝕜, IsSignSeq δ → ‖signedIndicatorVec b δ S‖ ≤ C) :
    ‖∑ n ∈ S, c n • b n‖ ≤ M * C := by
  rcases eq_or_lt_of_le hM0 with rfl | hMpos
  · have hzero : ∑ n ∈ S, c n • b n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [norm_le_zero_iff.mp (hM n hn), zero_smul]
    rw [hzero, norm_zero, zero_mul]
  · let c' : ℕ → 𝕜 := fun n ↦ ((M⁻¹ : ℝ) : 𝕜) * c n
    have hc' : ∀ n ∈ S, ‖c' n‖ ≤ 1 := fun n hn ↦ by
      dsimp only [c']
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hMpos), inv_mul_le_iff₀ hMpos,
        mul_one]
      exact hM n hn
    have h1 := norm_add_sum_le_of_sup_signedIndicator b 0 S c' hc' fun δ hδ ↦ by
      rw [zero_add]; exact hC δ hδ
    rw [zero_add] at h1
    have heq : ∑ n ∈ S, c n • b n = ((M : ℝ) : 𝕜) • ∑ n ∈ S, c' n • b n := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [c']
      rw [smul_smul, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hMpos.ne',
        RCLike.ofReal_one, one_mul]
    rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_pos hMpos]
    exact mul_le_mul_of_nonneg_left h1 hMpos.le

end ExtremePointConvexity

/-! ### Section 3: Unweighted `cardSetWeight` equivalences and classical characterizations -/

section CardSetWeight

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma cardSetWeight_sdiff_le_iff (A B : Finset ℕ) :
    cardSetWeight (↑(A \ B) : Set ℕ) ≤ cardSetWeight (↑(B \ A) : Set ℕ) ↔ A.card ≤ B.card := by
  rw [cardSetWeight_coe_finset, cardSetWeight_coe_finset, Nat.cast_le]
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at hB
  omega

/-- For the cardinality set weight, `σ_B^{card}(x) = σ_{|B|}(x)`. -/
theorem omegaSigmaError_cardSetWeight (b : SchauderBasis 𝕜 X) (B : Finset ℕ) (x : X) :
    omegaSigmaError b cardSetWeight B x = sigmaError b B.card x := by
  rw [omegaSigmaError_def, sigmaError_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖x‖, Finset.range B.card, fun _ ↦ 0, Finset.card_range B.card, by simp⟩
      fun _ ⟨A, a, hAc, hr⟩ ↦ ?_
    exact csInf_le ⟨0, fun _ ⟨_, _, _, hr'⟩ ↦ hr' ▸ norm_nonneg _⟩
      ⟨A, a, (cardSetWeight_sdiff_le_iff A B).mpr hAc.le, hr⟩
  · refine le_csInf ⟨‖x‖, ∅, fun _ ↦ 0, by simp, by simp⟩ fun _ ⟨A, a, hle, hr⟩ ↦ ?_
    have hAc : A.card ≤ B.card := (cardSetWeight_sdiff_le_iff A B).mp hle
    let N : ℕ := A.sup id + 1
    let D : Finset ℕ := Finset.Ico N (N + (B.card - A.card))
    have hAD : Disjoint A D := Finset.disjoint_left.mpr fun n hnA hnD ↦
      Nat.not_le_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hnA)) (Finset.mem_Ico.mp hnD).1
    have hcard : (A ∪ D).card = B.card := by
      rw [Finset.card_union_of_disjoint hAD, Nat.card_Ico]; omega
    classical
    let a' : ℕ → 𝕜 := fun n ↦ if n ∈ A then a n else 0
    have hsum : ∑ n ∈ A ∪ D, a' n • b n = ∑ n ∈ A, a n • b n := by
      rw [Finset.sum_union hAD]
      have h1 : ∑ n ∈ A, a' n • b n = ∑ n ∈ A, a n • b n :=
        Finset.sum_congr rfl fun n hn ↦ by simp [a', hn]
      have h2 : ∑ n ∈ D, a' n • b n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          simp [a', Finset.disjoint_right.mp hAD hn]
      rw [h1, h2, add_zero]
    refine csInf_le ⟨0, fun _ ⟨_, _, _, hr'⟩ ↦ hr' ▸ norm_nonneg _⟩ ⟨A ∪ D, a', hcard, ?_⟩
    rw [hsum, hr]

theorem isOmegaGreedyWith_cardSetWeight_iff (b : SchauderBasis 𝕜 X) (C : ℝ) :
    IsOmegaGreedyWith b cardSetWeight C ↔ IsGreedyWith b C := by
  rw [isOmegaGreedyWith_iff, isGreedyWith_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x m A ↦ imp_congr_right fun hA ↦ ?_
  have hcard : A.card = m := ((isGreedySet_iff b x m A).mp hA).1
  rw [omegaSigmaError_cardSetWeight, hcard]

theorem isOmegaGreedy_cardSetWeight_iff (b : SchauderBasis 𝕜 X) :
    IsOmegaGreedy b cardSetWeight ↔ IsGreedy b := by
  simp only [isOmegaGreedy_iff, isGreedy_iff, isOmegaGreedyWith_cardSetWeight_iff]

/-- For the cardinality set weight, `σ̃_B^{card}(x) = σ̃_{|B|}(x)`. -/
theorem omegaProjSigmaError_cardSetWeight (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (B : Finset ℕ) (x : X) :
    omegaProjSigmaError b cardSetWeight B x = projSigmaError b B.card x := by
  rw [omegaProjSigmaError_def, ← projSigmaError_toMarkushevich b hb,
    (toMarkushevich b hb).projSigmaError_eq_sInf_card_le]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, finsetProj_toMarkushevich, cardSetWeight_sdiff_le_iff]

theorem isOmegaAlmostGreedyWith_cardSetWeight_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (C : ℝ) :
    IsOmegaAlmostGreedyWith b cardSetWeight C ↔ IsAlmostGreedyWith b C := by
  rw [isOmegaAlmostGreedyWith_iff, isAlmostGreedyWith_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x m A ↦ imp_congr_right fun hA ↦ ?_
  have hcard : A.card = m := ((isGreedySet_iff b x m A).mp hA).1
  rw [omegaProjSigmaError_cardSetWeight b hb, hcard]

theorem isOmegaAlmostGreedy_cardSetWeight_iff (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    IsOmegaAlmostGreedy b cardSetWeight ↔ IsAlmostGreedy b := by
  simp only [isOmegaAlmostGreedy_iff, isAlmostGreedy_iff,
    isOmegaAlmostGreedyWith_cardSetWeight_iff b hb]

theorem hasOmegaPropertyAWith_cardSetWeight_iff_hasSeqPropertyAWith_one
    (b : SchauderBasis 𝕜 X) (C : ℝ) :
    HasOmegaPropertyAWith b cardSetWeight C ↔ HasSeqPropertyAWith b (fun _ ↦ 1) C := by
  simp only [hasOmegaPropertyAWith_iff, hasSeqPropertyAWith_iff, cardSetWeight_coe_finset,
    seqWeightSum_def, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]

theorem hasOmegaPropertyA_cardSetWeight_iff_hasPropertyA (b : SchauderBasis 𝕜 X) :
    HasOmegaPropertyA b cardSetWeight ↔ HasPropertyA b := by
  simp only [hasOmegaPropertyA_iff, hasPropertyA_iff, hasSeqPropertyA_iff,
    hasOmegaPropertyAWith_cardSetWeight_iff_hasSeqPropertyAWith_one]

/-- Classical Konyagin–Temlyakov / `[DKOSZ, Theorem 2]` characterization: `b` is greedy iff it
is unconditional and has unweighted Property (A). -/
theorem isGreedy_iff_isUnconditional_and_hasPropertyA (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    IsGreedy b ↔ IsUnconditional b ∧ HasPropertyA b := by
  have h12 : IsOmegaGreedy b cardSetWeight ↔
      (IsUnconditional b ∧ HasOmegaPropertyA b cardSetWeight) :=
    (isOmegaGreedy_tfae b hb isSetWeight_cardSetWeight).out 1 2
  rw [← isOmegaGreedy_cardSetWeight_iff, h12, hasOmegaPropertyA_cardSetWeight_iff_hasPropertyA]

/-- Classical `[DKKT]` characterization: `b` is almost greedy iff it is quasi-greedy and has
unweighted Property (A). -/
theorem isAlmostGreedy_iff_isQuasiGreedy_and_hasPropertyA (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) :
    IsAlmostGreedy b ↔ IsQuasiGreedy b ∧ HasPropertyA b := by
  have h12 : IsOmegaAlmostGreedy b cardSetWeight ↔
      (IsQuasiGreedy b ∧ HasOmegaPropertyA b cardSetWeight) :=
    (isOmegaAlmostGreedy_tfae b hb isSetWeight_cardSetWeight).out 1 2
  rw [← isOmegaAlmostGreedy_cardSetWeight_iff b hb, h12,
    hasOmegaPropertyA_cardSetWeight_iff_hasPropertyA]

/-- Classical `[DKKT]` characterization: `b` is almost greedy iff it is quasi-greedy and
democratic. -/
theorem isAlmostGreedy_iff_isQuasiGreedy_and_isDemocratic (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) :
    IsAlmostGreedy b ↔ IsQuasiGreedy b ∧ IsDemocratic b := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have h12 : (toMarkushevich b hb).IsAlmostGreedy ↔
      (toMarkushevich b hb).IsQuasiGreedy ∧ (toMarkushevich b hb).IsSuperDemocratic :=
    (toMarkushevich b hb).isAlmostGreedy_tfae.out 1 2
  rw [← isAlmostGreedy_toMarkushevich_iff b hb, h12, isQuasiGreedy_toMarkushevich_iff,
    ← isDemocratic_toMarkushevich_iff b hb]
  exact and_congr_right fun hq ↦
    ((toMarkushevich b hb).isDemocratic_iff_isSuperDemocratic_of_isQuasiGreedy hX
      ((isQuasiGreedy_toMarkushevich_iff b hb).mpr hq)).symm

/-- Classical `[DKKT, Theorem 3.4]` characterization: `b` is partially greedy iff it is
quasi-greedy and conservative. -/
theorem isPartiallyGreedy_iff_isQuasiGreedy_and_isConservative (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) :
    IsPartiallyGreedy b ↔ IsQuasiGreedy b ∧ IsConservative b := by
  have hS : (toMarkushevich b hb).IsSchauder :=
    (toMarkushevich b hb).isSchauder_iff.mpr ⟨_, isSchauderWith_toMarkushevich b hb⟩
  have hsp : (toMarkushevich b hb).IsStrongPartiallyGreedy ↔
      (toMarkushevich b hb).IsQuasiGreedy ∧ (toMarkushevich b hb).IsConservative :=
    (toMarkushevich b hb).isStrongPartiallyGreedy_tfae.out 1 4
  rw [← isPartiallyGreedy_toMarkushevich_iff b hb,
    ← hS.isStrongPartiallyGreedy_iff_isPartiallyGreedy, hsp,
    isQuasiGreedy_toMarkushevich_iff, isConservative_toMarkushevich_iff]

end CardSetWeight

/-! ### Section 4: Sequence-weight trichotomy lemmas -/

section SeqWeightTrichotomy

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Equivalence between `0 < ⨅ n, s n` and the existence of a uniform positive lower bound. -/
theorem zero_lt_iInf_iff_exists_pos_le {s : ℕ → ℝ} (hs : IsSeqWeight s) :
    (0 < ⨅ n : ℕ, s n) ↔ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ s n := by
  have hs' := (isSeqWeight_iff s).mp hs
  have hbb : BddBelow (Set.range s) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hs' n).le⟩
  constructor
  · intro hpos
    exact ⟨⨅ n : ℕ, s n, hpos, fun n ↦ ciInf_le hbb n⟩
  · rintro ⟨c, hc, hle⟩
    exact hc.trans_le (le_ciInf hle)

private lemma norm_list_map_sum_le {Y : Type*} [NormedAddCommGroup Y] {α : Type*} (L : List α)
    (g : α → Y) : ‖(L.map g).sum‖ ≤ (L.map fun a ↦ ‖g a‖).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma list_map_sum_le_length_mul {α : Type*} (L : List α) (g : α → ℝ) {M : ℝ}
    (hg : ∀ a ∈ L, g a ≤ M) : (L.map g).sum ≤ (L.length : ℝ) * M := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (hg a List.mem_cons_self)
      (ih fun b hb ↦ hg b (List.mem_cons_of_mem a hb))).trans_eq (by ring)

private lemma finset_partition_of_seqWeightSum_le {Y : Type*} [NormedAddCommGroup Y]
    {s : ℕ → ℝ} (hs : IsSeqWeight s) {M : ℝ} (hM : 0 < M) :
    ∀ (m : ℕ) (A : Finset ℕ), (∀ n ∈ A, s n ≤ M) → 2 * seqWeightSum s A ≤ (m : ℝ) * M →
      ∃ L : List (Finset ℕ), L.length ≤ m ∧ (∀ P ∈ L, P ⊆ A ∧ seqWeightSum s P ≤ M) ∧
        (∀ f : ℕ → Y, (L.map fun P ↦ ∑ n ∈ P, f n).sum = ∑ n ∈ A, f n) := by
  intro m A hA_elem hA_sum
  have hs' := (isSeqWeight_iff s).mp hs
  classical
  induction hm_card : A.card using Nat.strong_induction_on generalizing m A with
  | _ k ih =>
    by_cases hAne : A.Nonempty
    · have hm_pos : 1 ≤ m := by
        have hw_pos : 0 < seqWeightSum s A := by
          obtain ⟨a₀, ha₀⟩ := hAne
          rw [seqWeightSum_def]
          exact (hs' a₀).trans_le (Finset.single_le_sum (fun n _ ↦ (hs' n).le) ha₀)
        have hmul : 0 < (m : ℝ) * M := by linarith
        have hm_real : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left hmul hM.le
        exact Nat.cast_pos.mp hm_real
      by_cases hfit : seqWeightSum s A ≤ M
      · refine ⟨[A], by simpa using hm_pos, fun P hP ↦ ?_, fun f ↦ by simp⟩
        rw [List.mem_singleton.mp hP]
        exact ⟨Finset.Subset.rfl, hfit⟩
      · have hM_lt : M < seqWeightSum s A := lt_of_not_ge hfit
        have hm_ge_3 : 3 ≤ m := by
          by_contra hm_lt3
          have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
          have h2M : (m : ℝ) * M ≤ 2 * M := mul_le_mul_of_nonneg_right hm2 hM.le
          linarith
        have hpiece : ∃ P : Finset ℕ, P.Nonempty ∧ P ⊆ A ∧ M / 2 < seqWeightSum s P ∧
            seqWeightSum s P ≤ M := by
          by_cases hex : ∃ x ∈ A, M / 2 < s x
          · obtain ⟨x, hxA, hxgt⟩ := hex
            refine ⟨{x}, Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hxA, ?_, ?_⟩
            · simpa [seqWeightSum_def] using hxgt
            · simpa [seqWeightSum_def] using hA_elem x hxA
          · push Not at hex
            let cand : Finset (Finset ℕ) := A.powerset.filter (fun Q ↦ seqWeightSum s Q ≤ M)
            have hcand_ne : cand.Nonempty :=
              ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset A, by simp [hM.le]⟩⟩
            obtain ⟨P, hP_mem, hP_max⟩ := Finset.exists_max_image cand Finset.card hcand_ne
            obtain ⟨hP_sub_pow, hP_sum⟩ := Finset.mem_filter.mp hP_mem
            have hP_sub : P ⊆ A := Finset.mem_powerset.mp hP_sub_pow
            have hP_ne_A : P ≠ A := by
              intro heq; subst heq; exact hfit hP_sum
            have hex_diff : (A \ P).Nonempty := by
              by_contra hde
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hde
              exact hP_ne_A (Finset.Subset.antisymm hP_sub hde)
            obtain ⟨x, hx⟩ := hex_diff
            obtain ⟨hxA, hxP⟩ := Finset.mem_sdiff.mp hx
            have hnot_cand : insert x P ∉ cand := fun hmem ↦ by
              have hle := hP_max (insert x P) hmem
              rw [Finset.card_insert_of_notMem hxP] at hle
              omega
            have hsub_ins : insert x P ⊆ A := Finset.insert_subset_iff.mpr ⟨hxA, hP_sub⟩
            have hgt_sum : M < seqWeightSum s (insert x P) := by
              by_contra hle
              exact hnot_cand (Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr hsub_ins, le_of_not_gt hle⟩)
            rw [seqWeightSum_def, Finset.sum_insert hxP, ← seqWeightSum_def] at hgt_sum
            have hP_gt : M / 2 < seqWeightSum s P := by linarith [hex x hxA]
            have hP_ne : P.Nonempty := by
              by_contra hPe
              rw [Finset.not_nonempty_iff_eq_empty.mp hPe, seqWeightSum_empty] at hP_gt
              linarith
            exact ⟨P, hP_ne, hP_sub, hP_gt, hP_sum⟩
        obtain ⟨P, hP_ne, hP_sub, hP_gt, hP_sum⟩ := hpiece
        let A' : Finset ℕ := A \ P
        have hA'_card : A'.card < k := by
          rw [← hm_card]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hP_sub hP_ne)
        have hA'_elem : ∀ n ∈ A', s n ≤ M := fun n hn ↦ hA_elem n (Finset.mem_sdiff.mp hn).1
        have hsplit_sum : seqWeightSum s A' + seqWeightSum s P = seqWeightSum s A := by
          simp only [seqWeightSum_def, A']
          exact Finset.sum_sdiff hP_sub
        have hA'_bound : 2 * seqWeightSum s A' ≤ ((m - 1 : ℕ) : ℝ) * M := by
          have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          rw [hm1]
          linarith
        obtain ⟨L', hL'_len, hL'_prop, hL'_sum⟩ :=
          ih A'.card hA'_card (m - 1) A' hA'_elem hA'_bound rfl
        refine ⟨P :: L', by simp only [List.length_cons]; omega, fun Q hQ ↦ ?_, fun f ↦ ?_⟩
        · rcases List.mem_cons.mp hQ with rfl | hQ'
          · exact ⟨hP_sub, hP_sum⟩
          · exact ⟨(hL'_prop Q hQ').1.trans Finset.sdiff_subset, (hL'_prop Q hQ').2⟩
        · simp only [List.map_cons, List.sum_cons, hL'_sum f]
          rw [add_comm]
          exact Finset.sum_sdiff hP_sub
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
      exact ⟨[], by simp, by simp, fun _ ↦ by simp⟩

/-- `[BDKOW, Proposition 3.5]`: if `0 < c ≤ s n ≤ d` for all `n`, then `HasSeqPropertyA b s`
implies `IsOmegaDisjointDemocratic b cardSetWeight`. -/
theorem isOmegaDisjointDemocratic_cardSetWeight_of_hasSeqPropertyA
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {s : ℕ → ℝ} (hs : IsSeqWeight s) {c d : ℝ} (hc : 0 < c)
    (hlo : ∀ n : ℕ, c ≤ s n) (hhi : ∀ n : ℕ, s n ≤ d) (hsp : HasSeqPropertyA b s) :
    IsOmegaDisjointDemocratic b cardSetWeight := by
  obtain ⟨C, hC⟩ := (hasSeqPropertyA_iff b s).mp hsp
  have hC' := (hasSeqPropertyAWith_iff b s C).mp hC
  have hsupp0 : supp b (0 : X) = ∅ := by ext n; simp [mem_supp]
  have hd_pos : 0 < d := hc.trans_le ((hlo 0).trans (hhi 0))
  have hed1 := ed1_bounds hb
  have hed2 := ed2_bounds hb
  let c₂ : ℝ := basisUpperConst b
  let c₂s : ℝ := coordUpperConst b
  have hc₂0 : 0 ≤ c₂ := hed1.1.le.trans hed1.2.2
  let K : ℕ := Nat.ceil (d / c)
  have hK_ge : d / c ≤ (K : ℝ) := Nat.le_ceil (d / c)
  let C' : ℝ := max 1 (max (2 * (K : ℝ) * C) ((K : ℝ) * c₂ * c₂s))
  refine (isOmegaDisjointDemocratic_iff b cardSetWeight).mpr ⟨C',
    (isOmegaDisjointDemocraticWith_iff b cardSetWeight C').mpr
      ⟨le_max_left 1 _, fun A B hAB hdisj ↦ ?_⟩⟩
  rw [cardSetWeight_coe_finset, cardSetWeight_coe_finset, Nat.cast_le] at hAB
  by_cases hB : B.Nonempty
  · by_cases hBK : K ≤ B.card
    · have hMB : d ≤ seqWeightSum s B := by
        calc d = (d / c) * c := by field_simp
          _ ≤ (K : ℝ) * c := mul_le_mul_of_nonneg_right hK_ge hc.le
          _ ≤ (B.card : ℝ) * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hBK) hc.le
          _ = ∑ _ ∈ B, c := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ B, s n := Finset.sum_le_sum fun n _ ↦ hlo n
          _ = seqWeightSum s B := (seqWeightSum_def s B).symm
      have hM_pos : 0 < seqWeightSum s B := hd_pos.trans_le hMB
      have hA_elem : ∀ n ∈ A, s n ≤ seqWeightSum s B := fun n _ ↦ (hhi n).trans hMB
      have hA_sum : 2 * seqWeightSum s A ≤ ((2 * K : ℕ) : ℝ) * seqWeightSum s B := by
        have hA_up : seqWeightSum s A ≤ (A.card : ℝ) * d := by
          rw [seqWeightSum_def]
          exact (Finset.sum_le_sum fun n _ ↦ hhi n).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
        have hB_lo : (B.card : ℝ) * c ≤ seqWeightSum s B := by
          rw [seqWeightSum_def]
          exact (Finset.sum_le_sum fun n _ ↦ hlo n).trans_eq'
            (by rw [Finset.sum_const, nsmul_eq_mul])
        have hAB_r : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hAB
        have hle_KM : seqWeightSum s A ≤ (K : ℝ) * seqWeightSum s B := by
          calc seqWeightSum s A ≤ (A.card : ℝ) * d := hA_up
            _ ≤ (B.card : ℝ) * d := mul_le_mul_of_nonneg_right hAB_r hd_pos.le
            _ = (B.card : ℝ) * ((d / c) * c) := by field_simp
            _ ≤ (B.card : ℝ) * ((K : ℝ) * c) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_ge hc.le)
                  (Nat.cast_nonneg B.card)
            _ = (K : ℝ) * ((B.card : ℝ) * c) := by ring
            _ ≤ (K : ℝ) * seqWeightSum s B := mul_le_mul_of_nonneg_left hB_lo (Nat.cast_nonneg K)
        rw [Nat.cast_mul, Nat.cast_two]
        linarith
      obtain ⟨L, hL_len, hL_prop, hL_sum⟩ :=
        finset_partition_of_seqWeightSum_le (Y := X) hs hM_pos (2 * K) A hA_elem hA_sum
      have hind_eq : indicatorVec b A = (L.map fun P ↦ indicatorVec b P).sum := by
        simp only [indicatorVec_def]
        exact (hL_sum (fun n ↦ b n)).symm
      have hpiece_le : ∀ P ∈ L, ‖indicatorVec b P‖ ≤ C * ‖indicatorVec b B‖ := by
        intro P hP
        obtain ⟨hPA, hPw⟩ := hL_prop P hP
        have hdisjPB : Disjoint P B := hdisj.mono_left hPA
        have hdisj0 : AreDisjointWithSupp b P B (0 : X) :=
          (areDisjointWithSupp_iff b P B 0).mpr
            ⟨hdisjPB, by rw [hsupp0]; exact Set.disjoint_empty _,
              by rw [hsupp0]; exact Set.disjoint_empty _⟩
        simpa only [zero_add, signedIndicatorVec_const_one] using
          hC'.2 0 P B (fun _ ↦ 1) (fun _ ↦ 1) (by simp) hPw hdisj0
            isSignSeq_const_one isSignSeq_const_one
      calc ‖indicatorVec b A‖ = ‖(L.map fun P ↦ indicatorVec b P).sum‖ := by rw [hind_eq]
        _ ≤ (L.map fun P ↦ ‖indicatorVec b P‖).sum := norm_list_map_sum_le L _
        _ ≤ (L.length : ℝ) * (C * ‖indicatorVec b B‖) :=
            list_map_sum_le_length_mul L (fun P ↦ ‖indicatorVec b P‖) hpiece_le
        _ ≤ ((2 * K : ℕ) : ℝ) * (C * ‖indicatorVec b B‖) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hL_len)
              (mul_nonneg (zero_le_one.trans hC'.1) (norm_nonneg _))
        _ = (2 * (K : ℝ) * C) * ‖indicatorVec b B‖ := by
            rw [Nat.cast_mul, Nat.cast_two]; ring
        _ ≤ C' * ‖indicatorVec b B‖ :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _))
              (norm_nonneg _)
    · have hBK' : B.card ≤ K := by omega
      have hA_norm : ‖indicatorVec b A‖ ≤ (K : ℝ) * c₂ := by
        rw [indicatorVec_def]
        calc ‖∑ n ∈ A, b n‖ ≤ ∑ n ∈ A, ‖b n‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ A, c₂ := Finset.sum_le_sum fun n _ ↦ (hed1.2.1 n).2
          _ = (A.card : ℝ) * c₂ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℝ) * c₂ := mul_le_mul_of_nonneg_right (by exact_mod_cast hAB.trans hBK') hc₂0
      obtain ⟨j, hjB⟩ := hB
      have hj_coord : b.coord j (indicatorVec b B) = 1 := by
        rw [indicatorVec_def, map_sum, Finset.sum_eq_single j]
        · simp [b.ortho]
        · intro i _ hne; simp [b.ortho, hne.symm]
        · intro hnot; exact False.elim (hnot hjB)
      have hB_low : 1 ≤ c₂s * ‖indicatorVec b B‖ := by
        calc (1 : ℝ) = ‖b.coord j (indicatorVec b B)‖ := by rw [hj_coord, norm_one]
          _ ≤ ‖b.coord j‖ * ‖indicatorVec b B‖ := (b.coord j).le_opNorm _
          _ ≤ c₂s * ‖indicatorVec b B‖ :=
              mul_le_mul_of_nonneg_right (hed2.2.1 j).2 (norm_nonneg _)
      calc ‖indicatorVec b A‖ ≤ (K : ℝ) * c₂ := hA_norm
        _ = ((K : ℝ) * c₂) * 1 := (mul_one _).symm
        _ ≤ ((K : ℝ) * c₂) * (c₂s * ‖indicatorVec b B‖) :=
            mul_le_mul_of_nonneg_left hB_low (mul_nonneg (Nat.cast_nonneg K) hc₂0)
        _ = ((K : ℝ) * c₂ * c₂s) * ‖indicatorVec b B‖ := by ring
        _ ≤ C' * ‖indicatorVec b B‖ :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right 1 _))
              (norm_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty] at hAB
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hAB), indicatorVec_empty, norm_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (norm_nonneg _)

/-- `[K, Proposition 4.5]`: if `0 < c ≤ s n ≤ d` for all `n`, then
`IsOmegaConservative b (ofSeqWeight s)` implies `IsConservative b`. -/
theorem isConservative_of_isOmegaConservative_bdd
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {s : ℕ → ℝ} (hs : IsSeqWeight s) {c d : ℝ} (hc : 0 < c)
    (hlo : ∀ n : ℕ, c ≤ s n) (hhi : ∀ n : ℕ, s n ≤ d)
    (hcons : IsOmegaConservative b (ofSeqWeight s)) :
    IsConservative b := by
  have hs' := (isSeqWeight_iff s).mp hs
  obtain ⟨C, hC⟩ := (isOmegaConservative_iff b (ofSeqWeight s)).mp hcons
  have hC' := (isOmegaConservativeWith_iff b (ofSeqWeight s) C).mp hC
  have hd_pos : 0 < d := hc.trans_le ((hlo 0).trans (hhi 0))
  have hed1 := ed1_bounds hb
  have hed2 := ed2_bounds hb
  let c₂ : ℝ := basisUpperConst b
  let c₂s : ℝ := coordUpperConst b
  have hc₂0 : 0 ≤ c₂ := hed1.1.le.trans hed1.2.2
  let K : ℕ := Nat.ceil (d / c)
  have hK_ge : d / c ≤ (K : ℝ) := Nat.le_ceil (d / c)
  let C' : ℝ := max 1 (max (2 * (K : ℝ) * C) ((K : ℝ) * c₂ * c₂s))
  refine (isConservative_iff b).mpr
    ⟨C', (isConservativeWith_iff b C').mpr ⟨le_max_left 1 _, fun A B hAB hlt ↦ ?_⟩⟩
  by_cases hB : B.Nonempty
  · by_cases hBK : K ≤ B.card
    · have hMB : d ≤ seqWeightSum s B := by
        calc d = (d / c) * c := by field_simp
          _ ≤ (K : ℝ) * c := mul_le_mul_of_nonneg_right hK_ge hc.le
          _ ≤ (B.card : ℝ) * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hBK) hc.le
          _ = ∑ _ ∈ B, c := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ B, s n := Finset.sum_le_sum fun n _ ↦ hlo n
          _ = seqWeightSum s B := (seqWeightSum_def s B).symm
      have hM_pos : 0 < seqWeightSum s B := hd_pos.trans_le hMB
      have hA_elem : ∀ n ∈ A, s n ≤ seqWeightSum s B := fun n _ ↦ (hhi n).trans hMB
      have hA_sum : 2 * seqWeightSum s A ≤ ((2 * K : ℕ) : ℝ) * seqWeightSum s B := by
        have hA_up : seqWeightSum s A ≤ (A.card : ℝ) * d := by
          rw [seqWeightSum_def]
          exact (Finset.sum_le_sum fun n _ ↦ hhi n).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
        have hB_lo : (B.card : ℝ) * c ≤ seqWeightSum s B := by
          rw [seqWeightSum_def]
          exact (Finset.sum_le_sum fun n _ ↦ hlo n).trans_eq'
            (by rw [Finset.sum_const, nsmul_eq_mul])
        have hAB_r : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hAB
        have hle_KM : seqWeightSum s A ≤ (K : ℝ) * seqWeightSum s B := by
          calc seqWeightSum s A ≤ (A.card : ℝ) * d := hA_up
            _ ≤ (B.card : ℝ) * d := mul_le_mul_of_nonneg_right hAB_r hd_pos.le
            _ = (B.card : ℝ) * ((d / c) * c) := by field_simp
            _ ≤ (B.card : ℝ) * ((K : ℝ) * c) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_ge hc.le)
                  (Nat.cast_nonneg B.card)
            _ = (K : ℝ) * ((B.card : ℝ) * c) := by ring
            _ ≤ (K : ℝ) * seqWeightSum s B := mul_le_mul_of_nonneg_left hB_lo (Nat.cast_nonneg K)
        rw [Nat.cast_mul, Nat.cast_two]
        linarith
      obtain ⟨L, hL_len, hL_prop, hL_sum⟩ :=
        finset_partition_of_seqWeightSum_le (Y := X) hs hM_pos (2 * K) A hA_elem hA_sum
      have hind_eq : indicatorVec b A = (L.map fun P ↦ indicatorVec b P).sum := by
        simp only [indicatorVec_def]
        exact (hL_sum (fun n ↦ b n)).symm
      have hpiece_le : ∀ P ∈ L, ‖indicatorVec b P‖ ≤ C * ‖indicatorVec b B‖ := by
        intro P hP
        obtain ⟨hPA, hPw⟩ := hL_prop P hP
        have hltPB : GreedyBasis.FinsetLt P B := (GreedyBasis.finsetLt_iff P B).mpr fun x hx y hy ↦
          (GreedyBasis.finsetLt_iff A B).mp hlt x (hPA hx) y hy
        have hωw : ofSeqWeight s (↑P : Set ℕ) ≤ ofSeqWeight s (↑B : Set ℕ) := by
          rw [ofSeqWeight_coe_finset s P (fun n _ ↦ (hs' n).le),
            ofSeqWeight_coe_finset s B (fun n _ ↦ (hs' n).le),
            ENNReal.ofReal_le_ofReal_iff (seqWeightSum_nonneg hs B)]
          exact hPw
        exact hC'.2 P B hltPB hωw
      calc ‖indicatorVec b A‖ = ‖(L.map fun P ↦ indicatorVec b P).sum‖ := by rw [hind_eq]
        _ ≤ (L.map fun P ↦ ‖indicatorVec b P‖).sum := norm_list_map_sum_le L _
        _ ≤ (L.length : ℝ) * (C * ‖indicatorVec b B‖) :=
            list_map_sum_le_length_mul L (fun P ↦ ‖indicatorVec b P‖) hpiece_le
        _ ≤ ((2 * K : ℕ) : ℝ) * (C * ‖indicatorVec b B‖) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hL_len)
              (mul_nonneg (zero_le_one.trans hC'.1) (norm_nonneg _))
        _ = (2 * (K : ℝ) * C) * ‖indicatorVec b B‖ := by
            rw [Nat.cast_mul, Nat.cast_two]; ring
        _ ≤ C' * ‖indicatorVec b B‖ :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _))
              (norm_nonneg _)
    · have hBK' : B.card ≤ K := by omega
      have hA_norm : ‖indicatorVec b A‖ ≤ (K : ℝ) * c₂ := by
        rw [indicatorVec_def]
        calc ‖∑ n ∈ A, b n‖ ≤ ∑ n ∈ A, ‖b n‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ A, c₂ := Finset.sum_le_sum fun n _ ↦ (hed1.2.1 n).2
          _ = (A.card : ℝ) * c₂ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℝ) * c₂ := mul_le_mul_of_nonneg_right (by exact_mod_cast hAB.trans hBK') hc₂0
      obtain ⟨j, hjB⟩ := hB
      have hj_coord : b.coord j (indicatorVec b B) = 1 := by
        rw [indicatorVec_def, map_sum, Finset.sum_eq_single j]
        · simp [b.ortho]
        · intro i _ hne; simp [b.ortho, hne.symm]
        · intro hnot; exact False.elim (hnot hjB)
      have hB_low : 1 ≤ c₂s * ‖indicatorVec b B‖ := by
        calc (1 : ℝ) = ‖b.coord j (indicatorVec b B)‖ := by rw [hj_coord, norm_one]
          _ ≤ ‖b.coord j‖ * ‖indicatorVec b B‖ := (b.coord j).le_opNorm _
          _ ≤ c₂s * ‖indicatorVec b B‖ :=
              mul_le_mul_of_nonneg_right (hed2.2.1 j).2 (norm_nonneg _)
      calc ‖indicatorVec b A‖ ≤ (K : ℝ) * c₂ := hA_norm
        _ = ((K : ℝ) * c₂) * 1 := (mul_one _).symm
        _ ≤ ((K : ℝ) * c₂) * (c₂s * ‖indicatorVec b B‖) :=
            mul_le_mul_of_nonneg_left hB_low (mul_nonneg (Nat.cast_nonneg _) hc₂0)
        _ = ((K : ℝ) * c₂ * c₂s) * ‖indicatorVec b B‖ := by ring
        _ ≤ C' * ‖indicatorVec b B‖ :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right 1 _))
              (norm_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty] at hAB
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hAB), indicatorVec_empty, norm_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (norm_nonneg _)

/-- `[BDKOW, Proposition 3.10]` / `[K, Proposition 4.1]`: if `b` is quasi-greedy,
`IsOmegaConservative b (ofSeqWeight s)`, and `¬ BddAbove (Set.range s)`, then `b` is equivalent
to the canonical basis of `c₀`. -/
theorem isEquivalentToC0_of_isOmegaConservative_not_bddAbove
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    (hq : IsQuasiGreedy b) {s : ℕ → ℝ} (hs : IsSeqWeight s)
    (hunb : ¬ BddAbove (Set.range s))
    (hcons : IsOmegaConservative b (ofSeqWeight s)) :
    IsEquivalentToC0 b := by
  have hs' := (isSeqWeight_iff s).mp hs
  obtain ⟨C_ℓ, hCl⟩ := (isQuasiGreedy_iff b).mp hq
  have hCl' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hCl
  obtain ⟨C, hC⟩ := (isOmegaConservative_iff b (ofSeqWeight s)).mp hcons
  have hC' := (isOmegaConservativeWith_iff b (ofSeqWeight s) C).mp hC
  have hed1 := ed1_bounds hb
  let c₂ : ℝ := basisUpperConst b
  have hc₂0 : 0 ≤ c₂ := hed1.1.le.trans hed1.2.2
  have hC0 : 0 ≤ C := zero_le_one.trans hC'.1
  have hCl0 : 0 ≤ C_ℓ := zero_le_one.trans hCl'.1
  refine isEquivalentToC0_of_bounded_signedIndicator b hb (C := 8 * C_ℓ * (C * c₂))
    (by positivity) fun F ε hε ↦ ?_
  let M : ℕ := F.sup id + 1
  have hMne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  let prefixMax : ℝ := ((Finset.range M).image s).max' (Finset.image_nonempty.mpr hMne)
  let B : ℝ := max (seqWeightSum s F) prefixMax
  obtain ⟨y, hy, hygt⟩ := not_bddAbove_iff.mp hunb B
  obtain ⟨N, rfl⟩ := hy
  have hMN : M ≤ N := by
    by_contra hlt
    have hmem : s N ∈ (Finset.range M).image s :=
      Finset.mem_image_of_mem s (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
    have hle : s N ≤ B := (Finset.le_max' _ _ hmem).trans (le_max_right _ _)
    linarith
  have hlt : GreedyBasis.FinsetLt F {N} := (GreedyBasis.finsetLt_iff F {N}).mpr fun x hx y hy ↦ by
    rw [Finset.mem_singleton.mp hy]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)) hMN
  have hw : ofSeqWeight s (↑F : Set ℕ) ≤ ofSeqWeight s (↑({N} : Finset ℕ) : Set ℕ) := by
    rw [ofSeqWeight_coe_finset s F (fun n _ ↦ (hs' n).le),
      ofSeqWeight_coe_finset s {N} (fun n _ ↦ (hs' n).le),
      ENNReal.ofReal_le_ofReal_iff (seqWeightSum_nonneg hs {N})]
    conv_rhs => rw [seqWeightSum_def, Finset.sum_singleton]
    exact (le_max_left _ _).trans hygt.le
  have hF_ind : ‖indicatorVec b F‖ ≤ C * c₂ := by
    calc ‖indicatorVec b F‖ ≤ C * ‖indicatorVec b {N}‖ := hC'.2 F {N} hlt hw
      _ = C * ‖b N‖ := by rw [indicatorVec_def, Finset.sum_singleton]
      _ ≤ C * c₂ := mul_le_mul_of_nonneg_left (hed1.2.1 N).2 hC0
  have hF_signed : ‖signedIndicatorVec b ε F‖ ≤ 8 * C_ℓ * ‖indicatorVec b F‖ := by
    simpa only [signedIndicatorVec_const_one] using
      norm_signedIndicator_le_eight_mul_quasiGreedy b hCl F hε isSignSeq_const_one
  exact hF_signed.trans (mul_le_mul_of_nonneg_left hF_ind (by positivity))

private lemma geom_half_sum_lt_one (F : Finset ℕ) :
    ∑ k ∈ F, (1 / 2 : ℝ) ^ (k + 1) < 1 := by
  let M : ℕ := F.sup id + 1
  have hFM : F ⊆ Finset.range M := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hk) (Nat.lt_succ_self _))
  have hsub : ∑ k ∈ F, (1 / 2 : ℝ) ^ (k + 1) ≤ ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hFM fun _ _ _ ↦ by positivity
  have hrange : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ M := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hpow : 0 < (1 / 2 : ℝ) ^ M := by positivity
  linarith

/-- `[BDKOW, Proposition 3.10]`: if `b` is quasi-greedy, satisfies `HasSeqPropertyA b s`, and
`⨅ n, s n = 0`, then `b` has a subsequence equivalent to the canonical basis of `c₀`. -/
theorem hasSubseqEquivalentToC0_of_hasSeqPropertyA_iInf_zero
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    (hq : IsQuasiGreedy b) {s : ℕ → ℝ} (hs : IsSeqWeight s)
    (hinf : ⨅ n : ℕ, s n = 0) (hsp : HasSeqPropertyA b s) :
    HasSubseqEquivalentToC0 b := by
  classical
  have hs' := (isSeqWeight_iff s).mp hs
  obtain ⟨C_ℓ, hCl⟩ := (isQuasiGreedy_iff b).mp hq
  have hCl' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hCl
  obtain ⟨C, hC⟩ := (hasSeqPropertyA_iff b s).mp hsp
  have hC' := (hasSeqPropertyAWith_iff b s C).mp hC
  have hsupp0 : supp b (0 : X) = ∅ := by ext n; simp [mem_supp]
  have hex : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ n : ℕ, N ≤ n ∧ s n < ε := by
    intro N ε hε
    let δ : ℝ := if hN : N = 0 then ε
      else min ε ((Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN) s)
    have hδ : 0 < δ := by
      dsimp only [δ]
      split_ifs with hN
      · exact hε
      · refine lt_min hε ?_
        rw [Finset.lt_inf'_iff]
        intro j _
        exact hs' j
    have hnot : ¬ ∀ n : ℕ, δ ≤ s n := fun hall ↦ by
      have hle : δ ≤ ⨅ n : ℕ, s n := le_ciInf hall
      linarith
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    have hNn : N ≤ n := by
      by_contra hlt
      have hnN : n < N := lt_of_not_ge hlt
      have hNne : N ≠ 0 := by omega
      have hle_j : δ ≤ s n := by
        dsimp only [δ]
        rw [dite_eq_right hNne]
        exact (_root_.min_le_right _ _).trans (Finset.inf'_le s (Finset.mem_range.mpr hnN))
      linarith
    exact ⟨n, hNn, by
      dsimp only [δ] at hn
      split_ifs at hn with hN
      · exact hn
      · exact hn.trans_le (_root_.min_le_left _ _)⟩
  let u : ℕ → ℕ := Nat.rec
    (Classical.choose (hex 1 (s 0 * (1 / 2 : ℝ) ^ 1) (mul_pos (hs' 0) (by positivity))))
    fun k uk ↦
      Classical.choose (hex (uk + 1) (s 0 * (1 / 2 : ℝ) ^ (k + 2))
        (mul_pos (hs' 0) (by positivity)))
  have hu_step : ∀ k : ℕ, u k < u (k + 1) := fun k ↦ by
    have hsp' := Classical.choose_spec
      (hex (u k + 1) (s 0 * (1 / 2 : ℝ) ^ (k + 2)) (mul_pos (hs' 0) (by positivity)))
    exact hsp'.1
  have hu : StrictMono u := strictMono_nat_of_lt_succ hu_step
  have hu_pos : ∀ k : ℕ, 1 ≤ u k := fun k ↦ by
    have h0 : 1 ≤ u 0 := (Classical.choose_spec
      (hex 1 (s 0 * (1 / 2 : ℝ) ^ 1) (mul_pos (hs' 0) (by positivity)))).1
    exact h0.trans (hu.monotone (Nat.zero_le k))
  have hu_wt : ∀ k : ℕ, s (u k) ≤ s 0 * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    cases k with
    | zero =>
      exact (Classical.choose_spec
        (hex 1 (s 0 * (1 / 2 : ℝ) ^ 1) (mul_pos (hs' 0) (by positivity)))).2.le
    | succ k =>
      exact (Classical.choose_spec
        (hex (u k + 1) (s 0 * (1 / 2 : ℝ) ^ (k + 2)) (mul_pos (hs' 0) (by positivity)))).2.le
  let subSpan := (Submodule.span 𝕜 (Set.range fun i ↦ b (u i))).topologicalClosure
  have : CompleteSpace subSpan := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hsub_semi : (b.subsequence u hu).IsSeminormalized := isSeminormalized_subsequence hb u hu
  have hC0 : 0 ≤ C := zero_le_one.trans hC'.1
  have hCl0 : 0 ≤ C_ℓ := zero_le_one.trans hCl'.1
  refine (hasSubseqEquivalentToC0_iff b).mpr ⟨u, hu,
    (isEquivalentToC0_iff (b.subsequence u hu)).mp
      (isEquivalentToC0_of_bounded_signedIndicator (b.subsequence u hu) hsub_semi
        (C := 8 * C_ℓ * (C * ‖b 0‖)) (by positivity) fun F ε hε ↦ ?_)⟩
  let ε' : ℕ → 𝕜 := Function.extend u ε (fun _ ↦ 1)
  have hε'_u : ∀ k : ℕ, ε' (u k) = ε k := fun k ↦
    hu.injective.extend_apply ε (fun _ ↦ 1) k
  have hε' : IsSignSeq ε' := (isSignSeq_iff ε').mpr fun n ↦ by
    by_cases h : ∃ k : ℕ, u k = n
    · obtain ⟨k, rfl⟩ := h
      rw [hε'_u k]
      exact (isSignSeq_iff ε).mp hε k
    · dsimp only [ε']
      rw [Function.extend_apply' _ _ _ h, norm_one]
  have hcoe_eq : ((signedIndicatorVec (b.subsequence u hu) ε F : subSpan) : X) =
      signedIndicatorVec b ε' (F.image u) := by
    rw [signedIndicatorVec_def, signedIndicatorVec_def, Submodule.coe_sum,
      Finset.sum_image (fun i _ j _ hij ↦ hu.injective hij)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, SchauderBasis.coe_subsequence_apply, hε'_u k]
  have hwt : seqWeightSum s (F.image u) ≤ seqWeightSum s {0} := by
    rw [seqWeightSum_def, seqWeightSum_def, Finset.sum_singleton,
      Finset.sum_image (fun i _ j _ hij ↦ hu.injective hij)]
    calc ∑ k ∈ F, s (u k)
        ≤ ∑ k ∈ F, s 0 * (1 / 2 : ℝ) ^ (k + 1) :=
          Finset.sum_le_sum fun k _ ↦ hu_wt k
      _ = s 0 * ∑ k ∈ F, (1 / 2 : ℝ) ^ (k + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ s 0 * 1 := mul_le_mul_of_nonneg_left (geom_half_sum_lt_one F).le (hs' 0).le
      _ = s 0 := mul_one _
  have hdisj : Disjoint (F.image u) {0} := Finset.disjoint_singleton_right.mpr fun h0 ↦ by
    obtain ⟨k, _, hk0⟩ := Finset.mem_image.mp h0
    have := hu_pos k
    omega
  have hdisj0 : AreDisjointWithSupp b (F.image u) {0} 0 :=
    (areDisjointWithSupp_iff b (F.image u) {0} 0).mpr
      ⟨hdisj, by rw [hsupp0]; exact Set.disjoint_empty _,
        by rw [hsupp0]; exact Set.disjoint_empty _⟩
  have hind_le : ‖indicatorVec b (F.image u)‖ ≤ C * ‖b 0‖ := by
    simpa only [zero_add, signedIndicatorVec_const_one, indicatorVec_def,
      Finset.sum_singleton] using
      hC'.2 0 (F.image u) {0} (fun _ ↦ 1) (fun _ ↦ 1) (by simp) hwt hdisj0
        isSignSeq_const_one isSignSeq_const_one
  have hsigned_le :
      ‖signedIndicatorVec b ε' (F.image u)‖ ≤ 8 * C_ℓ * ‖indicatorVec b (F.image u)‖ := by
    simpa only [signedIndicatorVec_const_one] using
      norm_signedIndicator_le_eight_mul_quasiGreedy b hCl (F.image u) hε' isSignSeq_const_one
  calc ‖signedIndicatorVec (b.subsequence u hu) ε F‖
      = ‖((signedIndicatorVec (b.subsequence u hu) ε F : subSpan) : X)‖ :=
          (Submodule.norm_coe _).symm
    _ = ‖signedIndicatorVec b ε' (F.image u)‖ := by rw [hcoe_eq]
    _ ≤ 8 * C_ℓ * ‖indicatorVec b (F.image u)‖ := hsigned_le
    _ ≤ 8 * C_ℓ * (C * ‖b 0‖) := mul_le_mul_of_nonneg_left hind_le (by positivity)

end SeqWeightTrichotomy

end Papers.arxiv_2205_06839
