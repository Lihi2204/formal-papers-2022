module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tirthankar Bhattacharyya, Sushil Singla,
   "Sequences of operator algebras converging to odd spheres in the quantum Gromov-Hausdorff
   distance", arXiv:2211.04321, https://arxiv.org/abs/2211.04321. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumGromovHausdorff
public import Papers.arxiv_2211_04321.BasisDecayLip
public import TauCeti.Analysis.CStarAlgebra.Ideal

import PaperLib.Analysis.OperatorSpace.CommutativeCompletelyPositive
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Compact Quantum Metric Spaces from Split Exact Sequences

Formalizes precompactness of `basisDecayLip`-balls for $p > 1$, the induced Lip-norm on any
split exact $C^*$-algebra extension $0 \to \mathscr{K}(\mathcal{H}) \to \mathcal{B} \to
\mathcal{A} \to 0$ with a unital positive linear splitting, and the general Remark 4.2 convergence
theorem in Rieffel's quantum Gromov-Hausdorff distance (`main.tex:125--130, 176`).

## Main declarations

* `Papers.«arxiv-2211.04321».totallyBounded_basisDecayLip_ball`: norm precompactness of
  `basisDecayLip` sublevel balls for $p > 1$.
* `Papers.«arxiv-2211.04321».splitExactCompactPart`,
  `Papers.«arxiv-2211.04321».splitExactLipSeminorm`,
  `Papers.«arxiv-2211.04321».isLipNorm_splitExactLipSeminorm`: Chakraborty-style Lip-norm on a
  split exact $C^*$-extension.
* `Papers.«arxiv-2211.04321».remark4_2_splitExact_cqms_tendsto_qgh`: Remark 4.2 (`main.tex:176`)
  convergence of split exact sequences of separable-Hilbert compact extensions in
  `quantumGromovHausdorffDist`.

## Source correspondence

Formalizes `arXiv:2211.04321v2` (`main.tex`):
* Compact quantum metric space structure on $\mathscr{K}(\mathcal{H})$ and split exact sequences
  (`main.tex:125--130`).
* Remark 4.2 (`main.tex:176`): general split exact sequence CQMS convergence in $\mathrm{dist}_q$.

## Formalization notes

All declarations in this module depend only on standard Lean axioms. See `ToeplitzCQMS.lean` and
`Papers/arxiv-2211.04321/README.md` (`## Formalization Notes`) for the disproof and repair of
the real-entry restriction at `main.tex:126`.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_04321

open Complex ContinuousLinearMap Filter Finset Function InnerProductSpace Metric Set
  TopologicalSpace
open scoped BigOperators CStarAlgebra ENNReal InnerProductSpace NNReal Topology

/-- Every `basisDecayLip`-ball `{K | basisDecayLip f e p K ≤ R}` with `1 < p` is totally bounded
in operator norm. -/
theorem totallyBounded_basisDecayLip_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ)
    (e : HilbertBasis ι ℂ H) {p : ℝ} (hp : 1 < p) (R : ℝ≥0) :
    TotallyBounded {K : H →L[ℂ] H | basisDecayLip f e p K ≤ (R : ℝ≥0∞)} := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hlim : Tendsto
      (fun N : ℕ ↦ (R : ℝ) * ∑' m : ℕ, (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_tsum_tail_rpow_inv hp).const_mul (R : ℝ)
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
  let S : Finset ι := basisCutoffFinset f N
  let φ : (↥S × ↥S → ℂ) → (H →L[ℂ] H) := fun M ↦
    ∑ i : ↥S, ∑ j : ↥S, M (i, j) • InnerProductSpace.rankOne ℂ (e j.1) (e i.1)
  have hφ_cont : Continuous φ :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply (i, j)).smul continuous_const)
  have : FiniteDimensional ℂ (↥S × ↥S → ℂ) := inferInstance
  have : ProperSpace (↥S × ↥S → ℂ) := FiniteDimensional.proper ℂ _
  have hcpct : IsCompact (φ '' closedBall (0 : ↥S × ↥S → ℂ) (R : ℝ)) :=
    (isCompact_closedBall (0 : ↥S × ↥S → ℂ) (R : ℝ)).image hφ_cont
  obtain ⟨t, ht_fin, hcov⟩ := Metric.totallyBounded_iff.mp hcpct.totallyBounded (ε / 2)
    (by positivity)
  refine ⟨t, ht_fin, fun K hK ↦ ?_⟩
  let M : ↥S × ↥S → ℂ := fun q ↦ ⟪e q.2.1, K (e q.1.1)⟫_ℂ
  have hM_mem : M ∈ closedBall (0 : ↥S × ↥S → ℂ) (R : ℝ) := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg R.coe_nonneg]
    intro q
    dsimp [M]
    rw [norm_inner_symm (e q.2.1) (K (e q.1.1))]
    have hbase : (1 : ℝ) ≤ (f q.1.1 : ℝ) + (f q.2.1 : ℝ) + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (f q.1.1), Nat.cast_nonneg (α := ℝ) (f q.2.1)]
    have hw : (1 : ℝ) ≤ ((f q.1.1 : ℝ) + (f q.2.1 : ℝ) + 2) ^ p :=
      Real.one_le_rpow hbase (by linarith)
    have hle : ((f q.1.1 : ℝ) + (f q.2.1 : ℝ) + 2) ^ p * ‖⟪K (e q.1.1), e q.2.1⟫_ℂ‖ ≤ (R : ℝ) :=
      (basisDecayLip_le_iff f e p K R).mp hK q.1.1 q.2.1
    calc ‖⟪K (e q.1.1), e q.2.1⟫_ℂ‖
        = 1 * ‖⟪K (e q.1.1), e q.2.1⟫_ℂ‖ := (one_mul _).symm
      _ ≤ ((f q.1.1 : ℝ) + (f q.2.1 : ℝ) + 2) ^ p * ‖⟪K (e q.1.1), e q.2.1⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ ≤ (R : ℝ) := hle
  have hφM : φ M = basisFinProj e S * K * basisFinProj e S := by
    rw [basisFinProj_comp_eq_sum_rankOne]
    dsimp only [φ, M]
    have hin (i : ↥S) : (∑ j : ↥S, ⟪e j.1, K (e i.1)⟫_ℂ •
        InnerProductSpace.rankOne ℂ (e j.1) (e i.1)) =
        ∑ j ∈ S, ⟪e j, K (e i.1)⟫_ℂ • InnerProductSpace.rankOne ℂ (e j) (e i.1) :=
      Finset.sum_coe_sort S
        (fun j ↦ ⟪e j, K (e i.1)⟫_ℂ • InnerProductSpace.rankOne ℂ (e j) (e i.1))
    simp_rw [hin]
    exact Finset.sum_coe_sort S
      (fun i ↦ ∑ j ∈ S, ⟪e j, K (e i)⟫_ℂ • InnerProductSpace.rankOne ℂ (e j) (e i))
  obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp (hcov ⟨M, hM_mem, rfl⟩)
  have hfin_lt : basisDecayLip f e p K < ⊤ := lt_of_le_of_lt hK ENNReal.coe_lt_top
  have htoReal : (basisDecayLip f e p K).toReal ≤ (R : ℝ) := by
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hK
  have htail : dist K (φ M) < ε / 2 := by
    rw [dist_eq_norm, hφM]
    have hbd := norm_sub_basisFinProj_le_basisDecayLip_mul_tsum f e hp hfin_lt N
    have hsum_nn : 0 ≤ ∑' m : ℕ, (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹ :=
      tsum_nonneg fun _ ↦ by positivity
    calc ‖K - basisFinProj e S * K * basisFinProj e S‖
        ≤ (basisDecayLip f e p K).toReal * ∑' m : ℕ, (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹ := hbd
      _ ≤ (R : ℝ) * ∑' m : ℕ, (((m : ℝ) + (N : ℝ) + 2) ^ p)⁻¹ :=
          mul_le_mul_of_nonneg_right htoReal hsum_nn
      _ < ε / 2 := hN
  refine Set.mem_iUnion₂.mpr ⟨y, hy_mem, mem_ball.mpr ?_⟩
  exact (dist_triangle K (φ M) y).trans_lt (by linarith [mem_ball.mp hy_ball])

private lemma positiveLinearMap_map_star {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (σ : A →ₚ[ℂ] B) (a : A) : σ (star a) = star (σ a) := by
  have hdecomp : star a = (realPart a : A) - Complex.I • (imaginaryPart a : A) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart a]
    rw [star_add, star_smul, Complex.star_def, Complex.conj_I, (realPart a).prop.star_eq,
      (imaginaryPart a).prop.star_eq, neg_smul, sub_eq_add_neg]
  have hstar : star (σ a) = σ (realPart a : A) - Complex.I • σ (imaginaryPart a : A) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart a]
    rw [map_add, map_smul, star_add, star_smul, Complex.star_def, Complex.conj_I,
      ((realPart a).prop.map σ).star_eq, ((imaginaryPart a).prop.map σ).star_eq, neg_smul,
      sub_eq_add_neg]
  rw [hdecomp, hstar, map_sub, map_smul]

/-- The compact operator component `k_b ∈ 𝒦(H)` extracted from `b - σ (π b)` in a split exact
sequence `0 → 𝒦(H) → B → A → 0`. -/
def splitExactCompactPart {H A B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [PartialOrder B]
    (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hπσ : ∀ a : A, π (σ a) = a)
    (hker : ∀ b : B, π b = 0 → b ∈ Set.range i)
    (b : B) : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra :=
  Classical.choose (hker (b - σ (π b)) (by rw [map_sub, hπσ, sub_self]))

theorem map_splitExactCompactPart {H A B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [PartialOrder B]
    (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hπσ : ∀ a : A, π (σ a) = a)
    (hker : ∀ b : B, π b = 0 → b ∈ Set.range i) (b : B) :
    i (splitExactCompactPart π σ i hπσ hker b) = b - σ (π b) :=
  Classical.choose_spec (hker (b - σ (π b)) (by rw [map_sub, hπσ, sub_self]))

theorem splitExactCompactPart_zero {H A B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [PartialOrder B]
    (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i) (hπσ : ∀ a : A, π (σ a) = a)
    (hker : ∀ b : B, π b = 0 → b ∈ Set.range i) :
    splitExactCompactPart π σ i hπσ hker 0 = 0 := by
  apply hi_inj
  rw [map_splitExactCompactPart, map_zero, map_zero, sub_zero, map_zero]

theorem splitExactCompactPart_add {H A B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [PartialOrder B]
    (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i) (hπσ : ∀ a : A, π (σ a) = a)
    (hker : ∀ b : B, π b = 0 → b ∈ Set.range i) (b₁ b₂ : B) :
    splitExactCompactPart π σ i hπσ hker (b₁ + b₂) =
      splitExactCompactPart π σ i hπσ hker b₁ + splitExactCompactPart π σ i hπσ hker b₂ := by
  apply hi_inj
  rw [map_add, map_splitExactCompactPart, map_splitExactCompactPart, map_splitExactCompactPart,
    map_add, map_add]
  abel

theorem splitExactCompactPart_smul {H A B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [PartialOrder B]
    (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i) (hπσ : ∀ a : A, π (σ a) = a)
    (hker : ∀ b : B, π b = 0 → b ∈ Set.range i) (c : ℂ) (b : B) :
    splitExactCompactPart π σ i hπσ hker (c • b) =
      c • splitExactCompactPart π σ i hπσ hker b := by
  apply hi_inj
  rw [map_smul, map_splitExactCompactPart, map_splitExactCompactPart, map_smul, map_smul,
    smul_sub]

theorem splitExactCompactPart_star {H A B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i) (hπσ : ∀ a : A, π (σ a) = a)
    (hker : ∀ b : B, π b = 0 → b ∈ Set.range i) (b : B) :
    splitExactCompactPart π σ i hπσ hker (star b) =
      star (splitExactCompactPart π σ i hπσ hker b) := by
  apply hi_inj
  rw [map_star, map_splitExactCompactPart, map_splitExactCompactPart, map_star,
    positiveLinearMap_map_star σ (π b), star_sub]

theorem splitExactCompactPart_splitting {H A B : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [PartialOrder B]
    (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i) (hπσ : ∀ a : A, π (σ a) = a)
    (hker : ∀ b : B, π b = 0 → b ∈ Set.range i) (a : A) :
    splitExactCompactPart π σ i hπσ hker (σ a) = 0 := by
  apply hi_inj
  rw [map_splitExactCompactPart, hπσ, sub_self, map_zero]

theorem splitExactCompactPart_compact {H A B : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [PartialOrder B]
    (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i) (hi_ker : ∀ k, π (i k) = 0)
    (hπσ : ∀ a : A, π (σ a) = a) (hker : ∀ b : B, π b = 0 → b ∈ Set.range i)
    (k : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra) :
    splitExactCompactPart π σ i hπσ hker (i k) = k := by
  apply hi_inj
  rw [map_splitExactCompactPart, hi_ker, map_zero, sub_zero]

/-- Chakraborty-style `ExtendedLipSeminorm` on `B` induced by a split exact sequence
`0 → 𝒦(H) → B → A → 0`: `L(b) = basisDecayLip f e p k_b + L_A (π b)`. -/
def splitExactLipSeminorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ) (e : HilbertBasis ι ℂ H) (p : ℝ)
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (L_A : CStarAlgebra.ExtendedLipSeminorm A) (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i)
    (hπσ : ∀ a : A, π (σ a) = a)
    (hker : ∀ b : B, π b = 0 → b ∈ Set.range i) :
    CStarAlgebra.ExtendedLipSeminorm B where
  toFun b := basisDecayLip f e p (splitExactCompactPart π σ i hπσ hker b : H →L[ℂ] H) + L_A (π b)
  map_zero' := by
    rw [splitExactCompactPart_zero π σ i hi_inj hπσ hker, ZeroMemClass.coe_zero,
      (basisDecayLip f e p).map_zero, _root_.map_zero π, L_A.map_zero, add_zero]
  map_add_le' b₁ b₂ := by
    rw [splitExactCompactPart_add π σ i hi_inj hπσ hker, NonUnitalStarSubalgebra.coe_add,
      _root_.map_add π]
    have hk := (basisDecayLip f e p).map_add_le
      (splitExactCompactPart π σ i hπσ hker b₁ : H →L[ℂ] H)
      (splitExactCompactPart π σ i hπσ hker b₂ : H →L[ℂ] H)
    have ha := L_A.map_add_le (π b₁) (π b₂)
    calc basisDecayLip f e p ((splitExactCompactPart π σ i hπσ hker b₁ : H →L[ℂ] H) +
            (splitExactCompactPart π σ i hπσ hker b₂ : H →L[ℂ] H)) + L_A (π b₁ + π b₂)
        ≤ (basisDecayLip f e p (splitExactCompactPart π σ i hπσ hker b₁ : H →L[ℂ] H) +
            basisDecayLip f e p (splitExactCompactPart π σ i hπσ hker b₂ : H →L[ℂ] H)) +
            (L_A (π b₁) + L_A (π b₂)) := add_le_add hk ha
      _ = (basisDecayLip f e p (splitExactCompactPart π σ i hπσ hker b₁ : H →L[ℂ] H) +
            L_A (π b₁)) +
            (basisDecayLip f e p (splitExactCompactPart π σ i hπσ hker b₂ : H →L[ℂ] H) +
            L_A (π b₂)) := by ring
  map_smul_eq_mul' c b := by
    rw [splitExactCompactPart_smul π σ i hi_inj hπσ hker, _root_.map_smul π]
    change basisDecayLip f e p (c • (splitExactCompactPart π σ i hπσ hker b : H →L[ℂ] H)) +
        L_A (c • π b) = _
    rw [(basisDecayLip f e p).map_smul, L_A.map_smul, mul_add]
  map_star' b := by
    rw [splitExactCompactPart_star π σ i hi_inj hπσ hker, StarMemClass.coe_star,
      StarHomClass.map_star π, (basisDecayLip f e p).map_star, L_A.map_star]

@[simp, grind =]
theorem splitExactLipSeminorm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ) (e : HilbertBasis ι ℂ H) (p : ℝ)
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (L_A : CStarAlgebra.ExtendedLipSeminorm A) (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i)
    (hπσ : ∀ a : A, π (σ a) = a) (hker : ∀ b : B, π b = 0 → b ∈ Set.range i) (b : B) :
    splitExactLipSeminorm f e p L_A π σ i hi_inj hπσ hker b =
      basisDecayLip f e p (splitExactCompactPart π σ i hπσ hker b : H →L[ℂ] H) + L_A (π b) := by
  rfl

theorem splitExactLipSeminorm_splitting {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ) (e : HilbertBasis ι ℂ H)
    (p : ℝ) {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (L_A : CStarAlgebra.ExtendedLipSeminorm A) (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i)
    (hπσ : ∀ a : A, π (σ a) = a) (hker : ∀ b : B, π b = 0 → b ∈ Set.range i) (a : A) :
    splitExactLipSeminorm f e p L_A π σ i hi_inj hπσ hker (σ a) = L_A a := by
  rw [splitExactLipSeminorm_apply, splitExactCompactPart_splitting π σ i hi_inj hπσ hker,
    ZeroMemClass.coe_zero, (basisDecayLip f e p).map_zero, zero_add, hπσ]

theorem le_splitExactLipSeminorm_quotient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ) (e : HilbertBasis ι ℂ H)
    (p : ℝ) {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (L_A : CStarAlgebra.ExtendedLipSeminorm A) (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i)
    (hπσ : ∀ a : A, π (σ a) = a) (hker : ∀ b : B, π b = 0 → b ∈ Set.range i) (b : B) :
    L_A (π b) ≤ splitExactLipSeminorm f e p L_A π σ i hi_inj hπσ hker b :=
  le_add_self

theorem norm_sub_splitting_le_splitExactLipSeminorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ) (e : HilbertBasis ι ℂ H)
    {p : ℝ} (hp : 1 < p) {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (L_A : CStarAlgebra.ExtendedLipSeminorm A) (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i)
    (hπσ : ∀ a : A, π (σ a) = a) (hker : ∀ b : B, π b = 0 → b ∈ Set.range i)
    {b : B} (hb : splitExactLipSeminorm f e p L_A π σ i hi_inj hπσ hker b < ⊤) :
    ‖b - σ (π b)‖ ≤
      (splitExactLipSeminorm f e p L_A π σ i hi_inj hπσ hker b).toReal *
        ∑' m : ℕ, (((m : ℝ) + 2) ^ p)⁻¹ := by
  let k := splitExactCompactPart π σ i hπσ hker b
  have hk_lt : basisDecayLip f e p (k : H →L[ℂ] H) < ⊤ :=
    lt_of_le_of_lt (le_self_add (a := basisDecayLip f e p (k : H →L[ℂ] H)) (b := L_A (π b))) hb
  have hnorm_eq : ‖b - σ (π b)‖ = ‖(k : H →L[ℂ] H)‖ := by
    rw [← map_splitExactCompactPart π σ i hπσ hker b]
    exact (NonUnitalStarAlgHom.isometry i hi_inj).norm_map_of_map_zero (map_zero i) k
  have hschur := norm_le_basisDecayLip_mul_tsum f e hp hk_lt
  have hle_real : (basisDecayLip f e p (k : H →L[ℂ] H)).toReal ≤
      (splitExactLipSeminorm f e p L_A π σ i hi_inj hπσ hker b).toReal :=
    ENNReal.toReal_mono hb.ne le_self_add
  have hsum_nn : 0 ≤ ∑' m : ℕ, (((m : ℝ) + 2) ^ p)⁻¹ := tsum_nonneg fun _ ↦ by positivity
  rw [hnorm_eq]
  exact hschur.trans (mul_le_mul_of_nonneg_right hle_real hsum_nn)

/-- For `1 < p`, `splitExactLipSeminorm` is a genuine Lip-norm (induces a compact quantum metric
space structure on `B`). -/
theorem isLipNorm_splitExactLipSeminorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (f : ι ↪ ℕ) (e : HilbertBasis ι ℂ H)
    {p : ℝ} (hp : 1 < p) {A B : Type*} [Nontrivial A] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {L_A : CStarAlgebra.ExtendedLipSeminorm A} (hLA : L_A.IsLipNorm)
    (π : B →⋆ₐ[ℂ] A) (σ : A →ₚ[ℂ] B) (hσ_one : σ 1 = 1)
    (i : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B)
    (hi_inj : Function.Injective i) (hi_ker : ∀ k, π (i k) = 0)
    (hπσ : ∀ a : A, π (σ a) = a) (hker : ∀ b : B, π b = 0 → b ∈ Set.range i) :
    (splitExactLipSeminorm f e p L_A π σ i hi_inj hπσ hker).IsLipNorm := by
  have : Nontrivial B :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (by simpa using congrArg π h : (0 : A) = 1)⟩⟩
  let L := splitExactLipSeminorm f e p L_A π σ i hi_inj hπσ hker
  have h1 : L.VanishesOnScalars := by
    rw [CStarAlgebra.ExtendedLipSeminorm.vanishesOnScalars_iff]
    dsimp [L]
    rw [← hσ_one, splitExactLipSeminorm_splitting]
    exact (CStarAlgebra.ExtendedLipSeminorm.vanishesOnScalars_iff).mp hLA.vanishesOnScalars
  have hdense : Dense (L.lipschitzSubmodule : Set B) := by
    rw [Metric.dense_iff]
    intro b ε hε
    obtain ⟨a, ha_dist, ha_mem⟩ :=
      Metric.dense_iff.mp hLA.dense_lipschitzSubmodule (π b) (ε / 4) (by positivity)
    let k := splitExactCompactPart π σ i hπσ hker b
    have hk_cpct : IsCompactOperator (k : H →L[ℂ] H) :=
      mem_compactTwoSidedIdeal_iff.mp ((TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mp k.2)
    obtain ⟨S, hS⟩ := exists_norm_sub_basisFinProj_lt e hk_cpct (by positivity : 0 < ε / 2)
    let kS_op : H →L[ℂ] H := basisFinProj e S * (k : H →L[ℂ] H) * basisFinProj e S
    have hkS_mem : kS_op ∈ (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra :=
      (TwoSidedIdeal.mem_toNonUnitalStarSubalgebra _).mpr
        ((compactTwoSidedIdeal ℂ H).mul_mem_right _ _
          ((compactTwoSidedIdeal ℂ H).mul_mem_right _ _
            (basisFinProj_mem_compactTwoSidedIdeal e S)))
    let kS : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra := ⟨kS_op, hkS_mem⟩
    let b' : B := σ a + i kS
    have hπb' : π b' = a := by
      rw [map_add, hπσ, hi_ker, add_zero]
    have hk_b' : splitExactCompactPart π σ i hπσ hker b' = kS := by
      apply hi_inj
      rw [map_splitExactCompactPart, hπb']
      dsimp [b']; abel
    have hb'_mem : b' ∈ L.lipschitzSubmodule := by
      rw [CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff]
      dsimp [L]
      rw [splitExactLipSeminorm_apply, hk_b', hπb']
      refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
      · exact basisDecayLip_basisFinProj_lt_top f e p S (k : H →L[ℂ] H)
      · exact CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff.mp ha_mem
    have hσ_norm : ‖σ a - σ (π b)‖ < ε / 2 := by
      rw [← map_sub]
      have hle := PositiveLinearMap.norm_apply_le_two_mul σ (a - π b)
      rw [hσ_one, norm_one, mul_one] at hle
      have hdist_norm : ‖a - π b‖ < ε / 4 := by
        simpa [dist_eq_norm] using mem_ball.mp ha_dist
      linarith
    have hi_norm : ‖i kS - i k‖ < ε / 2 := by
      rw [← dist_eq_norm, (NonUnitalStarAlgHom.isometry i hi_inj).dist_eq kS k, dist_eq_norm]
      change ‖kS_op - (k : H →L[ℂ] H)‖ < ε / 2
      rwa [norm_sub_rev]
    refine ⟨b', ?_, hb'_mem⟩
    have hdiff : b' - b = (σ a - σ (π b)) + (i kS - i k) := by
      have hb_eq : b = σ (π b) + i k := by
        rw [map_splitExactCompactPart]; abel
      conv_lhs => rhs; rw [hb_eq]
      dsimp [b']; abel
    rw [mem_ball, dist_eq_norm, hdiff]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hσ_norm hi_norm).trans_eq (add_halves ε))
  obtain ⟨ψ, hψ⟩ := TauCeti.stateSpace_nonempty (A := A)
  let μ : WeakDual ℂ B := TauCeti.pullbackFunctional B π ψ
  have hμ : μ ∈ TauCeti.stateSpace B := TauCeti.mapsTo_pullbackFunctional_stateSpace π hψ
  have htb : TotallyBounded (L.centeredSelfAdjointUnitBall μ) := by
    let S₁ : Set B := σ '' L_A.centeredSelfAdjointUnitBall ψ
    let S₂_sub : Set (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra :=
      {K | basisDecayLip f e p (K : H →L[ℂ] H) ≤ 1}
    let S₂ : Set B := i '' S₂_sub
    let Ssum : Set B := {x | ∃ u ∈ S₁, ∃ v ∈ S₂, x = u + v}
    have hS₁ : TotallyBounded S₁ := by
      have htbA : TotallyBounded (L_A.centeredSelfAdjointUnitBall ψ) :=
        CStarAlgebra.ExtendedLipSeminorm.totallyBounded_of_isCompactQuantumMetric L_A
          hLA.isCompactQuantumMetric hψ
      have hσ_lip : LipschitzWith 2 σ := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        have hle := PositiveLinearMap.norm_apply_le_two_mul σ (x - y)
        rw [hσ_one, norm_one, mul_one] at hle
        simpa using hle
      exact htbA.image hσ_lip.uniformContinuous
    have hS₂ : TotallyBounded S₂ := by
      have htb_op : TotallyBounded {T : H →L[ℂ] H | basisDecayLip f e p T ≤ (1 : ℝ≥0)} :=
        totallyBounded_basisDecayLip_ball f e hp 1
      have hsub_tb : TotallyBounded S₂_sub := by
        have himg : ((↑) : (compactTwoSidedIdeal ℂ H).toNonUnitalStarSubalgebra → H →L[ℂ] H) ''
            S₂_sub ⊆ {T : H →L[ℂ] H | basisDecayLip f e p T ≤ (1 : ℝ≥0)} := by
          rintro _ ⟨K, hK, rfl⟩; exact hK
        exact (totallyBounded_image_iff isometry_subtype_coe.isUniformInducing).mp
          (htb_op.subset himg)
      exact hsub_tb.image (NonUnitalStarAlgHom.isometry i hi_inj).uniformContinuous
    have hSsum : TotallyBounded Ssum := by
      rw [Metric.totallyBounded_iff]
      intro ε hε
      obtain ⟨t₁, ht₁, hcov₁⟩ := Metric.totallyBounded_iff.mp hS₁ (ε / 2) (by positivity)
      obtain ⟨t₂, ht₂, hcov₂⟩ := Metric.totallyBounded_iff.mp hS₂ (ε / 2) (by positivity)
      refine ⟨(fun q : B × B ↦ q.1 + q.2) '' (t₁ ×ˢ t₂), (ht₁.prod ht₂).image _, ?_⟩
      rintro x ⟨u, hu, v, hv, rfl⟩
      obtain ⟨y₁, hy₁, hdy₁⟩ := Set.mem_iUnion₂.mp (hcov₁ hu)
      obtain ⟨y₂, hy₂, hdy₂⟩ := Set.mem_iUnion₂.mp (hcov₂ hv)
      refine Set.mem_iUnion₂.mpr ⟨y₁ + y₂, ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, rfl⟩, mem_ball.mpr ?_⟩
      have h1 : ‖u - y₁‖ < ε / 2 := by simpa [dist_eq_norm] using mem_ball.mp hdy₁
      have h2 : ‖v - y₂‖ < ε / 2 := by simpa [dist_eq_norm] using mem_ball.mp hdy₂
      calc dist (u + v) (y₁ + y₂) = ‖(u - y₁) + (v - y₂)‖ := by rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖u - y₁‖ + ‖v - y₂‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    refine hSsum.subset ?_
    rintro x ⟨b, ⟨hb_sa, hb_le⟩, rfl⟩
    refine ⟨σ (π b - ψ (π b) • 1), ⟨π b - ψ (π b) • 1, ⟨π b, ⟨hb_sa.map π, ?_⟩, rfl⟩, rfl⟩,
      i (splitExactCompactPart π σ i hπσ hker b),
      ⟨splitExactCompactPart π σ i hπσ hker b, ?_, rfl⟩, ?_⟩
    · exact le_trans le_add_self hb_le
    · exact le_trans le_self_add hb_le
    · rw [map_sub, map_smul, hσ_one]
      have hμb : μ b = ψ (π b) := TauCeti.pullbackFunctional_apply π ψ b
      dsimp only
      rw [hμb, map_splitExactCompactPart]
      abel
  exact CStarAlgebra.ExtendedLipSeminorm.IsLipNorm.of_totallyBounded h1 hdense htb

private lemma exists_countable_hilbertBasis.{u} (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] :
    ∃ (ι : Type u) (_ : Countable ι) (_ : ι ↪ ℕ), Nonempty (HilbertBasis ι ℂ H) := by
  classical
  obtain ⟨w, e, he⟩ := exists_hilbertBasis ℂ H
  let s : w → Set H := fun x ↦ Metric.ball x.1 (1 / 2)
  have hdisj : (Set.univ : Set w).PairwiseDisjoint s := by
    intro x _ y _ hxy
    refine Metric.ball_disjoint_ball ?_
    have hnorm_sq : ‖x.1 - y.1‖ ^ 2 = 2 := by
      have hxeq : x.1 = e x := (congrFun he x).symm
      have hyeq : y.1 = e y := (congrFun he y).symm
      rw [norm_sub_sq (𝕜 := ℂ), hxeq, hyeq]
      have hortho : ⟪e x, e y⟫_ℂ = 0 :=
        (orthonormal_iff_ite.mp e.orthonormal x y).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h hxy)
      rw [e.orthonormal.norm_eq_one x, e.orthonormal.norm_eq_one y, hortho]
      norm_num
    have h1_lt : 1 < ‖x.1 - y.1‖ := by nlinarith [norm_nonneg (x.1 - y.1)]
    have hhalf : (1 / 2 : ℝ) + 1 / 2 ≤ dist x.1 y.1 := by
      rw [dist_eq_norm]; linarith
    exact hhalf
  have hcnt_univ : (Set.univ : Set w).Countable :=
    hdisj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  have : Countable w := Set.countable_univ_iff.mp hcnt_univ
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat w
  exact ⟨w, inferInstance, ⟨f, hf⟩, ⟨e⟩⟩

/-- **Remark 4.2** (`main.tex:176`): given any CQMS $(\mathcal{A}, L_{\mathcal{A}})$ and a
sequence of split exact $C^*$-extensions
$0 \to \mathscr{K}(\mathcal{H}_n) \xrightarrow{i_n} \mathcal{B}_n \xrightarrow{\pi_n}
\mathcal{A} \to 0$ with separable Hilbert spaces $\mathcal{H}_n$ and unital positive linear
splittings $\sigma_n$, the induced Lip-norms $L_n$ converge to $(\mathcal{A}, L_{\mathcal{A}})$ in
Rieffel's quantum Gromov-Hausdorff distance. -/
theorem remark4_2_splitExact_cqms_tendsto_qgh {A : Type*} [Nontrivial A] [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {L_A : CStarAlgebra.ExtendedLipSeminorm A}
    (hLA : L_A.IsLipNorm)
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    [∀ n, CompleteSpace (H n)] [∀ n, SeparableSpace (H n)]
    {B : ℕ → Type*} [∀ n, CStarAlgebra (B n)] [∀ n, PartialOrder (B n)]
    [∀ n, StarOrderedRing (B n)]
    (π : ∀ n, B n →⋆ₐ[ℂ] A) (σ : ∀ n, A →ₚ[ℂ] B n) (hσ_one : ∀ n, σ n 1 = 1)
    (i : ∀ n, (compactTwoSidedIdeal ℂ (H n)).toNonUnitalStarSubalgebra →⋆ₙₐ[ℂ] B n)
    (hi_inj : ∀ n, Function.Injective (i n))
    (hi_ker : ∀ n k, π n (i n k) = 0)
    (hπσ : ∀ n (a : A), π n (σ n a) = a)
    (hker : ∀ n (b : B n), π n b = 0 → b ∈ Set.range (i n)) :
    ∃ L : ∀ n, CStarAlgebra.ExtendedLipSeminorm (B n),
      (∀ n, (L n).IsLipNorm) ∧
      Tendsto (fun n ↦ CStarAlgebra.quantumGromovHausdorffDist (L n) L_A) atTop (𝓝 0) := by
  have hbasis (n : ℕ) := exists_countable_hilbertBasis (H n)
  choose ι _ f he using hbasis
  let e : ∀ n, HilbertBasis (ι n) ℂ (H n) := fun n ↦ Classical.choice (he n)
  let L : ∀ n, CStarAlgebra.ExtendedLipSeminorm (B n) := fun n ↦
    splitExactLipSeminorm (f n) (e n) ((n : ℝ) + 2) L_A (π n) (σ n) (i n) (hi_inj n)
      (hπσ n) (hker n)
  have hL_lip (n : ℕ) : (L n).IsLipNorm :=
    isLipNorm_splitExactLipSeminorm (f n) (e n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hLA
      (π n) (σ n) (hσ_one n) (i n) (hi_inj n) (hi_ker n) (hπσ n) (hker n)
  let γ : ℕ → ℝ := fun n ↦ ∑' m : ℕ, (((m : ℝ) + 2) ^ ((n : ℝ) + 2))⁻¹
  have hγ_pos (n : ℕ) : 0 < γ n := by
    have hp : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsum := summable_add_two_rpow_inv hp
    have hterm0 : (0 : ℝ) < ((((0 : ℕ) : ℝ) + 2) ^ ((n : ℝ) + 2))⁻¹ := by positivity
    have hle := hsum.le_tsum 0 (fun _ _ ↦ by positivity)
    simpa [γ] using lt_of_lt_of_le hterm0 hle
  have hqgh_le (n : ℕ) : CStarAlgebra.quantumGromovHausdorffDist (L n) L_A ≤ 2 * γ n := by
    have : Nontrivial (B n) :=
      ⟨⟨0, 1, fun h ↦ zero_ne_one (by simpa using congrArg (π n) h : (0 : A) = 1)⟩⟩
    exact CStarAlgebra.quantumGromovHausdorffDist_le_of_splitting (hL_lip n) hLA (π n) (σ n)
      (hσ_one n) (hπσ n)
      (fun b ↦ le_splitExactLipSeminorm_quotient (f n) (e n) ((n : ℝ) + 2) L_A (π n) (σ n)
        (i n) (hi_inj n) (hπσ n) (hker n) b)
      (fun a ↦ by
        rw [splitExactLipSeminorm_splitting (f n) (e n) ((n : ℝ) + 2) L_A (π n) (σ n)
          (i n) (hi_inj n) (hπσ n) (hker n) a])
      (hγ_pos n)
      (fun b hb ↦ (norm_sub_splitting_le_splitExactLipSeminorm (f n) (e n)
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) L_A (π n) (σ n) (i n) (hi_inj n)
        (hπσ n) (hker n) hb).trans_eq (mul_comm _ _))
  let C : ℝ := ∑' m : ℕ, (((m : ℝ) + 2) ^ (2 : ℝ))⁻¹
  have hC_sum : Summable (fun m : ℕ ↦ (((m : ℝ) + 2) ^ (2 : ℝ))⁻¹) :=
    summable_add_two_rpow_inv (by norm_num)
  have hγ_le (n : ℕ) : γ n ≤ ((2 : ℝ)⁻¹) ^ n * C := by
    have hp : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsum := summable_add_two_rpow_inv hp
    have hterm (m : ℕ) : (((m : ℝ) + 2) ^ ((n : ℝ) + 2))⁻¹ ≤
        ((2 : ℝ)⁻¹) ^ n * (((m : ℝ) + 2) ^ (2 : ℝ))⁻¹ := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpow_n : (2 : ℝ) ^ (n : ℝ) ≤ ((m : ℝ) + 2) ^ (n : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hm2 (Nat.cast_nonneg n)
      have hadd : ((m : ℝ) + 2) ^ ((n : ℝ) + 2) =
          ((m : ℝ) + 2) ^ (n : ℝ) * ((m : ℝ) + 2) ^ (2 : ℝ) :=
        Real.rpow_add (by positivity) (n : ℝ) 2
      rw [hadd, mul_inv, Real.rpow_natCast]
      have hinv : (((m : ℝ) + 2) ^ n)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
        inv_anti₀ (by positivity) (by simpa [Real.rpow_natCast] using hpow_n)
      rw [← inv_pow 2 n] at hinv
      exact mul_le_mul_of_nonneg_right hinv (by positivity)
    calc γ n ≤ ∑' m : ℕ, ((2 : ℝ)⁻¹) ^ n * (((m : ℝ) + 2) ^ (2 : ℝ))⁻¹ :=
          hsum.tsum_le_tsum hterm (hC_sum.mul_left _)
      _ = ((2 : ℝ)⁻¹) ^ n * C := tsum_mul_left
  have hγ_tendsto : Tendsto γ atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hγ_pos n).le) hγ_le ?_
    have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hpow.mul_const C
  refine ⟨L, hL_lip, ?_⟩
  refine squeeze_zero
    (fun n ↦ by
      rw [CStarAlgebra.quantumGromovHausdorffDist_def]
      exact ENNReal.toReal_nonneg)
    hqgh_le ?_
  simpa using hγ_tendsto.const_mul 2

end Papers.arxiv_2211_04321
