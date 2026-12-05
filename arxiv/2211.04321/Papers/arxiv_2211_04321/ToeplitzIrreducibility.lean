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

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Papers.arxiv_2211_04321.ToeplitzOperators

import PaperLib.Analysis.CStarAlgebra.Calkin
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.VonNeumannAlgebra.Lattice

/-!
# Irreducibility of $\mathcal{T}_\alpha$, Unitary Equivalence Modulo Compacts, and Compact Inclusion

Establishes the three core operator-theoretic ingredients for the structure of the Toeplitz
$C^*$-algebra $\mathcal{T}_\alpha \subseteq \mathcal{B}(\mathcal{H}_\alpha)$ ($d \ge 1$,
$\alpha \ge d$):
1. Unitary equivalence modulo compacts: $U_\alpha^* T_{\varphi, d} U_\alpha - T_{\varphi, \alpha}
   \in \mathscr{K}(\mathcal{H}_\alpha)$ for every $\varphi \in C(\overline{B}^{2d}, \mathbb{C})$.
2. Irreducibility: $\mathcal{T}_\alpha$ acts irreducibly on $\mathcal{H}_\alpha$.
3. Inclusion of compacts: every compact operator $K \in \mathscr{K}(\mathcal{H}_\alpha)$ belongs to
   $\mathcal{T}_\alpha$.

## Main declarations

* `Papers.«arxiv-2211.04321».isCompactOperator_bergmanUnitaryConj_sub`:
  $U_\alpha^* T_{\varphi, d} U_\alpha - T_{\varphi, \alpha} \in \mathscr{K}(\mathcal{H}_\alpha)$.
* `Papers.«arxiv-2211.04321».isIrreducible_toeplitzAlgebra`: irreducibility of
  $\mathcal{T}_\alpha$ on $\mathcal{H}_\alpha$.
* `Papers.«arxiv-2211.04321».rankOne_bergmanHilbertBasis_mem_toeplitzAlgebra`:
  $|e_{k, \alpha}\rangle\langle e_{l, \alpha}| \in \mathcal{T}_\alpha$.
* `Papers.«arxiv-2211.04321».exists_finset_proj_sub_mul_lt`,
  `Papers.«arxiv-2211.04321».mem_toeplitzAlgebra_of_isCompactOperator`:
  $\mathscr{K}(\mathcal{H}_\alpha) \subseteq \mathcal{T}_\alpha$.

## Source correspondence

Formalizes the first half of the proof of Theorem `\label{2}` (`main.tex:122`) for all integer
$n \ge d$ and real $\alpha \ge d$ (Remark 4.3, `main.tex:178`).

## Formalization notes

None. All declarations in this module depend only on standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_04321

open Complex ContinuousLinearMap Filter Finset Function MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology

/-! ### 1. Spectral Order on $\mathcal{T}_\alpha$ -/

/-- Spectral partial order on the Toeplitz $C^*$-algebra $\mathcal{T}_\alpha$. -/
scoped instance instPartialOrderToeplitzAlgebra {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) : PartialOrder (toeplitzAlgebra hd hdα) :=
  CStarAlgebra.spectralOrder (toeplitzAlgebra hd hdα)

/-- Spectral `StarOrderedRing` structure on the Toeplitz $C^*$-algebra $\mathcal{T}_\alpha$. -/
scoped instance instStarOrderedRingToeplitzAlgebra {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) : StarOrderedRing (toeplitzAlgebra hd hdα) :=
  CStarAlgebra.spectralOrderedRing (toeplitzAlgebra hd hdα)

/-! ### 2. Unitary Equivalence Modulo Compacts (`main.tex:122`) -/

private lemma norm_sq_sum_of_pairwise_inner_eq_zero {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (s : Finset ι) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih, sq, sq, sq]
      have hperp : ⟪v i, ∑ j ∈ s, v j⟫_ℂ = 0 := by
        rw [inner_sum (𝕜 := ℂ)]
        exact Finset.sum_eq_zero fun j hj ↦ hv (ne_of_mem_of_not_mem hj hi).symm
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ hperp

private lemma opNorm_le_of_hilbertBasis_shift {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) {S : H →L[ℂ] H}
    {u : ι → ℂ} {σ : ι → ι} (hS : ∀ i, S (b i) = u i • b (σ i))
    (hσ : Set.InjOn σ {i | u i ≠ 0}) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i, ‖u i‖ ≤ C) :
    ‖S‖ ≤ C := by
  classical
  have hpair : Pairwise fun i j ↦ ⟪S (b i), S (b j)⟫_ℂ = 0 := fun i j hij ↦ by
    dsimp only; rw [hS i, hS j, inner_smul_left, inner_smul_right]
    by_cases hui : u i = 0
    · simp [hui]
    · by_cases huj : u j = 0
      · simp [huj]
      · rw [b.orthonormal.2 (hσ.ne hui huj hij), mul_zero, mul_zero]
  refine S.opNorm_le_bound hC fun x ↦ ?_
  have hsum : Tendsto (fun s : Finset ι ↦ ‖S (∑ i ∈ s, b.repr x i • b i)‖) atTop (𝓝 ‖S x‖) := by
    have hrep := b.hasSum_repr x
    rw [HasSum, SummationFilter.unconditional_filter] at hrep
    exact ((S.continuous.tendsto x).comp hrep).norm
  refine le_of_tendsto hsum (Eventually.of_forall fun s ↦ ?_)
  have hSx_eq : S (∑ i ∈ s, b.repr x i • b i) = ∑ i ∈ s, ⟪b i, x⟫_ℂ • S (b i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, b.repr_apply_apply]
  have hnorm_sq :
      ‖∑ i ∈ s, ⟪b i, x⟫_ℂ • S (b i)‖ ^ 2 = ∑ i ∈ s, ‖⟪b i, x⟫_ℂ • S (b i)‖ ^ 2 :=
    norm_sq_sum_of_pairwise_inner_eq_zero
      (fun i j hij ↦ by dsimp only; rw [inner_smul_left, inner_smul_right, hpair hij, mul_zero,
        mul_zero]) s
  have hle_sq : ‖S (∑ i ∈ s, b.repr x i • b i)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hSx_eq, hnorm_sq]
    calc ∑ i ∈ s, ‖⟪b i, x⟫_ℂ • S (b i)‖ ^ 2
        = ∑ i ∈ s, ‖⟪b i, x⟫_ℂ‖ ^ 2 * ‖u i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, hS i, norm_smul, b.orthonormal.1 (σ i), mul_one, mul_pow]
      _ ≤ ∑ i ∈ s, ‖⟪b i, x⟫_ℂ‖ ^ 2 * C ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu i) 2)
              (sq_nonneg _)
      _ = (∑ i ∈ s, ‖⟪b i, x⟫_ℂ‖ ^ 2) * C ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ ‖x‖ ^ 2 * C ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg C)
            exact ((b.hasSum_norm_sq_inner x).summable.sum_le_tsum s
              (fun _ _ ↦ sq_nonneg _)).trans_eq (b.tsum_norm_sq_inner x)
      _ = (C * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp hle_sq

private lemma hasFiniteRange_rankOne_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u v : H) :
    ((InnerProductSpace.rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  have hfactor : ((InnerProductSpace.rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      (toSpanSingleton ℂ u).toLinearMap ∘ₗ (innerSL ℂ v).toLinearMap := rfl
  rw [hfactor]
  exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _

private lemma isCompactOperator_of_hilbertBasis_shift {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    {w : ι → ℂ} {σ : ι → ι} (hT : ∀ i, T (b i) = w i • b (σ i))
    (hσ : Set.InjOn σ {i | w i ≠ 0}) (hw : Tendsto (fun i ↦ ‖w i‖) Filter.cofinite (𝓝 0)) :
    IsCompactOperator T := by
  classical
  rw [← mem_compactTwoSidedIdeal_iff, ← SetLike.mem_coe,
    ← (instIsClosedCompactTwoSidedIdeal (𝕜 := ℂ) (E := H)).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hfin : {i : ι | ¬ ‖w i‖ < ε / 2}.Finite := by
    have hev := hw.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun i hi hball ↦ hi (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)]
      using hball)
  let s : Finset ι := hfin.toFinset
  let R : H →L[ℂ] H := ∑ j ∈ s, w j • InnerProductSpace.rankOne ℂ (b (σ j)) (b j)
  have hR_mem : R ∈ (compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) := by
    change R ∈ (compactTwoSidedIdeal ℂ H).toSubmodule
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (w j)
      (mem_compactTwoSidedIdeal_iff.mpr
        (hasFiniteRange_rankOne_clm (b (σ j)) (b j)).isCompactOperator)
  let u : ι → ℂ := fun i ↦ if i ∈ s then 0 else w i
  have hTR : ∀ i, (T - R) (b i) = u i • b (σ i) := fun i ↦ by
    have hR_apply : R (b i) = if i ∈ s then w i • b (σ i) else 0 := by
      dsimp only [R]; rw [sum_apply]
      have hterm (j : ι) : (w j • InnerProductSpace.rankOne ℂ (b (σ j)) (b j)) (b i) =
          if j = i then w i • b (σ i) else 0 := by
        rw [smul_apply, InnerProductSpace.rankOne_apply]
        by_cases hji : j = i
        · subst hji; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
        · simp [hji, b.orthonormal.2 hji]
      simp_rw [hterm]
      exact Finset.sum_ite_eq' s i _
    rw [sub_apply, hT i, hR_apply]
    dsimp only [u]; split_ifs <;> simp
  have hσ_u : Set.InjOn σ {i | u i ≠ 0} := hσ.mono fun i hi ↦ by
    dsimp only [Set.mem_ofPred_eq, u] at hi
    by_cases his : i ∈ s
    · simp [his] at hi
    · simpa [his] using hi
  have hu_le : ∀ i, ‖u i‖ ≤ ε / 2 := fun i ↦ by
    dsimp only [u]; split_ifs with his
    · rw [norm_zero]; exact (half_pos hε).le
    · have hi' : ¬ ¬ ‖w i‖ < ε / 2 := fun h ↦ his (hfin.mem_toFinset.mpr h)
      exact (not_not.mp hi').le
  refine ⟨R, hR_mem, ?_⟩
  rw [dist_eq_norm]
  exact (opNorm_le_of_hilbertBasis_shift b hTR hσ_u (half_pos hε).le hu_le).trans_lt
    (half_lt_self hε)

private lemma tendsto_norm_cofinite_zero_of_bound {d : ℕ} {w : (Fin d → ℕ) → ℂ} {C : ℝ}
    (hw : ∀ k : Fin d → ℕ, ‖w k‖ ≤ C / ((∑ i : Fin d, (k i : ℝ)) + 1)) :
    Tendsto (fun k ↦ ‖w k‖) Filter.cofinite (𝓝 0) := by
  have hsum : Tendsto (fun k : Fin d → ℕ ↦ ∑ i : Fin d, k i) Filter.cofinite Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro N; rw [Filter.eventually_cofinite]
    refine (Finset.finite_toSet (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic N)).subset
      fun k hk ↦ ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Iic]
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (not_le.mp hk).le
  have hlim : Tendsto (fun m : ℕ ↦ C / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hw ?_
  simpa only [Function.comp_def, Nat.cast_sum] using hlim.comp hsum

private lemma isCompactOperator_bergmanUnitaryConj_coordSymbol {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (j : Fin d) :
    IsCompactOperator
      (bergmanUnitaryConj hd hdα (toeplitzOp hd le_rfl (coordSymbol d j)) -
        toeplitzOp hd hdα (coordSymbol d j)) := by
  let b := bergmanHilbertBasis hd hdα
  let w : (Fin d → ℕ) → ℂ := fun k ↦
    ((Real.sqrt (((k j : ℝ) + 1) / ((∑ i : Fin d, (k i : ℝ)) + (d : ℝ) + 1)) -
      Real.sqrt (((k j : ℝ) + 1) / ((∑ i : Fin d, (k i : ℝ)) + α + 1)) : ℝ) : ℂ)
  have hact : ∀ k,
      (bergmanUnitaryConj hd hdα (toeplitzOp hd le_rfl (coordSymbol d j)) -
        toeplitzOp hd hdα (coordSymbol d j)) (b k) = w k • b (k + Pi.single j 1) := fun k ↦ by
    rw [sub_apply, bergmanUnitaryConj_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change (bergmanUnitary hd hdα).symm
        (toeplitzOp hd le_rfl (coordSymbol d j) (bergmanUnitary hd hdα (b k))) -
      toeplitzOp hd hdα (coordSymbol d j) (b k) = w k • b (k + Pi.single j 1)
    rw [bergmanUnitary_basis, toeplitzOp_coordSymbol_basis hd le_rfl j k, map_smul,
      bergmanUnitary_symm_basis, toeplitzOp_coordSymbol_basis hd hdα j k, ← sub_smul]
    simp only [w, Complex.ofReal_sub]; rfl
  have hinj : Set.InjOn (fun k : Fin d → ℕ ↦ k + Pi.single j 1) {k | w k ≠ 0} :=
    fun k₁ _ k₂ _ h ↦ add_right_cancel h
  refine isCompactOperator_of_hilbertBasis_shift b hact hinj
    (tendsto_norm_cofinite_zero_of_bound (C := α - d) fun k ↦ ?_)
  set m : ℝ := ∑ i : Fin d, (k i : ℝ)
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hm_d_pos : 0 < m + (d : ℝ) + 1 := by linarith
  have hm_α_pos : 0 < m + α + 1 := by linarith
  have hkj_le : (k j : ℝ) + 1 ≤ m + 1 := by
    have := Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg (α := ℝ) (k i)) (Finset.mem_univ j)
    linarith
  have hm1_pos : 0 < m + 1 := by linarith
  rw [Complex.norm_real, Real.norm_eq_abs,
    Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
  have hsq_pos : 0 < Real.sqrt (m + (d : ℝ) + 1) := Real.sqrt_pos.mpr hm_d_pos
  have hsq_α_pos : 0 < Real.sqrt (m + α + 1) := Real.sqrt_pos.mpr hm_α_pos
  have hnonneg : 0 ≤ Real.sqrt ((k j : ℝ) + 1) / Real.sqrt (m + (d : ℝ) + 1) -
      Real.sqrt ((k j : ℝ) + 1) / Real.sqrt (m + α + 1) := by
    refine sub_nonneg.mpr (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hsq_pos ?_)
    exact Real.sqrt_le_sqrt (by linarith)
  rw [abs_of_nonneg hnonneg]
  have hdiff_sq :
      (Real.sqrt (m + α + 1) - Real.sqrt (m + (d : ℝ) + 1)) *
        (Real.sqrt (m + α + 1) + Real.sqrt (m + (d : ℝ) + 1)) = α - d := by
    have h1 := Real.mul_self_sqrt hm_α_pos.le
    have h2 := Real.mul_self_sqrt hm_d_pos.le
    nlinarith
  have hnum_le : Real.sqrt (m + α + 1) - Real.sqrt (m + (d : ℝ) + 1) ≤
      (α - d) / Real.sqrt (m + α + 1) := by
    rw [le_div_iff₀ hsq_α_pos]
    nlinarith [Real.sqrt_nonneg (m + (d : ℝ) + 1), Real.sqrt_nonneg (m + α + 1),
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith : m + (d : ℝ) + 1 ≤ m + α + 1))]
  have hsqrt_le : Real.sqrt ((k j : ℝ) + 1) ≤ Real.sqrt (m + 1) := Real.sqrt_le_sqrt hkj_le
  have hm1_le_d : Real.sqrt (m + 1) ≤ Real.sqrt (m + (d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdiv_le : Real.sqrt ((k j : ℝ) + 1) / Real.sqrt (m + (d : ℝ) + 1) ≤ 1 :=
    (div_le_one hsq_pos).mpr (hsqrt_le.trans hm1_le_d)
  have hm1_le_α : m + 1 ≤ m + α + 1 := by linarith
  calc Real.sqrt ((k j : ℝ) + 1) / Real.sqrt (m + (d : ℝ) + 1) -
        Real.sqrt ((k j : ℝ) + 1) / Real.sqrt (m + α + 1)
      = (Real.sqrt ((k j : ℝ) + 1) / Real.sqrt (m + (d : ℝ) + 1)) *
          ((Real.sqrt (m + α + 1) - Real.sqrt (m + (d : ℝ) + 1)) / Real.sqrt (m + α + 1)) := by
        field_simp [hsq_pos.ne', hsq_α_pos.ne']
    _ ≤ 1 * (((α - d) / Real.sqrt (m + α + 1)) / Real.sqrt (m + α + 1)) := by
        gcongr
        exact div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))) hsq_α_pos.le
    _ = (α - d) / (Real.sqrt (m + α + 1) * Real.sqrt (m + α + 1)) := by
        rw [one_mul, div_div]
    _ = (α - d) / (m + α + 1) := by rw [Real.mul_self_sqrt hm_α_pos.le]
    _ ≤ (α - d) / (m + 1) := by gcongr

private lemma sub_mem_twoSidedIdeal_star {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →L[ℂ] H}
    (h : A - B ∈ compactTwoSidedIdeal ℂ H) :
    star A - star B ∈ compactTwoSidedIdeal ℂ H := by
  have hc : IsCompactOperator (⇑(A - B)) := mem_compactTwoSidedIdeal_iff.mp h
  have hcs : IsCompactOperator (⇑(star (A - B))) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact hc.adjoint
  rw [← star_sub]
  exact mem_compactTwoSidedIdeal_iff.mpr hcs

private lemma twoSidedIdeal_mul_sub_mul {R : Type*} [Ring R] (I : TwoSidedIdeal R)
    {a₁ b₁ a₂ b₂ : R} (h1 : a₁ - b₁ ∈ I) (h2 : a₂ - b₂ ∈ I) :
    a₁ * a₂ - b₁ * b₂ ∈ I := by
  have heq : a₁ * a₂ - b₁ * b₂ = (a₁ - b₁) * a₂ + b₁ * (a₂ - b₂) := by noncomm_ring
  rw [heq]
  exact I.add_mem (I.mul_mem_right (a₁ - b₁) a₂ h1) (I.mul_mem_left b₁ (a₂ - b₂) h2)

private lemma twoSidedIdeal_pow_sub_pow {R : Type*} [Ring R] (I : TwoSidedIdeal R)
    {a b : R} (h : a - b ∈ I) (n : ℕ) :
    a ^ n - b ^ n ∈ I := by
  induction n with
  | zero => simp [I.zero_mem]
  | succ n ih => rw [pow_succ, pow_succ]; exact twoSidedIdeal_mul_sub_mul I ih h

private lemma twoSidedIdeal_list_map_prod_sub {α R : Type*} [Ring R] (I : TwoSidedIdeal R)
    (f g : α → R) :
    ∀ l : List α, (∀ x ∈ l, f x - g x ∈ I) → (l.map f).prod - (l.map g).prod ∈ I
  | [], _ => by simp [I.zero_mem]
  | x :: xs, h => by
      simp only [List.map_cons, List.prod_cons]
      exact twoSidedIdeal_mul_sub_mul I (h x List.mem_cons_self)
        (twoSidedIdeal_list_map_prod_sub I f g xs fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private lemma isCompactOperator_conj_sub_of_antiWick {d : ℕ}
    {H₀ H : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Uconj : (H₀ →L[ℂ] H₀) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hU_norm : ∀ A : H₀ →L[ℂ] H₀, ‖Uconj A‖ ≤ ‖A‖)
    (T₀ : C(closedUnitBall d, ℂ) →L[ℂ] (H₀ →L[ℂ] H₀))
    (hT₀_norm : ∀ ψ : C(closedUnitBall d, ℂ), ‖T₀ ψ‖ ≤ ‖ψ‖)
    (Tα : C(closedUnitBall d, ℂ) →L[ℂ] (H →L[ℂ] H))
    (hTα_norm : ∀ ψ : C(closedUnitBall d, ℂ), ‖Tα ψ‖ ≤ ‖ψ‖)
    (hgen : ∀ j : Fin d,
      IsCompactOperator (Uconj (T₀ (coordSymbol d j)) - Tα (coordSymbol d j)))
    (hAW₀ : ∀ a b : Fin d → ℕ,
      T₀ ((∏ i : Fin d, star (coordSymbol d i) ^ b i) *
          (∏ j : Fin d, coordSymbol d j ^ a j)) =
        (List.ofFn fun i : Fin d ↦ star (T₀ (coordSymbol d i)) ^ b i).prod *
          (List.ofFn fun j : Fin d ↦ T₀ (coordSymbol d j) ^ a j).prod)
    (hAWα : ∀ a b : Fin d → ℕ,
      Tα ((∏ i : Fin d, star (coordSymbol d i) ^ b i) *
          (∏ j : Fin d, coordSymbol d j ^ a j)) =
        (List.ofFn fun i : Fin d ↦ star (Tα (coordSymbol d i)) ^ b i).prod *
          (List.ofFn fun j : Fin d ↦ Tα (coordSymbol d j) ^ a j).prod)
    (φ : C(closedUnitBall d, ℂ)) :
    IsCompactOperator (Uconj (T₀ φ) - Tα φ) := by
  let I : TwoSidedIdeal (H →L[ℂ] H) := compactTwoSidedIdeal ℂ H
  let Φ_lm : C(closedUnitBall d, ℂ) →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun ψ ↦ Uconj (T₀ ψ) - Tα ψ
      map_add' := fun ψ₁ ψ₂ ↦ by rw [T₀.map_add, Tα.map_add, map_add Uconj]; abel
      map_smul' := fun c ψ ↦ by
        rw [T₀.map_smul, Tα.map_smul, map_smul Uconj, RingHom.id_apply, smul_sub] }
  let Φ : C(closedUnitBall d, ℂ) →L[ℂ] (H →L[ℂ] H) :=
    Φ_lm.mkContinuous 2 fun ψ ↦ by
      change ‖Uconj (T₀ ψ) - Tα ψ‖ ≤ 2 * ‖ψ‖
      calc ‖Uconj (T₀ ψ) - Tα ψ‖
          ≤ ‖Uconj (T₀ ψ)‖ + ‖Tα ψ‖ := norm_sub_le _ _
        _ ≤ ‖T₀ ψ‖ + ‖Tα ψ‖ := add_le_add (hU_norm (T₀ ψ)) le_rfl
        _ ≤ ‖ψ‖ + ‖ψ‖ := add_le_add (hT₀_norm ψ) (hTα_norm ψ)
        _ = 2 * ‖ψ‖ := by ring
  have hker_closed : IsClosed (Φ ⁻¹' (I : Set (H →L[ℂ] H))) :=
    (instIsClosedCompactTwoSidedIdeal (𝕜 := ℂ) (E := H)).preimage Φ.continuous
  have hsub : (coordStarSubalgebra d : Set C(closedUnitBall d, ℂ)) ⊆
      Φ ⁻¹' (I : Set (H →L[ℂ] H)) := by
    intro ψ hψ
    change ψ ∈ (coordStarSubalgebra d).toSubmodule at hψ
    rw [coordStarSubalgebra_toSubmodule_eq_span] at hψ
    change Φ ψ ∈ I
    refine Submodule.span_induction (p := fun g _ ↦ Φ g ∈ I) (fun g hg ↦ ?_)
      (by rw [Φ.map_zero]; exact I.zero_mem)
      (fun u v _ _ ihu ihv ↦ by rw [Φ.map_add]; exact I.add_mem ihu ihv)
      (fun c u _ ihu ↦ by
        rw [Φ.map_smul, Algebra.smul_def, Algebra.algebraMap_eq_smul_one]
        exact I.mul_mem_left (c • (1 : H →L[ℂ] H)) (Φ u) ihu) hψ
    obtain ⟨a, b, rfl⟩ := hg
    change Uconj (T₀ _) - Tα _ ∈ I
    rw [hAW₀ a b, hAWα a b, map_mul Uconj]
    have hU_prod {n : ℕ} (f : Fin n → (H₀ →L[ℂ] H₀)) :
        Uconj (List.ofFn f).prod = ((List.finRange n).map fun i ↦ Uconj (f i)).prod := by
      rw [List.ofFn_eq_map, map_list_prod Uconj, List.map_map]
      rfl
    rw [hU_prod, hU_prod, List.ofFn_eq_map, List.ofFn_eq_map]
    refine twoSidedIdeal_mul_sub_mul I
      (twoSidedIdeal_list_map_prod_sub I _ _ (List.finRange d) fun i _ ↦ ?_)
      (twoSidedIdeal_list_map_prod_sub I _ _ (List.finRange d) fun j _ ↦ ?_)
    · rw [map_pow Uconj, map_star Uconj]
      refine twoSidedIdeal_pow_sub_pow I (sub_mem_twoSidedIdeal_star ?_) (b i)
      exact mem_compactTwoSidedIdeal_iff.mpr (hgen i)
    · rw [map_pow Uconj]
      refine twoSidedIdeal_pow_sub_pow I ?_ (a j)
      exact mem_compactTwoSidedIdeal_iff.mpr (hgen j)
  have htop : φ ∈ ((coordStarSubalgebra d).topologicalClosure : Set C(closedUnitBall d, ℂ)) := by
    rw [topologicalClosure_coordStarSubalgebra]; trivial
  rw [StarSubalgebra.topologicalClosure_coe] at htop
  exact mem_compactTwoSidedIdeal_iff.mp (closure_minimal hsub hker_closed htop)

/-- For every continuous symbol $\varphi \in C(\overline{B}^{2d}, \mathbb{C})$ and $\alpha \ge d$,
$U_\alpha^* T_{\varphi, d} U_\alpha - T_{\varphi, \alpha} \in \mathscr{K}(\mathcal{H}_\alpha)$
(`main.tex:122`). -/
theorem isCompactOperator_bergmanUnitaryConj_sub {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (φ : C(closedUnitBall d, ℂ)) :
    IsCompactOperator
      (bergmanUnitaryConj hd hdα (toeplitzOp hd le_rfl φ) - toeplitzOp hd hdα φ) := by
  simpa only [toeplitzCLM_def] using
    isCompactOperator_conj_sub_of_antiWick (bergmanUnitaryConj hd hdα)
      (fun A ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
        rw [bergmanUnitaryConj_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply]
        change ‖(bergmanUnitary hd hdα).symm (A (bergmanUnitary hd hdα x))‖ ≤ ‖A‖ * ‖x‖
        rw [LinearIsometryEquiv.norm_map, ← (bergmanUnitary hd hdα).norm_map x]
        exact ContinuousLinearMap.le_opNorm A _)
      (toeplitzCLM hd le_rfl)
      (fun ψ ↦ by rw [toeplitzCLM_def]; exact norm_toeplitzOp_le hd le_rfl ψ)
      (toeplitzCLM hd hdα)
      (fun ψ ↦ by rw [toeplitzCLM_def]; exact norm_toeplitzOp_le hd hdα ψ)
      (fun j ↦ by
        rw [toeplitzCLM_def, toeplitzCLM_def]
        exact isCompactOperator_bergmanUnitaryConj_coordSymbol hd hdα j)
      (fun a b ↦ by simp_rw [toeplitzCLM_def]; exact toeplitzOp_antiWick_monomial hd le_rfl a b)
      (fun a b ↦ by simp_rw [toeplitzCLM_def]; exact toeplitzOp_antiWick_monomial hd hdα a b)
      φ

/-! ### 3. Irreducibility of $\mathcal{T}_\alpha$ and Compact Inclusion -/

private lemma toeplitzOp_coordSymbol_pow_apply_zero {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (k : Fin d → ℕ) :
    ∃ c : ℝ, 0 < c ∧
      (List.ofFn fun j : Fin d ↦ toeplitzOp hd hdα (coordSymbol d j) ^ k j).prod
        (bergmanHilbertBasis hd hdα 0) = (c : ℂ) • bergmanHilbertBasis hd hdα k := by
  let b := bergmanHilbertBasis hd hdα
  let T : Fin d → weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α :=
    fun j ↦ toeplitzOp hd hdα (coordSymbol d j)
  have hstep : ∀ (j : Fin d) (m : ℕ) (k₀ : Fin d → ℕ), ∃ c : ℝ, 0 < c ∧
      (T j ^ m) (b k₀) = (c : ℂ) • b (k₀ + m • Pi.single j 1) := by
    intro j m
    induction m with
    | zero => intro k₀; exact ⟨1, zero_lt_one, by simp⟩
    | succ m ih =>
        intro k₀
        obtain ⟨c, hc, hmc⟩ := ih k₀
        let k₁ : Fin d → ℕ := k₀ + m • Pi.single j 1
        refine ⟨c * Real.sqrt (((k₁ j : ℝ) + 1) /
          ((∑ i : Fin d, (k₁ i : ℝ)) + α + 1)), ?_, ?_⟩
        · have hden : 0 < (∑ i : Fin d, (k₁ i : ℝ)) + α + 1 := by
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
            have : 0 ≤ ∑ i : Fin d, (k₁ i : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
            linarith
          exact mul_pos hc (Real.sqrt_pos.mpr (div_pos (by positivity) hden))
        · rw [pow_succ', mul_apply_eq_comp, hmc, map_smul,
            toeplitzOp_coordSymbol_basis hd hdα j k₁, smul_smul,
            show k₁ + Pi.single j 1 = k₀ + (m + 1) • Pi.single j 1 by
              dsimp only [k₁]; rw [add_assoc, succ_nsmul]]
          congr 1; push_cast; rfl
  have hlist : ∀ (l : List (Fin d)) (k₀ : Fin d → ℕ), ∃ c : ℝ, 0 < c ∧
      (l.map fun j ↦ T j ^ k j).prod (b k₀) =
        (c : ℂ) • b (k₀ + (l.map fun j ↦ k j • Pi.single j 1).sum) := by
    intro l
    induction l with
    | nil => intro k₀; exact ⟨1, zero_lt_one, by simp⟩
    | cons j l ih =>
        intro k₀
        obtain ⟨c₁, hc₁, h₁⟩ := ih k₀
        obtain ⟨c₂, hc₂, h₂⟩ := hstep j (k j) (k₀ + (l.map fun i ↦ k i • Pi.single i 1).sum)
        refine ⟨c₂ * c₁, mul_pos hc₂ hc₁, ?_⟩
        rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
          h₁, map_smul, h₂, smul_smul, List.map_cons, List.sum_cons,
          add_comm (k j • Pi.single j 1), ← add_assoc]
        congr 1; push_cast; ring
  obtain ⟨c, hc, hprod⟩ := hlist (List.finRange d) 0
  have hsum_eq : (0 : Fin d → ℕ) + ((List.finRange d).map fun j ↦ k j • Pi.single j 1).sum = k := by
    rw [zero_add]
    ext i
    have hmap : ∀ l : List (Fin d),
        ((l.map fun j ↦ k j • (Pi.single j 1 : Fin d → ℕ)).sum) i =
          (l.map fun j ↦ if j = i then k j else 0).sum := by
      intro l; induction l with
      | nil => simp
      | cons j l ih =>
          simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
          by_cases hij : j = i <;> simp [hij]
    rw [hmap]
    have hsum : ((List.finRange d).map fun j : Fin d ↦ if j = i then k j else 0).sum =
        ∑ j : Fin d, if j = i then k j else 0 := by
      rw [Fin.sum_univ_def]
    rw [hsum, Finset.sum_ite_eq' Finset.univ i k]; simp
  rw [hsum_eq, ← List.ofFn_eq_map] at hprod
  exact ⟨c, hc, hprod⟩

private lemma list_prod_toeplitzOp_pow_mem {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (k : Fin d → ℕ) :
    (List.ofFn fun j : Fin d ↦ toeplitzOp hd hdα (coordSymbol d j) ^ k j).prod ∈
      toeplitzAlgebra hd hdα :=
  (toeplitzAlgebra hd hdα).list_prod_mem fun x hx ↦ by
    rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
    exact (toeplitzAlgebra hd hdα).pow_mem
      (toeplitzOp_mem_toeplitzAlgebra hd hdα (coordSymbol d j)) (k j)

private lemma apply_basis_of_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A P : H →L[ℂ] H} {e₀ ek : H} {c : ℂ} {ck : ℝ} (hck : ck ≠ 0)
    (hcomm : A * P = P * A) (hAe0 : A e₀ = c • e₀) (hPe0 : P e₀ = (ck : ℂ) • ek) :
    A ek = c • ek := by
  have h1 : (A * P) e₀ = (P * A) e₀ := congrArg (fun f : H →L[ℂ] H ↦ f e₀) hcomm
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hPe0, hAe0, A.map_smul, P.map_smul, hPe0, smul_comm] at h1
  exact smul_right_injective H (Complex.ofReal_ne_zero.mpr hck) h1

private lemma clm_eq_smul_one_of_basis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H)
    {A : H →L[ℂ] H} {c : ℂ} (hA : ∀ k, A (b k) = c • b k) :
    A = c • (1 : H →L[ℂ] H) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx := b.hasSum_repr x
  have hx_lhs : HasSum (fun k ↦ b.repr x k • (c • b k)) (A x) :=
    (hx.map A A.continuous).congr_fun fun k ↦ by
      dsimp only [Function.comp_def]; rw [A.map_smul, hA k]
  have hx_rhs : HasSum (fun k ↦ b.repr x k • (c • b k)) (c • x) :=
    (hx.map (c • (1 : H →L[ℂ] H)) (c • (1 : H →L[ℂ] H)).continuous).congr_fun fun k ↦ by
      dsimp only [Function.comp_def]
      rw [ContinuousLinearMap.map_smul, smul_apply, one_apply_eq_self, smul_comm]
  exact hx_lhs.unique hx_rhs

/-- Coburn's irreducibility lemma (`main.tex:122`): the Toeplitz $C^*$-algebra $\mathcal{T}_\alpha$
acts irreducibly on $\mathcal{H}_\alpha$ for all $d \ge 1$ and $\alpha \ge d$. -/
theorem isIrreducible_toeplitzAlgebra {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    (toeplitzAlgebra hd hdα).subtype.IsIrreducible := by
  have hnt : Nontrivial (weightedBergmanSpace d α) :=
    ⟨⟨bergmanHilbertBasis hd hdα 0, 0, fun h0 ↦ by
      have := congrArg norm h0
      rw [(bergmanHilbertBasis hd hdα).orthonormal.1 0, norm_zero] at this
      exact one_ne_zero this⟩⟩
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 : ((toeplitzAlgebra hd hdα).subtype.toNonUnitalStarAlgHom) 1 = 0 := by
      rw [h0]; rfl
    have h1' : (1 : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) = 0 := h1
    exact one_ne_zero h1'
  · rw [eq_bot_iff]
    intro A hA
    rw [NonUnitalStarAlgHom.mem_commutant_iff] at hA
    let b := bergmanHilbertBasis hd hdα
    have hcomm_star (j : Fin d) :
        A * star (toeplitzOp hd hdα (coordSymbol d j)) =
          star (toeplitzOp hd hdα (coordSymbol d j)) * A := by
      have hm : star (toeplitzOp hd hdα (coordSymbol d j)) ∈ toeplitzAlgebra hd hdα :=
        (toeplitzAlgebra hd hdα).star_mem'
          (toeplitzOp_mem_toeplitzAlgebra hd hdα (coordSymbol d j))
      exact hA ⟨_, hm⟩
    have hAe0_ker : ∀ j : Fin d,
        star (toeplitzOp hd hdα (coordSymbol d j)) (A (b 0)) = 0 := fun j ↦ by
      rw [← mul_apply_eq_comp, ← hcomm_star j, mul_apply_eq_comp,
        star_toeplitzOp_coordSymbol_basis hd hdα j 0]
      simp
    have hAe0_coord : ∀ k : Fin d → ℕ, k ≠ 0 → ⟪b k, A (b 0)⟫_ℂ = 0 := by
      intro k hk
      obtain ⟨j, hkj⟩ := Function.ne_iff.mp hk
      have hkj_pos : 0 < k j := Nat.pos_of_ne_zero hkj
      have hmul : ⟪b (k - Pi.single j 1),
          star (toeplitzOp hd hdα (coordSymbol d j)) (A (b 0))⟫_ℂ = 0 := by
        rw [hAe0_ker j, inner_zero_right]
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        toeplitzOp_coordSymbol_basis hd hdα j (k - Pi.single j 1), inner_smul_left,
        Complex.conj_ofReal] at hmul
      have hadd : k - (Pi.single j 1 : Fin d → ℕ) + Pi.single j 1 = k := by
        ext i; by_cases hij : i = j
        · subst hij; simp [Nat.sub_add_cancel hkj_pos]
        · simp [hij]
      rw [hadd] at hmul
      have hden : 0 < (∑ i : Fin d, ((k - Pi.single j 1 : Fin d → ℕ) i : ℝ)) + α + 1 := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        have : 0 ≤ ∑ i : Fin d, ((k - Pi.single j 1 : Fin d → ℕ) i : ℝ) :=
          Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
        linarith
      have hnum : 0 < (((k - Pi.single j 1 : Fin d → ℕ) j : ℝ) + 1) := by positivity
      have hsqrt_ne : (Real.sqrt (((((k - Pi.single j 1 : Fin d → ℕ) j : ℕ) : ℝ) + 1) /
          ((∑ i : Fin d, ((k - Pi.single j 1 : Fin d → ℕ) i : ℝ)) + α + 1)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hnum hden)).ne'
      exact (mul_eq_zero.mp hmul).resolve_left hsqrt_ne
    let c : ℂ := ⟪b 0, A (b 0)⟫_ℂ
    have hAe0 : A (b 0) = c • b 0 := by
      have hinner : ∀ k : Fin d → ℕ, ⟪b k, A (b 0) - c • b 0⟫_ℂ = 0 := fun k ↦ by
        rw [inner_sub_right, inner_smul_right]
        by_cases hk : k = 0
        · subst hk; simp [c, inner_self_eq_norm_sq_to_K, b.orthonormal.1 0]
        · rw [hAe0_coord k hk, b.orthonormal.2 hk, mul_zero, sub_zero]
      have hsq : ‖A (b 0) - c • b 0‖ ^ 2 = 0 := by
        rw [← b.tsum_norm_sq_inner (A (b 0) - c • b 0)]
        simp [hinner]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hAk : ∀ k : Fin d → ℕ, A (b k) = c • b k := fun k ↦ by
      obtain ⟨c_k, hc_k, hk_prod⟩ := toeplitzOp_coordSymbol_pow_apply_zero hd hdα k
      let P := (List.ofFn fun j : Fin d ↦ toeplitzOp hd hdα (coordSymbol d j) ^ k j).prod
      have hP_mem : P ∈ toeplitzAlgebra hd hdα := list_prod_toeplitzOp_pow_mem hd hdα k
      exact apply_basis_of_commute hc_k.ne' (hA ⟨P, hP_mem⟩) hAe0 hk_prod
    have hA_eq : A = c • (1 : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) :=
      clm_eq_smul_one_of_basis b hAk
    rw [hA_eq, VonNeumannAlgebra.mem_bot]
    exact ⟨c, by simp [Algebra.algebraMap_eq_smul_one]⟩

private noncomputable def toeplitzDefectOp {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α :=
  1 - ∑ j : Fin d,
    toeplitzOp hd hdα (coordSymbol d j) * star (toeplitzOp hd hdα (coordSymbol d j))

private lemma toeplitzDefectOp_mem {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    toeplitzDefectOp hd hdα ∈ toeplitzAlgebra hd hdα :=
  sub_mem (one_mem _) (sum_mem fun j _ ↦ mul_mem
    (toeplitzOp_mem_toeplitzAlgebra hd hdα (coordSymbol d j))
    (star_mem (toeplitzOp_mem_toeplitzAlgebra hd hdα (coordSymbol d j))))

private lemma toeplitzDefectOp_basis {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (k : Fin d → ℕ) :
    toeplitzDefectOp hd hdα (bergmanHilbertBasis hd hdα k) =
      (if k = 0 then (1 : ℂ)
       else ((α / ((∑ i : Fin d, (k i : ℝ)) + α) : ℝ) : ℂ)) •
        bergmanHilbertBasis hd hdα k := by
  let b := bergmanHilbertBasis hd hdα
  have hps (j : Fin d) : (∑ i : Fin d, ((Pi.single j 1 : Fin d → ℕ) i : ℝ)) = 1 := by
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]; simp
  have hterm (j : Fin d) :
      (toeplitzOp hd hdα (coordSymbol d j) *
        star (toeplitzOp hd hdα (coordSymbol d j))) (b k) =
        (((k j : ℝ) / ((∑ i : Fin d, (k i : ℝ)) + α) : ℝ) : ℂ) • b k := by
    rw [mul_apply_eq_comp, star_toeplitzOp_coordSymbol_basis hd hdα j k]
    split_ifs with hkj
    · simp [hkj]
    · have hk_pos : 1 ≤ k j := Nat.one_le_iff_ne_zero.mpr hkj
      have hadd : k - Pi.single j 1 + Pi.single j 1 = k := by
        ext i; by_cases hij : i = j
        · subst hij; simp [Nat.sub_add_cancel hk_pos]
        · simp [hij]
      have hkj_sub : ((k - (Pi.single j 1 : Fin d → ℕ)) j : ℝ) + 1 = (k j : ℝ) := by
        simp [Nat.cast_sub hk_pos]
      have hsum_sub :
          (∑ i : Fin d, ((k - (Pi.single j 1 : Fin d → ℕ)) i : ℝ)) + α + 1 =
            (∑ i : Fin d, (k i : ℝ)) + α := by
        have h1 : (∑ i : Fin d, (k i : ℝ)) =
            (∑ i : Fin d, ((k - (Pi.single j 1 : Fin d → ℕ)) i : ℝ)) + 1 := by
          conv_lhs => rw [← hadd]
          simp [Finset.sum_add_distrib, hps j]
        linarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hm_nn : 0 ≤ ∑ i : Fin d, (k i : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hmα_pos : 0 < (∑ i : Fin d, (k i : ℝ)) + α := by linarith
      rw [map_smul, toeplitzOp_coordSymbol_basis hd hdα j (k - Pi.single j 1), hadd, hkj_sub,
        hsum_sub, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) hmα_pos.le)]
  have hsum : (∑ j : Fin d,
      (toeplitzOp hd hdα (coordSymbol d j) *
        star (toeplitzOp hd hdα (coordSymbol d j)))) (b k) =
      (((∑ j : Fin d, (k j : ℝ)) / ((∑ i : Fin d, (k i : ℝ)) + α) : ℝ) : ℂ) • b k := by
    rw [sum_apply]
    simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.sum_div]
  rw [toeplitzDefectOp, sub_apply, one_apply_eq_self, hsum]
  split_ifs with hk0
  · subst hk0; simp
  · have hsub_smul (r : ℂ) : b k - r • b k = (1 - r) • b k := by rw [sub_smul, one_smul]
    rw [hsub_smul]
    congr 1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hm_nn : 0 ≤ ∑ i : Fin d, (k i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hmα_ne : (∑ i : Fin d, (k i : ℝ)) + α ≠ 0 := by linarith
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1; field_simp [hmα_ne]; ring

private lemma norm_sub_rankOne_zero_pow_le {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (m : ℕ) :
    ‖toeplitzDefectOp hd hdα ^ m -
        InnerProductSpace.rankOne ℂ (bergmanHilbertBasis hd hdα 0) (bergmanHilbertBasis hd hdα 0)‖ ≤
      (α / (α + 1)) ^ m := by
  let b := bergmanHilbertBasis hd hdα
  have hDm : ∀ (p : ℕ) (k : Fin d → ℕ),
      (toeplitzDefectOp hd hdα ^ p) (b k) =
        (if k = 0 then (1 : ℂ)
         else (((α / ((∑ i : Fin d, (k i : ℝ)) + α)) ^ p : ℝ) : ℂ)) • b k := by
    intro p k
    induction p with
    | zero => simp
    | succ p ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
          toeplitzDefectOp_basis hd hdα k, smul_smul]
        congr 1
        split_ifs
        · simp
        · rw [← Complex.ofReal_mul, pow_succ]
  have hP0 (k : Fin d → ℕ) :
      InnerProductSpace.rankOne ℂ (b 0) (b 0) (b k) =
        (if k = 0 then (1 : ℂ) else 0) • b k := by
    rw [InnerProductSpace.rankOne_apply]
    by_cases hk : k = 0
    · subst hk; simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 0]
    · simp [hk, b.orthonormal.2 (Ne.symm hk)]
  have hact (k : Fin d → ℕ) :
      (toeplitzDefectOp hd hdα ^ m - InnerProductSpace.rankOne ℂ (b 0) (b 0)) (b k) =
        (if k = 0 then (0 : ℂ)
         else (((α / ((∑ i : Fin d, (k i : ℝ)) + α)) ^ m : ℝ) : ℂ)) • b k := by
    rw [sub_apply, hDm m k, hP0 k, ← sub_smul]
    split_ifs <;> simp
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα_pos : 0 < α := lt_of_lt_of_le hd_pos hdα
  refine opNorm_le_of_hilbertBasis_shift b hact (Set.injOn_id _)
    (pow_nonneg (div_nonneg hα_pos.le (by linarith)) m) fun k ↦ ?_
  split_ifs with hk0
  · rw [norm_zero]; exact pow_nonneg (div_nonneg hα_pos.le (by linarith)) m
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk0
    have hk_sum_ge : (1 : ℝ) ≤ ∑ i : Fin d, (k i : ℝ) := by
      have hi_ge : 1 ≤ k i₀ := Nat.one_le_iff_ne_zero.mpr hi₀
      have h1 : (1 : ℝ) ≤ (k i₀ : ℝ) := Nat.one_le_cast.mpr hi_ge
      exact h1.trans (Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg (α := ℝ) (k i))
        (Finset.mem_univ i₀))
    have hmα_pos : 0 < (∑ i : Fin d, (k i : ℝ)) + α := by linarith
    have hdiv_nn : 0 ≤ (α / ((∑ i : Fin d, (k i : ℝ)) + α)) ^ m :=
      pow_nonneg (div_nonneg hα_pos.le hmα_pos.le) m
    rw [Complex.norm_real, Real.norm_of_nonneg hdiv_nn]
    exact pow_le_pow_left₀ (div_nonneg hα_pos.le hmα_pos.le)
      (div_le_div_of_nonneg_left hα_pos.le (by linarith) (by linarith)) m

private lemma rankOne_zero_mem_toeplitzAlgebra {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) :
    InnerProductSpace.rankOne ℂ (bergmanHilbertBasis hd hdα 0) (bergmanHilbertBasis hd hdα 0) ∈
      toeplitzAlgebra hd hdα := by
  let b := bergmanHilbertBasis hd hdα
  let P₀ := InnerProductSpace.rankOne ℂ (b 0) (b 0)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα_pos : 0 < α := lt_of_lt_of_le hd_pos hdα
  have hr_lt : α / (α + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr_nn : 0 ≤ α / (α + 1) := div_nonneg hα_pos.le (by linarith)
  have htend : Tendsto (fun m : ℕ ↦ toeplitzDefectOp hd hdα ^ m) atTop (𝓝 P₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt)
      (fun _ ↦ norm_nonneg _) (norm_sub_rankOne_zero_pow_le hd hdα)
  exact (instIsClosedToeplitzAlgebra hd hdα).mem_of_tendsto htend
    (Eventually.of_forall fun m ↦ pow_mem (toeplitzDefectOp_mem hd hdα) m)

private lemma rankOne_mem_toeplitzAlgebra_of_apply {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (e₀ ek el : weightedBergmanSpace d α)
    {Ak Al : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α} {ck cl : ℝ}
    (hck : 0 < ck) (hcl : 0 < cl) (hP0 : InnerProductSpace.rankOne ℂ e₀ e₀ ∈ toeplitzAlgebra hd hdα)
    (hAk : Ak ∈ toeplitzAlgebra hd hdα) (hAl : Al ∈ toeplitzAlgebra hd hdα)
    (hk : Ak e₀ = (ck : ℂ) • ek) (hl : Al e₀ = (cl : ℂ) • el) :
    InnerProductSpace.rankOne ℂ ek el ∈ toeplitzAlgebra hd hdα := by
  have hmem := (toeplitzAlgebra hd hdα).smul_mem
    (mul_mem (mul_mem hAk hP0) (star_mem hAl)) (((ck * cl : ℝ) : ℂ)⁻¹)
  have heq : ((ck * cl : ℝ) : ℂ)⁻¹ • (Ak * InnerProductSpace.rankOne ℂ e₀ e₀ * star Al) =
      InnerProductSpace.rankOne ℂ ek el := by
    ext x
    simp only [smul_apply, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.adjoint_inner_right, hl, inner_smul_left, Complex.conj_ofReal,
      Ak.map_smul, hk, smul_smul]
    congr 1; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hck.ne', Complex.ofReal_ne_zero.mpr hcl.ne']
  exact heq ▸ hmem

private lemma exists_mem_toeplitzAlgebra_apply_zero {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (k : Fin d → ℕ) :
    ∃ A ∈ toeplitzAlgebra hd hdα, ∃ c : ℝ, 0 < c ∧
      A (bergmanHilbertBasis hd hdα 0) = (c : ℂ) • bergmanHilbertBasis hd hdα k := by
  obtain ⟨c, hc, hP⟩ := toeplitzOp_coordSymbol_pow_apply_zero hd hdα k
  exact ⟨_, list_prod_toeplitzOp_pow_mem hd hdα k, c, hc, hP⟩

/-- Every rank-one operator $|e_{k,\alpha}\rangle\langle e_{l,\alpha}|$ lies in
$\mathcal{T}_\alpha$. -/
theorem rankOne_bergmanHilbertBasis_mem_toeplitzAlgebra {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (k l : Fin d → ℕ) :
    InnerProductSpace.rankOne ℂ (bergmanHilbertBasis hd hdα k) (bergmanHilbertBasis hd hdα l) ∈
      toeplitzAlgebra hd hdα := by
  obtain ⟨Ak, hAk, ck, hck, hPk⟩ := exists_mem_toeplitzAlgebra_apply_zero hd hdα k
  obtain ⟨Al, hAl, cl, hcl, hPl⟩ := exists_mem_toeplitzAlgebra_apply_zero hd hdα l
  exact rankOne_mem_toeplitzAlgebra_of_apply hd hdα (bergmanHilbertBasis hd hdα 0)
    (bergmanHilbertBasis hd hdα k) (bergmanHilbertBasis hd hdα l) hck hcl
    (rankOne_zero_mem_toeplitzAlgebra hd hdα) hAk hAl hPk hPl

private lemma inner_sub_finsetRankOneProj_eq_zero {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (s : Finset ι) (x : H) :
    ⟪x - ∑ k ∈ s, ⟪b k, x⟫_ℂ • b k, ∑ k ∈ s, ⟪b k, x⟫_ℂ • b k⟫_ℂ = 0 := by
  classical
  rw [inner_sub_left, inner_sum, inner_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [sum_inner, Finset.sum_eq_single k
    (fun j _ hjk ↦ by
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hjk, mul_zero, mul_zero])
    (fun hnk ↦ absurd hk hnk),
    inner_smul_left, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    b.orthonormal.1 k, ← inner_conj_symm x (b k)]
  simp [mul_comm]

private lemma norm_sub_finsetRankOneProj_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    ‖(1 : H →L[ℂ] H) - ∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, sub_apply, one_apply_eq_self, sum_apply]
  have hproj : ∑ k ∈ s, (InnerProductSpace.rankOne ℂ (b k) (b k)) x =
      ∑ k ∈ s, ⟪b k, x⟫_ℂ • b k :=
    Finset.sum_congr rfl fun k _ ↦ InnerProductSpace.rankOne_apply _ _ _
  rw [hproj]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_sub_finsetRankOneProj_eq_zero b s x)
  rw [sub_add_cancel] at hpyth
  have hsq : ‖x - ∑ k ∈ s, ⟪b k, x⟫_ℂ • b k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖∑ k ∈ s, ⟪b k, x⟫_ℂ • b k‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_finsetRankOneProj_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    ‖∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, sum_apply]
  have hproj : ∑ k ∈ s, (InnerProductSpace.rankOne ℂ (b k) (b k)) x =
      ∑ k ∈ s, ⟪b k, x⟫_ℂ • b k :=
    Finset.sum_congr rfl fun k _ ↦ InnerProductSpace.rankOne_apply _ _ _
  rw [hproj]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_sub_finsetRankOneProj_eq_zero b s x)
  rw [sub_add_cancel] at hpyth
  have hsq : ‖∑ k ∈ s, ⟪b k, x⟫_ℂ • b k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖x - ∑ k ∈ s, ⟪b k, x⟫_ℂ • b k‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma star_finsetRankOneProj {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    star (∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)) =
      ∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k) := by
  have hterm (k : ι) : star (InnerProductSpace.rankOne ℂ (b k) (b k)) =
      InnerProductSpace.rankOne ℂ (b k) (b k) := by
    rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  rw [star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hterm k

/-- Uniform finite-rank left-tail approximation for compact operators along any Hilbert basis:
for any compact `T : H →L[ℂ] H` and `ε > 0`, `‖(1 - P_s) * T‖ < ε` for all sufficiently large
finite subsets `s : Finset ι` (where `P_s = ∑ k ∈ s, |b k⟩⟨b k|`). -/
theorem exists_finset_proj_sub_mul_lt {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : Finset ι, ∀ s : Finset ι, s₀ ⊆ s →
      ‖((1 : H →L[ℂ] H) - ∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)) * T‖ < ε := by
  classical
  let P : Finset ι → (H →L[ℂ] H) := fun s ↦ ∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)
  obtain ⟨t, -, ht, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (hT.isCompact_closure_image_closedBall 1).totallyBounded (ε / 3) (by positivity)
  have hchoose (y : H) : ∃ sy : Finset ι, ∀ s : Finset ι, sy ⊆ s → ‖(1 - P s) y‖ < ε / 3 := by
    have htend := b.hasSum_repr y
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at htend
    obtain ⟨sy, hsy⟩ := htend (ε / 3) (by positivity)
    refine ⟨sy, fun s hs ↦ ?_⟩
    have hds := hsy s hs
    rw [dist_eq_norm, norm_sub_rev] at hds
    have heq : (1 - P s) y = y - ∑ k ∈ s, b.repr y k • b k := by
      rw [sub_apply, one_apply_eq_self, sum_apply]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [InnerProductSpace.rankOne_apply, b.repr_apply_apply]
    simpa only [heq] using hds
  choose sy hsy using hchoose
  refine ⟨ht.toFinset.biUnion sy, fun s hs ↦ ?_⟩
  have hle : ‖(1 - P s) * T‖ ≤ 2 * ε / 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let x₁ : H := ‖x‖⁻¹ • x
      have hx₁_mem : T x₁ ∈ closure (T '' Metric.closedBall 0 1) :=
        subset_closure ⟨x₁, mem_closedBall_zero_iff.mpr
          (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxnorm.ne']), rfl⟩
      obtain ⟨y, hy_mem, hy_dist⟩ := by
        simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using hcover hx₁_mem
      have h1 : ‖(1 - P s) (T x₁ - y)‖ ≤ ε / 3 := by
        calc ‖(1 - P s) (T x₁ - y)‖ ≤ ‖1 - P s‖ * ‖T x₁ - y‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (ε / 3) := mul_le_mul (norm_sub_finsetRankOneProj_le b s)
              (by rw [← dist_eq_norm]; exact hy_dist.le) (norm_nonneg _) zero_le_one
          _ = ε / 3 := one_mul _
      have h2 : ‖(1 - P s) y‖ < ε / 3 :=
        hsy y s ((Finset.subset_biUnion_of_mem sy (ht.mem_toFinset.mpr hy_mem)).trans hs)
      have hx₁_le : ‖(1 - P s) (T x₁)‖ ≤ 2 * ε / 3 := by
        calc ‖(1 - P s) (T x₁)‖ = ‖(1 - P s) (T x₁ - y) + (1 - P s) y‖ := by
              rw [← map_add, sub_add_cancel]
          _ ≤ ‖(1 - P s) (T x₁ - y)‖ + ‖(1 - P s) y‖ := norm_add_le _ _
          _ ≤ ε / 3 + ε / 3 := add_le_add h1 h2.le
          _ = 2 * ε / 3 := by ring
      have hscale : ((1 - P s) * T) x = ‖x‖ • ((1 - P s) (T x₁)) := by
        have hx_eq : ‖x‖ • x₁ = x := by simp [x₁, smul_smul, mul_inv_cancel₀ hxnorm.ne']
        rw [mul_apply_eq_comp]
        conv_lhs => rw [← hx_eq]
        rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower]
      rw [hscale, norm_smul, Real.norm_of_nonneg hxnorm.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hx₁_le hxnorm.le
  exact hle.trans_lt (by linarith)

private lemma finsetProj_mul_finsetProj_eq {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (s : Finset ι) (K : H →L[ℂ] H) :
    (∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)) * K *
        (∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)) =
      ∑ k ∈ s, ∑ l ∈ s, ⟪b k, K (b l)⟫_ℂ • InnerProductSpace.rankOne ℂ (b k) (b l) := by
  ext x
  have hPx (y : H) :
      (∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)) y = ∑ k ∈ s, ⟪b k, y⟫_ℂ • b k := by
    simp only [sum_apply, InnerProductSpace.rankOne_apply]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hPx, hPx, sum_apply]
  simp_rw [sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, inner_sum (𝕜 := ℂ), Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [K.map_smul, inner_smul_right (𝕜 := ℂ), smul_smul, mul_comm (⟪b l, x⟫_ℂ)]

/-- Every compact operator on $\mathcal{H}_\alpha$ belongs to the Toeplitz $C^*$-algebra
$\mathcal{T}_\alpha$ (`main.tex:122`). -/
theorem mem_toeplitzAlgebra_of_isCompactOperator {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α)
    {K : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α} (hK : IsCompactOperator K) :
    K ∈ toeplitzAlgebra hd hdα := by
  let b := bergmanHilbertBasis hd hdα
  let P : Finset (Fin d → ℕ) →
      (weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α) :=
    fun s ↦ ∑ k ∈ s, InnerProductSpace.rankOne ℂ (b k) (b k)
  have hK_star : IsCompactOperator (⇑(star K)) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact hK.adjoint
  have happrox : ∀ n : ℕ, ∃ R : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α,
      R ∈ toeplitzAlgebra hd hdα ∧ ‖R - K‖ < (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    obtain ⟨s₁, hs₁⟩ := exists_finset_proj_sub_mul_lt b hK (half_pos hε)
    obtain ⟨s₂, hs₂⟩ := exists_finset_proj_sub_mul_lt b hK_star (half_pos hε)
    let s : Finset (Fin d → ℕ) := s₁ ∪ s₂
    let R : weightedBergmanSpace d α →L[ℂ] weightedBergmanSpace d α := P s * K * P s
    have hR_mem : R ∈ toeplitzAlgebra hd hdα := by
      have hR_eq : R =
          ∑ k ∈ s, ∑ l ∈ s, ⟪b k, K (b l)⟫_ℂ • InnerProductSpace.rankOne ℂ (b k) (b l) :=
        finsetProj_mul_finsetProj_eq b s K
      rw [hR_eq]
      exact (toeplitzAlgebra hd hdα).sum_mem fun k _ ↦
        (toeplitzAlgebra hd hdα).sum_mem fun l _ ↦
          (toeplitzAlgebra hd hdα).smul_mem
            (rankOne_bergmanHilbertBasis_mem_toeplitzAlgebra hd hdα k l) _
    have hdecomp : K - R = (1 - P s) * K + P s * (K * (1 - P s)) := by
      dsimp only [R]; noncomm_ring
    have h1 : ‖(1 - P s) * K‖ < ((1 : ℝ) / ((n : ℝ) + 1)) / 2 :=
      hs₁ s Finset.subset_union_left
    have h2 : ‖P s * (K * (1 - P s))‖ < ((1 : ℝ) / ((n : ℝ) + 1)) / 2 := by
      have hK_right : ‖K * (1 - P s)‖ = ‖(1 - P s) * star K‖ := by
        rw [← norm_star, star_mul, star_sub, star_one, star_finsetRankOneProj b s]
      calc ‖P s * (K * (1 - P s))‖ ≤ ‖P s‖ * ‖K * (1 - P s)‖ := norm_mul_le _ _
        _ ≤ 1 * ‖(1 - P s) * star K‖ := by
            rw [hK_right]
            exact mul_le_mul_of_nonneg_right (norm_finsetRankOneProj_le b s) (norm_nonneg _)
        _ = ‖(1 - P s) * star K‖ := one_mul _
        _ < ((1 : ℝ) / ((n : ℝ) + 1)) / 2 := hs₂ s Finset.subset_union_right
    refine ⟨R, hR_mem, ?_⟩
    rw [norm_sub_rev]
    calc ‖K - R‖ ≤ ‖(1 - P s) * K‖ + ‖P s * (K * (1 - P s))‖ := by
            rw [hdecomp]; exact norm_add_le _ _
      _ < ((1 : ℝ) / ((n : ℝ) + 1)) / 2 + ((1 : ℝ) / ((n : ℝ) + 1)) / 2 := add_lt_add h1 h2
      _ = (1 : ℝ) / ((n : ℝ) + 1) := add_halves _
  choose R hR_mem hR_norm using happrox
  have htend : Tendsto R atTop (𝓝 K) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (fun _ ↦ norm_nonneg _) (fun n ↦ (hR_norm n).le)
  exact (instIsClosedToeplitzAlgebra hd hdα).mem_of_tendsto htend (Eventually.of_forall hR_mem)

end Papers.arxiv_2211_04321
