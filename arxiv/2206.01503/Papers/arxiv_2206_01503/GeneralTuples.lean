module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Grover, Sushil Singla, "A distance
   formula for tuples of operators", arXiv:2206.01503, https://arxiv.org/abs/2206.01503, DOI:
   https://doi.org/10.1016/j.laa.2022.06.002. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01503.Defs
public import PaperLib.Analysis.Fourier.ToeplitzNumericalRange

import PaperLib.Analysis.InnerProductSpace.StampfliConvexity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.TFAE
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Variance-Distance Criteria, Maximal Numerical Range Convexity, and Toeplitz Tuples

This module formalizes the general operator-tuple results of Section 2 of Priyanka Grover and
Sushil Singla, *A distance formula for tuples of operators* (`arXiv:2206.01503`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_01503.distScalarTuple_sq_eq_supTupleVariance_of_unique`,
  `Papers.arxiv_2206_01503.distScalarTuple_sq_eq_supTupleVariance_of_subsingleton`,
  `Papers.arxiv_2206_01503.distScalarTuple_sq_eq_supTupleVariance_single`,
  `Papers.arxiv_2206_01503.distScalarTuple_eq_supOrthogPairNorm_of_unique`,
  `Papers.arxiv_2206_01503.distScalarTuple_eq_supOrthogPairNorm_single`: unconditional
  single-operator ($d = 1$) variance-distance and constrained orthogonal-pair formulas.
- `Papers.arxiv_2206_01503.distScalarTuple_sq_eq_supTupleVariance_iff_zero_mem`,
  `Papers.arxiv_2206_01503.zero_mem_jointMaximalNumericalRange_centeredTuple_iff_orthog`,
  `Papers.arxiv_2206_01503.distScalarTuple_tfae`: equivalence between the variance-distance
  identity, membership $\boldsymbol{0} \in W_0(\boldsymbol{A}^0)$, and the constrained
  orthogonal-pair distance formula.
- `Papers.arxiv_2206_01503.norm_columnOp_sq_add_norm_sq_le_shiftScalar`,
  `Papers.arxiv_2206_01503.isBirkhoffJamesOrthogonalToScalars_iff_zero_mem`: Pythagorean lower
  bound from $\boldsymbol{0} \in W_0(\boldsymbol{A})$ and Hahn–Banach characterization of
  Birkhoff–James orthogonality to $\mathbb{C}^d \boldsymbol{I}$ when $W_0(\boldsymbol{A})$ is
  convex.
- `Papers.arxiv_2206_01503.supTupleVariance_eq_distScalarTuple_sq_of_convex`: variance-distance
  equality whenever $W_0(\boldsymbol{A}^0)$ is convex.
- `Papers.arxiv_2206_01503.centeredTuple_toeplitz`,
  `Papers.arxiv_2206_01503.distScalarTuple_sq_eq_supTupleVariance_toeplitz`,
  `Papers.arxiv_2206_01503.distScalarTuple_sq_eq_supTupleVariance_unilateralShift_pair`:
  variance-distance equality for arbitrary finite tuples of Toeplitz operators on
  `TauCeti.HardySpace` and instantiation on the non-commuting pair $(S, S^*)$.

## Source correspondence

Corresponds to `main.tex` (Section 2, excluding Examples 1 and 2):
- Single-operator variance-distance formula (`main.tex:248-255`):
  `distScalarTuple_sq_eq_supTupleVariance_of_unique`,
  `distScalarTuple_sq_eq_supTupleVariance_of_subsingleton`,
  `distScalarTuple_sq_eq_supTupleVariance_fin_one`,
  `distScalarTuple_sq_eq_supTupleVariance_single`.
- Single-operator orthogonal-pair formula (`main.tex:287-290`):
  `distScalarTuple_eq_supOrthogPairNorm_of_unique`,
  `distScalarTuple_eq_supOrthogPairNorm_single`.
- Theorem 7 (`\label{00010}`, `main.tex:293-320`):
  `distScalarTuple_sq_eq_supTupleVariance_iff_zero_mem`,
  `zero_mem_jointMaximalNumericalRange_centeredTuple_iff_orthog`,
  `distScalarTuple_tfae`.
- Proposition 8 (`\label{orthogonality2}`, `main.tex:324-336`):
  `norm_columnOp_sq_add_norm_sq_le_shiftScalar`,
  `isBirkhoffJamesOrthogonalToScalars_of_zero_mem`,
  `isBirkhoffJamesOrthogonalToScalars_iff_zero_mem`.
- Corollary 9 (`\label{corollary}`, `main.tex:340-343`):
  `supTupleVariance_eq_distScalarTuple_sq_of_convex`.
- Corollary 10 (`\label{main thm1}`, `main.tex:347-354`):
  `centeredTuple_toeplitz`, `distScalarTuple_sq_eq_supTupleVariance_toeplitz`,
  `distScalarTuple_sq_eq_supTupleVariance_unilateralShift_pair`.

## Formalization Notes

Dimension condition `1 < Module.rank ℂ H` (along with `[Nonempty ι]`) is stated explicitly on the
constrained orthogonal-pair formulas (`main.tex:288, 299-300`) so that the orthogonal-pair set is
nonempty; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_01503

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate HardyToeplitz

private lemma tendsto_finset_sum_nhds {α M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset α) {f : α → ℕ → M} {g : α → M}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_finset_sum_zero {α M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset α) {f : α → ℕ → M}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 0) := by
  simpa using tendsto_finset_sum_nhds s (g := fun _ ↦ 0) hf

/-! ### 1. Single-Operator ($d = 1$) Variance-Distance and Orthogonal-Pair Formulas -/

section SingleOperator

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma distScalarTuple_eq_ciInf_of_unique [Fintype ι] [Unique ι]
    (A : ι → H →L[ℂ] H) :
    distScalarTuple A = ⨅ c : ℂ, ‖A default - c • ContinuousLinearMap.id ℂ H‖ := by
  rw [distScalarTuple_def]
  have hfun : ∀ z : EuclideanSpace ℂ ι,
      ‖columnOp (shiftScalar A z)‖ =
        ‖A default - (z default) • ContinuousLinearMap.id ℂ H‖ := by
    intro z
    have hshift : shiftScalar A z =
        fun _ : ι ↦ A default - (z default) • ContinuousLinearMap.id ℂ H := by
      ext j x
      rw [Unique.eq_default j, shiftScalar_apply]
    rw [hshift]
    convert (A default - (z default) • ContinuousLinearMap.id ℂ H).norm_columnOp_unique (ι := ι)
  have hbdd1 : BddBelow (range fun c : ℂ ↦ ‖A default - c • ContinuousLinearMap.id ℂ H‖) :=
    ⟨0, by rintro _ ⟨c, rfl⟩; dsimp only; exact norm_nonneg _⟩
  have hbdd2 : BddBelow (range fun z : EuclideanSpace ℂ ι ↦ ‖columnOp (shiftScalar A z)‖) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg (columnOp (shiftScalar A z))⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun c ↦ ?_
    set z : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun _ : ι ↦ c)
    exact (ciInf_le hbdd2 z).trans_eq (hfun z)
  · refine le_ciInf fun z ↦ ?_
    exact (ciInf_le hbdd1 (z default)).trans_eq (hfun z).symm

private lemma distScalarTuple_eq_norm_sub_scalarCenter_of_unique [Fintype ι] [Unique ι]
    [Nontrivial H] (A : ι → H →L[ℂ] H) :
    distScalarTuple A =
      ‖A default - (A default).scalarCenter • ContinuousLinearMap.id ℂ H‖ := by
  rw [distScalarTuple_eq_ciInf_of_unique, (A default).norm_sub_scalarCenter_eq_ciInf]

/-- Unconditional single-operator ($d = 1$, `[Unique ι]`) variance-distance identity:
`distScalarTuple A ^ 2 = supTupleVariance A`, proved via Bhatia–Šemrl's centered norm-maximizing
unit sequence. -/
theorem distScalarTuple_sq_eq_supTupleVariance_of_unique [Fintype ι] [Unique ι] [Nontrivial H]
    (A : ι → H →L[ℂ] H) :
    distScalarTuple A ^ 2 = supTupleVariance A := by
  refine le_antisymm ?_ (supTupleVariance_le_distScalarTuple_sq A)
  set T : H →L[ℂ] H := A default
  set c₀ : ℂ := T.scalarCenter
  obtain ⟨u, hu_unit, hu_norm, hu_inner⟩ := T.exists_unit_seq_tendsto_scalarCenter
  have hsub_sq : ∀ n : ℕ, ‖(T - c₀ • ContinuousLinearMap.id ℂ H) (u n)‖ ^ 2 =
      ‖T (u n)‖ ^ 2 - 2 * RCLike.re (c₀ * conj ⟪u n, T (u n)⟫_ℂ) + ‖c₀‖ ^ 2 := by
    intro n
    rw [sub_apply, smul_apply, id_apply]
    have hns := @norm_sub_sq ℂ H _ _ _ (T (u n)) (c₀ • u n)
    have hre : RCLike.re ⟪T (u n), c₀ • u n⟫_ℂ = RCLike.re (c₀ * conj ⟪u n, T (u n)⟫_ℂ) := by
      rw [inner_smul_right, inner_conj_symm]
    rw [hre, norm_smul, hu_unit n, mul_one] at hns
    exact hns
  have hvar_eq : ∀ n : ℕ, tupleVariance A (u n) =
      ‖(T - c₀ • ContinuousLinearMap.id ℂ H) (u n)‖ ^ 2 +
        2 * RCLike.re (c₀ * conj ⟪u n, T (u n)⟫_ℂ) - ‖c₀‖ ^ 2 - ‖⟪u n, T (u n)⟫_ℂ‖ ^ 2 := by
    intro n
    rw [tupleVariance_eq_sum, Fintype.sum_unique, show A default = T from rfl, hsub_sq n]
    ring
  have hre_lim : Tendsto (fun n ↦ RCLike.re (c₀ * conj ⟪u n, T (u n)⟫_ℂ)) atTop
      (𝓝 (‖c₀‖ ^ 2)) := by
    have hc : Tendsto (fun n ↦ RCLike.re (c₀ * conj ⟪u n, T (u n)⟫_ℂ)) atTop
        (𝓝 (RCLike.re (c₀ * conj c₀))) :=
      (RCLike.continuous_re (K := ℂ)).continuousAt.tendsto.comp
        (((continuous_star.continuousAt.tendsto).comp hu_inner).const_mul c₀)
    have hval : RCLike.re (c₀ * conj c₀) = ‖c₀‖ ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
    rwa [hval] at hc
  have hvar_lim : Tendsto (fun n ↦ tupleVariance A (u n)) atTop (𝓝 (distScalarTuple A ^ 2)) := by
    have htarget : ‖T - c₀ • ContinuousLinearMap.id ℂ H‖ ^ 2 + 2 * ‖c₀‖ ^ 2 - ‖c₀‖ ^ 2 -
        ‖c₀‖ ^ 2 = distScalarTuple A ^ 2 := by
      rw [distScalarTuple_eq_norm_sub_scalarCenter_of_unique A]
      ring
    rw [← htarget]
    exact (((((hu_norm.pow 2).add (hre_lim.const_mul 2)).sub_const (‖c₀‖ ^ 2)).sub
      (hu_inner.norm.pow 2))).congr fun n ↦ (hvar_eq n).symm
  exact le_of_tendsto hvar_lim
    (Filter.Eventually.of_forall fun n ↦ le_supTupleVariance_of_norm_eq_one (hu_unit n))

/-- Unconditional variance-distance identity on any subsingleton index type (`d ≤ 1`). -/
theorem distScalarTuple_sq_eq_supTupleVariance_of_subsingleton [Fintype ι] [Subsingleton ι]
    [Nontrivial H] (A : ι → H →L[ℂ] H) :
    distScalarTuple A ^ 2 = supTupleVariance A := by
  rcases isEmpty_or_nonempty ι with hEmpty | hne
  · have hcol : columnOp A = 0 := by
      ext x j
      exact hEmpty.elim j
    have hdist0 : distScalarTuple A = 0 := by
      refine le_antisymm ?_ (distScalarTuple_nonneg A)
      exact (distScalarTuple_le_norm_columnOp A).trans
        (by rw [hcol]; simp only [norm_zero, le_refl])
    have hsup0 : supTupleVariance A = 0 := by
      refine le_antisymm ?_ (supTupleVariance_nonneg A)
      exact (supTupleVariance_le_distScalarTuple_sq A).trans (by simp [hdist0])
    simp [hdist0, hsup0]
  · obtain ⟨i₀⟩ := hne
    have : Unique ι := uniqueOfSubsingleton i₀
    exact distScalarTuple_sq_eq_supTupleVariance_of_unique A

/-- Variance-distance identity specialized to `Fin 1`-indexed operator tuples. -/
theorem distScalarTuple_sq_eq_supTupleVariance_fin_one [Nontrivial H]
    (A : Fin 1 → H →L[ℂ] H) :
    distScalarTuple A ^ 2 = supTupleVariance A :=
  distScalarTuple_sq_eq_supTupleVariance_of_unique A

/-- Variance-distance identity for a single continuous linear operator `T : H →L[ℂ] H` viewed as a
`1`-tuple on `Fin 1`. -/
theorem distScalarTuple_sq_eq_supTupleVariance_single [Nontrivial H] (T : H →L[ℂ] H) :
    distScalarTuple (fun _ : Fin 1 ↦ T) ^ 2 = supTupleVariance (fun _ : Fin 1 ↦ T) :=
  distScalarTuple_sq_eq_supTupleVariance_of_unique (fun _ : Fin 1 ↦ T)

/-- Single-operator ($d = 1$, `[Unique ι]`) constrained orthogonal-pair distance formula when
`1 < Module.rank ℂ H`: `distScalarTuple A = supOrthogPairNorm A`. -/
theorem distScalarTuple_eq_supOrthogPairNorm_of_unique [Fintype ι] [Unique ι]
    (hrank : 1 < Module.rank ℂ H) (A : ι → H →L[ℂ] H) :
    distScalarTuple A = supOrthogPairNorm A := by
  rw [distScalarTuple_eq_ciInf_of_unique A, ciInf_norm_sub_smul_id_eq_sSup_orthog hrank (A default),
    supOrthogPairNorm_def]
  congr 1
  ext r
  simp only [mem_ofPred_eq, mem_image, mem_orthogPairInnerSet_iff]
  constructor
  · rintro ⟨x, v, hx, hv, hxv, rfl⟩
    set y : PiLp 2 (fun _ : ι ↦ H) := WithLp.toLp 2 (fun _ : ι ↦ v)
    have hy : ‖y‖ = 1 := by
      have hsq : ‖y‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique]
        change ‖v‖ ^ 2 = 1
        rw [hv, one_pow]
      nlinarith [norm_nonneg y]
    have hinner : ⟪columnOp A x, y⟫_ℂ = ⟪A default x, v⟫_ℂ := by
      rw [inner_columnOp_apply, Fintype.sum_unique]
    refine ⟨⟪A default x, v⟫_ℂ, ⟨x, y, hx, hy, ?_, hinner.symm⟩, rfl⟩
    intro j
    rw [Unique.eq_default j]
    exact hxv
  · rintro ⟨w, ⟨x, y, hx, hy, hxy, rfl⟩, rfl⟩
    have hy_def : ‖y default‖ = 1 := by
      have hsq : ‖y‖ ^ 2 = ‖y default‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_unique]
      rw [hy, one_pow] at hsq
      nlinarith [norm_nonneg (y default)]
    have hinner : ⟪columnOp A x, y⟫_ℂ = ⟪A default x, y default⟫_ℂ := by
      rw [inner_columnOp_apply, Fintype.sum_unique]
    exact ⟨x, y default, hx, hy_def, hxy default, congrArg norm hinner⟩

/-- Single-operator constrained orthogonal-pair distance formula on `Fin 1` when
`1 < Module.rank ℂ H`. -/
theorem distScalarTuple_eq_supOrthogPairNorm_single (hrank : 1 < Module.rank ℂ H)
    (T : H →L[ℂ] H) :
    distScalarTuple (fun _ : Fin 1 ↦ T) = supOrthogPairNorm (fun _ : Fin 1 ↦ T) :=
  distScalarTuple_eq_supOrthogPairNorm_of_unique hrank (fun _ : Fin 1 ↦ T)

end SingleOperator

/-! ### 2. Three-Way Equivalence for Operator Tuples (Theorem 7) -/

section Theorem7

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Centering an operator tuple preserves `orthogPairInnerSet`. -/
@[simp] theorem orthogPairInnerSet_centeredTuple [Nontrivial H] (A : ι → H →L[ℂ] H) :
    orthogPairInnerSet (centeredTuple A) = orthogPairInnerSet A := by
  rw [centeredTuple_def, orthogPairInnerSet_shiftScalar]

/-- Centering an operator tuple preserves `supOrthogPairNorm`. -/
@[simp] theorem supOrthogPairNorm_centeredTuple [Nontrivial H] (A : ι → H →L[ℂ] H) :
    supOrthogPairNorm (centeredTuple A) = supOrthogPairNorm A := by
  rw [supOrthogPairNorm_def, supOrthogPairNorm_def, orthogPairInnerSet_centeredTuple]

/-- Equivalence of conditions (i) and (ii) for operator tuples on a nontrivial inner product space:
`distScalarTuple A ^ 2 = supTupleVariance A` holds if and only if
`(0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange (centeredTuple A)`. -/
theorem distScalarTuple_sq_eq_supTupleVariance_iff_zero_mem [Nontrivial H]
    (A : ι → H →L[ℂ] H) :
    distScalarTuple A ^ 2 = supTupleVariance A ↔
      (0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange (centeredTuple A) := by
  set B : ι → H →L[ℂ] H := centeredTuple A
  constructor
  · intro heq
    have hB_eq : ‖columnOp B‖ ^ 2 = supTupleVariance B := by
      rw [norm_columnOp_centeredTuple, supTupleVariance_centeredTuple, heq]
    have hex : ∀ n : ℕ, ∃ u : H, ‖u‖ = 1 ∧
        ‖columnOp B‖ ^ 2 - 1 / ((n : ℝ) + 1) < tupleVariance B u := by
      intro n
      have hlt : supTupleVariance B - 1 / ((n : ℝ) + 1) < supTupleVariance B :=
        sub_lt_self _ (by positivity)
      rw [supTupleVariance_def] at hlt hB_eq
      obtain ⟨r, ⟨u, hu, rfl⟩, hr⟩ :=
        exists_lt_of_lt_csSup (nonempty_image_tupleVariance_unitSphere B) hlt
      exact ⟨u, hu, by linarith⟩
    choose u hu_unit hu_gt using hex
    have hlow_lim : Tendsto (fun n : ℕ ↦ ‖columnOp B‖ ^ 2 - 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (‖columnOp B‖ ^ 2)) := by
      simpa using (tendsto_const_nhds (x := ‖columnOp B‖ ^ 2)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hop_sq_le : ∀ n : ℕ, ‖columnOp B (u n)‖ ^ 2 ≤ ‖columnOp B‖ ^ 2 := fun n ↦ by
      have hle := (columnOp B).le_opNorm (u n)
      rw [hu_unit n, mul_one] at hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hvar_lim : Tendsto (fun n ↦ tupleVariance B (u n)) atTop (𝓝 (‖columnOp B‖ ^ 2)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
        (fun n ↦ (hu_gt n).le)
        (fun n ↦ (tupleVariance_le_norm_columnOp_apply_sq B (u n)).trans (hop_sq_le n))
    have hnorm_sq_lim : Tendsto (fun n ↦ ‖columnOp B (u n)‖ ^ 2) atTop
        (𝓝 (‖columnOp B‖ ^ 2)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
        (fun n ↦ (hu_gt n).le.trans (tupleVariance_le_norm_columnOp_apply_sq B (u n))) hop_sq_le
    have hnorm_lim : Tendsto (fun n ↦ ‖columnOp B (u n)‖) atTop (𝓝 ‖columnOp B‖) := by
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq_lim
      rw [Function.comp_def, Real.sqrt_sq (norm_nonneg (columnOp B))] at hsqrt
      exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    have hsum_lim : Tendsto (fun n ↦ ∑ j, ‖⟪u n, B j (u n)⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
      have h0 : (‖columnOp B‖ ^ 2 - ‖columnOp B‖ ^ 2 : ℝ) = 0 := sub_self _
      rw [← h0]
      refine (hnorm_sq_lim.sub hvar_lim).congr fun n ↦ ?_
      rw [tupleVariance_def]
      ring
    refine mem_jointMaximalNumericalRange_iff.mpr ⟨u, hu_unit, hnorm_lim, fun j ↦ ?_⟩
    rw [PiLp.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have hj_sq_lim : Tendsto (fun n ↦ ‖⟪u n, B j (u n)⟫_ℂ‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
        (fun n ↦ sq_nonneg _)
        (fun n ↦ Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖⟪u n, B i (u n)⟫_ℂ‖)
          (Finset.mem_univ j))
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hj_sq_lim
    rw [Function.comp_def, Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  · intro h0
    refine le_antisymm ?_ (supTupleVariance_le_distScalarTuple_sq A)
    obtain ⟨u, hu_unit, hu_norm, hu_inner⟩ := mem_jointMaximalNumericalRange_iff.mp h0
    have hsum_lim : Tendsto (fun n ↦ ∑ j, ‖⟪u n, B j (u n)⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero Finset.univ fun j _ ↦ ?_
      have hj := (hu_inner j).norm.pow 2
      simpa [PiLp.zero_apply] using hj
    have hvar_lim : Tendsto (fun n ↦ tupleVariance A (u n)) atTop (𝓝 (distScalarTuple A ^ 2)) := by
      have htarget : ‖columnOp B‖ ^ 2 - 0 = distScalarTuple A ^ 2 := by
        rw [sub_zero, norm_columnOp_centeredTuple]
      rw [← htarget]
      refine ((hu_norm.pow 2).sub hsum_lim).congr fun n ↦ ?_
      rw [← tupleVariance_centeredTuple (hu_unit n), tupleVariance_def]
    exact le_of_tendsto hvar_lim
      (Filter.Eventually.of_forall fun n ↦ le_supTupleVariance_of_norm_eq_one (hu_unit n))

/-- Equivalence of conditions (ii) and (iii) for nonempty operator tuples when
`1 < Module.rank ℂ H`: `(0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange (centeredTuple A)`
holds if and only if `distScalarTuple A = supOrthogPairNorm A`. -/
theorem zero_mem_jointMaximalNumericalRange_centeredTuple_iff_orthog [Nonempty ι] [Nontrivial H]
    (hrank : 1 < Module.rank ℂ H) (A : ι → H →L[ℂ] H) :
    (0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange (centeredTuple A) ↔
      distScalarTuple A = supOrthogPairNorm A := by
  set B : ι → H →L[ℂ] H := centeredTuple A
  constructor
  · intro h0
    refine le_antisymm ?_ (supOrthogPairNorm_le_distScalarTuple A)
    rw [← norm_columnOp_centeredTuple A]
    have hne : (orthogPairInnerSet A).Nonempty := orthogPairInnerSet_nonempty hrank A
    have hbdd : BddAbove ((‖·‖) '' orthogPairInnerSet A) :=
      bddAbove_image_norm_orthogPairInnerSet A
    rcases eq_or_lt_of_le (norm_nonneg (columnOp B)) with hB0 | hB_pos
    · rw [← hB0, supOrthogPairNorm_def]
      obtain ⟨w₀, hw₀⟩ := hne
      exact (norm_nonneg w₀).trans (le_csSup hbdd ⟨w₀, hw₀, rfl⟩)
    · obtain ⟨u, hu_unit, hu_norm, hu_inner⟩ := mem_jointMaximalNumericalRange_iff.mp h0
      set v : ℕ → PiLp 2 (fun _ : ι ↦ H) :=
        fun n ↦ WithLp.toLp 2 (fun j ↦ B j (u n) - ⟪u n, B j (u n)⟫_ℂ • u n)
      have huv_orth : ∀ n j, ⟪u n, v n j⟫_ℂ = 0 := fun n j ↦ by
        change ⟪u n, B j (u n) - ⟪u n, B j (u n)⟫_ℂ • u n⟫_ℂ = 0
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_unit n,
          RCLike.ofReal_one, one_pow, mul_one, sub_self]
      have hv_sq : ∀ n, ‖v n‖ ^ 2 = tupleVariance B (u n) := fun n ↦ by
        rw [PiLp.norm_sq_eq_of_L2, tupleVariance_eq_sum_norm_sub_sq (hu_unit n)]
      have hsum_lim : Tendsto (fun n ↦ ∑ j, ‖⟪u n, B j (u n)⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
        refine tendsto_finset_sum_zero Finset.univ fun j _ ↦ ?_
        simpa [PiLp.zero_apply] using (hu_inner j).norm.pow 2
      have hv_sq_lim : Tendsto (fun n ↦ ‖v n‖ ^ 2) atTop (𝓝 (‖columnOp B‖ ^ 2)) := by
        rw [show ‖columnOp B‖ ^ 2 = ‖columnOp B‖ ^ 2 - 0 by ring]
        refine ((hu_norm.pow 2).sub hsum_lim).congr fun n ↦ ?_
        rw [hv_sq n, tupleVariance_def]
      have hv_lim : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 ‖columnOp B‖) := by
        have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hv_sq_lim
        rw [Function.comp_def, Real.sqrt_sq (norm_nonneg (columnOp B))] at hsqrt
        exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
      refine le_of_tendsto hv_lim ?_
      filter_upwards [hv_lim.eventually (lt_mem_nhds hB_pos)] with n hn_pos
      set y : PiLp 2 (fun _ : ι ↦ H) := ((‖v n‖ : ℂ)⁻¹) • v n
      have hy_unit : ‖y‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_pos,
          inv_mul_cancel₀ hn_pos.ne']
      have huy_orth : ∀ j, ⟪u n, y j⟫_ℂ = 0 := fun j ↦ by
        change ⟪u n, ((‖v n‖ : ℂ)⁻¹) • v n j⟫_ℂ = 0
        rw [inner_smul_right, huv_orth n j, mul_zero]
      have hBv : ⟪columnOp B (u n), v n⟫_ℂ = ((‖v n‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_columnOp_apply, PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdecomp : B j (u n) = ⟪u n, B j (u n)⟫_ℂ • u n + v n j := by
          change B j (u n) = ⟪u n, B j (u n)⟫_ℂ • u n + (B j (u n) - ⟪u n, B j (u n)⟫_ℂ • u n)
          abel
        conv_lhs => rw [hdecomp]
        rw [inner_add_left, inner_smul_left, huv_orth n j, mul_zero, zero_add,
          inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
      have hBy : ⟪columnOp B (u n), y⟫_ℂ = (‖v n‖ : ℂ) := by
        change ⟪columnOp B (u n), ((‖v n‖ : ℂ)⁻¹) • v n⟫_ℂ = (‖v n‖ : ℂ)
        rw [inner_smul_right, hBv, Complex.ofReal_pow, sq,
          inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hn_pos.ne')]
      have hmem : (‖v n‖ : ℂ) ∈ orthogPairInnerSet A := by
        rw [← orthogPairInnerSet_centeredTuple A, mem_orthogPairInnerSet_iff]
        exact ⟨u n, y, hu_unit n, hy_unit, huy_orth, hBy.symm⟩
      rw [supOrthogPairNorm_def]
      have hnorm_eq : ‖(‖v n‖ : ℂ)‖ = ‖v n‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_pos]
      exact hnorm_eq ▸ le_csSup hbdd ⟨(‖v n‖ : ℂ), hmem, rfl⟩
  · intro heq
    have hB_sup : ‖columnOp B‖ = supOrthogPairNorm B := by
      rw [norm_columnOp_centeredTuple, supOrthogPairNorm_centeredTuple, heq]
    have hne : ((‖·‖) '' orthogPairInnerSet B).Nonempty :=
      (orthogPairInnerSet_nonempty hrank B).image _
    have hex : ∀ n : ℕ, ∃ (x : H) (y₀ : PiLp 2 (fun _ : ι ↦ H)),
        ‖x‖ = 1 ∧ ‖y₀‖ = 1 ∧ (∀ j, ⟪x, y₀ j⟫_ℂ = 0) ∧
          ‖columnOp B‖ - 1 / ((n : ℝ) + 1) < ‖⟪columnOp B x, y₀⟫_ℂ‖ := by
      intro n
      have hlt : supOrthogPairNorm B - 1 / ((n : ℝ) + 1) < supOrthogPairNorm B :=
        sub_lt_self _ (by positivity)
      rw [supOrthogPairNorm_def] at hlt hB_sup
      obtain ⟨r, ⟨w, hw, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
      obtain ⟨x, y₀, hx, hy₀, hxy₀, rfl⟩ := mem_orthogPairInnerSet_iff.mp hw
      dsimp only at hr
      exact ⟨x, y₀, hx, hy₀, hxy₀, by linarith⟩
    choose x y₀ hx_unit hy₀_unit hxy₀_orth hgt using hex
    set c : ℕ → ℂ := fun n ↦ ⟪columnOp B (x n), y₀ n⟫_ℂ
    set ω : ℕ → ℂ := fun n ↦ if c n = 0 then 1 else (‖c n‖ : ℂ)⁻¹ * conj (c n)
    have hω_norm : ∀ n, ‖ω n‖ = 1 := fun n ↦ by
      dsimp only [ω]
      split_ifs with hc0
      · simp
      · have hc_pos : 0 < ‖c n‖ := norm_pos_iff.mpr hc0
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
          RCLike.norm_conj, inv_mul_cancel₀ hc_pos.ne']
    have hω_mul : ∀ n, ω n * c n = (‖c n‖ : ℂ) := fun n ↦ by
      dsimp only [ω]
      split_ifs with hc0
      · simp [hc0]
      · have hne_c : (‖c n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
        have hconj : conj (c n) * c n = (‖c n‖ : ℂ) * (‖c n‖ : ℂ) := by
          rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, sq, Complex.ofReal_mul]
        rw [mul_assoc, hconj, inv_mul_cancel_left₀ hne_c]
    set y : ℕ → PiLp 2 (fun _ : ι ↦ H) := fun n ↦ ω n • y₀ n
    have hy_unit : ∀ n, ‖y n‖ = 1 := fun n ↦ by
      rw [norm_smul, hω_norm n, hy₀_unit n, mul_one]
    have hxy_orth : ∀ n j, ⟪x n, y n j⟫_ℂ = 0 := fun n j ↦ by
      change ⟪x n, ω n • y₀ n j⟫_ℂ = 0
      rw [inner_smul_right, hxy₀_orth n j, mul_zero]
    have hBy_inner : ∀ n, ⟪columnOp B (x n), y n⟫_ℂ = (‖c n‖ : ℂ) := fun n ↦ by
      change ⟪columnOp B (x n), ω n • y₀ n⟫_ℂ = (‖c n‖ : ℂ)
      rw [inner_smul_right, hω_mul n]
    have hc_le_Bx : ∀ n, ‖c n‖ ≤ ‖columnOp B (x n)‖ := fun n ↦ by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (columnOp B (x n)) (y₀ n)
      rw [hy₀_unit n, mul_one] at hcs
      exact hcs
    have hBx_le_B : ∀ n, ‖columnOp B (x n)‖ ≤ ‖columnOp B‖ := fun n ↦ by
      simpa [hx_unit n] using (columnOp B).le_opNorm (x n)
    have hlow_lim : Tendsto (fun n : ℕ ↦ ‖columnOp B‖ - 1 / ((n : ℝ) + 1)) atTop
        (𝓝 ‖columnOp B‖) := by
      simpa using (tendsto_const_nhds (x := ‖columnOp B‖)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hc_lim : Tendsto (fun n ↦ ‖c n‖) atTop (𝓝 ‖columnOp B‖) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
        (fun n ↦ (hgt n).le) (fun n ↦ (hc_le_Bx n).trans (hBx_le_B n))
    have hBx_lim : Tendsto (fun n ↦ ‖columnOp B (x n)‖) atTop (𝓝 ‖columnOp B‖) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
        (fun n ↦ (hgt n).le.trans (hc_le_Bx n)) hBx_le_B
    have hdiff_sq : ∀ n, ‖columnOp B (x n) - (‖columnOp B‖ : ℂ) • y n‖ ^ 2 =
        ‖columnOp B (x n)‖ ^ 2 - 2 * ‖columnOp B‖ * ‖c n‖ + ‖columnOp B‖ ^ 2 := fun n ↦ by
      have hns := @norm_sub_sq ℂ _ _ _ _ (columnOp B (x n)) ((‖columnOp B‖ : ℂ) • y n)
      have hre : RCLike.re ⟪columnOp B (x n), (‖columnOp B‖ : ℂ) • y n⟫_ℂ =
          ‖columnOp B‖ * ‖c n‖ := by
        rw [inner_smul_right, hBy_inner n, ← Complex.ofReal_mul, RCLike.re_to_complex,
          Complex.ofReal_re]
      have hyn : ‖(‖columnOp B‖ : ℂ) • y n‖ = ‖columnOp B‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg (columnOp B)), hy_unit n, mul_one]
      rw [hre, hyn] at hns
      linarith
    have hdiff_lim : Tendsto (fun n ↦ ‖columnOp B (x n) - (‖columnOp B‖ : ℂ) • y n‖ ^ 2) atTop
        (𝓝 0) := by
      have htarget : ‖columnOp B‖ ^ 2 - 2 * ‖columnOp B‖ * ‖columnOp B‖ + ‖columnOp B‖ ^ 2 = 0 :=
        by ring
      rw [← htarget]
      exact ((((hBx_lim.pow 2).sub (hc_lim.const_mul (2 * ‖columnOp B‖))).add_const
        (‖columnOp B‖ ^ 2))).congr fun n ↦ (hdiff_sq n).symm
    refine mem_jointMaximalNumericalRange_iff.mpr ⟨x, hx_unit, hBx_lim, fun j ↦ ?_⟩
    rw [PiLp.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have hj_le : ∀ n, ‖⟪x n, B j (x n)⟫_ℂ‖ ^ 2 ≤
        ‖columnOp B (x n) - (‖columnOp B‖ : ℂ) • y n‖ ^ 2 := fun n ↦ by
      have hinner_eq : ⟪x n, B j (x n)⟫_ℂ =
          ⟪x n, (columnOp B (x n) - (‖columnOp B‖ : ℂ) • y n) j⟫_ℂ := by
        rw [PiLp.sub_apply, PiLp.smul_apply, columnOp_apply, inner_sub_right, inner_smul_right,
          hxy_orth n j, mul_zero, sub_zero]
      have hcs : ‖⟪x n, B j (x n)⟫_ℂ‖ ≤ ‖(columnOp B (x n) - (‖columnOp B‖ : ℂ) • y n) j‖ := by
        rw [hinner_eq]
        simpa [hx_unit n] using
          norm_inner_le_norm (x n) ((columnOp B (x n) - (‖columnOp B‖ : ℂ) • y n) j)
      refine (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans ?_
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum
        (fun i _ ↦ sq_nonneg ‖(columnOp B (x n) - (‖columnOp B‖ : ℂ) • y n) i‖)
        (Finset.mem_univ j)
    have hj_sq_lim : Tendsto (fun n ↦ ‖⟪x n, B j (x n)⟫_ℂ‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
        (fun n ↦ sq_nonneg _) hj_le
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hj_sq_lim
    rw [Function.comp_def, Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Full three-way equivalence characterizing when the variance-distance formula holds for a
nonempty tuple of continuous linear operators on an inner product space with
`1 < Module.rank ℂ H`. -/
theorem distScalarTuple_tfae [Nonempty ι] [Nontrivial H] (hrank : 1 < Module.rank ℂ H)
    (A : ι → H →L[ℂ] H) :
    List.TFAE [
      distScalarTuple A ^ 2 = supTupleVariance A,
      (0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange (centeredTuple A),
      distScalarTuple A = supOrthogPairNorm A] := by
  tfae_have 1 ↔ 2 := distScalarTuple_sq_eq_supTupleVariance_iff_zero_mem A
  tfae_have 2 ↔ 3 := zero_mem_jointMaximalNumericalRange_centeredTuple_iff_orthog hrank A
  tfae_finish

end Theorem7

/-! ### 3. Birkhoff–James Orthogonality Under Convexity of $W_0(\boldsymbol{A})$ (Proposition 8) -/

section Proposition8

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pythagorean lower bound from `(0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange A`:
for every scalar tuple `z : EuclideanSpace ℂ ι`,
`‖columnOp A‖ ^ 2 + ‖z‖ ^ 2 ≤ ‖columnOp (shiftScalar A z)‖ ^ 2`. -/
theorem norm_columnOp_sq_add_norm_sq_le_shiftScalar {A : ι → H →L[ℂ] H}
    (h0 : (0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange A) (z : EuclideanSpace ℂ ι) :
    ‖columnOp A‖ ^ 2 + ‖z‖ ^ 2 ≤ ‖columnOp (shiftScalar A z)‖ ^ 2 := by
  obtain ⟨u, hu_unit, hu_norm, hu_inner⟩ := mem_jointMaximalNumericalRange_iff.mp h0
  have hre_lim : Tendsto
      (fun n ↦ RCLike.re (∑ j, z j * conj ⟪u n, A j (u n)⟫_ℂ)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ∑ j, z j * conj ⟪u n, A j (u n)⟫_ℂ) atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero Finset.univ fun j _ ↦ ?_
      have hj := ((continuous_star.continuousAt.tendsto).comp (hu_inner j)).const_mul (z j)
      simpa [PiLp.zero_apply] using hj
    have hre := (RCLike.continuous_re (K := ℂ)).continuousAt.tendsto.comp hsum
    rwa [Function.comp_def, map_zero] at hre
  have hshift_sq : ∀ n : ℕ, ‖columnOp (shiftScalar A z) (u n)‖ ^ 2 =
      ‖columnOp A (u n)‖ ^ 2 - 2 * RCLike.re (∑ j, z j * conj ⟪u n, A j (u n)⟫_ℂ) +
        ‖z‖ ^ 2 := fun n ↦ by
    rw [columnOp_shiftScalar, sub_apply]
    have hns := @norm_sub_sq ℂ _ _ _ _ (columnOp A (u n)) (columnOp (scalarTuple z) (u n))
    have hinner : ⟪columnOp A (u n), columnOp (scalarTuple z) (u n)⟫_ℂ =
        ∑ j, z j * conj ⟪u n, A j (u n)⟫_ℂ := by
      rw [inner_columnOp_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [columnOp_apply, scalarTuple_apply, smul_apply, id_apply, inner_smul_right,
        inner_conj_symm]
    rw [hinner, norm_columnOp_scalarTuple_apply, hu_unit n, mul_one] at hns
    exact hns
  have hlim : Tendsto (fun n ↦ ‖columnOp (shiftScalar A z) (u n)‖ ^ 2) atTop
      (𝓝 (‖columnOp A‖ ^ 2 + ‖z‖ ^ 2)) := by
    have htarget : ‖columnOp A‖ ^ 2 - 2 * 0 + ‖z‖ ^ 2 = ‖columnOp A‖ ^ 2 + ‖z‖ ^ 2 := by ring
    rw [← htarget]
    exact (((hu_norm.pow 2).sub (hre_lim.const_mul 2)).add_const (‖z‖ ^ 2)).congr
      fun n ↦ (hshift_sq n).symm
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
  have hop : ‖columnOp (shiftScalar A z) (u n)‖ ≤ ‖columnOp (shiftScalar A z)‖ := by
    simpa [hu_unit n] using (columnOp (shiftScalar A z)).le_opNorm (u n)
  exact pow_le_pow_left₀ (norm_nonneg _) hop 2

/-- Membership `(0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange A` implies Birkhoff–James
orthogonality of `A` to `ℂ^ι • I` without any convexity assumption. -/
theorem isBirkhoffJamesOrthogonalToScalars_of_zero_mem {A : ι → H →L[ℂ] H}
    (h0 : (0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange A) :
    IsBirkhoffJamesOrthogonalToScalars A := by
  rw [isBirkhoffJamesOrthogonalToScalars_iff]
  intro z
  have hsq := norm_columnOp_sq_add_norm_sq_le_shiftScalar h0 z
  nlinarith [sq_nonneg ‖z‖, norm_nonneg (columnOp A), norm_nonneg (columnOp (shiftScalar A z))]

private lemma clm_euclideanSpace_apply_eq_sum [DecidableEq ι] (f : EuclideanSpace ℂ ι →L[ℂ] ℂ)
    (y : EuclideanSpace ℂ ι) :
    f y = ∑ j, f (EuclideanSpace.single j 1) * y j := by
  have hy : y = ∑ j : ι, y j • EuclideanSpace.single j (1 : ℂ) := by
    ext k
    have hk : ∀ v : EuclideanSpace ℂ ι, v k = ⟪EuclideanSpace.single k (1 : ℂ), v⟫_ℂ := fun v ↦ by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [hk, hk, inner_sum]
    simp [inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Hahn–Banach characterization of Birkhoff–James orthogonality to scalar tuples when
`jointMaximalNumericalRange A` is convex: `∀ z, ‖columnOp A‖ ≤ ‖columnOp (shiftScalar A z)‖` holds
if and only if `(0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange A`. -/
theorem isBirkhoffJamesOrthogonalToScalars_iff_zero_mem [Nontrivial H] {A : ι → H →L[ℂ] H}
    (hconv : Convex ℝ (jointMaximalNumericalRange A)) :
    IsBirkhoffJamesOrthogonalToScalars A ↔
      (0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange A := by
  refine ⟨fun hBJ ↦ ?_, isBirkhoffJamesOrthogonalToScalars_of_zero_mem⟩
  classical
  rw [isBirkhoffJamesOrthogonalToScalars_iff] at hBJ
  by_contra h0_not_mem
  have hA_pos : 0 < ‖columnOp A‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (columnOp A)) with h0 | hpos
    · exfalso
      obtain ⟨v, hv⟩ := exists_ne (0 : H)
      set x₀ : H := (‖v‖⁻¹ : ℝ) • v
      have hx₀ : ‖x₀‖ = 1 := by
        simp [x₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hcol_x₀ : ‖columnOp A x₀‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        have hle := (columnOp A).le_opNorm x₀
        rw [← h0, zero_mul] at hle
        exact hle
      refine h0_not_mem (mem_jointMaximalNumericalRange_iff.mpr
        ⟨fun _ ↦ x₀, fun _ ↦ hx₀, by simp [hcol_x₀, ← h0], fun j ↦ ?_⟩)
      have hAj : A j x₀ = 0 := by
        have hsq : ‖A j x₀‖ ^ 2 ≤ 0 := by
          have hsum := norm_columnOp_apply_sq A x₀
          rw [hcol_x₀, zero_pow two_ne_zero] at hsum
          exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖A i x₀‖)
            (Finset.mem_univ j)).trans hsum.symm.le
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A j x₀)])
      simp [PiLp.zero_apply, hAj]
    · exact hpos
  obtain ⟨f, δ, hf0, hf_gt⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ)
    hconv (isClosed_jointMaximalNumericalRange A) h0_not_mem
  rw [map_zero, RCLike.re_to_complex, Complex.zero_re] at hf0
  set u : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun j ↦ f (EuclideanSpace.single j 1))
  obtain ⟨y₀, hy₀⟩ := jointMaximalNumericalRange_nonempty A
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hgt := hf_gt y₀ hy₀
    rw [clm_euclideanSpace_apply_eq_sum f y₀] at hgt
    have hsum0 : ∑ j, f (EuclideanSpace.single j 1) * y₀ j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : u j = 0 := by rw [hu0]; rfl
      change f (EuclideanSpace.single j 1) = 0 at hj
      rw [hj, zero_mul]
    rw [hsum0, RCLike.re_to_complex, Complex.zero_re] at hgt
    linarith
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  set w : EuclideanSpace ℂ ι := (‖u‖⁻¹ : ℝ) • u
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  set τ : ℝ := δ / ‖u‖
  have hτ_pos : 0 < τ := div_pos hf0 hu_pos
  have hsep : ∀ y ∈ jointMaximalNumericalRange A,
      τ < RCLike.re (∑ j, w j * y j) := fun y hy ↦ by
    have hwy : ∑ j, w j * y j = ((‖u‖⁻¹ : ℝ) : ℂ) * f y := by
      rw [clm_euclideanSpace_apply_eq_sum f y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((‖u‖⁻¹ : ℝ) • u j) * y j = ((‖u‖⁻¹ : ℝ) : ℂ) * (u j * y j)
      rw [Complex.real_smul, mul_assoc]
    dsimp only [τ]
    rw [hwy, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left (by simpa [RCLike.re_to_complex] using hf_gt y hy)
      (inv_pos.mpr hu_pos)
  set wc : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun j ↦ conj (w j))
  have hwc_norm : ‖wc‖ = 1 := by
    have hsq : ‖wc‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖conj (w j)‖ ^ 2 = ‖w j‖ ^ 2
      rw [RCLike.norm_conj]
    rw [hw_norm, one_pow] at hsq
    nlinarith [norm_nonneg wc]
  have hτ_lt_A : τ < ‖columnOp A‖ := by
    have hinner : ∑ j, w j * y₀ j = ⟪wc, y₀⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change w j * y₀ j = y₀ j * conj (conj (w j))
      rw [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    have hy₀_norm : ‖y₀‖ ≤ ‖columnOp A‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        jointMaximalNumericalRange_subset_closedBall A hy₀
    calc τ < RCLike.re (∑ j, w j * y₀ j) := hsep y₀ hy₀
      _ = RCLike.re ⟪wc, y₀⟫_ℂ := by rw [hinner]
      _ ≤ ‖⟪wc, y₀⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖wc‖ * ‖y₀‖ := norm_inner_le_norm wc y₀
      _ ≤ ‖columnOp A‖ := by rw [hwc_norm, one_mul]; exact hy₀_norm
  set S : Set H := {x : H | ‖x‖ = 1 ∧ RCLike.re (∑ j, w j * ⟪x, A j x⟫_ℂ) ≤ τ / 2}
  have hS_bdd : BddAbove ((fun x ↦ ‖columnOp A x‖) '' S) := by
    refine ⟨‖columnOp A‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa [hx.1] using (columnOp A).le_opNorm x
  set η : ℝ := sSup ((fun x ↦ ‖columnOp A x‖) '' S)
  have hη_nonneg : 0 ≤ η := by
    rcases S.eq_empty_or_nonempty with hS_empty | ⟨x₀, hx₀⟩
    · simp [η, hS_empty]
    · exact (norm_nonneg (columnOp A x₀)).trans (le_csSup hS_bdd ⟨x₀, hx₀, rfl⟩)
  have hη_lt : η < ‖columnOp A‖ := by
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · simpa [η, hS_empty] using hA_pos
    · have hη_le : η ≤ ‖columnOp A‖ := csSup_le (hS_ne.image _) <| by
        rintro _ ⟨x, hx, rfl⟩
        simpa [hx.1] using (columnOp A).le_opNorm x
      refine lt_of_le_of_ne hη_le fun hη_eq ↦ ?_
      have hex : ∀ n : ℕ, ∃ v : H, v ∈ S ∧
          ‖columnOp A‖ - 1 / ((n : ℝ) + 1) < ‖columnOp A v‖ := by
        intro n
        have hlt : η - 1 / ((n : ℝ) + 1) < η := sub_lt_self _ (by positivity)
        obtain ⟨r, ⟨v, hv, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (hS_ne.image _) hlt
        dsimp only at hr
        rw [hη_eq] at hr
        exact ⟨v, hv, hr⟩
      choose v hv_mem hv_gt using hex
      have hv_norm : Tendsto (fun n ↦ ‖columnOp A (v n)‖) atTop (𝓝 ‖columnOp A‖) := by
        have hlow : Tendsto (fun n : ℕ ↦ ‖columnOp A‖ - 1 / ((n : ℝ) + 1)) atTop
            (𝓝 ‖columnOp A‖) := by
          simpa using (tendsto_const_nhds (x := ‖columnOp A‖)).sub
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
          (fun n ↦ (hv_gt n).le)
          (fun n ↦ by simpa [(hv_mem n).1] using (columnOp A).le_opNorm (v n))
      set q : ℕ → EuclideanSpace ℂ ι :=
        fun n ↦ WithLp.toLp 2 (fun j ↦ ⟪v n, A j (v n)⟫_ℂ)
      have hq_ball : ∀ n, q n ∈ Metric.closedBall (0 : EuclideanSpace ℂ ι) ‖columnOp A‖ :=
        fun n ↦ jointNumericalRange_subset_closedBall A
          (mem_jointNumericalRange_iff.mpr ⟨v n, (hv_mem n).1, fun _ ↦ rfl⟩)
      obtain ⟨z₀, -, φ, hφ, hφ_lim⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℂ ι) ‖columnOp A‖).tendsto_subseq hq_ball
      have hφ_coord : ∀ j, Tendsto (fun m ↦ ⟪v (φ m), A j (v (φ m))⟫_ℂ) atTop (𝓝 (z₀ j)) :=
        fun j ↦ (PiLp.continuous_apply 2 _ j).continuousAt.tendsto.comp hφ_lim
      have hz₀_mem : z₀ ∈ jointMaximalNumericalRange A :=
        mem_jointMaximalNumericalRange_iff.mpr
          ⟨v ∘ φ, fun m ↦ (hv_mem (φ m)).1, hv_norm.comp hφ.tendsto_atTop, hφ_coord⟩
      have hre_lim : Tendsto
          (fun m ↦ RCLike.re (∑ j, w j * ⟪v (φ m), A j (v (φ m))⟫_ℂ)) atTop
          (𝓝 (RCLike.re (∑ j, w j * z₀ j))) :=
        (RCLike.continuous_re (K := ℂ)).continuousAt.tendsto.comp
          (tendsto_finset_sum_nhds Finset.univ fun j _ ↦ (hφ_coord j).const_mul (w j))
      have hle_half : RCLike.re (∑ j, w j * z₀ j) ≤ τ / 2 :=
        le_of_tendsto hre_lim (Filter.Eventually.of_forall fun m ↦ (hv_mem (φ m)).2)
      linarith [hsep z₀ hz₀_mem]
  set μ : ℝ := min (τ / 2) ((‖columnOp A‖ - η) / 2)
  have hμ_pos : 0 < μ := lt_min (half_pos hτ_pos) (half_pos (sub_pos.mpr hη_lt))
  have hμ_le_τ : μ ≤ τ / 2 := min_le_left _ _
  have hμ_le_gap : μ ≤ (‖columnOp A‖ - η) / 2 := min_le_right _ _
  have hμ_lt_A : μ < ‖columnOp A‖ := by linarith
  set w₀ : EuclideanSpace ℂ ι := μ • wc
  have hw₀_norm : ‖w₀‖ = μ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ_pos, hwc_norm, mul_one]
  set M : ℝ := max (η + μ) (Real.sqrt (‖columnOp A‖ ^ 2 - μ ^ 2))
  have hM_nonneg : 0 ≤ M := le_max_of_le_left (by linarith)
  have hM_lt : M < ‖columnOp A‖ := by
    refine max_lt (by linarith) ?_
    have hpos : 0 < ‖columnOp A‖ ^ 2 - μ ^ 2 := by nlinarith [hA_pos, hμ_pos, hμ_lt_A]
    have hlt : ‖columnOp A‖ ^ 2 - μ ^ 2 < ‖columnOp A‖ ^ 2 := by nlinarith [hμ_pos]
    calc Real.sqrt (‖columnOp A‖ ^ 2 - μ ^ 2) < Real.sqrt (‖columnOp A‖ ^ 2) :=
          Real.sqrt_lt_sqrt hpos.le hlt
      _ = ‖columnOp A‖ := Real.sqrt_sq (norm_nonneg (columnOp A))
  have hunit_bd : ∀ x : H, ‖x‖ = 1 → ‖columnOp (shiftScalar A w₀) x‖ ≤ M := by
    intro x hx
    by_cases hxS : x ∈ S
    · have hx_le_η : ‖columnOp A x‖ ≤ η := le_csSup hS_bdd ⟨x, hxS, rfl⟩
      calc ‖columnOp (shiftScalar A w₀) x‖
          = ‖columnOp A x - columnOp (scalarTuple w₀) x‖ := by rw [columnOp_shiftScalar, sub_apply]
        _ ≤ ‖columnOp A x‖ + ‖columnOp (scalarTuple w₀) x‖ := norm_sub_le _ _
        _ = ‖columnOp A x‖ + μ := by rw [norm_columnOp_scalarTuple_apply, hx, mul_one, hw₀_norm]
        _ ≤ η + μ := by linarith
        _ ≤ M := le_max_left _ _
    · have hx_gt : τ / 2 < RCLike.re (∑ j, w j * ⟪x, A j x⟫_ℂ) := by
        by_contra hle
        exact hxS ⟨hx, not_lt.mp hle⟩
      have hsq : ‖columnOp (shiftScalar A w₀) x‖ ^ 2 ≤ ‖columnOp A‖ ^ 2 - μ ^ 2 := by
        rw [columnOp_shiftScalar, sub_apply]
        have hns := @norm_sub_sq ℂ _ _ _ _ (columnOp A x) (columnOp (scalarTuple w₀) x)
        have hinner : RCLike.re ⟪columnOp A x, columnOp (scalarTuple w₀) x⟫_ℂ =
            μ * RCLike.re (∑ j, w j * ⟪x, A j x⟫_ℂ) := by
          rw [inner_columnOp_apply]
          have hsum : ∑ j, ⟪A j x, columnOp (scalarTuple w₀) x j⟫_ℂ =
              (μ : ℂ) * conj (∑ j, w j * ⟪x, A j x⟫_ℂ) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [columnOp_apply, scalarTuple_apply, smul_apply, id_apply, inner_smul_right,
              ← inner_conj_symm x (A j x)]
            have hw₀j : w₀ j = (μ : ℂ) * conj (w j) := by
              change (μ • wc) j = _
              rw [PiLp.smul_apply, Complex.real_smul]
            rw [hw₀j, mul_assoc]
            refine congrArg ((μ : ℂ) * ·) ?_
            change conj (w j) * ⟪A j x, x⟫_ℂ = conj (w j * conj ⟪A j x, x⟫_ℂ)
            rw [map_mul, starRingEnd_self_apply]
          rw [hsum, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.conj_re, RCLike.re_to_complex]
        have hop_x : ‖columnOp A x‖ ^ 2 ≤ ‖columnOp A‖ ^ 2 := by
          have h := (columnOp A).le_opNorm x
          rw [hx, mul_one] at h
          exact pow_le_pow_left₀ (norm_nonneg _) h 2
        rw [hinner, norm_columnOp_scalarTuple_apply, hx, mul_one, hw₀_norm] at hns
        nlinarith
      exact (Real.le_sqrt_of_sq_le hsq).trans (le_max_right _ _)
  have hop_le : ‖columnOp (shiftScalar A w₀)‖ ≤ M := by
    refine opNorm_le_bound _ hM_nonneg fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      set u₀ : H := ((‖y‖ : ℂ)⁻¹) • y
      have hu₀ : ‖u₀‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos,
          inv_mul_cancel₀ hy_pos.ne']
      have hbd := hunit_bd u₀ hu₀
      dsimp only [u₀] at hbd
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy_pos] at hbd
      exact ((inv_mul_le_iff₀ hy_pos).mp hbd).trans_eq (mul_comm _ _)
  linarith [hBJ w₀]

end Proposition8

/-! ### 4. Convexity Criterion and Toeplitz Operator Tuples (Corollaries 9 and 10) -/

section Corollaries

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If the joint maximal numerical range $W_0(\boldsymbol{A}^0)$ of the centered tuple is convex,
then $\sup_{\|x\|=1} \mathrm{var}_x(\boldsymbol{A}) = \mathrm{dist}(\boldsymbol{A},
\mathbb{C}^d \boldsymbol{I})^2$. -/
theorem supTupleVariance_eq_distScalarTuple_sq_of_convex [Nontrivial H] {A : ι → H →L[ℂ] H}
    (hconv : Convex ℝ (jointMaximalNumericalRange (centeredTuple A))) :
    supTupleVariance A = distScalarTuple A ^ 2 := by
  have h0 : (0 : EuclideanSpace ℂ ι) ∈ jointMaximalNumericalRange (centeredTuple A) :=
    (isBirkhoffJamesOrthogonalToScalars_iff_zero_mem hconv).mp
      (isBirkhoffJamesOrthogonalToScalars_centeredTuple A)
  exact ((distScalarTuple_sq_eq_supTupleVariance_iff_zero_mem A).mpr h0).symm

/-- The centered tuple of any finite family of Toeplitz operators on `TauCeti.HardySpace` is again
a family of Toeplitz operators with shifted $L^\infty(\mathbb{T})$ symbols. -/
theorem centeredTuple_toeplitz
    (φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    centeredTuple (fun j ↦ TauCeti.toeplitz (φ j)) =
      fun j ↦ TauCeti.toeplitz (φ j - algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
        (bestScalarApprox (fun i ↦ TauCeti.toeplitz (φ i)) j)) := by
  funext j
  rw [centeredTuple_apply, HardyToeplitz.toeplitz_sub_smul_id]

/-- For every finite tuple of Toeplitz operators $(T_{\varphi_j})_{j \in \iota}$ on
`TauCeti.HardySpace`, the squared distance to scalar tuples equals the supremum variance:
`distScalarTuple (fun j ↦ TauCeti.toeplitz (φ j)) ^ 2` equals
`supTupleVariance (fun j ↦ TauCeti.toeplitz (φ j))`. -/
theorem distScalarTuple_sq_eq_supTupleVariance_toeplitz
    (φ : ι → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    distScalarTuple (fun j ↦ TauCeti.toeplitz (φ j)) ^ 2 =
      supTupleVariance (fun j ↦ TauCeti.toeplitz (φ j)) := by
  refine (supTupleVariance_eq_distScalarTuple_sq_of_convex ?_).symm
  rw [centeredTuple_toeplitz]
  exact HardyToeplitz.convex_jointMaximalNumericalRange_toeplitz _

/-- Concrete non-commuting Toeplitz instantiation: the unilateral shift `S` and its adjoint `S*` on
`TauCeti.HardySpace` do not commute, yet satisfy the variance-distance identity. -/
theorem distScalarTuple_sq_eq_supTupleVariance_unilateralShift_pair :
    HardyToeplitz.unilateralShift ∘L HardyToeplitz.unilateralShift.adjoint ≠
      HardyToeplitz.unilateralShift.adjoint ∘L HardyToeplitz.unilateralShift ∧
    distScalarTuple ![HardyToeplitz.unilateralShift, HardyToeplitz.unilateralShift.adjoint] ^ 2 =
      supTupleVariance ![HardyToeplitz.unilateralShift, HardyToeplitz.unilateralShift.adjoint] := by
  refine ⟨HardyToeplitz.unilateralShift_comp_adjoint_ne_adjoint_comp, ?_⟩
  set φ : Fin 2 → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
    ![fourierLp (T := 1) ∞ 1, fourierLp (T := 1) ∞ (-1)]
  have hpair : (![HardyToeplitz.unilateralShift, HardyToeplitz.unilateralShift.adjoint] :
      Fin 2 → TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) =
        fun j ↦ TauCeti.toeplitz (φ j) := by
    funext j
    fin_cases j
    · exact HardyToeplitz.unilateralShift_def
    · exact HardyToeplitz.adjoint_unilateralShift
  rw [hpair]
  exact distScalarTuple_sq_eq_supTupleVariance_toeplitz φ

end Corollaries

end Papers.arxiv_2206_01503
