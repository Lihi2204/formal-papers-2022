module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Xin Liu, "The Exactness of the
   $\ell_1$ Penalty Function for a Class of Mathematical Programs with Generalized
   Complementarity Constraints", arXiv:2206.04844, https://arxiv.org/abs/2206.04844, DOI:
   https://doi.org/10.1016/j.fmre.2023.04.006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04844.GeneralExactPenalty
public import Papers.arxiv_2206_04844.PolyhedralProducts
import Papers.arxiv_2206_04844.FullExactPenalty

/-!
# Exact $\ell_1$ Penalty Theory for MPGCCs

Formalization of Hu--Liu (`arXiv:2206.04844`), *The Exactness of the $\ell_1$ Penalty Function for
a Class of Mathematical Programs with Generalized Complementarity Constraints*
(`L1EP-submit.tex`), specializing `FullExactPenalty` to the
MPGCC model `(P)` / `(P_\beta)`, the LPCC specialization, and the Section 4 multi-constraint
extension.

## Main declarations

- **MPGCC `(P)` and `(P_\beta)`**: `Papers.arxiv_2206_04844.mpgccOmega`,
  `Papers.arxiv_2206_04844.mpgccOmega_def`,
  `Papers.arxiv_2206_04844.mem_mpgccOmega_iff`,
  `Papers.arxiv_2206_04844.mem_mpgccOmega_iff_coords`,
  `Papers.arxiv_2206_04844.isCompact_mpgccOmega_of_isCompact`,
  `Papers.arxiv_2206_04844.compPenalty`,
  `Papers.arxiv_2206_04844.compPenalty_def`,
  `Papers.arxiv_2206_04844.compPenalty_apply`,
  `Papers.arxiv_2206_04844.compPenalty_finTwo`,
  `Papers.arxiv_2206_04844.compPenalty_finThree`,
  `Papers.arxiv_2206_04844.isMultiAffineLp_compPenalty`,
  `Papers.arxiv_2206_04844.compPenalty_nonneg`,
  `Papers.arxiv_2206_04844.compPenalty_eq_zero_iff`,
  `Papers.arxiv_2206_04844.mpgccFeasibleSet`,
  `Papers.arxiv_2206_04844.mpgccFeasibleSet_def`,
  `Papers.arxiv_2206_04844.mem_mpgccFeasibleSet_iff`,
  `Papers.arxiv_2206_04844.mpgccFeasibleSet_eq_complementarity`,
  `Papers.arxiv_2206_04844.mpgccOptSet`,
  `Papers.arxiv_2206_04844.mpgccOptSet_def`,
  `Papers.arxiv_2206_04844.mem_mpgccOptSet_iff`,
  `Papers.arxiv_2206_04844.mpgccPenaltyOptSet`,
  `Papers.arxiv_2206_04844.mpgccPenaltyOptSet_def`,
  `Papers.arxiv_2206_04844.mem_mpgccPenaltyOptSet_iff`,
  `Papers.arxiv_2206_04844.mpgccExtremeOptSet`,
  `Papers.arxiv_2206_04844.mpgccExtremeOptSet_def`,
  `Papers.arxiv_2206_04844.mem_mpgccExtremeOptSet_iff`,
  `Papers.arxiv_2206_04844.mpgccExtremePenaltyOptSet`,
  `Papers.arxiv_2206_04844.mpgccExtremePenaltyOptSet_def`,
  `Papers.arxiv_2206_04844.mem_mpgccExtremePenaltyOptSet_iff`,
  `Papers.arxiv_2206_04844.mpgccExactThreshold`,
  `Papers.arxiv_2206_04844.mpgccExactThreshold_def`,
  `Papers.arxiv_2206_04844.mpgccExactThreshold_pos`.
- **Section 3 theorems, LPCC specialization, and Section 4 extension**:
  `Papers.arxiv_2206_04844.mpgcc_penaltyOptSet_nonempty`,
  `Papers.arxiv_2206_04844.mpgcc_extreme_optimal`,
  `Papers.arxiv_2206_04844.mpgcc_partial_exact_penalty_of_threshold_le`,
  `Papers.arxiv_2206_04844.mpgcc_partial_exact_penalty`,
  `Papers.arxiv_2206_04844.mpgcc_extremeOptSet_eq_extremePenaltyOptSet`,
  `Papers.arxiv_2206_04844.mpgcc_atMostOne_not_extreme`,
  `Papers.arxiv_2206_04844.mpgcc_one_not_extreme_of_partial`,
  `Papers.arxiv_2206_04844.mpgcc_one_not_extreme`,
  `Papers.arxiv_2206_04844.mpgcc_exact_penalty_of_partial`,
  `Papers.arxiv_2206_04844.mpgcc_exact_penalty_of_threshold_le`,
  `Papers.arxiv_2206_04844.mpgcc_exact_penalty`,
  `Papers.arxiv_2206_04844.isMultiAffineLp_of_affineMap`,
  `Papers.arxiv_2206_04844.lpcc_exact_penalty`,
  `Papers.arxiv_2206_04844.conclusions_multiaffine_exact_penalty`.

## Source correspondence

Source: `L1EP-submit.tex` (`arXiv:2206.04844v1`):
- Section 1 (Eq. (1.4), Eq. (P), Eq. (P$_\beta$)), Section 1.3 (`L1EP-submit.tex:133–181, 208`):
  `mpgccOmega`, `compPenalty`, `compPenalty_finTwo`, `compPenalty_finThree`,
  `mpgccFeasibleSet`, `mpgccOptSet`, `mpgccPenaltyOptSet`, `mpgccExtremeOptSet`,
  `mpgccExtremePenaltyOptSet`, `mpgccExactThreshold`.
- Assumption 1 (`L1EP-submit.tex:321–323`): `isCompact_mpgccOmega_of_isCompact`.
- Lemma 1 (`L1EP-submit.tex:329–345`): `mpgcc_penaltyOptSet_nonempty`, `mpgcc_extreme_optimal`.
- Theorem 2 (`L1EP-submit.tex:349–368`): `mpgcc_partial_exact_penalty_of_threshold_le`,
  `mpgcc_partial_exact_penalty`, `mpgcc_extremeOptSet_eq_extremePenaltyOptSet`.
- Lemma 2 (`L1EP-submit.tex:372–382`): `mpgcc_atMostOne_not_extreme`,
  `mpgcc_one_not_extreme_of_partial`, `mpgcc_one_not_extreme`.
- Theorem 3 (`L1EP-submit.tex:386–401`): `mpgcc_exact_penalty_of_partial`,
  `mpgcc_exact_penalty_of_threshold_le`, `mpgcc_exact_penalty`.
- Section 1 (Eq. (1.1), `L1EP-submit.tex:109, 196, 202`), Section 4
  (`L1EP-submit.tex:405, 409–415`) (LPCC coverage and general multi-affine extension):
  `lpcc_exact_penalty`, `conclusions_multiaffine_exact_penalty`.

## Formalization notes

- In Theorem 2, Lemma 2, and Theorem 3 (`L1EP-submit.tex`, `arXiv:2206.04844v1`), the proof
  selects a feasible point to bound the penalty threshold while Assumption 1 states only
  nonemptiness and compactness of $\Omega$; accordingly,
  `mpgcc_partial_exact_penalty_of_threshold_le`, `mpgcc_partial_exact_penalty`,
  `mpgcc_extremeOptSet_eq_extremePenaltyOptSet`, `mpgcc_atMostOne_not_extreme`,
  `mpgcc_one_not_extreme`, `mpgcc_exact_penalty_of_threshold_le`, and `mpgcc_exact_penalty`
  include `(mpgccFeasibleSet Ω).Nonempty` explicitly, while `mpgcc_one_not_extreme_of_partial`
  and `mpgcc_exact_penalty_of_partial` isolate the face-induction step directly from the
  partial-exactness inclusions without a separate feasibility assumption.
- In Section 4 (`L1EP-submit.tex:409–415`, `arXiv:2206.04844v1`), the multi-constraint
  extension indexes the equality constraints as $j = 1, \ldots, p$ in place of $q$ and leaves
  domain nonemptiness, compactness, and feasibility implicit;
  `conclusions_multiaffine_exact_penalty` indexes the constraints by `Fin q` and states all
  hypotheses explicitly.
-/

public section

namespace Papers.arxiv_2206_04844

open Optimization (productSet mem_productSet_iff)
open Set Finset Function
open scoped InnerProductSpace

/-! ### 1. MPGCC problem `(P)` and `(P_\beta)` -/

section ProblemDefinitions

/-- Product domain $\Omega = \prod_{i=1}^n \Omega_i^+$ of `(P_\beta)`, where
$\Omega_i^+ = \Omega_i \cap \mathbb{R}^m_+$. -/
@[expose, nolint defsWithUnderscore]
def mpgccOmega {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))) :
    Set (PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))) :=
  productSet (fun i ↦ nonnegSlice (Ω i))

/-- Definitional unfolding of `Papers.arxiv_2206_04844.mpgccOmega`. -/
theorem mpgccOmega_def {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))) :
    mpgccOmega Ω = productSet (fun i ↦ nonnegSlice (Ω i)) := rfl

/-- Blockwise membership characterization for `Papers.arxiv_2206_04844.mpgccOmega`. -/
@[simp, grind =] theorem mem_mpgccOmega_iff {n m : ℕ}
    {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} :
    z ∈ mpgccOmega Ω ↔ ∀ i, z i ∈ nonnegSlice (Ω i) := Iff.rfl

/-- Coordinatewise membership characterization for `Papers.arxiv_2206_04844.mpgccOmega`. -/
theorem mem_mpgccOmega_iff_coords {n m : ℕ} {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} :
    z ∈ mpgccOmega Ω ↔ ∀ i, z i ∈ Ω i ∧ ∀ k, 0 ≤ z i k := Iff.rfl

/-- If every block `Ω i` is compact, then `mpgccOmega Ω` is compact. -/
theorem isCompact_mpgccOmega_of_isCompact {n m : ℕ}
    {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))} (hcomp : ∀ i, IsCompact (Ω i)) :
    IsCompact (mpgccOmega Ω) :=
  isCompact_productSet fun i ↦ isCompact_nonnegSlice (hcomp i)

/-- The $\ell_1$ complementarity penalty term
$p(\mathbf{z}) = \sum_{i=1}^n \sum_{j > i} \langle \mathbf{x}_i, \mathbf{x}_j \rangle$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def compPenalty {n m : ℕ}
    (z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n with i < j, ⟪z i, z j⟫_ℝ

/-- Definitional unfolding of `Papers.arxiv_2206_04844.compPenalty`. -/
theorem compPenalty_def (n m : ℕ) :
    (compPenalty : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n with i < j, ⟪z i, z j⟫_ℝ := rfl

/-- Evaluation of `Papers.arxiv_2206_04844.compPenalty` at `z`. -/
@[simp] theorem compPenalty_apply {n m : ℕ}
    (z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))) :
    compPenalty z = ∑ i : Fin n, ∑ j : Fin n with i < j, ⟪z i, z j⟫_ℝ := rfl

/-- Specialization of `compPenalty` to two variable blocks (`n = 2`). -/
theorem compPenalty_finTwo {m : ℕ}
    (z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin m))) :
    compPenalty z = ⟪z 0, z 1⟫_ℝ := by
  rw [compPenalty_apply, Fin.sum_univ_two]
  simp [Finset.sum_filter, Fin.sum_univ_two]

/-- Specialization of `compPenalty` to three variable blocks (`n = 3`). -/
theorem compPenalty_finThree {m : ℕ}
    (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin m))) :
    compPenalty z = ⟪z 0, z 1⟫_ℝ + ⟪z 0, z 2⟫_ℝ + ⟪z 1, z 2⟫_ℝ := by
  rw [compPenalty_apply]; simp [Fin.sum_univ_three, Finset.sum_filter, add_assoc]

/-- The complementarity penalty `compPenalty` is multi-affine on `PiLp 2`. -/
theorem isMultiAffineLp_compPenalty {n m : ℕ} :
    IsMultiAffineLp
      (compPenalty : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) := by
  rw [compPenalty_def n m]
  exact isMultiAffineLp_finset_sum Finset.univ fun i _ ↦
    isMultiAffineLp_finset_sum _ fun j hj ↦
      isMultiAffineLp_inner_blocks (Finset.mem_filter.mp hj).2.ne

private lemma inner_nonneg_of_nonneg {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) : 0 ≤ ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv k) (hu k)

/-- For entrywise nonnegative `z`, the complementarity penalty `compPenalty z` is nonnegative. -/
theorem compPenalty_nonneg {n m : ℕ}
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} (hz : ∀ i k, 0 ≤ z i k) :
    0 ≤ compPenalty z := by
  rw [compPenalty_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    inner_nonneg_of_nonneg (hz i) (hz j)

/-- For entrywise nonnegative `z`, `compPenalty z = 0` iff all off-diagonal pairs are
orthogonal. -/
theorem compPenalty_eq_zero_iff {n m : ℕ}
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} (hz : ∀ i k, 0 ≤ z i k) :
    compPenalty z = 0 ↔ ∀ i j : Fin n, i ≠ j → ⟪z i, z j⟫_ℝ = 0 := by
  rw [compPenalty_apply]
  have hnn : ∀ i j : Fin n, 0 ≤ ⟪z i, z j⟫_ℝ := fun i j ↦ inner_nonneg_of_nonneg (hz i) (hz j)
  constructor
  · intro hsum i j hij
    have hrow : ∀ a ∈ (Finset.univ : Finset (Fin n)),
        (∑ b ∈ Finset.univ.filter (fun b ↦ a < b), ⟪z a, z b⟫_ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hnn a b).mp hsum
    have hpair : ∀ a b : Fin n, a < b → ⟪z a, z b⟫_ℝ = 0 := fun a b hab ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ hnn a c).mp
        (hrow a (Finset.mem_univ a)) b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hpair i j hlt
    · rw [real_inner_comm]; exact hpair j i hgt
  · intro hzero
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
      hzero i j (Finset.mem_filter.mp hj).2.ne

/-- Feasible region $\mathcal{F}$ of the MPGCC `(P)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpgccFeasibleSet {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))) :
    Set (PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))) :=
  feasibleSet (fun i ↦ nonnegSlice (Ω i)) compPenalty

/-- Definitional unfolding of `Papers.arxiv_2206_04844.mpgccFeasibleSet`. -/
theorem mpgccFeasibleSet_def {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))) :
    mpgccFeasibleSet Ω = feasibleSet (fun i ↦ nonnegSlice (Ω i)) compPenalty := rfl

/-- Penalty characterization of membership in `Papers.arxiv_2206_04844.mpgccFeasibleSet`. -/
@[simp, grind =] theorem mem_mpgccFeasibleSet_iff {n m : ℕ}
    {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} :
    z ∈ mpgccFeasibleSet Ω ↔ z ∈ mpgccOmega Ω ∧ compPenalty z = 0 := Iff.rfl

/-- Explicit complementarity characterization of `mpgccFeasibleSet Ω` matching `(P)`. -/
theorem mpgccFeasibleSet_eq_complementarity {n m : ℕ}
    (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))) :
    mpgccFeasibleSet Ω =
      {z | (∀ i, z i ∈ Ω i ∧ ∀ k, 0 ≤ z i k) ∧ ∀ i j : Fin n, i ≠ j → ⟪z i, z j⟫_ℝ = 0} := by
  ext z; rw [mem_mpgccFeasibleSet_iff, mem_mpgccOmega_iff_coords, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hz, hp⟩ ↦ ⟨hz, (compPenalty_eq_zero_iff fun i ↦ (hz i).2).mp hp⟩,
    fun ⟨hz, horth⟩ ↦ ⟨hz, (compPenalty_eq_zero_iff fun i ↦ (hz i).2).mpr horth⟩⟩

/-- Optimal solution set $S^{\mathrm{opt}}$ of the MPGCC `(P)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpgccOptSet {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) :
    Set (PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))) :=
  optSet (fun i ↦ nonnegSlice (Ω i)) f compPenalty

/-- Definitional unfolding of `Papers.arxiv_2206_04844.mpgccOptSet`. -/
theorem mpgccOptSet_def {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) :
    mpgccOptSet Ω f = optSet (fun i ↦ nonnegSlice (Ω i)) f compPenalty := rfl

/-- Membership characterization for `Papers.arxiv_2206_04844.mpgccOptSet`. -/
@[simp, grind =] theorem mem_mpgccOptSet_iff {n m : ℕ}
    {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} :
    z ∈ mpgccOptSet Ω f ↔ z ∈ mpgccFeasibleSet Ω ∧ IsMinOn f (mpgccFeasibleSet Ω) z := Iff.rfl

/-- Optimal solution set $S_\beta^{\mathrm{opt}}$ of the penalized MPGCC `(P_\beta)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpgccPenaltyOptSet {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) (β : ℝ) :
    Set (PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))) :=
  penaltyOptSet (fun i ↦ nonnegSlice (Ω i)) f compPenalty β

/-- Definitional unfolding of `Papers.arxiv_2206_04844.mpgccPenaltyOptSet`. -/
theorem mpgccPenaltyOptSet_def {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) (β : ℝ) :
    mpgccPenaltyOptSet Ω f β = penaltyOptSet (fun i ↦ nonnegSlice (Ω i)) f compPenalty β := rfl

/-- Membership characterization for `Papers.arxiv_2206_04844.mpgccPenaltyOptSet`. -/
@[simp, grind =] theorem mem_mpgccPenaltyOptSet_iff {n m : ℕ}
    {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} {β : ℝ}
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} :
    z ∈ mpgccPenaltyOptSet Ω f β ↔
      z ∈ mpgccOmega Ω ∧ IsMinOn (penaltyObj f compPenalty β) (mpgccOmega Ω) z := Iff.rfl

/-- Extreme-point optimal solution set $\bar{S}^{\mathrm{opt}}$ of `(P)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpgccExtremeOptSet {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) :
    Set (PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))) :=
  extremeOptSet (fun i ↦ nonnegSlice (Ω i)) f compPenalty

/-- Definitional unfolding of `Papers.arxiv_2206_04844.mpgccExtremeOptSet`. -/
theorem mpgccExtremeOptSet_def {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) :
    mpgccExtremeOptSet Ω f = extremeOptSet (fun i ↦ nonnegSlice (Ω i)) f compPenalty := rfl

/-- Membership characterization for `Papers.arxiv_2206_04844.mpgccExtremeOptSet`. -/
@[simp, grind =] theorem mem_mpgccExtremeOptSet_iff {n m : ℕ}
    {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} :
    z ∈ mpgccExtremeOptSet Ω f ↔
      z ∈ (mpgccOmega Ω).extremePoints ℝ ∧ z ∈ mpgccOptSet Ω f := Iff.rfl

/-- Extreme-point optimal solution set $\bar{S}_\beta^{\mathrm{opt}}$ of `(P_\beta)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpgccExtremePenaltyOptSet {n m : ℕ}
    (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) (β : ℝ) :
    Set (PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))) :=
  extremePenaltyOptSet (fun i ↦ nonnegSlice (Ω i)) f compPenalty β

/-- Definitional unfolding of `Papers.arxiv_2206_04844.mpgccExtremePenaltyOptSet`. -/
theorem mpgccExtremePenaltyOptSet_def {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) (β : ℝ) :
    mpgccExtremePenaltyOptSet Ω f β =
      extremePenaltyOptSet (fun i ↦ nonnegSlice (Ω i)) f compPenalty β := rfl

/-- Membership characterization for `Papers.arxiv_2206_04844.mpgccExtremePenaltyOptSet`. -/
@[simp, grind =] theorem mem_mpgccExtremePenaltyOptSet_iff {n m : ℕ}
    {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} {β : ℝ}
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} :
    z ∈ mpgccExtremePenaltyOptSet Ω f β ↔
      z ∈ (mpgccOmega Ω).extremePoints ℝ ∧ z ∈ mpgccPenaltyOptSet Ω f β := Iff.rfl

/-- Canonical positive penalty threshold $\bar{\beta} > 0$ for the MPGCC `(P)` with objective
`f`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpgccExactThreshold {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) : ℝ :=
  exactPenaltyThreshold (fun i ↦ nonnegSlice (Ω i)) f compPenalty

/-- Definitional unfolding of `Papers.arxiv_2206_04844.mpgccExactThreshold`. -/
theorem mpgccExactThreshold_def {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) :
    mpgccExactThreshold Ω f = exactPenaltyThreshold (fun i ↦ nonnegSlice (Ω i)) f compPenalty :=
  rfl

/-- The canonical MPGCC penalty threshold `mpgccExactThreshold Ω f` is strictly positive. -/
theorem mpgccExactThreshold_pos {n m : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ) :
    0 < mpgccExactThreshold Ω f :=
  exactPenaltyThreshold_pos _ _ _

end ProblemDefinitions

/-! ### 2. Main exact penalty theorems, LPCC specialization, and Section 4 extension -/

section MainResults

/-- Attainment of the penalized MPGCC `(P_\beta)` for any `β : ℝ` on a nonempty compact domain. -/
theorem mpgcc_penaltyOptSet_nonempty {n m : ℕ} {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hne : (mpgccOmega Ω).Nonempty) (hcomp : IsCompact (mpgccOmega Ω))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    (β : ℝ) : (mpgccPenaltyOptSet Ω f β).Nonempty := by
  rw [mpgccPenaltyOptSet_def]
  exact penaltyOptSet_nonempty hne hcomp hf isMultiAffineLp_compPenalty β

/-- Existence of an extreme-point optimal solution to `(P_\beta)` for any `β : ℝ` whenever
`mpgccOmega Ω` is nonempty and compact and `f` is multi-affine (requires neither polyhedrality nor
feasibility). -/
theorem mpgcc_extreme_optimal {n m : ℕ} {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hne : (mpgccOmega Ω).Nonempty) (hcomp : IsCompact (mpgccOmega Ω))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    (β : ℝ) : (mpgccExtremePenaltyOptSet Ω f β).Nonempty := by
  rw [mpgccExtremePenaltyOptSet_def]
  exact extremePenaltyOptSet_nonempty hne hcomp hf isMultiAffineLp_compPenalty β

/-- **Threshold partial exact penalty** for `(P)`: for every `β ≥ mpgccExactThreshold Ω f`,
`mpgccExtremePenaltyOptSet Ω f β ⊆ mpgccOptSet Ω f` and
`mpgccOptSet Ω f ⊆ mpgccPenaltyOptSet Ω f β`. -/
theorem mpgcc_partial_exact_penalty_of_threshold_le {n m : ℕ}
    {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hne : (mpgccOmega Ω).Nonempty) (hcomp : IsCompact (mpgccOmega Ω))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (Ω i))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    (hFeas : (mpgccFeasibleSet Ω).Nonempty) {β : ℝ} (hβ : mpgccExactThreshold Ω f ≤ β) :
    mpgccExtremePenaltyOptSet Ω f β ⊆ mpgccOptSet Ω f ∧
      mpgccOptSet Ω f ⊆ mpgccPenaltyOptSet Ω f β :=
  partial_exact_penalty_of_exactPenaltyThreshold_le hne hcomp
    (fun i ↦ isConvexPolyhedron_nonnegSlice (hpoly i)) hf isMultiAffineLp_compPenalty
    (fun _ hz ↦ compPenalty_nonneg fun i ↦ ((mem_mpgccOmega_iff_coords.mp hz) i).2) hFeas hβ

/-- **Partial exact penalty** for `(P)`: under compactness, polyhedrality, multi-affinity of `f`,
and explicit nonemptiness of `mpgccFeasibleSet Ω`, there exists `barBeta > 0` such that
`mpgccExtremePenaltyOptSet Ω f β ⊆ mpgccOptSet Ω f` and
`mpgccOptSet Ω f ⊆ mpgccPenaltyOptSet Ω f β` for all `β ≥ barBeta`. -/
theorem mpgcc_partial_exact_penalty {n m : ℕ} {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hne : (mpgccOmega Ω).Nonempty) (hcomp : IsCompact (mpgccOmega Ω))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (Ω i))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    (hFeas : (mpgccFeasibleSet Ω).Nonempty) :
    ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β →
        mpgccExtremePenaltyOptSet Ω f β ⊆ mpgccOptSet Ω f ∧
        mpgccOptSet Ω f ⊆ mpgccPenaltyOptSet Ω f β :=
  ⟨mpgccExactThreshold Ω f, mpgccExactThreshold_pos Ω f, fun _ hβ ↦
    mpgcc_partial_exact_penalty_of_threshold_le hne hcomp hpoly hf hFeas hβ⟩

/-- For all sufficiently large `β`, the extreme-point optimal solution sets of `(P)` and
`(P_\beta)` coincide. -/
theorem mpgcc_extremeOptSet_eq_extremePenaltyOptSet {n m : ℕ}
    {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hne : (mpgccOmega Ω).Nonempty) (hcomp : IsCompact (mpgccOmega Ω))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (Ω i))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    (hFeas : (mpgccFeasibleSet Ω).Nonempty) :
    ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β → mpgccExtremeOptSet Ω f = mpgccExtremePenaltyOptSet Ω f β :=
  extremeOptSet_eq_extremePenaltyOptSet hne hcomp
    (fun i ↦ isConvexPolyhedron_nonnegSlice (hpoly i)) hf isMultiAffineLp_compPenalty
    (fun _ hz ↦ compPenalty_nonneg fun i ↦ ((mem_mpgccOmega_iff_coords.mp hz) i).2) hFeas

/-- Any penalized optimal solution `z ∈ mpgccPenaltyOptSet Ω f β` with `β ≥ mpgccExactThreshold Ω f`
and at most one non-extreme block `k` belongs to `mpgccOptSet Ω f`. -/
theorem mpgcc_atMostOne_not_extreme {n m : ℕ} {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hne : (mpgccOmega Ω).Nonempty) (hcomp : IsCompact (mpgccOmega Ω))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (Ω i))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    (hFeas : (mpgccFeasibleSet Ω).Nonempty) {β : ℝ} (hβ : mpgccExactThreshold Ω f ≤ β)
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} (hz : z ∈ mpgccPenaltyOptSet Ω f β)
    (k : Fin n) (hk : ∀ i, i ≠ k → z i ∈ (nonnegSlice (Ω i)).extremePoints ℝ) :
    z ∈ mpgccOptSet Ω f :=
  general_atMostOne_not_extreme hne hcomp (fun i ↦ isConvexPolyhedron_nonnegSlice (hpoly i))
    hf isMultiAffineLp_compPenalty
    (fun _ hz' ↦ compPenalty_nonneg fun i ↦ ((mem_mpgccOmega_iff_coords.mp hz') i).2)
    hFeas hβ hz k hk

/-- If `mpgccExtremePenaltyOptSet Ω f β ⊆ mpgccOptSet Ω f` on a compact polyhedral domain
`mpgccOmega Ω`, then any `z ∈ mpgccPenaltyOptSet Ω f β` with a unique non-extreme block belongs
to `mpgccOptSet Ω f`. -/
theorem mpgcc_one_not_extreme_of_partial {n m : ℕ} {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hcomp : IsCompact (mpgccOmega Ω)) (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (Ω i))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    {β : ℝ} (hextr : mpgccExtremePenaltyOptSet Ω f β ⊆ mpgccOptSet Ω f)
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} (hz : z ∈ mpgccPenaltyOptSet Ω f β)
    (huniq : ∃! i : Fin n, z i ∉ (nonnegSlice (Ω i)).extremePoints ℝ) :
    z ∈ mpgccOptSet Ω f :=
  general_one_not_extreme_of_partial hcomp (fun i ↦ isConvexPolyhedron_nonnegSlice (hpoly i))
    hf isMultiAffineLp_compPenalty hextr hz huniq

/-- Any penalized optimal solution `z ∈ mpgccPenaltyOptSet Ω f β` with `β ≥ mpgccExactThreshold Ω f`
and a unique non-extreme block belongs to `mpgccOptSet Ω f`. -/
theorem mpgcc_one_not_extreme {n m : ℕ} {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hne : (mpgccOmega Ω).Nonempty) (hcomp : IsCompact (mpgccOmega Ω))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (Ω i))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    (hFeas : (mpgccFeasibleSet Ω).Nonempty) {β : ℝ} (hβ : mpgccExactThreshold Ω f ≤ β)
    {z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))} (hz : z ∈ mpgccPenaltyOptSet Ω f β)
    (huniq : ∃! i : Fin n, z i ∉ (nonnegSlice (Ω i)).extremePoints ℝ) :
    z ∈ mpgccOptSet Ω f :=
  mpgcc_one_not_extreme_of_partial hcomp hpoly hf
    (mpgcc_partial_exact_penalty_of_threshold_le hne hcomp hpoly hf hFeas hβ).1 hz huniq

/-- **Partial-to-full exactness reduction** for `(P)`: on a compact polyhedral domain
`mpgccOmega Ω` with multi-affine `f`, if `mpgccExtremePenaltyOptSet Ω f β ⊆ mpgccOptSet Ω f`
and `mpgccOptSet Ω f ⊆ mpgccPenaltyOptSet Ω f β`, then
`mpgccPenaltyOptSet Ω f β = mpgccOptSet Ω f`. -/
theorem mpgcc_exact_penalty_of_partial {n m : ℕ} {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hcomp : IsCompact (mpgccOmega Ω)) (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (Ω i))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    {β : ℝ} (hextr : mpgccExtremePenaltyOptSet Ω f β ⊆ mpgccOptSet Ω f)
    (hsub : mpgccOptSet Ω f ⊆ mpgccPenaltyOptSet Ω f β) :
    mpgccPenaltyOptSet Ω f β = mpgccOptSet Ω f :=
  exact_penalty_of_partial hcomp (fun i ↦ isConvexPolyhedron_nonnegSlice (hpoly i))
    hf isMultiAffineLp_compPenalty hextr hsub

/-- **Threshold exact $\ell_1$ penalty theorem** for `(P)`: for every
`β ≥ mpgccExactThreshold Ω f`, `mpgccPenaltyOptSet Ω f β = mpgccOptSet Ω f`. -/
theorem mpgcc_exact_penalty_of_threshold_le {n m : ℕ}
    {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hne : (mpgccOmega Ω).Nonempty) (hcomp : IsCompact (mpgccOmega Ω))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (Ω i))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    (hFeas : (mpgccFeasibleSet Ω).Nonempty) {β : ℝ} (hβ : mpgccExactThreshold Ω f ≤ β) :
    mpgccPenaltyOptSet Ω f β = mpgccOptSet Ω f := by
  obtain ⟨hextr, hsub⟩ := mpgcc_partial_exact_penalty_of_threshold_le hne hcomp hpoly hf hFeas hβ
  exact mpgcc_exact_penalty_of_partial hcomp hpoly hf hextr hsub

/-- **Exact $\ell_1$ penalty theorem** for `(P)`: under compactness, polyhedrality, multi-affinity
of `f`, and nonempty feasible region `mpgccFeasibleSet Ω`, there exists `barBeta > 0` such that
`mpgccPenaltyOptSet Ω f β = mpgccOptSet Ω f` for all `β ≥ barBeta`. -/
theorem mpgcc_exact_penalty {n m : ℕ} {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hne : (mpgccOmega Ω).Nonempty) (hcomp : IsCompact (mpgccOmega Ω))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (Ω i))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    (hFeas : (mpgccFeasibleSet Ω).Nonempty) :
    ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β → mpgccPenaltyOptSet Ω f β = mpgccOptSet Ω f :=
  ⟨mpgccExactThreshold Ω f, mpgccExactThreshold_pos Ω f, fun _ hβ ↦
    mpgcc_exact_penalty_of_threshold_le hne hcomp hpoly hf hFeas hβ⟩

/-- Every `ℝ`-affine functional on `PiLp 2 E` is multi-affine. -/
theorem isMultiAffineLp_of_affineMap {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] (φ : PiLp 2 E →ᵃ[ℝ] ℝ) :
    IsMultiAffineLp φ := by
  intro z i u v a b hab
  have hblk : WithLp.toLp 2 (Function.update z i (a • u + b • v)) =
      AffineMap.lineMap (WithLp.toLp 2 (Function.update z i u))
        (WithLp.toLp 2 (Function.update z i v)) b := by
    rw [AffineMap.lineMap_apply_module]
    apply PiLp.ext
    intro j
    change Function.update z i (a • u + b • v) j =
      (1 - b) • Function.update z i u j + b • Function.update z i v j
    rcases eq_or_ne j i with rfl | hji
    · simp [show 1 - b = a by linarith]
    · simp [hji, ← add_smul]
  change φ (WithLp.toLp 2 (Function.update z i (a • u + b • v))) = _
  rw [hblk, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
    show 1 - b = a by linarith, smul_eq_mul, smul_eq_mul]

/-- **LPCC specialization** of `mpgcc_exact_penalty`: a two-block separable linear program with
complementarity constraints (`n = 2`, affine objective `f : ... →ᵃ[ℝ] ℝ`) has an exact $\ell_1$
penalty whenever `mpgccOmega Ω` is nonempty and compact, each `Ω i` is a convex polyhedron, and
`mpgccFeasibleSet Ω` is nonempty. -/
theorem lpcc_exact_penalty {m : ℕ} {Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin m))}
    (hne : (mpgccOmega Ω).Nonempty) (hcomp : IsCompact (mpgccOmega Ω))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (Ω i))
    (f : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin m)) →ᵃ[ℝ] ℝ)
    (hFeas : (mpgccFeasibleSet Ω).Nonempty) :
    ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β → mpgccPenaltyOptSet Ω f β = mpgccOptSet Ω f :=
  mpgcc_exact_penalty hne hcomp hpoly (isMultiAffineLp_of_affineMap f) hFeas

/-- **Section 4 multi-constraint exact penalty extension**: on a nonempty compact product of convex
polyhedra in `(EuclideanSpace ℝ (Fin m)) ^ n`, for multi-affine objective `f` and `q` multi-affine
constraints `h j` nonnegative on `productSet Ω` with nonempty joint zero set, the $\ell_1$ penalty
problem is exact for all sufficiently large `β`. -/
theorem conclusions_multiaffine_exact_penalty {n m q : ℕ}
    {Ω : Fin n → Set (EuclideanSpace ℝ (Fin m))}
    (hne : (productSet Ω).Nonempty) (hcomp : IsCompact (productSet Ω))
    (hpoly : ∀ i, TauCeti.IsConvexPolyhedron (Ω i))
    {f : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ} (hf : IsMultiAffineLp f)
    {h : Fin q → PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
    (hh : ∀ j, IsMultiAffineLp (h j)) (hh_nn : ∀ j, ∀ z ∈ productSet Ω, 0 ≤ h j z)
    (hFeas : ({z ∈ productSet Ω | ∀ j, h j z = 0}).Nonempty) :
    ∃ barBeta : ℝ, 0 < barBeta ∧
      ∀ β : ℝ, barBeta ≤ β → penaltyOptSet Ω f (penaltySum h) β = optSet Ω f (penaltySum h) :=
  general_multiaffine_penaltySum_exact hne hcomp hpoly hf hh hh_nn hFeas

end MainResults

end Papers.arxiv_2206_04844
