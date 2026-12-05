module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Eichfelder, Ernest Quintana,
   "Set-based Robust Optimization of Uncertain Multiobjective Problems via Epigraphical
   Reformulations", arXiv:2212.14018 (arXiv:2212.14018v1), https://arxiv.org/abs/2212.14018.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14018.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Set-Relation Equivalence via Generalized Tammer-Weidner Functionals

Equivalent characterizations of the strict upper set relation `A ≺^u B` via the strict lower set
relation `≺^l` on compact epigraphical complement slices in `ℝ^m`, plus the planar disk sharpness
example for `C ⊆ (int ℝ^m_+) ∪ {0}`, for Eichfelder and Quintana (`arXiv:2212.14018v1`).

## Main declarations

- **Functionals `ψ`, `ψ_A` and non-strict complement equivalence**:
  `Papers.arxiv_2212_14018.euclidSetUpperLe_iff_euclidSetLowerLe_compl`,
  `Papers.arxiv_2212_14018.psiVec`, `Papers.arxiv_2212_14018.lipschitzWith_one_psiVec`,
  `Papers.arxiv_2212_14018.neg_nonnegOrthant_eq_psiVec_nonpos`,
  `Papers.arxiv_2212_14018.neg_interior_nonnegOrthant_eq_psiVec_neg`,
  `Papers.arxiv_2212_14018.psiSet`, `Papers.arxiv_2212_14018.psiSet_singleton_zero`,
  `Papers.arxiv_2212_14018.exists_mem_psiSet_eq`.
- **Analytical and level-set properties of `ψ_A`**:
  `Papers.arxiv_2212_14018.abs_psiSet_sub_le`,
  `Papers.arxiv_2212_14018.lipschitzWith_one_psiSet`,
  `Papers.arxiv_2212_14018.exists_pos_lipschitz_psiSet`,
  `Papers.arxiv_2212_14018.continuous_psiSet`, `Papers.arxiv_2212_14018.psiSet_mono`,
  `Papers.arxiv_2212_14018.psiSet_add_smul_onesVec`,
  `Papers.arxiv_2212_14018.sub_nonnegOrthant_eq_psiSet_nonpos`,
  `Papers.arxiv_2212_14018.closure_lt_psiSet_eq_le`,
  `Papers.arxiv_2212_14018.closure_compl_sub_nonnegOrthant_eq_psiSet_nonneg`.
- **Sublevel-set, conic shifting, and compact lower-relation equivalences**:
  `Papers.arxiv_2212_14018.euclidSetUpperLt_iff_exists_pos_sub_subset`,
  `Papers.arxiv_2212_14018.isRegular_of_subset_posOrthant_of_subset_coneIoo`,
  `Papers.arxiv_2212_14018.closure_compl_inter_add_cone_subset`,
  `Papers.arxiv_2212_14018.closure_compl_sub_nonnegOrthant_eq`,
  `Papers.arxiv_2212_14018.compl_sub_interior_nonnegOrthant_eq_psiSet_nonneg`,
  `Papers.arxiv_2212_14018.euclidSetUpperLt_iff_euclidSetLowerLt_coneIcc`.
- **Planar disk sharpness example (`C = ℝ²_+`)**:
  `Papers.arxiv_2212_14018.exampleDiskA`, `Papers.arxiv_2212_14018.exampleDiskB`,
  `Papers.arxiv_2212_14018.exampleLb`, `Papers.arxiv_2212_14018.exampleUbA`,
  `Papers.arxiv_2212_14018.exampleUbB`,
  `Papers.arxiv_2212_14018.exampleDiskA_nonempty_and_isCompact`,
  `Papers.arxiv_2212_14018.exampleDiskB_nonempty_and_isCompact`,
  `Papers.arxiv_2212_14018.euclidSetUpperLt_exampleDisk`,
  `Papers.arxiv_2212_14018.exampleDiskA_subset_coneIoo`,
  `Papers.arxiv_2212_14018.exampleDiskB_subset_coneIoo`,
  `Papers.arxiv_2212_14018.euclidSetLowerLe_exampleDisk`,
  `Papers.arxiv_2212_14018.not_euclidSetLowerLt_exampleDisk`.

## Source correspondence

Read against `epi-reformulation_RMOP.tex` (`arXiv:2212.14018v1`,
Section 3, , lines 481–709):
- Bao-Tammer complement equivalence (line 486): `euclidSetUpperLe_iff_euclidSetLowerLe_compl`.
- `\eqref{eq:psiB}` and `\eqref{eq:representabilitymax}` (lines 491–500): `psiVec`, `psiSet`,
  `psiSet_singleton_zero`, `exists_mem_psiSet_eq`, `neg_nonnegOrthant_eq_psiVec_nonpos`,
  `neg_interior_nonnegOrthant_eq_psiVec_neg`.
- Lemma 3.1 (, items ,
  , ,
  , , lines 502–526):
  `abs_psiSet_sub_le`, `lipschitzWith_one_psiSet`, `exists_pos_lipschitz_psiSet`,
  `continuous_psiSet`, `psiSet_mono`, `psiSet_add_smul_onesVec`,
  `sub_nonnegOrthant_eq_psiSet_nonpos`, `closure_lt_psiSet_eq_le`,
  `closure_compl_sub_nonnegOrthant_eq_psiSet_nonneg`.
- Lemma 3.2 (, lines 530–557): `euclidSetUpperLt_iff_exists_pos_sub_subset`.
- Lemma 3.3 (, lines 570–584):
  `isRegular_of_subset_posOrthant_of_subset_coneIoo`, `closure_compl_inter_add_cone_subset`.
- Proposition 3.4 (, lines 586–597):
  `closure_compl_sub_nonnegOrthant_eq`, `compl_sub_interior_nonnegOrthant_eq_psiSet_nonneg`.
- Theorem 3.5 (, Figure 1 , lines 657–698):
  `euclidSetUpperLt_iff_euclidSetLowerLt_coneIcc`.
- Example 3.6 (lines 702–708): `exampleDiskA`, `exampleDiskB`, `exampleLb`, `exampleUbA`,
  `exampleUbB`, `exampleDiskA_nonempty_and_isCompact`, `exampleDiskB_nonempty_and_isCompact`,
  `euclidSetUpperLt_exampleDisk`, `exampleDiskA_subset_coneIoo`, `exampleDiskB_subset_coneIoo`,
  `euclidSetLowerLe_exampleDisk`, `not_euclidSetLowerLt_exampleDisk`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_14018

open Set
open scoped Pointwise NNReal

/-! ### Complement equivalence and generalized Tammer-Weidner functionals -/

/-- Non-strict upper set dominance `A ⪯^u B` in `ℝ^m` is equivalent to non-strict lower set
dominance `(A - ℝ^m_+)ᶜ ⪯^l (B - ℝ^m_+)ᶜ` on the complements of the lower orthant neighborhoods. -/
theorem euclidSetUpperLe_iff_euclidSetLowerLe_compl {m : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin m))} :
    SetOptimization.euclidSetUpperLe A B ↔
      SetOptimization.euclidSetLowerLe
        (A - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ
        (B - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ := by
  rw [SetOptimization.euclidSetUpperLe_iff, SetOptimization.euclidSetLowerLe_iff]
  constructor
  · intro hAB y hyB
    refine ⟨y, fun ⟨a, ha, k, hk, hEq⟩ ↦ hyB ?_, le_rfl⟩
    dsimp only at hEq; subst hEq
    obtain ⟨b, hb, hab⟩ := hAB a ha
    refine ⟨b, hb, b - (a - k), fun j ↦ ?_, sub_sub_cancel b (a - k)⟩
    have habj : a.ofLp j ≤ b.ofLp j := hab j
    have hkj : 0 ≤ k.ofLp j := ProperCone.mem_nonnegOrthant_iff.mp hk j
    simp only [WithLp.ofLp_sub, Pi.sub_apply]; linarith
  · intro hCompl a ha
    by_contra hnb
    have haB : a ∈ (B - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ := by
      rintro ⟨b, hb, k, hk, heq⟩; dsimp only at heq
      refine hnb ⟨b, hb, fun j ↦ ?_⟩
      change a.ofLp j ≤ b.ofLp j
      have heqj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp j) heq
      have hkj : 0 ≤ k.ofLp j := ProperCone.mem_nonnegOrthant_iff.mp hk j
      simp only [WithLp.ofLp_sub, Pi.sub_apply] at heqj; linarith
    obtain ⟨w, hwA, hwa⟩ := hCompl a haB
    refine hwA ⟨a, ha, a - w, fun j ↦ ?_, sub_sub_cancel a w⟩
    have hwaj : w.ofLp j ≤ a.ofLp j := hwa j
    simp only [WithLp.ofLp_sub, Pi.sub_apply]; linarith

/-- Maximum-coordinate functional `ψ(y) := max_{j ∈ [m]} y_j` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def psiVec {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (Finset.univ : Finset (Fin m)).sup' Finset.univ_nonempty fun j ↦ y.ofLp j

theorem psiVec_def {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) :
    psiVec y = (Finset.univ : Finset (Fin m)).sup' Finset.univ_nonempty fun j ↦ y.ofLp j := by rfl

@[simp, grind =]
theorem psiVec_le_iff {m : ℕ} [NeZero m] {y : EuclideanSpace ℝ (Fin m)} {c : ℝ} :
    psiVec y ≤ c ↔ ∀ j : Fin m, y.ofLp j ≤ c := by simp [psiVec_def, Finset.sup'_le_iff]

@[simp, grind =]
theorem psiVec_lt_iff {m : ℕ} [NeZero m] {y : EuclideanSpace ℝ (Fin m)} {c : ℝ} :
    psiVec y < c ↔ ∀ j : Fin m, y.ofLp j < c := by simp [psiVec_def, Finset.sup'_lt_iff]

/-- Every coordinate `y_j` is bounded above by `ψ(y)`. -/
theorem le_psiVec {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    y.ofLp j ≤ psiVec y :=
  Finset.le_sup' (fun i : Fin m ↦ y.ofLp i) (Finset.mem_univ j)

private lemma abs_psiVec_sub_le {m : ℕ} [NeZero m] (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    |psiVec y₁ - psiVec y₂| ≤ ‖y₁ - y₂‖ := by
  have hbound : ∀ u v : EuclideanSpace ℝ (Fin m), psiVec u - psiVec v ≤ ‖u - v‖ := fun u v ↦ by
    rw [sub_le_iff_le_add, psiVec_le_iff]; intro j
    have hnorm : |u.ofLp j - v.ofLp j| ≤ ‖u - v‖ := by
      simpa only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using
        PiLp.norm_apply_le (u - v) j
    linarith [le_psiVec v j, le_abs_self (u.ofLp j - v.ofLp j)]
  exact abs_sub_le_iff.mpr ⟨hbound y₁ y₂, norm_sub_rev y₁ y₂ ▸ hbound y₂ y₁⟩

/-- The maximum-coordinate functional `ψ` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin m)`. -/
theorem lipschitzWith_one_psiVec (m : ℕ) [NeZero m] : LipschitzWith 1 (psiVec (m := m)) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; exact abs_psiVec_sub_le y₁ y₂

/-- The maximum-coordinate functional `ψ` is continuous on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_psiVec (m : ℕ) [NeZero m] : Continuous (psiVec (m := m)) :=
  (lipschitzWith_one_psiVec m).continuous

/-- Translation equivariance `ψ(y + t • e) = ψ(y) + t` along the all-ones vector `e`. -/
theorem psiVec_add_smul_onesVec {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    psiVec (y + t • onesVec m) = psiVec y + t := by
  apply le_antisymm
  · rw [psiVec_le_iff]; intro j
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, onesVec_ofLp,
      smul_eq_mul, mul_one]
    linarith [le_psiVec y j]
  · rw [← le_sub_iff_add_le, psiVec_le_iff]; intro j
    have hj := le_psiVec (y + t • onesVec m) j
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, onesVec_ofLp,
      smul_eq_mul, mul_one] at hj
    linarith

/-- Sublevel-set representation `-ℝ^m_+ = {y ∈ ℝ^m | ψ(y) ≤ 0}` of the nonpositive orthant. -/
theorem neg_nonnegOrthant_eq_psiVec_nonpos (m : ℕ) [NeZero m] :
    -(ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) =
      {y | psiVec y ≤ 0} := by
  ext y
  simp only [Set.mem_neg, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff, WithLp.ofLp_neg,
    Pi.neg_apply, Left.nonneg_neg_iff, Set.mem_ofPred_eq, psiVec_le_iff]

/-- Strict sublevel-set representation `-int ℝ^m_+ = {y ∈ ℝ^m | ψ(y) < 0}` of the open negative
orthant. -/
theorem neg_interior_nonnegOrthant_eq_psiVec_neg (m : ℕ) [NeZero m] :
    -interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) =
      {y | psiVec y < 0} := by
  ext y
  simp only [Set.mem_neg, ProperCone.mem_interior_nonnegOrthant_iff, WithLp.ofLp_neg, Pi.neg_apply,
    neg_pos, Set.mem_ofPred_eq, psiVec_lt_iff]

/-- Generalized Tammer-Weidner functional `ψ_A(y) := inf_{a ∈ A} max_{j ∈ [m]} (y_j - a_j)`
associated with `A ⊆ ℝ^m`. -/
noncomputable def psiSet {m : ℕ} [NeZero m] (A : Set (EuclideanSpace ℝ (Fin m)))
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sInf ((fun a ↦ psiVec (y - a)) '' A)

theorem psiSet_def {m : ℕ} [NeZero m] (A : Set (EuclideanSpace ℝ (Fin m)))
    (y : EuclideanSpace ℝ (Fin m)) : psiSet A y = sInf ((fun a ↦ psiVec (y - a)) '' A) := by rfl

/-- At the singleton origin `{0}`, `ψ_{{0}}(y)` reduces to `ψ(y) = max_{j ∈ [m]} y_j`. -/
@[simp]
theorem psiSet_singleton_zero {m : ℕ} [NeZero m] (y : EuclideanSpace ℝ (Fin m)) :
    psiSet {0} y = psiVec y := by simp [psiSet_def]

/-- For nonempty compact `A ⊆ ℝ^m`, the infimum defining `ψ_A(y)` is attained at some `a ∈ A` and
bounds `ψ(y - a')` below over all `a' ∈ A`. -/
theorem exists_mem_psiSet_eq {m : ℕ} [NeZero m] {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) (y : EuclideanSpace ℝ (Fin m)) :
    ∃ a ∈ A, psiSet A y = psiVec (y - a) ∧ ∀ a' ∈ A, psiSet A y ≤ psiVec (y - a') := by
  have hK : IsCompact ((fun a ↦ psiVec (y - a)) '' A) :=
    hA_comp.image ((continuous_psiVec m).comp (continuous_const.sub continuous_id))
  obtain ⟨a, ha, heq⟩ := hK.sInf_mem (hA_ne.image _)
  exact ⟨a, ha, heq.symm, fun a' ha' ↦ csInf_le hK.bddBelow ⟨a', ha', rfl⟩⟩

/-! ### Analytical and level-set properties of `ψ_A` -/

/-- Nonexpansiveness bound `|ψ_A(y₁) - ψ_A(y₂)| ≤ ‖y₁ - y₂‖` for nonempty compact `A ⊆ ℝ^m`. -/
theorem abs_psiSet_sub_le {m : ℕ} [NeZero m] {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    |psiSet A y₁ - psiSet A y₂| ≤ ‖y₁ - y₂‖ := by
  have hbound : ∀ u v : EuclideanSpace ℝ (Fin m), psiSet A u - psiSet A v ≤ ‖u - v‖ := fun u v ↦ by
    obtain ⟨a, ha, hv_eq, _⟩ := exists_mem_psiSet_eq hA_ne hA_comp v
    obtain ⟨_, _, _, hu_le⟩ := exists_mem_psiSet_eq hA_ne hA_comp u
    have hvec := sub_sub_sub_cancel_right u v a ▸ abs_psiVec_sub_le (u - a) (v - a)
    linarith [hu_le a ha, le_abs_self (psiVec (u - a) - psiVec (v - a))]
  exact abs_sub_le_iff.mpr ⟨hbound y₁ y₂, norm_sub_rev y₁ y₂ ▸ hbound y₂ y₁⟩

/-- For nonempty compact `A ⊆ ℝ^m`, `ψ_A` is `1`-Lipschitz on `ℝ^m`. -/
theorem lipschitzWith_one_psiSet {m : ℕ} [NeZero m] {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) : LipschitzWith 1 (psiSet A) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_psiSet_sub_le hA_ne hA_comp y₁ y₂

/-- For nonempty compact `A ⊆ ℝ^m`, `ψ_A` is globally Lipschitz continuous with a strictly
positive constant `L > 0`. -/
theorem exists_pos_lipschitz_psiSet {m : ℕ} [NeZero m] {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) :
    ∃ L > 0, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin m), |psiSet A y₁ - psiSet A y₂| ≤ L * ‖y₁ - y₂‖ :=
  ⟨1, zero_lt_one, fun y₁ y₂ ↦ by simpa only [one_mul] using abs_psiSet_sub_le hA_ne hA_comp y₁ y₂⟩

/-- For nonempty compact `A ⊆ ℝ^m`, `ψ_A` is continuous on `ℝ^m`. -/
theorem continuous_psiSet {m : ℕ} [NeZero m] {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) : Continuous (psiSet A) :=
  (lipschitzWith_one_psiSet hA_ne hA_comp).continuous

/-- For nonempty compact `A ⊆ ℝ^m`, `ψ_A` is `ℝ^m_+`-monotone (`y₁ ≤ y₂ → ψ_A(y₁) ≤ ψ_A(y₂)`). -/
theorem psiSet_mono {m : ℕ} [NeZero m] {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} (hy : y₁ ≤ y₂) : psiSet A y₁ ≤ psiSet A y₂ := by
  obtain ⟨a, ha, hy₂, _⟩ := exists_mem_psiSet_eq hA_ne hA_comp y₂
  obtain ⟨_, _, _, hy₁⟩ := exists_mem_psiSet_eq hA_ne hA_comp y₁
  refine (hy₁ a ha).trans (hy₂ ▸ psiVec_le_iff.mpr fun j ↦ ?_)
  have hyj : y₁.ofLp j ≤ y₂.ofLp j := hy j
  have hmax := le_psiVec (y₂ - a) j
  simp only [WithLp.ofLp_sub, Pi.sub_apply] at hmax ⊢; linarith

/-- Translation equivariance `ψ_A(y + t • e) = ψ_A(y) + t` along the all-ones vector `e` for
nonempty compact `A ⊆ ℝ^m`. -/
theorem psiSet_add_smul_onesVec {m : ℕ} [NeZero m] {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    psiSet A (y + t • onesVec m) = psiSet A y + t := by
  apply le_antisymm
  · obtain ⟨a, ha, hy_eq, _⟩ := exists_mem_psiSet_eq hA_ne hA_comp y
    obtain ⟨_, _, _, hshift_le⟩ := exists_mem_psiSet_eq hA_ne hA_comp (y + t • onesVec m)
    calc psiSet A (y + t • onesVec m) ≤ psiVec (y + t • onesVec m - a) := hshift_le a ha
      _ = psiVec (y - a + t • onesVec m) := by rw [add_sub_right_comm]
      _ = psiVec (y - a) + t := psiVec_add_smul_onesVec (y - a) t
      _ = psiSet A y + t := by rw [hy_eq]
  · obtain ⟨a, ha, hshift_eq, _⟩ := exists_mem_psiSet_eq hA_ne hA_comp (y + t • onesVec m)
    obtain ⟨_, _, _, hy_le⟩ := exists_mem_psiSet_eq hA_ne hA_comp y
    have heq : psiVec (y + t • onesVec m - a) = psiVec (y - a) + t := by
      rw [add_sub_right_comm, psiVec_add_smul_onesVec]
    linarith [hy_le a ha]

/-- Zero-sublevel representation `A - ℝ^m_+ = {y ∈ ℝ^m | ψ_A(y) ≤ 0}` for nonempty compact
`A ⊆ ℝ^m`. -/
theorem sub_nonnegOrthant_eq_psiSet_nonpos {m : ℕ} [NeZero m] {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) :
    A - (ProperCone.nonnegOrthant (Fin m) : Set _) = {y | psiSet A y ≤ 0} := by
  ext y; rw [Set.mem_ofPred_eq]; constructor
  · rintro ⟨a, ha, k, hk, rfl⟩
    obtain ⟨_, _, _, hle⟩ := exists_mem_psiSet_eq hA_ne hA_comp (a - k)
    have hmem : a - k - a ∈ -(ProperCone.nonnegOrthant (Fin m) : Set _) := by
      simpa only [sub_sub_cancel_left, Set.mem_neg, neg_neg, SetLike.mem_coe] using hk
    rw [neg_nonnegOrthant_eq_psiVec_nonpos m, Set.mem_ofPred_eq] at hmem
    exact (hle a ha).trans hmem
  · intro hy
    obtain ⟨a, ha, heq, _⟩ := exists_mem_psiSet_eq hA_ne hA_comp y
    have hmem : y - a ∈ -(ProperCone.nonnegOrthant (Fin m) : Set _) := by
      rw [neg_nonnegOrthant_eq_psiVec_nonpos m, Set.mem_ofPred_eq, ← heq]; exact hy
    rw [Set.mem_neg, neg_sub] at hmem
    exact ⟨a, ha, a - y, hmem, sub_sub_cancel a y⟩

private lemma exists_pos_dist_add_smul_onesVec_lt {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ dist y (y + t • onesVec m) < r := by
  let t : ℝ := r / (2 * (‖onesVec m‖ + 1))
  have ht_pos : 0 < t := by have := norm_nonneg (onesVec m); positivity
  refine ⟨t, ht_pos, ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hden : 2 * (‖onesVec m‖ + 1) ≠ 0 := by have := norm_nonneg (onesVec m); positivity
  calc t * ‖onesVec m‖ ≤ t * (‖onesVec m‖ + 1) := by linarith
    _ = r / 2 := by dsimp [t]; field_simp [hden]
    _ < r := by linarith

/-- For nonempty compact `A ⊆ ℝ^m` and `c ∈ ℝ`, the closure of the strict superlevel set
`{y | c < ψ_A(y)}` equals `{y | c ≤ ψ_A(y)}`. -/
theorem closure_lt_psiSet_eq_le {m : ℕ} [NeZero m] {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) (c : ℝ) :
    closure {y | c < psiSet A y} = {y | c ≤ psiSet A y} := by
  apply Subset.antisymm
  · refine closure_minimal (fun z hz ↦ ?_)
      (isClosed_le continuous_const (continuous_psiSet hA_ne hA_comp))
    rw [Set.mem_ofPred_eq] at hz ⊢; exact le_of_lt hz
  · intro yBar hyBar
    rw [Set.mem_ofPred_eq] at hyBar; rw [Metric.mem_closure_iff]; intro r hr
    obtain ⟨t, ht_pos, hdist⟩ := exists_pos_dist_add_smul_onesVec_lt yBar hr
    refine ⟨yBar + t • onesVec m, ?_, hdist⟩
    rw [Set.mem_ofPred_eq, psiSet_add_smul_onesVec hA_ne hA_comp]; linarith

/-- Superlevel-set representation `cl (A - ℝ^m_+)ᶜ = {y ∈ ℝ^m | 0 ≤ ψ_A(y)}` for nonempty compact
`A ⊆ ℝ^m`. -/
theorem closure_compl_sub_nonnegOrthant_eq_psiSet_nonneg {m : ℕ} [NeZero m]
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA_ne : A.Nonempty) (hA_comp : IsCompact A) :
    closure (A - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ = {y | 0 ≤ psiSet A y} := by
  have hcompl : (A - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ = {y | 0 < psiSet A y} := by
    rw [sub_nonnegOrthant_eq_psiSet_nonpos hA_ne hA_comp]
    ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hcompl, closure_lt_psiSet_eq_le hA_ne hA_comp 0]

/-! ### Sublevel-set reformulation, shifting lemma, and compact set-relation equivalence -/

/-- For nonempty compact `A, B ⊆ ℝ^m`, strict upper set dominance `A ≺^u B` holds if and only if
there exists `ε > 0` such that `A - ℝ^m_+ ⊆ {y ∈ ℝ^m | ψ_B(y) ≤ -ε}`. -/
theorem euclidSetUpperLt_iff_exists_pos_sub_subset {m : ℕ} [NeZero m]
    {A B : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) (hB_ne : B.Nonempty) (hB_comp : IsCompact B) :
    SetOptimization.euclidSetUpperLt A B ↔
      ∃ ε > 0, A - (ProperCone.nonnegOrthant (Fin m) : Set _) ⊆ {y | psiSet B y ≤ -ε} := by
  constructor
  · intro hAB
    obtain ⟨aBar, haBar, hmax⟩ :=
      hA_comp.exists_isMaxOn hA_ne (continuous_psiSet hB_ne hB_comp).continuousOn
    obtain ⟨bBar, hbBar, hdom⟩ := SetOptimization.euclidSetUpperLt_iff.mp hAB aBar haBar
    obtain ⟨_, _, _, hleB⟩ := exists_mem_psiSet_eq hB_ne hB_comp aBar
    have hpsi_neg : psiSet B aBar < 0 := by
      refine (hleB bBar hbBar).trans_lt (psiVec_lt_iff.mpr fun j ↦ ?_)
      have hj : aBar.ofLp j < bBar.ofLp j := hdom j
      simp only [WithLp.ofLp_sub, Pi.sub_apply]; linarith
    refine ⟨-psiSet B aBar, by linarith, ?_⟩
    rintro _ ⟨a, ha, k, hk, rfl⟩; rw [Set.mem_ofPred_eq, neg_neg]
    have hle_a : a - k ≤ a := fun j ↦ by
      change (a - k).ofLp j ≤ a.ofLp j
      have hkj : 0 ≤ k.ofLp j := ProperCone.mem_nonnegOrthant_iff.mp hk j
      simp only [WithLp.ofLp_sub, Pi.sub_apply]; linarith
    exact (psiSet_mono hB_ne hB_comp hle_a).trans (hmax ha)
  · rintro ⟨ε, hε, hsub⟩; rw [SetOptimization.euclidSetUpperLt_iff]; intro a ha
    have ha_le : psiSet B a ≤ -ε :=
      hsub ⟨a, ha, 0, (ProperCone.nonnegOrthant (Fin m)).zero_mem, sub_zero a⟩
    have hshift : a + ε • onesVec m ∈ B - (ProperCone.nonnegOrthant (Fin m) : Set _) := by
      rw [sub_nonnegOrthant_eq_psiSet_nonpos hB_ne hB_comp, Set.mem_ofPred_eq,
        psiSet_add_smul_onesVec hB_ne hB_comp]
      linarith
    rcases hshift with ⟨b, hb, k, hk, heq⟩; dsimp only at heq
    refine ⟨b, hb, fun j ↦ ?_⟩
    have heqj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp j) heq
    have hkj : 0 ≤ k.ofLp j := ProperCone.mem_nonnegOrthant_iff.mp hk j
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, onesVec_ofLp, smul_eq_mul, mul_one] at heqj
    linarith

private lemma subset_nonnegOrthant_of_subset_interior_union_zero {m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))}
    (hC_sub : C ⊆ interior (ProperCone.nonnegOrthant (Fin m) : Set _) ∪ {0}) :
    C ⊆ (ProperCone.nonnegOrthant (Fin m) : Set _) := fun _ hv ↦
  (hC_sub hv).elim (fun hpos ↦ interior_subset hpos)
    (fun h0 ↦ h0 ▸ (ProperCone.nonnegOrthant (Fin m)).zero_mem)

/-- Any proper cone `C ⊆ (int ℝ^m_+) ∪ {0}` whose open conic interval `(lb, ubA)_C` contains a
nonempty set `A` is automatically regular (both pointed and solid). -/
theorem isRegular_of_subset_posOrthant_of_subset_coneIoo {m : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (hC_sub : (C : Set (EuclideanSpace ℝ (Fin m))) ⊆
      interior (ProperCone.nonnegOrthant (Fin m) : Set _) ∪ {0})
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA_ne : A.Nonempty)
    {lb ubA : EuclideanSpace ℝ (Fin m)} (hA_sub : A ⊆ coneIoo (C : Set _) lb ubA) :
    C.IsRegular := by
  have ⟨a, ha⟩ := hA_ne
  exact ProperCone.isRegular_iff.mpr
    ⟨(ProperCone.isRegular_nonnegOrthant (Fin m)).isSalient.anti
      (subset_nonnegOrthant_of_subset_interior_union_zero hC_sub),
      ProperCone.isSolid_iff.mpr ⟨a - lb, (mem_coneIoo_iff.mp (hA_sub ha)).1⟩⟩

/-- Conic shifting inclusion: for nonempty compact `A ⊆ (lb, ubA)_C` and a proper cone
`C ⊆ (int ℝ^m_+) ∪ {0}`, every point of `cl (A - ℝ^m_+)ᶜ ∩ ({lb} + C)` dominates a point of the
compact slice `cl (A - ℝ^m_+)ᶜ ∩ [lb, ubA]_C` with respect to `ℝ^m_+`. -/
theorem closure_compl_inter_add_cone_subset {m : ℕ} [NeZero m]
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (hC_sub : (C : Set (EuclideanSpace ℝ (Fin m))) ⊆
      interior (ProperCone.nonnegOrthant (Fin m) : Set _) ∪ {0})
    {lb ubA : EuclideanSpace ℝ (Fin m)} (hA_sub : A ⊆ coneIoo (C : Set _) lb ubA) :
    closure (A - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ ∩ ({lb} + (C : Set _)) ⊆
      (closure (A - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ ∩ coneIcc (C : Set _) lb ubA) +
        (ProperCone.nonnegOrthant (Fin m) : Set _) := by
  rintro y ⟨hy_cl, hy_cone⟩; rw [Set.singleton_add] at hy_cone
  rcases hy_cone with ⟨v, hv, rfl⟩; dsimp only at hy_cl ⊢
  have hy_nonneg : 0 ≤ psiSet A (lb + v) := by
    rwa [closure_compl_sub_nonnegOrthant_eq_psiSet_nonneg hA_ne hA_comp, Set.mem_ofPred_eq] at hy_cl
  have ⟨a₀, ha₀⟩ := hA_ne
  have ha₀_pos := interior_subset_interior_nonnegOrthant hC_sub (mem_coneIoo_iff.mp (hA_sub ha₀)).1
  have hlb_neg : psiSet A lb < 0 := by
    obtain ⟨_, _, _, hle⟩ := exists_mem_psiSet_eq hA_ne hA_comp lb
    refine (hle a₀ ha₀).trans_lt (psiVec_lt_iff.mpr fun j ↦ ?_)
    have hj := ProperCone.mem_interior_nonnegOrthant_iff.mp ha₀_pos j
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at hj ⊢; linarith
  let g : ℝ → ℝ := fun t ↦ psiSet A (lb + v - t • v)
  have hg_cont : Continuous g := (continuous_psiSet hA_ne hA_comp).comp
    (continuous_const.sub (continuous_id.smul continuous_const))
  obtain ⟨tBar, htBar, htBar_eq⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hg_cont.continuousOn
    ⟨by simpa [g] using hlb_neg.le, by simpa [g] using hy_nonneg⟩
  have htBar_lt : tBar < 1 := lt_of_le_of_ne htBar.2 fun h1 ↦ by
    have hg1 : g 1 < 0 := by simpa [g] using hlb_neg
    linarith [h1 ▸ htBar_eq]
  let yBar : EuclideanSpace ℝ (Fin m) := lb + v - tBar • v
  have hyBar_cl : yBar ∈ closure (A - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ := by
    rw [closure_compl_sub_nonnegOrthant_eq_psiSet_nonneg hA_ne hA_comp, Set.mem_ofPred_eq]
    exact htBar_eq.ge
  have hyBar_sub : yBar ∈ A - (ProperCone.nonnegOrthant (Fin m) : Set _) := by
    rw [sub_nonnegOrthant_eq_psiSet_nonpos hA_ne hA_comp, Set.mem_ofPred_eq]; exact htBar_eq.le
  rcases hyBar_sub with ⟨a', ha', k', hk', ha'eq⟩; dsimp only at ha'eq
  have hyBar_le : yBar ≤ ubA := fun j ↦ by
    change yBar.ofLp j ≤ ubA.ofLp j
    have heqj := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp j) ha'eq
    have hk'j : 0 ≤ k'.ofLp j := ProperCone.mem_nonnegOrthant_iff.mp hk' j
    have ha'j : a'.ofLp j < ubA.ofLp j := compStrictLt_iff.mp (mem_coneIoo_iff.mp (hA_sub ha')).2 j
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at heqj; linarith
  have hyBar_cone : yBar - lb ∈ C := by
    have hdiff : yBar - lb = (1 - tBar) • v := by
      dsimp [yBar]; rw [add_sub_assoc, add_sub_cancel_left, sub_smul, one_smul]
    rw [hdiff]; exact Submodule.smul_mem C.toSubmodule (⟨1 - tBar, by linarith⟩ : ℝ≥0) hv
  have htv_mem : tBar • v ∈ ProperCone.nonnegOrthant (Fin m) :=
    subset_nonnegOrthant_of_subset_interior_union_zero hC_sub
      (Submodule.smul_mem C.toSubmodule (⟨tBar, htBar.1⟩ : ℝ≥0) hv)
  exact ⟨yBar, ⟨hyBar_cl, mem_coneIcc_iff.mpr ⟨hyBar_cone, hyBar_le⟩⟩, tBar • v, htv_mem,
    sub_add_cancel (lb + v) (tBar • v)⟩

/-- For any `A ⊆ ℝ^m`, the closure of `(A - ℝ^m_+)ᶜ` coincides with `(A - int ℝ^m_+)ᶜ`. -/
theorem closure_compl_sub_nonnegOrthant_eq {m : ℕ} (A : Set (EuclideanSpace ℝ (Fin m))) :
    closure (A - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ =
      (A - interior (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ := by
  apply Subset.antisymm
  · have hopen : IsOpen (A - interior (ProperCone.nonnegOrthant (Fin m) : Set _)) := by
      have heq : A - interior (ProperCone.nonnegOrthant (Fin m) : Set _) =
          ⋃ a ∈ A, (Homeomorph.subLeft a) ''
            interior (ProperCone.nonnegOrthant (Fin m) : Set _) := by
        ext z
        simp only [Set.mem_sub, Set.mem_iUnion, Set.mem_image, Homeomorph.subLeft_apply,
          exists_prop]
      rw [heq]; exact isOpen_biUnion fun a _ ↦ (Homeomorph.subLeft a).isOpenMap _ isOpen_interior
    exact closure_minimal
      (Set.compl_subset_compl.mpr (Set.sub_subset_sub_left interior_subset)) hopen.isClosed_compl
  · intro y hy; rw [Metric.mem_closure_iff]; intro r hr
    obtain ⟨t, ht_pos, hdist⟩ := exists_pos_dist_add_smul_onesVec_lt y hr
    refine ⟨y + t • onesVec m, ?_, hdist⟩
    rintro ⟨a, ha, k, hk, heq⟩; dsimp only at heq
    refine hy ⟨a, ha, k + t • onesVec m, ?_, ?_⟩
    · rw [ProperCone.mem_interior_nonnegOrthant_iff]; intro j
      have hkj : 0 ≤ k.ofLp j := ProperCone.mem_nonnegOrthant_iff.mp hk j
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, onesVec_ofLp,
        smul_eq_mul, mul_one]
      linarith
    · dsimp only; rw [← sub_sub, heq, add_sub_cancel_right]

/-- For nonempty compact `A ⊆ ℝ^m`, `(A - int ℝ^m_+)ᶜ` coincides with `{y ∈ ℝ^m | 0 ≤ ψ_A(y)}`. -/
theorem compl_sub_interior_nonnegOrthant_eq_psiSet_nonneg {m : ℕ} [NeZero m]
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA_ne : A.Nonempty) (hA_comp : IsCompact A) :
    (A - interior (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ = {y | 0 ≤ psiSet A y} := by
  rw [← closure_compl_sub_nonnegOrthant_eq,
    closure_compl_sub_nonnegOrthant_eq_psiSet_nonneg hA_ne hA_comp]

/-- Equivalence between strict upper set dominance `A ≺^u B` and strict lower set dominance on the
compact epigraphical complement slices `cl (A - ℝ^m_+)ᶜ ∩ [lb, ubA]_C` and
`cl (B - ℝ^m_+)ᶜ ∩ [lb, ubB]_C` for nonempty compact `A ⊆ (lb, ubA)_C` and `B ⊆ (lb, ubB)_C` with
respect to a proper cone `C ⊆ (int ℝ^m_+) ∪ {0}`. -/
theorem euclidSetUpperLt_iff_euclidSetLowerLt_coneIcc {m : ℕ} [NeZero m]
    {A B : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) (hB_ne : B.Nonempty) (hB_comp : IsCompact B)
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (hC_sub : (C : Set (EuclideanSpace ℝ (Fin m))) ⊆
      interior (ProperCone.nonnegOrthant (Fin m) : Set _) ∪ {0})
    {lb ubA ubB : EuclideanSpace ℝ (Fin m)}
    (hA_sub : A ⊆ coneIoo (C : Set _) lb ubA) (hB_sub : B ⊆ coneIoo (C : Set _) lb ubB) :
    SetOptimization.euclidSetUpperLt A B ↔
      SetOptimization.euclidSetLowerLt
        (closure (A - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ ∩ coneIcc (C : Set _) lb ubA)
        (closure (B - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ ∩
          coneIcc (C : Set _) lb ubB) := by
  constructor
  · intro hAB
    obtain ⟨ε, hε, hsubε⟩ :=
      (euclidSetUpperLt_iff_exists_pos_sub_subset hA_ne hA_comp hB_ne hB_comp).mp hAB
    have hlevel_sub : {y | -ε ≤ psiSet B y} ⊆
        closure (A - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ := by
      rw [← closure_lt_psiSet_eq_le hB_ne hB_comp (-ε)]
      refine closure_mono fun y hy hyA ↦ ?_
      have hle : psiSet B y ≤ -ε := hsubε hyA
      have hgt : -ε < psiSet B y := hy
      linarith
    rw [SetOptimization.euclidSetLowerLt_iff]
    rintro y ⟨hy_clB, hy_coneB⟩
    let v : EuclideanSpace ℝ (Fin m) := y - lb
    have hvC : v ∈ C := (mem_coneIcc_iff.mp hy_coneB).1
    have ⟨b₀, hb₀⟩ := hB_ne
    have hlb_memB : lb ∈ B - interior (ProperCone.nonnegOrthant (Fin m) : Set _) :=
      ⟨b₀, hb₀, b₀ - lb,
        interior_subset_interior_nonnegOrthant hC_sub (mem_coneIoo_iff.mp (hB_sub hb₀)).1,
        sub_sub_cancel b₀ lb⟩
    have hy_notB : y ∉ B - interior (ProperCone.nonnegOrthant (Fin m) : Set _) := by
      rwa [closure_compl_sub_nonnegOrthant_eq] at hy_clB
    have hv_pos : v ∈ interior (ProperCone.nonnegOrthant (Fin m) : Set _) :=
      (hC_sub hvC).elim id fun h0 ↦ absurd h0 (sub_ne_zero.mpr fun hylb ↦ hy_notB (hylb ▸ hlb_memB))
    have hy_psiB : 0 ≤ psiSet B y := by
      rwa [closure_compl_sub_nonnegOrthant_eq_psiSet_nonneg hB_ne hB_comp,
        Set.mem_ofPred_eq] at hy_clB
    let tBar : ℝ := min (1 / 2) (ε / (2 * (‖v‖ + 1)))
    have htBar_pos : 0 < tBar := lt_min (by norm_num) (by have := norm_nonneg v; positivity)
    have htBar_lt : tBar < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y' : EuclideanSpace ℝ (Fin m) := y - tBar • v
    have hy'_psiB : -ε ≤ psiSet B y' := by
      have hlip := abs_psiSet_sub_le hB_ne hB_comp y y'
      have hnorm : ‖y - y'‖ < ε := by
        dsimp [y']; rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos htBar_pos]
        have hle_eps : tBar ≤ ε / (2 * (‖v‖ + 1)) := min_le_right _ _
        have hden : 2 * (‖v‖ + 1) ≠ 0 := by have := norm_nonneg v; positivity
        calc tBar * ‖v‖ ≤ (ε / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := by nlinarith [norm_nonneg v]
          _ = ε / 2 := by field_simp [hden]
          _ < ε := by linarith
      linarith [(abs_sub_le_iff.mp hlip).1]
    have hy'_cone : y' ∈ {lb} + (C : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [Set.singleton_add]
      refine ⟨(1 - tBar) • v, Submodule.smul_mem C.toSubmodule (⟨1 - tBar, by linarith⟩ : ℝ≥0) hvC,
        ?_⟩
      dsimp [y', v]; rw [sub_smul, one_smul, ← add_sub_assoc, add_sub_cancel]
    obtain ⟨yBar, hyBar_mem, k, hk, hyBar_eq⟩ :=
      closure_compl_inter_add_cone_subset hA_ne hA_comp hC_sub hA_sub
        ⟨hlevel_sub hy'_psiB, hy'_cone⟩
    dsimp only [y'] at hyBar_eq
    refine ⟨yBar, hyBar_mem, fun j ↦ ?_⟩
    have hvj : 0 < v.ofLp j := ProperCone.mem_interior_nonnegOrthant_iff.mp hv_pos j
    have hkj : 0 ≤ k.ofLp j := ProperCone.mem_nonnegOrthant_iff.mp hk j
    have heqj := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp j) hyBar_eq
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at heqj
    nlinarith
  · intro hLow
    by_contra hNotUp
    rw [SetOptimization.euclidSetUpperLt_iff_subset_sub_interior, Set.not_subset] at hNotUp
    obtain ⟨a, ha, ha_notB⟩ := hNotUp
    have ha_clB : a ∈ closure (B - (ProperCone.nonnegOrthant (Fin m) : Set _))ᶜ := by
      rwa [closure_compl_sub_nonnegOrthant_eq]
    have ha_cone : a ∈ {lb} + (C : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [Set.singleton_add]
      exact ⟨a - lb, interior_subset (mem_coneIoo_iff.mp (hA_sub ha)).1, add_sub_cancel lb a⟩
    obtain ⟨aBar, haBar_mem, k₀, hk₀, haBar_eq⟩ :=
      closure_compl_inter_add_cone_subset hB_ne hB_comp hC_sub hB_sub ⟨ha_clB, ha_cone⟩
    dsimp only at haBar_eq
    obtain ⟨yBar, hyBar_mem, hyBar_dom⟩ :=
      SetOptimization.euclidSetLowerLt_iff.mp hLow aBar haBar_mem
    have hyBar_notA : yBar ∉ A - interior (ProperCone.nonnegOrthant (Fin m) : Set _) := by
      have hyBar_cl := hyBar_mem.1; rwa [closure_compl_sub_nonnegOrthant_eq] at hyBar_cl
    refine hyBar_notA ⟨a, ha, a - yBar, ?_, sub_sub_cancel a yBar⟩
    rw [ProperCone.mem_interior_nonnegOrthant_iff]; intro j
    have hdomj : yBar.ofLp j < aBar.ofLp j := hyBar_dom j
    have hk₀j : 0 ≤ k₀.ofLp j := ProperCone.mem_nonnegOrthant_iff.mp hk₀ j
    have heqj := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp j) haBar_eq
    simp only [WithLp.ofLp_add, Pi.add_apply] at heqj
    simp only [WithLp.ofLp_sub, Pi.sub_apply]; linarith

/-! ### Planar disk counterexample showing sharpness of `C ⊆ (int ℝ^m_+) ∪ {0}` -/

/-- Closed Euclidean disk `A = {y ∈ ℝ² | ‖y - (-1, 0)‖₂ ≤ 1}` in `ℝ²`. -/
noncomputable def exampleDiskA : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (WithLp.toLp 2 ![-1, 0]) 1

theorem exampleDiskA_def : exampleDiskA = Metric.closedBall (WithLp.toLp 2 ![-1, 0]) 1 := by rfl

/-- Closed Euclidean disk `B = {y ∈ ℝ² | ‖y - (2, 0)‖₂ ≤ 2}` in `ℝ²`. -/
noncomputable def exampleDiskB : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (WithLp.toLp 2 ![2, 0]) 2

theorem exampleDiskB_def : exampleDiskB = Metric.closedBall (WithLp.toLp 2 ![2, 0]) 2 := by rfl

/-- Common strict lower bound `lb = (-2.1, -2.1)` for the planar disk sharpness example. -/
noncomputable def exampleLb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-21 / 10, -21 / 10]

theorem exampleLb_def : exampleLb = WithLp.toLp 2 ![-21 / 10, -21 / 10] := by rfl

/-- Strict upper bound `ub(A) = (0.1, 1.1)` for `exampleDiskA`. -/
noncomputable def exampleUbA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 11 / 10]

theorem exampleUbA_def : exampleUbA = WithLp.toLp 2 ![1 / 10, 11 / 10] := by rfl

/-- Strict upper bound `ub(B) = (4.1, 2.1)` for `exampleDiskB`. -/
noncomputable def exampleUbB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![41 / 10, 21 / 10]

theorem exampleUbB_def : exampleUbB = WithLp.toLp 2 ![41 / 10, 21 / 10] := by rfl

private lemma coord_bounds_of_mem_closedBall {c y : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hy : y ∈ Metric.closedBall c r) (j : Fin 2) : |y.ofLp j - c.ofLp j| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hj : |y.ofLp j - c.ofLp j| ≤ ‖y - c‖ := by
    simpa only [Real.norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply] using PiLp.norm_apply_le (y - c) j
  exact hj.trans hy

private lemma mem_coneIcc_fin_two_iff {y₁ y₂ y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ coneIcc (ProperCone.nonnegOrthant (Fin 2) : Set _) y₁ y₂ ↔
      (y₁.ofLp 0 ≤ y.ofLp 0 ∧ y₁.ofLp 1 ≤ y.ofLp 1) ∧
        y.ofLp 0 ≤ y₂.ofLp 0 ∧ y.ofLp 1 ≤ y₂.ofLp 1 := by
  rw [mem_coneIcc_iff, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff, Fin.forall_fin_two]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ j ↦ by
      change y.ofLp j ≤ y₂.ofLp j; fin_cases j <;> assumption⟩

private lemma two_two_mem_exampleDiskB : WithLp.toLp 2 ![2, 2] ∈ exampleDiskB := by
  rw [exampleDiskB_def, Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖WithLp.toLp 2 (![2, 2] : Fin 2 → ℝ) - WithLp.toLp 2 ![2, 0]‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- The disk `exampleDiskA` is nonempty and compact in `ℝ²`. -/
theorem exampleDiskA_nonempty_and_isCompact : exampleDiskA.Nonempty ∧ IsCompact exampleDiskA :=
  ⟨Metric.nonempty_closedBall.mpr (by norm_num), isCompact_closedBall _ _⟩

/-- The disk `exampleDiskB` is nonempty and compact in `ℝ²`. -/
theorem exampleDiskB_nonempty_and_isCompact : exampleDiskB.Nonempty ∧ IsCompact exampleDiskB :=
  ⟨Metric.nonempty_closedBall.mpr (by norm_num), isCompact_closedBall _ _⟩

/-- Strict upper set dominance `exampleDiskA ≺^u exampleDiskB` holds for the planar disks. -/
theorem euclidSetUpperLt_exampleDisk :
    SetOptimization.euclidSetUpperLt exampleDiskA exampleDiskB := by
  rw [SetOptimization.euclidSetUpperLt_iff]; intro a ha
  refine ⟨WithLp.toLp 2 ![2, 2], two_two_mem_exampleDiskB, ?_⟩
  rw [Multiobjective.stronglyDominates_iff, Fin.forall_fin_two]
  have h0 := abs_sub_le_iff.mp (coord_bounds_of_mem_closedBall ha 0)
  have h1 := abs_sub_le_iff.mp (coord_bounds_of_mem_closedBall ha 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Inclusion `exampleDiskA ⊆ (lb, ub(A))_C` for `C = ℝ²_+`. -/
theorem exampleDiskA_subset_coneIoo :
    exampleDiskA ⊆ coneIoo (ProperCone.nonnegOrthant (Fin 2) : Set _) exampleLb exampleUbA := by
  intro y hy
  rw [mem_coneIoo_iff, ProperCone.mem_interior_nonnegOrthant_iff, compStrictLt_iff,
    Fin.forall_fin_two, Fin.forall_fin_two]
  have h0 := abs_sub_le_iff.mp (coord_bounds_of_mem_closedBall hy 0)
  have h1 := abs_sub_le_iff.mp (coord_bounds_of_mem_closedBall hy 1)
  simp only [exampleLb_def, exampleUbA_def, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1 ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Inclusion `exampleDiskB ⊆ (lb, ub(B))_C` for `C = ℝ²_+`. -/
theorem exampleDiskB_subset_coneIoo :
    exampleDiskB ⊆ coneIoo (ProperCone.nonnegOrthant (Fin 2) : Set _) exampleLb exampleUbB := by
  intro y hy
  rw [mem_coneIoo_iff, ProperCone.mem_interior_nonnegOrthant_iff, compStrictLt_iff,
    Fin.forall_fin_two, Fin.forall_fin_two]
  have h0 := abs_sub_le_iff.mp (coord_bounds_of_mem_closedBall hy 0)
  have h1 := abs_sub_le_iff.mp (coord_bounds_of_mem_closedBall hy 1)
  simp only [exampleLb_def, exampleUbB_def, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1 ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma mem_closure_compl_exampleDiskA_of_nonneg_or_one_le {w : EuclideanSpace ℝ (Fin 2)}
    (hw : 0 ≤ w.ofLp 0 ∨ 1 ≤ w.ofLp 1) :
    w ∈ closure (exampleDiskA - (ProperCone.nonnegOrthant (Fin 2) : Set _))ᶜ := by
  rw [closure_compl_sub_nonnegOrthant_eq]; rintro ⟨a, ha, k, hk, heq⟩; dsimp only at heq
  have ha0 := (abs_sub_le_iff.mp (coord_bounds_of_mem_closedBall ha 0)).1
  have ha1 := (abs_sub_le_iff.mp (coord_bounds_of_mem_closedBall ha 1)).1
  have hk0 : 0 < k.ofLp 0 := ProperCone.mem_interior_nonnegOrthant_iff.mp hk 0
  have hk1 : 0 < k.ofLp 1 := ProperCone.mem_interior_nonnegOrthant_iff.mp hk 1
  have heq0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  have heq1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    at ha0 ha1 heq0 heq1
  rcases hw with hw0 | hw1 <;> linarith

/-- With `C = ℝ²_+`, the non-strict lower set order `⪯^l` holds between the compact complement
slices of `exampleDiskA` and `exampleDiskB`. -/
theorem euclidSetLowerLe_exampleDisk :
    SetOptimization.euclidSetLowerLe
      (closure (exampleDiskA - (ProperCone.nonnegOrthant (Fin 2) : Set _))ᶜ ∩
        coneIcc (ProperCone.nonnegOrthant (Fin 2) : Set _) exampleLb exampleUbA)
      (closure (exampleDiskB - (ProperCone.nonnegOrthant (Fin 2) : Set _))ᶜ ∩
        coneIcc (ProperCone.nonnegOrthant (Fin 2) : Set _) exampleLb exampleUbB) := by
  rw [SetOptimization.euclidSetLowerLe_iff]; rintro y ⟨hy_clB, hy_coneB⟩
  rw [mem_coneIcc_fin_two_iff] at hy_coneB
  simp only [exampleLb_def, exampleUbB_def, Matrix.cons_val_zero, Matrix.cons_val_one] at hy_coneB
  rcases lt_or_ge (y.ofLp 0) 0 with hy0_neg | hy0_nonneg
  · have hy1_ge_two : 2 ≤ y.ofLp 1 := by
      by_contra hy1_lt; push Not at hy1_lt; rw [closure_compl_sub_nonnegOrthant_eq] at hy_clB
      refine hy_clB ⟨WithLp.toLp 2 ![2, 2], two_two_mem_exampleDiskB,
        WithLp.toLp 2 ![2, 2] - y, ?_, sub_sub_cancel _ y⟩
      rw [ProperCone.mem_interior_nonnegOrthant_iff, Fin.forall_fin_two]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith⟩
    refine ⟨WithLp.toLp 2 ![y.ofLp 0, 11 / 10],
      ⟨mem_closure_compl_exampleDiskA_of_nonneg_or_one_le (Or.inr (by norm_num)), ?_⟩, ?_⟩
    · rw [mem_coneIcc_fin_two_iff]
      simp only [exampleLb_def, exampleUbA_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨hy_coneB.1.1, by norm_num⟩, ⟨by linarith, le_rfl⟩⟩
    · intro j; change (WithLp.toLp 2 ![y.ofLp 0, 11 / 10]).ofLp j ≤ y.ofLp j
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
  · refine ⟨WithLp.toLp 2 ![0, min (y.ofLp 1) (11 / 10)],
      ⟨mem_closure_compl_exampleDiskA_of_nonneg_or_one_le (Or.inl le_rfl), ?_⟩, ?_⟩
    · rw [mem_coneIcc_fin_two_iff]
      simp only [exampleLb_def, exampleUbA_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨by norm_num, le_min hy_coneB.1.2 (by norm_num)⟩, ⟨by norm_num, min_le_right _ _⟩⟩
    · intro j; change (WithLp.toLp 2 ![0, min (y.ofLp 1) (11 / 10)]).ofLp j ≤ y.ofLp j
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact hy0_nonneg
      · exact min_le_left _ _

/-- With `C = ℝ²_+` (violating `C ⊆ (int ℝ²_+) ∪ {0}`), strict lower set dominance `≺^l` fails
between the compact complement slices of `exampleDiskA` and `exampleDiskB`, even though
`exampleDiskA ≺^u exampleDiskB`. -/
theorem not_euclidSetLowerLt_exampleDisk :
    ¬ SetOptimization.euclidSetLowerLt
      (closure (exampleDiskA - (ProperCone.nonnegOrthant (Fin 2) : Set _))ᶜ ∩
        coneIcc (ProperCone.nonnegOrthant (Fin 2) : Set _) exampleLb exampleUbA)
      (closure (exampleDiskB - (ProperCone.nonnegOrthant (Fin 2) : Set _))ᶜ ∩
        coneIcc (ProperCone.nonnegOrthant (Fin 2) : Set _) exampleLb exampleUbB) := by
  intro hLt
  let yHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-21 / 10, 21 / 10]
  have hyHat_clB : yHat ∈ closure (exampleDiskB - (ProperCone.nonnegOrthant (Fin 2) : Set _))ᶜ := by
    rw [closure_compl_sub_nonnegOrthant_eq]; rintro ⟨b, hb, k, hk, heq⟩; dsimp only at heq
    have hb1 := (abs_sub_le_iff.mp (coord_bounds_of_mem_closedBall hb 1)).1
    have hk1 : 0 < k.ofLp 1 := ProperCone.mem_interior_nonnegOrthant_iff.mp hk 1
    have heq1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
    simp only [yHat, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      at hb1 heq1
    linarith
  have hyHat_coneB :
      yHat ∈ coneIcc (ProperCone.nonnegOrthant (Fin 2) : Set _) exampleLb exampleUbB := by
    rw [mem_coneIcc_fin_two_iff]
    simp only [yHat, exampleLb_def, exampleUbB_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩
  obtain ⟨w, hw_mem, hw_dom⟩ :=
    SetOptimization.euclidSetLowerLt_iff.mp hLt yHat ⟨hyHat_clB, hyHat_coneB⟩
  have hw0_ge := (mem_coneIcc_fin_two_iff.mp hw_mem.2).1.1
  have hw0_lt : w.ofLp 0 < yHat.ofLp 0 := hw_dom 0
  simp only [yHat, exampleLb_def, Matrix.cons_val_zero] at hw0_ge hw0_lt
  linarith

end Papers.arxiv_2212_14018
