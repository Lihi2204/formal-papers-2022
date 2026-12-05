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

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2212_14018.Defs

/-!
# Polyhedral Cones `C^α`, Coordinate-Slice Contractions, and Local Cut Bounds

Polyhedral cones `C^α`, boundedness comparisons, `L¹` Banach contraction analysis of `(P_i(ℓ, z̄))`,
and the `m^s` bound on Pareto minimal sets of local cut sets `A(S)` (`arXiv:2212.14018v1`).

## Main declarations

- **Boundedness comparisons and polyhedral cone `C^α` properties**:
  `Papers.arxiv_2212_14018.IsProperlyLowerBounded.isLowerBounded`,
  `Papers.arxiv_2212_14018.IsBoundedOnProd.isProperlyLowerBounded`,
  `Papers.arxiv_2212_14018.BasicSetup.isProperlyLowerBounded_of_isCompact`,
  `Papers.arxiv_2212_14018.isProperlyLowerBounded_fin_one_iff`,
  `Papers.arxiv_2212_14018.polyhedralCone_isRegular`,
  `Papers.arxiv_2212_14018.biUnion_polyhedralConeSet_eq`,
  `Papers.arxiv_2212_14018.exists_gt_subset_polyhedralConeSet`,
  `Papers.arxiv_2212_14018.isProperlyLowerBounded_iff_exists_polyhedralCone`.
- **Coordinate-slice contraction `(P_i(ℓ, z̄))` and local cut-set `m^s` bound**:
  `Papers.arxiv_2212_14018.coordSliceFeasible`,
  `Papers.arxiv_2212_14018.coordSliceContraction`,
  `Papers.arxiv_2212_14018.contractingWith_coordSliceContractionL1`,
  `Papers.arxiv_2212_14018.coordSliceFixedPoint`,
  `Papers.arxiv_2212_14018.exists_isStronglyEfficient_coordSliceFeasible`,
  `Papers.arxiv_2212_14018.localCutSet`,
  `Papers.arxiv_2212_14018.finite_and_ncard_euclidParetoMinimalSet_localCutSet_le`.

## Source correspondence

Read against `epi-reformulation_RMOP.tex` (`arXiv:2212.14018v1`):
- Remark 4.2 (, , ,
  lines 727–738): `IsProperlyLowerBounded.isLowerBounded`, `IsBoundedOnProd.isProperlyLowerBounded`,
  `BasicSetup.isProperlyLowerBounded_of_isCompact`, `isProperlyLowerBounded_fin_one_iff`.
- Proposition 4.12 (, ,
  , lines 974–1011): `polyhedralCone_subset_posOrthant_union_zero`,
  `onesVec_mem_interior_polyhedralCone`, `polyhedralCone_isSalient`, `polyhedralCone_isSolid`,
  `polyhedralCone_isRegular`, `biUnion_polyhedralConeSet_eq`, `polyhedralConeSet_mono`,
  `polyhedralCone_mono`, `exists_gt_subset_polyhedralConeSet`, `exists_subset_polyhedralConeSet`,
  `exists_gt_le_polyhedralCone`.
- Proposition 4.13 (, lines 1014–1016):
  `isProperlyLowerBounded_iff_exists_polyhedralCone`.
- Lemma 4.14 (, `\eqref{plzi}`, lines 1022–1107):
  `coordSliceFeasible`, `coordSliceContraction`, `coordSliceContractionL1`,
  `coordSliceContraction_le_self`, `coordSliceContraction_mem_coordSliceFeasible`,
  `contractingWith_coordSliceContractionL1`, `coordSliceFixedPoint`,
  `isStronglyEfficient_coordSliceFixedPoint`, `exists_isStronglyEfficient_coordSliceFeasible`.
- Lemma 4.15 (, lines 1112–1150): `localCutSet`,
  `localCutSet_eq_ite_ncard`, `isCompact_localCutSet`,
  `finite_and_ncard_euclidParetoMinimalSet_localCutSet_le`,
  `ncard_euclidParetoMinimalSet_localCutSet_le`.

## Formalization Notes

None in this module.
-/

public section
namespace Papers.arxiv_2212_14018
open Set Filter
open scoped Pointwise NNReal Topology

/-! ### Properties of the polyhedral cones `C^α` -/

private lemma one_le_cast_of_neZero (m : ℕ) [NeZero m] : (1 : ℝ) ≤ m := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
private lemma pos_of_sub_one_lt {m : ℕ} [NeZero m] {α : ℝ} (hα : (m : ℝ) - 1 < α) : 0 < α := by
  linarith [one_le_cast_of_neZero m]

/-- For `α > m - 1`, every vector in `C^α` lies in `(int ℝ^m_+) ∪ {0}`. -/
theorem polyhedralCone_subset_posOrthant_union_zero {m : ℕ} {α : ℝ}
    (hα : (m : ℝ) - 1 < α) : (polyhedralCone m α : Set (EuclideanSpace ℝ (Fin m))) ⊆
      interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0} := by
  intro y hy; rw [coe_polyhedralCone, mem_polyhedralConeSet_iff] at hy
  let S : ℝ := ∑ j : Fin m, y.ofLp j
  have hb : ∀ i : Fin m, S - y.ofLp i ≤ α * y.ofLp i := fun i ↦ by
    have h := Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ y.ofLp j) (Finset.mem_univ i)
    dsimp [S]; linarith [hy i]
  have hsum : ((m : ℝ) - 1) * S ≤ α * S := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hb i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at h1; dsimp [S] at h1 ⊢; linarith
  have hS_nn : 0 ≤ S := by have : 0 < α - ((m : ℝ) - 1) := by { linarith }; nlinarith
  have hα1 : 0 < α + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hy_nn : ∀ i : Fin m, 0 ≤ y.ofLp i := fun i ↦ by have := hb i; nlinarith
  by_cases hy0 : y = 0
  · exact Or.inr hy0
  · refine Or.inl (ProperCone.mem_interior_nonnegOrthant_iff.mpr fun i ↦
      lt_of_le_of_ne (hy_nn i) fun hzero ↦ hy0 ?_)
    have hbi := hb i; rw [← hzero, mul_zero, sub_zero] at hbi
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hy_nn j).mp (le_antisymm hbi hS_nn)
    exact (WithLp.equiv 2 (Fin m → ℝ)).injective (funext fun j ↦ hall j (Finset.mem_univ j))
/-- Set-level form of `polyhedralCone_subset_posOrthant_union_zero` for `polyhedralConeSet`. -/
theorem polyhedralConeSet_subset_posOrthant_union_zero {m : ℕ} {α : ℝ}
    (hα : (m : ℝ) - 1 < α) : polyhedralConeSet m α ⊆
      interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0} := by
  simpa only [coe_polyhedralCone] using polyhedralCone_subset_posOrthant_union_zero hα
/-- For `α > m - 1`, the polyhedral cone `C^α` is contained in `ℝ^m_+`. -/
theorem polyhedralCone_subset_nonnegOrthant {m : ℕ} {α : ℝ} (hα : (m : ℝ) - 1 < α) :
    polyhedralConeSet m α ⊆
      (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) := fun _ hy ↦
  (polyhedralConeSet_subset_posOrthant_union_zero hα hy).elim (fun h ↦ interior_subset h)
    fun h ↦ h ▸ (ProperCone.nonnegOrthant (Fin m)).zero_mem

private lemma openHalfspaceInter_subset_interior_polyhedralCone {m : ℕ} {α : ℝ} :
    (⋂ i : Fin m, {y : EuclideanSpace ℝ (Fin m) |
        ∑ j ∈ Finset.univ.erase i, y.ofLp j < α * y.ofLp i}) ⊆
      interior (polyhedralCone m α : Set (EuclideanSpace ℝ (Fin m))) :=
  interior_maximal (fun _ hy ↦ by
      rw [coe_polyhedralCone, mem_polyhedralConeSet_iff]
      exact fun i ↦ (Set.mem_iInter.mp hy i).le)
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt
      (continuous_finsetSum _ fun j _ ↦ PiLp.continuous_apply 2 _ j)
      (continuous_const.mul (PiLp.continuous_apply 2 _ i)))
/-- For `α > m - 1` (`m ≥ 1`), the all-ones vector `e` lies in the interior of `C^α`. -/
theorem onesVec_mem_interior_polyhedralCone {m : ℕ} [NeZero m] {α : ℝ} (hα : (m : ℝ) - 1 < α) :
    onesVec m ∈ interior (polyhedralCone m α : Set (EuclideanSpace ℝ (Fin m))) := by
  refine openHalfspaceInter_subset_interior_polyhedralCone (Set.mem_iInter.mpr fun i ↦ ?_)
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [Set.mem_ofPred_eq]; simp only [onesVec_ofLp, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_sub hm_pos, Nat.cast_one]; exact hα
/-- For `α > m - 1` (`m ≥ 1`), `C^α` is pointed (`IsSalient`). -/
theorem polyhedralCone_isSalient {m : ℕ} [NeZero m] {α : ℝ} (hα : (m : ℝ) - 1 < α) :
    (polyhedralCone m α).IsSalient := by
  rw [ProperCone.isSalient_iff]; intro x hx hnx; by_contra hx0
  let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  have h1 := ProperCone.mem_interior_nonnegOrthant_iff.mp
    ((polyhedralCone_subset_posOrthant_union_zero hα hx).resolve_right hx0) i₀
  have h2 := ProperCone.mem_interior_nonnegOrthant_iff.mp
    ((polyhedralCone_subset_posOrthant_union_zero hα hnx).resolve_right (neg_ne_zero.mpr hx0)) i₀
  simp only [WithLp.ofLp_neg, Pi.neg_apply] at h2; linarith
/-- For `α > m - 1` (`m ≥ 1`), `C^α` has nonempty interior (`IsSolid`). -/
theorem polyhedralCone_isSolid {m : ℕ} [NeZero m] {α : ℝ} (hα : (m : ℝ) - 1 < α) :
    (polyhedralCone m α).IsSolid :=
  ProperCone.isSolid_iff.mpr ⟨onesVec m, onesVec_mem_interior_polyhedralCone hα⟩
/-- For `α > m - 1` (`m ≥ 1`), `C^α` is a regular proper cone (both pointed and solid). -/
theorem polyhedralCone_isRegular {m : ℕ} [NeZero m] {α : ℝ} (hα : (m : ℝ) - 1 < α) :
    (polyhedralCone m α).IsRegular :=
  ProperCone.isRegular_iff.mpr ⟨polyhedralCone_isSalient hα, polyhedralCone_isSolid hα⟩

/-- The union `⋃_{α > m - 1} C^α` equals `(int ℝ^m_+) ∪ {0}` for `m ≥ 1`. -/
theorem biUnion_polyhedralConeSet_eq (m : ℕ) [NeZero m] :
    (⋃ (α : ℝ) (_ : (m : ℝ) - 1 < α), polyhedralConeSet m α) =
      interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0} := by
  refine Subset.antisymm
    (iUnion₂_subset fun α hα ↦ polyhedralConeSet_subset_posOrthant_union_zero hα) ?_
  rintro y (hy | rfl)
  · rw [ProperCone.mem_interior_nonnegOrthant_iff] at hy
    let α : ℝ := max (m : ℝ) ((Finset.univ : Finset (Fin m)).sup' Finset.univ_nonempty
      fun i ↦ (∑ j ∈ Finset.univ.erase i, y.ofLp j) / y.ofLp i)
    refine mem_iUnion₂.mpr ⟨α, lt_of_lt_of_le (by linarith) (le_max_left _ _),
      mem_polyhedralConeSet_iff.mpr fun i ↦ ?_⟩
    have hdiv : (∑ j ∈ Finset.univ.erase i, y.ofLp j) / y.ofLp i ≤ α :=
      (Finset.le_sup' (fun k : Fin m ↦ (∑ j ∈ Finset.univ.erase k, y.ofLp j) / y.ofLp k)
        (Finset.mem_univ i)).trans (le_max_right _ _)
    linarith [(div_le_iff₀ (hy i)).mp hdiv]
  · exact mem_iUnion₂.mpr ⟨(m : ℝ), by linarith, by simp [mem_polyhedralConeSet_iff]⟩
/-- Monotonicity of `{C^α}_{α > m - 1}` with respect to set inclusion. -/
theorem polyhedralConeSet_mono {m : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : (m : ℝ) - 1 < α₁) (hα : α₁ ≤ α₂) :
    polyhedralConeSet m α₁ ⊆ polyhedralConeSet m α₂ := fun y hy ↦ by
  have hy_nn := ProperCone.mem_nonnegOrthant_iff.mp (polyhedralCone_subset_nonnegOrthant hα₁ hy)
  rw [mem_polyhedralConeSet_iff] at hy ⊢
  exact fun i ↦ (hy i).trans (mul_le_mul_of_nonneg_right hα (hy_nn i))
/-- Order monotonicity of the bundled proper cones `polyhedralCone m α` for `α₁ > m - 1`. -/
theorem polyhedralCone_mono {m : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : (m : ℝ) - 1 < α₁) (hα : α₁ ≤ α₂) : polyhedralCone m α₁ ≤ polyhedralCone m α₂ := by
  rw [← SetLike.coe_subset_coe, coe_polyhedralCone, coe_polyhedralCone]
  exact polyhedralConeSet_mono hα₁ hα

/-- Any closed cone `C ⊆ (int ℝ^m_+) ∪ {0}` is contained in `C^α` for some `α > m - 1`. -/
theorem exists_gt_subset_polyhedralConeSet {m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))} (hC_closed : IsClosed C)
    (hC_cone : ∀ (t : ℝ), 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hC_sub : C ⊆
      interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0}) :
    ∃ α > (m : ℝ) - 1, C ⊆ polyhedralConeSet m α := by
  by_contra! hcontra
  choose v hvC hv_not using fun k : ℕ ↦
    Set.not_subset.mp (hcontra ((m : ℝ) + k) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  have hv_ne : ∀ k : ℕ, v k ≠ 0 := fun k h0 ↦ hv_not k (by simp [h0, mem_polyhedralConeSet_iff])
  let c : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ ‖v k‖⁻¹ • v k
  have hc_mem : ∀ k : ℕ, c k ∈ C ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := fun k ↦
    ⟨hC_cone _ (inv_nonneg.mpr (norm_nonneg _)) _ (hvC k), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne k))]⟩
  have hc_not : ∀ k : ℕ, c k ∉ polyhedralConeSet m ((m : ℝ) + k) := fun k hck ↦ by
    rw [← coe_polyhedralCone] at hck
    have hsmul : (⟨‖v k‖, norm_nonneg _⟩ : ℝ≥0) • c k ∈ polyhedralCone m ((m : ℝ) + k) :=
      Submodule.smul_mem (polyhedralCone m ((m : ℝ) + k)).toSubmodule _ hck
    have heq : (⟨‖v k‖, norm_nonneg _⟩ : ℝ≥0) • c k = v k := by
      change ‖v k‖ • (‖v k‖⁻¹ • v k) = v k
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv_ne k)), one_smul]
    rw [heq, ← SetLike.mem_coe, coe_polyhedralCone] at hsmul; exact hv_not k hsmul
  obtain ⟨cBar, ⟨hcBarC, hcBarS⟩, φ, hφ_mono, hφ_lim⟩ :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).inter_left hC_closed).tendsto_subseq hc_mem
  have hcBar_ne : cBar ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hcBarS; norm_num at hcBarS
  have hcBar_pos : ∀ i : Fin m, 0 < cBar.ofLp i :=
    ProperCone.mem_interior_nonnegOrthant_iff.mp ((hC_sub hcBarC).resolve_right hcBar_ne)
  choose idx hidx using fun n : ℕ ↦ by
    have hn := hc_not (φ n); rw [mem_polyhedralConeSet_iff] at hn; push Not at hn; exact hn
  obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber idx
  let S_i : ℝ := ∑ j ∈ Finset.univ.erase i, cBar.ofLp j
  have hev1 := (((PiLp.continuous_apply 2 _ i).tendsto cBar).comp hφ_lim).eventually
    (Ioi_mem_nhds (show cBar.ofLp i / 2 < cBar.ofLp i by linarith [hcBar_pos i]))
  have hev2 := (((continuous_finsetSum _ fun j _ ↦ PiLp.continuous_apply 2 _ j).tendsto cBar).comp
    hφ_lim).eventually (Iio_mem_nhds (show S_i < S_i + 1 by linarith))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hev1.and hev2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (|S_i| + 1) / cBar.ofLp i)
  obtain ⟨n, hn_mem, hn_gt⟩ := (Set.infinite_coe_iff.mp hi_inf).exists_gt (max N₁ N₂)
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hn_mem
  have hn2 : (N₂ : ℝ) < φ n := lt_of_lt_of_le (b := (n : ℝ))
    (by exact_mod_cast (le_max_right N₁ N₂).trans_lt hn_gt) (by exact_mod_cast hφ_mono.id_le n)
  obtain ⟨hlo, hhi⟩ := hN₁ n ((le_max_left N₁ N₂).trans hn_gt.le)
  have h1 : ((m : ℝ) + φ n) * (cBar.ofLp i / 2) ≤ ((m : ℝ) + φ n) * (c (φ n)).ofLp i :=
    mul_le_mul_of_nonneg_left hlo.le (by positivity)
  have h2 : (N₂ : ℝ) * (cBar.ofLp i / 2) ≤ ((m : ℝ) + φ n) * (cBar.ofLp i / 2) :=
    mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      (by linarith [hcBar_pos i])
  dsimp at hhi; linarith [(div_lt_iff₀ (hcBar_pos i)).mp hN₂, hn_mem ▸ hidx n, le_abs_self S_i]
/-- Any closed cone `C ⊆ (int ℝ^m_+) ∪ {0}` is contained in `C^α` for some `α ∈ ℝ`. -/
theorem exists_subset_polyhedralConeSet {m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))} (hC_closed : IsClosed C)
    (hC_cone : ∀ (t : ℝ), 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hC_sub : C ⊆
      interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0}) :
    ∃ α : ℝ, C ⊆ polyhedralConeSet m α :=
  let ⟨α, _, hsub⟩ := exists_gt_subset_polyhedralConeSet hC_closed hC_cone hC_sub; ⟨α, hsub⟩
/-- Every `ProperCone` `C ⊆ (int ℝ^m_+) ∪ {0}` satisfies `C ≤ polyhedralCone m α` (`α > m - 1`). -/
theorem exists_gt_le_polyhedralCone {m : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (hC_sub : (C : Set (EuclideanSpace ℝ (Fin m))) ⊆
      interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) ∪ {0}) :
    ∃ α > (m : ℝ) - 1, C ≤ polyhedralCone m α := by
  obtain ⟨α, hα, hsub⟩ := exists_gt_subset_polyhedralConeSet C.isClosed
    (fun t ht _ hc ↦ Submodule.smul_mem C.toSubmodule (⟨t, ht⟩ : ℝ≥0) hc) hC_sub
  exact ⟨α, hα, SetLike.coe_subset_coe.mp (coe_polyhedralCone m α ▸ hsub)⟩

/-! ### Boundedness comparisons and reduction of proper lower boundedness to `C^α` -/

/-- Proper lower boundedness implies lower boundedness when `m ≥ 1`. -/
theorem IsProperlyLowerBounded.isLowerBounded {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : IsProperlyLowerBounded Ω U f) : IsLowerBounded Ω U f := by
  obtain ⟨lb, C, hC⟩ := isProperlyLowerBounded_iff.mp h
  obtain ⟨_, _, hC_sub, himg⟩ := isProperlyLowerBoundedWith_iff.mp hC
  refine isLowerBounded_iff.mpr ⟨lb, himg.trans fun _ hy ↦ ?_⟩
  rcases Set.mem_add.mp hy with ⟨a, ha, b, hb, rfl⟩
  exact Set.add_mem_add ha (interior_subset_interior_nonnegOrthant hC_sub hb)

/-- Boundedness of `f(Ω × U)` implies proper lower boundedness when `m ≥ 1`. -/
theorem IsBoundedOnProd.isProperlyLowerBounded {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : IsBoundedOnProd Ω U f) : IsProperlyLowerBounded Ω U f := by
  obtain ⟨R, hR⟩ := (isBoundedOnProd_iff.mp h).subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  have hm_lt : (m : ℝ) - 1 < (m : ℝ) := by linarith
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  let M : ℝ := max R 0 + 1
  let t : ℝ := 2 * (m : ℝ) * M
  let lb : EuclideanSpace ℝ (Fin m) := -(t • onesVec m)
  refine isProperlyLowerBounded_iff.mpr ⟨lb, polyhedralCone m (m : ℝ),
    isProperlyLowerBoundedWith_iff.mpr ⟨polyhedralCone_isSalient hm_lt,
      polyhedralCone_isSolid hm_lt, polyhedralCone_subset_posOrthant_union_zero hm_lt,
      fun y hy ↦ ?_⟩⟩
  have hy_norm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hy
  have hcoord : ∀ j : Fin m, |y.ofLp j| ≤ M := fun j ↦
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y j).trans (hy_norm.trans <|
      (le_max_left R 0).trans (by dsimp [M]; linarith))
  let v : EuclideanSpace ℝ (Fin m) := y - lb
  have hv : ∀ j : Fin m, v.ofLp j = y.ofLp j + t := fun j ↦ by
    dsimp [v, lb]; simp only [onesVec_ofLp, mul_one]; ring
  rw [Set.singleton_add]
  refine ⟨v, openHalfspaceInter_subset_interior_polyhedralCone
    (Set.mem_iInter.mpr fun i ↦ ?_), add_sub_cancel lb y⟩
  rw [Set.mem_ofPred_eq]
  have hsum : ∑ j ∈ Finset.univ.erase i, v.ofLp j ≤ ((m : ℝ) - 1) * (M + t) :=
    (Finset.sum_le_sum (g := fun _ ↦ M + t) fun j _ ↦ by
      have := (abs_le.mp (hcoord j)).2; linarith [hv j]).trans_eq <| by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm_pos, Nat.cast_one]
  have hi : -M + t ≤ v.ofLp i := by rw [hv i]; linarith [(abs_le.mp (hcoord i)).1]
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hm1 : (1 : ℝ) ≤ m := one_le_cast_of_neZero m
  dsimp [t] at hsum hi; nlinarith
/-- Under `BasicSetup`, compactness of `Ω` implies proper lower boundedness of `f` (`m ≥ 1`). -/
theorem BasicSetup.isProperlyLowerBounded_of_isCompact {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : BasicSetup Ω U f) (hΩ : IsCompact Ω) : IsProperlyLowerBounded Ω U f :=
  (isBoundedOnProd_iff.mpr
    ((hΩ.prod h.uncertainty_compact).image_of_continuousOn h.f_continuousOn).isBounded
      ).isProperlyLowerBounded
/-- For `m = 1`, proper lower boundedness and lower boundedness on `Ω × U` coincide. -/
theorem isProperlyLowerBounded_fin_one_iff {n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)} :
    IsProperlyLowerBounded Ω U f ↔ IsLowerBounded Ω U f := by
  refine ⟨fun h ↦ h.isLowerBounded, fun h ↦ ?_⟩
  obtain ⟨lb, himg⟩ := isLowerBounded_iff.mp h
  obtain ⟨hsal, hsol⟩ := ProperCone.isRegular_iff.mp (ProperCone.isRegular_nonnegOrthant (Fin 1))
  refine isProperlyLowerBounded_iff.mpr ⟨lb, ProperCone.nonnegOrthant (Fin 1),
    isProperlyLowerBoundedWith_iff.mpr ⟨hsal, hsol, fun v hv ↦ ?_, himg⟩⟩
  rcases eq_or_lt_of_le (ProperCone.mem_nonnegOrthant_iff.mp hv 0) with h0 | hpos
  · exact Or.inr <| (WithLp.equiv 2 (Fin 1 → ℝ)).injective <| funext fun j ↦ by
      rw [Subsingleton.elim j 0]; exact h0.symm
  · exact Or.inl <| ProperCone.mem_interior_nonnegOrthant_iff.mpr <| Fin.forall_fin_one.mpr hpos
/-- Proper lower boundedness holds on `Ω × U` (`m ≥ 1`) if and only if it holds with respect to
`polyhedralCone m α` for some `α > m - 1`. -/
theorem isProperlyLowerBounded_iff_exists_polyhedralCone {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} :
    IsProperlyLowerBounded Ω U f ↔
      ∃ (lb : EuclideanSpace ℝ (Fin m)) (α : ℝ), (m : ℝ) - 1 < α ∧
        IsProperlyLowerBoundedWith Ω U f lb (polyhedralCone m α) := by
  refine ⟨fun h ↦ ?_,
    fun ⟨lb, α, _, h⟩ ↦ isProperlyLowerBounded_iff.mpr ⟨lb, polyhedralCone m α, h⟩⟩
  obtain ⟨lb, C, hC⟩ := isProperlyLowerBounded_iff.mp h
  obtain ⟨_, _, hC_sub, himg⟩ := isProperlyLowerBoundedWith_iff.mp hC
  obtain ⟨α, hα, hCle⟩ := exists_gt_le_polyhedralCone C hC_sub
  refine ⟨lb, α, hα, isProperlyLowerBoundedWith_iff.mpr ⟨polyhedralCone_isSalient hα,
    polyhedralCone_isSolid hα, polyhedralCone_subset_posOrthant_union_zero hα,
    himg.trans fun _ hy ↦ ?_⟩⟩
  rcases Set.mem_add.mp hy with ⟨a, ha, b, hb, rfl⟩
  exact Set.add_mem_add ha (interior_mono (SetLike.coe_subset_coe.mpr hCle) hb)

/-! ### Coordinate-slice problem `(P_i(ℓ, zBar))` and `L¹` Banach contraction -/

/-- Feasible set of `(P_i(ℓ, zBar))`: `{y | y_i = zBar_i ∧ y ∈ [a, b]_{C^α} ∩ ({ℓ} + ℝ^m_+)}`. -/
def coordSliceFeasible (m : ℕ) (α : ℝ) (a b ℓ zBar : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {y | y.ofLp i = zBar.ofLp i ∧ y ∈ coneIcc (polyhedralConeSet m α) a b ∩
    ({ℓ} + (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))}
/-- Definitional expansion of `coordSliceFeasible`. -/
theorem coordSliceFeasible_def (m : ℕ) (α : ℝ) (a b ℓ zBar : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : coordSliceFeasible m α a b ℓ zBar i =
      {y | y.ofLp i = zBar.ofLp i ∧ y ∈ coneIcc (polyhedralConeSet m α) a b ∩
        ({ℓ} + (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))} := by rfl
/-- Explicit inequality characterization of membership in `coordSliceFeasible`. -/
@[simp, grind =]
theorem mem_coordSliceFeasible_iff {m : ℕ} {α : ℝ} {a b ℓ zBar : EuclideanSpace ℝ (Fin m)}
    {i : Fin m} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ coordSliceFeasible m α a b ℓ zBar i ↔ y.ofLp i = zBar.ofLp i ∧
      (∀ k : Fin m, ∑ j ∈ Finset.univ.erase k, (y.ofLp j - a.ofLp j) ≤
        α * (y.ofLp k - a.ofLp k)) ∧ ℓ ≤ y ∧ y ≤ b := by
  have hadd : y ∈ ({ℓ} + (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m)))) ↔
      ℓ ≤ y := by
    rw [Set.singleton_add, Set.mem_image]
    refine ⟨fun ⟨v, hv, heq⟩ j ↦ ?_,
      fun hle ↦ ⟨y - ℓ, ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ sub_nonneg.mpr (hle j),
        add_sub_cancel ℓ y⟩⟩
    have hj := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp j) heq
    simp only [WithLp.ofLp_add, Pi.add_apply] at hj; change ℓ.ofLp j ≤ y.ofLp j
    linarith [ProperCone.mem_nonnegOrthant_iff.mp hv j]
  simp only [coordSliceFeasible, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_coneIcc_iff,
    mem_polyhedralConeSet_iff, WithLp.ofLp_sub, Pi.sub_apply, hadd]; tauto
/-- Closedness of the feasible set `coordSliceFeasible m α a b ℓ zBar i`. -/
theorem isClosed_coordSliceFeasible (m : ℕ) (α : ℝ) (a b ℓ zBar : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : IsClosed (coordSliceFeasible m α a b ℓ zBar i) := by
  have heq : coordSliceFeasible m α a b ℓ zBar i =
      {y | y.ofLp i = zBar.ofLp i} ∩ ((fun y ↦ y - a) ⁻¹' polyhedralConeSet m α) ∩
        (⋂ j : Fin m, {y | ℓ.ofLp j ≤ y.ofLp j}) ∩ (⋂ j : Fin m, {y | y.ofLp j ≤ b.ofLp j}) := by
    ext y; simp only [mem_coordSliceFeasible_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_preimage, mem_polyhedralConeSet_iff, WithLp.ofLp_sub, Pi.sub_apply, Set.mem_iInter]
    tauto
  have hC : IsClosed (polyhedralConeSet m α) :=
    coe_polyhedralCone m α ▸ (polyhedralCone m α).isClosed
  rw [heq]
  exact (((isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const).inter
    (hC.preimage (continuous_id.sub continuous_const))).inter
      (isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j))).inter
    (isClosed_iInter fun j ↦ isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const)

/-- Coordinate-slice operator `T : ℝ^m → ℝ^m` fixing coordinate `i` at `zBar_i` and updating
`k ≠ i` to `max(ℓ_k, a_k + (∑_{j ≠ k} (y_j - a_j)) / α)`. -/
noncomputable def coordSliceContraction (m : ℕ) (α : ℝ) (a ℓ zBar : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k : Fin m ↦ if k = i then zBar.ofLp i
    else max (ℓ.ofLp k) (a.ofLp k + (∑ j ∈ Finset.univ.erase k, (y.ofLp j - a.ofLp j)) / α)
/-- Definitional expansion of `coordSliceContraction`. -/
theorem coordSliceContraction_def (m : ℕ) (α : ℝ) (a ℓ zBar : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) :
    coordSliceContraction m α a ℓ zBar i y = WithLp.toLp 2 fun k : Fin m ↦
      if k = i then zBar.ofLp i
      else max (ℓ.ofLp k) (a.ofLp k + (∑ j ∈ Finset.univ.erase k, (y.ofLp j - a.ofLp j)) / α) :=
  by rfl
/-- Coordinatewise formula for `coordSliceContraction`. -/
@[simp, grind =]
theorem coordSliceContraction_ofLp (m : ℕ) (α : ℝ) (a ℓ zBar : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    (coordSliceContraction m α a ℓ zBar i y).ofLp k = if k = i then zBar.ofLp i
      else max (ℓ.ofLp k) (a.ofLp k + (∑ j ∈ Finset.univ.erase k, (y.ofLp j - a.ofLp j)) / α) :=
  by rfl
/-- Representation of `coordSliceContraction` on `(ℝ^m, ‖·‖_1)` (`PiLp 1`). -/
noncomputable def coordSliceContractionL1 (m : ℕ) (α : ℝ) (a ℓ zBar : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (y : PiLp 1 fun _ : Fin m ↦ ℝ) : PiLp 1 fun _ : Fin m ↦ ℝ :=
  WithLp.toLp 1 (coordSliceContraction m α a ℓ zBar i (WithLp.toLp 2 y.ofLp)).ofLp
/-- Coordinatewise formula for `coordSliceContractionL1`. -/
@[simp, grind =]
theorem coordSliceContractionL1_ofLp (m : ℕ) (α : ℝ) (a ℓ zBar : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (y : PiLp 1 fun _ : Fin m ↦ ℝ) (k : Fin m) :
    (coordSliceContractionL1 m α a ℓ zBar i y).ofLp k = if k = i then zBar.ofLp i
      else max (ℓ.ofLp k) (a.ofLp k + (∑ j ∈ Finset.univ.erase k, (y.ofLp j - a.ofLp j)) / α) :=
  by rfl

/-- For `α > 0`, `coordSliceContraction` satisfies `T(y) ≤ y` on feasible vectors `y`. -/
theorem coordSliceContraction_le_self {m : ℕ} {α : ℝ} (hα : 0 < α)
    {a b ℓ zBar : EuclideanSpace ℝ (Fin m)} {i : Fin m} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ coordSliceFeasible m α a b ℓ zBar i) :
    coordSliceContraction m α a ℓ zBar i y ≤ y := by
  obtain ⟨hyi, hyC, hyℓ, _⟩ := mem_coordSliceFeasible_iff.mp hy
  intro k; change (coordSliceContraction m α a ℓ zBar i y).ofLp k ≤ y.ofLp k
  rw [coordSliceContraction_ofLp]; split_ifs with hki
  · rw [hki, hyi]
  · exact max_le (hyℓ k) (by linarith [(div_le_iff₀ hα).mpr (mul_comm α _ ▸ hyC k)])
/-- For `α > 0`, `coordSliceContraction` maps `coordSliceFeasible` into itself. -/
theorem coordSliceContraction_mem_coordSliceFeasible {m : ℕ} {α : ℝ} (hα : 0 < α)
    {a b ℓ zBar : EuclideanSpace ℝ (Fin m)} {i : Fin m} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ coordSliceFeasible m α a b ℓ zBar i) :
    coordSliceContraction m α a ℓ zBar i y ∈ coordSliceFeasible m α a b ℓ zBar i := by
  have hle := coordSliceContraction_le_self hα hy
  obtain ⟨hyi, hyC, hyℓ, hyb⟩ := mem_coordSliceFeasible_iff.mp hy
  refine mem_coordSliceFeasible_iff.mpr ⟨by simp, fun k ↦ ?_, fun k ↦ ?_, hle.trans hyb⟩
  · have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase k) ↦
      sub_le_sub_right (hle j) (a.ofLp j)
    rw [coordSliceContraction_ofLp]; split_ifs with hki
    · subst hki; rw [← hyi]; exact hsum_le.trans (hyC k)
    · have hmul := mul_le_mul_of_nonneg_left
        (sub_le_sub_right (le_max_right (ℓ.ofLp k)
          (a.ofLp k + (∑ j ∈ Finset.univ.erase k, (y.ofLp j - a.ofLp j)) / α)) (a.ofLp k)) hα.le
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hα.ne'] at hmul; exact hsum_le.trans hmul
  · change ℓ.ofLp k ≤ (coordSliceContraction m α a ℓ zBar i y).ofLp k
    rw [coordSliceContraction_ofLp]; split_ifs with hki
    · subst hki; rw [← hyi]; exact hyℓ k
    · exact le_max_left _ _

private lemma abs_max_sub_max_le_right (c u₁ u₂ : ℝ) : |max c u₁ - max c u₂| ≤ |u₁ - u₂| :=
  abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr <| max_le
      ((le_max_left c u₂).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (by linarith [le_max_right c u₂, le_abs_self (u₁ - u₂)]),
    sub_le_iff_le_add'.mpr <| max_le
      ((le_max_left c u₁).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (by linarith [le_max_right c u₁, neg_le_abs (u₁ - u₂)])⟩
/-- Nonnegative contraction factor `(m - 1) / α` for `coordSliceContractionL1` when `α > m - 1`. -/
noncomputable def coordSliceContractionFactor (m : ℕ) (α : ℝ) : ℝ≥0 :=
  Real.toNNReal (((m : ℝ) - 1) / α)
/-- For `α > m - 1` (`m ≥ 1`), `(coordSliceContractionFactor m α : ℝ) = (m - 1) / α`. -/
@[simp]
theorem coe_coordSliceContractionFactor {m : ℕ} [NeZero m] {α : ℝ} (hα : (m : ℝ) - 1 < α) :
    (coordSliceContractionFactor m α : ℝ) = ((m : ℝ) - 1) / α :=
  Real.coe_toNNReal _ <| div_nonneg (sub_nonneg.mpr (one_le_cast_of_neZero m))
    (pos_of_sub_one_lt hα).le
/-- For `α > m - 1` (`m ≥ 1`), `coordSliceContractionL1` is a contraction on `(ℝ^m, ‖·‖_1)` with
contraction factor `coordSliceContractionFactor m α = (m - 1) / α < 1`. -/
theorem contractingWith_coordSliceContractionL1 {m : ℕ} [NeZero m] {α : ℝ}
    (hα : (m : ℝ) - 1 < α) (a ℓ zBar : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ContractingWith (coordSliceContractionFactor m α)
      (coordSliceContractionL1 m α a ℓ zBar i) := by
  have hα_pos : 0 < α := pos_of_sub_one_lt hα
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨by rw [← NNReal.coe_lt_one, coe_coordSliceContractionFactor hα]
             exact (div_lt_one hα_pos).mpr hα,
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  have hi0 : dist ((coordSliceContractionL1 m α a ℓ zBar i y₁).ofLp i)
      ((coordSliceContractionL1 m α a ℓ zBar i y₂).ofLp i) = 0 := by
    simp [coordSliceContractionL1_ofLp]
  rw [PiLp.dist_eq_of_L1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi0, zero_add]
  have hterm : ∀ k ∈ Finset.univ.erase i,
      dist ((coordSliceContractionL1 m α a ℓ zBar i y₁).ofLp k)
        ((coordSliceContractionL1 m α a ℓ zBar i y₂).ofLp k) ≤ dist y₁ y₂ / α := fun k hk ↦ by
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [Real.dist_eq, coordSliceContractionL1_ofLp, coordSliceContractionL1_ofLp,
      ite_eq_right hki, ite_eq_right hki]
    refine (abs_max_sub_max_le_right _ _ _).trans ?_
    have hsub : (a.ofLp k + (∑ j ∈ Finset.univ.erase k, (y₁.ofLp j - a.ofLp j)) / α) -
        (a.ofLp k + (∑ j ∈ Finset.univ.erase k, (y₂.ofLp j - a.ofLp j)) / α) =
        (∑ j ∈ Finset.univ.erase k, (y₁.ofLp j - y₂.ofLp j)) / α := by
      have hsum : ∑ j ∈ Finset.univ.erase k, (y₁.ofLp j - a.ofLp j) -
          ∑ j ∈ Finset.univ.erase k, (y₂.ofLp j - a.ofLp j) =
          ∑ j ∈ Finset.univ.erase k, (y₁.ofLp j - y₂.ofLp j) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← hsum]; ring
    rw [hsub, abs_div, abs_of_pos hα_pos]; refine div_le_div_of_nonneg_right ?_ hα_pos.le
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg _).trans_eq
        (by simp_rw [PiLp.dist_eq_of_L1, Real.dist_eq])
  exact (Finset.sum_le_sum hterm).trans_eq <| by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm_pos, Nat.cast_one,
      coe_coordSliceContractionFactor hα]; ring

/-- Unique Banach fixed point `ℓ^i ∈ EuclideanSpace ℝ (Fin m)` of `coordSliceContraction`. -/
noncomputable def coordSliceFixedPoint (m : ℕ) [NeZero m] (α : ℝ) (hα : (m : ℝ) - 1 < α)
    (a ℓ zBar : EuclideanSpace ℝ (Fin m)) (i : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (ContractingWith.fixedPoint (coordSliceContractionL1 m α a ℓ zBar i)
    (contractingWith_coordSliceContractionL1 hα a ℓ zBar i)).ofLp
private lemma iterate_coordSliceContraction_eq (m : ℕ) (α : ℝ)
    (a ℓ zBar : EuclideanSpace ℝ (Fin m)) (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) :
    (coordSliceContraction m α a ℓ zBar i)^[r] y = WithLp.toLp 2
      ((coordSliceContractionL1 m α a ℓ zBar i)^[r] (WithLp.toLp 1 y.ofLp)).ofLp := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
/-- `coordSliceFixedPoint` is a fixed point of `coordSliceContraction`. -/
theorem isFixedPt_coordSliceFixedPoint {m : ℕ} [NeZero m] {α : ℝ} (hα : (m : ℝ) - 1 < α)
    (a ℓ zBar : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    Function.IsFixedPt (coordSliceContraction m α a ℓ zBar i)
      (coordSliceFixedPoint m α hα a ℓ zBar i) :=
  congrArg (fun v : PiLp 1 fun _ : Fin m ↦ ℝ ↦ WithLp.toLp 2 v.ofLp)
    (contractingWith_coordSliceContractionL1 hα a ℓ zBar i).fixedPoint_isFixedPt
/-- Uniqueness of the fixed point `coordSliceFixedPoint` of `coordSliceContraction`. -/
theorem eq_coordSliceFixedPoint_of_isFixedPt {m : ℕ} [NeZero m] {α : ℝ} (hα : (m : ℝ) - 1 < α)
    {a ℓ zBar y : EuclideanSpace ℝ (Fin m)} {i : Fin m}
    (hy : Function.IsFixedPt (coordSliceContraction m α a ℓ zBar i) y) :
    y = coordSliceFixedPoint m α hα a ℓ zBar i :=
  congrArg (fun v : PiLp 1 fun _ : Fin m ↦ ℝ ↦ WithLp.toLp 2 v.ofLp) <|
    (contractingWith_coordSliceContractionL1 hα a ℓ zBar i).fixedPoint_unique
      (congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 1 v.ofLp) hy)
/-- Iterates of `coordSliceContraction` converge to `coordSliceFixedPoint`. -/
theorem tendsto_iterate_coordSliceContraction {m : ℕ} [NeZero m] {α : ℝ} (hα : (m : ℝ) - 1 < α)
    (a ℓ zBar : EuclideanSpace ℝ (Fin m)) (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun r ↦ (coordSliceContraction m α a ℓ zBar i)^[r] y) atTop
      (𝓝 (coordSliceFixedPoint m α hα a ℓ zBar i)) := by
  let e : (PiLp 1 fun _ : Fin m ↦ ℝ) ≃ₜ EuclideanSpace ℝ (Fin m) :=
    (PiLp.homeomorph 1 fun _ : Fin m ↦ ℝ).trans (PiLp.homeomorph 2 fun _ : Fin m ↦ ℝ).symm
  exact ((e.continuous.tendsto _).comp <|
    (contractingWith_coordSliceContractionL1 hα a ℓ zBar i).tendsto_iterate_fixedPoint
      (WithLp.toLp 1 y.ofLp)).congr'
    (Eventually.of_forall fun r ↦ (iterate_coordSliceContraction_eq m α a ℓ zBar i y r).symm)
/-- For `α > m - 1`, `zBar ∈ [a, b]_{C^α}`, and `ℓ ≤ zBar`, `coordSliceFixedPoint` is a strongly
efficient solution of `(P_i(ℓ, zBar))`. -/
theorem isStronglyEfficient_coordSliceFixedPoint {m : ℕ} [NeZero m] {α : ℝ}
    (hα : (m : ℝ) - 1 < α) {a b ℓ zBar : EuclideanSpace ℝ (Fin m)}
    (hzBar : zBar ∈ coneIcc (polyhedralConeSet m α) a b) (hℓz : ℓ ≤ zBar) (i : Fin m) :
    Multiobjective.IsStronglyEfficient (coordSliceFeasible m α a b ℓ zBar i) WithLp.ofLp
      (coordSliceFixedPoint m α hα a ℓ zBar i) := by
  have hα_pos : 0 < α := pos_of_sub_one_lt hα
  have hzBar_feas : zBar ∈ coordSliceFeasible m α a b ℓ zBar i := by
    rw [mem_coneIcc_iff, mem_polyhedralConeSet_iff] at hzBar
    exact mem_coordSliceFeasible_iff.mpr ⟨rfl, hzBar.1, hℓz, hzBar.2⟩
  have hiter : ∀ y ∈ coordSliceFeasible m α a b ℓ zBar i, ∀ r : ℕ,
      (coordSliceContraction m α a ℓ zBar i)^[r] y ∈ coordSliceFeasible m α a b ℓ zBar i ∧
        (coordSliceContraction m α a ℓ zBar i)^[r] y ≤ y := fun y hy r ↦ by
    induction r with
    | zero => exact ⟨hy, le_rfl⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨coordSliceContraction_mem_coordSliceFeasible hα_pos ih.1,
        (coordSliceContraction_le_self hα_pos ih.1).trans ih.2⟩
  exact ⟨(isClosed_coordSliceFeasible m α a b ℓ zBar i).mem_of_tendsto
      (tendsto_iterate_coordSliceContraction hα a ℓ zBar i zBar)
      (Eventually.of_forall fun r ↦ (hiter zBar hzBar_feas r).1),
    fun y hy j ↦ le_of_tendsto' (((PiLp.continuous_apply 2 _ j).tendsto _).comp
      (tendsto_iterate_coordSliceContraction hα a ℓ zBar i y)) fun r ↦ (hiter y hy r).2 j⟩
/-- Membership of `coordSliceFixedPoint` in `euclidStrongArgmin (coordSliceFeasible ...) id`. -/
theorem coordSliceFixedPoint_mem_euclidStrongArgmin {m : ℕ} [NeZero m] {α : ℝ}
    (hα : (m : ℝ) - 1 < α) {a b ℓ zBar : EuclideanSpace ℝ (Fin m)}
    (hzBar : zBar ∈ coneIcc (polyhedralConeSet m α) a b) (hℓz : ℓ ≤ zBar) (i : Fin m) :
    coordSliceFixedPoint m α hα a ℓ zBar i ∈
      euclidStrongArgmin (coordSliceFeasible m α a b ℓ zBar i) id :=
  mem_euclidStrongArgmin_iff.mpr (isStronglyEfficient_coordSliceFixedPoint hα hzBar hℓz i)
/-- Existence of a strongly efficient solution of `(P_i(ℓ, zBar))` when `α > m - 1`,
`zBar ∈ [a, b]_{C^α}`, and `ℓ < zBar`. -/
theorem exists_isStronglyEfficient_coordSliceFeasible {m : ℕ} [NeZero m] {α : ℝ}
    (hα : (m : ℝ) - 1 < α) {a b ℓ zBar : EuclideanSpace ℝ (Fin m)}
    (hzBar : zBar ∈ coneIcc (polyhedralConeSet m α) a b) (hℓz : CompStrictLt ℓ zBar) (i : Fin m) :
    ∃ yStar : EuclideanSpace ℝ (Fin m),
      Multiobjective.IsStronglyEfficient (coordSliceFeasible m α a b ℓ zBar i) WithLp.ofLp yStar :=
  ⟨coordSliceFixedPoint m α hα a ℓ zBar i,
    isStronglyEfficient_coordSliceFixedPoint hα hzBar hℓz.le i⟩

/-! ### Local cut sets `A(S)` and the `m^s` bound on Pareto minimal sets -/

/-- Local cut set `A(S)` in `[a, b]_{C^α}`: equals `{a}` when `S = ∅` and
`(⋂_{z ∈ S} ({z} - int ℝ^m_+)ᶜ) ∩ [a, b]_{C^α}` when `S` is nonempty. -/
def localCutSet (m : ℕ) (α : ℝ) (a b : EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | (S = ∅ ∧ y = a) ∨ (S.Nonempty ∧ y ∈ (⋂ z ∈ S,
    ({z} - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ) ∩
      coneIcc (polyhedralConeSet m α) a b)}
/-- Definitional expansion of `localCutSet`. -/
theorem localCutSet_def (m : ℕ) (α : ℝ) (a b : EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m))) : localCutSet m α a b S =
      {y | (S = ∅ ∧ y = a) ∨ (S.Nonempty ∧ y ∈ (⋂ z ∈ S,
        ({z} - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ) ∩
          coneIcc (polyhedralConeSet m α) a b)} := by rfl
/-- For `S = ∅`, `localCutSet m α a b ∅ = {a}`. -/
@[simp]
theorem localCutSet_empty (m : ℕ) (α : ℝ) (a b : EuclideanSpace ℝ (Fin m)) :
    localCutSet m α a b ∅ = {a} := by ext y; simp [localCutSet]
/-- For nonempty `S`, `localCutSet` equals `(⋂_{z ∈ S} ({z} - int ℝ^m_+)ᶜ) ∩ [a, b]_{C^α}`. -/
theorem localCutSet_of_nonempty {m : ℕ} {α : ℝ} {a b : EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S.Nonempty) :
    localCutSet m α a b S = (⋂ z ∈ S,
        ({z} - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ) ∩
      coneIcc (polyhedralConeSet m α) a b := by ext y; simp [localCutSet, hS, hS.ne_empty]
/-- For finite `S`, `localCutSet` agrees with branching on `S.ncard = 0`. -/
theorem localCutSet_eq_ite_ncard {m : ℕ} (α : ℝ) (a b : EuclideanSpace ℝ (Fin m))
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S.Finite) :
    localCutSet m α a b S = if S.ncard = 0 then {a} else (⋂ z ∈ S,
        ({z} - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ) ∩
      coneIcc (polyhedralConeSet m α) a b := by
  by_cases h : S = ∅
  · subst h; simp
  · rw [localCutSet_of_nonempty (Set.nonempty_iff_ne_empty.mpr h),
      ite_eq_right fun h0 ↦ h ((Set.ncard_eq_zero hS).mp h0)]
private lemma mem_compl_singleton_sub_interior_iff {m : ℕ} {y z : EuclideanSpace ℝ (Fin m)} :
    y ∈ ({z} - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ ↔
      ¬ CompStrictLt y z := by
  rw [Set.mem_compl_iff, compStrictLt_iff_sub_mem_interior_nonnegOrthant,
    Set.singleton_sub, Set.mem_image]
  refine not_congr ⟨fun ⟨v, hv, heq⟩ ↦ ?_, fun h ↦ ⟨z - y, h, sub_sub_cancel z y⟩⟩
  rwa [show z - y = v by rw [← heq, sub_sub_cancel]]
/-- Pointwise dominance characterization of `localCutSet` when `S` is nonempty. -/
theorem mem_localCutSet_of_nonempty_iff {m : ℕ} {α : ℝ} {a b : EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S.Nonempty) {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ localCutSet m α a b S ↔
      (∀ z ∈ S, ¬ CompStrictLt y z) ∧ y ∈ coneIcc (polyhedralConeSet m α) a b := by
  rw [localCutSet_of_nonempty hS, Set.mem_inter_iff]
  exact and_congr_left' (by simp only [Set.mem_iInter, mem_compl_singleton_sub_interior_iff])
/-- For `α > m - 1`, `localCutSet m α a b S` is compact in `EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_localCutSet {m : ℕ} {α : ℝ} (hα : (m : ℝ) - 1 < α)
    (a b : EuclideanSpace ℝ (Fin m)) (S : Set (EuclideanSpace ℝ (Fin m))) :
    IsCompact (localCutSet m α a b S) := by
  by_cases hS : S = ∅
  · subst hS; rw [localCutSet_empty]; exact isCompact_singleton
  · rw [localCutSet_of_nonempty (Set.nonempty_iff_ne_empty.mpr hS)]
    have hC : IsClosed (polyhedralConeSet m α) :=
      coe_polyhedralCone m α ▸ (polyhedralCone m α).isClosed
    refine (isCompact_coneIcc hC (polyhedralCone_subset_nonnegOrthant hα) a b).inter_left
      (isClosed_biInter fun z _ ↦ IsOpen.isClosed_compl ?_)
    rw [show ({z} - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m)))) =
      (Homeomorph.subLeft z) '' interior (ProperCone.nonnegOrthant (Fin m) :
        Set (EuclideanSpace ℝ (Fin m))) by ext w; simp [Set.singleton_sub]]
    exact (Homeomorph.subLeft z).isOpenMap _ isOpen_interior

private lemma ncard_union_le_of_finite {X : Type*} {A B : Set X} (hA : A.Finite) (hB : B.Finite) :
    (A ∪ B).ncard ≤ A.ncard + B.ncard := by
  have hle : (A ∪ B).encard ≤ A.encard + B.encard :=
    Set.encard_union_add_encard_inter A B ▸ le_self_add
  rw [← (hA.union hB).cast_ncard_eq, ← hA.cast_ncard_eq, ← hB.cast_ncard_eq] at hle
  exact_mod_cast hle
private lemma ncard_sdiff_add_ncard_eq {X : Type*} {D M : Set X} (hsub : D ⊆ M) (hM : M.Finite) :
    (M \ D).ncard + D.ncard = M.ncard := by
  have henc := Set.encard_sdiff_add_encard_of_subset hsub
  rw [← hM.sdiff.cast_ncard_eq, ← (hM.subset hsub).cast_ncard_eq, ← hM.cast_ncard_eq] at henc
  exact_mod_cast henc

/-- For `α > m - 1` (`m ≥ 1`) and any finite subset `S ⊆ int [a, b]_{C^α}` with `|S| = s`, the
Pareto minimal set `Min(A(S), ℝ^m_+)` is finite and has cardinality at most `m^s`. -/
theorem finite_and_ncard_euclidParetoMinimalSet_localCutSet_le {m : ℕ} [NeZero m]
    (s : ℕ) {α : ℝ} (hα : (m : ℝ) - 1 < α) (a b : EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m))) (hS_fin : S.Finite)
    (hS_sub : S ⊆ interior (coneIcc (polyhedralConeSet m α) a b)) (hS_card : S.ncard = s) :
    (SetOptimization.euclidParetoMinimalSet (localCutSet m α a b S)).Finite ∧
      (SetOptimization.euclidParetoMinimalSet (localCutSet m α a b S)).ncard ≤ m ^ s := by
  induction s generalizing S with
  | zero =>
    have hS_emp : S = ∅ := (Set.ncard_eq_zero hS_fin).mp hS_card; subst hS_emp
    have hmin : SetOptimization.euclidParetoMinimalSet (localCutSet m α a b ∅) = {a} := by
      rw [localCutSet_empty]; ext y
      simp only [SetOptimization.mem_euclidParetoMinimalSet_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun z hz _ ↦ hz.trans h.symm⟩⟩
    rw [hmin]; exact ⟨Set.finite_singleton a, by simp⟩
  | succ s ih =>
    have hS_ne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨zBar, hzBarS⟩ := Set.nonempty_of_ncard_ne_zero (s := S) (by omega)
    let S' : Set (EuclideanSpace ℝ (Fin m)) := S \ {zBar}
    have hS'_fin : S'.Finite := hS_fin.subset Set.sdiff_subset
    have hS'_card : S'.ncard = s := by
      have hadd : S'.ncard + 1 = S.ncard := Set.ncard_sdiff_singleton_add_one hzBarS hS_fin; omega
    obtain ⟨hM'_fin, hM'_card⟩ := ih S' hS'_fin (Set.sdiff_subset.trans hS_sub) hS'_card
    let B : Set (EuclideanSpace ℝ (Fin m)) := coneIcc (polyhedralConeSet m α) a b
    have hzBar_oo : zBar ∈ coneIoo (polyhedralConeSet m α) a b := by
      simpa [interior_coneIcc] using hS_sub hzBarS
    have hzBarB : zBar ∈ B := coneIoo_subset_coneIcc _ _ _ hzBar_oo
    obtain ⟨hazBar, hzBarb⟩ :=
      coneIoo_subset_compStrictLt (polyhedralConeSet_subset_posOrthant_union_zero hα) a b hzBar_oo
    have haB : a ∈ B :=
      mem_coneIcc_iff.mpr ⟨by simp [mem_polyhedralConeSet_iff], (hazBar.trans hzBarb).le⟩
    let M' : Set (EuclideanSpace ℝ (Fin m)) :=
      SetOptimization.euclidParetoMinimalSet (localCutSet m α a b S')
    let D : Set (EuclideanSpace ℝ (Fin m)) := {ℓ ∈ M' | CompStrictLt ℓ zBar}
    let P : Set (EuclideanSpace ℝ (Fin m)) :=
      (fun p : EuclideanSpace ℝ (Fin m) × Fin m ↦
        coordSliceFixedPoint m α hα a p.1 zBar p.2) '' (D ×ˢ Set.univ)
    have hP_sub : P ⊆ localCutSet m α a b S := by
      rintro w ⟨⟨ℓ, i⟩, ⟨⟨hℓM', hℓz⟩, _⟩, rfl⟩
      obtain ⟨hwi, hwC, hℓw, hwb⟩ := mem_coordSliceFeasible_iff.mp
        (isStronglyEfficient_coordSliceFixedPoint hα hzBarB hℓz.le i).1
      refine (mem_localCutSet_of_nonempty_iff hS_ne).mpr
        ⟨fun z hzS hwz ↦ ?_, mem_coneIcc_iff.mpr ⟨mem_polyhedralConeSet_iff.mpr hwC, hwb⟩⟩
      have hzS' : z ∈ S' := ⟨hzS, fun heq ↦ by
        subst heq; exact lt_irrefl _ (hwi ▸ compStrictLt_iff.mp hwz i)⟩
      exact ((mem_localCutSet_of_nonempty_iff ⟨z, hzS'⟩).mp hℓM'.1).1 z hzS'
        (CompStrictLt.le_trans hℓw hwz)
    have hMD_sub : M' \ D ⊆ localCutSet m α a b S := fun ℓ ⟨hℓM', hℓD⟩ ↦ by
      have hnot_lt : ¬ CompStrictLt ℓ zBar := fun hlt ↦ hℓD ⟨hℓM', hlt⟩
      by_cases hS'_emp : S' = ∅
      · have hmem := hℓM'.1; rw [hS'_emp, localCutSet_empty, Set.mem_singleton_iff] at hmem
        exact False.elim (hnot_lt (hmem ▸ hazBar))
      · obtain ⟨hℓ_not, hℓB⟩ :=
          (mem_localCutSet_of_nonempty_iff (Set.nonempty_iff_ne_empty.mpr hS'_emp)).mp hℓM'.1
        refine (mem_localCutSet_of_nonempty_iff hS_ne).mpr ⟨fun z hzS ↦ ?_, hℓB⟩
        rcases eq_or_ne z zBar with rfl | hne; exacts [hnot_lt, hℓ_not z ⟨hzS, hne⟩]
    have hdom : ∀ y ∈ localCutSet m α a b S, ∃ q ∈ P ∪ (M' \ D), q ≤ y := fun y hy ↦ by
      obtain ⟨hy_not, hyB⟩ := (mem_localCutSet_of_nonempty_iff hS_ne).mp hy
      have hex_ℓ : ∃ ℓ ∈ M', ℓ ∈ B ∧ ℓ ≤ y := by
        by_cases hS'_emp : S' = ∅
        · refine ⟨a, ?_, haB,
            (coneIcc_subset_Icc (polyhedralCone_subset_nonnegOrthant hα) a b hyB).1⟩
          rw [SetOptimization.mem_euclidParetoMinimalSet_iff, hS'_emp, localCutSet_empty]
          exact ⟨Set.mem_singleton a, fun z hz _ ↦ hz⟩
        · have hyS' : y ∈ localCutSet m α a b S' :=
            (mem_localCutSet_of_nonempty_iff (Set.nonempty_iff_ne_empty.mpr hS'_emp)).mpr
              ⟨fun z hz ↦ hy_not z hz.1, hyB⟩
          obtain ⟨ℓ, hℓM', hℓy⟩ := SetOptimization.exists_mem_euclidParetoMinimalSet_le_of_isCompact
            (isCompact_localCutSet hα a b S') hyS'
          exact ⟨ℓ, hℓM', ((mem_localCutSet_of_nonempty_iff
            (Set.nonempty_iff_ne_empty.mpr hS'_emp)).mp hℓM'.1).2, hℓy⟩
      obtain ⟨ℓ, hℓM', hℓB, hℓy⟩ := hex_ℓ
      by_cases hℓz : CompStrictLt ℓ zBar
      · have hy_not_zBar : ¬ CompStrictLt y zBar := hy_not zBar hzBarS
        rw [compStrictLt_iff] at hy_not_zBar; push Not at hy_not_zBar
        obtain ⟨i, hzi_le_yi⟩ := hy_not_zBar
        have hden_pos : 0 < y.ofLp i - ℓ.ofLp i := by linarith [compStrictLt_iff.mp hℓz i]
        let tBar : ℝ := (y.ofLp i - zBar.ofLp i) / (y.ofLp i - ℓ.ofLp i)
        have ht0 : 0 ≤ tBar := div_nonneg (by linarith) hden_pos.le
        have ht1 : 0 ≤ 1 - tBar := by
          linarith [(div_lt_one hden_pos).mpr (by linarith [compStrictLt_iff.mp hℓz i] :
            y.ofLp i - zBar.ofLp i < y.ofLp i - ℓ.ofLp i)]
        let yBar : EuclideanSpace ℝ (Fin m) := tBar • ℓ + (1 - tBar) • y
        have hyBar_i : yBar.ofLp i = zBar.ofLp i := by
          change tBar * ℓ.ofLp i + (1 - tBar) * y.ofLp i = zBar.ofLp i
          calc tBar * ℓ.ofLp i + (1 - tBar) * y.ofLp i
              = y.ofLp i - tBar * (y.ofLp i - ℓ.ofLp i) := by ring
            _ = zBar.ofLp i := by rw [div_mul_cancel₀ _ hden_pos.ne']; ring
        have hℓ_le_yBar : ℓ ≤ yBar := fun j ↦ by
          change ℓ.ofLp j ≤ tBar * ℓ.ofLp j + (1 - tBar) * y.ofLp j
          have hj : ℓ.ofLp j ≤ y.ofLp j := hℓy j; nlinarith
        have hyBar_le_y : yBar ≤ y := fun j ↦ by
          change tBar * ℓ.ofLp j + (1 - tBar) * y.ofLp j ≤ y.ofLp j
          have hj : ℓ.ofLp j ≤ y.ofLp j := hℓy j; nlinarith
        have hyBar_cone : yBar - a ∈ polyhedralConeSet m α := by
          obtain ⟨hℓa, _⟩ := mem_coneIcc_iff.mp hℓB; obtain ⟨hya, _⟩ := mem_coneIcc_iff.mp hyB
          rw [← coe_polyhedralCone] at hℓa hya ⊢
          rw [show yBar - a = tBar • (ℓ - a) + (1 - tBar) • (y - a) by dsimp [yBar]; module]
          exact (polyhedralCone m α).convex hℓa hya ht0 ht1 (by ring)
        have hyBar_feas : yBar ∈ coordSliceFeasible m α a b ℓ zBar i :=
          mem_coordSliceFeasible_iff.mpr ⟨hyBar_i, mem_polyhedralConeSet_iff.mp hyBar_cone,
            hℓ_le_yBar, hyBar_le_y.trans (mem_coneIcc_iff.mp hyB).2⟩
        exact ⟨coordSliceFixedPoint m α hα a ℓ zBar i,
          Or.inl ⟨(ℓ, i), ⟨⟨hℓM', hℓz⟩, trivial⟩, rfl⟩,
          ((isStronglyEfficient_coordSliceFixedPoint hα hzBarB hℓz.le i).2
            yBar hyBar_feas).trans hyBar_le_y⟩
      · exact ⟨ℓ, Or.inr ⟨hℓM', fun hD ↦ hℓz hD.2⟩, hℓy⟩
    have hmin_sub : SetOptimization.euclidParetoMinimalSet (localCutSet m α a b S) ⊆
        P ∪ (M' \ D) := fun y hy ↦ by
      obtain ⟨q, hq_mem, hqy⟩ := hdom y hy.1
      exact (hy.2 q ((Set.union_subset hP_sub hMD_sub) hq_mem) hqy) ▸ hq_mem
    have hD_sub_M' : D ⊆ M' := fun _ h ↦ h.1
    have hD_fin : D.Finite := hM'_fin.subset hD_sub_M'
    have hMD_fin : (M' \ D).Finite := hM'_fin.subset Set.sdiff_subset
    have hP_fin : P.Finite := (hD_fin.prod Set.finite_univ).image _
    have hU_fin : (P ∪ (M' \ D)).Finite := hP_fin.union hMD_fin
    refine ⟨hU_fin.subset hmin_sub, ?_⟩
    have hP_card : P.ncard ≤ m * D.ncard :=
      (Set.ncard_image_le (hD_fin.prod Set.finite_univ)).trans_eq
        (by rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
          Nat.mul_comm])
    have hD_card : D.ncard ≤ m ^ s := (Set.ncard_le_ncard hD_sub_M' hM'_fin).trans hM'_card
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hsplit : (M' \ D).ncard + D.ncard = M'.ncard := ncard_sdiff_add_ncard_eq hD_sub_M' hM'_fin
    calc (SetOptimization.euclidParetoMinimalSet (localCutSet m α a b S)).ncard
        ≤ P.ncard + (M' \ D).ncard :=
          (Set.ncard_le_ncard hmin_sub hU_fin).trans (ncard_union_le_of_finite hP_fin hMD_fin)
      _ ≤ m * D.ncard + (M' \ D).ncard := Nat.add_le_add_right hP_card _
      _ = (m - 1) * D.ncard + M'.ncard := by
          have hm_eq : m * D.ncard = (m - 1) * D.ncard + D.ncard := by
            calc m * D.ncard = (m - 1 + 1) * D.ncard := by rw [Nat.sub_add_cancel hm_pos]
              _ = (m - 1) * D.ncard + D.ncard := by rw [Nat.add_mul, Nat.one_mul]
          omega
      _ ≤ (m - 1) * m ^ s + m ^ s :=
          Nat.add_le_add (Nat.mul_le_mul_left (m - 1) hD_card) hM'_card
      _ = m ^ (s + 1) := by
          calc (m - 1) * m ^ s + m ^ s = (m - 1 + 1) * m ^ s := by rw [Nat.add_mul, Nat.one_mul]
            _ = m ^ (s + 1) := by rw [Nat.sub_add_cancel hm_pos, pow_succ']
/-- Direct `Set.ncard` projection of `finite_and_ncard_euclidParetoMinimalSet_localCutSet_le`. -/
theorem ncard_euclidParetoMinimalSet_localCutSet_le {m : ℕ} [NeZero m]
    (s : ℕ) {α : ℝ} (hα : (m : ℝ) - 1 < α) (a b : EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m))) (hS_fin : S.Finite)
    (hS_sub : S ⊆ interior (coneIcc (polyhedralConeSet m α) a b)) (hS_card : S.ncard = s) :
    (SetOptimization.euclidParetoMinimalSet (localCutSet m α a b S)).ncard ≤ m ^ s :=
  (finite_and_ncard_euclidParetoMinimalSet_localCutSet_le s hα a b S hS_fin hS_sub hS_card).2

end Papers.arxiv_2212_14018
