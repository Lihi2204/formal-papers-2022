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

public import Papers.arxiv_2212_14018.EpigraphicalApproximation
public import Papers.arxiv_2212_14018.PolyhedralCone

/-!
# Exactness of the Epigraphical Reformulation `(wFDVP)`

Intersection-closure identities for local cut sets, finite-dimensional exactness `(wFDVP)` of the
epigraphical reformulation `(MP_p)` under finite feasible sets `Ω`, finite uncertainty sets `U` with
polyhedral cones `C^α`, and rectangular objective-wise product uncertainty `U = U₁ × ⋯ × U_m` with
`C^α`, together with joint intended-domain non-vacuity and singleton-`Ω` boundary witnesses for
Eichfelder and Quintana (`arXiv:2212.14018v1`).

## Main declarations

- **Intersection-closure identities and `localCutSet` bridge**:
  `Papers.arxiv_2212_14018.biInter_compl_singleton_sub_interior_eq`,
  `Papers.arxiv_2212_14018.closure_compl_sub_interior_nonnegOrthant_eq`,
  `Papers.arxiv_2212_14018.biInter_compl_inter_eq`,
  `Papers.arxiv_2212_14018.epiSetMap_polyhedralCone_eq_localCutSet`,
  `Papers.arxiv_2212_14018.mpEpsWargminProj_zero_right_eq_empty`,
  `Papers.arxiv_2212_14018.mpWargminProj_zero_right_eq_empty`.
- **Block coordinate decomposition and product uncertainty structure**:
  `Papers.arxiv_2212_14018.orderedBlockIndexEquiv`,
  `Papers.arxiv_2212_14018.blockIndexEquiv`,
  `Papers.arxiv_2212_14018.blockSlice`, `Papers.arxiv_2212_14018.blockConcat`,
  `Papers.arxiv_2212_14018.blockSlice_blockConcat`,
  `Papers.arxiv_2212_14018.blockConcat_blockSlice`,
  `Papers.arxiv_2212_14018.blockProductSet_eq_image_pi`,
  `Papers.arxiv_2212_14018.IsProductObjectiveStructure`,
  `Papers.arxiv_2212_14018.objectiveWiseWorstCase`,
  `Papers.arxiv_2212_14018.objectiveWiseWorstCase_mem_uncertaintyImage`,
  `Papers.arxiv_2212_14018.uncertaintyImage_sub_nonnegOrthant_eq_singleton_sub`.
- **Exactness of `(MP_p)` (`(wFDVP)`)**:
  `Papers.arxiv_2212_14018.mpWargminProj_max_one_ncard_sub_one_eq_robustWargmin`,
  `Papers.arxiv_2212_14018.mpWargminProj_ncard_sub_one_eq_robustWargmin`,
  `Papers.arxiv_2212_14018.satisfiesWFDVP_of_finite_omega`,
  `Papers.arxiv_2212_14018.mpWargminProj_pow_ncard_eq_robustWargmin`,
  `Papers.arxiv_2212_14018.satisfiesWFDVP_of_finite_uncertainty`,
  `Papers.arxiv_2212_14018.mpWargminProj_dim_eq_robustWargmin`,
  `Papers.arxiv_2212_14018.satisfiesWFDVP_of_product_uncertainty`,
  `Papers.arxiv_2212_14018.satisfiesWFDVP_of_exactness_conditions`.
- **Intended-domain joint non-vacuity and singleton-`Ω` boundary witnesses**:
  `Papers.arxiv_2212_14018.biObjectiveSquare_joint_nonvacuity`,
  `Papers.arxiv_2212_14018.singleton_omega_wfdvp_counterexample_at_zero`.

## Source correspondence

Read against `epi-reformulation_RMOP.tex` (`arXiv:2212.14018v1`):
- Remark 4.16 (, lines 1152–1158):
  `biInter_compl_singleton_sub_interior_eq`, `closure_compl_sub_interior_nonnegOrthant_eq`,
  `biInter_compl_inter_eq`, `epiSetMap_polyhedralCone_eq_localCutSet`.
- Theorem 4.17 (lines 1162–1183, including `\eqref{eq:owc}` at line 1181):
  `IsProductObjectiveStructure`, `objectiveWiseWorstCase`,
  `objectiveWiseWorstCase_mem_uncertaintyImage`,
  `uncertaintyImage_sub_nonnegOrthant_eq_singleton_sub`,
  `mpWargminProj_max_one_ncard_sub_one_eq_robustWargmin`,
  `mpWargminProj_ncard_sub_one_eq_robustWargmin`, `satisfiesWFDVP_of_finite_omega`,
  `mpWargminProj_pow_ncard_eq_robustWargmin`, `satisfiesWFDVP_of_finite_uncertainty`,
  `mpWargminProj_dim_eq_robustWargmin`, `satisfiesWFDVP_of_product_uncertainty`,
  `satisfiesWFDVP_of_exactness_conditions`.

## Formalization Notes

In Theorem 4.17(i) (line 1169), as in Theorem 2.4(iii) (line 414), the quantitative choice
`p = |Ω| - 1` evaluates to `0 ∉ ℕ` when `|Ω| = 1`, where `wargmin_x(MP_0) = ∅ ≠ wargmin(UP)`
(`singleton_omega_wfdvp_counterexample_at_zero`). The qualitative conclusion `SatisfiesWFDVP` holds
for all finite `Ω` via `p = max 1 (|Ω| - 1)`
(`mpWargminProj_max_one_ncard_sub_one_eq_robustWargmin`), and `p = |Ω| - 1` holds verbatim whenever
`|Ω| ≥ 2` (`mpWargminProj_ncard_sub_one_eq_robustWargmin`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_14018

open Set
open scoped Pointwise NNReal

/-! ### Intersection-closure identities for local cut sets and `p = 0` boundary behavior -/

/-- Pointwise intersection identity `⋂_{z ∈ S} ({z} - int ℝ^m_+)ᶜ = (S - int ℝ^m_+)ᶜ`. -/
theorem biInter_compl_singleton_sub_interior_eq {m : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin m))) :
    (⋂ z ∈ S,
        ({z} - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ) =
      (S - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ := by
  ext y
  simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_sub, Set.singleton_sub, Set.mem_image]
  exact ⟨fun h ⟨z, hz, k, hk, heq⟩ ↦ h z hz ⟨k, hk, heq⟩,
    fun h z hz ⟨k, hk, heq⟩ ↦ h ⟨z, hz, k, hk, heq⟩⟩

/-- Closedness identity `cl (S - int ℝ^m_+)ᶜ = (S - int ℝ^m_+)ᶜ`. -/
theorem closure_compl_sub_interior_nonnegOrthant_eq {m : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin m))) :
    closure (S - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ =
      (S - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ := by
  rw [← closure_compl_sub_nonnegOrthant_eq S, closure_closure]

/-- Intersecting `⋂_{z ∈ S} ({z} - int ℝ^m_+)ᶜ` with any set `B` coincides with
`(S - int ℝ^m_+)ᶜ ∩ B`, `cl (S - int ℝ^m_+)ᶜ ∩ B`, and `cl (S - ℝ^m_+)ᶜ ∩ B`. -/
theorem biInter_compl_inter_eq {m : ℕ}
    (S B : Set (EuclideanSpace ℝ (Fin m))) :
    (⋂ z ∈ S,
        ({z} - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ) ∩
        B =
      (S - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ ∩ B ∧
    (S - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ ∩ B =
      closure
          (S - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ ∩
        B ∧
    (S - interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ ∩ B =
      closure (S - (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))))ᶜ ∩ B :=
  ⟨by rw [biInter_compl_singleton_sub_interior_eq],
    by rw [closure_compl_sub_interior_nonnegOrthant_eq],
    by rw [closure_compl_sub_nonnegOrthant_eq]⟩

/-- When `U` is nonempty, the epigraphical set `F(x)` with cone `C^α` coincides with the local cut
set `A(F_U(x)) = localCutSet m α lb (ub(x)) (F_U(x))`. -/
theorem epiSetMap_polyhedralCone_eq_localCutSet {X W : Type*} {m : ℕ}
    {U : Set W} (hU : U.Nonempty) (f : X → W → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : X) :
    epiSetMap U f lb (polyhedralConeSet m α) x =
      localCutSet m α lb (upperBoundMap U f x) (uncertaintyImage f U x) := by
  have hS : (uncertaintyImage f U x).Nonempty := by
    rw [uncertaintyImage_def]
    exact hU.image (f x)
  rw [epiSetMap_def, localCutSet_of_nonempty hS, biInter_compl_singleton_sub_interior_eq,
    closure_compl_sub_nonnegOrthant_eq]

/-- At `p = 0`, the `0`-fold product index type `Fin 0 × Fin m` is empty, so every feasible point
vacuously strictly dominates itself and `mpEpsWargminProj Ω U f lb C ε 0 = ∅`. -/
@[simp]
theorem mpEpsWargminProj_zero_right_eq_empty {n k m : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) (ε : ℝ) :
    mpEpsWargminProj Ω U f lb C ε 0 = ∅ := by
  ext xBar
  simp only [mem_mpEpsWargminProj_iff, mem_mpEpsWargmin_iff,
    Multiobjective.isEpsWeaklyEfficient_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  exact fun y hfeas hnd ↦ hnd (xBar, y) hfeas fun ij ↦ Fin.elim0 ij.1

/-- At `p = 0`, `mpWargminProj Ω U f lb C 0 = ∅`. -/
@[simp]
theorem mpWargminProj_zero_right_eq_empty {n k m : ℕ} [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m))
    (lb : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin m))) :
    mpWargminProj Ω U f lb C 0 = ∅ := by
  rw [mpWargminProj_def, mpEpsWargminProj_zero_right_eq_empty]

/-! ### Block coordinate decomposition and product uncertainty structure -/

private def finSuccSigmaEquiv {m : ℕ} (kBlock : Fin (m + 1) → ℕ) :
    (Σ j : Fin (m + 1), Fin (kBlock j)) ≃
      Fin (kBlock 0) ⊕ (Σ j' : Fin m, Fin (kBlock j'.succ)) where
  toFun jr :=
    Fin.cases (motive := fun j ↦ Fin (kBlock j) →
        Fin (kBlock 0) ⊕ (Σ j' : Fin m, Fin (kBlock j'.succ)))
      Sum.inl (fun j' r ↦ Sum.inr ⟨j', r⟩) jr.1 jr.2
  invFun := Sum.elim (fun r ↦ ⟨0, r⟩) (fun jr' ↦ ⟨jr'.1.succ, jr'.2⟩)
  left_inv := fun ⟨j, r⟩ ↦ by cases j using Fin.cases <;> rfl
  right_inv := fun s ↦ by rcases s with r | ⟨j', r'⟩ <;> rfl

/-- Canonical ordered block-index bijection `(Σ j : Fin m, Fin (kBlock j)) ≃ Fin (∑ j, kBlock j)`
concatenating block coordinates in order `j = 0, …, m - 1`. -/
def orderedBlockIndexEquiv :
    ∀ {m : ℕ} (kBlock : Fin m → ℕ),
      (Σ j : Fin m, Fin (kBlock j)) ≃ Fin (∑ j : Fin m, kBlock j)
  | 0, kBlock =>
    @Equiv.equivOfIsEmpty _ _ ⟨fun jr ↦ Fin.elim0 jr.1⟩
      ⟨fun i ↦ Fin.elim0 (Fin.cast (by simp) i)⟩
  | m + 1, kBlock =>
    (finSuccSigmaEquiv kBlock).trans
      (((Equiv.refl (Fin (kBlock 0))).sumCongr
        (orderedBlockIndexEquiv fun j' ↦ kBlock j'.succ)).trans
          (finSumFinEquiv.trans (finCongr (Fin.sum_univ_succ kBlock).symm)))

/-- Block-index bijection `(Σ j : Fin m, Fin (kBlock j)) ≃ Fin k` when `∑_{j=1}^m k_j = k`. -/
def blockIndexEquiv {m k : ℕ} (kBlock : Fin m → ℕ) (hk : ∑ j : Fin m, kBlock j = k) :
    (Σ j : Fin m, Fin (kBlock j)) ≃ Fin k :=
  (orderedBlockIndexEquiv kBlock).trans (finCongr hk)

/-- Extraction of the `j`-th coordinate block `u^j ∈ ℝ^{k_j}` from `u ∈ ℝ^k`. -/
noncomputable def blockSlice {m k : ℕ} (kBlock : Fin m → ℕ) (hk : ∑ j : Fin m, kBlock j = k)
    (u : EuclideanSpace ℝ (Fin k)) (j : Fin m) : EuclideanSpace ℝ (Fin (kBlock j)) :=
  WithLp.toLp 2 fun r : Fin (kBlock j) ↦ u.ofLp (blockIndexEquiv kBlock hk ⟨j, r⟩)

theorem blockSlice_def {m k : ℕ} (kBlock : Fin m → ℕ) (hk : ∑ j : Fin m, kBlock j = k)
    (u : EuclideanSpace ℝ (Fin k)) (j : Fin m) :
    blockSlice kBlock hk u j =
      WithLp.toLp 2 (fun r : Fin (kBlock j) ↦ u.ofLp (blockIndexEquiv kBlock hk ⟨j, r⟩)) := by
  rfl

@[simp, grind =]
theorem blockSlice_ofLp {m k : ℕ} (kBlock : Fin m → ℕ) (hk : ∑ j : Fin m, kBlock j = k)
    (u : EuclideanSpace ℝ (Fin k)) (j : Fin m) (r : Fin (kBlock j)) :
    (blockSlice kBlock hk u j).ofLp r = u.ofLp (blockIndexEquiv kBlock hk ⟨j, r⟩) := by rfl

/-- Concatenation `(u¹, …, u^m) ↦ u ∈ ℝ^k` of block vectors `u^j ∈ ℝ^{k_j}`. -/
noncomputable def blockConcat {m k : ℕ} (kBlock : Fin m → ℕ) (hk : ∑ j : Fin m, kBlock j = k)
    (uBlock : ∀ j : Fin m, EuclideanSpace ℝ (Fin (kBlock j))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun idx : Fin k ↦
    let jr := (blockIndexEquiv kBlock hk).symm idx
    (uBlock jr.1).ofLp jr.2

@[simp, grind =]
theorem blockConcat_ofLp {m k : ℕ} (kBlock : Fin m → ℕ) (hk : ∑ j : Fin m, kBlock j = k)
    (uBlock : ∀ j : Fin m, EuclideanSpace ℝ (Fin (kBlock j))) (idx : Fin k) :
    (blockConcat kBlock hk uBlock).ofLp idx =
      (uBlock ((blockIndexEquiv kBlock hk).symm idx).1).ofLp
        ((blockIndexEquiv kBlock hk).symm idx).2 := by rfl

/-- Slicing a concatenated block tuple recovers each block `u^j`. -/
@[simp]
theorem blockSlice_blockConcat {m k : ℕ} (kBlock : Fin m → ℕ) (hk : ∑ j : Fin m, kBlock j = k)
    (uBlock : ∀ j : Fin m, EuclideanSpace ℝ (Fin (kBlock j))) (j : Fin m) :
    blockSlice kBlock hk (blockConcat kBlock hk uBlock) j = uBlock j :=
  (WithLp.equiv 2 (Fin (kBlock j) → ℝ)).injective <| funext fun r ↦ by
    simp only [WithLp.equiv_apply, blockSlice_ofLp, blockConcat_ofLp]
    exact congrArg (fun p : Σ j' : Fin m, Fin (kBlock j') ↦ (uBlock p.1).ofLp p.2)
      ((blockIndexEquiv kBlock hk).symm_apply_apply ⟨j, r⟩)

/-- Concatenating all slices of `u ∈ ℝ^k` recovers `u`. -/
@[simp]
theorem blockConcat_blockSlice {m k : ℕ} (kBlock : Fin m → ℕ) (hk : ∑ j : Fin m, kBlock j = k)
    (u : EuclideanSpace ℝ (Fin k)) :
    blockConcat kBlock hk (blockSlice kBlock hk u) = u :=
  (WithLp.equiv 2 (Fin k → ℝ)).injective <| funext fun idx ↦ by
    simp only [WithLp.equiv_apply, blockConcat_ofLp, blockSlice_ofLp]
    exact congrArg u.ofLp ((blockIndexEquiv kBlock hk).apply_symm_apply idx)

/-- Equivalence between `{u ∈ ℝ^k | ∀ j, u^j ∈ U_j}` and the image of `∏_j U_j` under
`blockConcat`. -/
theorem blockProductSet_eq_image_pi {m k : ℕ} (kBlock : Fin m → ℕ)
    (hk : ∑ j : Fin m, kBlock j = k)
    (UBlock : ∀ j : Fin m, Set (EuclideanSpace ℝ (Fin (kBlock j)))) :
    {u : EuclideanSpace ℝ (Fin k) | ∀ j : Fin m, blockSlice kBlock hk u j ∈ UBlock j} =
      blockConcat kBlock hk '' (Set.univ.pi UBlock) := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
  refine ⟨fun hu ↦ ⟨blockSlice kBlock hk u, hu, blockConcat_blockSlice kBlock hk u⟩, ?_⟩
  rintro ⟨uB, huB, rfl⟩ j
  simpa only [blockSlice_blockConcat] using huB j

/-- Rectangular objective-wise product uncertainty structure: `U = U₁ × ⋯ × U_m` where
`U_j ⊆ ℝ^{k_j}` with `∑_{j=1}^m k_j = k` and `f(x, u) = (f_1(x, u¹), …, f_m(x, u^m))` on
`Ω × U`. -/
def IsProductObjectiveStructure {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    Prop :=
  ∃ (kBlock : Fin m → ℕ) (hk : ∑ j : Fin m, kBlock j = k)
    (UBlock : ∀ j : Fin m, Set (EuclideanSpace ℝ (Fin (kBlock j))))
    (fBlock : ∀ j : Fin m,
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (kBlock j)) → ℝ),
    U = {u | ∀ j : Fin m, blockSlice kBlock hk u j ∈ UBlock j} ∧
      ∀ x ∈ Ω, ∀ u ∈ U, ∀ j : Fin m,
        (f x u).ofLp j = fBlock j x (blockSlice kBlock hk u j)

theorem isProductObjectiveStructure_def {n k m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin k)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)) :
    IsProductObjectiveStructure Ω U f =
      ∃ (kBlock : Fin m → ℕ) (hk : ∑ j : Fin m, kBlock j = k)
        (UBlock : ∀ j : Fin m, Set (EuclideanSpace ℝ (Fin (kBlock j))))
        (fBlock : ∀ j : Fin m,
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (kBlock j)) → ℝ),
        U = {u | ∀ j : Fin m, blockSlice kBlock hk u j ∈ UBlock j} ∧
          ∀ x ∈ Ω, ∀ u ∈ U, ∀ j : Fin m,
            (f x u).ofLp j = fBlock j x (blockSlice kBlock hk u j) := by rfl

@[simp, grind =]
theorem isProductObjectiveStructure_iff {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)} :
    IsProductObjectiveStructure Ω U f ↔
      ∃ (kBlock : Fin m → ℕ) (hk : ∑ j : Fin m, kBlock j = k)
        (UBlock : ∀ j : Fin m, Set (EuclideanSpace ℝ (Fin (kBlock j))))
        (fBlock : ∀ j : Fin m,
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (kBlock j)) → ℝ),
        U = {u | ∀ j : Fin m, blockSlice kBlock hk u j ∈ UBlock j} ∧
          ∀ x ∈ Ω, ∀ u ∈ U, ∀ j : Fin m,
            (f x u).ofLp j = fBlock j x (blockSlice kBlock hk u j) := by rfl

/-- Objective-wise worst-case map `f_U(x)_j := sup_{u ∈ U} f_j(x, u)`. -/
noncomputable def objectiveWiseWorstCase {X W : Type*} {m : ℕ}
    (U : Set W) (f : X → W → EuclideanSpace ℝ (Fin m)) (x : X) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ sSup ((fun u ↦ (f x u).ofLp j) '' U)

theorem objectiveWiseWorstCase_def {X W : Type*} {m : ℕ}
    (U : Set W) (f : X → W → EuclideanSpace ℝ (Fin m)) (x : X) :
    objectiveWiseWorstCase U f x =
      WithLp.toLp 2 (fun j : Fin m ↦ sSup ((fun u ↦ (f x u).ofLp j) '' U)) := by rfl

@[simp, grind =]
theorem objectiveWiseWorstCase_ofLp {X W : Type*} {m : ℕ}
    (U : Set W) (f : X → W → EuclideanSpace ℝ (Fin m)) (x : X) (j : Fin m) :
    (objectiveWiseWorstCase U f x).ofLp j = sSup ((fun u ↦ (f x u).ofLp j) '' U) := by rfl

/-- Under `BasicSetup` and `IsProductObjectiveStructure`, the objective-wise worst-case vector
`objectiveWiseWorstCase U f x` belongs to `uncertaintyImage f U x` for every `x ∈ Ω`. -/
theorem objectiveWiseWorstCase_mem_uncertaintyImage {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : BasicSetup Ω U f) (hprod : IsProductObjectiveStructure Ω U f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    objectiveWiseWorstCase U f x ∈ uncertaintyImage f U x := by
  obtain ⟨kBlock, hk, UBlock, fBlock, hU_eq, hf_eq⟩ := hprod
  have hatt : ∀ j : Fin m,
      ∃ uMax ∈ U, (f x uMax).ofLp j = (objectiveWiseWorstCase U f x).ofLp j := by
    intro j
    have hcont : ContinuousOn (fun u ↦ (f x u).ofLp j) U :=
      (PiLp.continuous_apply 2 _ j).continuousOn.comp
        (h.continuousOn_uncertainty hx) (mapsTo_univ _ _)
    have hK : IsCompact ((fun u ↦ (f x u).ofLp j) '' U) :=
      h.uncertainty_compact.image_of_continuousOn hcont
    obtain ⟨uMax, huMax, heq⟩ := hK.sSup_mem (h.uncertainty_nonempty.image _)
    exact ⟨uMax, huMax, heq⟩
  choose uMax huMax_mem huMax_eq using hatt
  let uStar : EuclideanSpace ℝ (Fin k) :=
    blockConcat kBlock hk fun j ↦ blockSlice kBlock hk (uMax j) j
  have huStar_mem : uStar ∈ U := by
    rw [hU_eq, Set.mem_ofPred_eq]
    intro j
    rw [blockSlice_blockConcat]
    have hj := huMax_mem j
    rw [hU_eq, Set.mem_ofPred_eq] at hj
    exact hj j
  refine mem_uncertaintyImage_iff.mpr ⟨uStar, huStar_mem, ?_⟩
  refine (WithLp.equiv 2 (Fin m → ℝ)).injective (funext fun j ↦ ?_)
  simp only [WithLp.equiv_apply]
  rw [hf_eq x hx uStar huStar_mem j, blockSlice_blockConcat, ← hf_eq x hx (uMax j) (huMax_mem j) j]
  exact huMax_eq j

/-- Under `BasicSetup` and `IsProductObjectiveStructure`, the lower hypograph
`F_U(x) - ℝ^m_+` collapses to the singleton hypograph `{f_U(x)} - ℝ^m_+` for every `x ∈ Ω`. -/
theorem uncertaintyImage_sub_nonnegOrthant_eq_singleton_sub {n k m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (h : BasicSetup Ω U f) (hprod : IsProductObjectiveStructure Ω U f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    uncertaintyImage f U x -
        (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) =
      {objectiveWiseWorstCase U f x} -
        (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m))) := by
  refine Subset.antisymm ?_
    (Set.sub_subset_sub_right
      (Set.singleton_subset_iff.mpr (objectiveWiseWorstCase_mem_uncertaintyImage h hprod hx)))
  rintro _ ⟨_, hu_img, d, hd, rfl⟩
  obtain ⟨u, hu, rfl⟩ := mem_uncertaintyImage_iff.mp hu_img
  refine ⟨objectiveWiseWorstCase U f x, Set.mem_singleton _,
    (objectiveWiseWorstCase U f x - f x u) + d, ?_, by abel_nf⟩
  rw [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]
  intro j
  have hle : (f x u).ofLp j ≤ (objectiveWiseWorstCase U f x).ofLp j :=
    le_csSup (h.bddAbove_coord_image hx j) ⟨u, hu, rfl⟩
  have hdj : 0 ≤ d.ofLp j := ProperCone.mem_nonnegOrthant_iff.mp hd j
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]
  linarith

/-! ### Exactness of `(MP_p)` (`(wFDVP)`) -/

/-- Under `MainAssumption`, for any finite feasible set `Ω`, `wargmin_x(MP_p) = wargmin(UP)` holds
at `p = max 1 (|Ω| - 1)`. -/
theorem mpWargminProj_max_one_ncard_sub_one_eq_robustWargmin {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (hΩ_fin : Ω.Finite) :
    mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) (max 1 (Ω.ncard - 1)) =
      robustWargmin Ω U f := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩
  rw [mpWargminProj_eq_euclidVpWargminProj h, robustWargmin_eq_euclidWargminLower_epiSetMap h]
  exact SetOptimization.euclidVpWargminProj_max_one_ncard_sub_one_eq_euclidWargminLower
    hΩ_fin h.epiSetMap_nonempty_and_isCompact

/-- Under `MainAssumption`, if `Ω` is finite with `2 ≤ |Ω|`, then `1 ≤ |Ω| - 1` and
`wargmin_x(MP_{|Ω| - 1}) = wargmin(UP)`. -/
theorem mpWargminProj_ncard_sub_one_eq_robustWargmin {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (hΩ_fin : Ω.Finite) (hcard : 2 ≤ Ω.ncard) :
    1 ≤ Ω.ncard - 1 ∧
      mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) (Ω.ncard - 1) =
        robustWargmin Ω U f := by
  have hp : 1 ≤ Ω.ncard - 1 := Nat.le_sub_of_add_le hcard
  refine ⟨hp, ?_⟩
  simpa only [max_eq_right hp] using mpWargminProj_max_one_ncard_sub_one_eq_robustWargmin h hΩ_fin

/-- Under `MainAssumption`, if `Ω` is finite, then `(UP)` satisfies `(wFDVP)`. -/
theorem satisfiesWFDVP_of_finite_omega {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (hΩ_fin : Ω.Finite) :
    SatisfiesWFDVP Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) :=
  satisfiesWFDVP_iff.mpr
    ⟨max 1 (Ω.ncard - 1), le_max_left 1 _,
      mpWargminProj_max_one_ncard_sub_one_eq_robustWargmin h hΩ_fin⟩

/-- Under `MainAssumption` with finite uncertainty set `U` and polyhedral cone `C = C^α`
(`α > m - 1`), `1 ≤ m ^ |U|` and `wargmin_x(MP_{m^{|U|}}) = wargmin(UP)`. -/
theorem mpWargminProj_pow_ncard_eq_robustWargmin {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (hU_fin : U.Finite)
    {α : ℝ} (hα : (m : ℝ) - 1 < α) (hC : C = polyhedralCone m α) :
    1 ≤ m ^ U.ncard ∧
      mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) (m ^ U.ncard) =
        robustWargmin Ω U f := by
  subst hC
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨Nat.one_le_pow U.ncard m hm_pos, ?_⟩
  rw [mpWargminProj_eq_euclidVpWargminProj h, robustWargmin_eq_euclidWargminLower_epiSetMap h]
  apply SetOptimization.euclidVpWargminProj_eq_euclidWargminLower_of_euclidParetoMinimalSet_ncard_le
    h.epiSetMap_nonempty_and_isCompact
  intro x hx
  have hS_fin : (uncertaintyImage f U x).Finite := by
    rw [uncertaintyImage_def]; exact hU_fin.image (f x)
  have hS_card_le : (uncertaintyImage f U x).ncard ≤ U.ncard := by
    rw [uncertaintyImage_def]; exact Set.ncard_image_le hU_fin
  have hS_sub : uncertaintyImage f U x ⊆
      interior (coneIcc (polyhedralConeSet m α) lb (upperBoundMap U f x)) := by
    rw [interior_coneIcc]
    simpa only [coe_polyhedralCone] using h.uncertaintyImage_subset_coneIoo hx
  obtain ⟨hmin_fin, hmin_le⟩ := finite_and_ncard_euclidParetoMinimalSet_localCutSet_le
    (uncertaintyImage f U x).ncard hα lb (upperBoundMap U f x)
    (uncertaintyImage f U x) hS_fin hS_sub rfl
  rw [coe_polyhedralCone, epiSetMap_polyhedralCone_eq_localCutSet h.uncertainty_nonempty]
  exact ⟨hmin_fin, hmin_le.trans (Nat.pow_le_pow_right hm_pos hS_card_le)⟩

/-- Under `MainAssumption`, if `U` is finite and `C = C^α` (`α > m - 1`), then `(UP)` satisfies
`(wFDVP)`. -/
theorem satisfiesWFDVP_of_finite_uncertainty {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (hU_fin : U.Finite)
    {α : ℝ} (hα : (m : ℝ) - 1 < α) (hC : C = polyhedralCone m α) :
    SatisfiesWFDVP Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) := by
  obtain ⟨hp, heq⟩ := mpWargminProj_pow_ncard_eq_robustWargmin h hU_fin hα hC
  exact satisfiesWFDVP_iff.mpr ⟨m ^ U.ncard, hp, heq⟩

/-- Under `MainAssumption` with product objective-wise uncertainty `IsProductObjectiveStructure`
and polyhedral cone `C = C^α` (`α > m - 1`), `wargmin_x(MP_m) = wargmin(UP)`. -/
theorem mpWargminProj_dim_eq_robustWargmin {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (hprod : IsProductObjectiveStructure Ω U f)
    {α : ℝ} (hα : (m : ℝ) - 1 < α) (hC : C = polyhedralCone m α) :
    mpWargminProj Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) m = robustWargmin Ω U f := by
  subst hC
  rw [mpWargminProj_eq_euclidVpWargminProj h, robustWargmin_eq_euclidWargminLower_epiSetMap h]
  apply SetOptimization.euclidVpWargminProj_eq_euclidWargminLower_of_euclidParetoMinimalSet_ncard_le
    h.epiSetMap_nonempty_and_isCompact
  intro x hx
  let z₀ : EuclideanSpace ℝ (Fin m) := objectiveWiseWorstCase U f x
  have hz₀_mem : z₀ ∈ uncertaintyImage f U x :=
    objectiveWiseWorstCase_mem_uncertaintyImage h.toBasicSetup hprod hx
  have hepi_eq : epiSetMap U f lb (polyhedralCone m α : Set (EuclideanSpace ℝ (Fin m))) x =
      localCutSet m α lb (upperBoundMap U f x) {z₀} := by
    rw [coe_polyhedralCone, epiSetMap_def,
      uncertaintyImage_sub_nonnegOrthant_eq_singleton_sub h.toBasicSetup hprod hx,
      localCutSet_of_nonempty (Set.singleton_nonempty z₀),
      biInter_compl_singleton_sub_interior_eq, closure_compl_sub_nonnegOrthant_eq]
  have hz₀_sub : ({z₀} : Set (EuclideanSpace ℝ (Fin m))) ⊆
      interior (coneIcc (polyhedralConeSet m α) lb (upperBoundMap U f x)) := by
    rw [Set.singleton_subset_iff, interior_coneIcc]
    simpa only [coe_polyhedralCone] using h.uncertaintyImage_subset_coneIoo hx hz₀_mem
  obtain ⟨hmin_fin, hmin_le⟩ := finite_and_ncard_euclidParetoMinimalSet_localCutSet_le 1 hα
    lb (upperBoundMap U f x) {z₀} (Set.finite_singleton z₀) hz₀_sub (Set.ncard_singleton z₀)
  rw [hepi_eq]
  exact ⟨hmin_fin, by simpa only [pow_one] using hmin_le⟩

/-- Under `MainAssumption`, product objective-wise uncertainty `IsProductObjectiveStructure`, and
`C = C^α` (`α > m - 1`), `(UP)` satisfies `(wFDVP)` with `p = m`. -/
theorem satisfiesWFDVP_of_product_uncertainty {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C) (hprod : IsProductObjectiveStructure Ω U f)
    {α : ℝ} (hα : (m : ℝ) - 1 < α) (hC : C = polyhedralCone m α) :
    SatisfiesWFDVP Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) :=
  satisfiesWFDVP_iff.mpr
    ⟨m, Nat.pos_of_ne_zero (NeZero.ne m), mpWargminProj_dim_eq_robustWargmin h hprod hα hC⟩

/-- Under `MainAssumption`, if (i) `Ω` is finite, or (ii) `U` is finite and `C = C^α`
(`α > m - 1`), or (iii) `(Ω, U, f)` satisfies `IsProductObjectiveStructure` and `C = C^α`
(`α > m - 1`), then `(UP)` satisfies `(wFDVP)`. -/
theorem satisfiesWFDVP_of_exactness_conditions {n k m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    {lb : EuclideanSpace ℝ (Fin m)} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin m))}
    (h : MainAssumption Ω U f lb C)
    (hcond : Ω.Finite ∨
      (U.Finite ∧ ∃ α : ℝ, (m : ℝ) - 1 < α ∧ C = polyhedralCone m α) ∨
      (IsProductObjectiveStructure Ω U f ∧ ∃ α : ℝ, (m : ℝ) - 1 < α ∧ C = polyhedralCone m α)) :
    SatisfiesWFDVP Ω U f lb (C : Set (EuclideanSpace ℝ (Fin m))) := by
  rcases hcond with hΩ_fin | ⟨hU_fin, α, hα, hC⟩ | ⟨hprod, α, hα, hC⟩
  · exact satisfiesWFDVP_of_finite_omega h hΩ_fin
  · exact satisfiesWFDVP_of_finite_uncertainty h hU_fin hα hC
  · exact satisfiesWFDVP_of_product_uncertainty h hprod hα hC

/-! ### Intended-domain joint non-vacuity and singleton-`Ω` counterexample witnesses -/

private lemma unitSquare_nonempty_and_isCompact :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {v | v.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ v.ofLp 1 ∈ Set.Icc (0 : ℝ) 1}
    S.Nonempty ∧ IsCompact S := by
  intro S
  have heq : S = (PiLp.homeomorph 2 fun _ : Fin 2 ↦ ℝ).symm ''
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext v
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨v.ofLp, fun j ↦ by fin_cases j <;> assumption, rfl⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    exact ⟨hw 0, hw 1⟩
  refine ⟨⟨0, by simp [S]⟩, ?_⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.homeomorph 2 fun _ : Fin 2 ↦ ℝ).symm.continuous

private lemma mem_interior_polyhedralCone_two_of_lt {α : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (h01 : v.ofLp 1 < α * v.ofLp 0)
    (h10 : v.ofLp 0 < α * v.ofLp 1) :
    v ∈ interior (polyhedralCone 2 α : Set (EuclideanSpace ℝ (Fin 2))) := by
  let Uopen : Set (EuclideanSpace ℝ (Fin 2)) :=
    {w | w.ofLp 1 < α * w.ofLp 0 ∧ w.ofLp 0 < α * w.ofLp 1}
  have hopen : IsOpen Uopen :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 1)
      (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 0)
        (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))
  have hsub : Uopen ⊆ (polyhedralCone 2 α : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro w hw
    rw [coe_polyhedralCone, mem_polyhedralConeSet_iff, Fin.forall_fin_two]
    have her0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have her1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [her0, her1, Finset.sum_singleton, Finset.sum_singleton]
    exact ⟨hw.1.le, hw.2.le⟩
  exact interior_maximal hsub hopen ⟨h01, h10⟩

/-- **Joint intended-domain non-vacuity witness** (`n = 2`, `k = 2`, `m = 2`, `C = C^4`): on the
compact unit square `Ω = [0, 1]²` and product uncertainty square `U = [0, 1]²`, the continuous
bi-objective map `f(x, u) = (x_0 + u_0 + 2, 1 - x_0 + x_1 + u_1 + 2)` jointly satisfies
`MainAssumption`, `IsCompact Ω`, and `IsProductObjectiveStructure`, has distinct Pareto-incomparable
robust solutions `(0, 0)` and `(1, 0)` while strictly excluding `(1/2, 1) ∈ Ω`, and achieves exact
epigraphical vectorization `wargmin_x(MP_2) = wargmin(UP)` at `p = 2`. -/
theorem biObjectiveSquare_joint_nonvacuity :
    ∃ (Ω U : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      MainAssumption Ω U f 0 (polyhedralCone 2 4) ∧
        IsCompact Ω ∧
        IsProductObjectiveStructure Ω U f ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ robustWargmin Ω U f ∧
        WithLp.toLp 2 ![1, 0] ∈ robustWargmin Ω U f ∧
        WithLp.toLp 2 ![1 / 2, 1] ∈ Ω \ robustWargmin Ω U f ∧
        mpWargminProj Ω U f 0 (polyhedralConeSet 2 4) 2 = robustWargmin Ω U f := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {v | v.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ v.ofLp 1 ∈ Set.Icc (0 : ℝ) 1}
  obtain ⟨hS_ne, hS_comp⟩ := unitSquare_nonempty_and_isCompact
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x u ↦ WithLp.toLp 2
      ![x.ofLp 0 + u.ofLp 0 + 2, 1 - x.ofLp 0 + x.ofLp 1 + u.ofLp 1 + 2]
  have hf_cont : Continuous (Function.uncurry f) := by
    have heq : Function.uncurry f = fun xu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (PiLp.homeomorph 2 fun _ : Fin 2 ↦ ℝ).symm
          ![xu.1.ofLp 0 + xu.2.ofLp 0 + 2,
            1 - xu.1.ofLp 0 + xu.1.ofLp 1 + xu.2.ofLp 1 + 2] := rfl
    rw [heq]
    refine (PiLp.homeomorph 2 fun _ : Fin 2 ↦ ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
    fin_cases j
    · exact (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).add
        ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).add continuous_const
    · exact ((((continuous_const.sub ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)).add
        ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)).add
        ((PiLp.continuous_apply 2 _ 1).comp continuous_snd))).add continuous_const
  have hmain : MainAssumption S S f 0 (polyhedralCone 2 4) :=
    { omega_nonempty := hS_ne
      omega_closed := hS_comp.isClosed
      uncertainty_nonempty := hS_ne
      uncertainty_compact := hS_comp
      f_continuousOn := hf_cont.continuousOn
      cone_salient := polyhedralCone_isSalient (by norm_num)
      cone_solid := polyhedralCone_isSolid (by norm_num)
      cone_subset_posOrthant_union_zero := polyhedralCone_subset_posOrthant_union_zero (by norm_num)
      image_subset_lb_add_interior := by
        rintro _ ⟨⟨x, u⟩, ⟨⟨hx0, hx1⟩, ⟨hu0, hu1⟩⟩, rfl⟩
        rw [Set.singleton_add]
        refine ⟨f x u, mem_interior_polyhedralCone_two_of_lt ?_ ?_, zero_add (f x u)⟩
        · change 1 - x.ofLp 0 + x.ofLp 1 + u.ofLp 1 + 2 < 4 * (x.ofLp 0 + u.ofLp 0 + 2)
          linarith [hx0.1, hx0.2, hx1.1, hx1.2, hu0.1, hu0.2, hu1.1, hu1.2]
        · change x.ofLp 0 + u.ofLp 0 + 2 < 4 * (1 - x.ofLp 0 + x.ofLp 1 + u.ofLp 1 + 2)
          linarith [hx0.1, hx0.2, hx1.1, hx1.2, hu0.1, hu0.2, hu1.1, hu1.2] }
  have hk : ∑ _j : Fin 2, (1 : ℕ) = 2 := by decide
  have hidx0 : blockIndexEquiv (fun _ : Fin 2 ↦ 1) hk ⟨0, 0⟩ = 0 := Fin.ext rfl
  have hidx1 : blockIndexEquiv (fun _ : Fin 2 ↦ 1) hk ⟨1, 0⟩ = 1 := Fin.ext rfl
  have hprod : IsProductObjectiveStructure S S f := by
    refine ⟨fun _ ↦ 1, hk, fun _ ↦ {w | w.ofLp 0 ∈ Set.Icc (0 : ℝ) 1},
      fun j x w ↦ if j = 0 then x.ofLp 0 + w.ofLp 0 + 2
        else 1 - x.ofLp 0 + x.ofLp 1 + w.ofLp 0 + 2, ?_, ?_⟩
    · ext u
      simp only [S, Set.mem_ofPred_eq, Fin.forall_fin_two, blockSlice_ofLp, hidx0, hidx1]
    · intro x _ u _
      rw [Fin.forall_fin_two]
      exact ⟨by simp [f, blockSlice_ofLp, hidx0], by simp [f, blockSlice_ofLp, hidx1]⟩
  have hu1_mem : onesVec 2 ∈ S := ⟨by simp, by simp⟩
  have h0_rob : (0 : EuclideanSpace ℝ (Fin 2)) ∈ robustWargmin S S f := by
    rw [mem_robustWargmin_iff, isRobustWeaklyEfficient_iff]
    refine ⟨⟨by simp, by simp⟩, fun x hx hlt ↦ ?_⟩
    obtain ⟨b, hb, hdom⟩ := SetOptimization.euclidSetUpperLt_iff.mp hlt (f x (onesVec 2))
      (mem_uncertaintyImage_iff.mpr ⟨onesVec 2, hu1_mem, rfl⟩)
    obtain ⟨u', hu', rfl⟩ := mem_uncertaintyImage_iff.mp hb
    have h0 := hdom 0
    simp only [f, Matrix.cons_val_zero, onesVec_ofLp, WithLp.ofLp_zero,
      Pi.zero_apply] at h0
    linarith [hx.1.1, hu'.1.2]
  have h10_rob : WithLp.toLp 2 ![1, 0] ∈ robustWargmin S S f := by
    rw [mem_robustWargmin_iff, isRobustWeaklyEfficient_iff]
    refine ⟨⟨by simp, by simp⟩, fun x hx hlt ↦ ?_⟩
    obtain ⟨b, hb, hdom⟩ := SetOptimization.euclidSetUpperLt_iff.mp hlt (f x (onesVec 2))
      (mem_uncertaintyImage_iff.mpr ⟨onesVec 2, hu1_mem, rfl⟩)
    obtain ⟨u', hu', rfl⟩ := mem_uncertaintyImage_iff.mp hb
    have h1 := hdom 1
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, onesVec_ofLp] at h1
    linarith [hx.1.2, hx.2.1, hu'.2.2]
  have hmid_not_rob : WithLp.toLp 2 ![1 / 2, 1] ∈ S \ robustWargmin S S f := by
    refine ⟨⟨by norm_num, by norm_num⟩, fun hrob ↦ ?_⟩
    rw [mem_robustWargmin_iff, isRobustWeaklyEfficient_iff] at hrob
    refine hrob.2 (WithLp.toLp 2 ![1 / 4, 0]) ⟨by norm_num, by norm_num⟩
      (SetOptimization.euclidSetUpperLt_iff.mpr fun a ha ↦ ?_)
    obtain ⟨u, hu, rfl⟩ := mem_uncertaintyImage_iff.mp ha
    refine ⟨f (WithLp.toLp 2 ![1 / 2, 1]) (onesVec 2),
      mem_uncertaintyImage_iff.mpr ⟨onesVec 2, hu1_mem, rfl⟩, ?_⟩
    rw [Multiobjective.stronglyDominates_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [f, Matrix.cons_val_zero, onesVec_ofLp]
      linarith [hu.1.2]
    · simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, onesVec_ofLp]
      linarith [hu.2.2]
  have hexact := mpWargminProj_dim_eq_robustWargmin hmain hprod (α := 4) (by norm_num) rfl
  rw [coe_polyhedralCone] at hexact
  exact ⟨S, S, f, hmain, hS_comp, hprod, h0_rob, h10_rob, hmid_not_rob, hexact⟩

/-- **Singleton-`Ω` (`|Ω| = 1`) boundary counterexample for `p = |Ω| - 1`** (`n = 1`, `k = 1`,
`m = 2`, `C = C^2`): on `Ω = {0}` and `U = {0}` with `f(x, u) = (1, 1)` and `lb = 0`,
`MainAssumption` holds and `|Ω| = 1 < +∞`, yet `|Ω| - 1 = 0` yields
`wargmin_x(MP_0) = ∅ ≠ {0} = wargmin(UP)`, whereas `p = max 1 (|Ω| - 1) = 1` satisfies
`wargmin_x(MP_1) = {0} = wargmin(UP)`. -/
theorem singleton_omega_wfdvp_counterexample_at_zero :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ onesVec 2
    MainAssumption Ω U f 0 (polyhedralCone 2 2) ∧
      Ω.Finite ∧
      Ω.ncard = 1 ∧
      robustWargmin Ω U f = {0} ∧
      mpWargminProj Ω U f 0 (polyhedralConeSet 2 2) (Ω.ncard - 1) = ∅ ∧
      mpWargminProj Ω U f 0 (polyhedralConeSet 2 2) (Ω.ncard - 1) ≠ robustWargmin Ω U f ∧
      mpWargminProj Ω U f 0 (polyhedralConeSet 2 2) (max 1 (Ω.ncard - 1)) =
        robustWargmin Ω U f := by
  intro Ω U f
  have hmain : MainAssumption Ω U f 0 (polyhedralCone 2 2) :=
    { omega_nonempty := Set.singleton_nonempty 0
      omega_closed := isClosed_singleton
      uncertainty_nonempty := Set.singleton_nonempty 0
      uncertainty_compact := isCompact_singleton
      f_continuousOn := continuousOn_const
      cone_salient := polyhedralCone_isSalient (by norm_num)
      cone_solid := polyhedralCone_isSolid (by norm_num)
      cone_subset_posOrthant_union_zero := polyhedralCone_subset_posOrthant_union_zero (by norm_num)
      image_subset_lb_add_interior := by
        rintro _ ⟨_, _, rfl⟩
        rw [Set.singleton_add]
        exact ⟨onesVec 2, onesVec_mem_interior_polyhedralCone (by norm_num), zero_add _⟩ }
  have hfin : Ω.Finite := Set.finite_singleton 0
  have hcard : Ω.ncard = 1 := Set.ncard_singleton 0
  have hmax : mpWargminProj Ω U f 0 (polyhedralConeSet 2 2) (max 1 (Ω.ncard - 1)) =
      robustWargmin Ω U f := by
    simpa only [coe_polyhedralCone] using mpWargminProj_max_one_ncard_sub_one_eq_robustWargmin
      hmain hfin
  have hrob : robustWargmin Ω U f = {0} := by
    refine Subset.antisymm (robustWargmin_subset Ω U f) ?_
    rw [Set.singleton_subset_iff, mem_robustWargmin_iff, isRobustWeaklyEfficient_iff]
    refine ⟨Set.mem_singleton 0, fun x hx hlt ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hx; subst hx
    obtain ⟨b, hb, hdom⟩ := SetOptimization.euclidSetUpperLt_iff.mp hlt (onesVec 2)
      (mem_uncertaintyImage_iff.mpr ⟨0, Set.mem_singleton 0, rfl⟩)
    obtain ⟨_, _, rfl⟩ := mem_uncertaintyImage_iff.mp hb
    exact lt_irrefl _ (hdom 0)
  have hzero : mpWargminProj Ω U f 0 (polyhedralConeSet 2 2) (Ω.ncard - 1) = ∅ := by
    rw [hcard]
    exact mpWargminProj_zero_right_eq_empty Ω U f 0 (polyhedralConeSet 2 2)
  refine ⟨hmain, hfin, hcard, hrob, hzero, ?_, hmax⟩
  rw [hzero, hrob]
  exact Set.empty_ne_singleton 0

end Papers.arxiv_2212_14018
