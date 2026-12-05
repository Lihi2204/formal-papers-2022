module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Carugno, Pierpaolo Vivo, Francesco
   Coghi, "Graph-combinatorial approach for large deviations of Markov chains", arXiv:2201.00582
   (v1), https://arxiv.org/abs/2201.00582, DOI: https://doi.org/10.1088/1751-8121/ac79e6.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00582.WalkEnumeration

/-!
# Graph-Combinatorial Expansion of the Finite-Time Moment Generating Function

Formalizes the active-vertex restriction of the BEST + Matrix-Tree formulas for `cycleWalkCount`
and `pathWalkCount`, automatic vanishing of the deleted Laplacian minor and `combTheta` when
`countMultigraph T` is disconnected from/to `v₀`, the exact finite-time combinatorial formula
`trajMGF_dirac_eq_combinatorial` for `Z_{N,n}(s)`, the pair empirical expectation identity for
`Z_{N,n}(s)`, and the Laplacian minor scaling law `det(L₁) = n^{N-1} det(L₁ / n)`.

## Main declarations

* `Papers.arxiv_2201_00582.activeVertices`: active vertex finset of a jump count matrix `T`.
* `Papers.arxiv_2201_00582.cycleWalkCount_mul_prod_factorial_eq_det_active`,
  `Papers.arxiv_2201_00582.pathWalkCount_mul_prod_factorial_eq_det_active`: BEST + Matrix-Tree
  counting formulas restricted to `activeVertices T`.
* `Papers.arxiv_2201_00582.det_submatrix_inLaplacianMatrix_eq_zero_of_not_reaches_from`,
  `Papers.arxiv_2201_00582.det_submatrix_inLaplacianMatrix_eq_zero_of_not_reaches_to`,
  `Papers.arxiv_2201_00582.combTheta_eq_zero_of_not_reaches_from`,
  `Papers.arxiv_2201_00582.combTheta_eq_zero_of_not_reaches_to`: vanishing of the deleted
  Laplacian minor and `combTheta` when `M_T` is disconnected.
* `Papers.arxiv_2201_00582.combTheta`,
  `Papers.arxiv_2201_00582.cycleWalkCount_eq_combTheta`,
  `Papers.arxiv_2201_00582.pathWalkCount_eq_combTheta`,
  `Papers.arxiv_2201_00582.trajMGF_dirac_eq_combinatorial`: full finite-time graph-combinatorial
  expression for `Z_{N,n}(s)`.
* `Papers.arxiv_2201_00582.trajMGF_eq_sum_pathProb_exp_pairEmpirical`: expectation form
  `Z_{N,n}(s) = ∑ X, pathProb p₀ P X * exp(n ∑_{i,j} s_{ij} L_n^{(2)}(X)_{ij})`.
* `Papers.arxiv_2201_00582.det_submatrix_inLaplacianMatrix_smul`: scaling law
  `det(L₁(T)) = n^{|V| - 1} det(L₁(T) / n)`.

## Source correspondence

* `arXiv:2201.00582v1` (`Main_Combinatorial.tex`), Section 3: `eq:SCGF`, `eq:moment_trajectories`,
  `eq:ThetaFin`, `eq:permutationperformed`, and lines 332–361.

## Formalization Notes

* In `Main_Combinatorial.tex` line 260, the `+1` offsets in the endpoint Kirchhoff deltas are
  swapped relative to line 257; our path-balance predicate uses the exact relations
  `∑_j T_{v₀, j} = 1 + ∑_j T_{j, v₀}` and `1 + ∑_j T_{F, j} = ∑_j T_{j, F}`.
* In `Main_Combinatorial.tex` lines 299, 303, and 310, the factor `(∑_j t_{j1})` is missing a
  factorial `!`, and in `eq:ThetaFin` and `eq:permutationperformed` (lines 322, 327) writing
  `∑_j t_{j1} · (∑_j t_{j1} - 1)!` over all `i ∈ {1,...,N}` yields `0 · (-1)!` when
  `∑_j t_{j1} = 0` or on unvisited states; restricting to `activeVertices T` with `(∑_j T_{j,v₀})!`
  holds uniformly.
-/

namespace Papers.arxiv_2201_00582

open Finset Matrix

public section

section ActiveVerticesAndCombinatorialMGF

variable {V : Type*}

/-- Active vertex finset of a jump count matrix `T`: vertices incident to at least one edge. -/
@[expose] def activeVertices [Fintype V] (T : Matrix V V ℕ) : Finset V :=
  Finset.univ.filter fun u : V ↦ 0 < ∑ j : V, T u j + ∑ j : V, T j u

theorem activeVertices_def [Fintype V] (T : Matrix V V ℕ) :
    activeVertices T = Finset.univ.filter fun u : V ↦ 0 < ∑ j : V, T u j + ∑ j : V, T j u := rfl

@[simp]
theorem mem_activeVertices [Fintype V] (T : Matrix V V ℕ) (u : V) :
    u ∈ activeVertices T ↔ 0 < ∑ j : V, T u j + ∑ j : V, T j u := by simp [activeVertices]

private theorem eq_zero_of_not_mem_activeVertices_left [Fintype V]
    {T : Matrix V V ℕ} {i j : V} (hi : i ∉ activeVertices T) : T i j = 0 := by
  rw [mem_activeVertices] at hi
  have hle := Finset.single_le_sum (f := fun j' ↦ T i j') (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)
  omega

private theorem eq_zero_of_not_mem_activeVertices_right [Fintype V]
    {T : Matrix V V ℕ} {i j : V} (hj : j ∉ activeVertices T) : T i j = 0 := by
  rw [mem_activeVertices] at hj
  have hle := Finset.single_le_sum (f := fun i' ↦ T i' j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)
  omega

private theorem sum_row_activeVertices [Fintype V] (T : Matrix V V ℕ) (u : V) :
    ∑ j : activeVertices T, T u j.1 = ∑ j : V, T u j := by
  classical
  rw [Finset.sum_coe_sort (activeVertices T) (fun j ↦ (T : V → V → ℕ) u j)]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
    eq_zero_of_not_mem_activeVertices_right hj

private theorem sum_col_activeVertices [Fintype V] (T : Matrix V V ℕ) (v : V) :
    ∑ i : activeVertices T, T i.1 v = ∑ i : V, T i v := by
  classical
  rw [Finset.sum_coe_sort (activeVertices T) (fun i ↦ (T : V → V → ℕ) i v)]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
    eq_zero_of_not_mem_activeVertices_left hi

private theorem sum_total_activeVertices [Fintype V] (T : Matrix V V ℕ) :
    ∑ i : activeVertices T, ∑ j : activeVertices T, T i.1 j.1 = ∑ i : V, ∑ j : V, T i j := by
  classical
  simp_rw [sum_row_activeVertices]
  rw [Finset.sum_coe_sort (activeVertices T) (fun i ↦ ∑ j : V, (T : V → V → ℕ) i j)]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
    Finset.sum_eq_zero fun j _ ↦ eq_zero_of_not_mem_activeVertices_left hi

private theorem prod_factorial_activeVertices [Fintype V] (T : Matrix V V ℕ) :
    (∏ i : activeVertices T, ∏ j : activeVertices T, (T i.1 j.1).factorial) =
      ∏ i : V, ∏ j : V, (T i j).factorial := by
  classical
  have hrow : ∀ i : V, (∏ j : activeVertices T, ((T : V → V → ℕ) i j.1).factorial) =
      ∏ j : V, ((T : V → V → ℕ) i j).factorial := fun i ↦ by
    rw [Finset.prod_coe_sort (activeVertices T) (fun j ↦ ((T : V → V → ℕ) i j).factorial)]
    exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [eq_zero_of_not_mem_activeVertices_right hj, Nat.factorial_zero]
  simp_rw [hrow]
  rw [Finset.prod_coe_sort (activeVertices T)
    (fun i ↦ ∏ j : V, ((T : V → V → ℕ) i j).factorial)]
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦
    Finset.prod_eq_one fun j _ ↦ by
      rw [eq_zero_of_not_mem_activeVertices_left hi, Nat.factorial_zero]

private theorem walk_mem_activeVertices [Fintype V] [DecidableEq V]
    {n : ℕ} {X : Fin (n + 1) → V} {v₀ : V} {T : Matrix V V ℕ}
    (hv₀ : v₀ ∈ activeVertices T) (hX0 : X 0 = v₀) (hXT : jumpCount X = T)
    (r : Fin (n + 1)) : X r ∈ activeVertices T := by
  cases r using Fin.cases with
  | zero => exact hX0 ▸ hv₀
  | succ k =>
    rw [mem_activeVertices]
    have hpos : 0 < jumpCount X (X k.castSucc) (X k.succ) := by
      rw [jumpCount_apply]; exact Finset.card_pos.mpr ⟨k, by simp⟩
    have hXT' : jumpCount X (X k.castSucc) (X k.succ) = T (X k.castSucc) (X k.succ) :=
      congrFun (congrFun hXT _) _
    have hle := Finset.single_le_sum (f := fun i ↦ T i (X k.succ)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (X k.castSucc))
    omega

private theorem jumpCount_restrict_activeVertices [Fintype V] [DecidableEq V]
    {n : ℕ} {X : Fin (n + 1) → V} {T : Matrix V V ℕ}
    (hX : ∀ r : Fin (n + 1), X r ∈ activeVertices T) (hXT : jumpCount X = T) :
    jumpCount (fun r : Fin (n + 1) ↦ (⟨X r, hX r⟩ : activeVertices T)) =
      T.submatrix (↑) (↑) := by
  have hXT' : ∀ a b : V, jumpCount X a b = T a b := fun a b ↦ congrFun (congrFun hXT a) b
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [jumpCount_apply, Matrix.submatrix_apply, ← hXT' i j, jumpCount_apply]
  congr 1; ext ℓ; simp [Subtype.ext_iff]

private theorem pathWalkCount_eq_active [Fintype V] [DecidableEq V]
    (v₀ F : V) (n : ℕ) (T : Matrix V V ℕ)
    (hv₀ : v₀ ∈ activeVertices T) (hF : F ∈ activeVertices T) :
    pathWalkCount v₀ F n T =
      pathWalkCount (⟨v₀, hv₀⟩ : activeVertices T) ⟨F, hF⟩ n (T.submatrix (↑) (↑)) := by
  rw [pathWalkCount_def, pathWalkCount_def]
  refine Finset.card_bij
    (fun X hX ↦ have hX' := (Finset.mem_filter.mp hX).2
      fun r : Fin (n + 1) ↦ ⟨X r, walk_mem_activeVertices hv₀ hX'.1 hX'.2.2 r⟩)
    (fun X hX ↦ by
      have hX' := (Finset.mem_filter.mp hX).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
      exact ⟨hX'.1, hX'.2.1,
        jumpCount_restrict_activeVertices (walk_mem_activeVertices hv₀ hX'.1 hX'.2.2) hX'.2.2⟩)
    (fun X₁ _ X₂ _ heq ↦ funext fun r ↦ congrArg Subtype.val (congrFun heq r))
    (fun Y hY ↦ by
      have hY' := (Finset.mem_filter.mp hY).2
      refine ⟨fun r ↦ (Y r).1, ?_, funext fun r ↦ Subtype.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨congrArg Subtype.val hY'.1, congrArg Subtype.val hY'.2.1, ?_⟩
      ext i j
      by_cases hi : i ∈ activeVertices T
      · by_cases hj : j ∈ activeVertices T
        · simpa [jumpCount_apply, Matrix.submatrix_apply, Subtype.ext_iff] using
            congrFun (congrFun hY'.2.2 ⟨i, hi⟩) ⟨j, hj⟩
        · rw [eq_zero_of_not_mem_activeVertices_right hj, jumpCount_apply,
            Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ℓ _ hℓ; exact hj (hℓ.2 ▸ (Y ℓ.succ).2)
      · rw [eq_zero_of_not_mem_activeVertices_left hi, jumpCount_apply,
          Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ℓ _ hℓ; exact hi (hℓ.1 ▸ (Y ℓ.castSucc).2))

/-- Restricted-to-active-vertices BEST + Matrix-Tree formula for closed walks (`Θ_T^{cycle}`),
valid without requiring every vertex of `V` to be visited. -/
theorem cycleWalkCount_mul_prod_factorial_eq_det_active [Fintype V] [DecidableEq V]
    (v₀ : V) (n : ℕ) (T : Matrix V V ℕ)
    (hn : ∑ i : V, ∑ j : V, T i j = n)
    (hbal : ∀ i : V, ∑ j : V, T i j = ∑ j : V, T j i)
    (hv₀ : 0 < ∑ j : V, T v₀ j) :
    let hv₀_act : v₀ ∈ activeVertices T := (mem_activeVertices T v₀).mpr (by omega)
    let T_act : Matrix (activeVertices T) (activeVertices T) ℕ := T.submatrix (↑) (↑)
    let r : activeVertices T := ⟨v₀, hv₀_act⟩
    (cycleWalkCount v₀ n T : ℤ) * ∏ i : V, ∏ j : V, ((T i j).factorial : ℤ) =
      (((countMultigraph T_act).inLaplacianMatrix (fun _ ↦ (1 : ℤ)) |>.submatrix
          (fun x : {v : activeVertices T // v ≠ r} ↦ x.1)
          (fun x : {v : activeVertices T // v ≠ r} ↦ x.1)).det) *
        ((∑ j : activeVertices T, T_act j r).factorial : ℤ) *
        ∏ i ∈ Finset.univ.erase r, ((∑ j : activeVertices T, T_act j i - 1).factorial : ℤ) := by
  intro hv₀_act T_act r
  have hcyc : cycleWalkCount v₀ n T = cycleWalkCount r n T_act := by
    simpa [cycleWalkCount_def, pathWalkCount_def] using
      pathWalkCount_eq_active v₀ v₀ n T hv₀_act hv₀_act
  have hprod : (∏ i : V, ∏ j : V, ((T i j).factorial : ℤ)) =
      ∏ i : activeVertices T, ∏ j : activeVertices T, ((T_act i j).factorial : ℤ) := by
    simpa [T_act, Matrix.submatrix_apply] using
      (congrArg (Nat.cast : ℕ → ℤ) (prod_factorial_activeVertices T)).symm
  rw [hcyc, hprod]
  refine cycleWalkCount_mul_prod_factorial_eq_det r n T_act ((sum_total_activeVertices T).trans hn)
    (fun i ↦ ?_) (fun u ↦ ?_)
  · simp only [T_act, Matrix.submatrix_apply, sum_row_activeVertices, sum_col_activeVertices]
    exact hbal i.1
  · simp only [T_act, Matrix.submatrix_apply, sum_row_activeVertices]
    have hu := (mem_activeVertices T u.1).mp u.2; have hbu := hbal u.1; omega

/-- Restricted-to-active-vertices BEST + Matrix-Tree formula for open paths (`Θ_T^{path}`),
valid without requiring every vertex of `V` to be visited. -/
theorem pathWalkCount_mul_prod_factorial_eq_det_active [Fintype V] [DecidableEq V]
    (v₀ F : V) (n : ℕ) (T : Matrix V V ℕ)
    (hn : ∑ i : V, ∑ j : V, T i j = n)
    (hFv₀ : F ≠ v₀)
    (hbv₀ : ∑ j : V, T v₀ j = 1 + ∑ j : V, T j v₀)
    (hbF : 1 + ∑ j : V, T F j = ∑ j : V, T j F)
    (hbi : ∀ i : V, i ≠ v₀ → i ≠ F → ∑ j : V, T i j = ∑ j : V, T j i) :
    let hv₀_act : v₀ ∈ activeVertices T := (mem_activeVertices T v₀).mpr (by omega)
    let T_act : Matrix (activeVertices T) (activeVertices T) ℕ := T.submatrix (↑) (↑)
    let r : activeVertices T := ⟨v₀, hv₀_act⟩
    (pathWalkCount v₀ F n T : ℤ) * ∏ i : V, ∏ j : V, ((T i j).factorial : ℤ) =
      (((countMultigraph T_act).inLaplacianMatrix (fun _ ↦ (1 : ℤ)) |>.submatrix
          (fun x : {v : activeVertices T // v ≠ r} ↦ x.1)
          (fun x : {v : activeVertices T // v ≠ r} ↦ x.1)).det) *
        ((∑ j : activeVertices T, T_act j r).factorial : ℤ) *
        ∏ i ∈ Finset.univ.erase r, ((∑ j : activeVertices T, T_act j i - 1).factorial : ℤ) := by
  intro hv₀_act T_act r
  have hF_act : F ∈ activeVertices T := (mem_activeVertices T F).mpr (by omega)
  have hprod : (∏ i : V, ∏ j : V, ((T i j).factorial : ℤ)) =
      ∏ i : activeVertices T, ∏ j : activeVertices T, ((T_act i j).factorial : ℤ) := by
    simpa [T_act, Matrix.submatrix_apply] using
      (congrArg (Nat.cast : ℕ → ℤ) (prod_factorial_activeVertices T)).symm
  rw [pathWalkCount_eq_active v₀ F n T hv₀_act hF_act, hprod]
  refine pathWalkCount_mul_prod_factorial_eq_det r ⟨F, hF_act⟩ n T_act
    ((sum_total_activeVertices T).trans hn) (fun h ↦ hFv₀ (congrArg Subtype.val h)) ?_ ?_
    (fun i hir hiF ↦ ?_) (fun u ↦ ?_)
  · simp only [r, T_act, Matrix.submatrix_apply, sum_row_activeVertices, sum_col_activeVertices]
    exact hbv₀
  · simp only [T_act, Matrix.submatrix_apply, sum_row_activeVertices, sum_col_activeVertices]
    exact hbF
  · simp only [T_act, Matrix.submatrix_apply, sum_row_activeVertices, sum_col_activeVertices]
    exact hbi i.1 (fun h ↦ hir (Subtype.ext h)) (fun h ↦ hiF (Subtype.ext h))
  · simp only [T_act, Matrix.submatrix_apply, sum_row_activeVertices, sum_col_activeVertices]
    exact (mem_activeVertices T u.1).mp u.2

/-- Vanishing of the `(v₀, v₀)`-deleted Laplacian minor when some vertex `u` is not reachable from
`v₀` in `countMultigraph T`. -/
theorem det_submatrix_inLaplacianMatrix_eq_zero_of_not_reaches_from [Fintype V] [DecidableEq V]
    (T : Matrix V V ℕ) (v₀ u : V) (hnot : ¬ (countMultigraph T).Reaches v₀ u) :
    ((countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ)) |>.submatrix
      (fun x : {v : V // v ≠ v₀} ↦ x.1) (fun x : {v : V // v ≠ v₀} ↦ x.1)).det = 0 := by
  classical
  rw [(countMultigraph T).det_submatrix_inLaplacianMatrix_eq_outArborescenceWeightSum
    (fun _ ↦ (1 : ℤ)) v₀, (countMultigraph T).outArborescenceWeightSum_one v₀]
  have hemp : @Finset.filter _ ((countMultigraph T).IsOutArborescence v₀)
      (Classical.decPred _) Finset.univ = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro A _ hA; exact hnot (hA.reaches_from_root u).reaches
  rw [hemp, Finset.card_empty, Nat.cast_zero]

/-- Vanishing of the `(v₀, v₀)`-deleted Laplacian minor for balanced `T` when some vertex `u`
cannot reach `v₀` in `countMultigraph T`. -/
theorem det_submatrix_inLaplacianMatrix_eq_zero_of_not_reaches_to [Fintype V] [DecidableEq V]
    (T : Matrix V V ℕ) (hbal : ∀ i : V, ∑ j : V, T i j = ∑ j : V, T j i)
    (v₀ u : V) (hnot : ¬ (countMultigraph T).Reaches u v₀) :
    ((countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ)) |>.submatrix
      (fun x : {v : V // v ≠ v₀} ↦ x.1) (fun x : {v : V // v ≠ v₀} ↦ x.1)).det = 0 := by
  classical
  refine det_submatrix_inLaplacianMatrix_eq_zero_of_not_reaches_from T v₀ u fun hreach ↦ hnot ?_
  let R : Finset V := Finset.univ.filter fun w : V ↦ (countMultigraph T).Reaches u w
  have huR : u ∈ R :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, DirectedMultigraph.Reaches.refl _ u⟩
  let E_out := R.biUnion fun w ↦ (countMultigraph T).outEdges w
  let E_in := R.biUnion fun w ↦ (countMultigraph T).inEdges w
  have hsub : E_out ⊆ E_in := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨w, hwR, hew⟩
    have hsrc : e.1.1 = w := ((countMultigraph T).mem_outEdges w e).mp hew
    exact Finset.mem_biUnion.mpr ⟨e.1.2, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwR).2.trans
        (hsrc ▸ DirectedMultigraph.Reaches.single e)⟩,
      ((countMultigraph T).mem_inEdges e.1.2 e).mpr rfl⟩
  have hcard_eq : E_in.card ≤ E_out.card := by
    rw [Finset.card_biUnion (fun w₁ _ w₂ _ hne ↦ Finset.disjoint_left.mpr fun e h1 h2 ↦ hne
      ((((countMultigraph T).mem_inEdges w₁ e).mp h1).symm.trans
        (((countMultigraph T).mem_inEdges w₂ e).mp h2))),
      Finset.card_biUnion (fun w₁ _ w₂ _ hne ↦ Finset.disjoint_left.mpr fun e h1 h2 ↦ hne
        ((((countMultigraph T).mem_outEdges w₁ e).mp h1).symm.trans
          (((countMultigraph T).mem_outEdges w₂ e).mp h2)))]
    refine (Finset.sum_congr rfl fun w _ ↦ ?_).le
    rw [← DirectedMultigraph.indeg_def, ← DirectedMultigraph.outdeg_def,
      countMultigraph_indeg, countMultigraph_outdeg, hbal w]
  have hin_eq : E_in = E_out := (Finset.eq_of_subset_of_card_le hsub hcard_eq).symm
  have hclosed : ∀ x y : V, (countMultigraph T).toDigraph.Adj x y → y ∈ R → x ∈ R := by
    intro x y hadj hyR
    rcases (DirectedMultigraph.toDigraph_adj _ x y).mp hadj with ⟨e, hsrc, htgt⟩
    have hein : e ∈ E_in :=
      Finset.mem_biUnion.mpr ⟨y, hyR, ((countMultigraph T).mem_inEdges y e).mpr htgt⟩
    rw [hin_eq] at hein; rcases Finset.mem_biUnion.mp hein with ⟨w, hwR, heout⟩
    exact (hsrc.symm.trans (((countMultigraph T).mem_outEdges w e).mp heout)) ▸ hwR
  have hv₀_in_R : v₀ ∈ R := by
    rw [DirectedMultigraph.reaches_def] at hreach
    exact Relation.ReflTransGen.head_induction_on (motive := fun x _ ↦ x ∈ R)
      hreach huR fun hab _ ih ↦ hclosed _ _ hab ih
  exact (Finset.mem_filter.mp hv₀_in_R).2

/-- Graph-combinatorial multiplicity factor
`det(L_{S, v₀}) · (∑_{j ∈ S} T_{j, v₀})! · ∏_{i ∈ S \ {v₀}} (∑_{j ∈ S} T_{ji} - 1)! /
  ∏_{i,j} T_{ij}!` evaluated on the active vertex set `S = activeVertices T`. -/
@[expose] noncomputable def combTheta [Fintype V] [DecidableEq V]
    (v₀ : V) (T : Matrix V V ℕ) : ℝ :=
  if hv₀ : v₀ ∈ activeVertices T then
    let T_act : Matrix (activeVertices T) (activeVertices T) ℕ := T.submatrix (↑) (↑)
    let r : activeVertices T := ⟨v₀, hv₀⟩
    (((countMultigraph T_act).inLaplacianMatrix (fun _ ↦ (1 : ℤ)) |>.submatrix
        (fun x : {v : activeVertices T // v ≠ r} ↦ x.1)
        (fun x : {v : activeVertices T // v ≠ r} ↦ x.1)).det : ℝ) *
      ((∑ j : activeVertices T, T_act j r).factorial : ℝ) *
      (∏ i ∈ Finset.univ.erase r, ((∑ j : activeVertices T, T_act j i - 1).factorial : ℝ)) /
      (∏ i : V, ∏ j : V, ((T i j).factorial : ℝ))
  else 0

theorem combTheta_def [Fintype V] [DecidableEq V] (v₀ : V) (T : Matrix V V ℕ) :
    combTheta v₀ T =
      if hv₀ : v₀ ∈ activeVertices T then
        let T_act : Matrix (activeVertices T) (activeVertices T) ℕ := T.submatrix (↑) (↑)
        let r : activeVertices T := ⟨v₀, hv₀⟩
        (((countMultigraph T_act).inLaplacianMatrix (fun _ ↦ (1 : ℤ)) |>.submatrix
            (fun x : {v : activeVertices T // v ≠ r} ↦ x.1)
            (fun x : {v : activeVertices T // v ≠ r} ↦ x.1)).det : ℝ) *
          ((∑ j : activeVertices T, T_act j r).factorial : ℝ) *
          (∏ i ∈ Finset.univ.erase r,
            ((∑ j : activeVertices T, T_act j i - 1).factorial : ℝ)) /
          (∏ i : V, ∏ j : V, ((T i j).factorial : ℝ))
      else 0 := rfl

/-- Automatic vanishing of `combTheta v₀ T` when some active vertex is unreachable from `v₀` in
`countMultigraph (T.submatrix (↑) (↑))`. -/
theorem combTheta_eq_zero_of_not_reaches_from [Fintype V] [DecidableEq V]
    (v₀ : V) (T : Matrix V V ℕ) (hv₀ : v₀ ∈ activeVertices T)
    (u : activeVertices T)
    (hnot : ¬ (countMultigraph (T.submatrix (↑) (↑) :
      Matrix (activeVertices T) (activeVertices T) ℕ)).Reaches ⟨v₀, hv₀⟩ u) :
    combTheta v₀ T = 0 := by
  rw [combTheta_def, dite_eq_left hv₀]
  have hdet := det_submatrix_inLaplacianMatrix_eq_zero_of_not_reaches_from
    (T.submatrix (↑) (↑) : Matrix (activeVertices T) (activeVertices T) ℕ) ⟨v₀, hv₀⟩ u hnot
  dsimp only
  rw [hdet]
  simp

/-- Automatic vanishing of `combTheta v₀ T` for balanced `T` when some active vertex cannot reach
`v₀` in `countMultigraph (T.submatrix (↑) (↑))`. -/
theorem combTheta_eq_zero_of_not_reaches_to [Fintype V] [DecidableEq V]
    (v₀ : V) (T : Matrix V V ℕ) (hv₀ : v₀ ∈ activeVertices T)
    (hbal : ∀ i : V, ∑ j : V, T i j = ∑ j : V, T j i)
    (u : activeVertices T)
    (hnot : ¬ (countMultigraph (T.submatrix (↑) (↑) :
      Matrix (activeVertices T) (activeVertices T) ℕ)).Reaches u ⟨v₀, hv₀⟩) :
    combTheta v₀ T = 0 := by
  rw [combTheta_def, dite_eq_left hv₀]
  have hbal_act : ∀ i : activeVertices T,
      ∑ j : activeVertices T, (T.submatrix (↑) (↑)) i j =
        ∑ j : activeVertices T, (T.submatrix (↑) (↑)) j i := fun i ↦ by
    simp only [Matrix.submatrix_apply, sum_row_activeVertices, sum_col_activeVertices]
    exact hbal i.1
  have hdet := det_submatrix_inLaplacianMatrix_eq_zero_of_not_reaches_to
    (T.submatrix (↑) (↑) : Matrix (activeVertices T) (activeVertices T) ℕ) hbal_act ⟨v₀, hv₀⟩ u hnot
  dsimp only
  rw [hdet]
  simp

private theorem prod_factorial_ne_zero [Fintype V] (T : Matrix V V ℕ) :
    (∏ i : V, ∏ j : V, ((T i j).factorial : ℝ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- In the cycle scenario (`∑_j T_{ij} = ∑_j T_{ji}`, `0 < ∑_j T_{v₀, j}`, `∑_{i,j} T_{ij} = n`),
`(cycleWalkCount v₀ n T : ℝ) = combTheta v₀ T`. -/
theorem cycleWalkCount_eq_combTheta [Fintype V] [DecidableEq V]
    (v₀ : V) (n : ℕ) (T : Matrix V V ℕ)
    (hn : ∑ i : V, ∑ j : V, T i j = n)
    (hbal : ∀ i : V, ∑ j : V, T i j = ∑ j : V, T j i)
    (hv₀ : 0 < ∑ j : V, T v₀ j) :
    (cycleWalkCount v₀ n T : ℝ) = combTheta v₀ T := by
  have hv₀_act : v₀ ∈ activeVertices T := (mem_activeVertices T v₀).mpr (by omega)
  have hint := cycleWalkCount_mul_prod_factorial_eq_det_active v₀ n T hn hbal hv₀
  dsimp only at hint
  rw [combTheta_def, dite_eq_left hv₀_act, eq_div_iff (prod_factorial_ne_zero T)]
  exact_mod_cast hint

/-- In the path scenario (`F ≠ v₀` with endpoint Kirchhoff balance and `∑_{i,j} T_{ij} = n`),
`(pathWalkCount v₀ F n T : ℝ) = combTheta v₀ T`. -/
theorem pathWalkCount_eq_combTheta [Fintype V] [DecidableEq V]
    (v₀ F : V) (n : ℕ) (T : Matrix V V ℕ)
    (hn : ∑ i : V, ∑ j : V, T i j = n)
    (hFv₀ : F ≠ v₀)
    (hbv₀ : ∑ j : V, T v₀ j = 1 + ∑ j : V, T j v₀)
    (hbF : 1 + ∑ j : V, T F j = ∑ j : V, T j F)
    (hbi : ∀ i : V, i ≠ v₀ → i ≠ F → ∑ j : V, T i j = ∑ j : V, T j i) :
    (pathWalkCount v₀ F n T : ℝ) = combTheta v₀ T := by
  have hv₀_act : v₀ ∈ activeVertices T := (mem_activeVertices T v₀).mpr (by omega)
  have hint := pathWalkCount_mul_prod_factorial_eq_det_active v₀ F n T hn hFv₀ hbv₀ hbF hbi
  dsimp only at hint
  rw [combTheta_def, dite_eq_left hv₀_act, eq_div_iff (prod_factorial_ne_zero T)]
  exact_mod_cast hint

/-- At `n = 0`, the Dirac finite-time moment generating function equals `1`. -/
theorem trajMGF_dirac_zero [Fintype V] [DecidableEq V] (v₀ : V) (P s : Matrix V V ℝ) :
    trajMGF (fun i ↦ if i = v₀ then 1 else 0) P s 0 = 1 := by
  rw [trajMGF_dirac_eq_sum_pow, pow_zero]; simp [Matrix.one_apply]

/-- Full graph-combinatorial formula for the finite-time moment generating function `Z_{N,n}(s)`
for `n ≥ 1`, splitting cycle and path Kirchhoff sectors with explicit BEST and Matrix-Tree
multiplicity `combTheta v₀ T`. -/
theorem trajMGF_dirac_eq_combinatorial [Fintype V] [DecidableEq V]
    (v₀ : V) (P s : Matrix V V ℝ) {n : ℕ} (hn : 0 < n) :
    trajMGF (fun i ↦ if i = v₀ then 1 else 0) P s n =
      ∑ T ∈ Fintype.piFinset (fun _ : V ↦ Fintype.piFinset fun _ : V ↦ Finset.range (n + 1)),
        if ∑ i : V, ∑ j : V, T i j = n then
          (∏ i : V, ∏ j : V, (P i j ^ T i j * Real.exp (s i j * (T i j : ℝ)))) *
            combTheta v₀ T *
            ((if ∀ i : V, ∑ j : V, T i j = ∑ j : V, T j i then (1 : ℝ) else 0) +
              ∑ F ∈ Finset.univ.erase v₀,
                if (∑ j : V, T v₀ j = 1 + ∑ j : V, T j v₀) ∧
                   (1 + ∑ j : V, T F j = ∑ j : V, T j F) ∧
                   (∀ i : V, i ≠ v₀ → i ≠ F → ∑ j : V, T i j = ∑ j : V, T j i)
                then (1 : ℝ) else 0)
        else 0 := by
  rw [trajMGF_dirac_eq_sum_box]; refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hsum : ∑ i : V, ∑ j : V, T i j = n
  · simp only [hsum, ↓reduceIte]; let M : Matrix V V ℕ := T
    change (walkCount v₀ n M : ℝ) *
        (∏ i : V, ∏ j : V, (P i j ^ M i j * Real.exp (s i j * (M i j : ℝ)))) =
      (∏ i : V, ∏ j : V, (P i j ^ M i j * Real.exp (s i j * (M i j : ℝ)))) * combTheta v₀ M *
        ((if ∀ i : V, ∑ j : V, M i j = ∑ j : V, M j i then (1 : ℝ) else 0) +
          ∑ F ∈ Finset.univ.erase v₀,
            if (∑ j : V, M v₀ j = 1 + ∑ j : V, M j v₀) ∧
               (1 + ∑ j : V, M F j = ∑ j : V, M j F) ∧
               (∀ i : V, i ≠ v₀ → i ≠ F → ∑ j : V, M i j = ∑ j : V, M j i)
            then (1 : ℝ) else 0)
    have hwc : (walkCount v₀ n M : ℝ) = (cycleWalkCount v₀ n M : ℝ) +
        ∑ F ∈ Finset.univ.erase v₀, (pathWalkCount v₀ F n M : ℝ) := by
      exact_mod_cast walkCount_eq_cycle_add_sum_path v₀ n M
    have hcyc_term : (cycleWalkCount v₀ n M : ℝ) = combTheta v₀ M *
        (if ∀ i : V, ∑ j : V, M i j = ∑ j : V, M j i then (1 : ℝ) else 0) := by
      by_cases hbal : ∀ i : V, ∑ j : V, M i j = ∑ j : V, M j i
      · rw [ite_eq_left hbal, mul_one]
        by_cases hv₀ : 0 < ∑ j : V, M v₀ j
        · exact cycleWalkCount_eq_combTheta v₀ n M hsum hbal hv₀
        · have hcyc0 : cycleWalkCount v₀ n M = 0 := by
            rw [cycleWalkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro X _ hX; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
            have hpos : 0 < jumpCount X v₀ (X 1) := by
              rw [jumpCount_apply]; exact Finset.card_pos.mpr ⟨0, by simp [hX.1]⟩
            have h1 : jumpCount X v₀ (X 1) = M v₀ (X 1) := congrFun (congrFun hX.2.2 v₀) (X 1)
            have hle := Finset.single_le_sum (f := fun j ↦ M v₀ j) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ (X 1))
            omega
          have hv₀_not_act : v₀ ∉ activeVertices M := by
            rw [mem_activeVertices, ← hbal v₀]; omega
          rw [hcyc0, Nat.cast_zero, combTheta_def, dite_eq_right hv₀_not_act]
      · rw [ite_eq_right hbal, mul_zero]
        have hcyc0 : cycleWalkCount v₀ n M = 0 := by
          rw [cycleWalkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro X _ hX; rcases jumpCount_cycle_or_path X with ⟨_, hbalX, _⟩ | ⟨hne, _, _, _⟩
          · exact hbal fun i ↦ by rw [← hX.2.2]; exact hbalX i
          · exact hne (hX.2.1.trans hX.1.symm)
        simp [hcyc0]
    have hpath_term : (∑ F ∈ Finset.univ.erase v₀, (pathWalkCount v₀ F n M : ℝ)) =
        combTheta v₀ M * ∑ F ∈ Finset.univ.erase v₀,
          if (∑ j : V, M v₀ j = 1 + ∑ j : V, M j v₀) ∧
             (1 + ∑ j : V, M F j = ∑ j : V, M j F) ∧
             (∀ i : V, i ≠ v₀ → i ≠ F → ∑ j : V, M i j = ∑ j : V, M j i)
          then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F hF ↦ ?_
      have hFv₀ : F ≠ v₀ := (Finset.mem_erase.mp hF).1
      by_cases hpb : (∑ j : V, M v₀ j = 1 + ∑ j : V, M j v₀) ∧
          (1 + ∑ j : V, M F j = ∑ j : V, M j F) ∧
          (∀ i : V, i ≠ v₀ → i ≠ F → ∑ j : V, M i j = ∑ j : V, M j i)
      · rw [ite_eq_left hpb, mul_one]
        exact pathWalkCount_eq_combTheta v₀ F n M hsum hFv₀ hpb.1 hpb.2.1 hpb.2.2
      · rw [ite_eq_right hpb, mul_zero]
        have hpath0 : pathWalkCount v₀ F n M = 0 := by
          rw [pathWalkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro X _ hX; rcases jumpCount_cycle_or_path X with ⟨hlast, _, _⟩ | ⟨_, hbv₀X, hbFX, hbiX⟩
          · exact hFv₀ (hX.2.1.symm.trans (hlast.trans hX.1))
          · exact hpb ⟨by rw [← hX.2.2, ← hX.1]; exact hbv₀X,
              by rw [← hX.2.2, ← hX.2.1]; exact hbFX,
              fun i hiv₀ hiF ↦ by
                rw [← hX.2.2]; exact hbiX i (hX.1.symm ▸ hiv₀) (hX.2.1.symm ▸ hiF)⟩
        simp [hpath0]
    rw [hwc, hcyc_term, hpath_term]; ring
  · simp [hsum]

/-- Pair empirical expectation identity for the moment generating function:
for `n ≥ 1`, `Z_{N,n}(s) = ∑_X pathProb p₀ P X · exp(n ∑_{i,j} s_{ij} L_n^{(2)}(X)_{ij})`. -/
theorem trajMGF_eq_sum_pathProb_exp_pairEmpirical [Fintype V] [DecidableEq V]
    (p₀ : V → ℝ) (P s : Matrix V V ℝ) {n : ℕ} (hn : 0 < n) :
    trajMGF p₀ P s n =
      ∑ X : Fin (n + 1) → V,
        pathProb p₀ P X *
          Real.exp ((n : ℝ) * ∑ i : V, ∑ j : V, s i j * pairEmpirical X i j) := by
  rw [trajMGF_def]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have hsplit : (∏ ℓ : Fin n, P (X ℓ.castSucc) (X ℓ.succ) *
        Real.exp (s (X ℓ.castSucc) (X ℓ.succ))) =
      (∏ ℓ : Fin n, P (X ℓ.castSucc) (X ℓ.succ)) *
        Real.exp (∑ ℓ : Fin n, s (X ℓ.castSucc) (X ℓ.succ)) := by
    rw [Finset.prod_mul_distrib, Real.exp_sum]
  have hobs : (n : ℝ)⁻¹ * ∑ ℓ : Fin n, s (X ℓ.castSucc) (X ℓ.succ) =
      ∑ i : V, ∑ j : V, s i j * pairEmpirical X i j :=
    observable_eq_sum_pairEmpirical (fun i j ↦ s i j) hn X
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ ℓ : Fin n, s (X ℓ.castSucc) (X ℓ.succ) =
      (n : ℝ) * ∑ i : V, ∑ j : V, s i j * pairEmpirical X i j := by
    calc ∑ ℓ : Fin n, s (X ℓ.castSucc) (X ℓ.succ)
        = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ ℓ : Fin n, s (X ℓ.castSucc) (X ℓ.succ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      _ = (n : ℝ) * ∑ i : V, ∑ j : V, s i j * pairEmpirical X i j := by rw [hobs]
  rw [hsplit, hsum, pathProb_def, mul_assoc]

/-- Determinant scaling identity for the deleted Laplacian submatrix:
for `n ≠ 0` and any `v₀ : V`, `det(L_{v₀}(T)) = n^{|V| - 1} det(L_{v₀}(T) / n)`. -/
theorem det_submatrix_inLaplacianMatrix_smul [Fintype V] [DecidableEq V]
    (T : Matrix V V ℕ) (v₀ : V) {n : ℝ} (hn : n ≠ 0) :
    let L₁ : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℝ :=
      (((countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ v₀} ↦ x.1) (fun x : {v : V // v ≠ v₀} ↦ x.1)).map (Int.cast)
    L₁.det = n ^ (Fintype.card V - 1) * (n⁻¹ • L₁).det := by
  intro L₁
  have hcard : Fintype.card {v : V // v ≠ v₀} = Fintype.card V - 1 := by
    simp [Fintype.card_subtype_compl]
  rw [Matrix.det_smul, hcard, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hn), one_mul]

end ActiveVerticesAndCombinatorialMGF

end

end Papers.arxiv_2201_00582
