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

public import Papers.arxiv_2201_00582.Defs
public import PaperLib.Combinatorics.MatrixTree.Eulerian
public import PaperLib.Combinatorics.MatrixTree.OutArborescence

/-!
# Walk Counts, Jump-Count Change of Variables, and Jump Multigraphs

Formalizes the spectral matrix-power form of `Z_{N,n}(s)`, the change of variables from
trajectories to jump count matrices `T`, the cycle-versus-path walk decomposition, the directed
jump multigraph `countMultigraph T`, closing-edge invariance of the deleted incoming Laplacian,
and the in-arborescence Matrix-Tree count.

## Main declarations

* `Papers.arxiv_2201_00582.trajMGF_eq_sum_mul_pow`,
  `Papers.arxiv_2201_00582.trajMGF_dirac_eq_sum_pow`: matrix-power representation
  `Z_{N,n}(s) = ∑_{i,j} p₀(i) (Π_s^n)_{ij}`.
* `Papers.arxiv_2201_00582.walkCount`, `Papers.arxiv_2201_00582.cycleWalkCount`,
  `Papers.arxiv_2201_00582.pathWalkCount`,
  `Papers.arxiv_2201_00582.walkCount_eq_cycle_add_sum_path`: walk counts at fixed jump count
  matrix `T` and their cycle-versus-path decomposition.
* `Papers.arxiv_2201_00582.trajMGF_dirac_eq_sum_jumpCount`,
  `Papers.arxiv_2201_00582.trajMGF_dirac_eq_sum_box`: change-of-variables expansion of
  `Z_{N,n}(s)` from trajectories to integer jump count matrices `T`.
* `Papers.arxiv_2201_00582.countMultigraph`,
  `Papers.arxiv_2201_00582.countMultigraph_inLaplacianMatrix_apply`,
  `Papers.arxiv_2201_00582.addClosingEdge`, `Papers.arxiv_2201_00582.closingMultigraph`,
  `Papers.arxiv_2201_00582.inLaplacianMatrix_submatrix_addClosingEdge`: directed multigraph
  `M_T`, incoming Laplacian `L = D_in - T`, and invariance of the `(v₀, v₀)`-deleted Laplacian
  minor under closing an open path `F → v₀`.
* `Papers.arxiv_2201_00582.card_inArborescence_eq_det_submatrix_inLaplacianMatrix`,
  `Papers.arxiv_2201_00582.card_inArborescence_closingMultigraph`: Matrix-Tree arborescence
  counts for balanced and path-closed multigraphs.

## Source correspondence

* `arXiv:2201.00582v2` (`Main_Combinatorial.tex`), Sections 3.1 & 3.2:
  `eq:moment_trajectories`, `eq:changeofvariablest`, `eq:Best`, and `eq:matrixtreetheorem`
  (lines 234–306).
-/

namespace Papers.arxiv_2201_00582

open Finset Matrix

public section

section MatrixPowerMGF

variable {V : Type*}

private theorem sum_walk_prod_eq_pow [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (n : ℕ) (i j : V) :
    (∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → V ↦ X 0 = i ∧ X (Fin.last n) = j),
      ∏ ℓ : Fin n, M (X ℓ.castSucc) (X ℓ.succ)) = (M ^ n) i j := by
  induction n generalizing j with
  | zero =>
    have hbij : (Finset.univ.filter fun X : Fin 1 → V ↦ X 0 = i ∧ X (Fin.last 0) = j) =
        if i = j then {fun _ ↦ i} else ∅ := by
      ext X; simp only [Fin.last_zero, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hij
      · subst hij; simp only [Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun k ↦ (Fin.eq_zero k).symm ▸ h.1, fun h ↦ by simp [h]⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]
        exact fun h0 hlast ↦ hij (h0.symm.trans hlast)
    rw [hbij, pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ m ih =>
    let splitX : (Fin (m + 2) → V) → V × (Fin (m + 1) → V) :=
      fun X ↦ (X (Fin.last (m + 1)), fun k : Fin (m + 1) ↦ X k.castSucc)
    let joinX : V × (Fin (m + 1) → V) → (Fin (m + 2) → V) :=
      fun p ↦ @Fin.snoc (m + 1) (fun _ ↦ V) p.2 p.1
    have hrew : (∑ X ∈ Finset.univ.filter
        (fun X : Fin (m + 2) → V ↦ X 0 = i ∧ X (Fin.last (m + 1)) = j),
          ∏ ℓ : Fin (m + 1), M (X ℓ.castSucc) (X ℓ.succ)) =
        ∑ p ∈ Finset.univ.filter
          (fun p : V × (Fin (m + 1) → V) ↦ p.2 0 = i ∧ p.1 = j),
          (∏ ℓ : Fin m, M (p.2 ℓ.castSucc) (p.2 ℓ.succ)) * M (p.2 (Fin.last m)) p.1 := by
      refine Finset.sum_nbij' splitX joinX (fun X hX ↦ ?_) (fun p hp ↦ ?_)
        (fun X _ ↦ ?_) (fun p _ ↦ ?_) (fun X _ ↦ by rw [Fin.prod_univ_castSucc]; rfl)
      · simpa [splitX] using hX
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, joinX] at hp ⊢
        refine ⟨?_, ?_⟩
        · change @Fin.snoc (m + 1) (fun _ ↦ V) p.2 p.1 (0 : Fin (m + 1)).castSucc = i
          rw [@Fin.snoc_castSucc (m + 1) (fun _ ↦ V)]; exact hp.1
        · change @Fin.snoc (m + 1) (fun _ ↦ V) p.2 p.1 (Fin.last (m + 1)) = j
          rw [@Fin.snoc_last (m + 1) (fun _ ↦ V)]; exact hp.2
      · ext r; cases r using Fin.lastCases with
        | last => exact @Fin.snoc_last (m + 1) (fun _ ↦ V) _ _
        | cast k => exact @Fin.snoc_castSucc (m + 1) (fun _ ↦ V) _ _ k
      · ext1
        · exact @Fin.snoc_last (m + 1) (fun _ ↦ V) p.1 p.2
        · ext k; exact @Fin.snoc_castSucc (m + 1) (fun _ ↦ V) p.1 p.2 k
    rw [hrew, Finset.sum_filter, Fintype.sum_prod_type]
    have hfix : (∑ x : V, ∑ y : Fin (m + 1) → V, if y 0 = i ∧ x = j then
          (∏ ℓ : Fin m, M (y ℓ.castSucc) (y ℓ.succ)) * M (y (Fin.last m)) x else 0) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin (m + 1) → V ↦ y 0 = i),
          (∏ ℓ : Fin m, M (y ℓ.castSucc) (y ℓ.succ)) * M (y (Fin.last m)) j := by
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; by_cases hy : y 0 = i <;> simp [hy]
    rw [hfix, pow_succ, Matrix.mul_apply]
    have hfib : (∑ y ∈ Finset.univ.filter (fun y : Fin (m + 1) → V ↦ y 0 = i),
        (∏ ℓ : Fin m, M (y ℓ.castSucc) (y ℓ.succ)) * M (y (Fin.last m)) j) =
        ∑ k : V, ∑ y ∈ Finset.univ.filter
          (fun y : Fin (m + 1) → V ↦ y 0 = i ∧ y (Fin.last m) = k),
          (∏ ℓ : Fin m, M (y ℓ.castSucc) (y ℓ.succ)) * M (y (Fin.last m)) j := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext y; simp
      · intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun y h1 h2 ↦ hne ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1.2.symm.trans h2.2
    rw [hfib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : (∑ y ∈ Finset.univ.filter
        (fun y : Fin (m + 1) → V ↦ y 0 = i ∧ y (Fin.last m) = k),
          (∏ ℓ : Fin m, M (y ℓ.castSucc) (y ℓ.succ)) * M (y (Fin.last m)) j) =
        (∑ y ∈ Finset.univ.filter
          (fun y : Fin (m + 1) → V ↦ y 0 = i ∧ y (Fin.last m) = k),
            ∏ ℓ : Fin m, M (y ℓ.castSucc) (y ℓ.succ)) * M k j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; rw [hy.2]
    rw [hconst, ih k]

/-- Spectral matrix-power form of the finite-time moment generating function:
`Z_{N,n}(s) = ∑_{i,j} p₀(i) (Π_s^n)_{ij}`. -/
theorem trajMGF_eq_sum_mul_pow [Fintype V] [DecidableEq V]
    (p₀ : V → ℝ) (P s : Matrix V V ℝ) (n : ℕ) :
    trajMGF p₀ P s n = ∑ i : V, ∑ j : V, p₀ i * ((tiltedMatrix P s ^ n) i j) := by
  rw [trajMGF_eq_sum_pathProb_tilted]
  have hpart : (∑ X : Fin (n + 1) → V, pathProb p₀ (tiltedMatrix P s) X) =
      ∑ p : V × V, ∑ X ∈ Finset.univ.filter
        (fun X : Fin (n + 1) → V ↦ X 0 = p.1 ∧ X (Fin.last n) = p.2),
        pathProb p₀ (tiltedMatrix P s) X := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext X; simp
    · intro p₁ _ p₂ _ hne; refine Finset.disjoint_left.mpr fun X h1 h2 ↦ hne ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  rw [hpart, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : (∑ X ∈ Finset.univ.filter
      (fun X : Fin (n + 1) → V ↦ X 0 = i ∧ X (Fin.last n) = j),
        pathProb p₀ (tiltedMatrix P s) X) =
      p₀ i * ∑ X ∈ Finset.univ.filter
        (fun X : Fin (n + 1) → V ↦ X 0 = i ∧ X (Fin.last n) = j),
        ∏ ℓ : Fin n, tiltedMatrix P s (X ℓ.castSucc) (X ℓ.succ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun X hX ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX; rw [pathProb_def, hX.1]
  rw [hconst, sum_walk_prod_eq_pow]

/-- Specialization of `trajMGF_eq_sum_mul_pow` to a Dirac initial distribution at `v₀`:
`Z_{N,n}(s) = ∑_j (Π_s^n)_{v₀, j}`. -/
theorem trajMGF_dirac_eq_sum_pow [Fintype V] [DecidableEq V]
    (v₀ : V) (P s : Matrix V V ℝ) (n : ℕ) :
    trajMGF (fun i ↦ if i = v₀ then 1 else 0) P s n =
      ∑ j : V, (tiltedMatrix P s ^ n) v₀ j := by
  rw [trajMGF_eq_sum_mul_pow]; simp

end MatrixPowerMGF

section WalkCountsAndChangeOfVariables

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total number `Θ_T` of length-`n` walks starting at `v₀` whose jump count matrix equals `T`. -/
@[expose] def walkCount (v₀ : V) (n : ℕ) (T : Matrix V V ℕ) : ℕ :=
  (Finset.univ.filter fun X : Fin (n + 1) → V ↦ X 0 = v₀ ∧ jumpCount X = T).card

theorem walkCount_def (v₀ : V) (n : ℕ) (T : Matrix V V ℕ) :
    walkCount v₀ n T =
      (Finset.univ.filter fun X : Fin (n + 1) → V ↦ X 0 = v₀ ∧ jumpCount X = T).card := rfl

/-- Number `Θ_T^{cycle}` of closed length-`n` walks starting and ending at `v₀` with jump count
matrix `T`. -/
@[expose] def cycleWalkCount (v₀ : V) (n : ℕ) (T : Matrix V V ℕ) : ℕ :=
  (Finset.univ.filter fun X : Fin (n + 1) → V ↦
    X 0 = v₀ ∧ X (Fin.last n) = v₀ ∧ jumpCount X = T).card

theorem cycleWalkCount_def (v₀ : V) (n : ℕ) (T : Matrix V V ℕ) :
    cycleWalkCount v₀ n T =
      (Finset.univ.filter fun X : Fin (n + 1) → V ↦
        X 0 = v₀ ∧ X (Fin.last n) = v₀ ∧ jumpCount X = T).card := rfl

/-- Number `Θ_T^{path}` of open length-`n` walks starting at `v₀` and ending at `F` with jump count
matrix `T`. -/
@[expose] def pathWalkCount (v₀ F : V) (n : ℕ) (T : Matrix V V ℕ) : ℕ :=
  (Finset.univ.filter fun X : Fin (n + 1) → V ↦
    X 0 = v₀ ∧ X (Fin.last n) = F ∧ jumpCount X = T).card

theorem pathWalkCount_def (v₀ F : V) (n : ℕ) (T : Matrix V V ℕ) :
    pathWalkCount v₀ F n T =
      (Finset.univ.filter fun X : Fin (n + 1) → V ↦
        X 0 = v₀ ∧ X (Fin.last n) = F ∧ jumpCount X = T).card := rfl

/-- Cycle-versus-path partition of `walkCount v₀ n T` by final vertex `X_n`:
`Θ_T = Θ_T^{cycle} + ∑_{F ≠ v₀} Θ_T^{path}(v₀, F)`. -/
theorem walkCount_eq_cycle_add_sum_path (v₀ : V) (n : ℕ) (T : Matrix V V ℕ) :
    walkCount v₀ n T =
      cycleWalkCount v₀ n T + ∑ F ∈ Finset.univ.erase v₀, pathWalkCount v₀ F n T := by
  rw [walkCount_def, cycleWalkCount_def]
  have hfib : (Finset.univ.filter fun X : Fin (n + 1) → V ↦ X 0 = v₀ ∧ jumpCount X = T).card =
      ∑ F : V, pathWalkCount v₀ F n T := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun X : Fin (n + 1) → V ↦ X (Fin.last n))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [pathWalkCount_def]; congr 1; ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hfib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]; rfl

/-- If `∑_{i,j} T_{ij} ≠ n`, then `walkCount v₀ n T = 0`. -/
theorem walkCount_eq_zero_of_sum_ne (v₀ : V) (n : ℕ) (T : Matrix V V ℕ)
    (hsum : ∑ i : V, ∑ j : V, T i j ≠ n) : walkCount v₀ n T = 0 := by
  rw [walkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro X _ hX; exact hsum (hX.2 ▸ sum_jumpCount X)

/-- If `∑_{i,j} T_{ij} ≠ n`, then `cycleWalkCount v₀ n T = 0`. -/
theorem cycleWalkCount_eq_zero_of_sum_ne (v₀ : V) (n : ℕ) (T : Matrix V V ℕ)
    (hsum : ∑ i : V, ∑ j : V, T i j ≠ n) : cycleWalkCount v₀ n T = 0 := by
  rw [cycleWalkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro X _ hX; exact hsum (hX.2.2 ▸ sum_jumpCount X)

/-- If `∑_{i,j} T_{ij} ≠ n`, then `pathWalkCount v₀ F n T = 0`. -/
theorem pathWalkCount_eq_zero_of_sum_ne (v₀ F : V) (n : ℕ) (T : Matrix V V ℕ)
    (hsum : ∑ i : V, ∑ j : V, T i j ≠ n) : pathWalkCount v₀ F n T = 0 := by
  rw [pathWalkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro X _ hX; exact hsum (hX.2.2 ▸ sum_jumpCount X)

/-- Path weight of `tiltedMatrix P s` along `X` expressed via `jumpCount X`:
`∏_{ℓ < n} (Π_s)_{X_ℓ, X_{ℓ+1}} = ∏_{i,j} (Π_{ij}^{T_{ij}} exp(s_{ij} T_{ij}))`. -/
theorem prod_tiltedMatrix_eq_prod_jumpCount (P s : Matrix V V ℝ) {n : ℕ} (X : Fin (n + 1) → V) :
    (∏ ℓ : Fin n, tiltedMatrix P s (X ℓ.castSucc) (X ℓ.succ)) =
      ∏ i : V, ∏ j : V, (P i j ^ jumpCount X i j * Real.exp (s i j * (jumpCount X i j : ℝ))) := by
  rw [(Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ ×ˢ Finset.univ : Finset (V × V)))
    (g := fun ℓ : Fin n ↦ (X ℓ.castSucc, X ℓ.succ))
    (fun _ _ ↦ Finset.mem_univ _) _).symm, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hconst : (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ (X ℓ.castSucc, X ℓ.succ) = (i, j)),
      tiltedMatrix P s (X ℓ.castSucc) (X ℓ.succ)) =
      ∏ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ X ℓ.castSucc = i ∧ X ℓ.succ = j),
        tiltedMatrix P s i j :=
    Finset.prod_congr (by ext ℓ; simp [Prod.mk.injEq]) fun ℓ hℓ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ; rw [hℓ.1, hℓ.2]
  rw [hconst, Finset.prod_const, jumpCount_apply, tiltedMatrix_apply, mul_pow,
    ← Real.exp_nat_mul, mul_comm (s i j)]

/-- Change-of-variables expansion of `Z_{N,n}(s)` (for `p₀ = δ_{·, v₀}`) indexed by achievable
jump count matrices `jumpCount X`. -/
theorem trajMGF_dirac_eq_sum_jumpCount (v₀ : V) (P s : Matrix V V ℝ) (n : ℕ) :
    trajMGF (fun i ↦ if i = v₀ then 1 else 0) P s n =
      ∑ T ∈ Finset.univ.image (fun X : Fin (n + 1) → V ↦ jumpCount X),
        (walkCount v₀ n T : ℝ) *
          ∏ i : V, ∏ j : V, (P i j ^ T i j * Real.exp (s i j * (T i j : ℝ))) := by
  rw [trajMGF_eq_sum_pathProb_tilted]
  have h0 : (∑ X : Fin (n + 1) → V,
      pathProb (fun i ↦ if i = v₀ then 1 else 0) (tiltedMatrix P s) X) =
      ∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → V ↦ X 0 = v₀),
        ∏ ℓ : Fin n, tiltedMatrix P s (X ℓ.castSucc) (X ℓ.succ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [pathProb_def]; split_ifs with hX0 <;> simp
  rw [h0, ← Finset.sum_fiberwise_of_maps_to
    (g := fun X : Fin (n + 1) → V ↦ jumpCount X)
    (t := Finset.univ.image (fun X : Fin (n + 1) → V ↦ jumpCount X))
    (fun X _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ X))]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hconst : (∑ X ∈ (Finset.univ.filter fun X : Fin (n + 1) → V ↦ X 0 = v₀).filter
      (fun X : Fin (n + 1) → V ↦ jumpCount X = T),
        ∏ ℓ : Fin n, tiltedMatrix P s (X ℓ.castSucc) (X ℓ.succ)) =
      ∑ _X ∈ Finset.univ.filter (fun X : Fin (n + 1) → V ↦ X 0 = v₀ ∧ jumpCount X = T),
        ∏ i : V, ∏ j : V, (P i j ^ T i j * Real.exp (s i j * (T i j : ℝ))) := by
    refine Finset.sum_congr (by ext X; simp) fun X hX ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
    rw [prod_tiltedMatrix_eq_prod_jumpCount, hX.2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, walkCount_def]

/-- Change-of-variables expansion of `Z_{N,n}(s)` over the bounded box `{0, ..., n}^{V × V}`
with the total-jump Kronecker delta `δ_{∑_{ij} T_{ij}, n}`. -/
theorem trajMGF_dirac_eq_sum_box (v₀ : V) (P s : Matrix V V ℝ) (n : ℕ) :
    trajMGF (fun i ↦ if i = v₀ then 1 else 0) P s n =
      ∑ T ∈ Fintype.piFinset (fun _ : V ↦ Fintype.piFinset fun _ : V ↦ Finset.range (n + 1)),
        if ∑ i : V, ∑ j : V, T i j = n then
          (walkCount v₀ n T : ℝ) *
            ∏ i : V, ∏ j : V, (P i j ^ T i j * Real.exp (s i j * (T i j : ℝ)))
        else 0 := by
  rw [trajMGF_dirac_eq_sum_jumpCount]; symm
  let g : (V → V → ℕ) → ℝ := fun T ↦
    if ∑ i : V, ∑ j : V, T i j = n then
      (walkCount v₀ n (Matrix.of T) : ℝ) *
        ∏ i : V, ∏ j : V, (P i j ^ T i j * Real.exp (s i j * (T i j : ℝ)))
    else 0
  let img : Finset (V → V → ℕ) :=
    Finset.univ.image (fun X : Fin (n + 1) → V ↦ fun i j ↦ jumpCount X i j)
  let box : Finset (V → V → ℕ) :=
    Fintype.piFinset (fun _ : V ↦ Fintype.piFinset fun _ : V ↦ Finset.range (n + 1))
  have himg : img.sum g =
      (Finset.univ.image (fun X : Fin (n + 1) → V ↦ jumpCount X)).sum (fun T ↦
        (walkCount v₀ n T : ℝ) *
          ∏ i : V, ∏ j : V, (P i j ^ T i j * Real.exp (s i j * (T i j : ℝ)))) := by
    refine Finset.sum_nbij' (fun T ↦ Matrix.of T) (fun T i j ↦ T i j)
      (fun T hT ↦ ?_) (fun T hT ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun T hT ↦ ?_)
    · obtain ⟨X, -, rfl⟩ := Finset.mem_image.mp hT
      exact Finset.mem_image_of_mem _ (Finset.mem_univ X)
    · obtain ⟨X, -, rfl⟩ := Finset.mem_image.mp hT
      exact Finset.mem_image_of_mem _ (Finset.mem_univ X)
    · obtain ⟨X, -, hX⟩ := Finset.mem_image.mp hT
      have hsum : ∑ i : V, ∑ j : V, T i j = n := by rw [← hX]; exact sum_jumpCount X
      change (if ∑ i : V, ∑ j : V, T i j = n then _ else 0) = _
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hsum hne)]; rfl
  have hsub : img.sum g = box.sum g :=
    Finset.sum_subset (fun T hT ↦ by
      obtain ⟨X, -, rfl⟩ := Finset.mem_image.mp hT
      change (fun i j ↦ jumpCount X i j) ∈
        Fintype.piFinset (fun _ : V ↦ Fintype.piFinset fun _ : V ↦ Finset.range (n + 1))
      rw [Fintype.mem_piFinset]; intro i; rw [Fintype.mem_piFinset]; intro j
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact ((Finset.single_le_sum (fun j' _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' ↦ ∑ j' : V, jumpCount X i' j')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))).trans (sum_jumpCount X).le)
    (fun T _ hTnot ↦ by
      change (if ∑ i : V, ∑ j : V, T i j = n then
        (walkCount v₀ n (Matrix.of T) : ℝ) *
          ∏ i : V, ∏ j : V, (P i j ^ T i j * Real.exp (s i j * (T i j : ℝ))) else 0) = 0
      split_ifs with hsum
      · have hwc : walkCount v₀ n (Matrix.of T) = 0 := by
          rw [walkCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro X _ hX
          exact hTnot (Finset.mem_image.mpr ⟨X, Finset.mem_univ X,
            funext fun i ↦ funext fun j ↦ congrFun (congrFun hX.2 i) j⟩)
        simp [hwc]
      · rfl)
  exact hsub.symm.trans himg

end WalkCountsAndChangeOfVariables

section CountMultigraphAndLaplacian

variable {V : Type*}

/-- Directed multigraph `M_T` associated with an integer jump count matrix `T : Matrix V V ℕ`,
having `T i j` parallel directed edges from `i` to `j`. -/
@[expose] def countMultigraph (T : Matrix V V ℕ) :
    DirectedMultigraph V (Σ p : V × V, Fin (T p.1 p.2)) where
  src e := e.1.1
  tgt e := e.1.2

theorem countMultigraph_def (T : Matrix V V ℕ) :
    countMultigraph T = ⟨fun e ↦ e.1.1, fun e ↦ e.1.2⟩ := rfl

@[simp]
theorem countMultigraph_src (T : Matrix V V ℕ) (e : Σ p : V × V, Fin (T p.1 p.2)) :
    (countMultigraph T).src e = e.1.1 := rfl

@[simp]
theorem countMultigraph_tgt (T : Matrix V V ℕ) (e : Σ p : V × V, Fin (T p.1 p.2)) :
    (countMultigraph T).tgt e = e.1.2 := rfl

/-- Out-degree of vertex `u` in `countMultigraph T` equals the row sum `∑_j T_{uj}`. -/
@[simp]
theorem countMultigraph_outdeg [Fintype V] [DecidableEq V] (T : Matrix V V ℕ) (u : V) :
    (countMultigraph T).outdeg u = ∑ j : V, T u j := by
  let heqv : ↥((countMultigraph T).outEdges u) ≃ Σ j : V, Fin (T u j) :=
    { toFun := fun ⟨⟨⟨_, j⟩, m⟩, hi⟩ ↦ ⟨j, ((countMultigraph T).mem_outEdges u _).mp hi ▸ m⟩
      invFun := fun ⟨j, m⟩ ↦ ⟨⟨(u, j), m⟩, ((countMultigraph T).mem_outEdges u _).mpr rfl⟩
      left_inv := by
        rintro ⟨⟨⟨i, j⟩, m⟩, hi⟩; cases ((countMultigraph T).mem_outEdges u _).mp hi; rfl
      right_inv := fun _ ↦ rfl }
  rw [DirectedMultigraph.outdeg_def, ← Fintype.card_coe, Fintype.card_congr heqv]
  simp [Fintype.card_sigma]

/-- In-degree of vertex `v` in `countMultigraph T` equals the column sum `∑_i T_{iv}`. -/
@[simp]
theorem countMultigraph_indeg [Fintype V] [DecidableEq V] (T : Matrix V V ℕ) (v : V) :
    (countMultigraph T).indeg v = ∑ i : V, T i v := by
  let heqv : ↥((countMultigraph T).inEdges v) ≃ Σ i : V, Fin (T i v) :=
    { toFun := fun ⟨⟨⟨i, _⟩, m⟩, hj⟩ ↦ ⟨i, ((countMultigraph T).mem_inEdges v _).mp hj ▸ m⟩
      invFun := fun ⟨i, m⟩ ↦ ⟨⟨(i, v), m⟩, ((countMultigraph T).mem_inEdges v _).mpr rfl⟩
      left_inv := by
        rintro ⟨⟨⟨i, j⟩, m⟩, hj⟩; cases ((countMultigraph T).mem_inEdges v _).mp hj; rfl
      right_inv := fun _ ↦ rfl }
  rw [DirectedMultigraph.indeg_def, ← Fintype.card_coe, Fintype.card_congr heqv]
  simp [Fintype.card_sigma]

private theorem card_inEdges_filter_src [Fintype V] [DecidableEq V]
    (T : Matrix V V ℕ) (u v : V) :
    (((countMultigraph T).inEdges v).filter
      (fun e ↦ (countMultigraph T).src e = u)).card = T u v := by
  let heqv : ↥(((countMultigraph T).inEdges v).filter
        (fun e ↦ (countMultigraph T).src e = u)) ≃ Fin (T u v) :=
    { toFun := fun ⟨⟨⟨i, j⟩, m⟩, he⟩ ↦
        have h := Finset.mem_filter.mp he
        h.2 ▸ ((countMultigraph T).mem_inEdges v _).mp h.1 ▸ m
      invFun := fun m ↦ ⟨⟨(u, v), m⟩, Finset.mem_filter.mpr
        ⟨((countMultigraph T).mem_inEdges v _).mpr rfl, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨⟨i, j⟩, m⟩, he⟩; have h := Finset.mem_filter.mp he
        cases ((countMultigraph T).mem_inEdges v _).mp h.1; cases h.2; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_fin]

/-- Incoming Laplacian matrix `L = D_{in} - T` of `countMultigraph T`:
`L_{uv} = δ_{uv} ∑_k T_{kv} - T_{uv}`. -/
theorem countMultigraph_inLaplacianMatrix_apply [Fintype V] [DecidableEq V]
    (T : Matrix V V ℕ) (u v : V) :
    (countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ)) u v =
      (if u = v then ∑ k : V, (T k v : ℤ) else 0) - (T u v : ℤ) := by
  rw [DirectedMultigraph.inLaplacianMatrix_apply]
  have h1 : (∑ _e ∈ (countMultigraph T).inEdges v, (1 : ℤ)) =
      (((countMultigraph T).indeg v : ℕ) : ℤ) := by simp [DirectedMultigraph.indeg_def]
  have h2 : (∑ _e ∈ ((countMultigraph T).inEdges v).filter
        (fun e ↦ (countMultigraph T).src e = u), (1 : ℤ)) = (T u v : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_inEdges_filter_src]
  rw [h1, h2, countMultigraph_indeg, Nat.cast_sum]

/-- Adding a single directed closing edge `F → v₀` to a jump count matrix `T`. -/
@[expose] def addClosingEdge [DecidableEq V] (T : Matrix V V ℕ) (F v₀ : V) : Matrix V V ℕ :=
  Matrix.of fun i j ↦ T i j + if i = F ∧ j = v₀ then 1 else 0

theorem addClosingEdge_def [DecidableEq V] (T : Matrix V V ℕ) (F v₀ : V) :
    addClosingEdge T F v₀ = Matrix.of fun i j ↦ T i j + if i = F ∧ j = v₀ then 1 else 0 := rfl

@[simp]
theorem addClosingEdge_apply [DecidableEq V] (T : Matrix V V ℕ) (F v₀ i j : V) :
    addClosingEdge T F v₀ i j = T i j + if i = F ∧ j = v₀ then 1 else 0 := rfl

/-- Removing row `v₀` and column `v₀` from the incoming Laplacian `L = D_{in} - T` is invariant
under adding a closing edge `F → v₀`. -/
theorem inLaplacianMatrix_submatrix_addClosingEdge [Fintype V] [DecidableEq V]
    (T : Matrix V V ℕ) (F v₀ : V) :
    ((countMultigraph (addClosingEdge T F v₀)).inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ v₀} ↦ x.1) (fun x : {v : V // v ≠ v₀} ↦ x.1) =
      ((countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ v₀} ↦ x.1) (fun x : {v : V // v ≠ v₀} ↦ x.1) := by
  ext ⟨u, _⟩ ⟨v, hv⟩; simp only [Matrix.submatrix_apply]
  rw [countMultigraph_inLaplacianMatrix_apply, countMultigraph_inLaplacianMatrix_apply]
  simp [addClosingEdge_apply, hv]

/-- In any balanced directed multigraph with positive out-degrees, the number of `r`-rooted
in-arborescences equals the `(r, r)`-deleted principal minor of `inLaplacianMatrix (fun _ ↦ 1)`. -/
theorem card_inArborescence_eq_det_submatrix_inLaplacianMatrix
    {E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (hbal : G.IsBalanced) (hpos : ∀ u : V, 0 < G.outdeg u) (r : V) :
    ((@Finset.filter _ (G.IsInArborescence r) (Classical.decPred _) Finset.univ).card : ℤ) =
      ((G.inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ r} ↦ x.1) (fun x : {v : V // v ≠ r} ↦ x.1)).det := by
  have hbal_rev : G.reverse.IsBalanced := fun u ↦ by
    rw [DirectedMultigraph.indeg_reverse, DirectedMultigraph.outdeg_reverse]; exact (hbal u).symm
  have hpos_rev : ∀ u : V, 0 < G.reverse.outdeg u := fun u ↦ by
    rw [DirectedMultigraph.outdeg_reverse, hbal u]; exact hpos u
  have heqv : {σ : Equiv.Perm E // G.IsEulerianCycle σ} ≃
      {σ : Equiv.Perm E // G.reverse.IsEulerianCycle σ} :=
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ⁻¹, ⟨(Equiv.Perm.orbitCount_inv σ).trans hσ.1, fun e ↦ by
        simpa [DirectedMultigraph.reverse_src, DirectedMultigraph.reverse_tgt] using
          (hσ.2 (σ⁻¹ e)).symm⟩⟩
      invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ⁻¹, ⟨(Equiv.Perm.orbitCount_inv σ).trans hσ.1, fun e ↦ by
        simpa [DirectedMultigraph.reverse_src, DirectedMultigraph.reverse_tgt] using
          (hσ.2 (σ⁻¹ e)).symm⟩⟩
      left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (inv_inv σ)
      right_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (inv_inv σ) }
  have hcard_eq : Fintype.card {σ : Equiv.Perm E // G.IsEulerianCycle σ} =
      Fintype.card {σ : Equiv.Perm E // G.reverse.IsEulerianCycle σ} := Fintype.card_congr heqv
  rw [G.card_eulerianCycle hbal hpos r,
    G.reverse.card_eulerianCycle hbal_rev hpos_rev r] at hcard_eq
  have hprod_eq : (∏ u : V, (G.reverse.outdeg u - 1).factorial) =
      ∏ u : V, (G.outdeg u - 1).factorial :=
    Finset.prod_congr rfl fun u _ ↦ by rw [DirectedMultigraph.outdeg_reverse, hbal u]
  rw [hprod_eq] at hcard_eq
  have harb_eq : (@Finset.filter _ (G.IsInArborescence r) (Classical.decPred _) Finset.univ).card =
      (@Finset.filter _ (G.reverse.IsInArborescence r) (Classical.decPred _) Finset.univ).card :=
    Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun u _ ↦ Nat.factorial_pos _) hcard_eq
  have hout_eq : (@Finset.filter _ (G.reverse.IsInArborescence r)
        (Classical.decPred _) Finset.univ).card =
      (@Finset.filter _ (G.IsOutArborescence r) (Classical.decPred _) Finset.univ).card := by
    congr 1; ext A; simp [DirectedMultigraph.isOutArborescence_iff_reverse]
  rw [harb_eq, hout_eq, ← G.outArborescenceWeightSum_one r,
    G.det_submatrix_inLaplacianMatrix_eq_outArborescenceWeightSum]

/-- Multigraph `M̃_T` obtained from `countMultigraph T` by adjoining one closing edge `F → v₀`. -/
@[expose] def closingMultigraph (T : Matrix V V ℕ) (F v₀ : V) :
    DirectedMultigraph V (Option (Σ p : V × V, Fin (T p.1 p.2))) where
  src e := Option.elim e F (fun x ↦ x.1.1)
  tgt e := Option.elim e v₀ (fun x ↦ x.1.2)

private def closingEdgeEquiv [DecidableEq V] (T : Matrix V V ℕ) (F v₀ : V) :
    Option (Σ p : V × V, Fin (T p.1 p.2)) ≃
      Σ p : V × V, Fin (addClosingEdge T F v₀ p.1 p.2) where
  toFun
    | none => ⟨(F, v₀), ⟨T F v₀, by simp⟩⟩
    | some ⟨(i, j), m⟩ => ⟨(i, j), ⟨m.1, by simp only [addClosingEdge_apply]; omega⟩⟩
  invFun
    | ⟨(i, j), m⟩ => if h : m.1 < T i j then some ⟨(i, j), ⟨m.1, h⟩⟩ else none
  left_inv | none => by simp | some ⟨(i, j), m⟩ => by simp [m.2]
  right_inv
    | ⟨(i, j), m⟩ => by
      by_cases h : m.1 < T i j
      · simp only [h, ↓reduceDIte]
      · have hm : m.1 < T i j + if i = F ∧ j = v₀ then 1 else 0 := m.2
        have hFV : i = F ∧ j = v₀ := by
          by_contra hnot; simp only [hnot, ↓reduceIte, add_zero] at hm; exact h hm
        rcases hFV with ⟨rfl, rfl⟩
        have heq : m.1 = T i j := by simp at hm; omega
        simp only [h, ↓reduceDIte]; exact Sigma.ext rfl (heq_of_eq (Fin.ext heq.symm))

private theorem closingEdgeEquiv_src [DecidableEq V] (T : Matrix V V ℕ) (F v₀ : V)
    (e : Option (Σ p : V × V, Fin (T p.1 p.2))) :
    (countMultigraph (addClosingEdge T F v₀)).src (closingEdgeEquiv T F v₀ e) =
      (closingMultigraph T F v₀).src e := by cases e <;> rfl

private theorem closingEdgeEquiv_tgt [DecidableEq V] (T : Matrix V V ℕ) (F v₀ : V)
    (e : Option (Σ p : V × V, Fin (T p.1 p.2))) :
    (countMultigraph (addClosingEdge T F v₀)).tgt (closingEdgeEquiv T F v₀ e) =
      (closingMultigraph T F v₀).tgt e := by cases e <;> rfl

@[simp]
theorem closingMultigraph_outdeg [Fintype V] [DecidableEq V] (T : Matrix V V ℕ) (F v₀ u : V) :
    (closingMultigraph T F v₀).outdeg u = (∑ j : V, T u j) + (if u = F then 1 else 0) := by
  have heqv := Equiv.subtypeEquiv (closingEdgeEquiv T F v₀) (fun e ↦ by
    simp only [DirectedMultigraph.mem_outEdges, closingEdgeEquiv_src] :
      ∀ e, e ∈ (closingMultigraph T F v₀).outEdges u ↔
        closingEdgeEquiv T F v₀ e ∈ (countMultigraph (addClosingEdge T F v₀)).outEdges u)
  rw [DirectedMultigraph.outdeg_def, ← Fintype.card_coe, Fintype.card_congr heqv,
    Fintype.card_coe, ← DirectedMultigraph.outdeg_def, countMultigraph_outdeg]
  simp only [addClosingEdge_apply, Finset.sum_add_distrib]
  congr 1; by_cases hu : u = F <;> simp [hu]

@[simp]
theorem closingMultigraph_indeg [Fintype V] [DecidableEq V] (T : Matrix V V ℕ) (F v₀ v : V) :
    (closingMultigraph T F v₀).indeg v = (∑ i : V, T i v) + (if v = v₀ then 1 else 0) := by
  have heqv := Equiv.subtypeEquiv (closingEdgeEquiv T F v₀) (fun e ↦ by
    simp only [DirectedMultigraph.mem_inEdges, closingEdgeEquiv_tgt] :
      ∀ e, e ∈ (closingMultigraph T F v₀).inEdges v ↔
        closingEdgeEquiv T F v₀ e ∈ (countMultigraph (addClosingEdge T F v₀)).inEdges v)
  rw [DirectedMultigraph.indeg_def, ← Fintype.card_coe, Fintype.card_congr heqv,
    Fintype.card_coe, ← DirectedMultigraph.indeg_def, countMultigraph_indeg]
  simp only [addClosingEdge_apply, Finset.sum_add_distrib]
  congr 1; by_cases hv : v = v₀ <;> simp [hv]

/-- Number of `v₀`-rooted in-arborescences of `closingMultigraph T F v₀` equals the `(v₀, v₀)`
deleted principal minor of `(countMultigraph T).inLaplacianMatrix (fun _ ↦ 1)`. -/
theorem card_inArborescence_closingMultigraph [Fintype V] [DecidableEq V]
    (T : Matrix V V ℕ) (F v₀ : V) (hbal : (closingMultigraph T F v₀).IsBalanced)
    (hpos : ∀ u : V, 0 < (closingMultigraph T F v₀).outdeg u) :
    ((@Finset.filter _ ((closingMultigraph T F v₀).IsInArborescence v₀)
        (Classical.decPred _) Finset.univ).card : ℤ) =
      ((countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ)) |>.submatrix
        (fun x : {v : V // v ≠ v₀} ↦ x.1) (fun x : {v : V // v ≠ v₀} ↦ x.1)).det := by
  rw [card_inArborescence_eq_det_submatrix_inLaplacianMatrix
    (closingMultigraph T F v₀) hbal hpos v₀]
  have hmat : ((closingMultigraph T F v₀).inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ v₀} ↦ x.1) (fun x : {v : V // v ≠ v₀} ↦ x.1) =
      ((countMultigraph (addClosingEdge T F v₀)).inLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : V // v ≠ v₀} ↦ x.1) (fun x : {v : V // v ≠ v₀} ↦ x.1) := by
    ext ⟨u, _⟩ ⟨v, _⟩
    simp only [Matrix.submatrix_apply, DirectedMultigraph.inLaplacianMatrix_apply,
      Finset.sum_const, nsmul_eq_mul, mul_one, ← DirectedMultigraph.indeg_def]
    congr 1
    · by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, Nat.cast_inj]
        rw [closingMultigraph_indeg, countMultigraph_indeg]
        simp only [addClosingEdge_apply, Finset.sum_add_distrib]
        congr 1; by_cases hu : u = v₀ <;> simp [hu]
      · simp [huv]
    · norm_cast
      let heqv : ↥(((closingMultigraph T F v₀).inEdges v).filter
              (fun e ↦ (closingMultigraph T F v₀).src e = u)) ≃
            ↥(((countMultigraph (addClosingEdge T F v₀)).inEdges v).filter
              (fun e ↦ (countMultigraph (addClosingEdge T F v₀)).src e = u)) :=
        Equiv.subtypeEquiv (closingEdgeEquiv T F v₀) fun e ↦ by
          simp only [Finset.mem_filter, DirectedMultigraph.mem_inEdges,
            closingEdgeEquiv_tgt, closingEdgeEquiv_src]
      rw [← Fintype.card_coe, ← Fintype.card_coe, Fintype.card_congr heqv]
  rw [hmat, inLaplacianMatrix_submatrix_addClosingEdge]

end CountMultigraphAndLaplacian

end

end Papers.arxiv_2201_00582
