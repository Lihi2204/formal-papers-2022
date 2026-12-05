module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Hessert and Sudipta Mallik,
   "The Inverse of the Incidence Matrix of a Unicyclic Graph", arXiv:2201.02580 (v1),
   https://arxiv.org/abs/2201.02580. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.InformationTheory.Coding.GraphIncidence
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Preliminaries on Incidence Matrices, Distance-Sign Matrices, and Pseudoinverses

This module formalizes Section 1 (Introduction and Preliminaries) of Ryan Hessert and Sudipta
Mallik, *"The Inverse of the Incidence Matrix of a Unicyclic Graph"*
(`arXiv:2201.02580v1`, `main.tex` lines 62–109), using canonical
`SimpleGraph.edgeIncMatrix`, `SimpleGraph.edgeDist`, `Matrix.IsMoorePenroseInverse`, and
`Matrix.pinv`, together with the distance-sign matrix `distSignMatrix` and edge-to-edge distance
`edgeEdgeDist`.

## Main declarations

- `Papers.arxiv_2201_02580.edgeIncMatrix_eq_incMatrix_submatrix`,
  `Papers.arxiv_2201_02580.mul_edgeIncMatrix_apply`,
  `Papers.arxiv_2201_02580.vecMul_edgeIncMatrix_apply_of_eq`,
  `Papers.arxiv_2201_02580.conjTranspose_edgeIncMatrix_mulVec_apply`,
  `Papers.arxiv_2201_02580.edgeIncMatrix_mul_apply`:
  algebraic multiplication identities for `SimpleGraph.edgeIncMatrix` and its link to
  `SimpleGraph.incMatrix`.
- `Papers.arxiv_2201_02580.distSignMatrix`, `Papers.arxiv_2201_02580.distSignMatrix_def`,
  `Papers.arxiv_2201_02580.distSignMatrix_apply`,
  `Papers.arxiv_2201_02580.distSignMatrix_isHermitian`,
  `Papers.arxiv_2201_02580.distSignMatrix_apply_of_isBipartite`,
  `Papers.arxiv_2201_02580.distSignMatrix_mul_self_of_isBipartite`:
  the `|V| × |V|` distance-sign matrix `[(-1)^{d(i, j)}]` and its bipartite properties.
- `Papers.arxiv_2201_02580.edgeDist_le_left`, `Papers.arxiv_2201_02580.edgeDist_le_right`,
  `Papers.arxiv_2201_02580.edgeDist_le_of_mem`, `Papers.arxiv_2201_02580.edgeEdgeDist`,
  `Papers.arxiv_2201_02580.edgeEdgeDist_def`, `Papers.arxiv_2201_02580.edgeEdgeDist_mk`,
  `Papers.arxiv_2201_02580.edgeEdgeDist_comm`, `Papers.arxiv_2201_02580.edgeEdgeDist_self`:
  vertex-edge distance bounds on `SimpleGraph.edgeDist` and edge-edge distance `edgeEdgeDist`.
- `Papers.arxiv_2201_02580.distSignMatrix_mul_edgeIncMatrix_eq_zero`:
  bipartite annihilation `[(-1)^{d(i, j)}] M = 0`.
- `Papers.arxiv_2201_02580.vecMul_injective_edgeIncMatrix_of_not_isBipartite`,
  `Papers.arxiv_2201_02580.edgeIncMatrix_mul_pinv_of_not_isBipartite`,
  `Papers.arxiv_2201_02580.edgeIncMatrix_mul_pinv_of_isBipartite`:
  `M * M⁺` formulas for connected non-bipartite and bipartite graphs.
- `Papers.arxiv_2201_02580.isUnit_edgeIncMatrix_reindex_iff_not_isBipartite`,
  `Papers.arxiv_2201_02580.exists_mul_eq_one_edgeIncMatrix_iff_not_isBipartite`:
  invertibility of the unicyclic incidence matrix if and only if the graph is non-bipartite.

## Source correspondence

- `main.tex` (Section 1, lines 62–109):
  - : `Papers.arxiv_2201_02580.distSignMatrix_mul_edgeIncMatrix_eq_zero`.
  - : `Papers.arxiv_2201_02580.edgeIncMatrix_mul_pinv_of_not_isBipartite` (part a)
    and `Papers.arxiv_2201_02580.edgeIncMatrix_mul_pinv_of_isBipartite` (part b).
  - Unnumbered invertibility observation (lines 91–93):
    `Papers.arxiv_2201_02580.isUnit_edgeIncMatrix_reindex_iff_not_isBipartite` and
    `Papers.arxiv_2201_02580.exists_mul_eq_one_edgeIncMatrix_iff_not_isBipartite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02580

open SimpleGraph
open scoped Matrix

/-! ### 1. Vertex-Edge Incidence Matrix Algebra -/

section EdgeIncMatrixAlgebra

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- `G.edgeIncMatrix R` coincides with the column restriction of Mathlib's `G.incMatrix R`
to `G.edgeFinset`. -/
theorem edgeIncMatrix_eq_incMatrix_submatrix (R : Type*) [Semiring R] :
    G.edgeIncMatrix R = (G.incMatrix R).submatrix id Subtype.val := by
  ext v e
  rw [edgeIncMatrix_apply, Matrix.submatrix_apply, id_eq, incMatrix_apply']
  have he : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
  have hiff : e.1 ∈ G.incidenceSet v ↔ v ∈ e.1 :=
    G.edge_mem_incidenceSet_iff (e := ⟨e.1, he⟩)
  exact if_congr hiff.symm rfl rfl

private lemma sum_ite_mem_pair {R : Type*} [AddCommMonoid R]
    {r s : V} (hne : r ≠ s) (f : V → R) :
    (∑ v : V, if v ∈ s(r, s) then f v else 0) = f r + f s := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hrs : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ s⟩
  rw [Finset.sum_eq_single s
    (fun v hv hvs ↦ by simp [Finset.ne_of_mem_erase hv, hvs])
    (fun hs ↦ (hs hrs).elim)]
  simp

omit [DecidableEq V] in
private lemma ne_of_edgeFinset_eq_mk {e : G.edgeFinset} {r s : V} (he : e.1 = s(r, s)) :
    r ≠ s := by
  have hadj : G.Adj r s := by
    have hmem : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
    rwa [he, mem_edgeSet] at hmem
  exact hadj.ne

/-- Right-multiplying a matrix `A` by `G.edgeIncMatrix R` evaluates at `(i, e)` for an edge `e`
with `e.1 = s(r, s)` to `A i r + A i s`. -/
theorem mul_edgeIncMatrix_apply {m R : Type*} [Semiring R]
    (A : Matrix m V R) (i : m) {e : G.edgeFinset} {r s : V} (he : e.1 = s(r, s)) :
    (A * G.edgeIncMatrix R) i e = A i r + A i s := by
  simp only [Matrix.mul_apply, edgeIncMatrix_apply, he, mul_ite, mul_one, mul_zero]
  exact sum_ite_mem_pair (ne_of_edgeFinset_eq_mk he) (fun v ↦ A i v)

/-- Multiplying a row vector `y` on the right by `G.edgeIncMatrix R` evaluates at an edge `e`
with `e.1 = s(r, s)` to `y r + y s`. -/
theorem vecMul_edgeIncMatrix_apply_of_eq {R : Type*} [Semiring R]
    (y : V → R) {e : G.edgeFinset} {r s : V} (he : e.1 = s(r, s)) :
    (y ᵥ* G.edgeIncMatrix R) e = y r + y s := by
  simp only [Matrix.vecMul, dotProduct, edgeIncMatrix_apply, he, mul_ite, mul_one, mul_zero]
  exact sum_ite_mem_pair (ne_of_edgeFinset_eq_mk he) y

/-- Multiplying `(G.edgeIncMatrix R)ᴴ` on the right by a column vector `y` evaluates at an edge
`e` with `e.1 = s(r, s)` to `y r + y s`. -/
theorem conjTranspose_edgeIncMatrix_mulVec_apply {R : Type*} [Semiring R]
    [StarRing R] (y : V → R) {e : G.edgeFinset} {r s : V} (he : e.1 = s(r, s)) :
    ((G.edgeIncMatrix R)ᴴ *ᵥ y) e = y r + y s := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, edgeIncMatrix_apply, he]
  have hsum : (∑ v : V, star (if v ∈ s(r, s) then (1 : R) else 0) * y v) =
      ∑ v : V, if v ∈ s(r, s) then y v else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  exact sum_ite_mem_pair (ne_of_edgeFinset_eq_mk he) y

/-- Left-multiplying `B` by `G.edgeIncMatrix R` sums the rows of `B` over edges incident to
the vertex `v`. -/
theorem edgeIncMatrix_mul_apply {n R : Type*} [Semiring R]
    (B : Matrix G.edgeFinset n R) (v : V) (x : n) :
    (G.edgeIncMatrix R * B) v x = ∑ e : G.edgeFinset, if v ∈ e.1 then B e x else 0 := by
  simp [Matrix.mul_apply, edgeIncMatrix_apply]

end EdgeIncMatrixAlgebra

/-! ### 2. Distance-Sign Matrix -/

section DistSignMatrix

variable {V : Type*} (G : SimpleGraph V)

/-- The distance-sign matrix of `G`, whose `(i, j)`-entry is `(-1 : ℝ) ^ G.dist i j`. -/
noncomputable def distSignMatrix : Matrix V V ℝ :=
  Matrix.of fun i j ↦ (-1 : ℝ) ^ G.dist i j

/-- Definitional unfolding of `distSignMatrix`. -/
theorem distSignMatrix_def :
    distSignMatrix G = Matrix.of fun i j ↦ (-1 : ℝ) ^ G.dist i j := by
  unfold distSignMatrix
  rfl

/-- Entrywise evaluation of `distSignMatrix`. -/
@[simp, grind =]
theorem distSignMatrix_apply (i j : V) :
    distSignMatrix G i j = (-1 : ℝ) ^ G.dist i j := by
  unfold distSignMatrix
  rfl

/-- The distance-sign matrix `distSignMatrix G` is Hermitian (symmetric over `ℝ`). -/
theorem distSignMatrix_isHermitian : (distSignMatrix G).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp [dist_comm]

/-- On a connected graph with a `Bool`-coloring `c`, the `(i, j)`-entry of `distSignMatrix G`
equals `1` if `c i = c j` and `-1` otherwise. -/
theorem distSignMatrix_apply_of_isBipartite {G : SimpleGraph V} (hConn : G.Connected)
    (c : G.Coloring Bool) (i j : V) :
    distSignMatrix G i j = if c i = c j then 1 else -1 := by
  obtain ⟨p, hp⟩ := hConn.exists_walk_length_eq_dist i j
  have heven : Even (G.dist i j) ↔ c i = c j := by
    rw [← hp, c.even_length_iff_congr p]
    cases c i <;> cases c j <;> simp
  rw [distSignMatrix_apply, neg_one_pow_eq_ite]
  exact if_congr heven rfl rfl

/-- On a finite connected bipartite graph `G`, `distSignMatrix G` satisfies
`S * S = |V| • S`. -/
theorem distSignMatrix_mul_self_of_isBipartite {G : SimpleGraph V} [Fintype V]
    (hConn : G.Connected) (hBip : G.IsBipartite) :
    distSignMatrix G * distSignMatrix G = (Fintype.card V : ℝ) • distSignMatrix G := by
  obtain ⟨c₂⟩ := hBip
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c₂
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ k : V,
      distSignMatrix G i k * distSignMatrix G k j = distSignMatrix G i j := by
    intro k
    rw [distSignMatrix_apply_of_isBipartite hConn c i k,
      distSignMatrix_apply_of_isBipartite hConn c k j,
      distSignMatrix_apply_of_isBipartite hConn c i j]
    cases c i <;> cases c j <;> cases c k <;> norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end DistSignMatrix

/-! ### 3. Vertex-Edge and Edge-Edge Distances -/

section EdgeDistances

variable {V : Type*} (G : SimpleGraph V)

/-- The vertex-edge distance `G.edgeDist j s(r, s)` is at most `G.dist j r`. -/
theorem edgeDist_le_left (r s j : V) : G.edgeDist j s(r, s) ≤ G.dist j r :=
  min_le_left _ _

/-- The vertex-edge distance `G.edgeDist j s(r, s)` is at most `G.dist j s`. -/
theorem edgeDist_le_right (r s j : V) : G.edgeDist j s(r, s) ≤ G.dist j s :=
  min_le_right _ _

/-- If `v ∈ e`, then `G.edgeDist j e ≤ G.dist j v`. -/
theorem edgeDist_le_of_mem {e : Sym2 V} {v j : V} (hv : v ∈ e) :
    G.edgeDist j e ≤ G.dist j v := by
  induction e using Sym2.ind with
  | _ r s =>
    rcases Sym2.mem_iff.mp hv with hvr | hvs
    · simp [hvr]
    · simp [hvs]

/-- Distance in `G` between two unordered vertex pairs `e₁, e₂ : Sym2 V`, defined as the minimum
of `G.edgeDist · e₁` over the two endpoints of `e₂`. -/
noncomputable def edgeEdgeDist (e₁ e₂ : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ min (G.edgeDist u e₁) (G.edgeDist v e₁), fun _ _ ↦ min_comm _ _⟩ e₂

/-- Definitional unfolding of `edgeEdgeDist`. -/
theorem edgeEdgeDist_def (e₁ e₂ : Sym2 V) :
    edgeEdgeDist G e₁ e₂ =
      Sym2.lift ⟨fun u v ↦ min (G.edgeDist u e₁) (G.edgeDist v e₁), fun _ _ ↦ min_comm _ _⟩ e₂ := by
  unfold edgeEdgeDist
  rfl

/-- Evaluation of `edgeEdgeDist` on `s(u, v)` in the second argument. -/
@[simp, grind =]
theorem edgeEdgeDist_mk (e₁ : Sym2 V) (u v : V) :
    edgeEdgeDist G e₁ s(u, v) = min (G.edgeDist u e₁) (G.edgeDist v e₁) := by
  unfold edgeEdgeDist
  rfl

/-- Symmetry of `edgeEdgeDist`. -/
theorem edgeEdgeDist_comm (e₁ e₂ : Sym2 V) :
    edgeEdgeDist G e₁ e₂ = edgeEdgeDist G e₂ e₁ := by
  induction e₁ using Sym2.ind with
  | _ r s =>
    induction e₂ using Sym2.ind with
    | _ u v =>
      simp only [edgeEdgeDist_mk, edgeDist_mk]
      rw [G.dist_comm (u := u) (v := r), G.dist_comm (u := u) (v := s),
        G.dist_comm (u := v) (v := r), G.dist_comm (u := v) (v := s)]
      omega

/-- Every pair `e : Sym2 V` has edge-to-edge distance `0` from itself. -/
@[simp]
theorem edgeEdgeDist_self (e : Sym2 V) : edgeEdgeDist G e e = 0 := by
  induction e using Sym2.ind with
  | _ r s => simp

end EdgeDistances

/-! ### 4. Annihilation, Moore–Penrose Range Projector, and Invertibility -/

section IncidencePseudoinverse

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma eq_neg_one_pow_mul_of_walk {y : V → ℝ}
    (hy : ∀ {r s : V}, G.Adj r s → y r + y s = 0) {u v : V} (p : G.Walk u v) :
    y v = (-1 : ℝ) ^ p.length * y u := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hab : y b = -y a := by linarith [hy hadj]
    rw [ih, hab, Walk.length_cons, pow_succ]
    ring

/-- For any connected bipartite graph `G`, multiplying the distance-sign matrix on the right by
the vertex-edge incidence matrix gives the zero matrix:
`distSignMatrix G * G.edgeIncMatrix ℝ = 0`. -/
theorem distSignMatrix_mul_edgeIncMatrix_eq_zero
    (hConn : G.Connected) (hBip : G.IsBipartite) :
    distSignMatrix G * G.edgeIncMatrix ℝ = 0 := by
  obtain ⟨c₂⟩ := hBip
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c₂
  ext i e
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ r s =>
    have hadj : G.Adj r s := by simpa using G.mem_edgeFinset.mp he
    rw [Matrix.zero_apply, mul_edgeIncMatrix_apply _ i (r := r) (s := s) rfl,
      distSignMatrix_apply_of_isBipartite hConn c i r,
      distSignMatrix_apply_of_isBipartite hConn c i s]
    have hne : c r ≠ c s := c.valid hadj
    cases hci : c i <;> cases hcr : c r <;> cases hcs : c s <;> simp_all

/-- For a connected non-bipartite graph `G`, left multiplication `y ↦ y ᵥ* G.edgeIncMatrix ℝ`
is injective (equivalently, the rows of `G.edgeIncMatrix ℝ` are linearly independent). -/
theorem vecMul_injective_edgeIncMatrix_of_not_isBipartite
    (hConn : G.Connected) (hnb : ¬G.IsBipartite) :
    Function.Injective (G.edgeIncMatrix ℝ).vecMul := by
  intro y₁ y₂ heq
  change y₁ ᵥ* G.edgeIncMatrix ℝ = y₂ ᵥ* G.edgeIncMatrix ℝ at heq
  have hzero : (y₁ - y₂) ᵥ* G.edgeIncMatrix ℝ = 0 := by
    rw [Matrix.sub_vecMul, heq, sub_self]
  have hy : ∀ {r s : V}, G.Adj r s → (y₁ - y₂) r + (y₁ - y₂) s = 0 := by
    intro r s hadj
    let e : G.edgeFinset := ⟨s(r, s), G.mem_edgeFinset.mpr hadj⟩
    have he0 := congrFun hzero e
    rwa [vecMul_edgeIncMatrix_apply_of_eq (y₁ - y₂) (rfl : e.1 = s(r, s)), Pi.zero_apply] at he0
  rw [isBipartite_iff_not_exists_odd_isCycle] at hnb
  push Not at hnb
  obtain ⟨u, c, _, hodd⟩ := hnb
  have hu_eq := eq_neg_one_pow_mul_of_walk hy c
  rw [hodd.neg_one_pow] at hu_eq
  have hu : (y₁ - y₂) u = 0 := by linarith
  have hdiff : y₁ - y₂ = 0 := by
    ext v
    obtain ⟨p⟩ := hConn u v
    have hv := eq_neg_one_pow_mul_of_walk hy p
    rw [hu, mul_zero] at hv
    exact hv
  exact sub_eq_zero.mp hdiff

/-- For a connected non-bipartite graph `G`, the incidence matrix `M = G.edgeIncMatrix ℝ`
satisfies `M * M.pinv = 1`. -/
theorem edgeIncMatrix_mul_pinv_of_not_isBipartite
    (hConn : G.Connected) (hnb : ¬G.IsBipartite) :
    G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ).pinv = 1 :=
  Matrix.self_mul_pinv_eq_one_of_vecMul_injective
    (vecMul_injective_edgeIncMatrix_of_not_isBipartite hConn hnb)

/-- For a connected bipartite graph `G`, the incidence matrix `M = G.edgeIncMatrix ℝ`
satisfies `M * M.pinv = 1 - (Fintype.card V : ℝ)⁻¹ • distSignMatrix G`. -/
theorem edgeIncMatrix_mul_pinv_of_isBipartite
    (hConn : G.Connected) (hBip : G.IsBipartite) :
    G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ).pinv =
      1 - ((Fintype.card V : ℝ)⁻¹) • distSignMatrix G := by
  let M : Matrix V G.edgeFinset ℝ := G.edgeIncMatrix ℝ
  let S : Matrix V V ℝ := distSignMatrix G
  let n : ℝ := Fintype.card V
  let P : Matrix V V ℝ := 1 - n⁻¹ • S
  let Q : Matrix V V ℝ := 1 - M * M.pinv
  have hne : Nonempty V := hConn.nonempty
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hSM : S * M = 0 := distSignMatrix_mul_edgeIncMatrix_eq_zero hConn hBip
  have hPM : P * (M * M.pinv) = M * M.pinv := by
    simp only [P, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ← Matrix.mul_assoc, hSM,
      smul_zero, sub_zero]
  have hMQ : Mᴴ * Q = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.conjTranspose_mul_self_mul_pinv,
      sub_self]
  have hPQ : P * Q = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    let z : V → ℝ := fun k ↦ Q k j
    have hz : ∀ {r s : V}, G.Adj r s → z r + z s = 0 := by
      intro r s hadj
      let e : G.edgeFinset := ⟨s(r, s), G.mem_edgeFinset.mpr hadj⟩
      have he0 : (Mᴴ *ᵥ z) e = 0 := by
        have hcol : (Mᴴ * Q) e j = 0 := by rw [hMQ, Matrix.zero_apply]
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, z] using hcol
      rwa [conjTranspose_edgeIncMatrix_mulVec_apply z (rfl : e.1 = s(r, s))] at he0
    have hSz : (n⁻¹ • (S * Q)) i j = z i := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      have hterm : ∀ k : V, distSignMatrix G i k * z k = z i := by
        intro k
        obtain ⟨p, hp⟩ := hConn.exists_walk_length_eq_dist i k
        have hwalk := eq_neg_one_pow_mul_of_walk hz p
        rw [hp] at hwalk
        rw [hwalk, distSignMatrix_apply]
        have hsq : (-1 : ℝ) ^ G.dist i k * (-1 : ℝ) ^ G.dist i k = 1 := by
          rw [← mul_pow]
          norm_num
        calc (-1 : ℝ) ^ G.dist i k * ((-1 : ℝ) ^ G.dist i k * z i)
            = ((-1 : ℝ) ^ G.dist i k * (-1 : ℝ) ^ G.dist i k) * z i := by ring
          _ = z i := by rw [hsq, one_mul]
      change (n⁻¹ * ∑ k : V, distSignMatrix G i k * z k) = z i
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n⁻¹ * (n * z i) = z i
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_mul, hSz]
    exact sub_self (z i)
  rw [Matrix.mul_sub, Matrix.mul_one, hPM, sub_eq_zero] at hPQ
  exact hPQ.symm

private lemma not_isBipartite_of_edgeIncMatrix_mul_eq_one
    (hConn : G.Connected) {A : Matrix G.edgeFinset V ℝ}
    (hMA : G.edgeIncMatrix ℝ * A = 1) : ¬G.IsBipartite := by
  intro hBip
  have hSM : distSignMatrix G * G.edgeIncMatrix ℝ = 0 :=
    distSignMatrix_mul_edgeIncMatrix_eq_zero hConn hBip
  have hS0 : distSignMatrix G = 0 := calc
    distSignMatrix G = distSignMatrix G * (G.edgeIncMatrix ℝ * A) := by
      rw [hMA, Matrix.mul_one]
    _ = (distSignMatrix G * G.edgeIncMatrix ℝ) * A := (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by rw [hSM, Matrix.zero_mul]
  obtain ⟨v⟩ := hConn.nonempty
  have hvv := congrFun (congrFun hS0 v) v
  simp [distSignMatrix_apply] at hvv

private lemma mul_reindex_inv_eq_one (σ : G.edgeFinset ≃ V)
    (hunit : IsUnit ((G.edgeIncMatrix ℝ).reindex (Equiv.refl V) σ)) :
    G.edgeIncMatrix ℝ *
      (((G.edgeIncMatrix ℝ).reindex (Equiv.refl V) σ)⁻¹.reindex σ.symm (Equiv.refl V)) =
      1 := by
  let M : Matrix V G.edgeFinset ℝ := G.edgeIncMatrix ℝ
  let Mσ : Matrix V V ℝ := M.reindex (Equiv.refl V) σ
  have hdet : IsUnit Mσ.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  ext i j
  rw [Matrix.mul_apply]
  have hsum : (∑ e : G.edgeFinset,
      M i e * (Mσ⁻¹.reindex σ.symm (Equiv.refl V)) e j) = ∑ k : V, Mσ i k * Mσ⁻¹ k j := by
    refine Fintype.sum_equiv σ _ _ fun e ↦ ?_
    simp [Mσ, Matrix.reindex_apply]
  rw [hsum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hdet]

/-- For a unicyclic graph `G` and any bijection `σ : G.edgeFinset ≃ V`, the reindexed square
incidence matrix `(G.edgeIncMatrix ℝ).reindex (Equiv.refl V) σ` is a unit if and only if
`G` is non-bipartite (an odd unicyclic graph). -/
theorem isUnit_edgeIncMatrix_reindex_iff_not_isBipartite
    (hG : G.IsUnicyclic) (σ : G.edgeFinset ≃ V) :
    IsUnit ((G.edgeIncMatrix ℝ).reindex (Equiv.refl V) σ) ↔ ¬G.IsBipartite := by
  let M : Matrix V G.edgeFinset ℝ := G.edgeIncMatrix ℝ
  let Mσ : Matrix V V ℝ := M.reindex (Equiv.refl V) σ
  constructor
  · intro hunit
    exact not_isBipartite_of_edgeIncMatrix_mul_eq_one hG.1
      (mul_reindex_inv_eq_one σ hunit)
  · intro hnb
    rw [← Matrix.vecMul_injective_iff_isUnit]
    intro y₁ y₂ heq
    have heq' : y₁ ᵥ* M = y₂ ᵥ* M := by
      ext e
      have hσ := congrFun heq (σ e)
      simpa [Mσ, Matrix.vecMul, dotProduct, Matrix.reindex_apply, M] using hσ
    exact vecMul_injective_edgeIncMatrix_of_not_isBipartite hG.1 hnb heq'

/-- For a unicyclic graph `G`, the vertex-edge incidence matrix `G.edgeIncMatrix ℝ` admits a
two-sided matrix inverse if and only if `G` is non-bipartite (an odd unicyclic graph). -/
theorem exists_mul_eq_one_edgeIncMatrix_iff_not_isBipartite (hG : G.IsUnicyclic) :
    (∃ A : Matrix G.edgeFinset V ℝ,
      G.edgeIncMatrix ℝ * A = 1 ∧ A * G.edgeIncMatrix ℝ = 1) ↔ ¬G.IsBipartite := by
  let M : Matrix V G.edgeFinset ℝ := G.edgeIncMatrix ℝ
  constructor
  · rintro ⟨A, hMA, _⟩
    exact not_isBipartite_of_edgeIncMatrix_mul_eq_one hG.1 hMA
  · intro hnb
    have hcard : Fintype.card G.edgeFinset = Fintype.card V := by
      rw [Fintype.card_coe, hG.2]
    let σ : G.edgeFinset ≃ V := Fintype.equivOfCardEq hcard
    have hunit : IsUnit (M.reindex (Equiv.refl V) σ) :=
      (isUnit_edgeIncMatrix_reindex_iff_not_isBipartite hG σ).mpr hnb
    have hdet : IsUnit (M.reindex (Equiv.refl V) σ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    let Mσ : Matrix V V ℝ := M.reindex (Equiv.refl V) σ
    let A : Matrix G.edgeFinset V ℝ := Mσ⁻¹.reindex σ.symm (Equiv.refl V)
    refine ⟨A, mul_reindex_inv_eq_one σ hunit, ?_⟩
    ext e₁ e₂
    rw [Matrix.mul_apply]
    have hsum : (∑ v : V, A e₁ v * M v e₂) = ∑ v : V, Mσ⁻¹ (σ e₁) v * Mσ v (σ e₂) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [Mσ, A, Matrix.reindex_apply]
    rw [hsum, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_apply, Matrix.one_apply]
    simp only [σ.injective.eq_iff]

end IncidencePseudoinverse

end Papers.arxiv_2201_02580
