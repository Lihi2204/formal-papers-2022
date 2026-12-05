module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Some Estimate for the
   Norm of an Interpolation Projector", arXiv:2205.03658, https://arxiv.org/abs/2205.03658, DOI:
   https://doi.org/10.18255/1818-1015-2022-2-92-103. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03658.Projector
public import PaperLib.Combinatorics.HadamardMatrix.Equivalence

import Mathlib.Analysis.Convex.Hull

/-!
# Section 3: The Proof Based on Hadamard Matrices (`arxiv-2205.03658`)

This module formalizes Section 3 of Mikhail Nevskii, *On Some Estimate for the Norm of an
Interpolation Projector* (`arXiv:2205.03658`):

- Circumradius–edge-length relation (Equation 8), centroid, and off-diagonal inner products of a
  regular simplex inscribed in a sphere.
- Correspondence between regular $n$-simplices inscribed in $Q_n'$ (or $Q_n$) with vertices at cube
  vertices and Hadamard matrices of order $n + 1$, together with Equation (9).
- Sum-of-squares identity for Lagrange polynomials (Equation 11), Theorem 2 (Equation 10:
  $\|P\|_{Q_n'} \le \sqrt{n + 1}$ and cube similarity on $Q_n$), and Corollary 5
  ($\theta_n \le \sqrt{n + 1}$).
- Absorption index inequalities (Equation 12), $\mu$-vertex lower bounds, $1$-vertex
  characterization of the upper bound (on general polytopes under $\|P\|_K > 1$, unconditionally
  on $Q_n$ and $Q_n'$ for $n \ge 2$, and with the $n = 1$ boundary counterexample), and invariance
  under orthogonal cube symmetries.
- Sharpness attaining $\|P\|_{Q_n'} = \sqrt{n + 1}$ for all regular simplices in $Q_3'$ and an
  explicit regular simplex in $Q_{15}'$, together with the disproof of the prose claim
  $\|P\|_{Q_1'} = \sqrt{2}$ at $n = 1$.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2205_03658

public section

open scoped BigOperators Matrix RealInnerProductSpace Kronecker

/-! ### Regular Simplices Inscribed in a Sphere (Equation 8) -/

private lemma regularSimplex_inscribed_sum_sub_eq_zero {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R d : ℝ}
    (hsphere : ∀ j, dist (s.points j) x₀ = R)
    (hreg : ∀ j k, j ≠ k → dist (s.points j) (s.points k) = d) :
    ∑ m : Fin (n + 1), (s.points m - x₀) = 0 := by
  let u : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun j ↦ s.points j - x₀
  have hnorm : ∀ j, ‖u j‖ = R := fun j ↦ by simpa [u, dist_eq_norm] using hsphere j
  have hinner_ne : ∀ j k, j ≠ k → ⟪u j, u k⟫ = R ^ 2 - d ^ 2 / 2 := by
    intro j k hjk
    have hdiff : ‖u j - u k‖ = d := by
      have hsub : u j - u k = s.points j - s.points k := by simp [u]
      rw [hsub, ← dist_eq_norm]
      exact hreg j k hjk
    have hsq := norm_sub_sq_real (u j) (u k)
    rw [hdiff, hnorm j, hnorm k] at hsq
    linarith
  let v : EuclideanSpace ℝ (Fin n) := ∑ m : Fin (n + 1), u m
  have hinner_const : ∀ j : Fin (n + 1), ⟪u j, v⟫ = R ^ 2 + (n : ℝ) * (R ^ 2 - d ^ 2 / 2) := by
    intro j
    rw [show v = ∑ m : Fin (n + 1), u m from rfl, inner_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), real_inner_self_eq_norm_sq, hnorm j]
    have herase : ∑ m ∈ Finset.univ.erase j, ⟪u j, u m⟫ = (n : ℝ) * (R ^ 2 - d ^ 2 / 2) := by
      rw [Finset.sum_congr rfl fun m hm ↦ hinner_ne j m (Finset.ne_of_mem_erase hm).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [herase]
  have horth : ∀ j : Fin (n + 1), ⟪s.points j - s.points 0, v⟫ = 0 := by
    intro j
    have hsub : s.points j - s.points 0 = u j - u 0 := by simp [u]
    rw [hsub, inner_sub_left, hinner_const j, hinner_const 0, sub_self]
  have hv_comb : v = ∑ j : Fin (n + 1),
      lagrangePoly s j (v + s.points 0) • (s.points j - s.points 0) := by
    have h1 := sum_lagrangePoly_smul_points s (v + s.points 0)
    have h2 := sum_lagrangePoly_eq_one s (v + s.points 0)
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, h2, one_smul,
      add_sub_cancel_right]
  have hvv : ⟪v, v⟫ = 0 := by
    calc ⟪v, v⟫
        = ⟪∑ j : Fin (n + 1),
            lagrangePoly s j (v + s.points 0) • (s.points j - s.points 0), v⟫ := by
            rw [← hv_comb]
      _ = ∑ j : Fin (n + 1), lagrangePoly s j (v + s.points 0) * ⟪s.points j - s.points 0, v⟫ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_smul_left]
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [horth j, mul_zero]
  exact inner_self_eq_zero.mp hvv

/-- The centroid of any regular $n$-simplex inscribed in a sphere coincides with the center of the
sphere. -/
theorem regularSimplex_inscribed_centroid_eq {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R d : ℝ}
    (hsphere : ∀ j, dist (s.points j) x₀ = R)
    (hreg : ∀ j k, j ≠ k → dist (s.points j) (s.points k) = d) :
    Finset.univ.centroid ℝ s.points = x₀ := by
  have hsum := regularSimplex_inscribed_sum_sub_eq_zero s hsphere hreg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum
  have hsum_pts : ∑ m : Fin (n + 1), s.points m = ((n : ℝ) + 1) • x₀ := by
    have h := sub_eq_zero.mp hsum
    rw [← Nat.cast_smul_eq_nsmul ℝ] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  rw [Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)]
  simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one]
  rw [← Finset.smul_sum, hsum_pts, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Off-diagonal inner product of centered vertices of a regular $n$-simplex inscribed in a sphere
of radius $R$. -/
theorem regularSimplex_inscribed_inner {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R d : ℝ}
    (hsphere : ∀ j, dist (s.points j) x₀ = R)
    (hreg : ∀ j k, j ≠ k → dist (s.points j) (s.points k) = d)
    {j k : Fin (n + 1)} (hjk : j ≠ k) :
    ⟪s.points j - x₀, s.points k - x₀⟫ = -(R ^ 2) / (n : ℝ) := by
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact hjk (Fin.ext (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let u : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun m ↦ s.points m - x₀
  have hnorm : ∀ m, ‖u m‖ = R := fun m ↦ by simpa [u, dist_eq_norm] using hsphere m
  have hinner_ne : ∀ a b, a ≠ b → ⟪u a, u b⟫ = R ^ 2 - d ^ 2 / 2 := by
    intro a b hab
    have hdiff : ‖u a - u b‖ = d := by
      have hsub : u a - u b = s.points a - s.points b := by simp [u]
      rw [hsub, ← dist_eq_norm]
      exact hreg a b hab
    have hsq := norm_sub_sq_real (u a) (u b)
    rw [hdiff, hnorm a, hnorm b] at hsq
    linarith
  have hzero : ⟪u j, ∑ m : Fin (n + 1), u m⟫ = 0 := by
    rw [regularSimplex_inscribed_sum_sub_eq_zero s hsphere hreg, inner_zero_right]
  rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), real_inner_self_eq_norm_sq,
    hnorm j, Finset.sum_congr rfl fun m hm ↦ hinner_ne j m (Finset.ne_of_mem_erase hm).symm,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul] at hzero
  rw [hinner_ne j k hjk]
  field_simp [hn_pos.ne']
  linarith

/-- Edge-length versus circumradius relation for a regular $n$-simplex inscribed in a sphere of
radius $R$: $d = R \sqrt{2} \sqrt{(n + 1) / n}$. -/
theorem regularSimplex_edge_eq_radius {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R d : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hsphere : ∀ j, dist (s.points j) x₀ = R)
    (hreg : ∀ j k, j ≠ k → dist (s.points j) (s.points k) = d) :
    d = R * Real.sqrt 2 * Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have hval := congr_arg Fin.val h
    simp at hval
    omega
  have hinner := regularSimplex_inscribed_inner s hsphere hreg hne
  have hdiff : ‖(s.points 0 - x₀) - (s.points (Fin.last n) - x₀)‖ = d := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact hreg 0 (Fin.last n) hne
  have hsq := norm_sub_sq_real (s.points 0 - x₀) (s.points (Fin.last n) - x₀)
  rw [hdiff, ← dist_eq_norm, hsphere 0, ← dist_eq_norm, hsphere (Fin.last n), hinner] at hsq
  have hd_sq : d ^ 2 = (R * Real.sqrt 2 * Real.sqrt (((n : ℝ) + 1) / (n : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne'] at hsq ⊢
    linarith
  have hrhs_nn : 0 ≤ R * Real.sqrt 2 * Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) := by positivity
  nlinarith [sq_eq_sq₀ hd.le hrhs_nn]

/-! ### Hadamard–Simplex Correspondence and Inverse Formula -/

private lemma norm_sq_mem_symmCubeVertices {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ symmCubeVertices n) : ‖x‖ ^ 2 = (n : ℝ) := by
  rw [mem_symmCubeVertices_iff] at hx
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : Fin n, (x i) ^ 2 = 1 := fun i ↦ by
    rcases hx i with h | h <;> simp [h]
  simp [Real.norm_eq_abs, sq_abs, hterm]

private lemma unitary_of_eq_one_or_neg_one {r : ℝ} (hr : r = 1 ∨ r = -1) : r ∈ unitary ℝ := by
  rw [Unitary.mem_iff]
  rcases hr with rfl | rfl <;> norm_num

private lemma eq_one_or_neg_one_of_unitary {r : ℝ} (hr : r ∈ unitary ℝ) : r = 1 ∨ r = -1 := by
  rw [Unitary.mem_iff] at hr
  have hsq : r ^ 2 = 1 := by simpa [sq] using hr.1
  exact sq_eq_one_iff.mp hsq

/-- The vertex matrix of any regular $n$-simplex with vertices at vertices of $Q_n'$ is a real
Hadamard matrix of order $n + 1$. -/
theorem regularSimplex_symmCube_vertexMatrix_isHadamard {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hvert : ∀ j, s.points j ∈ symmCubeVertices n) (hreg : IsRegularSimplex s) :
    (vertexMatrix s).IsHadamard := by
  have hcard_reg : IsRegular (Fintype.card (Fin (n + 1)) : ℝ) := by
    rw [isRegular_iff_ne_zero, Fintype.card_fin]
    positivity
  refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ hcard_reg
  · intro j c
    rw [vertexMatrix_apply]
    refine Fin.lastCases ?_ ?_ c
    · rw [augVec_last]; exact unitary_of_eq_one_or_neg_one (Or.inl rfl)
    · intro i
      rw [augVec_castSucc]
      exact unitary_of_eq_one_or_neg_one ((mem_symmCubeVertices_iff.mp (hvert j)) i)
  · ext j k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin,
      Fin.sum_univ_castSucc]
    simp only [Matrix.conjTranspose_apply, star_trivial, vertexMatrix_apply, augVec_castSucc,
      augVec_last, mul_one]
    have hinner_sum : ∑ i : Fin n, s.points j i * s.points k i = ⟪s.points j, s.points k⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    rw [hinner_sum]
    by_cases hjk : j = k
    · subst hjk
      rw [real_inner_self_eq_norm_sq, norm_sq_mem_symmCubeVertices (hvert j)]
      simp
    · rw [isRegularSimplex_def] at hreg
      rcases hreg with ⟨d, _, hdist⟩
      have hsphere : ∀ m, dist (s.points m) 0 = Real.sqrt (n : ℝ) := fun m ↦ by
        rw [dist_zero_right]
        have hsq := norm_sq_mem_symmCubeVertices (hvert m)
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hinner := regularSimplex_inscribed_inner s hsphere hdist hjk
      simp only [sub_zero, Real.sq_sqrt (Nat.cast_nonneg n)] at hinner
      have hn_ne : (n : ℝ) ≠ 0 := by
        have : 1 ≤ n := by
          by_contra h
          have hn0 : n = 0 := by omega
          subst hn0
          exact hjk (Fin.ext (by omega))
        positivity
      rw [hinner, neg_div, div_self hn_ne]
      simp [hjk]

/-- Inverse formula for the vertex matrix of a regular $n$-simplex inscribed in $Q_n'$:
$\mathbf{S}^{-1} = \frac{1}{n + 1} \mathbf{S}^{\top}$. -/
theorem regularSimplex_symmCube_vertexMatrix_inv {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hvert : ∀ j, s.points j ∈ symmCubeVertices n) (hreg : IsRegularSimplex s) :
    (vertexMatrix s)⁻¹ = ((n + 1 : ℝ)⁻¹) • (vertexMatrix s)ᵀ := by
  have hH := regularSimplex_symmCube_vertexMatrix_isHadamard s hvert hreg
  have hmul : vertexMatrix s * (vertexMatrix s)ᵀ = ((n : ℝ) + 1) • (1 : Matrix _ _ ℝ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
      hH.mul_conjTranspose
  have hleft : (vertexMatrix s)⁻¹ * (vertexMatrix s * (vertexMatrix s)ᵀ) = (vertexMatrix s)ᵀ := by
    rw [← Matrix.mul_assoc, vertexMatrix_inv_mul, one_mul]
  rw [hmul, Matrix.mul_smul, mul_one] at hleft
  calc (vertexMatrix s)⁻¹
      = ((n : ℝ) + 1)⁻¹ • (((n : ℝ) + 1) • (vertexMatrix s)⁻¹) := by
          rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    _ = ((n + 1 : ℝ)⁻¹) • (vertexMatrix s)ᵀ := by rw [hleft]

/-- Every real Hadamard matrix of order $n + 1$ whose last column consists of $1$'s is the vertex
matrix of a regular $n$-simplex with vertices in $\mathrm{ver}(Q_n')$ and edge length
$\sqrt{2(n + 1)}$. -/
theorem simplex_of_hadamard_lastCol_ones {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hH : H.IsHadamard)
    (hcol : ∀ j, H j (Fin.last n) = 1) :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      vertexMatrix s = H ∧ (∀ j, s.points j ∈ symmCubeVertices n) ∧ IsRegularSimplex s ∧
        (∀ j k, j ≠ k → dist (s.points j) (s.points k) = Real.sqrt (2 * ((n : ℝ) + 1))) := by
  let pts : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ WithLp.toLp 2 (fun i : Fin n ↦ H j i.castSucc)
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hcomb
    have hvec : w ᵥ* H = 0 := by
      ext c
      rw [Matrix.vecMul, dotProduct]
      refine Fin.lastCases ?_ ?_ c
      · simp_rw [hcol, mul_one]; exact hw
      · intro i
        have hlin : ∑ j : Fin (n + 1), w j • pts j = 0 := by
          simpa [Finset.univ.weightedVSub_eq_linear_combination hw] using hcomb
        have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hlin
        rw [WithLp.ofLp_sum, Finset.sum_apply] at hcoord
        simpa [pts] using hcoord
    have hmul : H * Hᵀ = ((n : ℝ) + 1) • (1 : Matrix _ _ ℝ) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
        hH.mul_conjTranspose
    have hw_zero : ((n : ℝ) + 1) • w = 0 := by
      have h1 : (w ᵥ* H) ᵥ* Hᵀ = 0 := by rw [hvec, Matrix.zero_vecMul]
      rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_smul, Matrix.vecMul_one] at h1
      exact h1
    intro j
    have hj := congr_fun hw_zero j
    exact (mul_eq_zero.mp hj).resolve_left (by positivity)
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n := ⟨pts, hind⟩
  have hvm : vertexMatrix s = H := by
    ext j c
    rw [vertexMatrix_apply]
    refine Fin.lastCases ?_ ?_ c
    · rw [augVec_last, hcol j]
    · intro i; rw [augVec_castSucc]
  have hvert : ∀ j, s.points j ∈ symmCubeVertices n := by
    intro j
    rw [mem_symmCubeVertices_iff]
    intro i
    exact eq_one_or_neg_one_of_unitary (hH.apply_mem j i.castSucc)
  have hdist : ∀ j k, j ≠ k → dist (s.points j) (s.points k) = Real.sqrt (2 * ((n : ℝ) + 1)) := by
    intro j k hjk
    have hmul := congr_fun (congr_fun hH.mul_conjTranspose j) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, hjk, ↓reduceIte, smul_zero] at hmul
    rw [Fin.sum_univ_castSucc, hcol j, hcol k, mul_one] at hmul
    have hinner : ⟪s.points j, s.points k⟫ = -1 := by
      rw [PiLp.inner_apply]
      have hsum : ∑ i : Fin n, inner ℝ (s.points j i) (s.points k i) =
          ∑ i : Fin n, H j i.castSucc * H k i.castSucc :=
        Finset.sum_congr rfl fun i _ ↦ by simp [s, pts, mul_comm]
      rw [hsum]
      linarith
    have hsq : dist (s.points j) (s.points k) ^ 2 = 2 * ((n : ℝ) + 1) := by
      rw [dist_eq_norm, norm_sub_sq_real, norm_sq_mem_symmCubeVertices (hvert j),
        norm_sq_mem_symmCubeVertices (hvert k), hinner]
      ring
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  refine ⟨s, hvm, hvert, ?_, hdist⟩
  rw [isRegularSimplex_def]
  exact ⟨Real.sqrt (2 * ((n : ℝ) + 1)), Real.sqrt_pos.mpr (by positivity), hdist⟩

/-- Every real Hadamard matrix of order $n + 1$ is Hadamard-equivalent (via row sign changes) to
the vertex matrix of a regular $n$-simplex inscribed in $Q_n'$. -/
theorem hadamard_equiv_regularSimplex_vertexMatrix {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hH : H.IsHadamard) :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      (∀ j, s.points j ∈ symmCubeVertices n) ∧ IsRegularSimplex s ∧
        H.IsHadamardEquiv (vertexMatrix s) := by
  let u : Fin (n + 1) → ℝ := fun j ↦ H j (Fin.last n)
  have hu : ∀ j, u j ∈ unitary ℝ := fun j ↦ hH.apply_mem j (Fin.last n)
  let H' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun j c ↦ u j * H j c
  have hequiv : H'.IsHadamardEquiv H := Matrix.IsHadamardEquiv.of_mul_left H hu
  have hH' : H'.IsHadamard := hequiv.isHadamard hH
  have hcol : ∀ j, H' j (Fin.last n) = 1 := fun j ↦ by
    change u j * u j = 1
    simpa using (Unitary.mem_iff.mp (hu j)).1
  rcases simplex_of_hadamard_lastCol_ones H' hH' hcol with ⟨s, hvm, hvert, hreg, _⟩
  exact ⟨s, hvert, hreg, hvm.symm ▸ hequiv.symm⟩

/-- $n + 1$ is an Hadamard number if and only if $Q_n'$ contains a regular $n$-simplex whose
vertices belong to $\mathrm{ver}(Q_n')$. -/
theorem isHadamardNumber_iff_exists_regularSimplex_symmCube (n : ℕ) :
    IsHadamardNumber (n + 1) ↔
      ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
        (∀ j, s.points j ∈ symmCubeVertices n) ∧ IsRegularSimplex s := by
  rw [isHadamardNumber_def]
  constructor
  · rintro ⟨H, hH⟩
    rcases hadamard_equiv_regularSimplex_vertexMatrix H hH with ⟨s, hvert, hreg, _⟩
    exact ⟨s, hvert, hreg⟩
  · rintro ⟨s, hvert, hreg⟩
    exact ⟨vertexMatrix s, regularSimplex_symmCube_vertexMatrix_isHadamard s hvert hreg⟩

private lemma dist_unitToSymmCubeEquiv {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist (unitToSymmCubeEquiv n x) (unitToSymmCubeEquiv n y) = 2 * dist x y := by
  have hsub : unitToSymmCubeEquiv n x - unitToSymmCubeEquiv n y = (2 : ℝ) • (x - y) := by
    ext i; simp [unitToSymmCubeEquiv_apply]; ring
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- $n + 1$ is an Hadamard number if and only if $Q_n$ contains a regular $n$-simplex whose
vertices belong to $\mathrm{ver}(Q_n)$. -/
theorem isHadamardNumber_iff_exists_regularSimplex_unitCube (n : ℕ) :
    IsHadamardNumber (n + 1) ↔
      ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
        (∀ j, s.points j ∈ unitCubeVertices n) ∧ IsRegularSimplex s := by
  rw [isHadamardNumber_iff_exists_regularSimplex_symmCube]
  let e := unitToSymmCubeEquiv n
  constructor
  · rintro ⟨s, hvert, hreg⟩
    refine ⟨s.map e.symm.toAffineMap e.symm.injective, ?_, ?_⟩
    · intro j
      have hm : s.points j ∈ e '' (unitCubeVertices n : Set _) := by
        rw [unitToSymmCubeEquiv_image_vertices]
        exact Finset.mem_coe.mpr (hvert j)
      rcases hm with ⟨v, hv, hveq⟩
      have heqv : e.symm (s.points j) = v := by rw [← hveq, AffineEquiv.symm_apply_apply]
      change e.symm (s.points j) ∈ unitCubeVertices n
      rw [heqv]
      exact Finset.mem_coe.mp hv
    · rw [isRegularSimplex_def] at hreg ⊢
      rcases hreg with ⟨d, hd, hdist⟩
      refine ⟨d / 2, half_pos hd, fun j k hjk ↦ ?_⟩
      change dist (e.symm (s.points j)) (e.symm (s.points k)) = d / 2
      have h2 := dist_unitToSymmCubeEquiv (e.symm (s.points j)) (e.symm (s.points k))
      rw [AffineEquiv.apply_symm_apply, AffineEquiv.apply_symm_apply, hdist j k hjk] at h2
      linarith
  · rintro ⟨s, hvert, hreg⟩
    refine ⟨s.map e.toAffineMap e.injective, ?_, ?_⟩
    · intro j
      have hm : e (s.points j) ∈ (symmCubeVertices n : Set _) := by
        rw [← unitToSymmCubeEquiv_image_vertices]
        exact Set.mem_image_of_mem e (Finset.mem_coe.mpr (hvert j))
      change e (s.points j) ∈ symmCubeVertices n
      exact Finset.mem_coe.mp hm
    · rw [isRegularSimplex_def] at hreg ⊢
      rcases hreg with ⟨d, hd, hdist⟩
      refine ⟨2 * d, by linarith, fun j k hjk ↦ ?_⟩
      change dist (e (s.points j)) (e (s.points k)) = 2 * d
      rw [dist_unitToSymmCubeEquiv, hdist j k hjk]

/-! ### Sum of Squares of Lagrange Polynomials, Theorem 2, and Corollary 5 -/

/-- Sum-of-squares identity for the basic Lagrange polynomials of a regular $n$-simplex inscribed
in $Q_n'$: $\sum_{j=1}^{n+1} \lambda_j(x)^2 = (\|x\|^2 + 1) / (n + 1)$. -/
theorem sum_lagrangePoly_sq_regularSimplex_symmCube {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hvert : ∀ j, s.points j ∈ symmCubeVertices n) (hreg : IsRegularSimplex s)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), (lagrangePoly s j x) ^ 2 = (‖x‖ ^ 2 + 1) / ((n : ℝ) + 1) := by
  have hH := regularSimplex_symmCube_vertexMatrix_isHadamard s hvert hreg
  have hinv := regularSimplex_symmCube_vertexMatrix_inv s hvert hreg
  have hSTS : (vertexMatrix s)ᵀ * vertexMatrix s = ((n : ℝ) + 1) • (1 : Matrix _ _ ℝ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
      hH.conjTranspose_mul
  let y : Fin (n + 1) → ℝ := augVec x
  have hlam : ∀ j : Fin (n + 1),
      lagrangePoly s j x = ((n : ℝ) + 1)⁻¹ * (vertexMatrix s *ᵥ y) j := by
    intro j
    rw [lagrangePoly_eq_vecMul, hinv, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul_transpose]
  have hdot : dotProduct (vertexMatrix s *ᵥ y) (vertexMatrix s *ᵥ y) =
      ((n : ℝ) + 1) * (‖x‖ ^ 2 + 1) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hSTS, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
    congr 1
    rw [dotProduct, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
    simp only [y, augVec_castSucc, augVec_last, mul_one, Real.norm_eq_abs, sq_abs]
    simp only [sq]
  calc ∑ j : Fin (n + 1), (lagrangePoly s j x) ^ 2
      = (((n : ℝ) + 1)⁻¹) ^ 2 * dotProduct (vertexMatrix s *ᵥ y) (vertexMatrix s *ᵥ y) := by
          simp_rw [hlam, mul_pow, ← Finset.mul_sum, dotProduct, sq]
    _ = (((n : ℝ) + 1)⁻¹) ^ 2 * (((n : ℝ) + 1) * (‖x‖ ^ 2 + 1)) := by rw [hdot]
    _ = (‖x‖ ^ 2 + 1) / ((n : ℝ) + 1) := by
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1]

/-- For any regular $n$-simplex with vertices at vertices of $Q_n'$, the interpolation projector
norm on $Q_n'$ satisfies $\|P\|_{Q_n'} \le \sqrt{n + 1}$. -/
theorem theorem2_norm_le_sqrt {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hvert : ∀ j, s.points j ∈ symmCubeVertices n) (hreg : IsRegularSimplex s) :
    ‖interpProjector (K := symmCube n) s
      (fun j ↦ symmCubeVertices_subset_symmCube n (Finset.mem_coe.mpr (hvert j)))‖ ≤
        Real.sqrt ((n : ℝ) + 1) := by
  rw [norm_interpProjector_symmCube_eq_sup', Finset.sup'_le_iff]
  intro x hx
  have hsum_sq : ∑ j : Fin (n + 1), (lagrangePoly s j x) ^ 2 = 1 := by
    rw [sum_lagrangePoly_sq_regularSimplex_symmCube s hvert hreg x,
      norm_sq_mem_symmCubeVertices hx, div_self (by positivity)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
    (fun j ↦ |lagrangePoly s j x|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum_sq, one_mul, Nat.cast_add, Nat.cast_one] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- By similarity of $Q_n$ and $Q_n'$, any regular $n$-simplex with vertices at vertices of $Q_n$
has interpolation projector norm $\|P\|_{Q_n} \le \sqrt{n + 1}$. -/
theorem theorem2_unitCube_norm_le_sqrt {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hvert : ∀ j, s.points j ∈ unitCubeVertices n) (hreg : IsRegularSimplex s) :
    ‖interpProjector (K := unitCube n) s
      (fun j ↦ unitCubeVertices_subset_unitCube n (Finset.mem_coe.mpr (hvert j)))‖ ≤
        Real.sqrt ((n : ℝ) + 1) := by
  let e := unitToSymmCubeEquiv n
  let s' := s.map e.toAffineMap e.injective
  have hvert' : ∀ j, s'.points j ∈ symmCubeVertices n := fun j ↦ by
    have hm : e (s.points j) ∈ (symmCubeVertices n : Set _) := by
      rw [← unitToSymmCubeEquiv_image_vertices]
      exact Set.mem_image_of_mem e (Finset.mem_coe.mpr (hvert j))
    change e (s.points j) ∈ symmCubeVertices n
    exact Finset.mem_coe.mp hm
  have hreg' : IsRegularSimplex s' := by
    rw [isRegularSimplex_def] at hreg ⊢
    rcases hreg with ⟨d, hd, hdist⟩
    refine ⟨2 * d, by linarith, fun j k hjk ↦ ?_⟩
    change dist (e (s.points j)) (e (s.points k)) = 2 * d
    rw [dist_unitToSymmCubeEquiv, hdist j k hjk]
  have hnorm_eq := norm_interpProjector_map_affineEquiv (K := unitCube n) (K' := symmCube n)
    e (unitToSymmCubeEquiv_image_unitCube n) s
    (fun j ↦ unitCubeVertices_subset_unitCube n (Finset.mem_coe.mpr (hvert j)))
  rw [← hnorm_eq]
  exact theorem2_norm_le_sqrt s' hvert' hreg'

/-- Whenever $n + 1$ is an Hadamard number, the minimal interpolation projector norm on $Q_n$
satisfies $\theta_n \le \sqrt{n + 1}$. -/
theorem corollary5_theta_le_sqrt {n : ℕ} (hH : IsHadamardNumber (n + 1)) :
    minProjectorNorm n ≤ Real.sqrt ((n : ℝ) + 1) := by
  rcases (isHadamardNumber_iff_exists_regularSimplex_unitCube n).mp hH with ⟨s, hvert, hreg⟩
  exact (minProjectorNorm_le s
    (fun j ↦ unitCubeVertices_subset_unitCube n (Finset.mem_coe.mpr (hvert j)))).trans
    (theorem2_unitCube_norm_le_sqrt s hvert hreg)

/-! ### $\mu$-Vertices, Absorption Index $\xi(K; S)$, and Orthogonal Cube Symmetries -/

private lemma sum_abs_sub_one_eq_two_mul_sum_neg {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin (n + 1), |lagrangePoly s j x|) - 1 =
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ lagrangePoly s j x < 0),
        (-lagrangePoly s j x) := by
  classical
  have hsum1 := sum_lagrangePoly_eq_one s x
  rw [← hsum1, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (n + 1) ↦ lagrangePoly s j x < 0)]
  have hpos : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ ¬ lagrangePoly s j x < 0),
      (|lagrangePoly s j x| - lagrangePoly s j x) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hge : 0 ≤ lagrangePoly s j x := not_lt.mp (Finset.mem_filter.mp hj).2
    rw [abs_of_nonneg hge, sub_self]
  rw [hpos, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : lagrangePoly s j x < 0 := (Finset.mem_filter.mp hj).2
  rw [abs_of_neg hlt]
  ring

private lemma absorptionIndex_eq_max_sup' {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (V : Finset (EuclideanSpace ℝ (Fin n))) (hV : V.Nonempty)
    (hK : K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    absorptionIndex K s =
      max 1 (V.sup' hV fun x ↦ Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin (n + 1) ↦ 1 - ((n : ℝ) + 1) * lagrangePoly s j x) := by
  let M : ℝ := max 1 (V.sup' hV fun x ↦ Finset.univ.sup' Finset.univ_nonempty
    fun j : Fin (n + 1) ↦ 1 - ((n : ℝ) + 1) * lagrangePoly s j x)
  have hset : {σ : ℝ | 1 ≤ σ ∧ K ⊆ homotheticSimplex s σ} = Set.Ici M := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, M, max_le_iff, Finset.sup'_le_iff]
    constructor
    · rintro ⟨h1, hsub⟩
      have hσ : 0 < σ := lt_of_lt_of_le zero_lt_one h1
      refine ⟨h1, fun x hx j _ ↦ ?_⟩
      have hxK : x ∈ K := by
        rw [hK]
        exact subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) (Finset.mem_coe.mpr hx)
      have hle := (mem_homotheticSimplex_iff s hσ x).mp (hsub hxK) j
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmul := (div_le_iff₀ hn1).mp hle
      linarith
    · rintro ⟨h1, hbound⟩
      have hσ : 0 < σ := lt_of_lt_of_le zero_lt_one h1
      refine ⟨h1, fun x hx ↦ ?_⟩
      rw [mem_homotheticSimplex_iff s hσ x]
      intro j
      have hx' : x ∈ convexHull ℝ (V : Set _) := hK ▸ hx
      rw [convexHull_eq] at hx'
      rcases hx' with ⟨ι, t, w, z, hw0, hw1, hzV, hcm⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
      have hval : lagrangePoly s j x = ∑ k ∈ t, w k * lagrangePoly s j (z k) := by
        rw [← hcm, ← Finset.affineCombination_eq_linear_combination t z w hw1,
          Finset.map_affineCombination t z w hw1 (lagrangePoly s j),
          Finset.affineCombination_eq_linear_combination _ _ _ hw1]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]
      rw [hval]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc (1 - σ) / ((n : ℝ) + 1)
          = ∑ k ∈ t, w k * ((1 - σ) / ((n : ℝ) + 1)) := by
              rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ ∑ k ∈ t, w k * lagrangePoly s j (z k) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (hw0 k hk)
              rw [div_le_iff₀ hn1]
              have hb := hbound (z k) (Finset.mem_coe.mp (hzV k hk)) j (Finset.mem_univ j)
              linarith
  rw [absorptionIndex_def, hset, csInf_Ici]

/-- Lower bound on the absorption index from the existence of a $\mu$-vertex:
$\frac{n + 1}{2\mu} (\|P\|_K - 1) + 1 \le \xi(K; S)$. -/
theorem absorptionIndex_ge_of_muVertex {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    [CompactSpace K] (V : Finset (EuclideanSpace ℝ (Fin n))) (hV : V.Nonempty)
    (hK : K = convexHull ℝ (V : Set _))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K)
    {μ : ℕ} (hμ : 1 ≤ μ) {x : EuclideanSpace ℝ (Fin n)} (hx : IsMuVertex V s hs μ x) :
    ((n : ℝ) + 1) / (2 * (μ : ℝ)) * (‖interpProjector s hs‖ - 1) + 1 ≤ absorptionIndex K s := by
  classical
  rw [isMuVertex_def] at hx
  rcases hx with ⟨hxV, hsum_eq, hcard⟩
  let N : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun j : Fin (n + 1) ↦ lagrangePoly s j x < 0
  have hM : ∀ j ∈ N, 1 - ((n : ℝ) + 1) * lagrangePoly s j x ≤ absorptionIndex K s := by
    intro j _
    rw [absorptionIndex_eq_max_sup' V hV hK s]
    refine le_trans ?_ (le_max_right _ _)
    exact le_trans
      (Finset.le_sup' (f := fun k : Fin (n + 1) ↦ 1 - ((n : ℝ) + 1) * lagrangePoly s k x)
        (Finset.mem_univ j))
      (Finset.le_sup' (f := fun y ↦ Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin (n + 1) ↦ 1 - ((n : ℝ) + 1) * lagrangePoly s k y) hxV)
  have hsum_le : ∑ j ∈ N, (1 - ((n : ℝ) + 1) * lagrangePoly s j x) ≤
      (μ : ℝ) * absorptionIndex K s := by
    calc ∑ j ∈ N, (1 - ((n : ℝ) + 1) * lagrangePoly s j x)
        ≤ ∑ _j ∈ N, absorptionIndex K s := Finset.sum_le_sum hM
      _ = (μ : ℝ) * absorptionIndex K s := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hneg : ∑ j ∈ N, (-lagrangePoly s j x) = (‖interpProjector s hs‖ - 1) / 2 := by
    have h2 : 2 * ∑ j ∈ N, (-lagrangePoly s j x) = ‖interpProjector s hs‖ - 1 := by
      rw [← hsum_eq]
      exact (sum_abs_sub_one_eq_two_mul_sum_neg s x).symm
    linarith
  have hlhs : ∑ j ∈ N, (1 - ((n : ℝ) + 1) * lagrangePoly s j x) =
      (μ : ℝ) + ((n : ℝ) + 1) * ((‖interpProjector s hs‖ - 1) / 2) := by
    have hsplit : ∑ j ∈ N, (1 - ((n : ℝ) + 1) * lagrangePoly s j x) =
        (∑ _j ∈ N, (1 : ℝ)) + ((n : ℝ) + 1) * ∑ j ∈ N, (-lagrangePoly s j x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, hneg]
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by positivity
  rw [hlhs] at hsum_le
  have hdiv : ((n : ℝ) + 1) / (2 * (μ : ℝ)) * (‖interpProjector s hs‖ - 1) + 1 =
      ((μ : ℝ) + ((n : ℝ) + 1) * ((‖interpProjector s hs‖ - 1) / 2)) / (μ : ℝ) := by
    field_simp [hμ_pos.ne']
    ring
  rw [hdiv, div_le_iff₀ hμ_pos]
  linarith

/-- Two-sided absorption index inequalities on any convex polytope $K = \mathrm{conv}(V)$:
$\frac{n + 1}{2n}(\|P\|_K - 1) + 1 \le \xi(K; S) \le \frac{n + 1}{2}(\|P\|_K - 1) + 1$. -/
theorem absorptionIndex_bounds {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    [CompactSpace K] (V : Finset (EuclideanSpace ℝ (Fin n))) (hV : V.Nonempty)
    (hK : K = convexHull ℝ (V : Set _))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K) :
    ((n : ℝ) + 1) / (2 * (n : ℝ)) * (‖interpProjector s hs‖ - 1) + 1 ≤ absorptionIndex K s ∧
      absorptionIndex K s ≤ ((n : ℝ) + 1) / 2 * (‖interpProjector s hs‖ - 1) + 1 := by
  classical
  have hnorm_ge : 1 ≤ ‖interpProjector s hs‖ := one_le_norm_interpProjector s hs
  constructor
  · rcases Finset.exists_mem_eq_sup' hV (fun x ↦ ∑ j : Fin (n + 1), |lagrangePoly s j x|) with
      ⟨x, hxV, hxsup⟩
    have hxnorm : ∑ j : Fin (n + 1), |lagrangePoly s j x| = ‖interpProjector s hs‖ := by
      rw [norm_interpProjector_eq_sup'_vertices V hV hK s hs, hxsup]
    let N : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun j : Fin (n + 1) ↦ lagrangePoly s j x < 0
    by_cases hN : N.card = 0
    · have hNempty : N = ∅ := Finset.card_eq_zero.mp hN
      have hsub0 : ‖interpProjector s hs‖ - 1 = 0 := by
        rw [← hxnorm, sum_abs_sub_one_eq_two_mul_sum_neg]
        change 2 * ∑ j ∈ N, (-lagrangePoly s j x) = 0
        simp [hNempty]
      rw [hsub0, mul_zero, zero_add, absorptionIndex_eq_max_sup' V hV hK s]
      exact le_max_left _ _
    · have hμ1 : 1 ≤ N.card := Nat.one_le_iff_ne_zero.mpr hN
      have hμ_le_n : N.card ≤ n := by
        have hlt : N.card < (Finset.univ : Finset (Fin (n + 1))).card := by
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
          intro hall
          have hneg_all : ∀ j : Fin (n + 1), lagrangePoly s j x < 0 := fun j ↦ by
            have hjN : j ∈ N := by rw [hall]; exact Finset.mem_univ j
            exact (Finset.mem_filter.mp hjN).2
          have hsum_neg : ∑ j : Fin (n + 1), lagrangePoly s j x < 0 :=
            Finset.sum_neg (fun j _ ↦ hneg_all j) Finset.univ_nonempty
          linarith [sum_lagrangePoly_eq_one s x]
        simpa using hlt
      have hmu : IsMuVertex V s hs N.card x := by
        rw [isMuVertex_def]; exact ⟨hxV, hxnorm, rfl⟩
      have hge := absorptionIndex_ge_of_muVertex V hV hK s hs hμ1 hmu
      have hcoef : ((n : ℝ) + 1) / (2 * (n : ℝ)) ≤ ((n : ℝ) + 1) / (2 * (N.card : ℝ)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hcast : (N.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hμ_le_n
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hnorm_ge)
      linarith
  · rw [absorptionIndex_eq_max_sup' V hV hK s, max_le_iff]
    have hn1_nn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    refine ⟨by nlinarith, ?_⟩
    rw [Finset.sup'_le_iff]
    intro x hxV
    rw [Finset.sup'_le_iff]
    intro j _
    by_cases hj : lagrangePoly s j x < 0
    · let N : Finset (Fin (n + 1)) :=
        Finset.univ.filter fun k : Fin (n + 1) ↦ lagrangePoly s k x < 0
      have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hsingle : -lagrangePoly s j x ≤ ∑ k ∈ N, (-lagrangePoly s k x) :=
        Finset.single_le_sum (fun k hk ↦ neg_nonneg.mpr (Finset.mem_filter.mp hk).2.le) hjN
      have hsum_x : ∑ k : Fin (n + 1), |lagrangePoly s k x| ≤ ‖interpProjector s hs‖ := by
        rw [norm_interpProjector_eq_sup'_vertices V hV hK s hs]
        exact Finset.le_sup' (fun y ↦ ∑ k : Fin (n + 1), |lagrangePoly s k y|) hxV
      have hneg_le : -lagrangePoly s j x ≤ (‖interpProjector s hs‖ - 1) / 2 := by
        have h2 := sum_abs_sub_one_eq_two_mul_sum_neg s x
        change (∑ k : Fin (n + 1), |lagrangePoly s k x|) - 1 = 2 * ∑ k ∈ N, (-lagrangePoly s k x)
          at h2
        linarith
      have hmul := mul_le_mul_of_nonneg_left hneg_le hn1_nn
      linarith
    · have hge : 0 ≤ lagrangePoly s j x := not_lt.mp hj
      nlinarith

/-- On a polytope $K = \mathrm{conv}(V)$ with $\|P\|_K > 1$, the absorption index attains its
upper bound $\frac{n + 1}{2}(\|P\|_K - 1) + 1$ if and only if $K$ has a $1$-vertex with respect
to $S$. -/
theorem absorptionIndex_eq_upper_iff_exists_oneVertex {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (V : Finset (EuclideanSpace ℝ (Fin n))) (hV : V.Nonempty)
    (hK : K = convexHull ℝ (V : Set _))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K)
    (hgt : 1 < ‖interpProjector s hs‖) :
    absorptionIndex K s = ((n : ℝ) + 1) / 2 * (‖interpProjector s hs‖ - 1) + 1 ↔
      ∃ x, IsMuVertex V s hs 1 x := by
  classical
  constructor
  · intro heq
    have hgt1 : 1 < absorptionIndex K s := by
      rw [heq]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      nlinarith
    rw [absorptionIndex_eq_max_sup' V hV hK s] at heq hgt1
    have hsup_eq : (V.sup' hV fun x ↦ Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin (n + 1) ↦ 1 - ((n : ℝ) + 1) * lagrangePoly s j x) =
        ((n : ℝ) + 1) / 2 * (‖interpProjector s hs‖ - 1) + 1 := by
      have hle_max : 1 < V.sup' hV fun x ↦ Finset.univ.sup' Finset.univ_nonempty
          fun j : Fin (n + 1) ↦ 1 - ((n : ℝ) + 1) * lagrangePoly s j x := by
        by_contra hle
        rw [max_eq_left (not_lt.mp hle)] at hgt1
        exact lt_irrefl _ hgt1
      rw [max_eq_right hle_max.le] at heq
      exact heq
    rcases Finset.exists_mem_eq_sup' hV (fun x ↦ Finset.univ.sup' Finset.univ_nonempty
      fun j : Fin (n + 1) ↦ 1 - ((n : ℝ) + 1) * lagrangePoly s j x) with ⟨x, hxV, hxsup⟩
    rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (n + 1) ↦ 1 - ((n : ℝ) + 1) * lagrangePoly s j x) with ⟨j₀, _, hj₀sup⟩
    have hj₀_eq : 1 - ((n : ℝ) + 1) * lagrangePoly s j₀ x =
        ((n : ℝ) + 1) / 2 * (‖interpProjector s hs‖ - 1) + 1 := by
      rw [← hj₀sup, ← hxsup, hsup_eq]
    have hlam_j₀ : -lagrangePoly s j₀ x = (‖interpProjector s hs‖ - 1) / 2 := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      nlinarith
    let N : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun k : Fin (n + 1) ↦ lagrangePoly s k x < 0
    have hj₀N : j₀ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by linarith⟩
    have hsingle : -lagrangePoly s j₀ x ≤ ∑ k ∈ N, (-lagrangePoly s k x) :=
      Finset.single_le_sum (fun k hk ↦ neg_nonneg.mpr (Finset.mem_filter.mp hk).2.le) hj₀N
    have hsum_le : ∑ k : Fin (n + 1), |lagrangePoly s k x| ≤ ‖interpProjector s hs‖ := by
      rw [norm_interpProjector_eq_sup'_vertices V hV hK s hs]
      exact Finset.le_sup' (fun y ↦ ∑ k : Fin (n + 1), |lagrangePoly s k y|) hxV
    have h2 := sum_abs_sub_one_eq_two_mul_sum_neg s x
    change (∑ k : Fin (n + 1), |lagrangePoly s k x|) - 1 = 2 * ∑ k ∈ N, (-lagrangePoly s k x) at h2
    have hsum_eq : ∑ k : Fin (n + 1), |lagrangePoly s k x| = ‖interpProjector s hs‖ := by linarith
    have herase0 : ∑ k ∈ N.erase j₀, (-lagrangePoly s k x) = 0 := by
      have hadd := Finset.add_sum_erase N (fun k ↦ -lagrangePoly s k x) hj₀N
      linarith
    have hN_eq : N = {j₀} := by
      ext k
      simp only [Finset.mem_singleton]
      constructor
      · intro hk
        by_contra hne
        have hke : k ∈ N.erase j₀ := Finset.mem_erase.mpr ⟨hne, hk⟩
        have hpos : 0 < -lagrangePoly s k x := neg_pos.mpr (Finset.mem_filter.mp hk).2
        have hle := Finset.single_le_sum
          (fun m hm ↦ neg_nonneg.mpr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2.le) hke
        linarith
      · rintro rfl; exact hj₀N
    refine ⟨x, ?_⟩
    rw [isMuVertex_def]
    exact ⟨hxV, hsum_eq, by change N.card = 1; rw [hN_eq, Finset.card_singleton]⟩
  · rintro ⟨x, hx⟩
    have hge := absorptionIndex_ge_of_muVertex V hV hK s hs le_rfl hx
    have hle : absorptionIndex K s ≤ ((n : ℝ) + 1) / 2 * (‖interpProjector s hs‖ - 1) + 1 := by
      rw [absorptionIndex_eq_max_sup' V hV hK s, max_le_iff]
      have hn1_nn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      refine ⟨by nlinarith, ?_⟩
      rw [Finset.sup'_le_iff]
      intro y hyV
      rw [Finset.sup'_le_iff]
      intro j _
      by_cases hj : lagrangePoly s j y < 0
      · let N : Finset (Fin (n + 1)) :=
          Finset.univ.filter fun k : Fin (n + 1) ↦ lagrangePoly s k y < 0
        have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hsingle : -lagrangePoly s j y ≤ ∑ k ∈ N, (-lagrangePoly s k y) :=
          Finset.single_le_sum (fun k hk ↦ neg_nonneg.mpr (Finset.mem_filter.mp hk).2.le) hjN
        have hsum_y : ∑ k : Fin (n + 1), |lagrangePoly s k y| ≤ ‖interpProjector s hs‖ := by
          rw [norm_interpProjector_eq_sup'_vertices V hV hK s hs]
          exact Finset.le_sup' (fun z ↦ ∑ k : Fin (n + 1), |lagrangePoly s k z|) hyV
        have h2 := sum_abs_sub_one_eq_two_mul_sum_neg s y
        change (∑ k : Fin (n + 1), |lagrangePoly s k y|) - 1 = 2 * ∑ k ∈ N, (-lagrangePoly s k y)
          at h2
        have hneg_le : -lagrangePoly s j y ≤ (‖interpProjector s hs‖ - 1) / 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hneg_le hn1_nn]
      · have hge0 : 0 ≤ lagrangePoly s j y := not_lt.mp hj
        nlinarith
    have hge' : ((n : ℝ) + 1) / 2 * (‖interpProjector s hs‖ - 1) + 1 ≤ absorptionIndex K s := by
      simpa using hge
    exact le_antisymm hle hge'

private lemma unitCubeVertices_card (n : ℕ) : (unitCubeVertices n).card = 2 ^ n := by
  classical
  rw [unitCubeVertices_def, Finset.card_image_of_injective]
  · simp [Fintype.card_bool, Fintype.card_fin]
  · intro f g h
    funext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h
    change (if f i then (1 : ℝ) else 0) = if g i then 1 else 0 at hi
    cases hf : f i <;> cases hg : g i <;> simp_all

private lemma add_one_lt_two_pow {n : ℕ} (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 ≤ k + 1 := by omega
        _ ≤ 2 ^ k := le_of_lt ih
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- In dimension $n \ge 2$, every $n$-simplex $S \subset Q_n$ has interpolation projector norm
strictly greater than $1$ (since $Q_n$ has $2^n > n + 1$ extreme vertices). -/
theorem one_lt_norm_interpProjector_unitCube {n : ℕ} (hn : 2 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ unitCube n) :
    1 < ‖interpProjector (K := unitCube n) s hs‖ := by
  classical
  by_contra hle
  push Not at hle
  have hsub : unitCubeVertices n ⊆ Finset.univ.image s.points := by
    intro x hx
    have hsum_le : ∑ j : Fin (n + 1), |lagrangePoly s j x| ≤ 1 := by
      calc ∑ j : Fin (n + 1), |lagrangePoly s j x|
          ≤ ‖interpProjector (K := unitCube n) s hs‖ :=
            sum_abs_lagrangePoly_le_norm s hs
              (unitCubeVertices_subset_unitCube n (Finset.mem_coe.mpr hx))
        _ ≤ 1 := hle
    have hnonneg : ∀ j : Fin (n + 1), 0 ≤ lagrangePoly s j x := fun j ↦ by
      by_contra hneg
      push Not at hneg
      have h2 := sum_abs_sub_one_eq_two_mul_sum_neg s x
      have hpos : 0 < -lagrangePoly s j x := neg_pos.mpr hneg
      have hjmem : j ∈ Finset.univ.filter fun k : Fin (n + 1) ↦ lagrangePoly s k x < 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩
      have hsingle := Finset.single_le_sum
        (fun k hk ↦ neg_nonneg.mpr (Finset.mem_filter.mp hk).2.le) hjmem
      linarith
    have hpos_j : ∃ j : Fin (n + 1), 0 < lagrangePoly s j x := by
      by_contra hall
      push Not at hall
      have hzero : ∑ j : Fin (n + 1), lagrangePoly s j x = 0 :=
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hnonneg j)
      linarith [sum_lagrangePoly_eq_one s x]
    rcases hpos_j with ⟨j₀, hj₀⟩
    have hpt_eq : s.points j₀ = x := by
      ext i
      have hxi := (mem_unitCubeVertices_iff.mp hx) i
      have hcoord : ∑ j : Fin (n + 1), lagrangePoly s j x * s.points j i = x i := by
        have h := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
          (sum_lagrangePoly_smul_points s x)
        rw [WithLp.ofLp_sum, Finset.sum_apply] at h
        simpa using h
      have hpts_icc : ∀ j : Fin (n + 1), 0 ≤ s.points j i ∧ s.points j i ≤ 1 := fun j ↦
        (mem_unitCube_iff.mp (hs j)) i
      rcases hxi with h0 | h1
      · rw [h0] at hcoord ⊢
        have hge := Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (hnonneg j) (hpts_icc j).1) (Finset.mem_univ j₀)
        have hprod0 : lagrangePoly s j₀ x * s.points j₀ i = 0 :=
          le_antisymm (hcoord ▸ hge) (mul_nonneg (hnonneg j₀) (hpts_icc j₀).1)
        exact (mul_eq_zero.mp hprod0).resolve_left hj₀.ne'
      · rw [h1] at hcoord ⊢
        have hdiff_sum : ∑ j : Fin (n + 1), lagrangePoly s j x * (1 - s.points j i) = 0 := by
          have h1s := sum_lagrangePoly_eq_one s x
          calc ∑ j : Fin (n + 1), lagrangePoly s j x * (1 - s.points j i)
              = (∑ j : Fin (n + 1), lagrangePoly s j x) -
                  ∑ j : Fin (n + 1), lagrangePoly s j x * s.points j i := by
                    rw [← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = 1 - 1 := by rw [h1s, hcoord]
            _ = 0 := by ring
        have hge := Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (hnonneg j) (sub_nonneg.mpr (hpts_icc j).2)) (Finset.mem_univ j₀)
        have hprod0 : lagrangePoly s j₀ x * (1 - s.points j₀ i) = 0 :=
          le_antisymm (hdiff_sum ▸ hge) (mul_nonneg (hnonneg j₀) (sub_nonneg.mpr (hpts_icc j₀).2))
        have hsub0 : 1 - s.points j₀ i = 0 := (mul_eq_zero.mp hprod0).resolve_left hj₀.ne'
        linarith
    exact Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, hpt_eq⟩
  have hcard : (unitCubeVertices n).card ≤ (Finset.univ.image s.points).card :=
    Finset.card_le_card hsub
  have hcard_im : (Finset.univ.image s.points).card ≤ n + 1 := by
    calc (Finset.univ.image s.points).card
        ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_image_le
      _ = n + 1 := by simp
  rw [unitCubeVertices_card] at hcard
  have hlt := add_one_lt_two_pow hn
  omega

/-- In dimension $n \ge 2$, every $n$-simplex $S \subset Q_n'$ has interpolation projector norm
strictly greater than $1$. -/
theorem one_lt_norm_interpProjector_symmCube {n : ℕ} (hn : 2 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ symmCube n) :
    1 < ‖interpProjector (K := symmCube n) s hs‖ := by
  let e := (unitToSymmCubeEquiv n).symm
  have him : e '' symmCube n = unitCube n := by
    rw [← unitToSymmCubeEquiv_image_unitCube]
    ext y
    simp only [Set.mem_image, e]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨unitToSymmCubeEquiv n y, ⟨y, hy, rfl⟩, AffineEquiv.symm_apply_apply _ y⟩
  have heq := norm_interpProjector_map_affineEquiv (K := symmCube n) (K' := unitCube n) e him s hs
  rw [← heq]
  exact one_lt_norm_interpProjector_unitCube hn _ _

/-- On the unit cube $Q_n$ in dimension $n \ge 2$, the absorption index attains its upper bound
$\frac{n + 1}{2}(\|P\|_{Q_n} - 1) + 1$ if and only if $Q_n$ has a $1$-vertex with respect to $S$. -/
theorem absorptionIndex_unitCube_eq_upper_iff_exists_oneVertex {n : ℕ} (hn : 2 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ unitCube n) :
    absorptionIndex (unitCube n) s =
        ((n : ℝ) + 1) / 2 * (‖interpProjector (K := unitCube n) s hs‖ - 1) + 1 ↔
      ∃ x, IsMuVertex (unitCubeVertices n) s hs 1 x :=
  absorptionIndex_eq_upper_iff_exists_oneVertex (unitCubeVertices n) (unitCubeVertices_nonempty n)
    (convexHull_unitCubeVertices n).symm s hs (one_lt_norm_interpProjector_unitCube hn s hs)

/-- On the symmetric cube $Q_n'$ in dimension $n \ge 2$, the absorption index attains its upper
bound $\frac{n + 1}{2}(\|P\|_{Q_n'} - 1) + 1$ if and only if $Q_n'$ has a $1$-vertex with respect
to $S$. -/
theorem absorptionIndex_symmCube_eq_upper_iff_exists_oneVertex {n : ℕ} (hn : 2 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ symmCube n) :
    absorptionIndex (symmCube n) s =
        ((n : ℝ) + 1) / 2 * (‖interpProjector (K := symmCube n) s hs‖ - 1) + 1 ↔
      ∃ x, IsMuVertex (symmCubeVertices n) s hs 1 x :=
  absorptionIndex_eq_upper_iff_exists_oneVertex (symmCubeVertices n) (symmCubeVertices_nonempty n)
    (convexHull_symmCubeVertices n).symm s hs (one_lt_norm_interpProjector_symmCube hn s hs)

/-- Erratum disproof for the $n = 1$ boundary case of the $1$-vertex characterization of equality
in Equation (12): for $S = Q_1 = [0, 1]$, the upper bound
$\xi(Q_1; S) = \frac{1 + 1}{2}(\|P\|_{Q_1} - 1) + 1 = 1$ holds with equality, yet $Q_1$ has no
$1$-vertex with respect to $S$. -/
theorem errata_dim_one_absorptionIndex_eq_upper_no_oneVertex :
    let s := stdCornerSimplex 1
    let hs := stdCornerSimplex_mem_unitCube 1
    absorptionIndex (unitCube 1) s =
        ((1 : ℝ) + 1) / 2 * (‖interpProjector (K := unitCube 1) s hs‖ - 1) + 1 ∧
      ¬ ∃ x, IsMuVertex (unitCubeVertices 1) s hs 1 x := by
  classical
  let s := stdCornerSimplex 1
  let hs := stdCornerSimplex_mem_unitCube 1
  have hcover : ∀ x ∈ unitCubeVertices 1, x = s.points 0 ∨ x = s.points 1 := by
    intro x hx
    rcases (mem_unitCubeVertices_iff.mp hx) 0 with h0 | h1
    · right
      ext i
      fin_cases i
      have hlast : s.points 1 = 0 := stdCornerSimplex_points_last 1
      simp [hlast, h0]
    · left
      ext i
      fin_cases i
      have hcast : s.points 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
        stdCornerSimplex_points_castSucc (0 : Fin 1)
      simp [hcast, h1, EuclideanSpace.single]
  have hnorm : ‖interpProjector (K := unitCube 1) s hs‖ = 1 := by
    apply le_antisymm
    · rw [norm_interpProjector_unitCube_eq_sup', Finset.sup'_le_iff]
      intro x hx
      rcases hcover x hx with rfl | rfl <;> simp [Fin.sum_univ_two]
    · exact one_le_norm_interpProjector s hs
  have hxi : absorptionIndex (unitCube 1) s = 1 := by
    rw [absorptionIndex_eq_max_sup' (unitCubeVertices 1) (unitCubeVertices_nonempty 1)
      (convexHull_unitCubeVertices 1).symm s]
    apply le_antisymm
    · rw [max_le_iff]
      refine ⟨le_rfl, ?_⟩
      rw [Finset.sup'_le_iff]
      intro x hx
      rw [Finset.sup'_le_iff]
      intro j _
      have hge0 : 0 ≤ lagrangePoly s j x := by
        rcases hcover x hx with rfl | rfl <;>
          (fin_cases j <;> simp)
      norm_num
      linarith
    · exact le_max_left _ _
  refine ⟨by rw [hxi, hnorm]; norm_num, ?_⟩
  rintro ⟨x, hx⟩
  rw [isMuVertex_def] at hx
  rcases hx with ⟨hxV, _, hcard⟩
  have hzero : (Finset.univ.filter fun j : Fin (1 + 1) ↦ lagrangePoly s j x < 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    push Not
    rcases hcover x hxV with rfl | rfl <;> (fin_cases j <;> simp)
  rw [hzero] at hcard
  omega

private lemma mem_symmCubeVertices_iff_mem_symmCube_and_norm_sq {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ symmCubeVertices n ↔ x ∈ symmCube n ∧ ‖x‖ ^ 2 = (n : ℝ) := by
  constructor
  · intro hx
    exact ⟨symmCubeVertices_subset_symmCube n (Finset.mem_coe.mpr hx),
      norm_sq_mem_symmCubeVertices hx⟩
  · rintro ⟨hx, hnorm⟩
    rw [mem_symmCubeVertices_iff]
    rw [mem_symmCube_iff] at hx
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    have hle : ∀ i : Fin n, (x i) ^ 2 ≤ 1 := fun i ↦ by
      have hi := hx i
      nlinarith
    have hsum_eq : ∑ i : Fin n, (1 - (x i) ^ 2) = 0 := by
      have hsq : ∑ i : Fin n, (x i) ^ 2 = (n : ℝ) := by
        simpa [Real.norm_eq_abs, sq_abs] using hnorm
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsq, sub_self]
    intro i
    have hge := Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (hle k)) (Finset.mem_univ i)
    have h0 : 1 - (x i) ^ 2 = 0 := le_antisymm (hsum_eq ▸ hge) (sub_nonneg.mpr (hle i))
    exact sq_eq_one_iff.mp (by linarith)

/-- Orthogonal symmetries of $Q_n'$ preserve the interpolation projector norm, the property of being
a $\mu$-vertex, and the count of $\mu$-vertices for every $\mu$. -/
theorem orthogonal_cube_equiv_preserves_norm_and_muVertices {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hU : U '' symmCube n = symmCube n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ symmCube n) (μ : ℕ) :
    let s' := s.map U.toLinearEquiv.toAffineEquiv.toAffineMap U.injective
    let hs' := fun j ↦ hU ▸ Set.mem_image_of_mem U (hs j)
    ‖interpProjector (K := symmCube n) s' hs'‖ = ‖interpProjector (K := symmCube n) s hs‖ ∧
      (∀ x, IsMuVertex (symmCubeVertices n) s' hs' μ (U x) ↔
        IsMuVertex (symmCubeVertices n) s hs μ x) ∧
      Nat.card {x // IsMuVertex (symmCubeVertices n) s' hs' μ x} =
        Nat.card {x // IsMuVertex (symmCubeVertices n) s hs μ x} := by
  let e := U.toLinearEquiv.toAffineEquiv
  let s' := s.map e.toAffineMap U.injective
  let hs' : ∀ j, s'.points j ∈ symmCube n := fun j ↦ hU ▸ Set.mem_image_of_mem U (hs j)
  have hnorm : ‖interpProjector (K := symmCube n) s' hs'‖ =
      ‖interpProjector (K := symmCube n) s hs‖ :=
    norm_interpProjector_map_affineEquiv (K := symmCube n) (K' := symmCube n) e hU s hs
  have hmemQ : ∀ x, U x ∈ symmCube n ↔ x ∈ symmCube n := fun x ↦ by
    constructor
    · intro hUx
      have him : U x ∈ U '' symmCube n := hU.symm ▸ hUx
      rcases him with ⟨y, hy, hyx⟩
      exact U.injective hyx ▸ hy
    · intro hx
      exact hU ▸ Set.mem_image_of_mem U hx
  have hmemV : ∀ x, U x ∈ symmCubeVertices n ↔ x ∈ symmCubeVertices n := fun x ↦ by
    rw [mem_symmCubeVertices_iff_mem_symmCube_and_norm_sq,
      mem_symmCubeVertices_iff_mem_symmCube_and_norm_sq, hmemQ, U.norm_map]
  have hiff : ∀ x, IsMuVertex (symmCubeVertices n) s' hs' μ (U x) ↔
      IsMuVertex (symmCubeVertices n) s hs μ x := fun x ↦ by
    have hlam : ∀ j, lagrangePoly s' j (U x) = lagrangePoly s j x := fun j ↦
      lagrangePoly_map_affineEquiv e s j x
    simp only [isMuVertex_def, hmemV, hnorm, hlam]
  refine ⟨hnorm, hiff, ?_⟩
  refine (Nat.card_congr
    { toFun := fun x ↦ ⟨U x.1, (hiff x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨U.symm y.1, (hiff (U.symm y.1)).mp (by simpa using y.2)⟩
      left_inv := fun x ↦ Subtype.ext (U.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (U.apply_symm_apply y.1) }).symm

/-! ### Sharpness ($n = 3, 15$) and Dimension-$1$ Erratum Disproof -/

/-- In dimension $3$, every regular $3$-simplex with vertices in $\mathrm{ver}(Q_3')$ achieves the
upper bound $\|P\|_{Q_3'} = \sqrt{3 + 1} = 2$. -/
theorem forall_regularSimplex_symmCube_norm_eq_sqrt_three
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hvert : ∀ j, s.points j ∈ symmCubeVertices 3) (hreg : IsRegularSimplex s) :
    ‖interpProjector (K := symmCube 3) s
      (fun j ↦ symmCubeVertices_subset_symmCube 3 (Finset.mem_coe.mpr (hvert j)))‖ =
        Real.sqrt (3 + 1) := by
  apply le_antisymm (theorem2_norm_le_sqrt s hvert hreg)
  let x : EuclideanSpace ℝ (Fin 3) := -(s.points 0)
  have hxV : x ∈ symmCubeVertices 3 := by
    rw [mem_symmCubeVertices_iff]
    intro i
    rcases (mem_symmCubeVertices_iff.mp (hvert 0)) i with h | h <;> simp [x, h]
  have hH := regularSimplex_symmCube_vertexMatrix_isHadamard s hvert hreg
  have hinv := regularSimplex_symmCube_vertexMatrix_inv s hvert hreg
  have hdot : ∀ j : Fin 4,
      ∑ c : Fin 4, vertexMatrix s j c * augVec x c = if j = 0 then -2 else 2 := by
    intro j
    have hmul := congr_fun (congr_fun hH.mul_conjTranspose j) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, Fintype.card_fin, smul_eq_mul] at hmul
    rw [Fin.sum_univ_castSucc] at hmul ⊢
    simp only [vertexMatrix_apply, augVec_castSucc, augVec_last, mul_one, x, PiLp.neg_apply,
      mul_neg, Finset.sum_neg_distrib] at hmul ⊢
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, mul_one] at hmul ⊢
      norm_num at hmul
      linarith
    · simp only [hj, ↓reduceIte, mul_zero] at hmul ⊢
      linarith
  have hlam : ∀ j : Fin 4, |lagrangePoly s j x| = 1 / 2 := fun j ↦ by
    rw [lagrangePoly_eq_vecMul, hinv, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul_transpose, Matrix.mulVec, dotProduct, hdot j]
    split_ifs <;> norm_num
  have hle := sum_abs_lagrangePoly_le_norm s
    (fun j ↦ symmCubeVertices_subset_symmCube 3 (Finset.mem_coe.mpr (hvert j)))
    (symmCubeVertices_subset_symmCube 3 (Finset.mem_coe.mpr hxV))
  have hsum_val : ∑ j : Fin 4, |lagrangePoly s j x| = Real.sqrt (3 + 1) := by
    simp only [hlam, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h4 : (3 : ℝ) + 1 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    norm_num
  have hle' : Real.sqrt (3 + 1) ≤ ‖interpProjector (K := symmCube 3) s
      (fun j ↦ symmCubeVertices_subset_symmCube 3 (Finset.mem_coe.mpr (hvert j)))‖ := by
    rwa [hsum_val] at hle
  simpa using hle'

private def hadamardTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 1

private lemma isHadamard_hadamardTwo : hadamardTwo.IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ (by rw [isRegular_iff_ne_zero]; norm_num)
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hadamardTwo, Unitary.mem_iff]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardTwo, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

private lemma hadamardTwo_lastCol (i : Fin 2) : hadamardTwo i (Fin.last 1) = 1 := by
  fin_cases i <;> simp [hadamardTwo]

private def bentTwo (p : Fin 2 × Fin 2) : ℝ := hadamardTwo p.1 p.2

private lemma bentTwo_mem (p : Fin 2 × Fin 2) : bentTwo p = 1 ∨ bentTwo p = -1 := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [bentTwo, hadamardTwo]

private lemma abs_sum_kronecker_bentTwo (a : Fin 2 × Fin 2) :
    |∑ b : Fin 2 × Fin 2, (hadamardTwo ⊗ₖ hadamardTwo) a b * bentTwo b| = 2 := by
  rcases a with ⟨a₀, a₁⟩
  fin_cases a₀ <;> fin_cases a₁ <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, bentTwo, hadamardTwo] <;> norm_num

/-- In dimension $3$, there exists a regular $3$-simplex inscribed in $Q_3'$ whose interpolation
projector achieves the upper bound $\|P\|_{Q_3'} = \sqrt{3 + 1} = 2$. -/
theorem exists_regularSimplex_symmCube_norm_eq_sqrt_three :
    ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
      (hvert : ∀ j, s.points j ∈ symmCubeVertices 3),
      IsRegularSimplex s ∧
        ‖interpProjector (K := symmCube 3) s
          (fun j ↦ symmCubeVertices_subset_symmCube 3 (Finset.mem_coe.mpr (hvert j)))‖ =
            Real.sqrt (3 + 1) := by
  let e4 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  let H4 : Matrix (Fin 4) (Fin 4) ℝ := (hadamardTwo ⊗ₖ hadamardTwo).reindex e4 e4
  have hH4 : H4.IsHadamard :=
    (isHadamard_hadamardTwo.kronecker isHadamard_hadamardTwo).reindex e4 e4
  have he4_last : e4.symm (Fin.last 3) = (1, 1) := by decide
  have hcol4 : ∀ j : Fin 4, H4 j (Fin.last 3) = 1 := fun j ↦ by
    change (hadamardTwo ⊗ₖ hadamardTwo) (e4.symm j) (e4.symm (Fin.last 3)) = 1
    rw [he4_last, Matrix.kroneckerMap_apply]
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    rw [h1, hadamardTwo_lastCol, hadamardTwo_lastCol, mul_one]
  rcases simplex_of_hadamard_lastCol_ones H4 hH4 hcol4 with ⟨s, hvm, hvert, hreg, _⟩
  refine ⟨s, hvert, hreg, le_antisymm (theorem2_norm_le_sqrt s hvert hreg) ?_⟩
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ bentTwo (e4.symm i.castSucc))
  have hxV : x ∈ symmCubeVertices 3 := by
    rw [mem_symmCubeVertices_iff]
    intro i
    exact bentTwo_mem (e4.symm i.castSucc)
  have haug : ∀ c : Fin 4, augVec x c = bentTwo (e4.symm c) := fun c ↦ by
    refine Fin.lastCases ?_ ?_ c
    · rw [augVec_last, he4_last]; simp [bentTwo, hadamardTwo]
    · intro i; rw [augVec_castSucc]
  have hinv := regularSimplex_symmCube_vertexMatrix_inv s hvert hreg
  have hlam : ∀ j : Fin 4, |lagrangePoly s j x| = 1 / 2 := fun j ↦ by
    rw [lagrangePoly_eq_vecMul, hinv, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul_transpose, hvm, Matrix.mulVec, dotProduct]
    have hsum : ∑ c : Fin 4, H4 j c * augVec x c =
        ∑ b : Fin 2 × Fin 2, (hadamardTwo ⊗ₖ hadamardTwo) (e4.symm j) b * bentTwo b := by
      refine Fintype.sum_equiv e4.symm _ _ fun c ↦ ?_
      rw [haug c]
      rfl
    rw [hsum, abs_mul, abs_sum_kronecker_bentTwo]
    norm_num
  have hle := sum_abs_lagrangePoly_le_norm s
    (fun j ↦ symmCubeVertices_subset_symmCube 3 (Finset.mem_coe.mpr (hvert j)))
    (symmCubeVertices_subset_symmCube 3 (Finset.mem_coe.mpr hxV))
  have hsum_val : ∑ j : Fin 4, |lagrangePoly s j x| = Real.sqrt (3 + 1) := by
    simp only [hlam, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h4 : (3 : ℝ) + 1 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    norm_num
  linarith

/-- In dimension $15$, there exists a regular $15$-simplex inscribed in $Q_{15}'$ whose
interpolation projector achieves the upper bound $\|P\|_{Q_{15}'} = \sqrt{15 + 1} = 4$. -/
theorem exists_regularSimplex_symmCube_norm_eq_sqrt_fifteen :
    ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 15)) 15)
      (hvert : ∀ j, s.points j ∈ symmCubeVertices 15),
      IsRegularSimplex s ∧
        ‖interpProjector (K := symmCube 15) s
          (fun j ↦ symmCubeVertices_subset_symmCube 15 (Finset.mem_coe.mpr (hvert j)))‖ =
            Real.sqrt (15 + 1) := by
  let e4 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  let e16 : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ Fin 16 := (e4.prodCongr e4).trans finProdFinEquiv
  let H4' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := hadamardTwo ⊗ₖ hadamardTwo
  let H16 : Matrix (Fin 16) (Fin 16) ℝ := (H4' ⊗ₖ H4').reindex e16 e16
  have hH4' : H4'.IsHadamard := isHadamard_hadamardTwo.kronecker isHadamard_hadamardTwo
  have hH16 : H16.IsHadamard := (hH4'.kronecker hH4').reindex e16 e16
  have he16_last : e16.symm (Fin.last 15) = ((1, 1), (1, 1)) := by decide
  have hcol16 : ∀ j : Fin 16, H16 j (Fin.last 15) = 1 := fun j ↦ by
    change (H4' ⊗ₖ H4') (e16.symm j) (e16.symm (Fin.last 15)) = 1
    rw [he16_last, Matrix.kroneckerMap_apply]
    simp only [H4', Matrix.kroneckerMap_apply]
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    rw [h1, hadamardTwo_lastCol, hadamardTwo_lastCol, hadamardTwo_lastCol, hadamardTwo_lastCol]
    norm_num
  rcases simplex_of_hadamard_lastCol_ones H16 hH16 hcol16 with ⟨s, hvm, hvert, hreg, _⟩
  refine ⟨s, hvert, hreg, le_antisymm (theorem2_norm_le_sqrt s hvert hreg) ?_⟩
  let bent4 : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℝ := fun p ↦ bentTwo p.1 * bentTwo p.2
  let x : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2 (fun i : Fin 15 ↦ bent4 (e16.symm i.castSucc))
  have hxV : x ∈ symmCubeVertices 15 := by
    rw [mem_symmCubeVertices_iff]
    intro i
    change bentTwo (e16.symm i.castSucc).1 * bentTwo (e16.symm i.castSucc).2 = 1 ∨
      bentTwo (e16.symm i.castSucc).1 * bentTwo (e16.symm i.castSucc).2 = -1
    rcases bentTwo_mem (e16.symm i.castSucc).1 with h1 | h1 <;>
      rcases bentTwo_mem (e16.symm i.castSucc).2 with h2 | h2 <;>
      simp [h1, h2]
  have haug : ∀ c : Fin 16, augVec x c = bent4 (e16.symm c) := fun c ↦ by
    refine Fin.lastCases ?_ ?_ c
    · rw [augVec_last, he16_last]; simp [bent4, bentTwo, hadamardTwo]
    · intro i; rw [augVec_castSucc]
  have hinv := regularSimplex_symmCube_vertexMatrix_inv s hvert hreg
  have hlam : ∀ j : Fin 16, |lagrangePoly s j x| = 1 / 4 := fun j ↦ by
    rw [lagrangePoly_eq_vecMul, hinv, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul_transpose, hvm, Matrix.mulVec, dotProduct]
    have hsum : ∑ c : Fin 16, H16 j c * augVec x c =
        (∑ b₁ : Fin 2 × Fin 2, H4' (e16.symm j).1 b₁ * bentTwo b₁) *
          (∑ b₂ : Fin 2 × Fin 2, H4' (e16.symm j).2 b₂ * bentTwo b₂) := by
      calc ∑ c : Fin 16, H16 j c * augVec x c
          = ∑ b : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), (H4' ⊗ₖ H4') (e16.symm j) b * bent4 b := by
              refine Fintype.sum_equiv e16.symm _ _ fun c ↦ ?_
              rw [haug c]
              rfl
        _ = ∑ b₁ : Fin 2 × Fin 2, ∑ b₂ : Fin 2 × Fin 2,
              (H4' (e16.symm j).1 b₁ * bentTwo b₁) * (H4' (e16.symm j).2 b₂ * bentTwo b₂) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
              simp only [Matrix.kroneckerMap_apply, bent4]
              ring
        _ = _ := by rw [Finset.sum_mul_sum]
    rw [hsum, abs_mul, abs_mul, abs_sum_kronecker_bentTwo, abs_sum_kronecker_bentTwo]
    norm_num
  have hle := sum_abs_lagrangePoly_le_norm s
    (fun j ↦ symmCubeVertices_subset_symmCube 15 (Finset.mem_coe.mpr (hvert j)))
    (symmCubeVertices_subset_symmCube 15 (Finset.mem_coe.mpr hxV))
  have hsum_val : ∑ j : Fin 16, |lagrangePoly s j x| = Real.sqrt (15 + 1) := by
    simp only [hlam, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h16 : (15 : ℝ) + 1 = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
    norm_num
  linarith

/-- In dimension $1$, regular $1$-simplices inscribed in $Q_1' = [-1, 1]$ exist, and every such
simplex has interpolation projector norm $\|P\|_{Q_1'} = 1 < \sqrt{1 + 1}$, disproving the claim
that equality $\|P\|_{Q_n'} = \sqrt{n + 1}$ is attained at $n = 1$. -/
theorem errata_dim_one_regularSimplex_norm_lt_sqrt :
    (∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1,
      (∀ j, s.points j ∈ symmCubeVertices 1) ∧ IsRegularSimplex s) ∧
    ∀ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1)
      (hvert : ∀ j, s.points j ∈ symmCubeVertices 1),
      IsRegularSimplex s →
        ‖interpProjector (K := symmCube 1) s
          (fun j ↦ symmCubeVertices_subset_symmCube 1 (Finset.mem_coe.mpr (hvert j)))‖ = 1 ∧
        ‖interpProjector (K := symmCube 1) s
          (fun j ↦ symmCubeVertices_subset_symmCube 1 (Finset.mem_coe.mpr (hvert j)))‖ <
            Real.sqrt (1 + 1) := by
  constructor
  · rcases simplex_of_hadamard_lastCol_ones hadamardTwo isHadamard_hadamardTwo hadamardTwo_lastCol
      with ⟨s, _, hvert, hreg, _⟩
    exact ⟨s, hvert, hreg⟩
  · intro s hvert _
    have hne : s.points 0 ≠ s.points 1 := s.independent.injective.ne (by decide)
    have hcoord_ne : s.points 0 0 ≠ s.points 1 0 := by
      intro h
      apply hne
      ext i
      fin_cases i
      exact h
    have h0 := (mem_symmCubeVertices_iff.mp (hvert 0)) 0
    have h1 := (mem_symmCubeVertices_iff.mp (hvert 1)) 0
    have hcover : ∀ x ∈ symmCubeVertices 1, x = s.points 0 ∨ x = s.points 1 := by
      intro x hx
      have hxc := (mem_symmCubeVertices_iff.mp hx) 0
      rcases h0 with h0' | h0' <;> rcases h1 with h1' | h1'
      · exact absurd (h0'.trans h1'.symm) hcoord_ne
      · rcases hxc with h | h
        · left; ext i; fin_cases i; exact h.trans h0'.symm
        · right; ext i; fin_cases i; exact h.trans h1'.symm
      · rcases hxc with h | h
        · right; ext i; fin_cases i; exact h.trans h1'.symm
        · left; ext i; fin_cases i; exact h.trans h0'.symm
      · exact absurd (h0'.trans h1'.symm) hcoord_ne
    have hnorm_eq :
        ‖interpProjector (K := symmCube 1) s
          (fun j ↦ symmCubeVertices_subset_symmCube 1 (Finset.mem_coe.mpr (hvert j)))‖ = 1 := by
      apply le_antisymm
      · rw [norm_interpProjector_symmCube_eq_sup', Finset.sup'_le_iff]
        intro x hx
        rcases hcover x hx with rfl | rfl <;>
          simp [Fin.sum_univ_two]
      · exact one_le_norm_interpProjector s _
    refine ⟨hnorm_eq, ?_⟩
    rw [hnorm_eq]
    have hlt : (1 : ℝ) < (1 : ℝ) + 1 := by norm_num
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) hlt

end

end Papers.arxiv_2205_03658
