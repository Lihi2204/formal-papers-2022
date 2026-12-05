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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Maximum 0/1 Determinants, Simplex Volumes, and Hadamard–Barba Bounds (`arxiv-2205.03658`)

This module proves the determinant and volume bounds used in Mikhail Nevskii, *On Some Estimate
for the Norm of an Interpolation Projector* (`arXiv:2205.03658`), under standard Lean axioms:

- Multilinearity reduction: the determinant of any matrix with entries in $[0, 1]$, and of any
  vertex matrix of an $n$-simplex in $Q_n$, is bounded in absolute value by $h_n$.
- Volume–determinant identity $h_n = n! \nu_n$, positivity $\nu_n > 0$, and existence of a
  maximum-volume simplex in $Q_n$ with vertices in $\mathrm{ver}(Q_n)$ and one vertex at $0$.
- Divisibility of Hadamard numbers ($m = 1$, $m = 2$, or $4 \mid m$).
- The Hadamard bound $h_n \le (n + 1)^{(n + 1) / 2} / 2^n$ with equality if and only if
  $n + 1$ is an Hadamard number.
- The Barba (1933) bound $h_n \le n^{n / 2} \sqrt{2 n + 1} / 2^n$ for even $n$.
-/

namespace Papers.arxiv_2205_03658

public section

open scoped BigOperators Matrix

/-! ### Reduction of Real $[0, 1]$-Matrix Determinants to $\{0, 1\}$-Matrices -/

private lemma exists_updateEntry_bool_abs_det_ge {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) (hij : M i j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ b : Bool,
      let M' : Matrix (Fin k) (Fin k) ℝ :=
        Matrix.of fun r c ↦ if r = i ∧ c = j then (if b then 1 else 0) else M r c
      |M.det| ≤ |M'.det| := by
  let M₀ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun r c ↦ if r = i ∧ c = j then 0 else M r c
  let M₁ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun r c ↦ if r = i ∧ c = j then 1 else M r c
  let t : ℝ := M i j
  have ht0 : 0 ≤ t := hij.1
  have ht1 : t ≤ 1 := hij.2
  have hrow : M = M₀.updateRow i ((1 - t) • M₀ i + t • M₁ i) := by
    ext r c
    by_cases hr : r = i
    · subst hr
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M₀, M₁,
        Matrix.of_apply, true_and]
      by_cases hc : c = j
      · subst hc; simp [t]
      · simp [hc]; ring
    · simp [M₀, hr]
  have hM₁_eq : M₀.updateRow i (M₁ i) = M₁ := by
    ext r c
    by_cases hr : r = i
    · subst hr; simp [Matrix.updateRow_self]
    · simp [M₀, M₁, hr]
  have hdet : M.det = (1 - t) * M₀.det + t * M₁.det := by
    conv_lhs => rw [hrow]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      Matrix.updateRow_eq_self, hM₁_eq]
  have hbound : |M.det| ≤ max |M₀.det| |M₁.det| := by
    rw [hdet]
    calc |(1 - t) * M₀.det + t * M₁.det|
        ≤ |(1 - t) * M₀.det| + |t * M₁.det| := abs_add_le _ _
      _ = (1 - t) * |M₀.det| + t * |M₁.det| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      _ ≤ (1 - t) * max |M₀.det| |M₁.det| + t * max |M₀.det| |M₁.det| := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max |M₀.det| |M₁.det| := by ring
  rcases le_total |M₀.det| |M₁.det| with hle | hle
  · refine ⟨true, ?_⟩
    simpa [M₁, max_eq_right hle] using hbound
  · refine ⟨false, ?_⟩
    simpa [M₀, max_eq_left hle] using hbound

private lemma exists_zeroOne_on_finset_abs_det_ge {k : ℕ} (S : Finset (Fin k × Fin k))
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : ∀ p ∈ S, M p.1 p.2 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ N : Matrix (Fin k) (Fin k) ℝ,
      (∀ p ∈ S, N p.1 p.2 = 0 ∨ N p.1 p.2 = 1) ∧
      (∀ p ∉ S, N p.1 p.2 = M p.1 p.2) ∧
      |M.det| ≤ |N.det| := by
  classical
  induction S using Finset.induction_on generalizing M with
  | empty =>
    exact ⟨M, fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ ↦ rfl, le_rfl⟩
  | @insert p S' hp ih =>
    rcases exists_updateEntry_bool_abs_det_ge M p.1 p.2
        (hM p (Finset.mem_insert_self p S')) with ⟨b, hb⟩
    let M' : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun r c ↦ if r = p.1 ∧ c = p.2 then (if b then 1 else 0) else M r c
    have hM'_in : ∀ q ∈ S', M' q.1 q.2 ∈ Set.Icc (0 : ℝ) 1 := by
      intro q hq
      have hne : q ≠ p := fun hc ↦ hp (hc ▸ hq)
      have hnot : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
      simpa [M', hnot] using hM q (Finset.mem_insert_of_mem hq)
    rcases ih M' hM'_in with ⟨N, hN01, hNout, hNdet⟩
    refine ⟨N, ?_, ?_, le_trans hb hNdet⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · rw [hNout q hp]
        cases b <;> simp [M']
      · exact hN01 q hq'
    · intro q hq
      have hqp : q ≠ p := fun hc ↦ hq (hc ▸ Finset.mem_insert_self p S')
      have hqS' : q ∉ S' := fun hc ↦ hq (Finset.mem_insert_of_mem hc)
      have hnot : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ ↦ hqp (Prod.ext h1 h2)
      rw [hNout q hqS']
      simp [M', hnot]

private lemma abs_det_le_maxZeroOneDet_of_zero_or_one {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ i j, N i j = 0 ∨ N i j = 1) :
    |N.det| ≤ maxZeroOneDet n := by
  classical
  let A : Matrix (Fin n) (Fin n) Bool := Matrix.of fun i j ↦ decide (N i j = 1)
  have hA : zeroOneMatrix A = N := by
    ext i j
    rw [zeroOneMatrix_apply]
    rcases hN i j with h0 | h1
    · simp [A, h0]
    · simp [A, h1]
  rw [← hA]
  exact abs_det_zeroOneMatrix_le n A

/-- The absolute value of the determinant of any $n \times n$ matrix with entries in $[0, 1]$
is bounded by $h_n$. -/
theorem abs_det_le_maxZeroOneDet_of_mem_Icc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, M i j ∈ Set.Icc (0 : ℝ) 1) :
    |M.det| ≤ maxZeroOneDet n := by
  rcases exists_zeroOne_on_finset_abs_det_ge Finset.univ M
      (fun p _ ↦ hM p.1 p.2) with ⟨N, hN01, _, hNdet⟩
  exact le_trans hNdet (abs_det_le_maxZeroOneDet_of_zero_or_one N fun i j ↦
    hN01 (i, j) (Finset.mem_univ _))

/-- The absolute value of the vertex-matrix determinant of any $n$-simplex in $Q_n$ is
bounded by $h_n$. -/
theorem abs_det_vertexMatrix_le_maxZeroOneDet {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ unitCube n) :
    |(vertexMatrix s).det| ≤ maxZeroOneDet n := by
  classical
  let S : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p ↦ p.2 ≠ Fin.last n
  have hM : ∀ p ∈ S, vertexMatrix s p.1 p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    have hne : p.2 ≠ Fin.last n := (Finset.mem_filter.mp hp).2
    rcases Fin.exists_castSucc_eq.mpr hne with ⟨c, hc⟩
    rw [← hc, vertexMatrix_apply, augVec_castSucc]
    exact (mem_unitCube_iff.mp (hs p.1)) c
  rcases exists_zeroOne_on_finset_abs_det_ge S (vertexMatrix s) hM with ⟨N, hN01, hNout, hNdet⟩
  have hNlast : ∀ r : Fin (n + 1), N r (Fin.last n) = 1 := by
    intro r
    have hnot : (r, Fin.last n) ∉ S := by simp [S]
    rw [hNout (r, Fin.last n) hnot, vertexMatrix_apply, augVec_last]
  have hNfirst : ∀ (r : Fin (n + 1)) (c : Fin n),
      N r c.castSucc = 0 ∨ N r c.castSucc = 1 := by
    intro r c
    exact hN01 (r, c.castSucc) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.ne_of_lt (Fin.castSucc_lt_last c)⟩)
  let flip : Fin n → Bool := fun c ↦ decide (N (Fin.last n) c.castSucc = 1)
  let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c ↦
      if r = c then
        Fin.lastCases (1 : ℝ) (fun k ↦ if flip k then -1 else 1) c
      else if r = Fin.last n then
        Fin.lastCases (0 : ℝ) (fun k ↦ if flip k then 1 else 0) c
      else 0
  have hRT_tri : Rᵀ.BlockTriangular id := by
    intro c r hcr
    have hne : r ≠ c := ne_of_lt hcr
    have hrlast : r ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hcr (Fin.le_last c))
    simp [R, hne, hrlast]
  have hR_abs_det : |R.det| = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hRT_tri, Finset.abs_prod]
    refine Finset.prod_eq_one fun c _ ↦ ?_
    simp only [Matrix.transpose_apply, R, Matrix.of_apply, ite_true]
    refine Fin.lastCases ?_ (fun k ↦ ?_) c
    · simp
    · simp only [Fin.lastCases_castSucc]
      cases flip k <;> norm_num
  let N' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := N * R
  have hN'_entry_cast : ∀ (r : Fin (n + 1)) (k : Fin n),
      N' r k.castSucc = if flip k then 1 - N r k.castSucc else N r k.castSucc := by
    intro r k
    change (N * R) r k.castSucc = _
    rw [Matrix.mul_apply, Finset.sum_eq_add k.castSucc (Fin.last n)]
    · have hkne : k.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last k)
      simp only [R, Matrix.of_apply, ite_true, hkne.symm, ite_false, Fin.lastCases_castSucc,
        hNlast]
      cases flip k
      · simp
      · simp; ring
    · exact Fin.ne_of_lt (Fin.castSucc_lt_last k)
    · intro l _ hl
      simp [R, hl.1, hl.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hN'_entry_last : ∀ r : Fin (n + 1), N' r (Fin.last n) = 1 := by
    intro r
    change (N * R) r (Fin.last n) = 1
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
    · simp [R, hNlast]
    · intro l _ hl; simp [R, hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hN'_last_row : ∀ k : Fin n, N' (Fin.last n) k.castSucc = 0 := by
    intro k
    rw [hN'_entry_cast]
    rcases hNfirst (Fin.last n) k with h0 | h1
    · simp [flip, h0]
    · simp [flip, h1]
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ N' i.castSucc j.castSucc
  have hN'_det : N'.det = A.det := by
    rw [Matrix.det_succ_row N' (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · simp only [Fin.val_last, Fin.succAbove_last, hN'_entry_last, mul_one]
      have hsign : (-1 : ℝ) ^ (n + n) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul]
      rfl
    · intro c _ hc
      rcases Fin.exists_castSucc_eq.mpr hc with ⟨k, rfl⟩
      simp [hN'_last_row k]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA01 : ∀ i j : Fin n, A i j = 0 ∨ A i j = 1 := by
    intro i j
    change N' i.castSucc j.castSucc = 0 ∨ N' i.castSucc j.castSucc = 1
    rw [hN'_entry_cast]
    rcases hNfirst i.castSucc j with h0 | h1
    · cases flip j <;> simp [h0]
    · cases flip j <;> simp [h1]
  calc |(vertexMatrix s).det|
      ≤ |N.det| := hNdet
    _ = |N'.det| := by rw [show N' = N * R from rfl, Matrix.det_mul, abs_mul, hR_abs_det, mul_one]
    _ = |A.det| := by rw [hN'_det]
    _ ≤ maxZeroOneDet n := abs_det_le_maxZeroOneDet_of_zero_or_one A hA01

/-! ### Volume–Determinant Identity ($h_n = n! \nu_n$) and Maximum-Volume Simplices -/

private lemma exists_simplex_vertex_zero_of_zeroOne {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (hdet : (zeroOneMatrix A).det ≠ 0) :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      (∀ j, s.points j ∈ unitCubeVertices n) ∧
      s.points (Fin.last n) = 0 ∧
      |(vertexMatrix s).det| = |(zeroOneMatrix A).det| := by
  let pts : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.lastCases (0 : EuclideanSpace ℝ (Fin n))
      (fun i : Fin n ↦ WithLp.toLp 2 (fun j : Fin n ↦ zeroOneMatrix A i j))
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hcomb
    have hlin : ∑ j : Fin (n + 1), w j • pts j = 0 := by
      simpa [Finset.univ.weightedVSub_eq_linear_combination hw] using hcomb
    have hmul : (zeroOneMatrix A)ᵀ *ᵥ (fun i : Fin n ↦ w i.castSucc) = 0 := by
      ext c
      have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v c) hlin
      rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_castSucc] at hc
      have hlast : (w (Fin.last n) • pts (Fin.last n)).ofLp c = 0 := by
        simp [pts]
      rw [hlast, add_zero] at hc
      simpa [Matrix.mulVec, dotProduct, pts, mul_comm] using hc
    have hdetT : (zeroOneMatrix A)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hcast : ∀ i : Fin n, w i.castSucc = 0 := by
      have hzero : (fun i : Fin n ↦ w i.castSucc) = 0 := by
        calc (fun i : Fin n ↦ w i.castSucc)
            = ((zeroOneMatrix A)ᵀ⁻¹ * (zeroOneMatrix A)ᵀ) *ᵥ (fun i : Fin n ↦ w i.castSucc) := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT), Matrix.one_mulVec]
          _ = (zeroOneMatrix A)ᵀ⁻¹ *ᵥ ((zeroOneMatrix A)ᵀ *ᵥ (fun i : Fin n ↦ w i.castSucc)) := by
              rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hmul, Matrix.mulVec_zero]
      exact fun i ↦ congr_fun hzero i
    intro j
    refine Fin.lastCases ?_ hcast j
    rw [Fin.sum_univ_castSucc] at hw
    have hsum0 : ∑ i : Fin n, w i.castSucc = 0 := Finset.sum_eq_zero fun i _ ↦ hcast i
    linarith
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n := ⟨pts, hind⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · intro j
    rw [mem_unitCubeVertices_iff]
    intro c
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · left; simp [s, pts]
    · simp only [s, pts, Fin.lastCases_castSucc, WithLp.ofLp_toLp, zeroOneMatrix_apply]
      cases A i c <;> simp
  · simp [s, pts]
  · have hdet_eq : (vertexMatrix s).det = (zeroOneMatrix A).det := by
      rw [Matrix.det_succ_row (vertexMatrix s) (Fin.last n), Finset.sum_eq_single (Fin.last n)]
      · simp only [Fin.val_last, Fin.succAbove_last, vertexMatrix_apply, augVec_last, mul_one]
        have hsign : (-1 : ℝ) ^ (n + n) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [hsign, one_mul]
        congr 1
        ext i j
        simp [s, pts]
      · intro c _ hc
        rcases Fin.exists_castSucc_eq.mpr hc with ⟨k, rfl⟩
        simp [s, pts]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdet_eq]

private lemma bddAbove_simplex_volumes (n : ℕ) :
    BddAbove {v : ℝ | ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      (∀ j, s.points j ∈ unitCube n) ∧ s.volume = v} := by
  refine ⟨maxZeroOneDet n / (n.factorial : ℝ), ?_⟩
  rintro v ⟨s, hs, rfl⟩
  rw [simplex_volume_eq_abs_det_div_factorial]
  exact div_le_div_of_nonneg_right (abs_det_vertexMatrix_le_maxZeroOneDet s hs) (by positivity)

/-- Every $n$-simplex contained in $Q_n$ has volume at most $\nu_n$. -/
theorem simplex_volume_le_maxSimplexVol {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ unitCube n) :
    s.volume ≤ maxSimplexVol n := by
  rw [maxSimplexVol_def]
  exact le_csSup (bddAbove_simplex_volumes n) ⟨s, hs, rfl⟩

/-- The maximum $0/1$ determinant $h_n$ and maximum simplex volume $\nu_n$ satisfy
$h_n = n! \nu_n$. -/
theorem maxZeroOneDet_eq_factorial_mul_maxSimplexVol (n : ℕ) :
    maxZeroOneDet n = (n.factorial : ℝ) * maxSimplexVol n := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hvol_eq : maxSimplexVol n = maxZeroOneDet n / (n.factorial : ℝ) := by
    apply le_antisymm
    · rw [maxSimplexVol_def]
      refine csSup_le ⟨(stdCornerSimplex n).volume, stdCornerSimplex n,
        stdCornerSimplex_mem_unitCube n, rfl⟩ ?_
      rintro v ⟨s, hs, rfl⟩
      rw [simplex_volume_eq_abs_det_div_factorial]
      exact div_le_div_of_nonneg_right (abs_det_vertexMatrix_le_maxZeroOneDet s hs) hfac.le
    · rcases exists_zeroOneMatrix_abs_det_eq n with ⟨A, hA⟩
      have hdet : (zeroOneMatrix A).det ≠ 0 := by
        intro h0
        have hpos := maxZeroOneDet_pos n
        rw [← hA, h0, abs_zero] at hpos
        exact lt_irrefl 0 hpos
      rcases exists_simplex_vertex_zero_of_zeroOne A hdet with ⟨s, hsV, _, hsdet⟩
      have hsQ : ∀ j, s.points j ∈ unitCube n := fun j ↦
        unitCubeVertices_subset_unitCube n (Finset.mem_coe.mpr (hsV j))
      calc maxZeroOneDet n / (n.factorial : ℝ)
          = |(vertexMatrix s).det| / (n.factorial : ℝ) := by rw [hsdet, hA]
        _ = s.volume := (simplex_volume_eq_abs_det_div_factorial s).symm
        _ ≤ maxSimplexVol n := simplex_volume_le_maxSimplexVol s hsQ
  rw [hvol_eq, mul_div_cancel₀ _ hfac.ne']

/-- The maximum volume $\nu_n$ of an $n$-simplex in $Q_n$ is strictly positive. -/
theorem maxSimplexVol_pos (n : ℕ) : 0 < maxSimplexVol n := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have h := maxZeroOneDet_eq_factorial_mul_maxSimplexVol n
  have hpos := maxZeroOneDet_pos n
  rw [h] at hpos
  exact pos_of_mul_pos_right hpos hfac.le

/-- Any $n$-simplex attaining the maximum volume $\nu_n$ has $|\det(\mathbf{S})| = h_n$. -/
theorem abs_det_vertexMatrix_eq_maxZeroOneDet_of_maxVol {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hvol : s.volume = maxSimplexVol n) :
    |(vertexMatrix s).det| = maxZeroOneDet n := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have h1 := simplex_volume_eq_abs_det_div_factorial s
  rw [hvol] at h1
  rw [maxZeroOneDet_eq_factorial_mul_maxSimplexVol, h1, mul_div_cancel₀ _ hfac.ne']

/-- There exists a maximum-volume $n$-simplex in $Q_n$ whose vertices lie in $\mathrm{ver}(Q_n)$
and whose last vertex is the origin $0$. -/
theorem exists_maxVolume_simplex_vertex_zero (n : ℕ) :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      (∀ j, s.points j ∈ unitCubeVertices n) ∧
      s.points (Fin.last n) = 0 ∧
      s.volume = maxSimplexVol n := by
  rcases exists_zeroOneMatrix_abs_det_eq n with ⟨A, hA⟩
  have hdet : (zeroOneMatrix A).det ≠ 0 := by
    intro h0
    have hpos := maxZeroOneDet_pos n
    rw [← hA, h0, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  rcases exists_simplex_vertex_zero_of_zeroOne A hdet with ⟨s, hsV, hs0, hsdet⟩
  refine ⟨s, hsV, hs0, ?_⟩
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [simplex_volume_eq_abs_det_div_factorial, hsdet, hA,
    maxZeroOneDet_eq_factorial_mul_maxSimplexVol, mul_div_cancel_left₀ _ hfac.ne']

/-! ### Divisibility of Hadamard Numbers -/

private lemma eq_one_or_neg_one_of_mem_unitary_real {x : ℝ} (hx : x ∈ unitary ℝ) :
    x = 1 ∨ x = -1 := by
  have hmul : x * x = 1 := by
    have h := (Unitary.mem_iff.mp hx).1
    simpa using h
  have hfac : (x - 1) * (x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linarith
  · right; linarith

private lemma mem_unitary_real_of_eq_one_or_neg_one {x : ℝ} (hx : x = 1 ∨ x = -1) :
    x ∈ unitary ℝ := by
  rw [Unitary.mem_iff]
  rcases hx with rfl | rfl <;> simp

/-- Every Hadamard number $m$ satisfies $m = 1$, $m = 2$, or $4 \mid m$. -/
theorem isHadamardNumber_order_div {m : ℕ} (hH : IsHadamardNumber m) :
    m = 1 ∨ m = 2 ∨ 4 ∣ m := by
  classical
  rcases Nat.lt_or_ge 2 m with hm | hm
  · right; right
    rw [isHadamardNumber_def] at hH
    rcases hH with ⟨H, hH⟩
    let Hℤ : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j ↦ if H i j = 1 then 1 else -1
    have hcast : ∀ i j, (Hℤ i j : ℝ) = H i j := by
      intro i j
      rcases eq_one_or_neg_one_of_mem_unitary_real (hH.apply_mem i j) with h1 | hm1
      · simp [Hℤ, h1]
      · simp [Hℤ, hm1, show (-1 : ℝ) ≠ 1 by norm_num]
    have hHℤ : Hℤ.IsHadamard := by
      refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_
      · intro i j
        rw [Unitary.mem_iff]
        dsimp only [Hℤ, Matrix.of_apply]
        split_ifs <;> simp
      · ext i j
        apply Int.cast_injective (α := ℝ)
        have h := congr_fun (congr_fun hH.mul_conjTranspose i) j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin] at h ⊢
        push_cast
        simpa [hcast] using h
      · rw [Fintype.card_fin]
        exact isRegular_iff_ne_zero'.mpr (by omega)
    simpa [Fintype.card_fin] using hHℤ.four_dvd_card (by simpa [Fintype.card_fin] using hm)
  · interval_cases m
    · right; right; exact dvd_zero 4
    · left; rfl
    · right; left; rfl

/-- Every Hadamard number $m \ge 2$ is even. -/
theorem isHadamardNumber_even {m : ℕ} (hH : IsHadamardNumber m) (hm : 2 ≤ m) :
    Even m := by
  rcases isHadamardNumber_order_div hH with rfl | rfl | ⟨k, rfl⟩
  · omega
  · exact ⟨1, rfl⟩
  · exact ⟨2 * k, by ring⟩

/-! ### Lifting $0/1$ Matrices to $\pm 1$ Matrices and Spectral Setup -/

private def liftPMOne {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦
    Fin.lastCases
      (Fin.lastCases (1 : ℝ) (fun _ ↦ -1) c)
      (fun i ↦ Fin.lastCases (1 : ℝ) (fun j ↦ 2 * zeroOneMatrix A i j - 1) c)
      r

private lemma liftPMOne_pmOne {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (r c : Fin (n + 1)) :
    liftPMOne A r c = 1 ∨ liftPMOne A r c = -1 := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) r
  · refine Fin.lastCases ?_ (fun j ↦ ?_) c
    · left; simp [liftPMOne]
    · right; simp [liftPMOne]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) c
    · left; simp [liftPMOne]
    · simp only [liftPMOne, Matrix.of_apply, Fin.lastCases_castSucc, zeroOneMatrix_apply]
      cases A i j
      · right; norm_num
      · left; norm_num

private lemma liftPMOne_det {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    (liftPMOne A).det = (2 : ℝ) ^ n * (zeroOneMatrix A).det := by
  let B := liftPMOne A
  let B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c ↦
      if r = Fin.last n then B (Fin.last n) c
      else B r c - B (Fin.last n) c
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r k ↦
      (if r = k then 1 else 0) + (if r ≠ Fin.last n ∧ k = Fin.last n then 1 else 0)
  have hLB : L * B' = B := by
    ext r c
    rw [Matrix.mul_apply]
    by_cases hr : r = Fin.last n
    · subst hr
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [L, B']
      · intro k _ hk; simp [L, hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_add r (Fin.last n)]
      · simp [L, B', hr]
      · exact hr
      · intro k _ hkr
        simp [L, Ne.symm hkr.1, hkr.2]
      · intro h; exact absurd (Finset.mem_univ r) h
      · intro h; exact absurd (Finset.mem_univ _) h
  have hL_tri : L.BlockTriangular id := by
    intro r k hk
    have hne : r ≠ k := ne_of_gt hk
    have hk_last : k ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hk (Fin.le_last r))
    simp [L, hne, hk_last]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_tri]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    by_cases hr : r = Fin.last n <;> simp [L, hr]
  have hdetB : B.det = B'.det := by
    rw [← hLB, Matrix.det_mul, hL_det, one_mul]
  rw [show (liftPMOne A).det = B.det from rfl, hdetB,
    Matrix.det_succ_column B' (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · simp only [Fin.val_last, Fin.succAbove_last]
    have hsign : (-1 : ℝ) ^ (n + n) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hlast : B' (Fin.last n) (Fin.last n) = 1 := by simp [B', B, liftPMOne]
    rw [hsign, hlast, one_mul, one_mul]
    have hsub : B'.submatrix Fin.castSucc Fin.castSucc = (2 : ℝ) • zeroOneMatrix A := by
      ext i j
      have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last i)
      simp only [Matrix.submatrix_apply, B', Matrix.of_apply, hne, ite_false, B, liftPMOne,
        Fin.lastCases_castSucc, Fin.lastCases_last, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsub, Matrix.det_smul, Fintype.card_fin]
  · intro r _ hr
    rcases Fin.exists_castSucc_eq.mpr hr with ⟨i, rfl⟩
    have h0 : B' i.castSucc (Fin.last n) = 0 := by
      simp [B', hr, B, liftPMOne]
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma gram_diag_eq_card {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) (i : Fin m) :
    (B * Bᴴ) i i = (m : ℝ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ j : Fin m, B i j * Bᴴ j i = 1 := by
    intro j
    rw [Matrix.conjTranspose_apply, star_trivial]
    rcases hB i j with h | h <;> simp [h]
  simp_rw [hterm]
  simp

private lemma gram_trace_eq_sq {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) :
    (B * Bᴴ).trace = (m : ℝ) ^ 2 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, gram_diag_eq_card B hB]
  simp [sq]

private lemma gram_det_eq_sq {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    (B * Bᴴ).det = B.det ^ 2 := by
  have hH : Bᴴ = Bᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hH, Matrix.det_mul, Matrix.det_transpose, sq]

private lemma pmOne_det_sq_le {m : ℕ} (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) :
    B.det ^ 2 ≤ (m : ℝ) ^ m := by
  by_cases h0 : B.det = 0
  · rw [h0, zero_pow two_ne_zero]
    positivity
  · let G : Matrix (Fin m) (Fin m) ℝ := B * Bᴴ
    have hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
    have hdet : ∏ i : Fin m, hG.eigenvalues i = B.det ^ 2 := by
      have h := hG.det_eq_prod_eigenvalues
      rw [gram_det_eq_sq] at h
      exact h.symm
    have htr : ∑ i : Fin m, hG.eigenvalues i = (m : ℝ) ^ 2 := by
      have h := hG.trace_eq_sum_eigenvalues
      rw [gram_trace_eq_sq B hB] at h
      exact h.symm
    have heig_pos : ∀ i : Fin m, 0 < hG.eigenvalues i := by
      intro i
      have hnn : 0 ≤ hG.eigenvalues i := Matrix.eigenvalues_self_mul_conjTranspose_nonneg B i
      have hne : hG.eigenvalues i ≠ 0 := by
        intro hzi
        have hprod0 : ∏ j : Fin m, hG.eigenvalues j = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hzi
        rw [hdet] at hprod0
        exact h0 (sq_eq_zero_iff.mp hprod0)
      exact lt_of_le_of_ne hnn hne.symm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlog_sum : ∑ i : Fin m, Real.log (hG.eigenvalues i / (m : ℝ)) ≤ 0 := by
      calc ∑ i : Fin m, Real.log (hG.eigenvalues i / (m : ℝ))
          ≤ ∑ i : Fin m, (hG.eigenvalues i / (m : ℝ) - 1) :=
            Finset.sum_le_sum fun i _ ↦
              Real.log_le_sub_one_of_pos (div_pos (heig_pos i) hm_pos)
        _ = (∑ i : Fin m, hG.eigenvalues i) / (m : ℝ) - (m : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div]
            simp
        _ = 0 := by rw [htr]; field_simp [hm_pos.ne']; ring
    have hprod_div : ∏ i : Fin m, (hG.eigenvalues i / (m : ℝ)) = B.det ^ 2 / (m : ℝ) ^ m := by
      rw [Finset.prod_div_distrib, hdet, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hlog_le : Real.log (B.det ^ 2 / (m : ℝ) ^ m) ≤ 0 := by
      rw [← hprod_div, Real.log_prod fun i _ ↦ (div_pos (heig_pos i) hm_pos).ne']
      exact hlog_sum
    have hdiv_le : B.det ^ 2 / (m : ℝ) ^ m ≤ 1 :=
      (Real.log_nonpos_iff (by positivity)).mp hlog_le
    exact (div_le_one (by positivity)).mp hdiv_le

private lemma pmOne_isHadamard_of_det_sq_eq {m : ℕ} (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) (heq : B.det ^ 2 = (m : ℝ) ^ m) :
    B.IsHadamard := by
  let G : Matrix (Fin m) (Fin m) ℝ := B * Bᴴ
  have hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hdet : ∏ i : Fin m, hG.eigenvalues i = (m : ℝ) ^ m := by
    have h := hG.det_eq_prod_eigenvalues
    rw [gram_det_eq_sq, heq] at h
    exact h.symm
  have htr : ∑ i : Fin m, hG.eigenvalues i = (m : ℝ) ^ 2 := by
    have h := hG.trace_eq_sum_eigenvalues
    rw [gram_trace_eq_sq B hB] at h
    exact h.symm
  have heig_pos : ∀ i : Fin m, 0 < hG.eigenvalues i := by
    intro i
    have hnn : 0 ≤ hG.eigenvalues i := Matrix.eigenvalues_self_mul_conjTranspose_nonneg B i
    have hne : hG.eigenvalues i ≠ 0 := by
      intro hzi
      have hprod0 : ∏ j : Fin m, hG.eigenvalues j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzi
      rw [hdet] at hprod0
      exact (pow_pos hm_pos m).ne' hprod0
    exact lt_of_le_of_ne hnn hne.symm
  have hdiff_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ hG.eigenvalues i / (m : ℝ) - 1 - Real.log (hG.eigenvalues i / (m : ℝ)) := by
    intro i _
    linarith [Real.log_le_sub_one_of_pos (div_pos (heig_pos i) hm_pos)]
  have hdiff_sum :
      ∑ i : Fin m, (hG.eigenvalues i / (m : ℝ) - 1 - Real.log (hG.eigenvalues i / (m : ℝ))) =
        0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, htr]
    have hlog_prod : ∑ i : Fin m, Real.log (hG.eigenvalues i / (m : ℝ)) = 0 := by
      rw [← Real.log_prod fun i _ ↦ (div_pos (heig_pos i) hm_pos).ne',
        Finset.prod_div_distrib, hdet, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        div_self (pow_pos hm_pos m).ne', Real.log_one]
    rw [hlog_prod]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hm_pos.ne']; ring
  have heig_eq : ∀ i : Fin m, hG.eigenvalues i = (m : ℝ) := by
    intro i
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_sum i (Finset.mem_univ i)
    have hdiv1 : hG.eigenvalues i / (m : ℝ) = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos (heig_pos i) hm_pos) hne
      linarith
    exact (div_eq_one_iff_eq hm_pos.ne').mp hdiv1
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) =
      (m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [heig_eq i]
    · simp [hij]
  have hG_eq : G = (m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hspec := hG.spectral_theorem
    rw [hdiag, map_smul, map_one] at hspec
    exact hspec
  refine Matrix.IsHadamard.of_mul_conjTranspose
    (fun i j ↦ mem_unitary_real_of_eq_one_or_neg_one (hB i j)) ?_ ?_
  · simpa [G, Fintype.card_fin] using hG_eq
  · rw [Fintype.card_fin]
    exact isRegular_iff_ne_zero.mpr hm_pos.ne'

private lemma rpow_half_sq_eq_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ ((k : ℝ) / 2)) ^ 2 = x ^ k := by
  rw [← Real.rpow_natCast (x ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul hx]
  norm_num

/-! ### Hadamard Bound and Equality Characterization (Equation 6) -/

/-- Hadamard's bound: $h_n \le (n + 1)^{(n + 1) / 2} / 2^n$. -/
theorem hadamard_det_bound (n : ℕ) :
    maxZeroOneDet n ≤ ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (2 : ℝ) ^ n := by
  rcases exists_zeroOneMatrix_abs_det_eq n with ⟨A, hA⟩
  rw [← hA]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [le_div_iff₀ h2pos]
  let B := liftPMOne A
  have hBdet : |B.det| = |(zeroOneMatrix A).det| * (2 : ℝ) ^ n := by
    rw [show B = liftPMOne A from rfl, liftPMOne_det, abs_mul,
      abs_of_pos h2pos, mul_comm]
  rw [← hBdet]
  have hsq : |B.det| ^ 2 ≤ (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ 2 := by
    rw [sq_abs]
    have hrhs : (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        rpow_half_sq_eq_pow (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity) (n + 1)
    rw [hrhs]
    exact pmOne_det_sq_le (Nat.succ_pos n) B (liftPMOne_pmOne A)
  nlinarith [abs_nonneg B.det,
    Real.rpow_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (((n : ℝ) + 1) / 2)]

/-- Equality holds in Hadamard's bound $h_n = (n + 1)^{(n + 1) / 2} / 2^n$ if and only if
$n + 1$ is an Hadamard number. -/
theorem hadamard_det_bound_eq_iff (n : ℕ) :
    maxZeroOneDet n = ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (2 : ℝ) ^ n ↔
      IsHadamardNumber (n + 1) := by
  classical
  rw [isHadamardNumber_def]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrhs_sq : (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      rpow_half_sq_eq_pow (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity) (n + 1)
  constructor
  · intro heq
    rcases exists_zeroOneMatrix_abs_det_eq n with ⟨A, hA⟩
    let B := liftPMOne A
    have hBabs : |B.det| = ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) := by
      rw [show B = liftPMOne A from rfl, liftPMOne_det, abs_mul, abs_of_pos h2pos, hA, heq,
        mul_div_cancel₀ _ h2pos.ne']
    have hBsq : B.det ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
      rw [← sq_abs, hBabs, hrhs_sq]
    exact ⟨B, pmOne_isHadamard_of_det_sq_eq (Nat.succ_pos n) B (liftPMOne_pmOne A) hBsq⟩
  · rintro ⟨H, hH⟩
    apply le_antisymm (hadamard_det_bound n)
    have hHpm : ∀ i j, H i j = 1 ∨ H i j = -1 := fun i j ↦
      eq_one_or_neg_one_of_mem_unitary_real (hH.apply_mem i j)
    let rSign : Fin (n + 1) → ℝ := fun i ↦ H i (Fin.last n)
    let H₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦ rSign i * H i j
    let cSign : Fin (n + 1) → ℝ :=
      Fin.lastCases (1 : ℝ) (fun j : Fin n ↦ -H₁ (Fin.last n) j.castSucc)
    let H₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦ H₁ i j * cSign j
    have hrSign_pm : ∀ i, rSign i = 1 ∨ rSign i = -1 := fun i ↦ hHpm i (Fin.last n)
    have hH₁_pm : ∀ i j, H₁ i j = 1 ∨ H₁ i j = -1 := by
      intro i j
      change rSign i * H i j = 1 ∨ rSign i * H i j = -1
      rcases hrSign_pm i with h1 | h1 <;> rcases hHpm i j with h2 | h2 <;> simp [h1, h2]
    have hcSign_pm : ∀ j, cSign j = 1 ∨ cSign j = -1 := by
      intro j
      refine Fin.lastCases (Or.inl (by simp [cSign])) (fun k ↦ ?_) j
      simp only [cSign, Fin.lastCases_castSucc]
      rcases hH₁_pm (Fin.last n) k.castSucc with h | h
      · right; simp [h]
      · left; simp [h]
    have hH₂_pm : ∀ i j, H₂ i j = 1 ∨ H₂ i j = -1 := by
      intro i j
      change H₁ i j * cSign j = 1 ∨ H₁ i j * cSign j = -1
      rcases hH₁_pm i j with h1 | h1 <;> rcases hcSign_pm j with h2 | h2 <;> simp [h1, h2]
    have hH₂_eq : H₂ = Matrix.diagonal rSign * H * Matrix.diagonal cSign := by
      ext i j
      simp [H₂, H₁, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hH₂_had : H₂.IsHadamard := by
      refine Matrix.IsHadamard.of_mul_conjTranspose
        (fun i j ↦ mem_unitary_real_of_eq_one_or_neg_one (hH₂_pm i j)) ?_ ?_
      · have hDc : Matrix.diagonal cSign * (Matrix.diagonal cSign)ᴴ = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
              Matrix.diagonal_apply, Matrix.one_apply, ite_true]
            rw [Finset.sum_eq_single i]
            · rcases hcSign_pm i with h | h <;> simp [h]
            · intro k _ hki; simp [hki.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
              Matrix.diagonal_apply, Matrix.one_apply, hij, ite_false]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            by_cases hik : i = k
            · subst hik; simp [Ne.symm hij]
            · simp [hik]
        have hDr : Matrix.diagonal rSign * (Matrix.diagonal rSign)ᴴ = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
              Matrix.diagonal_apply, Matrix.one_apply, ite_true]
            rw [Finset.sum_eq_single i]
            · rcases hrSign_pm i with h | h <;> simp [h]
            · intro k _ hki; simp [hki.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
              Matrix.diagonal_apply, Matrix.one_apply, hij, ite_false]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            by_cases hik : i = k
            · subst hik; simp [Ne.symm hij]
            · simp [hik]
        calc H₂ * H₂ᴴ
            = Matrix.diagonal rSign * H * (Matrix.diagonal cSign * (Matrix.diagonal cSign)ᴴ) *
                Hᴴ * (Matrix.diagonal rSign)ᴴ := by
              rw [hH₂_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal rSign * (H * Hᴴ) * (Matrix.diagonal rSign)ᴴ := by
              rw [hDc, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = (Fintype.card (Fin (n + 1)) : ℝ) •
                (Matrix.diagonal rSign * (Matrix.diagonal rSign)ᴴ) := by
              rw [hH.mul_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          _ = (Fintype.card (Fin (n + 1)) : ℝ) • 1 := by rw [hDr]
      · rw [Fintype.card_fin]
        exact isRegular_iff_ne_zero.mpr (by positivity)
    let A : Matrix (Fin n) (Fin n) Bool :=
      Matrix.of fun i j ↦ decide (H₂ i.castSucc j.castSucc = 1)
    have hH₂_lift : liftPMOne A = H₂ := by
      ext r c
      refine Fin.lastCases ?_ (fun i ↦ ?_) r
      · refine Fin.lastCases ?_ (fun j ↦ ?_) c
        · simp only [liftPMOne, Matrix.of_apply, Fin.lastCases_last, H₂, H₁, cSign, mul_one]
          rcases hrSign_pm (Fin.last n) with h | h <;> simp [rSign, h]
        · simp only [liftPMOne, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
            H₂, cSign]
          rcases hH₁_pm (Fin.last n) j.castSucc with h | h <;> simp [h]
      · refine Fin.lastCases ?_ (fun j ↦ ?_) c
        · simp only [liftPMOne, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
            H₂, H₁, cSign, mul_one]
          rcases hrSign_pm i.castSucc with h | h <;> simp [rSign, h]
        · simp only [liftPMOne, Matrix.of_apply, Fin.lastCases_castSucc, zeroOneMatrix_apply, A]
          rcases hH₂_pm i.castSucc j.castSucc with h | h
          · simp [h]; norm_num
          · simp [h, show (-1 : ℝ) ≠ 1 by norm_num]
    have hdet_sq : H₂.det ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
      have h := hH₂_had.det_mul_star_det
      simpa [sq, Fintype.card_fin] using h
    have hH₂_abs : |H₂.det| = ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) := by
      have hsq_eq : |H₂.det| ^ 2 = (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ 2 := by
        rw [sq_abs, hdet_sq, hrhs_sq]
      nlinarith [abs_nonneg H₂.det,
        Real.rpow_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (((n : ℝ) + 1) / 2)]
    have hAdet : |(zeroOneMatrix A).det| =
        ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) / (2 : ℝ) ^ n := by
      rw [eq_div_iff h2pos.ne', mul_comm, ← abs_of_pos h2pos, ← abs_mul,
        ← liftPMOne_det, hH₂_lift, hH₂_abs]
    rw [← hAdet]
    exact abs_det_zeroOneMatrix_le n A

/-! ### Barba (1933) Bound for Even $n$ (Equation 7) -/

private lemma gram_sq_trace_eq_sum_sq_eigenvalues {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    ((B * Bᴴ) * (B * Bᴴ)).trace =
      ∑ i : Fin m, (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues i ^ 2 := by
  let G : Matrix (Fin m) (Fin m) ℝ := B * Bᴴ
  have hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
  let U : Matrix (Fin m) (Fin m) ℝ := (hG.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal hG.eigenvalues
  have hspec : G = U * D * star U := by
    have h := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hGG : G * G = U * (D * D) * star U := by
    calc G * G = (U * D * star U) * (U * D * star U) := by rw [hspec]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  calc (G * G).trace
      = (U * (D * D) * star U).trace := by rw [hGG]
    _ = ((star U * U) * (D * D)).trace := by
        rw [Matrix.trace_mul_comm (U * (D * D)) (star U), Matrix.mul_assoc]
    _ = (D * D).trace := by rw [hUstarU, Matrix.one_mul]
    _ = ∑ i : Fin m, hG.eigenvalues i ^ 2 := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [D, Matrix.diagonal_mul_diagonal, sq]

private lemma gram_sq_trace_ge_of_odd {m : ℕ} (hodd : Odd m) (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) :
    (m : ℝ) ^ 3 + (m : ℝ) ^ 2 - (m : ℝ) ≤ ((B * Bᴴ) * (B * Bᴴ)).trace := by
  classical
  let G : Matrix (Fin m) (Fin m) ℝ := B * Bᴴ
  have hGsym : ∀ i j, G j i = G i j := by
    intro i j
    change (B * Bᴴ) j i = (B * Bᴴ) i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have htr : (G * G).trace = ∑ i : Fin m, ∑ j : Fin m, G i j ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hGsym i j, sq]
  rw [htr]
  have hoff : ∀ i j : Fin m, i ≠ j → (1 : ℝ) ≤ G i j ^ 2 := by
    intro i j _
    let z : Fin m → ℤ := fun k ↦ if B i k * B j k = 1 then 1 else -1
    have hz_cast : ∀ k, (z k : ℝ) = B i k * B j k := by
      intro k
      rcases hB i k with h1 | h1 <;> rcases hB j k with h2 | h2 <;>
        simp [z, h1, h2, show (-1 : ℝ) ≠ 1 by norm_num]
    have hG_cast : G i j = ((∑ k : Fin m, z k : ℤ) : ℝ) := by
      change ∑ k : Fin m, B i k * Bᴴ k j = _
      simp only [Matrix.conjTranspose_apply, star_trivial, Int.cast_sum, hz_cast]
    have hsum_ne : (∑ k : Fin m, z k) ≠ 0 := by
      let cnt : ℤ := ∑ k : Fin m, if B i k * B j k = 1 then (1 : ℤ) else 0
      have hrel : ∑ k : Fin m, z k = 2 * cnt - (m : ℤ) := by
        have hpt : ∀ k : Fin m, z k = 2 * (if B i k * B j k = 1 then (1 : ℤ) else 0) - 1 := by
          intro k; dsimp only [z]; split_ifs <;> norm_num
        simp_rw [hpt]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [cnt]
      rcases hodd with ⟨r, hr⟩
      omega
    have hsq_int : (1 : ℤ) ≤ (∑ k : Fin m, z k) ^ 2 := by
      have : (∑ k : Fin m, z k) ≤ -1 ∨ 1 ≤ (∑ k : Fin m, z k) := by omega
      rcases this with h | h <;> nlinarith
    rw [hG_cast]
    exact_mod_cast hsq_int
  have hrow : ∀ i : Fin m, (m : ℝ) ^ 2 + (m : ℝ) - 1 ≤ ∑ j : Fin m, G i j ^ 2 := by
    intro i
    have hGii : G i i = (m : ℝ) := gram_diag_eq_card B hB i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hGii]
    have hrest : ((m : ℝ) - 1) ≤ ∑ j ∈ Finset.univ.erase i, G i j ^ 2 := by
      calc (m : ℝ) - 1
          = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            rcases hodd with ⟨r, hr⟩
            rw [hr]; push_cast; ring
        _ ≤ ∑ j ∈ Finset.univ.erase i, G i j ^ 2 :=
            Finset.sum_le_sum fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
    linarith
  calc (m : ℝ) ^ 3 + (m : ℝ) ^ 2 - (m : ℝ)
      = ∑ _i : Fin m, ((m : ℝ) ^ 2 + (m : ℝ) - 1) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, G i j ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i

private lemma log_one_add_gt_sub_half_sq {t : ℝ} (ht : 0 < t) :
    t - t ^ 2 / 2 < Real.log (1 + t) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x + x ^ 2 / 2
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (x ^ 2 / (1 + x)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      simpa using h1.log h1x
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      have h2 := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      simpa using h2
    have hcomb : HasDerivAt f (1 / (1 + x) - 1 + x) x :=
      ((hlog.sub (hasDerivAt_id x)).add hsq).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [f])
    convert hcomb using 1
    field_simp [h1x]
    ring
  have hf_cont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_id)
      ((continuousOn_pow 2).div_const 2)
    exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx ↦ by
      linarith [Set.mem_Ici.mp hx]
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hf_deriv x hx).deriv]
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    positivity
  have h0lt : f 0 < f t := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0lt
  dsimp only [f] at h0lt
  linarith

private lemma barba_eigenvalue_prod_le {m : ℕ} (hm : 3 ≤ m) (μ : Fin m → ℝ)
    (hpos : ∀ i, 0 < μ i) (hsum : ∑ i : Fin m, μ i = (m : ℝ) ^ 2)
    (hsq : (m : ℝ) ^ 3 + (m : ℝ) ^ 2 - (m : ℝ) ≤ ∑ i : Fin m, μ i ^ 2) :
    ∏ i : Fin m, μ i ≤ ((m : ℝ) - 1) ^ (m - 1) * (2 * (m : ℝ) - 1) := by
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  by_cases hbig : ∃ i₀ : Fin m, 2 * (m : ℝ) - 1 ≤ μ i₀
  · rcases hbig with ⟨i₀, hi₀⟩
    let L : ℝ := μ i₀
    let rest : Finset (Fin m) := Finset.univ.erase i₀
    have hcard_rest : rest.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hrest_sum : ∑ i ∈ rest, μ i = (m : ℝ) ^ 2 - L := by
      have h := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i₀)
      linarith
    have hrest_nonempty : rest.Nonempty := Finset.card_pos.mp (by omega)
    have hS_pos : 0 < (m : ℝ) ^ 2 - L := by
      rw [← hrest_sum]
      exact Finset.sum_pos (fun i _ ↦ hpos i) hrest_nonempty
    let c : ℝ := ((m : ℝ) ^ 2 - L) / ((m : ℝ) - 1)
    have hc_pos : 0 < c := div_pos hS_pos hm1_pos
    have hlog_rest : ∑ i ∈ rest, Real.log (μ i / c) ≤ 0 := by
      calc ∑ i ∈ rest, Real.log (μ i / c)
          ≤ ∑ i ∈ rest, (μ i / c - 1) :=
            Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (div_pos (hpos i) hc_pos)
        _ = (∑ i ∈ rest, μ i) / c - (rest.card : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = 0 := by
            rw [hrest_sum, hcard_rest, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            dsimp only [c]
            field_simp [hm1_pos.ne', hS_pos.ne']
            ring
    have hprod_rest_div :
        ∏ i ∈ rest, (μ i / c) = (∏ i ∈ rest, μ i) / c ^ (m - 1) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard_rest]
    have hprod_rest_le : ∏ i ∈ rest, μ i ≤ c ^ (m - 1) := by
      have hlog : Real.log ((∏ i ∈ rest, μ i) / c ^ (m - 1)) ≤ 0 := by
        rw [← hprod_rest_div, Real.log_prod fun i _ ↦ (div_pos (hpos i) hc_pos).ne']
        exact hlog_rest
      have hle1 : (∏ i ∈ rest, μ i) / c ^ (m - 1) ≤ 1 :=
        (Real.log_nonpos_iff (div_nonneg (Finset.prod_nonneg fun i _ ↦ (hpos i).le)
          (pow_nonneg hc_pos.le _))).mp hlog
      exact (div_le_one (pow_pos hc_pos _)).mp hle1
    let Φ : ℝ → ℝ := fun x ↦ x * ((m : ℝ) ^ 2 - x) ^ (m - 1)
    have hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ
        (((m : ℝ) ^ 2 - x) ^ (m - 2) * ((m : ℝ) ^ 2 - (m : ℝ) * x)) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ ↦ (m : ℝ) ^ 2 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub ((m : ℝ) ^ 2)
      have h2 : HasDerivAt (fun y : ℝ ↦ ((m : ℝ) ^ 2 - y) ^ (m - 1))
          (((m - 1 : ℕ) : ℝ) * ((m : ℝ) ^ 2 - x) ^ (m - 1 - 1) * (-1)) x :=
        h1.pow (m - 1)
      have h3 : HasDerivAt Φ
          (1 * ((m : ℝ) ^ 2 - x) ^ (m - 1) +
            x * (((m - 1 : ℕ) : ℝ) * ((m : ℝ) ^ 2 - x) ^ (m - 1 - 1) * (-1))) x :=
        ((hasDerivAt_id x).mul h2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp [Φ])
      have hpow : ((m : ℝ) ^ 2 - x) ^ (m - 1) =
          ((m : ℝ) ^ 2 - x) ^ (m - 2) * ((m : ℝ) ^ 2 - x) := by
        rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
      have hsub : m - 1 - 1 = m - 2 := by omega
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      convert h3 using 1
      rw [hpow, hsub, hcast]
      ring
    have hΦ_anti : AntitoneOn Φ (Set.Icc (m : ℝ) ((m : ℝ) ^ 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact (continuous_id.mul ((continuous_const.sub continuous_id).pow (m - 1))).continuousOn
      · exact fun x _ ↦ (hΦ_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hΦ_deriv x).deriv]
        have hfac1 : 0 ≤ ((m : ℝ) ^ 2 - x) ^ (m - 2) := pow_nonneg (by linarith [hx.2]) _
        have hfac2 : (m : ℝ) ^ 2 - (m : ℝ) * x ≤ 0 := by nlinarith [hx.1]
        exact mul_nonpos_of_nonneg_of_nonpos hfac1 hfac2
    have hΦ_le : Φ L ≤ Φ (2 * (m : ℝ) - 1) :=
      hΦ_anti ⟨by linarith, by nlinarith⟩ ⟨by linarith, by linarith⟩ hi₀
    have hΦ_val : Φ (2 * (m : ℝ) - 1) =
        (2 * (m : ℝ) - 1) * ((m : ℝ) - 1) ^ (m - 1) * ((m : ℝ) - 1) ^ (m - 1) := by
      dsimp only [Φ]
      have hsq_eq : (m : ℝ) ^ 2 - (2 * (m : ℝ) - 1) = ((m : ℝ) - 1) ^ 2 := by ring
      rw [hsq_eq, ← pow_mul, mul_comm 2 (m - 1), pow_mul, sq]
      ring
    calc ∏ i : Fin m, μ i
        = L * ∏ i ∈ rest, μ i := (Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ i₀)).symm
      _ ≤ L * c ^ (m - 1) := mul_le_mul_of_nonneg_left hprod_rest_le (hpos i₀).le
      _ = Φ L / ((m : ℝ) - 1) ^ (m - 1) := by
          dsimp only [Φ, c]
          rw [div_pow, mul_div_assoc]
      _ ≤ Φ (2 * (m : ℝ) - 1) / ((m : ℝ) - 1) ^ (m - 1) :=
          div_le_div_of_nonneg_right hΦ_le (pow_nonneg hm1_pos.le _)
      _ = ((m : ℝ) - 1) ^ (m - 1) * (2 * (m : ℝ) - 1) := by
          rw [hΦ_val, mul_div_cancel_right₀ _ (pow_pos hm1_pos _).ne']
          ring
  · push Not at hbig
    let u : ℝ := (m : ℝ) - 1
    let v : ℝ := 2 * (m : ℝ) - 1
    have hu_pos : 0 < u := hm1_pos
    have hv_pos : 0 < v := by linarith
    have hvu : v - u = (m : ℝ) := by ring
    have hvu_pos : 0 < v - u := by linarith
    let a : ℝ := (Real.log (v / u) - (v - u) / u) / (v - u) ^ 2
    have ha_neg : a < 0 := by
      have hvune : v / u ≠ 1 := by
        intro hc
        have : v = u := (div_eq_one_iff_eq hu_pos.ne').mp hc
        linarith
      have hlt : Real.log (v / u) < v / u - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hv_pos hu_pos) hvune
      have hnum : Real.log (v / u) - (v - u) / u < 0 := by
        have : v / u - 1 = (v - u) / u := by field_simp [hu_pos.ne']
        linarith
      exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hvu_pos)
    have h2au2 : -2 * a * u ^ 2 < 1 := by
      let t : ℝ := (v - u) / u
      have ht_pos : 0 < t := div_pos hvu_pos hu_pos
      have h1t : 1 + t = v / u := by dsimp only [t]; field_simp [hu_pos.ne']; ring
      have hlogt := log_one_add_gt_sub_half_sq ht_pos
      rw [h1t] at hlogt
      have hkey : -2 * a * u ^ 2 = 2 * (t - Real.log (v / u)) / t ^ 2 := by
        dsimp only [a, t]
        field_simp [hu_pos.ne', hvu_pos.ne']
        ring
      rw [hkey, div_lt_one (sq_pos_of_pos ht_pos)]
      linarith
    let xStar : ℝ := 1 / (-2 * a * u)
    have h2au_pos : 0 < -2 * a * u := by nlinarith
    have hu_lt_xStar : u < xStar := by
      dsimp only [xStar]
      rw [lt_div_iff₀ h2au_pos]
      nlinarith
    let g : ℝ → ℝ := fun x ↦ Real.log x - (Real.log u + (x - u) / u + a * (x - u) ^ 2)
    have hg_u : g u = 0 := by simp [g]
    have hg_v : g v = 0 := by
      dsimp only [g, a]
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hvu_pos).ne', Real.log_div hv_pos.ne' hu_pos.ne']
      ring
    have hg_deriv : ∀ x : ℝ, 0 < x →
        HasDerivAt g ((x - u) * (-2 * a * u * x - 1) / (u * x)) x := by
      intro x hx
      have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
      have h2 : HasDerivAt (fun y : ℝ ↦ (y - u) / u) (1 / u) x := by
        simpa using ((hasDerivAt_id x).sub_const u).div_const u
      have h3 : HasDerivAt (fun y : ℝ ↦ a * (y - u) ^ 2) (a * (2 * (x - u))) x := by
        have hp : HasDerivAt (fun y : ℝ ↦ (y - u) ^ 2) (2 * (x - u) ^ (2 - 1) * 1) x :=
          ((hasDerivAt_id x).sub_const u).pow 2
        simpa using hp.const_mul a
      have h4 : HasDerivAt (fun y : ℝ ↦ Real.log u + (y - u) / u + a * (y - u) ^ 2)
          (0 + 1 / u + a * (2 * (x - u))) x :=
        (((hasDerivAt_const x (Real.log u)).add h2).add h3).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp)
      have h5 : HasDerivAt g (x⁻¹ - (0 + 1 / u + a * (2 * (x - u)))) x :=
        (h1.sub h4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [g])
      convert h5 using 1
      field_simp [hu_pos.ne', hx.ne']
      ring
    have hg_cont : ∀ s ⊆ Set.Ioi (0 : ℝ), ContinuousOn g s := by
      intro s hs
      refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.log continuousOn_id fun x hx ↦ (Set.mem_Ioi.mp (hs hx)).ne'
      · exact ((continuous_const.add ((continuous_id.sub continuous_const).div_const u)).add
          (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
    have hg_mono_left : MonotoneOn g (Set.Ioc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 u)
        (hg_cont _ Set.Ioc_subset_Ioi_self) ?_ ?_
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hg_deriv x hx.1).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hg_deriv x hx.1).deriv]
        have h1 : x - u ≤ 0 := by linarith [hx.2]
        have h2 : -2 * a * u * x - 1 ≤ 0 := by
          have : -2 * a * u * x ≤ -2 * a * u * u :=
            mul_le_mul_of_nonneg_left hx.2.le h2au_pos.le
          nlinarith
        exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2) (mul_pos hu_pos hx.1).le
    have hg_anti_mid : AntitoneOn g (Set.Icc u xStar) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u xStar)
        (hg_cont _ fun x hx ↦ lt_of_lt_of_le hu_pos hx.1) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hg_deriv x (lt_trans hu_pos hx.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg_deriv x (lt_trans hu_pos hx.1)).deriv]
        have h1 : 0 ≤ x - u := by linarith [hx.1]
        have h2 : -2 * a * u * x - 1 ≤ 0 := by
          have hmul : -2 * a * u * x ≤ -2 * a * u * xStar :=
            mul_le_mul_of_nonneg_left hx.2.le h2au_pos.le
          have hxS : -2 * a * u * xStar = 1 := by
            dsimp only [xStar]
            exact mul_one_div_cancel h2au_pos.ne'
          linarith
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2)
          (mul_pos hu_pos (lt_trans hu_pos hx.1)).le
    have hg_mono_right : MonotoneOn g (Set.Ici xStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici xStar)
        (hg_cont _ fun x hx ↦ lt_of_lt_of_le (lt_trans hu_pos hu_lt_xStar) hx) ?_ ?_
      · intro x hx
        rw [interior_Ici] at hx
        exact (hg_deriv x (lt_trans (lt_trans hu_pos hu_lt_xStar) hx)).differentiableAt
          |>.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hxpos : 0 < x := lt_trans (lt_trans hu_pos hu_lt_xStar) hx
        rw [(hg_deriv x hxpos).deriv]
        have h1 : 0 ≤ x - u := by linarith [hu_lt_xStar, Set.mem_Ioi.mp hx]
        have h2 : 0 ≤ -2 * a * u * x - 1 := by
          have hmul : -2 * a * u * xStar ≤ -2 * a * u * x :=
            mul_le_mul_of_nonneg_left (Set.mem_Ioi.mp hx).le h2au_pos.le
          have hxS : -2 * a * u * xStar = 1 := by
            dsimp only [xStar]
            exact mul_one_div_cancel h2au_pos.ne'
          linarith
        exact div_nonneg (mul_nonneg h1 h2) (mul_pos hu_pos hxpos).le
    have hg_nonpos : ∀ x : ℝ, 0 < x → x ≤ v → g x ≤ 0 := by
      intro x hx0 hxv
      rcases le_or_gt x u with hxu | hux
      · calc g x ≤ g u := hg_mono_left ⟨hx0, hxu⟩ ⟨hu_pos, le_rfl⟩ hxu
          _ = 0 := hg_u
      · rcases le_or_gt x xStar with hxs | hsx
        · calc g x ≤ g u := hg_anti_mid ⟨le_rfl, hu_lt_xStar.le⟩ ⟨hux.le, hxs⟩ hux.le
            _ = 0 := hg_u
        · calc g x ≤ g v := hg_mono_right hsx.le (le_trans hsx.le hxv) hxv
            _ = 0 := hg_v
    have hsum_log_le :
        ∑ i : Fin m, Real.log (μ i) ≤
          (m : ℝ) * Real.log u + (∑ i : Fin m, (μ i - u)) / u +
            a * ∑ i : Fin m, (μ i - u) ^ 2 := by
      have hterm : ∀ i : Fin m,
          Real.log (μ i) ≤ Real.log u + (μ i - u) / u + a * (μ i - u) ^ 2 := by
        intro i
        have hle := hg_nonpos (μ i) (hpos i) (hbig i).le
        dsimp only [g] at hle
        linarith
      calc ∑ i : Fin m, Real.log (μ i)
          ≤ ∑ i : Fin m, (Real.log u + (μ i - u) / u + a * (μ i - u) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (m : ℝ) * Real.log u + (∑ i : Fin m, (μ i - u)) / u +
              a * ∑ i : Fin m, (μ i - u) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
            simp
    have hsum_lin : ∑ i : Fin m, (μ i - u) = v - u := by
      rw [Finset.sum_sub_distrib, hsum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [u, v]; ring
    have hsum_quad : (v - u) ^ 2 ≤ ∑ i : Fin m, (μ i - u) ^ 2 := by
      have hexp : ∑ i : Fin m, (μ i - u) ^ 2 =
          (∑ i : Fin m, μ i ^ 2) - 2 * u * (∑ i : Fin m, μ i) + (m : ℝ) * u ^ 2 := by
        have hpt : ∀ i : Fin m, (μ i - u) ^ 2 = μ i ^ 2 - 2 * u * μ i + u ^ 2 := fun i ↦ by ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
      rw [hexp, hsum]
      dsimp only [u, v]
      nlinarith
    have hlog_final : ∑ i : Fin m, Real.log (μ i) ≤ Real.log (u ^ (m - 1) * v) := by
      have ha_mul : a * ∑ i : Fin m, (μ i - u) ^ 2 ≤ a * (v - u) ^ 2 :=
        mul_le_mul_of_nonpos_left hsum_quad ha_neg.le
      have hrhs_eq : (m : ℝ) * Real.log u + (v - u) / u + a * (v - u) ^ 2 =
          Real.log (u ^ (m - 1) * v) := by
        dsimp only [a]
        rw [div_mul_cancel₀ _ (sq_pos_of_pos hvu_pos).ne',
          Real.log_div hv_pos.ne' hu_pos.ne',
          Real.log_mul (pow_pos hu_pos _).ne' hv_pos.ne', Real.log_pow,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        ring
      rw [hsum_lin] at hsum_log_le
      linarith
    have hlog_prod : Real.log (∏ i : Fin m, μ i) ≤ Real.log (u ^ (m - 1) * v) := by
      rw [Real.log_prod fun i _ ↦ (hpos i).ne']
      exact hlog_final
    exact (Real.log_le_log_iff (Finset.prod_pos fun i _ ↦ hpos i)
      (mul_pos (pow_pos hu_pos _) hv_pos)).mp hlog_prod

/-- Barba's (1933) bound for even $n$: $h_n \le n^{n / 2} \sqrt{2 n + 1} / 2^n$. -/
theorem barba_det_bound {n : ℕ} (heven : Even n) :
    maxZeroOneDet n ≤ (n : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (2 * (n : ℝ) + 1) / (2 : ℝ) ^ n := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : maxZeroOneDet 0 = 1 := by
      rcases exists_zeroOneMatrix_abs_det_eq 0 with ⟨A, hA⟩
      rw [← hA]
      simp
    simp [h0]
  · have hn2 : 2 ≤ n := by
      rcases heven with ⟨k, hk⟩
      omega
    have hm3 : 3 ≤ n + 1 := by omega
    have hodd : Odd (n + 1) := heven.add_one
    rcases exists_zeroOneMatrix_abs_det_eq n with ⟨A, hA⟩
    rw [← hA]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ h2pos]
    let B := liftPMOne A
    have hBdet : |B.det| = |(zeroOneMatrix A).det| * (2 : ℝ) ^ n := by
      rw [show B = liftPMOne A from rfl, liftPMOne_det, abs_mul, abs_of_pos h2pos, mul_comm]
    rw [← hBdet]
    have hBne : B.det ≠ 0 := by
      intro h0
      have hpos := maxZeroOneDet_pos n
      rw [← hA] at hpos
      have hmul0 : |(zeroOneMatrix A).det| * (2 : ℝ) ^ n = 0 := by
        rw [← hBdet, h0, abs_zero]
      exact (mul_pos hpos h2pos).ne' hmul0
    let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := B * Bᴴ
    have hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
    have hprod : ∏ i : Fin (n + 1), hG.eigenvalues i = B.det ^ 2 := by
      have h := hG.det_eq_prod_eigenvalues
      rw [gram_det_eq_sq] at h
      exact h.symm
    have htr : ∑ i : Fin (n + 1), hG.eigenvalues i = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have h := hG.trace_eq_sum_eigenvalues
      rw [gram_trace_eq_sq B (liftPMOne_pmOne A)] at h
      exact h.symm
    have heig_pos : ∀ i : Fin (n + 1), 0 < hG.eigenvalues i := by
      intro i
      have hnn := Matrix.eigenvalues_self_mul_conjTranspose_nonneg B i
      have hne : hG.eigenvalues i ≠ 0 := by
        intro hzi
        have h0 := Finset.prod_eq_zero (Finset.mem_univ i) hzi
        rw [hprod] at h0
        exact hBne (sq_eq_zero_iff.mp h0)
      exact lt_of_le_of_ne hnn hne.symm
    have hsq_sum : ((n + 1 : ℕ) : ℝ) ^ 3 + ((n + 1 : ℕ) : ℝ) ^ 2 - ((n + 1 : ℕ) : ℝ) ≤
        ∑ i : Fin (n + 1), hG.eigenvalues i ^ 2 := by
      rw [← gram_sq_trace_eq_sum_sq_eigenvalues B]
      exact gram_sq_trace_ge_of_odd hodd B (liftPMOne_pmOne A)
    have hbarba_sq : B.det ^ 2 ≤ (n : ℝ) ^ n * (2 * (n : ℝ) + 1) := by
      have h := barba_eigenvalue_prod_le hm3 hG.eigenvalues heig_pos htr hsq_sum
      rw [hprod, Nat.add_sub_cancel] at h
      have h1 : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
      have h2 : 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 1 := by push_cast; ring
      rw [h1, h2] at h
      exact h
    have hrhs_nn : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (2 * (n : ℝ) + 1) := by positivity
    have hrhs_sq : ((n : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (2 * (n : ℝ) + 1)) ^ 2 =
        (n : ℝ) ^ n * (2 * (n : ℝ) + 1) := by
      rw [mul_pow, rpow_half_sq_eq_pow (by positivity : (0 : ℝ) ≤ n) n,
        Real.sq_sqrt (by positivity)]
    have hsq_le : |B.det| ^ 2 ≤
        ((n : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (2 * (n : ℝ) + 1)) ^ 2 := by
      rw [sq_abs, hrhs_sq]
      exact hbarba_sq
    nlinarith [abs_nonneg B.det]

end

end Papers.arxiv_2205_03658
