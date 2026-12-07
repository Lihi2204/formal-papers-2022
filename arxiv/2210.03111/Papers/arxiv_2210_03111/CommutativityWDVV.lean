module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2210_03111.PrepotentialDefs

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Commutativity Equations and WDVV Equations

This module formalizes Section 6 of Maali Alkadhem and Misha Feigin,
*Commutativity equations and their trigonometric solutions* (`arXiv:2210.03111v1`), proving under
standard Lean axioms that under the full-rank condition on the $(N - 1) \times N$ third-derivative
submatrix $P$, the signed-minor linear combination $B = \sum_k A^k F_k$ is proportional to the
identity matrix, is non-degenerate whenever a non-degenerate linear combination of the $F_k$
exists, and makes $F$ solve the metric WDVV equations $F_i B^{-1} F_j = F_j B^{-1} F_i$ as well as
the generalized WDVV equations and WDVV equations for any non-degenerate linear combination.

## Main declarations

- `Papers.«arxiv-2210.03111».reducedThirdDerivMatrix`,
  `Papers.«arxiv-2210.03111».metricCoeffVec`,
  `Papers.«arxiv-2210.03111».constructedMetricMatrix`: the $(N - 1) \times N$ submatrix $P$, the
  signed-minor coefficient vector $A^k$, and the metric matrix $B = \sum_k A^k F_k$.
- `Papers.«arxiv-2210.03111».commutatorTerm_sum_eq_zero`,
  `Papers.«arxiv-2210.03111».det_threeByThree_thirdPartial_eq_neg_sum`: Lemma 6.1 expressing a
  $3 \times 3$ determinant of third partial derivatives as a sum over $m \neq t$.
- `Papers.«arxiv-2210.03111».det_insertThirdDerivRow_eq_zero`: Lemma 6.2 proving singularity of the
  augmented matrix $Q$ with row $(F_{1rt}, \dots, F_{Nrt})$.
- `Papers.«arxiv-2210.03111».constructedMetricMatrix_offDiag_eq_zero`,
  `Papers.«arxiv-2210.03111».constructedMetricMatrix_diag_eq`,
  `Papers.«arxiv-2210.03111».constructedMetricMatrix_eq_smul_one`: Propositions 6.3, 6.4, and
  Theorem 6.5 proving $B = h I$.
- `Papers.«arxiv-2210.03111».satisfiesMetricWDVVAt_of_satisfiesMetricWDVVAt`,
  `Papers.«arxiv-2210.03111».satisfiesGeneralizedWDVVAt_iff_satisfiesMetricWDVVAt`: algebraic
  equivalence between the generalized WDVV equations and the metric WDVV equations for any
  non-degenerate linear combination $B = \sum_k A^k F_k$.
- `Papers.«arxiv-2210.03111».constructedMetricMatrix_eq_smul_one_ne_zero`,
  `Papers.«arxiv-2210.03111».satisfiesMetricWDVVAt_constructedMetricMatrix`,
  `Papers.«arxiv-2210.03111».satisfiesGeneralizedWDVVAt_of_commutativity`: Proposition 6.6,
  Theorem 6.7, and Remark 6.8.

## Source correspondence

- `\eqref{WDVV with metric B form}` equivalence
  (`main.tex:1456-1476`)
- `\eqref{ab entry}`, `\eqref{ij entry of FiFk}`, `\eqref{general formula of the metric}`,
  `\eqref{A_k in N-dim}` (`main.tex:1493-1570`)
- Lemma 6.1 `\label{property w.r.t FF. General entries}` (`main.tex:1581-1638`)
- Lemma 6.2 `\label{sinqular matrix for rt-entry}` (`main.tex:1642-1711`)
- Proposition 6.3 `\label{non-diagonal metric.N-dim}`,
  Proposition 6.4 `\label{diagonal metric.N-dim}`,
  Theorem 6.5 `\label{metric proportiona to idenity}` (`main.tex:1716-1917`)
- Proposition 6.6 `\label{non-deg linear combination of F}`,
  Theorem 6.7 `\label{F solves WDVV and FF}`, Remark 6.8 (`main.tex:1922-1973`)
-/

public section

namespace Papers.arxiv_2210_03111

open scoped BigOperators Matrix

noncomputable section

section SubmatrixAndCoeffs

variable {n : ℕ}

/-- The $n \times (n + 1)$ matrix $P$ with rows indexed by `Fin n` via `i₀.succAbove r` and
entries $P_{r,c} = F_{i_0, i_0.\mathrm{succAbove}(r), c}(x)$. -/
def reducedThirdDerivMatrix (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ : Fin (n + 1)) : Matrix (Fin n) (Fin (n + 1)) ℂ :=
  Matrix.of fun r c ↦ thirdPartial F x i₀ (i₀.succAbove r) c

@[simp]
theorem reducedThirdDerivMatrix_apply (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ : Fin (n + 1)) (r : Fin n) (c : Fin (n + 1)) :
    reducedThirdDerivMatrix F x i₀ r c = thirdPartial F x i₀ (i₀.succAbove r) c := by
  rfl

theorem reducedThirdDerivMatrix_def (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ : Fin (n + 1)) :
    reducedThirdDerivMatrix F x i₀ =
      Matrix.of fun r c ↦ thirdPartial F x i₀ (i₀.succAbove r) c := by
  rfl

/-- Signed minor vector $A^k = (-1)^k \det(P^{(k)})$ (matching $(-1)^{k+1}$ in 1-based indexing),
where $P^{(k)}$ removes the $k$-th column of $P$. -/
def metricCoeffVec (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ) (i₀ : Fin (n + 1))
    (k : Fin (n + 1)) : ℂ :=
  (-1 : ℂ) ^ (k : ℕ) * ((reducedThirdDerivMatrix F x i₀).submatrix id k.succAbove).det

@[simp]
theorem metricCoeffVec_apply (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ k : Fin (n + 1)) :
    metricCoeffVec F x i₀ k =
      (-1 : ℂ) ^ (k : ℕ) * ((reducedThirdDerivMatrix F x i₀).submatrix id k.succAbove).det := by
  rfl

theorem metricCoeffVec_def (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ : Fin (n + 1)) :
    metricCoeffVec F x i₀ = fun k : Fin (n + 1) ↦
      (-1 : ℂ) ^ (k : ℕ) * ((reducedThirdDerivMatrix F x i₀).submatrix id k.succAbove).det := by
  rfl

/-- Constructed metric matrix $B(x) = \sum_{k} A^k(x) F_k(x)$ associated with the submatrix $P$
at index $i_0$. -/
def constructedMetricMatrix (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ∑ k : Fin (n + 1), metricCoeffVec F x i₀ k • thirdDerivMatrix F x k

@[simp]
theorem constructedMetricMatrix_apply (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ i j : Fin (n + 1)) :
    constructedMetricMatrix F x i₀ i j =
      ∑ k : Fin (n + 1), metricCoeffVec F x i₀ k * thirdPartial F x k i j := by
  simp [constructedMetricMatrix, Matrix.sum_apply]

theorem constructedMetricMatrix_def (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ : Fin (n + 1)) :
    constructedMetricMatrix F x i₀ =
      ∑ k : Fin (n + 1), metricCoeffVec F x i₀ k • thirdDerivMatrix F x k := by
  rfl

/-- Laplace expansion along row $0$: $\sum_k q_k A^k$ equals the determinant of the matrix obtained
by placing row $q$ above the rows of $P$. -/
theorem sum_mul_metricCoeffVec_eq_det (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ : Fin (n + 1)) (q : Fin (n + 1) → ℂ) :
    ∑ k : Fin (n + 1), q k * metricCoeffVec F x i₀ k =
      (Matrix.of (Fin.cons q (reducedThirdDerivMatrix F x i₀))).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0 : Matrix.of (Fin.cons q (reducedThirdDerivMatrix F x i₀)) 0 k = q k := rfl
  have hsub : (Matrix.of (Fin.cons q (reducedThirdDerivMatrix F x i₀))).submatrix
      Fin.succ k.succAbove = (reducedThirdDerivMatrix F x i₀).submatrix id k.succAbove := by
    ext r c
    rfl
  rw [metricCoeffVec_apply, h0, hsub]
  ring

/-- The signed-minor contraction $\sum_k P_{r,k} A^k$ vanishes for every row $r$ of $P$. -/
theorem reducedThirdDerivMatrix_mulVec_metricCoeffVec (F : (Fin (n + 1) → ℂ) → ℂ)
    (x : Fin (n + 1) → ℂ) (i₀ : Fin (n + 1)) :
    reducedThirdDerivMatrix F x i₀ *ᵥ metricCoeffVec F x i₀ = 0 := by
  ext r
  simp only [Matrix.mulVec_apply, Pi.zero_apply]
  change ∑ k : Fin (n + 1), reducedThirdDerivMatrix F x i₀ r k * metricCoeffVec F x i₀ k = 0
  rw [sum_mul_metricCoeffVec_eq_det]
  exact Matrix.det_zero_of_row_eq (i := 0) (j := r.succ) (Fin.succ_ne_zero r).symm rfl

/-- When $F$ is $C^3$ at $x$, the $(i_0, m)$-entry of $B$ vanishes for every $m \neq i_0$. -/
theorem constructedMetricMatrix_row_eq_zero {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (i₀ : Fin (n + 1)) {m : Fin (n + 1)} (hm : m ≠ i₀) :
    constructedMetricMatrix F x i₀ i₀ m = 0 := by
  rcases Fin.exists_succAbove_eq hm with ⟨r, rfl⟩
  have hzero : ∑ k : Fin (n + 1),
      thirdPartial F x i₀ (i₀.succAbove r) k * metricCoeffVec F x i₀ k = 0 :=
    congrFun (reducedThirdDerivMatrix_mulVec_metricCoeffVec F x i₀) r
  rw [constructedMetricMatrix_apply]
  refine Eq.trans ?_ hzero
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm, thirdPartial_comm₁₃ hF k i₀ (i₀.succAbove r),
    thirdPartial_comm₁₂ hF (i₀.succAbove r) i₀ k]

/-- Replacing row $i_0$ of an $(n+1) \times (n+1)$ matrix whose remaining rows come from $P$
multiplies the determinant of `Fin.cons q P` by a sign $\pm 1$. -/
theorem det_updateRow_insertRow_eq_sign_mul (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ : Fin (n + 1)) (q : Fin (n + 1) → ℂ) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      (Matrix.of fun i j ↦
        if i = i₀ then q j else thirdPartial F x i₀ i j).det =
        ε * (Matrix.of (Fin.cons q (reducedThirdDerivMatrix F x i₀))).det := by
  classical
  let σ : Equiv.Perm (Fin (n + 1)) := i₀.cycleRange.symm
  have hσ0 : σ 0 = i₀ := Fin.cycleRange_symm_zero i₀
  have hσsucc : ∀ r : Fin n, σ r.succ = i₀.succAbove r := Fin.cycleRange_symm_succ i₀
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦ if i = i₀ then q j else thirdPartial F x i₀ i j
  have hperm : Q.submatrix σ id = Matrix.of (Fin.cons q (reducedThirdDerivMatrix F x i₀)) := by
    ext i j
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · change (if σ 0 = i₀ then q j else thirdPartial F x i₀ (σ 0) j) = q j
      rw [hσ0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · change (if σ r.succ = i₀ then q j else thirdPartial F x i₀ (σ r.succ) j) =
        thirdPartial F x i₀ (i₀.succAbove r) j
      rw [hσsucc r, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succAbove_ne i₀ r))]
  have hdet := Matrix.det_permute σ Q
  rw [hperm] at hdet
  let s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
  refine ⟨s, hs, ?_⟩
  rcases hs with hs1 | hs1
  · have hdet1 : (Matrix.of (Fin.cons q (reducedThirdDerivMatrix F x i₀))).det = Q.det := by
      simpa [s, hs1] using hdet
    change Q.det = s * (Matrix.of (Fin.cons q (reducedThirdDerivMatrix F x i₀))).det
    rw [hs1, hdet1, one_mul]
  · have hdet1 : (Matrix.of (Fin.cons q (reducedThirdDerivMatrix F x i₀))).det = -Q.det := by
      simpa [s, hs1] using hdet
    change Q.det = s * (Matrix.of (Fin.cons q (reducedThirdDerivMatrix F x i₀))).det
    rw [hs1, hdet1]
    ring

/-- The full-rank assumption $\mathrm{rank}(P) = n$ implies that the rows of $P$ are linearly
independent. -/
theorem reducedThirdDerivMatrix_linearIndependent_rows {F : (Fin (n + 1) → ℂ) → ℂ}
    {x : Fin (n + 1) → ℂ} {i₀ : Fin (n + 1)}
    (hrank : (reducedThirdDerivMatrix F x i₀).rank = n) :
    LinearIndependent ℂ (reducedThirdDerivMatrix F x i₀).row := by
  have hspan :
      Module.finrank ℂ (Submodule.span ℂ (Set.range (reducedThirdDerivMatrix F x i₀).row)) = n := by
    rw [← Matrix.rank_eq_finrank_span_row, hrank]
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, Fintype.card_fin]

/-- Under $\mathrm{rank}(P) = n$, at least one signed minor $A^k$ is nonzero. -/
theorem metricCoeffVec_ne_zero_of_rank {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    {i₀ : Fin (n + 1)} (hrank : (reducedThirdDerivMatrix F x i₀).rank = n) :
    ∃ k : Fin (n + 1), metricCoeffVec F x i₀ k ≠ 0 := by
  have hli := reducedThirdDerivMatrix_linearIndependent_rows hrank
  obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli
  have he_inj : Function.Injective e := e.injective
  have hrange : (Finset.univ.image e).card = n := by
    rw [Finset.card_image_of_injective Finset.univ he_inj, Finset.card_fin]
  have hcompl : (Finset.univ \ Finset.univ.image e).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hrange]
    omega
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcompl
  have hk_not_mem : k ∉ Finset.univ.image e := by
    have hk_mem : k ∈ Finset.univ \ Finset.univ.image e := hk_eq ▸ Finset.mem_singleton_self k
    exact (Finset.mem_sdiff.mp hk_mem).2
  have hrange_set : Set.range e = Set.range k.succAbove := by
    ext y
    constructor
    · rintro ⟨r, rfl⟩
      exact Fin.exists_succAbove_eq (fun hy ↦
        hk_not_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hy⟩))
    · rintro ⟨r, rfl⟩
      by_contra hny
      have hmem : k.succAbove r ∈ Finset.univ \ Finset.univ.image e := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro him
        rcases Finset.mem_image.mp him with ⟨r', -, hr'⟩
        exact hny ⟨r', hr'⟩
      rw [hk_eq, Finset.mem_singleton] at hmem
      exact Fin.succAbove_ne k r hmem
  have her : ∀ r : Fin n, ∃ j : Fin n, k.succAbove j = e r := fun r ↦ by
    rw [← Set.mem_range, ← hrange_set]
    exact ⟨r, rfl⟩
  let equiv : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun r ↦ Classical.choose (her r)) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro r₁ r₂ h
      have h1 : k.succAbove (Classical.choose (her r₁)) = e r₁ := Classical.choose_spec (her r₁)
      have h2 : k.succAbove (Classical.choose (her r₂)) = e r₂ := Classical.choose_spec (her r₂)
      exact he_inj (h1.symm.trans ((congrArg k.succAbove h).trans h2)))
  have hsub : (reducedThirdDerivMatrix F x i₀).submatrix id e =
      ((reducedThirdDerivMatrix F x i₀).submatrix id k.succAbove).submatrix id equiv := by
    ext r c
    simp only [Matrix.submatrix_apply, id_eq, equiv]
    exact congrArg (reducedThirdDerivMatrix F x i₀ r) (Classical.choose_spec (her c)).symm
  have hdet_ne : ((reducedThirdDerivMatrix F x i₀).submatrix id k.succAbove).det ≠ 0 := by
    intro hzero
    apply he
    rw [hsub]
    have hmul :=
      Matrix.det_permute' equiv ((reducedThirdDerivMatrix F x i₀).submatrix id k.succAbove)
    rw [hzero, mul_zero] at hmul
    exact hmul
  refine ⟨k, ?_⟩
  rw [metricCoeffVec_apply]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet_ne

/-- Under $\mathrm{rank}(P) = n$, the kernel of $P$ is $1$-dimensional and spanned by $A$. -/
theorem eq_smul_metricCoeffVec_of_mulVec_eq_zero {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    {i₀ : Fin (n + 1)} (hrank : (reducedThirdDerivMatrix F x i₀).rank = n)
    {v : Fin (n + 1) → ℂ} (hv : reducedThirdDerivMatrix F x i₀ *ᵥ v = 0) :
    ∃ c : ℂ, v = c • metricCoeffVec F x i₀ := by
  have hli := reducedThirdDerivMatrix_linearIndependent_rows hrank
  have hker : Module.finrank ℂ (LinearMap.ker (reducedThirdDerivMatrix F x i₀).mulVecLin) = 1 := by
    rw [Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows hli, Fintype.card_fin,
      Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := metricCoeffVec_ne_zero_of_rank hrank
  let A_ker : LinearMap.ker (reducedThirdDerivMatrix F x i₀).mulVecLin :=
    ⟨metricCoeffVec F x i₀,
      LinearMap.mem_ker.mpr (reducedThirdDerivMatrix_mulVec_metricCoeffVec F x i₀)⟩
  let v_ker : LinearMap.ker (reducedThirdDerivMatrix F x i₀).mulVecLin :=
    ⟨v, LinearMap.mem_ker.mpr hv⟩
  have hAne : A_ker ≠ 0 := by
    intro hzero
    exact hk (congrFun (congrArg Subtype.val hzero) k)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hker hAne v_ker
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- If $q \in \mathbb{C}^{n+1}$ makes the augmented $(n+1) \times (n+1)$ matrix singular, then
$\sum_k q_k A^k = 0$. -/
theorem sum_mul_metricCoeffVec_eq_zero_of_det_eq_zero {F : (Fin (n + 1) → ℂ) → ℂ}
    {x : Fin (n + 1) → ℂ} {i₀ : Fin (n + 1)} {q : Fin (n + 1) → ℂ}
    (hdet : (Matrix.of (Fin.cons q (reducedThirdDerivMatrix F x i₀))).det = 0) :
    ∑ k : Fin (n + 1), q k * metricCoeffVec F x i₀ k = 0 := by
  rw [sum_mul_metricCoeffVec_eq_det, hdet]

end SubmatrixAndCoeffs

section CommutatorIdentities

variable {n : ℕ}

/-- Expansion of the $(a, b)$-entry of the matrix commutator $[F_i(x), F_j(x)]$ as the sum of
individual commutator summands over $m$ when $F$ is $C^3$ at $x$. -/
theorem commutator_entry_eq_sum {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (i j a b : Fin (n + 1)) :
    (thirdDerivMatrix F x i * thirdDerivMatrix F x j -
        thirdDerivMatrix F x j * thirdDerivMatrix F x i) a b =
      ∑ m : Fin (n + 1), commutatorTerm F x i j a b m := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, thirdDerivMatrix_apply, commutatorTerm_apply,
    Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [thirdPartial_comm₂₃ hF j m b]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [thirdPartial_comm₂₃ hF i m b, mul_comm]

/-- Symmetry $[F_i, F_j]_{(a,b)}^{\{m\}} = [F_a, F_b]_{(i,j)}^{\{m\}}$ when $F$ is $C^3$ at $x$. -/
theorem commutatorTerm_swap_pairs {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (i j a b m : Fin (n + 1)) :
    commutatorTerm F x i j a b m = commutatorTerm F x a b i j m := by
  simp only [commutatorTerm_apply]
  rw [thirdPartial_comm₁₂ hF i a m, thirdPartial_comm₁₂ hF j b m,
    thirdPartial_comm₁₂ hF i b m, thirdPartial_comm₁₂ hF j a m]
  ring

/-- Symmetry $[F_i(x), F_j(x)]_{(a,b)} = [F_a(x), F_b(x)]_{(i,j)}$ of commutator matrix entries
when $F$ is $C^3$ at $x$. -/
theorem commutator_entry_symm {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (i j a b : Fin (n + 1)) :
    (thirdDerivMatrix F x i * thirdDerivMatrix F x j -
        thirdDerivMatrix F x j * thirdDerivMatrix F x i) a b =
      (thirdDerivMatrix F x a * thirdDerivMatrix F x b -
        thirdDerivMatrix F x b * thirdDerivMatrix F x a) i j := by
  rw [commutator_entry_eq_sum hF i j a b, commutator_entry_eq_sum hF a b i j]
  exact Finset.sum_congr rfl fun m _ ↦ commutatorTerm_swap_pairs hF i j a b m

/-- Vanishing of the commutator sum $\sum_m [F_i, F_j]_{(a,b)}^{\{m\}} = 0$ from
$F_i F_j = F_j F_i$. -/
theorem commutatorTerm_sum_eq_zero {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hcomm : SatisfiesCommutativityAt F x) (i j a b : Fin (n + 1)) :
    ∑ m : Fin (n + 1), commutatorTerm F x i j a b m = 0 := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, hcomm_eq⟩
  rw [← commutator_entry_eq_sum hC3 i j a b, hcomm_eq i j, sub_self, Matrix.zero_apply]

/-- Diagonal-entry product identity
$F_{ijk} F_{iii} = \sum_m F_{ijm} F_{ikm} - \sum_{m \neq i} F_{iim} F_{jkm}$ under the
commutativity equations. -/
theorem thirdPartial_mul_diag_eq {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hcomm : SatisfiesCommutativityAt F x) (i j k : Fin (n + 1)) :
    thirdPartial F x i j k * thirdPartial F x i i i =
      (∑ m : Fin (n + 1), thirdPartial F x i j m * thirdPartial F x i k m) -
        ∑ m ∈ Finset.univ.erase i, thirdPartial F x i i m * thirdPartial F x j k m := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, _⟩
  have hsum := commutatorTerm_sum_eq_zero hcomm i k i j
  simp only [commutatorTerm_apply, Finset.sum_sub_distrib] at hsum
  have hswap1 : ∑ m : Fin (n + 1), thirdPartial F x i i m * thirdPartial F x k j m =
      thirdPartial F x i i i * thirdPartial F x k j i +
        ∑ m ∈ Finset.univ.erase i, thirdPartial F x i i m * thirdPartial F x k j m := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hterm1 : thirdPartial F x i i i * thirdPartial F x k j i =
      thirdPartial F x i j k * thirdPartial F x i i i := by
    rw [thirdPartial_comm₁₃ hC3 k j i, mul_comm]
  have hterm2 : ∑ m ∈ Finset.univ.erase i, thirdPartial F x i i m * thirdPartial F x k j m =
      ∑ m ∈ Finset.univ.erase i, thirdPartial F x i i m * thirdPartial F x j k m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [thirdPartial_comm₁₂ hC3 k j m]
  have hterm3 : ∑ m : Fin (n + 1), thirdPartial F x i j m * thirdPartial F x k i m =
      ∑ m : Fin (n + 1), thirdPartial F x i j m * thirdPartial F x i k m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [thirdPartial_comm₁₂ hC3 k i m]
  rw [hswap1, hterm1, hterm2, hterm3] at hsum
  linear_combination hsum

/-- First-row cofactor expansion of the $3 \times 3$ third-derivative determinant in terms of
individual commutator summands. -/
theorem det_threeByThree_thirdPartial_eq_commutator {F : (Fin (n + 1) → ℂ) → ℂ}
    {x : Fin (n + 1) → ℂ} (hF : ContDiffAt ℂ 3 F x)
    (a b c i₀ r m : Fin (n + 1)) :
    (Matrix.of ![![thirdPartial F x a i₀ r, thirdPartial F x b i₀ r, thirdPartial F x c i₀ r],
        ![thirdPartial F x a i₀ m, thirdPartial F x b i₀ m, thirdPartial F x c i₀ m],
        ![thirdPartial F x a r m, thirdPartial F x b r m, thirdPartial F x c r m]]).det =
      thirdPartial F x a i₀ r * commutatorTerm F x i₀ r b c m -
        thirdPartial F x b i₀ r * commutatorTerm F x i₀ r a c m +
        thirdPartial F x c i₀ r * commutatorTerm F x i₀ r a b m := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, commutatorTerm_apply]
  rw [thirdPartial_comm₁₂ hF a i₀ m, thirdPartial_comm₁₂ hF b i₀ m, thirdPartial_comm₁₂ hF c i₀ m,
    thirdPartial_comm₁₂ hF a r m, thirdPartial_comm₁₂ hF b r m, thirdPartial_comm₁₂ hF c r m]
  ring

/-- Under the commutativity equations, the $3 \times 3$ third-derivative determinant at
$(i_0, r, t)$ equals the negated sum of the corresponding $3 \times 3$ determinants over all
$m \neq t$. -/
theorem det_threeByThree_thirdPartial_eq_neg_sum {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hcomm : SatisfiesCommutativityAt F x) (a b c i₀ r t : Fin (n + 1)) :
    (Matrix.of ![![thirdPartial F x a i₀ r, thirdPartial F x b i₀ r, thirdPartial F x c i₀ r],
        ![thirdPartial F x a i₀ t, thirdPartial F x b i₀ t, thirdPartial F x c i₀ t],
        ![thirdPartial F x a r t, thirdPartial F x b r t, thirdPartial F x c r t]]).det =
      -∑ m ∈ Finset.univ.erase t,
        (Matrix.of ![![thirdPartial F x a i₀ r, thirdPartial F x b i₀ r, thirdPartial F x c i₀ r],
          ![thirdPartial F x a i₀ m, thirdPartial F x b i₀ m, thirdPartial F x c i₀ m],
          ![thirdPartial F x a r m, thirdPartial F x b r m, thirdPartial F x c r m]]).det := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, _⟩
  have hbc : commutatorTerm F x i₀ r b c t =
      -∑ m ∈ Finset.univ.erase t, commutatorTerm F x i₀ r b c m := by
    have hs := commutatorTerm_sum_eq_zero hcomm i₀ r b c
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hac : commutatorTerm F x i₀ r a c t =
      -∑ m ∈ Finset.univ.erase t, commutatorTerm F x i₀ r a c m := by
    have hs := commutatorTerm_sum_eq_zero hcomm i₀ r a c
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hab : commutatorTerm F x i₀ r a b t =
      -∑ m ∈ Finset.univ.erase t, commutatorTerm F x i₀ r a b m := by
    have hs := commutatorTerm_sum_eq_zero hcomm i₀ r a b
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)] at hs
    exact eq_neg_of_add_eq_zero_left hs
  rw [det_threeByThree_thirdPartial_eq_commutator hC3 a b c i₀ r t, hbc, hac, hab]
  simp_rw [det_threeByThree_thirdPartial_eq_commutator hC3 a b c i₀ r]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_neg]
  ring

end CommutatorIdentities

section SingularQMatrix

variable {n : ℕ}

/-- Alternating multilinearity expansion along rows $(r, t, i_0)$ expressing the determinant of an
$(n + 1) \times (n + 1)$ matrix in terms of $3 \times 3$ third-derivative determinants and summing
over $m \neq t$. -/
private theorem det_insert_two_rows_eq_neg_sum_aux (F : (Fin (n + 1) → ℂ) → ℂ)
    (x : Fin (n + 1) → ℂ) (hcomm : SatisfiesCommutativityAt F x)
    (i₀ r t : Fin (n + 1)) (hr : r ≠ i₀) (ht : t ≠ i₀) (hrt : r ≠ t)
    (R : Fin (n + 1) → Fin (n + 1) → ℂ)
    (hRi : R i₀ = fun j ↦ thirdPartial F x j r t)
    (hRr : R r = fun j ↦ thirdPartial F x i₀ j r)
    (hRt : R t = fun j ↦ thirdPartial F x i₀ j t) :
    (Matrix.of R).det =
      -∑ m ∈ Finset.univ.erase t,
        (Matrix.of (Function.update (Function.update R i₀ (fun j ↦ thirdPartial F x j r m))
          t (fun j ↦ thirdPartial F x i₀ j m))).det := by
  classical
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, _⟩
  have hupd_id :
      Function.update (Function.update (Function.update R r (R r)) t (R t)) i₀ (R i₀) = R := by
    simp
  let Falt (u v w : Fin (n + 1) → ℂ) : ℂ :=
    (Matrix.of (Function.update (Function.update (Function.update R r u) t v) i₀ w)).det
  have h_upd₁ (u₀ x v w : Fin (n + 1) → ℂ) :
      Matrix.of (Function.update (Function.update (Function.update R r x) t v) i₀ w) =
        (Matrix.of (Function.update (Function.update (Function.update R r u₀) t v) i₀ w)).updateRow
          r x := by
    ext i j
    rcases eq_or_ne i i₀ with rfl | hi
    · simp [Matrix.updateRow_apply, hr.symm]
    · rcases eq_or_ne i t with rfl | ht'
      · simp [Matrix.updateRow_apply, hi, hrt.symm]
      · rcases eq_or_ne i r with rfl | hr'
        · simp [Matrix.updateRow_apply, hi, ht']
        · simp [Matrix.updateRow_apply, hi, ht', hr']
  have h_upd₂ (u v₀ x w : Fin (n + 1) → ℂ) :
      Matrix.of (Function.update (Function.update (Function.update R r u) t x) i₀ w) =
        (Matrix.of (Function.update (Function.update (Function.update R r u) t v₀) i₀ w)).updateRow
          t x := by
    ext i j
    rcases eq_or_ne i i₀ with rfl | hi
    · simp [Matrix.updateRow_apply, ht.symm]
    · rcases eq_or_ne i t with rfl | ht'
      · simp [Matrix.updateRow_apply, hi]
      · simp [Matrix.updateRow_apply, hi, ht']
  have h_upd₃ (u v w₀ x : Fin (n + 1) → ℂ) :
      Matrix.of (Function.update (Function.update (Function.update R r u) t v) i₀ x) =
        (Matrix.of (Function.update (Function.update (Function.update R r u) t v) i₀ w₀)).updateRow
          i₀ x := by
    ext i j
    rcases eq_or_ne i i₀ with rfl | hi
    · simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, hi]
  have hFalt_smul₁ (s : ℂ) (u v w : Fin (n + 1) → ℂ) : Falt (s • u) v w = s * Falt u v w := by
    dsimp only [Falt]
    rw [h_upd₁ u (s • u) v w, Matrix.det_updateRow_smul, ← h_upd₁ u u v w]
  have hFalt_add₁ (u₁ u₂ v w : Fin (n + 1) → ℂ) :
      Falt (u₁ + u₂) v w = Falt u₁ v w + Falt u₂ v w := by
    dsimp only [Falt]
    rw [h_upd₁ u₁ (u₁ + u₂) v w, Matrix.det_updateRow_add, ← h_upd₁ u₁ u₁ v w,
      ← h_upd₁ u₁ u₂ v w]
  have hFalt_sum₁ (f : Fin (n + 1) → Fin (n + 1) → ℂ) (v w : Fin (n + 1) → ℂ) :
      Falt (∑ a, f a) v w = ∑ a, Falt (f a) v w := by
    suffices ∀ s : Finset (Fin (n + 1)),
        Falt (∑ a ∈ s, f a) v w = ∑ a ∈ s, Falt (f a) v w from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : (0 : Fin (n + 1) → ℂ) = (0 : ℂ) • (0 : Fin (n + 1) → ℂ) := by simp
      rw [h0, hFalt_smul₁, zero_mul]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hFalt_add₁, ih, Finset.sum_insert ha]
  have hFalt_smul₂ (u : Fin (n + 1) → ℂ) (s : ℂ) (v w : Fin (n + 1) → ℂ) :
      Falt u (s • v) w = s * Falt u v w := by
    dsimp only [Falt]
    rw [h_upd₂ u v (s • v) w, Matrix.det_updateRow_smul, ← h_upd₂ u v v w]
  have hFalt_add₂ (u v₁ v₂ w : Fin (n + 1) → ℂ) :
      Falt u (v₁ + v₂) w = Falt u v₁ w + Falt u v₂ w := by
    dsimp only [Falt]
    rw [h_upd₂ u v₁ (v₁ + v₂) w, Matrix.det_updateRow_add, ← h_upd₂ u v₁ v₁ w,
      ← h_upd₂ u v₁ v₂ w]
  have hFalt_sum₂ (u : Fin (n + 1) → ℂ) (f : Fin (n + 1) → Fin (n + 1) → ℂ)
      (w : Fin (n + 1) → ℂ) :
      Falt u (∑ b, f b) w = ∑ b, Falt u (f b) w := by
    suffices ∀ s : Finset (Fin (n + 1)),
        Falt u (∑ b ∈ s, f b) w = ∑ b ∈ s, Falt u (f b) w from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : (0 : Fin (n + 1) → ℂ) = (0 : ℂ) • (0 : Fin (n + 1) → ℂ) := by simp
      rw [h0, hFalt_smul₂, zero_mul]
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, hFalt_add₂, ih, Finset.sum_insert hb]
  have hFalt_smul₃ (u v : Fin (n + 1) → ℂ) (s : ℂ) (w : Fin (n + 1) → ℂ) :
      Falt u v (s • w) = s * Falt u v w := by
    dsimp only [Falt]
    rw [h_upd₃ u v w (s • w), Matrix.det_updateRow_smul, ← h_upd₃ u v w w]
  have hFalt_add₃ (u v w₁ w₂ : Fin (n + 1) → ℂ) :
      Falt u v (w₁ + w₂) = Falt u v w₁ + Falt u v w₂ := by
    dsimp only [Falt]
    rw [h_upd₃ u v w₁ (w₁ + w₂), Matrix.det_updateRow_add, ← h_upd₃ u v w₁ w₁,
      ← h_upd₃ u v w₁ w₂]
  have hFalt_sum₃ (u v : Fin (n + 1) → ℂ) (f : Fin (n + 1) → Fin (n + 1) → ℂ) :
      Falt u v (∑ c, f c) = ∑ c, Falt u v (f c) := by
    suffices ∀ s : Finset (Fin (n + 1)),
        Falt u v (∑ c ∈ s, f c) = ∑ c ∈ s, Falt u v (f c) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : (0 : Fin (n + 1) → ℂ) = (0 : ℂ) • (0 : Fin (n + 1) → ℂ) := by simp
      rw [h0, hFalt_smul₃, zero_mul]
    | insert c s hc ih =>
      rw [Finset.sum_insert hc, hFalt_add₃, ih, Finset.sum_insert hc]
  have hFalt_swap₁₂ (u v w : Fin (n + 1) → ℂ) : Falt v u w = -Falt u v w := by
    have hswap : Function.update (Function.update (Function.update R r v) t u) i₀ w =
        (Function.update (Function.update (Function.update R r u) t v) i₀ w) ∘
          Equiv.swap r t := by
      ext i j
      rcases eq_or_ne i r with rfl | hir
      · simp [Equiv.swap_apply_left, hr, ht, hrt]
      · rcases eq_or_ne i t with rfl | hit
        · simp [Equiv.swap_apply_right, hr, ht, hrt]
        · rcases eq_or_ne i i₀ with rfl | hii
          · simp [Equiv.swap_apply_of_ne_of_ne hir hit]
          · simp [Equiv.swap_apply_of_ne_of_ne hir hit, hii, hir, hit]
    have hmat : Matrix.of (Function.update (Function.update (Function.update R r v) t u) i₀ w) =
        (Matrix.of (Function.update (Function.update (Function.update R r u) t v) i₀ w)).submatrix
          (Equiv.swap r t) id := by
      rw [hswap]; rfl
    dsimp only [Falt]
    rw [hmat, Matrix.det_permute, Equiv.Perm.sign_swap hrt]
    simp
  have hFalt_swap₂₃ (u v w : Fin (n + 1) → ℂ) : Falt u w v = -Falt u v w := by
    have hswap : Function.update (Function.update (Function.update R r u) t w) i₀ v =
        (Function.update (Function.update (Function.update R r u) t v) i₀ w) ∘
          Equiv.swap t i₀ := by
      ext i j
      rcases eq_or_ne i t with rfl | hit
      · simp [Equiv.swap_apply_left, ht]
      · rcases eq_or_ne i i₀ with rfl | hii
        · simp [Equiv.swap_apply_right, ht]
        · simp [Equiv.swap_apply_of_ne_of_ne hit hii, hit, hii]
    have hmat : Matrix.of (Function.update (Function.update (Function.update R r u) t w) i₀ v) =
        (Matrix.of (Function.update (Function.update (Function.update R r u) t v) i₀ w)).submatrix
          (Equiv.swap t i₀) id := by
      rw [hswap]; rfl
    dsimp only [Falt]
    rw [hmat, Matrix.det_permute, Equiv.Perm.sign_swap ht]
    simp
  have hFalt_swap₁₃ (u v w : Fin (n + 1) → ℂ) : Falt w v u = -Falt u v w := by
    rw [hFalt_swap₁₂, hFalt_swap₂₃, hFalt_swap₁₂]
    ring
  have hFalt_expand (u v w : Fin (n + 1) → ℂ) :
      Falt u v w = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
        (1 / 6 : ℂ) * Falt (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) *
          (Matrix.of ![![u a, u b, u c], ![v a, v b, v c], ![w a, w b, w c]]).det := by
    have hu : u = ∑ a, u a • stdBasisVec a := by ext j; simp [stdBasisVec_apply]
    have hv : v = ∑ b, v b • stdBasisVec b := by ext j; simp [stdBasisVec_apply]
    have hw : w = ∑ c, w c • stdBasisVec c := by ext j; simp [stdBasisVec_apply]
    conv_lhs => rw [hu, hv, hw]
    rw [hFalt_sum₁]
    simp_rw [hFalt_sum₂, hFalt_sum₃, hFalt_smul₁, hFalt_smul₂, hFalt_smul₃]
    have h6 (f : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ)
        (hsym12 : ∀ a b c, f b a c = -f a b c)
        (hsym23 : ∀ a b c, f a c b = -f a b c)
        (hsym13 : ∀ a b c, f c b a = -f a b c) :
        ∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c)) =
          ∑ a, ∑ b, ∑ c, (1 / 6 : ℂ) * f a b c *
            (Matrix.of ![![u a, u b, u c], ![v a, v b, v c], ![w a, w b, w c]]).det := by
      have h6sum : 6 * (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) =
          ∑ a, ∑ b, ∑ c, f a b c *
            (Matrix.of ![![u a, u b, u c], ![v a, v b, v c], ![w a, w b, w c]]).det := by
        have S1 : (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) =
            ∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c)) := rfl
        have S2 : (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) =
            ∑ a, ∑ b, ∑ c, -(u a * v c * w b * f a b c) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hsym23]; ring
        have S3 : (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) =
            ∑ a, ∑ b, ∑ c, -(u b * v a * w c * f a b c) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hsym12]; ring
        have S4 : (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) =
            ∑ a, ∑ b, ∑ c, u b * v c * w a * f a b c := by
          calc ∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))
              = ∑ a, ∑ c, ∑ b, u a * (v b * (w c * f a b c)) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ c, ∑ a, ∑ b, u a * (v b * (w c * f a b c)) := Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ c, u b * v c * w a * f a b c := by
                refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
                  Finset.sum_congr rfl fun c _ ↦ ?_
                rw [hsym23 b a c, hsym12 a b c]; ring
        have S5 : (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) =
            ∑ a, ∑ b, ∑ c, u c * v a * w b * f a b c := by
          calc ∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))
              = ∑ b, ∑ a, ∑ c, u a * (v b * (w c * f a b c)) := Finset.sum_comm
            _ = ∑ b, ∑ c, ∑ a, u a * (v b * (w c * f a b c)) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ c, u c * v a * w b * f a b c := by
                refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
                  Finset.sum_congr rfl fun c _ ↦ ?_
                rw [hsym12 a c b, hsym23 a b c]; ring
        have S6 : (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) =
            ∑ a, ∑ b, ∑ c, -(u c * v b * w a * f a b c) := by
          calc ∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))
              = ∑ b, ∑ a, ∑ c, u a * (v b * (w c * f a b c)) := Finset.sum_comm
            _ = ∑ b, ∑ c, ∑ a, u a * (v b * (w c * f a b c)) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ c, ∑ b, ∑ a, u a * (v b * (w c * f a b c)) := Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ c, -(u c * v b * w a * f a b c) := by
                refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
                  Finset.sum_congr rfl fun c _ ↦ ?_
                rw [hsym13]; ring
        calc 6 * (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c)))
            = (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) +
              (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) +
              (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) +
              (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) +
              (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) +
              (∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) := by ring
          _ = ∑ a, ∑ b, ∑ c,
                (u a * (v b * (w c * f a b c)) + -(u a * v c * w b * f a b c) +
                -(u b * v a * w c * f a b c) + u b * v c * w a * f a b c +
                u c * v a * w b * f a b c + -(u c * v b * w a * f a b c)) := by
              conv_lhs =>
                arg 1; arg 1; arg 1; arg 1; arg 1; rw [S1]
              conv_lhs =>
                arg 1; arg 1; arg 1; arg 1; arg 2; rw [S2]
              conv_lhs =>
                arg 1; arg 1; arg 1; arg 2; rw [S3]
              conv_lhs =>
                arg 1; arg 1; arg 2; rw [S4]
              conv_lhs =>
                arg 1; arg 2; rw [S5]
              conv_lhs =>
                arg 2; rw [S6]
              simp only [← Finset.sum_add_distrib]
          _ = ∑ a, ∑ b, ∑ c, f a b c *
                (Matrix.of ![![u a, u b, u c], ![v a, v b, v c], ![w a, w b, w c]]).det := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
                Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Matrix.det_fin_three]
              simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              ring
      calc ∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))
          = (1 / 6 : ℂ) * (6 * ∑ a, ∑ b, ∑ c, u a * (v b * (w c * f a b c))) := by ring
        _ = (1 / 6 : ℂ) * ∑ a, ∑ b, ∑ c, f a b c *
              (Matrix.of ![![u a, u b, u c], ![v a, v b, v c], ![w a, w b, w c]]).det := by
            rw [h6sum]
        _ = ∑ a, ∑ b, ∑ c, (1 / 6 : ℂ) * f a b c *
              (Matrix.of ![![u a, u b, u c], ![v a, v b, v c], ![w a, w b, w c]]).det := by
            simp only [Finset.mul_sum, mul_assoc]
    exact h6 (fun a b c ↦ Falt (stdBasisVec a) (stdBasisVec b) (stdBasisVec c))
      (fun a b c ↦ hFalt_swap₁₂ _ _ _)
      (fun a b c ↦ hFalt_swap₂₃ _ _ _)
      (fun a b c ↦ hFalt_swap₁₃ _ _ _)
  have hLHS : (Matrix.of R).det = Falt (R r) (R t) (R i₀) := by
    dsimp only [Falt]
    rw [hupd_id]
  rw [hLHS, hFalt_expand (R r) (R t) (R i₀)]
  have hstep_det : ∀ a b c : Fin (n + 1),
      (Matrix.of ![![R r a, R r b, R r c], ![R t a, R t b, R t c], ![R i₀ a, R i₀ b, R i₀ c]]).det =
        -∑ m ∈ Finset.univ.erase t,
          (Matrix.of ![![thirdPartial F x a i₀ r, thirdPartial F x b i₀ r, thirdPartial F x c i₀ r],
            ![thirdPartial F x a i₀ m, thirdPartial F x b i₀ m, thirdPartial F x c i₀ m],
            ![thirdPartial F x a r m, thirdPartial F x b r m, thirdPartial F x c r m]]).det := by
    intro a b c
    have hR_eq :
        Matrix.of ![![R r a, R r b, R r c], ![R t a, R t b, R t c], ![R i₀ a, R i₀ b, R i₀ c]] =
          Matrix.of ![![thirdPartial F x a i₀ r, thirdPartial F x b i₀ r, thirdPartial F x c i₀ r],
            ![thirdPartial F x a i₀ t, thirdPartial F x b i₀ t, thirdPartial F x c i₀ t],
            ![thirdPartial F x a r t, thirdPartial F x b r t, thirdPartial F x c r t]] := by
      simp only [hRr, hRt, hRi, thirdPartial_comm₁₂ hC3 i₀ a, thirdPartial_comm₁₂ hC3 i₀ b,
        thirdPartial_comm₁₂ hC3 i₀ c]
    rw [hR_eq, det_threeByThree_thirdPartial_eq_neg_sum hcomm]
  simp_rw [hstep_det]
  have hswap_sum :
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
        (1 / 6 : ℂ) * Falt (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) *
          (-∑ m ∈ Finset.univ.erase t,
            (Matrix.of
              ![![thirdPartial F x a i₀ r, thirdPartial F x b i₀ r, thirdPartial F x c i₀ r],
                ![thirdPartial F x a i₀ m, thirdPartial F x b i₀ m, thirdPartial F x c i₀ m],
                ![thirdPartial F x a r m, thirdPartial F x b r m, thirdPartial F x c r m]]).det) =
      -∑ m ∈ Finset.univ.erase t,
        ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
          (1 / 6 : ℂ) * Falt (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) *
            (Matrix.of ![![thirdPartial F x a i₀ r, thirdPartial F x b i₀ r,
                thirdPartial F x c i₀ r],
              ![thirdPartial F x a i₀ m, thirdPartial F x b i₀ m, thirdPartial F x c i₀ m],
              ![thirdPartial F x a r m, thirdPartial F x b r m,
                thirdPartial F x c r m]]).det := by
    simp_rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase t)]
  rw [hswap_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun m _ ↦ ?_)
  have hRHS_eq : ∀ a b c : Fin (n + 1),
      (Matrix.of ![![thirdPartial F x a i₀ r, thirdPartial F x b i₀ r, thirdPartial F x c i₀ r],
        ![thirdPartial F x a i₀ m, thirdPartial F x b i₀ m, thirdPartial F x c i₀ m],
        ![thirdPartial F x a r m, thirdPartial F x b r m, thirdPartial F x c r m]]).det =
      (Matrix.of ![![R r a, R r b, R r c],
        ![thirdPartial F x i₀ a m, thirdPartial F x i₀ b m, thirdPartial F x i₀ c m],
        ![thirdPartial F x a r m, thirdPartial F x b r m, thirdPartial F x c r m]]).det := by
    intro a b c
    simp only [hRr, thirdPartial_comm₁₂ hC3 a i₀, thirdPartial_comm₁₂ hC3 b i₀,
      thirdPartial_comm₁₂ hC3 c i₀]
  simp_rw [hRHS_eq]
  rw [← hFalt_expand]
  dsimp only [Falt]
  congr 1
  ext i j
  rcases eq_or_ne i i₀ with rfl | hii
  · simp [ht.symm]
  · rcases eq_or_ne i t with rfl | hit
    · simp [hii]
    · simp [hii, hit]

/-- When $F$ satisfies the commutativity equations and $r, t \neq i_0$ with $r \neq t$, inserting
the row $(F_{1rt}, \dots, F_{Nrt})$ above the rows of $P$ yields a singular $(n+1) \times (n+1)$
matrix. -/
theorem det_insertThirdDerivRow_eq_zero {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hcomm : SatisfiesCommutativityAt F x) {i₀ r t : Fin (n + 1)}
    (hr : r ≠ i₀) (ht : t ≠ i₀) (hrt : r ≠ t) :
    (Matrix.of (Fin.cons (fun j ↦ thirdPartial F x j r t)
      (reducedThirdDerivMatrix F x i₀))).det = 0 := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, _⟩
  let R : Fin (n + 1) → Fin (n + 1) → ℂ := fun i j ↦
    if i = i₀ then thirdPartial F x j r t else thirdPartial F x i₀ i j
  have hQ : (Matrix.of R).det = 0 := by
    rw [det_insert_two_rows_eq_neg_sum_aux F x hcomm i₀ r t hr ht hrt R
      (by ext j; simp [R])
      (by ext j; simp [R, hr, thirdPartial_comm₂₃ hC3 i₀ r j])
      (by ext j; simp [R, ht, thirdPartial_comm₂₃ hC3 i₀ t j])]
    have hsum0 : ∀ m ∈ Finset.univ.erase t,
        (Matrix.of (Function.update (Function.update R i₀ (fun j ↦ thirdPartial F x j r m))
          t (fun j ↦ thirdPartial F x i₀ j m))).det = 0 := by
      intro m hm
      have hmt : m ≠ t := (Finset.mem_erase.mp hm).1
      by_cases hmi : m = i₀
      · subst m
        apply Matrix.det_zero_of_row_eq (i := i₀) (j := r) hr.symm
        ext j
        simp [R, ht.symm, hrt, hr, thirdPartial_comm₁₃ hC3 j r i₀]
      · apply Matrix.det_zero_of_row_eq (i := t) (j := m) hmt.symm
        ext j
        simp [R, hmt, hmi, thirdPartial_comm₂₃ hC3 i₀ j m]
    rw [Finset.sum_eq_zero hsum0, neg_zero]
  obtain ⟨ε, hε, hdet⟩ := det_updateRow_insertRow_eq_sign_mul F x i₀
    (fun j ↦ thirdPartial F x j r t)
  have hR_eq : (Matrix.of fun i j ↦
      if i = i₀ then thirdPartial F x j r t else thirdPartial F x i₀ i j) = Matrix.of R := rfl
  rw [hR_eq, hQ] at hdet
  rcases hε with rfl | rfl
  · simpa using hdet.symm
  · simpa using hdet.symm

end SingularQMatrix

section MetricAndWDVV

variable {n : ℕ}

/-- Under the commutativity equations, all off-diagonal entries of $B = \sum_k A^k F_k$ vanish
($B_{ij} = 0$ for $i \neq j$). -/
theorem constructedMetricMatrix_offDiag_eq_zero {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hcomm : SatisfiesCommutativityAt F x) (i₀ : Fin (n + 1))
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    constructedMetricMatrix F x i₀ i j = 0 := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, _⟩
  by_cases hi : i = i₀
  · subst i
    exact constructedMetricMatrix_row_eq_zero hC3 i₀ hij.symm
  · by_cases hj : j = i₀
    · subst j
      have hsym : constructedMetricMatrix F x i₀ i i₀ = constructedMetricMatrix F x i₀ i₀ i := by
        simp only [constructedMetricMatrix_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [thirdPartial_comm₂₃ hC3 k i i₀]
      rw [hsym]
      exact constructedMetricMatrix_row_eq_zero hC3 i₀ hij
    · rw [constructedMetricMatrix_apply]
      have hcomm_sum : ∑ k : Fin (n + 1), metricCoeffVec F x i₀ k * thirdPartial F x k i j =
          ∑ k : Fin (n + 1), thirdPartial F x k i j * metricCoeffVec F x i₀ k := by
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hcomm_sum]
      exact sum_mul_metricCoeffVec_eq_zero_of_det_eq_zero
        (det_insertThirdDerivRow_eq_zero hcomm hi hj hij)

/-- Under the commutativity equations, for $p \neq i_0$, the augmented matrix placing row
$k \mapsto F_{i_0 p q} (F_{k i_0 i_0} - F_{k p p})$ above $P$ has determinant $0$. -/
private theorem det_diagDiff_eq_zero {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hcomm : SatisfiesCommutativityAt F x) {i₀ p q : Fin (n + 1)} (hp : p ≠ i₀) :
    (Matrix.of (Fin.cons
      (fun k ↦ thirdPartial F x i₀ p q * (thirdPartial F x k i₀ i₀ - thirdPartial F x k p p))
      (reducedThirdDerivMatrix F x i₀))).det = 0 := by
  classical
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, hcomm_eq⟩
  let rowDiff : Fin (n + 1) → ℂ := fun k ↦
    thirdPartial F x i₀ p q * (thirdPartial F x k i₀ i₀ - thirdPartial F x k p p)
  obtain ⟨ε, hε, hsign⟩ := det_updateRow_insertRow_eq_sign_mul F x i₀ rowDiff
  suffices hM : (Matrix.of fun i k ↦
      if i = i₀ then rowDiff k else thirdPartial F x i₀ i k).det = 0 by
    rw [hM] at hsign
    rcases hε with rfl | rfl <;> simpa using hsign.symm
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i k ↦ if i = i₀ then rowDiff k else thirdPartial F x i₀ i k
  have h1 := thirdPartial_mul_diag_eq hcomm i₀ p q
  have h2 := thirdPartial_mul_diag_eq hcomm p i₀ q
  have h2' : thirdPartial F x i₀ p q * thirdPartial F x p p p =
      (∑ m : Fin (n + 1), thirdPartial F x i₀ p m * thirdPartial F x p q m) -
        ∑ m ∈ Finset.univ.erase p, thirdPartial F x p p m * thirdPartial F x i₀ q m := by
    rw [thirdPartial_comm₁₂ hC3 p i₀ q] at h2
    refine Eq.trans h2 ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [thirdPartial_comm₁₂ hC3 p i₀ m]
  let rTilde : Fin (n + 1) → ℂ :=
    M i₀ - thirdPartial F x i₀ i₀ q • M p +
      ∑ i ∈ Finset.univ.erase i₀, thirdPartial F x p q i • M i
  have hdet_M_eq : M.det = (M.updateRow i₀ rTilde).det := by
    have hstep1 : M.det = (M.updateRow i₀ (M i₀ + (-thirdPartial F x i₀ i₀ q) • M p)).det :=
      (Matrix.det_updateRow_add_smul_self M hp.symm (-thirdPartial F x i₀ i₀ q)).symm
    let M₁ := M.updateRow i₀ (M i₀ + (-thirdPartial F x i₀ i₀ q) • M p)
    have hstep2 : ∀ s : Finset (Fin (n + 1)), i₀ ∉ s →
        M₁.det = (M₁.updateRow i₀ (M₁ i₀ + ∑ i ∈ s, thirdPartial F x p q i • M i)).det := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [Matrix.updateRow_eq_self]
      | insert i s' his ih =>
        have hi_ne : i ≠ i₀ := fun h ↦ hs (h ▸ Finset.mem_insert_self i s')
        have hs' : i₀ ∉ s' := fun h ↦ hs (Finset.mem_insert_of_mem h)
        rw [ih hs']
        have hMi :
            M i = (M₁.updateRow i₀ (M₁ i₀ + ∑ j ∈ s', thirdPartial F x p q j • M j)) i := by
          simp [M₁, hi_ne]
        rw [Finset.sum_insert his, add_comm (thirdPartial F x p q i • M i), ← add_assoc]
        have heq := Matrix.det_updateRow_add_smul_self
          (M₁.updateRow i₀ (M₁ i₀ + ∑ j ∈ s', thirdPartial F x p q j • M j)) hi_ne.symm
          (thirdPartial F x p q i)
        rw [← hMi, Matrix.updateRow_self, Matrix.updateRow_idem] at heq
        exact heq.symm
    rw [hstep1, hstep2 (Finset.univ.erase i₀) (Finset.notMem_erase i₀ Finset.univ),
      Matrix.updateRow_idem]
    congr 2
    ext k
    simp [M₁, rTilde, sub_eq_add_neg]
  have hrTilde_i0 : rTilde i₀ = ∑ m ∈ Finset.univ.erase i₀ ∩ Finset.univ.erase p,
      thirdPartial F x i₀ q m * thirdPartial F x i₀ p m := by
    simp only [rTilde, M, Matrix.of_apply, rowDiff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, ↓reduceIte, hp]
    rw [show ∑ m ∈ Finset.univ.erase i₀,
        thirdPartial F x p q m * (if m = i₀ then rowDiff i₀ else thirdPartial F x i₀ m i₀) =
        ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x p q m * thirdPartial F x i₀ m i₀ from
      Finset.sum_congr rfl fun m hm ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hm).1]]
    rw [mul_sub, h1]
    have hsplit1 : ∑ m : Fin (n + 1), thirdPartial F x i₀ p m * thirdPartial F x i₀ q m =
        thirdPartial F x i₀ p i₀ * thirdPartial F x i₀ q i₀ +
          ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x i₀ p m * thirdPartial F x i₀ q m :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    have hsum_split :
        ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x i₀ p m * thirdPartial F x i₀ q m =
          thirdPartial F x i₀ p p * thirdPartial F x i₀ q p +
            ∑ m ∈ (Finset.univ.erase i₀).erase p,
              thirdPartial F x i₀ p m * thirdPartial F x i₀ q m := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)]
    have hsum_erase :
        ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x i₀ i₀ m * thirdPartial F x p q m =
          ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x p q m * thirdPartial F x i₀ m i₀ :=
      Finset.sum_congr rfl fun m _ ↦ by rw [thirdPartial_comm₂₃ hC3 i₀ i₀ m, mul_comm]
    rw [hsum_erase, hsplit1, hsum_split]
    have heq_m_i0 : thirdPartial F x i₀ p i₀ * thirdPartial F x i₀ q i₀ =
        thirdPartial F x i₀ i₀ q * thirdPartial F x i₀ p i₀ := by
      rw [thirdPartial_comm₂₃ hC3 i₀ q i₀, mul_comm]
    have heq_m_p : thirdPartial F x i₀ p p * thirdPartial F x i₀ q p =
        thirdPartial F x i₀ p q * thirdPartial F x i₀ p p := by
      rw [thirdPartial_comm₂₃ hC3 i₀ q p, mul_comm]
    have hinter : Finset.univ.erase i₀ ∩ Finset.univ.erase p = (Finset.univ.erase i₀).erase p := by
      ext m; simp [and_comm]
    rw [hinter]
    have hprod_comm : ∑ m ∈ (Finset.univ.erase i₀).erase p,
          thirdPartial F x i₀ p m * thirdPartial F x i₀ q m =
        ∑ m ∈ (Finset.univ.erase i₀).erase p,
          thirdPartial F x i₀ q m * thirdPartial F x i₀ p m :=
      Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hprod_comm, heq_m_i0, heq_m_p]
    ring
  have hrTilde_p : rTilde p = ∑ m ∈ Finset.univ.erase i₀ ∩ Finset.univ.erase p,
      thirdPartial F x i₀ q m * thirdPartial F x p p m := by
    simp only [rTilde, M, Matrix.of_apply, rowDiff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, ↓reduceIte, hp]
    rw [show ∑ m ∈ Finset.univ.erase i₀,
        thirdPartial F x p q m * (if m = i₀ then rowDiff p else thirdPartial F x i₀ m p) =
        ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x p q m * thirdPartial F x i₀ m p from
      Finset.sum_congr rfl fun m hm ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hm).1]]
    rw [mul_sub, h2']
    have hsplit_all : ∑ m : Fin (n + 1), thirdPartial F x i₀ p m * thirdPartial F x p q m =
        thirdPartial F x i₀ p i₀ * thirdPartial F x p q i₀ +
          ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x i₀ p m * thirdPartial F x p q m :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    have hsplit_erase_p :
        ∑ m ∈ Finset.univ.erase p, thirdPartial F x p p m * thirdPartial F x i₀ q m =
          thirdPartial F x p p i₀ * thirdPartial F x i₀ q i₀ +
            ∑ m ∈ (Finset.univ.erase p).erase i₀,
              thirdPartial F x p p m * thirdPartial F x i₀ q m :=
      (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ i₀⟩)).symm
    have hsum_pq :
        ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x i₀ p m * thirdPartial F x p q m =
          ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x p q m * thirdPartial F x i₀ m p :=
      Finset.sum_congr rfl fun m _ ↦ by rw [thirdPartial_comm₂₃ hC3 i₀ m p, mul_comm]
    rw [hsplit_all, hsum_pq, hsplit_erase_p]
    have h_m_i0_cancel : thirdPartial F x i₀ p i₀ * thirdPartial F x p q i₀ =
        thirdPartial F x i₀ p q * thirdPartial F x p i₀ i₀ := by
      rw [thirdPartial_comm₂₃ hC3 p q i₀, thirdPartial_comm₁₂ hC3 p i₀ q,
        thirdPartial_comm₂₃ hC3 i₀ p i₀, thirdPartial_comm₁₃ hC3 p i₀ i₀, mul_comm]
    have h_i0_q_cancel : thirdPartial F x p p i₀ * thirdPartial F x i₀ q i₀ =
        thirdPartial F x i₀ i₀ q * thirdPartial F x i₀ p p := by
      rw [thirdPartial_comm₁₃ hC3 p p i₀, thirdPartial_comm₂₃ hC3 i₀ q i₀, mul_comm]
    have hinter : Finset.univ.erase i₀ ∩ Finset.univ.erase p = (Finset.univ.erase p).erase i₀ := by
      ext m; simp
    rw [hinter]
    have hcomm_sum : ∑ m ∈ (Finset.univ.erase p).erase i₀,
          thirdPartial F x p p m * thirdPartial F x i₀ q m =
        ∑ m ∈ (Finset.univ.erase p).erase i₀,
          thirdPartial F x i₀ q m * thirdPartial F x p p m :=
      Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hcomm_sum, h_m_i0_cancel, h_i0_q_cancel]
    ring
  have hrTilde_other : ∀ k : Fin (n + 1), k ≠ i₀ → k ≠ p →
      rTilde k = ∑ m ∈ Finset.univ.erase i₀ ∩ Finset.univ.erase p,
        thirdPartial F x i₀ q m * thirdPartial F x k p m := by
    intro k _hk0 _hkp
    simp only [rTilde, M, Matrix.of_apply, rowDiff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, ↓reduceIte, hp]
    rw [show ∑ m ∈ Finset.univ.erase i₀,
        thirdPartial F x p q m * (if m = i₀ then rowDiff k else thirdPartial F x i₀ m k) =
        ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x p q m * thirdPartial F x i₀ m k from
      Finset.sum_congr rfl fun m hm ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hm).1]]
    have hcomm_row := congrFun (congrFun (hcomm_eq i₀ p) q) k
    simp only [Matrix.mul_apply, thirdDerivMatrix_apply] at hcomm_row
    have hLHS_sum : ∑ m : Fin (n + 1), thirdPartial F x i₀ q m * thirdPartial F x p m k =
        thirdPartial F x i₀ q i₀ * thirdPartial F x p i₀ k +
          thirdPartial F x i₀ q p * thirdPartial F x p p k +
          ∑ m ∈ (Finset.univ.erase i₀).erase p,
            thirdPartial F x i₀ q m * thirdPartial F x p m k := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)]
      ring
    have hRHS_sum : ∑ m : Fin (n + 1), thirdPartial F x p q m * thirdPartial F x i₀ m k =
        thirdPartial F x p q i₀ * thirdPartial F x i₀ i₀ k +
          ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x p q m * thirdPartial F x i₀ m k :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    rw [hLHS_sum, hRHS_sum] at hcomm_row
    have hsplit_main :
        ∑ m ∈ Finset.univ.erase i₀, thirdPartial F x p q m * thirdPartial F x i₀ m k =
          thirdPartial F x i₀ q i₀ * thirdPartial F x p i₀ k +
            thirdPartial F x i₀ q p * thirdPartial F x p p k -
            thirdPartial F x p q i₀ * thirdPartial F x i₀ i₀ k +
            ∑ m ∈ (Finset.univ.erase i₀).erase p,
              thirdPartial F x i₀ q m * thirdPartial F x p m k := by
      linear_combination -hcomm_row
    rw [hsplit_main]
    have heq1 : thirdPartial F x i₀ p q * (thirdPartial F x k i₀ i₀ - thirdPartial F x k p p) =
        thirdPartial F x p q i₀ * thirdPartial F x i₀ i₀ k -
          thirdPartial F x i₀ q p * thirdPartial F x p p k := by
      rw [thirdPartial_comm₁₃ hC3 p q i₀, thirdPartial_comm₂₃ hC3 i₀ q p,
        thirdPartial_comm₁₃ hC3 k i₀ i₀, thirdPartial_comm₁₃ hC3 k p p]
      ring
    have heq2 : thirdPartial F x i₀ i₀ q * thirdPartial F x i₀ p k =
        thirdPartial F x i₀ q i₀ * thirdPartial F x p i₀ k := by
      rw [thirdPartial_comm₂₃ hC3 i₀ i₀ q, thirdPartial_comm₁₂ hC3 p i₀ k]
    have hinter : Finset.univ.erase i₀ ∩ Finset.univ.erase p = (Finset.univ.erase i₀).erase p := by
      ext m; simp [and_comm]
    rw [hinter, heq1, heq2]
    have hsum_swap : ∑ m ∈ (Finset.univ.erase i₀).erase p,
          thirdPartial F x i₀ q m * thirdPartial F x p m k =
        ∑ m ∈ (Finset.univ.erase i₀).erase p,
          thirdPartial F x i₀ q m * thirdPartial F x k p m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [thirdPartial_comm₁₃ hC3 p m k, thirdPartial_comm₂₃ hC3 k m p]
    rw [hsum_swap]
    ring
  have hrTilde_eq : rTilde = ∑ m ∈ Finset.univ.erase i₀ ∩ Finset.univ.erase p,
      thirdPartial F x i₀ q m • (fun k ↦ thirdPartial F x k p m) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk0 : k = i₀
    · subst hk0; exact hrTilde_i0
    · by_cases hkp : k = p
      · subst hkp; exact hrTilde_p
      · exact hrTilde_other k hk0 hkp
  rw [hdet_M_eq, hrTilde_eq]
  have hdet_sum : ∀ s : Finset (Fin (n + 1)),
      (M.updateRow i₀ (∑ m ∈ s, thirdPartial F x i₀ q m • (fun k ↦ thirdPartial F x k p m))).det =
        ∑ m ∈ s,
          thirdPartial F x i₀ q m * (M.updateRow i₀ (fun k ↦ thirdPartial F x k p m)).det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero i₀ (fun j ↦ by simp [Matrix.updateRow_self])
    | insert m s' hm ih =>
      rw [Finset.sum_insert hm, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ih,
        Finset.sum_insert hm]
  rw [hdet_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_ne : m ≠ i₀ ∧ m ≠ p := by
    have hm' := Finset.mem_inter.mp hm
    exact ⟨(Finset.mem_erase.mp hm'.1).1, (Finset.mem_erase.mp hm'.2).1⟩
  have hQ := det_insertThirdDerivRow_eq_zero hcomm hp hm_ne.1 hm_ne.2.symm
  obtain ⟨ε', _, hsign'⟩ := det_updateRow_insertRow_eq_sign_mul F x i₀
    (fun k ↦ thirdPartial F x k p m)
  have hM_upd : M.updateRow i₀ (fun k ↦ thirdPartial F x k p m) =
      Matrix.of (fun i k ↦ if i = i₀ then thirdPartial F x k p m
        else thirdPartial F x i₀ i k) := by
    ext i k
    rcases eq_or_ne i i₀ with rfl | hi <;> simp [M, Matrix.updateRow_apply, *]
  rw [hM_upd, hsign', hQ, mul_zero, mul_zero]

/-- Under the commutativity equations and $\mathrm{rank}(P) = n$, all diagonal entries of
$B = \sum_k A^k F_k$ are equal: $B_{pp} = B_{qq}$ for all $p, q$. -/
theorem constructedMetricMatrix_diag_eq {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hcomm : SatisfiesCommutativityAt F x) {i₀ : Fin (n + 1)}
    (hrank : (reducedThirdDerivMatrix F x i₀).rank = n) (p q : Fin (n + 1)) :
    constructedMetricMatrix F x i₀ p p = constructedMetricMatrix F x i₀ q q := by
  have hdiag_i0 : ∀ s : Fin (n + 1),
      constructedMetricMatrix F x i₀ i₀ i₀ = constructedMetricMatrix F x i₀ s s := by
    intro s
    by_cases hs : s = i₀
    · rw [hs]
    · rcases Fin.exists_succAbove_eq hs with ⟨r, rfl⟩
      have hli := reducedThirdDerivMatrix_linearIndependent_rows hrank
      have hrow_ne : (reducedThirdDerivMatrix F x i₀).row r ≠ 0 := hli.ne_zero r
      have hq_exists : ∃ c : Fin (n + 1), thirdPartial F x i₀ (i₀.succAbove r) c ≠ 0 := by
        by_contra hzero
        push Not at hzero
        exact hrow_ne (funext hzero)
      rcases hq_exists with ⟨c, hc⟩
      have hdet0 := det_diagDiff_eq_zero hcomm (p := i₀.succAbove r) (q := c) hs
      have hsum0 := sum_mul_metricCoeffVec_eq_zero_of_det_eq_zero hdet0
      have hfactor : thirdPartial F x i₀ (i₀.succAbove r) c *
          (constructedMetricMatrix F x i₀ i₀ i₀ -
            constructedMetricMatrix F x i₀ (i₀.succAbove r) (i₀.succAbove r)) = 0 := by
        calc thirdPartial F x i₀ (i₀.succAbove r) c *
              (constructedMetricMatrix F x i₀ i₀ i₀ -
                constructedMetricMatrix F x i₀ (i₀.succAbove r) (i₀.succAbove r))
            = ∑ k : Fin (n + 1),
                thirdPartial F x i₀ (i₀.succAbove r) c *
                  (thirdPartial F x k i₀ i₀ -
                    thirdPartial F x k (i₀.succAbove r) (i₀.succAbove r)) *
                  metricCoeffVec F x i₀ k := by
              simp only [constructedMetricMatrix_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 0 := hsum0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hc)
  rw [← hdiag_i0 p, ← hdiag_i0 q]

/-- Under the commutativity equations and $\mathrm{rank}(P) = n$, the matrix $B = \sum_k A^k F_k$
is a scalar multiple of the identity matrix. -/
theorem constructedMetricMatrix_eq_smul_one {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hcomm : SatisfiesCommutativityAt F x) {i₀ : Fin (n + 1)}
    (hrank : (reducedThirdDerivMatrix F x i₀).rank = n) :
    ∃ h : ℂ, constructedMetricMatrix F x i₀ = h • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  refine ⟨constructedMetricMatrix F x i₀ i₀ i₀, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [mul_one, constructedMetricMatrix_diag_eq hcomm hrank i i₀]
  · rw [mul_zero]
    exact constructedMetricMatrix_offDiag_eq_zero hcomm i₀ hij

/-- Under the commutativity equations, $\mathrm{rank}(P) = n$, and the existence of a
non-degenerate linear combination $G = \sum_k \eta^k F_k$, the matrix $B = \sum_k A^k F_k$ is a
nonzero scalar multiple of the identity matrix. -/
theorem constructedMetricMatrix_eq_smul_one_ne_zero {F : (Fin (n + 1) → ℂ) → ℂ}
    {x : Fin (n + 1) → ℂ} (hcomm : SatisfiesCommutativityAt F x) {i₀ : Fin (n + 1)}
    (hrank : (reducedThirdDerivMatrix F x i₀).rank = n)
    (hnondeg :
      ∃ η : Fin (n + 1) → ℂ, IsUnit (∑ k : Fin (n + 1), η k • thirdDerivMatrix F x k).det) :
    ∃ h : ℂ, h ≠ 0 ∧
      constructedMetricMatrix F x i₀ = h • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, _⟩
  obtain ⟨h, hB⟩ := constructedMetricMatrix_eq_smul_one hcomm hrank
  refine ⟨h, ?_, hB⟩
  intro hh
  rw [hh, zero_smul] at hB
  obtain ⟨η, hη⟩ := hnondeg
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ∑ k, η k • thirdDerivMatrix F x k
  have hGA : G *ᵥ metricCoeffVec F x i₀ = 0 := by
    ext j
    simp only [G, Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, thirdDerivMatrix_apply]
    have hswap :
        ∑ k : Fin (n + 1), (∑ l : Fin (n + 1), η l * thirdPartial F x l j k) *
            metricCoeffVec F x i₀ k =
          ∑ l : Fin (n + 1), η l *
            ∑ k : Fin (n + 1), metricCoeffVec F x i₀ k * thirdPartial F x k j l := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [thirdPartial_comm₁₃ hC3 l j k]
      ring
    rw [hswap]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hBjl := congrFun (congrFun hB j) l
    simp only [constructedMetricMatrix_apply, Matrix.zero_apply] at hBjl
    rw [hBjl, mul_zero]
  have hA0 : metricCoeffVec F x i₀ = 0 := by
    have h1 := congrArg (G⁻¹ *ᵥ ·) hGA
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hη, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1
  obtain ⟨k, hk⟩ := metricCoeffVec_ne_zero_of_rank hrank
  exact hk (congrFun hA0 k)

/-- Under the commutativity equations, $\mathrm{rank}(P) = n$, and the existence of a
non-degenerate linear combination $G = \sum_k \eta^k F_k$, $F$ solves the metric WDVV equations at
$x$ with respect to $B = \sum_k A^k F_k$. -/
theorem satisfiesMetricWDVVAt_constructedMetricMatrix {F : (Fin (n + 1) → ℂ) → ℂ}
    {x : Fin (n + 1) → ℂ} (hcomm : SatisfiesCommutativityAt F x) {i₀ : Fin (n + 1)}
    (hrank : (reducedThirdDerivMatrix F x i₀).rank = n)
    (hnondeg :
      ∃ η : Fin (n + 1) → ℂ, IsUnit (∑ k : Fin (n + 1), η k • thirdDerivMatrix F x k).det) :
    SatisfiesMetricWDVVAt F (constructedMetricMatrix F x i₀) x := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, hcomm_eq⟩
  obtain ⟨h, hh, hB⟩ := constructedMetricMatrix_eq_smul_one_ne_zero hcomm hrank hnondeg
  have hdetB : IsUnit (constructedMetricMatrix F x i₀).det := by
    rw [hB, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact IsUnit.mk0 _ (pow_ne_zero _ hh)
  have hBinv :
      (constructedMetricMatrix F x i₀)⁻¹ = h⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [hB, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hh,
      one_smul]
  refine (satisfiesMetricWDVVAt_iff F (constructedMetricMatrix F x i₀) x).mpr
    ⟨hC3, hdetB, ⟨metricCoeffVec F x i₀, rfl⟩, fun i j ↦ ?_⟩
  simp only [hBinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hcomm_eq i j]

/-- If the commutativity equations, $\mathrm{rank}(P) = n$, and existence of a non-degenerate
linear combination hold at every point of $U$, then $F$ solves the metric WDVV equations on $U$
with respect to $x \mapsto B(x)$. -/
theorem satisfiesMetricWDVVOn_constructedMetricMatrix {F : (Fin (n + 1) → ℂ) → ℂ}
    {U : Set (Fin (n + 1) → ℂ)} (hcomm : SatisfiesCommutativityOn F U) {i₀ : Fin (n + 1)}
    (hrank : ∀ x ∈ U, (reducedThirdDerivMatrix F x i₀).rank = n)
    (hnondeg : ∀ x ∈ U, ∃ η : Fin (n + 1) → ℂ,
      IsUnit (∑ k : Fin (n + 1), η k • thirdDerivMatrix F x k).det) :
    SatisfiesMetricWDVVOn F (fun x ↦ constructedMetricMatrix F x i₀) U :=
  (satisfiesMetricWDVVOn_iff F _ U).mpr fun x hx ↦
    satisfiesMetricWDVVAt_constructedMetricMatrix ((satisfiesCommutativityOn_iff F U).mp hcomm x hx)
      (hrank x hx) (hnondeg x hx)

/-- Change of non-degenerate linear combination in the metric WDVV equations: if $F$ satisfies
$F_i B^{-1} F_j = F_j B^{-1} F_i$ at $x$ for some non-degenerate linear combination $B$, then $F$
also satisfies $F_i G^{-1} F_j = F_j G^{-1} F_i$ for every non-degenerate linear combination
$G = \sum_k a^k F_k(x)$. -/
theorem satisfiesMetricWDVVAt_of_satisfiesMetricWDVVAt {F : (Fin (n + 1) → ℂ) → ℂ}
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {x : Fin (n + 1) → ℂ}
    (hB : SatisfiesMetricWDVVAt F B x) (a : Fin (n + 1) → ℂ)
    (hG : IsUnit (∑ k : Fin (n + 1), a k • thirdDerivMatrix F x k).det) :
    SatisfiesMetricWDVVAt F (∑ k : Fin (n + 1), a k • thirdDerivMatrix F x k) x := by
  rcases (satisfiesMetricWDVVAt_iff F B x).mp hB with ⟨hC3, hdetB, _, hWDVV_B⟩
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ∑ k, a k • thirdDerivMatrix F x k
  have hFBG : ∀ j : Fin (n + 1),
      thirdDerivMatrix F x j * B⁻¹ * G = G * B⁻¹ * thirdDerivMatrix F x j := by
    intro j
    simp only [G, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (a k • ·) (hWDVV_B j k)
  have haux : ∀ i j : Fin (n + 1),
      (thirdDerivMatrix F x i * G⁻¹ * thirdDerivMatrix F x j) * B⁻¹ * G =
        thirdDerivMatrix F x i * B⁻¹ * thirdDerivMatrix F x j := by
    intro i j
    calc (thirdDerivMatrix F x i * G⁻¹ * thirdDerivMatrix F x j) * B⁻¹ * G
        = thirdDerivMatrix F x i * G⁻¹ * (thirdDerivMatrix F x j * B⁻¹ * G) := by
          simp only [Matrix.mul_assoc]
      _ = thirdDerivMatrix F x i * G⁻¹ * (G * B⁻¹ * thirdDerivMatrix F x j) := by
          rw [hFBG j]
      _ = thirdDerivMatrix F x i * (G⁻¹ * G) * B⁻¹ * thirdDerivMatrix F x j := by
          simp only [Matrix.mul_assoc]
      _ = thirdDerivMatrix F x i * B⁻¹ * thirdDerivMatrix F x j := by
          rw [Matrix.nonsing_inv_mul G hG, Matrix.mul_one]
  refine (satisfiesMetricWDVVAt_iff F G x).mpr ⟨hC3, hG, ⟨a, rfl⟩, fun i j ↦ ?_⟩
  have heq_BG :
      (thirdDerivMatrix F x i * G⁻¹ * thirdDerivMatrix F x j) * B⁻¹ * G =
        (thirdDerivMatrix F x j * G⁻¹ * thirdDerivMatrix F x i) * B⁻¹ * G := by
    rw [haux i j, haux j i, hWDVV_B i j]
  calc thirdDerivMatrix F x i * G⁻¹ * thirdDerivMatrix F x j
      = (thirdDerivMatrix F x i * G⁻¹ * thirdDerivMatrix F x j) *
          (B⁻¹ * (G * G⁻¹) * B) := by
        rw [Matrix.mul_nonsing_inv G hG, Matrix.mul_one, Matrix.nonsing_inv_mul B hdetB,
          Matrix.mul_one]
    _ = ((thirdDerivMatrix F x i * G⁻¹ * thirdDerivMatrix F x j) * B⁻¹ * G) * G⁻¹ * B := by
        simp only [Matrix.mul_assoc]
    _ = ((thirdDerivMatrix F x j * G⁻¹ * thirdDerivMatrix F x i) * B⁻¹ * G) * G⁻¹ * B := by
        rw [heq_BG]
    _ = (thirdDerivMatrix F x j * G⁻¹ * thirdDerivMatrix F x i) *
          (B⁻¹ * (G * G⁻¹) * B) := by
        simp only [Matrix.mul_assoc]
    _ = thirdDerivMatrix F x j * G⁻¹ * thirdDerivMatrix F x i := by
        rw [Matrix.mul_nonsing_inv G hG, Matrix.mul_one, Matrix.nonsing_inv_mul B hdetB,
          Matrix.mul_one]

/-- Derivation of the generalized WDVV equations $F_i F_j^{-1} F_k = F_k F_j^{-1} F_i$ from the
metric WDVV equations $F_i B^{-1} F_k = F_k B^{-1} F_i$ when all matrices $F_j(x)$ are
non-degenerate. -/
theorem satisfiesGeneralizedWDVVAt_of_satisfiesMetricWDVVAt {F : (Fin (n + 1) → ℂ) → ℂ}
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {x : Fin (n + 1) → ℂ}
    (hB : SatisfiesMetricWDVVAt F B x)
    (hinv : ∀ j : Fin (n + 1), IsUnit (thirdDerivMatrix F x j).det) :
    SatisfiesGeneralizedWDVVAt F x := by
  rcases (satisfiesMetricWDVVAt_iff F B x).mp hB with ⟨hC3, _, _, _⟩
  refine (satisfiesGeneralizedWDVVAt_iff F x).mpr ⟨hC3, hinv, fun i j k ↦ ?_⟩
  have hFj : ∑ m : Fin (n + 1), stdBasisVec j m • thirdDerivMatrix F x m =
      thirdDerivMatrix F x j := by
    simp [stdBasisVec_apply]
  have hG := satisfiesMetricWDVVAt_of_satisfiesMetricWDVVAt hB (stdBasisVec j) (by
    rw [hFj]
    exact hinv j)
  rcases (satisfiesMetricWDVVAt_iff F _ x).mp hG with ⟨_, _, _, hWDVV_j⟩
  have hik := hWDVV_j i k
  rw [hFj] at hik
  exact hik

/-- Equivalence between the generalized WDVV equations $F_i F_j^{-1} F_k = F_k F_j^{-1} F_i$ and
the metric WDVV equations $F_i B^{-1} F_j = F_j B^{-1} F_i$ for any non-degenerate linear
combination $B = \sum_k A^k F_k(x)$ when all matrices $F_j(x)$ are non-degenerate. -/
theorem satisfiesGeneralizedWDVVAt_iff_satisfiesMetricWDVVAt {F : (Fin (n + 1) → ℂ) → ℂ}
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {x : Fin (n + 1) → ℂ}
    (hinv : ∀ j : Fin (n + 1), IsUnit (thirdDerivMatrix F x j).det)
    (hB_det : IsUnit B.det)
    (hB_lin : ∃ A : Fin (n + 1) → ℂ, B = ∑ k : Fin (n + 1), A k • thirdDerivMatrix F x k) :
    SatisfiesGeneralizedWDVVAt F x ↔ SatisfiesMetricWDVVAt F B x := by
  constructor
  · intro hgen
    rcases (satisfiesGeneralizedWDVVAt_iff F x).mp hgen with ⟨hC3, _, hWDVV⟩
    rcases hB_lin with ⟨A, rfl⟩
    have hF0_lin : ∃ a : Fin (n + 1) → ℂ,
        thirdDerivMatrix F x 0 = ∑ m : Fin (n + 1), a m • thirdDerivMatrix F x m := by
      refine ⟨stdBasisVec 0, ?_⟩
      simp [stdBasisVec_apply]
    have hF0_WDVV : SatisfiesMetricWDVVAt F (thirdDerivMatrix F x 0) x :=
      (satisfiesMetricWDVVAt_iff F (thirdDerivMatrix F x 0) x).mpr
        ⟨hC3, hinv 0, hF0_lin, fun i k ↦ hWDVV i 0 k⟩
    exact satisfiesMetricWDVVAt_of_satisfiesMetricWDVVAt hF0_WDVV A hB_det
  · intro hmetric
    exact satisfiesGeneralizedWDVVAt_of_satisfiesMetricWDVVAt hmetric hinv

/-- If $F$ satisfies the commutativity equations at $x$ and every $F_j(x)$ is invertible, then $F$
satisfies the generalized WDVV equations $F_i F_j^{-1} F_k = F_k F_j^{-1} F_i$. -/
theorem satisfiesGeneralizedWDVVAt_of_commutativity {F : (Fin (n + 1) → ℂ) → ℂ}
    {x : Fin (n + 1) → ℂ} (hcomm : SatisfiesCommutativityAt F x)
    (hinv : ∀ j : Fin (n + 1), IsUnit (thirdDerivMatrix F x j).det) :
    SatisfiesGeneralizedWDVVAt F x := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, hcomm_eq⟩
  refine (satisfiesGeneralizedWDVVAt_iff F x).mpr ⟨hC3, hinv, fun i j k ↦ ?_⟩
  have hcomm_inv : ∀ m : Fin (n + 1),
      thirdDerivMatrix F x m * (thirdDerivMatrix F x j)⁻¹ =
        (thirdDerivMatrix F x j)⁻¹ * thirdDerivMatrix F x m := by
    intro m
    calc thirdDerivMatrix F x m * (thirdDerivMatrix F x j)⁻¹
        = (thirdDerivMatrix F x j)⁻¹ * (thirdDerivMatrix F x j * thirdDerivMatrix F x m) *
            (thirdDerivMatrix F x j)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hinv j), Matrix.one_mul]
      _ = (thirdDerivMatrix F x j)⁻¹ * (thirdDerivMatrix F x m * thirdDerivMatrix F x j) *
            (thirdDerivMatrix F x j)⁻¹ := by
          rw [hcomm_eq j m]
      _ = (thirdDerivMatrix F x j)⁻¹ * thirdDerivMatrix F x m := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hinv j), Matrix.mul_one]
  calc thirdDerivMatrix F x i * (thirdDerivMatrix F x j)⁻¹ * thirdDerivMatrix F x k
      = (thirdDerivMatrix F x j)⁻¹ * (thirdDerivMatrix F x i * thirdDerivMatrix F x k) := by
        rw [hcomm_inv i, Matrix.mul_assoc]
    _ = (thirdDerivMatrix F x j)⁻¹ * (thirdDerivMatrix F x k * thirdDerivMatrix F x i) := by
        rw [hcomm_eq i k]
    _ = thirdDerivMatrix F x k * (thirdDerivMatrix F x j)⁻¹ * thirdDerivMatrix F x i := by
        rw [← Matrix.mul_assoc, ← hcomm_inv k]

/-- If $F$ satisfies the commutativity equations at $x$, then for any non-degenerate linear
combination $G = \sum_k a_k F_k(x)$, $F$ satisfies the metric WDVV equations
$F_i G^{-1} F_j = F_j G^{-1} F_i$. -/
theorem satisfiesMetricWDVVAt_of_commutativity {F : (Fin (n + 1) → ℂ) → ℂ} {x : Fin (n + 1) → ℂ}
    (hcomm : SatisfiesCommutativityAt F x) (a : Fin (n + 1) → ℂ)
    (hG : IsUnit (∑ k : Fin (n + 1), a k • thirdDerivMatrix F x k).det) :
    SatisfiesMetricWDVVAt F (∑ k : Fin (n + 1), a k • thirdDerivMatrix F x k) x := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, hcomm_eq⟩
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ∑ k, a k • thirdDerivMatrix F x k
  have hcomm_G : ∀ i : Fin (n + 1), thirdDerivMatrix F x i * G = G * thirdDerivMatrix F x i := by
    intro i
    simp only [G, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcomm_eq i k]
  refine (satisfiesMetricWDVVAt_iff F G x).mpr ⟨hC3, hG, ⟨a, rfl⟩, fun i j ↦ ?_⟩
  have hcomm_inv :
      ∀ i : Fin (n + 1), thirdDerivMatrix F x i * G⁻¹ = G⁻¹ * thirdDerivMatrix F x i := by
    intro i
    calc thirdDerivMatrix F x i * G⁻¹
        = G⁻¹ * (G * thirdDerivMatrix F x i) * G⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.one_mul]
      _ = G⁻¹ * (thirdDerivMatrix F x i * G) * G⁻¹ := by
          rw [← hcomm_G i]
      _ = G⁻¹ * thirdDerivMatrix F x i := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG, Matrix.mul_one]
  calc thirdDerivMatrix F x i * G⁻¹ * thirdDerivMatrix F x j
      = G⁻¹ * (thirdDerivMatrix F x i * thirdDerivMatrix F x j) := by
        rw [hcomm_inv i, Matrix.mul_assoc]
    _ = G⁻¹ * (thirdDerivMatrix F x j * thirdDerivMatrix F x i) := by
        rw [hcomm_eq i j]
    _ = thirdDerivMatrix F x j * G⁻¹ * thirdDerivMatrix F x i := by
        rw [← Matrix.mul_assoc, ← hcomm_inv j]

end MetricAndWDVV

end

end Papers.arxiv_2210_03111
