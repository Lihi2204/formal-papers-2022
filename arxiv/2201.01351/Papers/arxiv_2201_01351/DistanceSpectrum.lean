module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Młotkowski, "Quadratic embedding
   constants of path graphs", arXiv:2201.01351, https://arxiv.org/abs/2201.01351, DOI:
   https://doi.org/10.1016/j.laa.2022.02.037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01351.QuadraticEmbedding
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Distance Spectrum, Sturm–Liouville Operator, and QEC Maximizer of Path Graphs

Formalization using standard Lean axioms of the path-graph distance-matrix spectral theory and
Section 4 explicit maximizer identities from Wojciech Młotkowski, *Quadratic embedding constants
of path graphs* (`arXiv:2201.01351`,
`qecforpathscorrectedtry.tex`, lines 83–97 and 553–634), including
the Ruzieh–Powers second distance eigenvalue formula for odd path orders.

## Main declarations

* **Path distance matrix & Sturm–Liouville difference operator (`Papers.arxiv_2201_01351`)**:
  `distanceMatrix_pathGraph_apply`, `distanceMatrix_pathGraph_mulVec_one_sub_zero`,
  `distanceMatrix_pathGraph_mulVec_second_diff`, `distanceMatrix_pathGraph_mulVec_zero_add_last`,
  `eq_apply_zero_of_sub_two_mul_add_eq_zero`.
* **Explicit QEC maximizer (`Papers.arxiv_2201_01351`)**:
  `pathQecMaximizer`, `pathQecMaximizer_def`, `pathQecMaximizer_apply`,
  `pathQecMaximizer_one_based`, `sum_pathQecMaximizer_eq_zero`, `sum_sq_pathQecMaximizer`,
  `pathQecMaximizer_ne_zero`, `distanceMatrix_mulVec_pathQecMaximizer_apply`,
  `distanceMatrix_mulVec_pathQecMaximizer_of_even`, `le_distEigenvalues_one_pathGraph_of_even`,
  `sum_abs_sub_mul_pathQecMaximizer`, `sum_icc_abs_sub_mul_pathQecMaximizer`,
  `normedPathQecMaximizer`, `normedPathQecMaximizer_def`, `normedPathQecMaximizer_apply`,
  `mem_zeroOneFinsupp_normedPathQecMaximizer`, `distQuadForm_normedPathQecMaximizer`.
* **Ruzieh–Powers odd-order second distance eigenvalue (`Papers.arxiv_2201_01351`)**:
  `pathOddSecondEigenAngle`, `pathOddSecondEigenAngle_def`, `isGreatest_pathOddSecondEigenAngle`,
  `distEigenvalues_one_pathGraph_of_odd`, `distEigenvalues_one_pathGraph_lt_of_odd`.

## Source correspondence

Corresponds to `qecforpathscorrectedtry.tex`:
* Lines 83–96 (Ruzieh–Powers formula for $\lambda_2(P_n)$):
  `distanceMatrix_mulVec_pathQecMaximizer_of_even`,
  `le_distEigenvalues_one_pathGraph_of_even`, `pathOddSecondEigenAngle`,
  `isGreatest_pathOddSecondEigenAngle`,
  `distEigenvalues_one_pathGraph_of_odd`,
  `distEigenvalues_one_pathGraph_lt_of_odd`.
*  (lines 555–561): `pathQecMaximizer`,
  `pathQecMaximizer_one_based`,
  `distanceMatrix_mulVec_pathQecMaximizer_of_even`.
*  (lines 563–568): `sum_pathQecMaximizer_eq_zero`,
  `sum_sq_pathQecMaximizer`, `mem_zeroOneFinsupp_normedPathQecMaximizer`.
*  (lines 570–573): `sum_abs_sub_mul_pathQecMaximizer`,
  `sum_icc_abs_sub_mul_pathQecMaximizer`,
  `distQuadForm_normedPathQecMaximizer`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

open SimpleGraph

namespace Papers.arxiv_2201_01351

/-! ### 1. Path Distance Matrix and Sturm–Liouville Difference Operator -/

section SturmLiouville

/-- On `SimpleGraph.pathGraph n`, the `(i, j)`-entry of the real distance matrix equals
`|(i : ℝ) - (j : ℝ)|`. -/
theorem distanceMatrix_pathGraph_apply (n : ℕ) (i j : Fin n) :
    (pathGraph n).distanceMatrix ℝ i j = |((i.val : ℝ) - (j.val : ℝ))| := by
  rw [distanceMatrix_apply, dist_pathGraph, ← Int.cast_natCast, Int.natCast_natAbs,
    Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

private lemma distanceMatrix_pathGraph_mulVec_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    ((pathGraph n).distanceMatrix ℝ *ᵥ v) i =
      ∑ j : Fin n, |((i.val : ℝ) - (j.val : ℝ))| * v j := by
  simp only [Matrix.mulVec, dotProduct, distanceMatrix_pathGraph_apply]

/-- First difference at `0` of `(pathGraph n).distanceMatrix ℝ *ᵥ v` for `2 ≤ n`:
`w 1 - w 0 = 2 * v 0 - ∑ j, v j`. -/
theorem distanceMatrix_pathGraph_mulVec_one_sub_zero {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) :
    ((pathGraph n).distanceMatrix ℝ *ᵥ v) ⟨1, hn⟩ -
      ((pathGraph n).distanceMatrix ℝ *ᵥ v) ⟨0, by omega⟩ =
    2 * v ⟨0, by omega⟩ - ∑ j : Fin n, v j := by
  rw [distanceMatrix_pathGraph_mulVec_apply, distanceMatrix_pathGraph_mulVec_apply,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin n,
      |(((⟨1, hn⟩ : Fin n).val : ℝ) - (j.val : ℝ))| * v j -
        |(((⟨0, by omega⟩ : Fin n).val : ℝ) - (j.val : ℝ))| * v j =
      (if j = ⟨0, by omega⟩ then 2 * v j else 0) - v j := fun j ↦ by
    by_cases hj : j = ⟨0, by omega⟩
    · subst hj; norm_num; ring
    · have hj_pos : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hj (Fin.ext h)
      have hj1 : (1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj_pos
      have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
      simp only [hj, ↓reduceIte, Nat.cast_one, Nat.cast_zero]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]; simp

/-- Interior Sturm–Liouville second difference of `(pathGraph n).distanceMatrix ℝ *ᵥ v`:
for `k + 2 < n`, `w (k + 2) - 2 * w (k + 1) + w k = 2 * v (k + 1)`. -/
theorem distanceMatrix_pathGraph_mulVec_second_diff {n k : ℕ} (hk : k + 2 < n)
    (v : Fin n → ℝ) :
    ((pathGraph n).distanceMatrix ℝ *ᵥ v) ⟨k + 2, hk⟩ -
      2 * ((pathGraph n).distanceMatrix ℝ *ᵥ v) ⟨k + 1, by omega⟩ +
      ((pathGraph n).distanceMatrix ℝ *ᵥ v) ⟨k, by omega⟩ =
    2 * v ⟨k + 1, by omega⟩ := by
  rw [distanceMatrix_pathGraph_mulVec_apply, distanceMatrix_pathGraph_mulVec_apply,
    distanceMatrix_pathGraph_mulVec_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin n,
      |(((⟨k + 2, hk⟩ : Fin n).val : ℝ) - (j.val : ℝ))| * v j -
        2 * (|(((⟨k + 1, by omega⟩ : Fin n).val : ℝ) - (j.val : ℝ))| * v j) +
        |(((⟨k, by omega⟩ : Fin n).val : ℝ) - (j.val : ℝ))| * v j =
      if j = ⟨k + 1, by omega⟩ then 2 * v j else 0 := fun j ↦ by
    by_cases hj : j = ⟨k + 1, by omega⟩
    · subst hj
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      rw [show (k : ℝ) + 2 - ((k : ℝ) + 1) = 1 by ring,
        show (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 by ring,
        show (k : ℝ) - ((k : ℝ) + 1) = -1 by ring]
      norm_num; ring
    · have hne : j.val ≠ k + 1 := fun h ↦ hj (Fin.ext h)
      simp only [hj, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      rcases (by omega : j.val ≤ k ∨ k + 2 ≤ j.val) with hle | hge
      · have hjle : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
      · have hjge : (k : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast hge
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
  simp_rw [hterm]; simp

/-- Sum of the two endpoint entries of `(pathGraph n).distanceMatrix ℝ *ᵥ v` for `1 ≤ n`:
`w 0 + w (n - 1) = (n - 1) * ∑ j, v j`. -/
theorem distanceMatrix_pathGraph_mulVec_zero_add_last {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) :
    ((pathGraph n).distanceMatrix ℝ *ᵥ v) ⟨0, hn⟩ +
      ((pathGraph n).distanceMatrix ℝ *ᵥ v) ⟨n - 1, by omega⟩ =
    ((n : ℝ) - 1) * ∑ j : Fin n, v j := by
  rw [distanceMatrix_pathGraph_mulVec_apply, distanceMatrix_pathGraph_mulVec_apply,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_cast : (j.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j.val ≤ n - 1)
  have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
  dsimp only
  rw [Nat.cast_zero, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), Nat.cast_sub hn,
    Nat.cast_one]; ring

/-- Constant-vector criterion for discrete Sturm–Liouville operators on `Fin n`: if `z 1 = z 0` and
all interior second differences `z (k + 2) - 2 * z (k + 1) + z k` vanish, then `z` is constant. -/
theorem eq_apply_zero_of_sub_two_mul_add_eq_zero {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℝ)
    (h01 : z ⟨1, hn⟩ = z ⟨0, by omega⟩)
    (hdiff : ∀ k (hk : k + 2 < n),
      z ⟨k + 2, hk⟩ - 2 * z ⟨k + 1, by omega⟩ + z ⟨k, by omega⟩ = 0)
    (i : Fin n) : z i = z ⟨0, by omega⟩ := by
  have hall : ∀ m (hm : m < n), z ⟨m, hm⟩ = z ⟨0, by omega⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; rcases m with _ | _ | k
      · rfl
      · exact h01
      · linarith [ih k (by omega) (by omega), ih (k + 1) (by omega) (by omega), hdiff k hm]
  exact hall i.val i.isLt

private lemma distanceMatrix_pathGraph_mulVec_sub_smul_const {n : ℕ} (hn : 2 ≤ n)
    {c μ : ℝ} (hc : c ≠ 0) (hμ : μ = -1 / c) {v : Fin n → ℝ}
    (hv_diff : ∀ k (hk : k + 2 < n),
      v ⟨k + 2, hk⟩ - 2 * v ⟨k + 1, by omega⟩ + v ⟨k, by omega⟩ = -2 * c * v ⟨k + 1, by omega⟩)
    (hv_01 : c * (2 * v ⟨0, by omega⟩ - ∑ j : Fin n, v j) + (v ⟨1, hn⟩ - v ⟨0, by omega⟩) = 0)
    (i : Fin n) :
    ((pathGraph n).distanceMatrix ℝ *ᵥ v) i - μ * v i =
      ((pathGraph n).distanceMatrix ℝ *ᵥ v) ⟨0, by omega⟩ - μ * v ⟨0, by omega⟩ := by
  let z : Fin n → ℝ := (pathGraph n).distanceMatrix ℝ *ᵥ v - μ • v
  have hcμ : c * μ = -1 := by rw [hμ]; field_simp
  have hz01 : z ⟨1, hn⟩ = z ⟨0, by omega⟩ := by
    have hmul : c * (z ⟨1, hn⟩ - z ⟨0, by omega⟩) = 0 := by
      have hexp : c * (z ⟨1, hn⟩ - z ⟨0, by omega⟩) =
          c * (((pathGraph n).distanceMatrix ℝ *ᵥ v) ⟨1, hn⟩ -
            ((pathGraph n).distanceMatrix ℝ *ᵥ v) ⟨0, by omega⟩) +
          (v ⟨1, hn⟩ - v ⟨0, by omega⟩) := by
        dsimp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -(v ⟨1, hn⟩ - v ⟨0, by omega⟩) * hcμ
      rw [hexp, distanceMatrix_pathGraph_mulVec_one_sub_zero hn v]; exact hv_01
    linarith [(mul_eq_zero.mp hmul).resolve_left hc]
  have hzdiff : ∀ k (hk : k + 2 < n),
      z ⟨k + 2, hk⟩ - 2 * z ⟨k + 1, by omega⟩ + z ⟨k, by omega⟩ = 0 := fun k hk ↦ by
    have hw := distanceMatrix_pathGraph_mulVec_second_diff hk v
    have hμv : μ * (v ⟨k + 2, hk⟩ - 2 * v ⟨k + 1, by omega⟩ + v ⟨k, by omega⟩) =
        2 * v ⟨k + 1, by omega⟩ := by
      rw [hv_diff k hk]; linear_combination 2 * v ⟨k + 1, by omega⟩ * (-hcμ)
    dsimp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  exact eq_apply_zero_of_sub_two_mul_add_eq_zero hn z hz01 hzdiff i

end SturmLiouville

/-! ### 2. Explicit QEC Maximizer and Distance Quadratic Form Evaluation -/

section PathQecMaximizer

private lemma sin_add_sin_sub (x y : ℝ) :
    Real.sin (x + y) + Real.sin (x - y) = 2 * Real.sin x * Real.cos y := by
  rw [Real.sin_add, Real.sin_sub]; ring
private lemma sin_add_sub_sin_sub (x y : ℝ) :
    Real.sin (x + y) - Real.sin (x - y) = 2 * Real.cos x * Real.sin y := by
  rw [Real.sin_add, Real.sin_sub]; ring
private lemma cos_add_cos_sub (x y : ℝ) :
    Real.cos (x + y) + Real.cos (x - y) = 2 * Real.cos x * Real.cos y := by
  rw [Real.cos_add, Real.cos_sub]; ring
private lemma cos_sub_sub_cos_add (x y : ℝ) :
    Real.cos (x - y) - Real.cos (x + y) = 2 * Real.sin x * Real.sin y := by
  rw [Real.cos_sub, Real.cos_add]; ring
private lemma two_mul_sin_sq (x : ℝ) : 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x) := by
  linarith [Real.cos_two_mul x, Real.sin_sq_add_cos_sq x]
private lemma two_mul_cos_sq (x : ℝ) : 2 * Real.cos x ^ 2 = 1 + Real.cos (2 * x) := by
  linarith [Real.cos_two_mul x]

private lemma cos_pi_div_two_mul_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.cos (Real.pi / (2 * (n : ℝ))) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < Real.pi / (2 * (n : ℝ)) := div_pos hpi (by positivity)
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

private lemma one_add_cos_pi_div_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 1 + Real.cos (Real.pi / (n : ℝ)) := by
  rw [show Real.pi / (n : ℝ) = 2 * (Real.pi / (2 * (n : ℝ))) by ring, ← two_mul_cos_sq]
  have hcos := cos_pi_div_two_mul_pos hn; positivity

private lemma distEigenvalues_zero_pos_of_mulVec_eq_smul_neg {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0)
    (heig : G.distanceMatrix ℝ *ᵥ v = μ • v) (hμ : μ < 0) (h0 : 0 < Fintype.card V) :
    0 < distEigenvalues G ⟨0, h0⟩ := by
  obtain ⟨i₀, rfl⟩ := exists_eq_distEigenvalues_of_mulVec_eq_smul G hv heig
  by_contra! hnonpos
  have hall : ∀ i : Fin (Fintype.card V), distEigenvalues G i ≤ 0 := fun i ↦
    (distEigenvalues_antitone G (Fin.mk_le_mk.mpr (Nat.zero_le i.val))).trans hnonpos
  have hsum := sum_distEigenvalues_eq_zero G
  rw [← Finset.add_sum_erase Finset.univ (distEigenvalues G) (Finset.mem_univ i₀)] at hsum
  linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ.erase i₀) ↦ hall j]

/-- Młotkowski's explicit vector `x_n : Fin n → ℝ` attaining the quadratic embedding constant of
`pathGraph n` after normalization, defined in 0-based coordinates by
`x_n(i) = (-1)^(i + 1) * sin ((2 * i + 1) * π / (2 * n))`. -/
noncomputable def pathQecMaximizer (n : ℕ) (i : Fin n) : ℝ :=
  (-1 : ℝ) ^ (i.val + 1) * Real.sin ((2 * (i.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))

/-- Definitional unfolding of `pathQecMaximizer`. -/
theorem pathQecMaximizer_def (n : ℕ) :
    pathQecMaximizer n = fun i : Fin n ↦
      (-1 : ℝ) ^ (i.val + 1) * Real.sin ((2 * (i.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) := rfl

@[simp, grind =]
theorem pathQecMaximizer_apply (n : ℕ) (i : Fin n) :
    pathQecMaximizer n i =
      (-1 : ℝ) ^ (i.val + 1) * Real.sin ((2 * (i.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) := rfl

/-- One-based coordinate presentation `x_{n, k} = (-1)^k * sin ((2 * k - 1) * π / (2 * n))` of
`pathQecMaximizer` for `k = i.val + 1`. -/
theorem pathQecMaximizer_one_based (n : ℕ) (i : Fin n) :
    pathQecMaximizer n i =
      (-1 : ℝ) ^ (i.val + 1) *
        Real.sin ((2 * ((i.val + 1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (n : ℝ))) := by
  rw [pathQecMaximizer_apply]; push_cast; ring_nf

/-- For `2 ≤ n`, the entries of `pathQecMaximizer n` sum to `0`. -/
theorem sum_pathQecMaximizer_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, pathQecMaximizer n i = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (n : ℝ))) := cos_pi_div_two_mul_pos hn
  have h2cos_ne : 2 * Real.cos (Real.pi / (2 * (n : ℝ))) ≠ 0 := by positivity
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * Real.sin ((k : ℝ) * Real.pi / (n : ℝ))
  have hstep : ∀ k : ℕ,
      2 * Real.cos (Real.pi / (2 * (n : ℝ))) *
        ((-1 : ℝ) ^ (k + 1) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))) =
      f (k + 1) - f k := fun k ↦ by
    dsimp only [f]; push_cast
    have htrig := sin_add_sin_sub ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))
      (Real.pi / (2 * (n : ℝ)))
    rw [show (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) + Real.pi / (2 * (n : ℝ)) =
        ((k : ℝ) + 1) * Real.pi / (n : ℝ) by field_simp; ring,
      show (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) - Real.pi / (2 * (n : ℝ)) =
        (k : ℝ) * Real.pi / (n : ℝ) by field_simp; ring] at htrig
    rw [pow_succ (-1 : ℝ) k]; linear_combination ((-1 : ℝ) ^ k) * htrig
  have hmul : 2 * Real.cos (Real.pi / (2 * (n : ℝ))) * ∑ i : Fin n, pathQecMaximizer n i = 0 := by
    simp_rw [pathQecMaximizer_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (-1 : ℝ) ^ (k + 1) *
      Real.sin ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))), Finset.mul_sum]
    simp_rw [hstep]
    rw [Finset.sum_range_sub f n]; dsimp only [f]
    rw [mul_div_cancel_left₀ Real.pi hn_ne, Real.sin_pi, Nat.cast_zero, zero_mul, zero_div,
      Real.sin_zero]; ring
  exact (mul_eq_zero.mp hmul).resolve_left h2cos_ne

/-- For `2 ≤ n`, the squared Euclidean norm of `pathQecMaximizer n` equals `n / 2`. -/
theorem sum_sq_pathQecMaximizer {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, pathQecMaximizer n i ^ 2 = (n : ℝ) / 2 := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos hpi (by positivity)) (div_lt_self hpi (by linarith))
  have h2sin_ne : 2 * Real.sin (Real.pi / (n : ℝ)) ≠ 0 := by positivity
  have hcos_sum : ∑ k ∈ Finset.range n, Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (n : ℝ)) = 0 := by
    let g : ℕ → ℝ := fun k ↦ Real.sin (2 * (k : ℝ) * Real.pi / (n : ℝ))
    have hstep : ∀ k : ℕ,
        2 * Real.sin (Real.pi / (n : ℝ)) * Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (n : ℝ)) =
        g (k + 1) - g k := fun k ↦ by
      dsimp only [g]; push_cast
      have htrig := sin_add_sub_sin_sub ((2 * (k : ℝ) + 1) * Real.pi / (n : ℝ))
        (Real.pi / (n : ℝ))
      rw [show (2 * (k : ℝ) + 1) * Real.pi / (n : ℝ) + Real.pi / (n : ℝ) =
          2 * ((k : ℝ) + 1) * Real.pi / (n : ℝ) by field_simp; ring,
        show (2 * (k : ℝ) + 1) * Real.pi / (n : ℝ) - Real.pi / (n : ℝ) =
          2 * (k : ℝ) * Real.pi / (n : ℝ) by field_simp; ring] at htrig
      linarith
    have hmul : 2 * Real.sin (Real.pi / (n : ℝ)) *
        ∑ k ∈ Finset.range n, Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (n : ℝ)) = 0 := by
      rw [Finset.mul_sum]; simp_rw [hstep]; rw [Finset.sum_range_sub g n]; dsimp only [g]
      rw [show 2 * (n : ℝ) * Real.pi / (n : ℝ) = 2 * Real.pi by field_simp, Real.sin_two_pi,
        Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.sin_zero, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left h2sin_ne
  have hsq_term : ∀ i : Fin n,
      2 * pathQecMaximizer n i ^ 2 =
        1 - Real.cos ((2 * (i.val : ℝ) + 1) * Real.pi / (n : ℝ)) := fun i ↦ by
    rw [pathQecMaximizer_apply, mul_pow, ← pow_mul, mul_comm (i.val + 1) 2, pow_mul, neg_one_sq,
      one_pow, one_mul, two_mul_sin_sq]; congr 2; ring
  have h2sum : 2 * ∑ i : Fin n, pathQecMaximizer n i ^ 2 = (n : ℝ) := by
    rw [Finset.mul_sum]; simp_rw [hsq_term]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ 1 - Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (n : ℝ))),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      hcos_sum, sub_zero]
  linarith

/-- For `2 ≤ n`, `pathQecMaximizer n` is nonzero. -/
theorem pathQecMaximizer_ne_zero {n : ℕ} (hn : 2 ≤ n) : pathQecMaximizer n ≠ 0 := fun hzero ↦ by
  have hsq := sum_sq_pathQecMaximizer hn
  rw [hzero] at hsq
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hsq
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  linarith

private lemma pathQecMaximizer_second_diff {n k : ℕ} (hk : k + 2 < n) :
    pathQecMaximizer n ⟨k + 2, hk⟩ - 2 * pathQecMaximizer n ⟨k + 1, by omega⟩ +
      pathQecMaximizer n ⟨k, by omega⟩ =
    -2 * (1 + Real.cos (Real.pi / (n : ℝ))) * pathQecMaximizer n ⟨k + 1, by omega⟩ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [pathQecMaximizer_apply]; push_cast
  set θ : ℝ := (2 * ((k : ℝ) + 1) + 1) * Real.pi / (2 * (n : ℝ))
  set δ : ℝ := Real.pi / (n : ℝ)
  rw [show (2 * ((k : ℝ) + 2) + 1) * Real.pi / (2 * (n : ℝ)) = θ + δ by
      dsimp only [θ, δ]; field_simp; ring,
    show (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) = θ - δ by
      dsimp only [θ, δ]; field_simp; ring,
    show (-1 : ℝ) ^ (k + 2 + 1) = -((-1 : ℝ) ^ (k + 1 + 1)) by rw [pow_succ]; ring,
    show (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ (k + 1 + 1)) by rw [pow_succ]; ring]
  linear_combination ((-1 : ℝ) ^ (k + 1 + 1)) * (-sin_add_sin_sub θ δ)

private lemma pathQecMaximizer_one_sub_zero {n : ℕ} (hn : 2 ≤ n) :
    pathQecMaximizer n ⟨1, hn⟩ - pathQecMaximizer n ⟨0, by omega⟩ =
      -2 * (1 + Real.cos (Real.pi / (n : ℝ))) * pathQecMaximizer n ⟨0, by omega⟩ := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  simp only [pathQecMaximizer_apply, zero_add, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero,
    mul_one]
  set α : ℝ := Real.pi / (2 * (n : ℝ))
  rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul,
    show (2 + 1 : ℝ) * Real.pi / (2 * (n : ℝ)) = 2 * α + α by dsimp only [α]; field_simp,
    show (1 : ℝ) * Real.pi / (2 * (n : ℝ)) = α by dsimp only [α]; ring,
    show Real.pi / (n : ℝ) = 2 * α by dsimp only [α]; ring, ← two_mul_cos_sq]
  have htrig := sin_add_sin_sub (2 * α) α
  rw [show 2 * α - α = α by ring, Real.sin_two_mul] at htrig
  linarith

/-- Entrywise action of `(pathGraph n).distanceMatrix ℝ` on `pathQecMaximizer n` for all
`2 ≤ n` (both parities): `D *ᵥ x_n` equals `(-1 / (1 + cos (π / n))) • x_n` plus an explicit
constant vector that vanishes when `n` is even. -/
theorem distanceMatrix_mulVec_pathQecMaximizer_apply {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((pathGraph n).distanceMatrix ℝ *ᵥ pathQecMaximizer n) i =
      -1 / (1 + Real.cos (Real.pi / (n : ℝ))) * pathQecMaximizer n i +
        -1 / (1 + Real.cos (Real.pi / (n : ℝ))) * ((1 - (-1 : ℝ) ^ n) / 2) *
          Real.sin (Real.pi / (2 * (n : ℝ))) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hden_ne : 1 + Real.cos (Real.pi / (n : ℝ)) ≠ 0 := (one_add_cos_pi_div_pos hn).ne'
  set μ : ℝ := -1 / (1 + Real.cos (Real.pi / (n : ℝ)))
  have hconst : ∀ j : Fin n,
      ((pathGraph n).distanceMatrix ℝ *ᵥ pathQecMaximizer n) j - μ * pathQecMaximizer n j =
        ((pathGraph n).distanceMatrix ℝ *ᵥ pathQecMaximizer n) ⟨0, by omega⟩ -
          μ * pathQecMaximizer n ⟨0, by omega⟩ :=
    distanceMatrix_pathGraph_mulVec_sub_smul_const hn hden_ne rfl
      (fun _ hk ↦ pathQecMaximizer_second_diff hk)
      (by rw [sum_pathQecMaximizer_eq_zero hn, sub_zero, pathQecMaximizer_one_sub_zero hn]; ring)
  have hend_w := distanceMatrix_pathGraph_mulVec_zero_add_last (by omega : 1 ≤ n)
    (pathQecMaximizer n)
  rw [sum_pathQecMaximizer_eq_zero hn, mul_zero] at hend_w
  have hx0 : pathQecMaximizer n ⟨0, by omega⟩ = -Real.sin (Real.pi / (2 * (n : ℝ))) := by
    simp only [pathQecMaximizer_apply, zero_add, pow_one, Nat.cast_zero, mul_zero, one_mul]; ring
  have hxn : pathQecMaximizer n ⟨n - 1, by omega⟩ =
      (-1 : ℝ) ^ n * Real.sin (Real.pi / (2 * (n : ℝ))) := by
    simp only [pathQecMaximizer_apply]
    have hn1 : 1 ≤ n := by omega
    rw [show n - 1 + 1 = n by omega, Nat.cast_sub hn1, Nat.cast_one,
      show (2 * ((n : ℝ) - 1) + 1) * Real.pi / (2 * (n : ℝ)) =
        Real.pi - Real.pi / (2 * (n : ℝ)) by field_simp; ring, Real.sin_pi_sub]
  have hcl := hconst ⟨n - 1, by omega⟩; rw [hx0, hxn] at hcl
  have hci := hconst i; rw [hx0] at hci
  linarith [hci, hcl, hend_w]

/-- For even `n ≥ 2`, `pathQecMaximizer n` is an exact eigenvector of
`(pathGraph n).distanceMatrix ℝ` with eigenvalue `-1 / (1 + cos (π / n))`. -/
theorem distanceMatrix_mulVec_pathQecMaximizer_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (pathGraph n).distanceMatrix ℝ *ᵥ pathQecMaximizer n =
      (-1 / (1 + Real.cos (Real.pi / (n : ℝ)))) • pathQecMaximizer n := by
  ext i
  rw [distanceMatrix_mulVec_pathQecMaximizer_apply hn i, heven.neg_one_pow, sub_self, zero_div,
    mul_zero, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul]

/-- For even `n ≥ 2`, `-1 / (1 + cos (π / n))` is bounded above by the second distance eigenvalue
of `pathGraph n`. -/
theorem le_distEigenvalues_one_pathGraph_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    -1 / (1 + Real.cos (Real.pi / (n : ℝ))) ≤
      distEigenvalues (pathGraph n) ⟨1, by rw [Fintype.card_fin]; exact hn⟩ := by
  have hμ_neg : -1 / (1 + Real.cos (Real.pi / (n : ℝ))) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (one_add_cos_pi_div_pos hn)
  have h0_card : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hpos := distEigenvalues_zero_pos_of_mulVec_eq_smul_neg (pathGraph n)
    (pathQecMaximizer_ne_zero hn) (distanceMatrix_mulVec_pathQecMaximizer_of_even hn heven)
    hμ_neg h0_card
  exact le_distEigenvalues_one_of_mulVec_eq_smul_of_lt (pathGraph n)
    (by rw [Fintype.card_fin]; exact hn) (pathQecMaximizer_ne_zero hn)
    (distanceMatrix_mulVec_pathQecMaximizer_of_even hn heven) (hμ_neg.trans hpos)

/-- Zero-based evaluation of the double distance sum on `pathQecMaximizer n` (`n ≥ 2`):
`∑ i, ∑ j, |i - j| * x_n(i) * x_n(j) = (-1 / (1 + cos (π / n))) * (n / 2)`. -/
theorem sum_abs_sub_mul_pathQecMaximizer {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, ∑ j : Fin n,
      |((i.val : ℝ) - (j.val : ℝ))| * pathQecMaximizer n i * pathQecMaximizer n j =
    -1 / (1 + Real.cos (Real.pi / (n : ℝ))) * ((n : ℝ) / 2) := by
  set μ : ℝ := -1 / (1 + Real.cos (Real.pi / (n : ℝ)))
  set c : ℝ := μ * ((1 - (-1 : ℝ) ^ n) / 2) * Real.sin (Real.pi / (2 * (n : ℝ)))
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, |((i.val : ℝ) - (j.val : ℝ))| * pathQecMaximizer n i * pathQecMaximizer n j) =
      μ * pathQecMaximizer n i ^ 2 + c * pathQecMaximizer n i := fun i ↦ by
    have hmul :
        (∑ j : Fin n, |((i.val : ℝ) - (j.val : ℝ))| * pathQecMaximizer n i * pathQecMaximizer n j) =
        pathQecMaximizer n i * ((pathGraph n).distanceMatrix ℝ *ᵥ pathQecMaximizer n) i := by
      rw [distanceMatrix_pathGraph_mulVec_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, distanceMatrix_mulVec_pathQecMaximizer_apply hn i]; ring
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sq_pathQecMaximizer hn,
    sum_pathQecMaximizer_eq_zero hn, mul_zero, add_zero]

/-- One-based `Finset.Icc 1 n` evaluation of the double distance sum
`∑_{i,j=1}^n |i - j| x_{n,i} x_{n,j} = (-1 / (1 + cos (π / n))) * (n / 2)`. -/
theorem sum_icc_abs_sub_mul_pathQecMaximizer {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
      |((i : ℝ) - (j : ℝ))| *
        ((-1 : ℝ) ^ i * Real.sin ((2 * (i : ℝ) - 1) * Real.pi / (2 * (n : ℝ)))) *
        ((-1 : ℝ) ^ j * Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (n : ℝ)))) =
    -1 / (1 + Real.cos (Real.pi / (n : ℝ))) * ((n : ℝ) / 2) := by
  rw [← sum_abs_sub_mul_pathQecMaximizer hn]; symm
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.val + 1)
    (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun b hb ↦ ⟨⟨b - 1, by rw [Finset.mem_Icc] at hb; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Icc] at hb; dsimp only; omega⟩)
    fun i _ ↦ Finset.sum_bij (fun (j : Fin n) _ ↦ j.val + 1)
      (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun b hb ↦ ⟨⟨b - 1, by rw [Finset.mem_Icc] at hb; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_Icc] at hb; dsimp only; omega⟩)
      fun j _ ↦ ?_
  rw [pathQecMaximizer_one_based n i, pathQecMaximizer_one_based n j]; congr 2; push_cast; ring_nf

/-- Unit-norm zero-sum finitely supported function on `Fin n` obtained by normalizing
`pathQecMaximizer n` by `(√(n / 2))⁻¹`. -/
noncomputable def normedPathQecMaximizer (n : ℕ) : Fin n →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm ((Real.sqrt ((n : ℝ) / 2))⁻¹ • pathQecMaximizer n)

/-- Definitional unfolding of `normedPathQecMaximizer`. -/
theorem normedPathQecMaximizer_def (n : ℕ) :
    normedPathQecMaximizer n =
      Finsupp.equivFunOnFinite.symm ((Real.sqrt ((n : ℝ) / 2))⁻¹ • pathQecMaximizer n) := rfl

@[simp, grind =]
theorem normedPathQecMaximizer_apply (n : ℕ) (i : Fin n) :
    normedPathQecMaximizer n i = (Real.sqrt ((n : ℝ) / 2))⁻¹ * pathQecMaximizer n i := rfl

/-- For `2 ≤ n`, `normedPathQecMaximizer n` belongs to `zeroOneFinsupp (Fin n)`. -/
theorem mem_zeroOneFinsupp_normedPathQecMaximizer {n : ℕ} (hn : 2 ≤ n) :
    normedPathQecMaximizer n ∈ zeroOneFinsupp (Fin n) := by
  rw [mem_zeroOneFinsupp_iff]
  refine ⟨?_, ?_⟩
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp_rw [normedPathQecMaximizer_apply]
    rw [← Finset.mul_sum, sum_pathQecMaximizer_eq_zero hn, mul_zero]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ by norm_num)]
    have hn_half_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    simp_rw [normedPathQecMaximizer_apply, mul_pow]
    rw [← Finset.mul_sum, sum_sq_pathQecMaximizer hn, inv_pow, Real.sq_sqrt hn_half_pos.le,
      inv_mul_cancel₀ hn_half_pos.ne']

/-- For `2 ≤ n`, the distance quadratic form of `pathGraph n` evaluated at
`normedPathQecMaximizer n` equals `-1 / (1 + cos (π / n))`. -/
theorem distQuadForm_normedPathQecMaximizer {n : ℕ} (hn : 2 ≤ n) :
    distQuadForm (pathGraph n) (normedPathQecMaximizer n) =
      -1 / (1 + Real.cos (Real.pi / (n : ℝ))) := by
  have hn_half_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  rw [distQuadForm_eq_sum_fintype]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
        ((pathGraph n).dist i j : ℝ) * normedPathQecMaximizer n i * normedPathQecMaximizer n j) =
      ((Real.sqrt ((n : ℝ) / 2))⁻¹) ^ 2 *
        ∑ i : Fin n, ∑ j : Fin n,
          |((i.val : ℝ) - (j.val : ℝ))| * pathQecMaximizer n i * pathQecMaximizer n j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← distanceMatrix_apply, distanceMatrix_pathGraph_apply, normedPathQecMaximizer_apply,
      normedPathQecMaximizer_apply]; ring
  rw [hsum, sum_abs_sub_mul_pathQecMaximizer hn, inv_pow, Real.sq_sqrt hn_half_pos.le]; field_simp

end PathQecMaximizer

/-! ### 3. Ruzieh–Powers Second Distance Eigenvalue Formula for Odd Path Orders -/

section RuziehPowersOdd

/-- For an odd path order `n ≥ 3`, the largest angle `θ* ∈ (0, π)` solving the Ruzieh–Powers
secular equation `tan (θ / 2) * tan (n * θ / 2) = -1 / n`. -/
noncomputable def pathOddSecondEigenAngle (n : ℕ) : ℝ :=
  sSup {θ ∈ Set.Ioo 0 Real.pi | Real.tan (θ / 2) * Real.tan ((n : ℝ) * θ / 2) = -1 / (n : ℝ)}

/-- Definitional unfolding of `pathOddSecondEigenAngle`. -/
theorem pathOddSecondEigenAngle_def (n : ℕ) :
    pathOddSecondEigenAngle n =
      sSup {θ ∈ Set.Ioo 0 Real.pi |
        Real.tan (θ / 2) * Real.tan ((n : ℝ) * θ / 2) = -1 / (n : ℝ)} := rfl

private noncomputable def ruziehSecular (n : ℕ) (θ : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * θ / 2) * Real.cos (θ / 2) +
    (n : ℝ) * Real.sin ((n : ℝ) * θ / 2) * Real.sin (θ / 2)
private noncomputable def pathEigenFunc (θ : ℝ) : ℝ := -1 / (1 - Real.cos θ)
private lemma one_sub_cos_eq_two_mul_sin_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  nth_rw 1 [show θ = 2 * (θ / 2) by ring]; rw [← two_mul_sin_sq]
private lemma one_sub_cos_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : 0 < 1 - Real.cos θ := by
  rw [one_sub_cos_eq_two_mul_sin_sq]
  have hs := Real.sin_pos_of_pos_of_lt_pi (x := θ / 2) (by linarith [hθ.1])
    (by linarith [hθ.2, Real.pi_pos])
  positivity
private lemma pathEigenFunc_neg {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : pathEigenFunc θ < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (one_sub_cos_pos hθ)

private lemma strictMonoOn_pathEigenFunc : StrictMonoOn pathEigenFunc (Set.Ioo 0 Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hcos_lt : Real.cos θ₂ < Real.cos θ₁ := by
    have hdiff := cos_sub_sub_cos_add ((θ₁ + θ₂) / 2) ((θ₂ - θ₁) / 2)
    rw [show (θ₁ + θ₂) / 2 - (θ₂ - θ₁) / 2 = θ₁ by ring,
      show (θ₁ + θ₂) / 2 + (θ₂ - θ₁) / 2 = θ₂ by ring] at hdiff
    have hsu := Real.sin_pos_of_pos_of_lt_pi (x := (θ₁ + θ₂) / 2)
      (by linarith [hθ₁.1, hθ₂.1]) (by linarith [hθ₁.2, hθ₂.2])
    have hsv := Real.sin_pos_of_pos_of_lt_pi (x := (θ₂ - θ₁) / 2)
      (by linarith) (by linarith [hθ₁.1, hθ₂.2, Real.pi_pos])
    have hprod : 0 < 2 * Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₂ - θ₁) / 2) := by positivity
    linarith
  rw [pathEigenFunc, pathEigenFunc, neg_div, neg_div, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_lt (one_sub_cos_pos hθ₁) (by linarith)

private lemma tan_mul_tan_eq_neg_one_div_iff {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Real.tan (θ / 2) * Real.tan ((n : ℝ) * θ / 2) = -1 / (n : ℝ) ↔ ruziehSecular n θ = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos_half_ne : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'
  have hsin_half_ne : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])).ne'
  refine ⟨fun htan ↦ ?_, fun hsec ↦ ?_⟩
  · have hcos_n_ne : Real.cos ((n : ℝ) * θ / 2) ≠ 0 := fun hc0 ↦ by
      rw [Real.tan_eq_sin_div_cos ((n : ℝ) * θ / 2), hc0, div_zero, mul_zero] at htan
      exact (div_ne_zero (by norm_num) hn_ne) htan.symm
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hcos_half_ne hcos_n_ne) hn_ne] at htan
    dsimp only [ruziehSecular]; linear_combination htan
  · dsimp only [ruziehSecular] at hsec
    have hcos_n_ne : Real.cos ((n : ℝ) * θ / 2) ≠ 0 := fun hc0 ↦ by
      have hmul : (n : ℝ) * Real.sin (θ / 2) * Real.sin ((n : ℝ) * θ / 2) = 0 := by
        rw [hc0] at hsec; linarith
      have hsin0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hn_ne hsin_half_ne)
      have hsq := Real.sin_sq_add_cos_sq ((n : ℝ) * θ / 2); rw [hsin0, hc0] at hsq; norm_num at hsq
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hcos_half_ne hcos_n_ne) hn_ne]; linear_combination hsec

private lemma cos_add_half_mul_pi (k : ℕ) : Real.cos (((k : ℝ) + 1 / 2) * Real.pi) = 0 := by
  rw [show ((k : ℝ) + 1 / 2) * Real.pi = (k : ℝ) * Real.pi + Real.pi / 2 by ring, Real.cos_add,
    Real.cos_pi_div_two, Real.sin_nat_mul_pi, mul_zero, zero_mul, sub_self]
private lemma sin_add_half_mul_pi (k : ℕ) :
    Real.sin (((k : ℝ) + 1 / 2) * Real.pi) = (-1 : ℝ) ^ k := by
  rw [show ((k : ℝ) + 1 / 2) * Real.pi = (k : ℝ) * Real.pi + Real.pi / 2 by ring, Real.sin_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_nat_mul_pi, mul_zero, mul_one, zero_add]
private lemma val_revPerm_odd (m : ℕ) (i : Fin (2 * m + 1)) :
    ((Fin.revPerm i).val : ℝ) = 2 * (m : ℝ) - (i.val : ℝ) := by
  simp only [Fin.revPerm_apply, Fin.val_rev]; rw [Nat.cast_sub i.isLt]; push_cast; ring

private lemma exists_symm_eigenvector_odd {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hsec : ruziehSecular (2 * m + 1) θ = 0) :
    ∃ v : Fin (2 * m + 1) → ℝ, v ≠ 0 ∧
      (pathGraph (2 * m + 1)).distanceMatrix ℝ *ᵥ v = pathEigenFunc θ • v := by
  set n : ℕ := 2 * m + 1
  have hn : 2 ≤ n := by omega
  have hn_cast : (n : ℝ) = 2 * (m : ℝ) + 1 := by dsimp only [n]; push_cast; ring
  have hsin_half_ne : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])).ne'
  have hden_ne : 1 - Real.cos θ ≠ 0 := (one_sub_cos_pos hθ).ne'
  let x : Fin n → ℝ := fun i ↦ Real.cos (((i.val : ℝ) - (m : ℝ)) * θ)
  have hx_ne : x ≠ 0 := fun h0 ↦ by simpa [x] using congrFun h0 ⟨m, by omega⟩
  have hsum_x : ∑ i : Fin n, x i = Real.sin ((n : ℝ) * θ / 2) / Real.sin (θ / 2) := by
    let F : ℕ → ℝ := fun k ↦ Real.sin (((k : ℝ) - (m : ℝ) - 1 / 2) * θ)
    have hstep : ∀ k : ℕ,
        2 * Real.sin (θ / 2) * Real.cos (((k : ℝ) - (m : ℝ)) * θ) = F (k + 1) - F k := fun k ↦ by
      dsimp only [F]; push_cast
      have htrig := sin_add_sub_sin_sub (((k : ℝ) - (m : ℝ)) * θ) (θ / 2)
      rw [show ((k : ℝ) - (m : ℝ)) * θ + θ / 2 =
          ((k : ℝ) + 1 - (m : ℝ) - 1 / 2) * θ by ring,
        show ((k : ℝ) - (m : ℝ)) * θ - θ / 2 =
          ((k : ℝ) - (m : ℝ) - 1 / 2) * θ by ring] at htrig
      linarith
    have hmul : 2 * Real.sin (θ / 2) * ∑ i : Fin n, x i = 2 * Real.sin ((n : ℝ) * θ / 2) := by
      dsimp only [x]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ Real.cos (((k : ℝ) - (m : ℝ)) * θ)), Finset.mul_sum]
      simp_rw [hstep]; rw [Finset.sum_range_sub F n]; dsimp only [F]
      rw [show ((n : ℝ) - (m : ℝ) - 1 / 2) * θ = (n : ℝ) * θ / 2 by rw [hn_cast]; ring,
        show (((0 : ℕ) : ℝ) - (m : ℝ) - 1 / 2) * θ = -((n : ℝ) * θ / 2) by
          rw [Nat.cast_zero, hn_cast]; ring,
        Real.sin_neg]; ring
    rw [eq_div_iff hsin_half_ne]; linarith
  have hrev : ∀ j : Fin n, x (Fin.revPerm j) = x j := fun j ↦ by
    dsimp only [x]
    rw [val_revPerm_odd m j,
      show (2 * (m : ℝ) - (j.val : ℝ) - (m : ℝ)) * θ = -(((j.val : ℝ) - (m : ℝ)) * θ) by ring,
      Real.cos_neg]
  have hw0 : ((pathGraph n).distanceMatrix ℝ *ᵥ x) ⟨0, by omega⟩ = (m : ℝ) * ∑ j : Fin n, x j := by
    rw [distanceMatrix_pathGraph_mulVec_apply]
    have h0_term : ∀ j : Fin n,
        |(((⟨0, by omega⟩ : Fin n).val : ℝ) - (j.val : ℝ))| * x j = (j.val : ℝ) * x j := fun j ↦ by
      have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
      dsimp only; rw [Nat.cast_zero, abs_of_nonpos (by linarith)]; ring
    simp_rw [h0_term]
    have hsymm : (∑ j : Fin n, (j.val : ℝ) * x j) =
        ∑ j : Fin n, (2 * (m : ℝ) - (j.val : ℝ)) * x j :=
      Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by rw [← hrev j, val_revPerm_odd m j]; ring
    have hsplit : (∑ j : Fin n, (2 * (m : ℝ) - (j.val : ℝ)) * x j) =
        2 * (m : ℝ) * (∑ j : Fin n, x j) - ∑ j : Fin n, (j.val : ℝ) * x j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hx0 : x ⟨0, by omega⟩ = Real.cos ((m : ℝ) * θ) := by
    dsimp only [x]; rw [Nat.cast_zero, zero_sub, neg_mul, Real.cos_neg]
  have hx1 : x ⟨1, hn⟩ = Real.cos (((m : ℝ) - 1) * θ) := by
    dsimp only [x]
    rw [Nat.cast_one, show (1 - (m : ℝ)) * θ = -(((m : ℝ) - 1) * θ) by ring, Real.cos_neg]
  have hx_diff : ∀ k (hk : k + 2 < n),
      x ⟨k + 2, hk⟩ - 2 * x ⟨k + 1, by omega⟩ + x ⟨k, by omega⟩ =
        -2 * (1 - Real.cos θ) * x ⟨k + 1, by omega⟩ := fun k _ ↦ by
    dsimp only [x]; push_cast
    have htrig := cos_add_cos_sub (((k : ℝ) + 1 - (m : ℝ)) * θ) θ
    rw [show ((k : ℝ) + 1 - (m : ℝ)) * θ + θ = ((k : ℝ) + 2 - (m : ℝ)) * θ by ring,
      show ((k : ℝ) + 1 - (m : ℝ)) * θ - θ = ((k : ℝ) - (m : ℝ)) * θ by ring] at htrig
    linarith
  have hx_01 : (1 - Real.cos θ) * (2 * x ⟨0, by omega⟩ - ∑ j : Fin n, x j) +
      (x ⟨1, hn⟩ - x ⟨0, by omega⟩) = 0 := by
    rw [hsum_x, hx0, hx1]
    have hsin_prod : (1 - Real.cos θ) * (Real.sin ((n : ℝ) * θ / 2) / Real.sin (θ / 2)) =
        Real.cos ((m : ℝ) * θ) - Real.cos (((m : ℝ) + 1) * θ) := by
      rw [one_sub_cos_eq_two_mul_sin_sq,
        show 2 * Real.sin (θ / 2) ^ 2 * (Real.sin ((n : ℝ) * θ / 2) / Real.sin (θ / 2)) =
          2 * Real.sin ((n : ℝ) * θ / 2) * Real.sin (θ / 2) by field_simp,
        ← cos_sub_sub_cos_add,
        show (n : ℝ) * θ / 2 - θ / 2 = (m : ℝ) * θ by rw [hn_cast]; ring,
        show (n : ℝ) * θ / 2 + θ / 2 = ((m : ℝ) + 1) * θ by rw [hn_cast]; ring]
    have hcos_sum := cos_add_cos_sub ((m : ℝ) * θ) θ
    rw [show (m : ℝ) * θ + θ = ((m : ℝ) + 1) * θ by ring,
      show (m : ℝ) * θ - θ = ((m : ℝ) - 1) * θ by ring] at hcos_sum
    linarith
  have hconst := distanceMatrix_pathGraph_mulVec_sub_smul_const hn hden_ne
    (rfl : pathEigenFunc θ = -1 / (1 - Real.cos θ)) hx_diff hx_01
  have hz0 : ((pathGraph n).distanceMatrix ℝ *ᵥ x) ⟨0, by omega⟩ -
      pathEigenFunc θ * x ⟨0, by omega⟩ = 0 := by
    have hμ_cancel : (1 - Real.cos θ) * pathEigenFunc θ = -1 := by rw [pathEigenFunc]; field_simp
    have hmul0 : (1 - Real.cos θ) *
        (((pathGraph n).distanceMatrix ℝ *ᵥ x) ⟨0, by omega⟩ -
          pathEigenFunc θ * x ⟨0, by omega⟩) = ruziehSecular n θ := by
      have hexp : (1 - Real.cos θ) *
          (((pathGraph n).distanceMatrix ℝ *ᵥ x) ⟨0, by omega⟩ -
            pathEigenFunc θ * x ⟨0, by omega⟩) =
          (1 - Real.cos θ) * ((pathGraph n).distanceMatrix ℝ *ᵥ x) ⟨0, by omega⟩ +
          x ⟨0, by omega⟩ := by linear_combination -(x ⟨0, by omega⟩) * hμ_cancel
      rw [hexp, hw0, hsum_x, hx0,
        show (1 - Real.cos θ) * ((m : ℝ) * (Real.sin ((n : ℝ) * θ / 2) / Real.sin (θ / 2))) =
          2 * (m : ℝ) * Real.sin ((n : ℝ) * θ / 2) * Real.sin (θ / 2) by
          rw [one_sub_cos_eq_two_mul_sin_sq]; field_simp,
        show (m : ℝ) * θ = (n : ℝ) * θ / 2 - θ / 2 by rw [hn_cast]; ring, Real.cos_sub]
      dsimp only [ruziehSecular]; rw [hn_cast]; ring
    rw [hsec] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_left hden_ne
  refine ⟨x, hx_ne, ?_⟩
  ext i; rw [Pi.smul_apply, smul_eq_mul]; linarith [hconst i, hz0]

private lemma exists_antisymm_eigenvector_odd {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    ∃ v : Fin (2 * m + 1) → ℝ, v ≠ 0 ∧
      (pathGraph (2 * m + 1)).distanceMatrix ℝ *ᵥ v =
        pathEigenFunc ((2 * (j.val : ℝ) + 1) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) • v := by
  set n : ℕ := 2 * m + 1
  have hn : 2 ≤ n := by omega
  have hn_cast : (n : ℝ) = 2 * (m : ℝ) + 1 := by dsimp only [n]; push_cast; ring
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set α : ℝ := (2 * (j.val : ℝ) + 1) * Real.pi / (n : ℝ)
  have hα_mem : α ∈ Set.Ioo 0 Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnum_lt : 2 * (j.val : ℝ) + 1 < (n : ℝ) := by
      exact_mod_cast (by omega : 2 * j.val + 1 < n)
    refine ⟨div_pos (by positivity) (by positivity), ?_⟩
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hden_ne : 1 - Real.cos α ≠ 0 := (one_sub_cos_pos hα_mem).ne'
  have hcos_nα : Real.cos ((n : ℝ) * α / 2) = 0 := by
    rw [show (n : ℝ) * α / 2 = ((j.val : ℝ) + 1 / 2) * Real.pi by dsimp only [α]; field_simp,
      cos_add_half_mul_pi]
  let y : Fin n → ℝ := fun i ↦ Real.sin (((i.val : ℝ) - (m : ℝ)) * α)
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have hm1 := congrFun h0 ⟨m + 1, by omega⟩
    simp only [y, Nat.cast_add, Nat.cast_one, Pi.zero_apply] at hm1
    rw [show ((m : ℝ) + 1 - (m : ℝ)) * α = α by ring] at hm1
    exact (Real.sin_pos_of_pos_of_lt_pi hα_mem.1 hα_mem.2).ne' hm1
  have hrev : ∀ i : Fin n, y (Fin.revPerm i) = -y i := fun i ↦ by
    dsimp only [y]
    rw [val_revPerm_odd m i,
      show (2 * (m : ℝ) - (i.val : ℝ) - (m : ℝ)) * α = -(((i.val : ℝ) - (m : ℝ)) * α) by ring,
      Real.sin_neg]
  have hsum_y : ∑ i : Fin n, y i = 0 := by
    have hsymm : (∑ i : Fin n, y i) = ∑ i : Fin n, -y i :=
      Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by rw [hrev i, neg_neg]
    rw [Finset.sum_neg_distrib] at hsymm; linarith
  have hym : y ⟨m, by omega⟩ = 0 := by simp [y]
  have hwm : ((pathGraph n).distanceMatrix ℝ *ᵥ y) ⟨m, by omega⟩ = 0 := by
    rw [distanceMatrix_pathGraph_mulVec_apply]
    have hsymm :
        (∑ i : Fin n, |(((⟨m, by omega⟩ : Fin n).val : ℝ) - (i.val : ℝ))| * y i) =
        ∑ i : Fin n, -(|(((⟨m, by omega⟩ : Fin n).val : ℝ) - (i.val : ℝ))| * y i) :=
      Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by
        dsimp only
        rw [hrev i, val_revPerm_odd m i,
          show (m : ℝ) - (2 * (m : ℝ) - (i.val : ℝ)) = -((m : ℝ) - (i.val : ℝ)) by ring, abs_neg]
        ring
    rw [Finset.sum_neg_distrib] at hsymm; linarith
  have hy_diff : ∀ k (hk : k + 2 < n),
      y ⟨k + 2, hk⟩ - 2 * y ⟨k + 1, by omega⟩ + y ⟨k, by omega⟩ =
        -2 * (1 - Real.cos α) * y ⟨k + 1, by omega⟩ := fun k _ ↦ by
    dsimp only [y]; push_cast
    have htrig := sin_add_sin_sub (((k : ℝ) + 1 - (m : ℝ)) * α) α
    rw [show ((k : ℝ) + 1 - (m : ℝ)) * α + α = ((k : ℝ) + 2 - (m : ℝ)) * α by ring,
      show ((k : ℝ) + 1 - (m : ℝ)) * α - α = ((k : ℝ) - (m : ℝ)) * α by ring] at htrig
    linarith
  have hy_01 : (1 - Real.cos α) * (2 * y ⟨0, by omega⟩ - ∑ k : Fin n, y k) +
      (y ⟨1, hn⟩ - y ⟨0, by omega⟩) = 0 := by
    rw [hsum_y, sub_zero]
    have hy0 : y ⟨0, by omega⟩ = -Real.sin ((m : ℝ) * α) := by
      dsimp only [y]; rw [Nat.cast_zero, zero_sub, neg_mul, Real.sin_neg]
    have hy1 : y ⟨1, hn⟩ = -Real.sin (((m : ℝ) - 1) * α) := by
      dsimp only [y]
      rw [Nat.cast_one, show (1 - (m : ℝ)) * α = -(((m : ℝ) - 1) * α) by ring, Real.sin_neg]
    rw [hy0, hy1]
    have htrig1 := sin_add_sin_sub ((m : ℝ) * α) α
    rw [show (m : ℝ) * α + α = ((m : ℝ) + 1) * α by ring,
      show (m : ℝ) * α - α = ((m : ℝ) - 1) * α by ring] at htrig1
    have htrig2 := sin_add_sub_sin_sub ((n : ℝ) * α / 2) (α / 2)
    rw [show (n : ℝ) * α / 2 + α / 2 = ((m : ℝ) + 1) * α by rw [hn_cast]; ring,
      show (n : ℝ) * α / 2 - α / 2 = (m : ℝ) * α by rw [hn_cast]; ring,
      hcos_nα, mul_zero, zero_mul] at htrig2
    linarith
  have hconst := distanceMatrix_pathGraph_mulVec_sub_smul_const hn hden_ne
    (rfl : pathEigenFunc α = -1 / (1 - Real.cos α)) hy_diff hy_01
  refine ⟨y, hy_ne, ?_⟩
  ext i; rw [Pi.smul_apply, smul_eq_mul]
  have hcm := hconst ⟨m, by omega⟩; rw [hwm, hym, mul_zero, sub_self] at hcm
  linarith [hconst i, hcm]

private lemma exists_secular_root_in_interval {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    ∃ β : ℝ, (2 * (j.val : ℝ) + 1) * Real.pi / ((2 * m + 1 : ℕ) : ℝ) < β ∧
      β < (2 * (j.val : ℝ) + 2) * Real.pi / ((2 * m + 1 : ℕ) : ℝ) ∧
      ruziehSecular (2 * m + 1) β = 0 := by
  set n : ℕ := 2 * m + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  set a : ℝ := (2 * (j.val : ℝ) + 1) * Real.pi / (n : ℝ)
  set b : ℝ := (2 * (j.val : ℝ) + 2) * Real.pi / (n : ℝ)
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hn_pos
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hb_lt_pi : b < Real.pi := by
    dsimp only [b]; rw [div_lt_iff₀ hn_pos]
    have hj2 : 2 * (j.val : ℝ) + 2 < (n : ℝ) := by exact_mod_cast (by omega : 2 * j.val + 2 < n)
    nlinarith
  let f : ℝ → ℝ := fun θ ↦ (-1 : ℝ) ^ j.val * ruziehSecular n θ
  have hf_cont : Continuous f := by unfold f ruziehSecular; fun_prop
  have hpow_sq : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hfa : 0 < f a := by
    dsimp only [f, ruziehSecular]
    rw [show (n : ℝ) * a / 2 = ((j.val : ℝ) + 1 / 2) * Real.pi by dsimp only [a]; field_simp,
      cos_add_half_mul_pi, sin_add_half_mul_pi, zero_mul, zero_add,
      show (-1 : ℝ) ^ j.val * ((n : ℝ) * (-1 : ℝ) ^ j.val * Real.sin (a / 2)) =
        (n : ℝ) * Real.sin (a / 2) by linear_combination (n : ℝ) * Real.sin (a / 2) * hpow_sq]
    have hsa := Real.sin_pos_of_pos_of_lt_pi (x := a / 2) (by linarith) (by linarith)
    positivity
  have hfb : f b < 0 := by
    dsimp only [f, ruziehSecular]
    rw [show (n : ℝ) * b / 2 = ((j.val + 1 : ℕ) : ℝ) * Real.pi by
        dsimp only [b]; push_cast; field_simp,
      Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, zero_mul, add_zero, pow_succ,
      show (-1 : ℝ) ^ j.val * ((-1 : ℝ) ^ j.val * -1 * Real.cos (b / 2)) =
        -Real.cos (b / 2) by linear_combination -Real.cos (b / 2) * hpow_sq]
    linarith [Real.cos_pos_of_mem_Ioo (x := b / 2) ⟨by linarith, by linarith⟩]
  obtain ⟨β, hβ_mem, hβ_eq⟩ :=
    intermediate_value_Icc' hab.le hf_cont.continuousOn ⟨hfb.le, hfa.le⟩
  exact ⟨β, lt_of_le_of_ne hβ_mem.1 (fun h ↦ by rw [← h] at hβ_eq; linarith),
    lt_of_le_of_ne hβ_mem.2 (fun h ↦ by rw [h] at hβ_eq; linarith),
    (mul_eq_zero.mp hβ_eq).resolve_left (pow_ne_zero _ (by norm_num))⟩

private lemma odd_second_eigenvalue_core {m : ℕ} (hm : 1 ≤ m) :
    ∃ θstar : ℝ,
      IsGreatest {θ ∈ Set.Ioo 0 Real.pi |
        Real.tan (θ / 2) * Real.tan (((2 * m + 1 : ℕ) : ℝ) * θ / 2) =
          -1 / ((2 * m + 1 : ℕ) : ℝ)} θstar ∧
      θstar < (2 * (m : ℝ)) * Real.pi / ((2 * m + 1 : ℕ) : ℝ) ∧
      distEigenvalues (pathGraph (2 * m + 1)) ⟨1, by rw [Fintype.card_fin]; omega⟩ =
        -1 / (1 - Real.cos θstar) := by
  set n : ℕ := 2 * m + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  choose β hβ_gt hβ_lt hβ_sec using exists_secular_root_in_interval hm
  let γ : Fin (2 * m) → ℝ := fun q ↦
    if q.val % 2 = 0 then ((q.val : ℝ) + 1) * Real.pi / (n : ℝ) else β ⟨q.val / 2, by omega⟩
  have hγ_bounds : ∀ q : Fin (2 * m),
      (q.val : ℝ) * Real.pi / (n : ℝ) < γ q ∧ γ q ≤ ((q.val : ℝ) + 1) * Real.pi / (n : ℝ) :=
    fun q ↦ by
      dsimp only [γ]
      by_cases hpar : q.val % 2 = 0
      · simp only [hpar, ↓reduceIte, le_refl, and_true]
        exact div_lt_div_of_pos_right (by linarith) hn_pos
      · simp only [hpar, ↓reduceIte]
        have hq_cast : 2 * ((q.val / 2 : ℕ) : ℝ) + 1 = (q.val : ℝ) := by
          exact_mod_cast (by omega : 2 * (q.val / 2) + 1 = q.val)
        have hgt := hβ_gt ⟨q.val / 2, by omega⟩
        have hlt := hβ_lt ⟨q.val / 2, by omega⟩
        dsimp only at hgt hlt
        refine ⟨by rwa [hq_cast] at hgt, ?_⟩
        rw [show 2 * ((q.val / 2 : ℕ) : ℝ) + 2 = (q.val : ℝ) + 1 by linarith] at hlt
        exact hlt.le
  have hγ_mem : ∀ q : Fin (2 * m), γ q ∈ Set.Ioo 0 Real.pi := fun q ↦ by
    have hb := hγ_bounds q
    have hq_nonneg : 0 ≤ (q.val : ℝ) * Real.pi / (n : ℝ) := by positivity
    have hq1_cast : (q.val : ℝ) + 1 < (n : ℝ) := by exact_mod_cast (by omega : q.val + 1 < n)
    have htop_lt : ((q.val : ℝ) + 1) * Real.pi / (n : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hn_pos]; nlinarith
    exact ⟨lt_of_le_of_lt hq_nonneg hb.1, lt_of_le_of_lt hb.2 htop_lt⟩
  have hγ_strict : StrictMono γ := fun q₁ q₂ hlt ↦ by
    have hle_cast : (q₁.val : ℝ) + 1 ≤ (q₂.val : ℝ) := by
      exact_mod_cast (hlt : q₁.val + 1 ≤ q₂.val)
    have hmid : ((q₁.val : ℝ) + 1) * Real.pi / (n : ℝ) ≤ (q₂.val : ℝ) * Real.pi / (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_cast hpi.le) hn_pos.le
    exact lt_of_le_of_lt (((hγ_bounds q₁).2).trans hmid) (hγ_bounds q₂).1
  have hγ_eig : ∀ q : Fin (2 * m),
      ∃ v : Fin n → ℝ, v ≠ 0 ∧
        (pathGraph n).distanceMatrix ℝ *ᵥ v = pathEigenFunc (γ q) • v := fun q ↦ by
    dsimp only [γ]
    by_cases hpar : q.val % 2 = 0
    · simp only [hpar, ↓reduceIte]
      let j : Fin m := ⟨q.val / 2, by omega⟩
      have hq_cast : 2 * (j.val : ℝ) + 1 = (q.val : ℝ) + 1 := by
        exact_mod_cast (by dsimp only [j]; omega : 2 * j.val + 1 = q.val + 1)
      rw [← hq_cast]; exact exists_antisymm_eigenvector_odd hm j
    · simp only [hpar, ↓reduceIte]
      let j : Fin m := ⟨q.val / 2, by omega⟩
      have hj_mem : β j ∈ Set.Ioo 0 Real.pi := by
        have h := hγ_mem q; dsimp only [γ] at h; simpa [hpar, j] using h
      exact exists_symm_eigenvector_odd hm hj_mem (hβ_sec j)
  let q_last : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have h0_card : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨v_last, hv_last, heig_last⟩ := hγ_eig q_last
  have hlam0_pos : 0 < distEigenvalues (pathGraph n) ⟨0, h0_card⟩ :=
    distEigenvalues_zero_pos_of_mulVec_eq_smul_neg (pathGraph n) hv_last heig_last
      (pathEigenFunc_neg (hγ_mem q_last)) h0_card
  let tailEig : Fin (2 * m) → ℝ := fun k ↦
    distEigenvalues (pathGraph n) ⟨k.val + 1, by rw [Fintype.card_fin]; omega⟩
  let S_neg : Finset ℝ := Finset.univ.image tailEig
  have hmem_S_neg : ∀ {μ : ℝ} {v : Fin n → ℝ}, v ≠ 0 →
      (pathGraph n).distanceMatrix ℝ *ᵥ v = μ • v → μ < 0 → μ ∈ S_neg :=
    fun {μ v} hv heig hμ ↦ by
      obtain ⟨i, rfl⟩ := exists_eq_distEigenvalues_of_mulVec_eq_smul (pathGraph n) hv heig
      have hi_ne : i.val ≠ 0 := fun h0 ↦ by rw [(Fin.ext h0 : i = ⟨0, h0_card⟩)] at hμ; linarith
      have hi_lt : i.val < n := i.isLt.trans_eq (Fintype.card_fin n)
      refine Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [tailEig]
      exact congrArg (distEigenvalues (pathGraph n)) (Fin.ext (by dsimp only; omega))
  let fγ : Fin (2 * m) → ℝ := fun q ↦ pathEigenFunc (γ q)
  have hfγ_strict : StrictMono fγ := fun q₁ q₂ hlt ↦
    strictMonoOn_pathEigenFunc (hγ_mem q₁) (hγ_mem q₂) (hγ_strict hlt)
  let T : Finset ℝ := Finset.univ.image fγ
  have hT_sub : T ⊆ S_neg := by
    rintro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, heig⟩ := hγ_eig q
    exact hmem_S_neg hv heig (pathEigenFunc_neg (hγ_mem q))
  have hT_eq : T = S_neg := Finset.eq_of_subset_of_card_le hT_sub <| by
    have hS : S_neg.card ≤ 2 * m :=
      Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    have hT : T.card = 2 * m := by
      rw [Finset.card_image_of_injective _ hfγ_strict.injective, Finset.card_univ, Fintype.card_fin]
    omega
  let j_last : Fin m := ⟨m - 1, by omega⟩
  have hγ_last : γ q_last = β j_last := by
    dsimp only [γ, q_last, j_last]
    simp only [show ¬ ((2 * m - 1) % 2 = 0) by omega, ↓reduceIte,
      show (2 * m - 1) / 2 = m - 1 by omega]
  have hlam1_eq : distEigenvalues (pathGraph n) ⟨1, by rw [Fintype.card_fin]; omega⟩ =
      pathEigenFunc (β j_last) := by
    refine le_antisymm ?_ ?_
    · have hmem1 : tailEig ⟨0, by omega⟩ ∈ T :=
        hT_eq.symm ▸ Finset.mem_image_of_mem tailEig (Finset.mem_univ _)
      obtain ⟨q, -, hq_eq⟩ := Finset.mem_image.mp hmem1
      calc distEigenvalues (pathGraph n) ⟨1, by rw [Fintype.card_fin]; omega⟩
          = fγ q := hq_eq.symm
        _ ≤ fγ q_last := hfγ_strict.monotone (Fin.mk_le_mk.mpr (by omega))
        _ = pathEigenFunc (β j_last) := by dsimp only [fγ]; rw [hγ_last]
    · rw [← hγ_last]
      exact le_distEigenvalues_one_of_mulVec_eq_smul_of_lt (pathGraph n)
        (by rw [Fintype.card_fin]; omega) hv_last heig_last
        ((pathEigenFunc_neg (hγ_mem q_last)).trans hlam0_pos)
  set A : Set ℝ :=
    {θ ∈ Set.Ioo 0 Real.pi | Real.tan (θ / 2) * Real.tan ((n : ℝ) * θ / 2) = -1 / (n : ℝ)}
  have hβ_mem_Ioo : β j_last ∈ Set.Ioo 0 Real.pi := hγ_last ▸ hγ_mem q_last
  have hβ_greatest : IsGreatest A (β j_last) := by
    refine ⟨⟨hβ_mem_Ioo,
      (tan_mul_tan_eq_neg_one_div_iff (by omega) hβ_mem_Ioo).mpr (hβ_sec j_last)⟩, fun θ hθA ↦ ?_⟩
    obtain ⟨v, hv, heig⟩ := exists_symm_eigenvector_odd hm hθA.1
      ((tan_mul_tan_eq_neg_one_div_iff (by omega) hθA.1).mp hθA.2)
    obtain ⟨q, -, hq_eq⟩ := Finset.mem_image.mp
      (hT_eq.symm ▸ hmem_S_neg hv heig (pathEigenFunc_neg hθA.1))
    rw [(strictMonoOn_pathEigenFunc.injOn (hγ_mem q) hθA.1 hq_eq).symm, ← hγ_last]
    exact hγ_strict.monotone (Fin.mk_le_mk.mpr (by omega))
  have hβ_upper : β j_last < (2 * (m : ℝ)) * Real.pi / (n : ℝ) := by
    have hlt := hβ_lt j_last; dsimp only [j_last] at hlt ⊢
    rwa [show 2 * ((m - 1 : ℕ) : ℝ) + 2 = 2 * (m : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one]; ring]
      at hlt
  exact ⟨β j_last, hβ_greatest, hβ_upper, hlam1_eq⟩

/-- For any odd `n ≥ 2`, `pathOddSecondEigenAngle n` is the greatest element of
`{θ ∈ (0, π) | tan (θ / 2) * tan (n * θ / 2) = -1 / n}`. -/
theorem isGreatest_pathOddSecondEigenAngle {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    IsGreatest
      {θ ∈ Set.Ioo 0 Real.pi | Real.tan (θ / 2) * Real.tan ((n : ℝ) * θ / 2) = -1 / (n : ℝ)}
      (pathOddSecondEigenAngle n) := by
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨θstar, hGreat, -, -⟩ := odd_second_eigenvalue_core (m := m) (by omega)
  rwa [pathOddSecondEigenAngle_def, hGreat.csSup_eq]

/-- **Ruzieh–Powers odd-path second distance eigenvalue theorem**: for any odd `n ≥ 2`, the second
distance eigenvalue of `pathGraph n` equals `-1 / (1 - cos (pathOddSecondEigenAngle n))`. -/
theorem distEigenvalues_one_pathGraph_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    distEigenvalues (pathGraph n) ⟨1, by rw [Fintype.card_fin]; exact hn⟩ =
      -1 / (1 - Real.cos (pathOddSecondEigenAngle n)) := by
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨θstar, hGreat, -, hlam⟩ := odd_second_eigenvalue_core (m := m) (by omega)
  rw [pathOddSecondEigenAngle_def, hGreat.csSup_eq]; exact hlam

/-- For any odd `n ≥ 2`, the second distance eigenvalue of `pathGraph n` is strictly smaller than
`-1 / (1 + cos (π / n))`. -/
theorem distEigenvalues_one_pathGraph_lt_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    distEigenvalues (pathGraph n) ⟨1, by rw [Fintype.card_fin]; exact hn⟩ <
      -1 / (1 + Real.cos (Real.pi / (n : ℝ))) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  set n : ℕ := 2 * m + 1
  obtain ⟨θstar, hGreat, hlt, hlam⟩ := odd_second_eigenvalue_core hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have htarget_eq : (2 * (m : ℝ)) * Real.pi / (n : ℝ) = Real.pi - Real.pi / (n : ℝ) := by
    have hn_cast : (n : ℝ) = 2 * (m : ℝ) + 1 := by dsimp only [n]; push_cast; ring
    field_simp; linarith
  have htarget_mem : Real.pi - Real.pi / (n : ℝ) ∈ Set.Ioo 0 Real.pi := by
    rw [← htarget_eq]; refine ⟨by positivity, (div_lt_iff₀ hn_pos).mpr ?_⟩
    have hm_lt : 2 * (m : ℝ) < (n : ℝ) := by dsimp only [n]; push_cast; linarith
    nlinarith
  have hmono := strictMonoOn_pathEigenFunc hGreat.1.1 htarget_mem (hlt.trans_eq htarget_eq)
  rw [pathEigenFunc, pathEigenFunc, Real.cos_pi_sub, sub_neg_eq_add] at hmono
  exact hlam.trans_lt hmono

end RuziehPowersOdd

end Papers.arxiv_2201_01351
