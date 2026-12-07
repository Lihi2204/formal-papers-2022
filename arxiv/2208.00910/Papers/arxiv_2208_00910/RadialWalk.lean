module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Analysis.Normed.Lp.TreeHaagerup
public import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree
import PaperLib.Probability.TreeHeatKernel.SemiHomogeneousBoundary
/-!
# Isotropic Laplacian, Spherical Functions, and Bipartite Reduction on Semi-Homogeneous Trees
Sections 2–3, 5.3, and Section 8 recurrences and bipartite block-swap reduction of Casadio
Tarabusi and Picardello (`arXiv:2208.00910v2`) under standard Lean axioms:
- **Operators & recurrences**: `laplacianAvg`, `sphereAvg`, `degreeRatioBound`, `sphereAvgCLM`,
  `laplacianCLM`, `nonhomEigenvalueMap`, `laplacianAvg_laplacianAvg`, `laplacianAvg_sphereAvg`,
  `sphereAvg_laplacianAvg`, `sphereAvg_two_eq_laplacianAvg_sq`, `sphereAvg_two_sphereAvg_even`.
- **Spherical functions & reversibility**: `IsRadialAround`, `radialCoeff`, `sphericalFunc`,
  `continuous_sphericalFunc`, `isEigenfunction_sphericalFunc`, `pCrit`, `reversibilityWeight`,
  `tsum_laplacianCLM_mul_reversibilityWeight`, `mem_spectrum_laplacianCLM_neg_iff`.
- **Bipartite reduction**: `evenParitySet`, `laplacianMinusToPlusCLM`, `laplacianPlusToMinusCLM`,
  `laplacianSqPlusCLM`, `laplacianSqMinusCLM`, `halvedLaplacianPlusCLM`,
  `halvedLaplacianMinusCLM`, `mem_spectrum_laplacianCLM_iff_sq`,
  `spectrum_nonzero_laplacianSqPlusCLM_eq_minus`.
Source correspondence: `ArxiV-Semihomogeneous_spectra_2022-12-18.tex` (`arXiv:2208.00910v2`). -/
public section
namespace Papers.arxiv_2208_00910
open SimpleGraph
open scoped ENNReal NNReal
private lemma natSucc_cast_ne_zero (n : ℕ) : ((n + 1 : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)
private lemma adj_even_dist_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) {x y : V}
    (hadj : G.Adj x y) : Even (G.dist o y) ↔ ¬ Even (G.dist o x) := by
  rcases hG.dist_eq_add_one_or_add_one_eq_of_adj o hadj with h | h <;>
    { simp only [h, Nat.even_iff]; omega }
private lemma degAt_neighbor {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V}
    {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) {v u : V} (hadj : G.Adj v u) :
    h.degAt u = h.oppDegAt v ∧ h.oppDegAt u = h.degAt v := by
  have hpar := adj_even_dist_iff h.isTree o hadj
  rw [h.degAt_def, h.oppDegAt_def, h.degAt_def, h.oppDegAt_def]
  by_cases hv : Even (G.dist o v) <;> simp [hv, hpar]
private lemma degAt_identities_complex {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V}
    {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) :
    ((h.degAt v + 1 : ℕ) : ℂ) * ((h.oppDegAt v + 1 : ℕ) : ℂ) =
      ((qPlus + 1 : ℕ) : ℂ) * ((qMinus + 1 : ℕ) : ℂ) ∧
    (h.degAt v : ℂ) + (h.oppDegAt v : ℂ) = ((qPlus + qMinus : ℕ) : ℂ) ∧
    (h.degAt v : ℂ) * (h.oppDegAt v : ℂ) = ((qPlus * qMinus : ℕ) : ℂ) := by
  rw [h.degAt_def, h.oppDegAt_def]; split_ifs <;> push_cast <;> refine ⟨by ring, by ring, by ring⟩
private lemma degAt_pos_of_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V}
    {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus)
    (hqMinus : 1 ≤ qMinus) (v : V) : 0 < h.degAt v ∧ 0 < h.oppDegAt v := by
  rw [h.degAt_def, h.oppDegAt_def]; split_ifs <;> refine ⟨by omega, by omega⟩
private lemma card_levelFinset_pos {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V}
    {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus)
    (hqMinus : 1 ≤ qMinus) (v : V) (m : ℕ) : 0 < (h.isTree.levelFinset v m).card := by
  obtain ⟨ω⟩ := nonempty_treeBoundary_of_isSemiHomogeneousTree h hqPlus hqMinus
  exact Finset.card_pos.mpr ⟨rayFrom G v ω m,
    h.isTree.mem_levelFinset_iff.mpr (dist_rayFrom h.isTree v ω m)⟩
/-! ### 1. Isotropic Laplacian and Sphere-Averaging Operators -/
section AveragingOperators
variable {V : Type*}
/-- Isotropic nearest-neighbor Laplace averaging operator `μ_1` on a locally finite graph. -/
noncomputable def laplacianAvg (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℂ) (v : V) : ℂ :=
  (G.degree v : ℂ)⁻¹ * ∑ w ∈ G.neighborFinset v, f w
theorem laplacianAvg_def (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℂ) (v : V) :
    laplacianAvg G f v = (G.degree v : ℂ)⁻¹ * ∑ w ∈ G.neighborFinset v, f w := by rfl
/-- Radius-`n` sphere-averaging operator `μ_n` on a locally finite tree `G`. -/
noncomputable def sphereAvg {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (n : ℕ)
    (f : V → ℂ) (v : V) : ℂ := ((hG.levelFinset v n).card : ℂ)⁻¹ * ∑ w ∈ hG.levelFinset v n, f w
theorem sphereAvg_def {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (n : ℕ) (f : V → ℂ)
    (v : V) : sphereAvg hG n f v =
      ((hG.levelFinset v n).card : ℂ)⁻¹ * ∑ w ∈ hG.levelFinset v n, f w := by rfl
@[simp] theorem sphereAvg_zero {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (f : V → ℂ)
    (v : V) : sphereAvg hG 0 f v = f v := by simp [sphereAvg_def]
private lemma levelFinset_one_eq_neighborFinset {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (v : V) : hG.levelFinset v 1 = G.neighborFinset v := by
  ext w; rw [hG.mem_levelFinset_iff, mem_neighborFinset, dist_eq_one_iff_adj]
@[simp] theorem sphereAvg_one {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (f : V → ℂ)
    (v : V) : sphereAvg hG 1 f v = laplacianAvg G f v := by rw [sphereAvg_def, laplacianAvg_def,
  levelFinset_one_eq_neighborFinset, G.card_neighborFinset_eq_degree]
/-- Column-sum degree ratio bound `max ((qPlus + 1)/(qMinus + 1)) ((qMinus + 1)/(qPlus + 1))`. -/
noncomputable def degreeRatioBound (qPlus qMinus : ℕ) : ℝ :=
  max (((qPlus + 1 : ℕ) : ℝ) / ((qMinus + 1 : ℕ) : ℝ))
    (((qMinus + 1 : ℕ) : ℝ) / ((qPlus + 1 : ℕ) : ℝ))
theorem degreeRatioBound_def (qPlus qMinus : ℕ) : degreeRatioBound qPlus qMinus =
    max (((qPlus + 1 : ℕ) : ℝ) / ((qMinus + 1 : ℕ) : ℝ))
      (((qMinus + 1 : ℕ) : ℝ) / ((qPlus + 1 : ℕ) : ℝ)) := by rfl
/-- `1 ≤ degreeRatioBound qPlus qMinus` for all `qPlus, qMinus : ℕ`. -/
theorem one_le_degreeRatioBound (qPlus qMinus : ℕ) : 1 ≤ degreeRatioBound qPlus qMinus := by
  rw [degreeRatioBound_def, le_max_iff]; rcases le_total qPlus qMinus with hle | hle
  · exact Or.inr ((one_le_div (by positivity)).mpr (by exact_mod_cast Nat.add_le_add_right hle 1))
  · exact Or.inl ((one_le_div (by positivity)).mpr (by exact_mod_cast Nat.add_le_add_right hle 1))
@[simp] theorem degreeRatioBound_self (q : ℕ) :
    degreeRatioBound q q = 1 := by rw [degreeRatioBound_def, div_self (by positivity), max_self]
private lemma summable_norm_ite_le (s : Finset V) {P : V → Prop} [DecidablePred P]
    (hP : ∀ z, P z ↔ z ∈ s) (c : V → ℂ) {B : ℝ} (hsum : ∑ z ∈ s, ‖c z‖ ≤ B) :
    Summable (fun z ↦ ‖if P z then c z else 0‖) ∧ (∑' z, ‖if P z then c z else 0‖) ≤ B := by
  have h0 : ∀ z ∉ s, ‖if P z then c z else 0‖ = 0 := fun z hz ↦ by simp [mt (hP z).mp hz]
  refine ⟨summable_of_ne_finset_zero h0, (tsum_eq_sum h0).trans_le ?_⟩
  rwa [Finset.sum_congr rfl fun z hz ↦ by rw [ite_eq_left ((hP z).mpr hz)]]
variable {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
/-- On a semi-homogeneous tree, `laplacianAvg` divides the neighbor sum by `h.degAt v + 1`. -/
theorem laplacianAvg_eq_degAt (h : G.IsSemiHomogeneousTree o qPlus qMinus) (f : V → ℂ) (v : V) :
    laplacianAvg G f v = (((h.degAt v + 1 : ℕ) : ℂ))⁻¹ * ∑ w ∈ G.neighborFinset v, f w := by
  rw [laplacianAvg_def, h.degree_eq_degAt_add_one]
private lemma sphereAvg_kernel_row (h : G.IsSemiHomogeneousTree o qPlus qMinus) (n : ℕ) (x : V) :
    Summable (fun y ↦ ‖if G.dist x y = n then (((h.isTree.levelFinset x n).card : ℂ))⁻¹ else 0‖) ∧
      (∑' y, ‖if G.dist x y = n then (((h.isTree.levelFinset x n).card : ℂ))⁻¹ else 0‖) ≤ 1 := by
  let s := h.isTree.levelFinset x n
  refine summable_norm_ite_le s (fun y ↦ h.isTree.mem_levelFinset_iff.symm) _ ?_
  rcases eq_or_ne s.card 0 with hc0 | hc; · rw [Finset.card_eq_zero.mp hc0]; simp
  rw [Finset.sum_const, nsmul_eq_mul, norm_inv, Complex.norm_natCast]
  exact (mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hc)).le
private lemma sphereAvg_kernel_col_even (h : G.IsSemiHomogeneousTree o qPlus qMinus) {n : ℕ}
    (heven : Even n) (y : V) :
    Summable (fun x ↦ ‖if G.dist x y = n then (((h.isTree.levelFinset x n).card : ℂ))⁻¹ else 0‖) ∧
      (∑' x, ‖if G.dist x y = n then (((h.isTree.levelFinset x n).card : ℂ))⁻¹ else 0‖) ≤ 1 := by
  let s := h.isTree.levelFinset y n
  refine summable_norm_ite_le s (fun x ↦ by rw [G.dist_comm, h.isTree.mem_levelFinset_iff]) _ ?_
  rcases eq_or_ne s.card 0 with hc0 | hc; · rw [Finset.card_eq_zero.mp hc0]; simp
  have hcard : ∀ x ∈ s, (h.isTree.levelFinset x n).card = s.card := fun x hx ↦ by
    have hd : G.dist x y = n := by rw [G.dist_comm]; exact h.isTree.mem_levelFinset_iff.mp hx
    have hconf := h.isTree.dist_add_two_mul_dist_confluent o x y
    obtain ⟨k, rfl⟩ := heven; rcases k with _ | k; · simp [s]
    have hev : Even (G.dist o x) ↔ Even (G.dist o y) := by simp only [Nat.even_iff] at *; omega
    dsimp [s]; rw [show k + 1 + (k + 1) = 2 * (k + 1) by ring,
      h.card_levelFinset_center_two_mul_succ x k, h.card_levelFinset_center_two_mul_succ y k,
      show h.degAt x = h.degAt y by rw [h.degAt_def, h.degAt_def]; simp [hev],
      show h.oppDegAt x = h.oppDegAt y by rw [h.oppDegAt_def, h.oppDegAt_def]; simp [hev]]
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [hcard x hx, norm_inv, Complex.norm_natCast],
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hc)]
private lemma sphereAvg_kernel_col (h : G.IsSemiHomogeneousTree o qPlus qMinus) (n : ℕ) (y : V) :
    Summable (fun x ↦ ‖if G.dist x y = n then (((h.isTree.levelFinset x n).card : ℂ))⁻¹ else 0‖) ∧
      (∑' x, ‖if G.dist x y = n then (((h.isTree.levelFinset x n).card : ℂ))⁻¹ else 0‖) ≤
        degreeRatioBound qPlus qMinus := by
  rcases Nat.even_or_odd n with heven | ⟨k, rfl⟩
  · exact ⟨(sphereAvg_kernel_col_even h heven y).1,
      (sphereAvg_kernel_col_even h heven y).2.trans (one_le_degreeRatioBound qPlus qMinus)⟩
  · let s := h.isTree.levelFinset y (2 * k + 1)
    refine summable_norm_ite_le s (fun x ↦ by rw [G.dist_comm, h.isTree.mem_levelFinset_iff]) _ ?_
    rcases eq_or_ne s.card 0 with hc0 | hc
    · rw [Finset.card_eq_zero.mp hc0]; simp [zero_le_one.trans (one_le_degreeRatioBound _ _)]
    · have hsy := h.card_levelFinset_center_two_mul_add_one y k
      have hpow_ne : ((qPlus : ℝ) * (qMinus : ℝ)) ^ k ≠ 0 :=
        mod_cast (Nat.pos_of_ne_zero fun h0 ↦ hc (by dsimp [s]; rw [hsy, h0, mul_zero])).ne'
      have hterm : ∀ x ∈ s, ‖(((h.isTree.levelFinset x (2 * k + 1)).card : ℂ))⁻¹‖ =
          (((h.oppDegAt y + 1) * (qPlus * qMinus) ^ k : ℕ) : ℝ)⁻¹ := fun x hx ↦ by
        have hd : G.dist x y = 2 * k + 1 := by
          rw [G.dist_comm]; exact h.isTree.mem_levelFinset_iff.mp hx
        have hconf := h.isTree.dist_add_two_mul_dist_confluent o x y
        have hpar : Even (G.dist o x) ↔ ¬ Even (G.dist o y) := by
          simp only [Nat.even_iff] at hconf ⊢; omega
        rw [norm_inv, Complex.norm_natCast, h.card_levelFinset_center_two_mul_add_one x k,
          show h.degAt x = h.oppDegAt y by
            rw [h.degAt_def, h.oppDegAt_def]; by_cases hy : Even (G.dist o y) <;> simp [hy, hpar]]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; dsimp [s]; rw [hsy]
      push_cast; rw [mul_inv_rev, ← mul_assoc, mul_assoc (((h.degAt y : ℝ) + 1)),
        mul_inv_cancel₀ hpow_ne, mul_one, ← div_eq_mul_inv, degreeRatioBound_def]
      rcases Nat.even_or_odd (G.dist o y) with hy | hy
      · rw [h.degAt_of_even hy, h.oppDegAt_of_even hy]; exact_mod_cast le_max_left _ _
      · rw [h.degAt_of_odd hy, h.oppDegAt_of_odd hy]; exact_mod_cast le_max_right _ _
/-- Bounded radius-`n` sphere-averaging operator `μ_n` on `lp (fun _ : V ↦ ℂ) p` (`1 ≤ p ≤ ∞`). -/
noncomputable def sphereAvgCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus) (n : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p :=
  lp.boundedKernelCLM
    (fun x y ↦ if G.dist x y = n then (((h.isTree.levelFinset x n).card : ℂ))⁻¹ else 0)
    p zero_le_one (zero_le_one.trans (one_le_degreeRatioBound qPlus qMinus))
    (sphereAvg_kernel_row h n) (sphereAvg_kernel_col h n)
@[simp] theorem sphereAvgCLM_apply (h : G.IsSemiHomogeneousTree o qPlus qMinus) (n : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : lp (fun _ : V ↦ ℂ) p) (v : V) :
    sphereAvgCLM h n p f v = sphereAvg h.isTree n f v := by
  change (∑' y, (if G.dist v y = n then
    (((h.isTree.levelFinset v n).card : ℂ))⁻¹ else 0) * f y) = _
  rw [tsum_eq_sum (s := h.isTree.levelFinset v n) fun y hy ↦ by
    rw [ite_eq_right fun hd ↦ hy (h.isTree.mem_levelFinset_iff.mpr hd), zero_mul],
    sphereAvg_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy ↦ by rw [ite_eq_left (h.isTree.mem_levelFinset_iff.mp hy)]
/-- Bounded nearest-neighbor Laplace operator `μ_1` on `lp (fun _ : V ↦ ℂ) p` (`1 ≤ p ≤ ∞`). -/
noncomputable def laplacianCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p := sphereAvgCLM h 1 p
theorem laplacianCLM_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    laplacianCLM h p = sphereAvgCLM h 1 p := by rfl
@[simp] theorem laplacianCLM_apply (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : lp (fun _ : V ↦ ℂ) p) (v : V) : laplacianCLM h p f v =
      laplacianAvg G f v := by rw [laplacianCLM_def, sphereAvgCLM_apply, sphereAvg_one]
@[simp] theorem sphereAvgCLM_zero (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    sphereAvgCLM h 0 p = ContinuousLinearMap.id ℂ (lp (fun _ : V ↦ ℂ) p) := by ext f v; simp
/-- Schur `ℓ^p` operator-norm bound for `sphereAvgCLM h n p` (`1 ≤ p ≤ ∞`). -/
theorem norm_sphereAvgCLM_le (h : G.IsSemiHomogeneousTree o qPlus qMinus) (n : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ‖sphereAvgCLM h n p‖ ≤ (degreeRatioBound qPlus qMinus) ^ (1 / p.toReal) := by
  simpa [sphereAvgCLM] using lp.norm_boundedKernelCLM_le _ p zero_le_one
    (zero_le_one.trans (one_le_degreeRatioBound _ _)) (sphereAvg_kernel_row h n)
    (sphereAvg_kernel_col h n)
/-- Schur `ℓ^p` operator-norm bound for `laplacianCLM h p` (`1 ≤ p ≤ ∞`). -/
theorem norm_laplacianCLM_le (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ‖laplacianCLM h p‖ ≤ (degreeRatioBound qPlus qMinus) ^ (1 / p.toReal) :=
  norm_sphereAvgCLM_le h 1 p
/-- Contraction bound `‖sphereAvgCLM h n ∞‖ ≤ 1` on `ℓ^∞(V)`. -/
theorem norm_sphereAvgCLM_infty_le_one (h : G.IsSemiHomogeneousTree o qPlus qMinus) (n : ℕ) :
    ‖sphereAvgCLM h n ∞‖ ≤ 1 := by simpa using norm_sphereAvgCLM_le h n ∞
/-- Contraction bound `‖laplacianCLM h ∞‖ ≤ 1` on `ℓ^∞(V)`. -/
theorem norm_laplacianCLM_infty_le_one (h : G.IsSemiHomogeneousTree o qPlus qMinus) :
    ‖laplacianCLM h ∞‖ ≤ 1 := norm_sphereAvgCLM_infty_le_one h 1
/-- Contraction bound `‖sphereAvgCLM h n p‖ ≤ 1` for even radii `n` across all `1 ≤ p ≤ ∞`. -/
theorem norm_sphereAvgCLM_even_le_one (h : G.IsSemiHomogeneousTree o qPlus qMinus) {n : ℕ}
    (heven : Even n) (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖sphereAvgCLM h n p‖ ≤ 1 := by
  let T := lp.boundedKernelCLM
    (fun x y : V ↦ if G.dist x y = n then (((h.isTree.levelFinset x n).card : ℂ))⁻¹ else 0)
    p zero_le_one zero_le_one (sphereAvg_kernel_row h n) (sphereAvg_kernel_col_even h heven)
  rw [show sphereAvgCLM h n p = T by ext f x; rfl]; simpa using lp.norm_boundedKernelCLM_le _ p
    zero_le_one zero_le_one (sphereAvg_kernel_row h n) (sphereAvg_kernel_col_even h heven)
/-- Homogeneous contraction bound `‖sphereAvgCLM h n p‖ ≤ 1` when `qPlus = qMinus`. -/
theorem norm_sphereAvgCLM_eq_deg_le_one (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hq : qPlus = qMinus) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖sphereAvgCLM h n p‖ ≤ 1 := by
  subst hq; simpa using norm_sphereAvgCLM_le h n p
/-- Homogeneous contraction bound `‖laplacianCLM h p‖ ≤ 1` when `qPlus = qMinus`. -/
theorem norm_laplacianCLM_eq_deg_le_one (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hq : qPlus = qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖laplacianCLM h p‖ ≤ 1 := norm_sphereAvgCLM_eq_deg_le_one h hq 1 p
end AveragingOperators
/-! ### 2. Two-Step and `n`-Step Averaging Recurrences -/
section AveragingRecurrences
variable {V : Type*}
private lemma neighborFinset_eq_insert_treeParent {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] [DecidableEq V] {o v : V} (hv : v ≠ o) :
    G.neighborFinset v = insert (hG.treeParent o v) (hG.childrenFinset o v) ∧
      hG.treeParent o v ∉ hG.childrenFinset o v := by
  have hnot : hG.treeParent o v ∉ hG.childrenFinset o v := fun hc ↦ by
    have h1 := (hG.isChild_iff_adj_and_dist_eq.mp (hG.mem_childrenFinset_iff.mp hc)).2
    have h2 := hG.vertexLength_treeParent_add_one hv
    rw [vertexLength_def, vertexLength_def] at h2; omega
  refine ⟨by ext w; rw [mem_neighborFinset, Finset.mem_insert, hG.mem_childrenFinset_iff]; exact
    ⟨fun ha ↦ (hG.adj_iff_isChild_or_isChild (o := o)).mp ha |>.elim Or.inr fun hwv ↦
      Or.inl (hwv.unique_parent (hG.isChild_treeParent hv)),
     fun h ↦ h.elim (fun e ↦ e ▸ (hG.isChild_treeParent hv).adj.symm) IsTree.IsChild.adj⟩, hnot⟩
private lemma sum_neighbor_sum_level {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (v : V)
    {n : ℕ} (hn : 1 ≤ n) (f : V → ℂ) : (∑ u ∈ G.neighborFinset v, ∑ w ∈ hG.levelFinset u n, f w) =
      (if n = 1 then (G.degree v : ℂ) else ((G.degree v - 1 : ℕ) : ℂ)) *
        (∑ w ∈ hG.levelFinset v (n - 1), f w) + ∑ w ∈ hG.levelFinset v (n + 1), f w := by
  classical
  let S := hG.levelFinset v (n - 1) ∪ hG.levelFinset v (n + 1)
  have hdisj := hG.disjoint_levelFinset_of_ne v (by omega : n - 1 ≠ n + 1)
  have hsub : ∀ u ∈ G.neighborFinset v, hG.levelFinset u n ⊆ S := fun u hu w hw ↦ by
    have hduw := hG.mem_levelFinset_iff.mp hw
    have hstep := hG.dist_eq_add_one_or_add_one_eq_of_adj w ((mem_neighborFinset G v u).mp hu)
    rw [G.dist_comm (u := w) (v := v), G.dist_comm (u := w) (v := u)] at hstep
    simp only [S, Finset.mem_union, hG.mem_levelFinset_iff]; omega
  have hpar : ∀ {w : V}, v ≠ w → ∀ {u : V}, u ∈ G.neighborFinset v →
      G.dist u w = if u = hG.treeParent w v then G.dist v w - 1 else G.dist v w + 1 :=
    fun {w} hvw {u} hu ↦ by
      have hadj := ((mem_neighborFinset G v u).mp hu).symm; have hp := hG.isChild_treeParent hvw
      split_ifs with e
      · subst e; have h1 := (hG.isChild_iff_adj_and_dist_eq.mp hp).2
        rw [G.dist_comm (u := w) (v := v), G.dist_comm (u := w)] at h1; omega
      · rcases hG.dist_eq_add_one_or_add_one_eq_of_adj w hadj with h1 | h1
        · exact (e ((hG.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, h1⟩).unique_parent hp)).elim
        · rw [G.dist_comm (u := w) (v := u), G.dist_comm (u := w) (v := v)] at h1; exact h1
  have hrew : (∑ u ∈ G.neighborFinset v, ∑ w ∈ hG.levelFinset u n, f w) =
      ∑ w ∈ S, ((G.neighborFinset v).filter fun u ↦ G.dist u w = n).card • f w := by
    trans ∑ u ∈ G.neighborFinset v, ∑ w ∈ S, if G.dist u w = n then f w else 0
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.sum_filter, show S.filter (fun w ↦ G.dist u w = n) = hG.levelFinset u n by
        ext w; simp only [Finset.mem_filter, hG.mem_levelFinset_iff]
        exact ⟨(·.2), fun h ↦ ⟨hsub u hu (hG.mem_levelFinset_iff.mpr h), h⟩⟩]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [← Finset.sum_filter, Finset.sum_const]
  rw [hrew, Finset.sum_union hdisj]; congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hvw := hG.mem_levelFinset_iff.mp hw; by_cases hn1 : n = 1
    · subst hn1; obtain rfl : w = v := (hG.connected.dist_eq_zero_iff.mp hvw).symm
      rw [show ((G.neighborFinset w).filter fun u ↦ G.dist u w = 1) = G.neighborFinset w by
        ext u; simp [mem_neighborFinset, dist_eq_one_iff_adj, G.adj_comm],
        G.card_neighborFinset_eq_degree, nsmul_eq_mul]; simp
    · have hne : v ≠ w := fun e ↦ by rw [e, G.dist_self] at hvw; omega
      have hp_mem := (mem_neighborFinset G v _).mpr (hG.isChild_treeParent hne).adj.symm
      rw [show ((G.neighborFinset v).filter fun u ↦ G.dist u w = n) =
          (G.neighborFinset v).erase (hG.treeParent w v) by
        ext u; simp only [Finset.mem_filter, Finset.mem_erase, and_comm (a := u ≠ _)]
        exact and_congr_right fun hu ↦ by
          rw [hpar hne hu, hvw]; split_ifs with h <;> simp [h] <;> omega,
        Finset.card_erase_of_mem hp_mem, G.card_neighborFinset_eq_degree, ite_eq_right hn1,
        nsmul_eq_mul]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hvw := hG.mem_levelFinset_iff.mp hw; have hne : v ≠ w := by rintro rfl; simp at hvw
    have hp_mem := (mem_neighborFinset G v _).mpr (hG.isChild_treeParent hne).adj.symm
    rw [show ((G.neighborFinset v).filter fun u ↦ G.dist u w = n) = {hG.treeParent w v} by
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hu, hd⟩ ↦ by rw [hpar hne hu] at hd; split_ifs at hd <;> [assumption; omega],
        fun e ↦ ⟨e ▸ hp_mem, by rw [hpar hne (e ▸ hp_mem), ite_eq_left e]; omega⟩⟩,
      Finset.card_singleton, one_smul]
/-- Nonhomogeneous two-step eigenvalue map `γ ↦ ((q + 1) γ^2 - 1) / q`. -/
noncomputable def nonhomEigenvalueMap (q : ℕ) (γ : ℂ) : ℂ :=
  (((q + 1 : ℕ) : ℂ) * γ ^ 2 - 1) / (q : ℂ)
theorem nonhomEigenvalueMap_def (q : ℕ) (γ : ℂ) : nonhomEigenvalueMap q γ =
    (((q + 1 : ℕ) : ℂ) * γ ^ 2 - 1) / (q : ℂ) := by rfl
private lemma sum_neighborFinset_halvedGraph_parity {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (o : V) (b : Bool) (f : V → ℂ) (u : {v : V | hG.parityColoring o v = b}) :
    (∑ w ∈ (G.halvedGraph {v : V | hG.parityColoring o v = b}).neighborFinset u, f w.1) =
      ∑ y ∈ hG.levelFinset u.1 2, f y := by
  let S := {v : V | hG.parityColoring o v = b}
  refine Finset.sum_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h1 ↦ Subtype.ext h1)
    (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · rw [hG.mem_levelFinset_iff, ← halvedGraph_adj_iff_dist hG.connected]
    exact (mem_neighborFinset _ u w).mp hw
  · have hd2 := hG.mem_levelFinset_iff.mp hy
    have hyS : y ∈ S := by
      change hG.parityColoring o y = b; rw [← u.2]
      exact ((hG.even_dist_iff_parityColoring_eq o u.1 y).mp ⟨1, hd2⟩).symm
    exact ⟨⟨y, hyS⟩, (mem_neighborFinset _ u ⟨y, hyS⟩).mpr
      ((halvedGraph_adj_iff_dist hG.connected S u ⟨y, hyS⟩).mpr hd2), rfl⟩
variable {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
/-- Two-step Laplace recurrence `(μ_1^2 f)(v) = (oppDegAt v + 1)⁻¹ f(v) + ... (μ_2 f)(v)`. -/
theorem laplacianAvg_laplacianAvg (h : G.IsSemiHomogeneousTree o qPlus qMinus) (f : V → ℂ)
    (v : V) : laplacianAvg G (laplacianAvg G f) v = (((h.oppDegAt v + 1 : ℕ) : ℂ))⁻¹ * f v +
      (((h.oppDegAt v : ℕ) : ℂ) / ((h.oppDegAt v + 1 : ℕ) : ℂ)) * sphereAvg h.isTree 2 f v := by
  have hstep := sum_neighbor_sum_level h.isTree v le_rfl f
  simp only [↓reduceIte, Nat.sub_self, h.isTree.levelFinset_zero, Finset.sum_singleton] at hstep
  have hlhs : laplacianAvg G (laplacianAvg G f) v = ((G.degree v : ℂ))⁻¹ *
      (((h.oppDegAt v + 1 : ℕ) : ℂ))⁻¹ *
        ∑ u ∈ G.neighborFinset v, ∑ w ∈ h.isTree.levelFinset u 1, f w := by
    rw [laplacianAvg_def, mul_assoc]; congr 1
    rw [Finset.sum_congr rfl fun u hu ↦ by
      rw [laplacianAvg_def, h.degree_neighbor_eq_oppDegAt_add_one
        ((mem_neighborFinset G v u).mp hu), ← levelFinset_one_eq_neighborFinset h.isTree],
      ← Finset.mul_sum]
  rw [hlhs, hstep, sphereAvg_def, h.card_levelFinset_center_two_mul_succ v 0,
    h.degree_eq_degAt_add_one v]; simp only [pow_zero, mul_one]
  have hd_ne := natSucc_cast_ne_zero (h.degAt v)
  have hopp_ne := natSucc_cast_ne_zero (h.oppDegAt v)
  rcases eq_or_ne (h.oppDegAt v) 0 with hopp0 | hopp
  · have hemp : h.isTree.levelFinset v 2 = ∅ := Finset.card_eq_zero.mp (by
      simpa [hopp0] using h.card_levelFinset_center_two_mul_succ v 0)
    simp [hopp0, hemp]; field_simp [hd_ne]
  · have ho_ne : ((h.oppDegAt v : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hopp
    push_cast at hd_ne hopp_ne ⊢; field_simp [hd_ne, hopp_ne, ho_ne]
private lemma card_levelFinset_center_succ (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V)
    {m : ℕ} (hm : 1 ≤ m) : (h.isTree.levelFinset v (m + 1)).card =
      (h.isTree.levelFinset v m).card * if Even m then h.degAt v else h.oppDegAt v := by
  let hr := h.reroot v
  rw [h.isTree.card_levelFinset_succ, Finset.sum_congr rfl fun w hw ↦ by
    have hd := h.isTree.mem_levelFinset_iff.mp hw
    rw [hr.card_childrenFinset_of_ne (fun e ↦ by rw [e, G.dist_self] at hd; omega),
      hr.degAt_def, hd, ← h.degAt_def, ← h.oppDegAt_def], Finset.sum_const, smul_eq_mul]
private lemma card_levelFinset_neighbor_mul (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    {v u : V} (hadj : G.Adj v u) : ∀ {m : ℕ}, 1 ≤ m →
      (h.degAt v + 1) * (h.isTree.levelFinset u (m + 1)).card =
        (h.isTree.levelFinset v m).card * (h.oppDegAt v + 1) * h.degAt v
  | 0, hm => absurd hm (by omega) | 1, _ => by
    obtain ⟨hdu, hou⟩ := degAt_neighbor h hadj
    have hc1 := h.card_levelFinset_center_two_mul_add_one v 0
    have hc2 := h.card_levelFinset_center_two_mul_succ u 0
    simp only [mul_zero, zero_add, pow_zero, mul_one, hdu, hou] at hc1 hc2; rw [hc1, hc2]; ring
  | m + 2, _ => by
    have ih := card_levelFinset_neighbor_mul h hadj (Nat.succ_pos m)
    obtain ⟨hdu, hou⟩ := degAt_neighbor h hadj
    have hfactor : (if Even (m + 2) then h.degAt u else h.oppDegAt u) =
        if Even (m + 1) then h.degAt v else h.oppDegAt v := by
      have hm_iff : Even (m + 2) ↔ ¬ Even (m + 1) := by simp only [Nat.even_iff]; omega
      rw [hdu, hou]; by_cases hm1 : Even (m + 1) <;> simp [hm1, hm_iff]
    rw [card_levelFinset_center_succ h u (by omega : 1 ≤ m + 2),
      card_levelFinset_center_succ h v (Nat.succ_pos m), hfactor, ← mul_assoc, ih]; ring
/-- Repaired left `n`-step recurrence (`μ_1 μ_n`) for `n ≥ 1`. -/
theorem laplacianAvg_sphereAvg (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus)
    (hqMinus : 1 ≤ qMinus) {n : ℕ} (hn : 1 ≤ n) (f : V → ℂ) (v : V) :
    laplacianAvg G (sphereAvg h.isTree n f) v =
      (((h.oppDegAt v + 1 : ℕ) : ℂ))⁻¹ * sphereAvg h.isTree (n - 1) f v +
        (((h.oppDegAt v : ℕ) : ℂ) / ((h.oppDegAt v + 1 : ℕ) : ℂ)) *
          sphereAvg h.isTree (n + 1) f v := by
  rcases eq_or_lt_of_le hn with rfl | hgt1
  · rw [funext (sphereAvg_one h.isTree f), Nat.sub_self, sphereAvg_zero]
    exact laplacianAvg_laplacianAvg h f v
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hm : 1 ≤ m := by omega
    have hstep := sum_neighbor_sum_level h.isTree v hn f
    rw [ite_eq_right (by omega : m + 1 ≠ 1), h.degree_eq_degAt_add_one v, Nat.add_sub_cancel,
      Nat.add_sub_cancel] at hstep; obtain ⟨hd_pos, ho_pos⟩ := degAt_pos_of_le h hqPlus hqMinus v
    have hcm_pos := card_levelFinset_pos h hqPlus hqMinus v m
    have hlhs : laplacianAvg G (sphereAvg h.isTree (m + 1) f) v =
        (((h.isTree.levelFinset v m).card : ℂ) * ((h.oppDegAt v + 1 : ℕ) : ℂ) *
          (h.degAt v : ℂ))⁻¹ *
            ∑ u ∈ G.neighborFinset v, ∑ w ∈ h.isTree.levelFinset u (m + 1), f w := by
      rw [laplacianAvg_eq_degAt h, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [sphereAvg_def, ← mul_assoc, ← mul_inv, show (((h.degAt v + 1 : ℕ) : ℂ)) *
          ((h.isTree.levelFinset u (m + 1)).card : ℂ) = ((h.isTree.levelFinset v m).card : ℂ) *
          ((h.oppDegAt v + 1 : ℕ) : ℂ) * (h.degAt v : ℂ) by
        exact_mod_cast card_levelFinset_neighbor_mul h ((mem_neighborFinset G v u).mp hu) hm]
    have hcm2 : ((h.isTree.levelFinset v (m + 2)).card : ℂ) =
        ((h.isTree.levelFinset v m).card : ℂ) * (h.degAt v : ℂ) * (h.oppDegAt v : ℂ) := by
      have hpar : Even (m + 1) ↔ ¬ Even m := by simp only [Nat.even_iff]; omega
      have h3 : (if Even m then h.degAt v else h.oppDegAt v) *
          (if Even (m + 1) then h.degAt v else h.oppDegAt v) = h.degAt v * h.oppDegAt v := by
        by_cases hm' : Even m <;> simp [hm', hpar, Nat.mul_comm]
      exact_mod_cast (by rw [card_levelFinset_center_succ h v (by omega : 1 ≤ m + 1),
        card_levelFinset_center_succ h v hm, mul_assoc, h3, ← mul_assoc] :
        (h.isTree.levelFinset v (m + 2)).card =
          (h.isTree.levelFinset v m).card * h.degAt v * h.oppDegAt v)
    rw [hlhs, hstep, Nat.add_sub_cancel, sphereAvg_def, sphereAvg_def, hcm2]
    field_simp [Nat.cast_ne_zero.mpr hcm_pos.ne', Nat.cast_ne_zero.mpr hd_pos.ne',
      Nat.cast_ne_zero.mpr ho_pos.ne', natSucc_cast_ne_zero (h.oppDegAt v)]
/-- Repaired right `n`-step recurrence (`μ_n μ_1`) for `n ≥ 1`, using `degAt v` for even `n`. -/
theorem sphereAvg_laplacianAvg (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus)
    (hqMinus : 1 ≤ qMinus) {n : ℕ} (hn : 1 ≤ n) (f : V → ℂ) (v : V) :
    let d := if Even n then h.degAt v else h.oppDegAt v
    sphereAvg h.isTree n (laplacianAvg G f) v = (((d + 1 : ℕ) : ℂ))⁻¹ *
      sphereAvg h.isTree (n - 1) f v + (((d : ℕ) : ℂ) / ((d + 1 : ℕ) : ℂ)) *
        sphereAvg h.isTree (n + 1) f v := by classical
  rcases eq_or_lt_of_le hn with rfl | hgt1; · simpa using laplacianAvg_laplacianAvg h f v
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hm : 1 ≤ m := Nat.le_of_lt_succ hgt1; let hr := h.reroot v
  set d := if Even (m + 1) then h.degAt v else h.oppDegAt v
  set qm := if Even m then h.degAt v else h.oppDegAt v
  have hdeg_u : ∀ u ∈ h.isTree.levelFinset v (m + 1), G.degree u = d + 1 := fun u hu ↦ by
    rw [hr.degree_eq_degAt_add_one u, hr.degAt_def, h.isTree.mem_levelFinset_iff.mp hu]
    dsimp [d]; rw [h.degAt_def, h.oppDegAt_def]
  have hdisj : ∀ k : ℕ, (h.isTree.levelFinset v k : Set V).PairwiseDisjoint
      (h.isTree.childrenFinset v) := fun _ _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    hne ((h.isTree.mem_childrenFinset_iff.mp hw₁).unique_parent
      (h.isTree.mem_childrenFinset_iff.mp hw₂))
  have hsum : (∑ u ∈ h.isTree.levelFinset v (m + 1), ∑ w ∈ G.neighborFinset u, f w) =
      ((qm : ℂ) * ∑ p ∈ h.isTree.levelFinset v m, f p) +
        ∑ w ∈ h.isTree.levelFinset v (m + 2), f w := by
    rw [Finset.sum_congr rfl fun u hu ↦ by
      obtain ⟨hnb, hnot⟩ := neighborFinset_eq_insert_treeParent h.isTree (o := v) (v := u)
        fun e ↦ by have hd := h.isTree.mem_levelFinset_iff.mp hu; rw [e, G.dist_self] at hd; omega
      rw [hnb, Finset.sum_insert hnot], Finset.sum_add_distrib]; congr 1
    · rw [h.isTree.levelFinset_succ_eq_biUnion_childrenFinset v m, Finset.sum_biUnion (hdisj m),
        Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hdp := h.isTree.mem_levelFinset_iff.mp hp; rw [Finset.sum_congr rfl (fun u hu ↦ by
          have hc := h.isTree.mem_childrenFinset_iff.mp hu
          rw [(h.isTree.isChild_treeParent hc.ne_root).unique_parent hc]),
        Finset.sum_const, nsmul_eq_mul,
        hr.card_childrenFinset_of_ne (fun e ↦ by rw [e, G.dist_self] at hdp; omega)]
      congr 1; dsimp [qm]; rw [hr.degAt_def, hdp, h.degAt_def, h.oppDegAt_def]
    · rw [h.isTree.levelFinset_succ_eq_biUnion_childrenFinset v (m + 1),
        Finset.sum_biUnion (hdisj (m + 1))]
  change sphereAvg h.isTree (m + 1) (laplacianAvg G f) v =
    (((d + 1 : ℕ) : ℂ))⁻¹ * sphereAvg h.isTree m f v +
      (((d : ℕ) : ℂ) / ((d + 1 : ℕ) : ℂ)) * sphereAvg h.isTree (m + 2) f v
  have hlhs : sphereAvg h.isTree (m + 1) (laplacianAvg G f) v =
      (((h.isTree.levelFinset v (m + 1)).card : ℂ))⁻¹ * (((d + 1 : ℕ) : ℂ))⁻¹ *
        ∑ u ∈ h.isTree.levelFinset v (m + 1), ∑ w ∈ G.neighborFinset u, f w := by
    rw [sphereAvg_def, mul_assoc]; congr 1
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [laplacianAvg_def, hdeg_u u hu], ← Finset.mul_sum]
  have hcm_pos := card_levelFinset_pos h hqPlus hqMinus v m
  obtain ⟨hd0, ho0⟩ := degAt_pos_of_le h hqPlus hqMinus v
  have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> assumption
  have hqm_pos : 0 < qm := by dsimp [qm]; split_ifs <;> assumption
  have hc1 : ((h.isTree.levelFinset v (m + 1)).card : ℂ) =
      ((h.isTree.levelFinset v m).card : ℂ) * (qm : ℂ) :=
    mod_cast card_levelFinset_center_succ h v hm
  have hc2 : ((h.isTree.levelFinset v (m + 2)).card : ℂ) =
      ((h.isTree.levelFinset v m).card : ℂ) * (qm : ℂ) * (d : ℂ) := by
    rw [← hc1]; exact_mod_cast card_levelFinset_center_succ h v (by omega : 1 ≤ m + 1)
  rw [hlhs, hsum, sphereAvg_def, sphereAvg_def, hc1, hc2]
  field_simp [Nat.cast_ne_zero.mpr hcm_pos.ne', Nat.cast_ne_zero.mpr hd_pos.ne',
    Nat.cast_ne_zero.mpr hqm_pos.ne', natSucc_cast_ne_zero d]
/-- Pointwise expression of `μ_2 f(v)` in terms of `μ_1^2 f(v)` and `f(v)`. -/
theorem sphereAvg_two_eq_laplacianAvg_sq (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (f : V → ℂ) (v : V) :
    sphereAvg h.isTree 2 f v = (((h.oppDegAt v + 1 : ℕ) : ℂ) / (h.oppDegAt v : ℂ)) *
      laplacianAvg G (laplacianAvg G f) v - ((h.oppDegAt v : ℂ))⁻¹ * f v := by
  have ho_ne := Nat.cast_ne_zero (R := ℂ).mpr (degAt_pos_of_le h hqPlus hqMinus v).2.ne'
  have hop1_ne := natSucc_cast_ne_zero (h.oppDegAt v)
  rw [laplacianAvg_laplacianAvg h f v]; push_cast at hop1_ne ⊢; field_simp [ho_ne, hop1_ne]; ring
/-- Parity-independent recurrence for `μ_1^2 μ_{2m}` (`m ≥ 1`). -/
theorem laplacianAvg_laplacianAvg_sphereAvg_even (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) {m : ℕ} (hm : 1 ≤ m) (f : V → ℂ) (v : V) :
    laplacianAvg G (laplacianAvg G (sphereAvg h.isTree (2 * m) f)) v =
      (((qPlus + 1 : ℕ) : ℂ) * ((qMinus + 1 : ℕ) : ℂ))⁻¹ * (sphereAvg h.isTree (2 * m - 2) f v +
        ((qPlus + qMinus : ℕ) : ℂ) * sphereAvg h.isTree (2 * m) f v +
        ((qPlus * qMinus : ℕ) : ℂ) * sphereAvg h.isTree (2 * m + 2) f v) := by
  have hstep1 : laplacianAvg G (laplacianAvg G (sphereAvg h.isTree (2 * m) f)) v =
      (((h.degAt v + 1 : ℕ) : ℂ))⁻¹ * laplacianAvg G (sphereAvg h.isTree (2 * m - 1) f) v +
        ((h.degAt v : ℂ) / ((h.degAt v + 1 : ℕ) : ℂ)) *
          laplacianAvg G (sphereAvg h.isTree (2 * m + 1) f) v := by
    rw [laplacianAvg_def, laplacianAvg_def, laplacianAvg_def, Finset.sum_congr rfl fun u hu ↦ by
        rw [laplacianAvg_sphereAvg h hqPlus hqMinus (by omega : 1 ≤ 2 * m) f u,
          (degAt_neighbor h ((mem_neighborFinset G v u).mp hu)).2],
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  obtain ⟨h1, h2, h3⟩ := degAt_identities_complex h v
  rw [hstep1, laplacianAvg_sphereAvg h hqPlus hqMinus (by omega : 1 ≤ 2 * m - 1) f v,
    laplacianAvg_sphereAvg h hqPlus hqMinus (by omega : 1 ≤ 2 * m + 1) f v,
    show 2 * m - 1 - 1 = 2 * m - 2 by omega, show 2 * m - 1 + 1 = 2 * m by omega,
    show 2 * m + 1 - 1 = 2 * m by omega, ← h1, ← h2, ← h3]
  have hd1_ne := natSucc_cast_ne_zero (h.degAt v)
  have ho1_ne := natSucc_cast_ne_zero (h.oppDegAt v)
  push_cast at hd1_ne ho1_ne ⊢; field_simp [hd1_ne, ho1_ne]; ring
/-- Step-2 composition recurrence `(μ_2 μ_{2m})(v)` for `m ≥ 1`. -/
theorem sphereAvg_two_sphereAvg_even (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) {m : ℕ} (hm : 1 ≤ m) (f : V → ℂ) (v : V) :
    sphereAvg h.isTree 2 (sphereAvg h.isTree (2 * m) f) v =
      (((h.degAt v + 1 : ℕ) : ℂ) * (h.oppDegAt v : ℂ))⁻¹ * (sphereAvg h.isTree (2 * m - 2) f v +
        ((h.oppDegAt v : ℂ) - 1) * sphereAvg h.isTree (2 * m) f v +
        ((qPlus * qMinus : ℕ) : ℂ) * sphereAvg h.isTree (2 * m + 2) f v) := by
  obtain ⟨h1, h2, -⟩ := degAt_identities_complex h v
  have ho_ne := Nat.cast_ne_zero (R := ℂ).mpr (degAt_pos_of_le h hqPlus hqMinus v).2.ne'
  have hd1_ne := natSucc_cast_ne_zero (h.degAt v)
  have ho1_ne := natSucc_cast_ne_zero (h.oppDegAt v)
  rw [sphereAvg_two_eq_laplacianAvg_sq h hqPlus hqMinus _ v,
    laplacianAvg_laplacianAvg_sphereAvg_even h hqPlus hqMinus hm f v, ← h1, ← h2]
  push_cast at hd1_ne ho1_ne ⊢; field_simp [ho_ne, hd1_ne, ho1_ne]; ring
/-- Every `γ`-eigenfunction `f` of `μ_1` satisfies `(μ_2 f)(v) = nonhomEigenvalueMap ...`. -/
theorem sphereAvg_two_of_isEigenfunction (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) {γ : ℂ} {f : V → ℂ}
    (heig : ∀ v, laplacianAvg G f v = γ * f v) (v : V) :
    sphereAvg h.isTree 2 f v = nonhomEigenvalueMap (h.oppDegAt v) γ * f v := by
  have h2 : laplacianAvg G (laplacianAvg G f) v = γ ^ 2 * f v := by
    rw [funext heig, laplacianAvg_def, ← Finset.mul_sum, ← mul_assoc, mul_comm _ γ, mul_assoc,
      ← laplacianAvg_def, heig, sq, mul_assoc]
  rw [sphereAvg_two_eq_laplacianAvg_sq h hqPlus hqMinus f v, h2, nonhomEigenvalueMap_def]
  field_simp [Nat.cast_ne_zero.mpr (degAt_pos_of_le h hqPlus hqMinus v).2.ne']
/-- Restricting a `γ`-eigenfunction to `V_+` gives a `nonhomEigenvalueMap` eigenfunction. -/
theorem laplacianAvg_halvedGraph_false_of_isEigenfunction
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus)
    {γ : ℂ} {f : V → ℂ} (heig : ∀ v, laplacianAvg G f v = γ * f v)
    (u : {v : V | h.isTree.parityColoring o v = false}) :
    laplacianAvg (G.halvedGraph {v : V | h.isTree.parityColoring o v = false}) (fun x ↦ f x.1) u =
      nonhomEigenvalueMap qMinus γ * f u.1 := by
  have hu := h.isTree.parityColoring_eq_false_iff.mp u.2
  rw [laplacianAvg_def, h.degree_halvedGraph_false u,
    sum_neighborFinset_halvedGraph_parity h.isTree o false f u,
    ← (by simpa [h.degAt_of_even hu, h.oppDegAt_of_even hu] using
      h.card_levelFinset_center_two_mul_succ u.1 0 :
        (h.isTree.levelFinset u.1 2).card = (qPlus + 1) * qMinus), ← sphereAvg_def,
    sphereAvg_two_of_isEigenfunction h hqPlus hqMinus heig u.1, h.oppDegAt_of_even hu]
/-- Restricting a `γ`-eigenfunction to `V_-` gives a `nonhomEigenvalueMap` eigenfunction. -/
theorem laplacianAvg_halvedGraph_true_of_isEigenfunction
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus)
    {γ : ℂ} {f : V → ℂ} (heig : ∀ v, laplacianAvg G f v = γ * f v)
    (u : {v : V | h.isTree.parityColoring o v = true}) :
    laplacianAvg (G.halvedGraph {v : V | h.isTree.parityColoring o v = true}) (fun x ↦ f x.1) u =
      nonhomEigenvalueMap qPlus γ * f u.1 := by
  have hu := h.isTree.parityColoring_eq_true_iff.mp u.2
  rw [laplacianAvg_def, h.degree_halvedGraph_true u,
    sum_neighborFinset_halvedGraph_parity h.isTree o true f u,
    ← (by simpa [h.degAt_of_odd hu, h.oppDegAt_of_odd hu] using
      h.card_levelFinset_center_two_mul_succ u.1 0 :
        (h.isTree.levelFinset u.1 2).card = (qMinus + 1) * qPlus), ← sphereAvg_def,
    sphereAvg_two_of_isEigenfunction h hqPlus hqMinus heig u.1, h.oppDegAt_of_odd hu]
end AveragingRecurrences
/-! ### 3. Radial Recurrence and Spherical Functions -/
section SphericalFunctions
variable {V : Type*}
/-- Predicate that `f : V → α` is radial around `o : V` (depends only on `G.dist o v`). -/
def IsRadialAround {α : Type*} (G : SimpleGraph V) (o : V) (f : V → α) : Prop :=
  ∀ ⦃u v : V⦄, G.dist o u = G.dist o v → f u = f v
theorem isRadialAround_iff {α : Type*} (G : SimpleGraph V) (o : V) (f : V → α) :
    IsRadialAround G o f ↔ ∀ ⦃u v : V⦄, G.dist o u = G.dist o v → f u = f v := by rfl
/-- Radial spherical coefficient sequence determined by `(qPlus, qMinus)` and eigenvalue `γ`. -/
noncomputable def radialCoeff (qPlus qMinus : ℕ) (γ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => γ
  | n + 2 =>
    let q : ℂ := if Even (n + 1) then (qPlus : ℂ) else (qMinus : ℂ)
    ((q + 1) * γ * radialCoeff qPlus qMinus γ (n + 1) - radialCoeff qPlus qMinus γ n) / q
@[simp] theorem radialCoeff_zero (qPlus qMinus : ℕ) (γ : ℂ) :
    radialCoeff qPlus qMinus γ 0 = 1 := by rfl
@[simp] theorem radialCoeff_one (qPlus qMinus : ℕ) (γ : ℂ) :
    radialCoeff qPlus qMinus γ 1 = γ := by rfl
/-- Two-step recurrence step of `radialCoeff`. -/
theorem radialCoeff_add_two (qPlus qMinus : ℕ) (γ : ℂ) (n : ℕ) :
    radialCoeff qPlus qMinus γ (n + 2) =
      let q : ℂ := if Even (n + 1) then (qPlus : ℂ) else (qMinus : ℂ)
      ((q + 1) * γ * radialCoeff qPlus qMinus γ (n + 1) - radialCoeff qPlus qMinus γ n) / q := by
  rfl
/-- Continuity of `γ ↦ radialCoeff qPlus qMinus γ n` for each radius `n : ℕ`. -/
theorem continuous_radialCoeff (qPlus qMinus n : ℕ) :
    Continuous (fun γ : ℂ ↦ radialCoeff qPlus qMinus γ n) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k <;> dsimp [radialCoeff]
    exacts [continuous_const, continuous_id,
      (((continuous_const.mul continuous_id).mul (ih (k + 1) (by omega))).sub
        (ih k (by omega))).div_const _]
variable {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
/-- Radial Laplace formula for `w ↦ c (G.dist o w)` around `o`. -/
theorem laplacianAvg_comp_dist (h : G.IsSemiHomogeneousTree o qPlus qMinus) (c : ℕ → ℂ) (v : V) :
    laplacianAvg G (fun w ↦ c (G.dist o w)) v = if G.dist o v = 0 then c 1 else
      (c (G.dist o v - 1) + (h.degAt v : ℂ) * c (G.dist o v + 1)) /
        ((h.degAt v + 1 : ℕ) : ℂ) := by classical
  have hd_ne := natSucc_cast_ne_zero (h.degAt v); by_cases hv0 : G.dist o v = 0
  · obtain rfl : v = o := (h.isTree.connected.dist_eq_zero_iff.mp hv0).symm
    rw [ite_eq_left G.dist_self, laplacianAvg_eq_degAt h, Finset.sum_congr rfl fun w hw ↦ by
        rw [dist_eq_one_iff_adj.mpr ((mem_neighborFinset G v w).mp hw)],
      Finset.sum_const, G.card_neighborFinset_eq_degree, h.degree_eq_degAt_add_one v,
      nsmul_eq_mul, inv_mul_cancel_left₀ hd_ne]
  · rw [ite_eq_right hv0, laplacianAvg_eq_degAt h]
    have hvo : v ≠ o := fun e ↦ hv0 (by rw [e, G.dist_self])
    obtain ⟨hnb, hnot⟩ := neighborFinset_eq_insert_treeParent h.isTree hvo
    have hp := (h.isTree.isChild_iff_adj_and_dist_eq.mp (h.isTree.isChild_treeParent hvo)).2
    rw [hnb, Finset.sum_insert hnot, show G.dist o (h.isTree.treeParent o v) = G.dist o v - 1 by
        omega, Finset.sum_congr rfl fun w hw ↦ by
        rw [(h.isTree.isChild_iff_adj_and_dist_eq.mp (h.isTree.mem_childrenFinset_iff.mp hw)).2],
      Finset.sum_const, h.card_childrenFinset_of_ne hvo, nsmul_eq_mul, div_eq_inv_mul]
/-- Radial eigenfunction recurrence along distances from `o`. -/
theorem radial_eigenfunction_recurrence (h : G.IsSemiHomogeneousTree o qPlus qMinus) {γ : ℂ}
    {f : V → ℂ} (hrad : IsRadialAround G o f) (heig : ∀ v, laplacianAvg G f v = γ * f v) :
    (∀ v₁, G.dist o v₁ = 1 → γ * f o = f v₁) ∧
      ∀ vₙ vₚ vₛ, 0 < G.dist o vₙ → G.dist o vₚ = G.dist o vₙ - 1 →
        G.dist o vₛ = G.dist o vₙ + 1 → γ * f vₙ = (((h.degAt vₙ + 1 : ℕ) : ℂ))⁻¹ * f vₚ +
          ((h.degAt vₙ : ℂ) / ((h.degAt vₙ + 1 : ℕ) : ℂ)) * f vₛ := by
  let c : ℕ → ℂ := fun k ↦ sphereAvg h.isTree k f o
  have hfc : ∀ w, f w = c (G.dist o w) := fun w ↦ by
    have hne : ((h.isTree.levelFinset o (G.dist o w)).card : ℂ) ≠ 0 :=
      mod_cast (Finset.card_pos.mpr ⟨w, h.isTree.mem_levelFinset_iff.mpr rfl⟩).ne'
    dsimp [c]; rw [sphereAvg_def, Finset.sum_congr rfl fun z hz ↦
      hrad (h.isTree.mem_levelFinset_iff.mp hz), Finset.sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ hne]
  have hf_eq := funext hfc; refine ⟨fun v₁ hd₁ ↦ ?_, fun vₙ vₚ vₛ hpos hdp hds ↦ ?_⟩
  · have h0 := heig o; conv_lhs at h0 => rw [hf_eq]
    rw [laplacianAvg_comp_dist h c o, ite_eq_left G.dist_self] at h0; rw [← h0, ← hd₁, ← hfc v₁]
  · have hn := heig vₙ; conv_lhs at hn => rw [hf_eq]
    rw [laplacianAvg_comp_dist h c vₙ, ite_eq_right hpos.ne', ← hdp, ← hds, ← hfc vₚ, ← hfc vₛ]
      at hn; rw [← hn]; ring
/-- Radial spherical function `φ(v, o | γ)` normalized by `φ(o, o | γ) = 1`. -/
noncomputable def sphericalFunc (_h : G.IsSemiHomogeneousTree o qPlus qMinus) (γ : ℂ) (v : V) :
    ℂ := radialCoeff qPlus qMinus γ (G.dist o v)
theorem sphericalFunc_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (γ : ℂ) (v : V) :
    sphericalFunc h γ v = radialCoeff qPlus qMinus γ (G.dist o v) := by rfl
@[simp] theorem sphericalFunc_at_root (h : G.IsSemiHomogeneousTree o qPlus qMinus) (γ : ℂ) :
    sphericalFunc h γ o = 1 := by simp [sphericalFunc_def]
/-- Continuity of `γ ↦ sphericalFunc h γ v` at every vertex `v`. -/
theorem continuous_sphericalFunc (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) :
    Continuous (fun γ : ℂ ↦ sphericalFunc h γ v) := by
  simp only [sphericalFunc_def]; exact continuous_radialCoeff qPlus qMinus (G.dist o v)
/-- `sphericalFunc h γ` is radial around `o`. -/
theorem isRadialAround_sphericalFunc (h : G.IsSemiHomogeneousTree o qPlus qMinus) (γ : ℂ) :
    IsRadialAround G o (sphericalFunc h γ) := fun _ _ hd ↦ by simp only [sphericalFunc_def, hd]
/-- `sphericalFunc h γ` is a `γ`-eigenfunction of `laplacianAvg G` when `1 ≤ qPlus, qMinus`. -/
theorem isEigenfunction_sphericalFunc (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (γ : ℂ) (v : V) :
    laplacianAvg G (sphericalFunc h γ) v = γ * sphericalFunc h γ v := by
  rw [sphericalFunc_def, funext (sphericalFunc_def h γ), laplacianAvg_comp_dist h]
  rcases hdv : G.dist o v with _ | n; · simp
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hq_ne := Nat.cast_ne_zero (R := ℂ).mpr (degAt_pos_of_le h hqPlus hqMinus v).1.ne'
  have hqp1_ne := natSucc_cast_ne_zero (h.degAt v)
  rw [show n + 1 + 1 = n + 2 by omega, radialCoeff_add_two]; dsimp only
  rw [← (by rw [h.degAt_def, hdv]; split_ifs <;> rfl :
    (h.degAt v : ℂ) = if Even (n + 1) then (qPlus : ℂ) else (qMinus : ℂ))]
  push_cast at hqp1_ne ⊢; field_simp [hq_ne, hqp1_ne]; ring
/-- Every radial `γ`-eigenfunction `f` around `o` equals `f o • sphericalFunc h γ`. -/
theorem eq_mul_sphericalFunc_of_isRadialAround (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) {γ : ℂ} {f : V → ℂ} (hrad : IsRadialAround G o f)
    (heig : ∀ v, laplacianAvg G f v = γ * f v) (v : V) : f v = f o * sphericalFunc h γ v := by
  obtain ⟨hrec0, hrecn⟩ := radial_eigenfunction_recurrence h hrad heig
  obtain ⟨ω⟩ := nonempty_treeBoundary_of_isSemiHomogeneousTree h hqPlus hqMinus
  suffices ∀ m : ℕ, ∀ w : V, G.dist o w = m → f w = f o * radialCoeff qPlus qMinus γ m from
    this (G.dist o v) v rfl
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro w hwm; rcases m with _ | _ | k
    · rw [(h.isTree.connected.dist_eq_zero_iff.mp hwm).symm, radialCoeff_zero, mul_one]
    · rw [← hrec0 w hwm, radialCoeff_one, mul_comm]
    · let vₙ := rayFrom G o ω (k + 1); let vₚ := rayFrom G o ω k
      have hvₙ : G.dist o vₙ = k + 1 := dist_rayFrom h.isTree o ω (k + 1)
      have hvₚ : G.dist o vₚ = k := dist_rayFrom h.isTree o ω k
      have hstep := hrecn vₙ vₚ w (by rw [hvₙ]; omega) (by omega) (by omega)
      rw [ih (k + 1) (by omega) vₙ hvₙ, ih k (by omega) vₚ hvₚ] at hstep
      have hq_ne := Nat.cast_ne_zero (R := ℂ).mpr (degAt_pos_of_le h hqPlus hqMinus vₙ).1.ne'
      have hqp1_ne := natSucc_cast_ne_zero (h.degAt vₙ)
      rw [radialCoeff_add_two]; dsimp only
      rw [← (by rw [h.degAt_def, hvₙ]; split_ifs <;> rfl :
        (h.degAt vₙ : ℂ) = if Even (k + 1) then (qPlus : ℂ) else (qMinus : ℂ))]
      push_cast at hqp1_ne hstep ⊢; field_simp [hq_ne, hqp1_ne] at hstep ⊢
      linear_combination -hstep
/-- Uniqueness of normalized radial `γ`-eigenfunctions around `o`. -/
theorem eq_sphericalFunc_of_isRadialAround (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) {γ : ℂ} {f : V → ℂ} (hrad : IsRadialAround G o f)
    (heig : ∀ v, laplacianAvg G f v = γ * f v) (hroot : f o = 1) : f = sphericalFunc h γ := by
  ext v; rw [eq_mul_sphericalFunc_of_isRadialAround h hqPlus hqMinus hrad heig v, hroot, one_mul]
end SphericalFunctions
/-! ### 4. Zero-Eigenvalue Spherical Function and Critical Exponent -/
section ZeroSphericalFunction
variable {V : Type*}
/-- Closed form of `radialCoeff qPlus qMinus 0 n` when `1 ≤ qMinus`. -/
theorem radialCoeff_zero_right {qPlus qMinus : ℕ} (hqMinus : 1 ≤ qMinus) (n : ℕ) :
    radialCoeff qPlus qMinus 0 n =
      if Even n then (-1) ^ (n / 2) * (((qMinus : ℂ) ^ (n / 2)))⁻¹ else 0 := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k <;> try simp
    rw [show k + 1 + 1 = k + 2 from rfl, radialCoeff_add_two, ih k (by omega)]
    rcases Nat.even_or_odd k with hk | hk
    · have hk1 : ¬ Even (k + 1) := by simp only [Nat.even_iff] at hk ⊢; omega
      have hk2 : Even (k + 2) := hk.add even_two
      dsimp only; rw [ite_eq_right hk1, ite_eq_left hk, ite_eq_left hk2,
        show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ (-1), pow_succ (qMinus : ℂ)]
      field_simp [Nat.cast_ne_zero.mpr (by omega : qMinus ≠ 0)]; ring
    · have hk2 : ¬ Even (k + 2) := Nat.not_even_iff_odd.mpr (hk.add_even even_two)
      dsimp only; rw [ite_eq_right (Nat.not_even_iff_odd.mpr hk), ite_eq_right hk2]; simp
/-- Critical `ℓ^p` exponent `pCrit = log (qPlus * qMinus) / log qMinus`. -/
noncomputable def pCrit (qPlus qMinus : ℕ) : ℝ :=
  Real.log ((qPlus : ℝ) * (qMinus : ℝ)) / Real.log (qMinus : ℝ)
theorem pCrit_def (qPlus qMinus : ℕ) : pCrit qPlus qMinus =
    Real.log ((qPlus : ℝ) * (qMinus : ℝ)) / Real.log (qMinus : ℝ) := by rfl
/-- Equivalent `1 + log qPlus / log qMinus` form of `pCrit` when `1 ≤ qPlus` and `2 ≤ qMinus`. -/
theorem pCrit_eq_one_add {qPlus qMinus : ℕ} (hqPlus : 1 ≤ qPlus) (hqMinus : 2 ≤ qMinus) :
    pCrit qPlus qMinus = 1 + Real.log (qPlus : ℝ) / Real.log (qMinus : ℝ) := by
  have hqp : (0 : ℝ) < qPlus := by exact_mod_cast hqPlus
  have hqm1 : (1 : ℝ) < qMinus := by exact_mod_cast hqMinus
  rw [pCrit_def, Real.log_mul hqp.ne' (zero_lt_one.trans hqm1).ne', add_div,
    div_self (Real.log_pos hqm1).ne', add_comm]
variable {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
/-- Closed form of the zero-eigenvalue spherical function `sphericalFunc h 0`. -/
theorem sphericalFunc_zero (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqMinus : 1 ≤ qMinus)
    (v : V) : sphericalFunc h 0 v = if Even (G.dist o v) then
      (-1) ^ (G.dist o v / 2) * (((qMinus : ℂ) ^ (G.dist o v / 2)))⁻¹ else 0 := by
  rw [sphericalFunc_def, radialCoeff_zero_right hqMinus]
private lemma norm_sphericalFunc_zero (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqMinus : 1 ≤ qMinus) (v : V) : ‖sphericalFunc h 0 v‖ =
      if Even (G.dist o v) then ((qMinus : ℝ) ^ (G.dist o v / 2))⁻¹ else 0 := by
  rw [sphericalFunc_zero h hqMinus v]; split_ifs <;> simp
private lemma summable_rpow_sphericalFunc_zero_iff (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) {r : ℝ} (hr : 0 < r) :
    Summable (fun v : V ↦ ‖sphericalFunc h 0 v‖ ^ r) ↔
      (qPlus : ℝ) * (qMinus : ℝ) < (qMinus : ℝ) ^ r := by
  let a : V → ℝ := fun v ↦ ‖sphericalFunc h 0 v‖ ^ r
  have ha_nn : ∀ v, 0 ≤ a v := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r
  let e := Equiv.sigmaFiberEquiv (G.dist o)
  have hfib : ∀ n : ℕ, Summable (fun x : {v : V // G.dist o v = n} ↦ a x.1) ∧
      (∑' x : {v : V // G.dist o v = n}, a x.1) =
        ∑ v ∈ h.isTree.levelFinset o n, a v := fun n ↦ by
    let en : {v : V // G.dist o v = n} ≃ {v : V // v ∈ h.isTree.levelFinset o n} :=
      Equiv.subtypeEquivRight fun _ ↦ h.isTree.mem_levelFinset_iff.symm
    have hc : (fun x : {v : V // G.dist o v = n} ↦ a x.1) =
        (fun y : {v : V // v ∈ h.isTree.levelFinset o n} ↦ a y.1) ∘ en := rfl
    exact ⟨by rw [hc, en.summable_iff]; exact (hasSum_fintype _).summable,
      (en.tsum_eq (fun y : {v : V // v ∈ h.isTree.levelFinset o n} ↦ a y.1)).trans
        (by rw [tsum_fintype, Finset.sum_coe_sort])⟩
  let b : ℕ → ℝ := fun n ↦ ∑ v ∈ h.isTree.levelFinset o n, a v
  have hab : Summable a ↔ Summable b := by
    rw [← e.summable_iff]; change Summable (fun p ↦ a (e p)) ↔ Summable b
    rw [summable_sigma_of_nonneg fun p ↦ ha_nn (e p)]
    have he1 : ∀ n (y : {v : V // G.dist o v = n}), a (e ⟨n, y⟩) = a y.1 := fun _ _ ↦ rfl
    simp_rw [he1, (hfib _).1, (hfib _).2, forall_const, true_and]; rfl
  have hb_even : Summable b ↔ Summable (fun k : ℕ ↦ b (2 * k)) :=
    ((mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)).summable_iff fun n hn ↦
      Finset.sum_eq_zero fun v hv ↦ by
        have hnev : ¬ Even (G.dist o v) := fun ⟨k, hk⟩ ↦ hn ⟨k, by
          rw [← h.isTree.mem_levelFinset_iff.mp hv, hk]; ring⟩
        simp [a, sphericalFunc_zero h hqMinus v, hnev, Real.zero_rpow hr.ne']).symm
  have hqm_pos : (0 : ℝ) < qMinus := by exact_mod_cast hqMinus
  have hqp_pos : (0 : ℝ) < qPlus := by exact_mod_cast hqPlus
  have hqmr_pos := Real.rpow_pos_of_pos hqm_pos r
  let C : ℝ := ((qPlus + 1 : ℕ) : ℝ) * (qMinus : ℝ) * ((qMinus : ℝ) ^ r)⁻¹
  let ρ : ℝ := ((qPlus : ℝ) * (qMinus : ℝ)) / (qMinus : ℝ) ^ r
  have hb_succ : ∀ k : ℕ, b (2 * (k + 1)) = C * ρ ^ k := fun k ↦ by
    have hterm : ∀ v ∈ h.isTree.levelFinset o (2 * (k + 1)),
        a v = (((qMinus : ℝ) ^ r)⁻¹) ^ (k + 1) := fun v hv ↦ by
      rw [show a v = ‖sphericalFunc h 0 v‖ ^ r from rfl, norm_sphericalFunc_zero h hqMinus v,
        h.isTree.mem_levelFinset_iff.mp hv, ite_eq_left (even_two_mul _),
        show 2 * (k + 1) / 2 = k + 1 by omega, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hqm_pos.le, mul_comm, Real.rpow_mul hqm_pos.le, Real.rpow_natCast,
        ← inv_pow]
    change (∑ v ∈ h.isTree.levelFinset o (2 * (k + 1)), a v) = C * ρ ^ k
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      h.card_levelFinset_two_mul_succ k]; dsimp [C, ρ]; push_cast; rw [div_pow, inv_pow, pow_succ]
    field_simp [hqmr_pos.ne', pow_ne_zero k hqmr_pos.ne']
  rw [hab, hb_even, ← summable_nat_add_iff 1, funext hb_succ,
    summable_mul_left_iff (by positivity : C ≠ 0), summable_geometric_iff_norm_lt_one,
    Real.norm_of_nonneg (by positivity : 0 ≤ ρ), div_lt_one hqmr_pos]
/-- Exact `ℓ^p` membership criterion for `sphericalFunc h 0` when `1 ≤ qPlus` and `2 ≤ qMinus`. -/
theorem memℓp_sphericalFunc_zero_iff (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 2 ≤ qMinus) (p : ℝ≥0∞) :
    Memℓp (sphericalFunc h 0) p ↔ ENNReal.ofReal (pCrit qPlus qMinus) < p := by
  have ⟨hqm1, hqm_gt1⟩ : 1 ≤ qMinus ∧ (1 : ℝ) < qMinus := ⟨by omega, by exact_mod_cast hqMinus⟩
  have hpc_pos : 0 < pCrit qPlus qMinus := by
    rw [pCrit_eq_one_add hqPlus hqMinus]
    have := Real.log_nonneg (by exact_mod_cast hqPlus : (1 : ℝ) ≤ qPlus)
    have := Real.log_pos hqm_gt1; positivity
  rcases p.trichotomy with rfl | rfl | hp_pos
  · simp only [ENNReal.not_lt_zero, iff_false, memℓp_zero_iff]; intro hfin
    obtain ⟨ω⟩ := nonempty_treeBoundary_of_isSemiHomogeneousTree h hqPlus hqm1
    let g : ℕ → V := fun k ↦ rayFrom G o ω (2 * k)
    have hginj : Function.Injective g := fun a b hab ↦
      mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0) ((rayFrom G o ω).injective hab)
    refine (Set.infinite_range_iff hginj).mpr inferInstance (hfin.subset ?_)
    rintro _ ⟨k, rfl⟩; change sphericalFunc h 0 (g k) ≠ 0
    simp only [g, sphericalFunc_zero h hqm1, dist_rayFrom h.isTree o ω (2 * k),
      ite_eq_left (even_two_mul k)]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))
  · simp only [ENNReal.ofReal_lt_top, iff_true]; refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨v, rfl⟩; dsimp only; rw [norm_sphericalFunc_zero h hqm1 v]
    split_ifs; exacts [inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hqm1)), zero_le_one]
  · have hptop : p ≠ ∞ := fun htop ↦ by subst htop; simp at hp_pos
    rw [memℓp_gen_iff hp_pos, summable_rpow_sphericalFunc_zero_iff h hqPlus hqm1 hp_pos,
      ENNReal.ofReal_lt_iff_lt_toReal hpc_pos.le hptop, pCrit_def,
      div_lt_iff₀ (Real.log_pos hqm_gt1), ← Real.log_rpow (zero_lt_one.trans hqm_gt1),
      Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos (zero_lt_one.trans hqm_gt1) _)]
/-- Exact `ℓ^2` membership criterion: `sphericalFunc h 0 ∈ ℓ^2(V)` iff `qPlus < qMinus`. -/
theorem memℓp_two_sphericalFunc_zero_iff (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) :
    Memℓp (sphericalFunc h 0) 2 ↔ qPlus < qMinus := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp2, summable_rpow_sphericalFunc_zero_iff h hqPlus hqMinus hp2,
    ENNReal.toReal_ofNat, Real.rpow_ofNat, sq,
    mul_lt_mul_iff_left₀ (by exact_mod_cast hqMinus : (0 : ℝ) < qMinus)]; exact_mod_cast Iff.rfl
end ZeroSphericalFunction
/-! ### 5. Reversibility Weight and Bipartite Spectral Symmetry -/
section ReversibilityAndSymmetry
variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
/-- Repaired reversibility weight `m(v) = √((degAt v + 1) / (oppDegAt v + 1))`. -/
noncomputable def reversibilityWeight (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) : ℝ :=
  Real.sqrt (((h.degAt v + 1 : ℕ) : ℝ) / ((h.oppDegAt v + 1 : ℕ) : ℝ))
theorem reversibilityWeight_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) :
    reversibilityWeight h v =
      Real.sqrt (((h.degAt v + 1 : ℕ) : ℝ) / ((h.oppDegAt v + 1 : ℕ) : ℝ)) := by rfl
/-- Strict positivity of `reversibilityWeight`. -/
theorem reversibilityWeight_pos (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) :
    0 < reversibilityWeight h v := by rw [reversibilityWeight_def]; positivity
private lemma reversibilityWeight_mul_inv_degree (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (v : V) : reversibilityWeight h v * ((G.degree v : ℝ))⁻¹ =
      (Real.sqrt (((qPlus + 1 : ℕ) : ℝ) * ((qMinus + 1 : ℕ) : ℝ)))⁻¹ := by
  have hprod : ((h.degAt v + 1 : ℕ) : ℝ) * ((h.oppDegAt v + 1 : ℕ) : ℝ) =
      ((qPlus + 1 : ℕ) : ℝ) * ((qMinus + 1 : ℕ) : ℝ) := by
    rw [h.degAt_def, h.oppDegAt_def]; split_ifs <;> push_cast <;> ring
  rw [reversibilityWeight_def, h.degree_eq_degAt_add_one v, ← hprod]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), inv_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (h.degAt v)),
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (h.oppDegAt v))]
/-- Detailed-balance identity `m(u) / deg(u) = m(v) / deg(v)` across every edge. -/
theorem reversibilityWeight_detailed_balance {u v : V}
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (_hadj : G.Adj u v) :
    reversibilityWeight h u * ((G.degree u : ℝ))⁻¹ = reversibilityWeight h v *
      ((G.degree v : ℝ))⁻¹ := by rw [reversibilityWeight_mul_inv_degree h u,
        reversibilityWeight_mul_inv_degree h v]
/-- Weighted `ℓ^2(V, m)` symmetry of `laplacianCLM h 2` with respect to `reversibilityWeight`. -/
theorem tsum_laplacianCLM_mul_reversibilityWeight (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (f g : lp (fun _ : V ↦ ℂ) 2) :
    (∑' v : V, laplacianCLM h 2 f v * starRingEnd ℂ (g v) * (reversibilityWeight h v : ℂ)) =
      ∑' v : V, f v * starRingEnd ℂ (laplacianCLM h 2 g v) * (reversibilityWeight h v : ℂ) := by
  classical
  let c : ℝ := (Real.sqrt (((qPlus + 1 : ℕ) : ℝ) * ((qMinus + 1 : ℕ) : ℝ)))⁻¹
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hrow_eq : ∀ (x : lp (fun _ : V ↦ ℂ) 2) (u : V),
      laplacianCLM h 2 x u * (reversibilityWeight h u : ℂ) =
        ∑ w ∈ G.neighborFinset u, (c : ℂ) * x w := fun x u ↦ by
    rw [laplacianCLM_apply, laplacianAvg_def, mul_right_comm, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_comm ((G.degree u : ℝ)⁻¹),
      reversibilityWeight_mul_inv_degree h u, Finset.mul_sum]
  let φ : V × V → ℂ := fun p ↦
    if G.Adj p.1 p.2 then (c : ℂ) * f p.2 * starRingEnd ℂ (g p.1) else 0
  have hrow : ∀ u : V, HasSum (fun w ↦ φ (u, w))
      (laplacianCLM h 2 f u * starRingEnd ℂ (g u) * (reversibilityWeight h u : ℂ)) := fun u ↦ by
    have heq : (∑ w ∈ G.neighborFinset u, φ (u, w)) =
        laplacianCLM h 2 f u * starRingEnd ℂ (g u) * (reversibilityWeight h u : ℂ) := by
      rw [mul_right_comm, hrow_eq f u, Finset.sum_mul]; exact Finset.sum_congr rfl fun w hw ↦ by
        dsimp [φ]; rw [ite_eq_left ((mem_neighborFinset G u w).mp hw)]
    exact heq ▸ hasSum_sum_of_ne_finset_zero fun w hw ↦ by
      dsimp [φ]; exact ite_eq_right fun ha ↦ hw ((mem_neighborFinset G u w).mpr ha)
  let absf : lp (fun _ : V ↦ ℂ) 2 := ⟨fun w ↦ ((‖f w‖ : ℝ) : ℂ),
    Memℓp.mono (Memℓp.norm (lp.memℓp f)) fun _ ↦ by simp⟩
  have hholder := SimpleGraph.summable_norm_mul_of_holderConjugate (lp.memℓp g)
    (lp.memℓp (laplacianCLM h 2 absf)); have hprod : Summable φ := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun u ↦ (hrow u).summable.norm,
        (hholder.mul_left (Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ))).of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun u ↦ ?_⟩)
    have hsn : (∑' w, ‖φ (u, w)‖) = ‖g u‖ * (c * ∑ w ∈ G.neighborFinset u, ‖f w‖) := by
      rw [tsum_eq_sum (s := G.neighborFinset u) fun w hw ↦ by
        dsimp [φ]; rw [ite_eq_right fun ha ↦ hw ((mem_neighborFinset G u w).mpr ha), norm_zero],
        Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw ↦ ?_
      dsimp [φ]; rw [ite_eq_left ((mem_neighborFinset G u w).mp hw), norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hc_nn, RCLike.norm_conj]; ring
    have han : c * (∑ w ∈ G.neighborFinset u, ‖f w‖) =
        reversibilityWeight h u * ‖laplacianCLM h 2 absf u‖ := by
      have hn := congrArg norm (hrow_eq absf u)
      have hrhs : (∑ w ∈ G.neighborFinset u, (c : ℂ) * absf w) =
          ((c * ∑ w ∈ G.neighborFinset u, ‖f w‖ : ℝ) : ℂ) := by
        change (∑ w ∈ G.neighborFinset u, (c : ℂ) * ((‖f w‖ : ℝ) : ℂ)) = _
        push_cast; rw [Finset.mul_sum]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (reversibilityWeight_pos h u).le, hrhs,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc_nn
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))] at hn; linarith
    have hw_le : reversibilityWeight h u ≤ Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ) := by
      rw [reversibilityWeight_def]; refine Real.sqrt_le_sqrt ((div_le_self (by positivity)
        (by exact_mod_cast Nat.succ_pos (h.oppDegAt u))).trans ?_)
      rw [h.degAt_def]; split_ifs <;> [exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1;
        exact_mod_cast Nat.add_le_add_right (le_max_right _ _) 1]
    rw [hsn, han, norm_mul, ← mul_assoc, mul_comm ‖g u‖, mul_assoc]
    exact mul_le_mul_of_nonneg_right hw_le (by positivity)
  have hcol : ∀ w : V, HasSum (fun u ↦ φ (u, w))
      (f w * starRingEnd ℂ (laplacianCLM h 2 g w) * (reversibilityWeight h w : ℂ)) := fun w ↦ by
    have heq : (∑ u ∈ G.neighborFinset w, φ (u, w)) =
        f w * starRingEnd ℂ (laplacianCLM h 2 g w) * (reversibilityWeight h w : ℂ) := by
      rw [show f w * starRingEnd ℂ (laplacianCLM h 2 g w) * (reversibilityWeight h w : ℂ) =
          f w * starRingEnd ℂ (∑ u ∈ G.neighborFinset w, (c : ℂ) * g u) by
        rw [← hrow_eq g w, map_mul, Complex.conj_ofReal]; ring, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_; dsimp [φ]
      rw [ite_eq_left ((mem_neighborFinset G w u).mp hu).symm, map_mul, Complex.conj_ofReal]; ring
    exact heq ▸ hasSum_sum_of_ne_finset_zero fun u hu ↦ by
      dsimp [φ]; exact ite_eq_right fun ha ↦ hu ((mem_neighborFinset G w u).mpr ha.symm)
  calc (∑' u : V, laplacianCLM h 2 f u * starRingEnd ℂ (g u) * (reversibilityWeight h u : ℂ))
      = ∑' u : V, ∑' w : V, φ (u, w) := tsum_congr fun u ↦ (hrow u).tsum_eq.symm
    _ = ∑' z : V × V, φ z := (hprod.tsum_prod' fun u ↦ (hrow u).summable).symm
    _ = ∑' z : V × V, φ (Equiv.prodComm V V z) := ((Equiv.prodComm V V).tsum_eq φ).symm
    _ = ∑' w : V, ∑' u : V, φ (u, w) :=
        ((Equiv.prodComm V V).summable_iff.mpr hprod).tsum_prod' fun w ↦ (hcol w).summable
    _ = ∑' v : V, f v * starRingEnd ℂ (laplacianCLM h 2 g v) * (reversibilityWeight h v : ℂ) :=
        tsum_congr fun v ↦ (hcol v).tsum_eq
/-- Bipartite origin reflection symmetry of `spectrum ℂ (laplacianCLM h p)`. -/
theorem mem_spectrum_laplacianCLM_neg_iff (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (γ : ℂ) : γ ∈ spectrum ℂ (laplacianCLM h p) ↔
      -γ ∈ spectrum ℂ (laplacianCLM h p) := by
  let ε : V → ℂ := fun v ↦ if Even (G.dist o v) then 1 else -1; have hε_bdd : Memℓp ε ⊤ :=
    memℓp_infty ⟨1, by rintro _ ⟨v, rfl⟩; dsimp [ε]; split_ifs <;> norm_num⟩
  have hε_sq : ∀ v, ε v * ε v = 1 := fun v ↦ by dsimp [ε]; split_ifs <;> norm_num
  let e := lp.diagonalEquiv p ε ε hε_bdd hε_bdd hε_sq hε_sq
  have he2 : e.toContinuousLinearMap * e.toContinuousLinearMap = 1 := by
    ext f v; simp [e, ← mul_assoc, hε_sq]
  let J : (lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p)ˣ :=
    ⟨e.toContinuousLinearMap, e.toContinuousLinearMap, he2, he2⟩
  have hanti : (J : _ →L[ℂ] _) * laplacianCLM h p = -laplacianCLM h p * (J : _ →L[ℂ] _) := by
    ext f v; change e (laplacianCLM h p f) v = -(laplacianCLM h p (e f) v)
    rw [lp.diagonalEquiv_apply, laplacianCLM_apply, laplacianCLM_apply, laplacianAvg_def,
      laplacianAvg_def]
    have hsum : (∑ w ∈ G.neighborFinset v, e f w) = ∑ w ∈ G.neighborFinset v, (-ε v) * f w :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [lp.diagonalEquiv_apply]
        have hpar := adj_even_dist_iff h.isTree o ((mem_neighborFinset G v w).mp hw)
        dsimp [ε]; by_cases hv : Even (G.dist o v) <;> simp [hv, hpar]
    rw [hsum, ← Finset.mul_sum]; ring
  rw [spectrum.mem_sq_iff_of_unit_anti_comm (laplacianCLM h p) J hanti γ,
    spectrum.mem_sq_iff_of_unit_anti_comm (laplacianCLM h p) J hanti (-γ), neg_sq]
end ReversibilityAndSymmetry
/-! ### 6. Parity Subtypes and Bipartite Block-Swap Spectral Reduction -/
section BipartiteBlockSwap
variable {V : Type*}
/-- Even-distance parity vertex class `V_+ = {v : V | Even (G.dist o v)}`. -/
def evenParitySet (G : SimpleGraph V) (o : V) : Set V := {v : V | Even (G.dist o v)}
theorem evenParitySet_def (G : SimpleGraph V) (o : V) :
    evenParitySet G o = {v : V | Even (G.dist o v)} := by rfl
@[simp] theorem mem_evenParitySet_iff {G : SimpleGraph V} {o v : V} :
    v ∈ evenParitySet G o ↔ Even (G.dist o v) := by rfl
/-- On a tree, `evenParitySet G o` coincides with `{v : V | hG.parityColoring o v = false}`. -/
theorem evenParitySet_eq_parityColoring_false {G : SimpleGraph V} (hG : G.IsTree) (o : V) :
    evenParitySet G o = {v : V | hG.parityColoring o v = false} := Set.ext fun _ ↦
  hG.parityColoring_eq_false_iff.symm
/-- On a tree, `(evenParitySet G o)ᶜ` coincides with `{v : V | hG.parityColoring o v = true}`. -/
theorem compl_evenParitySet_eq_parityColoring_true {G : SimpleGraph V} (hG : G.IsTree) (o : V) :
    (evenParitySet G o)ᶜ = {v : V | hG.parityColoring o v = true} := Set.ext fun _ ↦ by
  rw [Set.mem_compl_iff, mem_evenParitySet_iff, Nat.not_even_iff_odd]
  exact hG.parityColoring_eq_true_iff.symm
/-- Classical decidability of membership in `evenParitySet G o`. -/
noncomputable instance instDecidablePredMemEvenParitySet (G : SimpleGraph V) (o : V) :
    DecidablePred (· ∈ evenParitySet G o) := fun v ↦
  inferInstanceAs (Decidable (Even (G.dist o v)))
variable {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}
local notation "S₊[" G ", " o "]" => evenParitySet G o
local notation "S₋[" G ", " o "]" => (evenParitySet G o)ᶜ
local notation "ℓp₊[" G ", " o ", " p "]" => lp (fun _ : ↑(evenParitySet G o) ↦ ℂ) p
local notation "ℓp₋[" G ", " o ", " p "]" => lp (fun _ : ↑(evenParitySet G o)ᶜ ↦ ℂ) p
/-- Off-diagonal Laplace block `μ_1 : ℓ^p(V_-) →L[ℂ] ℓ^p(V_+)`. -/
noncomputable def laplacianMinusToPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ℓp₋[G, o, p] →L[ℂ] ℓp₊[G, o, p] :=
  lp.restrictCLM p S₊[G, o] ∘L laplacianCLM h p ∘L lp.extendCLM p S₋[G, o]
theorem laplacianMinusToPlusCLM_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : laplacianMinusToPlusCLM h p =
      lp.restrictCLM p S₊[G, o] ∘L laplacianCLM h p ∘L lp.extendCLM p S₋[G, o] := by rfl
@[simp] theorem laplacianMinusToPlusCLM_apply (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℓp₋[G, o, p]) (u : ↑S₊[G, o]) :
    laplacianMinusToPlusCLM h p f u =
      laplacianAvg G (lp.extendCLM p S₋[G, o] f) u.1 := by simp [laplacianMinusToPlusCLM_def]
/-- Off-diagonal Laplace block `μ_1 : ℓ^p(V_+) →L[ℂ] ℓ^p(V_-)`. -/
noncomputable def laplacianPlusToMinusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ℓp₊[G, o, p] →L[ℂ] ℓp₋[G, o, p] :=
  lp.restrictCLM p S₋[G, o] ∘L laplacianCLM h p ∘L lp.extendCLM p S₊[G, o]
theorem laplacianPlusToMinusCLM_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : laplacianPlusToMinusCLM h p =
      lp.restrictCLM p S₋[G, o] ∘L laplacianCLM h p ∘L lp.extendCLM p S₊[G, o] := by rfl
@[simp] theorem laplacianPlusToMinusCLM_apply (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℓp₊[G, o, p]) (u : ↑S₋[G, o]) :
    laplacianPlusToMinusCLM h p f u =
      laplacianAvg G (lp.extendCLM p S₊[G, o] f) u.1 := by simp [laplacianPlusToMinusCLM_def]
/-- Zero-extension of `laplacianPlusToMinusCLM h p f` equals `laplacianCLM h p` on `S₊`. -/
theorem extendCLM_laplacianPlusToMinusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : ℓp₊[G, o, p]) : lp.extendCLM p S₋[G, o] (laplacianPlusToMinusCLM h p f) =
      laplacianCLM h p (lp.extendCLM p S₊[G, o] f) := by
  ext v; by_cases hv : v ∈ S₊[G, o]
  · have hsum : (∑ w ∈ G.neighborFinset v, (lp.extendCLM p S₊[G, o] f) w) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ lp.extendCLM_apply_notMem p S₊[G, o] f (by
        rw [mem_evenParitySet_iff, adj_even_dist_iff h.isTree o ((mem_neighborFinset G v w).mp hw)]
        exact not_not.mpr (mem_evenParitySet_iff.mp hv))
    rw [lp.extendCLM_apply_notMem p S₋[G, o] _ (not_not.mpr hv), laplacianCLM_apply,
      laplacianAvg_def, hsum, mul_zero]
  · rw [lp.extendCLM_apply_mem _ _ _ (hv : v ∈ S₋[G, o]), laplacianPlusToMinusCLM_apply,
      laplacianCLM_apply]
/-- Zero-extension of `laplacianMinusToPlusCLM h p f` equals `laplacianCLM h p` on `S₋`. -/
theorem extendCLM_laplacianMinusToPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : ℓp₋[G, o, p]) : lp.extendCLM p S₊[G, o] (laplacianMinusToPlusCLM h p f) =
      laplacianCLM h p (lp.extendCLM p S₋[G, o] f) := by
  ext v; by_cases hv : v ∈ S₊[G, o]
  · rw [lp.extendCLM_apply_mem _ _ _ hv, laplacianMinusToPlusCLM_apply, laplacianCLM_apply]
  · have hsum : (∑ w ∈ G.neighborFinset v, (lp.extendCLM p S₋[G, o] f) w) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ lp.extendCLM_apply_notMem p S₋[G, o] f (not_not.mpr <|
        mem_evenParitySet_iff.mpr <| (adj_even_dist_iff h.isTree o
          ((mem_neighborFinset G v w).mp hw)).mpr hv)
    rw [lp.extendCLM_apply_notMem p S₊[G, o] _ hv, laplacianCLM_apply, laplacianAvg_def, hsum,
      mul_zero]
/-- Squared Laplace operator `μ_1^2|_{ℓ^p(V_+)}` on even-parity vertices. -/
noncomputable def laplacianSqPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ℓp₊[G, o, p] →L[ℂ] ℓp₊[G, o, p] :=
  laplacianMinusToPlusCLM h p ∘L laplacianPlusToMinusCLM h p
theorem laplacianSqPlusCLM_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    laplacianSqPlusCLM h p = laplacianMinusToPlusCLM h p ∘L laplacianPlusToMinusCLM h p := by rfl
@[simp] theorem laplacianSqPlusCLM_apply (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : ℓp₊[G, o, p]) (u : ↑S₊[G, o]) : laplacianSqPlusCLM h p f u =
      laplacianAvg G (laplacianAvg G (lp.extendCLM p S₊[G, o] f)) u.1 := by
  rw [laplacianSqPlusCLM_def, ContinuousLinearMap.comp_apply, laplacianMinusToPlusCLM_apply,
    extendCLM_laplacianPlusToMinusCLM, show (laplacianCLM h p (lp.extendCLM p S₊[G, o] f) :
      V → ℂ) = laplacianAvg G (lp.extendCLM p S₊[G, o] f) from funext (laplacianCLM_apply h p _)]
/-- Squared Laplace operator `μ_1^2|_{ℓ^p(V_-)}` on odd-parity vertices. -/
noncomputable def laplacianSqMinusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ℓp₋[G, o, p] →L[ℂ] ℓp₋[G, o, p] :=
  laplacianPlusToMinusCLM h p ∘L laplacianMinusToPlusCLM h p
theorem laplacianSqMinusCLM_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    laplacianSqMinusCLM h p = laplacianPlusToMinusCLM h p ∘L laplacianMinusToPlusCLM h p := by rfl
@[simp] theorem laplacianSqMinusCLM_apply (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : ℓp₋[G, o, p]) (u : ↑S₋[G, o]) : laplacianSqMinusCLM h p f u =
      laplacianAvg G (laplacianAvg G (lp.extendCLM p S₋[G, o] f)) u.1 := by
  rw [laplacianSqMinusCLM_def, ContinuousLinearMap.comp_apply, laplacianPlusToMinusCLM_apply,
    extendCLM_laplacianMinusToPlusCLM, show (laplacianCLM h p (lp.extendCLM p S₋[G, o] f) :
      V → ℂ) = laplacianAvg G (lp.extendCLM p S₋[G, o] f) from funext (laplacianCLM_apply h p _)]
/-- Step-2 sphere-averaging operator `μ_2^+ = μ_2|_{ℓ^p(V_+)}` on even-parity vertices. -/
noncomputable def halvedLaplacianPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ℓp₊[G, o, p] →L[ℂ] ℓp₊[G, o, p] :=
  lp.restrictCLM p S₊[G, o] ∘L sphereAvgCLM h 2 p ∘L lp.extendCLM p S₊[G, o]
theorem halvedLaplacianPlusCLM_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : halvedLaplacianPlusCLM h p =
      lp.restrictCLM p S₊[G, o] ∘L sphereAvgCLM h 2 p ∘L lp.extendCLM p S₊[G, o] := by rfl
@[simp] theorem halvedLaplacianPlusCLM_apply (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℓp₊[G, o, p]) (u : ↑S₊[G, o]) :
    halvedLaplacianPlusCLM h p f u =
      sphereAvg h.isTree 2 (lp.extendCLM p S₊[G, o] f) u.1 := by simp [halvedLaplacianPlusCLM_def]
/-- Step-2 sphere-averaging operator `μ_2^- = μ_2|_{ℓ^p(V_-)}` on odd-parity vertices. -/
noncomputable def halvedLaplacianMinusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ℓp₋[G, o, p] →L[ℂ] ℓp₋[G, o, p] :=
  lp.restrictCLM p S₋[G, o] ∘L sphereAvgCLM h 2 p ∘L lp.extendCLM p S₋[G, o]
theorem halvedLaplacianMinusCLM_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : halvedLaplacianMinusCLM h p =
      lp.restrictCLM p S₋[G, o] ∘L sphereAvgCLM h 2 p ∘L lp.extendCLM p S₋[G, o] := by rfl
@[simp] theorem halvedLaplacianMinusCLM_apply (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℓp₋[G, o, p]) (u : ↑S₋[G, o]) :
    halvedLaplacianMinusCLM h p f u =
      sphereAvg h.isTree 2 (lp.extendCLM p S₋[G, o] f) u.1 := by simp [halvedLaplacianMinusCLM_def]
/-- Affine operator relation `μ_1^2|_{V_+} = (q_- + 1)⁻¹ I + (q_- / (q_- + 1)) μ_2^+`. -/
theorem laplacianSqPlusCLM_eq_halvedLaplacianPlusCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : laplacianSqPlusCLM h p =
      (((qMinus + 1 : ℕ) : ℂ))⁻¹ • ContinuousLinearMap.id ℂ ℓp₊[G, o, p] +
        ((qMinus : ℂ) / ((qMinus + 1 : ℕ) : ℂ)) • halvedLaplacianPlusCLM h p := by
  ext f u; change laplacianSqPlusCLM h p f u = (((qMinus + 1 : ℕ) : ℂ))⁻¹ * f u +
    ((qMinus : ℂ) / ((qMinus + 1 : ℕ) : ℂ)) * halvedLaplacianPlusCLM h p f u
  simp [laplacianAvg_laplacianAvg h _ u.1, h.oppDegAt_of_even u.2, lp.extendCLM_apply_mem]
/-- Affine operator relation `μ_1^2|_{V_-} = (q_+ + 1)⁻¹ I + (q_+ / (q_+ + 1)) μ_2^-`. -/
theorem laplacianSqMinusCLM_eq_halvedLaplacianMinusCLM
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    laplacianSqMinusCLM h p =
      (((qPlus + 1 : ℕ) : ℂ))⁻¹ • ContinuousLinearMap.id ℂ ℓp₋[G, o, p] +
        ((qPlus : ℂ) / ((qPlus + 1 : ℕ) : ℂ)) • halvedLaplacianMinusCLM h p := by
  ext f u; change laplacianSqMinusCLM h p f u = (((qPlus + 1 : ℕ) : ℂ))⁻¹ * f u +
    ((qPlus : ℂ) / ((qPlus + 1 : ℕ) : ℂ)) * halvedLaplacianMinusCLM h p f u
  simp [laplacianAvg_laplacianAvg h _ u.1, h.oppDegAt_of_odd (Nat.not_even_iff_odd.mp u.2),
    lp.extendCLM_apply_mem]
/-- Conjugating `laplacianCLM h p` by `lp.subtypeSplitEquiv` yields `bipartiteSwapCLM`. -/
theorem conj_subtypeSplitEquiv_laplacianCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (lp.subtypeSplitEquiv p S₊[G, o]).conjContinuousAlgEquiv (laplacianCLM h p) =
      ContinuousLinearMap.bipartiteSwapCLM p
        (laplacianMinusToPlusCLM h p) (laplacianPlusToMinusCLM h p) := by
  have hsymm : ∀ w, (lp.subtypeSplitEquiv p S₊[G, o]).symm w =
      lp.extendCLM p S₊[G, o] w.fst + lp.extendCLM p S₋[G, o] w.snd := fun _ ↦ rfl
  ext u; apply (lp.subtypeSplitEquiv p S₊[G, o]).symm.injective
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.bipartiteSwapCLM_apply,
    hsymm, hsymm, map_add]; dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [extendCLM_laplacianPlusToMinusCLM, extendCLM_laplacianMinusToPlusCLM, add_comm]
/-- Bipartite block-swap spectral reduction for `spectrum ℂ (laplacianCLM h p)`. -/
theorem mem_spectrum_laplacianCLM_iff_sq (h : G.IsSemiHomogeneousTree o qPlus qMinus) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (γ : ℂ) : γ ∈ spectrum ℂ (laplacianCLM h p) ↔
      γ ^ 2 ∈ spectrum ℂ (laplacianSqPlusCLM h p) ∪ spectrum ℂ (laplacianSqMinusCLM h p) := by
  let Φ := (lp.subtypeSplitEquiv p S₊[G, o]).conjContinuousAlgEquiv.toAlgEquiv
  rw [← AlgEquiv.spectrum_eq Φ (laplacianCLM h p), show Φ (laplacianCLM h p) = _ from
      conj_subtypeSplitEquiv_laplacianCLM h p,
    ContinuousLinearMap.mem_spectrum_bipartiteSwapCLM_iff, ← laplacianSqPlusCLM_def,
    ← laplacianSqMinusCLM_def]
/-- Jacobson nonzero spectral equality between `laplacianSqPlusCLM` and `laplacianSqMinusCLM`. -/
theorem spectrum_nonzero_laplacianSqPlusCLM_eq_minus (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : spectrum ℂ (laplacianSqPlusCLM h p) \ {0} =
      spectrum ℂ (laplacianSqMinusCLM h p) \ {0} := by
  rw [laplacianSqPlusCLM_def, laplacianSqMinusCLM_def]; ext w; exact and_congr_left
    (ContinuousLinearMap.spectrum_nonzero_mul_comm _ _)
end BipartiteBlockSwap
end Papers.arxiv_2208_00910
