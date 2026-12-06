module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04549.FullColoring

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Nearly Input-Sparsity Time Spencer Coloring (`thm:main` and `eq:spencer`)

This module proves Theorem 1.1 (`thm:main`) and recovers Spencer's set-system discrepancy bound
(`eq:spencer`, Remark at `main.tex:146-148`) of `arXiv:2206.04549v1` on top of `FullColoring.lean`
and `SparseColoring.lean` under standard Lean axioms:

1. **Column $\ell_2$-norm partitioning & independent coloring (`lightCols`, `heavyL2Cols`,
   `combineCols`, `mainColoring`, `mainColoringAlg`)**: handles $n < N_{\mathrm{fc}}$,
   $m > n^2$, and $m < n / (\log n)^2$ via `sparseColoring`, and for
   $n / (\log n)^2 \le m \le n^2$ splits the columns into
   $C_{\mathrm{Light}} = \{j \mid \|A_{\cdot, j}\|_2 \le \sqrt{n}/\log n\}$ (colored via
   `sparseColoring`) and $C_{\mathrm{Heavy}} = [n] \setminus C_{\mathrm{Light}}$ (colored
   independently via `fullColoring`).
2. **Input-sparsity operation budget (`mainColoringOps`, `mainColoringAlg_maxOps_le`,
   `mainColoringOps_le`)**: proves $|C_{\mathrm{Heavy}}|^2 \le \mathrm{nnz}(A) (\log n)^2$,
   linking `mainColoringAlg.maxOps ≤ mainColoringOps` and bounding `mainColoringOps A` by
   $\tilde{O}(\mathrm{nnz}(A) + n)$ uniformly over all dimensions when $\|A\|_{1 \to \infty} \le 1$.
3. **Theorem 1.1 and Set-System Recovery (`mainColoring_spec`, `mainColoring_spec_with_ops`,
   `setSystemMatrix`, `mainColoring_setSystem_spec`, `spencer_set_system`)**: combines the product
   measure guarantees to obtain probability $\ge 1/2$ and discrepancy
   $O(\sqrt{n \log(m/n + 2)})$, instantiating the set-system specialization and non-vacuity
   witnesses on `witnessMatrix` and `witnessSetSystem`.

## Main declarations

- `Papers.arxiv_2206_04549.lightCols`, `Papers.arxiv_2206_04549.heavyL2Cols`,
  `Papers.arxiv_2206_04549.combineCols`: light/heavy column $\ell_2$ partition and gluing.
- `Papers.arxiv_2206_04549.mainColoring`, `Papers.arxiv_2206_04549.mainColoringAlg`,
  `Papers.arxiv_2206_04549.instIsProbabilityMeasureMainColoring`: randomized Spencer coloring
  distribution, `MeasRandAlg` wrapper, and probability instance.
- `Papers.arxiv_2206_04549.mainColoringOps`,
  `Papers.arxiv_2206_04549.mainColoringAlg_maxOps_le`,
  `Papers.arxiv_2206_04549.mainColoringOps_le`: $\tilde{O}(\mathrm{nnz}(A) + n)$ budget.
- `Papers.arxiv_2206_04549.mainColoring_spec`,
  `Papers.arxiv_2206_04549.mainColoring_spec_with_ops`: Theorem 1.1 (`thm:main`).
- `Papers.arxiv_2206_04549.setSystemMatrix`,
  `Papers.arxiv_2206_04549.mainColoring_setSystem_spec`,
  `Papers.arxiv_2206_04549.spencer_set_system`: set-system specialization (`eq:spencer`).
- `Papers.arxiv_2206_04549.mainColoring_witnessMatrix_spec`,
  `Papers.arxiv_2206_04549.spencer_setSystem_witness_spec`: concrete non-vacuity witnesses.

## Source correspondence

`arXiv:2206.04549v1` (`main.tex`):
Theorem 1.1 (`thm:main`, lines 143--145, proof in Appendix A at lines 726--741),
Equation (1) (`eq:spencer`, lines 131--135), and Remark (lines 146--148).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Column Partitioning, Algorithm, and $\tilde{O}(\mathrm{nnz}(A) + n)$ Budget -/

section MainColoringAlgorithm

/-- Light columns $C_{\mathrm{Light}} = \{j \in \mathrm{Fin}\,n \mid \|A_{\cdot, j}\|_2 \le
\sqrt{n} / \log n\}$. -/
noncomputable def lightCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ colL2Norm A j ≤ √(n : ℝ) / Real.log (n : ℝ)

lemma lightCols_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    lightCols A =
      Finset.univ.filter fun j : Fin n ↦ colL2Norm A j ≤ √(n : ℝ) / Real.log (n : ℝ) := by
  rfl

lemma mem_lightCols_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    j ∈ lightCols A ↔ colL2Norm A j ≤ √(n : ℝ) / Real.log (n : ℝ) := by
  rw [lightCols_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ j)

/-- Heavy $\ell_2$-norm columns $C_{\mathrm{Heavy}} = \mathrm{Fin}\,n \setminus
C_{\mathrm{Light}}$. -/
noncomputable def heavyL2Cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Finset (Fin n) :=
  Finset.univ \ lightCols A

lemma heavyL2Cols_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    heavyL2Cols A = Finset.univ \ lightCols A := by rfl

lemma mem_heavyL2Cols_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    j ∈ heavyL2Cols A ↔ √(n : ℝ) / Real.log (n : ℝ) < colL2Norm A j := by
  rw [heavyL2Cols_def, Finset.mem_sdiff, mem_lightCols_iff]
  exact ⟨fun h ↦ lt_of_not_ge h.2, fun h ↦ ⟨Finset.mem_univ j, not_le_of_gt h⟩⟩

/-- Combines assignments on `L` and `H` (defaulting outside `L ∪ H` to `0`) into a vector on
`Fin n`. -/
noncomputable def combineCols {n : ℕ} (L H : Finset (Fin n))
    (vL : Fin L.card → ℝ) (vH : Fin H.card → ℝ) : Fin n → ℝ :=
  fun j ↦
    if hj : j ∈ L then vL ((L.orderIsoOfFin rfl).symm ⟨j, hj⟩)
    else if hjH : j ∈ H then vH ((H.orderIsoOfFin rfl).symm ⟨j, hjH⟩)
    else 0

lemma combineCols_def {n : ℕ} (L H : Finset (Fin n))
    (vL : Fin L.card → ℝ) (vH : Fin H.card → ℝ) :
    combineCols L H vL vH = fun j ↦
      if hj : j ∈ L then vL ((L.orderIsoOfFin rfl).symm ⟨j, hj⟩)
      else if hjH : j ∈ H then vH ((H.orderIsoOfFin rfl).symm ⟨j, hjH⟩)
      else 0 := by
  rfl

private lemma combineCols_pos {n : ℕ} (L H : Finset (Fin n))
    (vL : Fin L.card → ℝ) (vH : Fin H.card → ℝ) {j : Fin n} (hj : j ∈ L) :
    combineCols L H vL vH j = vL ((L.orderIsoOfFin rfl).symm ⟨j, hj⟩) := by
  dsimp [combineCols]; split_ifs; rfl

private lemma combineCols_neg {n : ℕ} (L H : Finset (Fin n))
    (vL : Fin L.card → ℝ) (vH : Fin H.card → ℝ) {j : Fin n} (hj : j ∉ L) (hjH : j ∈ H) :
    combineCols L H vL vH j = vH ((H.orderIsoOfFin rfl).symm ⟨j, hjH⟩) := by
  dsimp [combineCols]; split_ifs; rfl

private lemma combineCols_zero {n : ℕ} (L H : Finset (Fin n))
    (vL : Fin L.card → ℝ) (vH : Fin H.card → ℝ) {j : Fin n} (hj : j ∉ L) (hjH : j ∉ H) :
    combineCols L H vL vH j = 0 := by
  dsimp [combineCols]; split_ifs; rfl

private lemma isSignVector_combineCols {n : ℕ} (L : Finset (Fin n)) {H : Finset (Fin n)}
    (hH : H = Finset.univ \ L) {vL : Fin L.card → ℝ} {vH : Fin H.card → ℝ}
    (hvL : Discrepancy.IsSignVector vL) (hvH : Discrepancy.IsSignVector vH) :
    Discrepancy.IsSignVector (combineCols L H vL vH) := fun j ↦ by
  by_cases hj : j ∈ L
  · rw [combineCols_pos L H vL vH hj]; exact hvL _
  · have hjH : j ∈ H := by rw [hH]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    rw [combineCols_neg L H vL vH hj hjH]; exact hvH _

private lemma matVec_combineCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Finset (Fin n)) {H : Finset (Fin n)} (hH : H = Finset.univ \ L)
    (vL : Fin L.card → ℝ) (vH : Fin H.card → ℝ) :
    matVec A (combineCols L H vL vH) =
      matVec (colRestrict A L) vL + matVec (colRestrict A H) vH := by
  ext i
  rw [Pi.add_apply, matVec_apply, matVec_apply, matVec_apply]
  let f : Fin n → ℝ := fun j ↦ A i j * combineCols L H vL vH j
  have hsplit : ∑ j : Fin n, f j = (∑ j ∈ L, f j) + ∑ j ∈ H, f j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ∈ L)]
    congr 1
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [← Finset.sdiff_eq_filter, hH]
  have hL : ∑ j ∈ L, f j = ∑ k : Fin L.card, colRestrict A L i k * vL k := by
    rw [← Finset.sum_coe_sort L f,
      ← Equiv.sum_comp (L.orderIsoOfFin rfl).toEquiv (fun x : L ↦ f x.1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoe : (L.orderIsoOfFin rfl k : Fin n) = L.orderEmbOfFin rfl k :=
      L.coe_orderIsoOfFin_apply rfl k
    have hk_mem : L.orderEmbOfFin rfl k ∈ L := L.orderEmbOfFin_mem rfl k
    have hsub : (⟨L.orderEmbOfFin rfl k, hk_mem⟩ : L) = L.orderIsoOfFin rfl k :=
      Subtype.ext hcoe.symm
    change A i (L.orderIsoOfFin rfl k : Fin n) *
        combineCols L H vL vH (L.orderIsoOfFin rfl k : Fin n) =
      colRestrict A L i k * vL k
    rw [hcoe, combineCols_pos L H vL vH hk_mem, hsub, OrderIso.symm_apply_apply, colRestrict_apply]
  have hHsum : ∑ j ∈ H, f j = ∑ k : Fin H.card, colRestrict A H i k * vH k := by
    rw [← Finset.sum_coe_sort H f,
      ← Equiv.sum_comp (H.orderIsoOfFin rfl).toEquiv (fun x : H ↦ f x.1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoe : (H.orderIsoOfFin rfl k : Fin n) = H.orderEmbOfFin rfl k :=
      H.coe_orderIsoOfFin_apply rfl k
    have hk_mem : H.orderEmbOfFin rfl k ∈ H := H.orderEmbOfFin_mem rfl k
    have hk_not : H.orderEmbOfFin rfl k ∉ L :=
      (Finset.mem_sdiff.mp ((Finset.ext_iff.mp hH _).mp hk_mem)).2
    have hsub : (⟨H.orderEmbOfFin rfl k, hk_mem⟩ : H) = H.orderIsoOfFin rfl k :=
      Subtype.ext hcoe.symm
    change A i (H.orderIsoOfFin rfl k : Fin n) *
        combineCols L H vL vH (H.orderIsoOfFin rfl k : Fin n) =
      colRestrict A H i k * vH k
    rw [hcoe, combineCols_neg L H vL vH hk_not hk_mem, hsub, OrderIso.symm_apply_apply,
      colRestrict_apply]
  exact hsplit.trans (congrArg₂ (· + ·) hL hHsum)

private lemma measurable_combineCols {n : ℕ} (L H : Finset (Fin n)) :
    Measurable fun p : (Fin L.card → ℝ) × (Fin H.card → ℝ) ↦ combineCols L H p.1 p.2 := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j ∈ L
  · simp_rw [combineCols_pos L H _ _ hj]
    exact (measurable_pi_apply _).comp measurable_fst
  · by_cases hjH : j ∈ H
    · simp_rw [combineCols_neg L H _ _ hj hjH]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp_rw [combineCols_zero L H _ _ hj hjH]
      exact measurable_const

/-- **Main coloring distribution for Theorem 1.1 (`thm:main`)**:
- When $n < N_{\mathrm{fc}}$, returns $\delta_{\mathbf{1}}$.
- When $m > n^2$, samples uniformly from $\{\pm 1\}^n$.
- When $m < n / (\log n)^2$, runs `sparseColoring A`.
- Otherwise, independently colors `lightCols A` via `sparseColoring` and `heavyL2Cols A` via
  `fullColoring` and combines their columns (`combineCols`). -/
noncomputable def mainColoring {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Measure (Fin n → ℝ) :=
  if fcThreshold ≤ n then
    if n ^ 2 < m then
      (RandAlg.uniformSignVec n).dist.toMeasure
    else if (m : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 then
      (sparseColoring A).dist.toMeasure
    else
      let L := lightCols A
      let H := heavyL2Cols A
      (((sparseColoring (colRestrict A L)).dist.toMeasure).prod
        (fullColoring (colRestrict A H))).map (fun p ↦ combineCols L H p.1 p.2)
  else
    Measure.dirac (fun _ ↦ 1)

lemma mainColoring_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    mainColoring A =
      if fcThreshold ≤ n then
        if n ^ 2 < m then
          (RandAlg.uniformSignVec n).dist.toMeasure
        else if (m : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 then
          (sparseColoring A).dist.toMeasure
        else
          let L := lightCols A
          let H := heavyL2Cols A
          (((sparseColoring (colRestrict A L)).dist.toMeasure).prod
            (fullColoring (colRestrict A H))).map (fun p ↦ combineCols L H p.1 p.2)
      else
        Measure.dirac (fun _ ↦ 1) := by rfl

/-- `mainColoring A` is always a Borel probability measure on $\mathrm{Fin}\,n \to \mathbb{R}$. -/
instance instIsProbabilityMeasureMainColoring {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsProbabilityMeasure (mainColoring A) := by
  rw [mainColoring_def]
  split_ifs
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance

/-- Worst-case arithmetic operation budget for `mainColoring A`. -/
noncomputable def mainColoringOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  if fcThreshold ≤ n then
    if n ^ 2 < m then
      2 * n
    else if (m : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 then
      7 * matrixNnz A + 4 * n
    else
      let L := lightCols A
      let H := heavyL2Cols A
      (7 * matrixNnz (colRestrict A L) + 4 * L.card) +
        fullColoringOps m H.card (matrixNnz (colRestrict A H)) +
        (4 * matrixNnz A + 5 * n)
  else
    n + 1

lemma mainColoringOps_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    mainColoringOps A =
      if fcThreshold ≤ n then
        if n ^ 2 < m then
          2 * n
        else if (m : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 then
          7 * matrixNnz A + 4 * n
        else
          let L := lightCols A
          let H := heavyL2Cols A
          (7 * matrixNnz (colRestrict A L) + 4 * L.card) +
            fullColoringOps m H.card (matrixNnz (colRestrict A H)) +
            (4 * matrixNnz A + 5 * n)
      else
        n + 1 := by rfl

private lemma measurable_uncurry_combineCols {n : ℕ} (L H : Finset (Fin n)) :
    Measurable (Function.uncurry (combineCols L H)) :=
  measurable_combineCols L H

/-- `MeasRandAlg` packaging `mainColoring A` with its verified operation budget. -/
noncomputable def mainColoringAlg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    MeasRandAlg (Fin n → ℝ) :=
  if fcThreshold ≤ n then
    if n ^ 2 < m then
      MeasRandAlg.ofRandAlg (RandAlg.uniformSignVec n)
    else if (m : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2 then
      MeasRandAlg.ofRandAlg (sparseColoring A)
    else
      let L := lightCols A
      let H := heavyL2Cols A
      (MeasRandAlg.ofRandAlg (sparseColoring (colRestrict A L))).prodMap
        (fullColoringAlg (colRestrict A H)) (combineCols L H)
        (measurable_uncurry_combineCols L H) (4 * matrixNnz A + 5 * n)
  else
    MeasRandAlg.dirac (fun _ ↦ 1) (n + 1)

@[simp] lemma mainColoringAlg_dist {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (mainColoringAlg A).dist = mainColoring A := by
  rw [mainColoringAlg, mainColoring_def]
  split_ifs
  · rfl
  · rfl
  · dsimp only
    rw [MeasRandAlg.prodMap_dist, MeasRandAlg.ofRandAlg_dist, fullColoringAlg_dist]
    rfl
  · rfl

/-- Worst-case operation count of `mainColoringAlg A` is bounded by `mainColoringOps A`. -/
theorem mainColoringAlg_maxOps_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (mainColoringAlg A).maxOps ≤ mainColoringOps A := by
  rw [mainColoringAlg, mainColoringOps_def]
  split_ifs
  · simp
  · simpa using sparseColoring_maxOps_le A
  · dsimp only
    rw [MeasRandAlg.prodMap_maxOps, MeasRandAlg.ofRandAlg_maxOps]
    have hL := sparseColoring_maxOps_le (colRestrict A (lightCols A))
    have hH := fullColoringAlg_maxOps_le (colRestrict A (heavyL2Cols A))
    exact Nat.add_le_add_right (Nat.add_le_add hL hH) _
  · simp

private lemma nat_log_le_log2_add_two (n : ℕ) :
    Real.log (n : ℝ) ≤ (Nat.log2 (n + 2) + 2 : ℕ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log2 n + 1) := by
      exact_mod_cast Nat.lt_log2_self (n := n)
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log2 n + 1)) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hlt.le
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith only [Real.exp_one_gt_d9])
    have h2 : ((Nat.log2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ (Nat.log2 n + 1 : ℕ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2
    have h3 : Nat.log2 n ≤ Nat.log2 (n + 2) :=
      (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le hn0).trans (by omega))
    push_cast at h1 h2 ⊢
    have h3r : (Nat.log2 n : ℝ) ≤ (Nat.log2 (n + 2) : ℝ) := by exact_mod_cast h3
    linarith only [h1, h2, h3r]

private lemma card_heavyL2Cols_sq_le {m n : ℕ} (hn : fcThreshold ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : maxEntryNorm A ≤ 1) :
    (heavyL2Cols A).card ^ 2 ≤ matrixNnz A * (Nat.log2 (n + 2) + 2) ^ 2 := by
  let H := heavyL2Cols A
  obtain ⟨_, hn100, hlog100, _, _⟩ := fcThreshold_properties hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog100]
  have hcol_lb : ∀ j ∈ H, (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (colNnz A j : ℝ) := by
    intro j hj
    have hj_lt : √(n : ℝ) / Real.log (n : ℝ) < colL2Norm A j := (mem_heavyL2Cols_iff A j).mp hj
    have hj_ub : colL2Norm A j ≤ √(colNnz A j : ℝ) := by
      calc colL2Norm A j ≤ √(colNnz A j : ℝ) * maxEntryNorm A := colL2Norm_le_sqrt_colNnz_mul A j
        _ ≤ √(colNnz A j : ℝ) * 1 := mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _)
        _ = √(colNnz A j : ℝ) := mul_one _
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ √(n : ℝ) / Real.log (n : ℝ))
      (hj_lt.le.trans hj_ub) 2
    rw [div_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    exact hsq
  have hsum_nnz : (H.card : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (matrixNnz A : ℝ) := by
    calc (H.card : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)
        = ∑ _j ∈ H, ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ H, (colNnz A j : ℝ) := Finset.sum_le_sum hcol_lb
      _ ≤ ∑ j : Fin n, (colNnz A j : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      _ = (matrixNnz A : ℝ) := by rw [matrixNnz_def, Nat.cast_sum]
  have hmul_log : (H.card : ℝ) * (n : ℝ) ≤ (matrixNnz A : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hsum_nnz (sq_nonneg (Real.log (n : ℝ)))
    have heq : (H.card : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (Real.log (n : ℝ)) ^ 2 =
        (H.card : ℝ) * (n : ℝ) := by
      field_simp [hlog_pos.ne']
    rwa [heq] at h
  have hH_le_n : (H.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ H).trans_eq (Fintype.card_fin n)
  have hH_sq : (H.card : ℝ) ^ 2 ≤ (H.card : ℝ) * (n : ℝ) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hH_le_n (Nat.cast_nonneg _)
  have hlog_Q : (Real.log (n : ℝ)) ^ 2 ≤ ((Nat.log2 (n + 2) : ℝ) + 2) ^ 2 := by
    have h := nat_log_le_log2_add_two n
    push_cast at h
    exact pow_le_pow_left₀ hlog_pos.le h 2
  have htot :
      ((H.card ^ 2 : ℕ) : ℝ) ≤ ((matrixNnz A * (Nat.log2 (n + 2) + 2) ^ 2 : ℕ) : ℝ) := by
    push_cast
    calc (H.card : ℝ) ^ 2 ≤ (H.card : ℝ) * (n : ℝ) := hH_sq
      _ ≤ (matrixNnz A : ℝ) * (Real.log (n : ℝ)) ^ 2 := hmul_log
      _ ≤ (matrixNnz A : ℝ) * ((Nat.log2 (n + 2) : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_Q (Nat.cast_nonneg _)
  exact_mod_cast htot

/-- Nearly input-sparsity operation-count bound for `mainColoring`:
$\tilde{O}(\mathrm{nnz}(A) + n)$ across all dimensions $m, n \in \mathbb{N}$ when
$\|A\|_{1 \to \infty} \le 1$. -/
theorem mainColoringOps_le :
    ∃ K_main : ℕ, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      maxEntryNorm A ≤ 1 →
      mainColoringOps A ≤ K_main * (matrixNnz A + n + 1) * (Nat.log2 (n + 2) + 2) ^ 32 := by
  obtain ⟨K_fc, hK_fc⟩ := fullColoringOps_le
  refine ⟨2 * K_fc + 20, fun {m n} A hA ↦ ?_⟩
  let Q : ℕ := Nat.log2 (n + 2) + 2
  have hQ1 : 1 ≤ Q := by dsimp [Q]; omega
  have hQ32 : 1 ≤ Q ^ 32 := Nat.one_le_pow 32 Q hQ1
  rw [mainColoringOps_def]
  split_ifs with hn hm_hi hm_lo
  · have h1 : 2 * n ≤ (2 * K_fc + 20) * (matrixNnz A + n + 1) := by nlinarith only
    exact h1.trans (Nat.le_mul_of_pos_right _ hQ32)
  · have h1 : 7 * matrixNnz A + 4 * n ≤ (2 * K_fc + 20) * (matrixNnz A + n + 1) := by nlinarith only
    exact h1.trans (Nat.le_mul_of_pos_right _ hQ32)
  · let L := lightCols A
    let H := heavyL2Cols A
    have hL_nnz : matrixNnz (colRestrict A L) ≤ matrixNnz A := matrixNnz_colRestrict_le A L
    have hH_nnz : matrixNnz (colRestrict A H) ≤ matrixNnz A := matrixNnz_colRestrict_le A H
    have hL_card : L.card ≤ n := (Finset.card_le_univ L).trans_eq (Fintype.card_fin n)
    have hH_card : H.card ≤ n := (Finset.card_le_univ H).trans_eq (Fintype.card_fin n)
    have hH_sq : H.card ^ 2 ≤ matrixNnz A * Q ^ 2 := card_heavyL2Cols_sq_le hn hA
    have hQH_le : Nat.log2 (H.card + 2) + 2 ≤ Q := by
      have hlog : Nat.log2 (H.card + 2) ≤ Nat.log2 (n + 2) :=
        (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))
      dsimp [Q]; omega
    have hQH30 : (Nat.log2 (H.card + 2) + 2) ^ 30 ≤ Q ^ 30 := Nat.pow_le_pow_left hQH_le 30
    have hbase : matrixNnz (colRestrict A H) + H.card ^ 2 + 1 ≤
        2 * (matrixNnz A + n + 1) * Q ^ 2 := by
      have h1 : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q hQ1
      have h2 : matrixNnz A ≤ matrixNnz A * Q ^ 2 := Nat.le_mul_of_pos_right _ h1
      calc matrixNnz (colRestrict A H) + H.card ^ 2 + 1
          ≤ matrixNnz A + matrixNnz A * Q ^ 2 + 1 := by omega
        _ ≤ matrixNnz A * Q ^ 2 + matrixNnz A * Q ^ 2 + Q ^ 2 := by omega
        _ = (2 * matrixNnz A + 1) * Q ^ 2 := by ring
        _ ≤ 2 * (matrixNnz A + n + 1) * Q ^ 2 := by
            refine Nat.mul_le_mul_right _ ?_; omega
    have hfc : fullColoringOps m H.card (matrixNnz (colRestrict A H)) ≤
        (2 * K_fc) * (matrixNnz A + n + 1) * Q ^ 32 := by
      have hfc0 := hK_fc m H.card (matrixNnz (colRestrict A H))
      calc fullColoringOps m H.card (matrixNnz (colRestrict A H))
          ≤ K_fc * (matrixNnz (colRestrict A H) + H.card ^ 2 + 1) *
              (Nat.log2 (H.card + 2) + 2) ^ 30 := hfc0
        _ ≤ K_fc * (2 * (matrixNnz A + n + 1) * Q ^ 2) * Q ^ 30 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left K_fc hbase) hQH30
        _ = (2 * K_fc) * (matrixNnz A + n + 1) * (Q ^ 2 * Q ^ 30) := by ring
        _ = (2 * K_fc) * (matrixNnz A + n + 1) * Q ^ 32 := by
            rw [show Q ^ 2 * Q ^ 30 = Q ^ 32 by ring]
    have hrem : (7 * matrixNnz (colRestrict A L) + 4 * L.card) + (4 * matrixNnz A + 5 * n) ≤
        20 * (matrixNnz A + n + 1) * Q ^ 32 := by
      have h1 : (7 * matrixNnz (colRestrict A L) + 4 * L.card) + (4 * matrixNnz A + 5 * n) ≤
          20 * (matrixNnz A + n + 1) := by omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hQ32)
    calc (7 * matrixNnz (colRestrict A L) + 4 * L.card) +
          fullColoringOps m H.card (matrixNnz (colRestrict A H)) +
          (4 * matrixNnz A + 5 * n)
        = fullColoringOps m H.card (matrixNnz (colRestrict A H)) +
            ((7 * matrixNnz (colRestrict A L) + 4 * L.card) + (4 * matrixNnz A + 5 * n)) := by
          omega
      _ ≤ (2 * K_fc) * (matrixNnz A + n + 1) * Q ^ 32 +
            20 * (matrixNnz A + n + 1) * Q ^ 32 := Nat.add_le_add hfc hrem
      _ = (2 * K_fc + 20) * (matrixNnz A + n + 1) * Q ^ 32 := by ring
  · have h1 : n + 1 ≤ (2 * K_fc + 20) * (matrixNnz A + n + 1) := by nlinarith only
    exact h1.trans (Nat.le_mul_of_pos_right _ hQ32)

end MainColoringAlgorithm

/-! ### Section 2: Theorem 1.1 (`thm:main`) -/

section MainColoringTheorem

private lemma half_le_log_two_plus_div (m n : ℕ) :
    (1 / 2 : ℝ) < Real.log ((m : ℝ) / (n : ℝ) + 2) := by
  have h12 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith only [Real.exp_pos (1 / 2 : ℝ), hsq]
    exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp
  exact h12.trans_le (Real.log_le_log zero_lt_two
    (by linarith only [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]))

private lemma uniformSignVec_main_branch {m n : ℕ} (hn : fcThreshold ≤ n) (hm_hi : n ^ 2 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : maxEntryNorm A ≤ 1)
    {C : ℝ} (hC : 16 ≤ C) :
    (1 / 2 : ℝ) ≤ ((RandAlg.uniformSignVec n).dist.toMeasure).real
      {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
        vecLinfNorm (matVec A v) ≤ C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  obtain ⟨_, hn100, _, _, _⟩ := fcThreshold_properties hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hC_pos : 0 < C := by linarith only [hC]
  have hrad_nn : 0 ≤ C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
    have hlog := half_le_log_two_plus_div m n
    positivity
  rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (measurableSet_fullColoringTarget A C hC_pos.le)]
  change (1 / 2 : ℝ) ≤ (RandAlg.uniformSignVec n).prob
    (fun v ↦ Discrepancy.IsSignVector v ∧
      vecLinfNorm (matVec A v) ≤ C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))
  have hrow : ∀ i : Fin m, rowL2NormSq A i ≤ (n : ℝ) := fun i ↦ by
    rw [rowL2NormSq_apply]
    calc ∑ j : Fin n, (A i j) ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            ((abs_apply_le_maxEntryNorm A i j).trans hA) 2
      _ = (n : ℝ) := by simp
  have hhoeff := prob_uniformSignVec_matVec_gt_le A hrow hrad_nn
  set r : ℝ := (m : ℝ) / (n : ℝ) + 2
  have hm_r : (n : ℝ) ^ 2 < (m : ℝ) := by exact_mod_cast hm_hi
  have hn_lt_div : (n : ℝ) < (m : ℝ) / (n : ℝ) :=
    (lt_div_iff₀ hn_pos).mpr (by nlinarith only [hm_r])
  have hn_lt_r : (n : ℝ) < r := by dsimp [r]; linarith only [hn_lt_div]
  have hr_ge : (102 : ℝ) ≤ r := by
    have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    dsimp [r]; linarith only [this, hn_lt_div]
  have hr_pos : 0 < r := by linarith only [hr_ge]
  have hlog_r_pos : 0 < Real.log r := Real.log_pos (by linarith only [hr_ge])
  have hsq_eq : (C * √((n : ℝ) * Real.log r)) ^ 2 / (2 * (n : ℝ)) =
      (C ^ 2 / 2) * Real.log r := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']
  have hcp2 : (128 : ℝ) ≤ C ^ 2 / 2 := by nlinarith only [hC]
  have hexp_le : Real.exp (-((C ^ 2 / 2) * Real.log r)) ≤ r ^ (-128 : ℝ) := by
    calc Real.exp (-((C ^ 2 / 2) * Real.log r))
        ≤ Real.exp (-(128 * Real.log r)) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcp2 hlog_r_pos.le))
      _ = r ^ (-128 : ℝ) := by rw [Real.rpow_def_of_pos hr_pos]; congr 1; ring
  have hm_le_r2 : (m : ℝ) ≤ (n : ℝ) * r := by
    have h1 : (m : ℝ) / (n : ℝ) ≤ r := by dsimp [r]; linarith only
    exact (div_le_iff₀ hn_pos).mp h1 |>.trans_eq (mul_comm _ _)
  have hm_le_rsq : (m : ℝ) ≤ r ^ 2 := by nlinarith only [hm_le_r2, hn_lt_r]
  have hr126 : (200 : ℝ) ≤ r ^ (126 : ℕ) :=
    (by norm_num : (200 : ℝ) ≤ 102 ^ 126).trans (pow_le_pow_left₀ (by norm_num) hr_ge 126)
  have hcomb : (m : ℝ) * r ^ (-128 : ℝ) ≤ (r ^ (126 : ℕ))⁻¹ := by
    calc (m : ℝ) * r ^ (-128 : ℝ)
        ≤ r ^ 2 * r ^ (-128 : ℝ) := mul_le_mul_of_nonneg_right hm_le_rsq (by positivity)
      _ = r ^ ((2 : ℕ) : ℝ) * r ^ (-128 : ℝ) := by rw [Real.rpow_natCast]
      _ = r ^ ((2 : ℝ) + -128) := (Real.rpow_add hr_pos _ _).symm
      _ = r ^ (-(126 : ℕ) : ℝ) := by norm_num
      _ = (r ^ (126 : ℕ))⁻¹ := by rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
  have htail : 2 * (m : ℝ) * Real.exp
      (-(C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))) ^ 2 / (2 * (n : ℝ))) ≤
      1 / 100 := by
    have hneg : -(C * √((n : ℝ) * Real.log r)) ^ 2 / (2 * (n : ℝ)) =
        -((C ^ 2 / 2) * Real.log r) := by
      rw [neg_div, hsq_eq]
    change 2 * (m : ℝ) * Real.exp (-(C * √((n : ℝ) * Real.log r)) ^ 2 / (2 * (n : ℝ))) ≤
      1 / 100
    rw [hneg]
    have hm_rpow : (m : ℝ) * Real.exp (-((C ^ 2 / 2) * Real.log r)) ≤
        (m : ℝ) * r ^ (-128 : ℝ) :=
      mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg m)
    have hinv200 : (r ^ (126 : ℕ))⁻¹ ≤ 1 / 200 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hr126
    calc 2 * (m : ℝ) * Real.exp (-((C ^ 2 / 2) * Real.log r))
        = 2 * ((m : ℝ) * Real.exp (-((C ^ 2 / 2) * Real.log r))) := by ring
      _ ≤ 2 * ((m : ℝ) * r ^ (-128 : ℝ)) := by linarith only [hm_rpow]
      _ ≤ 2 * (r ^ (126 : ℕ))⁻¹ := by linarith only [hcomb]
      _ ≤ 2 * (1 / 200 : ℝ) := by linarith only [hinv200]
      _ = 1 / 100 := by norm_num
  have hbad : (RandAlg.uniformSignVec n).prob (fun v ↦ ¬ (Discrepancy.IsSignVector v ∧
      vecLinfNorm (matVec A v) ≤ C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))) ≤
      (RandAlg.uniformSignVec n).prob (fun v ↦ ¬ Discrepancy.IsSignVector v) +
      (RandAlg.uniformSignVec n).prob (fun v ↦ ∃ i : Fin m,
        C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) ≤ |matVec A v i|) := by
    calc _ ≤ (RandAlg.uniformSignVec n).prob (fun v ↦ ¬ Discrepancy.IsSignVector v ∨
            ∃ i : Fin m,
              C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) ≤ |matVec A v i|) := by
          refine (RandAlg.uniformSignVec n).prob_mono fun v hv ↦ ?_
          by_contra hnot
          push Not at hnot
          apply hv
          refine ⟨hnot.1, ?_⟩
          rw [vecLinfNorm_le_iff _ hrad_nn]
          intro i; exact (hnot.2 i).le
      _ ≤ _ + _ := (RandAlg.uniformSignVec n).prob_union_le _ _
  have hsign0 : (RandAlg.uniformSignVec n).prob (fun v ↦ ¬ Discrepancy.IsSignVector v) = 0 := by
    rw [RandAlg.prob_compl, RandAlg.prob_uniformSignVec_isSignVector, sub_self]
  rw [RandAlg.prob_compl] at hbad
  linarith only [hbad, hsign0, hhoeff, htail]

private lemma sparseColoring_main_branch {m n : ℕ} (hn : fcThreshold ≤ n)
    (hm_lo : (m : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : maxEntryNorm A ≤ 1)
    {C : ℝ} (hC : 24 ≤ C) :
    (1 / 2 : ℝ) ≤ ((sparseColoring A).dist.toMeasure).real
      {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
        vecLinfNorm (matVec A v) ≤ C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  obtain ⟨_, hn100, hlog100, _, _⟩ := fcThreshold_properties hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog100]
  have hC_pos : 0 < C := by linarith only [hC]
  rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (measurableSet_fullColoringTarget A C hC_pos.le)]
  change (1 / 2 : ℝ) ≤ (sparseColoring A).prob
    (fun v ↦ Discrepancy.IsSignVector v ∧
      vecLinfNorm (matVec A v) ≤ C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))
  have hsp := sparseColoring_prob_spec A
  refine (by norm_num : (1 / 2 : ℝ) ≤ 99 / 100).trans
    (hsp.trans (RandAlg.prob_mono _ fun v ⟨hv_sign, hv_disc⟩ ↦ ⟨hv_sign, hv_disc.trans ?_⟩))
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog100]
    have h2 : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := div_le_self hn_pos.le h1
    linarith only [hm_lo, h2]
  have hcol_le : maxColL2Norm A ≤ √(n : ℝ) / Real.log (n : ℝ) := by
    have h1 := maxColL2Norm_le_sqrt_mul_maxEntryNorm A
    have h2 : √(m : ℝ) * maxEntryNorm A ≤ √(m : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg (m : ℝ))
    have h3 : √(m : ℝ) ≤ √((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hm_lo.le
    have h4 : √((n : ℝ) / (Real.log (n : ℝ)) ^ 2) = √(n : ℝ) / Real.log (n : ℝ) := by
      rw [Real.sqrt_div hn_pos.le, Real.sqrt_sq hlog_pos.le]
    exact h1.trans (h2.trans (h3.trans_eq h4))
  have h400_le : 400 * (n : ℝ) + 4 ≤ (n : ℝ) ^ 3 := by
    have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have hsq : (10000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r]
    have hcube : 10000 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn_r, hsq]
    linarith only [hn_r, hcube]
  have hlog4m : Real.log (400 * (m : ℝ) + 4) ≤ 3 * Real.log (n : ℝ) := by
    calc Real.log (400 * (m : ℝ) + 4)
        ≤ Real.log (400 * (n : ℝ) + 4) :=
          Real.log_le_log (by positivity) (by linarith only [hm_le_n])
      _ ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log (by positivity) h400_le
      _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog4n : Real.log (400 * (n : ℝ) + 4) ≤ 3 * Real.log (n : ℝ) := by
    calc Real.log (400 * (n : ℝ) + 4)
        ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log (by positivity) h400_le
      _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog4n_nn : 0 ≤ Real.log (400 * (n : ℝ) + 4) :=
    Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ 400 * (n : ℝ) by positivity])
  have hsqrt_logs : √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4)) ≤
      3 * Real.log (n : ℝ) := by
    have hprod : Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4) ≤
        (3 * Real.log (n : ℝ)) ^ 2 :=
      (mul_le_mul hlog4m hlog4n hlog4n_nn (by positivity)).trans_eq (by ring)
    calc √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4))
        ≤ √((3 * Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = 3 * Real.log (n : ℝ) := Real.sqrt_sq (by positivity)
  have h12 : 4 * maxColL2Norm A * √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4)) ≤
      12 * √(n : ℝ) := by
    calc 4 * maxColL2Norm A * √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4))
        ≤ 4 * (√(n : ℝ) / Real.log (n : ℝ)) * (3 * Real.log (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcol_le (by norm_num)) hsqrt_logs
            (Real.sqrt_nonneg _) (by positivity)
      _ = 12 * √(n : ℝ) := by field_simp [hlog_pos.ne']; ring
  have hlog_mn_ge := half_le_log_two_plus_div m n
  have hsq_rad : (1 / 2 : ℝ) ≤ √(Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith only [hlog_mn_ge])
  calc 4 * maxColL2Norm A * √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (n : ℝ) + 4))
      ≤ 12 * √(n : ℝ) := h12
    _ ≤ 24 * (√(n : ℝ) * √(Real.log ((m : ℝ) / (n : ℝ) + 2))) := by
        nlinarith only [hsq_rad, Real.sqrt_nonneg (n : ℝ)]
    _ = 24 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
        rw [Real.sqrt_mul hn_pos.le]
    _ ≤ C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

private lemma smallDim_dirac_branch {m n : ℕ} (hn_lt : n < fcThreshold)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : maxEntryNorm A ≤ 1)
    {C : ℝ} (hC_fc : 2 * (fcThreshold : ℝ) ≤ C) :
    (1 / 2 : ℝ) ≤ (Measure.dirac (fun _ : Fin n ↦ (1 : ℝ))).real
      {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
        vecLinfNorm (matVec A v) ≤ C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  have hC_pos : 0 < C := by
    have h100 : 100 ≤ fcThreshold := by
      rw [fcThreshold_def]; exact partialColoringThreshold_spec.1.trans (le_max_left _ _)
    have h200 : (200 : ℝ) ≤ 2 * (fcThreshold : ℝ) := by
      exact_mod_cast (by omega : 200 ≤ 2 * fcThreshold)
    linarith only [h200, hC_fc]
  have htarget_meas := measurableSet_fullColoringTarget A C hC_pos.le
  have hmem : (fun _ : Fin n ↦ (1 : ℝ)) ∈
      {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
        vecLinfNorm (matVec A v) ≤ C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
    refine ⟨Discrepancy.isSignVector_const_one (Fin n), ?_⟩
    have hmv : vecLinfNorm (matVec A (fun _ : Fin n ↦ (1 : ℝ))) ≤ (n : ℝ) := by
      refine (vecLinfNorm_matVec_le_of_maxEntryNorm_le_one A _ hA).trans_eq ?_; simp
    have hn_le_C : (n : ℝ) ≤ C * (1 / 2 : ℝ) := by
      have h1 : (n : ℝ) ≤ (fcThreshold : ℝ) := by exact_mod_cast hn_lt.le
      linarith only [h1, hC_fc]
    have hlog2 := half_le_log_two_plus_div m n
    rcases eq_or_ne n 0 with rfl | hn_ne
    · rw [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero]; simpa using hmv
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn_ne
      have hsq : (1 / 2 : ℝ) ≤ √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by nlinarith only [hn1, hlog2])
      calc vecLinfNorm (matVec A (fun _ : Fin n ↦ (1 : ℝ)))
          ≤ (n : ℝ) := hmv
        _ ≤ C * (1 / 2 : ℝ) := hn_le_C
        _ ≤ C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hsq hC_pos.le
  rw [measureReal_def, Measure.dirac_apply' _ htarget_meas, Set.indicator_of_mem hmem,
    Pi.one_apply, ENNReal.toReal_one]
  norm_num

private lemma light_part_prob_ge {m n : ℕ} (hn : fcThreshold ≤ n) (hm : m ≤ n ^ 2)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    let L := lightCols A
    let A_L := colRestrict A L
    (99 / 100 : ℝ) ≤ ((sparseColoring A_L).dist.toMeasure).real
      {vL : Fin L.card → ℝ | Discrepancy.IsSignVector vL ∧
        vecLinfNorm (matVec A_L vL) ≤ 32 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  intro L A_L
  obtain ⟨_, hn100, hlog100, _, _⟩ := fcThreshold_properties hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog100]
  have hcol_le : maxColL2Norm A_L ≤ √(n : ℝ) / Real.log (n : ℝ) := by
    rw [maxColL2Norm_le_iff _ (by positivity)]
    intro k
    have hk_mem : L.orderEmbOfFin rfl k ∈ L := L.orderEmbOfFin_mem rfl k
    have hnorm_eq : colL2Norm A_L k = colL2Norm A (L.orderEmbOfFin rfl k) := by
      simp only [colL2Norm_apply, colL2NormSq_apply, A_L, colRestrict_apply]
    rw [hnorm_eq]
    exact (mem_lightCols_iff A _).mp hk_mem
  have h400m_le : 400 * (m : ℝ) + 4 ≤ (n : ℝ) ^ 5 := by
    have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have hm_r : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm
    have hsq : (100 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by
      have h1 : (10000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r]
      nlinarith only [hn_r, h1]
    have h404 : 404 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 5 := by
      have : (n : ℝ) ^ 5 = (n : ℝ) ^ 3 * (n : ℝ) ^ 2 := by ring
      nlinarith only [hsq, this, sq_nonneg (n : ℝ)]
    have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r]
    linarith only [hm_r, h404, hn2_ge1]
  have h400L_le : 400 * (L.card : ℝ) + 4 ≤ (n : ℝ) ^ 3 := by
    have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have hL_r : (L.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ L).trans_eq (Fintype.card_fin n)
    have hsq : (10000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r]
    have hcube : 10000 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn_r, hsq]
    linarith only [hn_r, hL_r, hcube]
  have hlogm : Real.log (400 * (m : ℝ) + 4) ≤ 5 * Real.log (n : ℝ) := by
    calc Real.log (400 * (m : ℝ) + 4)
        ≤ Real.log ((n : ℝ) ^ 5) := Real.log_le_log (by positivity) h400m_le
      _ = 5 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogL : Real.log (400 * (L.card : ℝ) + 4) ≤ 3 * Real.log (n : ℝ) := by
    calc Real.log (400 * (L.card : ℝ) + 4)
        ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log (by positivity) h400L_le
      _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogL_nn : 0 ≤ Real.log (400 * (L.card : ℝ) + 4) :=
    Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ 400 * (L.card : ℝ) by positivity])
  have hsqrt_logs : √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (L.card : ℝ) + 4)) ≤
      4 * Real.log (n : ℝ) := by
    have hprod : Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (L.card : ℝ) + 4) ≤
        (4 * Real.log (n : ℝ)) ^ 2 := by
      have h15 : Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (L.card : ℝ) + 4) ≤
          15 * (Real.log (n : ℝ)) ^ 2 :=
        (mul_le_mul hlogm hlogL hlogL_nn (by positivity)).trans_eq (by ring)
      linarith only [h15, sq_nonneg (Real.log (n : ℝ))]
    calc √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (L.card : ℝ) + 4))
        ≤ √((4 * Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = 4 * Real.log (n : ℝ) := Real.sqrt_sq (by positivity)
  have h16 : 4 * maxColL2Norm A_L *
      √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (L.card : ℝ) + 4)) ≤
      16 * √(n : ℝ) := by
    calc 4 * maxColL2Norm A_L *
          √(Real.log (400 * (m : ℝ) + 4) * Real.log (400 * (L.card : ℝ) + 4))
        ≤ 4 * (√(n : ℝ) / Real.log (n : ℝ)) * (4 * Real.log (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcol_le (by norm_num)) hsqrt_logs
            (Real.sqrt_nonneg _) (by positivity)
      _ = 16 * √(n : ℝ) := by field_simp [hlog_pos.ne']; ring
  have hlog_mn_ge := half_le_log_two_plus_div m n
  have hsq_rad : (1 / 2 : ℝ) ≤ √(Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith only [hlog_mn_ge])
  have h32 : 16 * √(n : ℝ) ≤ 32 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
    have h1 : 16 * √(n : ℝ) ≤ 32 * (√(n : ℝ) * √(Real.log ((m : ℝ) / (n : ℝ) + 2))) := by
      nlinarith only [hsq_rad, Real.sqrt_nonneg (n : ℝ)]
    rwa [Real.sqrt_mul hn_pos.le]
  have hEL_meas : MeasurableSet
      {vL : Fin L.card → ℝ | Discrepancy.IsSignVector vL ∧
        vecLinfNorm (matVec A_L vL) ≤ 32 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
    have h1 : MeasurableSet {vL : Fin L.card → ℝ | Discrepancy.IsSignVector vL} := by
      rw [show {vL : Fin L.card → ℝ | Discrepancy.IsSignVector vL} =
          ⋂ k : Fin L.card, {vL : Fin L.card → ℝ | vL k = 1 ∨ vL k = -1} by
        ext vL; simp [Discrepancy.isSignVector_iff]]
      exact MeasurableSet.iInter fun k ↦
        ((measurable_pi_apply k) (measurableSet_singleton 1)).union
          ((measurable_pi_apply k) (measurableSet_singleton (-1)))
    have hB : 0 ≤ 32 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by positivity
    have h2 : MeasurableSet {vL : Fin L.card → ℝ |
        vecLinfNorm (matVec A_L vL) ≤ 32 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
      rw [show {vL : Fin L.card → ℝ |
          vecLinfNorm (matVec A_L vL) ≤ 32 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} =
          ⋂ i : Fin m, {vL : Fin L.card → ℝ |
            |matVec A_L vL i| ≤ 32 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} by
        ext vL; simp only [Set.mem_ofPred_eq, Set.mem_iInter, vecLinfNorm_le_iff _ hB]]
      refine MeasurableSet.iInter fun i ↦ ?_
      have hcont : Continuous fun vL : Fin L.card → ℝ ↦ |matVec A_L vL i| := by
        simp only [matVec_apply]; fun_prop
      exact (isClosed_le hcont continuous_const).measurableSet
    rw [show {vL : Fin L.card → ℝ | Discrepancy.IsSignVector vL ∧
        vecLinfNorm (matVec A_L vL) ≤ 32 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} =
        {vL | Discrepancy.IsSignVector vL} ∩
          {vL | vecLinfNorm (matVec A_L vL) ≤
            32 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} by ext; simp]
    exact h1.inter h2
  rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hEL_meas]
  change (99 / 100 : ℝ) ≤ (sparseColoring A_L).prob
    (fun vL ↦ Discrepancy.IsSignVector vL ∧
      vecLinfNorm (matVec A_L vL) ≤ 32 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)))
  exact (sparseColoring_prob_spec A_L).trans
    (RandAlg.prob_mono _ fun vL ⟨hvL, hdisc⟩ ↦ ⟨hvL, hdisc.trans (h16.trans h32)⟩)

/-- **Theorem 1.1 (`thm:main`, `main.tex:143-145`)**: there exists an absolute constant
$C_{\mathrm{main}} > 0$ such that for all $m, n \in \mathbb{N}$ and all matrices
$A \in \mathbb{R}^{m \times n}$ with $\|A\|_{1 \to \infty} \le 1$, `mainColoring A` is a Borel
probability measure on $\mathrm{Fin}\,n \to \mathbb{R}$ that with probability at least $1/2$
outputs $v \in \{\pm 1\}^n$ satisfying
$\|Av\|_\infty \le C_{\mathrm{main}} \sqrt{n \log(m/n + 2)}$. -/
theorem mainColoring_spec :
    ∃ C_main : ℝ, 0 < C_main ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
        maxEntryNorm A ≤ 1 →
        (1 / 2 : ℝ) ≤ (mainColoring A).real
          {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
            vecLinfNorm (matVec A v) ≤ C_main * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  obtain ⟨C_fc, hC_fc_pos, hfull_prob⟩ := fullColoring_prob_spec
  let C_main : ℝ := max (2 * (fcThreshold : ℝ)) (3 * C_fc + 32)
  have hC_ge_fc : 2 * (fcThreshold : ℝ) ≤ C_main := le_max_left _ _
  have hC_ge_sum : 3 * C_fc + 32 ≤ C_main := le_max_right _ _
  have hC_ge32 : 32 ≤ C_main := by linarith only [hC_fc_pos, hC_ge_sum]
  have hC_pos : 0 < C_main := by linarith only [hC_ge32]
  refine ⟨C_main, hC_pos, fun {m n} A hA ↦ ?_⟩
  rw [mainColoring_def]
  split_ifs with hn hm_hi hm_lo
  · exact uniformSignVec_main_branch hn hm_hi hA (by linarith only [hC_ge32])
  · exact sparseColoring_main_branch hn hm_lo hA (by linarith only [hC_ge32])
  · have hm : m ≤ n ^ 2 := not_lt.mp hm_hi
    let L := lightCols A
    let H := heavyL2Cols A
    let A_L := colRestrict A L
    let A_H := colRestrict A H
    let μ_L : Measure (Fin L.card → ℝ) := (sparseColoring A_L).dist.toMeasure
    let μ_H : Measure (Fin H.card → ℝ) := fullColoring A_H
    let E_L : Set (Fin L.card → ℝ) :=
      {vL : Fin L.card → ℝ | Discrepancy.IsSignVector vL ∧
        vecLinfNorm (matVec A_L vL) ≤ 32 * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))}
    let E_H : Set (Fin H.card → ℝ) :=
      {vH : Fin H.card → ℝ | Discrepancy.IsSignVector vH ∧
        vecLinfNorm (matVec A_H vH) ≤ (3 * C_fc) * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))}
    have hprob_L : (99 / 100 : ℝ) ≤ μ_L.real E_L := light_part_prob_ge hn hm A
    have hA_H : maxEntryNorm A_H ≤ 1 := (maxEntryNorm_colRestrict_le A H).trans hA
    have hH_le : H.card ≤ n := (Finset.card_le_univ H).trans_eq (Fintype.card_fin n)
    have hthresh : C_fc * √((H.card : ℝ) * Real.log ((m : ℝ) / (H.card : ℝ) + 2)) ≤
        (3 * C_fc) * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
      have hst := spencerThreshold_submatrix_le (m' := m) (m := m) hH_le le_rfl hC_fc_pos.le
      rw [Discrepancy.spencerThreshold_apply, Discrepancy.spencerThreshold_apply] at hst
      linarith only [hst]
    have hprob_H : (98 / 100 : ℝ) ≤ μ_H.real E_H := by
      refine (hfull_prob A_H hA_H).trans (MeasureTheory.measureReal_mono ?_ (measure_ne_top _ _))
      rintro vH ⟨hvH_sign, hvH_disc⟩
      exact ⟨hvH_sign, hvH_disc.trans hthresh⟩
    let Target : Set (Fin n → ℝ) :=
      {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
        vecLinfNorm (matVec A v) ≤ C_main * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))}
    have hTarget_meas : MeasurableSet Target := measurableSet_fullColoringTarget A C_main hC_pos.le
    have hsub : E_L ×ˢ E_H ⊆ (fun p : (Fin L.card → ℝ) × (Fin H.card → ℝ) ↦
        combineCols L H p.1 p.2) ⁻¹' Target := by
      rintro ⟨vL, vH⟩ ⟨⟨hvL_sign, hvL_disc⟩, ⟨hvH_sign, hvH_disc⟩⟩
      refine ⟨isSignVector_combineCols L (heavyL2Cols_def A) hvL_sign hvH_sign, ?_⟩
      have hmv : matVec A (combineCols L H vL vH) = matVec A_L vL + matVec A_H vH :=
        matVec_combineCols A L (heavyL2Cols_def A) vL vH
      have htri : vecLinfNorm (matVec A (combineCols L H vL vH)) ≤
          vecLinfNorm (matVec A_L vL) + vecLinfNorm (matVec A_H vH) := by
        rw [hmv]; exact vecLinfNorm_add_le _ _
      have hrad_nn : 0 ≤ √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := Real.sqrt_nonneg _
      have hC_rad : (3 * C_fc + 32) * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) ≤
          C_main * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_right hC_ge_sum hrad_nn
      linarith only [htri, hvL_disc, hvH_disc, hC_rad]
    have hmap_ge : (99 / 100 : ℝ) * (98 / 100) ≤
        ((μ_L.prod μ_H).map (fun p ↦ combineCols L H p.1 p.2)).real Target := by
      rw [measureReal_def, Measure.map_apply (measurable_combineCols L H) hTarget_meas,
        ← measureReal_def]
      calc (99 / 100 : ℝ) * (98 / 100)
          ≤ μ_L.real E_L * μ_H.real E_H :=
            mul_le_mul hprob_L hprob_H (by norm_num) MeasureTheory.measureReal_nonneg
        _ = (μ_L.prod μ_H).real (E_L ×ˢ E_H) := (MeasureTheory.measureReal_prod_prod _ _).symm
        _ ≤ (μ_L.prod μ_H).real ((fun p ↦ combineCols L H p.1 p.2) ⁻¹' Target) :=
            MeasureTheory.measureReal_mono hsub (measure_ne_top _ _)
    exact (by norm_num : (1 / 2 : ℝ) ≤ (99 / 100 : ℝ) * (98 / 100)).trans hmap_ge
  · exact smallDim_dirac_branch (not_le.mp hn) hA hC_ge_fc

/-- Combined $\tilde{O}(\mathrm{nnz}(A) + n)$ operation-count and probabilistic guarantee for
**Theorem 1.1 (`thm:main`)**. -/
theorem mainColoring_spec_with_ops :
    ∃ C_main : ℝ, ∃ K_main : ℕ, 0 < C_main ∧
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
        maxEntryNorm A ≤ 1 →
        (mainColoringAlg A).dist = mainColoring A ∧
        (mainColoringAlg A).maxOps ≤ mainColoringOps A ∧
        mainColoringOps A ≤
          K_main * (matrixNnz A + n + 1) * (Nat.log2 (n + 2) + 2) ^ 32 ∧
        (1 / 2 : ℝ) ≤ (mainColoringAlg A).dist.real
          {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
            vecLinfNorm (matVec A v) ≤
              C_main * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  obtain ⟨C_main, hC_pos, hspec⟩ := mainColoring_spec
  obtain ⟨K_main, hops⟩ := mainColoringOps_le
  refine ⟨C_main, K_main, hC_pos, fun {m n} A hA ↦ ?_⟩
  have hdist := mainColoringAlg_dist A
  exact ⟨hdist, mainColoringAlg_maxOps_le A, hops A hA, by rw [hdist]; exact hspec A hA⟩

end MainColoringTheorem

/-! ### Section 3: Set-System Discrepancy Specialization (`eq:spencer`) and Witnesses -/

section SetSystemSpencer

/-- Incidence matrix of a set system $S_0, \dots, S_{m-1} \subseteq \mathrm{Fin}\,n$, whose
$i$-th row is the indicator vector of $S_i$ (`main.tex:146-148`). -/
def setSystemMatrix {m n : ℕ} (S : Fin m → Finset (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j ∈ S i then 1 else 0

lemma setSystemMatrix_def {m n : ℕ} (S : Fin m → Finset (Fin n)) :
    setSystemMatrix S = Matrix.of fun i j ↦ if j ∈ S i then 1 else 0 := by rfl

@[simp, grind =] lemma setSystemMatrix_apply {m n : ℕ} (S : Fin m → Finset (Fin n))
    (i : Fin m) (j : Fin n) : setSystemMatrix S i j = if j ∈ S i then 1 else 0 := by rfl

/-- The incidence matrix of any set system satisfies $\|A\|_{1 \to \infty} \le 1$. -/
theorem maxEntryNorm_setSystemMatrix_le {m n : ℕ} (S : Fin m → Finset (Fin n)) :
    maxEntryNorm (setSystemMatrix S) ≤ 1 := by
  rw [maxEntryNorm_le_iff _ zero_le_one]
  intro i j; dsimp [setSystemMatrix]; split_ifs <;> norm_num

/-- Total nonzero count of `setSystemMatrix S` equals $\sum_{i=0}^{m-1} |S_i|$. -/
theorem matrixNnz_setSystemMatrix_eq {m n : ℕ} (S : Fin m → Finset (Fin n)) :
    matrixNnz (setSystemMatrix S) = ∑ i : Fin m, (S i).card := by
  rw [matrixNnz_eq_sum_rowNnz]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rowNnz_apply]
  congr 1
  ext j
  simp [setSystemMatrix]

/-- Row-$i$ matrix-vector product of `setSystemMatrix S` equals the subset discrepancy sum
$\sum_{j \in S_i} v_j$. -/
lemma matVec_setSystemMatrix_apply {m n : ℕ} (S : Fin m → Finset (Fin n))
    (v : Fin n → ℝ) (i : Fin m) :
    matVec (setSystemMatrix S) v i = ∑ j ∈ S i, v j := by
  rw [matVec_apply]
  have hsplit : ∑ j : Fin n, setSystemMatrix S i j * v j =
      (∑ j ∈ S i, setSystemMatrix S i j * v j) +
        ∑ j ∈ Finset.univ \ S i, setSystemMatrix S i j * v j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ∈ S i)]
    congr 1
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [← Finset.sdiff_eq_filter]
  have hz : ∑ j ∈ Finset.univ \ S i, setSystemMatrix S i j * v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjnot : j ∉ S i := (Finset.mem_sdiff.mp hj).2
      simp [setSystemMatrix, hjnot]
  have hS : ∑ j ∈ S i, setSystemMatrix S i j * v j = ∑ j ∈ S i, v j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [setSystemMatrix, hj]
  linarith only [hsplit, hz, hS]

/-- Algorithmic set-system discrepancy guarantee recovering **Equation (1) (`eq:spencer`)** via
`setSystemMatrix` (`main.tex:146-148`) in $\tilde{O}(n + \sum_{i=1}^m |S_i|)$ operations. -/
theorem mainColoring_setSystem_spec :
    ∃ C_main : ℝ, ∃ K_main : ℕ, 0 < C_main ∧
      ∀ {m n : ℕ} (S : Fin m → Finset (Fin n)),
        (mainColoringAlg (setSystemMatrix S)).dist = mainColoring (setSystemMatrix S) ∧
        (mainColoringAlg (setSystemMatrix S)).maxOps ≤ mainColoringOps (setSystemMatrix S) ∧
        mainColoringOps (setSystemMatrix S) ≤
          K_main * ((∑ i : Fin m, (S i).card) + n + 1) * (Nat.log2 (n + 2) + 2) ^ 32 ∧
        (1 / 2 : ℝ) ≤ (mainColoringAlg (setSystemMatrix S)).dist.real
          {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
            ∀ i : Fin m, |∑ j ∈ S i, v j| ≤
              C_main * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} := by
  obtain ⟨C_main, K_main, hC_pos, hspec⟩ := mainColoring_spec_with_ops
  refine ⟨C_main, K_main, hC_pos, fun {m n} S ↦ ?_⟩
  obtain ⟨hdist, hmax, hops, hprob⟩ := hspec (setSystemMatrix S) (maxEntryNorm_setSystemMatrix_le S)
  refine ⟨hdist, hmax, ?_, ?_⟩
  · rwa [matrixNnz_setSystemMatrix_eq S] at hops
  · refine hprob.trans (MeasureTheory.measureReal_mono ?_ (measure_ne_top _ _))
    rintro v ⟨hv_sign, hv_disc⟩
    refine ⟨hv_sign, fun i ↦ ?_⟩
    rw [← matVec_setSystemMatrix_apply S v i]
    exact (abs_apply_le_vecLinfNorm (matVec (setSystemMatrix S) v) i).trans hv_disc

/-- Existential **Spencer's theorem (`eq:spencer`, `main.tex:131-135`)**: for every set system
$S_0, \dots, S_{m-1} \subseteq \mathrm{Fin}\,n$, there exists a bi-coloring $v \in \{\pm 1\}^n$
with $\max_i \lvert \sum_{j \in S_i} v_j \rvert \le C \sqrt{n \log(m/n + 2)}$. -/
theorem spencer_set_system :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m n : ℕ} (S : Fin m → Finset (Fin n)),
        ∃ v : Fin n → ℝ, Discrepancy.IsSignVector v ∧
          ∀ i : Fin m, |∑ j ∈ S i, v j| ≤
            C * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
  obtain ⟨C_main, _, hC_pos, hspec⟩ := mainColoring_setSystem_spec
  refine ⟨C_main, hC_pos, fun {m n} S ↦ ?_⟩
  have hprob := (hspec S).2.2.2
  by_contra! hnot
  have hempty :
      {v : Fin n → ℝ | Discrepancy.IsSignVector v ∧
        ∀ i : Fin m, |∑ j ∈ S i, v j| ≤
          C_main * √((n : ℝ) * Real.log ((m : ℝ) / (n : ℝ) + 2))} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall, not_le]
    exact hnot v
  rw [hempty, MeasureTheory.measureReal_empty] at hprob
  linarith only [hprob]

/-- Concrete non-vacuity witness instantiating `mainColoring_spec_with_ops` on `witnessMatrix`. -/
theorem mainColoring_witnessMatrix_spec :
    maxEntryNorm witnessMatrix ≤ 1 ∧
      ∃ C_main : ℝ, ∃ K_main : ℕ, 0 < C_main ∧
        (mainColoringAlg witnessMatrix).dist = mainColoring witnessMatrix ∧
        (mainColoringAlg witnessMatrix).maxOps ≤
          K_main * (4 + 3 + 1) * (Nat.log2 (3 + 2) + 2) ^ 32 ∧
        (1 / 2 : ℝ) ≤ (mainColoringAlg witnessMatrix).dist.real
          {v : Fin 3 → ℝ | Discrepancy.IsSignVector v ∧
            vecLinfNorm (matVec witnessMatrix v) ≤
              C_main * √((3 : ℝ) * Real.log ((2 : ℝ) / (3 : ℝ) + 2))} := by
  obtain ⟨C_main, K_main, hC_pos, hspec⟩ := mainColoring_spec_with_ops
  obtain ⟨hdist, hmax, hops, hprob⟩ := hspec witnessMatrix maxEntryNorm_witnessMatrix.le
  have htot := hmax.trans hops
  rw [matrixNnz_witnessMatrix] at htot
  exact ⟨maxEntryNorm_witnessMatrix.le, C_main, K_main, hC_pos, hdist, htot, hprob⟩

/-- Concrete set system $S_0 = \{0, 2\}, S_1 = \{1, 2\} \subseteq \{0, 1, 2\}$ for non-vacuity
verification of `spencer_set_system`. -/
def witnessSetSystem : Fin 2 → Finset (Fin 3) :=
  ![({0, 2} : Finset (Fin 3)), ({1, 2} : Finset (Fin 3))]

/-- Concrete non-vacuity witness instantiating `spencer_set_system` on `witnessSetSystem`. -/
theorem spencer_setSystem_witness_spec :
    (∑ i : Fin 2, (witnessSetSystem i).card) = 4 ∧
      ∃ C : ℝ, 0 < C ∧
        ∃ v : Fin 3 → ℝ, Discrepancy.IsSignVector v ∧
          ∀ i : Fin 2, |∑ j ∈ witnessSetSystem i, v j| ≤
            C * √((3 : ℝ) * Real.log ((2 : ℝ) / (3 : ℝ) + 2)) := by
  obtain ⟨C, hC_pos, hsp⟩ := spencer_set_system
  have hsum : (∑ i : Fin 2, (witnessSetSystem i).card) = 4 := by
    rw [Fin.sum_univ_two]; decide
  exact ⟨hsum, C, hC_pos, hsp witnessSetSystem⟩

end SetSystemSpencer

attribute [nolint defsWithUnderscore] heavyL2Cols lightCols combineCols mainColoringOps
attribute [nolint defsWithUnderscore] mainColoringAlg mainColoring setSystemMatrix witnessSetSystem

end Papers.arxiv_2206_04549
