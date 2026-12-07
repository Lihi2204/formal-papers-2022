module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v2),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.Stratification
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Vanishing-Boundary Higher-Order Stratified Estimator

Zero-extension smoothness, odd-dilation expectation invariance, the vanishing-boundary
higher-order stratified estimator, recovery of Haber's estimators, expected evaluation count,
and support-truncation equivalence for Chopin & Gerber (2022),
*Higher-order stochastic integration through cubic stratification* (`arXiv:2210.01554v2`), under
standard Lean axioms:

- Zero extension `zeroExt f` of $f \in \mathcal{C}^r_0([0, 1]^s)$ to $\mathbb{R}^s$ and global
  $\mathcal{C}^r(\mathbb{R}^s)$ regularity (`contDiff_zeroExt`).
- Odd-dilation stratification expectation invariance (`lemma_expectation`, `lemma:expectation`).
- Dilation scales $\lambda_j$, boundary margin $m_r$, Vandermonde weights $\gamma^{(r)}$, and
  vanishing-boundary estimator $\widehat{\mathcal{I}}^0_{r,k}(f)$ (`estVanish`), recovery of
  Haber's estimators at $r = 1, 2$, expected in-cube evaluation count $r k^s$, and
  support-truncation identity (`estVanish_eq_sum_truncated`).

## Main declarations

- `Papers.«arxiv-2210.01554».zeroExt`, `Papers.«arxiv-2210.01554».contDiff_zeroExt`,
  `Papers.«arxiv-2210.01554».partialDeriv_zeroExt`,
  `Papers.«arxiv-2210.01554».IsOddInt`, `Papers.«arxiv-2210.01554».lemma_expectation`,
  `Papers.«arxiv-2210.01554».vanishScale`, `Papers.«arxiv-2210.01554».vanishMargin`,
  `Papers.«arxiv-2210.01554».vanishGammaMatrix`, `Papers.«arxiv-2210.01554».vanishCoeffs`,
  `Papers.«arxiv-2210.01554».vanishCellEval`, `Papers.«arxiv-2210.01554».estVanish`,
  `Papers.«arxiv-2210.01554».estVanish_one_eq_haberI`,
  `Papers.«arxiv-2210.01554».estVanish_two_eq_haberII`,
  `Papers.«arxiv-2210.01554».inCubeEvalCount`,
  `Papers.«arxiv-2210.01554».integral_inCubeEvalCount`,
  `Papers.«arxiv-2210.01554».estVanish_eq_sum_truncated`.

## Source correspondence

- `paper.tex:1210-1239`, `1274-1335`, `1386-1393`, `1542-1565`, and Appendix C.4
  (`paper.tex:2370-2422`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Matrix Topology Nat Pointwise

namespace Papers.arxiv_2210_01554

/-! ### Zero-Extension Regularity on $\mathbb{R}^s$ -/

section ZeroExtension

variable {s : ℕ}

/-- Zero extension $\bar{f} : \mathbb{R}^s \to \mathbb{R}$ of a function $f$ outside the closed
unit cube $[0, 1]^s$ (`paper.tex:1210-1213`). -/
def zeroExt (f : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) : ℝ :=
  have := Classical.propDecidable (x ∈ QMC.unitCube s)
  if x ∈ QMC.unitCube s then f x else 0

@[simp, grind =]
theorem zeroExt_of_mem (f : (Fin s → ℝ) → ℝ) {x : Fin s → ℝ} (hx : x ∈ QMC.unitCube s) :
    zeroExt f x = f x := by
  classical
  change (if x ∈ QMC.unitCube s then f x else 0) = f x
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp, grind =]
theorem zeroExt_of_not_mem (f : (Fin s → ℝ) → ℝ) {x : Fin s → ℝ} (hx : x ∉ QMC.unitCube s) :
    zeroExt f x = 0 := by
  classical
  change (if x ∈ QMC.unitCube s then f x else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

theorem zeroExt_apply (f : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) [Decidable (x ∈ QMC.unitCube s)] :
    zeroExt f x = if x ∈ QMC.unitCube s then f x else 0 := by
  split_ifs with h
  · exact zeroExt_of_mem f h
  · exact zeroExt_of_not_mem f h

private lemma vec_eq_sum_single (w : Fin s → ℝ) :
    w = ∑ i : Fin s, w i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma ftaylorSeriesWithin_unitCube_eq_zero_of_frontier {r m : ℕ}
    {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) (hm : m ≤ r)
    {x : Fin s → ℝ} (hx : x ∈ frontier (QMC.unitCube s)) :
    ftaylorSeriesWithin ℝ f (QMC.unitCube s) x m = 0 := by
  rw [isVanishingCr_iff] at hf
  ext v
  simp only [zero_apply]
  have hx_cube : x ∈ QMC.unitCube s := by
    have hcl : closure (QMC.unitCube s) = QMC.unitCube s := isCompact_unitCube.isClosed.closure_eq
    rw [frontier, hcl] at hx
    exact hx.1
  change iteratedFDerivWithin ℝ m f (QMC.unitCube s) x v = 0
  set M := iteratedFDerivWithin ℝ m f (QMC.unitCube s) x
  have hv : v = fun j : Fin m ↦ ∑ i : Fin s, v j i • Pi.single i (1 : ℝ) := by
    funext j; exact vec_eq_sum_single (v j)
  change M v = 0
  rw [hv, M.map_sum]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [M.map_smul_univ, smul_eq_mul]
  have hdeg : (countFun idx).degree = m := degree_countFun idx
  have hpart : iteratedFDerivWithin ℝ m f (QMC.unitCube s) x (fun j ↦ Pi.single (idx j) (1 : ℝ)) =
      partialDerivCube (countFun idx) f x :=
    iteratedFDerivWithin_unitCube_eq_partialDerivCube (hf.1.of_le (by norm_cast)) hx_cube idx
  change (∏ j : Fin m, v j (idx j)) *
    iteratedFDerivWithin ℝ m f (QMC.unitCube s) x (fun j ↦ Pi.single (idx j) (1 : ℝ)) = 0
  rw [hpart, hf.2 (countFun idx) (hdeg.trans_le hm) x hx, mul_zero]

private lemma curryLeft_zero_cmm {n : ℕ} :
    (0 : (Fin s → ℝ) [×(n + 1)]→L[ℝ] ℝ).curryLeft = 0 := by
  ext x v
  simp

private lemma hasFTaylorSeriesUpTo_zeroExt {r : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : IsVanishingCr r f) :
    HasFTaylorSeriesUpTo r (zeroExt f)
      (fun x m ↦
        have := Classical.propDecidable (x ∈ QMC.unitCube s)
        if x ∈ QMC.unitCube s then ftaylorSeriesWithin ℝ f (QMC.unitCube s) x m else 0) := by
  classical
  have hf' := isVanishingCr_iff.mp hf
  let p₀ := ftaylorSeriesWithin ℝ f (QMC.unitCube s)
  let p : (Fin s → ℝ) → FormalMultilinearSeries ℝ (Fin s → ℝ) ℝ :=
    fun x m ↦
      have := Classical.propDecidable (x ∈ QMC.unitCube s)
      if x ∈ QMC.unitCube s then p₀ x m else 0
  have hp₀ : HasFTaylorSeriesUpToOn r f p₀ (QMC.unitCube s) :=
    hf'.1.ftaylorSeriesWithin uniqueDiffOn_unitCube
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ QMC.unitCube s
    · simp only [hx, ↓reduceIte, zeroExt_of_mem f hx]
      exact hp₀.zero_eq x hx
    · simp [hx]
  · intro m hm x
    have hm_nat : m < r := Nat.cast_lt.mp hm
    by_cases hx_int : x ∈ interior (QMC.unitCube s)
    · have hnhds : QMC.unitCube s ∈ 𝓝 x :=
        mem_of_superset (isOpen_interior.mem_nhds hx_int) interior_subset
      have hx_cube : x ∈ QMC.unitCube s := interior_subset hx_int
      have hfd_w : HasFDerivWithinAt (fun y ↦ p₀ y m) (p₀ x (m + 1)).curryLeft
          (QMC.unitCube s) x :=
        hp₀.fderivWithin m hm x hx_cube
      have hfd : HasFDerivAt (fun y ↦ p₀ y m) (p₀ x (m + 1)).curryLeft x :=
        hfd_w.hasFDerivAt hnhds
      have hev : (fun y ↦ p y m) =ᶠ[𝓝 x] (fun y ↦ p₀ y m) := by
        filter_upwards [hnhds] with y hy
        simp [p, hy]
      simpa only [p, hx_cube, ↓reduceIte] using hfd.congr_of_eventuallyEq hev
    · by_cases hx_cube : x ∈ QMC.unitCube s
      · have hx_fr : x ∈ frontier (QMC.unitCube s) := by
          have hcl : closure (QMC.unitCube s) = QMC.unitCube s :=
            isCompact_unitCube.isClosed.closure_eq
          rw [frontier, hcl]
          exact ⟨hx_cube, hx_int⟩
        have hpxm : p x m = 0 := by
          simp only [p, hx_cube, ↓reduceIte]
          exact ftaylorSeriesWithin_unitCube_eq_zero_of_frontier hf (by omega) hx_fr
        have hp₀xm : p₀ x m = 0 :=
          ftaylorSeriesWithin_unitCube_eq_zero_of_frontier hf (by omega) hx_fr
        have hp₀xm1 : p₀ x (m + 1) = 0 :=
          ftaylorSeriesWithin_unitCube_eq_zero_of_frontier hf (by omega) hx_fr
        have hpxm1 : p x (m + 1) = 0 := by
          simp only [p, hx_cube, ↓reduceIte, hp₀xm1]
        change HasFDerivAt (fun y ↦ p y m) (p x (m + 1)).curryLeft x
        rw [hpxm1, curryLeft_zero_cmm]
        have hfd_w : HasFDerivWithinAt (fun y ↦ p₀ y m) (0 : (Fin s → ℝ) →L[ℝ] _)
            (QMC.unitCube s) x := by
          simpa [hp₀xm1, curryLeft_zero_cmm] using hp₀.fderivWithin m hm x hx_cube
        rw [hasFDerivAt_iff_tendsto, hpxm]
        rw [hasFDerivWithinAt_iff_tendsto, hp₀xm] at hfd_w
        rw [Metric.tendsto_nhds] at hfd_w ⊢
        intro ε hε
        specialize hfd_w ε hε
        rw [eventually_nhdsWithin_iff] at hfd_w
        filter_upwards [hfd_w] with y hy
        by_cases hy_cube : y ∈ QMC.unitCube s
        · simpa [p, hy_cube] using hy hy_cube
        · simpa [p, hy_cube, dist_zero_right] using hε
      · have hnhds : (QMC.unitCube s)ᶜ ∈ 𝓝 x :=
          isCompact_unitCube.isClosed.isOpen_compl.mem_nhds hx_cube
        have hev : (fun y ↦ p y m) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [hnhds] with y hy
          have hy' : y ∉ QMC.unitCube s := hy
          simp [p, hy']
        have hpxm1 : p x (m + 1) = 0 := by
          simp [p, hx_cube]
        change HasFDerivAt (fun y ↦ p y m) (p x (m + 1)).curryLeft x
        rw [hpxm1, curryLeft_zero_cmm]
        exact (hasFDerivAt_const (0 : (Fin s → ℝ) [×m]→L[ℝ] ℝ) x).congr_of_eventuallyEq hev
  · intro m hm
    have hm_nat : m ≤ r := Nat.cast_le.mp hm
    have hcl1 : IsClosed (QMC.unitCube s) := isCompact_unitCube.isClosed
    have hcl2 : IsClosed (interior (QMC.unitCube s))ᶜ := isOpen_interior.isClosed_compl
    have hunion : QMC.unitCube s ∪ (interior (QMC.unitCube s))ᶜ = Set.univ := by
      ext x
      simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hx : x ∈ interior (QMC.unitCube s)
      · exact Or.inl (interior_subset hx)
      · exact Or.inr hx
    have hcont1 : ContinuousOn (fun x ↦ p x m) (QMC.unitCube s) := by
      refine (hp₀.cont m hm).congr fun x hx ↦ ?_
      simp [p, hx]
    have hcont2 : ContinuousOn (fun x ↦ p x m) (interior (QMC.unitCube s))ᶜ := by
      refine (continuousOn_const : ContinuousOn (fun _ : Fin s → ℝ ↦
        (0 : (Fin s → ℝ) [×m]→L[ℝ] ℝ)) _).congr fun x hx ↦ ?_
      by_cases hx_cube : x ∈ QMC.unitCube s
      · have hx_fr : x ∈ frontier (QMC.unitCube s) := by
          rw [frontier, hcl1.closure_eq]
          exact ⟨hx_cube, hx⟩
        simp only [p, hx_cube, ↓reduceIte]
        exact ftaylorSeriesWithin_unitCube_eq_zero_of_frontier hf hm_nat hx_fr
      · simp [p, hx_cube]
    rw [← continuousOn_univ, ← hunion]
    exact hcont1.union_of_isClosed hcont2 hcl1 hcl2

/-- Zero extension $\bar{f}$ of $f \in \mathcal{C}^r_0([0, 1]^s)$ belongs to
$\mathcal{C}^r(\mathbb{R}^s)$ (`paper.tex:1211-1213`, `1386`). -/
theorem contDiff_zeroExt {r : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) :
    ContDiff ℝ r (zeroExt f) :=
  (hasFTaylorSeriesUpTo_zeroExt hf).contDiff

/-- Partial derivatives of order $|\alpha| \le r$ of $\bar{f}$ on $\mathbb{R}^s$ coincide with
$D^\alpha f$ on $[0, 1]^s$ on `x ∈ QMC.unitCube s`. -/
theorem partialDeriv_zeroExt_of_mem {r : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f)
    {α : MultiIndex s} (hα : α.degree ≤ r) {x : Fin s → ℝ} (hx : x ∈ QMC.unitCube s) :
    partialDeriv α (zeroExt f) x = partialDerivCube α f x := by
  classical
  have hit := (hasFTaylorSeriesUpTo_zeroExt hf).eq_iteratedFDeriv (by exact_mod_cast hα) x
  rw [partialDeriv_def, ← hit, partialDerivCube_def, partialDerivWithin_def]
  simp [hx, ftaylorSeriesWithin]

/-- Partial derivatives of order $|\alpha| \le r$ of $\bar{f}$ on $\mathbb{R}^s$ vanish outside
$[0, 1]^s$. -/
theorem partialDeriv_zeroExt_of_not_mem {r : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f)
    {α : MultiIndex s} (hα : α.degree ≤ r) {x : Fin s → ℝ} (hx : x ∉ QMC.unitCube s) :
    partialDeriv α (zeroExt f) x = 0 := by
  classical
  have hit := (hasFTaylorSeriesUpTo_zeroExt hf).eq_iteratedFDeriv (by exact_mod_cast hα) x
  rw [partialDeriv_def, ← hit]
  simp [hx]

/-- Partial derivatives of order $|\alpha| \le r$ of $\bar{f}$ on $\mathbb{R}^s$ coincide with
$D^\alpha f$ on $[0, 1]^s$ and vanish outside $[0, 1]^s$ (`paper.tex:1387-1393`). -/
theorem partialDeriv_zeroExt {r : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f)
    {α : MultiIndex s} (hα : α.degree ≤ r) (x : Fin s → ℝ)
    [Decidable (x ∈ QMC.unitCube s)] :
    partialDeriv α (zeroExt f) x =
      if x ∈ QMC.unitCube s then partialDerivCube α f x else 0 := by
  split_ifs with hx
  · exact partialDeriv_zeroExt_of_mem hf hα hx
  · exact partialDeriv_zeroExt_of_not_mem hf hα hx

/-- Uniform bound $|D^\alpha \bar{f}(x)| \le \|f\|_r$ on all of $\mathbb{R}^s$ for
$|\alpha| = r$. -/
theorem abs_partialDeriv_zeroExt_le_crNorm {r : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : IsVanishingCr r f) {α : MultiIndex s} (hα : α.degree = r) (x : Fin s → ℝ) :
    |partialDeriv α (zeroExt f) x| ≤ crNorm r f := by
  classical
  have hf' := isVanishingCr_iff.mp hf
  rw [partialDeriv_zeroExt hf hα.le x]
  split_ifs with hx
  · exact abs_partialDerivCube_le_crNorm hf'.1 hα hx
  · simpa using crNorm_nonneg r f

end ZeroExtension

/-! ### Odd-Dilation Expectation Invariance (Lemma 6) -/

section OddDilationExpectation

/-- Predicate asserting that an integer dilation factor $\lambda \in \mathbb{Z}$ is odd, i.e.,
$\lambda \in \{\pm (2i + 1) : i \in \mathbb{N}_0\}$ (`paper.tex:1232`). -/
def IsOddInt (z : ℤ) : Prop :=
  Odd z

@[simp, grind =]
theorem isOddInt_iff (z : ℤ) : IsOddInt z ↔ Odd z :=
  Iff.rfl

theorem gridIndexFinset_mono {s m₁ m₂ k : ℕ} (hm : m₁ ≤ m₂) :
    gridIndexFinset s m₁ k ⊆ gridIndexFinset s m₂ k := by
  intro j hj
  rw [mem_gridIndexFinset_iff] at hj ⊢
  intro i
  have hji := hj i
  omega

theorem gridFinset_mono {s m₁ m₂ k : ℕ} (hm : m₁ ≤ m₂) :
    gridFinset s m₁ k ⊆ gridFinset s m₂ k := by
  intro c hc
  rcases mem_gridFinset_iff.mp hc with ⟨j, hj, rfl⟩
  exact mem_gridFinset_iff.mpr ⟨j, gridIndexFinset_mono hm hj, rfl⟩

private lemma odd_natAbs_of_odd {z : ℤ} (hz : Odd z) : Odd z.natAbs := by
  rcases hz with ⟨m, rfl⟩
  rcases le_total 0 m with hm | hm
  · lift m to ℕ using hm
    refine ⟨m, ?_⟩
    omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    refine ⟨k - 1, ?_⟩
    omega

private lemma abs_int_cast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rcases le_total 0 z with hz | hz
  · have h0 : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    rw [abs_of_nonneg h0]
    have hnat : (z.natAbs : ℤ) = z := Int.ofNat_natAbs_of_nonneg hz
    have hreal : ((z.natAbs : ℤ) : ℝ) = (z : ℝ) := congrArg Int.cast hnat
    simpa using hreal.symm
  · have h0 : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonpos h0]
    have hnat : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz
    have hreal : ((z.natAbs : ℤ) : ℝ) = ((-z : ℤ) : ℝ) := congrArg Int.cast hnat
    simpa using hreal.symm

private lemma measurableSet_cubeCell {s : ℕ} (k : ℕ) (c : Fin s → ℝ) :
    MeasurableSet (cubeCell k c) := by
  rw [cubeCell_def]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma isCompact_localCube (s k : ℕ) : IsCompact (localCube s k) := by
  rw [localCube_def, cubeCell_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma integrable_finset_sum_aux {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h_eq,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma volume_cubeCell_inter_unitCube_eq_zero {s k : ℕ} (hk : 0 < k)
    {j : Fin s → ℤ} (hj : j ∉ gridIndexFinset s 0 k) :
    volume (cubeCell k (gridPoint k j) ∩ QMC.unitCube s) = 0 := by
  rw [mem_gridIndexFinset_iff] at hj
  push Not at hj
  rcases hj with ⟨i, hi⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hleft : gridPoint k j i - 1 / (2 * (k : ℝ)) = (j i : ℝ) / (k : ℝ) := by
    simp only [gridPoint_apply]; field_simp; ring
  have hright : gridPoint k j i + 1 / (2 * (k : ℝ)) = ((j i : ℝ) + 1) / (k : ℝ) := by
    simp only [gridPoint_apply]; field_simp; ring
  let slice : Set (Fin s → ℝ) :=
    Set.pi Set.univ fun m : Fin s ↦ if m = i then {if j i < 0 then 0 else 1} else Set.univ
  have hsub : cubeCell k (gridPoint k j) ∩ QMC.unitCube s ⊆ slice := by
    intro x ⟨hx_cell, hx_cube⟩
    have hxi_cell := (mem_cubeCell_iff.mp hx_cell) i
    rw [QMC.unitCube_def] at hx_cube
    have hxi_cube := hx_cube i (mem_univ i)
    rw [hleft, hright] at hxi_cell
    intro m _
    by_cases hmi : m = i
    · subst hmi
      simp only [↓reduceIte, mem_singleton_iff]
      by_cases hneg : j m < 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]
        have hj_le : (j m : ℝ) + 1 ≤ 0 := by
          have : j m + 1 ≤ 0 := by omega
          exact_mod_cast this
        have hle0 : ((j m : ℝ) + 1) / (k : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hj_le hk_pos.le
        linarith [hxi_cell.2, hxi_cube.1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg)]
        have hk_le : (k : ℤ) ≤ j m := hi (by omega)
        have hge1 : (1 : ℝ) ≤ (j m : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos, one_mul]
          exact_mod_cast hk_le
        linarith [hxi_cell.1, hxi_cube.2]
    · simp [hmi]
  refine measure_mono_null hsub ?_
  rw [MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma setIntegral_cubeCell_zeroExt_of_not_mem {s k : ℕ} (hk : 0 < k)
    (g : (Fin s → ℝ) → ℝ) {j : Fin s → ℤ} (hj : j ∉ gridIndexFinset s 0 k) :
    ∫ x in cubeCell k (gridPoint k j), zeroExt g x = 0 := by
  have hae : zeroExt g =ᵐ[volume.restrict (cubeCell k (gridPoint k j))]
      fun _ : Fin s → ℝ ↦ (0 : ℝ) := by
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_cubeCell k _)]
    have hnull : volume (cubeCell k (gridPoint k j) ∩ QMC.unitCube s) = 0 :=
      volume_cubeCell_inter_unitCube_eq_zero hk hj
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    simp only [mem_ofPred_eq, not_imp] at hx
    exact ⟨hx.1, by_contra fun hnc ↦ hx.2 (zeroExt_of_not_mem g hnc)⟩
  rw [integral_congr_ae hae, integral_zero]

private lemma setIntegral_cubeCell_zeroExt_eq {s k : ℕ} (hk : 0 < k)
    (g : (Fin s → ℝ) → ℝ) {c : Fin s → ℝ} (hc : c ∈ gridFinset s 0 k) :
    ∫ x in cubeCell k c, zeroExt g x = ∫ x in cubeCell k c, g x := by
  refine setIntegral_congr_fun (measurableSet_cubeCell k c) fun x hx ↦ ?_
  exact zeroExt_of_mem g (cubeCell_subset_unitCube hk hc hx)

private lemma integrable_zeroExt {s : ℕ} {g : (Fin s → ℝ) → ℝ}
    (hg : IntegrableOn g (QMC.unitCube s)) :
    Integrable (zeroExt g) volume := by
  have hmeas_cube : MeasurableSet (QMC.unitCube s) := by
    rw [QMC.unitCube_def]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hind : (QMC.unitCube s).indicator g = zeroExt g := by
    ext x
    by_cases hx : x ∈ QMC.unitCube s
    · simp [hx]
    · simp [hx]
  rw [← hind]
  exact hg.integrable_indicator hmeas_cube

private lemma map_add_smul_volume {s : ℕ} (c : Fin s → ℝ) {lam : ℤ} (hl : Odd lam) :
    Measure.map (fun u : Fin s → ℝ ↦ c + (lam : ℝ) • u) (volume : Measure (Fin s → ℝ)) =
      ENNReal.ofReal (((lam.natAbs : ℝ) ^ s)⁻¹) • (volume : Measure (Fin s → ℝ)) := by
  have hlam_ne : (lam : ℝ) ≠ 0 := by
    rcases hl with ⟨m, rfl⟩
    have : (2 * (m : ℤ) + 1) ≠ 0 := by omega
    exact_mod_cast this
  have habs_lam : |(lam : ℝ)| = (lam.natAbs : ℝ) := abs_int_cast_eq_natAbs lam
  let L : (Fin s → ℝ) →ₗ[ℝ] Fin s → ℝ := (lam : ℝ) • LinearMap.id
  have hdet : LinearMap.det L = (lam : ℝ) ^ s := by
    simp [L, LinearMap.det_smul]
  have hsmul_vol : Measure.map (fun u : Fin s → ℝ ↦ (lam : ℝ) • u)
      (volume : Measure (Fin s → ℝ)) =
      ENNReal.ofReal (((lam.natAbs : ℝ) ^ s)⁻¹) • (volume : Measure (Fin s → ℝ)) := by
    have hL_eq : (fun u : Fin s → ℝ ↦ (lam : ℝ) • u) = L := rfl
    rw [hL_eq, Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hdet]; positivity)]
    congr 2
    rw [hdet, abs_inv, abs_pow, habs_lam]
  have hcomp : (fun u : Fin s → ℝ ↦ c + (lam : ℝ) • u) =
      (fun x : Fin s → ℝ ↦ c + x) ∘ (fun u : Fin s → ℝ ↦ (lam : ℝ) • u) := rfl
  have hmeas_add : Measurable (fun x : Fin s → ℝ ↦ c + x) := measurable_const.add measurable_id
  rw [hcomp, ← Measure.map_map hmeas_add (measurable_const_smul (lam : ℝ)),
    hsmul_vol, Measure.map_smul, MeasureTheory.map_add_left_eq_self]
  exact hmeas_add.aemeasurable

private lemma integral_add_smul_cellUniformMeasure {s k : ℕ} (hk : 0 < k)
    {lam : ℤ} (hl : Odd lam) (j : Fin s → ℤ)
    {g : (Fin s → ℝ) → ℝ} (hg : IntegrableOn g (QMC.unitCube s)) :
    (∫ u, zeroExt g (gridPoint k j + (lam : ℝ) • u) ∂cellUniformMeasure s k) =
      ((k : ℝ) ^ s / (lam.natAbs : ℝ) ^ s) *
        ∑ δ ∈ Fintype.piFinset (fun _ : Fin s ↦
            Finset.Icc (-(((lam.natAbs - 1) / 2 : ℕ) : ℤ)) (((lam.natAbs - 1) / 2 : ℕ) : ℤ)),
          ∫ x in cubeCell k (gridPoint k (j + δ)), zeroExt g x := by
  set L : ℕ := lam.natAbs
  set p : ℕ := (L - 1) / 2
  have hL_odd : Odd L := odd_natAbs_of_odd hl
  have hL_pos : 0 < L := hL_odd.pos
  have hL_eq : L = 2 * p + 1 := by
    rcases hL_odd with ⟨m, hm⟩
    simp only [p, hm]
    omega
  have habs_lam : |(lam : ℝ)| = (L : ℝ) := abs_int_cast_eq_natAbs lam
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let scaledBox : Set (Fin s → ℝ) :=
    Set.pi Set.univ fun i : Fin s ↦
      Icc (gridPoint k j i - (L : ℝ) / (2 * (k : ℝ)))
          (gridPoint k j i + (L : ℝ) / (2 * (k : ℝ)))
  have hmap : Measure.map (fun u : Fin s → ℝ ↦ gridPoint k j + (lam : ℝ) • u)
      (volume.restrict (localCube s k)) =
      ENNReal.ofReal (((L : ℝ) ^ s)⁻¹) • volume.restrict scaledBox := by
    have hpre : (fun u : Fin s → ℝ ↦ gridPoint k j + (lam : ℝ) • u) ⁻¹' scaledBox =
        localCube s k := by
      ext u
      simp only [mem_preimage, scaledBox, Set.mem_univ_pi, mem_Icc, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, mem_localCube_iff]
      refine forall_congr' fun i ↦ ?_
      have hmul_abs : |(lam : ℝ) * u i| ≤ (L : ℝ) / (2 * (k : ℝ)) ↔
          |u i| ≤ 1 / (2 * (k : ℝ)) := by
        rw [abs_mul, habs_lam]
        have hL_real : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
        constructor
        · intro h
          have h1 : (L : ℝ) * |u i| ≤ (L : ℝ) * (1 / (2 * (k : ℝ))) := by
            linarith [show (L : ℝ) / (2 * (k : ℝ)) = (L : ℝ) * (1 / (2 * (k : ℝ))) by ring]
          exact le_of_mul_le_mul_left h1 hL_real
        · intro h
          calc
            (L : ℝ) * |u i| ≤ (L : ℝ) * (1 / (2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left h hL_real.le
            _ = (L : ℝ) / (2 * (k : ℝ)) := by ring
      have h1 : gridPoint k j i - (L : ℝ) / (2 * (k : ℝ)) ≤ gridPoint k j i + (lam : ℝ) * u i ∧
          gridPoint k j i + (lam : ℝ) * u i ≤ gridPoint k j i + (L : ℝ) / (2 * (k : ℝ)) ↔
          |(lam : ℝ) * u i| ≤ (L : ℝ) / (2 * (k : ℝ)) := by
        rw [abs_le]
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      have h2 : -(1 / (2 * (k : ℝ))) ≤ u i ∧ u i ≤ 1 / (2 * (k : ℝ)) ↔
          |u i| ≤ 1 / (2 * (k : ℝ)) := by
        rw [abs_le]
      rw [h1, h2, hmul_abs]
    have hmeas : MeasurableSet scaledBox := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hlin : Measurable (fun u : Fin s → ℝ ↦ gridPoint k j + (lam : ℝ) • u) :=
      measurable_const.add (measurable_const_smul (lam : ℝ))
    rw [← hpre, ← Measure.restrict_map hlin hmeas, map_add_smul_volume (gridPoint k j) hl,
      Measure.restrict_smul]
  have hint1 : (∫ u, zeroExt g (gridPoint k j + (lam : ℝ) • u) ∂cellUniformMeasure s k) =
      ((k : ℝ) ^ s / (lam.natAbs : ℝ) ^ s) * ∫ x in scaledBox, zeroExt g x := by
    rw [cellUniformMeasure_eq_smul_restrict hk, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hlin : Measurable (fun u : Fin s → ℝ ↦ gridPoint k j + (lam : ℝ) • u) :=
      measurable_const.add (measurable_const_smul (lam : ℝ))
    have hasm : AEStronglyMeasurable (zeroExt g)
        (ENNReal.ofReal (((L : ℝ) ^ s)⁻¹) • volume.restrict scaledBox) :=
      ((integrable_zeroExt hg).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self).smul_measure _
    rw [← integral_map hlin.aemeasurable (hmap ▸ hasm),
      hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      ← mul_assoc, div_eq_mul_inv]
  rw [hint1]
  congr 1
  let boxOffsets : Finset (Fin s → ℤ) :=
    Fintype.piFinset fun _ : Fin s ↦ Finset.Icc (-(p : ℤ)) (p : ℤ)
  let openSubCell (δ : Fin s → ℤ) : Set (Fin s → ℝ) :=
    Set.pi Set.univ fun i : Fin s ↦
      Ioo (gridPoint k (j + δ) i - 1 / (2 * (k : ℝ)))
          (gridPoint k (j + δ) i + 1 / (2 * (k : ℝ)))
  have hae_sub : ∀ δ : Fin s → ℤ, openSubCell δ =ᵐ[volume] cubeCell k (gridPoint k (j + δ)) := by
    intro δ
    rw [MeasureTheory.volume_pi]
    simpa [openSubCell, cubeCell_def] using
      (Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin s ↦ (volume : Measure ℝ))
        (s := Set.univ)
        (f := fun i ↦ gridPoint k (j + δ) i - 1 / (2 * (k : ℝ)))
        (g := fun i ↦ gridPoint k (j + δ) i + 1 / (2 * (k : ℝ))))
  have hmeas_open : ∀ δ : Fin s → ℤ, MeasurableSet (openSubCell δ) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hdisj : Set.Pairwise (↑boxOffsets) fun δ₁ δ₂ ↦
      Disjoint (openSubCell δ₁) (openSubCell δ₂) := by
    intro δ₁ _ δ₂ _ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext i
    have h1 := hx₁ i (mem_univ i)
    have h2 := hx₂ i (mem_univ i)
    simp only [mem_Ioo, gridPoint_apply, Pi.add_apply, Int.cast_add] at h1 h2
    have hsub : (2 * ((j i : ℝ) + (δ₁ i : ℝ)) + 1) / (2 * (k : ℝ)) -
        (2 * ((j i : ℝ) + (δ₂ i : ℝ)) + 1) / (2 * (k : ℝ)) =
        ((δ₁ i : ℝ) - (δ₂ i : ℝ)) / (k : ℝ) := by
      field_simp; ring
    have h2a : 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by
      field_simp; ring
    have hdiff : |(2 * ((j i : ℝ) + (δ₁ i : ℝ)) + 1) / (2 * (k : ℝ)) -
        (2 * ((j i : ℝ) + (δ₂ i : ℝ)) + 1) / (2 * (k : ℝ))| < 1 / (k : ℝ) := by
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h2a]
    rw [hsub, abs_div, abs_of_pos hk_pos, div_lt_div_iff_of_pos_right hk_pos, abs_lt] at hdiff
    have hd1 : δ₁ i - δ₂ i < 1 := by exact_mod_cast hdiff.2
    have hd2 : -1 < δ₁ i - δ₂ i := by exact_mod_cast hdiff.1
    omega
  have hunion_ae : (⋃ δ ∈ boxOffsets, openSubCell δ) =ᵐ[volume] scaledBox := by
    have hbi : (⋃ δ ∈ boxOffsets, openSubCell δ) =ᵐ[volume]
        (⋃ δ ∈ boxOffsets, cubeCell k (gridPoint k (j + δ))) :=
      EventuallyEqSet.biUnion boxOffsets.finite_toSet fun δ _ ↦ hae_sub δ
    have h_eq : (⋃ δ ∈ boxOffsets, cubeCell k (gridPoint k (j + δ))) = scaledBox := by
      ext x
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨δ, hδ, hx⟩
        intro i _
        have hδi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hδ i)
        have hxi := (mem_cubeCell_iff.mp hx) i
        simp only [gridPoint_apply, Pi.add_apply, Int.cast_add] at hxi ⊢
        have hL_real : (L : ℝ) = 2 * (p : ℝ) + 1 := by exact_mod_cast hL_eq
        have hδ_lo : -(p : ℝ) ≤ (δ i : ℝ) := by exact_mod_cast hδi.1
        have hδ_hi : (δ i : ℝ) ≤ (p : ℝ) := by exact_mod_cast hδi.2
        have hl1 : (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) - (L : ℝ) / (2 * (k : ℝ)) ≤
            (2 * ((j i : ℝ) + (δ i : ℝ)) + 1) / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ)) := by
          rw [hL_real]
          have : -(p : ℝ) / (k : ℝ) ≤ (δ i : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right hδ_lo hk_pos.le
          have hlin : (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) -
              (2 * (p : ℝ) + 1) / (2 * (k : ℝ)) =
              (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ)) +
              -(p : ℝ) / (k : ℝ) := by
            field_simp; ring
          have hlin2 : (2 * ((j i : ℝ) + (δ i : ℝ)) + 1) / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ)) =
              (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ)) +
              (δ i : ℝ) / (k : ℝ) := by
            field_simp; ring
          linarith
        have hr1 : (2 * ((j i : ℝ) + (δ i : ℝ)) + 1) / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) ≤
            (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) + (L : ℝ) / (2 * (k : ℝ)) := by
          rw [hL_real]
          have : (δ i : ℝ) / (k : ℝ) ≤ (p : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right hδ_hi hk_pos.le
          have hlin : (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) +
              (2 * (p : ℝ) + 1) / (2 * (k : ℝ)) =
              (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) +
              (p : ℝ) / (k : ℝ) := by
            field_simp; ring
          have hlin2 : (2 * ((j i : ℝ) + (δ i : ℝ)) + 1) / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) =
              (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) +
              (δ i : ℝ) / (k : ℝ) := by
            field_simp; ring
          linarith
        exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      · intro hx
        let δ : Fin s → ℤ := fun i ↦ min (max (⌊x i * (k : ℝ)⌋ - j i) (-(p : ℤ))) (p : ℤ)
        have hδ_mem : δ ∈ boxOffsets := by
          rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_Icc]
          dsimp only [δ]
          omega
        refine ⟨δ, hδ_mem, ?_⟩
        rw [mem_cubeCell_iff]
        intro i
        have hxi : x i ∈ Icc (gridPoint k j i - (L : ℝ) / (2 * (k : ℝ)))
            (gridPoint k j i + (L : ℝ) / (2 * (k : ℝ))) := hx i (mem_univ i)
        have hL_real : (L : ℝ) = 2 * (p : ℝ) + 1 := by exact_mod_cast hL_eq
        have hleft_box : gridPoint k j i - (L : ℝ) / (2 * (k : ℝ)) =
            ((j i : ℝ) - (p : ℝ)) / (k : ℝ) := by
          simp only [gridPoint_apply, hL_real]; field_simp; ring
        have hright_box : gridPoint k j i + (L : ℝ) / (2 * (k : ℝ)) =
            ((j i : ℝ) + (p : ℝ) + 1) / (k : ℝ) := by
          simp only [gridPoint_apply, hL_real]; field_simp; ring
        simp only [mem_Icc, hleft_box, hright_box] at hxi
        rw [div_le_iff₀ hk_pos, le_div_iff₀ hk_pos] at hxi
        have hleft_cell : gridPoint k (j + δ) i - 1 / (2 * (k : ℝ)) =
            ((j i : ℝ) + (δ i : ℝ)) / (k : ℝ) := by
          simp only [gridPoint_apply, Pi.add_apply, Int.cast_add]; field_simp; ring
        have hright_cell : gridPoint k (j + δ) i + 1 / (2 * (k : ℝ)) =
            ((j i : ℝ) + (δ i : ℝ) + 1) / (k : ℝ) := by
          simp only [gridPoint_apply, Pi.add_apply, Int.cast_add]; field_simp; ring
        rw [hleft_cell, hright_cell, div_le_iff₀ hk_pos, le_div_iff₀ hk_pos]
        have hfl_le : ((⌊x i * (k : ℝ)⌋ : ℤ) : ℝ) ≤ x i * (k : ℝ) := Int.floor_le _
        have hlt_fl : x i * (k : ℝ) < ((⌊x i * (k : ℝ)⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
        dsimp only [δ]
        by_cases hlow : ⌊x i * (k : ℝ)⌋ - j i < -(p : ℤ)
        · have hmin : min (max (⌊x i * (k : ℝ)⌋ - j i) (-(p : ℤ))) (p : ℤ) = -(p : ℤ) := by omega
          rw [hmin, Int.cast_neg, Int.cast_natCast]
          have hfl_upper : (⌊x i * (k : ℝ)⌋ : ℝ) ≤ (j i : ℝ) - (p : ℝ) - 1 := by
            have : ⌊x i * (k : ℝ)⌋ ≤ j i - (p : ℤ) - 1 := by omega
            exact_mod_cast this
          constructor <;> linarith
        · by_cases hhigh : (p : ℤ) < ⌊x i * (k : ℝ)⌋ - j i
          · have hmin : min (max (⌊x i * (k : ℝ)⌋ - j i) (-(p : ℤ))) (p : ℤ) = (p : ℤ) := by omega
            rw [hmin, Int.cast_natCast]
            have hfl_lower : (j i : ℝ) + (p : ℝ) + 1 ≤ (⌊x i * (k : ℝ)⌋ : ℝ) := by
              have : j i + (p : ℤ) + 1 ≤ ⌊x i * (k : ℝ)⌋ := by omega
              exact_mod_cast this
            constructor <;> linarith
          · have hmin : min (max (⌊x i * (k : ℝ)⌋ - j i) (-(p : ℤ))) (p : ℤ) =
                ⌊x i * (k : ℝ)⌋ - j i := by omega
            rw [hmin, Int.cast_sub]
            constructor <;> linarith
    rwa [← h_eq]
  have h_open_eq : ∀ δ ∈ boxOffsets,
      ∫ x in cubeCell k (gridPoint k (j + δ)), zeroExt g x =
        ∫ x in openSubCell δ, zeroExt g x := fun δ _ ↦
    setIntegral_congr_set (hae_sub δ).symm
  rw [setIntegral_congr_set hunion_ae.symm,
    MeasureTheory.integral_biUnion_finset boxOffsets (fun δ _ ↦ hmeas_open δ) hdisj
      (fun _ _ ↦ (integrable_zeroExt hg).integrableOn)]
  exact Finset.sum_congr rfl fun δ hδ ↦ (h_open_eq δ hδ).symm

/-- **Lemma 6** (`lemma:expectation`, `paper.tex:1231-1239`, Appendix C.4 `paper.tex:2370-2422`):
for $g \in L_1([0, 1]^s)$, an odd integer $\lambda \in \{\pm(2i+1) : i \in \mathbb{N}_0\}$,
$k \ge 2$, and $m \ge (|\lambda| - 1)/2$,
$$\mathbb{E}\!\left[\frac{1}{k^s}\sum_{c \in \mathfrak{C}_{m,k}} \bar{g}(c + \lambda U_c)\right]
  = \int_{[0, 1]^s} g(u)\, \mathrm{d}u.$$ -/
theorem lemma_expectation {s m k : ℕ} {lam : ℤ} {g : (Fin s → ℝ) → ℝ}
    (hg : IntegrableOn g (QMC.unitCube s)) (hl : Odd lam) (hk : 2 ≤ k)
    (hm : (lam.natAbs - 1) / 2 ≤ m) :
    (∫ η, ((k : ℝ) ^ s)⁻¹ *
      ∑ c : gridFinset s m k, zeroExt g (c.1 + (lam : ℝ) • η c) ∂stratMeasure s m k) =
      cubeIntegral g := by
  have hk_pos : 0 < k := by omega
  have hint_cell : ∀ c : Fin s → ℝ, Integrable
      (fun u : Fin s → ℝ ↦ zeroExt g (c + (lam : ℝ) • u)) (cellUniformMeasure s k) := by
    intro c
    rw [cellUniformMeasure_eq_smul_restrict hk_pos]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    have hmp : MeasurePreserving (fun u : Fin s → ℝ ↦ c + (lam : ℝ) • u)
        volume (ENNReal.ofReal (((lam.natAbs : ℝ) ^ s)⁻¹) • volume) :=
      ⟨measurable_const.add (measurable_const_smul _), map_add_smul_volume c hl⟩
    have hint_smul : Integrable (zeroExt g)
        (ENNReal.ofReal (((lam.natAbs : ℝ) ^ s)⁻¹) • volume) :=
      (integrable_zeroExt hg).smul_measure ENNReal.ofReal_ne_top
    exact (hmp.integrable_comp_of_integrable hint_smul).mono_measure Measure.restrict_le_self
  have hint_strat : ∀ c : gridFinset s m k,
      Integrable (fun η : StratSample s m k ↦ zeroExt g (c.1 + (lam : ℝ) • η c))
        (stratMeasure s m k) := fun c ↦
    (measurePreserving_eval_stratMeasure hk_pos c).integrable_comp_of_integrable (hint_cell c.1)
  rw [integral_const_mul, integral_finset_sum_aux _ _ (fun c _ ↦ hint_strat c)]
  have heval_c : ∀ c : gridFinset s m k,
      (∫ η : StratSample s m k, zeroExt g (c.1 + (lam : ℝ) • η c) ∂stratMeasure s m k) =
        ∫ u : Fin s → ℝ, zeroExt g (c.1 + (lam : ℝ) • u) ∂cellUniformMeasure s k := fun c ↦
    integral_eval_stratMeasure hk_pos c (hint_cell c.1).aestronglyMeasurable
  simp_rw [heval_c]
  rw [Finset.sum_coe_sort (gridFinset s m k)
      (fun c ↦ ∫ u : Fin s → ℝ, zeroExt g (c + (lam : ℝ) • u) ∂cellUniformMeasure s k),
    gridFinset_def, Finset.sum_image (fun _ _ _ _ h ↦ gridPoint_injective hk_pos h)]
  simp_rw [integral_add_smul_cellUniformMeasure hk_pos hl _ hg]
  rw [← Finset.mul_sum, Finset.sum_comm]
  set p : ℕ := (lam.natAbs - 1) / 2
  set boxOffsets : Finset (Fin s → ℤ) :=
    Fintype.piFinset fun _ : Fin s ↦ Finset.Icc (-(p : ℤ)) (p : ℤ)
  have hinner : ∀ δ ∈ boxOffsets,
      (∑ j ∈ gridIndexFinset s m k,
        ∫ x in cubeCell k (gridPoint k (j + δ)), zeroExt g x) = cubeIntegral g := by
    intro δ hδ
    have hδi : ∀ i : Fin s, -(p : ℤ) ≤ δ i ∧ δ i ≤ (p : ℤ) := fun i ↦
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hδ i)
    have himg : (∑ j ∈ gridIndexFinset s m k,
        ∫ x in cubeCell k (gridPoint k (j + δ)), zeroExt g x) =
        ∑ j' ∈ (gridIndexFinset s m k).image (fun j : Fin s → ℤ ↦ j + δ),
          ∫ x in cubeCell k (gridPoint k j'), zeroExt g x := by
      rw [Finset.sum_image]
      intro _ _ _ _ h
      exact add_right_cancel h
    rw [himg]
    have hsub_zero : gridIndexFinset s 0 k ⊆
        (gridIndexFinset s m k).image (fun j : Fin s → ℤ ↦ j + δ) := by
      intro j' hj'
      rw [Finset.mem_image]
      refine ⟨j' - δ, ?_, sub_add_cancel j' δ⟩
      rw [mem_gridIndexFinset_iff] at hj' ⊢
      intro i
      have hj'i := hj' i
      have hdi := hδi i
      have hpm : (p : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      simp only [Pi.sub_apply]
      omega
    rw [← Finset.sum_subset hsub_zero (fun j' _ hj' ↦
      setIntegral_cubeCell_zeroExt_of_not_mem hk_pos g hj')]
    have himg2 : (∑ j' ∈ gridIndexFinset s 0 k,
        ∫ x in cubeCell k (gridPoint k j'), zeroExt g x) =
        ∑ c ∈ gridFinset s 0 k, ∫ x in cubeCell k c, zeroExt g x := by
      rw [gridFinset_def, Finset.sum_image]
      intro _ _ _ _ h
      exact gridPoint_injective hk_pos h
    rw [himg2]
    have hcongr : ∀ c ∈ gridFinset s 0 k,
        ∫ x in cubeCell k c, zeroExt g x = ∫ x in cubeCell k c, g x :=
      fun c hc ↦ setIntegral_cubeCell_zeroExt_eq hk_pos g hc
    rw [Finset.sum_congr rfl hcongr]
    exact sum_setIntegral_cubeCell_eq_cubeIntegral hk_pos hg
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hcard_box : (boxOffsets.card : ℝ) = (lam.natAbs : ℝ) ^ s := by
    have hL_odd : Odd lam.natAbs := odd_natAbs_of_odd hl
    have hL_eq : lam.natAbs = 2 * p + 1 := by
      rcases hL_odd with ⟨q, hq⟩
      simp only [p, hq]
      omega
    have hcard_nat : boxOffsets.card = (2 * p + 1) ^ s := by
      simp only [boxOffsets, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
    rw [hcard_nat, ← hL_eq]
    norm_cast
  have hL_ne : (lam.natAbs : ℝ) ^ s ≠ 0 := by
    have hpos : 0 < lam.natAbs := (odd_natAbs_of_odd hl).pos
    positivity
  have hk_ne : (k : ℝ) ^ s ≠ 0 := by positivity
  rw [hcard_box]
  field_simp [hk_ne, hL_ne]

end OddDilationExpectation

/-! ### Vanishing-Boundary Estimator, Recovery at $r \in \{1, 2\}$, and Support Truncation -/

section VanishingEstimator

/-- Odd dilation sequence $(\lambda_j)_{j \ge 0} = (1, -1, 3, -3, 5, -5, \dots)$
(`paper.tex:1276`, 0-indexed). -/
def vanishScale (j : ℕ) : ℤ :=
  if Even j then (j : ℤ) + 1 else -(j : ℤ)

theorem vanishScale_def (j : ℕ) :
    vanishScale j = if Even j then (j : ℤ) + 1 else -(j : ℤ) := by
  rw [vanishScale]

theorem odd_vanishScale (j : ℕ) : Odd (vanishScale j) := by
  rw [vanishScale]
  split_ifs with he
  · rcases he with ⟨m, hm⟩
    subst hm
    refine ⟨m, ?_⟩
    push_cast
    ring
  · rcases Nat.not_even_iff_odd.mp he with ⟨m, hm⟩
    subst hm
    refine ⟨-(m : ℤ) - 1, ?_⟩
    push_cast
    ring

theorem vanishScale_injective : Function.Injective vanishScale := by
  intro j₁ j₂ h
  rw [vanishScale, vanishScale] at h
  split_ifs at h with h1 h2 h2 <;> omega

theorem natAbs_vanishScale_div_two (j : ℕ) :
    (vanishScale j).natAbs / 2 = j / 2 := by
  rw [vanishScale]
  split_ifs with he
  · rcases he with ⟨m, hm⟩
    subst hm
    have hcast : (((m + m : ℕ) : ℤ) + 1) = ((m + m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, Int.natAbs_natCast]
    omega
  · rcases Nat.not_even_iff_odd.mp he with ⟨m, hm⟩
    subst hm
    rw [Int.natAbs_neg, Int.natAbs_natCast]

theorem natAbs_vanishScale_sub_one_div_two (j : ℕ) :
    ((vanishScale j).natAbs - 1) / 2 = (vanishScale j).natAbs / 2 := by
  have hodd : Odd (vanishScale j).natAbs := odd_natAbs_of_odd (odd_vanishScale j)
  rcases hodd with ⟨m, hm⟩
  omega

/-- Grid boundary margin $m_r = \max_{1 \le j \le r} |\lambda_j|$ (`paper.tex:1278-1284`):
$m_r = r$ if $r$ is odd, and $m_r = r - 1$ if $r$ is even. -/
def vanishMargin (r : ℕ) : ℕ :=
  if Odd r then r else r - 1

theorem vanishMargin_def (r : ℕ) :
    vanishMargin r = if Odd r then r else r - 1 := by
  rw [vanishMargin]

theorem natAbs_vanishScale_le_vanishMargin {r j : ℕ} (hj : j < r) :
    (vanishScale j).natAbs ≤ vanishMargin r := by
  rw [vanishScale, vanishMargin]
  split_ifs with he hr hr
  · rcases he with ⟨m, hm⟩
    subst hm
    rcases hr with ⟨q, hq⟩
    subst hq
    have hcast : (((m + m : ℕ) : ℤ) + 1) = ((m + m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, Int.natAbs_natCast]
    omega
  · rcases he with ⟨m, hm⟩
    subst hm
    rcases Nat.not_odd_iff_even.mp hr with ⟨q, hq⟩
    subst hq
    have hcast : (((m + m : ℕ) : ℤ) + 1) = ((m + m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, Int.natAbs_natCast]
    omega
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    omega
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    omega

theorem vanishScale_div_two_le_vanishMargin {r j : ℕ} (hj : j < r) :
    (vanishScale j).natAbs / 2 ≤ vanishMargin r :=
  le_trans (Nat.div_le_self _ 2) (natAbs_vanishScale_le_vanishMargin hj)

/-- Transposed Vandermonde matrix $\Gamma_r$ with entries $(\Gamma_r)_{i,j} = \lambda_j^i$
(`paper.tex:1291-1296`). -/
def vanishGammaMatrix (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  (Matrix.vandermonde fun j : Fin r ↦ (vanishScale j.1 : ℝ))ᵀ

/-- Linear combination weight vector $\gamma^{(r)} = \Gamma_r^{-1} e_0$
(`paper.tex:1285-1290`). -/
def vanishCoeffs (r : ℕ) : Fin r → ℝ :=
  (vanishGammaMatrix r)⁻¹.mulVec (fun i : Fin r ↦ if i.1 = 0 then 1 else 0)

theorem isUnit_vanishGammaMatrix (r : ℕ) : IsUnit (vanishGammaMatrix r) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, vanishGammaMatrix, Matrix.det_transpose,
    Matrix.det_vandermonde_ne_zero_iff]
  intro j₁ j₂ (h : (vanishScale j₁.1 : ℝ) = (vanishScale j₂.1 : ℝ))
  have hz : vanishScale j₁.1 = vanishScale j₂.1 := Int.cast_injective h
  exact Fin.ext (@vanishScale_injective j₁.1 j₂.1 hz)

private lemma vanishGammaMatrix_mulVec_vanishCoeffs (r : ℕ) :
    (vanishGammaMatrix r).mulVec (vanishCoeffs r) =
      fun i : Fin r ↦ if i.1 = 0 then 1 else 0 := by
  rw [vanishCoeffs, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_vanishGammaMatrix r)),
    Matrix.one_mulVec]

/-- First moment condition $\sum_{j=0}^{r-1} \gamma^{(r)}_j = 1$ for $r \ge 1$
(`paper.tex:1403`). -/
theorem sum_vanishCoeffs_eq_one {r : ℕ} (hr : 1 ≤ r) :
    ∑ j : Fin r, vanishCoeffs r j = 1 := by
  have h0 := congrFun (vanishGammaMatrix_mulVec_vanishCoeffs r) ⟨0, hr⟩
  simp only [Matrix.mulVec, dotProduct, vanishGammaMatrix, Matrix.transpose_apply,
    Matrix.vandermonde_apply, pow_zero, one_mul, ↓reduceIte] at h0
  exact h0

/-- Higher-order moment annihilation $\sum_{j=0}^{r-1} \gamma^{(r)}_j \lambda_j^m = 0$ for
$1 \le m < r$ (`paper.tex:1403`). -/
theorem sum_vanishCoeffs_mul_pow_eq_zero {r m : ℕ} (hm0 : 1 ≤ m) (hmr : m < r) :
    ∑ j : Fin r, vanishCoeffs r j * (vanishScale j.1 : ℝ) ^ m = 0 := by
  have hm := congrFun (vanishGammaMatrix_mulVec_vanishCoeffs r) ⟨m, hmr⟩
  have hm_ne : m ≠ 0 := by omega
  simp only [Matrix.mulVec, dotProduct, vanishGammaMatrix, Matrix.transpose_apply,
    Matrix.vandermonde_apply, hm_ne, ↓reduceIte] at hm
  simpa only [mul_comm] using hm

/-- Cell-level vanishing estimator $g_{r,c}(u) := \sum_{j=0}^{r-1} \gamma^{(r)}_j
\bar{f}(c + \lambda_j u)$ (`eq:Taylor_gcr`, `paper.tex:1302-1306`). -/
def vanishCellEval {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) : ℝ :=
  ∑ j : Fin r, vanishCoeffs r j * zeroExt f (c + (vanishScale j.1 : ℝ) • u)

theorem vanishCellEval_apply {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) :
    vanishCellEval r f c u =
      ∑ j : Fin r, vanishCoeffs r j * zeroExt f (c + (vanishScale j.1 : ℝ) • u) := by
  rw [vanishCellEval]

/-- Vanishing-boundary stratified estimator $\widehat{\mathcal{I}}^0_{r,k}(f) :=
k^{-s} \sum_{c \in \mathfrak{C}_{m_r,k}} g_{r,c}(U_c)$ (`eq:est_vanish`,
`paper.tex:1309-1314`). -/
def estVanish {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (η : StratSample s (vanishMargin r) k) : ℝ :=
  ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s (vanishMargin r) k, vanishCellEval r f c.1 (η c)

theorem estVanish_apply {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (η : StratSample s (vanishMargin r) k) :
    estVanish r k f η =
      ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s (vanishMargin r) k, vanishCellEval r f c.1 (η c) := by
  rw [estVanish]

/-- Restriction of a padded stratified sample `η : StratSample s m k` to the interior grid
`gridFinset s 0 k`. -/
def restrictStratSample {s m k : ℕ} (η : StratSample s m k) : StratSample s 0 k :=
  fun c ↦ η ⟨c.1, gridFinset_mono (Nat.zero_le m) c.2⟩

private lemma zeroExt_add_unit_eq_zero_of_not_mem_zeroGrid {s k : ℕ} (hk : 1 ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr 1 f)
    {c u : Fin s → ℝ} (hc : c ∈ gridFinset s 1 k) (hc0 : c ∉ gridFinset s 0 k)
    (hu : u ∈ localCube s k) :
    zeroExt f (c + u) = 0 := by
  have hf' := isVanishingCr_iff.mp hf
  by_cases hmem : c + u ∈ QMC.unitCube s
  · rw [zeroExt_of_mem f hmem]
    have hfr : c + u ∈ frontier (QMC.unitCube s) := by
      rw [mem_frontier_unitCube_iff hmem]
      rcases mem_gridFinset_iff.mp hc with ⟨j, hj, hc_eq⟩
      have hj0 : j ∉ gridIndexFinset s 0 k := fun hj0 ↦
        hc0 (mem_gridFinset_iff.mpr ⟨j, hj0, hc_eq⟩)
      rw [mem_gridIndexFinset_iff] at hj hj0
      push Not at hj0
      rcases hj0 with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hji := hj i
      have hui := (mem_localCube_iff.mp hu) i
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hcu_cube : c i + u i ∈ Icc (0 : ℝ) 1 := by
        rw [QMC.unitCube_def] at hmem
        simpa only [Pi.add_apply] using hmem i (mem_univ i)
      simp only [Pi.add_apply]
      by_cases hneg : j i < 0
      · left
        have hj_eq : j i = -1 := by omega
        have hleft : c i + u i ≤ 0 := by
          rw [← hc_eq]
          simp only [gridPoint_apply, hj_eq]
          have : (2 * ((-1 : ℤ) : ℝ) + 1) / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 0 := by
            push_cast; field_simp; ring
          linarith [hui.2]
        linarith [hcu_cube.1]
      · right
        have hj_eq : j i = (k : ℤ) := by
          have := hi (by omega)
          omega
        have hright : (1 : ℝ) ≤ c i + u i := by
          rw [← hc_eq]
          simp only [gridPoint_apply, hj_eq]
          have : (2 * ((k : ℤ) : ℝ) + 1) / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ)) = 1 := by
            push_cast; field_simp; ring
          linarith [hui.1]
        linarith [hcu_cube.2]
    have hdeg0 : (0 : MultiIndex s).degree ≤ 1 := by
      rw [MultiIndex.degree_zero]; exact Nat.zero_le 1
    have h0 := hf'.2 0 hdeg0 (c + u) hfr
    simpa only [partialDerivCube_zero] using h0
  · exact zeroExt_of_not_mem f hmem

private lemma neg_mem_localCube {s k : ℕ} {u : Fin s → ℝ} (hu : u ∈ localCube s k) :
    -u ∈ localCube s k := by
  rw [mem_localCube_iff] at hu ⊢
  intro i
  simp only [Pi.neg_apply]
  exact ⟨by linarith [(hu i).2], by linarith [(hu i).1]⟩

private lemma sum_subtype_eq_sum_sub {α : Type*} [AddCommMonoid α] {s m₀ m k : ℕ}
    (hsub : gridFinset s m₀ k ⊆ gridFinset s m k)
    (g : gridFinset s m k → α)
    (hg0 : ∀ c : gridFinset s m k, c.1 ∉ gridFinset s m₀ k → g c = 0) :
    ∑ c : gridFinset s m k, g c =
      ∑ c : gridFinset s m₀ k, g ⟨c.1, hsub c.2⟩ := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun c : gridFinset s m k ↦ c.1 ∈ gridFinset s m₀ k)
    (fun c _ hne ↦ by_contra fun hc0 ↦ hne (hg0 c hc0))]
  symm
  refine Finset.sum_nbij
    (fun c : gridFinset s m₀ k ↦ (⟨c.1, hsub c.2⟩ : gridFinset s m k))
    (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
    (fun c₁ _ c₂ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun c hc ↦ ⟨⟨c.1, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Recovery of Haber's first estimator at $r = 1$ (`paper.tex:1316`). -/
theorem estVanish_one_eq_haberI {s k : ℕ} (hk : 1 ≤ k) {f : (Fin s → ℝ) → ℝ}
    (hf : IsVanishingCr 1 f) {η : StratSample s (vanishMargin 1) k}
    (hη : ∀ c : gridFinset s (vanishMargin 1) k, η c ∈ localCube s k) :
    estVanish 1 k f η = haberI k f (restrictStratSample η) := by
  have hm1 : vanishMargin 1 ≤ 1 := by simp [vanishMargin]
  have hcoeff0 : vanishCoeffs 1 0 = 1 := by
    have hs := sum_vanishCoeffs_eq_one (r := 1) le_rfl
    simpa using hs
  have hscale0 : (vanishScale 0 : ℝ) = 1 := by simp [vanishScale]
  rw [estVanish_apply, haberI_apply]
  congr 1
  have hsub : gridFinset s 0 k ⊆ gridFinset s (vanishMargin 1) k :=
    gridFinset_mono (Nat.zero_le _)
  rw [sum_subtype_eq_sum_sub hsub]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [vanishCellEval_apply, Fin.sum_univ_one, Fin.val_zero, hcoeff0, hscale0, one_smul,
      one_mul, restrictStratSample]
    have hmem_cube : c.1 + η ⟨c.1, hsub c.2⟩ ∈ QMC.unitCube s := by
      refine cubeCell_subset_unitCube hk c.2 ?_
      rw [mem_cubeCell_iff]
      intro i
      have hui := (mem_localCube_iff.mp (hη ⟨c.1, hsub c.2⟩)) i
      simp only [Pi.add_apply]
      exact ⟨by linarith [hui.1], by linarith [hui.2]⟩
    exact zeroExt_of_mem f hmem_cube
  · intro c hc0
    simp only [vanishCellEval_apply, Fin.sum_univ_one, Fin.val_zero, hcoeff0, hscale0, one_smul,
      one_mul]
    exact zeroExt_add_unit_eq_zero_of_not_mem_zeroGrid hk hf (gridFinset_mono hm1 c.2) hc0 (hη c)

/-- Recovery of Haber's second (antithetic) estimator at $r = 2$ (`paper.tex:1316`). -/
theorem estVanish_two_eq_haberII {s k : ℕ} (hk : 1 ≤ k) {f : (Fin s → ℝ) → ℝ}
    (hf : IsVanishingCr 2 f) {η : StratSample s (vanishMargin 2) k}
    (hη : ∀ c : gridFinset s (vanishMargin 2) k, η c ∈ localCube s k) :
    estVanish 2 k f η = haberII k f (restrictStratSample η) := by
  have hm2 : vanishMargin 2 ≤ 1 := by decide
  have hf' := isVanishingCr_iff.mp hf
  have hf1 : IsVanishingCr 1 f :=
    isVanishingCr_iff.mpr ⟨hf'.1.of_le (by norm_cast), fun α hα u hu ↦ hf'.2 α (by omega) u hu⟩
  have hsum0 : vanishCoeffs 2 0 + vanishCoeffs 2 1 = 1 := by
    have hs := sum_vanishCoeffs_eq_one (r := 2) (by omega)
    simpa [Fin.sum_univ_two] using hs
  have hsum1 : vanishCoeffs 2 0 * 1 + vanishCoeffs 2 1 * (-1) = 0 := by
    have hs := sum_vanishCoeffs_mul_pow_eq_zero (r := 2) (m := 1) le_rfl (by omega)
    simpa [Fin.sum_univ_two, vanishScale] using hs
  have hc0 : vanishCoeffs 2 0 = 1 / 2 := by linarith
  have hc1 : vanishCoeffs 2 1 = 1 / 2 := by linarith
  have hs0 : (vanishScale 0 : ℝ) = 1 := by simp [vanishScale]
  have hs1 : (vanishScale 1 : ℝ) = -1 := by simp [vanishScale]
  rw [estVanish_apply, haberII_apply]
  congr 1
  have hsub : gridFinset s 0 k ⊆ gridFinset s (vanishMargin 2) k :=
    gridFinset_mono (Nat.zero_le _)
  rw [sum_subtype_eq_sum_sub hsub]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [vanishCellEval_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hc0, hc1, hs0,
      hs1, one_smul, neg_one_smul, restrictStratSample, symCell_apply]
    have hplus_cube : c.1 + η ⟨c.1, hsub c.2⟩ ∈ QMC.unitCube s := by
      refine cubeCell_subset_unitCube hk c.2 ?_
      rw [mem_cubeCell_iff]
      intro i
      have hui := (mem_localCube_iff.mp (hη ⟨c.1, hsub c.2⟩)) i
      simp only [Pi.add_apply]
      exact ⟨by linarith [hui.1], by linarith [hui.2]⟩
    have hminus_cube : c.1 + -η ⟨c.1, hsub c.2⟩ ∈ QMC.unitCube s := by
      refine cubeCell_subset_unitCube hk c.2 ?_
      rw [mem_cubeCell_iff]
      intro i
      have hui := (mem_localCube_iff.mp (hη ⟨c.1, hsub c.2⟩)) i
      simp only [Pi.add_apply, Pi.neg_apply]
      exact ⟨by linarith [hui.2], by linarith [hui.1]⟩
    rw [zeroExt_of_mem f hplus_cube, zeroExt_of_mem f hminus_cube, ← sub_eq_add_neg]
    ring
  · intro c hc0_mem
    simp only [vanishCellEval_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hc0, hc1, hs0,
      hs1, one_smul, neg_one_smul]
    have hc1_mem : c.1 ∈ gridFinset s 1 k := gridFinset_mono hm2 c.2
    rw [zeroExt_add_unit_eq_zero_of_not_mem_zeroGrid hk hf1 hc1_mem hc0_mem (hη c),
      zeroExt_add_unit_eq_zero_of_not_mem_zeroGrid hk hf1 hc1_mem hc0_mem
        (neg_mem_localCube (hη c))]
    ring

/-- Random count of active function evaluations falling inside the unit cube $[0, 1]^s$ for
$\widehat{\mathcal{I}}^0_{r,k}$ (`paper.tex:1330-1332`). -/
def inCubeEvalCount {s : ℕ} (r k : ℕ) (η : StratSample s (vanishMargin r) k) : ℕ :=
  ∑ c : gridFinset s (vanishMargin r) k, ∑ j : Fin r,
    have := Classical.propDecidable (c.1 + (vanishScale j.1 : ℝ) • η c ∈ QMC.unitCube s)
    if c.1 + (vanishScale j.1 : ℝ) • η c ∈ QMC.unitCube s then 1 else 0

theorem inCubeEvalCount_apply {s : ℕ} (r k : ℕ) (η : StratSample s (vanishMargin r) k)
    [∀ (c : gridFinset s (vanishMargin r) k) (j : Fin r),
      Decidable (c.1 + (vanishScale j.1 : ℝ) • η c ∈ QMC.unitCube s)] :
    inCubeEvalCount r k η =
      ∑ c : gridFinset s (vanishMargin r) k, ∑ j : Fin r,
        if c.1 + (vanishScale j.1 : ℝ) • η c ∈ QMC.unitCube s then 1 else 0 := by
  rw [inCubeEvalCount]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : c.1 + (vanishScale j.1 : ℝ) • η c ∈ QMC.unitCube s <;> simp [h]

/-- Expected number of active in-cube evaluations equals $r k^s$ (`paper.tex:1331-1332`). -/
theorem integral_inCubeEvalCount {s r k : ℕ} (hk : 2 ≤ k) :
    (∫ η, (inCubeEvalCount r k η : ℝ) ∂stratMeasure s (vanishMargin r) k) =
      (r : ℝ) * (k : ℝ) ^ s := by
  classical
  have hk_pos : 0 < k := by omega
  have hcast : ∀ η : StratSample s (vanishMargin r) k,
      (inCubeEvalCount r k η : ℝ) =
        (k : ℝ) ^ s * ∑ j : Fin r,
          ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s (vanishMargin r) k,
            zeroExt (fun _ : Fin s → ℝ ↦ (1 : ℝ)) (c.1 + (vanishScale j.1 : ℝ) • η c) := by
    intro η
    rw [inCubeEvalCount_apply, Nat.cast_sum]
    simp_rw [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, zeroExt_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk_ne : (k : ℝ) ^ s ≠ 0 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
  simp_rw [hcast]
  have hint_one : IntegrableOn (fun _ : Fin s → ℝ ↦ (1 : ℝ)) (QMC.unitCube s) :=
    continuousOn_const.integrableOn_compact isCompact_unitCube
  have hint_j : ∀ j : Fin r,
      Integrable (fun η : StratSample s (vanishMargin r) k ↦
        ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s (vanishMargin r) k,
          zeroExt (fun _ : Fin s → ℝ ↦ (1 : ℝ)) (c.1 + (vanishScale j.1 : ℝ) • η c))
        (stratMeasure s (vanishMargin r) k) := by
    intro j
    refine Integrable.const_mul (integrable_finset_sum_aux _ _ fun c _ ↦ ?_) _
    have hcell : Integrable (fun u : Fin s → ℝ ↦
        zeroExt (fun _ : Fin s → ℝ ↦ (1 : ℝ)) (c.1 + (vanishScale j.1 : ℝ) • u))
        (cellUniformMeasure s k) := by
      rw [cellUniformMeasure_eq_smul_restrict hk_pos]
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      have hmeas_cube : MeasurableSet (QMC.unitCube s) := by
        rw [QMC.unitCube_def]
        exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      have hmeas_fn : Measurable (fun u : Fin s → ℝ ↦
          zeroExt (fun _ : Fin s → ℝ ↦ (1 : ℝ)) (c.1 + (vanishScale j.1 : ℝ) • u)) := by
        have hind : zeroExt (fun _ : Fin s → ℝ ↦ (1 : ℝ)) = (QMC.unitCube s).indicator 1 := by
          ext x; by_cases hx : x ∈ QMC.unitCube s <;> simp [hx]
        rw [hind]
        exact (measurable_const.indicator hmeas_cube).comp
          (measurable_const.add (measurable_const_smul _))
      exact Integrable.mono'
        (integrableOn_const (hs := (isCompact_localCube s k).measure_lt_top.ne) (C := (1 : ℝ)))
        hmeas_fn.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ by
          simp only [zeroExt_apply, Real.norm_eq_abs]
          split_ifs <;> norm_num)
    exact (measurePreserving_eval_stratMeasure hk_pos c).integrable_comp_of_integrable hcell
  rw [integral_const_mul, integral_finset_sum_aux _ _ (fun j _ ↦ hint_j j)]
  have hterm : ∀ j : Fin r,
      (∫ η : StratSample s (vanishMargin r) k,
        ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s (vanishMargin r) k,
          zeroExt (fun _ : Fin s → ℝ ↦ (1 : ℝ)) (c.1 + (vanishScale j.1 : ℝ) • η c)
        ∂stratMeasure s (vanishMargin r) k) = 1 := by
    intro j
    have hm_le : ((vanishScale j.1).natAbs - 1) / 2 ≤ vanishMargin r := by
      rw [natAbs_vanishScale_sub_one_div_two]
      exact vanishScale_div_two_le_vanishMargin j.2
    rw [lemma_expectation hint_one (odd_vanishScale j.1) hk hm_le, cubeIntegral_def,
      setIntegral_const, Measure.real, smul_eq_mul, mul_one]
    have hvol : volume (QMC.unitCube s) = 1 := by
      rw [QMC.unitCube_def, MeasureTheory.volume_pi_pi]
      simp
    simp [hvol]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    mul_comm]

private lemma ae_forall_mem_Ioo_cellUniformMeasure {s k : ℕ} (hk : 0 < k) :
    ∀ᵐ u ∂cellUniformMeasure s k,
      ∀ i : Fin s, u i ∈ Ioo (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ))) := by
  rw [cellUniformMeasure_eq_smul_restrict hk]
  have hae_ioo : (Set.pi Set.univ fun _ : Fin s ↦
      Ioo (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ)))) =ᵐ[volume] localCube s k := by
    rw [MeasureTheory.volume_pi]
    simpa [localCube_def, cubeCell_def] using
      (Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin s ↦ (volume : Measure ℝ))
        (s := Set.univ)
        (f := fun _ : Fin s ↦ -(1 / (2 * (k : ℝ))))
        (g := fun _ : Fin s ↦ 1 / (2 * (k : ℝ))))
  have hae_restrict : ∀ᵐ u ∂volume.restrict (localCube s k),
      ∀ i : Fin s, u i ∈ Ioo (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ))) := by
    rw [ae_restrict_congr_set hae_ioo.symm,
      ae_restrict_iff' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
    exact Filter.Eventually.of_forall fun u hu i ↦ hu i (mem_univ i)
  rw [ae_iff] at hae_restrict ⊢
  rw [smul_apply, hae_restrict, smul_zero]

private lemma zeroExt_add_smul_eq_zero_of_not_mem_truncGrid {s k : ℕ} (hk : 1 ≤ k)
    (f : (Fin s → ℝ) → ℝ) {lam : ℤ} (hl : Odd lam)
    {c u : Fin s → ℝ} (hc : c ∈ gridFinset s ((lam.natAbs) / 2) k → False)
    {m : ℕ} (hcm : c ∈ gridFinset s m k)
    (hu : ∀ i : Fin s, u i ∈ Ioo (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ)))) :
    zeroExt f (c + (lam : ℝ) • u) = 0 := by
  apply zeroExt_of_not_mem
  intro hmem
  rw [QMC.unitCube_def] at hmem
  rcases mem_gridFinset_iff.mp hcm with ⟨j, _, rfl⟩
  set p : ℕ := lam.natAbs / 2
  have hL_odd : Odd lam.natAbs := odd_natAbs_of_odd hl
  have hL_eq : lam.natAbs = 2 * p + 1 := by
    rcases hL_odd with ⟨q, hq⟩
    simp only [p, hq]
    omega
  have hj_not : j ∉ gridIndexFinset s p k := fun hj ↦
    hc (mem_gridFinset_iff.mpr ⟨j, hj, rfl⟩)
  rw [mem_gridIndexFinset_iff] at hj_not
  push Not at hj_not
  rcases hj_not with ⟨i, hi⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hui := hu i
  have hL_real : (lam.natAbs : ℝ) = 2 * (p : ℝ) + 1 := by exact_mod_cast hL_eq
  have habs_lam : |(lam : ℝ)| = 2 * (p : ℝ) + 1 := by
    rw [← hL_real]
    exact abs_int_cast_eq_natAbs lam
  have hbound : |(lam : ℝ) * u i| < (2 * (p : ℝ) + 1) / (2 * (k : ℝ)) := by
    rw [abs_mul, habs_lam]
    have hu_abs : |u i| < 1 / (2 * (k : ℝ)) := abs_lt.mpr hui
    calc
      (2 * (p : ℝ) + 1) * |u i| < (2 * (p : ℝ) + 1) * (1 / (2 * (k : ℝ))) :=
        mul_lt_mul_of_pos_left hu_abs (by positivity)
      _ = (2 * (p : ℝ) + 1) / (2 * (k : ℝ)) := by ring
  have hcu_cube := hmem i (mem_univ i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gridPoint_apply, mem_Icc] at hcu_cube
  by_cases hneg : j i < -(p : ℤ)
  · have hj_le : (j i : ℝ) ≤ -(p : ℝ) - 1 := by
      have : j i ≤ -(p : ℤ) - 1 := by omega
      exact_mod_cast this
    have hlt0 : (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) + (lam : ℝ) * u i < 0 := by
      have h1 : (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) ≤
          (2 * (-(p : ℝ) - 1) + 1) / (2 * (k : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : (lam : ℝ) * u i < (2 * (p : ℝ) + 1) / (2 * (k : ℝ)) := (abs_lt.mp hbound).2
      have h3 : (2 * (-(p : ℝ) - 1) + 1) / (2 * (k : ℝ)) +
          (2 * (p : ℝ) + 1) / (2 * (k : ℝ)) = 0 := by
        field_simp; ring
      linarith
    linarith [hcu_cube.1]
  · have hk_le : (k : ℤ) + (p : ℤ) ≤ j i := hi (by omega)
    have hj_ge : (k : ℝ) + (p : ℝ) ≤ (j i : ℝ) := by exact_mod_cast hk_le
    have hgt1 : (1 : ℝ) < (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) + (lam : ℝ) * u i := by
      have h1 : (2 * ((k : ℝ) + (p : ℝ)) + 1) / (2 * (k : ℝ)) ≤
          (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : -((2 * (p : ℝ) + 1) / (2 * (k : ℝ))) < (lam : ℝ) * u i := (abs_lt.mp hbound).1
      have h3 : (2 * ((k : ℝ) + (p : ℝ)) + 1) / (2 * (k : ℝ)) -
          (2 * (p : ℝ) + 1) / (2 * (k : ℝ)) = 1 := by
        field_simp; ring
      linarith
    linarith [hcu_cube.2]

/-- **Section 4.2 support-truncation identity** (`paper.tex:1548-1555`): almost surely,
restricting the $j$-th outer sum from $\mathfrak{C}_{m_r,k}$ to $\mathfrak{C}_{m_j,k}$ with
$m_j = \lfloor |\lambda_j| / 2 \rfloor$ leaves $\widehat{\mathcal{I}}^0_{r,k}(f)$ unchanged. -/
theorem estVanish_eq_sum_truncated {s r k : ℕ} (hk : 1 ≤ k) (f : (Fin s → ℝ) → ℝ) :
    ∀ᵐ η ∂stratMeasure s (vanishMargin r) k,
      estVanish r k f η =
        ∑ j : Fin r, vanishCoeffs r j *
          (((k : ℝ) ^ s)⁻¹ *
            ∑ c : gridFinset s ((vanishScale j.1).natAbs / 2) k,
              zeroExt f
                (c.1 + (vanishScale j.1 : ℝ) •
                  η ⟨c.1, gridFinset_mono (vanishScale_div_two_le_vanishMargin j.2) c.2⟩)) := by
  have hk_pos : 0 < k := by omega
  have hae_open : ∀ᵐ η ∂stratMeasure s (vanishMargin r) k,
      ∀ c : gridFinset s (vanishMargin r) k,
        ∀ i : Fin s, η c i ∈ Ioo (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ))) := by
    rw [ae_all_iff]
    intro c
    exact (measurePreserving_eval_stratMeasure hk_pos c).quasiMeasurePreserving.ae
      (ae_forall_mem_Ioo_cellUniformMeasure hk_pos)
  filter_upwards [hae_open] with η hη
  rw [estVanish_apply]
  simp_rw [vanishCellEval_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]
  congr 2
  have hsub : gridFinset s ((vanishScale j.1).natAbs / 2) k ⊆
      gridFinset s (vanishMargin r) k :=
    gridFinset_mono (vanishScale_div_two_le_vanishMargin j.2)
  exact sum_subtype_eq_sum_sub hsub _ fun c hnot ↦
    zeroExt_add_smul_eq_zero_of_not_mem_truncGrid hk f (odd_vanishScale j.1) hnot c.2 (hη c)

end VanishingEstimator

end Papers.arxiv_2210_01554
