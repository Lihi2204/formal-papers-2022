module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "A
   regularized Newton method for $\ell_q$-norm composite optimization problems",
   arXiv:2203.02957v2, https://arxiv.org/abs/2203.02957v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Core Definitions for HpgSRN (`arXiv:2203.02957v2`)

Core problem definitions, subspace restriction/embedding operators, proximal mapping,
$L$-type stationarity, subspace Hessian and smallest eigenvalue, Algorithm 1 (monotone PG
backtracking), Algorithm 2 (HpgSRN), and Assumptions 1–2 for Yuqia Wu, Shaohua Pan, and
Xiaoqi Yang, *"A regularized Newton method for $\ell_q$-norm composite optimization problems"*,
`arXiv:2203.02957v2`.

## Main declarations

- `Papers.arxiv_2203_02957.psi`, `lqQuasiNormPow`, `objective`: the smooth loss $\psi(x)=f(Ax)$,
  $\ell_q$-penalty $g(x)=\|x\|_q^q$, and composite objective $F(x)=\psi(x)+\lambda g(x)$.
- `Papers.arxiv_2203_02957.support`, `signVec`, `minAbsNonzero`: support, sign vector, and
  minimum nonzero coordinate magnitude $|x|_{\min}$.
- `Papers.arxiv_2203_02957.embedSubspace`, `restrictSubspace`, `psiSub`, `gSub`,
  `objectiveSub`: subspace embedding/restriction and reduced objective $F_S$.
- `Papers.arxiv_2203_02957.proxMap`: set-valued proximal map via `TauCeti.moreauYosidaResolvent`.
- `Papers.arxiv_2203_02957.IsCriticalPoint`, `IsLStationary`, `IsEpsLStationary`:
  stationarity notions (Definition 2.4).
- `Papers.arxiv_2203_02957.minEig`, `hessianSub`, `zetaSub`, `regHessianSub`: subspace Hessian,
  Rayleigh minimum eigenvalue, regularization shift $\zeta$, and regularized Hessian $G$.
- `Papers.arxiv_2203_02957.IsPGBacktrackingStep`, `HpgSRNSequence`, `CurveRatioCondition`:
  Algorithm 1, Algorithm 2, and Assumption 2.
-/

public section

namespace Papers.arxiv_2203_02957

open scoped RealInnerProductSpace NNReal ENNReal
open Filter Topology Set

/-! ### Composite Objective and Basic Vector Operations -/

/-- Smooth composite loss $\psi(x) := f(Ax)$ for $A \in \mathbb{R}^{m \times n}$ and
$f : \mathbb{R}^m \to \mathbb{R}$. -/
noncomputable def psi {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f (Matrix.toEuclideanLin A x)

/-- Definitional unfolding of `psi`. -/
theorem psi_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    psi A f x = f (Matrix.toEuclideanLin A x) := by rfl

/-- The $\ell_q$ quasi-norm penalty $g(x) := \|x\|_q^q = \sum_{i=1}^n |x_i|^q$. -/
noncomputable def lqQuasiNormPow {n : ℕ} (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |x.ofLp i| ^ q

/-- Definitional unfolding of `lqQuasiNormPow`. -/
theorem lqQuasiNormPow_def {n : ℕ} (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lqQuasiNormPow q x = ∑ i : Fin n, |x.ofLp i| ^ q := by rfl

/-- Nonnegativity of `lqQuasiNormPow`. -/
@[simp]
theorem lqQuasiNormPow_nonneg {n : ℕ} (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lqQuasiNormPow q x :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q

/-- Value of `lqQuasiNormPow` at `0` for `q > 0`. -/
@[simp]
theorem lqQuasiNormPow_zero {n : ℕ} {q : ℝ} (hq : 0 < q) :
    lqQuasiNormPow q (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [lqQuasiNormPow_def, Real.zero_rpow hq.ne']

/-- Composite objective $F(x) := f(Ax) + \lambda \|x\|_q^q$ of problem (1.1). -/
noncomputable def objective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  psi A f x + lam * lqQuasiNormPow q x

/-- Definitional unfolding of `objective`. -/
theorem objective_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    objective A f q lam x = psi A f x + lam * lqQuasiNormPow q x := by rfl

/-- Lower bound constant $c_f := \inf_{z \in \mathbb{R}^m} f(z)$. -/
noncomputable def cfVal {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) : ℝ :=
  sInf (Set.range f)

/-- Definitional unfolding of `cfVal`. -/
theorem cfVal_def {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    cfVal f = sInf (Set.range f) := by rfl

/-- Every value of `f` is bounded below by `cfVal f` when `f` is bounded below. -/
theorem cfVal_le {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} (hbdd : BddBelow (Set.range f))
    (z : EuclideanSpace ℝ (Fin m)) : cfVal f ≤ f z :=
  csInf_le hbdd ⟨z, rfl⟩

/-- `objective` is bounded below by `cfVal f` when `f` is bounded below and `lam ≥ 0`. -/
theorem cfVal_le_objective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {q lam : ℝ} (hbdd : BddBelow (Set.range f))
    (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ (Fin n)) :
    cfVal f ≤ objective A f q lam x := by
  rw [objective_def, psi_def]
  linarith [cfVal_le hbdd (Matrix.toEuclideanLin A x),
    mul_nonneg hlam (lqQuasiNormPow_nonneg q x)]

/-- Support $\mathrm{supp}(x) := \{i \in [n] \mid x_i \ne 0\}$ as a `Finset`. -/
noncomputable def support {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ x.ofLp i ≠ 0

/-- Membership characterization for `support`. -/
@[simp]
theorem mem_support_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ support x ↔ x.ofLp i ≠ 0 := by
  classical simp [support]

/-- `support x` is nonempty if and only if `x ≠ 0`. -/
@[simp]
theorem support_nonempty_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    (support x).Nonempty ↔ x ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ h0
    rw [h0] at hi
    simp at hi
  · intro hx
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx
    ext i
    have hi : i ∉ support x := by simp [h]
    simpa using hi

/-- Componentwise sign vector $\mathrm{sign}(x)$ using `Real.sign`. -/
noncomputable def signVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i ↦ Real.sign (x.ofLp i)

/-- Evaluation of `signVec`. -/
@[simp]
theorem signVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    signVec x i = Real.sign (x.ofLp i) := by rfl

/-- Equal sign vectors imply equal supports. -/
theorem support_eq_of_signVec_eq {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : signVec x = signVec y) : support x = support y := by
  ext i
  have hi : Real.sign (x.ofLp i) = Real.sign (y.ofLp i) := congrFun h i
  simp only [mem_support_iff, ne_eq]
  constructor <;> intro h0
  · intro hy
    rw [hy, Real.sign_zero] at hi
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · rw [Real.sign_of_neg hlt] at hi; norm_num at hi
    · rw [Real.sign_of_pos hgt] at hi; norm_num at hi
  · intro hx
    rw [hx, Real.sign_zero] at hi
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · rw [Real.sign_of_neg hlt] at hi; norm_num at hi
    · rw [Real.sign_of_pos hgt] at hi; norm_num at hi

/-- Minimum absolute value of nonzero entries $|x|_{\min} := \min_{i \in \mathrm{supp}(x)}
|x_i|$ (totalized to `0` at `x = 0`; callers guard with `x ≠ 0` or `(support x).Nonempty`). -/
noncomputable def minAbsNonzero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : (support x).Nonempty then (support x).inf' h fun i ↦ |x.ofLp i| else 0

/-- For `x ≠ 0`, `minAbsNonzero x` is the `Finset.inf'` of `|x_i|` over `support x`. -/
theorem minAbsNonzero_eq_inf' {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (h : (support x).Nonempty) :
    minAbsNonzero x = (support x).inf' h fun i ↦ |x.ofLp i| := by
  simp only [minAbsNonzero, h, ↓reduceDIte]

/-- For `x ≠ 0`, `0 < minAbsNonzero x`. -/
theorem minAbsNonzero_pos {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < minAbsNonzero x := by
  have hne := support_nonempty_iff.2 hx
  rw [minAbsNonzero_eq_inf' hne, Finset.lt_inf'_iff]
  intro i hi
  exact abs_pos.2 (mem_support_iff.1 hi)

/-- Lower bound `minAbsNonzero x ≤ |x_i|` for every `i ∈ support x`. -/
theorem minAbsNonzero_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hi : i ∈ support x) : minAbsNonzero x ≤ |x.ofLp i| := by
  have hne : (support x).Nonempty := ⟨i, hi⟩
  rw [minAbsNonzero_eq_inf' hne]
  exact Finset.inf'_le (fun j ↦ |x.ofLp j|) hi

/-- Attainment of `minAbsNonzero x` at some coordinate in `support x`. -/
theorem exists_eq_minAbsNonzero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∃ i ∈ support x, |x.ofLp i| = minAbsNonzero x := by
  have hne := support_nonempty_iff.2 hx
  rw [minAbsNonzero_eq_inf' hne]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hne fun j ↦ |x.ofLp j|
  exact ⟨i, hi, heq.symm⟩

/-- `c < minAbsNonzero x` iff `c < |x_i|` for all `i ∈ support x` (when `x ≠ 0`). -/
theorem lt_minAbsNonzero_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {c : ℝ} :
    c < minAbsNonzero x ↔ ∀ i ∈ support x, c < |x.ofLp i| := by
  have hne := support_nonempty_iff.2 hx
  rw [minAbsNonzero_eq_inf' hne, Finset.lt_inf'_iff]

/-- `c ≤ minAbsNonzero x` iff `c ≤ |x_i|` for all `i ∈ support x` (when `x ≠ 0`). -/
theorem le_minAbsNonzero_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {c : ℝ} :
    c ≤ minAbsNonzero x ↔ ∀ i ∈ support x, c ≤ |x.ofLp i| := by
  have hne := support_nonempty_iff.2 hx
  rw [minAbsNonzero_eq_inf' hne, Finset.le_inf'_iff]

/-- Sublevel set $\mathcal{L}_F(x^0) := \{x \in \mathbb{R}^n \mid F(x) \le F(x^0)\}$. -/
def sublevelSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | objective A f q lam x ≤ objective A f q lam x0}

/-- Membership in `sublevelSet`. -/
@[simp]
theorem mem_sublevelSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {q lam : ℝ}
    {x0 x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sublevelSet A f q lam x0 ↔ objective A f q lam x ≤ objective A f q lam x0 := by rfl

/-! ### Subspace Embedding, Restriction, and Reduced Objective $F_S$ -/

private noncomputable def embedSubspaceFun {n : ℕ} (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if h : i ∈ S then u.ofLp ⟨i, h⟩ else 0

/-- Linear isometry embedding $\mathbb{R}^{|S|} \hookrightarrow \mathbb{R}^n$ by zero-padding
outside $S$. -/
noncomputable def embedSubspace {n : ℕ} (S : Finset (Fin n)) :
    EuclideanSpace ℝ S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap :=
    { toFun := embedSubspaceFun S
      map_add' := fun u v ↦ by
        ext i
        change (if h : i ∈ S then (u + v).ofLp ⟨i, h⟩ else 0) =
          (if h : i ∈ S then u.ofLp ⟨i, h⟩ else 0) + (if h : i ∈ S then v.ofLp ⟨i, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext i
        change (if h : i ∈ S then (c • u).ofLp ⟨i, h⟩ else 0) =
          c * (if h : i ∈ S then u.ofLp ⟨i, h⟩ else 0)
        split_ifs <;> simp }
  norm_map' := fun u ↦ by
    change ‖embedSubspaceFun S u‖ = ‖u‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ S),
        ‖(embedSubspaceFun S u).ofLp x‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hni : i ∉ S := (Finset.mem_filter.1 hi).2
      simp [embedSubspaceFun, hni]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (· ∈ S)) ↦
        (⟨i, (Finset.mem_filter.1 hi).2⟩ : S)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
    · intro j _; exact ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro i hi
      have hmem : i ∈ S := (Finset.mem_filter.1 hi).2
      simp [embedSubspaceFun, hmem]

/-- Coordinate evaluation of `embedSubspace`. -/
@[simp]
theorem embedSubspace_apply {n : ℕ} (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) (i : Fin n) :
    (embedSubspace S u).ofLp i = if h : i ∈ S then u.ofLp ⟨i, h⟩ else 0 := by rfl

/-- Coordinate evaluation of `embedSubspace` on `i ∈ S`. -/
theorem embedSubspace_apply_of_mem {n : ℕ} {S : Finset (Fin n)}
    (u : EuclideanSpace ℝ S) {i : Fin n} (hi : i ∈ S) :
    (embedSubspace S u).ofLp i = u.ofLp ⟨i, hi⟩ := by
  simp [hi]

/-- Coordinate evaluation of `embedSubspace` on `i ∉ S`. -/
theorem embedSubspace_apply_of_notMem {n : ℕ} {S : Finset (Fin n)}
    (u : EuclideanSpace ℝ S) {i : Fin n} (hi : i ∉ S) :
    (embedSubspace S u).ofLp i = 0 := by
  simp [hi]

/-- Continuous linear restriction map $\mathbb{R}^n \to \mathbb{R}^{|S|}$, $x \mapsto x_S$. -/
noncomputable def restrictSubspace {n : ℕ} (S : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : S ↦ x.ofLp i.1
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

/-- Coordinate evaluation of `restrictSubspace`. -/
@[simp]
theorem restrictSubspace_apply {n : ℕ} (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : S) :
    (restrictSubspace S x).ofLp i = x.ofLp i.1 := by rfl

/-- `restrictSubspace S` is a left inverse to `embedSubspace S`. -/
@[simp]
theorem restrictSubspace_embedSubspace {n : ℕ} (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) :
    restrictSubspace S (embedSubspace S u) = u := by
  ext i
  simp [i.2]

/-- `embedSubspace S (restrictSubspace S x) = x` whenever `support x ⊆ S`. -/
theorem embedSubspace_restrictSubspace_eq {n : ℕ} {S : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hS : support x ⊆ S) :
    embedSubspace S (restrictSubspace S x) = x := by
  ext i
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [embedSubspace_apply, hi, ↓reduceDIte]
    by_contra hne
    exact hi (hS (mem_support_iff.2 (Ne.symm hne)))

/-- `restrictSubspace S` is 1-Lipschitz (contractive). -/
theorem norm_restrictSubspace_le {n : ℕ} (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖restrictSubspace S x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have hle : ∑ i : S, ‖x.ofLp i.1‖ ^ 2 ≤ ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 := by
    rw [← Finset.sum_subtype S (fun _ ↦ Iff.rfl) (fun i ↦ ‖x.ofLp i‖ ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  simpa [restrictSubspace_apply] using hle

/-- Adjoint identity $\langle \mathrm{embed}_S u, x \rangle = \langle u, \mathrm{restrict}_S x
\rangle$. -/
theorem inner_embedSubspace {n : ℕ} (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪embedSubspace S u, x⟫ = ⟪u, restrictSubspace S x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Pi.star_apply, embedSubspace_apply, restrictSubspace_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ S),
      x.ofLp i * (if h : i ∈ S then u.ofLp ⟨i, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hni : i ∉ S := (Finset.mem_filter.1 hi).2
    simp [hni]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (· ∈ S)) ↦
      (⟨i, (Finset.mem_filter.1 hi).2⟩ : S)) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
  · intro j _; exact ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  · intro i hi
    have hmem : i ∈ S := (Finset.mem_filter.1 hi).2
    simp [hmem]

/-- Reduced smooth loss $\psi_S(u) := f(A_S u)$ for $u \in \mathbb{R}^{|S|}$. -/
noncomputable def psiSub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) : ℝ :=
  psi A f (embedSubspace S u)

/-- Definitional unfolding of `psiSub`. -/
theorem psiSub_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) :
    psiSub A f S u = psi A f (embedSubspace S u) := by rfl

/-- Reduced $\ell_q$ penalty $g_S(u) := \sum_{i \in S} |u_i|^q$. -/
noncomputable def gSub {n : ℕ} (q : ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) : ℝ :=
  ∑ i : S, |u.ofLp i| ^ q

/-- Definitional unfolding of `gSub`. -/
theorem gSub_def {n : ℕ} (q : ℝ) (S : Finset (Fin n)) (u : EuclideanSpace ℝ S) :
    gSub q S u = ∑ i : S, |u.ofLp i| ^ q := by rfl

/-- Compatibility `lqQuasiNormPow q (embedSubspace S u) = gSub q S u` for `q > 0`. -/
theorem lqQuasiNormPow_embedSubspace {n : ℕ} {q : ℝ} (hq : 0 < q)
    (S : Finset (Fin n)) (u : EuclideanSpace ℝ S) :
    lqQuasiNormPow q (embedSubspace S u) = gSub q S u := by
  rw [lqQuasiNormPow_def, gSub_def]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ S),
      |(embedSubspace S u).ofLp i| ^ q = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hni : i ∉ S := (Finset.mem_filter.1 hi).2
    simp [hni, Real.zero_rpow hq.ne']
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (· ∈ S)) ↦
      (⟨i, (Finset.mem_filter.1 hi).2⟩ : S)) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
  · intro j _; exact ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  · intro i hi
    have hmem : i ∈ S := (Finset.mem_filter.1 hi).2
    simp [hmem]

/-- Reduced composite objective $F_S(u) := \psi_S(u) + \lambda g_S(u)$ of equation (1.3). -/
noncomputable def objectiveSub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) : ℝ :=
  psiSub A f S u + lam * gSub q S u

/-- Definitional unfolding of `objectiveSub`. -/
theorem objectiveSub_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) :
    objectiveSub A f q lam S u = psiSub A f S u + lam * gSub q S u := by rfl

/-- Compatibility `objective ... (embedSubspace S u) = objectiveSub ... S u` for `q > 0`. -/
theorem objective_embedSubspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {q : ℝ} (hq : 0 < q) (lam : ℝ)
    (S : Finset (Fin n)) (u : EuclideanSpace ℝ S) :
    objective A f q lam (embedSubspace S u) = objectiveSub A f q lam S u := by
  rw [objective_def, objectiveSub_def, psiSub_def, lqQuasiNormPow_embedSubspace hq]

/-! ### Proximal Mapping and Stationarity (Section 2) -/

/-- Set-valued proximal mapping $\mathrm{prox}_{\mu h}(x) :=
\arg\min_{z \in \mathbb{R}^n} \{\frac{1}{2\mu}\|z - x\|^2 + h(z)\}$ expressed via the canonical
`TauCeti.moreauYosidaResolvent`. -/
noncomputable def proxMap {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.moreauYosidaResolvent (fun z ↦ (h z : EReal)) (Real.toNNReal μ) x

/-- Definitional unfolding of `proxMap`. -/
theorem proxMap_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxMap h μ x =
      TauCeti.moreauYosidaResolvent (fun z ↦ (h z : EReal)) (Real.toNNReal μ) x := by rfl

/-- Variational characterization of `proxMap` for `μ > 0`. -/
theorem mem_proxMap_iff {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {x y : EuclideanSpace ℝ (Fin n)} :
    y ∈ proxMap h μ x ↔
      ∀ z : EuclideanSpace ℝ (Fin n),
        (2 * μ)⁻¹ * ‖y - x‖ ^ 2 + h y ≤ (2 * μ)⁻¹ * ‖z - x‖ ^ 2 + h z := by
  have hτ : (0 : ℝ≥0) < Real.toNNReal μ := Real.toNNReal_pos.2 hμ
  rw [proxMap_def, TauCeti.mem_moreauYosidaResolvent_iff]
  have hcoe : ∀ z : EuclideanSpace ℝ (Fin n),
      ((edist x z ^ 2 / (2 * (Real.toNNReal μ : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
        ((dist x z ^ 2 / (2 * μ) : ℝ) : EReal) := fun z ↦ by
    have h1 := TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z
    simpa [Real.coe_toNNReal μ hμ.le] using h1
  constructor
  · rintro ⟨_, hmin⟩ z
    have hz := hmin z (edist_ne_top x z)
    rw [hcoe y, hcoe z, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
    have hdy : dist x y = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
    have hdz : dist x z = ‖z - x‖ := by rw [dist_comm, dist_eq_norm]
    rw [hdy, hdz, div_eq_inv_mul, div_eq_inv_mul] at hz
    linarith
  · intro hmin
    refine ⟨edist_ne_top x y, fun z _ ↦ ?_⟩
    rw [hcoe y, hcoe z, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hdy : dist x y = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
    have hdz : dist x z = ‖z - x‖ := by rw [dist_comm, dist_eq_norm]
    rw [hdy, hdz, div_eq_inv_mul, div_eq_inv_mul]
    linarith [hmin z]

/-- Limiting critical point of $F$: $0 \in \partial F(x)$ (Section 2.1). -/
def IsCriticalPoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈
    VariationalAnalysis.limitingSubdiff (fun z ↦ (objective A f q lam z : EReal)) x

/-- Definitional unfolding of `IsCriticalPoint`. -/
theorem isCriticalPoint_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsCriticalPoint A f q lam x =
      ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff
          (fun z ↦ (objective A f q lam z : EReal)) x) := by rfl

/-- $L$-type stationary point of problem (1.1) (Definition 2.4): there exists $\mu > 0$ such that
$x \in \mathrm{prox}_{\mu^{-1}(\lambda g)}(x - \mu^{-1} \nabla \psi(x))$. -/
def IsLStationary {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ μ > 0, x ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) μ⁻¹
    (x - μ⁻¹ • gradient (psi A f) x)

/-- Definitional unfolding of `IsLStationary`. -/
theorem isLStationary_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLStationary A f q lam x =
      (∃ μ > 0, x ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) μ⁻¹
        (x - μ⁻¹ • gradient (psi A f) x)) := by rfl

/-- $\epsilon$-approximate $L$-type stationary point of problem (1.1) (Definition 2.4):
there exist $\mu > 0$ and $z \in \mathrm{prox}_{\mu^{-1}(\lambda g)}(x - \mu^{-1} \nabla
\psi(x))$ with $\mu \|z - x\|_\infty \le \epsilon$. -/
def IsEpsLStationary {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ μ > 0, ∃ z ∈ proxMap (fun w ↦ lam * lqQuasiNormPow q w) μ⁻¹
    (x - μ⁻¹ • gradient (psi A f) x), μ * ‖z.ofLp - x.ofLp‖ ≤ ε

/-- Definitional unfolding of `IsEpsLStationary`. -/
theorem isEpsLStationary_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsLStationary A f q lam ε x =
      (∃ μ > 0, ∃ z ∈ proxMap (fun w ↦ lam * lqQuasiNormPow q w) μ⁻¹
        (x - μ⁻¹ • gradient (psi A f) x), μ * ‖z.ofLp - x.ofLp‖ ≤ ε) := by rfl

/-! ### Subspace Hessian, Smallest Eigenvalue, and Regularized Hessian -/

/-- Minimum Rayleigh quotient $\lambda_{\min}(T) := \inf_{\|v\|=1} \langle Tv, v \rangle$ for a
continuous linear operator $T$ on a real inner product space (equals the smallest eigenvalue for
symmetric $T$ on a nontrivial finite-dimensional space). -/
noncomputable def minEig {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) : ℝ :=
  sInf {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧ r = ⟪T v, v⟫}

/-- Definitional unfolding of `minEig`. -/
theorem minEig_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) :
    minEig T = sInf {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧ r = ⟪T v, v⟫} := by rfl

private theorem rayleigh_bddBelow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) : BddBelow {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧ r = ⟪T v, v⟫} := by
  refine ⟨-‖T‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have h1 : |⟪T v, v⟫| ≤ ‖T‖ := by
    calc |⟪T v, v⟫| ≤ ‖T v‖ * ‖v‖ := abs_real_inner_le_norm (T v) v
      _ ≤ (‖T‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg v)
      _ = ‖T‖ := by rw [hv]; ring
  exact neg_le_of_abs_le h1

/-- Quadratic-form lower bound $\lambda_{\min}(T) \|v\|^2 \le \langle T v, v \rangle$. -/
theorem minEig_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (v : E) : minEig T * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    set w : E := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hle : minEig T ≤ ⟪T w, w⟫ :=
      csInf_le (rayleigh_bddBelow T) ⟨w, hw, rfl⟩
    have hinner : ⟪T w, w⟫ = ⟪T v, v⟫ / ‖v‖ ^ 2 := by
      simp only [w, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      field_simp [hpos.ne']
    rw [hinner, le_div_iff₀ (sq_pos_of_pos hpos)] at hle
    exact hle

/-- Shift invariance $\lambda_{\min}(T + c I) = \lambda_{\min}(T) + c$ on a nontrivial space. -/
theorem minEig_add_smul_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (T : E →L[ℝ] E) (c : ℝ) :
    minEig (T + c • ContinuousLinearMap.id ℝ E) = minEig T + c := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hne : {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧ r = ⟪T v, v⟫}.Nonempty :=
    ⟨⟪T (‖v₀‖⁻¹ • v₀), ‖v₀‖⁻¹ • v₀⟫, ‖v₀‖⁻¹ • v₀,
      by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hv₀).ne'], rfl⟩
  have hne' : {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧
      r = ⟪(T + c • ContinuousLinearMap.id ℝ E) v, v⟫}.Nonempty := by
    obtain ⟨_, v, hv, _⟩ := hne
    exact ⟨_, v, hv, rfl⟩
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_csInf hne ?_
    rintro r ⟨v, hv, rfl⟩
    rw [sub_le_iff_le_add]
    have hle := minEig_mul_norm_sq_le (T + c • ContinuousLinearMap.id ℝ E) v
    rw [hv, one_pow, mul_one, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      hv, one_pow, mul_one, conj_trivial] at hle
    exact hle
  · refine le_csInf hne' ?_
    rintro r ⟨v, hv, rfl⟩
    have hle := minEig_mul_norm_sq_le T v
    rw [hv, one_pow, mul_one] at hle
    rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one, conj_trivial]
    linarith

/-- Weyl Lipschitz inequality $|\lambda_{\min}(T) - \lambda_{\min}(S)| \le \|T - S\|$. -/
theorem abs_minEig_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (T S : E →L[ℝ] E) :
    |minEig T - minEig S| ≤ ‖T - S‖ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hunit : ∃ v : E, ‖v‖ = 1 :=
    ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hv₀).ne']⟩
  have hhalf : ∀ A B : E →L[ℝ] E, minEig A - minEig B ≤ ‖A - B‖ := fun A B ↦ by
    rw [sub_le_comm]
    obtain ⟨v₁, hv₁⟩ := hunit
    refine le_csInf ⟨⟪B v₁, v₁⟫, v₁, hv₁, rfl⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    have h1 := minEig_mul_norm_sq_le A v
    rw [hv, one_pow, mul_one] at h1
    have h2 : ⟪A v, v⟫ - ⟪B v, v⟫ ≤ ‖A - B‖ := by
      calc ⟪A v, v⟫ - ⟪B v, v⟫ = ⟪(A - B) v, v⟫ := by
            rw [sub_apply, inner_sub_left]
        _ ≤ ‖(A - B) v‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (‖A - B‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((A - B).le_opNorm v) (norm_nonneg v)
        _ = ‖A - B‖ := by rw [hv]; ring
    linarith
  rw [abs_le]
  refine ⟨?_, hhalf T S⟩
  have := hhalf S T
  rw [norm_sub_rev] at this
  linarith

/-- Subspace Hessian operator $\nabla^2 F_S(u) : \mathbb{R}^{|S|} \to_L \mathbb{R}^{|S|}$. -/
noncomputable def hessianSub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S :=
  fderiv ℝ (gradient (objectiveSub A f q lam S)) u

/-- Definitional unfolding of `hessianSub`. -/
theorem hessianSub_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) :
    hessianSub A f q lam S u = fderiv ℝ (gradient (objectiveSub A f q lam S)) u := by rfl

/-- Regularization shift $\zeta(u) := [-\lambda_{\min}(\nabla^2 F_S(u))]_+$. -/
noncomputable def zetaSub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) : ℝ :=
  max (-minEig (hessianSub A f q lam S u)) 0

/-- Definitional unfolding of `zetaSub`. -/
theorem zetaSub_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) :
    zetaSub A f q lam S u = max (-minEig (hessianSub A f q lam S u)) 0 := by rfl

/-- `zetaSub` is nonnegative. -/
@[simp]
theorem zetaSub_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) : 0 ≤ zetaSub A f q lam S u :=
  le_max_right _ _

/-- Regularized subspace Hessian
$G_S(u) := \nabla^2 F_S(u) + (b_1 \zeta + b_2 \|\nabla F_S(u)\|^\sigma) I$ from Step 2 (S4). -/
noncomputable def regHessianSub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam b₁ b₂ σ : ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S :=
  hessianSub A f q lam S u +
    (b₁ * zetaSub A f q lam S u +
      b₂ * ‖gradient (objectiveSub A f q lam S) u‖ ^ σ) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)

/-- Definitional unfolding of `regHessianSub`. -/
theorem regHessianSub_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam b₁ b₂ σ : ℝ) (S : Finset (Fin n))
    (u : EuclideanSpace ℝ S) :
    regHessianSub A f q lam b₁ b₂ σ S u =
      hessianSub A f q lam S u +
        (b₁ * zetaSub A f q lam S u +
          b₂ * ‖gradient (objectiveSub A f q lam S) u‖ ^ σ) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S) := by rfl

/-- Minimum eigenvalue bound
$\lambda_{\min}(G_S(u)) \ge (b_1 - 1)\zeta + b_2 \|\nabla F_S(u)\|^\sigma$. -/
theorem le_minEig_regHessianSub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam b₁ b₂ σ : ℝ) {S : Finset (Fin n)}
    (hS : S.Nonempty) (u : EuclideanSpace ℝ S) :
    (b₁ - 1) * zetaSub A f q lam S u + b₂ * ‖gradient (objectiveSub A f q lam S) u‖ ^ σ ≤
      minEig (regHessianSub A f q lam b₁ b₂ σ S u) := by
  have : Nonempty S := hS.to_subtype
  rw [regHessianSub_def, minEig_add_smul_id]
  have hz : -minEig (hessianSub A f q lam S u) ≤ zetaSub A f q lam S u := le_max_left _ _
  linarith

/-! ### Algorithm 1 (PG Backtracking) and Algorithm 2 (HpgSRN) -/

/-- Specification of Algorithm 1: `[xPlus, muPlus] = G(x, mu; tauTilde, alphaTilde, lam)`.
Records the backtracking index `l`, proximal step at `muPlus = tauTilde^l * mu`, sufficient
decrease `F(xPlus) ≤ F(x) - (alphaTilde / 2) ‖xPlus - x‖²`, and minimality of `l` (when `l > 0`,
the previous trial `xPrev` at `muPlus / tauTilde` violated the decrease criterion). -/
def IsPGBacktrackingStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam tauTilde alphaTilde μ : ℝ)
    (x xPlus : EuclideanSpace ℝ (Fin n)) (muPlus : ℝ) : Prop :=
  ∃ l : ℕ,
    muPlus = tauTilde ^ l * μ ∧
    xPlus ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) muPlus⁻¹
      (x - muPlus⁻¹ • gradient (psi A f) x) ∧
    objective A f q lam xPlus ≤ objective A f q lam x - (alphaTilde / 2) * ‖xPlus - x‖ ^ 2 ∧
    (0 < l →
      let muPrev := tauTilde ^ (l - 1) * μ
      ∃ xPrev ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) muPrev⁻¹
        (x - muPrev⁻¹ • gradient (psi A f) x),
        objective A f q lam x - (alphaTilde / 2) * ‖xPrev - x‖ ^ 2 < objective A f q lam xPrev)

/-- Definitional unfolding of `IsPGBacktrackingStep`. -/
theorem isPGBacktrackingStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam tauTilde alphaTilde μ : ℝ)
    (x xPlus : EuclideanSpace ℝ (Fin n)) (muPlus : ℝ) :
    IsPGBacktrackingStep A f q lam tauTilde alphaTilde μ x xPlus muPlus =
      (∃ l : ℕ,
        muPlus = tauTilde ^ l * μ ∧
        xPlus ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) muPlus⁻¹
          (x - muPlus⁻¹ • gradient (psi A f) x) ∧
        objective A f q lam xPlus ≤ objective A f q lam x - (alphaTilde / 2) * ‖xPlus - x‖ ^ 2 ∧
        (0 < l →
          let muPrev := tauTilde ^ (l - 1) * μ
          ∃ xPrev ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) muPrev⁻¹
            (x - muPrev⁻¹ • gradient (psi A f) x),
            objective A f q lam x - (alphaTilde / 2) * ‖xPrev - x‖ ^ 2 <
              objective A f q lam xPrev)) := by rfl

/-- Switching criterion (3.4) in Step 1 (S3) of Algorithm 2:
`sign(x) = sign(xBar)` and `muBar + lam * q * (q - 1) * |x|_min^(q - 2) ≥ (1 / 2) * omegaBar`,
where `omegaBar = muBar + lam * q * (q - 1) * |xBar|_min^(q - 2)`. -/
def SwitchingCondition {n : ℕ} (q lam muBar : ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  signVec x = signVec xBar ∧
    (1 / 2 : ℝ) * (muBar + lam * q * (q - 1) * minAbsNonzero xBar ^ (q - 2)) ≤
      muBar + lam * q * (q - 1) * minAbsNonzero x ^ (q - 2)

/-- Definitional unfolding of `SwitchingCondition`. -/
theorem switchingCondition_def {n : ℕ} (q lam muBar : ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) :
    SwitchingCondition q lam muBar x xBar =
      (signVec x = signVec xBar ∧
        (1 / 2 : ℝ) * (muBar + lam * q * (q - 1) * minAbsNonzero xBar ^ (q - 2)) ≤
          muBar + lam * q * (q - 1) * minAbsNonzero x ^ (q - 2)) := by rfl

/-- An infinite sequence generated by Algorithm 2 (HpgSRN) with $\epsilon = 0$ (no finite
termination, i.e., $x^k \ne \overline{x}^k$ for all $k \in \mathbb{N}$). -/
structure HpgSRNSequence {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ)
    (tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ) where
  /-- Main iterate sequence $\{x^k\}_{k \in \mathbb{N}}$. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Proximal gradient candidate sequence $\{\overline{x}^k\}_{k \in \mathbb{N}}$. -/
  xBar : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Initial step-size sequence $\{\mu_k\} \subseteq [\mu_{\min}, \mu_{\max}]$. -/
  mu : ℕ → ℝ
  /-- Accepted PG backtracking step-size sequence $\{\overline{\mu}_k\}$. -/
  muBar : ℕ → ℝ
  /-- Subspace regularized Newton direction sequence $\{d^k\}_{k \in \mathbb{N}}$. -/
  d : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Armijo backtracking exponent sequence $\{m_k\}_{k \in \mathbb{N}}$. -/
  mStep : ℕ → ℕ
  /-- Parameter bounds of Algorithm 2. -/
  htau : 1 < tauTilde
  halpha : 0 < alphaTilde
  hmuMin : 0 < muMin
  hmuMax : muMin < muMax
  hσ : σ ∈ Set.Ioc (0 : ℝ) (1 / 2)
  hvarrho : varrho ∈ Set.Ioo (0 : ℝ) (1 / 2)
  hβ : β ∈ Set.Ioo (0 : ℝ) 1
  hb₁ : 1 < b₁
  hb₂ : 0 < b₂
  /-- Step 1 (S1): $\mu_k \in [\mu_{\min}, \mu_{\max}]$. -/
  hmu_mem : ∀ k, mu k ∈ Set.Icc muMin muMax
  /-- Step 1 (S1): $[\overline{x}^k, \overline{\mu}_k] = \mathcal{G}(x^k, \mu_k)$. -/
  hpg : ∀ k, IsPGBacktrackingStep A f q lam tauTilde alphaTilde (mu k) (x k) (xBar k) (muBar k)
  /-- Non-termination ($\epsilon = 0$): $x^k \ne \overline{x}^k$ for all $k$. -/
  hne : ∀ k, x k ≠ xBar k
  /-- Step 1 (S3): if switching condition (3.4) fails, take PG step $x^{k+1} = \overline{x}^k$. -/
  hstep1 : ∀ k, ¬ SwitchingCondition q lam (muBar k) (x k) (xBar k) → x (k + 1) = xBar k
  /-- Step 2 (S4): support restriction of Newton direction $d^k_{S_k^c} = 0$. -/
  hd_supp : ∀ k, SwitchingCondition q lam (muBar k) (x k) (xBar k) →
    support (d k) ⊆ support (x k)
  /-- Step 2 (S4): linear system $G^k d^k_{S_k} = -\nabla F_{S_k}(u^k)$. -/
  hd_eq : ∀ k, SwitchingCondition q lam (muBar k) (x k) (xBar k) →
    regHessianSub A f q lam b₁ b₂ σ (support (x k)) (restrictSubspace (support (x k)) (x k))
      (restrictSubspace (support (x k)) (d k)) =
    -gradient (objectiveSub A f q lam (support (x k))) (restrictSubspace (support (x k)) (x k))
  /-- Step 2 (S5): Armijo decrease (3.5) at $m_k$. -/
  harmijo : ∀ k, SwitchingCondition q lam (muBar k) (x k) (xBar k) →
    let S := support (x k)
    let u := restrictSubspace S (x k)
    let du := restrictSubspace S (d k)
    objectiveSub A f q lam S (u + β ^ mStep k • du) ≤
      objectiveSub A f q lam S u +
        varrho * β ^ mStep k * ⟪gradient (objectiveSub A f q lam S) u, du⟫
  /-- Step 2 (S5): minimality of $m_k$. -/
  harmijo_min : ∀ k, SwitchingCondition q lam (muBar k) (x k) (xBar k) →
    ∀ j < mStep k,
      let S := support (x k)
      let u := restrictSubspace S (x k)
      let du := restrictSubspace S (d k)
      objectiveSub A f q lam S u +
        varrho * β ^ j * ⟪gradient (objectiveSub A f q lam S) u, du⟫ <
      objectiveSub A f q lam S (u + β ^ j • du)
  /-- Step 2 (S6): Newton update $x^{k+1} = x^k + \beta^{m_k} d^k$. -/
  hstep2 : ∀ k, SwitchingCondition q lam (muBar k) (x k) (xBar k) →
    x (k + 1) = x k + β ^ mStep k • d k

namespace HpgSRNSequence

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}

/-- Index set $\mathcal{K}_2 := \{k \in \mathbb{N} \mid x^{k+1}$ is generated by Step 2$\}$. -/
def K2 (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    Set ℕ :=
  {k | SwitchingCondition q lam (seq.muBar k) (seq.x k) (seq.xBar k)}

/-- Index set $\mathcal{K}_1 := \mathbb{N} \setminus \mathcal{K}_2$. -/
def K1 (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    Set ℕ :=
  (seq.K2)ᶜ

/-- Membership in `K2`. -/
@[simp]
theorem mem_K2_iff
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) {k : ℕ} :
    k ∈ seq.K2 ↔ SwitchingCondition q lam (seq.muBar k) (seq.x k) (seq.xBar k) := by rfl

/-- Membership in `K1`. -/
@[simp]
theorem mem_K1_iff
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) {k : ℕ} :
    k ∈ seq.K1 ↔ ¬ SwitchingCondition q lam (seq.muBar k) (seq.x k) (seq.xBar k) := by rfl

/-- Step-size $\alpha_k := \beta^{m_k}$ for Step 2. -/
noncomputable def alpha
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : ℝ :=
  β ^ seq.mStep k

/-- Definitional unfolding of `alpha`. -/
theorem alpha_def
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : seq.alpha k = β ^ seq.mStep k := by rfl

/-- `0 < seq.alpha k`. -/
theorem alpha_pos
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : 0 < seq.alpha k :=
  pow_pos seq.hβ.1 _

/-- `seq.alpha k ≤ 1`. -/
theorem alpha_le_one
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : seq.alpha k ≤ 1 :=
  pow_le_one₀ seq.hβ.1.le seq.hβ.2.le

/-- Support $S_k := \mathrm{supp}(x^k)$. -/
noncomputable abbrev supp
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : Finset (Fin n) :=
  support (seq.x k)

/-- Reduced iterate $u^k := x^k_{S_k}$. -/
noncomputable abbrev u
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : EuclideanSpace ℝ (seq.supp k) :=
  restrictSubspace (seq.supp k) (seq.x k)

/-- Reduced Newton direction $d^k_{S_k}$. -/
noncomputable abbrev dSub
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : EuclideanSpace ℝ (seq.supp k) :=
  restrictSubspace (seq.supp k) (seq.d k)

/-- Subspace gradient $r^k := \nabla F_{S_k}(u^k)$. -/
noncomputable abbrev r
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : EuclideanSpace ℝ (seq.supp k) :=
  gradient (objectiveSub A f q lam (seq.supp k)) (seq.u k)

/-- Subspace Hessian $H^k := \nabla^2 F_{S_k}(u^k)$. -/
noncomputable abbrev H
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : EuclideanSpace ℝ (seq.supp k) →L[ℝ] EuclideanSpace ℝ (seq.supp k) :=
  hessianSub A f q lam (seq.supp k) (seq.u k)

/-- Regularization shift $\zeta_k := [-\lambda_{\min}(H^k)]_+$. -/
noncomputable abbrev zeta
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : ℝ :=
  zetaSub A f q lam (seq.supp k) (seq.u k)

/-- Regularized Hessian $G^k := H^k + (b_1 \zeta_k + b_2 \|r^k\|^\sigma) I$. -/
noncomputable abbrev G
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : EuclideanSpace ℝ (seq.supp k) →L[ℝ] EuclideanSpace ℝ (seq.supp k) :=
  regHessianSub A f q lam b₁ b₂ σ (seq.supp k) (seq.u k)

/-- Second-derivative indicator $\overline{\omega}_k := \overline{\mu}_k + \lambda q (q - 1)
|\overline{x}^k|_{\min}^{q - 2}$ from Step 1 (S3). -/
noncomputable abbrev omegaBar
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (k : ℕ) : ℝ :=
  seq.muBar k + lam * q * (q - 1) * minAbsNonzero (seq.xBar k) ^ (q - 2)

/-- Cluster point set $\Omega(x^0)$ of $\{x^k\}_{k \in \mathbb{N}}$. -/
def clusterSet
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {xStar | MapClusterPt xStar atTop seq.x}

/-- Membership in `clusterSet`. -/
@[simp]
theorem mem_clusterSet_iff
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    {xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ seq.clusterSet ↔ MapClusterPt xStar atTop seq.x := by rfl

/-- Curve-ratio condition (Assumption 2):
$\liminf_{\mathcal{K}_2 \ni k \to \infty} \frac{-\langle r^k, d^k_{S_k}\rangle}{\|r^k\|
\|d^k_{S_k}\|} > 0$. -/
def CurveRatioCondition
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) : Prop :=
  ∃ cMin > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, k ∈ seq.K2 →
    cMin * (‖seq.r k‖ * ‖seq.dSub k‖) ≤ -⟪seq.r k, seq.dSub k⟫

/-- Definitional unfolding of `CurveRatioCondition`. -/
theorem curveRatioCondition_def
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    seq.CurveRatioCondition =
      (∃ cMin > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, k ∈ seq.K2 →
        cMin * (‖seq.r k‖ * ‖seq.dSub k‖) ≤ -⟪seq.r k, seq.dSub k⟫) := by rfl

/-- ZeroFPR/BELLA direction-control condition (3.7):
there exists $\widehat{c} > 0$ such that $\|d^k\| \le \widehat{c}\|x^k - \overline{x}^k\|$
for all $k \in \mathcal{K}_2$. -/
def DirectionControlCondition
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) : Prop :=
  ∃ cHat > (0 : ℝ), ∀ k ∈ seq.K2, ‖seq.d k‖ ≤ cHat * ‖seq.x k - seq.xBar k‖

/-- Definitional unfolding of `DirectionControlCondition`. -/
theorem directionControlCondition_def
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    seq.DirectionControlCondition =
      (∃ cHat > (0 : ℝ), ∀ k ∈ seq.K2, ‖seq.d k‖ ≤ cHat * ‖seq.x k - seq.xBar k‖) := by rfl

end HpgSRNSequence

/-- Second-order stationary set $\mathcal{U}^* := \{u \in \mathbb{R}^{|S|} \mid (\forall i,
u_i \ne 0) \wedge \nabla F_S(u) = 0 \wedge \nabla^2 F_S(u) \succeq 0\}$ from Section 4.3. -/
def secondOrderStationarySub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (S : Finset (Fin n)) :
    Set (EuclideanSpace ℝ S) :=
  {u | (∀ i : S, u.ofLp i ≠ 0) ∧
    gradient (objectiveSub A f q lam S) u = 0 ∧
    ∀ v : EuclideanSpace ℝ S, 0 ≤ ⟪hessianSub A f q lam S u v, v⟫}

/-- Definitional unfolding of `secondOrderStationarySub`. -/
theorem secondOrderStationarySub_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (S : Finset (Fin n)) :
    secondOrderStationarySub A f q lam S =
      {u | (∀ i : S, u.ofLp i ≠ 0) ∧
        gradient (objectiveSub A f q lam S) u = 0 ∧
        ∀ v : EuclideanSpace ℝ S, 0 ≤ ⟪hessianSub A f q lam S u v, v⟫} := by rfl

end Papers.arxiv_2203_02957
