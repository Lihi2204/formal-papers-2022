module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Lämmel, Vladimir Shikhman,
   "Global aspects of the continuous reformulation for cardinality-constrained optimization
   problems", arXiv:2212.13422, https://arxiv.org/abs/2212.13422. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13422.Correspondence

import Mathlib.Data.Nat.Choose.Basic

/-!
# Counterexample to Theorem 3 Without NDT5, Remarks 1–3, and Joint Witnesses

Formalization of Example 1 (showing that Theorem 3 fails without condition NDT5), Remark 1
(genericity transfer from CCOP to $\mathcal{R}(c, \varepsilon)$), Remark 2 (classification of
index-1 T-stationary saddle points), Remark 3 (combinatorial identity between lifted T-stationary
points and attached Morse cells), and concrete non-vacuity witnesses with active equality,
inequality, and sparsity constraints from Section 3 of Lämmel and Shikhman ("Global aspects of
the continuous reformulation for cardinality-constrained optimization problems", arXiv:2212.13422),
all proved in Lean with standard axioms.

## Main declarations

- **Example 1 (, Theorem 3 fails without NDT5)**: `example1CCOP`,
  `example1CCOP_def`, `example1_assump1`, `example1_tStat_not_ndt5_and_mStat_degenerate`.
- **Remark 1 (, genericity transfer)**:
  `CCOP.forall_isRegFeasible_hasMPOCLICQ_of_forall_isFeasible_hasCCLICQ`,
  `CCOP.forall_isTStationary_isNondegenerate_and_satisfiesNDT5_of_forall_isMStationary`.
- **Remark 2 (, Type I / Type II index-1 saddle dichotomy)**:
  `CCOP.tIndex_eq_one_iff`.
- **Remark 3 (, binomial lift-to-cell identity)**:
  `choose_lifts_eq_choose_cells`.
- **Joint intended-domain non-vacuity witness**: `jointWitnessCCOP`, `jointWitnessCCOP_def`,
  `exists_joint_nondegenerate_ccop_and_reg_witness`.

## Source correspondence

- Section 3 (Example 1, ): `example1CCOP`, `example1_assump1`,
  `example1_tStat_not_ndt5_and_mStat_degenerate`.
- Section 3 (Remark 1, ):
  `CCOP.forall_isRegFeasible_hasMPOCLICQ_of_forall_isFeasible_hasCCLICQ`,
  `CCOP.forall_isTStationary_isNondegenerate_and_satisfiesNDT5_of_forall_isMStationary`.
- Section 3 (Remark 2, ): `CCOP.tIndex_eq_one_iff`.
- Section 3 (Remark 3, ): `choose_lifts_eq_choose_cells`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2212_13422

/-! ### 1. Example 1: Theorem 3 Fails Without NDT5 -/

section ExampleOne

/-- Example 1 CCOP: $\min_{x \in \mathbb{R}^2} (x_1 - 1)^2 + x_2^2$ subject to
$\|x\|_0 \le 1$. -/
def example1CCOP : CCOP 2 Empty Empty where
  f := fun x ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2
  h := isEmptyElim
  g := isEmptyElim
  s := 1

theorem example1CCOP_def :
    example1CCOP =
      ⟨fun x ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2, isEmptyElim, isEmptyElim, 1⟩ := rfl

private lemma ex1_hasFDerivAt_coord0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - 1) ^ 2)
      ((2 * (x 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) x := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.sub_const 1
  convert h1.pow 2 using 1
  ext v; simp

private lemma ex1_hasFDerivAt_coord1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) x := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  convert h1.pow 2 using 1
  ext v; simp

private lemma ex1_grad_f (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ example1CCOP.f x = (2 * (x 0 - 1)) • eVec 0 + (2 * x 1) • eVec 1 := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  have hf : example1CCOP.f =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - 1) ^ 2) + (fun y ↦ (y 1) ^ 2) := rfl
  rw [toDual_gradient, hf, ((ex1_hasFDerivAt_coord0 x).add (ex1_hasFDerivAt_coord1 x)).fderiv]
  ext v; simp

/-- Any $c = (c_1, c_2)$ with $0 < c_1 < c_2$ and $\varepsilon \le 1$ satisfies Assumption 1 for
`example1CCOP` (where $n = 2$, $s = 1$, and $1 / (n - s) = 1$). -/
theorem example1_assump1 {c₁ c₂ eps : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (heps : eps ≤ 1) :
    example1CCOP.IsAssump1 (WithLp.toLp 2 ![c₁, c₂]) eps := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> simp [hc₁, hc₁.trans hc₁₂]
  · fin_cases i <;> fin_cases j <;> simp_all [hc₁₂.ne, hc₁₂.ne']
  · simp only [example1CCOP]; norm_num; exact heps

/-- **Example 1 (, Theorem 3 fails without NDT5)**: for `example1CCOP` with
$0 < c_1 < c_2$ and $0 < \varepsilon \le 1$, the point $(\bar x, \bar y) = ((0, 0), (0, 1))$ is
nondegenerate T-stationary for $\mathcal{R}(c, \varepsilon)$ (fulfilling NDT1–NDT4), violates
NDT5, and projects to $\bar x = (0, 0)$, which is M-stationary for CCOP yet degenerate (failing
NDM3 because $\bar\gamma_2 = 0$). -/
theorem example1_tStat_not_ndt5_and_mStat_degenerate {c₁ c₂ eps : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (heps0 : 0 < eps) (heps : eps ≤ 1) :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c₁, c₂]
    let yBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    example1CCOP.IsAssump1 c eps ∧
      example1CCOP.IsNondegenerateTStat c eps 0 yBar ∧
      ¬ example1CCOP.SatisfiesNDT5 c eps 0 yBar ∧
      example1CCOP.IsMStationary 0 ∧
      ¬ example1CCOP.IsNondegenerateMStat 0 := by
  intro c yBar
  have hc₂ : 0 < c₂ := hc₁.trans hc₁₂
  have ha00 : a00 (0 : EuclideanSpace ℝ (Fin 2)) yBar = {0} := by
    ext i; fin_cases i <;> simp [yBar]
  have ha01 : a01 (0 : EuclideanSpace ℝ (Fin 2)) yBar = {1} := by
    ext i; fin_cases i <;> simp [yBar]
  have ha10 : a10 (0 : EuclideanSpace ℝ (Fin 2)) yBar = ∅ := by
    ext i; fin_cases i <;> simp [yBar]
  have hup : upperSet eps yBar = ∅ := by
    ext i; fin_cases i <;> simp [yBar, heps0.ne', (by linarith : (0 : ℝ) ≠ 1 + eps)]
  have hsum : ∑ i : Fin 2, yBar i = (2 : ℝ) - (example1CCOP.s : ℝ) := by
    simp [example1CCOP, yBar, Fin.sum_univ_two]; norm_num
  have hfeas : example1CCOP.IsRegFeasible eps 0 yBar := by
    refine ⟨isEmptyElim, isEmptyElim, hsum.ge, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;> simp [yBar] <;> linarith
  let rm : RegMultipliers 2 Empty Empty :=
    { lam := isEmptyElim
      mu1 := isEmptyElim
      mu2 := 0
      mu3 := c₂
      sigma1 := 0
      sigma2 := 0
      rho1 := ![-2, 0]
      rho2 := ![c₁ - c₂, 0] }
  have htstat : example1CCOP.IsTStationaryAt c eps 0 yBar rm := by
    refine ⟨hfeas, isEmptyElim, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun i hi ↦ ?_, fun i hi ↦ ?_, ?_,
      ⟨isEmptyElim, fun i hi ↦ absurd hi (by simp [hup]), hc₂.le, by simp [rm, hsum]⟩,
      fun i hi ↦ ?_⟩
    · rw [ha00, Finset.mem_singleton] at hi; fin_cases i <;> simp_all [rm]
    · rw [ha00, Finset.mem_singleton] at hi; fin_cases i <;> simp_all [rm]
    · rw [ex1_grad_f 0, Finset.eq_empty_of_isEmpty (example1CCOP.activeIneq 0), hup, ha01, ha10,
        ha00]
      ext k
      rcases k with j | j <;> fin_cases j <;> simp [rm, c]
    · rw [ha00, Finset.mem_singleton] at hi; subst hi
      exact Or.inr (by simp [rm]; linarith)
  have hmpoc : example1CCOP.HasMPOCLICQ eps 0 yBar := by
    rw [example1CCOP.hasMPOCLICQ_iff_forall_sum_eq_zero]
    intro _ _ mu2 mu3 sigma1 sigma2 rho1 rho2 _ hmu2 _ hs1 hs2 hr1 hr2 hlin
    rw [Finset.eq_empty_of_isEmpty (example1CCOP.activeIneq 0), hup, ha01, ha10, ha00] at hlin
    have h0l : rho1 0 = 0 := by
      have h := congr_arg (fun v : PairSpace 2 ↦ v (Sum.inl 0)) hlin
      simpa [Fin.sum_univ_two] using h
    have h1l : sigma1 1 = 0 := by
      have h := congr_arg (fun v : PairSpace 2 ↦ v (Sum.inl 1)) hlin
      simpa [Fin.sum_univ_two] using h
    have h1r : mu3 = 0 := by
      have h := congr_arg (fun v : PairSpace 2 ↦ v (Sum.inr 1)) hlin
      simpa [Fin.sum_univ_two] using h
    have h0r : rho2 0 = 0 := by
      have h := congr_arg (fun v : PairSpace 2 ↦ v (Sum.inr 0)) hlin
      simpa [Fin.sum_univ_two, h1r] using h
    refine ⟨funext isEmptyElim, funext isEmptyElim,
      funext fun i ↦ hmu2 i (by simp [hup]), h1r,
      funext fun i ↦ ?_, funext fun i ↦ hs2 i (by simp [ha10]),
      funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · fin_cases i
      · exact hs1 0 (by simp [ha01])
      · exact h1l
    · fin_cases i
      · exact h0l
      · exact hr1 1 (by simp [ha00])
    · fin_cases i
      · exact h0r
      · exact hr2 1 (by simp [ha00])
  have hT_bot : example1CCOP.regTangentSpace eps 0 yBar = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ξ hξ
    rw [example1CCOP.mem_regTangentSpace_iff, ha00, ha01, ha10] at hξ
    have hx0 : ξ (Sum.inl 0) = 0 := hξ.2.2.2.2.1 0 (by simp)
    have hx1 : ξ (Sum.inl 1) = 0 := hξ.2.2.2.2.1 1 (by simp)
    have hy0 : ξ (Sum.inr 0) = 0 := hξ.2.2.2.2.2 0 (by simp)
    have hys : ∑ i : Fin 2, sndVec ξ i = 0 := hξ.2.2.2.1 hsum
    rw [Fin.sum_univ_two] at hys
    have hy1 : ξ (Sum.inr 1) = 0 := by
      change sndVec ξ 0 + sndVec ξ 1 = 0 at hys
      change sndVec ξ 0 = 0 at hy0
      change sndVec ξ 1 = 0; linarith
    ext k; rcases k with j | j <;> fin_cases j <;> simp [hx0, hx1, hy0, hy1]
  have hndt : example1CCOP.IsNondegenerateTStat c eps 0 yBar := by
    have hf_smooth : ContDiff ℝ 2 example1CCOP.f :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub contDiff_const).pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    refine ⟨rm, htstat, hmpoc,
      ⟨isEmptyElim, fun i hi ↦ absurd hi (by simp [hup]), fun _ ↦ hc₂⟩,
      fun i hi ↦ ?_,
      (example1CCOP.isSymm_regHessianRestricted c eps rm hfeas.y_nonneg
        ⟨hf_smooth.contDiffAt, isEmptyElim, isEmptyElim⟩).isRefl.nondegenerate_iff_separatingLeft.2
        fun u _ ↦ Subtype.ext (by simpa [hT_bot] using u.2)⟩
    rw [ha00, Finset.mem_singleton] at hi; subst hi
    exact ⟨by simp [rm], by simp [rm]; linarith⟩
  have hnot_ndt5 : ¬ example1CCOP.SatisfiesNDT5 c eps 0 yBar := by
    intro h5
    have h01 := h5 rm htstat ⟨0, by simp [ha00]⟩ 1 (by simp [ha01])
    simp [rm] at h01
  let m : CCOPMultipliers 2 Empty Empty := ⟨isEmptyElim, isEmptyElim, ![-2, 0]⟩
  have hmstat : example1CCOP.IsMStationary 0 := by
    refine ⟨m, ⟨isEmptyElim, isEmptyElim, by simp [example1CCOP]⟩, isEmptyElim,
      fun _ hi ↦ absurd rfl hi, ?_, isEmptyElim⟩
    rw [ex1_grad_f 0, Finset.eq_empty_of_isEmpty (example1CCOP.activeIneq 0)]
    ext i; fin_cases i <;> simp [m]
  have hnot_ndm : ¬ example1CCOP.IsNondegenerateMStat 0 := by
    rintro ⟨m', hm'⟩
    have hgrad1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hm'.isMStationaryAt.grad_eq
    rw [ex1_grad_f 0, Finset.eq_empty_of_isEmpty (example1CCOP.activeIneq 0)] at hgrad1
    have hvan0 : vanishingSet (0 : EuclideanSpace ℝ (Fin 2)) = Finset.univ := by ext i; simp
    rw [hvan0] at hgrad1
    simp [Fin.sum_univ_two] at hgrad1
    exact hm'.gamma_ne_zero (by simp [example1CCOP]) (by simp) hgrad1.symm
  exact ⟨example1_assump1 hc₁ hc₁₂ heps, hndt, hnot_ndt5, hmstat, hnot_ndm⟩

end ExampleOne

/-! ### 2. Remarks 1–3: Genericity Transfer, Index-1 Saddle Classification, and Cell Count -/

namespace CCOP
section RemarksOneToThree
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

omit [Fintype P] in
/-- **Remark 1 (, constraint qualification transfer)**: if CC-LICQ holds at
every feasible point of CCOP (with $s < n$ and $0 < \varepsilon \le \frac{1}{n-s}$), then MPOC-LICQ
holds at every feasible point of $\mathcal{R}(c, \varepsilon)$. -/
theorem forall_isRegFeasible_hasMPOCLICQ_of_forall_isFeasible_hasCCLICQ
    {C : CCOP n P Q} {eps : ℝ} (hs : C.s < n) (heps0 : 0 < eps)
    (heps : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ)))
    (h : ∀ x : EuclideanSpace ℝ (Fin n), C.IsFeasible x → C.HasCCLICQ x) :
    ∀ x y : EuclideanSpace ℝ (Fin n), C.IsRegFeasible eps x y → C.HasMPOCLICQ eps x y :=
  fun x _y hf ↦
    (h x (hf.isFeasible_ccop hs heps0.le heps)).hasMPOCLICQ_of_isRegFeasible hs heps0 heps hf

/-- **Remark 1 (, nondegeneracy and NDT5 transfer)**: under Assumption 1
with $\varepsilon > 0$ and $s < n$, if all M-stationary points of a $C^2$ CCOP are nondegenerate,
then all T-stationary points of $\mathcal{R}(c, \varepsilon)$ are nondegenerate and satisfy
NDT5. -/
theorem forall_isTStationary_isNondegenerate_and_satisfiesNDT5_of_forall_isMStationary
    {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ}
    (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps) (hSmooth : C.IsSmooth)
    (h : ∀ x : EuclideanSpace ℝ (Fin n), C.IsMStationary x → C.IsNondegenerateMStat x) :
    ∀ x y : EuclideanSpace ℝ (Fin n),
      C.IsTStationary c eps x y →
        C.IsNondegenerateTStat c eps x y ∧ C.SatisfiesNDT5 c eps x y := by
  intro x y ht
  have hndm := h x (ht.isMStationary_toCCOP hs heps0.le ha.eps_le)
  obtain ⟨hndt, hndt5, _⟩ :=
    hndm.isNondegenerateTStat_and_tIndex_eq hs heps0 ha (hSmooth.isSmoothAt x) ht
  exact ⟨hndt, hndt5⟩

/-- **Remark 2 (, classification of index-1 T-stationary saddle points)**:
any T-stationary point with $TI = 1$ is either of Type (I) ($BI = 0$ and $QI = 1$) or of
Type (II) ($BI = 1$ and $QI = 0$). -/
theorem tIndex_eq_one_iff (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    C.tIndex c eps xBar yBar rm = 1 ↔
      (biactiveIndex xBar yBar = 0 ∧ C.regQuadraticIndex c eps xBar yBar rm = 1) ∨
      (biactiveIndex xBar yBar = 1 ∧ C.regQuadraticIndex c eps xBar yBar rm = 0) := by
  rw [tIndex_def]; omega

end RemarksOneToThree
end CCOP

/-- **Remark 3 (, binomial identity between lifted T-stationary points and
attached CCOP Morse cells)**: for $k = \|\bar x\|_0 \le s < n$,
$\binom{n - k - 1}{n - s - 1} = \binom{n - k - 1}{s - k}$. -/
theorem choose_lifts_eq_choose_cells {n s k : ℕ} (hks : k ≤ s) (hsn : s < n) :
    Nat.choose (n - k - 1) (n - s - 1) = Nat.choose (n - k - 1) (s - k) := by
  rw [← Nat.choose_symm (by omega : n - s - 1 ≤ n - k - 1)]
  congr 1; omega

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- Concrete $C^2$ CCOP with nontrivial equality constraint ($P = \mathrm{Unit}$), nontrivial
inequality constraint ($Q = \mathrm{Unit}$), $n = 4$, and $s = 3$:
$\min_{x \in \mathbb{R}^4} (x_0 - 2)^2 + (x_1 - 2)^2 + x_2^2 + (x_3 - 2)^2$ subject to
$x_0 + x_1 - 1 = 0$, $x_2 - 1 \ge 0$, $\|x\|_0 \le 3$. -/
def jointWitnessCCOP : CCOP 4 Unit Unit where
  f := fun x ↦ (x 0 - 2) ^ 2 + (x 1 - 2) ^ 2 + (x 2 - 0) ^ 2 + (x 3 - 2) ^ 2
  h := fun _ x ↦ x 0 + x 1 - 1
  g := fun _ x ↦ x 2 - 1
  s := 3

theorem jointWitnessCCOP_def :
    jointWitnessCCOP =
      ⟨fun x ↦ (x 0 - 2) ^ 2 + (x 1 - 2) ^ 2 + (x 2 - 0) ^ 2 + (x 3 - 2) ^ 2,
        fun _ x ↦ x 0 + x 1 - 1, fun _ x ↦ x 2 - 1, 3⟩ := rfl

private lemma jw_hasFDerivAt_sq (i : Fin 4) (a : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y i - a) ^ 2)
      ((2 * (x i - a)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i - a)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const a
  convert h1.pow 2 using 1
  ext v; simp

private lemma jw_grad_f (x : EuclideanSpace ℝ (Fin 4)) :
    ∇ jointWitnessCCOP.f x =
      (2 * (x 0 - 2)) • eVec 0 + (2 * (x 1 - 2)) • eVec 1 +
        (2 * (x 2 - 0)) • eVec 2 + (2 * (x 3 - 2)) • eVec 3 := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).injective
  have hf : jointWitnessCCOP.f =
      (((fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0 - 2) ^ 2) +
        (fun y ↦ (y 1 - 2) ^ 2)) + (fun y ↦ (y 2 - 0) ^ 2)) +
        (fun y ↦ (y 3 - 2) ^ 2) := rfl
  rw [toDual_gradient, hf,
    ((((jw_hasFDerivAt_sq 0 2 x).add (jw_hasFDerivAt_sq 1 2 x)).add
      (jw_hasFDerivAt_sq 2 0 x)).add (jw_hasFDerivAt_sq 3 2 x)).fderiv]
  ext v; simp [add_assoc]

private lemma jw_fderiv_h (q : Unit) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (jointWitnessCCOP.h q)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.fun_add
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt).sub_const 1

private lemma jw_grad_h (q : Unit) (x : EuclideanSpace ℝ (Fin 4)) :
    ∇ (jointWitnessCCOP.h q) x = eVec 0 + eVec 1 := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).injective
  rw [toDual_gradient, (jw_fderiv_h q x).fderiv]
  ext v; simp

private lemma jw_fderiv_g (q : Unit) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (jointWitnessCCOP.g q) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.sub_const 1

private lemma jw_grad_g (q : Unit) (x : EuclideanSpace ℝ (Fin 4)) :
    ∇ (jointWitnessCCOP.g q) x = eVec 2 := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).injective
  rw [toDual_gradient, (jw_fderiv_g q x).fderiv]
  ext v; simp

/-- **Joint intended-domain non-vacuity witness**: for `jointWitnessCCOP` with $n = 4$, $s = 3$,
$c = (1, 2, 3, 4)$, and $\varepsilon = 1 / 2$, all structural hypotheses (`IsSmooth`, `IsAssump1`,
`IsNondegenerateMStat` with active equality, active inequality, and inactive sparsity
$0 < \|\bar x\|_0 = 2 < s = 3$, `IsNondegenerateTStat`, `SatisfiesNDT5`, and `tIndex = mIndex = 1`)
hold jointly at $\bar x = (0, 1, 1, 0)$ and $\bar y = (0, 0, 0, 1)$. -/
theorem exists_joint_nondegenerate_ccop_and_reg_witness :
    let c : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 2, 3, 4]
    let eps : ℝ := 1 / 2
    let xBar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 1, 0]
    let yBar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 0, 1]
    jointWitnessCCOP.IsSmooth ∧
      jointWitnessCCOP.IsAssump1 c eps ∧
      jointWitnessCCOP.IsNondegenerateMStat xBar ∧
      jointWitnessCCOP.IsNondegenerateTStat c eps xBar yBar ∧
      jointWitnessCCOP.SatisfiesNDT5 c eps xBar yBar ∧
      ∃ (m : CCOPMultipliers 4 Unit Unit) (rm : RegMultipliers 4 Unit Unit),
        jointWitnessCCOP.IsMStationaryAt xBar m ∧
        jointWitnessCCOP.IsTStationaryAt c eps xBar yBar rm ∧
        jointWitnessCCOP.tIndex c eps xBar yBar rm = 1 ∧
        jointWitnessCCOP.mIndex xBar m = 1 := by
  intro c eps xBar yBar
  have hs : jointWitnessCCOP.s < 4 := by decide
  have heps0 : (0 : ℝ) < eps := by norm_num [eps]
  have hSmooth : jointWitnessCCOP.IsSmooth := by
    refine ⟨?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · exact ((((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).sub contDiff_const).pow
          2).add
        ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).sub contDiff_const).pow 2)).add
        ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff).sub contDiff_const).pow 2)).add
        ((((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).sub contDiff_const).pow 2)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).sub contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const
  have ha : jointWitnessCCOP.IsAssump1 c eps := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [c]
    · fin_cases i <;> fin_cases j <;> simp_all [c]
    · simp only [jointWitnessCCOP, eps]; norm_num
  have hvan : vanishingSet xBar = {0, 3} := by
    ext i; fin_cases i <;> simp [xBar]
  have hl0 : xBar.l0Norm = 2 := by
    have h := card_vanishingSet_add_l0Norm xBar
    rw [hvan] at h
    have hc : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
    omega
  have hactQ : jointWitnessCCOP.activeIneq xBar = Finset.univ := by
    ext q; cases q; simp [jointWitnessCCOP, xBar]
  have hlicq : jointWitnessCCOP.HasCCLICQ xBar := by
    rw [jointWitnessCCOP.hasCCLICQ_iff_forall_sum_eq_zero]
    intro lam mu gamma _ hgamma hsum
    simp only [Fintype.sum_unique, PUnit.default_eq_unit] at hsum ⊢
    rw [hactQ, hvan, jw_grad_h, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)] at hsum
    simp_rw [jw_grad_g] at hsum
    have h0 : lam () + gamma 0 = 0 := by
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hsum
      simpa using h
    have h1 : lam () = 0 := by
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hsum
      simpa using h
    have h2 : mu () = 0 := by
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hsum
      simpa using h
    have h3 : gamma 3 = 0 := by
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hsum
      simpa using h
    have hg0 : gamma 0 = 0 := by linarith
    have hg1 : gamma 1 = 0 := hgamma 1 (by simp [hvan])
    have hg2 : gamma 2 = 0 := hgamma 2 (by simp [hvan])
    refine ⟨funext fun _ ↦ h1, funext fun _ ↦ h2, funext fun i ↦ ?_⟩
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
    · exact h3
  let m : CCOPMultipliers 4 Unit Unit := ⟨fun _ ↦ -2, fun _ ↦ 2, ![-2, 0, 0, -4]⟩
  have hmstat : jointWitnessCCOP.IsMStationaryAt xBar m := by
    refine ⟨⟨fun _ ↦ by simp [jointWitnessCCOP, xBar], fun _ ↦ by simp [jointWitnessCCOP, xBar],
        by simp [jointWitnessCCOP, hl0]⟩,
      fun q hq ↦ absurd (by cases q; simp [jointWitnessCCOP, xBar]) hq,
      fun i hi ↦ ?_, ?_, fun _ _ ↦ by norm_num [m]⟩
    · fin_cases i <;> simp [xBar] at hi <;> simp [m]
    · simp only [Fintype.sum_unique, PUnit.default_eq_unit]
      rw [jw_grad_f, hactQ, hvan, jw_grad_h,
        Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)]
      simp_rw [jw_grad_g]
      ext i; fin_cases i <;> simp [xBar, m] <;> norm_num
  have hT_bot : jointWitnessCCOP.tangentSpace xBar = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ξ hξ
    rw [jointWitnessCCOP.mem_tangentSpace_iff] at hξ
    have hx0 : ξ 0 = 0 := hξ.2.2 0 (by simp [xBar])
    have hx3 : ξ 3 = 0 := hξ.2.2 3 (by simp [xBar])
    have hh0 := hξ.1 ()
    rw [(jw_fderiv_h PUnit.unit xBar).fderiv] at hh0
    simp at hh0
    have hg0 := hξ.2.1 () (by simp [jointWitnessCCOP, xBar])
    rw [(jw_fderiv_g PUnit.unit xBar).fderiv] at hg0
    simp at hg0
    ext i; fin_cases i <;> simp [hx0, hx3, hg0]; linarith
  have hndm_at : jointWitnessCCOP.IsNondegenerateMStatAt xBar m := by
    refine ⟨hmstat, hlicq, fun _ _ ↦ by simp [m], fun _ i hi ↦ ?_,
      (jointWitnessCCOP.isSymm_hessianRestricted m (hSmooth.isSmoothAt xBar)).isRefl
        |>.nondegenerate_iff_separatingLeft.2 fun u _ ↦
          Subtype.ext (by simpa [hT_bot] using u.2)⟩
    fin_cases i <;> simp [xBar] at hi <;> simp [m]
  have hndm : jointWitnessCCOP.IsNondegenerateMStat xBar := ⟨m, hndm_at⟩
  let hvan_ne := nonempty_vanishingSet_of_l0Norm_le hs hmstat.isFeasible.l0Norm_le
  let iBar := argmaxCoord c (vanishingSet xBar) hvan_ne
  have hiBar_eq : iBar = 3 := by
    refine argmaxCoord_eq_of_forall_le ha.c_injective (vanishingSet xBar) hvan_ne
      (by simp [hvan]) fun j hj ↦ ?_
    rw [hvan] at hj
    rcases Finset.mem_insert.1 hj with rfl | hj'
    · norm_num [c]
    · rw [Finset.mem_singleton] at hj'; subst hj'; exact le_rfl
  have hE_mem : (∅ : Finset (Fin 4)) ∈
      (vanishingSet xBar \ {iBar}).powersetCard (4 - jointWitnessCCOP.s - 1) := by
    rw [Finset.mem_powersetCard]; simp [jointWitnessCCOP]
  have hyBar_eq : yBar = regLiftY jointWitnessCCOP.s eps iBar ∅ := by
    ext i; fin_cases i
    · simp [yBar, regLiftY_apply_of_not_mem, hiBar_eq]
    · simp [yBar, regLiftY_apply_of_not_mem, hiBar_eq]
    · simp [yBar, regLiftY_apply_of_not_mem, hiBar_eq]
    · simp [yBar, regLiftY_apply_self, hiBar_eq, jointWitnessCCOP]
  let rm : RegMultipliers 4 Unit Unit := regLiftMultipliers m c iBar ∅ xBar
  have hrm_stat : jointWitnessCCOP.IsTStationaryAt c eps xBar yBar rm := by
    rw [hyBar_eq]; exact hmstat.isTStationaryAt_regLift hs heps0 ha hE_mem
  obtain ⟨hndt, hndt5, ht_eq⟩ :=
    hndm.isNondegenerateTStat_and_tIndex_eq hs heps0 ha (hSmooth.isSmoothAt xBar) ⟨rm, hrm_stat⟩
  have hmi : jointWitnessCCOP.mIndex xBar m = 1 := by
    rw [CCOP.mIndex_def, CCOP.sparsityIndex_def, hl0,
      (jointWitnessCCOP.isPosSemidef_hessianRestricted_iff_quadraticIndex_eq_zero m).1
        fun u ↦ by
          have hu0 : u = 0 := Subtype.ext (by simpa [hT_bot] using u.2)
          simp [hu0]]
    simp [jointWitnessCCOP]
  exact ⟨hSmooth, ha, hndm, hndt, hndt5, m, rm, hmstat, hrm_stat,
    (ht_eq hmstat hrm_stat).trans hmi, hmi⟩

end JointWitness

end Papers.arxiv_2212_13422
