module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ole Løseth Elvetun, Bjørn Fredrik Nielsen,
   "Box constraints and weighted sparsity regularization for identifying sources in elliptic
   PDEs", arXiv:2206.06069, https://arxiv.org/abs/2206.06069. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ole Løseth Elvetun and Bjørn Fredrik Nielsen,
"Box constraints and weighted sparsity regularization for identifying sources in elliptic PDEs",
arXiv:2206.06069 (v1), https://arxiv.org/abs/2206.06069. Original paper copyright (c) 2022 Ole
Løseth Elvetun and Bjørn Fredrik Nielsen, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.BasisPursuit
public import Papers.arxiv_2206_06069.WeightMatrix

/-!
# Support Dual Certificates, Constant-Strength Sources, and KKT Optimality

Normalized projected basis columns, exact and quantitative $\gamma$-margin support dual
certificates, constant-strength sources, signed versus nonnegative feasible upper-bound sets,
projected basis-pursuit reformulation, linear-programming certificate criteria, and
Karush–Kuhn–Tucker optimality characterizations for Ole Løseth Elvetun and Bjørn Fredrik Nielsen,
*Box constraints and weighted sparsity regularization for identifying sources in elliptic PDEs*
(`arXiv:2206.06069v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_06069.normProjCol`, `Papers.arxiv_2206_06069.IsSupportDualCert`,
  `Papers.arxiv_2206_06069.IsMarginDualCert`,
  `Papers.arxiv_2206_06069.IsSupportDualCert.exists_isMarginDualCert`: unit-normalized projected
  columns, exact and $\gamma$-margin dual certificates, and finite-dimensional margin upgrade.
* `Papers.arxiv_2206_06069.constSource`, `Papers.arxiv_2206_06069.paperFeasibleBoundSet`,
  `Papers.arxiv_2206_06069.boxFeasibleBoundSet`: constant-strength source vectors and signed
  versus nonnegative box-feasible upper-bound sets.
* `Papers.arxiv_2206_06069.isBoxBasisPursuitFeasible_iff_pinvProj`,
  `Papers.arxiv_2206_06069.isBoxBasisPursuitSol_iff_pinvProj`: equivalence between
  box-constrained weighted basis pursuit under $\mathsf{A}\mathbf{x} = \mathsf{A}\mathbf{x}^*$ and
  under $\mathsf{P}\mathbf{x} = \mathsf{P}\mathbf{x}^*$.
* `Papers.arxiv_2206_06069.twoSourceDualCertVec`,
  `Papers.arxiv_2206_06069.inner_normProjCol_twoSourceDualCertVec`,
  `Papers.arxiv_2206_06069.isSupportDualCert_iff_sum_coord`,
  `Papers.arxiv_2206_06069.IsCertSlackLPFeasible`,
  `Papers.arxiv_2206_06069.isSupportDualCert_of_isCertSlackLPFeasible`,
  `Papers.arxiv_2206_06069.exists_isCertSlackLPFeasible_of_isSupportDualCert`: two-source
  certificate vector and slack linear-programming feasibility criteria.
* `Papers.arxiv_2206_06069.isBoxBasisPursuitSol_top_iff_exists_pinvProj_kkt`,
  `Papers.arxiv_2206_06069.pinvProj_kkt_iff_vecL1Norm_subdifferential`,
  `Papers.arxiv_2206_06069.pinvProj_kkt_inner_eq_and_le`,
  `Papers.arxiv_2206_06069.isSupportDualCert_iff_exists_strict_compl_pinvProj_kkt`: strong-duality
  KKT characterization at $s = \infty$, piecewise $\ell^1$-subdifferential reformulation, weak dual
  bounds, and equivalence between support dual certificates and strict complementary slackness.

## Source correspondence

* Subsections 2.2 and 2.4 (–, , ,
  –, Subsection 2.4 margin remark in `arXiv:2206.06069v1`):
  `normProjCol`, `IsSupportDualCert`, `IsMarginDualCert`,
  `IsSupportDualCert.exists_isMarginDualCert`, `constSource`, `paperFeasibleBoundSet`,
  `boxFeasibleBoundSet`.
* Subsections 2.1–2.2 and 2.4:
  `isBoxBasisPursuitFeasible_iff_pinvProj`, `isBoxBasisPursuitFeasible_iff_pinvProj_pinv`,
  `isBoxBasisPursuitSol_iff_pinvProj`, `isBoxBasisPursuitSol_iff_pinvProj_pinv`.
* Subsection 2.2 certificate remarks (–, ,
  ): `twoSourceDualCertVec`, `inner_normProjCol_twoSourceDualCertVec`,
  `isSupportDualCert_iff_sum_coord`, `IsCertSlackLPFeasible`,
  `isSupportDualCert_of_isCertSlackLPFeasible`, `exists_isCertSlackLPFeasible_of_isSupportDualCert`.
* Subsection 2.3:
  `isBoxBasisPursuitSol_top_iff_exists_pinvProj_kkt`,
  `pinvProj_kkt_iff_vecL1Norm_subdifferential`, `pinvProj_kkt_inner_eq_and_le`,
  `isSupportDualCert_of_pinvProj_kkt_strict_compl`,
  `exists_strict_compl_pinvProj_kkt_of_supportDualCert`,
  `isSupportDualCert_iff_exists_strict_compl_pinvProj_kkt`.

## Formalization Notes

* **Signed versus nonnegative bound set in  (`arXiv:2206.06069v1`, Subsection 2.2)**:
  Equation  defines $S$ via $\|\mathbf{x}\|_\infty \le s$ (`paperFeasibleBoundSet`)
  without the lower constraint $\mathbf{x} \ge 0$ of the box-constrained feasible set
  (`boxFeasibleBoundSet`). Both sets are formalized here.
-/

public section

namespace Papers.arxiv_2206_06069

open Function Matrix BoxProjection Optimization
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Normalized projected columns and support dual certificates -/

section DualCertificates

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Unit-normalized projected basis column
$\mathsf{P}\mathbf{e}_i / \|\mathsf{P}\mathbf{e}_i\|_2$. -/
noncomputable def normProjCol (A : Matrix m n ℝ) (i : n) : EuclideanSpace ℝ n :=
  (colProjWeight A i)⁻¹ • (pinvProj A).toEuclideanLin (EuclideanSpace.single i 1)

theorem normProjCol_def (A : Matrix m n ℝ) (i : n) :
    normProjCol A i =
      (colProjWeight A i)⁻¹ • (pinvProj A).toEuclideanLin (EuclideanSpace.single i 1) := by rfl

/-- Whenever $\mathbf{e}_i \notin \mathcal{N}(\mathsf{A})$, `‖normProjCol A i‖ = 1`. -/
theorem norm_normProjCol {A : Matrix m n ℝ} {i : n}
    (hi : A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) : ‖normProjCol A i‖ = 1 := by
  have hw : 0 < colProjWeight A i := colProjWeight_pos_of_ne_zero hi
  rw [normProjCol, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw, ← colProjWeight_def,
    inv_mul_cancel₀ hw.ne']

/-- Rescaling `normProjCol A i` by `colProjWeight A i` recovers $\mathsf{P}\mathbf{e}_i$ when
$\mathbf{e}_i \notin \mathcal{N}(\mathsf{A})$. -/
theorem colProjWeight_smul_normProjCol {A : Matrix m n ℝ} {i : n}
    (hi : A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) :
    colProjWeight A i • normProjCol A i =
      (pinvProj A).toEuclideanLin (EuclideanSpace.single i 1) := by
  rw [normProjCol, smul_inv_smul₀ (colProjWeight_ne_zero_iff.mpr hi)]

/-- Factorization $\langle \mathsf{P}\mathbf{e}_i, \mathbf{v}\rangle = w_i \langle
\mathsf{P}\mathbf{e}_i / \|\mathsf{P}\mathbf{e}_i\|_2, \mathbf{v}\rangle$ when
$\mathbf{e}_i \notin \mathcal{N}(\mathsf{A})$. -/
theorem inner_pinvProj_single_eq {A : Matrix m n ℝ} {i : n}
    (hi : A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) (v : EuclideanSpace ℝ n) :
    ⟪(pinvProj A).toEuclideanLin (EuclideanSpace.single i 1), v⟫_ℝ =
      colProjWeight A i * ⟪normProjCol A i, v⟫_ℝ := by
  rw [← colProjWeight_smul_normProjCol hi, real_inner_smul_left]

/-- Exact support dual certificate condition for `J`: $\langle \mathsf{P}\mathbf{e}_j /
\|\mathsf{P}\mathbf{e}_j\|_2, \mathbf{c}\rangle = 1$ on `J` and $< 1$ on `Jᶜ`. -/
def IsSupportDualCert (A : Matrix m n ℝ) (J : Set n) (c : EuclideanSpace ℝ n) : Prop :=
  (∀ j ∈ J, ⟪normProjCol A j, c⟫_ℝ = 1) ∧ ∀ i ∈ Jᶜ, ⟪normProjCol A i, c⟫_ℝ < 1

theorem isSupportDualCert_def (A : Matrix m n ℝ) (J : Set n) (c : EuclideanSpace ℝ n) :
    IsSupportDualCert A J c =
      ((∀ j ∈ J, ⟪normProjCol A j, c⟫_ℝ = 1) ∧ ∀ i ∈ Jᶜ, ⟪normProjCol A i, c⟫_ℝ < 1) := by rfl

@[simp, grind =] theorem isSupportDualCert_iff {A : Matrix m n ℝ} {J : Set n}
    {c : EuclideanSpace ℝ n} : IsSupportDualCert A J c ↔
      (∀ j ∈ J, ⟪normProjCol A j, c⟫_ℝ = 1) ∧ ∀ i ∈ Jᶜ, ⟪normProjCol A i, c⟫_ℝ < 1 := by rfl

theorem IsSupportDualCert.eq_one {A : Matrix m n ℝ} {J : Set n} {c : EuclideanSpace ℝ n}
    (h : IsSupportDualCert A J c) {j : n} (hj : j ∈ J) : ⟪normProjCol A j, c⟫_ℝ = 1 := by
  exact h.1 j hj

theorem IsSupportDualCert.lt_one {A : Matrix m n ℝ} {J : Set n} {c : EuclideanSpace ℝ n}
    (h : IsSupportDualCert A J c) {i : n} (hi : i ∈ Jᶜ) : ⟪normProjCol A i, c⟫_ℝ < 1 := by
  exact h.2 i hi

/-- Quantitative $\gamma$-margin support dual certificate condition: $\langle \mathsf{P}\mathbf{e}_j
/ \|\mathsf{P}\mathbf{e}_j\|_2, \mathbf{d}\rangle = 1$ on `J` and $< \gamma$ on `Jᶜ`. -/
def IsMarginDualCert (A : Matrix m n ℝ) (J : Set n) (d : EuclideanSpace ℝ n) (γ : ℝ) : Prop :=
  (∀ j ∈ J, ⟪normProjCol A j, d⟫_ℝ = 1) ∧ ∀ i ∈ Jᶜ, ⟪normProjCol A i, d⟫_ℝ < γ

theorem isMarginDualCert_def (A : Matrix m n ℝ) (J : Set n) (d : EuclideanSpace ℝ n) (γ : ℝ) :
    IsMarginDualCert A J d γ =
      ((∀ j ∈ J, ⟪normProjCol A j, d⟫_ℝ = 1) ∧ ∀ i ∈ Jᶜ, ⟪normProjCol A i, d⟫_ℝ < γ) := by rfl

@[simp, grind =] theorem isMarginDualCert_iff {A : Matrix m n ℝ} {J : Set n}
    {d : EuclideanSpace ℝ n} {γ : ℝ} : IsMarginDualCert A J d γ ↔
      (∀ j ∈ J, ⟪normProjCol A j, d⟫_ℝ = 1) ∧ ∀ i ∈ Jᶜ, ⟪normProjCol A i, d⟫_ℝ < γ := by rfl

theorem IsMarginDualCert.eq_one {A : Matrix m n ℝ} {J : Set n} {d : EuclideanSpace ℝ n} {γ : ℝ}
    (h : IsMarginDualCert A J d γ) {j : n} (hj : j ∈ J) : ⟪normProjCol A j, d⟫_ℝ = 1 := by
  exact h.1 j hj

theorem IsMarginDualCert.lt_margin {A : Matrix m n ℝ} {J : Set n} {d : EuclideanSpace ℝ n} {γ : ℝ}
    (h : IsMarginDualCert A J d γ) {i : n} (hi : i ∈ Jᶜ) : ⟪normProjCol A i, d⟫_ℝ < γ := by
  exact h.2 i hi

/-- Every $\gamma$-margin dual certificate with $\gamma \le 1$ is a support dual certificate. -/
theorem IsMarginDualCert.isSupportDualCert {A : Matrix m n ℝ} {J : Set n} {d : EuclideanSpace ℝ n}
    {γ : ℝ} (hγ : γ ≤ 1) (hd : IsMarginDualCert A J d γ) : IsSupportDualCert A J d := by
  exact ⟨hd.1, fun i hi ↦ (hd.2 i hi).trans_le hγ⟩

/-- **Finite-dimensional margin upgrade.** Over a finite index set `n`, every support dual
certificate `c` satisfies `IsMarginDualCert A J c γ` for some strict margin $\gamma < 1$. -/
theorem IsSupportDualCert.exists_isMarginDualCert {A : Matrix m n ℝ} {J : Set n}
    {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A J c) :
    ∃ γ < 1, IsMarginDualCert A J c γ := by
  classical
  let S : Finset n := Finset.univ.filter (fun i ↦ i ∈ Jᶜ)
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨0, zero_lt_one, hc.1, fun i hi ↦ ?_⟩
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hS] at hiS; exact absurd hiS (Finset.notMem_empty i)
  · let M : ℝ := S.sup' hS (fun i ↦ ⟪normProjCol A i, c⟫_ℝ)
    have hM : M < 1 := (Finset.sup'_lt_iff hS).mpr fun i hi ↦
      hc.lt_one (Finset.mem_filter.mp hi).2
    refine ⟨(M + 1) / 2, by linarith, hc.1, fun i hi ↦ ?_⟩
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hle : ⟪normProjCol A i, c⟫_ℝ ≤ M := Finset.le_sup' (fun k ↦ ⟪normProjCol A k, c⟫_ℝ) hiS
    linarith

end DualCertificates

/-! ### 2. Constant-strength sources and feasible upper-bound sets -/

section ConstSource

variable {n : Type*} [DecidableEq n]

/-- Constant-strength source vector $\mathbf{x}^* = k \sum_{j \in \mathcal{J}} \mathbf{e}_j$. -/
noncomputable def constSource (k : ℝ) (J : Finset n) : EuclideanSpace ℝ n :=
  k • ∑ j ∈ J, EuclideanSpace.single j (1 : ℝ)

theorem constSource_def (k : ℝ) (J : Finset n) :
    constSource k J = k • ∑ j ∈ J, EuclideanSpace.single j (1 : ℝ) := by rfl

@[simp, grind =] theorem constSource_apply (k : ℝ) (J : Finset n) (i : n) :
    constSource k J i = if i ∈ J then k else 0 := by simp [constSource]

@[simp, grind =] theorem constSource_empty (k : ℝ) : constSource k (∅ : Finset n) = 0 := by
  simp [constSource]

/-- For $k \ge 0$, every coordinate of `constSource k J` is nonnegative. -/
theorem constSource_nonneg {k : ℝ} (hk : 0 ≤ k) (J : Finset n) (i : n) :
    0 ≤ constSource k J i := by
  rw [constSource_apply]; split_ifs <;> [exact hk; exact le_rfl]

/-- For $k \neq 0$, the support of `constSource k J` equals `(J : Set n)`. -/
theorem support_constSource {k : ℝ} (hk : k ≠ 0) (J : Finset n) :
    support (constSource k J) = (J : Set n) := by ext i; simp [mem_support, constSource_apply, hk]

end ConstSource

section ConstSourceNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For $k \ge 0$ and any support `J`, `‖(constSource k J).ofLp‖ ≤ k`. -/
theorem norm_ofLp_constSource_le {k : ℝ} (hk : 0 ≤ k) (J : Finset n) :
    ‖(constSource k J).ofLp‖ ≤ k :=
  (pi_norm_le_iff_of_nonneg hk).mpr fun i ↦ by
    change |constSource k J i| ≤ k
    rw [constSource_apply]; split_ifs <;> [rw [abs_of_nonneg hk]; simp [hk]]

/-- On a nonempty support `J` with $k \ge 0$, `‖(constSource k J).ofLp‖ = k`. -/
theorem norm_ofLp_constSource {k : ℝ} (hk : 0 ≤ k) {J : Finset n}
    (hJ : J.Nonempty) : ‖(constSource k J).ofLp‖ = k := by
  refine le_antisymm (norm_ofLp_constSource_le hk J) ?_
  obtain ⟨j, hj⟩ := hJ
  calc k = |constSource k J j| := by simp [constSource_apply, hj, abs_of_nonneg hk]
    _ = ‖(constSource k J).ofLp j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖(constSource k J).ofLp‖ := norm_le_pi_norm (constSource k J).ofLp j

end ConstSourceNorm

section FeasibleBoundSet

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Signed $\ell^\infty$-feasible upper-bound set $S = \{s \in \mathbb{R} \mid \exists \mathbf{x},\,
\|\mathbf{x}\|_\infty \le s \text{ and } \mathsf{A}\mathbf{x} = \mathsf{A}(k \sum_{j \in
\mathcal{J}} \mathbf{e}_j)\}$. -/
def paperFeasibleBoundSet (A : Matrix m n ℝ) (k : ℝ) (J : Finset n) : Set ℝ :=
  {s : ℝ | ∃ x : EuclideanSpace ℝ n,
    ‖x.ofLp‖ ≤ s ∧ A.toEuclideanLin x = A.toEuclideanLin (constSource k J)}

theorem paperFeasibleBoundSet_def (A : Matrix m n ℝ) (k : ℝ) (J : Finset n) :
    paperFeasibleBoundSet A k J = {s : ℝ | ∃ x : EuclideanSpace ℝ n,
      ‖x.ofLp‖ ≤ s ∧ A.toEuclideanLin x = A.toEuclideanLin (constSource k J)} := by rfl

@[simp, grind =] theorem mem_paperFeasibleBoundSet_iff {A : Matrix m n ℝ} {k : ℝ} {J : Finset n}
    {s : ℝ} : s ∈ paperFeasibleBoundSet A k J ↔ ∃ x : EuclideanSpace ℝ n,
      ‖x.ofLp‖ ≤ s ∧ A.toEuclideanLin x = A.toEuclideanLin (constSource k J) := by rfl

/-- Nonnegative box-feasible upper-bound set $S_+ = \{s \in \mathbb{R} \mid \exists \mathbf{x},\,
0 \le \mathbf{x} \le s \text{ and } \mathsf{A}\mathbf{x} = \mathsf{A}(k \sum_{j \in \mathcal{J}}
\mathbf{e}_j)\}$. -/
def boxFeasibleBoundSet (A : Matrix m n ℝ) (k : ℝ) (J : Finset n) : Set ℝ :=
  {s : ℝ | ∃ x : EuclideanSpace ℝ n,
    (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ s) ∧ A.toEuclideanLin x = A.toEuclideanLin (constSource k J)}

theorem boxFeasibleBoundSet_def (A : Matrix m n ℝ) (k : ℝ) (J : Finset n) :
    boxFeasibleBoundSet A k J = {s : ℝ | ∃ x : EuclideanSpace ℝ n,
      (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ s) ∧
        A.toEuclideanLin x = A.toEuclideanLin (constSource k J)} := by rfl

@[simp, grind =] theorem mem_boxFeasibleBoundSet_iff {A : Matrix m n ℝ} {k : ℝ} {J : Finset n}
    {s : ℝ} : s ∈ boxFeasibleBoundSet A k J ↔ ∃ x : EuclideanSpace ℝ n,
      (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ s) ∧
        A.toEuclideanLin x = A.toEuclideanLin (constSource k J) := by rfl

/-- Every nonnegative box-feasible bound $s \ge 0$ belongs to `paperFeasibleBoundSet A k J`. -/
theorem mem_paperFeasibleBoundSet_of_mem_boxFeasibleBoundSet_of_nonneg
    {A : Matrix m n ℝ} {k : ℝ} {J : Finset n} {s : ℝ} (hs : 0 ≤ s)
    (h : s ∈ boxFeasibleBoundSet A k J) : s ∈ paperFeasibleBoundSet A k J := by
  obtain ⟨x, hx0, hxs, hAx⟩ := h
  refine ⟨x, (pi_norm_le_iff_of_nonneg hs).mpr fun i ↦ ?_, hAx⟩
  change |x i| ≤ s; rw [abs_of_nonneg (hx0 i)]; exact hxs i

/-- When `n` is nonempty, `boxFeasibleBoundSet A k J ⊆ paperFeasibleBoundSet A k J`. -/
theorem boxFeasibleBoundSet_subset_paperFeasibleBoundSet [Nonempty n]
    (A : Matrix m n ℝ) (k : ℝ) (J : Finset n) :
    boxFeasibleBoundSet A k J ⊆ paperFeasibleBoundSet A k J := by
  rintro s ⟨x, hx0, hxs, hAx⟩; obtain ⟨i₀⟩ := ‹Nonempty n›
  exact mem_paperFeasibleBoundSet_of_mem_boxFeasibleBoundSet_of_nonneg
    ((hx0 i₀).trans (hxs i₀)) ⟨x, hx0, hxs, hAx⟩

/-- Every upper bound $s \ge k \ge 0$ belongs to `boxFeasibleBoundSet A k J`. -/
theorem mem_boxFeasibleBoundSet_of_ge {k s : ℝ} (hk : 0 ≤ k) (hks : k ≤ s)
    (A : Matrix m n ℝ) (J : Finset n) : s ∈ boxFeasibleBoundSet A k J := by
  refine ⟨constSource k J, constSource_nonneg hk J, fun i ↦ ?_, rfl⟩
  rw [constSource_apply]; split_ifs <;> [exact hks; exact hk.trans hks]

/-- Every upper bound $s \ge k \ge 0$ belongs to `paperFeasibleBoundSet A k J`. -/
theorem mem_paperFeasibleBoundSet_of_ge {k s : ℝ} (hk : 0 ≤ k) (hks : k ≤ s)
    (A : Matrix m n ℝ) (J : Finset n) : s ∈ paperFeasibleBoundSet A k J :=
  mem_paperFeasibleBoundSet_of_mem_boxFeasibleBoundSet_of_nonneg (hk.trans hks)
    (mem_boxFeasibleBoundSet_of_ge hk hks A J)

end FeasibleBoundSet

/-! ### 3. Projected reformulation of box-constrained basis pursuit -/

section ProjectedReformulation

private lemma toLp_mulVec_eq_toEuclideanLin {m' n' : Type*} [Fintype n'] [DecidableEq n']
    (A : Matrix m' n' ℝ) (x : EuclideanSpace ℝ n') :
    WithLp.toLp 2 (A *ᵥ x.ofLp) = A.toEuclideanLin x := by
  simp [Matrix.toLpLin_apply]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Box-constrained basis pursuit feasibility for consistent data $\mathsf{A}\mathbf{x}^*$ is
equivalent to feasibility under the row-space projector $\mathsf{P} = \mathsf{A}^\dagger
\mathsf{A}$. -/
theorem isBoxBasisPursuitFeasible_iff_pinvProj {A : Matrix m n ℝ}
    {xStar x : EuclideanSpace ℝ n} {s : EReal} :
    IsBoxBasisPursuitFeasible A (A.toEuclideanLin xStar) s x ↔
      IsBoxBasisPursuitFeasible (pinvProj A) ((pinvProj A).toEuclideanLin xStar) s x := by
  rw [isBoxBasisPursuitFeasible_iff, isBoxBasisPursuitFeasible_iff,
    toLp_mulVec_eq_toEuclideanLin, toLp_mulVec_eq_toEuclideanLin,
    toEuclideanLin_eq_iff_pinvProj_toEuclideanLin_eq]

/-- Box-constrained basis pursuit feasibility for $\mathsf{A}\mathbf{x}^*$ is equivalent to
feasibility for $\mathsf{P}\mathbf{x} = \mathsf{A}^\dagger (\mathsf{A}\mathbf{x}^*)$. -/
theorem isBoxBasisPursuitFeasible_iff_pinvProj_pinv [DecidableEq m] {A : Matrix m n ℝ}
    {xStar x : EuclideanSpace ℝ n} {s : EReal} :
    IsBoxBasisPursuitFeasible A (A.toEuclideanLin xStar) s x ↔
      IsBoxBasisPursuitFeasible (pinvProj A)
        (A.pinv.toEuclideanLin (A.toEuclideanLin xStar)) s x := by
  rw [← pinvProj_toEuclideanLin_eq_of_eq (rfl : A.toEuclideanLin xStar = A.toEuclideanLin xStar)]
  exact isBoxBasisPursuitFeasible_iff_pinvProj

/-- Box-constrained weighted basis pursuit optimality for $\mathsf{A}\mathbf{x} =
\mathsf{A}\mathbf{x}^*$ is equivalent to optimality for $\mathsf{P}\mathbf{x} =
\mathsf{P}\mathbf{x}^*$. -/
theorem isBoxBasisPursuitSol_iff_pinvProj {w : n → ℝ} {A : Matrix m n ℝ}
    {xStar y : EuclideanSpace ℝ n} {s : EReal} :
    IsBoxBasisPursuitSol w A (A.toEuclideanLin xStar) s y ↔
      IsBoxBasisPursuitSol w (pinvProj A) ((pinvProj A).toEuclideanLin xStar) s y := by
  rw [isBoxBasisPursuitSol_iff, isBoxBasisPursuitSol_iff]
  exact and_congr isBoxBasisPursuitFeasible_iff_pinvProj
    (forall_congr' fun _ ↦ imp_congr_left isBoxBasisPursuitFeasible_iff_pinvProj)

/-- Box-constrained weighted basis pursuit optimality for $\mathsf{A}\mathbf{x} =
\mathsf{A}\mathbf{x}^*$ is equivalent to optimality for $\mathsf{P}\mathbf{x} =
\mathsf{A}^\dagger (\mathsf{A}\mathbf{x}^*)$. -/
theorem isBoxBasisPursuitSol_iff_pinvProj_pinv [DecidableEq m] {w : n → ℝ} {A : Matrix m n ℝ}
    {xStar y : EuclideanSpace ℝ n} {s : EReal} :
    IsBoxBasisPursuitSol w A (A.toEuclideanLin xStar) s y ↔
      IsBoxBasisPursuitSol w (pinvProj A)
        (A.pinv.toEuclideanLin (A.toEuclideanLin xStar)) s y := by
  rw [isBoxBasisPursuitSol_iff, isBoxBasisPursuitSol_iff]
  exact and_congr isBoxBasisPursuitFeasible_iff_pinvProj_pinv
    (forall_congr' fun _ ↦ imp_congr_left isBoxBasisPursuitFeasible_iff_pinvProj_pinv)

end ProjectedReformulation

/-! ### 4. Dual-certificate geometry and slack linear program -/

section DualCertificateRemarks

private lemma inner_eq_sum_coord {n : Type*} [Fintype n] (u v : EuclideanSpace ℝ n) :
    ⟪u, v⟫_ℝ = ∑ l : n, u l * v l := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Explicit two-source candidate dual vector
$(1 + \langle \hat{\mathbf{p}}_{j_1}, \hat{\mathbf{p}}_{j_2}\rangle)^{-1}
(\hat{\mathbf{p}}_{j_1} + \hat{\mathbf{p}}_{j_2})$ for $\hat{\mathbf{p}}_j =
\mathsf{P}\mathbf{e}_j / \|\mathsf{P}\mathbf{e}_j\|_2$. -/
noncomputable def twoSourceDualCertVec (A : Matrix m n ℝ) (j₁ j₂ : n) : EuclideanSpace ℝ n :=
  (1 + ⟪normProjCol A j₁, normProjCol A j₂⟫_ℝ)⁻¹ • (normProjCol A j₁ + normProjCol A j₂)

theorem twoSourceDualCertVec_def (A : Matrix m n ℝ) (j₁ j₂ : n) :
    twoSourceDualCertVec A j₁ j₂ =
      (1 + ⟪normProjCol A j₁, normProjCol A j₂⟫_ℝ)⁻¹ •
        (normProjCol A j₁ + normProjCol A j₂) := by rfl

/-- Whenever $\mathbf{e}_{j_1}, \mathbf{e}_{j_2} \notin \mathcal{N}(\mathsf{A})$ and
$1 + \langle \hat{\mathbf{p}}_{j_1}, \hat{\mathbf{p}}_{j_2}\rangle \neq 0$, `twoSourceDualCertVec`
satisfies the active-set equality $\langle \hat{\mathbf{p}}_j, \mathbf{c}\rangle = 1$ for
$j \in \{j_1, j_2\}$. -/
theorem inner_normProjCol_twoSourceDualCertVec {A : Matrix m n ℝ} {j₁ j₂ : n}
    (hj₁ : A.toEuclideanLin (EuclideanSpace.single j₁ 1) ≠ 0)
    (hj₂ : A.toEuclideanLin (EuclideanSpace.single j₂ 1) ≠ 0)
    (hden : 1 + ⟪normProjCol A j₁, normProjCol A j₂⟫_ℝ ≠ 0)
    {j : n} (hj : j ∈ ({j₁, j₂} : Set n)) :
    ⟪normProjCol A j, twoSourceDualCertVec A j₁ j₂⟫_ℝ = 1 := by
  have hn₁ : ⟪normProjCol A j₁, normProjCol A j₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_normProjCol hj₁, one_pow]
  have hn₂ : ⟪normProjCol A j₂, normProjCol A j₂⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_normProjCol hj₂, one_pow]
  rw [twoSourceDualCertVec_def, real_inner_smul_right, inner_add_right]
  rcases hj with rfl | hj₂_mem
  · rw [hn₁, inv_mul_cancel₀ hden]
  · have hsum : ⟪normProjCol A j₂, normProjCol A j₁⟫_ℝ + 1 =
        1 + ⟪normProjCol A j₁, normProjCol A j₂⟫_ℝ := by rw [real_inner_comm, add_comm]
    rw [Set.mem_singleton_iff.mp hj₂_mem, hn₂, hsum, inv_mul_cancel₀ hden]

/-- Coordinate linear-system and strict-inequality characterization of `IsSupportDualCert A J c`. -/
theorem isSupportDualCert_iff_sum_coord {A : Matrix m n ℝ} {J : Set n} {c : EuclideanSpace ℝ n} :
    IsSupportDualCert A J c ↔
      (∀ j ∈ J, (∑ l : n, normProjCol A j l * c l) - 1 = 0) ∧
        ∀ i ∈ Jᶜ, (∑ l : n, normProjCol A i l * c l) - 1 < 0 := by
  rw [isSupportDualCert_iff]; simp_rw [inner_eq_sum_coord, sub_eq_zero, sub_lt_zero]

/-- Slack linear-programming feasibility predicate for testing overlap between the active linear
system on `J` and the strict convex half-spaces on `Jᶜ` at margin parameter `δ`. -/
def IsCertSlackLPFeasible (A : Matrix m n ℝ) (J : Set n) (δ : ℝ)
    (c ε : EuclideanSpace ℝ n) : Prop :=
  (∀ j ∈ J, (∑ l : n, normProjCol A j l * c l) - 1 = 0) ∧
    (∀ i ∈ Jᶜ, (∑ l : n, normProjCol A i l * c l) - 1 + δ + ε i = 0) ∧ ∀ i ∈ Jᶜ, 0 ≤ ε i

theorem isCertSlackLPFeasible_def (A : Matrix m n ℝ) (J : Set n) (δ : ℝ)
    (c ε : EuclideanSpace ℝ n) :
    IsCertSlackLPFeasible A J δ c ε =
      ((∀ j ∈ J, (∑ l : n, normProjCol A j l * c l) - 1 = 0) ∧
        (∀ i ∈ Jᶜ, (∑ l : n, normProjCol A i l * c l) - 1 + δ + ε i = 0) ∧
          ∀ i ∈ Jᶜ, 0 ≤ ε i) := by rfl

@[simp, grind =] theorem isCertSlackLPFeasible_iff {A : Matrix m n ℝ} {J : Set n} {δ : ℝ}
    {c ε : EuclideanSpace ℝ n} :
    IsCertSlackLPFeasible A J δ c ε ↔ (∀ j ∈ J, (∑ l : n, normProjCol A j l * c l) - 1 = 0) ∧
      (∀ i ∈ Jᶜ, (∑ l : n, normProjCol A i l * c l) - 1 + δ + ε i = 0) ∧
        ∀ i ∈ Jᶜ, 0 ≤ ε i := by rfl

/-- For any $\delta > 0$, feasibility of `(c, ε)` in the slack linear program implies that `c` is a
support dual certificate for `J`. -/
theorem isSupportDualCert_of_isCertSlackLPFeasible {A : Matrix m n ℝ} {J : Set n} {δ : ℝ}
    (hδ : 0 < δ) {c ε : EuclideanSpace ℝ n} (hLP : IsCertSlackLPFeasible A J δ c ε) :
    IsSupportDualCert A J c := by
  exact isSupportDualCert_iff_sum_coord.mpr
    ⟨hLP.1, fun i hi ↦ by linarith [hLP.2.1 i hi, hLP.2.2 i hi]⟩

/-- Every support dual certificate `c` on a finite index set admits a positive margin $\delta > 0$
and nonnegative slack vector `ε` satisfying `IsCertSlackLPFeasible A J δ c ε`. -/
theorem exists_isCertSlackLPFeasible_of_isSupportDualCert {A : Matrix m n ℝ} {J : Set n}
    {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A J c) :
    ∃ δ > 0, ∃ ε : EuclideanSpace ℝ n, IsCertSlackLPFeasible A J δ c ε := by
  obtain ⟨γ, hγ, hmargin⟩ := hc.exists_isMarginDualCert; let δ : ℝ := 1 - γ
  let ε : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ 1 - δ - ∑ l : n, normProjCol A i l * c l
  refine ⟨δ, sub_pos.mpr hγ, ε, (isSupportDualCert_iff_sum_coord.mp hc).1,
    fun i _ ↦ by dsimp [ε]; ring, fun i hi ↦ ?_⟩
  have hlt := (inner_eq_sum_coord (normProjCol A i) c).symm.trans_lt (hmargin.lt_margin hi)
  change 0 ≤ 1 - (1 - γ) - ∑ l : n, normProjCol A i l * c l; linarith

end DualCertificateRemarks

/-! ### 5. Karush–Kuhn–Tucker optimality conditions and strict complementary slackness -/

abbrev _root_.Matrix.vecL1Norm {n : Type*} [Fintype n] (x : n → ℝ) : ℝ := ∑ i, |x i|

section KKTOptimality
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma toLp_pinvProj_transpose_mulVec (A : Matrix m n ℝ) (lam : EuclideanSpace ℝ n) :
    WithLp.toLp 2 ((pinvProj A)ᵀ *ᵥ lam.ofLp) = (pinvProj A).toEuclideanLin lam := by
  rw [pinvProj_transpose]
  simp [Matrix.toLpLin_apply]

/-- **Strong-duality KKT characterization of nonnegative weighted basis pursuit.** At $s = \infty$,
$\mathbf{x}^*$ solves weighted basis pursuit for $\mathsf{A}\mathbf{x} = \mathsf{A}\mathbf{x}^*$ if
and only if there exist multipliers $(\boldsymbol{\lambda}, \boldsymbol{\mu})$ satisfying the
projected KKT system for $\mathsf{P}\mathbf{x} = \mathsf{P}\mathbf{x}^*$. -/
theorem isBoxBasisPursuitSol_top_iff_exists_pinvProj_kkt {A : Matrix m n ℝ}
    {xStar : EuclideanSpace ℝ n} :
    IsBoxBasisPursuitSol (colProjWeight A) A (A.toEuclideanLin xStar) ⊤ xStar ↔
      ∃ (lam μ : EuclideanSpace ℝ n),
        IsNonnegBasisPursuitKKT (colProjWeight A) (pinvProj A)
          ((pinvProj A).toEuclideanLin xStar) xStar lam μ := by
  rw [isBoxBasisPursuitSol_iff_pinvProj,
    isBoxBasisPursuitSol_top_iff_exists_kkt (colProjWeight_nonneg A)]

/-- **Piecewise $\ell^1$-subdifferential reformulation of the projected KKT system.** When no
standard basis vector lies in $\mathcal{N}(\mathsf{A})$, the projected KKT system at $\mathbf{x}^*$
holds if and only if $\mathbf{x}^*$ is feasible, $\boldsymbol{\mu} \ge 0$,
$\langle \mathbf{x}^*, \boldsymbol{\mu}\rangle = 0$, and there exists an unweighted $\ell^1$
subgradient $\mathbf{g} \in \partial \|\mathbf{x}^*\|_1$ matching $\mathsf{P}\boldsymbol{\lambda}$
on $\mathrm{supp}(\mathbf{x}^*)$ and $\mathsf{P}\boldsymbol{\lambda} + \boldsymbol{\mu}$ on
$\mathrm{supp}(\mathbf{x}^*)^c$ after $\mathsf{W}$-scaling. -/
theorem pinvProj_kkt_iff_vecL1Norm_subdifferential {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar lam μ : EuclideanSpace ℝ n} :
    IsNonnegBasisPursuitKKT (colProjWeight A) (pinvProj A)
        ((pinvProj A).toEuclideanLin xStar) xStar lam μ ↔
      IsBoxBasisPursuitFeasible (pinvProj A) ((pinvProj A).toEuclideanLin xStar) ⊤ xStar ∧
        (∀ i, 0 ≤ μ i) ∧ ⟪xStar, μ⟫_ℝ = 0 ∧
        ∃ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
            (fun z : EuclideanSpace ℝ n ↦ (Matrix.vecL1Norm z.ofLp : EReal)) xStar,
          (∀ j ∈ support xStar,
              (colProjDiag A).toEuclideanLin g j = (pinvProj A).toEuclideanLin lam j) ∧
            ∀ i ∈ (support xStar)ᶜ,
              (colProjDiag A).toEuclideanLin g i = (pinvProj A).toEuclideanLin lam i + μ i := by
  have hw_pos : ∀ i, 0 < colProjWeight A i := fun i ↦ colProjWeight_pos_of_ne_zero (hA i)
  refine ⟨fun hkkt ↦ ?_, fun ⟨hfeas, hμ_nonneg, hcompl, g, hg_sub, hsupp, hcompl_eq⟩ ↦ ?_⟩
  · have hmem := hkkt.mem_subdifferential
    rw [subdifferential_diagWeightedL1_eq_image_diagonal hw_pos xStar, ← colProjDiag_def,
      toLp_pinvProj_transpose_mulVec, Set.mem_image] at hmem
    obtain ⟨g, hg_sub, hg_eq⟩ := hmem
    refine ⟨hkkt.feasible, hkkt.mu_nonneg, hkkt.inner_eq_zero, g, hg_sub, fun j hj ↦ ?_,
      fun i _ ↦ congrArg (fun v : EuclideanSpace ℝ n ↦ v i) hg_eq⟩
    have hgj := congrArg (fun v : EuclideanSpace ℝ n ↦ v j) hg_eq
    rwa [PiLp.add_apply, hkkt.mu_eq_zero_of_mem_support hj, add_zero] at hgj
  · have hμ_zero : ∀ j ∈ support xStar, μ j = 0 := fun j hj ↦ by
      have hinner := hcompl
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real] at hinner
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hμ_nonneg i) (hfeas.nonneg i)).mp hinner
      exact (mul_eq_zero.mp (hall j (Finset.mem_univ j))).resolve_right (mem_support.mp hj)
    rw [isNonnegBasisPursuitKKT_iff, toLp_pinvProj_transpose_mulVec,
      subdifferential_diagWeightedL1_eq_image_diagonal hw_pos xStar, ← colProjDiag_def]
    refine ⟨hfeas, hμ_nonneg, hcompl, g, hg_sub, ?_⟩
    ext i; by_cases hi : i ∈ support xStar
    · rw [PiLp.add_apply, hμ_zero i hi, add_zero, hsupp i hi]
    · rw [PiLp.add_apply, hcompl_eq i hi]

/-- **Weak dual certificate bounds from the projected KKT system.** Any KKT multiplier
$\boldsymbol{\lambda}$ satisfies $\langle \mathsf{P}\mathbf{e}_j, \boldsymbol{\lambda}\rangle = w_j$
on $\mathrm{supp}(\mathbf{x}^*)$ and $\langle \mathsf{P}\mathbf{e}_i, \boldsymbol{\lambda}\rangle
\le w_i$ on $\mathrm{supp}(\mathbf{x}^*)^c$. -/
theorem pinvProj_kkt_inner_eq_and_le {A : Matrix m n ℝ} {xStar lam μ : EuclideanSpace ℝ n}
    (hkkt : IsNonnegBasisPursuitKKT (colProjWeight A) (pinvProj A)
      ((pinvProj A).toEuclideanLin xStar) xStar lam μ) :
    (∀ j ∈ support xStar,
        ⟪(pinvProj A).toEuclideanLin (EuclideanSpace.single j 1), lam⟫_ℝ = colProjWeight A j) ∧
      ∀ i ∈ (support xStar)ᶜ,
        ⟪(pinvProj A).toEuclideanLin (EuclideanSpace.single i 1), lam⟫_ℝ ≤ colProjWeight A i := by
  refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · have h := hkkt.apply_eq_on_support (colProjWeight_nonneg A) j hj; rw [pinvProj_transpose] at h
    change (pinvProj A).toEuclideanLin lam j = colProjWeight A j at h
    rwa [pinvProj_toEuclideanLin_apply] at h
  · have h := hkkt.apply_le_on_compl (colProjWeight_nonneg A) i hi; rw [pinvProj_transpose] at h
    change (pinvProj A).toEuclideanLin lam i ≤ colProjWeight A i at h
    rwa [pinvProj_toEuclideanLin_apply] at h

/-- **Strict complementary slackness yields a support dual certificate.** When no standard basis
vector lies in $\mathcal{N}(\mathsf{A})$ and $\mu_i > 0$ for all $i \in
\mathrm{supp}(\mathbf{x}^*)^c$, the KKT multiplier $\boldsymbol{\lambda}$ satisfies
`IsSupportDualCert A (support xStar) lam`. -/
theorem isSupportDualCert_of_pinvProj_kkt_strict_compl {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0) {xStar lam μ : EuclideanSpace ℝ n}
    (hkkt : IsNonnegBasisPursuitKKT (colProjWeight A) (pinvProj A)
      ((pinvProj A).toEuclideanLin xStar) xStar lam μ)
    (hμ : ∀ i ∈ (support xStar)ᶜ, 0 < μ i) :
    IsSupportDualCert A (support xStar) lam := by
  rw [isSupportDualCert_iff]; refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · have hw : colProjWeight A j ≠ 0 := (colProjWeight_pos_of_ne_zero (hA j)).ne'
    have h := (pinvProj_kkt_inner_eq_and_le hkkt).1 j hj
    rw [inner_pinvProj_single_eq (hA j) lam] at h
    exact mul_left_cancel₀ hw (h.trans (mul_one _).symm)
  · have hw : 0 < colProjWeight A i := colProjWeight_pos_of_ne_zero (hA i)
    have h := hkkt.apply_lt_on_compl_of_mu_pos (colProjWeight_nonneg A) hμ i hi
    rw [pinvProj_transpose] at h
    change (pinvProj A).toEuclideanLin lam i < colProjWeight A i at h
    rw [pinvProj_toEuclideanLin_apply, inner_pinvProj_single_eq (hA i) lam] at h
    exact lt_of_mul_lt_mul_left (h.trans_eq (mul_one _).symm) hw.le

/-- **Support dual certificates construct strict-complementary KKT multipliers.** When no standard
basis vector lies in $\mathcal{N}(\mathsf{A})$ and $\mathbf{x}^* \ge 0$, any support dual
certificate `c` pairs with $\boldsymbol{\mu} = \mathbf{w} - \mathsf{P}\mathbf{c}$ to satisfy the
projected KKT system with $\mu_i > 0$ on $\mathrm{supp}(\mathbf{x}^*)^c$. -/
theorem exists_strict_compl_pinvProj_kkt_of_supportDualCert {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar : EuclideanSpace ℝ n} (hxStar : ∀ i, 0 ≤ xStar i)
    {c : EuclideanSpace ℝ n} (hc : IsSupportDualCert A (support xStar) c) :
    ∃ μ : EuclideanSpace ℝ n,
      IsNonnegBasisPursuitKKT (colProjWeight A) (pinvProj A)
        ((pinvProj A).toEuclideanLin xStar) xStar c μ ∧ ∀ i ∈ (support xStar)ᶜ, 0 < μ i := by
  let μ : EuclideanSpace ℝ n := WithLp.toLp 2 (colProjWeight A) - (pinvProj A).toEuclideanLin c
  have hμ_apply (i : n) : μ i = colProjWeight A i * (1 - ⟪normProjCol A i, c⟫_ℝ) := by
    change colProjWeight A i - (pinvProj A).toEuclideanLin c i = _
    rw [pinvProj_toEuclideanLin_apply, inner_pinvProj_single_eq (hA i) c, mul_sub, mul_one]
  have hμ_pos : ∀ i ∈ (support xStar)ᶜ, 0 < μ i := fun i hi ↦ by
    rw [hμ_apply]; exact mul_pos (colProjWeight_pos_of_ne_zero (hA i)) (sub_pos.mpr (hc.lt_one hi))
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
    by_cases hi : i ∈ support xStar
    · rw [hμ_apply, hc.eq_one hi, sub_self, mul_zero]
    · exact (hμ_pos i hi).le
  have hx_feas : IsBoxBasisPursuitFeasible (pinvProj A)
      ((pinvProj A).toEuclideanLin xStar) ⊤ xStar := by
    rw [isBoxBasisPursuitFeasible_iff, extendedBox_zero_top]
    exact ⟨hxStar, toLp_mulVec_eq_toEuclideanLin (pinvProj A) xStar⟩
  refine ⟨μ, isNonnegBasisPursuitKKT_iff.mpr ⟨hx_feas, hμ_nonneg, ?_, ?_⟩, hμ_pos⟩
  · rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    by_cases hi : xStar i = 0
    · rw [hi, mul_zero]
    · rw [hμ_apply, hc.eq_one (mem_support.mpr hi), sub_self, mul_zero, zero_mul]
  · rw [toLp_pinvProj_transpose_mulVec, add_sub_cancel,
      mem_subdifferential_diagWeightedL1_of_nonneg_iff (colProjWeight_nonneg A) hxStar]
    exact ⟨fun _ _ ↦ rfl, fun i _ ↦ ⟨neg_le_self (colProjWeight_nonneg A i), le_rfl⟩⟩

/-- Exact equivalence between support dual certificates and projected KKT multipliers satisfying
strict complementary slackness at $\mathbf{x}^* \ge 0$. -/
theorem isSupportDualCert_iff_exists_strict_compl_pinvProj_kkt {A : Matrix m n ℝ}
    (hA : ∀ i, A.toEuclideanLin (EuclideanSpace.single i 1) ≠ 0)
    {xStar c : EuclideanSpace ℝ n} (hxStar : ∀ i, 0 ≤ xStar i) :
    IsSupportDualCert A (support xStar) c ↔
      ∃ μ : EuclideanSpace ℝ n,
        IsNonnegBasisPursuitKKT (colProjWeight A) (pinvProj A)
          ((pinvProj A).toEuclideanLin xStar) xStar c μ ∧ ∀ i ∈ (support xStar)ᶜ, 0 < μ i :=
  ⟨exists_strict_compl_pinvProj_kkt_of_supportDualCert hA hxStar,
    fun ⟨_, hkkt, hμ⟩ ↦ isSupportDualCert_of_pinvProj_kkt_strict_compl hA hkkt hμ⟩

end KKTOptimality

end Papers.arxiv_2206_06069
