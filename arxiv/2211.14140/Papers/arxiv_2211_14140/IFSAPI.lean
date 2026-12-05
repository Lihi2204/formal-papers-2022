module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: José Pedro Gaivão, "Hausdorff dimension of the exceptional
set of interval piecewise affine contractions", arXiv:2211.14140 (v1,
2022-11-25), https://arxiv.org/abs/2211.14140. Original paper copyright (c) 2022
the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2211_14140.Defs

/-!
# IFS, Piecewise Contraction, and Word Map API (`arXiv:2211.14140v1`)

This module provides the foundational API for injective iterated function systems, the ordered
breakpoint chamber $\Omega_k$, uniform breakpoint shifts, branch evaluation of piecewise
contractions, optimal branch Lipschitz constants $\mathrm{Lip}(\Phi_i)$, the maximum contraction
factor $\lambda_\Phi$, branch fixed points $z_i$, attracting radius $r_\Phi$, attracting
interval $K_\Phi = [-2 r_\Phi, 2 r_\Phi]$, and iterated word maps $\phi_\omega$ from José Pedro
Gaivão, *Hausdorff dimension of the exceptional set of interval piecewise affine contractions*
(`arXiv:2211.14140v1`), strictly inside `namespace Papers.arxiv_2211_14140`.

## Main declarations

- `Papers.arxiv_2211_14140.isHyperbolicIFS_iff_forall_exists_contractingWith`,
  `Papers.arxiv_2211_14140.IsInjectiveIFS.isHyperbolicIFS`,
  `Papers.arxiv_2211_14140.IsInjectiveIFS.injective`,
  `Papers.arxiv_2211_14140.isInjectiveIFS_halfContractionIFS`
- `Papers.arxiv_2211_14140.shiftBreakpoints_zero`,
  `Papers.arxiv_2211_14140.shiftBreakpoints_add`,
  `Papers.arxiv_2211_14140.strictMono_shiftBreakpoints_iff`,
  `Papers.arxiv_2211_14140.shiftBreakpoints_mem_omegaSimplex_iff`
- `Papers.arxiv_2211_14140.piecewiseContraction_of_lt_first`,
  `Papers.arxiv_2211_14140.piecewiseContraction_of_mem_Ico`,
  `Papers.arxiv_2211_14140.piecewiseContraction_of_last_le`,
  `Papers.arxiv_2211_14140.exists_branch_eq_piecewiseContraction`
- `Papers.arxiv_2211_14140.lipConst_nonneg`,
  `Papers.arxiv_2211_14140.lipschitzWith_toNNReal_lipConst`,
  `Papers.arxiv_2211_14140.ifsLambda_nonneg`,
  `Papers.arxiv_2211_14140.ifsLambda_lt_one`,
  `Papers.arxiv_2211_14140.ifsLambda_pos`,
  `Papers.arxiv_2211_14140.dist_branch_le_ifsLambda_mul`
- `Papers.arxiv_2211_14140.branchFixedPt_spec`,
  `Papers.arxiv_2211_14140.branchFixedPt_branch_spec`,
  `Papers.arxiv_2211_14140.ifsRadius_nonneg`,
  `Papers.arxiv_2211_14140.one_sub_ifsLambda_mul_ifsRadius`,
  `Papers.arxiv_2211_14140.ifsRadius_pos_iff`,
  `Papers.arxiv_2211_14140.ifsRadius_eq_zero_iff`,
  `Papers.arxiv_2211_14140.branch_abs_le_ifsRadius`,
  `Papers.arxiv_2211_14140.mem_attractingInterval_iff_abs_le`,
  `Papers.arxiv_2211_14140.zero_mem_attractingInterval`,
  `Papers.arxiv_2211_14140.isCompact_attractingInterval`
- `Papers.arxiv_2211_14140.wordMap_succ_cons`,
  `Papers.arxiv_2211_14140.wordMap_one`,
  `Papers.arxiv_2211_14140.wordMap_append`,
  `Papers.arxiv_2211_14140.dist_wordMap_le`,
  `Papers.arxiv_2211_14140.lipschitzWith_wordMap`,
  `Papers.arxiv_2211_14140.contractingWith_wordMap`,
  `Papers.arxiv_2211_14140.injective_wordMap`,
  `Papers.arxiv_2211_14140.exists_wordMap_eq_iterate`

## Source correspondence

- Section 1 (`def of f`): `isHyperbolicIFS_iff_forall_exists_contractingWith`,
  `IsInjectiveIFS.isHyperbolicIFS`, `IsInjectiveIFS.injective`,
  `shiftBreakpoints_mem_omegaSimplex_iff`, `piecewiseContraction_of_lt_first`,
  `piecewiseContraction_of_mem_Ico`, `piecewiseContraction_of_last_le`,
  `exists_branch_eq_piecewiseContraction`
- Section 2 (`prelim`): `lipConst_*`, `ifsLambda_*`, `branchFixedPt_*`, `ifsMaxFixedNorm_*`,
  `ifsRadius_*`, `branch_abs_le_ifsRadius`, `attractingInterval` lemmas, `wordMap_*`,
  `dist_wordMap_le`, `lipschitzWith_wordMap`, `contractingWith_wordMap`, `injective_wordMap`,
  `exists_wordMap_eq_iterate`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14140

open Set Filter
open scoped NNReal Topology

/-! ### 1. Injective IFSs, $\Omega_k$, Breakpoint Shifts, and Branch Evaluation -/

section PiecewiseContractions

/-- A finite family $\Phi : \mathrm{Fin}\,k \to \mathbb{R} \to \mathbb{R}$ is a hyperbolic IFS if
and only if each branch $\Phi_i$ is a Lipschitz contraction on $\mathbb{R}$. -/
theorem isHyperbolicIFS_iff_forall_exists_contractingWith {k : ℕ} {Φ : Fin k → ℝ → ℝ} :
    Dynamics.IsHyperbolicIFS Φ ↔ ∀ i : Fin k, ∃ K : ℝ≥0, ContractingWith K (Φ i) := by
  rw [Dynamics.isHyperbolicIFS_iff]
  constructor
  · rintro ⟨r, hr⟩ i
    exact ⟨r, hr.contractingWith i⟩
  · intro h
    choose K hK using h
    refine ⟨Finset.univ.sup K, Dynamics.isHyperbolicIFSWith_iff.mpr ⟨?_, ?_⟩⟩
    · exact (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun i _ ↦ (hK i).1
    · exact fun i ↦ (hK i).2.weaken (Finset.le_sup (Finset.mem_univ i))

/-- Every injective IFS is hyperbolic. -/
theorem IsInjectiveIFS.isHyperbolicIFS {k : ℕ} {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ) :
    Dynamics.IsHyperbolicIFS Φ := (isInjectiveIFS_iff.mp hΦ).1

/-- Every branch of an injective IFS is injective. -/
theorem IsInjectiveIFS.injective {k : ℕ} {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ) (i : Fin k) :
    Function.Injective (Φ i) := (isInjectiveIFS_iff.mp hΦ).2 i

/-- Concrete intended-domain witness: `Dynamics.halfContractionIFS` is an injective two-branch IFS
on $\mathbb{R}$. -/
theorem isInjectiveIFS_halfContractionIFS : IsInjectiveIFS Dynamics.halfContractionIFS := by
  refine isInjectiveIFS_iff.mpr ⟨Dynamics.isHyperbolicIFS_halfContractionIFS, fun i x y hxy ↦ ?_⟩
  simp only [Dynamics.halfContractionIFS_apply] at hxy
  linarith

/-- Shifting breakpoints by $0$ leaves the tuple unchanged. -/
@[simp]
theorem shiftBreakpoints_zero {k : ℕ} (a : Fin (k - 1) → ℝ) : shiftBreakpoints a 0 = a := by
  ext i; simp

/-- Iterated uniform shifts of breakpoints add their translation parameters. -/
theorem shiftBreakpoints_add {k : ℕ} (a : Fin (k - 1) → ℝ) (δ₁ δ₂ : ℝ) :
    shiftBreakpoints (shiftBreakpoints a δ₁) δ₂ = shiftBreakpoints a (δ₁ + δ₂) := by
  ext i; simp [add_assoc]

/-- Uniformly shifting breakpoints preserves strict monotonicity. -/
@[simp]
theorem strictMono_shiftBreakpoints_iff {k : ℕ} {a : Fin (k - 1) → ℝ} {δ : ℝ} :
    StrictMono (shiftBreakpoints a δ) ↔ StrictMono a := by
  simp only [StrictMono, shiftBreakpoints_apply, add_lt_add_iff_right]

/-- Uniformly shifting breakpoints preserves membership in `omegaSimplex k`. -/
theorem shiftBreakpoints_mem_omegaSimplex_iff {k : ℕ} {a : Fin (k - 1) → ℝ} {δ : ℝ} :
    shiftBreakpoints a δ ∈ omegaSimplex k ↔ a ∈ omegaSimplex k := by
  simp only [mem_omegaSimplex_iff, strictMono_shiftBreakpoints_iff]

/-- On $(-\infty, a_1)$, the piecewise contraction $f_{\Phi, a}$ agrees with the first branch
$\Phi_0$. -/
theorem piecewiseContraction_of_lt_first {k : ℕ} (hk : 2 ≤ k) (Φ : Fin k → ℝ → ℝ)
    {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k) {x : ℝ} (hx : x < a ⟨0, by omega⟩) :
    piecewiseContraction Φ a x = Φ ⟨0, by omega⟩ x := by
  have ha' : StrictMono a := mem_omegaSimplex_iff.mp ha
  rw [piecewiseContraction_def, dite_eq_left (by omega)]
  have hempty : (Finset.univ.filter fun j : Fin (k - 1) ↦ a j ≤ x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    have hj : a ⟨0, by omega⟩ ≤ a j := ha'.monotone (Nat.zero_le j.1)
    linarith
  have hfin : (⟨(Finset.univ.filter fun j : Fin (k - 1) ↦ a j ≤ x).card,
      (Finset.card_le_univ _).trans_lt (by simp; omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
    Fin.ext (by simp [hempty])
  rw [hfin]

/-- On $[a_{i-1}, a_i)$ for $1 \le i < k - 1$, the piecewise contraction $f_{\Phi, a}$ agrees with
branch $\Phi_i$. -/
theorem piecewiseContraction_of_mem_Ico {k : ℕ} (hk : 2 ≤ k) (Φ : Fin k → ℝ → ℝ)
    {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < k - 1)
    {x : ℝ} (hx : x ∈ Set.Ico (a ⟨i - 1, by omega⟩) (a ⟨i, hi2⟩)) :
    piecewiseContraction Φ a x = Φ ⟨i, by omega⟩ x := by
  have ha' : StrictMono a := mem_omegaSimplex_iff.mp ha
  rw [piecewiseContraction_def, dite_eq_left (by omega)]
  have hfilter :
      (Finset.univ.filter fun j : Fin (k - 1) ↦ a j ≤ x) =
        Finset.univ.map ⟨fun m : Fin i ↦ ⟨m.1, by omega⟩,
          fun m₁ m₂ hm ↦ Fin.ext (Fin.mk.inj hm)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hjx
      have hji : j.1 < i := by
        by_contra! hij
        have haj : a ⟨i, hi2⟩ ≤ a j := ha'.monotone hij
        linarith [hx.2]
      exact ⟨⟨j.1, hji⟩, rfl⟩
    · rintro ⟨m, rfl⟩
      have hm_le : (⟨m.1, by omega⟩ : Fin (k - 1)) ≤ ⟨i - 1, by omega⟩ :=
        show m.1 ≤ i - 1 by omega
      exact (ha'.monotone hm_le).trans hx.1
  have hfin : (⟨(Finset.univ.filter fun j : Fin (k - 1) ↦ a j ≤ x).card,
      (Finset.card_le_univ _).trans_lt (by simp; omega)⟩ : Fin k) = ⟨i, by omega⟩ :=
    Fin.ext (by simp [hfilter])
  rw [hfin]

/-- On $[a_{k-1}, +\infty)$, the piecewise contraction $f_{\Phi, a}$ agrees with the last branch
$\Phi_{k-1}$. -/
theorem piecewiseContraction_of_last_le {k : ℕ} (hk : 2 ≤ k) (Φ : Fin k → ℝ → ℝ)
    {a : Fin (k - 1) → ℝ} (ha : a ∈ omegaSimplex k) {x : ℝ} (hx : a ⟨k - 2, by omega⟩ ≤ x) :
    piecewiseContraction Φ a x = Φ ⟨k - 1, by omega⟩ x := by
  have ha' : StrictMono a := mem_omegaSimplex_iff.mp ha
  rw [piecewiseContraction_def, dite_eq_left (by omega)]
  have huniv : (Finset.univ.filter fun j : Fin (k - 1) ↦ a j ≤ x) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro j _
    have hj : j ≤ ⟨k - 2, by omega⟩ := show j.1 ≤ k - 2 by omega
    exact (ha'.monotone hj).trans hx
  have hfin : (⟨(Finset.univ.filter fun j : Fin (k - 1) ↦ a j ≤ x).card,
      (Finset.card_le_univ _).trans_lt (by simp; omega)⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by simp [huniv])
  rw [hfin]

/-- When $k > 0$, every value $f_{\Phi, a}(x)$ coincides with $\Phi_i(x)$ for some branch
$i \in \mathrm{Fin}\,k$. -/
theorem exists_branch_eq_piecewiseContraction {k : ℕ} (hk : 0 < k) (Φ : Fin k → ℝ → ℝ)
    (a : Fin (k - 1) → ℝ) (x : ℝ) :
    ∃ i : Fin k, piecewiseContraction Φ a x = Φ i x := by
  rw [piecewiseContraction_def, dite_eq_left hk]
  exact ⟨_, rfl⟩

end PiecewiseContractions

/-! ### 2. Contraction Constants, Branch Fixed Points, and Attracting Interval -/

section ContractionParameters

/-- The optimal Lipschitz constant `lipConst φ` is nonnegative. -/
theorem lipConst_nonneg (φ : ℝ → ℝ) : 0 ≤ lipConst φ := by
  rw [lipConst_def]
  exact Real.sInf_nonneg fun _ hL ↦ hL.1

/-- If $\varphi$ is $K$-Lipschitz, then $\mathrm{Lip}(\varphi) \le K$. -/
theorem lipConst_le_of_lipschitzWith {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    lipConst φ ≤ K := by
  rw [lipConst_def]
  exact csInf_le ⟨0, fun _ hL ↦ hL.1⟩ ⟨K.2, by simpa using hφ⟩

/-- Every Lipschitz map $\varphi : \mathbb{R} \to \mathbb{R}$ is Lipschitz with its optimal
constant `Real.toNNReal (lipConst φ)`. -/
theorem lipschitzWith_toNNReal_lipConst {φ : ℝ → ℝ} (hφ : ∃ K : ℝ≥0, LipschitzWith K φ) :
    LipschitzWith (Real.toNNReal (lipConst φ)) φ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (lipConst_nonneg φ)]
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hxy | hxy
  · simp [dist_eq_zero.mp hxy.symm]
  · rw [← div_le_iff₀ hxy, lipConst_def]
    obtain ⟨K, hK⟩ := hφ
    refine le_csInf ⟨K, K.2, by simpa using hK⟩ fun L hL ↦ ?_
    rw [div_le_iff₀ hxy]
    have hdist := hL.2.dist_le_mul x y
    rwa [Real.coe_toNNReal L hL.1] at hdist

/-- Distance bound $\mathrm{dist}(\varphi(x), \varphi(y)) \le \mathrm{Lip}(\varphi)\,
\mathrm{dist}(x, y)$ for a Lipschitz map $\varphi : \mathbb{R} \to \mathbb{R}$. -/
theorem dist_le_lipConst_mul {φ : ℝ → ℝ} (hφ : ∃ K : ℝ≥0, LipschitzWith K φ) (x y : ℝ) :
    dist (φ x) (φ y) ≤ lipConst φ * dist x y := by
  have h := (lipschitzWith_toNNReal_lipConst hφ).dist_le_mul x y
  rwa [Real.coe_toNNReal _ (lipConst_nonneg φ)] at h

/-- If $\varphi$ is a contraction with factor $K < 1$, then $\mathrm{Lip}(\varphi) < 1$. -/
theorem lipConst_lt_one_of_contractingWith {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : ContractingWith K φ) :
    lipConst φ < 1 :=
  (lipConst_le_of_lipschitzWith hφ.2).trans_lt (NNReal.coe_lt_one.mpr hφ.1)

/-- Every contracting map $\varphi : \mathbb{R} \to \mathbb{R}$ is `ContractingWith` its optimal
Lipschitz constant `Real.toNNReal (lipConst φ)`. -/
theorem contractingWith_toNNReal_lipConst {φ : ℝ → ℝ} (hφ : ∃ K : ℝ≥0, ContractingWith K φ) :
    ContractingWith (Real.toNNReal (lipConst φ)) φ := by
  obtain ⟨K, hK⟩ := hφ
  exact ⟨Real.toNNReal_lt_one.mpr (lipConst_lt_one_of_contractingWith hK),
    lipschitzWith_toNNReal_lipConst ⟨K, hK.2⟩⟩

/-- An injective Lipschitz map $\varphi : \mathbb{R} \to \mathbb{R}$ has strictly positive optimal
Lipschitz constant. -/
theorem lipConst_pos_of_injective {φ : ℝ → ℝ} (hφ : ∃ K : ℝ≥0, LipschitzWith K φ)
    (hinj : Function.Injective φ) :
    0 < lipConst φ := by
  refine lt_of_le_of_ne (lipConst_nonneg φ) fun hzero ↦ ?_
  have hdist := dist_le_lipConst_mul hφ 0 1
  rw [← hzero, zero_mul, dist_le_zero] at hdist
  exact zero_ne_one (hinj hdist)

/-- Each branch Lipschitz constant $\mathrm{Lip}(\Phi_i)$ is bounded above by $\lambda_\Phi$. -/
theorem lipConst_le_ifsLambda {k : ℕ} (Φ : Fin k → ℝ → ℝ) (i : Fin k) :
    lipConst (Φ i) ≤ ifsLambda Φ := by
  rw [ifsLambda_def, dite_eq_left (Nat.zero_lt_of_lt i.2)]
  exact Finset.le_sup' (fun j ↦ lipConst (Φ j)) (Finset.mem_univ i)

/-- The maximum contraction constant $\lambda_\Phi$ is nonnegative. -/
theorem ifsLambda_nonneg {k : ℕ} (Φ : Fin k → ℝ → ℝ) : 0 ≤ ifsLambda Φ := by
  by_cases hk : 0 < k
  · exact (lipConst_nonneg (Φ ⟨0, hk⟩)).trans (lipConst_le_ifsLambda Φ ⟨0, hk⟩)
  · simp [ifsLambda_def, hk]

/-- For a hyperbolic IFS $\Phi$, the maximum Lipschitz constant satisfies $\lambda_\Phi < 1$. -/
theorem ifsLambda_lt_one {k : ℕ} {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) :
    ifsLambda Φ < 1 := by
  rw [ifsLambda_def]
  split_ifs with hk
  · refine (Finset.sup'_lt_iff _).mpr fun i _ ↦ ?_
    obtain ⟨K, hK⟩ := isHyperbolicIFS_iff_forall_exists_contractingWith.mp hΦ i
    exact lipConst_lt_one_of_contractingWith hK
  · norm_num

/-- Uniform branch contraction estimate $\mathrm{dist}(\Phi_i(x), \Phi_i(y)) \le \lambda_\Phi\,
\mathrm{dist}(x, y)$ for a hyperbolic IFS $\Phi$. -/
theorem dist_branch_le_ifsLambda_mul {k : ℕ} {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (i : Fin k) (x y : ℝ) :
    dist (Φ i x) (Φ i y) ≤ ifsLambda Φ * dist x y := by
  obtain ⟨K, hK⟩ := isHyperbolicIFS_iff_forall_exists_contractingWith.mp hΦ i
  exact (dist_le_lipConst_mul ⟨K, hK.2⟩ x y).trans
    (mul_le_mul_of_nonneg_right (lipConst_le_ifsLambda Φ i) dist_nonneg)

/-- For a nonempty injective IFS $\Phi$, the maximum Lipschitz constant $\lambda_\Phi$ is strictly
positive. -/
theorem ifsLambda_pos {k : ℕ} {Φ : Fin k → ℝ → ℝ} (hk : 0 < k) (hΦ : IsInjectiveIFS Φ) :
    0 < ifsLambda Φ := by
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨K, hK⟩ := isHyperbolicIFS_iff_forall_exists_contractingWith.mp hΦ.isHyperbolicIFS i₀
  exact (lipConst_pos_of_injective ⟨K, hK.2⟩ (hΦ.injective i₀)).trans_le
    (lipConst_le_ifsLambda Φ i₀)

/-- If $\varphi$ is contracting on $\mathbb{R}$, then `branchFixedPt φ` is a fixed point of
$\varphi$. -/
theorem branchFixedPt_spec {φ : ℝ → ℝ} (h : ∃ K : ℝ≥0, ContractingWith K φ) :
    φ (branchFixedPt φ) = branchFixedPt φ := by
  rw [branchFixedPt_def, dite_eq_left h]
  exact h.choose_spec.fixedPoint_isFixedPt.eq

/-- If $\varphi$ is contracting on $\mathbb{R}$, then any fixed point $z$ of $\varphi$ equals
`branchFixedPt φ`. -/
theorem eq_branchFixedPt_of_isFixedPt {φ : ℝ → ℝ} (h : ∃ K : ℝ≥0, ContractingWith K φ) {z : ℝ}
    (hz : φ z = z) :
    z = branchFixedPt φ := by
  rw [branchFixedPt_def, dite_eq_left h]
  exact h.choose_spec.fixedPoint_unique hz

/-- For a hyperbolic IFS $\Phi$, `branchFixedPt (Φ i)` is the fixed point of branch $\Phi_i$. -/
theorem branchFixedPt_branch_spec {k : ℕ} {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ)
    (i : Fin k) :
    Φ i (branchFixedPt (Φ i)) = branchFixedPt (Φ i) :=
  branchFixedPt_spec (isHyperbolicIFS_iff_forall_exists_contractingWith.mp hΦ i)

/-- Upper bound $|z_i| \le \max_j |z_j|$ for each branch fixed point of $\Phi$. -/
theorem abs_branchFixedPt_le_ifsMaxFixedNorm {k : ℕ} (Φ : Fin k → ℝ → ℝ) (i : Fin k) :
    |branchFixedPt (Φ i)| ≤ ifsMaxFixedNorm Φ := by
  rw [ifsMaxFixedNorm_def, dite_eq_left (Nat.zero_lt_of_lt i.2)]
  exact Finset.le_sup' (fun j ↦ |branchFixedPt (Φ j)|) (Finset.mem_univ i)

/-- Nonnegativity of `ifsMaxFixedNorm`. -/
theorem ifsMaxFixedNorm_nonneg {k : ℕ} (Φ : Fin k → ℝ → ℝ) : 0 ≤ ifsMaxFixedNorm Φ := by
  by_cases hk : 0 < k
  · exact (abs_nonneg _).trans (abs_branchFixedPt_le_ifsMaxFixedNorm Φ ⟨0, hk⟩)
  · simp [ifsMaxFixedNorm_def, hk]

/-- When $k > 0$, `ifsMaxFixedNorm Φ` is strictly positive if and only if at least one branch fixed
point is nonzero. -/
theorem ifsMaxFixedNorm_pos_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} (hk : 0 < k) :
    0 < ifsMaxFixedNorm Φ ↔ ∃ i : Fin k, branchFixedPt (Φ i) ≠ 0 := by
  rw [ifsMaxFixedNorm_def, dite_eq_left hk]
  exact (Finset.lt_sup'_iff _).trans (by simp)

/-- For a hyperbolic IFS $\Phi$, the radius $r_\Phi$ is nonnegative. -/
theorem ifsRadius_nonneg {k : ℕ} {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) :
    0 ≤ ifsRadius Φ := by
  have hlt : ifsLambda Φ < 1 := ifsLambda_lt_one hΦ
  have hnonneg : 0 ≤ ifsLambda Φ := ifsLambda_nonneg Φ
  rw [ifsRadius_def]
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (ifsMaxFixedNorm_nonneg Φ)

/-- Algebraic clearing-denominator identity $(1 - \lambda_\Phi) r_\Phi = (1 + \lambda_\Phi)
\max_i |z_i|$ for a hyperbolic IFS $\Phi$. -/
theorem one_sub_ifsLambda_mul_ifsRadius {k : ℕ} {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) :
    (1 - ifsLambda Φ) * ifsRadius Φ = (1 + ifsLambda Φ) * ifsMaxFixedNorm Φ := by
  have hne : 1 - ifsLambda Φ ≠ 0 := sub_ne_zero.mpr (ifsLambda_lt_one hΦ).ne'
  rw [ifsRadius_def, ← mul_assoc, mul_div_cancel₀ _ hne]

/-- For $k > 0$ and a hyperbolic IFS $\Phi$, $r_\Phi > 0$ if and only if some branch fixed point is
nonzero. -/
theorem ifsRadius_pos_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} (hk : 0 < k)
    (hΦ : Dynamics.IsHyperbolicIFS Φ) :
    0 < ifsRadius Φ ↔ ∃ i : Fin k, branchFixedPt (Φ i) ≠ 0 := by
  have hlt : ifsLambda Φ < 1 := ifsLambda_lt_one hΦ
  have hnonneg : 0 ≤ ifsLambda Φ := ifsLambda_nonneg Φ
  have hfac : 0 < (1 + ifsLambda Φ) / (1 - ifsLambda Φ) := div_pos (by linarith) (by linarith)
  rw [ifsRadius_def, mul_pos_iff_of_pos_left hfac, ifsMaxFixedNorm_pos_iff hk]

/-- For a hyperbolic IFS $\Phi$, $r_\Phi = 0$ if and only if every branch fixed point equals $0$. -/
theorem ifsRadius_eq_zero_iff {k : ℕ} {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ) :
    ifsRadius Φ = 0 ↔ ∀ i : Fin k, branchFixedPt (Φ i) = 0 := by
  have hlt : ifsLambda Φ < 1 := ifsLambda_lt_one hΦ
  have hnonneg : 0 ≤ ifsLambda Φ := ifsLambda_nonneg Φ
  have hfac : (1 + ifsLambda Φ) / (1 - ifsLambda Φ) ≠ 0 :=
    (div_pos (by linarith) (by linarith)).ne'
  rw [ifsRadius_def, mul_eq_zero, or_iff_right hfac]
  by_cases hk : 0 < k
  · constructor
    · intro hzero i
      have hle := abs_branchFixedPt_le_ifsMaxFixedNorm Φ i
      rwa [hzero, abs_nonpos_iff] at hle
    · intro hall
      apply le_antisymm _ (ifsMaxFixedNorm_nonneg Φ)
      rw [ifsMaxFixedNorm_def, dite_eq_left hk]
      exact Finset.sup'_le _ _ fun i _ ↦ by simp [hall i]
  · have hk0 : k = 0 := by omega
    subst hk0; simp [ifsMaxFixedNorm_def]

/-- Every branch $\Phi_i$ of a hyperbolic IFS $\Phi$ satisfies
$|\Phi_i(x)| \le \lambda_\Phi |x| + (1 - \lambda_\Phi) r_\Phi$ for all $x \in \mathbb{R}$. -/
theorem branch_abs_le_ifsRadius {k : ℕ} {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (i : Fin k) (x : ℝ) :
    |Φ i x| ≤ ifsLambda Φ * |x| + (1 - ifsLambda Φ) * ifsRadius Φ := by
  have hfix : Φ i (branchFixedPt (Φ i)) = branchFixedPt (Φ i) := branchFixedPt_branch_spec hΦ i
  have hdist := dist_branch_le_ifsLambda_mul hΦ i x (branchFixedPt (Φ i))
  rw [Real.dist_eq, Real.dist_eq, hfix] at hdist
  have hlam : 0 ≤ ifsLambda Φ := ifsLambda_nonneg Φ
  have h1 := abs_add_le (Φ i x - branchFixedPt (Φ i)) (branchFixedPt (Φ i))
  have h2 := abs_add_le x (-branchFixedPt (Φ i))
  rw [sub_add_cancel] at h1
  rw [← sub_eq_add_neg, abs_neg] at h2
  have h3 := abs_branchFixedPt_le_ifsMaxFixedNorm Φ i
  have h4 := one_sub_ifsLambda_mul_ifsRadius hΦ
  nlinarith

/-- Membership in $K_\Phi = [-2 r_\Phi, 2 r_\Phi]$ is equivalent to $|x| \le 2 r_\Phi$. -/
theorem mem_attractingInterval_iff_abs_le {k : ℕ} {Φ : Fin k → ℝ → ℝ} {x : ℝ} :
    x ∈ attractingInterval Φ ↔ |x| ≤ 2 * ifsRadius Φ := by
  rw [attractingInterval_def, Set.mem_Icc, abs_le, neg_mul]

/-- For a hyperbolic IFS $\Phi$, $0 \in K_\Phi$. -/
theorem zero_mem_attractingInterval {k : ℕ} {Φ : Fin k → ℝ → ℝ}
    (hΦ : Dynamics.IsHyperbolicIFS Φ) : (0 : ℝ) ∈ attractingInterval Φ := by
  rw [mem_attractingInterval_iff_abs_le, abs_zero]; linarith [ifsRadius_nonneg hΦ]

/-- The attracting interval $K_\Phi$ is compact. -/
theorem isCompact_attractingInterval {k : ℕ} (Φ : Fin k → ℝ → ℝ) :
    IsCompact (attractingInterval Φ) := by
  rw [attractingInterval_def]
  exact isCompact_Icc

end ContractionParameters

/-! ### 3. Word Maps and Iterates -/

section WordMaps

/-- Prepending a first symbol $i$ to $\omega$ via `Fin.cons` applies $\Phi_i$ first and then
`wordMap Φ ω`. -/
theorem wordMap_succ_cons {k n : ℕ} (Φ : Fin k → ℝ → ℝ) (i : Fin k) (ω : Fin n → Fin k) (x : ℝ) :
    wordMap Φ (Fin.cons i ω) x = wordMap Φ ω (Φ i x) := by simp [wordMap_def, Fin.foldl_succ]

/-- Evaluation of `wordMap` on a single-letter word
$\omega : \mathrm{Fin}\,1 \to \mathrm{Fin}\,k$. -/
theorem wordMap_one {k : ℕ} (Φ : Fin k → ℝ → ℝ) (ω : Fin 1 → Fin k) (x : ℝ) :
    wordMap Φ ω x = Φ (ω 0) x := by
  rw [wordMap_succ_last, wordMap_zero]; rfl

private lemma wordMap_of_length_eq_zero {k d : ℕ} (Φ : Fin k → ℝ → ℝ) (hd : d = 0)
    (ω : Fin d → Fin k) (y : ℝ) : wordMap Φ ω y = y := by
  subst hd; exact wordMap_zero Φ ω y

private lemma wordMap_of_length_eq_succ {k d d' : ℕ} (Φ : Fin k → ℝ → ℝ) (hd : d = d' + 1)
    (ω : Fin d → Fin k) (y : ℝ) :
    wordMap Φ ω y =
      Φ (ω ⟨d', by omega⟩) (wordMap Φ (fun j : Fin d' ↦ ω ⟨j.1, by omega⟩) y) := by
  subst hd; exact wordMap_succ_last Φ ω y

/-- Splitting `wordMap Φ ω x` at position $m \le n$ into the prefix of length $m$ followed by the
suffix of length $n - m$. -/
theorem wordMap_append {k m n : ℕ} (Φ : Fin k → ℝ → ℝ) (hmn : m ≤ n) (ω : Fin n → Fin k)
    (x : ℝ) :
    wordMap Φ ω x =
      wordMap Φ (fun j : Fin (n - m) ↦ ω ⟨m + j.1, by omega⟩)
        (wordMap Φ (fun j : Fin m ↦ ω ⟨j.1, by omega⟩) x) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rw [wordMap_of_length_eq_zero Φ (d := n + 1 - (n + 1)) (by omega)]
    · rw [wordMap_succ_last, ih (by omega) (ω ∘ Fin.castSucc),
        wordMap_of_length_eq_succ Φ (d := n + 1 - m) (d' := n - m) (by omega)]
      have hfin : (⟨m + (n - m), by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
      rw [hfin]; rfl

/-- Contraction bound $\mathrm{dist}(\phi_\omega(x), \phi_\omega(y)) \le \lambda_\Phi^n\,
\mathrm{dist}(x, y)$ for any word $\omega$ of length $n$ under a hyperbolic IFS $\Phi$. -/
theorem dist_wordMap_le {k n : ℕ} {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ)
    (ω : Fin n → Fin k) (x y : ℝ) :
    dist (wordMap Φ ω x) (wordMap Φ ω y) ≤ ifsLambda Φ ^ n * dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordMap_succ_last, wordMap_succ_last]
    calc dist (Φ (ω (Fin.last n)) (wordMap Φ (ω ∘ Fin.castSucc) x))
          (Φ (ω (Fin.last n)) (wordMap Φ (ω ∘ Fin.castSucc) y))
        ≤ ifsLambda Φ * dist (wordMap Φ (ω ∘ Fin.castSucc) x)
            (wordMap Φ (ω ∘ Fin.castSucc) y) :=
          dist_branch_le_ifsLambda_mul hΦ (ω (Fin.last n)) _ _
      _ ≤ ifsLambda Φ * (ifsLambda Φ ^ n * dist x y) :=
          mul_le_mul_of_nonneg_left (ih (ω ∘ Fin.castSucc)) (ifsLambda_nonneg Φ)
      _ = ifsLambda Φ ^ (n + 1) * dist x y := by ring

/-- For a hyperbolic IFS $\Phi$, `wordMap Φ ω` is Lipschitz with constant
`Real.toNNReal (ifsLambda Φ) ^ n`. -/
theorem lipschitzWith_wordMap {k n : ℕ} {Φ : Fin k → ℝ → ℝ} (hΦ : Dynamics.IsHyperbolicIFS Φ)
    (ω : Fin n → Fin k) :
    LipschitzWith (Real.toNNReal (ifsLambda Φ) ^ n) (wordMap Φ ω) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_pow, Real.coe_toNNReal _ (ifsLambda_nonneg Φ)]
  exact dist_wordMap_le hΦ ω x y

/-- For $n \ge 1$ and a hyperbolic IFS $\Phi$, `wordMap Φ ω` is a contraction with factor
`Real.toNNReal (ifsLambda Φ) ^ n < 1`. -/
theorem contractingWith_wordMap {k n : ℕ} {Φ : Fin k → ℝ → ℝ} (hn : 1 ≤ n)
    (hΦ : Dynamics.IsHyperbolicIFS Φ) (ω : Fin n → Fin k) :
    ContractingWith (Real.toNNReal (ifsLambda Φ) ^ n) (wordMap Φ ω) := by
  refine ⟨?_, lipschitzWith_wordMap hΦ ω⟩
  exact pow_lt_one₀ (by positivity) (Real.toNNReal_lt_one.mpr (ifsLambda_lt_one hΦ)) (by omega)

/-- For an injective IFS $\Phi$, every word map `wordMap Φ ω` is injective. -/
theorem injective_wordMap {k n : ℕ} {Φ : Fin k → ℝ → ℝ} (hΦ : IsInjectiveIFS Φ)
    (ω : Fin n → Fin k) :
    Function.Injective (wordMap Φ ω) := by
  induction n with
  | zero =>
    intro x y h
    simpa [wordMap_zero] using h
  | succ n ih =>
    intro x y h
    rw [wordMap_succ_last, wordMap_succ_last] at h
    exact ih (ω ∘ Fin.castSucc) (hΦ.injective (ω (Fin.last n)) h)

/-- When $k > 0$, every $n$-th iterate $f_{\Phi, a}^n(x)$ of the piecewise contraction coincides
with `wordMap Φ ω x` for some word $\omega : \mathrm{Fin}\,n \to \mathrm{Fin}\,k$. -/
theorem exists_wordMap_eq_iterate {k : ℕ} (hk : 0 < k) (Φ : Fin k → ℝ → ℝ)
    (a : Fin (k - 1) → ℝ) (n : ℕ) (x : ℝ) :
    ∃ ω : Fin n → Fin k, (piecewiseContraction Φ a)^[n] x = wordMap Φ ω x := by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp [wordMap_zero]⟩
  | succ n ih =>
    obtain ⟨ω, hω⟩ := ih
    obtain ⟨i, hi⟩ :=
      exists_branch_eq_piecewiseContraction hk Φ a ((piecewiseContraction Φ a)^[n] x)
    refine ⟨Fin.snoc ω i, ?_⟩
    rw [Function.iterate_succ_apply', hi, hω, wordMap_succ_last, Fin.snoc_last,
      Fin.snoc_comp_castSucc]

end WordMaps

end Papers.arxiv_2211_14140
