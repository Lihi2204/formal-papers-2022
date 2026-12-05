module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Vassena, "Structural conditions for
   saddle-node bifurcations in chemical reaction networks", arXiv:2209.14705,
   https://arxiv.org/abs/2209.14705v2, DOI: https://doi.org/10.1137/22M1527933. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14705.SpectralContinuity
public import Papers.arxiv_2209_14705.ZeroEigenvalueAndMultiplicity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Nonlinear Unfolding of Saddle-Node Bifurcations in Chemical Reaction Networks

Formalizes Section 7 (with Section 10 proofs) of Nicola Vassena, *"Structural conditions for
saddle-node bifurcations in chemical reaction networks"*, `arXiv:2209.14705` (SIAM J. Appl. Dyn.
Syst. 22(3), 1639–1672, 2023), under standard Lean axioms.

## Main declarations
- `symbolicModifiedJacobian`, `det_symbolicModifiedJacobian_epsRescale_zero`: column-modified
  symbolic Jacobian $G^\eta$ replacing column $m^*$ by $r'_{\eta, m^*} S^\eta$, and its
  $\varepsilon = 0$ determinant $\alpha_{\mathbf{J}_1} \mathbf{r}'_0[\mathbf{J}_1]$.
- `exists_eps_zero_SN2_SN3`, `exists_pos_root_SN2`: $\varepsilon = 0$ and strictly positive
  simple-zero roots achieving $\langle w, S^\eta \rangle \neq 0$ and $v_{m^*} \neq 0$.
- `pos_equilib_exists_negative_stoich_reactant`, `exists_pos_root_hyperbolic_SN1_SN2`: clearing
  off-$m^*$ diagonal zeros and scaling columns to realize `(SN1)` with $\langle w, S^\eta \rangle
  \neq 0$ and $v_{m^*} \neq 0$.
- `ChemicalNetwork.symbolicSecondDerivQuadForm`, `IsSymmetricSecondDeriv`,
  `sn3_quadForm_not_identically_zero_iff`, `exists_pos_root_hyperbolic_SN1_SN2_SN3`: symbolic
  second-derivative quadratic form, symmetry predicate, and exact characterization of `(SN3)`
  non-degeneracy.
- `ChemicalNetwork.isSN2_crnDrift_single_iff`,
  `ChemicalNetwork.fderiv_fderiv_crnDrift_eq_symbolicSecondDerivQuadForm`,
  `ChemicalNetwork.isSN3_crnDrift_iff`: Fréchet-derivative bridges for `IsSN2` and `IsSN3`.

## Source correspondence (`VassenSN_revised.tex`, `arXiv:2209.14705`)
- Modified Jacobian $G^\eta$ & `\eqref{detmod}` (L903–928): `symbolicModifiedJacobian`,
  `det_symbolicModifiedJacobian_eq_sum`, `det_symbolicModifiedJacobian_epsRescale_zero`.
- Lemma `\label{SN2}` (L422–426, L899–929): `exists_eps_zero_SN2_SN3`, `exists_pos_root_SN2`.
- Spectral `(SN1)` + `(SN2)` realization (L416–426):
  `pos_equilib_exists_negative_stoich_reactant`, `exists_pos_root_hyperbolic_SN1_SN2`.
- Lemma `\label{sn3noneq0}` (L430–434, L931–957): `ChemicalNetwork.symbolicSecondDerivQuadForm`,
  `IsSymmetricSecondDeriv`, `sn3_quadForm_not_identically_zero_iff`.

## Formalization notes
In `arXiv:2209.14705` Lemma `\ref{sn3noneq0}` (L430–434), non-identical vanishing of
$w^T \partial^2_x g[v, v]$ in $\mathbf{r}''$ holds if and only if some reaction $\eta$ and
reactant $m^*$ of $\eta$ satisfy $\langle w, S^\eta \rangle v_{m^*} \neq 0$
(`sn3_quadForm_not_identically_zero_iff`); SN-pair roots constructed via `\ref{SN2}` always
satisfy this condition (`exists_pos_root_hyperbolic_SN1_SN2_SN3`).
-/

public section

namespace Papers.arxiv_2209_14705

open Filter Matrix Polynomial Set Topology
open scoped ContDiff Matrix

section ModifiedSymbolicJacobian

variable {M E : Type*}

/-- The column-modified symbolic Jacobian matrix $G^\eta(\mathbf{r}')$ whose $m^*$-th column is
$r'_{\eta, m^*} S^\eta$ and whose $n$-th column for $n \neq m^*$ agrees with
`Γ.symbolicJacobian r'`. -/
@[expose]
noncomputable def symbolicModifiedJacobian [Fintype E] [DecidableEq M]
    (Γ : ChemicalNetwork M E) (r' : E → M → ℝ) (mStar : M) (η : E) : Matrix M M ℝ :=
  (Γ.symbolicJacobian r').updateCol mStar (r' η mStar • Γ.stoichCol η)

/-- Dot-notation alias for `symbolicModifiedJacobian`. -/
noncomputable abbrev ChemicalNetwork.symbolicModifiedJacobian [Fintype E] [DecidableEq M]
    (Γ : ChemicalNetwork M E) (r' : E → M → ℝ) (mStar : M) (η : E) : Matrix M M ℝ :=
  Papers.arxiv_2209_14705.symbolicModifiedJacobian Γ r' mStar η

/-- Definitional unfolding of `symbolicModifiedJacobian`. -/
theorem symbolicModifiedJacobian_def [Fintype E] [DecidableEq M]
    (Γ : ChemicalNetwork M E) (r' : E → M → ℝ) (mStar : M) (η : E) :
    symbolicModifiedJacobian Γ r' mStar η =
      (Γ.symbolicJacobian r').updateCol mStar (r' η mStar • Γ.stoichCol η) := rfl

/-- Entrywise formula for `symbolicModifiedJacobian`. -/
@[simp, grind =] theorem symbolicModifiedJacobian_apply [Fintype E] [DecidableEq M]
    (Γ : ChemicalNetwork M E) (r' : E → M → ℝ) (mStar : M) (η : E) (m n : M) :
    symbolicModifiedJacobian Γ r' mStar η m n =
      if n = mStar then r' η mStar * Γ.stoichCol η m else Γ.symbolicJacobian r' m n := by
  rw [symbolicModifiedJacobian_def]
  by_cases hn : n = mStar <;> simp [hn]

/-- If `w` is a left nullvector of `Γ.symbolicJacobian r'`, then `w ᵥ* symbolicModifiedJacobian`
is supported at `mStar` with entry `r' η mStar * (w ⬝ᵥ Γ.stoichCol η)`. -/
theorem vecMul_symbolicModifiedJacobian_of_vecMul_eq_zero
    [Fintype M] [DecidableEq M] [Fintype E]
    {Γ : ChemicalNetwork M E} {r' : E → M → ℝ} {w : M → ℝ}
    (hw : w ᵥ* Γ.symbolicJacobian r' = 0) (mStar : M) (η : E) :
    w ᵥ* symbolicModifiedJacobian Γ r' mStar η =
      Pi.single mStar (r' η mStar * (w ⬝ᵥ Γ.stoichCol η)) := by
  ext n
  by_cases hn : n = mStar
  · subst hn
    simp only [Matrix.vecMul, dotProduct, symbolicModifiedJacobian_apply, ↓reduceIte,
      Pi.single_eq_same, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · simp only [Matrix.vecMul, dotProduct, symbolicModifiedJacobian_apply, hn, ↓reduceIte,
      Pi.single_eq_of_ne hn]
    exact congrFun hw n

/-- If `v mStar = 0`, then `symbolicModifiedJacobian Γ r' mStar η` and `Γ.symbolicJacobian r'`
have the same action on `v`. -/
theorem mulVec_symbolicModifiedJacobian_of_apply_eq_zero
    [Fintype M] [DecidableEq M] [Fintype E]
    {Γ : ChemicalNetwork M E} (r' : E → M → ℝ) {mStar : M} (η : E)
    {v : M → ℝ} (hv : v mStar = 0) :
    symbolicModifiedJacobian Γ r' mStar η *ᵥ v = Γ.symbolicJacobian r' *ᵥ v := by
  ext m
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n = mStar
  · subst hn; simp [hv]
  · simp [hn]

/-- Child Selection expansion of `det (symbolicModifiedJacobian Γ r' mStar η)` when `mStar` is a
reactant of `η`: sums `behaviorCoeff J * behaviorMonomial J r'` over `J` with `J mStar = η`. -/
theorem det_symbolicModifiedJacobian_eq_sum
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} (r' : E → M → ℝ) {mStar : M} {η : E}
    (hreact : Γ.IsReactant η mStar) :
    (symbolicModifiedJacobian Γ r' mStar η).det =
      ∑ J : ChildSelection Γ,
        if J mStar = η then behaviorCoeff J * behaviorMonomial J r' else 0 := by
  let r'Mod : E → M → ℝ := fun j n ↦
    if n = mStar then (if j = η then r' η mStar else 0) else r' j n
  have hmat : symbolicModifiedJacobian Γ r' mStar η = Γ.symbolicJacobian r'Mod := by
    ext m n
    by_cases hn : n = mStar
    · subst hn
      rw [symbolicModifiedJacobian_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ChemicalNetwork.symbolicJacobian_apply, Finset.sum_eq_single η]
      · rw [Γ.activeDeriv_of_isReactant r'Mod hreact]
        simp [r'Mod, mul_comm]
      · intro j _ hj
        have h0 : Γ.activeDeriv r'Mod j n = 0 := by
          by_cases hr : Γ.IsReactant j n
          · rw [Γ.activeDeriv_of_isReactant r'Mod hr]; simp [r'Mod, hj]
          · exact Γ.activeDeriv_of_not_isReactant r'Mod hr
        rw [h0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ η) hnot
    · rw [symbolicModifiedJacobian_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn,
        ChemicalNetwork.symbolicJacobian_apply, ChemicalNetwork.symbolicJacobian_apply]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (Γ.stoichMatrix m j * ·) ?_
      by_cases hr : Γ.IsReactant j n
      · rw [Γ.activeDeriv_of_isReactant _ hr, Γ.activeDeriv_of_isReactant _ hr]
        simp [r'Mod, hn]
      · rw [Γ.activeDeriv_of_not_isReactant _ hr, Γ.activeDeriv_of_not_isReactant _ hr]
  rw [hmat, Γ.det_symbolicJacobian_eq_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  by_cases hJ : J mStar = η
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hJ h]
    congr 1
    rw [behaviorMonomial_def, behaviorMonomial_def]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    by_cases hm : m = mStar
    · subst hm; simp [r'Mod, hJ]
    · simp [r'Mod, hm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hJ]
    have hmon0 : behaviorMonomial J r'Mod = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ mStar) (by simp [r'Mod, hJ])
    rw [hmon0, mul_zero]

/-- At $\varepsilon = 0$, for any minimal-distance pair `(J₁, J₂)` and any `mStar, η` with
`J₁ mStar = η` and `η ≠ J₂ mStar`, `det (symbolicModifiedJacobian ...)` collapses to
`behaviorCoeff J₁ * behaviorMonomial J₁ r'₀`. -/
theorem det_symbolicModifiedJacobian_epsRescale_zero
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hmin : IsMinimalDistance J₁ J₂) {mStar : M} {η : E}
    (hη : J₁ mStar = η) (hne : η ≠ J₂ mStar) (r'₀ rbar : E → M → ℝ) :
    (symbolicModifiedJacobian Γ (epsRescale J₁ J₂ r'₀ rbar 0) mStar η).det =
      behaviorCoeff J₁ * behaviorMonomial J₁ r'₀ := by
  rw [det_symbolicModifiedJacobian_eq_sum _ (hη ▸ J₁.isReactant mStar), Finset.sum_eq_single J₁]
  · simp only [hη, ↓reduceIte, behaviorMonomial_def]
    exact congrArg _ (Finset.prod_congr rfl fun m _ ↦ by simp [epsRescale_apply])
  · intro J _ hJ1
    split_ifs with hJη
    · by_cases hJnz : behaviorCoeff J = 0
      · rw [hJnz, zero_mul]
      · obtain ⟨m', hm1, hm2⟩ := cs_exists_diff_of_isMinimalDistance hmin hJ1
          (fun heq ↦ hne (hJη ▸ heq ▸ rfl)) hJnz
        have hmon0 : behaviorMonomial J (epsRescale J₁ J₂ r'₀ rbar 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ m') (by simp [epsRescale_apply, hm1, hm2])
        rw [hmon0, mul_zero]
    · rfl
  · intro hnot; exact absurd (Finset.mem_univ J₁) hnot

end ModifiedSymbolicJacobian

section EpsZeroAndSN2Roots

variable {M E : Type*}

private lemma vecMul_eq_zero_of_det_ne_zero [Fintype M] [DecidableEq M]
    {A : Matrix M M ℝ} (hdet : A.det ≠ 0) {w : M → ℝ} (hw : w ᵥ* A = 0) : w = 0 := by
  have h1 : (w ᵥ* A) ᵥ* A.adjugate = 0 := by rw [hw, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at h1
  exact (smul_eq_zero.mp h1).resolve_left hdet

private lemma mulVec_eq_zero_of_det_ne_zero [Fintype M] [DecidableEq M]
    {A : Matrix M M ℝ} (hdet : A.det ≠ 0) {v : M → ℝ} (hv : A *ᵥ v = 0) : v = 0 := by
  have h1 : A.adjugate *ᵥ (A *ᵥ v) = 0 := by rw [hv, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  exact (smul_eq_zero.mp h1).resolve_left hdet

/-- Limit $\varepsilon = 0$ simple-zero and `(SN2)`/`(SN3)` kernel construction for an SN-pair
`(J₁, J₂)`: for any `mStar, η` with `J₁ mStar = η` and `η ≠ J₂ mStar`, there exists `r'₀ > 0`
satisfying $\alpha_{\mathbf{J}_1} \mathbf{r}'_0[\mathbf{J}_1] +
\alpha_{\mathbf{J}_2} \mathbf{r}'_0[\mathbf{J}_2] = 0$ such that
`G₀ := Γ.symbolicJacobian (epsRescale J₁ J₂ r'₀ (fun _ _ ↦ 0) 0)` has an algebraically simple
zero eigenvalue, every nonzero left nullvector `w` of `G₀` satisfies `w ⬝ᵥ Γ.stoichCol η ≠ 0`,
and every nonzero right nullvector `v` of `G₀` satisfies `v mStar ≠ 0`. -/
theorem exists_eps_zero_SN2_SN3
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hSN : IsSNPair J₁ J₂) {mStar : M} {η : E}
    (hη : J₁ mStar = η) (hne : η ≠ J₂ mStar) :
    ∃ r'₀ : E → M → ℝ, (∀ j m, 0 < r'₀ j m) ∧
      behaviorCoeff J₁ * behaviorMonomial J₁ r'₀ +
        behaviorCoeff J₂ * behaviorMonomial J₂ r'₀ = 0 ∧
      let G₀ := Γ.symbolicJacobian (epsRescale J₁ J₂ r'₀ (fun _ _ ↦ 0) 0)
      G₀.det = 0 ∧ G₀.adjugate.trace ≠ 0 ∧ HasSimpleZeroEigenvalue G₀ ∧
      (∀ w : M → ℝ, w ≠ 0 → w ᵥ* G₀ = 0 → w ⬝ᵥ Γ.stoichCol η ≠ 0) ∧
      (∀ v : M → ℝ, v ≠ 0 → G₀ *ᵥ v = 0 → v mStar ≠ 0) := by
  obtain ⟨r'₀, hr'₀, hbal, hrbar⟩ := exists_eps_zero_simple_root hSN
  obtain ⟨hP0, hA0, hsimp⟩ := hrbar (fun _ _ ↦ 0)
  have hdet_mod :
      (symbolicModifiedJacobian Γ (epsRescale J₁ J₂ r'₀ (fun _ _ ↦ 0) 0) mStar η).det ≠ 0 := by
    rw [det_symbolicModifiedJacobian_epsRescale_zero hSN.1 hη hne]
    exact mul_ne_zero hSN.1.2.1 (behaviorMonomial_pos J₁ fun j m _ ↦ hr'₀ j m).ne'
  refine ⟨r'₀, hr'₀, hbal, hP0, hA0, hsimp,
    fun w hw_ne hw_ker hw_dot ↦ hw_ne ?_, fun v hv_ne hv_ker hv_m ↦ hv_ne ?_⟩
  · apply vecMul_eq_zero_of_det_ne_zero hdet_mod
    rw [vecMul_symbolicModifiedJacobian_of_vecMul_eq_zero hw_ker, hw_dot, mul_zero, Pi.single_zero]
  · apply mulVec_eq_zero_of_det_ne_zero hdet_mod
    rw [mulVec_symbolicModifiedJacobian_of_apply_eq_zero _ _ hv_m, hv_ker]

private lemma continuous_adjugate_symbolicJacobian
    [Fintype M] [DecidableEq M] [Fintype E] (Γ : ChemicalNetwork M E) :
    Continuous (fun r' : E → M → ℝ ↦ (Γ.symbolicJacobian r').adjugate) := by
  refine (continuous_matrix fun m n ↦ ?_).matrix_adjugate
  change Continuous fun r' : E → M → ℝ ↦ ∑ j : E, Γ.stoichMatrix m j * Γ.activeDeriv r' j n
  refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
  by_cases hr : Γ.IsReactant j n
  · rw [show (fun r' : E → M → ℝ ↦ Γ.activeDeriv r' j n) = fun r' ↦ r' j n from
      funext fun r' ↦ Γ.activeDeriv_of_isReactant r' hr]
    exact (continuous_apply n).comp (continuous_apply j)
  · rw [show (fun r' : E → M → ℝ ↦ Γ.activeDeriv r' j n) = fun _ ↦ 0 from
      funext fun r' ↦ Γ.activeDeriv_of_not_isReactant r' hr]
    exact continuous_const

private lemma continuous_adjugate_dot_stoichCol
    [Fintype M] [DecidableEq M] [Fintype E] (Γ : ChemicalNetwork M E) (i₀ : M) (η : E) :
    Continuous (fun r' : E → M → ℝ ↦ (Γ.symbolicJacobian r').adjugate i₀ ⬝ᵥ Γ.stoichCol η) := by
  change Continuous fun r' : E → M → ℝ ↦
    ∑ m : M, (Γ.symbolicJacobian r').adjugate i₀ m * Γ.stoichCol η m
  exact continuous_finsetSum _ fun m _ ↦
    ((continuous_apply m).comp ((continuous_apply i₀).comp
      (continuous_adjugate_symbolicJacobian Γ))).mul continuous_const

private lemma adjugate_row_vecMul_eq_zero [Fintype M] [DecidableEq M]
    {G : Matrix M M ℝ} (hdet : G.det = 0) (i₀ : M) : G.adjugate i₀ ᵥ* G = 0 := by
  have hrow : G.adjugate i₀ = Pi.single i₀ (1 : ℝ) ᵥ* G.adjugate := by ext m; simp [Matrix.vecMul]
  rw [hrow, Matrix.vecMul_vecMul, Matrix.adjugate_mul, hdet, zero_smul, Matrix.vecMul_zero]

private lemma adjugate_col_mulVec_eq_zero [Fintype M] [DecidableEq M]
    {G : Matrix M M ℝ} (hdet : G.det = 0) (j₀ : M) : G *ᵥ (fun m ↦ G.adjugate m j₀) = 0 := by
  have hcol : (fun m ↦ G.adjugate m j₀) = G.adjugate *ᵥ Pi.single j₀ (1 : ℝ) := by
    ext m; simp [Matrix.mulVec]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdet, zero_smul, Matrix.zero_mulVec]

private noncomputable def slopePoly [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (mStar : M) (η : E) (r' : E → M → ℝ) : ℝ :=
  ∑ J ∈ Finset.univ.filter (fun J : ChildSelection Γ ↦ J mStar = η),
    behaviorCoeff J * ∏ m ∈ Finset.univ.erase mStar, r' (J m) m

private noncomputable def constPoly [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (mStar : M) (η : E) (r' : E → M → ℝ) : ℝ :=
  ∑ J ∈ Finset.univ.filter (fun J : ChildSelection Γ ↦ J mStar ≠ η),
    behaviorCoeff J * behaviorMonomial J r'

private lemma continuous_slopePoly [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (mStar : M) (η : E) : Continuous (slopePoly Γ mStar η) :=
  continuous_finsetSum _ fun J _ ↦ continuous_const.mul <|
    continuous_finsetProd _ fun m _ ↦ (continuous_apply m).comp (continuous_apply (J m))

private lemma continuous_constPoly [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (mStar : M) (η : E) : Continuous (constPoly Γ mStar η) :=
  continuous_finsetSum _ fun J _ ↦ continuous_const.mul <|
    continuous_finsetProd _ fun m _ ↦ (continuous_apply m).comp (continuous_apply (J m))

private lemma behaviorPoly_updateEntry [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    (Γ : ChemicalNetwork M E) (r' : E → M → ℝ) (mStar : M) (η : E) (ρ : ℝ) :
    Γ.behaviorPoly (updateEntry r' η mStar ρ) =
      slopePoly Γ mStar η r' * ρ + constPoly Γ mStar η r' := by
  rw [ChemicalNetwork.behaviorPoly_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : ChildSelection Γ ↦ J mStar = η)]
  congr 1
  · simp only [slopePoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [behaviorMonomial_updateEntry_of_eq (Finset.mem_filter.mp hJ).2]; ring
  · exact Finset.sum_congr rfl fun J hJ ↦ by
      rw [behaviorMonomial_updateEntry_of_ne (Finset.mem_filter.mp hJ).2]

private lemma mul_slopePoly_eq_det_symbolicModifiedJacobian
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} (r' : E → M → ℝ) {mStar : M} {η : E}
    (hreact : Γ.IsReactant η mStar) :
    r' η mStar * slopePoly Γ mStar η r' = (symbolicModifiedJacobian Γ r' mStar η).det := by
  rw [det_symbolicModifiedJacobian_eq_sum r' hreact, slopePoly, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  split_ifs with hJ
  · rw [behaviorMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mStar), hJ]
    ring
  · ring

private theorem exists_pos_root_SN2_aux
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hSN : IsSNPair J₁ J₂) {mStar : M} {η : E}
    (hη : J₁ mStar = η) (hne : η ≠ J₂ mStar) :
    ∃ (r' : E → M → ℝ) (i₀ : M),
      (∀ j m, 0 < r' j m) ∧ Γ.behaviorPoly r' = 0 ∧ Γ.adjTracePoly r' ≠ 0 ∧
      slopePoly Γ mStar η r' ≠ 0 ∧
      (Γ.symbolicJacobian r').adjugate i₀ i₀ ≠ 0 ∧
      (Γ.symbolicJacobian r').adjugate i₀ ⬝ᵥ Γ.stoichCol η ≠ 0 ∧
      (Γ.symbolicJacobian r').adjugate mStar i₀ ≠ 0 := by
  obtain ⟨r'₀, hr'₀, hbal, hP0, hA0, _, hw0, hv0⟩ := exists_eps_zero_SN2_SN3 hSN hη hne
  let rbar : E → M → ℝ := fun _ _ ↦ 1
  have hr0_eq : epsRescale J₁ J₂ r'₀ rbar 0 = epsRescale J₁ J₂ r'₀ (fun _ _ ↦ 0) 0 := by
    ext j m; simp [epsRescale_apply]
  have hA0' : Γ.adjTracePoly (epsRescale J₁ J₂ r'₀ rbar 0) ≠ 0 := by
    rw [hr0_eq, ChemicalNetwork.adjTracePoly_def]; exact hA0
  obtain ⟨r'Fun, _, htend, hev⟩ := exists_tendsto_simple_root_of_eps_zero hSN.1 (hη ▸ hne)
    hr'₀ (fun _ _ ↦ one_pos) hbal hA0'
  let r'_lim := epsRescale J₁ J₂ r'₀ (fun _ _ ↦ 0) 0
  have htend' : Tendsto r'Fun (𝓝 0) (𝓝 r'_lim) := by rwa [hr0_eq] at htend
  let G₀ := Γ.symbolicJacobian r'_lim
  obtain ⟨i₀, _, hi₀⟩ : ∃ i₀ ∈ (Finset.univ : Finset M), G₀.adjugate i₀ i₀ ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero hA0
  have hw₀_dot : G₀.adjugate i₀ ⬝ᵥ Γ.stoichCol η ≠ 0 :=
    hw0 _ (fun h0 ↦ hi₀ (congrFun h0 i₀)) (adjugate_row_vecMul_eq_zero hP0 i₀)
  have hv₀_m : G₀.adjugate mStar i₀ ≠ 0 :=
    hv0 (fun m ↦ G₀.adjugate m i₀) (fun h0 ↦ hi₀ (congrFun h0 i₀))
      (adjugate_col_mulVec_eq_zero hP0 i₀)
  have hslope0 : slopePoly Γ mStar η r'_lim ≠ 0 := fun hs0 ↦ by
    have hmul := mul_slopePoly_eq_det_symbolicModifiedJacobian r'_lim (hη ▸ J₁.isReactant mStar)
    rw [hs0, mul_zero, det_symbolicModifiedJacobian_epsRescale_zero hSN.1 hη hne] at hmul
    exact mul_ne_zero hSN.1.2.1 (behaviorMonomial_pos J₁ fun j m _ ↦ hr'₀ j m).ne' hmul.symm
  have hadj := continuous_adjugate_symbolicJacobian Γ
  have hdiag_c : Continuous (fun r' : E → M → ℝ ↦ (Γ.symbolicJacobian r').adjugate i₀ i₀) :=
    (continuous_apply i₀).comp ((continuous_apply i₀).comp hadj)
  have hcol_c : Continuous (fun r' : E → M → ℝ ↦ (Γ.symbolicJacobian r').adjugate mStar i₀) :=
    (continuous_apply i₀).comp ((continuous_apply mStar).comp hadj)
  have hall_ev := hev.and <|
    (((continuous_slopePoly Γ mStar η).continuousAt.tendsto.comp htend').eventually_ne hslope0).and
      <| ((hdiag_c.continuousAt.tendsto.comp htend').eventually_ne hi₀).and <|
      (((continuous_adjugate_dot_stoichCol Γ i₀ η).continuousAt.tendsto.comp htend').eventually_ne
        hw₀_dot).and <|
      (hcol_c.continuousAt.tendsto.comp htend').eventually_ne hv₀_m
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hall_ev
  obtain ⟨⟨hpos, hP, hA, _⟩, hslope, hdiag, hdot, hcol⟩ := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith : dist (δ / 2) 0 < δ)
  exact ⟨r'Fun (δ / 2), i₀, hpos (half_pos hδ_pos), hP, hA, hslope, hdiag, hdot, hcol⟩

/-- Existence of a positive simple-zero root satisfying `(SN2)` and right-kernel nonvanishing at
`mStar`: if `(J₁, J₂)` is an SN-pair and `J₁ mStar = η ≠ J₂ mStar`, there exist a strictly
positive `r' > 0` and left/right nullvectors `w, v` of `Γ.symbolicJacobian r'` such that
`Γ.behaviorPoly r' = 0`, `Γ.adjTracePoly r' ≠ 0`, `HasSimpleZeroEigenvalue`,
`w ⬝ᵥ Γ.stoichCol η ≠ 0`, and `v mStar ≠ 0`. -/
theorem exists_pos_root_SN2
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hSN : IsSNPair J₁ J₂) {mStar : M} {η : E}
    (hη : J₁ mStar = η) (hne : η ≠ J₂ mStar) :
    ∃ (r' : E → M → ℝ) (w v : M → ℝ),
      (∀ j m, 0 < r' j m) ∧
      Γ.behaviorPoly r' = 0 ∧
      Γ.adjTracePoly r' ≠ 0 ∧
      HasSimpleZeroEigenvalue (Γ.symbolicJacobian r') ∧
      w ≠ 0 ∧ w ᵥ* Γ.symbolicJacobian r' = 0 ∧ w ⬝ᵥ Γ.stoichCol η ≠ 0 ∧
      v ≠ 0 ∧ Γ.symbolicJacobian r' *ᵥ v = 0 ∧ v mStar ≠ 0 := by
  obtain ⟨r', i₀, hr', hP, hA, _, hdiag, hdot, hcol⟩ := exists_pos_root_SN2_aux hSN hη hne
  let G := Γ.symbolicJacobian r'
  refine ⟨r', G.adjugate i₀, fun m ↦ G.adjugate m i₀, hr', hP, hA,
    (hasSimpleZeroEigenvalue_iff_det_eq_zero_and_adjTrace_ne_zero r').mpr ⟨hP, hA⟩,
    fun h0 ↦ hdiag (congrFun h0 i₀), adjugate_row_vecMul_eq_zero hP i₀, hdot,
    fun h0 ↦ hdiag (congrFun h0 i₀), adjugate_col_mulVec_eq_zero hP i₀, hcol⟩

end EpsZeroAndSN2Roots

section HyperbolicSN1AndSN2

variable {M E : Type*}

/-- Every species `m` in a chemical network admitting a positive equilibrium rate vector `rbar`
and at least one nonzero Child Selection participates with strictly negative net stoichiometry
`Γ.stoichMatrix m j < 0` (hence as a reactant) in some reaction `j`. -/
theorem pos_equilib_exists_negative_stoich_reactant
    [Fintype M] [DecidableEq M] [Fintype E]
    {Γ : ChemicalNetwork M E} {rbar : E → ℝ}
    (hrbar : Γ.IsPosEquilibriumRate rbar)
    (hnz : ∃ J : ChildSelection Γ, IsNonzeroCS J) (m : M) :
    ∃ j : E, Γ.stoichMatrix m j < 0 ∧ Γ.IsReactant j m := by
  obtain ⟨J, hJ⟩ := hnz
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : E, Γ.stoichMatrix m j₁ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hJ (Matrix.det_eq_zero_of_row_eq_zero m fun c ↦ hall (J c))
  have hsum : ∑ j : E, Γ.stoichMatrix m j * rbar j = 0 := congrFun hrbar.2 m
  obtain ⟨j, hj_neg⟩ : ∃ j : E, Γ.stoichMatrix m j < 0 := by
    by_contra hall_nonneg; push Not at hall_nonneg
    have hpos : 0 < ∑ j : E, Γ.stoichMatrix m j * rbar j :=
      Finset.sum_pos' (fun j _ ↦ mul_nonneg (hall_nonneg j) (hrbar.1 j).le)
        ⟨j₁, Finset.mem_univ j₁, mul_pos (lt_of_le_of_ne (hall_nonneg j₁) hj₁.symm) (hrbar.1 j₁)⟩
    exact hpos.ne' hsum
  refine ⟨j, hj_neg, Γ.isReactant_iff_pos.mpr ?_⟩
  linarith [Γ.productCoeff_nonneg j m, Γ.stoichMatrix_apply m j ▸ hj_neg]

private lemma countP_re_lt_zero_add_countP_re_pos :
    ∀ {ms : Multiset ℂ}, (∀ z ∈ ms, z.re ≠ 0) →
      ms.countP (fun z : ℂ ↦ z.re < 0) + ms.countP (fun z : ℂ ↦ 0 < z.re) = ms.card := by
  intro ms
  induction ms using Multiset.induction_on with
  | empty => intro _; simp
  | cons a ms ih =>
    intro hnz
    have ha : a.re ≠ 0 := hnz a (Multiset.mem_cons_self a ms)
    have hms : ∀ z ∈ ms, z.re ≠ 0 := fun z hz ↦ hnz z (Multiset.mem_cons_of_mem hz)
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · rw [Multiset.countP_cons_of_pos (p := fun z : ℂ ↦ z.re < 0) ms hneg,
        Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ 0 < z.re) ms (not_lt.mpr hneg.le),
        Multiset.card_cons, ← ih hms]
      omega
    · rw [Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) ms (not_lt.mpr hpos.le),
        Multiset.countP_cons_of_pos (p := fun z : ℂ ↦ 0 < z.re) ms hpos,
        Multiset.card_cons, ← ih hms]
      omega

private lemma exists_isSN1_of_simple_zero_hyperbolic [Fintype M] [DecidableEq M]
    {G : Matrix M M ℝ} {v w : M → ℝ}
    (hdet : G.det = 0) (htr : G.adjugate.trace ≠ 0)
    (hv_ne : v ≠ 0) (hv_ker : G *ᵥ v = 0)
    (hw_ne : w ≠ 0) (hw_ker : w ᵥ* G = 0)
    (hhyp : ∀ z : ℂ, Polynomial.aeval z G.charpoly = 0 → z ≠ 0 → z.re ≠ 0) :
    ∃ κ : ℕ, IsSN1 G κ v w := by
  have hrm : G.charpoly.rootMultiplicity 0 = 1 :=
    (rootMultiplicity_charpoly_zero_eq_one_iff G).mpr ⟨hdet, htr⟩
  let P : ℂ[X] := G.charpoly.map (algebraMap ℝ ℂ)
  let κ : ℕ := P.roots.countP (fun z : ℂ ↦ z.re < 0)
  refine ⟨κ, hrm, hv_ne, hv_ker, hw_ne, hw_ker, hhyp, rfl, ?_⟩
  have hcard : P.roots.card = Fintype.card M := by
    rw [(IsAlgClosed.splits P).natDegree_eq_card_roots.symm,
      (Matrix.charpoly_monic G).natDegree_map, Matrix.charpoly_natDegree_eq_dim]
  have hroot0 : G.charpoly.IsRoot 0 := by
    rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic G).ne_zero, hrm]
    exact one_pos
  have hmem0 : (0 : ℂ) ∈ P.roots := by
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic G).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.IsRoot.eq_zero hroot0, map_zero]
  let rs' := P.roots.erase 0
  have hcons : 0 ::ₘ rs' = P.roots := Multiset.cons_erase hmem0
  have hcount0 : P.roots.count 0 = 1 := by
    rw [Polynomial.count_roots, show (0 : ℂ) = algebraMap ℝ ℂ 0 from (map_zero _).symm,
      ← Polynomial.eq_rootMultiplicity_map (FaithfulSMul.algebraMap_injective ℝ ℂ), hrm]
  have h0_not_mem : (0 : ℂ) ∉ rs' := fun h ↦ by
    have he := Multiset.count_erase_self (0 : ℂ) P.roots
    have hc : 0 < rs'.count 0 := Multiset.count_pos.mpr h
    rw [hcount0] at he; change rs'.count 0 = 1 - 1 at he; omega
  have hrs'_re : ∀ z ∈ rs', z.re ≠ 0 := fun z hz ↦ by
    have hzne : z ≠ 0 := fun h0 ↦ h0_not_mem (h0 ▸ hz)
    have hmem : z ∈ P.roots := hcons ▸ Multiset.mem_cons_of_mem hz
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic G).map _).ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map] at hmem
    exact hhyp z hmem hzne
  have hsum_rs' := countP_re_lt_zero_add_countP_re_pos hrs'_re
  have hneg_eq : κ = rs'.countP (fun z : ℂ ↦ z.re < 0) := by
    change P.roots.countP (fun z : ℂ ↦ z.re < 0) = _
    rw [← hcons, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ z.re < 0) rs' (by norm_num)]
  have hpos_eq : P.roots.countP (fun z : ℂ ↦ 0 < z.re) = rs'.countP (fun z : ℂ ↦ 0 < z.re) := by
    rw [← hcons, Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ 0 < z.re) rs' (by norm_num)]
  have hcard_rs' : rs'.card + 1 = Fintype.card M := by
    have hc := congrArg Multiset.card hcons
    rw [Multiset.card_cons, hcard] at hc; exact hc
  change P.roots.countP (fun z : ℂ ↦ 0 < z.re) = Fintype.card M - κ - 1
  omega

/-- Simultaneous realization of spectral hyperbolicity `(SN1)`, parameter transversality
`w ⬝ᵥ Γ.stoichCol η ≠ 0`, and right-eigenvector nonvanishing `v mStar ≠ 0`: given an SN-pair
`(J₁, J₂)`, a positive equilibrium rate vector `rbar`, and `J₁ mStar = η ≠ J₂ mStar`, there
exist `r' > 0`, `κ`, and `v, w` satisfying `IsSN1 (Γ.symbolicJacobian r') κ v w`,
`w ⬝ᵥ Γ.stoichCol η ≠ 0`, and `v mStar ≠ 0`. -/
theorem exists_pos_root_hyperbolic_SN1_SN2
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hSN : IsSNPair J₁ J₂) {rbar : E → ℝ} (hrbar : Γ.IsPosEquilibriumRate rbar)
    {mStar : M} {η : E} (hη : J₁ mStar = η) (hne : η ≠ J₂ mStar) :
    ∃ (r' : E → M → ℝ) (κ : ℕ) (v w : M → ℝ),
      (∀ j m, 0 < r' j m) ∧
      IsSN1 (Γ.symbolicJacobian r') κ v w ∧
      w ⬝ᵥ Γ.stoichCol η ≠ 0 ∧
      v mStar ≠ 0 := by
  classical
  obtain ⟨r'₁, i₀, hr'₁_pos, hP₁, hA₁, hslope₁, hdiag₁, hdot₁, hcol₁⟩ :=
    exists_pos_root_SN2_aux hSN hη hne
  let G₁ := Γ.symbolicJacobian r'₁
  choose jNeg hjNeg_lt hjNeg_react using
    pos_equilib_exists_negative_stoich_reactant hrbar ⟨J₁, hSN.1.2.1⟩
  let nudge : ℝ → E → M → ℝ := fun δ j m ↦
    if m ≠ mStar ∧ G₁ m m = 0 ∧ j = jNeg m then r'₁ j m + δ else r'₁ j m
  have hnudge0 : nudge 0 = r'₁ := by ext j m; dsimp [nudge]; split_ifs <;> simp
  have hcont_nudge : Continuous nudge := continuous_pi fun j ↦ continuous_pi fun m ↦ by
    dsimp [nudge]; split_ifs <;> [exact continuous_const.add continuous_id; exact continuous_const]
  let ρNew : ℝ → ℝ := fun δ ↦ -constPoly Γ mStar η (nudge δ) / slopePoly Γ mStar η (nudge δ)
  have hρNew0 : ρNew 0 = r'₁ η mStar := by
    dsimp [ρNew]; rw [hnudge0]
    have h0 := behaviorPoly_updateEntry Γ r'₁ mStar η (r'₁ η mStar)
    rw [updateEntry_self_eq, hP₁] at h0
    rw [show -constPoly Γ mStar η r'₁ = slopePoly Γ mStar η r'₁ * r'₁ η mStar by linarith,
      mul_div_cancel_left₀ _ hslope₁]
  have htend_ρNew : Tendsto ρNew (𝓝 0) (𝓝 (r'₁ η mStar)) := by
    rw [← hρNew0]
    exact (((continuous_constPoly Γ mStar η).comp hcont_nudge).neg.continuousAt.div
      ((continuous_slopePoly Γ mStar η).comp hcont_nudge).continuousAt
      (by simpa [hnudge0] using hslope₁)).tendsto
  let r'₂Fun : ℝ → E → M → ℝ := fun δ ↦ updateEntry (nudge δ) η mStar (ρNew δ)
  have htend_r'₂ : Tendsto r'₂Fun (𝓝 0) (𝓝 r'₁) := by
    rw [tendsto_pi_nhds]; intro j; rw [tendsto_pi_nhds]; intro m
    by_cases hjm : j = η ∧ m = mStar
    · have hfun : (fun δ ↦ r'₂Fun δ j m) = ρNew := by ext δ; simp [r'₂Fun, hjm.1, hjm.2]
      rw [hfun, hjm.1, hjm.2]; exact htend_ρNew
    · have hfun : (fun δ ↦ r'₂Fun δ j m) = fun δ ↦ nudge δ j m := by
        ext δ; exact updateEntry_of_ne (nudge δ) η mStar (ρNew δ) (not_and_or.mp hjm)
      rw [hfun, ← hnudge0]
      exact ((continuous_apply m).comp ((continuous_apply j).comp hcont_nudge)).continuousAt.tendsto
  have hadj := continuous_adjugate_symbolicJacobian Γ
  have htr_c : Continuous (Γ.adjTracePoly : (E → M → ℝ) → ℝ) :=
    continuous_finsetSum _ fun m _ ↦ (continuous_apply m).comp ((continuous_apply m).comp hadj)
  have hdiag_c : Continuous (fun r' : E → M → ℝ ↦ (Γ.symbolicJacobian r').adjugate i₀ i₀) :=
    (continuous_apply i₀).comp ((continuous_apply i₀).comp hadj)
  have hcol_c : Continuous (fun r' : E → M → ℝ ↦ (Γ.symbolicJacobian r').adjugate mStar i₀) :=
    (continuous_apply i₀).comp ((continuous_apply mStar).comp hadj)
  have hall_ev := (htend_ρNew.eventually (Ioi_mem_nhds (hr'₁_pos η mStar))).and <|
    (((continuous_slopePoly Γ mStar η).comp hcont_nudge).continuousAt.eventually_ne
      (by simpa [hnudge0] using hslope₁)).and <|
    ((htr_c.continuousAt.tendsto.comp htend_r'₂).eventually_ne hA₁).and <|
    ((hdiag_c.continuousAt.tendsto.comp htend_r'₂).eventually_ne hdiag₁).and <|
    (((continuous_adjugate_dot_stoichCol Γ i₀ η).continuousAt.tendsto.comp htend_r'₂).eventually_ne
      hdot₁).and <|
    (hcol_c.continuousAt.tendsto.comp htend_r'₂).eventually_ne hcol₁
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hall_ev
  have hδ_pos : 0 < δ₀ / 2 := half_pos hδ₀_pos
  obtain ⟨hρ_pos, hslope_δ, hA₂, hdiag₂, hdot₂, hcol₂⟩ := hδ₀ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; linarith : dist (δ₀ / 2) 0 < δ₀)
  let r'₂ := r'₂Fun (δ₀ / 2)
  have hr'₂_pos : ∀ j m, 0 < r'₂ j m := updateEntry_pos (fun j m ↦ by
    dsimp [nudge]; split_ifs <;> linarith [hr'₁_pos j m]) η mStar hρ_pos
  have hP₂ : Γ.behaviorPoly r'₂ = 0 := by
    have hs : slopePoly Γ mStar η (nudge (δ₀ / 2)) ≠ 0 := hslope_δ
    dsimp [r'₂, r'₂Fun, ρNew]; rw [behaviorPoly_updateEntry, mul_div_cancel₀ _ hs]; ring
  let G₂ := Γ.symbolicJacobian r'₂
  have hG₂_off_diag : ∀ m : M, m ≠ mStar → G₂ m m ≠ 0 := fun m hm ↦ by
    have hcol_eq : ∀ j : E, r'₂ j m = nudge (δ₀ / 2) j m := fun j ↦
      updateEntry_of_ne (nudge (δ₀ / 2)) η mStar (ρNew (δ₀ / 2)) (Or.inr hm)
    by_cases hG10 : G₁ m m = 0
    · have hval : G₂ m m = G₁ m m + Γ.stoichMatrix m (jNeg m) * (δ₀ / 2) := by
        simp only [G₂, G₁, ChemicalNetwork.symbolicJacobian_apply]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (jNeg m)),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ (jNeg m))]
        have her : ∑ j ∈ Finset.univ.erase (jNeg m), Γ.stoichMatrix m j * Γ.activeDeriv r'₂ j m =
            ∑ j ∈ Finset.univ.erase (jNeg m), Γ.stoichMatrix m j * Γ.activeDeriv r'₁ j m := by
          refine Finset.sum_congr rfl fun j hj ↦ congrArg (Γ.stoichMatrix m j * ·) ?_
          by_cases hr : Γ.IsReactant j m
          · rw [Γ.activeDeriv_of_isReactant _ hr, Γ.activeDeriv_of_isReactant _ hr, hcol_eq]
            simp [nudge, Finset.ne_of_mem_erase hj]
          · rw [Γ.activeDeriv_of_not_isReactant _ hr, Γ.activeDeriv_of_not_isReactant _ hr]
        rw [her, Γ.activeDeriv_of_isReactant r'₂ (hjNeg_react m),
          Γ.activeDeriv_of_isReactant r'₁ (hjNeg_react m), hcol_eq]
        simp [nudge, hm, hG10]; ring
      rw [hval, hG10, zero_add]
      exact (mul_neg_of_neg_of_pos (hjNeg_lt m) hδ_pos).ne
    · have heq : G₂ m m = G₁ m m := by
        simp only [G₂, G₁, ChemicalNetwork.symbolicJacobian_apply]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (Γ.stoichMatrix m j * ·) ?_
        by_cases hr : Γ.IsReactant j m
        · rw [Γ.activeDeriv_of_isReactant _ hr, Γ.activeDeriv_of_isReactant _ hr, hcol_eq]
          simp [nudge, hG10]
        · rw [Γ.activeDeriv_of_not_isReactant _ hr, Γ.activeDeriv_of_not_isReactant _ hr]
      rw [heq]; exact hG10
  have hG₂_card : (Finset.univ.filter fun m : M ↦ G₂ m m = 0).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦
      (by_contra fun h ↦ hG₂_off_diag a h (Finset.mem_filter.mp ha).2 : a = mStar).trans
        (by_contra fun h ↦ hG₂_off_diag b h (Finset.mem_filter.mp hb).2 : b = mStar).symm
  obtain ⟨t, ht_pos, _, hdet₃, htr₃, hhyp₃⟩ :=
    exists_diagonal_mul_hyperbolic_of_simple_zero G₂ hP₂ hA₂ hG₂_card one_pos
  let r'₃ : E → M → ℝ := fun j m ↦ r'₂ j m * t m
  have hG₃_eq : Γ.symbolicJacobian r'₃ = G₂ * Matrix.diagonal t := by
    ext m n
    rw [ChemicalNetwork.symbolicJacobian_apply, Matrix.mul_diagonal,
      show G₂ m n = Γ.symbolicJacobian r'₂ m n from rfl,
      ChemicalNetwork.symbolicJacobian_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hr : Γ.IsReactant j n
    · rw [Γ.activeDeriv_of_isReactant _ hr, Γ.activeDeriv_of_isReactant _ hr]; dsimp [r'₃]; ring
    · rw [Γ.activeDeriv_of_not_isReactant _ hr, Γ.activeDeriv_of_not_isReactant _ hr]; ring
  let w₃ : M → ℝ := G₂.adjugate i₀
  let v₃ : M → ℝ := fun m ↦ (t m)⁻¹ * G₂.adjugate m i₀
  have hv₃_mStar : v₃ mStar ≠ 0 := mul_ne_zero (inv_ne_zero (ht_pos mStar).ne') hcol₂
  have hw₃_ker : w₃ ᵥ* Γ.symbolicJacobian r'₃ = 0 := by
    rw [hG₃_eq, ← Matrix.vecMul_vecMul, adjugate_row_vecMul_eq_zero hP₂ i₀, Matrix.zero_vecMul]
  have hv₃_ker : Γ.symbolicJacobian r'₃ *ᵥ v₃ = 0 := by
    have hdiag_v : Matrix.diagonal t *ᵥ v₃ = fun m ↦ G₂.adjugate m i₀ := by
      ext m; simp [v₃, Matrix.mulVec_diagonal, mul_inv_cancel_left₀ (ht_pos m).ne']
    rw [hG₃_eq, ← Matrix.mulVec_mulVec, hdiag_v, adjugate_col_mulVec_eq_zero hP₂ i₀]
  obtain ⟨κ, hSN1⟩ := exists_isSN1_of_simple_zero_hyperbolic
    (by rwa [hG₃_eq]) (by rwa [hG₃_eq])
    (fun h0 ↦ hv₃_mStar (congrFun h0 mStar)) hv₃_ker
    (fun h0 ↦ hdiag₂ (congrFun h0 i₀)) hw₃_ker
    (fun z hz hzne ↦ hhyp₃ z (by rwa [← hG₃_eq]) hzne)
  exact ⟨r'₃, κ, v₃, w₃, fun j m ↦ mul_pos (hr'₂_pos j m) (ht_pos m), hSN1, hdot₂, hv₃_mStar⟩

end HyperbolicSN1AndSN2

section SecondDerivativeAndSN3

variable {M E : Type*}

/-- Symmetry predicate `r'' j m n = r'' j n m` for symbolic second partial derivatives
$r''_{jmn} = \partial^2 f_j / (\partial x_m \partial x_n)$. -/
@[expose]
def IsSymmetricSecondDeriv (r'' : E → M → M → ℝ) : Prop :=
  ∀ j m n, r'' j m n = r'' j n m

/-- Definitional unfolding of `IsSymmetricSecondDeriv`. -/
theorem isSymmetricSecondDeriv_def (r'' : E → M → M → ℝ) :
    IsSymmetricSecondDeriv r'' = (∀ j m n, r'' j m n = r'' j n m) := rfl

/-- Characterization of `IsSymmetricSecondDeriv`. -/
@[simp, grind =] theorem isSymmetricSecondDeriv_iff {r'' : E → M → M → ℝ} :
    IsSymmetricSecondDeriv r'' ↔ ∀ j m n, r'' j m n = r'' j n m := Iff.rfl

/-- Totalization-safe active second-derivative array: retains `r'' j n₁ n₂` when both `n₁` and
`n₂` are reactants of reaction `j`, and vanishes otherwise. -/
@[expose]
noncomputable def ChemicalNetwork.activeSecondDeriv
    (Γ : ChemicalNetwork M E) (r'' : E → M → M → ℝ) (j : E) (n₁ n₂ : M) : ℝ :=
  by classical exact if Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂ then r'' j n₁ n₂ else 0

/-- Evaluates `Γ.activeSecondDeriv r'' j n₁ n₂` to `r'' j n₁ n₂` when both species are reactants. -/
theorem ChemicalNetwork.activeSecondDeriv_of_isReactant
    (Γ : ChemicalNetwork M E) (r'' : E → M → M → ℝ) {j : E} {n₁ n₂ : M}
    (h₁ : Γ.IsReactant j n₁) (h₂ : Γ.IsReactant j n₂) :
    Γ.activeSecondDeriv r'' j n₁ n₂ = r'' j n₁ n₂ := by
  classical
  dsimp [ChemicalNetwork.activeSecondDeriv]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨h₁, h₂⟩ h

/-- Evaluates `Γ.activeSecondDeriv r'' j n₁ n₂` to `0` when either species is not a reactant. -/
theorem ChemicalNetwork.activeSecondDeriv_of_not
    (Γ : ChemicalNetwork M E) (r'' : E → M → M → ℝ) {j : E} {n₁ n₂ : M}
    (h : ¬ (Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂)) :
    Γ.activeSecondDeriv r'' j n₁ n₂ = 0 := by
  classical
  dsimp [ChemicalNetwork.activeSecondDeriv]
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

/-- Symbolic second-derivative quadratic map evaluating
$\sum_{j \in E} S_{mj} \sum_{n_1, n_2 \in M} r''_{j n_1 n_2} v_{n_1} v_{n_2}$ restricted to pairs
$(n_1, n_2)$ of reactants of reaction $j$. -/
@[expose]
noncomputable def ChemicalNetwork.symbolicSecondDerivQuadForm
    [Fintype M] [Fintype E] (Γ : ChemicalNetwork M E)
    (r'' : E → M → M → ℝ) (v : M → ℝ) : M → ℝ :=
  fun m ↦ ∑ j : E, Γ.stoichMatrix m j *
    ∑ n₁ : M, ∑ n₂ : M, Γ.activeSecondDeriv r'' j n₁ n₂ * v n₁ * v n₂

/-- Top-level alias for `ChemicalNetwork.symbolicSecondDerivQuadForm`. -/
noncomputable abbrev symbolicSecondDerivQuadForm
    [Fintype M] [Fintype E] (Γ : ChemicalNetwork M E)
    (r'' : E → M → M → ℝ) (v : M → ℝ) : M → ℝ :=
  Γ.symbolicSecondDerivQuadForm r'' v

/-- Definitional unfolding of `ChemicalNetwork.symbolicSecondDerivQuadForm`. -/
theorem ChemicalNetwork.symbolicSecondDerivQuadForm_def
    [Fintype M] [Fintype E] (Γ : ChemicalNetwork M E)
    (r'' : E → M → M → ℝ) (v : M → ℝ) :
    Γ.symbolicSecondDerivQuadForm r'' v =
      fun m ↦ ∑ j : E, Γ.stoichMatrix m j *
        ∑ n₁ : M, ∑ n₂ : M, Γ.activeSecondDeriv r'' j n₁ n₂ * v n₁ * v n₂ := rfl

/-- Entrywise formula for `ChemicalNetwork.symbolicSecondDerivQuadForm`. -/
@[simp, grind =] theorem ChemicalNetwork.symbolicSecondDerivQuadForm_apply
    [Fintype M] [Fintype E] (Γ : ChemicalNetwork M E)
    (r'' : E → M → M → ℝ) (v : M → ℝ) (m : M) :
    Γ.symbolicSecondDerivQuadForm r'' v m =
      ∑ j : E, Γ.stoichMatrix m j *
        ∑ n₁ : M, ∑ n₂ : M, Γ.activeSecondDeriv r'' j n₁ n₂ * v n₁ * v n₂ := rfl

/-- Explicit `ite` expansion of `Γ.symbolicSecondDerivQuadForm r'' v m` for any decidability
instance on `Γ.IsReactant`. -/
theorem ChemicalNetwork.symbolicSecondDerivQuadForm_apply_ite
    [Fintype M] [Fintype E] (Γ : ChemicalNetwork M E)
    [∀ j n, Decidable (Γ.IsReactant j n)]
    (r'' : E → M → M → ℝ) (v : M → ℝ) (m : M) :
    Γ.symbolicSecondDerivQuadForm r'' v m =
      ∑ j : E, Γ.stoichMatrix m j *
        ∑ n₁ : M, ∑ n₂ : M,
          (if Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂ then r'' j n₁ n₂ else 0) * v n₁ * v n₂ := by
  simp only [ChemicalNetwork.symbolicSecondDerivQuadForm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (Γ.stoichMatrix m j * ·) <|
    Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
  split_ifs with hr
  · rw [Γ.activeSecondDeriv_of_isReactant r'' hr.1 hr.2]
  · rw [Γ.activeSecondDeriv_of_not r'' hr]

/-- Pairing `w` with `Γ.symbolicSecondDerivQuadForm r'' v` expands across reactions as
`∑ j, (w ⬝ᵥ Γ.stoichCol j) * ∑ n₁, ∑ n₂, r''_{j, n₁, n₂} v n₁ v n₂` on reactant pairs. -/
theorem ChemicalNetwork.dotProduct_symbolicSecondDerivQuadForm
    [Fintype M] [Fintype E] (Γ : ChemicalNetwork M E)
    (w : M → ℝ) (r'' : E → M → M → ℝ) (v : M → ℝ) :
    w ⬝ᵥ Γ.symbolicSecondDerivQuadForm r'' v =
      ∑ j : E, (w ⬝ᵥ Γ.stoichCol j) *
        ∑ n₁ : M, ∑ n₂ : M, Γ.activeSecondDeriv r'' j n₁ n₂ * v n₁ * v n₂ := by
  simp only [dotProduct, ChemicalNetwork.symbolicSecondDerivQuadForm_apply,
    ChemicalNetwork.stoichCol_def]
  trans ∑ m : M, ∑ j : E, w m * (Γ.stoichMatrix m j *
    ∑ n₁ : M, ∑ n₂ : M, Γ.activeSecondDeriv r'' j n₁ n₂ * v n₁ * v n₂)
  · exact Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Necessary and sufficient condition for the symbolic `(SN3)` quadratic form
`w ⬝ᵥ Γ.symbolicSecondDerivQuadForm r'' v` not to vanish identically over symmetric
second-derivative arrays `r''`: there exist a species `mStar` and reaction `η` in which `mStar` is
a reactant such that `(w ⬝ᵥ Γ.stoichCol η) * v mStar ≠ 0`. -/
theorem sn3_quadForm_not_identically_zero_iff
    [Fintype M] [Fintype E] {Γ : ChemicalNetwork M E} {v w : M → ℝ} :
    (∃ r'' : E → M → M → ℝ,
        IsSymmetricSecondDeriv r'' ∧ w ⬝ᵥ Γ.symbolicSecondDerivQuadForm r'' v ≠ 0) ↔
      ∃ (mStar : M) (η : E),
        Γ.IsReactant η mStar ∧ (w ⬝ᵥ Γ.stoichCol η) * v mStar ≠ 0 := by
  classical
  constructor
  · rintro ⟨r'', _, hne⟩
    by_contra hall; push Not at hall
    apply hne
    rw [Γ.dotProduct_symbolicSecondDerivQuadForm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun n₂ _ ↦ ?_
    by_cases hreact : Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂
    · rw [Γ.activeSecondDeriv_of_isReactant r'' hreact.1 hreact.2]
      calc (w ⬝ᵥ Γ.stoichCol j) * (r'' j n₁ n₂ * v n₁ * v n₂)
        _ = ((w ⬝ᵥ Γ.stoichCol j) * v n₁) * (r'' j n₁ n₂ * v n₂) := by ring
        _ = 0 := by rw [hall n₁ j hreact.1, zero_mul]
    · rw [Γ.activeSecondDeriv_of_not r'' hreact]; ring
  · rintro ⟨mStar, η, hreact, hprod_ne⟩
    have hv_ne : v mStar ≠ 0 := right_ne_zero_of_mul hprod_ne
    let r'' : E → M → M → ℝ := fun j n₁ n₂ ↦
      if j = η ∧ n₁ = mStar ∧ n₂ = mStar then 1 else 0
    refine ⟨r'', fun j m n ↦ by dsimp [r'']; split_ifs <;> tauto, ?_⟩
    rw [Γ.dotProduct_symbolicSecondDerivQuadForm, Finset.sum_eq_single η]
    · have hinner : (∑ n₁ : M, ∑ n₂ : M, Γ.activeSecondDeriv r'' η n₁ n₂ * v n₁ * v n₂) =
          v mStar * v mStar := by
        rw [Finset.sum_eq_single mStar]
        · rw [Finset.sum_eq_single mStar]
          · rw [Γ.activeSecondDeriv_of_isReactant r'' hreact hreact]; simp [r'']
          · intro n₂ _ hn₂
            by_cases hr : Γ.IsReactant η mStar ∧ Γ.IsReactant η n₂
            · rw [Γ.activeSecondDeriv_of_isReactant r'' hr.1 hr.2]; simp [r'', hn₂]
            · rw [Γ.activeSecondDeriv_of_not r'' hr]; ring
          · intro hnot; exact absurd (Finset.mem_univ mStar) hnot
        · intro n₁ _ hn₁
          refine Finset.sum_eq_zero fun n₂ _ ↦ ?_
          by_cases hr : Γ.IsReactant η n₁ ∧ Γ.IsReactant η n₂
          · rw [Γ.activeSecondDeriv_of_isReactant r'' hr.1 hr.2]; simp [r'', hn₁]
          · rw [Γ.activeSecondDeriv_of_not r'' hr]; ring
        · intro hnot; exact absurd (Finset.mem_univ mStar) hnot
      rw [hinner, ← mul_assoc]
      exact mul_ne_zero hprod_ne hv_ne
    · intro j _ hj
      have h0 : (∑ n₁ : M, ∑ n₂ : M, Γ.activeSecondDeriv r'' j n₁ n₂ * v n₁ * v n₂) = 0 :=
        Finset.sum_eq_zero fun n₁ _ ↦ Finset.sum_eq_zero fun n₂ _ ↦ by
          by_cases hr : Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂
          · rw [Γ.activeSecondDeriv_of_isReactant r'' hr.1 hr.2]; simp [r'', hj]
          · rw [Γ.activeSecondDeriv_of_not r'' hr]; ring
      rw [h0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ η) hnot

/-- Alias for `sn3_quadForm_not_identically_zero_iff` (sharp repaired Lemma `\ref{sn3noneq0}`). -/
theorem sn3_directional_iff_repaired
    [Fintype M] [Fintype E] {Γ : ChemicalNetwork M E} {v w : M → ℝ} :
    (∃ r'' : E → M → M → ℝ,
        IsSymmetricSecondDeriv r'' ∧ w ⬝ᵥ Γ.symbolicSecondDerivQuadForm r'' v ≠ 0) ↔
      ∃ (mStar : M) (η : E),
        Γ.IsReactant η mStar ∧ (w ⬝ᵥ Γ.stoichCol η) * v mStar ≠ 0 :=
  sn3_quadForm_not_identically_zero_iff

/-- Complete symbolic `(SN1)` + `(SN2)` + `(SN3)` jet existence for an SN-pair: given
`IsSNPair J₁ J₂`, a positive equilibrium rate vector `rbar`, and `J₁ mStar = η ≠ J₂ mStar`, there
exist `r' > 0`, symmetric `r''`, `κ`, and nullvectors `v, w` satisfying
`IsSN1 (Γ.symbolicJacobian r') κ v w`, `w ⬝ᵥ Γ.stoichCol η ≠ 0`, `v mStar ≠ 0`, and
`w ⬝ᵥ Γ.symbolicSecondDerivQuadForm r'' v ≠ 0`. -/
theorem exists_pos_root_hyperbolic_SN1_SN2_SN3
    [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]
    {Γ : ChemicalNetwork M E} {J₁ J₂ : ChildSelection Γ}
    (hSN : IsSNPair J₁ J₂) {rbar : E → ℝ} (hrbar : Γ.IsPosEquilibriumRate rbar)
    {mStar : M} {η : E} (hη : J₁ mStar = η) (hne : η ≠ J₂ mStar) :
    ∃ (r' : E → M → ℝ) (r'' : E → M → M → ℝ) (κ : ℕ) (v w : M → ℝ),
      (∀ j m, 0 < r' j m) ∧
      IsSymmetricSecondDeriv r'' ∧
      IsSN1 (Γ.symbolicJacobian r') κ v w ∧
      w ⬝ᵥ Γ.stoichCol η ≠ 0 ∧
      v mStar ≠ 0 ∧
      w ⬝ᵥ Γ.symbolicSecondDerivQuadForm r'' v ≠ 0 := by
  obtain ⟨r', κ, v, w, hr', hSN1, hw, hv⟩ :=
    exists_pos_root_hyperbolic_SN1_SN2 hSN hrbar hη hne
  obtain ⟨r'', hsymm, hsn3⟩ := sn3_quadForm_not_identically_zero_iff.mpr
    ⟨mStar, η, hη ▸ J₁.isReactant mStar, mul_ne_zero hw hv⟩
  exact ⟨r', r'', κ, v, w, hr', hsymm, hSN1, hw, hv, hsn3⟩

end SecondDerivativeAndSN3

section CRNDriftBifurcationBridges

variable {M E : Type*}

/-- Parameter derivative of `Γ.crnDrift` when the bifurcation parameter `lam` enters solely through
reaction `η` at `x₀`: `∂_λ g(x₀, λ₀) = c • Γ.stoichCol η`. -/
theorem ChemicalNetwork.deriv_param_crnDrift_single
    [Finite M] [Fintype E] (Γ : ChemicalNetwork M E) {f : E → (M → ℝ) → ℝ → ℝ}
    {x₀ : M → ℝ} {lam₀ c : ℝ} {η : E}
    (hη : HasDerivAt (fun lam ↦ f η x₀ lam) c lam₀)
    (hother : ∀ j : E, j ≠ η → HasDerivAt (fun lam ↦ f j x₀ lam) 0 lam₀) :
    deriv (fun lam ↦ Γ.crnDrift (fun j x ↦ f j x lam) x₀) lam₀ = c • Γ.stoichCol η := by
  classical
  have := Fintype.ofFinite M
  have hfun : (fun lam ↦ Γ.crnDrift (fun j x ↦ f j x lam) x₀) =
      fun lam ↦ ∑ j : E, f j x₀ lam • Γ.stoichCol j := by
    ext lam m
    simp [ChemicalNetwork.crnDrift_apply, ChemicalNetwork.stoichCol_def, Finset.sum_apply,
      mul_comm]
  have hd : HasDerivAt (fun lam ↦ ∑ j : E, f j x₀ lam • Γ.stoichCol j)
      (∑ j : E, (if j = η then c else 0) • Γ.stoichCol j) lam₀ := by
    have hsum : (∑ j : E, fun lam ↦ f j x₀ lam • Γ.stoichCol j) =
        fun lam ↦ ∑ j : E, f j x₀ lam • Γ.stoichCol j := by ext lam m; simp [Finset.sum_apply]
    rw [← hsum]
    refine HasDerivAt.sum fun j _ ↦ ?_
    by_cases hj : j = η
    · subst hj; simpa using hη.smul_const (Γ.stoichCol j)
    · simpa [hj] using (hother j hj).smul_const (Γ.stoichCol j)
  rw [hfun, hd.deriv, Finset.sum_eq_single η]
  · simp
  · intro j _ hj; simp [hj]
  · intro hnot; exact absurd (Finset.mem_univ η) hnot

/-- Equivalence between `IsSN2` for a single-reaction-parametrized CRN drift and the stoichiometric
pairing condition `w ⬝ᵥ Γ.stoichCol η ≠ 0` whenever `∂_λ f_η(x₀, λ₀) ≠ 0`. -/
theorem ChemicalNetwork.isSN2_crnDrift_single_iff
    [Fintype M] [Fintype E] (Γ : ChemicalNetwork M E) {f : E → (M → ℝ) → ℝ → ℝ}
    {x₀ w : M → ℝ} {lam₀ c : ℝ} {η : E}
    (hη : HasDerivAt (fun lam ↦ f η x₀ lam) c lam₀) (hc : c ≠ 0)
    (hother : ∀ j : E, j ≠ η → HasDerivAt (fun lam ↦ f j x₀ lam) 0 lam₀) :
    IsSN2 (fun x lam ↦ Γ.crnDrift (fun j y ↦ f j y lam) x) x₀ lam₀ w ↔
      w ⬝ᵥ Γ.stoichCol η ≠ 0 := by
  rw [isSN2_iff, Γ.deriv_param_crnDrift_single hη hother, dotProduct_smul, smul_eq_mul]
  exact ⟨fun h ↦ right_ne_zero_of_mul h, fun h ↦ mul_ne_zero hc h⟩

/-- Schwarz symmetry of the second partial derivatives of any family of smooth chemical functions
on an open domain `Ω`. -/
theorem ChemicalNetwork.isSymmetricSecondDeriv_fderiv_fderiv
    [Fintype M] [DecidableEq M] (Γ : ChemicalNetwork M E)
    {Ω : Set (M → ℝ)} (hΩ : IsOpen Ω) {f : E → (M → ℝ) → ℝ}
    (hf : ∀ j, Γ.IsChemicalOn j Ω (f j)) {x₀ : M → ℝ} (hx₀ : x₀ ∈ Ω) :
    IsSymmetricSecondDeriv
      (fun j n₁ n₂ ↦ fderiv ℝ (fderiv ℝ (f j)) x₀ (Pi.single n₁ 1) (Pi.single n₂ 1)) := by
  intro j n₁ n₂
  have hc2 : ContDiffAt ℝ 2 (f j) x₀ :=
    ((hf j).2.1.contDiffAt (hΩ.mem_nhds hx₀)).of_le (by norm_num)
  exact (hc2.isSymmSndFDerivAt (by simp)).eq (Pi.single n₁ 1) (Pi.single n₂ 1)

/-- Second Fréchet derivative bridge: for chemical functions `f` on an open set `Ω`, the quadratic
form `fderiv ℝ (fderiv ℝ (Γ.crnDrift f)) x₀ v v` equals `Γ.symbolicSecondDerivQuadForm` evaluated
at `r''_{j n₁ n₂} = D²(f_j)(x₀)[e_{n₁}, e_{n₂}]`. -/
theorem ChemicalNetwork.fderiv_fderiv_crnDrift_eq_symbolicSecondDerivQuadForm
    [Fintype M] [DecidableEq M] [Fintype E] (Γ : ChemicalNetwork M E)
    {Ω : Set (M → ℝ)} (hΩ : IsOpen Ω) {f : E → (M → ℝ) → ℝ}
    (hf : ∀ j, Γ.IsChemicalOn j Ω (f j)) {x₀ : M → ℝ} (hx₀ : x₀ ∈ Ω) (v : M → ℝ) :
    fderiv ℝ (fderiv ℝ (Γ.crnDrift f)) x₀ v v =
      Γ.symbolicSecondDerivQuadForm
        (fun j n₁ n₂ ↦ fderiv ℝ (fderiv ℝ (f j)) x₀ (Pi.single n₁ 1) (Pi.single n₂ 1)) v := by
  have hv_sum : v = ∑ n : M, v n • Pi.single n (1 : ℝ) := by
    ext n
    simp [Finset.sum_apply, Pi.single_apply]
  classical
  have hc2 : ∀ j : E, ContDiffAt ℝ 2 (f j) x₀ := fun j ↦
    ((hf j).2.1.contDiffAt (hΩ.mem_nhds hx₀)).of_le (by norm_num)
  have hvanish : ∀ (j : E) (n₁ n₂ : M), ¬ (Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂) →
      fderiv ℝ (fderiv ℝ (f j)) x₀ (Pi.single n₁ 1) (Pi.single n₂ 1) = 0 := by
    intro j n₁ n₂ hnot
    have zero_right : ∀ (a b : M), ¬ Γ.IsReactant j b →
        fderiv ℝ (fderiv ℝ (f j)) x₀ (Pi.single a 1) (Pi.single b 1) = 0 := by
      intro a b hb
      have hev : (fun y ↦ fderiv ℝ (f j) y (Pi.single b 1)) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hΩ.mem_nhds hx₀] with y hy
        exact Γ.fderiv_eq_zero_of_not_isReactant hΩ (hf j) hy hb
      have hd1 := (hc2 j).hasFDerivAt_fderiv_apply le_rfl (Pi.single b 1)
      have hd0 : HasFDerivAt (fun y ↦ fderiv ℝ (f j) y (Pi.single b 1)) (0 : (M → ℝ) →L[ℝ] ℝ) x₀ :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x₀).congr_of_eventuallyEq hev
      simpa using DFunLike.congr_fun (hd1.unique hd0) (Pi.single a 1)
    by_cases hr₂ : Γ.IsReactant j n₂
    · rw [((hc2 j).isSymmSndFDerivAt (by simp)).eq,
        zero_right n₂ n₁ fun hr₁ ↦ hnot ⟨hr₁, hr₂⟩]
    · exact zero_right n₁ n₂ hr₂
  let spanCol (j : E) : ℝ →L[ℝ] (M → ℝ) :=
    LinearMap.toContinuousLinearMap (LinearMap.toSpanSingleton ℝ (M → ℝ) (Γ.stoichCol j))
  have hfderiv_eq : fderiv ℝ (Γ.crnDrift f) =ᶠ[𝓝 x₀]
      ∑ j : E, fun y ↦ (spanCol j).comp (fderiv ℝ (f j) y) := by
    filter_upwards [hΩ.mem_nhds hx₀] with y hy
    have hfun : Γ.crnDrift f = ∑ j : E, fun z : M → ℝ ↦ f j z • Γ.stoichCol j := by
      ext z m
      simp [ChemicalNetwork.crnDrift_apply, ChemicalNetwork.stoichCol_def, Finset.sum_apply,
        mul_comm]
    rw [hfun, Finset.sum_apply]
    refine (HasFDerivAt.sum fun j _ ↦ ?_).fderiv
    exact (spanCol j).hasFDerivAt.comp y
      (((hf j).2.1.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hd2_crn : HasFDerivAt (fderiv ℝ (Γ.crnDrift f))
      (∑ j : E, ((ContinuousLinearMap.compL ℝ (M → ℝ) ℝ (M → ℝ)) (spanCol j)).comp
        (fderiv ℝ (fderiv ℝ (f j)) x₀)) x₀ := by
    refine (HasFDerivAt.sum fun j _ ↦ ?_).congr_of_eventuallyEq hfderiv_eq
    exact ((ContinuousLinearMap.compL ℝ (M → ℝ) ℝ (M → ℝ)) (spanCol j)).hasFDerivAt.comp x₀
      ((hc2 j).hasFDerivAt_fderiv le_rfl)
  ext m
  rw [hd2_crn.fderiv, sum_apply, sum_apply, Finset.sum_apply,
    ChemicalNetwork.symbolicSecondDerivQuadForm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, spanCol,
    LinearMap.coe_toContinuousLinearMap', LinearMap.toSpanSingleton_apply, Pi.smul_apply,
    smul_eq_mul, ChemicalNetwork.stoichCol_def]
  rw [mul_comm _ (Γ.stoichMatrix m j)]
  congr 1
  let B := fderiv ℝ (fderiv ℝ (f j)) x₀
  calc B v v
    _ = B (∑ n₁ : M, v n₁ • Pi.single n₁ (1 : ℝ)) v :=
      congrArg (fun u ↦ B u v) hv_sum
    _ = ∑ n₁ : M, v n₁ * B (Pi.single n₁ 1) v := by
      rw [map_sum, sum_apply]
      exact Finset.sum_congr rfl fun n₁ _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]
    _ = ∑ n₁ : M, v n₁ * B (Pi.single n₁ 1) (∑ n₂ : M, v n₂ • Pi.single n₂ (1 : ℝ)) :=
      Finset.sum_congr rfl fun n₁ _ ↦ congrArg (fun u ↦ v n₁ * B (Pi.single n₁ 1) u) hv_sum
    _ = _ := by
      refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      by_cases hr : Γ.IsReactant j n₁ ∧ Γ.IsReactant j n₂
      · rw [Γ.activeSecondDeriv_of_isReactant _ hr.1 hr.2]; ring
      · rw [Γ.activeSecondDeriv_of_not _ hr, hvanish j n₁ n₂ hr]; ring

/-- Characterization of `IsSN3` for a parameter-dependent CRN vector field `g(x, λ) = S f(x, λ)`
in terms of `Γ.symbolicSecondDerivQuadForm` at `(x₀, lam₀)`. -/
theorem ChemicalNetwork.isSN3_crnDrift_iff
    [Fintype M] [DecidableEq M] [Fintype E] (Γ : ChemicalNetwork M E)
    {Ω : Set (M → ℝ)} (hΩ : IsOpen Ω) {f : E → (M → ℝ) → ℝ → ℝ} {lam₀ : ℝ}
    (hf : ∀ j, Γ.IsChemicalOn j Ω (fun x ↦ f j x lam₀))
    {x₀ v w : M → ℝ} (hx₀ : x₀ ∈ Ω) :
    IsSN3 (fun x lam ↦ Γ.crnDrift (fun j y ↦ f j y lam) x) x₀ lam₀ v w ↔
      w ⬝ᵥ Γ.symbolicSecondDerivQuadForm
        (fun j n₁ n₂ ↦
          fderiv ℝ (fderiv ℝ (fun x ↦ f j x lam₀)) x₀ (Pi.single n₁ 1) (Pi.single n₂ 1))
        v ≠ 0 := by
  rw [isSN3_iff]
  change w ⬝ᵥ fderiv ℝ (fderiv ℝ (Γ.crnDrift (fun j y ↦ f j y lam₀))) x₀ v v ≠ 0 ↔ _
  rw [Γ.fderiv_fderiv_crnDrift_eq_symbolicSecondDerivQuadForm hΩ hf hx₀ v]

end CRNDriftBifurcationBridges

end Papers.arxiv_2209_14705
