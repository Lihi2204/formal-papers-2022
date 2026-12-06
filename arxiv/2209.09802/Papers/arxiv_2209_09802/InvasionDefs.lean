module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Almaraz, Piotr Kalita, José A. Langa,
   Fernando Soler-Toscano, "Structural stability of invasion graphs for Lotka--Volterra
   systems", arXiv:2209.09802, https://arxiv.org/abs/2209.09802. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Dynamics.InfiniteDimensional.CompleteTrajectory
public import PaperLib.Dynamics.Semigroup.LyapunovFunction
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2209_09802.Linearization
public import Papers.arxiv_2209_09802.Takeuchi

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Invasion Rates, Invasion Schemes, and Graph Structures

Defines the Section 4 (`arXiv:2209.09802v6`) graph carriers and community invasion
quantities shared across Sections 4, 5, and Appendices A–B:

- `invasionRate` ($r_i(I)$, Definition 12) and Remarks 13–14;
- `invasionScheme` ($\mathbb{IS}(i, I) = \mathrm{sgn}\,r_i(I)$, Section 4.1);
- `invasionDigraph` (Algorithm 15);
- `IsLVCompleteTrajectory` and `attractorConnectionDigraph` (graph of connections, Definition 17);
- `subcommunityGASS`, `subcommunityGASSCommunity`, and `informationStructureDigraph` (Algorithm
  19, Step 1 and Step 2).

## Main declarations

- `invasionRate`, `invasionRate_eq_sum`, `invasionRate_eq_zero_of_mem`,
  `lvBlock22_apply_diag_eq_invasionRate`,
  `isSpectrallyHyperbolic_equilibrium_iff_invasionRate_ne_zero`.
- `invasionScheme`, `invasionScheme_eq_zero_of_mem`,
  `not_isSpectrallyHyperbolic_of_invasionScheme_eq_zero`,
  `invasionScheme_eq_one_or_neg_one_of_isSpectrallyHyperbolic`.
- `invasionDigraph`, `isLoopless_invasionDigraph`,
  `invasionDigraph_eq_of_admissibleCommunities_eq_of_invasionScheme_eq`.
- `IsLVCompleteTrajectory`, `isLVCompleteTrajectory_iff_isCompleteTrajectory_lvSemiflow`,
  `attractorConnectionDigraph`.
- `subcommunityGASS`, `subcommunityGASSCommunity`, `tendsto_lvSol_subcommunityGASS`,
  `subcommunityGASSCommunity_mem_admissibleCommunities`,
  `subcommunityGASS_eq_equilibriumOfCommunity`,
  `admissibleCommunities_eq_image_subcommunityGASSCommunity`,
  `informationStructureDigraph`.

## Source correspondence

- `ecology_v03_03_24_submit_PK.tex` (`arXiv:2209.09802v6`):
  Section 4.1 (Definition 12–Definition 17) and Section 4.2 (Algorithm 19).
-/

public section

namespace Papers.arxiv_2209_09802

open Filter Function Matrix Metric Set Topology

/-! ### 1. Invasion Rates and Invasion Scheme (Section 4.1) -/

section InvasionRates

variable {ι : Type*}

/-- **Definition (L429–434)**: invasion rate $r_i(I) = b_i + \sum_{j \in I} a_{ij} u^*_j$ of
species `i` into community `I`, evaluated at `u* = equilibriumOfCommunity A b I`. -/
noncomputable def invasionRate [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (I : Finset ι) (i : ι) : ℝ :=
  b i + (A *ᵥ equilibriumOfCommunity A b I) i

theorem invasionRate_def [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (I : Finset ι) (i : ι) :
    invasionRate A b I i = b i + (A *ᵥ equilibriumOfCommunity A b I) i := by
  rfl

/-- Explicit sum over active species $r_i(I) = b_i + \sum_{j \in I} a_{ij} u^*_j$ (L432). -/
theorem invasionRate_eq_sum [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (I : Finset ι) (i : ι) :
    invasionRate A b I i =
      b i + ∑ j ∈ I, A i j * equilibriumOfCommunity A b I j := by
  rw [invasionRate_def]
  congr 1
  change ∑ j : ι, A i j * equilibriumOfCommunity A b I j = _
  exact (Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by
    rw [equilibriumOfCommunity_eq_zero_of_notMem A b hj, mul_zero]).symm

/-- **Remark (L437–439)** for any nonsingular principal submatrix `A(I)`: if `i ∈ I` then
`r_i(I) = 0`. -/
theorem invasionRate_eq_zero_of_mem_of_det_ne_zero [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (b : ι → ℝ) {I : Finset ι}
    (hdet : (principalSubmatrix A I).det ≠ 0) {i : ι} (hi : i ∈ I) :
    invasionRate A b I i = 0 := by
  rw [invasionRate_def, equilibriumOfCommunity_def, mulVec_extendByZero_of_mem A I _ hi]
  have hmv : (principalSubmatrix A I *ᵥ -((principalSubmatrix A I)⁻¹ *ᵥ subvector b I)) ⟨i, hi⟩ =
      (-subvector b I) ⟨i, hi⟩ := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  rw [hmv, Pi.neg_apply, subvector_apply]
  ring

/-- **Remark (L437–439)**: when `A` is Volterra–Lyapunov stable and `i ∈ I`, `r_i(I) = 0`. -/
@[simp]
theorem invasionRate_eq_zero_of_mem [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ)
    {I : Finset ι} {i : ι} (hi : i ∈ I) :
    invasionRate A b I i = 0 :=
  add_mulVec_equilibriumOfCommunity_of_mem hA b hi

/-- **Remark (L441–443)**: for `j ∉ I`, the diagonal entry `B^{22}_{jj}` of the linearization block
at `u* = equilibriumOfCommunity A b I` equals the invasion rate `r_j(I)`. -/
theorem lvBlock22_apply_diag_eq_invasionRate [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (I : Finset ι) (j : {k : ι // k ∉ I}) :
    lvBlock22 A b (equilibriumOfCommunity A b I) I j j = invasionRate A b I j.1 := by
  simp [invasionRate_def]

/-- **Remark `\label{rem:hypo}` (L583–585)** stated in terms of `invasionRate`: for
Volterra–Lyapunov stable `A` and admissible `I`, the equilibrium `u*(I)` is spectrally hyperbolic
iff `r_j(I) ≠ 0` for all `j ∉ I`. -/
theorem isSpectrallyHyperbolic_equilibrium_iff_invasionRate_ne_zero [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {I : Finset ι}
    (hI : IsAdmissibleCommunity A b I) :
    (lvJacobianMatrix A b (equilibriumOfCommunity A b I)).IsSpectrallyHyperbolic ↔
      ∀ j ∉ I, invasionRate A b I j ≠ 0 :=
  isSpectrallyHyperbolic_lvJacobian_iff hA hI

/-- **Invasion Scheme** $\mathbb{IS}(i, I) = \mathrm{sgn}\,r_i(I)$ (L459–463). -/
noncomputable def invasionScheme [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (i : ι) (I : Finset ι) : ℝ :=
  Real.sign (invasionRate A b I i)

theorem invasionScheme_def [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (i : ι) (I : Finset ι) :
    invasionScheme A b i I = Real.sign (invasionRate A b I i) := by
  rfl

/-- If `i ∈ I`, then $\mathbb{IS}(i, I) = 0$ (L463). -/
@[simp]
theorem invasionScheme_eq_zero_of_mem [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ)
    {I : Finset ι} {i : ι} (hi : i ∈ I) :
    invasionScheme A b i I = 0 := by
  rw [invasionScheme_def, invasionRate_eq_zero_of_mem hA b hi, Real.sign_zero]

theorem invasionScheme_eq_one_iff [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {b : ι → ℝ} {i : ι} {I : Finset ι} :
    invasionScheme A b i I = 1 ↔ 0 < invasionRate A b I i := by
  rw [invasionScheme_def]
  constructor
  · intro hs
    rcases lt_trichotomy 0 (invasionRate A b I i) with hpos | hzero | hneg
    · exact hpos
    · rw [← hzero, Real.sign_zero] at hs; norm_num at hs
    · rw [Real.sign_of_neg hneg] at hs; norm_num at hs
  · exact Real.sign_of_pos

theorem invasionScheme_eq_neg_one_iff [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {b : ι → ℝ} {i : ι} {I : Finset ι} :
    invasionScheme A b i I = -1 ↔ invasionRate A b I i < 0 := by
  rw [invasionScheme_def]
  constructor
  · intro hs
    rcases lt_trichotomy 0 (invasionRate A b I i) with hpos | hzero | hneg
    · rw [Real.sign_of_pos hpos] at hs; norm_num at hs
    · rw [← hzero, Real.sign_zero] at hs; norm_num at hs
    · exact hneg
  · exact Real.sign_of_neg

/-- If $\mathbb{IS}(i, I) = 0$ for some `i ∉ I` of an admissible community `I`, then the
equilibrium associated with `I` is nonhyperbolic (L463). -/
theorem not_isSpectrallyHyperbolic_of_invasionScheme_eq_zero [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {I : Finset ι}
    (hI : IsAdmissibleCommunity A b I) {i : ι} (hi : i ∉ I)
    (hs : invasionScheme A b i I = 0) :
    ¬ (lvJacobianMatrix A b (equilibriumOfCommunity A b I)).IsSpectrallyHyperbolic := by
  rw [isSpectrallyHyperbolic_equilibrium_iff_invasionRate_ne_zero hA hI]
  intro hne
  exact hne i hi (Real.sign_eq_zero_iff.mp hs)

/-- Otherwise, at a hyperbolic admissible equilibrium, $\mathbb{IS}(i, I) \in \{1, -1\}$ for every
`i ∉ I` (L463). -/
theorem invasionScheme_eq_one_or_neg_one_of_isSpectrallyHyperbolic [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {I : Finset ι}
    (hI : IsAdmissibleCommunity A b I)
    (hhyp : (lvJacobianMatrix A b (equilibriumOfCommunity A b I)).IsSpectrallyHyperbolic)
    {i : ι} (hi : i ∉ I) :
    invasionScheme A b i I = 1 ∨ invasionScheme A b i I = -1 := by
  have hne := (isSpectrallyHyperbolic_equilibrium_iff_invasionRate_ne_zero hA hI).mp hhyp i hi
  rcases Real.sign_apply_eq_of_ne_zero _ hne with hneg | hpos
  · exact Or.inr hneg
  · exact Or.inl hpos

end InvasionRates

/-! ### 2. Invasion Graph, Complete LV Trajectories, and Attractor Connection Graph -/

section Graphs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Algorithm `\label{IG}` (L448–454)**: the Hofbauer–Schreiber Invasion Graph on communities
`Finset ι`, whose active vertices are `admissibleCommunities A b` and whose directed edges `I → J`
hold iff `I, J ∈ admissibleCommunities A b`, `I ≠ J`, `r_i(I) > 0` for all `i ∈ J \ I`, and
`r_i(J) < 0` for all `i ∈ I \ J`. -/
def invasionDigraph (A : Matrix ι ι ℝ) (b : ι → ℝ) : Digraph (Finset ι) where
  Adj I J :=
    I ∈ admissibleCommunities A b ∧ J ∈ admissibleCommunities A b ∧ I ≠ J ∧
      (∀ i ∈ J \ I, 0 < invasionRate A b I i) ∧ (∀ i ∈ I \ J, invasionRate A b J i < 0)

@[simp]
theorem invasionDigraph_adj_iff {A : Matrix ι ι ℝ} {b : ι → ℝ} {I J : Finset ι} :
    (invasionDigraph A b).Adj I J ↔
      I ∈ admissibleCommunities A b ∧ J ∈ admissibleCommunities A b ∧ I ≠ J ∧
        (∀ i ∈ J \ I, 0 < invasionRate A b I i) ∧
        (∀ i ∈ I \ J, invasionRate A b J i < 0) := by
  rfl

/-- `invasionDigraph A b` has no self-loops (`I → I` never holds). -/
theorem isLoopless_invasionDigraph (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    (invasionDigraph A b).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro I h
  exact h.2.2.1 rfl

/-- Knowledge of `admissibleCommunities` and `invasionScheme` uniquely determines
`invasionDigraph` (L463). -/
theorem invasionDigraph_eq_of_admissibleCommunities_eq_of_invasionScheme_eq
    {A₁ A₂ : Matrix ι ι ℝ} {b₁ b₂ : ι → ℝ}
    (hE : admissibleCommunities A₁ b₁ = admissibleCommunities A₂ b₂)
    (hIS : ∀ I ∈ admissibleCommunities A₁ b₁, ∀ i ∉ I,
      invasionScheme A₁ b₁ i I = invasionScheme A₂ b₂ i I) :
    invasionDigraph A₁ b₁ = invasionDigraph A₂ b₂ := by
  rw [← Digraph.adj_inj]
  ext I J
  simp only [invasionDigraph_adj_iff]
  constructor
  · rintro ⟨hI, hJ, hne, hpos, hneg⟩
    have hI₂ : I ∈ admissibleCommunities A₂ b₂ := hE ▸ hI
    have hJ₂ : J ∈ admissibleCommunities A₂ b₂ := hE ▸ hJ
    refine ⟨hI₂, hJ₂, hne, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [← invasionScheme_eq_one_iff, ← hIS I hI i (Finset.mem_sdiff.mp hi).2,
        invasionScheme_eq_one_iff]
      exact hpos i hi
    · rw [← invasionScheme_eq_neg_one_iff, ← hIS J hJ i (Finset.mem_sdiff.mp hi).2,
        invasionScheme_eq_neg_one_iff]
      exact hneg i hi
  · rintro ⟨hI₂, hJ₂, hne, hpos, hneg⟩
    have hI : I ∈ admissibleCommunities A₁ b₁ := hE.symm ▸ hI₂
    have hJ : J ∈ admissibleCommunities A₁ b₁ := hE.symm ▸ hJ₂
    refine ⟨hI, hJ, hne, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [← invasionScheme_eq_one_iff, hIS I hI i (Finset.mem_sdiff.mp hi).2,
        invasionScheme_eq_one_iff]
      exact hpos i hi
    · rw [← invasionScheme_eq_neg_one_iff, hIS J hJ i (Finset.mem_sdiff.mp hi).2,
        invasionScheme_eq_neg_one_iff]
      exact hneg i hi

omit [DecidableEq ι] in
/-- A complete two-sided trajectory $\gamma : \mathbb{R} \to \overline{C}_+$ of `\eqref{lv}`. -/
def IsLVCompleteTrajectory (A : Matrix ι ι ℝ) (b : ι → ℝ) (γ : ℝ → ι → ℝ) : Prop :=
  (∀ t : ℝ, γ t ∈ nonnegCone ι) ∧ ∀ t : ℝ, HasDerivAt γ (lvField A b (γ t)) t

omit [DecidableEq ι] in
theorem isLVCompleteTrajectory_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (γ : ℝ → ι → ℝ) :
    IsLVCompleteTrajectory A b γ =
      ((∀ t : ℝ, γ t ∈ nonnegCone ι) ∧ ∀ t : ℝ, HasDerivAt γ (lvField A b (γ t)) t) := by
  rfl

/-- Equivalence between `Dynamics.Semigroup.IsCompleteTrajectory (lvSemiflow A b hA)` on
`nonnegCone ι` and `IsLVCompleteTrajectory A b` in ambient coordinates `ι → ℝ`. -/
theorem isLVCompleteTrajectory_iff_isCompleteTrajectory_lvSemiflow
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ)
    (γ : ℝ → nonnegCone ι) :
    Dynamics.Semigroup.IsCompleteTrajectory (lvSemiflow A b hA) γ ↔
      IsLVCompleteTrajectory A b (fun t ↦ (γ t : ι → ℝ)) := by
  rw [Dynamics.Semigroup.isCompleteTrajectory_iff, isLVCompleteTrajectory_def]
  constructor
  · intro hγ
    refine ⟨fun t ↦ (γ t).2, fun t ↦ ?_⟩
    let s₀ : ℝ := t - 1
    have hshift : ∀ τ ∈ Ici s₀,
        (γ τ : ι → ℝ) = lvSol A b hA (γ s₀) (γ s₀).2 (τ - s₀) := fun τ hτ ↦ by
      have hnonneg : 0 ≤ τ - s₀ := sub_nonneg.mpr hτ
      have heq := congrArg Subtype.val (hγ s₀ hnonneg)
      rw [add_sub_cancel] at heq
      exact heq.trans (coe_lvSemiflow_of_nonneg hA hnonneg (γ s₀))
    have hderiv_sol : HasDerivAt
        (fun τ ↦ lvSol A b hA (γ s₀) (γ s₀).2 (τ - s₀))
        (lvField A b (lvSol A b hA (γ s₀) (γ s₀).2 (t - s₀))) t := by
      have hd := (lvSol_hasDerivAt (b := b) hA (γ s₀).2 (by linarith : 0 ≤ t - s₀)).scomp t
        ((hasDerivAt_id' t).sub_const s₀)
      simpa only [Function.comp_def, one_smul] using hd
    have ht_mem : t ∈ Ici s₀ := by change t - 1 ≤ t; linarith
    have hev : (fun τ ↦ (γ τ : ι → ℝ)) =ᶠ[𝓝 t]
        fun τ ↦ lvSol A b hA (γ s₀) (γ s₀).2 (τ - s₀) :=
      Filter.eventually_of_mem (Ici_mem_nhds (by dsimp [s₀]; linarith)) hshift
    rw [← hshift t ht_mem] at hderiv_sol
    exact hderiv_sol.congr_of_eventuallyEq hev
  · rintro ⟨_, hderiv⟩ s t ht
    apply Subtype.ext
    rw [coe_lvSemiflow_of_nonneg hA ht (γ s)]
    have heq := lvSol_eq_of_hasDerivWithinAt hA (u₀ := (γ s : ι → ℝ)) (γ s).2
      (δ := fun τ ↦ (γ (s + τ) : ι → ℝ)) (by simp) fun τ _ ↦ by
        have hd := (hderiv (s + τ)).scomp τ ((hasDerivAt_id' τ).const_add s)
        simpa only [Function.comp_def, one_smul] using hd.hasDerivWithinAt
    exact heq ht

/-- **Heteroclinic connection graph of the global attractor** (Section 4, L425, L548): vertices
are `admissibleCommunities A b`, with a directed edge `I₁ → I₂` iff there exists a nonconstant
complete trajectory `γ` in `nonnegCone ι` converging to `u*(I₁)` as `t → -∞` and `u*(I₂)` as
`t → +∞`. -/
def attractorConnectionDigraph (A : Matrix ι ι ℝ) (b : ι → ℝ) : Digraph (Finset ι) where
  Adj I₁ I₂ :=
    I₁ ∈ admissibleCommunities A b ∧ I₂ ∈ admissibleCommunities A b ∧
      ∃ γ : ℝ → ι → ℝ, IsLVCompleteTrajectory A b γ ∧ (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧
        Tendsto γ atBot (𝓝 (equilibriumOfCommunity A b I₁)) ∧
        Tendsto γ atTop (𝓝 (equilibriumOfCommunity A b I₂))

@[simp]
theorem attractorConnectionDigraph_adj_iff {A : Matrix ι ι ℝ} {b : ι → ℝ} {I₁ I₂ : Finset ι} :
    (attractorConnectionDigraph A b).Adj I₁ I₂ ↔
      I₁ ∈ admissibleCommunities A b ∧ I₂ ∈ admissibleCommunities A b ∧
        ∃ γ : ℝ → ι → ℝ, IsLVCompleteTrajectory A b γ ∧ (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧
          Tendsto γ atBot (𝓝 (equilibriumOfCommunity A b I₁)) ∧
          Tendsto γ atTop (𝓝 (equilibriumOfCommunity A b I₂)) := by
  rfl

end Graphs

/-! ### 3. Algorithm `\label{algo}`: Subcommunity GASS and Information Structure `IS` -/

section InformationStructure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Algorithm `\label{algo}`, Step 1 (`FindGASS(J)`, L486–495)**: the GASS of subcommunity `J`,
computed by solving `LCP(-A(J), -b(J))` and extending by zero outside `J`. -/
noncomputable def subcommunityGASS (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) (J : Finset ι) : ι → ℝ :=
  extendByZero J (gassOf (principalSubmatrix A J) (subvector b J)
    (appendixC_vlStable_principalSubmatrix hA J))

theorem subcommunityGASS_def (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) (J : Finset ι) :
    subcommunityGASS A b hA J =
      extendByZero J (gassOf (principalSubmatrix A J) (subvector b J)
        (appendixC_vlStable_principalSubmatrix hA J)) := by
  rfl

/-- Set of nonzero coordinates returned alongside `FindGASS(J)` in Step 1 of Algorithm
`\label{algo}` (L488, L494). -/
noncomputable def subcommunityGASSCommunity (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) (J : Finset ι) : Finset ι :=
  supportFinset (subcommunityGASS A b hA J)

theorem subcommunityGASSCommunity_def (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) (J : Finset ι) :
    subcommunityGASSCommunity A b hA J = supportFinset (subcommunityGASS A b hA J) := by
  rfl

@[simp]
theorem subcommunityGASS_empty (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) :
    subcommunityGASS A b hA ∅ = 0 := by
  ext i
  simp [subcommunityGASS_def]

@[simp]
theorem subcommunityGASS_eq_zero_of_notMem {A : Matrix ι ι ℝ} (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) {J : Finset ι} {i : ι} (hi : i ∉ J) :
    subcommunityGASS A b hA J i = 0 := by
  rw [subcommunityGASS_def, extendByZero_apply_of_notMem _ hi]

/-- `subcommunityGASS A b hA J` lies in `nonnegCone ι`. -/
theorem subcommunityGASS_mem_nonnegCone {A : Matrix ι ι ℝ} (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) (J : Finset ι) :
    subcommunityGASS A b hA J ∈ nonnegCone ι := by
  intro i
  by_cases hi : i ∈ J
  · rw [subcommunityGASS_def, extendByZero_apply_of_mem _ hi]
    exact gassOf_mem_nonnegCone (appendixC_vlStable_principalSubmatrix hA J) (subvector b J) ⟨i, hi⟩
  · rw [subcommunityGASS_eq_zero_of_notMem b hA hi]

/-- `subcommunityGASS A b hA J` is an equilibrium of `lvField A b`. -/
theorem lvField_subcommunityGASS {A : Matrix ι ι ℝ} (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) (J : Finset ι) :
    lvField A b (subcommunityGASS A b hA J) = 0 := by
  rw [subcommunityGASS_def, lvField_extendByZero, lvField_gassOf]
  ext i
  by_cases hi : i ∈ J <;> simp [hi]

/-- The support `subcommunityGASSCommunity A b hA J` is a subset of `J`. -/
theorem subcommunityGASSCommunity_subset {A : Matrix ι ι ℝ} (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) (J : Finset ι) :
    subcommunityGASSCommunity A b hA J ⊆ J := by
  intro i hi
  by_contra hnot
  have hpos : 0 < subcommunityGASS A b hA J i := mem_supportFinset_iff.mp hi
  rw [subcommunityGASS_eq_zero_of_notMem b hA hnot] at hpos
  exact lt_irrefl 0 hpos

/-- `subcommunityGASSCommunity A b hA J` belongs to `admissibleCommunities A b`. -/
theorem subcommunityGASSCommunity_mem_admissibleCommunities {A : Matrix ι ι ℝ} (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) (J : Finset ι) :
    subcommunityGASSCommunity A b hA J ∈ admissibleCommunities A b := by
  rw [mem_admissibleCommunities_iff, isAdmissibleCommunity_iff]
  exact ⟨subcommunityGASS A b hA J, subcommunityGASS_mem_nonnegCone b hA J,
    lvField_subcommunityGASS b hA J, rfl⟩

/-- `subcommunityGASS A b hA J` coincides with `equilibriumOfCommunity` on its support. -/
theorem subcommunityGASS_eq_equilibriumOfCommunity {A : Matrix ι ι ℝ} (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) (J : Finset ι) :
    subcommunityGASS A b hA J =
      equilibriumOfCommunity A b (subcommunityGASSCommunity A b hA J) := by
  have hadm : IsAdmissibleCommunity A b (subcommunityGASSCommunity A b hA J) :=
    mem_admissibleCommunities_iff.mp (subcommunityGASSCommunity_mem_admissibleCommunities b hA J)
  exact (hadm.existsUnique_equilibrium hA).unique
    ⟨subcommunityGASS_mem_nonnegCone b hA J, lvField_subcommunityGASS b hA J, rfl⟩
    ⟨equilibriumOfCommunity_mem_nonnegCone hA hadm,
      lvField_equilibriumOfCommunity_eq_zero hA b _, supportFinset_equilibriumOfCommunity hA hadm⟩

/-- Every species `i ∈ J` has nonpositive invasion rate at `subcommunityGASSCommunity A b hA J`. -/
theorem invasionRate_subcommunityGASSCommunity_nonpos {A : Matrix ι ι ℝ} (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) {J : Finset ι} {i : ι} (hi : i ∈ J) :
    invasionRate A b (subcommunityGASSCommunity A b hA J) i ≤ 0 := by
  rw [invasionRate_def, ← subcommunityGASS_eq_equilibriumOfCommunity b hA J,
    subcommunityGASS_def, mulVec_extendByZero_of_mem A J _ hi]
  exact gassOf_rate_nonpos (appendixC_vlStable_principalSubmatrix hA J) (subvector b J) ⟨i, hi⟩

/-- Step 1 of Algorithm `\label{algo}` recovers every admissible community `I ∈ E(A, b)`
(L505). -/
theorem admissibleCommunities_eq_image_subcommunityGASSCommunity {A : Matrix ι ι ℝ} (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) :
    admissibleCommunities A b = Finset.univ.image (subcommunityGASSCommunity A b hA) := by
  ext I
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hI
    refine ⟨I, ?_⟩
    have hadm := mem_admissibleCommunities_iff.mp hI
    have hpos : ∀ i : I, 0 < subvector (equilibriumOfCommunity A b I) I i :=
      fun i ↦ equilibriumOfCommunity_pos_of_mem hA hadm i.2
    have hsys : principalSubmatrix A I *ᵥ subvector (equilibriumOfCommunity A b I) I =
        -subvector b I := by
      ext i
      have h0 := add_mulVec_equilibriumOfCommunity_of_mem hA b i.2
      rw [equilibriumOfCommunity_def, mulVec_extendByZero_of_mem A I _ i.2] at h0
      rw [equilibriumOfCommunity_def, subvector_extendByZero, Pi.neg_apply, subvector_apply]
      linarith
    have hgass : gassOf (principalSubmatrix A I) (subvector b I)
        (appendixC_vlStable_principalSubmatrix hA I) =
        subvector (equilibriumOfCommunity A b I) I :=
      gassOf_eq_of_pos_solve (appendixC_vlStable_principalSubmatrix hA I) (subvector b I)
        (fun i ↦ (hpos i).le) hsys
    have hsub_eq : subcommunityGASS A b hA I = equilibriumOfCommunity A b I := by
      rw [subcommunityGASS_def, hgass]
      ext k
      by_cases hk : k ∈ I <;> simp [hk]
    rw [subcommunityGASSCommunity_def, hsub_eq, supportFinset_equilibriumOfCommunity hA hadm]
  · rintro ⟨J, rfl⟩
    exact subcommunityGASSCommunity_mem_admissibleCommunities b hA J

/-- Any trajectory starting in `nonnegCone ι` with support `J` converges to
`subcommunityGASS A b hA J` as `t → ∞` (L482–483). -/
theorem tendsto_lvSol_subcommunityGASS {A : Matrix ι ι ℝ} (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) {u₀ : ι → ℝ} (hu₀ : u₀ ∈ nonnegCone ι)
    {J : Finset ι} (hsupp : supportFinset u₀ = J) :
    Tendsto (lvSol A b hA u₀ hu₀) atTop (𝓝 (subcommunityGASS A b hA J)) := by
  let hAJ := appendixC_vlStable_principalSubmatrix hA J
  let v₀ : J → ℝ := subvector u₀ J
  have hv₀_pos : ∀ j : J, 0 < v₀ j := fun j ↦ by
    have hj : j.1 ∈ supportFinset u₀ := hsupp ▸ j.2
    change 0 < u₀ j.1
    exact mem_supportFinset_iff.mp hj
  have hv₀_nn : v₀ ∈ nonnegCone J := fun j ↦ (hv₀_pos j).le
  have hv₀_cone : v₀ ∈ posConeOn (supportFinset (gassOf (principalSubmatrix A J) (subvector b J)
      hAJ) : Set J) := ⟨hv₀_nn, fun j _ ↦ hv₀_pos j⟩
  have hu₀_ext : extendByZero J v₀ = u₀ := by
    ext i
    by_cases hi : i ∈ J
    · simp [v₀, hi]
    · rw [extendByZero_apply_of_notMem _ hi]
      have hni : i ∉ supportFinset u₀ := hsupp ▸ hi
      exact (le_antisymm (not_lt.mp (by simpa [mem_supportFinset_iff] using hni)) (hu₀ i)).symm
  have hsol_ext : ∀ t ≥ (0 : ℝ),
      lvSol A b hA u₀ hu₀ t =
        extendByZero J (lvSol (principalSubmatrix A J) (subvector b J) hAJ v₀ hv₀_nn t) := by
    intro t ht
    refine ((lvSol_eq_of_hasDerivWithinAt hA hu₀
      (δ := fun s ↦ extendByZero J
        (lvSol (principalSubmatrix A J) (subvector b J) hAJ v₀ hv₀_nn s))
      (by rw [lvSol_zero]; exact hu₀_ext) fun s hs ↦ ?_) ht).symm
    have hd := lvSol_hasDerivAt (b := subvector b J) hAJ hv₀_nn hs
    have hextd : HasDerivAt
        (fun τ ↦ extendByZero J (lvSol (principalSubmatrix A J) (subvector b J) hAJ v₀ hv₀_nn τ))
        (extendByZero J (lvField (principalSubmatrix A J) (subvector b J)
          (lvSol (principalSubmatrix A J) (subvector b J) hAJ v₀ hv₀_nn s))) s := by
      rw [hasDerivAt_pi]
      intro i
      by_cases hi : i ∈ J
      · simpa [hi] using (hasDerivAt_pi.mp hd) ⟨i, hi⟩
      · simpa [hi] using hasDerivAt_const s (0 : ℝ)
    rw [← lvField_extendByZero] at hextd
    exact hextd.hasDerivWithinAt
  have hcont_ext : Continuous (extendByZero J : (J → ℝ) → (ι → ℝ)) :=
    continuous_pi fun i ↦ by
      by_cases hi : i ∈ J
      · simpa [hi] using continuous_apply (⟨i, hi⟩ : J)
      · simpa [hi] using continuous_const
  have hlim := (hcont_ext.tendsto _).comp (tendsto_lvSol_gassOf hAJ (subvector b J) hv₀_cone)
  rw [← subcommunityGASS_def A b hA J] at hlim
  exact hlim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hsol_ext t ht).symm⟩)

/-- **Algorithm `\label{algo}`, Step 2 (L527–539)**: the Information Structure (`IS`) digraph on
communities `Finset ι`, drawing an edge from `I₁ ∈ admissibleCommunities A b` to
`subcommunityGASSCommunity A b hA K` for every `K` with `I₁ ⊂ K` and `0 < r_j(I₁)` on `K \ I₁`. -/
def informationStructureDigraph (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) : Digraph (Finset ι) where
  Adj I₁ I₂ :=
    I₁ ∈ admissibleCommunities A b ∧
      ∃ K : Finset ι, I₁ ⊂ K ∧ (∀ j ∈ K \ I₁, 0 < invasionRate A b I₁ j) ∧
        subcommunityGASSCommunity A b hA K = I₂

@[simp]
theorem informationStructureDigraph_adj_iff {A : Matrix ι ι ℝ} {b : ι → ℝ}
    {hA : A.IsVolterraLyapunovStable} {I₁ I₂ : Finset ι} :
    (informationStructureDigraph A b hA).Adj I₁ I₂ ↔
      I₁ ∈ admissibleCommunities A b ∧
        ∃ K : Finset ι, I₁ ⊂ K ∧ (∀ j ∈ K \ I₁, 0 < invasionRate A b I₁ j) ∧
          subcommunityGASSCommunity A b hA K = I₂ := by
  rfl

end InformationStructure

end Papers.arxiv_2209_09802

end
