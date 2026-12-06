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

public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2209_09802.InvasionGraph

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Structural Stability of Invasion Graphs and Stability Cones

Formalizes Section 5 (`arXiv:2209.09802v6`, `ecology_v03_03_24_submit_PK.tex`): local structural
stability under `(A, b)` perturbations (Theorem 28); maximal open stability neighborhoods
(Theorem 29); convexity of admissible communities and invasion rates (Lemma 30); open convex
stability cones and finite cone partition of `ℝ^n \ \mathcal{C}` (Theorem 32); and hyperplane
containment of `\mathcal{C}` (Section 5.2).
-/

public section

namespace Papers.arxiv_2209_09802

open Filter Function Matrix Metric Set Topology

private lemma continuousAt_sum {α β : Type*} [TopologicalSpace α] (s : Finset β) {f : β → α → ℝ}
    {a₀ : α} (hf : ∀ b ∈ s, ContinuousAt (f b) a₀) : ContinuousAt (fun a ↦ ∑ b ∈ s, f b a) a₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))
private lemma continuous_sum {α β : Type*} [TopologicalSpace α] (s : Finset β) {f : β → α → ℝ}
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a ↦ ∑ b ∈ s, f b a) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_sum s fun b hb ↦ (hf b hb).continuousAt
private lemma eventually_finset_all {α β : Type*} {l : Filter α} (s : Finset β)
    {p : β → α → Prop} (hp : ∀ b ∈ s, ∀ᶠ a in l, p b a) : ∀ᶠ a in l, ∀ b ∈ s, p b a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)
  | @insert b s _ ih =>
    filter_upwards [hp b (Finset.mem_insert_self b s),
      ih fun c hc ↦ hp c (Finset.mem_insert_of_mem hc)] with a hb hs c hc
    exact (Finset.mem_insert.mp hc).elim (fun h ↦ h ▸ hb) (hs c)

/-! ### 1. Hyperbolicity of All Admissible Equilibria (Remark L655–657) -/

section Hyperbolicity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every `I ∈ admissibleCommunities A b` has a spectrally hyperbolic equilibrium Jacobian. -/
def AllAdmissibleEquilibriaHyperbolic (A : Matrix ι ι ℝ) (b : ι → ℝ) : Prop :=
  ∀ I ∈ admissibleCommunities A b,
    (lvJacobianMatrix A b (equilibriumOfCommunity A b I)).IsSpectrallyHyperbolic
theorem allAdmissibleEquilibriaHyperbolic_def (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    AllAdmissibleEquilibriaHyperbolic A b = (∀ I ∈ admissibleCommunities A b,
      (lvJacobianMatrix A b (equilibriumOfCommunity A b I)).IsSpectrallyHyperbolic) := by rfl

/-- Under Volterra–Lyapunov stability of `A`, all admissible equilibria of `(A, b)` are spectrally
hyperbolic iff every external invasion rate `invasionRate A b I i` (`i ∉ I`) is nonzero. -/
theorem allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    AllAdmissibleEquilibriaHyperbolic A b ↔
      ∀ I ∈ admissibleCommunities A b, ∀ i ∉ I, invasionRate A b I i ≠ 0 := by
  rw [allAdmissibleEquilibriaHyperbolic_def]
  exact forall₂_congr fun I hI ↦ isSpectrallyHyperbolic_equilibrium_iff_invasionRate_ne_zero hA
    (mem_admissibleCommunities_iff.mp hI)
end Hyperbolicity

/-! ### 2. Euclidean Distances and Local Structural Stability (`\label{thm:stability}`, L593–621) -/

section EuclideanDistances
variable {ι : Type*} [Fintype ι]

/-- Entrywise Frobenius Euclidean distance on `Matrix ι ι ℝ`. -/
noncomputable def frobDist (A₁ A₂ : Matrix ι ι ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, (A₁ i j - A₂ i j) ^ 2)
theorem frobDist_def (A₁ A₂ : Matrix ι ι ℝ) :
    frobDist A₁ A₂ = Real.sqrt (∑ i, ∑ j, (A₁ i j - A₂ i j) ^ 2) := by rfl
/-- Euclidean `ℓ₂` distance on `ι → ℝ`. -/
noncomputable def euclidDist (b₁ b₂ : ι → ℝ) : ℝ := Real.sqrt (∑ i, (b₁ i - b₂ i) ^ 2)
theorem euclidDist_def (b₁ b₂ : ι → ℝ) :
    euclidDist b₁ b₂ = Real.sqrt (∑ i, (b₁ i - b₂ i) ^ 2) := by rfl
@[simp] theorem frobDist_self (A : Matrix ι ι ℝ) : frobDist A A = 0 := by rw [frobDist_def]; simp
@[simp] theorem euclidDist_self (b : ι → ℝ) : euclidDist b b = 0 := by rw [euclidDist_def]; simp

/-- Continuity of `A ↦ frobDist A Abar` on `Matrix ι ι ℝ`. -/
theorem continuous_frobDist_right (Abar : Matrix ι ι ℝ) :
    Continuous (fun A : Matrix ι ι ℝ ↦ frobDist A Abar) := by
  simp_rw [frobDist_def]
  exact Real.continuous_sqrt.comp <| continuous_sum Finset.univ fun i _ ↦
    continuous_sum Finset.univ fun j _ ↦ ((continuous_apply_apply i j).sub continuous_const).pow 2
/-- Continuity of `b ↦ euclidDist b bbar` on `ι → ℝ`. -/
theorem continuous_euclidDist_right (bbar : ι → ℝ) :
    Continuous (fun b : ι → ℝ ↦ euclidDist b bbar) := by
  simp_rw [euclidDist_def]
  exact Real.continuous_sqrt.comp <| continuous_sum Finset.univ fun i _ ↦
    ((continuous_apply i).sub continuous_const).pow 2
/-- Entrywise deviation is bounded by the Frobenius distance. -/
theorem abs_sub_le_frobDist (A₁ A₂ : Matrix ι ι ℝ) (i j : ι) :
    |A₁ i j - A₂ i j| ≤ frobDist A₁ A₂ := by
  rw [frobDist_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt <| (Finset.single_le_sum (f := fun k ↦ (A₁ i k - A₂ i k) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun r ↦ ∑ k, (A₁ r k - A₂ r k) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
/-- Coordinatewise deviation is bounded by the Euclidean distance. -/
theorem abs_sub_le_euclidDist (b₁ b₂ : ι → ℝ) (i : ι) :
    |b₁ i - b₂ i| ≤ euclidDist b₁ b₂ := by
  rw [euclidDist_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k ↦ (b₁ k - b₂ k) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Product Euclidean balls `{(A, b) | frobDist A Abar < ε ∧ euclidDist b bbar < ε}` (`ε > 0`)
form a neighborhood basis of `(Abar, bbar)` in `Matrix ι ι ℝ × (ι → ℝ)`. -/
theorem nhds_prod_hasBasis_frobDist_euclidDist (Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) :
    (𝓝 (Abar, bbar)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {p : Matrix ι ι ℝ × (ι → ℝ) | frobDist p.1 Abar < ε ∧ euclidDist p.2 bbar < ε}) := by
  refine Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, fun ⟨ε, hε, hsub⟩ ↦ ?_⟩
  · let φ : (ι × ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ × (ι → ℝ) :=
      fun q ↦ (Matrix.of (fun i j ↦ q.1 (i, j)), q.2)
    have hφ : Continuous φ := (continuous_matrix fun i j ↦
      (continuous_apply (i, j)).comp continuous_fst).prodMk continuous_snd
    have hφ₀ : φ (fun ij ↦ Abar ij.1 ij.2, bbar) = (Abar, bbar) := by ext <;> rfl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hφ.continuousAt (hφ₀.symm ▸ hS))
    refine ⟨ε, hε, fun ⟨A, b⟩ ⟨hf, he⟩ ↦ ?_⟩
    have hA : φ (fun ij ↦ A ij.1 ij.2, b) = (A, b) := by ext <;> rfl
    rw [← hA]; apply hball; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff hε).mpr fun ⟨i, j⟩ ↦ by
        rw [Real.dist_eq]; exact (abs_sub_le_frobDist A Abar i j).trans_lt hf,
      (dist_pi_lt_iff hε).mpr fun i ↦ by
        rw [Real.dist_eq]; exact (abs_sub_le_euclidDist b bbar i).trans_lt he⟩
  · exact Filter.mem_of_superset (((isOpen_lt ((continuous_frobDist_right Abar).comp continuous_fst)
        continuous_const).inter (isOpen_lt ((continuous_euclidDist_right bbar).comp continuous_snd)
        continuous_const)).mem_nhds ⟨by simpa using hε, by simpa using hε⟩) hsub

private lemma exists_frobDist_euclidDist_lt_of_eventually {Abar : Matrix ι ι ℝ} {bbar : ι → ℝ}
    {P : Matrix ι ι ℝ × (ι → ℝ) → Prop} (hP : ∀ᶠ p in 𝓝 (Abar, bbar), P p) :
    ∃ ε > 0, ∀ A b, frobDist A Abar < ε → euclidDist b bbar < ε → P (A, b) := by
  obtain ⟨ε, hε, hsub⟩ := (nhds_prod_hasBasis_frobDist_euclidDist Abar bbar).mem_iff.mp hP
  exact ⟨ε, hε, fun A b hf he ↦ hsub (⟨hf, he⟩ : frobDist A Abar < ε ∧ euclidDist b bbar < ε)⟩
end EuclideanDistances

section LocalStructuralStability
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma invasionScheme_eq_of_ne_zero {A₁ A₂ : Matrix ι ι ℝ} {b₁ b₂ : ι → ℝ} {I : Finset ι}
    {i : ι} (h₁ : invasionRate A₁ b₁ I i ≠ 0) (h₂ : invasionRate A₂ b₂ I i ≠ 0)
    (hpos : 0 < invasionRate A₁ b₁ I i ↔ 0 < invasionRate A₂ b₂ I i) :
    invasionScheme A₁ b₁ i I = invasionScheme A₂ b₂ i I := by
  rcases lt_or_gt_of_ne h₁ with hlt₁ | hgt₁
  · rw [invasionScheme_eq_neg_one_iff.mpr hlt₁, invasionScheme_eq_neg_one_iff.mpr
      (lt_of_le_of_ne (not_lt.mp fun hp ↦ lt_asymm hlt₁ (hpos.mpr hp)) h₂)]
  · rw [invasionScheme_eq_one_iff.mpr hgt₁, invasionScheme_eq_one_iff.mpr (hpos.mp hgt₁)]
private lemma continuousAt_inv_mulVec_subvector {Abar : Matrix ι ι ℝ} (bbar : ι → ℝ)
    (hAbar : Abar.IsVolterraLyapunovStable) (I : Finset ι) : ContinuousAt
      (fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ -((principalSubmatrix p.1 I)⁻¹ *ᵥ subvector p.2 I))
      (Abar, bbar) := by
  have hdet := (appendixC_vlStable_principalSubmatrix hAbar I).det_ne_zero
  have hinv₀ : ContinuousAt (fun M : Matrix I I ℝ ↦ M⁻¹) (principalSubmatrix Abar I) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (continuous_id.matrix_det.continuousAt.inv₀ hdet).smul
      continuous_id.matrix_adjugate.continuousAt
  have hsubA : Continuous (fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ principalSubmatrix p.1 I) :=
    continuous_matrix fun r c ↦ (continuous_apply_apply r.1 c.1).comp continuous_fst
  have hinv : ContinuousAt (fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ (principalSubmatrix p.1 I)⁻¹)
      (Abar, bbar) := ContinuousAt.comp
    (f := fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ principalSubmatrix p.1 I) hinv₀ hsubA.continuousAt
  rw [continuousAt_pi]; intro r; refine ContinuousAt.neg ?_
  change ContinuousAt (fun p : Matrix ι ι ℝ × (ι → ℝ) ↦
    ∑ c : I, (principalSubmatrix p.1 I)⁻¹ r c * p.2 c.1) (Abar, bbar)
  exact continuousAt_sum Finset.univ fun c _ ↦
    (ContinuousAt.comp (g := fun M : Matrix I I ℝ ↦ M r c)
      (continuous_apply_apply r c).continuousAt hinv).mul
      ((continuous_apply c.1).comp continuous_snd).continuousAt
private lemma continuousAt_invasionRate {Abar : Matrix ι ι ℝ} (bbar : ι → ℝ)
    (hAbar : Abar.IsVolterraLyapunovStable) (I : Finset ι) (i : ι) :
    ContinuousAt (fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ invasionRate p.1 p.2 I i) (Abar, bbar) := by
  have hu := continuousAt_inv_mulVec_subvector bbar hAbar I
  have heq : ContinuousAt (fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ equilibriumOfCommunity p.1 p.2 I)
      (Abar, bbar) := continuousAt_pi.mpr fun j ↦ if hj : j ∈ I then by
    simp_rw [equilibriumOfCommunity_apply_of_mem _ _ hj]
    exact ContinuousAt.comp (g := fun v : I → ℝ ↦ v ⟨j, hj⟩) (continuous_apply _).continuousAt hu
  else by simp_rw [equilibriumOfCommunity_eq_zero_of_notMem _ _ hj]; exact continuousAt_const
  simp_rw [invasionRate_eq_sum]
  exact ((continuous_apply i).comp continuous_snd).continuousAt.add (continuousAt_sum I fun j _ ↦
    ((continuous_apply_apply i j).comp continuous_fst).continuousAt.mul
      (ContinuousAt.comp (g := fun v : ι → ℝ ↦ v j) (continuous_apply j).continuousAt heq))
private lemma eventually_mem_admissibleCommunities_iff {Abar : Matrix ι ι ℝ} {bbar : ι → ℝ}
    (hAbar : Abar.IsVolterraLyapunovStable) (hhyp : AllAdmissibleEquilibriaHyperbolic Abar bbar)
    (I : Finset ι) : ∀ᶠ p : Matrix ι ι ℝ × (ι → ℝ) in 𝓝 (Abar, bbar),
      (I ∈ admissibleCommunities p.1 p.2 ↔ I ∈ admissibleCommunities Abar bbar) := by
  have hopenA : ∀ᶠ p : Matrix ι ι ℝ × (ι → ℝ) in 𝓝 (Abar, bbar), p.1.IsVolterraLyapunovStable :=
    (Matrix.isOpen_setOf_isVolterraLyapunovStable.preimage continuous_fst).mem_nhds hAbar
  have hu_coord : ∀ k : I, ContinuousAt
      (fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ -((principalSubmatrix p.1 I)⁻¹ *ᵥ subvector p.2 I) k)
      (Abar, bbar) := fun k ↦ ContinuousAt.comp (g := fun v : I → ℝ ↦ v k)
    (continuous_apply k).continuousAt (continuousAt_inv_mulVec_subvector bbar hAbar I)
  by_cases hI : I ∈ admissibleCommunities Abar bbar
  · have hpos := (isAdmissibleCommunity_iff_inv_neg_pos hAbar bbar I).mp
      (mem_admissibleCommunities_iff.mp hI)
    filter_upwards [hopenA, eventually_finset_all Finset.univ fun k _ ↦
      (hu_coord k).eventually (lt_mem_nhds (hpos k))] with p hpA hp_pos
    exact iff_of_true (mem_admissibleCommunities_iff.mpr
      ((isAdmissibleCommunity_iff_inv_neg_pos hpA p.2 I).mpr fun k ↦ hp_pos k (Finset.mem_univ k)))
      hI
  · by_cases hneg : ∃ k : I, -((principalSubmatrix Abar I)⁻¹ *ᵥ subvector bbar I) k < 0
    · obtain ⟨k₀, hk₀⟩ := hneg
      filter_upwards [hopenA, (hu_coord k₀).eventually (gt_mem_nhds hk₀)] with p hpA hp_neg
      exact iff_of_false (fun hpI ↦ not_lt_of_gt hp_neg
        ((isAdmissibleCommunity_iff_inv_neg_pos hpA p.2 I).mp
          (mem_admissibleCommunities_iff.mp hpI) k₀)) hI
    · push Not at hneg
      have hnot_pos : ¬ ∀ k : I, 0 < -((principalSubmatrix Abar I)⁻¹ *ᵥ subvector bbar I) k :=
        fun hall ↦ hI (mem_admissibleCommunities_iff.mpr
          ((isAdmissibleCommunity_iff_inv_neg_pos hAbar bbar I).mpr hall))
      push Not at hnot_pos; obtain ⟨⟨j, hjI⟩, hj_le⟩ := hnot_pos
      let v : ι → ℝ := equilibriumOfCommunity Abar bbar I
      have hv_nn : v ∈ nonnegCone ι := fun k ↦ if hk : k ∈ I then by
        dsimp [v]; rw [equilibriumOfCommunity_apply_of_mem Abar bbar hk]; exact hneg ⟨k, hk⟩
      else by dsimp [v]; rw [equilibriumOfCommunity_eq_zero_of_notMem Abar bbar hk]
      have hv_eq := lvField_equilibriumOfCommunity_eq_zero hAbar bbar I
      have hadm₀ : IsAdmissibleCommunity Abar bbar (supportFinset v) :=
        isAdmissibleCommunity_iff.mpr ⟨v, hv_nn, hv_eq, rfl⟩
      have hv_eq_I₀ : v = equilibriumOfCommunity Abar bbar (supportFinset v) :=
        (hadm₀.existsUnique_equilibrium hAbar).unique ⟨hv_nn, hv_eq, rfl⟩
          ⟨equilibriumOfCommunity_mem_nonnegCone hAbar hadm₀,
            lvField_equilibriumOfCommunity_eq_zero hAbar bbar _,
            supportFinset_equilibriumOfCommunity hAbar hadm₀⟩
      have hj_notMem : j ∉ supportFinset v := by
        simp [v, equilibriumOfCommunity_apply_of_mem Abar bbar hjI,
          le_antisymm hj_le (hneg ⟨j, hjI⟩)]
      exact False.elim ((allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hAbar bbar).mp
        hhyp _ (mem_admissibleCommunities_iff.mpr hadm₀) j hj_notMem
        (by rw [invasionRate_def, ← hv_eq_I₀]
            exact add_mulVec_equilibriumOfCommunity_of_mem hAbar bbar hjI))

/-- **Theorem `\label{thm:stability}` (Local structural stability, L595–602)**: if `Abar` is
Volterra–Lyapunov stable and all admissible equilibria of `(Abar, bbar)` are spectrally hyperbolic,
then there exists `ε > 0` such that every `(A, b)` with `frobDist A Abar < ε` and
`euclidDist b bbar < ε` is Volterra–Lyapunov stable, has the same admissible communities, has all
admissible equilibria hyperbolic, preserves the sign and invasion scheme of every external invasion
rate, and has identical invasion and global-attractor connection digraphs. -/
theorem structural_stability_thm {Abar : Matrix ι ι ℝ} {bbar : ι → ℝ}
    (hAbar : Abar.IsVolterraLyapunovStable) (hhyp : AllAdmissibleEquilibriaHyperbolic Abar bbar) :
    ∃ ε > 0, ∀ (A : Matrix ι ι ℝ) (b : ι → ℝ), frobDist A Abar < ε → euclidDist b bbar < ε →
      A.IsVolterraLyapunovStable ∧ admissibleCommunities A b = admissibleCommunities Abar bbar ∧
      AllAdmissibleEquilibriaHyperbolic A b ∧
      (∀ I ∈ admissibleCommunities Abar bbar, ∀ i ∉ I,
        (0 < invasionRate Abar bbar I i → 0 < invasionRate A b I i) ∧
        (invasionRate Abar bbar I i < 0 → invasionRate A b I i < 0) ∧
        invasionScheme A b i I = invasionScheme Abar bbar i I) ∧
      invasionDigraph A b = invasionDigraph Abar bbar ∧
      attractorConnectionDigraph A b = attractorConnectionDigraph Abar bbar := by
  have hne_bar := (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hAbar bbar).mp hhyp
  have hevA : ∀ᶠ p : Matrix ι ι ℝ × (ι → ℝ) in 𝓝 (Abar, bbar), p.1.IsVolterraLyapunovStable :=
    (Matrix.isOpen_setOf_isVolterraLyapunovStable.preimage continuous_fst).mem_nhds hAbar
  have hevE : ∀ᶠ p : Matrix ι ι ℝ × (ι → ℝ) in 𝓝 (Abar, bbar),
      admissibleCommunities p.1 p.2 = admissibleCommunities Abar bbar := by
    filter_upwards [eventually_finset_all Finset.univ fun I _ ↦
      eventually_mem_admissibleCommunities_iff hAbar hhyp I] with p hp
    ext I; exact hp I (Finset.mem_univ I)
  have hevR : ∀ᶠ p : Matrix ι ι ℝ × (ι → ℝ) in 𝓝 (Abar, bbar),
      ∀ I ∈ admissibleCommunities Abar bbar, ∀ i ∈ Iᶜ,
        (0 < invasionRate Abar bbar I i → 0 < invasionRate p.1 p.2 I i) ∧
        (invasionRate Abar bbar I i < 0 → invasionRate p.1 p.2 I i < 0) := by
    refine eventually_finset_all (admissibleCommunities Abar bbar) fun I hI ↦
      eventually_finset_all Iᶜ fun i hi_c ↦ ?_
    have hi : i ∉ I := Finset.mem_compl.mp hi_c
    have hcont := continuousAt_invasionRate bbar hAbar I i
    rcases lt_or_gt_of_ne (hne_bar I hI i hi) with hlt | hgt
    · filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with p hp_lt
      exact ⟨fun hpos ↦ False.elim (lt_asymm hlt hpos), fun _ ↦ hp_lt⟩
    · filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with p hp_gt
      exact ⟨fun _ ↦ hp_gt, fun hneg ↦ False.elim (lt_asymm hgt hneg)⟩
  obtain ⟨ε, hε, hball⟩ := exists_frobDist_euclidDist_lt_of_eventually (hevA.and (hevE.and hevR))
  refine ⟨ε, hε, fun A b hf he ↦ ?_⟩
  obtain ⟨hA, hE, hR⟩ := hball A b hf he
  have hne_Ab : ∀ I ∈ admissibleCommunities Abar bbar, ∀ i ∉ I, invasionRate A b I i ≠ 0 :=
    fun I hI i hi ↦ let ⟨hp, hn⟩ := hR I hI i (Finset.mem_compl.mpr hi)
      (lt_or_gt_of_ne (hne_bar I hI i hi)).elim (fun h ↦ (hn h).ne) (fun h ↦ (hp h).ne')
  have hscheme : ∀ I ∈ admissibleCommunities Abar bbar, ∀ i ∉ I,
      (0 < invasionRate Abar bbar I i → 0 < invasionRate A b I i) ∧
      (invasionRate Abar bbar I i < 0 → invasionRate A b I i < 0) ∧
      invasionScheme A b i I = invasionScheme Abar bbar i I := fun I hI i hi ↦
    let ⟨hp_imp, hn_imp⟩ := hR I hI i (Finset.mem_compl.mpr hi)
    ⟨hp_imp, hn_imp, invasionScheme_eq_of_ne_zero (hne_Ab I hI i hi) (hne_bar I hI i hi)
      ⟨fun hp ↦ not_le.mp fun hle ↦ lt_asymm hp
        (hn_imp (lt_of_le_of_ne hle (hne_bar I hI i hi))), hp_imp⟩⟩
  have hIG : invasionDigraph A b = invasionDigraph Abar bbar :=
    invasionDigraph_eq_of_admissibleCommunities_eq_of_invasionScheme_eq hE
      fun I hI i hi ↦ (hscheme I (hE ▸ hI) i hi).2.2
  have hne_Ab' : ∀ J ∈ admissibleCommunities A b, ∀ i ∉ J, invasionRate A b J i ≠ 0 :=
    fun J hJ i hi ↦ hne_Ab J (hE ▸ hJ) i hi
  refine ⟨hA, hE, (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA b).mpr hne_Ab',
    hscheme, hIG, ?_⟩
  rw [← invasionDigraph_eq_attractorConnectionDigraph hA hne_Ab',
    ← invasionDigraph_eq_attractorConnectionDigraph hAbar hne_bar]
  exact hIG

/-- Fixed-matrix open neighborhood form of local structural stability around `bbar`. -/
theorem exists_open_nhds_structural_stability {A : Matrix ι ι ℝ} {bbar : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) (hhyp : AllAdmissibleEquilibriaHyperbolic A bbar) :
    ∃ U : Set (ι → ℝ), IsOpen U ∧ bbar ∈ U ∧ ∀ b ∈ U,
      admissibleCommunities A b = admissibleCommunities A bbar ∧
      AllAdmissibleEquilibriaHyperbolic A b ∧
      (∀ I ∈ admissibleCommunities A bbar, ∀ i ∉ I,
        invasionScheme A b i I = invasionScheme A bbar i I) ∧
      invasionDigraph A b = invasionDigraph A bbar := by
  obtain ⟨ε, hε, hstab⟩ := structural_stability_thm hA hhyp
  refine ⟨{b : ι → ℝ | euclidDist b bbar < ε},
    isOpen_lt (continuous_euclidDist_right bbar) continuous_const, by simpa using hε, fun b hb ↦ ?_⟩
  have h := hstab A b (by simpa using hε) hb
  exact ⟨h.2.1, h.2.2.1, fun I hI i hi ↦ (h.2.2.2.1 I hI i hi).2.2, h.2.2.2.2.1⟩
end LocalStructuralStability

/-! ### 3. Maximal Stability Regions, Convexity, and Open Convex Cones (Section 5.2, L623–667) -/

section StabilityCones
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Open neighborhood `N` of `bbar` on which admissible communities equal those of `bbar`, all
admissible equilibria are spectrally hyperbolic, and the invasion digraph agrees with `bbar`. -/
def IsStabilityNeighborhood (A : Matrix ι ι ℝ) (bbar : ι → ℝ) (N : Set (ι → ℝ)) : Prop :=
  IsOpen N ∧ bbar ∈ N ∧ ∀ b ∈ N, admissibleCommunities A b = admissibleCommunities A bbar ∧
    AllAdmissibleEquilibriaHyperbolic A b ∧ invasionDigraph A b = invasionDigraph A bbar
theorem isStabilityNeighborhood_def (A : Matrix ι ι ℝ) (bbar : ι → ℝ) (N : Set (ι → ℝ)) :
    IsStabilityNeighborhood A bbar N = (IsOpen N ∧ bbar ∈ N ∧ ∀ b ∈ N,
      admissibleCommunities A b = admissibleCommunities A bbar ∧
      AllAdmissibleEquilibriaHyperbolic A b ∧ invasionDigraph A b = invasionDigraph A bbar) := by
  rfl
/-- Union of all open stability neighborhoods of `bbar` for a fixed matrix `A`. -/
def maximalStabilityRegion (A : Matrix ι ι ℝ) (bbar : ι → ℝ) : Set (ι → ℝ) :=
  ⋃₀ {N | IsStabilityNeighborhood A bbar N}
theorem maximalStabilityRegion_def (A : Matrix ι ι ℝ) (bbar : ι → ℝ) :
    maximalStabilityRegion A bbar = ⋃₀ {N | IsStabilityNeighborhood A bbar N} := by rfl

/-- When `A` is Volterra–Lyapunov stable and all admissible equilibria at `bbar` are hyperbolic,
`maximalStabilityRegion A bbar` is itself an open stability neighborhood of `bbar`. -/
theorem isStabilityNeighborhood_maximalStabilityRegion {A : Matrix ι ι ℝ} {bbar : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) (hhyp : AllAdmissibleEquilibriaHyperbolic A bbar) :
    IsStabilityNeighborhood A bbar (maximalStabilityRegion A bbar) := by
  obtain ⟨U, hU_open, hbU, hU_prop⟩ := exists_open_nhds_structural_stability hA hhyp
  have hU_stab : IsStabilityNeighborhood A bbar U :=
    ⟨hU_open, hbU, fun b hb ↦ ⟨(hU_prop b hb).1, (hU_prop b hb).2.1, (hU_prop b hb).2.2.2⟩⟩
  exact ⟨isOpen_sUnion fun _ hN ↦ hN.1, Set.subset_sUnion_of_mem hU_stab hbU,
    fun b hb ↦ let ⟨_, hN, hbN⟩ := Set.mem_sUnion.mp hb; hN.2.2 b hbN⟩
/-- Existence and uniqueness of a maximal open stability neighborhood of `bbar`. -/
theorem existsUnique_maximal_isStabilityNeighborhood {A : Matrix ι ι ℝ} {bbar : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) (hhyp : AllAdmissibleEquilibriaHyperbolic A bbar) :
    ∃! N : Set (ι → ℝ), IsStabilityNeighborhood A bbar N ∧
      ∀ M : Set (ι → ℝ), IsStabilityNeighborhood A bbar M → N ⊆ M → M = N := by
  have hmax := isStabilityNeighborhood_maximalStabilityRegion hA hhyp
  exact ⟨maximalStabilityRegion A bbar, ⟨hmax, fun _ hM hsub ↦
    Set.Subset.antisymm (Set.subset_sUnion_of_mem hM) hsub⟩, fun _ ⟨hN, hN_max⟩ ↦
    (hN_max (maximalStabilityRegion A bbar) hmax (Set.subset_sUnion_of_mem hN)).symm⟩

/-- Equivalence of invasion schemes: matching admissible communities and external invasion signs. -/
def SameInvasionScheme (A : Matrix ι ι ℝ) (b₁ b₂ : ι → ℝ) : Prop :=
  admissibleCommunities A b₁ = admissibleCommunities A b₂ ∧
    ∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I, invasionScheme A b₁ i I = invasionScheme A b₂ i I
theorem sameInvasionScheme_def (A : Matrix ι ι ℝ) (b₁ b₂ : ι → ℝ) :
    SameInvasionScheme A b₁ b₂ = (admissibleCommunities A b₁ = admissibleCommunities A b₂ ∧
      ∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I,
        invasionScheme A b₁ i I = invasionScheme A b₂ i I) := by rfl
/-- Reflexivity of `SameInvasionScheme`. -/
theorem SameInvasionScheme.refl (A : Matrix ι ι ℝ) (b : ι → ℝ) : SameInvasionScheme A b b :=
  ⟨rfl, fun _ _ _ _ ↦ rfl⟩
/-- Symmetry of `SameInvasionScheme`. -/
theorem SameInvasionScheme.symm {A : Matrix ι ι ℝ} {b₁ b₂ : ι → ℝ}
    (h : SameInvasionScheme A b₁ b₂) : SameInvasionScheme A b₂ b₁ :=
  ⟨h.1.symm, fun I hI i hi ↦ (h.2 I (h.1.symm ▸ hI) i hi).symm⟩
/-- Transitivity of `SameInvasionScheme`. -/
theorem SameInvasionScheme.trans {A : Matrix ι ι ℝ} {b₁ b₂ b₃ : ι → ℝ}
    (h₁₂ : SameInvasionScheme A b₁ b₂) (h₂₃ : SameInvasionScheme A b₂ b₃) :
    SameInvasionScheme A b₁ b₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun I hI i hi ↦ (h₁₂.2 I hI i hi).trans (h₂₃.2 I (h₁₂.1 ▸ hI) i hi)⟩
/-- Equal invasion schemes induce identical invasion digraphs. -/
theorem SameInvasionScheme.invasionDigraph_eq {A : Matrix ι ι ℝ} {b₁ b₂ : ι → ℝ}
    (h : SameInvasionScheme A b₁ b₂) : invasionDigraph A b₁ = invasionDigraph A b₂ :=
  invasionDigraph_eq_of_admissibleCommunities_eq_of_invasionScheme_eq h.1 h.2

/-- Hyperbolic parameter region sharing the invasion scheme of `bbar`. -/
def schemeStabilityRegion (A : Matrix ι ι ℝ) (bbar : ι → ℝ) : Set (ι → ℝ) :=
  {b | AllAdmissibleEquilibriaHyperbolic A b ∧ SameInvasionScheme A b bbar}
theorem schemeStabilityRegion_def (A : Matrix ι ι ℝ) (bbar : ι → ℝ) : schemeStabilityRegion A bbar =
    {b | AllAdmissibleEquilibriaHyperbolic A b ∧ SameInvasionScheme A b bbar} := by rfl
@[simp] theorem mem_schemeStabilityRegion_iff {A : Matrix ι ι ℝ} {bbar b : ι → ℝ} :
    b ∈ schemeStabilityRegion A bbar ↔
      AllAdmissibleEquilibriaHyperbolic A b ∧ SameInvasionScheme A b bbar := by rfl

omit [Fintype ι] in
private lemma equilibriumOfCommunity_linear_comb
    (A : Matrix ι ι ℝ) (I : Finset ι) (c₁ c₂ : ℝ) (b₁ b₂ : ι → ℝ) :
    equilibriumOfCommunity A (c₁ • b₁ + c₂ • b₂) I =
      c₁ • equilibriumOfCommunity A b₁ I + c₂ • equilibriumOfCommunity A b₂ I := by
  have hsub : subvector (c₁ • b₁ + c₂ • b₂) I = c₁ • subvector b₁ I + c₂ • subvector b₂ I := rfl
  ext i; by_cases hi : i ∈ I
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      equilibriumOfCommunity_apply_of_mem _ _ hi, hsub, Matrix.mulVec_add, Matrix.mulVec_smul]; ring
  · simp [equilibriumOfCommunity_eq_zero_of_notMem _ _ hi]
private lemma invasionRate_linear_comb
    (A : Matrix ι ι ℝ) (I : Finset ι) (i : ι) (c₁ c₂ : ℝ) (b₁ b₂ : ι → ℝ) :
    invasionRate A (c₁ • b₁ + c₂ • b₂) I i =
      c₁ * invasionRate A b₁ I i + c₂ * invasionRate A b₂ I i := by
  rw [invasionRate_def, invasionRate_def, invasionRate_def, equilibriumOfCommunity_linear_comb,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Convexity lemma**: if `A` is Volterra–Lyapunov stable and `b₁, b₂` share the same admissible
communities and have nonvanishing external invasion rates of identical signs, then every convex
combination `b_t = t • b₁ + (1 - t) • b₂` (`t ∈ [0, 1]`) has the same admissible communities,
satisfies the affine invasion-rate identity, and preserves external invasion-rate signs. -/
theorem convex_admissibleCommunities_and_invasionRate
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) {b₁ b₂ : ι → ℝ}
    (hE : admissibleCommunities A b₁ = admissibleCommunities A b₂)
    (hr₁ : ∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I, invasionRate A b₁ I i ≠ 0)
    (hr₂ : ∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I, invasionRate A b₂ I i ≠ 0)
    (hsgn : ∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I,
      (0 < invasionRate A b₁ I i ↔ 0 < invasionRate A b₂ I i))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let b_t := t • b₁ + (1 - t) • b₂
    admissibleCommunities A b_t = admissibleCommunities A b₁ ∧
    (∀ I i, invasionRate A b_t I i = t * invasionRate A b₁ I i + (1 - t) * invasionRate A b₂ I i) ∧
    (∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I, invasionRate A b_t I i ≠ 0 ∧
      (0 < invasionRate A b₁ I i ↔ 0 < invasionRate A b_t I i)) := by
  intro b_t; have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hlin : ∀ I i,
      invasionRate A b_t I i = t * invasionRate A b₁ I i + (1 - t) * invasionRate A b₂ I i :=
    fun I i ↦ invasionRate_linear_comb A I i t (1 - t) b₁ b₂
  have hconv_pos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < t * x + (1 - t) * y := fun hx hy ↦
    (eq_or_lt_of_le ht0).elim (fun h ↦ by subst h; simpa using hy)
      (fun htp ↦ add_pos_of_pos_of_nonneg (mul_pos htp hx) (mul_nonneg ht1 hy.le))
  have hconv_neg : ∀ {x y : ℝ}, x < 0 → y < 0 → t * x + (1 - t) * y < 0 := fun hx hy ↦ by
    linarith [hconv_pos (neg_pos.mpr hx) (neg_pos.mpr hy)]
  have hadm_eq : admissibleCommunities A b_t = admissibleCommunities A b₁ := by
    ext I; constructor
    · intro hI_bt; by_contra hI_not
      let J₁ : Finset ι := subcommunityGASSCommunity A b₁ hA I
      have hJ₁_sub : J₁ ⊆ I := subcommunityGASSCommunity_subset b₁ hA I
      have hJ₁_adm₁ := subcommunityGASSCommunity_mem_admissibleCommunities b₁ hA I
      obtain ⟨i₀, hi₀_I, hi₀_not⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hJ₁_sub, fun heq ↦ hI_not (heq ▸ hJ₁_adm₁)⟩)
      let w_t : I → ℝ := subvector (equilibriumOfCommunity A b_t J₁) I
      have hext_wt : extendByZero I w_t = equilibriumOfCommunity A b_t J₁ := by
        ext k; by_cases hk : k ∈ I
        · simp [w_t, hk]
        · simp [w_t, hk, equilibriumOfCommunity_eq_zero_of_notMem A b_t fun h ↦ hk (hJ₁_sub h)]
      have hAI := appendixC_vlStable_principalSubmatrix hA I
      have hlcp_wt : Complementarity.IsLCPSolution (-(principalSubmatrix A I))
          (-(subvector b_t I)) w_t := by
        rw [Complementarity.isLCPSolution_iff]
        have hnn₁ :=
          equilibriumOfCommunity_mem_nonnegCone hA (mem_admissibleCommunities_iff.mp hJ₁_adm₁)
        have hnn₂ := equilibriumOfCommunity_mem_nonnegCone hA
          (mem_admissibleCommunities_iff.mp (hE ▸ hJ₁_adm₁))
        have hres_eq : ∀ k : I, (-(principalSubmatrix A I) *ᵥ w_t + -(subvector b_t I)) k =
            -(invasionRate A b_t J₁ k.1) := fun k ↦ by
          simp only [Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec, subvector_apply]
          rw [← mulVec_extendByZero_of_mem A I w_t k.2, hext_wt, invasionRate_def]; ring
        refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
        · change 0 ≤ equilibriumOfCommunity A b_t J₁ k.1
          rw [equilibriumOfCommunity_linear_comb A J₁ t (1 - t) b₁ b₂]
          exact add_nonneg (mul_nonneg ht0 (hnn₁ k.1)) (mul_nonneg ht1 (hnn₂ k.1))
        · rw [hres_eq k]; by_cases hkJ₁ : k.1 ∈ J₁
          · rw [invasionRate_eq_zero_of_mem hA b_t hkJ₁, neg_zero]
          · have hr₁_lt := lt_of_le_of_ne (invasionRate_subcommunityGASSCommunity_nonpos b₁ hA k.2)
              (hr₁ J₁ hJ₁_adm₁ k.1 hkJ₁)
            have hr₂_lt := lt_of_le_of_ne (not_lt.mp fun hp ↦ not_lt_of_gt hr₁_lt
              ((hsgn J₁ hJ₁_adm₁ k.1 hkJ₁).mpr hp)) (hr₂ J₁ hJ₁_adm₁ k.1 hkJ₁)
            rw [hlin J₁ k.1]; linarith [hconv_neg hr₁_lt hr₂_lt]
        · rw [hres_eq k]; by_cases hkJ₁ : k.1 ∈ J₁
          · rw [invasionRate_eq_zero_of_mem hA b_t hkJ₁, neg_zero, mul_zero]
          · rw [show w_t k = 0 from equilibriumOfCommunity_eq_zero_of_notMem A b_t hkJ₁, zero_mul]
      let v_t : I → ℝ := -((principalSubmatrix A I)⁻¹ *ᵥ subvector b_t I)
      have hvt_pos :=
        (isAdmissibleCommunity_iff_inv_neg_pos hA b_t I).mp (mem_admissibleCommunities_iff.mp hI_bt)
      have hvt_sys : principalSubmatrix A I *ᵥ v_t = -subvector b_t I := by
        dsimp [v_t]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAI.det_ne_zero), Matrix.one_mulVec]
      have hwt_eq_vt : w_t = v_t := (gassOf_unique_lcp hAI (subvector b_t I) hlcp_wt).trans
        (gassOf_eq_of_pos_solve hAI (subvector b_t I) (fun k ↦ (hvt_pos k).le) hvt_sys)
      have hpos_i₀ : 0 < v_t ⟨i₀, hi₀_I⟩ := hvt_pos ⟨i₀, hi₀_I⟩
      rw [← hwt_eq_vt, show w_t ⟨i₀, hi₀_I⟩ = 0 from
        equilibriumOfCommunity_eq_zero_of_notMem A b_t hi₀_not] at hpos_i₀
      exact lt_irrefl 0 hpos_i₀
    · intro hI₁; have hI₂ : I ∈ admissibleCommunities A b₂ := hE ▸ hI₁
      rw [mem_admissibleCommunities_iff, isAdmissibleCommunity_iff_inv_neg_pos hA b_t I]; intro k
      rw [← equilibriumOfCommunity_apply_of_mem A b_t k.2,
        equilibriumOfCommunity_linear_comb A I t (1 - t) b₁ b₂]
      exact hconv_pos
        (equilibriumOfCommunity_pos_of_mem hA (mem_admissibleCommunities_iff.mp hI₁) k.2)
        (equilibriumOfCommunity_pos_of_mem hA (mem_admissibleCommunities_iff.mp hI₂) k.2)
  refine ⟨hadm_eq, hlin, fun I hI i hi ↦ ?_⟩; rw [hlin I i]
  rcases lt_or_gt_of_ne (hr₁ I hI i hi) with hlt₁ | hgt₁
  · have hlt_t := hconv_neg hlt₁ (lt_of_le_of_ne (not_lt.mp fun hp₂ ↦ not_lt_of_gt hlt₁
      ((hsgn I hI i hi).mpr hp₂)) (hr₂ I hI i hi))
    exact ⟨hlt_t.ne, iff_of_false (not_lt_of_gt hlt₁) (not_lt_of_gt hlt_t)⟩
  · have hgt_t := hconv_pos hgt₁ ((hsgn I hI i hi).mp hgt₁)
    exact ⟨hgt_t.ne', iff_of_true hgt₁ hgt_t⟩
private lemma allAdmissibleEquilibriaHyperbolic_of_mem_schemeStabilityRegion
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) {bbar b : ι → ℝ}
    (hb : b ∈ schemeStabilityRegion A bbar) : AllAdmissibleEquilibriaHyperbolic A bbar := by
  rw [allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA bbar]
  have hne_b := (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA b).mp hb.1
  intro I hI i hi; have hIb : I ∈ admissibleCommunities A b := hb.2.1.symm ▸ hI
  have hs_ne : invasionScheme A b i I ≠ 0 := by
    rw [invasionScheme_def]; exact Real.sign_eq_zero_iff.not.mpr (hne_b I hIb i hi)
  rw [hb.2.2 I hIb i hi, invasionScheme_def] at hs_ne; exact Real.sign_eq_zero_iff.not.mp hs_ne
/-- `schemeStabilityRegion A bbar` is open in `ι → ℝ`. -/
theorem isOpen_schemeStabilityRegion
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) (bbar : ι → ℝ) :
    IsOpen (schemeStabilityRegion A bbar) := by
  rw [isOpen_iff_forall_mem_open]; intro b₀ hb₀
  obtain ⟨U, hU_open, hb₀U, hU_prop⟩ := exists_open_nhds_structural_stability hA hb₀.1
  refine ⟨U, fun b hb ↦ ?_, hU_open, hb₀U⟩; have h := hU_prop b hb
  exact ⟨h.2.1, SameInvasionScheme.trans ⟨h.1, fun I hI i hi ↦ h.2.2.1 I (h.1 ▸ hI) i hi⟩ hb₀.2⟩
/-- `schemeStabilityRegion A bbar` is convex in `ι → ℝ`. -/
theorem convex_schemeStabilityRegion
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) (bbar : ι → ℝ) :
    Convex ℝ (schemeStabilityRegion A bbar) := by
  intro b₁ hb₁ b₂ hb₂ a₁ a₂ ha₁ ha₂ hsum
  have ha₂_eq : a₂ = 1 - a₁ := by linarith
  subst ha₂_eq
  have hsame₁₂ : SameInvasionScheme A b₁ b₂ := SameInvasionScheme.trans hb₁.2 hb₂.2.symm
  have hr₁ := (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA b₁).mp hb₁.1
  have hr₂_raw := (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA b₂).mp hb₂.1
  have hsgn : ∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I,
      (0 < invasionRate A b₁ I i ↔ 0 < invasionRate A b₂ I i) := fun I hI i hi ↦ by
    rw [← invasionScheme_eq_one_iff, ← invasionScheme_eq_one_iff, hsame₁₂.2 I hI i hi]
  obtain ⟨hEt, _, hrt⟩ := convex_admissibleCommunities_and_invasionRate hA hsame₁₂.1 hr₁
    (fun I hI i hi ↦ hr₂_raw I (hsame₁₂.1 ▸ hI) i hi) hsgn ⟨ha₁, by linarith⟩
  refine ⟨(allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA _).mpr
    fun I hI i hi ↦ (hrt I (hEt ▸ hI) i hi).1, SameInvasionScheme.trans ⟨hEt, fun I hI i hi ↦
      invasionScheme_eq_of_ne_zero (hrt I (hEt ▸ hI) i hi).1 (hr₁ I (hEt ▸ hI) i hi)
        (hrt I (hEt ▸ hI) i hi).2.symm⟩ hb₁.2⟩
/-- `schemeStabilityRegion A bbar` is closed under positive scalar multiplication. -/
theorem smul_mem_schemeStabilityRegion {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable)
    {bbar b : ι → ℝ} (hb : b ∈ schemeStabilityRegion A bbar) {α : ℝ} (hα : 0 < α) :
    α • b ∈ schemeStabilityRegion A bbar := by
  have hE : admissibleCommunities A (α • b) = admissibleCommunities A b := by
    ext I; rw [mem_admissibleCommunities_iff, mem_admissibleCommunities_iff,
      isAdmissibleCommunity_iff_inv_neg_pos hA _ I, isAdmissibleCommunity_iff_inv_neg_pos hA b I]
    have hsub : subvector (α • b) I = α • subvector b I := rfl
    refine forall_congr' fun k ↦ ?_
    rw [hsub, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_neg]
    exact mul_pos_iff_of_pos_left hα
  have hr_smul : ∀ I i, invasionRate A (α • b) I i = α * invasionRate A b I i :=
    fun I i ↦ by simpa using invasionRate_linear_comb A I i α 0 b 0
  have hne := (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA b).mp hb.1
  have hneα : ∀ I ∈ admissibleCommunities A (α • b), ∀ i ∉ I, invasionRate A (α • b) I i ≠ 0 :=
    fun I hI i hi ↦ by rw [hr_smul]; exact mul_ne_zero hα.ne' (hne I (hE ▸ hI) i hi)
  exact ⟨(allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA (α • b)).mpr hneα,
    SameInvasionScheme.trans ⟨hE, fun I hI i hi ↦ invasionScheme_eq_of_ne_zero (hneα I hI i hi)
      (hne I (hE ▸ hI) i hi) (by rw [hr_smul]; exact mul_pos_iff_of_pos_left hα)⟩ hb.2⟩
/-- Bundled `ConvexCone ℝ (ι → ℝ)` of hyperbolic parameters sharing `bbar`'s invasion scheme. -/
def schemeStabilityConvexCone {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable)
    (bbar : ι → ℝ) : ConvexCone ℝ (ι → ℝ) where
  carrier := schemeStabilityRegion A bbar
  smul_mem' _ hα _ hb := smul_mem_schemeStabilityRegion hA hb hα
  add_mem' b₁ hb₁ b₂ hb₂ := by
    have htwo := smul_mem_schemeStabilityRegion hA (convex_schemeStabilityRegion hA bbar hb₁ hb₂
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
      (show (0 : ℝ) < 2 by norm_num)
    have heq : (2 : ℝ) • ((1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂) = b₁ + b₂ := by
      ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rwa [heq] at htwo
@[simp] theorem coe_schemeStabilityConvexCone {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable)
    (bbar : ι → ℝ) : (schemeStabilityConvexCone hA bbar : Set (ι → ℝ)) =
      schemeStabilityRegion A bbar := by rfl
@[simp] theorem mem_schemeStabilityConvexCone_iff {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {bbar b : ι → ℝ} :
    b ∈ schemeStabilityConvexCone hA bbar ↔ b ∈ schemeStabilityRegion A bbar := by rfl

/-- Every hyperbolic parameter `b` sharing the invasion scheme of `bbar` belongs to
`maximalStabilityRegion A bbar`, proved by covering `[bbar, b]` with open stability balls. -/
theorem schemeStabilityRegion_subset_maximalStabilityRegion
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) (bbar : ι → ℝ) :
    schemeStabilityRegion A bbar ⊆ maximalStabilityRegion A bbar := fun b hb ↦ by
  classical
  have hbbar : bbar ∈ schemeStabilityRegion A bbar :=
    ⟨allAdmissibleEquilibriaHyperbolic_of_mem_schemeStabilityRegion hA hb,
      SameInvasionScheme.refl A bbar⟩
  let seg : ℝ → ι → ℝ := fun t ↦ t • bbar + (1 - t) • b
  have hseg : ∀ t : Icc (0 : ℝ) 1, seg t.1 ∈ schemeStabilityRegion A bbar := fun t ↦
    convex_schemeStabilityRegion hA bbar hbbar hb t.2.1 (sub_nonneg.mpr t.2.2) (add_sub_cancel _ _)
  have hloc : ∀ t : Icc (0 : ℝ) 1,
      ∃ U : Set (ι → ℝ), IsOpen U ∧ seg t.1 ∈ U ∧ U ⊆ schemeStabilityRegion A bbar := fun t ↦ by
    obtain ⟨U, hUo, htU, hUp⟩ := exists_open_nhds_structural_stability hA (hseg t).1
    exact ⟨U, hUo, htU, fun y hy ↦ ⟨(hUp y hy).2.1, SameInvasionScheme.trans
      ⟨(hUp y hy).1, fun I hI i hi ↦ (hUp y hy).2.2.1 I ((hUp y hy).1 ▸ hI) i hi⟩ (hseg t).2⟩⟩
  let W : Set (ι → ℝ) := ⋃ t : Icc (0 : ℝ) 1, (hloc t).choose
  have hW_sub : W ⊆ schemeStabilityRegion A bbar :=
    Set.iUnion_subset fun t ↦ (hloc t).choose_spec.2.2
  refine Set.mem_sUnion.mpr ⟨W, ⟨isOpen_iUnion fun t ↦ (hloc t).choose_spec.1, ?_, fun y hy ↦
    ⟨(hW_sub hy).2.1, (hW_sub hy).1, (hW_sub hy).2.invasionDigraph_eq⟩⟩, ?_⟩
  · exact Set.mem_iUnion.mpr ⟨⟨1, zero_le_one, le_rfl⟩, by
      simpa [seg] using (hloc ⟨1, zero_le_one, le_rfl⟩).choose_spec.2.1⟩
  · exact Set.mem_iUnion.mpr ⟨⟨0, le_rfl, zero_le_one⟩, by
      simpa [seg] using (hloc ⟨0, le_rfl, zero_le_one⟩).choose_spec.2.1⟩

/-- **Theorem (L659–661)**: for Volterra–Lyapunov stable `A` and hyperbolic `bbar`, the maximal open
stability neighborhood `maximalStabilityRegion A bbar` of Theorem `\label{thm:max}` equals
`schemeStabilityRegion A bbar`, hence is an open convex cone containing every hyperbolic `b` with
the same invasion scheme as `bbar`. -/
theorem maximalStabilityRegion_eq_schemeStabilityRegion
    {A : Matrix ι ι ℝ} {bbar : ι → ℝ} (hA : A.IsVolterraLyapunovStable)
    (hhyp : AllAdmissibleEquilibriaHyperbolic A bbar) :
    maximalStabilityRegion A bbar = schemeStabilityRegion A bbar := by
  refine Set.Subset.antisymm (fun b hb ↦ ?_)
    (schemeStabilityRegion_subset_maximalStabilityRegion hA bbar)
  have hmax := (isStabilityNeighborhood_maximalStabilityRegion hA hhyp).2.2 b hb
  have hne_b := (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA b).mp hmax.2.1
  have hne_bar := (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA bbar).mp hhyp
  have hsgn := invasionRate_pos_iff_of_invasionDigraph_eq hA hne_b hne_bar hmax.1 hmax.2.2
  exact ⟨hmax.2.1, hmax.1, fun I hI i hi ↦ invasionScheme_eq_of_ne_zero (hne_b I hI i hi)
    (hne_bar I (hmax.1 ▸ hI) i hi) (hsgn I hI i hi)⟩

/-- Convexity of `maximalStabilityRegion A bbar`. -/
theorem convex_maximalStabilityRegion {A : Matrix ι ι ℝ} {bbar : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) (hhyp : AllAdmissibleEquilibriaHyperbolic A bbar) :
    Convex ℝ (maximalStabilityRegion A bbar) := by
  rw [maximalStabilityRegion_eq_schemeStabilityRegion hA hhyp]
  exact convex_schemeStabilityRegion hA bbar

/-- Positive scalar invariance of `maximalStabilityRegion A bbar`. -/
theorem smul_mem_maximalStabilityRegion {A : Matrix ι ι ℝ} {bbar b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) (hhyp : AllAdmissibleEquilibriaHyperbolic A bbar)
    (hb : b ∈ maximalStabilityRegion A bbar) {α : ℝ} (hα : 0 < α) :
    α • b ∈ maximalStabilityRegion A bbar := by
  rw [maximalStabilityRegion_eq_schemeStabilityRegion hA hhyp] at hb ⊢
  exact smul_mem_schemeStabilityRegion hA hb hα

/-- Bundled open `ConvexCone ℝ (ι → ℝ)` structure on `maximalStabilityRegion A bbar` (L659–661). -/
def maximalStabilityConvexCone {A : Matrix ι ι ℝ} {bbar : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) (hhyp : AllAdmissibleEquilibriaHyperbolic A bbar) :
    ConvexCone ℝ (ι → ℝ) :=
  (schemeStabilityConvexCone hA bbar).copy (maximalStabilityRegion A bbar)
    (maximalStabilityRegion_eq_schemeStabilityRegion hA hhyp)

@[simp] theorem coe_maximalStabilityConvexCone {A : Matrix ι ι ℝ} {bbar : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) (hhyp : AllAdmissibleEquilibriaHyperbolic A bbar) :
    (maximalStabilityConvexCone hA hhyp : Set (ι → ℝ)) = maximalStabilityRegion A bbar := by rfl
end StabilityCones

/-! ### 4. Nonhyperbolic Set `\mathcal{C}`, Cone Partition, and Hyperplanes (L669–688) -/

section NonhyperbolicAndPartition
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Residual parameter locus `\mathcal{C}` where some admissible equilibrium is nonhyperbolic. -/
def nonhyperbolicSet (A : Matrix ι ι ℝ) : Set (ι → ℝ) :=
  {b | ¬ AllAdmissibleEquilibriaHyperbolic A b}
theorem nonhyperbolicSet_def (A : Matrix ι ι ℝ) :
    nonhyperbolicSet A = {b | ¬ AllAdmissibleEquilibriaHyperbolic A b} := by rfl
@[simp] theorem mem_nonhyperbolicSet_iff {A : Matrix ι ι ℝ} {b : ι → ℝ} :
    b ∈ nonhyperbolicSet A ↔ ¬ AllAdmissibleEquilibriaHyperbolic A b := by rfl

/-- **Finite open convex cone decomposition**: for any Volterra–Lyapunov stable matrix `A`, there
exist finitely many pairwise-disjoint nonempty open convex cones `N : Fin K → ConvexCone ℝ (ι → ℝ)`
(each equal to `maximalStabilityConvexCone hA hhyp` for some hyperbolic `bbar`) whose union is
`Set.univ \ nonhyperbolicSet A`, partitioning `ι → ℝ` into `(⋃ k, N k) ∪ nonhyperbolicSet A`. -/
theorem exists_finite_open_convexCone_partition {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) :
    ∃ (K : ℕ) (N : Fin K → ConvexCone ℝ (ι → ℝ)),
      (∀ k, (N k : Set (ι → ℝ)).Nonempty) ∧ (∀ k, IsOpen (N k : Set (ι → ℝ))) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (N k₁ : Set (ι → ℝ)) (N k₂ : Set (ι → ℝ))) ∧
      (∀ k, ∃ (bbar : ι → ℝ) (hhyp : AllAdmissibleEquilibriaHyperbolic A bbar),
        (N k : Set (ι → ℝ)) = maximalStabilityRegion A bbar ∧
        N k = maximalStabilityConvexCone hA hhyp) ∧
      (∀ k, ∀ b₁ ∈ N k, ∀ b₂ ∈ N k,
        SameInvasionScheme A b₁ b₂ ∧ invasionDigraph A b₁ = invasionDigraph A b₂) ∧
      (⋃ k : Fin K, (N k : Set (ι → ℝ))) = Set.univ \ nonhyperbolicSet A ∧
      (⋃ k : Fin K, (N k : Set (ι → ℝ))) ∪ nonhyperbolicSet A = Set.univ ∧
      Disjoint (⋃ k : Fin K, (N k : Set (ι → ℝ))) (nonhyperbolicSet A) := by
  classical
  let H : Set (ι → ℝ) := {b | AllAdmissibleEquilibriaHyperbolic A b}
  let prof : (ι → ℝ) → Finset (Finset ι) × (Finset ι → ι → Bool) := fun b ↦
    (admissibleCommunities A b, fun I i ↦ if I ∈ admissibleCommunities A b ∧ i ∉ I then
      decide (0 < invasionRate A b I i) else false)
  have hprof_iff : ∀ {b₁ b₂ : ι → ℝ}, b₁ ∈ H → b₂ ∈ H →
      (prof b₁ = prof b₂ ↔ SameInvasionScheme A b₁ b₂) := fun {b₁ b₂} hb₁ hb₂ ↦ by
    refine ⟨fun hp ↦ ?_, fun ⟨hE, hIS⟩ ↦ Prod.ext hE (funext fun I ↦ funext fun i ↦ ?_)⟩
    · have hE : admissibleCommunities A b₁ = admissibleCommunities A b₂ := congrArg Prod.fst hp
      have hne₁ := (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA b₁).mp hb₁
      have hne₂ := (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA b₂).mp hb₂
      refine ⟨hE, fun I hI i hi ↦ invasionScheme_eq_of_ne_zero (hne₁ I hI i hi)
        (hne₂ I (hE ▸ hI) i hi) ?_⟩
      have hf := congrFun (congrFun (congrArg Prod.snd hp) I) i
      have hI₂ : I ∈ admissibleCommunities A b₂ := hE ▸ hI
      dsimp [prof] at hf; simp only [hI, hI₂, hi, not_false_eq_true, and_self, ite_true] at hf
      exact decide_eq_decide.mp hf
    · dsimp [prof]; rw [hE]; split_ifs with h
      · refine decide_eq_decide.mpr ?_
        rw [← invasionScheme_eq_one_iff, ← invasionScheme_eq_one_iff, hIS I (hE.symm ▸ h.1) i h.2]
      · rfl
  let P : Finset (Finset (Finset ι) × (Finset ι → ι → Bool)) :=
    Finset.univ.filter fun p ↦ ∃ b ∈ H, prof b = p
  let e : Fin P.card ≃ P := P.equivFin.symm
  have hmemP : ∀ k, ∃ b ∈ H, prof b = (e k).1 := fun k ↦ (Finset.mem_filter.mp (e k).2).2
  let brep : Fin P.card → ι → ℝ := fun k ↦ (hmemP k).choose
  have hbrep : ∀ k, brep k ∈ H ∧ prof (brep k) = (e k).1 := fun k ↦ (hmemP k).choose_spec
  let N : Fin P.card → ConvexCone ℝ (ι → ℝ) := fun k ↦ schemeStabilityConvexCone hA (brep k)
  have hunion : (⋃ k : Fin P.card, (N k : Set (ι → ℝ))) = Set.univ \ nonhyperbolicSet A := by
    ext b; simp only [N, coe_schemeStabilityConvexCone, Set.mem_iUnion, Set.mem_sdiff,
      Set.mem_univ, true_and, mem_nonhyperbolicSet_iff, not_not, mem_schemeStabilityRegion_iff]
    refine ⟨fun ⟨_, hb, _⟩ ↦ hb, fun hbH ↦ ?_⟩
    let k := e.symm ⟨prof b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbH, rfl⟩⟩
    exact ⟨k, hbH, (hprof_iff hbH (hbrep k).1).mp (by
      rw [(hbrep k).2]; dsimp [k]; rw [Equiv.apply_symm_apply])⟩
  refine ⟨P.card, N, fun k ↦ ⟨brep k, ⟨(hbrep k).1, SameInvasionScheme.refl A _⟩⟩,
    fun k ↦ isOpen_schemeStabilityRegion hA (brep k),
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun b hb₁ hb₂ ↦ hne (e.injective (Subtype.ext ?_)),
    fun k ↦ ⟨brep k, (hbrep k).1,
      (maximalStabilityRegion_eq_schemeStabilityRegion hA (hbrep k).1).symm,
      ConvexCone.ext fun x ↦ (Set.ext_iff.mp
        (maximalStabilityRegion_eq_schemeStabilityRegion hA (hbrep k).1) x).symm⟩,
    fun k b₁ hb₁ b₂ hb₂ ↦ let hsame := SameInvasionScheme.trans hb₁.2 hb₂.2.symm
      ⟨hsame, hsame.invasionDigraph_eq⟩,
    hunion, by rw [hunion, Set.sdiff_union_self, Set.univ_union],
    by rw [hunion]; exact disjoint_sdiff_self_left⟩
  rw [← (hbrep k₁).2, ← (hbrep k₂).2]
  exact (hprof_iff (hbrep k₁).1 (hbrep k₂).1).mpr (SameInvasionScheme.trans hb₁.2.symm hb₂.2)
/-- Characterization of `nonhyperbolicSet A` via vanishing of an external invasion rate. -/
theorem mem_nonhyperbolicSet_iff_exists_invasionRate_eq_zero
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    b ∈ nonhyperbolicSet A ↔
      ∃ I : Finset ι, ∃ i ∉ I, I ∈ admissibleCommunities A b ∧ invasionRate A b I i = 0 := by
  rw [mem_nonhyperbolicSet_iff, allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA b]
  push Not
  exact ⟨fun ⟨I, hI, i, hi, hr⟩ ↦ ⟨I, i, hi, hI, hr⟩, fun ⟨I, i, hi, hI, hr⟩ ↦ ⟨I, hI, i, hi, hr⟩⟩
private lemma invasionRate_eq_sub_double_sum
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (I : Finset ι) (i : ι) : invasionRate A b I i =
      b i - ∑ k : I, ∑ j : I, A i j.1 * (principalSubmatrix A I)⁻¹ j k * b k.1 := by
  rw [invasionRate_eq_sum, ← Finset.sum_coe_sort I]
  have h1 : ∑ j : I, A i j.1 * equilibriumOfCommunity A b I j.1 =
      -∑ j : I, ∑ k : I, A i j.1 * (principalSubmatrix A I)⁻¹ j k * b k.1 := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [equilibriumOfCommunity_apply_of_mem A b j.2, mul_neg, neg_inj]
    change A i j.1 * ∑ k : I, (principalSubmatrix A I)⁻¹ j k * b k.1 = _
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Finset.sum_comm, sub_eq_add_neg]
/-- Matrix-inverse coordinate characterization of `nonhyperbolicSet A`, incorporating the minus
sign from `u^*(I) = -A(I)^{-1} b(I)`. -/
theorem mem_nonhyperbolicSet_iff_inv_neg_and_sub_eq_zero
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    b ∈ nonhyperbolicSet A ↔ ∃ I : Finset ι, ∃ i ∉ I,
      (∀ k : I, ((principalSubmatrix A I)⁻¹ *ᵥ subvector b I) k < 0) ∧
      b i - ∑ k : I, ∑ j : I, A i j.1 * (principalSubmatrix A I)⁻¹ j k * b k.1 = 0 := by
  rw [mem_nonhyperbolicSet_iff_exists_invasionRate_eq_zero hA b]
  refine exists_congr fun I ↦ exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [mem_admissibleCommunities_iff, isAdmissibleCommunity_iff_inv_neg_pos hA b I,
    invasionRate_eq_sub_double_sum]
  exact and_congr_left' (forall_congr' fun _ ↦ neg_pos)
omit [Fintype ι] in
/-- Linear functional `b ↦ b_i - \sum_{k \in I} \sum_{j \in I} a_{ij} (A(I)^{-1})_{jk} b_k`. -/
noncomputable def nonhyperbolicLinearForm
    (A : Matrix ι ι ℝ) (I : Finset ι) (i : ι) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj i -
    ∑ k : I, ∑ j : I, (A i j.1 * (principalSubmatrix A I)⁻¹ j k) • LinearMap.proj k.1
omit [Fintype ι] in
theorem nonhyperbolicLinearForm_def (A : Matrix ι ι ℝ) (I : Finset ι) (i : ι) :
    nonhyperbolicLinearForm A I i = LinearMap.proj i -
      ∑ k : I, ∑ j : I, (A i j.1 * (principalSubmatrix A I)⁻¹ j k) • LinearMap.proj k.1 := by rfl
omit [Fintype ι] in
@[simp] theorem nonhyperbolicLinearForm_apply
    (A : Matrix ι ι ℝ) (I : Finset ι) (i : ι) (b : ι → ℝ) : nonhyperbolicLinearForm A I i b =
      b i - ∑ k : I, ∑ j : I, A i j.1 * (principalSubmatrix A I)⁻¹ j k * b k.1 := by
  rw [nonhyperbolicLinearForm_def]; simp
omit [Fintype ι] in
/-- For `i ∉ I`, `nonhyperbolicLinearForm A I i ≠ 0` (evaluating to `1` at `Pi.single i 1`). -/
theorem nonhyperbolicLinearForm_ne_zero
    (A : Matrix ι ι ℝ) (I : Finset ι) {i : ι} (hi : i ∉ I) : nonhyperbolicLinearForm A I i ≠ 0 := by
  intro h0; let e_i : ι → ℝ := Pi.single (M := fun _ : ι ↦ ℝ) i 1
  have hval := LinearMap.congr_fun h0 e_i
  rw [LinearMap.zero_apply, nonhyperbolicLinearForm_apply,
    show e_i i = 1 from Pi.single_eq_same (M := fun _ : ι ↦ ℝ) i 1] at hval
  have hsum : ∑ k : I, ∑ j : I, A i j.1 * (principalSubmatrix A I)⁻¹ j k * e_i k.1 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [show e_i k.1 = 0 from
      Pi.single_eq_of_ne (M := fun _ : ι ↦ ℝ) (fun (h : k.1 = i) ↦ hi (h ▸ k.2)) 1]
  rw [hsum, sub_zero] at hval; exact one_ne_zero hval
/-- For `i ∉ I`, `ker (nonhyperbolicLinearForm A I i)` is an `(n - 1)`-dimensional hyperplane. -/
theorem finrank_ker_nonhyperbolicLinearForm (A : Matrix ι ι ℝ) (I : Finset ι) {i : ι} (hi : i ∉ I) :
    Module.finrank ℝ (LinearMap.ker (nonhyperbolicLinearForm A I i)) = Fintype.card ι - 1 := by
  have hadd := Module.Dual.finrank_ker_add_one_of_ne_zero (nonhyperbolicLinearForm_ne_zero A I hi)
  rw [Module.finrank_pi ℝ] at hadd; omega
/-- Containment of `nonhyperbolicSet A` in the finite union of codimension-one hyperplanes
`ker (nonhyperbolicLinearForm A I i)` over `I : Finset ι` and `i ∈ Iᶜ`. -/
theorem nonhyperbolicSet_subset_biUnion_ker {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) :
    nonhyperbolicSet A ⊆
      ⋃ I : Finset ι, ⋃ i ∈ Iᶜ, (LinearMap.ker (nonhyperbolicLinearForm A I i) : Set (ι → ℝ)) := by
  intro b hb
  obtain ⟨I, i, hi, _, hr⟩ := (mem_nonhyperbolicSet_iff_exists_invasionRate_eq_zero hA b).mp hb
  exact Set.mem_iUnion.mpr ⟨I, Set.mem_iUnion₂.mpr ⟨i, Finset.mem_compl.mpr hi, by
    rw [SetLike.mem_coe, LinearMap.mem_ker, nonhyperbolicLinearForm_apply,
      ← invasionRate_eq_sub_double_sum]; exact hr⟩⟩
end NonhyperbolicAndPartition

end Papers.arxiv_2209_09802

end
