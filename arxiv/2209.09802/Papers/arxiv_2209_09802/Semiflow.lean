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

public import PaperLib.Dynamics.Semigroup.Defs
public import Papers.arxiv_2209_09802.System

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global Forward Well-Posedness and Continuous Semiflow for Lotka–Volterra Systems

Proves quadratic dissipativity (`exists_lv_dissipative_weights`) from Volterra–Lyapunov stability,
global forward existence and uniqueness on $\overline{C}_+$ (`existsUnique_lv_globalForward`),
Lipschitz dependence on bounded sets (`lvSol_lipschitz_on_bounded`), and joint continuity and the
semigroup property of the Lotka–Volterra semiflow (`lvSemiflow`, `continuousOn_lvSemiflow`,
`isContinuousSemigroup_lvSemiflow`).

## Main declarations

- `exists_pos_dotProduct_mulVec_ge_sum_sq`: coercivity lower bound for positive definite matrices.
- `weightedSum`, `isCompact_nonnegCone_weightedSum_le`, `exists_lv_dissipative_weights`:
  weighted $L^1$ norm $W(u) = \sum_i h_i u_i$ and quadratic dissipation estimate.
- `existsUnique_lv_globalForward`, `lvSol`, `lvSol_add`: unique global forward solutions in
  $\overline{C}_+$.
- `lvSemiflow`, `continuousOn_lvSemiflow`, `isContinuousSemigroup_lvSemiflow`: jointly continuous
  semigroup $S(t) : \overline{C}_+ \to \overline{C}_+$ (`Dynamics.Semigroup.IsContinuousSemigroup`).

## Source correspondence

- `ecology_v03_03_24_submit_PK.tex` (`arXiv:2209.09802v6`):
  - Section 2, Theorem 8: global existence, uniqueness, and joint continuity of $S(t)$ on
    $[0, \infty) \times \overline{C}_+$.
-/

public section

namespace Papers.arxiv_2209_09802

open Filter Function Matrix Metric Set Topology
open scoped NNReal

section GlobalWellPosedness

variable {ι : Type*} [Fintype ι]

/-- Coercivity lower bound for a real symmetric positive definite matrix on `ι → ℝ`. -/
lemma exists_pos_dotProduct_mulVec_ge_sum_sq {P : Matrix ι ι ℝ}
    (hP : P.PosDef) :
    ∃ μ > (0 : ℝ), ∀ x : ι → ℝ, μ * ∑ i : ι, (x i) ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) := by
  classical
  rcases isEmpty_or_nonempty ι with hemp | ⟨⟨i₀⟩⟩
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    simp [Finset.univ_eq_empty, dotProduct]
  · let S : Set (ι → ℝ) := Metric.sphere (0 : ι → ℝ) 1
    have hS_comp : IsCompact S := isCompact_sphere (0 : ι → ℝ) 1
    have hS_ne : S.Nonempty := by
      refine ⟨Pi.single i₀ (1 : ℝ), ?_⟩
      simp [S, Pi.norm_single]
    let f : (ι → ℝ) → ℝ := fun x ↦ x ⬝ᵥ (P *ᵥ x)
    have hf_cont : Continuous f :=
      continuous_id.dotProduct (P.mulVecLin.toContinuousLinearMap.continuous)
    obtain ⟨x₀, hx₀_S, hx₀_min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have h1 : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀_S
      simp [h0] at h1
    have hμ₀ : 0 < f x₀ := by simpa [f, star_trivial] using hP.dotProduct_mulVec_pos hx₀_ne
    let N : ℝ := (Fintype.card ι : ℝ) + 1
    have hN : 0 < N := by positivity
    refine ⟨f x₀ / N, div_pos hμ₀ hN, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [dotProduct]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : ι → ℝ := (‖x‖)⁻¹ • x
      have hy_S : y ∈ S := by
        dsimp [S]
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
          inv_mul_cancel₀ hxn.ne']
      have hmin : f x₀ ≤ f y := hx₀_min hy_S
      have hfy : f y = (‖x‖)⁻¹ ^ 2 * f x := by
        simp only [f, y, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      have hfx_ge : f x₀ * ‖x‖ ^ 2 ≤ f x := by
        calc
          f x₀ * ‖x‖ ^ 2 ≤ f y * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)
          _ = ((‖x‖)⁻¹ ^ 2 * f x) * ‖x‖ ^ 2 := by rw [hfy]
          _ = f x := by field_simp [hxn.ne']
      have hsum_le : ∑ i : ι, (x i) ^ 2 ≤ N * ‖x‖ ^ 2 := by
        calc
          ∑ i : ι, (x i) ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                exact sq_le_sq' (by linarith [abs_le.mp (norm_le_pi_norm x i)])
                  (abs_le.mp (norm_le_pi_norm x i)).2
          _ = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by simp
          _ ≤ N * ‖x‖ ^ 2 := by gcongr; dsimp [N]; linarith
      have hdiv : (f x₀ / N) * ∑ i : ι, (x i) ^ 2 ≤ f x₀ * ‖x‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hN]
        have := mul_le_mul_of_nonneg_left hsum_le hμ₀.le
        linarith
      exact hdiv.trans hfx_ge

/-- Weighted `L¹`-type norm $W(u) = \sum_i h_i u_i$ used for Lotka–Volterra dissipativity. -/
@[expose] def weightedSum (h u : ι → ℝ) : ℝ :=
  ∑ i : ι, h i * u i

lemma weightedSum_def (h u : ι → ℝ) : weightedSum h u = ∑ i : ι, h i * u i := by rfl

@[simp]
lemma weightedSum_zero (h : ι → ℝ) : weightedSum h 0 = 0 := by
  simp [weightedSum]

lemma weightedSum_nonneg {h u : ι → ℝ} (hh : ∀ i, 0 ≤ h i) (hu : u ∈ nonnegCone ι) :
    0 ≤ weightedSum h u :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh i) (hu i)

/-- Continuous linear functional representing `weightedSum h`. -/
noncomputable def weightedSumCLM (h : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, (h i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

lemma weightedSumCLM_apply (h u : ι → ℝ) : weightedSumCLM h u = weightedSum h u := by
  simp [weightedSumCLM, weightedSum, sum_apply, smul_eq_mul]

lemma continuous_weightedSum (h : ι → ℝ) : Continuous (weightedSum h) := by
  have hfun : weightedSum h = weightedSumCLM h := funext fun u ↦ (weightedSumCLM_apply h u).symm
  rw [hfun]
  exact (weightedSumCLM h).continuous

lemma isCompact_nonnegCone_weightedSum_le {h : ι → ℝ} (hh : ∀ i, 0 < h i) (B : ℝ) :
    IsCompact {u ∈ nonnegCone ι | weightedSum h u ≤ B} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_nonnegCone ι).inter (isClosed_le (continuous_weightedSum h) continuous_const)
  · rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)]
    rcases isEmpty_or_nonempty ι with hemp | ⟨⟨i₀⟩⟩
    · refine ⟨max B 0, fun u _ ↦ ?_⟩
      simp only [mem_closedBall_zero_iff]
      rw [pi_norm_le_iff_of_nonneg (le_max_right B 0)]
      intro i; exact isEmptyElim i
    · have : Nonempty ι := ⟨i₀⟩
      obtain ⟨i_min, _, hi_min⟩ := Finset.univ.exists_min_image h Finset.univ_nonempty
      let R : ℝ := max (B / h i_min) 0
      refine ⟨R, fun u hu ↦ ?_⟩
      simp only [mem_closedBall_zero_iff]
      rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hu.1 i)]
      have hterm : h i * u i ≤ weightedSum h u :=
        Finset.single_le_sum (f := fun j ↦ h j * u j)
          (fun j _ ↦ mul_nonneg (hh j).le (hu.1 j)) (Finset.mem_univ i)
      have hle : u i ≤ B / h i := (le_div_iff₀ (hh i)).mpr (by linarith [hterm, hu.2])
      have hinv : B / h i ≤ max (B / h i_min) 0 := by
        rcases le_or_gt B 0 with hB | hB
        · exact (div_nonpos_of_nonpos_of_nonneg hB (hh i).le).trans (le_max_right _ _)
        · exact (div_le_div_of_nonneg_left hB.le (hh i_min) (hi_min i (Finset.mem_univ i))).trans
            (le_max_left _ _)
      exact hle.trans hinv

/-- **Quadratic dissipation constants** (`c > 0`, `d > 0`) for a Volterra–Lyapunov stable matrix
$A$, yielding $\sum_i h_i F_i(u) \le c W(u) - d W(u)^2$ on $\overline{C}_+$ (proof of Theorem at
L249–264). -/
lemma exists_lv_dissipative_weights [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    ∃ (h : ι → ℝ) (c d : ℝ), (∀ i, 0 < h i) ∧ 0 < c ∧ 0 < d ∧
      ∀ u ∈ nonnegCone ι,
        ∑ i : ι, h i * lvField A b u i ≤ c * weightedSum h u - d * weightedSum h u ^ 2 := by
  obtain ⟨h, hh, hP⟩ := Matrix.isVolterraLyapunovStable_iff.mp hA
  obtain ⟨μ, hμ, hP_coerc⟩ := exists_pos_dotProduct_mulVec_ge_sum_sq hP
  let H₂ : ℝ := ∑ i : ι, h i ^ 2 + 1
  have hH₂ : 0 < H₂ := by positivity
  let c : ℝ := ∑ i : ι, |b i| + 1
  let d : ℝ := μ / (2 * H₂)
  refine ⟨h, c, d, hh, by positivity, div_pos hμ (by positivity), fun u hu ↦ ?_⟩
  have hsum_id :
      ∑ i : ι, h i * lvField A b u i =
        ∑ i : ι, h i * u i * b i -
          (1 / 2 : ℝ) * (u ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ u)) := by
    have hquad :
        u ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ u) =
          -2 * ∑ i : ι, h i * u i * (A *ᵥ u) i := by
      have htr : (diagonal h * A)ᵀ = Aᵀ * diagonal h := by
        rw [transpose_mul, diagonal_transpose]
      have hsym : u ⬝ᵥ ((Aᵀ * diagonal h) *ᵥ u) = u ⬝ᵥ ((diagonal h * A) *ᵥ u) := by
        rw [← htr, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      rw [neg_mulVec, add_mulVec, dotProduct_neg, dotProduct_add, hsym,
        ← Matrix.mulVec_mulVec, dotProduct]
      simp only [Matrix.mulVec_diagonal]
      have hcomm :
          ∑ i : ι, u i * (h i * (A *ᵥ u) i) = ∑ i : ι, h i * u i * (A *ᵥ u) i :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm]
      ring
    rw [hquad]
    simp only [lvField_apply, mul_add, Finset.sum_add_distrib]
    have hrearr :
        ∑ i : ι, h i * (u i * b i) + ∑ i : ι, h i * (u i * (A *ᵥ u) i) =
          ∑ i : ι, h i * u i * b i - (1 / 2 : ℝ) * (-2 * ∑ i : ι, h i * u i * (A *ᵥ u) i) := by
      simp only [mul_assoc]
      ring
    exact hrearr
  have hlin : ∑ i : ι, h i * u i * b i ≤ c * weightedSum h u := by
    rw [weightedSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hbi_le : b i ≤ c := by
      have habs : b i ≤ |b i| := le_abs_self (b i)
      have hsum : |b i| ≤ ∑ j : ι, |b j| :=
        Finset.single_le_sum (f := fun j ↦ |b j|) (fun j _ ↦ abs_nonneg (b j)) (Finset.mem_univ i)
      dsimp [c]
      linarith
    have hnn : 0 ≤ h i * u i := mul_nonneg (hh i).le (hu i)
    calc
      h i * u i * b i ≤ h i * u i * c := mul_le_mul_of_nonneg_left hbi_le hnn
      _ = c * (h i * u i) := by ring
  have hcs : weightedSum h u ^ 2 ≤ H₂ * ∑ i : ι, (u i) ^ 2 := by
    have h0 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h u
    have hsum_nn : 0 ≤ ∑ i : ι, (u i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)
    calc
      weightedSum h u ^ 2 = (∑ i : ι, h i * u i) ^ 2 := rfl
      _ ≤ (∑ i : ι, h i ^ 2) * ∑ i : ι, (u i) ^ 2 := h0
      _ ≤ H₂ * ∑ i : ι, (u i) ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [H₂]; linarith) hsum_nn
  have hq : d * weightedSum h u ^ 2 ≤
      (1 / 2 : ℝ) * (u ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ u)) := by
    have h1 : d * weightedSum h u ^ 2 ≤ (μ / 2) * ∑ i : ι, (u i) ^ 2 := by
      have hd_eq : d * weightedSum h u ^ 2 = (μ / 2) * (weightedSum h u ^ 2 / H₂) := by
        dsimp [d]
        field_simp [hH₂.ne']
      rw [hd_eq]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hH₂).mpr (by linarith [hcs])) (by positivity)
    exact h1.trans (by linarith [hP_coerc u])
  rw [hsum_id]
  linarith

/-- Global forward existence and uniqueness of Lotka–Volterra solutions starting in
$\overline{C}_+$ when $A$ is Volterra–Lyapunov stable (Section 2, Theorem at L245–247). -/
theorem existsUnique_lv_globalForward [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) {u₀ : ι → ℝ} (hu₀ : u₀ ∈ nonnegCone ι) :
    ∃ γ : ℝ → ι → ℝ,
      γ 0 = u₀ ∧
      (∀ t ∈ Ici (0 : ℝ), γ t ∈ nonnegCone ι ∧ HasDerivAt γ (lvField A b (γ t)) t) ∧
      ∀ δ : ℝ → ι → ℝ, δ 0 = u₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (lvField A b (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  obtain ⟨h, c, d, hh, hc, hd, hdiss⟩ := exists_lv_dissipative_weights hA b
  let B : ℝ := max (weightedSum h u₀) (c / d)
  let K : Set (ι → ℝ) := {u ∈ nonnegCone ι | weightedSum h u ≤ B}
  have hK : IsCompact K := isCompact_nonnegCone_weightedSum_le hh B
  have htrap : ∀ (T : ℝ) (γ : ℝ → ι → ℝ), 0 < T → γ 0 = u₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set (ι → ℝ)) ∧
        HasDerivWithinAt γ (lvField A b (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ
    have hIco_conv : Convex ℝ (Ico 0 T) := convex_Ico 0 T
    have hγ_cone : ∀ t ∈ Ico 0 T, γ t ∈ nonnegCone ι := fun t ht ↦ by
      have h0_mem : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
      rw [lv_mem_nonnegCone_iff hIco_conv
        (fun s hs ↦ (hγ s hs).2.mono Ico_subset_Ici_self) h0_mem ht, hγ0]
      exact hu₀
    let y : ℝ → ℝ := fun s ↦ weightedSum h (γ s)
    let y' : ℝ → ℝ := fun s ↦ ∑ i : ι, h i * lvField A b (γ s) i
    have hy_cont : ContinuousOn y (Ico 0 T) :=
      (continuous_weightedSum h).comp_continuousOn fun s hs ↦
        ((hγ s hs).2.continuousWithinAt).mono Ico_subset_Ici_self
    have hy_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s := fun s hs ↦ by
      have hcomp : HasDerivWithinAt (fun r ↦ weightedSum h (γ r)) (y' s) (Ici 0) s := by
        simpa only [y', weightedSum, weightedSumCLM_apply, Function.comp_def] using
          (weightedSumCLM h).hasFDerivAt.comp_hasDerivWithinAt s (hγ s hs).2
      exact hcomp.mono (Ici_subset_Ici.mpr hs.1)
    have hy_bound : ∀ t ∈ Ico 0 T, y t ≤ B :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt hy_cont hy_deriv
        (by dsimp [y, B]; rw [hγ0]; exact le_max_left _ _) fun s hs hgt ↦ by
        have hB_ge : c / d < y s := (le_max_right _ _).trans_lt hgt
        have hcd : c - d * y s < 0 := by
          have := mul_lt_mul_of_pos_left hB_ge hd
          rw [mul_div_cancel₀ c hd.ne'] at this
          linarith
        have hpos_y : 0 < y s := (div_pos hc hd).trans hB_ge
        exact (hdiss (γ s) (hγ_cone s hs)).trans
          (by rw [show c * y s - d * y s ^ 2 = y s * (c - d * y s) by ring]
              exact mul_nonpos_of_nonneg_of_nonpos hpos_y.le hcd.le)
    exact fun t ht ↦ ⟨hγ_cone t ht, hy_bound t ht⟩
  obtain ⟨γ, hγ0, hγ_sol, hγ_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
      ((contDiff_lvField A b).of_le le_top).contDiffOn (mem_univ u₀) hK (subset_univ K) htrap
  refine ⟨γ, hγ0, fun t ht ↦ ⟨(hγ_sol t ht).2.1.1, (hγ_sol t ht).2.2⟩, fun δ hδ0 hδ ↦ ?_⟩
  exact hγ_uniq δ hδ0 fun t ht ↦ ⟨mem_univ _, hδ t ht⟩

/-- Canonical global forward solution `lvSol A b hA u₀ : ℝ → ι → ℝ` starting at
`u₀ ∈ nonnegCone ι`. -/
noncomputable def lvSol [DecidableEq ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) (u₀ : ι → ℝ) (hu₀ : u₀ ∈ nonnegCone ι) : ℝ → ι → ℝ :=
  (existsUnique_lv_globalForward hA b hu₀).choose

@[simp]
lemma lvSol_zero [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) {u₀ : ι → ℝ} (hu₀ : u₀ ∈ nonnegCone ι) :
    lvSol A b hA u₀ hu₀ 0 = u₀ :=
  (existsUnique_lv_globalForward hA b hu₀).choose_spec.1

lemma lvSol_mem_nonnegCone [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) {u₀ : ι → ℝ} (hu₀ : u₀ ∈ nonnegCone ι)
    {t : ℝ} (ht : 0 ≤ t) :
    lvSol A b hA u₀ hu₀ t ∈ nonnegCone ι :=
  ((existsUnique_lv_globalForward hA b hu₀).choose_spec.2.1 t ht).1

lemma lvSol_hasDerivAt [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) {u₀ : ι → ℝ} (hu₀ : u₀ ∈ nonnegCone ι)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (lvSol A b hA u₀ hu₀) (lvField A b (lvSol A b hA u₀ hu₀ t)) t :=
  ((existsUnique_lv_globalForward hA b hu₀).choose_spec.2.1 t ht).2

/-- Uniqueness of forward Lotka–Volterra solutions matching `lvSol` on `[0, ∞)`. -/
theorem lvSol_eq_of_hasDerivWithinAt [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) {u₀ : ι → ℝ} (hu₀ : u₀ ∈ nonnegCone ι)
    {δ : ℝ → ι → ℝ} (hδ0 : δ 0 = u₀)
    (hδ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (lvField A b (δ t)) (Ici 0) t) :
    EqOn δ (lvSol A b hA u₀ hu₀) (Ici 0) :=
  (existsUnique_lv_globalForward hA b hu₀).choose_spec.2.2 δ hδ0 hδ

lemma lvSol_add [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) {u₀ : ι → ℝ} (hu₀ : u₀ ∈ nonnegCone ι)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    lvSol A b hA u₀ hu₀ (t + s) =
      lvSol A b hA (lvSol A b hA u₀ hu₀ s) (lvSol_mem_nonnegCone (b := b) hA hu₀ hs) t := by
  have heq := lvSol_eq_of_hasDerivWithinAt (A := A) (b := b) hA
    (lvSol_mem_nonnegCone (b := b) hA hu₀ hs)
    (δ := fun r ↦ lvSol A b hA u₀ hu₀ (r + s)) (by simp only [zero_add]) fun r hr ↦ by
      have hd := (lvSol_hasDerivAt (b := b) hA hu₀ (add_nonneg hr hs)).scomp r
        ((hasDerivAt_id r).add_const s)
      have hderiv :
          (1 : ℝ) • lvField A b (lvSol A b hA u₀ hu₀ (r + s)) =
            lvField A b (lvSol A b hA u₀ hu₀ (r + s)) := one_smul _ _
      rw [hderiv] at hd
      exact hd.hasDerivWithinAt
  exact heq ht

/-- Nonnegative-cone semiflow $S(t) : \overline{C}_+ \to \overline{C}_+$ (for $t \ge 0$, extended
by identity for $t < 0$). -/
noncomputable def lvSemiflow [DecidableEq ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) (t : ℝ) (x : nonnegCone ι) : nonnegCone ι :=
  if ht : 0 ≤ t then ⟨lvSol A b hA x.1 x.2 t, lvSol_mem_nonnegCone hA x.2 ht⟩ else x

@[simp]
lemma coe_lvSemiflow_of_nonneg [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) {t : ℝ} (ht : 0 ≤ t) (x : nonnegCone ι) :
    (lvSemiflow A b hA t x : ι → ℝ) = lvSol A b hA x.1 x.2 t := by
  simp [lvSemiflow, ht]

@[simp]
lemma lvSemiflow_zero [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) (x : nonnegCone ι) :
    lvSemiflow A b hA 0 x = x := by
  apply Subtype.ext; simp [lvSemiflow]

lemma lvSemiflow_add [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : nonnegCone ι) :
    lvSemiflow A b hA (t + s) x = lvSemiflow A b hA t (lvSemiflow A b hA s x) := by
  have hs_eq :
      lvSemiflow A b hA s x = ⟨lvSol A b hA x.1 x.2 s, lvSol_mem_nonnegCone hA x.2 hs⟩ :=
    Subtype.ext (coe_lvSemiflow_of_nonneg hA hs x)
  apply Subtype.ext
  rw [coe_lvSemiflow_of_nonneg hA (add_nonneg ht hs), coe_lvSemiflow_of_nonneg hA ht, hs_eq]
  exact lvSol_add (b := b) hA x.2 ht hs

/-- Uniform trapping of `lvSol` on compact weighted-norm balls, giving Lipschitz dependence on
initial data and joint continuity on `[0, ∞) × \overline{C}_+` (Theorem at L245–247). -/
lemma lvSol_lipschitz_on_bounded [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) (R T : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x : ι → ℝ) (hx : x ∈ nonnegCone ι), ‖x‖ ≤ R →
      ∀ (y : ι → ℝ) (hy : y ∈ nonnegCone ι), ‖y‖ ≤ R →
      ∀ t ∈ Icc 0 T, ‖lvSol A b hA x hx t - lvSol A b hA y hy t‖ ≤
        Real.exp (L * t) * ‖x - y‖ := by
  obtain ⟨h, c, d, hh, hc, hd, hdiss⟩ := exists_lv_dissipative_weights hA b
  let B₀ : ℝ := (∑ i : ι, h i) * R
  let B : ℝ := max B₀ (c / d)
  let K : Set (ι → ℝ) := {u ∈ nonnegCone ι | weightedSum h u ≤ B}
  have hK : IsCompact K := isCompact_nonnegCone_weightedSum_le hh B
  obtain ⟨R₁, hR₁⟩ := hK.isBounded.subset_closedBall (0 : ι → ℝ)
  let R₂ : ℝ := max R₁ 0
  obtain ⟨L, hL⟩ := lipschitzOnWith_lvField_closedBall A b (le_max_right R₁ 0)
  have hsol_K : ∀ z (hz : z ∈ nonnegCone ι), ‖z‖ ≤ R → ∀ t ≥ (0 : ℝ),
      lvSol A b hA z hz t ∈ closedBall (0 : ι → ℝ) R₂ := by
    intro z hz hzR t ht
    have hzW : weightedSum h z ≤ B := by
      refine le_trans ?_ (le_max_left _ _)
      change ∑ i : ι, h i * z i ≤ (∑ i : ι, h i) * R
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left ((abs_le.mp (norm_le_pi_norm z i)).2.trans hzR) (hh i).le
    let y : ℝ → ℝ := fun s ↦ weightedSum h (lvSol A b hA z hz s)
    let y' : ℝ → ℝ := fun s ↦ ∑ i : ι, h i * lvField A b (lvSol A b hA z hz s) i
    have hy_cont : ContinuousOn y (Ici 0) :=
      (continuous_weightedSum h).comp_continuousOn fun s hs ↦
        (lvSol_hasDerivAt hA hz hs).continuousAt.continuousWithinAt
    have hy_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' s) (Ici s) s := fun s hs ↦ by
      have hcomp : HasDerivWithinAt (fun r ↦ weightedSum h (lvSol A b hA z hz r))
          (y' s) (Ici 0) s := by
        simpa only [y', weightedSum, weightedSumCLM_apply, Function.comp_def] using
          (weightedSumCLM h).hasFDerivAt.comp_hasDerivWithinAt s
            ((lvSol_hasDerivAt (b := b) hA hz hs).hasDerivWithinAt (s := Ici 0))
      exact hcomp.mono (Ici_subset_Ici.mpr hs)
    have hy_le : y t ≤ B :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hy_cont hy_deriv (by simpa [y] using hzW)
        (fun s hs hgt ↦ by
          have hB_ge : c / d < y s := (le_max_right _ _).trans_lt hgt
          have hcd : c - d * y s < 0 := by
            have := mul_lt_mul_of_pos_left hB_ge hd
            rw [mul_div_cancel₀ c hd.ne'] at this
            linarith
          have hpos_y : 0 < y s := (div_pos hc hd).trans hB_ge
          exact (hdiss _ (lvSol_mem_nonnegCone hA hz hs)).trans
            (by rw [show c * y s - d * y s ^ 2 = y s * (c - d * y s) by ring]
                exact mul_nonpos_of_nonneg_of_nonpos hpos_y.le hcd.le))
        t ht
    have hmemK : lvSol A b hA z hz t ∈ K := ⟨lvSol_mem_nonnegCone hA hz ht, hy_le⟩
    exact closedBall_subset_closedBall (le_max_left R₁ 0) (hR₁ hmemK)
  refine ⟨L, L.coe_nonneg, fun x hx hxR y hy hyR t ht ↦ ?_⟩
  have hgron := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := fun _ ↦ lvField A b) (v₂ := fun _ ↦ lvField A b)
    (s := fun _ ↦ closedBall (0 : ι → ℝ) R₂) (a := 0) (b := T) (L := (L : ℝ)) (δ := 0)
    (fun s hs ↦ (lvSol_hasDerivAt hA hx hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ lvSol_hasDerivAt hA hx hs.1.le)
    (fun s hs ↦ hsol_K x hx hxR s hs.1.le)
    (fun s hs ↦ (lvSol_hasDerivAt hA hy hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ lvSol_hasDerivAt hA hy hs.1.le)
    (fun s hs ↦ hsol_K y hy hyR s hs.1.le)
    (fun _ _ u hu v hv ↦ by
      have hlip := hL.dist_le_mul u hu v hv
      rwa [dist_eq_norm, dist_eq_norm] at hlip)
    (fun _ _ ↦ by simp) t ht
  rw [gronwallBound, lvSol_zero, lvSol_zero] at hgron
  simp only [sub_zero, zero_mul, add_zero, zero_div] at hgron
  by_cases hL0 : (L : ℝ) = 0
  · simp only [hL0, ite_true, zero_mul, Real.exp_zero, one_mul] at hgron ⊢
    exact hgron
  · simp only [hL0, ite_false] at hgron
    linarith [hgron]

/-- Joint continuity on `[0, ∞) × \overline{C}_+` and semigroup property of `lvSemiflow`
(Section 2, Theorem at L245–247). -/
theorem continuousOn_lvSemiflow [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) :
    ContinuousOn (fun p : ℝ × nonnegCone ι ↦ lvSemiflow A b hA p.1 p.2) (Ici 0 ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨⟨t₀, x₀⟩, ht₀, _⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let R : ℝ := ‖x₀.1‖ + 1
  let T : ℝ := t₀ + 1
  obtain ⟨L, hL, hlip⟩ := lvSol_lipschitz_on_bounded (A := A) (b := b) hA R T
  have hcont_t : ContinuousAt (fun t : ℝ ↦ lvSol A b hA x₀.1 x₀.2 t) t₀ :=
    (lvSol_hasDerivAt hA x₀.2 ht₀).continuousAt
  obtain ⟨δ_t, hδ_t, ht_close⟩ := Metric.continuousAt_iff.mp hcont_t (ε / 2) (half_pos hε)
  let δ : ℝ := min 1 (min δ_t (ε / (2 * (Real.exp (L * T) + 1))))
  have hδ_pos : 0 < δ := lt_min one_pos (lt_min hδ_t (div_pos hε (by positivity)))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨⟨t, x⟩, ht, _⟩ hdist
  have ht_dist : dist t t₀ < δ := (le_max_left _ _).trans_lt hdist
  have hx_dist : dist x x₀ < δ := (le_max_right _ _).trans_lt hdist
  have hx_norm : ‖x.1‖ ≤ R := by
    have hx_sub : ‖x.1 - x₀.1‖ < 1 := hx_dist.trans_le (min_le_left _ _)
    calc ‖x.1‖ = ‖(x.1 - x₀.1) + x₀.1‖ := by ring_nf
      _ ≤ ‖x.1 - x₀.1‖ + ‖x₀.1‖ := norm_add_le _ _
      _ ≤ R := by dsimp [R]; linarith
  have ht_T : t ≤ T := by
    have : |t - t₀| < 1 := (Real.dist_eq t t₀ ▸ ht_dist).trans_le (min_le_left _ _)
    dsimp [T]; linarith [(abs_lt.mp this).2]
  have hx₀_norm : ‖x₀.1‖ ≤ R := by dsimp [R]; linarith
  change dist (lvSemiflow A b hA t x) (lvSemiflow A b hA t₀ x₀) < ε
  rw [Subtype.dist_eq, coe_lvSemiflow_of_nonneg hA ht, coe_lvSemiflow_of_nonneg hA ht₀,
    dist_eq_norm]
  have h1 : ‖lvSol A b hA x.1 x.2 t - lvSol A b hA x₀.1 x₀.2 t‖ ≤
      Real.exp (L * t) * ‖x.1 - x₀.1‖ :=
    hlip x.1 x.2 hx_norm x₀.1 x₀.2 hx₀_norm t ⟨ht, ht_T⟩
  have h1' : ‖lvSol A b hA x.1 x.2 t - lvSol A b hA x₀.1 x₀.2 t‖ < ε / 2 := by
    have hexp_le : Real.exp (L * t) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_T hL)
    have hlt1 : ‖x.1 - x₀.1‖ < ε / (2 * (Real.exp (L * T) + 1)) :=
      hx_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖lvSol A b hA x.1 x.2 t - lvSol A b hA x₀.1 x₀.2 t‖
        ≤ Real.exp (L * T) * ‖x.1 - x₀.1‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
      _ < Real.exp (L * T) * (ε / (2 * (Real.exp (L * T) + 1))) :=
          mul_lt_mul_of_pos_left hlt1 (Real.exp_pos _)
      _ ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have : 0 ≤ Real.exp (L * T) := (Real.exp_pos _).le
          nlinarith
  have h2 : ‖lvSol A b hA x₀.1 x₀.2 t - lvSol A b hA x₀.1 x₀.2 t₀‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact ht_close (ht_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  calc ‖lvSol A b hA x.1 x.2 t - lvSol A b hA x₀.1 x₀.2 t₀‖
      ≤ ‖lvSol A b hA x.1 x.2 t - lvSol A b hA x₀.1 x₀.2 t‖ +
          ‖lvSol A b hA x₀.1 x₀.2 t - lvSol A b hA x₀.1 x₀.2 t₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1' h2
    _ = ε := add_halves ε

/-- `lvSemiflow A b hA` forms a continuous semigroup on `nonnegCone ι`. -/
theorem isContinuousSemigroup_lvSemiflow [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) :
    Dynamics.Semigroup.IsContinuousSemigroup (lvSemiflow A b hA) := by
  refine ⟨lvSemiflow_zero hA, fun t s ht hs x ↦ lvSemiflow_add hA ht hs x, fun t ht ↦ ?_⟩
  have hcont_t : ContinuousOn (fun x : nonnegCone ι ↦ lvSemiflow A b hA t x) univ :=
    (continuousOn_lvSemiflow (A := A) (b := b) hA).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ ↦ ⟨ht, mem_univ x⟩)
  rwa [continuousOn_univ] at hcont_t

lemma continuousOn_time_lvSemiflow [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) (x : nonnegCone ι) :
    ContinuousOn (fun t ↦ lvSemiflow A b hA t x) (Ici 0) :=
  (continuousOn_lvSemiflow hA).comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht ↦ ⟨ht, mem_univ x⟩)

end GlobalWellPosedness

end Papers.arxiv_2209_09802
