module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Wan, L. Jeff Hong, "Large-Scale
   Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach",
   arXiv:2201.05868v1, https://arxiv.org/abs/2201.05868. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05868.GradientDefs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Exact Sample-Path Differentiability and Unbiasedness of the IPA Gradient Estimator

Exact pathwise Fréchet and Euclidean-gradient correctness of Algorithm 2 (`alg:IPA`) on kink-free
trajectories of Algorithm 1 (`alg:simulation`), local and global pathwise Lipschitz continuity of
`cumulativeCost`, and Glasserman's IPA unbiasedness theorem from Tan Wan and L. Jeff Hong,
*Large-Scale Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach*
(`arXiv:2201.05868v1`), under standard Lean axioms (`main.tex:451-501`).
-/

public section

namespace Papers.arxiv_2201_05868

open Matrix BigOperators Filter Topology

/-- Sample-path non-degeneracy condition for periods `1 ≤ t ≤ T` at `s` (`main.tex:455-460`). -/
def IsNonDegenerateSamplePath {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (iInit : Fin n → ℝ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ) (T : ℕ)
    (s : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t, 1 ≤ t → t ≤ T →
    let prev := tensorizedSimRun A iInit dOut leadTime h p s (t - 1)
    let cur := tensorizedSimRun A iInit dOut leadTime h p s t
    (∀ i, cur.ip i - dOut t i - s i ≠ 0) ∧ (∀ k < bomLayerCount A - 1, ∀ i,
      cur.ip i - dOut t i - (iterOrderVec A cur.ip (dOut t) s.ofLp k ᵥ* Aᵀ) i - s i ≠ 0) ∧
    (∀ i, cur.iTemp i ≠ 0) ∧ (∀ j, 0 < cur.iNeed j → cur.i0 j ≠ cur.iNeed j) ∧
    (∀ i, IsProductionItem A i → 0 < cur.ord i + prev.ordBacklog i → ∃ jStar ∈ upstreamItems A i,
      ∀ j ∈ upstreamItems A i, j ≠ jStar → cur.fill jStar < cur.fill j)

theorem isNonDegenerateSamplePath_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (iInit : Fin n → ℝ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ) (T : ℕ)
    (s : EuclideanSpace ℝ (Fin n)) : IsNonDegenerateSamplePath A iInit dOut leadTime h p T s ↔
      ∀ t, 1 ≤ t → t ≤ T →
        let prev := tensorizedSimRun A iInit dOut leadTime h p s (t - 1)
        let cur := tensorizedSimRun A iInit dOut leadTime h p s t
        (∀ i, cur.ip i - dOut t i - s i ≠ 0) ∧ (∀ k < bomLayerCount A - 1, ∀ i,
          cur.ip i - dOut t i - (iterOrderVec A cur.ip (dOut t) s.ofLp k ᵥ* Aᵀ) i - s i ≠ 0) ∧
        (∀ i, cur.iTemp i ≠ 0) ∧ (∀ j, 0 < cur.iNeed j → cur.i0 j ≠ cur.iNeed j) ∧
        (∀ i, IsProductionItem A i → 0 < cur.ord i + prev.ordBacklog i →
          ∃ jStar ∈ upstreamItems A i, ∀ j ∈ upstreamItems A i, j ≠ jStar →
            cur.fill jStar < cur.fill j) := by rfl

/-- Continuous linear functional `v ↦ ⟨toLp 2 g, v⟩ = ∑ m, g m * v m` for a Jacobian row `g`. -/
noncomputable def rowToCLM {n : ℕ} (g : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2 g)
theorem rowToCLM_def {n : ℕ} (g : Fin n → ℝ) : rowToCLM g = innerSL ℝ (WithLp.toLp 2 g) := by rfl
@[simp] theorem rowToCLM_apply {n : ℕ} (g : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    rowToCLM g v = ∑ m : Fin n, g m * v m := by
  change inner ℝ (WithLp.toLp 2 g) v = _; rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

section PrivateHelpers
private theorem rowToCLM_zero (n : ℕ) : rowToCLM (0 : Fin n → ℝ) = 0 := by ext; simp
private theorem rowToCLM_add {n : ℕ} (g₁ g₂ : Fin n → ℝ) :
    rowToCLM (g₁ + g₂) = rowToCLM g₁ + rowToCLM g₂ := by
  ext; simp [add_mul, Finset.sum_add_distrib]
private theorem rowToCLM_sub {n : ℕ} (g₁ g₂ : Fin n → ℝ) :
    rowToCLM (g₁ - g₂) = rowToCLM g₁ - rowToCLM g₂ := by
  ext; simp [sub_mul, Finset.sum_sub_distrib]
private theorem rowToCLM_smul {n : ℕ} (c : ℝ) (g : Fin n → ℝ) :
    rowToCLM (c • g) = c • rowToCLM g := by ext; simp [mul_assoc, Finset.mul_sum]
private theorem rowToCLM_sum {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Fin n → ℝ) :
    rowToCLM (∑ j ∈ S, f j) = ∑ j ∈ S, rowToCLM (f j) := by
  classical induction S using Finset.induction_on with
  | empty => simp [rowToCLM_zero]
  | @insert a S ha ih => rw [Finset.sum_insert ha, rowToCLM_add, ih, Finset.sum_insert ha]
private theorem rowToCLM_vecMul {n : ℕ} (w : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    rowToCLM (w ᵥ* J) = ∑ j, w j • rowToCLM (J j) := by
  rw [show w ᵥ* J = ∑ j, w j • J j by ext; simp [Matrix.vecMul, dotProduct, Finset.sum_apply],
    rowToCLM_sum]; exact Finset.sum_congr rfl fun j _ ↦ rowToCLM_smul (w j) (J j)
private theorem rowToCLM_mul_row {n : ℕ} (M J : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowToCLM ((M * J) i) = ∑ j, M i j • rowToCLM (J j) := by
  rw [show (M * J) i = M i ᵥ* J by ext; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct],
    rowToCLM_vecMul]
private theorem rowToCLM_mul_of_offDiag_zero {n : ℕ} (D J : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (hoff : ∀ j, i ≠ j → D i j = 0) : rowToCLM ((D * J) i) = D i i • rowToCLM (J i) := by
  rw [rowToCLM_mul_row, Finset.sum_eq_single i (fun j _ h ↦ by rw [hoff j h.symm, zero_smul])
    (fun h ↦ False.elim (h (Finset.mem_univ i)))]
private theorem eventually_lt_of_continuousAt {E : Type*} [TopologicalSpace E] {f g : E → ℝ}
    {s : E} (hf : ContinuousAt f s) (hg : ContinuousAt g s) (h : f s < g s) :
    ∀ᶠ s' in 𝓝 s, f s' < g s' := by
  filter_upwards [(hg.sub hf).tendsto (lt_mem_nhds (sub_pos.mpr h))] with s' hs'
  change 0 < g s' - f s' at hs'; linarith

section PrivateCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem hasStrictFDerivAt_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {df dg : E →L[ℝ] F} {s : E} (hg : HasStrictFDerivAt g dg s)
    (hfg : ∀ s', f s' = g s') (hd : dg = df) : HasStrictFDerivAt f df s := by
  rwa [funext hfg, ← hd]
private theorem neg_min_zero_hasStrictFDerivAt_and_eq_zero {f : E → ℝ} {df : E →L[ℝ] ℝ} {s : E}
    (hf : HasStrictFDerivAt f df s) (hne : f s ≠ 0) :
    HasStrictFDerivAt (fun s' ↦ -min 0 (f s')) ((if f s < 0 then (-1 : ℝ) else 0) • df) s ∧
      (-min 0 (f s) = 0 → ∀ᶠ s' in 𝓝 s, -min 0 (f s') = 0) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨?_, fun hz ↦ by rw [min_eq_right (le_of_lt hlt)] at hz; linarith⟩
    rw [show (if f s < 0 then (-1 : ℝ) else 0) • df = -df by ext; simp [hlt]]
    refine hf.neg.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_of_continuousAt hf.continuousAt continuousAt_const hlt]
      with _ hs' using by simp [min_eq_right (le_of_lt hs')]
  · have hev : ∀ᶠ s' in 𝓝 s, -min 0 (f s') = 0 := by
      filter_upwards [eventually_lt_of_continuousAt continuousAt_const hf.continuousAt hgt]
        with _ hs' using by simp [min_eq_left (le_of_lt hs')]
    simp only [not_lt_of_gt hgt, ↓reduceIte, zero_smul]
    exact ⟨(hasStrictFDerivAt_const (0 : ℝ) s).congr_of_eventuallyEq (EventuallyEq.symm hev),
      fun _ ↦ hev⟩
private theorem hasStrictFDerivAt_neg_min_zero_le {f : E → ℝ} {df : E →L[ℝ] ℝ} {s : E}
    (hf : HasStrictFDerivAt f df s) (hne : f s ≠ 0) :
    HasStrictFDerivAt (fun s' ↦ -min 0 (f s')) ((if f s ≤ 0 then (-1 : ℝ) else 0) • df) s := by
  rw [show (if f s ≤ 0 then (-1 : ℝ) else 0) = if f s < 0 then (-1 : ℝ) else 0 by
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h, le_of_lt, not_lt_of_gt, not_le_of_gt]]
  exact (neg_min_zero_hasStrictFDerivAt_and_eq_zero hf hne).1
private theorem hasStrictFDerivAt_max_zero {f : E → ℝ} {df : E →L[ℝ] ℝ} {s : E}
    (hf : HasStrictFDerivAt f df s) (hne : f s ≠ 0) :
    HasStrictFDerivAt (fun s' ↦ max 0 (f s')) ((if 0 < f s then (1 : ℝ) else 0) • df) s := by
  have h := (neg_min_zero_hasStrictFDerivAt_and_eq_zero hf.neg (neg_ne_zero.mpr hne)).1
  exact hasStrictFDerivAt_eq h (fun s' ↦ by simp [max_def, min_def]; split_ifs <;> linarith)
    (by ext; by_cases h0 : 0 < f s <;> simp [h0])
private theorem hasStrictFDerivAt_div_real {f g : E → ℝ} {df dg : E →L[ℝ] ℝ} {s : E}
    (hf : HasStrictFDerivAt f df s) (hg : HasStrictFDerivAt g dg s) (hgs : g s ≠ 0) :
    HasStrictFDerivAt (fun s' ↦ f s' / g s')
      ((1 / g s) • df + (-(1 / g s) * (f s / g s)) • dg) s := by
  have hinv : HasStrictFDerivAt (fun s' ↦ (g s')⁻¹) (-(g s ^ 2)⁻¹ • dg) s := by
    convert (hasStrictFDerivAt_inv hgs).comp s hg using 1; ext; simp [mul_comm]
  exact hasStrictFDerivAt_eq (hf.mul hinv) (fun _ ↦ div_eq_mul_inv _ _)
    (by ext; simp; field_simp [hgs]; ring)
private theorem fillRateScalar_hasStrictFDerivAt_and_eq_one {avail need : E → ℝ}
    {dA dN : E →L[ℝ] ℝ} {s : E} (hA : HasStrictFDerivAt avail dA s)
    (hN : HasStrictFDerivAt need dN s) (hpos : 0 < need s) (hne : avail s ≠ need s) :
    HasStrictFDerivAt (fun s' ↦ fillRateScalar (avail s') (need s'))
      ((if 0 < need s ∧ avail s / need s < 1 then (1 / need s) else 0) • dA +
        (if 0 < need s ∧ avail s / need s < 1 then
          -(1 / need s) * (avail s / need s) else 0) • dN) s ∧
    (fillRateScalar (avail s) (need s) = 1 →
      ∀ᶠ s' in 𝓝 s, fillRateScalar (avail s') (need s') = 1) := by
  have hq := hasStrictFDerivAt_div_real hA hN (ne_of_gt hpos)
  have hNhd := eventually_lt_of_continuousAt continuousAt_const hN.continuousAt hpos
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdivLt := (div_lt_one hpos).mpr hlt; simp only [hpos, hdivLt, and_self, ↓reduceIte]
    refine ⟨hq.congr_of_eventuallyEq ?_, fun h1 ↦ ?_⟩
    · filter_upwards [hNhd, eventually_lt_of_continuousAt hq.continuousAt continuousAt_const
        hdivLt] with _ hns' hqs' using by
          rw [fillRateScalar_of_pos _ hns', min_eq_left (le_of_lt hqs')]
    · rw [fillRateScalar_of_pos _ hpos, min_eq_left (le_of_lt hdivLt)] at h1; linarith
  · have hdivGt := (one_lt_div hpos).mpr hgt
    have hev : ∀ᶠ s' in 𝓝 s, fillRateScalar (avail s') (need s') = 1 := by
      filter_upwards [hNhd, eventually_lt_of_continuousAt continuousAt_const hq.continuousAt
        hdivGt] with _ hns' hqs' using by
          rw [fillRateScalar_of_pos _ hns', min_eq_right (le_of_lt hqs')]
    simp only [not_lt_of_gt hdivGt, and_false, ↓reduceIte, zero_smul, add_zero]
    exact ⟨(hasStrictFDerivAt_const (1 : ℝ) s).congr_of_eventuallyEq (EventuallyEq.symm hev),
      fun _ ↦ hev⟩
end PrivateCalculus

section PrivateMatrixHelpers
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (iInit : Fin n → ℝ)
  (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
local notation "simRun" => tensorizedSimRun A iInit dOut leadTime h p
local notation "ipaAt" => ipaRun A iInit dOut leadTime h p

private theorem hasStrictFDerivAt_coord (s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasStrictFDerivAt (fun s' : EuclideanSpace ℝ (Fin n) ↦ s' i)
      (rowToCLM ((1 : Matrix (Fin n) (Fin n) ℝ) i)) s := hasStrictFDerivAt_eq
  (PiLp.hasStrictFDerivAt_apply 2 s i) (fun _ ↦ rfl) (by ext; simp [Matrix.one_apply])
private theorem hasStrictFDerivAt_vecMul_transpose (M J : Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {s : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ j, HasStrictFDerivAt (fun s' ↦ x s' j) (rowToCLM (J j)) s) (i : Fin n) :
    HasStrictFDerivAt (fun s' ↦ (x s' ᵥ* Mᵀ) i) (rowToCLM ((M * J) i)) s := hasStrictFDerivAt_eq
  (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hx j).const_mul (M i j))
  (fun _ ↦ by simp [Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm])
  (rowToCLM_mul_row M J i).symm
private theorem minUpstreamFillRate_eq_of_unique_min (r : Fin n → ℝ) {i jStar : Fin n}
    (hjStar : jStar ∈ upstreamItems A i)
    (hmin : ∀ j ∈ upstreamItems A i, j ≠ jStar → r jStar < r j) :
    minUpstreamFillRate A r i = r jStar := by
  rw [minUpstreamFillRate_of_nonempty A r ⟨jStar, hjStar⟩]
  refine le_antisymm (Finset.inf'_le r hjStar) (Finset.le_inf' ⟨jStar, hjStar⟩ _ fun j hj ↦ ?_)
  rcases eq_or_ne j jStar with rfl | hjj; · exact le_rfl
  exact le_of_lt (hmin j hj hjj)
private theorem hasStrictFDerivAt_minUpstreamFillRate_of_unique
    {r : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {dr : Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n)} {i jStar : Fin n}
    (hr : ∀ j, HasStrictFDerivAt (fun s' ↦ r s' j) (rowToCLM (dr j)) s)
    (hjStar : jStar ∈ upstreamItems A i)
    (hmin : ∀ j ∈ upstreamItems A i, j ≠ jStar → r s jStar < r s j) :
    HasStrictFDerivAt (fun s' ↦ minUpstreamFillRate A (r s') i)
      (rowToCLM (minFillIndicatorVec A (r s) i ᵥ* dr)) s := by
  classical have hk := minUpstreamFillRate_eq_of_unique_min A (r s) hjStar hmin
  rw [show minFillIndicatorVec A (r s) i ᵥ* dr = dr jStar by
    ext m; simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_eq_single jStar]
    · simp [minFillIndicatorVec_apply, hk, (mem_upstreamItems_iff A i jStar).mp hjStar]
    · intro j _ hne; rw [minFillIndicatorVec_apply]; by_cases hAj : A j i = 0; · simp [hAj]
      simp [ne_of_gt (hk ▸ hmin j ((mem_upstreamItems_iff A i j).mpr hAj) hne)]
    · intro habs; exact False.elim (habs (Finset.mem_univ jStar))]
  have hevAll : ∀ᶠ s' in 𝓝 s, ∀ j ∈ (upstreamItems A i).erase jStar, r s' jStar < r s' j := by
    rw [Finset.eventually_all]; intro j hj; exact eventually_lt_of_continuousAt
      (hr jStar).continuousAt (hr j).continuousAt
      (hmin j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  refine (hr jStar).congr_of_eventuallyEq ?_
  filter_upwards [hevAll] with s' hs' using (minUpstreamFillRate_eq_of_unique_min A (r s') hjStar
    fun j hj hjNe ↦ hs' j (Finset.mem_erase.mpr ⟨hjNe, hj⟩)).symm
private theorem isRawMaterial_of_not_nonempty_upstream {A : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (h : ¬ (upstreamItems A i).Nonempty) : IsRawMaterial A i := by
  rw [upstreamItems_nonempty_iff, isProductionItem_iff, not_exists] at h
  exact (isRawMaterial_iff A i).mpr fun j ↦ not_not.mp (h j)
private theorem iterOrderVec_nonneg (ip dOutVec s : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    0 ≤ iterOrderVec A ip dOutVec s k i := by cases k <;> simp [Left.nonneg_neg_iff]
private theorem fillRateScalar_le_one (avail need : ℝ) : fillRateScalar avail need ≤ 1 := by
  by_cases h : need ≤ 0; · rw [fillRateScalar_of_nonpos _ h]
  push Not at h; rw [fillRateScalar_of_pos _ h]; exact min_le_right _ _
private theorem sim_ord_and_ob_nonneg (s : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (∀ i, 0 ≤ (simRun s t).ord i) ∧ (∀ i, 0 ≤ (simRun s t).ordBacklog i) := by
  induction t with
  | zero => simp
  | succ t ih =>
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · simp only [tensorizedSimRun_succ, tensorizedSimStep_def]
        exact iterOrderVec_nonneg A _ _ _ _ i
      · simp only [tensorizedSimRun_succ, tensorizedSimStep_def, Pi.sub_apply, Pi.add_apply]
        have hOrd := iterOrderVec_nonneg A
          ((simRun s t).ip + (simRun s t).ord - ((simRun s t).ord ᵥ* Aᵀ) - effDemand dOut t)
          (dOut (t + 1)) s.ofLp (bomLayerCount A - 1) i
        by_cases hne : (upstreamItems A i).Nonempty
        · rw [Nat.add_sub_cancel, prodQtyVec_of_isProductionItem A _ _ _
            ((upstreamItems_nonempty_iff A i).mp hne), minUpstreamFillRate_of_nonempty A _ hne]
          obtain ⟨j₀, hj₀⟩ := hne; refine sub_nonneg.mpr (mul_le_of_le_one_left
            (add_nonneg hOrd (ih.2 i)) ((Finset.inf'_le _ hj₀).trans ?_))
          rw [fillRateVec_apply]; exact fillRateScalar_le_one _ _
        · rw [Nat.add_sub_cancel, prodQtyVec_of_isRawMaterial A _ _ _
            (isRawMaterial_of_not_nonempty_upstream hne), sub_zero]
          exact add_nonneg hOrd (ih.2 i)
private theorem iterOrderVec_hasStrictFDerivAt_and_local_zero
    {ip : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {dOutVec : Fin n → ℝ}
    {dIP : Matrix (Fin n) (Fin n) ℝ} {s : EuclideanSpace ℝ (Fin n)}
    (hip : ∀ i, HasStrictFDerivAt (fun s' ↦ ip s' i) (rowToCLM (dIP i)) s)
    (hk0 : ∀ i, ip s i - dOutVec i - s i ≠ 0) (hkk : ∀ r < bomLayerCount A - 1, ∀ i,
      ip s i - dOutVec i - (iterOrderVec A (ip s) dOutVec s.ofLp r ᵥ* Aᵀ) i - s i ≠ 0) :
    ∀ k ≤ bomLayerCount A - 1,
      (∀ i, HasStrictFDerivAt (fun s' ↦ iterOrderVec A (ip s') dOutVec s'.ofLp k i)
        (rowToCLM (iterOrderJacobian A (ip s) dOutVec s.ofLp dIP k i)) s) ∧
      (∀ i, iterOrderVec A (ip s) dOutVec s.ofLp k i = 0 →
        ∀ᶠ s' in 𝓝 s, iterOrderVec A (ip s') dOutVec s'.ofLp k i = 0) := by
  intro k hk; induction k with
  | zero =>
      have hstep (i : Fin n) := neg_min_zero_hasStrictFDerivAt_and_eq_zero
        ((((hip i).sub_const (dOutVec i)).sub (hasStrictFDerivAt_coord s i)).congr_fderiv
          (rowToCLM_sub (dIP i) ((1 : Matrix _ _ ℝ) i)).symm) (hk0 i)
      refine ⟨fun i ↦ ?_, fun i hz ↦ ?_⟩
      · simp only [iterOrderVec_zero, initialOrderVec_apply, iterOrderJacobian_zero]
        exact (hstep i).1.congr_fderiv (by
          rw [rowToCLM_mul_of_offDiag_zero _ _ i (fun _ h ↦ diagNegIndLtZero_apply_of_ne _ h),
            diagNegIndLtZero_apply_same]; rfl)
      · simp only [iterOrderVec_zero, initialOrderVec_apply] at hz ⊢; exact (hstep i).2 hz
  | succ k ih =>
      have hklt := Nat.lt_of_succ_le hk; rcases ih (Nat.le_of_lt hklt) with ⟨ihDiff, _⟩
      set Jk := iterOrderJacobian A (ip s) dOutVec s.ofLp dIP k
      have hstep (i : Fin n) := neg_min_zero_hasStrictFDerivAt_and_eq_zero
        (((((hip i).sub_const (dOutVec i)).sub (hasStrictFDerivAt_vecMul_transpose A Jk ihDiff
          i)).sub (hasStrictFDerivAt_coord s i)).congr_fderiv (by
            change rowToCLM (dIP i) - rowToCLM ((A * Jk) i) - rowToCLM ((1 : Matrix _ _ ℝ) i) =
              rowToCLM ((dIP - A * Jk - 1) i); rw [← rowToCLM_sub, ← rowToCLM_sub]; rfl))
        (hkk k hklt i)
      refine ⟨fun i ↦ ?_, fun i hz ↦ ?_⟩
      · simp only [iterOrderVec_succ, baseStockOrderMap_apply, iterOrderJacobian_succ]
        exact (hstep i).1.congr_fderiv (by
          rw [rowToCLM_mul_of_offDiag_zero _ _ i (fun _ h ↦ diagNegIndLtZero_apply_of_ne _ h),
            diagNegIndLtZero_apply_same]; rfl)
      · simp only [iterOrderVec_succ, baseStockOrderMap_apply] at hz ⊢; exact (hstep i).2 hz

private structure IPAPeriodInvariant (sim : EuclideanSpace ℝ (Fin n) → PeriodVariables n)
    (ipa : IPAVariables n) (s : EuclideanSpace ℝ (Fin n)) : Prop where
  dIP : ∀ i, HasStrictFDerivAt (fun s' ↦ (sim s').ip i) (rowToCLM (ipa.dIP i)) s
  dI : ∀ i, HasStrictFDerivAt (fun s' ↦ (sim s').inv i) (rowToCLM (ipa.dI i)) s
  dO : ∀ i, HasStrictFDerivAt (fun s' ↦ (sim s').ord i) (rowToCLM (ipa.dO i)) s
  dBOut : ∀ i, HasStrictFDerivAt (fun s' ↦ (sim s').bOut i) (rowToCLM (ipa.dBOut i)) s
  dOB : ∀ i, HasStrictFDerivAt (fun s' ↦ (sim s').ordBacklog i) (rowToCLM (ipa.dOB i)) s
  dM : ∀ i, HasStrictFDerivAt (fun s' ↦ (sim s').prod i) (rowToCLM (ipa.dM i)) s
  dP : ∀ τ i, HasStrictFDerivAt (fun s' ↦ (sim s').arrivals τ i) (rowToCLM (ipa.dP τ i)) s
  dCSum : HasStrictFDerivAt (fun s' ↦ (sim s').cumCost) (rowToCLM ipa.dCSum) s
  obLocalZero : ∀ i, (sim s).ordBacklog i = 0 → ∀ᶠ s' in 𝓝 s, (sim s').ordBacklog i = 0

private theorem ipaPeriodInvariant_of_le (hA : ∀ i j, 0 ≤ A i j) {T : ℕ}
    {s : EuclideanSpace ℝ (Fin n)}
    (hND : IsNonDegenerateSamplePath A iInit dOut leadTime h p T s) :
    ∀ t ≤ T, IPAPeriodInvariant (fun s' ↦ simRun s' t) (ipaAt s t) s := by
  intro t htT; induction t with
  | zero =>
      have hz (i : Fin n) : rowToCLM ((0 : Matrix (Fin n) (Fin n) ℝ) i) = 0 := rowToCLM_zero n
      have hc (c : ℝ) : HasStrictFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ c)
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) s := hasStrictFDerivAt_const c s
      exact ⟨fun i ↦ by simpa [hz] using hc (iInit i), fun i ↦ by simpa [hz] using hc (iInit i),
        fun _ ↦ by simpa [hz] using hc 0, fun _ ↦ by simpa [hz] using hc 0,
        fun _ ↦ by simpa [hz] using hc 0,
        fun i ↦ by simpa [hz] using hc ((initPeriodVariables iInit).prod i),
        fun _ _ ↦ by simpa [hz] using hc 0, by simpa [rowToCLM_zero n] using hc 0,
        fun _ _ ↦ Eventually.of_forall fun _ ↦ by simp⟩
  | succ t ih =>
      have ihT := ih (Nat.le_of_succ_le htT); have hNDu := hND (t + 1) (Nat.succ_pos t) htT
      dsimp only [Nat.add_sub_cancel] at hNDu
      rcases hNDu with ⟨hND_ip0, hND_ipk, hND_iTemp, hND_fill, hND_min⟩
      let prevSim := simRun s t; let curSim := simRun s (t + 1); let prevIPA := ipaAt s t
      let dIP_u := prevIPA.dIP + prevIPA.dO - A * prevIPA.dO
      have hdIP (i : Fin n) : HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).ip i)
          (rowToCLM (dIP_u i)) s := hasStrictFDerivAt_eq ((((ihT.dIP i).add (ihT.dO i)).sub
        (hasStrictFDerivAt_vecMul_transpose A prevIPA.dO ihT.dO i)).sub_const
          (effDemand dOut t i)) (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def])
        (by change _ = rowToCLM (dIP_u i); rw [← rowToCLM_add, ← rowToCLM_sub]; rfl)
      have hOrdB := iterOrderVec_hasStrictFDerivAt_and_local_zero A hdIP hND_ip0 hND_ipk
        (bomLayerCount A - 1) le_rfl
      let dO_u := iterOrderJacobian A curSim.ip (dOut (t + 1)) s.ofLp dIP_u (bomLayerCount A - 1)
      have hOrdEq (s') (i) : (simRun s' (t + 1)).ord i = iterOrderVec A (simRun s' (t + 1)).ip
          (dOut (t + 1)) s'.ofLp (bomLayerCount A - 1) i := by
        simp [tensorizedSimRun_succ, tensorizedSimStep_def]
      have hdO (i : Fin n) := (by simpa only [← hOrdEq] using hOrdB.1 i :
        HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).ord i) (rowToCLM (dO_u i)) s)
      have hOrdZero (i : Fin n) (hz : curSim.ord i = 0) :
          ∀ᶠ s' in 𝓝 s, (simRun s' (t + 1)).ord i = 0 := by
        simpa only [← hOrdEq] using hOrdB.2 i (by simpa only [← hOrdEq] using hz)
      let dITemp_u := prevIPA.dI + prevIPA.dP (t + 1) - prevIPA.dBOut
      have hdITemp (i : Fin n) : HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).iTemp i)
          (rowToCLM (dITemp_u i)) s := hasStrictFDerivAt_eq
        ((((ihT.dI i).add (ihT.dP (t + 1) i)).sub (ihT.dBOut i)).sub_const (dOut (t + 1) i))
        (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def])
        (by change _ = rowToCLM (dITemp_u i); rw [← rowToCLM_add, ← rowToCLM_sub]; rfl)
      let dI0_u := diagIndGtZero curSim.iTemp * dITemp_u
      have hdI0 (i : Fin n) : HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).i0 i)
          (rowToCLM (dI0_u i)) s := hasStrictFDerivAt_eq
        (hasStrictFDerivAt_max_zero (hdITemp i) (hND_iTemp i))
        (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def]) (by
          rw [rowToCLM_mul_of_offDiag_zero _ _ i (fun _ h ↦ diagIndGtZero_apply_of_ne _ h),
            diagIndGtZero_apply_same])
      let dBOut_u := diagNegIndLeZero curSim.iTemp * dITemp_u
      have hdBOut (i : Fin n) : HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).bOut i)
          (rowToCLM (dBOut_u i)) s := hasStrictFDerivAt_eq
        (hasStrictFDerivAt_neg_min_zero_le (hdITemp i) (hND_iTemp i))
        (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def]) (by
          rw [rowToCLM_mul_of_offDiag_zero _ _ i (fun _ h ↦ diagNegIndLeZero_apply_of_ne _ h),
            diagNegIndLeZero_apply_same])
      let dINeed_u := A * (dO_u + prevIPA.dOB)
      have hdOrdPlusOB (j : Fin n) :=
        ((hdO j).add (ihT.dOB j)).congr_fderiv (rowToCLM_add (dO_u j) (prevIPA.dOB j)).symm
      have hINeedEq (s') (j) : (simRun s' (t + 1)).iNeed j =
          ∑ l, ((simRun s' (t + 1)).ord l + (simRun s' t).ordBacklog l) * A j l := by
        simp [tensorizedSimRun_succ, tensorizedSimStep_def, Matrix.vecMul, dotProduct]
      have hdINeed (j : Fin n) : HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).iNeed j)
          (rowToCLM (dINeed_u j)) s := hasStrictFDerivAt_eq
        (hasStrictFDerivAt_vecMul_transpose A (dO_u + prevIPA.dOB) hdOrdPlusOB j)
        (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def]; rfl) rfl
      have hInvPrev := sim_ord_and_ob_nonneg A iInit dOut leadTime h p s t
      have hInvCur := sim_ord_and_ob_nonneg A iInit dOut leadTime h p s (t + 1)
      have hTotZero (i : Fin n) (htot0 : curSim.ord i + prevSim.ordBacklog i = 0) :=
        (⟨hOrdZero i (by linarith [hInvCur.1 i, hInvPrev.2 i]),
          ihT.obLocalZero i (by linarith [hInvCur.1 i, hInvPrev.2 i])⟩ :
            (∀ᶠ s' in 𝓝 s, (simRun s' (t + 1)).ord i = 0) ∧
              (∀ᶠ s' in 𝓝 s, (simRun s' t).ordBacklog i = 0))
      let dr_u := diagFillDerivI0 curSim.i0 curSim.iNeed * dI0_u +
        diagFillDerivINeed curSim.i0 curSim.iNeed * dINeed_u
      have hFillEq (s') (j) : (simRun s' (t + 1)).fill j =
          fillRateScalar ((simRun s' (t + 1)).i0 j) ((simRun s' (t + 1)).iNeed j) := by
        simp [tensorizedSimRun_succ, tensorizedSimStep_def]
      have hdr (j : Fin n) : HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).fill j)
          (rowToCLM (dr_u j)) s := by
        rw [funext fun s' ↦ hFillEq s' j, show rowToCLM (dr_u j) =
            diagFillDerivI0 curSim.i0 curSim.iNeed j j • rowToCLM (dI0_u j) +
              diagFillDerivINeed curSim.i0 curSim.iNeed j j • rowToCLM (dINeed_u j) by
          change rowToCLM ((diagFillDerivI0 curSim.i0 curSim.iNeed * dI0_u) j +
            (diagFillDerivINeed curSim.i0 curSim.iNeed * dINeed_u) j) = _; rw [rowToCLM_add,
            rowToCLM_mul_of_offDiag_zero _ _ j (fun _ h ↦ diagFillDerivI0_apply_of_ne _ _ h),
            rowToCLM_mul_of_offDiag_zero _ _ j (fun _ h ↦ diagFillDerivINeed_apply_of_ne _ _ h)]]
        have hNN : 0 ≤ curSim.iNeed j := (hINeedEq s j).symm ▸ Finset.sum_nonneg fun l _ ↦
          mul_nonneg (add_nonneg (hInvCur.1 l) (hInvPrev.2 l)) (hA j l)
        rcases eq_or_lt_of_le hNN with hZeroNeed | hPosNeed
        · have hallZero := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
            mul_nonneg (add_nonneg (hInvCur.1 l) (hInvPrev.2 l)) (hA j l)).mp
            (by linarith [hINeedEq s j])
          have hevTerms : ∀ᶠ s' in 𝓝 s, ∀ l ∈ (Finset.univ : Finset (Fin n)),
              ((simRun s' (t + 1)).ord l + (simRun s' t).ordBacklog l) * A j l = 0 := by
            rw [Finset.eventually_all]; intro l hl
            rcases mul_eq_zero.mp (hallZero l hl) with hsumL | hAjl
            · filter_upwards [(hTotZero l hsumL).1, (hTotZero l hsumL).2] with _ a b
              rw [a, b]; ring
            · exact Eventually.of_forall fun _ ↦ by simp [hAjl]
          simp only [diagFillDerivI0_apply_same, diagFillDerivINeed_apply_same,
            show ¬ (0 < curSim.iNeed j) by linarith, false_and, ↓reduceIte, zero_smul, add_zero]
          refine (hasStrictFDerivAt_const (1 : ℝ) s).congr_of_eventuallyEq ?_
          filter_upwards [hevTerms] with s' hs' using
            (fillRateScalar_of_nonpos _ (by rw [hINeedEq s' j, Finset.sum_eq_zero hs'])).symm
        · exact (fillRateScalar_hasStrictFDerivAt_and_eq_one (hdI0 j) (hdINeed j) hPosNeed
            (hND_fill j hPosNeed)).1.congr_fderiv
            (by rw [diagFillDerivI0_apply_same, diagFillDerivINeed_apply_same])
      let dM_u : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i m ↦ by
        classical exact if (upstreamItems A i).Nonempty then
          (curSim.ord i + prevSim.ordBacklog i) *
            (minFillIndicatorVec A curSim.fill i ᵥ* dr_u) m +
            minUpstreamFillRate A curSim.fill i * (dO_u i m + prevIPA.dOB i m) else 0
      have hProdEq (s') (i) : (simRun s' (t + 1)).prod i = prodQtyVec A (simRun s' (t + 1)).fill
          (simRun s' (t + 1)).ord (simRun s' t).ordBacklog i := by
        simp [tensorizedSimRun_succ, tensorizedSimStep_def]
      have hOBEq (s') (i) : (simRun s' (t + 1)).ordBacklog i = (simRun s' (t + 1)).ord i +
          (simRun s' t).ordBacklog i - (simRun s' (t + 1)).prod i := by
        simp [tensorizedSimRun_succ, tensorizedSimStep_def]
      have hdM_ob (i : Fin n) :
          HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).prod i) (rowToCLM (dM_u i)) s ∧
          (curSim.ordBacklog i = 0 → ∀ᶠ s' in 𝓝 s, (simRun s' (t + 1)).ordBacklog i = 0) := by
        classical by_cases hne : (upstreamItems A i).Nonempty
        · have hprodI := (upstreamItems_nonempty_iff A i).mp hne
          have hrow : dM_u i = (curSim.ord i + prevSim.ordBacklog i) •
              (minFillIndicatorVec A curSim.fill i ᵥ* dr_u) +
              minUpstreamFillRate A curSim.fill i • (dO_u i + prevIPA.dOB i) := by
            ext m; change (if (upstreamItems A i).Nonempty then _ else 0) = _; simp [hne, mul_add]
          rcases eq_or_lt_of_le (add_nonneg (hInvCur.1 i) (hInvPrev.2 i)) with htot0 | htotPos
          · rcases hTotZero i htot0.symm with ⟨hzO, hzOB⟩
            have hdO0 := (hdO i).hasFDerivAt.unique
              ((hasFDerivAt_const (0 : ℝ) s).congr_of_eventuallyEq hzO)
            have hdOB0 := (ihT.dOB i).hasFDerivAt.unique
              ((hasFDerivAt_const (0 : ℝ) s).congr_of_eventuallyEq hzOB)
            refine ⟨?_, fun _ ↦ ?_⟩
            · rw [hrow, ← htot0, zero_smul, zero_add, rowToCLM_smul, rowToCLM_add, hdO0, hdOB0,
                add_zero, smul_zero]
              refine (hasStrictFDerivAt_const (0 : ℝ) s).congr_of_eventuallyEq ?_
              filter_upwards [hzO, hzOB] with s' hsO hsOB
              rw [hProdEq s' i, prodQtyVec_of_isProductionItem A _ _ _ hprodI, hsO, hsOB]; ring
            · filter_upwards [hzO, hzOB] with s' hsO hsOB
              rw [hOBEq s' i, hProdEq s' i, prodQtyVec_of_isProductionItem A _ _ _ hprodI, hsO,
                hsOB]; ring
          · obtain ⟨jStar, hjStar, hminJ⟩ := hND_min i hprodI htotPos
            refine ⟨hasStrictFDerivAt_eq ((hasStrictFDerivAt_minUpstreamFillRate_of_unique A hdr
              hjStar hminJ).mul (hdOrdPlusOB i))
              (fun _ ↦ by rw [hProdEq, prodQtyVec_of_isProductionItem A _ _ _ hprodI]; rfl)
              (by rw [hrow, rowToCLM_add, rowToCLM_add, rowToCLM_smul, rowToCLM_smul,
                    rowToCLM_add, add_comm]; rfl), fun hobZero ↦ ?_⟩
            have hkOne : minUpstreamFillRate A curSim.fill i = 1 := by
              have hfac : curSim.ordBacklog i = (1 - minUpstreamFillRate A curSim.fill i) *
                  (curSim.ord i + prevSim.ordBacklog i) := by
                rw [hOBEq s i, hProdEq s i, prodQtyVec_of_isProductionItem A _ _ _ hprodI]; ring
              rcases mul_eq_zero.mp (hfac ▸ hobZero) with h1k | htot0 <;> linarith
            have hevAll : ∀ᶠ s' in 𝓝 s, ∀ j ∈ upstreamItems A i,
                (simRun s' (t + 1)).fill j = 1 := by
              rw [Finset.eventually_all]; intro j hj
              have hNeedPos : 0 < curSim.iNeed j := by
                rw [hINeedEq s j]; exact lt_of_lt_of_le (mul_pos htotPos (lt_of_le_of_ne (hA j i)
                  (Ne.symm ((mem_upstreamItems_iff A i j).mp hj)))) (Finset.single_le_sum
                    (fun l _ ↦ mul_nonneg (add_nonneg (hInvCur.1 l) (hInvPrev.2 l)) (hA j l))
                    (Finset.mem_univ i))
              have hFillJOne : curSim.fill j = 1 := le_antisymm
                (by rw [hFillEq s j]; exact fillRateScalar_le_one _ _)
                (by rw [← hkOne, minUpstreamFillRate_of_nonempty A curSim.fill hne]
                    exact Finset.inf'_le curSim.fill hj)
              filter_upwards [(fillRateScalar_hasStrictFDerivAt_and_eq_one (hdI0 j) (hdINeed j)
                hNeedPos (hND_fill j hNeedPos)).2 (by rwa [← hFillEq s j])] with s' hs'
              rwa [hFillEq s' j]
            filter_upwards [hevAll] with s' hs'; obtain ⟨j₀, hj₀⟩ := hne
            have hkOneS' : minUpstreamFillRate A (simRun s' (t + 1)).fill i = 1 := by
              rw [minUpstreamFillRate_of_nonempty A _ ⟨j₀, hj₀⟩]
              exact le_antisymm ((Finset.inf'_le _ hj₀).trans (by rw [hs' j₀ hj₀]))
                (Finset.le_inf' ⟨j₀, hj₀⟩ _ fun j hj ↦ by rw [hs' j hj])
            rw [hOBEq s' i, hProdEq s' i, prodQtyVec_of_isProductionItem A _ _ _ hprodI,
              hkOneS']; ring
        · have hrawI := isRawMaterial_of_not_nonempty_upstream hne
          refine ⟨hasStrictFDerivAt_eq (hasStrictFDerivAt_const (0 : ℝ) s)
            (fun _ ↦ by rw [hProdEq, prodQtyVec_of_isRawMaterial A _ _ _ hrawI])
            (by rw [show dM_u i = 0 by
              ext; change (if (upstreamItems A i).Nonempty then _ else 0) = 0; simp [hne],
              rowToCLM_zero]), fun hobZero ↦ ?_⟩
          have htot0 : curSim.ord i + prevSim.ordBacklog i = 0 := by
            linarith [hobZero, hOBEq s i, hProdEq s i,
              prodQtyVec_of_isRawMaterial A curSim.fill curSim.ord prevSim.ordBacklog hrawI]
          filter_upwards [(hTotZero i htot0).1, (hTotZero i htot0).2] with s' hsO hsOB
          rw [hOBEq s' i, hProdEq s' i, prodQtyVec_of_isRawMaterial A _ _ _ hrawI, hsO, hsOB]
          ring
      let dShip_u : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i m ↦ by
        classical exact if (upstreamItems A i).Nonempty then dM_u i m else dO_u i m
      have hdShip (i : Fin n) : HasStrictFDerivAt
          (fun s' ↦ shippedQtyVec A (simRun s' (t + 1)).ord (simRun s' (t + 1)).prod i)
          (rowToCLM (dShip_u i)) s := by
        classical by_cases hne : (upstreamItems A i).Nonempty
        · exact hasStrictFDerivAt_eq (hdM_ob i).1 (fun _ ↦ shippedQtyVec_of_isProductionItem A _ _
            ((upstreamItems_nonempty_iff A i).mp hne)) (by
              congr 1; ext; change _ = if (upstreamItems A i).Nonempty then _ else _; simp [hne])
        · exact hasStrictFDerivAt_eq (hdO i) (fun _ ↦ shippedQtyVec_of_isRawMaterial A _ _
            (isRawMaterial_of_not_nonempty_upstream hne)) (by
              congr 1; ext; change _ = if (upstreamItems A i).Nonempty then _ else _; simp [hne])
      let nextDP_u := fun τ ↦ prevIPA.dP τ +
        Matrix.of fun i m ↦ if τ = t + 1 + leadTime (t + 1) i then dShip_u i m else 0
      have hdP (τ : ℕ) (i : Fin n) : HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).arrivals τ i)
          (rowToCLM (nextDP_u τ i)) s := by
        by_cases hτ : τ = t + 1 + leadTime (t + 1) i
        · exact hasStrictFDerivAt_eq ((ihT.dP τ i).add (hdShip i))
            (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def, hτ])
            (by rw [← rowToCLM_add]; congr 1; ext; simp [nextDP_u, prevIPA, hτ])
        · exact hasStrictFDerivAt_eq (ihT.dP τ i)
            (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def, hτ])
            (by congr 1; ext; simp [nextDP_u, prevIPA, hτ])
      let dI_u := dI0_u - A * dM_u
      have hdI (i : Fin n) : HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).inv i)
          (rowToCLM (dI_u i)) s := hasStrictFDerivAt_eq
        ((hdI0 i).sub (hasStrictFDerivAt_vecMul_transpose A dM_u (fun j ↦ (hdM_ob j).1) i))
        (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def])
        (rowToCLM_sub (dI0_u i) ((A * dM_u) i)).symm
      let dOB_u := dO_u + prevIPA.dOB - dM_u
      have hdOB (i : Fin n) : HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).ordBacklog i)
          (rowToCLM (dOB_u i)) s := hasStrictFDerivAt_eq ((hdOrdPlusOB i).sub (hdM_ob i).1)
        (fun s' ↦ hOBEq s' i) (rowToCLM_sub ((dO_u + prevIPA.dOB) i) (dM_u i)).symm
      have hdC : HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).periodCost)
          (rowToCLM (h ᵥ* dI_u + p ᵥ* dBOut_u)) s := hasStrictFDerivAt_eq
        (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
          ((hdI i).const_mul (h i)).add ((hdBOut i).const_mul (p i)))
        (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def])
        (by rw [Finset.sum_add_distrib, ← rowToCLM_vecMul, ← rowToCLM_vecMul, ← rowToCLM_add])
      have hdCSum : HasStrictFDerivAt (fun s' ↦ (simRun s' (t + 1)).cumCost)
          (rowToCLM (prevIPA.dCSum + (h ᵥ* dI_u + p ᵥ* dBOut_u))) s :=
        hasStrictFDerivAt_eq (ihT.dCSum.add hdC)
          (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def])
          (rowToCLM_add prevIPA.dCSum (h ᵥ* dI_u + p ᵥ* dBOut_u)).symm
      rw [ipaRun_succ, ipaStep_def]
      exact ⟨hdIP, hdI, hdO, hdBOut, hdOB, fun i ↦ (hdM_ob i).1, hdP, hdCSum,
        fun i ↦ (hdM_ob i).2⟩

end PrivateMatrixHelpers
end PrivateHelpers

/-- Exact strict Fréchet derivative of `cumulativeCost` computed by `ipaGradient` (`alg:IPA`). -/
theorem hasStrictFDerivAt_cumulativeCost_ipaGradient {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) {s : EuclideanSpace ℝ (Fin n)}
    (hND : IsNonDegenerateSamplePath A iInit dOut leadTime h p T s) :
    HasStrictFDerivAt (cumulativeCost A iInit dOut leadTime h p T)
      (innerSL ℝ (WithLp.toLp 2 (ipaGradient A iInit dOut leadTime h p T s))) s :=
  hasStrictFDerivAt_eq
    (ipaPeriodInvariant_of_le A iInit dOut leadTime h p hA hND T le_rfl).dCSum
    (fun s' ↦ cumulativeCost_def A iInit dOut leadTime h p T s')
    (by rw [ipaGradient_def, rowToCLM_def])
/-- Exact Fréchet derivative of `cumulativeCost` via `ipaGradient` (`main.tex:461-501`). -/
theorem hasFDerivAt_cumulativeCost_ipaGradient {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) {s : EuclideanSpace ℝ (Fin n)}
    (hND : IsNonDegenerateSamplePath A iInit dOut leadTime h p T s) :
    HasFDerivAt (cumulativeCost A iInit dOut leadTime h p T)
      (innerSL ℝ (WithLp.toLp 2 (ipaGradient A iInit dOut leadTime h p T s))) s :=
  (hasStrictFDerivAt_cumulativeCost_ipaGradient hA iInit dOut leadTime h p T hND).hasFDerivAt
/-- Exact Euclidean gradient (`HasGradientAt`) of `cumulativeCost` via `ipaGradient`. -/
theorem hasGradientAt_cumulativeCost_ipaGradient {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) {s : EuclideanSpace ℝ (Fin n)}
    (hND : IsNonDegenerateSamplePath A iInit dOut leadTime h p T s) :
    HasGradientAt (cumulativeCost A iInit dOut leadTime h p T)
      (WithLp.toLp 2 (ipaGradient A iInit dOut leadTime h p T s)) s :=
  hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_cumulativeCost_ipaGradient hA iInit dOut leadTime h p T hND)
/-- Identity between `gradient (cumulativeCost ...)` and `WithLp.toLp 2 (ipaGradient ...)`. -/
theorem gradient_cumulativeCost_eq_ipaGradient {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
    (h p : Fin n → ℝ) (T : ℕ) {s : EuclideanSpace ℝ (Fin n)}
    (hND : IsNonDegenerateSamplePath A iInit dOut leadTime h p T s) :
    gradient (cumulativeCost A iInit dOut leadTime h p T) s =
      WithLp.toLp 2 (ipaGradient A iInit dOut leadTime h p T s) :=
  (hasGradientAt_cumulativeCost_ipaGradient hA iInit dOut leadTime h p T hND).gradient
/-- Local Lipschitz continuity of `cumulativeCost` near any non-degenerate vector `s`. -/
theorem exists_lipschitzOnWith_cumulativeCost_of_isNonDegenerate {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) (iInit : Fin n → ℝ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ) (T : ℕ)
    {s : EuclideanSpace ℝ (Fin n)}
    (hND : IsNonDegenerateSamplePath A iInit dOut leadTime h p T s) :
    ∃ K : NNReal, ∃ U ∈ 𝓝 s, LipschitzOnWith K (cumulativeCost A iInit dOut leadTime h p T) U :=
  (hasStrictFDerivAt_cumulativeCost_ipaGradient hA iInit dOut leadTime h p T
    hND).exists_lipschitzOnWith
/-- Global Lipschitz modulus for `T`-period raw-material inventory systems (`A = 0`). -/
noncomputable def rawMaterialLipConst {n : ℕ} (h p : Fin n → ℝ) (T : ℕ) : NNReal :=
  (T : NNReal) * (4 : NNReal) ^ T * ∑ i : Fin n, (Real.nnabs (h i) + Real.nnabs (p i))
theorem rawMaterialLipConst_def {n : ℕ} (h p : Fin n → ℝ) (T : ℕ) : rawMaterialLipConst h p T =
    (T : NNReal) * (4 : NNReal) ^ T * ∑ i, (Real.nnabs (h i) + Real.nnabs (p i)) := by rfl

section PrivateLipschitz
variable {n : ℕ} (iInit : Fin n → ℝ) (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ)
  (h p : Fin n → ℝ)
local notation "sim0" => tensorizedSimRun (0 : Matrix (Fin n) (Fin n) ℝ) iInit dOut leadTime h p

private theorem lipschitzWith_eq {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {K K' : NNReal} {f g : E → F} (hg : LipschitzWith K g) (hfg : ∀ x, f x = g x) (hK : K ≤ K') :
    LipschitzWith K' f := by rw [funext hfg]; exact hg.weaken hK
private theorem lipschitzWith_sum_finset {E ι : Type*} [PseudoEMetricSpace E] (S : Finset ι)
    {K : ι → NNReal} {f : ι → E → ℝ} (hf : ∀ i ∈ S, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i ∈ S, K i) (fun x ↦ ∑ i ∈ S, f i x) := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem lipschitzWith_const_mul_real {E : Type*} [PseudoMetricSpace E] (c : ℝ)
    {K : NNReal} {f : E → ℝ} (hf : LipschitzWith K f) :
    LipschitzWith (Real.nnabs c * K) (fun x ↦ c * f x) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq, NNReal.coe_mul, Real.coe_nnabs,
      mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (abs_nonneg c)
private theorem raw_material_state_lipschitz (t : ℕ) :
    let K : NNReal := (4 : NNReal) ^ t
    (∀ i, LipschitzWith K fun s ↦ (sim0 s t).ip i) ∧
    (∀ i, LipschitzWith K fun s ↦ (sim0 s t).ord i) ∧
    (∀ i, LipschitzWith K fun s ↦ (sim0 s t).inv i) ∧
    (∀ i, LipschitzWith K fun s ↦ (sim0 s t).bOut i) ∧
    (∀ τ i, LipschitzWith K fun s ↦ (sim0 s t).arrivals τ i) ∧
    LipschitzWith (rawMaterialLipConst h p t) (fun s ↦ (sim0 s t).cumCost) := by
  induction t with
  | zero =>
      have h0 (c : ℝ) : LipschitzWith 1 (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
        (LipschitzWith.const c).weaken zero_le
      exact ⟨fun i ↦ by simpa using h0 (iInit i), fun _ ↦ by simpa using h0 0,
        fun i ↦ by simpa using h0 (iInit i), fun _ ↦ by simpa using h0 0,
        fun _ _ ↦ by simpa using h0 0, by simp [rawMaterialLipConst_def]⟩
  | succ t ih =>
      rcases ih with ⟨hIP, hOrd, hInv, hBOut, hArr, hCum⟩; set Kt : NNReal := (4 : NNReal) ^ t
      have h1Le : (1 : ℝ) ≤ (Kt : ℝ) :=
        NNReal.coe_le_coe.mpr (one_le_pow₀ (by norm_num : (1 : NNReal) ≤ 4))
      have hW {m : NNReal} (hm : (m : ℝ) ≤ 4 * (Kt : ℝ)) : m ≤ (4 : NNReal) ^ (t + 1) := by
        rw [← NNReal.coe_le_coe, pow_succ, NNReal.coe_mul]; change (m : ℝ) ≤ (Kt : ℝ) * 4
        linarith
      have hCoord (i : Fin n) : LipschitzWith 1 (fun s : EuclideanSpace ℝ (Fin n) ↦ s i) :=
        lipschitzWith_iff_norm_sub_le.mpr fun s₁ s₂ ↦ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (s₁ - s₂) i
      have hIP_u (i : Fin n) : LipschitzWith (Kt + Kt) (fun s ↦ (sim0 s (t + 1)).ip i) :=
        lipschitzWith_eq (((hIP i).add (hOrd i)).sub (.const (effDemand dOut t i)))
          (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def]) (by simp)
      have hOrd_u (i : Fin n) : LipschitzWith (Kt + Kt + 1) (fun s ↦ (sim0 s (t + 1)).ord i) :=
        lipschitzWith_eq (((((hIP_u i).sub (.const (dOut (t + 1) i))).sub (hCoord i)).const_min
          0).neg) (fun _ ↦ by simp only [tensorizedSimRun_succ, tensorizedSimStep_def]
                              cases bomLayerCount (0 : Matrix (Fin n) (Fin n) ℝ) - 1 <;>
                                simp [Matrix.vecMul, dotProduct]) (by simp)
      have hITemp_u (i : Fin n) : LipschitzWith (Kt + Kt + Kt)
          (fun s ↦ (sim0 s (t + 1)).iTemp i) := lipschitzWith_eq
        ((((hInv i).add (hArr (t + 1) i)).sub (hBOut i)).sub (.const (dOut (t + 1) i)))
        (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def]) (by simp)
      have hInv_u (i : Fin n) : LipschitzWith ((4 : NNReal) ^ (t + 1))
          (fun s ↦ (sim0 s (t + 1)).inv i) := lipschitzWith_eq ((hITemp_u i).const_max 0)
        (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def])
        (hW (by push_cast; linarith))
      have hBOut_u (i : Fin n) : LipschitzWith ((4 : NNReal) ^ (t + 1))
          (fun s ↦ (sim0 s (t + 1)).bOut i) := lipschitzWith_eq (((hITemp_u i).const_min 0).neg)
        (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def])
        (hW (by push_cast; linarith))
      let C := ∑ i : Fin n, (Real.nnabs (h i) + Real.nnabs (p i))
      have hPeriod : LipschitzWith ((4 : NNReal) ^ (t + 1) * C)
          (fun s ↦ (sim0 s (t + 1)).periodCost) :=
        lipschitzWith_eq (lipschitzWith_sum_finset Finset.univ fun i _ ↦
          (lipschitzWith_const_mul_real (h i) (hInv_u i)).add
            (lipschitzWith_const_mul_real (p i) (hBOut_u i)))
          (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def])
          (le_of_eq (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
      have hPow := pow_le_pow_right₀ (by norm_num : (1 : NNReal) ≤ 4) (Nat.le_succ t)
      refine ⟨fun i ↦ (hIP_u i).weaken (hW (by push_cast; linarith)),
        fun i ↦ (hOrd_u i).weaken (hW (by push_cast; linarith)), hInv_u, hBOut_u, fun τ i ↦ ?_,
        lipschitzWith_eq (hCum.add hPeriod)
          (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def]) (by
            change (t : NNReal) * (4 : NNReal) ^ t * C + (4 : NNReal) ^ (t + 1) * C ≤
              ((t + 1 : ℕ) : NNReal) * (4 : NNReal) ^ (t + 1) * C
            rw [show ((t + 1 : ℕ) : NNReal) * (4 : NNReal) ^ (t + 1) * C =
              (t : NNReal) * (4 : NNReal) ^ (t + 1) * C + (4 : NNReal) ^ (t + 1) * C by
                push_cast; ring]; gcongr)⟩
      by_cases hτ : τ = t + 1 + leadTime (t + 1) i
      · exact lipschitzWith_eq ((hArr τ i).add (hOrd_u i)) (fun _ ↦ by
          simp [tensorizedSimRun_succ, tensorizedSimStep_def, hτ, shippedQtyVec_of_isRawMaterial 0
            _ _ ((isRawMaterial_iff 0 i).mpr fun _ ↦ rfl)]) (hW (by push_cast; linarith))
      · exact lipschitzWith_eq (hArr τ i)
          (fun _ ↦ by simp [tensorizedSimRun_succ, tensorizedSimStep_def, hτ]) (hW (by linarith))
end PrivateLipschitz

/-- Global `LipschitzWith` bound for `cumulativeCost` when `A = 0`. -/
theorem lipschitz_cumulativeCost_of_rawMaterials {n : ℕ} (iInit : Fin n → ℝ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ) (T : ℕ) :
    LipschitzWith (rawMaterialLipConst h p T)
      (cumulativeCost (0 : Matrix (Fin n) (Fin n) ℝ) iInit dOut leadTime h p T) := by
  rw [funext fun s ↦ cumulativeCost_def 0 iInit dOut leadTime h p T s]
  exact (raw_material_state_lipschitz iInit dOut leadTime h p T).2.2.2.2.2

/-- Glasserman IPA unbiasedness theorem (`HasFDerivAt` form, `main.tex:453-458`). -/
theorem hasFDerivAt_expectedCumulativeCost_ipa {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (iInit : Fin n → ℝ) (D_out : Ω → ℕ → Fin n → ℝ) (L : Ω → ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
    (T : ℕ) {s₀ : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 s₀)
    {lipBound : Ω → ℝ} (hMeas : ∀ᶠ s in 𝓝 s₀, MeasureTheory.AEStronglyMeasurable
      (fun ω ↦ cumulativeCost A iInit (D_out ω) (L ω) h p T s) μ)
    (hInt0 : MeasureTheory.Integrable (fun ω ↦ cumulativeCost A iInit (D_out ω) (L ω) h p T s₀) μ)
    (hGradMeas : MeasureTheory.AEStronglyMeasurable
      (fun ω ↦ WithLp.toLp 2 (ipaGradient A iInit (D_out ω) (L ω) h p T s₀)) μ)
    (hBoundInt : MeasureTheory.Integrable lipBound μ)
    (hLip : ∀ᵐ ω ∂μ, ∀ s₁ ∈ U, ∀ s₂ ∈ U, |cumulativeCost A iInit (D_out ω) (L ω) h p T s₁ -
      cumulativeCost A iInit (D_out ω) (L ω) h p T s₂| ≤ lipBound ω * ‖s₁ - s₂‖)
    (hND : ∀ᵐ ω ∂μ, IsNonDegenerateSamplePath A iInit (D_out ω) (L ω) h p T s₀) :
    HasFDerivAt (fun s ↦ ∫ ω, cumulativeCost A iInit (D_out ω) (L ω) h p T s ∂μ)
      (innerSL ℝ (∫ ω, WithLp.toLp 2 (ipaGradient A iInit (D_out ω) (L ω) h p T s₀) ∂μ)) s₀ := by
  let dualLI := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearIsometry
  have hLipOn : ∀ᵐ ω ∂μ, LipschitzOnWith (Real.nnabs (lipBound ω))
      (fun s ↦ cumulativeCost A iInit (D_out ω) (L ω) h p T s) U :=
    hLip.mono fun ω hω ↦ lipschitzOnWith_iff_norm_sub_le.mpr fun s₁ hs₁ s₂ hs₂ ↦ by
      rw [Real.norm_eq_abs, Real.coe_nnabs]
      exact (hω s₁ hs₁ s₂ hs₂).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have hMain := (hasFDerivAt_integral_of_dominated_loc_of_lip hU hMeas hInt0
    (dualLI.continuous.comp_aestronglyMeasurable hGradMeas) hLipOn hBoundInt
    (hND.mono fun ω hω ↦
      hasFDerivAt_cumulativeCost_ipaGradient hA iInit (D_out ω) (L ω) h p T hω)).2
  rwa [dualLI.integral_comp_comm] at hMain

/-- Glasserman IPA unbiasedness theorem (`HasGradientAt` form, `main.tex:453-458`). -/
theorem hasGradientAt_expectedCumulativeCost_ipa {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (iInit : Fin n → ℝ) (D_out : Ω → ℕ → Fin n → ℝ) (L : Ω → ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
    (T : ℕ) {s₀ : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 s₀)
    {lipBound : Ω → ℝ} (hMeas : ∀ᶠ s in 𝓝 s₀, MeasureTheory.AEStronglyMeasurable
      (fun ω ↦ cumulativeCost A iInit (D_out ω) (L ω) h p T s) μ)
    (hInt0 : MeasureTheory.Integrable (fun ω ↦ cumulativeCost A iInit (D_out ω) (L ω) h p T s₀) μ)
    (hGradMeas : MeasureTheory.AEStronglyMeasurable
      (fun ω ↦ WithLp.toLp 2 (ipaGradient A iInit (D_out ω) (L ω) h p T s₀)) μ)
    (hBoundInt : MeasureTheory.Integrable lipBound μ)
    (hLip : ∀ᵐ ω ∂μ, ∀ s₁ ∈ U, ∀ s₂ ∈ U, |cumulativeCost A iInit (D_out ω) (L ω) h p T s₁ -
      cumulativeCost A iInit (D_out ω) (L ω) h p T s₂| ≤ lipBound ω * ‖s₁ - s₂‖)
    (hND : ∀ᵐ ω ∂μ, IsNonDegenerateSamplePath A iInit (D_out ω) (L ω) h p T s₀) :
    HasGradientAt (fun s ↦ ∫ ω, cumulativeCost A iInit (D_out ω) (L ω) h p T s ∂μ)
      (∫ ω, WithLp.toLp 2 (ipaGradient A iInit (D_out ω) (L ω) h p T s₀) ∂μ) s₀ :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_expectedCumulativeCost_ipa μ hA iInit D_out L h p
    T hU hMeas hInt0 hGradMeas hBoundInt hLip hND)

end Papers.arxiv_2201_05868
