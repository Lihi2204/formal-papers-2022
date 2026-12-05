module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.FellerBoundary
public import Papers.arxiv_2204_09354.Concatenation
public import Papers.arxiv_2204_09354.ExampleC.Resolvent

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Example C Exit Laws, Excessive Functions, Boundary Theory, and Concatenation Bridge

Formalizes Sections 6.3.3–6.3.5 (`konkusarchiv.tex`, ll. 1156–1196) of Adam Bobrowski,
*Concatenation of dishonest Feller processes, exit laws, and limit theorems on graphs*,
`arXiv:2204.09354`:

* Exit-law decompositions `\eqref{exa3:7}` (`exaCResolvent_eq_sub_sum_ell`,
  `exaCConcatResolvent_eq_ell`), nonnegativity, endpoint positivity, and
  `lifetimeExitLaw_exaCResolvent`.
* Excessive limit functions `exaCPhi` (`\eqref{exa3:6}`), small-`λ` limits
  `tendsto_exaMLam_nhdsGT_zero` and `tendsto_exaCEll_nhdsGT_zero`,
  `excessiveExitLaw_exaCPhi_eq_exaCEll`, `isExcessive_exaCPhi`, and `isExitLaw_exaCEll`.
* Kernel triviality (`\eqref{exa3:8}`, `ker_exaCGenerator_eq_bot`), regular Feller boundary
  (`hasRegularFellerBoundary_exaCResolvent`), the repaired `β = 1` nontrivial kernel theorem
  (`mem_ker_exaCGenerator_of_beta_one`) with erratum counterexample
  (`exaC_beta_one_erratum_fails_boundary`), and the bridge `exaCConcatResolvent_eq_concatResolvent`
  to `concatResolvent`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Semigroups
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2204_09354

section ExitLawsAndBoundary

/-- Exit-law decomposition `\eqref{exa3:7}` (`konkusarchiv.tex`, l. 1172): for `d ≠ 0`,
`R_λ g = h_λ - d⁻¹ ∑_j (F_j h_λ) ℓ_λ^j`. -/
theorem exaCResolvent_eq_sub_sum_ell {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q : ℝ) {d lam : ℝ} (hd : d ≠ 0) (hlam : 0 < lam)
    (g : C(StarGraph κ r, ℝ)) :
    exaCResolvent κ hκ hr β α q d lam g =
      exaCH κ hκ hr β lam g -
        d⁻¹ • ∑ j : Fin κ, exaCF_arm_H κ hκ hr β q d lam j g •
          exaCEll κ hκ hr β α q d lam j := by
  ext v; rw [exaCResolvent_of_pos κ hκ hr β α q d hlam, exaCResolventOp_apply]
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
    Finset.sum_apply, smul_eq_mul, exaCEll_def]
  rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, mul_comm d⁻¹ _, mul_assoc, inv_mul_cancel_left₀ hd]

/-- Concatenated resolvent decomposition on `StarGraph κ r` in terms of `exaCResolvent` and
`exaCEll` (`konkusarchiv.tex`, l. 1160) when `d ≠ 0`. -/
theorem exaCConcatResolvent_eq_ell {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q : ℝ) {d : ℝ} (hd : d ≠ 0) (dtilde : Fin κ → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (g : C(StarGraph κ r ⊕ Fin κ, ℝ)) (v : StarGraph κ r) :
    exaCConcatResolvent κ hκ hr β α q d dtilde lam g (Sum.inl v) =
      exaCResolvent κ hκ hr β α q d lam (starSumRestrictLeft κ r g) v +
        ∑ j : Fin κ, (dtilde j / d) *
          exaCConcatResolvent κ hκ hr β α q d dtilde lam g (Sum.inr j) *
            exaCEll κ hκ hr β α q d lam j v := by
  rw [exaCConcatResolvent_of_pos κ hκ hr β α q d dtilde hlam, exaCConcatResolventOp_apply_inl,
    exaCResolvent_of_pos κ hκ hr β α q d hlam]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [exaCConcatResolventOp_apply_inr]
  simp only [exaCEll_def, ContinuousMap.smul_apply, smul_eq_mul]
  field_simp [hd]

/-- Nonnegativity `0 ≤ exaCEll κ hκ hr β α q d lam j` for `β ∈ [0, 1)`, `0 ≤ α j`, `q ∈ [0, 1]`,
`0 ≤ d`, and `0 < lam`. -/
theorem exaCEll_nonneg {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) {β : ℝ} {α : Fin κ → ℝ}
    {q d lam : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ k : Fin κ, 0 ≤ α k)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) (hlam : 0 < lam) (j : Fin κ) :
    0 ≤ exaCEll κ hκ hr β α q d lam j := by
  rw [ContinuousMap.zero_le_iff]
  rintro ⟨v, ⟨k, x⟩, hv⟩
  have hv' : (⟨v, ⟨k, x⟩, hv⟩ : StarGraph κ r) = starArm k x := Subtype.ext hv.symm
  rw [hv', exaCEll_apply_starArm]
  set s := √(2 * lam)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hdiff : 0 < exaCoefA21 q d r lam - exaCoefA22 q d r lam :=
    exaCoefA21_sub_exaCoefA22_pos hq hd hr hlam
  have hm : 0 < exaMLam β q d r lam := exaMLam_pos hβ hq hd hr hlam
  have h1 : 0 ≤ (2 * d * Real.sinh (s * (x : ℝ)) /
      (exaCoefA21 q d r lam - exaCoefA22 q d r lam)) * (if k = j then 1 else 0) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hd)
      (Real.sinh_nonneg_iff.mpr (mul_nonneg hs_pos.le x.2.1))) hdiff.le)
      (by split_ifs <;> norm_num)
  have hdet1 : 0 ≤ exaCoefA21 q d r lam * Real.exp (-s * (x : ℝ)) -
      exaCoefA22 q d r lam * Real.exp (s * (x : ℝ)) := by
    have hEq : exaCoefA21 q d r lam * Real.exp (-s * (x : ℝ)) -
        exaCoefA22 q d r lam * Real.exp (s * (x : ℝ)) = -exaDet1 q d r lam (x : ℝ) := by
      rw [exaDet1_def]; ring
    have hhalf := half_exaDet1_eq q d r lam (x : ℝ)
    have hnn : 0 ≤ (2 * lam * q + d) * Real.sinh (s * (r - (x : ℝ))) +
        s * (1 - q) * Real.cosh (s * (r - (x : ℝ))) :=
      add_nonneg (mul_nonneg (by nlinarith [hq.1])
          (Real.sinh_nonneg_iff.mpr (mul_nonneg hs_pos.le (sub_nonneg.mpr x.2.2))))
        (mul_nonneg (mul_nonneg hs_pos.le (sub_nonneg.mpr hq.2)) (Real.cosh_pos _).le)
    linarith
  have h2 : 0 ≤ (2 * d * s * (exaCoefA21 q d r lam * Real.exp (-s * (x : ℝ)) -
      exaCoefA22 q d r lam * Real.exp (s * (x : ℝ))) /
      (exaMLam β q d r lam * (exaCoefA21 q d r lam - exaCoefA22 q d r lam) ^ 2)) * α j :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hd) hs_pos.le) hdet1)
      (mul_nonneg hm.le (sq_nonneg _))) (hα_nn j)
  exact add_nonneg h1 h2

/-- Strict positivity `0 < exaCEll ... j (starArm j (starIEnd hr.le))` whenever `0 < d`,
holding even when `α j = 0`. -/
theorem exaCEll_end_pos {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) {β : ℝ} {α : Fin κ → ℝ}
    {q d lam : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ k : Fin κ, 0 ≤ α k)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) (hlam : 0 < lam) (j : Fin κ) :
    0 < exaCEll κ hκ hr β α q d lam j (starArm j (starIEnd hr.le)) := by
  rw [exaCEll_apply_starArm]
  simp only [↓reduceIte, mul_one, starIEnd_coe]
  set s := √(2 * lam)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hdiff : 0 < exaCoefA21 q d r lam - exaCoefA22 q d r lam :=
    exaCoefA21_sub_exaCoefA22_pos hq hd.le hr hlam
  have hm : 0 < exaMLam β q d r lam := exaMLam_pos hβ hq hd.le hr hlam
  have ht1 : 0 < 2 * d * Real.sinh (s * r) / (exaCoefA21 q d r lam - exaCoefA22 q d r lam) :=
    div_pos (mul_pos (mul_pos two_pos hd) (Real.sinh_pos_iff.mpr (mul_pos hs_pos hr))) hdiff
  have hdet1 : 0 ≤ exaCoefA21 q d r lam * Real.exp (-s * r) -
      exaCoefA22 q d r lam * Real.exp (s * r) := by
    have hEq : exaCoefA21 q d r lam * Real.exp (-s * r) -
        exaCoefA22 q d r lam * Real.exp (s * r) = -exaDet1 q d r lam r := by
      rw [exaDet1_def]; ring
    have hhalf := half_exaDet1_eq q d r lam r
    simp only [sub_self, mul_zero, Real.sinh_zero, Real.cosh_zero, mul_one, zero_sub]
      at hhalf
    have hnn : 0 ≤ s * (1 - q) := mul_nonneg hs_pos.le (sub_nonneg.mpr hq.2)
    linarith
  have ht2 : 0 ≤ (2 * d * s * (exaCoefA21 q d r lam * Real.exp (-s * r) -
      exaCoefA22 q d r lam * Real.exp (s * r)) /
      (exaMLam β q d r lam * (exaCoefA21 q d r lam - exaCoefA22 q d r lam) ^ 2)) * α j :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hd.le) hs_pos.le)
      hdet1) (mul_nonneg hm.le (sq_nonneg _))) (hα_nn j)
  linarith

/-- Lifetime exit law identity: `lifetimeExitLaw (exaCResolvent ...) lam = ∑ j, exaCEll ... j`. -/
theorem lifetimeExitLaw_exaCResolvent {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) {β : ℝ}
    {α : Fin κ → ℝ} {q d lam : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ j : Fin κ, 0 ≤ α j)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hlam : 0 < lam) :
    lifetimeExitLaw (exaCResolvent κ hκ hr β α q d) lam =
      ∑ j : Fin κ, exaCEll κ hκ hr β α q d lam j := by
  have h1_ex := exaC2Domain_calculus_of_hasDerivAt hκ hr (f := (1 : C(StarGraph κ r, ℝ)))
    (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    (fun _ x _ ↦ hasDerivAt_const x (1 : ℝ)) (fun _ x _ ↦ hasDerivAt_const x (0 : ℝ))
    (fun _ ↦ continuousOn_const) (fun _ _ ↦ rfl)
  obtain ⟨h1_mem, h1_d2, h1_c, h1_a⟩ := h1_ex
  have hell_ex : ∀ j : Fin κ, ∃ hj : exaCEll κ hκ hr β α q d lam j ∈ exaC2Domain κ r hr,
      (∀ k : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
        starDeriv2 hr ⟨exaCEll κ hκ hr β α q d lam j, hj⟩ (starArm k x) =
          2 * lam * exaCEll κ hκ hr β α q d lam j (starArm k x)) ∧
      exaCF_center hr β α ⟨exaCEll κ hκ hr β α q d lam j, hj⟩ = 0 ∧
      ∀ k : Fin κ, exaCF_arm hr q d k ⟨exaCEll κ hκ hr β α q d lam j, hj⟩ =
        if k = j then d else 0 :=
    fun j ↦ exaCEll_calculus hκ hr β α q d hlam hβ hq hd hα_sum j
  choose hE_mem hE_d2 hE_c hE_a using hell_ex
  let w : C(StarGraph κ r, ℝ) := 1 - ∑ j : Fin κ, exaCEll κ hκ hr β α q d lam j
  let E_sum : exaC2Domain κ r hr := ∑ j : Fin κ, ⟨exaCEll κ hκ hr β α q d lam j, hE_mem j⟩
  have hE_sum_mem : (∑ j : Fin κ, exaCEll κ hκ hr β α q d lam j) ∈ exaC2Domain κ r hr := by
    simpa [E_sum] using E_sum.2
  have hE_sum_eq : (⟨∑ j : Fin κ, exaCEll κ hκ hr β α q d lam j, hE_sum_mem⟩ :
      exaC2Domain κ r hr) = E_sum := by ext; simp [E_sum]
  have hw_mem2 : w ∈ exaC2Domain κ r hr := (exaC2Domain κ r hr).sub_mem h1_mem hE_sum_mem
  have hsum_apply : ∀ (F : exaC2Domain κ r hr → ℝ) (_ : ∀ a b, F (a + b) = F a + F b)
      (_ : ∀ c a, F (c • a) = c * F a),
      F E_sum = ∑ j : Fin κ, F ⟨exaCEll κ hκ hr β α q d lam j, hE_mem j⟩ := by
    intro F hadd hsmul
    dsimp only [E_sum]
    induction (Finset.univ : Finset (Fin κ)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz : (0 : exaC2Domain κ r hr) = (0 : ℝ) • ⟨0, (exaC2Domain κ r hr).zero_mem⟩ := by simp
      rw [hz, hsmul, zero_mul]
    | @insert j s hj ih => rw [Finset.sum_insert hj, hadd, Finset.sum_insert hj, ih]
  have hw_eq : (⟨w, hw_mem2⟩ : exaC2Domain κ r hr) = ⟨1, h1_mem⟩ - E_sum :=
    Subtype.ext (by simp [w, E_sum])
  have hw_c : exaCF_center hr β α ⟨w, hw_mem2⟩ = 0 := by
    rw [hw_eq, exaCF_center_sub, h1_c β α, hsum_apply (exaCF_center hr β α)
      (exaCF_center_add hr β α) (exaCF_center_smul hr β α)]
    simp [hE_c]
  have hw_a : ∀ k : Fin κ, exaCF_arm hr q d k ⟨w, hw_mem2⟩ = 0 := fun k ↦ by
    rw [hw_eq, exaCF_arm_sub, h1_a q d k, hsum_apply (exaCF_arm hr q d k)
      (exaCF_arm_add hr q d k) (exaCF_arm_smul hr q d k)]
    simp only [mul_zero, zero_add, mul_one, hE_a, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sub_self]
  have hw_dom : w ∈ (exaCGenerator κ r hr β α q d).domain := ⟨hw_mem2, hw_c, hw_a⟩
  have hE_d2_sum : starDeriv2 hr E_sum = ∑ j : Fin κ,
      starDeriv2 hr ⟨exaCEll κ hκ hr β α q d lam j, hE_mem j⟩ := by
    dsimp only [E_sum]
    induction (Finset.univ : Finset (Fin κ)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz : (0 : exaC2Domain κ r hr) = (0 : ℝ) • ⟨0, (exaC2Domain κ r hr).zero_mem⟩ := by simp
      rw [hz, starDeriv2_smul, zero_smul]
    | @insert j s hj ih => rw [Finset.sum_insert hj, starDeriv2_add, Finset.sum_insert hj, ih]
  have hw_pde :
      lam • w - exaCGenerator κ r hr β α q d ⟨w, hw_dom⟩ = lam • (1 : C(StarGraph κ r, ℝ)) := by
    ext ⟨v, ⟨k, x⟩, hv⟩
    have hv' : (⟨v, ⟨k, x⟩, hv⟩ : StarGraph κ r) = starArm k x := Subtype.ext hv.symm
    rw [hv', exaCGenerator_apply,
      show (⟨w, hw_mem2⟩ : exaC2Domain κ r hr) = ⟨1, h1_mem⟩ - E_sum from hw_eq, starDeriv2_sub]
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul]
    rw [h1_d2 k x, hE_d2_sum, ContinuousMap.coe_sum, Finset.sum_apply]
    simp_rw [hE_d2 _ k x]
    dsimp only [w]
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, ← Finset.mul_sum]
    ring
  have hres := (isResolventAt_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd hlam).apply_smul_sub
    ⟨w, hw_dom⟩
  rw [hw_pde, map_smul, ← exaCResolvent_of_pos κ hκ hr β α q d hlam] at hres
  rw [lifetimeExitLaw_def, hres]; dsimp only [w]; abel

/-- Arm `k` component `(ϕ^j)_k(x)` of the excessive limit function `\eqref{exa3:6}`
(`konkusarchiv.tex`, l. 1181). -/
def exaCPhiArm {κ : ℕ} (r β q d : ℝ) (α : Fin κ → ℝ) (j k : Fin κ) (x : ℝ) : ℝ :=
  (d * x / (r * d + 1 - q)) * (if k = j then 1 else 0) +
    ((d * (r - x) + 1 - q) / (r * d + 1 - q)) * (α j / (1 - β))

/-- Excessive function `ϕ^j : C(StarGraph κ r, ℝ)` corresponding to exit through the `j`-th outer
node (`\eqref{exa3:6}`, `konkusarchiv.tex`, l. 1181). -/
def exaCPhi (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d : ℝ) (j : Fin κ) : C(StarGraph κ r, ℝ) :=
  starGlueMk hκ hr.le fun k ↦
    ⟨fun x ↦ exaCPhiArm r β q d α j k (x : ℝ), by dsimp only [exaCPhiArm]; fun_prop⟩

/-- Evaluation of `exaCPhi` along arm `k` (`\eqref{exa3:6}`). -/
@[simp]
theorem exaCPhi_apply_starArm (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) (j k : Fin κ) (x : Set.Icc (0 : ℝ) r) :
    exaCPhi κ hκ hr β α q d j (starArm k x) = exaCPhiArm r β q d α j k (x : ℝ) :=
  starGlueMk_starArm hκ hr.le _ (fun k₁ k₂ ↦ by simp [exaCPhiArm]) k x

/-- Partition of unity `∑ j, exaCPhi ... j = 1` when `β ≠ 1`, `β + ∑ α_j = 1`, and
`r * d + 1 - q ≠ 0`. -/
theorem sum_exaCPhi_eq_one {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) {β : ℝ} {α : Fin κ → ℝ}
    {q d : ℝ} (hβ_ne : β ≠ 1) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hden : r * d + 1 - q ≠ 0) :
    ∑ j : Fin κ, exaCPhi κ hκ hr β α q d j = 1 := by
  ext ⟨v, ⟨k, x⟩, hv⟩
  have hv' : (⟨v, ⟨k, x⟩, hv⟩ : StarGraph κ r) = starArm k x := Subtype.ext hv.symm
  rw [hv', ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.one_apply]
  simp_rw [exaCPhi_apply_starArm, exaCPhiArm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_div]
  have hsum1 : (∑ j : Fin κ, if k = j then (1 : ℝ) else 0) = 1 := by simp
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ_ne.symm
  have hαs : ∑ j : Fin κ, α j = 1 - β := by linarith
  rw [hsum1, mul_one, hαs, div_self h1β, mul_one, ← add_div,
    show d * (x : ℝ) + (d * (r - (x : ℝ)) + 1 - q) = r * d + 1 - q by ring, div_self hden]

/-- Order bounds `0 ≤ exaCPhi ≤ 1` for `β ∈ [0, 1)`, `0 ≤ α j`, `β + ∑ α_j = 1`, `q ∈ [0, 1]`,
`0 ≤ d`, and `0 < r * d + 1 - q`. -/
theorem exaCPhi_bounds {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) {β : ℝ} {α : Fin κ → ℝ}
    {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ j : Fin κ, 0 ≤ α j)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hden : 0 < r * d + 1 - q) (j : Fin κ) :
    0 ≤ exaCPhi κ hκ hr β α q d j ∧ exaCPhi κ hκ hr β α q d j ≤ 1 := by
  have h1β : 0 < 1 - β := by linarith [hβ.2]
  have h0 : ∀ m : Fin κ, 0 ≤ exaCPhi κ hκ hr β α q d m := fun m ↦
    ContinuousMap.zero_le_iff.mpr fun ⟨v, ⟨k, x⟩, hv⟩ ↦ by
      have hv' : (⟨v, ⟨k, x⟩, hv⟩ : StarGraph κ r) = starArm k x := Subtype.ext hv.symm
      rw [hv', exaCPhi_apply_starArm, exaCPhiArm]
      have ht1 : 0 ≤ (d * (x : ℝ) / (r * d + 1 - q)) * (if k = m then 1 else 0) :=
        mul_nonneg (div_nonneg (mul_nonneg hd x.2.1) hden.le) (by split_ifs <;> norm_num)
      have ht2 : 0 ≤ ((d * (r - (x : ℝ)) + 1 - q) / (r * d + 1 - q)) * (α m / (1 - β)) :=
        mul_nonneg (div_nonneg (by nlinarith [mul_nonneg hd (sub_nonneg.mpr x.2.2), hq.2]) hden.le)
          (div_nonneg (hα_nn m) h1β.le)
      exact add_nonneg ht1 ht2
  have hsum := sum_exaCPhi_eq_one hκ hr hβ.2.ne hα_sum hden.ne'
  refine ⟨h0 j, ContinuousMap.le_one_iff.mpr fun v ↦ ?_⟩
  have hv1 := congrArg (fun f : C(StarGraph κ r, ℝ) ↦ f v) hsum
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.one_apply] at hv1
  have hle : exaCPhi κ hκ hr β α q d j v ≤ ∑ m : Fin κ, exaCPhi κ hκ hr β α q d m v :=
    Finset.single_le_sum (fun m _ ↦ ContinuousMap.zero_le_iff.mp (h0 m) v) (Finset.mem_univ j)
  linarith

private lemma tendsto_sinh_sqrt_two_mul_div_star (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ Real.sinh (√(2 * lam) * c) / √(2 * lam)) (𝓝[>] 0) (𝓝 c) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have hslope : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
      have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
      simpa [slope_def_field, div_eq_inv_mul] using h
    have harg : Tendsto (fun lam : ℝ ↦ √(2 * lam) * c) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hc : Continuous (fun lam : ℝ ↦ √(2 * lam) * c) :=
          (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).mul continuous_const
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ (hlam : 0 < _) ↦
          mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hc0⟩
    have hcomp := (hslope.comp harg).const_mul c
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    dsimp only [Function.comp_apply]; field_simp [hc0]

private lemma tendsto_cosh_sqrt_two_mul_star (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ Real.cosh (√(2 * lam) * c)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun lam : ℝ ↦ Real.cosh (√(2 * lam) * c)) :=
    Real.continuous_cosh.comp ((Real.continuous_sqrt.comp (by fun_prop)).mul continuous_const)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_half_a21_add_a22 (q d r : ℝ) :
    Tendsto (fun lam : ℝ ↦ 1 / 2 * (exaCoefA21 q d r lam + exaCoefA22 q d r lam))
      (𝓝[>] 0) (𝓝 d) := by
  simp_rw [half_exaCoefA21_add_exaCoefA22_eq]
  have ht1 : Tendsto (fun lam : ℝ ↦ 2 * lam * q + d) (𝓝[>] 0) (𝓝 d) := by
    have hc : Continuous (fun lam : ℝ ↦ 2 * lam * q + d) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun lam : ℝ ↦ √(2 * lam) * (1 - q) * Real.sinh (√(2 * lam) * r))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun lam : ℝ ↦ √(2 * lam) * (1 - q) * Real.sinh (√(2 * lam) * r)) :=
      ((Real.continuous_sqrt.comp (by fun_prop)).mul continuous_const).mul
        (Real.continuous_sinh.comp ((Real.continuous_sqrt.comp (by fun_prop)).mul continuous_const))
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using (ht1.mul (tendsto_cosh_sqrt_two_mul_star r)).add ht2

private lemma tendsto_half_a21_sub_a22_div_sqrt (q d r : ℝ) :
    Tendsto (fun lam : ℝ ↦ (exaCoefA21 q d r lam - exaCoefA22 q d r lam) / (2 * √(2 * lam)))
      (𝓝[>] 0) (𝓝 (r * d + 1 - q)) := by
  have heq : (fun lam : ℝ ↦ (exaCoefA21 q d r lam - exaCoefA22 q d r lam) / (2 * √(2 * lam)))
      =ᶠ[𝓝[>] 0] fun lam ↦
        (2 * lam * q + d) * (Real.sinh (√(2 * lam) * r) / √(2 * lam)) +
          (1 - q) * Real.cosh (√(2 * lam) * r) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hhalf := half_exaCoefA21_sub_exaCoefA22_eq q d r lam
    have hs : √(2 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [show exaCoefA21 q d r lam - exaCoefA22 q d r lam =
      2 * (1 / 2 * (exaCoefA21 q d r lam - exaCoefA22 q d r lam)) by ring, hhalf]
    field_simp [hs]
  refine Tendsto.congr' heq.symm ?_
  have ht1 : Tendsto (fun lam : ℝ ↦ 2 * lam * q + d) (𝓝[>] 0) (𝓝 d) := by
    have hc : Continuous (fun lam : ℝ ↦ 2 * lam * q + d) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  convert ((ht1.mul (tendsto_sinh_sqrt_two_mul_div_star r)).add
    (tendsto_const_nhds.mul (tendsto_cosh_sqrt_two_mul_star r))) using 2
  ring

/-- Small-`λ` limit of `m_λ` (`konkusarchiv.tex`, l. 1178):
`lim_{λ → 0⁺} exaMLam β q d r λ = d * (1 - β) / (r * d + 1 - q)` whenever `r * d + 1 - q ≠ 0`. -/
theorem tendsto_exaMLam_nhdsGT_zero (β q d r : ℝ) (hden : r * d + 1 - q ≠ 0) :
    Tendsto (fun lam : ℝ ↦ exaMLam β q d r lam) (𝓝[>] 0)
      (𝓝 (d * (1 - β) / (r * d + 1 - q))) := by
  have heq : (fun lam : ℝ ↦ exaMLam β q d r lam) =ᶠ[𝓝[>] 0] fun lam ↦
      2 * β * lam + (1 - β) *
        ((1 / 2 * (exaCoefA21 q d r lam + exaCoefA22 q d r lam)) /
          ((exaCoefA21 q d r lam - exaCoefA22 q d r lam) / (2 * √(2 * lam)))) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hs : √(2 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [exaMLam_def]; field_simp [hs]
  refine Tendsto.congr' heq.symm ?_
  have ht0 : Tendsto (fun lam : ℝ ↦ 2 * β * lam) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun lam : ℝ ↦ 2 * β * lam) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdiv := (tendsto_half_a21_add_a22 q d r).div (tendsto_half_a21_sub_a22_div_sqrt q d r) hden
  convert ht0.add (tendsto_const_nhds.mul hdiv) using 2
  ring

/-- Small-`λ` limit `exaCEll ... lam j v → exaCPhi ... j v` as `λ → 0⁺` (`\eqref{exa3:6}`,
`konkusarchiv.tex`, l. 1181) for `β ∈ [0, 1)`, `q ∈ [0, 1]`, and `0 < d`. -/
theorem tendsto_exaCEll_nhdsGT_zero {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) {β : ℝ}
    {α : Fin κ → ℝ} {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 < d) (j : Fin κ) (v : StarGraph κ r) :
    Tendsto (fun lam : ℝ ↦ exaCEll κ hκ hr β α q d lam j v) (𝓝[>] 0)
      (𝓝 (exaCPhi κ hκ hr β α q d j v)) := by
  rcases v with ⟨v0, ⟨k, x⟩, hv⟩
  have hv' : (⟨v0, ⟨k, x⟩, hv⟩ : StarGraph κ r) = starArm k x := Subtype.ext hv.symm
  rw [hv']
  simp_rw [exaCEll_apply_starArm, exaCPhi_apply_starArm, exaCPhiArm]
  have hden_pos : 0 < r * d + 1 - q := by nlinarith [hq.2]
  have hden_ne : r * d + 1 - q ≠ 0 := hden_pos.ne'
  have h1β : 1 - β ≠ 0 := by linarith [hβ.2]
  have hm_lim := tendsto_exaMLam_nhdsGT_zero β q d r hden_ne
  have hm_lim_ne : d * (1 - β) / (r * d + 1 - q) ≠ 0 := by positivity
  have hA_lim := tendsto_half_a21_sub_a22_div_sqrt q d r
  have hterm1 : Tendsto (fun lam : ℝ ↦
      (2 * d * Real.sinh (√(2 * lam) * (x : ℝ)) /
        (exaCoefA21 q d r lam - exaCoefA22 q d r lam)) * (if k = j then 1 else 0))
      (𝓝[>] 0) (𝓝 ((d * (x : ℝ) / (r * d + 1 - q)) * (if k = j then 1 else 0))) := by
    have heq : (fun lam : ℝ ↦ 2 * d * Real.sinh (√(2 * lam) * (x : ℝ)) /
          (exaCoefA21 q d r lam - exaCoefA22 q d r lam)) =ᶠ[𝓝[>] 0]
        fun lam ↦ d * (Real.sinh (√(2 * lam) * (x : ℝ)) / √(2 * lam)) /
          ((exaCoefA21 q d r lam - exaCoefA22 q d r lam) / (2 * √(2 * lam))) := by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      have hs : √(2 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs]
    have hdiv := ((tendsto_const_nhds.mul (tendsto_sinh_sqrt_two_mul_div_star (x : ℝ))).div
      hA_lim hden_ne).congr' heq.symm
    convert hdiv.mul tendsto_const_nhds using 2
  have hterm2 : Tendsto (fun lam : ℝ ↦
      (2 * d * √(2 * lam) * (exaCoefA21 q d r lam * Real.exp (-√(2 * lam) * (x : ℝ)) -
        exaCoefA22 q d r lam * Real.exp (√(2 * lam) * (x : ℝ))) /
        (exaMLam β q d r lam * (exaCoefA21 q d r lam - exaCoefA22 q d r lam) ^ 2)) * α j)
      (𝓝[>] 0) (𝓝 (((d * (r - (x : ℝ)) + 1 - q) / (r * d + 1 - q)) * (α j / (1 - β)))) := by
    have heq : (fun lam : ℝ ↦ 2 * d * √(2 * lam) *
          (exaCoefA21 q d r lam * Real.exp (-√(2 * lam) * (x : ℝ)) -
            exaCoefA22 q d r lam * Real.exp (√(2 * lam) * (x : ℝ))) /
          (exaMLam β q d r lam * (exaCoefA21 q d r lam - exaCoefA22 q d r lam) ^ 2)) =ᶠ[𝓝[>] 0]
        fun lam ↦ d * (-exaDet1 q d r lam (x : ℝ) / √(2 * lam)) /
          (2 * exaMLam β q d r lam *
            ((exaCoefA21 q d r lam - exaCoefA22 q d r lam) / (2 * √(2 * lam))) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      have hs : √(2 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hdet : exaCoefA21 q d r lam * Real.exp (-√(2 * lam) * (x : ℝ)) -
          exaCoefA22 q d r lam * Real.exp (√(2 * lam) * (x : ℝ)) =
          -exaDet1 q d r lam (x : ℝ) := by rw [exaDet1_def]; ring
      rw [hdet]; field_simp [hs]
    have hnum := (tendsto_neg_exaDet1_div_sqrt q d r (x : ℝ)).const_mul d
    have hden_lim := ((tendsto_const_nhds (x := (2 : ℝ))).mul hm_lim).mul (hA_lim.pow 2)
    have hden_val_ne : 2 * (d * (1 - β) / (r * d + 1 - q)) * (r * d + 1 - q) ^ 2 ≠ 0 := by
      positivity
    have hdiv := (hnum.div hden_lim hden_val_ne).congr' heq.symm
    convert hdiv.mul tendsto_const_nhds using 2
    field_simp [hden_ne, h1β, hd.ne']; ring
  exact hterm1.add hterm2

/-- Identity `excessiveExitLaw (exaCResolvent ...) (exaCPhi ... j) lam = exaCEll ... lam j`
(`konkusarchiv.tex`, l. 1184). -/
theorem excessiveExitLaw_exaCPhi_eq_exaCEll {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) {β : ℝ}
    {α : Fin κ → ℝ} {q d lam : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ k : Fin κ, 0 ≤ α k)
    (hα_sum : β + ∑ k : Fin κ, α k = 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hden : r * d + 1 - q ≠ 0) (hlam : 0 < lam) (j : Fin κ) :
    excessiveExitLaw (exaCResolvent κ hκ hr β α q d)
      (exaCPhi κ hκ hr β α q d j) lam = exaCEll κ hκ hr β α q d lam j := by
  let F : Fin κ → ℝ → ℝ := fun k x ↦ exaCPhiArm r β q d α j k x
  let F' : Fin κ → ℝ → ℝ := fun k _ ↦
    (d / (r * d + 1 - q)) * ((if k = j then 1 else 0) - α j / (1 - β))
  let F'' : Fin κ → ℝ → ℝ := fun _ _ ↦ 0
  have h1 : ∀ k : Fin κ, ∀ x ∈ Set.Icc (0 : ℝ) r, HasDerivAt (F k) (F' k x) x := fun k x _ ↦ by
    have ha1 : HasDerivAt (fun y : ℝ ↦ (d * y / (r * d + 1 - q)) *
          (if k = j then 1 else 0))
        ((d / (r * d + 1 - q)) * (if k = j then 1 else 0)) x :=
      ((((hasDerivAt_id x).const_mul d).div_const (r * d + 1 - q)).mul_const _).congr_deriv
        (by ring)
    have ha2 : HasDerivAt (fun y : ℝ ↦ ((d * (r - y) + 1 - q) / (r * d + 1 - q)) *
          (α j / (1 - β)))
        (-(d / (r * d + 1 - q)) * (α j / (1 - β))) x :=
      ((((((hasDerivAt_id x).const_sub r).const_mul d).add_const 1).sub_const q).div_const
        (r * d + 1 - q) |>.mul_const (α j / (1 - β))).congr_deriv (by ring)
    exact (ha1.add ha2).congr_deriv (by dsimp only [F']; ring)
  obtain ⟨hφ_mem, hφ_d2, hφ_c, hφ_a⟩ := exaC2Domain_calculus_of_hasDerivAt hκ hr F F' F''
    (fun k x hx ↦ (exaCPhi_apply_starArm κ hκ hr β α q d j k ⟨x, hx⟩).symm)
    h1 (fun k x _ ↦ hasDerivAt_const x _) (fun _ ↦ continuousOn_const) (fun _ _ ↦ rfl)
  obtain ⟨hell_mem, hell_d2, hell_c, hell_a⟩ :=
    exaCEll_calculus hκ hr β α q d hlam hβ hq hd hα_sum j
  let w : C(StarGraph κ r, ℝ) := exaCPhi κ hκ hr β α q d j - exaCEll κ hκ hr β α q d lam j
  have hw_mem2 : w ∈ exaC2Domain κ r hr := (exaC2Domain κ r hr).sub_mem hφ_mem hell_mem
  have hw_eq : (⟨w, hw_mem2⟩ : exaC2Domain κ r hr) =
      ⟨exaCPhi κ hκ hr β α q d j, hφ_mem⟩ - ⟨exaCEll κ hκ hr β α q d lam j, hell_mem⟩ := rfl
  have h1β : 1 - β ≠ 0 := by linarith [hβ.2]
  have hαs : ∑ k : Fin κ, α k = 1 - β := by linarith
  have hw_c : exaCF_center hr β α ⟨w, hw_mem2⟩ = 0 := by
    rw [hw_eq, exaCF_center_sub, hell_c, sub_zero, hφ_c β α]
    dsimp only [F'', F']; simp only [mul_zero, zero_sub, neg_eq_zero, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ j) h)]
    have : ∑ k : Fin κ, α k * (d / (r * d + 1 - q) * (α j / (1 - β))) =
        (∑ k : Fin κ, α k) * (d / (r * d + 1 - q) * (α j / (1 - β))) := by
      rw [← Finset.sum_mul]
    rw [this, hαs]; field_simp [h1β, hden]; ring
  have hw_a : ∀ k : Fin κ, exaCF_arm hr q d k ⟨w, hw_mem2⟩ = 0 := fun k ↦ by
    rw [hw_eq, exaCF_arm_sub, hφ_a q d k, hell_a k]
    dsimp only [F'', F', F, exaCPhiArm]; simp only [mul_zero, zero_add]
    rw [show (1 - q) * (d / (r * d + 1 - q) * ((if k = j then (1 : ℝ) else 0) - α j / (1 - β))) +
        d * (d * r / (r * d + 1 - q) * (if k = j then 1 else 0) +
          (d * (r - r) + 1 - q) / (r * d + 1 - q) * (α j / (1 - β))) =
        (d * (r * d + 1 - q) / (r * d + 1 - q)) * (if k = j then 1 else 0) by ring,
      mul_div_cancel_right₀ _ hden]
    split_ifs <;> ring
  have hw_dom : w ∈ (exaCGenerator κ r hr β α q d).domain := ⟨hw_mem2, hw_c, hw_a⟩
  have hw_pde : lam • w - exaCGenerator κ r hr β α q d ⟨w, hw_dom⟩ =
      lam • exaCPhi κ hκ hr β α q d j := by
    ext ⟨v, ⟨k, x⟩, hv⟩
    have hv' : (⟨v, ⟨k, x⟩, hv⟩ : StarGraph κ r) = starArm k x := Subtype.ext hv.symm
    rw [hv', exaCGenerator_apply, hw_eq, starDeriv2_sub]
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [hφ_d2 k x, hell_d2 k x]
    dsimp only [F'', w]; rw [ContinuousMap.sub_apply]; ring
  have hres := (isResolventAt_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd hlam).apply_smul_sub
    ⟨w, hw_dom⟩
  rw [hw_pde, map_smul, ← exaCResolvent_of_pos κ hκ hr β α q d hlam] at hres
  rw [excessiveExitLaw_def, hres]; dsimp only [w]; abel

/-- Each `exaCPhi ... j` is excessive for `exaCResolvent`. -/
theorem isExcessive_exaCPhi {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) {β : ℝ}
    {α : Fin κ → ℝ} {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ k : Fin κ, 0 ≤ α k)
    (hα_sum : β + ∑ k : Fin κ, α k = 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hden : 0 < r * d + 1 - q) (j : Fin κ) :
    IsExcessive (exaCResolvent κ hκ hr β α q d) (exaCPhi κ hκ hr β α q d j) := by
  obtain ⟨h0, h1⟩ := exaCPhi_bounds hκ hr hβ hα_nn hα_sum hq hd hden j
  refine ⟨h0, h1, fun lam hlam ↦ ?_⟩
  have hnn := exaCEll_nonneg hκ hr hβ hα_nn hq hd hlam j
  rw [← excessiveExitLaw_exaCPhi_eq_exaCEll hκ hr hβ hα_nn hα_sum hq hd hden.ne' hlam j,
    excessiveExitLaw_def] at hnn
  exact sub_nonneg.mp hnn

/-- Each `exaCEll ... j` is a genuine exit law for `exaCResolvent` whenever `0 < d`. -/
theorem isExitLaw_exaCEll {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) {β : ℝ} {α : Fin κ → ℝ}
    {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ k : Fin κ, 0 ≤ α k)
    (hα_sum : β + ∑ k : Fin κ, α k = 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) (j : Fin κ) :
    IsExitLaw (exaCResolvent κ hκ hr β α q d) (exaCEll κ hκ hr β α q d · j) := by
  have hden : 0 < r * d + 1 - q := by nlinarith [hq.2]
  have hR := (existsUnique_fellerSemigroupC_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd.le).1
  have hex := isExcessive_exaCPhi hκ hr hβ hα_nn hα_sum hq hd.le hden j
  have hnt : ∃ lam : ℝ, 0 < lam ∧ lam • exaCResolvent κ hκ hr β α q d lam
      (exaCPhi κ hκ hr β α q d j) ≠ exaCPhi κ hκ hr β α q d j :=
    ⟨1, one_pos, fun heq ↦ by
      have h0 : excessiveExitLaw (exaCResolvent κ hκ hr β α q d)
          (exaCPhi κ hκ hr β α q d j) 1 = 0 := by
        rw [excessiveExitLaw_def, heq, sub_self]
      rw [excessiveExitLaw_exaCPhi_eq_exaCEll hκ hr hβ hα_nn hα_sum hq hd.le hden.ne' one_pos j]
        at h0
      have hpos := exaCEll_end_pos hκ hr hβ hα_nn hq hd one_pos j
      rw [h0] at hpos; exact lt_irrefl 0 hpos⟩
  have hlaw := hex.isExitLaw_excessiveExitLaw hR hnt
  exact hlaw.congr (fun _ _ ↦ rfl) fun lam hlam ↦
    (excessiveExitLaw_exaCPhi_eq_exaCEll hκ hr hβ hα_nn hα_sum hq hd.le hden.ne' hlam j).symm

private lemma eq_affine_of_starIDeriv2_eq_zero {r : ℝ} (hr : 0 < r) {f f' : C(Set.Icc (0 : ℝ) r, ℝ)}
    (hd1 : ∀ x : Set.Icc (0 : ℝ) r,
      HasDerivWithinAt (starIExtend hr.le f) (f' x) (Set.Icc (0 : ℝ) r) (x : ℝ))
    (hd2 : ∀ x : Set.Icc (0 : ℝ) r,
      HasDerivWithinAt (starIExtend hr.le f') 0 (Set.Icc (0 : ℝ) r) (x : ℝ))
    (x : Set.Icc (0 : ℝ) r) :
    f x = f (starIZero hr.le) + f' (starIZero hr.le) * (x : ℝ) := by
  have hf'_const : ∀ y : Set.Icc (0 : ℝ) r, f' y = f' (starIZero hr.le) := fun y ↦ by
    rcases (y.2.1 : 0 ≤ (y : ℝ)).eq_or_lt with hy0 | hy0
    · rw [show y = starIZero hr.le from Subtype.ext hy0.symm]
    · have hc : ContinuousOn (starIExtend hr.le f') (Set.Icc 0 (y : ℝ)) :=
        (continuous_starIExtend hr.le f').continuousOn
      have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) (y : ℝ), HasDerivAt (starIExtend hr.le f') 0 z :=
        fun z hz ↦ (hd2 ⟨z, hz.1.le, hz.2.le.trans y.2.2⟩).hasDerivAt
          (Icc_mem_nhds hz.1 (lt_of_lt_of_le hz.2 y.2.2))
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (starIExtend hr.le f') (fun _ ↦ 0)
        hy0 hc hderiv
      rw [starIExtend_coe, starIExtend_of_mem hr.le f' (left_mem_Icc.mpr hr.le)] at hslope
      have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hy0.ne')
      exact sub_eq_zero.mp hsub
  rcases (x.2.1 : 0 ≤ (x : ℝ)).eq_or_lt with hx0 | hx0
  · simp [show x = starIZero hr.le from Subtype.ext hx0.symm]
  · have hc : ContinuousOn (starIExtend hr.le f) (Set.Icc 0 (x : ℝ)) :=
      (continuous_starIExtend hr.le f).continuousOn
    have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) (x : ℝ),
        HasDerivAt (starIExtend hr.le f) (f' (starIZero hr.le)) z := fun z hz ↦ by
      have h := (hd1 ⟨z, hz.1.le, hz.2.le.trans x.2.2⟩).hasDerivAt
        (Icc_mem_nhds hz.1 (lt_of_lt_of_le hz.2 x.2.2))
      rwa [hf'_const ⟨z, hz.1.le, hz.2.le.trans x.2.2⟩] at h
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (starIExtend hr.le f)
      (fun _ ↦ f' (starIZero hr.le)) hx0 hc hderiv
    rw [starIExtend_coe, starIExtend_of_mem hr.le f (left_mem_Icc.mpr hr.le), sub_zero] at hslope
    have hmul : f x - f (starIZero hr.le) = f' (starIZero hr.le) * (x : ℝ) :=
      ((eq_div_iff hx0.ne').mp hslope).symm
    linarith

/-- **Kernel triviality (`\eqref{exa3:8}`, `konkusarchiv.tex`, ll. 1189–1193)**: for `β ∈ [0, 1)`,
`β + ∑ α_j = 1`, `q ∈ [0, 1]`, and `0 < d`, `(exaCGenerator κ r hr β α q d).ker = ⊥`. -/
theorem ker_exaCGenerator_eq_bot {κ : ℕ} {r : ℝ} (hr : 0 < r) {β : ℝ} {α : Fin κ → ℝ}
    {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) :
    (exaCGenerator κ r hr β α q d).ker = ⊥ := by
  have hκ : 0 < κ := by
    by_contra h0; have hκ0 : κ = 0 := Nat.eq_zero_of_not_pos h0; subst hκ0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hα_sum; linarith [hβ.2]
  rw [LinearPMap.ker_eq_bot']
  rintro ⟨f, hf_mem, hcenter, harm⟩ hAf
  have hf2_mem : f ∈ exaC2Domain κ r hr := hf_mem
  obtain ⟨f', f'', hf', hf'', _⟩ := hf_mem
  have hd2_zero : ∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r, f'' j x = 0 := fun j x ↦ by
    have hval := congrArg (fun g : C(StarGraph κ r, ℝ) ↦ g (starArm j x)) hAf
    rw [exaCGenerator_apply_starArm, ContinuousMap.zero_apply,
      starISecondDeriv_eq_of_hasDerivWithinAt hr (hf' j) (hf'' j x)] at hval
    linarith
  have hd2_h : ∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
      HasDerivWithinAt (starIExtend hr.le (f' j)) 0 (Set.Icc (0 : ℝ) r) (x : ℝ) := fun j x ↦ by
    simpa [hd2_zero j x] using hf'' j x
  have haff : ∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
      starRestrict κ r j f x =
        f (starOrigin hκ hr.le) + f' j (starIZero hr.le) * (x : ℝ) := fun j x ↦ by
    simpa only [starRestrict_apply, starArm_zero hκ hr.le j] using
      eq_affine_of_starIDeriv2_eq_zero hr (hf' j) (hd2_h j) x
  have hder_const : ∀ j : Fin κ,
      starIDeriv hr.le (starRestrict κ r j f) (starIEnd hr.le) = f' j (starIZero hr.le) :=
    fun j ↦ by
      have hc : HasDerivWithinAt (starIExtend hr.le (starRestrict κ r j f))
          (f' j (starIZero hr.le)) (Set.Icc (0 : ℝ) r) (starIEnd hr.le : ℝ) := by
        have hEq : Set.EqOn (starIExtend hr.le (starRestrict κ r j f))
            (fun y : ℝ ↦ f (starOrigin hκ hr.le) + f' j (starIZero hr.le) * y)
            (Set.Icc (0 : ℝ) r) := fun y hy ↦ by
          rw [starIExtend_of_mem hr.le _ hy, haff j ⟨y, hy⟩]
        have hd_aff : HasDerivAt
            (fun y : ℝ ↦ f (starOrigin hκ hr.le) + f' j (starIZero hr.le) * y)
            (f' j (starIZero hr.le)) r :=
          (((hasDerivAt_id r).const_mul (f' j (starIZero hr.le))).const_add
            (f (starOrigin hκ hr.le))).congr_deriv (by ring)
        exact hd_aff.hasDerivWithinAt.congr hEq (hEq (right_mem_Icc.mpr hr.le))
      exact starIDeriv_eq_of_hasDerivWithinAt hr hc
  have harm_eq : ∀ j : Fin κ,
      (1 - q + d * r) * f' j (starIZero hr.le) = -(d * f (starOrigin hκ hr.le)) := fun j ↦ by
    have ha := harm j
    rw [exaCF_arm_def, starISecondDeriv_eq_of_hasDerivWithinAt hr (hf' j) (hf'' j (starIEnd hr.le)),
      hd2_zero j (starIEnd hr.le), hder_const j, haff j (starIEnd hr.le), starIEnd_coe] at ha
    linarith
  have hden_pos : 0 < 1 - q + d * r := by nlinarith [hq.2]
  have hm_eq : ∀ j : Fin κ,
      f' j (starIZero hr.le) = -(d * f (starOrigin hκ hr.le)) / (1 - q + d * r) := fun j ↦
    eq_div_of_mul_eq hden_pos.ne' (by rw [mul_comm]; exact harm_eq j)
  have hcenter_eq : (1 - β) * (-(d * f (starOrigin hκ hr.le)) / (1 - q + d * r)) = 0 := by
    have hc := hcenter
    rw [exaCF_center_def, dite_eq_left hκ, ← starArm_zero hκ hr.le ⟨0, hκ⟩,
      starDeriv2_starArm_eq_of_hasDerivWithinAt hr ⟨f, hf2_mem⟩ (hf' ⟨0, hκ⟩)
        (hf'' ⟨0, hκ⟩ (starIZero hr.le)), hd2_zero ⟨0, hκ⟩ (starIZero hr.le), mul_zero, zero_sub]
      at hc
    have hderiv_k : ∀ k : Fin κ,
        starIDeriv hr.le (starRestrict κ r k f) (starIZero hr.le) =
          -(d * f (starOrigin hκ hr.le)) / (1 - q + d * r) := fun k ↦ by
      rw [starIDeriv_eq_of_hasDerivWithinAt hr (hf' k (starIZero hr.le)), hm_eq k]
    simp_rw [hderiv_k, ← Finset.sum_mul] at hc
    have hαs : ∑ k : Fin κ, α k = 1 - β := by linarith
    rw [hαs] at hc; linarith
  have h1β : 1 - β ≠ 0 := by linarith [hβ.2]
  have hm_zero : -(d * f (starOrigin hκ hr.le)) / (1 - q + d * r) = 0 :=
    (mul_eq_zero.mp hcenter_eq).resolve_left h1β
  have hb_zero : f (starOrigin hκ hr.le) = 0 := by
    have := (div_eq_zero_iff.mp hm_zero).resolve_right hden_pos.ne'
    exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hd.ne'
  ext ⟨v, ⟨j, x⟩, hv⟩
  have hv' : (⟨v, ⟨j, x⟩, hv⟩ : StarGraph κ r) = starArm j x := Subtype.ext hv.symm
  change f ⟨v, ⟨j, x⟩, hv⟩ = 0
  rw [hv', ← starRestrict_apply κ r j f x, haff j x, hm_eq j, hb_zero]
  ring

/-- **Regular Feller boundary with `κ` exit points** (`konkusarchiv.tex`, l. 1189): for
`β ∈ [0, 1)`, `0 ≤ α j`, `β + ∑ α_j = 1`, `q ∈ [0, 1]`, and `0 < d`, `exaCPhi` forms an
`IsFellerBoundaryFamily` and `exaCResolvent` has a `HasRegularFellerBoundary` with `κ` exits. -/
theorem hasRegularFellerBoundary_exaCResolvent {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) :
    IsFellerBoundaryFamily (exaCResolvent κ hκ hr β α q d) (exaCPhi κ hκ hr β α q d) ∧
      HasRegularFellerBoundary (exaCResolvent κ hκ hr β α q d) κ := by
  have hden : 0 < r * d + 1 - q := by nlinarith [hq.2]
  obtain ⟨_, T, ⟨_, hTgen, hTres⟩, _⟩ :=
    existsUnique_fellerSemigroupC_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd.le
  have hker_bot : (exaCGenerator κ r hr β α q d).ker = ⊥ :=
    ker_exaCGenerator_eq_bot hr hβ hα_sum hq hd
  have hker : ∀ f : C(StarGraph κ r, ℝ),
      (∃ lam : ℝ, 0 < lam ∧ lam • exaCResolvent κ hκ hr β α q d lam f = f) → f = 0 :=
    (fixedPoint_eq_zero_iff_ker_eq_bot (by rw [hTres]; exact fun _ _ ↦ rfl)).mpr
      (hTgen.symm ▸ hker_bot)
  have hnt : ∀ j : Fin κ, ∃ lam : ℝ, 0 < lam ∧
      lam • exaCResolvent κ hκ hr β α q d lam (exaCPhi κ hκ hr β α q d j) ≠
        exaCPhi κ hκ hr β α q d j := fun j ↦
    ⟨1, one_pos, fun heq ↦ by
      have h0 : excessiveExitLaw (exaCResolvent κ hκ hr β α q d)
          (exaCPhi κ hκ hr β α q d j) 1 = 0 := by
        rw [excessiveExitLaw_def, heq, sub_self]
      rw [excessiveExitLaw_exaCPhi_eq_exaCEll hκ hr hβ hα_nn hα_sum hq hd.le hden.ne' one_pos j]
        at h0
      have hpos := exaCEll_end_pos hκ hr hβ hα_nn hq hd one_pos j
      rw [h0] at hpos; exact lt_irrefl 0 hpos⟩
  have hfam : IsFellerBoundaryFamily (exaCResolvent κ hκ hr β α q d)
      (exaCPhi κ hκ hr β α q d) :=
    ⟨hker, fun j ↦ isExcessive_exaCPhi hκ hr hβ hα_nn hα_sum hq hd.le hden j, hnt,
      sum_exaCPhi_eq_one hκ hr hβ.2.ne hα_sum hden.ne'⟩
  exact ⟨hfam, ⟨_, hfam⟩⟩

/-- **Repaired `β = 1` nontrivial kernel theorem** (`konkusarchiv.tex`, ll. 1194–1195): when
`β = 1`, `α = 0`, `q ∈ [0, 1]`, and `0 < d`, every function of the form
`f_j(x) = m * x - d⁻¹ * m * (1 - q + d * r)` (`x ∈ [0, r]`) lies in
`(exaCGenerator κ r hr 1 0 q d).ker`, so the kernel is nontrivial. -/
theorem mem_ker_exaCGenerator_of_beta_one {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    (q : ℝ) {d : ℝ} (hd : d ≠ 0) (m : ℝ) :
    let f : C(StarGraph κ r, ℝ) := starGlueMk hκ hr.le fun _ ↦
      ⟨fun x ↦ m * (x : ℝ) - d⁻¹ * m * (1 - q + d * r), by fun_prop⟩
    ∃ hf : f ∈ (exaCGenerator κ r hr 1 0 q d).domain,
      exaCGenerator κ r hr 1 0 q d ⟨f, hf⟩ = 0 := by
  intro f
  let gArms : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ) := fun _ ↦
    ⟨fun x ↦ m * (x : ℝ) - d⁻¹ * m * (1 - q + d * r), by fun_prop⟩
  change ∃ hf : starGlueMk hκ hr.le gArms ∈ (exaCGenerator κ r hr 1 0 q d).domain,
    exaCGenerator κ r hr 1 0 q d ⟨starGlueMk hκ hr.le gArms, hf⟩ = 0
  let F : Fin κ → ℝ → ℝ := fun _ x ↦ m * x - d⁻¹ * m * (1 - q + d * r)
  let F' : Fin κ → ℝ → ℝ := fun _ _ ↦ m
  let F'' : Fin κ → ℝ → ℝ := fun _ _ ↦ 0
  have h1 : ∀ j : Fin κ, ∀ x ∈ Set.Icc (0 : ℝ) r, HasDerivAt (F j) (F' j x) x := fun _ x _ ↦ by
    simpa [F, F'] using
      (((hasDerivAt_id x).const_mul m).sub_const (d⁻¹ * m * (1 - q + d * r))).congr_deriv
        (by ring)
  obtain ⟨hf2, hd2, hcent, harm⟩ := exaC2Domain_calculus_of_hasDerivAt hκ hr F F' F''
    (fun j x hx ↦ (starGlueMk_starArm hκ hr.le gArms (fun _ _ ↦ rfl) j ⟨x, hx⟩).symm)
    h1 (fun _ x _ ↦ hasDerivAt_const x _) (fun _ ↦ continuousOn_const) (fun _ _ ↦ rfl)
  have hc0 : exaCF_center hr 1 0 ⟨starGlueMk hκ hr.le gArms, hf2⟩ = 0 := by
    rw [hcent 1 0]; simp [F'']
  have ha0 : ∀ j : Fin κ, exaCF_arm hr q d j ⟨starGlueMk hκ hr.le gArms, hf2⟩ = 0 := fun j ↦ by
    rw [harm q d j]; dsimp only [F'', F', F]; field_simp [hd]; ring
  refine ⟨⟨hf2, hc0, ha0⟩, ?_⟩
  ext ⟨v, ⟨j, x⟩, hv⟩
  have hv' : (⟨v, ⟨j, x⟩, hv⟩ : StarGraph κ r) = starArm j x := Subtype.ext hv.symm
  rw [hv', exaCGenerator_apply, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply,
    show (⟨starGlueMk hκ hr.le gArms, hf2⟩ : exaC2Domain κ r hr) =
      ⟨starGlueMk hκ hr.le gArms, hf2⟩ from rfl,
    hd2 j x]
  simp [F'']

/-- Nontriviality `(exaCGenerator κ r hr 1 0 q d).ker ≠ ⊥` for `β = 1` when `d ≠ 0` and `0 < κ`. -/
theorem ker_exaCGenerator_ne_bot_of_beta_one {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    (q : ℝ) {d : ℝ} (hd : d ≠ 0) :
    (exaCGenerator κ r hr 1 0 q d).ker ≠ ⊥ := by
  obtain ⟨hf, hAf⟩ := mem_ker_exaCGenerator_of_beta_one hκ hr q hd 1
  let gArms : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ) := fun _ ↦
    ⟨fun x ↦ (1 : ℝ) * (x : ℝ) - d⁻¹ * 1 * (1 - q + d * r), by fun_prop⟩
  let f : C(StarGraph κ r, ℝ) := starGlueMk hκ hr.le gArms
  have hf_ker : f ∈ (exaCGenerator κ r hr 1 0 q d).ker :=
    LinearPMap.mem_ker_iff.mpr ⟨⟨f, hf⟩, rfl, hAf⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hval0 := congrArg (fun g : C(StarGraph κ r, ℝ) ↦ g (starOrigin hκ hr.le)) h0
    have hvalr := congrArg (fun g : C(StarGraph κ r, ℝ) ↦
      g (starArm ⟨0, hκ⟩ (starIEnd hr.le))) h0
    dsimp only [f] at hval0 hvalr
    rw [starGlueMk_starOrigin hκ hr.le gArms (fun _ _ ↦ rfl)] at hval0
    rw [starGlueMk_starArm hκ hr.le gArms (fun _ _ ↦ rfl)] at hvalr
    simp only [gArms, starIZero_coe, starIEnd_coe, ContinuousMap.coe_mk, ContinuousMap.zero_apply]
      at hval0 hvalr
    linarith [hr.ne']
  intro hbot; rw [hbot] at hf_ker; exact hf_ne ((Submodule.mem_bot ℝ).mp hf_ker)

/-- **Erratum counterexample for the `β = 1` kernel formula** (`konkusarchiv.tex`, l. 1195):
for `m = 1`, `q = 0`, `d = 1`, `r = 2`, the printed formula
`f_j^{src}(x) = m x - d⁻¹(1 - q + d m) r` gives `f_j^{src}(x) = x - 4`, which yields
`F_j f^{src} = -1 ≠ 0` and therefore fails to lie in `exaCDomain`. -/
theorem exaC_beta_one_erratum_fails_boundary {κ : ℕ} (hκ : 0 < κ) :
    let r : ℝ := 2; let q : ℝ := 0; let d : ℝ := 1; let m : ℝ := 1
    let hr : 0 < r := by norm_num
    let f_src : C(StarGraph κ r, ℝ) := starGlueMk hκ hr.le fun _ ↦
      ⟨fun x ↦ m * (x : ℝ) - d⁻¹ * (1 - q + d * m) * r, by fun_prop⟩
    f_src ∉ exaCDomain κ r hr 1 0 q d := by
  intro r q d m hr
  let gArms : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ) := fun _ ↦
    ⟨fun x ↦ m * (x : ℝ) - d⁻¹ * (1 - q + d * m) * r, by fun_prop⟩
  change starGlueMk hκ hr.le gArms ∉ exaCDomain κ r hr 1 0 q d
  intro hmem
  obtain ⟨hf2, _, harm⟩ := mem_exaCDomain_iff.mp hmem
  let F : Fin κ → ℝ → ℝ := fun _ x ↦ m * x - d⁻¹ * (1 - q + d * m) * r
  let F' : Fin κ → ℝ → ℝ := fun _ _ ↦ m
  let F'' : Fin κ → ℝ → ℝ := fun _ _ ↦ 0
  have h1 : ∀ j : Fin κ, ∀ x ∈ Set.Icc (0 : ℝ) r, HasDerivAt (F j) (F' j x) x := fun _ x _ ↦ by
    simpa [F, F'] using
      (((hasDerivAt_id x).const_mul m).sub_const (d⁻¹ * (1 - q + d * m) * r)).congr_deriv
        (by ring)
  obtain ⟨hf2', _, _, harm'⟩ := exaC2Domain_calculus_of_hasDerivAt hκ hr F F' F''
    (fun j x hx ↦ (starGlueMk_starArm hκ hr.le gArms (fun _ _ ↦ rfl) j ⟨x, hx⟩).symm)
    h1 (fun _ x _ ↦ hasDerivAt_const x _) (fun _ ↦ continuousOn_const) (fun _ _ ↦ rfl)
  have h0 := harm ⟨0, hκ⟩
  rw [show (⟨starGlueMk hκ hr.le gArms, hf2⟩ : exaC2Domain κ r hr) =
      ⟨starGlueMk hκ hr.le gArms, hf2'⟩ from rfl,
    harm' q d ⟨0, hκ⟩] at h0
  dsimp only [F'', F', F, r, q, d, m] at h0
  norm_num at h0

/-- Two-component state-space family indexing `Fin κ` (`false`) and `StarGraph κ r` (`true`). -/
def exaCPart (κ : ℕ) (r : ℝ) : Bool → Type := Bool.rec (Fin κ) (StarGraph κ r)

@[reducible] instance (κ : ℕ) (r : ℝ) (b : Bool) : TopologicalSpace (exaCPart κ r b) :=
  Bool.rec (motive := fun b ↦ TopologicalSpace (exaCPart κ r b))
    (inferInstance : TopologicalSpace (Fin κ)) (inferInstance : TopologicalSpace (StarGraph κ r)) b

instance (κ : ℕ) (r : ℝ) (b : Bool) : CompactSpace (exaCPart κ r b) :=
  Bool.rec (motive := fun b ↦ CompactSpace (exaCPart κ r b))
    (inferInstance : CompactSpace (Fin κ)) (inferInstance : CompactSpace (StarGraph κ r)) b

@[reducible] instance (κ : ℕ) (r : ℝ) (b : Bool) : MeasurableSpace (exaCPart κ r b) :=
  Bool.rec (motive := fun b ↦ MeasurableSpace (exaCPart κ r b))
    (inferInstance : MeasurableSpace (Fin κ)) (inferInstance : MeasurableSpace (StarGraph κ r)) b

instance (κ : ℕ) (r : ℝ) (b : Bool) : OpensMeasurableSpace (exaCPart κ r b) :=
  Bool.rec (motive := fun b ↦ OpensMeasurableSpace (exaCPart κ r b))
    (inferInstance : OpensMeasurableSpace (Fin κ))
    (inferInstance : OpensMeasurableSpace (StarGraph κ r)) b

instance (κ : ℕ) (r : ℝ) (b : Bool) : MeasurableSingletonClass (exaCPart κ r b) :=
  Bool.rec (motive := fun b ↦ MeasurableSingletonClass (exaCPart κ r b))
    (inferInstance : MeasurableSingletonClass (Fin κ))
    (inferInstance : MeasurableSingletonClass (StarGraph κ r)) b

/-- Topological equivalence between `StarGraph κ r ⊕ Fin κ` and `Σ b : Bool, exaCPart κ r b`. -/
def exaCSigmaEquiv (κ : ℕ) (r : ℝ) : StarGraph κ r ⊕ Fin κ ≃ₜ Σ b : Bool, exaCPart κ r b where
  toFun := Sum.elim (fun v ↦ ⟨true, v⟩) (fun k ↦ ⟨false, k⟩)
  invFun := fun ⟨b, z⟩ ↦ match b, z with | true, v => Sum.inl v | false, k => Sum.inr k
  left_inv := by rintro (v | k) <;> rfl
  right_inv := by rintro ⟨true | false, z⟩ <;> rfl
  continuous_toFun :=
    Continuous.sumElim (@continuous_sigmaMk _ (exaCPart κ r) _ true)
      (@continuous_sigmaMk _ (exaCPart κ r) _ false)
  continuous_invFun := continuous_sigma fun
    | true => continuous_inl
    | false => continuous_inr

/-- Zero-generator resolvent `λ⁻¹ I` on `C(Fin κ, ℝ)` for `λ > 0`. -/
def finZeroResolvent (κ : ℕ) (lam : ℝ) : C(Fin κ, ℝ) →L[ℝ] C(Fin κ, ℝ) :=
  if 0 < lam then lam⁻¹ • ContinuousLinearMap.id ℝ C(Fin κ, ℝ) else 0

private lemma isFellerResolvent_finZeroResolvent (κ : ℕ) :
    IsFellerResolvent (finZeroResolvent κ) := by
  refine ⟨fun lam hlam ↦ ?_, fun lam mu hlam hmu ↦ ?_, fun f ↦ ?_, fun lam hlam ↦ ?_⟩
  · simp only [finZeroResolvent, hlam, ↓reduceIte]
    intro f hf; rw [ContinuousMap.zero_le_iff]; intro k
    simpa using mul_nonneg (inv_nonneg.mpr hlam.le) (ContinuousMap.zero_le_iff.mp hf k)
  · simp only [finZeroResolvent, hlam, hmu, ↓reduceIte]
    ext f k; simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    field_simp [hlam.ne', hmu.ne']
  · have hev : (fun lam : ℝ ↦ lam • finZeroResolvent κ lam f) =ᶠ[atTop] fun _ ↦ f := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam (hlam : 0 < lam)
      simp only [finZeroResolvent, hlam, ↓reduceIte, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    exact tendsto_const_nhds.congr' hev.symm
  · simp only [finZeroResolvent, hlam, ↓reduceIte, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    exact le_rfl

/-- Equivalence between `exaCConcatResolvent` on `StarGraph κ r ⊕ Fin κ` and
`concatResolvent` on `Σ b : Bool, exaCPart κ r b` when `0 < d` and
`0 ≤ dtilde j ≤ d`. -/
theorem exaCConcatResolvent_eq_concatResolvent {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} {dtilde : Fin κ → ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d)
    (hdt : ∀ j : Fin κ, dtilde j ∈ Set.Icc (0 : ℝ) d) {lam : ℝ} (hlam : 0 < lam)
    (g : C(StarGraph κ r ⊕ Fin κ, ℝ)) (z : StarGraph κ r ⊕ Fin κ) :
    let κ_exit : Bool → ℕ := Bool.rec 0 κ
    let R : ∀ b, ℝ → C(exaCPart κ r b, ℝ) →L[ℝ] C(exaCPart κ r b, ℝ) :=
      Bool.rec (motive := fun b ↦ ℝ → C(exaCPart κ r b, ℝ) →L[ℝ] C(exaCPart κ r b, ℝ))
        (finZeroResolvent κ) (exaCResolvent κ hκ hr β α q d)
    let ℓ : ∀ b, Fin (κ_exit b) → ℝ → C(exaCPart κ r b, ℝ) :=
      Bool.rec (motive := fun b ↦ Fin (κ_exit b) → ℝ → C(exaCPart κ r b, ℝ))
        (fun j ↦ Fin.elim0 j) (fun j t ↦ exaCEll κ hκ hr β α q d t j)
    let μ : (Σ b, Fin (κ_exit b)) → Measure (Σ b, exaCPart κ r b) := fun
      | ⟨true, j⟩ => ((dtilde j / d).toNNReal : ℝ≥0) • Measure.dirac ⟨false, j⟩
      | ⟨false, j⟩ => Fin.elim0 j
    let instF : ∀ m, IsFiniteMeasure (μ m) := fun
      | ⟨true, _⟩ => inferInstance
      | ⟨false, j⟩ => Fin.elim0 j
    exaCConcatResolvent κ hκ hr β α q d dtilde lam g z =
      @concatResolvent Bool _ (exaCPart κ r) _ _ _ _ κ_exit R ℓ μ instF lam
        (g.comp (exaCSigmaEquiv κ r).symm) (exaCSigmaEquiv κ r z) := by
  intro κ_exit R ℓ μ instF
  have hR_all : ∀ b, IsFellerResolvent (R b) := by
    rintro (false | true)
    · exact isFellerResolvent_finZeroResolvent κ
    · exact (existsUnique_fellerSemigroupC_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd.le).1
  have hμ_le : ∀ m, μ m Set.univ ≤ 1 := by
    rintro ⟨false | true, j⟩
    · exact Fin.elim0 j
    · simpa [μ, smul_apply] using Real.toNNReal_le_one.mpr (div_le_one_of_le₀ (hdt j).2 hd.le)
  have hℓ_nn : ∀ b j, 0 ≤ ℓ b j lam := fun b j ↦ by
    cases b
    · exact Fin.elim0 j
    · exact exaCEll_nonneg hκ hr hβ hα_nn hq hd.le hlam j
  have hℓ_sum : ∀ b, ∑ j : Fin (κ_exit b), ℓ b j lam = lifetimeExitLaw (R b) lam := by
    rintro (false | true)
    · refine ContinuousMap.ext fun k ↦ ?_
      change (0 : C(Fin κ, ℝ)) k = lifetimeExitLaw (finZeroResolvent κ) lam k
      rw [lifetimeExitLaw_def]
      simp only [finZeroResolvent, hlam, ↓reduceIte, smul_apply, ContinuousLinearMap.id_apply,
        smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, sub_self]
    · exact (lifetimeExitLaw_exaCResolvent hκ hr hβ hα_nn hα_sum hq hd.le hlam).symm
  let f : C(Σ b, exaCPart κ r b, ℝ) := g.comp (exaCSigmaEquiv κ r).symm
  have hop_sigma : OpensMeasurableSpace (Σ b, exaCPart κ r b) :=
    opensMeasurableSpace_sigma (exaCPart κ r)
  have hN0 : ∀ u : (Σ b, Fin (κ_exit b)) → ℝ,
      @concatConsistencyOp Bool _ (exaCPart κ r) _ _ _ _ κ_exit ℓ μ instF lam u = 0 := fun u ↦ by
    ext ⟨b, j⟩; cases b
    · exact Fin.elim0 j
    · rw [@concatConsistencyOp_apply Bool _ (exaCPart κ r) _ _ _ _ κ_exit ℓ μ instF lam u
        ⟨true, j⟩, Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      cases b'
      · exact Finset.sum_eq_zero fun m _ ↦ Fin.elim0 m
      · refine Finset.sum_eq_zero fun m _ ↦ ?_
        let j' : exaCPart κ r false := j
        have hsm : StronglyMeasurable (sigmaExtend (exaCPart κ r) true (ℓ true m lam)) :=
          (@Continuous.measurable _ _ _ _ hop_sigma _ _ _ _
            (sigmaExtend (exaCPart κ r) true (ℓ true m lam)).continuous).stronglyMeasurable
        change u ⟨true, m⟩ * ∫ p, sigmaExtend (exaCPart κ r) true (ℓ true m lam) p
              ∂(((dtilde j / d).toNNReal : ℝ≥0) • Measure.dirac ⟨false, j'⟩) = 0
        rw [integral_smul_nnreal_measure, integral_dirac' _ ⟨false, j'⟩ hsm,
          sigmaExtend_apply_ne (exaCPart κ r) (ℓ true m lam) j' Bool.false_ne_true, smul_zero,
          mul_zero]
  have hcoeff : @concatCoeff Bool _ (exaCPart κ r) _ _ _ _ κ_exit R ℓ μ instF lam f =
      @concatRHS Bool _ (exaCPart κ r) _ _ _ _ κ_exit R μ instF lam f := by
    obtain ⟨u, ⟨hu_eq, hu_inv, _⟩, _⟩ := @existsUnique_concatConsistency Bool _ (exaCPart κ r)
      _ _ _ _ κ_exit R ℓ μ instF hR_all hμ_le lam hlam hℓ_nn hℓ_sum
      (@concatRHS Bool _ (exaCPart κ r) _ _ _ _ κ_exit R μ instF lam f)
    rw [concatCoeff_def, ← hu_inv, hu_eq, hN0, add_zero]
  have hdu_true : ∀ v : StarGraph κ r,
      disjointUnionResolvent (S := exaCPart κ r) R lam f ⟨true, (v : exaCPart κ r true)⟩ =
        exaCResolvent κ hκ hr β α q d lam (starSumRestrictLeft κ r g) v := fun v ↦ by
    rw [disjointUnionResolvent_apply_sigmaMk (S := exaCPart κ r) R lam f true
      (v : exaCPart κ r true)]
    dsimp only [R]; congr 1
  have hdu_false : ∀ k : Fin κ,
      disjointUnionResolvent (S := exaCPart κ r) R lam f ⟨false, (k : exaCPart κ r false)⟩ =
        g (Sum.inr k) / lam := fun k ↦ by
    rw [disjointUnionResolvent_apply_sigmaMk (S := exaCPart κ r) R lam f false
      (k : exaCPart κ r false)]
    dsimp only [R]
    simp only [finZeroResolvent, hlam, ↓reduceIte]
    change lam⁻¹ * g (Sum.inr k) = g (Sum.inr k) / lam
    ring
  have hrhs : ∀ j : Fin κ,
      @concatRHS Bool _ (exaCPart κ r) _ _ _ _ κ_exit R μ instF lam f ⟨true, j⟩ =
        (dtilde j / d) * (g (Sum.inr j) / lam) := fun j ↦ by
    rw [@concatRHS_apply Bool _ (exaCPart κ r) _ _ _ _ κ_exit R μ instF lam f ⟨true, j⟩]
    let j' : exaCPart κ r false := j
    have hsm : StronglyMeasurable (disjointUnionResolvent (S := exaCPart κ r) R lam f) :=
      (@Continuous.measurable _ _ _ _ hop_sigma _ _ _ _
        (disjointUnionResolvent (S := exaCPart κ r) R lam f).continuous).stronglyMeasurable
    change ∫ p, disjointUnionResolvent (S := exaCPart κ r) R lam f p
          ∂(((dtilde j / d).toNNReal : ℝ≥0) • Measure.dirac ⟨false, j'⟩) = _
    rw [integral_smul_nnreal_measure, integral_dirac' _ ⟨false, j'⟩ hsm, hdu_false j,
      NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (div_nonneg (hdt j).1 hd.le)]
  rw [concatResolvent_apply, hcoeff, ContinuousMap.add_apply, ContinuousMap.coe_sum,
    Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_bool]
  dsimp only [κ_exit]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ContinuousMap.smul_apply,
    smul_eq_mul]
  rcases z with v | k
  · let v' : exaCPart κ r true := v
    change exaCConcatResolvent κ hκ hr β α q d dtilde lam g (Sum.inl v) =
      disjointUnionResolvent (S := exaCPart κ r) R lam f ⟨true, v'⟩ +
        ∑ j : Fin κ, @concatRHS Bool _ (exaCPart κ r) _ _ _ _ κ_exit R μ instF lam f ⟨true, j⟩ *
          sigmaExtend (exaCPart κ r) true (ℓ true j lam) ⟨true, v'⟩
    rw [exaCConcatResolvent_eq_ell hκ hr β α q hd.ne' dtilde hlam g v, hdu_true v,
      exaCConcatResolvent_of_pos κ hκ hr β α q d dtilde hlam]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrhs j, exaCConcatResolventOp_apply_inr,
      sigmaExtend_apply_same (exaCPart κ r) true (ℓ true j lam) v']
    dsimp only [ℓ]
    rfl
  · let k' : exaCPart κ r false := k
    change exaCConcatResolvent κ hκ hr β α q d dtilde lam g (Sum.inr k) =
      disjointUnionResolvent (S := exaCPart κ r) R lam f ⟨false, k'⟩ +
        ∑ j : Fin κ, @concatRHS Bool _ (exaCPart κ r) _ _ _ _ κ_exit R μ instF lam f ⟨true, j⟩ *
          sigmaExtend (exaCPart κ r) true (ℓ true j lam) ⟨false, k'⟩
    rw [hdu_false k, exaCConcatResolvent_of_pos κ hκ hr β α q d dtilde hlam,
      exaCConcatResolventOp_apply_inr]
    simp only [sigmaExtend_apply_ne (exaCPart κ r) (ℓ true _ lam) k' Bool.false_ne_true, mul_zero,
      Finset.sum_const_zero, add_zero]

end ExitLawsAndBoundary

end Papers.arxiv_2204_09354

end
