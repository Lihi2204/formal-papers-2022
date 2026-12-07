module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03111.EuclideanTrigVSystems

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Mirror Residue Identity and Lemma 2.4 for Euclidean Trigonometric V-Systems

This module formalizes the complex cotangent residue analysis and **Lemma 2.4** of Section 2 of
Maali Alkadhem and Misha Feigin, *Commutativity equations and their trigonometric solutions*
(`arXiv:2210.03111v1`), under standard Lean axioms:

1. Complex cotangent periodicity, simple-pole residue $\lim_{\varepsilon \to 0} \varepsilon
   \cot(k \varepsilon) = k^{-1}$, and asymptotic ray limits $\cot(z_0 - i t w) \to \pm i$ as
   $t \to +\infty$.
2. Mirror residue identity along a hyperplane $\sin(\alpha, y) = 0$ for the cotangent bivector sum
   `\eqref{identity 1 for FF}` under non-vanishing collinear weights $C_\delta^{\alpha_0} \neq 0$.
3. **Lemma 2.4** (`\label{iden 2.FF.with collinear vectors}`): vanishing of the cotangent bivector
   sum together with $C_\delta^{\alpha_0} \neq 0$ implies that $(\mathcal{A}, c)$ is a Euclidean
   trigonometric $\vee$-system.

## Main declarations

- `Papers.«arxiv-2210.03111».cotangentBivectorSum_mirror_residue_at`: localized mirror residue
  identity along $\sin(\alpha, y) = 0$ requiring $C_\delta^{\alpha_0} \neq 0$ on $\delta_\alpha$.
- `Papers.«arxiv-2210.03111».cotangentBivectorSum_mirror_residue`: mirror residue identity under
  `HasNonzeroCollinearWeights`.
- `Papers.«arxiv-2210.03111».isEuclideanTrigVSystem_of_cotangentBivectorSum`: Lemma 2.4
  (`\label{iden 2.FF.with collinear vectors}`).
- `Papers.«arxiv-2210.03111».isEuclideanTrigVSystem_of_satisfiesCommutativityOn`: forward `(1)`
  implication from commutativity equations to `IsEuclideanTrigVSystem`.

## Source correspondence

- Lemma 2.4 `\label{iden 2.FF.with collinear vectors}`
  (`main.tex:393-409`)
-/

public section

namespace Papers.arxiv_2210_03111

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

/-! ### Complex Cotangent Asymptotics, Periodicity, and Simple-Pole Residues -/

section CotangentAnalysis

/-- Oddness $\cot(-z) = -\cot z$ of the complex cotangent. -/
theorem cot_neg (z : ℂ) : Complex.cot (-z) = -Complex.cot z := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin,
    Complex.cos_neg, Complex.sin_neg, div_neg]

/-- Finite-sum limit theorem for `Filter.Tendsto`. -/
theorem tendsto_sum_finset {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (tendsto_const_nhds (x := (0 : β)))
  | insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact (hf i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum continuity theorem for `ContinuousAt`. -/
theorem continuousAt_sum_finset {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace α]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {x : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a ↦ ∑ i ∈ s, f i a) x :=
  tendsto_sum_finset s hf

/-- Vanishing of $\alpha \wedge \beta$ for collinear vectors. -/
theorem wedge2_eq_zero_of_isCollinear {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u v : V} (h : IsCollinear u v) : wedge2 u v = 0 := by
  rcases (isCollinear_iff u v).mp h with ⟨k, _, rfl⟩
  rw [wedge2_smul_left, wedge2_self, smul_zero]

private lemma cot_eq_I_mul_exp_neg {z : ℂ}
    (hw : 1 - Complex.exp (-2 * Complex.I * z) ≠ 0) :
    Complex.cot z =
      Complex.I * (1 + Complex.exp (-2 * Complex.I * z)) /
        (1 - Complex.exp (-2 * Complex.I * z)) := by
  set w := Complex.exp (-2 * Complex.I * z)
  have hc := Complex.cot_eq_exp_ratio (-z)
  have hzw : Complex.exp (2 * Complex.I * -z) = w := by dsimp [w]; ring_nf
  rw [cot_neg, hzw] at hc
  rw [neg_eq_iff_eq_neg.mp hc]
  field_simp [hw, Complex.I_ne_zero]
  ring_nf; rw [Complex.I_sq]; ring

private lemma cot_eq_I_add_two_I_exp_neg {z : ℂ}
    (hw : 1 - Complex.exp (-2 * Complex.I * z) ≠ 0) :
    Complex.cot z =
      Complex.I +
        2 * Complex.I * Complex.exp (-2 * Complex.I * z) /
          (1 - Complex.exp (-2 * Complex.I * z)) := by
  have hc := cot_eq_I_mul_exp_neg hw
  let w := Complex.exp (-2 * Complex.I * z)
  have hw' : 1 - w ≠ 0 := hw
  have hc' : Complex.cot z = Complex.I * (1 + w) / (1 - w) := hc
  change Complex.cot z = Complex.I + 2 * Complex.I * w / (1 - w)
  rw [hc']
  field_simp [hw']
  ring

/-- A complex number with nonzero imaginary part is not a zero of $\sin$. -/
theorem sin_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Complex.sin z ≠ 0 := by
  intro h0
  rcases Complex.sin_eq_zero_iff.mp h0 with ⟨k, hk⟩
  apply hz
  rw [hk]
  simp

private lemma one_sub_exp_neg_two_I_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    1 - Complex.exp (-2 * Complex.I * z) ≠ 0 := by
  intro h0
  have heq : Complex.exp (-2 * Complex.I * z) = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖Complex.exp (-2 * Complex.I * z)‖ = 1 := by rw [heq, norm_one]
  rw [Complex.norm_exp] at hnorm
  have hre : (-2 * Complex.I * z).re = 0 :=
    Real.exp_injective (by simpa only [Real.exp_zero] using hnorm)
  have him : (-2 * Complex.I * z).re = 2 * z.im := by simp
  exact hz (by linarith)

/-- Uniform bound $\|\cot z\| \le 3$ away from the real axis ($|\mathrm{Im}\, z| \ge 1$). -/
theorem norm_cot_le_three_of_one_le_abs_im {z : ℂ} (hz : 1 ≤ |z.im|) :
    ‖Complex.cot z‖ ≤ 3 := by
  have haux : ∀ w : ℂ, w.im ≤ -1 → ‖Complex.cot w‖ ≤ 3 := fun w hw ↦ by
    set q := Complex.exp (-2 * Complex.I * w)
    have hq1 : 1 - q ≠ 0 :=
      one_sub_exp_neg_two_I_ne_zero_of_im_ne_zero (by linarith)
    have hq_norm : ‖q‖ ≤ 1 / 2 := by
      have hre : (-2 * Complex.I * w).re ≤ -2 := by
        have h1 : (-2 * Complex.I * w).re = 2 * w.im := by simp
        linarith
      have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have hexp_neg2 : Real.exp (-2) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) hexp2
      exact (Complex.norm_exp (-2 * Complex.I * w)).le.trans
        ((Real.exp_le_exp.mpr hre).trans hexp_neg2)
    have hnum : ‖Complex.I * (1 + q)‖ ≤ 3 / 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      linarith [norm_add_le (1 : ℂ) q, norm_one (α := ℂ)]
    have hden : 1 / 2 ≤ ‖1 - q‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) q
      rw [norm_one] at htri
      linarith
    rw [cot_eq_I_mul_exp_neg hq1, norm_div]
    calc ‖Complex.I * (1 + q)‖ / ‖1 - q‖
        ≤ (3 / 2) / (1 / 2) :=
          div_le_div₀ (by norm_num) hnum (by norm_num) hden
      _ = 3 := by norm_num
  rcases le_abs.mp hz with hpos | hneg
  · have hm : (-z).im ≤ -1 := by rw [Complex.neg_im]; linarith
    simpa [cot_neg, norm_neg] using haux (-z) hm
  · exact haux z (by linarith)

/-- Periodicity $\cot(z + k \pi) = \cot z$ for all $z \in \mathbb{C}$ and $k \in \mathbb{Z}$. -/
theorem cot_add_int_mul_pi (z : ℂ) (k : ℤ) :
    Complex.cot (z + (k : ℂ) * Real.pi) = Complex.cot z := by
  have h1 : ∀ (w : ℂ) (n : ℕ), Complex.cot (w + (n : ℂ) * Real.pi) = Complex.cot w := by
    intro w n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : w + ((n + 1 : ℕ) : ℂ) * Real.pi = (w + (n : ℂ) * Real.pi) + Real.pi := by
        push_cast; ring
      rw [hstep, Complex.cot_eq_cos_div_sin, Complex.cos_add_pi, Complex.sin_add_pi,
        neg_div_neg_eq, ← Complex.cot_eq_cos_div_sin, ih]
  cases k with
  | ofNat n => simpa using h1 z n
  | negSucc n =>
    have hshift := congrArg Complex.cot
      (show (z + (Int.negSucc n : ℂ) * Real.pi) + ((n + 1 : ℕ) : ℂ) * Real.pi = z by
        push_cast; ring)
    exact (h1 (z + (Int.negSucc n : ℂ) * Real.pi) (n + 1)).symm.trans hshift

/-- Simple-pole residue $\lim_{\varepsilon \to 0} \varepsilon \cot(k \varepsilon) = k^{-1}$ for
$k \in \mathbb{C}^\times$ ($\varepsilon \neq 0$). -/
theorem tendsto_mul_cot_nhdsNE_zero {k : ℂ} (hk : k ≠ 0) :
    Tendsto (fun ε : ℂ ↦ ε * Complex.cot (k * ε)) (𝓝[≠] 0) (𝓝 k⁻¹) := by
  have hslope : Tendsto (fun w : ℂ ↦ w⁻¹ * Complex.sin w) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (Complex.hasDerivAt_sin 0).tendsto_slope_zero
  have hmul_ne : Tendsto (fun ε : ℂ ↦ k * ε) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by
        have hc : ContinuousAt (fun ε : ℂ ↦ k * ε) 0 :=
          (continuous_const.mul continuous_id).continuousAt
        simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto,
        eventually_nhdsWithin_of_forall fun ε hε ↦ mul_ne_zero hk hε⟩
  have hsin_lim : Tendsto (fun ε : ℂ ↦ (k * ε)⁻¹ * Complex.sin (k * ε)) (𝓝[≠] 0) (𝓝 1) :=
    hslope.comp hmul_ne
  have hcos_lim : Tendsto (fun ε : ℂ ↦ Complex.cos (k * ε)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℂ ↦ Complex.cos (k * ε)) 0 :=
      Complex.continuous_cos.continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
  have hcomb : Tendsto
      (fun ε : ℂ ↦ k⁻¹ * Complex.cos (k * ε) * ((k * ε)⁻¹ * Complex.sin (k * ε))⁻¹)
      (𝓝[≠] 0) (𝓝 (k⁻¹ * 1 * 1⁻¹)) :=
    ((tendsto_const_nhds.mul hcos_lim).mul (hsin_lim.inv₀ one_ne_zero))
  rw [mul_one, inv_one, mul_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hkε : k * ε ≠ 0 := mul_ne_zero hk hε
  rw [Complex.cot_eq_cos_div_sin]
  by_cases hs : Complex.sin (k * ε) = 0
  · simp [hs]
  · field_simp [hk, hε, hs]

private lemma re_neg_two_I_mul (u : ℂ) : (-2 * Complex.I * u).re = 2 * u.im := by
  simp

private lemma im_I_mul_real_mul (t : ℝ) (w : ℂ) :
    (Complex.I * (t : ℂ) * w).im = t * w.re := by
  rw [mul_assoc]
  simp

private lemma tendsto_exp_neg_two_I_ray {z₀ w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-2 * Complex.I * (z₀ - Complex.I * (t : ℂ) * w)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hre : ∀ t : ℝ,
      (-2 * Complex.I * (z₀ - Complex.I * (t : ℂ) * w)).re =
        2 * z₀.im + t * (-2 * w.re) := fun t ↦ by
    rw [re_neg_two_I_mul, Complex.sub_im, im_I_mul_real_mul]
    ring
  simp_rw [Complex.norm_exp, hre]
  refine Real.tendsto_exp_atBot.comp ?_
  exact tendsto_atBot_add_const_left _ (2 * z₀.im)
    (tendsto_id.atTop_mul_const_of_neg (by linarith))

/-- Asymptotic limit $\lim_{t \to +\infty} \cot(z_0 - i t w) = \pm i$ according to the sign of
$\mathrm{Re}(w) \neq 0$. -/
theorem tendsto_cot_sub_I_mul_atTop {z₀ w : ℂ} (hw : w.re ≠ 0) :
    Tendsto (fun t : ℝ ↦ Complex.cot (z₀ - Complex.I * (t : ℂ) * w)) atTop
      (𝓝 (if 0 < w.re then Complex.I else -Complex.I)) := by
  have hpos_case : ∀ u₀ v : ℂ, 0 < v.re →
      Tendsto (fun t : ℝ ↦ Complex.cot (u₀ - Complex.I * (t : ℂ) * v))
        atTop (𝓝 Complex.I) := by
    intro u₀ v hv
    have hexp := tendsto_exp_neg_two_I_ray (z₀ := u₀) hv
    have hnum : Tendsto
        (fun t : ℝ ↦
          Complex.I * (1 + Complex.exp (-2 * Complex.I * (u₀ - Complex.I * (t : ℂ) * v))))
        atTop (𝓝 (Complex.I * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hexp)
    have hden : Tendsto
        (fun t : ℝ ↦ 1 - Complex.exp (-2 * Complex.I * (u₀ - Complex.I * (t : ℂ) * v)))
        atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    have hrat := hnum.div hden (by norm_num)
    simp only [add_zero, sub_zero, mul_one, div_one] at hrat
    have hev_ne : ∀ᶠ t : ℝ in atTop,
        1 - Complex.exp (-2 * Complex.I * (u₀ - Complex.I * (t : ℂ) * v)) ≠ 0 :=
      hden.eventually_ne (by norm_num)
    refine hrat.congr' ?_
    filter_upwards [hev_ne] with t ht
    exact (cot_eq_I_mul_exp_neg ht).symm
  split_ifs with hpos
  · exact hpos_case z₀ w hpos
  · have hw_neg : 0 < (-w).re := by
      have hlt : w.re < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw
      rw [Complex.neg_re]; linarith
    have hneg := (hpos_case (-z₀) (-w) hw_neg).neg
    refine hneg.congr fun t ↦ ?_
    have harg : -z₀ - Complex.I * (t : ℂ) * (-w) = -(z₀ - Complex.I * (t : ℂ) * w) := by ring
    rw [harg, cot_neg, neg_neg]

/-- Along any ray $x_0 - i t u$ with $\mathrm{Re}(\alpha, u) \neq 0$ for all
$\alpha \in \mathcal{A}$, points eventually lie in `TrigRegDomain`. -/
theorem eventually_ray_mem_trigRegDomain {N : ℕ} {A : Finset (Fin N → ℂ)}
    (x₀ : Fin N → ℂ) {u : Fin N → ℂ} (hu : ∀ α ∈ A, (stdComplexBilin N α u).re ≠ 0) :
    ∀ᶠ t : ℝ in atTop,
      x₀ + (-Complex.I * (t : ℂ)) • u ∈ TrigRegDomain (stdComplexBilin N) A := by
  have hall : ∀ α ∈ A, ∀ᶠ t : ℝ in atTop,
      (stdComplexBilin N α (x₀ + (-Complex.I * (t : ℂ)) • u)).im ≠ 0 := by
    intro α hα
    have him_eq : ∀ t : ℝ,
        (stdComplexBilin N α (x₀ + (-Complex.I * (t : ℂ)) • u)).im =
          (stdComplexBilin N α x₀).im - t * (stdComplexBilin N α u).re := fun t ↦ by
      have h1 : stdComplexBilin N α (x₀ + (-Complex.I * (t : ℂ)) • u) =
          stdComplexBilin N α x₀ - Complex.I * (t : ℂ) * stdComplexBilin N α u := by
        rw [map_add, map_smul, smul_eq_mul]; ring
      rw [h1, Complex.sub_im, im_I_mul_real_mul]
    have hre_ne := hu α hα
    rcases lt_or_gt_of_ne hre_ne with hlt | hgt
    · filter_upwards [Filter.eventually_gt_atTop
        (max 0 (-(stdComplexBilin N α x₀).im / -(stdComplexBilin N α u).re))] with t ht
      rw [him_eq]
      have hpos : 0 < -(stdComplexBilin N α u).re := by linarith
      have ht2 : -(stdComplexBilin N α x₀).im / -(stdComplexBilin N α u).re < t :=
        lt_of_le_of_lt (le_max_right _ _) ht
      have hmul := (div_lt_iff₀ hpos).mp ht2
      linarith
    · filter_upwards [Filter.eventually_gt_atTop
        (max 0 ((stdComplexBilin N α x₀).im / (stdComplexBilin N α u).re))] with t ht
      rw [him_eq]
      have ht2 : (stdComplexBilin N α x₀).im / (stdComplexBilin N α u).re < t :=
        lt_of_le_of_lt (le_max_right _ _) ht
      have hmul := (div_lt_iff₀ hgt).mp ht2
      linarith
  filter_upwards [(Filter.eventually_all_finset A).mpr hall] with t ht
  exact mem_trigRegDomain.mpr fun α hα ↦ sin_ne_zero_of_im_ne_zero (ht α hα)

end CotangentAnalysis

/-! ### Mirror Residue Identity and Proof of Lemma 2.4 -/

section MirrorResidueAndLemma24

private lemma exists_stdComplexBilin_eq_one_and_mem_orth_trig {N : ℕ}
    (p : Submodule ℂ (Fin N → ℂ)) {u : Fin N → ℂ} (hu : u ∉ p) :
    ∃ z : Fin N → ℂ, stdComplexBilin N u z = 1 ∧ ∀ w ∈ p, stdComplexBilin N w z = 0 := by
  obtain ⟨f, hfu, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  let z₀ : Fin N → ℂ := fun i ↦ f (stdBasisVec i)
  have hz₀ : ∀ w : Fin N → ℂ, stdComplexBilin N w z₀ = f w := fun w ↦ by
    conv_rhs => rw [show w = ∑ i : Fin N, w i • stdBasisVec i by ext m; simp [stdBasisVec_apply],
      map_sum]
    simp [z₀, stdComplexBilin_apply]
  refine ⟨(f u)⁻¹ • z₀, by rw [map_smul, hz₀ u, smul_eq_mul, inv_mul_cancel₀ hfu], fun w hw ↦ ?_⟩
  have hfw : f w = 0 := by
    have hm : f w ∈ Submodule.map f p := Submodule.mem_map_of_mem hw
    rwa [hfp, Submodule.mem_bot] at hm
  rw [map_smul, hz₀ w, hfw, smul_zero]

/-- Localized mirror residue identity along a hyperplane $(\alpha, y) \in \pi \mathbb{Z}$ where no
non-collinear $\beta \in \mathcal{A} \setminus \delta_\alpha$ vanishes in $\sin(\beta, y)$,
requiring non-vanishing collinear weights $C_\delta^{\alpha_0} \neq 0$ only for
$\delta \subseteq \delta_\alpha$ (`main.tex:1132, 1213`). -/
theorem cotangentBivectorSum_mirror_residue_at {N : ℕ} {A : Finset (Fin N → ℂ)}
    {c : (Fin N → ℂ) → ℂ} (h0 : ∀ γ ∈ A, γ ≠ 0)
    (hcot : ∀ x ∈ TrigRegDomain (stdComplexBilin N) A, ∀ a b : Fin N → ℂ,
      cotangentBivectorSum A c x a b = 0)
    {α y : Fin N → ℂ} (hα : α ∈ A)
    (hw_α : ∀ δ ⊆ collinearSet A α, δ.Nonempty →
      ∀ α₀ ∈ collinearSet A α, collinearWeight c δ α₀ ≠ 0)
    (hαy : Complex.sin (stdComplexBilin N α y) = 0)
    (hβy : ∀ β ∈ A, ¬IsCollinear β α → Complex.sin (stdComplexBilin N β y) ≠ 0)
    (a b : Fin N → ℂ) :
    (by classical exact
      (∑ β ∈ A \ collinearSet A α,
        (c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N β y) *
          wedgeForm (stdComplexBilin N) α β a b) • wedge2 α β : ⋀[ℂ]^2 (Fin N → ℂ)) = 0) := by
  classical
  obtain ⟨w, hαw, _⟩ := exists_stdComplexBilin_eq_one_and_mem_orth_trig ⊥
    (show α ∉ (⊥ : Submodule ℂ (Fin N → ℂ)) by simp [h0 α hα])
  let δAll := collinearSet A α
  let δ := δAll.filter fun γ ↦ Complex.sin (stdComplexBilin N γ y) = 0
  let R := A \ δ
  have hδ_sub_col : δ ⊆ δAll := Finset.filter_subset _ _
  have hα_mem_col : α ∈ δAll := mem_collinearSet.mpr ⟨hα, IsCollinear.refl α⟩
  have hα_mem_δ : α ∈ δ := Finset.mem_filter.mpr ⟨hα_mem_col, hαy⟩
  have hδ_sub_A : δ ⊆ A := fun γ hγ ↦ (mem_collinearSet.mp (hδ_sub_col hγ)).1
  have hR_sin : ∀ β ∈ R, Complex.sin (stdComplexBilin N β y) ≠ 0 := fun β hβ ↦ by
    rw [Finset.mem_sdiff] at hβ
    by_cases hcol : IsCollinear β α
    · intro hs0
      exact hβ.2 (Finset.mem_filter.mpr ⟨mem_collinearSet.mpr ⟨hβ.1, hcol⟩, hs0⟩)
    · exact hβy β hβ.1 hcol
  let x : ℂ → Fin N → ℂ := fun ε ↦ y + ε • w
  have hx_lin : ∀ (ν : Fin N → ℂ) (ε : ℂ),
      stdComplexBilin N ν (x ε) = stdComplexBilin N ν y + ε * stdComplexBilin N ν w :=
    fun ν ε ↦ by simp [x, map_add, map_smul, mul_comm]
  have hδ_cot : ∀ γ ∈ δ, ∀ ε : ℂ,
      Complex.cot (stdComplexBilin N γ (x ε)) = Complex.cot (collinearRatio α γ * ε) := by
    intro γ hγ ε
    rcases (isCollinear_iff γ α).mp (mem_collinearSet.mp (hδ_sub_col hγ)).2 with ⟨k, _, hγeq⟩
    rcases Complex.sin_eq_zero_iff.mp (Finset.mem_filter.mp hγ).2 with ⟨m, hm⟩
    rw [collinearRatio_spec (h0 α hα) hγeq, hx_lin, hm, hγeq, LinearMap.BilinForm.smul_left,
      hαw, mul_one, mul_comm ε k, add_comm]
    exact cot_add_int_mul_pi (k * ε) m
  have hev_reg : ∀ᶠ ε : ℂ in 𝓝[≠] 0, x ε ∈ TrigRegDomain (stdComplexBilin N) A := by
    have hR_ev : ∀ᶠ ε : ℂ in 𝓝 0, ∀ β ∈ R, Complex.sin (stdComplexBilin N β (x ε)) ≠ 0 :=
      (Filter.eventually_all_finset R).mpr fun β hβ ↦ by
        have hc : Continuous (fun ε : ℂ ↦ Complex.sin (stdComplexBilin N β (x ε))) := by
          simp_rw [hx_lin]; fun_prop
        exact hc.continuousAt.eventually_ne (by simpa [x] using hR_sin β hβ)
    have hδ_ev : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ γ ∈ δ, Complex.sin (stdComplexBilin N γ (x ε)) ≠ 0 :=
      (Filter.eventually_all_finset δ).mpr fun γ hγ ↦ by
        rcases (isCollinear_iff γ α).mp (mem_collinearSet.mp (hδ_sub_col hγ)).2 with ⟨k, hk0, hγeq⟩
        rcases Complex.sin_eq_zero_iff.mp (Finset.mem_filter.mp hγ).2 with ⟨m, hm⟩
        have hpos : 0 < Real.pi / ‖k‖ := div_pos Real.pi_pos (norm_pos_iff.mpr hk0)
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hpos),
          self_mem_nhdsWithin] with ε hball hε0 hs0
        rw [hx_lin, hm, hγeq, LinearMap.BilinForm.smul_left, hαw, mul_one] at hs0
        rcases Complex.sin_eq_zero_iff.mp hs0 with ⟨n, hn⟩
        have hkeq : ε * k = ((n - m : ℤ) : ℂ) * Real.pi := by push_cast; linear_combination hn
        have hn_ne : n - m ≠ 0 := by
          intro hnm
          rw [hnm, Int.cast_zero, zero_mul] at hkeq
          exact mul_ne_zero hε0 hk0 hkeq
        have hge1 : (1 : ℝ) ≤ ‖((n - m : ℤ) : ℂ)‖ := by
          rw [Complex.norm_intCast]
          exact_mod_cast Int.one_le_abs hn_ne
        have hnorm_eq := congrArg norm hkeq
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hnorm_eq
        have hlt_ball : ‖ε‖ < Real.pi / ‖k‖ := by simpa using hball
        have hlt_prod : ‖ε‖ * ‖k‖ < Real.pi :=
          (lt_div_iff₀ (norm_pos_iff.mpr hk0)).mp hlt_ball
        have hge_prod : Real.pi ≤ ‖((n - m : ℤ) : ℂ)‖ * Real.pi :=
          le_mul_of_one_le_left Real.pi_pos.le hge1
        linarith
    filter_upwards [nhdsWithin_le_nhds hR_ev, hδ_ev] with ε hRε hδε
    refine mem_trigRegDomain.mpr fun ν hν ↦ ?_
    by_cases hνδ : ν ∈ δ
    · exact hδε ν hνδ
    · exact hRε ν (Finset.mem_sdiff.mpr ⟨hν, hνδ⟩)
  refine eq_zero_of_forall_wedgeEvalLinear_stdBasisVec fun p q ↦ ?_
  let φ := wedgeEvalLinear (stdComplexBilin N) (stdBasisVec p) (stdBasisVec q)
  have hR_cot_cont : ∀ β ∈ R,
      Tendsto (fun ε : ℂ ↦ Complex.cot (stdComplexBilin N β (x ε)))
        (𝓝[≠] 0) (𝓝 (Complex.cot (stdComplexBilin N β y))) := fun β hβ ↦ by
    have hc : ContinuousAt (fun ε : ℂ ↦
        Complex.cos (stdComplexBilin N β (x ε)) / Complex.sin (stdComplexBilin N β (x ε))) 0 := by
      simp_rw [hx_lin]
      exact (Complex.continuous_cos.comp (by fun_prop)).continuousAt.div
        (Complex.continuous_sin.comp (by fun_prop)).continuousAt
        (by simpa using hR_sin β hβ)
    simpa [Complex.cot_eq_cos_div_sin, x] using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
  let term : (Fin N → ℂ) → (Fin N → ℂ) → ℂ → ℂ := fun γ β ε ↦
    ε * (c γ * c β * stdComplexBilin N γ β *
      Complex.cot (stdComplexBilin N γ (x ε)) *
      Complex.cot (stdComplexBilin N β (x ε)) *
      wedgeForm (stdComplexBilin N) γ β a b * φ (wedge2 γ β))
  have hδδ_lim : ∀ γ₁ ∈ δ, ∀ γ₂ ∈ δ, Tendsto (term γ₁ γ₂) (𝓝[≠] 0) (𝓝 0) :=
    fun γ₁ hγ₁ γ₂ hγ₂ ↦ by
      have hw0 : wedge2 γ₁ γ₂ = 0 := wedge2_eq_zero_of_isCollinear
        ((mem_collinearSet.mp (hδ_sub_col hγ₁)).2.trans
          (mem_collinearSet.mp (hδ_sub_col hγ₂)).2.symm)
      have hfn : term γ₁ γ₂ = fun _ ↦ 0 := by ext ε; simp [term, hw0]
      rw [hfn]
      exact tendsto_const_nhds
  have hRR_lim : ∀ β₁ ∈ R, ∀ β₂ ∈ R, Tendsto (term β₁ β₂) (𝓝[≠] 0) (𝓝 0) :=
    fun β₁ hβ₁ β₂ hβ₂ ↦ by
      have hε0 : Tendsto (fun ε : ℂ ↦ ε) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
      have hp : Tendsto (fun ε : ℂ ↦ ε *
          (((c β₁ * c β₂ * stdComplexBilin N β₁ β₂) *
              Complex.cot (stdComplexBilin N β₁ (x ε)) *
              Complex.cot (stdComplexBilin N β₂ (x ε))) *
            (wedgeForm (stdComplexBilin N) β₁ β₂ a b * φ (wedge2 β₁ β₂))))
          (𝓝[≠] 0)
          (𝓝 (0 * (((c β₁ * c β₂ * stdComplexBilin N β₁ β₂) *
              Complex.cot (stdComplexBilin N β₁ y) *
              Complex.cot (stdComplexBilin N β₂ y)) *
            (wedgeForm (stdComplexBilin N) β₁ β₂ a b * φ (wedge2 β₁ β₂))))) :=
        hε0.mul (((tendsto_const_nhds.mul (hR_cot_cont β₁ hβ₁)).mul (hR_cot_cont β₂ hβ₂)).mul
          tendsto_const_nhds)
      rw [zero_mul] at hp
      exact hp.congr fun ε ↦ by dsimp only [term]; ring
  have hδR_lim : ∀ γ ∈ δ, ∀ β ∈ R,
      Tendsto (term γ β) (𝓝[≠] 0)
        (𝓝 ((c γ * (collinearRatio α γ) ^ 2) *
          (c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N β y) *
            wedgeForm (stdComplexBilin N) α β a b * φ (wedge2 α β)))) := fun γ hγ β hβ ↦ by
    rcases (isCollinear_iff γ α).mp (mem_collinearSet.mp (hδ_sub_col hγ)).2 with ⟨k, hk0, hγeq⟩
    have hkr := collinearRatio_spec (h0 α hα) hγeq
    have hmcot : Tendsto (fun ε : ℂ ↦ ε * Complex.cot (stdComplexBilin N γ (x ε)))
        (𝓝[≠] 0) (𝓝 k⁻¹) := by
      simp_rw [hδ_cot γ hγ, hkr]
      exact tendsto_mul_cot_nhdsNE_zero hk0
    have hp := (hmcot.mul (hR_cot_cont β hβ)).mul
      (tendsto_const_nhds (x := c γ * c β * stdComplexBilin N γ β *
        wedgeForm (stdComplexBilin N) γ β a b * φ (wedge2 γ β)))
    have hval : k⁻¹ * Complex.cot (stdComplexBilin N β y) *
        (c γ * c β * stdComplexBilin N γ β *
          wedgeForm (stdComplexBilin N) γ β a b * φ (wedge2 γ β)) =
        (c γ * (collinearRatio α γ) ^ 2) *
          (c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N β y) *
            wedgeForm (stdComplexBilin N) α β a b * φ (wedge2 α β)) := by
      rw [hkr, hγeq]
      simp only [wedgeForm_apply, wedge2_smul_left, map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hk0]
    rw [hval] at hp
    exact hp.congr fun ε ↦ by dsimp only [term]; ring
  have hRδ_lim : ∀ β ∈ R, ∀ γ ∈ δ,
      Tendsto (term β γ) (𝓝[≠] 0)
        (𝓝 ((c γ * (collinearRatio α γ) ^ 2) *
          (c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N β y) *
            wedgeForm (stdComplexBilin N) α β a b * φ (wedge2 α β)))) := fun β hβ γ hγ ↦ by
    refine (hδR_lim γ hγ β hβ).congr fun ε ↦ ?_
    dsimp only [term]
    rw [(stdComplexBilin_isSymm N).eq β γ, wedgeForm_swap_left, wedge2_swap, map_neg]
    ring
  have hunion : δ ∪ R = A := Finset.union_sdiff_of_subset hδ_sub_A
  have hdisj : Disjoint δ R := Finset.disjoint_sdiff
  let S_R := ∑ β ∈ R, c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N β y) *
    wedgeForm (stdComplexBilin N) α β a b * φ (wedge2 α β)
  have htot_lim : Tendsto (fun ε : ℂ ↦ ∑ γ₁ ∈ A, ∑ γ₂ ∈ A, term γ₁ γ₂ ε)
      (𝓝[≠] 0) (𝓝 (2 * collinearWeight c δ α * S_R)) := by
    have hsplit : ∀ ε : ℂ, (∑ γ₁ ∈ A, ∑ γ₂ ∈ A, term γ₁ γ₂ ε) =
        (∑ γ₁ ∈ δ, ∑ γ₂ ∈ δ, term γ₁ γ₂ ε) +
        (∑ γ₁ ∈ δ, ∑ β ∈ R, term γ₁ β ε) +
        (∑ β ∈ R, ∑ γ₂ ∈ δ, term β γ₂ ε) +
        (∑ β₁ ∈ R, ∑ β₂ ∈ R, term β₁ β₂ ε) := fun ε ↦ by
      rw [← hunion, Finset.sum_union hdisj]
      simp only [Finset.sum_union hdisj, Finset.sum_add_distrib]
      ring
    simp_rw [hsplit]
    have hl1 : Tendsto (fun ε : ℂ ↦ ∑ γ₁ ∈ δ, ∑ γ₂ ∈ δ, term γ₁ γ₂ ε) (𝓝[≠] 0) (𝓝 0) := by
      simpa using tendsto_sum_finset δ fun γ₁ h₁ ↦ tendsto_sum_finset δ fun γ₂ h₂ ↦
        hδδ_lim γ₁ h₁ γ₂ h₂
    have hl4 : Tendsto (fun ε : ℂ ↦ ∑ β₁ ∈ R, ∑ β₂ ∈ R, term β₁ β₂ ε) (𝓝[≠] 0) (𝓝 0) := by
      simpa using tendsto_sum_finset R fun β₁ h₁ ↦ tendsto_sum_finset R fun β₂ h₂ ↦
        hRR_lim β₁ h₁ β₂ h₂
    have hl2 := tendsto_sum_finset δ fun γ hγ ↦ tendsto_sum_finset R fun β hβ ↦ hδR_lim γ hγ β hβ
    have hl3 := tendsto_sum_finset R fun β hβ ↦ tendsto_sum_finset δ fun γ hγ ↦ hRδ_lim β hβ γ hγ
    have hval2 : (∑ γ ∈ δ, ∑ β ∈ R, (c γ * (collinearRatio α γ) ^ 2) *
        (c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N β y) *
          wedgeForm (stdComplexBilin N) α β a b * φ (wedge2 α β))) =
        collinearWeight c δ α * S_R := by
      rw [collinearWeight_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ ↦ (Finset.mul_sum _ _ _).symm
    have hval3 : (∑ β ∈ R, ∑ γ ∈ δ, (c γ * (collinearRatio α γ) ^ 2) *
        (c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N β y) *
          wedgeForm (stdComplexBilin N) α β a b * φ (wedge2 α β))) =
        collinearWeight c δ α * S_R := by
      rw [Finset.sum_comm]; exact hval2
    rw [hval2] at hl2
    rw [hval3] at hl3
    have hsum4 := ((hl1.add hl2).add hl3).add hl4
    have h0simp : 0 + collinearWeight c δ α * S_R + collinearWeight c δ α * S_R + 0 =
        2 * collinearWeight c δ α * S_R := by ring
    rwa [h0simp] at hsum4
  have hev_zero : (fun ε : ℂ ↦ ∑ γ₁ ∈ A, ∑ γ₂ ∈ A, term γ₁ γ₂ ε) =ᶠ[𝓝[≠] 0] fun _ ↦ 0 := by
    filter_upwards [hev_reg] with ε hε_reg
    have hzero : ε * φ (cotangentBivectorSum A c (x ε) a b) = 0 := by
      rw [hcot (x ε) hε_reg a b, map_zero, mul_zero]
    rw [← hzero, cotangentBivectorSum_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hprod0 : 2 * collinearWeight c δ α * S_R = 0 :=
    tendsto_nhds_unique htot_lim (tendsto_const_nhds.congr' hev_zero.symm)
  have hcw_ne : collinearWeight c δ α ≠ 0 :=
    hw_α δ hδ_sub_col ⟨α, hα_mem_δ⟩ α hα_mem_col
  have hSR0 : S_R = 0 :=
    (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero two_ne_zero hcw_ne)
  have hR_split : R = (δAll \ δ) ∪ (A \ δAll) := by
    ext β
    simp only [R, δAll, δ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      mem_collinearSet]
    tauto
  have hR_disj : Disjoint (δAll \ δ) (A \ δAll) :=
    Finset.disjoint_left.mpr fun β h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  dsimp only [S_R] at hSR0
  rw [hR_split, Finset.sum_union hR_disj,
    Finset.sum_eq_zero (s := δAll \ δ) (fun β hβ ↦ by
      rw [wedge2_eq_zero_of_isCollinear (mem_collinearSet.mp (Finset.mem_sdiff.mp hβ).1).2.symm,
        map_zero, mul_zero]),
    zero_add] at hSR0
  rw [map_sum]
  simpa only [map_smul, smul_eq_mul] using hSR0

/-- Mirror residue identity along a hyperplane $(\alpha, y) \in \pi \mathbb{Z}$ under global
`HasNonzeroCollinearWeights A c`. -/
theorem cotangentBivectorSum_mirror_residue {N : ℕ} {A : Finset (Fin N → ℂ)}
    {c : (Fin N → ℂ) → ℂ} (h0 : ∀ α ∈ A, α ≠ 0) (hw : HasNonzeroCollinearWeights A c)
    (hcot : ∀ x ∈ TrigRegDomain (stdComplexBilin N) A, ∀ a b : Fin N → ℂ,
      cotangentBivectorSum A c x a b = 0)
    {α y : Fin N → ℂ} (hα : α ∈ A)
    (hαy : Complex.sin (stdComplexBilin N α y) = 0)
    (hβy : ∀ β ∈ A, ¬IsCollinear β α → Complex.sin (stdComplexBilin N β y) ≠ 0)
    (a b : Fin N → ℂ) :
    (by classical exact
      (∑ β ∈ A \ collinearSet A α,
        (c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N β y) *
          wedgeForm (stdComplexBilin N) α β a b) • wedge2 α β : ⋀[ℂ]^2 (Fin N → ℂ)) = 0) :=
  cotangentBivectorSum_mirror_residue_at h0 hcot hα
    ((hasNonzeroCollinearWeights_iff A c).mp hw α hα) hαy hβy a b

private lemma vandermonde_eq_zero_of_forall_nat_pow_sum {ι : Type*} (I : Finset ι)
    (ζ w : ι → ℂ) (hinj : (I : Set ι).InjOn ζ)
    (hsum : ∀ m : ℕ, ∑ i ∈ I, w i * (ζ i) ^ m = 0) :
    ∀ i ∈ I, w i = 0 := by
  let n := I.card
  let e : Fin n ≃ I := I.equivFin.symm
  let v : Fin n → ℂ := fun r ↦ ζ (e r).1
  let u : Fin n → ℂ := fun r ↦ w (e r).1
  have hv_inj : Function.Injective v := fun r₁ r₂ h ↦
    e.injective (Subtype.ext (hinj (e r₁).2 (e r₂).2 h))
  have hdet : IsUnit ((Matrix.vandermonde v)ᵀ).det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact hv_inj
  have hmul0 : (Matrix.vandermonde v)ᵀ.mulVec u = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hj := hsum (j : ℕ)
    rw [← Finset.sum_attach I, ← Finset.univ_eq_attach, ← e.sum_comp] at hj
    simpa only [v, u, mul_comm] using hj
  have hu0 : u = 0 := by
    calc u = (((Matrix.vandermonde v)ᵀ)⁻¹ * (Matrix.vandermonde v)ᵀ).mulVec u := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = ((Matrix.vandermonde v)ᵀ)⁻¹.mulVec ((Matrix.vandermonde v)ᵀ.mulVec u) := by
          rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
  intro i hi
  have hi0 := congrFun hu0 (e.symm ⟨i, hi⟩)
  dsimp only [u, Pi.zero_apply] at hi0
  simpa using hi0

private lemma string_weights_eq_zero_of_plane_cotangent_sum {N : ℕ}
    {A S : Finset (Fin N → ℂ)} {c p_coord q_coord : (Fin N → ℂ) → ℂ}
    {α β₀ : Fin N → ℂ} {c_out : ℂ}
    (hS_A : ∀ γ ∈ S, γ ∈ A ∧ ¬IsCollinear γ α)
    (hq_ne : ∀ γ ∈ S, q_coord γ ≠ 0)
    (hstr_sub : ∀ γ ∈ S, alphaString A α γ ⊆ S)
    (hdecomp_S : ∀ γ ∈ S, γ = p_coord γ • α + q_coord γ • β₀)
    (hp_sum_of : ∀ {γ₁ γ₂ : Fin N → ℂ} {k : ℤ},
      γ₁ + γ₂ = k • α → p_coord γ₁ + p_coord γ₂ = (k : ℂ) ∧ q_coord γ₁ = -q_coord γ₂)
    (hp_diff_of : ∀ {γ₁ γ₂ : Fin N → ℂ} {k : ℤ},
      γ₁ - γ₂ = k • α → p_coord γ₁ - p_coord γ₂ = (k : ℂ) ∧ q_coord γ₁ = q_coord γ₂)
    (hplane_eq : ∀ (m : ℤ) (z : ℂ),
      (∀ γ ∈ S, Complex.sin (p_coord γ * (m : ℂ) * Real.pi + q_coord γ * z) ≠ 0) →
        (∑ γ ∈ S, c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2 *
          Complex.cot (p_coord γ * (m : ℂ) * Real.pi + q_coord γ * z)) + c_out = 0)
    {β : Fin N → ℂ} (hβS : β ∈ S) :
    ∑ γ ∈ alphaString A α β, c γ * stdComplexBilin N α γ * q_coord γ = 0 := by
  classical
  let diffSet : Finset ℂ :=
    (S ×ˢ S).biUnion fun pair ↦
      ({q_coord pair.1, q_coord pair.1 - q_coord pair.2,
        q_coord pair.1 + q_coord pair.2} : Finset ℂ).filter fun w ↦ w ≠ 0
  let reForms : Finset (ℂ →ₗ[ℝ] ℝ) :=
    diffSet.image fun w ↦ Complex.reLm.comp (LinearMap.mulLeft ℝ w)
  obtain ⟨u, hu_forms⟩ := exists_forall_apply_ne_zero reForms (fun f hf hf0 ↦ by
    rcases Finset.mem_image.mp hf with ⟨w, hwd, rfl⟩
    rcases Finset.mem_biUnion.mp hwd with ⟨_, _, hwf⟩
    have hw0 : w ≠ 0 := (Finset.mem_filter.mp hwf).2
    have hval := LinearMap.congr_fun hf0 (star w)
    dsimp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Complex.reLm_coe,
      LinearMap.zero_apply] at hval
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re] at hval
    exact (Complex.normSq_pos.mpr hw0).ne' hval)
  have hu_diff : ∀ w ∈ diffSet, (w * u).re ≠ 0 := fun w hw ↦
    hu_forms _ (Finset.mem_image_of_mem _ hw)
  have hu_q : ∀ γ ∈ S, (q_coord γ * u).re ≠ 0 := fun γ hγ ↦
    hu_diff (q_coord γ) (Finset.mem_biUnion.mpr ⟨(γ, γ), Finset.mem_product.mpr ⟨hγ, hγ⟩,
      Finset.mem_filter.mpr ⟨by simp, hq_ne γ hγ⟩⟩)
  let ε_sgn : (Fin N → ℂ) → ℂ := fun γ ↦ if 0 < (q_coord γ * u).re then 1 else -1
  let q_til : (Fin N → ℂ) → ℂ := fun γ ↦ ε_sgn γ * q_coord γ
  let p_til : (Fin N → ℂ) → ℂ := fun γ ↦ ε_sgn γ * p_coord γ
  let rate : (Fin N → ℂ) → ℝ := fun γ ↦ (q_til γ * u).re
  have hrate_pos : ∀ γ ∈ S, 0 < rate γ := fun γ hγ ↦ by
    dsimp only [rate, q_til, ε_sgn]
    split_ifs with h
    · simpa using h
    · have hlt : (q_coord γ * u).re < 0 := lt_of_le_of_ne (not_lt.mp h) (hu_q γ hγ)
      have hneg : ((-1 : ℂ) * q_coord γ * u).re = -(q_coord γ * u).re := by
        rw [show (-1 : ℂ) * q_coord γ * u = -(q_coord γ * u) by ring, Complex.neg_re]
      linarith
  have hq_til_eq_of_rate_eq : ∀ {γ₁ γ₂ : Fin N → ℂ}, γ₁ ∈ S → γ₂ ∈ S →
      rate γ₁ = rate γ₂ → q_til γ₁ = q_til γ₂ := by
    intro γ₁ γ₂ h₁ h₂ hreq
    have hre_sub : ((q_til γ₁ - q_til γ₂) * u).re = 0 := by
      rw [sub_mul, Complex.sub_re]; exact sub_eq_zero.mpr hreq
    by_contra hne
    dsimp only [q_til, ε_sgn] at hne hre_sub
    split_ifs at hne hre_sub with hs₁ hs₂ hs₂'
    · simp only [one_mul] at hne hre_sub
      exact hu_diff (q_coord γ₁ - q_coord γ₂)
        (Finset.mem_biUnion.mpr ⟨(γ₁, γ₂), Finset.mem_product.mpr ⟨h₁, h₂⟩,
          Finset.mem_filter.mpr ⟨by simp, sub_ne_zero.mpr hne⟩⟩) hre_sub
    · have hsum_ne : q_coord γ₁ + q_coord γ₂ ≠ 0 := fun hs0 ↦ hne (by linear_combination hs0)
      have hre_add : ((q_coord γ₁ + q_coord γ₂) * u).re = 0 := by
        convert hre_sub using 2; ring
      exact hu_diff (q_coord γ₁ + q_coord γ₂)
        (Finset.mem_biUnion.mpr ⟨(γ₁, γ₂), Finset.mem_product.mpr ⟨h₁, h₂⟩,
          Finset.mem_filter.mpr ⟨by simp, hsum_ne⟩⟩) hre_add
    · have hsum_ne : q_coord γ₁ + q_coord γ₂ ≠ 0 := fun hs0 ↦ hne (by linear_combination -hs0)
      have hre_add : ((q_coord γ₁ + q_coord γ₂) * u).re = 0 := by
        have hneg : -(((q_coord γ₁ + q_coord γ₂) * u).re) = 0 := by
          rw [← Complex.neg_re]; convert hre_sub using 2; ring
        linarith
      exact hu_diff (q_coord γ₁ + q_coord γ₂)
        (Finset.mem_biUnion.mpr ⟨(γ₁, γ₂), Finset.mem_product.mpr ⟨h₁, h₂⟩,
          Finset.mem_filter.mpr ⟨by simp, hsum_ne⟩⟩) hre_add
    · have hsub_ne : q_coord γ₁ - q_coord γ₂ ≠ 0 := fun hs0 ↦ hne (by linear_combination -hs0)
      have hre_sub2 : ((q_coord γ₁ - q_coord γ₂) * u).re = 0 := by
        have hneg : -(((q_coord γ₁ - q_coord γ₂) * u).re) = 0 := by
          rw [← Complex.neg_re]; convert hre_sub using 2; ring
        linarith
      exact hu_diff (q_coord γ₁ - q_coord γ₂)
        (Finset.mem_biUnion.mpr ⟨(γ₁, γ₂), Finset.mem_product.mpr ⟨h₁, h₂⟩,
          Finset.mem_filter.mpr ⟨by simp, hsub_ne⟩⟩) hre_sub2
  let ζ_map : (Fin N → ℂ) → ℂ := fun γ ↦ Complex.exp (-2 * Complex.I * p_til γ * Real.pi)
  have hstring_iff : ∀ {γ₁ γ₂ : Fin N → ℂ}, γ₁ ∈ S → γ₂ ∈ S →
      (InSameAlphaString α γ₁ γ₂ ↔ q_til γ₁ = q_til γ₂ ∧ ζ_map γ₁ = ζ_map γ₂) := by
    intro γ₁ γ₂ h₁ h₂
    rw [inSameAlphaString_iff]
    constructor
    · rintro ⟨k, hsum | hdiff⟩
      · obtain ⟨hp_sum, hq_sum⟩ := hp_sum_of hsum
        have hε_neg : ε_sgn γ₁ = -ε_sgn γ₂ := by
          dsimp only [ε_sgn]; rw [hq_sum, neg_mul, Complex.neg_re]
          split_ifs with hpos₁ hpos₂ hpos₂'
          · linarith
          · norm_num
          · norm_num
          · have hlt : (q_coord γ₂ * u).re < 0 := lt_of_le_of_ne (not_lt.mp hpos₂') (hu_q γ₂ h₂)
            linarith
        have hqt : q_til γ₁ = q_til γ₂ := by dsimp only [q_til]; rw [hε_neg, hq_sum]; ring
        have hpt : p_til γ₁ - p_til γ₂ = ε_sgn γ₁ * (k : ℂ) := by
          dsimp only [p_til]; rw [hε_neg, ← hp_sum]; ring
        refine ⟨hqt, ?_⟩
        dsimp only [ζ_map]
        rw [Complex.exp_eq_exp_iff_exists_int]
        have hε_int : ∃ s : ℤ, ε_sgn γ₁ = (s : ℂ) := by
          dsimp only [ε_sgn]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨-1, by simp⟩]
        rcases hε_int with ⟨s, hs⟩
        refine ⟨-(s * k), ?_⟩
        push_cast
        linear_combination (-2 * Real.pi * Complex.I) * (hpt.trans (by rw [hs]))
      · obtain ⟨hp_diff, hq_eq⟩ := hp_diff_of hdiff
        have hε_eq : ε_sgn γ₁ = ε_sgn γ₂ := by dsimp only [ε_sgn]; rw [hq_eq]
        have hqt : q_til γ₁ = q_til γ₂ := by dsimp only [q_til]; rw [hε_eq, hq_eq]
        have hpt : p_til γ₁ - p_til γ₂ = ε_sgn γ₁ * (k : ℂ) := by
          dsimp only [p_til]; rw [hε_eq, ← hp_diff]; ring
        refine ⟨hqt, ?_⟩
        dsimp only [ζ_map]
        rw [Complex.exp_eq_exp_iff_exists_int]
        have hε_int : ∃ s : ℤ, ε_sgn γ₁ = (s : ℂ) := by
          dsimp only [ε_sgn]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨-1, by simp⟩]
        rcases hε_int with ⟨s, hs⟩
        refine ⟨-(s * k), ?_⟩
        push_cast
        linear_combination (-2 * Real.pi * Complex.I) * (hpt.trans (by rw [hs]))
    · rintro ⟨hqt, hζ⟩
      rw [Complex.exp_eq_exp_iff_exists_int] at hζ
      rcases hζ with ⟨k, hk⟩
      have h2pi_ne : (-2 * Complex.I * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hpt : p_til γ₁ - p_til γ₂ = (-k : ℤ) := by
        apply mul_left_cancel₀ h2pi_ne
        push_cast
        linear_combination hk
      have hε_cases : (ε_sgn γ₁ = ε_sgn γ₂ ∧ q_coord γ₁ = q_coord γ₂) ∨
          (ε_sgn γ₁ = -ε_sgn γ₂ ∧ q_coord γ₁ = -q_coord γ₂) := by
        dsimp only [q_til, ε_sgn] at hqt ⊢
        split_ifs at hqt ⊢ with s1 s2 s2'
        · exact Or.inl ⟨rfl, by simpa using hqt⟩
        · exact Or.inr ⟨by norm_num, by linear_combination hqt⟩
        · exact Or.inr ⟨by norm_num, by linear_combination -hqt⟩
        · exact Or.inl ⟨rfl, by linear_combination -hqt⟩
      have hε_inv : ∀ γ, (ε_sgn γ) ^ 2 = 1 := fun γ ↦ by
        dsimp only [ε_sgn]; split_ifs <;> ring
      have hε_int : ∃ s : ℤ, ε_sgn γ₁ = (s : ℂ) := by
        dsimp only [ε_sgn]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨-1, by simp⟩]
      rcases hε_int with ⟨s, hs⟩
      rcases hε_cases with ⟨hε_eq, hq_eq⟩ | ⟨hε_neg, hq_neg⟩
      · refine ⟨s * (-k), Or.inr ?_⟩
        have hp_eq : p_coord γ₁ - p_coord γ₂ = ((s * (-k) : ℤ) : ℂ) := by
          have h1 : ε_sgn γ₁ * (p_til γ₁ - p_til γ₂) = p_coord γ₁ - p_coord γ₂ := by
            dsimp only [p_til]; rw [← hε_eq]
            linear_combination (p_coord γ₁ - p_coord γ₂) * hε_inv γ₁
          rw [← h1, hpt, hs]; push_cast; ring
        rw [hdecomp_S γ₁ h₁, hdecomp_S γ₂ h₂, hq_eq]
        have hsub : (p_coord γ₁ • α + q_coord γ₂ • β₀) - (p_coord γ₂ • α + q_coord γ₂ • β₀) =
            (p_coord γ₁ - p_coord γ₂) • α := by module
        rw [hsub, hp_eq, Int.cast_smul_eq_zsmul]
      · refine ⟨s * (-k), Or.inl ?_⟩
        have hp_eq : p_coord γ₁ + p_coord γ₂ = ((s * (-k) : ℤ) : ℂ) := by
          have h1 : ε_sgn γ₁ * (p_til γ₁ - p_til γ₂) = p_coord γ₁ + p_coord γ₂ := by
            dsimp only [p_til]
            have h2 : ε_sgn γ₂ = -ε_sgn γ₁ := by linear_combination hε_neg
            rw [h2]
            linear_combination (p_coord γ₁ + p_coord γ₂) * hε_inv γ₁
          rw [← h1, hpt, hs]; push_cast; ring
        rw [hdecomp_S γ₁ h₁, hdecomp_S γ₂ h₂, hq_neg]
        have hadd : (p_coord γ₁ • α + (-q_coord γ₂) • β₀) + (p_coord γ₂ • α + q_coord γ₂ • β₀) =
            (p_coord γ₁ + p_coord γ₂) • α := by module
        rw [hadd, hp_eq, Int.cast_smul_eq_zsmul]
  let strings := S.image (alphaString A α)
  have hstr_disj : (strings : Set (Finset (Fin N → ℂ))).PairwiseDisjoint id :=
    fun Γ₁ h₁ Γ₂ h₂ hne ↦ by
      rcases Finset.mem_image.mp h₁ with ⟨β₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨β₂, _, rfl⟩
      exact (alphaString_eq_or_disjoint A α β₁ β₂).resolve_left hne
  have hstr_biU : strings.biUnion id = S := by
    ext γ
    simp only [strings, id, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨fun ⟨_, ⟨ν, hνS, rfl⟩, hm⟩ ↦ hstr_sub ν hνS hm, fun hγS ↦ ?_⟩
    exact ⟨alphaString A α γ, ⟨γ, hγS, rfl⟩,
      mem_alphaString.mpr ⟨(hS_A γ hγS).1, (hS_A γ hγS).2, InSameAlphaString.refl α γ⟩⟩
  let W_str : Finset (Fin N → ℂ) → ℂ := fun Γ ↦
    ∑ γ ∈ Γ, c γ * stdComplexBilin N α γ * q_coord γ
  have hstr_ne : ∀ Γ ∈ strings, Γ.Nonempty := fun Γ hΓ ↦ by
    rcases Finset.mem_image.mp hΓ with ⟨ν, hνS, rfl⟩
    exact ⟨ν, mem_alphaString.mpr ⟨(hS_A ν hνS).1, (hS_A ν hνS).2, InSameAlphaString.refl α ν⟩⟩
  let rep : ∀ Γ ∈ strings, Fin N → ℂ := fun Γ hΓ ↦ (hstr_ne Γ hΓ).choose
  have hrep_mem : ∀ Γ (hΓ : Γ ∈ strings), rep Γ hΓ ∈ Γ :=
    fun Γ hΓ ↦ (hstr_ne Γ hΓ).choose_spec
  have hrep_S : ∀ Γ (hΓ : Γ ∈ strings), rep Γ hΓ ∈ S := fun Γ hΓ ↦ by
    rcases Finset.mem_image.mp hΓ with ⟨ν, hνS, heq⟩
    have hm : rep Γ hΓ ∈ alphaString A α ν := by rw [heq]; exact hrep_mem Γ hΓ
    exact hstr_sub ν hνS hm
  by_contra hW_ne
  let T := strings.attach.filter fun x ↦ W_str x.1 ≠ 0
  have hT_ne : T.Nonempty :=
    ⟨⟨alphaString A α β, Finset.mem_image_of_mem _ hβS⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hW_ne⟩⟩
  obtain ⟨x_min, hx_min_T, hx_min_le⟩ :=
    T.exists_min_image (fun x ↦ rate (rep x.1 x.2)) hT_ne
  let r_min := rate (rep x_min.1 x_min.2)
  let q_min := q_til (rep x_min.1 x_min.2)
  let I_min := T.filter fun x ↦ rate (rep x.1 x.2) = r_min
  have hx_in_I : x_min ∈ I_min := Finset.mem_filter.mpr ⟨hx_min_T, rfl⟩
  have hexp_decay : ∀ γ ∈ S, ∀ m : ℕ,
      Tendsto (fun t : ℝ ↦
        Complex.exp (-2 * Complex.I * (p_til γ * (m : ℂ) * Real.pi +
          q_til γ * (-Complex.I * (t : ℂ) * u)))) atTop (𝓝 0) := fun γ hγ m ↦ by
    have harg : ∀ t : ℝ,
        -2 * Complex.I * (p_til γ * (m : ℂ) * Real.pi +
          q_til γ * (-Complex.I * (t : ℂ) * u)) =
        -2 * Complex.I * ((p_til γ * (m : ℂ) * Real.pi) -
          Complex.I * (t : ℂ) * (q_til γ * u)) := fun t ↦ by ring
    simp_rw [harg]
    exact tendsto_exp_neg_two_I_ray (hrate_pos γ hγ)
  have hc_out_eq : (∑ γ ∈ S, c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2 *
      (Complex.I * ε_sgn γ)) + c_out = 0 := by
    have hS_ev : ∀ᶠ t : ℝ in atTop, ∀ γ ∈ S,
        Complex.sin (p_coord γ * ((0 : ℤ) : ℂ) * Real.pi +
          q_coord γ * (-Complex.I * (t : ℂ) * u)) ≠ 0 :=
      (Filter.eventually_all_finset S).mpr fun γ hγ ↦ by
        have him : ∀ t : ℝ,
            (p_coord γ * ((0 : ℤ) : ℂ) * Real.pi +
              q_coord γ * (-Complex.I * (t : ℂ) * u)).im =
              -t * (q_coord γ * u).re := fun t ↦ by
          have h0 : p_coord γ * ((0 : ℤ) : ℂ) * Real.pi +
              q_coord γ * (-Complex.I * (t : ℂ) * u) =
              -(Complex.I * (t : ℂ) * (q_coord γ * u)) := by push_cast; ring
          rw [h0, Complex.neg_im, im_I_mul_real_mul]; ring
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        apply sin_ne_zero_of_im_ne_zero
        rw [him]
        exact mul_ne_zero (neg_ne_zero.mpr ht.ne') (hu_q γ hγ)
    have hcot_S : ∀ γ ∈ S,
        Tendsto (fun t : ℝ ↦
          Complex.cot (p_coord γ * ((0 : ℤ) : ℂ) * Real.pi +
            q_coord γ * (-Complex.I * (t : ℂ) * u)))
          atTop (𝓝 (Complex.I * ε_sgn γ)) := fun γ hγ ↦ by
      have harg : ∀ t : ℝ,
          p_coord γ * ((0 : ℤ) : ℂ) * Real.pi + q_coord γ * (-Complex.I * (t : ℂ) * u) =
            0 - Complex.I * (t : ℂ) * (q_coord γ * u) := fun t ↦ by push_cast; ring
      simp_rw [harg]
      have hl := tendsto_cot_sub_I_mul_atTop (z₀ := 0) (hu_q γ hγ)
      have hv : (if 0 < (q_coord γ * u).re then Complex.I else -Complex.I) =
          Complex.I * ε_sgn γ := by dsimp only [ε_sgn]; split_ifs <;> ring
      rwa [hv] at hl
    have hlim := (tendsto_sum_finset S fun γ hγ ↦
      (tendsto_const_nhds (x := c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2)).mul
        (hcot_S γ hγ)).add (tendsto_const_nhds (x := c_out))
    have hev0 : (fun t : ℝ ↦
        (∑ γ ∈ S, c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2 *
          Complex.cot (p_coord γ * ((0 : ℤ) : ℂ) * Real.pi +
            q_coord γ * (-Complex.I * (t : ℂ) * u))) + c_out) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [hS_ev] with t ht
      exact hplane_eq 0 (-Complex.I * (t : ℂ) * u) ht
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)
  have hvand_sum : ∀ m : ℕ,
      ∑ x ∈ I_min, (2 * Complex.I * q_min * W_str x.1) *
        (ζ_map (rep x.1 x.2)) ^ m = 0 := by
    intro m
    let E_str : (x : {Γ // Γ ∈ strings}) → ℝ → ℂ := fun x t ↦
      (ζ_map (rep x.1 x.2)) ^ m *
        Complex.exp (-2 * (t : ℂ) * q_til (rep x.1 x.2) * u)
    have hE_norm_decay : ∀ x : {Γ // Γ ∈ strings},
        Tendsto (fun t : ℝ ↦ E_str x t) atTop (𝓝 0) := fun x ↦ by
      have h1 := hexp_decay (rep x.1 x.2) (hrep_S x.1 x.2) m
      refine h1.congr fun t ↦ ?_
      dsimp only [E_str, ζ_map]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      linear_combination (2 * q_til (rep x.1 x.2) * (t : ℂ) * u) * Complex.I_sq
    have hS_ev_m : ∀ᶠ t : ℝ in atTop,
        (∀ γ ∈ S, Complex.sin (p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
          q_coord γ * (-Complex.I * (t : ℂ) * u)) ≠ 0) ∧
        (∀ γ ∈ S,
          1 - Complex.exp (-2 * Complex.I * (p_til γ * ((m : ℤ) : ℂ) * Real.pi +
            q_til γ * (-Complex.I * (t : ℂ) * u))) ≠ 0) ∧
        (∀ x : {Γ // Γ ∈ strings}, 1 - E_str x t ≠ 0) := by
      have h1 : ∀ᶠ t : ℝ in atTop, ∀ γ ∈ S,
          Complex.sin (p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
            q_coord γ * (-Complex.I * (t : ℂ) * u)) ≠ 0 :=
        (Filter.eventually_all_finset S).mpr fun γ hγ ↦ by
          have him_lim : Tendsto (fun t : ℝ ↦
              |(p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
                q_coord γ * (-Complex.I * (t : ℂ) * u)).im|) atTop atTop := by
            have him_eq : ∀ t : ℝ,
                (p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
                  q_coord γ * (-Complex.I * (t : ℂ) * u)).im =
                (p_coord γ * ((m : ℤ) : ℂ) * Real.pi).im +
                  t * (-(q_coord γ * u).re) := fun t ↦ by
              have hrew : p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
                  q_coord γ * (-Complex.I * (t : ℂ) * u) =
                  p_coord γ * ((m : ℤ) : ℂ) * Real.pi -
                    Complex.I * (t : ℂ) * (q_coord γ * u) := by ring
              rw [hrew, Complex.sub_im, im_I_mul_real_mul]; ring
            simp_rw [him_eq]
            rcases lt_or_gt_of_ne (neg_ne_zero.mpr (hu_q γ hγ)) with hlt | hgt
            · exact tendsto_abs_atBot_atTop.comp
                (tendsto_atBot_add_const_left _ _ (tendsto_id.atTop_mul_const_of_neg hlt))
            · exact tendsto_abs_atTop_atTop.comp
                (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hgt))
          filter_upwards [him_lim.eventually_gt_atTop 0] with t ht
          exact sin_ne_zero_of_im_ne_zero (abs_pos.mp ht)
      have h2 : ∀ᶠ t : ℝ in atTop, ∀ γ ∈ S,
          1 - Complex.exp (-2 * Complex.I * (p_til γ * ((m : ℤ) : ℂ) * Real.pi +
            q_til γ * (-Complex.I * (t : ℂ) * u))) ≠ 0 :=
        (Filter.eventually_all_finset S).mpr fun γ hγ ↦ by
          have hd := (tendsto_const_nhds (x := (1 : ℂ))).sub (hexp_decay γ hγ m)
          simpa using hd.eventually_ne (by norm_num : (1 : ℂ) - 0 ≠ 0)
      have h3 : ∀ᶠ t : ℝ in atTop, ∀ x ∈ strings.attach, 1 - E_str x t ≠ 0 :=
        (Filter.eventually_all_finset strings.attach).mpr fun x _ ↦
          ((tendsto_const_nhds (x := (1 : ℂ))).sub (hE_norm_decay x)).eventually_ne
            (by norm_num)
      filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
      exact ⟨ht1, ht2, fun x ↦ ht3 x (Finset.mem_attach _ x)⟩
    have hterm_lim : ∀ x ∈ T,
        Tendsto (fun t : ℝ ↦
          Complex.exp (2 * (t : ℂ) * q_min * u) *
            ((2 * Complex.I * q_til (rep x.1 x.2) * W_str x.1) *
              (E_str x t / (1 - E_str x t))))
          atTop
          (𝓝 (if x ∈ I_min then
              (2 * Complex.I * q_min * W_str x.1) * (ζ_map (rep x.1 x.2)) ^ m
            else 0)) := by
      intro x hxT
      have hden_lim : Tendsto (fun t : ℝ ↦ 1 - E_str x t) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (hE_norm_decay x)
      split_ifs with hxI
      · have hq_eq : q_til (rep x.1 x.2) = q_min :=
          hq_til_eq_of_rate_eq (hrep_S x.1 x.2) (hrep_S x_min.1 x_min.2)
            (Finset.mem_filter.mp hxI).2
        have hrat : Tendsto
            (fun t : ℝ ↦ (2 * Complex.I * q_min * W_str x.1) *
              ((ζ_map (rep x.1 x.2)) ^ m / (1 - E_str x t)))
            atTop
            (𝓝 ((2 * Complex.I * q_min * W_str x.1) * ((ζ_map (rep x.1 x.2)) ^ m / 1))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.div hden_lim one_ne_zero)
        rw [div_one] at hrat
        refine hrat.congr' ?_
        filter_upwards [hS_ev_m] with t _
        dsimp only [E_str]
        rw [hq_eq]
        have hexp_cancel : Complex.exp (2 * (t : ℂ) * q_min * u) *
            Complex.exp (-2 * (t : ℂ) * q_min * u) = 1 := by
          rw [← Complex.exp_add]
          have h00 : 2 * (t : ℂ) * q_min * u + -2 * (t : ℂ) * q_min * u = 0 := by ring
          rw [h00, Complex.exp_zero]
        symm
        calc Complex.exp (2 * (t : ℂ) * q_min * u) *
              (2 * Complex.I * q_min * W_str x.1 *
                (ζ_map (rep x.1 x.2) ^ m * Complex.exp (-2 * (t : ℂ) * q_min * u) /
                  (1 - ζ_map (rep x.1 x.2) ^ m * Complex.exp (-2 * (t : ℂ) * q_min * u))))
            = (2 * Complex.I * q_min * W_str x.1) *
                ((ζ_map (rep x.1 x.2)) ^ m *
                  (Complex.exp (2 * (t : ℂ) * q_min * u) *
                    Complex.exp (-2 * (t : ℂ) * q_min * u)) /
                  (1 - ζ_map (rep x.1 x.2) ^ m * Complex.exp (-2 * (t : ℂ) * q_min * u))) := by
              ring
          _ = (2 * Complex.I * q_min * W_str x.1) *
                ((ζ_map (rep x.1 x.2)) ^ m /
                  (1 - ζ_map (rep x.1 x.2) ^ m * Complex.exp (-2 * (t : ℂ) * q_min * u))) := by
              rw [hexp_cancel, mul_one]
      · have hlt_rate : r_min < rate (rep x.1 x.2) :=
          lt_of_le_of_ne (hx_min_le x hxT) fun heq ↦
            hxI (Finset.mem_filter.mpr ⟨hxT, heq.symm⟩)
        have hexp_diff : Tendsto (fun t : ℝ ↦
            Complex.exp (2 * (t : ℂ) * (q_min - q_til (rep x.1 x.2)) * u)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hre_diff : ∀ t : ℝ,
              (2 * (t : ℂ) * (q_min - q_til (rep x.1 x.2)) * u).re =
                t * (2 * (r_min - rate (rep x.1 x.2))) := fun t ↦ by
            have hsub : 2 * (t : ℂ) * (q_min - q_til (rep x.1 x.2)) * u =
                ((2 * t : ℝ) : ℂ) * (q_min * u - q_til (rep x.1 x.2) * u) := by
              push_cast; ring
            rw [hsub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.sub_re]
            dsimp only [r_min, q_min, rate]; ring
          simp_rw [Complex.norm_exp, hre_diff]
          exact Real.tendsto_exp_atBot.comp
            (tendsto_id.atTop_mul_const_of_neg (by linarith))
        have hprod0 : Tendsto (fun t : ℝ ↦
            ((2 * Complex.I * q_til (rep x.1 x.2) * W_str x.1) * (ζ_map (rep x.1 x.2)) ^ m) *
              (Complex.exp (2 * (t : ℂ) * (q_min - q_til (rep x.1 x.2)) * u) /
                (1 - E_str x t)))
            atTop
            (𝓝 (((2 * Complex.I * q_til (rep x.1 x.2) * W_str x.1) *
              (ζ_map (rep x.1 x.2)) ^ m) * (0 / 1))) :=
          tendsto_const_nhds.mul (hexp_diff.div hden_lim one_ne_zero)
        rw [zero_div, mul_zero] at hprod0
        refine hprod0.congr fun t ↦ ?_
        dsimp only [E_str]
        have hexp_mul : Complex.exp (2 * (t : ℂ) * q_min * u) *
            Complex.exp (-2 * (t : ℂ) * q_til (rep x.1 x.2) * u) =
            Complex.exp (2 * (t : ℂ) * (q_min - q_til (rep x.1 x.2)) * u) := by
          rw [← Complex.exp_add]; congr 1; ring
        symm
        calc Complex.exp (2 * (t : ℂ) * q_min * u) *
              (2 * Complex.I * q_til (rep x.1 x.2) * W_str x.1 *
                (ζ_map (rep x.1 x.2) ^ m *
                  Complex.exp (-2 * (t : ℂ) * q_til (rep x.1 x.2) * u) /
                  (1 - ζ_map (rep x.1 x.2) ^ m *
                    Complex.exp (-2 * (t : ℂ) * q_til (rep x.1 x.2) * u))))
            = (2 * Complex.I * q_til (rep x.1 x.2) * W_str x.1 *
                ζ_map (rep x.1 x.2) ^ m) *
                ((Complex.exp (2 * (t : ℂ) * q_min * u) *
                  Complex.exp (-2 * (t : ℂ) * q_til (rep x.1 x.2) * u)) /
                  (1 - ζ_map (rep x.1 x.2) ^ m *
                    Complex.exp (-2 * (t : ℂ) * q_til (rep x.1 x.2) * u))) := by ring
          _ = _ := by rw [hexp_mul]
    have hsum_T_lim := tendsto_sum_finset T hterm_lim
    have hev_T_zero : (fun t : ℝ ↦ ∑ x ∈ T,
        Complex.exp (2 * (t : ℂ) * q_min * u) *
          ((2 * Complex.I * q_til (rep x.1 x.2) * W_str x.1) *
            (E_str x t / (1 - E_str x t)))) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [hS_ev_m] with t ⟨ht_sin, ht_exp, _⟩
      rw [← Finset.mul_sum]
      suffices hsum0 : (∑ x ∈ T,
          (2 * Complex.I * q_til (rep x.1 x.2) * W_str x.1) *
            (E_str x t / (1 - E_str x t))) = 0 by rw [hsum0, mul_zero]
      have hext : (∑ x ∈ T,
          (2 * Complex.I * q_til (rep x.1 x.2) * W_str x.1) *
            (E_str x t / (1 - E_str x t))) =
          ∑ x ∈ strings.attach,
            (2 * Complex.I * q_til (rep x.1 x.2) * W_str x.1) *
              (E_str x t / (1 - E_str x t)) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hxnot ↦ ?_
        have hW0 : W_str x.1 = 0 := by
          by_contra hne0
          exact hxnot (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hne0⟩)
        rw [hW0]; ring
      rw [hext]
      have hstr_term : ∀ x ∈ strings.attach,
          (2 * Complex.I * q_til (rep x.1 x.2) * W_str x.1) *
            (E_str x t / (1 - E_str x t)) =
          ∑ γ ∈ x.1, c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2 *
            (Complex.cot (p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
              q_coord γ * (-Complex.I * (t : ℂ) * u)) - Complex.I * ε_sgn γ) := by
        intro x _
        dsimp only [W_str]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ hγx ↦ ?_
        rcases Finset.mem_image.mp x.2 with ⟨ν, hνS, hxeq⟩
        have hγ_mem_β : γ ∈ alphaString A α ν := by rw [hxeq]; exact hγx
        have hrep_mem_β : rep x.1 x.2 ∈ alphaString A α ν := by
          rw [hxeq]; exact hrep_mem x.1 x.2
        have hγS : γ ∈ S := hstr_sub ν hνS hγ_mem_β
        have hsame : InSameAlphaString α γ (rep x.1 x.2) :=
          (mem_alphaString.mp hγ_mem_β).2.2.trans (mem_alphaString.mp hrep_mem_β).2.2.symm
        obtain ⟨hqt_eq, hζ_eq⟩ := (hstring_iff hγS (hrep_S x.1 x.2)).mp hsame
        have hε_sq : (ε_sgn γ) ^ 2 = 1 := by dsimp only [ε_sgn]; split_ifs <;> ring
        have hcot_split :
            Complex.cot (p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
              q_coord γ * (-Complex.I * (t : ℂ) * u)) - Complex.I * ε_sgn γ =
            ε_sgn γ * (2 * Complex.I * E_str x t / (1 - E_str x t)) := by
          have harg_sgn : p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
              q_coord γ * (-Complex.I * (t : ℂ) * u) =
            ε_sgn γ * (p_til γ * ((m : ℤ) : ℂ) * Real.pi +
              q_til γ * (-Complex.I * (t : ℂ) * u)) := by
            dsimp only [p_til, q_til]
            linear_combination -(p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
              q_coord γ * (-Complex.I * (t : ℂ) * u)) * hε_sq
          have hcot_eps : Complex.cot (ε_sgn γ * (p_til γ * ((m : ℤ) : ℂ) * Real.pi +
              q_til γ * (-Complex.I * (t : ℂ) * u))) =
            ε_sgn γ * Complex.cot (p_til γ * ((m : ℤ) : ℂ) * Real.pi +
              q_til γ * (-Complex.I * (t : ℂ) * u)) := by
            dsimp only [ε_sgn]
            split_ifs
            · rw [one_mul, one_mul]
            · rw [neg_one_mul, neg_one_mul, cot_neg]
          have hexp_eq : Complex.exp (-2 * Complex.I * (p_til γ * ((m : ℤ) : ℂ) * Real.pi +
              q_til γ * (-Complex.I * (t : ℂ) * u))) = E_str x t := by
            dsimp only [E_str]
            rw [← hqt_eq, ← hζ_eq]
            dsimp only [ζ_map]
            rw [← Complex.exp_nat_mul, ← Complex.exp_add]
            congr 1; push_cast
            linear_combination (2 * q_til γ * (t : ℂ) * u) * Complex.I_sq
          rw [harg_sgn, hcot_eps, cot_eq_I_add_two_I_exp_neg (ht_exp γ hγS), hexp_eq]
          ring
        rw [hcot_split, ← hqt_eq]
        dsimp only [q_til]
        ring
      rw [Finset.sum_congr rfl hstr_term, Finset.sum_attach strings
        (fun Γ ↦ ∑ γ ∈ Γ, c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2 *
          (Complex.cot (p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
            q_coord γ * (-Complex.I * (t : ℂ) * u)) - Complex.I * ε_sgn γ))]
      change (∑ x ∈ strings, ∑ γ ∈ id x, c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2 *
        (Complex.cot (p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
          q_coord γ * (-Complex.I * (t : ℂ) * u)) - Complex.I * ε_sgn γ)) = 0
      rw [← Finset.sum_biUnion hstr_disj, hstr_biU]
      have hdiff_sum : (∑ γ ∈ S, c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2 *
          (Complex.cot (p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
            q_coord γ * (-Complex.I * (t : ℂ) * u)) - Complex.I * ε_sgn γ)) =
        ((∑ γ ∈ S, c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2 *
            Complex.cot (p_coord γ * ((m : ℤ) : ℂ) * Real.pi +
              q_coord γ * (-Complex.I * (t : ℂ) * u))) + c_out) -
        ((∑ γ ∈ S, c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2 *
            (Complex.I * ε_sgn γ)) + c_out) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      rw [hdiff_sum, hplane_eq (m : ℤ) (-Complex.I * (t : ℂ) * u) ht_sin, hc_out_eq, sub_zero]
    have hres := tendsto_nhds_unique hsum_T_lim (tendsto_const_nhds.congr' hev_T_zero.symm)
    rw [← Finset.sum_filter] at hres
    have hI_eq : T.filter (fun x ↦ x ∈ I_min) = I_min := by
      ext x; simp only [I_min, Finset.mem_filter]; tauto
    simpa [hI_eq] using hres
  have hinj_I : (I_min : Set {Γ // Γ ∈ strings}).InjOn
      (fun x ↦ ζ_map (rep x.1 x.2)) := by
    intro x₁ hx₁ x₂ hx₂ hζ_eq
    have hqt_eq : q_til (rep x₁.1 x₁.2) = q_til (rep x₂.1 x₂.2) :=
      hq_til_eq_of_rate_eq (hrep_S x₁.1 x₁.2) (hrep_S x₂.1 x₂.2)
        ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
    have hsame := (hstring_iff (hrep_S x₁.1 x₁.2) (hrep_S x₂.1 x₂.2)).mpr ⟨hqt_eq, hζ_eq⟩
    rcases Finset.mem_image.mp x₁.2 with ⟨β₁, _, hx₁eq⟩
    rcases Finset.mem_image.mp x₂.2 with ⟨β₂, _, hx₂eq⟩
    have hmem_1 : rep x₁.1 x₁.2 ∈ alphaString A α β₁ := by
      rw [hx₁eq]; exact hrep_mem x₁.1 x₁.2
    have hmem_2 : rep x₂.1 x₂.2 ∈ alphaString A α β₂ := by
      rw [hx₂eq]; exact hrep_mem x₂.1 x₂.2
    have hmem₁ : rep x₁.1 x₁.2 ∈ alphaString A α β₂ := by
      have hr1 := mem_alphaString.mp hmem_1
      have hr2 := mem_alphaString.mp hmem_2
      exact mem_alphaString.mpr ⟨hr1.1, hr1.2.1, hsame.trans hr2.2.2⟩
    apply Subtype.ext
    rw [← hx₁eq, ← hx₂eq]
    exact (alphaString_eq_or_disjoint A α β₁ β₂).resolve_right
      (Finset.not_disjoint_iff.mpr ⟨_, hmem_1, hmem₁⟩)
  have hcoef_zero := vandermonde_eq_zero_of_forall_nat_pow_sum I_min
    (fun x ↦ ζ_map (rep x.1 x.2))
    (fun x ↦ 2 * Complex.I * q_min * W_str x.1) hinj_I hvand_sum x_min hx_in_I
  have hq_min_ne : q_min ≠ 0 := by
    dsimp only [q_min, q_til, ε_sgn]
    refine mul_ne_zero (by split_ifs <;> norm_num) (hq_ne _ (hrep_S x_min.1 x_min.2))
  have h2Iq_ne : 2 * Complex.I * q_min ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hq_min_ne
  exact (Finset.mem_filter.mp hx_min_T).2 ((mul_eq_zero.mp hcoef_zero).resolve_left h2Iq_ne)

/-- **Lemma 2.4** (`\label{iden 2.FF.with collinear vectors}`, `main.tex:393-409`): if the
cotangent bivector sum vanishes on `TrigRegDomain` and $C_\delta^{\alpha_0} \neq 0$ for every
nonempty $\delta \subseteq \delta_\alpha$ and $\alpha_0 \in \delta_\alpha$, then $(\mathcal{A}, c)$
is a Euclidean trigonometric $\vee$-system. -/
theorem isEuclideanTrigVSystem_of_cotangentBivectorSum {N : ℕ} {A : Finset (Fin N → ℂ)}
    {c : (Fin N → ℂ) → ℂ} (h0 : ∀ α ∈ A, α ≠ 0) (hw : HasNonzeroCollinearWeights A c)
    (hcot : ∀ x ∈ TrigRegDomain (stdComplexBilin N) A, ∀ a b : Fin N → ℂ,
      cotangentBivectorSum A c x a b = 0) :
    IsEuclideanTrigVSystem (stdComplexBilin N) A c := by
  classical
  refine (isEuclideanTrigVSystem_iff (stdComplexBilin N) A c).mpr ⟨h0, fun α hα β₀ hβ₀ hncol ↦ ?_⟩
  let π : Submodule ℂ (Fin N → ℂ) := Submodule.span ℂ ({α, β₀} : Set (Fin N → ℂ))
  obtain ⟨u_α, hα_uα, hβ_uα_sp⟩ := exists_stdComplexBilin_eq_one_and_mem_orth_trig (ℂ ∙ β₀)
    (fun hm ↦ by
      rcases Submodule.mem_span_singleton.mp hm with ⟨k, hk⟩
      exact hncol (IsCollinear.symm ((isCollinear_iff α β₀).mpr
        ⟨k, fun hk0 ↦ h0 α hα (by simp [← hk, hk0]), hk.symm⟩)))
  obtain ⟨v_β, hβ_vβ, hα_vβ_sp⟩ := exists_stdComplexBilin_eq_one_and_mem_orth_trig (ℂ ∙ α)
    (fun hm ↦ by
      rcases Submodule.mem_span_singleton.mp hm with ⟨k, hk⟩
      exact hncol ((isCollinear_iff β₀ α).mpr
        ⟨k, fun hk0 ↦ h0 β₀ hβ₀ (by simp [← hk, hk0]), hk.symm⟩))
  have hβ_uα : stdComplexBilin N β₀ u_α = 0 :=
    hβ_uα_sp β₀ (Submodule.mem_span_singleton_self β₀)
  have hα_vβ : stdComplexBilin N α v_β = 0 :=
    hα_vβ_sp α (Submodule.mem_span_singleton_self α)
  let p_coord : (Fin N → ℂ) → ℂ := fun γ ↦ stdComplexBilin N γ u_α
  let q_coord : (Fin N → ℂ) → ℂ := fun γ ↦ stdComplexBilin N γ v_β
  have hdecomp : ∀ γ ∈ π, γ = p_coord γ • α + q_coord γ • β₀ := fun γ hγ ↦ by
    rcases Submodule.mem_span_pair.mp hγ with ⟨c₁, c₂, rfl⟩
    have hp1 : p_coord (c₁ • α + c₂ • β₀) = c₁ := by
      simp only [p_coord, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hα_uα, hβ_uα]
      ring
    have hq1 : q_coord (c₁ • α + c₂ • β₀) = c₂ := by
      simp only [q_coord, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hα_vβ, hβ_vβ]
      ring
    rw [hp1, hq1]
  let S := subsystemOfSubspace A π \ collinearSet A α
  have hS_A : ∀ γ ∈ S, γ ∈ A ∧ ¬IsCollinear γ α := fun γ hγ ↦
    ⟨(mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hγ).1).1,
      fun hc ↦ (Finset.mem_sdiff.mp hγ).2
        (mem_collinearSet.mpr ⟨(mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hγ).1).1, hc⟩)⟩
  have hq_ne : ∀ γ ∈ S, q_coord γ ≠ 0 := fun γ hγ hq0 ↦ by
    have hγπ : γ ∈ π := (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hγ).1).2
    have hγA : γ ∈ A := (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hγ).1).1
    have hγeq := hdecomp γ hγπ
    rw [hq0, zero_smul, add_zero] at hγeq
    exact (Finset.mem_sdiff.mp hγ).2 (mem_collinearSet.mpr ⟨hγA, (isCollinear_iff γ α).mpr
      ⟨p_coord γ, fun hp0 ↦ h0 γ hγA (by rw [hγeq, hp0, zero_smul]), hγeq⟩⟩)
  have hstr_sub : ∀ γ ∈ S, alphaString A α γ ⊆ S := fun γ hγ ν hν ↦ by
    rw [mem_alphaString] at hν
    have hγπ : γ ∈ π := (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hγ).1).2
    have hαπ : α ∈ π := Submodule.subset_span (by simp)
    have hνπ : ν ∈ π := by
      rcases (inSameAlphaString_iff α ν γ).mp hν.2.2 with ⟨m, hsum | hdiff⟩
      · have heq : ν = (m : ℂ) • α - γ := by
          rw [Int.cast_smul_eq_zsmul]; exact eq_sub_of_add_eq hsum
        rw [heq]; exact π.sub_mem (π.smul_mem _ hαπ) hγπ
      · have heq : ν = (m : ℂ) • α + γ := by
          rw [Int.cast_smul_eq_zsmul]; exact sub_eq_iff_eq_add.mp hdiff
        rw [heq]; exact π.add_mem (π.smul_mem _ hαπ) hγπ
    exact Finset.mem_sdiff.mpr ⟨mem_subsystemOfSubspace.mpr ⟨hν.1, hνπ⟩,
      fun hm ↦ hν.2.1 (mem_collinearSet.mp hm).2⟩
  obtain ⟨c_out, hplane_eq⟩ : ∃ c_out : ℂ, ∀ (m : ℤ) (z : ℂ),
      (∀ γ ∈ S, Complex.sin (p_coord γ * (m : ℂ) * Real.pi + q_coord γ * z) ≠ 0) →
        (∑ γ ∈ S, c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2 *
          Complex.cot (p_coord γ * (m : ℂ) * Real.pi + q_coord γ * z)) + c_out = 0 := by
    let πperp : Submodule ℂ (Fin N → ℂ) :=
      { carrier := {z | ∀ w ∈ π, stdComplexBilin N w z = 0}
        add_mem' := fun ha hb w hw ↦ by simp [map_add, ha w hw, hb w hw]
        zero_mem' := fun _ _ ↦ by simp
        smul_mem' := fun c _ hz w hw ↦ by simp [map_smul, hz w hw] }
    let outReForms : Finset (πperp →ₗ[ℝ] ℝ) :=
      (A.filter fun γ ↦ γ ∉ π).image fun γ ↦
        Complex.reLm.comp (((stdComplexBilin N γ).comp πperp.subtype).restrictScalars ℝ)
    obtain ⟨yperp, hyperp⟩ := exists_forall_apply_ne_zero outReForms (fun f hf hf0 ↦ by
      rcases Finset.mem_image.mp hf with ⟨γ, hγf, rfl⟩
      obtain ⟨z, hγz, hzπ⟩ := exists_stdComplexBilin_eq_one_and_mem_orth_trig π
        (Finset.mem_filter.mp hγf).2
      have hval := LinearMap.congr_fun hf0 ⟨z, hzπ⟩
      dsimp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Submodule.coe_subtype, Complex.reLm_coe, LinearMap.zero_apply] at hval
      rw [hγz, Complex.one_re] at hval
      exact one_ne_zero hval)
    have hy_in_π : ∀ w ∈ π, stdComplexBilin N w yperp.1 = 0 := yperp.2
    have hy_out_re : ∀ γ ∈ A, γ ∉ π → (stdComplexBilin N γ yperp.1).re ≠ 0 := fun γ hγA hγnot ↦
      hyperp _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hγA, hγnot⟩))
    let O := (A \ collinearSet A α).filter fun γ ↦ γ ∉ π
    let φ₀ := wedgeEvalLinear (stdComplexBilin N) u_α v_β
    have hφ₀_base : φ₀ (wedge2 α β₀) = 1 := by
      rw [wedgeEvalLinear_wedge2, wedgeForm_apply, hα_uα, hβ_vβ, hα_vβ, hβ_uα]; ring
    let c_out : ℂ := ∑ γ ∈ O, c γ * stdComplexBilin N α γ *
      (if 0 < (stdComplexBilin N γ yperp.1).re then Complex.I else -Complex.I) *
      wedgeForm (stdComplexBilin N) α γ u_α v_β * φ₀ (wedge2 α γ)
    refine ⟨c_out, fun m z hzS ↦ ?_⟩
    let y₀ : Fin N → ℂ := ((m : ℂ) * Real.pi) • u_α + z • v_β
    let yR : ℝ → Fin N → ℂ := fun R ↦ y₀ + (-Complex.I * (R : ℂ)) • yperp.1
    have hyR_α : ∀ R : ℝ, Complex.sin (stdComplexBilin N α (yR R)) = 0 := fun R ↦ by
      have hαπ : α ∈ π := Submodule.subset_span (by simp)
      have hlin : stdComplexBilin N α (yR R) = (m : ℂ) * Real.pi := by
        simp only [yR, y₀, map_add, map_smul, smul_eq_mul, hα_uα, hα_vβ, hy_in_π α hαπ]
        ring
      rw [hlin]
      exact Complex.sin_int_mul_pi m
    have hyR_S : ∀ γ ∈ S, ∀ R : ℝ,
        stdComplexBilin N γ (yR R) = p_coord γ * (m : ℂ) * Real.pi + q_coord γ * z := by
      intro γ hγ R
      have hγπ : γ ∈ π := (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hγ).1).2
      simp only [yR, y₀, map_add, map_smul, smul_eq_mul, hy_in_π γ hγπ]
      dsimp only [p_coord, q_coord]; ring
    have hev_O : ∀ᶠ R : ℝ in atTop, ∀ γ ∈ O,
        Complex.sin (stdComplexBilin N γ (yR R)) ≠ 0 := by
      have hout_dom := eventually_ray_mem_trigRegDomain (A := O) y₀
        (fun γ hγ ↦ hy_out_re γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1
          (Finset.mem_filter.mp hγ).2)
      filter_upwards [hout_dom] with R hR γ hγ
      exact mem_trigRegDomain.mp hR γ hγ
    have hSO_union : S ∪ O = A \ collinearSet A α := by
      ext γ
      simp only [S, O, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        mem_subsystemOfSubspace, mem_collinearSet]
      tauto
    have hSO_disj : Disjoint S O := Finset.disjoint_left.mpr fun γ hS hO ↦
      (Finset.mem_filter.mp hO).2 (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hS).1).2
    have hlim_O : Tendsto
        (fun R : ℝ ↦ ∑ γ ∈ O, c γ * stdComplexBilin N α γ *
          Complex.cot (stdComplexBilin N γ (yR R)) *
          wedgeForm (stdComplexBilin N) α γ u_α v_β * φ₀ (wedge2 α γ))
        atTop (𝓝 c_out) := by
      dsimp only [c_out]
      refine tendsto_sum_finset O fun γ hγ ↦ ?_
      have hray : ∀ R : ℝ, stdComplexBilin N γ (yR R) =
          stdComplexBilin N γ y₀ - Complex.I * (R : ℂ) * stdComplexBilin N γ yperp.1 := fun R ↦ by
        simp only [yR, map_add, map_smul, smul_eq_mul]; ring
      simp_rw [hray]
      have hcot := tendsto_cot_sub_I_mul_atTop (z₀ := stdComplexBilin N γ y₀)
        (hy_out_re γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1
          (Finset.mem_filter.mp hγ).2)
      exact ((tendsto_const_nhds.mul hcot).mul tendsto_const_nhds).mul tendsto_const_nhds
    let S_val := ∑ γ ∈ S, c γ * stdComplexBilin N α γ * (q_coord γ) ^ 2 *
      Complex.cot (p_coord γ * (m : ℂ) * Real.pi + q_coord γ * z)
    have hev_tot :
        (fun R : ℝ ↦ S_val + ∑ γ ∈ O, c γ * stdComplexBilin N α γ *
          Complex.cot (stdComplexBilin N γ (yR R)) *
          wedgeForm (stdComplexBilin N) α γ u_α v_β * φ₀ (wedge2 α γ)) =ᶠ[atTop]
        fun _ ↦ 0 := by
      filter_upwards [hev_O] with R hRO
      have hβ_ne : ∀ β ∈ A, ¬IsCollinear β α → Complex.sin (stdComplexBilin N β (yR R)) ≠ 0 := by
        intro β hβA hβncol
        by_cases hβπ : β ∈ π
        · have hβS : β ∈ S := Finset.mem_sdiff.mpr
            ⟨mem_subsystemOfSubspace.mpr ⟨hβA, hβπ⟩,
              fun hm ↦ hβncol (mem_collinearSet.mp hm).2⟩
          rw [hyR_S β hβS R]
          exact hzS β hβS
        · exact hRO β (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hβA, fun hm ↦ hβncol (mem_collinearSet.mp hm).2⟩, hβπ⟩)
      have hm_res := cotangentBivectorSum_mirror_residue h0 hw hcot hα (hyR_α R) hβ_ne u_α v_β
      have hφ_res : φ₀ (∑ β ∈ A \ collinearSet A α,
          (c β * stdComplexBilin N α β * Complex.cot (stdComplexBilin N β (yR R)) *
            wedgeForm (stdComplexBilin N) α β u_α v_β) • wedge2 α β) = 0 := by
        rw [hm_res, map_zero]
      rw [← hSO_union, Finset.sum_union hSO_disj, map_add] at hφ_res
      rw [← hφ_res]
      congr 1
      · dsimp only [S_val]
        rw [map_sum]
        refine Finset.sum_congr rfl fun γ hγS ↦ ?_
        have hγπ : γ ∈ π := (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hγS).1).2
        have hwf : wedgeForm (stdComplexBilin N) α γ u_α v_β = q_coord γ := by
          rw [wedgeForm_apply, hα_uα, hα_vβ]; dsimp only [q_coord]; ring
        have hw2 : φ₀ (wedge2 α γ) = q_coord γ := by
          conv_lhs => rw [hdecomp γ hγπ]
          rw [wedge2_add_right, wedge2_smul_right, wedge2_self, smul_zero, zero_add,
            wedge2_smul_right, map_smul, hφ₀_base, smul_eq_mul, mul_one]
        rw [map_smul, smul_eq_mul, hyR_S γ hγS R, hwf, hw2]; ring
      · rw [map_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [map_smul, smul_eq_mul]
    exact tendsto_nhds_unique (tendsto_const_nhds.add hlim_O)
      (tendsto_const_nhds.congr' hev_tot.symm)
  have hβ₀S : β₀ ∈ S := Finset.mem_sdiff.mpr
    ⟨mem_subsystemOfSubspace.mpr ⟨hβ₀, Submodule.subset_span (by simp)⟩,
      fun hm ↦ hncol (mem_collinearSet.mp hm).2⟩
  have hW₀ := string_weights_eq_zero_of_plane_cotangent_sum (c := c) (β₀ := β₀)
    hS_A hq_ne hstr_sub
    (fun γ hγ ↦ hdecomp γ (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hγ).1).2)
    (fun {γ₁ γ₂ k} hsum ↦ by
      have hv := congrArg (fun x ↦ stdComplexBilin N x v_β) hsum
      rw [← Int.cast_smul_eq_zsmul (R := ℂ)] at hv
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hα_vβ, mul_zero] at hv
      have hu' := congrArg (fun x ↦ stdComplexBilin N x u_α) hsum
      rw [← Int.cast_smul_eq_zsmul (R := ℂ)] at hu'
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hα_uα, mul_one] at hu'
      exact ⟨hu', eq_neg_of_add_eq_zero_left hv⟩)
    (fun {γ₁ γ₂ k} hdiff ↦ by
      have hv := congrArg (fun x ↦ stdComplexBilin N x v_β) hdiff
      rw [← Int.cast_smul_eq_zsmul (R := ℂ)] at hv
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hα_vβ, mul_zero] at hv
      have hu' := congrArg (fun x ↦ stdComplexBilin N x u_α) hdiff
      rw [← Int.cast_smul_eq_zsmul (R := ℂ)] at hu'
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hα_uα, mul_one] at hu'
      exact ⟨hu', sub_eq_zero.mp hv⟩)
    hplane_eq hβ₀S
  have hw2_eq : (∑ γ ∈ alphaString A α β₀, c γ • stdComplexBilin N α γ • wedge2 α γ) =
      (∑ γ ∈ alphaString A α β₀, c γ * stdComplexBilin N α γ * q_coord γ) • wedge2 α β₀ := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hγπ : γ ∈ π := (mem_subsystemOfSubspace.mp
      (Finset.mem_sdiff.mp (hstr_sub β₀ hβ₀S hγ)).1).2
    have hw2_γ : wedge2 α γ = q_coord γ • wedge2 α β₀ := by
      conv_lhs => rw [hdecomp γ hγπ]
      rw [wedge2_add_right, wedge2_smul_right, wedge2_self, smul_zero, zero_add,
        wedge2_smul_right]
    rw [hw2_γ, smul_smul, smul_smul]
  rw [hw2_eq, hW₀, zero_smul]

/-- Forward part `(1)` of Theorem 2.5: if `coordTrigPrepotential A c` satisfies the commutativity
equations on `TrigAnalyticDomain`, $0 \notin \mathcal{A}$, and $C_\delta^{\alpha_0} \neq 0$, then
$(\mathcal{A}, c)$ is a Euclidean trigonometric $\vee$-system. -/
theorem isEuclideanTrigVSystem_of_satisfiesCommutativityOn {N : ℕ} {A : Finset (Fin N → ℂ)}
    {c : (Fin N → ℂ) → ℂ} (h0 : ∀ α ∈ A, α ≠ 0) (hw : HasNonzeroCollinearWeights A c)
    (hcomm : SatisfiesCommutativityOn (coordTrigPrepotential A c)
      (TrigAnalyticDomain (stdComplexBilin N) A)) :
    IsEuclideanTrigVSystem (stdComplexBilin N) A c :=
  isEuclideanTrigVSystem_of_cotangentBivectorSum h0 hw
    (cotangentBivectorSum_eq_zero_on_trigRegDomain_of_satisfiesCommutativityOn h0 hcomm)

end MirrorResidueAndLemma24

end

end Papers.arxiv_2210_03111
