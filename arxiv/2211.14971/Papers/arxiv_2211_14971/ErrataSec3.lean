module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Sanjay Kumar Pant, "A note on
   squeezing function and its generalizations", arXiv:2211.14971,
   https://arxiv.org/abs/2211.14971. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14971.SupportDomain

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Literal Counterexamples for Section 3 Comparisons (`arXiv:2211.14971`)

Formal refutations of the literal $\alpha / P$ and $\alpha / R$ inequalities in Proposition 3.2
and Corollary 3.3 of Naveen Gupta and Sanjay Kumar Pant, *A note on squeezing function and its
generalizations* (`arXiv:2211.14971`, `main.tex` lines 304–354), together with a standing
hypothesis non-vacuity witness on genuine convex $d$-balanced domains in $\mathbb{C}^2$.

## Main declarations

* `Papers.arxiv_2211_14971.erratum_prop_sq_dbal_one_false`: Proposition 3.2(1) refutation.
* `Papers.arxiv_2211_14971.erratum_prop_sq_dbal_two_false`: Proposition 3.2(2) refutation.
* `Papers.arxiv_2211_14971.erratum_cor_dbal_one_false`: Corollary 3.3(1) refutation.
* `Papers.arxiv_2211_14971.erratum_cor_dbal_two_false`: Corollary 3.3(2) refutation.
* `Papers.arxiv_2211_14971.erratum_sec3_hypotheses_nonempty`: Section 3 non-vacuity witness.

## Formalization notes

See `Papers/arxiv_2211_14971/README.md#formalization-notes`.
-/

public section

open Filter Metric Set
open scoped ComplexConjugate InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2211_14971

section Helpers

private lemma iteratedDeriv_sub_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f g : ℂ → E} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hg : DifferentiableOn ℂ g (ball 0 r)) (k : ℕ) :
    iteratedDeriv k (fun ζ ↦ f ζ - g ζ) 0 = iteratedDeriv k f 0 - iteratedDeriv k g 0 :=
  iteratedDeriv_sub ((hf.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 hr))
    ((hg.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 hr))

private lemma fderiv_comp_inv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (h0U : (0 : E) ∈ U) (h0V : (0 : E) ∈ V)
    {f g : E → E} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V)
    (hg0 : g 0 = 0) (hfg : ∀ y ∈ V, f (g y) = y) :
    (fderiv ℂ f 0).comp (fderiv ℂ g 0) = ContinuousLinearMap.id ℂ E := by
  have hf0 : HasFDerivAt f (fderiv ℂ f 0) (g 0) := by
    rw [hg0]; exact (hf.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
  have h1 := (hf0.comp 0 (hg.differentiableAt (hV.mem_nhds h0V)).hasFDerivAt).fderiv
  have hev : f ∘ g =ᶠ[𝓝 0] id := eventually_of_mem (hV.mem_nhds h0V) hfg
  rw [hev.fderiv_eq, fderiv_id] at h1; exact h1.symm

private lemma norm_fderiv_coord_le {n m : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hf0 : f 0 = 0) (j : Fin m)
    (hbound : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r, ‖f z j‖ ≤ M)
    (v : EuclideanSpace ℂ (Fin n)) : ‖(fderiv ℂ f 0 v) j‖ ≤ (M / r) * ‖v‖ := by
  have hle := schwarz_fderiv_le hr
    ((EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.comp_differentiableOn hf)
    (by simp [hf0]) hbound v
  change ‖fderiv ℂ (fun z ↦ f z j) 0 v‖ ≤ _ at hle
  rwa [fderiv_coord_apply hr hf v j] at hle

private lemma iteratedDeriv_two_comp_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {δ : ℝ} (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (ball 0 δ))
    {γ : ℂ → E} {ρ : ℝ} (hρ : 0 < ρ) (hγ : DifferentiableOn ℂ γ (ball 0 ρ)) (hγ0 : γ 0 = 0)
    (hmaps : MapsTo γ (ball 0 ρ) (ball 0 δ)) :
    iteratedDeriv 2 (fun ζ ↦ f (γ ζ)) 0 =
      fderiv ℂ (fderiv ℂ f) 0 (deriv γ 0) (deriv γ 0) +
        fderiv ℂ f 0 (iteratedDeriv 2 γ 0) := by
  have hev : deriv (fun ζ ↦ f (γ ζ)) =ᶠ[𝓝 0] fun ζ ↦ fderiv ℂ f (γ ζ) (deriv γ ζ) :=
    eventually_of_mem (ball_mem_nhds 0 hρ) fun ζ hζ ↦
      ((hf.differentiableAt (isOpen_ball.mem_nhds (hmaps hζ))).hasFDerivAt.comp_hasDerivAt ζ
        (hγ.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq]
  have hf' : DifferentiableOn ℂ (fderiv ℂ f) (ball 0 δ) :=
    ((hf.contDiffOn_of_finiteDimensional isOpen_ball (n := 2)).fderiv_of_isOpen
      isOpen_ball (by norm_num)).differentiableOn one_ne_zero
  have ha : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) 0) (γ 0) := by
    rw [hγ0]; exact (hf'.differentiableAt (ball_mem_nhds 0 hδ)).hasFDerivAt
  have h2 : HasDerivAt (deriv γ) (iteratedDeriv 2 γ 0) 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact ((hγ.deriv isOpen_ball).differentiableAt (ball_mem_nhds 0 hρ)).hasDerivAt
  simpa [hγ0] using
    ((ha.comp_hasDerivAt 0 (hγ.differentiableAt (ball_mem_nhds 0 hρ)).hasDerivAt).clm_apply
      h2).deriv

private lemma f_add_sub_fderiv_O_pow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {δ : ℝ} (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (ball 0 δ))
    {a b : ℂ → E} (ha0 : ContinuousAt a 0) (ha_val : a 0 = 0)
    (hb0 : ContinuousAt b 0) (hb_val : b 0 = 0)
    {pa pb m : ℕ} {Ca Cb : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hm1 : m ≤ 2 * pb) (hm2 : m ≤ pa + pb)
    (ha : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖a ζ‖ ≤ Ca * ‖ζ‖ ^ pa)
    (hb : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖b ζ‖ ≤ Cb * ‖ζ‖ ^ pb) :
    ∃ C : ℝ, ∀ᶠ ζ in 𝓝 (0 : ℂ),
      ‖f (a ζ + b ζ) - f (a ζ) - fderiv ℂ f 0 (b ζ)‖ ≤ C * ‖ζ‖ ^ m := by
  obtain ⟨r₀, hr₀, K, hK_nn, hlip⟩ := differentiableOn_fderiv_lipschitz_estimate hδ hf
  refine ⟨K * Cb ^ 2 + K * Ca * Cb, ?_⟩
  have hev1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖ζ‖ ≤ 1 :=
    eventually_of_mem (ball_mem_nhds 0 zero_lt_one) fun _ h ↦ (mem_ball_zero_iff.mp h).le
  have hmem_a : ball (0 : E) r₀ ∈ 𝓝 (a 0) := by rw [ha_val]; exact ball_mem_nhds 0 hr₀.1
  have hmem_ab : ball (0 : E) r₀ ∈ 𝓝 (a 0 + b 0) := by
    rw [ha_val, hb_val, add_zero]; exact ball_mem_nhds 0 hr₀.1
  filter_upwards [hev1, ha0.eventually hmem_a, (ha0.add hb0).eventually hmem_ab, ha, hb] with
    ζ hζ1 ha_b hab_b hna hnb
  obtain ⟨hl1, hl2⟩ := hlip (a ζ) ha_b (a ζ + b ζ) hab_b
  rw [add_sub_cancel_left] at hl1
  have ht1 : ‖f (a ζ + b ζ) - f (a ζ) - fderiv ℂ f (a ζ) (b ζ)‖ ≤ K * Cb ^ 2 * ‖ζ‖ ^ m :=
    hl1.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnb 2)
      hK_nn).trans <| by
      rw [mul_pow, ← pow_mul, mul_comm pb 2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hζ1 hm1)
        (by positivity)
  have ht2 : ‖(fderiv ℂ f (a ζ) - fderiv ℂ f 0) (b ζ)‖ ≤ K * Ca * Cb * ‖ζ‖ ^ m :=
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul hl2 hnb (norm_nonneg _) (by positivity)).trans <|
      (calc K * ‖a ζ‖ * (Cb * ‖ζ‖ ^ pb) ≤ K * (Ca * ‖ζ‖ ^ pa) * (Cb * ‖ζ‖ ^ pb) := by gcongr
        _ = K * Ca * Cb * ‖ζ‖ ^ (pa + pb) := by rw [pow_add]; ring).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hζ1 hm2) (by positivity))
  rw [show f (a ζ + b ζ) - f (a ζ) - fderiv ℂ f 0 (b ζ) =
      (f (a ζ + b ζ) - f (a ζ) - fderiv ℂ f (a ζ) (b ζ)) +
      (fderiv ℂ f (a ζ) - fderiv ℂ f 0) (b ζ) by rw [sub_apply]; abel]
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

private lemma parseval_two_five_of_approx {n : ℕ} {φ φ₀ : ℂ → EuclideanSpace ℂ (Fin n)}
    (hφ_diff : DifferentiableOn ℂ φ (ball 0 1)) (hφ₀_diff : DifferentiableOn ℂ φ₀ (ball 0 1))
    (hφ_maps : MapsTo φ (ball 0 1) (ball 0 1)) {v₀ v₁ : EuclideanSpace ℂ (Fin n)}
    (hφ_2 : iteratedDeriv 2 φ 0 = (2 : ℂ) • v₀) (hφ₀_5 : iteratedDeriv 5 φ₀ 0 = 0)
    {C : ℝ} (hest : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖φ ζ - φ₀ ζ - ζ ^ 5 • v₁‖ ≤ C * ‖ζ‖ ^ 6) :
    ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 ≤ 1 := by
  have hdiff12 : DifferentiableOn ℂ (fun ζ ↦ φ ζ - φ₀ ζ) (ball 0 1) := hφ_diff.sub hφ₀_diff
  have hsub_d : DifferentiableOn ℂ (fun ζ ↦ (φ ζ - φ₀ ζ) - ζ ^ 5 • v₁) (ball 0 1) :=
    hdiff12.sub (by fun_prop)
  have h0 := iteratedDeriv_eq_zero_of_norm_le_pow zero_lt_one hsub_d 5 ⟨C, hest⟩
  rw [iteratedDeriv_sub_ball zero_lt_one hdiff12 (by fun_prop) 5,
    iteratedDeriv_sub_ball zero_lt_one hφ_diff hφ₀_diff 5, hφ₀_5, sub_zero,
    iteratedDeriv_pow_smul_zero 5 v₁] at h0
  have hbes := circle_fourier_parseval_two_modes hφ_diff hφ_maps (by decide : (2 : ℕ) ≠ 5)
  rw [hφ_2, sub_eq_zero.mp h0, smul_smul, smul_smul] at hbes
  norm_num [Nat.factorial] at hbes; exact hbes

private lemma ball200_props :
    IsDBalanced (fun _ : Fin 2 ↦ 1) (ball (0 : EuclideanSpace ℂ (Fin 2)) 200) ∧
      (200 : ℝ) ≤ innerBoundaryDist (ball (0 : EuclideanSpace ℂ (Fin 2)) 200) ∧
      halfDiam (ball (0 : EuclideanSpace ℂ (Fin 2)) 200) ≤ 200 ∧
      0 < halfDiam (ball (0 : EuclideanSpace ℂ (Fin 2)) 200) + 1 ∧
      1 ≤ (dBalancedSqueezingFunction (fun _ : Fin 2 ↦ 1) (ball 0 200) (ball 0 1) 0) ^
        (Finset.univ.sup (fun _ : Fin 2 ↦ 1)) := by
  let d : Fin 2 → ℕ := fun _ ↦ 1
  have hd : ∀ i, 1 ≤ d i := fun _ ↦ le_rfl
  have hbal : IsDBalanced d (ball (0 : EuclideanSpace ℂ (Fin 2)) 200) :=
    (isDBalanced_one_iff_balanced _).mpr balanced_ball_zero
  have hne : (ball (0 : EuclideanSpace ℂ (Fin 2)) 200).Nonempty := ⟨0, mem_ball_self (by norm_num)⟩
  have hproper : ball (0 : EuclideanSpace ℂ (Fin 2)) 200 ≠ univ := fun h ↦ by
    have hm : (200 : ℂ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2)) ∈
        ball (0 : EuclideanSpace ℂ (Fin 2)) 200 := h ▸ mem_univ _
    simp [norm_smul] at hm
  have hfront := frontier_nonempty_of_isOpen_isBounded isOpen_ball
    (isBounded_ball (x := (0 : EuclideanSpace ℂ (Fin 2))) (r := 200)) (mem_ball_self (by norm_num))
  have ha : (200 : ℝ) ≤ innerBoundaryDist (ball (0 : EuclideanSpace ℂ (Fin 2)) 200) := by
    rw [innerBoundaryDist_def]; refine (Metric.le_infDist hfront).mpr fun w hw ↦ ?_
    rw [frontier_ball (0 : EuclideanSpace ℂ (Fin 2)) (by norm_num), mem_sphere_zero_iff_norm] at hw
    rw [dist_zero_left, hw]
  have hr : halfDiam (ball (0 : EuclideanSpace ℂ (Fin 2)) 200) ≤ 200 := by
    rw [halfDiam_def]
    linarith [Metric.diam_ball (x := (0 : EuclideanSpace ℂ (Fin 2))) (r := 200) (by norm_num)]
  have hr_pos : 0 < halfDiam (ball (0 : EuclideanSpace ℂ (Fin 2)) 200) + 1 := by
    rw [halfDiam_def]; linarith [Metric.diam_nonneg (s := ball (0 : EuclideanSpace ℂ (Fin 2)) 200)]
  let f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun z ↦ (200 : ℂ) • z
  have hf_mem : f ∈ univalentHolomorphicMaps (ball 0 1) (ball 0 200) := by
    refine ⟨(differentiable_id.const_smul (200 : ℂ)).differentiableOn, fun z hz ↦ ?_,
      fun x _ y _ hxy ↦ ?_⟩
    · rw [mem_ball_zero_iff] at hz ⊢; rw [norm_smul, Complex.norm_ofNat]; linarith
    · simpa [f, Complex.real_smul] using congrArg ((200 : ℝ)⁻¹ • ·) hxy
  have hS : (1 : ℝ) ≤ dBalancedSqueezingFunction d (ball 0 200) (ball 0 1) 0 := by
    refine dBalancedSqueezingFunction_ge_of_subset_image hd isOpen_ball hne hbal hproper zero_lt_one
      hf_mem (by simp [f]) fun w hw ↦ ?_
    rw [mem_dMinkowskiSublevel_iff, ← mem_iff_dMinkowskiFunction_lt_one hd isOpen_ball hne hbal,
      mem_ball_zero_iff] at hw
    refine ⟨((200 : ℂ)⁻¹) • w, mem_ball_zero_iff.mpr ?_,
      smul_inv_smul₀ (by norm_num : (200 : ℂ) ≠ 0) w⟩
    rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith
  exact ⟨hbal, ha, hr, hr_pos, one_le_pow₀ hS⟩

private lemma complex_norm_sub_sq (w₁ w₂ : ℂ) :
    ‖w₁ - w₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 - 2 * (w₁ * starRingEnd ℂ w₂).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]

private lemma norm_one_coord_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).trans (by rw [hz, one_pow])

end Helpers

section WitnessOneK0

private noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma omega3_eq : omega3 = (-1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  rw [omega3, show 2 * Real.pi * Complex.I / 3 = (((Real.pi - Real.pi / 3 : ℝ) : ℂ)) * Complex.I
    by push_cast; ring, Complex.exp_mul_I,
    show Complex.cos ((Real.pi - Real.pi / 3 : ℝ) : ℂ) = (-1 / 2 : ℝ) by
      rw [← Complex.ofReal_cos, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num,
    show Complex.sin ((Real.pi - Real.pi / 3 : ℝ) : ℂ) = (Real.sqrt 3 / 2 : ℝ) by
      rw [← Complex.ofReal_sin, Real.sin_pi_sub, Real.sin_pi_div_three]]

private lemma omega3_re : omega3.re = -1 / 2 := by simp [omega3_eq]
private lemma omega3_im : omega3.im = Real.sqrt 3 / 2 := by simp [omega3_eq]

private lemma omega3_sq_eq :
    omega3 ^ 2 = (-1 / 2 : ℝ) + (-Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, Complex.mul_re, omega3_re, omega3_im, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, sub_zero, Complex.ofReal_im, Complex.I_im, mul_one]; linarith
  · simp only [sq, Complex.mul_im, omega3_re, omega3_im, Complex.add_im, Complex.ofReal_im,
      Complex.I_im, mul_one, zero_add, Complex.ofReal_re, Complex.I_re, mul_zero]; ring

private lemma omega3_sq_re : (omega3 ^ 2).re = -1 / 2 := by simp [omega3_sq_eq]
private lemma omega3_sq_im : (omega3 ^ 2).im = -Real.sqrt 3 / 2 := by simp [omega3_sq_eq]

private lemma omega3_norm : ‖omega3‖ = 1 := by
  rw [omega3, show 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma omega3_conj : starRingEnd ℂ omega3 = omega3 ^ 2 := by
  apply Complex.ext
  · simp [omega3_re, omega3_sq_re]
  · simp [omega3_im, omega3_sq_im]; ring

private lemma omega3_pow_three : omega3 ^ 3 = 1 := by
  rw [omega3, ← Complex.exp_nat_mul, show (3 : ℕ) * (2 * Real.pi * Complex.I / 3) =
    2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]

private lemma omega3_conj_sum : ∑ m : Fin 3, (starRingEnd ℂ omega3) ^ (m : ℕ) = 0 := by
  rw [Fin.sum_univ_three, omega3_conj]
  have h4 : (omega3 ^ 2) ^ 2 = omega3 :=
    calc (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 := by ring
      _ = omega3 := by rw [omega3_pow_three, one_mul]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two, h4]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, omega3_re, omega3_sq_re, Complex.zero_re]; ring
  · simp only [Complex.add_im, Complex.one_im, omega3_im, omega3_sq_im, Complex.zero_im]; ring

private lemma omega3_diff_mem (m₁ m₂ : Fin 3) :
    omega3 ^ (m₁ : ℕ) * starRingEnd ℂ (omega3 ^ (m₂ : ℕ)) = 1 ∨
    omega3 ^ (m₁ : ℕ) * starRingEnd ℂ (omega3 ^ (m₂ : ℕ)) = omega3 ∨
    omega3 ^ (m₁ : ℕ) * starRingEnd ℂ (omega3 ^ (m₂ : ℕ)) = omega3 ^ 2 := by
  rw [map_pow, omega3_conj, ← pow_mul, ← pow_add]
  set k := (m₁ : ℕ) + 2 * (m₂ : ℕ)
  have hpow : omega3 ^ k = omega3 ^ (k % 3) := by
    nth_rw 1 [← Nat.div_add_mod k 3, pow_add, pow_mul, omega3_pow_three, one_pow, one_mul]
  rw [hpow]; have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with h | h | h <;> simp [h]

private noncomputable def g₀ : Fin 3 → EuclideanSpace ℂ (Fin 2) :=
  fun m ↦ WithLp.toLp 2 ![2, omega3 ^ (m : ℕ)]

private noncomputable def K₀ : Set (EuclideanSpace ℂ (Fin 2)) :=
  supportDomain (217 / 100) ![1, 2] g₀

private lemma d₀_ge_one : ∀ i : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) i :=
  fun i ↦ by fin_cases i <;> decide

private lemma K₀_support_sum_le : ∀ ξ ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
    supportFun (217 / 100) ![1, 2] g₀ ξ + supportFun (217 / 100) ![1, 2] g₀ (-ξ) ≤
      Real.sqrt (39 / 2) := by
  have hnorm_g (m : Fin 3) : ‖g₀ m‖ = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, g₀, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_pow, omega3_norm, one_pow]; norm_num
  have hsqrt5 : Real.sqrt 5 < 2237 / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hdub_le : (217 / 100 : ℝ) + Real.sqrt 5 ≤ Real.sqrt (39 / 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (217 / 100 : ℝ) + Real.sqrt 5)]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)])
  have halpha : 2 * (217 / 100 : ℝ) ≤ Real.sqrt (39 / 2) :=
    (Real.lt_sqrt_of_sq_lt (by norm_num)).le
  refine supportFun_add_neg_le_of (α₀ := 217 / 100) (D_ub := Real.sqrt (39 / 2)) ![1, 2] g₀
    halpha (fun m ↦ by rw [hnorm_g m]; exact hdub_le) (fun m₁ m₂ u v hu hv ↦ ?_)
  rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, dBalancedDilate_apply, g₀, Matrix.cons_val_zero, pow_one,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  let z := u * starRingEnd ℂ v; let x := z.re; let y := z.im
  have hxy : x ^ 2 + y ^ 2 = 1 := norm_one_coord_sq (by simp [z, hu, hv])
  have h1 : ‖u * 2 - v * 2‖ ^ 2 = 8 - 8 * x := by
    rw [complex_norm_sub_sq]; simp only [norm_mul, Complex.norm_ofNat, hu, hv, one_mul, map_mul]
    rw [show (u * 2 * (starRingEnd ℂ v * starRingEnd ℂ 2)).re = 4 * x by
      rw [show (u * 2) * (starRingEnd ℂ v * starRingEnd ℂ (2 : ℂ)) = (4 : ℝ) * z by
        dsimp [z]; rw [map_ofNat]; ring, Complex.re_ofReal_mul]]; ring
  let w : ℂ := omega3 ^ (m₁ : ℕ) * starRingEnd ℂ (omega3 ^ (m₂ : ℕ))
  have h2 : ‖u ^ 2 * omega3 ^ (m₁ : ℕ) - v ^ 2 * omega3 ^ (m₂ : ℕ)‖ ^ 2 =
      2 - 2 * (z ^ 2 * w).re := by
    rw [complex_norm_sub_sq]
    simp only [norm_mul, norm_pow, hu, hv, omega3_norm, one_pow, one_mul, map_mul, map_pow]
    rw [show u ^ 2 * omega3 ^ (m₁ : ℕ) *
        ((starRingEnd ℂ v) ^ 2 * (starRingEnd ℂ omega3) ^ (m₂ : ℕ)) = z ^ 2 * w by
      dsimp [z, w]; simp only [map_pow]; ring]; norm_num
  have hre_w (c : ℂ) : (z ^ 2 * c).re = (x ^ 2 - y ^ 2) * c.re - 2 * x * y * c.im := by
    dsimp [x, y]; simp only [sq, Complex.mul_re, Complex.mul_im]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change ‖u * 2 - v * 2‖ ^ 2 + ‖u ^ 2 * omega3 ^ (m₁ : ℕ) - v ^ 2 * omega3 ^ (m₂ : ℕ)‖ ^ 2 ≤
    39 / 2
  rw [h1, h2]; dsimp [w]
  rcases omega3_diff_mem m₁ m₂ with hw | hw | hw <;> rw [hw]
  · rw [hre_w, Complex.one_re, Complex.one_im]; nlinarith [sq_nonneg (x + 1)]
  · rw [hre_w, omega3_re, omega3_im]
    nlinarith [mul_self_nonneg (y - (Real.sqrt 3 / 7) * x), mul_self_nonneg (8 * x + 7)]
  · rw [hre_w, omega3_sq_re, omega3_sq_im]
    nlinarith [mul_self_nonneg (y + (Real.sqrt 3 / 7) * x), mul_self_nonneg (8 * x + 7)]

private lemma K₀_props :
    IsOpen K₀ ∧ K₀.Nonempty ∧ Convex ℝ K₀ ∧ Bornology.IsBounded K₀ ∧ IsDBalanced ![1, 2] K₀ ∧
      217 / 100 ≤ innerBoundaryDist K₀ ∧ 0 < halfDiam K₀ ∧
      halfDiam K₀ ≤ Real.sqrt (39 / 8) := by
  have hbdd : Bornology.IsBounded K₀ :=
    supportDomain_isBounded (Real.sqrt_nonneg _) ![1, 2] g₀ K₀_support_sum_le
  have hhd_le : halfDiam K₀ ≤ Real.sqrt (39 / 8) :=
    (halfDiam_supportDomain_le (Real.sqrt_nonneg _) ![1, 2] g₀ K₀_support_sum_le).trans_eq <| by
      rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
      conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
      congr 1; norm_num
  have hhd_pos : 0 < halfDiam K₀ := by
    let w : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have hw : w ∈ K₀ := ball_subset_supportDomain _ _ _
      (mem_ball_zero_iff.mpr (by simp [w]; norm_num))
    have hd := Metric.dist_le_diam_of_mem hbdd hw (zero_mem_supportDomain (by norm_num) _ _)
    rw [dist_zero_right, show ‖w‖ = 1 by simp [w]] at hd; rw [halfDiam_def]; linarith
  exact ⟨supportDomain_isOpen (217 / 100) ![1, 2] g₀,
    supportDomain_nonempty (α₀ := 217 / 100) (by norm_num) ![1, 2] g₀,
    supportDomain_convex (217 / 100) ![1, 2] g₀, hbdd,
    supportDomain_isDBalanced (α₀ := 217 / 100) (by norm_num) ![1, 2] g₀,
    le_innerBoundaryDist_supportDomain (α₀ := 217 / 100) (by norm_num) ![1, 2] g₀ hbdd,
    hhd_pos, hhd_le⟩

private lemma dBalancedSqueezingFunction_K₀_le :
    dBalancedSqueezingFunction ![1, 2] K₀ (ball 0 1) 0 ≤ 976 / 1000 := by
  rw [dBalancedSqueezingFunction_def]; refine Real.sSup_le ?_ (by norm_num)
  rintro r ⟨_, f, hf, hf0, hsub⟩; by_contra hlt; push Not at hlt
  let r' : ℝ := 976 / 1000; have hr'_pos : 0 < r' := by norm_num
  obtain ⟨himg_open, hbih⟩ :=
    isBiholomorphicOn_image_of_differentiableOn_injOn isOpen_ball hf.1 hf.2.2
  obtain ⟨f_inv, hbih_inv, hleft, hright⟩ := hbih.exists_symm
  rw [Complex.isBiholomorphicOn_iff] at hbih_inv; obtain ⟨hinv_diff, hinv_bij, -⟩ := hbih_inv
  have h0_img : (0 : EuclideanSpace ℂ (Fin 2)) ∈ f '' ball 0 1 :=
    ⟨0, mem_ball_self zero_lt_one, hf0⟩
  have hf_inv0 : f_inv 0 = 0 := by have h := hleft (mem_ball_self zero_lt_one); rwa [hf0] at h
  let p (m : Fin 3) (ζ : ℂ) : EuclideanSpace ℂ (Fin 2) :=
    dBalancedDilate ![1, 2] ((r' : ℂ) * ζ) (g₀ m)
  have hp_mem (m : Fin 3) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
      p m ζ ∈ dMinkowskiSublevel ![1, 2] K₀ r := by
    rw [mem_dMinkowskiSublevel_iff, dMinkowskiFunction_def]
    let t : ℝ := (r' + r) / 2; have ht_pos : 0 < t := by dsimp [t]; linarith
    have hpt : dBalancedDilate ![1, 2] ((t : ℂ)⁻¹) (p m ζ) ∈ K₀ := by
      dsimp [p]; rw [dBalancedDilate_mul]
      refine mem_supportDomain_dBalancedDilate_of_norm_lt_one (by norm_num) d₀_ge_one g₀ ?_ m
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le, inv_mul_lt_one₀ ht_pos]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hζ).le hr'_pos.le).trans_lt
        (by dsimp [t]; linarith)
    have hle : dMinkowskiFunction ![1, 2] K₀ (p m ζ) ≤ t :=
      csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht_pos, hpt⟩
    exact hle.trans_lt (by dsimp [t]; linarith)
  have hp_diff (m : Fin 3) : Differentiable ℂ (p m) :=
    (differentiable_dBalancedDilate_scalar ![1, 2] (g₀ m)).comp
      (differentiable_id.const_mul (r' : ℂ))
  have hp0 (m : Fin 3) : p m 0 = 0 := by simp [p, dBalancedDilate_zero_scalar d₀_ge_one]
  let γ (m : Fin 3) (ζ : ℂ) : EuclideanSpace ℂ (Fin 2) := f_inv (p m ζ)
  have hγ_maps (m : Fin 3) : MapsTo (γ m) (ball (0 : ℂ) 1) (ball 0 1) :=
    fun _ hζ ↦ hinv_bij.mapsTo (hsub (hp_mem m hζ))
  have hγ_diff (m : Fin 3) : DifferentiableOn ℂ (γ m) (ball (0 : ℂ) 1) :=
    hinv_diff.comp (hp_diff m).differentiableOn fun _ hζ ↦ hsub (hp_mem m hζ)
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v₁ : EuclideanSpace ℂ (Fin 2) := (2 * (r' : ℂ)) • e₀
  let c₁ : EuclideanSpace ℂ (Fin 2) := fderiv ℂ f_inv 0 v₁
  have hp_eq (m : Fin 3) (ζ : ℂ) : p m ζ =
      ((2 * (r' : ℂ)) * ζ) • e₀ + (((r' : ℂ) ^ 2 * omega3 ^ (m : ℕ)) * ζ ^ 2) • e₁ := by
    ext i; fin_cases i <;> simp [p, e₀, e₁, dBalancedDilate_apply, g₀] <;> ring
  have hp_d0 (m : Fin 3) : HasDerivAt (p m) v₁ 0 := by
    rw [show p m = (fun ζ ↦ ((2 * (r' : ℂ)) * ζ) • e₀) +
        (fun ζ ↦ (((r' : ℂ) ^ 2 * omega3 ^ (m : ℕ)) * ζ ^ 2) • e₁) from funext (hp_eq m)]
    simpa [v₁] using (((hasDerivAt_id (0 : ℂ)).const_mul (2 * (r' : ℂ))).smul_const e₀).add
      (((hasDerivAt_pow 2 (0 : ℂ)).const_mul ((r' : ℂ) ^ 2 * omega3 ^ (m : ℕ))).smul_const e₁)
  have hγ_d0 (m : Fin 3) : deriv (γ m) 0 = c₁ := by
    have hfa : HasFDerivAt f_inv (fderiv ℂ f_inv 0) (p m 0) := by
      rw [hp0 m]; exact (hinv_diff.differentiableAt (himg_open.mem_nhds h0_img)).hasFDerivAt
    exact (hfa.comp_hasDerivAt 0 (hp_d0 m)).deriv
  have hc₁_comp : fderiv ℂ f 0 c₁ = v₁ := by
    simpa [c₁] using DFunLike.congr_fun (fderiv_comp_inv_zero isOpen_ball himg_open
      (mem_ball_self zero_lt_one) h0_img hf.1 hinv_diff hf_inv0 fun _ hy ↦ hright hy) v₁
  let c₂ (m : Fin 3) : EuclideanSpace ℂ (Fin 2) := (2 : ℂ)⁻¹ • iteratedDeriv 2 (γ m) 0
  have hf1_d : DifferentiableOn ℂ (fun z ↦ f z 1) (ball 0 1) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable.comp_differentiableOn hf.1
  let Q : ℂ := (2 : ℂ)⁻¹ * fderiv ℂ (fderiv ℂ (fun z ↦ f z 1)) 0 c₁ c₁
  have hc₂_eval (m : Fin 3) : (fderiv ℂ f 0 (c₂ m)) 1 = (r' : ℂ) ^ 2 * omega3 ^ (m : ℕ) - Q := by
    have h2 := iteratedDeriv_two_comp_zero zero_lt_one hf1_d zero_lt_one (hγ_diff m)
      (by simp [γ, hp0 m, hf_inv0]) (hγ_maps m)
    have heq_fγ : (fun ζ : ℂ ↦ f (γ m ζ) 1) =ᶠ[𝓝 0]
        fun ζ : ℂ ↦ ζ ^ 2 * ((r' : ℂ) ^ 2 * omega3 ^ (m : ℕ)) := by
      filter_upwards [ball_mem_nhds 0 zero_lt_one] with ζ hζ
      rw [hright (hsub (hp_mem m hζ))]; simp only [p, dBalancedDilate_apply, g₀,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [heq_fγ.iteratedDeriv_eq 2,
      show iteratedDeriv 2 (fun ζ : ℂ ↦ ζ ^ 2 * ((r' : ℂ) ^ 2 * omega3 ^ (m : ℕ))) 0 =
        (2 : ℂ) * ((r' : ℂ) ^ 2 * omega3 ^ (m : ℕ)) by
        have h := iteratedDeriv_pow_smul_zero 2 ((r' : ℂ) ^ 2 * omega3 ^ (m : ℕ))
        simp [smul_eq_mul] at h ⊢,
      hγ_d0 m, show iteratedDeriv 2 (γ m) 0 = (2 : ℂ) • c₂ m by simp [c₂, smul_smul],
      map_smul, smul_eq_mul, fderiv_coord_apply zero_lt_one hf.1 (c₂ m) 1] at h2
    have hdiv := congrArg ((2 : ℂ)⁻¹ * ·) h2
    ring_nf at hdiv ⊢; exact sub_eq_zero.mp (by linear_combination -hdiv)
  have hsum_3r2 : ∑ m : Fin 3, (starRingEnd ℂ omega3) ^ (m : ℕ) * (fderiv ℂ f 0 (c₂ m)) 1 =
      3 * (r' : ℂ) ^ 2 := by
    simp_rw [hc₂_eval, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, omega3_conj_sum,
      zero_mul, sub_zero]
    have hterm (m : Fin 3) :
        (starRingEnd ℂ omega3) ^ (m : ℕ) * ((r' : ℂ) ^ 2 * omega3 ^ (m : ℕ)) = (r' : ℂ) ^ 2 := by
      rw [mul_left_comm, ← mul_pow, show starRingEnd ℂ omega3 * omega3 = 1 by
        rw [omega3_conj, ← pow_succ, omega3_pow_three], one_pow, mul_one]
    simp [hterm]
  have hnorm_sum : 3 * r' ^ 2 ≤ ∑ m : Fin 3, ‖(fderiv ℂ f 0 (c₂ m)) 1‖ := by
    rw [← show ‖(3 : ℂ) * (r' : ℂ) ^ 2‖ = 3 * r' ^ 2 by
      rw [norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr'_pos.le],
      ← hsum_3r2]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ by
      rw [norm_mul, norm_pow, Complex.norm_conj, omega3_norm, one_pow, one_mul])
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin 3, r' ^ 2 ≤ ‖(fderiv ℂ f 0 (c₂ m₀)) 1‖ := by
    by_contra hall; push Not at hall
    have hlt_sum := Finset.sum_lt_sum (fun m _ ↦ (hall m).le) ⟨0, Finset.mem_univ 0, hall 0⟩
    simp at hlt_sum; linarith
  have hfb (j : Fin 2) : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1, ‖f z j‖ ≤ 217 / 100 :=
    fun z hz ↦ (norm_coord_lt_of_mem_supportDomain (by norm_num) ![1, 2] g₀ j
      (fun m ↦ by fin_cases j <;> simp [g₀, omega3_norm] <;> norm_num) (hf.2.1 hz)).le
  have hschwarz_0 : 2 * r' ≤ (217 / 100) * ‖c₁‖ := by
    have hle := norm_fderiv_coord_le zero_lt_one hf.1 hf0 0 (hfb 0) c₁
    rw [hc₁_comp] at hle
    simpa [v₁, e₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le] using hle
  have hschwarz_1 : r' ^ 2 ≤ (217 / 100) * ‖c₂ m₀‖ := by
    have hle := norm_fderiv_coord_le zero_lt_one hf.1 hf0 1 (hfb 1) (c₂ m₀)
    rw [div_one] at hle; exact hm₀.trans hle
  have hbes := circle_fourier_parseval_two_modes (hγ_diff m₀) (hγ_maps m₀) (by decide : (1 : ℕ) ≠ 2)
  rw [show ((Nat.factorial 1 : ℂ)⁻¹) • iteratedDeriv 1 (γ m₀) 0 = c₁ by
        simp [iteratedDeriv_one, hγ_d0 m₀],
      show ((Nat.factorial 2 : ℂ)⁻¹) • iteratedDeriv 2 (γ m₀) 0 = c₂ m₀ by norm_num [c₂]] at hbes
  have hfinal : (2 * r') ^ 2 + (r' ^ 2) ^ 2 ≤ (217 / 100) ^ 2 := by
    nlinarith [sq_nonneg (2 * r'), sq_nonneg (r' ^ 2)]
  dsimp [r'] at hfinal; norm_num at hfinal

end WitnessOneK0

section WitnessTwoK1

private noncomputable def g₁ : Unit → EuclideanSpace ℂ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]

private noncomputable def K₁ : Set (EuclideanSpace ℂ (Fin 2)) :=
  supportDomain (13 / 10) ![2, 5] g₁

private noncomputable def Ω₁₀₀ : Set (EuclideanSpace ℂ (Fin 2)) := (100 : ℂ) • K₁

private lemma d₁_ge_one : ∀ i : Fin 2, 1 ≤ (![2, 5] : Fin 2 → ℕ) i :=
  fun i ↦ by fin_cases i <;> decide

private lemma K₁_support_sum_le : ∀ ξ ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
    supportFun (13 / 10) ![2, 5] g₁ ξ + supportFun (13 / 10) ![2, 5] g₁ (-ξ) ≤
      8 * Real.sqrt 3 / 5 := by
  have hnorm_g : ‖g₁ ()‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, g₁, PiLp.toLp_apply, Matrix.cons_val_zero, norm_one, one_pow,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hsqrt3_gt : 1732 / 1000 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 1415 / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine supportFun_add_neg_le_of (α₀ := 13 / 10) (D_ub := 8 * Real.sqrt 3 / 5) ![2, 5] g₁
    (by linarith) (fun m ↦ by rw [show m = () from Subsingleton.elim _ _, hnorm_g]; linarith)
    fun _ _ u v hu hv ↦ ?_
  have hsq_dub : (8 * Real.sqrt 3 / 5) ^ 2 = 192 / 25 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 8 * Real.sqrt 3 / 5),
    hsq_dub]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, dBalancedDilate_apply, g₁, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one]
  let z := u * starRingEnd ℂ v; let t := z.re; let y := z.im
  have hty : t ^ 2 + y ^ 2 = 1 := norm_one_coord_sq (by simp [z, hu, hv])
  have h2 : ‖u ^ 2 - v ^ 2‖ ^ 2 = 2 - 2 * (z ^ 2).re := by
    rw [complex_norm_sub_sq, norm_pow, norm_pow, hu, hv, one_pow,
      show u ^ 2 * starRingEnd ℂ (v ^ 2) = z ^ 2 by dsimp [z]; rw [map_pow]; ring]; norm_num
  have h5 : ‖u ^ 5 - v ^ 5‖ ^ 2 = 2 - 2 * (z ^ 5).re := by
    rw [complex_norm_sub_sq, norm_pow, norm_pow, hu, hv, one_pow,
      show u ^ 5 * starRingEnd ℂ (v ^ 5) = z ^ 5 by dsimp [z]; rw [map_pow]; ring]; norm_num
  have hre2 : (z ^ 2).re = 2 * t ^ 2 - 1 := by
    have : (z ^ 2).re = t ^ 2 - y ^ 2 := by simp [t, y, sq]
    linarith
  have hre5 : (z ^ 5).re = 16 * t ^ 5 - 20 * t ^ 3 + 5 * t := by
    have hpow : z ^ 5 = (t + y * Complex.I) ^ 5 := by congr 1; apply Complex.ext <;> simp [t, y]
    have hre_raw : (z ^ 5).re = t ^ 5 - 10 * t ^ 3 * y ^ 2 + 5 * t * y ^ 4 := by
      rw [hpow]
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, sub_zero, Complex.add_im, Complex.ofReal_im, Complex.I_im,
        mul_one, zero_add, Complex.mul_im]; ring
    rw [hre_raw, show y ^ 4 = (y ^ 2) ^ 2 by ring, show y ^ 2 = 1 - t ^ 2 by linarith]; ring
  have h1mt : 0 ≤ 1 - t := by nlinarith [sq_nonneg y]
  have h1pt : 0 ≤ 1 + t := by nlinarith [sq_nonneg y]
  have hpos_sos : 0 ≤ 192 / 25 - (6 - 10 * t - 4 * t ^ 2 + 40 * t ^ 3 - 32 * t ^ 5) := by
    rw [show 192 / 25 - (6 - 10 * t - 4 * t ^ 2 + 40 * t ^ 3 - 32 * t ^ 5) =
      32 * (1 + t) * (t ^ 2 - t / 2 - 1 / 5) ^ 2 + (16 / 5) * (1 - t) * (t + 3 / 10) ^ 2 +
      (28 / 25) * (t + 43 / 140) ^ 2 + 111 / 17500 by ring]; positivity
  change ‖u ^ 2 - v ^ 2‖ ^ 2 + ‖u ^ 5 - v ^ 5‖ ^ 2 ≤ 192 / 25
  rw [h2, h5, hre2, hre5]; linarith

private lemma K₁_isBounded : Bornology.IsBounded K₁ :=
  supportDomain_isBounded (by positivity) ![2, 5] g₁ K₁_support_sum_le

private lemma Ω₁₀₀_props :
    IsOpen Ω₁₀₀ ∧ Ω₁₀₀.Nonempty ∧ Convex ℝ Ω₁₀₀ ∧ Bornology.IsBounded Ω₁₀₀ ∧
      IsDBalanced ![2, 5] Ω₁₀₀ ∧ 130 ≤ innerBoundaryDist Ω₁₀₀ ∧
      halfDiam Ω₁₀₀ ≤ 80 * Real.sqrt 3 := by
  have hΩ_open : IsOpen Ω₁₀₀ :=
    (supportDomain_isOpen (13 / 10) ![2, 5] g₁).smul₀ (by norm_num : (100 : ℂ) ≠ 0)
  have h0 : (0 : EuclideanSpace ℂ (Fin 2)) ∈ Ω₁₀₀ :=
    ⟨0, zero_mem_supportDomain (α₀ := 13 / 10) (by norm_num) ![2, 5] g₁, by simp⟩
  have hΩ_bdd : Bornology.IsBounded Ω₁₀₀ := by
    obtain ⟨C, hC⟩ := K₁_isBounded.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.mpr ⟨100 * max C 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzC := (mem_closedBall_zero_iff.mp (hC hz)).trans (le_max_left C 0)
    rw [norm_smul, Complex.norm_ofNat]; nlinarith
  have hΩ_conv : Convex ℝ Ω₁₀₀ := by
    rw [show Ω₁₀₀ = (100 : ℝ) • K₁ by
      ext w; constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by
        ext i; simp [Complex.real_smul]⟩]
    exact (supportDomain_convex (13 / 10) ![2, 5] g₁).smul (100 : ℝ)
  have hΩ_bal : IsDBalanced ![2, 5] Ω₁₀₀ := by
    rintro _ ⟨z, hz, rfl⟩ c hc
    refine ⟨dBalancedDilate ![2, 5] c z,
      supportDomain_isDBalanced (α₀ := 13 / 10) (by norm_num) ![2, 5] g₁ z hz c hc, ?_⟩
    ext i; simp [dBalancedDilate_apply]; ring
  have h130 : 130 ≤ innerBoundaryDist Ω₁₀₀ := by
    have hball : ball (0 : EuclideanSpace ℂ (Fin 2)) 130 ⊆ Ω₁₀₀ := fun w hw ↦ by
      refine ⟨((100 : ℂ)⁻¹) • w, ball_subset_supportDomain _ _ _ ?_,
        smul_inv_smul₀ (by norm_num : (100 : ℂ) ≠ 0) w⟩
      rw [mem_ball_zero_iff] at hw ⊢; rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith
    rw [innerBoundaryDist_def]
    refine (Metric.le_infDist (frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd h0)).mpr
      fun w hw ↦ ?_
    rw [dist_zero_left]; by_contra hlt; push Not at hlt
    exact (hΩ_open.interior_eq ▸ hw.2) (hball (mem_ball_zero_iff.mpr hlt))
  have hhd : halfDiam Ω₁₀₀ ≤ 80 * Real.sqrt 3 := by
    have hK₁_hd : halfDiam K₁ ≤ 4 * Real.sqrt 3 / 5 :=
      (halfDiam_supportDomain_le (by positivity) ![2, 5] g₁ K₁_support_sum_le).trans_eq (by ring)
    rw [halfDiam_def]
    have hdiam : Metric.diam Ω₁₀₀ ≤ 160 * Real.sqrt 3 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
      rw [dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_ofNat, ← dist_eq_norm]
      have hd := Metric.dist_le_diam_of_mem K₁_isBounded hz₁ hz₂
      rw [halfDiam_def] at hK₁_hd; linarith
    linarith
  exact ⟨hΩ_open, ⟨0, h0⟩, hΩ_conv, hΩ_bdd, hΩ_bal, h130, hhd⟩

private lemma squeezingFunction_K₁_le :
    squeezingFunction K₁ 0 ≤ (13 / 10) / Real.sqrt 2 := by
  rw [squeezingFunction_def]; refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨hr_pos, f, hf, hf0, hsub⟩
  have hK₁_open := supportDomain_isOpen (13 / 10) ![2, 5] g₁
  have hK₁_conv := supportDomain_convex (13 / 10) ![2, 5] g₁
  obtain ⟨himg_open, hbih⟩ := isBiholomorphicOn_image_of_differentiableOn_injOn hK₁_open hf.1 hf.2.2
  obtain ⟨f_inv, hbih_inv, hleft, -⟩ := hbih.exists_symm
  rw [Complex.isBiholomorphicOn_iff] at hbih_inv; obtain ⟨hinv_diff, hinv_bij, -⟩ := hbih_inv
  have h0_K₁ : (0 : EuclideanSpace ℂ (Fin 2)) ∈ K₁ :=
    zero_mem_supportDomain (α₀ := 13 / 10) (by norm_num) ![2, 5] g₁
  have hf_inv0 : f_inv 0 = 0 := by have h := hleft h0_K₁; rwa [hf0] at h
  have hcomp_inv : (fderiv ℂ f_inv 0).comp (fderiv ℂ f 0) = ContinuousLinearMap.id ℂ _ :=
    fderiv_comp_inv_zero himg_open hK₁_open ⟨0, h0_K₁, hf0⟩ h0_K₁ hinv_diff hf.1 hf0
      fun _ hx ↦ hleft hx
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hinv_diff_ball : DifferentiableOn ℂ f_inv (ball 0 r) := hinv_diff.mono hsub
  have hlower (j : Fin 2) : r / (13 / 10) ≤ ‖fderiv ℂ f 0 (EuclideanSpace.single j 1)‖ := by
    have hbound : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) r, ‖f_inv w j‖ ≤ 13 / 10 :=
      fun w hw ↦ (norm_coord_lt_of_mem_supportDomain (by norm_num) ![2, 5] g₁ j
        (fun _ ↦ by fin_cases j <;> simp [g₁] <;> norm_num) (hinv_bij.mapsTo (hsub hw))).le
    have hsch := norm_fderiv_coord_le hr_pos hinv_diff_ball hf_inv0 j hbound
      (fderiv ℂ f 0 (EuclideanSpace.single j 1))
    have hid : ‖(fderiv ℂ f_inv 0 (fderiv ℂ f 0 (EuclideanSpace.single j 1))) j‖ = 1 := by
      simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ ‖v j‖)
        (DFunLike.congr_fun hcomp_inv (EuclideanSpace.single j 1))
    rw [hid] at hsch
    have hm := mul_le_mul_of_nonneg_right hsch hr_pos.le
    rw [one_mul, mul_right_comm, div_mul_cancel₀ _ hr_pos.ne', mul_comm] at hm
    exact (div_le_iff₀ (by norm_num)).mpr hm
  have hf_ball : DifferentiableOn ℂ f (ball 0 (13 / 10)) :=
    hf.1.mono (ball_subset_supportDomain (13 / 10) ![2, 5] g₁)
  have hparse (ρ : ℝ) (hρ : ρ ∈ Ioo 0 1) :
      ρ ^ 2 * (‖fderiv ℂ f 0 e₀‖ ^ 2 + ‖fderiv ℂ f 0 e₁‖ ^ 2) ≤ 1 := by
    let p (ζ : ℂ) : EuclideanSpace ℂ (Fin 2) := (ρ : ℂ) • dBalancedDilate ![2, 5] ζ (g₁ ())
    let p₀ (ζ : ℂ) : EuclideanSpace ℂ (Fin 2) := ζ ^ 2 • ((ρ : ℂ) • e₀)
    have hp_mem {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : p ζ ∈ K₁ := by
      have hconv := hK₁_conv h0_K₁ (mem_supportDomain_dBalancedDilate_of_norm_lt_one (α₀ := 13 / 10)
        (by norm_num) d₁_ge_one g₁ (mem_ball_zero_iff.mp hζ) ())
        (by linarith [hρ.1, hρ.2] : (0 : ℝ) ≤ 1 - ρ) hρ.1.le (by ring)
      rwa [smul_zero, zero_add] at hconv
    have hp₀_eq (ζ : ℂ) : p₀ ζ = (1 / 2 : ℝ) • p ζ + (1 / 2 : ℝ) • p (-ζ) := by
      ext i; fin_cases i <;> simp [p₀, p, e₀, dBalancedDilate_apply, g₁] <;> ring
    have hp₀_mem {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : p₀ ζ ∈ K₁ :=
      hp₀_eq ζ ▸ hK₁_conv (hp_mem hζ) (hp_mem (by simpa [mem_ball_zero_iff, norm_neg] using hζ))
        (by norm_num) (by norm_num) (by norm_num)
    have hp_eq (ζ : ℂ) : p ζ = p₀ ζ + ζ ^ 5 • ((ρ : ℂ) • e₁) := by
      ext i; fin_cases i <;> simp [p, p₀, e₀, e₁, dBalancedDilate_apply, g₁] <;> ring
    have hp_sub (ζ : ℂ) : p ζ - p₀ ζ = ζ ^ 5 • ((ρ : ℂ) • e₁) :=
      sub_eq_iff_eq_add'.mpr (hp_eq ζ)
    have hp_diff : Differentiable ℂ p :=
      (differentiable_dBalancedDilate_scalar ![2, 5] (g₁ ())).const_smul (ρ : ℂ)
    have hp₀_diff : Differentiable ℂ p₀ := (differentiable_id.pow 2).smul_const ((ρ : ℂ) • e₀)
    have hp0 : p 0 = 0 := by simp [p, dBalancedDilate_zero_scalar d₁_ge_one]
    let φ (ζ : ℂ) := f (p ζ); let φ₀ (ζ : ℂ) := f (p₀ ζ)
    have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := fun ζ hζ ↦
      ((hf.1.differentiableAt (hK₁_open.mem_nhds (hp_mem hζ))).comp ζ
        hp_diff.differentiableAt).differentiableWithinAt
    have hφ₀_diff : DifferentiableOn ℂ φ₀ (ball 0 1) := fun ζ hζ ↦
      ((hf.1.differentiableAt (hK₁_open.mem_nhds (hp₀_mem hζ))).comp ζ
        hp₀_diff.differentiableAt).differentiableWithinAt
    let v₀ : EuclideanSpace ℂ (Fin 2) := (ρ : ℂ) • fderiv ℂ f 0 e₀
    let v₁ : EuclideanSpace ℂ (Fin 2) := (ρ : ℂ) • fderiv ℂ f 0 e₁
    have hmaps_p : MapsTo p (ball (0 : ℂ) (1 / 2)) (ball 0 (13 / 10)) := fun ζ hζ ↦ by
      have hζn : ‖ζ‖ < 1 / 2 := mem_ball_zero_iff.mp hζ
      have hζ2 : ‖ζ‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg ζ]
      have hζ5 : ‖ζ‖ ^ 5 ≤ 1 / 32 :=
        (pow_le_pow_left₀ (norm_nonneg _) hζn.le 5).trans_eq (by norm_num)
      rw [mem_ball_zero_iff, hp_eq]
      have hn0 : ‖p₀ ζ‖ ≤ ρ * (1 / 4) := by
        rw [show ‖p₀ ζ‖ = ‖ζ‖ ^ 2 * ρ by
          simp [p₀, e₀, norm_smul, Real.norm_of_nonneg hρ.1.le]]
        nlinarith [hζ2, hρ.1.le]
      have hn1 : ‖ζ ^ 5 • ((ρ : ℂ) • e₁)‖ ≤ ρ * (1 / 32) := by
        rw [show ‖ζ ^ 5 • ((ρ : ℂ) • e₁)‖ = ‖ζ‖ ^ 5 * ρ by
          simp [e₁, norm_smul, Real.norm_of_nonneg hρ.1.le]]
        nlinarith [hζ5, hρ.1.le]
      exact (norm_add_le _ _).trans_lt (by linarith [hρ.2])
    have hp_sum : p = (fun t : ℂ ↦ t ^ 2 • ((ρ : ℂ) • e₀)) +
        (fun t : ℂ ↦ t ^ 5 • ((ρ : ℂ) • e₁)) := funext hp_eq
    have hp_deriv : deriv p =
        fun ζ : ℂ ↦ (2 * ζ) • ((ρ : ℂ) • e₀) + (5 * ζ ^ 4) • ((ρ : ℂ) • e₁) :=
      funext fun ζ ↦ by
        rw [hp_sum]
        simpa [smul_smul, Nat.cast_smul_eq_nsmul] using
          (((hasDerivAt_pow 2 ζ).smul_const ((ρ : ℂ) • e₀)).add
            ((hasDerivAt_pow 5 ζ).smul_const ((ρ : ℂ) • e₁))).deriv
    have hp_d2 : iteratedDeriv 2 p 0 = (2 : ℂ) • ((ρ : ℂ) • e₀) := by
      rw [iteratedDeriv_succ', hp_deriv, iteratedDeriv_one,
        show (fun ζ : ℂ ↦ (2 * ζ) • ((ρ : ℂ) • e₀) + (5 * ζ ^ 4) • ((ρ : ℂ) • e₁)) =
          (fun ζ ↦ (2 * ζ) • ((ρ : ℂ) • e₀)) + (fun ζ ↦ (5 * ζ ^ 4) • ((ρ : ℂ) • e₁)) from rfl]
      simpa using ((((hasDerivAt_id (0 : ℂ)).const_mul 2).smul_const ((ρ : ℂ) • e₀)).add
        (((hasDerivAt_pow 4 (0 : ℂ)).const_mul 5).smul_const ((ρ : ℂ) • e₁))).deriv
    have hφ_2 : iteratedDeriv 2 φ 0 = (2 : ℂ) • v₀ := by
      have h2 := iteratedDeriv_two_comp_zero (by norm_num : (0 : ℝ) < 13 / 10) hf_ball
        (by norm_num : (0 : ℝ) < 1 / 2) hp_diff.differentiableOn hp0 hmaps_p
      simpa [φ, hp_deriv, hp_d2, v₀, map_smul] using h2
    obtain ⟨C, hC⟩ := f_add_sub_fderiv_O_pow (a := p₀) (b := fun ζ ↦ p ζ - p₀ ζ)
      (by norm_num : (0 : ℝ) < 13 / 10) hf_ball hp₀_diff.continuous.continuousAt (by simp [p₀])
      (hp_diff.sub hp₀_diff).continuous.continuousAt (by simp [hp0, p₀])
      (pa := 2) (pb := 5) (m := 6) (Ca := ρ) (Cb := ρ) hρ.1.le hρ.1.le (by decide) (by decide)
      (Eventually.of_forall fun ζ ↦ by
        simp [p₀, e₀, norm_smul, Real.norm_of_nonneg hρ.1.le, mul_comm])
      (Eventually.of_forall fun ζ ↦ by
        rw [hp_sub]; simp [e₁, norm_smul, Real.norm_of_nonneg hρ.1.le, mul_comm])
    have hest1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖φ ζ - φ₀ ζ - ζ ^ 5 • v₁‖ ≤ C * ‖ζ‖ ^ 6 := by
      filter_upwards [hC] with ζ hCζ
      have hrew : f (p₀ ζ + (p ζ - p₀ ζ)) - f (p₀ ζ) - fderiv ℂ f 0 (p ζ - p₀ ζ) =
          φ ζ - φ₀ ζ - ζ ^ 5 • v₁ := by
        dsimp [φ, φ₀, v₁]; rw [add_sub_cancel, hp_sub ζ, map_smul, map_smul, Complex.coe_smul]
      exact hrew ▸ hCζ
    have hbes := parseval_two_five_of_approx hφ_diff hφ₀_diff (fun _ hζ ↦ hf.2.1 (hp_mem hζ)) hφ_2
      (iteratedDeriv_odd_of_even_ball zero_lt_one (fun ζ _ ↦ by simp [φ₀, p₀]) (by decide : Odd 5))
      hest1
    simpa [v₀, v₁, norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le, mul_pow, ← mul_add]
      using hbes
  let ρseq : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hsum_le1 : ‖fderiv ℂ f 0 e₀‖ ^ 2 + ‖fderiv ℂ f 0 e₁‖ ^ 2 ≤ 1 := by
    have hlim : Tendsto ρseq atTop (𝓝 1) := by
      simpa [ρseq] using tendsto_const_nhds.sub (((tendsto_one_div_add_atTop_nhds_zero_nat
        (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by simp; ring)
    refine le_of_tendsto (by simpa using (hlim.pow 2).mul_const _) (Eventually.of_forall fun m ↦ ?_)
    have hdiv_le : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact hparse (ρseq m) ⟨by dsimp [ρseq]; linarith,
      by dsimp [ρseq]; linarith [show 0 < 1 / ((m : ℝ) + 2) by positivity]⟩
  have hsq : 2 * (r / (13 / 10)) ^ 2 ≤ 1 := by
    have h0 := hlower 0; have h1 := hlower 1
    have hpos : 0 < r / (13 / 10) := div_pos hr_pos (by norm_num)
    nlinarith [sq_nonneg (‖fderiv ℂ f 0 e₀‖ - r / (13 / 10)),
      sq_nonneg (‖fderiv ℂ f 0 e₁‖ - r / (13 / 10))]
  have hle_div : r / (13 / 10) ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)),
      ← Real.sqrt_sq (mul_nonneg (div_nonneg hr_pos.le (by norm_num)) (Real.sqrt_nonneg 2)),
      mul_pow, Real.sq_sqrt (by norm_num)]
    exact (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
  have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 13 / 10)).mp hle_div
  linarith [show (1 / Real.sqrt 2) * (13 / 10 : ℝ) = (13 / 10) / Real.sqrt 2 by ring]

private lemma squeezingFunction_Ω₁₀₀_le :
    squeezingFunction Ω₁₀₀ 0 ≤ (13 / 10) / Real.sqrt 2 := by
  refine le_trans ?_ squeezingFunction_K₁_le
  rw [squeezingFunction_def]; refine Real.sSup_le ?_ (squeezingFunction_nonneg K₁ 0)
  rintro r ⟨hr_pos, f, hf, hf0, hsub⟩
  let g : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := fun z ↦ f ((100 : ℂ) • z)
  have hmaps : MapsTo ((100 : ℂ) • ·) K₁ Ω₁₀₀ := fun z hz ↦ ⟨z, hz, rfl⟩
  have hg_mem : g ∈ univalentHolomorphicMaps K₁ (ball 0 1) := by
    refine ⟨hf.1.comp (differentiable_id.const_smul (100 : ℂ)).differentiableOn hmaps,
      hf.2.1.comp hmaps, fun x hx y hy hxy ↦ ?_⟩
    simpa [inv_smul_smul₀ (by norm_num : (100 : ℂ) ≠ 0)] using
      congrArg (((100 : ℂ)⁻¹) • ·) (hf.2.2 (hmaps hx) (hmaps hy) hxy)
  exact squeezingFunction_ge_of_subset_image hr_pos hg_mem (by simp [g, hf0]) fun _ hw ↦ by
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hsub hw; exact ⟨z, hz, rfl⟩

end WitnessTwoK1

section Refutations

private lemma K₀_ratio_gt :
    (976 / 1000 : ℝ) < (200 / 201) * (innerBoundaryDist K₀ / halfDiam K₀) := by
  obtain ⟨-, -, -, -, -, hα, hR_pos, hR_le⟩ := K₀_props
  have h1 : (200 * (217 / 100 : ℝ)) / (201 * Real.sqrt (39 / 8)) ≤
      (200 / 201) * (innerBoundaryDist K₀ / halfDiam K₀) := by
    rw [show (200 / 201 : ℝ) * (innerBoundaryDist K₀ / halfDiam K₀) =
      (200 * innerBoundaryDist K₀) / (201 * halfDiam K₀) by ring]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have hlt : (976 / 1000 : ℝ) < (200 * (217 / 100)) / (201 * Real.sqrt (39 / 8)) := by
    rw [lt_div_iff₀ (by positivity),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 976 / 1000 * (201 * Real.sqrt (39 / 8))),
      mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 200 * (217 / 100))]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Refutation of the universal $\alpha / (R + 1)$ lower bound on $S_D(a)$ in terms of
$S_{d,D}^\Omega(a)^L$ without $\Omega \subseteq \mathbb{B}^n(0, R + 1)$. -/
theorem erratum_prop_sq_dbal_one_false :
    ¬ (∀ (n : ℕ) [NeZero n], 2 ≤ n →
        ∀ (d : Fin n → ℕ), (∀ i, 1 ≤ d i) →
        ∀ (D Ω : Set (EuclideanSpace ℂ (Fin n))),
          IsOpen D → D.Nonempty → IsPreconnected D → Bornology.IsBounded D →
          IsOpen Ω → Ω.Nonempty → IsPreconnected Ω → Bornology.IsBounded Ω →
          IsDBalanced d Ω → Convex ℝ Ω →
          ∀ a ∈ D,
            (innerBoundaryDist Ω / (halfDiam Ω + 1)) *
                (dBalancedSqueezingFunction d Ω D a) ^ (Finset.univ.sup d) ≤
              squeezingFunction D a) := by
  intro H
  obtain ⟨hopen, hne, hconv, hbdd, hbal, h130, hhd⟩ := Ω₁₀₀_props
  have h0 : (0 : EuclideanSpace ℂ (Fin 2)) ∈ Ω₁₀₀ :=
    ⟨0, zero_mem_supportDomain (α₀ := 13 / 10) (by norm_num) ![2, 5] g₁, by simp⟩
  have hne_univ : Ω₁₀₀ ≠ univ := fun h ↦ by
    have hf := frontier_nonempty_of_isOpen_isBounded (h ▸ isOpen_univ) hbdd (h ▸ mem_univ 0)
    simp [h] at hf
  have hS_db : dBalancedSqueezingFunction ![2, 5] Ω₁₀₀ Ω₁₀₀ 0 = 1 :=
    le_antisymm (dBalancedSqueezingFunction_le_one d₁_ge_one hopen hne hbal hne_univ _ 0)
      (dBalancedSqueezingFunction_ge_of_subset_image d₁_ge_one hopen hne hbal hne_univ zero_lt_one
        (id_mem_univalentHolomorphicMaps Ω₁₀₀) rfl
        (by rw [dMinkowskiSublevel_one_eq d₁_ge_one hopen hne hbal, image_id]))
  have hineq := H 2 le_rfl ![2, 5] d₁_ge_one Ω₁₀₀ Ω₁₀₀ hopen hne hconv.isPreconnected hbdd
    hopen hne hconv.isPreconnected hbdd hbal hconv 0 h0
  rw [hS_db, one_pow, mul_one] at hineq
  have hsqrt2_gt : 1414 / 1000 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 1733 / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hR_pos : 0 < halfDiam Ω₁₀₀ + 1 := by
    rw [halfDiam_def]; linarith [Metric.diam_nonneg (s := Ω₁₀₀)]
  have hbound : 130 / (80 * Real.sqrt 3 + 1) ≤ innerBoundaryDist Ω₁₀₀ / (halfDiam Ω₁₀₀ + 1) :=
    (div_le_div_iff₀ (by positivity) hR_pos).mpr (by nlinarith)
  have h1 : (13 / 10 : ℝ) / Real.sqrt 2 < (13 / 10) / (1414 / 1000) := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
  have h2 : (130 : ℝ) / (80 * (1733 / 1000) + 1) < 130 / (80 * Real.sqrt 3 + 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h3 : (13 / 10 : ℝ) / (1414 / 1000) < 130 / (80 * (1733 / 1000) + 1) := by norm_num
  linarith [squeezingFunction_Ω₁₀₀_le]

/-- Refutation of the universal $\alpha / R$ lower bound on $S_{d,D}^\Omega(a)$ in terms of
$S_D(a)$ without $\Omega \subseteq \mathbb{B}^n(0, R)$. -/
theorem erratum_prop_sq_dbal_two_false :
    ¬ (∀ (n : ℕ) [NeZero n], 2 ≤ n →
        ∀ (d : Fin n → ℕ), (∀ i, 1 ≤ d i) →
        ∀ (D Ω : Set (EuclideanSpace ℂ (Fin n))),
          IsOpen D → D.Nonempty → IsPreconnected D → Bornology.IsBounded D →
          IsOpen Ω → Ω.Nonempty → IsPreconnected Ω → Bornology.IsBounded Ω →
          IsDBalanced d Ω → Convex ℝ Ω →
          ∀ a ∈ D,
            (innerBoundaryDist Ω / halfDiam Ω) * squeezingFunction D a ≤
              dBalancedSqueezingFunction d Ω D a) := by
  intro H
  obtain ⟨hK₀_open, hK₀_ne, hK₀_conv, hK₀_bdd, hK₀_bal, hα, hR_pos, _⟩ := K₀_props
  have hineq := H 2 le_rfl ![1, 2] d₀_ge_one (ball 0 1) K₀ isOpen_ball
    ⟨0, mem_ball_self zero_lt_one⟩ (convex_ball _ _).isPreconnected isBounded_ball hK₀_open
    hK₀_ne hK₀_conv.isPreconnected hK₀_bdd hK₀_bal hK₀_conv 0 (mem_ball_self zero_lt_one)
  rw [squeezingFunction_ball_eq_one (mem_ball_self zero_lt_one), mul_one] at hineq
  have hnn : 0 ≤ innerBoundaryDist K₀ / halfDiam K₀ := div_nonneg (by linarith) hR_pos.le
  linarith [K₀_ratio_gt, dBalancedSqueezingFunction_K₀_le]

/-- Refutation of the universal $\frac{\alpha_1 \alpha_2}{(R_1 + 1) R_2}$ comparison bound
on $S_{d',D}^{\Omega_2}(a)$ without $\Omega_2 \subseteq \mathbb{B}^n(0, R_2)$. -/
theorem erratum_cor_dbal_one_false :
    ¬ (∀ (n : ℕ) [NeZero n], 2 ≤ n →
        ∀ (d d' : Fin n → ℕ), (∀ i, 1 ≤ d i) → (∀ i, 1 ≤ d' i) →
        ∀ (D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))),
          IsOpen D → D.Nonempty → IsPreconnected D → Bornology.IsBounded D →
          IsOpen Ω₁ → Ω₁.Nonempty → IsPreconnected Ω₁ → Bornology.IsBounded Ω₁ →
          IsDBalanced d Ω₁ → Convex ℝ Ω₁ →
          IsOpen Ω₂ → Ω₂.Nonempty → IsPreconnected Ω₂ → Bornology.IsBounded Ω₂ →
          IsDBalanced d' Ω₂ → Convex ℝ Ω₂ →
          ∀ a ∈ D,
            ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) /
                ((halfDiam Ω₁ + 1) * halfDiam Ω₂)) *
                (dBalancedSqueezingFunction d Ω₁ D a) ^ (Finset.univ.sup d) ≤
              dBalancedSqueezingFunction d' Ω₂ D a) := by
  intro H
  obtain ⟨hK₀_open, hK₀_ne, hK₀_conv, hK₀_bdd, hK₀_bal, hα, hR_pos, _⟩ := K₀_props
  obtain ⟨h200_bal, h200a, h200r, h200_pos, hS_pow⟩ := ball200_props
  have hineq := H 2 le_rfl (fun _ ↦ 1) ![1, 2] (fun _ ↦ le_rfl) d₀_ge_one (ball 0 1) (ball 0 200)
    K₀ isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩ (convex_ball _ _).isPreconnected isBounded_ball
    isOpen_ball ⟨0, mem_ball_self (by norm_num)⟩ (convex_ball _ _).isPreconnected isBounded_ball
    h200_bal (convex_ball _ _) hK₀_open hK₀_ne hK₀_conv.isPreconnected hK₀_bdd
    hK₀_bal hK₀_conv 0 (mem_ball_self zero_lt_one)
  have hratio : (200 / 201 : ℝ) * (innerBoundaryDist K₀ / halfDiam K₀) ≤
      (innerBoundaryDist (ball (0 : EuclideanSpace ℂ (Fin 2)) 200) * innerBoundaryDist K₀) /
        ((halfDiam (ball (0 : EuclideanSpace ℂ (Fin 2)) 200) + 1) * halfDiam K₀) := by
    rw [show (200 / 201 : ℝ) * (innerBoundaryDist K₀ / halfDiam K₀) =
      (200 * innerBoundaryDist K₀) / ((200 + 1) * halfDiam K₀) by ring]
    exact div_le_div₀ (mul_nonneg (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_right h200a (by linarith)) (mul_pos h200_pos hR_pos)
      (mul_le_mul_of_nonneg_right (by linarith) hR_pos.le)
  have hmul := mul_le_mul hratio hS_pow zero_le_one (div_nonneg (mul_nonneg (by linarith)
    (by linarith)) (mul_pos h200_pos hR_pos).le)
  linarith [K₀_ratio_gt, dBalancedSqueezingFunction_K₀_le]

/-- Refutation of the universal $\frac{\alpha_1 \alpha_2}{R_1 (R_2 + 1)}$ comparison bound
on $S_{d,D}^{\Omega_1}(a)$ without $\Omega_1 \subseteq \mathbb{B}^n(0, R_1)$. -/
theorem erratum_cor_dbal_two_false :
    ¬ (∀ (n : ℕ) [NeZero n], 2 ≤ n →
        ∀ (d d' : Fin n → ℕ), (∀ i, 1 ≤ d i) → (∀ i, 1 ≤ d' i) →
        ∀ (D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))),
          IsOpen D → D.Nonempty → IsPreconnected D → Bornology.IsBounded D →
          IsOpen Ω₁ → Ω₁.Nonempty → IsPreconnected Ω₁ → Bornology.IsBounded Ω₁ →
          IsDBalanced d Ω₁ → Convex ℝ Ω₁ →
          IsOpen Ω₂ → Ω₂.Nonempty → IsPreconnected Ω₂ → Bornology.IsBounded Ω₂ →
          IsDBalanced d' Ω₂ → Convex ℝ Ω₂ →
          ∀ a ∈ D,
            ((innerBoundaryDist Ω₁ * innerBoundaryDist Ω₂) /
                (halfDiam Ω₁ * (halfDiam Ω₂ + 1))) *
                (dBalancedSqueezingFunction d' Ω₂ D a) ^ (Finset.univ.sup d') ≤
              dBalancedSqueezingFunction d Ω₁ D a) := by
  intro H
  obtain ⟨hK₀_open, hK₀_ne, hK₀_conv, hK₀_bdd, hK₀_bal, hα, hR_pos, _⟩ := K₀_props
  obtain ⟨h200_bal, h200a, h200r, h200_pos, hS_pow⟩ := ball200_props
  have hineq := H 2 le_rfl ![1, 2] (fun _ ↦ 1) d₀_ge_one (fun _ ↦ le_rfl) (ball 0 1) K₀ (ball 0 200)
    isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩ (convex_ball _ _).isPreconnected isBounded_ball
    hK₀_open hK₀_ne hK₀_conv.isPreconnected hK₀_bdd hK₀_bal hK₀_conv
    isOpen_ball ⟨0, mem_ball_self (by norm_num)⟩ (convex_ball _ _).isPreconnected isBounded_ball
    h200_bal (convex_ball _ _) 0 (mem_ball_self zero_lt_one)
  have hratio : (200 / 201 : ℝ) * (innerBoundaryDist K₀ / halfDiam K₀) ≤
      (innerBoundaryDist K₀ * innerBoundaryDist (ball (0 : EuclideanSpace ℂ (Fin 2)) 200)) /
        (halfDiam K₀ * (halfDiam (ball (0 : EuclideanSpace ℂ (Fin 2)) 200) + 1)) := by
    rw [show (200 / 201 : ℝ) * (innerBoundaryDist K₀ / halfDiam K₀) =
      (innerBoundaryDist K₀ * 200) / (halfDiam K₀ * (200 + 1)) by ring]
    exact div_le_div₀ (mul_nonneg (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_left h200a (by linarith)) (mul_pos hR_pos h200_pos)
      (mul_le_mul_of_nonneg_left (by linarith) hR_pos.le)
  have hmul := mul_le_mul hratio hS_pow zero_le_one (div_nonneg (mul_nonneg (by linarith)
    (by linarith)) (mul_pos hR_pos h200_pos).le)
  linarith [K₀_ratio_gt, dBalancedSqueezingFunction_K₀_le]

/-- **Non-vacuity witness for Section 3 standing hypotheses**. -/
theorem erratum_sec3_hypotheses_nonempty :
    ∃ (n : ℕ) (_ : NeZero n) (_ : 2 ≤ n) (d d' : Fin n → ℕ),
      (∀ i, 1 ≤ d i) ∧ (∀ i, 1 ≤ d' i) ∧
      ∃ (D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))),
        IsOpen D ∧ D.Nonempty ∧ IsPreconnected D ∧ Bornology.IsBounded D ∧
        IsOpen Ω₁ ∧ Ω₁.Nonempty ∧ IsPreconnected Ω₁ ∧ Bornology.IsBounded Ω₁ ∧
        IsDBalanced d Ω₁ ∧ Convex ℝ Ω₁ ∧
        IsOpen Ω₂ ∧ Ω₂.Nonempty ∧ IsPreconnected Ω₂ ∧ Bornology.IsBounded Ω₂ ∧
        IsDBalanced d' Ω₂ ∧ Convex ℝ Ω₂ ∧
        ∃ a : EuclideanSpace ℂ (Fin n), a ∈ D := by
  obtain ⟨h1_open, h1_ne, h1_conv, h1_bdd, h1_bal, -, -, -⟩ := K₀_props
  obtain ⟨h2_open, h2_ne, h2_conv, h2_bdd, h2_bal, -, -⟩ := Ω₁₀₀_props
  exact ⟨2, inferInstance, le_rfl, ![1, 2], ![2, 5], d₀_ge_one, d₁_ge_one,
    ball 0 1, K₀, Ω₁₀₀,
    isOpen_ball, ⟨0, mem_ball_self zero_lt_one⟩, (convex_ball _ _).isPreconnected, isBounded_ball,
    h1_open, h1_ne, h1_conv.isPreconnected, h1_bdd, h1_bal, h1_conv,
    h2_open, h2_ne, h2_conv.isPreconnected, h2_bdd, h2_bal, h2_conv,
    0, mem_ball_self zero_lt_one⟩

end Refutations

end Papers.arxiv_2211_14971
