module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.PseudoChaotic

import all Papers.arxiv_2209_01972.FactorialIntegrals
import all Papers.arxiv_2209_01972.MalliavinDerivatives
import all Papers.arxiv_2209_01972.VanishingPoisson
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tuple-Append Integration and Finite-Chaos Reduction for Lemma 3.12

Provides the product-measure invariance, $L^2$-norm bounds, and finite-chaos series reduction
used to prove Lemma 3.12 (`\label{lemma:technicalsumderivatives}`) in Section 3 of Hillairet and
Réveillac, *On the chaotic expansion for counting processes* (`arXiv:2209.01972`) under standard
Lean axioms:

- Measure-preserving tuple concatenation `Fin.append` on `rectMeasureTM`
  (`measurePreserving_append_rectMeasureTM`), section integrability
  (`integrable_chaosKernel_append`), and $L^2(([0, T] \times [0, M])^k)$ bounds
  (`memLp_integral_chaosKernel_append`, `summable_norm_pseudoChaosCoeffTM_terms`).
- Finite-chaos orthogonality and reduction (`finiteChaos_sum_chaosKernel_append`,
  `chaosKernel_sub_append_eq`, `ae_poissonP_disjoint_tuple`).

## Main declarations

- `Papers.«arxiv-2209.01972».measurePreserving_append_rectMeasureTM`,
  `Papers.«arxiv-2209.01972».integrable_chaosKernel_append`,
  `Papers.«arxiv-2209.01972».memLp_integral_chaosKernel_append`,
  `Papers.«arxiv-2209.01972».summable_norm_pseudoChaosCoeffTM_terms`,
  `Papers.«arxiv-2209.01972».ae_poissonP_disjoint_tuple`,
  `Papers.«arxiv-2209.01972».integral_mul_iterDiff_eq_pseudoChaosCoeffTM`,
  `Papers.«arxiv-2209.01972».finiteChaos_sum_chaosKernel_append`,
  `Papers.«arxiv-2209.01972».chaosKernel_sub_append_eq`.

## Source correspondence

- `main.tex` (`\label{lemma:technicalsumderivatives}`,
  `main.tex:583-615`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

lemma norm_sq_toLp_pc {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp [hx, sq])

lemma summable_of_comp_div_two_pc {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf : Summable f) :
    Summable (fun n : ℕ ↦ f (n / 2)) := by
  refine summable_of_sum_le (fun n ↦ hf_nn (n / 2)) (c := 2 * ∑' k, f k) fun s ↦ ?_
  let M : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range (2 * M) := fun m hm ↦ by
    rw [Finset.mem_range]; have hle : m ≤ s.sup id := Finset.le_sup (f := id) hm; omega
  have hrange : ∀ K : ℕ, (∑ m ∈ Finset.range (2 * K), f (m / 2)) =
      2 * ∑ k ∈ Finset.range K, f k := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ,
        show (2 * K + 1) / 2 = K by omega, show (2 * K) / 2 = K by omega]; ring
  calc ∑ m ∈ s, f (m / 2)
      ≤ ∑ m ∈ Finset.range (2 * M), f (m / 2) := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun m _ _ ↦ hf_nn (m / 2)
    _ = 2 * ∑ k ∈ Finset.range M, f k := hrange M
    _ ≤ 2 * ∑' k, f k := mul_le_mul_of_nonneg_left
        (hf.sum_le_tsum (Finset.range M) fun k _ ↦ hf_nn k) (by norm_num)

lemma choose_add_factorial_le (k m : ℕ) :
    (k + m).factorial ≤ 2 ^ (k + m) * k.factorial * m.factorial := by
  have hbin : (k + m).choose k ≤ 2 ^ (k + m) :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right k m)))).trans
        (by rw [Nat.sum_range_choose])
  have hid := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + m)
  rw [Nat.add_sub_cancel_left] at hid
  rw [← hid]
  calc (k + m).choose k * k.factorial * m.factorial
      ≤ 2 ^ (k + m) * k.factorial * m.factorial :=
        Nat.mul_le_mul_right m.factorial (Nat.mul_le_mul_right k.factorial hbin)

lemma factorial_half_sq_le (m : ℕ) : (m / 2).factorial ^ 2 ≤ m.factorial := by
  have hid := Nat.choose_mul_factorial_mul_factorial (by omega : m / 2 ≤ 2 * (m / 2))
  rw [Nat.two_mul, Nat.add_sub_cancel, ← Nat.two_mul] at hid
  have h1 : (m / 2).factorial ^ 2 ≤ (2 * (m / 2)).factorial := by
    rw [sq, ← hid, mul_comm ((2 * (m / 2)).choose (m / 2)), mul_assoc]
    exact Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega : m / 2 ≤ 2 * (m / 2))))
  exact h1.trans (Nat.factorial_le (by omega : 2 * (m / 2) ≤ m))

lemma rectMeasureTM_univ_toReal (T M : ℝ≥0) (m : ℕ) :
    (rectMeasureTM T M m Set.univ).toReal = ((T : ℝ) * (M : ℝ)) ^ m := by
  have h1 : (∫ y : Fin m → SpaceX, (1 : ℝ) ∂rectMeasureTM T M m) = ((T : ℝ) * (M : ℝ)) ^ m := by
    rw [show (∫ y : Fin m → SpaceX, (1 : ℝ) ∂rectMeasureTM T M m) =
        ∫ y, ∏ _ : Fin m, (1 : ℝ) ∂rectMeasureTM T M m by simp,
      integral_rectMeasureTM_prod T M m (fun _ ↦ (1 : ℝ)), setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, lebesgueX_rectTM T M, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.coe_toReal]
  simpa [measureReal_def] using h1

private def finCastEquiv_pc {m n : ℕ} (h : m = n) : Fin m ≃ Fin n :=
  (Fin.castOrderIso h).toEquiv

private lemma wienerItoIntTM_finCongr_pc {T M : ℝ≥0} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (f : (Fin m₁ → SpaceX) → ℝ) (ω : ConfigX) :
    wienerItoIntTM T M m₁ f ω = wienerItoIntTM T M m₂ (fun y ↦ f (y ∘ Fin.cast h)) ω := by
  subst h; rfl

/-- Concatenation `Fin.append` preserves `(rectMeasureTM T M k).prod (rectMeasureTM T M m)` into
`rectMeasureTM T M (k + m)`. -/
theorem measurePreserving_append_rectMeasureTM (T M : ℝ≥0) (k m : ℕ) :
    MeasurePreserving (fun p : (Fin k → SpaceX) × (Fin m → SpaceX) ↦ Fin.append p.1 p.2)
      ((rectMeasureTM T M k).prod (rectMeasureTM T M m)) (rectMeasureTM T M (k + m)) := by
  let μ : Measure SpaceX := lebesgueX.restrict (rectTM T M)
  let e1 := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m ↦ SpaceX)).symm
  let e2 := MeasurableEquiv.piCongrLeft (fun _ : Fin (k + m) ↦ SpaceX) finSumFinEquiv
  have h1 : MeasurePreserving e1 ((rectMeasureTM T M k).prod (rectMeasureTM T M m))
      (Measure.pi fun _ : Fin k ⊕ Fin m ↦ μ) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin m ↦ μ)
  have h2 : MeasurePreserving e2 (Measure.pi fun _ : Fin k ⊕ Fin m ↦ μ)
      (rectMeasureTM T M (k + m)) :=
    measurePreserving_piCongrLeft (fun _ : Fin (k + m) ↦ μ) finSumFinEquiv
  have heq : (e2 ∘ e1) = fun p : (Fin k → SpaceX) × (Fin m → SpaceX) ↦ Fin.append p.1 p.2 := by
    funext ⟨a, b⟩ i
    change Equiv.piCongrLeft (fun _ ↦ SpaceX) finSumFinEquiv
      ((Equiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin m ↦ SpaceX).symm (a, b)) i =
      Fin.append a b i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · rw [← finSumFinEquiv_apply_left i₁, Equiv.piCongrLeft_apply, eq_rec_constant,
        Equiv.sumPiEquivProdPi_symm_apply, Equiv.symm_apply_apply,
        finSumFinEquiv_apply_left, Fin.append_left]
    · rw [← finSumFinEquiv_apply_right i₂, Equiv.piCongrLeft_apply, eq_rec_constant,
        Equiv.sumPiEquivProdPi_symm_apply, Equiv.symm_apply_apply,
        finSumFinEquiv_apply_right, Fin.append_right]
  exact heq ▸ (h2.comp h1)

/-- Section integrability of `y ↦ chaosKernel (k + m) F (Fin.append x y)` for a.e. `x`. -/
theorem integrable_chaosKernel_append (T M : ℝ≥0) (k m : ℕ) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    ∀ᵐ x ∂rectMeasureTM T M k,
      Integrable (fun y : Fin m → SpaceX ↦ chaosKernel (k + m) F (Fin.append x y))
        (rectMeasureTM T M m) :=
  ((measurePreserving_append_rectMeasureTM T M k m).integrable_comp_of_integrable
    (integrable_chaosKernel_rectMeasureTM T M (k + m) hF hF2)).prod_right_ae

/-- $L^2(([0, T] \times [0, M])^k)$-integrability and norm bound for
`x ↦ ∫ y, chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m`. -/
theorem memLp_integral_chaosKernel_append (T M : ℝ≥0) (k m : ℕ) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    MemLp (fun x : Fin k → SpaceX ↦
        ∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m)
      2 (rectMeasureTM T M k) ∧
      (∫ x : Fin k → SpaceX, (∫ y : Fin m → SpaceX,
          chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m) ^ 2
          ∂rectMeasureTM T M k) ≤
        ((T : ℝ) * (M : ℝ)) ^ m * (((k + m).factorial : ℝ) * ∫ ω, (F ω) ^ 2 ∂poissonP) := by
  have hmp := measurePreserving_append_rectMeasureTM T M k m
  have hmeas_app : Measurable fun p : (Fin k → SpaceX) × (Fin m → SpaceX) ↦
      chaosKernel (k + m) F (Fin.append p.1 p.2) :=
    (measurable_chaosKernel (k + m) hF).comp hmp.measurable
  have hmeas_int : Measurable fun x : Fin k → SpaceX ↦
      ∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m :=
    hmeas_app.stronglyMeasurable.integral_prod_right'.measurable
  have hm_rect := rectMeasureTM_univ_toReal T M m
  have h_app_lp : MemLp (fun p : (Fin k → SpaceX) × (Fin m → SpaceX) ↦
      chaosKernel (k + m) F (Fin.append p.1 p.2)) 2
      ((rectMeasureTM T M k).prod (rectMeasureTM T M m)) :=
    (memLp_rectMeasureTM_of_spaceMeasure T M (k + m)
      (memLp_chaosKernel_two (k + m) hF hF2)).comp_measurePreserving hmp
  have hsq_pw : ∀ᵐ x ∂rectMeasureTM T M k,
      (∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m) ^ 2 ≤
        ((T : ℝ) * (M : ℝ)) ^ m *
          ∫ y : Fin m → SpaceX, (chaosKernel (k + m) F (Fin.append x y)) ^ 2
            ∂rectMeasureTM T M m := by
    filter_upwards [integrable_chaosKernel_append T M k m hF hF2,
      h_app_lp.integrable_sq.prod_right_ae] with x _ hx2
    have h1_lp : MemLp (fun _ : Fin m → SpaceX ↦ (1 : ℝ)) 2 (rectMeasureTM T M m) := memLp_const 1
    have hx_lp : MemLp (fun y : Fin m → SpaceX ↦ chaosKernel (k + m) F (Fin.append x y))
        2 (rectMeasureTM T M m) :=
      (memLp_two_iff_integrable_sq
        (hmeas_app.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx2
    have h_inner : (∫ y, chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m) =
        ⟪h1_lp.toLp _, hx_lp.toLp _⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [h1_lp.coeFn_toLp, hx_lp.coeFn_toLp] with y h1 h2
      simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2, mul_one]
    have h1_sq : ‖h1_lp.toLp _‖ ^ 2 = ((T : ℝ) * (M : ℝ)) ^ m := by
      rw [norm_sq_toLp_pc h1_lp]
      simpa only [one_pow, integral_const, smul_eq_mul, mul_one, measureReal_def] using hm_rect
    have hx_sq : ‖hx_lp.toLp _‖ ^ 2 =
        ∫ y, (chaosKernel (k + m) F (Fin.append x y)) ^ 2 ∂rectMeasureTM T M m :=
      norm_sq_toLp_pc hx_lp
    calc (∫ y, chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m) ^ 2
        = |⟪h1_lp.toLp _, hx_lp.toLp _⟫_ℝ| ^ 2 := by rw [h_inner, sq_abs]
      _ ≤ (‖h1_lp.toLp _‖ * ‖hx_lp.toLp _‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖h1_lp.toLp _‖ ^ 2 * ‖hx_lp.toLp _‖ ^ 2 := mul_pow _ _ 2
      _ = ((T : ℝ) * (M : ℝ)) ^ m *
            ∫ y, (chaosKernel (k + m) F (Fin.append x y)) ^ 2 ∂rectMeasureTM T M m := by
          rw [h1_sq, hx_sq]
  have hint_outer_rhs : Integrable (fun x : Fin k → SpaceX ↦ ((T : ℝ) * (M : ℝ)) ^ m *
      ∫ y : Fin m → SpaceX, (chaosKernel (k + m) F (Fin.append x y)) ^ 2 ∂rectMeasureTM T M m)
      (rectMeasureTM T M k) :=
    (h_app_lp.integrable_sq.integral_prod_left).const_mul _
  have hmem : MemLp (fun x : Fin k → SpaceX ↦
      ∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m)
      2 (rectMeasureTM T M k) := by
    rw [memLp_two_iff_integrable_sq hmeas_int.aestronglyMeasurable]
    exact hint_outer_rhs.mono' (hmeas_int.pow_const 2).aestronglyMeasurable
      (hsq_pw.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hx)
  refine ⟨hmem, ?_⟩
  calc (∫ x : Fin k → SpaceX, (∫ y : Fin m → SpaceX,
        chaosKernel (k + m) F (Fin.append x y) ∂rectMeasureTM T M m) ^ 2 ∂rectMeasureTM T M k)
      ≤ ∫ x : Fin k → SpaceX, ((T : ℝ) * (M : ℝ)) ^ m *
          ∫ y : Fin m → SpaceX, (chaosKernel (k + m) F (Fin.append x y)) ^ 2
            ∂rectMeasureTM T M m ∂rectMeasureTM T M k :=
        integral_mono_ae hmem.integrable_sq hint_outer_rhs hsq_pw
    _ = ((T : ℝ) * (M : ℝ)) ^ m *
          ∫ p : (Fin k → SpaceX) × (Fin m → SpaceX),
            (chaosKernel (k + m) F (Fin.append p.1 p.2)) ^ 2
            ∂((rectMeasureTM T M k).prod (rectMeasureTM T M m)) := by
        rw [integral_const_mul, ← integral_prod _ h_app_lp.integrable_sq]
    _ = ((T : ℝ) * (M : ℝ)) ^ m *
          ∫ z : Fin (k + m) → SpaceX, (chaosKernel (k + m) F z) ^ 2 ∂rectMeasureTM T M (k + m) := by
        congr 1
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (((measurable_chaosKernel (k + m) hF).pow_const 2).aestronglyMeasurable)]
    _ ≤ ((T : ℝ) * (M : ℝ)) ^ m * (((k + m).factorial : ℝ) * ∫ ω, (F ω) ^ 2 ∂poissonP) := by
        gcongr; rw [rectMeasureTM_eq_restrict_rectBox]
        exact (setIntegral_le_integral (memLp_chaosKernel_two (k + m) hF hF2).integrable_sq
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
          (integral_sq_chaosKernel_le (k + m) hF hF2)

/-- Summability of the $L^2(([0, T] \times [0, M])^k)$-norms of the Lemma 3.12 series terms. -/
theorem summable_norm_pseudoChaosCoeffTM_terms (T M : ℝ≥0) (k : ℕ) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    Summable (fun m : ℕ ↦
      Real.sqrt (∫ x : Fin k → SpaceX,
        (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y)
            ∂rectMeasureTM T M m) ^ 2 ∂rectMeasureTM T M k)) := by
  let R : ℝ := max (2 * ((T : ℝ) * (M : ℝ))) 1
  let CF : ℝ := max (∫ ω, (F ω) ^ 2 ∂poissonP) 0
  let C : ℝ := Real.sqrt ((k.factorial : ℝ) * CF * (2 : ℝ) ^ k * R)
  let b : ℕ → ℝ := fun n ↦ R ^ n / (n.factorial : ℝ)
  have hR_ge : 1 ≤ R := le_max_right _ _
  have hb_div2 : Summable (fun m : ℕ ↦ b (m / 2)) :=
    summable_of_comp_div_two_pc (fun _ ↦ by positivity) (Real.summable_pow_div_factorial R)
  refine (hb_div2.mul_left C).of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) fun m ↦ ?_
  have hbd := (memLp_integral_chaosKernel_append T M k m hF hF2).2
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfac_n2 : ((m / 2).factorial : ℝ) ^ 2 ≤ (m.factorial : ℝ) := by
    exact_mod_cast factorial_half_sq_le m
  have hsq_term : (∫ x : Fin k → SpaceX, (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        ∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y)
          ∂rectMeasureTM T M m) ^ 2 ∂rectMeasureTM T M k) ≤
      ((k.factorial : ℝ) * CF * (2 : ℝ) ^ k) * (R ^ m / (m.factorial : ℝ)) := by
    have hfactor : (fun x : Fin k → SpaceX ↦ (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y)
            ∂rectMeasureTM T M m) ^ 2) = fun x ↦ (1 / (m.factorial : ℝ) ^ 2) *
          (∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y)
            ∂rectMeasureTM T M m) ^ 2 := funext fun x ↦ by
      rw [mul_pow, div_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
    rw [hfactor, integral_const_mul]
    calc (1 / (m.factorial : ℝ) ^ 2) * ∫ x, (∫ y, chaosKernel (k + m) F (Fin.append x y)
            ∂rectMeasureTM T M m) ^ 2 ∂rectMeasureTM T M k
        ≤ (1 / (m.factorial : ℝ) ^ 2) * (((T : ℝ) * (M : ℝ)) ^ m *
            (((k + m).factorial : ℝ) * CF)) := by
          gcongr; exact hbd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (le_max_left _ _) (Nat.cast_nonneg _)) (by positivity))
      _ ≤ (1 / (m.factorial : ℝ) ^ 2) * (((T : ℝ) * (M : ℝ)) ^ m *
            (((2 : ℝ) ^ (k + m) * (k.factorial : ℝ) * (m.factorial : ℝ)) * CF)) := by
          gcongr; exact_mod_cast choose_add_factorial_le k m
      _ = ((k.factorial : ℝ) * CF * (2 : ℝ) ^ k) *
            ((2 * ((T : ℝ) * (M : ℝ))) ^ m / (m.factorial : ℝ)) := by
          have hm0 : (m.factorial : ℝ) ≠ 0 := hm_pos.ne'
          rw [pow_add, mul_pow]; field_simp; ring
      _ ≤ ((k.factorial : ℝ) * CF * (2 : ℝ) ^ k) * (R ^ m / (m.factorial : ℝ)) := by
          gcongr; exact le_max_left _ _
  have hR_b : R ^ m / (m.factorial : ℝ) ≤ R * (b (m / 2)) ^ 2 := by
    have hpow' : R ^ m ≤ R * (R ^ (m / 2)) ^ 2 :=
      (pow_le_pow_right₀ hR_ge (by omega : m ≤ 2 * (m / 2) + 1)).trans_eq
        (by rw [pow_succ', pow_mul, ← pow_mul, mul_comm 2 (m / 2), pow_mul])
    calc R ^ m / (m.factorial : ℝ) ≤ (R * (R ^ (m / 2)) ^ 2) / ((m / 2).factorial : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hpow'
            (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos (m / 2))) 2) hfac_n2
      _ = R * (b (m / 2)) ^ 2 := by simp only [b, div_pow]; ring
  have hfin_sq : (∫ x : Fin k → SpaceX, (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        ∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y)
          ∂rectMeasureTM T M m) ^ 2 ∂rectMeasureTM T M k) ≤ (C * b (m / 2)) ^ 2 := by
    calc (∫ x : Fin k → SpaceX, (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ∫ y : Fin m → SpaceX, chaosKernel (k + m) F (Fin.append x y)
            ∂rectMeasureTM T M m) ^ 2 ∂rectMeasureTM T M k)
        ≤ ((k.factorial : ℝ) * CF * (2 : ℝ) ^ k) * (R * (b (m / 2)) ^ 2) :=
          hsq_term.trans (mul_le_mul_of_nonneg_left hR_b (by positivity))
      _ = ((k.factorial : ℝ) * CF * (2 : ℝ) ^ k * R) * (b (m / 2)) ^ 2 := by ring
      _ = (C * b (m / 2)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hfin_sq⟩

/-- Almost surely under `poissonP`, a fixed finite tuple `x` avoids `ω.pts`. -/
theorem ae_poissonP_disjoint_tuple {k : ℕ} (x : Fin k → SpaceX) :
    ∀ᵐ ω ∂poissonP, ∀ i : Fin k, x i ∉ ω.pts := by
  have hsingle : ∀ z : SpaceX, ∀ᵐ ω ∂poissonP, z ∉ ω.pts := fun z ↦ by
    have hm : MeasurableSet {ω : ConfigX | z ∈ ω.pts} := by
      have heq : {ω : ConfigX | z ∈ ω.pts} = {ω : ConfigX | canonN ω {z} = 1} := by
        ext ω
        simp only [Set.mem_ofPred_eq, canonN_def,
          ω.toMeasure_apply (measurableSet_singleton z)]
        by_cases hz : z ∈ ω.pts <;> simp [hz]
      rw [heq]
      exact measurableSet_eq_fun
        ((Measure.measurable_coe (measurableSet_singleton z)).comp measurable_canonN)
        measurable_const
    have h0 : poissonP {ω : ConfigX | z ∈ ω.pts} = 0 := by
      have hle : poissonP {ω : ConfigX | z ∈ ω.pts} ≤ ∫⁻ ω, canonN ω {z} ∂poissonP := by
        rw [← setLIntegral_one {ω : ConfigX | z ∈ ω.pts}, ← lintegral_indicator hm]
        refine lintegral_mono fun ω ↦ ?_; by_cases hz : z ∈ ω.pts
        · simp [hz, canonN_def, ω.toMeasure_apply (measurableSet_singleton z)]
        · simp [hz]
      have hmecke := lintegral_tsum_distinctTuples_unreduced_poissonConfigMeasure
        (1 : ℝ≥0) lebesgueX 1 (F := fun p ↦ ({z} : Set SpaceX).indicator 1 (p.1 0))
        ((measurable_one.indicator (measurableSet_singleton z)).comp
          ((measurable_pi_apply 0).comp measurable_fst))
      have h_lhs : (∫⁻ ω, canonN ω {z} ∂poissonP) =
          ∫⁻ ω, ∑' x : distinctTuples 1 ω.pts,
            ({z} : Set SpaceX).indicator (1 : SpaceX → ℝ≥0∞) (x.1 0) ∂poissonP := by
        refine lintegral_congr fun ω ↦ ?_
        rw [canonN_def, ω.toMeasure_apply (measurableSet_singleton z)]
        by_cases hz : z ∈ ω.pts
        · have heq : (∑' x : distinctTuples 1 ω.pts,
              ({z} : Set SpaceX).indicator (1 : SpaceX → ℝ≥0∞) (x.1 0)) = 1 := by
            let u₀ : distinctTuples 1 ω.pts :=
              ⟨fun _ ↦ z, mem_distinctTuples_iff.mpr ⟨fun i j _ ↦ Subsingleton.elim i j,
                fun _ ⟨_, hw⟩ ↦ hw ▸ hz⟩⟩
            rw [tsum_eq_single u₀ (fun u hu ↦ by
              have hne : u.1 0 ≠ z := fun h ↦ hu (Subtype.ext (funext fun i ↦ by
                rw [Subsingleton.elim i 0]; exact h))
              exact Set.indicator_of_notMem hne 1)]
            simp [u₀]
          rw [heq]; simp [hz]
        · have heq : (∑' x : distinctTuples 1 ω.pts,
              ({z} : Set SpaceX).indicator (1 : SpaceX → ℝ≥0∞) (x.1 0)) = 0 :=
            tsum_eq_zero_iff.mpr fun u ↦ by
              have hne : u.1 0 ≠ z := fun h ↦ hz (h ▸ (mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩)
              exact Set.indicator_of_notMem hne 1
          rw [heq]; simp [hz]
      have hm_ind : Measurable fun p : (Fin 1 → SpaceX) × ConfigX ↦
          ({z} : Set SpaceX).indicator (1 : SpaceX → ℝ≥0∞) (p.1 0) :=
        (measurable_one.indicator (measurableSet_singleton z)).comp
          ((measurable_pi_apply 0).comp measurable_fst)
      have h_rhs : (∫⁻ x : Fin 1 → SpaceX, ∫⁻ ω : ConfigX,
          ({z} : Set SpaceX).indicator (1 : SpaceX → ℝ≥0∞) (x 0)
          ∂poissonConfigMeasure 1 lebesgueX ∂Measure.pi fun _ : Fin 1 ↦ lebesgueX) = 0 := by
        have heval : ∀ x : Fin 1 → SpaceX,
            (∫⁻ ω, ({z} : Set SpaceX).indicator (1 : SpaceX → ℝ≥0∞) (x 0)
              ∂poissonConfigMeasure 1 lebesgueX) =
            ({z} : Set SpaceX).indicator (1 : SpaceX → ℝ≥0∞) (x 0) := fun x ↦ by
          rw [lintegral_const, measure_univ, mul_one]
        simp_rw [heval]
        let e : (Fin 1 → SpaceX) ≃ᵐ SpaceX := MeasurableEquiv.funUnique (Fin 1) SpaceX
        have hmp_u : MeasurePreserving e (Measure.pi fun _ : Fin 1 ↦ lebesgueX) lebesgueX :=
          measurePreserving_funUnique lebesgueX (Fin 1)
        have h_eq_e : (∫⁻ x : Fin 1 → SpaceX, ({z} : Set SpaceX).indicator 1 (x 0)
            ∂Measure.pi fun _ : Fin 1 ↦ lebesgueX) =
            ∫⁻ y : SpaceX, ({z} : Set SpaceX).indicator 1 y ∂lebesgueX := by
          rw [← hmp_u.lintegral_comp
            (measurable_one.indicator (measurableSet_singleton z))]; rfl
        rw [h_eq_e, lintegral_indicator_one (measurableSet_singleton z)]
        exact measure_singleton z
      have h0_int : (∫⁻ ω, canonN ω {z} ∂poissonP) = 0 := by
        rw [h_lhs, poissonP_def]
        refine hmecke.trans ?_
        rw [ENNReal.coe_one, one_pow, one_mul]
        exact h_rhs
      exact le_antisymm (hle.trans h0_int.le) zero_le
    rwa [ae_iff, show {ω : ConfigX | ¬ z ∉ ω.pts} = {ω : ConfigX | z ∈ ω.pts} from by ext; simp]
  rw [ae_all_iff]; exact fun i ↦ hsingle (x i)

/-- Fubini pairing for `pseudoChaosCoeffTM`. -/
theorem integral_mul_iterDiff_eq_pseudoChaosCoeffTM {T M : ℝ≥0} (k : ℕ)
    {g : (Fin k → SpaceX) → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M k))
    {F : ConfigX → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    (∫ ω, (∫ x : Fin k → SpaceX, g x * iterDiff x F ω ∂rectMeasureTM T M k) *
        vanishingDensity T M ω ∂poissonP) =
      ∫ x : Fin k → SpaceX, g x * pseudoChaosCoeffTM T M k F x ∂rectMeasureTM T M k := by
  have hint_prod : Integrable (fun p : (Fin k → SpaceX) × ConfigX ↦
      g p.1 * (vanishingDensity T M p.2 * iterDiff p.1 F p.2))
      ((rectMeasureTM T M k).prod poissonP) := by
    refine ((integrable_mul_iterDiff T M k hg hg2 hF hF2).bdd_mul
      (c := Real.exp ((T : ℝ) * (M : ℝ)))
      ((measurable_vanishingDensity T M).comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    · change ‖vanishingDensity T M p.2‖ ≤ Real.exp ((T : ℝ) * (M : ℝ))
      rw [Real.norm_of_nonneg (vanishingDensity_nonneg T M p.2)]
      exact vanishingDensity_le T M p.2
    · dsimp only [Function.comp_apply]; ring
  have h_inner_eq : (fun ω : ConfigX ↦ (∫ x : Fin k → SpaceX, g x * iterDiff x F ω
        ∂rectMeasureTM T M k) * vanishingDensity T M ω) =ᵐ[poissonP]
      fun ω ↦ ∫ x : Fin k → SpaceX, g x * (vanishingDensity T M ω * iterDiff x F ω)
        ∂rectMeasureTM T M k := by
    filter_upwards [(integrable_mul_iterDiff T M k hg hg2 hF hF2).prod_left_ae] with ω _
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [integral_congr_ae h_inner_eq, ← integral_prod_symm _ hint_prod, integral_prod _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [pseudoChaosCoeffTM_apply, integral_const_mul]

private lemma integrable_append_of_ae {T M : ℝ≥0} (k m : ℕ) {φ : (Fin (k + m) → SpaceX) → ℝ}
    (hφ : Integrable φ (rectMeasureTM T M (k + m))) :
    ∀ᵐ x ∂rectMeasureTM T M k,
      Integrable (fun y : Fin m → SpaceX ↦ φ (Fin.append x y)) (rectMeasureTM T M m) :=
  ((measurePreserving_append_rectMeasureTM T M k m).integrable_comp_of_integrable
    hφ).prod_right_ae

/-- Finite-chaos reduction: on any Wiener–Itô integral `I_j^{T,M}(h_j)`, the Lemma 3.12 finite sum
tested against `g` equals `∫ g * c_k`. -/
theorem finiteChaos_sum_chaosKernel_append (T M : ℝ≥0) (k j : ℕ)
    {h_j : (Fin j → SpaceX) → ℝ} (hh_symm : IsSymmetricFun h_j) (hh_meas : Measurable h_j)
    (hh_lp : MemLp h_j 2 (rectMeasureTM T M j))
    {g : (Fin k → SpaceX) → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M k)) :
    (∑ m ∈ Finset.range (j + 1),
        ∫ x : Fin k → SpaceX, g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ∫ y : Fin m → SpaceX,
            chaosKernel (k + m) (wienerItoIntTM T M j h_j) (Fin.append x y)
            ∂rectMeasureTM T M m) ∂rectMeasureTM T M k) =
      ∫ x : Fin k → SpaceX, g x * pseudoChaosCoeffTM T M k
        (wienerItoIntTM T M j h_j) x ∂rectMeasureTM T M k := by
  let W := wienerItoIntTM T M j h_j
  have hW_meas : Measurable W := measurable_wienerItoIntTM T M j hh_meas
  have hW_lp : MemLp W 2 poissonP := memLp_wienerItoIntTM_two T M j hh_meas hh_lp
  have hae_ck : ∀ (m : ℕ), ∀ᵐ z ∂rectMeasureTM T M (k + m),
      chaosKernel (k + m) W z =
        if h : k + m = j then ((j.factorial : ℕ) : ℝ) * h_j (z ∘ Fin.cast h.symm) else 0 := by
    intro m
    by_cases hkm : k + m = j
    · simp_rw [dite_eq_left_of_eq_true (eq_true hkm)]
      filter_upwards [ae_rectMeasureTM_injective_and_mem T M (k + m)] with z ⟨hz_inj, hzR⟩
      rw [chaosKernel_apply]
      have hae_ω : ∀ᵐ ω ∂poissonP,
          iterDiff z W ω = ((j.factorial / (j - (k + m)).factorial : ℕ) : ℝ) *
            wienerItoIntTM T M (j - (k + m))
              (fun y ↦ h_j (Fin.append z y ∘ Fin.cast (Nat.add_sub_of_le hkm.le).symm)) ω := by
        filter_upwards [ae_poissonP_disjoint_tuple z] with ω hzω
        exact iterDiff_wienerItoIntTM_le hkm.le hh_symm z hz_inj hzR hzω
      rw [integral_congr_ae hae_ω]
      have hsub0 : j - (k + m) = 0 := by omega
      have h_eq0 : ∀ ω : ConfigX,
          wienerItoIntTM T M (j - (k + m))
            (fun y ↦ h_j (Fin.append z y ∘ Fin.cast (Nat.add_sub_of_le hkm.le).symm)) ω =
          h_j (z ∘ Fin.cast hkm.symm) := fun ω ↦ by
        rw [wienerItoIntTM_finCongr_pc hsub0, wienerItoIntTM_zero]
        congr 1; funext i; dsimp only [Function.comp_apply]
        have hlt : i.1 < k + m := by omega
        have hcast : i.cast (Nat.add_sub_of_le hkm.le).symm =
            Fin.castAdd (j - (k + m)) ⟨i.1, hlt⟩ := Fin.ext rfl
        have heq_idx : Fin.append z (Fin.elim0 ∘ Fin.cast hsub0)
            (i.cast (Nat.add_sub_of_le hkm.le).symm) = z ⟨i.1, hlt⟩ := by
          rw [hcast, Fin.append_left]
        exact heq_idx
      simp_rw [h_eq0, hsub0, Nat.factorial_zero, Nat.div_one, integral_const, measureReal_def,
        measure_univ, ENNReal.toReal_one, one_smul]
    · simp_rw [dite_eq_right_of_eq_false (eq_false hkm)]
      by_cases hlt : k + m < j
      · have hle : k + m ≤ j := hlt.le
        have hpos : 1 ≤ j - (k + m) := by omega
        have hint_sub_ae : ∀ᵐ z ∂rectMeasureTM T M (k + m),
            Integrable (fun y : Fin (j - (k + m)) → SpaceX ↦
              h_j (Fin.append z y ∘ Fin.cast (Nat.add_sub_of_le hle).symm))
              (rectMeasureTM T M (j - (k + m))) := by
          have hint_j : Integrable h_j (rectMeasureTM T M j) := hh_lp.integrable one_le_two
          have hmp_cast : MeasurePreserving
              (MeasurableEquiv.piCongrLeft (fun _ : Fin j ↦ SpaceX)
                (finCastEquiv_pc (Nat.add_sub_of_le hle)))
              (rectMeasureTM T M (k + m + (j - (k + m)))) (rectMeasureTM T M j) :=
            measurePreserving_piCongrLeft
              (fun _ : Fin j ↦ lebesgueX.restrict (rectTM T M))
              (finCastEquiv_pc (Nat.add_sub_of_le hle))
          have hint_km : Integrable
              (fun w : Fin (k + m + (j - (k + m))) → SpaceX ↦
                h_j (w ∘ Fin.cast (Nat.add_sub_of_le hle).symm))
              (rectMeasureTM T M (k + m + (j - (k + m)))) := by
            have h1 := hmp_cast.integrable_comp_of_integrable hint_j
            exact h1.congr (Filter.Eventually.of_forall fun w ↦ by rfl)
          exact integrable_append_of_ae (k + m) (j - (k + m)) hint_km
        filter_upwards [ae_rectMeasureTM_injective_and_mem T M (k + m), hint_sub_ae] with
          z ⟨hz_inj, hzR⟩ hz_int
        rw [chaosKernel_apply]
        have hae_ω : ∀ᵐ ω ∂poissonP,
            iterDiff z W ω = ((j.factorial / (j - (k + m)).factorial : ℕ) : ℝ) *
              wienerItoIntTM T M (j - (k + m))
                (fun y ↦ h_j (Fin.append z y ∘ Fin.cast (Nat.add_sub_of_le hle).symm)) ω := by
          filter_upwards [ae_poissonP_disjoint_tuple z] with ω hzω
          exact iterDiff_wienerItoIntTM_le hle hh_symm z hz_inj hzR hzω
        rw [integral_congr_ae hae_ω, integral_const_mul]
        have hm_sub : Measurable fun y : Fin (j - (k + m)) → SpaceX ↦
            h_j (Fin.append z y ∘ Fin.cast (Nat.add_sub_of_le hle).symm) := by
          refine hh_meas.comp (Measurable.of_eval fun i ↦ ?_)
          dsimp only [Function.comp_apply]
          have hj_eq : j = k + m + (j - (k + m)) := (Nat.add_sub_of_le hle).symm
          by_cases hi : i.1 < k + m
          · have hfn : (fun c : Fin (j - (k + m)) → SpaceX ↦ Fin.append z c (i.cast hj_eq)) =
                fun _ ↦ z ⟨i.1, hi⟩ := funext fun c ↦ by
              change Fin.append z c (Fin.castAdd (j - (k + m)) ⟨i.1, hi⟩) = _
              exact Fin.append_left z c ⟨i.1, hi⟩
            rw [hfn]; exact measurable_const
          · have hfn : (fun c : Fin (j - (k + m)) → SpaceX ↦ Fin.append z c (i.cast hj_eq)) =
                fun c ↦ c ⟨i.1 - (k + m), by omega⟩ := funext fun c ↦ by
              have hcast : i.cast hj_eq = Fin.natAdd (k + m) ⟨i.1 - (k + m), by omega⟩ := by
                ext; simp; omega
              rw [hcast, Fin.append_right]
            rw [hfn]; exact measurable_pi_apply _
        rw [integral_wienerItoIntTM_eq_zero T M hpos hm_sub hz_int, mul_zero]
      · have hgt : j < k + m := by omega
        filter_upwards [ae_rectMeasureTM_injective_and_mem T M (k + m)] with z ⟨hz_inj, hzR⟩
        rw [chaosKernel_apply]
        have hae_ω : ∀ᵐ ω ∂poissonP, iterDiff z W ω = 0 := by
          filter_upwards [ae_poissonP_disjoint_tuple z] with ω hzω
          exact iterDiff_wienerItoIntTM_gt hgt hh_symm z hz_inj hzR hzω
        rw [integral_congr_ae hae_ω, integral_zero]
  let lhs_term : ℕ → ℝ := fun m ↦
    ∫ x : Fin k → SpaceX, g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
      ∫ y : Fin m → SpaceX, chaosKernel (k + m) W (Fin.append x y) ∂rectMeasureTM T M m)
      ∂rectMeasureTM T M k
  have hterm_zero : ∀ m : ℕ, k + m ≠ j → lhs_term m = 0 := fun m hkm ↦ by
    dsimp only [lhs_term]
    have hae0 :
        (fun z : Fin (k + m) → SpaceX ↦ chaosKernel (k + m) W z)
          =ᵐ[rectMeasureTM T M (k + m)] 0 := (hae_ck m).mono fun z hz ↦ by
      dsimp only; rw [hz, dite_eq_right_of_eq_false (eq_false hkm)]; rfl
    have h_app0 : ∀ᵐ x ∂rectMeasureTM T M k,
        ∀ᵐ y ∂rectMeasureTM T M m, chaosKernel (k + m) W (Fin.append x y) = 0 := by
      have hprod0 := (measurePreserving_append_rectMeasureTM T M k m)
        |>.quasiMeasurePreserving.ae_eq_comp hae0
      exact Measure.ae_ae_of_ae_prod hprod0
    refine integral_eq_zero_of_ae (h_app0.mono fun x hx ↦ ?_)
    change g x * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
      ∫ y : Fin m → SpaceX, chaosKernel (k + m) W (Fin.append x y) ∂rectMeasureTM T M m) = 0
    rw [integral_eq_zero_of_ae hx, mul_zero, mul_zero]
  have hrhs_eq : (∫ x : Fin k → SpaceX, g x * pseudoChaosCoeffTM T M k W x ∂rectMeasureTM T M k) =
      ∫ ω, (∫ x : Fin k → SpaceX, g x * iterDiff x W ω
        ∂rectMeasureTM T M k) * vanishingDensity T M ω ∂poissonP :=
    (integral_mul_iterDiff_eq_pseudoChaosCoeffTM k hg hg2 hW_meas hW_lp).symm
  rw [hrhs_eq]
  have h_ibp_swap : (∫ ω, (∫ x : Fin k → SpaceX, g x * iterDiff x W ω ∂rectMeasureTM T M k) *
        vanishingDensity T M ω ∂poissonP) =
      ∫ x : Fin k → SpaceX, g x * ∫ ω, iterDiff x W ω * vanishingDensity T M ω ∂poissonP
        ∂rectMeasureTM T M k := by
    have hint_prod : Integrable (fun p : (Fin k → SpaceX) × ConfigX ↦
        g p.1 * (iterDiff p.1 W p.2 * vanishingDensity T M p.2))
        ((rectMeasureTM T M k).prod poissonP) := by
      refine (integrable_mul_iterDiff T M k hg hg2 hW_meas hW_lp).bdd_mul
        (c := Real.exp ((T : ℝ) * (M : ℝ)))
        ((measurable_vanishingDensity T M).comp measurable_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_) |>.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      · change ‖vanishingDensity T M p.2‖ ≤ Real.exp ((T : ℝ) * (M : ℝ))
        rw [Real.norm_of_nonneg (vanishingDensity_nonneg T M p.2)]
        exact vanishingDensity_le T M p.2
      · dsimp only [Function.comp_apply]; ring
    have h_inner_eq : (fun ω : ConfigX ↦ (∫ x : Fin k → SpaceX, g x * iterDiff x W ω
          ∂rectMeasureTM T M k) * vanishingDensity T M ω) =ᵐ[poissonP]
        fun ω ↦ ∫ x : Fin k → SpaceX, g x * (iterDiff x W ω * vanishingDensity T M ω)
          ∂rectMeasureTM T M k := by
      filter_upwards [(integrable_mul_iterDiff T M k hg hg2 hW_meas hW_lp).prod_left_ae] with ω _
      rw [← integral_mul_const]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    rw [integral_congr_ae h_inner_eq, ← integral_prod_symm _ hint_prod, integral_prod _ hint_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← integral_const_mul]
  rw [h_ibp_swap]
  by_cases hkj : k ≤ j
  · let m₀ : ℕ := j - k
    have hm₀_mem : m₀ ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    have hkm₀ : k + m₀ = j := Nat.add_sub_of_le hkj
    rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ hterm_zero m (by omega))
      (fun hnot ↦ False.elim (hnot hm₀_mem))]
    dsimp only [lhs_term]
    have hae_m₀ : ∀ᵐ x ∂rectMeasureTM T M k, ∀ᵐ y ∂rectMeasureTM T M m₀,
        chaosKernel (k + m₀) W (Fin.append x y) =
          (j.factorial : ℝ) * h_j (Fin.append x y ∘ Fin.cast hkm₀.symm) := by
      have h0 : chaosKernel (k + m₀) W =ᵐ[rectMeasureTM T M (k + m₀)]
          fun z ↦ (j.factorial : ℝ) * h_j (z ∘ Fin.cast hkm₀.symm) :=
        (hae_ck m₀).mono fun z hz ↦ by
          dsimp only; rw [hz, dite_eq_left_of_eq_true (eq_true hkm₀)]
      exact Measure.ae_ae_of_ae_prod
        ((measurePreserving_append_rectMeasureTM T M k m₀).quasiMeasurePreserving.ae_eq_comp h0)
    have hlhs_eval : (∫ x : Fin k → SpaceX, g x * (((-1 : ℝ) ^ m₀ / (m₀.factorial : ℝ)) *
          ∫ y : Fin m₀ → SpaceX, chaosKernel (k + m₀) W (Fin.append x y) ∂rectMeasureTM T M m₀)
          ∂rectMeasureTM T M k) =
        ((-1 : ℝ) ^ m₀ / (m₀.factorial : ℝ)) * ((j.factorial : ℝ) *
          ∫ x : Fin k → SpaceX, g x * ∫ y : Fin m₀ → SpaceX,
            h_j (Fin.append x y ∘ Fin.cast hkm₀.symm)
              ∂rectMeasureTM T M m₀ ∂rectMeasureTM T M k) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (hae_m₀.mono fun x hx ↦ ?_)
      change g x * (((-1 : ℝ) ^ m₀ / (m₀.factorial : ℝ)) *
        ∫ y : Fin m₀ → SpaceX, chaosKernel (k + m₀) W (Fin.append x y) ∂rectMeasureTM T M m₀) = _
      rw [integral_congr_ae hx, integral_const_mul]; ring
    have hrhs_eval : (∫ x : Fin k → SpaceX, g x * ∫ ω, iterDiff x W ω * vanishingDensity T M ω
          ∂poissonP ∂rectMeasureTM T M k) =
        ((j.factorial / m₀.factorial : ℕ) : ℝ) * ((-1 : ℝ) ^ m₀ *
          ∫ x : Fin k → SpaceX, g x * ∫ y : Fin m₀ → SpaceX,
            h_j (Fin.append x y ∘ Fin.cast hkm₀.symm)
              ∂rectMeasureTM T M m₀ ∂rectMeasureTM T M k) := by
      have hae_x : ∀ᵐ x ∂rectMeasureTM T M k,
          (∫ ω, iterDiff x W ω * vanishingDensity T M ω ∂poissonP) =
            ((j.factorial / m₀.factorial : ℕ) : ℝ) * ((-1 : ℝ) ^ m₀ *
              ∫ y : Fin m₀ → SpaceX,
                h_j (Fin.append x y ∘ Fin.cast hkm₀.symm) ∂rectMeasureTM T M m₀) := by
        filter_upwards [ae_rectMeasureTM_injective_and_mem T M k] with x ⟨hx_inj, hxR⟩
        have hae_ω : ∀ᵐ ω ∂poissonP,
            iterDiff x W ω * vanishingDensity T M ω =
              ((j.factorial / m₀.factorial : ℕ) : ℝ) * (vanishingDensity T M ω *
                wienerItoIntTM T M m₀ (fun y ↦ h_j (Fin.append x y ∘ Fin.cast hkm₀.symm)) ω) := by
          filter_upwards [ae_poissonP_disjoint_tuple x] with ω hxω
          rw [iterDiff_wienerItoIntTM_le hkj hh_symm x hx_inj hxR hxω]
          change (((j.factorial / m₀.factorial : ℕ) : ℝ) *
            wienerItoIntTM T M m₀ (fun y ↦ h_j (Fin.append x y ∘ Fin.cast hkm₀.symm)) ω) *
            vanishingDensity T M ω = _
          ring
        rw [integral_congr_ae hae_ω]
        simp_rw [vanishingDensity_mul_wienerItoIntTM_eq]
        rw [integral_const_mul, integral_mul_const, integral_vanishingDensity, one_mul]
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (hae_x.mono fun x hx ↦ ?_)
      change g x * ∫ ω, iterDiff x W ω * vanishingDensity T M ω ∂poissonP = _
      rw [hx]; ring
    rw [hlhs_eval, hrhs_eval]
    have hfac_div : ((j.factorial / m₀.factorial : ℕ) : ℝ) =
        (j.factorial : ℝ) / (m₀.factorial : ℝ) := by
      have hdvd : m₀.factorial ∣ j.factorial := Nat.factorial_dvd_factorial (by omega)
      rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₀))]
    rw [hfac_div]; ring
  · rw [Finset.sum_eq_zero fun m _ ↦ hterm_zero m (by omega)]
    have hgt : j < k := by omega
    have hae_x : ∀ᵐ x ∂rectMeasureTM T M k,
        (∫ ω, iterDiff x W ω * vanishingDensity T M ω ∂poissonP) = 0 := by
      filter_upwards [ae_rectMeasureTM_injective_and_mem T M k] with x ⟨hx_inj, hxR⟩
      have hae_ω : ∀ᵐ ω ∂poissonP, iterDiff x W ω * vanishingDensity T M ω = 0 := by
        filter_upwards [ae_poissonP_disjoint_tuple x] with ω hxω
        rw [iterDiff_wienerItoIntTM_gt hgt hh_symm x hx_inj hxR hxω, zero_mul]
      exact integral_eq_zero_of_ae hae_ω
    rw [integral_eq_zero_of_ae (hae_x.mono fun x hx ↦ by
      change g x * ∫ ω, iterDiff x W ω * vanishingDensity T M ω ∂poissonP = 0
      rw [hx, mul_zero])]

/-- Linearity of `x ↦ ∫ y, chaosKernel (k + m) (A - B) (Fin.append x y)` a.e. -/
theorem chaosKernel_sub_append_eq {T M : ℝ≥0} (k m : ℕ)
    {A B : ConfigX → ℝ} (hA : Measurable A) (hA2 : MemLp A 2 poissonP)
    (hB : Measurable B) (hB2 : MemLp B 2 poissonP) :
    (fun x : Fin k → SpaceX ↦
      ∫ y : Fin m → SpaceX, chaosKernel (k + m) (fun ω ↦ A ω - B ω) (Fin.append x y)
        ∂rectMeasureTM T M m) =ᵐ[rectMeasureTM T M k]
      fun x ↦
        (∫ y : Fin m → SpaceX, chaosKernel (k + m) A (Fin.append x y) ∂rectMeasureTM T M m) -
        (∫ y : Fin m → SpaceX, chaosKernel (k + m) B (Fin.append x y) ∂rectMeasureTM T M m) := by
  have hint_iter : ∀ H : ConfigX → ℝ, Measurable H → MemLp H 2 poissonP →
      ∀ᵐ z ∂rectMeasureTM T M (k + m), Integrable (fun ω ↦ iterDiff z H ω) poissonP :=
    fun H hHm hH2 ↦
      (integrable_mul_iterDiff T M (k + m) (g := fun _ ↦ (1 : ℝ)) measurable_const
        (memLp_const 1) hHm hH2).prod_right_ae.mono fun z hz ↦ hz.congr
        (Filter.Eventually.of_forall fun ω ↦ one_mul _)
  have hae_ck_sub : chaosKernel (k + m) (fun ω ↦ A ω - B ω) =ᵐ[rectMeasureTM T M (k + m)]
      fun z ↦ chaosKernel (k + m) A z - chaosKernel (k + m) B z := by
    filter_upwards [hint_iter A hA hA2, hint_iter B hB hB2] with z hzA hzB
    rw [chaosKernel_apply, chaosKernel_apply, chaosKernel_apply, ← integral_sub hzA hzB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [show (fun η ↦ A η - B η) = fun η ↦ A η + (-1 : ℝ) * B η from funext fun _ ↦ by ring,
      iterDiff_add, iterDiff_const_mul]; ring
  have hae_app_sub := Measure.ae_ae_of_ae_prod
    ((measurePreserving_append_rectMeasureTM T M k m).quasiMeasurePreserving.ae_eq_comp
      hae_ck_sub)
  filter_upwards [integrable_chaosKernel_append T M k m hA hA2,
    integrable_chaosKernel_append T M k m hB hB2, hae_app_sub] with x hxA hxB hsub
  rw [← integral_sub hxA hxB]; exact integral_congr_ae hsub

end Papers.arxiv_2209_01972
