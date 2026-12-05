module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi
   Kanani Arpatapeh, Sepideh Nasresfahani, "Product-type operators between minimal M\"{o}bius
   invariant spaces and Zygmund type spaces", arXiv:2210.04336,
   https://arxiv.org/abs/2210.04336v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04336.EssentialNormEngine

/-!
# Section 3: Essential Norm and Compactness of $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$

Formalizes all remaining results from Section 3 of Mostafa Hassanlou, Ebrahim Abbasi, Mehdi Kanani
Arpatapeh, and Sepideh Nasresfahani, *"Product-type operators between minimal Möbius invariant
spaces and Zygmund type spaces"* (`arXiv:2210.04336v1`, `main.tex:318-445`):

* **Theorem 3.1** (`\label{th15}`, `main.tex:320-325`): Essential norm equivalence
  $\|T^m_{u,v,\varphi}\|_e \approx \max_{1 \le i \le 6} E_i \approx \max_{k \in \mathfrak{Q}} F_k$
  for $m > 2$ (`theorem_3_1`).
* **Theorem 3.2** (`\label{th112}`, `main.tex:413-420`): Essential norm equivalence for $m = 2$
  (`theorem_3_2`).
* **Theorem 3.3** (`\label{th112z}`, `main.tex:421-428`):
  - **Source Discrepancy & Counterexample** (`theorem_3_3_unweighted_counterexample`,
    `theorem_3_3_unweighted_not_equiv`): The first $\limsup$ in `main.tex:425` omits the factor
    $(1 - |z|^2)^\alpha$; for $\alpha = 4$, $u(z) = z^2$, $v(z) = -\frac{2}{3}z^3$,
    $\varphi(z) = z$, the operator $T_{u,v,\varphi} : B_1 \to \mathcal{Z}_4$ is compact
    ($\|T_{u,v,\varphi}\|_e = 0$) whereas the unweighted right-hand side equals $2 > 0$.
  - **Sharp Repair** (`theorem_3_3`): Restoring the weight $(1 - |z|^2)^\alpha$ on the first
    $\limsup$ (matching Theorem 2.7 and Theorem 3.2) yields the full essential norm equivalence.
* **Corollary 3.4** (`\label{th16}`, `main.tex:430-442`): Compactness characterizations for $m > 2$
  (`corollary_3_4`), $m = 2$ (`corollary_3_4_m2`), and $m = 1$ (`corollary_3_4_m1`).
* **Remark 3.5** (`main.tex:443-445`): Specializations to weighted composition operators
  $u C_\varphi$ ($v = 0$) and generalized weighted composition operators
  $D^m_{\varphi,v}$ ($u = 0$).
* **Joint Non-Vacuity Witnesses**: Concrete compact (`section3_compact_nonvacuous`) and
  non-compact (`section3_noncompact_nonvacuous`) bounded operators verifying all Section 3
  hypotheses.
-/

public section

namespace Papers.arxiv_2210_04336

open Complex Metric Set Filter Topology

noncomputable section

/-! ## General Essential-Norm Equivalence Helper -/

private lemma essentialNorm_equiv_engine (m N : ℕ) (S : Finset ℕ) (hSne : S.Nonempty)
    (hcard_eq : S.card = N) (hN : 1 ≤ N) :
    ∃ (C₁ C₂ C₃ C₄ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
      ∀ (α : ℝ) (u v φ : ℂ → ℂ),
        DifferentiableOn ℂ u (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ v (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ φ (ball (0 : ℂ) 1) →
        MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) →
        ∀ (C : ℕ → ℂ → ℂ),
          (∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
            iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
              ∑ k ∈ S, C k z * iteratedDeriv k f (φ z)) →
          ∀ (hT : IsBoundedGenStevicSharma α m u v φ),
            (∀ k ∈ S, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
              (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) →
            let maxE := (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN)
              (boundaryLimsupE α m u v φ)
            let maxF := S.sup' hSne (boundaryLimsupCoeff α φ C)
            C₁ * maxE ≤ (genStevicSharmaCLM hT).essentialNorm ∧
            (genStevicSharmaCLM hT).essentialNorm ≤ C₂ * maxE ∧
            C₃ * maxF ≤ (genStevicSharmaCLM hT).essentialNorm ∧
            (genStevicSharmaCLM hT).essentialNorm ≤ C₄ * maxF := by
  classical
  have hIne : (Finset.Icc 1 N).Nonempty := Finset.nonempty_Icc.mpr hN
  let Bmax : ℝ := (Finset.Icc 1 N).sup' hIne testFunNormBound
  have hBmax_pos : 0 < Bmax :=
    lt_of_lt_of_le (testFunNormBound_pos 1)
      (Finset.le_sup' testFunNormBound (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  let Mmax : ℝ := S.sup' hSne (fun k ↦ interpTestFunNormBound zero_lt_one S k)
  have hMmax_pos : 0 < Mmax := by
    obtain ⟨k₀, hk₀⟩ := hSne
    exact lt_of_lt_of_le (interpTestFunNormBound_pos zero_lt_one S k₀)
      (Finset.le_sup' (fun k ↦ interpTestFunNormBound zero_lt_one S k) hk₀)
  let C4 : ℝ := ∑ k ∈ S, 2 * lemma21Const k
  have hC4_pos : 0 < C4 := by
    obtain ⟨k₀, hk₀⟩ := hSne
    have hle : 2 * lemma21Const k₀ ≤ C4 :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg zero_le_two (lemma21Const_pos k).le) hk₀
    linarith [lemma21Const_pos k₀]
  let Kmax : ℝ := 1 + S.sup' hSne (fun k ↦
    ∑ r ∈ Finset.range ((S.erase k).card + 1), ‖interpCoeff zero_lt_one S k r‖)
  have hKmax_pos : 0 < Kmax := by
    obtain ⟨k₀, hk₀⟩ := hSne
    have hnonneg : 0 ≤ ∑ r ∈ Finset.range ((S.erase k₀).card + 1),
        ‖interpCoeff zero_lt_one S k₀ r‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hle := Finset.le_sup' (fun k ↦
      ∑ r ∈ Finset.range ((S.erase k).card + 1), ‖interpCoeff zero_lt_one S k r‖) hk₀
    dsimp only [Kmax]
    linarith
  refine ⟨(2 * Bmax)⁻¹, C4 * Kmax, (2 * Mmax)⁻¹, C4, by positivity, by positivity,
    by positivity, hC4_pos, ?_⟩
  intro α u v φ hu hv hφ hφ_maps C hderiv2 hT hbdd
  dsimp only
  let maxE : ℝ := (Finset.Icc 1 N).sup' hIne (boundaryLimsupE α m u v φ)
  let maxF : ℝ := S.sup' hSne (boundaryLimsupCoeff α φ C)
  have hmaxE_nonneg : 0 ≤ maxE := by
    have h1mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    exact (boundaryLimsupE_nonneg α m u v φ 1).trans (Finset.le_sup' _ h1mem)
  have h1 : (2 * Bmax)⁻¹ * maxE ≤ (genStevicSharmaCLM hT).essentialNorm := by
    rw [inv_mul_le_iff₀ (by positivity)]
    refine Finset.sup'_le hIne _ fun j hj ↦ ?_
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    have hEj := boundaryLimsupE_le_two_mul_normBound_mul_essentialNorm hj_pos hu hv hφ hφ_maps hT
    have hBj : testFunNormBound j ≤ Bmax := Finset.le_sup' testFunNormBound hj
    calc
      boundaryLimsupE α m u v φ j
          ≤ 2 * testFunNormBound j * (genStevicSharmaCLM hT).essentialNorm := hEj
      _ ≤ 2 * Bmax * (genStevicSharmaCLM hT).essentialNorm :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hBj zero_le_two)
              (genStevicSharmaCLM hT).essentialNorm_nonneg
  have h3 : (2 * Mmax)⁻¹ * maxF ≤ (genStevicSharmaCLM hT).essentialNorm := by
    rw [inv_mul_le_iff₀ (by positivity)]
    refine Finset.sup'_le hSne _ fun k hk ↦ ?_
    have hFk := boundaryLimsupCoeff_le_two_mul_interpNormBound_mul_essentialNorm hu hv hφ hφ_maps
      S C hderiv2 hT hk (hbdd k hk)
    have hMk : interpTestFunNormBound zero_lt_one S k ≤ Mmax :=
      Finset.le_sup' (fun j ↦ interpTestFunNormBound zero_lt_one S j) hk
    calc
      boundaryLimsupCoeff α φ C k
          ≤ 2 * interpTestFunNormBound zero_lt_one S k *
              (genStevicSharmaCLM hT).essentialNorm := hFk
      _ ≤ 2 * Mmax * (genStevicSharmaCLM hT).essentialNorm :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMk zero_le_two)
              (genStevicSharmaCLM hT).essentialNorm_nonneg
  have h4 : (genStevicSharmaCLM hT).essentialNorm ≤ C4 * maxF := by
    have hup := essentialNorm_le_sum_lemma21Const_mul_boundaryLimsupCoeff hu hv hφ hφ_maps
      S C hderiv2 hT hbdd
    refine hup.trans ?_
    calc
      ∑ k ∈ S, 2 * lemma21Const k * boundaryLimsupCoeff α φ C k
          ≤ ∑ k ∈ S, 2 * lemma21Const k * maxF :=
            Finset.sum_le_sum fun k hk ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' (boundaryLimsupCoeff α φ C) hk)
                (mul_nonneg zero_le_two (lemma21Const_pos k).le)
      _ = C4 * maxF := by rw [← Finset.sum_mul]
  have hmaxF_le : maxF ≤ Kmax * maxE := by
    refine Finset.sup'_le hSne _ fun k hk ↦ ?_
    have hFk := boundaryLimsupCoeff_le_sum_interpCoeff_mul_boundaryLimsupE hφ_maps S C hderiv2 hT hk
    have hcard_k : (S.erase k).card + 1 = N := by rw [Finset.card_erase_add_one hk, hcard_eq]
    have hsum_le : ∑ r ∈ Finset.range ((S.erase k).card + 1),
        ‖interpCoeff zero_lt_one S k r‖ * boundaryLimsupE α m u v φ (1 + r) ≤
        (∑ r ∈ Finset.range ((S.erase k).card + 1), ‖interpCoeff zero_lt_one S k r‖) * maxE := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [hcard_k, Finset.mem_range] at hr
      have h1r : 1 + r ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ h1r) (norm_nonneg _)
    have hKk_le : ∑ r ∈ Finset.range ((S.erase k).card + 1),
        ‖interpCoeff zero_lt_one S k r‖ ≤ Kmax := by
      have hle := Finset.le_sup' (fun j ↦
        ∑ r ∈ Finset.range ((S.erase j).card + 1), ‖interpCoeff zero_lt_one S j r‖) hk
      dsimp only [Kmax]
      linarith
    exact hFk.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hKk_le hmaxE_nonneg))
  have h2 : (genStevicSharmaCLM hT).essentialNorm ≤ C4 * Kmax * maxE := by
    calc
      (genStevicSharmaCLM hT).essentialNorm ≤ C4 * maxF := h4
      _ ≤ C4 * (Kmax * maxE) := mul_le_mul_of_nonneg_left hmaxF_le hC4_pos.le
      _ = C4 * Kmax * maxE := by ring
  exact ⟨h1, h2, h3, h4⟩

/-! ## Theorem 3.1: Essential Norm of $T^m_{u,v,\varphi}$ for $m > 2$ -/

/-- **Theorem 3.1** (`\label{th15}`, `main.tex:320-325`):
For every integer $m > 2$, there exist positive constants $C_1, C_2, C_3, C_4 > 0$ (depending only
on $m$) such that for all $\alpha \in \mathbb{R}$ (in particular $\alpha > 0$), all
$u, v, \varphi \in H(\mathbb{D})$ with $\varphi : \mathbb{D} \to \mathbb{D}$, and every bounded
operator $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$,
$$\|T^m_{u,v,\varphi}\|_e \approx \max_{1 \le i \le 6} E_i
  \approx \max_{k \in \{0, 1, 2, m, m + 1, m + 2\}} F_k.$$ -/
theorem theorem_3_1 {m : ℕ} (hm : 2 < m) :
    ∃ (C₁ C₂ C₃ C₄ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
      ∀ (α : ℝ) (u v φ : ℂ → ℂ),
        DifferentiableOn ℂ u (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ v (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ φ (ball (0 : ℂ) 1) →
        MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) →
        ∀ (hT : IsBoundedGenStevicSharma α m u v φ),
          let maxE := (Finset.Icc 1 6).sup' (by decide) (boundaryLimsupE α m u v φ)
          let maxF := (indexSetQ m).sup' (by simp [indexSetQ_def]) (boundaryLimsupF α m u v φ)
          C₁ * maxE ≤ (genStevicSharmaCLM hT).essentialNorm ∧
          (genStevicSharmaCLM hT).essentialNorm ≤ C₂ * maxE ∧
          C₃ * maxF ≤ (genStevicSharmaCLM hT).essentialNorm ∧
          (genStevicSharmaCLM hT).essentialNorm ≤ C₄ * maxF := by
  have hQne : (indexSetQ m).Nonempty := ⟨0, by simp⟩
  obtain ⟨C₁, C₂, C₃, C₄, h1, h2, h3, h4, hmain⟩ :=
    essentialNorm_equiv_engine m 6 (indexSetQ m) hQne (card_indexSetQ hm) (by decide)
  refine ⟨C₁, C₂, C₃, C₄, h1, h2, h3, h4, fun α u v φ hu hv hφ hφ_maps hT ↦ ?_⟩
  have hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ indexSetQ m, coeffI m u v φ k z * iteratedDeriv k f (φ z) :=
    fun f {_} hz ↦
      iteratedDeriv_two_genStevicSharmaFun_eq_sum_indexSetQ hm hu hv hφ hφ_maps
        f.differentiableOn hz
  have hbdd : ∀ k ∈ indexSetQ m, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M :=
    (theorem_2_5_Icc hm hu hv hφ hφ_maps).2.mp
      ((theorem_2_5_Icc hm hu hv hφ hφ_maps).1.mp hT)
  have hF_eq : (indexSetQ m).sup' hQne (boundaryLimsupCoeff α φ (coeffI m u v φ)) =
      (indexSetQ m).sup' (by simp [indexSetQ_def]) (boundaryLimsupF α m u v φ) :=
    Finset.sup'_congr hQne rfl fun k _ ↦ (boundaryLimsupF_def α m u v φ k).symm
  have hres := hmain α u v φ hu hv hφ hφ_maps (coeffI m u v φ) hderiv2 hT hbdd
  dsimp only at hres ⊢
  rwa [hF_eq] at hres

/-! ## Theorem 3.2: Essential Norm of $T^2_{u,v,\varphi}$ ($m = 2$) -/

private lemma term_nonneg (α : ℝ) {φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (C : ℕ → ℂ → ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k := by
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have h1φ : 0 ≤ 1 - ‖φ z‖ ^ 2 := by
    nlinarith [mem_ball_zero_iff.mp (hφ_maps hz), norm_nonneg (φ z)]
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg h1z α) (norm_nonneg _)) (pow_nonneg h1φ k)

/-- **Theorem 3.2** (`\label{th112}`, `main.tex:413-420`):
There exist universal positive constants $C_1, C_2, C_3, C_4 > 0$ such that for all
$\alpha \in \mathbb{R}$ (in particular $\alpha > 0$), all $u, v, \varphi \in H(\mathbb{D})$ with
$\varphi : \mathbb{D} \to \mathbb{D}$, and every bounded operator
$T^2_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$,
$$\|T^2_{u,v,\varphi}\|_e \approx \max_{1 \le j \le 5}
    \limsup_{|a| \to 1} \|T^2_{u,v,\varphi} f_{j,a}\|_{\mathcal{Z}_\alpha}
  \approx \limsup_{|\varphi(z)| \to 1} (1 - |z|^2)^\alpha
    \left(|u''(z)| + \frac{|(2u'\varphi' + u\varphi'')(z)|}{1 - |\varphi(z)|^2} +
      \frac{|(u\varphi'^2 + v'')(z)|}{(1 - |\varphi(z)|^2)^2}\right)
  + \limsup_{|\varphi(z)| \to 1} (1 - |z|^2)^\alpha
    \left(\frac{|(2v'\varphi' + v\varphi'')(z)|}{(1 - |\varphi(z)|^2)^3} +
      \frac{|(v\varphi'^2)(z)|}{(1 - |\varphi(z)|^2)^4}\right).$$ -/
theorem theorem_3_2 :
    ∃ (C₁ C₂ C₃ C₄ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
      ∀ (α : ℝ) (u v φ : ℂ → ℂ),
        DifferentiableOn ℂ u (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ v (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ φ (ball (0 : ℂ) 1) →
        MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) →
        ∀ (hT : IsBoundedGenStevicSharma α 2 u v φ),
          let maxE := (Finset.Icc 1 5).sup' (by decide) (boundaryLimsupE α 2 u v φ)
          let rhs :=
            phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α *
              (‖coeffM2 u v φ 0 z‖ +
                ‖coeffM2 u v φ 1 z‖ / (1 - ‖φ z‖ ^ 2) +
                ‖coeffM2 u v φ 2 z‖ / (1 - ‖φ z‖ ^ 2) ^ 2)) +
            phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α *
              (‖coeffM2 u v φ 3 z‖ / (1 - ‖φ z‖ ^ 2) ^ 3 +
                ‖coeffM2 u v φ 4 z‖ / (1 - ‖φ z‖ ^ 2) ^ 4))
          C₁ * maxE ≤ (genStevicSharmaCLM hT).essentialNorm ∧
          (genStevicSharmaCLM hT).essentialNorm ≤ C₂ * maxE ∧
          C₃ * rhs ≤ (genStevicSharmaCLM hT).essentialNorm ∧
          (genStevicSharmaCLM hT).essentialNorm ≤ C₄ * rhs := by
  obtain ⟨C₁, C₂, C₃, C₄, h1, h2, h3, h4, hmain⟩ :=
    essentialNorm_equiv_engine 2 5 (Finset.range 5) (by decide) (Finset.card_range 5) (by decide)
  refine ⟨C₁, C₂, C₃ / 5, C₄, h1, h2, by positivity, h4, fun α u v φ hu hv hφ hφ_maps hT ↦ ?_⟩
  have hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun 2 u v φ f) z =
        ∑ k ∈ Finset.range 5, coeffM2 u v φ k z * iteratedDeriv k f (φ z) :=
    fun f {_} hz ↦
      iteratedDeriv_two_genStevicSharmaFun_two_eq_sum hu hv hφ hφ_maps f.differentiableOn hz
  have hbdd : ∀ k ∈ Finset.range 5, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖coeffM2 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M :=
    (theorem_2_6 hu hv hφ hφ_maps).2.mp ((theorem_2_6 hu hv hφ hφ_maps).1.mp hT)
  have hres := hmain α u v φ hu hv hφ hφ_maps (coeffM2 u v φ) hderiv2 hT hbdd
  let g : ℕ → ℂ → ℝ := fun k z ↦
    (1 - ‖z‖ ^ 2) ^ α * ‖coeffM2 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k
  have hg0 : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g k z :=
    fun k z hz ↦ term_nonneg α hφ_maps (coeffM2 u v φ) k hz
  have hgbdd : ∀ k ∈ Finset.range 5, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g k z ≤ M := hbdd
  have hA_eq : (fun z ↦ (1 - ‖z‖ ^ 2) ^ α *
      (‖coeffM2 u v φ 0 z‖ + ‖coeffM2 u v φ 1 z‖ / (1 - ‖φ z‖ ^ 2) +
        ‖coeffM2 u v φ 2 z‖ / (1 - ‖φ z‖ ^ 2) ^ 2)) =
      fun z ↦ g 0 z + g 1 z + g 2 z := by
    funext z; dsimp only [g]; rw [pow_zero, div_one, pow_one]; ring
  have hB_eq : (fun z ↦ (1 - ‖z‖ ^ 2) ^ α *
      (‖coeffM2 u v φ 3 z‖ / (1 - ‖φ z‖ ^ 2) ^ 3 +
        ‖coeffM2 u v φ 4 z‖ / (1 - ‖φ z‖ ^ 2) ^ 4)) =
      fun z ↦ g 3 z + g 4 z := by
    funext z; dsimp only [g]; ring
  let maxF : ℝ := (Finset.range 5).sup' (by decide) (boundaryLimsupCoeff α φ (coeffM2 u v φ))
  have hbdd01 : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g 0 z + g 1 z ≤ M := by
    rcases hgbdd 0 (by decide) with ⟨M0, hM0⟩
    rcases hgbdd 1 (by decide) with ⟨M1, hM1⟩
    exact ⟨M0 + M1, fun z hz ↦ add_le_add (hM0 z hz) (hM1 z hz)⟩
  have hbdd012 : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g 0 z + g 1 z + g 2 z ≤ M := by
    rcases hbdd01 with ⟨M01, hM01⟩
    rcases hgbdd 2 (by decide) with ⟨M2, hM2⟩
    exact ⟨M01 + M2, fun z hz ↦ add_le_add (hM01 z hz) (hM2 z hz)⟩
  have hbdd34 : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g 3 z + g 4 z ≤ M := by
    rcases hgbdd 3 (by decide) with ⟨M3, hM3⟩
    rcases hgbdd 4 (by decide) with ⟨M4, hM4⟩
    exact ⟨M3 + M4, fun z hz ↦ add_le_add (hM3 z hz) (hM4 z hz)⟩
  have hA_nonneg : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g 0 z + g 1 z + g 2 z := fun z hz ↦
    add_nonneg (add_nonneg (hg0 0 z hz) (hg0 1 z hz)) (hg0 2 z hz)
  have hB_nonneg : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g 3 z + g 4 z := fun z hz ↦
    add_nonneg (hg0 3 z hz) (hg0 4 z hz)
  have hrhs_le : phiLimsup φ (fun z ↦ g 0 z + g 1 z + g 2 z) +
      phiLimsup φ (fun z ↦ g 3 z + g 4 z) ≤ 5 * maxF := by
    have hA1 := phiLimsup_add_le φ (fun z hz ↦ add_nonneg (hg0 0 z hz) (hg0 1 z hz)) (hg0 2)
      hbdd01 (hgbdd 2 (by decide))
    have hA0 := phiLimsup_add_le φ (hg0 0) (hg0 1) (hgbdd 0 (by decide)) (hgbdd 1 (by decide))
    have hB0 := phiLimsup_add_le φ (hg0 3) (hg0 4) (hgbdd 3 (by decide)) (hgbdd 4 (by decide))
    have hFk_le : ∀ k ∈ Finset.range 5, phiLimsup φ (g k) ≤ maxF := fun k hk ↦ by
      rw [← boundaryLimsupCoeff_def]
      exact Finset.le_sup' (boundaryLimsupCoeff α φ (coeffM2 u v φ)) hk
    linarith [hFk_le 0 (by decide), hFk_le 1 (by decide), hFk_le 2 (by decide),
      hFk_le 3 (by decide), hFk_le 4 (by decide)]
  have hmaxF_le : maxF ≤ phiLimsup φ (fun z ↦ g 0 z + g 1 z + g 2 z) +
      phiLimsup φ (fun z ↦ g 3 z + g 4 z) := by
    have hA_ge0 : 0 ≤ phiLimsup φ (fun z ↦ g 0 z + g 1 z + g 2 z) := phiLimsup_nonneg φ hA_nonneg
    have hB_ge0 : 0 ≤ phiLimsup φ (fun z ↦ g 3 z + g 4 z) := phiLimsup_nonneg φ hB_nonneg
    refine Finset.sup'_le (by decide) _ fun k hk ↦ ?_
    rw [boundaryLimsupCoeff_def]
    have hk_lt : k < 5 := Finset.mem_range.mp hk
    interval_cases k
    · exact (phiLimsup_mono φ (hg0 0) hA_nonneg hbdd012
        fun z hz ↦ by linarith [hg0 1 z hz, hg0 2 z hz]).trans (by linarith)
    · exact (phiLimsup_mono φ (hg0 1) hA_nonneg hbdd012
        fun z hz ↦ by linarith [hg0 0 z hz, hg0 2 z hz]).trans (by linarith)
    · exact (phiLimsup_mono φ (hg0 2) hA_nonneg hbdd012
        fun z hz ↦ by linarith [hg0 0 z hz, hg0 1 z hz]).trans (by linarith)
    · exact (phiLimsup_mono φ (hg0 3) hB_nonneg hbdd34
        fun z hz ↦ by linarith [hg0 4 z hz]).trans (by linarith)
    · exact (phiLimsup_mono φ (hg0 4) hB_nonneg hbdd34
        fun z hz ↦ by linarith [hg0 3 z hz]).trans (by linarith)
  dsimp only
  rw [hA_eq, hB_eq]
  refine ⟨hres.1, hres.2.1, ?_, ?_⟩
  · calc
      C₃ / 5 * (phiLimsup φ (fun z ↦ g 0 z + g 1 z + g 2 z) +
          phiLimsup φ (fun z ↦ g 3 z + g 4 z))
          ≤ C₃ / 5 * (5 * maxF) := mul_le_mul_of_nonneg_left hrhs_le (by positivity)
      _ = C₃ * maxF := by ring
      _ ≤ (genStevicSharmaCLM hT).essentialNorm := hres.2.2.1
  · exact hres.2.2.2.trans (mul_le_mul_of_nonneg_left hmaxF_le h4.le)

/-! ## Theorem 3.3: Counterexample to Unweighted Literal Form & Sharp Repair -/

private lemma iteratedDeriv2_m1_on_minimalMoebius {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : MinimalMoebiusSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (genStevicSharmaFun 1 u v φ f) z =
      ∑ k ∈ Finset.range 4, coeffM1 u v φ k z * iteratedDeriv k f (φ z) :=
  iteratedDeriv_two_genStevicSharmaFun_one_eq_sum hu hv hφ hφ_maps f.differentiableOn hz

/-- **Theorem 3.3 (Sharp Repair)** (`\label{th112z}`, `main.tex:421-428`):
Restoring the missing weight $(1 - |z|^2)^\alpha$ on the first $\limsup$ in `main.tex:425`
(matching Theorem 2.7 at `main.tex:310` and Theorem 3.2 at `main.tex:417`), there exist universal
positive constants $C_1, C_2, C_3, C_4 > 0$ such that for all $\alpha \in \mathbb{R}$ (in
particular $\alpha > 0$), all $u, v, \varphi \in H(\mathbb{D})$ with
$\varphi : \mathbb{D} \to \mathbb{D}$, and every bounded operator
$T_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$,
$$\|T_{u,v,\varphi}\|_e \approx \max_{1 \le j \le 4}
    \limsup_{|a| \to 1} \|T_{u,v,\varphi} f_{j,a}\|_{\mathcal{Z}_\alpha}
  \approx \limsup_{|\varphi(z)| \to 1} (1 - |z|^2)^\alpha
    \left(|u''(z)| + \frac{|(2u'\varphi' + u\varphi'' + v'')(z)|}{1 - |\varphi(z)|^2}\right)
  + \limsup_{|\varphi(z)| \to 1} (1 - |z|^2)^\alpha
    \left(\frac{|(u\varphi'^2 + 2v'\varphi' + v\varphi'')(z)|}{(1 - |\varphi(z)|^2)^2} +
      \frac{|(v\varphi'^2)(z)|}{(1 - |\varphi(z)|^2)^3}\right).$$ -/
theorem theorem_3_3 :
    ∃ (C₁ C₂ C₃ C₄ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
      ∀ (α : ℝ) (u v φ : ℂ → ℂ),
        DifferentiableOn ℂ u (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ v (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ φ (ball (0 : ℂ) 1) →
        MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) →
        ∀ (hT : IsBoundedGenStevicSharma α 1 u v φ),
          let maxE := (Finset.Icc 1 4).sup' (by decide) (boundaryLimsupE α 1 u v φ)
          let rhs :=
            phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α *
              (‖coeffM1 u v φ 0 z‖ + ‖coeffM1 u v φ 1 z‖ / (1 - ‖φ z‖ ^ 2))) +
            phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α *
              (‖coeffM1 u v φ 2 z‖ / (1 - ‖φ z‖ ^ 2) ^ 2 +
                ‖coeffM1 u v φ 3 z‖ / (1 - ‖φ z‖ ^ 2) ^ 3))
          C₁ * maxE ≤ (genStevicSharmaCLM hT).essentialNorm ∧
          (genStevicSharmaCLM hT).essentialNorm ≤ C₂ * maxE ∧
          C₃ * rhs ≤ (genStevicSharmaCLM hT).essentialNorm ∧
          (genStevicSharmaCLM hT).essentialNorm ≤ C₄ * rhs := by
  obtain ⟨C₁, C₂, C₃, C₄, h1, h2, h3, h4, hmain⟩ :=
    essentialNorm_equiv_engine 1 4 (Finset.range 4) (by decide) (Finset.card_range 4) (by decide)
  refine ⟨C₁, C₂, C₃ / 4, C₄, h1, h2, by positivity, h4, fun α u v φ hu hv hφ hφ_maps hT ↦ ?_⟩
  have hbdd : ∀ k ∈ Finset.range 4, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖coeffM1 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M :=
    (theorem_2_7 hu hv hφ hφ_maps).2.mp ((theorem_2_7 hu hv hφ hφ_maps).1.mp hT)
  have hres := hmain α u v φ hu hv hφ hφ_maps (coeffM1 u v φ)
    (iteratedDeriv2_m1_on_minimalMoebius hu hv hφ hφ_maps) hT hbdd
  let g : ℕ → ℂ → ℝ := fun k z ↦
    (1 - ‖z‖ ^ 2) ^ α * ‖coeffM1 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k
  have hg0 : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g k z :=
    fun k z hz ↦ term_nonneg α hφ_maps (coeffM1 u v φ) k hz
  have hgbdd : ∀ k ∈ Finset.range 4, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g k z ≤ M := hbdd
  have hA_eq : (fun z ↦ (1 - ‖z‖ ^ 2) ^ α *
      (‖coeffM1 u v φ 0 z‖ + ‖coeffM1 u v φ 1 z‖ / (1 - ‖φ z‖ ^ 2))) =
      fun z ↦ g 0 z + g 1 z := by
    funext z; dsimp only [g]; rw [pow_zero, div_one, pow_one]; ring
  have hB_eq : (fun z ↦ (1 - ‖z‖ ^ 2) ^ α *
      (‖coeffM1 u v φ 2 z‖ / (1 - ‖φ z‖ ^ 2) ^ 2 +
        ‖coeffM1 u v φ 3 z‖ / (1 - ‖φ z‖ ^ 2) ^ 3)) =
      fun z ↦ g 2 z + g 3 z := by
    funext z; dsimp only [g]; ring
  let maxF : ℝ := (Finset.range 4).sup' (by decide) (boundaryLimsupCoeff α φ (coeffM1 u v φ))
  have hbdd01 : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g 0 z + g 1 z ≤ M := by
    rcases hgbdd 0 (by decide) with ⟨M0, hM0⟩
    rcases hgbdd 1 (by decide) with ⟨M1, hM1⟩
    exact ⟨M0 + M1, fun z hz ↦ add_le_add (hM0 z hz) (hM1 z hz)⟩
  have hbdd23 : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g 2 z + g 3 z ≤ M := by
    rcases hgbdd 2 (by decide) with ⟨M2, hM2⟩
    rcases hgbdd 3 (by decide) with ⟨M3, hM3⟩
    exact ⟨M2 + M3, fun z hz ↦ add_le_add (hM2 z hz) (hM3 z hz)⟩
  have hA_nonneg : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g 0 z + g 1 z := fun z hz ↦
    add_nonneg (hg0 0 z hz) (hg0 1 z hz)
  have hB_nonneg : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g 2 z + g 3 z := fun z hz ↦
    add_nonneg (hg0 2 z hz) (hg0 3 z hz)
  have hrhs_le : phiLimsup φ (fun z ↦ g 0 z + g 1 z) +
      phiLimsup φ (fun z ↦ g 2 z + g 3 z) ≤ 4 * maxF := by
    have hA0 := phiLimsup_add_le φ (hg0 0) (hg0 1) (hgbdd 0 (by decide)) (hgbdd 1 (by decide))
    have hB0 := phiLimsup_add_le φ (hg0 2) (hg0 3) (hgbdd 2 (by decide)) (hgbdd 3 (by decide))
    have hFk_le : ∀ k ∈ Finset.range 4, phiLimsup φ (g k) ≤ maxF := fun k hk ↦ by
      rw [← boundaryLimsupCoeff_def]
      exact Finset.le_sup' (boundaryLimsupCoeff α φ (coeffM1 u v φ)) hk
    linarith [hFk_le 0 (by decide), hFk_le 1 (by decide), hFk_le 2 (by decide),
      hFk_le 3 (by decide)]
  have hmaxF_le : maxF ≤ phiLimsup φ (fun z ↦ g 0 z + g 1 z) +
      phiLimsup φ (fun z ↦ g 2 z + g 3 z) := by
    have hA_ge0 : 0 ≤ phiLimsup φ (fun z ↦ g 0 z + g 1 z) := phiLimsup_nonneg φ hA_nonneg
    have hB_ge0 : 0 ≤ phiLimsup φ (fun z ↦ g 2 z + g 3 z) := phiLimsup_nonneg φ hB_nonneg
    refine Finset.sup'_le (by decide) _ fun k hk ↦ ?_
    rw [boundaryLimsupCoeff_def]
    have hk_lt : k < 4 := Finset.mem_range.mp hk
    interval_cases k
    · exact (phiLimsup_mono φ (hg0 0) hA_nonneg hbdd01
        fun z hz ↦ by linarith [hg0 1 z hz]).trans (by linarith)
    · exact (phiLimsup_mono φ (hg0 1) hA_nonneg hbdd01
        fun z hz ↦ by linarith [hg0 0 z hz]).trans (by linarith)
    · exact (phiLimsup_mono φ (hg0 2) hB_nonneg hbdd23
        fun z hz ↦ by linarith [hg0 3 z hz]).trans (by linarith)
    · exact (phiLimsup_mono φ (hg0 3) hB_nonneg hbdd23
        fun z hz ↦ by linarith [hg0 2 z hz]).trans (by linarith)
  dsimp only
  rw [hA_eq, hB_eq]
  refine ⟨hres.1, hres.2.1, ?_, ?_⟩
  · calc
      C₃ / 4 * (phiLimsup φ (fun z ↦ g 0 z + g 1 z) + phiLimsup φ (fun z ↦ g 2 z + g 3 z))
          ≤ C₃ / 4 * (4 * maxF) := mul_le_mul_of_nonneg_left hrhs_le (by positivity)
      _ = C₃ * maxF := by ring
      _ ≤ (genStevicSharmaCLM hT).essentialNorm := hres.2.2.1
  · exact hres.2.2.2.trans (mul_le_mul_of_nonneg_left hmaxF_le h4.le)

/-- **Source Discrepancy Counterexample for Literal Theorem 3.3** (`\label{th112z}`,
`main.tex:421-428`):
Because `main.tex:425` omits the weight $(1 - |z|^2)^\alpha$ on the first $\limsup$, the literal
formula fails: for $\alpha = 4 > 0$, $u(z) = z^2$, $v(z) = -\frac{2}{3} z^3$, and $\varphi(z) = z$,
the operator $T_{u,v,\varphi} : B_1 \to \mathcal{Z}_4$ is bounded and compact
($\|T_{u,v,\varphi}\|_e = 0$), whereas the unweighted literal right-hand side of `main.tex:425-426`
equals $2 > 0$. -/
theorem theorem_3_3_unweighted_counterexample :
    ∃ (α : ℝ) (u v φ : ℂ → ℂ),
      0 < α ∧
      DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ v (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      ∃ (hT : IsBoundedGenStevicSharma α 1 u v φ),
        (genStevicSharmaCLM hT).essentialNorm = 0 ∧
        phiLimsup φ (fun z ↦ ‖coeffM1 u v φ 0 z‖ +
          ‖coeffM1 u v φ 1 z‖ / (1 - ‖φ z‖ ^ 2)) +
        phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α *
          (‖coeffM1 u v φ 2 z‖ / (1 - ‖φ z‖ ^ 2) ^ 2 +
            ‖coeffM1 u v φ 3 z‖ / (1 - ‖φ z‖ ^ 2) ^ 3)) = 2 := by
  let u : ℂ → ℂ := fun z ↦ z ^ 2
  let v : ℂ → ℂ := fun z ↦ (-(2 / 3 : ℂ)) * z ^ 3
  let φ : ℂ → ℂ := id
  have hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := (differentiableOn_id.pow 2)
  have hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).mul (differentiableOn_id.pow 3)
  have hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := differentiableOn_id
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := mapsTo_id _
  have hu1 : deriv u = fun z ↦ 2 * z := by
    ext z; dsimp only [u]; simp
  have hu2 : iteratedDeriv 2 u = fun _ ↦ 2 := by
    ext z; rw [iteratedDeriv_succ, iteratedDeriv_one, hu1]; simp
  have hv1 : deriv v = fun z ↦ (-2 : ℂ) * z ^ 2 := by
    ext z; dsimp only [v]
    have hd := ((hasDerivAt_pow 3 z).const_mul (-(2 / 3 : ℂ))).deriv
    rw [hd]; ring
  have hv2 : iteratedDeriv 2 v = fun z ↦ (-4 : ℂ) * z := by
    ext z; rw [iteratedDeriv_succ, iteratedDeriv_one, hv1]
    have hd := ((hasDerivAt_pow 2 z).const_mul (-2 : ℂ)).deriv
    rw [hd]; ring
  have hφ1 : deriv φ = fun _ ↦ 1 := deriv_id'
  have hφ2 : iteratedDeriv 2 φ = fun _ ↦ 0 := by
    ext z; rw [iteratedDeriv_succ, iteratedDeriv_one, hφ1, deriv_const]
  have hM0 : ∀ z, coeffM1 u v φ 0 z = 2 := fun z ↦ by simp [hu2]
  have hM1 : ∀ z, coeffM1 u v φ 1 z = 0 := fun z ↦ by
    simp [hu1, hφ1, hφ2, hv2]; ring
  have hM2 : ∀ z, coeffM1 u v φ 2 z = (-3 : ℂ) * z ^ 2 := fun z ↦ by
    simp [u, hφ1, hv1, hφ2]; ring
  have hM3 : ∀ z, coeffM1 u v φ 3 z = (-(2 / 3 : ℂ)) * z ^ 3 := fun z ↦ by
    simp [v, hφ1]
  have hbound_k : ∀ k ∈ Finset.range 4, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ (4 : ℝ) * ‖coeffM1 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤
        3 * (1 - ‖z‖ ^ 2) := by
    intro k hk z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1z_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
    have hrpow4 : (1 - ‖z‖ ^ 2) ^ (4 : ℝ) = (1 - ‖z‖ ^ 2) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hk_lt : k < 4 := Finset.mem_range.mp hk
    dsimp only [φ, id]
    rw [hrpow4]
    interval_cases k
    · rw [hM0 z, pow_zero, div_one, Complex.norm_ofNat]
      have hcube : (1 - ‖z‖ ^ 2) ^ 3 ≤ 1 := pow_le_one₀ h1z_pos.le h1z_le
      have hpow : (1 - ‖z‖ ^ 2) ^ 4 = (1 - ‖z‖ ^ 2) ^ 3 * (1 - ‖z‖ ^ 2) := by ring
      rw [hpow]
      nlinarith
    · rw [hM1 z, norm_zero, mul_zero, zero_div]
      linarith
    · rw [hM2 z, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
      have hnz : (1 - ‖z‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1z_pos.ne'
      have hsimp : (1 - ‖z‖ ^ 2) ^ 4 * (3 * ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 =
          3 * ‖z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 := by field_simp [hnz]
      rw [hsimp]
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      have hsq : (1 - ‖z‖ ^ 2) ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith
      nlinarith
    · rw [hM3 z, norm_mul, norm_neg, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, norm_pow]
      have hnz : (1 - ‖z‖ ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 h1z_pos.ne'
      have hsimp : (1 - ‖z‖ ^ 2) ^ 4 * (2 / 3 * ‖z‖ ^ 3) / (1 - ‖z‖ ^ 2) ^ 3 =
          (2 / 3) * ‖z‖ ^ 3 * (1 - ‖z‖ ^ 2) := by field_simp [hnz]
      rw [hsimp]
      have hz3 : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_lt.le
      nlinarith
  have hT : IsBoundedGenStevicSharma 4 1 u v φ := by
    refine ((theorem_2_7 hu hv hφ hφ_maps).1.mpr ((theorem_2_7 hu hv hφ hφ_maps).2.mpr ?_))
    intro k hk
    refine ⟨3, fun z hz ↦ (hbound_k k hk z hz).trans ?_⟩
    nlinarith [sq_nonneg ‖z‖]
  have hFk_zero : ∀ k ∈ Finset.range 4, boundaryLimsupCoeff 4 φ (coeffM1 u v φ) k = 0 := by
    intro k hk
    rw [boundaryLimsupCoeff_def, phiLimsup_eq_zero_iff φ (fun z hz ↦ term_nonneg 4 hφ_maps _ k hz)]
    · intro ε hε
      let R : ℝ := max 0 (1 - ε / 6)
      refine ⟨R, max_lt zero_lt_one (by linarith), fun z hz hφz ↦ ?_⟩
      have h1 : 1 - ε / 6 < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hφz
      have h1z : 1 - ‖z‖ ^ 2 ≤ ε / 3 := by
        have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        nlinarith [norm_nonneg z]
      exact (hbound_k k hk z hz).trans (by linarith)
    · exact ⟨3, fun z hz ↦ (hbound_k k hk z hz).trans (by nlinarith [sq_nonneg ‖z‖])⟩
  have hess0 : (genStevicSharmaCLM hT).essentialNorm = 0 := by
    refine le_antisymm ?_ (genStevicSharmaCLM hT).essentialNorm_nonneg
    have hbdd : ∀ k ∈ Finset.range 4, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ (4 : ℝ) * ‖coeffM1 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M :=
      (theorem_2_7 hu hv hφ hφ_maps).2.mp ((theorem_2_7 hu hv hφ hφ_maps).1.mp hT)
    have hup := essentialNorm_le_sum_lemma21Const_mul_boundaryLimsupCoeff hu hv hφ hφ_maps
      (Finset.range 4) (coeffM1 u v φ)
      (iteratedDeriv2_m1_on_minimalMoebius hu hv hφ hφ_maps) hT hbdd
    have hsum0 : ∑ k ∈ Finset.range 4,
        2 * lemma21Const k * boundaryLimsupCoeff 4 φ (coeffM1 u v φ) k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [hFk_zero k hk, mul_zero]
    linarith
  have hterm1 : phiLimsup φ (fun z ↦ ‖coeffM1 u v φ 0 z‖ +
      ‖coeffM1 u v φ 1 z‖ / (1 - ‖φ z‖ ^ 2)) = 2 := by
    have hfun : (fun z ↦ ‖coeffM1 u v φ 0 z‖ + ‖coeffM1 u v φ 1 z‖ / (1 - ‖φ z‖ ^ 2)) =
        fun _ ↦ (2 : ℝ) := by
      funext z; rw [hM0 z, hM1 z, Complex.norm_ofNat, norm_zero, zero_div, add_zero]
    rw [hfun]
    apply le_antisymm
    · exact phiLimsup_le_of_forall_lt_one φ (fun _ _ ↦ by norm_num) (by norm_num)
        ⟨0, zero_lt_one, fun _ _ _ ↦ le_rfl⟩
    · refine le_phiLimsup_of_forall_phiTailSup φ fun R hR ↦ ?_
      let r : ℝ := (R + 1) / 2
      have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by dsimp only [r]; linarith [hR.1])]
        dsimp only [r]; linarith [hR.2]
      have hr_gt : R < ‖φ (r : ℂ)‖ := by
        dsimp only [φ, id]
        rw [Complex.norm_of_nonneg (by dsimp only [r]; linarith [hR.1])]
        dsimp only [r]; linarith [hR.2]
      exact le_phiTailSup ⟨2, fun _ _ ↦ le_rfl⟩ hr_ball hr_gt
  have hterm2 : phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ (4 : ℝ) *
      (‖coeffM1 u v φ 2 z‖ / (1 - ‖φ z‖ ^ 2) ^ 2 +
        ‖coeffM1 u v φ 3 z‖ / (1 - ‖φ z‖ ^ 2) ^ 3)) = 0 := by
    have hfun : (fun z ↦ (1 - ‖z‖ ^ 2) ^ (4 : ℝ) *
        (‖coeffM1 u v φ 2 z‖ / (1 - ‖φ z‖ ^ 2) ^ 2 +
          ‖coeffM1 u v φ 3 z‖ / (1 - ‖φ z‖ ^ 2) ^ 3)) =
        fun z ↦ (1 - ‖z‖ ^ 2) ^ (4 : ℝ) * ‖coeffM1 u v φ 2 z‖ / (1 - ‖φ z‖ ^ 2) ^ 2 +
          (1 - ‖z‖ ^ 2) ^ (4 : ℝ) * ‖coeffM1 u v φ 3 z‖ / (1 - ‖φ z‖ ^ 2) ^ 3 := by
      funext z; ring
    rw [hfun]
    refine le_antisymm ?_ (phiLimsup_nonneg φ fun z hz ↦
      add_nonneg (term_nonneg 4 hφ_maps _ 2 hz) (term_nonneg 4 hφ_maps _ 3 hz))
    have hadd := phiLimsup_add_le φ (fun z hz ↦ term_nonneg 4 hφ_maps _ 2 hz)
      (fun z hz ↦ term_nonneg 4 hφ_maps _ 3 hz)
      ⟨3, fun z hz ↦ (hbound_k 2 (by decide) z hz).trans (by nlinarith [sq_nonneg ‖z‖])⟩
      ⟨3, fun z hz ↦ (hbound_k 3 (by decide) z hz).trans (by nlinarith [sq_nonneg ‖z‖])⟩
    have h20 : phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ (4 : ℝ) *
        ‖coeffM1 u v φ 2 z‖ / (1 - ‖φ z‖ ^ 2) ^ 2) = 0 := by
      rw [← boundaryLimsupCoeff_def]; exact hFk_zero 2 (by decide)
    have h30 : phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ (4 : ℝ) *
        ‖coeffM1 u v φ 3 z‖ / (1 - ‖φ z‖ ^ 2) ^ 3) = 0 := by
      rw [← boundaryLimsupCoeff_def]; exact hFk_zero 3 (by decide)
    linarith
  refine ⟨4, u, v, φ, by norm_num, hu, hv, hφ, hφ_maps, hT, hess0, ?_⟩
  rw [hterm1, hterm2, add_zero]

/-- Corollary of `theorem_3_3_unweighted_counterexample`: no positive constant $C > 0$ can bound
the literal unweighted right-hand side of `main.tex:425-426` by $C \|T_{u,v,\varphi}\|_e$ across
all bounded operators $T_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ with $\alpha > 0$. -/
theorem theorem_3_3_unweighted_not_equiv :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (α : ℝ), 0 < α → ∀ (u v φ : ℂ → ℂ),
        DifferentiableOn ℂ u (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ v (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ φ (ball (0 : ℂ) 1) →
        MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) →
        ∀ (hT : IsBoundedGenStevicSharma α 1 u v φ),
          phiLimsup φ (fun z ↦ ‖coeffM1 u v φ 0 z‖ +
            ‖coeffM1 u v φ 1 z‖ / (1 - ‖φ z‖ ^ 2)) +
          phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α *
            (‖coeffM1 u v φ 2 z‖ / (1 - ‖φ z‖ ^ 2) ^ 2 +
              ‖coeffM1 u v φ 3 z‖ / (1 - ‖φ z‖ ^ 2) ^ 3)) ≤
            C * (genStevicSharmaCLM hT).essentialNorm := by
  rintro ⟨C, _, hC⟩
  obtain ⟨α, u, v, φ, hα, hu, hv, hφ, hφ_maps, hT, hess0, hrhs2⟩ :=
    theorem_3_3_unweighted_counterexample
  have hle := hC α hα u v φ hu hv hφ hφ_maps hT
  rw [hess0, mul_zero, hrhs2] at hle
  norm_num at hle

/-! ## Corollary 3.4: Compactness Characterizations -/

/-- **Corollary 3.4** (`\label{th16}`, `main.tex:430-440`):
Let $\alpha \in \mathbb{R}$ (in particular $\alpha > 0$), $u, v, \varphi \in H(\mathbb{D})$,
$\varphi : \mathbb{D} \to \mathbb{D}$, $m > 2$, and suppose
$T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is bounded. Then the following are equivalent:
- `(i)` $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is compact;
- `(ii)` $E_i = \limsup_{|a| \to 1} \|T^m_{u,v,\varphi} f_{i,a}\|_{\mathcal{Z}_\alpha} = 0$ for
  all $i \in \{1, \dots, 6\}$;
- `(iii)` $F_k = \limsup_{|\varphi(z)| \to 1}
  \frac{(1 - |z|^2)^\alpha |I_k(z)|}{(1 - |\varphi(z)|^2)^k} = 0$ for all
  $k \in \{0, 1, 2, m, m + 1, m + 2\}$. -/
theorem corollary_3_4 {α : ℝ} {m : ℕ} (hm : 2 < m) {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hT : IsBoundedGenStevicSharma α m u v φ) :
    (IsCompactOperator (genStevicSharmaCLM hT) ↔
      ∀ i ∈ Finset.Icc 1 6, boundaryLimsupE α m u v φ i = 0) ∧
    ((∀ i ∈ Finset.Icc 1 6, boundaryLimsupE α m u v φ i = 0) ↔
      ∀ k ∈ indexSetQ m, boundaryLimsupF α m u v φ k = 0) := by
  obtain ⟨C₁, C₂, C₃, C₄, hC₁, hC₂, hC₃, hC₄, hmain⟩ := theorem_3_1 hm
  obtain ⟨h1, h2, h3, h4⟩ := hmain α u v φ hu hv hφ hφ_maps hT
  have hE_iff : (genStevicSharmaCLM hT).essentialNorm = 0 ↔
      ∀ i ∈ Finset.Icc 1 6, boundaryLimsupE α m u v φ i = 0 := by
    constructor
    · intro h0 i hi
      have hle : C₁ * boundaryLimsupE α m u v φ i ≤ 0 := by
        have := mul_le_mul_of_nonneg_left (Finset.le_sup' (boundaryLimsupE α m u v φ) hi) hC₁.le
        linarith
      nlinarith [boundaryLimsupE_nonneg α m u v φ i]
    · intro hE
      have hsup0 : (Finset.Icc 1 6).sup' (by decide) (boundaryLimsupE α m u v φ) ≤ 0 :=
        Finset.sup'_le (by decide) _ fun i hi ↦ (hE i hi).le
      exact le_antisymm (by nlinarith) (genStevicSharmaCLM hT).essentialNorm_nonneg
  have hF_iff : (genStevicSharmaCLM hT).essentialNorm = 0 ↔
      ∀ k ∈ indexSetQ m, boundaryLimsupF α m u v φ k = 0 := by
    constructor
    · intro h0 k hk
      have hle : C₃ * boundaryLimsupF α m u v φ k ≤ 0 := by
        have := mul_le_mul_of_nonneg_left (Finset.le_sup' (boundaryLimsupF α m u v φ) hk) hC₃.le
        linarith
      nlinarith [boundaryLimsupF_nonneg α m (u := u) (v := v) hφ_maps k]
    · intro hF
      have hsup0 : (indexSetQ m).sup' (by simp [indexSetQ_def]) (boundaryLimsupF α m u v φ) ≤ 0 :=
        Finset.sup'_le (by simp [indexSetQ_def]) _ fun k hk ↦ (hF k hk).le
      exact le_antisymm (by nlinarith) (genStevicSharmaCLM hT).essentialNorm_nonneg
  rw [← ContinuousLinearMap.essentialNorm_eq_zero_iff]
  exact ⟨hE_iff, hE_iff.symm.trans hF_iff⟩

/-- Compactness characterization for $m = 2$ (`main.tex:441-442`, deduced from Theorem 3.2):
$T^2_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is compact iff $E_j = 0$ for
$j \in \{1, \dots, 5\}$ iff
$\limsup_{|\varphi(z)| \to 1} \frac{(1 - |z|^2)^\alpha |M_{2,k}(z)|}{(1 - |\varphi(z)|^2)^k} = 0$
for $0 \le k \le 4$. -/
theorem corollary_3_4_m2 {α : ℝ} {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hT : IsBoundedGenStevicSharma α 2 u v φ) :
    (IsCompactOperator (genStevicSharmaCLM hT) ↔
      ∀ i ∈ Finset.Icc 1 5, boundaryLimsupE α 2 u v φ i = 0) ∧
    ((∀ i ∈ Finset.Icc 1 5, boundaryLimsupE α 2 u v φ i = 0) ↔
      ∀ k ∈ Finset.range 5, boundaryLimsupCoeff α φ (coeffM2 u v φ) k = 0) := by
  obtain ⟨C₁, C₂, C₃, C₄, hC₁, hC₂, hC₃, hC₄, hmain⟩ :=
    essentialNorm_equiv_engine 2 5 (Finset.range 5) (by decide) (Finset.card_range 5) (by decide)
  have hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun 2 u v φ f) z =
        ∑ k ∈ Finset.range 5, coeffM2 u v φ k z * iteratedDeriv k f (φ z) :=
    fun f {_} hz ↦
      iteratedDeriv_two_genStevicSharmaFun_two_eq_sum hu hv hφ hφ_maps f.differentiableOn hz
  have hbdd : ∀ k ∈ Finset.range 5, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖coeffM2 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M :=
    (theorem_2_6 hu hv hφ hφ_maps).2.mp ((theorem_2_6 hu hv hφ hφ_maps).1.mp hT)
  obtain ⟨h1, h2, h3, h4⟩ := hmain α u v φ hu hv hφ hφ_maps (coeffM2 u v φ) hderiv2 hT hbdd
  have hE_iff : (genStevicSharmaCLM hT).essentialNorm = 0 ↔
      ∀ i ∈ Finset.Icc 1 5, boundaryLimsupE α 2 u v φ i = 0 := by
    constructor
    · intro h0 i hi
      have hle : C₁ * boundaryLimsupE α 2 u v φ i ≤ 0 := by
        have := mul_le_mul_of_nonneg_left (Finset.le_sup' (boundaryLimsupE α 2 u v φ) hi) hC₁.le
        linarith
      nlinarith [boundaryLimsupE_nonneg α 2 u v φ i]
    · intro hE
      have hsup0 : (Finset.Icc 1 5).sup' (by decide) (boundaryLimsupE α 2 u v φ) ≤ 0 :=
        Finset.sup'_le (by decide) _ fun i hi ↦ (hE i hi).le
      exact le_antisymm (by nlinarith) (genStevicSharmaCLM hT).essentialNorm_nonneg
  have hF_iff : (genStevicSharmaCLM hT).essentialNorm = 0 ↔
      ∀ k ∈ Finset.range 5, boundaryLimsupCoeff α φ (coeffM2 u v φ) k = 0 := by
    constructor
    · intro h0 k hk
      have hle : C₃ * boundaryLimsupCoeff α φ (coeffM2 u v φ) k ≤ 0 := by
        have := mul_le_mul_of_nonneg_left
          (Finset.le_sup' (boundaryLimsupCoeff α φ (coeffM2 u v φ)) hk) hC₃.le
        linarith
      nlinarith [boundaryLimsupCoeff_nonneg α hφ_maps (coeffM2 u v φ) k]
    · intro hF
      have hsup0 :
          (Finset.range 5).sup' (by decide) (boundaryLimsupCoeff α φ (coeffM2 u v φ)) ≤ 0 :=
        Finset.sup'_le (by decide) _ fun k hk ↦ (hF k hk).le
      exact le_antisymm (by nlinarith) (genStevicSharmaCLM hT).essentialNorm_nonneg
  rw [← ContinuousLinearMap.essentialNorm_eq_zero_iff]
  exact ⟨hE_iff, hE_iff.symm.trans hF_iff⟩

/-- Compactness characterization for $m = 1$ (`main.tex:441-442`, deduced from Theorem 3.3):
$T_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is compact iff $E_j = 0$ for
$j \in \{1, \dots, 4\}$ iff
$\limsup_{|\varphi(z)| \to 1} \frac{(1 - |z|^2)^\alpha |M_{1,k}(z)|}{(1 - |\varphi(z)|^2)^k} = 0$
for $0 \le k \le 3$. -/
theorem corollary_3_4_m1 {α : ℝ} {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hT : IsBoundedGenStevicSharma α 1 u v φ) :
    (IsCompactOperator (genStevicSharmaCLM hT) ↔
      ∀ i ∈ Finset.Icc 1 4, boundaryLimsupE α 1 u v φ i = 0) ∧
    ((∀ i ∈ Finset.Icc 1 4, boundaryLimsupE α 1 u v φ i = 0) ↔
      ∀ k ∈ Finset.range 4, boundaryLimsupCoeff α φ (coeffM1 u v φ) k = 0) := by
  obtain ⟨C₁, C₂, C₃, C₄, hC₁, hC₂, hC₃, hC₄, hmain⟩ :=
    essentialNorm_equiv_engine 1 4 (Finset.range 4) (by decide) (Finset.card_range 4) (by decide)
  have hbdd : ∀ k ∈ Finset.range 4, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖coeffM1 u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M :=
    (theorem_2_7 hu hv hφ hφ_maps).2.mp ((theorem_2_7 hu hv hφ hφ_maps).1.mp hT)
  obtain ⟨h1, h2, h3, h4⟩ := hmain α u v φ hu hv hφ hφ_maps (coeffM1 u v φ)
    (iteratedDeriv2_m1_on_minimalMoebius hu hv hφ hφ_maps) hT hbdd
  have hE_iff : (genStevicSharmaCLM hT).essentialNorm = 0 ↔
      ∀ i ∈ Finset.Icc 1 4, boundaryLimsupE α 1 u v φ i = 0 := by
    constructor
    · intro h0 i hi
      have hle : C₁ * boundaryLimsupE α 1 u v φ i ≤ 0 := by
        have := mul_le_mul_of_nonneg_left (Finset.le_sup' (boundaryLimsupE α 1 u v φ) hi) hC₁.le
        linarith
      nlinarith [boundaryLimsupE_nonneg α 1 u v φ i]
    · intro hE
      have hsup0 : (Finset.Icc 1 4).sup' (by decide) (boundaryLimsupE α 1 u v φ) ≤ 0 :=
        Finset.sup'_le (by decide) _ fun i hi ↦ (hE i hi).le
      exact le_antisymm (by nlinarith) (genStevicSharmaCLM hT).essentialNorm_nonneg
  have hF_iff : (genStevicSharmaCLM hT).essentialNorm = 0 ↔
      ∀ k ∈ Finset.range 4, boundaryLimsupCoeff α φ (coeffM1 u v φ) k = 0 := by
    constructor
    · intro h0 k hk
      have hle : C₃ * boundaryLimsupCoeff α φ (coeffM1 u v φ) k ≤ 0 := by
        have := mul_le_mul_of_nonneg_left
          (Finset.le_sup' (boundaryLimsupCoeff α φ (coeffM1 u v φ)) hk) hC₃.le
        linarith
      nlinarith [boundaryLimsupCoeff_nonneg α hφ_maps (coeffM1 u v φ) k]
    · intro hF
      have hsup0 :
          (Finset.range 4).sup' (by decide) (boundaryLimsupCoeff α φ (coeffM1 u v φ)) ≤ 0 :=
        Finset.sup'_le (by decide) _ fun k hk ↦ (hF k hk).le
      exact le_antisymm (by nlinarith) (genStevicSharmaCLM hT).essentialNorm_nonneg
  rw [← ContinuousLinearMap.essentialNorm_eq_zero_iff]
  exact ⟨hE_iff, hE_iff.symm.trans hF_iff⟩

/-! ## Remark 3.5 (`main.tex:443-445`): Weighted & Generalized Weighted Composition Operators -/

private lemma coeffI_zero_right_eq_zero {m : ℕ} (hm : 2 < m) (u φ : ℂ → ℂ) {k : ℕ}
    (hk : k ∈ ({m, m + 1, m + 2} : Finset ℕ)) (z : ℂ) :
    coeffI m u 0 φ k z = 0 := by
  have hd0 : deriv (0 : ℂ → ℂ) z = 0 := by
    change deriv (fun _ : ℂ ↦ (0 : ℂ)) z = 0; exact deriv_const z 0
  have hd20 : iteratedDeriv 2 (0 : ℂ → ℂ) z = 0 := by
    change iteratedDeriv 2 (fun _ : ℂ ↦ (0 : ℂ)) z = 0
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun _ : ℂ ↦ (0 : ℂ)) = fun _ ↦ 0 := by ext w; exact deriv_const w 0
    rw [h1, deriv_const]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · rw [coeffI_m hm, hd20]
  · rw [coeffI_m_add_one hm, hd0]; simp
  · rw [coeffI_m_add_two hm]; simp

private lemma coeffI_zero_left_eq_zero (m : ℕ) (v φ : ℂ → ℂ) {k : ℕ}
    (hk : k ∈ ({0, 1, 2} : Finset ℕ)) (z : ℂ) :
    coeffI m 0 v φ k z = 0 := by
  have hd0 : deriv (0 : ℂ → ℂ) z = 0 := by
    change deriv (fun _ : ℂ ↦ (0 : ℂ)) z = 0; exact deriv_const z 0
  have hd20 : iteratedDeriv 2 (0 : ℂ → ℂ) z = 0 := by
    change iteratedDeriv 2 (fun _ : ℂ ↦ (0 : ℂ)) z = 0
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun _ : ℂ ↦ (0 : ℂ)) = fun _ ↦ 0 := by ext w; exact deriv_const w 0
    rw [h1, deriv_const]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · rw [coeffI_zero, hd20]
  · rw [coeffI_one, hd0]; simp
  · rw [coeffI_two]; simp

/-- **Remark 3.5 (Weighted Composition Operators, $v = 0$)** (`main.tex:443-445`):
Taking $v = 0$ in Theorems 2.5, 3.1, and Corollary 3.4 gives boundedness and compactness
characterizations for the weighted composition operator $u C_\varphi = T^m_{u, 0, \varphi}$
in terms of the three coefficients $I_0, I_1, I_2$ ($k \in \{0, 1, 2\}$). -/
theorem remark_3_5_weightedComposition {α : ℝ} {m : ℕ} (hm : 2 < m) {u φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (IsBoundedGenStevicSharma α m u 0 φ ↔
      ∀ k ∈ ({0, 1, 2} : Finset ℕ), ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u 0 φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) ∧
    (∀ hT : IsBoundedGenStevicSharma α m u 0 φ,
      IsCompactOperator (genStevicSharmaCLM hT) ↔
        ∀ k ∈ ({0, 1, 2} : Finset ℕ), boundaryLimsupF α m u 0 φ k = 0) := by
  have hv0 : DifferentiableOn ℂ (0 : ℂ → ℂ) (ball (0 : ℂ) 1) := differentiableOn_const 0
  have hmem_split : ∀ k ∈ indexSetQ m,
      k ∈ ({0, 1, 2} : Finset ℕ) ∨ k ∈ ({m, m + 1, m + 2} : Finset ℕ) := by
    intro k hk
    rw [indexSetQ_def] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    tauto
  constructor
  · have hthm := (theorem_2_5_Icc (α := α) hm hu hv0 hφ hφ_maps).1.trans
      (theorem_2_5_Icc (α := α) hm hu hv0 hφ hφ_maps).2
    rw [hthm]
    constructor
    · intro h k hk
      refine h k ?_
      rw [indexSetQ_def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      tauto
    · intro h k hk
      rcases hmem_split k hk with hk1 | hk2
      · exact h k hk1
      · refine ⟨0, fun z _ ↦ ?_⟩
        rw [coeffI_zero_right_eq_zero hm u φ hk2 z, norm_zero, mul_zero, zero_div]
  · intro hT
    have hcor := (corollary_3_4 hm hu hv0 hφ hφ_maps hT).1.trans
      (corollary_3_4 hm hu hv0 hφ hφ_maps hT).2
    rw [hcor]
    constructor
    · intro h k hk
      refine h k ?_
      rw [indexSetQ_def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      tauto
    · intro h k hk
      rcases hmem_split k hk with hk1 | hk2
      · exact h k hk1
      · rw [boundaryLimsupF_def, boundaryLimsupCoeff_def]
        have hfun : (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u 0 φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k) =
            fun _ ↦ (0 : ℝ) := by
          funext z; rw [coeffI_zero_right_eq_zero hm u φ hk2 z, norm_zero, mul_zero, zero_div]
        rw [hfun]
        exact le_antisymm
          (phiLimsup_le_of_forall_lt_one φ (fun _ _ ↦ le_rfl) le_rfl
            ⟨0, zero_lt_one, fun _ _ _ ↦ le_rfl⟩)
          (phiLimsup_nonneg φ fun _ _ ↦ le_rfl)

/-- **Remark 3.5 (Generalized Weighted Composition Operators, $u = 0$)** (`main.tex:443-445`):
Taking $u = 0$ in Theorems 2.5, 3.1, and Corollary 3.4 gives boundedness and compactness
characterizations for the generalized weighted composition operator
$D^m_{\varphi, v} = T^m_{0, v, \varphi}$ ($m > 2$) in terms of the three coefficients
$I_m, I_{m+1}, I_{m+2}$ ($k \in \{m, m + 1, m + 2\}$). -/
theorem remark_3_5_genWeightedComposition {α : ℝ} {m : ℕ} (hm : 2 < m) {v φ : ℂ → ℂ}
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (IsBoundedGenStevicSharma α m 0 v φ ↔
      ∀ k ∈ ({m, m + 1, m + 2} : Finset ℕ), ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m 0 v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) ∧
    (∀ hT : IsBoundedGenStevicSharma α m 0 v φ,
      IsCompactOperator (genStevicSharmaCLM hT) ↔
        ∀ k ∈ ({m, m + 1, m + 2} : Finset ℕ), boundaryLimsupF α m 0 v φ k = 0) := by
  have hu0 : DifferentiableOn ℂ (0 : ℂ → ℂ) (ball (0 : ℂ) 1) := differentiableOn_const 0
  have hmem_split : ∀ k ∈ indexSetQ m,
      k ∈ ({0, 1, 2} : Finset ℕ) ∨ k ∈ ({m, m + 1, m + 2} : Finset ℕ) := by
    intro k hk
    rw [indexSetQ_def] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    tauto
  constructor
  · have hthm := (theorem_2_5_Icc (α := α) hm hu0 hv hφ hφ_maps).1.trans
      (theorem_2_5_Icc (α := α) hm hu0 hv hφ hφ_maps).2
    rw [hthm]
    constructor
    · intro h k hk
      refine h k ?_
      rw [indexSetQ_def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      tauto
    · intro h k hk
      rcases hmem_split k hk with hk1 | hk2
      · refine ⟨0, fun z _ ↦ ?_⟩
        rw [coeffI_zero_left_eq_zero m v φ hk1 z, norm_zero, mul_zero, zero_div]
      · exact h k hk2
  · intro hT
    have hcor := (corollary_3_4 hm hu0 hv hφ hφ_maps hT).1.trans
      (corollary_3_4 hm hu0 hv hφ hφ_maps hT).2
    rw [hcor]
    constructor
    · intro h k hk
      refine h k ?_
      rw [indexSetQ_def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      tauto
    · intro h k hk
      rcases hmem_split k hk with hk1 | hk2
      · rw [boundaryLimsupF_def, boundaryLimsupCoeff_def]
        have hfun : (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m 0 v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k) =
            fun _ ↦ (0 : ℝ) := by
          funext z; rw [coeffI_zero_left_eq_zero m v φ hk1 z, norm_zero, mul_zero, zero_div]
        rw [hfun]
        exact le_antisymm
          (phiLimsup_le_of_forall_lt_one φ (fun _ _ ↦ le_rfl) le_rfl
            ⟨0, zero_lt_one, fun _ _ _ ↦ le_rfl⟩)
          (phiLimsup_nonneg φ fun _ _ ↦ le_rfl)
      · exact h k hk2

/-! ## Joint Hypothesis Non-Vacuity Witnesses for Section 3 -/

/-- **Compact Non-Vacuity Witness for Section 3**:
For $u(z) = 1$, $v(z) = 1$, $\varphi(z) = z / 2$, $\alpha = 1$, and $m = 3$, the operator
$T^3_{u,v,\varphi} : B_1 \to \mathcal{Z}_1$ is bounded, compact, and has essential norm $0$. -/
theorem section3_compact_nonvacuous :
    ∃ (u v φ : ℂ → ℂ),
      DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ v (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      ∃ (hT : IsBoundedGenStevicSharma 1 3 u v φ),
        IsCompactOperator (genStevicSharmaCLM hT) ∧
        (genStevicSharmaCLM hT).essentialNorm = 0 := by
  let u : ℂ → ℂ := fun _ ↦ 1
  let v : ℂ → ℂ := fun _ ↦ 1
  let φ : ℂ → ℂ := fun z ↦ (2⁻¹ : ℂ) * z
  have hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := differentiableOn_const 1
  have hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1) := differentiableOn_const 1
  have hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    (differentiableOn_const (2⁻¹ : ℂ)).mul differentiableOn_id
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp only [φ]
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    linarith [norm_nonneg z]
  have hT : IsBoundedGenStevicSharma 1 3 u v φ :=
    isBoundedGenStevicSharma_const_one_half (by decide : 0 < 3)
  have hFk0 : ∀ k ∈ indexSetQ 3, boundaryLimsupF 1 3 u v φ k = 0 := by
    intro k _
    rw [boundaryLimsupF_def, boundaryLimsupCoeff_def]
    refine le_antisymm ?_ (phiLimsup_nonneg φ fun z hz ↦ term_nonneg 1 hφ_maps _ k hz)
    refine phiLimsup_le_of_forall_lt_one φ (fun z hz ↦ term_nonneg 1 hφ_maps _ k hz) le_rfl ?_
    refine ⟨1 / 2, by norm_num, fun z hz hφz ↦ ?_⟩
    have hle : ‖φ z‖ ≤ 1 / 2 := by
      dsimp only [φ]
      rw [norm_mul, norm_inv, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    linarith
  have hcomp : IsCompactOperator (genStevicSharmaCLM hT) :=
    ((corollary_3_4 (by decide : 2 < 3) hu hv hφ hφ_maps hT).1.trans
      (corollary_3_4 (by decide : 2 < 3) hu hv hφ hφ_maps hT).2).mpr hFk0
  exact ⟨u, v, φ, hu, hv, hφ, hφ_maps, hT, hcomp,
    ContinuousLinearMap.essentialNorm_eq_zero_iff.mpr hcomp⟩

/-- **Non-Compact Non-Vacuity Witness for Section 3**:
For $u(z) = 1$, $v(z) = 0$, $\varphi(z) = z$, $\alpha = 2$, and $m = 3$, the operator
$T^3_{u,v,\varphi} : B_1 \to \mathcal{Z}_2$ (the inclusion $B_1 \hookrightarrow \mathcal{Z}_2$) is
bounded with strictly positive essential norm ($0 < \|T^3_{1,0,\mathrm{id}}\|_e$), hence is not
compact. -/
theorem section3_noncompact_nonvacuous :
    ∃ (u v φ : ℂ → ℂ),
      DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ v (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      ∃ (hT : IsBoundedGenStevicSharma 2 3 u v φ),
        0 < (genStevicSharmaCLM hT).essentialNorm ∧
        ¬ IsCompactOperator (genStevicSharmaCLM hT) := by
  let u : ℂ → ℂ := fun _ ↦ 1
  let v : ℂ → ℂ := 0
  let φ : ℂ → ℂ := id
  have hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := differentiableOn_const 1
  have hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1) := differentiableOn_const 0
  have hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := differentiableOn_id
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := mapsTo_id _
  have hu1 : deriv u = fun _ ↦ 0 := by ext z; exact deriv_const z 1
  have hu2 : iteratedDeriv 2 u = fun _ ↦ 0 := by
    ext z; rw [iteratedDeriv_succ, iteratedDeriv_one, hu1, deriv_const]
  have hφ1 : deriv φ = fun _ ↦ 1 := deriv_id'
  have hφ2 : iteratedDeriv 2 φ = fun _ ↦ 0 := by
    ext z; rw [iteratedDeriv_succ, iteratedDeriv_one, hφ1, deriv_const]
  have hI0 : ∀ z, coeffI 3 u v φ 0 z = 0 := fun z ↦ by rw [coeffI_zero, hu2]
  have hI1 : ∀ z, coeffI 3 u v φ 1 z = 0 := fun z ↦ by rw [coeffI_one, hu1, hφ2]; simp
  have hI2 : ∀ z, coeffI 3 u v φ 2 z = 1 := fun z ↦ by rw [coeffI_two, hφ1]; simp [u]
  have hT : IsBoundedGenStevicSharma 2 3 u v φ := by
    refine (remark_3_5_weightedComposition (α := 2) (by decide : 2 < 3) hu hφ hφ_maps).1.mpr ?_
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨0, fun z _ ↦ by rw [hI0 z, norm_zero, mul_zero, zero_div]⟩
    · exact ⟨0, fun z _ ↦ by rw [hI1 z, norm_zero, mul_zero, zero_div]⟩
    · refine ⟨1, fun z hz ↦ ?_⟩
      have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      have hrpow2 : (1 - ‖z‖ ^ 2) ^ (2 : ℝ) = (1 - ‖z‖ ^ 2) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [φ, id]
      rw [hI2 z, norm_one, mul_one, hrpow2, div_self (pow_ne_zero 2 h1z_pos.ne')]
  have hF2 : boundaryLimsupF 2 3 u v φ 2 = 1 := by
    rw [boundaryLimsupF_def, boundaryLimsupCoeff_def]
    have hfun : ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ (2 : ℝ) * ‖coeffI 3 u v φ 2 z‖ / (1 - ‖φ z‖ ^ 2) ^ 2 = 1 := fun z hz ↦ by
      have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      have hrpow2 : (1 - ‖z‖ ^ 2) ^ (2 : ℝ) = (1 - ‖z‖ ^ 2) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [φ, id]
      rw [hI2 z, norm_one, mul_one, hrpow2, div_self (pow_ne_zero 2 h1z_pos.ne')]
    apply le_antisymm
    · exact phiLimsup_le_of_forall_lt_one φ (fun z hz ↦ term_nonneg 2 hφ_maps _ 2 hz) zero_le_one
        ⟨0, zero_lt_one, fun z hz _ ↦ (hfun z hz).le⟩
    · refine le_phiLimsup_of_forall_phiTailSup φ fun R hR ↦ ?_
      let r : ℝ := (R + 1) / 2
      have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by dsimp only [r]; linarith [hR.1])]
        dsimp only [r]; linarith [hR.2]
      have hr_gt : R < ‖φ (r : ℂ)‖ := by
        dsimp only [φ, id]
        rw [Complex.norm_of_nonneg (by dsimp only [r]; linarith [hR.1])]
        dsimp only [r]; linarith [hR.2]
      refine (hfun (r : ℂ) hr_ball).symm.trans_le ?_
      exact le_phiTailSup ⟨1, fun z hz ↦ (hfun z hz).le⟩ hr_ball hr_gt
  obtain ⟨C₁, C₂, C₃, C₄, _, _, hC₃, _, hmain⟩ := theorem_3_1 (by decide : 2 < 3)
  have hlow := (hmain 2 u v φ hu hv hφ hφ_maps hT).2.2.1
  have h1le : 1 ≤ (indexSetQ 3).sup' (by simp [indexSetQ_def]) (boundaryLimsupF 2 3 u v φ) := by
    rw [← hF2]
    exact Finset.le_sup' (boundaryLimsupF 2 3 u v φ) (by simp)
  have hpos : 0 < (genStevicSharmaCLM hT).essentialNorm := by nlinarith
  have hnotcomp : ¬ IsCompactOperator (genStevicSharmaCLM hT) := by
    rw [← ContinuousLinearMap.essentialNorm_eq_zero_iff]
    exact hpos.ne'
  exact ⟨u, v, φ, hu, hv, hφ, hφ_maps, hT, hpos, hnotcomp⟩

end

end Papers.arxiv_2210_04336
