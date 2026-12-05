module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Laurent Saloff-Coste,
   "On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential
   operators", arXiv:2206.05865, https://arxiv.org/abs/2206.05865, DOI:
   https://doi.org/10.1016/j.jde.2023.03.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05865.Defs
public import Papers.arxiv_2206_05865.Homogeneous
public import Papers.arxiv_2206_05865.HomogeneousExamples
public import Papers.arxiv_2206_05865.TechnicalEstimates
public import Papers.arxiv_2206_05865.ConvolutionBasics

/-!
# Concrete 2D Setup and Introductory Symbol `φ` (`arxiv-2206.05865`)

Formalization of the shared 2D lattice/Euclidean setup, reusable Fourier and trigonometric helpers,
and the introductory example `φ` (Example 5.5) from Randles–Saloff-Coste (`arXiv:2206.05865`),
*On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential
operators*, proved under standard Lean axioms.

## Main declarations

- `pt2`, `e2`, `motivatingSym`, `abs_fst_le_norm`, `abs_snd_le_norm`,
  `isLittleO_norm_pow_nine_motivatingSym`, `isLittleO_monomial_motivatingSym`: shared 2D
  lattice/Euclidean setup and little-o bounds relative to `P(η, ζ) = (η + ζ²)² + η⁴`.
- `sin_half_eq_zero_of_Ioc`, `four_sin_sq_half`, `sin_sq_eq_four_sin_sq_half`,
  `fourierTransform_single_pt2`, `complex_sin_of_exp`, `complex_sin_sq_of_exp`,
  `complex_four_sin_sq_half_of_exp`, `complex_sin_sq_half_of_exp`, `s2`, `s2_def`,
  `fourierTransform_s2`: reusable 2D Fourier and trigonometric helpers.
- `introPhi`, `introPhiLiteral`, `phiHatReal`, `fourierTransform_introPhi`,
  `fourierTransform_introPhiLiteral_zero_ne_one`, `phiHatReal_zero`,
  `introPhi_fourierTransform_zero`, `phiHatReal_lower_bound`, `phiHatReal_pos`,
  `phiHatReal_le_one`, `introPhi_fourierTransform_norm_le_one`,
  `introPhi_fourierTransform_unique_max`: the introductory example `φ` and its Fourier symbol `φ̂`.

## Source correspondence

- `InHomOnDiagEst_ArXiv.tex`: `eq:IntroPhi` (L126–166), Proposition 4.6, and Example 5.5
  (L1528–1584).

## Formalization Notes

- In `eq:IntroPhi` (L137, L159), `72000 ± 9024` at `∓(3, 0)` omits `i` and `1128 i` at
  `(±3, ±2)` omits `±`, giving `(fourierTransform introPhiLiteral 0).im ≠ 0`
  (`fourierTransform_introPhiLiteral_zero_ne_one`).
-/

namespace Papers.arxiv_2206_05865

open Filter Topology

public section

/-! ### 1. Shared 2D Setup and Little-o Bounds for `P(η, ζ) = (η + ζ²)² + η⁴` -/

section Shared2D

/-- Lattice point `(x, y) ∈ ℤ¹ × ℤ¹`. -/
def pt2 (x y : ℤ) : (Fin 1 → ℤ) × (Fin 1 → ℤ) := (fun _ => x, fun _ => y)

theorem pt2_def (x y : ℤ) : pt2 x y = (fun _ => x, fun _ => y) := by rfl

@[simp] theorem pt2_fst (x y : ℤ) (i : Fin 1) : (pt2 x y).1 i = x := by rfl

@[simp] theorem pt2_snd (x y : ℤ) (i : Fin 1) : (pt2 x y).2 i = y := by rfl

/-- Euclidean point `(η, ζ) ∈ ℝ¹ × ℝ¹`. -/
noncomputable def e2 (η ζ : ℝ) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.toLp 2 (fun _ => η), WithLp.toLp 2 (fun _ => ζ))

theorem e2_def (η ζ : ℝ) :
    e2 η ζ = (WithLp.toLp 2 (fun _ => η), WithLp.toLp 2 (fun _ => ζ)) := by rfl

@[simp] theorem e2_fst (η ζ : ℝ) (i : Fin 1) : (e2 η ζ).1 i = η := by rfl

@[simp] theorem e2_snd (η ζ : ℝ) (i : Fin 1) : (e2 η ζ).2 i = ζ := by rfl

/-- The motivating inhomogeneous symbol `P(η, ζ) = (η + ζ²)² + η⁴` on `ℝ¹ × ℝ¹`. -/
def motivatingSym (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (ξ.1 0 + (ξ.2 0) ^ 2) ^ 2 + (ξ.1 0) ^ 4

theorem motivatingSym_def :
    motivatingSym = fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      (ξ.1 0 + (ξ.2 0) ^ 2) ^ 2 + (ξ.1 0) ^ 4 := by rfl

@[simp] theorem motivatingSym_apply
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    motivatingSym ξ = (ξ.1 0 + (ξ.2 0) ^ 2) ^ 2 + (ξ.1 0) ^ 4 := by rfl

theorem motivatingSym_nonneg
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    0 ≤ motivatingSym ξ := by
  rw [motivatingSym_apply]; positivity

theorem motivatingSym_zero :
    motivatingSym (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 0 := by
  simp [motivatingSym_apply]

private lemma norm_euclid1_eq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (abs_nonneg _))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- Coordinate bound `|ξ.1 0| ≤ ‖ξ‖` on `ℝ¹ × ℝ¹`. -/
theorem abs_fst_le_norm (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    |ξ.1 0| ≤ ‖ξ‖ := by
  rw [← norm_euclid1_eq]; exact norm_fst_le ξ

/-- Coordinate bound `|ξ.2 0| ≤ ‖ξ‖` on `ℝ¹ × ℝ¹`. -/
theorem abs_snd_le_norm (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    |ξ.2 0| ≤ ‖ξ‖ := by
  rw [← norm_euclid1_eq]; exact norm_snd_le ξ

/-- `‖ξ‖⁹ = o(P(ξ))` as `ξ → 0` for `P(η, ζ) = (η + ζ²)² + η⁴`. -/
theorem isLittleO_norm_pow_nine_motivatingSym :
    Asymptotics.IsLittleO
      (𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (fun ξ => (‖ξ‖ ^ 9 : ℂ)) motivatingSym := by
  rw [isLittleO_iff_forall_nhds motivatingSym_nonneg]
  intro ε hε
  let r : ℝ := min (1 / 2) (ε / 16)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  refine ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun ξ hξ => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hξ
  have hnorm_lt : ‖ξ‖ < 1 / 2 := lt_of_lt_of_le hξ (min_le_left _ _)
  have hnorm_eps : ‖ξ‖ < ε / 16 := lt_of_lt_of_le hξ (min_le_right _ _)
  set η : ℝ := ξ.1 0
  set ζ : ℝ := ξ.2 0
  have hη_le : |η| ≤ 1 / 2 := (abs_fst_le_norm ξ).trans hnorm_lt.le
  have hζ_le : |ζ| ≤ 1 / 2 := (abs_snd_le_norm ξ).trans hnorm_lt.le
  have hP_lt1 : motivatingSym ξ ≤ 1 := by
    rw [motivatingSym_apply]
    have hη_b := abs_le.mp hη_le
    have hζ_b := abs_le.mp hζ_le
    have hη2 : η ^ 2 ≤ 1 / 4 := by nlinarith
    have hζ2 : ζ ^ 2 ≤ 1 / 4 := by nlinarith
    have h1 : |η + ζ ^ 2| ≤ 3 / 4 := by
      calc |η + ζ ^ 2| ≤ |η| + |ζ ^ 2| := abs_add_le _ _
        _ = |η| + ζ ^ 2 := by rw [abs_of_nonneg (sq_nonneg ζ)]
        _ ≤ 1 / 2 + 1 / 4 := by linarith
        _ = 3 / 4 := by norm_num
    have h1_b := abs_le.mp h1
    have hsq1 : (η + ζ ^ 2) ^ 2 ≤ 9 / 16 := by nlinarith
    have h4 : η ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg η]
    linarith
  have hη8 : η ^ 8 ≤ 16 * motivatingSym ξ := by
    have hη4 : η ^ 4 ≤ motivatingSym ξ := by
      rw [motivatingSym_apply]; linarith [sq_nonneg (η + ζ ^ 2)]
    nlinarith [motivatingSym_nonneg ξ, pow_nonneg (sq_nonneg η) 2]
  have hζ8 : ζ ^ 8 ≤ 16 * motivatingSym ξ := by
    by_cases hcase : |η + ζ ^ 2| ≤ ζ ^ 2 / 2
    · have h1 : ζ ^ 2 ≤ 2 * |η| := by
        have habs := abs_sub_abs_le_abs_sub (ζ ^ 2) (-η)
        rw [abs_of_nonneg (sq_nonneg ζ), abs_neg, sub_neg_eq_add, add_comm] at habs
        linarith
      have h2 : ζ ^ 4 ≤ 4 * η ^ 2 := by
        have := sq_le_sq' (by linarith [sq_nonneg ζ, abs_nonneg η]) h1
        rw [mul_pow, sq_abs] at this; linarith
      have h3 : ζ ^ 8 ≤ 16 * η ^ 4 := by nlinarith [sq_nonneg (ζ ^ 2), sq_nonneg η]
      have hη4 : η ^ 4 ≤ motivatingSym ξ := by
        rw [motivatingSym_apply]; linarith [sq_nonneg (η + ζ ^ 2)]
      linarith
    · push Not at hcase
      have h1 : ζ ^ 4 / 4 ≤ (η + ζ ^ 2) ^ 2 := by
        have := sq_le_sq' (by linarith [sq_nonneg ζ, abs_nonneg (η + ζ ^ 2)]) hcase.le
        rw [sq_abs] at this; linarith
      have h2 : ζ ^ 4 ≤ 4 * motivatingSym ξ := by
        rw [motivatingSym_apply]; nlinarith [pow_nonneg (sq_nonneg η) 2]
      nlinarith [motivatingSym_nonneg ξ, sq_nonneg (ζ ^ 2)]
  have hnorm8 : ‖ξ‖ ^ 8 ≤ 16 * motivatingSym ξ := by
    rw [Prod.norm_def, norm_euclid1_eq, norm_euclid1_eq]
    rcases max_choice |η| |ζ| with hmax | hmax
    · rw [hmax, show |η| ^ 8 = (|η| ^ 2) ^ 4 by ring, sq_abs]; convert hη8 using 1; ring
    · rw [hmax, show |ζ| ^ 8 = (|ζ| ^ 2) ^ 4 by ring, sq_abs]; convert hζ8 using 1; ring
  rw [Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc ‖ξ‖ ^ 9 = ‖ξ‖ * ‖ξ‖ ^ 8 := by ring
    _ ≤ (ε / 16) * (16 * motivatingSym ξ) :=
        mul_le_mul hnorm_eps.le hnorm8 (pow_nonneg (norm_nonneg _) 8) (by positivity)
    _ = ε * motivatingSym ξ := by ring

private lemma motivating_setup :
    let P₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun η => (η 0) ^ 2
    let P₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun η => (η 0) ^ 4
    let Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun ζ => WithLp.toLp 2 (fun _ => (ζ 0) ^ 2)
    let E₁ := diagCLM (![(1 / 2 : ℝ)])
    let E₂ := diagCLM (![(1 / 4 : ℝ)])
    let F₂ := diagCLM (![(1 / 8 : ℝ)])
    IsPositiveHomogeneous P₁ ∧ IsPositiveHomogeneous P₂ ∧
      IsNondegenerateMultivariateHomogeneous Q ∧
      E₁ ∈ ExpSet P₁ ∧ E₂ ∈ ExpSet P₂ ∧
      IsHomogeneousPair Q E₂ F₂ ∧ Commute E₁ E₂ ∧ IsContracting (E₁ - E₂) := by
  intro P₁ P₂ Q E₁ E₂ F₂
  have hE₁_c : IsContracting E₁ := isContracting_diagCLM fun i => by fin_cases i; norm_num
  have hE₂_c : IsContracting E₂ := isContracting_diagCLM fun i => by fin_cases i; norm_num
  have hF₂_c : IsContracting F₂ := isContracting_diagCLM fun i => by fin_cases i; norm_num
  have hE₁_exp : E₁ ∈ ExpSet P₁ := by
    rw [mem_expSet_iff]; intro t ht η
    change t * (η 0) ^ 2 = (oneParamGroup E₁ t η 0) ^ 2
    rw [oneParamGroup_diagCLM _ ht η 0]
    simp only [Matrix.cons_val_zero, mul_pow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul ht.le]
    norm_num
  have hE₂_exp : E₂ ∈ ExpSet P₂ := by
    rw [mem_expSet_iff]; intro t ht η
    change t * (η 0) ^ 4 = (oneParamGroup E₂ t η 0) ^ 4
    rw [oneParamGroup_diagCLM _ ht η 0]
    simp only [Matrix.cons_val_zero, mul_pow, ← Real.rpow_natCast (t ^ (1 / 4 : ℝ)),
      ← Real.rpow_mul ht.le]
    norm_num
  have hP₁ : IsPositiveHomogeneous P₁ := by
    rw [isPositiveHomogeneous_iff]
    refine ⟨((EuclideanSpace.proj (0 : Fin 1)).continuous).pow 2, ?_, E₁, hE₁_exp, hE₁_c⟩
    rw [isPositiveDefinite_iff]
    refine ⟨fun η => sq_nonneg _, fun η => ⟨fun h => ?_, fun h => by simp [P₁, h]⟩⟩
    ext i; fin_cases i; exact eq_zero_of_pow_eq_zero h
  have hP₂ : IsPositiveHomogeneous P₂ := by
    rw [isPositiveHomogeneous_iff]
    refine ⟨((EuclideanSpace.proj (0 : Fin 1)).continuous).pow 4, ?_, E₂, hE₂_exp, hE₂_c⟩
    rw [isPositiveDefinite_iff]
    refine ⟨fun η => by positivity, fun η => ⟨fun h => ?_, fun h => by simp [P₂, h]⟩⟩
    ext i; fin_cases i; exact eq_zero_of_pow_eq_zero h
  have hHom₂ : IsHomogeneousPair Q E₂ F₂ := by
    rw [isHomogeneousPair_iff]; intro t ht ζ
    ext i; fin_cases i
    change oneParamGroup E₂ t (Q ζ) 0 = (oneParamGroup F₂ t ζ 0) ^ 2
    rw [oneParamGroup_diagCLM _ ht (Q ζ) 0, oneParamGroup_diagCLM _ ht ζ 0]
    change t ^ (1 / 4 : ℝ) * (ζ 0) ^ 2 = (t ^ (1 / 8 : ℝ) * ζ 0) ^ 2
    simp only [mul_pow, ← Real.rpow_natCast (t ^ (1 / 8 : ℝ)), ← Real.rpow_mul ht.le]
    norm_num
  have hQ : IsNondegenerateMultivariateHomogeneous Q := by
    rw [isNondegenerateMultivariateHomogeneous_iff]
    refine ⟨(PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ => ((EuclideanSpace.proj (0 : Fin 1)).continuous).pow 2),
      ?_, E₂, F₂, hHom₂, hE₂_c, hF₂_c⟩
    rw [isNondegenerate_iff]
    intro ζ hζ hQ0
    apply hζ; ext i; fin_cases i
    exact eq_zero_of_pow_eq_zero (congr_arg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hQ0)
  have hcomm : Commute E₁ E₂ := commute_diagCLM _ _
  have hdiff : E₁ - E₂ = diagCLM (![(1 / 4 : ℝ)]) := by
    rw [← diagCLM_sub]; congr 1; ext i; fin_cases i; norm_num
  have hc : IsContracting (E₁ - E₂) := hdiff ▸ hE₂_c
  exact ⟨hP₁, hP₂, hQ, hE₁_exp, hE₂_exp, hHom₂, hcomm, hc⟩

/-- Every monomial `η^a ζ^b` with `2a + b > 8` is `o(P(η, ζ))` as `(η, ζ) → 0`. -/
theorem isLittleO_monomial_motivatingSym {a b : ℕ} (hab : 8 < 2 * a + b) :
    Asymptotics.IsLittleO
      (𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (fun ξ => (((ξ.1 0) ^ a * (ξ.2 0) ^ b : ℝ) : ℂ)) motivatingSym := by
  let P₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun η => (η 0) ^ 2
  let P₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun η => (η 0) ^ 4
  let Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun ζ => WithLp.toLp 2 (fun _ => (ζ 0) ^ 2)
  let E₁ := diagCLM (![(1 / 2 : ℝ)])
  let E₂ := diagCLM (![(1 / 4 : ℝ)])
  let F₂ := diagCLM (![(1 / 8 : ℝ)])
  obtain ⟨hP₁, hP₂, hQ, hE₁, hE₂, hHom₂, hcomm, hc⟩ := motivating_setup
  let R : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℂ :=
    fun ξ => (((ξ.1 0) ^ a * (ξ.2 0) ^ b : ℝ) : ℂ)
  have hR_cont : ContinuousOn R Set.univ := by
    refine Continuous.continuousOn ?_
    have h1 : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => ξ.1 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
    have h2 : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => ξ.2 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
    exact Complex.continuous_ofReal.comp ((h1.pow a).mul (h2.pow b))
  have hTFAE := rTildeVeryNice_tfae hP₁ hP₂ hQ hE₁ hE₂ hHom₂ hcomm hc isOpen_univ
    (Set.mem_univ 0) hR_cont
  have hPeq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      P₁ (p.1 + Q p.2) + P₂ p.1) = motivatingSym := by
    ext p; rfl
  rw [← hPeq]
  refine (hTFAE.out 3 1).mp ?_
  rw [isSubhomogeneous_iff]
  intro ε hε K hK
  obtain ⟨M₀, hM₀⟩ := hK.isBounded.subset_closedBall 0
  let M : ℝ := max M₀ 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  let C : ℝ := (M + M ^ 2) ^ a * M ^ b
  have hC_pos : 0 < C := by positivity
  let α : ℝ := ((2 * a + b : ℝ) - 8) / 8
  have hα_pos : 0 < α := by
    have h8 : (8 : ℝ) < (2 * a + b : ℝ) := by exact_mod_cast hab
    dsimp only [α]; linarith
  have hlim : Tendsto (fun t : ℝ => C * t ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => C * t ^ α) 0 :=
      continuousAt_const.mul (Real.continuous_rpow_const hα_pos.le).continuousAt
    simpa [Real.zero_rpow hα_pos.ne'] using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  let t₀ : ℝ := min (δ / 2) 1
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) zero_lt_one
  refine ⟨t₀, ht₀_pos, fun t ht ξ hξ => ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_le1 : t ≤ 1 := ht.2.trans (min_le_right _ _)
  have ht_lt : t < δ := lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
  have hCt_le : C * t ^ α ≤ ε := by
    have h1 := hδ ht_pos (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le
  have hnorm_ξ : ‖ξ‖ ≤ M := le_trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hM₀ hξ) (le_max_left _ _)
  have hη_le : |ξ.1 0| ≤ M := (abs_fst_le_norm ξ).trans hnorm_ξ
  have hζ_le : |ξ.2 0| ≤ M := (abs_snd_le_norm ξ).trans hnorm_ξ
  have hcoord :
      ‖(R ∘ shearMap Q) (oneParamGroup (E₁.prodMap F₂) t ξ)‖ =
        |(t ^ (1 / 2 : ℝ) * ξ.1 0 - (t ^ (1 / 8 : ℝ) * ξ.2 0) ^ 2) ^ a *
          (t ^ (1 / 8 : ℝ) * ξ.2 0) ^ b| := by
    simp only [Function.comp_apply, R, oneParamGroup_prodMap, shearMap_apply,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 : (oneParamGroup E₁ t ξ.1 - Q (oneParamGroup F₂ t ξ.2)) 0 =
        t ^ (1 / 2 : ℝ) * ξ.1 0 - (t ^ (1 / 8 : ℝ) * ξ.2 0) ^ 2 := by
      change oneParamGroup E₁ t ξ.1 0 - (oneParamGroup F₂ t ξ.2 0) ^ 2 = _
      rw [oneParamGroup_diagCLM _ ht_pos ξ.1 0, oneParamGroup_diagCLM _ ht_pos ξ.2 0]
      simp
    have h2 : oneParamGroup F₂ t ξ.2 0 = t ^ (1 / 8 : ℝ) * ξ.2 0 := by
      rw [oneParamGroup_diagCLM _ ht_pos ξ.2 0]; simp
    rw [h1, h2]
  rw [hcoord]
  have ht14_sq : t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add ht_pos]; norm_num
  have ht18_sq : (t ^ (1 / 8 : ℝ)) ^ 2 = t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
  have hfac : t ^ (1 / 2 : ℝ) * ξ.1 0 - (t ^ (1 / 8 : ℝ) * ξ.2 0) ^ 2 =
      t ^ (1 / 4 : ℝ) * (t ^ (1 / 4 : ℝ) * ξ.1 0 - (ξ.2 0) ^ 2) := by
    rw [mul_pow, ht18_sq, ← ht14_sq]; ring
  rw [hfac, mul_pow, mul_pow, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (Real.rpow_nonneg ht_pos.le _) _),
    abs_of_nonneg (pow_nonneg (Real.rpow_nonneg ht_pos.le _) _)]
  have htpow : (t ^ (1 / 4 : ℝ)) ^ a * (t ^ (1 / 8 : ℝ)) ^ b = t ^ α * t := by
    rw [← Real.rpow_natCast (t ^ (1 / 4 : ℝ)), ← Real.rpow_mul ht_pos.le,
      ← Real.rpow_natCast (t ^ (1 / 8 : ℝ)), ← Real.rpow_mul ht_pos.le,
      ← Real.rpow_add ht_pos, ← Real.rpow_add_one ht_pos.ne']
    congr 1; dsimp only [α]; ring
  have hterm1 : |(t ^ (1 / 4 : ℝ) * ξ.1 0 - (ξ.2 0) ^ 2) ^ a| ≤ (M + M ^ 2) ^ a := by
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ a
    have ht14_le1 : t ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one ht_pos.le ht_le1 (by norm_num)
    calc |t ^ (1 / 4 : ℝ) * ξ.1 0 - (ξ.2 0) ^ 2|
        ≤ |t ^ (1 / 4 : ℝ) * ξ.1 0| + |(ξ.2 0) ^ 2| := abs_sub _ _
      _ = t ^ (1 / 4 : ℝ) * |ξ.1 0| + |ξ.2 0| ^ 2 := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _), abs_pow]
      _ ≤ 1 * M + M ^ 2 := add_le_add
          (mul_le_mul ht14_le1 hη_le (abs_nonneg _) zero_le_one)
          (pow_le_pow_left₀ (abs_nonneg _) hζ_le 2)
      _ = M + M ^ 2 := by rw [one_mul]
  have hterm2 : |(ξ.2 0) ^ b| ≤ M ^ b := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hζ_le b
  calc (t ^ (1 / 4 : ℝ)) ^ a * |(t ^ (1 / 4 : ℝ) * ξ.1 0 - (ξ.2 0) ^ 2) ^ a| *
        ((t ^ (1 / 8 : ℝ)) ^ b * |(ξ.2 0) ^ b|)
      = ((t ^ (1 / 4 : ℝ)) ^ a * (t ^ (1 / 8 : ℝ)) ^ b) *
        (|(t ^ (1 / 4 : ℝ) * ξ.1 0 - (ξ.2 0) ^ 2) ^ a| * |(ξ.2 0) ^ b|) := by ring
    _ ≤ (t ^ α * t) * C := by
        rw [htpow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hterm1 hterm2 (abs_nonneg _) (by positivity)) (by positivity)
    _ = (C * t ^ α) * t := by ring
    _ ≤ ε * t := mul_le_mul_of_nonneg_right hCt_le ht_pos.le

end Shared2D

/-! ### 2. Reusable 2D Fourier-Transform and Trigonometric Helpers -/

section FourierHelpers

/-- On `(-π, π]`, `sin (x / 2) = 0` forces `x = 0`. -/
theorem sin_half_eq_zero_of_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (-Real.pi) Real.pi)
    (hsin : Real.sin (x / 2) = 0) : x = 0 := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgt : (-1 : ℤ) < k := by
    have : (-1 : ℝ) < (k : ℝ) := by nlinarith [hx.1]
    exact_mod_cast this
  have hlt : k < (1 : ℤ) := by
    have : (k : ℝ) < (1 : ℝ) := by nlinarith [hx.2]
    exact_mod_cast this
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

/-- Half-angle identity `4 sin²(t / 2) = 2 (1 - cos t)`. -/
theorem four_sin_sq_half (t : ℝ) :
    4 * Real.sin (t / 2) ^ 2 = 2 * (1 - Real.cos t) := by
  have h := Real.cos_two_mul (t / 2)
  rw [mul_div_cancel₀ t two_ne_zero] at h
  linarith [Real.sin_sq_add_cos_sq (t / 2)]

/-- Double-angle identity expressing `sin² t` in terms of `4 sin²(t / 2)`. -/
theorem sin_sq_eq_four_sin_sq_half (t : ℝ) :
    Real.sin t ^ 2 =
      4 * Real.sin (t / 2) ^ 2 - (4 * Real.sin (t / 2) ^ 2) ^ 2 / 4 := by
  have h := Real.sin_two_mul (t / 2)
  rw [mul_div_cancel₀ t two_ne_zero] at h
  have hcs := Real.sin_sq_add_cos_sq (t / 2)
  rw [h]
  nlinarith [hcs]

/-- Fourier transform of a point mass at `pt2 k m` on `ℤ¹ × ℤ¹`. -/
theorem fourierTransform_single_pt2 (k m : ℤ) (c : ℂ)
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fourierTransform (Finsupp.single (pt2 k m) c) ξ =
      c * (Complex.exp (Complex.I * (ξ.1 0 : ℂ)) ^ k *
           Complex.exp (Complex.I * (ξ.2 0 : ℂ)) ^ m) := by
  rw [fourierTransform_single, prodInner_latToEuclid, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [pt2_fst, pt2_snd, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
    mul_add, Complex.exp_add]
  congr 1
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul]
  congr 2 <;> ring

/-- Exponential formula for `(sin t : ℂ)` in terms of `exp (i t)`. -/
theorem complex_sin_of_exp (t : ℝ) :
    (Real.sin t : ℂ) =
      -Complex.I * (Complex.exp (Complex.I * (t : ℂ)) -
        (Complex.exp (Complex.I * (t : ℂ)))⁻¹) / 2 := by
  rw [Complex.ofReal_sin, Complex.sin, ← Complex.exp_neg]
  have h1 : -(t : ℂ) * Complex.I = -(Complex.I * (t : ℂ)) := by ring
  have h2 : (t : ℂ) * Complex.I = Complex.I * (t : ℂ) := by ring
  rw [h1, h2]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
  field_simp [hI]
  ring

/-- Exponential formula for `(sin t : ℂ)²` in terms of `exp (i t)`. -/
theorem complex_sin_sq_of_exp (t : ℝ) :
    ((Real.sin t : ℂ)) ^ 2 =
      -(Complex.exp (Complex.I * (t : ℂ)) -
        (Complex.exp (Complex.I * (t : ℂ)))⁻¹) ^ 2 / 4 := by
  rw [complex_sin_of_exp]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exponential formula for `(4 sin²(t / 2) : ℂ)` in terms of `exp (i t)`. -/
theorem complex_four_sin_sq_half_of_exp (t : ℝ) :
    (4 * Real.sin (t / 2) ^ 2 : ℂ) =
      2 - Complex.exp (Complex.I * (t : ℂ)) - (Complex.exp (Complex.I * (t : ℂ)))⁻¹ := by
  have hreal : (4 * Real.sin (t / 2) ^ 2 : ℝ) = 2 * (1 - Real.cos t) := four_sin_sq_half t
  have hcast : (4 * Real.sin (t / 2) ^ 2 : ℂ) = (2 * (1 - Real.cos t) : ℂ) := by
    exact_mod_cast hreal
  rw [hcast, Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg]
  have h1 : -(t : ℂ) * Complex.I = -(Complex.I * (t : ℂ)) := by ring
  have h2 : (t : ℂ) * Complex.I = Complex.I * (t : ℂ) := by ring
  rw [h1, h2]
  ring

/-- Exponential formula for `(sin (t / 2) : ℂ)²` in terms of `exp (i t)`. -/
theorem complex_sin_sq_half_of_exp (t : ℝ) :
    ((Real.sin (t / 2) : ℂ)) ^ 2 =
      (2 - Complex.exp (Complex.I * (t : ℂ)) - (Complex.exp (Complex.I * (t : ℂ)))⁻¹) / 4 := by
  have h := complex_four_sin_sq_half_of_exp t
  linear_combination h / 4

/-- Point mass `c · δ_{(k, m)}` on `ℤ¹ × ℤ¹`. -/
noncomputable def s2 (k m : ℤ) (c : ℂ) : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  Finsupp.single (pt2 k m) c

theorem s2_def (k m : ℤ) (c : ℂ) : s2 k m c = Finsupp.single (pt2 k m) c := by rfl

/-- Fourier transform of `s2 k m c` on `ℝ¹ × ℝ¹`. -/
theorem fourierTransform_s2 (k m : ℤ) (c : ℂ)
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fourierTransform (s2 k m c) ξ =
      c * (Complex.exp (Complex.I * (ξ.1 0 : ℂ)) ^ k *
           Complex.exp (Complex.I * (ξ.2 0 : ℂ)) ^ m) :=
  fourierTransform_single_pt2 k m c ξ

end FourierHelpers

/-! ### 3. Introductory Example `φ` (`introPhi`, `introPhiLiteral`, and `phiHatReal`) -/

section IntroPhi

private noncomputable def introPhi1 : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  s2 0 0 41375061 + s2 1 0 (1080000 + 969232 * Complex.I) +
  s2 (-1) 0 (1080000 - 969232 * Complex.I) + s2 2 0 (-165072) + s2 (-2) 0 (-165072) +
  s2 (-3) 0 (72000 + 9024 * Complex.I) + s2 3 0 (72000 - 9024 * Complex.I) +
  s2 4 0 (-38256) + s2 (-4) 0 (-38256)

private noncomputable def introPhi1Literal : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  s2 0 0 41375061 + s2 1 0 (1080000 + 969232 * Complex.I) +
  s2 (-1) 0 (1080000 - 969232 * Complex.I) + s2 2 0 (-165072) + s2 (-2) 0 (-165072) +
  s2 (-3) 0 (72000 + 9024) + s2 3 0 (72000 - 9024) + s2 4 0 (-38256) + s2 (-4) 0 (-38256)

private noncomputable def introPhi2 : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  s2 0 1 1228800 + s2 0 (-1) 1228800 + s2 0 2 (-286328) + s2 0 (-2) (-286328) +
  s2 0 4 (-9524) + s2 0 (-4) (-9524) + s2 0 6 2232 + s2 0 (-6) 2232 +
  s2 0 8 (-179) + s2 0 (-8) (-179)

private noncomputable def introPhi3 : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  s2 (-1) 1 (115200 * Complex.I) + s2 (-1) (-1) (115200 * Complex.I) +
  s2 1 1 (-115200 * Complex.I) + s2 1 (-1) (-115200 * Complex.I) +
  s2 (-1) 2 (6939 * Complex.I) + s2 (-1) (-2) (6939 * Complex.I) +
  s2 1 2 (-6939 * Complex.I) + s2 1 (-2) (-6939 * Complex.I) +
  s2 2 2 216 + s2 2 (-2) 216 + s2 (-2) 2 216 + s2 (-2) (-2) 216 +
  s2 3 2 (1128 * Complex.I) + s2 3 (-2) (1128 * Complex.I) +
  s2 (-3) 2 (-1128 * Complex.I) + s2 (-3) (-2) (-1128 * Complex.I) +
  s2 1 4 (1062 * Complex.I) + s2 1 (-4) (1062 * Complex.I) +
  s2 (-1) 4 (-1062 * Complex.I) + s2 (-1) (-4) (-1062 * Complex.I) +
  s2 2 4 (-54) + s2 2 (-4) (-54) + s2 (-2) 4 (-54) + s2 (-2) (-4) (-54) +
  s2 (-1) 6 (77 * Complex.I) + s2 (-1) (-6) (77 * Complex.I) +
  s2 1 6 (-77 * Complex.I) + s2 1 (-6) (-77 * Complex.I)

private noncomputable def introPhi3Literal : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  s2 (-1) 1 (115200 * Complex.I) + s2 (-1) (-1) (115200 * Complex.I) +
  s2 1 1 (-115200 * Complex.I) + s2 1 (-1) (-115200 * Complex.I) +
  s2 (-1) 2 (6939 * Complex.I) + s2 (-1) (-2) (6939 * Complex.I) +
  s2 1 2 (-6939 * Complex.I) + s2 1 (-2) (-6939 * Complex.I) +
  s2 2 2 216 + s2 2 (-2) 216 + s2 (-2) 2 216 + s2 (-2) (-2) 216 +
  s2 3 2 (1128 * Complex.I) + s2 3 (-2) (1128 * Complex.I) +
  s2 (-3) 2 (1128 * Complex.I) + s2 (-3) (-2) (1128 * Complex.I) +
  s2 1 4 (1062 * Complex.I) + s2 1 (-4) (1062 * Complex.I) +
  s2 (-1) 4 (-1062 * Complex.I) + s2 (-1) (-4) (-1062 * Complex.I) +
  s2 2 4 (-54) + s2 2 (-4) (-54) + s2 (-2) 4 (-54) + s2 (-2) (-4) (-54) +
  s2 (-1) 6 (77 * Complex.I) + s2 (-1) (-6) (77 * Complex.I) +
  s2 1 6 (-77 * Complex.I) + s2 1 (-6) (-77 * Complex.I)

/-- The repaired introductory example `φ : ℤ² → ℂ` (with the two typographical fixes:
`72000 ± 9024 i` at `∓(3, 0)` and `± 1128 i` at `(±3, ±2)`). -/
noncomputable def introPhi : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  ((3840000 : ℂ)⁻¹) •
    (((12 : ℂ)⁻¹) • introPhi1 + ((8 : ℂ)⁻¹) • introPhi2 + ((3 : ℂ)⁻¹) • introPhi3)

/-- The literal printed formula for the introductory example `φ : ℤ² → ℂ`. -/
noncomputable def introPhiLiteral : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  ((3840000 : ℂ)⁻¹) •
    (((12 : ℂ)⁻¹) • introPhi1Literal + ((8 : ℂ)⁻¹) • introPhi2 +
      ((3 : ℂ)⁻¹) • introPhi3Literal)

/-- Exact real-valued Fourier symbol `φ̂(η, ζ)` of the introductory example `φ`. -/
noncomputable def phiHatReal (η ζ : ℝ) : ℝ :=
  (100 - (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 -
    (797 / 600) * Real.sin η ^ 4 - 10 * Real.sin (η / 2) ^ 6 -
    (1 / 6) * Real.sin ζ ^ 6 - (179 / 1200) * Real.sin ζ ^ 8 -
    (1 / 6) * Real.sin η * Real.sin ζ ^ 4 - (77 / 900) * Real.sin η * Real.sin ζ ^ 6 -
    (47 / 150) * Real.sin ζ ^ 2 * Real.sin η ^ 3 +
    (3 / 100) * Real.sin η ^ 2 * Real.sin ζ ^ 4) / 100

theorem phiHatReal_def :
    phiHatReal = fun η ζ =>
      (100 - (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 -
        (797 / 600) * Real.sin η ^ 4 - 10 * Real.sin (η / 2) ^ 6 -
        (1 / 6) * Real.sin ζ ^ 6 - (179 / 1200) * Real.sin ζ ^ 8 -
        (1 / 6) * Real.sin η * Real.sin ζ ^ 4 - (77 / 900) * Real.sin η * Real.sin ζ ^ 6 -
        (47 / 150) * Real.sin ζ ^ 2 * Real.sin η ^ 3 +
        (3 / 100) * Real.sin η ^ 2 * Real.sin ζ ^ 4) / 100 := by rfl

theorem phiHatReal_apply (η ζ : ℝ) :
    phiHatReal η ζ =
      (100 - (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 -
        (797 / 600) * Real.sin η ^ 4 - 10 * Real.sin (η / 2) ^ 6 -
        (1 / 6) * Real.sin ζ ^ 6 - (179 / 1200) * Real.sin ζ ^ 8 -
        (1 / 6) * Real.sin η * Real.sin ζ ^ 4 - (77 / 900) * Real.sin η * Real.sin ζ ^ 6 -
        (47 / 150) * Real.sin ζ ^ 2 * Real.sin η ^ 3 +
        (3 / 100) * Real.sin η ^ 2 * Real.sin ζ ^ 4) / 100 := by rfl

/-- Exact Fourier transform identity for the introductory example `φ`. -/
theorem fourierTransform_introPhi
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fourierTransform introPhi ξ = (phiHatReal (ξ.1 0) (ξ.2 0) : ℂ) := by
  set η : ℝ := ξ.1 0
  set ζ : ℝ := ξ.2 0
  set z : ℂ := Complex.exp (Complex.I * (η : ℂ))
  set w : ℂ := Complex.exp (Complex.I * (ζ : ℂ))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hL : fourierTransform introPhi ξ =
      (3840000 : ℂ)⁻¹ *
        ((12 : ℂ)⁻¹ *
          ((41375061 : ℂ) + (1080000 + 969232 * Complex.I) * z +
            (1080000 - 969232 * Complex.I) * z⁻¹ + (-165072 : ℂ) * z ^ 2 +
            (-165072 : ℂ) * (z ^ 2)⁻¹ + (72000 + 9024 * Complex.I) * (z ^ 3)⁻¹ +
            (72000 - 9024 * Complex.I) * z ^ 3 + (-38256 : ℂ) * z ^ 4 +
            (-38256 : ℂ) * (z ^ 4)⁻¹) +
        (8 : ℂ)⁻¹ *
          ((1228800 : ℂ) * w + (1228800 : ℂ) * w⁻¹ + (-286328 : ℂ) * w ^ 2 +
            (-286328 : ℂ) * (w ^ 2)⁻¹ + (-9524 : ℂ) * w ^ 4 + (-9524 : ℂ) * (w ^ 4)⁻¹ +
            (2232 : ℂ) * w ^ 6 + (2232 : ℂ) * (w ^ 6)⁻¹ + (-179 : ℂ) * w ^ 8 +
            (-179 : ℂ) * (w ^ 8)⁻¹) +
        (3 : ℂ)⁻¹ *
          ((115200 * Complex.I) * (z⁻¹ * w) + (115200 * Complex.I) * (z⁻¹ * w⁻¹) +
            (-115200 * Complex.I) * (z * w) + (-115200 * Complex.I) * (z * w⁻¹) +
            (6939 * Complex.I) * (z⁻¹ * w ^ 2) + (6939 * Complex.I) * (z⁻¹ * (w ^ 2)⁻¹) +
            (-6939 * Complex.I) * (z * w ^ 2) + (-6939 * Complex.I) * (z * (w ^ 2)⁻¹) +
            (216 : ℂ) * (z ^ 2 * w ^ 2) + (216 : ℂ) * (z ^ 2 * (w ^ 2)⁻¹) +
            (216 : ℂ) * ((z ^ 2)⁻¹ * w ^ 2) + (216 : ℂ) * ((z ^ 2)⁻¹ * (w ^ 2)⁻¹) +
            (1128 * Complex.I) * (z ^ 3 * w ^ 2) + (1128 * Complex.I) * (z ^ 3 * (w ^ 2)⁻¹) +
            (-1128 * Complex.I) * ((z ^ 3)⁻¹ * w ^ 2) +
            (-1128 * Complex.I) * ((z ^ 3)⁻¹ * (w ^ 2)⁻¹) +
            (1062 * Complex.I) * (z * w ^ 4) + (1062 * Complex.I) * (z * (w ^ 4)⁻¹) +
            (-1062 * Complex.I) * (z⁻¹ * w ^ 4) + (-1062 * Complex.I) * (z⁻¹ * (w ^ 4)⁻¹) +
            (-54 : ℂ) * (z ^ 2 * w ^ 4) + (-54 : ℂ) * (z ^ 2 * (w ^ 4)⁻¹) +
            (-54 : ℂ) * ((z ^ 2)⁻¹ * w ^ 4) + (-54 : ℂ) * ((z ^ 2)⁻¹ * (w ^ 4)⁻¹) +
            (77 * Complex.I) * (z⁻¹ * w ^ 6) + (77 * Complex.I) * (z⁻¹ * (w ^ 6)⁻¹) +
            (-77 * Complex.I) * (z * w ^ 6) + (-77 * Complex.I) * (z * (w ^ 6)⁻¹))) := by
    simp only [introPhi, introPhi1, introPhi2, introPhi3, fourierTransform_smul,
      fourierTransform_add, fourierTransform_s2, zpow_neg, zpow_ofNat, pow_zero, pow_one,
      mul_one, one_mul]
    rfl
  have hsη : (Real.sin η : ℂ) = -Complex.I * (z - z⁻¹) / 2 := complex_sin_of_exp η
  have hsη2 : (Real.sin η : ℂ) ^ 2 = -(z - z⁻¹) ^ 2 / 4 := complex_sin_sq_of_exp η
  have hsζ2 : (Real.sin ζ : ℂ) ^ 2 = -(w - w⁻¹) ^ 2 / 4 := complex_sin_sq_of_exp ζ
  have hbζ : (4 * Real.sin (ζ / 2) ^ 2 : ℂ) = 2 - w - w⁻¹ :=
    complex_four_sin_sq_half_of_exp ζ
  have hdη : (Real.sin (η / 2) : ℂ) ^ 2 = (2 - z - z⁻¹) / 4 := complex_sin_sq_half_of_exp η
  have hR : (phiHatReal η ζ : ℂ) =
      (100 - ((Real.sin η : ℂ) ^ 2 + 2 * (Real.sin η : ℂ) * (4 * Real.sin (ζ / 2) ^ 2 : ℂ) +
        (4 * Real.sin (ζ / 2) ^ 2 : ℂ) ^ 2) -
      (797 / 600 : ℂ) * ((Real.sin η : ℂ) ^ 2) ^ 2 -
      10 * ((Real.sin (η / 2) : ℂ) ^ 2) ^ 3 -
      (1 / 6 : ℂ) * ((Real.sin ζ : ℂ) ^ 2) ^ 3 -
      (179 / 1200 : ℂ) * ((Real.sin ζ : ℂ) ^ 2) ^ 4 -
      (1 / 6 : ℂ) * (Real.sin η : ℂ) * ((Real.sin ζ : ℂ) ^ 2) ^ 2 -
      (77 / 900 : ℂ) * (Real.sin η : ℂ) * ((Real.sin ζ : ℂ) ^ 2) ^ 3 -
      (47 / 150 : ℂ) * ((Real.sin ζ : ℂ) ^ 2) * ((Real.sin η : ℂ) * ((Real.sin η : ℂ) ^ 2)) +
      (3 / 100 : ℂ) * ((Real.sin η : ℂ) ^ 2) * ((Real.sin ζ : ℂ) ^ 2) ^ 2) / 100 := by
    rw [phiHatReal_apply]; push_cast; ring
  rw [hL, hR, hsη2, hsζ2, hsη, hbζ, hdη]
  field_simp [hz, hw]
  ring

/-- Counterexample for the literal printed formula `introPhiLiteral`: at `ξ = 0`, its Fourier
transform has nonzero imaginary part `47 / 120000`, so `φ̂_literal(0) ≠ 1`. -/
theorem fourierTransform_introPhiLiteral_zero_ne_one :
    fourierTransform introPhiLiteral 0 ≠ 1 := by
  have hval : fourierTransform introPhiLiteral 0 = 1 + (47 / 120000 : ℂ) * Complex.I := by
    simp only [introPhiLiteral, introPhi1Literal, introPhi2, introPhi3Literal,
      fourierTransform_smul, fourierTransform_add, fourierTransform_s2]
    simp only [Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_zpow, mul_one]
    ring
  rw [hval]
  intro heq
  have him := congr_arg Complex.im heq
  norm_num at him

@[simp] theorem phiHatReal_zero : phiHatReal 0 0 = 1 := by
  rw [phiHatReal_apply]; norm_num

theorem introPhi_fourierTransform_zero : fourierTransform introPhi 0 = 1 := by
  rw [fourierTransform_introPhi]; simp [phiHatReal_zero]

/-- Explicit global lower bound on `100 * (1 - phiHatReal η ζ)` showing `phiHatReal ≤ 1`
everywhere with equality iff `sin η + 4 sin²(ζ/2) = 0` and `sin(η/2) = 0`. -/
theorem phiHatReal_lower_bound (η ζ : ℝ) :
    (2 / 3) * (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 +
      (1 / 2) * Real.sin η ^ 4 + 10 * Real.sin (η / 2) ^ 6 +
      (1 / 50) * Real.sin ζ ^ 8 ≤ 100 * (1 - phiHatReal η ζ) := by
  set a : ℝ := Real.sin η
  set b : ℝ := 4 * Real.sin (ζ / 2) ^ 2
  set s : ℝ := Real.sin ζ ^ 2
  set d : ℝ := Real.sin (η / 2) ^ 2
  set u : ℝ := a + b
  have hs_eq : s = b - b ^ 2 / 4 := sin_sq_eq_four_sin_sq_half ζ
  have hs_nn : 0 ≤ s := sq_nonneg _
  have hs_le1 : s ≤ 1 := Real.sin_sq_le_one ζ
  have h1 : (1 / 6) * s ^ 3 + (1 / 6) * a * s ^ 2 =
      (1 / 6) * s ^ 2 * u - (1 / 24) * b ^ 2 * s ^ 2 := by
    rw [hs_eq]; dsimp only [u]; ring
  have h2 : -(1 / 4) * u ^ 2 - (1 / 36) * s ^ 4 ≤ (1 / 6) * s ^ 2 * u := by
    nlinarith [sq_nonneg (u / 2 + s ^ 2 / 6)]
  have h3 : -(1 / 12) * u ^ 2 - (1 / 24) * a ^ 4 - (1 / 24) * s ^ 4 ≤
      -(1 / 24) * b ^ 2 * s ^ 2 := by
    have hb_eq : b = u - a := by dsimp only [u]; ring
    have hba : b ^ 2 ≤ 2 * u ^ 2 + 2 * a ^ 2 := by rw [hb_eq]; nlinarith [sq_nonneg (u + a)]
    have hba_s : b ^ 2 * s ^ 2 ≤ (2 * u ^ 2 + 2 * a ^ 2) * s ^ 2 :=
      mul_le_mul_of_nonneg_right hba (sq_nonneg s)
    have hu_s : u ^ 2 * s ^ 2 ≤ u ^ 2 := by
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg u]
    have ha_s : 2 * a ^ 2 * s ^ 2 ≤ a ^ 4 + s ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - s ^ 2)]
    linarith
  have h4 : -(77 / 900) * (2 * a ^ 4 + (3 / 8) * s ^ 4) ≤ (77 / 900) * a * s ^ 3 := by
    have h_as3 : -a * s ^ 3 ≤ a ^ 2 * s ^ 2 + (1 / 4) * s ^ 4 := by
      nlinarith [sq_nonneg (a * s + s ^ 2 / 2)]
    have h_a2s2 : a ^ 2 * s ^ 2 ≤ 2 * a ^ 4 + (1 / 8) * s ^ 4 := by
      nlinarith [sq_nonneg (2 * a ^ 2 - s ^ 2 / 2)]
    linarith
  have h5 : -(47 / 150) * ((3 / 2) * a ^ 4 + (1 / 32) * s ^ 4) ≤ (47 / 150) * s * a ^ 3 := by
    have h_sa3 : -s * a ^ 3 ≤ a ^ 4 + (1 / 4) * a ^ 2 * s ^ 2 := by
      nlinarith [sq_nonneg (a ^ 2 + s * a / 2)]
    have h_a2s2 : a ^ 2 * s ^ 2 ≤ 2 * a ^ 4 + (1 / 8) * s ^ 4 := by
      nlinarith [sq_nonneg (2 * a ^ 2 - s ^ 2 / 2)]
    linarith
  have h6 : -(3 / 100) * (a ^ 4 + (1 / 4) * s ^ 4) ≤ -(3 / 100) * a ^ 2 * s ^ 2 := by
    have h_a2s2 : a ^ 2 * s ^ 2 ≤ a ^ 4 + (1 / 4) * s ^ 4 := by
      nlinarith [sq_nonneg (a ^ 2 - s ^ 2 / 2)]
    linarith
  have hexpr : 100 * (1 - phiHatReal η ζ) =
      u ^ 2 + (797 / 600) * a ^ 4 + 10 * d ^ 3 +
      ((1 / 6) * s ^ 3 + (1 / 6) * a * s ^ 2) + (179 / 1200) * s ^ 4 +
      (77 / 900) * a * s ^ 3 + (47 / 150) * s * a ^ 3 - (3 / 100) * a ^ 2 * s ^ 2 := by
    rw [phiHatReal_apply]; dsimp only [a, b, s, d, u]; ring
  have ha4_nn : 0 ≤ a ^ 4 := by positivity
  have hs4_nn : 0 ≤ s ^ 4 := by positivity
  have hgoal : (2 / 3) * u ^ 2 + (1 / 2) * a ^ 4 + 10 * d ^ 3 + (1 / 50) * s ^ 4 ≤
      100 * (1 - phiHatReal η ζ) := by
    rw [hexpr, h1]; linarith
  convert hgoal using 1
  dsimp only [a, b, s, d, u]; ring

theorem phiHatReal_pos (η ζ : ℝ) : 0 < phiHatReal η ζ := by
  have ha1 : |Real.sin η| ≤ 1 := Real.abs_sin_le_one η
  have hζ1 : |Real.sin ζ| ≤ 1 := Real.abs_sin_le_one ζ
  have ha_sq : Real.sin η ^ 2 ≤ 1 := Real.sin_sq_le_one η
  have hζ_sq : Real.sin ζ ^ 2 ≤ 1 := Real.sin_sq_le_one ζ
  have hη2_sq : Real.sin (η / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (η / 2)
  have hζ2_sq : Real.sin (ζ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (ζ / 2)
  have hu : (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 ≤ 25 := by
    have h4nn : (0 : ℝ) ≤ 4 * Real.sin (ζ / 2) ^ 2 := by positivity
    have h1 : |Real.sin η + 4 * Real.sin (ζ / 2) ^ 2| ≤ 5 := by
      calc |Real.sin η + 4 * Real.sin (ζ / 2) ^ 2|
          ≤ |Real.sin η| + |4 * Real.sin (ζ / 2) ^ 2| := abs_add_le _ _
        _ = |Real.sin η| + 4 * Real.sin (ζ / 2) ^ 2 := by rw [abs_of_nonneg h4nn]
        _ ≤ 1 + 4 * 1 := by linarith
        _ = 5 := by norm_num
    have hb := abs_le.mp h1
    nlinarith
  have ha4 : Real.sin η ^ 4 ≤ 1 := by nlinarith [sq_nonneg (Real.sin η)]
  have hη2_6 : Real.sin (η / 2) ^ 6 ≤ 1 := by
    have h4 : Real.sin (η / 2) ^ 4 ≤ 1 := by nlinarith [sq_nonneg (Real.sin (η / 2))]
    nlinarith [sq_nonneg (Real.sin (η / 2))]
  have hζ6 : Real.sin ζ ^ 6 ≤ 1 := by
    have h4 : Real.sin ζ ^ 4 ≤ 1 := by nlinarith [sq_nonneg (Real.sin ζ)]
    nlinarith [sq_nonneg (Real.sin ζ)]
  have hζ8 : Real.sin ζ ^ 8 ≤ 1 := by
    have h4 : Real.sin ζ ^ 4 ≤ 1 := by nlinarith [sq_nonneg (Real.sin ζ)]
    nlinarith [sq_nonneg (Real.sin ζ ^ 2)]
  have hζ4 : Real.sin ζ ^ 4 ≤ 1 := by nlinarith [sq_nonneg (Real.sin ζ)]
  have ha_le : Real.sin η ≤ 1 := (abs_le.mp ha1).2
  have ha_ge : -1 ≤ Real.sin η := (abs_le.mp ha1).1
  have ht1 : Real.sin η * Real.sin ζ ^ 4 ≤ 1 := by nlinarith [pow_nonneg (sq_nonneg (Real.sin ζ)) 2]
  have ht2 : Real.sin η * Real.sin ζ ^ 6 ≤ 1 := by
    have hnn : 0 ≤ Real.sin ζ ^ 6 := by positivity
    nlinarith
  have ht3 : Real.sin ζ ^ 2 * Real.sin η ^ 3 ≤ 1 := by
    have h3 : Real.sin η ^ 3 ≤ 1 := by nlinarith [sq_nonneg (Real.sin η)]
    nlinarith [sq_nonneg (Real.sin ζ)]
  have ht4 : 0 ≤ Real.sin η ^ 2 * Real.sin ζ ^ 4 := by positivity
  rw [phiHatReal_apply]
  linarith

theorem phiHatReal_le_one (η ζ : ℝ) : phiHatReal η ζ ≤ 1 := by
  have hlb := phiHatReal_lower_bound η ζ
  have hnn : 0 ≤ (2 / 3) * (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 +
      (1 / 2) * Real.sin η ^ 4 + 10 * Real.sin (η / 2) ^ 6 +
      (1 / 50) * Real.sin ζ ^ 8 := by positivity
  linarith

/-- `‖φ̂(ξ)‖ ≤ 1` for all `ξ ∈ ℝ²`. -/
theorem introPhi_fourierTransform_norm_le_one
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ‖fourierTransform introPhi ξ‖ ≤ 1 := by
  rw [fourierTransform_introPhi, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (phiHatReal_pos _ _)]
  exact phiHatReal_le_one _ _

/-- Unique maximum of `|φ̂|` on `𝕋² = (-π, π]²` at the origin `0`. -/
theorem introPhi_fourierTransform_unique_max
    {ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hξ : ξ ∈ torusBox 1 1) (hne : ξ ≠ 0) :
    ‖fourierTransform introPhi ξ‖ < 1 := by
  rw [mem_torusBox_iff] at hξ
  rw [fourierTransform_introPhi, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (phiHatReal_pos _ _)]
  refine lt_of_le_of_ne (phiHatReal_le_one _ _) ?_
  intro heq
  have hlb := phiHatReal_lower_bound (ξ.1 0) (ξ.2 0)
  rw [heq] at hlb
  have hd : Real.sin (ξ.1 0 / 2) ^ 6 = 0 := by
    have h1 : 0 ≤ (2 / 3) * (Real.sin (ξ.1 0) + 4 * Real.sin (ξ.2 0 / 2) ^ 2) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2) * Real.sin (ξ.1 0) ^ 4 := by positivity
    have h3 : 0 ≤ (1 / 50) * Real.sin (ξ.2 0) ^ 8 := by positivity
    have h4 : 0 ≤ Real.sin (ξ.1 0 / 2) ^ 6 := by positivity
    linarith
  have hη0 : ξ.1 0 = 0 :=
    sin_half_eq_zero_of_Ioc (hξ.1 0) (eq_zero_of_pow_eq_zero hd)
  have hu : (Real.sin (ξ.1 0) + 4 * Real.sin (ξ.2 0 / 2) ^ 2) ^ 2 = 0 := by
    have h1 : 0 ≤ (Real.sin (ξ.1 0) + 4 * Real.sin (ξ.2 0 / 2) ^ 2) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2) * Real.sin (ξ.1 0) ^ 4 := by positivity
    have h3 : 0 ≤ (1 / 50) * Real.sin (ξ.2 0) ^ 8 := by positivity
    have h4 : 0 ≤ 10 * Real.sin (ξ.1 0 / 2) ^ 6 := by positivity
    linarith
  have hu0 : Real.sin (ξ.1 0) + 4 * Real.sin (ξ.2 0 / 2) ^ 2 = 0 :=
    eq_zero_of_pow_eq_zero hu
  rw [hη0, Real.sin_zero, zero_add] at hu0
  have hζsq : Real.sin (ξ.2 0 / 2) ^ 2 = 0 := by linarith
  have hζ0 : ξ.2 0 = 0 :=
    sin_half_eq_zero_of_Ioc (hξ.2 0) (eq_zero_of_pow_eq_zero hζsq)
  apply hne
  ext i <;> fin_cases i
  · exact hη0
  · exact hζ0

end IntroPhi

end

end Papers.arxiv_2206_05865
