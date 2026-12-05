module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, Bishal Chhetri, D. K. K.
   Vamsi, Swapna Muthusamy, Vijay M. Bhagat, "A Comprehensive and Detailed Within-Host Modeling
   Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I Reaction : A
   Deterministic Approach", arXiv:2208.01980, https://arxiv.org/abs/2208.01980. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01980.Defs
public import PaperLib.Analysis.Bifurcation.BifurcationDirection
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Forward Transcritical Bifurcation, Clinical Witnesses, Sensitivity, and Drug Effectiveness

Formalizes Section 3.6 Theorem 4 (`main.tex` L406–497), Section 4 Tables 1–3 (`main.tex`
L505–629), Section 6 sensitivity and normalized elasticity of $\mathcal{R}_0$ (`main.tex`
L652–794), and Section 8 comparative drug effectiveness study (`main.tex` L1215–1309) from Nayak
et al., `arXiv:2208.01980v1`.

## Source correspondence

- Sec. 3.6 (`main.tex` L406–497): `criticalRecruitment`, `shiftedLepraField`, `toInfectedFirst`,
  `buonomoF`/`buonomoVPlus`/`buonomoVMinus`/`buonomoNoInfectionJac`,
  `theorem4_buonomo_A1_to_A5_and_H1_to_H3`, `theorem4_printed_l449_l450_l470_discrepancies`,
  `isCrandallRabinowitzAt_shiftedLepraField`, `theorem4_forward_transcritical_bifurcation`.
- Sec. 4 (`main.tex` L505–629): `uniformCytokines`, `table2_reproduction_bounds`,
  `table3_reproduction_and_endemic_bounds`, `table1_criticalRecruitment_mem_Ioo`.
- Sec. 6 (`main.tex` L652–794): `normalizedSensitivity`, `hasDerivAt_basicReproductionNumber_*`,
  `basicReproductionNumber_normalizedSensitivity`, `table1_sensitivity_dominance`,
  `table4_y_minmax_swapped`.
- Sec. 8 (`main.tex` L1215–1309): `modifiedReproductionNumber_pos`, `reproductionReductionPct_eq`,
  `reproductionReductionPct_strictMono_*`, `reproductionReductionPct_mdt_gt_twoDrug`,
  `reproductionReductionPct_twoDrug_gt_oneDrug`, `swappedModifiedReproductionNumber`,
  `swappedReproductionReductionPct`, `table7_formula_discrepancy`, `table7_ranking_invariance`.

## Formalization notes

- Sec. 3.6 (`main.tex` L449–450, L470, L475): L449 prints $\mathcal{F}_2 = \alpha x_2$ and
  $\mathcal{V}_2^+ = 0$ (instead of $0$ and $\alpha x_1$); L450 prints $\mathcal{V}_3^+ = 0$
  (omitting $\omega$); L470 prints $+\beta x_3$ in entry $(3,2)$ of $\mathcal{D}_{f(x)}$
  (disagreeing with $-\beta x_3$ and L475's $-\beta\omega/(\gamma+\mu_1)$).
- Sec. 6 Table 4 (`main.tex` L678): `Max Value` and `Min Value` for $y$ are swapped
  ($0.0001 < 0.0005$).
- Sec. 8 Table 7 (`main.tex` L1283–1295): printed Clofazimine, Rifampin+Clofazimine,
  Dapsone+Clofazimine, and MDT percentages match $\gamma + \mu_1/(1-c)$ rather than the printed
  formula $\gamma/(1-c) + \mu_1$ (`main.tex` L1249), though the 1-to-7 ranking holds under both.
-/

public section

namespace Papers.arxiv_2208_01980

open Filter Set Topology

/-! ### Section 3.6: Critical recruitment, shifted field, and Buonomo decomposition -/

/-- Critical susceptible-cell recruitment rate
$\omega_c = \frac{(\gamma+\mu_1)(\delta+\mu_1)(y+\mu_2)}{\alpha\beta}$ at which
$\mathcal{R}_0 = 1$ (`main.tex` L299, L412). -/
noncomputable def criticalRecruitment (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) : ℝ :=
  (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂) / (α * β)

theorem criticalRecruitment_def (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    criticalRecruitment β γ μ₁ δ α μ₂ d =
      (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂) / (α * β) := by rfl

theorem criticalRecruitment_pos {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α) (hμ₂ : 0 < μ₂)
    (hd : ∀ k, 0 ≤ d k) :
    0 < criticalRecruitment β γ μ₁ δ α μ₂ d := by
  have hy : 0 ≤ cytokineRemovalSum d := cytokineRemovalSum_nonneg hd
  rw [criticalRecruitment_def]
  positivity

theorem basicReproductionNumber_criticalRecruitment {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : β ≠ 0) (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hα : α ≠ 0)
    (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    basicReproductionNumber (criticalRecruitment β γ μ₁ δ α μ₂ d) β γ μ₁ δ α μ₂ d = 1 := by
  rw [basicReproductionNumber_def, criticalRecruitment_def]
  field_simp

theorem basicReproductionNumber_eq_div_criticalRecruitment {ω β γ μ₁ δ α μ₂ : ℝ}
    {d : Fin 7 → ℝ} (hβ : β ≠ 0) (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hα : α ≠ 0)
    (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    basicReproductionNumber ω β γ μ₁ δ α μ₂ d = ω / criticalRecruitment β γ μ₁ δ α μ₂ d := by
  rw [basicReproductionNumber_def, criticalRecruitment_def]
  field_simp

theorem basicReproductionNumber_lt_one_iff {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α) (hμ₂ : 0 < μ₂)
    (hd : ∀ k, 0 ≤ d k) :
    basicReproductionNumber ω β γ μ₁ δ α μ₂ d < 1 ↔
      ω < criticalRecruitment β γ μ₁ δ α μ₂ d := by
  have hy : 0 ≤ cytokineRemovalSum d := cytokineRemovalSum_nonneg hd
  have hωc : 0 < criticalRecruitment β γ μ₁ δ α μ₂ d :=
    criticalRecruitment_pos hβ hγ hμ₁ hδ hα hμ₂ hd
  rw [basicReproductionNumber_eq_div_criticalRecruitment hβ.ne' (by linarith) (by linarith)
    hα.ne' (by linarith), div_lt_one hωc]

theorem one_lt_basicReproductionNumber_iff {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α) (hμ₂ : 0 < μ₂)
    (hd : ∀ k, 0 ≤ d k) :
    1 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d ↔
      criticalRecruitment β γ μ₁ δ α μ₂ d < ω := by
  have hy : 0 ≤ cytokineRemovalSum d := cytokineRemovalSum_nonneg hd
  have hωc : 0 < criticalRecruitment β γ μ₁ δ α μ₂ d :=
    criticalRecruitment_pos hβ hγ hμ₁ hδ hα hμ₂ hd
  rw [basicReproductionNumber_eq_div_criticalRecruitment hβ.ne' (by linarith) (by linarith)
    hα.ne' (by linarith), one_lt_div hωc]

/-- Shifted within-host vector field $F(\omega, z) = f_\omega(E_0(\omega) + z)$ centering the
disease-free branch $E_0(\omega)$ at the origin $z = 0$. -/
noncomputable def shiftedLepraField (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  lepraField p.1 β γ μ₁ δ α μ₂ d (diseaseFreeEquilibrium p.1 γ μ₁ + p.2)

theorem shiftedLepraField_def (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    shiftedLepraField β γ μ₁ δ α μ₂ d p =
      lepraField p.1 β γ μ₁ δ α μ₂ d (diseaseFreeEquilibrium p.1 γ μ₁ + p.2) := by rfl

@[simp]
theorem shiftedLepraField_apply_zero (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    shiftedLepraField β γ μ₁ δ α μ₂ d p 0 =
      p.1 - β * (p.1 / (γ + μ₁) + p.2 0) * p.2 2 -
        γ * (p.1 / (γ + μ₁) + p.2 0) - μ₁ * (p.1 / (γ + μ₁) + p.2 0) := by
  simp [shiftedLepraField_def, lepraField_apply_zero]

@[simp]
theorem shiftedLepraField_apply_one (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    shiftedLepraField β γ μ₁ δ α μ₂ d p 1 =
      β * (p.1 / (γ + μ₁) + p.2 0) * p.2 2 - δ * p.2 1 - μ₁ * p.2 1 := by
  simp [shiftedLepraField_def, lepraField_apply_one]

@[simp]
theorem shiftedLepraField_apply_two (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    shiftedLepraField β γ μ₁ δ α μ₂ d p 2 =
      α * p.2 1 - cytokineRemovalSum d * p.2 2 - μ₂ * p.2 2 := by
  simp [shiftedLepraField_def, lepraField_apply_two]

theorem shiftedLepraField_zero {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) (ω : ℝ) :
    shiftedLepraField β γ μ₁ δ α μ₂ d (ω, 0) = 0 := by
  ext i
  fin_cases i <;> dsimp
  · simp only [shiftedLepraField_apply_zero, PiLp.zero_apply, add_zero, mul_zero, sub_zero]
    field_simp; ring
  · simp
  · simp

theorem shiftedLepraField_eq_zero_iff (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (ω : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    shiftedLepraField β γ μ₁ δ α μ₂ d (ω, z) = 0 ↔
      lepraField ω β γ μ₁ δ α μ₂ d (diseaseFreeEquilibrium ω γ μ₁ + z) = 0 := by rfl

/-- Exact algebraic classification of zeros of `shiftedLepraField`: every equilibrium is either
`z = 0` (the disease-free branch) or satisfies `E₀(ω) + z = endemicEquilibrium ω`. -/
theorem shiftedLepraField_eq_zero_iff_trivial_or_endemic {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : β ≠ 0) (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hα : α ≠ 0)
    (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) (z : EuclideanSpace ℝ (Fin 3)) :
    shiftedLepraField β γ μ₁ δ α μ₂ d (ω, z) = 0 ↔
      z = 0 ∨
        diseaseFreeEquilibrium ω γ μ₁ + z = endemicEquilibrium ω β γ μ₁ δ α μ₂ d := by
  constructor
  · intro hz
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hz
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hz
    simp only [shiftedLepraField_apply_zero, shiftedLepraField_apply_one,
      shiftedLepraField_apply_two, PiLp.zero_apply] at h0 h1 h2
    by_cases hz2 : z 2 = 0
    · left
      have hz1 : z 1 = 0 :=
        (mul_eq_zero.mp (show -(δ + μ₁) * z 1 = 0 by rw [hz2] at h1; linarith)).resolve_left
          (neg_ne_zero.mpr hδμ₁)
      have hz0 : z 0 = 0 := by
        have hc : (γ + μ₁) * (ω / (γ + μ₁)) = ω := mul_div_cancel₀ ω hγμ₁
        exact (mul_eq_zero.mp (show -(γ + μ₁) * z 0 = 0 by
          rw [hz2] at h0; linarith)).resolve_left (neg_ne_zero.mpr hγμ₁)
      ext i; fin_cases i <;> assumption
    · right
      have hz1 : z 1 = (cytokineRemovalSum d + μ₂) / α * z 2 := by
        rw [div_mul_eq_mul_div, eq_div_iff hα]; linarith
      have hs : ω / (γ + μ₁) + z 0 = (δ + μ₁) * (cytokineRemovalSum d + μ₂) / (α * β) := by
        rw [hz1] at h1
        have hp : (β * (ω / (γ + μ₁) + z 0) -
            (δ + μ₁) * (cytokineRemovalSum d + μ₂) / α) * z 2 = 0 := by
          field_simp at h1 ⊢; linarith
        have hl := (mul_eq_zero.mp hp).resolve_right hz2
        field_simp at hl ⊢; linarith
      have hz2' : z 2 = (α * β * ω - (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) /
          (β * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) := by
        rw [hs] at h0; field_simp at h0 ⊢; linarith
      ext i; fin_cases i <;> dsimp
      · simpa using hs
      · rw [diseaseFreeEquilibrium_apply_one, zero_add, endemicEquilibrium_apply_one, hz1, hz2']
        field_simp
      · simpa using hz2'
  · rintro (rfl | hE)
    · exact shiftedLepraField_zero hγμ₁ ω
    · have h0 : ω / (γ + μ₁) + z 0 = (δ + μ₁) * (cytokineRemovalSum d + μ₂) / (α * β) := by
        simpa [PiLp.add_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hE
      have h1 : z 1 = (α * β * ω - (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) /
          (α * β * (δ + μ₁)) := by
        simpa [PiLp.add_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hE
      have h2 : z 2 = (α * β * ω - (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) /
          (β * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) := by
        simpa [PiLp.add_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hE
      ext i; fin_cases i <;> dsimp
      · rw [shiftedLepraField_apply_zero, h0, h2]; field_simp; ring
      · rw [shiftedLepraField_apply_one, h0, h1, h2]; field_simp; ring
      · rw [shiftedLepraField_apply_two, h1, h2]; field_simp; ring

/-- Coordinate permutation `(S, I, B) ↦ (I, B, S)` placing the infected compartments first as in
Buonomo's decomposition (`main.tex` L415). -/
noncomputable def toInfectedFirst :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x 1, x 2, x 0]
  invFun u := WithLp.toLp 2 ![u 2, u 0, u 1]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv u := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    change Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x 1, x 2, x 0]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous
  continuous_invFun := by
    change Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![u 2, u 0, u 1]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous

theorem toInfectedFirst_def (x : EuclideanSpace ℝ (Fin 3)) :
    toInfectedFirst x = WithLp.toLp 2 ![x 1, x 2, x 0] := by rfl

@[simp] theorem toInfectedFirst_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    toInfectedFirst x 0 = x 1 := by rfl
@[simp] theorem toInfectedFirst_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    toInfectedFirst x 1 = x 2 := by rfl
@[simp] theorem toInfectedFirst_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    toInfectedFirst x 2 = x 0 := by rfl
@[simp] theorem toInfectedFirst_symm_apply_zero (u : EuclideanSpace ℝ (Fin 3)) :
    toInfectedFirst.symm u 0 = u 2 := by rfl
@[simp] theorem toInfectedFirst_symm_apply_one (u : EuclideanSpace ℝ (Fin 3)) :
    toInfectedFirst.symm u 1 = u 0 := by rfl
@[simp] theorem toInfectedFirst_symm_apply_two (u : EuclideanSpace ℝ (Fin 3)) :
    toInfectedFirst.symm u 2 = u 1 := by rfl

/-- Disease-free subspace $\mathcal{X}_s = \{u = (I, B, S) \in \mathbb{R}^3 \mid I = B = 0\}$
(`main.tex` L454). -/
def diseaseFreeSubspace : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | u 0 = 0 ∧ u 1 = 0}

theorem diseaseFreeSubspace_def :
    diseaseFreeSubspace = {u : EuclideanSpace ℝ (Fin 3) | u 0 = 0 ∧ u 1 = 0} := by rfl

@[simp]
theorem mem_diseaseFreeSubspace_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ diseaseFreeSubspace ↔ u 0 = 0 ∧ u 1 = 0 := by rfl

/-- New-infection appearance rate $\mathcal{F}(I, B, S) = (\beta B S, 0, 0)$ in infected-first
coordinates (`main.tex` L448–450 corrected at $\mathcal{F}_2 = 0$). -/
noncomputable def buonomoF (β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![β * u 1 * u 2, 0, 0]

theorem buonomoF_def (β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoF β u = WithLp.toLp 2 ![β * u 1 * u 2, 0, 0] := by rfl

@[simp] theorem buonomoF_apply_zero (β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoF β u 0 = β * u 1 * u 2 := by rfl
@[simp] theorem buonomoF_apply_one (β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoF β u 1 = 0 := by rfl
@[simp] theorem buonomoF_apply_two (β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoF β u 2 = 0 := by rfl

/-- Transfer rate into compartments $\mathcal{V}^+(I, B, S) = (0, \alpha I, \omega)$
(`main.tex` L448–450 corrected at $\mathcal{V}_2^+, \mathcal{V}_3^+$). -/
noncomputable def buonomoVPlus (ω α : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, α * u 0, ω]

theorem buonomoVPlus_def (ω α : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoVPlus ω α u = WithLp.toLp 2 ![0, α * u 0, ω] := by rfl

@[simp] theorem buonomoVPlus_apply_zero (ω α : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoVPlus ω α u 0 = 0 := by rfl
@[simp] theorem buonomoVPlus_apply_one (ω α : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoVPlus ω α u 1 = α * u 0 := by rfl
@[simp] theorem buonomoVPlus_apply_two (ω α : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoVPlus ω α u 2 = ω := by rfl

/-- Transfer rate out of compartments
$\mathcal{V}^-(I, B, S) = ((\delta+\mu_1)I, (y+\mu_2)B, \beta B S + (\gamma+\mu_1)S)$
(`main.tex` L448–450). -/
noncomputable def buonomoVMinus (β γ μ₁ δ μ₂ : ℝ) (d : Fin 7 → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(δ + μ₁) * u 0, (cytokineRemovalSum d + μ₂) * u 1,
    β * u 1 * u 2 + (γ + μ₁) * u 2]

theorem buonomoVMinus_def (β γ μ₁ δ μ₂ : ℝ) (d : Fin 7 → ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoVMinus β γ μ₁ δ μ₂ d u =
      WithLp.toLp 2 ![(δ + μ₁) * u 0, (cytokineRemovalSum d + μ₂) * u 1,
        β * u 1 * u 2 + (γ + μ₁) * u 2] := by rfl

@[simp] theorem buonomoVMinus_apply_zero (β γ μ₁ δ μ₂ : ℝ) (d : Fin 7 → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoVMinus β γ μ₁ δ μ₂ d u 0 = (δ + μ₁) * u 0 := by rfl
@[simp] theorem buonomoVMinus_apply_one (β γ μ₁ δ μ₂ : ℝ) (d : Fin 7 → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoVMinus β γ μ₁ δ μ₂ d u 1 = (cytokineRemovalSum d + μ₂) * u 1 := by rfl
@[simp] theorem buonomoVMinus_apply_two (β γ μ₁ δ μ₂ : ℝ) (d : Fin 7 → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoVMinus β γ μ₁ δ μ₂ d u 2 = β * u 1 * u 2 + (γ + μ₁) * u 2 := by rfl

/-- Vector field without new infections $f_{\mathrm{no\text{-}inf}} = -(\mathcal{V}^- -
\mathcal{V}^+)$ in Buonomo condition A5 (`main.tex` L464). -/
noncomputable def buonomoNoInfectionField (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(buonomoVMinus β γ μ₁ δ μ₂ d u - buonomoVPlus ω α u)

theorem buonomoNoInfectionField_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoNoInfectionField ω β γ μ₁ δ α μ₂ d u =
      -(buonomoVMinus β γ μ₁ δ μ₂ d u - buonomoVPlus ω α u) := by rfl

/-- Jacobian matrix of `buonomoNoInfectionField` at state `u = (I, B, S)` (`main.tex` L467–476). -/
noncomputable def buonomoNoInfectionJac (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![-(δ + μ₁), 0, 0],
      ![α, -(cytokineRemovalSum d + μ₂), 0],
      ![0, -β * u 2, -β * u 1 - (γ + μ₁)]]

theorem buonomoNoInfectionJac_def (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    buonomoNoInfectionJac β γ μ₁ δ α μ₂ d u =
      Matrix.of
        ![![-(δ + μ₁), 0, 0],
          ![α, -(cytokineRemovalSum d + μ₂), 0],
          ![0, -β * u 2, -β * u 1 - (γ + μ₁)]] := by rfl

theorem toInfectedFirst_lepraField_eq_buonomo (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    toInfectedFirst (lepraField ω β γ μ₁ δ α μ₂ d (toInfectedFirst.symm u)) =
      buonomoF β u - (buonomoVMinus β γ μ₁ δ μ₂ d u - buonomoVPlus ω α u) := by
  ext i; fin_cases i <;> simp [lepraField_def, toInfectedFirst_def, buonomoF_def,
    buonomoVMinus_def, buonomoVPlus_def] <;> ring

/-- **Theorem 4a (Buonomo A1–A5 and H1–H3)** (`main.tex` L437–495): the corrected decomposition
`buonomoF`, `buonomoVPlus`, `buonomoVMinus` satisfies positivity on `ODE.nonnegOrthant (Fin 3)`
(A1), vanishing of $\mathcal{V}_{1,2}^-$ on `diseaseFreeSubspace` (A2), $\mathcal{F}_3 = 0$ (A3),
invariance of `diseaseFreeSubspace` under $\mathcal{F}$ and $\mathcal{V}^+$ (A4), lower-triangular
Hurwitz stability of `buonomoNoInfectionJac` at $E_0$ (A5), bilinear incidence (H1–H2), and zero
infected-to-uninfected compartment transfer (H3). -/
theorem theorem4_buonomo_A1_to_A5_and_H1_to_H3 {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 ≤ ω) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α)
    (hμ₂ : 0 < μ₂) (hd : ∀ k, 0 ≤ d k) :
    (∀ u ∈ ODE.nonnegOrthant (Fin 3), ∀ i : Fin 3,
      0 ≤ buonomoF β u i ∧ 0 ≤ buonomoVPlus ω α u i ∧
        0 ≤ buonomoVMinus β γ μ₁ δ μ₂ d u i) ∧
    (∀ u ∈ diseaseFreeSubspace,
      buonomoVMinus β γ μ₁ δ μ₂ d u 0 = 0 ∧ buonomoVMinus β γ μ₁ δ μ₂ d u 1 = 0) ∧
    (∀ u, buonomoF β u 2 = 0) ∧
    (∀ u ∈ diseaseFreeSubspace,
      buonomoF β u 0 = 0 ∧ buonomoF β u 1 = 0 ∧
        buonomoVPlus ω α u 0 = 0 ∧ buonomoVPlus ω α u 1 = 0) ∧
    (let x₀ := toInfectedFirst (diseaseFreeEquilibrium ω γ μ₁)
      let J := buonomoNoInfectionJac β γ μ₁ δ α μ₂ d x₀
      (∀ v : EuclideanSpace ℝ (Fin 3),
        (EuclideanSpace.equiv (Fin 3) ℝ)
          (fderiv ℝ (buonomoNoInfectionField ω β γ μ₁ δ α μ₂ d) x₀ v) =
            J.mulVec ((EuclideanSpace.equiv (Fin 3) ℝ) v)) ∧
      J.charpoly =
        (Polynomial.X + Polynomial.C (δ + μ₁)) *
          (Polynomial.X + Polynomial.C (cytokineRemovalSum d + μ₂)) *
          (Polynomial.X + Polynomial.C (γ + μ₁)) ∧
      J.IsHurwitzStable) ∧
    (∀ u, buonomoF β u 1 = 0) ∧
    IsBilinearMap ℝ (fun x₂ x₃ : ℝ ↦ β * x₂ * x₃) ∧
    (∀ u v, buonomoVPlus ω α u 2 = buonomoVPlus ω α v 2) := by
  have hy : 0 ≤ cytokineRemovalSum d := cytokineRemovalSum_nonneg hd
  refine ⟨?_, ?_, fun _ ↦ by simp, ?_, ?_, fun _ ↦ by simp, ?_, fun _ _ ↦ by simp⟩
  · intro u hu i
    rw [ODE.mem_nonnegOrthant_iff] at hu
    have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
    fin_cases i <;> dsimp
    · exact ⟨by rw [buonomoF_apply_zero]; positivity, by simp,
        by rw [buonomoVMinus_apply_zero]; positivity⟩
    · exact ⟨by simp, by rw [buonomoVPlus_apply_one]; positivity,
        by rw [buonomoVMinus_apply_one]; positivity⟩
    · exact ⟨by simp, by rw [buonomoVPlus_apply_two]; exact hω,
        by rw [buonomoVMinus_apply_two]; positivity⟩
  · intro u hu; rw [mem_diseaseFreeSubspace_iff] at hu; simp [hu.1, hu.2]
  · intro u hu; rw [mem_diseaseFreeSubspace_iff] at hu; simp [hu.1, hu.2]
  · let x₀ := toInfectedFirst (diseaseFreeEquilibrium ω γ μ₁)
    let J := buonomoNoInfectionJac β γ μ₁ δ α μ₂ d x₀
    have hx₀_apply : x₀ 0 = 0 ∧ x₀ 1 = 0 ∧ x₀ 2 = ω / (γ + μ₁) := by simp [x₀]
    let π := fun i : Fin 3 ↦ EuclideanSpace.proj (𝕜 := ℝ) i
    let e := fun i : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ)
    let Lno : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (-(δ + μ₁) • π 0).smulRight (e 0) +
      (α • π 0 - (cytokineRemovalSum d + μ₂) • π 1).smulRight (e 1) +
      (-(β * (ω / (γ + μ₁))) • π 1 - (γ + μ₁) • π 2).smulRight (e 2)
    have hfd : HasFDerivAt (buonomoNoInfectionField ω β γ μ₁ δ α μ₂ d) Lno x₀ := by
      have heq : buonomoNoInfectionField ω β γ μ₁ δ α μ₂ d = fun u ↦
          (-(δ + μ₁) * u 0) • e 0 + (α * u 0 - (cytokineRemovalSum d + μ₂) * u 1) • e 1 +
          (ω - (γ + μ₁) * u 2 - (β * u 1) * u 2) • e 2 := by
        ext u i; fin_cases i <;> simp [buonomoNoInfectionField_def, e] <;> ring
      rw [heq]
      have h2 : HasFDerivAt
          (fun u : EuclideanSpace ℝ (Fin 3) ↦ ω - (γ + μ₁) * u 2 - (β * u 1) * u 2)
          (-(β * (ω / (γ + μ₁))) • π 1 - (γ + μ₁) • π 2) x₀ := by
        have hsub := ((hasFDerivAt_const ω x₀).sub ((γ + μ₁) • π 2).hasFDerivAt).sub
          (((β • π 1).hasFDerivAt).mul (π 2).hasFDerivAt)
        refine hsub.congr_fderiv ?_
        ext v; simp [hx₀_apply.2.1, hx₀_apply.2.2, π]; ring
      exact (((-(δ + μ₁) • π 0).hasFDerivAt.smul_const (e 0)).add
        ((α • π 0 - (cytokineRemovalSum d + μ₂) • π 1).hasFDerivAt.smul_const (e 1))).add
        (h2.smul_const (e 2))
    have hchar : J.charpoly =
        (Polynomial.X + Polynomial.C (δ + μ₁)) *
          (Polynomial.X + Polynomial.C (cytokineRemovalSum d + μ₂)) *
          (Polynomial.X + Polynomial.C (γ + μ₁)) := by
      rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
      simp [J, buonomoNoInfectionJac_def, hx₀_apply.2.1]
      ring
    refine ⟨fun v ↦ ?_, hchar, ?_⟩
    · rw [hfd.fderiv]
      ext i; fin_cases i <;> dsimp <;>
        simp [Lno, buonomoNoInfectionJac_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          π, e] <;> ring
    · rw [Matrix.isHurwitzStable_iff]
      intro z hz
      rw [hchar] at hz
      simp only [map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero] at hz
      rcases hz with (h | h) | h <;>
        · rw [eq_neg_of_add_eq_zero_left h]
          simp only [Complex.neg_re, Complex.add_re, Complex.coe_algebraMap, Complex.ofReal_re]
          linarith
  · exact ⟨fun _ _ _ ↦ by ring, fun _ _ _ ↦ by ring, fun _ _ _ ↦ by ring, fun _ _ _ ↦ by ring⟩

/-- Discrepancy witness for `main.tex` L449, L450, L470, and L475: the printed L449/L450
decomposition $(\mathcal{F}_2 = \alpha x_2, \mathcal{V}_2^+ = 0, \mathcal{V}_3^+ = 0)$ fails to
reconstruct `(1)–(3)` when $\alpha \ne 0$ or $\omega \ne 0$, and the L470 entry $+\beta x_3$
disagrees with both `buonomoNoInfectionJac` and L475's $-\beta\omega/(\gamma+\mu_1)$. -/
theorem theorem4_printed_l449_l450_l470_discrepancies {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hω : ω ≠ 0) (hβ : β ≠ 0) (hγμ₁ : γ + μ₁ ≠ 0) (hα : α ≠ 0) :
    let printedF := fun u : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![β * u 1 * u 2, α * u 1, 0]
    let printedVPlus : EuclideanSpace ℝ (Fin 3) := 0
    let u₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
    (printedF u₁ - (buonomoVMinus β γ μ₁ δ μ₂ d u₁ - printedVPlus)) 1 ≠
      toInfectedFirst (lepraField ω β γ μ₁ δ α μ₂ d (toInfectedFirst.symm u₁)) 1 ∧
    (printedF u₁ - (buonomoVMinus β γ μ₁ δ μ₂ d u₁ - printedVPlus)) 2 ≠
      toInfectedFirst (lepraField ω β γ μ₁ δ α μ₂ d (toInfectedFirst.symm u₁)) 2 ∧
    let x₀ := toInfectedFirst (diseaseFreeEquilibrium ω γ μ₁)
    let printedL470Jac : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of
        ![![-(δ + μ₁), 0, 0],
          ![0, -(cytokineRemovalSum d + μ₂), 0],
          ![0, β * x₀ 2, -β * x₀ 1 - (γ + μ₁)]]
    let printedL475Jac : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of
        ![![-(δ + μ₁), 0, 0],
          ![0, -(cytokineRemovalSum d + μ₂), 0],
          ![0, -(β * ω) / (γ + μ₁), -(γ + μ₁)]]
    printedL470Jac 2 1 ≠ buonomoNoInfectionJac β γ μ₁ δ α μ₂ d x₀ 2 1 ∧
      printedL470Jac 2 1 ≠ printedL475Jac 2 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices α ≠ 0 by simpa [toInfectedFirst_lepraField_eq_buonomo] using this.symm
    exact hα
  · suffices (0 : ℝ) ≠ ω by
      simpa [toInfectedFirst_lepraField_eq_buonomo] using fun h ↦ this (by linarith)
    exact hω.symm
  · suffices β * (ω / (γ + μ₁)) ≠ -(β * (ω / (γ + μ₁))) by
      simpa [buonomoNoInfectionJac_def] using this
    intro h; exact mul_ne_zero hβ (div_ne_zero hω hγμ₁) (by linarith)
  · suffices β * (ω / (γ + μ₁)) ≠ -(β * ω) / (γ + μ₁) by simpa using this
    intro h; rw [← mul_div_assoc, neg_div] at h
    exact div_ne_zero (mul_ne_zero hβ hω) hγμ₁ (by linarith)

/-! ### Section 3.6: Rigorous Crandall–Rabinowitz forward transcritical bifurcation -/

/-- Nullspace generator $v_0 = (-(\delta+\mu_1)/(\gamma+\mu_1), 1, \alpha/(y+\mu_2))$ of
$D_x F(\omega_c, 0)$ along the endemic direction (`main.tex` L411–413). -/
noncomputable def transcriticalEigenvector (γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(δ + μ₁) / (γ + μ₁), 1, α / (cytokineRemovalSum d + μ₂)]

theorem transcriticalEigenvector_def (γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    transcriticalEigenvector γ μ₁ δ α μ₂ d =
      WithLp.toLp 2 ![-(δ + μ₁) / (γ + μ₁), 1, α / (cytokineRemovalSum d + μ₂)] := by rfl

@[simp] theorem transcriticalEigenvector_apply_zero (γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    transcriticalEigenvector γ μ₁ δ α μ₂ d 0 = -(δ + μ₁) / (γ + μ₁) := by rfl
@[simp] theorem transcriticalEigenvector_apply_one (γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    transcriticalEigenvector γ μ₁ δ α μ₂ d 1 = 1 := by rfl
@[simp] theorem transcriticalEigenvector_apply_two (γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    transcriticalEigenvector γ μ₁ δ α μ₂ d 2 = α / (cytokineRemovalSum d + μ₂) := by rfl

private lemma fderiv_quad_shift {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) :
    (∀ q, fderiv ℝ (fun p ↦ L p + B p p) q = L + (B + B.flip) q) ∧
    (∀ q, fderiv ℝ (fderiv ℝ (fun p ↦ L p + B p p)) q = B + B.flip) := by
  have hd1 : ∀ q, fderiv ℝ (fun p ↦ L p + B p p) q = L + (B + B.flip) q := fun q ↦ by
    have hb : HasFDerivAt (fun p ↦ B p p) ((B + B.flip) q) q := by
      simpa [add_comm] using (B.hasFDerivAt (x := q)).clm_apply (hasFDerivAt_id q)
    exact (L.hasFDerivAt.add hb).fderiv
  have hd2 : ∀ q, fderiv ℝ (fderiv ℝ (fun p ↦ L p + B p p)) q = B + B.flip := fun q ↦ by
    rw [funext hd1]
    exact (((B + B.flip).hasFDerivAt (x := q)).const_add L).fderiv
  exact ⟨hd1, hd2⟩

private noncomputable def shiftLin (γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let snd := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let p₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp snd
  let p₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp snd
  let p₂ := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp snd
  let e₀ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e₁ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e₂ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  (-(γ + μ₁) • p₀).smulRight e₀ + (-(δ + μ₁) • p₁).smulRight e₁ +
    (α • p₁ - (cytokineRemovalSum d + μ₂) • p₂).smulRight e₂

private noncomputable def shiftBilin (β γ μ₁ : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let p_ω := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let snd := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let p₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp snd
  let p₂ := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp snd
  let e₀ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e₁ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  ((β / (γ + μ₁)) • p_ω + β • p₀).smulRight (p₂.smulRight (e₁ - e₀))

private lemma shiftLin_apply_zero (γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    shiftLin γ μ₁ δ α μ₂ d p 0 = -(γ + μ₁) * p.2 0 := by simp [shiftLin]

private lemma shiftLin_apply_one (γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    shiftLin γ μ₁ δ α μ₂ d p 1 = -(δ + μ₁) * p.2 1 := by simp [shiftLin]

private lemma shiftLin_apply_two (γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    shiftLin γ μ₁ δ α μ₂ d p 2 = α * p.2 1 - (cytokineRemovalSum d + μ₂) * p.2 2 := by
  simp [shiftLin]

private lemma shiftBilin_apply_zero (β γ μ₁ : ℝ) (p q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    shiftBilin β γ μ₁ p q 0 = -(β / (γ + μ₁) * p.1 + β * p.2 0) * q.2 2 := by
  suffices (β / (γ + μ₁) * p.1 + β * p.2 0) * -(q.2 2) =
      -(β / (γ + μ₁) * p.1 + β * p.2 0) * q.2 2 by simpa [shiftBilin] using this
  ring

private lemma shiftBilin_apply_one (β γ μ₁ : ℝ) (p q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    shiftBilin β γ μ₁ p q 1 = (β / (γ + μ₁) * p.1 + β * p.2 0) * q.2 2 := by
  simp [shiftBilin]

private lemma shiftBilin_apply_two (β γ μ₁ : ℝ) (p q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    shiftBilin β γ μ₁ p q 2 = 0 := by simp [shiftBilin]

private lemma shiftedLepraField_eq_quad {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) :
    shiftedLepraField β γ μ₁ δ α μ₂ d =
      fun p ↦ shiftLin γ μ₁ δ α μ₂ d p + shiftBilin β γ μ₁ p p := by
  ext p i
  have hc : (γ + μ₁) * (p.1 / (γ + μ₁)) = p.1 := mul_div_cancel₀ p.1 hγμ₁
  fin_cases i <;> dsimp
  · rw [shiftedLepraField_apply_zero, shiftLin_apply_zero, shiftBilin_apply_zero]
    linear_combination -hc
  · rw [shiftedLepraField_apply_one, shiftLin_apply_one, shiftBilin_apply_one]; ring
  · rw [shiftedLepraField_apply_two, shiftLin_apply_two, shiftBilin_apply_two]; ring

theorem contDiff_shiftedLepraField (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (shiftedLepraField β γ μ₁ δ α μ₂ d) := by
  let e := fun i : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ)
  have heq : shiftedLepraField β γ μ₁ δ α μ₂ d = fun p ↦
      (p.1 - β * (p.1 / (γ + μ₁) + p.2 0) * p.2 2 -
        γ * (p.1 / (γ + μ₁) + p.2 0) - μ₁ * (p.1 / (γ + μ₁) + p.2 0)) • e 0 +
      (β * (p.1 / (γ + μ₁) + p.2 0) * p.2 2 - δ * p.2 1 - μ₁ * p.2 1) • e 1 +
      (α * p.2 1 - cytokineRemovalSum d * p.2 2 - μ₂ * p.2 2) • e 2 := by
    ext p i; fin_cases i <;> simp [shiftedLepraField_def, lepraField_def,
      diseaseFreeEquilibrium_def, e]
  rw [heq]
  have hc (j : Fin 3) :
      ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
  have hs : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      p.1 / (γ + μ₁) + p.2 0) := (contDiff_fst.div_const _).add (hc 0)
  refine (((((contDiff_fst.sub ((contDiff_const.mul hs).mul (hc 2))).sub
    (contDiff_const.mul hs)).sub (contDiff_const.mul hs)).smul contDiff_const).add
    ((((((contDiff_const.mul hs).mul (hc 2)).sub (contDiff_const.mul (hc 1))).sub
      (contDiff_const.mul (hc 1)))).smul contDiff_const)).add
    (((((contDiff_const.mul (hc 1)).sub (contDiff_const.mul (hc 2))).sub
      (contDiff_const.mul (hc 2))).smul contDiff_const))

private lemma dfeJacobian_mulVec_coords (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (dfeJacobian ω β γ μ₁ δ α μ₂ d).mulVec v.ofLp 0 =
      -(γ + μ₁) * v 0 - (β * ω) / (γ + μ₁) * v 2 ∧
    (dfeJacobian ω β γ μ₁ δ α μ₂ d).mulVec v.ofLp 1 =
      -(δ + μ₁) * v 1 + (β * ω) / (γ + μ₁) * v 2 ∧
    (dfeJacobian ω β γ μ₁ δ α μ₂ d).mulVec v.ofLp 2 =
      α * v 1 - (cytokineRemovalSum d + μ₂) * v 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [dfeJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring

private lemma spatialFDeriv_shiftedLepraField_zero {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) (ω : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    spatialFDeriv (𝕜 := ℝ) (shiftedLepraField β γ μ₁ δ α μ₂ d) 0 ω v i =
      (dfeJacobian ω β γ μ₁ δ α μ₂ d).mulVec v.ofLp i := by
  obtain ⟨hd1, _⟩ := fderiv_quad_shift (shiftLin γ μ₁ δ α μ₂ d) (shiftBilin β γ μ₁)
  rw [spatialFDeriv_apply, shiftedLepraField_eq_quad hγμ₁, hd1 (ω, 0), add_apply, PiLp.add_apply,
    add_apply, add_apply, PiLp.add_apply, ContinuousLinearMap.flip_apply]
  fin_cases i <;> dsimp
  · rw [shiftLin_apply_zero, shiftBilin_apply_zero, shiftBilin_apply_zero,
      show WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 from rfl,
      show WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from rfl,
      (dfeJacobian_mulVec_coords ω β γ μ₁ δ α μ₂ d v).1]
    ring
  · rw [shiftLin_apply_one, shiftBilin_apply_one, shiftBilin_apply_one,
      show WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 from rfl,
      show WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from rfl,
      (dfeJacobian_mulVec_coords ω β γ μ₁ δ α μ₂ d v).2.1]
    ring
  · rw [shiftLin_apply_two, shiftBilin_apply_two, shiftBilin_apply_two,
      (dfeJacobian_mulVec_coords ω β γ μ₁ δ α μ₂ d v).2.2]
    ring

private lemma fderiv_fderiv_shiftedLepraField_zero {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) (ω₀ : ℝ) (u v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ (shiftedLepraField β γ μ₁ δ α μ₂ d)) (ω₀, 0) u v =
      WithLp.toLp 2
        ![-(β / (γ + μ₁)) * (u.1 * v.2 2 + v.1 * u.2 2) - β * (u.2 0 * v.2 2 + v.2 0 * u.2 2),
          (β / (γ + μ₁)) * (u.1 * v.2 2 + v.1 * u.2 2) + β * (u.2 0 * v.2 2 + v.2 0 * u.2 2),
          0] := by
  obtain ⟨_, hd2⟩ := fderiv_quad_shift (shiftLin γ μ₁ δ α μ₂ d) (shiftBilin β γ μ₁)
  rw [shiftedLepraField_eq_quad hγμ₁, hd2 (ω₀, 0), add_apply, add_apply,
    ContinuousLinearMap.flip_apply]
  ext i; fin_cases i <;> dsimp
  · rw [shiftBilin_apply_zero, shiftBilin_apply_zero]; ring
  · rw [shiftBilin_apply_one, shiftBilin_apply_one]; ring
  · rw [shiftBilin_apply_two, shiftBilin_apply_two]; ring

private lemma shiftedLepraField_critical_data {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α) (hμ₂ : 0 < μ₂)
    (hd : ∀ k, 0 ≤ d k) :
    let F := shiftedLepraField β γ μ₁ δ α μ₂ d
    let ω₀ := criticalRecruitment β γ μ₁ δ α μ₂ d
    let v₀ := transcriticalEigenvector γ μ₁ δ α μ₂ d
    let L₀ := spatialFDeriv (𝕜 := ℝ) F 0 ω₀
    let ℓ₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      α • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        (δ + μ₁) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    L₀.ker = Submodule.span ℝ {v₀} ∧
    LinearMap.ker (ℓ₁ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) = L₀.range ∧
    ℓ₁ ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) ω₀) v₀) =
      α ^ 2 * β / ((γ + μ₁) * (cytokineRemovalSum d + μ₂)) ∧
    ℓ₁ (fderiv ℝ (fderiv ℝ F) (ω₀, 0) (0, v₀) (0, v₀)) =
      -2 * α ^ 2 * β * (δ + μ₁) / ((γ + μ₁) * (cytokineRemovalSum d + μ₂)) := by
  have hy : 0 ≤ cytokineRemovalSum d := cytokineRemovalSum_nonneg hd
  have hγμ₁ : γ + μ₁ ≠ 0 := by linarith
  have hδμ₁ : δ + μ₁ ≠ 0 := by linarith
  have hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0 := by linarith
  intro F ω₀ v₀ L₀ ℓ₁
  have hL₀_coords (u : EuclideanSpace ℝ (Fin 3)) :
      L₀ u 0 = -(γ + μ₁) * u 0 - (δ + μ₁) * (cytokineRemovalSum d + μ₂) / α * u 2 ∧
      L₀ u 1 = -(δ + μ₁) * u 1 + (δ + μ₁) * (cytokineRemovalSum d + μ₂) / α * u 2 ∧
      L₀ u 2 = α * u 1 - (cytokineRemovalSum d + μ₂) * u 2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show L₀ u 0 = (dfeJacobian ω₀ β γ μ₁ δ α μ₂ d).mulVec u.ofLp 0 from
        spatialFDeriv_shiftedLepraField_zero hγμ₁ ω₀ u 0,
        (dfeJacobian_mulVec_coords ω₀ β γ μ₁ δ α μ₂ d u).1]
      dsimp [ω₀]; rw [criticalRecruitment_def]; field_simp
    · rw [show L₀ u 1 = (dfeJacobian ω₀ β γ μ₁ δ α μ₂ d).mulVec u.ofLp 1 from
        spatialFDeriv_shiftedLepraField_zero hγμ₁ ω₀ u 1,
        (dfeJacobian_mulVec_coords ω₀ β γ μ₁ δ α μ₂ d u).2.1]
      dsimp [ω₀]; rw [criticalRecruitment_def]; field_simp
    · exact (spatialFDeriv_shiftedLepraField_zero hγμ₁ ω₀ u 2).trans
        (dfeJacobian_mulVec_coords ω₀ β γ μ₁ δ α μ₂ d u).2.2
  have hker : L₀.ker = Submodule.span ℝ {v₀} := by
    ext u
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    constructor
    · intro hu
      obtain ⟨h0, _, h2⟩ := hL₀_coords u
      rw [hu, PiLp.zero_apply] at h0 h2
      have hu2 : u 2 = u 1 * (α / (cytokineRemovalSum d + μ₂)) := by field_simp; linarith
      have hu0 : u 0 = u 1 * (-(δ + μ₁) / (γ + μ₁)) := by
        rw [hu2] at h0; field_simp at h0 ⊢; linarith
      refine ⟨u 1, ?_⟩
      ext i; fin_cases i <;> simp [v₀, hu0, hu2]
    · rintro ⟨c, rfl⟩
      obtain ⟨h0, h1, h2⟩ := hL₀_coords (c • v₀)
      ext i; fin_cases i <;> dsimp
      · rw [h0]; simp [v₀]; field_simp; ring
      · rw [h1]; simp [v₀]; field_simp; ring
      · rw [h2]; simp [v₀]; field_simp; ring
  have hℓ₁_ker : LinearMap.ker (ℓ₁ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) = L₀.range := by
    ext y
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range, ℓ₁,
      add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
    constructor
    · intro hy_mem
      refine ⟨WithLp.toLp 2 ![-y 0 / (γ + μ₁), -y 1 / (δ + μ₁), 0], ?_⟩
      obtain ⟨h0, h1, h2⟩ := hL₀_coords (WithLp.toLp 2 ![-y 0 / (γ + μ₁), -y 1 / (δ + μ₁), 0])
      ext i; fin_cases i <;> dsimp
      · rw [h0]; simp; field_simp; ring
      · rw [h1]; simp; field_simp; ring
      · rw [h2]; simp; field_simp; linarith
    · rintro ⟨x, rfl⟩
      rw [(hL₀_coords x).2.1, (hL₀_coords x).2.2]
      field_simp; ring
  have hc2 : ContDiffAt ℝ 2 F (ω₀, 0) :=
    (contDiff_shiftedLepraField β γ μ₁ δ α μ₂ d).contDiffAt.of_le le_top
  have hℓ₁_L₁ : ℓ₁ ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) ω₀) v₀) =
      α ^ 2 * β / ((γ + μ₁) * (cytokineRemovalSum d + μ₂)) := by
    rw [Bifurcation.deriv_spatialFDeriv_apply_eq_fderiv_fderiv hc2 v₀,
      fderiv_fderiv_shiftedLepraField_zero hγμ₁ ω₀]
    simp [ℓ₁, v₀]; field_simp
  have hℓ₁_D2 : ℓ₁ (fderiv ℝ (fderiv ℝ F) (ω₀, 0) (0, v₀) (0, v₀)) =
      -2 * α ^ 2 * β * (δ + μ₁) / ((γ + μ₁) * (cytokineRemovalSum d + μ₂)) := by
    rw [fderiv_fderiv_shiftedLepraField_zero hγμ₁ ω₀]
    simp [ℓ₁, v₀]; field_simp; ring
  exact ⟨hker, hℓ₁_ker, hℓ₁_L₁, hℓ₁_D2⟩

/-- **Crandall–Rabinowitz simple-eigenvalue condition at $\omega_c$**: `shiftedLepraField`
satisfies `Bifurcation.IsCrandallRabinowitzAt` at $\omega_c = \mathrm{criticalRecruitment}$ along
`transcriticalEigenvector` (`main.tex` Theorem 4, L411–413). -/
theorem isCrandallRabinowitzAt_shiftedLepraField {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α) (hμ₂ : 0 < μ₂)
    (hd : ∀ k, 0 ≤ d k) :
    Bifurcation.IsCrandallRabinowitzAt (shiftedLepraField β γ μ₁ δ α μ₂ d)
      (criticalRecruitment β γ μ₁ δ α μ₂ d) (transcriticalEigenvector γ μ₁ δ α μ₂ d) := by
  have hy : 0 ≤ cytokineRemovalSum d := cytokineRemovalSum_nonneg hd
  let F := shiftedLepraField β γ μ₁ δ α μ₂ d
  let ω₀ := criticalRecruitment β γ μ₁ δ α μ₂ d
  let v₀ := transcriticalEigenvector γ μ₁ δ α μ₂ d
  let L₀ := spatialFDeriv (𝕜 := ℝ) F 0 ω₀
  let ℓ₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    α • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
      (δ + μ₁) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let y₁ := (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) ω₀) v₀
  obtain ⟨hker, hℓ₁_ker, hℓ₁_y₁, _⟩ :=
    shiftedLepraField_critical_data hβ hγ hμ₁ hδ hα hμ₂ hd
  have hℓ₁_ne : ℓ₁ y₁ ≠ 0 := by rw [hℓ₁_y₁]; positivity
  let ℓ₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (ℓ₁ y₁)⁻¹ • ℓ₁
  have hker₀ : LinearMap.ker (ℓ₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) = L₀.range := by
    ext y
    simp only [ℓ₀, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul,
      mul_eq_zero, inv_eq_zero, or_iff_right hℓ₁_ne]
    rw [← hℓ₁_ker]; rfl
  have hex_dual : ∃! ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      LinearMap.ker (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) = L₀.range ∧ ℓ y₁ = 1 := by
    refine ⟨ℓ₀, ⟨hker₀, by simp [ℓ₀, inv_mul_cancel₀ hℓ₁_ne]⟩, fun ℓ' ⟨hker', hy'⟩ ↦ ?_⟩
    ext y
    have hdiff : y - ℓ' y • y₁ ∈ L₀.range := by
      rw [← hker']; change ℓ' (y - ℓ' y • y₁) = 0
      rw [map_sub, map_smul, hy', smul_eq_mul, mul_one, sub_self]
    have h0 : ℓ₀ (y - ℓ' y • y₁) = 0 := by
      change y - ℓ' y • y₁ ∈ LinearMap.ker (ℓ₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
      rwa [hker₀]
    rw [map_sub, map_smul, show ℓ₀ y₁ = 1 from by simp [ℓ₀, inv_mul_cancel₀ hℓ₁_ne],
      smul_eq_mul, mul_one] at h0
    linarith
  obtain ⟨hcl, hrk, htrans⟩ :=
    (Bifurcation.isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual L₀ y₁).mpr hex_dual
  exact ⟨(contDiff_shiftedLepraField β γ μ₁ δ α μ₂ d).contDiffAt.of_le le_top,
    Eventually.of_forall (shiftedLepraField_zero (by linarith)),
    fun h0 ↦ by have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h0; simp at h1,
    hker, hcl, hrk, htrans⟩

/-- Global characterization of strict positive-orthant membership for `endemicEquilibrium`:
$E^*(\omega) \in \mathbb{R}_+^3$ if and only if $\mathcal{R}_0(\omega) > 1$ (equivalently
$\omega > \omega_c$). -/
theorem endemicEquilibrium_mem_positiveOrthant_iff_of_pos {ω β γ μ₁ δ α μ₂ : ℝ}
    {d : Fin 7 → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α) (hμ₂ : 0 < μ₂)
    (hd : ∀ k, 0 ≤ d k) :
    endemicEquilibrium ω β γ μ₁ δ α μ₂ d ∈ positiveOrthant ↔
      1 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d := by
  have hy : 0 ≤ cytokineRemovalSum d := cytokineRemovalSum_nonneg hd
  rw [mem_positiveOrthant_iff_coords,
    endemicEquilibrium_one_eq_reproduction hβ.ne' (by linarith) (by linarith) hα.ne'
      (by linarith),
    endemicEquilibrium_two_eq_reproduction hβ.ne' (by linarith) (by linarith) (by linarith)]
  constructor
  · rintro ⟨_, _, h2⟩
    have hfac : 0 < (γ + μ₁) / β := by positivity
    rw [show (γ + μ₁) * (basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1) / β =
      ((γ + μ₁) / β) * (basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1) by ring] at h2
    linarith [(mul_pos_iff_of_pos_left hfac).mp h2]
  · intro hr
    have hr1 : 0 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1 := sub_pos.mpr hr
    refine ⟨by rw [endemicEquilibrium_apply_zero]; positivity, by positivity, by positivity⟩

/-- **Theorem 4b (Rigorous Forward Transcritical Bifurcation at $\omega_c$ / $\mathcal{R}_0 = 1$)**
(`main.tex` L411–413, L496): with complement $Z = \ker \pi_1$, the bifurcating parameter curve
satisfies $\mu'(0) = \delta + \mu_1 > 0$ (forward), $\omega_c$ is a bifurcation point of
`shiftedLepraField`, and the inverted $C^\infty$ nontrivial branch $\omega \mapsto E_0(\omega) +
x(\sigma(\omega))$ solves `lepraField`, has $\sigma(\omega) > 0 \iff \omega > \omega_c$ with
$\sigma'(\omega_c) = (\delta + \mu_1)^{-1}$, coincides with `endemicEquilibrium`, and enters
`positiveOrthant` iff $\mathcal{R}_0 > 1$. -/
theorem theorem4_forward_transcritical_bifurcation {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α) (hμ₂ : 0 < μ₂)
    (hd : ∀ k, 0 ≤ d k) :
    let F := shiftedLepraField β γ μ₁ δ α μ₂ d
    let ω₀ := criticalRecruitment β γ μ₁ δ α μ₂ d
    let v₀ := transcriticalEigenvector γ μ₁ δ α μ₂ d
    let φ₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    let Z : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := LinearMap.ker (φ₀ : _ →ₗ[ℝ] ℝ)
    let hZ_cl : IsClosed (Z : Set (EuclideanSpace ℝ (Fin 3))) := ContinuousLinearMap.isClosed_ker φ₀
    let hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z := by
      let ψ := ContinuousLinearMap.toSpanSingleton ℝ v₀
      have hE : ψ.range = Submodule.span ℝ {v₀} := by
        ext x; simp [ψ, Submodule.mem_span_singleton]
      exact (hE ▸ ψ.isTopCompl_range_ker_of_leftInverse φ₀ (fun c ↦ by simp [ψ, φ₀, v₀])).isCompl
    let hCR := isCrandallRabinowitzAt_shiftedLepraField hβ hγ hμ₁ hδ hα hμ₂ hd
    let hFcd : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) F univ :=
      (contDiff_shiftedLepraField β γ μ₁ δ α μ₂ d).contDiffOn.of_le le_top
    let μCurve := Bifurcation.crandallRabinowitzParam isOpen_univ (mem_univ (ω₀, 0))
      (le_top : (1 : ℕ∞) ≤ ⊤) hFcd hCR hZ_cl hZ_compl
    let xCurve := Bifurcation.crandallRabinowitzState isOpen_univ (mem_univ (ω₀, 0))
      (le_top : (1 : ℕ∞) ≤ ⊤) hFcd hCR hZ_cl hZ_compl
    Bifurcation.IsBifurcationPoint F ω₀ ∧
      _root_.deriv μCurve 0 = δ + μ₁ ∧
      0 < _root_.deriv μCurve 0 ∧
      ∃ η₁ > (0 : ℝ), ∃ sBranch : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) sBranch (Ioo (ω₀ - η₁) (ω₀ + η₁)) ∧
        sBranch ω₀ = 0 ∧
        _root_.deriv sBranch ω₀ = (δ + μ₁)⁻¹ ∧
        ∀ ω ∈ Ioo (ω₀ - η₁) (ω₀ + η₁),
          lepraField ω β γ μ₁ δ α μ₂ d (diseaseFreeEquilibrium ω γ μ₁ + xCurve (sBranch ω)) = 0 ∧
          sBranch ω = (ω - ω₀) / (δ + μ₁) ∧
          (0 < sBranch ω ↔ ω₀ < ω) ∧
          diseaseFreeEquilibrium ω γ μ₁ + xCurve (sBranch ω) =
            endemicEquilibrium ω β γ μ₁ δ α μ₂ d ∧
          (diseaseFreeEquilibrium ω γ μ₁ + xCurve (sBranch ω) ∈ positiveOrthant ↔
            1 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d) := by
  intro F ω₀ v₀ φ₀ Z hZ_cl hZ_compl hCR hFcd μCurve xCurve
  have hy : 0 ≤ cytokineRemovalSum d := cytokineRemovalSum_nonneg hd
  have hγμ₁ : γ + μ₁ ≠ 0 := by linarith
  have hδμ₁ : δ + μ₁ ≠ 0 := by linarith
  have hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0 := by linarith
  let ℓ₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    α • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
      (δ + μ₁) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  obtain ⟨_, hℓ₀_ker, hℓ₀_L₁, hℓ₀_D2⟩ :=
    shiftedLepraField_critical_data hβ hγ hμ₁ hδ hα hμ₂ hd
  have hderiv_μ : _root_.deriv μCurve 0 = δ + μ₁ := by
    rw [Bifurcation.deriv_crandallRabinowitzParam_zero isOpen_univ (mem_univ (ω₀, 0)) le_top hFcd
      hCR hZ_cl hZ_compl hℓ₀_ker, hℓ₀_D2, hℓ₀_L₁]
    field_simp
  have htrans_quad : fderiv ℝ (fderiv ℝ F) (ω₀, 0) (0, v₀) (0, v₀) ∉
      (spatialFDeriv (𝕜 := ℝ) F 0 ω₀).range := by
    rw [← hℓ₀_ker]
    change ℓ₀ (fderiv ℝ (fderiv ℝ F) (ω₀, 0) (0, v₀) (0, v₀)) ≠ 0
    rw [hℓ₀_D2]
    exact div_ne_zero
      (show -2 * α ^ 2 * β * (δ + μ₁) ≠ 0 by
        have : 0 < α ^ 2 * β * (δ + μ₁) := by positivity
        linarith)
      (by positivity)
  obtain ⟨_, η₁, hη₁, sBranch, hsB_cd, hsB0, _, hbr_eq, hbr_ne⟩ :=
    Bifurcation.exists_crandallRabinowitz_transcritical_inverse isOpen_univ (mem_univ (ω₀, 0))
      le_top hFcd hCR hZ_cl hZ_compl htrans_quad
  have hdom_dual : Bifurcation.crandallRabinowitzDomDual hCR.ne_zero hZ_cl hZ_compl = φ₀ :=
    (Bifurcation.crandallRabinowitzDomDual_unique hCR.ne_zero hZ_cl hZ_compl (by simp [φ₀])
      rfl).symm
  have hxCurve_one (s : ℝ) : xCurve s 1 = s := by
    have hst := Bifurcation.crandallRabinowitzDomDual_state isOpen_univ (mem_univ (ω₀, 0)) le_top
      hFcd hCR hZ_cl hZ_compl s
    rwa [hdom_dual] at hst
  have hsB_formula : ∀ ω ∈ Ioo (ω₀ - η₁) (ω₀ + η₁), sBranch ω = (ω - ω₀) / (δ + μ₁) := by
    intro ω hω
    rcases eq_or_ne ω ω₀ with rfl | hne
    · simp [hsB0]
    · rcases (shiftedLepraField_eq_zero_iff_trivial_or_endemic hβ.ne' hγμ₁ hδμ₁ hα.ne' hyμ₂
        (xCurve (sBranch ω))).mp (hbr_eq ω hω).2 with h0 | hE
      · exact absurd h0 (hbr_ne ω hω hne)
      · have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hE
        simp only [PiLp.add_apply, diseaseFreeEquilibrium_apply_one, zero_add, hxCurve_one,
          endemicEquilibrium_apply_one] at h1
        rw [h1]; simp only [ω₀, criticalRecruitment_def]; field_simp
  have hsB_deriv : _root_.deriv sBranch ω₀ = (δ + μ₁)⁻¹ := by
    have hev : sBranch =ᶠ[𝓝 ω₀] fun ω ↦ (ω - ω₀) / (δ + μ₁) := by
      filter_upwards
        [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : ω₀ ∈ Ioo (ω₀ - η₁) (ω₀ + η₁))]
        with ω hω using hsB_formula ω hω
    rw [hev.deriv_eq]
    simp [one_div]
  refine ⟨hCR.isBifurcationPoint, hderiv_μ, by linarith, η₁, hη₁, sBranch, hsB_cd, hsB0,
    hsB_deriv, fun ω hω ↦ ?_⟩
  have hsol : lepraField ω β γ μ₁ δ α μ₂ d
      (diseaseFreeEquilibrium ω γ μ₁ + xCurve (sBranch ω)) = 0 := (hbr_eq ω hω).2
  have hE : diseaseFreeEquilibrium ω γ μ₁ + xCurve (sBranch ω) =
      endemicEquilibrium ω β γ μ₁ δ α μ₂ d := by
    rcases eq_or_ne ω ω₀ with rfl | hne
    · rw [hsB0, show xCurve 0 = 0 from Bifurcation.crandallRabinowitzState_zero _ _ _ _ _ _ _,
        add_zero]
      ext i; fin_cases i <;> dsimp <;> simp only [
        diseaseFreeEquilibrium_apply_zero, diseaseFreeEquilibrium_apply_one,
        diseaseFreeEquilibrium_apply_two, endemicEquilibrium_apply_zero,
        endemicEquilibrium_apply_one, endemicEquilibrium_apply_two, ω₀, criticalRecruitment_def]
      · field_simp
      · field_simp; ring
      · field_simp; ring
    · exact ((shiftedLepraField_eq_zero_iff_trivial_or_endemic hβ.ne' hγμ₁ hδμ₁ hα.ne' hyμ₂
        (xCurve (sBranch ω))).mp hsol).resolve_left (hbr_ne ω hω hne)
  refine ⟨hsol, hsB_formula ω hω, ?_, hE, ?_⟩
  · rw [hsB_formula ω hω, div_pos_iff_of_pos_right (by linarith), sub_pos]
  · rw [hE]; exact endemicEquilibrium_mem_positiveOrthant_iff_of_pos hβ hγ hμ₁ hδ hα hμ₂ hd

/-! ### Section 4: Clinical Parameter Witnesses (Tables 1–3) -/

/-- Uniform 7-cytokine removal rate distribution $d_{1k} = y / 7$ summing to `y`
(`main.tex` L154, L237). -/
noncomputable def uniformCytokines (y : ℝ) : Fin 7 → ℝ := fun _ ↦ y / 7

theorem uniformCytokines_def (y : ℝ) : uniformCytokines y = fun _ : Fin 7 ↦ y / 7 := by rfl

@[simp]
theorem cytokineRemovalSum_uniformCytokines (y : ℝ) :
    cytokineRemovalSum (uniformCytokines y) = y := by
  rw [cytokineRemovalSum_def, uniformCytokines_def, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  ring

theorem uniformCytokines_nonneg {y : ℝ} (hy : 0 ≤ y) (k : Fin 7) :
    0 ≤ uniformCytokines y k := by rw [uniformCytokines_def]; positivity

/-- Table 2 clinical witness (`main.tex` L547, L556): $\mathcal{R}_0 \approx 0.9939 < 1$,
$E_0 \approx (55.1899, 0, 0) \in \mathbb{R}_{\ge 0}^3$, and $J_{E_0}$ is Hurwitz stable. -/
theorem table2_reproduction_bounds {d : Fin 7 → ℝ} (hy : cytokineRemovalSum d = 3 / 10000) :
    let ω : ℝ := 109 / 100; let β : ℝ := 44 / 100; let γ : ℝ := 1795 / 100000
    let μ₁ : ℝ := 18 / 10000; let δ : ℝ := 2681 / 10000; let α : ℝ := 63 / 10000
    let μ₂ : ℝ := 57 / 100
    (9938 / 10000 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d ∧
      basicReproductionNumber ω β γ μ₁ δ α μ₂ d < 9940 / 10000) ∧
    (55189 / 1000 < diseaseFreeEquilibrium ω γ μ₁ 0 ∧
      diseaseFreeEquilibrium ω γ μ₁ 0 < 55190 / 1000) ∧
    diseaseFreeEquilibrium ω γ μ₁ ∈ ODE.nonnegOrthant (Fin 3) ∧
    (dfeJacobian ω β γ μ₁ δ α μ₂ d).IsHurwitzStable := by
  intro ω β γ μ₁ δ α μ₂
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [basicReproductionNumber_def, hy]; norm_num
  · rw [basicReproductionNumber_def, hy]; norm_num
  · rw [diseaseFreeEquilibrium_apply_zero]; norm_num
  · rw [diseaseFreeEquilibrium_apply_zero]; norm_num
  · rw [ODE.mem_nonnegOrthant_iff]; intro i; fin_cases i <;> dsimp
    · rw [diseaseFreeEquilibrium_apply_zero]; norm_num
    · simp
    · simp
  · rw [Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three,
      Matrix.det_fin_three, dfeJacobian_def, hy]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- Table 3 clinical witness (`main.tex` L587, L596): $\mathcal{R}_0 \approx 29.6341 > 1$,
$E^* \approx (38.9006, 75.2748, 17.3046) \in \mathbb{R}_+^3$, and $J_{E^*}$ is Hurwitz stable. -/
theorem table3_reproduction_and_endemic_bounds {d : Fin 7 → ℝ}
    (hy : cytokineRemovalSum d = 3 / 10) :
    let ω : ℝ := 209 / 10; let β : ℝ := 3 / 100; let γ : ℝ := 1795 / 100000
    let μ₁ : ℝ := 18 / 100000; let δ : ℝ := 2681 / 10000; let α : ℝ := 2 / 10
    let μ₂ : ℝ := 57 / 100
    (29634 / 1000 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d ∧
      basicReproductionNumber ω β γ μ₁ δ α μ₂ d < 29635 / 1000) ∧
    (38900 / 1000 < endemicEquilibrium ω β γ μ₁ δ α μ₂ d 0 ∧
      endemicEquilibrium ω β γ μ₁ δ α μ₂ d 0 < 38901 / 1000) ∧
    (75274 / 1000 < endemicEquilibrium ω β γ μ₁ δ α μ₂ d 1 ∧
      endemicEquilibrium ω β γ μ₁ δ α μ₂ d 1 < 75275 / 1000) ∧
    (17304 / 1000 < endemicEquilibrium ω β γ μ₁ δ α μ₂ d 2 ∧
      endemicEquilibrium ω β γ μ₁ δ α μ₂ d 2 < 17305 / 1000) ∧
    endemicEquilibrium ω β γ μ₁ δ α μ₂ d ∈ positiveOrthant ∧
    (endemicJacobian ω β γ μ₁ δ α μ₂ d).IsHurwitzStable := by
  intro ω β γ μ₁ δ α μ₂
  have hR0 : 29634 / 1000 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d ∧
      basicReproductionNumber ω β γ μ₁ δ α μ₂ d < 29635 / 1000 := by
    rw [basicReproductionNumber_def, hy]; constructor <;> norm_num
  have h0 : 38900 / 1000 < endemicEquilibrium ω β γ μ₁ δ α μ₂ d 0 ∧
      endemicEquilibrium ω β γ μ₁ δ α μ₂ d 0 < 38901 / 1000 := by
    rw [endemicEquilibrium_apply_zero, hy]; constructor <;> norm_num
  have h1 : 75274 / 1000 < endemicEquilibrium ω β γ μ₁ δ α μ₂ d 1 ∧
      endemicEquilibrium ω β γ μ₁ δ α μ₂ d 1 < 75275 / 1000 := by
    rw [endemicEquilibrium_apply_one, hy]; constructor <;> norm_num
  have h2 : 17304 / 1000 < endemicEquilibrium ω β γ μ₁ δ α μ₂ d 2 ∧
      endemicEquilibrium ω β γ μ₁ δ α μ₂ d 2 < 17305 / 1000 := by
    rw [endemicEquilibrium_apply_two, hy]; constructor <;> norm_num
  refine ⟨hR0, h0, h1, h2, ?_, ?_⟩
  · rw [mem_positiveOrthant_iff_coords]
    exact ⟨lt_trans (by norm_num) h0.1, lt_trans (by norm_num) h1.1, lt_trans (by norm_num) h2.1⟩
  · rw [Matrix.isHurwitzStable_fin_three_iff_entries, Matrix.trace_fin_three,
      Matrix.det_fin_three, endemicJacobian_def, basicReproductionNumber_def, hy]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- Table 1 clinical witness (`main.tex` L514–534, L622): the critical recruitment rate
$\omega_c \approx 0.1288$ lies strictly inside $(0, 0.25)$, confirming that $\omega \in [0, 0.25]$
crosses $\mathcal{R}_0 = 1$, while baseline $\omega = 0.022$ gives $\mathcal{R}_0 < 1$. -/
theorem table1_criticalRecruitment_mem_Ioo {d : Fin 7 → ℝ}
    (hy : cytokineRemovalSum d = 3 / 10000) :
    let ω : ℝ := 22 / 1000; let β : ℝ := 344 / 100; let γ : ℝ := 1795 / 10000
    let μ₁ : ℝ := 18 / 10000; let δ : ℝ := 2681 / 10000; let α : ℝ := 63 / 1000
    let μ₂ : ℝ := 57 / 100
    criticalRecruitment β γ μ₁ δ α μ₂ d ∈ Ioo (0 : ℝ) (1 / 4) ∧
    (128 / 1000 < criticalRecruitment β γ μ₁ δ α μ₂ d ∧
      criticalRecruitment β γ μ₁ δ α μ₂ d < 129 / 1000) ∧
    basicReproductionNumber ω β γ μ₁ δ α μ₂ d < 1 := by
  intro ω β γ μ₁ δ α μ₂
  have hlo : 128 / 1000 < criticalRecruitment β γ μ₁ δ α μ₂ d := by
    rw [criticalRecruitment_def, hy]; norm_num
  have hhi : criticalRecruitment β γ μ₁ δ α μ₂ d < 129 / 1000 := by
    rw [criticalRecruitment_def, hy]; norm_num
  refine ⟨⟨lt_trans (by norm_num) hlo, lt_trans hhi (by norm_num)⟩, ⟨hlo, hhi⟩, ?_⟩
  rw [basicReproductionNumber_def, hy]; norm_num

/-! ### Section 6: Analytic Sensitivity and Normalized Elasticity of $\mathcal{R}_0$ -/

/-- Normalized forward sensitivity index (elasticity) $\frac{p}{f(p)} f'(p)$ of a scalar
parameter response $f$ at $p$ (`main.tex` Section 6.4–6.5). -/
noncomputable def normalizedSensitivity (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  (p / f p) * _root_.deriv f p

theorem normalizedSensitivity_def (f : ℝ → ℝ) (p : ℝ) :
    normalizedSensitivity f p = (p / f p) * _root_.deriv f p := by rfl

private lemma cytokineRemovalSum_update (d : Fin 7 → ℝ) (k : Fin 7) (x : ℝ) :
    cytokineRemovalSum (Function.update d k x) = cytokineRemovalSum d - d k + x := by
  rw [cytokineRemovalSum_def, cytokineRemovalSum_def,
    ← Finset.add_sum_erase Finset.univ d (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ (Function.update d k x) (Finset.mem_univ k)]
  have hsum : ∑ j ∈ Finset.univ.erase k, Function.update d k x j =
      ∑ j ∈ Finset.univ.erase k, d j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) x d
  rw [Function.update_self, hsum]; ring

theorem hasDerivAt_basicReproductionNumber_omega (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    HasDerivAt (fun ω' ↦ basicReproductionNumber ω' β γ μ₁ δ α μ₂ d)
      ((α * β) / ((γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂))) ω := by
  simp only [basicReproductionNumber_def]
  exact (((hasDerivAt_id ω).const_mul (α * β)).div_const _).congr_deriv (by ring)

theorem hasDerivAt_basicReproductionNumber_beta (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    HasDerivAt (fun β' ↦ basicReproductionNumber ω β' γ μ₁ δ α μ₂ d)
      ((α * ω) / ((γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂))) β := by
  have heq : (fun β' ↦ basicReproductionNumber ω β' γ μ₁ δ α μ₂ d) =
      fun β' ↦ (α * ω * β') / ((γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) := by
    ext β'; rw [basicReproductionNumber_def]; ring
  rw [heq]; exact (((hasDerivAt_id β).const_mul (α * ω)).div_const _).congr_deriv (by ring)

theorem hasDerivAt_basicReproductionNumber_alpha (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    HasDerivAt (fun α' ↦ basicReproductionNumber ω β γ μ₁ δ α' μ₂ d)
      ((β * ω) / ((γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂))) α := by
  have heq : (fun α' ↦ basicReproductionNumber ω β γ μ₁ δ α' μ₂ d) =
      fun α' ↦ (β * ω * α') / ((γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) := by
    ext α'; rw [basicReproductionNumber_def]; ring
  rw [heq]; exact (((hasDerivAt_id α).const_mul (β * ω)).div_const _).congr_deriv (by ring)

theorem hasDerivAt_basicReproductionNumber_gamma {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    HasDerivAt (fun γ' ↦ basicReproductionNumber ω β γ' μ₁ δ α μ₂ d)
      (-(α * β * ω) / ((γ + μ₁) ^ 2 * (δ + μ₁) * (cytokineRemovalSum d + μ₂))) γ := by
  simp only [basicReproductionNumber_def]
  have hden : HasDerivAt (fun γ' : ℝ ↦ (γ' + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂))
      ((δ + μ₁) * (cytokineRemovalSum d + μ₂)) γ := by
    simpa using (((hasDerivAt_id γ).add_const μ₁).mul_const (δ + μ₁)).mul_const _
  refine ((hasDerivAt_const γ (α * β * ω)).div hden
    (mul_ne_zero (mul_ne_zero hγμ₁ hδμ₁) hyμ₂)).congr_deriv ?_
  field_simp; ring

theorem hasDerivAt_basicReproductionNumber_delta {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    HasDerivAt (fun δ' ↦ basicReproductionNumber ω β γ μ₁ δ' α μ₂ d)
      (-(α * β * ω) / ((γ + μ₁) * (δ + μ₁) ^ 2 * (cytokineRemovalSum d + μ₂))) δ := by
  simp only [basicReproductionNumber_def]
  have hden : HasDerivAt (fun δ' : ℝ ↦ (γ + μ₁) * (δ' + μ₁) * (cytokineRemovalSum d + μ₂))
      ((γ + μ₁) * (cytokineRemovalSum d + μ₂)) δ := by
    simpa using (((hasDerivAt_id δ).add_const μ₁).const_mul (γ + μ₁)).mul_const _
  refine ((hasDerivAt_const δ (α * β * ω)).div hden
    (mul_ne_zero (mul_ne_zero hγμ₁ hδμ₁) hyμ₂)).congr_deriv ?_
  field_simp; ring

theorem hasDerivAt_basicReproductionNumber_mu1 {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    HasDerivAt (fun μ₁' ↦ basicReproductionNumber ω β γ μ₁' δ α μ₂ d)
      (-(α * β * ω * (γ + δ + 2 * μ₁)) /
        ((γ + μ₁) ^ 2 * (δ + μ₁) ^ 2 * (cytokineRemovalSum d + μ₂))) μ₁ := by
  simp only [basicReproductionNumber_def]
  have h1 : HasDerivAt (fun μ₁' : ℝ ↦ γ + μ₁') 1 μ₁ := by simpa using (hasDerivAt_id μ₁).const_add γ
  have h2 : HasDerivAt (fun μ₁' : ℝ ↦ δ + μ₁') 1 μ₁ := by simpa using (hasDerivAt_id μ₁).const_add δ
  have hden : HasDerivAt (fun μ₁' : ℝ ↦ (γ + μ₁') * (δ + μ₁') * (cytokineRemovalSum d + μ₂))
      ((1 * (δ + μ₁) + (γ + μ₁) * 1) * (cytokineRemovalSum d + μ₂)) μ₁ := (h1.mul h2).mul_const _
  refine ((hasDerivAt_const μ₁ (α * β * ω)).div hden
    (mul_ne_zero (mul_ne_zero hγμ₁ hδμ₁) hyμ₂)).congr_deriv ?_
  field_simp; ring

theorem hasDerivAt_basicReproductionNumber_mu2 {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    HasDerivAt (fun μ₂' ↦ basicReproductionNumber ω β γ μ₁ δ α μ₂' d)
      (-(α * β * ω) / ((γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂) ^ 2)) μ₂ := by
  simp only [basicReproductionNumber_def]
  have hden : HasDerivAt (fun μ₂' : ℝ ↦ (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂'))
      ((γ + μ₁) * (δ + μ₁)) μ₂ := by
    simpa using ((hasDerivAt_id μ₂).const_add (cytokineRemovalSum d)).const_mul _
  refine ((hasDerivAt_const μ₂ (α * β * ω)).div hden
    (mul_ne_zero (mul_ne_zero hγμ₁ hδμ₁) hyμ₂)).congr_deriv ?_
  field_simp; ring

theorem hasDerivAt_basicReproductionNumber_cytokine {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (k : Fin 7) (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0)
    (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    HasDerivAt (fun x ↦ basicReproductionNumber ω β γ μ₁ δ α μ₂ (Function.update d k x))
      (-(α * β * ω) / ((γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂) ^ 2)) (d k) := by
  have heq : (fun x ↦ basicReproductionNumber ω β γ μ₁ δ α μ₂ (Function.update d k x)) =
      fun x ↦ (α * β * ω) /
        ((γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d - d k + x + μ₂)) := by
    ext x; rw [basicReproductionNumber_def, cytokineRemovalSum_update]
  rw [heq]
  have hden : HasDerivAt
      (fun x : ℝ ↦ (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d - d k + x + μ₂))
      ((γ + μ₁) * (δ + μ₁)) (d k) := by
    simpa using (((hasDerivAt_id (d k)).const_add _).add_const μ₂).const_mul _
  have hne : (γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d - d k + d k + μ₂) ≠ 0 := by
    simpa [sub_add_cancel] using mul_ne_zero (mul_ne_zero hγμ₁ hδμ₁) hyμ₂
  refine ((hasDerivAt_const (d k) (α * β * ω)).div hden hne).congr_deriv ?_
  simp only [sub_add_cancel, zero_mul, zero_sub]; field_simp

/-- Signs of all partial derivatives of $\mathcal{R}_0$ and exact normalized elasticity indices
(`main.tex` Section 6.4–6.5). -/
theorem basicReproductionNumber_normalizedSensitivity {ω β γ μ₁ δ α μ₂ : ℝ}
    {d : Fin 7 → ℝ} (hω : 0 < ω) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ)
    (hα : 0 < α) (hμ₂ : 0 < μ₂) (hd : ∀ k, 0 ≤ d k) :
    let y := cytokineRemovalSum d
    (0 < _root_.deriv (fun ω' ↦ basicReproductionNumber ω' β γ μ₁ δ α μ₂ d) ω ∧
      0 < _root_.deriv (fun β' ↦ basicReproductionNumber ω β' γ μ₁ δ α μ₂ d) β ∧
      0 < _root_.deriv (fun α' ↦ basicReproductionNumber ω β γ μ₁ δ α' μ₂ d) α ∧
      _root_.deriv (fun γ' ↦ basicReproductionNumber ω β γ' μ₁ δ α μ₂ d) γ < 0 ∧
      _root_.deriv (fun δ' ↦ basicReproductionNumber ω β γ μ₁ δ' α μ₂ d) δ < 0 ∧
      _root_.deriv (fun μ₁' ↦ basicReproductionNumber ω β γ μ₁' δ α μ₂ d) μ₁ < 0 ∧
      _root_.deriv (fun μ₂' ↦ basicReproductionNumber ω β γ μ₁ δ α μ₂' d) μ₂ < 0 ∧
      ∀ k, _root_.deriv (fun x ↦ basicReproductionNumber ω β γ μ₁ δ α μ₂
        (Function.update d k x)) (d k) < 0) ∧
    normalizedSensitivity (fun ω' ↦ basicReproductionNumber ω' β γ μ₁ δ α μ₂ d) ω = 1 ∧
    normalizedSensitivity (fun β' ↦ basicReproductionNumber ω β' γ μ₁ δ α μ₂ d) β = 1 ∧
    normalizedSensitivity (fun α' ↦ basicReproductionNumber ω β γ μ₁ δ α' μ₂ d) α = 1 ∧
    normalizedSensitivity (fun γ' ↦ basicReproductionNumber ω β γ' μ₁ δ α μ₂ d) γ =
      -γ / (γ + μ₁) ∧
    normalizedSensitivity (fun δ' ↦ basicReproductionNumber ω β γ μ₁ δ' α μ₂ d) δ =
      -δ / (δ + μ₁) ∧
    normalizedSensitivity (fun μ₁' ↦ basicReproductionNumber ω β γ μ₁' δ α μ₂ d) μ₁ =
      -μ₁ * (1 / (γ + μ₁) + 1 / (δ + μ₁)) ∧
    normalizedSensitivity (fun μ₂' ↦ basicReproductionNumber ω β γ μ₁ δ α μ₂' d) μ₂ =
      -μ₂ / (y + μ₂) ∧
    normalizedSensitivity
      (fun y' ↦ basicReproductionNumber ω β γ μ₁ δ α μ₂ (uniformCytokines y')) y =
      -y / (y + μ₂) := by
  have hy : 0 ≤ cytokineRemovalSum d := cytokineRemovalSum_nonneg hd
  have hγμ₁ : γ + μ₁ ≠ 0 := by linarith
  have hδμ₁ : δ + μ₁ ≠ 0 := by linarith
  have hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0 := by linarith
  have hdω := (hasDerivAt_basicReproductionNumber_omega ω β γ μ₁ δ α μ₂ d).deriv
  have hdβ := (hasDerivAt_basicReproductionNumber_beta ω β γ μ₁ δ α μ₂ d).deriv
  have hdα := (hasDerivAt_basicReproductionNumber_alpha ω β γ μ₁ δ α μ₂ d).deriv
  have hdγ :=
    (hasDerivAt_basicReproductionNumber_gamma (ω := ω) (β := β) (α := α) hγμ₁ hδμ₁ hyμ₂).deriv
  have hdδ :=
    (hasDerivAt_basicReproductionNumber_delta (ω := ω) (β := β) (α := α) hγμ₁ hδμ₁ hyμ₂).deriv
  have hdμ₁ :=
    (hasDerivAt_basicReproductionNumber_mu1 (ω := ω) (β := β) (α := α) hγμ₁ hδμ₁ hyμ₂).deriv
  have hdμ₂ :=
    (hasDerivAt_basicReproductionNumber_mu2 (ω := ω) (β := β) (α := α) hγμ₁ hδμ₁ hyμ₂).deriv
  have hdk (k : Fin 7) := (hasDerivAt_basicReproductionNumber_cytokine (ω := ω) (β := β)
    (α := α) k hγμ₁ hδμ₁ hyμ₂).deriv
  have hdy : HasDerivAt (fun y' ↦ basicReproductionNumber ω β γ μ₁ δ α μ₂ (uniformCytokines y'))
      (-(α * β * ω) / ((γ + μ₁) * (δ + μ₁) * (cytokineRemovalSum d + μ₂) ^ 2))
      (cytokineRemovalSum d) := by
    have heq : (fun y' ↦ basicReproductionNumber ω β γ μ₁ δ α μ₂ (uniformCytokines y')) =
        fun y' ↦ (α * β * ω) / ((γ + μ₁) * (δ + μ₁) * (y' + μ₂)) := by
      ext y'; rw [basicReproductionNumber_def, cytokineRemovalSum_uniformCytokines]
    rw [heq]
    have hden : HasDerivAt (fun y' : ℝ ↦ (γ + μ₁) * (δ + μ₁) * (y' + μ₂))
        ((γ + μ₁) * (δ + μ₁)) (cytokineRemovalSum d) := by
      simpa using ((hasDerivAt_id (cytokineRemovalSum d)).add_const μ₂).const_mul _
    exact ((hasDerivAt_const _ (α * β * ω)).div hden
      (mul_ne_zero (mul_ne_zero hγμ₁ hδμ₁) hyμ₂)).congr_deriv (by field_simp; ring)
  refine ⟨⟨by rw [hdω]; positivity, by rw [hdβ]; positivity, by rw [hdα]; positivity, ?_, ?_, ?_,
    ?_, fun k ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdγ]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  · rw [hdδ]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  · rw [hdμ₁]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  · rw [hdμ₂]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  · rw [hdk k]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  · rw [normalizedSensitivity_def, hdω, basicReproductionNumber_def]; field_simp
  · rw [normalizedSensitivity_def, hdβ, basicReproductionNumber_def]; field_simp
  · rw [normalizedSensitivity_def, hdα, basicReproductionNumber_def]; field_simp
  · rw [normalizedSensitivity_def, hdγ, basicReproductionNumber_def]; field_simp
  · rw [normalizedSensitivity_def, hdδ, basicReproductionNumber_def]; field_simp
  · rw [normalizedSensitivity_def, hdμ₁, basicReproductionNumber_def]; field_simp; ring
  · rw [normalizedSensitivity_def, hdμ₂, basicReproductionNumber_def]; field_simp
  · rw [normalizedSensitivity_def, hdy.deriv, basicReproductionNumber_def,
      cytokineRemovalSum_uniformCytokines]
    field_simp

/-- Under Table 1 clinical parameters (`main.tex` L514–534, L793), the normalized elasticities of
$\mathcal{R}_0$ satisfy $|e_y| < 10^{-3} < |e_\gamma| < |e_\delta| < 1 = |e_\alpha| = |e_\beta| =
|e_\omega|$, explaining Section 6.4–6.5's dominance conclusions on $\alpha$, $\delta$, and $y$. -/
theorem table1_sensitivity_dominance {d : Fin 7 → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hy : cytokineRemovalSum d = 3 / 10000) :
    let ω : ℝ := 22 / 1000; let β : ℝ := 344 / 100; let γ : ℝ := 1795 / 10000
    let μ₁ : ℝ := 18 / 10000; let δ : ℝ := 2681 / 10000; let α : ℝ := 63 / 1000
    let μ₂ : ℝ := 57 / 100
    |normalizedSensitivity
        (fun y' ↦ basicReproductionNumber ω β γ μ₁ δ α μ₂ (uniformCytokines y'))
        (cytokineRemovalSum d)| < 1 / 1000 ∧
      1 / 1000 < |normalizedSensitivity
        (fun γ' ↦ basicReproductionNumber ω β γ' μ₁ δ α μ₂ d) γ| ∧
      |normalizedSensitivity (fun γ' ↦ basicReproductionNumber ω β γ' μ₁ δ α μ₂ d) γ| <
        |normalizedSensitivity (fun δ' ↦ basicReproductionNumber ω β γ μ₁ δ' α μ₂ d) δ| ∧
      |normalizedSensitivity (fun δ' ↦ basicReproductionNumber ω β γ μ₁ δ' α μ₂ d) δ| <
        |normalizedSensitivity (fun α' ↦ basicReproductionNumber ω β γ μ₁ δ α' μ₂ d) α| := by
  intro ω β γ μ₁ δ α μ₂
  have h := (basicReproductionNumber_normalizedSensitivity (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁)
    (δ := δ) (α := α) (μ₂ := μ₂) (d := d) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hd).2
  rw [h.2.2.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1, h.2.2.1, hy]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Table 4 (`main.tex` L666–678) min/max column swap witness: `min < max` for $\gamma, \mu_1,
\delta, \alpha$, whereas for $y$ the printed `Max Value` $0.0001 < 0.0005$ (`Min Value`). -/
theorem table4_y_minmax_swapped :
    (538 / 10000 : ℝ) < 763 / 10000 ∧ (305 / 10000 : ℝ) < 405 / 10000 ∧
    (2263 / 10000 : ℝ) < 3099 / 10000 ∧ (538 / 10000 : ℝ) < 763 / 10000 ∧
    (1 / 10000 : ℝ) < 5 / 10000 := by norm_num

/-! ### Section 8: Comparative Drug Effectiveness and Table 7 Ranking -/

theorem modifiedReproductionNumber_pos {ω β γ μ₁ δ α μ₂ ε ρ c : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α)
    (hμ₂ : 0 < μ₂) (hd : ∀ k, 0 ≤ d k) (hε : ε < 1) (hρ : ρ < 1) (hc : c < 1) :
    0 < modifiedReproductionNumber ω β γ μ₁ δ α μ₂ d ε ρ c := by
  have hy := cytokineRemovalSum_nonneg hd
  have h1 : 0 < 1 - ε := sub_pos.mpr hε
  have h2 : 0 < 1 - ρ := sub_pos.mpr hρ
  have h3 : 0 < 1 - c := sub_pos.mpr hc
  rw [modifiedReproductionNumber_def]; positivity

theorem modifiedReproductionNumber_eq_basic_mul {ω β γ μ₁ δ α μ₂ ε ρ c : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0)
    (hc : c ≠ 1) :
    modifiedReproductionNumber ω β γ μ₁ δ α μ₂ d ε ρ c =
      basicReproductionNumber ω β γ μ₁ δ α μ₂ d *
        (1 - ε) * (1 - ρ) * (γ + μ₁) / (γ / (1 - c) + μ₁) := by
  have hc1 : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  rw [modifiedReproductionNumber_def, basicReproductionNumber_def]; field_simp

theorem reproductionReductionPct_eq {ω β γ μ₁ δ α μ₂ ε ρ c : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α)
    (hμ₂ : 0 < μ₂) (hd : ∀ k, 0 ≤ d k) (hc : c < 1) :
    reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ c =
      100 * (1 - (1 - ε) * (1 - ρ) * (γ + μ₁) / (γ / (1 - c) + μ₁)) := by
  have hy := cytokineRemovalSum_nonneg hd
  have hc1 : 0 < 1 - c := sub_pos.mpr hc
  have hR0 := (basicReproductionNumber_pos hω hβ hγ hμ₁ hδ hα hμ₂ hd).ne'
  rw [reproductionReductionPct_def,
    modifiedReproductionNumber_eq_basic_mul (by linarith) (by linarith) (by linarith) hc.ne]
  field_simp

theorem reproductionReductionPct_strictMono_eps {ω β γ μ₁ δ α μ₂ ρ c ε₁ ε₂ : ℝ}
    {d : Fin 7 → ℝ} (hω : 0 < ω) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ)
    (hα : 0 < α) (hμ₂ : 0 < μ₂) (hd : ∀ k, 0 ≤ d k) (hρ : ρ < 1) (hc : c < 1)
    (hε : ε₁ < ε₂) :
    reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε₁ ρ c <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε₂ ρ c := by
  have hc1 : 0 < 1 - c := sub_pos.mpr hc; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hden : 0 < γ / (1 - c) + μ₁ := by positivity
  rw [reproductionReductionPct_eq hω hβ hγ hμ₁ hδ hα hμ₂ hd hc,
    reproductionReductionPct_eq hω hβ hγ hμ₁ hδ hα hμ₂ hd hc]
  have hlt : (1 - ε₂) * (1 - ρ) * (γ + μ₁) / (γ / (1 - c) + μ₁) <
      (1 - ε₁) * (1 - ρ) * (γ + μ₁) / (γ / (1 - c) + μ₁) := by gcongr
  linarith

theorem reproductionReductionPct_strictMono_rho {ω β γ μ₁ δ α μ₂ ε c ρ₁ ρ₂ : ℝ}
    {d : Fin 7 → ℝ} (hω : 0 < ω) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ)
    (hα : 0 < α) (hμ₂ : 0 < μ₂) (hd : ∀ k, 0 ≤ d k) (hε : ε < 1) (hc : c < 1)
    (hρ : ρ₁ < ρ₂) :
    reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ₁ c <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ₂ c := by
  have hc1 : 0 < 1 - c := sub_pos.mpr hc; have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  have hden : 0 < γ / (1 - c) + μ₁ := by positivity
  rw [reproductionReductionPct_eq hω hβ hγ hμ₁ hδ hα hμ₂ hd hc,
    reproductionReductionPct_eq hω hβ hγ hμ₁ hδ hα hμ₂ hd hc]
  have hlt : (1 - ε) * (1 - ρ₂) * (γ + μ₁) / (γ / (1 - c) + μ₁) <
      (1 - ε) * (1 - ρ₁) * (γ + μ₁) / (γ / (1 - c) + μ₁) := by gcongr
  linarith

theorem reproductionReductionPct_strictMono_c {ω β γ μ₁ δ α μ₂ ε ρ c₁ c₂ : ℝ}
    {d : Fin 7 → ℝ} (hω : 0 < ω) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ)
    (hα : 0 < α) (hμ₂ : 0 < μ₂) (hd : ∀ k, 0 ≤ d k) (hε : ε < 1) (hρ : ρ < 1)
    (hc₁ : c₁ < c₂) (hc₂ : c₂ < 1) :
    reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ c₁ <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ c₂ := by
  have hc₁1 : c₁ < 1 := hc₁.trans hc₂; have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ; have h1c₁ : 0 < 1 - c₁ := sub_pos.mpr hc₁1
  have h1c₂ : 0 < 1 - c₂ := sub_pos.mpr hc₂
  rw [reproductionReductionPct_eq hω hβ hγ hμ₁ hδ hα hμ₂ hd hc₁1,
    reproductionReductionPct_eq hω hβ hγ hμ₁ hδ hα hμ₂ hd hc₂]
  have hden : γ / (1 - c₁) + μ₁ < γ / (1 - c₂) + μ₁ := by
    have : γ / (1 - c₁) < γ / (1 - c₂) := div_lt_div_of_pos_left hγ h1c₂ (by linarith)
    linarith
  have hlt : (1 - ε) * (1 - ρ) * (γ + μ₁) / (γ / (1 - c₂) + μ₁) <
      (1 - ε) * (1 - ρ) * (γ + μ₁) / (γ / (1 - c₁) + μ₁) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) hden
  linarith

theorem reproductionReductionPct_mdt_gt_twoDrug {ω β γ μ₁ δ α μ₂ ε ρ c : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α)
    (hμ₂ : 0 < μ₂) (hd : ∀ k, 0 ≤ d k) (hε : ε ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1)
    (hc : c ∈ Ioo 0 1) :
    reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ 0 <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ c ∧
    reproductionReductionPct ω β γ μ₁ δ α μ₂ d 0 ρ c <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ c ∧
    reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε 0 c <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ c :=
  ⟨reproductionReductionPct_strictMono_c hω hβ hγ hμ₁ hδ hα hμ₂ hd hε.2 hρ.2 hc.1 hc.2,
   reproductionReductionPct_strictMono_eps hω hβ hγ hμ₁ hδ hα hμ₂ hd hρ.2 hc.2 hε.1,
   reproductionReductionPct_strictMono_rho hω hβ hγ hμ₁ hδ hα hμ₂ hd hε.2 hc.2 hρ.1⟩

theorem reproductionReductionPct_twoDrug_gt_oneDrug {ω β γ μ₁ δ α μ₂ ε ρ c : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α)
    (hμ₂ : 0 < μ₂) (hd : ∀ k, 0 ≤ d k) (hε : ε ∈ Ioo 0 1) (hρ : ρ ∈ Ioo 0 1)
    (hc : c ∈ Ioo 0 1) :
    (reproductionReductionPct ω β γ μ₁ δ α μ₂ d 0 ρ 0 <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ 0 ∧
     reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε 0 0 <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ 0) ∧
    (reproductionReductionPct ω β γ μ₁ δ α μ₂ d 0 ρ 0 <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d 0 ρ c ∧
     reproductionReductionPct ω β γ μ₁ δ α μ₂ d 0 0 c <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d 0 ρ c) ∧
    (reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε 0 0 <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε 0 c ∧
     reproductionReductionPct ω β γ μ₁ δ α μ₂ d 0 0 c <
      reproductionReductionPct ω β γ μ₁ δ α μ₂ d ε 0 c) :=
  ⟨⟨reproductionReductionPct_strictMono_eps hω hβ hγ hμ₁ hδ hα hμ₂ hd hρ.2 zero_lt_one hε.1,
    reproductionReductionPct_strictMono_rho hω hβ hγ hμ₁ hδ hα hμ₂ hd hε.2 zero_lt_one hρ.1⟩,
   ⟨reproductionReductionPct_strictMono_c hω hβ hγ hμ₁ hδ hα hμ₂ hd zero_lt_one hρ.2 hc.1 hc.2,
    reproductionReductionPct_strictMono_rho hω hβ hγ hμ₁ hδ hα hμ₂ hd zero_lt_one hc.2 hρ.1⟩,
   ⟨reproductionReductionPct_strictMono_c hω hβ hγ hμ₁ hδ hα hμ₂ hd hε.2 zero_lt_one hc.1 hc.2,
    reproductionReductionPct_strictMono_eps hω hβ hγ hμ₁ hδ hα hμ₂ hd zero_lt_one hc.2 hε.1⟩⟩

/-- Variant of `modifiedReproductionNumber` applying `(1 - c)⁻¹` to $\mu_1$ rather than
$\gamma$: $\gamma + \mu_1/(1-c)$, matching every printed numerical value in Table 7
(`main.tex` L1283–1295). -/
noncomputable def swappedModifiedReproductionNumber (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (ε ρ c : ℝ) : ℝ :=
  (α * (1 - ε) * β * (1 - ρ) * ω) /
    ((γ + μ₁ / (1 - c)) * (δ + μ₁) * (cytokineRemovalSum d + μ₂))

theorem swappedModifiedReproductionNumber_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (ε ρ c : ℝ) :
    swappedModifiedReproductionNumber ω β γ μ₁ δ α μ₂ d ε ρ c =
      (α * (1 - ε) * β * (1 - ρ) * ω) /
        ((γ + μ₁ / (1 - c)) * (δ + μ₁) * (cytokineRemovalSum d + μ₂)) := by rfl

/-- Percentage reduction in $\mathcal{R}_0$ under `swappedModifiedReproductionNumber`. -/
noncomputable def swappedReproductionReductionPct (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (ε ρ c : ℝ) : ℝ :=
  ((basicReproductionNumber ω β γ μ₁ δ α μ₂ d -
      swappedModifiedReproductionNumber ω β γ μ₁ δ α μ₂ d ε ρ c) /
    basicReproductionNumber ω β γ μ₁ δ α μ₂ d) * 100

theorem swappedReproductionReductionPct_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (ε ρ c : ℝ) :
    swappedReproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ c =
      ((basicReproductionNumber ω β γ μ₁ δ α μ₂ d -
          swappedModifiedReproductionNumber ω β γ μ₁ δ α μ₂ d ε ρ c) /
        basicReproductionNumber ω β γ μ₁ δ α μ₂ d) * 100 := by rfl

theorem swappedReproductionReductionPct_eq {ω β γ μ₁ δ α μ₂ ε ρ c : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : 0 < μ₁) (hδ : 0 < δ) (hα : 0 < α)
    (hμ₂ : 0 < μ₂) (hd : ∀ k, 0 ≤ d k) (hc : c < 1) :
    swappedReproductionReductionPct ω β γ μ₁ δ α μ₂ d ε ρ c =
      100 * (1 - (1 - ε) * (1 - ρ) * (γ + μ₁) / (γ + μ₁ / (1 - c))) := by
  have hy := cytokineRemovalSum_nonneg hd; have hc1 : 0 < 1 - c := sub_pos.mpr hc
  have hR0 := (basicReproductionNumber_pos hω hβ hγ hμ₁ hδ hα hμ₂ hd).ne'
  rw [swappedReproductionReductionPct_def, swappedModifiedReproductionNumber_def,
    basicReproductionNumber_def]
  field_simp

/-- **Table 7 discrepancy witness (`main.tex` L1249, L1283–1295)**: under the printed formula
`reproductionReductionPct` ($\gamma/(1-c) + \mu_1$) and Table 1 parameters, Clofazimine gives
$> 4\%$ (LE), $> 8\%$ (ME), $> 12\%$ (HE) reduction, disagreeing with Table 7's $0.043724\%$,
$0.091317\%$, $0.143575\%$; `swappedReproductionReductionPct` ($\gamma + \mu_1/(1-c)$) matches all
Table 7 entries within $10^{-6}$. -/
theorem table7_formula_discrepancy {d : Fin 7 → ℝ} (hd : ∀ k, 0 ≤ d k) :
    let ω : ℝ := 22 / 1000; let β : ℝ := 344 / 100; let γ : ℝ := 1795 / 10000
    let μ₁ : ℝ := 18 / 10000; let δ : ℝ := 2681 / 10000; let α : ℝ := 63 / 1000
    let μ₂ : ℝ := 57 / 100
    let red := reproductionReductionPct ω β γ μ₁ δ α μ₂ d
    let sw := swappedReproductionReductionPct ω β γ μ₁ δ α μ₂ d
    (4 < red 0 0 (422 / 10000) ∧ 8 < red 0 0 (843 / 10000) ∧ 12 < red 0 0 (1265 / 10000)) ∧
    (|sw 0 0 (422 / 10000) - 43724 / 1000000| < 1 / 1000000 ∧
      |sw 0 0 (843 / 10000) - 91317 / 1000000| < 1 / 1000000 ∧
      |sw 0 0 (1265 / 10000) - 143575 / 1000000| < 1 / 1000000 ∧
      |sw 0 (3 / 10) (422 / 10000) - 30030607 / 1000000| < 1 / 1000000 ∧
      |sw (788 / 10000) 0 (422 / 10000) - 7920279 / 1000000| < 1 / 1000000 ∧
      |sw (788 / 10000) (3 / 10) (422 / 10000) - 35544195 / 1000000| < 1 / 1000000) := by
  intro ω β γ μ₁ δ α μ₂ red sw
  have hred (ε ρ c : ℝ) (hc : c < 1) :
      red ε ρ c = 100 * (1 - (1 - ε) * (1 - ρ) * (γ + μ₁) / (γ / (1 - c) + μ₁)) :=
    reproductionReductionPct_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hd hc
  have hsw (ε ρ c : ℝ) (hc : c < 1) :
      sw ε ρ c = 100 * (1 - (1 - ε) * (1 - ρ) * (γ + μ₁) / (γ + μ₁ / (1 - c))) :=
    swappedReproductionReductionPct_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hd hc
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    · first | (rw [hred _ _ _ (by norm_num)]; norm_num) | (rw [hsw _ _ _ (by norm_num)]; norm_num)

/-- **Table 7 ranking invariance (`main.tex` L1277–1295)**: under Table 1 parameters, the 1-to-7
strict effectiveness ranking `Clofazimine < Dapsone < Dapsone+Clofazimine < Rifampin <
Rifampin+Clofazimine < Rifampin+Dapsone < MDT` holds at LE, ME, and HE under BOTH the printed
formula ($\gamma/(1-c) + \mu_1$) and the Table-7 numerical formula ($\gamma + \mu_1/(1-c)$). -/
theorem table7_ranking_invariance {d : Fin 7 → ℝ} (hd : ∀ k, 0 ≤ d k) :
    let ω : ℝ := 22 / 1000; let β : ℝ := 344 / 100; let γ : ℝ := 1795 / 10000
    let μ₁ : ℝ := 18 / 10000; let δ : ℝ := 2681 / 10000; let α : ℝ := 63 / 1000
    let μ₂ : ℝ := 57 / 100
    let red := reproductionReductionPct ω β γ μ₁ δ α μ₂ d
    let sw := swappedReproductionReductionPct ω β γ μ₁ δ α μ₂ d
    let chain := fun (pct : ℝ → ℝ → ℝ → ℝ) (ε ρ c : ℝ) ↦
      pct 0 0 c < pct ε 0 0 ∧ pct ε 0 0 < pct ε 0 c ∧ pct ε 0 c < pct 0 ρ 0 ∧
        pct 0 ρ 0 < pct 0 ρ c ∧ pct 0 ρ c < pct ε ρ 0 ∧ pct ε ρ 0 < pct ε ρ c
    (chain red (788 / 10000) (3 / 10) (422 / 10000) ∧
      chain red (1575 / 10000) (6 / 10) (843 / 10000) ∧
      chain red (2363 / 10000) (9 / 10) (1265 / 10000)) ∧
    (chain sw (788 / 10000) (3 / 10) (422 / 10000) ∧
      chain sw (1575 / 10000) (6 / 10) (843 / 10000) ∧
      chain sw (2363 / 10000) (9 / 10) (1265 / 10000)) ∧
    (chain red (26 / 99 * (3 / 10)) (3 / 10) (26 / 185 * (3 / 10)) ∧
      chain red (26 / 99 * (6 / 10)) (6 / 10) (26 / 185 * (6 / 10)) ∧
      chain red (26 / 99 * (9 / 10)) (9 / 10) (26 / 185 * (9 / 10))) := by
  intro ω β γ μ₁ δ α μ₂ red sw chain
  have hred (ε ρ c : ℝ) (hc : c < 1) :
      red ε ρ c = 100 * (1 - (1 - ε) * (1 - ρ) * (γ + μ₁) / (γ / (1 - c) + μ₁)) :=
    reproductionReductionPct_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hd hc
  have hsw (ε ρ c : ℝ) (hc : c < 1) :
      sw ε ρ c = 100 * (1 - (1 - ε) * (1 - ρ) * (γ + μ₁) / (γ + μ₁ / (1 - c))) :=
    swappedReproductionReductionPct_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hd hc
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first | rw [hred _ _ _ (by norm_num), hred _ _ _ (by norm_num)]
           | rw [hsw _ _ _ (by norm_num), hsw _ _ _ (by norm_num)]) <;> norm_num

end Papers.arxiv_2208_01980
