module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Quasi-exactly solvable
   extensions of the Kepler-Coulomb potential on the sphere", arXiv:2206.01033,
   https://arxiv.org/abs/2206.01033, DOI: https://doi.org/10.1016/j.aop.2023.169265. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01033.DeformedSupersymmetry

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Conditionally Deformed Shape Invariance: First Extension of the Spherical Kepler–Coulomb Potential

Formalization under standard Lean axioms of the conditionally deformed shape invariance (CDSI)
analysis and two-state quasi-exact solvability (QES) of the `m = 1` extended Kepler–Coulomb
potential on the `d`-dimensional sphere from Section 3.1 of C. Quesne, *Quasi-exactly solvable
extensions of the Kepler–Coulomb potential on the sphere*, Annals of Physics **451** (2023),
169265 (`arXiv:2206.01033v3`).

## Main declarations

* **Three-parameter superpotential ansatz and Riccati equivalence**:
  `extOneSuperpotentialAnsatz`, `extOneSuperpotentialAnsatz_def`,
  `hasDerivAt_extOneSuperpotentialAnsatz`, `dsusyPartnerPot₁_extOneSuperpotentialAnsatz`,
  `dsusyPartnerPot₂_extOneSuperpotentialAnsatz`,
  `dsusyPartnerPot₁_extOneSuperpotentialAnsatz_eq_iff`.
* **CDSI parameter resolution, constraint, ground-state energy, and partner translation**:
  `kcEffectiveL_eq_neg_half_or_nonneg`, `extOne_riccati_params_iff`, `extOneCDSIEnergy₀`,
  `extOneCDSIEnergy₀_def`, `extOneCDSI_riccati_iff_constraint`, `extOneCDSI_constraint_pos_iff`,
  `extOneCDSIGroundState`, `extOneCDSIGroundState_def`,
  `deformedSchrodingerOp_extOneCDSIGroundState`, `integrableOn_extOneCDSIGroundState_sq`,
  `extOnePartnerParams`, `extOnePartnerParams_def`, `dsusyPartnerPot₂_extOneCDSI`,
  `extOneCDSI_secondStep_iff`.
* **Compatibility and QES first extension**:
  `extOne_constraints_compatible_iff`, `extOneQESPotential`, `extOneQESPotential_def`,
  `extOneQESPotential_eq_extendedKCPotential`, `extOneSuperpotential₁`,
  `extOneSuperpotential₁_def`, `extOneSuperpotential₂`, `extOneSuperpotential₂_def`,
  `extOneEnergy₀`, `extOneEnergy₀_def`, `extOneEnergy₁`, `extOneEnergy₁_def`,
  `extOneEnergy₀_lt_extOneEnergy₁`, `extOneGroundState`, `extOneGroundState_def`,
  `extOnePartnerGroundState`, `extOnePartnerGroundState_def`, `extOneExcitedState`,
  `extOneExcitedState_def`, `extOneExcitedNode`, `extOneExcitedNode_def`,
  `dsusyOpPos_extOneSuperpotential₁_eq_of_differentiableAt`,
  `dsusyOpPos_extOnePartnerGroundState`, `deformedSchrodingerOp_extOneGroundState`,
  `deformedSchrodingerOp_extOneExcitedState`, `integrableOn_extOneGroundState_sq`,
  `integrableOn_extOneExcitedState_sq`, `extOneGroundState_pos`,
  `exists_extOneExcitedState_ne_zero`, `extOneExcitedNode_mem_Ioo_and_eq_zero_iff`,
  `extOne_reducedCharge_representations`, `extOneEnergy_benchmark_one_one_one`.

## Source correspondence

- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 3.1:
  `\label{eq:ext-V-1}`, `(3.2)`, `(3.5)`, `(3.7)`–`(3.14)`, `(3.16)`–`(3.18)`,
  `(3.22)`–`(3.27)`, and
  Figures 1–2 (`κ = L = Q = 1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2206_01033

/-! ### 1. Superpotential Ansatz and Riccati System for `m = 1` -/

/-- Three-parameter superpotential ansatz `W(r) = (ξ / r) f(r) + η + ζ r / f(r)` for the `m = 1`
extended spherical Kepler–Coulomb potential. -/
noncomputable def extOneSuperpotentialAnsatz (κ ξ η ζ r : ℝ) : ℝ :=
  ξ / r * sphereFactor κ r + η + ζ * r / sphereFactor κ r

/-- Definitional unfolding of `extOneSuperpotentialAnsatz`. -/
theorem extOneSuperpotentialAnsatz_def (κ ξ η ζ r : ℝ) :
    extOneSuperpotentialAnsatz κ ξ η ζ r =
      ξ / r * sphereFactor κ r + η + ζ * r / sphereFactor κ r := by rfl

/-- Exact derivative of `extOneSuperpotentialAnsatz κ ξ η ζ` on `(0, 1 / √κ)` (`0 < κ`). -/
theorem hasDerivAt_extOneSuperpotentialAnsatz {κ ξ η ζ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (extOneSuperpotentialAnsatz κ ξ η ζ)
      (-ξ / (r ^ 2 * sphereFactor κ r) + ζ / sphereFactor κ r ^ 3) r := by
  have heq : extOneSuperpotentialAnsatz κ ξ η ζ =
      fun s ↦ (ξ * (sphereFactor κ s / s) + η) + ζ * (s / sphereFactor κ s) := by
    ext s; rw [extOneSuperpotentialAnsatz_def]; ring
  rw [heq]
  refine ((((hasDerivAt_sphereFactor_div hκ hr).const_mul ξ).add_const η).fun_add
    ((hasDerivAt_div_sphereFactor hκ hr).const_mul ζ)).congr_deriv ?_
  ring

private lemma contDiffOn_extOneSuperpotentialAnsatz {κ : ℝ} {n : WithTop ℕ∞}
    (hκ : 0 < κ) (ξ η ζ : ℝ) :
    ContDiffOn ℝ n (extOneSuperpotentialAnsatz κ ξ η ζ) (Set.Ioo 0 (1 / √κ)) := fun r hr ↦ by
  rw [show extOneSuperpotentialAnsatz κ ξ η ζ =
    fun s ↦ (ξ / s * sphereFactor κ s + η) + ζ * s / sphereFactor κ s from
      funext fun s ↦ by rw [extOneSuperpotentialAnsatz_def]]
  have hf := contDiffAt_sphereFactor (n := n) hκ hr
  have h1 := (((contDiffAt_const (c := ξ)).div contDiffAt_id hr.1.ne').mul hf).add
    (contDiffAt_const (c := η))
  have h2 := ((contDiffAt_const (c := ζ)).mul contDiffAt_id).div hf (sphereFactor_ne_zero hκ hr)
  exact (h1.add h2).contDiffWithinAt

/-- Pointwise Riccati expansion of `dsusyPartnerPot₁` for `extOneSuperpotentialAnsatz` on
`(0, 1 / √κ)`. -/
theorem dsusyPartnerPot₁_extOneSuperpotentialAnsatz {κ ξ η ζ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₁ (sphereFactor κ) (extOneSuperpotentialAnsatz κ ξ η ζ) r =
      ξ * (ξ + 1) / r ^ 2 + 2 * ξ * η / r * sphereFactor κ r +
        2 * η * ζ * r / sphereFactor κ r +
        κ * ((ζ / κ) * (ζ / κ - 1)) / sphereFactor κ r ^ 2 +
        (-κ * ξ ^ 2 + 2 * ξ * ζ + η ^ 2 - ζ ^ 2 / κ) := by
  rw [dsusyPartnerPot₁_def, (hasDerivAt_extOneSuperpotentialAnsatz hκ hr).deriv,
    extOneSuperpotentialAnsatz_def]
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hf_ne : sphereFactor κ r ≠ 0 := sphereFactor_ne_zero hκ hr
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hf2 : sphereFactor κ r ^ 2 = 1 - κ * r ^ 2 := sq_sphereFactor_of_mem_Ioo hκ hr
  field_simp [hr_ne, hf_ne, hκ_ne]
  linear_combination (sphereFactor κ r ^ 2 * ξ ^ 2 * κ + r ^ 2 * ζ ^ 2) * hf2

/-- Pointwise Riccati expansion of `dsusyPartnerPot₂` for `extOneSuperpotentialAnsatz` on
`(0, 1 / √κ)`. -/
theorem dsusyPartnerPot₂_extOneSuperpotentialAnsatz {κ ξ η ζ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₂ (sphereFactor κ) (extOneSuperpotentialAnsatz κ ξ η ζ) r =
      ξ * (ξ - 1) / r ^ 2 + 2 * ξ * η / r * sphereFactor κ r +
        2 * η * ζ * r / sphereFactor κ r +
        κ * ((ζ / κ) * (ζ / κ + 1)) / sphereFactor κ r ^ 2 +
        (-κ * ξ ^ 2 + 2 * ξ * ζ + η ^ 2 - ζ ^ 2 / κ) := by
  rw [dsusyPartnerPot₂_def, (hasDerivAt_extOneSuperpotentialAnsatz hκ hr).deriv,
    extOneSuperpotentialAnsatz_def]
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hf_ne : sphereFactor κ r ≠ 0 := sphereFactor_ne_zero hκ hr
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hf2 : sphereFactor κ r ^ 2 = 1 - κ * r ^ 2 := sq_sphereFactor_of_mem_Ioo hκ hr
  field_simp [hr_ne, hf_ne, hκ_ne]
  linear_combination (sphereFactor κ r ^ 2 * ξ ^ 2 * κ + r ^ 2 * ζ ^ 2) * hf2

private lemma eval_extOne_basis_pythagorean {κ c₁ c₂ c₃ c₄ c₀ p s q : ℝ}
    (hκ : 0 < κ) (hp : 0 < p) (hs : 0 < s) (hpq : p < q) (hpyth : p ^ 2 + s ^ 2 = q ^ 2)
    (h : ∀ r ∈ Set.Ioo 0 (1 / √κ),
      c₁ / r ^ 2 + c₂ / r * sphereFactor κ r + c₃ * r / sphereFactor κ r +
        c₄ / sphereFactor κ r ^ 2 + c₀ = 0) :
    (q ^ 2 / p ^ 2) * (κ * c₁) + (s / p) * (√κ * c₂) + (p / s) * (c₃ / √κ) +
      (q ^ 2 / s ^ 2) * c₄ + c₀ = 0 := by
  have hq : 0 < q := lt_trans hp hpq
  have hsqrt : 0 < √κ := Real.sqrt_pos.mpr hκ
  let r : ℝ := p / (q * √κ)
  have hr_mem : r ∈ Set.Ioo 0 (1 / √κ) := by
    refine ⟨div_pos hp (mul_pos hq hsqrt), ?_⟩
    dsimp only [r]
    rw [show p / (q * √κ) = (p / q) * (1 / √κ) by ring]
    exact mul_lt_of_lt_one_left (div_pos zero_lt_one hsqrt) ((div_lt_one hq).mpr hpq)
  have hf_r : sphereFactor κ r = s / q := by
    rw [sphereFactor_def]
    have hrad : 1 - κ * r ^ 2 = (s / q) ^ 2 := by
      dsimp only [r]
      field_simp [hq.ne', hsqrt.ne']
      rw [Real.sq_sqrt hκ.le]
      linear_combination -κ * hpyth
    rw [hrad, Real.sqrt_sq (div_pos hs hq).le]
  have hr_eq := h r hr_mem
  rw [hf_r] at hr_eq
  dsimp only [r] at hr_eq
  have hp_ne := hp.ne'; have hs_ne := hs.ne'; have hq_ne := hq.ne'; have hsq_ne := hsqrt.ne'
  have hκ_eq : √κ ^ 2 = κ := Real.sq_sqrt hκ.le
  calc (q ^ 2 / p ^ 2) * (κ * c₁) + (s / p) * (√κ * c₂) + (p / s) * (c₃ / √κ) +
        (q ^ 2 / s ^ 2) * c₄ + c₀
      = (q ^ 2 / p ^ 2) * (√κ ^ 2 * c₁) + (s / p) * (√κ * c₂) + (p / s) * (c₃ / √κ) +
          (q ^ 2 / s ^ 2) * c₄ + c₀ := by rw [hκ_eq]
    _ = c₁ / (p / (q * √κ)) ^ 2 + c₂ / (p / (q * √κ)) * (s / q) +
          c₃ * (p / (q * √κ)) / (s / q) + c₄ / (s / q) ^ 2 + c₀ := by
          field_simp [hp_ne, hs_ne, hq_ne, hsq_ne]
    _ = 0 := hr_eq

private lemma extOne_basis_linear_independent {κ c₁ c₂ c₃ c₄ c₀ : ℝ} (hκ : 0 < κ)
    (h : ∀ r ∈ Set.Ioo 0 (1 / √κ),
      c₁ / r ^ 2 + c₂ / r * sphereFactor κ r + c₃ * r / sphereFactor κ r +
        c₄ / sphereFactor κ r ^ 2 + c₀ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₀ = 0 := by
  have e1 := eval_extOne_basis_pythagorean hκ (p := 3) (s := 4) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  have e2 := eval_extOne_basis_pythagorean hκ (p := 4) (s := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  have e3 := eval_extOne_basis_pythagorean hκ (p := 5) (s := 12) (q := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  have e4 := eval_extOne_basis_pythagorean hκ (p := 12) (s := 5) (q := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  have e5 := eval_extOne_basis_pythagorean hκ (p := 8) (s := 15) (q := 17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
  have ha₁ : κ * c₁ = 0 := by linarith
  have ha₂ : √κ * c₂ = 0 := by linarith
  have ha₃ : c₃ / √κ = 0 := by linarith
  have hc₄ : c₄ = 0 := by linarith
  have hc₀ : c₀ = 0 := by linarith
  have hsqrt_ne : √κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
  exact ⟨(mul_eq_zero.mp ha₁).resolve_left hκ.ne',
    (mul_eq_zero.mp ha₂).resolve_left hsqrt_ne,
    (div_eq_zero_iff.mp ha₃).resolve_right hsqrt_ne, hc₄, hc₀⟩

/-- **Exact Riccati equivalence for `m = 1`**: on `(0, 1 / √κ)` (`0 < κ`), the first DSUSY partner
potential of `extOneSuperpotentialAnsatz κ ξ η ζ` equals `extendedKCPotential κ L Q 1 B r - E₀`
if and only if the five-equation algebraic Riccati system holds. -/
theorem dsusyPartnerPot₁_extOneSuperpotentialAnsatz_eq_iff
    {κ L Q E₀ ξ η ζ : ℝ} {B : ℕ → ℝ} (hκ : 0 < κ) :
    (∀ r ∈ Set.Ioo 0 (1 / √κ),
      dsusyPartnerPot₁ (sphereFactor κ) (extOneSuperpotentialAnsatz κ ξ η ζ) r =
        extendedKCPotential κ L Q 1 B r - E₀) ↔
      ξ * (ξ + 1) = L * (L + 1) ∧
        -κ * ξ ^ 2 + 2 * ξ * ζ + η ^ 2 - ζ ^ 2 / κ = -E₀ ∧
        2 * ξ * η = -Q ∧
        2 * η * ζ = κ * B 1 ∧
        (ζ / κ) * (ζ / κ - 1) = B 2 := by
  constructor
  · intro h
    have hdiff : ∀ r ∈ Set.Ioo 0 (1 / √κ),
        (ξ * (ξ + 1) - L * (L + 1)) / r ^ 2 +
          (2 * ξ * η + Q) / r * sphereFactor κ r +
          (2 * η * ζ - κ * B 1) * r / sphereFactor κ r +
          κ * ((ζ / κ) * (ζ / κ - 1) - B 2) / sphereFactor κ r ^ 2 +
          (-κ * ξ ^ 2 + 2 * ξ * ζ + η ^ 2 - ζ ^ 2 / κ + E₀) = 0 := fun r hr ↦ by
      have hr_eq := h r hr
      rw [dsusyPartnerPot₁_extOneSuperpotentialAnsatz hκ hr, extendedKCPotential_one] at hr_eq
      linear_combination hr_eq
    obtain ⟨h1, h2, h3, h4, h5⟩ := extOne_basis_linear_independent hκ hdiff
    have h4' : (ζ / κ) * (ζ / κ - 1) - B 2 = 0 := (mul_eq_zero.mp h4).resolve_left hκ.ne'
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ r hr
    rw [dsusyPartnerPot₁_extOneSuperpotentialAnsatz hκ hr, extendedKCPotential_one,
      h1, h2, h3, h4, h5]
    ring

/-! ### 2. CDSI Parameter Resolution, Ground-State Energy, Constraint, and Eigenstate -/

/-- For ambient dimension `d ≥ 2` and angular momentum quantum number `l : ℕ`, the effective
parameter `L = kcEffectiveL l d` satisfies either `L = -1 / 2` (`d = 2, l = 0`) or `0 ≤ L`. -/
theorem kcEffectiveL_eq_neg_half_or_nonneg {l d : ℕ} (hd : 2 ≤ d) :
    kcEffectiveL l d = -1 / 2 ∨ 0 ≤ kcEffectiveL l d := by
  rw [kcEffectiveL_def]
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl1
    · left; norm_num
    · right
      have hl1' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
      linarith
  · right
    have hd3' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    linarith

/-- Unique resolution of the superpotential parameters `(ξ, η, ζ)` from the first, third, and
fourth Riccati equations under `L = -1 / 2 ∨ 0 ≤ L`, `0 < Q`, and `ξ ≤ 0`. -/
theorem extOne_riccati_params_iff {κ L Q B₁ ξ η ζ : ℝ}
    (hL : L = -1 / 2 ∨ 0 ≤ L) (hQ : 0 < Q) (hξ : ξ ≤ 0) :
    (ξ * (ξ + 1) = L * (L + 1) ∧ 2 * ξ * η = -Q ∧ 2 * η * ζ = κ * B₁) ↔
      ξ = -L - 1 ∧ η = Q / (2 * (L + 1)) ∧ ζ = κ * (L + 1) * B₁ / Q := by
  have hL1_pos : 0 < L + 1 := by rcases hL with rfl | hL0 <;> linarith
  constructor
  · rintro ⟨hquad, hξη, hηζ⟩
    have hfac : (ξ - L) * (ξ + L + 1) = 0 := by linear_combination hquad
    have hξ_val : ξ = -L - 1 := by
      rcases mul_eq_zero.mp hfac with h_eq | h_eq
      · have hξL : ξ = L := by linarith
        rcases hL with rfl | hL0
        · linarith
        · have hξ0 : ξ = 0 := le_antisymm hξ (by linarith)
          rw [hξ0] at hξη; linarith
      · linarith
    have hη_val : η = Q / (2 * (L + 1)) := by
      rw [eq_div_iff (by positivity)]; rw [hξ_val] at hξη; linarith
    have hζ_val : ζ = κ * (L + 1) * B₁ / Q := by
      rw [eq_div_iff hQ.ne']
      rw [hη_val] at hηζ
      have hL1_ne : 2 * (L + 1) ≠ 0 := by positivity
      field_simp [hL1_ne] at hηζ
      linarith
    exact ⟨hξ_val, hη_val, hζ_val⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hL1_ne : L + 1 ≠ 0 := hL1_pos.ne'
    have hQ_ne : Q ≠ 0 := hQ.ne'
    refine ⟨by ring, ?_, ?_⟩
    · field_simp [hL1_ne]; ring
    · field_simp [hL1_ne, hQ_ne]

/-- Positivity `0 < ζ` in `ζ = κ * (L + 1) * B₁ / Q` forces `0 < B₁` when `0 < κ`, `-1 < L`, and
`0 < Q`. -/
theorem extOne_B₁_pos_of_zeta_pos {κ L Q B₁ ζ : ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q) (hζ_pos : 0 < ζ)
    (hζ : ζ = κ * (L + 1) * B₁ / Q) : 0 < B₁ := by
  rw [hζ, div_pos_iff_of_pos_right hQ] at hζ_pos
  have hfac : 0 < κ * (L + 1) := mul_pos hκ (by linarith)
  exact (mul_pos_iff_of_pos_left hfac).mp hζ_pos

/-- CDSI ground-state energy `E₀` for the `m = 1` extended spherical Kepler–Coulomb potential. -/
noncomputable def extOneCDSIEnergy₀ (κ L Q B₁ : ℝ) : ℝ :=
  κ * (L + 1) ^ 2 - Q ^ 2 / (4 * (L + 1) ^ 2) +
    (κ * (L + 1) * B₁ / Q) * ((L + 1) * B₁ / Q + 2 * L + 2)

/-- Definitional unfolding of `extOneCDSIEnergy₀`. -/
theorem extOneCDSIEnergy₀_def (κ L Q B₁ : ℝ) :
    extOneCDSIEnergy₀ κ L Q B₁ =
      κ * (L + 1) ^ 2 - Q ^ 2 / (4 * (L + 1) ^ 2) +
        (κ * (L + 1) * B₁ / Q) * ((L + 1) * B₁ / Q + 2 * L + 2) := by rfl

/-- With `(ξ, η, ζ) = (-L - 1, Q / (2 (L + 1)), κ (L + 1) B_1 / Q)` and
`E₀ = extOneCDSIEnergy₀ κ L Q (B 1)`, the Riccati equation holds on `(0, 1 / √κ)` if and only if
the first CDSI parameter constraint `B 2 = ((L + 1) * B 1 / Q) * ((L + 1) * B 1 / Q - 1)` holds. -/
theorem extOneCDSI_riccati_iff_constraint {κ L Q : ℝ} {B : ℕ → ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q) :
    (∀ r ∈ Set.Ioo 0 (1 / √κ),
      dsusyPartnerPot₁ (sphereFactor κ)
        (extOneSuperpotentialAnsatz κ (-L - 1) (Q / (2 * (L + 1))) (κ * (L + 1) * B 1 / Q)) r =
        extendedKCPotential κ L Q 1 B r - extOneCDSIEnergy₀ κ L Q (B 1)) ↔
      B 2 = ((L + 1) * B 1 / Q) * ((L + 1) * B 1 / Q - 1) := by
  rw [dsusyPartnerPot₁_extOneSuperpotentialAnsatz_eq_iff hκ]
  have hL1_ne : L + 1 ≠ 0 := by linarith
  have hQ_ne : Q ≠ 0 := hQ.ne'
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have henergy : -κ * (-L - 1) ^ 2 + 2 * (-L - 1) * (κ * (L + 1) * B 1 / Q) +
        (Q / (2 * (L + 1))) ^ 2 - (κ * (L + 1) * B 1 / Q) ^ 2 / κ =
      -extOneCDSIEnergy₀ κ L Q (B 1) := by
    rw [extOneCDSIEnergy₀_def]; field_simp [hL1_ne, hQ_ne, hκ_ne]; ring
  have hzeta_div : (κ * (L + 1) * B 1 / Q) / κ = (L + 1) * B 1 / Q := by
    field_simp [hQ_ne, hκ_ne]
  constructor
  · rintro ⟨_, _, _, _, h5⟩
    rw [hzeta_div] at h5; exact h5.symm
  · intro hB2
    refine ⟨by ring, henergy, ?_, ?_, ?_⟩
    · field_simp [hL1_ne]; ring
    · field_simp [hL1_ne, hQ_ne]
    · rw [hzeta_div, hB2]

/-- Under `-1 < L`, `0 < Q`, and `0 < B₁`, the CDSI constraint parameter
`B₂ = ((L + 1) * B₁ / Q) * ((L + 1) * B₁ / Q - 1)` is strictly positive iff `Q / (L + 1) < B₁`. -/
theorem extOneCDSI_constraint_pos_iff {L Q B₁ B₂ : ℝ}
    (hL : -1 < L) (hQ : 0 < Q) (hB₁ : 0 < B₁)
    (hB₂ : B₂ = ((L + 1) * B₁ / Q) * ((L + 1) * B₁ / Q - 1)) :
    0 < B₂ ↔ Q / (L + 1) < B₁ := by
  have hL1 : 0 < L + 1 := by linarith
  have hu_pos : 0 < (L + 1) * B₁ / Q := by positivity
  rw [hB₂, mul_pos_iff_of_pos_left hu_pos, sub_pos, lt_div_iff₀ hQ, div_lt_iff₀ hL1]
  constructor <;> intro h <;> linarith

/-- CDSI ground-state wavefunction
`ψ₀(r) = r^{-ξ} exp(-(η / √κ) arcsin(√κ r)) f(r)^{ζ / κ - 1/2}`. -/
noncomputable def extOneCDSIGroundState (κ ξ η ζ r : ℝ) : ℝ :=
  r ^ (-ξ) * Real.exp (-η / √κ * Real.arcsin (√κ * r)) * sphereFactor κ r ^ (ζ / κ - 1 / 2)

/-- Definitional unfolding of `extOneCDSIGroundState`. -/
theorem extOneCDSIGroundState_def (κ ξ η ζ r : ℝ) :
    extOneCDSIGroundState κ ξ η ζ r =
      r ^ (-ξ) * Real.exp (-η / √κ * Real.arcsin (√κ * r)) *
        sphereFactor κ r ^ (ζ / κ - 1 / 2) := by rfl

private noncomputable def extOnePhase (κ ξ η ζ s : ℝ) : ℝ :=
  ξ * Real.log s + η / √κ * Real.arcsin (√κ * s) - ζ / κ * Real.log (sphereFactor κ s)

private lemma hasDerivAt_extOnePhase {κ ξ η ζ s : ℝ}
    (hκ : 0 < κ) (hs : s ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (extOnePhase κ ξ η ζ)
      (extOneSuperpotentialAnsatz κ ξ η ζ s / sphereFactor κ s) s := by
  have h1 := (Real.hasDerivAt_log hs.1.ne').const_mul ξ
  have h2 := (hasDerivAt_arcsin_sqrt_mul hκ hs).const_mul (η / √κ)
  have h3 := ((hasDerivAt_sphereFactor hκ hs).log (sphereFactor_ne_zero hκ hs)).const_mul (ζ / κ)
  refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
  rw [extOneSuperpotentialAnsatz_def]
  have hs_ne := hs.1.ne'
  have hf_ne := sphereFactor_ne_zero hκ hs
  have hsq_ne := (Real.sqrt_pos.mpr hκ).ne'
  have hκ_ne := hκ.ne'
  field_simp [hs_ne, hf_ne, hsq_ne, hκ_ne]
  ring

private lemma exp_neg_extOnePhase_eq {κ ξ η ζ s : ℝ}
    (hκ : 0 < κ) (hs : s ∈ Set.Ioo 0 (1 / √κ)) :
    (1 : ℝ) * (sphereFactor κ s) ^ (-(1 / 2 : ℝ)) * Real.exp (-extOnePhase κ ξ η ζ s) =
      extOneCDSIGroundState κ ξ η ζ s := by
  have hf_pos := sphereFactor_pos hκ hs
  dsimp only [extOnePhase]
  rw [extOneCDSIGroundState_def, one_mul,
    show -(ξ * Real.log s + η / √κ * Real.arcsin (√κ * s) -
        ζ / κ * Real.log (sphereFactor κ s)) =
      (Real.log s * (-ξ) + (-η / √κ * Real.arcsin (√κ * s))) +
        Real.log (sphereFactor κ s) * (ζ / κ) by ring,
    Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hs.1, ← Real.rpow_def_of_pos hf_pos,
    show sphereFactor κ s ^ (-(1 / 2 : ℝ)) *
        ((s ^ (-ξ) * Real.exp (-η / √κ * Real.arcsin (√κ * s))) * sphereFactor κ s ^ (ζ / κ)) =
      s ^ (-ξ) * Real.exp (-η / √κ * Real.arcsin (√κ * s)) *
        (sphereFactor κ s ^ (-(1 / 2 : ℝ)) * sphereFactor κ s ^ (ζ / κ)) by ring,
    ← Real.rpow_add hf_pos, show -(1 / 2 : ℝ) + ζ / κ = ζ / κ - 1 / 2 by ring]

/-- Annihilation `Â⁻ ψ₀ = 0` of `extOneCDSIGroundState` by `extOneSuperpotentialAnsatz` on
`(0, 1 / √κ)`. -/
theorem dsusyOpNeg_extOneCDSIGroundState {κ ξ η ζ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpNeg (sphereFactor κ) (extOneSuperpotentialAnsatz κ ξ η ζ)
      (extOneCDSIGroundState κ ξ η ζ) r = 0 := by
  have hann := dsusyOpNeg_exp_groundState_eq_zero isOpen_Ioo
    (fun _ hs ↦ sphereFactor_pos hκ hs)
    (fun _ hs ↦ hasDerivAt_extOnePhase (ξ := ξ) (η := η) (ζ := ζ) hκ hs) 1 r hr
  rw [dsusyOpNeg_congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦
    (exp_neg_extOnePhase_eq hκ hs).symm)]
  exact hann

/-- Exact deformed Schrödinger ground-state eigenvalue equation for `extOneCDSIGroundState` under
the first CDSI parameter constraint. -/
theorem deformedSchrodingerOp_extOneCDSIGroundState {κ L Q : ℝ} {B : ℕ → ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q)
    (hB₂ : B 2 = ((L + 1) * B 1 / Q) * ((L + 1) * B 1 / Q - 1)) :
    let ξ := -L - 1
    let η := Q / (2 * (L + 1))
    let ζ := κ * (L + 1) * B 1 / Q
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      deformedSchrodingerOp (sphereFactor κ) (extendedKCPotential κ L Q 1 B)
        (extOneCDSIGroundState κ ξ η ζ) r =
        extOneCDSIEnergy₀ κ L Q (B 1) * extOneCDSIGroundState κ ξ η ζ r := by
  intro ξ η ζ r hr
  have hpot := (extOneCDSI_riccati_iff_constraint hκ hL hQ).mpr hB₂
  have hV : ∀ s ∈ Set.Ioo 0 (1 / √κ), extendedKCPotential κ L Q 1 B s =
      dsusyPartnerPot₁ (sphereFactor κ) (extOneSuperpotentialAnsatz κ ξ η ζ) s +
        extOneCDSIEnergy₀ κ L Q (B 1) := fun s hs ↦ by
    rw [hpot s hs, sub_add_cancel]
  have hgs := deformedSchrodingerOp_exp_groundState isOpen_Ioo
    (fun _ hs ↦ sphereFactor_pos hκ hs) (contDiffOn_sphereFactor hκ)
    (contDiffOn_extOneSuperpotentialAnsatz hκ ξ η ζ) hV
    (fun _ hs ↦ hasDerivAt_extOnePhase hκ hs) 1 r hr
  rw [deformedSchrodingerOp_congr Filter.EventuallyEq.rfl rfl
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦
      (exp_neg_extOnePhase_eq hκ hs).symm),
    hgs, exp_neg_extOnePhase_eq hκ hr]

/-- `L²(0, 1 / √κ)` normalizability of `extOneCDSIGroundState κ ξ η ζ` whenever `0 < κ`,
`ξ < 1 / 2`, and `0 < ζ`. -/
theorem integrableOn_extOneCDSIGroundState_sq {κ ξ η ζ : ℝ}
    (hκ : 0 < κ) (hξ : ξ < 1 / 2) (hζ : 0 < ζ) :
    IntegrableOn (fun r ↦ extOneCDSIGroundState κ ξ η ζ r ^ 2)
      (Set.Ioo 0 (1 / √κ)) volume := by
  have hα : -(1 / 2 : ℝ) < -ξ := by linarith
  have hβ : -1 < ζ / κ - 1 / 2 := by
    have hpos : 0 < ζ / κ := div_pos hζ hκ
    linarith
  have hg : ContinuousOn (fun r ↦ Real.exp (-η / √κ * Real.arcsin (√κ * r)))
      (Set.Icc 0 (1 / √κ)) := by fun_prop
  refine (integrableOn_sq_rpow_mul_sphereFactor_rpow hκ hα hβ hg).congr_fun ?_ measurableSet_Ioo
  intro r _; dsimp only; rw [extOneCDSIGroundState_def]; ring

/-! ### 3. Partner Potential CDSI Translation and Second Iteration Step -/

/-- Translated extension parameter family `B'` (`B'_1 = B_1`, `B'_2 = B_2 + 2 (L + 1) B_1 / Q`) for
the DSUSY partner potential in the `m = 1` CDSI hierarchy. -/
noncomputable def extOnePartnerParams (L Q : ℝ) (B : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 2 then B 2 + 2 * (L + 1) * B 1 / Q else B k

/-- Definitional unfolding of `extOnePartnerParams`. -/
theorem extOnePartnerParams_def (L Q : ℝ) (B : ℕ → ℝ) (k : ℕ) :
    extOnePartnerParams L Q B k = if k = 2 then B 2 + 2 * (L + 1) * B 1 / Q else B k := by rfl

/-- First parameter value `B'_1 = B_1` of `extOnePartnerParams`. -/
@[simp] theorem extOnePartnerParams_one (L Q : ℝ) (B : ℕ → ℝ) :
    extOnePartnerParams L Q B 1 = B 1 := by simp [extOnePartnerParams_def]

/-- Second parameter value `B'_2 = B_2 + 2 (L + 1) B_1 / Q` of `extOnePartnerParams`. -/
@[simp] theorem extOnePartnerParams_two (L Q : ℝ) (B : ℕ → ℝ) :
    extOnePartnerParams L Q B 2 = B 2 + 2 * (L + 1) * B 1 / Q := by simp [extOnePartnerParams_def]

/-- **CDSI partner translation**: under the first CDSI parameter constraint, the partner potential
`V₂` has the exact `m = 1` extended Kepler–Coulomb shape with translated parameters `L' = L + 1`,
`Q' = Q`, `B' = extOnePartnerParams L Q B`, and additive constant `R = -E₀`. -/
theorem dsusyPartnerPot₂_extOneCDSI {κ L Q r : ℝ} {B : ℕ → ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q)
    (hB₂ : B 2 = ((L + 1) * B 1 / Q) * ((L + 1) * B 1 / Q - 1))
    (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₂ (sphereFactor κ)
      (extOneSuperpotentialAnsatz κ (-L - 1) (Q / (2 * (L + 1))) (κ * (L + 1) * B 1 / Q)) r =
      extendedKCPotential κ (L + 1) Q 1 (extOnePartnerParams L Q B) r -
        extOneCDSIEnergy₀ κ L Q (B 1) := by
  rw [dsusyPartnerPot₂_extOneSuperpotentialAnsatz hκ hr, extendedKCPotential_one,
    extOnePartnerParams_one, extOnePartnerParams_two, hB₂, extOneCDSIEnergy₀_def]
  have hL1_ne : L + 1 ≠ 0 := by linarith
  have hQ_ne : Q ≠ 0 := hQ.ne'
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hf_ne : sphereFactor κ r ≠ 0 := sphereFactor_ne_zero hκ hr
  field_simp [hL1_ne, hQ_ne, hκ_ne, hr_ne, hf_ne]
  ring

/-- **Second CDSI step and second constraint**: taking the translated partner potential as the new
starting potential with `(ξ', η', ζ') = (-L - 2, Q / (2 (L + 2)), κ (L + 2) B_1 / Q)` and
`E'_0 = extOneCDSIEnergy₀ κ (L + 1) Q (B 1)` holds on `(0, 1 / √κ)` if and only if
`B 2 = ((L + 2) * B 1 / Q) * ((L + 2) * B 1 / Q - 1) - 2 * (L + 1) * B 1 / Q`. -/
theorem extOneCDSI_secondStep_iff {κ L Q : ℝ} {B : ℕ → ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q) :
    (∀ r ∈ Set.Ioo 0 (1 / √κ),
      dsusyPartnerPot₁ (sphereFactor κ)
        (extOneSuperpotentialAnsatz κ (-L - 2) (Q / (2 * (L + 2))) (κ * (L + 2) * B 1 / Q)) r =
        extendedKCPotential κ (L + 1) Q 1 (extOnePartnerParams L Q B) r -
          extOneCDSIEnergy₀ κ (L + 1) Q (B 1)) ↔
      B 2 = ((L + 2) * B 1 / Q) * ((L + 2) * B 1 / Q - 1) - 2 * (L + 1) * B 1 / Q := by
  have hL' : -1 < L + 1 := by linarith
  have hstep := extOneCDSI_riccati_iff_constraint (B := extOnePartnerParams L Q B) hκ hL' hQ
  rw [extOnePartnerParams_one, extOnePartnerParams_two,
    show -(L + 1) - 1 = -L - 2 by ring,
    show L + 1 + 1 = L + 2 by ring] at hstep
  rw [hstep]
  constructor <;> intro h <;> linarith

/-! ### 4. Compatibility and the Two-State QES First Extension -/

/-- **Compatibility of the two CDSI constraints**: for `-1 < L`, `0 < Q`, and `0 < B 1`, the first
and second CDSI parameter constraints hold simultaneously if and only if `B 1 = Q` and
`B 2 = L * (L + 1)`. -/
theorem extOne_constraints_compatible_iff {L Q : ℝ} {B : ℕ → ℝ}
    (hL : -1 < L) (hQ : 0 < Q) (hB₁ : 0 < B 1) :
    (B 2 = ((L + 1) * B 1 / Q) * ((L + 1) * B 1 / Q - 1) ∧
      B 2 = ((L + 2) * B 1 / Q) * ((L + 2) * B 1 / Q - 1) - 2 * (L + 1) * B 1 / Q) ↔
      B 1 = Q ∧ B 2 = L * (L + 1) := by
  have hQ_ne : Q ≠ 0 := hQ.ne'
  constructor
  · rintro ⟨h1, h2⟩
    set u : ℝ := B 1 / Q
    have hu_pos : 0 < u := div_pos hB₁ hQ
    have hdiff : (2 * L + 3) * u * (u - 1) = 0 := by
      dsimp only [u]
      field_simp [hQ_ne] at h1 h2 ⊢
      linear_combination h1 - h2
    have h2L3 : 2 * L + 3 ≠ 0 := by linarith
    have hu1 : u - 1 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h2L3 hu_pos.ne')
    have hB1Q : B 1 = Q := by
      have hu_eq : B 1 / Q = 1 := by dsimp only [u] at hu1; linarith
      exact (div_eq_one_iff_eq hQ_ne).mp hu_eq
    have hB2L : B 2 = L * (L + 1) := by
      rw [h1, hB1Q]; field_simp [hQ_ne]; ring
    exact ⟨hB1Q, hB2L⟩
  · rintro ⟨hB1Q, hB2L⟩
    rw [hB1Q, hB2L]
    constructor <;> (field_simp [hQ_ne]; ring)

/-- Two-state QES `m = 1` extended spherical Kepler–Coulomb potential
`V(r) = L (L + 1) / r² - (Q / r) f(r) + κ Q r / f(r) + κ L (L + 1) / f(r)²`. -/
noncomputable def extOneQESPotential (κ L Q r : ℝ) : ℝ :=
  L * (L + 1) / r ^ 2 - Q / r * sphereFactor κ r +
    κ * Q * r / sphereFactor κ r + κ * L * (L + 1) / sphereFactor κ r ^ 2

/-- Definitional unfolding of `extOneQESPotential`. -/
theorem extOneQESPotential_def (κ L Q r : ℝ) :
    extOneQESPotential κ L Q r =
      L * (L + 1) / r ^ 2 - Q / r * sphereFactor κ r +
        κ * Q * r / sphereFactor κ r + κ * L * (L + 1) / sphereFactor κ r ^ 2 := by rfl

/-- Identification of `extOneQESPotential` with `extendedKCPotential` at `m = 1`, `B 1 = Q`, and
`B 2 = L * (L + 1)`. -/
theorem extOneQESPotential_eq_extendedKCPotential (κ L Q r : ℝ) :
    extOneQESPotential κ L Q r =
      extendedKCPotential κ L Q 1 (fun k ↦ if k = 1 then Q else L * (L + 1)) r := by
  rw [extOneQESPotential_def, extendedKCPotential_one]; simp; ring

/-- First QES superpotential `W(r) = -((L + 1) / r) f(r) + Q / (2 (L + 1)) + κ (L + 1) r / f(r)`. -/
noncomputable def extOneSuperpotential₁ (κ L Q r : ℝ) : ℝ :=
  -(L + 1) / r * sphereFactor κ r + Q / (2 * (L + 1)) + κ * (L + 1) * r / sphereFactor κ r

/-- Definitional unfolding of `extOneSuperpotential₁`. -/
theorem extOneSuperpotential₁_def (κ L Q r : ℝ) :
    extOneSuperpotential₁ κ L Q r =
      -(L + 1) / r * sphereFactor κ r + Q / (2 * (L + 1)) +
        κ * (L + 1) * r / sphereFactor κ r := by rfl

/-- Second QES superpotential
`W'(r) = -((L + 2) / r) f(r) + Q / (2 (L + 2)) + κ (L + 2) r / f(r)`. -/
noncomputable def extOneSuperpotential₂ (κ L Q r : ℝ) : ℝ :=
  -(L + 2) / r * sphereFactor κ r + Q / (2 * (L + 2)) + κ * (L + 2) * r / sphereFactor κ r

/-- Definitional unfolding of `extOneSuperpotential₂`. -/
theorem extOneSuperpotential₂_def (κ L Q r : ℝ) :
    extOneSuperpotential₂ κ L Q r =
      -(L + 2) / r * sphereFactor κ r + Q / (2 * (L + 2)) +
        κ * (L + 2) * r / sphereFactor κ r := by rfl

/-- Ground-state energy `E₀ = 4 κ (L + 1)² - Q² / (4 (L + 1)²)` of `extOneQESPotential`. -/
noncomputable def extOneEnergy₀ (κ L Q : ℝ) : ℝ :=
  4 * κ * (L + 1) ^ 2 - Q ^ 2 / (4 * (L + 1) ^ 2)

/-- Definitional unfolding of `extOneEnergy₀`. -/
theorem extOneEnergy₀_def (κ L Q : ℝ) :
    extOneEnergy₀ κ L Q = 4 * κ * (L + 1) ^ 2 - Q ^ 2 / (4 * (L + 1) ^ 2) := by rfl

/-- First-excited energy `E₁ = 4 κ (L + 2)² - Q² / (4 (L + 2)²)` of `extOneQESPotential`. -/
noncomputable def extOneEnergy₁ (κ L Q : ℝ) : ℝ :=
  4 * κ * (L + 2) ^ 2 - Q ^ 2 / (4 * (L + 2) ^ 2)

/-- Definitional unfolding of `extOneEnergy₁`. -/
theorem extOneEnergy₁_def (κ L Q : ℝ) :
    extOneEnergy₁ κ L Q = 4 * κ * (L + 2) ^ 2 - Q ^ 2 / (4 * (L + 2) ^ 2) := by rfl

/-- Strict eigenvalue ordering `E₀ < E₁` for `0 < κ`, `-1 < L`, and `0 < Q`. -/
theorem extOneEnergy₀_lt_extOneEnergy₁ {κ L Q : ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q) :
    extOneEnergy₀ κ L Q < extOneEnergy₁ κ L Q := by
  rw [extOneEnergy₀_def, extOneEnergy₁_def]
  have hL1 : 0 < L + 1 := by linarith
  have hsq : (L + 1) ^ 2 < (L + 2) ^ 2 := by nlinarith
  have h1 : 4 * κ * (L + 1) ^ 2 < 4 * κ * (L + 2) ^ 2 :=
    mul_lt_mul_of_pos_left hsq (by positivity)
  have h2 : Q ^ 2 / (4 * (L + 2) ^ 2) < Q ^ 2 / (4 * (L + 1) ^ 2) :=
    div_lt_div_of_pos_left (sq_pos_of_pos hQ) (by positivity) (by linarith)
  linarith

/-- Unnormalized ground-state wavefunction of `extOneQESPotential`:
`ψ₀(r) = r^{L + 1} exp(-(Q / (2 √κ (L + 1))) arcsin(√κ r)) f(r)^{L + 1/2}`. -/
noncomputable def extOneGroundState (κ L Q r : ℝ) : ℝ :=
  r ^ (L + 1) * Real.exp (-Q / (2 * √κ * (L + 1)) * Real.arcsin (√κ * r)) *
    sphereFactor κ r ^ (L + 1 / 2)

/-- Definitional unfolding of `extOneGroundState`. -/
theorem extOneGroundState_def (κ L Q r : ℝ) :
    extOneGroundState κ L Q r =
      r ^ (L + 1) * Real.exp (-Q / (2 * √κ * (L + 1)) * Real.arcsin (√κ * r)) *
        sphereFactor κ r ^ (L + 1 / 2) := by rfl

/-- Unnormalized partner ground-state wavefunction:
`ψ'₀(r) = r^{L + 2} exp(-(Q / (2 √κ (L + 2))) arcsin(√κ r)) f(r)^{L + 3/2}`. -/
noncomputable def extOnePartnerGroundState (κ L Q r : ℝ) : ℝ :=
  r ^ (L + 2) * Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
    sphereFactor κ r ^ (L + 3 / 2)

/-- Definitional unfolding of `extOnePartnerGroundState`. -/
theorem extOnePartnerGroundState_def (κ L Q r : ℝ) :
    extOnePartnerGroundState κ L Q r =
      r ^ (L + 2) * Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
        sphereFactor κ r ^ (L + 3 / 2) := by rfl

/-- Unnormalized first-excited wavefunction of `extOneQESPotential`:
`ψ₁(r) = r^{L + 1} exp(-(Q / (2 √κ (L + 2))) arcsin(√κ r)) f(r)^{L + 1/2}`
`× (-1 + 2 κ r² + (Q / (2 (L + 1) (L + 2))) r f(r))`. -/
noncomputable def extOneExcitedState (κ L Q r : ℝ) : ℝ :=
  r ^ (L + 1) * Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
    sphereFactor κ r ^ (L + 1 / 2) *
    (-1 + 2 * κ * r ^ 2 + Q / (2 * (L + 1) * (L + 2)) * r * sphereFactor κ r)

/-- Definitional unfolding of `extOneExcitedState`. -/
theorem extOneExcitedState_def (κ L Q r : ℝ) :
    extOneExcitedState κ L Q r =
      r ^ (L + 1) * Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
        sphereFactor κ r ^ (L + 1 / 2) *
        (-1 + 2 * κ * r ^ 2 + Q / (2 * (L + 1) * (L + 2)) * r * sphereFactor κ r) := by rfl

/-- Unique interior node `r₀` of `extOneExcitedState` on `(0, 1 / √κ)`. -/
noncomputable def extOneExcitedNode (κ L Q : ℝ) : ℝ :=
  1 / √(2 * κ) * √(1 - Q / √(Q ^ 2 + 16 * κ * (L + 1) ^ 2 * (L + 2) ^ 2))

/-- Definitional unfolding of `extOneExcitedNode`. -/
theorem extOneExcitedNode_def (κ L Q : ℝ) :
    extOneExcitedNode κ L Q =
      1 / √(2 * κ) * √(1 - Q / √(Q ^ 2 + 16 * κ * (L + 1) ^ 2 * (L + 2) ^ 2)) := by rfl

private lemma extOneSuperpotential₁_eq_ansatz {κ L Q : ℝ} :
    extOneSuperpotential₁ κ L Q =
      extOneSuperpotentialAnsatz κ (-L - 1) (Q / (2 * (L + 1))) (κ * (L + 1)) := by
  ext r; rw [extOneSuperpotential₁_def, extOneSuperpotentialAnsatz_def]; ring

private lemma extOneSuperpotential₂_eq_ansatz {κ L Q : ℝ} :
    extOneSuperpotential₂ κ L Q =
      extOneSuperpotentialAnsatz κ (-L - 2) (Q / (2 * (L + 2))) (κ * (L + 2)) := by
  ext r; rw [extOneSuperpotential₂_def, extOneSuperpotentialAnsatz_def]; ring

private lemma extOneGroundState_eq_cdsi {κ L Q r : ℝ} (hκ : 0 < κ) :
    extOneGroundState κ L Q r =
      extOneCDSIGroundState κ (-L - 1) (Q / (2 * (L + 1))) (κ * (L + 1)) r := by
  rw [extOneGroundState_def, extOneCDSIGroundState_def]
  have hκ_ne := hκ.ne'
  have h1 : -(-L - 1) = L + 1 := by ring
  have h2 : -(Q / (2 * (L + 1))) / √κ = -Q / (2 * √κ * (L + 1)) := by
    rw [neg_div', div_div, neg_div]; ring
  have h3 : κ * (L + 1) / κ - 1 / 2 = L + 1 / 2 := by field_simp [hκ_ne]; ring
  rw [h1, h2, h3]

private lemma extOnePartnerGroundState_eq_cdsi {κ L Q r : ℝ} (hκ : 0 < κ) :
    extOnePartnerGroundState κ L Q r =
      extOneCDSIGroundState κ (-L - 2) (Q / (2 * (L + 2))) (κ * (L + 2)) r := by
  rw [extOnePartnerGroundState_def, extOneCDSIGroundState_def]
  have hκ_ne := hκ.ne'
  have h1 : -(-L - 2) = L + 2 := by ring
  have h2 : -(Q / (2 * (L + 2))) / √κ = -Q / (2 * √κ * (L + 2)) := by
    rw [neg_div', div_div, neg_div]; ring
  have h3 : κ * (L + 2) / κ - 1 / 2 = L + 3 / 2 := by field_simp [hκ_ne]; ring
  rw [h1, h2, h3]

/-- Expanded first-order differential action of `dsusyOpPos` with `extOneSuperpotential₁` on
`(0, 1 / √κ)`:
`Â⁺ ψ = -f ψ' + (-((L + 1) / r) f + Q / (2 (L + 1)) + κ (L + 3 / 2) r / f) ψ`. -/
theorem dsusyOpPos_extOneSuperpotential₁_eq_of_differentiableAt {κ L Q r : ℝ} {ψ : ℝ → ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) (hψ : DifferentiableAt ℝ ψ r) :
    dsusyOpPos (sphereFactor κ) (extOneSuperpotential₁ κ L Q) ψ r =
      -sphereFactor κ r * deriv ψ r +
        (-(L + 1) / r * sphereFactor κ r + Q / (2 * (L + 1)) +
          κ * (L + 3 / 2) * r / sphereFactor κ r) * ψ r := by
  rw [dsusyOpPos_eq_of_differentiableAt (sphereFactor_pos hκ hr)
      (differentiableAt_sphereFactor hκ hr) hψ,
    deriv_sphereFactor hκ hr, extOneSuperpotential₁_def]
  congr 1; congr 1
  have hcomb : κ * (L + 1) * r / sphereFactor κ r - -κ * r / sphereFactor κ r / 2 =
      κ * (L + 3 / 2) * r / sphereFactor κ r := by
    have hf_ne := sphereFactor_ne_zero hκ hr
    field_simp [hf_ne]; ring
  linarith

/-- Exact intertwining action `Â⁺ ψ'₀(r) = (2 L + 3) ψ₁(r)` on `(0, 1 / √κ)`. -/
theorem dsusyOpPos_extOnePartnerGroundState {κ L Q r : ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyOpPos (sphereFactor κ) (extOneSuperpotential₁ κ L Q)
      (extOnePartnerGroundState κ L Q) r =
      (2 * L + 3) * extOneExcitedState κ L Q r := by
  have hann : dsusyOpNeg (sphereFactor κ) (extOneSuperpotential₂ κ L Q)
      (extOnePartnerGroundState κ L Q) r = 0 := by
    rw [extOneSuperpotential₂_eq_ansatz,
      dsusyOpNeg_congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s _ ↦
        extOnePartnerGroundState_eq_cdsi hκ)]
    exact dsusyOpNeg_extOneCDSIGroundState hκ hr
  rw [dsusyOpPos_eq_of_dsusyOpNeg_eq_zero hann, extOneSuperpotential₂_def,
    extOneSuperpotential₁_def, extOnePartnerGroundState_def, extOneExcitedState_def]
  have hL1_ne : L + 1 ≠ 0 := by linarith
  have hL2_ne : L + 2 ≠ 0 := by linarith
  have hr_pos := hr.1
  have hf_pos := sphereFactor_pos hκ hr
  have hr_split : r ^ (L + 2) = r ^ (L + 1) * r := by
    rw [show L + 2 = (L + 1) + 1 by ring, Real.rpow_add_one hr_pos.ne']
  have hf_split : sphereFactor κ r ^ (L + 3 / 2) =
      sphereFactor κ r ^ (L + 1 / 2) * sphereFactor κ r := by
    rw [show L + 3 / 2 = (L + 1 / 2) + 1 by ring, Real.rpow_add_one hf_pos.ne']
  rw [hr_split, hf_split]
  set E : ℝ := r ^ (L + 1) * Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
    sphereFactor κ r ^ (L + 1 / 2)
  have hfactor : (-(L + 2) / r * sphereFactor κ r + Q / (2 * (L + 2)) +
        κ * (L + 2) * r / sphereFactor κ r +
        (-(L + 1) / r * sphereFactor κ r + Q / (2 * (L + 1)) +
          κ * (L + 1) * r / sphereFactor κ r)) * (r * sphereFactor κ r) =
      (2 * L + 3) * (-1 + 2 * κ * r ^ 2 +
        Q / (2 * (L + 1) * (L + 2)) * r * sphereFactor κ r) := by
    have hf2 := sq_sphereFactor_of_mem_Ioo hκ hr
    field_simp [hr_pos.ne', hf_pos.ne', hL1_ne, hL2_ne]
    linear_combination -(2 * L + 3) * (2 * (L + 1) * (L + 2)) * hf2
  calc (-(L + 2) / r * sphereFactor κ r + Q / (2 * (L + 2)) +
          κ * (L + 2) * r / sphereFactor κ r +
          (-(L + 1) / r * sphereFactor κ r + Q / (2 * (L + 1)) +
            κ * (L + 1) * r / sphereFactor κ r)) *
        (r ^ (L + 1) * r * Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
          (sphereFactor κ r ^ (L + 1 / 2) * sphereFactor κ r))
      = E * ((-(L + 2) / r * sphereFactor κ r + Q / (2 * (L + 2)) +
          κ * (L + 2) * r / sphereFactor κ r +
          (-(L + 1) / r * sphereFactor κ r + Q / (2 * (L + 1)) +
            κ * (L + 1) * r / sphereFactor κ r)) * (r * sphereFactor κ r)) := by
          dsimp only [E]; ring
    _ = (2 * L + 3) * (E * (-1 + 2 * κ * r ^ 2 +
          Q / (2 * (L + 1) * (L + 2)) * r * sphereFactor κ r)) := by
          rw [hfactor]; ring

/-- Exact deformed Schrödinger ground-state eigenvalue equation for `extOneGroundState` with
potential `extOneQESPotential` and energy `extOneEnergy₀` on `(0, 1 / √κ)`. -/
theorem deformedSchrodingerOp_extOneGroundState {κ L Q : ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      deformedSchrodingerOp (sphereFactor κ) (extOneQESPotential κ L Q)
        (extOneGroundState κ L Q) r =
        extOneEnergy₀ κ L Q * extOneGroundState κ L Q r := by
  intro r hr
  let B : ℕ → ℝ := fun k ↦ if k = 1 then Q else L * (L + 1)
  have hB1 : B 1 = Q := rfl
  have hB2 : B 2 = ((L + 1) * B 1 / Q) * ((L + 1) * B 1 / Q - 1) := by
    change L * (L + 1) = ((L + 1) * Q / Q) * ((L + 1) * Q / Q - 1)
    field_simp [hQ.ne']; ring
  have hzeta : κ * (L + 1) * B 1 / Q = κ * (L + 1) := by
    rw [hB1]; field_simp [hQ.ne']
  have hE : extOneCDSIEnergy₀ κ L Q (B 1) = extOneEnergy₀ κ L Q := by
    rw [extOneCDSIEnergy₀_def, extOneEnergy₀_def, hB1]
    have hL1_ne : L + 1 ≠ 0 := by linarith
    field_simp [hQ.ne', hL1_ne]; ring
  have heig := deformedSchrodingerOp_extOneCDSIGroundState (B := B) hκ hL hQ hB2 r hr
  rw [hzeta, hE] at heig
  rw [deformedSchrodingerOp_congr Filter.EventuallyEq.rfl
    (extOneQESPotential_eq_extendedKCPotential κ L Q r)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s _ ↦ extOneGroundState_eq_cdsi hκ),
    heig, ← extOneGroundState_eq_cdsi hκ]

/-- Exact deformed Schrödinger first-excited eigenvalue equation for `extOneExcitedState` with
potential `extOneQESPotential` and energy `extOneEnergy₁` on `(0, 1 / √κ)`. -/
theorem deformedSchrodingerOp_extOneExcitedState {κ L Q : ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      deformedSchrodingerOp (sphereFactor κ) (extOneQESPotential κ L Q)
        (extOneExcitedState κ L Q) r =
        extOneEnergy₁ κ L Q * extOneExcitedState κ L Q r := by
  intro r hr
  let B : ℕ → ℝ := fun k ↦ if k = 1 then Q else L * (L + 1)
  have hQ_ne := hQ.ne'
  have hL1_ne : L + 1 ≠ 0 := by linarith
  have hL2_ne : L + 2 ≠ 0 := by linarith
  have h2L3_ne : 2 * L + 3 ≠ 0 := by linarith
  have hB2 : B 2 = ((L + 1) * B 1 / Q) * ((L + 1) * B 1 / Q - 1) := by
    change L * (L + 1) = ((L + 1) * Q / Q) * ((L + 1) * Q / Q - 1)
    field_simp [hQ_ne]; ring
  have hB2' : B 2 = ((L + 2) * B 1 / Q) * ((L + 2) * B 1 / Q - 1) - 2 * (L + 1) * B 1 / Q := by
    change L * (L + 1) = ((L + 2) * Q / Q) * ((L + 2) * Q / Q - 1) - 2 * (L + 1) * Q / Q
    field_simp [hQ_ne]; ring
  have hE₀ : extOneCDSIEnergy₀ κ L Q (B 1) = extOneEnergy₀ κ L Q := by
    rw [extOneCDSIEnergy₀_def, extOneEnergy₀_def]
    dsimp only [B]; simp only [↓reduceIte]; field_simp [hQ_ne, hL1_ne]; ring
  have hE₁ : extOneCDSIEnergy₀ κ (L + 1) Q (B 1) = extOneEnergy₁ κ L Q := by
    rw [extOneCDSIEnergy₀_def, extOneEnergy₁_def, show L + 1 + 1 = L + 2 by ring]
    dsimp only [B]; simp only [↓reduceIte]; field_simp [hQ_ne, hL2_ne]; ring
  have hW₁ : extOneSuperpotential₁ κ L Q =
      extOneSuperpotentialAnsatz κ (-L - 1) (Q / (2 * (L + 1))) (κ * (L + 1) * B 1 / Q) := by
    rw [extOneSuperpotential₁_eq_ansatz]; congr 1
    dsimp only [B]; simp only [↓reduceIte]; field_simp [hQ_ne]
  have hW₂ : extOneSuperpotential₂ κ L Q =
      extOneSuperpotentialAnsatz κ (-L - 2) (Q / (2 * (L + 2))) (κ * (L + 2) * B 1 / Q) := by
    rw [extOneSuperpotential₂_eq_ansatz]; congr 1
    dsimp only [B]; simp only [↓reduceIte]; field_simp [hQ_ne]
  have hpot : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      dsusyPartnerPot₁ (sphereFactor κ) (extOneSuperpotential₂ κ L Q) s + extOneEnergy₁ κ L Q =
        dsusyPartnerPot₂ (sphereFactor κ) (extOneSuperpotential₁ κ L Q) s +
          extOneEnergy₀ κ L Q := by
    intro s hs
    have hp1 := (extOneCDSI_secondStep_iff (B := B) hκ hL hQ).mpr hB2' s hs
    have hp2 := dsusyPartnerPot₂_extOneCDSI (B := B) hκ hL hQ hB2 hs
    rw [← hW₂, hE₁] at hp1
    rw [← hW₁, hE₀] at hp2
    linarith
  have hΦ' : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      HasDerivAt (extOnePhase κ (-L - 2) (Q / (2 * (L + 2))) (κ * (L + 2)))
        (extOneSuperpotential₂ κ L Q s / sphereFactor κ s) s := fun s hs ↦ by
    rw [extOneSuperpotential₂_eq_ansatz]; exact hasDerivAt_extOnePhase hκ hs
  have hW₁_cd : ContDiffOn ℝ 1 (extOneSuperpotential₁ κ L Q) (Set.Ioo 0 (1 / √κ)) := by
    rw [extOneSuperpotential₁_eq_ansatz]; exact contDiffOn_extOneSuperpotentialAnsatz hκ _ _ _
  have hW₂_cd : ContDiffOn ℝ 1 (extOneSuperpotential₂ κ L Q) (Set.Ioo 0 (1 / √κ)) := by
    rw [extOneSuperpotential₂_eq_ansatz]; exact contDiffOn_extOneSuperpotentialAnsatz hκ _ _ _
  obtain ⟨_, _, hexc⟩ := dsusyHamiltonian₁_excitedState isOpen_Ioo
    (fun _ hs ↦ sphereFactor_pos hκ hs) (contDiffOn_sphereFactor hκ) hW₁_cd hW₂_cd hpot hΦ' 1
  have hV₁ : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      dsusyPartnerPot₁ (sphereFactor κ) (extOneSuperpotential₁ κ L Q) s + extOneEnergy₀ κ L Q =
        extOneQESPotential κ L Q s := fun s hs ↦ by
    have hp0 := (extOneCDSI_riccati_iff_constraint (B := B) hκ hL hQ).mpr hB2 s hs
    rw [← hW₁, hE₀, ← extOneQESPotential_eq_extendedKCPotential] at hp0
    linarith
  have hψ₁_ev : dsusyOpPos (sphereFactor κ) (extOneSuperpotential₁ κ L Q)
        (fun t ↦ 1 * (sphereFactor κ t) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-extOnePhase κ (-L - 2) (Q / (2 * (L + 2))) (κ * (L + 2)) t)) =ᶠ[𝓝 r]
      fun s ↦ (2 * L + 3) * extOneExcitedState κ L Q s := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    rw [dsusyOpPos_congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ by
      rw [exp_neg_extOnePhase_eq hκ ht, ← extOnePartnerGroundState_eq_cdsi hκ]),
      dsusyOpPos_extOnePartnerGroundState hκ hL hs]
  have hscaled := hexc r hr
  rw [dsusyHamiltonian₁_def,
    deformedSchrodingerOp_congr Filter.EventuallyEq.rfl (hV₁ r hr) hψ₁_ev,
    deformedSchrodingerOp_const_mul, hψ₁_ev.self_of_nhds] at hscaled
  exact mul_left_cancel₀ h2L3_ne (by linarith)

/-- Strict positivity of `extOneGroundState` on `(0, 1 / √κ)` for `0 < κ`. -/
theorem extOneGroundState_pos {κ L Q r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    0 < extOneGroundState κ L Q r := by
  rw [extOneGroundState_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hr.1 _) (Real.exp_pos _))
    (Real.rpow_pos_of_pos (sphereFactor_pos hκ hr) _)

/-- `L²(0, 1 / √κ)` normalizability of `extOneGroundState` for `0 < κ` and `-1 < L`. -/
theorem integrableOn_extOneGroundState_sq {κ L Q : ℝ} (hκ : 0 < κ) (hL : -1 < L) :
    IntegrableOn (fun r ↦ extOneGroundState κ L Q r ^ 2) (Set.Ioo 0 (1 / √κ)) volume := by
  refine (integrableOn_extOneCDSIGroundState_sq (κ := κ) (ξ := -L - 1)
    (η := Q / (2 * (L + 1))) (ζ := κ * (L + 1)) hκ (by linarith)
    (mul_pos hκ (by linarith))).congr_fun ?_ measurableSet_Ioo
  intro r _; dsimp only; rw [extOneGroundState_eq_cdsi hκ]

/-- `L²(0, 1 / √κ)` normalizability of `extOneExcitedState` for `0 < κ` and `-1 < L`. -/
theorem integrableOn_extOneExcitedState_sq {κ L Q : ℝ} (hκ : 0 < κ) (hL : -1 < L) :
    IntegrableOn (fun r ↦ extOneExcitedState κ L Q r ^ 2) (Set.Ioo 0 (1 / √κ)) volume := by
  have hα : -(1 / 2 : ℝ) < L + 1 := by linarith
  have hβ : -1 < L + 1 / 2 := by linarith
  let g : ℝ → ℝ := fun r ↦ Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
    (-1 + 2 * κ * r ^ 2 + Q / (2 * (L + 1) * (L + 2)) * r * sphereFactor κ r)
  have hg : ContinuousOn g (Set.Icc 0 (1 / √κ)) := by
    have hc1 : Continuous fun r ↦ Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) := by
      fun_prop
    have hc2 : Continuous fun r ↦
        -1 + 2 * κ * r ^ 2 + Q / (2 * (L + 1) * (L + 2)) * r * sphereFactor κ r :=
      ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).add
        ((continuous_const.mul continuous_id).mul (continuous_sphereFactor κ)))
    exact (hc1.mul hc2).continuousOn
  refine (integrableOn_sq_rpow_mul_sphereFactor_rpow hκ hα hβ hg).congr_fun ?_ measurableSet_Ioo
  intro r _; dsimp only [g]; rw [extOneExcitedState_def]; ring

/-- Non-vanishing of `extOneExcitedState` on `(0, 1 / √κ)` for `0 < κ`, `-1 < L`, and `0 < Q`. -/
theorem exists_extOneExcitedState_ne_zero {κ L Q : ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q) :
    ∃ r ∈ Set.Ioo 0 (1 / √κ), extOneExcitedState κ L Q r ≠ 0 := by
  let r : ℝ := 1 / √(2 * κ)
  have hsq_lt : √κ < √(2 * κ) := Real.sqrt_lt_sqrt hκ.le (by linarith)
  have hr_mem : r ∈ Set.Ioo 0 (1 / √κ) :=
    ⟨div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith)),
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hκ) hsq_lt⟩
  refine ⟨r, hr_mem, ?_⟩
  rw [extOneExcitedState_def]
  have hr2 : 2 * κ * r ^ 2 = 1 := by
    dsimp only [r]; rw [one_div, inv_pow, Real.sq_sqrt (by linarith)]; field_simp [hκ.ne']
  have hpoly_pos : 0 < -1 + 2 * κ * r ^ 2 +
      Q / (2 * (L + 1) * (L + 2)) * r * sphereFactor κ r := by
    rw [hr2]
    have hL1 : 0 < L + 1 := by linarith
    have hL2 : 0 < L + 2 := by linarith
    have hf_pos := sphereFactor_pos hκ hr_mem
    have hr_pos := hr_mem.1
    linarith [mul_pos (mul_pos (show 0 < Q / (2 * (L + 1) * (L + 2)) by positivity) hr_pos) hf_pos]
  have hpre_pos : 0 < r ^ (L + 1) * Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
      sphereFactor κ r ^ (L + 1 / 2) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hr_mem.1 _) (Real.exp_pos _))
      (Real.rpow_pos_of_pos (sphereFactor_pos hκ hr_mem) _)
  exact (mul_pos hpre_pos hpoly_pos).ne'

/-- **Unique interior node theorem**: for `0 < κ`, `-1 < L`, and `0 < Q`, `extOneExcitedNode κ L Q`
lies strictly inside `(0, 1 / √κ)` and is the unique zero of `extOneExcitedState κ L Q` on
`(0, 1 / √κ)`. -/
theorem extOneExcitedNode_mem_Ioo_and_eq_zero_iff {κ L Q : ℝ}
    (hκ : 0 < κ) (hL : -1 < L) (hQ : 0 < Q) :
    extOneExcitedNode κ L Q ∈ Set.Ioo 0 (1 / √κ) ∧
      ∀ r ∈ Set.Ioo 0 (1 / √κ),
        extOneExcitedState κ L Q r = 0 ↔ r = extOneExcitedNode κ L Q := by
  have hL1 : 0 < L + 1 := by linarith
  have hL2 : 0 < L + 2 := by linarith
  set D : ℝ := Q ^ 2 + 16 * κ * (L + 1) ^ 2 * (L + 2) ^ 2
  have hD_gt_Q2 : Q ^ 2 < D := by
    dsimp only [D]; linarith [show 0 < 16 * κ * (L + 1) ^ 2 * (L + 2) ^ 2 by positivity]
  have hD_pos : 0 < D := lt_trans (sq_pos_of_pos hQ) hD_gt_Q2
  have hsqrtD_gt_Q : Q < √D := by
    rw [← Real.sqrt_sq hQ.le]; exact Real.sqrt_lt_sqrt (sq_nonneg Q) hD_gt_Q2
  have hsqrtD_pos : 0 < √D := lt_trans hQ hsqrtD_gt_Q
  set w₀ : ℝ := Q / √D
  have hw₀_pos : 0 < w₀ := div_pos hQ hsqrtD_pos
  have hw₀_lt_one : w₀ < 1 := (div_lt_one hsqrtD_pos).mpr hsqrtD_gt_Q
  have h1_sub_pos : 0 < 1 - w₀ := sub_pos.mpr hw₀_lt_one
  have h1_sub_lt_one : 1 - w₀ < 1 := by linarith
  set r₀ : ℝ := extOneExcitedNode κ L Q
  have hr₀_eq : r₀ = 1 / √(2 * κ) * √(1 - w₀) := rfl
  have hr₀_pos : 0 < r₀ := by
    rw [hr₀_eq]; exact mul_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith)))
      (Real.sqrt_pos.mpr h1_sub_pos)
  have hr₀_lt : r₀ < 1 / √κ := by
    rw [hr₀_eq]
    have h1 : √(1 - w₀) < 1 := by
      calc √(1 - w₀) < √1 := Real.sqrt_lt_sqrt h1_sub_pos.le h1_sub_lt_one
        _ = 1 := Real.sqrt_one
    have h2 : √κ < √(2 * κ) := Real.sqrt_lt_sqrt hκ.le (by linarith)
    calc 1 / √(2 * κ) * √(1 - w₀) < 1 / √(2 * κ) * 1 :=
          mul_lt_mul_of_pos_left h1 (div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith)))
      _ = 1 / √(2 * κ) := mul_one _
      _ < 1 / √κ := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hκ) h2
  have hr₀_sq : 2 * κ * r₀ ^ 2 = 1 - w₀ := by
    rw [hr₀_eq, mul_pow, one_div, inv_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt h1_sub_pos.le]
    field_simp [hκ.ne']
  have hw₀_sq : w₀ ^ 2 = Q ^ 2 / D := by
    dsimp only [w₀]; rw [div_pow, Real.sq_sqrt hD_pos.le]
  refine ⟨⟨hr₀_pos, hr₀_lt⟩, fun r hr ↦ ?_⟩
  rw [extOneExcitedState_def]
  have hpre_ne : (r ^ (L + 1) * Real.exp (-Q / (2 * √κ * (L + 2)) * Real.arcsin (√κ * r)) *
      sphereFactor κ r ^ (L + 1 / 2)) ≠ 0 :=
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hr.1 _) (Real.exp_pos _))
      (Real.rpow_pos_of_pos (sphereFactor_pos hκ hr) _)).ne'
  rw [mul_eq_zero, or_iff_right hpre_ne]
  set 𝒬 : ℝ := Q / (2 * (L + 1) * (L + 2))
  have h𝒬_pos : 0 < 𝒬 := by dsimp only [𝒬]; positivity
  have hf_pos := sphereFactor_pos hκ hr
  have hf2 := sq_sphereFactor_of_mem_Ioo hκ hr
  have hlhs_pos : 0 < 𝒬 * r * sphereFactor κ r := mul_pos (mul_pos h𝒬_pos hr.1) hf_pos
  have hpoly_iff : -1 + 2 * κ * r ^ 2 + 𝒬 * r * sphereFactor κ r = 0 ↔
      0 < 1 - 2 * κ * r ^ 2 ∧ (𝒬 * r * sphereFactor κ r) ^ 2 = (1 - 2 * κ * r ^ 2) ^ 2 := by
    constructor
    · intro h0
      have heq : 𝒬 * r * sphereFactor κ r = 1 - 2 * κ * r ^ 2 := by linarith
      exact ⟨by linarith, by rw [heq]⟩
    · rintro ⟨hpos, hsq⟩
      have heq := (sq_eq_sq₀ hlhs_pos.le hpos.le).mp hsq
      linarith
  have hquad_eq : ∀ w : ℝ, w = 1 - 2 * κ * r ^ 2 →
      ((𝒬 * r * sphereFactor κ r) ^ 2 = w ^ 2 ↔ w ^ 2 = w₀ ^ 2) := fun w hw ↦ by
    have hr2_w : r ^ 2 = (1 - w) / (2 * κ) := by rw [hw]; field_simp [hκ.ne']; ring
    have hf2_w : sphereFactor κ r ^ 2 = (1 + w) / 2 := by
      rw [hf2, hr2_w]; field_simp [hκ.ne']; ring
    have hlhs : (𝒬 * r * sphereFactor κ r) ^ 2 = 𝒬 ^ 2 * (1 - w ^ 2) / (4 * κ) := by
      rw [show (𝒬 * r * sphereFactor κ r) ^ 2 = 𝒬 ^ 2 * r ^ 2 * sphereFactor κ r ^ 2 by ring,
        hr2_w, hf2_w]
      field_simp [hκ.ne']; ring
    have hD_rel : D = (4 * κ * (2 * (L + 1) * (L + 2)) ^ 2) * (𝒬 ^ 2 / (4 * κ) + 1) := by
      dsimp only [D, 𝒬]
      have hden : 2 * (L + 1) * (L + 2) ≠ 0 := by positivity
      field_simp [hκ.ne', hden]; ring
    have hQ_rel : Q ^ 2 = (4 * κ * (2 * (L + 1) * (L + 2)) ^ 2) * (𝒬 ^ 2 / (4 * κ)) := by
      dsimp only [𝒬]
      have hden : 2 * (L + 1) * (L + 2) ≠ 0 := by positivity
      field_simp [hκ.ne', hden]
    have hw₀_rel : w₀ ^ 2 = (𝒬 ^ 2 / (4 * κ)) / (𝒬 ^ 2 / (4 * κ) + 1) := by
      rw [hw₀_sq, hQ_rel, hD_rel, mul_div_mul_left _ _ (by positivity)]
    rw [hlhs, hw₀_rel]
    have hden_pos : 0 < 𝒬 ^ 2 / (4 * κ) + 1 := by positivity
    rw [eq_div_iff hden_pos.ne']
    constructor <;> intro h
    · field_simp [hκ.ne'] at h ⊢; linarith
    · field_simp [hκ.ne'] at h ⊢; linarith
  rw [hpoly_iff, hquad_eq (1 - 2 * κ * r ^ 2) rfl]
  constructor
  · rintro ⟨hw_pos, hw_sq⟩
    have hw_eq : 1 - 2 * κ * r ^ 2 = w₀ := (sq_eq_sq₀ hw_pos.le hw₀_pos.le).mp hw_sq
    have hr_sq_eq : r ^ 2 = r₀ ^ 2 := by
      have h2κ : 2 * κ * r ^ 2 = 2 * κ * r₀ ^ 2 := by rw [hr₀_sq]; linarith
      exact mul_left_cancel₀ (by positivity : 2 * κ ≠ 0) h2κ
    exact (sq_eq_sq₀ hr.1.le hr₀_pos.le).mp hr_sq_eq
  · rintro rfl
    have hw_eq : 1 - 2 * κ * r₀ ^ 2 = w₀ := by linarith [hr₀_sq]
    rw [hw_eq]
    exact ⟨hw₀_pos, rfl⟩

/-- Reduced-charge `𝒬 = kcReducedCharge L Q` representations of `extOneSuperpotential₁`,
`extOneSuperpotential₂`, `extOneEnergy₀`, and `extOneEnergy₁` for `L ≠ -1` and `L ≠ -2`. -/
theorem extOne_reducedCharge_representations {κ L Q r : ℝ} (hL₁ : L ≠ -1) (hL₂ : L ≠ -2) :
    let 𝒬 := kcReducedCharge L Q
    Q = 2 * (L + 1) * (L + 2) * 𝒬 ∧
      extOneSuperpotential₁ κ L Q r =
        -(L + 1) / r * sphereFactor κ r + (L + 2) * 𝒬 + κ * (L + 1) * r / sphereFactor κ r ∧
      extOneSuperpotential₂ κ L Q r =
        -(L + 2) / r * sphereFactor κ r + (L + 1) * 𝒬 + κ * (L + 2) * r / sphereFactor κ r ∧
      extOneEnergy₀ κ L Q = 4 * κ * (L + 1) ^ 2 - (L + 2) ^ 2 * 𝒬 ^ 2 ∧
      extOneEnergy₁ κ L Q = 4 * κ * (L + 2) ^ 2 - (L + 1) ^ 2 * 𝒬 ^ 2 := by
  intro 𝒬
  have hQ := (two_mul_add_one_mul_add_two_mul_kcReducedCharge (Q := Q) hL₁ hL₂).symm
  have hd1 := div_two_mul_add_one_eq_kcReducedCharge (Q := Q) hL₁ hL₂
  have hd2 := div_two_mul_add_two_eq_kcReducedCharge (Q := Q) hL₁ hL₂
  refine ⟨hQ, ?_, ?_, ?_, ?_⟩
  · rw [extOneSuperpotential₁_def, hd1]
  · rw [extOneSuperpotential₂_def, hd2]
  · rw [extOneEnergy₀_def, show Q ^ 2 / (4 * (L + 1) ^ 2) = (Q / (2 * (L + 1))) ^ 2 by
      rw [div_pow]; congr 1; ring, hd1]; ring
  · rw [extOneEnergy₁_def, show Q ^ 2 / (4 * (L + 2) ^ 2) = (Q / (2 * (L + 2))) ^ 2 by
      rw [div_pow]; congr 1; ring, hd2]; ring

/-- Numerical benchmark for `κ = L = Q = 1` (`E₀ = 255 / 16 = 15.9375` and
`E₁ = 1295 / 36 ≈ 35.9722`). -/
theorem extOneEnergy_benchmark_one_one_one :
    extOneEnergy₀ 1 1 1 = 255 / 16 ∧ extOneEnergy₁ 1 1 1 = 1295 / 36 := by
  rw [extOneEnergy₀_def, extOneEnergy₁_def]
  constructor <;> norm_num

end Papers.arxiv_2206_01033
