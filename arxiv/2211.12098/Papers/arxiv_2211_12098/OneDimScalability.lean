module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berrone, Tommaso Vanzan, "Weak
   scalability of domain decomposition methods for discrete fracture networks",
   arXiv:2211.12098, https://arxiv.org/abs/2211.12098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import «Papers».arxiv_2211_12098.OneDimRecurrence

/-!
# One-Dimensional OSM Weak Scalability and Neumann Non-Scalability

Formalization of Theorem 1 (`scalability_1D`, `\label{thm:scalability_1D}`) and the Neumann
non-scalability analysis from Section 2 of Stefano Berrone and Tommaso Vanzan, *Weak scalability
of domain decomposition methods for discrete fracture networks* (`arXiv:2211.12098`,
`Vanzan_mini06.tex`, lines 202–247).

## Main declarations

- **Contraction bounds**: `dirichletBoundaryRowNorm`, `dirichletInteriorRowNorm`, and
  `dirichletContractBound`, with strict contraction `< 1` independent of `N`.
- **Operator norm of `N_N M_N⁻¹`**: `norm_dirichletN_mul_dirichletMInv_two`,
  `norm_dirichletN_mul_dirichletMInv_of_three_le`, and `norm_dirichletN_mul_dirichletMInv_le`.
- **Weak scalability (Theorem 1)**: `spectralRadius_complex_dirichletIter_eq`,
  `spectralRadius_real_dirichletIter_eq`, `spectralRadius_dirichletIter_le_contractBound`,
  `spectralRadius_real_dirichletIter_le_contractBound`, `scalability_1D`,
  `norm_mem_spectrum_dirichletIter_le`, `norm_eigenvalue_dirichletIter_le`,
  `dirichlet_osm_error_contraction`, `tendsto_dirichlet_osm_error_zero`,
  `tendsto_dirichlet_osm_error_of_is1DDFNSolution`, and `exists_scalability_1D_witness`.
- **Neumann non-scalability**: `neumannIter_mulVec_one_interior` (interior row sums equal `1`),
  `one_le_norm_neumannIter`, and `norm_neumannN_mul_neumannMInv_two`.

## Source correspondence

- `Vanzan_mini06.tex`, lines 203–214 (`\label{thm:scalability_1D}`):
  `dirichletBoundaryRowNorm`, `dirichletInteriorRowNorm`, `dirichletContractBound`,
  `norm_dirichletN_mul_dirichletMInv_le`, `scalability_1D`,
  `norm_mem_spectrum_dirichletIter_le`, `norm_eigenvalue_dirichletIter_le`,
  `dirichlet_osm_error_contraction`, `tendsto_dirichlet_osm_error_zero`,
  `tendsto_dirichlet_osm_error_of_is1DDFNSolution`, `exists_scalability_1D_witness`.
- `Vanzan_mini06.tex`, lines 218–242 (Neumann non-scalability):
  `neumannIter_mulVec_one_interior`, `one_le_norm_neumannIter`,
  `norm_neumannN_mul_neumannMInv_two`.
-/

public section

namespace Papers.arxiv_2211_12098

noncomputable section

open scoped Matrix Matrix.Norms.Operator

/-! ### 1. Contraction Bounds for the Dirichlet 1D OSM Iteration -/

/-- Boundary row $\ell^1$ norm `|p γ₂ (L - γ₂) - L| / (p γ₂ (L - γ₂) + L)` of `N_N M_N⁻¹` in the
symmetric 1D staircase configuration `γ₁ + γ₂ = L`. -/
@[expose] def dirichletBoundaryRowNorm (L γ₂ p : ℝ) : ℝ :=
  |p * γ₂ * (L - γ₂) - L| / (p * γ₂ * (L - γ₂) + L)

theorem dirichletBoundaryRowNorm_def (L γ₂ p : ℝ) :
    dirichletBoundaryRowNorm L γ₂ p =
      |p * γ₂ * (L - γ₂) - L| / (p * γ₂ * (L - γ₂) + L) := rfl

/-- Interior row $\ell^1$ norm of `N_N M_N⁻¹` in the symmetric 1D staircase configuration
`γ₁ + γ₂ = L`. -/
@[expose] def dirichletInteriorRowNorm (L γ₂ p : ℝ) : ℝ :=
  (2 * p * (L - γ₂) ^ 2 + |L + (L - 2 * γ₂) * (L - γ₂) ^ 2 * p ^ 2|) /
    ((p * (L - γ₂) + 1) * (p * (L - γ₂) * (2 * γ₂ - L) + L))

theorem dirichletInteriorRowNorm_def (L γ₂ p : ℝ) :
    dirichletInteriorRowNorm L γ₂ p =
      (2 * p * (L - γ₂) ^ 2 + |L + (L - 2 * γ₂) * (L - γ₂) ^ 2 * p ^ 2|) /
        ((p * (L - γ₂) + 1) * (p * (L - γ₂) * (2 * γ₂ - L) + L)) := rfl

/-- Uniform `N`-independent $\ell^\infty$ contraction bound for the 1D Dirichlet OSM iteration
under `γ₁ + γ₂ = L`. -/
@[expose] def dirichletContractBound (L γ₂ p : ℝ) : ℝ :=
  max (dirichletBoundaryRowNorm L γ₂ p) (dirichletInteriorRowNorm L γ₂ p)

theorem dirichletContractBound_def (L γ₂ p : ℝ) :
    dirichletContractBound L γ₂ p =
      max (dirichletBoundaryRowNorm L γ₂ p) (dirichletInteriorRowNorm L γ₂ p) := rfl

private lemma two_mul_γ₂_sub_L_pos {L γ₁ γ₂ : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hsym : γ₁ + γ₂ = L) : 0 < 2 * γ₂ - L := by
  have h12 := hgeom.γ₁_lt_γ₂; linarith

/-- Nonnegativity of `dirichletBoundaryRowNorm` for staircase geometry and `p > 0`. -/
theorem dirichletBoundaryRowNorm_nonneg {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hp : 0 < p) : 0 ≤ dirichletBoundaryRowNorm L γ₂ p := by
  rw [dirichletBoundaryRowNorm_def]
  have hγ₂ := hgeom.γ₂_pos; have hL := hgeom.L_pos; have hL2 := hgeom.L_sub_γ₂_pos
  exact div_nonneg (abs_nonneg _) (by positivity)

/-- Strict contraction `< 1` of `dirichletBoundaryRowNorm` for any `p > 0`. -/
theorem dirichletBoundaryRowNorm_lt_one {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hp : 0 < p) : dirichletBoundaryRowNorm L γ₂ p < 1 := by
  rw [dirichletBoundaryRowNorm_def]
  have hγ₂ := hgeom.γ₂_pos; have hL := hgeom.L_pos; have hL2 := hgeom.L_sub_γ₂_pos
  have hprod : 0 < p * γ₂ * (L - γ₂) := by positivity
  rw [div_lt_one (by positivity), abs_lt]
  constructor <;> linarith

/-- Nonnegativity of `dirichletInteriorRowNorm` for symmetric staircase geometry and `p > 0`. -/
theorem dirichletInteriorRowNorm_nonneg {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hsym : γ₁ + γ₂ = L) (hp : 0 < p) : 0 ≤ dirichletInteriorRowNorm L γ₂ p := by
  rw [dirichletInteriorRowNorm_def]
  have hL := hgeom.L_pos; have hL2 := hgeom.L_sub_γ₂_pos
  have hd := two_mul_γ₂_sub_L_pos hgeom hsym
  exact div_nonneg (by positivity) (by positivity)

/-- Strict contraction `< 1` of `dirichletInteriorRowNorm` for symmetric staircase geometry and
`p > 0`. -/
theorem dirichletInteriorRowNorm_lt_one {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hsym : γ₁ + γ₂ = L) (hp : 0 < p) : dirichletInteriorRowNorm L γ₂ p < 1 := by
  rw [dirichletInteriorRowNorm_def]
  have hL := hgeom.L_pos; have hL2 := hgeom.L_sub_γ₂_pos
  have hd := two_mul_γ₂_sub_L_pos hgeom hsym
  rw [div_lt_one (by positivity)]
  rcases lt_or_ge (L + (L - 2 * γ₂) * (L - γ₂) ^ 2 * p ^ 2) 0 with hneg | hnonneg
  · rw [abs_of_neg hneg]
    have hid : (p * (L - γ₂) + 1) * (p * (L - γ₂) * (2 * γ₂ - L) + L) -
        (2 * p * (L - γ₂) ^ 2 - (L + (L - 2 * γ₂) * (L - γ₂) ^ 2 * p ^ 2)) =
        2 * p * (L - γ₂) * (2 * γ₂ - L) + 2 * L := by ring
    have hpos : 0 < 2 * p * (L - γ₂) * (2 * γ₂ - L) + 2 * L := by positivity
    linarith
  · rw [abs_of_nonneg hnonneg]
    have hid : (p * (L - γ₂) + 1) * (p * (L - γ₂) * (2 * γ₂ - L) + L) -
        (2 * p * (L - γ₂) ^ 2 + (L + (L - 2 * γ₂) * (L - γ₂) ^ 2 * p ^ 2)) =
        2 * p * (L - γ₂) * (2 * γ₂ - L) * (p * (L - γ₂) + 1) := by ring
    have hpos : 0 < 2 * p * (L - γ₂) * (2 * γ₂ - L) * (p * (L - γ₂) + 1) := by positivity
    linarith

/-- Nonnegativity of `dirichletContractBound` for staircase geometry and `p > 0`. -/
theorem dirichletContractBound_nonneg {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hp : 0 < p) : 0 ≤ dirichletContractBound L γ₂ p := by
  rw [dirichletContractBound_def]
  exact le_max_of_le_left (dirichletBoundaryRowNorm_nonneg hgeom hp)

/-- Strict contraction `< 1` of `dirichletContractBound` independent of `N`. -/
theorem dirichletContractBound_lt_one {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hsym : γ₁ + γ₂ = L) (hp : 0 < p) : dirichletContractBound L γ₂ p < 1 := by
  rw [dirichletContractBound_def]
  exact max_lt (dirichletBoundaryRowNorm_lt_one hgeom hp)
    (dirichletInteriorRowNorm_lt_one hgeom hsym hp)

/-! ### 2. Row $\ell^1$ Norms and $\ell^\infty$ Operator Norm of `N_N M_N⁻¹` -/

private lemma sum_norm_of_eq_ite_one {n : ℕ} (k₀ : Fin n) (x : ℝ) (f : Fin n → ℝ)
    (hf : ∀ k : Fin n, f k = if k = k₀ then x else 0) : ∑ k : Fin n, ‖f k‖ = |x| := by
  have h : ∀ k : Fin n, ‖f k‖ = if k = k₀ then |x| else 0 := fun k ↦ by
    rw [hf k]; split_ifs <;> simp [Real.norm_eq_abs]
  simp [h]

private lemma sum_norm_of_eq_ite_two {n : ℕ} {k₀ k₁ : Fin n} (hne : k₀ ≠ k₁) (x₀ x₁ : ℝ)
    (f : Fin n → ℝ)
    (hf : ∀ k : Fin n, f k = if k = k₀ then x₀ else if k = k₁ then x₁ else 0) :
    ∑ k : Fin n, ‖f k‖ = |x₀| + |x₁| := by
  have h : ∀ k : Fin n,
      ‖f k‖ = (if k = k₀ then |x₀| else 0) + (if k = k₁ then |x₁| else 0) := fun k ↦ by
    rw [hf k]
    by_cases h0 : k = k₀
    · subst h0; simp [hne, Real.norm_eq_abs]
    · by_cases h1 : k = k₁
      · subst h1; simp [hne.symm, Real.norm_eq_abs]
      · simp [h0, h1]
  simp [h, Finset.sum_add_distrib]

private lemma staircaseBlockOff_mul_staircaseBlockDiag_row_norm {N : ℕ}
    (a b c d₁ d₂ u₀ u₁₁ u₁₂ u₂₂ u₄ : ℝ) (i : Fin (2 * (N - 1))) :
    ∑ k : Fin (2 * (N - 1)),
        ‖(staircaseBlockOff N a b c d₁ d₂ * staircaseBlockDiag N u₀ u₁₁ u₁₂ u₂₂ u₄) i k‖ =
      if i.val = 1 then |d₂ * u₀|
      else if i.val + 2 = 2 * (N - 1) then |d₁ * u₄|
      else if i.val % 2 = 0 then |a * u₁₁ + b * u₁₂| + |a * u₁₂ + b * u₂₂|
      else |b * u₁₁ + c * u₁₂| + |b * u₁₂ + c * u₂₂| := by
  have hilt := i.isLt
  have hentry : ∀ k : Fin (2 * (N - 1)),
      (staircaseBlockOff N a b c d₁ d₂ * staircaseBlockDiag N u₀ u₁₁ u₁₂ u₂₂ u₄) i k =
        (staircaseBlockOff N a b c d₁ d₂ *ᵥ
          fun j ↦ staircaseBlockDiag N u₀ u₁₁ u₁₂ u₂₂ u₄ j k) i := fun _ ↦ rfl
  by_cases hi1 : i.val = 1
  · have hi_odd : i.val % 2 ≠ 0 := by omega
    simp only [hi1, ↓reduceIte]
    refine sum_norm_of_eq_ite_one ⟨0, by omega⟩ (d₂ * u₀) _ fun k ↦ ?_
    rw [hentry, staircaseBlockOff_mulVec_odd_one a b c d₁ d₂ _ hi_odd hi1,
      staircaseBlockDiag_def]; simp only [Matrix.of_apply, ↓reduceIte]
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0; simp [hk]
    · have hk : k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congrArg Fin.val h); simp [hk0, hk]
  · by_cases hiL2 : i.val + 2 = 2 * (N - 1)
    · have hi_ev : i.val % 2 = 0 := by omega
      simp only [hi1, hiL2, ↓reduceIte]
      refine sum_norm_of_eq_ite_one ⟨i.val + 1, by omega⟩ (d₁ * u₄) _ fun k ↦ ?_
      rw [hentry, staircaseBlockOff_mulVec_even_last a b c d₁ d₂ _ hi_ev hiL2,
        staircaseBlockDiag_def]
      simp only [Matrix.of_apply, show i.val + 1 ≠ 0 by omega,
        show i.val + 1 + 1 = 2 * (N - 1) by omega, ↓reduceIte]
      by_cases hkL : k.val + 1 = 2 * (N - 1)
      · have hk : k = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp; omega); simp [hk]; omega
      · have hk : k ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ hkL (by rw [h]; dsimp; omega)
        simp [hkL, hk]
    · simp only [hi1, hiL2, ↓reduceIte]
      by_cases hi_ev : i.val % 2 = 0
      · simp only [hi_ev, ↓reduceIte]
        let k₀ : Fin (2 * (N - 1)) := ⟨i.val + 1, by omega⟩
        let k₁ : Fin (2 * (N - 1)) := ⟨i.val + 2, by omega⟩
        refine sum_norm_of_eq_ite_two (by simp [Fin.ext_iff, k₀, k₁] : k₀ ≠ k₁)
          (a * u₁₁ + b * u₁₂) (a * u₁₂ + b * u₂₂) _ fun k ↦ ?_
        rw [hentry, staircaseBlockOff_mulVec_even_mid a b c d₁ d₂ _ hi_ev hiL2,
          staircaseBlockDiag_def]
        simp only [Matrix.of_apply, show i.val + 1 ≠ 0 by omega,
          show i.val + 1 + 1 ≠ 2 * (N - 1) by omega, show (i.val + 1) % 2 = 1 by omega,
          show i.val + 2 ≠ 0 by omega, show i.val + 2 + 1 ≠ 2 * (N - 1) by omega,
          show ¬((i.val + 2) % 2 = 1) by omega, ↓reduceIte]
        by_cases hk0 : k = k₀
        · subst hk0; simp [k₀]
        · by_cases hk1 : k = k₁
          · subst hk1; simp [k₀, k₁]
          · have hne0 : k.val ≠ i.val + 1 := fun h ↦ hk0 (Fin.ext h)
            have hne1 : k.val ≠ i.val + 2 := fun h ↦ hk1 (Fin.ext h)
            simp [hk0, hk1, hne0, hne1]
      · simp only [hi_ev, ↓reduceIte]
        obtain ⟨m, hm⟩ : ∃ m, i.val = m + 2 := ⟨i.val - 2, by omega⟩
        let k₀ : Fin (2 * (N - 1)) := ⟨m, by omega⟩
        let k₁ : Fin (2 * (N - 1)) := ⟨m + 1, by omega⟩
        refine sum_norm_of_eq_ite_two (by simp [Fin.ext_iff, k₀, k₁] : k₀ ≠ k₁)
          (b * u₁₁ + c * u₁₂) (b * u₁₂ + c * u₂₂) _ fun k ↦ ?_
        rw [hentry, staircaseBlockOff_mulVec_odd_mid a b c d₁ d₂ _ hi_ev hi1,
          staircaseBlockDiag_def]
        simp only [Matrix.of_apply, hm, Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega,
          show m ≠ 0 by omega, show m + 1 ≠ 2 * (N - 1) by omega, show m % 2 = 1 by omega,
          show m + 1 + 1 ≠ 2 * (N - 1) by omega, show ¬((m + 1) % 2 = 1) by omega, ↓reduceIte]
        by_cases hk0 : k = k₀
        · subst hk0; simp [k₀]
        · by_cases hk1 : k = k₁
          · subst hk1; simp [k₀, k₁]
          · have hne0 : k.val ≠ m := fun h ↦ hk0 (Fin.ext h)
            have hne1 : k.val ≠ m + 1 := fun h ↦ hk1 (Fin.ext h)
            simp [hk0, hk1, hne0, hne1]

private lemma dirichlet_sym_boundary_term {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hsym : γ₁ + γ₂ = L) (hp : 0 < p) :
    |(p - L / (γ₂ * (L - γ₂))) * (p + L / (γ₂ * (L - γ₂)))⁻¹| =
      dirichletBoundaryRowNorm L γ₂ p ∧
    |(p - L / (γ₁ * (L - γ₁))) * (p + L / (γ₁ * (L - γ₁)))⁻¹| =
      dirichletBoundaryRowNorm L γ₂ p := by
  have hγ₂ := hgeom.γ₂_pos; have hL := hgeom.L_pos; have hL2 := hgeom.L_sub_γ₂_pos
  have hγ₁ : γ₁ = L - γ₂ := by linarith
  have h1 : (p - L / (γ₂ * (L - γ₂))) * (p + L / (γ₂ * (L - γ₂)))⁻¹ =
      (p * γ₂ * (L - γ₂) - L) / (p * γ₂ * (L - γ₂) + L) := by
    have hd1 : γ₂ * (L - γ₂) ≠ 0 := by positivity
    have hd2 : p * γ₂ * (L - γ₂) + L ≠ 0 := by positivity
    have hd3 : p + L / (γ₂ * (L - γ₂)) ≠ 0 := by positivity
    field_simp [hd1, hd2, hd3]
  have h2 : (p - L / (γ₁ * (L - γ₁))) * (p + L / (γ₁ * (L - γ₁)))⁻¹ =
      (p * γ₂ * (L - γ₂) - L) / (p * γ₂ * (L - γ₂) + L) := by
    rw [hγ₁, show L - (L - γ₂) = γ₂ by ring, mul_comm (L - γ₂) γ₂]; exact h1
  rw [dirichletBoundaryRowNorm_def, h1, h2, abs_div,
    abs_of_pos (by positivity : 0 < p * γ₂ * (L - γ₂) + L)]
  exact ⟨rfl, rfl⟩

private lemma dirichlet_sym_interior_terms {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hsym : γ₁ + γ₂ = L) (hp : 0 < p) :
    let α := p + γ₂ / (γ₁ * (γ₂ - γ₁))
    let β := 1 / (γ₂ - γ₁)
    let δ := p + (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁))
    let detF₂ := α * δ - β ^ 2
    let a := p - γ₂ / (γ₁ * (γ₂ - γ₁))
    let c := p - (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁))
    |a * (δ / detF₂) + β * (β / detF₂)| + |a * (β / detF₂) + β * (α / detF₂)| =
      dirichletInteriorRowNorm L γ₂ p ∧
    |β * (δ / detF₂) + c * (β / detF₂)| + |β * (β / detF₂) + c * (α / detF₂)| =
      dirichletInteriorRowNorm L γ₂ p := by
  dsimp only
  set α := p + γ₂ / (γ₁ * (γ₂ - γ₁)); set β := 1 / (γ₂ - γ₁)
  set δ := p + (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁)); set detF₂ := α * δ - β ^ 2
  set a := p - γ₂ / (γ₁ * (γ₂ - γ₁)); set c := p - (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁))
  have hL := hgeom.L_pos; have hL2 := hgeom.L_sub_γ₂_pos
  have hd := two_mul_γ₂_sub_L_pos hgeom hsym
  have hγ₁ : γ₁ = L - γ₂ := by linarith
  have hsub : γ₂ - γ₁ = 2 * γ₂ - L := by linarith
  have hLsub : L - γ₁ = γ₂ := by linarith
  set h := L - γ₂; set d := 2 * γ₂ - L
  have hh : h ≠ 0 := ne_of_gt hL2; have hd' : d ≠ 0 := ne_of_gt hd
  have hα : α = p + γ₂ / (h * d) := by dsimp [α]; rw [hsub, hγ₁]
  have hβ : β = 1 / d := by dsimp [β]; rw [hsub]
  have hδ : δ = p + γ₂ / (h * d) := by dsimp [δ]; rw [hsub, hLsub]
  have ha : a = p - γ₂ / (h * d) := by dsimp [a]; rw [hsub, hγ₁]
  have hc : c = p - γ₂ / (h * d) := by dsimp [c]; rw [hsub, hLsub]
  set D := (p * h + 1) * (p * h * d + L)
  have hD : D ≠ 0 := by positivity
  have hdet_eq : detF₂ = D / (h ^ 2 * d) := by
    dsimp [detF₂, D]; rw [hα, hβ, hδ]; field_simp; ring
  have hterm1 : a * (δ / detF₂) + β * (β / detF₂) =
      -(L + (L - 2 * γ₂) * h ^ 2 * p ^ 2) / D := by
    rw [hdet_eq, ha, hβ, hδ]; field_simp; ring
  have hterm2 : a * (β / detF₂) + β * (α / detF₂) = (2 * p * h ^ 2) / D := by
    rw [hdet_eq, ha, hβ, hα]; field_simp; ring
  have hden_pos : 0 < D := by positivity
  have hsum_eq : |a * (δ / detF₂) + β * (β / detF₂)| + |a * (β / detF₂) + β * (α / detF₂)| =
      dirichletInteriorRowNorm L γ₂ p := by
    rw [hterm1, hterm2, dirichletInteriorRowNorm_def, abs_div, abs_neg, abs_of_pos hden_pos,
      abs_div, abs_of_pos (by positivity : 0 < 2 * p * h ^ 2), abs_of_pos hden_pos,
      ← add_div, add_comm]
  refine ⟨hsum_eq, ?_⟩
  have h1 : β * (δ / detF₂) + c * (β / detF₂) = a * (β / detF₂) + β * (α / detF₂) := by
    rw [hα, hδ, ha, hc]; ring
  have h2 : β * (β / detF₂) + c * (α / detF₂) = a * (δ / detF₂) + β * (β / detF₂) := by
    rw [hα, hδ, ha, hc]; ring
  rw [h1, h2, add_comm]; exact hsum_eq

private lemma dirichletN_mul_dirichletMInv_row_norm {N : ℕ} {L γ₁ γ₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hsym : γ₁ + γ₂ = L) (hp : 0 < p)
    (i : Fin (2 * (N - 1))) :
    ∑ k : Fin (2 * (N - 1)),
        ‖(dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p) i k‖ =
      if i.val = 1 ∨ i.val + 2 = 2 * (N - 1) then dirichletBoundaryRowNorm L γ₂ p
      else dirichletInteriorRowNorm L γ₂ p := by
  rw [dirichletN_def, dirichletMInv_def]; dsimp only
  rw [staircaseBlockOff_mul_staircaseBlockDiag_row_norm]
  obtain ⟨hb1, hb2⟩ := dirichlet_sym_boundary_term hgeom hsym hp
  obtain ⟨hi1, hi2⟩ := dirichlet_sym_interior_terms hgeom hsym hp
  by_cases h1 : i.val = 1
  · simp [h1, hb1]
  · by_cases h2 : i.val + 2 = 2 * (N - 1)
    · simp [h1, h2, hb2]
    · by_cases hev : i.val % 2 = 0
      · simp only [h1, h2, hev, or_self, ↓reduceIte, hi1]
      · simp only [h1, h2, hev, or_self, ↓reduceIte, hi2]

/-- Exact $\ell^\infty$ operator norm of `N_2 M_2⁻¹` for `N = 2` fractures under `γ₁ + γ₂ = L`. -/
theorem norm_dirichletN_mul_dirichletMInv_two {L γ₁ γ₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hsym : γ₁ + γ₂ = L) (hp : 0 < p) :
    ‖dirichletN 2 L γ₁ γ₂ p * dirichletMInv 2 L γ₁ γ₂ p‖ =
      dirichletBoundaryRowNorm L γ₂ p := by
  rw [Matrix.linfty_opNorm_def]
  have hnonneg := dirichletBoundaryRowNorm_nonneg hgeom hp
  have hrow : ∀ i : Fin (2 * (2 - 1)),
      (∑ k : Fin (2 * (2 - 1)),
        ‖(dirichletN 2 L γ₁ γ₂ p * dirichletMInv 2 L γ₁ γ₂ p) i k‖₊) =
        Real.toNNReal (dirichletBoundaryRowNorm L γ₂ p) := fun i ↦ by
    apply NNReal.coe_injective; push_cast
    rw [dirichletN_mul_dirichletMInv_row_norm hgeom hsym hp i, Real.coe_toNNReal _ hnonneg]
    have hilt := i.isLt
    have hor : i.val = 1 ∨ i.val + 2 = 2 * (2 - 1) := by omega
    simp only [hor, ↓reduceIte]
  simp_rw [hrow]
  have huniv : (Finset.univ : Finset (Fin (2 * (2 - 1)))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [Finset.sup_const huniv, Real.coe_toNNReal _ hnonneg]

/-- Exact $\ell^\infty$ operator norm of `N_N M_N⁻¹` for `N ≥ 3` fractures under `γ₁ + γ₂ = L`. -/
theorem norm_dirichletN_mul_dirichletMInv_of_three_le {N : ℕ} {L γ₁ γ₂ p : ℝ} (hN : 3 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hsym : γ₁ + γ₂ = L) (hp : 0 < p) :
    ‖dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p‖ =
      dirichletContractBound L γ₂ p := by
  rw [Matrix.linfty_opNorm_def, dirichletContractBound_def]
  have hbn := dirichletBoundaryRowNorm_nonneg hgeom hp
  have hin := dirichletInteriorRowNorm_nonneg hgeom hsym hp
  apply le_antisymm
  · have hsup : ((Finset.univ : Finset (Fin (2 * (N - 1)))).sup fun i ↦
        ∑ k, ‖(dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p) i k‖₊) ≤
        Real.toNNReal
          (max (dirichletBoundaryRowNorm L γ₂ p) (dirichletInteriorRowNorm L γ₂ p)) := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [Real.le_toNNReal_iff_coe_le (le_max_of_le_left hbn)]; push_cast
      rw [dirichletN_mul_dirichletMInv_row_norm hgeom hsym hp i]
      split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
    exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ (le_max_of_le_left hbn))
  · have hrow_le : ∀ i : Fin (2 * (N - 1)),
        ∑ k : Fin (2 * (N - 1)), ‖(dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p) i k‖ ≤
          (((Finset.univ : Finset (Fin (2 * (N - 1)))).sup fun r ↦
            ∑ k, ‖(dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p) r k‖₊ : NNReal) : ℝ) :=
      fun i ↦ by
        have hle := NNReal.coe_le_coe.mpr <| Finset.le_sup
          (f := fun r ↦ ∑ k, ‖(dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p) r k‖₊)
          (Finset.mem_univ i)
        push_cast at hle; exact hle
    apply max_le
    · let i₁ : Fin (2 * (N - 1)) := ⟨1, by omega⟩
      have h1 := dirichletN_mul_dirichletMInv_row_norm hgeom hsym hp i₁
      simp only [i₁, ↓reduceIte, true_or] at h1
      exact h1.symm.trans_le (hrow_le i₁)
    · let i₀ : Fin (2 * (N - 1)) := ⟨0, by omega⟩
      have h0 := dirichletN_mul_dirichletMInv_row_norm hgeom hsym hp i₀
      have hcond : ¬(i₀.val = 1 ∨ i₀.val + 2 = 2 * (N - 1)) := by dsimp [i₀]; omega
      simp only [hcond, ↓reduceIte] at h0
      exact h0.symm.trans_le (hrow_le i₀)

/-- Uniform $\ell^\infty$ operator-norm bound `‖N_N M_N⁻¹‖ ≤ dirichletContractBound L γ₂ p` for
all `N ≥ 2` under `γ₁ + γ₂ = L`. -/
theorem norm_dirichletN_mul_dirichletMInv_le {N : ℕ} {L γ₁ γ₂ p : ℝ} (hN : 2 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hsym : γ₁ + γ₂ = L) (hp : 0 < p) :
    ‖dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p‖ ≤
      dirichletContractBound L γ₂ p := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · rw [norm_dirichletN_mul_dirichletMInv_two hgeom hsym hp, dirichletContractBound_def]
    exact le_max_left _ _
  · exact le_of_eq (norm_dirichletN_mul_dirichletMInv_of_three_le hN3 hgeom hsym hp)

/-! ### 3. Spectral Radius Invariance and Theorem 1 (`scalability_1D`) -/

private lemma spectralRadius_conj_of_mul_eq_one {𝕜 A : Type*} [NormedField 𝕜] [Ring A]
    [Algebra 𝕜 A] {P Q : A} (X : A) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    spectralRadius 𝕜 (P * X * Q) = spectralRadius 𝕜 X := by
  have hspec : spectrum 𝕜 (P * X * Q) = spectrum 𝕜 X := by
    ext r; simp only [spectrum.mem_iff, not_iff_not]
    have hconj1 : algebraMap 𝕜 A r - P * X * Q = P * (algebraMap 𝕜 A r - X) * Q := by
      calc algebraMap 𝕜 A r - P * X * Q
        _ = algebraMap 𝕜 A r * (P * Q) - P * X * Q := by rw [hPQ, mul_one]
        _ = (P * algebraMap 𝕜 A r) * Q - P * X * Q := by rw [← mul_assoc, Algebra.commutes r P]
        _ = P * (algebraMap 𝕜 A r - X) * Q := by noncomm_ring
    have hconj2 : algebraMap 𝕜 A r - X = Q * (algebraMap 𝕜 A r - P * X * Q) * P := by
      calc algebraMap 𝕜 A r - X
        _ = (Q * P) * (algebraMap 𝕜 A r - X) * (Q * P) := by rw [hQP, one_mul, mul_one]
        _ = Q * (P * (algebraMap 𝕜 A r - X) * Q) * P := by simp only [mul_assoc]
        _ = Q * (algebraMap 𝕜 A r - P * X * Q) * P := by rw [← hconj1]
    have huP : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
    have huQ : IsUnit Q := ⟨⟨Q, P, hQP, hPQ⟩, rfl⟩
    exact ⟨fun h ↦ by rw [hconj2]; exact (huQ.mul h).mul huP,
      fun h ↦ by rw [hconj1]; exact (huP.mul h).mul huQ⟩
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]

private lemma dirichletM_mul_dirichletMInv_eq_one {N : ℕ} {L γ₁ γ₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) :
    dirichletM N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p = 1 ∧
      dirichletMInv N L γ₁ γ₂ p * dirichletM N L γ₁ γ₂ p = 1 := by
  have hinv := dirichletM_inv_eq (N := N) hgeom hp
  have hu : IsUnit (dirichletM N L γ₁ γ₂ p) := isUnit_dirichletM (N := N) hgeom hp
  obtain ⟨B, hB⟩ := hu.exists_right_inv
  have hBeq : dirichletMInv N L γ₁ γ₂ p = B := by rw [← hinv]; exact Matrix.inv_eq_right_inv hB
  rw [hBeq]; refine ⟨hB, hu.mul_right_inj.mp ?_⟩; rw [← mul_assoc, hB, one_mul, mul_one]

/-- Similarity invariance of the complex spectral radius:
`\rho(M_N⁻¹ N_N) = \rho(N_N M_N⁻¹)` over `ℂ`. -/
theorem spectralRadius_complex_dirichletIter_eq {N : ℕ} {L γ₁ γ₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) :
    spectralRadius ℂ ((dirichletIter N L γ₁ γ₂ p).map Complex.ofReal) =
      spectralRadius ℂ
        ((dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p).map Complex.ofReal) := by
  have hinv := dirichletM_inv_eq (N := N) hgeom hp
  obtain ⟨hR, hL⟩ := dirichletM_mul_dirichletMInv_eq_one (N := N) hgeom hp
  let f : ℝ →+* ℂ := Complex.ofRealHom
  have hPR : (dirichletM N L γ₁ γ₂ p).map f * (dirichletMInv N L γ₁ γ₂ p).map f = 1 := by
    rw [← Matrix.map_mul, hR, Matrix.map_one f (map_zero f) (map_one f)]
  have hPL : (dirichletMInv N L γ₁ γ₂ p).map f * (dirichletM N L γ₁ γ₂ p).map f = 1 := by
    rw [← Matrix.map_mul, hL, Matrix.map_one f (map_zero f) (map_one f)]
  have hconj : (dirichletM N L γ₁ γ₂ p).map f * (dirichletIter N L γ₁ γ₂ p).map f *
      (dirichletMInv N L γ₁ γ₂ p).map f =
      (dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p).map f := by
    rw [dirichletIter_def, hinv, ← Matrix.map_mul, ← Matrix.map_mul]; congr 1
    rw [← Matrix.mul_assoc (dirichletM N L γ₁ γ₂ p), hR, Matrix.one_mul]
  calc spectralRadius ℂ ((dirichletIter N L γ₁ γ₂ p).map Complex.ofReal)
    _ = spectralRadius ℂ ((dirichletIter N L γ₁ γ₂ p).map f) := rfl
    _ = spectralRadius ℂ ((dirichletM N L γ₁ γ₂ p).map f *
          (dirichletIter N L γ₁ γ₂ p).map f * (dirichletMInv N L γ₁ γ₂ p).map f) :=
        (spectralRadius_conj_of_mul_eq_one ((dirichletIter N L γ₁ γ₂ p).map f) hPR hPL).symm
    _ = spectralRadius ℂ
          ((dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p).map Complex.ofReal) := by
        rw [hconj]; rfl

/-- Similarity invariance of the real spectral radius:
`\rho(M_N⁻¹ N_N) = \rho(N_N M_N⁻¹)` over `ℝ`. -/
theorem spectralRadius_real_dirichletIter_eq {N : ℕ} {L γ₁ γ₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) :
    spectralRadius ℝ (dirichletIter N L γ₁ γ₂ p) =
      spectralRadius ℝ (dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p) := by
  have hinv := dirichletM_inv_eq (N := N) hgeom hp
  obtain ⟨hR, hL⟩ := dirichletM_mul_dirichletMInv_eq_one (N := N) hgeom hp
  have hconj : dirichletM N L γ₁ γ₂ p * dirichletIter N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p =
      dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p := by
    rw [dirichletIter_def, hinv, ← Matrix.mul_assoc (dirichletM N L γ₁ γ₂ p), hR, Matrix.one_mul]
  rw [← hconj]
  have hspec := @spectralRadius_conj_of_mul_eq_one ℝ _ _ _ Matrix.instAlgebra _ _
    (dirichletIter N L γ₁ γ₂ p) hR hL
  convert hspec.symm

private lemma linfty_opNNNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A.map Complex.ofReal‖₊ = ‖A‖₊ := by
  simp [Matrix.linfty_opNNNorm_def, Complex.nnNorm_real]

/-- Explicit `N`-independent bound on the complex spectral radius of `T_N^D`. -/
theorem spectralRadius_dirichletIter_le_contractBound {N : ℕ} {L γ₁ γ₂ p : ℝ} (hN : 2 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hsym : γ₁ + γ₂ = L) (hp : 0 < p) :
    spectralRadius ℂ ((dirichletIter N L γ₁ γ₂ p).map Complex.ofReal) ≤
      ENNReal.ofReal (dirichletContractBound L γ₂ p) := by
  rw [spectralRadius_complex_dirichletIter_eq hgeom hp]
  have h1 := spectralRadius_le_nnNorm (𝕜 := ℂ)
    ((dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p).map Complex.ofReal)
  rw [linfty_opNNNorm_map_ofReal, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal (norm_dirichletN_mul_dirichletMInv_le hN hgeom hsym hp))

/-- Explicit `N`-independent bound on the real spectral radius of `T_N^D`. -/
theorem spectralRadius_real_dirichletIter_le_contractBound {N : ℕ} {L γ₁ γ₂ p : ℝ} (hN : 2 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hsym : γ₁ + γ₂ = L) (hp : 0 < p) :
    spectralRadius ℝ (dirichletIter N L γ₁ γ₂ p) ≤
      ENNReal.ofReal (dirichletContractBound L γ₂ p) := by
  have h1 := spectralRadius_le_nnNorm (𝕜 := ℝ)
    (dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at h1
  have h2 := h1.trans
    (ENNReal.ofReal_le_ofReal (norm_dirichletN_mul_dirichletMInv_le hN hgeom hsym hp))
  calc spectralRadius ℝ (dirichletIter N L γ₁ γ₂ p)
    _ = spectralRadius ℝ (dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p) :=
        spectralRadius_real_dirichletIter_eq hgeom hp
    _ ≤ ENNReal.ofReal (dirichletContractBound L γ₂ p) := by convert h2

/-- **Theorem 1** (`\label{thm:scalability_1D}`): When `γ₁ + γ₂ = L` and `s_j^{+,-} = p > 0`, the
1D Optimized Schwarz Method with Dirichlet boundary conditions on every fracture is weakly
scalable: there exists `C < 1` independent of the number of fractures `N` such that
`\rho(T_N^D) ≤ C < 1` for all `N ≥ 2`. -/
theorem scalability_1D {L γ₁ γ₂ p : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hsym : γ₁ + γ₂ = L) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧ ∀ N : ℕ, 2 ≤ N →
      spectralRadius ℂ ((dirichletIter N L γ₁ γ₂ p).map Complex.ofReal) ≤ ENNReal.ofReal C ∧
      spectralRadius ℝ (dirichletIter N L γ₁ γ₂ p) ≤ ENNReal.ofReal C :=
  ⟨dirichletContractBound L γ₂ p,
    dirichletContractBound_nonneg hgeom hp,
    dirichletContractBound_lt_one hgeom hsym hp,
    fun _ hN ↦ ⟨spectralRadius_dirichletIter_le_contractBound hN hgeom hsym hp,
      spectralRadius_real_dirichletIter_le_contractBound hN hgeom hsym hp⟩⟩

/-! ### 4. Neumann Non-Scalability Analysis -/

private lemma neumannN_mulVec_one_interior {N : ℕ} {L γ₁ γ₂ p : ℝ}
    {k : Fin (2 * (N - 1))} (hk_lo : 3 ≤ k.val) (hk_hi : k.val + 3 ≤ 2 * (N - 1)) :
    (neumannN N L γ₁ γ₂ p *ᵥ fun _ ↦ 1) k = p := by
  rw [neumannN_def]
  have hk1 : k.val ≠ 1 := by omega
  have hkL2 : k.val + 2 ≠ 2 * (N - 1) := by omega
  by_cases hkev : k.val % 2 = 0
  · rw [staircaseBlockOff_mulVec_even_mid _ _ _ _ _ _ hkev hkL2]; ring
  · rw [staircaseBlockOff_mulVec_odd_mid _ _ _ _ _ _ hkev hk1]; ring

/-- Interior rows of the Neumann iteration matrix `T_N^N = \widetilde{M}_N^{-1} \widetilde{N}_N`
have row sum identically equal to `1` for `N ≥ 5`, explaining why `\rho(T_N^N) \to 1` as
`N \to \infty`. -/
theorem neumannIter_mulVec_one_interior {N : ℕ} {L γ₁ γ₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) {i : Fin (2 * (N - 1))}
    (hi_lo : 3 ≤ i.val) (hi_hi : i.val + 4 ≤ 2 * (N - 1)) :
    (neumannIter N L γ₁ γ₂ p *ᵥ fun _ ↦ 1) i = 1 := by
  have hilt := i.isLt; have h21 := hgeom.γ₂_sub_γ₁_pos
  rw [neumannIter_def, neumannM_inv_eq hgeom hp, ← Matrix.mulVec_mulVec]
  set w : Fin (2 * (N - 1)) → ℝ := neumannN N L γ₁ γ₂ p *ᵥ fun _ ↦ 1
  rw [neumannMInv_def]; dsimp only
  have hi0 : i.val ≠ 0 := by omega
  have hiL : i.val + 1 ≠ 2 * (N - 1) := by omega
  have hdet_eq : (p + 1 / (γ₂ - γ₁)) * (p + 1 / (γ₂ - γ₁)) - (1 / (γ₂ - γ₁)) ^ 2 =
      p * (p + 2 / (γ₂ - γ₁)) := by field_simp; ring
  have hsum_eq : (p + 1 / (γ₂ - γ₁)) /
      ((p + 1 / (γ₂ - γ₁)) * (p + 1 / (γ₂ - γ₁)) - (1 / (γ₂ - γ₁)) ^ 2) * p +
      1 / (γ₂ - γ₁) /
      ((p + 1 / (γ₂ - γ₁)) * (p + 1 / (γ₂ - γ₁)) - (1 / (γ₂ - γ₁)) ^ 2) * p = 1 := by
    rw [hdet_eq]; set d := γ₂ - γ₁
    have hd : d ≠ 0 := ne_of_gt h21; have hp_ne : p ≠ 0 := ne_of_gt hp
    have hpd : p + 2 / d ≠ 0 := by positivity
    field_simp; ring
  by_cases hi1 : i.val % 2 = 1
  · rw [staircaseBlockDiag_mulVec_odd _ _ _ _ _ _ hi0 hiL hi1]
    have hw0 : w i = p := neumannN_mulVec_one_interior hi_lo (by omega)
    have hw1 : w ⟨i.val + 1, by omega⟩ = p :=
      neumannN_mulVec_one_interior (by dsimp; omega) (by dsimp; omega)
    rw [hw0, hw1]; exact hsum_eq
  · rw [staircaseBlockDiag_mulVec_even _ _ _ _ _ _ hi0 hiL hi1]
    have hw0 : w ⟨i.val - 1, by omega⟩ = p :=
      neumannN_mulVec_one_interior (by dsimp; omega) (by dsimp; omega)
    have hw1 : w i = p := neumannN_mulVec_one_interior hi_lo (by omega)
    rw [hw0, hw1, add_comm]; exact hsum_eq

/-- Exact $\ell^\infty$ operator norm of `\widetilde{N}_2 \widetilde{M}_2^{-1}` in the
two-fracture (`N = 2`) Neumann regime. -/
theorem norm_neumannN_mul_neumannMInv_two {L γ₁ γ₂ p : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) :
    ‖neumannN 2 L γ₁ γ₂ p * neumannMInv 2 L γ₁ γ₂ p‖ =
      max (|p * γ₂ - 1| / (p * γ₂ + 1)) (|p * (L - γ₁) - 1| / (p * (L - γ₁) + 1)) := by
  have hγ₂ := hgeom.γ₂_pos; have hL1 := hgeom.L_sub_γ₁_pos; rw [Matrix.linfty_opNorm_def]
  have h0 : ∑ k : Fin (2 * (2 - 1)),
      ‖(neumannN 2 L γ₁ γ₂ p * neumannMInv 2 L γ₁ γ₂ p) ⟨0, by omega⟩ k‖ =
      |p * (L - γ₁) - 1| / (p * (L - γ₁) + 1) := by
    rw [neumannN_def, neumannMInv_def]; dsimp only
    rw [staircaseBlockOff_mul_staircaseBlockDiag_row_norm]; simp only [↓reduceIte, zero_ne_one]
    have heq : (p - 1 / (L - γ₁)) * (p + 1 / (L - γ₁))⁻¹ =
        (p * (L - γ₁) - 1) / (p * (L - γ₁) + 1) := by
      have h1 : L - γ₁ ≠ 0 := ne_of_gt hL1
      have h2 : p * (L - γ₁) + 1 ≠ 0 := by positivity
      have h3 : p + 1 / (L - γ₁) ≠ 0 := by positivity
      field_simp
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < p * (L - γ₁) + 1)]
  have h1 : ∑ k : Fin (2 * (2 - 1)),
      ‖(neumannN 2 L γ₁ γ₂ p * neumannMInv 2 L γ₁ γ₂ p) ⟨1, by omega⟩ k‖ =
      |p * γ₂ - 1| / (p * γ₂ + 1) := by
    rw [neumannN_def, neumannMInv_def]; dsimp only
    rw [staircaseBlockOff_mul_staircaseBlockDiag_row_norm]; simp only [↓reduceIte]
    have heq : (p - 1 / γ₂) * (p + 1 / γ₂)⁻¹ = (p * γ₂ - 1) / (p * γ₂ + 1) := by
      have h1 : γ₂ ≠ 0 := ne_of_gt hγ₂
      have h2 : p * γ₂ + 1 ≠ 0 := by positivity
      have h3 : p + 1 / γ₂ ≠ 0 := by positivity
      field_simp
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < p * γ₂ + 1)]
  have huniv :
      (Finset.univ : Finset (Fin (2 * (2 - 1)))) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext ⟨k, hk⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      Fin.mk.injEq, true_iff]; omega
  rw [huniv, Finset.sup_insert, Finset.sup_singleton, NNReal.coe_max, max_comm]
  exact congrArg₂ max (by exact_mod_cast h1) (by exact_mod_cast h0)

/-! ### 5. Spectral Bounds, Error Contraction, and Scalability Witness -/

/-- Every spectral value `μ` of the Dirichlet iteration matrix `T_N^D` satisfies
`‖μ‖ ≤ dirichletContractBound L γ₂ p`. -/
theorem norm_mem_spectrum_dirichletIter_le {N : ℕ} {L γ₁ γ₂ p : ℝ} (hN : 2 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hsym : γ₁ + γ₂ = L) (hp : 0 < p) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((dirichletIter N L γ₁ γ₂ p).map Complex.ofReal)) :
    ‖μ‖ ≤ dirichletContractBound L γ₂ p := by
  have hle : (‖μ‖₊ : ENNReal) ≤
      spectralRadius ℂ ((dirichletIter N L γ₁ γ₂ p).map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le μ (le_iSup_of_le hμ le_rfl)
  have hbound := hle.trans (spectralRadius_dirichletIter_le_contractBound hN hgeom hsym hp)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ENNReal.ofReal_le_ofReal_iff (dirichletContractBound_nonneg hgeom hp)] at hbound
  exact hbound

/-- Every eigenvalue `μ` of `T_N^D` satisfies `‖μ‖ ≤ dirichletContractBound L γ₂ p` and
`‖μ‖ < 1`. -/
theorem norm_eigenvalue_dirichletIter_le {N : ℕ} {L γ₁ γ₂ p : ℝ} (hN : 2 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hsym : γ₁ + γ₂ = L) (hp : 0 < p) {μ : ℂ}
    {v : Fin (2 * (N - 1)) → ℂ} (hv : v ≠ 0)
    (heig : (dirichletIter N L γ₁ γ₂ p).map Complex.ofReal *ᵥ v = μ • v) :
    ‖μ‖ ≤ dirichletContractBound L γ₂ p ∧ ‖μ‖ < 1 := by
  obtain ⟨hR, hL⟩ := dirichletM_mul_dirichletMInv_eq_one (N := N) hgeom hp
  let f : ℝ →+* ℂ := Complex.ofRealHom
  let M : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℂ := (dirichletM N L γ₁ γ₂ p).map f
  let Minv : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℂ :=
    (dirichletMInv N L γ₁ γ₂ p).map f
  let Nmat : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℂ := (dirichletN N L γ₁ γ₂ p).map f
  have hPR : M * Minv = 1 := by
    rw [← Matrix.map_mul, hR, Matrix.map_one f (map_zero f) (map_one f)]
  have hPL : Minv * M = 1 := by
    rw [← Matrix.map_mul, hL, Matrix.map_one f (map_zero f) (map_one f)]
  let w : Fin (2 * (N - 1)) → ℂ := M *ᵥ v
  have hw : w ≠ 0 := fun h0 ↦ hv <| by
    calc v = (1 : Matrix (Fin (2 * (N - 1))) (Fin (2 * (N - 1))) ℂ) *ᵥ v :=
          (Matrix.one_mulVec v).symm
      _ = Minv *ᵥ w := by rw [← hPL, Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  let A := dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p
  have hwe : (A.map Complex.ofReal) *ᵥ w = μ • w := by
    have h1 : (dirichletIter N L γ₁ γ₂ p).map f = Minv * Nmat := by
      rw [dirichletIter_def, dirichletM_inv_eq hgeom hp, Matrix.map_mul]
    calc (A.map Complex.ofReal) *ᵥ w
      _ = (Nmat * (Minv * M)) *ᵥ v := by
          change (A.map f) *ᵥ (M *ᵥ v) = _
          rw [Matrix.map_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (M * (Minv * Nmat)) *ᵥ v := by
          rw [hPL, Matrix.mul_one, ← Matrix.mul_assoc, hPR, Matrix.one_mul]
      _ = M *ᵥ (μ • v) := by
          rw [← Matrix.mulVec_mulVec, ← h1]; exact congrArg (M *ᵥ ·) heig
      _ = μ • w := Matrix.mulVec_smul M μ v
  have hnorm : ‖μ‖ * ‖w‖ ≤ dirichletContractBound L γ₂ p * ‖w‖ := by
    calc ‖μ‖ * ‖w‖ = ‖μ • w‖ := (norm_smul μ w).symm
      _ = ‖A.map Complex.ofReal *ᵥ w‖ := by rw [hwe]
      _ ≤ ‖A.map Complex.ofReal‖ * ‖w‖ := Matrix.linfty_opNorm_mulVec _ _
      _ = ‖A‖ * ‖w‖ := by
          rw [← coe_nnNorm (A.map Complex.ofReal), linfty_opNNNorm_map_ofReal, coe_nnNorm]
      _ ≤ dirichletContractBound L γ₂ p * ‖w‖ := mul_le_mul_of_nonneg_right
          (norm_dirichletN_mul_dirichletMInv_le hN hgeom hsym hp) (norm_nonneg w)
  have hle : ‖μ‖ ≤ dirichletContractBound L γ₂ p :=
    le_of_mul_le_mul_right hnorm (norm_pos_iff.mpr hw)
  exact ⟨hle, lt_of_le_of_lt hle (dirichletContractBound_lt_one hgeom hsym hp)⟩

/-- Geometric contraction of the transformed Dirichlet OSM error `‖M_N e^n‖_∞ ≤ C^n ‖M_N e^0‖_∞`. -/
theorem dirichlet_osm_error_contraction {N : ℕ} {L γ₁ γ₂ p : ℝ} (hN : 2 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hsym : γ₁ + γ₂ = L) (hp : 0 < p) (e : ℕ → Fin N → ℝ → ℝ)
    (he0 : ∀ j : Fin N, SolvesFracture1D .dirichlet N L γ₁ γ₂ 1 (fun _ ↦ 0) (e 0 j) j)
    (hstep : ∀ n : ℕ, Is1DOSMStep .dirichlet N L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0) (e n) (e (n + 1))
      (fun _ ↦ p) (fun _ ↦ p)) (n : ℕ) :
    ‖dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e n)‖ ≤
      dirichletContractBound L γ₂ p ^ n *
        ‖dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e 0)‖ := by
  have hsol : ∀ k : ℕ, ∀ j : Fin N,
      SolvesFracture1D .dirichlet N L γ₁ γ₂ 1 (fun _ ↦ 0) (e k j) j := by
    intro k; induction k with
    | zero => exact he0
    | succ k _ => exact ((is1DOSMStep_def _ _ _ _ _ _ _ _ _ _ _).mp (hstep k)).2.2.1
  obtain ⟨_, hL⟩ := dirichletM_mul_dirichletMInv_eq_one (N := N) hgeom hp
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := dirichletM_mulVec_traceVec_eq hgeom (hsol n) (hstep n)
    have hmul : dirichletN N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e n) =
        (dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p) *ᵥ
          (dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e n)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hL, Matrix.mul_one]
    calc ‖dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e (n + 1))‖
      _ = ‖(dirichletN N L γ₁ γ₂ p * dirichletMInv N L γ₁ γ₂ p) *ᵥ
            (dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e n))‖ := by rw [hrec, hmul]
      _ ≤ dirichletContractBound L γ₂ p * ‖dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e n)‖ :=
          (Matrix.linfty_opNorm_mulVec _ _).trans <| mul_le_mul_of_nonneg_right
            (norm_dirichletN_mul_dirichletMInv_le hN hgeom hsym hp) (norm_nonneg _)
      _ ≤ dirichletContractBound L γ₂ p * (dirichletContractBound L γ₂ p ^ n *
            ‖dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e 0)‖) :=
          mul_le_mul_of_nonneg_left ih (dirichletContractBound_nonneg hgeom hp)
      _ = dirichletContractBound L γ₂ p ^ (n + 1) *
            ‖dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e 0)‖ := by ring

/-- Convergence of the 1D Dirichlet OSM trace-error vector `e^n → 0` as `n → ∞`. -/
theorem tendsto_dirichlet_osm_error_zero {N : ℕ} {L γ₁ γ₂ p : ℝ} (hN : 2 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hsym : γ₁ + γ₂ = L) (hp : 0 < p) (e : ℕ → Fin N → ℝ → ℝ)
    (he0 : ∀ j : Fin N, SolvesFracture1D .dirichlet N L γ₁ γ₂ 1 (fun _ ↦ 0) (e 0 j) j)
    (hstep : ∀ n : ℕ, Is1DOSMStep .dirichlet N L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0) (e n) (e (n + 1))
      (fun _ ↦ p) (fun _ ↦ p)) :
    Filter.Tendsto (fun n ↦ traceVec N γ₁ γ₂ (e n)) Filter.atTop (nhds 0) := by
  obtain ⟨_, hL⟩ := dirichletM_mul_dirichletMInv_eq_one (N := N) hgeom hp
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun n ↦
    ‖dirichletMInv N L γ₁ γ₂ p‖ * (dirichletContractBound L γ₂ p ^ n *
      ‖dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e 0)‖)) (fun n ↦ norm_nonneg _) ?_ ?_)
  · intro n
    have hid : traceVec N γ₁ γ₂ (e n) =
        dirichletMInv N L γ₁ γ₂ p *ᵥ (dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e n)) := by
      rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
    calc ‖traceVec N γ₁ γ₂ (e n)‖
      _ ≤ ‖dirichletMInv N L γ₁ γ₂ p‖ * ‖dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e n)‖ := by
          conv_lhs => rw [hid]
          exact Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ‖dirichletMInv N L γ₁ γ₂ p‖ * (dirichletContractBound L γ₂ p ^ n *
            ‖dirichletM N L γ₁ γ₂ p *ᵥ traceVec N γ₁ γ₂ (e 0)‖) :=
          mul_le_mul_of_nonneg_left (dirichlet_osm_error_contraction hN hgeom hsym hp e he0 hstep n)
            (norm_nonneg _)
  · have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (dirichletContractBound_nonneg hgeom hp)
      (dirichletContractBound_lt_one hgeom hsym hp)
    simpa using (tendsto_const_nhds.mul (hpow.mul tendsto_const_nhds))

/-- End-to-end convergence of the 1D Dirichlet OSM iteration starting from an arbitrary initial
guess `uIter 0`: if `u` solves the coupled DFN system (`ν_j = 1`) on a symmetric staircase
geometry `γ₁ + γ₂ = L` and `uIter` satisfies `Is1DOSMStep` from step `0` onward with `p > 0`,
then the trace-error vector `traceVec N γ₁ γ₂ (u - uIter n)` converges to `0`. -/
theorem tendsto_dirichlet_osm_error_of_is1DDFNSolution {N : ℕ} {L γ₁ γ₂ p : ℝ}
    {f u : Fin N → ℝ → ℝ} (hsym : γ₁ + γ₂ = L) (hp : 0 < p)
    (hu : Is1DDFNSolution .dirichlet N L γ₁ γ₂ (fun _ ↦ 1) f u)
    (uIter : ℕ → Fin N → ℝ → ℝ)
    (hstep : ∀ n : ℕ, Is1DOSMStep .dirichlet N L γ₁ γ₂ (fun _ ↦ 1) f (uIter n) (uIter (n + 1))
      (fun _ ↦ p) (fun _ ↦ p)) :
    Filter.Tendsto (fun n ↦ traceVec N γ₁ γ₂ (fun j τ ↦ u j τ - uIter n j τ))
      Filter.atTop (nhds 0) := by
  obtain ⟨hgeom, hN, _⟩ := (is1DDFNSolution_def .dirichlet N L γ₁ γ₂ (fun _ ↦ 1) f u).mp hu
  let e : ℕ → Fin N → ℝ → ℝ := fun n j τ ↦ u j τ - uIter n j τ
  have hstep_err : ∀ n : ℕ, Is1DOSMStep .dirichlet N L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0)
      (e n) (e (n + 1)) (fun _ ↦ p) (fun _ ↦ p) :=
    fun n ↦ is1DOSMStep_sub_of_is1DDFNSolution hu (hstep n)
  have he1 : ∀ j : Fin N, SolvesFracture1D .dirichlet N L γ₁ γ₂ 1 (fun _ ↦ 0) (e 1 j) j :=
    ((is1DOSMStep_def _ _ _ _ _ _ _ _ _ _ _).mp (hstep_err 0)).2.2.1
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp
    (tendsto_dirichlet_osm_error_zero hN hgeom hsym hp (fun n ↦ e (n + 1)) he1
      fun n ↦ hstep_err (n + 1))

/-- For `N ≥ 5`, the $\ell^\infty$ operator norm of the Neumann iteration matrix `T_N^N` is at least
`1` (reflecting interior row sums equal to `1`). -/
theorem one_le_norm_neumannIter {N : ℕ} {L γ₁ γ₂ p : ℝ} (hN : 5 ≤ N)
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (hp : 0 < p) :
    1 ≤ ‖neumannIter N L γ₁ γ₂ p‖ := by
  let v : Fin (2 * (N - 1)) → ℝ := fun _ ↦ 1
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num [v]
  let i₀ : Fin (2 * (N - 1)) := ⟨3, by omega⟩
  have hrow : (neumannIter N L γ₁ γ₂ p *ᵥ v) i₀ = 1 :=
    neumannIter_mulVec_one_interior hgeom hp (i := i₀) (by dsimp [i₀]; omega) (by dsimp [i₀]; omega)
  calc (1 : ℝ) = ‖(neumannIter N L γ₁ γ₂ p *ᵥ v) i₀‖ := by rw [hrow]; norm_num
    _ ≤ ‖neumannIter N L γ₁ γ₂ p *ᵥ v‖ := norm_le_pi_norm _ i₀
    _ ≤ ‖neumannIter N L γ₁ γ₂ p‖ * ‖v‖ := Matrix.linfty_opNorm_mulVec _ v
    _ ≤ ‖neumannIter N L γ₁ γ₂ p‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = ‖neumannIter N L γ₁ γ₂ p‖ := mul_one _

/-- Unconditional concrete witness for `scalability_1D` with `L = 1`, `γ₁ = 1 / 3`, `γ₂ = 2 / 3`,
and `p = 1`. -/
theorem exists_scalability_1D_witness :
    ∃ (L γ₁ γ₂ p C : ℝ), IsStaircaseGeom L γ₁ γ₂ ∧ γ₁ + γ₂ = L ∧ 0 < p ∧ 0 ≤ C ∧ C < 1 ∧
      ∀ N : ℕ, 2 ≤ N →
        spectralRadius ℂ ((dirichletIter N L γ₁ γ₂ p).map Complex.ofReal) ≤ ENNReal.ofReal C ∧
        spectralRadius ℝ (dirichletIter N L γ₁ γ₂ p) ≤ ENNReal.ofReal C := by
  have hgeom : IsStaircaseGeom 1 (1 / 3) (2 / 3) :=
    (isStaircaseGeom_iff 1 (1 / 3) (2 / 3)).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨C, hC0, hC1, hbound⟩ := scalability_1D hgeom (by norm_num) zero_lt_one
  exact ⟨1, 1 / 3, 2 / 3, 1, C, hgeom, by norm_num, zero_lt_one, hC0, hC1, hbound⟩

end

end Papers.arxiv_2211_12098
