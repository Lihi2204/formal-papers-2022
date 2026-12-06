module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Ghosh, Soumen Mondal, "Integration
   of Bicomplex Valued Function along Hyperbolic Curve", arXiv:2207.08354,
   https://arxiv.org/abs/2207.08354v1, DOI: https://doi.org/10.11568/kjm.2023.31.3.323. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08354.BicomplexVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hyperbolic Differentiation, Smoothness, and Arclength Formula

This module formalizes Definition 14, Proposition 3, and the hyperbolic interval integral from
Section 3 of Chinmay Ghosh and Soumen Mondal, *Integration of Bicomplex Valued Function along
Hyperbolic Curve* (`arXiv:2207.08354v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08354.HasDDerivWithinAt`, `Papers.arxiv_2207_08354.HasDDerivAt`,
  `Papers.arxiv_2207_08354.dDerivWithin`, `Papers.arxiv_2207_08354.dDeriv`,
  `Papers.arxiv_2207_08354.HasBCDerivAt`,
  `Papers.arxiv_2207_08354.IsLiteralDSmoothOn`, `Papers.arxiv_2207_08354.IsDSmoothOn`,
  `Papers.arxiv_2207_08354.IsPiecewiseDSmoothOn`, `Papers.arxiv_2207_08354.hypIntervalIntegral`:
  hyperbolic and bicomplex differentiation, $\mathbb{D}$-smoothness, and $\mathbb{D}$-interval
  integration.
* `Papers.arxiv_2207_08354.not_isDBoundedVariation_of_isLiteralDSmoothOn`,
  `Papers.arxiv_2207_08354.isDBoundedVariation_of_isPiecewiseDSmoothOn`,
  `Papers.arxiv_2207_08354.dTotalVariation_eq_hypIntervalIntegral_dModulus_dDeriv`: bounded
  variation and arclength formula for piecewise $\mathbb{D}$-smooth paths (Proposition 3), with a
  Volterra-type counterexample showing continuity of $\Gamma'$ is required.

## Source correspondence

* Section 3, Definition 14 (`arXiv:2207.08354v1`, pp. 8–9): `HasDDerivWithinAt`, `HasDDerivAt`,
  `dDerivWithin`, `dDeriv`, `IsLiteralDSmoothOn`, `IsDSmoothOn`, `IsPiecewiseDSmoothOn`.
* Section 3, Proposition 3 (`arXiv:2207.08354v1`, p. 10):
  `isDBoundedVariation_of_isPiecewiseDSmoothOn`,
  `dTotalVariation_eq_hypIntervalIntegral_dModulus_dDeriv`.
* Section 3, Definition 17 (`arXiv:2207.08354v1`, p. 20): `HasBCDerivAt`,
  `hasBCDerivAt_mkProductBCFun_iff`.

## Formalization Notes

* In Section 3 (`arXiv:2207.08354v1`, pp. 8–9), $\mathbb{D}$-smoothness is defined solely by
  existence of $\Gamma'(\tau)$ on $[\alpha, \beta]_{\mathbb{D}}$, omitting $\mathbb{D}$-continuity
  of $\Gamma'$. Without continuity of $\Gamma'$, the Volterra-type path
  $\tau \mapsto (t^2 \sin(1/t^2))\mathbf{e}_1$ on $[0, 1]_{\mathbb{D}}$ is everywhere
  $\mathbb{D}$-differentiable yet fails $\mathbb{D}$-bounded variation
  (`not_isDBoundedVariation_of_isLiteralDSmoothOn`), falsifying Proposition 3. Including
  $\mathbb{D}$-continuity of `dDerivWithin Γ (dIcc α β)` in `IsDSmoothOn` (matching Conway,
  Ch. IV, §1) restores Proposition 3 and Theorem 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08354

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

private lemma hypCoord₁_smul_dE₁_add_smul_dE₂ (x y : ℝ) :
    hypCoord₁ (x • dE₁ + y • dE₂) = x := by simp

private lemma hypCoord₂_smul_dE₁_add_smul_dE₂ (x y : ℝ) :
    hypCoord₂ (x • dE₁ + y • dE₂) = y := by simp

private lemma bcCoord₁_smul_bcE₁_add_smul_bcE₂ (z₁ z₂ : ℂ) :
    bcCoord₁ (z₁ • bcE₁ + z₂ • bcE₂) = z₁ := by simp

private lemma bcCoord₂_smul_bcE₁_add_smul_bcE₂ (z₁ z₂ : ℂ) :
    bcCoord₂ (z₁ • bcE₁ + z₂ • bcE₂) = z₂ := by simp

/-- Hyperbolic differentiability within a set `s ⊆ 𝔻`:
`lim_{h → 0, τ + h ∈ s, h ∉ 𝕆} (Γ(τ + h) - Γ(τ)) / h = L` in `𝔹ℂ`. -/
def HasDDerivWithinAt (Γ : Hyperbolic → Bicomplex) (L : Bicomplex)
    (s : Set Hyperbolic) (τ : Hyperbolic) : Prop :=
  ∀ ε ∈ dStrongPos, ∃ δ ∈ dStrongPos, ∀ h : Hyperbolic,
    τ + h ∈ s → h ∉ hypZeroDivisorsZero → dHypModulus h < δ →
      dModulus ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹ - L) < ε

/-- Hyperbolic differentiability at `τ ∈ 𝔻`:
`lim_{h → 0, h ∉ 𝕆} (Γ(τ + h) - Γ(τ)) / h = L` in `𝔹ℂ`. -/
def HasDDerivAt (Γ : Hyperbolic → Bicomplex) (L : Bicomplex) (τ : Hyperbolic) : Prop :=
  HasDDerivWithinAt Γ L Set.univ τ

private lemma exists_increment_mem_Icc {a b x r : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hr : 0 < r) : ∃ dx : ℝ, dx ≠ 0 ∧ |dx| < r ∧ x + dx ∈ Set.Icc a b := by
  by_cases hxa : x = a
  · subst hxa
    let dx := min (r / 2) ((b - x) / 2)
    have hdx_pos : 0 < dx := lt_min (half_pos hr) (half_pos (sub_pos.mpr hab))
    refine ⟨dx, hdx_pos.ne', ?_, ?_, ?_⟩
    · rw [abs_of_pos hdx_pos]; linarith [min_le_left (r / 2) ((b - x) / 2)]
    · linarith
    · linarith [min_le_right (r / 2) ((b - x) / 2)]
  · have hax : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
    let m := min (r / 2) ((x - a) / 2)
    have hm_pos : 0 < m := lt_min (half_pos hr) (half_pos (sub_pos.mpr hax))
    refine ⟨-m, neg_ne_zero.mpr hm_pos.ne', ?_, ?_, ?_⟩
    · rw [abs_neg, abs_of_pos hm_pos]; linarith [min_le_left (r / 2) ((x - a) / 2)]
    · linarith [min_le_right (r / 2) ((x - a) / 2)]
    · linarith [hx.2]

/-- Uniqueness of the hyperbolic derivative within a nondegenerate interval `[α, β]_𝔻`. -/
theorem HasDDerivWithinAt.unique_on_dIcc {Γ : Hyperbolic → Bicomplex} {L₁ L₂ : Bicomplex}
    {α β τ : Hyperbolic} (hαβ : IsNondegenerateDInterval α β) (hτ : τ ∈ dIcc α β)
    (h₁ : HasDDerivWithinAt Γ L₁ (dIcc α β) τ)
    (h₂ : HasDDerivWithinAt Γ L₂ (dIcc α β) τ) : L₁ = L₂ := by
  by_contra hne
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  have hτc := (mem_dIcc_iff _ _ _).mp hτ
  have hτ₁ : hypCoord₁ τ ∈ Set.Icc (hypCoord₁ α) (hypCoord₁ β) :=
    ⟨((le_iff_hypCoord _ _).mp hτc.1).1, ((le_iff_hypCoord _ _).mp hτc.2).1⟩
  have hτ₂ : hypCoord₂ τ ∈ Set.Icc (hypCoord₂ α) (hypCoord₂ β) :=
    ⟨((le_iff_hypCoord _ _).mp hτc.1).2, ((le_iff_hypCoord _ _).mp hτc.2).2⟩
  have hpos : 0 < ‖bcCoord₁ L₁ - bcCoord₁ L₂‖ ∨ 0 < ‖bcCoord₂ L₁ - bcCoord₂ L₂‖ := by
    by_contra hall
    push Not at hall
    exact hne (ext_bcCoord (sub_eq_zero.mp (norm_le_zero_iff.mp hall.1))
      (sub_eq_zero.mp (norm_le_zero_iff.mp hall.2)))
  let r := max ‖bcCoord₁ L₁ - bcCoord₁ L₂‖ ‖bcCoord₂ L₁ - bcCoord₂ L₂‖
  have hr : 0 < r := by
    rcases hpos with h | h
    · exact lt_of_lt_of_le h (le_max_left _ _)
    · exact lt_of_lt_of_le h (le_max_right _ _)
  let ε : Hyperbolic := (r / 3) • dE₁ + (r / 3) • dE₂
  have hε : ε ∈ dStrongPos := by simp [ε]; linarith
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ ε hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ ε hε
  rw [mem_dStrongPos_iff] at hδ₁ hδ₂
  obtain ⟨dx, hdx0, hdx_lt, hdx_mem⟩ := exists_increment_mem_Icc hlt.1 hτ₁ (lt_min hδ₁.1 hδ₂.1)
  obtain ⟨dy, hdy0, hdy_lt, hdy_mem⟩ := exists_increment_mem_Icc hlt.2 hτ₂ (lt_min hδ₁.2 hδ₂.2)
  let h : Hyperbolic := dx • dE₁ + dy • dE₂
  have hh_mem : τ + h ∈ dIcc α β := by
    rw [mem_dIcc_iff, le_iff_hypCoord, le_iff_hypCoord, hypCoord₁_add, hypCoord₂_add]
    simp only [h, hypCoord₁_smul_dE₁_add_smul_dE₂, hypCoord₂_smul_dE₁_add_smul_dE₂]
    exact ⟨⟨hdx_mem.1, hdy_mem.1⟩, ⟨hdx_mem.2, hdy_mem.2⟩⟩
  have hh0 : h ∉ hypZeroDivisorsZero := by
    rw [mem_hypZeroDivisorsZero_iff_coords]; simp [h, hdx0, hdy0]
  have hhd₁ : dHypModulus h < δ₁ := by
    rw [lt_iff_le_and_ne]
    refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
    · simp only [h, hypCoord₁_dHypModulus, hypCoord₁_smul_dE₁_add_smul_dE₂]
      exact le_of_lt (lt_of_lt_of_le hdx_lt (min_le_left _ _))
    · simp only [h, hypCoord₂_dHypModulus, hypCoord₂_smul_dE₁_add_smul_dE₂]
      exact le_of_lt (lt_of_lt_of_le hdy_lt (min_le_left _ _))
    · have h1 := congrArg hypCoord₁ heq
      simp only [h, hypCoord₁_dHypModulus, hypCoord₁_smul_dE₁_add_smul_dE₂] at h1
      linarith [min_le_left (hypCoord₁ δ₁) (hypCoord₁ δ₂)]
  have hhd₂ : dHypModulus h < δ₂ := by
    rw [lt_iff_le_and_ne]
    refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
    · simp only [h, hypCoord₁_dHypModulus, hypCoord₁_smul_dE₁_add_smul_dE₂]
      exact le_of_lt (lt_of_lt_of_le hdx_lt (min_le_right _ _))
    · simp only [h, hypCoord₂_dHypModulus, hypCoord₂_smul_dE₁_add_smul_dE₂]
      exact le_of_lt (lt_of_lt_of_le hdy_lt (min_le_right _ _))
    · have h1 := congrArg hypCoord₁ heq
      simp only [h, hypCoord₁_dHypModulus, hypCoord₁_smul_dE₁_add_smul_dE₂] at h1
      linarith [min_le_right (hypCoord₁ δ₁) (hypCoord₁ δ₂)]
  have b₁ := H₁ h hh_mem hh0 hhd₁
  have b₂ := H₂ h hh_mem hh0 hhd₂
  have hle1 := ((le_iff_hypCoord _ _).mp b₁.le).1
  have hle2 := ((le_iff_hypCoord _ _).mp b₁.le).2
  have hle1' := ((le_iff_hypCoord _ _).mp b₂.le).1
  have hle2' := ((le_iff_hypCoord _ _).mp b₂.le).2
  simp only [ε, hypCoord₁_dModulus, hypCoord₂_dModulus, hypCoord₁_smul_dE₁_add_smul_dE₂,
    hypCoord₂_smul_dE₁_add_smul_dE₂, bcCoord₁_sub, bcCoord₂_sub] at hle1 hle2 hle1' hle2'
  change ‖bcCoord₁ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹) - bcCoord₁ L₁‖ ≤ r / 3 at hle1
  change ‖bcCoord₂ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹) - bcCoord₂ L₁‖ ≤ r / 3 at hle2
  change ‖bcCoord₁ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹) - bcCoord₁ L₂‖ ≤ r / 3 at hle1'
  change ‖bcCoord₂ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹) - bcCoord₂ L₂‖ ≤ r / 3 at hle2'
  have hn1 : ‖bcCoord₁ L₁ - bcCoord₁ L₂‖ < r := by
    have htri := norm_sub_le ((bcCoord₁ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹)) - bcCoord₁ L₂)
      ((bcCoord₁ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹)) - bcCoord₁ L₁)
    have heq : (bcCoord₁ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹) - bcCoord₁ L₂) -
        (bcCoord₁ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹) - bcCoord₁ L₁) =
        bcCoord₁ L₁ - bcCoord₁ L₂ := by ring
    rw [heq] at htri
    linarith [hr]
  have hn2 : ‖bcCoord₂ L₁ - bcCoord₂ L₂‖ < r := by
    have htri := norm_sub_le ((bcCoord₂ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹)) - bcCoord₂ L₂)
      ((bcCoord₂ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹)) - bcCoord₂ L₁)
    have heq : (bcCoord₂ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹) - bcCoord₂ L₂) -
        (bcCoord₂ ((Γ (τ + h) - Γ τ) * (hypToBicomplex h)⁻¹) - bcCoord₂ L₁) =
        bcCoord₂ L₁ - bcCoord₂ L₂ := by ring
    rw [heq] at htri
    linarith [hr]
  exact lt_irrefl r (max_lt hn1 hn2)

/-- Uniqueness of the unrestricted hyperbolic derivative `HasDDerivAt`. -/
theorem HasDDerivAt.unique {Γ : Hyperbolic → Bicomplex} {L₁ L₂ : Bicomplex} {τ : Hyperbolic}
    (h₁ : HasDDerivAt Γ L₁ τ) (h₂ : HasDDerivAt Γ L₂ τ) : L₁ = L₂ := by
  let α := (hypCoord₁ τ - 1) • dE₁ + (hypCoord₂ τ - 1) • dE₂
  let β := (hypCoord₁ τ + 1) • dE₁ + (hypCoord₂ τ + 1) • dE₂
  have hαβ : IsNondegenerateDInterval α β := by
    rw [isNondegenerateDInterval_iff]; simp [α, β]; constructor <;> linarith
  have hτ : τ ∈ dIcc α β := by
    rw [mem_dIcc_iff, le_iff_hypCoord, le_iff_hypCoord]
    simp [α, β]
  exact HasDDerivWithinAt.unique_on_dIcc hαβ hτ
    (fun ε hε ↦ let ⟨δ, hδ, H⟩ := h₁ ε hε; ⟨δ, hδ, fun h _ hh0 hhd ↦ H h trivial hh0 hhd⟩)
    (fun ε hε ↦ let ⟨δ, hδ, H⟩ := h₂ ε hε; ⟨δ, hδ, fun h _ hh0 hhd ↦ H h trivial hh0 hhd⟩)

/-- The `𝔻`-derivative within `s` (`0` if `Γ` is not `𝔻`-differentiable within `s` at `τ`). -/
def dDerivWithin (Γ : Hyperbolic → Bicomplex) (s : Set Hyperbolic) (τ : Hyperbolic) : Bicomplex :=
  @dite _ (∃ L, HasDDerivWithinAt Γ L s τ) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- The unrestricted `𝔻`-derivative `Γ'(τ) ∈ 𝔹ℂ`. -/
def dDeriv (Γ : Hyperbolic → Bicomplex) (τ : Hyperbolic) : Bicomplex :=
  dDerivWithin Γ Set.univ τ

/-- If `HasDDerivWithinAt Γ L (dIcc α β) τ` holds on a nondegenerate interval `[α, β]_𝔻`, then
`dDerivWithin Γ (dIcc α β) τ = L`. -/
theorem HasDDerivWithinAt.dDerivWithin_eq {Γ : Hyperbolic → Bicomplex} {L : Bicomplex}
    {α β τ : Hyperbolic} (hαβ : IsNondegenerateDInterval α β) (hτ : τ ∈ dIcc α β)
    (h : HasDDerivWithinAt Γ L (dIcc α β) τ) : dDerivWithin Γ (dIcc α β) τ = L := by
  have hex : ∃ L', HasDDerivWithinAt Γ L' (dIcc α β) τ := ⟨L, h⟩
  unfold dDerivWithin
  rw [dite_eq_left hex]
  exact hex.choose_spec.unique_on_dIcc hαβ hτ h

/-- If `HasDDerivAt Γ L τ`, then `dDeriv Γ τ = L`. -/
theorem HasDDerivAt.dDeriv_eq {Γ : Hyperbolic → Bicomplex} {L : Bicomplex} {τ : Hyperbolic}
    (h : HasDDerivAt Γ L τ) : dDeriv Γ τ = L := by
  have hex : ∃ L', HasDDerivWithinAt Γ L' Set.univ τ := ⟨L, h⟩
  unfold dDeriv dDerivWithin
  rw [dite_eq_left hex]
  exact HasDDerivAt.unique hex.choose_spec h

private lemma inv_hypToBicomplex_coords {h : Hyperbolic} (hh : h ∉ hypZeroDivisorsZero) :
    bcCoord₁ (hypToBicomplex h)⁻¹ = ((hypCoord₁ h : ℂ))⁻¹ ∧
      bcCoord₂ (hypToBicomplex h)⁻¹ = ((hypCoord₂ h : ℂ))⁻¹ := by
  rw [mem_hypZeroDivisorsZero_iff_coords, not_or] at hh
  have h1_ne : bcCoord₁ (hypToBicomplex h) ≠ 0 := by
    rw [bcCoord₁_hypToBicomplex]; exact Complex.ofReal_ne_zero.mpr hh.1
  have h2_ne : bcCoord₂ (hypToBicomplex h) ≠ 0 := by
    rw [bcCoord₂_hypToBicomplex]; exact Complex.ofReal_ne_zero.mpr hh.2
  have hnorm_eq : QuadraticAlgebra.norm (hypToBicomplex h) =
      bcCoord₁ (hypToBicomplex h) * bcCoord₂ (hypToBicomplex h) := by
    rw [QuadraticAlgebra.norm_def]
    simp only [bcCoord₁_def, bcCoord₂_def]
    ring_nf
    simp [Complex.I_sq]
  have hs1 : bcCoord₁ (star (hypToBicomplex h)) = bcCoord₂ (hypToBicomplex h) := by
    simp [bcCoord₁_def, bcCoord₂_def, sub_eq_add_neg]
  have hs2 : bcCoord₂ (star (hypToBicomplex h)) = bcCoord₁ (hypToBicomplex h) := by
    simp [bcCoord₁_def, bcCoord₂_def, sub_eq_add_neg]
  rw [QuadraticAlgebra.inv_def, ← bcCoord₁_hypToBicomplex, ← bcCoord₂_hypToBicomplex]
  refine ⟨?_, ?_⟩
  · simp only [bcCoord₁_smul, hnorm_eq, hs1]
    field_simp [h1_ne, h2_ne]
  · simp only [bcCoord₂_smul, hnorm_eq, hs2]
    field_simp [h1_ne, h2_ne]

/-- Componentwise characterization of `HasDDerivWithinAt` on a nondegenerate `[α, β]_𝔻`. -/
theorem hasDDerivWithinAt_dIcc_mkProductHypFun_iff {γ₁ γ₂ : ℝ → ℂ} {L : Bicomplex}
    {α β τ : Hyperbolic} (hαβ : IsNondegenerateDInterval α β) (hτ : τ ∈ dIcc α β) :
    HasDDerivWithinAt (mkProductHypFun γ₁ γ₂) L (dIcc α β) τ ↔
      HasDerivWithinAt γ₁ (bcCoord₁ L) (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) (hypCoord₁ τ) ∧
        HasDerivWithinAt γ₂ (bcCoord₂ L) (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) (hypCoord₂ τ) := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  have hτc := (mem_dIcc_iff _ _ _).mp hτ
  have hτ₁ : hypCoord₁ τ ∈ Set.Icc (hypCoord₁ α) (hypCoord₁ β) :=
    ⟨((le_iff_hypCoord _ _).mp hτc.1).1, ((le_iff_hypCoord _ _).mp hτc.2).1⟩
  have hτ₂ : hypCoord₂ τ ∈ Set.Icc (hypCoord₂ α) (hypCoord₂ β) :=
    ⟨((le_iff_hypCoord _ _).mp hτc.1).2, ((le_iff_hypCoord _ _).mp hτc.2).2⟩
  rw [hasDerivWithinAt_iff_tendsto, hasDerivWithinAt_iff_tendsto,
    Metric.tendsto_nhdsWithin_nhds, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨δ, hδ, H⟩ := h ((r / 2) • dE₁ + (r / 2) • dE₂) (by simp [half_pos hr])
      rw [mem_dStrongPos_iff] at hδ
      refine ⟨min (hypCoord₁ δ) (hypCoord₂ δ), lt_min hδ.1 hδ.2, fun x hx_mem hxd ↦ ?_⟩
      by_cases hx0 : x = hypCoord₁ τ
      · subst hx0; simp [hr]
      obtain ⟨dy, hdy0, hdy_lt, hdy_mem⟩ :=
        exists_increment_mem_Icc hlt.2 hτ₂ (lt_min hδ.1 hδ.2)
      let h_hyp : Hyperbolic := (x - hypCoord₁ τ) • dE₁ + dy • dE₂
      have hh_mem : τ + h_hyp ∈ dIcc α β := by
        rw [mem_dIcc_iff, le_iff_hypCoord, le_iff_hypCoord, hypCoord₁_add, hypCoord₂_add]
        simp only [h_hyp, hypCoord₁_smul_dE₁_add_smul_dE₂,
          hypCoord₂_smul_dE₁_add_smul_dE₂, add_sub_cancel]
        exact ⟨⟨hx_mem.1, hdy_mem.1⟩, ⟨hx_mem.2, hdy_mem.2⟩⟩
      have hh0 : h_hyp ∉ hypZeroDivisorsZero := by
        rw [mem_hypZeroDivisorsZero_iff_coords]; simp [h_hyp, sub_ne_zero.mpr hx0, hdy0]
      have hhd : dHypModulus h_hyp < δ := by
        rw [lt_iff_le_and_ne]
        refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
        · simp only [h_hyp, hypCoord₁_dHypModulus, hypCoord₁_smul_dE₁_add_smul_dE₂]
          rw [Real.dist_eq] at hxd
          exact le_trans (le_of_lt hxd) (min_le_left _ _)
        · simp only [h_hyp, hypCoord₂_dHypModulus, hypCoord₂_smul_dE₁_add_smul_dE₂]
          exact le_trans (le_of_lt hdy_lt) (min_le_right _ _)
        · have hc := congrArg hypCoord₁ heq
          simp only [h_hyp, hypCoord₁_dHypModulus, hypCoord₁_smul_dE₁_add_smul_dE₂] at hc
          rw [Real.dist_eq] at hxd
          linarith [min_le_left (hypCoord₁ δ) (hypCoord₂ δ)]
      have hle := ((le_iff_hypCoord _ _).mp (H h_hyp hh_mem hh0 hhd).le).1
      rcases inv_hypToBicomplex_coords hh0 with ⟨hinv1, _⟩
      simp only [hypCoord₁_dModulus, bcCoord₁_sub, bcCoord₁_mul, bcCoord₁_mkProductHypFun,
        hypCoord₁_add, hinv1, hypCoord₁_smul, hypCoord₁_dE₁, mul_one, hypCoord₁_dE₂, mul_zero,
        add_zero] at hle
      simp only [h_hyp, hypCoord₁_smul_dE₁_add_smul_dE₂, add_sub_cancel] at hle
      have hdist_eq : dist (‖x - hypCoord₁ τ‖⁻¹ *
          ‖γ₁ x - γ₁ (hypCoord₁ τ) - (x - hypCoord₁ τ) • bcCoord₁ L‖) 0 =
          ‖(γ₁ x - γ₁ (hypCoord₁ τ)) * ((x - hypCoord₁ τ : ℝ) : ℂ)⁻¹ - bcCoord₁ L‖ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (norm_nonneg _)), ← Complex.norm_real, ← norm_inv, ← norm_mul, mul_comm, sub_mul,
          Complex.real_smul, mul_right_comm,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx0)), one_mul]
      rw [hdist_eq]
      linarith [half_pos hr]
    · obtain ⟨δ, hδ, H⟩ := h ((r / 2) • dE₁ + (r / 2) • dE₂) (by simp [half_pos hr])
      rw [mem_dStrongPos_iff] at hδ
      refine ⟨min (hypCoord₁ δ) (hypCoord₂ δ), lt_min hδ.1 hδ.2, fun y hy_mem hyd ↦ ?_⟩
      by_cases hy0 : y = hypCoord₂ τ
      · subst hy0; simp [hr]
      obtain ⟨dx, hdx0, hdx_lt, hdx_mem⟩ :=
        exists_increment_mem_Icc hlt.1 hτ₁ (lt_min hδ.1 hδ.2)
      let h_hyp : Hyperbolic := dx • dE₁ + (y - hypCoord₂ τ) • dE₂
      have hh_mem : τ + h_hyp ∈ dIcc α β := by
        rw [mem_dIcc_iff, le_iff_hypCoord, le_iff_hypCoord, hypCoord₁_add, hypCoord₂_add]
        simp only [h_hyp, hypCoord₁_smul_dE₁_add_smul_dE₂,
          hypCoord₂_smul_dE₁_add_smul_dE₂, add_sub_cancel]
        exact ⟨⟨hdx_mem.1, hy_mem.1⟩, ⟨hdx_mem.2, hy_mem.2⟩⟩
      have hh0 : h_hyp ∉ hypZeroDivisorsZero := by
        rw [mem_hypZeroDivisorsZero_iff_coords]; simp [h_hyp, hdx0, sub_ne_zero.mpr hy0]
      have hhd : dHypModulus h_hyp < δ := by
        rw [lt_iff_le_and_ne]
        refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
        · simp only [h_hyp, hypCoord₁_dHypModulus, hypCoord₁_smul_dE₁_add_smul_dE₂]
          exact le_trans (le_of_lt hdx_lt) (min_le_left _ _)
        · simp only [h_hyp, hypCoord₂_dHypModulus, hypCoord₂_smul_dE₁_add_smul_dE₂]
          rw [Real.dist_eq] at hyd
          exact le_trans (le_of_lt hyd) (min_le_right _ _)
        · have hc := congrArg hypCoord₂ heq
          simp only [h_hyp, hypCoord₂_dHypModulus, hypCoord₂_smul_dE₁_add_smul_dE₂] at hc
          rw [Real.dist_eq] at hyd
          linarith [min_le_right (hypCoord₁ δ) (hypCoord₂ δ)]
      have hle := ((le_iff_hypCoord _ _).mp (H h_hyp hh_mem hh0 hhd).le).2
      rcases inv_hypToBicomplex_coords hh0 with ⟨_, hinv2⟩
      simp only [hypCoord₂_dModulus, bcCoord₂_sub, bcCoord₂_mul, bcCoord₂_mkProductHypFun,
        hypCoord₂_add, hinv2, hypCoord₂_smul, hypCoord₂_dE₁, mul_zero, hypCoord₂_dE₂, mul_one,
        zero_add] at hle
      simp only [h_hyp, hypCoord₂_smul_dE₁_add_smul_dE₂, add_sub_cancel] at hle
      have hdist_eq : dist (‖y - hypCoord₂ τ‖⁻¹ *
          ‖γ₂ y - γ₂ (hypCoord₂ τ) - (y - hypCoord₂ τ) • bcCoord₂ L‖) 0 =
          ‖(γ₂ y - γ₂ (hypCoord₂ τ)) * ((y - hypCoord₂ τ : ℝ) : ℂ)⁻¹ - bcCoord₂ L‖ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (norm_nonneg _)), ← Complex.norm_real, ← norm_inv, ← norm_mul, mul_comm, sub_mul,
          Complex.real_smul, mul_right_comm,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hy0)), one_mul]
      rw [hdist_eq]
      linarith [half_pos hr]
  · rintro ⟨hd₁, hd₂⟩ ε hε
    rw [mem_dStrongPos_iff] at hε
    obtain ⟨δ₁, hδ₁, H₁⟩ := hd₁ (hypCoord₁ ε) hε.1
    obtain ⟨δ₂, hδ₂, H₂⟩ := hd₂ (hypCoord₂ ε) hε.2
    refine ⟨(δ₁ / 2) • dE₁ + (δ₂ / 2) • dE₂, by simp [half_pos hδ₁, half_pos hδ₂],
      fun h hh_mem hh0 hhd ↦ ?_⟩
    have hhd_le := (le_iff_hypCoord _ _).mp hhd.le
    rw [mem_hypZeroDivisorsZero_iff_coords, not_or] at hh0
    rcases inv_hypToBicomplex_coords (by rw [mem_hypZeroDivisorsZero_iff_coords, not_or]; exact hh0)
      with ⟨hinv1, hinv2⟩
    have hh_c := (mem_dIcc_iff _ _ _).mp hh_mem
    have hx_mem : hypCoord₁ τ + hypCoord₁ h ∈ Set.Icc (hypCoord₁ α) (hypCoord₁ β) := by
      rw [← hypCoord₁_add]
      exact ⟨((le_iff_hypCoord _ _).mp hh_c.1).1, ((le_iff_hypCoord _ _).mp hh_c.2).1⟩
    have hy_mem : hypCoord₂ τ + hypCoord₂ h ∈ Set.Icc (hypCoord₂ α) (hypCoord₂ β) := by
      rw [← hypCoord₂_add]
      exact ⟨((le_iff_hypCoord _ _).mp hh_c.1).2, ((le_iff_hypCoord _ _).mp hh_c.2).2⟩
    have hxd : dist (hypCoord₁ τ + hypCoord₁ h) (hypCoord₁ τ) < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left]
      have h1 := hhd_le.1
      simp only [hypCoord₁_dHypModulus, hypCoord₁_smul_dE₁_add_smul_dE₂] at h1
      linarith [half_pos hδ₁]
    have hyd : dist (hypCoord₂ τ + hypCoord₂ h) (hypCoord₂ τ) < δ₂ := by
      rw [Real.dist_eq, add_sub_cancel_left]
      have h2 := hhd_le.2
      simp only [hypCoord₂_dHypModulus, hypCoord₂_smul_dE₁_add_smul_dE₂] at h2
      linarith [half_pos hδ₂]
    have b₁ := H₁ hx_mem hxd
    have b₂ := H₂ hy_mem hyd
    simp only [Real.dist_eq, sub_zero, add_sub_cancel_left] at b₁ b₂
    have hb1_nonneg : 0 ≤ ‖hypCoord₁ h‖⁻¹ *
        ‖γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ) - hypCoord₁ h • bcCoord₁ L‖ :=
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
    have hb2_nonneg : 0 ≤ ‖hypCoord₂ h‖⁻¹ *
        ‖γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ) - hypCoord₂ h • bcCoord₂ L‖ :=
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
    rw [abs_of_nonneg hb1_nonneg] at b₁
    rw [abs_of_nonneg hb2_nonneg] at b₂
    have hnorm1 : ‖(γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ)) * (↑(hypCoord₁ h))⁻¹ -
        bcCoord₁ L‖ = ‖hypCoord₁ h‖⁻¹ *
          ‖γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ) - hypCoord₁ h • bcCoord₁ L‖ := by
      have hmul : ((γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ)) * (↑(hypCoord₁ h))⁻¹ -
          bcCoord₁ L) * (↑(hypCoord₁ h)) =
          γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ) - hypCoord₁ h • bcCoord₁ L := by
        rw [sub_mul, inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.mpr hh0.1), Complex.real_smul,
          mul_comm (bcCoord₁ L)]
      have hn := congrArg norm hmul
      rw [norm_mul, Complex.norm_real] at hn
      calc
        ‖(γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ)) * (↑(hypCoord₁ h))⁻¹ - bcCoord₁ L‖ =
            (‖hypCoord₁ h‖⁻¹ * ‖hypCoord₁ h‖) *
              ‖(γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ)) * (↑(hypCoord₁ h))⁻¹ -
                bcCoord₁ L‖ := by
          rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh0.1), one_mul]
        _ = ‖hypCoord₁ h‖⁻¹ *
              ‖γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ) - hypCoord₁ h • bcCoord₁ L‖ := by
          rw [← hn]; ring
    have hnorm2 : ‖(γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ)) * (↑(hypCoord₂ h))⁻¹ -
        bcCoord₂ L‖ = ‖hypCoord₂ h‖⁻¹ *
          ‖γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ) - hypCoord₂ h • bcCoord₂ L‖ := by
      have hmul : ((γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ)) * (↑(hypCoord₂ h))⁻¹ -
          bcCoord₂ L) * (↑(hypCoord₂ h)) =
          γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ) - hypCoord₂ h • bcCoord₂ L := by
        rw [sub_mul, inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.mpr hh0.2), Complex.real_smul,
          mul_comm (bcCoord₂ L)]
      have hn := congrArg norm hmul
      rw [norm_mul, Complex.norm_real] at hn
      calc
        ‖(γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ)) * (↑(hypCoord₂ h))⁻¹ - bcCoord₂ L‖ =
            (‖hypCoord₂ h‖⁻¹ * ‖hypCoord₂ h‖) *
              ‖(γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ)) * (↑(hypCoord₂ h))⁻¹ -
                bcCoord₂ L‖ := by
          rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh0.2), one_mul]
        _ = ‖hypCoord₂ h‖⁻¹ *
              ‖γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ) - hypCoord₂ h • bcCoord₂ L‖ := by
          rw [← hn]; ring
    rw [lt_iff_le_and_ne]
    refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
    · simp only [hypCoord₁_dModulus, bcCoord₁_sub, bcCoord₁_mul, bcCoord₁_mkProductHypFun,
        hypCoord₁_add, hinv1, hnorm1]; exact b₁.le
    · simp only [hypCoord₂_dModulus, bcCoord₂_sub, bcCoord₂_mul, bcCoord₂_mkProductHypFun,
        hypCoord₂_add, hinv2, hnorm2]; exact b₂.le
    · have hc := congrArg hypCoord₁ heq
      simp only [hypCoord₁_dModulus, bcCoord₁_sub, bcCoord₁_mul, bcCoord₁_mkProductHypFun,
        hypCoord₁_add, hinv1, hnorm1] at hc
      linarith

/-- Componentwise sufficiency for unrestricted `HasDDerivAt` of product-type functions. -/
theorem hasDDerivAt_mkProductHypFun {γ₁ γ₂ : ℝ → ℂ} {c₁ c₂ : ℂ} {τ : Hyperbolic}
    (h₁ : HasDerivAt γ₁ c₁ (hypCoord₁ τ)) (h₂ : HasDerivAt γ₂ c₂ (hypCoord₂ τ)) :
    HasDDerivAt (mkProductHypFun γ₁ γ₂) (c₁ • bcE₁ + c₂ • bcE₂) τ := by
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds] at h₁ h₂
  intro ε hε
  rw [mem_dStrongPos_iff] at hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ (hypCoord₁ ε) hε.1
  obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ (hypCoord₂ ε) hε.2
  refine ⟨(δ₁ / 2) • dE₁ + (δ₂ / 2) • dE₂, by simp [half_pos hδ₁, half_pos hδ₂],
    fun h _ hh0 hhd ↦ ?_⟩
  have hhd_le := (le_iff_hypCoord _ _).mp hhd.le
  rw [mem_hypZeroDivisorsZero_iff_coords, not_or] at hh0
  rcases inv_hypToBicomplex_coords (by rw [mem_hypZeroDivisorsZero_iff_coords, not_or]; exact hh0)
    with ⟨hinv1, hinv2⟩
  have hxd : dist (hypCoord₁ τ + hypCoord₁ h) (hypCoord₁ τ) < δ₁ := by
    rw [Real.dist_eq, add_sub_cancel_left]
    have h1 := hhd_le.1
    simp only [hypCoord₁_dHypModulus, hypCoord₁_smul_dE₁_add_smul_dE₂] at h1
    linarith [half_pos hδ₁]
  have hyd : dist (hypCoord₂ τ + hypCoord₂ h) (hypCoord₂ τ) < δ₂ := by
    rw [Real.dist_eq, add_sub_cancel_left]
    have h2 := hhd_le.2
    simp only [hypCoord₂_dHypModulus, hypCoord₂_smul_dE₁_add_smul_dE₂] at h2
    linarith [half_pos hδ₂]
  have b₁ := H₁ hxd
  have b₂ := H₂ hyd
  simp only [Real.dist_eq, sub_zero, add_sub_cancel_left] at b₁ b₂
  have hb1_nonneg : 0 ≤ ‖hypCoord₁ h‖⁻¹ *
      ‖γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ) - hypCoord₁ h • c₁‖ :=
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  have hb2_nonneg : 0 ≤ ‖hypCoord₂ h‖⁻¹ *
      ‖γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ) - hypCoord₂ h • c₂‖ :=
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  rw [abs_of_nonneg hb1_nonneg] at b₁
  rw [abs_of_nonneg hb2_nonneg] at b₂
  have hnorm1 : ‖(γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ)) * (↑(hypCoord₁ h))⁻¹ - c₁‖ =
      ‖hypCoord₁ h‖⁻¹ * ‖γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ) - hypCoord₁ h • c₁‖ := by
    have hmul : ((γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ)) * (↑(hypCoord₁ h))⁻¹ - c₁) *
        (↑(hypCoord₁ h)) =
        γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ) - hypCoord₁ h • c₁ := by
      rw [sub_mul, inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.mpr hh0.1), Complex.real_smul,
        mul_comm c₁]
    have hn := congrArg norm hmul
    rw [norm_mul, Complex.norm_real] at hn
    calc
      ‖(γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ)) * (↑(hypCoord₁ h))⁻¹ - c₁‖ =
          (‖hypCoord₁ h‖⁻¹ * ‖hypCoord₁ h‖) *
            ‖(γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ)) * (↑(hypCoord₁ h))⁻¹ - c₁‖ := by
        rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh0.1), one_mul]
      _ = ‖hypCoord₁ h‖⁻¹ *
            ‖γ₁ (hypCoord₁ τ + hypCoord₁ h) - γ₁ (hypCoord₁ τ) - hypCoord₁ h • c₁‖ := by
        rw [← hn]; ring
  have hnorm2 : ‖(γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ)) * (↑(hypCoord₂ h))⁻¹ - c₂‖ =
      ‖hypCoord₂ h‖⁻¹ * ‖γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ) - hypCoord₂ h • c₂‖ := by
    have hmul : ((γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ)) * (↑(hypCoord₂ h))⁻¹ - c₂) *
        (↑(hypCoord₂ h)) =
        γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ) - hypCoord₂ h • c₂ := by
      rw [sub_mul, inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.mpr hh0.2), Complex.real_smul,
        mul_comm c₂]
    have hn := congrArg norm hmul
    rw [norm_mul, Complex.norm_real] at hn
    calc
      ‖(γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ)) * (↑(hypCoord₂ h))⁻¹ - c₂‖ =
          (‖hypCoord₂ h‖⁻¹ * ‖hypCoord₂ h‖) *
            ‖(γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ)) * (↑(hypCoord₂ h))⁻¹ - c₂‖ := by
        rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh0.2), one_mul]
      _ = ‖hypCoord₂ h‖⁻¹ *
            ‖γ₂ (hypCoord₂ τ + hypCoord₂ h) - γ₂ (hypCoord₂ τ) - hypCoord₂ h • c₂‖ := by
        rw [← hn]; ring
  rw [lt_iff_le_and_ne]
  refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
  · simp only [hypCoord₁_dModulus, bcCoord₁_sub, bcCoord₁_mul, bcCoord₁_mkProductHypFun,
      hypCoord₁_add, hinv1, bcCoord₁_smul_bcE₁_add_smul_bcE₂, hnorm1]; exact b₁.le
  · simp only [hypCoord₂_dModulus, bcCoord₂_sub, bcCoord₂_mul, bcCoord₂_mkProductHypFun,
      hypCoord₂_add, hinv2, bcCoord₂_smul_bcE₁_add_smul_bcE₂, hnorm2]; exact b₂.le
  · have hc := congrArg hypCoord₁ heq
    simp only [hypCoord₁_dModulus, bcCoord₁_sub, bcCoord₁_mul, bcCoord₁_mkProductHypFun,
      hypCoord₁_add, hinv1, bcCoord₁_smul_bcE₁_add_smul_bcE₂, hnorm1] at hc
    linarith

/-- Literal `𝔻`-differentiability on `[α, β]_𝔻` without requiring continuity of `Γ'`. -/
def IsLiteralDSmoothOn (Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Prop :=
  ∀ τ ∈ dIcc α β, ∃ L, HasDDerivWithinAt Γ L (dIcc α β) τ

/-- `𝔻`-smoothness on `[α, β]_𝔻`: `Γ` is `𝔻`-differentiable on `[α, β]_𝔻` and `dDerivWithin Γ`
is `𝔻`-continuous on `[α, β]_𝔻`. -/
def IsDSmoothOn (Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Prop :=
  IsLiteralDSmoothOn Γ α β ∧ IsDContinuousHypOn (dDerivWithin Γ (dIcc α β)) (dIcc α β)

/-- Piecewise `𝔻`-smoothness on `[α, β]_𝔻`: there exists a partition `P` such that `Γ` is
`𝔻`-smooth on each subinterval `[ζ_{k-1}, ζ_k]_𝔻`. -/
def IsPiecewiseDSmoothOn (Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Prop :=
  ∃ P : DPartition α β, ∀ k : Fin P.n, IsDSmoothOn Γ (P.pts k.castSucc) (P.pts k.succ)

/-- Hyperbolic interval integral `\int_{[\alpha, \beta]_{\mathbb{D}}} g(\tau)\, d\tau` defined
via the idempotent coordinates of `g`. -/
@[expose] def hypIntervalIntegral (g : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Bicomplex :=
  (∫ t in hypCoord₁ α..hypCoord₁ β, bcCoord₁ (g (t • dE₁ + hypCoord₂ α • dE₂))) • bcE₁ +
    (∫ s in hypCoord₂ α..hypCoord₂ β, bcCoord₂ (g (hypCoord₁ α • dE₁ + s • dE₂))) • bcE₂

/-- Unfolding formula for `hypIntervalIntegral`. -/
theorem hypIntervalIntegral_def (g : Hyperbolic → Bicomplex) (α β : Hyperbolic) :
    hypIntervalIntegral g α β =
      (∫ t in hypCoord₁ α..hypCoord₁ β, bcCoord₁ (g (t • dE₁ + hypCoord₂ α • dE₂))) • bcE₁ +
        (∫ s in hypCoord₂ α..hypCoord₂ β, bcCoord₂ (g (hypCoord₁ α • dE₁ + s • dE₂))) • bcE₂ :=
  rfl

/-- Evaluation of `hypIntervalIntegral` on product-type functions `g₁ e₁ + g₂ e₂`. -/
theorem hypIntervalIntegral_mkProductHypFun (g₁ g₂ : ℝ → ℂ) (α β : Hyperbolic) :
    hypIntervalIntegral (mkProductHypFun g₁ g₂) α β =
      (∫ t in hypCoord₁ α..hypCoord₁ β, g₁ t) • bcE₁ +
        (∫ s in hypCoord₂ α..hypCoord₂ β, g₂ s) • bcE₂ := by
  simp [hypIntervalIntegral]

/-- Componentwise characterization of `IsDSmoothOn` on nondegenerate `[α, β]_𝔻`. -/
theorem isDSmoothOn_mkProductHypFun_iff {γ₁ γ₂ : ℝ → ℂ} {α β : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β) :
    IsDSmoothOn (mkProductHypFun γ₁ γ₂) α β ↔
      ContDiffOn ℝ 1 γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) ∧
        ContDiffOn ℝ 1 γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  have hne₁ := Set.nonempty_Icc.mpr hlt.1.le
  have hne₂ := Set.nonempty_Icc.mpr hlt.2.le
  let s₁ := Set.Icc (hypCoord₁ α) (hypCoord₁ β)
  let s₂ := Set.Icc (hypCoord₂ α) (hypCoord₂ β)
  have hud₁ : UniqueDiffOn ℝ s₁ := uniqueDiffOn_Icc hlt.1
  have hud₂ : UniqueDiffOn ℝ s₂ := uniqueDiffOn_Icc hlt.2
  constructor
  · rintro ⟨hdiff, hcont⟩
    have hdiff₁ : DifferentiableOn ℝ γ₁ s₁ := fun t ht ↦ by
      let τ := t • dE₁ + hypCoord₂ α • dE₂
      have hτ : τ ∈ dIcc α β := by simp [τ, ht.1, ht.2, hlt.2.le]
      obtain ⟨L, hL⟩ := hdiff τ hτ
      have h1 := ((hasDDerivWithinAt_dIcc_mkProductHypFun_iff hαβ hτ).mp hL).1
      have ht_eq : hypCoord₁ τ = t := by simp [τ]
      rw [ht_eq] at h1
      exact h1.differentiableWithinAt
    have hdiff₂ : DifferentiableOn ℝ γ₂ s₂ := fun s hs ↦ by
      let τ := hypCoord₁ α • dE₁ + s • dE₂
      have hτ : τ ∈ dIcc α β := by simp [τ, hs.1, hs.2, hlt.1.le]
      obtain ⟨L, hL⟩ := hdiff τ hτ
      have h2 := ((hasDDerivWithinAt_dIcc_mkProductHypFun_iff hαβ hτ).mp hL).2
      have hs_eq : hypCoord₂ τ = s := by simp [τ]
      rw [hs_eq] at h2
      exact h2.differentiableWithinAt
    have heq : Set.EqOn (dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β))
        (mkProductHypFun (derivWithin γ₁ s₁) (derivWithin γ₂ s₂)) (dIcc α β) := fun τ hτ ↦ by
      have hτc := (mem_dIcc_iff _ _ _).mp hτ
      have hc₁ := (le_iff_hypCoord _ _).mp hτc.1
      have hc₂ := (le_iff_hypCoord _ _).mp hτc.2
      have ht_mem : hypCoord₁ τ ∈ s₁ := ⟨hc₁.1, hc₂.1⟩
      have hs_mem : hypCoord₂ τ ∈ s₂ := ⟨hc₁.2, hc₂.2⟩
      have hw : HasDDerivWithinAt (mkProductHypFun γ₁ γ₂)
          (derivWithin γ₁ s₁ (hypCoord₁ τ) • bcE₁ + derivWithin γ₂ s₂ (hypCoord₂ τ) • bcE₂)
          (dIcc α β) τ := by
        rw [hasDDerivWithinAt_dIcc_mkProductHypFun_iff hαβ hτ]
        simp only [bcCoord₁_smul_bcE₁_add_smul_bcE₂, bcCoord₂_smul_bcE₁_add_smul_bcE₂]
        exact ⟨(hdiff₁ _ ht_mem).hasDerivWithinAt, (hdiff₂ _ hs_mem).hasDerivWithinAt⟩
      exact hw.dDerivWithin_eq hαβ hτ
    rw [isDContinuousHypOn_iff_continuousOn] at hcont
    have hcont' : IsDContinuousHypOn
        (mkProductHypFun (derivWithin γ₁ s₁) (derivWithin γ₂ s₂)) (dIcc α β) :=
      (isDContinuousHypOn_iff_continuousOn _ _).mpr (hcont.congr fun _ hτ ↦ (heq hτ).symm)
    rw [dIcc_eq_hypProductSet, isDContinuousHypOn_mkProductHypFun_iff hne₁ hne₂] at hcont'
    exact ⟨(contDiffOn_one_iff_derivWithin hud₁).mpr ⟨hdiff₁, hcont'.1⟩,
      (contDiffOn_one_iff_derivWithin hud₂).mpr ⟨hdiff₂, hcont'.2⟩⟩
  · rintro ⟨hc₁, hc₂⟩
    obtain ⟨hd₁, hcd₁⟩ := (contDiffOn_one_iff_derivWithin hud₁).mp hc₁
    obtain ⟨hd₂, hcd₂⟩ := (contDiffOn_one_iff_derivWithin hud₂).mp hc₂
    have hw_all : ∀ τ ∈ dIcc α β, HasDDerivWithinAt (mkProductHypFun γ₁ γ₂)
        (derivWithin γ₁ s₁ (hypCoord₁ τ) • bcE₁ + derivWithin γ₂ s₂ (hypCoord₂ τ) • bcE₂)
        (dIcc α β) τ := by
      intro τ hτ
      have hτc := (mem_dIcc_iff _ _ _).mp hτ
      have hc₁' := (le_iff_hypCoord _ _).mp hτc.1
      have hc₂' := (le_iff_hypCoord _ _).mp hτc.2
      have ht_mem : hypCoord₁ τ ∈ s₁ := ⟨hc₁'.1, hc₂'.1⟩
      have hs_mem : hypCoord₂ τ ∈ s₂ := ⟨hc₁'.2, hc₂'.2⟩
      rw [hasDDerivWithinAt_dIcc_mkProductHypFun_iff hαβ hτ]
      simp only [bcCoord₁_smul_bcE₁_add_smul_bcE₂, bcCoord₂_smul_bcE₁_add_smul_bcE₂]
      exact ⟨(hd₁ _ ht_mem).hasDerivWithinAt, (hd₂ _ hs_mem).hasDerivWithinAt⟩
    refine ⟨fun τ hτ ↦ ⟨_, hw_all τ hτ⟩, ?_⟩
    rw [isDContinuousHypOn_iff_continuousOn]
    have hcont' : ContinuousOn
        (mkProductHypFun (derivWithin γ₁ s₁) (derivWithin γ₂ s₂)) (dIcc α β) := by
      rw [← isDContinuousHypOn_iff_continuousOn, dIcc_eq_hypProductSet,
        isDContinuousHypOn_mkProductHypFun_iff hne₁ hne₂]
      exact ⟨hcd₁, hcd₂⟩
    exact hcont'.congr fun τ hτ ↦ (hw_all τ hτ).dDerivWithin_eq hαβ hτ

/-- Componentwise characterization of `IsPiecewiseDSmoothOn` on nondegenerate `[α, β]_𝔻`. -/
theorem isPiecewiseDSmoothOn_mkProductHypFun_iff {γ₁ γ₂ : ℝ → ℂ} {α β : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β) :
    IsPiecewiseDSmoothOn (mkProductHypFun γ₁ γ₂) α β ↔
      TauCeti.IsPiecewiseC1On γ₁ (hypCoord₁ α) (hypCoord₁ β) ∧
        TauCeti.IsPiecewiseC1On γ₂ (hypCoord₂ α) (hypCoord₂ β) := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  constructor
  · rintro ⟨P, hP⟩
    have hc_seg : ∀ k : Fin P.n,
        ContDiffOn ℝ 1 γ₁ (Set.Icc (hypCoord₁ (P.pts k.castSucc)) (hypCoord₁ (P.pts k.succ))) ∧
          ContDiffOn ℝ 1 γ₂ (Set.Icc (hypCoord₂ (P.pts k.castSucc)) (hypCoord₂ (P.pts k.succ))) :=
      fun k ↦ (isDSmoothOn_mkProductHypFun_iff ((isNondegenerateDInterval_iff _ _).mpr
        ⟨P.strictMono_coord₁ Fin.castSucc_lt_succ, P.strictMono_coord₂ Fin.castSucc_lt_succ⟩)).mp
          (hP k)
    have hpw₁ : ∀ m ≤ P.n, (hm : m < P.n + 1) →
        TauCeti.IsPiecewiseC1On γ₁ (hypCoord₁ (P.pts 0)) (hypCoord₁ (P.pts ⟨m, hm⟩)) := by
      intro m
      induction m with
      | zero =>
        intro _ hm
        refine TauCeti.IsPiecewiseC1On.of_contDiffOn fun x hx ↦ ?_
        rw [show (⟨0, hm⟩ : Fin (P.n + 1)) = 0 from rfl, Set.uIcc_self] at hx ⊢
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact contDiffWithinAt_singleton
      | succ m ih =>
        intro hle hm
        have hm' : m < P.n := Nat.lt_of_succ_lt_succ hm
        have hstep : TauCeti.IsPiecewiseC1On γ₁
            (hypCoord₁ (P.pts (⟨m, hm'⟩ : Fin P.n).castSucc))
            (hypCoord₁ (P.pts (⟨m, hm'⟩ : Fin P.n).succ)) :=
          TauCeti.IsPiecewiseC1On.of_contDiffOn (by
            rw [Set.uIcc_of_le (P.strictMono_coord₁ Fin.castSucc_lt_succ).le]
            exact (hc_seg ⟨m, hm'⟩).1)
        exact (ih (Nat.le_of_succ_le hle) (Nat.lt_succ_of_lt hm')).trans hstep
    have hpw₂ : ∀ m ≤ P.n, (hm : m < P.n + 1) →
        TauCeti.IsPiecewiseC1On γ₂ (hypCoord₂ (P.pts 0)) (hypCoord₂ (P.pts ⟨m, hm⟩)) := by
      intro m
      induction m with
      | zero =>
        intro _ hm
        refine TauCeti.IsPiecewiseC1On.of_contDiffOn fun x hx ↦ ?_
        rw [show (⟨0, hm⟩ : Fin (P.n + 1)) = 0 from rfl, Set.uIcc_self] at hx ⊢
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact contDiffWithinAt_singleton
      | succ m ih =>
        intro hle hm
        have hm' : m < P.n := Nat.lt_of_succ_lt_succ hm
        have hstep : TauCeti.IsPiecewiseC1On γ₂
            (hypCoord₂ (P.pts (⟨m, hm'⟩ : Fin P.n).castSucc))
            (hypCoord₂ (P.pts (⟨m, hm'⟩ : Fin P.n).succ)) :=
          TauCeti.IsPiecewiseC1On.of_contDiffOn (by
            rw [Set.uIcc_of_le (P.strictMono_coord₂ Fin.castSucc_lt_succ).le]
            exact (hc_seg ⟨m, hm'⟩).2)
        exact (ih (Nat.le_of_succ_le hle) (Nat.lt_succ_of_lt hm')).trans hstep
    refine ⟨?_, ?_⟩
    · have h1 := hpw₁ P.n le_rfl (Nat.lt_succ_self P.n)
      rwa [P.pts_zero, show (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n from rfl,
        P.pts_last] at h1
    · have h2 := hpw₂ P.n le_rfl (Nat.lt_succ_self P.n)
      rwa [P.pts_zero, show (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n from rfl,
        P.pts_last] at h2
  · rintro ⟨hγ₁, hγ₂⟩
    obtain ⟨p₁, hp₁_sub, hC₁⟩ := hγ₁.exists_breakpoints
    obtain ⟨p₂, hp₂_sub, hC₂⟩ := hγ₂.exists_breakpoints
    let S₁ : Finset ℝ := insert (hypCoord₁ α) (insert (hypCoord₁ β) p₁)
    let S₂ : Finset ℝ := insert (hypCoord₂ α) (insert (hypCoord₂ β) p₂)
    have hS₁_sub : (S₁ : Set ℝ) ⊆ Set.Icc (hypCoord₁ α) (hypCoord₁ β) := by
      intro x hx
      simp only [S₁, Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | rfl | hxp
      · exact Set.left_mem_Icc.mpr hlt.1.le
      · exact Set.right_mem_Icc.mpr hlt.1.le
      · have h := hp₁_sub hxp
        rw [min_eq_left hlt.1.le, max_eq_right hlt.1.le] at h
        exact Set.Ioo_subset_Icc_self h
    have hS₂_sub : (S₂ : Set ℝ) ⊆ Set.Icc (hypCoord₂ α) (hypCoord₂ β) := by
      intro x hx
      simp only [S₂, Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | rfl | hxp
      · exact Set.left_mem_Icc.mpr hlt.2.le
      · exact Set.right_mem_Icc.mpr hlt.2.le
      · have h := hp₂_sub hxp
        rw [min_eq_left hlt.2.le, max_eq_right hlt.2.le] at h
        exact Set.Ioo_subset_Icc_self h
    let P₁ := RealPartition.ofFinset S₁ hlt.1 (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hS₁_sub
    let P₂ := RealPartition.ofFinset S₂ hlt.2 (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hS₂_sub
    obtain ⟨P₁', hP₁'n, hP₁'sub⟩ := P₁.refineToLength (le_max_left P₁.n P₂.n)
    obtain ⟨P₂', hP₂'n, hP₂'sub⟩ := P₂.refineToLength (le_max_right P₁.n P₂.n)
    let P := DPartition.ofRealPartitions P₁' P₂' (hP₁'n.trans hP₂'n.symm)
    refine ⟨P, fun k ↦ ?_⟩
    have hsub : IsNondegenerateDInterval (P.pts k.castSucc) (P.pts k.succ) :=
      (isNondegenerateDInterval_iff _ _).mpr
        ⟨P.strictMono_coord₁ Fin.castSucc_lt_succ, P.strictMono_coord₂ Fin.castSucc_lt_succ⟩
    rw [isDSmoothOn_mkProductHypFun_iff hsub]
    have hp₁ : hypCoord₁ (P.pts k.castSucc) = P₁'.pts k.castSucc ∧
        hypCoord₁ (P.pts k.succ) = P₁'.pts k.succ := by
      simp [P, DPartition.ofRealPartitions_pts]
    have hp₂ : hypCoord₂ (P.pts k.castSucc) =
          P₂'.pts (k.cast (hP₁'n.trans hP₂'n.symm)).castSucc ∧
        hypCoord₂ (P.pts k.succ) =
          P₂'.pts (k.cast (hP₁'n.trans hP₂'n.symm)).succ := by
      simp only [P, DPartition.ofRealPartitions_n, DPartition.ofRealPartitions_pts, hypCoord₂_add,
        hypCoord₂_smul, hypCoord₂_dE₁, mul_zero, hypCoord₂_dE₂, mul_one, zero_add]
      exact ⟨congrArg P₂'.pts (Fin.ext rfl), congrArg P₂'.pts (Fin.ext rfl)⟩
    rw [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
    refine ⟨hC₁ _ _ ?_ ?_, hC₂ _ _ ?_ ?_⟩
    · rw [Set.uIcc_of_le hlt.1.le]
      exact Set.Icc_subset_Icc (P₁'.pts_mem_Icc k.castSucc).1 (P₁'.pts_mem_Icc k.succ).2
    · rw [Set.disjoint_left]
      intro x hxp hxoo
      have hxS₁ : x ∈ S₁ := Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_coe.mp hxp))
      have hx_supp : x ∈ P₁'.support :=
        hP₁'sub ((RealPartition.support_ofFinset S₁ hlt.1 _ _ hS₁_sub).symm ▸ hxS₁)
      obtain ⟨i, hi⟩ := P₁'.mem_support_iff.mp hx_supp
      rcases le_or_gt i k.castSucc with hik | hik
      · exact not_lt_of_ge (hi ▸ P₁'.strictMono.monotone hik) hxoo.1
      · exact not_lt_of_ge
          (hi ▸ P₁'.strictMono.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hik)))
          hxoo.2
    · rw [Set.uIcc_of_le hlt.2.le]
      exact Set.Icc_subset_Icc (P₂'.pts_mem_Icc _).1 (P₂'.pts_mem_Icc _).2
    · rw [Set.disjoint_left]
      intro x hxp hxoo
      have hxS₂ : x ∈ S₂ := Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_coe.mp hxp))
      have hx_supp : x ∈ P₂'.support :=
        hP₂'sub ((RealPartition.support_ofFinset S₂ hlt.2 _ _ hS₂_sub).symm ▸ hxS₂)
      obtain ⟨i, hi⟩ := P₂'.mem_support_iff.mp hx_supp
      let k' := k.cast (hP₁'n.trans hP₂'n.symm)
      rcases le_or_gt i k'.castSucc with hik | hik
      · exact not_lt_of_ge (hi ▸ P₂'.strictMono.monotone hik) hxoo.1
      · exact not_lt_of_ge
          (hi ▸ P₂'.strictMono.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hik)))
          hxoo.2

private def volterraCoord (t : ℝ) : ℂ :=
  if t = 0 then 0 else ((t ^ 2 * Real.sin (1 / t ^ 2) : ℝ) : ℂ)

private lemma differentiableAt_volterraCoord (t : ℝ) : DifferentiableAt ℝ volterraCoord t := by
  by_cases ht : t = 0
  · subst ht
    rw [DifferentiableAt]
    refine ⟨(0 : ℝ →L[ℝ] ℂ), ?_⟩
    rw [hasFDerivAt_iff_tendsto]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    by_cases hy0 : y = 0
    · simp [hy0, volterraCoord, hε]
    · simp only [volterraCoord, hy0, ↓reduceIte, sub_zero, zero_apply,
        dist_zero_right, Real.norm_eq_abs, Complex.norm_real, abs_mul, abs_pow, abs_inv, abs_abs]
      have hsin : |Real.sin (1 / y ^ 2)| ≤ 1 := Real.abs_sin_le_one _
      have hy_pos : 0 < |y| := abs_pos.mpr hy0
      have hsq : |y| ^ 2 = |y| * |y| := sq |y|
      have h1 : |y|⁻¹ * (|y| ^ 2 * |Real.sin (1 / y ^ 2)|) ≤ |y|⁻¹ * (|y| ^ 2 * 1) := by gcongr
      have h2 : |y|⁻¹ * (|y| ^ 2 * 1) = |y| := by
        rw [mul_one, hsq, ← mul_assoc, inv_mul_cancel₀ hy_pos.ne', one_mul]
      linarith
  · have hev : volterraCoord =ᶠ[nhds t]
        fun x : ℝ ↦ ((x ^ 2 * Real.sin (1 / x ^ 2) : ℝ) : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds ht] with x hx
      simp [volterraCoord, hx]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hpow : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ 2) t := differentiableAt_id.pow 2
    have hsin : DifferentiableAt ℝ (fun x : ℝ ↦ Real.sin (1 / x ^ 2)) t :=
      Real.differentiable_sin.differentiableAt.comp t
        ((differentiableAt_const (1 : ℝ)).div hpow (pow_ne_zero 2 ht))
    exact Complex.ofRealCLM.differentiableAt.comp t (hpow.mul hsin)

/-- Counterexample to literal `𝔻`-smoothness without continuity of `Γ'`: the Volterra-type path
`τ ↦ (t^2 sin(1/t^2)) e₁` on `[0, 1]_𝔻` has a `𝔻`-derivative at every point of `[0, 1]_𝔻`,
yet fails `𝔻`-bounded variation. -/
theorem not_isDBoundedVariation_of_isLiteralDSmoothOn :
    ∃ (Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic),
      IsNondegenerateDInterval α β ∧ IsProductTypeHypFunOn Γ (dIcc α β) ∧
        IsLiteralDSmoothOn Γ α β ∧ ¬ IsDBoundedVariation Γ α β := by
  let Γ := mkProductHypFun volterraCoord (fun _ ↦ 0)
  have h01 : IsNondegenerateDInterval (0 : Hyperbolic) 1 := by
    rw [isNondegenerateDInterval_iff]; simp
  refine ⟨Γ, 0, 1, h01, ⟨volterraCoord, fun _ ↦ 0, Set.eqOn_refl _ _⟩, ?_, ?_⟩
  · intro τ _
    let L := deriv volterraCoord (hypCoord₁ τ) • bcE₁ + (0 : ℂ) • bcE₂
    have h1 : HasDDerivAt Γ L τ :=
      hasDDerivAt_mkProductHypFun (differentiableAt_volterraCoord (hypCoord₁ τ)).hasDerivAt
        (hasDerivAt_const (hypCoord₂ τ) (0 : ℂ))
    refine ⟨L, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, H⟩ := h1 ε hε
    exact ⟨δ, hδ, fun h _ hh0 hhd ↦ H h trivial hh0 hhd⟩
  · intro hbv
    have hbv₁ : BoundedVariationOn volterraCoord (Set.Icc 0 1) := by
      have h := (isDBoundedVariation_iff_components volterraCoord (fun _ ↦ 0) h01).mp hbv
      simpa using h.1
    obtain ⟨C, hC⟩ := (bddAbove_range_realPartVar_iff zero_lt_one).mpr hbv₁
    obtain ⟨K, hK_def⟩ : ∃ K : ℕ, K = 64 * (Nat.floor (max C 0) + 1) + 4 := ⟨_, rfl⟩
    obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = 2 ^ K := ⟨_, rfl⟩
    have hN : 2 ≤ N := by
      have : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      simpa [hN_def] using this
    obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = 2 * N + 1 := ⟨_, rfl⟩
    have hM_ne : M ≠ 0 := by omega
    let pt : ℕ → ℝ := fun j ↦
      if j = 0 then 0
      else if j = M then 1
      else 1 / Real.sqrt (((M - j : ℕ) + (1 / 2 : ℝ)) * Real.pi)
    have hpt_pos : ∀ j, 0 < j → j < M → 0 < pt j := fun j hj0 hjM ↦ by
      simp only [pt, hj0.ne', ↓reduceIte, hjM.ne]
      have hsub : 1 ≤ M - j := by omega
      have hpos : 0 < ((M - j : ℕ) + (1 / 2 : ℝ)) * Real.pi := by positivity
      exact div_pos zero_lt_one (Real.sqrt_pos.mpr hpos)
    have hpt_lt_one : ∀ j, 0 < j → j < M → pt j < 1 := fun j hj0 hjM ↦ by
      simp only [pt, hj0.ne', ↓reduceIte, hjM.ne]
      rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
      have hsub : (1 : ℝ) ≤ (M - j : ℕ) := by exact_mod_cast (show 1 ≤ M - j by omega)
      have hgt : (1 : ℝ) < ((M - j : ℕ) + (1 / 2 : ℝ)) * Real.pi := by
        nlinarith [Real.two_le_pi]
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (((M - j : ℕ) + (1 / 2 : ℝ)) * Real.pi) :=
          Real.sqrt_lt_sqrt zero_le_one hgt
    have hpt_mono : ∀ i j : Fin (M + 1), i < j → pt i.1 < pt j.1 := by
      intro i j hij
      rcases eq_or_ne i.1 0 with hi0 | hi0
      · rw [hi0]
        simp only [pt, ↓reduceIte]
        rcases eq_or_ne j.1 M with hjM | hjM
        · simp [hjM, hM_ne]
        · exact hpt_pos j.1 (by omega) (by omega)
      · rcases eq_or_ne j.1 M with hjM | hjM
        · rw [hjM]
          simp only [pt, ↓reduceIte, hM_ne]
          exact hpt_lt_one i.1 (Nat.pos_of_ne_zero hi0) (by omega)
        · have hiM : i.1 ≠ M := by omega
          have hj0 : j.1 ≠ 0 := by omega
          simp only [pt, hi0, hiM, hj0, hjM, ↓reduceIte]
          have hpos_i : 0 < ((M - i.1 : ℕ) + (1 / 2 : ℝ)) * Real.pi := by positivity
          have hpos_j : 0 < ((M - j.1 : ℕ) + (1 / 2 : ℝ)) * Real.pi := by positivity
          rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hpos_i) (Real.sqrt_pos.mpr hpos_j),
            one_mul, one_mul, Real.sqrt_lt_sqrt_iff hpos_j.le]
          have hsub_lt : ((M - j.1 : ℕ) : ℝ) < ((M - i.1 : ℕ) : ℝ) := by
            exact_mod_cast (show M - j.1 < M - i.1 by omega)
          nlinarith [Real.pi_pos]
    let P : RealPartition (0 : ℝ) 1 :=
      ⟨M, by omega, fun i ↦ pt i.1, by simp [pt], by simp [pt, hM_ne], hpt_mono⟩
    have hPn : P.n = M := rfl
    have hharmonic : (K : ℝ) / 2 ≤ ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
      have hblock : ∀ r : ℕ, (1 : ℝ) / 2 ≤
          ∑ m ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ), (1 : ℝ) / ((m : ℝ) + 1) := fun r ↦ by
        have hlen : (Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ)).card = 2 ^ r := by
          rw [Nat.card_Ico, Nat.pow_succ]; omega
        calc
          (1 : ℝ) / 2 = (2 ^ r : ℝ) * (1 / (2 ^ (r + 1) : ℝ)) := by
            rw [pow_succ]; field_simp
          _ = ∑ _m ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ), (1 / (2 ^ (r + 1) : ℝ)) := by
            rw [Finset.sum_const, hlen, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ ∑ m ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ), (1 : ℝ) / ((m : ℝ) + 1) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_hi : ((m : ℝ) + 1) ≤ (2 ^ (r + 1) : ℝ) := by
              exact_mod_cast (Finset.mem_Ico.mp hm).2
            exact one_div_le_one_div_of_le (by positivity) hm_hi
      have hsum_blocks : ∑ r ∈ Finset.range K, (1 : ℝ) / 2 ≤
          ∑ r ∈ Finset.range K,
            ∑ m ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ), (1 : ℝ) / ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun r _ ↦ hblock r
      have hchain : ∀ R : ℕ,
          ∑ r ∈ Finset.range R,
            ∑ m ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ), (1 : ℝ) / ((m : ℝ) + 1) =
            ∑ m ∈ Finset.Ico (1 : ℕ) (2 ^ R : ℕ), (1 : ℝ) / ((m : ℝ) + 1) := fun R ↦ by
        induction R with
        | zero => simp
        | succ R ih =>
          rw [Finset.sum_range_succ, ih,
            Finset.sum_Ico_consecutive (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1))
              (Nat.one_le_two_pow) (Nat.pow_le_pow_right (by decide) (Nat.le_succ R))]
      rw [hchain K, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hN_def] at hsum_blocks
      have hsub_range : ∑ m ∈ Finset.Ico (1 : ℕ) N, (1 : ℝ) / ((m : ℝ) + 1) ≤
          ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
          (fun _ _ _ ↦ by positivity)
      linarith
    have hval_pt : ∀ j, 0 < j → j < M →
        volterraCoord (pt j) =
          ((-1 : ℝ) ^ (M - j) / (((M - j : ℕ) + (1 / 2 : ℝ)) * Real.pi) : ℂ) := by
      intro j hj0 hjM
      have hne0 : pt j ≠ 0 := (hpt_pos j hj0 hjM).ne'
      have hpos : 0 < ((M - j : ℕ) + (1 / 2 : ℝ)) * Real.pi := by positivity
      have hsq : (pt j) ^ 2 = 1 / (((M - j : ℕ) + (1 / 2 : ℝ)) * Real.pi) := by
        simp only [pt, hj0.ne', ↓reduceIte, hjM.ne, div_pow, one_pow, Real.sq_sqrt hpos.le]
      have hinv : 1 / (pt j) ^ 2 = ((M - j : ℕ) + (1 / 2 : ℝ)) * Real.pi := by
        rw [hsq, one_div_one_div]
      have hsin : Real.sin (1 / (pt j) ^ 2) = (-1 : ℝ) ^ (M - j) := by
        rw [hinv, add_mul, add_comm, Real.sin_add_nat_mul_pi,
          show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
      simp only [volterraCoord, hne0, ↓reduceIte]
      rw [hsq, one_div_one_div, ← hinv, hsin, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, one_div_mul_eq_div, hinv]
      push_cast
      ring
    have hK_gt : C < (K : ℝ) / (8 * Real.pi) := by
      have hpi : Real.pi ≤ 4 := Real.pi_le_four
      have hfloor : max C 0 < (Nat.floor (max C 0) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hK_eq : (K : ℝ) = 64 * ((Nat.floor (max C 0) : ℝ) + 1) + 4 := by
        rw [hK_def]; push_cast; ring
      have hC_le : C ≤ max C 0 := le_max_left _ _
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, le_max_right C 0]
    clear hK_def
    let term : ℕ → ℝ := fun m ↦
      if hm : m < N then
        ‖volterraCoord (P.pts ⟨2 * (N - 1 - m) + 2, by omega⟩) -
          volterraCoord (P.pts ⟨2 * (N - 1 - m) + 1, by omega⟩)‖
      else 0
    have hvar_ge : (K : ℝ) / (8 * Real.pi) ≤ realPartVar volterraCoord P := by
      rw [realPartVar_def]
      have hsub_sum : ∑ m ∈ Finset.range N, term m ≤
          ∑ k : Fin P.n, ‖volterraCoord (P.pts k.succ) - volterraCoord (P.pts k.castSucc)‖ := by
        let fIdx : {m // m ∈ Finset.range N} → Fin P.n := fun m ↦
          ⟨2 * (N - 1 - m.1) + 1, by have := Finset.mem_range.mp m.2; omega⟩
        have hinj : Set.InjOn fIdx Set.univ := fun m₁ _ m₂ _ h ↦ by
          have hm₁ := Finset.mem_range.mp m₁.2
          have hm₂ := Finset.mem_range.mp m₂.2
          have := congrArg Fin.val h; dsimp [fIdx] at this; exact Subtype.ext (by omega)
        calc
          ∑ m ∈ Finset.range N, term m = ∑ m ∈ (Finset.range N).attach, term m.1 :=
            (Finset.sum_attach _ _).symm
          _ = ∑ m ∈ (Finset.range N).attach,
                ‖volterraCoord (P.pts (fIdx m).succ) -
                  volterraCoord (P.pts (fIdx m).castSucc)‖ := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hm : m.1 < N := Finset.mem_range.mp m.2
            simp only [term, hm, ↓reduceDIte]; rfl
          _ = ∑ k ∈ (Finset.range N).attach.image fIdx,
                ‖volterraCoord (P.pts k.succ) - volterraCoord (P.pts k.castSucc)‖ := by
            rw [Finset.sum_image (fun a _ b _ h ↦ hinj trivial trivial h)]
          _ ≤ ∑ k : Fin P.n, ‖volterraCoord (P.pts k.succ) - volterraCoord (P.pts k.castSucc)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ norm_nonneg _)
      have hterm_ge : ∀ m ∈ Finset.range N,
          (1 / (4 * Real.pi)) * ((1 : ℝ) / ((m : ℝ) + 1)) ≤ term m := by
        intro m hm
        have hmN : m < N := Finset.mem_range.mp hm
        simp only [term, hmN, ↓reduceDIte]
        set j₁ : ℕ := 2 * (N - 1 - m) + 1
        set j₂ : ℕ := 2 * (N - 1 - m) + 2
        have h1_pos : 0 < j₁ := by omega
        have h1_lt : j₁ < M := by omega
        have h2_pos : 0 < j₂ := by omega
        have h2_lt : j₂ < M := by omega
        have hv1 := hval_pt j₁ h1_pos h1_lt
        have hv2 := hval_pt j₂ h2_pos h2_lt
        have hpar1 : M - j₁ = 2 * (m + 1) := by omega
        have hpar2 : M - j₂ = 2 * m + 1 := by omega
        have hp1 : ((-1 : ℂ) ^ (M - j₁)) = 1 := by
          rw [hpar1, pow_mul]; norm_num
        have hp2 : ((-1 : ℂ) ^ (M - j₂)) = -1 := by
          rw [hpar2, pow_add, pow_mul]; norm_num
        have heq_pts1 : P.pts ⟨j₁, by omega⟩ = pt j₁ := rfl
        have heq_pts2 : P.pts ⟨j₂, by omega⟩ = pt j₂ := rfl
        rw [heq_pts1, heq_pts2, hv1, hv2]
        simp only [Complex.ofReal_neg, Complex.ofReal_one, hp1, hp2]
        have hd1 : 0 < ((M - j₁ : ℕ) + (1 / 2 : ℝ)) * Real.pi := by positivity
        have hd2 : 0 < ((M - j₂ : ℕ) + (1 / 2 : ℝ)) * Real.pi := by positivity
        have hdiff_eq : (-1 : ℂ) / (((M - j₂ : ℕ) + (1 / 2 : ℝ)) * Real.pi : ℂ) -
            (1 : ℂ) / (((M - j₁ : ℕ) + (1 / 2 : ℝ)) * Real.pi : ℂ) =
            -((1 / (((M - j₂ : ℕ) + (1 / 2 : ℝ)) * Real.pi) +
               1 / (((M - j₁ : ℕ) + (1 / 2 : ℝ)) * Real.pi) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hdiff_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (add_pos (one_div_pos.mpr hd2) (one_div_pos.mpr hd1))]
        have hdenom_le : ((M - j₁ : ℕ) + (1 / 2 : ℝ)) * Real.pi ≤
            4 * Real.pi * ((m : ℝ) + 1) := by
          have hm_eq : ((M - j₁ : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) := by
            exact_mod_cast hpar1
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ m by positivity]
          nlinarith [Real.pi_pos]
        calc
          (1 / (4 * Real.pi)) * ((1 : ℝ) / ((m : ℝ) + 1)) =
              1 / (4 * Real.pi * ((m : ℝ) + 1)) := by field_simp
          _ ≤ 1 / (((M - j₁ : ℕ) + (1 / 2 : ℝ)) * Real.pi) :=
              one_div_le_one_div_of_le hd1 hdenom_le
          _ ≤ 1 / (((M - j₂ : ℕ) + (1 / 2 : ℝ)) * Real.pi) +
              1 / (((M - j₁ : ℕ) + (1 / 2 : ℝ)) * Real.pi) := by
              linarith [one_div_pos.mpr hd2]
      calc
        (K : ℝ) / (8 * Real.pi) = (1 / (4 * Real.pi)) * ((K : ℝ) / 2) := by ring
        _ ≤ (1 / (4 * Real.pi)) * ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hharmonic (by positivity)
        _ = ∑ m ∈ Finset.range N, (1 / (4 * Real.pi)) * ((1 : ℝ) / ((m : ℝ) + 1)) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ m ∈ Finset.range N, term m := Finset.sum_le_sum hterm_ge
        _ ≤ realPartVar volterraCoord P := hsub_sum
    have hC_ge : realPartVar volterraCoord P ≤ C := hC (Set.mem_range_self P)
    linarith

/-- Helper: a piecewise `C¹` function on `[a, b]` (`a < b`) is `DifferentiableWithinAt` on `[a, b]`
outside a finite set containing the breakpoints and endpoints. -/
theorem derivWithin_eq_deriv_off_finset {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) :
    ∃ S : Finset ℝ, ∀ t ∈ Set.Icc a b, t ∉ S →
      DifferentiableWithinAt ℝ γ (Set.Icc a b) t := by
  obtain ⟨p, hp⟩ := hγ.exists_finset_differentiableAt
  refine ⟨insert a (insert b p), fun t ht htS ↦ ?_⟩
  simp only [Finset.mem_insert, not_or] at htS
  have ht_oo : t ∈ Set.Ioo (min a b) (max a b) := by
    rw [min_eq_left hab.le, max_eq_right hab.le]
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm htS.1), lt_of_le_of_ne ht.2 htS.2.1⟩
  exact (hp t ⟨ht_oo, htS.2.2⟩).differentiableWithinAt

/-- Helper: a piecewise `C¹` function on `[a, b]` (`a < b`) is `DifferentiableWithinAt` on `[a, b]`
at the left endpoint `a`. -/
theorem differentiableWithinAt_left_of_isPiecewiseC1On {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) :
    DifferentiableWithinAt ℝ γ (Set.Icc a b) a := by
  obtain ⟨p, hp_sub, hC1⟩ := hγ.exists_breakpoints
  have hstep : ∃ b₁, a < b₁ ∧ b₁ ≤ b ∧ Disjoint (↑p : Set ℝ) (Set.Ioo a b₁) := by
    by_cases hp_ne : p.Nonempty
    · refine ⟨p.min' hp_ne, ?_, ?_, ?_⟩
      · have hm := hp_sub (p.min'_mem hp_ne)
        rw [min_eq_left hab.le] at hm
        exact hm.1
      · have hm := hp_sub (p.min'_mem hp_ne)
        rw [max_eq_right hab.le] at hm
        exact hm.2.le
      · rw [Set.disjoint_left]
        intro x hxp hxoo
        exact not_lt_of_ge (Finset.min'_le p x (Finset.mem_coe.mp hxp)) hxoo.2
    · rw [Finset.not_nonempty_iff_eq_empty] at hp_ne
      exact ⟨b, hab, le_rfl, by simp [hp_ne]⟩
  obtain ⟨b₁, hb1_gt, hb1_le, hdisj⟩ := hstep
  have hsub_uIcc : Set.Icc a b₁ ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab.le]
    exact Set.Icc_subset_Icc_right hb1_le
  have hc1_0 := hC1 a b₁ hsub_uIcc hdisj
  have hd_sub := hc1_0.differentiableOn one_ne_zero a ⟨le_rfl, hb1_gt.le⟩
  have hnhds : Set.Icc a b₁ ∈ nhdsWithin a (Set.Icc a b) := by
    rw [nhdsWithin_Icc_eq_nhdsGE hab]
    exact Icc_mem_nhdsGE hb1_gt
  exact hd_sub.mono_of_mem_nhdsWithin hnhds

/-- Every piecewise `𝔻`-smooth product-type path on a nondegenerate `[α, β]_𝔻` is of `𝔻`-bounded
variation. -/
theorem isDBoundedVariation_of_isPiecewiseDSmoothOn {Γ : Hyperbolic → Bicomplex}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hprod : IsProductTypeHypFunOn Γ (dIcc α β)) (hΓ : IsPiecewiseDSmoothOn Γ α β) :
    IsDBoundedVariation Γ α β := by
  rcases hprod with ⟨γ₁, γ₂, hΓ_eq⟩
  have hpw_mk : IsPiecewiseDSmoothOn (mkProductHypFun γ₁ γ₂) α β := by
    rcases hΓ with ⟨P, hP⟩
    refine ⟨P, fun k ↦ ?_⟩
    have hsub_dIcc : dIcc (P.pts k.castSucc) (P.pts k.succ) ⊆ dIcc α β :=
      Set.Icc_subset_Icc (P.pts_mem_dIcc k.castSucc).1 (P.pts_mem_dIcc k.succ).2
    have hsub_αβ : IsNondegenerateDInterval (P.pts k.castSucc) (P.pts k.succ) :=
      (isNondegenerateDInterval_iff _ _).mpr
        ⟨P.strictMono_coord₁ Fin.castSucc_lt_succ, P.strictMono_coord₂ Fin.castSucc_lt_succ⟩
    rcases hP k with ⟨hdiff, hcont⟩
    have hcongr_diff : ∀ τ ∈ dIcc (P.pts k.castSucc) (P.pts k.succ),
        dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc (P.pts k.castSucc) (P.pts k.succ)) τ =
          dDerivWithin Γ (dIcc (P.pts k.castSucc) (P.pts k.succ)) τ := fun τ hτ ↦ by
      obtain ⟨L, hL⟩ := hdiff τ hτ
      have hL' : HasDDerivWithinAt (mkProductHypFun γ₁ γ₂) L
          (dIcc (P.pts k.castSucc) (P.pts k.succ)) τ := by
        intro ε hε
        obtain ⟨δ, hδ, H⟩ := hL ε hε
        refine ⟨δ, hδ, fun h hh_mem hh0 hhd ↦ ?_⟩
        rw [← hΓ_eq (hsub_dIcc hh_mem), ← hΓ_eq (hsub_dIcc hτ)]
        exact H h hh_mem hh0 hhd
      rw [hL'.dDerivWithin_eq hsub_αβ hτ, hL.dDerivWithin_eq hsub_αβ hτ]
    refine ⟨fun τ hτ ↦ ?_, ?_⟩
    · obtain ⟨L, hL⟩ := hdiff τ hτ
      refine ⟨L, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, H⟩ := hL ε hε
      refine ⟨δ, hδ, fun h hh_mem hh0 hhd ↦ ?_⟩
      rw [← hΓ_eq (hsub_dIcc hh_mem), ← hΓ_eq (hsub_dIcc hτ)]
      exact H h hh_mem hh0 hhd
    · rw [isDContinuousHypOn_iff_continuousOn] at hcont ⊢
      exact hcont.congr hcongr_diff
  obtain ⟨hc₁, hc₂⟩ := (isPiecewiseDSmoothOn_mkProductHypFun_iff hαβ).mp hpw_mk
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  have hbv_mk : IsDBoundedVariation (mkProductHypFun γ₁ γ₂) α β :=
    (isDBoundedVariation_iff_components γ₁ γ₂ hαβ).mpr
      ⟨isPiecewiseC1On_boundedVariationOn hlt.1.le hc₁,
        isPiecewiseC1On_boundedVariationOn hlt.2.le hc₂⟩
  rcases hbv_mk with ⟨M, hM0, hM⟩
  refine ⟨M, hM0, fun P ↦ ?_⟩
  have hpart_eq : dPartVar Γ P = dPartVar (mkProductHypFun γ₁ γ₂) P := by
    rw [dPartVar_def, dPartVar_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hΓ_eq (P.pts_mem_dIcc k.succ), hΓ_eq (P.pts_mem_dIcc k.castSucc)]
  rw [hpart_eq]
  exact hM P

/-- For a piecewise `𝔻`-smooth product-type path on nondegenerate `[α, β]_𝔻`,
`V(Γ) = ∫_{[α, β]_𝔻} |Γ'(τ)|_𝔻 dτ`. -/
theorem dTotalVariation_eq_hypIntervalIntegral_dModulus_dDeriv {γ₁ γ₂ : ℝ → ℂ}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsPiecewiseDSmoothOn (mkProductHypFun γ₁ γ₂) α β) :
    hypToBicomplex (dTotalVariation (mkProductHypFun γ₁ γ₂) α β) =
      hypIntervalIntegral
        (fun τ ↦ hypToBicomplex (dModulus (dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β) τ)))
        α β := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  obtain ⟨hc₁, hc₂⟩ := (isPiecewiseDSmoothOn_mkProductHypFun_iff hαβ).mp hΓ
  let s₁ := Set.Icc (hypCoord₁ α) (hypCoord₁ β)
  let s₂ := Set.Icc (hypCoord₂ α) (hypCoord₂ β)
  have hd₁_α := differentiableWithinAt_left_of_isPiecewiseC1On hlt.1 hc₁
  have hd₂_α := differentiableWithinAt_left_of_isPiecewiseC1On hlt.2 hc₂
  rw [dTotalVariation_eq_components γ₁ γ₂ hαβ
      (isPiecewiseC1On_boundedVariationOn hlt.1.le hc₁)
      (isPiecewiseC1On_boundedVariationOn hlt.2.le hc₂),
    isPiecewiseC1On_toReal_eVariationOn_eq_integral_norm_deriv hlt.1.le hc₁,
    isPiecewiseC1On_toReal_eVariationOn_eq_integral_norm_deriv hlt.2.le hc₂,
    hypIntervalIntegral]
  apply ext_bcCoord
  · simp only [bcCoord₁_hypToBicomplex, hypCoord₁_smul_dE₁_add_smul_dE₂,
      bcCoord₁_smul_bcE₁_add_smul_bcE₂, ← intervalIntegral.integral_ofReal]
    obtain ⟨S₁, hS₁⟩ := derivWithin_eq_deriv_off_finset hlt.1 hc₁
    have hae₁ : ∀ᵐ t ∂volume, t ∈ Set.uIoc (hypCoord₁ α) (hypCoord₁ β) →
        ((‖deriv γ₁ t‖ : ℝ) : ℂ) = bcCoord₁ (hypToBicomplex (dModulus
          (dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β) (t • dE₁ + hypCoord₂ α • dE₂)))) := by
      have hnull : volume ((insert (hypCoord₁ β) S₁ : Finset ℝ) : Set ℝ) = 0 :=
        (insert (hypCoord₁ β) S₁).finite_toSet.measure_zero volume
      have hcompl : ((insert (hypCoord₁ β) S₁ : Finset ℝ) : Set ℝ)ᶜ ∈ ae volume :=
        compl_mem_ae_iff.mpr hnull
      filter_upwards [hcompl] with t htS ht_mem
      simp only [Set.mem_compl_iff, Finset.coe_insert, Set.mem_insert_iff, not_or] at htS
      rw [Set.uIoc_of_le hlt.1.le] at ht_mem
      have ht_icc : t ∈ s₁ := ⟨ht_mem.1.le, ht_mem.2⟩
      have ht_oo : t ∈ Set.Ioo (hypCoord₁ α) (hypCoord₁ β) :=
        ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 htS.1⟩
      let τ := t • dE₁ + hypCoord₂ α • dE₂
      have hτ : τ ∈ dIcc α β := by simp [τ, ht_icc.1, ht_icc.2, hlt.2.le]
      have hw : HasDDerivWithinAt (mkProductHypFun γ₁ γ₂)
          (derivWithin γ₁ s₁ t • bcE₁ + derivWithin γ₂ s₂ (hypCoord₂ α) • bcE₂)
          (dIcc α β) τ := by
        rw [hasDDerivWithinAt_dIcc_mkProductHypFun_iff hαβ hτ]
        simp only [τ, hypCoord₁_smul_dE₁_add_smul_dE₂, hypCoord₂_smul_dE₁_add_smul_dE₂,
          bcCoord₁_smul_bcE₁_add_smul_bcE₂, bcCoord₂_smul_bcE₁_add_smul_bcE₂]
        exact ⟨(hS₁ t ht_icc htS.2).hasDerivWithinAt, hd₂_α.hasDerivWithinAt⟩
      change ((‖deriv γ₁ t‖ : ℝ) : ℂ) = bcCoord₁ (hypToBicomplex
        (dModulus (dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β) τ)))
      rw [hw.dDerivWithin_eq hαβ hτ, derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)]
      simp
    simp only [bcCoord₁_hypToBicomplex] at hae₁
    exact intervalIntegral.integral_congr_ae hae₁
  · simp only [bcCoord₂_hypToBicomplex, hypCoord₂_smul_dE₁_add_smul_dE₂,
      bcCoord₂_smul_bcE₁_add_smul_bcE₂, ← intervalIntegral.integral_ofReal]
    obtain ⟨S₂, hS₂⟩ := derivWithin_eq_deriv_off_finset hlt.2 hc₂
    have hae₂ : ∀ᵐ s ∂volume, s ∈ Set.uIoc (hypCoord₂ α) (hypCoord₂ β) →
        ((‖deriv γ₂ s‖ : ℝ) : ℂ) = bcCoord₂ (hypToBicomplex (dModulus
          (dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β) (hypCoord₁ α • dE₁ + s • dE₂)))) := by
      have hnull : volume ((insert (hypCoord₂ β) S₂ : Finset ℝ) : Set ℝ) = 0 :=
        (insert (hypCoord₂ β) S₂).finite_toSet.measure_zero volume
      have hcompl : ((insert (hypCoord₂ β) S₂ : Finset ℝ) : Set ℝ)ᶜ ∈ ae volume :=
        compl_mem_ae_iff.mpr hnull
      filter_upwards [hcompl] with s hsS hs_mem
      simp only [Set.mem_compl_iff, Finset.coe_insert, Set.mem_insert_iff, not_or] at hsS
      rw [Set.uIoc_of_le hlt.2.le] at hs_mem
      have hs_icc : s ∈ s₂ := ⟨hs_mem.1.le, hs_mem.2⟩
      have hs_oo : s ∈ Set.Ioo (hypCoord₂ α) (hypCoord₂ β) :=
        ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hsS.1⟩
      let τ := hypCoord₁ α • dE₁ + s • dE₂
      have hτ : τ ∈ dIcc α β := by simp [τ, hs_icc.1, hs_icc.2, hlt.1.le]
      have hw : HasDDerivWithinAt (mkProductHypFun γ₁ γ₂)
          (derivWithin γ₁ s₁ (hypCoord₁ α) • bcE₁ + derivWithin γ₂ s₂ s • bcE₂)
          (dIcc α β) τ := by
        rw [hasDDerivWithinAt_dIcc_mkProductHypFun_iff hαβ hτ]
        simp only [τ, hypCoord₁_smul_dE₁_add_smul_dE₂, hypCoord₂_smul_dE₁_add_smul_dE₂,
          bcCoord₁_smul_bcE₁_add_smul_bcE₂, bcCoord₂_smul_bcE₁_add_smul_bcE₂]
        exact ⟨hd₁_α.hasDerivWithinAt, (hS₂ s hs_icc hsS.2).hasDerivWithinAt⟩
      change ((‖deriv γ₂ s‖ : ℝ) : ℂ) = bcCoord₂ (hypToBicomplex
        (dModulus (dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β) τ)))
      rw [hw.dDerivWithin_eq hαβ hτ, derivWithin_of_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2)]
      simp
    simp only [bcCoord₂_hypToBicomplex] at hae₂
    exact intervalIntegral.integral_congr_ae hae₂

/-! ### Bicomplex differentiation on `\mathbb{BC}` (Definition 17) -/

private lemma inv_bc_coords {h : Bicomplex} (hh : h ∉ bcZeroDivisorsZero) :
    bcCoord₁ h⁻¹ = (bcCoord₁ h)⁻¹ ∧ bcCoord₂ h⁻¹ = (bcCoord₂ h)⁻¹ := by
  rw [mem_bcZeroDivisorsZero_iff_coords, not_or] at hh
  have hnorm_eq : QuadraticAlgebra.norm h = bcCoord₁ h * bcCoord₂ h := by
    rw [QuadraticAlgebra.norm_def, bcCoord₁_def, bcCoord₂_def]; ring_nf; simp [Complex.I_sq]
  have hs1 : bcCoord₁ (star h) = bcCoord₂ h := by
    simp [bcCoord₁_def, bcCoord₂_def, sub_eq_add_neg]
  have hs2 : bcCoord₂ (star h) = bcCoord₁ h := by
    simp [bcCoord₁_def, bcCoord₂_def, sub_eq_add_neg]
  rw [QuadraticAlgebra.inv_def]
  exact ⟨by simp only [bcCoord₁_smul, hnorm_eq, hs1]; field_simp [hh.1, hh.2],
    by simp only [bcCoord₂_smul, hnorm_eq, hs2]; field_simp [hh.1, hh.2]⟩

private lemma dModulus_lt_of_norm_lt {h : Bicomplex} {δ : Hyperbolic}
    (h1 : ‖bcCoord₁ h‖ < hypCoord₁ δ) (h2 : ‖bcCoord₂ h‖ < hypCoord₂ δ) :
    dModulus h < δ := by
  rw [lt_iff_le_and_ne]
  refine ⟨(le_iff_hypCoord _ _).mpr ⟨by simpa using h1.le, by simpa using h2.le⟩, fun heq ↦ ?_⟩
  have hc := congrArg hypCoord₁ heq; simp only [hypCoord₁_dModulus] at hc; linarith

/-- Bicomplex differentiability at `x \in \mathbb{BC}`:
`lim_{h \to 0, h \notin \mathfrak{O}_0} (F(x + h) - F(x)) / h = L` in `\mathbb{BC}`
with hyperbolic-modulus neighborhoods `\varepsilon, \delta \in \mathbb{D}^+ \setminus \mathbb{O}_0`.
-/
def HasBCDerivAt (F : Bicomplex → Bicomplex) (L x : Bicomplex) : Prop :=
  ∀ ε ∈ dStrongPos, ∃ δ ∈ dStrongPos, ∀ h : Bicomplex,
    h ∉ bcZeroDivisorsZero → dModulus h < δ →
      dModulus ((F (x + h) - F x) * h⁻¹ - L) < ε

/-- Uniqueness of the bicomplex derivative `HasBCDerivAt`. -/
theorem HasBCDerivAt.unique {F : Bicomplex → Bicomplex} {L₁ L₂ x : Bicomplex}
    (h₁ : HasBCDerivAt F L₁ x) (h₂ : HasBCDerivAt F L₂ x) : L₁ = L₂ := by
  have hcoord : ∀ ε₁ > 0, ∀ ε₂ > 0,
      ‖bcCoord₁ L₁ - bcCoord₁ L₂‖ ≤ 2 * ε₁ ∧ ‖bcCoord₂ L₁ - bcCoord₂ L₂‖ ≤ 2 * ε₂ := by
    intro ε₁ hε₁ ε₂ hε₂
    obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ (ε₁ • dE₁ + ε₂ • dE₂) (by simp [mem_dStrongPos_iff, hε₁, hε₂])
    obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ (ε₁ • dE₁ + ε₂ • dE₂) (by simp [mem_dStrongPos_iff, hε₁, hε₂])
    rw [mem_dStrongPos_iff] at hδ₁ hδ₂
    let m₁ := min (hypCoord₁ δ₁) (hypCoord₁ δ₂) / 2
    let m₂ := min (hypCoord₂ δ₁) (hypCoord₂ δ₂) / 2
    have hm₁ : 0 < m₁ := half_pos (lt_min hδ₁.1 hδ₂.1)
    have hm₂ : 0 < m₂ := half_pos (lt_min hδ₁.2 hδ₂.2)
    let h_bc : Bicomplex := (m₁ : ℂ) • bcE₁ + (m₂ : ℂ) • bcE₂
    have hh0 : h_bc ∉ bcZeroDivisorsZero := by
      rw [mem_bcZeroDivisorsZero_iff_coords]
      simp [h_bc, hm₁.ne', hm₂.ne']
    have hc₁ : ‖bcCoord₁ h_bc‖ = m₁ := by
      simp [h_bc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm₁]
    have hc₂ : ‖bcCoord₂ h_bc‖ = m₂ := by
      simp [h_bc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm₂]
    have hh_δ₁ : dModulus h_bc < δ₁ := dModulus_lt_of_norm_lt
      (by rw [hc₁]; dsimp only [m₁]
          linarith [min_le_left (hypCoord₁ δ₁) (hypCoord₁ δ₂), lt_min hδ₁.1 hδ₂.1])
      (by rw [hc₂]; dsimp only [m₂]
          linarith [min_le_left (hypCoord₂ δ₁) (hypCoord₂ δ₂), lt_min hδ₁.2 hδ₂.2])
    have hh_δ₂ : dModulus h_bc < δ₂ := dModulus_lt_of_norm_lt
      (by rw [hc₁]; dsimp only [m₁]
          linarith [min_le_right (hypCoord₁ δ₁) (hypCoord₁ δ₂), lt_min hδ₁.1 hδ₂.1])
      (by rw [hc₂]; dsimp only [m₂]
          linarith [min_le_right (hypCoord₂ δ₁) (hypCoord₂ δ₂), lt_min hδ₁.2 hδ₂.2])
    have b₁ := (le_iff_hypCoord _ _).mp (H₁ h_bc hh0 hh_δ₁).le
    have b₂ := (le_iff_hypCoord _ _).mp (H₂ h_bc hh0 hh_δ₂).le
    simp only [hypCoord₁_dModulus, hypCoord₂_dModulus, hypCoord₁_smul_dE₁_add_smul_dE₂,
      hypCoord₂_smul_dE₁_add_smul_dE₂, bcCoord₁_sub, bcCoord₂_sub] at b₁ b₂
    refine ⟨?_, ?_⟩
    · have ht := norm_sub_le (bcCoord₁ ((F (x + h_bc) - F x) * h_bc⁻¹) - bcCoord₁ L₂)
        (bcCoord₁ ((F (x + h_bc) - F x) * h_bc⁻¹) - bcCoord₁ L₁)
      have heq : (bcCoord₁ ((F (x + h_bc) - F x) * h_bc⁻¹) - bcCoord₁ L₂) -
          (bcCoord₁ ((F (x + h_bc) - F x) * h_bc⁻¹) - bcCoord₁ L₁) =
          bcCoord₁ L₁ - bcCoord₁ L₂ := by ring
      rw [heq] at ht; linarith [b₁.1, b₂.1, ht]
    · have ht := norm_sub_le (bcCoord₂ ((F (x + h_bc) - F x) * h_bc⁻¹) - bcCoord₂ L₂)
        (bcCoord₂ ((F (x + h_bc) - F x) * h_bc⁻¹) - bcCoord₂ L₁)
      have heq : (bcCoord₂ ((F (x + h_bc) - F x) * h_bc⁻¹) - bcCoord₂ L₂) -
          (bcCoord₂ ((F (x + h_bc) - F x) * h_bc⁻¹) - bcCoord₂ L₁) =
          bcCoord₂ L₁ - bcCoord₂ L₂ := by ring
      rw [heq] at ht; linarith [b₁.2, b₂.2, ht]
  apply ext_bcCoord
  · by_contra hne
    have hp : 0 < ‖bcCoord₁ L₁ - bcCoord₁ L₂‖ / 4 :=
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    linarith [(hcoord _ hp _ one_pos).1]
  · by_contra hne
    have hp : 0 < ‖bcCoord₂ L₁ - bcCoord₂ L₂‖ / 4 :=
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    linarith [(hcoord _ one_pos _ hp).2]

/-- Locality of `HasBCDerivAt` on a `𝔻`-open set `G`. -/
theorem hasBCDerivAt_congr_of_isDOpen {F F' : Bicomplex → Bicomplex} {G : Set Bicomplex}
    {L x : Bicomplex} (hG : IsDOpen G) (hx : x ∈ G) (hEq : Set.EqOn F F' G) :
    HasBCDerivAt F L x ↔ HasBCDerivAt F' L x := by
  suffices h : ∀ (A B : Bicomplex → Bicomplex), Set.EqOn A B G →
      HasBCDerivAt A L x → HasBCDerivAt B L x from ⟨h F F' hEq, h F' F hEq.symm⟩
  intro A B hAB hA ε hε
  obtain ⟨r, hr, hball⟩ := hG x hx
  obtain ⟨δ, hδ, H⟩ := hA ε hε
  rw [mem_dStrongPos_iff] at hr hδ
  refine ⟨(min (hypCoord₁ r) (hypCoord₁ δ) / 2) • dE₁ +
      (min (hypCoord₂ r) (hypCoord₂ δ) / 2) • dE₂,
    by simp [mem_dStrongPos_iff, half_pos (lt_min hr.1 hδ.1), half_pos (lt_min hr.2 hδ.2)],
    fun h hh0 hhd ↦ ?_⟩
  have hhd_le := (le_iff_hypCoord _ _).mp hhd.le
  simp only [hypCoord₁_dModulus, hypCoord₂_dModulus, hypCoord₁_smul_dE₁_add_smul_dE₂,
    hypCoord₂_smul_dE₁_add_smul_dE₂] at hhd_le
  have hr₁ : ‖bcCoord₁ h‖ < hypCoord₁ r := by
    linarith [hhd_le.1, min_le_left (hypCoord₁ r) (hypCoord₁ δ), half_pos (lt_min hr.1 hδ.1)]
  have hr₂ : ‖bcCoord₂ h‖ < hypCoord₂ r := by
    linarith [hhd_le.2, min_le_left (hypCoord₂ r) (hypCoord₂ δ), half_pos (lt_min hr.2 hδ.2)]
  have hd₁ : ‖bcCoord₁ h‖ < hypCoord₁ δ := by
    linarith [hhd_le.1, min_le_right (hypCoord₁ r) (hypCoord₁ δ), half_pos (lt_min hr.1 hδ.1)]
  have hd₂ : ‖bcCoord₂ h‖ < hypCoord₂ δ := by
    linarith [hhd_le.2, min_le_right (hypCoord₂ r) (hypCoord₂ δ), half_pos (lt_min hr.2 hδ.2)]
  have hdd : dDist (x + h) x = dModulus h := by apply ext_hypCoord <;> simp [dist_eq_norm]
  have hxh_mem : x + h ∈ G := hball (x + h) (hdd ▸ dModulus_lt_of_norm_lt hr₁ hr₂)
  rw [← hAB hxh_mem, ← hAB hx]
  exact H h hh0 (dModulus_lt_of_norm_lt hd₁ hd₂)

/-- Componentwise characterization of bicomplex differentiability for product-type functions
`mkProductBCFun F₁ F₂`. -/
theorem hasBCDerivAt_mkProductBCFun_iff {F₁ F₂ : ℂ → ℂ} {L x : Bicomplex} :
    HasBCDerivAt (mkProductBCFun F₁ F₂) L x ↔
      HasDerivAt F₁ (bcCoord₁ L) (bcCoord₁ x) ∧
        HasDerivAt F₂ (bcCoord₂ L) (bcCoord₂ x) := by
  rw [hasDerivAt_iff_tendsto, hasDerivAt_iff_tendsto,
    Metric.tendsto_nhds_nhds, Metric.tendsto_nhds_nhds]
  constructor
  · intro h
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨δ, hδ, H⟩ := h ((r / 2) • dE₁ + (r / 2) • dE₂) (by simp [half_pos hr])
      rw [mem_dStrongPos_iff] at hδ
      refine ⟨min (hypCoord₁ δ) (hypCoord₂ δ), lt_min hδ.1 hδ.2, fun z hzd ↦ ?_⟩
      by_cases hz0 : z = bcCoord₁ x
      · subst hz0; simp [hr]
      let h₂ : ℂ := ((min (hypCoord₁ δ) (hypCoord₂ δ) / 2 : ℝ) : ℂ)
      have hh₂_ne : h₂ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos (lt_min hδ.1 hδ.2)).ne'
      let h_bc : Bicomplex := (z - bcCoord₁ x) • bcE₁ + h₂ • bcE₂
      have hh0 : h_bc ∉ bcZeroDivisorsZero := by
        rw [mem_bcZeroDivisorsZero_iff_coords]
        simp [h_bc, sub_ne_zero.mpr hz0, hh₂_ne]
      have hhd : dModulus h_bc < δ := dModulus_lt_of_norm_lt
        (by rw [Complex.dist_eq] at hzd; simp only [h_bc, bcCoord₁_add, bcCoord₁_smul,
              bcCoord₁_bcE₁, bcCoord₁_bcE₂, mul_one, mul_zero, add_zero]
            exact lt_of_lt_of_le hzd (min_le_left _ _))
        (by simp only [h_bc, bcCoord₂_add, bcCoord₂_smul, bcCoord₂_bcE₁, bcCoord₂_bcE₂, mul_zero,
              mul_one, zero_add, h₂, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (half_pos (lt_min hδ.1 hδ.2))]
            linarith [min_le_right (hypCoord₁ δ) (hypCoord₂ δ), half_pos (lt_min hδ.1 hδ.2)])
      have hle := ((le_iff_hypCoord _ _).mp (H h_bc hh0 hhd).le).1
      rcases inv_bc_coords hh0 with ⟨hinv1, _⟩
      have hbc1 : bcCoord₁ h_bc = z - bcCoord₁ x := by simp [h_bc]
      simp only [hypCoord₁_dModulus, hypCoord₁_smul_dE₁_add_smul_dE₂, bcCoord₁_sub, bcCoord₁_mul,
        bcCoord₁_mkProductBCFun, bcCoord₁_add, hinv1, hbc1, add_sub_cancel] at hle
      have hdist_eq : dist (‖z - bcCoord₁ x‖⁻¹ *
          ‖F₁ z - F₁ (bcCoord₁ x) - (z - bcCoord₁ x) • bcCoord₁ L‖) 0 =
          ‖(F₁ z - F₁ (bcCoord₁ x)) * (z - bcCoord₁ x)⁻¹ - bcCoord₁ L‖ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (norm_nonneg _))]
        conv_lhs =>
          rw [← norm_inv, ← norm_mul, mul_sub, smul_eq_mul,
            inv_mul_cancel_left₀ (sub_ne_zero.mpr hz0), mul_comm (z - bcCoord₁ x)⁻¹]
      rw [hdist_eq]; linarith [hle, half_pos hr]
    · obtain ⟨δ, hδ, H⟩ := h ((r / 2) • dE₁ + (r / 2) • dE₂) (by simp [half_pos hr])
      rw [mem_dStrongPos_iff] at hδ
      refine ⟨min (hypCoord₁ δ) (hypCoord₂ δ), lt_min hδ.1 hδ.2, fun z hzd ↦ ?_⟩
      by_cases hz0 : z = bcCoord₂ x
      · subst hz0; simp [hr]
      let h₁ : ℂ := ((min (hypCoord₁ δ) (hypCoord₂ δ) / 2 : ℝ) : ℂ)
      have hh₁_ne : h₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos (lt_min hδ.1 hδ.2)).ne'
      let h_bc : Bicomplex := h₁ • bcE₁ + (z - bcCoord₂ x) • bcE₂
      have hh0 : h_bc ∉ bcZeroDivisorsZero := by
        rw [mem_bcZeroDivisorsZero_iff_coords]
        simp [h_bc, hh₁_ne, sub_ne_zero.mpr hz0]
      have hhd : dModulus h_bc < δ := dModulus_lt_of_norm_lt
        (by simp only [h_bc, bcCoord₁_add, bcCoord₁_smul, bcCoord₁_bcE₁, bcCoord₁_bcE₂, mul_one,
              mul_zero, add_zero, h₁, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (half_pos (lt_min hδ.1 hδ.2))]
            linarith [min_le_left (hypCoord₁ δ) (hypCoord₂ δ), half_pos (lt_min hδ.1 hδ.2)])
        (by rw [Complex.dist_eq] at hzd; simp only [h_bc, bcCoord₂_add, bcCoord₂_smul,
              bcCoord₂_bcE₁, bcCoord₂_bcE₂, mul_zero, mul_one, zero_add]
            exact lt_of_lt_of_le hzd (min_le_right _ _))
      have hle := ((le_iff_hypCoord _ _).mp (H h_bc hh0 hhd).le).2
      rcases inv_bc_coords hh0 with ⟨_, hinv2⟩
      have hbc2 : bcCoord₂ h_bc = z - bcCoord₂ x := by simp [h_bc]
      simp only [hypCoord₂_dModulus, hypCoord₂_smul_dE₁_add_smul_dE₂, bcCoord₂_sub, bcCoord₂_mul,
        bcCoord₂_mkProductBCFun, bcCoord₂_add, hinv2, hbc2, add_sub_cancel] at hle
      have hdist_eq : dist (‖z - bcCoord₂ x‖⁻¹ *
          ‖F₂ z - F₂ (bcCoord₂ x) - (z - bcCoord₂ x) • bcCoord₂ L‖) 0 =
          ‖(F₂ z - F₂ (bcCoord₂ x)) * (z - bcCoord₂ x)⁻¹ - bcCoord₂ L‖ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (norm_nonneg _))]
        conv_lhs =>
          rw [← norm_inv, ← norm_mul, mul_sub, smul_eq_mul,
            inv_mul_cancel_left₀ (sub_ne_zero.mpr hz0), mul_comm (z - bcCoord₂ x)⁻¹]
      rw [hdist_eq]; linarith [hle, half_pos hr]
  · intro ⟨h₁, h₂⟩ ε hε
    rw [mem_dStrongPos_iff] at hε
    obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ (hypCoord₁ ε / 2) (half_pos hε.1)
    obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ (hypCoord₂ ε / 2) (half_pos hε.2)
    refine ⟨(δ₁ / 2) • dE₁ + (δ₂ / 2) • dE₂,
      by simp [mem_dStrongPos_iff, half_pos hδ₁, half_pos hδ₂], fun h hh0 hhd ↦ ?_⟩
    have hh0' := hh0
    rw [mem_bcZeroDivisorsZero_iff_coords, not_or] at hh0'
    have hhd_le := (le_iff_hypCoord _ _).mp hhd.le
    simp only [hypCoord₁_dModulus, hypCoord₂_dModulus, hypCoord₁_smul_dE₁_add_smul_dE₂,
      hypCoord₂_smul_dE₁_add_smul_dE₂] at hhd_le
    have hd1 : dist (bcCoord₁ x + bcCoord₁ h) (bcCoord₁ x) < δ₁ := by
      rw [Complex.dist_eq, add_sub_cancel_left]; linarith [hhd_le.1]
    have hd2 : dist (bcCoord₂ x + bcCoord₂ h) (bcCoord₂ x) < δ₂ := by
      rw [Complex.dist_eq, add_sub_cancel_left]; linarith [hhd_le.2]
    have b₁ := H₁ hd1
    have b₂ := H₂ hd2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (norm_nonneg _)), add_sub_cancel_left] at b₁ b₂
    have hdist1 : ‖(F₁ (bcCoord₁ x + bcCoord₁ h) - F₁ (bcCoord₁ x)) * (bcCoord₁ h)⁻¹ -
        bcCoord₁ L‖ = ‖bcCoord₁ h‖⁻¹ *
        ‖F₁ (bcCoord₁ x + bcCoord₁ h) - F₁ (bcCoord₁ x) - bcCoord₁ h • bcCoord₁ L‖ := by
      conv_rhs =>
        rw [← norm_inv, ← norm_mul, mul_sub, smul_eq_mul, inv_mul_cancel_left₀ hh0'.1,
          mul_comm (bcCoord₁ h)⁻¹]
    have hdist2 : ‖(F₂ (bcCoord₂ x + bcCoord₂ h) - F₂ (bcCoord₂ x)) * (bcCoord₂ h)⁻¹ -
        bcCoord₂ L‖ = ‖bcCoord₂ h‖⁻¹ *
        ‖F₂ (bcCoord₂ x + bcCoord₂ h) - F₂ (bcCoord₂ x) - bcCoord₂ h • bcCoord₂ L‖ := by
      conv_rhs =>
        rw [← norm_inv, ← norm_mul, mul_sub, smul_eq_mul, inv_mul_cancel_left₀ hh0'.2,
          mul_comm (bcCoord₂ h)⁻¹]
    rcases inv_bc_coords hh0 with ⟨hinv1, hinv2⟩
    rw [lt_iff_le_and_ne]
    refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
    · simp only [hypCoord₁_dModulus, bcCoord₁_sub, bcCoord₁_mul, bcCoord₁_mkProductBCFun,
        bcCoord₁_add, hinv1]
      linarith [hdist1.symm ▸ b₁, hε.1]
    · simp only [hypCoord₂_dModulus, bcCoord₂_sub, bcCoord₂_mul, bcCoord₂_mkProductBCFun,
        bcCoord₂_add, hinv2]
      linarith [hdist2.symm ▸ b₂, hε.2]
    · have hc := congrArg hypCoord₁ heq
      simp only [hypCoord₁_dModulus, bcCoord₁_sub, bcCoord₁_mul, bcCoord₁_mkProductBCFun,
        bcCoord₁_add, hinv1] at hc
      linarith [hdist1.symm ▸ b₁, hε.1]

attribute [nolint defsWithUnderscore] HasDDerivWithinAt HasDDerivAt dDerivWithin dDeriv
  IsLiteralDSmoothOn IsDSmoothOn IsPiecewiseDSmoothOn hypIntervalIntegral HasBCDerivAt

end Papers.arxiv_2207_08354

end
