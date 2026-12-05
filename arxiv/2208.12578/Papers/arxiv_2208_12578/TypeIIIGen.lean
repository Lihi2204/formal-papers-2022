module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, Alev Kelleci, Tareq
   Hamadneh, "Surfaces of coordinate finite type in the Lorentz-Minkowski 3-space",
   arXiv:2208.12578 (v1), https://arxiv.org/abs/2208.12578. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12578.TypeIIIGenTransfer

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# General Type III Surfaces of Revolution `(2.3)`: Global Classification and Enneper Surfaces

Global classification theorem on open intervals `(a, b)` for the general Type III
null-axis surface of revolution `typeIIIGenParam f g` (`(2.3)`) under `lorentzPPMSign`
(`dx² + dy² - dz²`), spacelike `S²₁(0, c)` and timelike `H²(0, c)` branch exclusions, and global
profile integration of minimal Type III surfaces into Enneper surfaces of the 2nd and 3rd kinds
for `arXiv:2208.12578v1` (Sections 2--3), proved under standard Lean axioms.

## Main declarations

- `typeIIIGen_minimal_implies_coordFiniteTypeIII`
- `typeIIIGen_pseudosphere_implies_coordFiniteTypeIII`
- `typeIIIGen_hyperbolicSpace_implies_coordFiniteTypeIII`
- `typeIIIGen_coordFiniteTypeIII_iff`, `typeIIIGen_coordFiniteTypeIII_iff_normal`
- `typeIIIGen_spacelike_no_pseudosphere`, `typeIIIGen_timelike_no_hyperbolic`
- `typeIIIGen_minimal_enneper_branches`, `typeIIIGen_minimal_enneper`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 2 eq. (2.3) &
  Section 3, lines 1889--2096):
  - Theorem 3 for `(2.3)`: `typeIIIGen_coordFiniteTypeIII_iff`
  - Minimal Type III surfaces as Enneper surfaces of the 2nd and 3rd kinds (line 2055 & line 2092):
    `typeIIIGen_minimal_enneper_branches`, `typeIIIGen_minimal_enneper`

## Formalization notes

Theorem 3 holds across both causal branches (`0 < g'² - f'²` spacelike, giving
minimal Enneper 2nd kind or `H²(0, c)`, and `g'² - f'² < 0` timelike, giving minimal Enneper 3rd
kind or `S²₁(0, c)`). No `S²₁(0, c)` (`c ≠ 0`) occurs on the spacelike branch
(`typeIIIGen_spacelike_no_pseudosphere`), and no `H²(0, c)` (`c ≠ 0`) occurs on the timelike
branch (`typeIIIGen_timelike_no_hyperbolic`); moreover, line 2055 omits the `a < 0` Enneper
3rd-kind branch listed in the Classification Theorem (line 2092). See
`Papers/arxiv_2208_12578/README.md` (`## Formalization Notes`).
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

private lemma fin2_eta (y : Fin 2 → ℝ) : ![y 0, y 1] = y := by
  ext i; fin_cases i <;> rfl

private lemma subIoo_centered {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Ioo a b) :
    let a' := (a + s) / 2
    let b' := (s + b) / 2
    a < a' ∧ a' < b' ∧ b' < b ∧ s ∈ Set.Ioo a' b' := by
  refine ⟨by linarith [hs.1], by linarith [hs.1, hs.2], by linarith [hs.2],
    ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

private lemma subIoo_with_mid {a b s : ℝ} (hs : s ∈ Set.Ioo a b) :
    let a' := (a + min s ((a + b) / 2)) / 2
    let b' := (max s ((a + b) / 2) + b) / 2
    a < a' ∧ a' < b' ∧ b' < b ∧ s ∈ Set.Ioo a' b' ∧ (a + b) / 2 ∈ Set.Ioo a' b' := by
  dsimp only
  have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hmin : a < min s ((a + b) / 2) := lt_min hs.1 hm.1
  have hmax : max s ((a + b) / 2) < b := max_lt hs.2 hm.2
  have hmm : min s ((a + b) / 2) ≤ max s ((a + b) / 2) :=
    le_trans (min_le_left _ _) (le_max_left _ _)
  refine ⟨by linarith, by linarith, by linarith,
    ⟨by linarith [min_le_left s ((a + b) / 2)], by linarith [le_max_left s ((a + b) / 2)]⟩,
    ⟨by linarith [min_le_right s ((a + b) / 2)], by linarith [le_max_right s ((a + b) / 2)]⟩⟩

private lemma swap_conj_smul_one (α : ℝ) :
    swapMatrix * (α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * swapMatrix =
      α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  calc swapMatrix * (α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * swapMatrix
      = (α • swapMatrix) * swapMatrix := by rw [Matrix.mul_smul, Matrix.mul_one]
    _ = α • (swapMatrix * swapMatrix) := by rw [Matrix.smul_mul]
    _ = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rw [swapMatrix_mul_self]

private lemma typeIII_minimal_satisfiesZero {c' d' : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hc'd' : c' < d') (hJ : IsOpen J) (hJne : J.Nonempty)
    (hk : ContDiffOn ℝ 3 k (Set.Ioo c' d'))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo c' d') J))
    (hmin : IsMinimalHypersurfaceOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo c' d') J)) :
    SatisfiesMatrixLaplaceIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k) 0
      (paramRect (Set.Ioo c' d') J) := by
  obtain ⟨B, hB⟩ := isCoordFiniteTypeIII_iff.mp
    (typeIII_minimal_implies_coordFiniteTypeIII hJne hk hnp hmin)
  obtain ⟨σ, hσ, hk'⟩ := typeIIIParam_nonparabolic_sigma hJne hk hnp
  have hne := typeIIIParam_nonparabolic_ne_zero hJne hk hnp
  obtain ⟨hBmat, h445, h446, hd446⟩ := typeIII_matrix_reduce hc'd' hJ hJne hσ hk hnp hk' hB
  by_cases heq : B 0 0 = B 1 1
  · by_cases hlam0 : B 0 0 = 0
    · have hmu0 : B 1 1 = 0 := heq.symm.trans hlam0
      have hB0 : B = 0 := by
        rw [hBmat, hlam0, hmu0]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rwa [← hB0]
    · obtain ⟨θ₀, hθ₀⟩ := hJne
      have hr₀ : (c' + d') / 2 ∈ Set.Ioo c' d' := ⟨by linarith, by linarith⟩
      have hmin_eq := ((isMinimalHypersurfaceOn_iff.mp hmin) ![(c' + d') / 2, θ₀]
        (mem_paramRect_iff.mpr ⟨hr₀, hθ₀⟩)).2.2
      rw [typeIIIParam_meanCurv_eq_zero_iff hσ hk hr₀ (hne _ hr₀).1 (hk' _ hr₀) θ₀] at hmin_eq
      have hode := hd446 ((c' + d') / 2) hr₀
      rw [← heq] at hode
      have hlam' : σ * B 0 0 = -2 := by
        rcases typeIII_caseII_quadric (J := J) hc'd' hσ hk hne hk' hlam0
          (fun r hr ↦ by
            have h := h446 r hr; rw [← heq] at h; rcases hσ with rfl | rfl <;> linarith)
          (fun r hr ↦ by
            have h := hd446 r hr; rw [← heq] at h; rcases hσ with rfl | rfl <;> linarith)
          with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
      have hmul : (σ * B 0 0 + σ * B 0 0 + 2) * ((c' + d') / 2) *
            deriv (deriv k) ((c' + d') / 2) - 4 * deriv k ((c' + d') / 2) = 0 := by
        rcases hσ with rfl | rfl <;> linarith
      rw [hlam'] at hmul
      have hk'0 : deriv k ((c' + d') / 2) = 0 := by linarith
      exact False.elim ((hne _ hr₀).2.1 hk'0)
  · exact False.elim (typeIII_casesIII_V_false hc'd' hk hne heq hσ h445 hd446)

private lemma typeIIIGen_nonparabolic_mono_sub {a b a' b' : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (haa' : a < a') (hb'b : b' < b)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J)) :
    IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a' b') J) :=
  isNonParabolicOn_iff.mpr fun y hy ↦ by
    rw [mem_paramRect_iff] at hy
    exact (isNonParabolicOn_iff.mp hnp) y
      (mem_paramRect_iff.mpr ⟨⟨lt_trans haa' hy.1.1, lt_trans hy.1.2 hb'b⟩, hy.2⟩)

private lemma typeIIIGen_const_causal_sign {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0) :
    (∀ s ∈ Set.Ioo a b, 0 < deriv g s ^ 2 - deriv f s ^ 2) ∨
      (∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 < 0) := by
  have hf1 : ContDiffOn ℝ 2 (deriv f) (Set.Ioo a b) := hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hg1 : ContDiffOn ℝ 2 (deriv g) (Set.Ioo a b) := hg.deriv_of_isOpen isOpen_Ioo (by norm_num)
  let φ : ℝ → ℝ := fun s ↦ deriv g s ^ 2 - deriv f s ^ 2
  have hcont : ContinuousOn φ (Set.Ioo a b) := (hg1.continuousOn.pow 2).sub (hf1.continuousOn.pow 2)
  have hne : ∀ s ∈ Set.Ioo a b, φ s ≠ 0 := fun s hs ↦ by
    rw [show φ s = (deriv g s - deriv f s) * (deriv f s + deriv g s) by dsimp [φ]; ring]
    exact mul_ne_zero (hp s hs) (hq s hs)
  rcases Set.eq_empty_or_nonempty (Set.Ioo a b) with hem | ⟨s₀, hs₀⟩
  · left; simp [hem]
  · have hord := (isPreconnected_Ioo.image φ hcont).ordConnected
    rcases lt_or_gt_of_ne (hne s₀ hs₀) with hneg | hpos
    · right; intro s hs; by_contra! hge
      obtain ⟨t, ht, ht0⟩ := hord.out ⟨s₀, hs₀, rfl⟩ ⟨s, hs, rfl⟩ ⟨le_of_lt hneg, hge⟩
      exact hne t ht ht0
    · left; intro s hs; by_contra! hle
      obtain ⟨t, ht, ht0⟩ := hord.out ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩ ⟨hle, le_of_lt hpos⟩
      exact hne t ht ht0

/-! ### 1. Converse Directions (`Δ^{III} x = A x`) for General Type III `(2.3)` -/

private lemma typeIIIGen_coordFiniteTypeIII_of_reparam {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hab : a < b) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hNcont : ContinuousOn N (paramRect (Set.Ioo a b) J))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J))
    (hlocal : ∀ {a' b' : ℝ}, a < a' → a' < b' → b' < b →
      let u := typeIIIGenReparamU f g
      let k := typeIIIGenReparamK f g a b
      IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (paramRect (Set.Ioo (min (u a') (u b')) (max (u a') (u b'))) J) →
      SatisfiesMatrixLaplaceIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (swapMatrix * A * swapMatrix)
        (paramRect (Set.Ioo (min (u a') (u b')) (max (u a') (u b'))) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J) := by
  by_cases hJne : J.Nonempty
  · have hne := typeIIIGenParam_nonparabolic_ne_zero hJne hf hg hnp
    have hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
        IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y :=
      fun y hy ↦ ((isNonParabolicOn_iff.mp hnp) y hy).2.1
    refine isCoordFiniteTypeIII_iff.mpr ⟨A, satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_⟩
    have hy' := mem_paramRect_iff.mp hy
    obtain ⟨haa', ha'b', hb'b, hy0⟩ := subIoo_centered hab hy'.1
    have hnp' := typeIIIGen_nonparabolic_mono_sub haa' hb'b hnp
    have hnp2 := (typeIIIGen_isNonParabolicOn_iff hf hg (fun t ht ↦ (hne t ht).1)
      (fun t ht ↦ (hne t ht).2.1) (fun t ht ↦ (hne t ht).2.2) haa' ha'b' hb'b hNunit).mp hnp'
    have hsat1 := (typeIIIGen_satisfiesMatrixLaplaceIII_iff (A := A) hJ hf hg
      (fun t ht ↦ (hne t ht).1) (fun t ht ↦ (hne t ht).2.1) (fun t ht ↦ (hne t ht).2.2)
      haa' ha'b' hb'b hNcont hNunit hnp').mpr (hlocal haa' ha'b' hb'b hnp2)
    exact (satisfiesMatrixLaplaceIII_iff.mp hsat1) y (mem_paramRect_iff.mpr ⟨hy0, hy'.2⟩)
  · refine isCoordFiniteTypeIII_iff.mpr ⟨0, satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_⟩
    exact False.elim (hJne ⟨y 1, (mem_paramRect_iff.mp hy).2⟩)

/-- Every non-parabolic minimal general Type III surface `(2.3)` with a continuous unit normal
`N` satisfies `Δ^{III} x = 0`, hence is of coordinate finite `III`-type. -/
theorem typeIIIGen_minimal_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hab : a < b) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hNcont : ContinuousOn N (paramRect (Set.Ioo a b) J))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J) := by
  refine typeIIIGen_coordFiniteTypeIII_of_reparam 0 hab hJ hf hg hNcont hnp
    fun {a' b'} haa' ha'b' hb'b hnp2 ↦ ?_
  by_cases hJne : J.Nonempty
  · have hne := typeIIIGenParam_nonparabolic_ne_zero hJne hf hg hnp
    have hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
        IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y :=
      fun y hy ↦ ((isNonParabolicOn_iff.mp hnp) y hy).2.1
    have hsub : paramRect (Set.Ioo a' b') J ⊆ paramRect (Set.Ioo a b) J := fun z hz ↦ by
      rw [mem_paramRect_iff] at hz ⊢
      exact ⟨⟨lt_trans haa' hz.1.1, lt_trans hz.1.2 hb'b⟩, hz.2⟩
    have hmin' : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIIGenParam f g) N
        (paramRect (Set.Ioo a' b') J) :=
      isMinimalHypersurfaceOn_iff.mpr fun z hz ↦ (isMinimalHypersurfaceOn_iff.mp hmin) z (hsub hz)
    have him := typeIIIGenReparam_image_Ioo hf hg (fun t ht ↦ (hne t ht).2.1) haa' ha'b' hb'b
    have hmin2 := (typeIIIGen_isMinimal_iff hf hg (fun t ht ↦ (hne t ht).1)
      (fun t ht ↦ (hne t ht).2.1) (fun t ht ↦ (hne t ht).2.2) haa' ha'b' hb'b hNunit).mp hmin'
    simpa using typeIII_minimal_satisfiesZero him.1 hJ hJne him.2.2.1 hnp2 hmin2
  · refine satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_
    exact False.elim (hJne ⟨y 1, (mem_paramRect_iff.mp hy).2⟩)

/-- Every non-parabolic general Type III surface `(2.3)` with continuous unit normal `N` lying on
`S²₁(0, c)` satisfies `Δ^{III} x = 2 x`, hence is of coordinate finite `III`-type. -/
theorem typeIIIGen_pseudosphere_implies_coordFiniteTypeIII {a b c : ℝ} {J : Set ℝ}
    {f g : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hab : a < b) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hNcont : ContinuousOn N (paramRect (Set.Ioo a b) J))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J))
    (hsph : IsOnPseudosphere lorentzPPMSign (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) c) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J) := by
  refine typeIIIGen_coordFiniteTypeIII_of_reparam ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    hab hJ hf hg hNcont hnp fun {a' b'} haa' ha'b' hb'b hnp2 ↦ ?_
  by_cases hJne : J.Nonempty
  · have hne := typeIIIGenParam_nonparabolic_ne_zero hJne hf hg hnp
    have hsub : paramRect (Set.Ioo a' b') J ⊆ paramRect (Set.Ioo a b) J := fun z hz ↦ by
      rw [mem_paramRect_iff] at hz ⊢
      exact ⟨⟨lt_trans haa' hz.1.1, lt_trans hz.1.2 hb'b⟩, hz.2⟩
    have hsph' : IsOnPseudosphere lorentzPPMSign (typeIIIGenParam f g)
        (paramRect (Set.Ioo a' b') J) c :=
      isOnPseudosphere_iff.mpr fun z hz ↦ (isOnPseudosphere_iff.mp hsph) z (hsub hz)
    have him := typeIIIGenReparam_image_Ioo hf hg (fun t ht ↦ (hne t ht).2.1) haa' ha'b' hb'b
    have hsph2 := (typeIIIGen_isOnPseudosphere_iff hf hg (fun t ht ↦ (hne t ht).2.1)
      haa' ha'b' hb'b).mp hsph'
    have hsat2 := typeIII_pseudosphere_satisfiesMatrixLaplaceIII hJne him.2.2.1 hnp2 hsph2
    rwa [swap_conj_smul_one 2]
  · refine satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_
    exact False.elim (hJne ⟨y 1, (mem_paramRect_iff.mp hy).2⟩)

/-- Every non-parabolic general Type III surface `(2.3)` with continuous unit normal `N` lying on
`H²(0, c)` satisfies `Δ^{III} x = -2 x`, hence is of coordinate finite `III`-type. -/
theorem typeIIIGen_hyperbolicSpace_implies_coordFiniteTypeIII {a b c : ℝ} {J : Set ℝ}
    {f g : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hab : a < b) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hNcont : ContinuousOn N (paramRect (Set.Ioo a b) J))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J))
    (hhy : IsOnHyperbolicSpace lorentzPPMSign (typeIIIGenParam f g)
      (paramRect (Set.Ioo a b) J) c) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J) := by
  refine typeIIIGen_coordFiniteTypeIII_of_reparam ((-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    hab hJ hf hg hNcont hnp fun {a' b'} haa' ha'b' hb'b hnp2 ↦ ?_
  by_cases hJne : J.Nonempty
  · have hne := typeIIIGenParam_nonparabolic_ne_zero hJne hf hg hnp
    have hsub : paramRect (Set.Ioo a' b') J ⊆ paramRect (Set.Ioo a b) J := fun z hz ↦ by
      rw [mem_paramRect_iff] at hz ⊢
      exact ⟨⟨lt_trans haa' hz.1.1, lt_trans hz.1.2 hb'b⟩, hz.2⟩
    have hhy' : IsOnHyperbolicSpace lorentzPPMSign (typeIIIGenParam f g)
        (paramRect (Set.Ioo a' b') J) c :=
      isOnHyperbolicSpace_iff.mpr fun z hz ↦ (isOnHyperbolicSpace_iff.mp hhy) z (hsub hz)
    have him := typeIIIGenReparam_image_Ioo hf hg (fun t ht ↦ (hne t ht).2.1) haa' ha'b' hb'b
    have hhy2 := (typeIIIGen_isOnHyperbolicSpace_iff hf hg (fun t ht ↦ (hne t ht).2.1)
      haa' ha'b' hb'b).mp hhy'
    have hsat2 := typeIII_hyperbolicSpace_satisfiesMatrixLaplaceIII hJne him.2.2.1 hnp2 hhy2
    rwa [swap_conj_smul_one (-2)]
  · refine satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_
    exact False.elim (hJne ⟨y 1, (mem_paramRect_iff.mp hy).2⟩)

/-! ### 2. Global Classification Theorem and Branch Exclusions -/

/-- Global classification of non-parabolic general Type III surfaces `(2.3)` of coordinate finite
`III`-type under `lorentzPPMSign` (`dx² + dy² - dz²`) with any continuous unit normal `N`
(Theorem 3). -/
theorem typeIIIGen_coordFiniteTypeIII_iff {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hNcont : ContinuousOn N (paramRect (Set.Ioo a b) J))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIIGenParam f g) N
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIIIGenParam f g) N
        (paramRect (Set.Ioo a b) J) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) c) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (typeIIIGenParam f g)
          (paramRect (Set.Ioo a b) J) c) := by
  constructor
  · intro hft
    obtain ⟨A, hA⟩ := isCoordFiniteTypeIII_iff.mp hft
    have hne := typeIIIGenParam_nonparabolic_ne_zero hJne hf hg hnp
    have hh0 : ∀ t ∈ Set.Ioo a b, f t - g t ≠ 0 := fun t ht ↦ (hne t ht).1
    have hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0 := fun t ht ↦ (hne t ht).2.1
    have hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0 := fun t ht ↦ (hne t ht).2.2
    have hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
        IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y :=
      fun y hy ↦ ((isNonParabolicOn_iff.mp hnp) y hy).2.1
    set u := typeIIIGenReparamU f g
    set k := typeIIIGenReparamK f g a b
    set B := swapMatrix * A * swapMatrix
    let m := (a + b) / 2
    have hm : m ∈ Set.Ioo a b := by dsimp only [m]; exact ⟨by linarith, by linarith⟩
    obtain ⟨ha0, ha0b0, hb0, hm0⟩ := subIoo_centered hab hm
    set a₀ := (a + m) / 2; set b₀ := (m + b) / 2
    have him₀ := typeIIIGenReparam_image_Ioo hf hg hp ha0 ha0b0 hb0
    have hnp₀' := typeIIIGen_nonparabolic_mono_sub ha0 hb0 hnp
    have hnp₀ := (typeIIIGen_isNonParabolicOn_iff hf hg hh0 hp hq ha0 ha0b0 hb0 hNunit).mp hnp₀'
    have hA₀ : SatisfiesMatrixLaplaceIII lorentzPPMSign (typeIIIGenParam f g) N A
        (paramRect (Set.Ioo a₀ b₀) J) :=
      satisfiesMatrixLaplaceIII_iff.mpr fun z hz ↦ by
        rw [mem_paramRect_iff] at hz
        exact (satisfiesMatrixLaplaceIII_iff.mp hA) z
          (mem_paramRect_iff.mpr ⟨⟨lt_trans ha0 hz.1.1, lt_trans hz.1.2 hb0⟩, hz.2⟩)
    have hB₀ := (typeIIIGen_satisfiesMatrixLaplaceIII_iff hJ hf hg hh0 hp hq ha0 ha0b0 hb0
      hNcont hNunit hnp₀').mp hA₀
    obtain ⟨σ₀, hσ₀, hk'₀⟩ := typeIIIParam_nonparabolic_sigma hJne him₀.2.2.1 hnp₀
    have hne₀ := typeIIIParam_nonparabolic_ne_zero hJne him₀.2.2.1 hnp₀
    obtain ⟨hBmat₀, h445₀, h446₀, hd446₀⟩ :=
      typeIII_matrix_reduce him₀.1 hJ hJne hσ₀ him₀.2.2.1 hnp₀ hk'₀ hB₀
    by_cases heq : B 0 0 = B 1 1
    · have heq' : (swapMatrix * A * swapMatrix) 0 0 = (swapMatrix * A * swapMatrix) 1 1 := heq
      by_cases hlam0 : B 0 0 = 0
      · have hlam0' : (swapMatrix * A * swapMatrix) 0 0 = 0 := hlam0
        left; refine isMinimalHypersurfaceOn_iff.mpr fun y hy ↦ ?_
        have hy' := mem_paramRect_iff.mp hy
        obtain ⟨haa', ha'b', hb'b, hy0⟩ := subIoo_centered hab hy'.1
        set a' := (a + y 0) / 2; set b' := (y 0 + b) / 2
        have him' := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
        have hnp' := typeIIIGen_nonparabolic_mono_sub haa' hb'b hnp
        have hnp2 :=
          (typeIIIGen_isNonParabolicOn_iff hf hg hh0 hp hq haa' ha'b' hb'b hNunit).mp hnp'
        have hA' : SatisfiesMatrixLaplaceIII lorentzPPMSign (typeIIIGenParam f g) N A
            (paramRect (Set.Ioo a' b') J) :=
          satisfiesMatrixLaplaceIII_iff.mpr fun z hz ↦ by
            rw [mem_paramRect_iff] at hz
            exact (satisfiesMatrixLaplaceIII_iff.mp hA) z
              (mem_paramRect_iff.mpr ⟨⟨lt_trans haa' hz.1.1, lt_trans hz.1.2 hb'b⟩, hz.2⟩)
        have hB' := (typeIIIGen_satisfiesMatrixLaplaceIII_iff hJ hf hg hh0 hp hq haa' ha'b' hb'b
          hNcont hNunit hnp').mp hA'
        obtain ⟨σ', hσ', hk''⟩ := typeIIIParam_nonparabolic_sigma hJne him'.2.2.1 hnp2
        obtain ⟨_, _, _, hd446'⟩ :=
          typeIII_matrix_reduce him'.1 hJ hJne hσ' him'.2.2.1 hnp2 hk'' hB'
        have hmin2 := typeIII_caseI_minimal hσ' him'.2.2.1 hnp2 hk'' fun r hr ↦ by
          have h := hd446' r hr
          rw [← heq', hlam0'] at h
          rcases hσ' with rfl | rfl <;> linarith
        have hmin1 := (typeIIIGen_isMinimal_iff hf hg hh0 hp hq haa' ha'b' hb'b hNunit).mpr hmin2
        exact (isMinimalHypersurfaceOn_iff.mp hmin1) y (mem_paramRect_iff.mpr ⟨hy0, hy'.2⟩)
      · have hlam_ne' : (swapMatrix * A * swapMatrix) 0 0 ≠ 0 := hlam0
        right
        have hq₀ := typeIII_caseII_quadric (J := J) him₀.1 hσ₀ him₀.2.2.1 hne₀ hk'₀ hlam_ne'
          (fun r hr ↦ by
            have h := h446₀ r hr; rw [← heq'] at h; rcases hσ₀ with rfl | rfl <;> linarith)
          (fun r hr ↦ by
            have h := hd446₀ r hr; rw [← heq'] at h; rcases hσ₀ with rfl | rfl <;> linarith)
        rcases hq₀ with ⟨rfl, _, c₀, hc₀, hhy₀⟩ | ⟨rfl, _, c₀, hc₀, hsph₀⟩
        · right
          have hhy_gen₀ := (typeIIIGen_isOnHyperbolicSpace_iff hf hg hp ha0 ha0b0 hb0).mpr hhy₀
          refine ⟨c₀, hc₀, isOnHyperbolicSpace_iff.mpr fun y hy ↦ ?_⟩
          have hy' := mem_paramRect_iff.mp hy
          obtain ⟨haa', ha'b', hb'b, hy0, hm'⟩ := subIoo_with_mid hy'.1
          set a' := (a + min (y 0) m) / 2; set b' := (max (y 0) m + b) / 2
          have him' := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
          have hnp' := typeIIIGen_nonparabolic_mono_sub haa' hb'b hnp
          have hnp2 :=
            (typeIIIGen_isNonParabolicOn_iff hf hg hh0 hp hq haa' ha'b' hb'b hNunit).mp hnp'
          have hA' : SatisfiesMatrixLaplaceIII lorentzPPMSign (typeIIIGenParam f g) N A
              (paramRect (Set.Ioo a' b') J) :=
            satisfiesMatrixLaplaceIII_iff.mpr fun z hz ↦ by
              rw [mem_paramRect_iff] at hz
              exact (satisfiesMatrixLaplaceIII_iff.mp hA) z
                (mem_paramRect_iff.mpr ⟨⟨lt_trans haa' hz.1.1, lt_trans hz.1.2 hb'b⟩, hz.2⟩)
          have hB' := (typeIIIGen_satisfiesMatrixLaplaceIII_iff hJ hf hg hh0 hp hq haa' ha'b' hb'b
            hNcont hNunit hnp').mp hA'
          obtain ⟨σ', hσ', hk''⟩ := typeIIIParam_nonparabolic_sigma hJne him'.2.2.1 hnp2
          have hne' := typeIIIParam_nonparabolic_ne_zero hJne him'.2.2.1 hnp2
          obtain ⟨_, _, h446', hd446'⟩ :=
            typeIII_matrix_reduce him'.1 hJ hJne hσ' him'.2.2.1 hnp2 hk'' hB'
          have hum₀ : u m ∈ Set.Ioo (min (u a₀) (u b₀)) (max (u a₀) (u b₀)) := by
            rw [← him₀.2.1]; exact ⟨m, hm0, rfl⟩
          have hum' : u m ∈ Set.Ioo (min (u a') (u b')) (max (u a') (u b')) := by
            rw [← him'.2.1]; exact ⟨m, hm', rfl⟩
          have hσ'_eq : σ' = 1 := by
            have h1 := hk'₀ (u m) hum₀; have h2 := hk'' (u m) hum'
            rcases hσ' with rfl | rfl
            · rfl
            · exact False.elim (by linarith)
          subst hσ'_eq
          have hq' := typeIII_caseII_quadric (J := J) him'.1 (Or.inl rfl) him'.2.2.1 hne' hk''
            hlam_ne'
            (fun r hr ↦ by have h := h446' r hr; rw [← heq'] at h; linarith)
            (fun r hr ↦ by have h := hd446' r hr; rw [← heq'] at h; linarith)
          rcases hq' with ⟨_, _, c', hc', hhy'⟩ | ⟨habs, _⟩
          · have hhy_gen' := (typeIIIGen_isOnHyperbolicSpace_iff hf hg hp haa' ha'b' hb'b).mpr hhy'
            have hm_eq₀ := (isOnHyperbolicSpace_iff.mp hhy_gen₀) ![m, y 1]
              (mem_paramRect_iff.mpr ⟨hm0, hy'.2⟩)
            have hm_eq' := (isOnHyperbolicSpace_iff.mp hhy_gen') ![m, y 1]
              (mem_paramRect_iff.mpr ⟨hm', hy'.2⟩)
            rw [mem_pseudoHyperbolicSphere_iff, sub_zero] at hm_eq₀ hm_eq'
            have hc_eq : c' = c₀ := by
              have hsq : (c' - c₀) * (c' + c₀) = 0 := by linarith
              exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right (by linarith))
            rw [← hc_eq]
            exact (isOnHyperbolicSpace_iff.mp hhy_gen') y (mem_paramRect_iff.mpr ⟨hy0, hy'.2⟩)
          · exact False.elim (by norm_num at habs)
        · left
          have hsph_gen₀ := (typeIIIGen_isOnPseudosphere_iff hf hg hp ha0 ha0b0 hb0).mpr hsph₀
          refine ⟨c₀, hc₀, isOnPseudosphere_iff.mpr fun y hy ↦ ?_⟩
          have hy' := mem_paramRect_iff.mp hy
          obtain ⟨haa', ha'b', hb'b, hy0, hm'⟩ := subIoo_with_mid hy'.1
          set a' := (a + min (y 0) m) / 2; set b' := (max (y 0) m + b) / 2
          have him' := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
          have hnp' := typeIIIGen_nonparabolic_mono_sub haa' hb'b hnp
          have hnp2 :=
            (typeIIIGen_isNonParabolicOn_iff hf hg hh0 hp hq haa' ha'b' hb'b hNunit).mp hnp'
          have hA' : SatisfiesMatrixLaplaceIII lorentzPPMSign (typeIIIGenParam f g) N A
              (paramRect (Set.Ioo a' b') J) :=
            satisfiesMatrixLaplaceIII_iff.mpr fun z hz ↦ by
              rw [mem_paramRect_iff] at hz
              exact (satisfiesMatrixLaplaceIII_iff.mp hA) z
                (mem_paramRect_iff.mpr ⟨⟨lt_trans haa' hz.1.1, lt_trans hz.1.2 hb'b⟩, hz.2⟩)
          have hB' := (typeIIIGen_satisfiesMatrixLaplaceIII_iff hJ hf hg hh0 hp hq haa' ha'b' hb'b
            hNcont hNunit hnp').mp hA'
          obtain ⟨σ', hσ', hk''⟩ := typeIIIParam_nonparabolic_sigma hJne him'.2.2.1 hnp2
          have hne' := typeIIIParam_nonparabolic_ne_zero hJne him'.2.2.1 hnp2
          obtain ⟨_, _, h446', hd446'⟩ :=
            typeIII_matrix_reduce him'.1 hJ hJne hσ' him'.2.2.1 hnp2 hk'' hB'
          have hum₀ : u m ∈ Set.Ioo (min (u a₀) (u b₀)) (max (u a₀) (u b₀)) := by
            rw [← him₀.2.1]; exact ⟨m, hm0, rfl⟩
          have hum' : u m ∈ Set.Ioo (min (u a') (u b')) (max (u a') (u b')) := by
            rw [← him'.2.1]; exact ⟨m, hm', rfl⟩
          have hσ'_eq : σ' = -1 := by
            have h1 := hk'₀ (u m) hum₀; have h2 := hk'' (u m) hum'
            rcases hσ' with rfl | rfl
            · exact False.elim (by linarith)
            · rfl
          subst hσ'_eq
          have hq' := typeIII_caseII_quadric (J := J) him'.1 (Or.inr rfl) him'.2.2.1 hne' hk''
            hlam_ne'
            (fun r hr ↦ by have h := h446' r hr; rw [← heq'] at h; linarith)
            (fun r hr ↦ by have h := hd446' r hr; rw [← heq'] at h; linarith)
          rcases hq' with ⟨habs, _⟩ | ⟨_, _, c', hc', hsph'⟩
          · exact False.elim (by norm_num at habs)
          · have hsph_gen' := (typeIIIGen_isOnPseudosphere_iff hf hg hp haa' ha'b' hb'b).mpr hsph'
            have hm_eq₀ := (isOnPseudosphere_iff.mp hsph_gen₀) ![m, y 1]
              (mem_paramRect_iff.mpr ⟨hm0, hy'.2⟩)
            have hm_eq' := (isOnPseudosphere_iff.mp hsph_gen') ![m, y 1]
              (mem_paramRect_iff.mpr ⟨hm', hy'.2⟩)
            rw [mem_pseudoSphere_iff, sub_zero] at hm_eq₀ hm_eq'
            have hc_eq : c' = c₀ := by
              have hsq : (c' - c₀) * (c' + c₀) = 0 := by linarith
              exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right (by linarith))
            rw [← hc_eq]
            exact (isOnPseudosphere_iff.mp hsph_gen') y (mem_paramRect_iff.mpr ⟨hy0, hy'.2⟩)
    · exact False.elim (typeIII_casesIII_V_false him₀.1 him₀.2.2.1 hne₀ heq hσ₀ h445₀ hd446₀)
  · rintro (hmin | ⟨_, _, hsph⟩ | ⟨_, _, hhy⟩)
    · exact typeIIIGen_minimal_implies_coordFiniteTypeIII hab hJ hf hg hNcont hnp hmin
    · exact typeIIIGen_pseudosphere_implies_coordFiniteTypeIII hab hJ hf hg hNcont hnp hsph
    · exact typeIIIGen_hyperbolicSpace_implies_coordFiniteTypeIII hab hJ hf hg hNcont hnp hhy

/-- Specialization of `typeIIIGen_coordFiniteTypeIII_iff` to the canonical normal field
`typeIIIGenNormal f g`. -/
theorem typeIIIGen_coordFiniteTypeIII_iff_normal {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) c) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (typeIIIGenParam f g)
          (paramRect (Set.Ioo a b) J) c) := by
  have hne := typeIIIGenParam_nonparabolic_ne_zero hJne hf hg hnp
  have hdet : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 ≠ 0 := fun s hs ↦ by
    rw [show deriv g s ^ 2 - deriv f s ^ 2 = (deriv g s - deriv f s) * (deriv f s + deriv g s) by
      ring]
    exact mul_ne_zero (hne s hs).2.1 (hne s hs).2.2
  exact typeIIIGen_coordFiniteTypeIII_iff hab hJ hJne hf hg
    (continuousOn_typeIIIGenNormal hf hg hdet J) hnp

/-- Disproof of the source paper's `S²₁(0, c)` claim on the spacelike general Type III branch
(`0 < g'² - f'²`): no `(2.3)` surface with `0 < g'² - f'²` on `(a, b)` can lie on `S²₁(0, c)`
with `c ≠ 0`. -/
theorem typeIIIGen_spacelike_no_pseudosphere {a b c : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hpos : ∀ s ∈ Set.Ioo a b, 0 < deriv g s ^ 2 - deriv f s ^ 2) (hc : c ≠ 0) :
    ¬ IsOnPseudosphere lorentzPPMSign (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) c := by
  intro hsph
  have hp : ∀ s ∈ Set.Ioo a b, deriv g s - deriv f s ≠ 0 := fun s hs h0 ↦ by
    have h := hpos s hs
    rw [show deriv g s ^ 2 - deriv f s ^ 2 = (deriv g s - deriv f s) * (deriv f s + deriv g s) by
      ring, h0, zero_mul] at h
    exact lt_irrefl 0 h
  let m := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := by dsimp only [m]; exact ⟨by linarith, by linarith⟩
  obtain ⟨ha0, ha0b0, hb0, _⟩ := subIoo_centered hab hm
  set a₀ := (a + m) / 2; set b₀ := (m + b) / 2
  have him := typeIIIGenReparam_image_Ioo hf hg hp ha0 ha0b0 hb0
  have hsph₀ : IsOnPseudosphere lorentzPPMSign (typeIIIGenParam f g)
      (paramRect (Set.Ioo a₀ b₀) J) c :=
    isOnPseudosphere_iff.mpr fun z hz ↦ by
      rw [mem_paramRect_iff] at hz
      exact (isOnPseudosphere_iff.mp hsph) z
        (mem_paramRect_iff.mpr ⟨⟨lt_trans ha0 hz.1.1, lt_trans hz.1.2 hb0⟩, hz.2⟩)
  have hsph2 := (typeIIIGen_isOnPseudosphere_iff hf hg hp ha0 ha0b0 hb0).mp hsph₀
  have hkpos : ∀ r ∈ Set.Ioo (min (typeIIIGenReparamU f g a₀) (typeIIIGenReparamU f g b₀))
      (max (typeIIIGenReparamU f g a₀) (typeIIIGenReparamU f g b₀)),
      0 < deriv (typeIIIGenReparamK f g a b) r := by
    intro r hr
    rcases (by rw [← him.2.1] at hr; exact hr) with ⟨s, hs, rfl⟩
    have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans ha0 hs.1, lt_trans hs.2 hb0⟩
    rw [(typeIIIGenReparamK_hasDerivAt hf hg hp hs_ab).deriv,
      show (deriv f s + deriv g s) / (deriv g s - deriv f s) =
        (deriv g s ^ 2 - deriv f s ^ 2) / (deriv g s - deriv f s) ^ 2 by
          field_simp [hp s hs_ab]; ring]
    exact div_pos (hpos s hs_ab) (sq_pos_of_ne_zero (hp s hs_ab))
  exact typeIII_pos_no_pseudosphere him.1 hJne hkpos hc hsph2

/-- Complementary branch exclusion: no general Type III surface `(2.3)` on the timelike branch
(`g'² - f'² < 0`) can lie on `H²(0, c)` with `c ≠ 0`. -/
theorem typeIIIGen_timelike_no_hyperbolic {a b c : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hneg : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 < 0) (hc : c ≠ 0) :
    ¬ IsOnHyperbolicSpace lorentzPPMSign (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) c := by
  intro hhy
  have hp : ∀ s ∈ Set.Ioo a b, deriv g s - deriv f s ≠ 0 := fun s hs h0 ↦ by
    have h := hneg s hs
    rw [show deriv g s ^ 2 - deriv f s ^ 2 = (deriv g s - deriv f s) * (deriv f s + deriv g s) by
      ring, h0, zero_mul] at h
    exact lt_irrefl 0 h
  let m := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := by dsimp only [m]; exact ⟨by linarith, by linarith⟩
  obtain ⟨ha0, ha0b0, hb0, hm0⟩ := subIoo_centered hab hm
  set a₀ := (a + m) / 2; set b₀ := (m + b) / 2
  have him := typeIIIGenReparam_image_Ioo hf hg hp ha0 ha0b0 hb0
  have hhy₀ : IsOnHyperbolicSpace lorentzPPMSign (typeIIIGenParam f g)
      (paramRect (Set.Ioo a₀ b₀) J) c :=
    isOnHyperbolicSpace_iff.mpr fun z hz ↦ by
      rw [mem_paramRect_iff] at hz
      exact (isOnHyperbolicSpace_iff.mp hhy) z
        (mem_paramRect_iff.mpr ⟨⟨lt_trans ha0 hz.1.1, lt_trans hz.1.2 hb0⟩, hz.2⟩)
  have hhy2 := (typeIIIGen_isOnHyperbolicSpace_iff hf hg hp ha0 ha0b0 hb0).mp hhy₀
  have hpos_k := typeIII_hyperbolicSpace_deriv_pos hJne hc hhy2
  have hum : typeIIIGenReparamU f g m ∈
      Set.Ioo (min (typeIIIGenReparamU f g a₀) (typeIIIGenReparamU f g b₀))
        (max (typeIIIGenReparamU f g a₀) (typeIIIGenReparamU f g b₀)) := by
    rw [← him.2.1]; exact ⟨m, hm0, rfl⟩
  have hderiv := hpos_k _ hum
  rw [(typeIIIGenReparamK_hasDerivAt hf hg hp hm).deriv,
    show (deriv f m + deriv g m) / (deriv g m - deriv f m) =
      (deriv g m ^ 2 - deriv f m ^ 2) / (deriv g m - deriv f m) ^ 2 by
        field_simp [hp m hm]; ring] at hderiv
  have hneg_d : (deriv g m ^ 2 - deriv f m ^ 2) / (deriv g m - deriv f m) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (hneg m hm) (sq_pos_of_ne_zero (hp m hm))
  exact lt_asymm hderiv hneg_d

/-! ### 3. Minimal General Type III Surfaces: Enneper Surfaces of the 2nd and 3rd Kinds -/

/-- Every non-parabolic minimal general Type III surface `(2.3)` on `paramRect (Ioo a b) J`
(`a < b`, `J.Nonempty`) is an open part of the surface of Enneper of the 2nd kind (on the
spacelike branch `0 < g'² - f'²`) or the 3rd kind (on the timelike branch `g'² - f'² < 0`). -/
theorem typeIIIGen_minimal_enneper_branches {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J)) :
    ((∀ s ∈ Set.Ioo a b, 0 < deriv g s ^ 2 - deriv f s ^ 2) →
      IsEnneperSecondKind (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J)) ∧
    ((∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 < 0) →
      IsEnneperThirdKind (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J)) ∧
    (IsEnneperSecondKind (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) ∨
      IsEnneperThirdKind (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J)) := by
  have hne := typeIIIGenParam_nonparabolic_ne_zero hJne hf hg hnp
  have hh0 : ∀ t ∈ Set.Ioo a b, f t - g t ≠ 0 := fun t ht ↦ (hne t ht).1
  have hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0 := fun t ht ↦ (hne t ht).2.1
  have hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0 := fun t ht ↦ (hne t ht).2.2
  have hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
      IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y :=
    fun y hy ↦ ((isNonParabolicOn_iff.mp hnp) y hy).2.1
  set u := typeIIIGenReparamU f g
  set k := typeIIIGenReparamK f g a b
  let m := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := by dsimp only [m]; exact ⟨by linarith, by linarith⟩
  obtain ⟨ha0, ha0b0, hb0, hm0⟩ := subIoo_centered hab hm
  set a₀ := (a + m) / 2; set b₀ := (m + b) / 2
  have him₀ := typeIIIGenReparam_image_Ioo hf hg hp ha0 ha0b0 hb0
  have hsub₀ : paramRect (Set.Ioo a₀ b₀) J ⊆ paramRect (Set.Ioo a b) J := fun z hz ↦ by
    rw [mem_paramRect_iff] at hz ⊢
    exact ⟨⟨lt_trans ha0 hz.1.1, lt_trans hz.1.2 hb0⟩, hz.2⟩
  have hnp₀ := (typeIIIGen_isNonParabolicOn_iff hf hg hh0 hp hq ha0 ha0b0 hb0 hNunit).mp
    (typeIIIGen_nonparabolic_mono_sub ha0 hb0 hnp)
  have hmin₀ := (typeIIIGen_isMinimal_iff hf hg hh0 hp hq ha0 ha0b0 hb0 hNunit).mp
    (isMinimalHypersurfaceOn_iff.mpr fun z hz ↦ (isMinimalHypersurfaceOn_iff.mp hmin) z (hsub₀ hz))
  obtain ⟨α₀, β₀, hα₀, hk₀_eq, hα₀_pos, hα₀_neg⟩ :=
    typeIII_minimal_profile him₀.1 hJne him₀.2.2.1 hnp₀ hmin₀
  have hglobal : ∀ s ∈ Set.Ioo a b, k (u s) = α₀ * u s ^ 3 + β₀ := by
    intro s hs
    obtain ⟨haa', ha'b', hb'b, hs', hm'⟩ := subIoo_with_mid hs
    set a' := (a + min s m) / 2; set b' := (max s m + b) / 2
    have him' := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
    have hsub' : paramRect (Set.Ioo a' b') J ⊆ paramRect (Set.Ioo a b) J := fun z hz ↦ by
      rw [mem_paramRect_iff] at hz ⊢
      exact ⟨⟨lt_trans haa' hz.1.1, lt_trans hz.1.2 hb'b⟩, hz.2⟩
    have hnp' := (typeIIIGen_isNonParabolicOn_iff hf hg hh0 hp hq haa' ha'b' hb'b hNunit).mp
      (typeIIIGen_nonparabolic_mono_sub haa' hb'b hnp)
    have hmin' := (typeIIIGen_isMinimal_iff hf hg hh0 hp hq haa' ha'b' hb'b hNunit).mp
      (isMinimalHypersurfaceOn_iff.mpr fun z hz ↦
        (isMinimalHypersurfaceOn_iff.mp hmin) z (hsub' hz))
    obtain ⟨α₁, β₁, _, hk₁_eq, _, _⟩ :=
      typeIII_minimal_profile him'.1 hJne him'.2.2.1 hnp' hmin'
    set a₂ := max a₀ a'; set b₂ := min b₀ b'
    have ha₂ : a < a₂ := lt_max_of_lt_left ha0
    have ha₂b₂ : a₂ < b₂ := lt_trans (max_lt hm0.1 hm'.1) (lt_min hm0.2 hm'.2)
    have hb₂ : b₂ < b := min_lt_of_left_lt hb0
    have him₂ := typeIIIGenReparam_image_Ioo hf hg hp ha₂ ha₂b₂ hb₂
    set c₂ := min (u a₂) (u b₂); set d₂ := max (u a₂) (u b₂)
    have hc₂d₂ : c₂ < d₂ := him₂.1
    let r₁ := (2 * c₂ + d₂) / 3; let r₂ := (c₂ + 2 * d₂) / 3
    have hr₁_mem : r₁ ∈ Set.Ioo c₂ d₂ := ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
    have hr₂_mem : r₂ ∈ Set.Ioo c₂ d₂ := ⟨by dsimp [r₂]; linarith, by dsimp [r₂]; linarith⟩
    have hr_sub₀ : ∀ r ∈ Set.Ioo c₂ d₂, r ∈ Set.Ioo (min (u a₀) (u b₀)) (max (u a₀) (u b₀)) :=
      fun r hr ↦ by
        rcases (by rw [← him₂.2.1] at hr; exact hr) with ⟨t, ht, rfl⟩
        rw [← him₀.2.1]
        exact ⟨t, ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩,
          rfl⟩
    have hr_sub' : ∀ r ∈ Set.Ioo c₂ d₂, r ∈ Set.Ioo (min (u a') (u b')) (max (u a') (u b')) :=
      fun r hr ↦ by
        rcases (by rw [← him₂.2.1] at hr; exact hr) with ⟨t, ht, rfl⟩
        rw [← him'.2.1]
        exact ⟨t, ⟨lt_of_le_of_lt (le_max_right _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩,
          rfl⟩
    have heq₁ : α₀ * r₁ ^ 3 + β₀ = α₁ * r₁ ^ 3 + β₁ :=
      (hk₀_eq r₁ (hr_sub₀ r₁ hr₁_mem)).symm.trans (hk₁_eq r₁ (hr_sub' r₁ hr₁_mem))
    have heq₂ : α₀ * r₂ ^ 3 + β₀ = α₁ * r₂ ^ 3 + β₁ :=
      (hk₀_eq r₂ (hr_sub₀ r₂ hr₂_mem)).symm.trans (hk₁_eq r₂ (hr_sub' r₂ hr₂_mem))
    have hdiff_pow : 0 < r₂ ^ 3 - r₁ ^ 3 := by
      have hr₁₂ : 0 < r₂ - r₁ := by dsimp [r₁, r₂]; linarith
      rw [show r₂ ^ 3 - r₁ ^ 3 = (r₂ - r₁) * ((r₂ - r₁) ^ 2 + 3 * (r₂ + r₁) ^ 2) / 4 by ring]
      positivity
    have hα_eq : α₁ = α₀ := by
      have hmul : (α₀ - α₁) * (r₂ ^ 3 - r₁ ^ 3) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_right (ne_of_gt hdiff_pow)]
    have hβ_eq : β₁ = β₀ := by rw [hα_eq] at heq₁; linarith
    have hus : u s ∈ Set.Ioo (min (u a') (u b')) (max (u a') (u b')) := by
      rw [← him'.2.1]; exact ⟨s, hs', rfl⟩
    dsimp only [k]
    rw [hk₁_eq (u s) hus, hα_eq, hβ_eq]
  have him_all : ∀ y ∈ paramRect (Set.Ioo a b) J,
      typeIIIGenParam f g y ∈ enneperSurfaceSetPPM α₀ β₀ := by
    intro y hy
    have hy' := mem_paramRect_iff.mp hy
    have hus_ne : u (y 0) ≠ 0 := by
      rw [show u (y 0) = -(f (y 0) - g (y 0)) / 2 by dsimp [u]; rw [typeIIIGenReparamU_def]; ring]
      exact div_ne_zero (neg_ne_zero.mpr (hh0 (y 0) hy'.1)) two_ne_zero
    have hmem_mpp : swapCoordEquiv (typeIIIGenParam f g y) ∈ enneperSurfaceSetMPP α₀ β₀ := by
      refine mem_enneperSurfaceSetMPP_iff.mpr ⟨u (y 0), y 1, hus_ne, ?_⟩
      have hsw := swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam hf hg hp hy'.1 (y 1)
      rw [fin2_eta y] at hsw
      rw [hsw]
      have hk_y := hglobal (y 0) hy'.1
      dsimp only [u, k] at hk_y ⊢
      ext i; fin_cases i
      · simp [hk_y]
      · simp [hk_y]
      · simp
    exact mem_enneperSurfaceSetPPM_iff.mpr hmem_mpp
  have hk_sign_iff : ∀ t ∈ Set.Ioo a₀ b₀,
      (0 < deriv g t ^ 2 - deriv f t ^ 2 → 0 < deriv k (u t)) ∧
      (deriv g t ^ 2 - deriv f t ^ 2 < 0 → deriv k (u t) < 0) := by
    intro t ht
    have ht_ab : t ∈ Set.Ioo a b := ⟨lt_trans ha0 ht.1, lt_trans ht.2 hb0⟩
    rw [(typeIIIGenReparamK_hasDerivAt hf hg hp ht_ab).deriv,
      show (deriv f t + deriv g t) / (deriv g t - deriv f t) =
        (deriv g t ^ 2 - deriv f t ^ 2) / (deriv g t - deriv f t) ^ 2 by
          field_simp [hp t ht_ab]; ring]
    exact ⟨fun h ↦ div_pos h (sq_pos_of_ne_zero (hp t ht_ab)),
      fun h ↦ div_neg_of_neg_of_pos h (sq_pos_of_ne_zero (hp t ht_ab))⟩
  have h2nd : (∀ s ∈ Set.Ioo a b, 0 < deriv g s ^ 2 - deriv f s ^ 2) →
      IsEnneperSecondKind (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) := by
    intro hpos
    refine isEnneperSecondKind_iff.mpr ⟨α₀, β₀, hα₀_pos fun r hr ↦ ?_, him_all⟩
    rcases (by rw [← him₀.2.1] at hr; exact hr) with ⟨t, ht, rfl⟩
    exact (hk_sign_iff t ht).1 (hpos t ⟨lt_trans ha0 ht.1, lt_trans ht.2 hb0⟩)
  have h3rd : (∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 < 0) →
      IsEnneperThirdKind (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) := by
    intro hneg
    refine isEnneperThirdKind_iff.mpr ⟨α₀, β₀, hα₀_neg fun r hr ↦ ?_, him_all⟩
    rcases (by rw [← him₀.2.1] at hr; exact hr) with ⟨t, ht, rfl⟩
    exact (hk_sign_iff t ht).2 (hneg t ⟨lt_trans ha0 ht.1, lt_trans ht.2 hb0⟩)
  refine ⟨h2nd, h3rd, ?_⟩
  rcases typeIIIGen_const_causal_sign hf hg hp hq with hpos | hneg
  · exact Or.inl (h2nd hpos)
  · exact Or.inr (h3rd hneg)

/-- Every non-parabolic minimal general Type III surface `(2.3)` on `paramRect (Ioo a b) J`
(`a < b`, `J.Nonempty`) is an open part of the surface of Enneper of the 2nd or 3rd kind. -/
theorem typeIIIGen_minimal_enneper {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J)) :
    IsEnneperSecondKind (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) ∨
      IsEnneperThirdKind (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) :=
  (typeIIIGen_minimal_enneper_branches hab hJne hf hg hnp hmin).2.2

end Papers.arxiv_2208_12578
