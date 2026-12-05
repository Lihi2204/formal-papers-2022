module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Kanzow, Alexandra Schwarz, Felix Weiß, "The Sparse(st) Optimization Problem:
Reformulations, Optimality, Stationarity, and Numerical Results", arXiv:2210.09589 (v1,
preprint dated October 6, 2022; arXiv submission 2022-10-18), https://arxiv.org/abs/2210.09589.
Original paper copyright (c) 2022 Christian Kanzow, Alexandra Schwarz, Felix Weiß, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_09589.Reformulations

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# KKT Equivalence, S-Stationarity, and Sparse LICQ

First-order stationarity and constraint-qualification theory for `(SPO)` from
`arXiv:2210.09589v1` (Section 4):

1. **Canonical multipliers and KKT equivalence (Proposition 4.1)**:
   `optGamma`, `optSigma`, uniqueness of `(y*, γ*, σ*)` at KKT points of `(SPOlin)` and
   `(SPOsq)` for `ρ > 0`, and bidirectional equivalence `isKKTSPOSq_iff_exists_isKKTSPOLin`.
2. **S-stationarity (Definition 4.2, Theorem 4.3)**:
   `IsSStationaryWith`, `IsSStationary`, exact identification with KKT points of `(SPOlin)` and
   `(SPOsq)` (`isSStationaryWith_iff_isKKTSPOLin`, `isSStationaryWith_iff_isKKTSPOSq`), and
   tightened-NLP identification (`isSStationaryWith_iff_tightenedNLP`).
3. **Sparse LICQ (`HasSPLICQ`, Definition 4.4, Theorem 4.5)**:
   `HasSPLICQ`, equivalence with standard LICQ of `tightenedNLP`, `(SPOlin)`, and `(SPOsq)`
   under empty bi-active set `{i | x* i = 0 ∧ y* i = 0}`, and the local-minima S-stationarity
   with unique multipliers corollary (Section 4, lines 972–976).

## Main declarations

- `optGamma`, `optSigma`,
  `eq_opt_of_isKKTSPOSq`, `eq_opt_of_isKKTSPOLin`,
  `isKKTSPOSq_iff_exists_isKKTSPOLin`.
- `IsSStationaryWith`, `IsSStationary`,
  `isSStationaryWith_iff_isKKTSPOLin`,
  `isSStationaryWith_iff_isKKTSPOSq`,
  `isSStationary_iff_exists_isKKTSPOLin`,
  `isSStationary_iff_exists_isKKTSPOSq`,
  `isSStationaryWith_tfae`, `isSStationary_tfae`,
  `isSStationaryWith_iff_tightenedNLP`.
- `HasSPLICQ`, `hasSPLICQ_iff_tightenedNLP`,
  `hasSPLICQ_iff_spoLinNLP`, `hasSPLICQ_iff_spoSqNLP`,
  `biactive_empty_of_isKKTSPOSq`,
  `biactive_empty_of_isKKTSPOLin`, `hasSPLICQ_tfae`,
  `existsUnique_isSStationaryWith_of_isLocalMinOn_hasSPLICQ`.

## Source correspondence

Corresponds to `PaperUmformulierung.tex` Section 4:
- Proposition 4.1 (`EquivKKT`, lines 820–836): `optGamma`, `optSigma`,
  `eq_opt_of_isKKTSPOSq`, `eq_opt_of_isKKTSPOLin`, `isKKTSPOSq_iff_exists_isKKTSPOLin`.
- Definition 4.2 (`Def:S-stationary`, lines 845–856): `IsSStationaryWith`, `IsSStationary`.
- Theorem 4.3 (`Thm:EquivStat`, lines 877–896): `isSStationaryWith_iff_isKKTSPOSq_opt`,
  `isSStationaryWith_iff_isKKTSPOSq`, `isSStationaryWith_iff_isKKTSPOLin`,
  `isSStationary_iff_exists_isKKTSPOLin`, `isSStationary_iff_exists_isKKTSPOSq`,
  `isSStationaryWith_tfae`, `isSStationary_tfae`.
- Definition 4.4 (lines 906–922, `Eq:TNLP`): `HasSPLICQ`, `hasSPLICQ_iff_tightenedNLP`,
  `isSStationaryWith_iff_tightenedNLP`.
- Theorem 4.5 (`EquivLICQ`, lines 925–976): `hasSPLICQ_iff_spoLinNLP`, `hasSPLICQ_iff_spoSqNLP`,
  `biactive_empty_of_isKKTSPOSq`, `biactive_empty_of_isKKTSPOLin`, `hasSPLICQ_tfae`,
  `existsUnique_isSStationaryWith_of_isLocalMinOn_hasSPLICQ`.
-/

public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2210_09589

private lemma eucl_coord {n : ℕ} {v w : EuclideanSpace ℝ (Fin n)} (h : v = w) (i : Fin n) :
    v i = w i := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h

/-! ### 1. Canonical Multipliers and KKT Equivalence (Proposition 4.1) -/

section EquivKKT

/-- Canonical complementarity multiplier `γ*(x, λ, μ)` from Proposition 4.1
(`PaperUmformulierung.tex:826–827`), defined componentwise by `-∇ₓ L^{SP}(x, λ, μ)_i` on
`I_0(x)` and `ρ / x_i` outside `I_0(x)`. -/
noncomputable def optGamma {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact WithLp.toLp 2 fun i ↦
    if x i = 0 then -(∇ (fun z ↦ lagrangianSP f g h z lam mu) x) i else ρ / x i

/-- Coordinate evaluation of `optGamma`. -/
@[grind =] theorem optGamma_apply {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    optGamma f g h ρ x lam mu i = by
      classical
      exact if x i = 0 then -(∇ (fun z ↦ lagrangianSP f g h z lam mu) x) i else ρ / x i := by rfl

/-- Canonical upper-bound multiplier `σ*(x)` from Proposition 4.1
(`PaperUmformulierung.tex:828`), with `σ*_i = ρ` on `I_0(x)` and `0` outside. -/
noncomputable def optSigma {n : ℕ} (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical exact WithLp.toLp 2 fun i ↦ if x i = 0 then ρ else 0

/-- Coordinate evaluation of `optSigma`. -/
@[grind =] theorem optSigma_apply {n : ℕ} (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    optSigma ρ x i = by classical exact if x i = 0 then ρ else 0 := by rfl

private lemma comp_equiv_kkt {ρ : ℝ} (hρ : 0 < ρ) {x y g s : ℝ} :
    ((-(ρ) + g * x + s = 0) ∧ x * y = 0 ∧ 0 ≤ s ∧ y ≤ 1 ∧ s * (y - 1) = 0) ↔
      (ρ * (y - 1) + g * x = 0 ∧ x * y = 0 ∧ s = if x = 0 then ρ else 0) := by
  by_cases hx : x = 0
  · subst hx; rw [ite_eq_left rfl]
    constructor
    · rintro ⟨hs1, _, _, _, hsy⟩
      have hsρ : s = ρ := by linarith
      have hy1 : y = 1 := by
        have hsy' : ρ * (y - 1) = 0 := by rwa [hsρ] at hsy
        linarith [(mul_eq_zero.1 hsy').resolve_left hρ.ne']
      exact ⟨by simp [hy1], by ring, hsρ⟩
    · rintro ⟨hy_eq, _, hsρ⟩
      have hy1 : y = 1 := by
        have hsy' : ρ * (y - 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 hsy').resolve_left hρ.ne']
      exact ⟨by linarith, zero_mul y, hsρ ▸ hρ.le, by linarith, by simp [hy1]⟩
  · rw [ite_eq_right hx]
    constructor
    · rintro ⟨hs1, hxy, _, _, hsy⟩
      have hy0 : y = 0 := (mul_eq_zero.1 hxy).resolve_left hx
      have hs0' : s = 0 := by
        have h1 : s * (-1) = 0 := by simpa [hy0] using hsy
        linarith
      exact ⟨by subst hy0 hs0'; linarith, hxy, hs0'⟩
    · rintro ⟨hrel, hxy, hs0⟩
      have hy0 : y = 0 := (mul_eq_zero.1 hxy).resolve_left hx
      exact ⟨by subst hy0 hs0; linarith, hxy, hs0 ▸ le_rfl, by linarith, by simp [hs0]⟩

/-- **Proposition 4.1 (`\label{EquivKKT}`, unique `(y*, γ*)` for `(SPOsq)`)**: At any KKT point
of `(SPOsq)` with `ρ > 0`, `y* = optY x*` and `γ* = optGamma f g h ρ x* λ* μ*`. -/
theorem eq_opt_of_isKKTSPOSq {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)}
    (hkkt : IsKKTSPOSq f g h ρ xStar yStar lam mu gam) :
    yStar = optY xStar ∧ gam = optGamma f g h ρ xStar lam mu := by
  classical
  rw [isKKTSPOSq_iff] at hkkt
  rcases hkkt with ⟨hstat, hy_eq, _, _, _, _, hxy⟩
  have hy_vec : yStar = optY xStar := by
    ext i
    have h1 := eucl_coord hy_eq i
    have h2 := hadamard_eq_zero_iff.1 hxy i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, allOnes_apply,
      smul_eq_mul, hadamard_apply, PiLp.zero_apply] at h1
    rw [optY_apply]
    by_cases hx : xStar i = 0
    · have hy1 : yStar i - 1 = 0 := (mul_eq_zero.1 (by simpa [hx] using h1)).resolve_left hρ.ne'
      rw [ite_eq_left hx]; linarith
    · rw [ite_eq_right hx]; exact (mul_eq_zero.1 h2).resolve_left hx
  refine ⟨hy_vec, ?_⟩
  ext i
  have h1 := eucl_coord hy_eq i
  have hs := eucl_coord hstat i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, allOnes_apply,
    smul_eq_mul, hadamard_apply, PiLp.zero_apply] at h1 hs
  rw [optGamma_apply]
  by_cases hx : xStar i = 0
  · have hy1 : yStar i = 1 := by rw [hy_vec, optY_apply, ite_eq_left hx]
    rw [hy1, mul_one] at hs
    rw [ite_eq_left hx]; linarith
  · have hy0 : yStar i = 0 := by rw [hy_vec, optY_apply, ite_eq_right hx]
    rw [hy0] at h1
    rw [ite_eq_right hx]
    exact eq_div_of_mul_eq hx (by linarith)

/-- **Proposition 4.1 (`\label{EquivKKT}`, unique `(y*, γ*, σ*)` for `(SPOlin)`)**: At any KKT
point of `(SPOlin)` with `ρ > 0`, `(y*, γ*, σ*)` equals `(optY x*, optGamma ..., optSigma ρ x*)`. -/
theorem eq_opt_of_isKKTSPOLin {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam sig : EuclideanSpace ℝ (Fin n)}
    (hkkt : IsKKTSPOLin f g h ρ xStar yStar lam mu gam sig) :
    yStar = optY xStar ∧ gam = optGamma f g h ρ xStar lam mu ∧ sig = optSigma ρ xStar := by
  classical
  rw [isKKTSPOLin_iff] at hkkt
  rcases hkkt with ⟨hstat, hy_eq, hlam, hg, hlimg, hh0, hxy, hsig, hy1, hsy⟩
  have hc (i : Fin n) := (comp_equiv_kkt hρ).1 ⟨by
    have h1 := eucl_coord hy_eq i
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, allOnes_apply, smul_eq_mul,
      hadamard_apply, PiLp.zero_apply] at h1
    rw [show -(ρ * 1) + gam i * xStar i + sig i = -ρ + gam i * xStar i + sig i by ring] at h1
    exact h1, hadamard_eq_zero_iff.1 hxy i, hsig i, hy1 i, by
    have h3 := hadamard_eq_zero_iff.1 hsy i
    simpa [PiLp.sub_apply, allOnes_apply] using h3⟩
  have hsq : IsKKTSPOSq f g h ρ xStar yStar lam mu gam := by
    rw [isKKTSPOSq_iff]
    refine ⟨hstat, ?_, hlam, hg, hlimg, hh0, hxy⟩
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, allOnes_apply,
      smul_eq_mul, hadamard_apply, PiLp.zero_apply]
    exact (hc i).1
  obtain ⟨hy, hgam⟩ := eq_opt_of_isKKTSPOSq hρ hsq
  refine ⟨hy, hgam, ?_⟩
  ext i
  rw [optSigma_apply]
  exact (hc i).2.2

/-- **Proposition 4.1 (`\label{EquivKKT}`, Equivalence of KKT Points)**: For `ρ > 0`,
`(x*, y*, λ*, μ*, γ*)` is a KKT point of `(SPOsq)` if and only if there exists `σ*` making
`(x*, y*, λ*, μ*, γ*, σ*)` a KKT point of `(SPOlin)`. -/
theorem isKKTSPOSq_iff_exists_isKKTSPOLin {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)} :
    IsKKTSPOSq f g h ρ xStar yStar lam mu gam ↔
      ∃ sig : EuclideanSpace ℝ (Fin n), IsKKTSPOLin f g h ρ xStar yStar lam mu gam sig := by
  classical
  constructor
  · intro hkkt
    refine ⟨optSigma ρ xStar, ?_⟩
    rw [isKKTSPOSq_iff] at hkkt
    rcases hkkt with ⟨hstat, hy_eq, hlam, hg, hlimg, hh0, hxy⟩
    have hcomp (i : Fin n) := (comp_equiv_kkt hρ).2 ⟨by
      have h1 := eucl_coord hy_eq i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, allOnes_apply,
        smul_eq_mul, hadamard_apply, PiLp.zero_apply] at h1
      exact h1, hadamard_eq_zero_iff.1 hxy i, optSigma_apply ρ xStar i⟩
    rw [isKKTSPOLin_iff]
    refine ⟨hstat, ?_, hlam, hg, hlimg, hh0, hxy, fun i ↦ (hcomp i).2.2.1,
      fun i ↦ (hcomp i).2.2.2.1, hadamard_eq_zero_iff.2 fun i ↦ ?_⟩
    · ext i
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, allOnes_apply,
        smul_eq_mul, hadamard_apply, PiLp.zero_apply]
      rw [mul_one]
      exact (hcomp i).1
    · simpa [PiLp.sub_apply, allOnes_apply] using (hcomp i).2.2.2.2
  · rintro ⟨sig, hkkt⟩
    rw [isKKTSPOLin_iff] at hkkt
    rcases hkkt with ⟨hstat, hy_eq, hlam, hg, hlimg, hh0, hxy, hsig, hy1, hsy⟩
    rw [isKKTSPOSq_iff]
    refine ⟨hstat, ?_, hlam, hg, hlimg, hh0, hxy⟩
    ext i
    have hc := (comp_equiv_kkt hρ).1 ⟨by
      have h1 := eucl_coord hy_eq i
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, allOnes_apply, smul_eq_mul,
        hadamard_apply, PiLp.zero_apply] at h1
      rw [show -(ρ * 1) + gam i * xStar i + sig i = -ρ + gam i * xStar i + sig i by ring] at h1
      exact h1, hadamard_eq_zero_iff.1 hxy i, hsig i, hy1 i, by
      have h3 := hadamard_eq_zero_iff.1 hsy i
      simpa [PiLp.sub_apply, allOnes_apply] using h3⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, allOnes_apply,
      smul_eq_mul, hadamard_apply, PiLp.zero_apply]
    exact hc.1

end EquivKKT

/-! ### 2. S-Stationarity (Definition 4.2) and Equivalence with Smooth KKT Systems (Theorem 4.3) -/

section SStationarity

/-- **Definition 4.2**: Strong stationarity (`S`-stationarity,
system `\label{SS}`) condition for `(SPO)` at `x*` with explicit multipliers `(λ*, μ*)`. -/
def IsSStationaryWith {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ i : Fin n, i ∉ zeroIndexSet xStar →
    ∇ (fun z ↦ lagrangianSP f g h z lam mu) xStar i = 0) ∧
  (∀ j : Fin m, 0 ≤ lam j) ∧ (∀ j : Fin m, g xStar j ≤ 0) ∧
  hadamard lam (g xStar) = 0 ∧ h xStar = 0

/-- Componentwise characterization of `IsSStationaryWith`. -/
@[grind =] theorem isSStationaryWith_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    IsSStationaryWith f g h xStar lam mu ↔
      (∀ i : Fin n, i ∉ zeroIndexSet xStar →
        ∇ (fun z ↦ lagrangianSP f g h z lam mu) xStar i = 0) ∧
      (∀ j : Fin m, 0 ≤ lam j) ∧ (∀ j : Fin m, g xStar j ≤ 0) ∧
      hadamard lam (g xStar) = 0 ∧ h xStar = 0 := by rfl

/-- **Definition 4.2**: A point `x*` is S-stationary (strongly
stationary) for `(SPO)` if there exist multipliers `(λ*, μ*)` satisfying `IsSStationaryWith`. -/
def IsSStationary {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
    IsSStationaryWith f g h xStar lam mu

/-- Existential characterization of `IsSStationary`. -/
@[grind =] theorem isSStationary_iff {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsSStationary f g h xStar ↔
      ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p)),
        IsSStationaryWith f g h xStar lam mu := by rfl

/-- **Theorem 4.3 (`\label{Thm:EquivStat}`, fixed-multiplier `(SPOsq)` canonical form)**:
`(x*, λ*, μ*)` satisfies `IsSStationaryWith` if and only if `(x*, optY x*, λ*, μ*, optGamma ...)`
is a KKT point of `(SPOsq)`. -/
theorem isSStationaryWith_iff_isKKTSPOSq_opt {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    IsSStationaryWith f g h xStar lam mu ↔
      IsKKTSPOSq f g h ρ xStar (optY xStar) lam mu (optGamma f g h ρ xStar lam mu) := by
  classical
  rw [isSStationaryWith_iff, isKKTSPOSq_iff]
  constructor
  · rintro ⟨hgrad, hlam, hg, hlimg, hh0⟩
    refine ⟨?_, ?_, hlam, hg, hlimg, hh0, hadamard_optY xStar⟩
    · ext i
      rw [PiLp.add_apply, hadamard_apply, optGamma_apply, optY_apply, PiLp.zero_apply]
      by_cases hx : xStar i = 0
      · rw [ite_eq_left hx, ite_eq_left hx]; ring
      · rw [ite_eq_right hx, ite_eq_right hx, mul_zero, add_zero]
        exact hgrad i (mt mem_zeroIndexSet_iff.1 hx)
    · ext i
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, allOnes_apply, smul_eq_mul,
        hadamard_apply, optY_apply, optGamma_apply, PiLp.zero_apply]
      by_cases hx : xStar i = 0
      · rw [ite_eq_left hx, ite_eq_left hx, hx]; ring
      · rw [ite_eq_right hx, ite_eq_right hx, div_mul_cancel₀ _ hx]; ring
  · rintro ⟨hgrad, _, hlam, hg, hlimg, hh0, _⟩
    refine ⟨fun i hi ↦ ?_, hlam, hg, hlimg, hh0⟩
    have hx : xStar i ≠ 0 := mt mem_zeroIndexSet_iff.2 hi
    have h0 := eucl_coord hgrad i
    rw [PiLp.add_apply, hadamard_apply, optY_apply, ite_eq_right hx, PiLp.zero_apply,
      mul_zero, add_zero] at h0
    exact h0

/-- **Theorem 4.3 (`\label{Thm:EquivStat}`, fixed-multiplier `(SPOsq)` equivalence)**: For `ρ > 0`,
`IsSStationaryWith` holds at `(x*, λ*, μ*)` if and only if there exist `(y*, γ*)` making
`(x*, y*, λ*, μ*, γ*)` a KKT point of `(SPOsq)`. -/
theorem isSStationaryWith_iff_isKKTSPOSq {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : 0 < ρ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    IsSStationaryWith f g h xStar lam mu ↔
      ∃ yStar gam : EuclideanSpace ℝ (Fin n),
        IsKKTSPOSq f g h ρ xStar yStar lam mu gam := by
  constructor
  · intro hs
    exact ⟨optY xStar, optGamma f g h ρ xStar lam mu,
      (isSStationaryWith_iff_isKKTSPOSq_opt f g h ρ xStar lam mu).1 hs⟩
  · rintro ⟨yStar, gam, hkkt⟩
    obtain ⟨rfl, rfl⟩ := eq_opt_of_isKKTSPOSq hρ hkkt
    exact (isSStationaryWith_iff_isKKTSPOSq_opt f g h ρ xStar lam mu).2 hkkt

/-- **Theorem 4.3 (`\label{Thm:EquivStat}`, fixed-multiplier `(SPOlin)` equivalence)**: For `ρ > 0`,
`IsSStationaryWith` holds at `(x*, λ*, μ*)` if and only if there exist `(y*, γ*, σ*)` making
`(x*, y*, λ*, μ*, γ*, σ*)` a KKT point of `(SPOlin)`. -/
theorem isSStationaryWith_iff_isKKTSPOLin {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : 0 < ρ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    IsSStationaryWith f g h xStar lam mu ↔
      ∃ yStar gam sig : EuclideanSpace ℝ (Fin n),
        IsKKTSPOLin f g h ρ xStar yStar lam mu gam sig := by
  constructor
  · intro hs
    obtain ⟨yStar, gam, hsq⟩ := (isSStationaryWith_iff_isKKTSPOSq f g h hρ xStar lam mu).1 hs
    obtain ⟨sig, hlin⟩ := (isKKTSPOSq_iff_exists_isKKTSPOLin hρ).1 hsq
    exact ⟨yStar, gam, sig, hlin⟩
  · rintro ⟨yStar, gam, sig, hlin⟩
    exact (isSStationaryWith_iff_isKKTSPOSq f g h hρ xStar lam mu).2
      ⟨yStar, gam, (isKKTSPOSq_iff_exists_isKKTSPOLin hρ).2 ⟨sig, hlin⟩⟩

/-- **Theorem 4.3 (`\label{Thm:EquivStat}`, `(i) ↔ (ii)`)**: Equivalence of S-Stationary and
`(SPOlin)` KKT Points: for `ρ > 0`, `x*` is S-stationary for `(SPO)` if and only if
`(x*, y*, λ*, μ*, γ*, σ*)` is a KKT point of `(SPOlin)` for some `(y*, λ*, μ*, γ*, σ*)`. -/
theorem isSStationary_iff_exists_isKKTSPOLin {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : 0 < ρ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsSStationary f g h xStar ↔
      ∃ yStar lam mu gam sig, IsKKTSPOLin f g h ρ xStar yStar lam mu gam sig := by
  simp only [isSStationary_iff]
  constructor
  · rintro ⟨lam, mu, hs⟩
    obtain ⟨yStar, gam, sig, hkkt⟩ := (isSStationaryWith_iff_isKKTSPOLin f g h hρ xStar lam mu).1 hs
    exact ⟨yStar, lam, mu, gam, sig, hkkt⟩
  · rintro ⟨yStar, lam, mu, gam, sig, hkkt⟩
    exact ⟨lam, mu, (isSStationaryWith_iff_isKKTSPOLin f g h hρ xStar lam mu).2
      ⟨yStar, gam, sig, hkkt⟩⟩

/-- **Theorem 4.3 (`\label{Thm:EquivStat}`, `(i) ↔ (iii)`)**: Equivalence of S-Stationary and
`(SPOsq)` KKT Points: for `ρ > 0`, `x*` is S-stationary for `(SPO)` if and only if
`(x*, y*, λ*, μ*, γ*)` is a KKT point of `(SPOsq)` for some `(y*, λ*, μ*, γ*)`. -/
theorem isSStationary_iff_exists_isKKTSPOSq {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : 0 < ρ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsSStationary f g h xStar ↔
      ∃ yStar lam mu gam, IsKKTSPOSq f g h ρ xStar yStar lam mu gam := by
  simp only [isSStationary_iff]
  constructor
  · rintro ⟨lam, mu, hs⟩
    obtain ⟨yStar, gam, hkkt⟩ := (isSStationaryWith_iff_isKKTSPOSq f g h hρ xStar lam mu).1 hs
    exact ⟨yStar, lam, mu, gam, hkkt⟩
  · rintro ⟨yStar, lam, mu, gam, hkkt⟩
    exact ⟨lam, mu, (isSStationaryWith_iff_isKKTSPOSq f g h hρ xStar lam mu).2 ⟨yStar, gam, hkkt⟩⟩

/-- **Theorem 4.3 (`\label{Thm:EquivStat}`, fixed-multiplier `TFAE`)**: For `ρ > 0` and fixed
multipliers `(λ*, μ*)`, S-stationarity of `x*`, KKT satisfaction for `(SPOlin)`, and KKT
satisfaction for `(SPOsq)` are equivalent. -/
theorem isSStationaryWith_tfae {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : 0 < ρ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    [IsSStationaryWith f g h xStar lam mu,
      ∃ yStar gam sig : EuclideanSpace ℝ (Fin n),
        IsKKTSPOLin f g h ρ xStar yStar lam mu gam sig,
      ∃ yStar gam : EuclideanSpace ℝ (Fin n),
        IsKKTSPOSq f g h ρ xStar yStar lam mu gam].TFAE := by
  have h12 := isSStationaryWith_iff_isKKTSPOLin f g h hρ xStar lam mu
  have h13 := isSStationaryWith_iff_isKKTSPOSq f g h hρ xStar lam mu
  exact (List.tfae_cons List.mem_cons_self).2
    ⟨h12, (List.tfae_cons List.mem_cons_self).2 ⟨h12.symm.trans h13, List.tfae_singleton _⟩⟩

/-- **Theorem 4.3 (`\label{Thm:EquivStat}`, full `TFAE`)**: For `ρ > 0`, S-stationarity of `x*`,
KKT satisfaction for `(SPOlin)`, and KKT satisfaction for `(SPOsq)` are equivalent, with
`(y*, γ*, σ*)` depending uniquely on `(x*, λ*, μ*)`. -/
theorem isSStationary_tfae {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) {ρ : ℝ} (hρ : 0 < ρ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    [IsSStationary f g h xStar,
      ∃ lam mu yStar gam sig,
        IsKKTSPOLin f g h ρ xStar yStar lam mu gam sig ∧
          yStar = optY xStar ∧ gam = optGamma f g h ρ xStar lam mu ∧
          sig = optSigma ρ xStar,
      ∃ lam mu yStar gam,
        IsKKTSPOSq f g h ρ xStar yStar lam mu gam ∧
          yStar = optY xStar ∧ gam = optGamma f g h ρ xStar lam mu].TFAE := by
  have h12 : IsSStationary f g h xStar ↔
      ∃ lam mu yStar gam sig,
        IsKKTSPOLin f g h ρ xStar yStar lam mu gam sig ∧
          yStar = optY xStar ∧ gam = optGamma f g h ρ xStar lam mu ∧
          sig = optSigma ρ xStar := by
    rw [isSStationary_iff]
    constructor
    · rintro ⟨lam, mu, hs⟩
      obtain ⟨yStar, gam, sig, hkkt⟩ :=
        (isSStationaryWith_iff_isKKTSPOLin f g h hρ xStar lam mu).1 hs
      obtain ⟨hy, hgam, hsig⟩ := eq_opt_of_isKKTSPOLin hρ hkkt
      exact ⟨lam, mu, yStar, gam, sig, hkkt, hy, hgam, hsig⟩
    · rintro ⟨lam, mu, yStar, gam, sig, hkkt, -⟩
      exact ⟨lam, mu, (isSStationaryWith_iff_isKKTSPOLin f g h hρ xStar lam mu).2
        ⟨yStar, gam, sig, hkkt⟩⟩
  have h13 : IsSStationary f g h xStar ↔
      ∃ lam mu yStar gam,
        IsKKTSPOSq f g h ρ xStar yStar lam mu gam ∧
          yStar = optY xStar ∧ gam = optGamma f g h ρ xStar lam mu := by
    rw [isSStationary_iff]
    constructor
    · rintro ⟨lam, mu, hs⟩
      obtain ⟨yStar, gam, hkkt⟩ := (isSStationaryWith_iff_isKKTSPOSq f g h hρ xStar lam mu).1 hs
      obtain ⟨hy, hgam⟩ := eq_opt_of_isKKTSPOSq hρ hkkt
      exact ⟨lam, mu, yStar, gam, hkkt, hy, hgam⟩
    · rintro ⟨lam, mu, yStar, gam, hkkt, -⟩
      exact ⟨lam, mu, (isSStationaryWith_iff_isKKTSPOSq f g h hρ xStar lam mu).2
        ⟨yStar, gam, hkkt⟩⟩
  exact (List.tfae_cons List.mem_cons_self).2
    ⟨h12, (List.tfae_cons List.mem_cons_self).2 ⟨h12.symm.trans h13, List.tfae_singleton _⟩⟩

private lemma gradient_coord_eq_single {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) x = EuclideanSpace.single j (1 : ℝ) := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  ext v
  simp only [gradient, LinearIsometryEquiv.apply_symm_apply,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, one_mul,
    conj_trivial]
  exact congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L v)
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.fderiv

private lemma gradient_neg_fun {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z ↦ -φ z) x = -∇ φ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  simp only [gradient, LinearIsometryEquiv.apply_symm_apply, map_neg]
  exact fderiv_neg

private lemma tightenedNLP_gradient_eq {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    {xStar : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (nu : {i : Fin n // xStar i = 0} → ℝ)
    (hf : DifferentiableAt ℝ f xStar) (hg : DifferentiableAt ℝ g xStar)
    (hh : DifferentiableAt ℝ h xStar) :
    ∇ (fun z ↦ (tightenedNLP f g h xStar).lagrangian z (Sum.elim (-mu.ofLp) nu) lam.ofLp) xStar =
      ∇ (fun z ↦ lagrangianSP f g h z lam mu) xStar -
        ∑ i : {i : Fin n // xStar i = 0}, nu i • EuclideanSpace.single i.1 (1 : ℝ) := by
  have heq := (tightenedNLP f g h xStar).gradient_lagrangian (Sum.elim (-mu.ofLp) nu) lam.ofLp
    (by simp only [tightenedNLP_obj]; exact hf)
    (fun r ↦ match r with
      | Sum.inl k => by
        simp only [tightenedNLP_eqCon_inl]
        exact differentiableAt_euclidean_iff.1 hh k
      | Sum.inr i => by
        simp only [tightenedNLP_eqCon_inr]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i.1).differentiableAt)
    (fun j ↦ by
      simp only [tightenedNLP_ineqCon]
      exact (differentiableAt_euclidean_iff.1 hg j).neg)
  rw [heq, gradient_lagrangianSP lam mu hf hg hh]
  simp only [tightenedNLP_obj, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    tightenedNLP_eqCon_inl, tightenedNLP_eqCon_inr, tightenedNLP_ineqCon, Pi.neg_apply, neg_smul,
    Finset.sum_neg_distrib, gradient_coord_eq_single, gradient_neg_fun, smul_neg]
  abel

/-- **Section 4 (`\eqref{Eq:TNLP}`, `PaperUmformulierung.tex:917–922`)**:
Equivalence between `IsSStationaryWith` for `(SPO)` and standard KKT points of the tightened
nonlinear program `tightenedNLP`. -/
theorem isSStationaryWith_iff_tightenedNLP {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} (hf : DifferentiableAt ℝ f xStar)
    (hg : DifferentiableAt ℝ g xStar) (hh : DifferentiableAt ℝ h xStar) :
    IsSStationaryWith f g h xStar lam mu ↔
      ∃ nu : {i : Fin n // xStar i = 0} → ℝ,
        (tightenedNLP f g h xStar).IsKKTPoint xStar (Sum.elim (-mu.ofLp) nu) lam.ofLp := by
  classical
  have htnlp (nu : {i : Fin n // xStar i = 0} → ℝ) :=
    (tightenedNLP f g h xStar).isKKTPoint_iff_gradient_lagrangian (x := xStar)
      (Sum.elim (-mu.ofLp) nu) lam.ofLp (by simp only [tightenedNLP_obj]; exact hf)
      (fun r ↦ match r with
        | Sum.inl k => by
          simp only [tightenedNLP_eqCon_inl]
          exact differentiableAt_euclidean_iff.1 hh k
        | Sum.inr i => by
          simp only [tightenedNLP_eqCon_inr]
          exact (EuclideanSpace.proj (𝕜 := ℝ) i.1).differentiableAt)
      (fun j ↦ by
        simp only [tightenedNLP_ineqCon]
        exact (differentiableAt_euclidean_iff.1 hg j).neg)
  rw [isSStationaryWith_iff]
  constructor
  · rintro ⟨hgrad, hlam, hg_le, hlimg, hh0⟩
    let nu : {i : Fin n // xStar i = 0} → ℝ :=
      fun i ↦ ∇ (fun z ↦ lagrangianSP f g h z lam mu) xStar i.1
    refine ⟨nu, (htnlp nu).2 ⟨(Optimization.NonlinearProgram.isFeasible_iff _ _).2
        ⟨fun r ↦ match r with
          | Sum.inl k => by simp only [tightenedNLP_eqCon_inl]; rw [hh0]; rfl
          | Sum.inr i => by simp only [tightenedNLP_eqCon_inr]; exact i.2,
          fun j ↦ by simp only [tightenedNLP_ineqCon]; exact neg_nonneg.2 (hg_le j)⟩,
      hlam, fun j ↦ by
        have hj := hadamard_eq_zero_iff.1 hlimg j
        simp only [tightenedNLP_ineqCon, mul_neg, neg_eq_zero]
        exact hj, ?_⟩⟩
    rw [tightenedNLP_gradient_eq f g h lam mu nu hf hg hh, sub_eq_zero]
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, nu]
    by_cases hi : xStar i = 0
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hb
        have hbi : i ≠ b.1 := fun heq ↦ hb (Subtype.ext heq.symm)
        simp [hbi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_zero fun j _ ↦ by
        have hji : i ≠ j.1 := fun heq ↦ hi (heq ▸ j.2)
        simp [hji]]
      exact hgrad i (mt mem_zeroIndexSet_iff.1 hi)
  · rintro ⟨nu, hkkt⟩
    rw [htnlp nu, Optimization.NonlinearProgram.isFeasible_iff] at hkkt
    rcases hkkt with ⟨⟨heq, hineq⟩, hlam, hcomp, hgrad⟩
    rw [tightenedNLP_gradient_eq f g h lam mu nu hf hg hh, sub_eq_zero] at hgrad
    refine ⟨fun i hi ↦ ?_, hlam, fun j ↦ neg_nonneg.1 (by simpa using hineq j),
      hadamard_eq_zero_iff.2 fun j ↦ by
        have hj := hcomp j; simp only [tightenedNLP_ineqCon, mul_neg, neg_eq_zero] at hj; exact hj,
      by ext k; exact by simpa using heq (Sum.inl k)⟩
    have h0 := eucl_coord hgrad i
    have hsum : (∑ j : {j : Fin n // xStar j = 0},
        nu j • EuclideanSpace.single j.1 (1 : ℝ)) i = 0 := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hji : i ≠ j.1 := fun heq ↦ hi (mem_zeroIndexSet_iff.2 (heq ▸ j.2))
        simp [hji]
    rw [hsum] at h0
    exact h0

end SStationarity

/-! ### 3. Sparse LICQ (Definition 4.4) and Equivalence with Smooth NLP LICQ (Theorem 4.5) -/

section SparseLICQ

/-- **Definition 4.4 (Sparse LICQ / `SP-LICQ`, `PaperUmformulierung.tex:906–914`)**: A feasible
point `x*` satisfies sparse LICQ (`SP-LICQ`) if the vectors `∇ h_k(x*)` (`k : Fin p`), `e_i`
(`i ∈ zeroIndexSet x*`), and `∇ g_j(x*)` (`j ∈ activeIneqSet g x*`) are linearly independent. -/
def HasSPLICQ {n m p : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ
    (Sum.elim
      (Sum.elim (fun k : Fin p ↦ ∇ (fun x ↦ h x k) xStar)
        (fun i : {i : Fin n // i ∈ zeroIndexSet xStar} ↦ EuclideanSpace.single i.1 (1 : ℝ)))
      (fun j : {j : Fin m // j ∈ activeIneqSet g xStar} ↦ ∇ (fun x ↦ g x j.1) xStar))

/-- Linear-independence characterization of `HasSPLICQ`. -/
@[grind =] theorem hasSPLICQ_iff {n m p : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    HasSPLICQ g h xStar ↔
      LinearIndependent ℝ
        (Sum.elim
          (Sum.elim (fun k : Fin p ↦ ∇ (fun x ↦ h x k) xStar)
            (fun i : {i : Fin n // i ∈ zeroIndexSet xStar} ↦ EuclideanSpace.single i.1 (1 : ℝ)))
          (fun j : {j : Fin m // j ∈ activeIneqSet g xStar} ↦ ∇ (fun x ↦ g x j.1) xStar)) := by
  rfl

private lemma fderiv_coord_eq_toDual_single {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single i (1 : ℝ)) := by
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, one_mul,
    conj_trivial]
  exact congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L v)
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv

private lemma sum_subtype_eq_sum_of_zero {ι M : Type*} [AddCommMonoid M] [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (f : ι → M) (hf : ∀ i, ¬P i → f i = 0) :
    ∑ i : {i : ι // P i}, f i.1 = ∑ i : ι, f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬P i), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hf i (Finset.mem_filter.1 hi).2
  rw [h0, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp) f).symm

/-- Explicit linear-combination characterization of `HasSPLICQ`: vanishing of a linear
combination of `∇ h_k(x*)`, unit vectors `e_i` supported on `zeroIndexSet x*`, and
`∇ g_j(x*)` supported on `activeIneqSet g x*` forces all coefficients to vanish. -/
theorem hasSPLICQ_iff_forall_sum_eq_zero {n m p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    HasSPLICQ g h xStar ↔
      ∀ (mu : Fin p → ℝ) (nu : Fin n → ℝ) (lam : Fin m → ℝ),
        (∀ i : Fin n, i ∉ zeroIndexSet xStar → nu i = 0) →
        (∀ j : Fin m, j ∉ activeIneqSet g xStar → lam j = 0) →
        (∑ k : Fin p, mu k • ∇ (fun x ↦ h x k) xStar) +
          (∑ i : Fin n, nu i • EuclideanSpace.single i (1 : ℝ)) +
          (∑ j : Fin m, lam j • ∇ (fun x ↦ g x j) xStar) = 0 →
        mu = 0 ∧ nu = 0 ∧ lam = 0 := by
  classical
  rw [hasSPLICQ_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hlicq mu nu lam hnu hlam hsum
    let c : (Fin p ⊕ {i : Fin n // i ∈ zeroIndexSet xStar}) ⊕
        {j : Fin m // j ∈ activeIneqSet g xStar} → ℝ :=
      Sum.elim (Sum.elim mu (fun i ↦ nu i.1)) (fun j ↦ lam j.1)
    have hsum_c : ∑ r, c r •
        (Sum.elim
          (Sum.elim (fun k : Fin p ↦ ∇ (fun x ↦ h x k) xStar)
            (fun i : {i : Fin n // i ∈ zeroIndexSet xStar} ↦ EuclideanSpace.single i.1 (1 : ℝ)))
          (fun j : {j : Fin m // j ∈ activeIneqSet g xStar} ↦ ∇ (fun x ↦ g x j.1) xStar)) r =
        0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hnu_eq := sum_subtype_eq_sum_of_zero (· ∈ zeroIndexSet xStar)
        (fun i ↦ nu i • EuclideanSpace.single i (1 : ℝ)) fun i hi ↦ by rw [hnu i hi, zero_smul]
      have hlam_eq := sum_subtype_eq_sum_of_zero (· ∈ activeIneqSet g xStar)
        (fun j ↦ lam j • ∇ (fun x ↦ g x j) xStar) fun j hj ↦ by rw [hlam j hj, zero_smul]
      simpa only [c, Sum.elim_inl, Sum.elim_inr, hnu_eq, hlam_eq] using hsum
    have hc := hlicq c hsum_c
    refine ⟨funext fun k ↦ hc (Sum.inl (Sum.inl k)),
      funext fun i ↦ if hi : i ∈ zeroIndexSet xStar then hc (Sum.inl (Sum.inr ⟨i, hi⟩))
        else hnu i hi,
      funext fun j ↦ if hj : j ∈ activeIneqSet g xStar then hc (Sum.inr ⟨j, hj⟩) else hlam j hj⟩
  · intro hall c hcsum
    let mu : Fin p → ℝ := fun k ↦ c (Sum.inl (Sum.inl k))
    let nu : Fin n → ℝ := fun i ↦ if hi : i ∈ zeroIndexSet xStar then c (Sum.inl (Sum.inr ⟨i, hi⟩))
      else 0
    let lam : Fin m → ℝ := fun j ↦ if hj : j ∈ activeIneqSet g xStar then c (Sum.inr ⟨j, hj⟩)
      else 0
    have hnu : ∀ i, i ∉ zeroIndexSet xStar → nu i = 0 := fun i hi ↦ by
      simp only [nu]; exact dite_eq_right hi
    have hlam : ∀ j, j ∉ activeIneqSet g xStar → lam j = 0 := fun j hj ↦ by
      simp only [lam]; exact dite_eq_right hj
    have hnu_eq := sum_subtype_eq_sum_of_zero (· ∈ zeroIndexSet xStar)
      (fun i ↦ nu i • EuclideanSpace.single i (1 : ℝ)) fun i hi ↦ by rw [hnu i hi, zero_smul]
    have hlam_eq := sum_subtype_eq_sum_of_zero (· ∈ activeIneqSet g xStar)
      (fun j ↦ lam j • ∇ (fun x ↦ g x j) xStar) fun j hj ↦ by rw [hlam j hj, zero_smul]
    have hsum' : (∑ k : Fin p, mu k • ∇ (fun x ↦ h x k) xStar) +
        (∑ i : Fin n, nu i • EuclideanSpace.single i (1 : ℝ)) +
        (∑ j : Fin m, lam j • ∇ (fun x ↦ g x j) xStar) = 0 := by
      rw [← hnu_eq, ← hlam_eq]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hcsum
      simpa only [mu, nu, lam, dite_eq_left, Subtype.coe_prop, Sum.elim_inl, Sum.elim_inr] using
        hcsum
    obtain ⟨h1, h2, h3⟩ := hall mu nu lam hnu hlam hsum'
    rintro ((k | i) | j)
    · exact congr_fun h1 k
    · have hi' := congr_fun h2 i.1
      simp only [nu] at hi'
      rwa [dite_eq_left i.2] at hi'
    · have hj' := congr_fun h3 j.1
      simp only [lam] at hj'
      rwa [dite_eq_left j.2] at hj'

private lemma toDual_single_eq_fderiv {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) x :=
  (fderiv_coord_eq_toDual_single i x).symm

private lemma toDual_grad_eq_fderiv {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ φ x) = fderiv ℝ φ x := by
  simp [gradient]

private lemma fderiv_prod_fst_comp {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ xStar) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ φ z.1) (xStar, yStar) =
      (fderiv ℝ φ xStar).comp (ContinuousLinearMap.fst ℝ _ _) :=
  (hφ.hasFDerivAt.comp (xStar, yStar)
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).hasFDerivAt).fderiv

private lemma fderiv_prod_fst_zero_snd {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar yStar v : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ xStar) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ φ z.1)
      (xStar, yStar) (0, v) = 0 := by
  rw [fderiv_prod_fst_comp hφ]; simp

private lemma fderiv_prod_neg_fst_zero_snd {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar yStar v : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ xStar) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ -φ z.1)
      (xStar, yStar) (0, v) = 0 := by
  have h1 : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ -φ z.1) =
      fun z ↦ (-φ) z.1 := rfl
  rw [h1, fderiv_prod_fst_comp hφ.neg]; simp

/-- **Section 4 (`\eqref{Eq:TNLP}`, `PaperUmformulierung.tex:917–922`)**:
Equivalence between `HasSPLICQ` and standard LICQ of the tightened nonlinear program
`tightenedNLP`. -/
theorem hasSPLICQ_iff_tightenedNLP {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    HasSPLICQ g h xStar ↔ (tightenedNLP f g h xStar).HasLICQ xStar := by
  classical
  let P := tightenedNLP f g h xStar
  rw [hasSPLICQ_iff_forall_sum_eq_zero, P.hasLICQ_iff_forall_sum_eq_zero xStar]
  have hact_iff (j : Fin m) : j ∈ P.activeSet xStar ↔ j ∈ activeIneqSet g xStar := by
    simp [P, Optimization.NonlinearProgram.mem_activeSet_iff]
  have hneg (j : Fin m) : fderiv ℝ (P.ineqCon j) xStar = -(fderiv ℝ (fun x ↦ g x j) xStar) := by
    simp only [P, tightenedNLP_ineqCon]; exact fderiv_neg
  let toD := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  constructor
  · intro hsp mu lam hzero hsum
    let mu' : Fin p → ℝ := fun k ↦ mu (Sum.inl k)
    let nu' : Fin n → ℝ := fun i ↦ if hi : xStar i = 0 then mu (Sum.inr ⟨i, hi⟩) else 0
    have hnu_eq := sum_subtype_eq_sum_of_zero (fun i : Fin n ↦ xStar i = 0)
      (fun i ↦ nu' i • fderiv ℝ (fun z ↦ z i) xStar) fun i hi ↦ by
        rw [show nu' i = 0 from dite_eq_right hi, zero_smul]
    have hsum_dual : toD ((∑ k : Fin p, mu' k • ∇ (fun x ↦ h x k) xStar) +
        (∑ i : Fin n, nu' i • EuclideanSpace.single i (1 : ℝ)) +
        (∑ j : Fin m, (-lam j) • ∇ (fun x ↦ g x j) xStar)) = 0 := by
      simp only [toD, map_add, map_sum, map_smul, toDual_grad_eq_fderiv,
        toDual_single_eq_fderiv _ xStar]
      rw [← hnu_eq]
      have hlam_eq : ∑ j : Fin m, (-lam j) • fderiv ℝ (fun x ↦ g x j) xStar =
          ∑ j : Fin m, lam j • fderiv ℝ (P.ineqCon j) xStar :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hneg j, smul_neg, neg_smul]
      rw [hlam_eq, add_assoc]
      have hsum' := hsum
      simp only [P, Fintype.sum_sum_type, tightenedNLP_eqCon_inl, tightenedNLP_eqCon_inr] at hsum'
      have hmu_eq : ∑ i : {i : Fin n // xStar i = 0},
          nu' i.1 • fderiv ℝ (fun z ↦ z i.1) xStar =
          ∑ i : {i : Fin n // xStar i = 0},
            mu (Sum.inr i) • fderiv ℝ (fun z ↦ z i.1) xStar :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [show nu' i.1 = mu (Sum.inr i) from dite_eq_left i.2]
      rw [hmu_eq, ← add_assoc]
      exact hsum'
    have hsp' := hsp mu' nu' (-lam) (fun i hi ↦ dite_eq_right (mt mem_zeroIndexSet_iff.2 hi))
      (fun j hj ↦ by simp [hzero j ((hact_iff j).not.2 hj)])
      (toD.injective (by simpa using hsum_dual))
    refine ⟨funext fun r ↦ match r with
      | Sum.inl k => congr_fun hsp'.1 k
      | Sum.inr i => by
        have hi' := congr_fun hsp'.2.1 i.1
        rwa [show nu' i.1 = mu (Sum.inr i) from dite_eq_left i.2] at hi',
      funext fun j ↦ neg_eq_zero.1 (congr_fun hsp'.2.2 j)⟩
  · intro hlicq mu nu lam hnu hlam hsum
    let mu' : Fin p ⊕ {i : Fin n // xStar i = 0} → ℝ := Sum.elim mu (fun i ↦ nu i.1)
    have hnu_eq := sum_subtype_eq_sum_of_zero (fun i : Fin n ↦ xStar i = 0)
      (fun i ↦ nu i • fderiv ℝ (fun z ↦ z i) xStar) fun i hi ↦ by
        rw [hnu i (mt mem_zeroIndexSet_iff.1 hi), zero_smul]
    have hsum' : (∑ i, mu' i • fderiv ℝ (P.eqCon i) xStar) +
        (∑ j, (-lam) j • fderiv ℝ (P.ineqCon j) xStar) = 0 := by
      have hd := congr_arg toD hsum
      simp only [toD, map_add, map_sum, map_smul, map_zero, toDual_grad_eq_fderiv,
        toDual_single_eq_fderiv _ xStar] at hd
      rw [← hnu_eq] at hd
      have hlam_eq : ∑ j : Fin m, (-lam) j • fderiv ℝ (P.ineqCon j) xStar =
          ∑ j : Fin m, lam j • fderiv ℝ (fun x ↦ g x j) xStar :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hneg j, Pi.neg_apply, smul_neg, neg_smul, neg_neg]
      simp only [P, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, tightenedNLP_eqCon_inl,
        tightenedNLP_eqCon_inr, mu', hlam_eq]
      exact hd
    obtain ⟨hmu', hlam'⟩ := hlicq mu' (-lam)
      (fun j hj ↦ by simp [hlam j ((hact_iff j).not.1 hj)]) hsum'
    refine ⟨funext fun k ↦ congr_fun hmu' (Sum.inl k),
      funext fun i ↦ if hi : xStar i = 0 then congr_fun hmu' (Sum.inr ⟨i, hi⟩)
        else hnu i (mt mem_zeroIndexSet_iff.1 hi),
      funext fun j ↦ neg_eq_zero.1 (congr_fun hlam' j)⟩

private lemma fderiv_prod_snd_coord {n : ℕ} (i : Fin n) (xStar yStar : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ 1 - z.2 i)
        (xStar, yStar) =
      -((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)) := by
  have h1 := (hasFDerivAt_const (1 : ℝ) (xStar, yStar)).fun_sub
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (xStar, yStar)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).hasFDerivAt)
  simpa using h1.fderiv

private lemma fderiv_prod_mul_coord {n : ℕ} (i : Fin n) (xStar yStar : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 i * z.2 i)
        (xStar, yStar) =
      yStar i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) +
        xStar i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)) := by
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have h1 : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 i * z.2 i)
      (xStar i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp sndL) +
        yStar i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp fstL)) (xStar, yStar) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (xStar, yStar) fstL.hasFDerivAt).fun_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (xStar, yStar) sndL.hasFDerivAt)
  rw [h1.fderiv, add_comm]

private lemma fderiv_prod_mul_eval_fst {n : ℕ} (i : Fin n)
    (xStar yStar u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 i * z.2 i)
        (xStar, yStar) (u, 0) = yStar i * u i := by
  rw [fderiv_prod_mul_coord]; simp

private lemma fderiv_prod_mul_eval_snd {n : ℕ} (i : Fin n)
    (xStar yStar v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 i * z.2 i)
        (xStar, yStar) (0, v) = xStar i * v i := by
  rw [fderiv_prod_mul_coord]; simp

private lemma fderiv_prod_neg_fst {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ xStar) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ -φ z.1)
        (xStar, yStar) =
      -((fderiv ℝ φ xStar).comp (ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) :=
  ((hφ.hasFDerivAt.comp (xStar, yStar)
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).hasFDerivAt).neg).fderiv

private lemma fderiv_prod_eval_u0 {n m p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {xStar yStar u : EuclideanSpace ℝ (Fin n)} (dmu : Fin p → ℝ) (dgam : Fin n → ℝ)
    (dlam : Fin m → ℝ) (hdg : ∀ j, DifferentiableAt ℝ (fun x ↦ g x j) xStar)
    (hdh : ∀ k, DifferentiableAt ℝ (fun x ↦ h x k) xStar) :
    ((∑ k : Fin p, dmu k • fderiv ℝ (fun z ↦ h z.1 k) (xStar, yStar)) +
      (∑ i : Fin n, dgam i • fderiv ℝ (fun z ↦ z.1 i * z.2 i) (xStar, yStar)) +
      (∑ j : Fin m, dlam j • fderiv ℝ (fun z ↦ -g z.1 j) (xStar, yStar))) (u, 0) =
      ((∑ k : Fin p, dmu k • fderiv ℝ (fun x ↦ h x k) xStar) +
        (∑ i : Fin n, (dgam i * yStar i) •
          fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) xStar) +
        (∑ j : Fin m, (-dlam j) • fderiv ℝ (fun x ↦ g x j) xStar)) u := by
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, fderiv_prod_mul_eval_fst]
  have h1 : ∑ k : Fin p, dmu k * fderiv ℝ (fun z ↦ h z.1 k) (xStar, yStar) (u, 0) =
      ∑ k : Fin p, dmu k * fderiv ℝ (fun x ↦ h x k) xStar u :=
    Finset.sum_congr rfl fun k _ ↦ by rw [fderiv_prod_fst_comp (hdh k)]; rfl
  have h2 : ∑ i : Fin n, dgam i * (yStar i * u i) =
      ∑ i : Fin n, dgam i * yStar i * fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) xStar u :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [fderiv_coord_eq_toDual_single, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul, mul_assoc]
  have h3 : ∑ j : Fin m, dlam j * fderiv ℝ (fun z ↦ -g z.1 j) (xStar, yStar) (u, 0) =
      ∑ j : Fin m, (-dlam j) * fderiv ℝ (fun x ↦ g x j) xStar u :=
    Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_prod_neg_fst (hdg j)]; simp
  rw [h1, h2, h3]

private lemma fderiv_prod_eval_uv_eq {n m p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {xStar yStar u v : EuclideanSpace ℝ (Fin n)} {mu : Fin p → ℝ} {nu : Fin n → ℝ}
    {lam : Fin m → ℝ} (hbi : ∀ i : Fin n, ¬(xStar i = 0 ∧ yStar i = 0))
    (hnu : ∀ i : Fin n, i ∉ zeroIndexSet xStar → nu i = 0)
    (hdg : ∀ j, DifferentiableAt ℝ (fun x ↦ g x j) xStar)
    (hdh : ∀ k, DifferentiableAt ℝ (fun x ↦ h x k) xStar)
    (hsum : (∑ k : Fin p, mu k • ∇ (fun x ↦ h x k) xStar) +
      (∑ i : Fin n, nu i • EuclideanSpace.single i (1 : ℝ)) +
      (∑ j : Fin m, lam j • ∇ (fun x ↦ g x j) xStar) = 0) :
    (∑ k : Fin p, mu k • fderiv ℝ (fun z ↦ h z.1 k) (xStar, yStar)) (u, v) +
      (∑ i : Fin n, (if _ : xStar i = 0 then nu i / yStar i else 0) •
        fderiv ℝ (fun z ↦ z.1 i * z.2 i) (xStar, yStar)) (u, v) +
      (∑ j : Fin m, (-lam j) • fderiv ℝ (fun z ↦ -g z.1 j) (xStar, yStar)) (u, v) = 0 := by
  let toD := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  have hu' := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L u)
    (congr_arg toD hsum)
  simp only [toD, map_add, map_sum, map_smul, map_zero, toDual_grad_eq_fderiv, add_apply,
    sum_apply, smul_apply, smul_eq_mul, zero_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul] at hu'
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have h1 : ∑ k : Fin p, mu k * fderiv ℝ (fun z ↦ h z.1 k) (xStar, yStar) (u, v) =
      ∑ k : Fin p, mu k * fderiv ℝ (fun x ↦ h x k) xStar u :=
    Finset.sum_congr rfl fun k _ ↦ by rw [fderiv_prod_fst_comp (hdh k)]; rfl
  have h2 : ∑ i : Fin n, (if _ : xStar i = 0 then nu i / yStar i else 0) *
      fderiv ℝ (fun z ↦ z.1 i * z.2 i) (xStar, yStar) (u, v) =
      ∑ i : Fin n, nu i * u i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [fderiv_prod_mul_coord]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul]
      by_cases hx : xStar i = 0
      · have hyne : yStar i ≠ 0 := fun hy0 ↦ hbi i ⟨hx, hy0⟩
        rw [dite_eq_left hx, hx, zero_mul, add_zero, ← mul_assoc, div_mul_cancel₀ _ hyne]
      · rw [dite_eq_right hx, hnu i (mt mem_zeroIndexSet_iff.1 hx), zero_mul, zero_mul]
  have h3 : ∑ j : Fin m, (-lam j) * fderiv ℝ (fun z ↦ -g z.1 j) (xStar, yStar) (u, v) =
      ∑ j : Fin m, lam j * fderiv ℝ (fun x ↦ g x j) xStar u :=
    Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_prod_neg_fst (hdg j)]; simp
  rw [h1, h2, h3]
  exact hu'

/-- **Theorem 4.5 (`\label{EquivLICQ}`, `(i) ↔ (ii)`)**: Equivalence of LICQ-type Conditions for
`(SPOlin)`: for `(x*, y*)` feasible for `(SPOlin)` with empty bi-active set
`{i | x*_i = 0 ∧ y*_i = 0}`, `HasSPLICQ` at `x*` is equivalent to standard LICQ of `(SPOlin)` at
`(x*, y*)`. -/
theorem hasSPLICQ_iff_spoLinNLP {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hfeas : spoLinFeasible (constrainedSet g h) xStar yStar)
    (hbi : ∀ i : Fin n, ¬(xStar i = 0 ∧ yStar i = 0))
    (hg : DifferentiableAt ℝ g xStar) (hh : DifferentiableAt ℝ h xStar) :
    HasSPLICQ g h xStar ↔ (spoLinNLP f g h ρ).HasLICQ (xStar, yStar) := by
  classical
  let P := spoLinNLP f g h ρ
  rw [hasSPLICQ_iff_forall_sum_eq_zero, P.hasLICQ_iff_forall_sum_eq_zero (xStar, yStar)]
  let toD := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  have hxy := hadamard_eq_zero_iff.1 (spoLinFeasible_iff.1 hfeas).2.1
  have hdg := differentiableAt_euclidean_iff.1 hg
  have hdh := differentiableAt_euclidean_iff.1 hh
  constructor
  · intro hsp dmu dlam hzero hsum
    have hsplit : (∑ k : Fin p, dmu (Sum.inl k) • fderiv ℝ (fun z ↦ h z.1 k) (xStar, yStar)) +
        (∑ i : Fin n, dmu (Sum.inr i) • fderiv ℝ (fun z ↦ z.1 i * z.2 i) (xStar, yStar)) +
        (∑ j : Fin m, dlam (Sum.inl j) • fderiv ℝ (fun z ↦ -g z.1 j) (xStar, yStar)) +
        (∑ i : Fin n, dlam (Sum.inr i) • fderiv ℝ (fun z ↦ 1 - z.2 i) (xStar, yStar)) = 0 := by
      simp only [P, Fintype.sum_sum_type, spoLinNLP_eqCon_inl,
        spoLinNLP_eqCon_inr, spoLinNLP_ineqCon_inl, spoLinNLP_ineqCon_inr] at hsum
      simpa only [add_assoc] using hsum
    have hsp' := hsp (fun k ↦ dmu (Sum.inl k)) (fun i ↦ dmu (Sum.inr i) * yStar i)
      (fun j ↦ -dlam (Sum.inl j))
      (fun i hi ↦ by simp [(mul_eq_zero.1 (hxy i)).resolve_left (mt mem_zeroIndexSet_iff.2 hi)])
      (fun j hj ↦ by
        have hna : Sum.inl j ∉ P.activeSet (xStar, yStar) := by
          simpa [P, Optimization.NonlinearProgram.mem_activeSet_iff] using hj
        simp [hzero (Sum.inl j) hna])
      (toD.injective (by
        ext u
        simp only [toD, map_add, map_sum, map_smul, toDual_grad_eq_fderiv,
          toDual_single_eq_fderiv _ xStar, map_zero]
        rw [← fderiv_prod_eval_u0 (fun k ↦ dmu (Sum.inl k)) (fun i ↦ dmu (Sum.inr i))
          (fun j ↦ dlam (Sum.inl j)) hdg hdh]
        have h1 := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n)) ↦ L (u, 0)) hsplit
        have hsig0 : (∑ i : Fin n, dlam (Sum.inr i) •
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ 1 - z.2 i)
              (xStar, yStar)) (u, 0) = 0 := by
          simp [fderiv_prod_snd_coord]
        simpa [add_apply, hsig0] using h1))
    have hv (i : Fin n) : dmu (Sum.inr i) * xStar i - dlam (Sum.inr i) = 0 := by
      have h1 := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n)) ↦ L (0, EuclideanSpace.single i (1 : ℝ))) hsplit
      simp only [add_apply, sum_apply, smul_apply, smul_eq_mul,
        fderiv_prod_fst_zero_snd (hdh _), fderiv_prod_neg_fst_zero_snd (hdg _), mul_zero,
        Finset.sum_const_zero, zero_add, fderiv_prod_mul_eval_snd, fderiv_prod_snd_coord,
        neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', PiLp.proj_apply,
        EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, zero_apply] at h1
      simpa [sub_eq_add_neg, mul_neg] using h1
    have hmu_inr (i : Fin n) : dmu (Sum.inr i) = 0 := by
      by_cases hi : xStar i = 0
      · exact (mul_eq_zero.1 (congr_fun hsp'.2.1 i)).resolve_right fun hy0 ↦ hbi i ⟨hi, hy0⟩
      · have hy0 : yStar i = 0 := (mul_eq_zero.1 (hxy i)).resolve_left hi
        have hna : Sum.inr i ∉ P.activeSet (xStar, yStar) := by
          simp [P, Optimization.NonlinearProgram.mem_activeSet_iff, hy0]
        have hvi := hv i
        rw [hzero (Sum.inr i) hna, sub_zero] at hvi
        exact (mul_eq_zero.1 hvi).resolve_right hi
    refine ⟨funext fun r ↦ match r with
        | Sum.inl k => congr_fun hsp'.1 k
        | Sum.inr i => hmu_inr i,
      funext fun r ↦ match r with
        | Sum.inl j => neg_eq_zero.1 (congr_fun hsp'.2.2 j)
        | Sum.inr i => by
          have hvi := hv i
          rw [hmu_inr i, zero_mul, zero_sub, neg_eq_zero] at hvi
          exact hvi⟩
  · intro hlicq mu nu lam hnu hlam hsum
    let dmu : Fin p ⊕ Fin n → ℝ := Sum.elim mu fun i ↦
      if _hi : xStar i = 0 then nu i / yStar i else 0
    let dlam : Fin m ⊕ Fin n → ℝ := Sum.elim (-lam) (fun _ ↦ 0)
    have hsum_prod : (∑ k, dmu k • fderiv ℝ (P.eqCon k) (xStar, yStar)) +
        (∑ j, dlam j • fderiv ℝ (P.ineqCon j) (xStar, yStar)) = 0 := by
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      simp only [P, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, spoLinNLP_eqCon_inl,
        spoLinNLP_eqCon_inr, spoLinNLP_ineqCon_inl, spoLinNLP_ineqCon_inr, dmu, dlam,
        Pi.neg_apply, zero_smul, Finset.sum_const_zero, add_zero, add_apply, zero_apply]
      exact fderiv_prod_eval_uv_eq hbi hnu hdg hdh hsum
    obtain ⟨hdmu0, hdlam0⟩ := hlicq dmu dlam (by
      rintro (j | i) hr
      · exact neg_eq_zero.2 (hlam j fun hm ↦ hr (by
          simpa [P, Optimization.NonlinearProgram.mem_activeSet_iff] using hm))
      · rfl) hsum_prod
    refine ⟨funext fun k ↦ congr_fun hdmu0 (Sum.inl k), funext fun i ↦ ?_,
      funext fun j ↦ neg_eq_zero.1 (congr_fun hdlam0 (Sum.inl j))⟩
    by_cases hx : xStar i = 0
    · have hi' := congr_fun hdmu0 (Sum.inr i)
      simp only [dmu, Sum.elim_inr, hx, ↓reduceDIte, Pi.zero_apply] at hi'
      exact (div_eq_zero_iff.1 hi').resolve_right fun hy0 ↦ hbi i ⟨hx, hy0⟩
    · exact hnu i (mt mem_zeroIndexSet_iff.1 hx)

/-- **Theorem 4.5 (`\label{EquivLICQ}`, `(i) ↔ (iii)`)**: Equivalence of LICQ-type Conditions for
`(SPOsq)`: for `(x*, y*)` feasible for `(SPOsq)` with empty bi-active set
`{i | x*_i = 0 ∧ y*_i = 0}`, `HasSPLICQ` at `x*` is equivalent to standard LICQ of `(SPOsq)` at
`(x*, y*)`. -/
theorem hasSPLICQ_iff_spoSqNLP {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hfeas : spoSqFeasible (constrainedSet g h) xStar yStar)
    (hbi : ∀ i : Fin n, ¬(xStar i = 0 ∧ yStar i = 0))
    (hg : DifferentiableAt ℝ g xStar) (hh : DifferentiableAt ℝ h xStar) :
    HasSPLICQ g h xStar ↔ (spoSqNLP f g h ρ).HasLICQ (xStar, yStar) := by
  classical
  let P := spoSqNLP f g h ρ
  rw [hasSPLICQ_iff_forall_sum_eq_zero, P.hasLICQ_iff_forall_sum_eq_zero (xStar, yStar)]
  let toD := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  have hxy := hadamard_eq_zero_iff.1 (spoSqFeasible_iff.1 hfeas).2
  have hdg := differentiableAt_euclidean_iff.1 hg
  have hdh := differentiableAt_euclidean_iff.1 hh
  constructor
  · intro hsp dmu dlam hzero hsum
    have hsplit : (∑ k : Fin p, dmu (Sum.inl k) • fderiv ℝ (fun z ↦ h z.1 k) (xStar, yStar)) +
        (∑ i : Fin n, dmu (Sum.inr i) • fderiv ℝ (fun z ↦ z.1 i * z.2 i) (xStar, yStar)) +
        (∑ j : Fin m, dlam j • fderiv ℝ (fun z ↦ -g z.1 j) (xStar, yStar)) = 0 := by
      simp only [P, Fintype.sum_sum_type, spoSqNLP_eqCon_inl,
        spoSqNLP_eqCon_inr, spoSqNLP_ineqCon] at hsum
      exact hsum
    have hsp' := hsp (fun k ↦ dmu (Sum.inl k)) (fun i ↦ dmu (Sum.inr i) * yStar i) (-dlam)
      (fun i hi ↦ by simp [(mul_eq_zero.1 (hxy i)).resolve_left (mt mem_zeroIndexSet_iff.2 hi)])
      (fun j hj ↦ by
        have hna : j ∉ P.activeSet (xStar, yStar) := by
          simpa [P, Optimization.NonlinearProgram.mem_activeSet_iff] using hj
        simp [hzero j hna])
      (toD.injective (by
        ext u
        simp only [toD, map_add, map_sum, map_smul, toDual_grad_eq_fderiv,
          toDual_single_eq_fderiv _ xStar, map_zero]
        have hu0 := fderiv_prod_eval_u0 (yStar := yStar) (fun k ↦ dmu (Sum.inl k))
          (fun i ↦ dmu (Sum.inr i)) dlam hdg hdh (u := u)
        change ((∑ k : Fin p, dmu (Sum.inl k) • fderiv ℝ (fun x ↦ h x k) xStar) +
            (∑ i : Fin n, (dmu (Sum.inr i) * yStar i) •
              fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) xStar) +
            (∑ j : Fin m, (-dlam j) • fderiv ℝ (fun x ↦ g x j) xStar)) u = 0
        rw [← hu0]
        exact congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n)) ↦ L (u, 0)) hsplit))
    have hmu_inr (i : Fin n) : dmu (Sum.inr i) = 0 := by
      by_cases hi : xStar i = 0
      · exact (mul_eq_zero.1 (congr_fun hsp'.2.1 i)).resolve_right fun hy0 ↦ hbi i ⟨hi, hy0⟩
      · have h1 := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n)) ↦ L (0, EuclideanSpace.single i (1 : ℝ))) hsplit
        simp only [add_apply, sum_apply, smul_apply, smul_eq_mul,
          fderiv_prod_fst_zero_snd (hdh _), fderiv_prod_neg_fst_zero_snd (hdg _), mul_zero,
          Finset.sum_const_zero, zero_add, add_zero, fderiv_prod_mul_eval_snd,
          EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, zero_apply] at h1
        exact (mul_eq_zero.1 h1).resolve_right hi
    exact ⟨funext fun r ↦ match r with
        | Sum.inl k => congr_fun hsp'.1 k
        | Sum.inr i => hmu_inr i,
      funext fun j ↦ neg_eq_zero.1 (congr_fun hsp'.2.2 j)⟩
  · intro hlicq mu nu lam hnu hlam hsum
    let dmu : Fin p ⊕ Fin n → ℝ := Sum.elim mu fun i ↦
      if _hi : xStar i = 0 then nu i / yStar i else 0
    have hsum_prod : (∑ k, dmu k • fderiv ℝ (P.eqCon k) (xStar, yStar)) +
        (∑ j, (-lam) j • fderiv ℝ (P.ineqCon j) (xStar, yStar)) = 0 := by
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      simp only [P, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, spoSqNLP_eqCon_inl,
        spoSqNLP_eqCon_inr, spoSqNLP_ineqCon, dmu, Pi.neg_apply, add_apply, zero_apply]
      exact fderiv_prod_eval_uv_eq hbi hnu hdg hdh hsum
    obtain ⟨hdmu0, hdlam0⟩ := hlicq dmu (-lam) (fun j hj ↦ by
      simp [hlam j fun hm ↦ hj (by
        simpa [P, Optimization.NonlinearProgram.mem_activeSet_iff] using hm)]) hsum_prod
    refine ⟨funext fun k ↦ congr_fun hdmu0 (Sum.inl k), funext fun i ↦ ?_,
      funext fun j ↦ neg_eq_zero.1 (congr_fun hdlam0 j)⟩
    by_cases hx : xStar i = 0
    · have hi' := congr_fun hdmu0 (Sum.inr i)
      simp only [dmu, Sum.elim_inr, hx, ↓reduceDIte, Pi.zero_apply] at hi'
      exact (div_eq_zero_iff.1 hi').resolve_right fun hy0 ↦ hbi i ⟨hx, hy0⟩
    · exact hnu i (mt mem_zeroIndexSet_iff.1 hx)

/-- **Section 4 Remark (`PaperUmformulierung.tex:966–970`)**: At any KKT point `(x*, y*, ...)` of
`(SPOsq)` with `ρ > 0`, the bi-active set `{i | x*_i = 0 ∧ y*_i = 0}` is empty. -/
theorem biactive_empty_of_isKKTSPOSq {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)}
    (hkkt : IsKKTSPOSq f g h ρ xStar yStar lam mu gam) :
    ∀ i : Fin n, ¬(xStar i = 0 ∧ yStar i = 0) := by
  obtain ⟨rfl, _⟩ := eq_opt_of_isKKTSPOSq hρ hkkt
  rintro i ⟨hxi, hyi⟩
  simp [optY_apply, hxi] at hyi

/-- **Section 4 Remark (`PaperUmformulierung.tex:966–970`)**: At any KKT point `(x*, y*, ...)` of
`(SPOlin)` with `ρ > 0`, the bi-active set `{i | x*_i = 0 ∧ y*_i = 0}` is empty. -/
theorem biactive_empty_of_isKKTSPOLin {n m p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam sig : EuclideanSpace ℝ (Fin n)}
    (hkkt : IsKKTSPOLin f g h ρ xStar yStar lam mu gam sig) :
    ∀ i : Fin n, ¬(xStar i = 0 ∧ yStar i = 0) :=
  biactive_empty_of_isKKTSPOSq hρ ((isKKTSPOSq_iff_exists_isKKTSPOLin hρ).2 ⟨sig, hkkt⟩)

/-- **Theorem 4.5 (`\label{EquivLICQ}`, `TFAE`)**: Equivalence of LICQ-type Conditions: for
`(x*, y*)` feasible for `(SPOlin)` (hence also for `(SPOsq)`) with empty bi-active set
`{i | x*_i = 0 ∧ y*_i = 0}`, `HasSPLICQ` at `x*`, standard LICQ of `(SPOlin)` at `(x*, y*)`, and
standard LICQ of `(SPOsq)` at `(x*, y*)` are equivalent. -/
theorem hasSPLICQ_tfae {n m p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hfeas : spoLinFeasible (constrainedSet g h) xStar yStar)
    (hbi : ∀ i : Fin n, ¬(xStar i = 0 ∧ yStar i = 0))
    (hg : DifferentiableAt ℝ g xStar) (hh : DifferentiableAt ℝ h xStar) :
    [HasSPLICQ g h xStar,
      (spoLinNLP f g h ρ).HasLICQ (xStar, yStar),
      (spoSqNLP f g h ρ).HasLICQ (xStar, yStar)].TFAE := by
  have h12 := hasSPLICQ_iff_spoLinNLP f ρ hfeas hbi hg hh
  have h13 := hasSPLICQ_iff_spoSqNLP f ρ hfeas.spoSqFeasible hbi hg hh
  exact (List.tfae_cons List.mem_cons_self).2
    ⟨h12, (List.tfae_cons List.mem_cons_self).2 ⟨h12.symm.trans h13, List.tfae_singleton _⟩⟩

private lemma spoLinNLP_contDiffAt_components {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f xStar)
    (hg : ContDiffAt ℝ 1 g xStar) (hh : ContDiffAt ℝ 1 h xStar) :
    DifferentiableAt ℝ (spoLinNLP f g h ρ).obj (xStar, yStar) ∧
    (∀ k, ContDiffAt ℝ 1 ((spoLinNLP f g h ρ).eqCon k) (xStar, yStar)) ∧
    (∀ j, ContDiffAt ℝ 1 ((spoLinNLP f g h ρ).ineqCon j) (xStar, yStar)) := by
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  refine ⟨?_, ?_, ?_⟩
  · rw [spoLinNLP_obj]
    simp_rw [spoLinObj_apply]
    change DifferentiableAt ℝ (fun z ↦ f (fstL z) + ρ * ((n : ℝ) - ⟪allOnes n, sndL z⟫_ℝ))
      (xStar, yStar)
    exact (hf.comp _ fstL.differentiableAt).fun_add
      (((differentiableAt_const (n : ℝ)).fun_sub
        ((InnerProductSpace.toDual ℝ _ (allOnes n)).differentiableAt.comp _
          sndL.differentiableAt)).const_mul ρ)
  · rintro (k | i)
    · rw [spoLinNLP_eqCon_inl]
      exact (contDiffAt_euclidean_iff.1 hh k).comp (xStar, yStar) contDiffAt_fst
    · rw [spoLinNLP_eqCon_inr]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar)
        contDiffAt_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar) contDiffAt_snd)
  · rintro (j | i)
    · rw [spoLinNLP_ineqCon_inl]
      exact ((contDiffAt_euclidean_iff.1 hg j).comp (xStar, yStar) contDiffAt_fst).neg
    · rw [spoLinNLP_ineqCon_inr]
      exact contDiffAt_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar) contDiffAt_snd)

private lemma spoLinNLP_isMin_and_kkt {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ constrainedSet g h)
    (hmin : IsLocalMinOn (spoObj f ρ) (constrainedSet g h) xStar)
    (hf : DifferentiableAt ℝ f xStar) (hg : ContDiffAt ℝ 1 g xStar)
    (hh : ContDiffAt ℝ 1 h xStar) (hlicq : HasSPLICQ g h xStar) :
    ∃! pair : (Fin p ⊕ Fin n → ℝ) × (Fin m ⊕ Fin n → ℝ),
      (spoLinNLP f g h ρ).IsKKTPoint (xStar, optY xStar) pair.1 pair.2 := by
  have hf_cont : ContinuousWithinAt f (constrainedSet g h) xStar :=
    hf.continuousAt.continuousWithinAt
  have hmin_lin : IsLocalMinOn (fun z ↦ spoLinObj f ρ z.1 z.2)
      (spoLinFeasibleSet (constrainedSet g h)) (xStar, optY xStar) := by
    obtain ⟨yStar, hfeas, hmin'⟩ := (isLocalMinOn_spoObj_iff_exists_spoLin hρ hf_cont).1 ⟨hx, hmin⟩
    have hy : yStar = optY xStar := eq_optY_of_isLocalMinOn_spoLin hρ hfeas hmin'
    rwa [← hy]
  have hfeas_lin : spoLinFeasible (constrainedSet g h) xStar (optY xStar) :=
    optY_mem_spoLinFeasible hx
  have hbi : ∀ i : Fin n, ¬(xStar i = 0 ∧ optY xStar i = 0) := by
    rintro i ⟨hxi, hyi⟩; simp [optY_apply, hxi] at hyi
  have hlicq_P : (spoLinNLP f g h ρ).HasLICQ (xStar, optY xStar) :=
    (hasSPLICQ_iff_spoLinNLP f ρ hfeas_lin hbi
      (hg.differentiableAt one_ne_zero) (hh.differentiableAt one_ne_zero)).1 hlicq
  obtain ⟨ho_diff, heq_cd, hineq_cd⟩ := spoLinNLP_contDiffAt_components ρ hf hg hh
  have hmin_P : IsLocalMinOn (spoLinNLP f g h ρ).obj (spoLinNLP f g h ρ).feasibleSet
      (xStar, optY xStar) := by
    rw [spoLinNLP_obj, spoLinNLP_feasibleSet_eq]
    exact hmin_lin
  exact (spoLinNLP f g h ρ).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    ((spoLinNLP_isFeasible_iff f g h ρ).2 hfeas_lin) hmin_P ho_diff heq_cd hineq_cd hlicq_P

/-- **Section 4 Corollary (`PaperUmformulierung.tex:972–976`)**: If `HasSPLICQ` holds at a local
minimum `x*` of `(SPO)` with `ρ > 0`, `f` differentiable and `g, h` of class $C^1$ at `x*`, then
`x*` is S-stationary with unique multipliers `(λ*, μ*)`. -/
theorem existsUnique_isSStationaryWith_of_isLocalMinOn_hasSPLICQ {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ constrainedSet g h)
    (hmin : IsLocalMinOn (spoObj f ρ) (constrainedSet g h) xStar)
    (hf : DifferentiableAt ℝ f xStar) (hg : ContDiffAt ℝ 1 g xStar)
    (hh : ContDiffAt ℝ 1 h xStar) (hlicq : HasSPLICQ g h xStar) :
    ∃! pair : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p),
      IsSStationaryWith f g h xStar pair.1 pair.2 := by
  classical
  obtain ⟨⟨μ, lamP⟩, hkkt_P, huniq_P⟩ := spoLinNLP_isMin_and_kkt hρ hx hmin hf hg hh hlicq
  let lam0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ lamP (Sum.inl j)
  let mu0 : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun k ↦ -(μ (Sum.inl k))
  let gam0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ -(μ (Sum.inr i))
  let sig0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ lamP (Sum.inr i)
  have hlamP_eq : lamP = Sum.elim lam0.ofLp sig0.ofLp := by
    ext (j | i) <;> rfl
  have hμ_eq : μ = Sum.elim (-mu0.ofLp) (-gam0.ofLp) := by
    ext (k | i)
    · change μ (Sum.inl k) = -(-(μ (Sum.inl k))); ring
    · change μ (Sum.inr i) = -(-(μ (Sum.inr i))); ring
  have hkkt_lin : IsKKTSPOLin f g h ρ xStar (optY xStar) lam0 mu0 gam0 sig0 :=
    (isKKTSPOLin_iff_nonlinearProgram ρ hf
      (hg.differentiableAt one_ne_zero) (hh.differentiableAt one_ne_zero)).2
      (by rwa [← hμ_eq, ← hlamP_eq])
  refine ⟨(lam0, mu0),
    (isSStationaryWith_iff_isKKTSPOLin f g h hρ xStar lam0 mu0).2
      ⟨optY xStar, gam0, sig0, hkkt_lin⟩,
    fun ⟨lam', mu'⟩ hstat' ↦ ?_⟩
  obtain ⟨y', gam', sig', hkkt'⟩ :=
    (isSStationaryWith_iff_isKKTSPOLin f g h hρ xStar lam' mu').1 hstat'
  obtain ⟨hy', _, _⟩ := eq_opt_of_isKKTSPOLin hρ hkkt'
  subst hy'
  have hkkt_P' : (spoLinNLP f g h ρ).IsKKTPoint (xStar, optY xStar)
      (Sum.elim (-mu'.ofLp) (-gam'.ofLp)) (Sum.elim lam'.ofLp sig'.ofLp) :=
    (isKKTSPOLin_iff_nonlinearProgram ρ hf
      (hg.differentiableAt one_ne_zero) (hh.differentiableAt one_ne_zero)).1 hkkt'
  have heq_pair := huniq_P (Sum.elim (-mu'.ofLp) (-gam'.ofLp), Sum.elim lam'.ofLp sig'.ofLp)
    hkkt_P'
  have hfst : Sum.elim (-mu'.ofLp) (-gam'.ofLp) = μ := congr_arg Prod.fst heq_pair
  have hsnd : Sum.elim lam'.ofLp sig'.ofLp = lamP := congr_arg Prod.snd heq_pair
  refine Prod.ext (by
    ext j
    exact congr_fun hsnd (Sum.inl j))
    (by
      ext k
      have hk := congr_fun hfst (Sum.inl k)
      simp only [Sum.elim_inl, Pi.neg_apply] at hk
      change mu'.ofLp k = -(μ (Sum.inl k))
      linarith)

end SparseLICQ

end Papers.arxiv_2210_09589
