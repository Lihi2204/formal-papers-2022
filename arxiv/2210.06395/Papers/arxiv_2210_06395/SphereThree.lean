/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "Spectral
   actions for q-particles and their asymptotics", arXiv:2210.06395,
   https://arxiv.org/abs/2210.06395, DOI: https://doi.org/10.1088/1751-8121/ac93ce. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2210_06395.DiracSpectralActions
public import Papers.arxiv_2210_06395.FiniteVolumeTorus

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spectral Actions and Massive $S_R^3$ Asymptotics for `arXiv:2210.06395`

Section 7 (`asyquJTPArev.tex`, L886–916) of Fabio Ciolli and Francesco Fidaleo,
*"Spectral actions for $q$-particles and their asymptotics"* (`arXiv:2210.06395`):

* Spectral characterization `HasSphereThreeDiracSpectrum` of the Dirac operator on
  $S_R^3 \subset \mathbb{R}^4$ (`±(k + 1/2)/R` for `k ≥ 1`, multiplicity `k(k + 1) =
  2 * Nat.choose (k + 1) 2`, noting L894's typographical `2\binom{n+1}{n}` vs `L907`/`L936`),
  together with concrete Hilbert-space witness `sphereThreeDiracOp`.
* Universal reduction of `spectralAction` for massive (`(ħ^2 / (2m)) D^2`) and massless (`c ħ |D|`)
  Dirac Hamiltonians on $S_R^3$, plus concrete instantiations on `sphereThreeDiracOp`.
* Massive $S_R^3$ high-temperature `o(β^∞)` expansion (Proposition at L895–902) via shifted 1D
  Schwartz Poisson summation (`SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis`).
  (See `SphereThreeMassless.lean` for Section 7 massless `\eqref{esvarg1}` and Proposition
  `\ref{masswr}`.)
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Module Set Topology
open scoped ContDiff ENNReal FourierTransform InnerProductSpace LinearPMap NNReal
open scoped RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2210_06395

/-! ### 1. Dirac Operator on $S_R^3 \subset \mathbb{R}^4$ and Spectral Reductions -/

/-- Index set `± (k + 1/2)` with multiplicity `k * (k + 1)` (`k : ℕ+`) for the Dirac spectrum
on the three-sphere $S_R^3 \subset \mathbb{R}^4$. -/
abbrev SphereThreeDiracIndex : Type :=
  Σ (_s : Bool) (k : ℕ+), Fin ((k : ℕ) * ((k : ℕ) + 1))

/-- Eigenvalue map `±(k + 1/2) / R` on `SphereThreeDiracIndex`. -/
def sphereThreeDiracEigval (R : ℝ) : SphereThreeDiracIndex → ℝ
  | ⟨s, k, _⟩ => (if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R

theorem sphereThreeDiracEigval_def (R : ℝ) (s : Bool) (k : ℕ+)
    (j : Fin ((k : ℕ) * ((k : ℕ) + 1))) :
    sphereThreeDiracEigval R ⟨s, k, j⟩ =
      (if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R := (rfl)

/-- Concrete Hilbert space `ℓ²(SphereThreeDiracIndex, ℂ)` of spinors on $S_R^3$. -/
abbrev SphereThreeHilbert : Type :=
  lp (fun _ : SphereThreeDiracIndex ↦ ℂ) 2

/-- Canonical orthonormal Hilbert basis of `SphereThreeHilbert`. -/
def sphereThreeHilbertBasis : HilbertBasis SphereThreeDiracIndex ℂ SphereThreeHilbert :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ SphereThreeHilbert)

/-- Concrete diagonal realization of the Dirac operator on $S_R^3$. -/
def sphereThreeDiracOp (R : ℝ) : SphereThreeHilbert →ₗ.[ℂ] SphereThreeHilbert :=
  diagUnboundedOp sphereThreeHilbertBasis (sphereThreeDiracEigval R)

theorem sphereThreeDiracOp_def (R : ℝ) :
    sphereThreeDiracOp R = diagUnboundedOp sphereThreeHilbertBasis (sphereThreeDiracEigval R) :=
  (rfl)

theorem isSelfAdjoint_sphereThreeDiracOp (R : ℝ) : IsSelfAdjoint (sphereThreeDiracOp R) := by
  rw [sphereThreeDiracOp_def]
  exact isSelfAdjoint_diagUnboundedOp _ _

/-- Abstract spectral characterization of the Dirac operator on $S_R^3 \subset \mathbb{R}^4$
(Section 7, L893–894 & L907/L936): compact resolvent, real spectrum `{±(k + 1/2)/R | k ≥ 1}`,
and eigenspace multiplicity `k * (k + 1) = 2 * Nat.choose (k + 1) 2`. -/
def HasSphereThreeDiracSpectrum {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) (R : ℝ) : Prop :=
  D.HasCompactResolvent ∧
  (Complex.ofReal ⁻¹' D.spectrum =
    {ε : ℝ | ∃ s : Bool, ∃ k : ℕ+, ε = (if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R}) ∧
  (∀ s : Bool, ∀ k : ℕ+,
    eigenMultiplicity D hD ((if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R) =
      (k : ℕ) * ((k : ℕ) + 1))

theorem hasSphereThreeDiracSpectrum_def {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D) (R : ℝ) :
    HasSphereThreeDiracSpectrum D hD R ↔
      D.HasCompactResolvent ∧
      (Complex.ofReal ⁻¹' D.spectrum =
        {ε : ℝ | ∃ s : Bool, ∃ k : ℕ+,
          ε = (if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R}) ∧
      (∀ s : Bool, ∀ k : ℕ+,
        eigenMultiplicity D hD ((if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R) =
          (k : ℕ) * ((k : ℕ) + 1)) := Iff.rfl

private lemma sphereThreeDiracEigval_inj {R : ℝ} (hR : 0 < R) :
    ∀ {s₁ s₂ : Bool} {k₁ k₂ : ℕ+},
      (if s₁ then (1 : ℝ) else -1) * ((k₁ : ℝ) + 1 / 2) / R =
        (if s₂ then (1 : ℝ) else -1) * ((k₂ : ℝ) + 1 / 2) / R →
      s₁ = s₂ ∧ k₁ = k₂ := by
  intro s₁ s₂ k₁ k₂ h
  have hmul : (if s₁ then (1 : ℝ) else -1) * ((k₁ : ℝ) + 1 / 2) =
      (if s₂ then (1 : ℝ) else -1) * ((k₂ : ℝ) + 1 / 2) := (div_left_inj₀ hR.ne').mp h
  have hs : s₁ = s₂ := by
    cases s₁ <;> cases s₂ <;> try rfl
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hmul
      have hk1 : (0 : ℝ) < (k₁ : ℝ) + 1 / 2 := by positivity
      have hk2 : (0 : ℝ) < (k₂ : ℝ) + 1 / 2 := by positivity
      linarith
  subst hs
  refine ⟨rfl, ?_⟩
  have hk_eq : ((k₁ : ℝ) + 1 / 2) = ((k₂ : ℝ) + 1 / 2) := by
    cases s₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmul <;> linarith
  have hk_nat : (k₁ : ℕ) = (k₂ : ℕ) := by exact_mod_cast (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  exact Subtype.ext hk_nat

theorem hasSphereThreeDiracSpectrum_sphereThreeDiracOp {R : ℝ} (hR : 0 < R) :
    HasSphereThreeDiracSpectrum (sphereThreeDiracOp R) (isSelfAdjoint_sphereThreeDiracOp R) R := by
  have hb : ∀ p : SphereThreeDiracIndex,
      ∃ hp : sphereThreeHilbertBasis p ∈ (sphereThreeDiracOp R).domain,
        sphereThreeDiracOp R ⟨sphereThreeHilbertBasis p, hp⟩ =
          ((sphereThreeDiracEigval R p : ℝ) : ℂ) • sphereThreeHilbertBasis p := fun p ↦ by
    rw [sphereThreeDiracOp_def]
    exact ⟨diagUnboundedOp_basis_mem_domain _ _ p, diagUnboundedOp_apply_basis _ _ p⟩
  have hc : (sphereThreeDiracOp R).HasCompactResolvent := by
    rw [sphereThreeDiracOp_def]
    refine hasCompactResolvent_diagUnboundedOp sphereThreeHilbertBasis ?_
    rw [Filter.tendsto_atTop]
    intro C
    rw [Filter.eventually_cofinite]
    let N : ℕ := Nat.ceil (max (C * R) 0) + 1
    let F : Set SphereThreeDiracIndex := {p : SphereThreeDiracIndex | (p.2.1 : ℕ) ≤ N}
    have hF_fin : F.Finite := by
      let K : Set ℕ+ := {k : ℕ+ | (k : ℕ) ≤ N}
      have hK_fin : K.Finite :=
        ((Set.finite_le_nat N).subset (by rintro _ ⟨k, hk, rfl⟩; exact hk)).of_finite_image
          (Set.injOn_of_injective PNat.coe_injective)
      let _ := hK_fin.fintype
      have hsub :
          F ⊆ Set.range fun q : Σ (_ : Bool) (k : ↥K), Fin ((k.1 : ℕ) * ((k.1 : ℕ) + 1)) ↦
            ⟨q.1, q.2.1.1, q.2.2⟩ := by
        rintro ⟨s, k, j⟩ hmem
        exact ⟨⟨s, ⟨k, hmem⟩, j⟩, rfl⟩
      exact (Set.finite_range _).subset hsub
    refine hF_fin.subset fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at hp
    rcases p with ⟨s, k, j⟩
    have habs : |sphereThreeDiracEigval R ⟨s, k, j⟩| = ((k : ℝ) + 1 / 2) / R := by
      rw [sphereThreeDiracEigval_def, abs_div, abs_mul, abs_of_pos hR,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 / 2)]
      cases s <;> simp
    rw [habs, div_lt_iff₀ hR] at hp
    change (k : ℕ) ≤ N
    have hceil : max (C * R) 0 ≤ (Nat.ceil (max (C * R) 0) : ℝ) := Nat.le_ceil _
    have hcr : (k : ℝ) ≤ (Nat.ceil (max (C * R) 0) : ℝ) := by
      linarith [le_max_left (C * R) 0]
    have hk_le : (k : ℕ) ≤ Nat.ceil (max (C * R) 0) := by exact_mod_cast hcr
    omega
  refine ⟨hc, ?_, ?_⟩
  · rw [spectrum_real_eq_range_of_hilbertBasis (isSelfAdjoint_sphereThreeDiracOp R)
      hc sphereThreeHilbertBasis hb]
    ext ε
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨s, k, _⟩, rfl⟩; exact ⟨s, k, rfl⟩
    · rintro ⟨s, k, rfl⟩
      exact ⟨⟨s, k, ⟨0, Nat.mul_pos k.pos (Nat.succ_pos _)⟩⟩, rfl⟩
  · intro s k
    rw [eigenMultiplicity_eq_ncard_of_hilbertBasis _ hc sphereThreeHilbertBasis hb]
    let e : Fin ((k : ℕ) * ((k : ℕ) + 1)) ≃
        {p : SphereThreeDiracIndex |
          sphereThreeDiracEigval R p =
            (if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R} :=
      { toFun := fun j ↦ ⟨⟨s, k, j⟩, rfl⟩
        invFun := fun ⟨⟨s', k', j'⟩, hp⟩ ↦ by
          have ⟨hs', hk'⟩ := sphereThreeDiracEigval_inj hR hp
          subst hs'; subst hk'; exact j'
        left_inv := fun j ↦ rfl
        right_inv := fun ⟨⟨s', k', j'⟩, hp⟩ ↦ by
          obtain ⟨hs', hk'⟩ := sphereThreeDiracEigval_inj hR hp
          subst hs'; subst hk'; rfl }
    have hcard : (Set.univ : Set (Fin ((k : ℕ) * ((k : ℕ) + 1)))).ncard =
        {p : SphereThreeDiracIndex | sphereThreeDiracEigval R p =
          (if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R}.ncard :=
      Set.ncard_congr (fun j _ ↦ (e j).1) (fun j _ ↦ (e j).2)
        (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
        (fun p hp ↦ ⟨e.symm ⟨p, hp⟩, Set.mem_univ _,
          congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)⟩)
    rw [← hcard]
    simp [Set.ncard_univ, Fintype.card_fin]

private lemma exists_spectrumEquiv_of_hasSphereThreeDiracSpectrum {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {D : ℋ →ₗ.[ℂ] ℋ} {hD : IsSelfAdjoint D} {R : ℝ}
    (hR : 0 < R) (hspec : HasSphereThreeDiracSpectrum D hD R) :
    ∃ e : (Bool × ℕ+) ≃ ↥(Complex.ofReal ⁻¹' D.spectrum),
      ∀ s : Bool, ∀ k : ℕ+,
        (e (s, k)).1 = (if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R := by
  have hmem : ∀ ε : ↥(Complex.ofReal ⁻¹' D.spectrum),
      ∃ s : Bool, ∃ k : ℕ+,
        ε.1 = (if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R := fun ε ↦ by
    have heq : (Complex.ofReal ⁻¹' D.spectrum) =
        {x : ℝ | ∃ s : Bool, ∃ k : ℕ+,
          x = (if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R} := hspec.2.1
    exact (Set.ext_iff.mp heq ε.1).mp ε.2
  refine ⟨
    { toFun := fun p ↦ ⟨(if p.1 then (1 : ℝ) else -1) * ((p.2 : ℝ) + 1 / 2) / R, by
        rw [hspec.2.1]; exact ⟨p.1, p.2, rfl⟩⟩
      invFun := fun ε ↦
        (Classical.choose (hmem ε), Classical.choose (Classical.choose_spec (hmem ε)))
      left_inv := fun p ↦ by
        dsimp only
        let ε : ↥(Complex.ofReal ⁻¹' D.spectrum) :=
          ⟨(if p.1 then (1 : ℝ) else -1) * ((p.2 : ℝ) + 1 / 2) / R, by
            rw [hspec.2.1]; exact ⟨p.1, p.2, rfl⟩⟩
        have heq := Classical.choose_spec (Classical.choose_spec (hmem ε))
        have ⟨hs, hk⟩ := sphereThreeDiracEigval_inj hR heq.symm
        exact Prod.ext hs hk
      right_inv := fun ε ↦
        Subtype.ext (Classical.choose_spec (Classical.choose_spec (hmem ε))).symm },
    fun _ _ ↦ rfl⟩

private lemma finite_fiber_of_hasCompactResolvent' {κ ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hc : H.HasCompactResolvent)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) (ε : ℝ) :
    {k : κ | lam k = ε}.Finite := by
  have hnorth := hc.northcott_norm_of_orthonormal b.orthonormal hb
  refine (hnorth.finite_le |ε|).subset fun k hk ↦ ?_
  change ‖(lam k : ℂ)‖ ≤ |ε|
  rw [hk, Complex.norm_real, Real.norm_eq_abs]

private lemma summable_bool_prod_of_nonneg {α : Type*} {f : Bool × α → ℝ}
    (hf0 : ∀ p, 0 ≤ f p) (hf : ∀ b : Bool, Summable fun a ↦ f (b, a)) : Summable f := by
  let e : (Σ _ : Bool, α) ≃ Bool × α := Equiv.sigmaEquivProd Bool α
  have hf' : ∀ b : Bool, Summable fun a : α ↦ f (e ⟨b, a⟩) := fun b ↦ (hf b).congr fun _ ↦ rfl
  have hsig : Summable fun p : (Σ _ : Bool, α) ↦ f (e p) :=
    (summable_sigma_of_nonneg fun p ↦ hf0 (e p)).mpr ⟨hf', (hasSum_fintype _).summable⟩
  exact e.summable_iff.mp hsig

private lemma summable_pnat_deg_mul_exp {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℕ+ ↦ ((k : ℝ) * ((k : ℝ) + 1)) * Real.exp (-a * ((k : ℝ) + 1 / 2)) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hpoly : ∃ C ≥ (0 : ℝ), ∀ x ≥ (0 : ℝ), (x * (x + 1)) * Real.exp (-(a / 2) * x) ≤ C := by
    refine ⟨8 / a ^ 2 + 2 / a, by positivity, fun x hx ↦ ?_⟩
    have hexp_pos : 0 < Real.exp (a / 2 * x) := Real.exp_pos _
    have hx_le1 : x * Real.exp (-(a / 2) * x) ≤ 2 / a := by
      have h1 : a / 2 * x ≤ Real.exp (a / 2 * x) := by
        simpa using Real.pow_div_factorial_le_exp (a / 2 * x) (by positivity) 1
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
      calc x = (a / 2 * x) * (2 / a) := by field_simp [ha.ne']
        _ ≤ Real.exp (a / 2 * x) * (2 / a) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 / a * Real.exp (a / 2 * x) := mul_comm _ _
    have hx_le2 : x ^ 2 * Real.exp (-(a / 2) * x) ≤ 8 / a ^ 2 := by
      have h2 : (a / 2 * x) ^ 2 / 2 ≤ Real.exp (a / 2 * x) := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (a / 2 * x) (by positivity) 2
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
      calc x ^ 2 = ((a / 2 * x) ^ 2 / 2) * (8 / a ^ 2) := by field_simp [ha.ne']; ring
        _ ≤ Real.exp (a / 2 * x) * (8 / a ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 8 / a ^ 2 * Real.exp (a / 2 * x) := mul_comm _ _
    calc (x * (x + 1)) * Real.exp (-(a / 2) * x)
        = x ^ 2 * Real.exp (-(a / 2) * x) + x * Real.exp (-(a / 2) * x) := by ring
      _ ≤ 8 / a ^ 2 + 2 / a := add_le_add hx_le2 hx_le1
  obtain ⟨C, _, hC⟩ := hpoly
  have hr1 : Real.exp (-(a / 2)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha2)
  have hgeo : Summable fun n : ℕ ↦ (Real.exp (-(a / 2))) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hr1
  have hgeo_p : Summable fun k : ℕ+ ↦ C * Real.exp (-(a / 2) * (k : ℝ)) := by
    refine ((hgeo.comp_injective PNat.coe_injective).congr fun k ↦ ?_).mul_left C
    rw [Function.comp_apply, ← Real.exp_nat_mul, mul_comm]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeo_p
  have hk_bd := hC (k : ℝ) (Nat.cast_nonneg _)
  have hexp_le : Real.exp (-a * ((k : ℝ) + 1 / 2)) ≤ Real.exp (-a * (k : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [mul_nonneg ha.le (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  have hexp_split : Real.exp (-a * (k : ℝ)) =
      Real.exp (-(a / 2) * (k : ℝ)) * Real.exp (-(a / 2) * (k : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ((k : ℝ) * ((k : ℝ) + 1)) * Real.exp (-a * ((k : ℝ) + 1 / 2))
      ≤ ((k : ℝ) * ((k : ℝ) + 1)) * Real.exp (-a * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = ((k : ℝ) * ((k : ℝ) + 1) * Real.exp (-(a / 2) * (k : ℝ))) *
          Real.exp (-(a / 2) * (k : ℝ)) := by rw [hexp_split]; ring
    _ ≤ C * Real.exp (-(a / 2) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hk_bd (Real.exp_pos _).le

private lemma summable_of_hilbertBasis_and_spectrum {κ ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {D : ℋ →ₗ.[ℂ] ℋ} (hD : IsSelfAdjoint D)
    (hcD : D.HasCompactResolvent) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (hspec : Summable fun ε : (Complex.ofReal ⁻¹' D.spectrum) ↦
      (eigenMultiplicity D hD ε.1 : ℝ) * φ ε.1) :
    Summable fun j : κ ↦ φ (lam j) := by
  classical
  have hS : Complex.ofReal ⁻¹' D.spectrum = Set.range lam :=
    spectrum_real_eq_range_of_hilbertBasis hD hcD b hb
  let e1 : (Σ ε : ℝ, {j : κ // lam j = ε}) ≃ κ := Equiv.sigmaFiberEquiv lam
  have hs_fib : ∀ ε : ℝ, Summable fun _ : {j : κ // lam j = ε} ↦ φ ε := fun ε ↦ by
    let _ := (finite_fiber_of_hasCompactResolvent' hcD b hb ε).fintype
    exact (hasSum_fintype _).summable
  let f_spec : ℝ → ℝ := fun ε ↦ (eigenMultiplicity D hD ε : ℝ) * φ ε
  have hs_real : Summable ((Set.range lam).indicator f_spec) := by
    have h_ind : Summable ((Complex.ofReal ⁻¹' D.spectrum).indicator f_spec) :=
      (summable_subtype_iff_indicator (s := Complex.ofReal ⁻¹' D.spectrum)).mp hspec
    rwa [hS] at h_ind
  let S : ℝ → ℝ := fun ε ↦ ∑' _ : {j : κ // lam j = ε}, φ ε
  have hS_eq : ∀ ε : ℝ, S ε = (Set.range lam).indicator f_spec ε := fun ε ↦ by
    by_cases hε : ε ∈ Set.range lam
    · rw [Set.indicator_of_mem hε]
      have hfin := finite_fiber_of_hasCompactResolvent' hcD b hb ε
      let _ : Fintype {j : κ // lam j = ε} := hfin.fintype
      have hcard : Fintype.card {j : κ // lam j = ε} = hfin.toFinset.card :=
        Fintype.card_of_subtype hfin.toFinset fun j ↦ hfin.mem_toFinset
      dsimp only [S, f_spec]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        eigenMultiplicity_eq_ncard_of_hilbertBasis hD hcD b hb ε,
        Set.ncard_eq_toFinset_card _ hfin, hcard]
    · rw [Set.indicator_of_notMem hε]
      have hempty : IsEmpty {j : κ // lam j = ε} := ⟨fun ⟨j, hj⟩ ↦ hε ⟨j, hj⟩⟩
      dsimp only [S]
      rw [tsum_empty]
  have hs_S : Summable S := hs_real.congr fun ε ↦ (hS_eq ε).symm
  have hs_sigma : Summable fun p : (Σ ε : ℝ, {j : κ // lam j = ε}) ↦ φ p.1 :=
    (summable_sigma_of_nonneg (fun p ↦ hφ p.1)).mpr ⟨hs_fib, hs_S⟩
  exact (hs_sigma.comp_injective e1.symm.injective).congr fun _ ↦ rfl

theorem isExpTraceClass_absDirac_of_hasSphereThreeDiracSpectrum {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {D : ℋ →ₗ.[ℂ] ℋ} {hD : IsSelfAdjoint D} {R : ℝ}
    (hR : 0 < R) (hspec : HasSphereThreeDiracSpectrum D hD R) :
    IsExpTraceClass (absDirac D hD) (isSelfAdjoint_absDirac D hD) := by
  have hcD := hspec.1
  obtain ⟨κ, b, lam, hb⟩ := hD.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcD
  have hdiag_abs := absDirac_eq_diag D hD b hb
  obtain ⟨eS, heS⟩ := exists_spectrumEquiv_of_hasSphereThreeDiracSpectrum hR hspec
  rw [isExpTraceClass_def]
  intro α hα
  rw [isExpTraceClassAt_def]
  have hs_p : Summable fun p : Bool × ℕ+ ↦
      ((p.2 : ℝ) * ((p.2 : ℝ) + 1)) * Real.exp (-α * (((p.2 : ℝ) + 1 / 2) / R)) := by
    refine summable_bool_prod_of_nonneg (fun _ ↦ by positivity) fun _ ↦ ?_
    refine (summable_pnat_deg_mul_exp (div_pos hα hR)).congr fun k ↦ ?_
    congr 2; ring
  have hs_spec : Summable fun ε : (Complex.ofReal ⁻¹' D.spectrum) ↦
      (eigenMultiplicity D hD ε.1 : ℝ) * Real.exp (-α * |ε.1|) := by
    have h_eq : ∀ p : Bool × ℕ+,
        ((p.2 : ℝ) * ((p.2 : ℝ) + 1)) * Real.exp (-α * (((p.2 : ℝ) + 1 / 2) / R)) =
          (eigenMultiplicity D hD (eS p).1 : ℝ) * Real.exp (-α * |(eS p).1|) := fun ⟨s, k⟩ ↦ by
      symm
      rw [heS s k, hspec.2.2 s k]
      have habs :
          |(if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R| = ((k : ℝ) + 1 / 2) / R := by
        rw [abs_div, abs_mul, abs_of_pos hR,
          abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 / 2)]
        cases s <;> simp
      rw [habs]
      push_cast
      rfl
    rw [← eS.summable_iff]
    exact hs_p.congr h_eq
  have hs_lam := summable_of_hilbertBasis_and_spectrum hD hcD b hb
    (φ := fun x : ℝ ↦ Real.exp (-α * |x|)) (fun x ↦ (Real.exp_pos _).le) hs_spec
  have hs_c : Summable fun j : κ ↦ ‖(Real.exp (-α * |lam j|) : ℂ)‖ :=
    hs_lam.congr fun j ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine isTraceClass_of_hilbertBasis_diagonal b hs_c fun j ↦ ?_
  exact expNegOp_eigenbasis (absDirac D hD) (isSelfAdjoint_absDirac D hD)
    (isNonnegative_absDirac D hD) b (fun k ↦ by
      rw [hdiag_abs]; exact ⟨diagUnboundedOp_basis_mem_domain b _ k,
        diagUnboundedOp_apply_basis b _ k⟩) hα.le j

/-- Massive particle-number series on $S_R^3$ (`Section 7`, `\eqref{esvarg0}`, L907). -/
def sphereThreeMassiveNumber (h m R q β z : ℝ) : ℝ :=
  h * ∑' k : ℤ, ((k : ℝ) * ((k : ℝ) + 1)) *
    planckDist q β z ((h / (2 * Real.pi)) ^ 2 / (2 * m * R ^ 2) * ((k : ℝ) + 1 / 2) ^ 2)

theorem sphereThreeMassiveNumber_def (h m R q β z : ℝ) :
    sphereThreeMassiveNumber h m R q β z =
      h * ∑' k : ℤ, ((k : ℝ) * ((k : ℝ) + 1)) *
        planckDist q β z ((h / (2 * Real.pi)) ^ 2 / (2 * m * R ^ 2) * ((k : ℝ) + 1 / 2) ^ 2) :=
  (rfl)

/-- Massless particle-number series on $S_R^3$ (`Section 7`, L936). -/
def sphereThreeMasslessNumber (h c R q β z : ℝ) : ℝ :=
  2 * h * ∑' k : ℕ+, ((k : ℝ) * ((k : ℝ) + 1)) *
    planckDist q β z (c * (h / (2 * Real.pi)) / R * ((k : ℝ) + 1 / 2))

theorem sphereThreeMasslessNumber_def (h c R q β z : ℝ) :
    sphereThreeMasslessNumber h c R q β z =
      2 * h * ∑' k : ℕ+, ((k : ℝ) * ((k : ℝ) + 1)) *
        planckDist q β z (c * (h / (2 * Real.pi)) / R * ((k : ℝ) + 1 / 2)) := (rfl)

private lemma planckDist_le_exp_bound_zero' {q β z : ℝ} (hβ : 0 ≤ β)
    (hz : IsAdmissibleActivity q β 0 z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ≥ 0, planckDist q β z ε ≤ C * Real.exp (-β * ε) := by
  rcases le_or_gt q 0 with hq | hq
  · exact ⟨z, hz.pos.le, fun _ _ ↦ planckDist_le_boltzmann hz.pos hq⟩
  · have hden := hz.one_sub_mul_exp_pos hβ le_rfl
    exact ⟨z / (1 - z * q * Real.exp (-β * 0)), div_nonneg hz.pos.le hden.le,
      fun ε hε ↦ planckDist_le_const_mul_boltzmann hz hq hβ hε⟩

private lemma summable_sphereThree_pnat_planckDist {a q β z : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β 0 z) :
    Summable fun k : ℕ+ ↦
      ((k : ℝ) * ((k : ℝ) + 1)) * planckDist q β z (a * ((k : ℝ) + 1 / 2)) := by
  obtain ⟨C, _, hC⟩ := planckDist_le_exp_bound_zero' hβ.le hz
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (planckDist_pos hz hβ.le (by positivity)).le)
    (fun k ↦ ?_) ((summable_pnat_deg_mul_exp (mul_pos hβ ha)).mul_left C)
  have h1 := mul_le_mul_of_nonneg_left (hC (a * ((k : ℝ) + 1 / 2)) (by positivity))
    (by positivity : 0 ≤ (k : ℝ) * ((k : ℝ) + 1))
  refine h1.trans_eq ?_
  rw [show -β * (a * ((k : ℝ) + 1 / 2)) = -(β * a) * ((k : ℝ) + 1 / 2) by ring]
  ring

private lemma summable_sphereThree_int_massive {a q β z : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β 0 z) :
    Summable fun k : ℤ ↦
      ((k : ℝ) * ((k : ℝ) + 1)) * planckDist q β z (a * ((k : ℝ) + 1 / 2) ^ 2) := by
  have hs_p : Summable fun k : ℕ+ ↦
      ((k : ℝ) * ((k : ℝ) + 1)) * planckDist q β z (a * ((k : ℝ) + 1 / 2) ^ 2) := by
    obtain ⟨C, hC0, hC⟩ := planckDist_le_exp_bound_zero' hβ.le hz
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (planckDist_pos hz hβ.le (by positivity)).le)
      (fun k ↦ ?_) ((summable_pnat_deg_mul_exp (mul_pos hβ ha)).mul_left (C * Real.exp (β * a)))
    have hbd := hC (a * ((k : ℝ) + 1 / 2) ^ 2) (by positivity)
    have hexp : Real.exp (-β * (a * ((k : ℝ) + 1 / 2) ^ 2)) ≤
        Real.exp (β * a) * Real.exp (-(β * a) * ((k : ℝ) + 1 / 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (k : ℝ) + 1 / 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 + 1 := by
        nlinarith [sq_nonneg (((k : ℝ) + 1 / 2) - 1 / 2)]
      nlinarith [mul_pos hβ ha]
    calc ((k : ℝ) * ((k : ℝ) + 1)) * planckDist q β z (a * ((k : ℝ) + 1 / 2) ^ 2)
        ≤ ((k : ℝ) * ((k : ℝ) + 1)) * (C * Real.exp (-β * (a * ((k : ℝ) + 1 / 2) ^ 2))) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ ≤ ((k : ℝ) * ((k : ℝ) + 1)) *
            (C * (Real.exp (β * a) * Real.exp (-(β * a) * ((k : ℝ) + 1 / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC0) (by positivity)
      _ = (C * Real.exp (β * a)) *
            (((k : ℝ) * ((k : ℝ) + 1)) * Real.exp (-(β * a) * ((k : ℝ) + 1 / 2))) := by ring
  rw [summable_int_iff_summable_nat_and_neg]
  have hs_nat : Summable fun n : ℕ ↦
      ((n : ℝ) * ((n : ℝ) + 1)) * planckDist q β z (a * ((n : ℝ) + 1 / 2) ^ 2) := by
    rw [← summable_nat_add_iff 1]
    exact (hs_p.comp_injective (fun a b (hab : (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) =
      ⟨b + 1, Nat.succ_pos b⟩) ↦ by simp only [Subtype.mk.injEq] at hab; omega)).congr
      fun _ ↦ rfl
  have hs_neg : Summable fun n : ℕ ↦
      (((-(n : ℤ) : ℤ) : ℝ) * (((-(n : ℤ) : ℤ) : ℝ) + 1)) *
        planckDist q β z (a * (((-(n : ℤ) : ℤ) : ℝ) + 1 / 2) ^ 2) := by
    rw [← summable_nat_add_iff 1]
    refine hs_nat.congr fun n ↦ ?_
    push_cast
    have h1 : (-((n : ℝ) + 1)) * (-((n : ℝ) + 1) + 1) = (n : ℝ) * ((n : ℝ) + 1) := by ring
    have h2 : (-((n : ℝ) + 1) + 1 / 2) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 := by ring
    rw [h1, h2]
  exact ⟨hs_nat, hs_neg⟩

private lemma exists_fNumber_bdd_at_zero {h q β z : ℝ} (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β 0 z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ (0 : ℝ), |fNumber h q β z t| ≤ M := by
  refine ⟨|h| * planckDist q β z 0, mul_nonneg (abs_nonneg h) (planckDist_pos hz hβ.le le_rfl).le,
    fun t ht ↦ ?_⟩
  rw [fNumber_def, abs_mul, abs_of_pos (planckDist_pos hz hβ.le ht)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
  rw [planckDist_def, planckDist_def]
  refine inv_anti₀ (by simpa only [mul_zero, Real.exp_zero, mul_one] using
    hz.inv_mul_exp_sub_pos hβ.le le_rfl) ?_
  have hexp : Real.exp (β * 0) ≤ Real.exp (β * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hβ.le)
  linarith [mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hz.pos).le]

private lemma measurable_fNumber (h q β z : ℝ) : Measurable (fNumber h q β z) := by
  have heq : fNumber h q β z = fun ε : ℝ ↦ h * (z⁻¹ * Real.exp (β * ε) - q)⁻¹ := by
    ext ε; rw [fNumber_def, planckDist_def]
  rw [heq]
  exact measurable_const.mul ((measurable_const.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_id))).sub measurable_const).inv

/-- Universal spectral-action reduction (`L936`) for the massless Dirac Hamiltonian
$H = c \hbar |D|$ of any operator $D$ satisfying `HasSphereThreeDiracSpectrum D hD R`. -/
theorem spectralAction_sphereThreeMassless {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D)
    {R h c q β z : ℝ} (hR : 0 < R) (hh : 0 < h) (hc : 0 < c) (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β 0 z) (hspec : HasSphereThreeDiracSpectrum D hD R) :
    ∃ (hf_meas : Measurable (fNumber h q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |fNumber h q β z t| ≤ M),
      IsTraceClass (spectralActionOp (masslessDiracHamiltonian D hD (c * (h / (2 * Real.pi))))
        (isSelfAdjoint_masslessDiracHamiltonian D hD (c * (h / (2 * Real.pi))))
        (fNumber h q β z) hf_meas 0 hf_bdd) ∧
      spectralAction (masslessDiracHamiltonian D hD (c * (h / (2 * Real.pi))))
        (isSelfAdjoint_masslessDiracHamiltonian D hD (c * (h / (2 * Real.pi))))
        (fNumber h q β z) hf_meas 0 hf_bdd = sphereThreeMasslessNumber h c R q β z := by
  let ħ : ℝ := h / (2 * Real.pi)
  have hħ : 0 < ħ := by positivity
  have hf_meas := measurable_fNumber h q β z
  obtain ⟨M, hM0, hf_bdd_p⟩ := exists_fNumber_bdd_at_zero hβ hz
  let hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |fNumber h q β z t| ≤ M := ⟨M, hM0, hf_bdd_p⟩
  refine ⟨hf_meas, hf_bdd, ?_⟩
  let H := masslessDiracHamiltonian D hD (c * ħ)
  have hH := isSelfAdjoint_masslessDiracHamiltonian D hD (c * ħ)
  have hcD := hspec.1
  obtain ⟨κ, b, lam, hb⟩ := hD.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcD
  have hdiag : H = diagUnboundedOp b (fun j ↦ (c * ħ) * |lam j|) :=
    masslessDirac_eq_diag D hD (c * ħ) b hb
  have hlam_nn : ∀ j : κ, 0 ≤ (c * ħ) * |lam j| := fun j ↦
    mul_nonneg (mul_pos hc hħ).le (abs_nonneg _)
  obtain ⟨eS, heS⟩ := exists_spectrumEquiv_of_hasSphereThreeDiracSpectrum hR hspec
  have hs_p : Summable fun p : Bool × ℕ+ ↦
      ((p.2 : ℝ) * ((p.2 : ℝ) + 1)) *
        |fNumber h q β z (c * ħ / R * ((p.2 : ℝ) + 1 / 2))| := by
    refine summable_bool_prod_of_nonneg (fun _ ↦ by positivity) fun _ ↦ ?_
    refine ((summable_sphereThree_pnat_planckDist (by positivity : 0 < c * ħ / R)
      hβ hz).mul_left |h|).congr fun k ↦ ?_
    rw [fNumber_def, abs_mul, abs_of_pos (planckDist_pos hz hβ.le (by positivity))]
    ring
  have hs_spec : Summable fun ε : (Complex.ofReal ⁻¹' D.spectrum) ↦
      (eigenMultiplicity D hD ε.1 : ℝ) * |fNumber h q β z ((c * ħ) * |ε.1|)| := by
    have h_eq : ∀ p : Bool × ℕ+,
        ((p.2 : ℝ) * ((p.2 : ℝ) + 1)) *
            |fNumber h q β z (c * ħ / R * ((p.2 : ℝ) + 1 / 2))| =
          (eigenMultiplicity D hD (eS p).1 : ℝ) * |fNumber h q β z ((c * ħ) * |(eS p).1|)| :=
      fun ⟨s, k⟩ ↦ by
        symm
        rw [heS s k, hspec.2.2 s k]
        have habs :
            |(if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R| = ((k : ℝ) + 1 / 2) / R := by
          rw [abs_div, abs_mul, abs_of_pos hR,
            abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 / 2)]
          cases s <;> simp
        rw [habs,
          show (c * ħ) * (((k : ℝ) + 1 / 2) / R) = c * ħ / R * ((k : ℝ) + 1 / 2) by ring]
        push_cast; rfl
    rw [← eS.summable_iff]
    exact hs_p.congr h_eq
  have hs_abs := summable_of_hilbertBasis_and_spectrum hD hcD b hb
    (φ := fun x : ℝ ↦ |fNumber h q β z ((c * ħ) * |x|)|) (fun _ ↦ abs_nonneg _) hs_spec
  have hHb : ∀ j : κ,
      ∃ hj : b j ∈ H.domain, H ⟨b j, hj⟩ = (((c * ħ) * |lam j| : ℝ) : ℂ) • b j :=
    fun j ↦ by rw [hdiag]; exact ⟨diagUnboundedOp_basis_mem_domain _ _ j,
      diagUnboundedOp_apply_basis _ _ j⟩
  have heig : ∀ j : κ,
      spectralActionOp H hH (fNumber h q β z) hf_meas 0 hf_bdd (b j) =
        (fNumber h q β z ((c * ħ) * |lam j|) : ℂ) • b j := fun j ↦ by
    rw [spectralActionOp_def,
      realBorelOp_eigenbasis H hH b (lam := fun j ↦ (c * ħ) * |lam j|) hHb,
      Set.indicator_of_mem (hlam_nn j)]
  have hs_c : Summable fun j : κ ↦ ‖(fNumber h q β z ((c * ħ) * |lam j|) : ℂ)‖ :=
    hs_abs.congr fun j ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨isTraceClass_of_hilbertBasis_diagonal b hs_c heig, ?_⟩
  rw [spectralAction_def, operatorTrace_of_hilbertBasis_diagonal b hs_c heig,
    ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hs_nonabs : Summable fun j : κ ↦ fNumber h q β z ((c * ħ) * |lam j|) :=
    Summable.of_norm (hs_abs.congr fun j ↦ by rw [Real.norm_eq_abs])
  have hts_spec := tsum_eigenMultiplicity_mul_eq_tsum_of_hilbertBasis hD hcD b hb
    (f := fun ε : ℝ ↦ fNumber h q β z ((c * ħ) * |ε|)) hs_nonabs
  rw [← hts_spec, ← eS.tsum_eq]
  have hterm : ∀ p : Bool × ℕ+,
      (eigenMultiplicity D hD (eS p).1 : ℝ) * fNumber h q β z ((c * ħ) * |(eS p).1|) =
        ((p.2 : ℝ) * ((p.2 : ℝ) + 1)) * (h *
          planckDist q β z (c * ħ / R * ((p.2 : ℝ) + 1 / 2))) := fun ⟨s, k⟩ ↦ by
    rw [heS s k, hspec.2.2 s k, fNumber_def]
    have habs :
        |(if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R| = ((k : ℝ) + 1 / 2) / R := by
      rw [abs_div, abs_mul, abs_of_pos hR,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 / 2)]
      cases s <;> simp
    rw [habs, show (c * ħ) * (((k : ℝ) + 1 / 2) / R) = c * ħ / R * ((k : ℝ) + 1 / 2) by ring]
    push_cast; rfl
  simp_rw [hterm]
  have hs_prod : Summable fun p : Bool × ℕ+ ↦
      ((p.2 : ℝ) * ((p.2 : ℝ) + 1)) * (h * planckDist q β z (c * ħ / R * ((p.2 : ℝ) + 1 / 2))) := by
    refine summable_bool_prod_of_nonneg (fun p ↦ mul_nonneg (by positivity)
      (mul_nonneg hh.le (planckDist_pos hz hβ.le (by positivity)).le)) fun _ ↦ ?_
    refine ((summable_sphereThree_pnat_planckDist (by positivity : 0 < c * ħ / R)
      hβ hz).mul_left h).congr fun k ↦ by ring
  rw [hs_prod.tsum_prod' (fun _ ↦ ((summable_sphereThree_pnat_planckDist
    (by positivity : 0 < c * ħ / R) hβ hz).mul_left h).congr fun _ ↦ by ring),
    tsum_fintype, Fintype.sum_bool, ← two_mul, ← tsum_mul_left,
    sphereThreeMasslessNumber_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  dsimp only [ħ]
  ring

private def equivBoolPNatInt : (Bool × ℕ+) ≃ ↥({k : ℤ | k ≠ 0 ∧ k ≠ -1}) where
  toFun p := ⟨match p.1 with | true => (p.2 : ℤ) | false => -((p.2 : ℤ) + 1), by
    have hk : (1 : ℤ) ≤ (p.2 : ℤ) := Int.ofNat_le.mpr p.2.pos
    cases p.1
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩⟩
  invFun q :=
    if hpos : 0 < q.1 then (true, ⟨q.1.toNat, by omega⟩)
    else (false, ⟨(-q.1 - 1).toNat, by have h0 := q.2.1; have hm1 := q.2.2; omega⟩)
  left_inv := fun ⟨s, k⟩ ↦ by
    have hk : (1 : ℕ) ≤ (k : ℕ) := k.pos
    cases s <;> dsimp only <;> split_ifs with hpos
    · exact False.elim (by omega)
    · refine Prod.ext rfl (Subtype.ext ?_)
      change (-(-((k : ℤ) + 1)) - 1).toNat = (k : ℕ)
      omega
    · refine Prod.ext rfl (Subtype.ext ?_)
      change ((k : ℤ)).toNat = (k : ℕ)
      omega
    · exact False.elim (by omega)
  right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (by
    have h0 := hk.1; have hm1 := hk.2
    dsimp only
    split_ifs with hpos
    · change ((k.toNat : ℕ) : ℤ) = k; omega
    · change -((((-k - 1).toNat : ℕ) : ℤ) + 1) = k; omega)

/-- Universal spectral-action reduction (`\eqref{esvarg0}`, L907) for the massive Dirac Hamiltonian
$H = \frac{\hbar^2}{2m} D^2$ of any operator $D$ satisfying `HasSphereThreeDiracSpectrum D hD R`. -/
theorem spectralAction_sphereThreeMassive {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] (D : ℋ →ₗ.[ℂ] ℋ) (hD : IsSelfAdjoint D)
    {R h m q β z : ℝ} (hR : 0 < R) (hh : 0 < h) (hm : 0 < m) (hβ : 0 < β)
    (hz : IsAdmissibleActivity q β 0 z) (hspec : HasSphereThreeDiracSpectrum D hD R) :
    ∃ (hf_meas : Measurable (fNumber h q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |fNumber h q β z t| ≤ M),
      IsTraceClass (spectralActionOp (massiveDiracHamiltonian D hD (m / (h / (2 * Real.pi)) ^ 2))
        (isSelfAdjoint_massiveDiracHamiltonian D hD (m / (h / (2 * Real.pi)) ^ 2))
        (fNumber h q β z) hf_meas 0 hf_bdd) ∧
      spectralAction (massiveDiracHamiltonian D hD (m / (h / (2 * Real.pi)) ^ 2))
        (isSelfAdjoint_massiveDiracHamiltonian D hD (m / (h / (2 * Real.pi)) ^ 2))
        (fNumber h q β z) hf_meas 0 hf_bdd = sphereThreeMassiveNumber h m R q β z := by
  let ħ : ℝ := h / (2 * Real.pi)
  have hħ : 0 < ħ := by positivity
  let m' : ℝ := m / ħ ^ 2
  have hm' : 0 < m' := div_pos hm (sq_pos_of_pos hħ)
  have hf_meas := measurable_fNumber h q β z
  obtain ⟨M, hM0, hf_bdd_p⟩ := exists_fNumber_bdd_at_zero hβ hz
  let hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |fNumber h q β z t| ≤ M := ⟨M, hM0, hf_bdd_p⟩
  refine ⟨hf_meas, hf_bdd, ?_⟩
  let H := massiveDiracHamiltonian D hD m'
  have hH := isSelfAdjoint_massiveDiracHamiltonian D hD m'
  have hcD := hspec.1
  obtain ⟨κ, b, lam, hb⟩ := hD.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcD
  have hdiag : H = diagUnboundedOp b (fun j ↦ (lam j) ^ 2 / (2 * m')) :=
    massiveDirac_eq_diag D hD m' b hb
  have hlam_nn : ∀ j : κ, 0 ≤ (lam j) ^ 2 / (2 * m') := fun j ↦
    div_nonneg (sq_nonneg _) (mul_pos zero_lt_two hm').le
  obtain ⟨eS, heS⟩ := exists_spectrumEquiv_of_hasSphereThreeDiracSpectrum hR hspec
  let a : ℝ := ħ ^ 2 / (2 * m * R ^ 2)
  have ha : 0 < a := by positivity
  have hid_arg : ∀ x : ℝ,
      a * (x + 1 / 2) ^ 2 = ((x + 1 / 2) / R) ^ 2 / (2 * m') := fun x ↦ by
    dsimp only [a, m']; field_simp [hħ.ne', hm.ne', hR.ne']
  have hs_p : Summable fun p : Bool × ℕ+ ↦
      ((p.2 : ℝ) * ((p.2 : ℝ) + 1)) *
        |fNumber h q β z (a * ((p.2 : ℝ) + 1 / 2) ^ 2)| := by
    refine summable_bool_prod_of_nonneg (fun _ ↦ by positivity) fun _ ↦ ?_
    have hs_int := summable_sphereThree_int_massive ha hβ hz
    have hs_pos : Summable fun k : ℕ+ ↦
        ((k : ℝ) * ((k : ℝ) + 1)) * planckDist q β z (a * ((k : ℝ) + 1 / 2) ^ 2) :=
      hs_int.comp_injective fun a b (hab : (a : ℤ) = (b : ℤ)) ↦
        PNat.coe_injective (Int.ofNat.inj hab)
    refine (hs_pos.mul_left |h|).congr fun k ↦ ?_
    rw [fNumber_def, abs_mul, abs_of_pos (planckDist_pos hz hβ.le (by positivity))]
    ring
  have hs_spec : Summable fun ε : (Complex.ofReal ⁻¹' D.spectrum) ↦
      (eigenMultiplicity D hD ε.1 : ℝ) * |fNumber h q β z (ε.1 ^ 2 / (2 * m'))| := by
    have h_eq : ∀ p : Bool × ℕ+,
        ((p.2 : ℝ) * ((p.2 : ℝ) + 1)) * |fNumber h q β z (a * ((p.2 : ℝ) + 1 / 2) ^ 2)| =
          (eigenMultiplicity D hD (eS p).1 : ℝ) * |fNumber h q β z ((eS p).1 ^ 2 / (2 * m'))| :=
      fun ⟨s, k⟩ ↦ by
        symm
        rw [heS s k, hspec.2.2 s k]
        have hsq : ((if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R) ^ 2 =
            (((k : ℝ) + 1 / 2) / R) ^ 2 := by
          rw [div_pow, mul_pow, div_pow]
          cases s <;> simp
        rw [hsq, ← hid_arg (k : ℝ)]
        push_cast; rfl
    rw [← eS.summable_iff]
    exact hs_p.congr h_eq
  have hs_abs := summable_of_hilbertBasis_and_spectrum hD hcD b hb
    (φ := fun x : ℝ ↦ |fNumber h q β z (x ^ 2 / (2 * m'))|) (fun _ ↦ abs_nonneg _) hs_spec
  have hHb : ∀ j : κ,
      ∃ hj : b j ∈ H.domain, H ⟨b j, hj⟩ = (((lam j) ^ 2 / (2 * m') : ℝ) : ℂ) • b j :=
    fun j ↦ by rw [hdiag]; exact ⟨diagUnboundedOp_basis_mem_domain _ _ j,
      diagUnboundedOp_apply_basis _ _ j⟩
  have heig : ∀ j : κ,
      spectralActionOp H hH (fNumber h q β z) hf_meas 0 hf_bdd (b j) =
        (fNumber h q β z ((lam j) ^ 2 / (2 * m')) : ℂ) • b j := fun j ↦ by
    rw [spectralActionOp_def,
      realBorelOp_eigenbasis H hH b (lam := fun j ↦ (lam j) ^ 2 / (2 * m')) hHb,
      Set.indicator_of_mem (hlam_nn j)]
  have hs_c : Summable fun j : κ ↦ ‖(fNumber h q β z ((lam j) ^ 2 / (2 * m')) : ℂ)‖ :=
    hs_abs.congr fun j ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨isTraceClass_of_hilbertBasis_diagonal b hs_c heig, ?_⟩
  rw [spectralAction_def, operatorTrace_of_hilbertBasis_diagonal b hs_c heig,
    ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hs_nonabs : Summable fun j : κ ↦ fNumber h q β z ((lam j) ^ 2 / (2 * m')) :=
    Summable.of_norm (hs_abs.congr fun j ↦ by rw [Real.norm_eq_abs])
  have hts_spec := tsum_eigenMultiplicity_mul_eq_tsum_of_hilbertBasis hD hcD b hb
    (f := fun ε : ℝ ↦ fNumber h q β z (ε ^ 2 / (2 * m'))) hs_nonabs
  rw [← hts_spec, ← eS.tsum_eq]
  let φ_int : ℤ → ℝ := fun k ↦
    ((k : ℝ) * ((k : ℝ) + 1)) * (h * planckDist q β z (a * ((k : ℝ) + 1 / 2) ^ 2))
  have hterm_bp : ∀ p : Bool × ℕ+,
      (eigenMultiplicity D hD (eS p).1 : ℝ) * fNumber h q β z ((eS p).1 ^ 2 / (2 * m')) =
        φ_int (equivBoolPNatInt p).1 := fun ⟨s, k⟩ ↦ by
    rw [heS s k, hspec.2.2 s k, fNumber_def]
    have hsq : ((if s then (1 : ℝ) else -1) * ((k : ℝ) + 1 / 2) / R) ^ 2 =
        (((k : ℝ) + 1 / 2) / R) ^ 2 := by
      rw [div_pow, mul_pow, div_pow]
      cases s <;> simp
    rw [hsq, ← hid_arg (k : ℝ)]
    cases s
    · have hval : (equivBoolPNatInt (false, k)).1 = -((k : ℤ) + 1) := rfl
      dsimp only [φ_int]
      rw [hval]
      push_cast
      congr 1
      · ring
      · congr 2; ring
    · have hval : (equivBoolPNatInt (true, k)).1 = (k : ℤ) := rfl
      dsimp only [φ_int]
      rw [hval]
      push_cast
      rfl
  simp_rw [hterm_bp]
  rw [equivBoolPNatInt.tsum_eq (fun k : ↥({k : ℤ | k ≠ 0 ∧ k ≠ -1}) ↦ φ_int k.1)]
  have hs_φ : Summable φ_int := (summable_sphereThree_int_massive ha hβ hz).mul_left h |>.congr
    fun k ↦ by dsimp only [φ_int]; ring
  rw [tsum_subtype {k : ℤ | k ≠ 0 ∧ k ≠ -1} φ_int]
  have hind : ({k : ℤ | k ≠ 0 ∧ k ≠ -1}.indicator φ_int) = φ_int := by
    ext k
    by_cases hk : k ≠ 0 ∧ k ≠ -1
    · rw [Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk]
      rcases not_and_or.mp hk with h0 | hm1
      · have : k = 0 := by omega
        subst this; simp [φ_int]
      · have : k = -1 := by omega
        subst this; simp [φ_int]
  rw [hind, sphereThreeMassiveNumber_def]
  dsimp only [φ_int, a, ħ]
  rw [← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

/-- Concrete spectral-action reduction for the massless Hamiltonian of `sphereThreeDiracOp R`. -/
theorem spectralAction_sphereThreeDiracOp_massless {R h c q β z : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hc : 0 < c) (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    ∃ (hf_meas : Measurable (fNumber h q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |fNumber h q β z t| ≤ M),
      IsTraceClass (spectralActionOp
        (masslessDiracHamiltonian (sphereThreeDiracOp R) (isSelfAdjoint_sphereThreeDiracOp R)
          (c * (h / (2 * Real.pi))))
        (isSelfAdjoint_masslessDiracHamiltonian (sphereThreeDiracOp R)
          (isSelfAdjoint_sphereThreeDiracOp R) (c * (h / (2 * Real.pi))))
        (fNumber h q β z) hf_meas 0 hf_bdd) ∧
      spectralAction
        (masslessDiracHamiltonian (sphereThreeDiracOp R) (isSelfAdjoint_sphereThreeDiracOp R)
          (c * (h / (2 * Real.pi))))
        (isSelfAdjoint_masslessDiracHamiltonian (sphereThreeDiracOp R)
          (isSelfAdjoint_sphereThreeDiracOp R) (c * (h / (2 * Real.pi))))
        (fNumber h q β z) hf_meas 0 hf_bdd = sphereThreeMasslessNumber h c R q β z :=
  spectralAction_sphereThreeMassless (sphereThreeDiracOp R) (isSelfAdjoint_sphereThreeDiracOp R)
    hR hh hc hβ hz (hasSphereThreeDiracSpectrum_sphereThreeDiracOp hR)

/-- Concrete spectral-action reduction for the massive Hamiltonian of `sphereThreeDiracOp R`. -/
theorem spectralAction_sphereThreeDiracOp_massive {R h m q β z : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hm : 0 < m) (hβ : 0 < β) (hz : IsAdmissibleActivity q β 0 z) :
    ∃ (hf_meas : Measurable (fNumber h q β z))
      (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |fNumber h q β z t| ≤ M),
      IsTraceClass (spectralActionOp
        (massiveDiracHamiltonian (sphereThreeDiracOp R) (isSelfAdjoint_sphereThreeDiracOp R)
          (m / (h / (2 * Real.pi)) ^ 2))
        (isSelfAdjoint_massiveDiracHamiltonian (sphereThreeDiracOp R)
          (isSelfAdjoint_sphereThreeDiracOp R) (m / (h / (2 * Real.pi)) ^ 2))
        (fNumber h q β z) hf_meas 0 hf_bdd) ∧
      spectralAction
        (massiveDiracHamiltonian (sphereThreeDiracOp R) (isSelfAdjoint_sphereThreeDiracOp R)
          (m / (h / (2 * Real.pi)) ^ 2))
        (isSelfAdjoint_massiveDiracHamiltonian (sphereThreeDiracOp R)
          (isSelfAdjoint_sphereThreeDiracOp R) (m / (h / (2 * Real.pi)) ^ 2))
        (fNumber h q β z) hf_meas 0 hf_bdd = sphereThreeMassiveNumber h m R q β z :=
  spectralAction_sphereThreeMassive (sphereThreeDiracOp R) (isSelfAdjoint_sphereThreeDiracOp R)
    hR hh hm hβ hz (hasSphereThreeDiracSpectrum_sphereThreeDiracOp hR)

/-! ### 2. Massive $S_R^3$ Proposition (`Section 7`, L895–915) via Shifted 1D Poisson Summation -/

private def scaleCLE1D (ε : ℝ) (hε : ε ≠ 0) :
    EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := ε • x
  invFun x := ε⁻¹ • x
  left_inv x := by simp [smul_smul, hε]
  right_inv x := by simp [smul_smul, hε]
  map_add' x y := smul_add ε x y
  map_smul' r x := smul_comm ε r x
  continuous_toFun := continuous_const_smul ε
  continuous_invFun := continuous_const_smul ε⁻¹

private lemma exists_int_lattice_equiv1D :
    ∃ latEquiv : (Fin 1 → ℤ) ≃ₗ[ℤ]
        Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 1) ℝ)),
      ∀ k : Fin 1 → ℤ,
        (latEquiv k : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 (fun i : Fin 1 ↦ (k i : ℝ)) := by
  let o : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    EuclideanSpace.basisFun (Fin 1) ℝ
  have hrange_eq : Set.range (o.toBasis : Fin 1 → EuclideanSpace ℝ (Fin 1)) = Set.range o := by
    simp
  let e : (Fin 1 → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range o) :=
    ((o.toBasis.restrictScalars ℤ).equivFun.symm).trans
      (LinearEquiv.ofEq _ _ (by rw [hrange_eq]))
  refine ⟨e, fun k ↦ ?_⟩
  have hcoe_eq :
      ((e k : Submodule.span ℤ (Set.range o)) : EuclideanSpace ℝ (Fin 1)) =
        (((o.toBasis.restrictScalars ℤ).equivFun.symm k :
          Submodule.span ℤ (Set.range (o.toBasis : Fin 1 → EuclideanSpace ℝ (Fin 1)))) :
          EuclideanSpace ℝ (Fin 1)) := rfl
  rw [hcoe_eq, Basis.equivFun_symm_apply]
  have hsum_val :
      ((∑ i : Fin 1, k i • (o.toBasis.restrictScalars ℤ) i :
        Submodule.span ℤ (Set.range (o.toBasis : Fin 1 → EuclideanSpace ℝ (Fin 1)))) :
          EuclideanSpace ℝ (Fin 1)) =
        ∑ i : Fin 1, (k i : ℝ) • o i := by
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, Basis.restrictScalars_apply,
      OrthonormalBasis.coe_toBasis]
  rw [hsum_val]
  symm
  refine (o.sum_repr' (WithLp.toLp 2 (fun i : Fin 1 ↦ (k i : ℝ)))).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  dsimp only [o]
  rw [EuclideanSpace.basisFun_inner]

private lemma fourier_comp_smul_1d (G : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) {ε : ℝ} (hε : 0 < ε)
    (m : EuclideanSpace ℝ (Fin 1)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 1) ↦ G (ε • x)) m =
      ((ε⁻¹ : ℝ) : ℂ) * 𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ) (ε⁻¹ • m) := by
  simp_rw [Real.fourier_eq]
  have hlin : ∀ x : EuclideanSpace ℝ (Fin 1),
      Real.fourierChar (-⟪x, m⟫) • G (ε • x) =
        Real.fourierChar (-⟪ε • x, ε⁻¹ • m⟫) • G (ε • x) := fun x ↦ by
    congr 2
    rw [inner_smul_left, inner_smul_right]
    simp [hε.ne']
  simp_rw [hlin]
  have hs := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.fourierChar (-⟪y, ε⁻¹ • m⟫) • G y) ε (hR := hε.le)
  rw [finrank_euclideanSpace_fin, pow_one] at hs
  simpa only [Complex.real_smul] using hs

private lemma shifted_poisson_one_rapid_decay (G : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    IsLittleORapidDecay fun β : ℝ ↦
      (∑' k : ℤ, (G (Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re) -
        (Real.sqrt β)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 1), (G x).re := by
  obtain ⟨latEquiv, hlat_coe⟩ := exists_int_lattice_equiv1D
  let o := EuclideanSpace.basisFun (Fin 1) ℝ
  let v : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • o 0
  have hv_add : ∀ k : ℤ,
      v + (latEquiv (fun _ : Fin 1 ↦ k) : EuclideanSpace ℝ (Fin 1)) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2) := fun k ↦ by
    ext i
    rw [Fin.fin_one_eq_zero i]
    have h0 : o 0 0 = 1 := by simp [o, EuclideanSpace.basisFun_apply]
    dsimp only [v]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hlat_coe, h0]
    ring
  have hG_re_int : (𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ) 0).re =
      ∫ x : EuclideanSpace ℝ (Fin 1), (G x).re := by
    rw [Real.fourier_eq]
    have h0 : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.fourierChar (-⟪x, 0⟫) • G x) = G := by
      ext x; simp
    rw [h0]
    exact (Complex.reCLM.integral_comp_comm (G.integrable (μ := volume))).symm
  have hs_inv : Summable fun m : ℤ ↦ (1 + (m : ℝ) ^ 2)⁻¹ := by
    have hnat : Summable fun k : ℕ ↦ (1 + (k : ℝ) ^ 2)⁻¹ := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
      rw [one_div]
      exact inv_anti₀ (by positivity) (le_add_of_nonneg_left zero_le_one)
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr fun k ↦ by simp, hnat.congr fun k ↦ by simp⟩
  rw [isLittleORapidDecay_def]
  intro n
  let K : ℕ := 2 * n + 2
  let C_tot : ℝ := SchwartzMap.seminorm ℂ K 0 (𝓕 G) * 2 * ∑' m : ℤ, (1 + (m : ℝ) ^ 2)⁻¹
  have hO : (fun β : ℝ ↦
      (∑' k : ℤ, (G (Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re) -
        (Real.sqrt β)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 1), (G x).re) =O[𝓝[>] 0]
      fun β : ℝ ↦ β ^ ((n : ℝ) + 1 / 2) := by
    refine IsBigO.of_bound C_tot ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
    set ε : ℝ := Real.sqrt β
    have hε : 0 < ε := Real.sqrt_pos.mpr hβ.1
    let Gε : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE1D ε hε.ne') G
    have hGε_coe : (Gε : EuclideanSpace ℝ (Fin 1) → ℂ) = fun x ↦ G (ε • x) := rfl
    have hps := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis Gε o v
    let e1 : ℤ ≃ Submodule.span ℤ (Set.range o) :=
      (Equiv.funUnique (Fin 1) ℤ).symm.trans latEquiv.toEquiv
    have hlhs :
        (∑' ℓ : Submodule.span ℤ (Set.range o), Gε (v + ℓ)) =
          ∑' k : ℤ, G (ε • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2)) := by
      rw [← e1.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      change G (ε • (v + (latEquiv (fun _ : Fin 1 ↦ k) : EuclideanSpace ℝ (Fin 1)))) = _
      rw [hv_add k]
    let φF : ℤ → ℂ := fun m ↦
      𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ)
          (ε⁻¹ • (latEquiv (fun _ : Fin 1 ↦ m) : EuclideanSpace ℝ (Fin 1))) *
        Complex.exp (2 * Real.pi * Complex.I *
          ⟪v, (latEquiv (fun _ : Fin 1 ↦ m) : EuclideanSpace ℝ (Fin 1))⟫)
    have hnorm_φ : ∀ m : ℤ, ‖φF m‖ =
        ‖𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ)
          (ε⁻¹ • (latEquiv (fun _ : Fin 1 ↦ m) : EuclideanSpace ℝ (Fin 1)))‖ := fun m ↦ by
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I *
          ⟪v, (latEquiv (fun _ : Fin 1 ↦ m) : EuclideanSpace ℝ (Fin 1))⟫)‖ = 1 := by
        have hrew : 2 * Real.pi * Complex.I *
            ⟪v, (latEquiv (fun _ : Fin 1 ↦ m) : EuclideanSpace ℝ (Fin 1))⟫ =
            ((2 * Real.pi *
              ⟪v, (latEquiv (fun _ : Fin 1 ↦ m) : EuclideanSpace ℝ (Fin 1))⟫ : ℝ) : ℂ) *
              Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    have hterm_bd : ∀ m : ℤ, m ≠ 0 →
        ‖φF m‖ ≤ SchwartzMap.seminorm ℂ K 0 (𝓕 G) * 2 * ε ^ K * (1 + (m : ℝ) ^ 2)⁻¹ := by
      intro m hm
      rw [hnorm_φ m]
      let x := (latEquiv (fun _ : Fin 1 ↦ m) : EuclideanSpace ℝ (Fin 1))
      have hx_norm : ‖x‖ = |(m : ℝ)| := by
        dsimp only [x]
        rw [hlat_coe, EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      have hm1 : (1 : ℝ) ≤ ‖x‖ := by
        rw [hx_norm]; exact_mod_cast Int.one_le_abs hm
      have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hm1
      have hsch : ‖ε⁻¹ • x‖ ^ K *
          ‖𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ) (ε⁻¹ • x)‖ ≤
          SchwartzMap.seminorm ℂ K 0 (𝓕 G) := by
        simpa only [SchwartzMap.fourier_coe] using
          SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 G) K _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow, inv_pow] at hsch
      have hinv1 : ‖𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ) (ε⁻¹ • x)‖ ≤
          SchwartzMap.seminorm ℂ K 0 (𝓕 G) * ε ^ K / ‖x‖ ^ K := by
        rw [le_div_iff₀ (pow_pos hx_pos K)]
        calc ‖𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ) (ε⁻¹ • x)‖ * ‖x‖ ^ K
            = ((ε ^ K)⁻¹ * ‖x‖ ^ K *
                ‖𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ) (ε⁻¹ • x)‖) * ε ^ K := by
              field_simp [hε.ne']
          _ ≤ SchwartzMap.seminorm ℂ K 0 (𝓕 G) * ε ^ K :=
              mul_le_mul_of_nonneg_right hsch (pow_nonneg hε.le K)
      have hK_ge : (1 + (m : ℝ) ^ 2) / 2 ≤ ‖x‖ ^ K := by
        rw [hx_norm]
        have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        have hsq1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ |(m : ℝ)| ^ 2 := one_le_pow₀ hm_abs
          simpa only [sq_abs] using this
        have h1 : (1 + (m : ℝ) ^ 2) / 2 ≤ |(m : ℝ)| ^ 2 := by
          rw [div_le_iff₀ two_pos, sq_abs]
          linarith
        have hpow : |(m : ℝ)| ^ 2 ≤ |(m : ℝ)| ^ K :=
          pow_le_pow_right₀ hm_abs (by dsimp only [K]; omega)
        exact h1.trans hpow
      calc ‖𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ) (ε⁻¹ • x)‖
          ≤ SchwartzMap.seminorm ℂ K 0 (𝓕 G) * ε ^ K / ‖x‖ ^ K := hinv1
        _ ≤ SchwartzMap.seminorm ℂ K 0 (𝓕 G) * ε ^ K / ((1 + (m : ℝ) ^ 2) / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (apply_nonneg _ _) (pow_nonneg hε.le K))
              (by positivity) hK_ge
        _ = SchwartzMap.seminorm ℂ K 0 (𝓕 G) * 2 * ε ^ K * (1 + (m : ℝ) ^ 2)⁻¹ := by
            rw [div_div_eq_mul_div, div_eq_mul_inv]
            ring
    have hs_φ : Summable φF := by
      have hs_tail : Summable fun m : ↥{m : ℤ | m ≠ 0} ↦ φF m.1 := by
        refine Summable.of_norm_bounded ((hs_inv.subtype _).mul_left
          (SchwartzMap.seminorm ℂ K 0 (𝓕 G) * 2 * ε ^ K)) fun m ↦ ?_
        dsimp only [Function.comp_def]
        exact (hterm_bd m.1 m.2).trans_eq (by ring)
      have hs_ind : Summable (({m : ℤ | m ≠ 0} : Set ℤ).indicator φF) :=
        (summable_subtype_iff_indicator (s := {m : ℤ | m ≠ 0})).mp hs_tail
      have h0_sum : Summable (({0} : Set ℤ).indicator φF) :=
        (hasSum_ite_eq 0 (φF 0)).summable.congr fun m ↦ by by_cases hm : m = 0 <;> simp [hm]
      have hs_add := h0_sum.add hs_ind
      refine hs_add.congr fun m ↦ ?_
      by_cases hm : m = 0 <;> simp [hm]
    have hsplit : (∑' m : ℤ, φF m) =
        𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ) 0 + ∑' m : {m : ℤ // m ≠ 0}, φF m.1 := by
      have h0 : φF 0 = 𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ) 0 := by
        have hz_fn : (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 := rfl
        simp [φF, hz_fn]
      have hs1 : HasSum (({0} : Set ℤ).indicator φF) (𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ) 0) := by
        rw [← h0]
        refine (hasSum_ite_eq 0 (φF 0)).congr_fun fun m ↦ by
          by_cases hm : m = 0 <;> simp [hm]
      have hs2 : HasSum (({0} : Set ℤ)ᶜ.indicator φF) (∑' m : {m : ℤ // m ≠ 0}, φF m.1) := by
        have hc : ({0} : Set ℤ)ᶜ = {m : ℤ | m ≠ 0} := by ext; simp
        rw [hc]
        exact (hasSum_subtype_iff_indicator (f := φF) (s := {m : ℤ | m ≠ 0})).mp
          (hs_φ.subtype _).hasSum
      exact ((hs1.add hs2).congr_fun fun m ↦
        (congrFun (Set.indicator_self_add_compl ({0} : Set ℤ) φF) m).symm).tsum_eq
    have hrhs : (∑' m : Submodule.span ℤ (Set.range o),
          𝓕 (Gε : EuclideanSpace ℝ (Fin 1) → ℂ) m *
            cexp (2 * Real.pi * Complex.I * ⟪v, (m : EuclideanSpace ℝ (Fin 1))⟫)) =
        ((ε⁻¹ : ℝ) : ℂ) * (𝓕 (G : EuclideanSpace ℝ (Fin 1) → ℂ) 0 +
          ∑' m : {m : ℤ // m ≠ 0}, φF m.1) := by
      rw [← e1.tsum_eq, ← hsplit, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have he1m : (e1 m : EuclideanSpace ℝ (Fin 1)) =
          (latEquiv (fun _ : Fin 1 ↦ m) : EuclideanSpace ℝ (Fin 1)) := rfl
      rw [he1m, hGε_coe, fourier_comp_smul_1d G hε]
      dsimp only [φF]; ring
    rw [hlhs, hrhs] at hps
    have hs_lhs : Summable fun k : ℤ ↦
        G (ε • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2)) := by
      have hs_C := ZLattice.summable_poisson_left (Submodule.span ℤ (Set.range o)) Gε v
      refine (e1.summable_iff.mpr hs_C).congr fun k ↦ ?_
      change G (ε • (v + (latEquiv (fun _ : Fin 1 ↦ k) : EuclideanSpace ℝ (Fin 1)))) = _
      rw [hv_add k]
    have hre_ps := congrArg Complex.re hps
    rw [Complex.re_tsum hs_lhs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, hG_re_int, mul_add] at hre_ps
    have hdiff_eq :
        (∑' k : ℤ, (G (ε • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re) -
          ε⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 1), (G x).re =
        ε⁻¹ * (∑' m : {m : ℤ // m ≠ 0}, φF m.1).re := by
      rw [hre_ps, add_sub_cancel_left]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hβ.1.le _), hdiff_eq,
      abs_mul, abs_of_pos (inv_pos.mpr hε)]
    have hs_norm_tail : Summable fun m : {m : ℤ // m ≠ 0} ↦ ‖φF m.1‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ hterm_bd m.1 m.2) ((hs_inv.subtype _).mul_left _)
    have hre_abs : |(∑' m : {m : ℤ // m ≠ 0}, φF m.1).re| ≤
        C_tot * ε ^ K := by
      calc |(∑' m : {m : ℤ // m ≠ 0}, φF m.1).re|
          ≤ ‖∑' m : {m : ℤ // m ≠ 0}, φF m.1‖ := Complex.abs_re_le_norm _
        _ ≤ ∑' m : {m : ℤ // m ≠ 0}, ‖φF m.1‖ := norm_tsum_le_tsum_norm hs_norm_tail
        _ ≤ ∑' m : {m : ℤ // m ≠ 0},
              SchwartzMap.seminorm ℂ K 0 (𝓕 G) * 2 * ε ^ K * (1 + (m.1 : ℝ) ^ 2)⁻¹ :=
            hs_norm_tail.tsum_le_tsum (fun m ↦ hterm_bd m.1 m.2) ((hs_inv.subtype _).mul_left _)
        _ = SchwartzMap.seminorm ℂ K 0 (𝓕 G) * 2 * ε ^ K *
              ∑' m : {m : ℤ // m ≠ 0}, (1 + (m.1 : ℝ) ^ 2)⁻¹ := tsum_mul_left
        _ ≤ SchwartzMap.seminorm ℂ K 0 (𝓕 G) * 2 * ε ^ K * ∑' m : ℤ, (1 + (m : ℝ) ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (apply_nonneg _ _)
              (by norm_num)) (pow_nonneg hε.le K))
            change (∑' m : ↥{m : ℤ | m ≠ 0}, (1 + (m.1 : ℝ) ^ 2)⁻¹) ≤ _
            rw [tsum_subtype {m : ℤ | m ≠ 0} (fun m ↦ (1 + (m : ℝ) ^ 2)⁻¹)]
            exact (hs_inv.indicator _).tsum_le_tsum
              (Set.indicator_le' (fun _ _ ↦ le_rfl) fun _ _ ↦ by positivity) hs_inv
        _ = C_tot * ε ^ K := by dsimp only [C_tot]; ring
    have hpow_comb : ε⁻¹ * (C_tot * ε ^ K) = C_tot * β ^ ((n : ℝ) + 1 / 2) := by
      have hε_pow : ε ^ K = β ^ ((n : ℝ) + 1) := by
        rw [show ε = Real.sqrt β from rfl, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul hβ.1.le]
        congr 1; dsimp only [K]; push_cast; ring
      have hε_inv : ε⁻¹ = β ^ (-(1 / 2 : ℝ)) := by
        rw [show ε = Real.sqrt β from rfl, Real.sqrt_eq_rpow, ← Real.rpow_neg hβ.1.le]
      rw [hε_pow, hε_inv, mul_left_comm, ← Real.rpow_add hβ.1]
      congr 2; ring
    exact (mul_le_mul_of_nonneg_left hre_abs (inv_pos.mpr hε).le).trans_eq hpow_comb
  have ho : (fun β : ℝ ↦ β ^ ((n : ℝ) + 1 / 2)) =o[𝓝[>] 0] fun β : ℝ ↦ β ^ n := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) hp
      exact False.elim ((pow_pos hβ n).ne' hp)
    · have h0 : Tendsto (fun β : ℝ ↦ β ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
          tendsto_nhdsWithin_of_tendsto_nhds
            ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0)
      refine h0.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
      rw [← Real.rpow_natCast β n, ← Real.rpow_sub hβ]
      congr 1; ring
  exact hO.trans_isLittleO ho

private lemma inv_sub_mul_exp_schwartz1D {a q z : ℝ} (ha : 0 < a) (_hq_le : q ≤ 1)
    (hz : IsAdmissibleActivity q 1 0 z) :
    ∃ G : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ),
      ∀ x : EuclideanSpace ℝ (Fin 1),
        G x = (((z⁻¹ * Real.exp (a * ‖x‖ ^ 2) - q)⁻¹ : ℝ) : ℂ) := by
  have hexp0 : (0 : ℝ) < 1 - z * q := by
    have h1 := hz.one_sub_mul_exp_pos zero_le_one (le_refl (0 : ℝ))
    rwa [mul_zero, Real.exp_zero, mul_one] at h1
  obtain ⟨δ, hδ0, c₀, hc₀, hc_le⟩ :
      ∃ δ > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ t ∈ Set.Ioo (-δ) (1 + δ), c₀ ≤ 1 - z * q * t := by
    rcases le_or_gt q 0 with hq | hq
    · have hznq : 0 ≤ z * (-q) := mul_nonneg hz.pos.le (neg_nonneg.mpr hq)
      refine ⟨1 / (2 * (z * (-q) + 1)), div_pos one_pos (mul_pos two_pos (by linarith)),
        1 / 2, by norm_num, fun t ht ↦ ?_⟩
      have h1 : z * (-q) * (-t) ≤ z * (-q) * (1 / (2 * (z * (-q) + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1]) hznq
      have h2 : z * (-q) * (1 / (2 * (z * (-q) + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    · have hzq : 0 < z * q := mul_pos hz.pos hq
      refine ⟨(1 - z * q) / (2 * (z * q)), div_pos hexp0 (mul_pos two_pos hzq),
        (1 - z * q) / 2, half_pos hexp0, fun t ht ↦ ?_⟩
      have h1 : z * q * t ≤ z * q * (1 + (1 - z * q) / (2 * (z * q))) :=
        mul_le_mul_of_nonneg_left ht.2.le hzq.le
      have h2 : z * q * (1 + (1 - z * q) / (2 * (z * q))) = z * q + (1 - z * q) / 2 := by
        field_simp [hz.pos.ne', hq.ne']
      linarith
  let U : Set ℝ := Set.Ioo (-δ) (1 + δ)
  let φ : ℝ → ℂ := fun t ↦ ((z / (1 - z * q * t) : ℝ) : ℂ)
  have hden_ne : ∀ t ∈ U, 1 - z * q * t ≠ 0 := fun t ht ↦ (hc₀.trans_le (hc_le t ht)).ne'
  have hφ_smoothU : ContDiffOn ℝ ∞ φ U := by
    have hreal : ContDiffOn ℝ ∞ (fun t : ℝ ↦ z / (1 - z * q * t)) U :=
      contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)) hden_ne
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hreal
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hφ_smooth : ContDiffOn ℝ ∞ φ (Set.Icc (0 : ℝ) 1) := hφ_smoothU.mono hIcc_sub
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-a * ‖x‖ ^ 2)
  have hu_range : Set.range u ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ha.le) (sq_nonneg _))⟩
  have ha_re : (0 : ℂ).re < (a : ℂ).re := by simp [ha]
  let gau : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.gaussian ha_re
  have hu_temp : Function.HasTemperateGrowth u := by
    have hu_eq : u = fun x ↦ Complex.reCLM (gau x) := by
      ext x
      simp only [u, gau, SchwartzMap.gaussian_apply, Complex.reCLM_apply, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hu_eq]
    exact Complex.reCLM.hasTemperateGrowth.comp gau.hasTemperateGrowth
  have hφ_bd : ∀ N : ℕ, ∃ (k : ℕ) (C : ℝ), ∃ (_ : 0 ≤ C), ∀ n ≤ N, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDerivWithin ℝ n φ (Set.Icc (0 : ℝ) 1) x‖ ≤ C * (1 + ‖x‖) ^ k := by
    intro N
    have hbd_each : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedFDerivWithin ℝ n φ (Set.Icc (0 : ℝ) 1) x‖ ≤ C := fun n ↦ by
      have hcont : ContinuousOn (iteratedFDerivWithin ℝ n φ (Set.Icc (0 : ℝ) 1))
          (Set.Icc (0 : ℝ) 1) :=
        hφ_smooth.continuousOn_iteratedFDerivWithin (mod_cast le_top)
          (uniqueDiffOn_Icc zero_lt_one)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩
    choose Cn hCn0 hCn using hbd_each
    refine ⟨0, ∑ n ∈ Finset.range (N + 1), Cn n,
      Finset.sum_nonneg fun n _ ↦ hCn0 n, fun n hn x hx ↦ ?_⟩
    rw [pow_zero, mul_one]
    exact (hCn n x hx).trans (Finset.single_le_sum (fun m _ ↦ hCn0 m)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  have hcomp_temp : Function.HasTemperateGrowth (φ ∘ u) :=
    hu_temp.comp' hu_range (uniqueDiffOn_Icc zero_lt_one) hφ_smooth hφ_bd
  refine ⟨SchwartzMap.smulLeftCLM ℂ (φ ∘ u) gau, fun x ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hcomp_temp]
  simp only [Function.comp_def, smul_eq_mul, φ, u, gau, SchwartzMap.gaussian_apply,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul]
  congr 1
  have hexp : Real.exp (a * ‖x‖ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  have hu_mem : u x ∈ U := hIcc_sub (hu_range ⟨x, rfl⟩)
  have hden1 : 1 - z * q * Real.exp (-a * ‖x‖ ^ 2) ≠ 0 := hden_ne (u x) hu_mem
  have hden2 : z⁻¹ * Real.exp (a * ‖x‖ ^ 2) - q ≠ 0 := by
    have hp := hz.inv_mul_exp_sub_pos zero_le_one (mul_nonneg ha.le (sq_nonneg ‖x‖))
    rw [one_mul] at hp
    exact hp.ne'
  rw [neg_mul, Real.exp_neg]
  field_simp [hz.pos.ne', hexp, hden1, hden2]

private lemma integral_radial_1d {g : ℝ → ℝ}
    (hg : Integrable (fun p : EuclideanSpace ℝ (Fin 1) ↦ g ‖p‖)) :
    ∫ p : EuclideanSpace ℝ (Fin 1), g ‖p‖ = 2 * ∫ r in Set.Ioi (0 : ℝ), g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      simp at h0⟩⟩
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hg]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hsph : (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real Set.univ = 2 := by
    rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, hfin,
      ← solidAngle_eq_two_mul_pi_rpow_div_Gamma one_pos, solidAngle_one,
      ENNReal.toReal_ofReal (by norm_num)]
  have hconst : ∀ r : ℝ,
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          g ‖r • (u : EuclideanSpace ℝ (Fin 1))‖
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere = 2 * g |r| := fun r ↦ by
    have hnorm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖r • (u : EuclideanSpace ℝ (Fin 1))‖ = |r| := fun u ↦ by
      rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    simp_rw [hnorm, integral_const, smul_eq_mul, hsph]
  have hcongr :
      ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1) •
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          g ‖r • (u : EuclideanSpace ℝ (Fin 1))‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere =
      ∫ r in Set.Ioi (0 : ℝ), 2 * g r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [hfin, Nat.sub_self, pow_zero, one_smul, hconst r, abs_of_pos hr]
  rw [hcongr, integral_const_mul]

private lemma isLittleORapidDecay_div_id {F : ℝ → ℝ} (hF : IsLittleORapidDecay F) :
    IsLittleORapidDecay fun β : ℝ ↦ F β / β := by
  rw [isLittleORapidDecay_def] at hF ⊢
  intro n
  have h1 := hF (n + 1)
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [isLittleO_iff.mp h1 hc, eventually_mem_nhdsWithin] with β hβ_bd (hβ : 0 < β)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hβ, div_le_iff₀ hβ]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hβ.le (n + 1))] at hβ_bd
  calc |F β| ≤ c * β ^ (n + 1) := hβ_bd
    _ = c * ‖β ^ n‖ * β := by
        rw [Real.norm_of_nonneg (pow_nonneg hβ.le n), pow_succ]; ring

private lemma shifted_poisson_one_summable (G : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) {β : ℝ}
    (hβ : 0 < β) :
    Summable fun k : ℤ ↦
      (G (Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re := by
  obtain ⟨latEquiv, hlat_coe⟩ := exists_int_lattice_equiv1D
  let o := EuclideanSpace.basisFun (Fin 1) ℝ
  let v : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • o 0
  let ε : ℝ := Real.sqrt β
  have hε : 0 < ε := Real.sqrt_pos.mpr hβ
  let Gε : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE1D ε hε.ne') G
  let e1 : ℤ ≃ Submodule.span ℤ (Set.range o) :=
    (Equiv.funUnique (Fin 1) ℤ).symm.trans latEquiv.toEquiv
  have hs_C := ZLattice.summable_poisson_left (Submodule.span ℤ (Set.range o)) Gε v
  have hs_Z : Summable fun k : ℤ ↦
      G (ε • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2)) := by
    refine (e1.summable_iff.mpr hs_C).congr fun k ↦ ?_
    change G (ε • (v + (latEquiv (fun _ : Fin 1 ↦ k) : EuclideanSpace ℝ (Fin 1)))) = _
    congr 1
    ext i
    rw [Fin.fin_one_eq_zero i]
    have h0 : o 0 0 = 1 := by simp [o, EuclideanSpace.basisFun_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, v, h0, hlat_coe]
    ring
  exact Complex.reCLM.summable hs_Z

/-- Section 7, Massive $S_R^3$ Proposition (`asyquJTPArev.tex`, L895–902): `o(β^∞)` expansion
with explicit `β^{-3/2}` and `β^{-1/2}` leading asymptotics. -/
theorem sphereThreeMassiveNumber_asymptotic {h m R q z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hR : 0 < R) (_hq0 : -1 ≤ q) (hq1 : q ≤ 1)
    (hz : IsAdmissibleActivity q 1 0 z) :
    IsLittleORapidDecay fun β : ℝ ↦
      sphereThreeMassiveNumber h m R q β z -
        ((4 * Real.pi * (Real.sqrt (2 * m) * R) ^ 3 / (h / (2 * Real.pi)) ^ 2 *
            ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (z⁻¹ * Real.exp (y ^ 2) - q)) / β ^ (3 / 2 : ℝ) -
          (Real.pi * Real.sqrt (2 * m) * R *
            ∫ y in Set.Ioi (0 : ℝ), (z⁻¹ * Real.exp (y ^ 2) - q)⁻¹) / β ^ (1 / 2 : ℝ)) := by
  let ħ : ℝ := h / (2 * Real.pi)
  have hħ : 0 < ħ := by positivity
  let a : ℝ := ħ ^ 2 / (2 * m * R ^ 2)
  have ha : 0 < a := by positivity
  obtain ⟨G₁, hG₁⟩ := inv_sub_mul_exp_schwartz1D ha hq1 hz
  let coordCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  let sqC : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦
    ((Complex.ofRealCLM.comp coordCLM) x) * ((Complex.ofRealCLM.comp coordCLM) x)
  have hsqC_temp : Function.HasTemperateGrowth sqC :=
    (Complex.ofRealCLM.comp coordCLM).hasTemperateGrowth.mul
      (Complex.ofRealCLM.comp coordCLM).hasTemperateGrowth
  let G₂ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.smulLeftCLM ℂ sqC G₁
  have hG₂ : ∀ x : EuclideanSpace ℝ (Fin 1),
      G₂ x = (((‖x‖ ^ 2 * (z⁻¹ * Real.exp (a * ‖x‖ ^ 2) - q)⁻¹ : ℝ)) : ℂ) := fun x ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply hsqC_temp]
    have hcoord : coordCLM x = x 0 := EuclideanSpace.basisFun_inner (Fin 1) ℝ x 0
    have hnormsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hsq : sqC x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [sqC, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
      rw [hcoord, hnormsq]
      push_cast; ring
    rw [hsq, hG₁ x, smul_eq_mul]
    push_cast; ring
  have hP₁ := shifted_poisson_one_rapid_decay G₁
  have hP₂ := isLittleORapidDecay_div_id (shifted_poisson_one_rapid_decay G₂)
  have hG₁_int : (∫ x : EuclideanSpace ℝ (Fin 1), (G₁ x).re) =
      2 / Real.sqrt a * ∫ y in Set.Ioi (0 : ℝ), (z⁻¹ * Real.exp (y ^ 2) - q)⁻¹ := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (G₁ x).re) =
        fun x : EuclideanSpace ℝ (Fin 1) ↦ (z⁻¹ * Real.exp (a * ‖x‖ ^ 2) - q)⁻¹ := by
      ext x; rw [hG₁ x, Complex.ofReal_re]
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (z⁻¹ * Real.exp (a * ‖x‖ ^ 2) - q)⁻¹) := by
      rw [← hcongr]
      exact Complex.reCLM.integrable_comp (G₁.integrable (μ := volume))
    rw [hcongr, integral_radial_1d (g := fun r : ℝ ↦ (z⁻¹ * Real.exp (a * r ^ 2) - q)⁻¹) hint]
    have hs := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ (z⁻¹ * Real.exp (y ^ 2) - q)⁻¹) 0 (Real.sqrt_pos.mpr ha)
    simp only [mul_zero, smul_eq_mul] at hs
    have hsqa : ∀ r : ℝ, (Real.sqrt a * r) ^ 2 = a * r ^ 2 := fun r ↦ by
      rw [mul_pow, Real.sq_sqrt ha.le]
    simp_rw [hsqa] at hs
    rw [hs]
    ring
  have hG₂_int : (∫ x : EuclideanSpace ℝ (Fin 1), (G₂ x).re) =
      2 / (Real.sqrt a) ^ 3 * ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (z⁻¹ * Real.exp (y ^ 2) - q) := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (G₂ x).re) =
        fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 * (z⁻¹ * Real.exp (a * ‖x‖ ^ 2) - q)⁻¹ := by
      ext x; rw [hG₂ x, Complex.ofReal_re]
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ‖x‖ ^ 2 * (z⁻¹ * Real.exp (a * ‖x‖ ^ 2) - q)⁻¹) := by
      rw [← hcongr]
      exact Complex.reCLM.integrable_comp (G₂.integrable (μ := volume))
    rw [hcongr,
      integral_radial_1d (g := fun r : ℝ ↦ r ^ 2 * (z⁻¹ * Real.exp (a * r ^ 2) - q)⁻¹) hint]
    have hcongr_r : (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (z⁻¹ * Real.exp (a * r ^ 2) - q)⁻¹) =
        (Real.sqrt a)⁻¹ ^ 2 * ∫ r in Set.Ioi (0 : ℝ),
          (Real.sqrt a * r) ^ 2 / (z⁻¹ * Real.exp ((Real.sqrt a * r) ^ 2) - q) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
      rw [mul_pow, hsq, inv_pow, hsq, div_eq_mul_inv]
      field_simp [ha.ne']
    have hs := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ y ^ 2 / (z⁻¹ * Real.exp (y ^ 2) - q)) 0 (Real.sqrt_pos.mpr ha)
    simp only [mul_zero, smul_eq_mul] at hs
    rw [hcongr_r, hs]
    have hpow3 : (Real.sqrt a) ^ 3 = a * Real.sqrt a := by
      rw [pow_succ', Real.sq_sqrt ha.le]
      ring
    rw [inv_pow, Real.sq_sqrt ha.le, hpow3]
    field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']
  rw [isLittleORapidDecay_def] at hP₁ hP₂ ⊢
  intro n
  have hcomb := ((hP₂ n).sub ((hP₁ n).const_mul_left (1 / 4 : ℝ))).const_mul_left h
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β)
  have hβ_rad1 : Real.sqrt β = β ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow β
  have hβ_rad3 : β * Real.sqrt β = β ^ (3 / 2 : ℝ) := by
    rw [hβ_rad1, ← Real.rpow_one_add' hβ.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    congr 1; norm_num
  have hnorm_k : ∀ k : ℤ,
      ‖Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2)‖ ^ 2 =
        β * ((k : ℝ) + 1 / 2) ^ 2 := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg β), mul_pow, Real.sq_sqrt hβ.le,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have h_sum1 :
      (∑' k : ℤ, (G₁ (Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re) =
        ∑' k : ℤ, planckDist q β z (a * ((k : ℝ) + 1 / 2) ^ 2) :=
    tsum_congr fun k ↦ by
      rw [hG₁, Complex.ofReal_re, hnorm_k k, planckDist_def,
        show β * (a * ((k : ℝ) + 1 / 2) ^ 2) = a * (β * ((k : ℝ) + 1 / 2) ^ 2) by ring]
  have h_sum2 :
      (∑' k : ℤ, (G₂ (Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re) / β =
        ∑' k : ℤ, ((k : ℝ) + 1 / 2) ^ 2 * planckDist q β z (a * ((k : ℝ) + 1 / 2) ^ 2) := by
    rw [← tsum_div_const]
    refine tsum_congr fun k ↦ ?_
    rw [hG₂, Complex.ofReal_re, hnorm_k k, planckDist_def,
      show β * (a * ((k : ℝ) + 1 / 2) ^ 2) = a * (β * ((k : ℝ) + 1 / 2) ^ 2) by ring]
    field_simp [hβ.ne']
  have hs_1 : Summable fun k : ℤ ↦ planckDist q β z (a * ((k : ℝ) + 1 / 2) ^ 2) :=
    (shifted_poisson_one_summable G₁ hβ).congr fun k ↦ by
      rw [hG₁, Complex.ofReal_re, hnorm_k k, planckDist_def,
        show β * (a * ((k : ℝ) + 1 / 2) ^ 2) = a * (β * ((k : ℝ) + 1 / 2) ^ 2) by ring]
  have hs_2 : Summable fun k : ℤ ↦
      ((k : ℝ) + 1 / 2) ^ 2 * planckDist q β z (a * ((k : ℝ) + 1 / 2) ^ 2) :=
    ((shifted_poisson_one_summable G₂ hβ).div_const β).congr fun k ↦ by
      rw [hG₂, Complex.ofReal_re, hnorm_k k, planckDist_def,
        show β * (a * ((k : ℝ) + 1 / 2) ^ 2) = a * (β * ((k : ℝ) + 1 / 2) ^ 2) by ring]
      field_simp [hβ.ne']
  have hS_eq :
      h * ((∑' k : ℤ, (G₂ (Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re) /
            β -
          (1 / 4 : ℝ) *
            ∑' k : ℤ, (G₁ (Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re) =
        sphereThreeMassiveNumber h m R q β z := by
    rw [h_sum2, h_sum1, ← tsum_mul_left, ← hs_2.tsum_sub (hs_1.mul_left _),
      sphereThreeMassiveNumber_def]
    congr 1
    refine tsum_congr fun k ↦ ?_
    dsimp only [a, ħ]
    ring
  have hsqrta : Real.sqrt a = ħ / (Real.sqrt (2 * m) * R) := by
    rw [show a = (ħ / (Real.sqrt (2 * m) * R)) ^ 2 by
      dsimp only [a, ħ]
      have hsq : Real.sqrt (2 * m) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
      rw [div_pow, div_pow, mul_pow, mul_pow, hsq]
      field_simp [Real.pi_ne_zero, hm.ne', hR.ne'], Real.sqrt_sq (by positivity)]
  have hmain_eq :
      h * (((Real.sqrt β)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 1), (G₂ x).re) / β -
          (1 / 4 : ℝ) * ((Real.sqrt β)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 1), (G₁ x).re)) =
        (4 * Real.pi * (Real.sqrt (2 * m) * R) ^ 3 / (h / (2 * Real.pi)) ^ 2 *
            ∫ y in Set.Ioi (0 : ℝ), y ^ 2 / (z⁻¹ * Real.exp (y ^ 2) - q)) / β ^ (3 / 2 : ℝ) -
          (Real.pi * Real.sqrt (2 * m) * R *
            ∫ y in Set.Ioi (0 : ℝ), (z⁻¹ * Real.exp (y ^ 2) - q)⁻¹) / β ^ (1 / 2 : ℝ) := by
    rw [hG₂_int, hG₁_int, hsqrta, ← hβ_rad3, ← hβ_rad1]
    have hsqrt_beta_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hsqrt2m_pos : 0 < Real.sqrt (2 * m) := Real.sqrt_pos.mpr (by positivity)
    have hh_eq : h = 2 * Real.pi * ħ := by
      dsimp only [ħ]
      field_simp [Real.pi_ne_zero]
    have h_ħ : (h / (2 * Real.pi)) = ħ := rfl
    rw [h_ħ, hh_eq]
    field_simp [hħ.ne', Real.pi_ne_zero, hsqrt2m_pos.ne', hR.ne', hsqrt_beta_pos.ne', hβ.ne']
    ring
  calc
    h * (((∑' k : ℤ, (G₂ (Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re) -
            (Real.sqrt β)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 1), (G₂ x).re) / β -
          (1 / 4 : ℝ) *
            ((∑' k : ℤ, (G₁ (Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re) -
              (Real.sqrt β)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 1), (G₁ x).re))
        = h * ((∑' k : ℤ,
              (G₂ (Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re) / β -
            (1 / 4 : ℝ) *
              ∑' k : ℤ, (G₁ (Real.sqrt β • WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ) + 1 / 2))).re) -
          h * (((Real.sqrt β)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 1), (G₂ x).re) / β -
            (1 / 4 : ℝ) * ((Real.sqrt β)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin 1), (G₁ x).re)) := by
            ring
    _ = _ := by rw [hS_eq, hmain_eq]

end Papers.arxiv_2210_06395
