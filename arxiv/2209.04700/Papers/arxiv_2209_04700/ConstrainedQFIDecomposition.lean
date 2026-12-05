module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Quadratic first integrals of constrained autonomous conservative dynamical systems with
   fixed energy", arXiv:2209.04700 (v1), https://arxiv.org/abs/2209.04700, DOI:
   https://doi.org/10.3390/sym14091870. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04700.ConstrainedGeodesics
public import Papers.arxiv_2209_04700.ConstrainedQFI
public import Papers.arxiv_2209_04700.ConstrainedQFICompleteness
public import Papers.arxiv_2209_04700.ConstrainedQFISameDegree
public import Papers.arxiv_2209_04700.Defs

import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Appendix Cases I and II: Parity Decomposition and Polynomial Completeness

Formalizes the parity decomposition of Case I (`m₁ = m₂ = m`), the explicit small-degree cases
`m = 0, 1, 2, 3`, the zero-padding reduction of Case II (`m₁ ≠ m₂` finite), and full polynomial
completeness of Theorem 1 (`theorem.energy.constrained.systems`) and its geodesic specialization
Theorem 2 (`theorem.geodesics.constrained`) from Appendix `sec.solution` of Mitsopoulos and
Tsamparlis (2022), `arXiv:2209.04700v1` (`Symmetry` 14(9), 1870, `main.tex:1116-1218`), under
standard Lean axioms.

## Main declarations
- `poly_same_deg_even_decomposition`, `poly_same_deg_odd_decomposition`: general Case I parity
  decomposition into `qfiTypeOne` and `qfiTypeTwo`.
- `poly_deg_zero_split`, `poly_deg_one_split`, `poly_deg_two_split`, `poly_deg_three_split`:
  explicit `m = 0, 1, 2, 3` decompositions (`eq.cons14`--`eq.cons17`).
- `padPolyC`, `padPolyL`, `polyK₂_padPolyC`, `polyK₁_padPolyL`: zero-padding for Case II
  (`m₁ ≠ m₂` finite).
- `theorem1_polynomial_completeness`, `theorem2_polynomial_completeness`: finite-degree polynomial
  completeness for Theorem 1 and its geodesic specialization Theorem 2 (`V = 0`).

## Source correspondence
`main.tex` (`arXiv:2209.04700v1`, Appendix ,
lines 1116--1218): -- and Case II.

## Formalization Notes
None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

section Helpers

private theorem isConstrainedQFI_congr_on_trajectory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {V : M → ℝ} {E₀ : ℝ}
    {I₁ I₂ : ℝ → Π x : M, TangentSpace I x → ℝ} (hI₁ : IsConstrainedQFI g V E₀ I₁)
    (heq : ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsConstrainedTrajectoryOn g V E₀ γ s →
      ∀ t ∈ s, I₁ t (γ t) (curveVelocityWithin I γ s t) =
        I₂ t (γ t) (curveVelocityWithin I γ s t)) : IsConstrainedQFI g V E₀ I₂ := by
  rw [isConstrainedQFI_iff] at hI₁ ⊢; intro γ s hconn hγ t₁ t₂ ht₁ ht₂
  rw [← heq hγ t₁ ht₁, ← heq hγ t₂ ht₂]; exact hI₁ hconn hγ ht₁ ht₂

end Helpers

/-! ### 1. Case I Parity Decomposition (`I_{(ℓ)1}`, `I_{(ℓ)2}`) and Explicit `m = 0, 1, 2, 3` -/

section ParityDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {V : M → ℝ} {E₀ : ℝ}

private lemma sum_fin_split_even {ℓ : ℕ} (f : ℕ → ℝ) :
    ∑ k : Fin (2 * ℓ), f k.1 =
      ∑ j : Fin ℓ, f (2 * j.1) + ∑ j : Fin ℓ, f (2 * j.1 + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [show 2 * (ℓ + 1) = (2 * ℓ + 1) + 1 from by omega, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; ring

private lemma sum_fin_split_odd {ℓ : ℕ} (f : ℕ → ℝ) :
    ∑ k : Fin (2 * ℓ + 1), f k.1 =
      ∑ j : Fin (ℓ + 1), f (2 * j.1) + ∑ j : Fin ℓ, f (2 * j.1 + 1) := by
  rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
  rw [sum_fin_split_even, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]; ring

private lemma sum_fin_split_even_succ {ℓ : ℕ} (f : ℕ → ℝ) :
    ∑ k : Fin (2 * ℓ + 2), f k.1 =
      ∑ j : Fin (ℓ + 1), f (2 * j.1) + ∑ j : Fin (ℓ + 1), f (2 * j.1 + 1) := by
  rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
  rw [sum_fin_split_odd]
  conv_rhs => rhs; rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- **Even-degree Case I decomposition (`m = 2 ℓ`, `main.tex:1193-1215`)**:
splits into `qfiTypeOne` (length `ℓ`) and `qfiTypeTwo` (length `ℓ + 1`), both satisfying the
Theorem 1 conditions and summing to `evalQuadraticForm` on the energy constraint surface. -/
theorem poly_same_deg_even_decomposition {ℓ : ℕ}
    {C : Fin (2 * ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin (2 * ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) (2 * ℓ) C) (polyK₁ (I := I) (2 * ℓ) L)
      K₀ ψ X) (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E) :
    let L₁ : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ := fun k ↦ L ⟨2 * k.1 + 1, by omega⟩
    let Y₁ : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ :=
      fun k ↦ polyReducibleAssoc g (2 * ℓ) C L ⟨2 * k.1 + 1, by omega⟩
    let L₂ : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ := fun k ↦ L ⟨2 * k.1, by omega⟩
    let Y₂ : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ := fun k ↦
      if hk : k.1 < ℓ then polyReducibleAssoc g (2 * ℓ) C L ⟨2 * k.1, by omega⟩ else
        fun x ↦ mvfderiv I (polyTopFactor g (2 * ℓ) L) x
    IsTypeOneQFICondition g V E₀ ℓ (C 0) (g.cktAssociatedOneForm (C 0)) L₁ Y₁ (K₀ 0) ∧
      IsTypeTwoQFICondition g V E₀ ℓ L₂ Y₂ ∧
      IsConstrainedQFI g V E₀ (qfiTypeOne g V ℓ (C 0) L₁ (K₀ 0)) ∧
      IsConstrainedQFI g V E₀ (qfiTypeTwo g V ℓ L₂) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
        evalQuadraticForm (I := I) (polyK₂ (I := I) (2 * ℓ) C) (polyK₁ (I := I) (2 * ℓ) L)
            K₀ t x v =
          qfiTypeOne g V ℓ (C 0) L₁ (K₀ 0) t x v + qfiTypeTwo g V ℓ L₂ t x v := by
  intro L₁ Y₁ L₂ Y₂
  have hT1 : IsTypeOneQFICondition g V E₀ ℓ (C 0) (g.cktAssociatedOneForm (C 0)) L₁ Y₁ (K₀ 0) :=
    { smoothV := hV
      smoothL := fun k ↦ poly_contMDiff_L h ⟨2 * k.1 + 1, by omega⟩
      smoothG := h.smooth₀.contMDiff_at 0
      ckt₀ := poly_ckt_C h 0
      ckt_L := fun k ↦ poly_symmDeriv_isConformalKillingTensor2With h hn ⟨2 * k.1 + 1, by omega⟩
      cond_top := fun hℓ x u ↦ by
        have h2m : 0 < 2 * ℓ := by omega
        have hpen := poly_penult_cond h hV hn h2m x u
        have hidx : (⟨2 * ℓ - 1, Nat.sub_lt h2m Nat.one_pos⟩ : Fin (2 * ℓ)) =
            ⟨2 * (ℓ - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simpa [L₁, Y₁, hidx] using hpen
      cond_rec := fun k hk x u ↦ by
        have hrec := poly_rec_cond h hV hn ⟨2 * k.1 + 1, by omega⟩ (by dsimp; omega) x u
        dsimp only [L₁, Y₁]
        rw [show (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * ℓ)).castSucc = ⟨2 * k.1 + 1, by omega⟩ by
            ext; simp,
          show (⟨2 * k.1 + 1 + 2, by omega⟩ : Fin (2 * ℓ + 1)) = ⟨2 * (k.1 + 1) + 1, by omega⟩ by
            ext; dsimp; omega] at hrec
        rw [hrec]; push_cast; ring
      cond_G := fun x u ↦ by
        have hG := poly_G_cond h hV hn x u
        by_cases hℓ : 0 < ℓ
        · have h2m : 0 < 2 * ℓ := by omega
          simpa [L₁, hℓ, h2m] using hG
        · have h2m : ¬ 0 < 2 * ℓ := by omega
          simpa [hℓ, h2m] using hG }
  have hT2 : IsTypeTwoQFICondition g V E₀ ℓ L₂ Y₂ :=
    { smoothV := hV
      smoothL := fun k ↦ poly_contMDiff_L h ⟨2 * k.1, by omega⟩
      ckt_L := fun k ↦ by
        by_cases hk : k.1 < ℓ
        · simp only [Y₂, hk, ↓reduceDIte]
          exact poly_symmDeriv_isConformalKillingTensor2With h hn ⟨2 * k.1, by omega⟩
        · have hlast : k = Fin.last ℓ := Fin.ext (by simp [Fin.last]; omega)
          subst hlast
          have hnot : ¬ (Fin.last ℓ).1 < ℓ := by simp [Fin.last]
          have htop : (⟨2 * (Fin.last ℓ).1, by omega⟩ : Fin (2 * ℓ + 1)) = Fin.last (2 * ℓ) :=
            Fin.ext (by simp [Fin.last])
          have hckv : (fun x ↦ g.symmCovDerivOneForm (L (Fin.last (2 * ℓ))) x) =
              fun x ↦ polyTopFactor g (2 * ℓ) L x • g x :=
            funext (poly_last_symmCovDeriv_eq h hn)
          simp only [Y₂, hnot, ↓reduceDIte, L₂, htop, hckv]
          exact g.isConformalKillingTensor2With_smul_metric (poly_contMDiff_topFactor h)
      cond_top := fun x u ↦ by
        have hnot : ¬ (Fin.last ℓ).1 < ℓ := by simp [Fin.last]
        have htop : (⟨2 * (Fin.last ℓ).1, by omega⟩ : Fin (2 * ℓ + 1)) = Fin.last (2 * ℓ) :=
          Fin.ext (by simp [Fin.last])
        simp only [Y₂, hnot, ↓reduceDIte, L₂, htop]
        exact poly_top_cond h hV hn x u
      cond_rec := fun k hk x u ↦ by
        have hrec := poly_rec_cond h hV hn ⟨2 * k.1, by omega⟩ (by dsimp; omega) x u
        simp only [Y₂, hk, ↓reduceDIte, L₂]
        rw [show (⟨2 * k.1, by omega⟩ : Fin (2 * ℓ)).castSucc = ⟨2 * k.1, by omega⟩ by ext; simp,
          show (⟨2 * k.1 + 2, by omega⟩ : Fin (2 * ℓ + 1)) = ⟨2 * (k.1 + 1), by omega⟩ by
            ext; dsimp; omega] at hrec
        rw [hrec]; push_cast; ring }
  refine ⟨hT1, hT2, hT1.isConstrainedQFI, hT2.isConstrainedQFI, fun t x v hcon ↦ ?_⟩
  have hgv : g x v v = -2 * (V x - E₀) := by rw [energyConstraintResidual_apply] at hcon; linarith
  rw [poly_evalQuadraticForm_eq_qfim h hn t hcon, qfiTypeOne_apply, qfiTypeTwo_apply]
  dsimp only [L₁, L₂]
  have hs1 := sum_fin_split_even (ℓ := ℓ) fun k ↦ if hk : k < 2 * ℓ then
    (t ^ (k + 1) / (k + 1 : ℝ)) * g.symmCovDerivOneForm (L ⟨k, by omega⟩) x v v else 0
  have hs2 := sum_fin_split_odd (ℓ := ℓ) fun k ↦ if hk : k < 2 * ℓ + 1 then
    t ^ k * L ⟨k, hk⟩ x v else 0
  have hs3 := sum_fin_split_even (ℓ := ℓ) fun k ↦ if hk : k < 2 * ℓ then
    (t ^ (k + 1) / (k + 1 : ℝ)) * L ⟨k, by omega⟩ x (lorentzGrad g V x) else 0
  have hs1' : ∑ k : Fin (2 * ℓ), (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
        g.symmCovDerivOneForm (L k.castSucc) x v v =
      ∑ j : Fin ℓ, (t ^ (2 * j.1 + 1) / (2 * j.1 + 1 : ℝ)) *
          g.symmCovDerivOneForm (L ⟨2 * j.1, by omega⟩) x v v +
        ∑ j : Fin ℓ, (t ^ (2 * (j.1 + 1)) / (2 * (j.1 + 1) : ℝ)) *
          g.symmCovDerivOneForm (L ⟨2 * j.1 + 1, by omega⟩) x v v := by
    rw [show (∑ k : Fin (2 * ℓ), (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          g.symmCovDerivOneForm (L k.castSucc) x v v) =
        ∑ k : Fin (2 * ℓ), if hk : k.1 < 2 * ℓ then (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          g.symmCovDerivOneForm (L ⟨k.1, by omega⟩) x v v else 0 from
      Finset.sum_congr rfl fun k _ ↦ by have hk := k.isLt; simp only [hk, ↓reduceDIte]; rfl, hs1]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · have hk : 2 * j.1 < 2 * ℓ := by omega
      simp only [hk, ↓reduceDIte]; push_cast; rfl
    · have hk : 2 * j.1 + 1 < 2 * ℓ := by omega
      simp only [hk, ↓reduceDIte, show 2 * j.1 + 1 + 1 = 2 * (j.1 + 1) by omega]
      push_cast; rw [show 2 * (j.1 : ℝ) + 1 + 1 = 2 * ((j.1 : ℝ) + 1) by ring]
  have hs2' : ∑ J : Fin (2 * ℓ + 1), t ^ J.1 * L J x v =
      ∑ j : Fin (ℓ + 1), t ^ (2 * j.1) * L ⟨2 * j.1, by omega⟩ x v +
        ∑ j : Fin ℓ, t ^ (2 * j.1 + 1) * L ⟨2 * j.1 + 1, by omega⟩ x v := by
    rw [show (∑ J : Fin (2 * ℓ + 1), t ^ J.1 * L J x v) =
        ∑ J : Fin (2 * ℓ + 1), if hk : J.1 < 2 * ℓ + 1 then t ^ J.1 * L ⟨J.1, hk⟩ x v else 0
        from Finset.sum_congr rfl fun J _ ↦ by
          have hk := J.isLt; simp only [hk, ↓reduceDIte], hs2]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · have hk : 2 * j.1 < 2 * ℓ + 1 := by omega
      simp only [hk, ↓reduceDIte]
    · have hk : 2 * j.1 + 1 < 2 * ℓ + 1 := by omega
      simp only [hk, ↓reduceDIte]
  have hs3' : ∑ k : Fin (2 * ℓ), (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
        L k.castSucc x (lorentzGrad g V x) =
      ∑ j : Fin ℓ, (t ^ (2 * j.1 + 1) / (2 * j.1 + 1 : ℝ)) *
          L ⟨2 * j.1, by omega⟩ x (lorentzGrad g V x) +
        ∑ j : Fin ℓ, (t ^ (2 * (j.1 + 1)) / (2 * (j.1 + 1) : ℝ)) *
          L ⟨2 * j.1 + 1, by omega⟩ x (lorentzGrad g V x) := by
    rw [show (∑ k : Fin (2 * ℓ), (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          L k.castSucc x (lorentzGrad g V x)) =
        ∑ k : Fin (2 * ℓ), if hk : k.1 < 2 * ℓ then (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          L ⟨k.1, by omega⟩ x (lorentzGrad g V x) else 0 from
      Finset.sum_congr rfl fun k _ ↦ by have hk := k.isLt; simp only [hk, ↓reduceDIte]; rfl, hs3]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · have hk : 2 * j.1 < 2 * ℓ := by omega
      simp only [hk, ↓reduceDIte]; push_cast; rfl
    · have hk : 2 * j.1 + 1 < 2 * ℓ := by omega
      simp only [hk, ↓reduceDIte, show 2 * j.1 + 1 + 1 = 2 * (j.1 + 1) by omega]
      push_cast; rw [show 2 * (j.1 : ℝ) + 1 + 1 = 2 * ((j.1 : ℝ) + 1) by ring]
  have h2_last : ∑ j : Fin (ℓ + 1), (-(t ^ (2 * j.1 + 1) / (2 * j.1 + 1 : ℝ)) *
        g.symmCovDerivOneForm (L ⟨2 * j.1, by omega⟩) x v v +
        t ^ (2 * j.1) * L ⟨2 * j.1, by omega⟩ x v +
        (t ^ (2 * j.1 + 1) / (2 * j.1 + 1 : ℝ)) * L ⟨2 * j.1, by omega⟩ x (lorentzGrad g V x)) =
      (-∑ j : Fin ℓ, (t ^ (2 * j.1 + 1) / (2 * j.1 + 1 : ℝ)) *
          g.symmCovDerivOneForm (L ⟨2 * j.1, by omega⟩) x v v +
        ∑ j : Fin (ℓ + 1), t ^ (2 * j.1) * L ⟨2 * j.1, by omega⟩ x v +
        ∑ j : Fin ℓ, (t ^ (2 * j.1 + 1) / (2 * j.1 + 1 : ℝ)) *
          L ⟨2 * j.1, by omega⟩ x (lorentzGrad g V x)) +
      (L (Fin.last (2 * ℓ)) x (lorentzGrad g V x) + 2 * (V x - E₀) * polyTopFactor g (2 * ℓ) L x) *
        (t ^ (2 * ℓ + 1) / (2 * ℓ + 1 : ℝ)) := by
    rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have htop : (⟨2 * ℓ, by omega⟩ : Fin (2 * ℓ + 1)) = Fin.last (2 * ℓ) := Fin.ext rfl
    rw [htop, poly_last_symmCovDeriv_eq h hn x, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      hgv]
    ring
  rw [hs1', hs2', hs3', h2_last]; push_cast; ring

/-- **Odd-degree Case I decomposition (`m = 2 ℓ + 1`, `main.tex:1193-1215`)**:
splits into `qfiTypeOne` (length `ℓ + 1`) and `qfiTypeTwo` (length `ℓ + 1`), both satisfying the
Theorem 1 conditions and summing to `evalQuadraticForm` on the energy constraint surface. -/
theorem poly_same_deg_odd_decomposition {ℓ : ℕ}
    {C : Fin (2 * ℓ + 2) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin (2 * ℓ + 2) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) (2 * ℓ + 1) C)
      (polyK₁ (I := I) (2 * ℓ + 1) L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E) :
    let L₁ : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ := fun k ↦ L ⟨2 * k.1 + 1, by omega⟩
    let Y₁ : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ := fun k ↦
      if hk : k.1 < ℓ then polyReducibleAssoc g (2 * ℓ + 1) C L ⟨2 * k.1 + 1, by omega⟩ else
        fun x ↦ mvfderiv I (polyTopFactor g (2 * ℓ + 1) L) x
    let L₂ : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ := fun k ↦ L ⟨2 * k.1, by omega⟩
    let Y₂ : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ :=
      fun k ↦ polyReducibleAssoc g (2 * ℓ + 1) C L ⟨2 * k.1, by omega⟩
    IsTypeOneQFICondition g V E₀ (ℓ + 1) (C 0) (g.cktAssociatedOneForm (C 0)) L₁ Y₁ (K₀ 0) ∧
      IsTypeTwoQFICondition g V E₀ ℓ L₂ Y₂ ∧
      IsConstrainedQFI g V E₀ (qfiTypeOne g V (ℓ + 1) (C 0) L₁ (K₀ 0)) ∧
      IsConstrainedQFI g V E₀ (qfiTypeTwo g V ℓ L₂) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
        evalQuadraticForm (I := I) (polyK₂ (I := I) (2 * ℓ + 1) C)
            (polyK₁ (I := I) (2 * ℓ + 1) L) K₀ t x v =
          qfiTypeOne g V (ℓ + 1) (C 0) L₁ (K₀ 0) t x v + qfiTypeTwo g V ℓ L₂ t x v := by
  intro L₁ Y₁ L₂ Y₂
  have hT1 :
      IsTypeOneQFICondition g V E₀ (ℓ + 1) (C 0) (g.cktAssociatedOneForm (C 0)) L₁ Y₁ (K₀ 0) :=
    { smoothV := hV
      smoothL := fun k ↦ poly_contMDiff_L h ⟨2 * k.1 + 1, by omega⟩
      smoothG := h.smooth₀.contMDiff_at 0
      ckt₀ := poly_ckt_C h 0
      ckt_L := fun k ↦ by
        by_cases hk : k.1 < ℓ
        · simp only [Y₁, hk, ↓reduceDIte]
          exact poly_symmDeriv_isConformalKillingTensor2With h hn ⟨2 * k.1 + 1, by omega⟩
        · have hlast : k = Fin.last ℓ := Fin.ext (by dsimp; omega)
          subst hlast
          have htop : (⟨2 * ℓ + 1, by omega⟩ : Fin (2 * ℓ + 2)) = Fin.last (2 * ℓ + 1) :=
            Fin.ext (by simp [Fin.last])
          have hckv : (fun x ↦ g.symmCovDerivOneForm (L (Fin.last (2 * ℓ + 1))) x) =
              fun x ↦ polyTopFactor g (2 * ℓ + 1) L x • g x :=
            funext (poly_last_symmCovDeriv_eq h hn)
          simp only [Y₁, L₁, Fin.val_last, lt_self_iff_false, ↓reduceDIte, htop, hckv]
          exact g.isConformalKillingTensor2With_smul_metric (poly_contMDiff_topFactor h)
      cond_top := fun _ x u ↦ by
        have htop : (⟨2 * ℓ + 1, by omega⟩ : Fin (2 * ℓ + 2)) = Fin.last (2 * ℓ + 1) :=
          Fin.ext (by simp [Fin.last])
        simp only [Y₁, L₁, Nat.add_sub_cancel, lt_self_iff_false, ↓reduceDIte, htop]
        exact poly_top_cond h hV hn x u
      cond_rec := fun k hk x u ↦ by
        have hk' : k.1 < ℓ := Nat.succ_lt_succ_iff.mp hk
        have hrec := poly_rec_cond h hV hn ⟨2 * k.1 + 1, by omega⟩ (by dsimp; omega) x u
        simp only [Y₁, hk', ↓reduceDIte, L₁]
        rw [show (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * ℓ + 1)).castSucc = ⟨2 * k.1 + 1, by omega⟩ by
            ext; simp,
          show (⟨2 * k.1 + 1 + 2, by omega⟩ : Fin (2 * ℓ + 2)) = ⟨2 * (k.1 + 1) + 1, by omega⟩ by
            ext; dsimp; omega] at hrec
        rw [hrec]; push_cast; ring
      cond_G := fun x u ↦ by
        simpa [L₁, Nat.succ_pos] using poly_G_cond h hV hn x u }
  have hT2 : IsTypeTwoQFICondition g V E₀ ℓ L₂ Y₂ :=
    { smoothV := hV
      smoothL := fun k ↦ poly_contMDiff_L h ⟨2 * k.1, by omega⟩
      ckt_L := fun k ↦ poly_symmDeriv_isConformalKillingTensor2With h hn ⟨2 * k.1, by omega⟩
      cond_top := fun x u ↦ by
        have hpen := poly_penult_cond h hV hn (Nat.succ_pos (2 * ℓ)) x u
        have hidx : (⟨(2 * ℓ + 1) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ :
            Fin (2 * ℓ + 1)) = ⟨2 * (Fin.last ℓ).1, by omega⟩ :=
          Fin.ext (by simp [Fin.last])
        simpa [L₂, Y₂, hidx] using hpen
      cond_rec := fun k hk x u ↦ by
        have hrec := poly_rec_cond h hV hn ⟨2 * k.1, by omega⟩ (by dsimp; omega) x u
        dsimp only [L₂, Y₂]
        rw [show (⟨2 * k.1, by omega⟩ : Fin (2 * ℓ + 1)).castSucc = ⟨2 * k.1, by omega⟩ by
            ext; simp,
          show (⟨2 * k.1 + 2, by omega⟩ : Fin (2 * ℓ + 2)) = ⟨2 * (k.1 + 1), by omega⟩ by
            ext; dsimp; omega] at hrec
        rw [hrec]; push_cast; ring }
  refine ⟨hT1, hT2, hT1.isConstrainedQFI, hT2.isConstrainedQFI, fun t x v hcon ↦ ?_⟩
  have hgv : g x v v = -2 * (V x - E₀) := by rw [energyConstraintResidual_apply] at hcon; linarith
  rw [poly_evalQuadraticForm_eq_qfim h hn t hcon, qfiTypeOne_apply, qfiTypeTwo_apply]
  dsimp only [L₁, L₂]
  have hs1 := sum_fin_split_odd (ℓ := ℓ) fun k ↦ if hk : k < 2 * ℓ + 1 then
    (t ^ (k + 1) / (k + 1 : ℝ)) * g.symmCovDerivOneForm (L ⟨k, by omega⟩) x v v else 0
  have hs2 := sum_fin_split_even_succ (ℓ := ℓ) fun k ↦ if hk : k < 2 * ℓ + 2 then
    t ^ k * L ⟨k, hk⟩ x v else 0
  have hs3 := sum_fin_split_odd (ℓ := ℓ) fun k ↦ if hk : k < 2 * ℓ + 1 then
    (t ^ (k + 1) / (k + 1 : ℝ)) * L ⟨k, by omega⟩ x (lorentzGrad g V x) else 0
  have hs1' : ∑ k : Fin (2 * ℓ + 1), (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
        g.symmCovDerivOneForm (L k.castSucc) x v v =
      ∑ j : Fin (ℓ + 1), (t ^ (2 * j.1 + 1) / (2 * j.1 + 1 : ℝ)) *
          g.symmCovDerivOneForm (L ⟨2 * j.1, by omega⟩) x v v +
        ∑ j : Fin ℓ, (t ^ (2 * (j.1 + 1)) / (2 * (j.1 + 1) : ℝ)) *
          g.symmCovDerivOneForm (L ⟨2 * j.1 + 1, by omega⟩) x v v := by
    rw [show (∑ k : Fin (2 * ℓ + 1), (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          g.symmCovDerivOneForm (L k.castSucc) x v v) =
        ∑ k : Fin (2 * ℓ + 1), if hk : k.1 < 2 * ℓ + 1 then (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          g.symmCovDerivOneForm (L ⟨k.1, by omega⟩) x v v else 0 from
      Finset.sum_congr rfl fun k _ ↦ by have hk := k.isLt; simp only [hk, ↓reduceDIte]; rfl, hs1]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · have hk : 2 * j.1 < 2 * ℓ + 1 := by omega
      simp only [hk, ↓reduceDIte]; push_cast; rfl
    · have hk : 2 * j.1 + 1 < 2 * ℓ + 1 := by omega
      simp only [hk, ↓reduceDIte, show 2 * j.1 + 1 + 1 = 2 * (j.1 + 1) by omega]
      push_cast; rw [show 2 * (j.1 : ℝ) + 1 + 1 = 2 * ((j.1 : ℝ) + 1) by ring]
  have hs2' : ∑ J : Fin (2 * ℓ + 2), t ^ J.1 * L J x v =
      ∑ j : Fin (ℓ + 1), t ^ (2 * j.1) * L ⟨2 * j.1, by omega⟩ x v +
        ∑ j : Fin (ℓ + 1), t ^ (2 * j.1 + 1) * L ⟨2 * j.1 + 1, by omega⟩ x v := by
    rw [show (∑ J : Fin (2 * ℓ + 2), t ^ J.1 * L J x v) =
        ∑ J : Fin (2 * ℓ + 2), if hk : J.1 < 2 * ℓ + 2 then t ^ J.1 * L ⟨J.1, hk⟩ x v else 0
        from Finset.sum_congr rfl fun J _ ↦ by
          have hk := J.isLt; simp only [hk, ↓reduceDIte], hs2]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · have hk : 2 * j.1 < 2 * ℓ + 2 := by omega
      simp only [hk, ↓reduceDIte]
    · have hk : 2 * j.1 + 1 < 2 * ℓ + 2 := by omega
      simp only [hk, ↓reduceDIte]
  have hs3' : ∑ k : Fin (2 * ℓ + 1), (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
        L k.castSucc x (lorentzGrad g V x) =
      ∑ j : Fin (ℓ + 1), (t ^ (2 * j.1 + 1) / (2 * j.1 + 1 : ℝ)) *
          L ⟨2 * j.1, by omega⟩ x (lorentzGrad g V x) +
        ∑ j : Fin ℓ, (t ^ (2 * (j.1 + 1)) / (2 * (j.1 + 1) : ℝ)) *
          L ⟨2 * j.1 + 1, by omega⟩ x (lorentzGrad g V x) := by
    rw [show (∑ k : Fin (2 * ℓ + 1), (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          L k.castSucc x (lorentzGrad g V x)) =
        ∑ k : Fin (2 * ℓ + 1), if hk : k.1 < 2 * ℓ + 1 then (t ^ (k.1 + 1) / (k.1 + 1 : ℝ)) *
          L ⟨k.1, by omega⟩ x (lorentzGrad g V x) else 0 from
      Finset.sum_congr rfl fun k _ ↦ by have hk := k.isLt; simp only [hk, ↓reduceDIte]; rfl, hs3]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · have hk : 2 * j.1 < 2 * ℓ + 1 := by omega
      simp only [hk, ↓reduceDIte]; push_cast; rfl
    · have hk : 2 * j.1 + 1 < 2 * ℓ + 1 := by omega
      simp only [hk, ↓reduceDIte, show 2 * j.1 + 1 + 1 = 2 * (j.1 + 1) by omega]
      push_cast; rw [show 2 * (j.1 : ℝ) + 1 + 1 = 2 * ((j.1 : ℝ) + 1) by ring]
  have h1_last : (-∑ j : Fin (ℓ + 1), (t ^ (2 * (j.1 + 1)) / (2 * (j.1 + 1) : ℝ)) *
          g.symmCovDerivOneForm (L ⟨2 * j.1 + 1, by omega⟩) x v v + C 0 x v v) +
        ∑ j : Fin (ℓ + 1), t ^ (2 * j.1 + 1) * L ⟨2 * j.1 + 1, by omega⟩ x v +
        ∑ j : Fin (ℓ + 1), (t ^ (2 * (j.1 + 1)) / (2 * (j.1 + 1) : ℝ)) *
          L ⟨2 * j.1 + 1, by omega⟩ x (lorentzGrad g V x) + K₀ 0 x =
      (-∑ j : Fin ℓ, (t ^ (2 * (j.1 + 1)) / (2 * (j.1 + 1) : ℝ)) *
          g.symmCovDerivOneForm (L ⟨2 * j.1 + 1, by omega⟩) x v v + C 0 x v v) +
        ∑ j : Fin (ℓ + 1), t ^ (2 * j.1 + 1) * L ⟨2 * j.1 + 1, by omega⟩ x v +
        ∑ j : Fin ℓ, (t ^ (2 * (j.1 + 1)) / (2 * (j.1 + 1) : ℝ)) *
          L ⟨2 * j.1 + 1, by omega⟩ x (lorentzGrad g V x) + K₀ 0 x +
        (L (Fin.last (2 * ℓ + 1)) x (lorentzGrad g V x) +
          2 * (V x - E₀) * polyTopFactor g (2 * ℓ + 1) L x) *
          (t ^ ((2 * ℓ + 1) + 1) / ((2 * ℓ + 1 : ℝ) + 1)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := ℓ) fun j ↦
      (t ^ (2 * (j.1 + 1)) / (2 * (j.1 + 1) : ℝ)) *
        L ⟨2 * j.1 + 1, by omega⟩ x (lorentzGrad g V x)]
    simp only [Fin.val_castSucc, Fin.val_last]
    have htop : (⟨2 * ℓ + 1, by omega⟩ : Fin (2 * ℓ + 2)) = Fin.last (2 * ℓ + 1) := Fin.ext rfl
    rw [htop, poly_last_symmCovDeriv_eq h hn x, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      hgv]
    ring
  rw [hs1', hs2', hs3', h1_last]
  simp_rw [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  push_cast; ring

private lemma poly_traj_top_cancel {m : ℕ} (idx : Fin (m + 1)) (hidx : idx = Fin.last m)
    {d : ℕ} (hd : d = m + 1)
    {C : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin (m + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m C) (polyK₁ (I := I) m L) K₀ ψ X)
    (hn : 0 < Module.finrank ℝ E) {s : ℝ}
    (hs : ∀ x : M, L (Fin.last m) x (lorentzGrad g V x) +
      2 * (V x - E₀) * polyTopFactor g m L x = s)
    {γ : ℝ → M} {s₀ : Set ℝ} (hγ : IsConstrainedTrajectoryOn g V E₀ γ s₀) {t : ℝ}
    (ht : t ∈ s₀) :
    -(t ^ d / (d : ℝ)) * g.symmCovDerivOneForm (L idx) (γ t)
        (curveVelocityWithin I γ s₀ t) (curveVelocityWithin I γ s₀ t) +
      (t ^ d / (d : ℝ)) * L idx (γ t) (lorentzGrad g V (γ t)) = s * (t ^ d / (d : ℝ)) := by
  subst hidx; subst hd
  have hcon := hγ.energyConstraintResidual_eq_zero ht
  have hgv : g (γ t) (curveVelocityWithin I γ s₀ t) (curveVelocityWithin I γ s₀ t) =
      -2 * (V (γ t) - E₀) := by rw [energyConstraintResidual_apply] at hcon; linarith
  have hl := poly_last_symmCovDeriv_eq h hn (γ t)
  have hsx := hs (γ t)
  rw [hl, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, hgv]
  linear_combination (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * hsx

/-- Explicit **`m = 0` Case I decomposition (`eq.cons14`, `main.tex:1124-1132`)** under
`[PreconnectedSpace M]`: `I_{(0)} = I_{(0,1)} + I_{(0,2)}` with `I_{(0,1)} = C₀ v v + G(q)` and
`I_{(0,2)} = L₀ v + s t`. -/
theorem poly_deg_zero_split [PreconnectedSpace M]
    {C : Fin 1 → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin 1 → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) 0 C) (polyK₁ (I := I) 0 L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E) :
    ∃ s : ℝ,
      let I01 : ℝ → Π x : M, TangentSpace I x → ℝ := fun _ x v ↦ C 0 x v v + K₀ 0 x
      let I02 : ℝ → Π x : M, TangentSpace I x → ℝ := fun t x v ↦ L 0 x v + s * t
      IsConstrainedQFI g V E₀ I01 ∧ IsConstrainedQFI g V E₀ I02 ∧
        ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
          evalQuadraticForm (I := I) (polyK₂ (I := I) 0 C) (polyK₁ (I := I) 0 L) K₀ t x v =
            I01 t x v + I02 t x v := by
  obtain ⟨s, hs⟩ := poly_top_exists_const h hV hn
  obtain ⟨hT1, _, hq1, hq2, heq⟩ := poly_same_deg_even_decomposition (ℓ := 0) h hV hn
  have hq1_eq : qfiTypeOne g V 0 (C 0) (fun k ↦ L ⟨2 * k.1 + 1, by omega⟩) (K₀ 0) =
      fun _ x v ↦ C 0 x v v + K₀ 0 x := by
    funext t x v
    simp only [qfiTypeOne_apply, Finset.univ_eq_empty, Finset.sum_empty, neg_zero, zero_add,
      add_zero]
  refine ⟨s, hq1_eq ▸ hq1, ?_, fun t x v hcon ↦ ?_⟩
  · exact isConstrainedQFI_linear_plus_const_mul_t g hV (poly_contMDiff_topFactor h)
      (poly_contMDiff_L h 0) (poly_last_symmCovDeriv_eq h hn) (fun x ↦ by simpa using hs x)
  · have ht := heq t x v hcon
    have hgv : g x v v = -2 * (V x - E₀) := by rw [energyConstraintResidual_apply] at hcon; linarith
    have h0 := hs x; simp only [Fin.last, Fin.zero_eta] at h0
    have hl := poly_last_symmCovDeriv_eq h hn x; simp only [Fin.last, Fin.zero_eta] at hl
    rw [qfiTypeOne_apply, qfiTypeTwo_apply, Fin.sum_univ_one] at ht
    simp only [Fin.sum_univ_zero, neg_zero, zero_add, add_zero, Fin.val_zero, mul_zero,
      pow_zero, pow_one, Nat.cast_zero, div_one, one_mul,
      show (⟨0, by omega⟩ : Fin 1) = 0 from rfl, hl, _root_.smul_apply, smul_eq_mul, hgv] at ht
    change evalQuadraticForm (I := I) (polyK₂ (I := I) 0 C) (polyK₁ (I := I) 0 L) K₀ t x v =
      _ at ht
    dsimp only; linear_combination ht + t * h0

/-- Explicit **`m = 1` Case I decomposition (`eq.cons15`, `main.tex:1138-1150`)** under
`[PreconnectedSpace M]`. -/
theorem poly_deg_one_split [PreconnectedSpace M]
    {C : Fin 2 → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin 2 → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) 1 C) (polyK₁ (I := I) 1 L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E) :
    ∃ s : ℝ,
      let I11 : ℝ → Π x : M, TangentSpace I x → ℝ :=
        fun t x v ↦ C 0 x v v + t * L 1 x v + s * (t ^ 2 / 2) + K₀ 0 x
      let I12 : ℝ → Π x : M, TangentSpace I x → ℝ :=
        fun t x v ↦ -t * g.symmCovDerivOneForm (L 0) x v v + L 0 x v + t * L 0 x (lorentzGrad g V x)
      IsConstrainedQFI g V E₀ I11 ∧ IsConstrainedQFI g V E₀ I12 ∧
        ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
          evalQuadraticForm (I := I) (polyK₂ (I := I) 1 C) (polyK₁ (I := I) 1 L) K₀ t x v =
            I11 t x v + I12 t x v := by
  obtain ⟨s, hs⟩ := poly_top_exists_const h hV hn
  obtain ⟨_, _, hq1, hq2, heq⟩ := poly_same_deg_odd_decomposition (ℓ := 0) h hV hn
  have heq1 : ∀ ⦃γ : ℝ → M⦄ ⦃s₀ : Set ℝ⦄, IsConstrainedTrajectoryOn g V E₀ γ s₀ → ∀ t ∈ s₀,
      qfiTypeOne g V 1 (C 0) (fun k ↦ L ⟨2 * k.1 + 1, by omega⟩) (K₀ 0) t (γ t)
        (curveVelocityWithin I γ s₀ t) =
      C 0 (γ t) (curveVelocityWithin I γ s₀ t) (curveVelocityWithin I γ s₀ t) +
        t * L 1 (γ t) (curveVelocityWithin I γ s₀ t) + s * (t ^ 2 / 2) + K₀ 0 (γ t) := by
    intro γ s₀ hγ t ht
    have htop := poly_traj_top_cancel 1 rfl (d := 2) rfl h hn hs hγ ht
    simp_rw [qfiTypeOne_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, mul_zero, zero_add, Nat.cast_zero, pow_one, mul_one,
      show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]
    linear_combination htop
  have hq2_eq : qfiTypeTwo g V 0 (fun k ↦ L ⟨2 * k.1, by omega⟩) =
      fun t x v ↦ -t * g.symmCovDerivOneForm (L 0) x v v + L 0 x v +
        t * L 0 x (lorentzGrad g V x) := by
    funext t x v; rw [qfiTypeTwo_apply, Fin.sum_univ_one]; simp
  refine ⟨s, isConstrainedQFI_congr_on_trajectory hq1 heq1, hq2_eq ▸ hq2, fun t x v hcon ↦ ?_⟩
  have h0 := poly_evalQuadraticForm_eq_qfim h hn t hcon
  have hsx := hs x; simp only [Fin.last] at hsx
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two] at h0
  simp only [Fin.val_zero, pow_zero, pow_one, one_mul, Nat.cast_zero, zero_add, div_one,
    Fin.castSucc_zero, Fin.val_one, Nat.cast_one, one_add_one_eq_two, Fin.isValue, Fin.last] at h0
  rw [h0, hsx]; ring

/-- Explicit **`m = 2` Case I decomposition (`eq.cons16`, `main.tex:1156-1170`)** under
`[PreconnectedSpace M]`. -/
theorem poly_deg_two_split [PreconnectedSpace M]
    {C : Fin 3 → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin 3 → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) 2 C) (polyK₁ (I := I) 2 L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E) :
    ∃ s : ℝ,
      let I21 : ℝ → Π x : M, TangentSpace I x → ℝ := fun t x v ↦
        (-(t ^ 2 / 2) * g.symmCovDerivOneForm (L 1) x v v + C 0 x v v) +
          t * L 1 x v + (t ^ 2 / 2) * L 1 x (lorentzGrad g V x) + K₀ 0 x
      let I22 : ℝ → Π x : M, TangentSpace I x → ℝ := fun t x v ↦
        -t * g.symmCovDerivOneForm (L 0) x v v + t ^ 2 * L 2 x v + L 0 x v +
          s * (t ^ 3 / 3) + t * L 0 x (lorentzGrad g V x)
      IsConstrainedQFI g V E₀ I21 ∧ IsConstrainedQFI g V E₀ I22 ∧
        ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
          evalQuadraticForm (I := I) (polyK₂ (I := I) 2 C) (polyK₁ (I := I) 2 L) K₀ t x v =
            I21 t x v + I22 t x v := by
  obtain ⟨s, hs⟩ := poly_top_exists_const h hV hn
  obtain ⟨_, _, hq1, hq2, _⟩ := poly_same_deg_even_decomposition (ℓ := 1) h hV hn
  have hq1_eq : qfiTypeOne g V 1 (C 0) (fun k ↦ L ⟨2 * k.1 + 1, by omega⟩) (K₀ 0) =
      fun t x v ↦ (-(t ^ 2 / 2) * g.symmCovDerivOneForm (L 1) x v v + C 0 x v v) +
        t * L 1 x v + (t ^ 2 / 2) * L 1 x (lorentzGrad g V x) + K₀ 0 x := by
    funext t x v; simp_rw [qfiTypeOne_apply, Fin.sum_univ_one]
    simp [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
  have heq2 : ∀ ⦃γ : ℝ → M⦄ ⦃s₀ : Set ℝ⦄, IsConstrainedTrajectoryOn g V E₀ γ s₀ → ∀ t ∈ s₀,
      qfiTypeTwo g V 1 (fun k ↦ L ⟨2 * k.1, by omega⟩) t (γ t) (curveVelocityWithin I γ s₀ t) =
      -t * g.symmCovDerivOneForm (L 0) (γ t) (curveVelocityWithin I γ s₀ t)
          (curveVelocityWithin I γ s₀ t) +
        t ^ 2 * L 2 (γ t) (curveVelocityWithin I γ s₀ t) +
        L 0 (γ t) (curveVelocityWithin I γ s₀ t) + s * (t ^ 3 / 3) +
        t * L 0 (γ t) (lorentzGrad g V (γ t)) := by
    intro γ s₀ hγ t ht
    have htop := poly_traj_top_cancel 2 rfl (d := 3) rfl h hn hs hγ ht
    rw [qfiTypeTwo_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, mul_zero, zero_add, pow_zero, pow_one, Nat.cast_zero, div_one,
      one_mul, Fin.val_one, mul_one, Nat.cast_one, show (2 * 1 + 1 : ℕ) = 3 by norm_num,
      show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
    linear_combination htop
  refine ⟨s, hq1_eq ▸ hq1, isConstrainedQFI_congr_on_trajectory hq2 heq2, fun t x v hcon ↦ ?_⟩
  have h0 := poly_evalQuadraticForm_eq_qfim h hn t hcon
  have hsx := hs x; simp only [Fin.last] at hsx
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_three] at h0
  simp only [Fin.val_zero, pow_zero, pow_one, one_mul, Nat.cast_zero, zero_add, div_one,
    Fin.val_one, Nat.cast_one, Fin.val_two, Fin.castSucc_zero, Fin.castSucc_one,
    one_add_one_eq_two, Fin.isValue, Fin.last] at h0
  rw [h0, hsx]; push_cast; ring

/-- Explicit **`m = 3` Case I decomposition (`eq.cons17`, `main.tex:1175-1191`)** under
`[PreconnectedSpace M]`. -/
theorem poly_deg_three_split [PreconnectedSpace M]
    {C : Fin 4 → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin 4 → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) 3 C) (polyK₁ (I := I) 3 L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E) :
    ∃ s : ℝ,
      let I31 : ℝ → Π x : M, TangentSpace I x → ℝ := fun t x v ↦
        (-(t ^ 2 / 2) * g.symmCovDerivOneForm (L 1) x v v + C 0 x v v) +
          t ^ 3 * L 3 x v + t * L 1 x v + s * (t ^ 4 / 4) +
          (t ^ 2 / 2) * L 1 x (lorentzGrad g V x) + K₀ 0 x
      let I32 : ℝ → Π x : M, TangentSpace I x → ℝ := fun t x v ↦
        (-(t ^ 3 / 3) * g.symmCovDerivOneForm (L 2) x v v -
            t * g.symmCovDerivOneForm (L 0) x v v) +
          t ^ 2 * L 2 x v + L 0 x v + (t ^ 3 / 3) * L 2 x (lorentzGrad g V x) +
          t * L 0 x (lorentzGrad g V x)
      IsConstrainedQFI g V E₀ I31 ∧ IsConstrainedQFI g V E₀ I32 ∧
        ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
          evalQuadraticForm (I := I) (polyK₂ (I := I) 3 C) (polyK₁ (I := I) 3 L) K₀ t x v =
            I31 t x v + I32 t x v := by
  obtain ⟨s, hs⟩ := poly_top_exists_const h hV hn
  obtain ⟨_, _, hq1, hq2, _⟩ := poly_same_deg_odd_decomposition (ℓ := 1) h hV hn
  have heq1 : ∀ ⦃γ : ℝ → M⦄ ⦃s₀ : Set ℝ⦄, IsConstrainedTrajectoryOn g V E₀ γ s₀ → ∀ t ∈ s₀,
      qfiTypeOne g V 2 (C 0) (fun k ↦ L ⟨2 * k.1 + 1, by omega⟩) (K₀ 0) t (γ t)
        (curveVelocityWithin I γ s₀ t) =
      (-(t ^ 2 / 2) * g.symmCovDerivOneForm (L 1) (γ t) (curveVelocityWithin I γ s₀ t)
          (curveVelocityWithin I γ s₀ t) +
          C 0 (γ t) (curveVelocityWithin I γ s₀ t) (curveVelocityWithin I γ s₀ t)) +
        t ^ 3 * L 3 (γ t) (curveVelocityWithin I γ s₀ t) +
        t * L 1 (γ t) (curveVelocityWithin I γ s₀ t) + s * (t ^ 4 / 4) +
        (t ^ 2 / 2) * L 1 (γ t) (lorentzGrad g V (γ t)) + K₀ 0 (γ t) := by
    intro γ s₀ hγ t ht
    have htop := poly_traj_top_cancel 3 rfl (d := 4) rfl h hn hs hγ ht
    simp_rw [qfiTypeOne_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, mul_zero, zero_add, pow_one, Nat.cast_zero, Fin.val_one, mul_one,
      Nat.cast_one, show (⟨1, by omega⟩ : Fin 4) = 1 from rfl,
      show (⟨3, by omega⟩ : Fin 4) = 3 from rfl]
    linear_combination htop
  have hq2_eq : qfiTypeTwo g V 1 (fun k ↦ L ⟨2 * k.1, by omega⟩) = fun t x v ↦
      (-(t ^ 3 / 3) * g.symmCovDerivOneForm (L 2) x v v - t * g.symmCovDerivOneForm (L 0) x v v) +
        t ^ 2 * L 2 x v + L 0 x v + (t ^ 3 / 3) * L 2 x (lorentzGrad g V x) +
        t * L 0 x (lorentzGrad g V x) := by
    funext t x v; rw [qfiTypeTwo_apply, Fin.sum_univ_two]
    simp [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, show (⟨2, by omega⟩ : Fin 4) = 2 from rfl]
    ring
  refine ⟨s, isConstrainedQFI_congr_on_trajectory hq1 heq1, hq2_eq ▸ hq2, fun t x v hcon ↦ ?_⟩
  have h0 := poly_evalQuadraticForm_eq_qfim h hn t hcon
  have hsx := hs x; simp only [Fin.last] at hsx
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_four] at h0
  simp only [Fin.val_zero, pow_zero, pow_one, one_mul, Nat.cast_zero, zero_add, div_one,
    Fin.val_one, Nat.cast_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, Fin.castSucc_zero,
    Fin.castSucc_one, show (Fin.castSucc 2 : Fin 4) = 2 from rfl, one_add_one_eq_two,
    Fin.isValue, Fin.last] at h0
  rw [h0, hsx]; push_cast; ring

end ParityDecomposition

/-! ### 2. Case II (`m₁ ≠ m₂` finite): Zero-Padding Reduction and Polynomial Completeness -/

section CaseTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Zero-pad polynomial `(0, 2)` tensor coefficients from `Fin (m₁ + 1)` to `Fin (max m₁ m₂ + 1)`.
-/
def padPolyC (m₁ m₂ : ℕ)
    (C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (P : Fin (max m₁ m₂ + 1)) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  if hP : P.1 ≤ m₁ then C ⟨P.1, Nat.lt_succ_of_le hP⟩ x else 0

theorem padPolyC_def (m₁ m₂ : ℕ)
    (C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (P : Fin (max m₁ m₂ + 1)) (x : M) :
    padPolyC (I := I) m₁ m₂ C P x =
      if hP : P.1 ≤ m₁ then C ⟨P.1, Nat.lt_succ_of_le hP⟩ x else 0 := (rfl)

/-- Zero-pad polynomial 1-form coefficients from `Fin (m₂ + 1)` to `Fin (max m₁ m₂ + 1)`. -/
def padPolyL (m₁ m₂ : ℕ) (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (J : Fin (max m₁ m₂ + 1)) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  if hJ : J.1 ≤ m₂ then L ⟨J.1, Nat.lt_succ_of_le hJ⟩ x else 0

theorem padPolyL_def (m₁ m₂ : ℕ) (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (J : Fin (max m₁ m₂ + 1)) (x : M) :
    padPolyL (I := I) m₁ m₂ L J x =
      if hJ : J.1 ≤ m₂ then L ⟨J.1, Nat.lt_succ_of_le hJ⟩ x else 0 := (rfl)

/-- Zero-padding `C` leaves the polynomial ansatz `polyK₂` unchanged. -/
theorem polyK₂_padPolyC (m₁ m₂ : ℕ)
    (C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    polyK₂ (I := I) (max m₁ m₂) (padPolyC (I := I) m₁ m₂ C) = polyK₂ (I := I) m₁ C := by
  funext t x; ext u v; simp only [polyK₂_apply, padPolyC]
  have h0 : (0 : Fin (max m₁ m₂ + 1)).1 ≤ m₁ := Nat.zero_le m₁
  simp only [h0, ↓reduceDIte]
  congr 1
  let f : ℕ → ℝ := fun p ↦ if hp : p < m₁ then
    (t ^ (p + 1) / (p + 1 : ℝ)) * C ⟨p + 1, Nat.succ_lt_succ hp⟩ x u v else 0
  have hl : ∑ P : Fin (max m₁ m₂), (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) *
      (if hP : (P.succ).1 ≤ m₁ then C ⟨(P.succ).1, Nat.lt_succ_of_le hP⟩ x else 0) u v =
      ∑ p ∈ Finset.range (max m₁ m₂), f p := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases hp : P.1 < m₁
    · have hP : (P.succ).1 ≤ m₁ := by simp; omega
      simp only [f, hp, hP, ↓reduceDIte]; rfl
    · have hP : ¬ (P.succ).1 ≤ m₁ := by simp; omega
      simp only [f, hp, hP, ↓reduceDIte]; simp
  have hr : ∑ P : Fin m₁, (t ^ (P.1 + 1) / (P.1 + 1 : ℝ)) * C P.succ x u v =
      ∑ p ∈ Finset.range m₁, f p := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hp : P.1 < m₁ := P.isLt
    simp only [f, hp, ↓reduceDIte]; rfl
  rw [hl, hr]; refine (Finset.sum_subset (Finset.range_mono (le_max_left m₁ m₂)) ?_).symm
  intro p hp hnot
  have hge : ¬ p < m₁ := by simpa [Finset.mem_range] using hnot
  simp only [f, hge, ↓reduceDIte]

/-- Zero-padding `L` leaves the polynomial ansatz `polyK₁` unchanged. -/
theorem polyK₁_padPolyL (m₁ m₂ : ℕ)
    (L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    polyK₁ (I := I) (max m₁ m₂) (padPolyL (I := I) m₁ m₂ L) = polyK₁ (I := I) m₂ L := by
  funext t x; ext u; simp only [polyK₁_apply, padPolyL]
  let f : ℕ → ℝ := fun j ↦ if hj : j < m₂ + 1 then t ^ j * L ⟨j, hj⟩ x u else 0
  have hl : ∑ J : Fin (max m₁ m₂ + 1), t ^ J.1 *
      (if hJ : J.1 ≤ m₂ then L ⟨J.1, Nat.lt_succ_of_le hJ⟩ x else 0) u =
      ∑ j ∈ Finset.range (max m₁ m₂ + 1), f j := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    by_cases hJ : J.1 ≤ m₂
    · have hj : J.1 < m₂ + 1 := Nat.lt_succ_of_le hJ
      simp only [f, hJ, hj, ↓reduceDIte]
    · have hj : ¬ J.1 < m₂ + 1 := by omega
      simp only [f, hJ, hj, ↓reduceDIte]; simp
  have hr : ∑ J : Fin (m₂ + 1), t ^ J.1 * L J x u = ∑ j ∈ Finset.range (m₂ + 1), f j := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hj : J.1 < m₂ + 1 := J.isLt
    simp only [f, hj, ↓reduceDIte]
  rw [hl, hr]; refine (Finset.sum_subset (Finset.range_mono
    (Nat.succ_le_succ (le_max_right m₁ m₂))) ?_).symm
  intro j hj hnot
  have hge : ¬ j < m₂ + 1 := by simpa [Finset.mem_range] using hnot
  simp only [f, hge, ↓reduceDIte]

private lemma polyK₂_cast {n m : ℕ} (hn : n = m)
    (C : Fin (n + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    polyK₂ (I := I) m (hn ▸ C) = polyK₂ (I := I) n C := by subst hn; rfl

private lemma polyK₁_cast {n m : ℕ} (hn : n = m)
    (L : Fin (n + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    polyK₁ (I := I) m (hn ▸ L) = polyK₁ (I := I) n L := by subst hn; rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Theorem 1 Polynomial Completeness (Cases I and II, `main.tex:1060-1218`)**:
every finite-degree polynomial `IsDirectQFISolution` splits on the energy constraint surface as a
sum `qfiTypeOne + qfiTypeTwo` whose pieces satisfy `IsTypeOneQFICondition` and
`IsTypeTwoQFICondition` (and are individually conserved constrained QFIs). -/
theorem theorem1_polynomial_completeness {V : M → ℝ} {E₀ : ℝ} (m₁ m₂ : ℕ)
    {C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g V E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ ψ X)
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (hn : 0 < Module.finrank ℝ E) :
    ∃ (ℓ₁ ℓ₂ : ℕ)
      (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
      (L₁ Y₁ : Fin ℓ₁ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ)
      (L₂ Y₂ : Fin (ℓ₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ),
      IsTypeOneQFICondition g V E₀ ℓ₁ C₀ X₀ L₁ Y₁ G ∧
      IsTypeTwoQFICondition g V E₀ ℓ₂ L₂ Y₂ ∧
      IsConstrainedQFI g V E₀ (qfiTypeOne g V ℓ₁ C₀ L₁ G) ∧
      IsConstrainedQFI g V E₀ (qfiTypeTwo g V ℓ₂ L₂) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), energyConstraintResidual g V E₀ x v = 0 →
        evalQuadraticForm (I := I) (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ t x v =
          qfiTypeOne g V ℓ₁ C₀ L₁ G t x v + qfiTypeTwo g V ℓ₂ L₂ t x v := by
  have hpad : IsDirectQFISolution g V E₀ (polyK₂ (I := I) (max m₁ m₂) (padPolyC (I := I) m₁ m₂ C))
      (polyK₁ (I := I) (max m₁ m₂) (padPolyL (I := I) m₁ m₂ L)) K₀ ψ X := by
    rwa [polyK₂_padPolyC, polyK₁_padPolyL]
  obtain ⟨ℓ, hm | hm⟩ := Nat.even_or_odd' (max m₁ m₂)
  · rw [← polyK₂_cast hm, ← polyK₁_cast hm] at hpad
    obtain ⟨hT1, hT2, hq1, hq2, heq⟩ := poly_same_deg_even_decomposition hpad hV hn
    refine ⟨ℓ, ℓ, _, _, _, _, K₀ 0, _, _, hT1, hT2, hq1, hq2, fun t x v hcon ↦ ?_⟩
    have he := heq t x v hcon
    rwa [polyK₂_cast hm, polyK₁_cast hm, polyK₂_padPolyC, polyK₁_padPolyL] at he
  · rw [← polyK₂_cast hm, ← polyK₁_cast hm] at hpad
    obtain ⟨hT1, hT2, hq1, hq2, heq⟩ := poly_same_deg_odd_decomposition hpad hV hn
    refine ⟨ℓ + 1, ℓ, _, _, _, _, K₀ 0, _, _, hT1, hT2, hq1, hq2, fun t x v hcon ↦ ?_⟩
    have he := heq t x v hcon
    rwa [polyK₂_cast hm, polyK₁_cast hm, polyK₂_padPolyC, polyK₁_padPolyL] at he

end CaseTwo

/-! ### 3. Theorem 2 Polynomial Geodesic Completeness (`V = 0`) -/

section GeodesicPolyCompleteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Theorem 2 Polynomial Completeness (`theorem.geodesics.constrained`, `V = 0`)**:
every finite-degree polynomial `IsDirectQFISolution` at `V = 0` decomposes on the constraint
surface `g(v, v) = 2 E₀` as `geodesicQfiTypeOne + geodesicQfiTypeTwo` satisfying
`IsGeodesicTypeOneCondition` and `IsGeodesicTypeTwoCondition`. -/
theorem theorem2_polynomial_completeness {E₀ : ℝ} (m₁ m₂ : ℕ)
    {C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L)
      K₀ ψ X) (hn : 0 < Module.finrank ℝ E) :
    ∃ (ℓ₁ ℓ₂ : ℕ)
      (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
      (L₁ Y₁ : Fin ℓ₁ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ)
      (L₂ Y₂ : Fin (ℓ₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ),
      IsGeodesicTypeOneCondition g E₀ ℓ₁ C₀ X₀ L₁ Y₁ G ∧
      IsGeodesicTypeTwoCondition g E₀ ℓ₂ L₂ Y₂ ∧
      IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeOne g ℓ₁ C₀ L₁ G) ∧
      IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeTwo g ℓ₂ L₂) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 2 * E₀ →
        evalQuadraticForm (I := I) (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ t x v =
          geodesicQfiTypeOne g ℓ₁ C₀ L₁ G t x v + geodesicQfiTypeTwo g ℓ₂ L₂ t x v := by
  obtain ⟨ℓ₁, ℓ₂, C₀, X₀, L₁, Y₁, G, L₂, Y₂, hT1, hT2, _, _, heq⟩ :=
    theorem1_polynomial_completeness m₁ m₂ h contMDiff_const hn
  have hG1 :=
    (isGeodesicTypeOneCondition_iff_isTypeOneQFICondition (g := g) E₀ ℓ₁ C₀ X₀ L₁ Y₁ G).2 hT1
  have hG2 :=
    (isGeodesicTypeTwoCondition_iff_isTypeTwoQFICondition (g := g) E₀ ℓ₂ L₂ Y₂).2 hT2
  refine ⟨ℓ₁, ℓ₂, C₀, X₀, L₁, Y₁, G, L₂, Y₂, hG1, hG2, hG1.isConstrainedQFI, hG2.isConstrainedQFI,
    fun t x v hgv ↦ ?_⟩
  have hcon : energyConstraintResidual g (0 : M → ℝ) E₀ x v = 0 := by
    rw [energyConstraintResidual_apply]; simp [hgv]
  have he := heq t x v hcon
  rwa [geodesicQfiTypeOne_eq_qfiTypeOne, geodesicQfiTypeTwo_eq_qfiTypeTwo]

end GeodesicPolyCompleteness

end Papers.arxiv_2209_04700
