module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.Auerbach
public import Papers.arxiv_2201_00980.DiscreteWelch

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Applications of Discrete Welch Bounds for Banach Spaces

Root-mean-square (RMS) absolute cross relation, pseudo frame potential (PFP), frame correlation,
discrete Grassmannian frames (continuity, Banach existence via Auerbach bases at `n = d`, Hilbert
existence for all `n ≥ d`, and fixed-`n` non-compactness/emptiness counterexamples),
`γ`-equiangular approximate Schauder frames, Banach-space Zauner problem predicates, and Welch
lower bounds for K. Mahesh Krishna, *Discrete and Continuous Welch Bounds for Banach Spaces with
Applications* (`arXiv:2201.00980`), Section 3, proved under standard Lean axioms.

## Main declarations

- RMS & PFP (Definitions 3.1, 3.3, Theorems 3.2, 3.4 & Question 3.5): `discreteRMS`,
  `discreteRMS_im_offDiag_sum_eq_zero`, `discreteRMS_radicand_nonneg`, `discreteRMS_welch_bound`,
  `discreteRMS_le_offDiagMax`, `discreteRMS_bounds`, `discretePFP`, `discretePFP_im_eq_zero`,
  `discretePFP_lower_bound`, `discretePFP_upper_bound`, `discretePFP_bounds`,
  `discretePFP_eq_lower_bound_iff_tight`, `DiscretePFPEqualityCharacterization`,
  `discretePFPEqualityCharacterization`.
- Frame correlation & Grassmannian frames (Definitions 3.6, 3.7 & Theorem 3.8):
  `discreteFrameCorrelation`, `IsUnitDiagNonnegASF`, `IsDiscreteGrassmannianFrame`,
  `isDiscreteGrassmannianFrame_iff_forall_le`, `continuous_discreteFrameCorrelation`,
  `isDiscreteGrassmannianFrame_of_isAuerbach`, `exists_discreteGrassmannianFrame_banach`,
  `exists_discreteGrassmannianFrame_hilbert`, `not_exists_isDiscreteASF_of_lt_finrank`,
  `not_isCompact_unitDiagNonnegASF_fin_two`.
- Equiangularity, Banach Zauner problem & Question 3.12 (Definition 3.9, Conjecture 3.10,
  Theorem 3.11 & Question 3.12): `IsDiscreteEquiangular`, `AdmitsBanachZaunerFrame`,
  `IsBanachZaunerDimension`, `BanachZaunerStatement`, `admitsBanachZaunerFrame_of_finrank_one`,
  `isBanachZaunerDimension_one`, `discreteGrassmannian_welch_lower_bound`,
  `cng2_counterexample_gamma_equiangular`, `discreteFrameCorrelation_eq_of_equiangular_sq`,
  `isDiscreteGrassmannianFrame_of_equiangular_welch`,
  `isDiscreteEquiangular_of_frameCorrelation_eq_welch`,
  `DiscreteEquiangularEqualityCharacterization`, `discreteEquiangularEqualityCharacterization`,
  `DiscreteEquiangularCountDimensionRelation`.

## Source correspondence & errata

- `WELCH.tex` Section 3: Definitions 3.1, 3.3,
  3.6, 3.7, 3.9; Theorems 3.2, 3.4, 3.8,
  3.11; Questions 3.5, 3.12; and Conjecture 3.10.
- Errata: in Theorem 3.8, no ASF exists when `n < d` (`not_exists_isDiscreteASF_of_lt_finrank`) and
  the bijective ASF locus is not compact for `n ≥ d` (`not_isCompact_unitDiagNonnegASF_fin_two`);
  Grassmannian frames exist on every Banach space at `n = d` via Auerbach bases and on every
  Hilbert space for all `n ≥ d`. In Theorem 3.11, Definition 3.9 uses
  `|f_j(τ_k)|^2 = γ` so equality `M(f, τ) = γ` holds for `γ^2`-equiangularity rather than
  `γ`-equiangularity (`cng2_counterexample_gamma_equiangular`).
-/

public section
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2201_00980

section LocalHelpers

private lemma sum_univ_eq_diag_add_offDiag {α : Type*} [AddCommMonoid α] {n : ℕ}
    (F : Fin n → Fin n → α) : ∑ j : Fin n, ∑ k : Fin n, F j k =
      (∑ j : Fin n, F j j) + ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, F p.1 p.2 := by
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag Finset.univ), Finset.sum_diag]

private lemma card_offDiag_univ_fin {n : ℕ} :
    ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]; ring

private lemma offDiagMax_nonneg {n : ℕ} (hn : 1 < n) {g : Fin n → Fin n → ℝ}
    (hg : ∀ j k, j ≠ k → 0 ≤ g j k) : 0 ≤ discreteOffDiagMax hn g := by
  let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := fun h ↦ by simpa [j₀, j₁] using congrArg Fin.val h
  exact (hg j₀ j₁ hne).trans (le_discreteOffDiagMax hn g hne)

private lemma continuous_finset_sup'_real {α β : Type*} [TopologicalSpace α] {s : Finset β}
    (hs : s.Nonempty) {F : β → α → ℝ} (hF : ∀ b ∈ s, Continuous (F b)) :
    Continuous (fun x ↦ s.sup' hs fun b ↦ F b x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b => simpa using hF b (Finset.mem_singleton_self b)
  | cons b t hbt ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hF b (Finset.mem_cons_self b t)).max
      (ih fun c hc ↦ hF c (Finset.mem_cons_of_mem hc))

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {v : E} (h : ‖v‖ ^ 2 = 1) :
    ‖v‖ = 1 := by nlinarith [norm_nonneg v]

private lemma inner_linComb_fin2 {𝕜 : Type*} [RCLike 𝕜] (a₁ b₁ a₂ b₂ : 𝕜) :
    let e := EuclideanSpace.basisFun (Fin 2) 𝕜
    ⟪a₁ • e 0 + b₁ • e 1, a₂ • e 0 + b₂ • e 1⟫_𝕜 = star a₁ * a₂ + star b₁ * b₂ := by
  intro e
  have h00 : ⟪e 0, e 0⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 0]
  have h11 : ⟪e 1, e 1⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 1]
  have h01 : ⟪e 0, e 1⟫_𝕜 = 0 := e.orthonormal.2 (by decide)
  have h10 : ⟪e 1, e 0⟫_𝕜 = 0 := e.orthonormal.2 (by decide)
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h00, h11, h01,
    h10, ← RCLike.star_def]; ring

private lemma norm_sq_linComb_fin2 {𝕜 : Type*} [RCLike 𝕜] (a b : 𝕜) :
    let e := EuclideanSpace.basisFun (Fin 2) 𝕜
    ‖a • e 0 + b • e 1‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  intro e
  have hsq (z : 𝕜) : star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_linComb_fin2, hsq, hsq, map_add, RCLike.ofReal_re,
    RCLike.ofReal_re]

private lemma span_fin2_eq_top_of_mem {𝕜 : Type*} [RCLike 𝕜]
    (S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))
    (h0 : EuclideanSpace.basisFun (Fin 2) 𝕜 0 ∈ S)
    (h1 : EuclideanSpace.basisFun (Fin 2) 𝕜 1 ∈ S) : S = ⊤ := by
  let e := EuclideanSpace.basisFun (Fin 2) 𝕜
  rw [eq_top_iff]; intro x _
  have hrepr := e.sum_repr x; rw [Fin.sum_univ_two] at hrepr; rw [← hrepr]
  exact S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1)

end LocalHelpers

/-! ### Root-mean-square (RMS) absolute cross relation -/

section DiscreteRMS
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : ℕ}

/-- Root-mean-square (RMS) absolute cross relation of `(f, τ)`. -/
noncomputable def discreteRMS (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) : ℝ :=
  Real.sqrt ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, RCLike.re (f p.1 (τ p.2) * f p.2 (τ p.1)))

/-- Defining formula for `discreteRMS`. -/
theorem discreteRMS_def (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    discreteRMS f τ = Real.sqrt ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        RCLike.re (f p.1 (τ p.2) * f p.2 (τ p.1))) := by rfl

/-- Under `IsDiagNonnegSpec (discreteFrameOp f τ)` and `f_j(τ_j) = 1`, the off-diagonal sum
`∑_{j ≠ k} f_j(τ_k) f_k(τ_j)` has zero imaginary part. -/
theorem discreteRMS_im_offDiag_sum_eq_zero [FiniteDimensional 𝕜 X]
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    RCLike.im (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      f p.1 (τ p.2) * f p.2 (τ p.1)) = 0 := by
  have him := firstWelchBanach_im_double_sum_eq_zero hspec
  rw [sum_univ_eq_diag_add_offDiag fun j k ↦ f j (τ k) * f k (τ j), map_add] at him
  have hdiag : RCLike.im (∑ j : Fin n, f j (τ j) * f j (τ j)) = 0 := by simp [hnorm]
  linarith

/-- Nonnegativity of the radicand of `discreteRMS f τ` under `0 < d ≤ n`, `1 < n`, and
`f_j(τ_j) = 1`. -/
theorem discreteRMS_radicand_nonneg [FiniteDimensional 𝕜 X]
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} (hd : 0 < Module.finrank 𝕜 X)
    (hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    0 ≤ (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, RCLike.re (f p.1 (τ p.2) * f p.2 (τ p.1)) := by
  have hd_pos : (0 : ℝ) < Module.finrank 𝕜 X := Nat.cast_pos.mpr hd
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hsum := firstWelchBanach_sum_bound hd hspec
  rw [sum_univ_eq_diag_add_offDiag fun j k ↦ RCLike.re (f j (τ k) * f k (τ j))] at hsum
  simp only [hnorm, mul_one, RCLike.one_re, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hge : 0 ≤ (n : ℝ) ^ 2 / (Module.finrank 𝕜 X : ℝ) - (n : ℝ) := by
    rw [show (n : ℝ) ^ 2 / (Module.finrank 𝕜 X : ℝ) - (n : ℝ) =
      (n : ℝ) * ((n : ℝ) - Module.finrank 𝕜 X) / (Module.finrank 𝕜 X : ℝ) by field_simp]
    exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr (Nat.cast_le.mpr hdn))) hd_pos.le
  exact mul_nonneg (by positivity) (by linarith)

/-- Lower bound `((n - d) / (d (n - 1)))^{1/2} ≤ I_RMS(f, τ)` from the Banach Welch bound. -/
theorem discreteRMS_welch_bound [FiniteDimensional 𝕜 X]
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} (hd : 0 < Module.finrank 𝕜 X)
    (hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) ≤
      discreteRMS f τ := by
  set d := Module.finrank 𝕜 X; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsum := firstWelchBanach_sum_bound hd hspec
  rw [sum_univ_eq_diag_add_offDiag fun j k ↦ RCLike.re (f j (τ k) * f k (τ j))] at hsum
  simp only [hnorm, mul_one, RCLike.one_re, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [discreteRMS_def, Real.sqrt_le_sqrt_iff (discreteRMS_radicand_nonneg hd hdn hn hspec hnorm),
    show ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) =
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ((n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ)) by field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Upper bound `I_RMS(f, τ) ≤ max_{j ≠ k} ‖f_j(τ_k)‖`. -/
theorem discreteRMS_le_offDiagMax (hn : 1 < n) (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    discreteRMS f τ ≤ discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖) := by
  let g : Fin n → Fin n → ℝ := fun j k ↦ ‖f j (τ k)‖; set M := discreteOffDiagMax hn g
  have hM_nonneg : 0 ≤ M := offDiagMax_nonneg hn fun _ _ _ ↦ norm_nonneg _
  rw [discreteRMS_def, Real.sqrt_le_left hM_nonneg]
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hdenom_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      RCLike.re (f p.1 (τ p.2) * f p.2 (τ p.1)) ≤ M ^ 2 := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    calc RCLike.re (f p.1 (τ p.2) * f p.2 (τ p.1))
        ≤ g p.1 p.2 * g p.2 p.1 := (RCLike.re_le_norm _).trans_eq (norm_mul _ _)
      _ ≤ M ^ 2 := (mul_le_mul (le_discreteOffDiagMax hn g hne)
          (le_discreteOffDiagMax hn g hne.symm) (norm_nonneg _) hM_nonneg).trans_eq (sq M).symm
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      RCLike.re (f p.1 (τ p.2) * f p.2 (τ p.1)) ≤ ((n : ℝ) * ((n : ℝ) - 1)) * M ^ 2 :=
    (Finset.sum_le_sum hterm).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, card_offDiag_univ_fin])
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hdenom_pos.ne'])

/-- Two-sided RMS bounds `((n - d) / (d (n - 1)))^{1/2} ≤ I_RMS(f, τ) ≤ max_{j ≠ k} |f_j(τ_k)|`. -/
theorem discreteRMS_bounds [FiniteDimensional 𝕜 X]
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} (hd : 0 < Module.finrank 𝕜 X)
    (hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) ≤
        discreteRMS f τ ∧
      discreteRMS f τ ≤ discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖) :=
  ⟨discreteRMS_welch_bound hd hdn hn hspec hnorm, discreteRMS_le_offDiagMax hn f τ⟩

end DiscreteRMS

/-! ### Pseudo frame potential (PFP) -/

section DiscretePFP
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : ℕ}

/-- Nonemptiness of `Finset.univ ×ˢ Finset.univ` on `Fin n × Fin n` when `0 < n`. -/
theorem univ_product_univ_fin_nonempty (hn : 0 < n) :
    (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(⟨0, hn⟩, ⟨0, hn⟩), by simp⟩

/-- Pseudo frame potential `PFP(f, τ) = ∑_{j=1}^n ∑_{k=1}^n Re(f_j(τ_k) f_k(τ_j))`. -/
def discretePFP (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) * f k (τ j))

/-- Defining formula for `discretePFP`. -/
theorem discretePFP_def (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    discretePFP f τ = ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) * f k (τ j)) := by rfl

/-- Under `IsDiagNonnegSpec (discreteFrameOp f τ)`, `∑ j, ∑ k, f_j(τ_k) f_k(τ_j)` has zero
imaginary part and equals `(discretePFP f τ : 𝕜)`. -/
theorem discretePFP_im_eq_zero [FiniteDimensional 𝕜 X]
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) :
    RCLike.im (∑ j : Fin n, ∑ k : Fin n, f j (τ k) * f k (τ j)) = 0 ∧
      ((discretePFP f τ : ℝ) : 𝕜) = ∑ j : Fin n, ∑ k : Fin n, f j (τ k) * f k (τ j) := by
  refine ⟨firstWelchBanach_im_double_sum_eq_zero hspec, ?_⟩
  have hre := ofReal_re_trace_sq_eq_of_isDiagNonnegSpec hspec
  rw [trace_discreteFrameOp_sq] at hre; simpa only [discretePFP_def, map_sum] using hre

/-- Lower bound `n^2 / d ≤ PFP(f, τ)` under `f_j(τ_j) = 1` and `IsDiagNonnegSpec`. -/
theorem discretePFP_lower_bound [FiniteDimensional 𝕜 X]
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} (hd : 0 < Module.finrank 𝕜 X)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    ((n : ℝ) ^ 2) / (Module.finrank 𝕜 X : ℝ) ≤ discretePFP f τ := by
  simpa [hnorm, discretePFP_def] using firstWelchBanach_sum_bound hd hspec

/-- Upper bound `PFP(f, τ) ≤ n^2 max_{1 ≤ j, k ≤ n} |f_j(τ_k)|^2` (`0 < n`). -/
theorem discretePFP_upper_bound (hn : 0 < n) (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    discretePFP f τ ≤ (n : ℝ) ^ 2 *
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).sup'
        (univ_product_univ_fin_nonempty hn) fun p ↦ ‖f p.1 (τ p.2)‖ ^ 2) := by
  set M2 := (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).sup'
    (univ_product_univ_fin_nonempty hn) fun p ↦ ‖f p.1 (τ p.2)‖ ^ 2
  have hle_M2 : ∀ j k : Fin n, ‖f j (τ k)‖ ^ 2 ≤ M2 := fun j k ↦
    Finset.le_sup' (f := fun p : Fin n × Fin n ↦ ‖f p.1 (τ p.2)‖ ^ 2) (b := (j, k)) (by simp)
  have hterm : ∀ j k : Fin n, RCLike.re (f j (τ k) * f k (τ j)) ≤ M2 := fun j k ↦ by
    have h1 := RCLike.re_le_norm (f j (τ k) * f k (τ j)); rw [norm_mul] at h1
    linarith [two_mul_le_add_sq ‖f j (τ k)‖ ‖f k (τ j)‖, hle_M2 j k, hle_M2 k j]
  rw [discretePFP_def]
  exact (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc])

/-- Two-sided pseudo frame potential bounds `n^2 / d ≤ PFP(f, τ) ≤ n^2 max |f_j(τ_k)|^2`. -/
theorem discretePFP_bounds [FiniteDimensional 𝕜 X]
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} (hd : 0 < Module.finrank 𝕜 X) (hn : 0 < n)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    ((n : ℝ) ^ 2) / (Module.finrank 𝕜 X : ℝ) ≤ discretePFP f τ ∧
      discretePFP f τ ≤ (n : ℝ) ^ 2 *
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).sup'
          (univ_product_univ_fin_nonempty hn) fun p ↦ ‖f p.1 (τ p.2)‖ ^ 2) :=
  ⟨discretePFP_lower_bound hd hspec hnorm, discretePFP_upper_bound hn f τ⟩

/-- Equality `PFP(f, τ) = n^2 / d` holds under `f_j(τ_j) = 1` (`0 < d, 0 < n`) iff `(f, τ)` is a
tight discrete ASF. -/
theorem discretePFP_eq_lower_bound_iff_tight [FiniteDimensional 𝕜 X]
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} (hd : 0 < Module.finrank 𝕜 X) (hn : 0 < n)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    discretePFP f τ = ((n : ℝ) ^ 2) / (Module.finrank 𝕜 X : ℝ) ↔ IsTightDiscreteASF f τ := by
  have hiff := firstWelchBanach_normalized_eq_iff_tight hd hn hspec hnorm
  simp only [hnorm, RCLike.one_re, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hiff
  exact eq_comm.trans hiff

/-- Question 3.5 (lower-bound equality): whether `PFP(f, τ) = n^2 / d` holds iff `(f, τ)` is a
tight discrete ASF across all finite-dimensional Banach spaces (`0 < d, 0 < n`). -/
def DiscretePFPEqualityCharacterization.{u, v} : Prop :=
  ∀ {𝕜 : Type u} {X : Type v} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
    0 < Module.finrank 𝕜 X → 0 < n → IsDiagNonnegSpec (discreteFrameOp f τ) →
    (∀ j : Fin n, f j (τ j) = 1) →
    (discretePFP f τ = ((n : ℝ) ^ 2) / (Module.finrank 𝕜 X : ℝ) ↔ IsTightDiscreteASF f τ)

theorem discretePFPEqualityCharacterization_def.{u, v} :
    DiscretePFPEqualityCharacterization.{u, v} =
      ∀ {𝕜 : Type u} {X : Type v} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [FiniteDimensional 𝕜 X] (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
        0 < Module.finrank 𝕜 X → 0 < n → IsDiagNonnegSpec (discreteFrameOp f τ) →
        (∀ j : Fin n, f j (τ j) = 1) →
        (discretePFP f τ = ((n : ℝ) ^ 2) / (Module.finrank 𝕜 X : ℝ) ↔ IsTightDiscreteASF f τ) := by
  rfl

@[simp, grind =] theorem discretePFPEqualityCharacterization_iff.{u, v} :
    DiscretePFPEqualityCharacterization.{u, v} ↔
      ∀ {𝕜 : Type u} {X : Type v} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [FiniteDimensional 𝕜 X] (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X),
        0 < Module.finrank 𝕜 X → 0 < n → IsDiagNonnegSpec (discreteFrameOp f τ) →
        (∀ j : Fin n, f j (τ j) = 1) →
        (discretePFP f τ = ((n : ℝ) ^ 2) / (Module.finrank 𝕜 X : ℝ) ↔ IsTightDiscreteASF f τ) := by
  rfl

/-- Resolution of Question 3.5 for the lower bound of Theorem 3.4 (`PFP(f, τ) = n^2 / d`). -/
theorem discretePFPEqualityCharacterization.{u, v} :
    DiscretePFPEqualityCharacterization.{u, v} := fun _ _ hd hn hspec hnorm ↦
  discretePFP_eq_lower_bound_iff_tight hd hn hspec hnorm

end DiscretePFP

/-! ### Frame correlation and discrete Grassmannian frames -/

section GrassmannianDefs
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : ℕ}

/-- Frame correlation `M(f, τ) = max_{1 ≤ j, k ≤ n, j ≠ k} ‖f_j(τ_k)‖` (`1 < n`). -/
def discreteFrameCorrelation (hn : 1 < n) (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) : ℝ :=
  discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖)

/-- Defining formula for `discreteFrameCorrelation`. -/
theorem discreteFrameCorrelation_def (hn : 1 < n) (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    discreteFrameCorrelation hn f τ = discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖) := by rfl

@[simp, grind =] theorem discreteFrameCorrelation_eq (hn : 1 < n) (f : Fin n → StrongDual 𝕜 X)
    (τ : Fin n → X) : discreteFrameCorrelation hn f τ =
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖) := by rfl

/-- Admissibility predicate for unit-norm normalized discrete ASFs with diagonalizable nonnegative
frame operator. -/
def IsUnitDiagNonnegASF (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) : Prop :=
  IsDiscreteASF f τ ∧ (∀ j, ‖f j‖ = 1) ∧ (∀ j, ‖τ j‖ = 1) ∧ (∀ j, f j (τ j) = 1) ∧
    IsDiagNonnegSpec (discreteFrameOp f τ)

/-- Defining formula for `IsUnitDiagNonnegASF`. -/
theorem isUnitDiagNonnegASF_def (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    IsUnitDiagNonnegASF f τ = (IsDiscreteASF f τ ∧ (∀ j, ‖f j‖ = 1) ∧ (∀ j, ‖τ j‖ = 1) ∧
      (∀ j, f j (τ j) = 1) ∧ IsDiagNonnegSpec (discreteFrameOp f τ)) := by rfl

@[simp, grind =] theorem isUnitDiagNonnegASF_iff {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} :
    IsUnitDiagNonnegASF f τ ↔ IsDiscreteASF f τ ∧ (∀ j, ‖f j‖ = 1) ∧ (∀ j, ‖τ j‖ = 1) ∧
      (∀ j, f j (τ j) = 1) ∧ IsDiagNonnegSpec (discreteFrameOp f τ) := by rfl

/-- A pair `(f, τ)` is a discrete Grassmannian frame (`1 < n`) if it satisfies
`IsUnitDiagNonnegASF` and attains the infimum of `discreteFrameCorrelation`. -/
def IsDiscreteGrassmannianFrame (hn : 1 < n) (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) : Prop :=
  IsUnitDiagNonnegASF f τ ∧ discreteFrameCorrelation hn f τ =
    sInf {c : ℝ | ∃ (g : Fin n → StrongDual 𝕜 X) (ω : Fin n → X),
      IsUnitDiagNonnegASF g ω ∧ discreteFrameCorrelation hn g ω = c}

/-- Defining formula for `IsDiscreteGrassmannianFrame`. -/
theorem isDiscreteGrassmannianFrame_def (hn : 1 < n) (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    IsDiscreteGrassmannianFrame hn f τ = (IsUnitDiagNonnegASF f τ ∧
      discreteFrameCorrelation hn f τ = sInf {c : ℝ | ∃ (g : Fin n → StrongDual 𝕜 X)
        (ω : Fin n → X), IsUnitDiagNonnegASF g ω ∧ discreteFrameCorrelation hn g ω = c}) := by rfl

/-- Equivalence of `IsDiscreteGrassmannianFrame` with universal minimality of frame correlation. -/
theorem isDiscreteGrassmannianFrame_iff_forall_le (hn : 1 < n)
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} :
    IsDiscreteGrassmannianFrame hn f τ ↔ IsUnitDiagNonnegASF f τ ∧
      ∀ (g : Fin n → StrongDual 𝕜 X) (ω : Fin n → X), IsUnitDiagNonnegASF g ω →
        discreteFrameCorrelation hn f τ ≤ discreteFrameCorrelation hn g ω := by
  rw [isDiscreteGrassmannianFrame_def]; refine and_congr_right fun hf ↦ ?_
  set S : Set ℝ := {c : ℝ | ∃ (g : Fin n → StrongDual 𝕜 X) (ω : Fin n → X),
    IsUnitDiagNonnegASF g ω ∧ discreteFrameCorrelation hn g ω = c}
  have hbdd : BddBelow S := ⟨0, fun _ ⟨g, ω, _, hEq⟩ ↦
    hEq ▸ offDiagMax_nonneg hn fun _ _ _ ↦ norm_nonneg _⟩
  have hmem_f : discreteFrameCorrelation hn f τ ∈ S := ⟨f, τ, hf, rfl⟩
  exact ⟨fun heq g ω hg ↦ heq ▸ csInf_le hbdd ⟨g, ω, hg, rfl⟩,
    fun hmin ↦ le_antisymm (le_csInf ⟨_, hmem_f⟩ fun _ ⟨g, ω, hg, hEq⟩ ↦ hEq ▸ hmin g ω hg)
      (csInf_le hbdd hmem_f)⟩

/-- Continuity of the frame-correlation functional `(f, τ) ↦ discreteFrameCorrelation hn f τ` on
`(Fin n → StrongDual 𝕜 X) × (Fin n → X)`. -/
theorem continuous_discreteFrameCorrelation (hn : 1 < n) :
    Continuous (fun p : (Fin n → StrongDual 𝕜 X) × (Fin n → X) ↦
      discreteFrameCorrelation hn p.1 p.2) := by
  simp only [discreteFrameCorrelation_eq, discreteOffDiagMax_def]
  exact continuous_finset_sup'_real (offDiag_univ_fin_nonempty hn) fun jk _ ↦
    (((continuous_apply jk.1).comp continuous_fst).clm_apply
      ((continuous_apply jk.2).comp continuous_snd)).norm

/-- No discrete ASF of length `n` exists when `n < dim(X)`. -/
theorem not_exists_isDiscreteASF_of_lt_finrank (hn : n < Module.finrank 𝕜 X) :
    ¬ ∃ (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X), IsDiscreteASF f τ := by
  rintro ⟨f, τ, hbij⟩
  rw [isDiscreteASF_iff, discreteFrameOp_eq_comp] at hbij
  have hle : Module.finrank 𝕜 X ≤ Module.finrank 𝕜 (Fin n → 𝕜) :=
    LinearMap.finrank_le_finrank_of_surjective (Function.Surjective.of_comp hbij.surjective)
  rw [Module.finrank_fin_fun] at hle; omega

end GrassmannianDefs

/-! ### Existence of Grassmannian frames and fixed-`n` compactness counterexamples -/

section BanachGrassmannianExistence
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X]

/-- Any Auerbach basis `b` of `X` indexed by `Fin d` (`1 < d`) induces a discrete Grassmannian
frame `((b.coord j).toContinuousLinearMap, b j)` with zero frame correlation. -/
theorem isDiscreteGrassmannianFrame_of_isAuerbach {d : ℕ} (hd : 1 < d)
    (b : Module.Basis (Fin d) 𝕜 X) (hb : b.IsAuerbach) :
    IsDiscreteGrassmannianFrame hd (fun j ↦ (b.coord j).toContinuousLinearMap) (fun j ↦ b j) ∧
      discreteFrameCorrelation hd (fun j ↦ (b.coord j).toContinuousLinearMap)
        (fun j ↦ b j) = 0 := by
  let f : Fin d → StrongDual 𝕜 X := fun j ↦ (b.coord j).toContinuousLinearMap
  let τ : Fin d → X := fun j ↦ b j
  have hop_id : discreteFrameOp f τ = LinearMap.id := by
    ext x; rw [discreteFrameOp_apply, LinearMap.id_apply]
    simp [f, τ, Module.Basis.coord_apply]
  have hadm : IsUnitDiagNonnegASF f τ := by
    refine ⟨?_, fun j ↦ hb.norm_coord j, fun j ↦ hb.norm_apply j,
      fun j ↦ hb.isAuerbachSystem.apply_self j, ?_⟩
    · rw [isDiscreteASF_iff, hop_id]; exact Function.bijective_id
    · have hid : (LinearMap.id : X →ₗ[𝕜] X) = ((1 : ℝ) : 𝕜) • LinearMap.id := by simp
      rw [hop_id, hid]; exact isDiagNonnegSpec_smul_id zero_le_one
  have hcorr : discreteFrameCorrelation hd f τ = 0 := by
    refine le_antisymm ?_ (offDiagMax_nonneg hd fun _ _ _ ↦ norm_nonneg _)
    rw [discreteFrameCorrelation_eq, discreteOffDiagMax_le_iff]; intro j k hjk
    have h0 : f j (τ k) = 0 := hb.isAuerbachSystem.apply_ne hjk
    rw [h0, norm_zero]
  refine ⟨(isDiscreteGrassmannianFrame_iff_forall_le hd).mpr ⟨hadm, fun _ _ _ ↦ ?_⟩, hcorr⟩
  rw [hcorr]; exact offDiagMax_nonneg hd fun _ _ _ ↦ norm_nonneg _

/-- Existence of a discrete Grassmannian frame on every finite-dimensional Banach space `X` of
dimension `d > 1` at `n = d` (via Auerbach's theorem), achieving correlation `0`. -/
theorem exists_discreteGrassmannianFrame_banach (hd : 1 < Module.finrank 𝕜 X) :
    ∃ (f : Fin (Module.finrank 𝕜 X) → StrongDual 𝕜 X) (τ : Fin (Module.finrank 𝕜 X) → X),
      IsDiscreteGrassmannianFrame hd f τ ∧ discreteFrameCorrelation hd f τ = 0 := by
  obtain ⟨b, hb⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := 𝕜) (E := X)
  exact ⟨fun j ↦ (b.coord j).toContinuousLinearMap, fun j ↦ b j,
    isDiscreteGrassmannianFrame_of_isAuerbach hd b hb⟩

end BanachGrassmannianExistence

section HilbertGrassmannianExistence
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma eq_innerSL_of_unit_apply_one [CompleteSpace H] {g : StrongDual 𝕜 H} {ω : H}
    (hg : ‖g‖ = 1) (hω : ‖ω‖ = 1) (hgω : g ω = 1) : g = innerSL 𝕜 ω := by
  let u : H := (InnerProductSpace.toDual 𝕜 H).symm g
  have hu_norm : ‖u‖ = 1 := by simp [u, hg]
  have huω : ⟪u, ω⟫_𝕜 = 1 := by
    rw [show u = (InnerProductSpace.toDual 𝕜 H).symm g from rfl,
      InnerProductSpace.toDual_symm_apply, hgω]
  have hsub : ‖u - ω‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := 𝕜), hu_norm, hω, huω, RCLike.one_re]; ring
  have hueq : u = ω := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
  have hdu : InnerProductSpace.toDual 𝕜 H u = g :=
    (InnerProductSpace.toDual 𝕜 H).apply_symm_apply g
  rw [hueq] at hdu; exact hdu.symm

private lemma isUnitDiagNonnegASF_innerSL_of_span_eq_top [FiniteDimensional 𝕜 H] {n : ℕ}
    {τ : Fin n → H} (hunit : ∀ j, ‖τ j‖ = 1) (hspan : Submodule.span 𝕜 (Set.range τ) = ⊤) :
    IsUnitDiagNonnegASF (fun j ↦ innerSL 𝕜 (τ j)) τ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  let f : Fin n → StrongDual 𝕜 H := fun j ↦ innerSL 𝕜 (τ j)
  have hop : discreteFrameOp f τ = TauCeti.frameOperator 𝕜 τ := by
    ext x; simp [TauCeti.frameOperator_apply, f]
  have hinj : Function.Injective (TauCeti.frameOperator 𝕜 τ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker] at hx
    have hre := TauCeti.re_inner_frameOperator_apply_self (𝕜 := 𝕜) τ x
    rw [hx, inner_zero_left, RCLike.zero_re] at hre
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖⟪τ j, x⟫_𝕜‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hre.symm
    have hker : Submodule.span 𝕜 (Set.range τ) ≤ LinearMap.ker (innerSL 𝕜 x).toLinearMap := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; change ⟪x, τ j⟫_𝕜 = 0
      have hj := norm_eq_zero.mp (sq_eq_zero_iff.mp (hall j (Finset.mem_univ j)))
      rw [← inner_conj_symm x (τ j), hj, map_zero]
    rw [hspan] at hker; exact inner_self_eq_zero.mp (hker Submodule.mem_top)
  refine ⟨?_, fun j ↦ ?_, hunit, fun j ↦ ?_, ?_⟩
  · rw [isDiscreteASF_iff, hop]; exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · change ‖InnerProductSpace.toDual 𝕜 H (τ j)‖ = 1; rw [LinearIsometryEquiv.norm_map, hunit j]
  · change ⟪τ j, τ j⟫_𝕜 = 1; rw [inner_self_eq_norm_sq_to_K, hunit j, RCLike.ofReal_one, one_pow]
  · rw [hop]; exact isDiagNonnegSpec_of_isPositive (TauCeti.isPositive_frameOperator τ)

/-- Existence of a discrete Grassmannian frame of length `n` on every finite-dimensional Hilbert
space `H` over `𝕜` whenever `0 < dim(H) ≤ n` and `1 < n`. -/
theorem exists_discreteGrassmannianFrame_hilbert [FiniteDimensional 𝕜 H] {n : ℕ}
    (hd : 0 < Module.finrank 𝕜 H) (hdn : Module.finrank 𝕜 H ≤ n) (hn : 1 < n) :
    ∃ (f : Fin n → StrongDual 𝕜 H) (τ : Fin n → H), IsDiscreteGrassmannianFrame hn f τ := by
  classical
  have : ProperSpace H := FiniteDimensional.proper_rclike 𝕜 H
  let K : Set (Fin n → H) := Set.pi Set.univ fun _ ↦ Metric.sphere (0 : H) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1
  let v₀ : H := (stdOrthonormalBasis 𝕜 H) ⟨0, hd⟩
  have hv₀ : ‖v₀‖ = 1 := (stdOrthonormalBasis 𝕜 H).orthonormal.1 ⟨0, hd⟩
  have hKne : K.Nonempty := ⟨fun _ ↦ v₀, fun _ _ ↦ by simp [hv₀]⟩
  let Ψ : (Fin n → H) → ℝ := fun ω ↦ discreteOffDiagMax hn (fun j k ↦ ‖⟪ω j, ω k⟫_𝕜‖)
  have hΨ_cont : Continuous Ψ := by
    simp only [Ψ, discreteOffDiagMax_def]
    exact continuous_finset_sup'_real (offDiag_univ_fin_nonempty hn) fun p _ ↦
      (((continuous_apply p.1).inner (continuous_apply p.2))).norm
  obtain ⟨τ₀, hτ₀K, hτ₀_min⟩ := hK.exists_isMinOn hKne hΨ_cont.continuousOn
  have hτ₀_unit : ∀ j : Fin n, ‖τ₀ j‖ = 1 := fun j ↦ by simpa using hτ₀K j (Set.mem_univ j)
  let W : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range τ₀)
  obtain ⟨bset, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent 𝕜 (Set.range τ₀)
  choose idx hidx using fun x : bset ↦ hb_sub x.2
  have hidx_inj : Function.Injective idx := fun x y hxy ↦ Subtype.ext <| by
    rw [← hidx x, ← hidx y, hxy]
  let : Fintype bset := Fintype.ofInjective idx hidx_inj
  let B : Finset (Fin n) := Finset.univ.image idx
  have hB_card : B.card = Module.finrank 𝕜 W := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ]
    have hsp := finrank_span_eq_card hb_li
    rw [Subtype.range_coe, hb_span] at hsp; exact hsp.symm
  let m := Module.finrank 𝕜 Wᗮ
  have hm_eq : Module.finrank 𝕜 W + m = Module.finrank 𝕜 H := W.finrank_add_finrank_orthogonal
  have hm_le : m ≤ (Finset.univ \ B).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB_card]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le
  let eS : S ≃ Fin m := S.equivFin.trans (finCongr hS_card)
  let e_orth : OrthonormalBasis (Fin m) 𝕜 Wᗮ := stdOrthonormalBasis 𝕜 Wᗮ
  let τ : Fin n → H := fun j ↦ if hj : j ∈ S then (e_orth (eS ⟨j, hj⟩) : H) else τ₀ j
  have hτ_unit : ∀ j : Fin n, ‖τ j‖ = 1 := fun j ↦ by
    dsimp only [τ]; split_ifs with hj
    · rw [Submodule.norm_coe, e_orth.orthonormal.1]
    · exact hτ₀_unit j
  have hΨ_τ₀_nonneg : 0 ≤ Ψ τ₀ := offDiagMax_nonneg hn fun _ _ _ ↦ norm_nonneg _
  have hΨ_le : Ψ τ ≤ Ψ τ₀ := by
    dsimp only [Ψ]; rw [discreteOffDiagMax_le_iff]; intro j k hjk; dsimp only [τ]
    split_ifs with hj hk hk
    · have hne_eS : eS ⟨j, hj⟩ ≠ eS ⟨k, hk⟩ := fun he ↦
        hjk (congrArg Subtype.val (eS.injective he))
      have horth : ⟪(e_orth (eS ⟨j, hj⟩) : H), (e_orth (eS ⟨k, hk⟩) : H)⟫_𝕜 = 0 := by
        simpa using e_orth.orthonormal.2 hne_eS
      rw [horth, norm_zero]; exact hΨ_τ₀_nonneg
    · have hkW : τ₀ k ∈ W := Submodule.subset_span (Set.mem_range_self k)
      rw [Submodule.inner_left_of_mem_orthogonal hkW (e_orth (eS ⟨j, hj⟩)).2, norm_zero]
      exact hΨ_τ₀_nonneg
    · have hjW : τ₀ j ∈ W := Submodule.subset_span (Set.mem_range_self j)
      rw [Submodule.inner_right_of_mem_orthogonal hjW (e_orth (eS ⟨k, hk⟩)).2, norm_zero]
      exact hΨ_τ₀_nonneg
    · exact le_discreteOffDiagMax hn (fun a b ↦ ‖⟪τ₀ a, τ₀ b⟫_𝕜‖) hjk
  have hspan_top : Submodule.span 𝕜 (Set.range τ) = ⊤ := by
    rw [eq_top_iff, ← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W), sup_le_iff]
    refine ⟨?_, ?_⟩
    · change Submodule.span 𝕜 (Set.range τ₀) ≤ Submodule.span 𝕜 (Set.range τ)
      rw [← hb_span, Submodule.span_le]; intro x hx
      have hjB : idx ⟨x, hx⟩ ∈ B := Finset.mem_image_of_mem idx (Finset.mem_univ (⟨x, hx⟩ : bset))
      have hjS : idx ⟨x, hx⟩ ∉ S := fun hs ↦ (Finset.mem_sdiff.mp (hS_sub hs)).2 hjB
      have hmem : x ∈ Set.range τ := ⟨idx ⟨x, hx⟩, by simpa [τ, hjS] using hidx ⟨x, hx⟩⟩
      exact Submodule.subset_span hmem
    · intro y hy
      have hy_eq : y = ∑ i : Fin m, e_orth.repr ⟨y, hy⟩ i • (e_orth i : H) :=
        (congrArg Subtype.val (e_orth.sum_repr ⟨y, hy⟩)).symm.trans (by simp)
      rw [hy_eq]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      let j : S := eS.symm i
      have hmem : (e_orth i : H) ∈ Set.range τ := ⟨j.1, by simp [τ, j.2, j]⟩
      exact Submodule.subset_span hmem
  let f : Fin n → StrongDual 𝕜 H := fun j ↦ innerSL 𝕜 (τ j)
  refine ⟨f, τ, (isDiscreteGrassmannianFrame_iff_forall_le hn).mpr
    ⟨isUnitDiagNonnegASF_innerSL_of_span_eq_top hτ_unit hspan_top, fun g ω hg ↦ ?_⟩⟩
  have hg_eq : ∀ j : Fin n, g j = innerSL 𝕜 (ω j) := fun j ↦
    eq_innerSL_of_unit_apply_one (hg.2.1 j) (hg.2.2.1 j) (hg.2.2.2.1 j)
  have hωK : ω ∈ K := fun j _ ↦ by simp [hg.2.2.1 j]
  have hcorr_f : discreteFrameCorrelation hn f τ = Ψ τ := by
    simp [discreteFrameCorrelation_eq, Ψ, f]
  have hcorr_g : discreteFrameCorrelation hn g ω = Ψ ω := by
    simp only [discreteFrameCorrelation_eq, hg_eq]; rfl
  rw [hcorr_f, hcorr_g]; exact hΨ_le.trans (hτ₀_min hωK)

end HilbertGrassmannianExistence

/-- On `EuclideanSpace ℝ (Fin 2)` at `n = 2`, the admissible set `W` of `IsUnitDiagNonnegASF`
pairs is not compact (a sequence with angle `(π / 2) / (k + 1) → 0` converges outside `W`). -/
theorem not_isCompact_unitDiagNonnegASF_fin_two :
    ¬ IsCompact {p : (Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ×
      (Fin 2 → EuclideanSpace ℝ (Fin 2)) | IsUnitDiagNonnegASF p.1 p.2} := by
  intro hK
  let E := EuclideanSpace ℝ (Fin 2); let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let θ : ℕ → ℝ := fun k ↦ (Real.pi / 2) * (1 / ((k : ℝ) + 1))
  let τseq : ℕ → Fin 2 → E := fun k ↦ ![e 0, Real.cos (θ k) • e 0 + Real.sin (θ k) • e 1]
  let fseq : ℕ → Fin 2 → StrongDual ℝ E := fun k j ↦ innerSL ℝ (τseq k j)
  have hmem : ∀ k : ℕ, (fseq k, τseq k) ∈
      {p : (Fin 2 → StrongDual ℝ E) × (Fin 2 → E) | IsUnitDiagNonnegASF p.1 p.2} := fun k ↦ by
    refine isUnitDiagNonnegASF_innerSL_of_span_eq_top (fun j ↦ ?_) ?_
    · fin_cases j
      · exact e.orthonormal.1 0
      · change ‖Real.cos (θ k) • e 0 + Real.sin (θ k) • e 1‖ = 1
        exact norm_eq_one_of_sq (by rw [norm_sq_linComb_fin2]; simp [Real.cos_sq_add_sin_sq])
    · have hθ_pos : 0 < θ k := mul_pos (half_pos Real.pi_pos) (by positivity)
      have hθ_lt_pi : θ k < Real.pi := by
        have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have h2 : θ k ≤ Real.pi / 2 := by
          simpa [θ] using mul_le_mul_of_nonneg_left h1 (half_pos Real.pi_pos).le
        linarith [Real.pi_pos]
      have hsin_ne : Real.sin (θ k) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
      have he₀_mem : e 0 ∈ Submodule.span ℝ (Set.range (τseq k)) := Submodule.subset_span ⟨0, rfl⟩
      have hτ1_mem : Real.cos (θ k) • e 0 + Real.sin (θ k) • e 1 ∈
          Submodule.span ℝ (Set.range (τseq k)) := Submodule.subset_span ⟨1, rfl⟩
      refine span_fin2_eq_top_of_mem _ he₀_mem ?_
      have hsub := Submodule.sub_mem _ hτ1_mem (Submodule.smul_mem _ (Real.cos (θ k)) he₀_mem)
      rw [add_sub_cancel_left] at hsub
      have hsmul := Submodule.smul_mem _ (Real.sin (θ k))⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ hsin_ne, one_smul] at hsmul
  let τlim : Fin 2 → E := ![e 0, e 0]; let flim : Fin 2 → StrongDual ℝ E := fun _ ↦ innerSL ℝ (e 0)
  have hθ_tendsto : Filter.Tendsto θ Filter.atTop (nhds 0) := by
    simpa [θ] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Real.pi / 2)
  have hτ_tendsto : Filter.Tendsto τseq Filter.atTop (nhds τlim) := by
    rw [tendsto_pi_nhds]; intro j; fin_cases j
    · exact tendsto_const_nhds
    · change Filter.Tendsto (fun k ↦ Real.cos (θ k) • e 0 + Real.sin (θ k) • e 1) Filter.atTop
        (nhds (e 0))
      have hcos := (Real.continuous_cos.tendsto 0).comp hθ_tendsto
      have hsin := (Real.continuous_sin.tendsto 0).comp hθ_tendsto
      rw [Real.cos_zero] at hcos; rw [Real.sin_zero] at hsin
      simpa using (hcos.smul_const (e 0)).add (hsin.smul_const (e 1))
  have hf_tendsto : Filter.Tendsto fseq Filter.atTop (nhds flim) := by
    rw [tendsto_pi_nhds]; intro j
    have hlim : flim j = InnerProductSpace.toDual ℝ E (τlim j) := by fin_cases j <;> rfl
    rw [hlim]
    exact ((InnerProductSpace.toDual ℝ E).continuous.tendsto (τlim j)).comp
      ((tendsto_pi_nhds.mp hτ_tendsto) j)
  have hlim_mem := hK.isClosed.mem_of_tendsto (hf_tendsto.prodMk_nhds hτ_tendsto)
    (Filter.Eventually.of_forall hmem)
  have he1_zero : discreteFrameOp flim τlim (e 1) = discreteFrameOp flim τlim 0 := by
    rw [discreteFrameOp_apply, map_zero, Fin.sum_univ_two]
    have horth : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide)
    change ⟪e 0, e 1⟫_ℝ • e 0 + ⟪e 0, e 1⟫_ℝ • e 0 = 0; simp [horth]
  exact (e.toBasis.ne_zero 1) ((isDiscreteASF_iff.mp hlim_mem.1).injective he1_zero)

/-! ### Equiangular approximate Schauder frames, Banach Zauner problem, and Welch equality -/

section EquiangularAndZauner
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : ℕ}

/-- A pair `(f, τ)` is `γ`-equiangular if `0 ≤ γ` and `‖f_j(τ_k)‖ ^ 2 = γ` for all `j ≠ k`. -/
def IsDiscreteEquiangular (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∀ j k : Fin n, j ≠ k → ‖f j (τ k)‖ ^ 2 = γ

/-- Defining formula for `IsDiscreteEquiangular`. -/
theorem isDiscreteEquiangular_def (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) (γ : ℝ) :
    IsDiscreteEquiangular f τ γ = (0 ≤ γ ∧ ∀ j k : Fin n, j ≠ k → ‖f j (τ k)‖ ^ 2 = γ) := by rfl

@[simp, grind =] theorem isDiscreteEquiangular_iff {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    {γ : ℝ} : IsDiscreteEquiangular f τ γ ↔ 0 ≤ γ ∧ ∀ j k : Fin n, j ≠ k → ‖f j (τ k)‖ ^ 2 = γ := by
  rfl

/-- Banach-space Zauner frame property on a `d`-dimensional complex normed space `E` (`d^2` unit
vectors and functionals forming a `(1 / (d + 1))`-equiangular tight ASF). -/
def AdmitsBanachZaunerFrame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∃ (f : Fin (Module.finrank ℂ E ^ 2) → StrongDual ℂ E)
    (τ : Fin (Module.finrank ℂ E ^ 2) → E),
    IsTightDiscreteASF f τ ∧ IsDiagNonnegSpec (discreteFrameOp f τ) ∧
    (∀ j, ‖f j‖ = 1 ∧ ‖τ j‖ = 1 ∧ ‖f j (τ j)‖ = 1) ∧
    IsDiscreteEquiangular f τ (1 / ((Module.finrank ℂ E : ℝ) + 1))

/-- Defining formula for `AdmitsBanachZaunerFrame`. -/
theorem admitsBanachZaunerFrame_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    AdmitsBanachZaunerFrame E =
      ∃ (f : Fin (Module.finrank ℂ E ^ 2) → StrongDual ℂ E)
        (τ : Fin (Module.finrank ℂ E ^ 2) → E),
        IsTightDiscreteASF f τ ∧ IsDiagNonnegSpec (discreteFrameOp f τ) ∧
        (∀ j, ‖f j‖ = 1 ∧ ‖τ j‖ = 1 ∧ ‖f j (τ j)‖ = 1) ∧
        IsDiscreteEquiangular f τ (1 / ((Module.finrank ℂ E : ℝ) + 1)) := by
  rfl

@[simp, grind =]
theorem admitsBanachZaunerFrame_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    AdmitsBanachZaunerFrame E ↔
      ∃ (f : Fin (Module.finrank ℂ E ^ 2) → StrongDual ℂ E)
        (τ : Fin (Module.finrank ℂ E ^ 2) → E),
        IsTightDiscreteASF f τ ∧ IsDiagNonnegSpec (discreteFrameOp f τ) ∧
        (∀ j, ‖f j‖ = 1 ∧ ‖τ j‖ = 1 ∧ ‖f j (τ j)‖ = 1) ∧
        IsDiscreteEquiangular f τ (1 / ((Module.finrank ℂ E : ℝ) + 1)) := by
  rfl

/-- Every `d`-dimensional complex normed space in universe `u` satisfies
`AdmitsBanachZaunerFrame`. -/
def IsBanachZaunerDimension.{u} (d : ℕ) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
    Module.finrank ℂ E = d → AdmitsBanachZaunerFrame E

/-- Defining formula for `IsBanachZaunerDimension`. -/
theorem isBanachZaunerDimension_def.{u} (d : ℕ) :
    IsBanachZaunerDimension.{u} d =
      (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
        Module.finrank ℂ E = d → AdmitsBanachZaunerFrame E) := by
  rfl

@[simp, grind =]
theorem isBanachZaunerDimension_iff.{u} {d : ℕ} :
    IsBanachZaunerDimension.{u} d ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
        Module.finrank ℂ E = d → AdmitsBanachZaunerFrame E := by
  rfl

/-- Open conjecture (Conjecture 3.10, Zauner's conjecture for Banach spaces): for every positive
integer `d`, every `d`-dimensional complex normed space in universe `u` admits a
`(1 / (d + 1))`-equiangular tight normalized ASF of `d^2` unit elements. -/
def BanachZaunerStatement.{u} : Prop :=
  ∀ d : ℕ, 0 < d → IsBanachZaunerDimension.{u} d

/-- Defining formula for `BanachZaunerStatement`. -/
theorem banachZaunerStatement_def.{u} :
    BanachZaunerStatement.{u} = ∀ d : ℕ, 0 < d → IsBanachZaunerDimension.{u} d := by
  rfl

@[simp, grind =]
theorem banachZaunerStatement_iff.{u} :
    BanachZaunerStatement.{u} ↔ ∀ d : ℕ, 0 < d → IsBanachZaunerDimension.{u} d := by
  rfl

/-- Every `1`-dimensional complex normed space satisfies `AdmitsBanachZaunerFrame`. -/
theorem admitsBanachZaunerFrame_of_finrank_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hd : Module.finrank ℂ E = 1) :
    AdmitsBanachZaunerFrame E := by
  obtain ⟨b, hb⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := ℂ) (E := E)
  have hd2 : Module.finrank ℂ E ^ 2 = Module.finrank ℂ E := by rw [hd]; norm_num
  let e : Fin (Module.finrank ℂ E ^ 2) ≃ Fin (Module.finrank ℂ E) := finCongr hd2
  let f : Fin (Module.finrank ℂ E ^ 2) → StrongDual ℂ E :=
    fun j ↦ (b.coord (e j)).toContinuousLinearMap
  let τ : Fin (Module.finrank ℂ E ^ 2) → E := fun j ↦ b (e j)
  have hop_id : discreteFrameOp f τ = LinearMap.id := by
    ext x; rw [discreteFrameOp_apply, LinearMap.id_apply]
    change (∑ j, b.coord (e j) x • b (e j)) = x
    rw [Equiv.sum_comp e (fun i ↦ b.coord i x • b i)]; simp [Module.Basis.coord_apply]
  refine ⟨f, τ, isTightDiscreteASF_iff.mpr ⟨1, one_ne_zero, by simp [hop_id]⟩, ?_, fun j ↦ ?_, ?_⟩
  · have hid : (LinearMap.id : E →ₗ[ℂ] E) = ((1 : ℝ) : ℂ) • LinearMap.id := by simp
    rw [hop_id, hid]; exact isDiagNonnegSpec_smul_id zero_le_one
  · refine ⟨hb.norm_coord (e j), hb.norm_apply (e j), ?_⟩
    rw [show f j (τ j) = 1 from hb.isAuerbachSystem.apply_self (e j), norm_one]
  · refine ⟨by positivity, fun j k hjk ↦ False.elim (hjk ?_)⟩
    have hcard : Fintype.card (Fin (Module.finrank ℂ E ^ 2)) = 1 := by simp [hd]
    have : Subsingleton (Fin (Module.finrank ℂ E ^ 2)) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact Subsingleton.elim j k

/-- Unconditional verification of `IsBanachZaunerDimension 1` in every universe `u`. -/
theorem isBanachZaunerDimension_one.{u} : IsBanachZaunerDimension.{u} 1 :=
  fun _ _ _ _ hd ↦ admitsBanachZaunerFrame_of_finrank_one hd

/-- Welch lower bound `((n - d) / (d (n - 1)))^{1/2} ≤ M(f, τ)` for `IsUnitDiagNonnegASF`. -/
theorem discreteGrassmannian_welch_lower_bound [FiniteDimensional 𝕜 X]
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} (hd : 0 < Module.finrank 𝕜 X)
    (hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n) (h : IsUnitDiagNonnegASF f τ) :
    Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) ≤
      discreteFrameCorrelation hn f τ :=
  firstWelchBanach_normalized_bound hd hdn hn h.2.2.2.2 h.2.2.2.1

/-- If `(f, τ)` is `c`-equiangular (`1 < n`), then `discreteFrameCorrelation hn f τ = √c`. -/
theorem discreteFrameCorrelation_eq_sqrt_of_equiangular (hn : 1 < n)
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} {c : ℝ} (heq : IsDiscreteEquiangular f τ c) :
    discreteFrameCorrelation hn f τ = Real.sqrt c := by
  have hval : ∀ j k : Fin n, j ≠ k → ‖f j (τ k)‖ = Real.sqrt c := fun j k hjk ↦ by
    rw [← heq.2 j k hjk, Real.sqrt_sq (norm_nonneg _)]
  rw [discreteFrameCorrelation_eq]
  refine le_antisymm (discreteOffDiagMax_le_iff hn |>.mpr fun j k hjk ↦ (hval j k hjk).le) ?_
  let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := fun h ↦ by simpa [j₀, j₁] using congrArg Fin.val h
  exact (hval j₀ j₁ hne).symm.trans_le (le_discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖) hne)

/-- If `0 ≤ γ` and `(f, τ)` is `γ ^ 2`-equiangular (`1 < n`), then `M(f, τ) = γ`. -/
theorem discreteFrameCorrelation_eq_of_equiangular_sq (hn : 1 < n)
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} {γ : ℝ} (hγ : 0 ≤ γ)
    (heq : IsDiscreteEquiangular f τ (γ ^ 2)) : discreteFrameCorrelation hn f τ = γ := by
  rw [discreteFrameCorrelation_eq_sqrt_of_equiangular hn heq, Real.sqrt_sq hγ]

/-- Every `((n - d) / (d (n - 1)))`-equiangular `IsUnitDiagNonnegASF` pair attains the Welch bound
and is a discrete Grassmannian frame. -/
theorem isDiscreteGrassmannianFrame_of_equiangular_welch [FiniteDimensional 𝕜 X]
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} (hd : 0 < Module.finrank 𝕜 X)
    (hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n) (hadm : IsUnitDiagNonnegASF f τ)
    (heq : IsDiscreteEquiangular f τ
      (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1)))) :
    discreteFrameCorrelation hn f τ =
        Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) ∧
      IsDiscreteGrassmannianFrame hn f τ := by
  have hcorr := discreteFrameCorrelation_eq_sqrt_of_equiangular hn heq
  refine ⟨hcorr, (isDiscreteGrassmannianFrame_iff_forall_le hn).mpr ⟨hadm, fun g ω hg ↦ ?_⟩⟩
  rw [hcorr]; exact discreteGrassmannian_welch_lower_bound hd hdn hn hg

/-- Positive resolution of Question 3.12(i) for `γ^2`-equiangularity: equality
`M(f, τ) = √((n - d) / (d (n - 1)))` forces `(f, τ)` to be `((n - d) / (d (n - 1)))`-equiangular
and a tight discrete ASF. -/
theorem isDiscreteEquiangular_of_frameCorrelation_eq_welch [FiniteDimensional 𝕜 X]
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} (hd : 0 < Module.finrank 𝕜 X)
    (hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1)
    (heqM : discreteFrameCorrelation hn f τ =
      Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1)))) :
    IsDiscreteEquiangular f τ
      (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) ∧
      IsTightDiscreteASF f τ := by
  set d := Module.finrank 𝕜 X
  set c : ℝ := ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1))
  set M : ℝ := discreteFrameCorrelation hn f τ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hdn))
    (mul_nonneg hd_pos.le hn1_pos.le)
  have hM0 : 0 ≤ M := heqM ▸ Real.sqrt_nonneg c
  have hM2 : M ^ 2 = c := by rw [heqM, Real.sq_sqrt hc0]
  have hle_M : ∀ j k : Fin n, j ≠ k → ‖f j (τ k)‖ ≤ M := fun j k hjk ↦
    le_discreteOffDiagMax hn (fun a b ↦ ‖f a (τ b)‖) hjk
  have hprod_le : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      ‖f p.1 (τ p.2)‖ * ‖f p.2 (τ p.1)‖ ≤ c := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact (mul_le_mul (hle_M p.1 p.2 hne) (hle_M p.2 p.1 hne.symm)
      (norm_nonneg _) hM0).trans_eq ((sq M).symm.trans hM2)
  have hsum_low := firstWelchBanach_sum_bound hd hspec
  simp only [hnorm, RCLike.one_re, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hsum_low
  have hre_le : ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) * f k (τ j)) ≤
      (n : ℝ) + ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ‖f p.1 (τ p.2)‖ * ‖f p.2 (τ p.1)‖ := by
    refine (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ RCLike.re_le_norm _).trans ?_
    rw [sum_univ_eq_diag_add_offDiag fun j k ↦ ‖f j (τ k) * f k (τ j)‖]
    simp only [hnorm, mul_one, norm_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, norm_mul]
    exact le_rfl
  have hoff_upper : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      ‖f p.1 (τ p.2)‖ * ‖f p.2 (τ p.1)‖ ≤ ((n : ℝ) * ((n : ℝ) - 1)) * c :=
    (Finset.sum_le_sum hprod_le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, card_offDiag_univ_fin])
  have hc_ident : (n : ℝ) + ((n : ℝ) * ((n : ℝ) - 1)) * c = (n : ℝ) ^ 2 / (d : ℝ) := by
    dsimp [c]; field_simp [hd_pos.ne', hn1_pos.ne']; ring
  have hsum_eq : (∑ j : Fin n, RCLike.re (f j (τ j))) ^ 2 / (d : ℝ) =
      ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) * f k (τ j)) := by
    simp only [hnorm, RCLike.one_re, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    linarith
  have htight : IsTightDiscreteASF f τ :=
    (firstWelchBanach_normalized_eq_iff_tight hd (by omega) hspec hnorm).mp hsum_eq
  have hoff_eq : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (c - ‖f p.1 (τ p.2)‖ * ‖f p.2 (τ p.1)‖) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_offDiag_univ_fin]
    linarith
  have hall_prod : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      c - ‖f p.1 (τ p.2)‖ * ‖f p.2 (τ p.1)‖ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦ sub_nonneg.mpr (hprod_le p hp)).mp hoff_eq
  refine ⟨⟨hc0, fun j k hjk ↦ ?_⟩, htight⟩
  have hp_mem : (j, k) ∈ (Finset.univ : Finset (Fin n)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩
  have hjk_prod : ‖f j (τ k)‖ * ‖f k (τ j)‖ = M ^ 2 := by
    linarith [hall_prod (j, k) hp_mem, hM2]
  have hjk_eq : ‖f j (τ k)‖ = M := by
    rcases eq_or_lt_of_le hM0 with h0 | hpos
    · linarith [hle_M j k hjk, norm_nonneg (f j (τ k))]
    · nlinarith [hle_M j k hjk, hle_M k j hjk.symm, norm_nonneg (f j (τ k))]
  rw [hjk_eq, hM2]

/-- Question 3.12(i) (with `γ^2`-equiangularity matching Definition 3.9): whether equality
`M(f, τ) = √((n - d) / (d (n - 1)))` implies `((n - d) / (d (n - 1)))`-equiangularity. -/
def DiscreteEquiangularEqualityCharacterization.{u, v} : Prop :=
  ∀ {𝕜 : Type u} {X : Type v} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    (_hd : 0 < Module.finrank 𝕜 X) (_hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n),
    IsUnitDiagNonnegASF f τ →
    discreteFrameCorrelation hn f τ =
      Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) →
    IsDiscreteEquiangular f τ
      (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1)))

theorem discreteEquiangularEqualityCharacterization_def.{u, v} :
    DiscreteEquiangularEqualityCharacterization.{u, v} =
      ∀ {𝕜 : Type u} {X : Type v} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [FiniteDimensional 𝕜 X] (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
        (_hd : 0 < Module.finrank 𝕜 X) (_hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n),
        IsUnitDiagNonnegASF f τ →
        discreteFrameCorrelation hn f τ =
          Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) /
            ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) →
        IsDiscreteEquiangular f τ
          (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) := by
  rfl

@[simp, grind =] theorem discreteEquiangularEqualityCharacterization_iff.{u, v} :
    DiscreteEquiangularEqualityCharacterization.{u, v} ↔
      ∀ {𝕜 : Type u} {X : Type v} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
        [FiniteDimensional 𝕜 X] (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
        (_hd : 0 < Module.finrank 𝕜 X) (_hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n),
        IsUnitDiagNonnegASF f τ →
        discreteFrameCorrelation hn f τ =
          Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) /
            ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) →
        IsDiscreteEquiangular f τ
          (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) := by
  rfl

/-- Unconditional affirmative resolution of `DiscreteEquiangularEqualityCharacterization`. -/
theorem discreteEquiangularEqualityCharacterization.{u, v} :
    DiscreteEquiangularEqualityCharacterization.{u, v} :=
  fun _ _ hd hdn hn hadm heqM ↦
    (isDiscreteEquiangular_of_frameCorrelation_eq_welch hd hdn hn hadm.2.2.2.2 hadm.2.2.2.1 heqM).1

/-- Open question (Question 3.12(ii)): whether equality in the discrete Grassmannian Welch bound
in dimension `d > 1` entails a non-trivial upper-bound relation `R(n, dim(X))` between frame
cardinality `n` and ambient dimension `dim(X)` (generalizing Gerzon's bound `n ≤ Z(d, 𝕜)` from
Hilbert spaces; at `d = 1`, the Welch bound equals `1` and is attained for every `n > 1`). -/
def DiscreteEquiangularCountDimensionRelation.{u, v} : Prop :=
  ∃ R : ℕ → ℕ → Prop, (∀ d : ℕ, 1 < d → ∃ n : ℕ, d < n ∧ ¬ R n d) ∧
    ∀ {𝕜 : Type u} {X : Type v} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [FiniteDimensional 𝕜 X] (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
      (_hd : 1 < Module.finrank 𝕜 X) (_hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n),
      IsUnitDiagNonnegASF f τ →
      discreteFrameCorrelation hn f τ =
        Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) /
          ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) →
      R n (Module.finrank 𝕜 X)

theorem discreteEquiangularCountDimensionRelation_def.{u, v} :
    DiscreteEquiangularCountDimensionRelation.{u, v} =
      ∃ R : ℕ → ℕ → Prop, (∀ d : ℕ, 1 < d → ∃ n : ℕ, d < n ∧ ¬ R n d) ∧
        ∀ {𝕜 : Type u} {X : Type v} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
          [FiniteDimensional 𝕜 X] (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
          (_hd : 1 < Module.finrank 𝕜 X) (_hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n),
          IsUnitDiagNonnegASF f τ →
          discreteFrameCorrelation hn f τ =
            Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) /
              ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) →
          R n (Module.finrank 𝕜 X) := by
  rfl

@[simp, grind =] theorem discreteEquiangularCountDimensionRelation_iff.{u, v} :
    DiscreteEquiangularCountDimensionRelation.{u, v} ↔
      ∃ R : ℕ → ℕ → Prop, (∀ d : ℕ, 1 < d → ∃ n : ℕ, d < n ∧ ¬ R n d) ∧
        ∀ {𝕜 : Type u} {X : Type v} {n : ℕ} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
          [FiniteDimensional 𝕜 X] (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
          (_hd : 1 < Module.finrank 𝕜 X) (_hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n),
          IsUnitDiagNonnegASF f τ →
          discreteFrameCorrelation hn f τ =
            Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) /
              ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) →
          R n (Module.finrank 𝕜 X) := by
  rfl

end EquiangularAndZauner

/-- Counterexample on `EuclideanSpace ℂ (Fin 2)` (`d = 2, n = 3`) with `γ = 1 / 2`: an admissible
`IsUnitDiagNonnegASF` pair that is `γ`-equiangular while `M(f, τ) = 1 / √2 ≠ γ`. -/
theorem cng2_counterexample_gamma_equiangular :
    let d := Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))
    let γ : ℝ := Real.sqrt (((3 : ℝ) - d) / ((d : ℝ) * ((3 : ℝ) - 1)))
    ∃ (f : Fin 3 → StrongDual ℂ (EuclideanSpace ℂ (Fin 2)))
      (τ : Fin 3 → EuclideanSpace ℂ (Fin 2)),
      IsUnitDiagNonnegASF f τ ∧ IsDiscreteEquiangular f τ γ ∧
      discreteFrameCorrelation (by decide : 1 < 3) f τ ≠ γ := by
  intro d γ; have hd_eq : d = 2 := by simp [d]
  have hγ_eq : γ = 1 / 2 := by
    change Real.sqrt (((3 : ℝ) - d) / ((d : ℝ) * ((3 : ℝ) - 1))) = 1 / 2
    rw [hd_eq, show ((3 : ℝ) - (2 : ℕ)) / (((2 : ℕ) : ℝ) * ((3 : ℝ) - 1)) = (1 / 2 : ℝ) ^ 2 by
      norm_num, Real.sqrt_sq (by positivity)]
  let E := EuclideanSpace ℂ (Fin 2); let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let s : ℝ := 1 / Real.sqrt 2
  have hs_sq : s ^ 2 = 1 / 2 := by dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  let c : ℂ := (s : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [s]; positivity)
  have hc_norm_sq : ‖c‖ ^ 2 = 1 / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hs_sq]
  let τ : Fin 3 → E := ![e 0, c • e 0 + c • e 1, c • e 0 + (Complex.I * c) • e 1]
  let f : Fin 3 → StrongDual ℂ E := fun j ↦ innerSL ℂ (τ j)
  have hτ_unit : ∀ j : Fin 3, ‖τ j‖ = 1 := fun j ↦ by
    fin_cases j
    · exact e.orthonormal.1 0
    · change ‖c • e 0 + c • e 1‖ = 1
      exact norm_eq_one_of_sq (by rw [norm_sq_linComb_fin2, hc_norm_sq]; norm_num)
    · change ‖c • e 0 + (Complex.I * c) • e 1‖ = 1
      refine norm_eq_one_of_sq ?_
      rw [norm_sq_linComb_fin2, norm_mul, mul_pow, Complex.norm_I, one_pow, one_mul, hc_norm_sq]
      norm_num
  have hspan : Submodule.span ℂ (Set.range τ) = ⊤ := by
    have he₀_mem : e 0 ∈ Submodule.span ℂ (Set.range τ) := Submodule.subset_span ⟨0, rfl⟩
    have hτ1_mem : c • e 0 + c • e 1 ∈ Submodule.span ℂ (Set.range τ) :=
      Submodule.subset_span ⟨1, rfl⟩
    refine span_fin2_eq_top_of_mem _ he₀_mem ?_
    have hsub := Submodule.sub_mem _ hτ1_mem (Submodule.smul_mem _ c he₀_mem)
    rw [add_sub_cancel_left] at hsub
    have hsmul := Submodule.smul_mem _ c⁻¹ hsub
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsmul
  have hequi : IsDiscreteEquiangular f τ γ := by
    rw [hγ_eq]; refine ⟨by positivity, fun j k hjk ↦ ?_⟩
    have h01 : ‖⟪τ 0, τ 1⟫_ℂ‖ ^ 2 = 1 / 2 := by
      have hi : ⟪e 0, c • e 0 + c • e 1⟫_ℂ = c := by
        simpa [e] using inner_linComb_fin2 (𝕜 := ℂ) 1 0 c c
      change ‖⟪e 0, c • e 0 + c • e 1⟫_ℂ‖ ^ 2 = 1 / 2; rw [hi, hc_norm_sq]
    have h02 : ‖⟪τ 0, τ 2⟫_ℂ‖ ^ 2 = 1 / 2 := by
      have hi : ⟪e 0, c • e 0 + (Complex.I * c) • e 1⟫_ℂ = c := by
        simpa [e] using inner_linComb_fin2 (𝕜 := ℂ) 1 0 c (Complex.I * c)
      change ‖⟪e 0, c • e 0 + (Complex.I * c) • e 1⟫_ℂ‖ ^ 2 = 1 / 2; rw [hi, hc_norm_sq]
    have h12 : ‖⟪τ 1, τ 2⟫_ℂ‖ ^ 2 = 1 / 2 := by
      have hi : ⟪τ 1, τ 2⟫_ℂ = ((1 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
        change ⟪c • e 0 + c • e 1, c • e 0 + (Complex.I * c) • e 1⟫_ℂ = _
        rw [inner_linComb_fin2]
        have hconj : star c = c := Complex.conj_ofReal s
        have hss : c * c = ((1 / 2 : ℝ) : ℂ) := by
          change (s : ℂ) * (s : ℂ) = ((1 / 2 : ℝ) : ℂ); norm_cast; linear_combination hs_sq
        rw [hconj]; linear_combination (1 + Complex.I) * hss
      have h1I : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      rw [hi, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, h1I]; norm_num
    change ‖⟪τ j, τ k⟫_ℂ‖ ^ 2 = 1 / 2
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact h01
    · exact h02
    · rw [norm_inner_symm]; exact h01
    · exact absurd rfl hjk
    · exact h12
    · rw [norm_inner_symm]; exact h02
    · rw [norm_inner_symm]; exact h12
    · exact absurd rfl hjk
  refine ⟨f, τ, isUnitDiagNonnegASF_innerSL_of_span_eq_top hτ_unit hspan, hequi, ?_⟩
  rw [discreteFrameCorrelation_eq_sqrt_of_equiangular (by decide) hequi, hγ_eq]
  intro hbad; have hsq := congrArg (· ^ 2) hbad
  rw [Real.sq_sqrt (by positivity)] at hsq; norm_num at hsq

end Papers.arxiv_2201_00980
