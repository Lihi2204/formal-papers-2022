module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Papers.arxiv_2204_03787.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Eigenvalues, Spectral Radius, Perron–Frobenius Theory, and Energy of $RD_\alpha(G)$

This module establishes the ordered eigenvalues, characteristic polynomial, real spectrum multiset,
spectral radius, Rayleigh bounds, irreducibility and unique positive unit Perron eigenvector,
isomorphism invariance, and generalized reciprocal distance energy for the generalized reciprocal
distance matrix $RD_\alpha(G)$ under standard Lean axioms.

## Main declarations

- **Ordered eigenvalues, characteristic polynomial, and spectrum**:
  `genReciprocalDistEigenvalues`, `genReciprocalDistCharpoly`, `genReciprocalDistSpectrum`,
  `sum_genReciprocalDistEigenvalues`.
- **Spectral radius and Rayleigh inequalities**:
  `genReciprocalDistSpectralRadius`, `reciprocalDistSpectralRadius`,
  `reciprocalSignlessLapSpectralRadius`, `genReciprocalDistSpectralRadius_half`,
  `genReciprocalDistSpectralRadius_one`, `dotProduct_genReciprocalDistMatrix_mulVec_le`,
  `genReciprocalDistSpectralRadius_lt_of_dotProduct_sub_pos`.
- **Irreducibility, Perron–Frobenius eigenvector, and energy**:
  `Connected.isIrreducible_genReciprocalDistMatrix`,
  `Connected.existsUnique_pos_unit_eigenvector_genReciprocalDistMatrix`,
  `Connected.genReciprocalDistPerronVec`, `genReciprocalDistEnergy`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`):
- Section 1 (Lines 58–62): `genReciprocalDistSpectrum`, `genReciprocalDistEigenvalues`,
  `genReciprocalDistSpectralRadius`, `genReciprocalDistSpectralRadius_half`.
- Section 3 (Line 339): `Connected.isIrreducible_genReciprocalDistMatrix`.
- Section 4 (Lines 620–630): `Connected.genReciprocalDistPerronVec`,
  `sub_genReciprocalDistSpectralRadius_ge_dotProduct`.
- Section 5 (Lines 884–890): `genReciprocalDistEnergy`, `genReciprocalDistEnergy_zero`,
  `genReciprocalDistEnergy_half`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_03787

/-! ### 3. Eigenvalues, Spectral Radius, Perron–Frobenius Theory, and Energy -/

section SpectrumAndPerronFrobenius

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sorted real eigenvalues $\lambda_1(RD_\alpha(G)) \ge \dots \ge \lambda_n(RD_\alpha(G))$ of
`genReciprocalDistMatrix α G`, indexed in nonincreasing order by `Fin (Fintype.card V)`. -/
@[nolint defsWithUnderscore]
noncomputable def genReciprocalDistEigenvalues (α : ℝ) (G : SimpleGraph V) :
    Fin (Fintype.card V) → ℝ := (isHermitian_genReciprocalDistMatrix α G).eigenvalues₀

theorem genReciprocalDistEigenvalues_def (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistEigenvalues α G =
      (isHermitian_genReciprocalDistMatrix α G).eigenvalues₀ := by rfl
theorem genReciprocalDistEigenvalues_antitone (α : ℝ) (G : SimpleGraph V) :
    Antitone (genReciprocalDistEigenvalues α G) :=
  (isHermitian_genReciprocalDistMatrix α G).eigenvalues₀_antitone

theorem genReciprocalDistEigenvalues_one (G : SimpleGraph V) :
    genReciprocalDistEigenvalues 1 G = sortedReciprocalTransmission G := by
  have hlist : List.ofFn (genReciprocalDistEigenvalues 1 G) =
      List.ofFn (sortedReciprocalTransmission G) := by
    rw [genReciprocalDistEigenvalues_def, sortedReciprocalTransmission_def,
      ← (isHermitian_genReciprocalDistMatrix 1 G).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_reciprocalTransMatrix G).sort_roots_charpoly_eq_eigenvalues₀,
      genReciprocalDistMatrix_one]
  funext i; have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using hget

/-- The monic characteristic polynomial $\Phi_{RD_\alpha(G)}(\lambda) = \det(\lambda I - RD_\alpha)$
of `genReciprocalDistMatrix α G`. -/
@[nolint defsWithUnderscore]
noncomputable def genReciprocalDistCharpoly (α : ℝ) (G : SimpleGraph V) : ℝ[X] :=
  (genReciprocalDistMatrix α G).charpoly

theorem genReciprocalDistCharpoly_def (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistCharpoly α G = (genReciprocalDistMatrix α G).charpoly := by rfl
theorem monic_genReciprocalDistCharpoly (α : ℝ) (G : SimpleGraph V) :
    (genReciprocalDistCharpoly α G).Monic := Matrix.charpoly_monic _
theorem splits_genReciprocalDistCharpoly (α : ℝ) (G : SimpleGraph V) :
    (genReciprocalDistCharpoly α G).Splits :=
  (isHermitian_genReciprocalDistMatrix α G).splits_charpoly

/-- The real $RD_\alpha$-spectrum multiset $\sigma(RD_\alpha(G))$ of `G`. -/
@[nolint defsWithUnderscore]
noncomputable def genReciprocalDistSpectrum (α : ℝ) (G : SimpleGraph V) : Multiset ℝ :=
  (genReciprocalDistCharpoly α G).roots

theorem genReciprocalDistSpectrum_def (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistSpectrum α G = (genReciprocalDistCharpoly α G).roots := by rfl
theorem genReciprocalDistSpectrum_eq_map_eigenvalues (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistSpectrum α G =
      Multiset.map (genReciprocalDistEigenvalues α G) Finset.univ.val := by
  simpa [genReciprocalDistSpectrum_def, genReciprocalDistCharpoly_def,
    genReciprocalDistEigenvalues_def] using
      (isHermitian_genReciprocalDistMatrix α G).roots_charpoly_eq_eigenvalues₀

theorem sum_genReciprocalDistEigenvalues (α : ℝ) (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), genReciprocalDistEigenvalues α G i =
      2 * α * hararyIndex G := by
  have hsum : ∑ i : Fin (Fintype.card V), genReciprocalDistEigenvalues α G i =
      ∑ v : V, (isHermitian_genReciprocalDistMatrix α G).eigenvalues v := by
    let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    refine (Fintype.sum_equiv eqv _ _ fun i ↦ ?_)
    simp [Matrix.IsHermitian.eigenvalues, eqv, genReciprocalDistEigenvalues_def]
  have htr := (isHermitian_genReciprocalDistMatrix α G).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [hsum, ← htr, trace_genReciprocalDistMatrix]

/-- The *generalized reciprocal distance spectral radius* $\rho(RD_\alpha(G))$ of `G`. -/
@[nolint defsWithUnderscore]
noncomputable def genReciprocalDistSpectralRadius (α : ℝ) (G : SimpleGraph V) : ℝ :=
  (genReciprocalDistMatrix α G).realSpectralRadius
/-- The *reciprocal distance spectral radius* $\rho(RD(G))$ of `G`. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalDistSpectralRadius {W : Type*} [Fintype W] (G : SimpleGraph W) : ℝ :=
  (reciprocalDistMatrix G).realSpectralRadius
/-- The *reciprocal distance signless Laplacian spectral radius* $\rho(RQ(G))$ of `G`. -/
@[nolint defsWithUnderscore]
noncomputable def reciprocalSignlessLapSpectralRadius (G : SimpleGraph V) : ℝ :=
  (reciprocalSignlessLapMatrix G).realSpectralRadius

theorem genReciprocalDistSpectralRadius_def (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistSpectralRadius α G = (genReciprocalDistMatrix α G).realSpectralRadius := by rfl
theorem reciprocalDistSpectralRadius_def {W : Type*} [Fintype W] (G : SimpleGraph W) :
    reciprocalDistSpectralRadius G = (reciprocalDistMatrix G).realSpectralRadius := by rfl
theorem reciprocalSignlessLapSpectralRadius_def (G : SimpleGraph V) :
    reciprocalSignlessLapSpectralRadius G = (reciprocalSignlessLapMatrix G).realSpectralRadius := by
  rfl
@[simp] theorem genReciprocalDistSpectralRadius_zero (G : SimpleGraph V) :
    genReciprocalDistSpectralRadius 0 G = reciprocalDistSpectralRadius G := by
  rw [genReciprocalDistSpectralRadius_def, genReciprocalDistMatrix_zero,
    reciprocalDistSpectralRadius_def]
theorem genReciprocalDistSpectralRadius_nonneg (α : ℝ) (G : SimpleGraph V) :
    0 ≤ genReciprocalDistSpectralRadius α G :=
  (genReciprocalDistMatrix α G).realSpectralRadius_nonneg
@[simp] theorem genReciprocalDistSpectralRadius_isEmpty [IsEmpty V] (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistSpectralRadius α G = 0 :=
  (genReciprocalDistMatrix α G).realSpectralRadius_isEmpty

theorem genReciprocalDistSpectralRadius_subsingleton [Subsingleton V] (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistSpectralRadius α G = 0 := by
  rw [genReciprocalDistSpectralRadius_def, show genReciprocalDistMatrix α G = 0 by
    ext u v; rw [Subsingleton.elim v u, genReciprocalDistMatrix_apply_self,
      reciprocalTransmission_eq_zero_of_subsingleton G u, mul_zero, Matrix.zero_apply],
    Matrix.realSpectralRadius_zero]

theorem genReciprocalDistSpectralRadius_eq_maxEigenvalue [Nonempty V] {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (G : SimpleGraph V) :
    genReciprocalDistSpectralRadius α G =
      (isSymm_genReciprocalDistMatrix α G).maxEigenvalue :=
  (isSymm_genReciprocalDistMatrix α G).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    (genReciprocalDistMatrix_nonneg hα0 hα1 G)

theorem genReciprocalDistSpectralRadius_eq_eigenvalues_zero [Nonempty V] {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (G : SimpleGraph V) :
    genReciprocalDistSpectralRadius α G =
      genReciprocalDistEigenvalues α G ⟨0, Fintype.card_pos⟩ := by
  rw [genReciprocalDistSpectralRadius_eq_maxEigenvalue hα0 hα1,
    (isSymm_genReciprocalDistMatrix α G).maxEigenvalue_eq_eigenvalues₀_zero,
    genReciprocalDistEigenvalues_def]

theorem reciprocalDistSpectralRadius_eq_maxEigenvalue {W : Type*} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) :
    reciprocalDistSpectralRadius G = (isSymm_reciprocalDistMatrix G).maxEigenvalue :=
  (isSymm_reciprocalDistMatrix G).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    (reciprocalDistMatrix_nonneg G)

theorem reciprocalSignlessLapSpectralRadius_eq_maxEigenvalue [Nonempty V] (G : SimpleGraph V) :
    reciprocalSignlessLapSpectralRadius G =
      (isSymm_reciprocalSignlessLapMatrix G).maxEigenvalue :=
  (isSymm_reciprocalSignlessLapMatrix G).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    (reciprocalSignlessLapMatrix_nonneg G)

/-- At `α = 1 / 2`, `genReciprocalDistSpectralRadius (1 / 2) G = (1 / 2) * ρ(RQ(G))`. -/
theorem genReciprocalDistSpectralRadius_half (G : SimpleGraph V) :
    genReciprocalDistSpectralRadius (1 / 2) G =
      (1 / 2 : ℝ) * reciprocalSignlessLapSpectralRadius G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [reciprocalSignlessLapSpectralRadius_def]
  · refine le_antisymm ?_ ?_
    · obtain ⟨v, hv1, heig⟩ :=
        (isSymm_genReciprocalDistMatrix (1 / 2) G).exists_unit_eigenvector_maxEigenvalue
      rw [← genReciprocalDistSpectralRadius_eq_maxEigenvalue (by norm_num) (by norm_num)] at heig
      have hray := (isSymm_reciprocalSignlessLapMatrix G).dotProduct_mulVec_le_maxEigenvalue_mul v
      rw [← reciprocalSignlessLapSpectralRadius_eq_maxEigenvalue,
        ← two_smul_genReciprocalDistMatrix_half G, Matrix.smul_mulVec, heig, smul_smul,
        dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hray; linarith
    · obtain ⟨v, hv1, heig⟩ :=
        (isSymm_reciprocalSignlessLapMatrix G).exists_unit_eigenvector_maxEigenvalue
      rw [← reciprocalSignlessLapSpectralRadius_eq_maxEigenvalue] at heig
      have hray :=
        (isSymm_genReciprocalDistMatrix (1 / 2) G).dotProduct_mulVec_le_maxEigenvalue_mul v
      rw [← genReciprocalDistSpectralRadius_eq_maxEigenvalue (by norm_num) (by norm_num),
        genReciprocalDistMatrix_half, Matrix.smul_mulVec, heig, smul_smul, dotProduct_smul,
        smul_eq_mul, hv1, mul_one, mul_one] at hray; exact hray

theorem genReciprocalDistSpectralRadius_one [Nonempty V] (G : SimpleGraph V) :
    genReciprocalDistSpectralRadius 1 G = maxReciprocalTransmission G := by
  rw [genReciprocalDistSpectralRadius_eq_eigenvalues_zero zero_le_one le_rfl,
    genReciprocalDistEigenvalues_one, sortedReciprocalTransmission_zero_eq_max]

/-- Rayleigh upper bound for `0 ≤ α ≤ 1`: `x ⬝ᵥ (RD_α(G) *ᵥ x) ≤ ρ(RD_α(G)) * (x ⬝ᵥ x)`. -/
theorem dotProduct_genReciprocalDistMatrix_mulVec_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) ≤
      genReciprocalDistSpectralRadius α G * (x ⬝ᵥ x) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [genReciprocalDistSpectralRadius_eq_maxEigenvalue hα0 hα1]
    exact (isSymm_genReciprocalDistMatrix α G).dotProduct_mulVec_le_maxEigenvalue_mul x

theorem le_genReciprocalDistSpectralRadius_of_unit {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (G : SimpleGraph V) {x : V → ℝ} (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) ≤ genReciprocalDistSpectralRadius α G := by
  simpa only [hx, mul_one] using dotProduct_genReciprocalDistMatrix_mulVec_le hα0 hα1 G x

theorem mulVec_eq_genReciprocalDistSpectralRadius_smul_of_dotProduct [Nonempty V] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {G : SimpleGraph V} {x : V → ℝ}
    (hx : x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) =
      genReciprocalDistSpectralRadius α G * (x ⬝ᵥ x)) :
    genReciprocalDistMatrix α G *ᵥ x = genReciprocalDistSpectralRadius α G • x := by
  rw [genReciprocalDistSpectralRadius_eq_maxEigenvalue hα0 hα1] at hx ⊢
  exact (isSymm_genReciprocalDistMatrix α G).mulVec_eq_maxEigenvalue_smul_of_dotProduct hx

theorem sub_genReciprocalDistSpectralRadius_ge_dotProduct {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {G G' : SimpleGraph V} {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : genReciprocalDistMatrix α G *ᵥ x = genReciprocalDistSpectralRadius α G • x) :
    x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) - x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) ≤
      genReciprocalDistSpectralRadius α G' - genReciprocalDistSpectralRadius α G := by
  have hG : x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) = genReciprocalDistSpectralRadius α G := by
    rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  linarith [le_genReciprocalDistSpectralRadius_of_unit hα0 hα1 G' hx1]

theorem genReciprocalDistSpectralRadius_lt_of_dotProduct_sub_pos {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {G G' : SimpleGraph V} {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : genReciprocalDistMatrix α G *ᵥ x = genReciprocalDistSpectralRadius α G • x)
    (hpos : 0 < x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) -
      x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x)) :
    genReciprocalDistSpectralRadius α G < genReciprocalDistSpectralRadius α G' := by
  linarith [sub_genReciprocalDistSpectralRadius_ge_dotProduct hα0 hα1 (G' := G') hx1 heig]

/-- On a connected finite simple graph on `[Nontrivial V]` and `0 ≤ α < 1`,
`genReciprocalDistMatrix α G` is irreducible. -/
theorem Connected.isIrreducible_genReciprocalDistMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (genReciprocalDistMatrix α G).IsIrreducible := by
  refine ⟨genReciprocalDistMatrix_nonneg hα0 hα1.le G, fun u v ↦ ?_⟩
  let _ : Quiver V := (genReciprocalDistMatrix α G).toQuiver
  have hpos_ne : ∀ {a b : V}, a ≠ b → (0 : ℝ) < genReciprocalDistMatrix α G a b := fun hab ↦ by
    rw [genReciprocalDistMatrix_apply_ne α G hab]
    exact mul_pos (sub_pos.mpr hα1) (Connected.reciprocalDistMatrix_pos_of_ne hG hab)
  by_cases huv : u = v
  · subst huv; obtain ⟨w, hwu⟩ := exists_ne u
    refine ⟨(Quiver.Hom.toPath (PLift.up (hpos_ne hwu.symm))).comp
      (Quiver.Hom.toPath (PLift.up (hpos_ne hwu))), ?_⟩
    rw [@Quiver.Path.length_comp V (genReciprocalDistMatrix α G).toQuiver,
      @Quiver.Path.length_toPath V (genReciprocalDistMatrix α G).toQuiver,
      @Quiver.Path.length_toPath V (genReciprocalDistMatrix α G).toQuiver]; omega
  · refine ⟨Quiver.Hom.toPath (PLift.up (hpos_ne huv)), ?_⟩
    rw [@Quiver.Path.length_toPath V (genReciprocalDistMatrix α G).toQuiver]; exact Nat.one_pos

/-- **Perron–Frobenius existence and uniqueness** for `RD_α(G)` (`0 ≤ α < 1`): every connected
finite simple graph `G` admits a unique strictly positive unit eigenvector for
`genReciprocalDistSpectralRadius α G`. -/
theorem Connected.existsUnique_pos_unit_eigenvector_genReciprocalDistMatrix {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃! x : V → ℝ, (∀ v, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      genReciprocalDistMatrix α G *ᵥ x = genReciprocalDistSpectralRadius α G • x := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · let _ : Unique V := _root_.uniqueOfSubsingleton hG.nonempty.some
    refine ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, by simp [dotProduct], ?_⟩, ?_⟩
    · ext v; rw [genReciprocalDistSpectralRadius_subsingleton, zero_smul, Pi.zero_apply,
        Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun u _ ↦ by
        rw [Subsingleton.elim u v, genReciprocalDistMatrix_apply_self,
          reciprocalTransmission_eq_zero_of_subsingleton G v, mul_zero, zero_mul]
    · rintro y ⟨hy_pos, hy1, -⟩
      have hv₀ : y default * y default = 1 := by simpa [dotProduct] using hy1
      ext v; rw [Subsingleton.elim v default, show y default = 1 by nlinarith [hy_pos default]]
  · have hirr := Connected.isIrreducible_genReciprocalDistMatrix hG hα0 hα1
    obtain ⟨r, -, w, hw_pos, hAw⟩ := hirr.exists_mulVec_eq_smul
    have hr_eq : genReciprocalDistSpectralRadius α G = r :=
      Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
        (genReciprocalDistMatrix_nonneg hα0 hα1.le G) hw_pos hAw
    have hw_ne : w ≠ 0 := fun h0 ↦ (hw_pos hG.nonempty.some).ne' (congrFun h0 _)
    have hw_norm_pos : 0 < w ⬝ᵥ w := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
    let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
    let x : V → ℝ := s • w
    have hx_pos : ∀ v, 0 < x v := fun v ↦ mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hw_norm_pos))
      (hw_pos v)
    have hx1 : x ⬝ᵥ x = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        show s * s = (w ⬝ᵥ w)⁻¹ by simp only [s, ← mul_inv, Real.mul_self_sqrt hw_norm_pos.le],
        inv_mul_cancel₀ hw_norm_pos.ne']
    have hx_eig : genReciprocalDistMatrix α G *ᵥ x = genReciprocalDistSpectralRadius α G • x := by
      rw [Matrix.mulVec_smul, hAw, hr_eq, smul_comm]
    refine ⟨x, ⟨hx_pos, hx1, hx_eig⟩, fun y ⟨hy_pos, hy1, hy_eig⟩ ↦ ?_⟩
    have hy_ne : y ≠ 0 := fun h0 ↦ (hy_pos hG.nonempty.some).ne' (congrFun h0 _)
    obtain ⟨c, hc_pos, rfl⟩ := hirr.exists_pos_eq_smul_of_mulVec_eq_smul hx_pos hx_eig
      (fun v ↦ (hy_pos v).le) hy_ne hy_eig
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hx1,
      mul_one] at hy1
    rw [show c = 1 by nlinarith, one_smul]

theorem Connected.exists_pos_unit_eigenvector_genReciprocalDistMatrix {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ x : V → ℝ, (∀ v, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      genReciprocalDistMatrix α G *ᵥ x = genReciprocalDistSpectralRadius α G • x :=
  (Connected.existsUnique_pos_unit_eigenvector_genReciprocalDistMatrix hG hα0 hα1).exists

/-- The canonical strictly positive unit Perron eigenvector of `genReciprocalDistMatrix α G`
(`0 ≤ α < 1`) on a connected finite simple graph `G`. -/
@[nolint defsWithUnderscore]
noncomputable def Connected.genReciprocalDistPerronVec {G : SimpleGraph V} (hG : G.Connected)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) : V → ℝ :=
  Classical.choose (Connected.existsUnique_pos_unit_eigenvector_genReciprocalDistMatrix hG hα0 hα1)

theorem Connected.genReciprocalDistPerronVec_pos {G : SimpleGraph V} (hG : G.Connected)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (v : V) :
    0 < Connected.genReciprocalDistPerronVec hG hα0 hα1 v :=
  (Classical.choose_spec
    (Connected.existsUnique_pos_unit_eigenvector_genReciprocalDistMatrix hG hα0 hα1)).1.1 v

theorem Connected.genReciprocalDistPerronVec_dotProduct_self {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Connected.genReciprocalDistPerronVec hG hα0 hα1 ⬝ᵥ
      Connected.genReciprocalDistPerronVec hG hα0 hα1 = 1 :=
  (Classical.choose_spec
    (Connected.existsUnique_pos_unit_eigenvector_genReciprocalDistMatrix hG hα0 hα1)).1.2.1

theorem Connected.genReciprocalDistMatrix_mulVec_perronVec {G : SimpleGraph V} (hG : G.Connected)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistMatrix α G *ᵥ Connected.genReciprocalDistPerronVec hG hα0 hα1 =
      genReciprocalDistSpectralRadius α G • Connected.genReciprocalDistPerronVec hG hα0 hα1 :=
  (Classical.choose_spec
    (Connected.existsUnique_pos_unit_eigenvector_genReciprocalDistMatrix hG hα0 hα1)).1.2.2

theorem Connected.eq_genReciprocalDistPerronVec {G : SimpleGraph V} (hG : G.Connected)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {y : V → ℝ} (hy_pos : ∀ v, 0 < y v) (hy1 : y ⬝ᵥ y = 1)
    (heig : genReciprocalDistMatrix α G *ᵥ y = genReciprocalDistSpectralRadius α G • y) :
    y = Connected.genReciprocalDistPerronVec hG hα0 hα1 :=
  (Classical.choose_spec
    (Connected.existsUnique_pos_unit_eigenvector_genReciprocalDistMatrix hG hα0 hα1)).2 y
      ⟨hy_pos, hy1, heig⟩

theorem Iso.genReciprocalDistCharpoly_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    genReciprocalDistCharpoly α G = genReciprocalDistCharpoly α H := by
  rw [genReciprocalDistCharpoly_def, genReciprocalDistCharpoly_def,
    ← reindex_genReciprocalDistMatrix e α, Matrix.charpoly_reindex]
theorem Iso.genReciprocalDistSpectrum_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    genReciprocalDistSpectrum α G = genReciprocalDistSpectrum α H := by
  rw [genReciprocalDistSpectrum_def, genReciprocalDistSpectrum_def,
    Iso.genReciprocalDistCharpoly_eq e α]

theorem Iso.genReciprocalDistEigenvalues_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    genReciprocalDistEigenvalues α G =
      genReciprocalDistEigenvalues α H ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist : List.ofFn (genReciprocalDistEigenvalues α G) =
      List.ofFn (genReciprocalDistEigenvalues α H) := by
    rw [genReciprocalDistEigenvalues_def, genReciprocalDistEigenvalues_def,
      ← (isHermitian_genReciprocalDistMatrix α G).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_genReciprocalDistMatrix α H).sort_roots_charpoly_eq_eigenvalues₀,
      ← genReciprocalDistCharpoly_def, ← genReciprocalDistCharpoly_def,
      Iso.genReciprocalDistCharpoly_eq e α]
  funext i; have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (genReciprocalDistEigenvalues α H) (Fin.ext rfl))

private lemma isSymm_minEigenvalue_eq_last {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    {A : Matrix U U ℝ} (hS : A.IsSymm) :
    hS.minEigenvalue =
      (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues₀
        ⟨Fintype.card U - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hS
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card U))
  rw [Matrix.IsSymm.minEigenvalue_def, show
    @Matrix.IsHermitian.eigenvalues _ _ _ _ A (Classical.decEq U) hH =
      @Matrix.IsHermitian.eigenvalues _ _ _ _ A ‹DecidableEq U› hH by
      have hd : Classical.decEq U = ‹DecidableEq U› := Subsingleton.elim _ _; subst hd; rfl]
  refine IsLeast.csInf_eq ⟨⟨eqv ⟨Fintype.card U - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, ?_⟩, ?_⟩
  · simp [Matrix.IsHermitian.eigenvalues, eqv]
  · rintro _ ⟨j, rfl⟩
    exact hH.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt (eqv.symm j).isLt))

theorem Iso.genReciprocalDistSpectralRadius_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    genReciprocalDistSpectralRadius α G = genReciprocalDistSpectralRadius α H := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty; simp
  · have : Nonempty W := hV.map e
    let sG := isSymm_genReciprocalDistMatrix α G
    let sH := isSymm_genReciprocalDistMatrix α H
    rw [genReciprocalDistSpectralRadius_def, genReciprocalDistSpectralRadius_def,
      sG.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue,
      sH.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue]
    have hmax : sG.maxEigenvalue = sH.maxEigenvalue := by
      rw [sG.maxEigenvalue_eq_eigenvalues₀_zero, sH.maxEigenvalue_eq_eigenvalues₀_zero,
        ← genReciprocalDistEigenvalues_def, ← genReciprocalDistEigenvalues_def,
        Iso.genReciprocalDistEigenvalues_eq e α]; rfl
    have hmin : sG.minEigenvalue = sH.minEigenvalue := by
      rw [isSymm_minEigenvalue_eq_last sG, isSymm_minEigenvalue_eq_last sH,
        ← genReciprocalDistEigenvalues_def, ← genReciprocalDistEigenvalues_def,
        Iso.genReciprocalDistEigenvalues_eq e α]
      simp only [Function.comp_apply]
      exact congrArg (genReciprocalDistEigenvalues α H)
        (Fin.ext (by simp [Fintype.card_congr e.toEquiv]))
    rw [hmax, hmin]

theorem Connected.genReciprocalDistPerronVec_comp_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (e : G ≃g H)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (v : V) :
    Connected.genReciprocalDistPerronVec hH hα0 hα1 (e v) =
      Connected.genReciprocalDistPerronVec hG hα0 hα1 v := by
  let y : V → ℝ := fun u ↦ Connected.genReciprocalDistPerronVec hH hα0 hα1 (e u)
  have hy1 : y ⬝ᵥ y = 1 := by
    have hs := Fintype.sum_equiv e.toEquiv (fun u ↦ y u * y u)
      (fun w ↦ Connected.genReciprocalDistPerronVec hH hα0 hα1 w *
        Connected.genReciprocalDistPerronVec hH hα0 hα1 w) (fun _ ↦ rfl)
    exact hs.trans (Connected.genReciprocalDistPerronVec_dotProduct_self hH hα0 hα1)
  have hy_eig : genReciprocalDistMatrix α G *ᵥ y = genReciprocalDistSpectralRadius α G • y := by
    ext u
    have hrow := congrFun (Connected.genReciprocalDistMatrix_mulVec_perronVec hH hα0 hα1) (e u)
    rw [Pi.smul_apply, smul_eq_mul, ← Iso.genReciprocalDistSpectralRadius_eq e α] at hrow
    rw [Pi.smul_apply, smul_eq_mul]
    refine (Fintype.sum_equiv e.toEquiv _ _ fun a ↦ ?_).trans hrow
    have hm := congrFun (congrFun (reindex_genReciprocalDistMatrix e α) (e u)) (e a)
    rw [Matrix.reindex_apply, Matrix.submatrix_apply] at hm
    change genReciprocalDistMatrix α G (e.symm (e u)) (e.symm (e a)) =
      genReciprocalDistMatrix α H (e u) (e a) at hm
    rw [e.symm_apply_apply, e.symm_apply_apply] at hm
    change genReciprocalDistMatrix α G u a * y a =
      genReciprocalDistMatrix α H (e u) (e a) *
        Connected.genReciprocalDistPerronVec hH hα0 hα1 (e a)
    rw [hm]
  exact congrFun (Connected.eq_genReciprocalDistPerronVec hG hα0 hα1
    (fun u ↦ Connected.genReciprocalDistPerronVec_pos hH hα0 hα1 (e u)) hy1 hy_eig) v

theorem Connected.genReciprocalDistPerronVec_comp_aut {G : SimpleGraph V} (hG : G.Connected)
    (φ : G ≃g G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (v : V) :
    Connected.genReciprocalDistPerronVec hG hα0 hα1 (φ v) =
      Connected.genReciprocalDistPerronVec hG hα0 hα1 v :=
  Connected.genReciprocalDistPerronVec_comp_iso hG hG φ hα0 hα1 v

/-- The *generalized reciprocal distance energy* $E_{RD_\alpha}(G)$ of `G`. -/
@[nolint defsWithUnderscore]
noncomputable def genReciprocalDistEnergy (α : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ i : Fin (Fintype.card V),
    |genReciprocalDistEigenvalues α G i - 2 * α * hararyIndex G / (Fintype.card V : ℝ)|

theorem genReciprocalDistEnergy_def (α : ℝ) (G : SimpleGraph V) :
    genReciprocalDistEnergy α G =
      ∑ i : Fin (Fintype.card V),
        |genReciprocalDistEigenvalues α G i - 2 * α * hararyIndex G / (Fintype.card V : ℝ)| := by
  rfl
theorem genReciprocalDistEnergy_nonneg (α : ℝ) (G : SimpleGraph V) :
    0 ≤ genReciprocalDistEnergy α G := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
theorem genReciprocalDistEnergy_zero (G : SimpleGraph V) :
    genReciprocalDistEnergy 0 G =
      ∑ i : Fin (Fintype.card V), |genReciprocalDistEigenvalues 0 G i| := by
  simp [genReciprocalDistEnergy_def]
theorem genReciprocalDistEnergy_half (G : SimpleGraph V) :
    genReciprocalDistEnergy (1 / 2) G =
      ∑ i : Fin (Fintype.card V),
        |genReciprocalDistEigenvalues (1 / 2) G i - hararyIndex G / (Fintype.card V : ℝ)| := by
  rw [genReciprocalDistEnergy_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf

theorem Iso.genReciprocalDistEnergy_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    genReciprocalDistEnergy α G = genReciprocalDistEnergy α H := by
  rw [genReciprocalDistEnergy_def, genReciprocalDistEnergy_def, Iso.hararyIndex_eq e,
    Iso.genReciprocalDistEigenvalues_eq e α]
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun i ↦ by
    simp [Fintype.card_congr e.toEquiv]

end SpectrumAndPerronFrobenius

end Papers.arxiv_2204_03787
