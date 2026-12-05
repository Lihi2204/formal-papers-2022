module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2202_04103.NetworkDefs
public import Papers.arxiv_2202_04103.PostselectedInflationDefs
public import Papers.arxiv_2202_04103.CorrelatedSleeperDefs
public import Papers.arxiv_2202_04103.CorrelatedSleeperDetApprox
public import Papers.arxiv_2202_04103.CorrelatedSleeperOuterDefs

/-!
# Correlated Sleeper Problem: LP Relaxation, Weak Duality, and Exact Optimum `p* = 3/4`

Formalizes Section 7.4 and Appendix C.2 of `arXiv:2202.04103v1`: the discrete postselected
inflation linear program `sleeperInfPrimal` (together with its measurable formulation
`sleeperInfPrimalMeas`) upper-bounding `pStar` (`lem:app inf opt`), the dual linear program
`sleeperInfDual` and weak duality `pInfPrimal ≤ dInfDual` (`lem:app inf weak duality`), the
explicit optimal dual certificate `optimalDualZ` proved feasible algebraically via the triangle
inequality over `Fin 2 ↪ Fin 4`, and the exact optimal Correlated Sleeper value `p* = 3/4`
(`prop:aopt`), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_04103.primalObjPMF1`, `Papers.arxiv_2202_04103.primalObjPMF2`,
  `Papers.arxiv_2202_04103.primalObj`, `Papers.arxiv_2202_04103.primalConstraintPMF`:
  discrete objective and constraint tensors for the Correlated Sleeper LP.
- `Papers.arxiv_2202_04103.sleeperInfPrimalMeas`,
  `Papers.arxiv_2202_04103.sleeperInfPrimal`, `Papers.arxiv_2202_04103.pInfPrimal`,
  `Papers.arxiv_2202_04103.pStar_le_pInfPrimal`: primal LP and `lem:app inf opt`.
- `Papers.arxiv_2202_04103.sleeperInfDual`, `Papers.arxiv_2202_04103.dInfDual`,
  `Papers.arxiv_2202_04103.pInfPrimal_le_dInfDual`: dual LP and `lem:app inf weak duality`.
- `Papers.arxiv_2202_04103.optimalDualZ`, `Papers.arxiv_2202_04103.optimalDualZ_feasible`,
  `Papers.arxiv_2202_04103.pStar_eq_three_fourths`: dual certificate and `prop:aopt`.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
- : `primalObjPMF1`, `primalObjPMF2`, `primalObj`,
  `primalConstraintPMF`, `sleeperInfPrimalMeas`, `sleeperInfPrimal`, `pInfPrimal`.
- : `pStarDet_le_pInfPrimal`, `pStar_le_pInfPrimal`.
- : `sleeperInfDual`, `dInfDual`.
- : `primal_le_dual_of_mem`, `pInfPrimal_le_dInfDual`.
- : `optimalDualZ`, `optimalDualZ_feasible`,
  `pStar_eq_three_fourths`, `pStarDet_eq_three_fourths`, `pInfPrimal_eq_three_fourths`,
  `dInfDual_eq_three_fourths`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped BigOperators ENNReal NNReal Papers.arxiv_2202_04103
open MeasureTheory Set

section UniformHelpers

private lemma card_emb24_self : Fintype.card (Fin 2 ↪ Fin 4) = 12 := by
  simp [Fintype.card_embedding_eq]

private lemma card_fin4_emb24 : Fintype.card (Fin 4) * Fintype.card (Fin 2 ↪ Fin 4) = 48 := by
  simp [Fintype.card_embedding_eq]

private lemma card_emb24_fin4 : Fintype.card (Fin 2 ↪ Fin 4) * Fintype.card (Fin 4) = 48 := by
  simp [Fintype.card_embedding_eq]

private lemma card_emb24_emb24 :
    Fintype.card (Fin 2 ↪ Fin 4) * Fintype.card (Fin 2 ↪ Fin 4) = 144 := by
  simp [Fintype.card_embedding_eq]

private def uniformProdPMF {I J A : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (f : I → J → A) : PMF A :=
  (PMF.uniformFintype I).bind fun α ↦ (PMF.uniformFintype J).map fun β ↦ f α β

private lemma uniformProdPMF_apply {I J A : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] [DecidableEq A] (f : I → J → A) (a : A) :
    uniformProdPMF f a = ((Fintype.card I * Fintype.card J : ℕ) : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun p : I × J ↦ f p.1 p.2 = a).card : ℝ≥0∞) := by
  rw [uniformProdPMF, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply, PMF.map_apply, tsum_fintype]
  have hinner : ∀ α : I,
      (∑ β : J, @ite ℝ≥0∞ (a = f α β) (Classical.propDecidable _)
          (Fintype.card J : ℝ≥0∞)⁻¹ 0) =
        (Fintype.card J : ℝ≥0∞)⁻¹ * ∑ β : J, if f α β = a then (1 : ℝ≥0∞) else 0 := fun α ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases h : f α β = a <;> simp [h, mt Eq.symm]
  simp_rw [hinner, ← mul_assoc, ← Finset.mul_sum]
  have hI0 : (Fintype.card I : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hI0) (Or.inl (ENNReal.natCast_ne_top _)),
    ← Fintype.sum_prod_type', Finset.sum_boole]

private lemma toReal_uniformProdPMF_apply {I J A : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] [DecidableEq A] (f : I → J → A) (a : A) :
    (uniformProdPMF f a).toReal = ((Fintype.card I * Fintype.card J : ℕ) : ℝ)⁻¹ *
      ∑ α : I, ∑ β : J, if f α β = a then (1 : ℝ) else 0 := by
  rw [uniformProdPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Finset.card_filter, Nat.cast_sum, ← Fintype.sum_prod_type']
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma uniformProdPMF_map_eq {I₁ I₂ J₁ J₂ A B : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] [Fintype J₁] [Nonempty J₁] [Fintype J₂] [Nonempty J₂]
    [DecidableEq B] (f : I₁ → I₂ → A) (π : A → B) (g : J₁ → J₂ → B) (k : ℕ) (hk : k ≠ 0)
    (hcard : Fintype.card I₁ * Fintype.card I₂ = k * (Fintype.card J₁ * Fintype.card J₂))
    (hsum : ∀ c : B, (∑ α : I₁, ∑ β : I₂, if π (f α β) = c then (1 : ℝ≥0∞) else 0) =
      k • ∑ α : J₁, ∑ β : J₂, if g α β = c then (1 : ℝ≥0∞) else 0) :
    (uniformProdPMF f).map π = uniformProdPMF g := by
  ext c
  have hmap : (uniformProdPMF f).map π = uniformProdPMF (fun α β ↦ π (f α β)) := by
    simp only [uniformProdPMF, PMF.map_bind, PMF.map_comp]; rfl
  rw [hmap, uniformProdPMF_apply, uniformProdPMF_apply]
  simp_rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  rw [hsum c, nsmul_eq_mul, hcard, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hk)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, mul_right_comm ((k : ℝ≥0∞)⁻¹) _ (k : ℝ≥0∞),
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top _), one_mul]

private lemma toReal_bind_fintype {α β : Type*} [Fintype α] (Λ : PMF α) (K : α → PMF β)
    (b : β) :
    ((Λ.bind K) b).toReal = ∑ x : α, (Λ x).toReal * (K x b).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (Λ.apply_ne_top x) ((K x).apply_ne_top b)]
  refine Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul

end UniformHelpers

section PrimalLP

/-- First objective tensor for `M : BinaryMatrix4`: shared row
$\alpha \in \mathrm{Fin}\ 4$ and distinct columns $\beta_1 \ne \beta_2$. -/
def primalObjPMF1 (M : BinaryMatrix4) : PMF (Fin 2 × Fin 2) :=
  (PMF.uniformFintype (Fin 4)).bind fun α ↦
    (PMF.uniformFintype (Fin 2 ↪ Fin 4)).map fun β ↦ (M α (β 0), M α (β 1))

theorem primalObjPMF1_def (M : BinaryMatrix4) :
    primalObjPMF1 M = (PMF.uniformFintype (Fin 4)).bind fun α ↦
      (PMF.uniformFintype (Fin 2 ↪ Fin 4)).map fun β ↦ (M α (β 0), M α (β 1)) := by rfl

@[simp, grind =] theorem primalObjPMF1_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2) :
    primalObjPMF1 M a = (48 : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun p : Fin 4 × (Fin 2 ↪ Fin 4) ↦
        (M p.1 (p.2 0), M p.1 (p.2 1)) = a).card : ℝ≥0∞) := by
  rw [show primalObjPMF1 M = uniformProdPMF _ from rfl, uniformProdPMF_apply, card_fin4_emb24]
  rfl

theorem toReal_primalObjPMF1_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2) :
    (primalObjPMF1 M a).toReal = (48 : ℝ)⁻¹ * ∑ α : Fin 4, ∑ β : Fin 2 ↪ Fin 4,
      if (M α (β 0), M α (β 1)) = a then (1 : ℝ) else 0 := by
  rw [show primalObjPMF1 M = uniformProdPMF _ from rfl, toReal_uniformProdPMF_apply,
    card_fin4_emb24]
  norm_num

/-- Second objective tensor for `M : BinaryMatrix4`: distinct
rows $\alpha_1 \ne \alpha_2$ and shared column $\beta \in \mathrm{Fin}\ 4$. -/
def primalObjPMF2 (M : BinaryMatrix4) : PMF (Fin 2 × Fin 2) :=
  (PMF.uniformFintype (Fin 2 ↪ Fin 4)).bind fun α ↦
    (PMF.uniformFintype (Fin 4)).map fun β ↦ (M (α 0) β, M (α 1) β)

theorem primalObjPMF2_def (M : BinaryMatrix4) :
    primalObjPMF2 M = (PMF.uniformFintype (Fin 2 ↪ Fin 4)).bind fun α ↦
      (PMF.uniformFintype (Fin 4)).map fun β ↦ (M (α 0) β, M (α 1) β) := by rfl

@[simp, grind =] theorem primalObjPMF2_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2) :
    primalObjPMF2 M a = (48 : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun p : (Fin 2 ↪ Fin 4) × Fin 4 ↦
        (M (p.1 0) p.2, M (p.1 1) p.2) = a).card : ℝ≥0∞) := by
  rw [show primalObjPMF2 M = uniformProdPMF _ from rfl, uniformProdPMF_apply, card_emb24_fin4]
  rfl

theorem toReal_primalObjPMF2_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2) :
    (primalObjPMF2 M a).toReal = (48 : ℝ)⁻¹ * ∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 4,
      if (M (α 0) β, M (α 1) β) = a then (1 : ℝ) else 0 := by
  rw [show primalObjPMF2 M = uniformProdPMF _ from rfl, toReal_uniformProdPMF_apply,
    card_emb24_fin4]
  norm_num

/-- Primal objective value for `M : BinaryMatrix4`. -/
def primalObj (M : BinaryMatrix4) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin 2, ((primalObjPMF1 M (a, a)).toReal + (primalObjPMF2 M (a, a)).toReal)

theorem primalObj_def (M : BinaryMatrix4) :
    primalObj M = (1 / 2 : ℝ) *
      ∑ a : Fin 2, ((primalObjPMF1 M (a, a)).toReal + (primalObjPMF2 M (a, a)).toReal) := by rfl

@[simp, grind =] theorem primalObj_eq_sleeperScore (M : BinaryMatrix4) :
    primalObj M = sleeperScore (primalObjPMF1 M) (primalObjPMF2 M) := by
  rw [primalObj_def, sleeperScore_def]

theorem primalObj_nonneg (M : BinaryMatrix4) : 0 ≤ primalObj M := by
  rw [primalObj_eq_sleeperScore]; exact sleeperScore_nonneg _ _

theorem primalObj_le_one (M : BinaryMatrix4) : primalObj M ≤ 1 := by
  rw [primalObj_eq_sleeperScore]; exact sleeperScore_le_one _ _

/-- Explicit indicator-sum formula for `primalObj M`. -/
theorem primalObj_eq (M : BinaryMatrix4) :
    primalObj M = (1 / 96 : ℝ) *
      ((∑ α : Fin 4, ∑ β : Fin 2 ↪ Fin 4,
          if M α (β 0) = M α (β 1) then (1 : ℝ) else 0) +
        (∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 4,
          if M (α 0) β = M (α 1) β then (1 : ℝ) else 0)) := by
  have hdiag : ∀ x y : Fin 2,
      (∑ a : Fin 2, if (x, y) = (a, a) then (1 : ℝ) else 0) = if x = y then 1 else 0 :=
    fun x y ↦ by fin_cases x <;> fin_cases y <;> simp
  have hswap : ∀ {I J : Type} [Fintype I] [Fintype J] (u v : I → J → Fin 2),
      (∑ a : Fin 2, ∑ i : I, ∑ j : J, if (u i j, v i j) = (a, a) then (1 : ℝ) else 0) =
        ∑ i : I, ∑ j : J, if u i j = v i j then (1 : ℝ) else 0 := fun u v ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ hdiag _ _
  rw [primalObj_def, Finset.sum_add_distrib]
  simp_rw [toReal_primalObjPMF1_apply, toReal_primalObjPMF2_apply, ← Finset.mul_sum, hswap]
  ring

/-- Primal constraint tensor for `M : BinaryMatrix4`:
distinct rows $\alpha_1 \ne \alpha_2$ and distinct columns $\beta_1 \ne \beta_2$. -/
def primalConstraintPMF (M : BinaryMatrix4) : PMF (Fin 2 × Fin 2) :=
  (PMF.uniformFintype (Fin 2 ↪ Fin 4)).bind fun α ↦
    (PMF.uniformFintype (Fin 2 ↪ Fin 4)).map fun β ↦ (M (α 0) (β 0), M (α 1) (β 1))

theorem primalConstraintPMF_def (M : BinaryMatrix4) :
    primalConstraintPMF M = (PMF.uniformFintype (Fin 2 ↪ Fin 4)).bind fun α ↦
      (PMF.uniformFintype (Fin 2 ↪ Fin 4)).map fun β ↦ (M (α 0) (β 0), M (α 1) (β 1)) := by rfl

@[simp, grind =] theorem primalConstraintPMF_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2) :
    primalConstraintPMF M a = (144 : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun p : (Fin 2 ↪ Fin 4) × (Fin 2 ↪ Fin 4) ↦
        (M (p.1 0) (p.2 0), M (p.1 1) (p.2 1)) = a).card : ℝ≥0∞) := by
  rw [show primalConstraintPMF M = uniformProdPMF _ from rfl, uniformProdPMF_apply,
    card_emb24_emb24]
  rfl

theorem toReal_primalConstraintPMF_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2) :
    (primalConstraintPMF M a).toReal = (144 : ℝ)⁻¹ *
      ∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 2 ↪ Fin 4,
        if (M (α 0) (β 0), M (α 1) (β 1)) = a then (1 : ℝ) else 0 := by
  rw [show primalConstraintPMF M = uniformProdPMF _ from rfl, toReal_uniformProdPMF_apply,
    card_emb24_emb24]
  norm_num

/-- Measurable-source primal LP feasible values. -/
def sleeperInfPrimalMeas : Set ℝ :=
  {v | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
      (A : Fin 4 → Fin 4 → Ω → Fin 2) (_ : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a}),
      (∀ a, (∫⁻ ω, primalConstraintPMF (fun i j ↦ A i j ω) a ∂Λ) =
        PMF.uniformFintype (Fin 2 × Fin 2) a) ∧
      v = (1 / 2 : ℝ) * ∑ a : Fin 2,
        ((∫⁻ ω, primalObjPMF1 (fun i j ↦ A i j ω) (a, a) ∂Λ).toReal +
          (∫⁻ ω, primalObjPMF2 (fun i j ↦ A i j ω) (a, a) ∂Λ).toReal)}

theorem sleeperInfPrimalMeas_def :
    sleeperInfPrimalMeas =
      {v | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
          (A : Fin 4 → Fin 4 → Ω → Fin 2) (_ : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a}),
          (∀ a, (∫⁻ ω, primalConstraintPMF (fun i j ↦ A i j ω) a ∂Λ) =
            PMF.uniformFintype (Fin 2 × Fin 2) a) ∧
          v = (1 / 2 : ℝ) * ∑ a : Fin 2,
            ((∫⁻ ω, primalObjPMF1 (fun i j ↦ A i j ω) (a, a) ∂Λ).toReal +
              (∫⁻ ω, primalObjPMF2 (fun i j ↦ A i j ω) (a, a) ∂Λ).toReal)} := by rfl

@[simp, grind =] theorem mem_sleeperInfPrimalMeas_iff (v : ℝ) :
    v ∈ sleeperInfPrimalMeas ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
        (A : Fin 4 → Fin 4 → Ω → Fin 2) (_ : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a}),
        (∀ a, (∫⁻ ω, primalConstraintPMF (fun i j ↦ A i j ω) a ∂Λ) =
          PMF.uniformFintype (Fin 2 × Fin 2) a) ∧
        v = (1 / 2 : ℝ) * ∑ a : Fin 2,
          ((∫⁻ ω, primalObjPMF1 (fun i j ↦ A i j ω) (a, a) ∂Λ).toReal +
            (∫⁻ ω, primalObjPMF2 (fun i j ↦ A i j ω) (a, a) ∂Λ).toReal) := Iff.rfl

/-- Finite primal LP feasible values over `PMF BinaryMatrix4`. -/
def sleeperInfPrimal : Set ℝ :=
  {v | ∃ Λ : PMF BinaryMatrix4,
    Λ.bind primalConstraintPMF = PMF.uniformFintype (Fin 2 × Fin 2) ∧
    v = ∑ M : BinaryMatrix4, (Λ M).toReal * primalObj M}

theorem sleeperInfPrimal_def :
    sleeperInfPrimal =
      {v | ∃ Λ : PMF BinaryMatrix4,
        Λ.bind primalConstraintPMF = PMF.uniformFintype (Fin 2 × Fin 2) ∧
        v = ∑ M : BinaryMatrix4, (Λ M).toReal * primalObj M} := by rfl

@[simp, grind =] theorem mem_sleeperInfPrimal_iff (v : ℝ) :
    v ∈ sleeperInfPrimal ↔
      ∃ Λ : PMF BinaryMatrix4,
        Λ.bind primalConstraintPMF = PMF.uniformFintype (Fin 2 × Fin 2) ∧
        v = ∑ M : BinaryMatrix4, (Λ M).toReal * primalObj M := Iff.rfl

private lemma lintegral_comp_matrix_eq_bind' {Ω β : Type} [MeasurableSpace Ω] (Λ : Measure Ω)
    (Φ : Ω → BinaryMatrix4) (hΦ : ∀ M : BinaryMatrix4, MeasurableSet {ω | Φ ω = M})
    (Λ_fin : PMF BinaryMatrix4) (hΛ_fin : ∀ M, Λ_fin M = Λ {ω | Φ ω = M})
    (K : BinaryMatrix4 → PMF β) (a : β) : (∫⁻ ω, K (Φ ω) a ∂Λ) = (Λ_fin.bind K) a := by
  classical
  have hlin : (fun ω ↦ K (Φ ω) a) =
      fun ω ↦ ∑ M : BinaryMatrix4, ({ω' | Φ ω' = M}).indicator (fun _ ↦ K M a) ω := by
    ext ω; symm; rw [Finset.sum_eq_single (Φ ω)]
    · rw [Set.indicator_of_mem rfl]
    · intro M _ hne; rw [Set.indicator_of_notMem (fun (h : Φ ω = M) ↦ hne h.symm)]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hlin, lintegral_finsetSum' Finset.univ
    fun M _ ↦ (Measurable.indicator measurable_const (hΦ M)).aemeasurable,
    PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [lintegral_indicator (hΦ M), lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, hΛ_fin M, mul_comm]

private lemma sum_toReal_mul_primalObj_eq (Λ : PMF BinaryMatrix4) :
    ∑ M : BinaryMatrix4, (Λ M).toReal * primalObj M =
      (1 / 2 : ℝ) * ∑ a : Fin 2,
        (((Λ.bind primalObjPMF1) (a, a)).toReal + ((Λ.bind primalObjPMF2) (a, a)).toReal) := by
  simp_rw [toReal_bind_fintype, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [primalObj_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Equivalence between measurable and finite LP formulations of `sleeperInfPrimal`. -/
theorem sleeperInfPrimalMeas_eq : sleeperInfPrimalMeas = sleeperInfPrimal := by
  classical
  ext v; rw [mem_sleeperInfPrimalMeas_iff, mem_sleeperInfPrimal_iff]; constructor
  · rintro ⟨Ω, hΩ, Λ, hΛ, A, hA, hc, rfl⟩
    let Φ : Ω → BinaryMatrix4 := fun ω i j ↦ A i j ω
    have hΦ : ∀ M : BinaryMatrix4, MeasurableSet {ω | Φ ω = M} := fun M ↦ by
      rw [show {ω : Ω | Φ ω = M} = ⋂ i : Fin 4, ⋂ j : Fin 4, {ω | A i j ω = M i j} from by
        ext; simp [Φ, funext_iff]]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ hA i j (M i j)
    have hsum1 : ∑ M : BinaryMatrix4, Λ {ω | Φ ω = M} = 1 := by
      have hdisj : (↑(Finset.univ : Finset BinaryMatrix4) : Set BinaryMatrix4).PairwiseDisjoint
          (fun M ↦ {ω | Φ ω = M}) := fun _ _ _ _ hne ↦ by
        rw [Function.onFun, Set.disjoint_left]; intro _ m₁ m₂; exact hne (m₁.symm.trans m₂)
      rw [← measure_biUnion_finset hdisj (fun M _ ↦ hΦ M),
        show (⋃ M ∈ Finset.univ, {ω | Φ ω = M}) = Set.univ from by ext; simp, measure_univ]
    let Λ_fin : PMF BinaryMatrix4 := PMF.ofFintype (fun M ↦ Λ {ω | Φ ω = M}) hsum1
    have hbind : ∀ {β : Type} (K : BinaryMatrix4 → PMF β) (a : β),
        (∫⁻ ω, K (Φ ω) a ∂Λ) = (Λ_fin.bind K) a := fun K a ↦
      lintegral_comp_matrix_eq_bind' Λ Φ hΦ Λ_fin (fun _ ↦ rfl) K a
    refine ⟨Λ_fin, PMF.ext fun a ↦ (hbind primalConstraintPMF a).symm.trans (hc a), ?_⟩
    rw [sum_toReal_mul_primalObj_eq Λ_fin]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hbind primalObjPMF1 (a, a), hbind primalObjPMF2 (a, a)]
  · rintro ⟨Λ, hc, rfl⟩
    have htop : ∀ {β : Type} (K : BinaryMatrix4 → PMF β) (a : β),
        (∫⁻ M : BinaryMatrix4, K M a ∂Λ.toMeasure) = (Λ.bind K) a := fun K a ↦ by
      rw [PMF.bind_apply, tsum_fintype, MeasureTheory.lintegral_fintype]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton Λ M (MeasurableSet.singleton M), mul_comm]
    refine ⟨BinaryMatrix4, inferInstance, Λ.toMeasure, inferInstance, (fun i j M ↦ M i j),
      (fun i j a ↦ show MeasurableSet ((fun M : BinaryMatrix4 ↦ M i j) ⁻¹' {a}) from
        ((measurable_pi_apply j).comp (measurable_pi_apply i)) (MeasurableSet.singleton a)),
      fun a ↦ (htop primalConstraintPMF a).trans (congrArg (fun q ↦ q a) hc), ?_⟩
    rw [sum_toReal_mul_primalObj_eq Λ]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [htop primalObjPMF1 (a, a), htop primalObjPMF2 (a, a)]

/-- Primal linear program optimal value $\aprimal$. -/
def pInfPrimal : ℝ := sSup sleeperInfPrimal

theorem pInfPrimal_def : pInfPrimal = sSup sleeperInfPrimal := by rfl

/-- Every primal feasible value lies in `[0, 1]`, so `sleeperInfPrimal` is bounded above. -/
theorem bddAbove_sleeperInfPrimal : BddAbove sleeperInfPrimal := by
  refine ⟨1, ?_⟩
  rintro v ⟨Λ, _, rfl⟩
  calc ∑ M : BinaryMatrix4, (Λ M).toReal * primalObj M
      ≤ ∑ M : BinaryMatrix4, (Λ M).toReal * 1 :=
        Finset.sum_le_sum fun M _ ↦
          mul_le_mul_of_nonneg_left (primalObj_le_one M) ENNReal.toReal_nonneg
    _ = 1 := by
        simp_rw [mul_one, ← ENNReal.toReal_sum fun M _ ↦ Λ.apply_ne_top M,
          (tsum_fintype Λ).symm.trans Λ.tsum_coe, ENNReal.toReal_one]

section Marginalization

private def emb24Equiv : (Fin 2 ↪ Fin 4) ≃ {p : Fin 4 × Fin 4 // p.1 ≠ p.2} where
  toFun α := ⟨(α 0, α 1), fun h ↦ absurd (α.injective h) (by decide)⟩
  invFun p := ⟨![p.1.1, p.1.2], fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p.2, p.2.symm]⟩
  left_inv α := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma sum_emb24_eval_zero {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ α : Fin 2 ↪ Fin 4, f (α 0)) = 3 • ∑ a : Fin 4, f a := by
  rw [Fintype.sum_equiv emb24Equiv (fun α ↦ f (α 0)) (fun p ↦ f p.1.1) (fun _ ↦ rfl),
    ← Finset.sum_subtype (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2)
      (fun p ↦ by simp) (fun p ↦ f p.1),
    Finset.sum_filter, Fintype.sum_prod_type]
  have hrow : ∀ a : Fin 4, (∑ b : Fin 4, if a ≠ b then f a else 0) = 3 • f a := fun a ↦ by
    have hflt : (Finset.univ.filter fun b : Fin 4 ↦ a ≠ b) = Finset.univ.erase a := by
      ext b; simp [ne_comm]
    rw [← Finset.sum_filter, hflt, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
  simp_rw [hrow, Finset.smul_sum]

private lemma sum_emb24_eval_one {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ β : Fin 2 ↪ Fin 4, f (β 1)) = 3 • ∑ b : Fin 4, f b := by
  let e : (Fin 2 ↪ Fin 4) ≃ (Fin 2 ↪ Fin 4) :=
    ⟨fun β ↦ (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans β,
     fun β ↦ (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans β,
     fun β ↦ by ext i; simp, fun β ↦ by ext i; simp⟩
  rw [Fintype.sum_equiv e (fun β ↦ f (β 1)) (fun α ↦ f (α 0)) fun β ↦ by simp [e]]
  exact sum_emb24_eval_zero f

private def emb44Proj (γ : Fin 4 ↪ Fin 4) : Fin 2 ↪ Fin 4 :=
  ⟨![γ 0, γ 1], fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (γ.injective h) (by decide)⟩

private lemma emb44_tail_ne (γ : Fin 4 ↪ Fin 4) (i j : Fin 2) :
    γ ⟨i.1 + 2, by omega⟩ ≠ γ ⟨j.1, by omega⟩ := by
  fin_cases i <;> fin_cases j <;> intro h <;> exact absurd (γ.injective h) (by decide)

private lemma vec4_injective {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> dsimp at h <;> simp_all [Ne.symm]

private def emb44FiberEquiv (δ : Fin 2 ↪ Fin 4) :
    {γ : Fin 4 ↪ Fin 4 // emb44Proj γ = δ} ≃
      (Fin 2 ↪ {x : Fin 4 // x ≠ δ 0 ∧ x ≠ δ 1}) where
  toFun γ :=
    ⟨fun i ↦ ⟨γ.1 ⟨i.1 + 2, by omega⟩,
        fun h ↦ emb44_tail_ne γ.1 i 0 (h.trans (congrArg (fun f ↦ f 0) γ.2).symm),
        fun h ↦ emb44_tail_ne γ.1 i 1 (h.trans (congrArg (fun f ↦ f 1) γ.2).symm)⟩,
      fun i j h ↦ by
        have hij := congrArg Fin.val (γ.1.injective (congrArg Subtype.val h))
        exact Fin.ext (by dsimp at hij; omega)⟩
  invFun η :=
    ⟨⟨![δ 0, δ 1, (η 0).1, (η 1).1], vec4_injective
      (fun h ↦ absurd (δ.injective h) (by decide))
      (η 0).2.1.symm (η 1).2.1.symm (η 0).2.2.symm (η 1).2.2.symm
      (fun h ↦ absurd (η.injective (Subtype.ext h)) (by decide))⟩,
     by ext i; fin_cases i <;> rfl⟩
  left_inv γ := by
    apply Subtype.ext; ext i; fin_cases i
    · exact congrArg (fun f ↦ (f 0).1) γ.2.symm
    · exact congrArg (fun f ↦ (f 1).1) γ.2.symm
    · rfl
    · rfl
  right_inv η := by ext i; fin_cases i <;> rfl

private lemma card_emb44_fiber (δ : Fin 2 ↪ Fin 4) :
    Fintype.card {γ : Fin 4 ↪ Fin 4 // emb44Proj γ = δ} = 2 := by
  rw [Fintype.card_congr (emb44FiberEquiv δ), Fintype.card_embedding_eq, Fintype.card_fin]
  have hsub : Fintype.card {x : Fin 4 // x ≠ δ 0 ∧ x ≠ δ 1} = 2 := by
    have hflt : (Finset.univ.filter fun x : Fin 4 ↦ x ≠ δ 0 ∧ x ≠ δ 1) =
        (Finset.univ.erase (δ 0)).erase (δ 1) := by ext x; simp [and_comm]
    have hmem : δ 1 ∈ Finset.univ.erase (δ 0) :=
      Finset.mem_erase.mpr ⟨fun h ↦ absurd (δ.injective h) (by decide), Finset.mem_univ _⟩
    rw [Fintype.card_subtype, hflt, Finset.card_erase_of_mem hmem,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [hsub]; decide

private lemma sum_emb44_eval_zero_one {M : Type*} [AddCommMonoid M] (g : Fin 4 → Fin 4 → M) :
    (∑ γ : Fin 4 ↪ Fin 4, g (γ 0) (γ 1)) = 2 • ∑ δ : Fin 2 ↪ Fin 4, g (δ 0) (δ 1) := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin 4 ↪ Fin 4)) emb44Proj, Finset.smul_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  calc ∑ γ ∈ Finset.univ.filter (fun γ : Fin 4 ↪ Fin 4 ↦ emb44Proj γ = δ), g (γ 0) (γ 1)
      = ∑ _ ∈ Finset.univ.filter (fun γ : Fin 4 ↪ Fin 4 ↦ emb44Proj γ = δ), g (δ 0) (δ 1) :=
        Finset.sum_congr rfl fun γ hγ ↦ by
          have h01 := congrArg (fun f : Fin 2 ↪ Fin 4 ↦ (f 0, f 1)) (Finset.mem_filter.mp hγ).2
          obtain ⟨h0, h1⟩ := Prod.mk.inj h01
          change g (emb44Proj γ 0) (emb44Proj γ 1) = g (δ 0) (δ 1); rw [h0, h1]
    _ = 2 • g (δ 0) (δ 1) := by
        rw [Finset.sum_const, ← Fintype.card_subtype, card_emb44_fiber δ]

private lemma scInfPMF1_map_fst (M : BinaryMatrix4) :
    (scInfPMF1 M).map (fun x ↦ (x.1, x.2.1)) = primalObjPMF1 M := by
  classical
  rw [scInfPMF1_def, primalObjPMF1_def]
  refine uniformProdPMF_map_eq _ _ _ 6 (by norm_num) (by simp [Fintype.card_embedding_eq])
    fun c ↦ ?_
  simp_rw [fun α : Fin 2 ↪ Fin 4 ↦ sum_emb44_eval_zero_one
    (fun b₀ b₁ ↦ if (M (α 0) b₀, M (α 0) b₁) = c then (1 : ℝ≥0∞) else 0)]
  rw [sum_emb24_eval_zero (fun a₀ ↦ 2 • ∑ δ : Fin 2 ↪ Fin 4,
    if (M a₀ (δ 0), M a₀ (δ 1)) = c then (1 : ℝ≥0∞) else 0), ← Finset.smul_sum, smul_smul]
  norm_num

private lemma scInfPMF2_map_fst (M : BinaryMatrix4) :
    (scInfPMF2 M).map (fun x ↦ (x.1, x.2.1)) = primalObjPMF2 M := by
  classical
  rw [scInfPMF2_def, primalObjPMF2_def]
  refine uniformProdPMF_map_eq _ _ _ 6 (by norm_num) (by simp [Fintype.card_embedding_eq])
    fun c ↦ ?_
  simp_rw [fun α : Fin 4 ↪ Fin 4 ↦ sum_emb24_eval_zero
    (fun b ↦ if (M (α 0) b, M (α 1) b) = c then (1 : ℝ≥0∞) else 0)]
  rw [sum_emb44_eval_zero_one (fun a₀ a₁ ↦ 3 • ∑ b : Fin 4,
    if (M a₀ b, M a₁ b) = c then (1 : ℝ≥0∞) else 0), ← Finset.smul_sum, smul_smul]
  norm_num

private lemma scInfPMF3_map_fst (M : BinaryMatrix4) :
    (scInfPMF3 M).map (fun x ↦ (x.1, x.2.1)) = primalConstraintPMF M := by
  classical
  rw [scInfPMF3_def, primalConstraintPMF_def]
  refine uniformProdPMF_map_eq _ _ _ 4 (by norm_num) (by simp [Fintype.card_embedding_eq])
    fun c ↦ ?_
  simp_rw [fun α : Fin 4 ↪ Fin 4 ↦ sum_emb44_eval_zero_one
    (fun b₀ b₁ ↦ if (M (α 0) b₀, M (α 1) b₁) = c then (1 : ℝ≥0∞) else 0)]
  rw [sum_emb44_eval_zero_one (fun a₀ a₁ ↦ 2 • ∑ δ : Fin 2 ↪ Fin 4,
    if (M a₀ (δ 0), M a₁ (δ 1)) = c then (1 : ℝ≥0∞) else 0), ← Finset.smul_sum, smul_smul]
  norm_num

private lemma targetInf1_map_fst (p₁ : PMF (Fin 2 × Fin 2)) :
    (targetInf1 p₁).map (fun x ↦ (x.1, x.2.1)) = p₁ := by
  rw [targetInf1_def, PMF.map_comp]; exact InformationTheory.map_fst_prod p₁ p₁

private lemma targetInf2_map_fst (p₂ : PMF (Fin 2 × Fin 2)) :
    (targetInf2 p₂).map (fun x ↦ (x.1, x.2.1)) = p₂ := by
  rw [targetInf2_def, PMF.map_comp]; exact InformationTheory.map_fst_prod p₂ p₂

private lemma targetInf3_map_fst :
    targetInf3.map (fun x ↦ (x.1, x.2.1)) = PMF.uniformFintype (Fin 2 × Fin 2) := by
  classical
  ext ⟨c₁, c₂⟩
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin]
  simp only [targetInf3_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases c₁ <;> fin_cases c₂ <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Prod.mk.injEq, and_true, and_false,
      zero_ne_one, one_ne_zero, ↓reduceIte, add_zero, zero_add] <;>
    · rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
      norm_num

end Marginalization

/-- Every deterministic feasible pair `p ∈ sleeperDetFeasible` maps to a primal LP feasible value
equal to `sleeperScore p.1 p.2`. -/
theorem mem_sleeperInfPrimal_of_mem_sleeperDetFeasible
    {p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)} (hp : p ∈ sleeperDetFeasible) :
    sleeperScore p.1 p.2 ∈ sleeperInfPrimal := by
  obtain ⟨Λ, h1, h2, h3, _⟩ :=
    (mem_sleeperInfOuterSet_iff_LP p).mp (sleeperDetFeasible_subset_sleeperInfOuterSet hp)
  let π : Fin 2 × Fin 2 × Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun x ↦ (x.1, x.2.1)
  have hb1 : Λ.bind primalObjPMF1 = p.1 := by
    simpa [π, PMF.map_bind, scInfPMF1_map_fst, targetInf1_map_fst] using congrArg (PMF.map π) h1
  have hb2 : Λ.bind primalObjPMF2 = p.2 := by
    simpa [π, PMF.map_bind, scInfPMF2_map_fst, targetInf2_map_fst] using congrArg (PMF.map π) h2
  have hb3 : Λ.bind primalConstraintPMF = PMF.uniformFintype (Fin 2 × Fin 2) := by
    simpa [π, PMF.map_bind, scInfPMF3_map_fst, targetInf3_map_fst] using congrArg (PMF.map π) h3
  refine ⟨Λ, hb3, ?_⟩
  rw [sum_toReal_mul_primalObj_eq, hb1, hb2, sleeperScore_def]

/-- Non-vacuity witness: `3 / 4 ∈ sleeperInfPrimal` via `exampleSleeperStrategy`. -/
theorem example_mem_sleeperInfPrimal : (3 / 4 : ℝ) ∈ sleeperInfPrimal := by
  rw [← sleeperScore_example]
  exact mem_sleeperInfPrimal_of_mem_sleeperDetFeasible exampleSleeperPair_mem_detFeasible

theorem sleeperInfPrimal_nonempty : sleeperInfPrimal.Nonempty :=
  ⟨3 / 4, example_mem_sleeperInfPrimal⟩

/-- Deterministic optimum is at most the primal LP value: `pStarDet ≤ pInfPrimal`. -/
theorem pStarDet_le_pInfPrimal : pStarDet ≤ pInfPrimal := by
  rw [pStarDet_def, pInfPrimal_def]
  refine csSup_le ⟨_, ⟨_, exampleSleeperPair_mem_detFeasible, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact le_csSup bddAbove_sleeperInfPrimal (mem_sleeperInfPrimal_of_mem_sleeperDetFeasible hp)

/-- **Lemma `lem:app inf opt`**: the stochastic optimal Correlated Sleeper value is at most the
primal LP value (`pStar ≤ pInfPrimal`). -/
theorem pStar_le_pInfPrimal : pStar ≤ pInfPrimal := by
  rw [pStar_eq_pStarDet]; exact pStarDet_le_pInfPrimal

end PrimalLP

section DualLP

/-- Dual linear program feasible values. -/
def sleeperInfDual : Set ℝ :=
  {v | ∃ z : Fin 2 × Fin 2 → ℝ,
    (∀ M : BinaryMatrix4,
      primalObj M ≤ ∑ ab : Fin 2 × Fin 2, z ab * (primalConstraintPMF M ab).toReal) ∧
    v = (1 / 4 : ℝ) * ∑ ab : Fin 2 × Fin 2, z ab}

theorem sleeperInfDual_def :
    sleeperInfDual =
      {v | ∃ z : Fin 2 × Fin 2 → ℝ,
        (∀ M : BinaryMatrix4,
          primalObj M ≤ ∑ ab : Fin 2 × Fin 2, z ab * (primalConstraintPMF M ab).toReal) ∧
        v = (1 / 4 : ℝ) * ∑ ab : Fin 2 × Fin 2, z ab} := by rfl

@[simp, grind =] theorem mem_sleeperInfDual_iff (v : ℝ) :
    v ∈ sleeperInfDual ↔
      ∃ z : Fin 2 × Fin 2 → ℝ,
        (∀ M : BinaryMatrix4,
          primalObj M ≤ ∑ ab : Fin 2 × Fin 2, z ab * (primalConstraintPMF M ab).toReal) ∧
        v = (1 / 4 : ℝ) * ∑ ab : Fin 2 × Fin 2, z ab := Iff.rfl

/-- Dual linear program optimal value $\adual$. -/
def dInfDual : ℝ := sInf sleeperInfDual

theorem dInfDual_def : dInfDual = sInf sleeperInfDual := by rfl

/-- Pointwise weak duality between any primal feasible value and any dual feasible value. -/
theorem primal_le_dual_of_mem {v w : ℝ} (hv : v ∈ sleeperInfPrimal) (hw : w ∈ sleeperInfDual) :
    v ≤ w := by
  rcases hv with ⟨Λ, hΛ, rfl⟩
  rcases hw with ⟨z, hz, rfl⟩
  calc ∑ M : BinaryMatrix4, (Λ M).toReal * primalObj M
      ≤ ∑ M : BinaryMatrix4, (Λ M).toReal *
          ∑ ab : Fin 2 × Fin 2, z ab * (primalConstraintPMF M ab).toReal :=
        Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left (hz M) ENNReal.toReal_nonneg
    _ = ∑ ab : Fin 2 × Fin 2, z ab *
          ∑ M : BinaryMatrix4, (Λ M).toReal * (primalConstraintPMF M ab).toReal := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ab _ ↦ Finset.sum_congr rfl fun M _ ↦ by ring
    _ = ∑ ab : Fin 2 × Fin 2, z ab * ((Λ.bind primalConstraintPMF) ab).toReal := by
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        rw [toReal_bind_fintype Λ primalConstraintPMF ab]
    _ = ∑ ab : Fin 2 × Fin 2, z ab * (PMF.uniformFintype (Fin 2 × Fin 2) ab).toReal := by
        rw [hΛ]
    _ = (1 / 4 : ℝ) * ∑ ab : Fin 2 × Fin 2, z ab := by
        have hu : ∀ ab : Fin 2 × Fin 2,
            (PMF.uniformFintype (Fin 2 × Fin 2) ab).toReal = 1 / 4 := fun ab ↦ by
          rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin]; norm_num
        simp_rw [hu, ← Finset.sum_mul]; ring

/-- Every dual feasible value is at least `3 / 4`, so `sleeperInfDual` is bounded below. -/
theorem bddBelow_sleeperInfDual : BddBelow sleeperInfDual :=
  ⟨3 / 4, fun _ hw ↦ primal_le_dual_of_mem example_mem_sleeperInfPrimal hw⟩

/-- Non-vacuity check: `1 ∈ sleeperInfDual` via the constant dual multiplier `z ≡ 1`. -/
theorem one_mem_sleeperInfDual : (1 : ℝ) ∈ sleeperInfDual := by
  refine ⟨fun _ ↦ 1, fun M ↦ ?_, by norm_num⟩
  have hsum : ∑ ab : Fin 2 × Fin 2, (1 : ℝ) * (primalConstraintPMF M ab).toReal = 1 := by
    simp_rw [one_mul, ← ENNReal.toReal_sum fun ab _ ↦ (primalConstraintPMF M).apply_ne_top ab,
      (tsum_fintype (primalConstraintPMF M)).symm.trans (primalConstraintPMF M).tsum_coe,
      ENNReal.toReal_one]
  rw [hsum]; exact primalObj_le_one M

theorem sleeperInfDual_nonempty : sleeperInfDual.Nonempty :=
  ⟨1, one_mem_sleeperInfDual⟩

/-- **Lemma `lem:app inf weak duality`**: weak duality `pInfPrimal ≤ dInfDual`. -/
theorem pInfPrimal_le_dInfDual : pInfPrimal ≤ dInfDual := by
  rw [pInfPrimal_def, dInfDual_def]
  exact le_csInf sleeperInfDual_nonempty fun w hw ↦
    csSup_le sleeperInfPrimal_nonempty fun v hv ↦ primal_le_dual_of_mem hv hw

end DualLP

section OptimalSolution

/-- Optimal dual certificate: `z(a, b) = 1` on the diagonal and
`1 / 2` off the diagonal. -/
def optimalDualZ (ab : Fin 2 × Fin 2) : ℝ :=
  if ab.1 = ab.2 then 1 else 1 / 2

theorem optimalDualZ_def :
    optimalDualZ = fun ab : Fin 2 × Fin 2 ↦ if ab.1 = ab.2 then 1 else 1 / 2 := by rfl

@[simp, grind =] theorem optimalDualZ_apply (ab : Fin 2 × Fin 2) :
    optimalDualZ ab = if ab.1 = ab.2 then 1 else 1 / 2 := by rfl

private def neInd (a b : Fin 2) : ℝ := if a = b then 0 else 1

private lemma neInd_triangle (x y z : Fin 2) : neInd x z ≤ neInd x y + neInd y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [neInd]

private lemma optimalDualZ_eq_neInd (x y : Fin 2) :
    optimalDualZ (x, y) = 1 - (1 / 2 : ℝ) * neInd x y := by
  by_cases h : x = y <;> simp [optimalDualZ_apply, neInd, h]; norm_num

private lemma one_sub_neInd (x y : Fin 2) :
    (if x = y then (1 : ℝ) else 0) = 1 - neInd x y := by
  by_cases h : x = y <;> simp [neInd, h]

private lemma sum_optimalDualZ_mul_constraint (M : BinaryMatrix4) :
    ∑ ab : Fin 2 × Fin 2, optimalDualZ ab * (primalConstraintPMF M ab).toReal =
      1 - (288 : ℝ)⁻¹ * ∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 2 ↪ Fin 4,
        neInd (M (α 0) (β 0)) (M (α 1) (β 1)) := by
  simp_rw [toReal_primalConstraintPMF_apply, ← mul_assoc, mul_comm (optimalDualZ _) (144 : ℝ)⁻¹,
    mul_assoc]
  rw [← Finset.mul_sum]
  have hswap : (∑ ab : Fin 2 × Fin 2, optimalDualZ ab * ∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 2 ↪ Fin 4,
      if (M (α 0) (β 0), M (α 1) (β 1)) = ab then (1 : ℝ) else 0) =
      ∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 2 ↪ Fin 4,
        optimalDualZ (M (α 0) (β 0), M (α 1) (β 1)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hswap]
  simp_rw [optimalDualZ_eq_neInd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    card_emb24_self, nsmul_eq_mul, ← Finset.mul_sum]
  ring

private lemma primalObj_eq_neInd (M : BinaryMatrix4) :
    primalObj M = 1 - (96 : ℝ)⁻¹ *
        ∑ α : Fin 4, ∑ β : Fin 2 ↪ Fin 4, neInd (M α (β 0)) (M α (β 1)) -
      (96 : ℝ)⁻¹ * ∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 4, neInd (M (α 0) β) (M (α 1) β) := by
  rw [primalObj_eq]
  simp_rw [one_sub_neInd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    card_emb24_self, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Dual feasibility of `optimalDualZ`, proved algebraically for
all $2^{16}$ matrices `M : BinaryMatrix4` via the triangle inequality over `Fin 2 ↪ Fin 4`. -/
theorem optimalDualZ_feasible (M : BinaryMatrix4) :
    primalObj M ≤ ∑ ab : Fin 2 × Fin 2, optimalDualZ ab * (primalConstraintPMF M ab).toReal := by
  have hdiff : (288 : ℝ) *
      ((∑ ab : Fin 2 × Fin 2, optimalDualZ ab * (primalConstraintPMF M ab).toReal) -
        primalObj M) =
      ∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 2 ↪ Fin 4,
        (neInd (M (α 0) (β 0)) (M (α 0) (β 1)) +
          neInd (M (α 0) (β 1)) (M (α 1) (β 1)) -
          neInd (M (α 0) (β 0)) (M (α 1) (β 1))) := by
    have hA : 3 * (∑ α₀ : Fin 4, ∑ β : Fin 2 ↪ Fin 4, neInd (M α₀ (β 0)) (M α₀ (β 1))) =
        ∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 2 ↪ Fin 4, neInd (M (α 0) (β 0)) (M (α 0) (β 1)) := by
      simpa [nsmul_eq_mul] using
        (sum_emb24_eval_zero (fun α₀ ↦ ∑ β : Fin 2 ↪ Fin 4, neInd (M α₀ (β 0)) (M α₀ (β 1)))).symm
    have hB : 3 * (∑ α : Fin 2 ↪ Fin 4, ∑ β₁ : Fin 4, neInd (M (α 0) β₁) (M (α 1) β₁)) =
        ∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 2 ↪ Fin 4, neInd (M (α 0) (β 1)) (M (α 1) (β 1)) := by
      rw [Finset.sum_comm]
      have hsub := sum_emb24_eval_one
        (fun β₁ ↦ ∑ α : Fin 2 ↪ Fin 4, neInd (M (α 0) β₁) (M (α 1) β₁))
      rw [nsmul_eq_mul, Finset.sum_comm] at hsub; exact hsub.symm
    rw [sum_optimalDualZ_mul_constraint, primalObj_eq_neInd]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; rw [← hA, ← hB]; ring
  suffices hnonneg : 0 ≤ ∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 2 ↪ Fin 4,
      (neInd (M (α 0) (β 0)) (M (α 0) (β 1)) + neInd (M (α 0) (β 1)) (M (α 1) (β 1)) -
        neInd (M (α 0) (β 0)) (M (α 1) (β 1))) by linarith
  exact Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (neInd_triangle _ _ _)

/-- The optimal dual certificate gives dual objective value `3 / 4 ∈ sleeperInfDual`. -/
theorem three_fourths_mem_sleeperInfDual : (3 / 4 : ℝ) ∈ sleeperInfDual := by
  refine ⟨optimalDualZ, optimalDualZ_feasible, ?_⟩
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [optimalDualZ_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  norm_num

/-- Upper bound `dInfDual ≤ 3 / 4`. -/
theorem dInfDual_le_three_fourths : dInfDual ≤ 3 / 4 := by
  rw [dInfDual_def]
  exact csInf_le bddBelow_sleeperInfDual three_fourths_mem_sleeperInfDual

/-- **Proposition `prop:aopt`**: the optimal Correlated Sleeper value is $p^* = 3/4$. -/
theorem pStar_eq_three_fourths : pStar = 3 / 4 :=
  le_antisymm
    (pStar_le_pInfPrimal.trans (pInfPrimal_le_dInfDual.trans dInfDual_le_three_fourths))
    three_fourths_le_pStar

/-- Exact deterministic optimal value `pStarDet = 3 / 4`. -/
theorem pStarDet_eq_three_fourths : pStarDet = 3 / 4 := by
  rw [← pStar_eq_pStarDet]; exact pStar_eq_three_fourths

/-- Exact primal LP optimal value `pInfPrimal = 3 / 4`. -/
theorem pInfPrimal_eq_three_fourths : pInfPrimal = 3 / 4 :=
  le_antisymm (pInfPrimal_le_dInfDual.trans dInfDual_le_three_fourths)
    (three_fourths_le_pStar.trans pStar_le_pInfPrimal)

/-- Exact dual LP optimal value `dInfDual = 3 / 4`. -/
theorem dInfDual_eq_three_fourths : dInfDual = 3 / 4 :=
  le_antisymm dInfDual_le_three_fourths
    ((three_fourths_le_pStar.trans pStar_le_pInfPrimal).trans pInfPrimal_le_dInfDual)

end OptimalSolution

end Papers.arxiv_2202_04103
