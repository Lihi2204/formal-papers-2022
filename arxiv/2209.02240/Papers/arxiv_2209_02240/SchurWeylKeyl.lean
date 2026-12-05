/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.SchurWeylYoung
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Idempotent
import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

/-!
# Slater Highest-Weight Vector and Keyl POVM Identity `A_μ = P_μ`

This module constructs the explicit unit highest-weight Slater-determinant vector `|v_μ⟩`, proves
its highest-weight Cholesky identity `Tr(|v_μ⟩⟨v_μ| (Rᴴ R)^{⊗ n}) = ∏_r (‖R_{r,r}‖²)^{μ_r}` for
upper-triangular `R`, and establishes Keyl's resolution identity `A_μ = P_μ` via Haar averaging
on `Matrix.unitaryGroup (Fin d) ℂ`.

## Main definitions

* `Papers.arxiv_2209_02240.slaterVec` and `Papers.arxiv_2209_02240.slaterProj`: unit
  highest-weight Slater-determinant vector `|v_μ⟩` and rank-1 projector `|v_μ⟩⟨v_μ|`.
* `Papers.arxiv_2209_02240.keylDensity` and `Papers.arxiv_2209_02240.keylOp`: Keyl POVM
  density `K_μ(U)` and Haar-averaged operator `A_μ = ∫ K_μ(U) dU`.

## Main results

* `Papers.arxiv_2209_02240.youngProj_mulVec_slaterVec`: `P_μ |v_μ⟩ = |v_μ⟩`.
* `Papers.arxiv_2209_02240.trace_slaterProj_mul_tensorPowerState_conjTranspose_mul`:
  exact upper-triangular Cholesky quadratic form.
* `Papers.arxiv_2209_02240.keylOp_eq_youngProj`: `A_μ = P_μ`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum TauCeti MeasureTheory
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate TensorProduct

public section

/-! ### Explicit Slater-determinant highest-weight unit vector `slaterVec` -/

section SlaterVector

/-- Column subgroup of `Equiv.Perm (Fin n)` obtained by transporting
`TauCeti.YoungTableau.colSubgroup` of the row-superstandard tableau of shape `μ` across
`finCongr (YoungDiagram.card_ofPartition μ)`. -/
noncomputable def shapeColSubgroup {n : ℕ} (μ : n.Partition) : Subgroup (Equiv.Perm (Fin n)) :=
  let D := YoungDiagram.ofPartition μ
  let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
  (TauCeti.YoungTableau.colSubgroup t).map
    (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom.toMonoidHom

/-- Finite set of elements of `shapeColSubgroup μ`. -/
noncomputable def shapeColSubgroupFinset {n : ℕ} (μ : n.Partition) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact (shapeColSubgroup μ : Set (Equiv.Perm (Fin n))).toFinset

/-- Membership characterization for `shapeColSubgroupFinset`. -/
@[simp] theorem mem_shapeColSubgroupFinset {n : ℕ} (μ : n.Partition) (q : Equiv.Perm (Fin n)) :
    q ∈ shapeColSubgroupFinset μ ↔ q ∈ shapeColSubgroup μ := by
  classical
  simp [shapeColSubgroupFinset]

/-- Membership characterization for `shapeColSubgroup`. -/
theorem mem_shapeColSubgroup_iff {n : ℕ} (μ : n.Partition) (q : Equiv.Perm (Fin n)) :
    q ∈ shapeColSubgroup μ ↔
      ∃ p ∈ TauCeti.YoungTableau.colSubgroup
        (TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau,
        (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom p = q := by
  rfl

/-- Auxiliary row filling `Fin n → Fin d` of the row-superstandard tableau of shape `μ`. -/
noncomputable def shapeRowFilling {n d : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    Fin n → Fin d :=
  let D := YoungDiagram.ofPartition μ
  let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
  let hcol : D.colLen 0 ≤ d := by rwa [YoungDiagram.colLen_zero_ofPartition]
  fun i => TauCeti.YoungTableau.rowFilling t hcol
    ((finCongr (YoungDiagram.card_ofPartition μ)).symm i)

/-- Value of `shapeRowFilling` equals the tableau row index. -/
theorem shapeRowFilling_val {n d : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ d) (i : Fin n) :
    (shapeRowFilling μ hμ i).1 = TauCeti.YoungTableau.rowIndex
      (TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau
      ((finCongr (YoungDiagram.card_ofPartition μ)).symm i) :=
  TauCeti.YoungTableau.val_rowFilling _ _ _

/-- Unnormalized Slater-determinant vector `w_μ = ∑_{q ∈ C(t)} sgn(q) |rowFilling ∘ q⁻¹⟩`
in `(Fin n → Fin d) → ℂ`. -/
noncomputable def rawSlaterVec (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    (Fin n → Fin d) → ℂ :=
  fun x => ∑ q ∈ shapeColSubgroupFinset μ,
    (Equiv.Perm.sign q : ℂ) *
      if x = fun i => shapeRowFilling μ hμ (q.symm i) then 1 else 0

/-- Entry formula for `rawSlaterVec`. -/
theorem rawSlaterVec_apply (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d)
    (x : Fin n → Fin d) :
    rawSlaterVec n d μ hμ x = ∑ q ∈ shapeColSubgroupFinset μ,
      (Equiv.Perm.sign q : ℂ) *
        if x = fun i => shapeRowFilling μ hμ (q.symm i) then 1 else 0 := by rfl

/-- The map `q ↦ shapeRowFilling μ hμ ∘ q⁻¹` is injective on `shapeColSubgroup μ`. -/
private theorem shapeRowFilling_comp_injective {n d : ℕ} (μ : n.Partition)
    (hμ : μ.parts.card ≤ d) :
    Set.InjOn (fun q : Equiv.Perm (Fin n) => fun i => shapeRowFilling μ hμ (q.symm i))
      (shapeColSubgroup μ : Set (Equiv.Perm (Fin n))) := by
  let D := YoungDiagram.ofPartition μ
  let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
  let e := finCongr (YoungDiagram.card_ofPartition μ)
  let hcol : D.colLen 0 ≤ d := by rwa [YoungDiagram.colLen_zero_ofPartition]
  intro q₁ hq₁ q₂ hq₂ heq
  rcases hq₁ with ⟨p₁, hp₁, rfl⟩
  rcases hq₂ with ⟨p₂, hp₂, rfl⟩
  congr 1
  have hp_app : ∀ (p : Equiv.Perm (Fin D.card)) (x : Fin D.card),
      e.symm ((e.permCongrHom p).symm (e x)) = p.symm x := by
    intro p x
    have h1 : (e.permCongrHom p).symm (e x) = e (p.symm x) := by
      rw [Equiv.symm_apply_eq]
      change e x = e.permCongr p (e (p.symm x))
      simp [Equiv.permCongr_apply]
    rw [h1, e.symm_apply_apply]
  have hinv_all : p₁.symm = p₂.symm := by
    refine Equiv.ext fun b => ?_
    have hb := congrFun heq (e b)
    have hrowb : TauCeti.YoungTableau.rowIndex t (p₁.symm b) =
        TauCeti.YoungTableau.rowIndex t (p₂.symm b) := by
      have hval := congrArg Fin.val hb
      dsimp only [shapeRowFilling, MulEquiv.coe_toMonoidHom] at hval
      rw [TauCeti.YoungTableau.val_rowFilling, TauCeti.YoungTableau.val_rowFilling] at hval
      change t.rowIndex (e.symm ((e.permCongrHom p₁).symm (e b))) =
        t.rowIndex (e.symm ((e.permCongrHom p₂).symm (e b))) at hval
      rwa [hp_app p₁ b, hp_app p₂ b] at hval
    have hc1 := (TauCeti.YoungTableau.mem_colSubgroup.mp (Subgroup.inv_mem _ hp₁)) b
    have hc2 := (TauCeti.YoungTableau.mem_colSubgroup.mp (Subgroup.inv_mem _ hp₂)) b
    exact TauCeti.YoungTableau.rowIndex_colIndex_injective t (Prod.ext hrowb (hc1.trans hc2.symm))
  exact inv_injective hinv_all

/-- Squared Euclidean norm of `rawSlaterVec` equals `|shapeColSubgroupFinset μ|`. -/
theorem rawSlaterVec_norm_sq (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    ∑ x : Fin n → Fin d,
      star (rawSlaterVec n d μ hμ x) * rawSlaterVec n d μ hμ x =
      ((shapeColSubgroupFinset μ).card : ℂ) := by
  let S := shapeColSubgroupFinset μ
  let φ : Equiv.Perm (Fin n) → (Fin n → Fin d) := fun q i => shapeRowFilling μ hμ (q.symm i)
  have hinj : Set.InjOn φ (S : Set (Equiv.Perm (Fin n))) := by
    intro q₁ hq₁ q₂ hq₂ h
    exact shapeRowFilling_comp_injective μ hμ
      ((mem_shapeColSubgroupFinset μ q₁).mp hq₁) ((mem_shapeColSubgroupFinset μ q₂).mp hq₂) h
  have hval : ∀ q ∈ S, rawSlaterVec n d μ hμ (φ q) = (Equiv.Perm.sign q : ℂ) := by
    intro q hq
    simp only [rawSlaterVec]
    rw [Finset.sum_eq_single q]
    · simp [φ]
    · intro q' hq' hne
      have hne' : φ q ≠ φ q' := fun h => hne (hinj hq' hq h.symm)
      simp [φ, hne']
    · intro hnot; exact absurd hq hnot
  have hzero : ∀ x, x ∉ S.image φ → rawSlaterVec n d μ hμ x = 0 := by
    intro x hx
    simp only [rawSlaterVec]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hne : x ≠ φ q := fun h => hx (Finset.mem_image.mpr ⟨q, hq, h.symm⟩)
    simp [φ, hne]
  rw [← Finset.sum_subset (Finset.subset_univ (S.image φ))
    (fun x _ hx => by simp [hzero x hx])]
  rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
  have h1 : ∀ q ∈ S, star (rawSlaterVec n d μ hμ (φ q)) * rawSlaterVec n d μ hμ (φ q) = 1 := by
    intro q hq
    rw [hval q hq]
    rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Normalized unit Slater-determinant highest-weight vector `|v_μ⟩ ∈ (ℂ^d)^{⊗ n}`. -/
noncomputable def slaterVec (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    (Fin n → Fin d) → ℂ :=
  ((Real.sqrt ((shapeColSubgroupFinset μ).card : ℝ) : ℂ)⁻¹) •
    rawSlaterVec n d μ hμ

/-- `slaterVec` is the normalized scalar multiple of `rawSlaterVec`. -/
theorem slaterVec_eq_smul_rawSlaterVec (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    slaterVec n d μ hμ =
      ((Real.sqrt ((shapeColSubgroupFinset μ).card : ℝ) : ℂ)⁻¹) • rawSlaterVec n d μ hμ := by rfl

/-- Rank-1 orthogonal projection `|v_μ⟩⟨v_μ|` onto the Slater-determinant vector. -/
noncomputable def slaterProj (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun x y => slaterVec n d μ hμ x * star (slaterVec n d μ hμ y)

/-- Entry formula for `slaterProj`. -/
theorem slaterProj_apply (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d)
    (x y : Fin n → Fin d) :
    slaterProj n d μ hμ x y = slaterVec n d μ hμ x * star (slaterVec n d μ hμ y) := by rfl

/-- `slaterVec` is a unit vector: `∑ x, conj (v_μ x) * v_μ x = 1`. -/
theorem slaterVec_norm_sq (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    ∑ x : Fin n → Fin d, star (slaterVec n d μ hμ x) * slaterVec n d μ hμ x = 1 := by
  have hpos_nat : 0 < (shapeColSubgroupFinset μ).card :=
    Finset.card_pos.mpr ⟨1, (mem_shapeColSubgroupFinset μ 1).mpr (Subgroup.one_mem _)⟩
  have hpos : (0 : ℝ) < ((shapeColSubgroupFinset μ).card : ℝ) :=
    Nat.cast_pos.mpr hpos_nat
  have hsc : star ((Real.sqrt ((shapeColSubgroupFinset μ).card : ℝ) : ℂ)⁻¹) =
      (Real.sqrt ((shapeColSubgroupFinset μ).card : ℝ) : ℂ)⁻¹ := by
    simp
  have hfac : ∀ x,
      star (slaterVec n d μ hμ x) * slaterVec n d μ hμ x =
        (((Real.sqrt ((shapeColSubgroupFinset μ).card : ℝ) : ℂ) ^ 2)⁻¹) *
          (star (rawSlaterVec n d μ hμ x) * rawSlaterVec n d μ hμ x) := by
    intro x
    simp only [slaterVec, Pi.smul_apply, smul_eq_mul, star_mul', hsc]
    ring
  simp_rw [hfac]
  rw [← Finset.mul_sum, rawSlaterVec_norm_sq]
  have hsq : (Real.sqrt ((shapeColSubgroupFinset μ).card : ℝ) : ℂ) ^ 2 =
      ((shapeColSubgroupFinset μ).card : ℂ) := by
    exact_mod_cast Real.sq_sqrt hpos.le
  rw [hsq, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos_nat.ne')]

/-- `slaterProj` is positive semidefinite and has trace `1`. -/
theorem isDensityMatrix_slaterProj (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    IsDensityMatrix (slaterProj n d μ hμ) := by
  refine ⟨?_, ?_⟩
  · have heq : slaterProj n d μ hμ =
        (Matrix.of fun (_ : Unit) (y : Fin n → Fin d) => star (slaterVec n d μ hμ y))ᴴ *
          (Matrix.of fun (_ : Unit) (y : Fin n → Fin d) => star (slaterVec n d μ hμ y)) := by
      ext x y; simp [slaterProj, Matrix.mul_apply, conjTranspose_apply]
    rw [heq]
    exact posSemidef_conjTranspose_mul_self _
  · simp only [Matrix.trace, Matrix.diag_apply, slaterProj, of_apply]
    have hcomm : ∑ x, slaterVec n d μ hμ x * star (slaterVec n d μ hμ x) =
        ∑ x, star (slaterVec n d μ hμ x) * slaterVec n d μ hμ x :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, slaterVec_norm_sq]

/-- `slaterProj` is Hermitian. -/
theorem isHermitian_slaterProj (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    (slaterProj n d μ hμ).IsHermitian :=
  (isDensityMatrix_slaterProj n d μ hμ).posSemidef.isHermitian

/-- Quadratic form of `slaterProj`: `Tr(|v_μ⟩⟨v_μ| * M) = ∑ x, star (v_μ x) * (M *ᵥ v_μ) x`. -/
theorem trace_slaterProj_mul (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d)
    (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    (slaterProj n d μ hμ * M).trace =
      ∑ x, star (slaterVec n d μ hμ x) * (M *ᵥ slaterVec n d μ hμ) x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, slaterProj, of_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- `youngProj n d μ *ᵥ rawSlaterVec n d μ hμ = rawSlaterVec n d μ hμ`. -/
theorem youngProj_mulVec_rawSlaterVec (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    youngProj n d μ *ᵥ rawSlaterVec n d μ hμ = rawSlaterVec n d μ hμ := by
  classical
  let D := YoungDiagram.ofPartition μ
  let hcard : D.card = n := YoungDiagram.card_ofPartition μ
  let e : Fin D.card ≃ Fin n := finCongr hcard
  let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
  let hcol : D.colLen 0 ≤ d := by rwa [YoungDiagram.colLen_zero_ofPartition]
  let cμ : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) := μ.youngSymmetrizer ℂ
  -- Step 1: youngCentralIdemp μ * cμ = cμ in ℂ[S_n]
  have hec : youngCentralIdemp μ * cμ = cμ := by
    let I : Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) := Ideal.span {cμ}
    let eqS := μ.spanYoungSymmetrizerEquivSpechtModuleℂ
    let gI : I := TauCeti.spanSingletonGenerator cμ
    have hact : ∀ r : MonoidAlgebra ℂ (Equiv.Perm (Fin n)),
        eqS (r • gI) = Representation.asAlgebraHom (TauCeti.spechtModuleℂ μ).ρ r (eqS gI) := by
      intro r
      rw [Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ_apply_smul_generator,
        Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ_apply_generator]
    have h1 := hact (youngCentralIdemp μ)
    rw [asAlgebraHom_youngCentralIdemp_spechtModuleℂ] at h1
    simp only [↓reduceIte, one_smul, LinearMap.id_apply] at h1
    have h2 : youngCentralIdemp μ • gI = gI := eqS.injective h1
    have hval := congrArg Subtype.val h2
    simpa [gI, TauCeti.coe_spanSingletonGenerator, smul_eq_mul] using hval
  -- Step 2: apply antipode (anti-homomorphism) and centrality of youngCentralIdemp μ
  have hant : youngCentralIdemp μ * HopfAlgebra.antipode ℂ cμ = HopfAlgebra.antipode ℂ cμ := by
    have h1 := congrArg (HopfAlgebra.antipode ℂ) hec
    rw [HopfAlgebra.antipode_mul_antidistrib, antipode_youngCentralIdemp] at h1
    have hcomm : ∀ a : MonoidAlgebra ℂ (Equiv.Perm (Fin n)),
        a * youngCentralIdemp μ = youngCentralIdemp μ * a := by
      intro a
      refine MonoidAlgebra.induction_linear a (by simp)
        (fun x y hx hy => by simp [add_mul, mul_add, hx, hy]) (fun σ r => ?_)
      have hsc : MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : ℂ) := by
        ext τ; simp [MonoidAlgebra.coeff_single]
      rw [hsc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        (youngCentralIdemp_commute_single μ σ).symm]
    exact (hcomm (HopfAlgebra.antipode ℂ cμ)).symm.trans h1
  -- Step 3: evaluate permTensorActionAlgHom on tensorPowerBasis (shapeRowFilling μ hμ)
  let B := TauCeti.tensorPowerBasis ℂ d n
  let v0 : ⨂[ℂ]^n (Fin d → ℂ) := B (shapeRowFilling μ hμ)
  -- Identify HopfAlgebra.antipode ℂ cμ with (colAntisym_n * rowSym_n)
  let rowS := (TauCeti.YoungTableau.rowSubgroup t).map e.permCongrHom.toMonoidHom
  let rowSym : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) :=
    ∑ p ∈ (rowS : Set (Equiv.Perm (Fin n))).toFinset, MonoidAlgebra.single p 1
  let colAntisym : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) :=
    ∑ q ∈ shapeColSubgroupFinset μ,
      (Equiv.Perm.sign q : ℂ) • MonoidAlgebra.single q 1
  have hant_eq : HopfAlgebra.antipode ℂ cμ = colAntisym * rowSym := by
    have hcμ_eq : cμ = rowSym * colAntisym := by
      have hdef : cμ = MonoidAlgebra.domCongr ℂ ℂ e.permCongrHom
          (TauCeti.YoungTableau.youngSymmetrizerOver ℂ t) :=
        Nat.Partition.youngSymmetrizer_def μ ℂ
      rw [hdef, TauCeti.YoungTableau.youngSymmetrizerOver_def,
        TauCeti.YoungTableau.youngSymmetrizer_def, map_mul, map_mul]
      have hrow_eq : MonoidAlgebra.domCongr ℂ ℂ e.permCongrHom
          (MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ ℂ)
            (TauCeti.YoungTableau.rowSymmetrizer (R := ℚ) t)) = rowSym := by
        ext σ
        rw [MonoidAlgebra.coeff_domCongr, MonoidAlgebra.coeff_mapAlgHom]
        have hcoeff := TauCeti.YoungTableau.rowSymmetrizer_coeff (R := ℚ) t
          (e.permCongrHom.symm σ)
        rw [hcoeff]
        have hmem : e.permCongrHom.symm σ ∈ TauCeti.YoungTableau.rowSubgroup t ↔ σ ∈ rowS := by
          simp only [rowS, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
          constructor
          · intro h
            exact ⟨e.permCongrHom.symm σ, h, MulEquiv.apply_symm_apply e.permCongrHom σ⟩
          · rintro ⟨p, hp, rfl⟩
            rwa [MulEquiv.symm_apply_apply e.permCongrHom p]
        have hcs_row : rowSym.coeff σ = ∑ p ∈ (rowS : Set (Equiv.Perm (Fin n))).toFinset,
            (MonoidAlgebra.single p (1 : ℂ)).coeff σ := by
          dsimp only [rowSym]
          induction (rowS : Set (Equiv.Perm (Fin n))).toFinset using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add,
                Finsupp.add_apply, ih]
        rw [hcs_row]
        by_cases hσ : σ ∈ rowS
        · simp only [hmem.mpr hσ, ↓reduceIte, map_one, MonoidAlgebra.coeff_single]
          rw [Finset.sum_eq_single σ]
          · simp
          · intro p _ hp; simp [hp]
          · intro hn; exact absurd (Set.mem_toFinset.mpr hσ) hn
        · simp only [show ¬(e.permCongrHom.symm σ ∈ TauCeti.YoungTableau.rowSubgroup t) from
            fun h => hσ (hmem.mp h), ↓reduceIte, map_zero, MonoidAlgebra.coeff_single]
          exact (Finset.sum_eq_zero fun p hp => by
            simp [show p ≠ σ from fun heq => hσ (heq ▸ Set.mem_toFinset.mp hp)]).symm
      have hcol_eq : MonoidAlgebra.domCongr ℂ ℂ e.permCongrHom
          (MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ ℂ)
            (TauCeti.YoungTableau.columnAntisymmetrizer (R := ℚ) t)) = colAntisym := by
        ext σ
        rw [MonoidAlgebra.coeff_domCongr, MonoidAlgebra.coeff_mapAlgHom]
        rw [TauCeti.YoungTableau.columnAntisymmetrizer_coeff (R := ℚ) t (e.permCongrHom.symm σ)]
        have hmem : e.permCongrHom.symm σ ∈ TauCeti.YoungTableau.colSubgroup t ↔
            σ ∈ shapeColSubgroup μ := by
          simp only [shapeColSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
          exact ⟨fun h => ⟨e.permCongrHom.symm σ, h, MulEquiv.apply_symm_apply _ σ⟩,
            fun ⟨p, hp, h⟩ => by subst h; rwa [MulEquiv.symm_apply_apply e.permCongrHom p]⟩
        rw [show Equiv.Perm.sign (e.permCongrHom.symm σ) = Equiv.Perm.sign σ by simp]
        have hcs : colAntisym.coeff σ = ∑ q ∈ shapeColSubgroupFinset μ,
            ((Equiv.Perm.sign q : ℂ) • MonoidAlgebra.single q (1 : ℂ)).coeff σ := by
          dsimp only [colAntisym]
          induction shapeColSubgroupFinset μ using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add,
                Finsupp.add_apply, ih]
        rw [hcs]
        by_cases hσ : σ ∈ shapeColSubgroup μ
        · simp only [hmem.mpr hσ, ↓reduceIte, map_intCast, MonoidAlgebra.coeff_smul,
            MonoidAlgebra.coeff_single]
          rw [Finset.sum_eq_single σ]
          · simp
          · intro p _ hp; simp [hp]
          · intro hn; exact absurd ((mem_shapeColSubgroupFinset μ σ).mpr hσ) hn
        · simp only [show ¬(e.permCongrHom.symm σ ∈ TauCeti.YoungTableau.colSubgroup t) from
            fun h => hσ (hmem.mp h), ↓reduceIte, map_zero, MonoidAlgebra.coeff_smul,
            MonoidAlgebra.coeff_single]
          exact (Finset.sum_eq_zero fun p hp => by
            simp [show p ≠
              σ from fun heq => hσ (heq ▸ (mem_shapeColSubgroupFinset μ p).mp hp)]).symm
      rw [hrow_eq, hcol_eq]
    rw [hcμ_eq, HopfAlgebra.antipode_mul_antidistrib]
    have hrow_ant : HopfAlgebra.antipode ℂ rowSym = rowSym := by
      simp only [rowSym, map_sum]
      refine Finset.sum_bij (fun p _ => p⁻¹) (fun p hp => by
          rw [Set.mem_toFinset] at hp ⊢; exact Subgroup.inv_mem rowS hp)
        (fun a _ b _ h => inv_injective h)
        (fun p hp => ⟨p⁻¹, by rw [Set.mem_toFinset] at hp ⊢; exact Subgroup.inv_mem rowS hp,
          inv_inv p⟩)
        (fun p _ => by simp [MonoidAlgebra.antipode_single])
    have hcol_ant : HopfAlgebra.antipode ℂ colAntisym = colAntisym := by
      simp only [colAntisym, map_sum, map_smul]
      refine Finset.sum_bij (fun q _ => q⁻¹) (fun q hq => by
          rw [mem_shapeColSubgroupFinset] at hq ⊢; exact Subgroup.inv_mem (shapeColSubgroup μ) hq)
        (fun a _ b _ h => inv_injective h)
        (fun q hq => ⟨q⁻¹, by
          rw [mem_shapeColSubgroupFinset] at hq ⊢; exact Subgroup.inv_mem (shapeColSubgroup μ) hq,
          inv_inv q⟩)
        (fun q _ => by
          simp [MonoidAlgebra.antipode_single, Equiv.Perm.sign_inv])
    rw [hrow_ant, hcol_ant]
  -- Evaluate rowSym on v0: fixes shapeRowFilling!
  have hrow_v0 : TauCeti.permTensorActionAlgHom ℂ d n rowSym v0 =
      (((rowS : Set (Equiv.Perm (Fin n))).toFinset.card : ℕ) : ℂ) • v0 := by
    simp only [rowSym, map_sum, LinearMap.sum_apply, TauCeti.permTensorActionAlgHom_def,
      Representation.asAlgebraHom_single_one]
    have hfix : ∀ p ∈ (rowS : Set (Equiv.Perm (Fin n))).toFinset,
        TauCeti.permTensorAction ℂ d n p v0 = v0 := by
      intro p hp
      rw [TauCeti.permTensorAction_tensorPowerBasis]
      congr 1
      funext i
      rcases Set.mem_toFinset.mp hp with ⟨p', hp', rfl⟩
      have hri := (TauCeti.YoungTableau.mem_rowSubgroup.mp (Subgroup.inv_mem _ hp')) (e.symm i)
      apply Fin.ext
      dsimp only [shapeRowFilling, MulEquiv.coe_toMonoidHom]
      rw [TauCeti.YoungTableau.val_rowFilling, TauCeti.YoungTableau.val_rowFilling]
      have harg : e.symm ((e.permCongrHom p').symm i) = p'.symm (e.symm i) := by
        have h1 : (e.permCongrHom p').symm i = e (p'.symm (e.symm i)) := by
          rw [Equiv.symm_apply_eq]
          change i = e.permCongr p' (e (p'.symm (e.symm i)))
          simp [Equiv.permCongr_apply]
        rw [h1, e.symm_apply_apply]
      change t.rowIndex (e.symm ((e.permCongrHom p').symm i)) = t.rowIndex (e.symm i)
      rwa [harg]
    rw [Finset.sum_congr rfl hfix, Finset.sum_const, nsmul_eq_mul]
    simp [Nat.cast_smul_eq_nsmul]
  -- Evaluate colAntisym on v0: its B.repr is rawSlaterVec!
  have hcol_v0 : B.repr (TauCeti.permTensorActionAlgHom ℂ d n colAntisym v0) =
      Finsupp.equivFunOnFinite.symm (rawSlaterVec n d μ hμ) := by
    ext x
    simp only [colAntisym, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      TauCeti.permTensorActionAlgHom_def, Representation.asAlgebraHom_single_one,
      Finsupp.equivFunOnFinite_symm_apply_apply, rawSlaterVec]
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, show v0 = B (shapeRowFilling μ hμ) from rfl,
      TauCeti.permTensorAction_tensorPowerBasis, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : x = fun i => shapeRowFilling μ hμ (q.symm i)
    · simp [h]
    · have h' : (fun i => shapeRowFilling μ hμ (q.symm i)) ≠ x := Ne.symm h
      simp [h, h']
  -- Combine hant, hrow_v0, hcol_v0
  have hact := congrArg (fun a => TauCeti.permTensorActionAlgHom ℂ d n a v0) hant
  rw [hant_eq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    hrow_v0, map_smul, map_smul] at hact
  have hcard_pos : (0 : ℕ) < (rowS : Set (Equiv.Perm (Fin n))).toFinset.card :=
    Finset.card_pos.mpr ⟨1, Set.mem_toFinset.mpr (Subgroup.one_mem _)⟩
  have hcard_ne : (((rowS : Set (Equiv.Perm (Fin n))).toFinset.card : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hact' := smul_right_injective _ hcard_ne hact
  have hrepr := congrArg B.repr hact'
  rw [← toMatrix_permTensorActionAlgHom_youngCentralIdemp]
  ext x
  have hmul : (LinearMap.toMatrix B B
      (TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ)) *ᵥ
        rawSlaterVec n d μ hμ) x =
      B.repr (TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ)
        (TauCeti.permTensorActionAlgHom ℂ d n colAntisym v0)) x := by
    have h1 := LinearMap.toMatrix_mulVec_repr B B
      (TauCeti.permTensorActionAlgHom ℂ d n (youngCentralIdemp μ))
      (TauCeti.permTensorActionAlgHom ℂ d n colAntisym v0)
    have h2 : (B.repr (TauCeti.permTensorActionAlgHom ℂ d n colAntisym v0) :
        (Fin n → Fin d) → ℂ) = rawSlaterVec n d μ hμ := by
      funext y; rw [hcol_v0]; rfl
    rw [h2] at h1
    exact congrFun h1 x
  rw [hmul, hrepr, hcol_v0]
  rfl

/-- `youngProj n d μ *ᵥ slaterVec n d μ hμ = slaterVec n d μ hμ`. -/
theorem youngProj_mulVec_slaterVec (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    youngProj n d μ *ᵥ slaterVec n d μ hμ = slaterVec n d μ hμ := by
  simp only [slaterVec, Matrix.mulVec_smul, youngProj_mulVec_rawSlaterVec]

/-- `youngProj n d μ * slaterProj n d μ hμ = slaterProj n d μ hμ`. -/
theorem youngProj_mul_slaterProj (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    youngProj n d μ * slaterProj n d μ hμ = slaterProj n d μ hμ := by
  ext x y
  simp only [Matrix.mul_apply, slaterProj, of_apply]
  have h := congrFun (youngProj_mulVec_slaterVec n d μ hμ) x
  simp only [Matrix.mulVec, dotProduct] at h
  calc ∑ z, youngProj n d μ x z * (slaterVec n d μ hμ z * star (slaterVec n d μ hμ y))
      = (∑ z, youngProj n d μ x z * slaterVec n d μ hμ z) * star (slaterVec n d μ hμ y) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ = slaterVec n d μ hμ x * star (slaterVec n d μ hμ y) := by rw [h]

/-- `slaterProj n d μ hμ * youngProj n d μ = slaterProj n d μ hμ`. -/
theorem slaterProj_mul_youngProj (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    slaterProj n d μ hμ * youngProj n d μ = slaterProj n d μ hμ := by
  have h := congrArg Matrix.conjTranspose (youngProj_mul_slaterProj n d μ hμ)
  rwa [conjTranspose_mul, (isHermitian_youngProj n d μ).eq,
    (isHermitian_slaterProj n d μ hμ).eq] at h

/-- Helper determinant lemma for upper-triangular `R : Matrix (Fin d) (Fin d) ℂ`:
the `h × h` determinant `(R (f r₁) r₂)` vanishes unless `f` is a permutation of `0, ..., h - 1`,
in which case it equals `sgn(σ) * ∏_{r < h} R_{r,r}`. -/
private theorem det_upperTriangular_rowSelect {d h : ℕ} (hd : h ≤ d)
    {R : Matrix (Fin d) (Fin d) ℂ} (hR : R.IsUpperTriangular) (f : Fin h → Fin d) :
    (Matrix.of fun r₁ r₂ : Fin h => R (f r₁) ⟨r₂.1, lt_of_lt_of_le r₂.2 hd⟩).det =
      ∑ σ : Equiv.Perm (Fin h),
        if f = (fun r => ⟨(σ.symm r).1, lt_of_lt_of_le (σ.symm r).2 hd⟩) then
          (Equiv.Perm.sign σ : ℂ) *
            ∏ r : Fin h, R ⟨r.1, lt_of_lt_of_le r.2 hd⟩ ⟨r.1, lt_of_lt_of_le r.2 hd⟩
        else 0 := by
  by_cases hlt : ∀ r : Fin h, (f r).1 < h
  · by_cases hinj : Function.Injective f
    · let g : Fin h → Fin h := fun r => ⟨(f r).1, hlt r⟩
      have hginj : Function.Injective g := fun a b hab => by
        have hval : (f a).1 = (f b).1 := congrArg (Fin.val : Fin h → ℕ) hab
        exact hinj (Fin.ext hval)
      let σ : Equiv.Perm (Fin h) :=
        (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)).symm
      have hfσ : f = fun r => ⟨(σ.symm r).1, lt_of_lt_of_le (σ.symm r).2 hd⟩ := by
        funext r; apply Fin.ext; simp [σ, g]
      rw [Finset.sum_eq_single σ]
      · simp only [hfσ, ↓reduceIte]
        let A : Matrix (Fin h) (Fin h) ℂ :=
          Matrix.of fun r₁ r₂ : Fin h =>
            R ⟨r₁.1, lt_of_lt_of_le r₁.2 hd⟩ ⟨r₂.1, lt_of_lt_of_le r₂.2 hd⟩
        have hsub : (Matrix.of fun r₁ r₂ : Fin h =>
              R ⟨(σ.symm r₁).1, lt_of_lt_of_le (σ.symm r₁).2 hd⟩
                ⟨r₂.1, lt_of_lt_of_le r₂.2 hd⟩) = A.submatrix σ.symm id := by
          ext r₁ r₂; rfl
        have hA_ut : A.IsUpperTriangular := fun i j hij =>
          hR (show (⟨j.1, lt_of_lt_of_le j.2 hd⟩ : Fin d) < ⟨i.1, lt_of_lt_of_le i.2 hd⟩ from hij)
        have hsign_symm : Equiv.Perm.sign σ.symm = Equiv.Perm.sign σ :=
          Equiv.Perm.sign_inv σ
        rw [hsub, Matrix.det_permute, hsign_symm, Matrix.det_of_isUpperTriangular hA_ut]
        rfl
      · intro τ _ hne
        have hne_f : f ≠ fun r => ⟨(τ.symm r).1, lt_of_lt_of_le (τ.symm r).2 hd⟩ := by
          intro h; apply hne
          have hinv : τ.symm = σ.symm := by
            ext r; have hr := congrArg Fin.val (congrFun (hfσ.symm.trans h) r); simpa using hr.symm
          exact inv_injective hinv
        simp [hne_f]
      · simp
    · rw [Function.not_injective_iff] at hinj
      rcases hinj with ⟨r₁, r₂, hfr, hne⟩
      have hdet0 : (Matrix.of fun a b : Fin h => R (f a) ⟨b.1, lt_of_lt_of_le b.2 hd⟩).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by funext b; simp [hfr])
      rw [hdet0]
      symm
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hne_f : f ≠ fun r => ⟨(σ.symm r).1, lt_of_lt_of_le (σ.symm r).2 hd⟩ := by
        intro h; apply hne
        have h1 := congrFun h r₁; have h2 := congrFun h r₂
        rw [hfr] at h1
        have hval : (σ.symm r₁).1 = (σ.symm r₂).1 :=
          congrArg (Fin.val : Fin d → ℕ) (h1.symm.trans h2)
        exact σ.symm.injective (Fin.ext hval)
      simp [hne_f]
  · push Not at hlt
    rcases hlt with ⟨r₁, hr₁⟩
    have hrow0 : ∀ b : Fin h, R (f r₁) ⟨b.1, lt_of_lt_of_le b.2 hd⟩ = 0 := fun b =>
      hR (show (⟨b.1, lt_of_lt_of_le b.2 hd⟩ : Fin d) < f r₁ from
        Fin.mk_lt_mk.mpr (lt_of_lt_of_le b.2 hr₁))
    have hdet0 : (Matrix.of fun a b : Fin h => R (f a) ⟨b.1, lt_of_lt_of_le b.2 hd⟩).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero r₁ hrow0
    rw [hdet0]
    symm
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hne_f : f ≠ fun r => ⟨(σ.symm r).1, lt_of_lt_of_le (σ.symm r).2 hd⟩ := by
      intro h
      have h1 : (f r₁).1 = (σ.symm r₁).1 := congrArg Fin.val (congrFun h r₁)
      have h2 := (σ.symm r₁).2
      omega
    simp [hne_f]

/-- **Highest-weight eigenvector property**: for upper-triangular `R : Matrix (Fin d) (Fin d) ℂ`,
`R^{⊗ n} |w_μ⟩ = (∏_{r : Fin d} R_{r,r}^{μ_r}) |w_μ⟩`. -/
theorem tensorPowerState_upperTriangular_mulVec_rawSlaterVec {n d : ℕ}
    (μ : n.Partition) (hμ : μ.parts.card ≤ d)
    {R : Matrix (Fin d) (Fin d) ℂ} (hR : R.IsUpperTriangular) :
    tensorPowerState n R *ᵥ rawSlaterVec n d μ hμ =
      (∏ r : Fin d, (R r r) ^ (partRowLen μ r)) • rawSlaterVec n d μ hμ := by
  let D := YoungDiagram.ofPartition μ
  let hcard : D.card = n := YoungDiagram.card_ofPartition μ
  let e : Fin D.card ≃ Fin n := finCongr hcard
  let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
  let hcol : D.colLen 0 ≤ d := by rwa [YoungDiagram.colLen_zero_ofPartition]
  let W := D.rowLen 0
  have hcol_le : ∀ j : Fin W, D.colLen j.1 ≤ d := fun j =>
    (D.colLen_anti 0 j.1 (Nat.zero_le j.1)).trans hcol
  -- Equivalence between Fin n and Σ j : Fin W, Fin (D.colLen j.1)
  let cellOf : (Σ j : Fin W, Fin (D.colLen j.1)) → Fin n := fun ⟨j, r⟩ =>
    e (t ⟨(r.1, j.1), by rw [YoungDiagram.mem_cells]; exact YoungDiagram.mem_iff_lt_colLen.mpr r.2⟩)
  let cellEquiv : (Σ j : Fin W, Fin (D.colLen j.1)) ≃ Fin n :=
    { toFun := cellOf
      invFun := fun i =>
        let c := (t.symm (e.symm i)).1
        have hc : c ∈ D := by
          have hm := (t.symm (e.symm i)).2
          rwa [YoungDiagram.mem_cells] at hm
        have hj : c.2 < W := YoungDiagram.mem_iff_lt_rowLen.mp
          (D.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le c.1, le_rfl⟩) hc)
        ⟨⟨c.2, hj⟩, ⟨c.1, YoungDiagram.mem_iff_lt_colLen.mp hc⟩⟩
      left_inv := fun ⟨j, r⟩ => by
        dsimp only [cellOf]
        have h1 : (t.symm (e.symm (e (t ⟨(r.1, j.1),
            by rw [YoungDiagram.mem_cells]; exact YoungDiagram.mem_iff_lt_colLen.mpr r.2⟩)))).1 =
            (r.1, j.1) := by
          rw [e.symm_apply_apply, t.symm_apply_apply]
        refine Sigma.ext (Fin.ext (congrArg Prod.snd h1)) ?_
        rw [Fin.heq_ext_iff (congrArg D.colLen (congrArg Prod.snd h1))]
        exact congrArg Prod.fst h1
      right_inv := fun i => by
        simp only [cellOf]
        exact (congrArg e (t.apply_symm_apply (e.symm i))).trans (e.apply_symm_apply i) }
  -- Equivalence between shapeColSubgroup μ and ∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1))
  let colPermOf : (∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1))) → Equiv.Perm (Fin n) :=
    fun σ => cellEquiv.permCongr (Equiv.sigmaCongrRight σ)
  have hcolPerm_mem : ∀ σ, colPermOf σ ∈ shapeColSubgroup μ := by
    intro σ
    simp only [shapeColSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    refine ⟨e.symm.permCongr (colPermOf σ), ?_, Equiv.ext fun i => by simp [e]⟩
    rw [TauCeti.YoungTableau.mem_colSubgroup]
    intro a
    have h1 : colPermOf σ (e a) = cellEquiv ⟨(cellEquiv.symm (e a)).1,
        σ (cellEquiv.symm (e a)).1 (cellEquiv.symm (e a)).2⟩ := by
      simp [colPermOf]
    have h2 : e.symm.permCongr (colPermOf σ) a = e.symm (colPermOf σ (e a)) := by
      simp [Equiv.permCongr_apply]
    rw [h2, h1, TauCeti.YoungTableau.colIndex_def, TauCeti.YoungTableau.colIndex_def]
    dsimp only [cellEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, cellOf]
    change (t.symm (e.symm (e (t ⟨_, _⟩)))).1.2 = (t.symm a).1.2
    rw [e.symm_apply_apply, t.symm_apply_apply]
    simp only [e.symm_apply_apply]
  have hcolPerm_bij : Function.Bijective
      (fun σ : (∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1))) =>
        (⟨colPermOf σ, hcolPerm_mem σ⟩ : shapeColSubgroup μ)) := by
    constructor
    · intro σ₁ σ₂ h
      have hval := congrArg Subtype.val h
      funext j
      ext r
      have h1 := congrArg (fun p => cellEquiv.symm (p (cellEquiv ⟨j, r⟩))) hval
      simp only [colPermOf, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.sigmaCongrRight_apply] at h1
      exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj h1).2)
    · rintro ⟨q, hq⟩
      rcases hq with ⟨p, hp, rfl⟩
      have hcol_p := TauCeti.YoungTableau.mem_colSubgroup.mp hp
      have hcol_pinv := TauCeti.YoungTableau.mem_colSubgroup.mp (Subgroup.inv_mem _ hp)
      let mkCell : (j : Fin W) → Fin (D.colLen j.1) → D.cells := fun j r =>
        ⟨(r.1, j.1), by rw [YoungDiagram.mem_cells]; exact YoungDiagram.mem_iff_lt_colLen.mpr r.2⟩
      let σ : ∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1)) := fun j =>
        { toFun := fun r =>
            let a := t (mkCell j r)
            have hc : (t.symm (p a)).1.2 = j.1 := by
              have h := hcol_p a
              rw [TauCeti.YoungTableau.colIndex_def, TauCeti.YoungTableau.colIndex_def] at h
              rw [h]; dsimp only [a]; rw [t.symm_apply_apply]
            ⟨(t.symm (p a)).1.1, by
              have hmem := (t.symm (p a)).2
              rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hc] at hmem
              exact hmem⟩
          invFun := fun r =>
            let a := t (mkCell j r)
            have hc : (t.symm (p.symm a)).1.2 = j.1 := by
              have h := hcol_pinv a
              rw [TauCeti.YoungTableau.colIndex_def, TauCeti.YoungTableau.colIndex_def,
                Equiv.Perm.inv_def] at h
              rw [h]; dsimp only [a]; rw [t.symm_apply_apply]
            ⟨(t.symm (p.symm a)).1.1, by
              have hmem := (t.symm (p.symm a)).2
              rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hc] at hmem
              exact hmem⟩
          left_inv := fun r => by
            apply Fin.ext
            dsimp only
            have hc : (t.symm (p (t (mkCell j r)))).1.2 = j.1 := by
              have h := hcol_p (t (mkCell j r))
              rw [TauCeti.YoungTableau.colIndex_def, TauCeti.YoungTableau.colIndex_def] at h
              rw [h, t.symm_apply_apply]
            have hcell : mkCell j ⟨(t.symm (p (t (mkCell j r)))).1.1, by
                have hmem := (t.symm (p (t (mkCell j r)))).2
                rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hc] at hmem
                exact hmem⟩ = t.symm (p (t (mkCell j r))) := by
              apply Subtype.ext; exact Prod.ext rfl hc.symm
            rw [hcell, t.apply_symm_apply, Equiv.symm_apply_apply, t.symm_apply_apply]
          right_inv := fun r => by
            apply Fin.ext
            dsimp only
            have hc : (t.symm (p.symm (t (mkCell j r)))).1.2 = j.1 := by
              have h := hcol_pinv (t (mkCell j r))
              rw [TauCeti.YoungTableau.colIndex_def, TauCeti.YoungTableau.colIndex_def,
                Equiv.Perm.inv_def] at h
              rw [h, t.symm_apply_apply]
            have hcell : mkCell j ⟨(t.symm (p.symm (t (mkCell j r)))).1.1, by
                have hmem := (t.symm (p.symm (t (mkCell j r)))).2
                rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, hc] at hmem
                exact hmem⟩ = t.symm (p.symm (t (mkCell j r))) := by
              apply Subtype.ext; exact Prod.ext rfl hc.symm
            rw [hcell, t.apply_symm_apply, Equiv.apply_symm_apply, t.symm_apply_apply] }
      refine ⟨σ, Subtype.ext ?_⟩
      refine Equiv.ext fun i => ?_
      have h1 : colPermOf σ i = cellEquiv ⟨(cellEquiv.symm i).1,
          σ (cellEquiv.symm i).1 (cellEquiv.symm i).2⟩ := by simp [colPermOf]
      rw [h1]
      have hcell0 : mkCell (cellEquiv.symm i).1 (cellEquiv.symm i).2 = t.symm (e.symm i) := by
        apply Subtype.ext; rfl
      have hc_i : (t.symm (p (e.symm i))).1.2 = (t.symm (e.symm i)).1.2 := by
        have h := hcol_p (e.symm i)
        rw [TauCeti.YoungTableau.colIndex_def, TauCeti.YoungTableau.colIndex_def] at h
        exact h
      have hcell_eq : (⟨((σ (cellEquiv.symm i).1 (cellEquiv.symm i).2).1, (cellEquiv.symm i).1.1),
            by
              rw [YoungDiagram.mem_cells]
              exact YoungDiagram.mem_iff_lt_colLen.mpr
                (σ (cellEquiv.symm i).1 (cellEquiv.symm i).2).2⟩ : D.cells) =
          t.symm (p (e.symm i)) := by
        apply Subtype.ext
        apply Prod.ext
        · change (t.symm (p (t (mkCell (cellEquiv.symm i).1 (cellEquiv.symm i).2)))).1.1 =
            (t.symm (p (e.symm i))).1.1
          rw [hcell0, t.apply_symm_apply]
        · exact hc_i.symm
      change e (t ⟨((σ (cellEquiv.symm i).1 (cellEquiv.symm i).2).1, (cellEquiv.symm i).1.1),
        _⟩) = e (p (e.symm i))
      rw [hcell_eq, t.apply_symm_apply]
  -- Sign of colPermOf σ is ∏ j, sign (σ j)
  have hcolPerm_sign : ∀ σ : ∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1)),
      (Equiv.Perm.sign (colPermOf σ) : ℂ) = ∏ j : Fin W, (Equiv.Perm.sign (σ j) : ℂ) := by
    intro σ
    rw [show colPermOf σ = cellEquiv.permCongr (Equiv.sigmaCongrRight σ) from rfl,
      Equiv.Perm.sign_permCongr]
    let Φ : (∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1))) →*
        Equiv.Perm (Σ j : Fin W, Fin (D.colLen j.1)) :=
      { toFun := Equiv.sigmaCongrRight
        map_one' := Equiv.ext fun ⟨_, _⟩ => rfl
        map_mul' := fun _ _ => Equiv.ext fun ⟨_, _⟩ => rfl }
    have hsign_single : ∀ (j : Fin W) (τ : Equiv.Perm (Fin (D.colLen j.1))),
        Equiv.Perm.sign (Φ (Pi.mulSingle j τ)) = Equiv.Perm.sign τ := by
      intro j τ
      refine Equiv.Perm.swap_induction_on τ (by simp) fun f x y hxy ih => ?_
      have hmul : Pi.mulSingle (M := fun j' : Fin W => Equiv.Perm (Fin (D.colLen j'.1))) j
            (Equiv.swap x y * f) =
          Pi.mulSingle (M := fun j' : Fin W => Equiv.Perm (Fin (D.colLen j'.1))) j
              (Equiv.swap x y) *
            Pi.mulSingle (M := fun j' : Fin W => Equiv.Perm (Fin (D.colLen j'.1))) j f := by
        funext j'; exact Equiv.ext fun r => by
          by_cases h : j' = j
          · subst h; simp
          · simp [h]
      rw [hmul, map_mul, map_mul, map_mul, ih]
      congr 1
      have hsw : Φ (Pi.mulSingle j (Equiv.swap x y)) =
          Equiv.swap (⟨j, x⟩ : Σ j' : Fin W, Fin (D.colLen j'.1)) ⟨j, y⟩ := by
        refine Equiv.ext fun ⟨j', r⟩ => ?_
        by_cases hj : j' = j
        · subst hj
          by_cases hx : r = x
          · subst hx; simp [Φ]
          · by_cases hy : r = y
            · subst hy; simp [Φ]
            · simp [Φ, Equiv.swap_apply_of_ne_of_ne, hx, hy]
        · have hne1 : (⟨j', r⟩ : Σ k : Fin W, Fin (D.colLen k.1)) ≠ ⟨j, x⟩ :=
            fun h => hj (congrArg Sigma.fst h)
          have hne2 : (⟨j', r⟩ : Σ k : Fin W, Fin (D.colLen k.1)) ≠ ⟨j, y⟩ :=
            fun h => hj (congrArg Sigma.fst h)
          simp [Φ, Pi.mulSingle_eq_of_ne hj, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hne_sig : (⟨j, x⟩ : Σ j' : Fin W, Fin (D.colLen j'.1)) ≠ ⟨j, y⟩ :=
        fun h => hxy (eq_of_heq (Sigma.mk.inj h).2)
      rw [hsw, Equiv.Perm.sign_swap hne_sig, Equiv.Perm.sign_swap hxy]
    have hsgn_sub : ∀ s : Finset (Fin W),
        Equiv.Perm.sign (Φ (fun j => if j ∈ s then σ j else 1)) =
          ∏ j ∈ s, Equiv.Perm.sign (σ j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h1 : (fun j : Fin W => if j ∈ (∅ : Finset (Fin W)) then σ j else 1) = 1 := by
          funext j; simp
        rw [h1, map_one, map_one, Finset.prod_empty]
      | insert a s ha ih =>
        have hsplit : (fun j : Fin W => if j ∈ insert a s then σ j else 1) =
            Pi.mulSingle a (σ a) * (fun j : Fin W => if j ∈ s then σ j else 1) := by
          funext j
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja]
        rw [hsplit, map_mul, map_mul, hsign_single, ih, Finset.prod_insert ha]
    have hsgn_eq : Equiv.Perm.sign (Φ σ) = ∏ j : Fin W, Equiv.Perm.sign (σ j) := by
      have h := hsgn_sub Finset.univ
      simpa using h
    change ((Equiv.Perm.sign (Φ σ) : ℤ) : ℂ) = _
    rw [hsgn_eq]
    have hcoe : ((∏ j : Fin W, Equiv.Perm.sign (σ j) : ℤˣ) : ℤ) =
        ∏ j : Fin W, ((Equiv.Perm.sign (σ j) : ℤˣ) : ℤ) :=
      map_prod (Units.coeHom ℤ) _ _
    rw [hcoe, Int.cast_prod]
  -- Product of diagonal entries over cells = ∏ r : Fin d, (R r r)^(partRowLen μ r)
  have hrow_cell : ∀ (j : Fin W) (r : Fin (D.colLen j.1)),
      shapeRowFilling μ hμ (cellEquiv ⟨j, r⟩) =
        ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩ := by
    intro j r
    apply Fin.ext
    dsimp only [shapeRowFilling, cellEquiv, Equiv.coe_fn_mk, cellOf]
    rw [TauCeti.YoungTableau.val_rowFilling, TauCeti.YoungTableau.rowIndex_def]
    change (t.symm (e.symm (e (t ⟨(r.1, j.1), _⟩)))).1.1 = r.1
    rw [e.symm_apply_apply, t.symm_apply_apply]
  have hdiag_prod :
      ∏ j : Fin W, ∏ r : Fin (D.colLen j.1),
          R ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩
            ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩ =
        ∏ r : Fin d, (R r r) ^ (partRowLen μ r) := by
    have h1 : ∏ j : Fin W, ∏ r : Fin (D.colLen j.1),
          R ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩
            ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩ =
        ∏ i : Fin n, R (shapeRowFilling μ hμ i) (shapeRowFilling μ hμ i) := by
      rw [← cellEquiv.prod_comp, Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun r _ => by rw [hrow_cell]
    rw [h1]
    rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin d)))
      (g := shapeRowFilling μ hμ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hconst : ∏ i ∈ Finset.univ.filter (fun i => shapeRowFilling μ hμ i = r),
        R (shapeRowFilling μ hμ i) (shapeRowFilling μ hμ i) =
        ∏ _i ∈ Finset.univ.filter (fun i => shapeRowFilling μ hμ i = r), R r r :=
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hconst, Finset.prod_const]
    congr 1
    have hcard_eq : (Finset.univ.filter fun i : Fin n => shapeRowFilling μ hμ i = r).card =
        (Finset.univ.filter fun a : Fin D.card => TauCeti.YoungTableau.rowIndex t a =
          r.1).card := by
      refine Finset.card_bij (fun i _ => e.symm i) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hval := congrArg Fin.val hi
        dsimp only [shapeRowFilling] at hval
        rwa [TauCeti.YoungTableau.val_rowFilling] at hval
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨e a, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Fin.ext
        dsimp only [shapeRowFilling]
        rw [TauCeti.YoungTableau.val_rowFilling]
        change t.rowIndex (e.symm (e a)) = r.1
        rwa [e.symm_apply_apply]
    rw [hcard_eq, TauCeti.YoungTableau.card_filter_rowIndex_eq]
    rfl
  -- Main entrywise evaluation of (tensorPowerState n R *ᵥ rawSlaterVec) x
  let colEquiv : (∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1))) ≃ shapeColSubgroup μ :=
    Equiv.ofBijective _ hcolPerm_bij
  funext x
  simp only [Matrix.mulVec, dotProduct, tensorPowerState_apply, rawSlaterVec, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_q : ∀ q ∈ shapeColSubgroupFinset μ,
      ∑ y : Fin n → Fin d, (∏ i : Fin n, R (x i) (y i)) *
        ((Equiv.Perm.sign q : ℂ) *
          if y = fun i => shapeRowFilling μ hμ (q.symm i) then 1 else 0) =
      (Equiv.Perm.sign q : ℂ) *
        ∏ i : Fin n, R (x i) (shapeRowFilling μ hμ (q.symm i)) := by
    intro q _
    rw [Finset.sum_eq_single (fun i => shapeRowFilling μ hμ (q.symm i))]
    · simp [mul_comm]
    · intro y _ hy; simp [hy]
    · simp
  rw [Finset.sum_congr rfl hsum_q]
  have hreindex_lhs :
      ∑ q ∈ shapeColSubgroupFinset μ,
          (Equiv.Perm.sign q : ℂ) *
            ∏ i : Fin n, R (x i) (shapeRowFilling μ hμ (q.symm i)) =
        ∑ σ : ∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1)),
          (Equiv.Perm.sign (colPermOf σ) : ℂ) *
            ∏ i : Fin n, R (x i) (shapeRowFilling μ hμ ((colPermOf σ).symm i)) := by
    rw [← Finset.sum_coe_sort (shapeColSubgroupFinset μ)]
    let eSort : (∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1))) ≃
        shapeColSubgroupFinset μ :=
      colEquiv.trans
        { toFun := fun q => ⟨q.1, (mem_shapeColSubgroupFinset μ q.1).mpr q.2⟩
          invFun := fun q => ⟨q.1, (mem_shapeColSubgroupFinset μ q.1).mp q.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    exact (eSort.sum_comp fun q => (Equiv.Perm.sign (q : Equiv.Perm (Fin n)) : ℂ) *
      ∏ i : Fin n, R (x i) (shapeRowFilling μ hμ ((q : Equiv.Perm (Fin n)).symm i))).symm
  rw [hreindex_lhs]
  have hcolPerm_symm_cell : ∀ (σ : ∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1)))
      (j : Fin W) (r : Fin (D.colLen j.1)),
      (colPermOf σ).symm (cellEquiv ⟨j, r⟩) = cellEquiv ⟨j, (σ j).symm r⟩ := by
    intro σ j r
    rw [Equiv.symm_apply_eq]
    simp [colPermOf]
  have hterm_factor : ∀ σ : ∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1)),
      (Equiv.Perm.sign (colPermOf σ) : ℂ) *
        ∏ i : Fin n, R (x i) (shapeRowFilling μ hμ ((colPermOf σ).symm i)) =
      ∏ j : Fin W, ((Equiv.Perm.sign (σ j) : ℂ) *
        ∏ r : Fin (D.colLen j.1),
          R (x (cellEquiv ⟨j, r⟩))
            ⟨((σ j).symm r).1, lt_of_lt_of_le ((σ j).symm r).2 (hcol_le j)⟩) := by
    intro σ
    rw [hcolPerm_sign σ, ← cellEquiv.prod_comp, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [hcolPerm_symm_cell σ j r, hrow_cell]
  simp_rw [hterm_factor]
  rw [← Fintype.prod_sum
    (fun (j : Fin W) (τ : Equiv.Perm (Fin (D.colLen j.1))) =>
      (Equiv.Perm.sign τ : ℂ) *
        ∏ r : Fin (D.colLen j.1),
          R (x (cellEquiv ⟨j, r⟩))
            ⟨(τ.symm r).1, lt_of_lt_of_le (τ.symm r).2 (hcol_le j)⟩)]
  have hcol_det : ∀ j : Fin W,
      ∑ τ : Equiv.Perm (Fin (D.colLen j.1)),
          (Equiv.Perm.sign τ : ℂ) *
            ∏ r : Fin (D.colLen j.1),
              R (x (cellEquiv ⟨j, r⟩))
                ⟨(τ.symm r).1, lt_of_lt_of_le (τ.symm r).2 (hcol_le j)⟩ =
        ∑ τ : Equiv.Perm (Fin (D.colLen j.1)),
          if (fun r => x (cellEquiv ⟨j, r⟩)) =
              (fun r => ⟨(τ.symm r).1, lt_of_lt_of_le (τ.symm r).2 (hcol_le j)⟩) then
            (Equiv.Perm.sign τ : ℂ) *
              ∏ r : Fin (D.colLen j.1),
                R ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩
                  ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩
          else 0 := by
    intro j
    have hdet_eq :
        ∑ τ : Equiv.Perm (Fin (D.colLen j.1)),
            (Equiv.Perm.sign τ : ℂ) *
              ∏ r : Fin (D.colLen j.1),
                R (x (cellEquiv ⟨j, r⟩))
                  ⟨(τ.symm r).1, lt_of_lt_of_le (τ.symm r).2 (hcol_le j)⟩ =
          (Matrix.of fun r₁ r₂ : Fin (D.colLen j.1) =>
            R (x (cellEquiv ⟨j, r₁⟩))
              ⟨r₂.1, lt_of_lt_of_le r₂.2 (hcol_le j)⟩).det := by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul, of_apply]
      congr 1
      exact (Equiv.prod_comp τ fun r => R (x (cellEquiv ⟨j, r⟩))
        ⟨(τ.symm r).1, lt_of_lt_of_le (τ.symm r).2 (hcol_le j)⟩).symm.trans
        (Finset.prod_congr rfl fun r _ => by simp)
    rw [hdet_eq]
    exact det_upperTriangular_rowSelect (hcol_le j) hR _
  simp_rw [hcol_det]
  rw [Fintype.prod_sum]
  -- Compare with RHS reindexed by colEquiv
  have hreindex_rhs :
      (∏ r : Fin d, R r r ^ partRowLen μ r) *
          ∑ q ∈ shapeColSubgroupFinset μ,
            (Equiv.Perm.sign q : ℂ) *
              (if x = fun i => shapeRowFilling μ hμ (q.symm i) then 1 else 0) =
        ∑ σ : ∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1)),
          (∏ r : Fin d, R r r ^ partRowLen μ r) *
            ((Equiv.Perm.sign (colPermOf σ) : ℂ) *
              (if x = fun i => shapeRowFilling μ hμ ((colPermOf σ).symm i) then 1 else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (shapeColSubgroupFinset μ)]
    let eSort : (∀ j : Fin W, Equiv.Perm (Fin (D.colLen j.1))) ≃
        shapeColSubgroupFinset μ :=
      colEquiv.trans
        { toFun := fun q => ⟨q.1, (mem_shapeColSubgroupFinset μ q.1).mpr q.2⟩
          invFun := fun q => ⟨q.1, (mem_shapeColSubgroupFinset μ q.1).mp q.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    exact (eSort.sum_comp fun q => (∏ r : Fin d, R r r ^ partRowLen μ r) *
      ((Equiv.Perm.sign (q : Equiv.Perm (Fin n)) : ℂ) *
        (if x = fun i => shapeRowFilling μ hμ ((q : Equiv.Perm (Fin n)).symm i)
          then 1 else 0))).symm
  rw [← Finset.mul_sum, hreindex_rhs]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hiff : (∀ j : Fin W, (fun r => x (cellEquiv ⟨j, r⟩)) =
        (fun r => ⟨((σ j).symm r).1, lt_of_lt_of_le ((σ j).symm r).2 (hcol_le j)⟩)) ↔
      (x = fun i => shapeRowFilling μ hμ ((colPermOf σ).symm i)) := by
    constructor
    · intro h
      funext i
      have hi := congrFun (h (cellEquiv.symm i).1) (cellEquiv.symm i).2
      have hsymm : (colPermOf σ).symm i =
          cellEquiv ⟨(cellEquiv.symm i).1, (σ (cellEquiv.symm i).1).symm (cellEquiv.symm i).2⟩ := by
        have hi_eq : i = cellEquiv ⟨(cellEquiv.symm i).1, (cellEquiv.symm i).2⟩ := by simp
        conv_lhs => rw [hi_eq]
        exact hcolPerm_symm_cell σ (cellEquiv.symm i).1 (cellEquiv.symm i).2
      rw [hsymm, hrow_cell]
      simpa using hi
    · intro h j
      funext r
      rw [h]
      dsimp only
      rw [hcolPerm_symm_cell σ j r, hrow_cell]
  by_cases hx : x = fun i => shapeRowFilling μ hμ ((colPermOf σ).symm i)
  · have hall := hiff.mpr hx
    conv_rhs => simp only [hx, ↓reduceIte, mul_one, ← hdiag_prod, hcolPerm_sign σ]
    calc ∏ j : Fin W,
            (if (fun r => x (cellEquiv ⟨j, r⟩)) =
                (fun r => ⟨((σ j).symm r).1, lt_of_lt_of_le ((σ j).symm r).2 (hcol_le j)⟩) then
              (Equiv.Perm.sign (σ j) : ℂ) *
                ∏ r : Fin (D.colLen j.1),
                  R ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩
                    ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩
            else 0)
        = ∏ j : Fin W, ((Equiv.Perm.sign (σ j) : ℂ) *
            ∏ r : Fin (D.colLen j.1),
              R ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩
                ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩) :=
          Finset.prod_congr rfl fun j _ => by simp [hall j]
      _ = (∏ j : Fin W, (Equiv.Perm.sign (σ j) : ℂ)) *
            (∏ j : Fin W, ∏ r : Fin (D.colLen j.1),
              R ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩
                ⟨r.1, lt_of_lt_of_le r.2 (hcol_le j)⟩) :=
          Finset.prod_mul_distrib
      _ = _ := mul_comm _ _
  · simp only [hx, ↓reduceIte, mul_zero]
    have hex : ∃ j : Fin W, (fun r => x (cellEquiv ⟨j, r⟩)) ≠
        (fun r => ⟨((σ j).symm r).1, lt_of_lt_of_le ((σ j).symm r).2 (hcol_le j)⟩) := by
      by_contra hall; push Not at hall; exact hx (hiff.mp hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- **Slater-determinant Cholesky quadratic form**: for any upper-triangular `R`,
`Tr(|v_μ⟩⟨v_μ| * (Rᴴ * R)^{⊗ n}) = ∏_{r : Fin d} (‖R_{r,r}‖²)^{μ_r}`. -/
theorem trace_slaterProj_mul_tensorPowerState_conjTranspose_mul {n d : ℕ}
    (μ : n.Partition) (hμ : μ.parts.card ≤ d)
    {R : Matrix (Fin d) (Fin d) ℂ} (hR : R.IsUpperTriangular) :
    (slaterProj n d μ hμ * tensorPowerState n (Rᴴ * R)).trace =
      ∏ r : Fin d, (((‖R r r‖ : ℝ) ^ 2 : ℝ) : ℂ) ^ (partRowLen μ r) := by
  have hv : tensorPowerState n R *ᵥ slaterVec n d μ hμ =
      (∏ r : Fin d, (R r r) ^ (partRowLen μ r)) • slaterVec n d μ hμ := by
    simp only [slaterVec, Matrix.mulVec_smul,
      tensorPowerState_upperTriangular_mulVec_rawSlaterVec μ hμ hR]
    rw [smul_comm]
  rw [← tensorPowerState_mul, ← tensorPowerState_conjTranspose, trace_slaterProj_mul]
  have hstep : ∀ x,
      star (slaterVec n d μ hμ x) *
        (((tensorPowerState n R)ᴴ * tensorPowerState n R) *ᵥ slaterVec n d μ hμ) x =
      ∑ y, star (slaterVec n d μ hμ x) *
        (star (tensorPowerState n R y x) * (tensorPowerState n R *ᵥ slaterVec n d μ hμ) y) := by
    intro x
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, Finset.mul_sum]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hstep2 : ∀ y,
      ∑ x, star (slaterVec n d μ hμ x) *
        (star (tensorPowerState n R y x) * (tensorPowerState n R *ᵥ slaterVec n d μ hμ) y) =
      star ((tensorPowerState n R *ᵥ slaterVec n d μ hμ) y) *
        (tensorPowerState n R *ᵥ slaterVec n d μ hμ) y := by
    intro y
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  simp_rw [hstep2, hv, Pi.smul_apply, smul_eq_mul, star_mul']
  have hfac : ∀ y,
      (star (∏ r : Fin d, R r r ^ partRowLen μ r) * star (slaterVec n d μ hμ y)) *
        ((∏ r : Fin d, R r r ^ partRowLen μ r) * slaterVec n d μ hμ y) =
      (star (∏ r : Fin d, R r r ^ partRowLen μ r) * (∏ r : Fin d, R r r ^ partRowLen μ r)) *
        (star (slaterVec n d μ hμ y) * slaterVec n d μ hμ y) := fun y => by ring
  simp_rw [hfac, ← Finset.mul_sum, slaterVec_norm_sq, mul_one, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [star_pow, ← mul_pow]
  congr 1
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

end SlaterVector

/-! ### Keyl POVM density `keylDensity` and resolution identity `keylOp_eq_youngProj` -/

section KeylPOVM

/-- Continuous Keyl POVM operator density `K_μ(U)` on `(ℂ^d)^{⊗ n}`:
`K_μ(U) = (f^μ · d_μ / n!) ∑_{π ∈ S_n} (P_π U^{⊗ n}) |v_μ⟩⟨v_μ| (P_π U^{⊗ n})ᴴ`. -/
noncomputable def keylDensity (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  (((spechtDim μ * weylDim d μ : ℕ) : ℂ) / (n.factorial : ℂ)) •
    ∑ π : Equiv.Perm (Fin n),
      (permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ)) *
        slaterProj n d μ hμ *
        (permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ

/-- Normalized Haar probability measure on `Matrix.unitaryGroup (Fin d) ℂ` with its Borel
σ-algebra. -/
noncomputable def unitaryHaarProb (d : ℕ) :
    @Measure (Matrix.unitaryGroup (Fin d) ℂ) (borel (Matrix.unitaryGroup (Fin d) ℂ)) :=
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)

/-- `keylDensity` expands as the symmetrized scaled orbit of `slaterProj`. -/
theorem keylDensity_eq (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    keylDensity n d μ hμ U =
      (((spechtDim μ * weylDim d μ : ℕ) : ℂ) / (n.factorial : ℂ)) •
        ∑ π : Equiv.Perm (Fin n),
          (permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ)) *
            slaterProj n d μ hμ *
            (permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
  rfl

/-- `unitaryHaarProb d` equals `TauCeti.haarProb` on `U(d)` with its Borel σ-algebra. -/
theorem unitaryHaarProb_eq (d : ℕ) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
    unitaryHaarProb d = TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) := by rfl

/-- Entrywise Haar-averaged Keyl operator `A_μ = ∫_{U ∈ U(d)} K_μ(U) dU`. -/
noncomputable def keylOp (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  Matrix.of fun x y =>
    ∫ U : Matrix.unitaryGroup (Fin d) ℂ, keylDensity n d μ hμ U x y ∂(unitaryHaarProb d)

/-- Entry formula for `keylOp`. -/
theorem keylOp_apply (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) (x y : Fin n → Fin d) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    keylOp n d μ hμ x y =
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ, keylDensity n d μ hμ U x y ∂(unitaryHaarProb d) := by
  rfl

/-- Continuity of `U ↦ tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ)`. -/
theorem continuous_tensorPowerState_unitary (n d : ℕ) :
    Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [tensorPowerState_apply]
  refine continuous_finsetProd _ fun i _ => ?_
  exact ((continuous_apply (y i)).comp ((continuous_apply (x i)).comp continuous_subtype_val))

/-- Continuity of `U ↦ keylDensity n d μ hμ U`. -/
theorem continuous_keylDensity (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    Continuous (keylDensity n d μ hμ) := by
  unfold keylDensity
  refine Continuous.smul (continuous_const : Continuous
    fun _ : Matrix.unitaryGroup (Fin d) ℂ =>
      (((spechtDim μ * weylDim d μ : ℕ) : ℂ) / (n.factorial : ℂ))) ?_
  refine continuous_finsetSum _ fun π _ => ?_
  have hcU := continuous_tensorPowerState_unitary n d
  have hcL : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) :=
    continuous_const.mul hcU
  have hcR : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
    refine continuous_pi fun x => continuous_pi fun y => ?_
    exact continuous_star.comp ((continuous_apply x).comp ((continuous_apply y).comp hcL))
  exact (hcL.mul continuous_const).mul hcR

/-- `keylDensity n d μ hμ U` is positive semidefinite for every `U ∈ U(d)`. -/
theorem posSemidef_keylDensity (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (keylDensity n d μ hμ U).PosSemidef := by
  have hnn : (0 : ℝ) ≤ ((spechtDim μ * weylDim d μ : ℕ) : ℝ) / (n.factorial : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have heq : keylDensity n d μ hμ U =
      (((spechtDim μ * weylDim d μ : ℕ) : ℝ) / (n.factorial : ℝ)) •
        ∑ π : Equiv.Perm (Fin n),
          (permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ)) *
            slaterProj n d μ hμ *
            (permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
    ext x y; simp [keylDensity, Complex.real_smul]
  rw [heq]
  refine Matrix.PosSemidef.smul ?_ hnn
  refine posSemidef_sum _ fun π _ => ?_
  exact (isDensityMatrix_slaterProj n d μ hμ).posSemidef.mul_mul_conjTranspose_same _

/-- Trace of `keylDensity n d μ hμ U` equals `spechtDim μ * weylDim d μ` for every `U ∈ U(d)`. -/
theorem trace_keylDensity (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (keylDensity n d μ hμ U).trace = ((spechtDim μ * weylDim d μ : ℕ) : ℂ) := by
  simp only [keylDensity, trace_smul, trace_sum, smul_eq_mul]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      ((permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ)) *
        slaterProj n d μ hμ *
        (permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ).trace =
        1 := by
    intro π
    set W := permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ)
    have hW : Wᴴ * W = 1 := by
      simp only [W, conjTranspose_mul, Matrix.mul_assoc]
      have hU' : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [← Matrix.mul_assoc (permTensorMatrix n d π)ᴴ (permTensorMatrix n d π),
        permTensorMatrix_conjTranspose_mul, Matrix.one_mul, tensorPowerState_conjTranspose,
        tensorPowerState_mul, hU', tensorPowerState_one]
    rw [Matrix.trace_mul_cycle, hW, Matrix.one_mul,
      (isDensityMatrix_slaterProj n d μ hμ).trace_eq_one]
  rw [Finset.sum_congr rfl fun π _ => hterm π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Left-multiplication by a constant matrix pulls out of an entrywise Bochner integral. -/
private theorem entrywise_integral_const_mul {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] (A : Matrix ι ι ℂ) (F : α → Matrix ι ι ℂ)
    (hF : ∀ i j, Integrable (fun a => F a i j) μ) :
    Matrix.of (fun i j => ∫ a, (A * F a) i j ∂μ) =
      A * Matrix.of (fun i j => ∫ a, F a i j ∂μ) := by
  ext i j
  simp only [of_apply, Matrix.mul_apply]
  rw [MeasureTheory.integral_finsetSum _ fun k _ => (hF k j).const_mul (A i k)]
  refine Finset.sum_congr rfl fun k _ => MeasureTheory.integral_const_mul (A i k) _

/-- Right-multiplication by a constant matrix pulls out of an entrywise Bochner integral. -/
private theorem entrywise_integral_mul_const {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] (A : Matrix ι ι ℂ) (F : α → Matrix ι ι ℂ)
    (hF : ∀ i j, Integrable (fun a => F a i j) μ) :
    Matrix.of (fun i j => ∫ a, (F a * A) i j ∂μ) =
      Matrix.of (fun i j => ∫ a, F a i j ∂μ) * A := by
  ext i j
  simp only [of_apply, Matrix.mul_apply]
  rw [MeasureTheory.integral_finsetSum _ fun k _ => (hF i k).mul_const (A k j)]
  refine Finset.sum_congr rfl fun k _ => MeasureTheory.integral_mul_const (A k j) _

/-- Trace pulls out of an entrywise Bochner integral of matrices. -/
theorem trace_entrywise_integral {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] (F : α → Matrix ι ι ℂ)
    (hF : ∀ i j, Integrable (fun a => F a i j) μ) :
    (Matrix.of (fun i j => ∫ a, F a i j ∂μ)).trace = ∫ a, (F a).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag_apply, of_apply]
  rw [MeasureTheory.integral_finsetSum _ fun i _ => hF i i]

/-- Entrywise Weyl unitary trick: any matrix `M` commuting with `tensorPowerState n U` for all
unitary `U ∈ U(d)` commutes with `tensorPowerState n g` for all `g : GL (Fin d) ℂ`. -/
private theorem commute_tensorPowerState_GL_of_unitary {n d : ℕ}
    (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hU : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      M * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) =
        tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * M)
    (g : GL (Fin d) ℂ) :
    M * tensorPowerState n (g : Matrix (Fin d) (Fin d) ℂ) =
      tensorPowerState n (g : Matrix (Fin d) (Fin d) ℂ) * M := by
  -- Step 1: M commutes with tensorPowerState n (diagonal z) for EVERY z : Fin d → ℂ
  have hdiag : ∀ z : Fin d → ℂ,
      M * tensorPowerState n (Matrix.diagonal z) =
        tensorPowerState n (Matrix.diagonal z) * M := by
    intro z
    have hdiag_pow : ∀ w : Fin d → ℂ,
        tensorPowerState n (Matrix.diagonal w) =
          Matrix.diagonal fun x : Fin n → Fin d => ∏ i : Fin n, w (x i) := by
      intro w
      rw [tensorPowerState_eq_kroneckerPower, Matrix.kroneckerPower_diagonal]
    have hcounts : ∀ x y : Fin n → Fin d, M x y ≠ 0 →
        ∀ c : Fin d,
          (Finset.univ.filter fun i : Fin n => x i = c).card =
            (Finset.univ.filter fun i : Fin n => y i = c).card := by
      intro x y hMxy c
      let t : ℝ := 1 / ((n : ℝ) + 1)
      let θ : ℂ := Complex.exp (Complex.I * t)
      have hθ_norm : ‖θ‖ = 1 := by
        simp [θ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      let w : Fin d → ℂ := Function.update (1 : Fin d → ℂ) c θ
      have hw_unit : Matrix.diagonal w ∈ Matrix.unitaryGroup (Fin d) ℂ := by
        rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
        constructor <;> funext j <;> by_cases hj : j = c
        · subst hj
          simp only [w, Pi.mul_apply, Pi.star_apply, Pi.one_apply, Function.update_self,
            Complex.star_def, Complex.conj_mul', hθ_norm, one_pow, Complex.ofReal_one]
        · simp [w, hj]
        · subst hj
          simp only [w, Pi.mul_apply, Pi.star_apply, Pi.one_apply, Function.update_self,
            Complex.star_def, Complex.mul_conj', hθ_norm, one_pow, Complex.ofReal_one]
        · simp [w, hj]
      have hcomm := congrFun (congrFun (hU ⟨Matrix.diagonal w, hw_unit⟩) x) y
      simp only [hdiag_pow w, Matrix.mul_diagonal, Matrix.diagonal_mul] at hcomm
      have hprod_eq : ∏ i : Fin n, w (y i) = ∏ i : Fin n, w (x i) :=
        mul_left_cancel₀ hMxy (hcomm.trans (mul_comm _ _))
      have hpow_eval : ∀ f : Fin n → Fin d,
          ∏ i : Fin n, w (f i) = θ ^ (Finset.univ.filter fun i : Fin n => f i = c).card := by
        intro f
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => f i = c)]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i => f i = c), w (f i) =
            θ ^ (Finset.univ.filter fun i => f i = c).card := by
          have hc : ∏ i ∈ Finset.univ.filter (fun i => f i = c), w (f i) =
              ∏ _i ∈ Finset.univ.filter (fun i => f i = c), θ :=
            Finset.prod_congr rfl fun i hi => by
              rw [(Finset.mem_filter.mp hi).2]; simp [w]
          rw [hc, Finset.prod_const]
        have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ f i = c), w (f i) = 1 :=
          Finset.prod_eq_one fun i hi => by
            simp [w, (Finset.mem_filter.mp hi).2]
        rw [h1, h2, mul_one]
      rw [hpow_eval y, hpow_eval x] at hprod_eq
      set cx := (Finset.univ.filter fun i : Fin n => x i = c).card
      set cy := (Finset.univ.filter fun i : Fin n => y i = c).card
      have hcx_le : cx ≤ n := (Finset.card_filter_le _ _).trans (by simp)
      have hcy_le : cy ≤ n := (Finset.card_filter_le _ _).trans (by simp)
      by_contra hne
      have hexp_eq : Complex.exp (Complex.I * ((cy : ℝ) * t)) =
          Complex.exp (Complex.I * ((cx : ℝ) * t)) := by
        have h1 : θ ^ cy = Complex.exp (Complex.I * ((cy : ℝ) * t)) := by
          simp only [θ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have h2 : θ ^ cx = Complex.exp (Complex.I * ((cx : ℝ) * t)) := by
          simp only [θ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [← h1, ← h2, hprod_eq]
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
      rcases hexp_eq with ⟨k, hk⟩
      have hdiff : ((cy : ℝ) - (cx : ℝ)) * t = (k : ℝ) * (2 * Real.pi) := by
        have hIm := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_im, Complex.intCast_im, Complex.intCast_re,
          Complex.re_ofNat, Complex.im_ofNat] at hIm
        linarith
      have habs : |((cy : ℝ) - (cx : ℝ)) * t| < 1 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 : |(cy : ℝ) - (cx : ℝ)| ≤ (n : ℝ) := by
          rw [abs_le]
          constructor <;> [linarith [Nat.cast_le (α := ℝ).mpr hcx_le, Nat.cast_nonneg (α := ℝ) cy];
            linarith [Nat.cast_le (α := ℝ).mpr hcy_le, Nat.cast_nonneg (α := ℝ) cx]]
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < t from by positivity)]
        calc |(cy : ℝ) - (cx : ℝ)| * t ≤ (n : ℝ) * (1 / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ < 1 := by rw [mul_one_div, div_lt_one hpos]; linarith
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
      have hk0 : k = 0 := by
        by_contra hk_ne
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
        have hpi : (2 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
        nlinarith
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hdiff
      have ht_ne : t ≠ 0 := by positivity
      have hsub0 : (cy : ℝ) - (cx : ℝ) = 0 := (mul_eq_zero.mp hdiff).resolve_right ht_ne
      exact hne (by exact_mod_cast (sub_eq_zero.mp hsub0).symm)
    rw [hdiag_pow z]
    ext x y
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hMxy : M x y = 0
    · simp [hMxy]
    · rw [mul_comm (∏ i : Fin n, z (x i))]
      congr 1
      have hfib : ∀ f : Fin n → Fin d,
          ∏ i : Fin n, z (f i) =
            ∏ c : Fin d, z c ^ (Finset.univ.filter fun i : Fin n => f i = c).card := by
        intro f
        rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin d))) (g := f)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun c _ => ?_
        rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
          Finset.prod_const]
      rw [hfib y, hfib x]
      exact Finset.prod_congr rfl fun c _ => by rw [hcounts x y hMxy c]
  -- Step 2: SVD g = U * diagonal s * V
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary
    (g : Matrix (Fin d) (Fin d) ℂ)
  let s : Fin d → ℂ := fun i =>
    ((Matrix.toEuclideanLin (g : Matrix (Fin d) (Fin d) ℂ)).singularValues i : ℂ)
  change (g : Matrix (Fin d) (Fin d) ℂ) =
    (U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal s * (V : Matrix (Fin d) (Fin d) ℂ) at hSVD
  rw [hSVD, ← tensorPowerState_mul, ← tensorPowerState_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU U, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc M, hdiag s, Matrix.mul_assoc, hU V]
  simp only [Matrix.mul_assoc]

/-- **Keyl's resolution of identity**: `keylOp n d μ hμ = youngProj n d μ`. -/
theorem keylOp_eq_youngProj (n d : ℕ) (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    keylOp n d μ hμ = youngProj n d μ := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  have hmeas_eq : unitaryHaarProb d = TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) := rfl
  have hint : ∀ x y, Integrable (fun U => keylDensity n d μ hμ U x y) (unitaryHaarProb d) := by
    intro x y; rw [hmeas_eq]
    exact (((continuous_apply y).comp ((continuous_apply x).comp
      (continuous_keylDensity n d μ hμ)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hS : ∀ σ : Equiv.Perm (Fin n),
      keylOp n d μ hμ * permTensorMatrix n d σ = permTensorMatrix n d σ * keylOp n d μ hμ := by
    intro σ; unfold keylOp
    rw [← entrywise_integral_mul_const _ _ hint, ← entrywise_integral_const_mul _ _ hint]
    ext x y; simp only [of_apply]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have hK : keylDensity n d μ hμ U * permTensorMatrix n d σ =
        permTensorMatrix n d σ * keylDensity n d μ hμ U := by
      simp only [keylDensity, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine (Equiv.sum_comp (Equiv.mulLeft σ) _).symm.trans (Finset.sum_congr rfl fun π _ => ?_)
      have hml : (Equiv.mulLeft σ) π = σ * π := rfl
      rw [hml]
      simp only [permTensorMatrix_mul, conjTranspose_mul, Matrix.mul_assoc,
        permTensorMatrix_conjTranspose_mul, Matrix.mul_one]
    exact congrFun (congrFun hK x) y
  have hU : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      keylOp n d μ hμ * tensorPowerState n (V : Matrix (Fin d) (Fin d) ℂ) =
        tensorPowerState n (V : Matrix (Fin d) (Fin d) ℂ) * keylOp n d μ hμ := by
    intro V
    have hconj : tensorPowerState n (V : Matrix (Fin d) (Fin d) ℂ) * keylOp n d μ hμ *
        (tensorPowerState n (V : Matrix (Fin d) (Fin d) ℂ))ᴴ = keylOp n d μ hμ := by
      unfold keylOp
      have hintL : ∀ x y, Integrable (fun U =>
          (tensorPowerState n (V : Matrix (Fin d) (Fin d) ℂ) * keylDensity n d μ hμ U) x y)
          (unitaryHaarProb d) := fun x y => by
        simp only [Matrix.mul_apply]
        exact MeasureTheory.integrable_finsetSum _ fun k _ => (hint k y).const_mul _
      rw [← entrywise_integral_const_mul _ _ hint, ← entrywise_integral_mul_const _ _ hintL]
      have hshift : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          tensorPowerState n (V : Matrix (Fin d) (Fin d) ℂ) * keylDensity n d μ hμ U *
            (tensorPowerState n (V : Matrix (Fin d) (Fin d) ℂ))ᴴ =
          keylDensity n d μ hμ (V * U) := fun U => by
        simp only [keylDensity, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun π _ => ?_
        have hcomm1 := commute_permTensorMatrix_tensorPowerState n d π
          (V : Matrix (Fin d) (Fin d) ℂ)
        have hcomm2 := commute_permTensorMatrix_tensorPowerState n d π⁻¹
          (V : Matrix (Fin d) (Fin d) ℂ)ᴴ
        simp only [Submonoid.coe_mul, ← tensorPowerState_mul, conjTranspose_mul,
          permTensorMatrix_conjTranspose, tensorPowerState_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (tensorPowerState n (V : Matrix (Fin d) (Fin d) ℂ))
          (permTensorMatrix n d π), ← hcomm1]
        simp only [Matrix.mul_assoc]; congr 4; rw [hcomm2]
      ext x y; simp only [of_apply]
      have hshift_xy : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          (tensorPowerState n (V : Matrix (Fin d) (Fin d) ℂ) * keylDensity n d μ hμ U *
            (tensorPowerState n (V : Matrix (Fin d) (Fin d) ℂ))ᴴ) x y =
          keylDensity n d μ hμ (V * U) x y := fun U => congrFun (congrFun (hshift U) x) y
      simp_rw [hshift_xy, hmeas_eq]
      exact MeasureTheory.integral_mul_left_eq_self (fun U => keylDensity n d μ hμ U x y) V
    have hV' : (V : Matrix (Fin d) (Fin d) ℂ)ᴴ * (V : Matrix (Fin d) (Fin d) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V.2
    conv_lhs => rw [← hconj]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, tensorPowerState_conjTranspose, tensorPowerState_mul,
      hV', tensorPowerState_one, Matrix.mul_one]
  have hG := commute_tensorPowerState_GL_of_unitary (keylOp n d μ hμ) hU
  have habsorb : youngProj n d μ * keylOp n d μ hμ * youngProj n d μ = keylOp n d μ hμ := by
    unfold keylOp
    have hintL : ∀ x y, Integrable (fun U =>
        (youngProj n d μ * keylDensity n d μ hμ U) x y) (unitaryHaarProb d) := fun x y => by
      simp only [Matrix.mul_apply]
      exact MeasureTheory.integrable_finsetSum _ fun k _ => (hint k y).const_mul _
    rw [← entrywise_integral_const_mul _ _ hint, ← entrywise_integral_mul_const _ _ hintL]
    ext x y; simp only [of_apply]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have hK : youngProj n d μ * keylDensity n d μ hμ U * youngProj n d μ =
        keylDensity n d μ hμ U := by
      simp only [keylDensity, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun π _ => ?_
      set W := permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ)
      have hcommW : youngProj n d μ * W = W * youngProj n d μ := by
        dsimp only [W]
        rw [← Matrix.mul_assoc, commute_youngProj_permTensorMatrix, Matrix.mul_assoc,
          commute_youngProj_tensorPowerState, ← Matrix.mul_assoc]
      have hcommWh : Wᴴ * youngProj n d μ = youngProj n d μ * Wᴴ := by
        have h := congrArg Matrix.conjTranspose hcommW
        rwa [conjTranspose_mul (youngProj n d μ) W, conjTranspose_mul W (youngProj n d μ),
          (isHermitian_youngProj n d μ).eq] at h
      calc youngProj n d μ * (W * slaterProj n d μ hμ * Wᴴ) * youngProj n d μ
          = (youngProj n d μ * W) * slaterProj n d μ hμ * (Wᴴ * youngProj n d μ) := by
            simp only [Matrix.mul_assoc]
        _ = W * (youngProj n d μ * slaterProj n d μ hμ * youngProj n d μ) * Wᴴ := by
            rw [hcommW, hcommWh]; simp only [Matrix.mul_assoc]
        _ = W * slaterProj n d μ hμ * Wᴴ := by
            rw [youngProj_mul_slaterProj, slaterProj_mul_youngProj]
    exact congrFun (congrFun hK x) y
  -- 5. Apply Schur's lemma on range(youngProj n d μ) and compare traces
  obtain ⟨c, hc⟩ := youngProj_mul_commuting_mul_youngProj μ hμ (keylOp n d μ hμ) hS hG
  rw [habsorb] at hc
  have htr_lhs : (keylOp n d μ hμ).trace = ((spechtDim μ * weylDim d μ : ℕ) : ℂ) := by
    rw [keylOp, trace_entrywise_integral _ hint]
    simp_rw [trace_keylDensity, hmeas_eq]
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have htr_rhs : (c • youngProj n d μ).trace = c * ((spechtDim μ * weylDim d μ : ℕ) : ℂ) := by
    rw [trace_smul, smul_eq_mul, trace_youngProj]
    push_cast; rfl
  have hdim_pos : 0 < spechtDim μ * weylDim d μ :=
    Nat.mul_pos (spechtDim_pos μ) (weylDim_pos d μ hμ)
  have hdim_ne : ((spechtDim μ * weylDim d μ : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hdim_pos.ne'
  have hc1 : c = 1 := by
    have htr := (congrArg Matrix.trace hc).symm
    rw [htr_lhs, htr_rhs] at htr
    exact mul_right_cancel₀ hdim_ne (by simpa using htr)
  rw [hc, hc1, one_smul]

end KeylPOVM

end

end Papers.arxiv_2209_02240
