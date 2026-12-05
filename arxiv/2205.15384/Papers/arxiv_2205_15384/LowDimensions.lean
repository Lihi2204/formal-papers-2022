module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Tlyustangelov, "Proper symmetries of
   3-dimensional continued fractions", arXiv:2205.15384, https://arxiv.org/abs/2205.15384.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15384.HyperbolicOperators

import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Algebraic Continued Fractions and Symmetry Groups

This module formalizes algebraic multidimensional continued fractions (`\mathfrak{A}_{n-1}`), the
irrationality and interior geometry of their Klein sails, their symmetry groups `Sym_ℤ(CF(A))`, and
the bijective correspondence between symmetries and line permutations (Equation (1),
) from Section 1 of I. A. Tlyustangelov,
*Proper symmetries of 3-dimensional continued fractions* (`arXiv:2205.15384v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2205_15384.IsAlgebraicCF`: algebraic continued fraction associated with a
  hyperbolic operator `A ∈ GLₙ(ℤ)` (`𝔘_{n-1}`).
* `Papers.arxiv_2205_15384.symGroup`: the symmetry group `Sym_ℤ(CF(l))`.
* `Papers.arxiv_2205_15384.isIrrationalSimplicialCone_of_eigenspaceFamily`,
  `Papers.arxiv_2205_15384.kleinSail_subset_interior_of_isIrrational`, and
  `Papers.arxiv_2205_15384.exists_mem_kleinSail_of_interior_ray`: irrationality of cones of an
  algebraic continued fraction and intersection of every interior ray with the Klein sail.
* `Papers.arxiv_2205_15384.existsUnique_perm_of_mem_symGroup`,
  `Papers.arxiv_2205_15384.permOfSym`, `Papers.arxiv_2205_15384.mem_symGroup_iff_exists_perm`,
  and `Papers.arxiv_2205_15384.permOfSymHom`: unique line permutation `σ_G` induced by a symmetry
  and its converse (Equation (1), ).

## Source correspondence

* Section 1, Definition 2 and Equation (1), lines 178–193:
  `IsAlgebraicCF`, `symGroup`, `existsUnique_perm_of_mem_symGroup`, `permOfSym`,
  `mem_symGroup_iff_exists_perm`, `permOfSymHom`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2205_15384

/-! ### Algebraic continued fractions, symmetries, and Equation (1) -/

/-- A continued fraction `continuedFraction l` is algebraic (`∈ 𝔘_{n-1}`) if `l` is an eigenspace
family of some hyperbolic operator `A ∈ GLₙ(ℤ)`. -/
def IsAlgebraicCF {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin n) ℤ, IsHyperbolicGL A ∧ IsEigenspaceFamily A l

/-- Unfolding lemma for `IsAlgebraicCF`. -/
theorem isAlgebraicCF_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    IsAlgebraicCF l =
      (∃ A : Matrix.GeneralLinearGroup (Fin n) ℤ, IsHyperbolicGL A ∧ IsEigenspaceFamily A l) :=
  rfl

/-- Characterization of `IsAlgebraicCF`. -/
@[simp, grind =]
theorem isAlgebraicCF_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)} :
    IsAlgebraicCF l ↔
      ∃ A : Matrix.GeneralLinearGroup (Fin n) ℤ, IsHyperbolicGL A ∧ IsEigenspaceFamily A l :=
  Iff.rfl

/-- `IsAlgebraicCF` is invariant under index permutations. -/
theorem isAlgebraicCF_comp_perm_iff {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) :
    IsAlgebraicCF (l ∘ σ) ↔ IsAlgebraicCF l := by
  constructor
  · rintro ⟨A, hA, hl⟩
    refine ⟨A, hA, ?_⟩
    simpa [Function.comp_def] using hl.comp_perm σ.symm
  · rintro ⟨A, hA, hl⟩
    exact ⟨A, hA, hl.comp_perm σ⟩

/-- `IsAlgebraicCF` is invariant under `GLₙ(ℤ)` coordinate transformations. -/
theorem isAlgebraicCF_mapLineFamily_iff {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    IsAlgebraicCF (mapLineFamily G l) ↔ IsAlgebraicCF l := by
  constructor
  · rintro ⟨A, hA, hl⟩
    refine ⟨G⁻¹ * A * G, ?_, ?_⟩
    · simpa [mul_assoc] using isHyperbolicGL_conj hA G⁻¹
    · simpa [mul_assoc, ← mapLineFamily_mul] using hl.map_glLinearEquiv G⁻¹
  · rintro ⟨A, hA, hl⟩
    exact ⟨G * A * G⁻¹, isHyperbolicGL_conj hA G, hl.map_glLinearEquiv G⟩

/-- The symmetry group `Sym_ℤ(CF(l))` of matrices `G ∈ GLₙ(ℤ)` preserving the continued fraction
`continuedFraction l`. -/
def symGroup {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ) where
  carrier := { G | glLinearEquiv G '' continuedFraction l = continuedFraction l }
  one_mem' := by simp
  mul_mem' := by
    intro G₁ G₂ h₁ h₂
    change glLinearEquiv (G₁ * G₂) '' continuedFraction l = continuedFraction l
    have hcomp : (glLinearEquiv (G₁ * G₂) : (Fin n → ℝ) → (Fin n → ℝ)) =
        glLinearEquiv G₁ ∘ glLinearEquiv G₂ := by
      ext x i
      exact congr_fun (glLinearEquiv_mul_apply G₁ G₂ x) i
    rw [show (⇑(glLinearEquiv (G₁ * G₂))) = glLinearEquiv G₁ ∘ glLinearEquiv G₂ from hcomp,
      Set.image_comp]
    have h₂' : glLinearEquiv G₂ '' continuedFraction l = continuedFraction l := h₂
    have h₁' : glLinearEquiv G₁ '' continuedFraction l = continuedFraction l := h₁
    rw [h₂', h₁']
  inv_mem' := by
    intro G hG
    change glLinearEquiv G⁻¹ '' continuedFraction l = continuedFraction l
    have hinv : glLinearEquiv G⁻¹ '' (glLinearEquiv G '' continuedFraction l) =
        continuedFraction l := by
      rw [← Set.image_comp]
      have hid : (glLinearEquiv G⁻¹ ∘ glLinearEquiv G) = id := by
        ext x i
        change glLinearEquiv G⁻¹ (glLinearEquiv G x) i = x i
        rw [← glLinearEquiv_mul_apply, inv_mul_cancel, glLinearEquiv_one]
        rfl
      rw [hid, Set.image_id]
    have hG' : glLinearEquiv G '' continuedFraction l = continuedFraction l := hG
    rw [hG'] at hinv
    exact hinv

/-- Membership in `symGroup l`. -/
@[simp, grind =]
theorem mem_symGroup_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    G ∈ symGroup l ↔ glLinearEquiv G '' continuedFraction l = continuedFraction l :=
  Iff.rfl

/-- `symGroup l` is invariant under permuting the line family `l`. -/
@[simp, grind =]
theorem symGroup_comp_perm {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) :
    symGroup (l ∘ σ) = symGroup l := by
  ext G
  simp

private theorem mem_span_eigenvector_hyperplane_eq_zero {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ} (hA : IsHyperbolicGL A)
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsEigenspaceFamily A l)
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (hb : ∀ i, b i ∈ l i)
    (j : Fin n) (z : Fin n → ℤ)
    (hz : intCastVec z ∈ Submodule.span ℝ (b '' {i | i ≠ j})) :
    z = 0 := by
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.1.map (Int.cast : ℤ → ℚ)
  let fQ : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Matrix.mulVecLin AQ
  let H : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (b '' {i | i ≠ j})
  let W : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { u : Fin n → ℚ | (fun k ↦ (u k : ℝ)) ∈ H }
      zero_mem' := by
        change (fun k ↦ ((0 : ℚ) : ℝ)) ∈ H
        have hzero : (fun _ : Fin n ↦ ((0 : ℚ) : ℝ)) = 0 := by ext k; simp
        rw [hzero]
        exact Submodule.zero_mem H
      add_mem' := fun {u₁ u₂} h₁ h₂ ↦ by
        change (fun k ↦ ((u₁ k + u₂ k : ℚ) : ℝ)) ∈ H
        simpa [Rat.cast_add, Pi.add_def] using Submodule.add_mem H h₁ h₂
      smul_mem' := fun c {u} hu ↦ by
        change (fun k ↦ ((c * u k : ℚ) : ℝ)) ∈ H
        have hsm : (fun k ↦ ((c * u k : ℚ) : ℝ)) = (c : ℝ) • (fun k ↦ (u k : ℝ)) := by
          ext k; simp
        rw [hsm]
        exact Submodule.smul_mem H (c : ℝ) hu }
  have hH_inv : ∀ x ∈ H, glLinearEquiv A x ∈ H := by
    intro x hx
    rw [Submodule.mem_span_image_iff_exists_fun] at hx
    rcases hx with ⟨c, hc_supp, ⟨w, rfl⟩⟩
    rw [map_sum]
    refine Submodule.sum_mem H fun i _ ↦ ?_
    have hl_fam := isEigenspaceFamily_iff.mp hl
    have hbi_inv : glLinearEquiv A (b i.1) ∈ l i.1 := hl_fam.2 i.1 (b i.1) (hb i.1)
    have hbi_ne : b i.1 ≠ 0 := b.ne_zero i.1
    have hspan_i : Submodule.span ℝ {b i.1} = l i.1 :=
      span_singleton_eq_of_finrank_eq_one ((isSpanningLineFamily_iff.mp hl_fam.1).1 i.1)
        (hb i.1) hbi_ne
    rw [← hspan_i, Submodule.mem_span_singleton] at hbi_inv
    rcases hbi_inv with ⟨μ, hμ⟩
    rw [map_smul, ← hμ, smul_smul]
    exact Submodule.smul_mem H _ (Submodule.subset_span ⟨i.1, hc_supp i.2, rfl⟩)
  have hWinv : ∀ u ∈ W, fQ u ∈ W := by
    intro u hu
    change (fun k ↦ ((AQ *ᵥ u) k : ℝ)) ∈ H
    have hcast : (fun k ↦ ((AQ *ᵥ u) k : ℝ)) = glLinearEquiv A (fun k ↦ (u k : ℝ)) := by
      ext k
      simp [AQ, glLinearEquiv_apply, Matrix.mulVec, dotProduct]
    rw [hcast]
    exact hH_inv _ hu
  have hW_bot_or_top : W = ⊥ ∨ W = ⊤ := by
    let fW : W →ₗ[ℚ] W := fQ.restrict hWinv
    let g := LinearMap.charpoly fW
    let p := LinearMap.charpoly fQ
    have hp_irr : Irreducible p := by
      have hp_eq : p = AQ.charpoly := by simp [p, fQ]
      rw [hp_eq]
      exact (isHyperbolicGL_iff.mp hA).1
    have hdvd_or_cop : p ∣ g ∨ IsCoprime g p := by
      by_cases hdv : p ∣ g
      · exact Or.inl hdv
      · exact Or.inr ((hp_irr.coprime_iff_not_dvd.mpr hdv).symm)
    rcases hdvd_or_cop with hdvd | hcop
    · right
      have hp_deg : p.natDegree = n := by
        have hp_eq : p = AQ.charpoly := by simp [p, fQ]
        rw [hp_eq]
        simp
      have hg_deg : g.natDegree = Module.finrank ℚ W := LinearMap.charpoly_natDegree fW
      have hg_ne : g ≠ 0 := (LinearMap.charpoly_monic fW).ne_zero
      have hdeg_le : n ≤ Module.finrank ℚ W := by
        have h1 : p.natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hdvd hg_ne
        omega
      have hfin_le : Module.finrank ℚ W ≤ n := by
        have h1 : Module.finrank ℚ W ≤ Module.finrank ℚ (Fin n → ℚ) := Submodule.finrank_le W
        simpa [Module.finrank_fin_fun] using h1
      apply Submodule.eq_top_of_finrank_eq
      have hfin_eq_n : Module.finrank ℚ (Fin n → ℚ) = n := Module.finrank_fin_fun ℚ
      omega
    · left
      rw [Submodule.eq_bot_iff]
      intro w hw
      rcases hcop with ⟨a, b_p, hab⟩
      have hsub_zero : (Polynomial.aeval fQ g) w = 0 := by
        have h1 : ∀ k : ℕ, (fQ ^ k) w = ((fW ^ k) ⟨w, hw⟩).1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hkQ : (fQ ^ (k + 1)) w = fQ ((fQ ^ k) w) := by
              rw [pow_succ', mul_apply_eq_comp]
            have hkW : (fW ^ (k + 1)) ⟨w, hw⟩ = fW ((fW ^ k) ⟨w, hw⟩) := by
              rw [pow_succ', mul_apply_eq_comp]
            rw [hkQ, hkW, ih]
            rfl
        have hpoly : ∀ q : Polynomial ℚ, (Polynomial.aeval fQ q) w =
            ((Polynomial.aeval fW q) ⟨w, hw⟩).1 := by
          intro q
          rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
            Submodule.coe_smul_of_tower]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [h1 k]
        rw [hpoly g, LinearMap.aeval_self_charpoly fW]
        rfl
      have hp_zero : (Polynomial.aeval fQ p) w = 0 := by
        rw [LinearMap.aeval_self_charpoly fQ]
        rfl
      have h1 := congr_arg (fun T : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) ↦ T w)
        (congr_arg (Polynomial.aeval fQ) hab)
      rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
        mul_apply_eq_comp, one_apply_eq_self, hsub_zero, hp_zero, map_zero, map_zero,
        add_zero] at h1
      exact h1.symm
  rcases hW_bot_or_top with hbot | htop
  · have hzW : (fun k ↦ (z k : ℚ)) ∈ W := by
      change (fun k ↦ ((z k : ℚ) : ℝ)) ∈ H
      have heq : (fun k ↦ ((z k : ℚ) : ℝ)) = intCastVec z := by
        ext k; simp [intCastVec_apply]
      rw [heq]
      exact hz
    rw [hbot, Submodule.mem_bot] at hzW
    ext k
    exact Int.cast_injective (congr_fun hzW k)
  · exfalso
    have hstd : ∀ k : Fin n, Pi.single k (1 : ℝ) ∈ H := by
      intro k
      let ek : Fin n → ℚ := fun i ↦ if i = k then 1 else 0
      have hek : ek ∈ W := by rw [htop]; trivial
      have hek' : (fun i ↦ (ek i : ℝ)) ∈ H := hek
      convert hek' using 1
      ext i
      by_cases hik : i = k <;> simp [ek, hik]
    have hH_top : H = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x = ∑ k : Fin n, x k • Pi.single k (1 : ℝ) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hx]
      exact Submodule.sum_mem H fun k _ ↦ Submodule.smul_mem H _ (hstd k)
    have hbj_mem : b j ∈ H := by rw [hH_top]; trivial
    rw [Submodule.mem_span_image_iff_exists_fun] at hbj_mem
    rcases hbj_mem with ⟨c, hc_supp, ⟨w, hc⟩⟩
    have hrepr := congr_arg (fun y ↦ (b.repr y) j) hc
    rw [map_sum] at hrepr
    have hzero : (∑ i : c, (b.repr (w i • b i.1)) j) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
      have hij : i.1 ≠ j := hc_supp i.2
      simp [hij]
    have hsum_apply : ((∑ i : c, b.repr (w i • b i.1)) : Fin n →₀ ℝ) j =
        ∑ i : c, (b.repr (w i • b i.1)) j := by
      induction (Finset.univ : Finset c) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
    rw [hsum_apply, hzero, b.repr_self, Finsupp.single_eq_same] at hrepr
    exact zero_ne_one hrepr

theorem isIrrationalSimplicialCone_of_eigenspaceFamily {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ} (hA : IsHyperbolicGL A)
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsEigenspaceFamily A l)
    {C : Set (Fin n → ℝ)} (hC : C ∈ simplicialCones l) :
    IsIrrationalSimplicialCone C := by
  rw [mem_simplicialCones_iff] at hC
  rcases hC with ⟨v, hv, rfl⟩
  let b := (isEigenspaceFamily_iff.mp hl).1.basisOfVectors v hv
  rw [isIrrationalSimplicialCone_iff]
  refine ⟨b, by ext x; simp [b], fun j z hz ↦ ?_⟩
  exact mem_span_eigenvector_hyperplane_eq_zero hA hl b (fun i ↦ by simpa [b] using (hv i).1) j z
    hz

private theorem isClosed_simplicialCone {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    IsClosed (simplicialCone b) := by
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := b.equivFun.toContinuousLinearEquiv
  have hcone :
      simplicialCone b = e.symm.toHomeomorph '' (Set.univ.pi fun _ : Fin n ↦ Set.Ici (0 : ℝ)) := by
    ext x
    rw [mem_simplicialCone_basis_iff]
    simp only [ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_image, Set.mem_pi, Set.mem_univ,
      Set.mem_Ici, forall_true_left]
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨c, hc, rfl⟩ i
      have hec : e (e.symm c) = c := e.apply_symm_apply c
      have hi : b.repr (e.symm c) i = c i := congr_fun hec i
      rw [hi]
      exact hc i
  rw [hcone, e.symm.toHomeomorph.isClosed_image]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Ici

private theorem exists_pos_intCastVec_mem_interior_cone {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (x : Fin n → ℝ)
    (hx : x ∈ interior (simplicialCone b)) :
    ∃ (z : Fin n → ℤ) (N : ℕ), 0 < N ∧
      intCastVec z ∈ interior (simplicialCone b) ∧
      (∀ i, b.repr ((N : ℝ)⁻¹ • intCastVec z) i ∈ Set.Ioo (b.repr x i / 2) (2 * b.repr x i)) := by
  rw [mem_interior_simplicialCone_iff] at hx
  have hcont : ∀ i, Continuous (fun y : Fin n → ℝ ↦ b.repr y i) := fun i ↦
    (LinearMap.proj i ∘ₗ b.equivFun.toLinearMap).continuous_of_finiteDimensional
  have hopen_sub : IsOpen (interior (simplicialCone b) ∩
      ⋂ i : Fin n, { y | b.repr y i ∈ Set.Ioo (b.repr x i / 2) (2 * b.repr x i) }) := by
    refine isOpen_interior.inter (isOpen_iInter_of_finite fun i ↦ ?_)
    exact isOpen_Ioo.preimage (hcont i)
  have hx_mem : x ∈ interior (simplicialCone b) ∩
      ⋂ i : Fin n, { y | b.repr y i ∈ Set.Ioo (b.repr x i / 2) (2 * b.repr x i) } := by
    refine ⟨mem_interior_simplicialCone_iff b x |>.mpr hx, Set.mem_iInter.mpr fun i ↦ ?_⟩
    exact ⟨by linarith [hx i], by linarith [hx i]⟩
  rw [Metric.isOpen_iff] at hopen_sub
  obtain ⟨δ, hδ_pos, hball⟩ := hopen_sub x hx_mem
  let N : ℕ := Nat.ceil (2 / δ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_inv_lt : (N : ℝ)⁻¹ < δ := by
    have h2δ : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have h1δ : δ⁻¹ < (N : ℝ) := by
      have h0 : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
      have h2δ' : 2 * δ⁻¹ ≤ (Nat.ceil (2 / δ) : ℝ) := by simpa [div_eq_mul_inv] using h2δ
      have hN_cast : (N : ℝ) = (Nat.ceil (2 / δ) : ℝ) + 1 := by simp [N]
      linarith
    exact inv_lt_of_inv_lt₀ hδ_pos h1δ
  let z : Fin n → ℤ := fun i ↦ Int.floor ((N : ℝ) * x i)
  have hdiff : ∀ i : Fin n, |((N : ℝ)⁻¹ • intCastVec z - x) i| ≤ (N : ℝ)⁻¹ := fun i ↦ by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply, z]
    have hfl := Int.floor_le ((N : ℝ) * x i)
    have hlt := Int.lt_floor_add_one ((N : ℝ) * x i)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h2 := mul_lt_mul_of_pos_left (by linarith : (N : ℝ) * x i - 1 < (⌊(N : ℝ) * x i⌋ : ℝ))
        (inv_pos.mpr hN_real)
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_real.ne', one_mul, mul_one] at h2
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hfl (inv_pos.mpr hN_real).le
      rw [← mul_assoc, inv_mul_cancel₀ hN_real.ne', one_mul] at h1
      have hinv_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := (inv_pos.mpr hN_real).le
      linarith
  have hnorm : ‖(N : ℝ)⁻¹ • intCastVec z - x‖ < δ := lt_of_le_of_lt
    ((pi_norm_le_iff_of_nonneg (inv_pos.mpr hN_real).le).mpr fun i ↦
      by simpa [Real.norm_eq_abs] using hdiff i)
    hN_inv_lt
  have hmem_all := hball hnorm
  have hmem_int := hmem_all.1
  have hz_int : intCastVec z ∈ interior (simplicialCone b) := by
    rw [mem_interior_simplicialCone_iff] at hmem_int ⊢
    intro i
    have hi := hmem_int i
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hN_real)).mp hi
  exact ⟨z, N, hN_pos, hz_int, fun i ↦ Set.mem_iInter.mp hmem_all.2 i⟩

private theorem kleinPolyhedron_subset_cone {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    kleinPolyhedron (simplicialCone b) ⊆ simplicialCone b := by
  rw [kleinPolyhedron_def]
  apply convexHull_min
  · exact fun x hx ↦ hx.1
  · intro x hx y hy a b' ha hb' hab
    rw [mem_simplicialCone_basis_iff] at hx hy ⊢
    intro i
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb' (hy i))

private theorem closure_kleinPolyhedron_subset_interior_of_isIrrational {n : ℕ}
    {C : Set (Fin n → ℝ)} (hC : IsIrrationalSimplicialCone C) :
    closure (kleinPolyhedron C) ⊆ interior C := by
  rw [isIrrationalSimplicialCone_iff] at hC
  rcases hC with ⟨b, rfl, hirr⟩
  intro x hx_closure
  have hx_cone : x ∈ simplicialCone b :=
    (isClosed_simplicialCone b).closure_subset_iff.mpr (kleinPolyhedron_subset_cone b) hx_closure
  have hx_cone_coord : ∀ i, 0 ≤ b.repr x i := (mem_simplicialCone_basis_iff b x).mp hx_cone
  rw [mem_interior_simplicialCone_iff]
  intro j
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i : Fin n, (LinearMap.proj i ∘ₗ b.equivFun.toLinearMap)
  have hL_apply : ∀ y, L y = ∑ i : Fin n, b.repr y i := by
    intro y
    simp only [L, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  have hL_nonneg : ∀ y ∈ simplicialCone b, 0 ≤ L y := by
    intro y hy
    rw [mem_simplicialCone_basis_iff] at hy
    rw [hL_apply]
    exact Finset.sum_nonneg fun i _ ↦ hy i
  have hB : ∃ B : ℝ, 0 < B ∧ ∀ y ∈ simplicialCone b, ‖y‖ ≤ B * L y := by
    let B : ℝ := (∑ i : Fin n, ‖b i‖) + 1
    refine ⟨B, by positivity, fun y hy ↦ ?_⟩
    rw [mem_simplicialCone_basis_iff] at hy
    have hsum : y = ∑ i, b.repr y i • b i := (b.sum_repr y).symm
    have hnorm : ‖y‖ ≤ ∑ i, b.repr y i * ‖b i‖ := by
      conv_lhs => rw [hsum]
      calc
        ‖∑ i, b.repr y i • b i‖ ≤ ∑ i, ‖b.repr y i • b i‖ := norm_sum_le _ _
        _ = ∑ i, b.repr y i * ‖b i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hy i)]
    calc
      ‖y‖ ≤ ∑ i, b.repr y i * ‖b i‖ := hnorm
      _ ≤ ∑ i, b.repr y i * B := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hy i)
        have h1 : ‖b i‖ ≤ ∑ k : Fin n, ‖b k‖ :=
          Finset.single_le_sum (fun k _ ↦ norm_nonneg (b k)) (Finset.mem_univ i)
        linarith
      _ = B * L y := by
        rw [← Finset.sum_mul, mul_comm, hL_apply]
  rcases hB with ⟨B, hB_pos, hB_le⟩
  let M : ℝ := 2 * L x + 1
  have hM_pos : 0 < M := by linarith [hL_nonneg x hx_cone]
  let S_int : Set (Fin n → ℤ) :=
    { z | intCastVec z ∈ simplicialCone b ∧ z ≠ 0 ∧ L (intCastVec z) ≤ M }
  have hS_bdd : S_int ⊆ { z : Fin n → ℤ | ∀ i, |z i| ≤ Int.ceil (B * M) } := by
    intro z hz
    have hnorm_z : ‖intCastVec z‖ ≤ B * M :=
      (hB_le _ hz.1).trans (mul_le_mul_of_nonneg_left hz.2.2 hB_pos.le)
    intro i
    have hi : |(z i : ℝ)| ≤ B * M := by
      simpa [intCastVec_apply, Real.norm_eq_abs] using
        (norm_le_pi_norm (intCastVec z) i).trans hnorm_z
    exact_mod_cast hi.trans (Int.le_ceil (B * M))
  have hS_fin : S_int.Finite := by
    let R := Int.ceil (B * M)
    have hfin_box :
        ({ z : Fin n → ℤ | ∀ i : Fin n, z i ∈ Set.Icc (-R) R } : Set (Fin n → ℤ)).Finite :=
      Set.Finite.pi' fun _ ↦ Set.finite_Icc (-R) R
    exact hfin_box.subset fun z hz i ↦ Set.mem_Icc.mpr (abs_le.mp (hS_bdd hz i))
  have hirr_pos : ∀ z ∈ S_int, 0 < b.repr (intCastVec z) j := by
    intro z hz
    have hge := (mem_simplicialCone_basis_iff b _).mp hz.1 j
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exfalso
      apply hz.2.1
      apply hirr j z
      have hsum : intCastVec z = ∑ i : Fin n, b.repr (intCastVec z) i • b i :=
        (b.sum_repr _).symm
      rw [hsum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        rw [← heq, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hij, rfl⟩)
  let S_real : Set (Fin n → ℝ) := intCastVec '' S_int
  have hS_real_fin : S_real.Finite := hS_fin.image intCastVec
  obtain ⟨δ, hδ_pos, hδ_min⟩ :
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S_real, δ ≤ b.repr y j := by
    by_cases hne : S_real.Nonempty
    · let fs := hS_real_fin.toFinset
      have hfs_ne : fs.Nonempty := by simpa [fs] using hne
      let δ := fs.inf' hfs_ne (fun y ↦ b.repr y j)
      refine ⟨δ, (Finset.lt_inf'_iff hfs_ne).mpr fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [Set.Finite.mem_toFinset] at hy
        rcases hy with ⟨z, hz, rfl⟩
        exact hirr_pos z hz
      · exact Finset.inf'_le _ (hS_real_fin.mem_toFinset.mpr hy)
    · refine ⟨1, zero_lt_one, fun y hy ↦ (hne ⟨y, hy⟩).elim⟩
  let Φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj j ∘ₗ b.equivFun.toLinearMap) + (δ / M) • L
  have hΦ_ge : ∀ y ∈ kleinPolyhedron (simplicialCone b), δ ≤ Φ y := by
    intro y hy
    rw [kleinPolyhedron_def] at hy
    have hconv : Convex ℝ { y : Fin n → ℝ | δ ≤ Φ y } := (convex_Ici δ).linear_preimage Φ
    have hsub : { y ∈ simplicialCone b | (∃ z : Fin n → ℤ, y = intCastVec z) ∧ y ≠ 0 } ⊆
        { y : Fin n → ℝ | δ ≤ Φ y } := by
      rintro y ⟨hyC, ⟨z, rfl⟩, hz0⟩
      change δ ≤ b.repr (intCastVec z) j + (δ / M) * L (intCastVec z)
      by_cases hLM : L (intCastVec z) ≤ M
      · have hzS : z ∈ S_int := ⟨hyC, fun h0 ↦ hz0 (by simp [h0]), hLM⟩
        have h1 : δ ≤ b.repr (intCastVec z) j := hδ_min _ ⟨z, hzS, rfl⟩
        have h2 : 0 ≤ (δ / M) * L (intCastVec z) :=
          mul_nonneg (div_pos hδ_pos hM_pos).le (hL_nonneg _ hyC)
        linarith
      · have hgt : M < L (intCastVec z) := lt_of_not_ge hLM
        have h1 : 0 ≤ b.repr (intCastVec z) j := (mem_simplicialCone_basis_iff b _).mp hyC j
        have h2 : δ < (δ / M) * L (intCastVec z) := by
          have hmul := mul_lt_mul_of_pos_left hgt (div_pos hδ_pos hM_pos)
          have hM_eq : (δ / M) * M = δ := div_mul_cancel₀ _ hM_pos.ne'
          linarith
        linarith
    exact (convexHull_min hsub hconv) hy
  have hΦ_closed : IsClosed { y : Fin n → ℝ | δ ≤ Φ y } :=
    isClosed_Ici.preimage Φ.continuous_of_finiteDimensional
  have hxΦ : δ ≤ Φ x := hΦ_closed.closure_subset_iff.mpr hΦ_ge hx_closure
  change δ ≤ b.repr x j + (δ / M) * L x at hxΦ
  have hLx_lt : (δ / M) * L x ≤ δ / 2 := by
    have h2Lx : 2 * L x ≤ M := by simp [M]
    have h1 : (δ / M) * (2 * L x) ≤ (δ / M) * M :=
      mul_le_mul_of_nonneg_left h2Lx (div_pos hδ_pos hM_pos).le
    rw [div_mul_cancel₀ _ hM_pos.ne'] at h1
    linarith
  linarith

theorem kleinSail_subset_interior_of_isIrrational {n : ℕ}
    {C : Set (Fin n → ℝ)} (hC : IsIrrationalSimplicialCone C) :
    kleinSail C ⊆ interior C := by
  intro x hx
  rw [kleinSail_def] at hx
  exact closure_kleinPolyhedron_subset_interior_of_isIrrational hC hx.1

private theorem smul_intCastVec_mem_kleinPolyhedron_of_one_le {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) {z : Fin n → ℤ}
    (hz_cone : intCastVec z ∈ simplicialCone b) (hz_ne : z ≠ 0)
    {a : ℝ} (ha : (1 : ℝ) ≤ a) :
    a • intCastVec z ∈ kleinPolyhedron (simplicialCone b) := by
  let k : ℤ := Int.floor a
  have hk1 : (1 : ℤ) ≤ k := Int.le_floor.mpr (by exact_mod_cast ha)
  have hka : (k : ℝ) ≤ a := Int.floor_le a
  have hak1 : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  let θ : ℝ := a - (k : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr hka
  have hθ1 : θ ≤ 1 := by linarith
  have hmem_z : ∀ m : ℤ, 1 ≤ m → intCastVec (m • z) ∈ kleinPolyhedron (simplicialCone b) := by
    intro m hm
    rw [kleinPolyhedron_def]
    apply subset_convexHull
    refine ⟨?_, ⟨m • z, rfl⟩, ?_⟩
    · rw [intCastVec_smul, mem_simplicialCone_basis_iff]
      intro i
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (by exact_mod_cast (zero_le_one.trans hm))
        ((mem_simplicialCone_basis_iff b _).mp hz_cone i)
    · rw [ne_eq, intCastVec_eq_zero_iff]
      intro hmz
      have hmn : m ≠ 0 := by omega
      exact hz_ne ((smul_eq_zero.mp hmz).resolve_left hmn)
  have hcomb : a • intCastVec z =
      (1 - θ) • intCastVec (k • z) + θ • intCastVec ((k + 1) • z) := by
    simp only [intCastVec_smul, smul_smul]
    rw [← add_smul]
    congr 1
    push_cast [θ]
    ring
  have hk1_mem : intCastVec (k • z) ∈ convexHull ℝ
      { x ∈ simplicialCone b | (∃ w : Fin n → ℤ, x = intCastVec w) ∧ x ≠ 0 } := by
    rw [← kleinPolyhedron_def]
    exact hmem_z k hk1
  have hk2_mem : intCastVec ((k + 1) • z) ∈ convexHull ℝ
      { x ∈ simplicialCone b | (∃ w : Fin n → ℤ, x = intCastVec w) ∧ x ≠ 0 } := by
    rw [← kleinPolyhedron_def]
    exact hmem_z (k + 1) (by omega)
  rw [hcomb, kleinPolyhedron_def]
  exact convex_convexHull ℝ _ hk1_mem hk2_mem (sub_nonneg.mpr hθ1) hθ0 (by ring)

private theorem exists_mem_kleinPolyhedron_on_ray {n : ℕ} (hn : 0 < n)
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    {v : Fin n → ℝ} (hv : v ∈ interior (simplicialCone b)) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → t • v ∈ kleinPolyhedron (simplicialCone b) := by
  have hv_pos : ∀ i, 0 < b.repr v i := (mem_interior_simplicialCone_iff b v).mp hv
  let i₀ : Fin n := ⟨0, hn⟩
  let m₀ : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ (fun i ↦ b.repr v i)
  have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff ⟨i₀, Finset.mem_univ i₀⟩).mpr fun i _ ↦ hv_pos i
  let ρ : ℝ := m₀ / (2 * (n : ℝ))
  have hρ_pos : 0 < ρ := div_pos hm₀ (by positivity)
  let c : Fin n → ℝ := fun i ↦ b.repr v i
  let q_coord : Fin (n + 1) → (Fin n → ℝ) := fun j i ↦
    Fin.lastCases (c i - ρ) (fun k ↦ c i + if i = k then ρ else 0) j
  have hq_pos : ∀ j i, 0 < q_coord j i := by
    intro j i
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [q_coord, Fin.lastCases_last]
      have hmi : m₀ ≤ c i := Finset.inf'_le _ (Finset.mem_univ i)
      have hρ_lt : ρ < m₀ := by
        dsimp [ρ]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      linarith
    · simp only [q_coord, Fin.lastCases_castSucc]
      have hci : 0 < c i := hv_pos i
      split_ifs <;> positivity
  have hq_cone : ∀ j : Fin (n + 1), b.equivFun.symm (q_coord j) ∈ interior (simplicialCone b) := by
    intro j
    rw [mem_interior_simplicialCone_iff]
    intro i
    change b.equivFun (b.equivFun.symm (q_coord j)) i > 0
    rw [b.equivFun.apply_symm_apply]
    exact hq_pos j i
  let M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun r j ↦
    Fin.lastCases 1 (fun i ↦ (q_coord j i - c i) / ρ) r
  have hM₀_mul : ∀ r : Fin (n + 1),
      (M₀ *ᵥ (fun _ : Fin (n + 1) ↦ (1 : ℝ) / (n + 1 : ℝ))) r =
        if r = Fin.last n then 1 else 0 := by
    intro r
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simp only [Matrix.mulVec, dotProduct, M₀, Fin.lastCases_last, ↓reduceIte]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]
    · simp only [Matrix.mulVec, dotProduct, M₀, Fin.lastCases_castSucc,
        Fin.castSucc_ne_last, ↓reduceIte]
      rw [Fin.sum_univ_castSucc]
      change ∑ k : Fin n, ((q_coord k.castSucc i - c i) / ρ) * (1 / ((n : ℝ) + 1)) +
          ((q_coord (Fin.last n) i - c i) / ρ) * (1 / ((n : ℝ) + 1)) = 0
      have hsum_cast :
          ∑ k : Fin n, (q_coord k.castSucc i - c i) / ρ * (1 / ((n : ℝ) + 1)) =
            (1 : ℝ) / ((n : ℝ) + 1) := by
        have h1 : ∀ k : Fin n, (q_coord k.castSucc i - c i) / ρ =
            if i = k then (1 : ℝ) else 0 := by
          intro k
          simp only [q_coord, Fin.lastCases_castSucc, add_sub_cancel_left]
          split_ifs
          · exact div_self hρ_pos.ne'
          · simp
        simp_rw [h1]
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm]) (by simp)]
        simp
      have hlast : (q_coord (Fin.last n) i - c i) / ρ * (1 / ((n : ℝ) + 1)) =
          -(1 / ((n : ℝ) + 1)) := by
        simp only [q_coord, Fin.lastCases_last, sub_sub_cancel_left, neg_div,
          div_self hρ_pos.ne']
        ring
      rw [hsum_cast, hlast]
      ring
  have hM₀_ker : ∀ u : Fin (n + 1) → ℝ, M₀ *ᵥ u = 0 → u = 0 := by
    intro u hu
    have hsum_u : ∑ j : Fin (n + 1), u j = 0 := by
      have hl := congr_fun hu (Fin.last n)
      simpa [Matrix.mulVec, dotProduct, M₀] using hl
    have hu_cast : ∀ i : Fin n, u i.castSucc - u (Fin.last n) = 0 := by
      intro i
      have hi := congr_fun hu i.castSucc
      simp only [Matrix.mulVec, dotProduct, M₀, Fin.lastCases_castSucc, Fin.sum_univ_castSucc,
        Pi.zero_apply] at hi
      change ∑ k : Fin n, ((q_coord k.castSucc i - c i) / ρ) * u k.castSucc +
          ((q_coord (Fin.last n) i - c i) / ρ) * u (Fin.last n) = 0 at hi
      have h1 : ∀ k : Fin n, (q_coord k.castSucc i - c i) / ρ =
          if i = k then (1 : ℝ) else 0 := by
        intro k
        simp only [q_coord, Fin.lastCases_castSucc, add_sub_cancel_left]
        split_ifs
        · exact div_self hρ_pos.ne'
        · simp
      simp_rw [h1] at hi
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm]) (by simp)] at hi
      simp only [↓reduceIte, q_coord, Fin.lastCases_last, sub_sub_cancel_left, neg_div,
        div_self hρ_pos.ne', one_mul, neg_mul] at hi
      linarith
    have hu_last : u (Fin.last n) = 0 := by
      rw [Fin.sum_univ_castSucc] at hsum_u
      have hsum_eq : ∑ k : Fin n, u k.castSucc = (n : ℝ) * u (Fin.last n) := by
        calc
          ∑ k : Fin n, u k.castSucc = ∑ _k : Fin n, u (Fin.last n) :=
            Finset.sum_congr rfl fun k _ ↦ sub_eq_zero.mp (hu_cast k)
          _ = (n : ℝ) * u (Fin.last n) := by simp
      rw [hsum_eq] at hsum_u
      have hfac : ((n : ℝ) + 1) * u (Fin.last n) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (by positivity)
    ext j
    refine Fin.lastCases hu_last (fun k ↦ ?_) j
    have hk : u k.castSucc - u (Fin.last n) = 0 := hu_cast k
    change u k.castSucc = 0
    linarith
  have hM₀_det : M₀.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hu0 (hM₀_ker u hu)
  let e_last : Fin (n + 1) → ℝ := fun r ↦ if r = Fin.last n then 1 else 0
  have hlam₀ : (M₀.det)⁻¹ • (M₀.adjugate *ᵥ e_last) =
      (fun _ : Fin (n + 1) ↦ (1 : ℝ) / (n + 1 : ℝ)) := by
    have hinv : M₀ *ᵥ ((M₀.det)⁻¹ • (M₀.adjugate *ᵥ e_last)) = e_last := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hM₀_det, one_smul]
    have hdiff : M₀ *ᵥ ((M₀.det)⁻¹ • (M₀.adjugate *ᵥ e_last) -
        (fun _ : Fin (n + 1) ↦ (1 : ℝ) / (n + 1 : ℝ))) = 0 := by
      rw [Matrix.mulVec_sub, hinv]
      ext r
      change e_last r - (M₀ *ᵥ (fun _ : Fin (n + 1) ↦ (1 : ℝ) / (n + 1 : ℝ))) r = 0
      rw [hM₀_mul r, sub_eq_zero]
    exact sub_eq_zero.mp (hM₀_ker _ hdiff)
  let F_det : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → ℝ := fun M ↦ M.det
  let F_adj : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → ℝ :=
    fun j M ↦ (M.adjugate *ᵥ e_last) j
  have hcont_det : Continuous F_det := continuous_id.matrix_det
  have hcont_adj : ∀ j, Continuous (F_adj j) := fun j ↦ by
    change Continuous (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦
      ∑ r, M.adjugate j r * e_last r)
    refine Finset.induction_on (Finset.univ : Finset (Fin (n + 1))) ?_ fun a s ha ih ↦ ?_
    · simp only [Finset.sum_empty]
      exact continuous_const
    · simp_rw [Finset.sum_insert ha]
      exact Continuous.add (Continuous.mul
        ((continuous_apply_apply j a).comp continuous_id.matrix_adjugate) continuous_const) ih
  let U_mat : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    { M | M.det ≠ 0 } ∩
      ⋂ j : Fin (n + 1), { M | 0 < F_det M * F_adj j M }
  have hU_open : IsOpen U_mat := by
    refine (isOpen_compl_singleton.preimage hcont_det).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (hcont_det.mul (hcont_adj j)))
  have hM₀_mem : M₀ ∈ U_mat := by
    refine ⟨hM₀_det, Set.mem_iInter.mpr fun j ↦ ?_⟩
    have hj : (M₀.det)⁻¹ * F_adj j M₀ = (1 : ℝ) / (n + 1 : ℝ) := by
      simpa [F_adj] using congr_fun hlam₀ j
    have hpos : 0 < (M₀.det)⁻¹ * F_adj j M₀ := by rw [hj]; positivity
    change 0 < F_det M₀ * F_adj j M₀
    have hmul : F_det M₀ * F_adj j M₀ = (M₀.det ^ 2) * ((M₀.det)⁻¹ * F_adj j M₀) := by
      change M₀.det * F_adj j M₀ = (M₀.det ^ 2) * ((M₀.det)⁻¹ * F_adj j M₀)
      field_simp [hM₀_det]
    rw [hmul]
    exact mul_pos (sq_pos_of_ne_zero hM₀_det) hpos
  let matOfPts : (Fin (n + 1) → (Fin n → ℝ)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun pts r j ↦ Fin.lastCases 1 (fun i ↦ (pts j i - c i) / ρ) r
  have hcont_mat : Continuous matOfPts := by
    refine continuous_pi fun r ↦ continuous_pi fun j ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simp only [matOfPts, Fin.lastCases_last]
      exact continuous_const
    · simp only [matOfPts, Fin.lastCases_castSucc]
      have hcoord : Continuous (fun pts : Fin (n + 1) → (Fin n → ℝ) ↦ pts j i) :=
        (continuous_apply i).comp (continuous_apply j)
      exact (hcoord.sub continuous_const).div_const ρ
  have hmat_open : IsOpen (matOfPts ⁻¹' U_mat) := hU_open.preimage hcont_mat
  have hq_mem : q_coord ∈ matOfPts ⁻¹' U_mat := by
    change matOfPts q_coord ∈ U_mat
    simpa [matOfPts, M₀] using hM₀_mem
  rw [Metric.isOpen_iff] at hmat_open
  obtain ⟨δ, hδ_pos, hball_pts⟩ := hmat_open q_coord hq_mem
  have happrox : ∀ j : Fin (n + 1), ∃ (z : Fin n → ℤ) (N : ℕ), 0 < N ∧
      intCastVec z ∈ interior (simplicialCone b) ∧ z ≠ 0 ∧
      (∀ i : Fin n, |b.repr ((N : ℝ)⁻¹ • intCastVec z) i - q_coord j i| < δ) := by
    intro j
    let qj_vec : Fin n → ℝ := b.equivFun.symm (q_coord j)
    have hqj_int : qj_vec ∈ interior (simplicialCone b) := hq_cone j
    have hcont_coord : ∀ i, Continuous (fun y : Fin n → ℝ ↦ b.repr y i) := fun i ↦
      (LinearMap.proj i ∘ₗ b.equivFun.toLinearMap).continuous_of_finiteDimensional
    have hopen_j : IsOpen (interior (simplicialCone b) ∩
        ⋂ i : Fin n, { y | |b.repr y i - q_coord j i| < δ }) := by
      refine isOpen_interior.inter (isOpen_iInter_of_finite fun i ↦ ?_)
      have hsub : Continuous (fun y : Fin n → ℝ ↦ |b.repr y i - q_coord j i|) :=
        ((hcont_coord i).sub continuous_const).abs
      exact isOpen_Iio.preimage hsub
    have hqj_mem : qj_vec ∈ interior (simplicialCone b) ∩
        ⋂ i : Fin n, { y | |b.repr y i - q_coord j i| < δ } := by
      refine ⟨hqj_int, Set.mem_iInter.mpr fun i ↦ ?_⟩
      change |b.repr qj_vec i - q_coord j i| < δ
      have hrep : b.repr qj_vec i = q_coord j i := by
        change b.equivFun (b.equivFun.symm (q_coord j)) i = q_coord j i
        rw [b.equivFun.apply_symm_apply]
      rw [hrep, sub_self, abs_zero]
      exact hδ_pos
    rw [Metric.isOpen_iff] at hopen_j
    obtain ⟨η, hη_pos, hball_j⟩ := hopen_j qj_vec hqj_mem
    let N : ℕ := Nat.ceil (2 / η) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hN_inv : (N : ℝ)⁻¹ < η := by
      have h2η : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
      have h1η : η⁻¹ < (N : ℝ) := by
        have h0 : 0 < η⁻¹ := inv_pos.mpr hη_pos
        have h2η' : 2 * η⁻¹ ≤ (Nat.ceil (2 / η) : ℝ) := by simpa [div_eq_mul_inv] using h2η
        have hN_cast : (N : ℝ) = (Nat.ceil (2 / η) : ℝ) + 1 := by simp [N]
        linarith
      exact inv_lt_of_inv_lt₀ hη_pos h1η
    let z : Fin n → ℤ := fun i ↦ Int.floor ((N : ℝ) * qj_vec i)
    have hdiff : ∀ i : Fin n, |((N : ℝ)⁻¹ • intCastVec z - qj_vec) i| ≤ (N : ℝ)⁻¹ := fun i ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply, z]
      have hfl := Int.floor_le ((N : ℝ) * qj_vec i)
      have hlt := Int.lt_floor_add_one ((N : ℝ) * qj_vec i)
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h2 := mul_lt_mul_of_pos_left
          (by linarith : (N : ℝ) * qj_vec i - 1 < (⌊(N : ℝ) * qj_vec i⌋ : ℝ)) (inv_pos.mpr hN_real)
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_real.ne', one_mul, mul_one] at h2
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hfl (inv_pos.mpr hN_real).le
        rw [← mul_assoc, inv_mul_cancel₀ hN_real.ne', one_mul] at h1
        have hinv_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := (inv_pos.mpr hN_real).le
        linarith
    have hnorm : ‖(N : ℝ)⁻¹ • intCastVec z - qj_vec‖ < η := lt_of_le_of_lt
      ((pi_norm_le_iff_of_nonneg (inv_pos.mpr hN_real).le).mpr fun i ↦
        by simpa [Real.norm_eq_abs] using hdiff i)
      hN_inv
    have hmem_all := hball_j hnorm
    have hmem_int := hmem_all.1
    have hz_int : intCastVec z ∈ interior (simplicialCone b) := by
      rw [mem_interior_simplicialCone_iff] at hmem_int ⊢
      intro i
      have hi := hmem_int i
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hN_real)).mp hi
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [mem_interior_simplicialCone_iff] at hz_int
      have hi := hz_int i₀
      simp [h0] at hi
    exact ⟨z, N, hN_pos, hz_int, hz_ne, fun i ↦ Set.mem_iInter.mp hmem_all.2 i⟩
  choose z_pts N_pts hN_pos hz_int hz_ne hz_close using happrox
  let q'_coord : Fin (n + 1) → (Fin n → ℝ) :=
    fun j i ↦ b.repr ((N_pts j : ℝ)⁻¹ • intCastVec (z_pts j)) i
  have hdist : dist q'_coord q_coord < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro j
    rw [dist_pi_lt_iff hδ_pos]
    intro i
    simpa [Real.dist_eq, q'_coord] using hz_close j i
  have hM'_mem : matOfPts q'_coord ∈ U_mat := hball_pts hdist
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := matOfPts q'_coord
  have hM'_det : M'.det ≠ 0 := hM'_mem.1
  let lam : Fin (n + 1) → ℝ := (M'.det)⁻¹ • (M'.adjugate *ᵥ e_last)
  have hlam_pos : ∀ j : Fin (n + 1), 0 < lam j := by
    intro j
    have hmul : 0 < F_det M' * F_adj j M' := Set.mem_iInter.mp hM'_mem.2 j
    have hdiv : lam j = (F_det M' * F_adj j M') / (M'.det ^ 2) := by
      change (M'.det)⁻¹ * F_adj j M' = (M'.det * F_adj j M') / (M'.det ^ 2)
      field_simp [hM'_det]
    rw [hdiv]
    exact div_pos hmul (sq_pos_of_ne_zero hM'_det)
  have hM'_mul : M' *ᵥ lam = e_last := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hM'_det, one_smul]
  have hlam_sum : ∑ j : Fin (n + 1), lam j = 1 := by
    have hl := congr_fun hM'_mul (Fin.last n)
    simpa [Matrix.mulVec, dotProduct, M', matOfPts, e_last] using hl
  have hlam_coord : ∀ i : Fin n, ∑ j : Fin (n + 1), lam j * q'_coord j i = c i := by
    intro i
    have hi := congr_fun hM'_mul i.castSucc
    simp only [Matrix.mulVec, dotProduct, M', matOfPts, Fin.lastCases_castSucc, e_last,
      Fin.castSucc_ne_last, ↓reduceIte] at hi
    have hzero : ∑ j : Fin (n + 1), lam j * (q'_coord j i - c i) = 0 := by
      have hmul := congr_arg (· * ρ) hi
      rw [zero_mul, Finset.sum_mul] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_right_comm, div_mul_cancel₀ _ hρ_pos.ne', mul_comm]
    have hsplit :
        ∑ j : Fin (n + 1), lam j * (q'_coord j i - c i) =
          (∑ j : Fin (n + 1), lam j * q'_coord j i) - (∑ j : Fin (n + 1), lam j) * c i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsplit, hlam_sum, one_mul, sub_eq_zero] at hzero
    exact hzero
  have hv_comb : v = ∑ j : Fin (n + 1), lam j • ((N_pts j : ℝ)⁻¹ • intCastVec (z_pts j)) := by
    apply b.repr.injective
    ext i
    rw [map_sum]
    have hrep_sum : (∑ j : Fin (n + 1), b.repr (lam j • ((N_pts j : ℝ)⁻¹ •
        intCastVec (z_pts j)))) i =
        ∑ j : Fin (n + 1), lam j * q'_coord j i := by
      induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih,
          map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact (hlam_coord i).symm.trans hrep_sum.symm
  let T : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun j ↦ (N_pts j : ℝ))
  have hT_pos : 0 < T := by
    have h0 : (0 : ℝ) < (N_pts 0 : ℝ) := by exact_mod_cast hN_pos 0
    exact lt_of_lt_of_le h0 (Finset.le_sup' (fun j ↦ (N_pts j : ℝ)) (Finset.mem_univ 0))
  refine ⟨T, hT_pos, fun t ht ↦ ?_⟩
  have hmem_j : ∀ j : Fin (n + 1),
      (t * (N_pts j : ℝ)⁻¹) • intCastVec (z_pts j) ∈ kleinPolyhedron (simplicialCone b) := by
    intro j
    have hj_cone : intCastVec (z_pts j) ∈ simplicialCone b := interior_subset (hz_int j)
    have hN_le : (N_pts j : ℝ) ≤ T := Finset.le_sup' (fun j ↦ (N_pts j : ℝ)) (Finset.mem_univ j)
    have hNj_pos : (0 : ℝ) < (N_pts j : ℝ) := by exact_mod_cast hN_pos j
    have ha : (1 : ℝ) ≤ t * (N_pts j : ℝ)⁻¹ := by
      rw [← mul_inv_cancel₀ hNj_pos.ne']
      exact mul_le_mul_of_nonneg_right (hN_le.trans ht) (inv_pos.mpr hNj_pos).le
    exact smul_intCastVec_mem_kleinPolyhedron_of_one_le b hj_cone (hz_ne j) ha
  have ht_comb :
      t • v = ∑ j : Fin (n + 1),
        lam j • ((t * (N_pts j : ℝ)⁻¹) • intCastVec (z_pts j)) := by
    conv_lhs => rw [hv_comb]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hmem_conv : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
      (t * (N_pts j : ℝ)⁻¹) • intCastVec (z_pts j) ∈
        convexHull ℝ { x ∈ simplicialCone b | (∃ w : Fin n → ℤ, x = intCastVec w) ∧ x ≠ 0 } :=
    fun j _ ↦ by rw [← kleinPolyhedron_def]; exact hmem_j j
  rw [ht_comb, kleinPolyhedron_def]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ (hlam_pos j).le) hlam_sum hmem_conv

theorem exists_mem_kleinSail_of_interior_ray {n : ℕ} (hn : 0 < n)
    {C : Set (Fin n → ℝ)} (hC : IsIrrationalSimplicialCone C)
    {v : Fin n → ℝ} (hv : v ∈ interior C) :
    ∃ t : ℝ, 0 < t ∧ t • v ∈ kleinSail C := by
  have hC_copy := hC
  rw [isIrrationalSimplicialCone_iff] at hC
  rcases hC with ⟨b, rfl, hirr⟩
  obtain ⟨T, hT_pos, hray⟩ := exists_mem_kleinPolyhedron_on_ray hn b hv
  let S : Set ℝ := { t : ℝ | 0 ≤ t ∧ t • v ∈ closure (kleinPolyhedron (simplicialCone b)) }
  have h0_not_mem : (0 : Fin n → ℝ) ∉ closure (kleinPolyhedron (simplicialCone b)) := by
    intro h0
    have h0_int := closure_kleinPolyhedron_subset_interior_of_isIrrational hC_copy h0
    rw [mem_interior_simplicialCone_iff] at h0_int
    have hi := h0_int ⟨0, hn⟩
    simp at hi
  have hS_ne : S.Nonempty := ⟨T, hT_pos.le, subset_closure (hray T le_rfl)⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_nonneg : 0 ≤ t₀ := le_csInf hS_ne fun t ht ↦ ht.1
  have hcont_ray : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (isClosed_closure.preimage hcont_ray)
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_nonneg with h0 | hpos
    · exfalso
      have h0S : (0 : ℝ) ∈ S := h0 ▸ ht₀_mem
      have h0c : (0 : Fin n → ℝ) ∈ closure (kleinPolyhedron (simplicialCone b)) := by
        simpa [S] using h0S.2
      exact h0_not_mem h0c
    · exact hpos
  refine ⟨t₀, ht₀_pos, ?_⟩
  rw [kleinSail_def]
  refine ⟨ht₀_mem.2, fun hmem_int ↦ ?_⟩
  have hopen_int : IsOpen (interior (kleinPolyhedron (simplicialCone b))) := isOpen_interior
  rw [Metric.isOpen_iff] at hopen_int
  rcases hopen_int (t₀ • v) hmem_int with ⟨ε, hε_pos, hball⟩
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [mem_interior_simplicialCone_iff] at hv
    simpa [hv0] using hv ⟨0, hn⟩
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let δ : ℝ := min (t₀ / 2) (ε / (2 * ‖v‖))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let t₁ : ℝ := t₀ - δ
  have ht₁_pos : 0 < t₁ := by have h1 : δ ≤ t₀ / 2 := min_le_left _ _; linarith
  have ht₁_dist : dist (t₁ • v) (t₀ • v) < ε := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      show |t₁ - t₀| = δ by simp [t₁, abs_of_neg (neg_lt_zero.mpr hδ_pos)]]
    have h2 : δ ≤ ε / (2 * ‖v‖) := min_le_right _ _
    calc δ * ‖v‖ ≤ (ε / (2 * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right h2 hv_norm_pos.le
      _ = ε / 2 := by field_simp [hv_norm_pos.ne']
      _ < ε := by linarith
  have ht₁_in : t₁ • v ∈ closure (kleinPolyhedron (simplicialCone b)) :=
    subset_closure (interior_subset (hball (Metric.mem_ball.mpr ht₁_dist)))
  have ht₀_le : t₀ ≤ t₁ := csInf_le hS_bdd ⟨ht₁_pos.le, ht₁_in⟩
  linarith

private theorem eq_of_map_kleinSail_subset_continuedFraction {n : ℕ} (hn : 0 < n)
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsSpanningLineFamily l)
    (hirr : ∀ C ∈ simplicialCones l, IsIrrationalSimplicialCone C)
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hG : G ∈ symGroup l) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, Submodule.map (glLinearEquiv G).toLinearMap (l i) = l (σ i) := by
  classical
  choose v₀ hv₀ using hl.exists_ne_zero_mem
  let b := hl.basisOfVectors v₀ hv₀
  let coneOf : (Fin n → Bool) → Set (Fin n → ℝ) :=
    fun ε ↦ simplicialCone (fun i ↦ (if ε i then (1 : ℝ) else -1) • b i)
  have hcone_mem : ∀ ε, coneOf ε ∈ simplicialCones l := by
    intro ε
    rw [mem_simplicialCones_iff]
    refine ⟨fun i ↦ (if ε i then (1 : ℝ) else -1) • b i, fun i ↦ ?_, rfl⟩
    refine ⟨Submodule.smul_mem _ _ (by simpa [b] using (hv₀ i).1), ?_⟩
    by_cases hε : ε i <;> simp [hε, b, (hv₀ i).2]
  have hcone_basis : ∀ ε : Fin n → Bool,
      ∃ b_ε : Module.Basis (Fin n) ℝ (Fin n → ℝ),
        coneOf ε = simplicialCone b_ε ∧
        ∀ i, b_ε i = (if ε i then (1 : ℝ) else -1) • b i := by
    intro ε
    let u : Fin n → (Fin n → ℝ) := fun i ↦ (if ε i then (1 : ℝ) else -1) • b i
    have hu : ∀ i, u i ∈ l i ∧ u i ≠ 0 := fun i ↦
      ⟨Submodule.smul_mem _ _ (by simpa [b] using (hv₀ i).1),
        by by_cases hε : ε i <;> simp [u, hε, b, (hv₀ i).2]⟩
    refine ⟨hl.basisOfVectors u hu, ?_, fun i ↦ hl.basisOfVectors_apply u hu i⟩
    ext x
    simp [coneOf, u]
  have hcone_of_mem : ∀ C ∈ simplicialCones l, ∃ ε, C = coneOf ε := by
    intro C hC
    rw [mem_simplicialCones_iff] at hC
    rcases hC with ⟨v, hv, rfl⟩
    have hex : ∀ i, ∃ t : ℝ, t ≠ 0 ∧ v i = t • b i := by
      intro i
      have hmem : v i ∈ Submodule.span ℝ {b i} := by
        rw [span_singleton_eq_of_finrank_eq_one ((isSpanningLineFamily_iff.mp hl).1 i)
          (by simpa [b] using (hv₀ i).1) (by simpa [b] using (hv₀ i).2)]
        exact (hv i).1
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨t, ht⟩
      exact ⟨t, fun h0 ↦ (hv i).2 (by simp [← ht, h0]), ht.symm⟩
    choose t ht_ne htv using hex
    refine ⟨fun i ↦ decide (0 < t i), ?_⟩
    have hv_eq : v = fun i ↦ |t i| • ((if decide (0 < t i) then (1 : ℝ) else -1) • b i) := by
      ext i k
      rw [htv i, smul_smul]
      by_cases hpos : 0 < t i
      · simp [hpos, abs_of_pos hpos]
      · have hneg : t i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (ht_ne i)
        simp [hpos, abs_of_neg hneg]
    rw [hv_eq]
    exact simplicialCone_smul_pos _ fun i ↦ abs_pos.mpr (ht_ne i)
  have hcone_inj : Function.Injective coneOf := by
    intro ε₁ ε₂ hε
    ext i
    let x : Fin n → ℝ := ∑ j, (if ε₁ j then (1 : ℝ) else -1) • b j
    have hx₁ : x ∈ coneOf ε₁ := by
      rw [mem_simplicialCone_iff]
      exact ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp [x]⟩
    have hx₂ : x ∈ coneOf ε₂ := hε ▸ hx₁
    rw [mem_simplicialCone_iff] at hx₂
    rcases hx₂ with ⟨c, hc, hxc⟩
    have hxc' : x = ∑ j, (c j * (if ε₂ j then (1 : ℝ) else -1)) • b j := by
      simpa [smul_smul] using hxc
    have hcoord : b.repr x i = c i * (if ε₂ i then 1 else -1) := by
      rw [hxc']
      simpa using congr_fun (b.repr_sum_self fun j ↦ c j * (if ε₂ j then (1 : ℝ) else -1)) i
    have hleft : b.repr x i = if ε₁ i then 1 else -1 := by
      simpa [x] using congr_fun (b.repr_sum_self fun j ↦ if ε₁ j then (1 : ℝ) else -1) i
    rw [hleft] at hcoord
    cases h₁ : ε₁ i <;> cases h₂ : ε₂ i
    · rfl
    · rw [h₁, h₂] at hcoord; norm_num at hcoord; linarith [hc i]
    · rw [h₁, h₂] at hcoord; norm_num at hcoord; linarith [hc i]
    · rfl
  have hinterior_cone : ∀ ε : Fin n → Bool,
      interior (coneOf ε) =
        { x | ∀ i, if ε i then 0 < b.repr x i else b.repr x i < 0 } := by
    intro ε
    obtain ⟨b_ε, hCε, hbε⟩ := hcone_basis ε
    rw [hCε]
    ext x
    rw [mem_interior_simplicialCone_iff]
    refine forall_congr' fun i ↦ ?_
    have hrep_eq : b_ε.repr x i = (if ε i then (1 : ℝ) else -1) * b.repr x i := by
      have h1 := (b.sum_repr x).symm
      have h2 : x = ∑ j, ((if ε j then (1 : ℝ) else -1) * b.repr x j) • b_ε j := by
        conv_lhs => rw [h1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hbε j, smul_smul]
        by_cases hε : ε j <;> simp [hε]
      have hr := congr_fun (b_ε.repr_sum_self fun j ↦ (if ε j then (1 : ℝ) else -1) * b.repr x j) i
      change b_ε.repr (∑ j, ((if ε j then (1 : ℝ) else -1) * b.repr x j) • b_ε j) i = _ at hr
      rw [← h2] at hr
      exact hr
    rw [hrep_eq]
    by_cases hε : ε i <;> simp [hε]
  have hinterior_nonempty : ∀ ε : Fin n → Bool, (interior (coneOf ε)).Nonempty := by
    intro ε
    refine ⟨∑ j, (if ε j then (1 : ℝ) else -1) • b j, ?_⟩
    rw [hinterior_cone ε]
    intro i
    have hi : b.repr (∑ j, (if ε j then (1 : ℝ) else -1) • b j) i = if ε i then 1 else -1 := by
      simpa using congr_fun (b.repr_sum_self fun j ↦ if ε j then (1 : ℝ) else -1) i
    rw [hi]
    by_cases hε : ε i <;> simp [hε]
  have hinterior_conv : ∀ ε : Fin n → Bool, Convex ℝ (interior (coneOf ε)) := by
    intro ε
    obtain ⟨b_ε, hCε, _⟩ := hcone_basis ε
    rw [hCε]
    have hconv : Convex ℝ (simplicialCone b_ε) := by
      intro x hx y hy a b' ha hb' hab
      rw [mem_simplicialCone_basis_iff] at hx hy ⊢
      intro i
      simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb' (hy i))
    exact hconv.interior
  have hmem_cone_iff : ∀ (ε : Fin n → Bool) (x : Fin n → ℝ),
      x ∈ coneOf ε ↔ ∀ i, if ε i then 0 ≤ b.repr x i else b.repr x i ≤ 0 := by
    intro ε x
    obtain ⟨b_ε, hCε, hbε⟩ := hcone_basis ε
    rw [hCε, mem_simplicialCone_basis_iff]
    refine forall_congr' fun i ↦ ?_
    have hrep_eq : b_ε.repr x i = (if ε i then (1 : ℝ) else -1) * b.repr x i := by
      have h1 := (b.sum_repr x).symm
      have h2 : x = ∑ j, ((if ε j then (1 : ℝ) else -1) * b.repr x j) • b_ε j := by
        conv_lhs => rw [h1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hbε j, smul_smul]
        by_cases hε : ε j <;> simp [hε]
      have hr := congr_fun (b_ε.repr_sum_self fun j ↦ (if ε j then (1 : ℝ) else -1) * b.repr x j) i
      change b_ε.repr (∑ j, ((if ε j then (1 : ℝ) else -1) * b.repr x j) • b_ε j) i = _ at hr
      rw [← h2] at hr
      exact hr
    rw [hrep_eq]
    by_cases hε : ε i <;> simp [hε]
  have hmap_interior_gen : ∀ (H : Matrix.GeneralLinearGroup (Fin n) ℤ), H ∈ symGroup l →
      ∀ ε : Fin n → Bool, ∃ ε' : Fin n → Bool,
        glLinearEquiv H '' interior (coneOf ε) ⊆ interior (coneOf ε') := by
    intro H hH ε
    have hmap_sub : glLinearEquiv H '' interior (coneOf ε) ⊆ ⋃ ε', interior (coneOf ε') := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨t, ht_pos, hts⟩ := exists_mem_kleinSail_of_interior_ray hn
        (hirr (coneOf ε) (hcone_mem ε)) hw
      have hts_cf : t • glLinearEquiv H w ∈ continuedFraction l := by
        rw [← (mem_symGroup_iff.mp hH), ← map_smul]
        exact ⟨t • w, mem_continuedFraction_iff.mpr ⟨coneOf ε, hcone_mem ε, hts⟩, rfl⟩
      rw [mem_continuedFraction_iff] at hts_cf
      rcases hts_cf with ⟨C', hC', hts_sail⟩
      obtain ⟨ε', rfl⟩ := hcone_of_mem C' hC'
      have hts_int := kleinSail_subset_interior_of_isIrrational (hirr _ hC') hts_sail
      rw [hinterior_cone ε'] at hts_int
      rw [Set.mem_iUnion]
      refine ⟨ε', ?_⟩
      rw [hinterior_cone ε']
      intro i
      have hi := hts_int i
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
      by_cases hε' : ε' i
      · simp only [hε', ↓reduceIte] at hi ⊢
        exact (mul_pos_iff_of_pos_left ht_pos).mp hi
      · simp only [hε', Bool.false_eq_true, ↓reduceIte] at hi ⊢
        exact neg_pos.mp (by
          have hpos_neg := mul_neg_iff.mp hi
          rcases hpos_neg with ⟨_, hlt⟩ | ⟨hlt, _⟩
          · linarith
          · linarith)
    have hdisj : ∀ ε₁ ε₂, ε₁ ≠ ε₂ → Disjoint (interior (coneOf ε₁)) (interior (coneOf ε₂)) := by
      intro ε₁ ε₂ hne
      rw [Set.disjoint_iff]
      rintro x ⟨hx₁, hx₂⟩
      rw [hinterior_cone ε₁] at hx₁
      rw [hinterior_cone ε₂] at hx₂
      apply hne
      ext i
      have h1 := hx₁ i
      have h2 := hx₂ i
      cases hε₁ : ε₁ i <;> cases hε₂ : ε₂ i <;> simp [hε₁, hε₂] at h1 h2
      · rfl
      · linarith
      · linarith
      · rfl
    have hconn : IsConnected (glLinearEquiv H '' interior (coneOf ε)) :=
      ⟨(hinterior_nonempty ε).image _,
        (hinterior_conv ε).isPreconnected.image _ (glLinearEquiv H).continuous.continuousOn⟩
    obtain ⟨w₀, hw₀⟩ := hconn.nonempty
    have hw₀_union := hmap_sub hw₀
    rw [Set.mem_iUnion] at hw₀_union
    rcases hw₀_union with ⟨ε', hε'⟩
    refine ⟨ε', ?_⟩
    by_contra hnot
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨y, hy_img, hy_not⟩
    let U₁ : Set (Fin n → ℝ) := interior (coneOf ε')
    let U₂ : Set (Fin n → ℝ) := ⋃ (τ : Fin n → Bool) (_ : τ ≠ ε'), interior (coneOf τ)
    have hU₁_open : IsOpen U₁ := isOpen_interior
    have hU₂_open : IsOpen U₂ := isOpen_iUnion fun τ ↦ isOpen_iUnion fun _ ↦ isOpen_interior
    have hcov : glLinearEquiv H '' interior (coneOf ε) ⊆ U₁ ∪ U₂ := by
      intro z hz
      have hz_u := hmap_sub hz
      rw [Set.mem_iUnion] at hz_u
      rcases hz_u with ⟨τ, hτ⟩
      by_cases hτε' : τ = ε'
      · subst hτε'
        exact Or.inl hτ
      · exact Or.inr (Set.mem_iUnion.mpr ⟨τ, Set.mem_iUnion.mpr ⟨hτε', hτ⟩⟩)
    have hdisj_U : Disjoint U₁ U₂ := by
      rw [Set.disjoint_iff]
      rintro z ⟨hz₁, hz₂⟩
      simp only [U₂, Set.mem_iUnion] at hz₂
      rcases hz₂ with ⟨τ, hτ, hzτ⟩
      exact (Set.disjoint_iff.mp (hdisj ε' τ hτ.symm)) ⟨hz₁, hzτ⟩
    have hinter_pre := hconn.isPreconnected
    have h_or := hinter_pre.subset_or_subset hU₁_open hU₂_open hdisj_U hcov
    rcases h_or with hsub₁ | hsub₂
    · exact hy_not (hsub₁ hy_img)
    · exact (Set.disjoint_iff.mp hdisj_U) ⟨hε', hsub₂ hw₀⟩
  have hdisj : ∀ ε₁ ε₂, ε₁ ≠ ε₂ → Disjoint (interior (coneOf ε₁)) (interior (coneOf ε₂)) := by
    intro ε₁ ε₂ hne
    rw [Set.disjoint_iff]
    rintro x ⟨hx₁, hx₂⟩
    rw [hinterior_cone ε₁] at hx₁
    rw [hinterior_cone ε₂] at hx₂
    apply hne
    ext i
    have h1 := hx₁ i
    have h2 := hx₂ i
    cases hε₁ : ε₁ i <;> cases hε₂ : ε₂ i <;> simp [hε₁, hε₂] at h1 h2
    · rfl
    · linarith
    · linarith
    · rfl
  choose f_int hf_int using hmap_interior_gen G hG
  have hf_int_inj : Function.Injective f_int := by
    intro ε₁ ε₂ heq
    have hG_inv : G⁻¹ ∈ symGroup l := (symGroup l).inv_mem hG
    obtain ⟨τ, hτ⟩ := hmap_interior_gen G⁻¹ hG_inv (f_int ε₁)
    have hsub₁ : interior (coneOf ε₁) ⊆ interior (coneOf τ) := by
      intro x hx
      have h1 : glLinearEquiv G x ∈ interior (coneOf (f_int ε₁)) := hf_int ε₁ ⟨x, hx, rfl⟩
      have h2 := hτ ⟨glLinearEquiv G x, h1, rfl⟩
      rwa [← glLinearEquiv_mul_apply, inv_mul_cancel, glLinearEquiv_one,
        ContinuousLinearEquiv.refl_apply] at h2
    have hsub₂ : interior (coneOf ε₂) ⊆ interior (coneOf τ) := by
      intro x hx
      have h1 : glLinearEquiv G x ∈ interior (coneOf (f_int ε₁)) :=
        heq ▸ hf_int ε₂ ⟨x, hx, rfl⟩
      have h2 := hτ ⟨glLinearEquiv G x, h1, rfl⟩
      rwa [← glLinearEquiv_mul_apply, inv_mul_cancel, glLinearEquiv_one,
        ContinuousLinearEquiv.refl_apply] at h2
    obtain ⟨w₁, hw₁⟩ := hinterior_nonempty ε₁
    obtain ⟨w₂, hw₂⟩ := hinterior_nonempty ε₂
    have h1τ : ε₁ = τ := by
      by_contra hne
      exact (Set.disjoint_iff.mp (hdisj ε₁ τ hne)) ⟨hw₁, hsub₁ hw₁⟩
    have h2τ : ε₂ = τ := by
      by_contra hne
      exact (Set.disjoint_iff.mp (hdisj ε₂ τ hne)) ⟨hw₂, hsub₂ hw₂⟩
    exact h1τ.trans h2τ.symm
  have hclos_cone : ∀ ε, closure (interior (coneOf ε)) = coneOf ε := by
    intro ε
    obtain ⟨b_ε, hCε, _⟩ := hcone_basis ε
    have hconv : Convex ℝ (coneOf ε) := by
      intro x hx y hy a b' ha hb' hab
      rw [hmem_cone_iff] at hx hy ⊢
      intro i
      simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hε : ε i
      · have hxi : 0 ≤ b.repr x i := by simpa [hε] using hx i
        have hyi : 0 ≤ b.repr y i := by simpa [hε] using hy i
        simp only [hε, ↓reduceIte]
        exact add_nonneg (mul_nonneg ha hxi) (mul_nonneg hb' hyi)
      · have hxi : b.repr x i ≤ 0 := by simpa [hε] using hx i
        have hyi : b.repr y i ≤ 0 := by simpa [hε] using hy i
        simp only [hε, Bool.false_eq_true, ↓reduceIte]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hxi)
          (mul_nonpos_of_nonneg_of_nonpos hb' hyi)
    rw [hCε] at hconv ⊢
    exact hconv.closure_interior_eq_closure_of_nonempty_interior
      (by simpa [← hCε] using hinterior_nonempty ε) |>.trans
      (isClosed_simplicialCone b_ε).closure_eq
  have hf_cone : ∀ ε, glLinearEquiv G '' coneOf ε ⊆ coneOf (f_int ε) := by
    intro ε
    rw [← hclos_cone ε]
    have himg : glLinearEquiv G '' closure (interior (coneOf ε)) =
        closure (glLinearEquiv G '' interior (coneOf ε)) :=
      (glLinearEquiv G).toHomeomorph.image_closure (interior (coneOf ε))
    rw [himg]
    exact closure_minimal ((hf_int ε).trans interior_subset) (by
      obtain ⟨b_ε', hCε', _⟩ := hcone_basis (f_int ε)
      rw [hCε']
      exact isClosed_simplicialCone b_ε')
  have hf_line : ∀ i : Fin n, ∃ j : Fin n, glLinearEquiv G (b i) ∈ l j := by
    intro i
    let w : Fin n → ℝ := glLinearEquiv G (b i)
    have hw_ne : w ≠ 0 := by
      intro h0
      exact b.ne_zero i ((glLinearEquiv G).map_eq_zero_iff.mp h0)
    let Z : Finset (Fin n) := Finset.univ.filter (fun j ↦ b.repr w j = 0)
    let E_i : Finset (Fin n → Bool) := Finset.univ.filter (fun ε ↦ ε i = true)
    have hE_card : E_i.card = 2 ^ (n - 1) := by
      let e_sub : E_i ≃ ({ j : Fin n // j ≠ i } → Bool) :=
        { toFun := fun ε j ↦ ε.1 j.1
          invFun := fun g ↦ ⟨fun j ↦ if hji : j = i then true else g ⟨j, hji⟩, by
            simp [E_i]⟩
          left_inv := fun ε ↦ Subtype.ext (funext fun j ↦ by
            by_cases hji : j = i
            · have hεi : ε.1 i = true := (Finset.mem_filter.mp ε.2).2
              simp [hji, hεi]
            · simp [hji])
          right_inv := fun g ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
      have hcard_sub : Fintype.card { j : Fin n // j ≠ i } = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        rfl
      rw [← Fintype.card_coe, Fintype.card_congr e_sub, Fintype.card_fun, Fintype.card_bool,
        hcard_sub]
    let target : Finset (Fin n → Bool) := Finset.univ.filter (fun ε' ↦ w ∈ coneOf ε')
    have htarget_card : target.card ≤ 2 ^ Z.card := by
      let toSub : target → (Z → Bool) := fun ε' j ↦ ε'.1 j.1
      have htoSub_inj : Function.Injective toSub := by
        rintro ⟨ε₁, hε₁⟩ ⟨ε₂, hε₂⟩ h
        rw [Subtype.mk.injEq]
        ext k
        by_cases hkZ : k ∈ Z
        · exact congr_fun h ⟨k, hkZ⟩
        · have hk_ne : b.repr w k ≠ 0 := by simpa [Z] using hkZ
          rw [Finset.mem_filter, hmem_cone_iff] at hε₁ hε₂
          have h1 := hε₁.2 k
          have h2 := hε₂.2 k
          cases hε₁k : ε₁ k <;> cases hε₂k : ε₂ k <;>
            simp only [hε₁k, hε₂k, ↓reduceIte, Bool.false_eq_true] at h1 h2
          · rfl
          · exfalso; exact hk_ne (le_antisymm h1 h2)
          · exfalso; exact hk_ne (le_antisymm h2 h1)
          · rfl
      have hcard_le := Fintype.card_le_of_injective toSub htoSub_inj
      simpa [Fintype.card_coe] using hcard_le
    have hf_maps : ∀ ε ∈ E_i, f_int ε ∈ target := by
      intro ε hε
      rw [Finset.mem_filter] at hε ⊢
      refine ⟨Finset.mem_univ _, hf_cone ε ⟨b i, ?_, rfl⟩⟩
      rw [hmem_cone_iff]
      intro k
      have hbk : b.repr (b i) k = if i = k then 1 else 0 := by
        rw [b.repr_self, Finsupp.single_apply]
      rw [hbk]
      by_cases hik : i = k
      · subst hik; simp [hε.2]
      · simp only [hik, ↓reduceIte]; by_cases hεk : ε k <;> simp [hεk]
    have hE_le : E_i.card ≤ target.card :=
      Finset.card_le_card_of_injOn f_int hf_maps fun a _ b' _ hab ↦ hf_int_inj hab
    have hpow_le : 2 ^ (n - 1) ≤ 2 ^ Z.card := hE_card ▸ hE_le.trans htarget_card
    have hn1_le : n - 1 ≤ Z.card := Nat.pow_le_pow_iff_right (by norm_num) |>.mp hpow_le
    have hZ_ne_univ : Z ≠ Finset.univ := by
      intro hZu
      apply hw_ne
      apply b.repr.injective
      ext k
      have hk : k ∈ Z := hZu ▸ Finset.mem_univ k
      simpa [Z] using hk
    have hZ_lt : Z.card < n := by
      have hssub : Z ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hZ_ne_univ
      simpa using Finset.card_lt_card hssub
    have hZ_eq : Z.card = n - 1 := by omega
    have hZc_card : (Finset.univ \ Z).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ, Fintype.card_fin,
        hZ_eq]
      omega
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hZc_card
    refine ⟨j, ?_⟩
    have hw_sum : w = b.repr w j • b j := by
      conv_lhs => rw [← b.sum_repr w]
      rw [Finset.sum_eq_single j]
      · intro k _ hkj
        have hk_not : k ∉ Finset.univ \ Z := by simp [hj_eq, hkj]
        have hkZ : k ∈ Z := by simpa using hk_not
        have hwk0 : b.repr w k = 0 := (Finset.mem_filter.mp hkZ).2
        simp [hwk0]
      · exact fun hju ↦ absurd (Finset.mem_univ j) hju
    change w ∈ l j
    rw [hw_sum]
    exact Submodule.smul_mem _ _ (by simpa [b] using (hv₀ j).1)
  choose f_line hf_line using hf_line
  have hmap_eq : ∀ i, Submodule.map (glLinearEquiv G).toLinearMap (l i) = l (f_line i) := by
    intro i
    have hbi_mem : b i ∈ l i := by simpa [b] using (hv₀ i).1
    have hbi_ne : b i ≠ 0 := b.ne_zero i
    have hspan_i : Submodule.span ℝ {b i} = l i :=
      span_singleton_eq_of_finrank_eq_one ((isSpanningLineFamily_iff.mp hl).1 i) hbi_mem hbi_ne
    have hmap_span : Submodule.map (glLinearEquiv G).toLinearMap (l i) =
        Submodule.span ℝ {glLinearEquiv G (b i)} := by
      rw [← hspan_i, Submodule.map_span, Set.image_singleton]
      rfl
    rw [hmap_span]
    exact span_singleton_eq_of_finrank_eq_one
      ((isSpanningLineFamily_iff.mp hl).1 (f_line i)) (hf_line i)
      (fun h0 ↦ hbi_ne ((glLinearEquiv G).map_eq_zero_iff.mp h0))
  have hf_inj : Function.Injective f_line := by
    intro i₁ i₂ h
    have hmap12 : Submodule.map (glLinearEquiv G).toLinearMap (l i₁) =
        Submodule.map (glLinearEquiv G).toLinearMap (l i₂) := by
      rw [hmap_eq i₁, hmap_eq i₂, h]
    have hl12 : l i₁ = l i₂ := Submodule.map_injective_of_injective
      (glLinearEquiv G).injective hmap12
    exact hl.injective hl12
  have hf_bij : Function.Bijective f_line := (Fintype.bijective_iff_injective_and_card f_line).mpr
    ⟨hf_inj, rfl⟩
  exact ⟨Equiv.ofBijective f_line hf_bij, hmap_eq⟩

/-- For every `G ∈ Sym_ℤ(CF(l))` of an algebraic continued fraction `CF(l) ∈ 𝔘_{n-1}`, there is a
unique permutation `σ_G` of `Fin n` such that `G(lᵢ) = l_{σ_G(i)}` for all `i` (Equation (1)). -/
theorem existsUnique_perm_of_mem_symGroup {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (hG : G ∈ symGroup l) :
    ∃! σ : Equiv.Perm (Fin n),
      ∀ i, Submodule.map (glLinearEquiv G).toLinearMap (l i) = l (σ i) := by
  rw [isAlgebraicCF_iff] at hl
  rcases hl with ⟨A, hA, hAl⟩
  have hAl_span : IsSpanningLineFamily l := (isEigenspaceFamily_iff.mp hAl).1
  obtain ⟨σ, hσ⟩ := eq_of_map_kleinSail_subset_continuedFraction (pos_of_isHyperbolicGL hA)
    hAl_span (fun C hC ↦ isIrrationalSimplicialCone_of_eigenspaceFamily hA hAl hC) G hG
  refine ⟨σ, hσ, fun τ hτ ↦ ?_⟩
  ext1 i
  exact hAl_span.injective ((hτ i).symm.trans (hσ i))

/-- The unique permutation `σ_G` attached to a symmetry `G ∈ symGroup l` of an algebraic
continued fraction. -/
def permOfSym {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    (G : symGroup l) : Equiv.Perm (Fin n) :=
  (existsUnique_perm_of_mem_symGroup hl G.2).choose

/-- Fundamental equivariance property of `permOfSym` (Equation (1)): `G(lᵢ) = l_{σ_G(i)}`. -/
theorem map_eq_apply_permOfSym {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : symGroup l) (i : Fin n) :
    Submodule.map (glLinearEquiv G.1).toLinearMap (l i) = l (permOfSym hl G i) :=
  (existsUnique_perm_of_mem_symGroup hl G.2).choose_spec.1 i

/-- Uniqueness of `permOfSym`. -/
theorem permOfSym_eq_of_forall_map_eq {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : symGroup l) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, Submodule.map (glLinearEquiv G.1).toLinearMap (l i) = l (σ i)) :
    permOfSym hl G = σ :=
  ((existsUnique_perm_of_mem_symGroup hl G.2).choose_spec.2 σ hσ).symm

/-- Converse of Equation (1): if `G ∈ GLₙ(ℤ)` permutes the lines `lᵢ` according to `σ`, then
`G ∈ symGroup l` and `permOfSym hl ⟨G, _⟩ = σ`. -/
theorem mem_symGroup_of_exists_perm {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ}
    (hσ : ∃ σ : Equiv.Perm (Fin n),
      ∀ i, Submodule.map (glLinearEquiv G).toLinearMap (l i) = l (σ i)) :
    G ∈ symGroup l := by
  rcases hσ with ⟨σ, hσ⟩
  rw [mem_symGroup_iff, image_glLinearEquiv_continuedFraction]
  have hmap : mapLineFamily G l = l ∘ σ := by
    ext i x
    rw [mapLineFamily_apply]
    exact congr_arg (x ∈ ·) (hσ i) |>.to_iff
  rw [hmap, continuedFraction_comp_perm]

/-- Characterization of `symGroup l` for algebraic continued fractions via Equation (1). -/
theorem mem_symGroup_iff_exists_perm {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    G ∈ symGroup l ↔
      ∃ σ : Equiv.Perm (Fin n),
        ∀ i, Submodule.map (glLinearEquiv G).toLinearMap (l i) = l (σ i) :=
  ⟨fun hG ↦ ⟨permOfSym hl ⟨G, hG⟩, map_eq_apply_permOfSym hl ⟨G, hG⟩⟩,
    mem_symGroup_of_exists_perm⟩

/-- `permOfSym` is a group homomorphism `symGroup l →* Equiv.Perm (Fin n)`. -/
def permOfSymHom {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l) :
    symGroup l →* Equiv.Perm (Fin n) where
  toFun := permOfSym hl
  map_one' := by
    apply permOfSym_eq_of_forall_map_eq hl 1
    intro i
    change Submodule.map (glLinearEquiv (1 : Matrix.GeneralLinearGroup (Fin n) ℤ)).toLinearMap
        (l i) = l i
    rw [glLinearEquiv_one]
    exact Submodule.map_id (l i)
  map_mul' := fun G₁ G₂ ↦ by
    apply permOfSym_eq_of_forall_map_eq hl (G₁ * G₂)
    intro i
    have hmul : (glLinearEquiv (G₁ * G₂).1).toLinearMap =
        (glLinearEquiv G₁.1).toLinearMap.comp (glLinearEquiv G₂.1).toLinearMap :=
      LinearMap.ext fun x ↦ glLinearEquiv_mul_apply G₁.1 G₂.1 x
    rw [hmul, Submodule.map_comp, map_eq_apply_permOfSym hl G₂ i,
      map_eq_apply_permOfSym hl G₁ (permOfSym hl G₂ i)]
    rfl

end Papers.arxiv_2205_15384
