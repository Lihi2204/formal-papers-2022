module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarina M. Sutter, Klaas J. H. Giesbertz,
   "One-body reduced density-matrix functional theory for the canonical ensemble",
   arXiv:2209.11663 (v1), https://arxiv.org/abs/2209.11663, DOI:
   https://doi.org/10.1103/PhysRevA.107.022210. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11663.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign

/-!
# Configuration-Basis Completeness and Algebraic Properties of One-Body Operators and 1RDMs

This module establishes the symmetry, orthonormality, and completeness of the canonical
configuration-basis wavefunctions `basisState`, together with the algebraic, unitary equivariance,
and gauge-injectivity properties of the second-quantized one-body potential operator
`oneBodyPotentialOp` and one-body reduced density matrix `oneRDM`, following Sutter and Giesbertz
(`arXiv:2209.11663v1`, Section II and Appendix A) under standard Lean axioms.

## Main declarations

- `basisState_bosonic_perm`, `basisState_fermionic_perm`, `sum_star_basisState_mul_basisState`,
  `basisState_bosonic_expansion`, `basisState_fermionic_expansion`: permutation
  symmetry/antisymmetry, configuration-space orthonormality, and completeness on
  symmetric/antisymmetric wavefunctions.
- `liftMatrix`, `liftMatrix_one`, `liftMatrix_conjTranspose`, `liftMatrix_mul`,
  `conjTranspose_liftMatrix_oneBodyPotentialOp`: `N`-particle tensor lift `U^{⊗ N}` of a one-body
  matrix `U` and its covariance with second quantization.
- `oneBodyPotentialOp_isHermitian`, `oneBodyPotentialOp_add`, `oneBodyPotentialOp_smul`,
  `oneBodyPotentialOp_sub`, `oneBodyPotentialOp_zero`, `oneBodyPotentialOp_smul_one`:
  Hermiticity, linearity, and identity-potential action of `oneBodyPotentialOp`.
- `oneBodyPotentialOp_injective_on_tracelessPotentials`: gauge-fixed injectivity showing that a
  traceless Hermitian potential whose second-quantized operator is scalar must vanish.
- `oneRDM_isHermitian`, `oneRDM_add`, `oneRDM_smul`, `oneRDM_sub`, `oneRDM_zero`, `oneRDM_trace`,
  `trace_mul_oneBodyPotentialOp_eq_trace_mul_oneRDM`,
  `re_trace_mul_oneBodyPotentialOp_eq_re_trace_mul_oneRDM`:
  Hermiticity, linearity, trace normalization, and trace duality of `oneRDM`.

## Source correspondence

- `CanonicalRDMFT.tex` (`arXiv:2209.11663v1`):
  - Section II (`lines 224–268`): `basisState_bosonic_perm`, `basisState_fermionic_perm`,
    `sum_star_basisState_mul_basisState`, `basisState_bosonic_expansion`,
    `basisState_fermionic_expansion`.
  - Sections III–IV (`lines 311–363`, Remark 1 & Corollary 1): `oneBodyPotentialOp_smul_one`,
    `oneBodyPotentialOp_injective_on_tracelessPotentials`,
    `trace_mul_oneBodyPotentialOp_eq_trace_mul_oneRDM`.
  - Appendix A (`lines 591–650`): `oneRDM_isHermitian`, `oneRDM_trace`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2209_11663

/-! ### Orthonormality and permutation symmetry of configuration basis states -/

private theorem mem_bosonicOrbit_iff {Nb N : ℕ} {f x : Fin N → Fin Nb} :
    x ∈ bosonicOrbit f ↔ ∃ σ : Equiv.Perm (Fin N), f ∘ σ = x := by
  rw [bosonicOrbit_def, Finset.mem_image]
  simp

private theorem self_mem_bosonicOrbit {Nb N : ℕ} (f : Fin N → Fin Nb) :
    f ∈ bosonicOrbit f :=
  mem_bosonicOrbit_iff.mpr ⟨1, rfl⟩

private theorem bosonicOrbit_card_pos {Nb N : ℕ} (f : Fin N → Fin Nb) :
    0 < (bosonicOrbit f).card :=
  Finset.card_pos.mpr ⟨f, self_mem_bosonicOrbit f⟩

private theorem comp_perm_mem_bosonicOrbit_iff {Nb N : ℕ} {f x : Fin N → Fin Nb}
    (σ : Equiv.Perm (Fin N)) :
    x ∘ σ ∈ bosonicOrbit f ↔ x ∈ bosonicOrbit f := by
  rw [mem_bosonicOrbit_iff, mem_bosonicOrbit_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ * σ⁻¹, funext fun k ↦ ?_⟩
    have hk := congr_fun hτ (σ⁻¹ k)
    simpa [Function.comp_apply] using hk
  · rintro ⟨τ, hτ⟩
    refine ⟨τ * σ, funext fun k ↦ ?_⟩
    have hk := congr_fun hτ (σ k)
    simpa [Function.comp_apply] using hk

private theorem bosonicOrbit_eq_of_mem {Nb N : ℕ}
    {I J : ConfigIndex .bosonic Nb N} {x : Fin N → Fin Nb}
    (hI : x ∈ bosonicOrbit I.1) (hJ : x ∈ bosonicOrbit J.1) :
    I = J := by
  rcases mem_bosonicOrbit_iff.mp hI with ⟨σ, hσ⟩
  rcases mem_bosonicOrbit_iff.mp hJ with ⟨τ, hτ⟩
  have hIx : x ∘ ⇑(σ⁻¹) = I.1 := funext fun k ↦ by
    have hk := congr_fun hσ (σ⁻¹ k)
    simpa [Function.comp_apply] using hk.symm
  have hJx : x ∘ ⇑(τ⁻¹) = J.1 := funext fun k ↦ by
    have hk := congr_fun hτ (τ⁻¹ k)
    simpa [Function.comp_apply] using hk.symm
  have hmonoI : Monotone (x ∘ ⇑(σ⁻¹)) := hIx.symm ▸ I.2
  have hmonoJ : Monotone (x ∘ ⇑(τ⁻¹)) := hJx.symm ▸ J.2
  apply Subtype.ext
  rw [← hIx, ← hJx]
  exact Tuple.unique_monotone hmonoI hmonoJ

/-- Bosonic configuration-basis states are symmetric under particle permutations. -/
theorem basisState_bosonic_perm {Nb N : ℕ} (I : ConfigIndex .bosonic Nb N)
    (x : Fin N → Fin Nb) (σ : Equiv.Perm (Fin N)) :
    basisState I (x ∘ σ) = basisState I x := by
  rw [basisState_bosonic_def, basisState_bosonic_def]
  exact if_congr (comp_perm_mem_bosonicOrbit_iff σ) rfl rfl

/-- Fermionic Slater-determinant basis states transform by the permutation sign under particle
permutations. -/
theorem basisState_fermionic_perm {Nb N : ℕ} (I : ConfigIndex .fermionic Nb N)
    (x : Fin N → Fin Nb) (σ : Equiv.Perm (Fin N)) :
    basisState I (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * basisState I x := by
  classical
  rw [basisState_fermionic_def, basisState_fermionic_def]
  have hsum :
      (∑ τ : Equiv.Perm (Fin N), if x ∘ σ = I.1 ∘ τ then (Equiv.Perm.sign τ : ℂ) else 0) =
        (Equiv.Perm.sign σ : ℂ) *
          ∑ τ : Equiv.Perm (Fin N), if x = I.1 ∘ τ then (Equiv.Perm.sign τ : ℂ) else 0 := by
    rw [← Fintype.sum_equiv (Equiv.mulRight σ)
      (fun τ ↦ if x ∘ σ = I.1 ∘ (τ * σ) then (Equiv.Perm.sign (τ * σ) : ℂ) else 0)
      (fun τ ↦ if x ∘ σ = I.1 ∘ τ then (Equiv.Perm.sign τ : ℂ) else 0)
      (fun _ ↦ rfl)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have heq : (x ∘ σ = I.1 ∘ (τ * σ)) ↔ (x = I.1 ∘ τ) := by
      constructor
      · intro h
        refine funext fun k ↦ ?_
        have hk := congr_fun h (σ⁻¹ k)
        simpa [Function.comp_apply] using hk
      · intro h
        refine funext fun k ↦ ?_
        have hk := congr_fun h (σ k)
        simpa [Function.comp_apply] using hk
    rw [if_congr heq rfl rfl]
    split_ifs with hx
    · simp [map_mul, mul_comm]
    · simp
  rw [hsum]
  ring

private theorem basisState_fermionic_comp_self {Nb N : ℕ} (I : ConfigIndex .fermionic Nb N)
    (σ : Equiv.Perm (Fin N)) :
    basisState I (I.1 ∘ σ) =
      ((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) * (Equiv.Perm.sign σ : ℂ) := by
  classical
  rw [basisState_fermionic_def]
  have hcond : ∀ τ : Equiv.Perm (Fin N), (I.1 ∘ σ = I.1 ∘ τ) ↔ τ = σ := by
    intro τ
    constructor
    · intro h
      exact Equiv.ext fun k ↦ I.2.injective (congr_fun h k).symm
    · rintro rfl
      rfl
  simp [hcond]

private theorem basisState_fermionic_eq_zero_of_not_mem_orbit {Nb N : ℕ}
    (I : ConfigIndex .fermionic Nb N) {x : Fin N → Fin Nb}
    (hx : ¬ ∃ σ : Equiv.Perm (Fin N), x = I.1 ∘ σ) :
    basisState I x = 0 := by
  classical
  rw [basisState_fermionic_def]
  have hzero : ∀ σ : Equiv.Perm (Fin N), x ≠ I.1 ∘ σ := fun σ h ↦ hx ⟨σ, h⟩
  simp [hzero]

private theorem fermionic_eq_of_comp_perm {Nb N : ℕ}
    {I J : ConfigIndex .fermionic Nb N} {σ τ : Equiv.Perm (Fin N)}
    (h : I.1 ∘ σ = J.1 ∘ τ) : I = J := by
  have hI : (I.1 ∘ σ) ∘ ⇑(σ⁻¹) = I.1 := funext fun k ↦ by simp
  have hJ : (I.1 ∘ σ) ∘ ⇑(τ⁻¹) = J.1 := funext fun k ↦ by
    have hk := congr_fun h (τ⁻¹ k)
    simpa [Function.comp_apply] using hk
  have hmI : Monotone ((I.1 ∘ σ) ∘ ⇑(σ⁻¹)) := hI.symm ▸ I.2.monotone
  have hmJ : Monotone ((I.1 ∘ σ) ∘ ⇑(τ⁻¹)) := hJ.symm ▸ J.2.monotone
  apply Subtype.ext
  rw [← hI, ← hJ]
  exact Tuple.unique_monotone hmI hmJ

private theorem perm_sign_mul_self {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem star_perm_sign {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    star (Equiv.Perm.sign σ : ℂ) = (Equiv.Perm.sign σ : ℂ) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem star_basisState {s : ParticleStatistics} {Nb N : ℕ}
    (I : ConfigIndex s Nb N) (x : Fin N → Fin Nb) :
    star (basisState I x) = basisState I x := by
  cases s with
  | bosonic =>
      rw [basisState_bosonic_def]
      split_ifs <;> simp
  | fermionic =>
      classical
      rw [basisState_fermionic_def, star_mul', star_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun σ _ ↦ ?_
        split_ifs
        · exact star_perm_sign σ
        · simp

/-- Orthonormality of the configuration-space basis states `Φ_I`. -/
theorem sum_star_basisState_mul_basisState {s : ParticleStatistics} {Nb N : ℕ}
    (I J : ConfigIndex s Nb N) :
    ∑ x : Fin N → Fin Nb, star (basisState I x) * basisState J x =
      if I = J then 1 else 0 := by
  classical
  cases s with
  | bosonic =>
      by_cases hIJ : I = J
      · subst hIJ
        simp only [↓reduceIte]
        have hpos : (0 : ℝ) < ((bosonicOrbit I.1).card : ℝ) :=
          Nat.cast_pos.mpr (bosonicOrbit_card_pos I.1)
        have hterm : ∀ x : Fin N → Fin Nb,
            star (basisState I x) * basisState I x =
              if x ∈ bosonicOrbit I.1 then (((bosonicOrbit I.1).card : ℂ))⁻¹ else 0 := by
          intro x
          rw [star_basisState, basisState_bosonic_def]
          split_ifs with hx
          · have hsq : Real.sqrt ((bosonicOrbit I.1).card : ℝ) *
                Real.sqrt ((bosonicOrbit I.1).card : ℝ) = ((bosonicOrbit I.1).card : ℝ) :=
              Real.mul_self_sqrt hpos.le
            calc
              ((Real.sqrt ((bosonicOrbit I.1).card : ℝ))⁻¹ : ℂ) *
                  ((Real.sqrt ((bosonicOrbit I.1).card : ℝ))⁻¹ : ℂ) =
                  (((Real.sqrt ((bosonicOrbit I.1).card : ℝ) *
                    Real.sqrt ((bosonicOrbit I.1).card : ℝ))⁻¹ : ℝ) : ℂ) := by
                    push_cast
                    ring
              _ = (((bosonicOrbit I.1).card : ℂ))⁻¹ := by
                    rw [hsq]
                    push_cast
                    rfl
          · simp
        simp_rw [hterm]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        have hne : ((bosonicOrbit I.1).card : ℂ) ≠ 0 := by
          exact_mod_cast (bosonicOrbit_card_pos I.1).ne'
        exact mul_inv_cancel₀ hne
      · simp only [hIJ, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [star_basisState, basisState_bosonic_def, basisState_bosonic_def]
        split_ifs with hxI hxJ
        · exact absurd (bosonicOrbit_eq_of_mem hxI hxJ) hIJ
        · simp
        · simp
        · simp
  | fermionic =>
      by_cases hIJ : I = J
      · subst hIJ
        simp only [↓reduceIte]
        let emb : Equiv.Perm (Fin N) ↪ (Fin N → Fin Nb) :=
          ⟨fun σ ↦ I.1 ∘ σ, fun σ τ h ↦ Equiv.ext fun k ↦ I.2.injective (congr_fun h k)⟩
        have hsupp : ∀ x : Fin N → Fin Nb, x ∉ Finset.univ.map emb →
            star (basisState I x) * basisState I x = 0 := by
          intro x hx
          have hnot : ¬ ∃ σ : Equiv.Perm (Fin N), x = I.1 ∘ σ := by
            rintro ⟨σ, rfl⟩
            exact hx (Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, rfl⟩)
          rw [basisState_fermionic_eq_zero_of_not_mem_orbit I hnot, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
          (fun x _ hx ↦ hsupp x hx), Finset.sum_map]
        have hpos : (0 : ℝ) < (Nat.factorial N : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos N)
        have hterm : ∀ σ : Equiv.Perm (Fin N),
            star (basisState I (emb σ)) * basisState I (emb σ) =
              ((Nat.factorial N : ℂ))⁻¹ := by
          intro σ
          rw [star_basisState]
          change basisState I (I.1 ∘ σ) * basisState I (I.1 ∘ σ) = _
          rw [basisState_fermionic_comp_self]
          have hsq : Real.sqrt (Nat.factorial N : ℝ) * Real.sqrt (Nat.factorial N : ℝ) =
              (Nat.factorial N : ℝ) := Real.mul_self_sqrt hpos.le
          calc
            (((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) * (Equiv.Perm.sign σ : ℂ)) *
                (((Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℂ) * (Equiv.Perm.sign σ : ℂ)) =
                (((Real.sqrt (Nat.factorial N : ℝ) *
                  Real.sqrt (Nat.factorial N : ℝ))⁻¹ : ℝ) : ℂ) *
                  ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ)) := by
                  push_cast
                  ring
            _ = ((Nat.factorial N : ℂ))⁻¹ := by
                  rw [perm_sign_mul_self, mul_one, hsq]
                  push_cast
                  rfl
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        have hne : (Nat.factorial N : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.factorial_pos N).ne'
        exact mul_inv_cancel₀ hne
      · simp only [hIJ, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hxI : ∃ σ : Equiv.Perm (Fin N), x = I.1 ∘ σ
        · by_cases hxJ : ∃ τ : Equiv.Perm (Fin N), x = J.1 ∘ τ
          · rcases hxI with ⟨σ, rfl⟩
            rcases hxJ with ⟨τ, hτ⟩
            exact absurd (fermionic_eq_of_comp_perm hτ) hIJ
          · rw [basisState_fermionic_eq_zero_of_not_mem_orbit J hxJ, mul_zero]
        · rw [basisState_fermionic_eq_zero_of_not_mem_orbit I hxI, star_zero, zero_mul]

/-! ### Algebraic properties and gauge injectivity of `oneBodyPotentialOp` and `oneRDM` -/

private theorem star_configOneBodyKernel {Nb N : ℕ} {v : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hv : v.IsHermitian) (x y : Fin N → Fin Nb) :
    star (configOneBodyKernel v x y) = configOneBodyKernel v y x := by
  rw [configOneBodyKernel_def, configOneBodyKernel_def, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : (∀ m : Fin N, m ≠ k → x m = y m) ↔ (∀ m : Fin N, m ≠ k → y m = x m) :=
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm
  rw [if_congr heq rfl rfl]
  split_ifs
  · exact congr_fun (congr_fun hv.eq (y k)) (x k)
  · simp

private theorem configOneBodyKernel_zero {Nb N : ℕ} (x y : Fin N → Fin Nb) :
    configOneBodyKernel (0 : Matrix (Fin Nb) (Fin Nb) ℂ) x y = 0 := by
  rw [configOneBodyKernel_def]
  simp

private theorem configOneBodyKernel_add {Nb N : ℕ} (v w : Matrix (Fin Nb) (Fin Nb) ℂ)
    (x y : Fin N → Fin Nb) :
    configOneBodyKernel (v + w) x y =
      configOneBodyKernel v x y + configOneBodyKernel w x y := by
  rw [configOneBodyKernel_def, configOneBodyKernel_def, configOneBodyKernel_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

private theorem configOneBodyKernel_smul {R : Type*} [Semiring R] [Module R ℂ]
    {Nb N : ℕ} (c : R) (v : Matrix (Fin Nb) (Fin Nb) ℂ) (x y : Fin N → Fin Nb) :
    configOneBodyKernel (c • v) x y = c • configOneBodyKernel v x y := by
  rw [configOneBodyKernel_def, configOneBodyKernel_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

private theorem configOneBodyKernel_sub {Nb N : ℕ} (v w : Matrix (Fin Nb) (Fin Nb) ℂ)
    (x y : Fin N → Fin Nb) :
    configOneBodyKernel (v - w) x y =
      configOneBodyKernel v x y - configOneBodyKernel w x y := by
  rw [configOneBodyKernel_def, configOneBodyKernel_def, configOneBodyKernel_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

private theorem configOneBodyKernel_smul_one {Nb N : ℕ} (c : ℂ) (x y : Fin N → Fin Nb) :
    configOneBodyKernel (c • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)) x y =
      if x = y then (c * (N : ℂ)) else 0 := by
  classical
  rw [configOneBodyKernel_def]
  have hterm : ∀ k : Fin N,
      (if ∀ m : Fin N, m ≠ k → x m = y m then
        (c • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)) (x k) (y k) else 0) =
        if x = y then c else 0 := by
    intro k
    by_cases hxy : x = y
    · subst hxy
      simp
    · split_ifs with hm
      · have hne : x k ≠ y k := by
          intro hxk
          apply hxy
          refine funext fun m ↦ ?_
          by_cases hmk : m = k
          · subst hmk; exact hxk
          · exact hm m hmk
        simp [hne]
      · rfl
  simp_rw [hterm]
  split_ifs <;> simp [mul_comm]

/-- A Hermitian one-body potential induces a Hermitian `N`-particle operator. -/
theorem oneBodyPotentialOp_isHermitian {s : ParticleStatistics} {Nb N : ℕ}
    {v : Matrix (Fin Nb) (Fin Nb) ℂ} (hv : v.IsHermitian) :
    (oneBodyPotentialOp s Nb N v).IsHermitian := by
  ext I J
  rw [Matrix.conjTranspose_apply, oneBodyPotentialOp_apply, oneBodyPotentialOp_apply, star_sum]
  simp_rw [star_sum, star_mul', star_star, star_configOneBodyKernel hv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- The zero one-body potential induces the zero `N`-particle operator. -/
@[simp]
theorem oneBodyPotentialOp_zero (s : ParticleStatistics) (Nb N : ℕ) :
    oneBodyPotentialOp s Nb N 0 = 0 := by
  ext I J
  simp [oneBodyPotentialOp_apply, configOneBodyKernel_zero]

/-- Second quantization of one-body potentials preserves addition. -/
theorem oneBodyPotentialOp_add (s : ParticleStatistics) (Nb N : ℕ)
    (v w : Matrix (Fin Nb) (Fin Nb) ℂ) :
    oneBodyPotentialOp s Nb N (v + w) =
      oneBodyPotentialOp s Nb N v + oneBodyPotentialOp s Nb N w := by
  ext I J
  simp only [oneBodyPotentialOp_apply, Matrix.add_apply, configOneBodyKernel_add]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

/-- Second quantization of one-body potentials commutes with scalar multiplication. -/
theorem oneBodyPotentialOp_smul {R : Type*} [Semiring R] [Module R ℂ]
    [IsScalarTower R ℂ ℂ] [SMulCommClass R ℂ ℂ]
    (s : ParticleStatistics) (Nb N : ℕ) (c : R) (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    oneBodyPotentialOp s Nb N (c • v) = c • oneBodyPotentialOp s Nb N v := by
  ext I J
  simp only [oneBodyPotentialOp_apply, Matrix.smul_apply, configOneBodyKernel_smul]
  simp_rw [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]

/-- Second quantization of one-body potentials preserves subtraction. -/
theorem oneBodyPotentialOp_sub (s : ParticleStatistics) (Nb N : ℕ)
    (v w : Matrix (Fin Nb) (Fin Nb) ℂ) :
    oneBodyPotentialOp s Nb N (v - w) =
      oneBodyPotentialOp s Nb N v - oneBodyPotentialOp s Nb N w := by
  ext I J
  simp only [oneBodyPotentialOp_apply, Matrix.sub_apply, configOneBodyKernel_sub]
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- A scalar multiple `c • 1` of the identity one-body potential acts on `ℋ_{N,±}` as `(c * N) • 1`.
-/
theorem oneBodyPotentialOp_smul_one (s : ParticleStatistics) (Nb N : ℕ) (c : ℂ) :
    oneBodyPotentialOp s Nb N (c • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)) =
      (c * (N : ℂ)) • (1 : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) := by
  classical
  ext I J
  rw [oneBodyPotentialOp_apply]
  simp_rw [configOneBodyKernel_smul_one]
  have hrow : ∀ x : Fin N → Fin Nb,
      (∑ y : Fin N → Fin Nb,
        star (basisState I x) * (if x = y then c * (N : ℂ) else 0) * basisState J y) =
        (c * (N : ℂ)) * (star (basisState I x) * basisState J x) := by
    intro x
    have hterm : ∀ y : Fin N → Fin Nb,
        star (basisState I x) * (if x = y then c * (N : ℂ) else 0) * basisState J y =
          if y = x then (c * (N : ℂ)) * (star (basisState I x) * basisState J x) else 0 := by
      intro y
      by_cases hy : y = x
      · subst hy; simp; ring
      · have hxy : x ≠ y := Ne.symm hy
        simp [hy, hxy]
    simp_rw [hterm]
    simp
  simp_rw [hrow, ← Finset.mul_sum, sum_star_basisState_mul_basisState]
  simp [Matrix.one_apply]

private def constBosonicConfig {Nb N : ℕ} (i : Fin Nb) : ConfigIndex .bosonic Nb N :=
  ⟨fun _ ↦ i, monotone_const⟩

private theorem bosonicOrbit_const {Nb N : ℕ} (i : Fin Nb) :
    bosonicOrbit (fun _ : Fin N ↦ i) = {fun _ ↦ i} := by
  ext x
  rw [mem_bosonicOrbit_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, rfl⟩
    rfl
  · rintro rfl
    exact ⟨1, rfl⟩

private theorem basisState_constBosonicConfig {Nb N : ℕ} (i : Fin Nb) (x : Fin N → Fin Nb) :
    basisState (constBosonicConfig (N := N) i) x = if x = (fun _ ↦ i) then 1 else 0 := by
  rw [basisState_bosonic_def]
  change (if x ∈ bosonicOrbit (fun _ ↦ i) then
    ((Real.sqrt ((bosonicOrbit (fun _ ↦ i)).card : ℝ))⁻¹ : ℂ) else 0) = _
  rw [bosonicOrbit_const]
  simp

private theorem oneBodyPotentialOp_constBosonicConfig_diag {Nb N : ℕ}
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) (i : Fin Nb) :
    oneBodyPotentialOp .bosonic Nb N v (constBosonicConfig i) (constBosonicConfig i) =
      (N : ℂ) * v i i := by
  classical
  let c : Fin N → Fin Nb := fun _ ↦ i
  rw [oneBodyPotentialOp_apply]
  simp_rw [basisState_constBosonicConfig]
  have hsum :
      (∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
        star (if x = c then (1 : ℂ) else 0) * configOneBodyKernel v x y *
          (if y = c then (1 : ℂ) else 0)) =
        configOneBodyKernel v c c := by
    have hx : ∀ x : Fin N → Fin Nb,
        (∑ y : Fin N → Fin Nb,
          star (if x = c then (1 : ℂ) else 0) * configOneBodyKernel v x y *
            (if y = c then (1 : ℂ) else 0)) =
          if x = c then configOneBodyKernel v c c else 0 := by
      intro x
      by_cases hx0 : x = c
      · subst hx0; simp
      · simp [hx0]
    simp_rw [hx]
    simp
  rw [hsum, configOneBodyKernel_def]
  simp [c]

private def fermionicOfFinset {Nb N : ℕ} (S : Finset (Fin Nb)) (hS : S.card = N) :
    ConfigIndex .fermionic Nb N :=
  ⟨fun k ↦ (S.orderIsoOfFin hS k).1, fun _ _ hab ↦ (S.orderIsoOfFin hS).strictMono hab⟩

private theorem image_fermionicOfFinset {Nb N : ℕ} (S : Finset (Fin Nb)) (hS : S.card = N) :
    Finset.univ.image (fermionicOfFinset S hS).1 = S := by
  ext a
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact (S.orderIsoOfFin hS k).2
  · intro ha
    refine ⟨(S.orderIsoOfFin hS).symm ⟨a, ha⟩, Finset.mem_univ _, ?_⟩
    change ((S.orderIsoOfFin hS) ((S.orderIsoOfFin hS).symm ⟨a, ha⟩)).1 = a
    simp

private theorem range_fermionicOfFinset {Nb N : ℕ} (S : Finset (Fin Nb)) (hS : S.card = N) :
    Set.range (fermionicOfFinset S hS).1 = (S : Set (Fin Nb)) := by
  ext a
  simp only [Set.mem_range, SetLike.mem_coe]
  constructor
  · rintro ⟨k, rfl⟩
    have hk : (fermionicOfFinset S hS).1 k ∈ Finset.univ.image (fermionicOfFinset S hS).1 :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rwa [image_fermionicOfFinset] at hk
  · intro ha
    rw [← image_fermionicOfFinset S hS, Finset.mem_image] at ha
    rcases ha with ⟨k, _, hk⟩
    exact ⟨k, hk⟩

private theorem perm_eq_of_forall_ne {N : ℕ} {σ τ : Equiv.Perm (Fin N)} (k : Fin N)
    (h : ∀ m : Fin N, m ≠ k → σ m = τ m) : σ = τ := by
  refine Equiv.ext fun m ↦ ?_
  by_cases hmk : m = k
  · subst hmk
    by_contra hne
    have hpre : σ.symm (τ m) ≠ m := by
      intro heq
      have happ := congr_arg σ heq
      rw [Equiv.apply_symm_apply] at happ
      exact hne happ.symm
    have heq2 := h (σ.symm (τ m)) hpre
    rw [Equiv.apply_symm_apply] at heq2
    exact hpre (τ.injective heq2).symm
  · exact h m hmk

private theorem oneBodyPotentialOp_fermionic_diag {Nb N : ℕ}
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) (I : ConfigIndex .fermionic Nb N) :
    oneBodyPotentialOp .fermionic Nb N v I I =
      ∑ a ∈ Finset.univ.image I.1, v a a := by
  classical
  rw [oneBodyPotentialOp_apply]
  have hoff : ∀ x y : Fin N → Fin Nb, x ≠ y →
      star (basisState I x) * configOneBodyKernel v x y * basisState I y = 0 := by
    intro x y hxy
    by_cases hx : ∃ σ : Equiv.Perm (Fin N), x = I.1 ∘ σ
    · by_cases hy : ∃ τ : Equiv.Perm (Fin N), y = I.1 ∘ τ
      · rcases hx with ⟨σ, rfl⟩
        rcases hy with ⟨τ, rfl⟩
        have hker : configOneBodyKernel v (I.1 ∘ σ) (I.1 ∘ τ) = 0 := by
          rw [configOneBodyKernel_def]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs with hm
          · have hστ : σ = τ := perm_eq_of_forall_ne k fun m hmk ↦ I.2.injective (hm m hmk)
            subst hστ
            exact absurd rfl hxy
          · rfl
        rw [hker, mul_zero, zero_mul]
      · rw [basisState_fermionic_eq_zero_of_not_mem_orbit I hy, mul_zero]
    · rw [basisState_fermionic_eq_zero_of_not_mem_orbit I hx, star_zero, zero_mul, zero_mul]
  have hrow : ∀ x : Fin N → Fin Nb,
      (∑ y : Fin N → Fin Nb,
        star (basisState I x) * configOneBodyKernel v x y * basisState I y) =
        configOneBodyKernel v x x * (star (basisState I x) * basisState I x) := by
    intro x
    rw [Finset.sum_eq_single x]
    · ring
    · intro y _ hyx
      exact hoff x y hyx.symm
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp_rw [hrow]
  have hdiag : ∀ x : Fin N → Fin Nb,
      configOneBodyKernel v x x * (star (basisState I x) * basisState I x) =
        (∑ k : Fin N, v (I.1 k) (I.1 k)) * (star (basisState I x) * basisState I x) := by
    intro x
    by_cases hx : ∃ σ : Equiv.Perm (Fin N), x = I.1 ∘ σ
    · rcases hx with ⟨σ, rfl⟩
      congr 1
      rw [configOneBodyKernel_def]
      simp only [ne_eq, implies_true, ↓reduceIte, Function.comp_apply]
      exact Equiv.sum_comp σ (fun k ↦ v (I.1 k) (I.1 k))
    · rw [basisState_fermionic_eq_zero_of_not_mem_orbit I hx]
      simp
  simp_rw [hdiag, ← Finset.mul_sum, sum_star_basisState_mul_basisState]
  simp only [↓reduceIte, mul_one]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ I.2.injective h)]

/-- Orthonormal completeness of `basisState` on symmetric bosonic `N`-particle wavefunctions. -/
theorem basisState_bosonic_expansion {Nb N : ℕ} (f : (Fin N → Fin Nb) → ℂ)
    (hf : ∀ (z : Fin N → Fin Nb) (σ : Equiv.Perm (Fin N)), f (z ∘ σ) = f z)
    (x : Fin N → Fin Nb) :
    ∑ K : ConfigIndex .bosonic Nb N,
      (∑ z : Fin N → Fin Nb, star (basisState K z) * f z) * basisState K x = f x := by
  classical
  let K₀ : ConfigIndex .bosonic Nb N := ⟨x ∘ Tuple.sort x, Tuple.monotone_sort x⟩
  have hxK₀ : x ∈ bosonicOrbit K₀.1 := by
    rw [mem_bosonicOrbit_iff]
    refine ⟨(Tuple.sort x)⁻¹, funext fun m ↦ ?_⟩
    change x ((Tuple.sort x) ((Tuple.sort x).symm m)) = x m
    rw [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single K₀]
  · rw [Finset.sum_mul]
    have hterm : ∀ z : Fin N → Fin Nb,
        star (basisState K₀ z) * f z * basisState K₀ x =
          f x * (star (basisState K₀ z) * basisState K₀ z) := by
      intro z
      by_cases hz : z ∈ bosonicOrbit K₀.1
      · rcases mem_bosonicOrbit_iff.mp hz with ⟨σ, rfl⟩
        have hfz : f (K₀.1 ∘ σ) = f x := by
          have hcomp : K₀.1 ∘ σ = x ∘ ⇑(Tuple.sort x * σ) := rfl
          rw [hcomp, hf]
        have hb : basisState K₀ x = basisState K₀ (K₀.1 ∘ σ) := by
          rw [basisState_bosonic_def, basisState_bosonic_def,
            ite_eq_left_iff.mpr fun h ↦ absurd hxK₀ h,
            ite_eq_left_iff.mpr fun h ↦ absurd hz h]
        rw [hfz, hb]
        ring
      · have hb0 : basisState K₀ z = 0 := by
          rw [basisState_bosonic_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]
        simp [hb0]
    simp_rw [hterm, ← Finset.mul_sum, sum_star_basisState_mul_basisState]
    simp
  · intro K _ hK
    have hxK : x ∉ bosonicOrbit K.1 := fun hx ↦ hK (bosonicOrbit_eq_of_mem hx hxK₀)
    have hb0 : basisState K x = 0 := by
      rw [basisState_bosonic_def, ite_eq_right_iff.mpr fun h ↦ absurd h hxK]
    rw [hb0, mul_zero]
  · intro hK; exact absurd (Finset.mem_univ _) hK

/-- Orthonormal completeness of `basisState` on antisymmetric fermionic `N`-particle wavefunctions.
-/
theorem basisState_fermionic_expansion {Nb N : ℕ} (f : (Fin N → Fin Nb) → ℂ)
    (hf : ∀ (z : Fin N → Fin Nb) (σ : Equiv.Perm (Fin N)),
      f (z ∘ σ) = (Equiv.Perm.sign σ : ℂ) * f z)
    (x : Fin N → Fin Nb) :
    ∑ K : ConfigIndex .fermionic Nb N,
      (∑ z : Fin N → Fin Nb, star (basisState K z) * f z) * basisState K x = f x := by
  classical
  by_cases hx : Function.Injective x
  · let K₀ : ConfigIndex .fermionic Nb N :=
      ⟨x ∘ Tuple.sort x,
        (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)⟩
    have hx_eq : x = K₀.1 ∘ ⇑((Tuple.sort x)⁻¹) := funext fun m ↦ by
      change x m = x ((Tuple.sort x) ((Tuple.sort x).symm m))
      rw [Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single K₀]
    · rw [Finset.sum_mul]
      have hterm : ∀ z : Fin N → Fin Nb,
          star (basisState K₀ z) * f z * basisState K₀ x =
            f x * (star (basisState K₀ z) * basisState K₀ z) := by
        intro z
        by_cases hz : ∃ τ : Equiv.Perm (Fin N), z = K₀.1 ∘ τ
        · rcases hz with ⟨τ, rfl⟩
          let π : Equiv.Perm (Fin N) := Tuple.sort x * τ
          have hz_eq : K₀.1 ∘ τ = x ∘ π := rfl
          have hxz_eq : x = (K₀.1 ∘ τ) ∘ ⇑(π⁻¹) := funext fun m ↦ by
            change x m = x (π (π.symm m))
            rw [Equiv.apply_symm_apply]
          have hfz : f (K₀.1 ∘ τ) = (Equiv.Perm.sign π : ℂ) * f x := by
            rw [hz_eq, hf]
          have hbx : basisState K₀ x =
              (Equiv.Perm.sign π⁻¹ : ℂ) * basisState K₀ (K₀.1 ∘ τ) := by
            conv_lhs => rw [hxz_eq]
            exact basisState_fermionic_perm K₀ (K₀.1 ∘ τ) π⁻¹
          have hsign : (Equiv.Perm.sign π : ℂ) * (Equiv.Perm.sign π⁻¹ : ℂ) = 1 := by
            rw [map_inv]
            rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
          rw [hfz, hbx]
          calc
            star (basisState K₀ (K₀.1 ∘ τ)) * ((Equiv.Perm.sign π : ℂ) * f x) *
                ((Equiv.Perm.sign π⁻¹ : ℂ) * basisState K₀ (K₀.1 ∘ τ)) =
                ((Equiv.Perm.sign π : ℂ) * (Equiv.Perm.sign π⁻¹ : ℂ)) *
                  (f x * (star (basisState K₀ (K₀.1 ∘ τ)) * basisState K₀ (K₀.1 ∘ τ))) := by ring
            _ = f x * (star (basisState K₀ (K₀.1 ∘ τ)) * basisState K₀ (K₀.1 ∘ τ)) := by
                rw [hsign, one_mul]
        · simp [basisState_fermionic_eq_zero_of_not_mem_orbit K₀ hz]
      simp_rw [hterm, ← Finset.mul_sum, sum_star_basisState_mul_basisState]
      simp
    · intro K _ hK
      have hnot : ¬ ∃ τ : Equiv.Perm (Fin N), x = K.1 ∘ τ := by
        rintro ⟨τ, hτ⟩
        exact hK (fermionic_eq_of_comp_perm (hτ.symm.trans hx_eq))
      rw [basisState_fermionic_eq_zero_of_not_mem_orbit K hnot, mul_zero]
    · intro hK; exact absurd (Finset.mem_univ _) hK
  · have hnot_inj : ∃ a b : Fin N, a ≠ b ∧ x a = x b := by
      by_contra hall
      push Not at hall
      exact hx fun a b hab ↦ by_contra fun hne ↦ hall a b hne hab
    rcases hnot_inj with ⟨a, b, hab, hxab⟩
    have hxswap : x ∘ Equiv.swap a b = x := funext fun m ↦ by
      dsimp [Function.comp_apply]
      rcases eq_or_ne m a with rfl | hma
      · rw [Equiv.swap_apply_left, hxab.symm]
      · rcases eq_or_ne m b with rfl | hmb
        · rw [Equiv.swap_apply_right, hxab]
        · rw [Equiv.swap_apply_of_ne_of_ne hma hmb]
    have hfx : f x = 0 := by
      have h1 := hf x (Equiv.swap a b)
      rw [hxswap, Equiv.Perm.sign_swap hab] at h1
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
      linear_combination h1 / 2
    rw [hfx]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    have hnot : ¬ ∃ τ : Equiv.Perm (Fin N), x = K.1 ∘ τ := by
      rintro ⟨τ, rfl⟩
      exact hx (K.2.injective.comp τ.injective)
    rw [basisState_fermionic_eq_zero_of_not_mem_orbit K hnot, mul_zero]

/-- Canonical `N`-particle tensor-product lift `U^{⊗ N}` of a one-body matrix `U` represented in the
orthonormal configuration basis of `ℋ_{N,±}`. -/
def liftMatrix {s : ParticleStatistics} {Nb N : ℕ}
    (U : Matrix (Fin Nb) (Fin Nb) ℂ) :
    Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ :=
  Matrix.of fun I J ↦
    ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
      star (basisState I x) * (∏ k : Fin N, U (x k) (y k)) * basisState J y

theorem liftMatrix_def {s : ParticleStatistics} {Nb N : ℕ}
    (U : Matrix (Fin Nb) (Fin Nb) ℂ) :
    liftMatrix (s := s) (N := N) U =
      Matrix.of fun I J ↦
        ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
          star (basisState I x) * (∏ k : Fin N, U (x k) (y k)) * basisState J y := by
  rw [liftMatrix]

private theorem sum_liftMatrix_mul_basisState {s : ParticleStatistics} {Nb N : ℕ}
    (U : Matrix (Fin Nb) (Fin Nb) ℂ) (J : ConfigIndex s Nb N) (x : Fin N → Fin Nb) :
    ∑ K : ConfigIndex s Nb N, liftMatrix U K J * basisState K x =
      ∑ y : Fin N → Fin Nb, (∏ k : Fin N, U (x k) (y k)) * basisState J y := by
  let f : (Fin N → Fin Nb) → ℂ := fun z ↦
    ∑ y : Fin N → Fin Nb, (∏ k : Fin N, U (z k) (y k)) * basisState J y
  have hentry : ∀ K : ConfigIndex s Nb N,
      liftMatrix U K J = ∑ z : Fin N → Fin Nb, star (basisState K z) * f z := by
    intro K
    simp only [liftMatrix, Matrix.of_apply, f, Finset.mul_sum, mul_assoc]
  simp_rw [hentry]
  let permEquiv : Equiv.Perm (Fin N) → ((Fin N → Fin Nb) ≃ (Fin N → Fin Nb)) :=
    fun σ ↦
      { toFun := fun y ↦ y ∘ σ
        invFun := fun y ↦ y ∘ ⇑(σ⁻¹)
        left_inv := fun y ↦ funext fun m ↦ by simp
        right_inv := fun y ↦ funext fun m ↦ by simp }
  cases s with
  | bosonic =>
      refine basisState_bosonic_expansion f (fun z σ ↦ ?_) x
      simp only [f]
      rw [← Equiv.sum_comp (permEquiv σ)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [permEquiv, Equiv.coe_fn_mk, Function.comp_apply]
      have hprod : (∏ k : Fin N, U (z (σ k)) (y (σ k))) = ∏ k : Fin N, U (z k) (y k) :=
        Equiv.prod_comp σ (fun k ↦ U (z k) (y k))
      rw [hprod, basisState_bosonic_perm]
  | fermionic =>
      refine basisState_fermionic_expansion f (fun z σ ↦ ?_) x
      simp only [f, Finset.mul_sum]
      rw [← Equiv.sum_comp (permEquiv σ)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [permEquiv, Equiv.coe_fn_mk, Function.comp_apply]
      have hprod : (∏ k : Fin N, U (z (σ k)) (y (σ k))) = ∏ k : Fin N, U (z k) (y k) :=
        Equiv.prod_comp σ (fun k ↦ U (z k) (y k))
      rw [hprod, basisState_fermionic_perm]
      ring

/-- Lifting the identity one-body matrix gives the identity `N`-particle matrix. -/
theorem liftMatrix_one {s : ParticleStatistics} {Nb N : ℕ} :
    liftMatrix (s := s) (N := N) (1 : Matrix (Fin Nb) (Fin Nb) ℂ) = 1 := by
  classical
  ext I J
  simp only [liftMatrix, Matrix.of_apply]
  have hprod : ∀ x y : Fin N → Fin Nb,
      (∏ k : Fin N, (1 : Matrix (Fin Nb) (Fin Nb) ℂ) (x k) (y k)) =
        if x = y then 1 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
      rcases Function.ne_iff.mp hxy with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  simp_rw [hprod]
  have hrow : ∀ x : Fin N → Fin Nb,
      (∑ y : Fin N → Fin Nb,
        star (basisState I x) * (if x = y then 1 else 0) * basisState J y) =
        star (basisState I x) * basisState J x := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  simp_rw [hrow, sum_star_basisState_mul_basisState]
  simp [Matrix.one_apply]

/-- The `N`-particle lift commutes with conjugate transposition. -/
theorem liftMatrix_conjTranspose {s : ParticleStatistics} {Nb N : ℕ}
    (U : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (liftMatrix (s := s) (N := N) U)ᴴ = liftMatrix (s := s) (N := N) Uᴴ := by
  ext I J
  simp only [Matrix.conjTranspose_apply, liftMatrix, Matrix.of_apply, star_sum, star_mul',
    star_star, star_prod]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- The `N`-particle lift preserves matrix multiplication. -/
theorem liftMatrix_mul {s : ParticleStatistics} {Nb N : ℕ}
    (U V : Matrix (Fin Nb) (Fin Nb) ℂ) :
    liftMatrix (s := s) (N := N) (U * V) =
      liftMatrix (s := s) (N := N) U * liftMatrix (s := s) (N := N) V := by
  ext I J
  rw [Matrix.mul_apply]
  have hU_apply : ∀ K : ConfigIndex s Nb N,
      liftMatrix U I K =
        ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
          star (basisState I x) * (∏ k : Fin N, U (x k) (y k)) * basisState K y :=
    fun _ ↦ rfl
  have hrhs :
      ∑ K : ConfigIndex s Nb N, liftMatrix U I K * liftMatrix V K J =
        ∑ x : Fin N → Fin Nb, star (basisState I x) *
          ∑ y : Fin N → Fin Nb, (∏ k : Fin N, U (x k) (y k)) *
            (∑ K : ConfigIndex s Nb N, liftMatrix V K J * basisState K y) := by
    simp_rw [hU_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
    ring
  rw [hrhs]
  simp_rw [sum_liftMatrix_mul_basisState]
  rw [liftMatrix_def, Matrix.of_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hrow :
      star (basisState I x) *
          (∑ y : Fin N → Fin Nb, (∏ k : Fin N, U (x k) (y k)) *
            ∑ z : Fin N → Fin Nb, (∏ k : Fin N, V (y k) (z k)) * basisState J z) =
        ∑ z : Fin N → Fin Nb,
          star (basisState I x) *
            (∑ y : Fin N → Fin Nb, ∏ k : Fin N, (U (x k) (y k) * V (y k) (z k))) *
              basisState J z := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [hrow]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hmul : (∏ k : Fin N, (U * V) (x k) (z k)) =
      ∑ y : Fin N → Fin Nb, ∏ k : Fin N, (U (x k) (y k) * V (y k) (z k)) := by
    simp_rw [Matrix.mul_apply]
    exact Fintype.prod_sum (fun k b ↦ U (x k) b * V b (z k))
  rw [hmul]

private theorem sum_prod_configOneBodyKernel {Nb N : ℕ}
    {U : Matrix (Fin Nb) (Fin Nb) ℂ} (hU : Uᴴ * U = 1)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) (z w : Fin N → Fin Nb) :
    (∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
      (∏ m : Fin N, star (U (x m) (z m))) * configOneBodyKernel v x y *
        (∏ m : Fin N, U (y m) (w m))) =
      configOneBodyKernel (Uᴴ * v * U) z w := by
  classical
  simp_rw [configOneBodyKernel_def, Finset.mul_sum, Finset.sum_mul]
  trans (∑ k : Fin N, ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
      (∏ m : Fin N, star (U (x m) (z m))) *
        (if ∀ m : Fin N, m ≠ k → x m = y m then v (x k) (y k) else 0) *
        (∏ m : Fin N, U (y m) (w m)))
  · trans (∑ x : Fin N → Fin Nb, ∑ k : Fin N, ∑ y : Fin N → Fin Nb,
        (∏ m : Fin N, star (U (x m) (z m))) *
          (if ∀ m : Fin N, m ≠ k → x m = y m then v (x k) (y k) else 0) *
          (∏ m : Fin N, U (y m) (w m)))
    · refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hy_sum : ∀ x : Fin N → Fin Nb,
        (∑ y : Fin N → Fin Nb,
          (∏ m : Fin N, star (U (x m) (z m))) *
            (if ∀ m : Fin N, m ≠ k → x m = y m then v (x k) (y k) else 0) *
            (∏ m : Fin N, U (y m) (w m))) =
          ∑ b : Fin Nb,
            (∏ m : Fin N, star (U (x m) (z m))) * v (x k) b *
              (∏ m : Fin N, U (Function.update x k b m) (w m)) := by
      intro x
      have hsub : (Finset.univ.image (Function.update x k) : Finset (Fin N → Fin Nb)) ⊆
          Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hcond : ∀ m : Fin N, m ≠ k → x m = Function.update x k b m :=
            fun m hm ↦ (Function.update_of_ne hm b x).symm
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, Function.update_self]
        · intro b₁ _ b₂ _ hb
          have hbk := congr_fun hb k
          simpa only [Function.update_self] using hbk
      · intro y _ hy
        have hnot : ¬ ∀ m : Fin N, m ≠ k → x m = y m := by
          intro hm
          refine hy (Finset.mem_image.mpr ⟨y k, Finset.mem_univ _, funext fun m ↦ ?_⟩)
          by_cases hmk : m = k
          · subst hmk; simp
          · simp [hmk, hm m hmk]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero, zero_mul]
    simp_rw [hy_sum]
    let F : Fin N → Fin Nb → ℂ := fun m a ↦
      if m = k then ∑ b : Fin Nb, star (U a (z k)) * v a b * U b (w k)
      else star (U a (z m)) * U a (w m)
    have hx_term : ∀ x : Fin N → Fin Nb,
        (∑ b : Fin Nb,
          (∏ m : Fin N, star (U (x m) (z m))) * v (x k) b *
            (∏ m : Fin N, U (Function.update x k b m) (w m))) =
          ∏ m : Fin N, F m (x m) := by
      intro x
      rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ F m (x m)) (Finset.mem_univ k)]
      have hFk : F k (x k) = ∑ b : Fin Nb, star (U (x k) (z k)) * v (x k) b * U b (w k) := by
        simp [F]
      have hFne : ∏ m ∈ Finset.univ.erase k, F m (x m) =
          ∏ m ∈ Finset.univ.erase k, (star (U (x m) (z m)) * U (x m) (w m)) := by
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        simp [F, Finset.ne_of_mem_erase hm]
      rw [hFk, hFne, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ star (U (x m) (z m))) (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ
          (fun m ↦ U (Function.update x k b m) (w m)) (Finset.mem_univ k),
        Function.update_self]
      have hupd : ∏ m ∈ Finset.univ.erase k, U (Function.update x k b m) (w m) =
          ∏ m ∈ Finset.univ.erase k, U (x m) (w m) := by
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      rw [hupd, Finset.prod_mul_distrib]
      ring
    simp_rw [hx_term]
    rw [← Fintype.prod_sum,
      ← Finset.mul_prod_erase Finset.univ (fun m ↦ ∑ a : Fin Nb, F m a) (Finset.mem_univ k)]
    have hsum_k : (∑ a : Fin Nb, F k a) = (Uᴴ * v * U) (z k) (w k) := by
      simp only [F, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hsum_ne : ∀ m ∈ Finset.univ.erase k,
        (∑ a : Fin Nb, F m a) = if z m = w m then 1 else 0 := by
      intro m hm
      have hmk : m ≠ k := Finset.ne_of_mem_erase hm
      have h1 : (∑ a : Fin Nb, F m a) = (Uᴴ * U) (z m) (w m) := by
        simp [F, hmk, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [h1, hU, Matrix.one_apply]
    rw [hsum_k]
    by_cases hzw : ∀ m : Fin N, m ≠ k → z m = w m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hzw h]
      have hprod1 : (∏ m ∈ Finset.univ.erase k, ∑ a : Fin Nb, F m a) = 1 := by
        refine Finset.prod_eq_one fun m hm ↦ ?_
        rw [hsum_ne m hm, ite_eq_left_iff.mpr fun h ↦ absurd (hzw m (Finset.ne_of_mem_erase hm)) h]
      rw [hprod1, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzw]
      push Not at hzw
      rcases hzw with ⟨m₀, hm₀k, hzm₀⟩
      have hprod0 : (∏ m ∈ Finset.univ.erase k, ∑ a : Fin Nb, F m a) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm₀k, Finset.mem_univ m₀⟩) ?_
        rw [hsum_ne m₀ (Finset.mem_erase.mpr ⟨hm₀k, Finset.mem_univ m₀⟩),
          ite_eq_right_iff.mpr fun h ↦ absurd h hzm₀]
      rw [hprod0, mul_zero]

/-- Unitary equivariance of second quantization under the `N`-particle lift `liftMatrix`. -/
theorem conjTranspose_liftMatrix_oneBodyPotentialOp {s : ParticleStatistics} {Nb N : ℕ}
    {U : Matrix (Fin Nb) (Fin Nb) ℂ} (hU : Uᴴ * U = 1)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (liftMatrix (s := s) (N := N) U)ᴴ * oneBodyPotentialOp s Nb N v *
        liftMatrix (s := s) (N := N) U =
      oneBodyPotentialOp s Nb N (Uᴴ * v * U) := by
  ext I J
  have hlhs :
      ((liftMatrix (s := s) (N := N) U)ᴴ * oneBodyPotentialOp s Nb N v *
          liftMatrix (s := s) (N := N) U) I J =
        ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
          star (∑ K : ConfigIndex s Nb N, liftMatrix U K I * basisState K x) *
            configOneBodyKernel v x y *
            (∑ L : ConfigIndex s Nb N, liftMatrix U L J * basisState L y) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, oneBodyPotentialOp_apply,
      Finset.mul_sum, Finset.sum_mul]
    have h1 :
        (∑ L : ConfigIndex s Nb N, ∑ K : ConfigIndex s Nb N,
          ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
            star (liftMatrix U K I) *
              (star (basisState K x) * configOneBodyKernel v x y * basisState L y) *
              liftMatrix U L J) =
        ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
          ∑ K : ConfigIndex s Nb N, ∑ L : ConfigIndex s Nb N,
            star (liftMatrix U K I) *
              (star (basisState K x) * configOneBodyKernel v x y * basisState L y) *
              liftMatrix U L J := by
      trans (∑ L : ConfigIndex s Nb N, ∑ x : Fin N → Fin Nb,
          ∑ y : Fin N → Fin Nb, ∑ K : ConfigIndex s Nb N,
            star (liftMatrix U K I) *
              (star (basisState K x) * configOneBodyKernel v x y * basisState L y) *
              liftMatrix U L J)
      · refine Finset.sum_congr rfl fun L _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ by rw [Finset.sum_comm]
    rw [h1]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [star_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [star_mul']
    ring
  rw [hlhs]
  simp_rw [sum_liftMatrix_mul_basisState]
  have hswap :
      (∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
        star (∑ z : Fin N → Fin Nb, (∏ m : Fin N, U (x m) (z m)) * basisState I z) *
          configOneBodyKernel v x y *
          (∑ w : Fin N → Fin Nb, (∏ m : Fin N, U (y m) (w m)) * basisState J w)) =
        ∑ z : Fin N → Fin Nb, ∑ w : Fin N → Fin Nb,
          star (basisState I z) *
            (∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
              (∏ m : Fin N, star (U (x m) (z m))) * configOneBodyKernel v x y *
                (∏ m : Fin N, U (y m) (w m))) *
            basisState J w := by
    have hinner : ∀ (x y : Fin N → Fin Nb),
        star (∑ z : Fin N → Fin Nb, (∏ m : Fin N, U (x m) (z m)) * basisState I z) *
            configOneBodyKernel v x y *
            (∑ w : Fin N → Fin Nb, (∏ m : Fin N, U (y m) (w m)) * basisState J w) =
          ∑ z : Fin N → Fin Nb, ∑ w : Fin N → Fin Nb,
            star (basisState I z) *
              ((∏ m : Fin N, star (U (x m) (z m))) * configOneBodyKernel v x y *
                (∏ m : Fin N, U (y m) (w m))) *
              basisState J w := by
      intro x y
      simp_rw [star_sum, star_mul', star_prod, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    simp_rw [hinner]
    trans (∑ x : Fin N → Fin Nb, ∑ z : Fin N → Fin Nb, ∑ w : Fin N → Fin Nb,
        ∑ y : Fin N → Fin Nb,
          star (basisState I z) *
            ((∏ m : Fin N, star (U (x m) (z m))) * configOneBodyKernel v x y *
              (∏ m : Fin N, U (y m) (w m))) *
            basisState J w)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ by rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [hswap]
  simp_rw [sum_prod_configOneBodyKernel hU v]
  rw [oneBodyPotentialOp_apply]

/-- Gauge-fixed injectivity of second quantization: if a traceless Hermitian potential `v ∈ 𝒱`
maps to a scalar multiple `c • 1` on `ℋ_{N,±}`, then `v = 0` and `c = 0`. -/
theorem oneBodyPotentialOp_injective_on_tracelessPotentials
    {s : ParticleStatistics} {Nb N : ℕ} {v : Matrix (Fin Nb) (Fin Nb) ℂ} {c : ℂ}
    (hv : v ∈ tracelessPotentials Nb)
    (hop : oneBodyPotentialOp s Nb N v = c • 1)
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb)) :
    v = 0 ∧ c = 0 := by
  classical
  rcases mem_tracelessPotentials_iff.mp hv with ⟨hvHerm, hvTr⟩
  let u := hvHerm.eigenvectorUnitary
  let U : Matrix (Fin Nb) (Fin Nb) ℂ := u
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin Nb) ℂ := u.2
  have hU_left : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
  have hU_right : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hU_mem)
  let d : Fin Nb → ℂ := RCLike.ofReal ∘ hvHerm.eigenvalues
  have hv_diag : Uᴴ * v * U = Matrix.diagonal d := by
    have hspec := hvHerm.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_apply, U, d, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc] using hspec
  have hop_diag : oneBodyPotentialOp s Nb N (Matrix.diagonal d) = c • 1 := by
    rw [← hv_diag, ← conjTranspose_liftMatrix_oneBodyPotentialOp hU_left v, hop,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, liftMatrix_conjTranspose,
      ← liftMatrix_mul, hU_left, liftMatrix_one]
  have hd_sum : (∑ i : Fin Nb, d i) = 0 := by
    have htr : (Matrix.diagonal d).trace = 0 := by
      rw [← hv_diag, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_right, Matrix.one_mul, hvTr]
    simpa [Matrix.trace_diagonal] using htr
  have hdc : d = 0 ∧ c = 0 := by
    rcases hs with ⟨rfl, hN, hNb⟩ | ⟨rfl, hN, hNNb⟩
    · have hci : ∀ i : Fin Nb, (N : ℂ) * d i = c := fun i ↦ by
        have h := congr_fun (congr_fun hop_diag (constBosonicConfig i)) (constBosonicConfig i)
        rw [oneBodyPotentialOp_constBosonicConfig_diag] at h
        simpa [Matrix.diagonal_apply_eq] using h
      have hNb_ne : (Nb : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc0 : c = 0 := by
        have hsum : ∑ i : Fin Nb, (N : ℂ) * d i = ∑ _ : Fin Nb, c :=
          Finset.sum_congr rfl fun i _ ↦ hci i
        rw [← Finset.mul_sum, hd_sum, mul_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at hsum
        exact (mul_eq_zero.mp hsum.symm).resolve_left hNb_ne
      refine ⟨funext fun i ↦ ?_, hc0⟩
      have hi := hci i
      rw [hc0] at hi
      exact (mul_eq_zero.mp hi).resolve_left hN_ne
    · have hd_eq : ∀ i j : Fin Nb, d i = d j := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; rfl
        · have hcard : N - 1 ≤ ((Finset.univ.erase i).erase j).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
          rcases Finset.exists_subset_card_eq hcard with ⟨T, hTsub, hTcard⟩
          have hiT : i ∉ T := fun h ↦
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hTsub h))).1 rfl
          have hjT : j ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
          have hS₁ : (insert i T).card = N := by rw [Finset.card_insert_of_notMem hiT]; omega
          have hS₂ : (insert j T).card = N := by rw [Finset.card_insert_of_notMem hjT]; omega
          let I₁ := fermionicOfFinset (insert i T) hS₁
          let I₂ := fermionicOfFinset (insert j T) hS₂
          have h₁ := congr_fun (congr_fun hop_diag I₁) I₁
          have h₂ := congr_fun (congr_fun hop_diag I₂) I₂
          rw [oneBodyPotentialOp_fermionic_diag, image_fermionicOfFinset,
            Finset.sum_insert hiT] at h₁
          rw [oneBodyPotentialOp_fermionic_diag, image_fermionicOfFinset,
            Finset.sum_insert hjT] at h₂
          simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
            smul_eq_mul, mul_one] at h₁ h₂
          linear_combination h₁ - h₂
      let i₀ : Fin Nb := ⟨0, by omega⟩
      have hNb_ne : (Nb : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdi₀ : d i₀ = 0 := by
        have hsum : (∑ j : Fin Nb, d j) = ∑ _ : Fin Nb, d i₀ :=
          Finset.sum_congr rfl fun j _ ↦ hd_eq j i₀
        rw [hd_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        exact (mul_eq_zero.mp hsum.symm).resolve_left hNb_ne
      have hd0 : d = 0 := funext fun j ↦ (hd_eq j i₀).trans hdi₀
      have hdiag0 : Matrix.diagonal d = 0 := by
        rw [hd0]
        ext a b
        simp [Matrix.diagonal]
      have hcardN : N ≤ (Finset.univ : Finset (Fin Nb)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      rcases Finset.exists_subset_card_eq hcardN with ⟨S, _, hScard⟩
      let I₀ := fermionicOfFinset S hScard
      have hc0 : c = 0 := by
        have h₀ := congr_fun (congr_fun hop_diag I₀) I₀
        rw [hdiag0, oneBodyPotentialOp_zero] at h₀
        simpa using h₀.symm
      exact ⟨hd0, hc0⟩
  refine ⟨?_, hdc.2⟩
  have hdiag0 : Matrix.diagonal d = 0 := by
    rw [hdc.1]
    ext a b
    simp [Matrix.diagonal]
  have hv'0 : Uᴴ * v * U = 0 := by rw [hv_diag, hdiag0]
  calc
    v = (U * Uᴴ) * v * (U * Uᴴ) := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * v * U) * Uᴴ := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [hv'0, Matrix.mul_zero, Matrix.zero_mul]

private theorem star_configKernel {s : ParticleStatistics} {Nb N : ℕ}
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hρ : ρ.IsHermitian)
    (x y : Fin N → Fin Nb) :
    star (configKernel ρ x y) = configKernel ρ y x := by
  rw [configKernel_def, configKernel_def, star_sum]
  simp_rw [star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
  have hIJ : star (ρ I J) = ρ J I := congr_fun (congr_fun hρ.eq J) I
  rw [hIJ]
  ring

private theorem configKernel_zero {s : ParticleStatistics} {Nb N : ℕ}
    (x y : Fin N → Fin Nb) :
    configKernel (0 : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) x y = 0 := by
  rw [configKernel_def]
  simp

private theorem configKernel_add {s : ParticleStatistics} {Nb N : ℕ}
    (ρ σ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (x y : Fin N → Fin Nb) :
    configKernel (ρ + σ) x y = configKernel ρ x y + configKernel σ x y := by
  rw [configKernel_def, configKernel_def, configKernel_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [Matrix.add_apply]
  ring

private theorem configKernel_smul {R : Type*} [Semiring R] [Module R ℂ]
    [IsScalarTower R ℂ ℂ] [SMulCommClass R ℂ ℂ]
    {s : ParticleStatistics} {Nb N : ℕ} (c : R)
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (x y : Fin N → Fin Nb) :
    configKernel (c • ρ) x y = c • configKernel ρ x y := by
  rw [configKernel_def, configKernel_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc]

private theorem configKernel_sub {s : ParticleStatistics} {Nb N : ℕ}
    (ρ σ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (x y : Fin N → Fin Nb) :
    configKernel (ρ - σ) x y = configKernel ρ x y - configKernel σ x y := by
  rw [configKernel_def, configKernel_def, configKernel_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [Matrix.sub_apply]
  ring

/-- The 1RDM of a Hermitian `N`-particle operator is Hermitian. -/
theorem oneRDM_isHermitian {s : ParticleStatistics} {Nb N : ℕ}
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hρ : ρ.IsHermitian) :
    (oneRDM ρ).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, oneRDM_apply, oneRDM_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_sum]
  simp_rw [star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have heq : (y k = j ∧ x k = i ∧ ∀ m : Fin N, m ≠ k → y m = x m) ↔
      (x k = i ∧ y k = j ∧ ∀ m : Fin N, m ≠ k → x m = y m) := by
    constructor
    · rintro ⟨hy, hx, hm⟩
      exact ⟨hx, hy, fun m hmk ↦ (hm m hmk).symm⟩
    · rintro ⟨hx, hy, hm⟩
      exact ⟨hy, hx, fun m hmk ↦ (hm m hmk).symm⟩
  rw [if_congr heq rfl rfl]
  split_ifs
  · exact star_configKernel hρ y x
  · simp

/-- The 1RDM of the zero `N`-particle operator is zero. -/
@[simp]
theorem oneRDM_zero (s : ParticleStatistics) (Nb N : ℕ) :
    oneRDM (0 : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) = 0 := by
  ext i j
  simp [oneRDM_apply, configKernel_zero]

/-- Contraction to the 1RDM preserves addition. -/
theorem oneRDM_add {s : ParticleStatistics} {Nb N : ℕ}
    (ρ σ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    oneRDM (ρ + σ) = oneRDM ρ + oneRDM σ := by
  ext i j
  simp only [oneRDM_apply, Matrix.add_apply, configKernel_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

/-- Contraction to the 1RDM commutes with scalar multiplication. -/
theorem oneRDM_smul {R : Type*} [Semiring R] [Module R ℂ]
    [IsScalarTower R ℂ ℂ] [SMulCommClass R ℂ ℂ]
    {s : ParticleStatistics} {Nb N : ℕ} (c : R)
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    oneRDM (c • ρ) = c • oneRDM ρ := by
  ext i j
  simp only [oneRDM_apply, Matrix.smul_apply, configKernel_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

/-- Contraction to the 1RDM preserves subtraction. -/
theorem oneRDM_sub {s : ParticleStatistics} {Nb N : ℕ}
    (ρ σ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    oneRDM (ρ - σ) = oneRDM ρ - oneRDM σ := by
  ext i j
  simp only [oneRDM_apply, Matrix.sub_apply, configKernel_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

/-- Trace duality `Tr(ρ̂ V̂_v) = tr(v γ[ρ̂])` between second-quantized one-body operators and the
one-body reduced density matrix. -/
theorem trace_mul_oneBodyPotentialOp_eq_trace_mul_oneRDM
    {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (ρ * oneBodyPotentialOp s Nb N v).trace = (v * oneRDM ρ).trace := by
  classical
  have hlhs :
      (ρ * oneBodyPotentialOp s Nb N v).trace =
        ∑ k : Fin N, ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
          if ∀ m : Fin N, m ≠ k → y m = x m then v (y k) (x k) * configKernel ρ x y else 0 := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, oneBodyPotentialOp_apply, Finset.mul_sum]
    have hswap1 :
        (∑ I : ConfigIndex s Nb N, ∑ J : ConfigIndex s Nb N,
          ∑ y : Fin N → Fin Nb, ∑ x : Fin N → Fin Nb,
            ρ I J * (star (basisState J y) * configOneBodyKernel v y x * basisState I x)) =
          ∑ y : Fin N → Fin Nb, ∑ x : Fin N → Fin Nb,
            configOneBodyKernel v y x * configKernel ρ x y := by
      trans (∑ I : ConfigIndex s Nb N, ∑ y : Fin N → Fin Nb, ∑ x : Fin N → Fin Nb,
          ∑ J : ConfigIndex s Nb N,
            ρ I J * (star (basisState J y) * configOneBodyKernel v y x * basisState I x))
      · refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [configKernel_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        ring
    rw [hswap1]
    simp_rw [configOneBodyKernel_def, Finset.sum_mul]
    trans (∑ y : Fin N → Fin Nb, ∑ k : Fin N, ∑ x : Fin N → Fin Nb,
        (if ∀ m : Fin N, m ≠ k → y m = x m then v (y k) (x k) else 0) * configKernel ρ x y)
    · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
  have hrhs :
      (v * oneRDM ρ).trace =
        ∑ k : Fin N, ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
          ∑ j : Fin Nb, ∑ i : Fin Nb,
            v j i * (if x k = i ∧ y k = j ∧ ∀ m : Fin N, m ≠ k → x m = y m then
              configKernel ρ x y else 0) := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, oneRDM_apply, Finset.mul_sum]
    trans (∑ j : Fin Nb, ∑ k : Fin N, ∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
        ∑ i : Fin Nb,
          v j i * (if x k = i ∧ y k = j ∧ ∀ m : Fin N, m ≠ k → x m = y m then
            configKernel ρ x y else 0))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ ?_
  have heq : (∀ m : Fin N, m ≠ k → y m = x m) ↔ (∀ m : Fin N, m ≠ k → x m = y m) :=
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm
  rw [if_congr heq rfl rfl]
  symm
  rw [Finset.sum_eq_single (y k)]
  · rw [Finset.sum_eq_single (x k)]
    · simp only [true_and]
      split_ifs <;> ring
    · intro i _ hi
      split_ifs with hc
      · exact absurd hc.1.symm hi
      · ring
    · intro hx; exact absurd (Finset.mem_univ _) hx
  · intro j _ hj
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hc
    · exact absurd hc.2.1.symm hj
    · ring
  · intro hy; exact absurd (Finset.mem_univ _) hy

/-- Real-part trace duality `Re Tr(ρ̂ V̂_v) = Re tr(v γ[ρ̂])`. -/
theorem re_trace_mul_oneBodyPotentialOp_eq_re_trace_mul_oneRDM
    {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ)
    (v : Matrix (Fin Nb) (Fin Nb) ℂ) :
    RCLike.re (ρ * oneBodyPotentialOp s Nb N v).trace =
      RCLike.re (v * oneRDM ρ).trace := by
  rw [trace_mul_oneBodyPotentialOp_eq_trace_mul_oneRDM]

/-- The trace of the 1RDM equals `N` times the trace of the `N`-particle operator. -/
theorem oneRDM_trace {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    (oneRDM ρ).trace = (N : ℂ) * ρ.trace := by
  have h := trace_mul_oneBodyPotentialOp_eq_trace_mul_oneRDM ρ
    ((1 : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ))
  rw [oneBodyPotentialOp_smul_one, one_mul, one_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at h
  exact h.symm

end Papers.arxiv_2209_11663
