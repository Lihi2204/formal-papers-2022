module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarina M. Sutter, Klaas J. H. Giesbertz,
   "One-body reduced density-matrix functional theory for the canonical ensemble",
   arXiv:2209.11663 (v3), https://arxiv.org/abs/2209.11663, DOI:
   https://doi.org/10.1103/PhysRevA.107.022210. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11663.NRepresentability
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Hilbert-Space Dimensions, Occupation Bounds, and Coleman's N-Representability Theorem

This module proves the bosonic and fermionic `N`-particle Hilbert-space dimension formulas,
the second-quantized diagonal potential representation, the pairwise creation-annihilation
expectation formula and unitary equivariance of `oneRDM`, the natural occupation bounds placing
`oneRDM` in `nRepresentable1RDMs` and `openNRepresentable1RDMs`, and Coleman's ensemble
`N`-representability theorem (including the bosonic pure-state representation for `2 ≤ N`),
following Sutter and Giesbertz (`arXiv:2209.11663v3`, Sections II, IV, and Appendix A) under
standard Lean axioms.

## Main declarations

- `card_configIndex_fermionic`, `card_configIndex_bosonic`: dimensions `Nat.choose Nb N` and
  `Nat.choose (Nb + N - 1) N` of the fermionic and bosonic `N`-particle configuration spaces.
- `configTuple`, `oneBodyPotentialOp_diagonal`: diagonal action of second quantization in the
  canonical occupation basis.
- `oneRDM_apply_eq_trace_mul_creationAnnihilationPairOp`, `oneRDM_conj_liftMatrix`: pairwise
  creation-annihilation trace representation and unitary equivariance of `oneRDM`.
- `oneRDM_posSemidef`, `oneRDM_mem_nRepresentable1RDMs`,
  `oneRDM_mem_openNRepresentable1RDMs_of_posDef`: forward `N`-representability and strict
  fractional occupation bounds for positive-definite ensembles.
- `coleman_bosonic_pure_state`, `coleman_n_representable`: Coleman's surjectivity theorem onto
  `nRepresentable1RDMs` for both bosonic and fermionic statistics.

## Source correspondence

- `CanonicalRDMFT.tex` (`arXiv:2209.11663v3`):
  - Section II (`lines 229–275`): `card_configIndex_bosonic`, `card_configIndex_fermionic`,
    `oneRDM_apply_eq_trace_mul_creationAnnihilationPairOp`, `coleman_n_representable`
    (`Theorem II.1`, ).
  - Section IV (`lines 365–387`, Eqs. (16)–(20)): `oneRDM_mem_openNRepresentable1RDMs_of_posDef`.
  - Appendix A (`lines 591–673`): `oneRDM_posSemidef`, `oneRDM_mem_nRepresentable1RDMs`,
    `coleman_bosonic_pure_state`, `coleman_n_representable`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2209_11663

/-! ### Hilbert-space dimension formulas -/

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

private def fermionicEquivPowersetCard (Nb N : ℕ) :
    ConfigIndex .fermionic Nb N ≃
      {S : Finset (Fin Nb) // S ∈ (Finset.univ : Finset (Fin Nb)).powersetCard N} where
  toFun I :=
    ⟨Finset.univ.image I.1, by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]⟩
  invFun S := fermionicOfFinset S.1 (Finset.mem_powersetCard.mp S.2).2
  left_inv I := by
    let S := Finset.univ.image I.1
    have hS : S.card = N := by
      rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]
    apply Subtype.ext
    let eI : Fin N ≃ S :=
      Equiv.ofBijective (fun k ↦ ⟨I.1 k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
        ⟨fun a b hab ↦ I.2.injective (Subtype.ext_iff.mp hab), fun y ↦ by
          rcases Finset.mem_image.mp y.2 with ⟨k, _, hk⟩
          exact ⟨k, Subtype.ext hk⟩⟩
    let σ : Equiv.Perm (Fin N) := eI.trans (S.orderIsoOfFin hS).toEquiv.symm
    have hcomp : (fermionicOfFinset S hS).1 ∘ σ = I.1 := funext fun k ↦ by
      change ((S.orderIsoOfFin hS) ((S.orderIsoOfFin hS).symm (eI k))).1 = I.1 k
      rw [OrderIso.apply_symm_apply]
      rfl
    have hm1 : Monotone ((fermionicOfFinset S hS).1 ∘ (1 : Equiv.Perm (Fin N))) :=
      (fermionicOfFinset S hS).2.monotone
    have hm2 : Monotone ((fermionicOfFinset S hS).1 ∘ σ) := hcomp.symm ▸ I.2.monotone
    simpa [hcomp] using Tuple.unique_monotone hm1 hm2
  right_inv S := by
    apply Subtype.ext
    exact image_fermionicOfFinset S.1 (Finset.mem_powersetCard.mp S.2).2

/-- Dimension of the fermionic `N`-particle configuration space `ℋ₋^N = ∧^N(ℂ^{Nb})`. -/
theorem card_configIndex_fermionic (Nb N : ℕ) :
    Fintype.card (ConfigIndex .fermionic Nb N) = Nat.choose Nb N := by
  rw [Fintype.card_congr (fermionicEquivPowersetCard Nb N), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_fin]

private theorem strictMono_add_diff_le {N M : ℕ} {g : Fin N → Fin M} (hg : StrictMono g) :
    ∀ (d : ℕ) (a b : Fin N), (a : ℕ) + d = (b : ℕ) → (g a : ℕ) + d ≤ (g b : ℕ)
  | 0, a, b, hab => by
      have hab' : a = b := Fin.ext (by omega)
      subst hab'
      omega
  | d + 1, a, b, hab => by
      let a' : Fin N := ⟨(a : ℕ) + 1, by have := b.2; omega⟩
      have haa' : a < a' := Fin.mk_lt_mk.mpr (by omega)
      have hga : (g a : ℕ) + 1 ≤ (g a' : ℕ) := hg haa'
      have hih : (g a' : ℕ) + d ≤ (g b : ℕ) :=
        strictMono_add_diff_le hg d a' b (by dsimp [a']; omega)
      omega

private def bosonicEquivFermionic {Nb N : ℕ} (hNb : 1 ≤ Nb) (hN : 1 ≤ N) :
    ConfigIndex .bosonic Nb N ≃ ConfigIndex .fermionic (Nb + N - 1) N where
  toFun I :=
    ⟨fun k ↦ ⟨(I.1 k : ℕ) + (k : ℕ), by have := (I.1 k).2; have := k.2; omega⟩,
      fun a b hab ↦ by
        have hle : (I.1 a : ℕ) ≤ (I.1 b : ℕ) := I.2 (le_of_lt hab)
        have hlt : (a : ℕ) < (b : ℕ) := hab
        exact Fin.mk_lt_mk.mpr (by omega)⟩
  invFun J :=
    ⟨fun k ↦
      ⟨(J.1 k : ℕ) - (k : ℕ), by
        let kMax : Fin N := ⟨N - 1, by omega⟩
        have htop := strictMono_add_diff_le J.2 (N - 1 - (k : ℕ)) k kMax
          (by dsimp [kMax]; have := k.2; omega)
        have hJmax := (J.1 kMax).2
        omega⟩,
      fun a b hab ↦ by
        let kZero : Fin N := ⟨0, by omega⟩
        have ha0 := strictMono_add_diff_le J.2 (a : ℕ) kZero a (by dsimp [kZero]; omega)
        have hb0 := strictMono_add_diff_le J.2 (b : ℕ) kZero b (by dsimp [kZero]; omega)
        have hab_le : (a : ℕ) ≤ (b : ℕ) := hab
        have hdiff := strictMono_add_diff_le J.2 ((b : ℕ) - (a : ℕ)) a b (by omega)
        exact Fin.mk_le_mk.mpr (by omega)⟩
  left_inv I := by
    apply Subtype.ext
    funext k
    apply Fin.ext
    dsimp
    omega
  right_inv J := by
    apply Subtype.ext
    funext k
    apply Fin.ext
    dsimp
    let kZero : Fin N := ⟨0, by omega⟩
    have hk0 := strictMono_add_diff_le J.2 (k : ℕ) kZero k (by dsimp [kZero]; omega)
    omega

/-- Dimension of the bosonic `N`-particle configuration space `ℋ₊^N = Sym^N(ℂ^{Nb})`. -/
theorem card_configIndex_bosonic (Nb N : ℕ) :
    Fintype.card (ConfigIndex .bosonic Nb N) = Nat.choose (Nb + N - 1) N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.choose_zero_right]
    have huniq : Unique (ConfigIndex .bosonic Nb 0) :=
      { default := ⟨Fin.elim0, fun k ↦ Fin.elim0 k⟩
        uniq := fun I ↦ Subtype.ext (funext fun k ↦ Fin.elim0 k) }
    exact Fintype.card_unique
  · rcases Nat.eq_zero_or_pos Nb with rfl | hNb
    · have hempty : IsEmpty (ConfigIndex .bosonic 0 N) :=
        ⟨fun I ↦ Fin.elim0 (I.1 ⟨0, hN⟩)⟩
      rw [Fintype.card_eq_zero, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [Fintype.card_congr (bosonicEquivFermionic hNb hN), card_configIndex_fermionic]

/-! ### Diagonal second quantization, pairwise creation-annihilation, and unitary equivariance -/

/-- Underlying ordered `N`-tuple of single-particle orbital indices `Fin N → Fin Nb` associated
with a configuration basis index `I : ConfigIndex s Nb N`. -/
def configTuple {s : ParticleStatistics} {Nb N : ℕ} (I : ConfigIndex s Nb N) :
    Fin N → Fin Nb :=
  match s, I with
  | .bosonic, ⟨f, _⟩ => f
  | .fermionic, ⟨f, _⟩ => f

/-- Extracting `configTuple` on a bosonic configuration index returns its underlying tuple. -/
theorem configTuple_bosonic {Nb N : ℕ} (I : ConfigIndex .bosonic Nb N) :
    configTuple I = I.1 := by
  rw [configTuple.eq_def]
  rfl

/-- Applying `configTuple` on a bosonic configuration index evaluates its underlying tuple. -/
@[simp]
theorem configTuple_bosonic_apply {Nb N : ℕ} (I : ConfigIndex .bosonic Nb N) (k : Fin N) :
    configTuple I k = I.1 k := by
  rw [configTuple_bosonic]

/-- Extracting `configTuple` on a fermionic configuration index returns its underlying tuple. -/
theorem configTuple_fermionic {Nb N : ℕ} (I : ConfigIndex .fermionic Nb N) :
    configTuple I = I.1 := by
  rw [configTuple.eq_def]
  rfl

/-- Applying `configTuple` on a fermionic configuration index evaluates its underlying tuple. -/
@[simp]
theorem configTuple_fermionic_apply {Nb N : ℕ} (I : ConfigIndex .fermionic Nb N) (k : Fin N) :
    configTuple I k = I.1 k := by
  rw [configTuple_fermionic]

private theorem configOneBodyKernel_diagonal {Nb N : ℕ} (d : Fin Nb → ℂ)
    (x y : Fin N → Fin Nb) :
    configOneBodyKernel (Matrix.diagonal d) x y =
      if x = y then ∑ k : Fin N, d (x k) else 0 := by
  classical
  rw [configOneBodyKernel_def]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hm
    · have hne : x k ≠ y k := by
        intro hxk
        apply hxy
        funext m
        by_cases hmk : m = k
        · subst hmk; exact hxk
        · exact hm m hmk
      exact Matrix.diagonal_apply_ne _ hne
    · rfl

private theorem basisState_eq_zero_of_not_exists_perm {s : ParticleStatistics} {Nb N : ℕ}
    (I : ConfigIndex s Nb N) {x : Fin N → Fin Nb}
    (hx : ¬ ∃ σ : Equiv.Perm (Fin N), x = configTuple I ∘ σ) :
    basisState I x = 0 := by
  classical
  cases s with
  | bosonic =>
      rw [basisState_bosonic_def]
      refine ite_eq_right_iff.mpr fun hmem ↦ ?_
      rw [bosonicOrbit_def, Finset.mem_image] at hmem
      rcases hmem with ⟨σ, _, hσ⟩
      exact False.elim (hx ⟨σ, hσ.symm⟩)
  | fermionic =>
      rw [basisState_fermionic_def]
      have h0 : ∀ σ : Equiv.Perm (Fin N), x ≠ I.1 ∘ σ := fun σ hσ ↦ hx ⟨σ, hσ⟩
      simp [h0]

/-- Second quantization of a diagonal one-body matrix `Matrix.diagonal d` is diagonal in the
canonical configuration basis, with eigenvalue equal to the sum of single-particle entries over
the occupied orbitals. -/
theorem oneBodyPotentialOp_diagonal (s : ParticleStatistics) (Nb N : ℕ) (d : Fin Nb → ℂ) :
    oneBodyPotentialOp s Nb N (Matrix.diagonal d) =
      Matrix.diagonal (fun I : ConfigIndex s Nb N ↦ ∑ k : Fin N, d (configTuple I k)) := by
  classical
  ext I J
  rw [oneBodyPotentialOp_apply]
  simp_rw [configOneBodyKernel_diagonal]
  have hrow : ∀ x : Fin N → Fin Nb,
      (∑ y : Fin N → Fin Nb,
        star (basisState I x) * (if x = y then ∑ k : Fin N, d (x k) else 0) * basisState J y) =
        (∑ k : Fin N, d (configTuple I k)) * (star (basisState I x) * basisState J x) := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      by_cases hx : ∃ σ : Equiv.Perm (Fin N), x = configTuple I ∘ σ
      · rcases hx with ⟨σ, rfl⟩
        have hsum : (∑ k : Fin N, d (configTuple I (σ k))) =
            ∑ k : Fin N, d (configTuple I k) :=
          Equiv.sum_comp σ (fun k ↦ d (configTuple I k))
        simp only [Function.comp_apply]
        rw [hsum]
        ring
      · rw [basisState_eq_zero_of_not_exists_perm I hx, star_zero]
        ring
    · intro y _ hy
      simp [Ne.symm hy]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  simp_rw [hrow, ← Finset.mul_sum, sum_star_basisState_mul_basisState]
  by_cases hIJ : I = J
  · subst hIJ
    simp
  · simp [hIJ, Matrix.diagonal_apply_ne]

private theorem trace_single_mul {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (j i : m) :
    (Matrix.single j i (1 : ℂ) * A).trace = A i j := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Matrix.single, hki.symm]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  · intro k _ hkj
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [Matrix.single, hkj.symm]
  · intro hj
    exact absurd (Finset.mem_univ _) hj

/-- Pairwise creation-annihilation expectation formula `γ_{ij}[ρ̂] = Tr(ρ̂ â†_j â_i)`. -/
theorem oneRDM_apply_eq_trace_mul_creationAnnihilationPairOp
    {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (i j : Fin Nb) :
    oneRDM ρ i j = (ρ * creationAnnihilationPairOp s Nb N j i).trace := by
  rw [creationAnnihilationPairOp_def, trace_mul_oneBodyPotentialOp_eq_trace_mul_oneRDM,
    trace_single_mul]

/-- Unitary equivariance of `oneRDM` under the `N`-particle tensor lift `liftMatrix U`. -/
theorem oneRDM_conj_liftMatrix {s : ParticleStatistics} {Nb N : ℕ}
    {U : Matrix (Fin Nb) (Fin Nb) ℂ} (hU : Uᴴ * U = 1)
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) :
    oneRDM (liftMatrix (s := s) (N := N) U * ρ * (liftMatrix (s := s) (N := N) U)ᴴ) =
      U * oneRDM ρ * Uᴴ := by
  ext i j
  let L := liftMatrix (s := s) (N := N) U
  let E := Matrix.single j i (1 : ℂ)
  rw [← trace_single_mul (oneRDM (L * ρ * Lᴴ)) j i,
    ← trace_mul_oneBodyPotentialOp_eq_trace_mul_oneRDM]
  have hcyc1 : ((L * ρ * Lᴴ) * oneBodyPotentialOp s Nb N E).trace =
      (ρ * (Lᴴ * oneBodyPotentialOp s Nb N E * L)).trace := by
    calc
      ((L * ρ * Lᴴ) * oneBodyPotentialOp s Nb N E).trace =
          ((L * ρ) * (Lᴴ * oneBodyPotentialOp s Nb N E)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Lᴴ * oneBodyPotentialOp s Nb N E) * (L * ρ)).trace := Matrix.trace_mul_comm _ _
      _ = ((Lᴴ * oneBodyPotentialOp s Nb N E * L) * ρ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (ρ * (Lᴴ * oneBodyPotentialOp s Nb N E * L)).trace := Matrix.trace_mul_comm _ _
  rw [hcyc1, conjTranspose_liftMatrix_oneBodyPotentialOp hU E,
    trace_mul_oneBodyPotentialOp_eq_trace_mul_oneRDM]
  have hcyc2 : ((Uᴴ * E * U) * oneRDM ρ).trace = (E * (U * oneRDM ρ * Uᴴ)).trace := by
    calc
      ((Uᴴ * E * U) * oneRDM ρ).trace = (Uᴴ * (E * U * oneRDM ρ)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((E * U * oneRDM ρ) * Uᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (E * (U * oneRDM ρ * Uᴴ)).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc2, trace_single_mul]

/-! ### Diagonal matrix contraction and natural occupation number bounds -/

private def orbitalCount {s : ParticleStatistics} {Nb N : ℕ}
    (I : ConfigIndex s Nb N) (i : Fin Nb) : ℕ :=
  (Finset.univ.filter fun k : Fin N ↦ configTuple I k = i).card

private theorem sum_pi_single_configTuple {s : ParticleStatistics} {Nb N : ℕ}
    (I : ConfigIndex s Nb N) (i : Fin Nb) :
    (∑ k : Fin N, (Pi.single i (1 : ℂ) : Fin Nb → ℂ) (configTuple I k)) =
      (orbitalCount I i : ℂ) := by
  have hterm : ∀ k : Fin N,
      (Pi.single i (1 : ℂ) : Fin Nb → ℂ) (configTuple I k) =
        if configTuple I k = i then (1 : ℂ) else 0 := by
    intro k
    by_cases hk : configTuple I k = i
    · simp [hk]
    · simp [hk]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  rfl

private theorem single_eq_diagonal_pi_single {Nb : ℕ} (i : Fin Nb) :
    Matrix.single i i (1 : ℂ) = Matrix.diagonal (Pi.single i (1 : ℂ)) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i
    · subst hai; simp
    · simp [Matrix.single, hai, Ne.symm hai]
  · have hnot : ¬ (i = a ∧ i = b) := fun ⟨hia, hib⟩ ↦ hab (hia.symm.trans hib)
    rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      Matrix.diagonal_apply_ne _ hab]

private theorem card_filter_comp_perm {Nb N : ℕ} (f : Fin N → Fin Nb)
    (σ : Equiv.Perm (Fin N)) (i : Fin Nb) :
    (Finset.univ.filter fun m : Fin N ↦ (f ∘ σ) m = i).card =
      (Finset.univ.filter fun m : Fin N ↦ f m = i).card := by
  refine Finset.card_bij (fun m _ ↦ σ m)
    (fun m hm ↦ by
      rw [Finset.mem_filter] at hm ⊢
      exact ⟨Finset.mem_univ _, hm.2⟩)
    (fun a _ b _ hab ↦ σ.injective hab)
    (fun b hb ↦ ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩)
  rw [Finset.mem_filter] at hb ⊢
  exact ⟨Finset.mem_univ _, by simpa [Function.comp_apply] using hb.2⟩

private theorem oneBodyPotentialOp_single_diag_of_ne {s : ParticleStatistics} {Nb N : ℕ}
    (I : ConfigIndex s Nb N) {j i : Fin Nb} (hij : j ≠ i) :
    oneBodyPotentialOp s Nb N (Matrix.single j i (1 : ℂ)) I I = 0 := by
  classical
  rw [oneBodyPotentialOp_apply]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hx : ∃ σ : Equiv.Perm (Fin N), x = configTuple I ∘ σ
  · by_cases hy : ∃ τ : Equiv.Perm (Fin N), y = configTuple I ∘ τ
    · have hker : configOneBodyKernel (Matrix.single j i (1 : ℂ)) x y = 0 := by
        rw [configOneBodyKernel_def]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hm
        · by_cases hsingle : Matrix.single j i (1 : ℂ) (x k) (y k) = 0
          · exact hsingle
          · exfalso
            rw [Matrix.single_apply] at hsingle
            have hxkj : j = x k ∧ i = y k := by
              by_contra hnot
              exact hsingle (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
            rcases hx with ⟨σ, rfl⟩
            rcases hy with ⟨τ, rfl⟩
            have hcnt_eq :
                (Finset.univ.filter fun m : Fin N ↦ (configTuple I ∘ σ) m = i).card =
                  (Finset.univ.filter fun m : Fin N ↦ (configTuple I ∘ τ) m = i).card :=
              (card_filter_comp_perm (configTuple I) σ i).trans
                (card_filter_comp_perm (configTuple I) τ i).symm
            have hsub : (Finset.univ.filter fun m : Fin N ↦ (configTuple I ∘ τ) m = i) =
                insert k (Finset.univ.filter fun m : Fin N ↦ (configTuple I ∘ σ) m = i) := by
              ext m
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.comp_apply]
              by_cases hmk : m = k
              · subst hmk
                exact iff_of_true hxkj.2.symm (Or.inl rfl)
              · have hmk_eq : configTuple I (σ m) = configTuple I (τ m) := hm m hmk
                simp [hmk, hmk_eq]
            have hk_not :
                k ∉ (Finset.univ.filter fun m : Fin N ↦ (configTuple I ∘ σ) m = i) := by
              rw [Finset.mem_filter]
              rintro ⟨_, hk⟩
              exact hij (hxkj.1.trans hk)
            rw [hsub, Finset.card_insert_of_notMem hk_not] at hcnt_eq
            omega
        · rfl
      rw [hker, mul_zero, zero_mul]
    · rw [basisState_eq_zero_of_not_exists_perm I hy, mul_zero]
  · rw [basisState_eq_zero_of_not_exists_perm I hx, star_zero, zero_mul, zero_mul]

private theorem oneRDM_diag_eq {s : ParticleStatistics} {Nb N : ℕ}
    (ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ) (i : Fin Nb) :
    oneRDM ρ i i = ∑ I : ConfigIndex s Nb N, ρ I I * (orbitalCount I i : ℂ) := by
  rw [← trace_single_mul (oneRDM ρ) i i, single_eq_diagonal_pi_single,
    ← trace_mul_oneBodyPotentialOp_eq_trace_mul_oneRDM, oneBodyPotentialOp_diagonal]
  simp_rw [sum_pi_single_configTuple]
  rw [Matrix.trace]
  simp [Matrix.mul_apply, Matrix.diagonal]

private theorem oneRDM_diagonal {s : ParticleStatistics} {Nb N : ℕ}
    (w : ConfigIndex s Nb N → ℂ) :
    oneRDM (Matrix.diagonal w) =
      Matrix.diagonal (fun i : Fin Nb ↦
        ∑ I : ConfigIndex s Nb N, w I * (orbitalCount I i : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [oneRDM_diag_eq]
    simp [Matrix.diagonal]
  · rw [Matrix.diagonal_apply_ne _ hij, ← trace_single_mul (oneRDM (Matrix.diagonal w)) j i,
      ← trace_mul_oneBodyPotentialOp_eq_trace_mul_oneRDM, Matrix.trace]
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single I]
    · rw [Matrix.diagonal_apply_eq, oneBodyPotentialOp_single_diag_of_ne I (Ne.symm hij),
        mul_zero]
    · intro J _ hJI
      rw [Matrix.diagonal_apply_ne _ hJI.symm, zero_mul]
    · intro hI
      exact absurd (Finset.mem_univ _) hI

private theorem posSemidef_diagonal_of_nonneg {m : Type*} [DecidableEq m]
    {d : m → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by exact_mod_cast hd i

private theorem posDef_diagonal_of_pos {m : Type*} [DecidableEq m]
    {d : m → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by exact_mod_cast hd i

private theorem re_diag_nonneg_of_posSemidef {m : Type*}
    {A : Matrix m m ℂ} (hA : A.PosSemidef) (i : m) :
    0 ≤ RCLike.re (A i i) :=
  (RCLike.nonneg_iff.mp hA.diag_nonneg).1

private theorem re_diag_pos_of_posDef {m : Type*}
    {A : Matrix m m ℂ} (hA : A.PosDef) (i : m) :
    0 < RCLike.re (A i i) :=
  (RCLike.pos_iff.mp hA.diag_pos).1

private theorem posDef_conj_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {U A : Matrix m m ℂ} (hU : Uᴴ * U = 1) (hA : A.PosDef) :
    (U * A * Uᴴ).PosDef := by
  have hU_unit : IsUnit U := isUnit_iff_exists.mpr ⟨Uᴴ, mul_eq_one_comm.mp hU, hU⟩
  simpa [Matrix.star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hU_unit).mpr hA

private theorem isHermitian_eq_conj_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    let U : Matrix m m ℂ := hA.eigenvectorUnitary
    A = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uᴴ := by
  intro U
  have hspec := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def, Matrix.star_eq_conjTranspose,
    Matrix.mul_assoc] using hspec

private theorem isHermitian_sub_sq_eq_conj_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    let U : Matrix m m ℂ := hA.eigenvectorUnitary
    A - A ^ 2 =
      U * Matrix.diagonal (fun i ↦
        ((hA.eigenvalues i * (1 - hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
  intro U
  have hU_mem : U ∈ Matrix.unitaryGroup m ℂ := hA.eigenvectorUnitary.2
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let D : Matrix m m ℂ := Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ))
  have hA_eq : A = U * D * Uᴴ := isHermitian_eq_conj_diagonal hA
  have hAsq : A ^ 2 = U * (D * D) * Uᴴ := by
    rw [sq, hA_eq]
    calc
      (U * D * Uᴴ) * (U * D * Uᴴ) = U * (D * (Uᴴ * U) * D) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU_left, Matrix.mul_one]
  have hsub : A - A ^ 2 = U * (D - D * D) * Uᴴ := by
    rw [hAsq, hA_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hsub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [D, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_mul_diagonal]
    push_cast
    ring
  · simp [D, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_mul_diagonal]

private theorem orbitalCount_fermionic_le_one {Nb N : ℕ}
    (I : ConfigIndex .fermionic Nb N) (i : Fin Nb) :
    orbitalCount I i ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  rw [Finset.mem_filter] at ha hb
  exact I.2.injective (ha.2.trans hb.2.symm)

private theorem oneRDM_eigenvalue_eq_sum {s : ParticleStatistics} {Nb N : ℕ}
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hρ : ρ.IsHermitian) :
    let hγ := oneRDM_isHermitian hρ
    let U : Matrix (Fin Nb) (Fin Nb) ℂ := hγ.eigenvectorUnitary
    let L := liftMatrix (s := s) (N := N) U
    ∀ i : Fin Nb,
      hγ.eigenvalues i =
        ∑ I : ConfigIndex s Nb N, RCLike.re ((Lᴴ * ρ * L) I I) * (orbitalCount I i : ℝ) := by
  intro hγ U L i
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin Nb) ℂ := hγ.eigenvectorUnitary.2
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU_conj : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa using hU_right
  have hγ_diag : Uᴴ * oneRDM ρ * U = Matrix.diagonal (fun j ↦ (hγ.eigenvalues j : ℂ)) := by
    have hspec := hγ.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc] using hspec
  have hL_eq : Lᴴ * ρ * L =
      liftMatrix (s := s) (N := N) Uᴴ * ρ * (liftMatrix (s := s) (N := N) Uᴴ)ᴴ := by
    simp [L, liftMatrix_conjTranspose]
  have honeRDM_conj : oneRDM (Lᴴ * ρ * L) =
      Matrix.diagonal (fun j ↦ (hγ.eigenvalues j : ℂ)) := by
    rw [hL_eq, oneRDM_conj_liftMatrix hU_conj ρ, Matrix.conjTranspose_conjTranspose, hγ_diag]
  have hdiag_i := congr_fun (congr_fun honeRDM_conj i) i
  rw [oneRDM_diag_eq, Matrix.diagonal_apply_eq] at hdiag_i
  have hre := congr_arg RCLike.re hdiag_i.symm
  simpa [map_sum] using hre

/-- A positive semidefinite `N`-particle operator has a positive semidefinite 1RDM. -/
theorem oneRDM_posSemidef {s : ParticleStatistics} {Nb N : ℕ}
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ} (hρ : ρ.PosSemidef) :
    (oneRDM ρ).PosSemidef := by
  have hγ : (oneRDM ρ).IsHermitian := oneRDM_isHermitian hρ.isHermitian
  let U : Matrix (Fin Nb) (Fin Nb) ℂ := hγ.eigenvectorUnitary
  let L := liftMatrix (s := s) (N := N) U
  have hρ' : (Lᴴ * ρ * L).PosSemidef := hρ.conjTranspose_mul_mul_same L
  have heig_nonneg : ∀ i : Fin Nb, 0 ≤ hγ.eigenvalues i := fun i ↦ by
    rw [oneRDM_eigenvalue_eq_sum hρ.isHermitian i]
    exact Finset.sum_nonneg fun I _ ↦
      mul_nonneg (re_diag_nonneg_of_posSemidef hρ' I) (Nat.cast_nonneg _)
  rw [isHermitian_eq_conj_diagonal hγ]
  exact (posSemidef_diagonal_of_nonneg heig_nonneg).mul_mul_conjTranspose_same U

/-- Every `N`-particle density matrix in `densityOperators s Nb N` contracts to an
`N`-representable 1RDM in `nRepresentable1RDMs s Nb N`. -/
theorem oneRDM_mem_nRepresentable1RDMs {s : ParticleStatistics} {Nb N : ℕ}
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ}
    (hρ : ρ ∈ densityOperators s Nb N) :
    oneRDM ρ ∈ nRepresentable1RDMs s Nb N := by
  rw [mem_densityOperators_iff, Matrix.isDensityMatrix_iff] at hρ
  rcases hρ with ⟨hρ_psd, hρ_tr⟩
  have htr : (oneRDM ρ).trace = (N : ℂ) := by
    rw [oneRDM_trace, hρ_tr, mul_one]
  cases s with
  | bosonic =>
      rw [mem_nRepresentable1RDMs_bosonic_iff]
      exact ⟨oneRDM_posSemidef hρ_psd, htr⟩
  | fermionic =>
      rw [mem_nRepresentable1RDMs_fermionic_iff]
      refine ⟨oneRDM_posSemidef hρ_psd, ?_, htr⟩
      have hγ : (oneRDM ρ).IsHermitian := oneRDM_isHermitian hρ_psd.isHermitian
      let U : Matrix (Fin Nb) (Fin Nb) ℂ := hγ.eigenvectorUnitary
      have hU_mem : U ∈ Matrix.unitaryGroup (Fin Nb) ℂ := hγ.eigenvectorUnitary.2
      have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
      let L := liftMatrix (s := .fermionic) (N := N) U
      have hLL : L * Lᴴ = 1 := by
        dsimp [L]
        rw [liftMatrix_conjTranspose, ← liftMatrix_mul, hU_right, liftMatrix_one]
      have hρ' : (Lᴴ * ρ * L).PosSemidef := hρ_psd.conjTranspose_mul_mul_same L
      have hρ'_tr : RCLike.re (Lᴴ * ρ * L).trace = 1 := by
        have h1 : (Lᴴ * ρ * L).trace = ρ.trace := by
          have hconj : (Lᴴ)ᴴ * Lᴴ = 1 := by simpa using hLL
          simpa using Matrix.trace_conj_of_conjTranspose_mul_self hconj ρ
        rw [h1, hρ_tr]
        simp
      have heig_bounds : ∀ i : Fin Nb,
          0 ≤ hγ.eigenvalues i * (1 - hγ.eigenvalues i) := fun i ↦ by
        have h0 : 0 ≤ hγ.eigenvalues i := by
          rw [oneRDM_eigenvalue_eq_sum hρ_psd.isHermitian i]
          exact Finset.sum_nonneg fun I _ ↦
            mul_nonneg (re_diag_nonneg_of_posSemidef hρ' I) (Nat.cast_nonneg _)
        have h1 : hγ.eigenvalues i ≤ 1 := by
          rw [oneRDM_eigenvalue_eq_sum hρ_psd.isHermitian i]
          calc
            (∑ I : ConfigIndex .fermionic Nb N,
                RCLike.re ((Lᴴ * ρ * L) I I) * (orbitalCount I i : ℝ)) ≤
                ∑ I : ConfigIndex .fermionic Nb N, RCLike.re ((Lᴴ * ρ * L) I I) * 1 := by
              refine Finset.sum_le_sum fun I _ ↦
                mul_le_mul_of_nonneg_left ?_ (re_diag_nonneg_of_posSemidef hρ' I)
              exact_mod_cast orbitalCount_fermionic_le_one I i
            _ = RCLike.re (Lᴴ * ρ * L).trace := by
              simp [Matrix.trace]
            _ = 1 := hρ'_tr
        exact mul_nonneg h0 (sub_nonneg.mpr h1)
      rw [isHermitian_sub_sq_eq_conj_diagonal hγ]
      exact (posSemidef_diagonal_of_nonneg heig_bounds).mul_mul_conjTranspose_same U

private def constBosonicConfig {Nb N : ℕ} (i : Fin Nb) : ConfigIndex .bosonic Nb N :=
  ⟨fun _ ↦ i, monotone_const⟩

private theorem orbitalCount_constBosonicConfig {Nb N : ℕ} (j i : Fin Nb) :
    orbitalCount (constBosonicConfig (N := N) j) i = if j = i then N else 0 := by
  rw [orbitalCount, configTuple_bosonic]
  change (Finset.univ.filter fun _ : Fin N ↦ j = i).card = _
  by_cases hji : j = i <;> simp [hji]

/-- Every positive-definite `N`-particle density matrix in `posDefDensityOperators s Nb N`
contracts to a strictly fractional 1RDM in `openNRepresentable1RDMs s Nb N` (`0 < n_i`, and
`n_i < 1` for fermions when `N < Nb`). -/
theorem oneRDM_mem_openNRepresentable1RDMs_of_posDef {s : ParticleStatistics} {Nb N : ℕ}
    (hs : (s = .bosonic ∧ 1 ≤ N ∧ 1 ≤ Nb) ∨ (s = .fermionic ∧ 1 ≤ N ∧ N < Nb))
    {ρ : Matrix (ConfigIndex s Nb N) (ConfigIndex s Nb N) ℂ}
    (hρ : ρ ∈ posDefDensityOperators s Nb N) :
    oneRDM ρ ∈ openNRepresentable1RDMs s Nb N := by
  classical
  rw [mem_posDefDensityOperators_iff] at hρ
  rcases hρ with ⟨hρ_pd, hρ_tr⟩
  have htr : (oneRDM ρ).trace = (N : ℂ) := by
    rw [oneRDM_trace, hρ_tr, mul_one]
  have hγ : (oneRDM ρ).IsHermitian := oneRDM_isHermitian hρ_pd.1
  let U : Matrix (Fin Nb) (Fin Nb) ℂ := hγ.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin Nb) ℂ := hγ.eigenvectorUnitary.2
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  let L := liftMatrix (s := s) (N := N) U
  have hLL_right : L * Lᴴ = 1 := by
    dsimp [L]
    rw [liftMatrix_conjTranspose, ← liftMatrix_mul, hU_right, liftMatrix_one]
  have hLconj : (Lᴴ)ᴴ * Lᴴ = 1 := by simpa using hLL_right
  have hρ'_pd : (Lᴴ * ρ * L).PosDef := by
    simpa using posDef_conj_unitary hLconj hρ_pd
  rcases hs with ⟨rfl, hN, _⟩ | ⟨rfl, hN, hNNb⟩
  · rw [mem_openNRepresentable1RDMs_bosonic_iff]
    refine ⟨?_, htr⟩
    have heig_pos : ∀ i : Fin Nb, 0 < hγ.eigenvalues i := fun i ↦ by
      rw [oneRDM_eigenvalue_eq_sum hρ_pd.1 i]
      let I₀ : ConfigIndex .bosonic Nb N := constBosonicConfig i
      have hcnt : orbitalCount I₀ i = N := by
        simpa [I₀] using orbitalCount_constBosonicConfig (N := N) i i
      refine Finset.sum_pos'
        (fun I _ ↦ mul_nonneg (re_diag_pos_of_posDef hρ'_pd I).le (Nat.cast_nonneg _))
        ⟨I₀, Finset.mem_univ I₀, mul_pos (re_diag_pos_of_posDef hρ'_pd I₀) ?_⟩
      rw [hcnt]
      exact_mod_cast hN
    rw [isHermitian_eq_conj_diagonal hγ]
    exact posDef_conj_unitary hU_left (posDef_diagonal_of_pos heig_pos)
  · rw [mem_openNRepresentable1RDMs_fermionic_iff]
    have hρ'_tr : ∑ I : ConfigIndex .fermionic Nb N, RCLike.re ((Lᴴ * ρ * L) I I) = 1 := by
      have h1 : (Lᴴ * ρ * L).trace = ρ.trace := by
        simpa using Matrix.trace_conj_of_conjTranspose_mul_self hLconj ρ
      have hre := congr_arg RCLike.re (h1.trans hρ_tr)
      simpa [Matrix.trace, map_sum] using hre
    have heig_pos : ∀ i : Fin Nb, 0 < hγ.eigenvalues i := fun i ↦ by
      rw [oneRDM_eigenvalue_eq_sum hρ_pd.1 i]
      have hcard_erase : N - 1 ≤ (Finset.univ.erase i : Finset (Fin Nb)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        omega
      rcases Finset.exists_subset_card_eq hcard_erase with ⟨T, hTsub, hTcard⟩
      have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
      have hS₁ : (insert i T).card = N := by
        rw [Finset.card_insert_of_notMem hiT]
        omega
      let I₁ := fermionicOfFinset (insert i T) hS₁
      have hi_img : i ∈ Finset.univ.image I₁.1 := by
        rw [image_fermionicOfFinset]
        exact Finset.mem_insert_self i T
      rcases Finset.mem_image.mp hi_img with ⟨k₁, _, hk₁⟩
      have hcnt_pos : 0 < orbitalCount I₁ i :=
        Finset.card_pos.mpr ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hk₁⟩⟩
      refine Finset.sum_pos'
        (fun I _ ↦ mul_nonneg (re_diag_pos_of_posDef hρ'_pd I).le (Nat.cast_nonneg _))
        ⟨I₁, Finset.mem_univ I₁,
          mul_pos (re_diag_pos_of_posDef hρ'_pd I₁) (Nat.cast_pos.mpr hcnt_pos)⟩
    have heig_lt_one : ∀ i : Fin Nb, hγ.eigenvalues i < 1 := fun i ↦ by
      have hcard_erase : N ≤ (Finset.univ.erase i : Finset (Fin Nb)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        omega
      rcases Finset.exists_subset_card_eq hcard_erase with ⟨S₀, hS₀sub, hS₀card⟩
      let I₀ := fermionicOfFinset S₀ hS₀card
      have hcnt0 : orbitalCount I₀ i = 0 := by
        rw [orbitalCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ hk
        have hi_img : i ∈ Finset.univ.image I₀.1 :=
          Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
        rw [image_fermionicOfFinset] at hi_img
        exact (Finset.mem_erase.mp (hS₀sub hi_img)).1 rfl
      have heig_eq : hγ.eigenvalues i =
          ∑ I : ConfigIndex .fermionic Nb N,
            RCLike.re ((Lᴴ * ρ * L) I I) * (orbitalCount I i : ℝ) :=
        oneRDM_eigenvalue_eq_sum hρ_pd.1 i
      have hdiff_eq : 1 - hγ.eigenvalues i =
          ∑ I : ConfigIndex .fermionic Nb N,
            RCLike.re ((Lᴴ * ρ * L) I I) * (1 - (orbitalCount I i : ℝ)) := by
        conv_lhs => rw [← hρ'_tr, heig_eq]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ ↦ by ring
      have hdiff_pos : 0 < 1 - hγ.eigenvalues i := by
        rw [hdiff_eq]
        refine Finset.sum_pos'
          (fun I _ ↦ mul_nonneg (re_diag_pos_of_posDef hρ'_pd I).le ?_)
          ⟨I₀, Finset.mem_univ I₀, ?_⟩
        · have hle : (orbitalCount I i : ℝ) ≤ 1 := by
            exact_mod_cast orbitalCount_fermionic_le_one I i
          linarith
        · rw [hcnt0, Nat.cast_zero, sub_zero, mul_one]
          exact re_diag_pos_of_posDef hρ'_pd I₀
      linarith
    refine ⟨?_, ?_, htr⟩
    · rw [isHermitian_eq_conj_diagonal hγ]
      exact posDef_conj_unitary hU_left (posDef_diagonal_of_pos heig_pos)
    · rw [isHermitian_sub_sq_eq_conj_diagonal hγ]
      exact posDef_conj_unitary hU_left
        (posDef_diagonal_of_pos fun i ↦ mul_pos (heig_pos i) (sub_pos.mpr (heig_lt_one i)))

/-! ### Coleman's surjectivity theorem (bosonic pure states and ensemble N-representability) -/

private theorem constBosonicConfig_injective {Nb N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (constBosonicConfig (Nb := Nb) (N := N)) := by
  intro a b hab
  exact congr_fun (Subtype.ext_iff.mp hab) ⟨0, hN⟩

private theorem basisState_constBosonicConfig {Nb N : ℕ} (i : Fin Nb) (x : Fin N → Fin Nb) :
    basisState (constBosonicConfig (N := N) i) x = if x = (fun _ ↦ i) then 1 else 0 := by
  rw [basisState_bosonic_def]
  have horb : bosonicOrbit (fun _ : Fin N ↦ i) = {fun _ ↦ i} := by
    ext z
    rw [bosonicOrbit_def, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨σ, _, rfl⟩
      rfl
    · rintro rfl
      exact ⟨1, Finset.mem_univ _, rfl⟩
  change (if x ∈ bosonicOrbit (fun _ ↦ i) then
    ((Real.sqrt ((bosonicOrbit (fun _ ↦ i)).card : ℝ))⁻¹ : ℂ) else 0) = _
  rw [horb]
  simp

private theorem posSemidef_vecMulVec_star {m : Type*} [Finite m] (ψ : m → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).PosSemidef := by
  let _ := Fintype.ofFinite m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · let z : ℂ := ∑ j : m, star (ψ j) * x j
    have hdot : star x ⬝ᵥ (Matrix.vecMulVec ψ (star ψ)).mulVec x = star z * z := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, z,
        star_sum, star_mul', star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hnorm : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      simpa [RCLike.star_def] using Complex.conj_mul' z
    rw [hdot, hnorm]
    exact_mod_cast sq_nonneg ‖z‖

private theorem vecMulVec_mulVec_conj {m : Type*} [Fintype m]
    (L : Matrix m m ℂ) (ψ : m → ℂ) :
    Matrix.vecMulVec (L.mulVec ψ) (star (L.mulVec ψ)) =
      L * Matrix.vecMulVec ψ (star ψ) * Lᴴ := by
  ext I J
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
    star_mul', Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun K _ ↦ by ring

/-- For `2 ≤ N`, every bosonic `N`-representable 1RDM `γ ∈ nRepresentable1RDMs .bosonic Nb N` is
generated by a normalized pure symmetric `N`-boson state `ψ`. -/
theorem coleman_bosonic_pure_state {Nb N : ℕ} (hN : 2 ≤ N)
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hγ : γ ∈ nRepresentable1RDMs .bosonic Nb N) :
    ∃ ψ : ConfigIndex .bosonic Nb N → ℂ,
      (∑ I, ‖ψ I‖ ^ 2 = 1) ∧
        Matrix.vecMulVec ψ (star ψ) ∈ densityOperators .bosonic Nb N ∧
        oneRDM (Matrix.vecMulVec ψ (star ψ)) = γ := by
  classical
  rw [mem_nRepresentable1RDMs_bosonic_iff] at hγ
  rcases hγ with ⟨hγ_psd, hγ_tr⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have h1N : 1 ≤ N := by omega
  have hinj := constBosonicConfig_injective (Nb := Nb) h1N
  have hH : γ.IsHermitian := hγ_psd.isHermitian
  let U : Matrix (Fin Nb) (Fin Nb) ℂ := hH.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin Nb) ℂ := hH.eigenvectorUnitary.2
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let lam : Fin Nb → ℝ := hH.eigenvalues
  have hlam_nonneg : ∀ j : Fin Nb, 0 ≤ lam j := fun j ↦ hγ_psd.eigenvalues_nonneg j
  have hlam_sum : ∑ j : Fin Nb, lam j = (N : ℝ) := by
    have htr_re := congr_arg RCLike.re hγ_tr
    rw [hH.trace_eq_sum_eigenvalues] at htr_re
    simpa [lam] using htr_re
  let c : Fin Nb → ℂ := fun j ↦ ((Real.sqrt (lam j / (N : ℝ)) : ℝ) : ℂ)
  let ψ₀ : ConfigIndex .bosonic Nb N → ℂ := fun I ↦
    ∑ j : Fin Nb, if I = constBosonicConfig j then c j else 0
  have hψ₀_const : ∀ j : Fin Nb, ψ₀ (constBosonicConfig j) = c j := fun j ↦ by
    simp only [ψ₀]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      exact ite_eq_right_iff.mpr fun h ↦ absurd (hinj h) hbj.symm
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  have hψ₀_norm_sq : ∀ I : ConfigIndex .bosonic Nb N,
      ‖ψ₀ I‖ ^ 2 = ∑ j : Fin Nb, if I = constBosonicConfig j then lam j / (N : ℝ) else 0 := by
    intro I
    by_cases hI : ∃ j : Fin Nb, I = constBosonicConfig j
    · rcases hI with ⟨j₀, rfl⟩
      rw [hψ₀_const j₀]
      symm
      rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte, c, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact (Real.sq_sqrt (div_nonneg (hlam_nonneg j₀) hN_pos.le)).symm
      · intro b _ hbj
        exact ite_eq_right_iff.mpr fun h ↦ absurd (hinj h) hbj.symm
      · intro hj
        exact absurd (Finset.mem_univ _) hj
    · have h0 : ψ₀ I = 0 := Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun hIj ↦ absurd ⟨j, hIj⟩ hI
      have hr0 : (∑ j : Fin Nb, if I = constBosonicConfig j then lam j / (N : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hIj ↦ absurd ⟨j, hIj⟩ hI
      rw [h0, hr0]
      simp
  have hψ₀_sum : ∑ I : ConfigIndex .bosonic Nb N, ‖ψ₀ I‖ ^ 2 = 1 := by
    simp_rw [hψ₀_norm_sq]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin Nb,
        (∑ I : ConfigIndex .bosonic Nb N,
          if I = constBosonicConfig j then lam j / (N : ℝ) else 0) = lam j / (N : ℝ) := by
      intro j
      simp
    simp_rw [hinner, ← Finset.sum_div, hlam_sum, div_self hN_ne]
  let Φ : (Fin N → Fin Nb) → ℂ := fun x ↦
    ∑ I : ConfigIndex .bosonic Nb N, ψ₀ I * basisState I x
  have hΦ_eq : ∀ x : Fin N → Fin Nb,
      Φ x = ∑ a : Fin Nb, if x = (fun _ ↦ a) then c a else 0 := by
    intro x
    simp only [Φ, ψ₀, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (constBosonicConfig a)]
    · simp only [↓reduceIte, basisState_constBosonicConfig]
      split_ifs <;> ring
    · intro I _ hI
      simp [hI]
    · intro ha
      exact absurd (Finset.mem_univ _) ha
  let ρ₀ := Matrix.vecMulVec ψ₀ (star ψ₀)
  have hker₀ : ∀ x y : Fin N → Fin Nb, configKernel ρ₀ x y = Φ x * star (Φ y) := by
    intro x y
    rw [configKernel_def]
    simp only [ρ₀, Matrix.vecMulVec_apply, Pi.star_apply, Φ, star_sum, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ by ring
  have honeRDM₀ : oneRDM ρ₀ = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
    ext i j
    rw [oneRDM_apply]
    simp_rw [hker₀]
    have hslot : ∀ k : Fin N,
        (∑ x : Fin N → Fin Nb, ∑ y : Fin N → Fin Nb,
          if x k = i ∧ y k = j ∧ ∀ m : Fin N, m ≠ k → x m = y m then
            Φ x * star (Φ y) else 0) =
          if i = j then ((lam i / (N : ℝ) : ℝ) : ℂ) else 0 := by
      intro k
      have hk_other : ∃ k' : Fin N, k' ≠ k := by
        by_cases hk0 : (k : ℕ) = 0
        · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
          have hv := congr_arg Fin.val heq
          dsimp at hv
          omega
        · refine ⟨⟨0, by omega⟩, fun heq ↦ ?_⟩
          have hv := congr_arg Fin.val heq
          dsimp at hv
          omega
      rcases hk_other with ⟨k', hk'⟩
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (fun _ : Fin N ↦ i)]
        · rw [Finset.sum_eq_single (fun _ : Fin N ↦ i)]
          · simp only [true_and, implies_true, ↓reduceIte, hΦ_eq]
            have hΦi : (∑ a : Fin Nb, if (fun _ : Fin N ↦ i) = (fun _ ↦ a) then c a else 0) =
                c i := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro a _ hai
                exact ite_eq_right_iff.mpr fun h ↦ absurd (congr_fun h k).symm hai
              · intro hi
                exact absurd (Finset.mem_univ _) hi
            rw [hΦi]
            simp only [c, RCLike.star_def, Complex.conj_ofReal]
            exact_mod_cast Real.mul_self_sqrt (div_nonneg (hlam_nonneg i) hN_pos.le)
          · intro y _ hy
            split_ifs with hc
            · exfalso
              apply hy
              funext m
              by_cases hmk : m = k
              · subst hmk; exact hc.2.1
              · exact (hc.2.2 m hmk).symm
            · rfl
          · intro hi
            exact absurd (Finset.mem_univ _) hi
        · intro x _ hx
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          split_ifs with hc
          · rw [hΦ_eq x]
            have hΦx0 : (∑ a : Fin Nb, if x = (fun _ ↦ a) then c a else 0) = 0 := by
              refine Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun hxa ↦ ?_
              have hai : a = i := (congr_fun hxa k).symm.trans hc.1
              subst hai
              exact False.elim (hx hxa)
            rw [hΦx0, zero_mul]
          · rfl
        · intro hi
          exact absurd (Finset.mem_univ _) hi
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        split_ifs with hc
        · by_cases hconst_x : ∃ a : Fin Nb, x = fun _ ↦ a
          · by_cases hconst_y : ∃ b : Fin Nb, y = fun _ ↦ b
            · rcases hconst_x with ⟨a, rfl⟩
              rcases hconst_y with ⟨b, rfl⟩
              have hab : a = b := hc.2.2 k' hk'
              exact absurd (hc.1.symm.trans (hab.trans hc.2.1)) hij
            · rw [hΦ_eq y]
              have h0 : (∑ b : Fin Nb, if y = (fun _ ↦ b) then c b else 0) = 0 :=
                Finset.sum_eq_zero fun b _ ↦
                  ite_eq_right_iff.mpr fun hyb ↦ False.elim (hconst_y ⟨b, hyb⟩)
              rw [h0, star_zero, mul_zero]
          · rw [hΦ_eq x]
            have h0 : (∑ a : Fin Nb, if x = (fun _ ↦ a) then c a else 0) = 0 :=
              Finset.sum_eq_zero fun a _ ↦
                ite_eq_right_iff.mpr fun hxa ↦ False.elim (hconst_x ⟨a, hxa⟩)
            rw [h0, zero_mul]
        · rfl
    simp_rw [hslot]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.diagonal_apply_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hN_c : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      push_cast
      exact mul_div_cancel₀ _ hN_c
    · simp [hij, Matrix.diagonal_apply_ne]
  let L := liftMatrix (s := .bosonic) (N := N) U
  have hLL_left : Lᴴ * L = 1 := by
    dsimp [L]
    rw [liftMatrix_conjTranspose, ← liftMatrix_mul, hU_left, liftMatrix_one]
  let ψ := L.mulVec ψ₀
  have hψ_conj : Matrix.vecMulVec ψ (star ψ) = L * ρ₀ * Lᴴ := vecMulVec_mulVec_conj L ψ₀
  have hρ₀_tr : ρ₀.trace = 1 := by
    rw [Matrix.trace]
    have hdiag : ∀ I : ConfigIndex .bosonic Nb N, ρ₀.diag I = ((‖ψ₀ I‖ ^ 2 : ℝ) : ℂ) := fun I ↦ by
      simp only [Matrix.diag_apply, ρ₀, Matrix.vecMulVec_apply, Pi.star_apply]
      rw [mul_comm]
      simpa [RCLike.star_def] using Complex.conj_mul' (ψ₀ I)
    simp_rw [hdiag]
    exact_mod_cast hψ₀_sum
  have hρ₀_dens : ρ₀.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_vecMulVec_star ψ₀, hρ₀_tr⟩
  have hψ_dens : (Matrix.vecMulVec ψ (star ψ)).IsDensityMatrix := by
    rw [hψ_conj]
    exact hρ₀_dens.conj_of_conjTranspose_mul_self hLL_left
  have hψ_norm : ∑ I : ConfigIndex .bosonic Nb N, ‖ψ I‖ ^ 2 = 1 := by
    have htr := hψ_dens.trace
    rw [Matrix.trace] at htr
    have hdiag : ∀ I : ConfigIndex .bosonic Nb N,
        (Matrix.vecMulVec ψ (star ψ)).diag I = ((‖ψ I‖ ^ 2 : ℝ) : ℂ) := fun I ↦ by
      simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      rw [mul_comm]
      simpa [RCLike.star_def] using Complex.conj_mul' (ψ I)
    simp_rw [hdiag] at htr
    exact_mod_cast htr
  refine ⟨ψ, hψ_norm, mem_densityOperators_iff.mpr hψ_dens, ?_⟩
  rw [hψ_conj, oneRDM_conj_liftMatrix hU_left ρ₀, honeRDM₀]
  exact (isHermitian_eq_conj_diagonal hH).symm

private theorem hypersimplex_convex_combination_aux {Nb N : ℕ} :
    ∀ (m : ℕ) (lam : Fin Nb → ℝ),
      (∀ i, 0 ≤ lam i) →
      (∀ i, lam i ≤ 1) →
      (∑ i : Fin Nb, lam i = (N : ℝ)) →
      (Finset.univ.filter fun i : Fin Nb ↦ 0 < lam i ∧ lam i < 1).card ≤ m →
      ∃ μ : ConfigIndex .fermionic Nb N → ℝ,
        (∀ I, 0 ≤ μ I) ∧ (∑ I, μ I = 1) ∧
          ∀ i : Fin Nb, ∑ I, μ I * (orbitalCount I i : ℝ) = lam i
  | 0, lam, h0, h1, hsum, hcard => by
      classical
      have hemp : (Finset.univ.filter fun i : Fin Nb ↦ 0 < lam i ∧ lam i < 1) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      let S : Finset (Fin Nb) := Finset.univ.filter fun i : Fin Nb ↦ lam i = 1
      have hlam_S : ∀ i : Fin Nb, lam i = if i ∈ S then 1 else 0 := fun i ↦ by
        have hnot : ¬ (0 < lam i ∧ lam i < 1) := fun h ↦ by
          have hmem : i ∈ Finset.univ.filter (fun j : Fin Nb ↦ 0 < lam j ∧ lam j < 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty i hmem
        by_cases hi1 : lam i = 1
        · simp [S, hi1]
        · have hi_lt : lam i < 1 := lt_of_le_of_ne (h1 i) hi1
          rcases eq_or_lt_of_le (h0 i) with hi0 | hi_pos
          · simp [S, ← hi0]
          · exact False.elim (hnot ⟨hi_pos, hi_lt⟩)
      have hScard : S.card = N := by
        have hsum' : ∑ i : Fin Nb, lam i = (S.card : ℝ) := by
          simp_rw [hlam_S]
          rw [Finset.sum_boole]
          simp
        exact_mod_cast hsum'.symm.trans hsum
      let I₀ : ConfigIndex .fermionic Nb N := fermionicOfFinset S hScard
      have hcnt : ∀ i : Fin Nb, (orbitalCount I₀ i : ℝ) = lam i := fun i ↦ by
        rw [hlam_S i]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          have himg : i ∈ Finset.univ.image I₀.1 := by
            rwa [image_fermionicOfFinset]
          rcases Finset.mem_image.mp himg with ⟨k, _, hk⟩
          have hpos : 1 ≤ orbitalCount I₀ i :=
            Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
          have hle : orbitalCount I₀ i ≤ 1 := orbitalCount_fermionic_le_one I₀ i
          exact_mod_cast le_antisymm hle hpos
        · simp only [hi, ↓reduceIte]
          have h0_cnt : orbitalCount I₀ i = 0 := by
            rw [orbitalCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k _ hk
            have himg : i ∈ Finset.univ.image I₀.1 :=
              Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
            rw [image_fermionicOfFinset] at himg
            exact hi himg
          simp [h0_cnt]
      refine ⟨fun I ↦ if I = I₀ then 1 else 0, fun I ↦ by dsimp; split_ifs <;> positivity,
        by simp, fun i ↦ ?_⟩
      simp [hcnt i]
  | m + 1, lam, h0, h1, hsum, hcard => by
      classical
      let F := Finset.univ.filter fun i : Fin Nb ↦ 0 < lam i ∧ lam i < 1
      change F.card ≤ m + 1 at hcard
      by_cases hle : F.card ≤ m
      · exact hypersimplex_convex_combination_aux m lam h0 h1 hsum hle
      · have hF_eq : F.card = m + 1 := by omega
        have hF_ne_one : F.card ≠ 1 := by
          intro h1_card
          rcases Finset.card_eq_one.mp h1_card with ⟨i₀, hi₀⟩
          have hi₀_mem : i₀ ∈ F := by rw [hi₀]; exact Finset.mem_singleton_self i₀
          rcases (Finset.mem_filter.mp hi₀_mem).2 with ⟨hpos_i₀, hlt_i₀⟩
          let T := (Finset.univ.erase i₀).filter fun j : Fin Nb ↦ lam j = 1
          have hrest : ∀ j ∈ Finset.univ.erase i₀, lam j = if j ∈ T then 1 else 0 := by
            intro j hj
            have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
            have hj_not : ¬ (0 < lam j ∧ lam j < 1) := fun h ↦ by
              have hmem : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
              rw [hi₀, Finset.mem_singleton] at hmem
              exact hj_ne hmem
            by_cases hj1 : lam j = 1
            · simp [T, hj, hj1]
            · have hj_lt : lam j < 1 := lt_of_le_of_ne (h1 j) hj1
              rcases eq_or_lt_of_le (h0 j) with hj0 | hj_pos
              · simp [T, hj, ← hj0]
              · exact False.elim (hj_not ⟨hj_pos, hj_lt⟩)
          have hsum_erase : ∑ j ∈ Finset.univ.erase i₀, lam j = (T.card : ℝ) := by
            rw [Finset.sum_congr rfl hrest, Finset.sum_boole]
            have hinter : (Finset.univ.erase i₀).filter (· ∈ T) = T := by
              ext j
              simp [T]
            rw [hinter]
          have hsplit : lam i₀ + (T.card : ℝ) = (N : ℝ) := by
            rw [← hsum_erase, Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hsum]
          have hT_lt : T.card < N := by
            have hlt_r : (T.card : ℝ) < (N : ℝ) := by linarith
            exact_mod_cast hlt_r
          have hN_lt : N < T.card + 1 := by
            have hlt_r : (N : ℝ) < ((T.card + 1 : ℕ) : ℝ) := by push_cast; linarith
            exact_mod_cast hlt_r
          omega
        have hF_two : 1 < F.card := by omega
        rcases Finset.one_lt_card_iff.mp hF_two with ⟨i, j, hiF, hjF, hij⟩
        rcases (Finset.mem_filter.mp hiF).2 with ⟨hi_pos, hi_lt⟩
        rcases (Finset.mem_filter.mp hjF).2 with ⟨hj_pos, hj_lt⟩
        let δ₁ : ℝ := min (1 - lam i) (lam j)
        let δ₂ : ℝ := min (lam i) (1 - lam j)
        have hδ₁_pos : 0 < δ₁ := lt_min (sub_pos.mpr hi_lt) hj_pos
        have hδ₂_pos : 0 < δ₂ := lt_min hi_pos (sub_pos.mpr hj_lt)
        let lam₁ : Fin Nb → ℝ := fun a ↦
          lam a + (if a = i then δ₁ else 0) - (if a = j then δ₁ else 0)
        let lam₂ : Fin Nb → ℝ := fun a ↦
          lam a - (if a = i then δ₂ else 0) + (if a = j then δ₂ else 0)
        have hlam₁_0 : ∀ a, 0 ≤ lam₁ a := fun a ↦ by
          dsimp [lam₁]
          by_cases hai : a = i
          · subst hai; simp [hij]; linarith
          · by_cases haj : a = j
            · subst haj; simp [hai]; linarith [min_le_right (1 - lam i) (lam a)]
            · simp [hai, haj, h0 a]
        have hlam₁_1 : ∀ a, lam₁ a ≤ 1 := fun a ↦ by
          dsimp [lam₁]
          by_cases hai : a = i
          · subst hai; simp [hij]; linarith [min_le_left (1 - lam a) (lam j)]
          · by_cases haj : a = j
            · subst haj; simp [hai]; linarith [h1 a]
            · simp [hai, haj, h1 a]
        have hlam₁_sum : ∑ a : Fin Nb, lam₁ a = (N : ℝ) := by
          simp only [lam₁, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hsum]
          ring
        have hF₁_card :
            (Finset.univ.filter fun a : Fin Nb ↦ 0 < lam₁ a ∧ lam₁ a < 1).card ≤ m := by
          let F₁ := Finset.univ.filter fun a : Fin Nb ↦ 0 < lam₁ a ∧ lam₁ a < 1
          change F₁.card ≤ m
          have hsub : F₁ ⊆ F := fun a ha ↦ by
            by_cases hai : a = i
            · subst hai; exact hiF
            · by_cases haj : a = j
              · subst haj; exact hjF
              · have heq : lam₁ a = lam a := by simp [lam₁, hai, haj]
                rcases (Finset.mem_filter.mp ha).2 with ⟨hpos, hlt⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq ▸ hpos, heq ▸ hlt⟩
          have hssub : F₁ ⊂ F := by
            rcases min_choice (1 - lam i) (lam j) with hmin | hmin
            · refine Finset.ssubset_iff_of_subset hsub |>.mpr ⟨i, hiF, fun hi1 ↦ ?_⟩
              have hval : lam₁ i = 1 := by
                dsimp [lam₁, δ₁]; simp only [↓reduceIte, hij]; rw [hmin]; ring
              exact (ne_of_lt (Finset.mem_filter.mp hi1).2.2) hval
            · refine Finset.ssubset_iff_of_subset hsub |>.mpr ⟨j, hjF, fun hj1 ↦ ?_⟩
              have hval : lam₁ j = 0 := by
                dsimp [lam₁, δ₁]; simp only [hij.symm, ↓reduceIte]; rw [hmin]; ring
              exact (ne_of_gt (Finset.mem_filter.mp hj1).2.1) hval
          have hlt_card := Finset.card_lt_card hssub
          omega
        have hlam₂_0 : ∀ a, 0 ≤ lam₂ a := fun a ↦ by
          dsimp [lam₂]
          by_cases hai : a = i
          · subst hai; simp [hij]; linarith [min_le_left (lam a) (1 - lam j)]
          · by_cases haj : a = j
            · subst haj; simp [hai]; linarith
            · simp [hai, haj, h0 a]
        have hlam₂_1 : ∀ a, lam₂ a ≤ 1 := fun a ↦ by
          dsimp [lam₂]
          by_cases hai : a = i
          · subst hai; simp [hij]; linarith [h1 a]
          · by_cases haj : a = j
            · subst haj; simp [hai]; linarith [min_le_right (lam i) (1 - lam a)]
            · simp [hai, haj, h1 a]
        have hlam₂_sum : ∑ a : Fin Nb, lam₂ a = (N : ℝ) := by
          simp only [lam₂, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, hsum]
          ring
        have hF₂_card :
            (Finset.univ.filter fun a : Fin Nb ↦ 0 < lam₂ a ∧ lam₂ a < 1).card ≤ m := by
          let F₂ := Finset.univ.filter fun a : Fin Nb ↦ 0 < lam₂ a ∧ lam₂ a < 1
          change F₂.card ≤ m
          have hsub : F₂ ⊆ F := fun a ha ↦ by
            by_cases hai : a = i
            · subst hai; exact hiF
            · by_cases haj : a = j
              · subst haj; exact hjF
              · have heq : lam₂ a = lam a := by simp [lam₂, hai, haj]
                rcases (Finset.mem_filter.mp ha).2 with ⟨hpos, hlt⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq ▸ hpos, heq ▸ hlt⟩
          have hssub : F₂ ⊂ F := by
            rcases min_choice (lam i) (1 - lam j) with hmin | hmin
            · refine Finset.ssubset_iff_of_subset hsub |>.mpr ⟨i, hiF, fun hi2 ↦ ?_⟩
              have hval : lam₂ i = 0 := by
                dsimp [lam₂, δ₂]; simp only [↓reduceIte, hij]; rw [hmin]; ring
              exact (ne_of_gt (Finset.mem_filter.mp hi2).2.1) hval
            · refine Finset.ssubset_iff_of_subset hsub |>.mpr ⟨j, hjF, fun hj2 ↦ ?_⟩
              have hval : lam₂ j = 1 := by
                dsimp [lam₂, δ₂]; simp only [hij.symm, ↓reduceIte]; rw [hmin]; ring
              exact (ne_of_lt (Finset.mem_filter.mp hj2).2.2) hval
          have hlt_card := Finset.card_lt_card hssub
          omega
        rcases hypersimplex_convex_combination_aux m lam₁ hlam₁_0 hlam₁_1 hlam₁_sum hF₁_card with
          ⟨μ₁, hμ₁_0, hμ₁_sum, hμ₁_eq⟩
        rcases hypersimplex_convex_combination_aux m lam₂ hlam₂_0 hlam₂_1 hlam₂_sum hF₂_card with
          ⟨μ₂, hμ₂_0, hμ₂_sum, hμ₂_eq⟩
        let t₁ : ℝ := δ₂ / (δ₁ + δ₂)
        let t₂ : ℝ := δ₁ / (δ₁ + δ₂)
        have hden_pos : 0 < δ₁ + δ₂ := add_pos hδ₁_pos hδ₂_pos
        have hden_ne : δ₁ + δ₂ ≠ 0 := hden_pos.ne'
        have ht₁_0 : 0 ≤ t₁ := div_nonneg hδ₂_pos.le hden_pos.le
        have ht₂_0 : 0 ≤ t₂ := div_nonneg hδ₁_pos.le hden_pos.le
        have ht_sum : t₁ + t₂ = 1 := by
          dsimp [t₁, t₂]
          rw [← add_div, add_comm δ₂ δ₁, div_self hden_ne]
        refine ⟨fun I ↦ t₁ * μ₁ I + t₂ * μ₂ I,
          fun I ↦ add_nonneg (mul_nonneg ht₁_0 (hμ₁_0 I)) (mul_nonneg ht₂_0 (hμ₂_0 I)),
          ?_, fun a ↦ ?_⟩
        · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ₁_sum, hμ₂_sum, mul_one, ht_sum]
        · have hlin : (∑ I, (t₁ * μ₁ I + t₂ * μ₂ I) * (orbitalCount I a : ℝ)) =
              t₁ * lam₁ a + t₂ * lam₂ a := by
            simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hμ₁_eq a,
              hμ₂_eq a]
          rw [hlin]
          dsimp [t₁, t₂, lam₁, lam₂]
          by_cases hai : a = i
          · subst hai
            simp only [↓reduceIte, hij]
            field_simp [hden_ne]
            ring
          · by_cases haj : a = j
            · subst haj
              simp only [hai, ↓reduceIte]
              field_simp [hden_ne]
              ring
            · simp only [hai, haj, ↓reduceIte]
              field_simp [hden_ne]
              ring

/-- Coleman's ensemble `N`-representability theorem: every `γ ∈ nRepresentable1RDMs s Nb N` is the
1RDM of at least one `N`-particle density matrix `ρ ∈ densityOperators s Nb N`. -/
theorem coleman_n_representable {s : ParticleStatistics} {Nb N : ℕ}
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hγ : γ ∈ nRepresentable1RDMs s Nb N) :
    ∃ ρ ∈ densityOperators s Nb N, oneRDM ρ = γ := by
  classical
  cases s with
  | bosonic =>
      rw [mem_nRepresentable1RDMs_bosonic_iff] at hγ
      rcases hγ with ⟨hγ_psd, hγ_tr⟩
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have hγ0 : γ = 0 := hγ_psd.re_trace_eq_zero_iff.mp (by simp [hγ_tr])
        subst hγ0
        have huniq : Unique (ConfigIndex .bosonic Nb 0) :=
          { default := ⟨Fin.elim0, fun k ↦ Fin.elim0 k⟩
            uniq := fun I ↦ Subtype.ext (funext fun k ↦ Fin.elim0 k) }
        refine ⟨(1 : Matrix (ConfigIndex .bosonic Nb 0) (ConfigIndex .bosonic Nb 0) ℂ), ?_, ?_⟩
        · rw [mem_densityOperators_iff, Matrix.isDensityMatrix_iff]
          refine ⟨Matrix.PosSemidef.one, ?_⟩
          rw [Matrix.trace_one, Fintype.card_unique]
          simp
        · ext i j
          rw [oneRDM_apply]
          simp
      · have hH : γ.IsHermitian := hγ_psd.isHermitian
        let U : Matrix (Fin Nb) (Fin Nb) ℂ := hH.eigenvectorUnitary
        have hU_mem : U ∈ Matrix.unitaryGroup (Fin Nb) ℂ := hH.eigenvectorUnitary.2
        have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
        let lam : Fin Nb → ℝ := hH.eigenvalues
        have hlam_nonneg : ∀ j : Fin Nb, 0 ≤ lam j := fun j ↦ hγ_psd.eigenvalues_nonneg j
        have hlam_sum : ∑ j : Fin Nb, lam j = (N : ℝ) := by
          have htr_re := congr_arg RCLike.re hγ_tr
          rw [hH.trace_eq_sum_eigenvalues] at htr_re
          simpa [lam] using htr_re
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
        have hinj := constBosonicConfig_injective (Nb := Nb) hN
        let μ : ConfigIndex .bosonic Nb N → ℝ := fun I ↦
          ∑ j : Fin Nb, if I = constBosonicConfig j then lam j / (N : ℝ) else 0
        have hμ_nonneg : ∀ I, 0 ≤ μ I := fun I ↦
          Finset.sum_nonneg fun j _ ↦ by
            split_ifs
            · exact div_nonneg (hlam_nonneg j) hN_pos.le
            · rfl
        have hμ_sum : ∑ I : ConfigIndex .bosonic Nb N, μ I = 1 := by
          simp only [μ]
          rw [Finset.sum_comm]
          have hinner : ∀ j : Fin Nb,
              (∑ I : ConfigIndex .bosonic Nb N,
                if I = constBosonicConfig j then lam j / (N : ℝ) else 0) = lam j / (N : ℝ) :=
            fun j ↦ by simp
          simp_rw [hinner, ← Finset.sum_div, hlam_sum, div_self hN_ne]
        let ρ₀ := Matrix.diagonal (fun I : ConfigIndex .bosonic Nb N ↦ (μ I : ℂ))
        have hρ₀_dens : ρ₀.IsDensityMatrix := by
          rw [Matrix.isDensityMatrix_iff]
          refine ⟨posSemidef_diagonal_of_nonneg hμ_nonneg, ?_⟩
          rw [Matrix.trace_diagonal]
          exact_mod_cast hμ_sum
        have honeRDM₀ : oneRDM ρ₀ = Matrix.diagonal (fun i : Fin Nb ↦ (lam i : ℂ)) := by
          rw [oneRDM_diagonal]
          congr 1
          funext i
          simp only [μ, Complex.ofReal_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          have hterm : ∀ j : Fin Nb,
              (∑ I : ConfigIndex .bosonic Nb N,
                ((if I = constBosonicConfig j then lam j / (N : ℝ) else 0 : ℝ) : ℂ) *
                  (orbitalCount I i : ℂ)) =
                if j = i then (lam i : ℂ) else 0 := by
            intro j
            rw [Finset.sum_eq_single (constBosonicConfig (N := N) j)]
            · simp only [↓reduceIte, orbitalCount_constBosonicConfig]
              by_cases hji : j = i
              · subst hji
                simp only [↓reduceIte]
                have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
                push_cast
                exact div_mul_cancel₀ _ hN_c
              · simp [hji]
            · intro I _ hI
              simp [hI]
            · intro hj
              exact absurd (Finset.mem_univ _) hj
          simp_rw [hterm]
          simp
        let L := liftMatrix (s := .bosonic) (N := N) U
        have hLL_left : Lᴴ * L = 1 := by
          dsimp [L]
          rw [liftMatrix_conjTranspose, ← liftMatrix_mul, hU_left, liftMatrix_one]
        refine ⟨L * ρ₀ * Lᴴ, mem_densityOperators_iff.mpr
          (hρ₀_dens.conj_of_conjTranspose_mul_self hLL_left), ?_⟩
        rw [oneRDM_conj_liftMatrix hU_left ρ₀, honeRDM₀]
        exact (isHermitian_eq_conj_diagonal hH).symm
  | fermionic =>
      rw [mem_nRepresentable1RDMs_fermionic_iff] at hγ
      rcases hγ with ⟨hγ_psd, hγ_sub, hγ_tr⟩
      have hH : γ.IsHermitian := hγ_psd.isHermitian
      let U : Matrix (Fin Nb) (Fin Nb) ℂ := hH.eigenvectorUnitary
      have hU_mem : U ∈ Matrix.unitaryGroup (Fin Nb) ℂ := hH.eigenvectorUnitary.2
      have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
      let lam : Fin Nb → ℝ := hH.eigenvalues
      have hlam_0 : ∀ i : Fin Nb, 0 ≤ lam i := fun i ↦ hγ_psd.eigenvalues_nonneg i
      have hlam_1 : ∀ i : Fin Nb, lam i ≤ 1 := fun i ↦ by
        have hsub_eq := isHermitian_sub_sq_eq_conj_diagonal hH
        have hconj_psd : (Uᴴ * (γ - γ ^ 2) * U).PosSemidef := hγ_sub.conjTranspose_mul_mul_same U
        have hdiag_eq : Uᴴ * (γ - γ ^ 2) * U =
            Matrix.diagonal (fun j ↦ ((lam j * (1 - lam j) : ℝ) : ℂ)) := by
          rw [hsub_eq]
          calc
            Uᴴ * (U * Matrix.diagonal (fun j ↦ ((lam j * (1 - lam j) : ℝ) : ℂ)) * Uᴴ) * U =
                (Uᴴ * U) * Matrix.diagonal (fun j ↦ ((lam j * (1 - lam j) : ℝ) : ℂ)) *
                  (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (fun j ↦ ((lam j * (1 - lam j) : ℝ) : ℂ)) := by
              rw [hU_left, Matrix.one_mul, Matrix.mul_one]
        have hnn := re_diag_nonneg_of_posSemidef hconj_psd i
        rw [hdiag_eq, Matrix.diagonal_apply_eq] at hnn
        have hnn' : 0 ≤ lam i * (1 - lam i) := by simpa using hnn
        by_contra hgt
        push Not at hgt
        nlinarith
      have hlam_sum : ∑ i : Fin Nb, lam i = (N : ℝ) := by
        have htr_re := congr_arg RCLike.re hγ_tr
        rw [hH.trace_eq_sum_eigenvalues] at htr_re
        simpa [lam] using htr_re
      rcases hypersimplex_convex_combination_aux
          (Finset.univ.filter fun i : Fin Nb ↦ 0 < lam i ∧ lam i < 1).card
          lam hlam_0 hlam_1 hlam_sum le_rfl with
        ⟨μ, hμ_0, hμ_sum, hμ_eq⟩
      let ρ₀ := Matrix.diagonal (fun I : ConfigIndex .fermionic Nb N ↦ (μ I : ℂ))
      have hρ₀_dens : ρ₀.IsDensityMatrix := by
        rw [Matrix.isDensityMatrix_iff]
        refine ⟨posSemidef_diagonal_of_nonneg hμ_0, ?_⟩
        rw [Matrix.trace_diagonal]
        exact_mod_cast hμ_sum
      have honeRDM₀ : oneRDM ρ₀ = Matrix.diagonal (fun i : Fin Nb ↦ (lam i : ℂ)) := by
        rw [oneRDM_diagonal]
        congr 1
        funext i
        exact_mod_cast hμ_eq i
      let L := liftMatrix (s := .fermionic) (N := N) U
      have hLL_left : Lᴴ * L = 1 := by
        dsimp [L]
        rw [liftMatrix_conjTranspose, ← liftMatrix_mul, hU_left, liftMatrix_one]
      refine ⟨L * ρ₀ * Lᴴ, mem_densityOperators_iff.mpr
        (hρ₀_dens.conj_of_conjTranspose_mul_self hLL_left), ?_⟩
      rw [oneRDM_conj_liftMatrix hU_left ρ₀, honeRDM₀]
      exact (isHermitian_eq_conj_diagonal hH).symm

end Papers.arxiv_2209_11663
