module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Local Max-Entropy and Free
   Energy Principles Solved by Belief Propagation", arXiv:2207.00841 (v1),
   https://arxiv.org/abs/2207.00841. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Papers.arxiv_2207_00841.RegionComplex

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Gibbs Correspondence, Bethe–Kikuchi Functionals, and Variational Problems

This module formalizes the local Gibbs correspondence, positive and consistent belief polytopes,
projectively faithful flux functionals, local thermodynamic functionals, and the three
Bethe–Kikuchi variational principles:

1. **Gibbs state map and local partition function**: `localPartitionFn`, `localPartitionFn_pos`,
   `localGibbsState`, `localGibbsState_pos`, `sum_localGibbsState_eq_one`,
   `localGibbsState_add_const`, `gibbsMap`, and `gibbsMap_add_regionConst`.
2. **Positive beliefs, consistent beliefs, and consistent manifold**: `positiveBeliefs`,
   `consistentBeliefs`, `gibbsMap_mem_positiveBeliefs`, `nonempty_consistentBeliefs`,
   `consistentManifold`, `consistentManifoldOne`, `gibbsMap_zeta_add_regionConst`, and
   `add_regionConst_mem_consistentManifold_iff`.
3. **Projectively faithful flux functionals and GBP flux**: `IsProjectivelyFaithful`,
   `IsProjectivelyConsistent`, `IsProjectivelyFaithful.isProjectivelyConsistent`, `gbpFlux`, and
   `gbpFlux_sum_pos`.
4. **Local thermodynamic functionals and Gibbs variational principle**: `localEntropy`,
   `localVarFreeEnergy`, `localFreeEnergy`, `localFreeEnergy_add_const`, `log_localGibbsState`,
   `localFreeEnergy_le_localVarFreeEnergy`, `localVarFreeEnergy_localGibbsState`, and
   `eq_localGibbsState_of_localVarFreeEnergy_eq`.
5. **Bethe–Kikuchi functionals, Fréchet derivatives, and variational problems**: `bkVarFreeEnergy`,
   `bkMeanEnergy`, `bkMeanEnergy_zeta_eq_pairing0`, `bkEntropy`, `bkFreeEnergy`,
   `bkEntropyDeriv`, `bkVarFreeEnergyDeriv`, `bkFreeEnergyDeriv`, `hasFDerivAt_bkEntropy`,
   `hasFDerivAt_bkVarFreeEnergy`, `hasFDerivAt_bkFreeEnergy`, `tangentConsistentBeliefs`,
   `IsCriticalVarFreeEnergy`, `isCriticalVarFreeEnergy_iff_pairing0`,
   `IsLocalExtrOn.isCriticalVarFreeEnergy`, `tangentConstrainedBeliefs`, `IsCriticalEntropy`,
   `isCriticalEntropy_iff_pairing0`, `IsLocalExtrOn.isCriticalEntropy`,
   `IsCriticalFreeEnergy`, `isCriticalFreeEnergy_iff_coboundary`, and
   `IsLocalExtrOn.isCriticalFreeEnergy`.

## Main declarations

* `Papers.arxiv_2207_00841.localPartitionFn`, `Papers.arxiv_2207_00841.localGibbsState`,
  `Papers.arxiv_2207_00841.gibbsMap`, `Papers.arxiv_2207_00841.positiveBeliefs`,
  `Papers.arxiv_2207_00841.consistentBeliefs`, `Papers.arxiv_2207_00841.consistentManifold`,
  `Papers.arxiv_2207_00841.consistentManifoldOne`.
* `Papers.arxiv_2207_00841.IsProjectivelyFaithful`,
  `Papers.arxiv_2207_00841.IsProjectivelyConsistent`, `Papers.arxiv_2207_00841.gbpFlux`.
* `Papers.arxiv_2207_00841.localEntropy`, `Papers.arxiv_2207_00841.localVarFreeEnergy`,
  `Papers.arxiv_2207_00841.localFreeEnergy`,
  `Papers.arxiv_2207_00841.localFreeEnergy_le_localVarFreeEnergy`,
  `Papers.arxiv_2207_00841.eq_localGibbsState_of_localVarFreeEnergy_eq`.
* `Papers.arxiv_2207_00841.bkVarFreeEnergy`, `Papers.arxiv_2207_00841.bkMeanEnergy`,
  `Papers.arxiv_2207_00841.bkEntropy`, `Papers.arxiv_2207_00841.bkFreeEnergy`,
  `Papers.arxiv_2207_00841.bkEntropyDeriv`, `Papers.arxiv_2207_00841.bkVarFreeEnergyDeriv`,
  `Papers.arxiv_2207_00841.bkFreeEnergyDeriv`.
* `Papers.arxiv_2207_00841.tangentConsistentBeliefs`,
  `Papers.arxiv_2207_00841.IsCriticalVarFreeEnergy`,
  `Papers.arxiv_2207_00841.tangentConstrainedBeliefs`,
  `Papers.arxiv_2207_00841.IsCriticalEntropy`,
  `Papers.arxiv_2207_00841.IsCriticalFreeEnergy`.

## Source correspondence

* `section1.tex` (Eq. 4) and
  `section2.tex` (Definitions 1–3, Eqs. 7–12, Problems 1–3),
  in `arXiv:2207.00841v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_00841

private lemma sum_fintype_congr {α M : Type*} [AddCommMonoid M] (f : α → M)
    {inst1 inst2 : Fintype α} :
    @Finset.sum _ _ _ (@Finset.univ _ inst1) f =
      @Finset.sum _ _ _ (@Finset.univ _ inst2) f := by rw [Subsingleton.elim inst1 inst2]

private lemma ite_dec_congr {P : Prop} {α : Type*} (d1 d2 : Decidable P) (t e : α) :
    @ite α P d1 t e = @ite α P d2 t e := by rw [Subsingleton.elim d1 d2]

section GibbsCorrespondence

variable {Ω : Type*}

/-- Local partition function `Z_a(\beta, H_a) = \sum_{x_a \in E_a} e^{-\beta H_a(x_a)}`. -/
noncomputable def localPartitionFn (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ)
    {a : Finset Ω} (H_a : RegionState E a → ℝ) : ℝ :=
  let : DecidableEq Ω := Classical.decEq Ω
  ∑ x : RegionState E a, Real.exp (-β * H_a x)

@[simp, grind =]
theorem localPartitionFn_apply [DecidableEq Ω] (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ)
    {a : Finset Ω} (H_a : RegionState E a → ℝ) :
    localPartitionFn E β H_a = ∑ x : RegionState E a, Real.exp (-β * H_a x) :=
  sum_fintype_congr _

/-- The local partition function is strictly positive when all fiber state spaces are nonempty. -/
theorem localPartitionFn_pos (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (β : ℝ) {a : Finset Ω} (H_a : RegionState E a → ℝ) :
    0 < localPartitionFn E β H_a := by
  classical
  rw [localPartitionFn_apply]
  exact Finset.sum_pos (fun x _ ↦ Real.exp_pos (-β * H_a x)) Finset.univ_nonempty

/-- Local Gibbs state `\rho^\beta_a(H_a)(x_a) = e^{-\beta H_a(x_a)} / Z_a(\beta, H_a)`. -/
noncomputable def localGibbsState (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ)
    {a : Finset Ω} (H_a : RegionState E a → ℝ) (x : RegionState E a) : ℝ :=
  Real.exp (-β * H_a x) / localPartitionFn E β H_a

theorem localGibbsState_def (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ)
    {a : Finset Ω} (H_a : RegionState E a → ℝ) (x : RegionState E a) :
    localGibbsState E β H_a x = Real.exp (-β * H_a x) / localPartitionFn E β H_a := rfl

/-- Every local Gibbs probability is strictly positive when all fiber state spaces are
nonempty. -/
theorem localGibbsState_pos (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (β : ℝ) {a : Finset Ω} (H_a : RegionState E a → ℝ) (x : RegionState E a) :
    0 < localGibbsState E β H_a x :=
  div_pos (Real.exp_pos (-β * H_a x)) (localPartitionFn_pos E β H_a)

/-- Local Gibbs states are normalized to sum to `1` over `E_a`. -/
theorem sum_localGibbsState_eq_one [DecidableEq Ω] (E : Ω → Type*) [∀ i, Fintype (E i)]
    [∀ i, Nonempty (E i)] (β : ℝ) {a : Finset Ω} (H_a : RegionState E a → ℝ) :
    (∑ x : RegionState E a, localGibbsState E β H_a x) = 1 := by
  simp only [localGibbsState, div_eq_mul_inv, ← Finset.sum_mul, ← localPartitionFn_apply]
  exact mul_inv_cancel₀ (localPartitionFn_pos E β H_a).ne'

/-- Shifting a local energy `H_a` by a constant leaves its local Gibbs state unchanged. -/
theorem localGibbsState_add_const (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ)
    {a : Finset Ω} (H_a : RegionState E a → ℝ) (c : ℝ) :
    localGibbsState E β (fun x ↦ H_a x + c) = localGibbsState E β H_a := by
  classical
  ext x
  simp only [localGibbsState, localPartitionFn_apply, mul_add, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero _)

/-- Global Gibbs state map `\rho^\beta : C_0(K, \mathbb{R}^E) \to C_0(K, \mathbb{R}^E)^*`,
applying `localGibbsState` on each region `a \in K`. -/
noncomputable def gibbsMap (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (β : ℝ) (H : C0 K E) : C0Dual K E :=
  fun a x ↦ localGibbsState E β (H a) x

@[simp, grind =]
theorem gibbsMap_apply (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (β : ℝ) (H : C0 K E) (a : K) (x : RegionState E a.1) :
    gibbsMap K E β H a x = localGibbsState E β (H a) x := rfl

/-- Adding region-dependent constants `c \in \mathbb{R}^K` to local energies `H \in C_0`
preserves the Gibbs belief `\rho^\beta(H)`. -/
theorem gibbsMap_add_regionConst (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (β : ℝ) (H : C0 K E) (c : K → ℝ) :
    gibbsMap K E β (fun a x ↦ H a x + c a) = gibbsMap K E β H := by
  ext a x
  exact congr_fun (localGibbsState_add_const E β (H a) (c a)) x

end GibbsCorrespondence

section BeliefsAndManifold

variable {Ω : Type*}

/-- Convex subspace `\Delta_0 \subseteq C_0(K, \mathbb{R}^E)^*` of strictly positive,
normalized local beliefs `p_a \in \mathrm{Prob}(E_a)` with `p_a > 0` for all `a \in K`. -/
def positiveBeliefs (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] :
    Set (C0Dual K E) :=
  { p | ∀ a : K, (∀ x, 0 < p a x) ∧
    let : DecidableEq Ω := Classical.decEq Ω
    ∑ x, p a x = 1 }

@[simp, grind =]
theorem mem_positiveBeliefs_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) :
    p ∈ positiveBeliefs K E ↔ ∀ a : K, (∀ x, 0 < p a x) ∧ ∑ x, p a x = 1 := by
  simp only [positiveBeliefs, Set.mem_ofPred_eq]
  exact forall_congr' fun a ↦ and_congr_right fun _ ↦ by rw [sum_fintype_congr]

/-- Subconvex polytope `\Gamma_0 = \Delta_0 \cap \Ker(d)` of positive, marginally consistent
beliefs. -/
noncomputable def consistentBeliefs (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] : Set (C0Dual K E) :=
  positiveBeliefs K E ∩ (consistentDensities K E : Set (C0Dual K E))

@[simp, grind =]
theorem mem_consistentBeliefs_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) :
    p ∈ consistentBeliefs K E ↔
      (∀ a : K, (∀ x, 0 < p a x) ∧ ∑ x, p a x = 1) ∧ coboundary K E p = 0 := by
  simp only [consistentBeliefs, Set.mem_inter_iff, SetLike.mem_coe, mem_positiveBeliefs_iff,
    mem_consistentDensities_iff]

/-- Every Gibbs state `\rho^\beta(H)` belongs to `\Delta_0` when fiber state spaces are
nonempty. -/
theorem gibbsMap_mem_positiveBeliefs (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (β : ℝ) (H : C0 K E) :
    gibbsMap K E β H ∈ positiveBeliefs K E := by
  classical
  exact (mem_positiveBeliefs_iff K E _).mpr fun a ↦
    ⟨fun x ↦ localGibbsState_pos E β (H a) x, sum_localGibbsState_eq_one E β (H a)⟩

private def regionStateSplitEquiv [DecidableEq Ω] (E : Ω → Type*) {a b : Finset Ω}
    (hba : b ⊆ a) :
    RegionState E a ≃ RegionState E b × RegionState E (a \ b) where
  toFun y := (restrictState hba y, restrictState Finset.sdiff_subset y)
  invFun p i := if hi : i.1 ∈ b then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
  left_inv y := by
    ext i
    by_cases hi : i.1 ∈ b
    · exact dite_eq_left hi
    · exact dite_eq_right hi
  right_inv p := by
    ext i
    · exact dite_eq_left i.2
    · exact dite_eq_right (Finset.mem_sdiff.mp i.2).2

/-- The consistent belief polytope `\Gamma_0` is nonempty whenever all fiber state spaces `E_i`
are nonempty, witnessed by the uniform product beliefs. -/
theorem nonempty_consistentBeliefs (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] : (consistentBeliefs K E).Nonempty := by
  classical
  let p : C0Dual K E := fun a _ ↦ (Fintype.card (RegionState E a.1) : ℝ)⁻¹
  refine ⟨p, (mem_consistentBeliefs_iff K E p).mpr ⟨fun a ↦ ?_, ?_⟩⟩
  · have hpos : (0 : ℝ) < Fintype.card (RegionState E a.1) :=
      Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ ↦ inv_pos.mpr hpos, ?_⟩
    simp only [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  · ext e x_b
    rw [coboundary_apply, Pi.zero_apply, Pi.zero_apply, sub_eq_zero, marginalProj_apply]
    let a := e.1.1
    let b := e.1.2
    have hba : b.1 ⊆ a.1 := e.2.le
    let D := RegionState E (a.1 \ b.1)
    have hcard : Fintype.card (RegionState E a.1) =
        Fintype.card (RegionState E b.1) * Fintype.card D :=
      (Fintype.card_congr (regionStateSplitEquiv E hba)).trans (Fintype.card_prod _ _)
    have hD_ne : (Fintype.card D : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hsum :
        (∑ y : RegionState E a.1,
          if restrictState hba y = x_b then p a y else 0) =
        ∑ q : RegionState E b.1 × D,
          if q.1 = x_b then (Fintype.card (RegionState E a.1) : ℝ)⁻¹ else 0 :=
      Fintype.sum_equiv (regionStateSplitEquiv E hba) _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_prod_type]
    have hinner : ∀ u : RegionState E b.1,
        (∑ _v : D, if u = x_b then (Fintype.card (RegionState E a.1) : ℝ)⁻¹ else 0) =
        if u = x_b then (Fintype.card D : ℝ) * (Fintype.card (RegionState E a.1) : ℝ)⁻¹ else 0 :=
      fun u ↦ by
        by_cases hu : u = x_b <;> simp [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x_b)]
    symm
    change (Fintype.card D : ℝ) * (Fintype.card (RegionState E a.1) : ℝ)⁻¹ =
      (Fintype.card (RegionState E b.1) : ℝ)⁻¹
    rw [hcard, Nat.cast_mul, mul_inv, mul_comm (Fintype.card (RegionState E b.1) : ℝ)⁻¹,
      ← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul]

/-- Consistent manifold `\mathrm{Fix}^\beta = (\rho^\beta \circ \zeta)^{-1}(\Gamma_0)
\subseteq C_0(K, \mathbb{R}^E)`. -/
noncomputable def consistentManifold (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) : Set (C0 K E) :=
  { v | gibbsMap K E β (zetaTransform K E v) ∈ consistentBeliefs K E }

@[simp, grind =]
theorem mem_consistentManifold_iff (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (v : C0 K E) :
    v ∈ consistentManifold K E β ↔
      gibbsMap K E β (zetaTransform K E v) ∈ consistentBeliefs K E := Iff.rfl

/-- Unit-temperature consistent manifold `\mathrm{Fix} = \mathrm{Fix}^1`. -/
noncomputable def consistentManifoldOne (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] : Set (C0 K E) :=
  consistentManifold K E 1

@[simp, grind =]
theorem mem_consistentManifoldOne_iff (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (v : C0 K E) :
    v ∈ consistentManifoldOne K E ↔ v ∈ consistentManifold K E 1 := Iff.rfl

/-- Adding region-dependent constants `c \in \mathbb{R}^K` to `v \in C_0` preserves
`\rho^\beta(\zeta v)`. -/
theorem gibbsMap_zeta_add_regionConst (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (v : C0 K E) (c : K → ℝ) :
    gibbsMap K E β (zetaTransform K E (fun a x ↦ v a x + c a)) =
      gibbsMap K E β (zetaTransform K E v) := by
  classical
  let C : K → ℝ := fun a ↦ ∑ b : K, if b.1 ⊆ a.1 then c b else 0
  have hzeta : zetaTransform K E (fun a x ↦ v a x + c a) =
      fun a x ↦ zetaTransform K E v a x + C a := by
    ext a x
    rw [zetaTransform_apply, zetaTransform_apply]
    simp only [C, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hba : b.1 ⊆ a.1 <;> simp [hba]
  rw [hzeta, gibbsMap_add_regionConst]

/-- Adding region-dependent constants `c \in \mathbb{R}^K` preserves membership in the
consistent manifold `\mathrm{Fix}^\beta`. -/
theorem add_regionConst_mem_consistentManifold_iff (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (v : C0 K E) (c : K → ℝ) :
    (fun a x ↦ v a x + c a) ∈ consistentManifold K E β ↔ v ∈ consistentManifold K E β := by
  simp only [mem_consistentManifold_iff, gibbsMap_zeta_add_regionConst]

end BeliefsAndManifold

section FluxFunctionals

variable {Ω : Type*}

/-- A flux functional `\Phi : C_0 \to C_1` is projectively faithful at inverse temperature
`\beta` if `\delta\Phi(v) = 0 \iff v \in \mathrm{Fix}^\beta`. -/
def IsProjectivelyFaithful (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (β : ℝ) (Φ : C0 K E → C1 K E) : Prop :=
  ∀ v : C0 K E, boundary K E (Φ v) = 0 ↔ v ∈ consistentManifold K E β

theorem isProjectivelyFaithful_def (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (Φ : C0 K E → C1 K E) :
    IsProjectivelyFaithful K E β Φ ↔
      ∀ v : C0 K E, boundary K E (Φ v) = 0 ↔ v ∈ consistentManifold K E β := Iff.rfl

/-- A flux functional `\Phi : C_0 \to C_1` is projectively consistent at inverse temperature
`\beta` if `\delta\Phi(v) = 0` for every `v \in \mathrm{Fix}^\beta`. -/
def IsProjectivelyConsistent (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (β : ℝ) (Φ : C0 K E → C1 K E) : Prop :=
  ∀ v ∈ consistentManifold K E β, boundary K E (Φ v) = 0

theorem isProjectivelyConsistent_def (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (Φ : C0 K E → C1 K E) :
    IsProjectivelyConsistent K E β Φ ↔
      ∀ v ∈ consistentManifold K E β, boundary K E (Φ v) = 0 := Iff.rfl

/-- Every projectively faithful flux functional is projectively consistent. -/
theorem IsProjectivelyFaithful.isProjectivelyConsistent {K : Finset (Finset Ω)} {E : Ω → Type*}
    [∀ i, Fintype (E i)] {β : ℝ} {Φ : C0 K E → C1 K E}
    (hΦ : IsProjectivelyFaithful K E β Φ) : IsProjectivelyConsistent K E β Φ :=
  fun v hv ↦ (hΦ v).mpr hv

/-- Standard generalized belief propagation (GBP) flux functional `\Phi : C_0 \to C_1`,
given by `\Phi(v)_{a \to b}(x_b) = -\ln \sum_{x_{a|b} = x_b} e^{V_b(x_b) - V_a(x_a)}`
where `V = \zeta v`. -/
noncomputable def gbpFlux (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (v : C0 K E) : C1 K E :=
  fun e x_b ↦
    let : DecidableEq Ω := Classical.decEq Ω
    let : ∀ i, DecidableEq (E i) := fun i ↦ Classical.decEq (E i)
    let V := zetaTransform K E v
    (-Real.log (∑ x_a : RegionState E e.1.1.1,
      if restrictState e.2.le x_a = x_b then Real.exp (V e.1.2 x_b - V e.1.1 x_a) else 0))

@[simp, grind =]
theorem gbpFlux_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (v : C0 K E) (e : RegionEdge K)
    (x_b : RegionState E e.1.2.1) :
    gbpFlux K E v e x_b =
      -Real.log (∑ x_a : RegionState E e.1.1.1,
        if restrictState e.2.le x_a = x_b then
          Real.exp (zetaTransform K E v e.1.2 x_b - zetaTransform K E v e.1.1 x_a)
        else 0) := by
  rw [gbpFlux]
  congr 2
  exact (sum_fintype_congr _).trans (Finset.sum_congr rfl fun _ _ ↦ ite_dec_congr _ _ _ _)

/-- The partial partition sum inside `gbpFlux` is strictly positive whenever all fiber state
spaces are nonempty, ensuring `Real.log` is evaluated strictly within its domain `(0, \infty)`. -/
theorem gbpFlux_sum_pos [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] [∀ i, Nonempty (E i)]
    (v : C0 K E) (e : RegionEdge K) (x_b : RegionState E e.1.2.1) :
    0 < ∑ x_a : RegionState E e.1.1.1,
      if restrictState e.2.le x_a = x_b then
        Real.exp (zetaTransform K E v e.1.2 x_b - zetaTransform K E v e.1.1 x_a)
      else 0 := by
  obtain ⟨x_a, hxa⟩ := restrictState_surjective (E := E) e.2.le x_b
  refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨x_a, Finset.mem_univ x_a, ?_⟩
  · split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · rw [ite_eq_left hxa]
    exact Real.exp_pos _

end FluxFunctionals

section LocalThermodynamics

variable {Ω : Type*}

/-- Local Shannon entropy `S_a(p_a) = -\sum_{x_a \in E_a} p_a(x_a) \ln p_a(x_a)`. -/
noncomputable def localEntropy (E : Ω → Type*) [∀ i, Fintype (E i)] {a : Finset Ω}
    (p_a : RegionState E a → ℝ) : ℝ :=
  let : DecidableEq Ω := Classical.decEq Ω
  (-∑ x : RegionState E a, p_a x * Real.log (p_a x))

@[simp, grind =]
theorem localEntropy_apply [DecidableEq Ω] (E : Ω → Type*) [∀ i, Fintype (E i)]
    {a : Finset Ω} (p_a : RegionState E a → ℝ) :
    localEntropy E p_a = -∑ x : RegionState E a, p_a x * Real.log (p_a x) :=
  congr_arg Neg.neg (sum_fintype_congr fun x ↦ p_a x * Real.log (p_a x))

/-- Local variational free energy `\mathcal{F}^\beta_a(p_a, H_a) =
\mathbb{E}_{p_a}[H_a] - \frac{1}{\beta} S_a(p_a)`. -/
noncomputable def localVarFreeEnergy (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ)
    {a : Finset Ω} (p_a H_a : RegionState E a → ℝ) : ℝ :=
  let : DecidableEq Ω := Classical.decEq Ω
  (∑ x : RegionState E a, p_a x * H_a x) - (1 / β) * localEntropy E p_a

@[simp, grind =]
theorem localVarFreeEnergy_apply [DecidableEq Ω] (E : Ω → Type*) [∀ i, Fintype (E i)]
    (β : ℝ) {a : Finset Ω} (p_a H_a : RegionState E a → ℝ) :
    localVarFreeEnergy E β p_a H_a =
      (∑ x : RegionState E a, p_a x * H_a x) - (1 / β) * localEntropy E p_a :=
  congr_arg (fun s ↦ s - (1 / β) * localEntropy E p_a)
    (sum_fintype_congr fun x ↦ p_a x * H_a x)

/-- Local Helmholtz free energy
`F^\beta_a(H_a) = -\frac{1}{\beta} \ln Z_a(\beta, H_a)`. -/
noncomputable def localFreeEnergy (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ)
    {a : Finset Ω} (H_a : RegionState E a → ℝ) : ℝ :=
  -(1 / β) * Real.log (localPartitionFn E β H_a)

theorem localFreeEnergy_def (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ)
    {a : Finset Ω} (H_a : RegionState E a → ℝ) :
    localFreeEnergy E β H_a = -(1 / β) * Real.log (localPartitionFn E β H_a) := rfl

/-- Shifting a local energy `H_a` by a constant `c` shifts `F^\beta_a(H_a)` by `c` when
`\beta \neq 0`. -/
theorem localFreeEnergy_add_const (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    {β : ℝ} (hβ : β ≠ 0) {a : Finset Ω} (H_a : RegionState E a → ℝ) (c : ℝ) :
    localFreeEnergy E β (fun x ↦ H_a x + c) = localFreeEnergy E β H_a + c := by
  classical
  have hZ : (∑ x : RegionState E a, Real.exp (-β * H_a x)) ≠ 0 := by
    simpa only [← localPartitionFn_apply] using (localPartitionFn_pos E β H_a).ne'
  simp only [localFreeEnergy, localPartitionFn_apply, mul_add, Real.exp_add, ← Finset.sum_mul]
  rw [Real.log_mul hZ (Real.exp_ne_zero _), Real.log_exp]
  field_simp [hβ]
  ring

/-- Logarithm of a local Gibbs density:
`\ln \rho^\beta_a(H_a)(x_a) = -\beta H_a(x_a) - \ln Z_a(\beta, H_a)`. -/
theorem log_localGibbsState (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (β : ℝ) {a : Finset Ω} (H_a : RegionState E a → ℝ) (x : RegionState E a) :
    Real.log (localGibbsState E β H_a x) = -β * H_a x - Real.log (localPartitionFn E β H_a) := by
  rw [localGibbsState, Real.log_div (Real.exp_ne_zero _) (localPartitionFn_pos E β H_a).ne',
    Real.log_exp]

/-- Logarithm of a local Gibbs density in terms of local free energy when `\beta \neq 0`:
`\ln \rho^\beta_a(H_a)(x_a) = -\beta (H_a(x_a) - F^\beta_a(H_a))`. -/
theorem log_localGibbsState_eq_neg_mul (E : Ω → Type*) [∀ i, Fintype (E i)]
    [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0) {a : Finset Ω}
    (H_a : RegionState E a → ℝ) (x : RegionState E a) :
    Real.log (localGibbsState E β H_a x) = -β * (H_a x - localFreeEnergy E β H_a) := by
  rw [log_localGibbsState, localFreeEnergy]
  field_simp [hβ]
  ring

private lemma gibbs_kl_term_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log p - p * Real.log q := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [zero_sub, zero_mul, sub_zero, Left.neg_nonpos_iff]
    exact hq.le
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    rw [Real.log_div hq.ne' hp_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    have heq1 : p * (Real.log q - Real.log p) = -(p * Real.log p - p * Real.log q) := by ring
    have heq2 : p * (q / p - 1) = -(p - q) := by
      field_simp [hp_pos.ne']
      ring
    linarith

private lemma eq_of_gibbs_kl_term_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (heq : p - q = p * Real.log p - p * Real.log q) : p = q := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [zero_sub, zero_mul, sub_zero] at heq
    linarith
  · have hmul : p * Real.log (q / p) = p * (q / p - 1) := by
      rw [Real.log_div hq.ne' hp_pos.ne']
      have hqp : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
      linarith
    have hdiv : Real.log (q / p) = q / p - 1 := mul_left_cancel₀ hp_pos.ne' hmul
    have hlog0 : Real.log (q / p) = 0 := by
      by_contra hne
      have hlt := Real.add_one_lt_exp hne
      rw [Real.exp_log (div_pos hq hp_pos)] at hlt
      linarith
    have h1 : q / p = 1 := by
      calc q / p = Real.exp (Real.log (q / p)) := (Real.exp_log (div_pos hq hp_pos)).symm
        _ = 1 := by rw [hlog0, Real.exp_zero]
    exact ((div_eq_one_iff_eq hp_pos.ne').mp h1).symm

private lemma localVarFreeEnergy_sub_localFreeEnergy_eq [DecidableEq Ω] (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0) {a : Finset Ω}
    {p_a : RegionState E a → ℝ} (hp_sum : (∑ x, p_a x) = 1) (H_a : RegionState E a → ℝ) :
    β * (localVarFreeEnergy E β p_a H_a - localFreeEnergy E β H_a) =
      ∑ x : RegionState E a,
        (p_a x * Real.log (p_a x) - p_a x * Real.log (localGibbsState E β H_a x)) := by
  simp only [localVarFreeEnergy_apply, localEntropy_apply, localFreeEnergy, log_localGibbsState,
    localPartitionFn_apply]
  have h1 :
      (∑ x : RegionState E a,
        (p_a x * Real.log (p_a x) -
          p_a x * (-β * H_a x - Real.log (∑ y : RegionState E a, Real.exp (-β * H_a y))))) =
      (∑ x, p_a x * Real.log (p_a x)) + β * (∑ x, p_a x * H_a x) +
        (∑ x, p_a x) * Real.log (∑ y : RegionState E a, Real.exp (-β * H_a y)) := by
    calc (∑ x : RegionState E a,
          (p_a x * Real.log (p_a x) -
            p_a x * (-β * H_a x - Real.log (∑ y : RegionState E a, Real.exp (-β * H_a y)))))
        = ∑ x : RegionState E a,
            (p_a x * Real.log (p_a x) + β * (p_a x * H_a x) +
              p_a x * Real.log (∑ y : RegionState E a, Real.exp (-β * H_a y))) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (∑ x, p_a x * Real.log (p_a x)) + β * (∑ x, p_a x * H_a x) +
            (∑ x, p_a x) * Real.log (∑ y : RegionState E a, Real.exp (-β * H_a y)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [h1, hp_sum, one_mul]
  field_simp [hβ]
  ring

/-- Local Gibbs variational principle (Legendre transform): for `\beta > 0` and any normalized
nonnegative density `p_a`, `F^\beta_a(H_a) \le \mathcal{F}^\beta_a(p_a, H_a)`. -/
theorem localFreeEnergy_le_localVarFreeEnergy [DecidableEq Ω] (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : 0 < β) {a : Finset Ω}
    {p_a : RegionState E a → ℝ} (hp_nonneg : ∀ x, 0 ≤ p_a x) (hp_sum : (∑ x, p_a x) = 1)
    (H_a : RegionState E a → ℝ) :
    localFreeEnergy E β H_a ≤ localVarFreeEnergy E β p_a H_a := by
  have hkl : 0 ≤ ∑ x : RegionState E a,
      (p_a x * Real.log (p_a x) - p_a x * Real.log (localGibbsState E β H_a x)) := by
    have h0 : (∑ x : RegionState E a, (p_a x - localGibbsState E β H_a x)) = 0 := by
      rw [Finset.sum_sub_distrib, hp_sum, sum_localGibbsState_eq_one, sub_self]
    rw [← h0]
    exact Finset.sum_le_sum fun x _ ↦
      gibbs_kl_term_nonneg (hp_nonneg x) (localGibbsState_pos E β H_a x)
  rw [← localVarFreeEnergy_sub_localFreeEnergy_eq E hβ.ne' hp_sum H_a] at hkl
  linarith [(mul_nonneg_iff_of_pos_left hβ).mp hkl]

/-- The local Gibbs state achieves equality in the local variational free energy principle:
`\mathcal{F}^\beta_a(\rho^\beta_a(H_a), H_a) = F^\beta_a(H_a)`. -/
theorem localVarFreeEnergy_localGibbsState (E : Ω → Type*) [∀ i, Fintype (E i)]
    [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0) {a : Finset Ω} (H_a : RegionState E a → ℝ) :
    localVarFreeEnergy E β (localGibbsState E β H_a) H_a = localFreeEnergy E β H_a := by
  classical
  have h := localVarFreeEnergy_sub_localFreeEnergy_eq E hβ
    (sum_localGibbsState_eq_one E β H_a) H_a
  simp only [sub_self, Finset.sum_const_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hβ)

/-- Uniqueness of the Gibbs minimizer: if `\mathcal{F}^\beta_a(p_a, H_a) = F^\beta_a(H_a)`
for `\beta > 0`, then `p_a = \rho^\beta_a(H_a)`. -/
theorem eq_localGibbsState_of_localVarFreeEnergy_eq [DecidableEq Ω] (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : 0 < β) {a : Finset Ω}
    {p_a : RegionState E a → ℝ} (hp_nonneg : ∀ x, 0 ≤ p_a x) (hp_sum : (∑ x, p_a x) = 1)
    {H_a : RegionState E a → ℝ}
    (heq : localVarFreeEnergy E β p_a H_a = localFreeEnergy E β H_a) :
    p_a = localGibbsState E β H_a := by
  have hkl : (∑ x : RegionState E a,
      ((p_a x * Real.log (p_a x) - p_a x * Real.log (localGibbsState E β H_a x)) -
        (p_a x - localGibbsState E β H_a x))) = 0 := by
    rw [Finset.sum_sub_distrib, ← localVarFreeEnergy_sub_localFreeEnergy_eq E hβ.ne' hp_sum H_a,
      heq, sub_self, mul_zero, Finset.sum_sub_distrib, hp_sum, sum_localGibbsState_eq_one,
      sub_self, sub_zero]
  have hterm : ∀ x ∈ (Finset.univ : Finset (RegionState E a)),
      (p_a x * Real.log (p_a x) - p_a x * Real.log (localGibbsState E β H_a x)) -
        (p_a x - localGibbsState E β H_a x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      sub_nonneg.mpr (gibbs_kl_term_nonneg (hp_nonneg x) (localGibbsState_pos E β H_a x))).mp hkl
  ext x
  exact eq_of_gibbs_kl_term_eq (hp_nonneg x) (localGibbsState_pos E β H_a x)
    (sub_eq_zero.mp (hterm x (Finset.mem_univ x))).symm

end LocalThermodynamics

section BetheKikuchiVariational

variable {Ω : Type*}

/-- Bethe–Kikuchi variational free energy
`\check{\mathcal{F}}^\beta(p, H) = \sum_{a \in K} c_a \mathcal{F}^\beta_a(p_a, H_a)`. -/
noncomputable def bkVarFreeEnergy [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (p : C0Dual K E) (H : C0 K E) : ℝ :=
  ∑ a : K, (betheKikuchiCoeff K a : ℝ) * localVarFreeEnergy E β (p a) (H a)

/-- Bethe–Kikuchi mean energy
`\check{U}(p, H) = \sum_{a \in K} c_a \mathbb{E}_{p_a}[H_a]`. -/
noncomputable def bkMeanEnergy [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) (H : C0 K E) : ℝ :=
  ∑ a : K, (betheKikuchiCoeff K a : ℝ) * ∑ x : RegionState E a.1, p a x * H a x

theorem bkMeanEnergy_eq_pairing0 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) (H : C0 K E) :
    bkMeanEnergy K E p H = pairing0 K E p (betheKikuchiMul K E H) := by
  simp only [bkMeanEnergy, pairing0_apply, betheKikuchiMul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- For consistent local densities `p \in \Ker(d)`, the Bethe–Kikuchi mean energy of
`H = \zeta h` is exact: `\check{U}(p, \zeta h) = \langle p, h \rangle`. -/
theorem bkMeanEnergy_zeta_eq_pairing0 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] {p : C0Dual K E} (hp : p ∈ consistentDensities K E) (h : C0 K E) :
    bkMeanEnergy K E p (zetaTransform K E h) = pairing0 K E p h := by
  rw [bkMeanEnergy_eq_pairing0, pairing0_betheKikuchiMul_zeta_eq K E hp h]

/-- Bethe–Kikuchi entropy `\check{S}(p) = \sum_{a \in K} c_a S_a(p_a)`. -/
noncomputable def bkEntropy [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) : ℝ :=
  ∑ a : K, (betheKikuchiCoeff K a : ℝ) * localEntropy E (p a)

theorem bkVarFreeEnergy_eq [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (p : C0Dual K E) (H : C0 K E) :
    bkVarFreeEnergy K E β p H = bkMeanEnergy K E p H - (1 / β) * bkEntropy K E p := by
  simp only [bkVarFreeEnergy, bkMeanEnergy, bkEntropy, localVarFreeEnergy_apply, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Bethe–Kikuchi Helmholtz free energy
`\check{F}^\beta(V) = \sum_{a \in K} c_a F^\beta_a(V_a)`. -/
noncomputable def bkFreeEnergy [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (V : C0 K E) : ℝ :=
  ∑ a : K, (betheKikuchiCoeff K a : ℝ) * localFreeEnergy E β (V a)

private noncomputable def coordCLM (K : Finset (Finset Ω)) (E : Ω → Type*)
    (a : K) (x : RegionState E a.1) : C0 K E →L[ℝ] ℝ where
  toFun q := q a x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply x).comp (continuous_apply a)

private lemma continuous_pairing0_left (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (w : C0 K E) : Continuous ((pairing0 K E).flip w) := by
  classical
  change Continuous fun p : C0Dual K E ↦ pairing0 K E p w
  simp only [pairing0_apply]
  suffices h : ∀ s : Finset K,
      Continuous fun p : C0Dual K E ↦ ∑ a ∈ s, ∑ x : RegionState E a.1, p a x * w a x from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine Continuous.add ?_ ih
    suffices h2 : ∀ t : Finset (RegionState E a.1),
        Continuous fun p : C0Dual K E ↦ ∑ x ∈ t, p a x * w a x from
      h2 Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert x t hx ih2 =>
      simp only [Finset.sum_insert hx]
      have hcoord : Continuous fun p : C0Dual K E ↦ p a x :=
        (continuous_apply (ι := RegionState E a.1) x).comp
          (continuous_apply (ι := K) a)
      exact (hcoord.mul continuous_const).add ih2

/-- Fréchet derivative of `bkEntropy` at `p \in C_0^*`. -/
noncomputable def bkEntropyDeriv [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) : C0Dual K E →L[ℝ] ℝ where
  toLinearMap := (pairing0 K E).flip (betheKikuchiMul K E (fun a x ↦ -Real.log (p a x) - 1))
  cont := by exact continuous_pairing0_left K E _

@[simp, grind =]
theorem bkEntropyDeriv_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p q : C0Dual K E) :
    bkEntropyDeriv K E p q =
      pairing0 K E q (betheKikuchiMul K E (fun a x ↦ -Real.log (p a x) - 1)) := rfl

/-- `bkEntropy` is Fréchet differentiable at every positive belief `p \in \Delta_0` with
derivative `bkEntropyDeriv K E p`. -/
theorem hasFDerivAt_bkEntropy [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] {p : C0Dual K E} (hp : p ∈ positiveBeliefs K E) :
    HasFDerivAt (bkEntropy K E) (bkEntropyDeriv K E p) p := by
  have hpos := (mem_positiveBeliefs_iff K E p).mp hp
  have hterm : ∀ a : K, HasFDerivAt (fun r : C0Dual K E ↦ localEntropy E (r a))
      (-∑ x : RegionState E a.1,
        (p a x • ((p a x)⁻¹ • coordCLM K E a x) + Real.log (p a x) • coordCLM K E a x)) p := by
    intro a
    simp only [localEntropy_apply]
    refine HasFDerivAt.fun_neg (HasFDerivAt.fun_sum fun x _ ↦ ?_)
    have hp_ne : p a x ≠ 0 := ((hpos a).1 x).ne'
    have hc : HasFDerivAt (fun r : C0Dual K E ↦ r a x) (coordCLM K E a x) p :=
      (coordCLM K E a x).hasFDerivAt
    exact hc.fun_mul (hc.log hp_ne)
  have hsum : HasFDerivAt (bkEntropy K E)
      (∑ a : K, (betheKikuchiCoeff K a : ℝ) •
        (-∑ x : RegionState E a.1,
          (p a x • ((p a x)⁻¹ • coordCLM K E a x) + Real.log (p a x) • coordCLM K E a x))) p :=
    HasFDerivAt.fun_sum fun a _ ↦ (hterm a).const_mul (betheKikuchiCoeff K a : ℝ)
  have heq : (∑ a : K, (betheKikuchiCoeff K a : ℝ) •
      (-∑ x : RegionState E a.1,
        (p a x • ((p a x)⁻¹ • coordCLM K E a x) + Real.log (p a x) • coordCLM K E a x))) =
      bkEntropyDeriv K E p := by
    ext q
    simp only [sum_apply, smul_apply, neg_apply, add_apply, smul_eq_mul,
      coordCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      bkEntropyDeriv_apply, pairing0_apply, betheKikuchiMul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hp_ne : p a x ≠ 0 := ((hpos a).1 x).ne'
    field_simp [hp_ne]
    ring
  rwa [heq] at hsum

/-- Fréchet derivative of `r ↦ bkVarFreeEnergy K E β r H` at `p \in C_0^*`. -/
noncomputable def bkVarFreeEnergyDeriv [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (p : C0Dual K E) (H : C0 K E) : C0Dual K E →L[ℝ] ℝ where
  toLinearMap :=
    (pairing0 K E).flip
      (betheKikuchiMul K E (fun a x ↦ H a x + (1 / β) * Real.log (p a x) + 1 / β))
  cont := by exact continuous_pairing0_left K E _

@[simp, grind =]
theorem bkVarFreeEnergyDeriv_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (p : C0Dual K E) (H : C0 K E) (q : C0Dual K E) :
    bkVarFreeEnergyDeriv K E β p H q =
      pairing0 K E q
        (betheKikuchiMul K E (fun a x ↦ H a x + (1 / β) * Real.log (p a x) + 1 / β)) := rfl

/-- `r ↦ bkVarFreeEnergy K E β r H` is Fréchet differentiable at every positive belief
`p \in \Delta_0`, with derivative `bkVarFreeEnergyDeriv K E β p H`. -/
theorem hasFDerivAt_bkVarFreeEnergy [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) {p : C0Dual K E} (hp : p ∈ positiveBeliefs K E)
    (H : C0 K E) :
    HasFDerivAt (fun r ↦ bkVarFreeEnergy K E β r H) (bkVarFreeEnergyDeriv K E β p H) p := by
  let meanCLM : C0Dual K E →L[ℝ] ℝ :=
    { toLinearMap := (pairing0 K E).flip (betheKikuchiMul K E H)
      cont := by exact continuous_pairing0_left K E _ }
  have hmean : HasFDerivAt (fun r ↦ bkMeanEnergy K E r H) meanCLM p := by
    have hfun : (fun r ↦ bkMeanEnergy K E r H) = meanCLM := by
      ext r
      exact bkMeanEnergy_eq_pairing0 K E r H
    rw [hfun]
    exact meanCLM.hasFDerivAt
  have hent := (hasFDerivAt_bkEntropy K E hp).const_mul (1 / β)
  have hsub := hmean.fun_sub hent
  have hfun : (fun r ↦ bkMeanEnergy K E r H - (1 / β) * bkEntropy K E r) =
      (fun r ↦ bkVarFreeEnergy K E β r H) := by
    ext r
    exact (bkVarFreeEnergy_eq K E β r H).symm
  rw [hfun] at hsub
  have heq : meanCLM - (1 / β) • bkEntropyDeriv K E p = bkVarFreeEnergyDeriv K E β p H := by
    ext q
    simp only [sub_apply, smul_apply, smul_eq_mul,
      bkVarFreeEnergyDeriv_apply, bkEntropyDeriv_apply]
    change pairing0 K E q (betheKikuchiMul K E H) -
      (1 / β) * pairing0 K E q (betheKikuchiMul K E (fun a x ↦ -Real.log (p a x) - 1)) = _
    simp only [pairing0_apply, betheKikuchiMul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rwa [heq] at hsub

/-- Fréchet derivative of `bkFreeEnergy K E β` at `V \in C_0`. -/
noncomputable def bkFreeEnergyDeriv [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (V : C0 K E) : C0 K E →L[ℝ] ℝ where
  toLinearMap := (pairing0 K E).flip (betheKikuchiMul K E (gibbsMap K E β V))
  cont := by exact continuous_pairing0_left K E _

@[simp, grind =]
theorem bkFreeEnergyDeriv_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (V W : C0 K E) :
    bkFreeEnergyDeriv K E β V W =
      pairing0 K E (betheKikuchiMul K E (gibbsMap K E β V)) W := by
  change pairing0 K E W (betheKikuchiMul K E (gibbsMap K E β V)) = _
  simp only [pairing0_apply]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- `bkFreeEnergy K E β` is Fréchet differentiable everywhere on `C_0` when `\beta \neq 0` and
all fiber state spaces are nonempty, with derivative `bkFreeEnergyDeriv K E β V`. -/
theorem hasFDerivAt_bkFreeEnergy [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0) (V : C0 K E) :
    HasFDerivAt (bkFreeEnergy K E β) (bkFreeEnergyDeriv K E β V) V := by
  have hlocal : ∀ a : K, HasFDerivAt (fun W : C0 K E ↦ localFreeEnergy E β (W a))
      (-(1 / β) • ((localPartitionFn E β (V a))⁻¹ •
        ∑ x : RegionState E a.1, Real.exp (-β * V a x) • ((-β) • coordCLM K E a x))) V := by
    intro a
    have hexp : ∀ x : RegionState E a.1,
        HasFDerivAt (fun W : C0 K E ↦ Real.exp (-β * W a x))
          (Real.exp (-β * V a x) • ((-β) • coordCLM K E a x)) V := fun x ↦
      ((coordCLM K E a x).hasFDerivAt.const_mul (-β)).exp
    have hZ : HasFDerivAt (fun W : C0 K E ↦ localPartitionFn E β (W a))
        (∑ x : RegionState E a.1, Real.exp (-β * V a x) • ((-β) • coordCLM K E a x)) V := by
      have hfun : (fun W : C0 K E ↦ localPartitionFn E β (W a)) =
          fun W : C0 K E ↦ ∑ x : RegionState E a.1, Real.exp (-β * W a x) := by
        ext W
        exact localPartitionFn_apply E β (W a)
      rw [hfun]
      exact HasFDerivAt.fun_sum fun x _ ↦ hexp x
    exact (hZ.log (localPartitionFn_pos E β (V a)).ne').const_mul (-(1 / β))
  have hsum : HasFDerivAt (bkFreeEnergy K E β)
      (∑ a : K, (betheKikuchiCoeff K a : ℝ) •
        (-(1 / β) • ((localPartitionFn E β (V a))⁻¹ •
          ∑ x : RegionState E a.1, Real.exp (-β * V a x) • ((-β) • coordCLM K E a x)))) V :=
    HasFDerivAt.fun_sum fun a _ ↦ (hlocal a).const_mul (betheKikuchiCoeff K a : ℝ)
  have heq : (∑ a : K, (betheKikuchiCoeff K a : ℝ) •
      (-(1 / β) • ((localPartitionFn E β (V a))⁻¹ •
        ∑ x : RegionState E a.1, Real.exp (-β * V a x) • ((-β) • coordCLM K E a x)))) =
      bkFreeEnergyDeriv K E β V := by
    ext W
    simp only [sum_apply, smul_apply, smul_eq_mul, coordCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, bkFreeEnergyDeriv_apply, pairing0_apply,
      betheKikuchiMul_apply, gibbsMap_apply, localGibbsState]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    field_simp [hβ]
  rwa [heq] at hsum

private lemma fderiv_eq_zero_of_isLocalExtrOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {s : Set E} {x y : E}
    (hextr : IsLocalExtrOn f s x) (hf : HasFDerivAt f f' x)
    (hy : ∀ᶠ t : ℝ in nhds 0, x + t • y ∈ s) :
    fderiv ℝ f x y = 0 := by
  rw [hf.fderiv]
  have hpos : y ∈ posTangentConeAt s x :=
    mem_posTangentConeAt_of_frequently_mem (hy.filter_mono nhdsWithin_le_nhds).frequently
  have hneg : -y ∈ posTangentConeAt s x := by
    refine mem_posTangentConeAt_of_frequently_mem ?_
    have hneg0 : Filter.Tendsto Neg.neg (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    have h1 : ∀ᶠ t : ℝ in nhds (0 : ℝ), x + (-t) • y ∈ s := hneg0 hy
    exact ((h1.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ by
      simpa [neg_smul] using ht).frequently
  rcases hextr with (hmin : IsLocalMinOn f s x) | (hmax : IsLocalMaxOn f s x)
  · exact IsLocalMinOn.hasFDerivWithinAt_eq_zero hmin hf.hasFDerivWithinAt hpos hneg
  · exact IsLocalMaxOn.hasFDerivWithinAt_eq_zero hmax hf.hasFDerivWithinAt hpos hneg

/-- Tangent subspace to the consistent belief polytope `\Gamma_0`:
`T\Gamma_0 = \{ q \in C_0^* \mid \forall a \in K,\, \sum_{x_a} q_a(x_a) = 0 \text{ and }
dq = 0 \}`. -/
noncomputable def tangentConsistentBeliefs (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] : Submodule ℝ (C0Dual K E) where
  carrier :=
    { q | (∀ a : K,
      let : DecidableEq Ω := Classical.decEq Ω
      ∑ x, q a x = 0) ∧ coboundary K E q = 0 }
  zero_mem' := ⟨fun _ ↦ Finset.sum_const_zero, map_zero _⟩
  add_mem' {q₁ q₂} h₁ h₂ := by
    classical
    refine ⟨fun a ↦ ?_, by rw [map_add, h₁.2, h₂.2, add_zero]⟩
    have ha1 : (∑ x : RegionState E a.1, q₁ a x) = 0 := (sum_fintype_congr _).trans (h₁.1 a)
    have ha2 : (∑ x : RegionState E a.1, q₂ a x) = 0 := (sum_fintype_congr _).trans (h₂.1 a)
    have hsum : (∑ x : RegionState E a.1, (q₁ + q₂) a x) = 0 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, ha1, ha2, add_zero]
    exact (sum_fintype_congr _).trans hsum
  smul_mem' r {q} h := by
    classical
    refine ⟨fun a ↦ ?_, by rw [map_smul, h.2, smul_zero]⟩
    have ha : (∑ x : RegionState E a.1, q a x) = 0 := (sum_fintype_congr _).trans (h.1 a)
    have hsum : (∑ x : RegionState E a.1, (r • q) a x) = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha, mul_zero]
    exact (sum_fintype_congr _).trans hsum

@[simp, grind =]
theorem mem_tangentConsistentBeliefs_iff [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (q : C0Dual K E) :
    q ∈ tangentConsistentBeliefs K E ↔
      (∀ a : K, ∑ x, q a x = 0) ∧ coboundary K E q = 0 := by
  change ((∀ a : K, let : DecidableEq Ω := Classical.decEq Ω; ∑ x, q a x = 0) ∧
    coboundary K E q = 0) ↔ _
  exact and_congr_left fun _ ↦ forall_congr' fun a ↦ by rw [sum_fintype_congr]

/-- Criticality predicate for the Bethe–Kikuchi variational free energy: `p \in \Gamma_0` is
critical for `r \mapsto \check{\mathcal{F}}^\beta(r, \zeta h)` along `T\Gamma_0`. -/
noncomputable def IsCriticalVarFreeEnergy [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ) (h : C0 K E) (p : C0Dual K E) : Prop :=
  p ∈ consistentBeliefs K E ∧
    ∀ q ∈ tangentConsistentBeliefs K E,
      fderiv ℝ (fun r ↦ bkVarFreeEnergy K E β r (zetaTransform K E h)) p q = 0

/-- Variational characterization of criticality for `bkVarFreeEnergy`:
for `p \in \Gamma_0`, `\beta \in \mathbb{R}`, and `V_a = -\frac{1}{\beta} \ln p_a`, `p` is
critical if and only if `\langle q, h - \mu V \rangle = 0` for all `q \in T\Gamma_0`. -/
theorem isCriticalVarFreeEnergy_iff_pairing0 [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ) (h : C0 K E)
    {p : C0Dual K E} (hp : p ∈ consistentBeliefs K E) {V : C0 K E}
    (hV : ∀ a x, V a x = -(1 / β) * Real.log (p a x)) :
    IsCriticalVarFreeEnergy K E β h p ↔
      ∀ q ∈ tangentConsistentBeliefs K E, pairing0 K E q (h - moebiusTransform K E V) = 0 := by
  rw [IsCriticalVarFreeEnergy, and_iff_right hp]
  refine forall₂_congr fun q hq ↦ ?_
  rw [mem_tangentConsistentBeliefs_iff] at hq
  have hderiv := hasFDerivAt_bkVarFreeEnergy K E β hp.1 (zetaTransform K E h)
  rw [hderiv.fderiv, bkVarFreeEnergyDeriv_apply]
  have harg : (fun a x ↦ zetaTransform K E h a x + (1 / β) * Real.log (p a x) + 1 / β) =
      fun a x ↦ zetaTransform K E (h - moebiusTransform K E V) a x + 1 / β := by
    ext a x
    simp only [map_sub, zetaTransform_moebiusTransform, Pi.sub_apply, hV a x]
    ring
  rw [harg]
  have hsplit :
      pairing0 K E q (betheKikuchiMul K E
        (fun a x ↦ zetaTransform K E (h - moebiusTransform K E V) a x + 1 / β)) =
      pairing0 K E q
        (betheKikuchiMul K E (zetaTransform K E (h - moebiusTransform K E V))) +
        pairing0 K E q (betheKikuchiMul K E (fun _ _ ↦ 1 / β)) := by
    simp only [pairing0_apply, betheKikuchiMul_apply, mul_add, Finset.sum_add_distrib]
  have hconst : pairing0 K E q (betheKikuchiMul K E (fun _ _ ↦ 1 / β)) = 0 := by
    simp only [pairing0_apply, betheKikuchiMul_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.sum_mul, hq.1 a, zero_mul]
  rw [hsplit, hconst, add_zero,
    pairing0_betheKikuchiMul_zeta_eq K E ((mem_consistentDensities_iff K E q).mpr hq.2)]

/-- Every local extremum of `r \mapsto \check{\mathcal{F}}^\beta(r, \zeta h)` on `\Gamma_0`
satisfies `IsCriticalVarFreeEnergy`. -/
theorem IsLocalExtrOn.isCriticalVarFreeEnergy [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ) (h : C0 K E)
    {p : C0Dual K E} (hp : p ∈ consistentBeliefs K E)
    (hextr : IsLocalExtrOn (fun r ↦ bkVarFreeEnergy K E β r (zetaTransform K E h))
      (consistentBeliefs K E) p) :
    IsCriticalVarFreeEnergy K E β h p := by
  refine ⟨hp, fun q hq ↦ ?_⟩
  rw [mem_tangentConsistentBeliefs_iff] at hq
  rw [mem_consistentBeliefs_iff] at hp
  have hpos_ev : ∀ᶠ t : ℝ in nhds 0, ∀ (a : K) (x : RegionState E a.1), 0 < p a x + t * q a x := by
    refine Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun x ↦ ?_
    have hcont : Continuous fun t : ℝ ↦ p a x + t * q a x :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (isOpen_Ioi.preimage hcont).mem_nhds (by simpa using (hp.1 a).1 x)
  have ht : ∀ᶠ t : ℝ in nhds 0, p + t • q ∈ consistentBeliefs K E := by
    refine hpos_ev.mono fun t ht_pos ↦ (mem_consistentBeliefs_iff K E _).mpr ⟨fun a ↦ ?_, ?_⟩
    · refine ⟨fun x ↦ ht_pos a x, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, (hp.1 a).2, hq.1 a, mul_zero, add_zero]
    · rw [map_add, map_smul, hp.2, hq.2, smul_zero, add_zero]
  exact fderiv_eq_zero_of_isLocalExtrOn hextr
    (hasFDerivAt_bkVarFreeEnergy K E β ((mem_positiveBeliefs_iff K E p).mpr hp.1)
      (zetaTransform K E h)) ht

/-- Tangent subspace to the mean-energy-constrained consistent belief polytope
`\Gamma_0 \cap \{ p \mid \langle p, h \rangle = \mathcal{U} \}`:
`T\Gamma_0 \cap \Ker\langle \cdot, h \rangle`. -/
noncomputable def tangentConstrainedBeliefs (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (h : C0 K E) : Submodule ℝ (C0Dual K E) where
  carrier :=
    { q | (∀ a : K,
      let : DecidableEq Ω := Classical.decEq Ω
      ∑ x, q a x = 0) ∧ coboundary K E q = 0 ∧ pairing0 K E q h = 0 }
  zero_mem' := ⟨fun _ ↦ Finset.sum_const_zero, map_zero _, by simp⟩
  add_mem' {q₁ q₂} h₁ h₂ := by
    classical
    refine ⟨fun a ↦ ?_, by rw [map_add, h₁.2.1, h₂.2.1, add_zero],
      by rw [map_add, LinearMap.add_apply, h₁.2.2, h₂.2.2, add_zero]⟩
    have ha1 : (∑ x : RegionState E a.1, q₁ a x) = 0 := (sum_fintype_congr _).trans (h₁.1 a)
    have ha2 : (∑ x : RegionState E a.1, q₂ a x) = 0 := (sum_fintype_congr _).trans (h₂.1 a)
    have hsum : (∑ x : RegionState E a.1, (q₁ + q₂) a x) = 0 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, ha1, ha2, add_zero]
    exact (sum_fintype_congr _).trans hsum
  smul_mem' r {q} hq := by
    classical
    refine ⟨fun a ↦ ?_, by rw [map_smul, hq.2.1, smul_zero],
      by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hq.2.2, mul_zero]⟩
    have ha : (∑ x : RegionState E a.1, q a x) = 0 := (sum_fintype_congr _).trans (hq.1 a)
    have hsum : (∑ x : RegionState E a.1, (r • q) a x) = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha, mul_zero]
    exact (sum_fintype_congr _).trans hsum

@[simp, grind =]
theorem mem_tangentConstrainedBeliefs_iff [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (h : C0 K E) (q : C0Dual K E) :
    q ∈ tangentConstrainedBeliefs K E h ↔
      (∀ a : K, ∑ x, q a x = 0) ∧ coboundary K E q = 0 ∧ pairing0 K E q h = 0 := by
  change ((∀ a : K, let : DecidableEq Ω := Classical.decEq Ω; ∑ x, q a x = 0) ∧
    coboundary K E q = 0 ∧ pairing0 K E q h = 0) ↔ _
  exact and_congr_left fun _ ↦ forall_congr' fun a ↦ by rw [sum_fintype_congr]

/-- Criticality predicate for the constrained Bethe–Kikuchi entropy: `p \in \Gamma_0` satisfies
`\langle p, h \rangle = \mathcal{U}` and is critical for `\check{S}` along
`T\Gamma_0 \cap \Ker\langle \cdot, h \rangle`. -/
noncomputable def IsCriticalEntropy [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (h : C0 K E) (U : ℝ) (p : C0Dual K E) : Prop :=
  p ∈ consistentBeliefs K E ∧ pairing0 K E p h = U ∧
    ∀ q ∈ tangentConstrainedBeliefs K E h, fderiv ℝ (bkEntropy K E) p q = 0

/-- Variational characterization of criticality for `bkEntropy`:
for `p \in \Gamma_0` with `\langle p, h \rangle = \mathcal{U}` and `\bar{V}_a = -\ln p_a`,
`p` is critical if and only if `\langle q, \mu \bar{V} \rangle = 0` for all
`q \in T\Gamma_0 \cap \Ker\langle \cdot, h \rangle`. -/
theorem isCriticalEntropy_iff_pairing0 [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (h : C0 K E) (U : ℝ)
    {p : C0Dual K E} (hp : p ∈ consistentBeliefs K E) (hpU : pairing0 K E p h = U)
    {VBar : C0 K E} (hVBar : ∀ a x, VBar a x = -Real.log (p a x)) :
    IsCriticalEntropy K E h U p ↔
      ∀ q ∈ tangentConstrainedBeliefs K E h, pairing0 K E q (moebiusTransform K E VBar) = 0 := by
  rw [IsCriticalEntropy, and_iff_right hp, and_iff_right hpU]
  refine forall₂_congr fun q hq ↦ ?_
  rw [mem_tangentConstrainedBeliefs_iff] at hq
  rw [(hasFDerivAt_bkEntropy K E hp.1).fderiv, bkEntropyDeriv_apply]
  have harg : (fun a x ↦ -Real.log (p a x) - 1) =
      fun a x ↦ zetaTransform K E (moebiusTransform K E VBar) a x - 1 := by
    ext a x
    simp only [zetaTransform_moebiusTransform, hVBar a x]
  rw [harg]
  have hsplit :
      pairing0 K E q
        (betheKikuchiMul K E (fun a x ↦ zetaTransform K E (moebiusTransform K E VBar) a x - 1)) =
      pairing0 K E q (betheKikuchiMul K E (zetaTransform K E (moebiusTransform K E VBar))) -
        pairing0 K E q (betheKikuchiMul K E (fun _ _ ↦ 1)) := by
    simp only [pairing0_apply, betheKikuchiMul_apply, mul_sub, Finset.sum_sub_distrib]
  have hconst : pairing0 K E q (betheKikuchiMul K E (fun _ _ ↦ 1)) = 0 := by
    simp only [pairing0_apply, betheKikuchiMul_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.sum_mul, hq.1 a, zero_mul]
  rw [hsplit, hconst, sub_zero,
    pairing0_betheKikuchiMul_zeta_eq K E ((mem_consistentDensities_iff K E q).mpr hq.2.1)]

/-- Every local extremum of `\check{S}` on `\Gamma_0 \cap \{ r \mid \langle r, h \rangle =
\mathcal{U} \}` satisfies `IsCriticalEntropy`. -/
theorem IsLocalExtrOn.isCriticalEntropy [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (h : C0 K E) (U : ℝ)
    {p : C0Dual K E} (hp : p ∈ consistentBeliefs K E) (hpU : pairing0 K E p h = U)
    (hextr : IsLocalExtrOn (bkEntropy K E)
      (consistentBeliefs K E ∩ { r | pairing0 K E r h = U }) p) :
    IsCriticalEntropy K E h U p := by
  refine ⟨hp, hpU, fun q hq ↦ ?_⟩
  rw [mem_tangentConstrainedBeliefs_iff] at hq
  rw [mem_consistentBeliefs_iff] at hp
  have hpos_ev : ∀ᶠ t : ℝ in nhds 0, ∀ (a : K) (x : RegionState E a.1), 0 < p a x + t * q a x := by
    refine Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun x ↦ ?_
    have hcont : Continuous fun t : ℝ ↦ p a x + t * q a x :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (isOpen_Ioi.preimage hcont).mem_nhds (by simpa using (hp.1 a).1 x)
  have ht : ∀ᶠ t : ℝ in nhds 0,
      p + t • q ∈ consistentBeliefs K E ∩ { r | pairing0 K E r h = U } := by
    refine hpos_ev.mono fun t ht_pos ↦ ⟨(mem_consistentBeliefs_iff K E _).mpr ⟨fun a ↦ ?_, ?_⟩, ?_⟩
    · refine ⟨fun x ↦ ht_pos a x, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, (hp.1 a).2, hq.1 a, mul_zero, add_zero]
    · rw [map_add, map_smul, hp.2, hq.2.1, smul_zero, add_zero]
    · simp only [Set.mem_ofPred_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hpU, hq.2.2, mul_zero, add_zero]
  exact fderiv_eq_zero_of_isLocalExtrOn hextr
    (hasFDerivAt_bkEntropy K E ((mem_positiveBeliefs_iff K E p).mpr hp.1)) ht

/-- Criticality predicate for the Bethe–Kikuchi Helmholtz free energy: `V = \zeta v` with
`v \in [h]` is critical for `\check{F}^\beta` along `\Img(\zeta\delta)`. -/
noncomputable def IsCriticalFreeEnergy [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ) (h : C0 K E) (V : C0 K E) : Prop :=
  (∃ v ∈ homologyClass K E h, zetaTransform K E v = V) ∧
    ∀ φ : C1 K E, fderiv ℝ (bkFreeEnergy K E β) V (zetaTransform K E (boundary K E φ)) = 0

private lemma eq_zero_of_forall_pairing1_eq_zero (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] {r : C1Dual K E} (hr : ∀ φ : C1 K E, pairing1 K E r φ = 0) :
    r = 0 := by
  classical
  ext e x
  let φ : C1 K E := fun e' y ↦ if he : e' = e then if (he ▸ y) = x then 1 else 0 else 0
  have h0 := hr φ
  rw [pairing1_apply] at h0
  have hsum : (∑ e' : RegionEdge K, ∑ y : RegionState E e'.1.2.1, r e' y * φ e' y) = r e x := by
    rw [Finset.sum_eq_single e]
    · simp only [φ, ↓reduceDIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]
    · intro e' _ hee'; simp [φ, hee']
    · intro he; exact absurd (Finset.mem_univ e) he
  rw [hsum] at h0
  exact h0

/-- Coboundary characterization of criticality for `bkFreeEnergy`:
for `[∀ i, Nonempty (E i)]`, `V = \zeta v` with `v \in [h]`, and `\beta \neq 0`, `V` is critical
if and only if `d(\zeta^*(c\,\rho^\beta(V))) = 0`. -/
theorem isCriticalFreeEnergy_iff_coboundary [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0)
    (h : C0 K E) {v : C0 K E} (hv : v ∈ homologyClass K E h) {V : C0 K E}
    (hV : V = zetaTransform K E v) :
    IsCriticalFreeEnergy K E β h V ↔
      coboundary K E (zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β V))) = 0 := by
  rw [IsCriticalFreeEnergy, and_iff_right ⟨v, hv, hV.symm⟩]
  have hderiv := hasFDerivAt_bkFreeEnergy K E hβ V
  have hrewrite : ∀ φ : C1 K E,
      fderiv ℝ (bkFreeEnergy K E β) V (zetaTransform K E (boundary K E φ)) =
        pairing1 K E (coboundary K E (zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β V))))
          φ := by
    intro φ
    rw [hderiv.fderiv, bkFreeEnergyDeriv_apply, ← pairing0_zetaAdjoint_eq,
      ← pairing1_coboundary_eq_pairing0_boundary]
  simp_rw [hrewrite]
  exact ⟨fun h0 ↦ eq_zero_of_forall_pairing1_eq_zero K E h0,
    fun h0 φ ↦ by rw [h0, map_zero, LinearMap.zero_apply]⟩

/-- Every local extremum of `\check{F}^\beta` on `\zeta([h])` satisfies
`IsCriticalFreeEnergy`. -/
theorem IsLocalExtrOn.isCriticalFreeEnergy [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0)
    (h : C0 K E) {v : C0 K E} (hv : v ∈ homologyClass K E h) {V : C0 K E}
    (hV : V = zetaTransform K E v)
    (hextr : IsLocalExtrOn (bkFreeEnergy K E β)
      { W | ∃ v' ∈ homologyClass K E h, zetaTransform K E v' = W } V) :
    IsCriticalFreeEnergy K E β h V := by
  refine ⟨⟨v, hv, hV.symm⟩, fun φ ↦ ?_⟩
  obtain ⟨φ₀, rfl⟩ := (mem_homologyClass_iff K E h v).mp hv
  have ht : ∀ᶠ t : ℝ in nhds 0,
      V + t • zetaTransform K E (boundary K E φ) ∈
        { W | ∃ v' ∈ homologyClass K E h, zetaTransform K E v' = W } := by
    refine Filter.Eventually.of_forall fun t ↦ ⟨h + boundary K E (φ₀ + t • φ),
      ⟨φ₀ + t • φ, rfl⟩, ?_⟩
    simp only [map_add, map_smul, hV]
    abel
  exact fderiv_eq_zero_of_isLocalExtrOn hextr (hasFDerivAt_bkFreeEnergy K E hβ V) ht

end BetheKikuchiVariational

end Papers.arxiv_2207_00841
