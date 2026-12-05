module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09282.Defs
public import Papers.arxiv_2211_09282.Lattice
public import Papers.arxiv_2211_09282.SpinSymmetry
import Mathlib.Analysis.Matrix.PosDef

/-!
# Tight-Binding Fock Hamiltonian, Chiral Mode Resolution, and Dirac-Sea Edge Subspace

Second-quantized bipartite tight-binding and two-body interaction Hamiltonians, canonical chiral
bulk-edge single-particle mode resolution, mode-Fock canonical anticommutation relations, exact
normal-ordered diagonalization of $H_0$, and the isometric Dirac-sea $\gamma$-subspace embedding
under standard Lean axioms for Gordon W. Semenoff, *Boundary ferromagnetism in zigzag edged
graphene*, *J. Math. Phys.* 64, 072301 (2023) (`arXiv:2211.09282v1`). First-order
Rayleigh–Schrödinger degenerate perturbation reduction continues in `DegeneratePerturbation.lean`.

## Main declarations

* `bipartiteTightBindingHam`, `fockInteractionHam`, `totalTightBindingHam`,
  `zigzagRibbonTightBindingHam`, `zigzagRibbonTotalHam`: tight-binding and two-body interaction
  Hamiltonians, symmetries, and Heisenberg
  equations of motion.
* `ChiralEdgeIndex`, `chiralBulkFreq`, `chiralBulkPosWave`, `chiralBulkNegWave`,
  `chiralEdgeZeroWave`, `chiralEdgeProjector`: canonical single-particle chiral SVD basis and
  sublattice completeness relations (–).
* `bulkPosCreate`, `bulkPosAnnih`, `bulkHoleCreate`, `bulkHoleAnnih`, `edgeZeroCreate`,
  `edgeZeroAnnih`, `edgeFieldAnnih`, `edgeFieldCreate`, `bulkFieldAnnih`, `bulkFieldCreate`,
  `vacuumEnergyE0`, `bipartiteTightBindingHam_eq_modeSum`, `gammaStateEmbed`,
  `bipartiteTightBindingHam_gamma_inner`: Fock mode CAR (–), field
  resolution, normal-ordered diagonalization of
  $H_0$, and Dirac-sea $\gamma$-subspace.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace ComplexConjugate Matrix ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Tight-Binding and Interaction Hamiltonians, Symmetries, and Heisenberg EOM -/

section TightBindingAndInteraction

private lemma lie_sum_right {ι L M : Type*} [LieRing L] [AddCommGroup M] [LieRingModule L M]
    (x : L) (s : Finset ι) (f : ι → M) : ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  exact Finset.induction_on s (by simp) fun a t ha ih ↦ by
    rw [Finset.sum_insert ha, lie_add, ih, Finset.sum_insert ha]
private lemma lie_mul_of_lie_eq_zero {R : Type*} [Ring R] {a b c : R}
    (hb : ⁅a, b⁆ = 0) (hc : ⁅a, c⁆ = 0) : ⁅a, b * c⁆ = 0 := by
  rw [Ring.lie_def] at hb hc ⊢
  rw [← mul_assoc, sub_eq_zero.mp hb, mul_assoc, sub_eq_zero.mp hc, ← mul_assoc, sub_self]

/-- Second-quantized bipartite tight-binding Hamiltonian
`H₀ = ∑_{a ∈ A, b ∈ B} (T_{ba} E_{b,a} + conj(T_{ba}) E_{a,b})` on `SpinFermionFock (A ⊕ B)`. -/
noncomputable def bipartiteTightBindingHam {A B : Type*} [Fintype A] [Fintype B]
    (T : Matrix B A ℂ) : Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
  ∑ a : A, ∑ b : B, (T b a • spinHopping (Sum.inr b) (Sum.inl a) +
    star (T b a) • spinHopping (Sum.inl a) (Sum.inr b))
theorem bipartiteTightBindingHam_def {A B : Type*} [Fintype A] [Fintype B] (T : Matrix B A ℂ) :
    bipartiteTightBindingHam T = ∑ a : A, ∑ b : B, (T b a • spinHopping (Sum.inr b) (Sum.inl a) +
      star (T b a) • spinHopping (Sum.inl a) (Sum.inr b)) := (rfl)
/-- Spin-independent two-body density-density interaction
`H_int = (1/2) ∑_{x,y} V(x,y) ρ(x) ρ(y)` on `SpinFermionFock X`. -/
noncomputable def fockInteractionHam {X : Type*} [Fintype X] (V : X → X → ℝ) :
    Module.End ℂ (SpinFermionFock X) :=
  (2 : ℂ)⁻¹ • ∑ x : X, ∑ y : X, (V x y : ℂ) • (siteChargeDensity x ∘ₗ siteChargeDensity y)
theorem fockInteractionHam_def {X : Type*} [Fintype X] (V : X → X → ℝ) : fockInteractionHam V =
    (2 : ℂ)⁻¹ • ∑ x : X, ∑ y : X, (V x y : ℂ) • (siteChargeDensity x ∘ₗ siteChargeDensity y) :=
  (rfl)
/-- Total interacting tight-binding Fock Hamiltonian `H = H₀ + H_int`. -/
noncomputable def totalTightBindingHam {A B : Type*} [Fintype A] [Fintype B]
    (T : Matrix B A ℂ) (V : A ⊕ B → A ⊕ B → ℝ) : Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
  bipartiteTightBindingHam T + fockInteractionHam V
theorem totalTightBindingHam_def {A B : Type*} [Fintype A] [Fintype B]
    (T : Matrix B A ℂ) (V : A ⊕ B → A ⊕ B → ℝ) :
    totalTightBindingHam T V = bipartiteTightBindingHam T + fockInteractionHam V := (rfl)
@[simp] theorem totalTightBindingHam_apply {A B : Type*} [Fintype A] [Fintype B]
    (T : Matrix B A ℂ) (V : A ⊕ B → A ⊕ B → ℝ) (u : SpinFermionFock (A ⊕ B)) :
    totalTightBindingHam T V u = bipartiteTightBindingHam T u + fockInteractionHam V u := (rfl)
/-- Tight-binding Hamiltonian on the finite `L × W` zigzag-bearded graphene cylinder. -/
noncomputable def zigzagRibbonTightBindingHam (L W : ℕ) [NeZero L] (t : ℂ) :
    Module.End ℂ (SpinFermionFock (ZigzagRibbonA L W ⊕ ZigzagRibbonB L W)) :=
  bipartiteTightBindingHam (zigzagRibbonHopping L W t)
theorem zigzagRibbonTightBindingHam_def (L W : ℕ) [NeZero L] (t : ℂ) :
    zigzagRibbonTightBindingHam L W t = bipartiteTightBindingHam (zigzagRibbonHopping L W t) :=
  (rfl)
/-- Total interacting Hamiltonian on the finite `L × W` zigzag-bearded graphene cylinder. -/
noncomputable def zigzagRibbonTotalHam (L W : ℕ) [NeZero L] (t : ℂ)
    (V : ZigzagRibbonA L W ⊕ ZigzagRibbonB L W → ZigzagRibbonA L W ⊕ ZigzagRibbonB L W → ℝ) :
    Module.End ℂ (SpinFermionFock (ZigzagRibbonA L W ⊕ ZigzagRibbonB L W)) :=
  totalTightBindingHam (zigzagRibbonHopping L W t) V
theorem zigzagRibbonTotalHam_def (L W : ℕ) [NeZero L] (t : ℂ)
    (V : ZigzagRibbonA L W ⊕ ZigzagRibbonB L W → ZigzagRibbonA L W ⊕ ZigzagRibbonB L W → ℝ) :
    zigzagRibbonTotalHam L W t V = totalTightBindingHam (zigzagRibbonHopping L W t) V := (rfl)

section BipartiteSymmetries
variable {A B : Type*} [Fintype A] [Fintype B] (T : Matrix B A ℂ)

@[simp] theorem adjoint_bipartiteTightBindingHam :
    LinearMap.adjoint (bipartiteTightBindingHam T) = bipartiteTightBindingHam T := by
  rw [bipartiteTightBindingHam_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ (map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ ↦ ?_)
  have hs1 : starRingEnd ℂ (T b a) = star (T b a) := rfl
  have hs2 : starRingEnd ℂ (star (T b a)) = T b a := star_star (T b a)
  rw [map_add, map_smulₛₗ, map_smulₛₗ, adjoint_spinHopping, adjoint_spinHopping, hs1, hs2, add_comm]
theorem adjoint_fockInteractionHam {X : Type*} [Fintype X] {V : X → X → ℝ}
    (hV : ∀ x y, V x y = V y x) :
    LinearMap.adjoint (fockInteractionHam V) = fockInteractionHam V := by
  have h2 : starRingEnd ℂ (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  rw [fockInteractionHam_def, map_smulₛₗ, h2]; congr 1; rw [map_sum]
  have hinner (x : X) :
      LinearMap.adjoint (∑ y : X, (V x y : ℂ) • (siteChargeDensity x ∘ₗ siteChargeDensity y)) =
        ∑ y : X, (V y x : ℂ) • (siteChargeDensity y ∘ₗ siteChargeDensity x) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smulₛₗ, Complex.conj_ofReal, LinearMap.adjoint_comp, adjoint_siteChargeDensity,
      adjoint_siteChargeDensity, hV x y]
  simp_rw [hinner]; exact Finset.sum_comm
theorem adjoint_totalTightBindingHam {V : A ⊕ B → A ⊕ B → ℝ} (hV : ∀ x y, V x y = V y x) :
    LinearMap.adjoint (totalTightBindingHam T V) = totalTightBindingHam T V := by
  rw [totalTightBindingHam_def, map_add, adjoint_bipartiteTightBindingHam,
    adjoint_fockInteractionHam hV]
private lemma lie_bipartite_of_spinHopping (D : Module.End ℂ (SpinFermionFock (A ⊕ B)))
    (hD : ∀ x y : A ⊕ B, ⁅D, spinHopping x y⁆ = 0) : ⁅D, bipartiteTightBindingHam T⁆ = 0 := by
  rw [bipartiteTightBindingHam_def, lie_sum_right]
  exact Finset.sum_eq_zero fun i _ ↦ (lie_sum_right D _ _).trans <|
    Finset.sum_eq_zero fun j _ ↦ by simp [lie_add, lie_smul, hD]
private lemma lie_fockInteraction_of_density {X : Type*} [Fintype X]
    (D : Module.End ℂ (SpinFermionFock X)) (V : X → X → ℝ)
    (hD : ∀ x : X, ⁅D, siteChargeDensity x⁆ = 0) : ⁅D, fockInteractionHam V⁆ = 0 := by
  rw [fockInteractionHam_def, lie_smul, lie_sum_right]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ ↦ (lie_sum_right D _ _).trans ?_)
  exact Finset.sum_eq_zero fun y _ ↦ by
    rw [lie_smul, ← Module.End.mul_eq_comp, lie_mul_of_lie_eq_zero (hD x) (hD y), smul_zero]

@[simp] theorem lie_spinJ_bipartiteTightBindingHam (a : Fin 3) :
    ⁅(spinJ a : Module.End ℂ (SpinFermionFock (A ⊕ B))), bipartiteTightBindingHam T⁆ = 0 :=
  lie_bipartite_of_spinHopping T _ (lie_spinJ_spinHopping a)
@[simp] theorem lie_spinJ_fockInteractionHam {X : Type*} [Fintype X] (a : Fin 3) (V : X → X → ℝ) :
    ⁅(spinJ a : Module.End ℂ (SpinFermionFock X)), fockInteractionHam V⁆ = 0 :=
  lie_fockInteraction_of_density _ V (lie_spinJ_siteChargeDensity a)
@[simp] theorem lie_spinJ_totalTightBindingHam (a : Fin 3) (V : A ⊕ B → A ⊕ B → ℝ) :
    ⁅(spinJ a : Module.End ℂ (SpinFermionFock (A ⊕ B))), totalTightBindingHam T V⁆ = 0 := by
  rw [totalTightBindingHam_def, lie_add, lie_spinJ_bipartiteTightBindingHam,
    lie_spinJ_fockInteractionHam, add_zero]
@[simp] theorem lie_totalCharge_bipartiteTightBindingHam :
    ⁅(totalCharge : Module.End ℂ (SpinFermionFock (A ⊕ B))), bipartiteTightBindingHam T⁆ = 0 :=
  lie_bipartite_of_spinHopping T _ lie_totalCharge_spinHopping
private lemma lie_totalCharge_siteChargeDensity {X : Type*} [Fintype X] (x : X) :
    ⁅(totalCharge : Module.End ℂ (SpinFermionFock X)), siteChargeDensity x⁆ = 0 := by
  rw [siteChargeDensity_def, lie_sub, siteElectronNumber_eq_spinHopping,
    lie_totalCharge_spinHopping, Ring.lie_def, mul_one, one_mul, sub_self, sub_zero]
@[simp] theorem lie_totalCharge_fockInteractionHam {X : Type*} [Fintype X] (V : X → X → ℝ) :
    ⁅(totalCharge : Module.End ℂ (SpinFermionFock X)), fockInteractionHam V⁆ = 0 :=
  lie_fockInteraction_of_density _ V lie_totalCharge_siteChargeDensity
@[simp] theorem lie_totalCharge_totalTightBindingHam (V : A ⊕ B → A ⊕ B → ℝ) :
    ⁅(totalCharge : Module.End ℂ (SpinFermionFock (A ⊕ B))), totalTightBindingHam T V⁆ = 0 := by
  rw [totalTightBindingHam_def, lie_add, lie_totalCharge_bipartiteTightBindingHam,
    lie_totalCharge_fockInteractionHam, add_zero]
@[simp] theorem spinSU2Action_bipartiteTightBindingHam (g : TauCeti.SU2)
    (u : SpinFermionFock (A ⊕ B)) : spinSU2Action g (bipartiteTightBindingHam T u) =
      bipartiteTightBindingHam T (spinSU2Action g u) := by
  simp only [bipartiteTightBindingHam_def, LinearMap.sum_apply, map_sum, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_smul, spinSU2Action_spinHopping]
@[simp] theorem spinSU2Action_fockInteractionHam {X : Type*} [Fintype X] (g : TauCeti.SU2)
    (V : X → X → ℝ) (u : SpinFermionFock X) :
    spinSU2Action g (fockInteractionHam V u) = fockInteractionHam V (spinSU2Action g u) := by
  simp only [fockInteractionHam_def, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum,
    LinearMap.comp_apply, spinSU2Action_siteChargeDensity]
theorem spinSU2Action_totalTightBindingHam (g : TauCeti.SU2) (V : A ⊕ B → A ⊕ B → ℝ)
    (u : SpinFermionFock (A ⊕ B)) :
    spinSU2Action g (totalTightBindingHam T V u) = totalTightBindingHam T V (spinSU2Action g u) :=
  by rw [totalTightBindingHam_apply, map_add, spinSU2Action_bipartiteTightBindingHam,
    spinSU2Action_fockInteractionHam, totalTightBindingHam_apply]

private lemma lie_fermionAnnih_spinHopping {X : Type*} (σ : Fin 2) (z x y : X) :
    ⁅fermionAnnih σ z, spinHopping x y⁆ =
      by classical exact if z = x then fermionAnnih σ y else 0 := by
  classical
  ext v; rw [Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, spinHopping_apply, map_sum, spinHopping_apply,
    ← Finset.sum_sub_distrib]
  have hterm (τ : Fin 2) : fermionAnnih σ z (fermionCreate τ x (fermionAnnih τ y v)) -
      fermionCreate τ x (fermionAnnih τ y (fermionAnnih σ z v)) =
      if σ = τ ∧ z = x then fermionAnnih τ y v else 0 := by
    rw [eq_sub_of_add_eq (fermionAnnih_fermionCreate_add σ τ z x (fermionAnnih τ y v)),
      eq_neg_of_add_eq_zero_left (fermionAnnih_fermionAnnih_add σ τ z y v), map_neg]; abel_nf
  simp_rw [hterm]; by_cases hzx : z = x <;> simp [hzx]
/-- Exact Heisenberg equation of motion `[ψ_σ(a), H₀] = ∑_b conj(T_{ba}) ψ_σ(b)` for `A`-sites. -/
theorem lie_fermionAnnih_inl_bipartiteTightBindingHam (σ : Fin 2) (a : A) :
    ⁅fermionAnnih σ (Sum.inl a : A ⊕ B), bipartiteTightBindingHam T⁆ =
      ∑ b : B, star (T b a) • fermionAnnih σ (Sum.inr b : A ⊕ B) := by
  classical
  rw [bipartiteTightBindingHam_def, lie_sum_right, Finset.sum_eq_single a]
  · rw [lie_sum_right]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [lie_add, lie_smul, lie_fermionAnnih_spinHopping]
  · intro a' _ ha'; rw [lie_sum_right]
    exact Finset.sum_eq_zero fun b _ ↦ by
      simp [lie_add, lie_smul, lie_fermionAnnih_spinHopping, ha'.symm]
  · intro ha; exact (ha (Finset.mem_univ a)).elim
/-- Exact Heisenberg equation of motion `[ψ_σ(b), H₀] = ∑_a T_{ba} ψ_σ(a)` for `B`-sites. -/
theorem lie_fermionAnnih_inr_bipartiteTightBindingHam (σ : Fin 2) (b : B) :
    ⁅fermionAnnih σ (Sum.inr b : A ⊕ B), bipartiteTightBindingHam T⁆ =
      ∑ a : A, T b a • fermionAnnih σ (Sum.inl a : A ⊕ B) := by
  classical
  rw [bipartiteTightBindingHam_def, lie_sum_right]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lie_sum_right, Finset.sum_eq_single b]
  · simp [lie_add, lie_smul, lie_fermionAnnih_spinHopping]
  · intro b' _ hb'; simp [lie_add, lie_smul, lie_fermionAnnih_spinHopping, hb'.symm]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

end BipartiteSymmetries
end TightBindingAndInteraction

/-! ### 2. Canonical Single-Particle Chiral SVD Basis and Completeness -/

section ChiralSingleParticle
variable {A B : Type*} [Fintype A] [Fintype B] {T : Matrix B A ℂ}

/-- Canonical finite index type `Fin (|A| - |B|)` of zero-energy edge modes on `A`. -/
@[expose] def ChiralEdgeIndex (_hT : Function.Injective T.conjTranspose.mulVecLin) : Type :=
  Fin (Fintype.card A - Fintype.card B)
/-- Finite enumeration of `ChiralEdgeIndex hT`. -/
instance instFintypeChiralEdgeIndex (hT : Function.Injective T.conjTranspose.mulVecLin) :
    Fintype (ChiralEdgeIndex hT) :=
  inferInstanceAs (Fintype (Fin (Fintype.card A - Fintype.card B)))
/-- Decidable equality on `ChiralEdgeIndex hT`. -/
instance instDecidableEqChiralEdgeIndex (hT : Function.Injective T.conjTranspose.mulVecLin) :
    DecidableEq (ChiralEdgeIndex hT) :=
  inferInstanceAs (DecidableEq (Fin (Fintype.card A - Fintype.card B)))
/-- Combined mode index `B ⊕ B ⊕ ChiralEdgeIndex hT` for positive, negative, and zero modes. -/
abbrev ChiralModeIndex (hT : Function.Injective T.conjTranspose.mulVecLin) : Type _ :=
  B ⊕ B ⊕ ChiralEdgeIndex hT

private lemma posDef_mul_conjTranspose (hT : Function.Injective T.conjTranspose.mulVecLin) :
    (T * T.conjTranspose).PosDef :=
  let hmv : Function.Injective T.conjTranspose.mulVec := hT
  by simpa only [Matrix.conjTranspose_conjTranspose] using
    Matrix.PosDef.conjTranspose_mul_self T.conjTranspose hmv
private noncomputable def chiralBulkBasisB (hT : Function.Injective T.conjTranspose.mulVecLin) :
    OrthonormalBasis B ℂ (EuclideanSpace ℂ B) :=
  let _ : DecidableEq B := Classical.decEq B
  (posDef_mul_conjTranspose hT).isHermitian.eigenvectorBasis
private noncomputable def chiralEigenval (hT : Function.Injective T.conjTranspose.mulVecLin)
    (k : B) : ℝ :=
  let _ : DecidableEq B := Classical.decEq B
  (posDef_mul_conjTranspose hT).isHermitian.eigenvalues k

/-- Positive single-particle bulk frequency `ω(k) = √μ_k` associated to `T T†`. -/
noncomputable def chiralBulkFreq (hT : Function.Injective T.conjTranspose.mulVecLin) (k : B) : ℝ :=
  Real.sqrt (chiralEigenval hT k)

variable (hT : Function.Injective T.conjTranspose.mulVecLin)

/-- Every chiral bulk frequency `chiralBulkFreq hT k` is strictly positive. -/
theorem chiralBulkFreq_pos (k : B) : 0 < chiralBulkFreq hT k := by
  let _ : DecidableEq B := Classical.decEq B
  exact Real.sqrt_pos.mpr ((posDef_mul_conjTranspose hT).eigenvalues_pos k)

private noncomputable def bulkVecB (hT : Function.Injective T.conjTranspose.mulVecLin) (k : B) :
    B → ℂ := fun b ↦ chiralBulkBasisB hT k b
private noncomputable def bulkVecA (hT : Function.Injective T.conjTranspose.mulVecLin) (k : B) :
    A → ℂ := fun a ↦ ((chiralBulkFreq hT k : ℂ))⁻¹ * (T.conjTranspose *ᵥ bulkVecB hT k) a
private lemma heig_bulkVecB (k : B) :
    (T * T.conjTranspose) *ᵥ bulkVecB hT k = ((chiralBulkFreq hT k : ℂ) ^ 2) • bulkVecB hT k := by
  let _ : DecidableEq B := Classical.decEq B
  have hsq : chiralBulkFreq hT k ^ 2 = chiralEigenval hT k :=
    Real.sq_sqrt ((posDef_mul_conjTranspose hT).eigenvalues_pos k).le
  ext b; have hb := congrFun ((posDef_mul_conjTranspose hT).isHermitian.mulVec_eigenvectorBasis k) b
  change ((T * T.conjTranspose) *ᵥ (chiralBulkBasisB hT k).ofLp) b =
    (chiralEigenval hT k : ℂ) * (chiralBulkBasisB hT k).ofLp b at hb
  simp only [Pi.smul_apply, ← hsq, Complex.ofReal_pow, smul_eq_mul] at hb ⊢; exact hb
private lemma sum_star_bulkVecB_mul (k k' : B) :
    ∑ b : B, star (bulkVecB hT k b) * bulkVecB hT k' b =
      by classical exact if k = k' then 1 else 0 := by
  classical
  have h := (chiralBulkBasisB hT).inner_eq_ite k k'; rw [PiLp.inner_apply] at h
  simp only [RCLike.inner_apply] at h; rw [← h]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma conjTranspose_mulVec_bulkVecB (k : B) :
    T.conjTranspose *ᵥ bulkVecB hT k = (chiralBulkFreq hT k : ℂ) • bulkVecA hT k := by
  ext a
  simp [bulkVecA, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (chiralBulkFreq_pos hT k).ne')]
private lemma mulVec_bulkVecA (k : B) :
    T *ᵥ bulkVecA hT k = (chiralBulkFreq hT k : ℂ) • bulkVecB hT k := by
  change T *ᵥ (((chiralBulkFreq hT k : ℂ))⁻¹ • (T.conjTranspose *ᵥ bulkVecB hT k)) = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, heig_bulkVecB, smul_smul, sq,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (chiralBulkFreq_pos hT k).ne')]
private lemma sum_star_bulkVecA_mul (k k' : B) :
    ∑ a : A, star (bulkVecA hT k a) * bulkVecA hT k' a =
      by classical exact if k = k' then 1 else 0 := by
  classical
  have hdot : star (T.conjTranspose *ᵥ bulkVecB hT k) ⬝ᵥ (T.conjTranspose *ᵥ bulkVecB hT k') =
      ((chiralBulkFreq hT k' : ℂ) ^ 2) * (if k = k' then 1 else 0) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, heig_bulkVecB, dotProduct_smul, smul_eq_mul]
    exact congrArg (((chiralBulkFreq hT k' : ℂ) ^ 2) * ·) (sum_star_bulkVecB_mul hT k k')
  have hsc (r : ℝ) : star ((r : ℂ))⁻¹ = ((r : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hexp : ∑ a : A, star (bulkVecA hT k a) * bulkVecA hT k' a =
      ((chiralBulkFreq hT k : ℂ))⁻¹ * ((chiralBulkFreq hT k' : ℂ))⁻¹ *
        (star (T.conjTranspose *ᵥ bulkVecB hT k) ⬝ᵥ (T.conjTranspose *ᵥ bulkVecB hT k')) := by
    simp only [bulkVecA, dotProduct, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul', hsc]; ring
  rw [hexp, hdot]; by_cases hkk' : k = k'
  · subst hkk'; have hne := Complex.ofReal_ne_zero.mpr (chiralBulkFreq_pos hT k).ne'
    simp [sq, mul_assoc, inv_mul_cancel_left₀ hne, inv_mul_cancel₀ hne]
  · simp [hkk']

private noncomputable def chiralBulkSubspaceA (hT : Function.Injective T.conjTranspose.mulVecLin) :
    Submodule ℂ (EuclideanSpace ℂ A) :=
  Submodule.span ℂ (Set.range fun k : B ↦ WithLp.toLp 2 (bulkVecA hT k))
private lemma finrank_orthogonal_chiralBulkSubspaceA :
    Module.finrank ℂ (chiralBulkSubspaceA hT)ᗮ + Fintype.card B = Fintype.card A := by
  have hon : Orthonormal ℂ (fun k : B ↦ WithLp.toLp 2 (bulkVecA hT k)) := by
    classical
    rw [orthonormal_iff_ite]; intro k k'; rw [PiLp.inner_apply, ← sum_star_bulkVecA_mul hT k k']
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have horth := Submodule.finrank_add_finrank_orthogonal (chiralBulkSubspaceA hT)
  rw [finrank_euclideanSpace, chiralBulkSubspaceA, finrank_span_eq_card hon.linearIndependent,
    add_comm] at horth; exact horth

/-- Chiral index theorem: `|ChiralEdgeIndex hT| + |B| = |A|`. -/
theorem card_chiralEdgeIndex_add_card :
    Fintype.card (ChiralEdgeIndex hT) + Fintype.card B = Fintype.card A := by
  change Fintype.card (Fin (Fintype.card A - Fintype.card B)) + Fintype.card B = Fintype.card A
  rw [Fintype.card_fin]; have := finrank_orthogonal_chiralBulkSubspaceA hT; omega

private noncomputable def edgeBasisSub :
    OrthonormalBasis (ChiralEdgeIndex hT) ℂ (chiralBulkSubspaceA hT)ᗮ :=
  (stdOrthonormalBasis ℂ (chiralBulkSubspaceA hT)ᗮ).reindex
    (finCongr (by have := finrank_orthogonal_chiralBulkSubspaceA hT; omega))
private noncomputable def edgeVecA (ℓ : ChiralEdgeIndex hT) : A → ℂ :=
  fun a ↦ ((edgeBasisSub hT ℓ : (chiralBulkSubspaceA hT)ᗮ) : EuclideanSpace ℂ A) a
private lemma sum_star_bulkVecA_mul_edgeVecA (k : B) (ℓ : ChiralEdgeIndex hT) :
    ∑ a : A, star (bulkVecA hT k a) * edgeVecA hT ℓ a = 0 := by
  have horth : ⟪WithLp.toLp 2 (bulkVecA hT k),
      ((edgeBasisSub hT ℓ : (chiralBulkSubspaceA hT)ᗮ) : EuclideanSpace ℂ A)⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k))
      (edgeBasisSub hT ℓ).2
  rw [PiLp.inner_apply] at horth; simp only [RCLike.inner_apply] at horth
  rw [← horth]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma sum_star_edgeVecA_mul (ℓ ℓ' : ChiralEdgeIndex hT) :
    ∑ a : A, star (edgeVecA hT ℓ a) * edgeVecA hT ℓ' a = if ℓ = ℓ' then 1 else 0 := by
  have h := (edgeBasisSub hT).inner_eq_ite ℓ ℓ'; rw [Submodule.coe_inner, PiLp.inner_apply] at h
  simp only [RCLike.inner_apply] at h; rw [← h]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma mulVec_edgeVecA (ℓ : ChiralEdgeIndex hT) : T *ᵥ edgeVecA hT ℓ = 0 := by
  suffices hlp : WithLp.toLp 2 (T *ᵥ edgeVecA hT ℓ) = 0 from congrArg WithLp.ofLp hlp
  rw [← (chiralBulkBasisB hT).sum_repr' (WithLp.toLp 2 (T *ᵥ edgeVecA hT ℓ))]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hvm : star (bulkVecB hT k) ᵥ* T = star (T.conjTranspose *ᵥ bulkVecB hT k) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (Matrix.star_mulVec T.conjTranspose (bulkVecB hT k)).symm
  have hd : ⟪chiralBulkBasisB hT k, WithLp.toLp 2 (T *ᵥ edgeVecA hT ℓ)⟫_ℂ =
      star (bulkVecB hT k) ⬝ᵥ (T *ᵥ edgeVecA hT ℓ) := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hd, Matrix.dotProduct_mulVec, hvm, conjTranspose_mulVec_bulkVecB, star_smul,
    Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul,
    show star (bulkVecA hT k) ⬝ᵥ edgeVecA hT ℓ = 0 from sum_star_bulkVecA_mul_edgeVecA hT k ℓ,
    mul_zero, zero_smul]

/-- Positive-frequency bulk single-particle wavefunction `φ^{(+)}(k; ·)` on `A ⊕ B`. -/
noncomputable def chiralBulkPosWave (hT : Function.Injective T.conjTranspose.mulVecLin) (k : B) :
    A ⊕ B → ℂ
  | Sum.inl a => ((Real.sqrt 2 : ℂ))⁻¹ * bulkVecA hT k a
  | Sum.inr b => ((Real.sqrt 2 : ℂ))⁻¹ * bulkVecB hT k b
/-- Negative-frequency bulk single-particle wavefunction `φ^{(-)}(k; ·)` on `A ⊕ B`. -/
noncomputable def chiralBulkNegWave (hT : Function.Injective T.conjTranspose.mulVecLin) (k : B) :
    A ⊕ B → ℂ
  | Sum.inl a => -(((Real.sqrt 2 : ℂ))⁻¹ * bulkVecA hT k a)
  | Sum.inr b => ((Real.sqrt 2 : ℂ))⁻¹ * bulkVecB hT k b
/-- Zero-frequency edge single-particle wavefunction `φ^{(0)}(ℓ; ·)` on `A ⊕ B`. -/
noncomputable def chiralEdgeZeroWave (ℓ : ChiralEdgeIndex hT) : A ⊕ B → ℂ
  | Sum.inl a => edgeVecA hT ℓ a | Sum.inr _ => 0

@[simp] theorem chiralBulkNegWave_inl (k : B) (a : A) :
    chiralBulkNegWave hT k (Sum.inl a) = -chiralBulkPosWave hT k (Sum.inl a) := (rfl)
@[simp] theorem chiralBulkNegWave_inr (k : B) (b : B) :
    chiralBulkNegWave hT k (Sum.inr b) = chiralBulkPosWave hT k (Sum.inr b) := (rfl)
@[simp] theorem chiralEdgeZeroWave_inr (ℓ : ChiralEdgeIndex hT) (b : B) :
    chiralEdgeZeroWave hT ℓ (Sum.inr b) = 0 := (rfl)

/-- Every zero-energy edge wavefunction is annihilated by `T`. -/
theorem mulVec_chiralEdgeZeroWave (ℓ : ChiralEdgeIndex hT) :
    T *ᵥ (fun a ↦ chiralEdgeZeroWave hT ℓ (Sum.inl a)) = 0 := mulVec_edgeVecA hT ℓ
/-- Positive-frequency chiral eigenvalue relation `T φ_A^{(+)}(k) = ω(k) φ_B^{(+)}(k)`. -/
theorem mulVec_chiralBulkPosWave_inl (k : B) :
    T *ᵥ (fun a ↦ chiralBulkPosWave hT k (Sum.inl a)) =
      (chiralBulkFreq hT k : ℂ) • (fun b ↦ chiralBulkPosWave hT k (Sum.inr b)) := by
  change T *ᵥ (((Real.sqrt 2 : ℂ))⁻¹ • bulkVecA hT k) = _
  rw [Matrix.mulVec_smul, mulVec_bulkVecA, smul_comm]; rfl
/-- Positive-frequency chiral eigenvalue relation `T† φ_B^{(+)}(k) = ω(k) φ_A^{(+)}(k)`. -/
theorem conjTranspose_mulVec_chiralBulkPosWave_inr (k : B) :
    T.conjTranspose *ᵥ (fun b ↦ chiralBulkPosWave hT k (Sum.inr b)) =
      (chiralBulkFreq hT k : ℂ) • (fun a ↦ chiralBulkPosWave hT k (Sum.inl a)) := by
  change T.conjTranspose *ᵥ (((Real.sqrt 2 : ℂ))⁻¹ • bulkVecB hT k) = _
  rw [Matrix.mulVec_smul, conjTranspose_mulVec_bulkVecB, smul_comm]; rfl

/-- Single-particle projector kernel `P(a, a')` onto zero-energy edge modes on `A`. -/
noncomputable def chiralEdgeProjector (hT : Function.Injective T.conjTranspose.mulVecLin)
    (a a' : A) : ℂ := ∑ ℓ : ChiralEdgeIndex hT,
  chiralEdgeZeroWave hT ℓ (Sum.inl a) * star (chiralEdgeZeroWave hT ℓ (Sum.inl a'))
theorem chiralEdgeProjector_def (a a' : A) : chiralEdgeProjector hT a a' = ∑ ℓ : ChiralEdgeIndex hT,
    chiralEdgeZeroWave hT ℓ (Sum.inl a) * star (chiralEdgeZeroWave hT ℓ (Sum.inl a')) := (rfl)
@[simp] theorem star_chiralEdgeProjector (a a' : A) :
    star (chiralEdgeProjector hT a a') = chiralEdgeProjector hT a' a := by
  rw [chiralEdgeProjector_def, chiralEdgeProjector_def, star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul', star_star, mul_comm]

private noncomputable def chiralModeWave : ChiralModeIndex hT → A ⊕ B → ℂ
  | Sum.inl k => chiralBulkPosWave hT k | Sum.inr (Sum.inl k) => chiralBulkNegWave hT k
  | Sum.inr (Sum.inr ℓ) => chiralEdgeZeroWave hT ℓ
private lemma sum_star_mul_mul {ι : Type*} [Fintype ι] (f g : ι → ℂ) (s1 s2 : ℂ) :
    (∑ z : ι, star (s1 * f z) * (s2 * g z)) = (star s1 * s2) * ∑ z : ι, star (f z) * g z := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul']; ring
private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Complex.ofReal_ofNat]
private lemma sum_star_chiralPosWave_inr (k k' : B) :
    ∑ b : B, star (chiralBulkPosWave hT k (Sum.inr b)) * chiralBulkPosWave hT k' (Sum.inr b) =
      (2 : ℂ)⁻¹ * (by classical exact if k = k' then 1 else 0) := by
  classical
  have hs2 : star (((Real.sqrt 2 : ℂ))⁻¹) = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  dsimp only [chiralBulkPosWave]
  rw [sum_star_mul_mul, hs2, inv_sqrt_two_mul_self, sum_star_bulkVecB_mul]
private lemma sum_star_chiralModeWave_mul (m m' : ChiralModeIndex hT) :
    ∑ x : A ⊕ B, star (chiralModeWave hT m x) * chiralModeWave hT m' x =
      by classical exact if m = m' then 1 else 0 := by
  classical
  have hs2 : star (((Real.sqrt 2 : ℂ))⁻¹) = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have heb (ℓ : ChiralEdgeIndex hT) (k : B) :
      ∑ a : A, star (edgeVecA hT ℓ a) * bulkVecA hT k a = 0 := by
    have h0 := congrArg star (sum_star_bulkVecA_mul_edgeVecA hT k ℓ)
    rw [star_sum, star_zero] at h0; rw [← h0]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul', star_star, mul_comm]
  suffices ∀ p q : B ⊕ B ⊕ ChiralEdgeIndex hT,
      ∑ x : A ⊕ B, star (chiralModeWave hT p x) * chiralModeWave hT q x =
        if p = q then 1 else 0 from (this m m').trans (by congr)
  intro p q; rw [Fintype.sum_sum_type]
  rcases p with k | (k | ℓ) <;> rcases q with k' | (k' | ℓ') <;>
    dsimp only [chiralModeWave, chiralBulkPosWave, chiralBulkNegWave, chiralEdgeZeroWave]
  · rw [sum_star_mul_mul, sum_star_mul_mul, hs2, inv_sqrt_two_mul_self, sum_star_bulkVecA_mul,
      sum_star_bulkVecB_mul]; by_cases h : k = k' <;> simp [h]; norm_num
  · simp_rw [← neg_mul, sum_star_mul_mul, hs2, mul_neg, inv_sqrt_two_mul_self,
      sum_star_bulkVecA_mul, sum_star_bulkVecB_mul]; by_cases h : k = k' <;> simp [h]
  · conv_lhs => enter [1, 2, a]; rw [← one_mul (edgeVecA hT ℓ' a)]
    rw [sum_star_mul_mul, sum_star_bulkVecA_mul_edgeVecA]; simp
  · simp_rw [← neg_mul, sum_star_mul_mul, star_neg, hs2, neg_mul, inv_sqrt_two_mul_self,
      sum_star_bulkVecA_mul, sum_star_bulkVecB_mul]; by_cases h : k = k' <;> simp [h]
  · simp_rw [← neg_mul, sum_star_mul_mul, star_neg, hs2, neg_mul_neg, inv_sqrt_two_mul_self,
      sum_star_bulkVecA_mul, sum_star_bulkVecB_mul]
    by_cases h : k = k' <;> simp [h]; norm_num
  · simp_rw [← neg_mul]; conv_lhs => enter [1, 2, a]; rw [← one_mul (edgeVecA hT ℓ' a)]
    rw [sum_star_mul_mul, sum_star_bulkVecA_mul_edgeVecA]; simp
  · conv_lhs => enter [1, 2, a]; rw [← one_mul (edgeVecA hT ℓ a)]
    rw [sum_star_mul_mul, heb]; simp
  · simp_rw [← neg_mul]; conv_lhs => enter [1, 2, a]; rw [← one_mul (edgeVecA hT ℓ a)]
    rw [sum_star_mul_mul, heb]; simp
  · rw [sum_star_edgeVecA_mul]; simp
private lemma card_chiralModeIndex : Fintype.card (ChiralModeIndex hT) = Fintype.card (A ⊕ B) := by
  change Fintype.card (B ⊕ B ⊕ ChiralEdgeIndex hT) = Fintype.card (A ⊕ B)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  have := card_chiralEdgeIndex_add_card hT; omega
private noncomputable def chiralModeOrthonormalBasis :
    OrthonormalBasis (ChiralModeIndex hT) ℂ (EuclideanSpace ℂ (A ⊕ B)) := by
  have hon : Orthonormal ℂ (fun m : ChiralModeIndex hT ↦ WithLp.toLp 2 (chiralModeWave hT m)) := by
    classical
    rw [orthonormal_iff_ite]; intro m m'
    rw [PiLp.inner_apply, ← sum_star_chiralModeWave_mul hT m m']
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine OrthonormalBasis.mk hon (Submodule.eq_top_of_finrank_eq ?_).ge
  rw [finrank_span_eq_card hon.linearIndependent, finrank_euclideanSpace, card_chiralModeIndex hT]
private lemma sum_chiralModeWave_mul_star (x y : A ⊕ B) :
    ∑ m : ChiralModeIndex hT, chiralModeWave hT m x * star (chiralModeWave hT m y) =
      by classical exact if x = y then 1 else 0 := by
  classical
  let ey : EuclideanSpace ℂ (A ⊕ B) := EuclideanSpace.single y (1 : ℂ)
  have hrepr := congrArg (fun u : EuclideanSpace ℂ (A ⊕ B) ↦ u.ofLp x)
    ((chiralModeOrthonormalBasis hT).sum_repr' ey)
  have hb (m : ChiralModeIndex hT) (z : A ⊕ B) :
      chiralModeOrthonormalBasis hT m z = chiralModeWave hT m z := by
    simp [chiralModeOrthonormalBasis]
  have hinn (m : ChiralModeIndex hT) :
      ⟪chiralModeOrthonormalBasis hT m, ey⟫_ℂ = star (chiralModeWave hT m y) := by
    rw [EuclideanSpace.inner_single_right, one_mul, hb, RCLike.star_def]
  have hsingle : ey.ofLp x = if x = y then 1 else 0 := by by_cases h : x = y <;> simp [ey, h]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    hinn, hsingle] at hrepr
  rw [← hrepr]; exact Finset.sum_congr rfl fun m _ ↦ by rw [hb, mul_comm]

/-- Single-particle completeness on the `B` sublattice. -/
theorem sum_chiralBulkWave_inr_mul_star (b b' : B) :
    ∑ k : B, (chiralBulkPosWave hT k (Sum.inr b) * star (chiralBulkPosWave hT k (Sum.inr b')) +
        chiralBulkNegWave hT k (Sum.inr b) * star (chiralBulkNegWave hT k (Sum.inr b'))) =
      by classical exact if b = b' then 1 else 0 := by
  classical
  have h := sum_chiralModeWave_mul_star hT (Sum.inr b) (Sum.inr b')
  change (∑ m : B ⊕ B ⊕ ChiralEdgeIndex hT, _) = _ at h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simpa only [chiralModeWave, chiralEdgeZeroWave_inr, zero_mul, Finset.sum_const_zero, add_zero,
    ← Finset.sum_add_distrib, Sum.inr.injEq] using h
/-- Single-particle completeness on the `A` sublattice including the edge projector `P(a, a')`. -/
theorem sum_chiralWave_inl_mul_star (a a' : A) :
    ∑ k : B, (chiralBulkPosWave hT k (Sum.inl a) * star (chiralBulkPosWave hT k (Sum.inl a')) +
        chiralBulkNegWave hT k (Sum.inl a) * star (chiralBulkNegWave hT k (Sum.inl a'))) +
      chiralEdgeProjector hT a a' = by classical exact if a = a' then 1 else 0 := by
  classical
  have h := sum_chiralModeWave_mul_star hT (Sum.inl a) (Sum.inl a')
  change (∑ m : B ⊕ B ⊕ ChiralEdgeIndex hT, _) = _ at h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc] at h
  simpa only [chiralModeWave, ← Finset.sum_add_distrib, chiralEdgeProjector_def, Sum.inl.injEq]
    using h
/-- Off-diagonal sublattice completeness cancellation between `A` and `B`. -/
theorem sum_chiralBulkWave_inl_inr_mul_star (a : A) (b : B) :
    ∑ k : B, (chiralBulkPosWave hT k (Sum.inl a) * star (chiralBulkPosWave hT k (Sum.inr b)) +
        chiralBulkNegWave hT k (Sum.inl a) * star (chiralBulkNegWave hT k (Sum.inr b))) = 0 := by
  classical
  have h := sum_chiralModeWave_mul_star hT (Sum.inl a) (Sum.inr b)
  change (∑ m : B ⊕ B ⊕ ChiralEdgeIndex hT, _) = _ at h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc] at h
  simpa only [chiralModeWave, chiralEdgeZeroWave_inr, star_zero, mul_zero, Finset.sum_const_zero,
    add_zero, ← Finset.sum_add_distrib, reduceCtorEq, ite_false] using h

end ChiralSingleParticle

/-! ### 3. Mode Fock Equivalence, Diagonalization of $H_0$, and $\gamma$-Space -/

section ChiralFockModes

private lemma inner_equiv_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (L : E ≃ₗᵢ[ℂ] F) (w : F) (x : E) :
    ⟪w, L x⟫_ℂ = ⟪L.symm w, x⟫_ℂ := by conv_lhs => rw [← L.apply_symm_apply w, L.inner_map_map]
private noncomputable def fockReindex {ι κ : Type*} [Fintype ι] [Fintype κ] (σ_eq : ι ≃ κ) :
    FermionFock ι ≃ₗᵢ[ℂ] FermionFock κ :=
  let _ : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  let _ : LinearOrder ι :=
    LinearOrder.lift' (σ_eq.trans (Fintype.equivFin κ)) (σ_eq.trans (Fintype.equivFin κ)).injective
  (fockBasis ι).equiv (fockBasis κ) (Equiv.finsetCongr σ_eq)
private lemma fockReindex_fockCreate {ι κ : Type*} [Fintype ι] [Fintype κ] (σ_eq : ι ≃ κ)
    (i : ι) (u : FermionFock ι) :
    fockReindex σ_eq (fockCreate i u) = fockCreate (σ_eq i) (fockReindex σ_eq u) := by
  let _ : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  let _ : LinearOrder ι :=
    LinearOrder.lift' (σ_eq.trans (Fintype.equivFin κ)) (σ_eq.trans (Fintype.equivFin κ)).injective
  have hlt (a b : ι) : σ_eq a < σ_eq b ↔ a < b := Iff.rfl
  let F : FermionFock ι →ₗ[ℂ] FermionFock κ := (fockReindex σ_eq).toLinearEquiv.toLinearMap
  change (F ∘ₗ fockCreate i) u = (fockCreate (σ_eq i) ∘ₗ F) u
  refine LinearMap.congr_fun ((fockBasis ι).toBasis.ext fun s ↦ ?_) u
  have happ (t : Finset ι) : F (fockBasis ι t) = fockBasis κ (Equiv.finsetCongr σ_eq t) :=
    (fockBasis ι).equiv_apply_basis (fockBasis κ) (Equiv.finsetCongr σ_eq) t
  simp only [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis, happ, fockCreate_fockBasis]
  by_cases hi : i ∈ s
  · simp [hi]
  · have hni : σ_eq i ∉ Equiv.finsetCongr σ_eq s := fun h ↦ hi (by simpa using h)
    have hins : Equiv.finsetCongr σ_eq (insert i s) =
        insert (σ_eq i) (Equiv.finsetCongr σ_eq s) := by ext x; simp
    simp only [hi, hni, ↓reduceIte, Units.smul_def, map_zsmul, happ, hins,
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
    rw [show ((insert (σ_eq i) (Equiv.finsetCongr σ_eq s)).filter (· < σ_eq i)).card =
        ((insert i s).filter (· < i)).card from by
      rw [← hins]; symm
      refine Finset.card_bij (fun a _ ↦ σ_eq a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ σ_eq.injective h)
        fun b hb ↦ ⟨σ_eq.symm b, ?_, σ_eq.apply_symm_apply b⟩
      · simp only [Finset.mem_filter] at ha ⊢; exact ⟨by simpa using ha.1, (hlt a i).mpr ha.2⟩
      · simp only [Finset.mem_filter, Equiv.finsetCongr_apply, Finset.mem_map_equiv] at hb ⊢
        exact ⟨hb.1, (hlt (σ_eq.symm b) i).mp (by simpa using hb.2)⟩]
private noncomputable def fockModeEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card ι = Fintype.card κ) (e : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ))
    (he : ∀ x y : ι → ℂ, ∑ k : κ, starRingEnd ℂ (e x k) * e y k =
      ∑ i : ι, starRingEnd ℂ (x i) * y i) : FermionFock ι ≃ₗᵢ[ℂ] FermionFock κ :=
  let σ_eq : ι ≃ κ := Fintype.equivOfCardEq hcard
  let r_inv : (κ → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun g i ↦ g (σ_eq i), invFun := fun f k ↦ f (σ_eq.symm k)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun g ↦ funext fun k ↦ congrArg g (σ_eq.apply_symm_apply k)
      right_inv := fun f ↦ funext fun i ↦ congrArg f (σ_eq.symm_apply_apply i) }
  (fockReindex σ_eq).trans <| fockUnitaryLift (r_inv.trans e) fun x y ↦ by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he]
    exact σ_eq.sum_comp fun k ↦ starRingEnd ℂ (x k) * y k
private lemma fockModeEquiv_fockAnnih {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card ι = Fintype.card κ) (e : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ))
    (he : ∀ x y : ι → ℂ, ∑ k : κ, starRingEnd ℂ (e x k) * e y k =
      ∑ i : ι, starRingEnd ℂ (x i) * y i) (i : ι) (u : FermionFock ι) :
    fockModeEquiv hcard e he (fockAnnih i u) =
      ∑ k : κ, starRingEnd ℂ (e (by classical exact Pi.single (M := fun _ ↦ ℂ) i (1 : ℂ)) k) •
        fockAnnih k (fockModeEquiv hcard e he u) := by
  have hcr (j : ι) (v : FermionFock ι) : fockModeEquiv hcard e he (fockCreate j v) =
      ∑ k : κ, e (by classical exact Pi.single (M := fun _ ↦ ℂ) j (1 : ℂ)) k •
        fockCreate k (fockModeEquiv hcard e he v) := by
    classical
    dsimp only [fockModeEquiv]
    rw [LinearIsometryEquiv.trans_apply, fockReindex_fockCreate, fockUnitaryLift_fockCreate]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; refine congrArg (fun f : ι → ℂ ↦ e f k) (funext fun l ↦ ?_)
    by_cases hlj : l = j <;> simp [hlj, (Fintype.equivOfCardEq hcard).injective.ne]
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [inner_sum, inner_equiv_right, ← inner_fockCreate_left,
    ← (fockModeEquiv hcard e he).inner_map_map, hcr, LinearIsometryEquiv.apply_symm_apply,
    sum_inner]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [inner_smul_left, inner_smul_right, inner_fockCreate_left]

section ModeDefs
variable {A B : Type*} [Fintype A] [Fintype B] {T : Matrix B A ℂ}
variable (hT : Function.Injective T.conjTranspose.mulVecLin)

private noncomputable def chiralSingleParticleInvEquiv :
    (Fin 2 × (A ⊕ B) → ℂ) ≃ₗ[ℂ] (Fin 2 × ChiralModeIndex hT → ℂ) where
  toFun g p := ∑ x : A ⊕ B, star (chiralModeWave hT p.2 x) * g (p.1, x)
  invFun f q := ∑ m : ChiralModeIndex hT, chiralModeWave hT m q.2 * f (q.1, m)
  map_add' _ _ := by ext p; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  left_inv g := by
    classical
    ext ⟨σ, x⟩; simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_chiralModeWave_mul_star]; simp
  right_inv f := by
    classical
    ext ⟨σ, m⟩; simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_star_chiralModeWave_mul]; simp
private lemma chiralSingleParticleInvEquiv_unitary (g₁ g₂ : Fin 2 × (A ⊕ B) → ℂ) :
    ∑ p : Fin 2 × ChiralModeIndex hT, starRingEnd ℂ (chiralSingleParticleInvEquiv hT g₁ p) *
        chiralSingleParticleInvEquiv hT g₂ p =
      ∑ q : Fin 2 × (A ⊕ B), starRingEnd ℂ (g₁ q) * g₂ q := by
  classical
  have hss (z : ℂ) : starRingEnd ℂ (star z) = z := star_star z
  rw [Fintype.sum_prod_type]; conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hexp (m : ChiralModeIndex hT) :
      starRingEnd ℂ (chiralSingleParticleInvEquiv hT g₁ (σ, m)) *
          chiralSingleParticleInvEquiv hT g₂ (σ, m) =
        ∑ x : A ⊕ B, ∑ y : A ⊕ B, (chiralModeWave hT m x * star (chiralModeWave hT m y)) *
          (starRingEnd ℂ (g₁ (σ, x)) * g₂ (σ, y)) := by
    dsimp only [chiralSingleParticleInvEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by rw [map_mul, hss]; ring
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, sum_chiralModeWave_mul_star]; simp
private noncomputable def chiralFockEquivSymm (hT : Function.Injective T.conjTranspose.mulVecLin) :
    SpinFermionFock (A ⊕ B) ≃ₗᵢ[ℂ] SpinFermionFock (ChiralModeIndex hT) :=
  fockModeEquiv (by simp [Fintype.card_prod, card_chiralModeIndex hT])
    (chiralSingleParticleInvEquiv hT) (chiralSingleParticleInvEquiv_unitary hT)
private noncomputable def chiralFockEquiv :
    SpinFermionFock (ChiralModeIndex hT) ≃ₗᵢ[ℂ] SpinFermionFock (A ⊕ B) :=
  (chiralFockEquivSymm hT).symm
private lemma chiralFockEquiv_symm_fermionAnnih (σ : Fin 2) (x : A ⊕ B)
    (v : SpinFermionFock (A ⊕ B)) : (chiralFockEquiv hT).symm (fermionAnnih σ x v) =
      ∑ m : ChiralModeIndex hT,
        chiralModeWave hT m x • fermionAnnih σ m ((chiralFockEquiv hT).symm v) := by
  classical
  rw [chiralFockEquiv, LinearIsometryEquiv.symm_symm, fermionAnnih_def]; simp_rw [fermionAnnih_def]
  let v' : FermionFock (Fin 2 × (A ⊕ B)) := v
  let hc : Fintype.card (Fin 2 × (A ⊕ B)) = Fintype.card (Fin 2 × ChiralModeIndex hT) := by
    simp [Fintype.card_prod, card_chiralModeIndex hT]
  change fockModeEquiv hc (chiralSingleParticleInvEquiv hT)
      (chiralSingleParticleInvEquiv_unitary hT) (fockAnnih (σ, x) v') =
    ∑ m : ChiralModeIndex hT, chiralModeWave hT m x • fockAnnih (σ, m)
      (fockModeEquiv hc (chiralSingleParticleInvEquiv hT)
        (chiralSingleParticleInvEquiv_unitary hT) v')
  rw [fockModeEquiv_fockAnnih, Fintype.sum_prod_type, Finset.sum_eq_single σ]
  · refine Finset.sum_congr rfl fun m _ ↦ congrArg (· • _) ?_
    dsimp only [chiralSingleParticleInvEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single x]
    · simp [RCLike.star_def]
    · intro y _ hy; simp [hy]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  · intro τ _ hτ; refine Finset.sum_eq_zero fun m _ ↦ ?_
    suffices hev : chiralSingleParticleInvEquiv hT _ (τ, m) = 0 by rw [hev, map_zero, zero_smul]
    dsimp only [chiralSingleParticleInvEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_zero fun y _ ↦ by simp [hτ]
  · intro hσ; exact (hσ (Finset.mem_univ σ)).elim

private noncomputable def modeConjOp :
    Module.End ℂ (SpinFermionFock (ChiralModeIndex hT)) →ₗ[ℂ]
      Module.End ℂ (SpinFermionFock (A ⊕ B)) where
  toFun L := (chiralFockEquiv hT).toLinearEquiv.toLinearMap ∘ₗ L ∘ₗ
    (chiralFockEquiv hT).symm.toLinearEquiv.toLinearMap
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp
private lemma modeConjOp_apply (L : Module.End ℂ (SpinFermionFock (ChiralModeIndex hT)))
    (v : SpinFermionFock (A ⊕ B)) :
    modeConjOp hT L v = chiralFockEquiv hT (L ((chiralFockEquiv hT).symm v)) := rfl
private lemma modeConjOp_comp (L₁ L₂ : Module.End ℂ (SpinFermionFock (ChiralModeIndex hT))) :
    modeConjOp hT (L₁ ∘ₗ L₂) = modeConjOp hT L₁ ∘ₗ modeConjOp hT L₂ := by
  ext v; simp [modeConjOp_apply]
private lemma modeConjOp_one : modeConjOp hT 1 = 1 := by ext v; simp [modeConjOp_apply]
private lemma adjoint_modeConjOp (L : Module.End ℂ (SpinFermionFock (ChiralModeIndex hT))) :
    LinearMap.adjoint (modeConjOp hT L) = modeConjOp hT (LinearMap.adjoint L) := by
  ext u; refine ext_inner_right ℂ fun v ↦ ?_
  rw [LinearMap.adjoint_inner_left, modeConjOp_apply, modeConjOp_apply, inner_equiv_right,
    ← LinearMap.adjoint_inner_left, ← (chiralFockEquiv hT).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply]

/-- Creation operator `a_σ†(k)` for a positive-energy bulk electron mode `k : B`. -/
noncomputable def bulkPosCreate (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (k : B) : Module.End ℂ (SpinFermionFock (A ⊕ B)) := modeConjOp hT (fermionCreate σ (Sum.inl k))
/-- Annihilation operator `a_σ(k)` for a positive-energy bulk electron mode `k : B`. -/
noncomputable def bulkPosAnnih (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (k : B) : Module.End ℂ (SpinFermionFock (A ⊕ B)) := modeConjOp hT (fermionAnnih σ (Sum.inl k))
/-- Creation operator `b_σ†(k)` for a bulk hole in negative-energy mode `k : B`. -/
noncomputable def bulkHoleCreate (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (k : B) : Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
  modeConjOp hT (fermionAnnih σ (Sum.inr (Sum.inl k)))
/-- Annihilation operator `b_σ(k)` for a bulk hole in negative-energy mode `k : B`. -/
noncomputable def bulkHoleAnnih (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (k : B) : Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
  modeConjOp hT (fermionCreate σ (Sum.inr (Sum.inl k)))
/-- Creation operator `c_σ†(ℓ)` for a zero-energy edge mode `ℓ : ChiralEdgeIndex hT`. -/
noncomputable def edgeZeroCreate (σ : Fin 2) (ℓ : ChiralEdgeIndex hT) :
    Module.End ℂ (SpinFermionFock (A ⊕ B)) := modeConjOp hT (fermionCreate σ (Sum.inr (Sum.inr ℓ)))
/-- Annihilation operator `c_σ(ℓ)` for a zero-energy edge mode `ℓ : ChiralEdgeIndex hT`. -/
noncomputable def edgeZeroAnnih (σ : Fin 2) (ℓ : ChiralEdgeIndex hT) :
    Module.End ℂ (SpinFermionFock (A ⊕ B)) := modeConjOp hT (fermionAnnih σ (Sum.inr (Sum.inr ℓ)))

@[simp] theorem adjoint_bulkPosCreate (σ : Fin 2) (k : B) :
    LinearMap.adjoint (bulkPosCreate hT σ k) = bulkPosAnnih hT σ k := by
  rw [bulkPosCreate, adjoint_modeConjOp, adjoint_fermionCreate, ← bulkPosAnnih]
@[simp] theorem adjoint_bulkPosAnnih (σ : Fin 2) (k : B) :
    LinearMap.adjoint (bulkPosAnnih hT σ k) = bulkPosCreate hT σ k := by
  rw [bulkPosAnnih, adjoint_modeConjOp, adjoint_fermionAnnih, ← bulkPosCreate]
@[simp] theorem adjoint_bulkHoleCreate (σ : Fin 2) (k : B) :
    LinearMap.adjoint (bulkHoleCreate hT σ k) = bulkHoleAnnih hT σ k := by
  rw [bulkHoleCreate, adjoint_modeConjOp, adjoint_fermionAnnih, ← bulkHoleAnnih]
@[simp] theorem adjoint_bulkHoleAnnih (σ : Fin 2) (k : B) :
    LinearMap.adjoint (bulkHoleAnnih hT σ k) = bulkHoleCreate hT σ k := by
  rw [bulkHoleAnnih, adjoint_modeConjOp, adjoint_fermionCreate, ← bulkHoleCreate]
@[simp] theorem adjoint_edgeZeroCreate (σ : Fin 2) (ℓ : ChiralEdgeIndex hT) :
    LinearMap.adjoint (edgeZeroCreate hT σ ℓ) = edgeZeroAnnih hT σ ℓ := by
  rw [edgeZeroCreate, adjoint_modeConjOp, adjoint_fermionCreate, ← edgeZeroAnnih]
@[simp] theorem adjoint_edgeZeroAnnih (σ : Fin 2) (ℓ : ChiralEdgeIndex hT) :
    LinearMap.adjoint (edgeZeroAnnih hT σ ℓ) = edgeZeroCreate hT σ ℓ := by
  rw [edgeZeroAnnih, adjoint_modeConjOp, adjoint_fermionAnnih, ← edgeZeroCreate]

private lemma mode_fockAnnih_comp_fockCreate_add (σ ρ : Fin 2) (m m' : ChiralModeIndex hT) :
    modeConjOp hT (fermionAnnih σ m) ∘ₗ modeConjOp hT (fermionCreate ρ m') +
        modeConjOp hT (fermionCreate ρ m') ∘ₗ modeConjOp hT (fermionAnnih σ m) =
      by classical exact if σ = ρ ∧ m = m' then 1 else 0 := by
  classical
  have hcar : fermionAnnih σ m ∘ₗ fermionCreate ρ m' + fermionCreate ρ m' ∘ₗ fermionAnnih σ m =
      if σ = ρ ∧ m = m' then 1 else 0 := by
    ext w; rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      fermionAnnih_fermionCreate_add]; split_ifs <;> simp [one_apply_eq_self]
  rw [← modeConjOp_comp, ← modeConjOp_comp, ← map_add, hcar]; split_ifs <;> simp [modeConjOp_one]
private lemma mode_fockAnnih_comp_fockAnnih_add (σ ρ : Fin 2) (m m' : ChiralModeIndex hT) :
    modeConjOp hT (fermionAnnih σ m) ∘ₗ modeConjOp hT (fermionAnnih ρ m') +
      modeConjOp hT (fermionAnnih ρ m') ∘ₗ modeConjOp hT (fermionAnnih σ m) = 0 := by
  rw [← modeConjOp_comp, ← modeConjOp_comp, ← map_add,
    show fermionAnnih σ m ∘ₗ fermionAnnih ρ m' + fermionAnnih ρ m' ∘ₗ fermionAnnih σ m = 0 from
      LinearMap.ext (fermionAnnih_fermionAnnih_add σ ρ m m'), map_zero]
private lemma mode_fockCreate_comp_fockCreate_add (σ ρ : Fin 2) (m m' : ChiralModeIndex hT) :
    modeConjOp hT (fermionCreate σ m) ∘ₗ modeConjOp hT (fermionCreate ρ m') +
      modeConjOp hT (fermionCreate ρ m') ∘ₗ modeConjOp hT (fermionCreate σ m) = 0 := by
  rw [← modeConjOp_comp, ← modeConjOp_comp, ← map_add,
    show fermionCreate σ m ∘ₗ fermionCreate ρ m' + fermionCreate ρ m' ∘ₗ fermionCreate σ m = 0 from
      LinearMap.ext (fermionCreate_fermionCreate_add σ ρ m m'), map_zero]

/-- Positive bulk electron CAR `{a_σ(k), a_ρ†(k')} = δ_{σρ} δ_{kk'}`. -/
theorem bulkPosAnnih_comp_bulkPosCreate_add (σ ρ : Fin 2) (k k' : B) :
    bulkPosAnnih hT σ k ∘ₗ bulkPosCreate hT ρ k' + bulkPosCreate hT ρ k' ∘ₗ bulkPosAnnih hT σ k =
      by classical exact if σ = ρ ∧ k = k' then 1 else 0 := by
  classical
  simpa only [bulkPosAnnih, bulkPosCreate, Sum.inl.injEq] using
    mode_fockAnnih_comp_fockCreate_add hT σ ρ (Sum.inl k) (Sum.inl k')
/-- Bulk hole CAR `{b_σ(k), b_ρ†(k')} = δ_{σρ} δ_{kk'}`. -/
theorem bulkHoleAnnih_comp_bulkHoleCreate_add (σ ρ : Fin 2) (k k' : B) :
    bulkHoleAnnih hT σ k ∘ₗ bulkHoleCreate hT ρ k' +
        bulkHoleCreate hT ρ k' ∘ₗ bulkHoleAnnih hT σ k =
      by classical exact if σ = ρ ∧ k = k' then 1 else 0 := by
  classical
  have h := mode_fockAnnih_comp_fockCreate_add hT ρ σ (Sum.inr (Sum.inl k')) (Sum.inr (Sum.inl k))
  rw [add_comm, bulkHoleAnnih, bulkHoleCreate, h]
  by_cases hσ : σ = ρ <;> by_cases hk : k = k' <;> simp [hσ, hk, Ne.symm]
/-- Zero-energy edge CAR `{c_σ(ℓ), c_ρ†(ℓ')} = δ_{σρ} δ_{ℓℓ'}`. -/
theorem edgeZeroAnnih_comp_edgeZeroCreate_add (σ ρ : Fin 2) (ℓ ℓ' : ChiralEdgeIndex hT) :
    edgeZeroAnnih hT σ ℓ ∘ₗ edgeZeroCreate hT ρ ℓ' +
        edgeZeroCreate hT ρ ℓ' ∘ₗ edgeZeroAnnih hT σ ℓ =
      by classical exact if σ = ρ ∧ ℓ = ℓ' then 1 else 0 := by
  classical
  simpa only [edgeZeroAnnih, edgeZeroCreate, Sum.inr.injEq] using
    mode_fockAnnih_comp_fockCreate_add hT σ ρ (Sum.inr (Sum.inr ℓ)) (Sum.inr (Sum.inr ℓ'))
/-- Positive bulk annihilation CAR `{a_σ(k), a_ρ(k')} = 0`. -/
@[simp] theorem bulkPosAnnih_comp_bulkPosAnnih_add (σ ρ : Fin 2) (k k' : B) :
    bulkPosAnnih hT σ k ∘ₗ bulkPosAnnih hT ρ k' +
      bulkPosAnnih hT ρ k' ∘ₗ bulkPosAnnih hT σ k = 0 :=
  mode_fockAnnih_comp_fockAnnih_add hT σ ρ (Sum.inl k) (Sum.inl k')
/-- Positive bulk creation CAR `{a_σ†(k), a_ρ†(k')} = 0`. -/
@[simp] theorem bulkPosCreate_comp_bulkPosCreate_add (σ ρ : Fin 2) (k k' : B) :
    bulkPosCreate hT σ k ∘ₗ bulkPosCreate hT ρ k' +
      bulkPosCreate hT ρ k' ∘ₗ bulkPosCreate hT σ k = 0 :=
  mode_fockCreate_comp_fockCreate_add hT σ ρ (Sum.inl k) (Sum.inl k')
/-- Bulk hole annihilation CAR `{b_σ(k), b_ρ(k')} = 0`. -/
@[simp] theorem bulkHoleAnnih_comp_bulkHoleAnnih_add (σ ρ : Fin 2) (k k' : B) :
    bulkHoleAnnih hT σ k ∘ₗ bulkHoleAnnih hT ρ k' +
      bulkHoleAnnih hT ρ k' ∘ₗ bulkHoleAnnih hT σ k = 0 :=
  mode_fockCreate_comp_fockCreate_add hT σ ρ (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl k'))
/-- Bulk hole creation CAR `{b_σ†(k), b_ρ†(k')} = 0`. -/
@[simp] theorem bulkHoleCreate_comp_bulkHoleCreate_add (σ ρ : Fin 2) (k k' : B) :
    bulkHoleCreate hT σ k ∘ₗ bulkHoleCreate hT ρ k' +
      bulkHoleCreate hT ρ k' ∘ₗ bulkHoleCreate hT σ k = 0 :=
  mode_fockAnnih_comp_fockAnnih_add hT σ ρ (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl k'))
/-- Zero-energy edge annihilation CAR `{c_σ(ℓ), c_ρ(ℓ')} = 0`. -/
@[simp] theorem edgeZeroAnnih_comp_edgeZeroAnnih_add (σ ρ : Fin 2) (ℓ ℓ' : ChiralEdgeIndex hT) :
    edgeZeroAnnih hT σ ℓ ∘ₗ edgeZeroAnnih hT ρ ℓ' +
      edgeZeroAnnih hT ρ ℓ' ∘ₗ edgeZeroAnnih hT σ ℓ = 0 :=
  mode_fockAnnih_comp_fockAnnih_add hT σ ρ (Sum.inr (Sum.inr ℓ)) (Sum.inr (Sum.inr ℓ'))
/-- Zero-energy edge creation CAR `{c_σ†(ℓ), c_ρ†(ℓ')} = 0`. -/
@[simp] theorem edgeZeroCreate_comp_edgeZeroCreate_add (σ ρ : Fin 2) (ℓ ℓ' : ChiralEdgeIndex hT) :
    edgeZeroCreate hT σ ℓ ∘ₗ edgeZeroCreate hT ρ ℓ' +
      edgeZeroCreate hT ρ ℓ' ∘ₗ edgeZeroCreate hT σ ℓ = 0 :=
  mode_fockCreate_comp_fockCreate_add hT σ ρ (Sum.inr (Sum.inr ℓ)) (Sum.inr (Sum.inr ℓ'))
/-- Cross-sector CAR `{a_σ(k), b_ρ(k')} = 0`. -/
@[simp] theorem bulkPosAnnih_comp_bulkHoleAnnih_add (σ ρ : Fin 2) (k k' : B) :
    bulkPosAnnih hT σ k ∘ₗ bulkHoleAnnih hT ρ k' +
      bulkHoleAnnih hT ρ k' ∘ₗ bulkPosAnnih hT σ k = 0 := by
  simpa only [bulkPosAnnih, bulkHoleAnnih, reduceCtorEq, and_false, ↓reduceIte] using
    mode_fockAnnih_comp_fockCreate_add hT σ ρ (Sum.inl k) (Sum.inr (Sum.inl k'))
/-- Cross-sector CAR `{a_σ(k), b_ρ†(k')} = 0`. -/
@[simp] theorem bulkPosAnnih_comp_bulkHoleCreate_add (σ ρ : Fin 2) (k k' : B) :
    bulkPosAnnih hT σ k ∘ₗ bulkHoleCreate hT ρ k' +
      bulkHoleCreate hT ρ k' ∘ₗ bulkPosAnnih hT σ k = 0 :=
  mode_fockAnnih_comp_fockAnnih_add hT σ ρ (Sum.inl k) (Sum.inr (Sum.inl k'))
/-- Cross-sector CAR `{a_σ†(k), b_ρ(k')} = 0`. -/
@[simp] theorem bulkPosCreate_comp_bulkHoleAnnih_add (σ ρ : Fin 2) (k k' : B) :
    bulkPosCreate hT σ k ∘ₗ bulkHoleAnnih hT ρ k' +
      bulkHoleAnnih hT ρ k' ∘ₗ bulkPosCreate hT σ k = 0 :=
  mode_fockCreate_comp_fockCreate_add hT σ ρ (Sum.inl k) (Sum.inr (Sum.inl k'))
/-- Cross-sector CAR `{a_σ†(k), b_ρ†(k')} = 0`. -/
@[simp] theorem bulkPosCreate_comp_bulkHoleCreate_add (σ ρ : Fin 2) (k k' : B) :
    bulkPosCreate hT σ k ∘ₗ bulkHoleCreate hT ρ k' +
      bulkHoleCreate hT ρ k' ∘ₗ bulkPosCreate hT σ k = 0 := by
  rw [add_comm]
  simpa only [bulkPosCreate, bulkHoleCreate, reduceCtorEq, and_false, ↓reduceIte] using
    mode_fockAnnih_comp_fockCreate_add hT ρ σ (Sum.inr (Sum.inl k')) (Sum.inl k)
/-- Cross-sector CAR `{a_σ(k), c_ρ(ℓ)} = 0`. -/
@[simp] theorem bulkPosAnnih_comp_edgeZeroAnnih_add (σ ρ : Fin 2) (k : B)
    (ℓ : ChiralEdgeIndex hT) :
    bulkPosAnnih hT σ k ∘ₗ edgeZeroAnnih hT ρ ℓ +
      edgeZeroAnnih hT ρ ℓ ∘ₗ bulkPosAnnih hT σ k = 0 :=
  mode_fockAnnih_comp_fockAnnih_add hT σ ρ (Sum.inl k) (Sum.inr (Sum.inr ℓ))
/-- Cross-sector CAR `{a_σ(k), c_ρ†(ℓ)} = 0`. -/
@[simp] theorem bulkPosAnnih_comp_edgeZeroCreate_add (σ ρ : Fin 2) (k : B)
    (ℓ : ChiralEdgeIndex hT) :
    bulkPosAnnih hT σ k ∘ₗ edgeZeroCreate hT ρ ℓ +
      edgeZeroCreate hT ρ ℓ ∘ₗ bulkPosAnnih hT σ k = 0 := by
  simpa only [bulkPosAnnih, edgeZeroCreate, reduceCtorEq, and_false, ↓reduceIte] using
    mode_fockAnnih_comp_fockCreate_add hT σ ρ (Sum.inl k) (Sum.inr (Sum.inr ℓ))
/-- Cross-sector CAR `{a_σ†(k), c_ρ(ℓ)} = 0`. -/
@[simp] theorem bulkPosCreate_comp_edgeZeroAnnih_add (σ ρ : Fin 2) (k : B)
    (ℓ : ChiralEdgeIndex hT) :
    bulkPosCreate hT σ k ∘ₗ edgeZeroAnnih hT ρ ℓ +
      edgeZeroAnnih hT ρ ℓ ∘ₗ bulkPosCreate hT σ k = 0 := by
  rw [add_comm]
  simpa only [bulkPosCreate, edgeZeroAnnih, reduceCtorEq, and_false, ↓reduceIte] using
    mode_fockAnnih_comp_fockCreate_add hT ρ σ (Sum.inr (Sum.inr ℓ)) (Sum.inl k)
/-- Cross-sector CAR `{a_σ†(k), c_ρ†(ℓ)} = 0`. -/
@[simp] theorem bulkPosCreate_comp_edgeZeroCreate_add (σ ρ : Fin 2) (k : B)
    (ℓ : ChiralEdgeIndex hT) :
    bulkPosCreate hT σ k ∘ₗ edgeZeroCreate hT ρ ℓ +
      edgeZeroCreate hT ρ ℓ ∘ₗ bulkPosCreate hT σ k = 0 :=
  mode_fockCreate_comp_fockCreate_add hT σ ρ (Sum.inl k) (Sum.inr (Sum.inr ℓ))
/-- Cross-sector CAR `{b_σ(k), c_ρ(ℓ)} = 0`. -/
@[simp] theorem bulkHoleAnnih_comp_edgeZeroAnnih_add (σ ρ : Fin 2) (k : B)
    (ℓ : ChiralEdgeIndex hT) :
    bulkHoleAnnih hT σ k ∘ₗ edgeZeroAnnih hT ρ ℓ +
      edgeZeroAnnih hT ρ ℓ ∘ₗ bulkHoleAnnih hT σ k = 0 := by
  rw [add_comm]
  simpa only [bulkHoleAnnih, edgeZeroAnnih, Sum.inr.injEq, reduceCtorEq, and_false, ↓reduceIte]
    using mode_fockAnnih_comp_fockCreate_add hT ρ σ (Sum.inr (Sum.inr ℓ)) (Sum.inr (Sum.inl k))
/-- Cross-sector CAR `{b_σ(k), c_ρ†(ℓ)} = 0`. -/
@[simp] theorem bulkHoleAnnih_comp_edgeZeroCreate_add (σ ρ : Fin 2) (k : B)
    (ℓ : ChiralEdgeIndex hT) :
    bulkHoleAnnih hT σ k ∘ₗ edgeZeroCreate hT ρ ℓ +
      edgeZeroCreate hT ρ ℓ ∘ₗ bulkHoleAnnih hT σ k = 0 :=
  mode_fockCreate_comp_fockCreate_add hT σ ρ (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr ℓ))
/-- Cross-sector CAR `{b_σ†(k), c_ρ(ℓ)} = 0`. -/
@[simp] theorem bulkHoleCreate_comp_edgeZeroAnnih_add (σ ρ : Fin 2) (k : B)
    (ℓ : ChiralEdgeIndex hT) :
    bulkHoleCreate hT σ k ∘ₗ edgeZeroAnnih hT ρ ℓ +
      edgeZeroAnnih hT ρ ℓ ∘ₗ bulkHoleCreate hT σ k = 0 :=
  mode_fockAnnih_comp_fockAnnih_add hT σ ρ (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr ℓ))
/-- Cross-sector CAR `{b_σ†(k), c_ρ†(ℓ)} = 0`. -/
@[simp] theorem bulkHoleCreate_comp_edgeZeroCreate_add (σ ρ : Fin 2) (k : B)
    (ℓ : ChiralEdgeIndex hT) :
    bulkHoleCreate hT σ k ∘ₗ edgeZeroCreate hT ρ ℓ +
      edgeZeroCreate hT ρ ℓ ∘ₗ bulkHoleCreate hT σ k = 0 := by
  simpa only [bulkHoleCreate, edgeZeroCreate, Sum.inr.injEq, reduceCtorEq, and_false, ↓reduceIte]
    using mode_fockAnnih_comp_fockCreate_add hT σ ρ (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr ℓ))

/-- Zero-energy edge field annihilation component `ψ_σ^{(0)}(x) = ∑_ℓ φ^{(0)}(ℓ; x) c_σ(ℓ)`. -/
noncomputable def edgeFieldAnnih (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (x : A ⊕ B) : Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
  ∑ ℓ : ChiralEdgeIndex hT, chiralEdgeZeroWave hT ℓ x • edgeZeroAnnih hT σ ℓ
/-- Zero-energy edge field creation component `ψ_σ^{(0)†}(x) = ∑_ℓ conj(φ^{(0)}(ℓ; x)) c_σ†(ℓ)`. -/
noncomputable def edgeFieldCreate (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (x : A ⊕ B) : Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
  ∑ ℓ : ChiralEdgeIndex hT, star (chiralEdgeZeroWave hT ℓ x) • edgeZeroCreate hT σ ℓ
/-- Bulk field annihilation `ψ̃_σ(x) = ∑_k φ^{(+)}(k; x) a_σ(k) + ∑_k φ^{(-)}(k; x) b_σ†(k)`. -/
noncomputable def bulkFieldAnnih (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (x : A ⊕ B) : Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
  (∑ k : B, chiralBulkPosWave hT k x • bulkPosAnnih hT σ k) +
    ∑ k : B, chiralBulkNegWave hT k x • bulkHoleCreate hT σ k
/-- Bulk field creation
`ψ̃_σ†(x) = ∑_k conj(φ^{(+)}(k; x)) a_σ†(k) + ∑_k conj(φ^{(-)}(k; x)) b_σ(k)`. -/
noncomputable def bulkFieldCreate (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (x : A ⊕ B) : Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
  (∑ k : B, star (chiralBulkPosWave hT k x) • bulkPosCreate hT σ k) +
    ∑ k : B, star (chiralBulkNegWave hT k x) • bulkHoleAnnih hT σ k
theorem edgeFieldAnnih_def (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (x : A ⊕ B) :
    edgeFieldAnnih hT σ x =
      ∑ ℓ : ChiralEdgeIndex hT, chiralEdgeZeroWave hT ℓ x • edgeZeroAnnih hT σ ℓ := (rfl)
theorem edgeFieldCreate_def (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (x : A ⊕ B) :
    edgeFieldCreate hT σ x =
      ∑ ℓ : ChiralEdgeIndex hT, star (chiralEdgeZeroWave hT ℓ x) • edgeZeroCreate hT σ ℓ := (rfl)
theorem bulkFieldAnnih_def (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (x : A ⊕ B) :
    bulkFieldAnnih hT σ x =
      (∑ k : B, chiralBulkPosWave hT k x • bulkPosAnnih hT σ k) +
        ∑ k : B, chiralBulkNegWave hT k x • bulkHoleCreate hT σ k := (rfl)
theorem bulkFieldCreate_def (hT : Function.Injective T.conjTranspose.mulVecLin) (σ : Fin 2)
    (x : A ⊕ B) :
    bulkFieldCreate hT σ x =
      (∑ k : B, star (chiralBulkPosWave hT k x) • bulkPosCreate hT σ k) +
        ∑ k : B, star (chiralBulkNegWave hT k x) • bulkHoleAnnih hT σ k := (rfl)

@[simp] theorem edgeFieldAnnih_inr (σ : Fin 2) (b : B) : edgeFieldAnnih hT σ (Sum.inr b) = 0 := by
  simp [edgeFieldAnnih]
@[simp] theorem edgeFieldCreate_inr (σ : Fin 2) (b : B) : edgeFieldCreate hT σ (Sum.inr b) = 0 := by
  simp [edgeFieldCreate]
@[simp] theorem adjoint_edgeFieldAnnih (σ : Fin 2) (x : A ⊕ B) :
    LinearMap.adjoint (edgeFieldAnnih hT σ x) = edgeFieldCreate hT σ x := by
  rw [edgeFieldAnnih, edgeFieldCreate, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smulₛₗ, adjoint_edgeZeroAnnih, RCLike.star_def]
@[simp] theorem adjoint_edgeFieldCreate (σ : Fin 2) (x : A ⊕ B) :
    LinearMap.adjoint (edgeFieldCreate hT σ x) = edgeFieldAnnih hT σ x := by
  rw [← adjoint_edgeFieldAnnih, LinearMap.adjoint_adjoint]
@[simp] theorem adjoint_bulkFieldAnnih (σ : Fin 2) (x : A ⊕ B) :
    LinearMap.adjoint (bulkFieldAnnih hT σ x) = bulkFieldCreate hT σ x := by
  rw [bulkFieldAnnih, bulkFieldCreate, map_add, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
  · rw [map_smulₛₗ, adjoint_bulkPosAnnih, RCLike.star_def]
  · rw [map_smulₛₗ, adjoint_bulkHoleCreate, RCLike.star_def]
@[simp] theorem adjoint_bulkFieldCreate (σ : Fin 2) (x : A ⊕ B) :
    LinearMap.adjoint (bulkFieldCreate hT σ x) = bulkFieldAnnih hT σ x := by
  rw [← adjoint_bulkFieldAnnih, LinearMap.adjoint_adjoint]

/-- Exact Schrödinger-picture chiral mode decomposition `ψ_σ(x) = ψ_σ^{(0)}(x) + ψ̃_σ(x)`. -/
theorem fermionAnnih_eq_edgeFieldAnnih_add_bulkFieldAnnih (σ : Fin 2) (x : A ⊕ B) :
    fermionAnnih σ x = edgeFieldAnnih hT σ x + bulkFieldAnnih hT σ x := by
  have hm : fermionAnnih σ x =
      ∑ m : ChiralModeIndex hT, chiralModeWave hT m x • modeConjOp hT (fermionAnnih σ m) := by
    ext v; have hv := congrArg (chiralFockEquiv hT) (chiralFockEquiv_symm_fermionAnnih hT σ x v)
    rw [LinearIsometryEquiv.apply_symm_apply, map_sum] at hv; rw [hv, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, LinearMap.smul_apply, modeConjOp_apply]
  rw [hm]; change (∑ m : B ⊕ B ⊕ ChiralEdgeIndex hT,
      chiralModeWave hT m x • modeConjOp hT (fermionAnnih σ m)) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  dsimp only [chiralModeWave, edgeFieldAnnih, bulkFieldAnnih, bulkPosAnnih, bulkHoleCreate,
    edgeZeroAnnih]; abel
/-- Exact chiral mode decomposition `ψ_σ†(x) = ψ_σ^{(0)†}(x) + ψ̃_σ†(x)`. -/
theorem fermionCreate_eq_edgeFieldCreate_add_bulkFieldCreate (σ : Fin 2) (x : A ⊕ B) :
    fermionCreate σ x = edgeFieldCreate hT σ x + bulkFieldCreate hT σ x := by
  rw [← adjoint_fermionAnnih, fermionAnnih_eq_edgeFieldAnnih_add_bulkFieldAnnih hT, map_add,
    adjoint_edgeFieldAnnih, adjoint_bulkFieldAnnih]

/-- Filled Dirac-sea vacuum energy `E₀ = -2 ∑_{x, k} ω(k) ‖φ^{(-)}(k; x)‖²` of `H₀`. -/
noncomputable def vacuumEnergyE0 (hT : Function.Injective T.conjTranspose.mulVecLin) : ℝ :=
  -2 * ∑ x : A ⊕ B, ∑ k : B, chiralBulkFreq hT k * ‖chiralBulkNegWave hT k x‖ ^ 2
/-- By normalization of each `chiralBulkNegWave hT k`, `vacuumEnergyE0 hT = -2 ∑_k ω(k)`. -/
theorem vacuumEnergyE0_eq_neg_two_sum : vacuumEnergyE0 hT = -2 * ∑ k : B, chiralBulkFreq hT k := by
  rw [vacuumEnergyE0, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  have h1 := sum_star_chiralModeWave_mul hT
    (Sum.inr (Sum.inl k) : ChiralModeIndex hT) (Sum.inr (Sum.inl k))
  simp only [↓reduceIte] at h1
  have hre := congrArg Complex.re h1; rw [Complex.one_re, Complex.re_sum] at hre
  have hnorm : ∑ x : A ⊕ B, ‖chiralBulkNegWave hT k x‖ ^ 2 = 1 := by
    rw [← hre]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [chiralModeWave]
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm, mul_one]

/-- Normal-ordered mode diagonalization of `bipartiteTightBindingHam T`:
`H₀ = ∑_{k,σ} ω(k) (a_σ†(k) a_σ(k) + b_σ†(k) b_σ(k)) + E₀`. -/
theorem bipartiteTightBindingHam_eq_modeSum :
    bipartiteTightBindingHam T =
      (∑ k : B, ∑ σ : Fin 2, (chiralBulkFreq hT k : ℂ) •
        (bulkPosCreate hT σ k ∘ₗ bulkPosAnnih hT σ k +
          bulkHoleCreate hT σ k ∘ₗ bulkHoleAnnih hT σ k)) +
      (vacuumEnergyE0 hT : ℂ) • 1 := by
  classical
  have hB_ann (σ : Fin 2) (b : B) : fermionAnnih σ (Sum.inr b : A ⊕ B) =
      ∑ k : B, chiralBulkPosWave hT k (Sum.inr b) • (bulkPosAnnih hT σ k + bulkHoleCreate hT σ k) :=
    by
      rw [fermionAnnih_eq_edgeFieldAnnih_add_bulkFieldAnnih hT, edgeFieldAnnih_inr, zero_add,
        bulkFieldAnnih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [chiralBulkNegWave_inr, smul_add]
  have hB_cr (σ : Fin 2) (b : B) : fermionCreate σ (Sum.inr b : A ⊕ B) =
      ∑ k : B, star (chiralBulkPosWave hT k (Sum.inr b)) •
        (bulkPosCreate hT σ k + bulkHoleAnnih hT σ k) := by
    rw [← adjoint_fermionAnnih, hB_ann, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_smulₛₗ, RCLike.star_def]
  have hA_ann (σ : Fin 2) (b : B) : ∑ a : A, T b a • fermionAnnih σ (Sum.inl a : A ⊕ B) =
      ∑ k : B, ((chiralBulkFreq hT k : ℂ) * chiralBulkPosWave hT k (Sum.inr b)) •
        (bulkPosAnnih hT σ k - bulkHoleCreate hT σ k) := by
    have hsplit (a : A) : T b a • fermionAnnih σ (Sum.inl a : A ⊕ B) =
        (∑ ℓ : ChiralEdgeIndex hT, (T b a * chiralEdgeZeroWave hT ℓ (Sum.inl a)) •
          edgeZeroAnnih hT σ ℓ) +
        ∑ k : B, (T b a * chiralBulkPosWave hT k (Sum.inl a)) •
          (bulkPosAnnih hT σ k - bulkHoleCreate hT σ k) := by
      rw [fermionAnnih_eq_edgeFieldAnnih_add_bulkFieldAnnih hT, smul_add, edgeFieldAnnih,
        bulkFieldAnnih, Finset.smul_sum, smul_add, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
      · exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [chiralBulkNegWave_inl, neg_smul, smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg,
            ← smul_sub]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have he0 : (∑ a : A, ∑ ℓ : ChiralEdgeIndex hT,
        (T b a * chiralEdgeZeroWave hT ℓ (Sum.inl a)) • edgeZeroAnnih hT σ ℓ) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [← Finset.sum_smul]
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, zero_smul] using
        congrArg (· • edgeZeroAnnih hT σ ℓ) (congrFun (mulVec_chiralEdgeZeroWave hT ℓ) b)
    rw [he0, zero_add, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_smul]
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
      congrArg (· • (bulkPosAnnih hT σ k - bulkHoleCreate hT σ k))
        (congrFun (mulVec_chiralBulkPosWave_inl hT k) b)
  have hA_cr (σ : Fin 2) (b : B) : ∑ a : A, star (T b a) • fermionCreate σ (Sum.inl a : A ⊕ B) =
      ∑ k : B, ((chiralBulkFreq hT k : ℂ) * star (chiralBulkPosWave hT k (Sum.inr b))) •
        (bulkPosCreate hT σ k - bulkHoleAnnih hT σ k) := by
    have hadj := congrArg LinearMap.adjoint (hA_ann σ b)
    simp only [map_sum, map_smulₛₗ, adjoint_fermionAnnih, map_sub, adjoint_bulkPosAnnih,
      adjoint_bulkHoleCreate, map_mul, Complex.conj_ofReal] at hadj; exact hadj
  have hbi_comp (f g : B → Module.End ℂ (SpinFermionFock (A ⊕ B))) (c d : B → ℂ) :
      (∑ k', c k' • f k') ∘ₗ (∑ k, d k • g k) = ∑ k', ∑ k, (c k' * d k) • (f k' ∘ₗ g k) := by
    ext v; simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
      map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  have hrew : bipartiteTightBindingHam T = ∑ σ : Fin 2, ∑ b : B,
      (fermionCreate σ (Sum.inr b) ∘ₗ (∑ a : A, T b a • fermionAnnih σ (Sum.inl a)) +
        (∑ a : A, star (T b a) • fermionCreate σ (Sum.inl a)) ∘ₗ fermionAnnih σ (Sum.inr b)) := by
    rw [bipartiteTightBindingHam_def, Finset.sum_comm]; simp_rw [spinHopping_def]
    trans (∑ b : B, ∑ σ : Fin 2, ∑ a : A,
      (T b a • (fermionCreate σ (Sum.inr b) ∘ₗ fermionAnnih σ (Sum.inl a)) +
        star (T b a) • (fermionCreate σ (Sum.inl a) ∘ₗ fermionAnnih σ (Sum.inr b))))
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ext v; simp [Finset.sum_add_distrib, LinearMap.sum_apply, map_sum, map_smul]
  rw [hrew]
  have hspin (σ : Fin 2) : (∑ b : B,
      (fermionCreate σ (Sum.inr b) ∘ₗ (∑ a : A, T b a • fermionAnnih σ (Sum.inl a)) +
        (∑ a : A, star (T b a) • fermionCreate σ (Sum.inl a)) ∘ₗ fermionAnnih σ (Sum.inr b))) =
      (∑ k : B, (chiralBulkFreq hT k : ℂ) •
        (bulkPosCreate hT σ k ∘ₗ bulkPosAnnih hT σ k +
          bulkHoleCreate hT σ k ∘ₗ bulkHoleAnnih hT σ k)) -
        (∑ k : B, (chiralBulkFreq hT k : ℂ)) • 1 := by
    let M (k' k : B) : Module.End ℂ (SpinFermionFock (A ⊕ B)) :=
      (chiralBulkFreq hT k : ℂ) • ((bulkPosCreate hT σ k' + bulkHoleAnnih hT σ k') ∘ₗ
        (bulkPosAnnih hT σ k - bulkHoleCreate hT σ k)) +
      (chiralBulkFreq hT k' : ℂ) • ((bulkPosCreate hT σ k' - bulkHoleAnnih hT σ k') ∘ₗ
        (bulkPosAnnih hT σ k + bulkHoleCreate hT σ k))
    have hb_exp (b : B) :
        fermionCreate σ (Sum.inr b) ∘ₗ (∑ a : A, T b a • fermionAnnih σ (Sum.inl a)) +
          (∑ a : A, star (T b a) • fermionCreate σ (Sum.inl a)) ∘ₗ fermionAnnih σ (Sum.inr b) =
        ∑ k' : B, ∑ k : B,
          (star (chiralBulkPosWave hT k' (Sum.inr b)) * chiralBulkPosWave hT k (Sum.inr b)) •
            M k' k := by
      rw [hB_cr, hA_ann, hA_cr, hB_ann, hbi_comp, hbi_comp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k' _ ↦ (Finset.sum_add_distrib.symm).trans <|
        Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [M]; rw [smul_add, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
    simp_rw [hb_exp]
    have hcomm : (∑ b : B, ∑ k' : B, ∑ k : B,
        (star (chiralBulkPosWave hT k' (Sum.inr b)) * chiralBulkPosWave hT k (Sum.inr b)) •
          M k' k) =
        ∑ k' : B, ∑ k : B, ((2 : ℂ)⁻¹ * if k' = k then 1 else 0) • M k' k := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_smul, sum_star_chiralPosWave_inr]
    rw [hcomm]
    have hrow (k' : B) : (∑ k : B, ((2 : ℂ)⁻¹ * if k' = k then 1 else 0) • M k' k) =
        (chiralBulkFreq hT k' : ℂ) • (bulkPosCreate hT σ k' ∘ₗ bulkPosAnnih hT σ k' +
          bulkHoleCreate hT σ k' ∘ₗ bulkHoleAnnih hT σ k') - (chiralBulkFreq hT k' : ℂ) • 1 := by
      rw [Finset.sum_eq_single k']
      · simp only [↓reduceIte, mul_one]; dsimp only [M]; rw [← smul_add, smul_comm]
        have halg : (bulkPosCreate hT σ k' + bulkHoleAnnih hT σ k') ∘ₗ
              (bulkPosAnnih hT σ k' - bulkHoleCreate hT σ k') +
            (bulkPosCreate hT σ k' - bulkHoleAnnih hT σ k') ∘ₗ
              (bulkPosAnnih hT σ k' + bulkHoleCreate hT σ k') =
            (2 : ℂ) • (bulkPosCreate hT σ k' ∘ₗ bulkPosAnnih hT σ k' -
              bulkHoleAnnih hT σ k' ∘ₗ bulkHoleCreate hT σ k') := by
          rw [two_smul]; ext v
          simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add,
            map_sub]; abel
        have hcar := bulkHoleAnnih_comp_bulkHoleCreate_add hT σ σ k' k'
        simp only [and_self, ↓reduceIte] at hcar
        rw [halg, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (OfNat.ofNat_ne_zero 2), mul_one,
          eq_sub_of_add_eq hcar, sub_sub_eq_add_sub, smul_sub]
      · intro k _ hk; simp [hk.symm]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.sum_smul]
  simp_rw [hspin, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), sub_eq_add_neg]; congr 1
  rw [Fin.sum_univ_two, ← add_smul, vacuumEnergyE0_eq_neg_two_sum, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum, ← neg_smul]; congr 1; ring

private lemma lie_sum_left {ι L M : Type*} [LieRing L] [AddCommGroup M] [LieRingModule L M]
    (s : Finset ι) (f : ι → L) (x : M) : ⁅∑ i ∈ s, f i, x⁆ = ∑ i ∈ s, ⁅f i, x⁆ := by
  classical
  exact Finset.induction_on s (by simp) fun i t hi ih ↦ by
    rw [Finset.sum_insert hi, add_lie, ih, Finset.sum_insert hi]

private lemma mode_lie_bilinear_annih_of_ne {m₁ m₂ m₃ : ChiralModeIndex hT}
    (h13 : m₁ ≠ m₃) (h23 : m₂ ≠ m₃) (τ σ : Fin 2) :
    ⁅modeConjOp hT (fermionCreate τ m₁) ∘ₗ modeConjOp hT (fermionAnnih τ m₂),
      modeConjOp hT (fermionAnnih σ m₃)⁆ = 0 ∧
    ⁅modeConjOp hT (fermionAnnih τ m₁) ∘ₗ modeConjOp hT (fermionCreate τ m₂),
      modeConjOp hT (fermionAnnih σ m₃)⁆ = 0 := by
  classical
  have hca {m : ChiralModeIndex hT} (hm : m ≠ m₃) :
      modeConjOp hT (fermionCreate τ m) ∘ₗ modeConjOp hT (fermionAnnih σ m₃) =
        -(modeConjOp hT (fermionAnnih σ m₃) ∘ₗ modeConjOp hT (fermionCreate τ m)) := by
    have h := mode_fockAnnih_comp_fockCreate_add hT σ τ m₃ m
    rw [ite_eq_right_iff.mpr fun hc ↦ (hm hc.2.symm).elim] at h
    exact eq_neg_of_add_eq_zero_right h
  have haa (m : ChiralModeIndex hT) :
      modeConjOp hT (fermionAnnih τ m) ∘ₗ modeConjOp hT (fermionAnnih σ m₃) =
        -(modeConjOp hT (fermionAnnih σ m₃) ∘ₗ modeConjOp hT (fermionAnnih τ m)) := by
    rw [← modeConjOp_comp, ← modeConjOp_comp, ← map_neg]
    exact congrArg (modeConjOp hT) (LinearMap.ext fun w ↦
      eq_neg_of_add_eq_zero_left (fermionAnnih_fermionAnnih_add τ σ m m₃ w))
  exact ⟨by rw [Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, haa m₂, LinearMap.comp_neg, ← LinearMap.comp_assoc, hca h13,
      LinearMap.neg_comp, neg_neg, LinearMap.comp_assoc, sub_self],
    by rw [Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, hca h23, LinearMap.comp_neg, ← LinearMap.comp_assoc, haa m₁,
      LinearMap.neg_comp, neg_neg, LinearMap.comp_assoc, sub_self]⟩

/-- Zero-energy edge annihilation operators commute with `bipartiteTightBindingHam T`. -/
@[simp] theorem lie_bipartiteTightBindingHam_edgeZeroAnnih (σ : Fin 2) (ℓ : ChiralEdgeIndex hT) :
    ⁅bipartiteTightBindingHam T, edgeZeroAnnih hT σ ℓ⁆ = 0 := by
  have h1 : ⁅(1 : Module.End ℂ (SpinFermionFock (A ⊕ B))), edgeZeroAnnih hT σ ℓ⁆ = 0 := by
    rw [Ring.lie_def, one_mul, mul_one, sub_self]
  rw [bipartiteTightBindingHam_eq_modeSum hT, add_lie, smul_lie, h1, smul_zero, add_zero,
    lie_sum_left]
  refine Finset.sum_eq_zero fun k _ ↦ (lie_sum_left _ _ _).trans <| Finset.sum_eq_zero fun τ _ ↦ ?_
  rw [smul_lie, add_lie]
  have hp := (mode_lie_bilinear_annih_of_ne hT (m₁ := Sum.inl k) (m₂ := Sum.inl k)
    (m₃ := Sum.inr (Sum.inr ℓ)) (by simp) (by simp) τ σ).1
  have hh := (mode_lie_bilinear_annih_of_ne hT (m₁ := Sum.inr (Sum.inl k))
    (m₂ := Sum.inr (Sum.inl k)) (m₃ := Sum.inr (Sum.inr ℓ)) (by simp) (by simp) τ σ).2
  change _ • (⁅bulkPosCreate hT τ k ∘ₗ bulkPosAnnih hT τ k, edgeZeroAnnih hT σ ℓ⁆ +
    ⁅bulkHoleCreate hT τ k ∘ₗ bulkHoleAnnih hT τ k, edgeZeroAnnih hT σ ℓ⁆) = 0
  rw [bulkPosCreate, bulkPosAnnih, bulkHoleCreate, bulkHoleAnnih, edgeZeroAnnih, hp, hh, add_zero,
    smul_zero]

/-- Zero-energy edge creation operators commute with `bipartiteTightBindingHam T`. -/
@[simp] theorem lie_bipartiteTightBindingHam_edgeZeroCreate (σ : Fin 2) (ℓ : ChiralEdgeIndex hT) :
    ⁅bipartiteTightBindingHam T, edgeZeroCreate hT σ ℓ⁆ = 0 := by
  have hadj := congrArg LinearMap.adjoint (lie_bipartiteTightBindingHam_edgeZeroAnnih hT σ ℓ)
  rw [Ring.lie_def, map_sub, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.adjoint_comp, LinearMap.adjoint_comp, adjoint_bipartiteTightBindingHam,
    adjoint_edgeZeroAnnih, map_zero, sub_eq_zero] at hadj
  rw [Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp, hadj.symm, sub_self]

private def edgeModeEmb : Fin 2 × ChiralEdgeIndex hT ↪ Fin 2 × ChiralModeIndex hT :=
  ⟨fun p ↦ (p.1, Sum.inr (Sum.inr p.2)), by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl⟩
private def seaModeEmb (hT : Function.Injective T.conjTranspose.mulVecLin) :
    Fin 2 × B ↪ Fin 2 × ChiralModeIndex hT :=
  ⟨fun p ↦ (p.1, Sum.inr (Sum.inl p.2)), by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl⟩
private def diracSeaMapSet (s : Finset (Fin 2 × ChiralEdgeIndex hT)) :
    Finset (Fin 2 × ChiralModeIndex hT) :=
  (s.map (edgeModeEmb hT)).disjUnion (Finset.univ.map (seaModeEmb hT)) (by
    rw [Finset.disjoint_left]; intro q h1 h2; rw [Finset.mem_map] at h1 h2
    rcases h1 with ⟨⟨_, _⟩, _, rfl⟩; rcases h2 with ⟨⟨_, _⟩, _, hc⟩; cases hc)
private lemma edgeModeEmb_mem_diracSeaMapSet (s : Finset (Fin 2 × ChiralEdgeIndex hT))
    (p : Fin 2 × ChiralEdgeIndex hT) : edgeModeEmb hT p ∈ diracSeaMapSet hT s ↔ p ∈ s := by
  rw [diracSeaMapSet, Finset.mem_disjUnion, Finset.mem_map', Finset.mem_map]
  refine ⟨fun h ↦ ?_, Or.inl⟩; rcases h with h | ⟨⟨_, _⟩, _, hc⟩; exacts [h, by cases hc]
private lemma diracSeaMapSet_injective : Function.Injective (diracSeaMapSet hT) := fun s₁ s₂ h ↦ by
  ext p; rw [← edgeModeEmb_mem_diracSeaMapSet hT s₁, h, edgeModeEmb_mem_diracSeaMapSet]
private def modeSplitEquiv :
    (Fin 2 × ChiralModeIndex hT) ≃ (Fin 2 × ChiralEdgeIndex hT) ⊕ (Fin 2 × (B ⊕ B)) where
  toFun
    | (σ, Sum.inl k) => Sum.inr (σ, Sum.inl k)
    | (σ, Sum.inr (Sum.inl k)) => Sum.inr (σ, Sum.inr k)
    | (σ, Sum.inr (Sum.inr ℓ)) => Sum.inl (σ, ℓ)
  invFun
    | Sum.inl (σ, ℓ) => (σ, Sum.inr (Sum.inr ℓ))
    | Sum.inr (σ, Sum.inl k) => (σ, Sum.inl k)
    | Sum.inr (σ, Sum.inr k) => (σ, Sum.inr (Sum.inl k))
  left_inv p := by rcases p with ⟨_, _ | _ | _⟩ <;> rfl
  right_inv q := by rcases q with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> rfl
private lemma modeSplitEquiv_edge (p : Fin 2 × ChiralEdgeIndex hT) :
    modeSplitEquiv hT (edgeModeEmb hT p) = Sum.inl p := rfl
private lemma modeSplitEquiv_sea (r : Fin 2 × B) :
    modeSplitEquiv hT (seaModeEmb hT r) = Sum.inr (r.1, Sum.inr r.2) := rfl
private noncomputable def modeFinEquiv : (Fin 2 × ChiralModeIndex hT) ≃
    Fin (Fintype.card (Fin 2 × ChiralEdgeIndex hT) + Fintype.card (Fin 2 × (B ⊕ B))) :=
  (modeSplitEquiv hT).trans (((Fintype.equivFin _).sumCongr (Fintype.equivFin _)).trans
    finSumFinEquiv)
@[instance_reducible] private noncomputable def edgeLinOrd :
    LinearOrder (Fin 2 × ChiralEdgeIndex hT) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
@[instance_reducible] private noncomputable def modeLinOrd :
    LinearOrder (Fin 2 × ChiralModeIndex hT) :=
  LinearOrder.lift' (modeFinEquiv hT) (modeFinEquiv hT).injective

section DiracSeaOrder
attribute [local instance] edgeLinOrd modeLinOrd
private lemma card_filter_lt_diracSeaMapSet (s : Finset (Fin 2 × ChiralEdgeIndex hT))
    (p : Fin 2 × ChiralEdgeIndex hT) :
    ((diracSeaMapSet hT s).filter (· < edgeModeEmb hT p)).card = (s.filter (· < p)).card := by
  have hlt (q : Fin 2 × ChiralEdgeIndex hT) : edgeModeEmb hT q < edgeModeEmb hT p ↔ q < p := by
    change (modeFinEquiv hT (edgeModeEmb hT q)).val < (modeFinEquiv hT (edgeModeEmb hT p)).val ↔
      (Fintype.equivFin _ q).val < (Fintype.equivFin _ p).val
    simp [modeFinEquiv, modeSplitEquiv_edge]
  have hsea (r : Fin 2 × B) : ¬(seaModeEmb hT r < edgeModeEmb hT p) := by
    change ¬((modeFinEquiv hT (seaModeEmb hT r)).val < (modeFinEquiv hT (edgeModeEmb hT p)).val)
    simp only [modeFinEquiv, Equiv.trans_apply, modeSplitEquiv_sea, modeSplitEquiv_edge,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]; omega
  have hflt : (diracSeaMapSet hT s).filter (· < edgeModeEmb hT p) =
      (s.filter (· < p)).map (edgeModeEmb hT) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_map, diracSeaMapSet, Finset.mem_disjUnion,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun ⟨q', hq', heq⟩ ↦ ⟨q', ⟨hq', (hlt q').mp (heq ▸ h2)⟩, heq⟩)
        fun ⟨r, hr⟩ ↦ (hsea r (hr ▸ h2)).elim,
      fun ⟨q', ⟨hq', hlt'⟩, heq⟩ ↦ ⟨Or.inl ⟨q', hq', heq⟩, heq ▸ (hlt q').mpr hlt'⟩⟩
  rw [hflt, Finset.card_map]
private noncomputable def diracSeaLinearMap :
    FermionFock (Fin 2 × ChiralEdgeIndex hT) →ₗ[ℂ] FermionFock (Fin 2 × ChiralModeIndex hT) :=
  (fockBasis (Fin 2 × ChiralEdgeIndex hT)).toBasis.constr ℂ
    fun s ↦ fockBasis (Fin 2 × ChiralModeIndex hT) (diracSeaMapSet hT s)
private lemma diracSeaLinearMap_fockBasis (s : Finset (Fin 2 × ChiralEdgeIndex hT)) :
    diracSeaLinearMap hT (fockBasis (Fin 2 × ChiralEdgeIndex hT) s) =
      fockBasis (Fin 2 × ChiralModeIndex hT) (diracSeaMapSet hT s) := by
  simpa only [diracSeaLinearMap, OrthonormalBasis.coe_toBasis] using
    (fockBasis (Fin 2 × ChiralEdgeIndex hT)).toBasis.constr_basis ℂ
      (fun t ↦ fockBasis (Fin 2 × ChiralModeIndex hT) (diracSeaMapSet hT t)) s
private noncomputable def diracSeaEmbedAux :
    FermionFock (Fin 2 × ChiralEdgeIndex hT) →ₗᵢ[ℂ] FermionFock (Fin 2 × ChiralModeIndex hT) :=
  (diracSeaLinearMap hT).isometryOfInner fun u v ↦ by
    classical
    conv_lhs => rw [← (fockBasis (Fin 2 × ChiralEdgeIndex hT)).sum_repr' u,
      ← (fockBasis (Fin 2 × ChiralEdgeIndex hT)).sum_repr' v]
    conv_rhs => rw [← (fockBasis (Fin 2 × ChiralEdgeIndex hT)).sum_repr' u,
      ← (fockBasis (Fin 2 × ChiralEdgeIndex hT)).sum_repr' v]
    simp only [map_sum, map_smul, diracSeaLinearMap_fockBasis, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, OrthonormalBasis.inner_eq_ite,
      (diracSeaMapSet_injective hT).eq_iff]
private lemma diracSeaEmbedAux_fockBasis (s : Finset (Fin 2 × ChiralEdgeIndex hT)) :
    diracSeaEmbedAux hT (fockBasis (Fin 2 × ChiralEdgeIndex hT) s) =
      fockBasis (Fin 2 × ChiralModeIndex hT) (diracSeaMapSet hT s) :=
  diracSeaLinearMap_fockBasis hT s
private lemma diracSeaEmbedAux_bulkPosAnnih (σ : Fin 2) (k : B)
    (γ : FermionFock (Fin 2 × ChiralEdgeIndex hT)) :
    fockAnnih (σ, (Sum.inl k : ChiralModeIndex hT)) (diracSeaEmbedAux hT γ) = 0 := by
  rw [← (fockBasis (Fin 2 × ChiralEdgeIndex hT)).sum_repr' γ, map_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [map_smul, map_smul, diracSeaEmbedAux_fockBasis, fockAnnih_fockBasis,
    ite_eq_right_iff.mpr fun hmem ↦ ?_, smul_zero]
  simp only [diracSeaMapSet, Finset.mem_disjUnion, Finset.mem_map] at hmem
  rcases hmem with ⟨⟨_, _⟩, _, hc⟩ | ⟨⟨_, _⟩, _, hc⟩ <;> cases hc
private lemma diracSeaEmbedAux_bulkHoleAnnih (σ : Fin 2) (k : B)
    (γ : FermionFock (Fin 2 × ChiralEdgeIndex hT)) :
    fockCreate (σ, (Sum.inr (Sum.inl k) : ChiralModeIndex hT)) (diracSeaEmbedAux hT γ) = 0 := by
  rw [← (fockBasis (Fin 2 × ChiralEdgeIndex hT)).sum_repr' γ, map_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [map_smul, map_smul, diracSeaEmbedAux_fockBasis, fockCreate_fockBasis,
    ite_eq_left_iff.mpr fun hnot ↦ (hnot ?_).elim, smul_zero]
  exact Finset.mem_disjUnion.mpr (Or.inr (Finset.mem_map.mpr ⟨(σ, k), Finset.mem_univ _, rfl⟩))
private lemma diracSeaEmbedAux_edgeCreate (σ : Fin 2) (ℓ : ChiralEdgeIndex hT)
    (γ : FermionFock (Fin 2 × ChiralEdgeIndex hT)) :
    fockCreate (σ, (Sum.inr (Sum.inr ℓ) : ChiralModeIndex hT)) (diracSeaEmbedAux hT γ) =
      diracSeaEmbedAux hT (fockCreate (σ, ℓ) γ) := by
  let p : Fin 2 × ChiralEdgeIndex hT := (σ, ℓ)
  rw [← (fockBasis (Fin 2 × ChiralEdgeIndex hT)).sum_repr' γ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, diracSeaEmbedAux_fockBasis]
  change _ • fockCreate (edgeModeEmb hT p) _ = _ • diracSeaEmbedAux hT (fockCreate p _)
  rw [fockCreate_fockBasis, fockCreate_fockBasis]
  have hins : diracSeaMapSet hT (insert p s) = insert (edgeModeEmb hT p) (diracSeaMapSet hT s) := by
    ext q; simp [diracSeaMapSet, or_assoc]
  by_cases hp : p ∈ s
  · simp [hp, (edgeModeEmb_mem_diracSeaMapSet hT s p).mpr hp]
  · have hnp : edgeModeEmb hT p ∉ diracSeaMapSet hT s :=
      fun h ↦ hp ((edgeModeEmb_mem_diracSeaMapSet hT s p).mp h)
    simp only [hp, hnp, ↓reduceIte, Units.smul_def, map_zsmul, diracSeaEmbedAux_fockBasis, ← hins,
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
      card_filter_lt_diracSeaMapSet hT (insert p s) p]; convert rfl
private lemma diracSeaEmbedAux_edgeAnnih (σ : Fin 2) (ℓ : ChiralEdgeIndex hT)
    (γ : FermionFock (Fin 2 × ChiralEdgeIndex hT)) :
    fockAnnih (σ, (Sum.inr (Sum.inr ℓ) : ChiralModeIndex hT)) (diracSeaEmbedAux hT γ) =
      diracSeaEmbedAux hT (fockAnnih (σ, ℓ) γ) := by
  let p : Fin 2 × ChiralEdgeIndex hT := (σ, ℓ)
  rw [← (fockBasis (Fin 2 × ChiralEdgeIndex hT)).sum_repr' γ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, diracSeaEmbedAux_fockBasis]
  change _ • fockAnnih (edgeModeEmb hT p) _ = _ • diracSeaEmbedAux hT (fockAnnih p _)
  rw [fockAnnih_fockBasis, fockAnnih_fockBasis]
  by_cases hp : p ∈ s
  · have hmp := (edgeModeEmb_mem_diracSeaMapSet hT s p).mpr hp
    have herase : (diracSeaMapSet hT s).erase (edgeModeEmb hT p) =
        diracSeaMapSet hT (s.erase p) := by
      ext q; simp only [Finset.mem_erase, diracSeaMapSet, Finset.mem_disjUnion, Finset.mem_map]
      refine ⟨fun ⟨hne, h1⟩ ↦ ?_, fun h1 ↦ ?_⟩
      · rcases h1 with ⟨q', hq', rfl⟩ | hsea
        · exact Or.inl ⟨q', ⟨fun h ↦ hne (congrArg _ h), hq'⟩, rfl⟩
        · exact Or.inr hsea
      · rcases h1 with ⟨q', ⟨hne, hq'⟩, rfl⟩ | ⟨⟨τ, k⟩, hm, rfl⟩
        · exact ⟨fun h ↦ hne ((edgeModeEmb hT).injective h), Or.inl ⟨q', hq', rfl⟩⟩
        · exact And.intro (fun h ↦ by cases h) (Or.inr ⟨(τ, k), hm, rfl⟩)
    simp only [hp, hmp, ↓reduceIte, Units.smul_def, map_zsmul, diracSeaEmbedAux_fockBasis, herase,
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
      card_filter_lt_diracSeaMapSet hT s p]; convert rfl
  · simp [hp, show edgeModeEmb hT p ∉ diracSeaMapSet hT s from
      fun h ↦ hp ((edgeModeEmb_mem_diracSeaMapSet hT s p).mp h)]
end DiracSeaOrder

/-- Isometric embedding `γ ↦ |0⟩_bulk ⊗ |γ⟩` of `SpinFermionFock (ChiralEdgeIndex hT)` into
`SpinFermionFock (A ⊕ B)` with filled negative-energy Dirac sea. -/
noncomputable def gammaStateEmbed :
    SpinFermionFock (ChiralEdgeIndex hT) →ₗᵢ[ℂ] SpinFermionFock (A ⊕ B) :=
  (chiralFockEquiv hT).toLinearIsometry.comp (diracSeaEmbedAux hT)

private lemma modeConjOp_gammaStateEmbed (L : Module.End ℂ (SpinFermionFock (ChiralModeIndex hT)))
    (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    modeConjOp hT L (gammaStateEmbed hT γ) = chiralFockEquiv hT (L (diracSeaEmbedAux hT γ)) := by
  let u : SpinFermionFock (ChiralModeIndex hT) := diracSeaEmbedAux hT γ
  change chiralFockEquiv hT (L ((chiralFockEquiv hT).symm (chiralFockEquiv hT u))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

@[simp] theorem bulkPosAnnih_gammaStateEmbed (σ : Fin 2) (k : B)
    (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    bulkPosAnnih hT σ k (gammaStateEmbed hT γ) = 0 := by
  rw [bulkPosAnnih, modeConjOp_gammaStateEmbed, fermionAnnih_def]
  exact (congrArg (chiralFockEquiv hT) (diracSeaEmbedAux_bulkPosAnnih hT σ k γ)).trans (map_zero _)
@[simp] theorem bulkHoleAnnih_gammaStateEmbed (σ : Fin 2) (k : B)
    (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    bulkHoleAnnih hT σ k (gammaStateEmbed hT γ) = 0 := by
  rw [bulkHoleAnnih, modeConjOp_gammaStateEmbed, fermionCreate_def]
  exact (congrArg (chiralFockEquiv hT) (diracSeaEmbedAux_bulkHoleAnnih hT σ k γ)).trans (map_zero _)
@[simp] theorem edgeZeroCreate_gammaStateEmbed (σ : Fin 2) (ℓ : ChiralEdgeIndex hT)
    (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    edgeZeroCreate hT σ ℓ (gammaStateEmbed hT γ) = gammaStateEmbed hT (fermionCreate σ ℓ γ) := by
  rw [edgeZeroCreate, modeConjOp_gammaStateEmbed, fermionCreate_def, fermionCreate_def]
  exact congrArg (chiralFockEquiv hT) (diracSeaEmbedAux_edgeCreate hT σ ℓ γ)
@[simp] theorem edgeZeroAnnih_gammaStateEmbed (σ : Fin 2) (ℓ : ChiralEdgeIndex hT)
    (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    edgeZeroAnnih hT σ ℓ (gammaStateEmbed hT γ) = gammaStateEmbed hT (fermionAnnih σ ℓ γ) := by
  rw [edgeZeroAnnih, modeConjOp_gammaStateEmbed, fermionAnnih_def, fermionAnnih_def]
  exact congrArg (chiralFockEquiv hT) (diracSeaEmbedAux_edgeAnnih hT σ ℓ γ)
/-- Every `γ`-state is an eigenstate of `bipartiteTightBindingHam T` with eigenvalue `E₀`. -/
@[simp] theorem bipartiteTightBindingHam_gammaStateEmbed
    (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    bipartiteTightBindingHam T (gammaStateEmbed hT γ) =
      (vacuumEnergyE0 hT : ℂ) • gammaStateEmbed hT γ := by
  rw [bipartiteTightBindingHam_eq_modeSum hT, LinearMap.add_apply, LinearMap.sum_apply]
  have hzero : (∑ k : B, (∑ σ : Fin 2, (chiralBulkFreq hT k : ℂ) •
      (bulkPosCreate hT σ k ∘ₗ bulkPosAnnih hT σ k +
        bulkHoleCreate hT σ k ∘ₗ bulkHoleAnnih hT σ k)) (gammaStateEmbed hT γ)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ (LinearMap.sum_apply _ _ _).trans <|
      Finset.sum_eq_zero fun σ _ ↦ by simp
  rw [hzero, zero_add, LinearMap.smul_apply, one_apply_eq_self]
/-- Tight-binding matrix elements in the `γ`-subspace equal `E₀ ⟪γ, γ'⟫`. -/
theorem bipartiteTightBindingHam_gamma_inner (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT γ, bipartiteTightBindingHam T (gammaStateEmbed hT γ')⟫_ℂ =
      (vacuumEnergyE0 hT : ℂ) * ⟪γ, γ'⟫_ℂ := by
  rw [bipartiteTightBindingHam_gammaStateEmbed, inner_smul_right,
    (gammaStateEmbed hT).inner_map_map]

end ModeDefs
end ChiralFockModes

end Papers.arxiv_2211_09282
