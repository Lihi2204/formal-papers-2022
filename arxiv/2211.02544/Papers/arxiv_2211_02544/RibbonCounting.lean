module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Kronecker coefficients from algebras of bi-partite ribbon graphs", arXiv:2211.02544 (v2),
   https://arxiv.org/abs/2211.02544, DOI: https://doi.org/10.1140/epjs/s11734-023-00850-4.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.Combinatorics.PermutationTriple.Basic
public import TauCeti.Combinatorics.RibbonGraph.Classification
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
import TauCeti.GroupTheory.GroupAction.Burnside
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Counting of bipartite ribbon graphs and rank-3 tensor observables

This file formalizes the counting of rank-3 complex tensor model invariants as isomorphism
classes of bipartite ribbon graphs (`arXiv:2211.02544v2`, Section 3.1 and Figure 1).

## Main definitions

- `Papers.arxiv_2211_02544.instSMulTensorTriple` and
  `Papers.arxiv_2211_02544.instMulActionTensorTriple`: the left-right relabeling action of
  `Sₙ × Sₙ` on permutation triples `(σ₁, σ₂, σ₃) ∈ Sₙ³`.
- `Papers.arxiv_2211_02544.tensorContractionEquivGaugeFixed`,
  `Papers.arxiv_2211_02544.gaugeFixedEquivPermutationTripleIsoClass`,
  `Papers.arxiv_2211_02544.tensorContractionEquivPermutationTripleIsoClass`, and
  `Papers.arxiv_2211_02544.tensorContractionEquivBipartiteRibbonGraph`: the gauge-fixing
  bijection (`σ₃ = 1`) identifying contraction orbits with diagonal conjugation classes on
  `Sₙ × Sₙ`, isomorphism classes of `TauCeti.PermutationTriple`, and isomorphism classes of
  `TauCeti.BipartiteRibbonGraph` with `n` edges.
- `Papers.arxiv_2211_02544.ribCount`: the count of isomorphism classes of bipartite ribbon
  graphs with `n` edges.
- `Papers.arxiv_2211_02544.symFactor`: the partition symmetry factor
  `∏ i ∈ Icc 1 n, i ^ (p.parts.count i) * (p.parts.count i)!`.

## Main results

- `Papers.arxiv_2211_02544.symFactor_eq_zPart`: identification of `symFactor` with
  `TauCeti.zPart`.
- `Papers.arxiv_2211_02544.ribCount_eq_sum_symFactor`: Burnside's lemma formula expressing
  `ribCount n` as the sum of symmetry factors over all partitions of `n`.
- `Papers.arxiv_2211_02544.ribCount_eq_sum_spechtKroneckerCoeff_sq`: the sum-of-squares
  identity expressing `ribCount n` as `∑ R₁ R₂ R₃ ⊢ n, g(R₁, R₂, R₃)^2`.
-/

public section

namespace Papers.arxiv_2211_02544

open Equiv MulAction
open scoped Nat

/-! ### Left-right relabeling of tensor contractions and gauge fixing -/

/-- Left-right relabeling scalar action of `Sₙ × Sₙ` on triples `(σ₁, σ₂, σ₃) ∈ Sₙ³`
modeling contractions of `n` rank-3 tensors and `n` conjugate tensors. -/
scoped instance instSMulTensorTriple (n : ℕ) :
    SMul (Perm (Fin n) × Perm (Fin n)) (Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) where
  smul γ σ := (γ.1 * σ.1 * γ.2⁻¹, γ.1 * σ.2.1 * γ.2⁻¹, γ.1 * σ.2.2 * γ.2⁻¹)

@[scoped simp]
theorem tensorTriple_smul_apply (n : ℕ) (γL γR σ₁ σ₂ σ₃ : Perm (Fin n)) :
    (γL, γR) • (σ₁, σ₂, σ₃) = (γL * σ₁ * γR⁻¹, γL * σ₂ * γR⁻¹, γL * σ₃ * γR⁻¹) :=
  (rfl)

/-- The left-right relabeling action of `Sₙ × Sₙ` on `Sₙ³` satisfies the group action
axioms. -/
scoped instance instMulActionTensorTriple (n : ℕ) :
    MulAction (Perm (Fin n) × Perm (Fin n))
      (Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) where
  one_smul σ := by
    rcases σ with ⟨σ₁, σ₂, σ₃⟩
    change ((1 : Perm (Fin n)), (1 : Perm (Fin n))) • (σ₁, σ₂, σ₃) = (σ₁, σ₂, σ₃)
    simp [tensorTriple_smul_apply]
  mul_smul γ γ' σ := by
    rcases γ with ⟨γL, γR⟩
    rcases γ' with ⟨γL', γR'⟩
    rcases σ with ⟨σ₁, σ₂, σ₃⟩
    change (γL * γL', γR * γR') • (σ₁, σ₂, σ₃) =
      (γL, γR) • ((γL', γR') • (σ₁, σ₂, σ₃))
    simp only [tensorTriple_smul_apply, mul_inv_rev, mul_assoc]

/-- Two permutation pairs lie in the same diagonal conjugation orbit of `ConjAct Sₙ` if and
only if one is obtained from the other by simultaneous conjugation by some `τ ∈ Sₙ`. -/
theorem gaugeFixed_orbitRel_iff (n : ℕ) (p q : Perm (Fin n) × Perm (Fin n)) :
    MulAction.orbitRel (ConjAct (Perm (Fin n))) (Perm (Fin n) × Perm (Fin n)) p q ↔
      ∃ τ : Perm (Fin n), (τ * q.1 * τ⁻¹, τ * q.2 * τ⁻¹) = p := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨ConjAct.ofConjAct g, ?_⟩
    simpa [Prod.smul_def, ConjAct.smul_def] using hg
  · rintro ⟨τ, hτ⟩
    refine ⟨ConjAct.toConjAct τ, ?_⟩
    simpa [Prod.smul_def, ConjAct.toConjAct_smul] using hτ

/-- Gauge fixing `σ₃ = 1` gives an explicit bijection between `(Sₙ × Sₙ)`-orbits of tensor
contraction triples in `Sₙ³` and diagonal conjugation orbits of pairs in `Sₙ × Sₙ`. -/
noncomputable def tensorContractionEquivGaugeFixed (n : ℕ) :
    MulAction.orbitRel.Quotient (Perm (Fin n) × Perm (Fin n))
        (Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) ≃
      MulAction.orbitRel.Quotient (ConjAct (Perm (Fin n)))
        (Perm (Fin n) × Perm (Fin n)) where
  toFun := Quotient.lift
    (fun σ ↦ Quotient.mk'' (σ.1 * σ.2.2⁻¹, σ.2.1 * σ.2.2⁻¹))
    fun σ σ' h ↦ by
      change MulAction.orbitRel (Perm (Fin n) × Perm (Fin n))
        (Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) σ σ' at h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
      rcases h with ⟨⟨γL, γR⟩, rfl⟩
      rcases σ' with ⟨σ₁, σ₂, σ₃⟩
      apply Quotient.sound'
      rw [gaugeFixed_orbitRel_iff]
      refine ⟨γL, ?_⟩
      simp only [tensorTriple_smul_apply]
      ext1 <;> group
  invFun := Quotient.lift
    (fun p ↦ Quotient.mk'' (p.1, p.2, (1 : Perm (Fin n))))
    fun p p' h ↦ by
      change MulAction.orbitRel (ConjAct (Perm (Fin n)))
        (Perm (Fin n) × Perm (Fin n)) p p' at h
      rw [gaugeFixed_orbitRel_iff] at h
      rcases h with ⟨τ, rfl⟩
      rcases p' with ⟨σ₁, σ₂⟩
      have heq : (τ * σ₁ * τ⁻¹, τ * σ₂ * τ⁻¹, (1 : Perm (Fin n))) =
          (τ, τ) • (σ₁, σ₂, (1 : Perm (Fin n))) := by
        simp [tensorTriple_smul_apply]
      rw [heq]
      exact MulAction.orbitRel.Quotient.quotient_smul_eq
  left_inv q := by
    refine Quotient.inductionOn' q fun ⟨σ₁, σ₂, σ₃⟩ ↦ ?_
    rw [Quotient.lift_mk, Quotient.lift_mk]
    have heq : (σ₁ * σ₃⁻¹, σ₂ * σ₃⁻¹, (1 : Perm (Fin n))) =
        ((1 : Perm (Fin n)), σ₃) • (σ₁, σ₂, σ₃) := by
      simp [tensorTriple_smul_apply]
    rw [heq]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  right_inv q := by
    refine Quotient.inductionOn' q fun ⟨σ₁, σ₂⟩ ↦ ?_
    simp

@[simp]
theorem tensorContractionEquivGaugeFixed_apply (n : ℕ) (σ₁ σ₂ σ₃ : Perm (Fin n)) :
    tensorContractionEquivGaugeFixed n (Quotient.mk'' (σ₁, σ₂, σ₃)) =
      Quotient.mk'' (σ₁ * σ₃⁻¹, σ₂ * σ₃⁻¹) :=
  (rfl)

@[simp]
theorem tensorContractionEquivGaugeFixed_symm_apply (n : ℕ) (σ₁ σ₂ : Perm (Fin n)) :
    (tensorContractionEquivGaugeFixed n).symm (Quotient.mk'' (σ₁, σ₂)) =
      Quotient.mk'' (σ₁, σ₂, (1 : Perm (Fin n))) :=
  (rfl)

/-- Diagonal conjugation orbits of permutation pairs are in bijection with isomorphism classes
of degree-`n` permutation triples. -/
noncomputable def gaugeFixedEquivPermutationTripleIsoClass (n : ℕ) :
    MulAction.orbitRel.Quotient (ConjAct (Perm (Fin n))) (Perm (Fin n) × Perm (Fin n)) ≃
      TauCeti.PermutationTriple.IsoClass n where
  toFun := Quotient.lift
    (fun p ↦ TauCeti.PermutationTriple.IsoClass.mk (TauCeti.PermutationTriple.ofTwo p.1 p.2))
    fun p p' h ↦ by
      change MulAction.orbitRel (ConjAct (Perm (Fin n)))
        (Perm (Fin n) × Perm (Fin n)) p p' at h
      rw [gaugeFixed_orbitRel_iff] at h
      rcases h with ⟨τ, rfl⟩
      rcases p' with ⟨σ₁, σ₂⟩
      rw [TauCeti.PermutationTriple.IsoClass.mk_eq_mk_iff]
      simpa [TauCeti.PermutationTriple.smul_ofTwo] using
        TauCeti.PermutationTriple.equivalent_smul τ (TauCeti.PermutationTriple.ofTwo σ₁ σ₂)
  invFun := TauCeti.PermutationTriple.IsoClass.lift
    (fun t ↦ Quotient.mk'' (t.σ0, t.σ1))
    fun t t' h ↦ by
      obtain ⟨τ, rfl⟩ := TauCeti.PermutationTriple.equivalent_iff_exists_smul_eq.mp h
      apply Quotient.sound'
      rw [gaugeFixed_orbitRel_iff]
      exact ⟨τ⁻¹, by simp [mul_assoc]⟩
  left_inv q := by
    refine Quotient.inductionOn' q fun ⟨σ₁, σ₂⟩ ↦ ?_
    simp
  right_inv c := by
    obtain ⟨t, rfl⟩ := TauCeti.PermutationTriple.IsoClass.mk_surjective c
    simp only [TauCeti.PermutationTriple.IsoClass.lift_mk]
    exact congrArg TauCeti.PermutationTriple.IsoClass.mk
      (TauCeti.PermutationTriple.ext_of_two rfl rfl)

@[simp]
theorem gaugeFixedEquivPermutationTripleIsoClass_apply (n : ℕ) (σ₁ σ₂ : Perm (Fin n)) :
    gaugeFixedEquivPermutationTripleIsoClass n (Quotient.mk'' (σ₁, σ₂)) =
      TauCeti.PermutationTriple.IsoClass.mk (TauCeti.PermutationTriple.ofTwo σ₁ σ₂) :=
  (rfl)

@[simp]
theorem gaugeFixedEquivPermutationTripleIsoClass_symm_apply (n : ℕ)
    (t : TauCeti.PermutationTriple n) :
    (gaugeFixedEquivPermutationTripleIsoClass n).symm
        (TauCeti.PermutationTriple.IsoClass.mk t) =
      Quotient.mk'' (t.σ0, t.σ1) := by
  rw [gaugeFixedEquivPermutationTripleIsoClass]
  exact TauCeti.PermutationTriple.IsoClass.lift_mk _ _ t

/-- Gauge fixing `σ₃ = 1` identifies `(Sₙ × Sₙ)`-orbits of rank-3 tensor contraction triples
directly with isomorphism classes of degree-`n` permutation triples. -/
noncomputable def tensorContractionEquivPermutationTripleIsoClass (n : ℕ) :
    MulAction.orbitRel.Quotient (Perm (Fin n) × Perm (Fin n))
        (Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) ≃
      TauCeti.PermutationTriple.IsoClass n :=
  (tensorContractionEquivGaugeFixed n).trans (gaugeFixedEquivPermutationTripleIsoClass n)

@[simp]
theorem tensorContractionEquivPermutationTripleIsoClass_apply (n : ℕ)
    (σ₁ σ₂ σ₃ : Perm (Fin n)) :
    tensorContractionEquivPermutationTripleIsoClass n (Quotient.mk'' (σ₁, σ₂, σ₃)) =
      TauCeti.PermutationTriple.IsoClass.mk
        (TauCeti.PermutationTriple.ofTwo (σ₁ * σ₃⁻¹) (σ₂ * σ₃⁻¹)) := by
  rw [tensorContractionEquivPermutationTripleIsoClass]
  simp

@[simp]
theorem tensorContractionEquivPermutationTripleIsoClass_symm_apply (n : ℕ)
    (t : TauCeti.PermutationTriple n) :
    (tensorContractionEquivPermutationTripleIsoClass n).symm
        (TauCeti.PermutationTriple.IsoClass.mk t) =
      Quotient.mk'' (t.σ0, t.σ1, (1 : Perm (Fin n))) := by
  rw [tensorContractionEquivPermutationTripleIsoClass]
  simp

/-- Canonical bijection between `(Sₙ × Sₙ)`-orbits of rank-3 tensor contraction triples
`(σ₁, σ₂, σ₃)` and isomorphism classes of bipartite ribbon graphs with `n` edges. -/
noncomputable def tensorContractionEquivBipartiteRibbonGraph (n : ℕ) :
    MulAction.orbitRel.Quotient (Perm (Fin n) × Perm (Fin n))
        (Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) ≃
      Quotient (TauCeti.BipartiteRibbonGraph.isoSetoid.{0} n) :=
  (tensorContractionEquivPermutationTripleIsoClass n).trans
    (TauCeti.BipartiteRibbonGraph.isoClassEquiv.{0} n).symm

@[simp]
theorem tensorContractionEquivBipartiteRibbonGraph_apply (n : ℕ)
    (σ₁ σ₂ σ₃ : Perm (Fin n)) :
    tensorContractionEquivBipartiteRibbonGraph n (Quotient.mk'' (σ₁, σ₂, σ₃)) =
      (TauCeti.BipartiteRibbonGraph.isoClassEquiv.{0} n).symm
        (TauCeti.PermutationTriple.IsoClass.mk
          (TauCeti.PermutationTriple.ofTwo (σ₁ * σ₃⁻¹) (σ₂ * σ₃⁻¹))) := by
  rw [tensorContractionEquivBipartiteRibbonGraph]
  simp

theorem tensorContractionEquivBipartiteRibbonGraph_symm_apply (n : ℕ)
    (Γ : {Γ : TauCeti.BipartiteRibbonGraph.{0} // Fintype.card Γ.E = n})
    (ν : Γ.1.E ≃ Fin n) :
    (tensorContractionEquivBipartiteRibbonGraph n).symm (Quotient.mk'' Γ) =
      Quotient.mk''
        ((Γ.1.toPermutationTriple ν).σ0, (Γ.1.toPermutationTriple ν).σ1,
          (1 : Perm (Fin n))) := by
  rw [tensorContractionEquivBipartiteRibbonGraph]
  simp [TauCeti.BipartiteRibbonGraph.isoClassEquiv_mk Γ ν]

@[simp]
theorem tensorContractionEquivBipartiteRibbonGraph_symm_apply_equivFinOfCardEq (n : ℕ)
    (Γ : {Γ : TauCeti.BipartiteRibbonGraph.{0} // Fintype.card Γ.E = n}) :
    (tensorContractionEquivBipartiteRibbonGraph n).symm (Quotient.mk'' Γ) =
      Quotient.mk''
        ((Γ.1.toPermutationTriple (Fintype.equivFinOfCardEq Γ.2)).σ0,
          (Γ.1.toPermutationTriple (Fintype.equivFinOfCardEq Γ.2)).σ1,
          (1 : Perm (Fin n))) :=
  tensorContractionEquivBipartiteRibbonGraph_symm_apply n Γ (Fintype.equivFinOfCardEq Γ.2)

/-! ### Orbit count, symmetry factors, and Burnside's lemma -/

/-- The number of isomorphism classes of bipartite ribbon graphs with `n` edges (equivalently,
of degree-`n` permutation triples or rank-3 tensor model observables of degree `n`). -/
noncomputable def ribCount (n : ℕ) : ℕ :=
  Nat.card (TauCeti.PermutationTriple.IsoClass n)

theorem ribCount_def (n : ℕ) :
    ribCount n = Nat.card (TauCeti.PermutationTriple.IsoClass n) :=
  (rfl)

/-- `ribCount n` equals the `Nat.card` of diagonal conjugation orbits in `Sₙ × Sₙ`. -/
theorem ribCount_eq_natCard_gaugeFixed (n : ℕ) :
    ribCount n =
      Nat.card (MulAction.orbitRel.Quotient (ConjAct (Perm (Fin n)))
        (Perm (Fin n) × Perm (Fin n))) := by
  rw [ribCount_def]
  exact Nat.card_congr (gaugeFixedEquivPermutationTripleIsoClass n).symm

/-- `ribCount n` equals the `Nat.card` of `(Sₙ × Sₙ)`-orbits of triples in `Sₙ³`. -/
theorem ribCount_eq_natCard_tensorContraction (n : ℕ) :
    ribCount n =
      Nat.card (MulAction.orbitRel.Quotient (Perm (Fin n) × Perm (Fin n))
        (Perm (Fin n) × Perm (Fin n) × Perm (Fin n))) := by
  rw [ribCount_def]
  exact Nat.card_congr (tensorContractionEquivPermutationTripleIsoClass n).symm

/-- `ribCount n` equals the `Nat.card` of isomorphism classes of bipartite ribbon graphs
with `n` edges. -/
theorem ribCount_eq_natCard_bipartiteRibbonGraph (n : ℕ) :
    ribCount n = Nat.card (Quotient (TauCeti.BipartiteRibbonGraph.isoSetoid.{0} n)) := by
  rw [ribCount_def]
  exact Nat.card_congr (TauCeti.BipartiteRibbonGraph.isoClassEquiv.{0} n).symm

/-- The symmetry factor `Sym(p) = ∏_{i=1}^n i^{p_i} p_i!` attached to a partition `p` of
`n`, where `p_i = p.parts.count i` is the multiplicity of part `i`. -/
def symFactor {n : ℕ} (p : n.Partition) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (p.parts.count i) * (p.parts.count i)!

theorem symFactor_def {n : ℕ} (p : n.Partition) :
    symFactor p = ∏ i ∈ Finset.Icc 1 n, i ^ (p.parts.count i) * (p.parts.count i)! :=
  (rfl)

/-- The partition symmetry factor `symFactor p` equals the centralizer size `TauCeti.zPart p`. -/
theorem symFactor_eq_zPart {n : ℕ} (p : n.Partition) : symFactor p = TauCeti.zPart p := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := by
    intro i hi
    have him : i ∈ p.parts := Multiset.mem_toFinset.mp hi
    have hpos : 0 < i := p.parts_pos him
    have hle : i ≤ n := by
      calc i ≤ p.parts.sum := Multiset.le_sum_of_mem him
        _ = n := p.parts_sum
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  rw [symFactor_def]
  exact (TauCeti.zPart_eq_prod_of_subset p hsub).symm

private lemma card_fixedBy_conjAct (n : ℕ) (τ : Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Perm (Fin n)) (ConjAct.toConjAct τ)) =
      TauCeti.zPart τ.partition := by
  have heq :
      MulAction.fixedBy (Perm (Fin n)) (ConjAct.toConjAct τ) =
        (Subgroup.centralizer ({τ} : Set (Perm (Fin n))) : Set (Perm (Fin n))) := by
    ext σ
    simp only [MulAction.mem_fixedBy, ConjAct.toConjAct_smul, SetLike.mem_coe,
      Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    rw [mul_inv_eq_iff_eq_mul, eq_comm]
  rw [heq, ← TauCeti.nat_card_centralizer_eq_zPart τ]
  rfl

/-- Burnside's lemma on the diagonal conjugation action gives
`n! * ribCount n = ∑ σ ∈ Sₙ, z(σ)^2`. -/
theorem factorial_mul_ribCount_eq_sum_zPart_sq (n : ℕ) :
    n ! * ribCount n = ∑ σ : Perm (Fin n), TauCeti.zPart σ.partition ^ 2 := by
  have hburn := TauCeti.sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group
    (G := ConjAct (Perm (Fin n))) (X := Perm (Fin n)) (Y := Perm (Fin n))
  rw [← ribCount_eq_natCard_gaugeFixed, Nat.card_eq_fintype_card (α := ConjAct (Perm (Fin n))),
    ConjAct.card, Fintype.card_perm, Fintype.card_fin, mul_comm (ribCount n) (n !)] at hburn
  rw [← hburn, ← Equiv.sum_comp ConjAct.toConjAct.toEquiv]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change Nat.card (MulAction.fixedBy (Perm (Fin n)) (ConjAct.toConjAct σ)) *
      Nat.card (MulAction.fixedBy (Perm (Fin n)) (ConjAct.toConjAct σ)) =
    TauCeti.zPart σ.partition ^ 2
  rw [card_fixedBy_conjAct, sq]

private def permPartitionFin (n : ℕ) (σ : Perm (Fin n)) : n.Partition :=
  Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n)) σ.partition

private lemma permPartitionFin_parts (n : ℕ) (σ : Perm (Fin n)) :
    (permPartitionFin n σ).parts = σ.partition.parts := by
  rw [permPartitionFin]
  exact TauCeti.parts_equivCast (Fintype.card_fin n) σ.partition

/-- **Burnside counting formula for bipartite ribbon graphs**: the number of isomorphism classes
of bipartite ribbon graphs with `n` edges equals the sum of the symmetry factors `symFactor p`
over all partitions `p ⊢ n`. -/
theorem ribCount_eq_sum_symFactor (n : ℕ) :
    ribCount n = ∑ p : n.Partition, symFactor p := by
  refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) ?_
  rw [factorial_mul_ribCount_eq_sum_zPart_sq]
  have hfib :
      ∑ σ : Perm (Fin n), TauCeti.zPart σ.partition ^ 2 =
        ∑ p : n.Partition, ∑ σ : {σ : Perm (Fin n) // permPartitionFin n σ = p},
          TauCeti.zPart σ.1.partition ^ 2 := by
    simpa [Fintype.sum_fiberwise] using
      (Fintype.sum_fiberwise (permPartitionFin n)
        (fun σ : Perm (Fin n) ↦ TauCeti.zPart σ.partition ^ 2)).symm
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hconst :
      ∀ σ : {σ : Perm (Fin n) // permPartitionFin n σ = p},
        TauCeti.zPart σ.1.partition ^ 2 = TauCeti.zPart p ^ 2 := by
    rintro ⟨σ, hσ⟩
    have hz : TauCeti.zPart σ.partition = TauCeti.zPart p :=
      TauCeti.zPart_congr
        ((permPartitionFin_parts n σ).symm.trans (congrArg Nat.Partition.parts hσ))
    rw [hz]
  rw [Finset.sum_congr rfl fun σ _ ↦ hconst σ, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card]
  have heq_sub :
      Nat.card {σ : Perm (Fin n) // permPartitionFin n σ = p} =
        Nat.card {σ : Perm (Fin n) // σ.partition.parts = p.parts} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    constructor
    · intro h
      rw [← permPartitionFin_parts n σ, h]
    · intro h
      exact Nat.Partition.ext ((permPartitionFin_parts n σ).trans h)
  rw [heq_sub, ← symFactor_eq_zPart p, sq, ← mul_assoc, symFactor_eq_zPart p,
    TauCeti.card_partition_parts_mul_zPart_fin n p]

/-! ### Kronecker sum-of-squares formula -/

/-- **Kronecker sum-of-squares formula for bipartite ribbon graphs**: the number of isomorphism
classes of bipartite ribbon graphs with `n` edges equals
`∑ R₁, R₂, R₃ ⊢ n, g(R₁, R₂, R₃)^2`, the sum of squares of Kronecker coefficients. -/
theorem ribCount_eq_sum_spechtKroneckerCoeff_sq (n : ℕ) :
    ribCount n =
      ∑ R₁ : n.Partition, ∑ R₂ : n.Partition, ∑ R₃ : n.Partition,
        TauCeti.spechtKroneckerCoeff R₁ R₂ R₃ ^ 2 := by
  refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) ?_
  refine Int.natCast_inj.mp ?_
  have hcast :
      ((n ! * ribCount n : ℕ) : ℤ) =
        ∑ σ : Perm (Fin n), (TauCeti.zPart σ.partition : ℤ) ^ 2 := by
    exact_mod_cast factorial_mul_ribCount_eq_sum_zPart_sq n
  rw [hcast]
  have hz : ∀ σ : Perm (Fin n),
      (TauCeti.zPart σ.partition : ℤ) ^ 2 =
        ∑ R₁ : n.Partition, ∑ R₂ : n.Partition, ∑ R₃ : n.Partition,
          (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃ : ℤ) *
            (TauCeti.spechtChar R₁ σ * TauCeti.spechtChar R₂ σ *
              TauCeti.spechtChar R₃ σ) := by
    intro σ
    have hcol : (TauCeti.zPart σ.partition : ℤ) =
        ∑ R : n.Partition, TauCeti.spechtChar R σ * TauCeti.spechtChar R σ := by
      have h := (TauCeti.sum_spechtChar_mul_spechtChar σ σ).symm
      simpa only [IsConj.refl, ite_true] using h
    calc (TauCeti.zPart σ.partition : ℤ) ^ 2
        = (∑ R₁ : n.Partition, TauCeti.spechtChar R₁ σ * TauCeti.spechtChar R₁ σ) *
            (∑ R₂ : n.Partition, TauCeti.spechtChar R₂ σ * TauCeti.spechtChar R₂ σ) := by
          rw [sq, hcol]
      _ = ∑ R₁ : n.Partition, ∑ R₂ : n.Partition,
            (TauCeti.spechtChar R₁ σ * TauCeti.spechtChar R₂ σ) *
              (TauCeti.spechtChar R₁ σ * TauCeti.spechtChar R₂ σ) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun R₁ _ ↦ Finset.sum_congr rfl fun R₂ _ ↦ by ring
      _ = ∑ R₁ : n.Partition, ∑ R₂ : n.Partition,
            (∑ R₃ : n.Partition,
              (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃ : ℤ) * TauCeti.spechtChar R₃ σ) *
              (TauCeti.spechtChar R₁ σ * TauCeti.spechtChar R₂ σ) := by
          refine Finset.sum_congr rfl fun R₁ _ ↦ Finset.sum_congr rfl fun R₂ _ ↦ ?_
          rw [TauCeti.spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff]
      _ = ∑ R₁ : n.Partition, ∑ R₂ : n.Partition, ∑ R₃ : n.Partition,
            (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃ : ℤ) *
              (TauCeti.spechtChar R₁ σ * TauCeti.spechtChar R₂ σ *
                TauCeti.spechtChar R₃ σ) := by
          refine Finset.sum_congr rfl fun R₁ _ ↦ Finset.sum_congr rfl fun R₂ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun R₃ _ ↦ by ring
  simp_rw [hz]
  rw [Finset.sum_comm]
  have hR₁ :
      (∑ R₁ : n.Partition, ∑ σ : Perm (Fin n), ∑ R₂ : n.Partition, ∑ R₃ : n.Partition,
        (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃ : ℤ) *
          (TauCeti.spechtChar R₁ σ * TauCeti.spechtChar R₂ σ * TauCeti.spechtChar R₃ σ)) =
      ∑ R₁ : n.Partition, ∑ R₂ : n.Partition, ∑ R₃ : n.Partition,
        (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃ : ℤ) *
          ∑ σ : Perm (Fin n),
            TauCeti.spechtChar R₁ σ * TauCeti.spechtChar R₂ σ * TauCeti.spechtChar R₃ σ := by
    refine Finset.sum_congr rfl fun R₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R₃ _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hR₁]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R₂ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R₃ _ ↦ ?_
  rw [← TauCeti.factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar R₁ R₂ R₃]
  ring

/-! ### Small-degree evaluations -/

/-- At `n = 0` there is a unique bipartite ribbon graph class. -/
theorem ribCount_zero : ribCount 0 = 1 := by
  have h := factorial_mul_ribCount_eq_sum_zPart_sq 0
  have huniv : (Finset.univ : Finset (Perm (Fin 0))) = {1} := by decide
  rw [huniv, Finset.sum_singleton, TauCeti.zPart_partition_one, Fintype.card_fin] at h
  simpa using h

/-- At `n = 1` there is a unique bipartite ribbon graph class. -/
theorem ribCount_one : ribCount 1 = 1 := by
  have h := factorial_mul_ribCount_eq_sum_zPart_sq 1
  have huniv : (Finset.univ : Finset (Perm (Fin 1))) = {1} := by decide
  rw [huniv, Finset.sum_singleton, TauCeti.zPart_partition_one, Fintype.card_fin] at h
  simpa using h

/-- At `n = 2` there are `4` isomorphism classes of bipartite ribbon graphs. -/
theorem ribCount_two : ribCount 2 = 4 := by
  have h := factorial_mul_ribCount_eq_sum_zPart_sq 2
  have huniv : (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hmem : (1 : Perm (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset (Perm (Fin 2))) := by
    simp [hne]
  have hz1 : TauCeti.zPart (1 : Perm (Fin 2)).partition = 2 := by
    rw [TauCeti.zPart_partition_one, Fintype.card_fin]
    decide
  have hswap_cyc : (Equiv.swap (0 : Fin 2) 1).cycleType = {2} := by
    have hcyc : (Equiv.swap (0 : Fin 2) 1).IsCycle :=
      Equiv.Perm.isCycle_swap (by decide)
    rw [hcyc.cycleType]
    have hcard : (Equiv.swap (0 : Fin 2) 1).support.card = 2 := by decide
    rw [hcard]
  have hz2 : TauCeti.zPart (Equiv.swap (0 : Fin 2) 1).partition = 2 := by
    rw [TauCeti.zPart_partition, hswap_cyc, Fintype.card_fin]
    simp
  rw [huniv, Finset.sum_insert hmem, Finset.sum_singleton, hz1, hz2] at h
  norm_num [Nat.factorial_succ, Nat.factorial_zero] at h
  omega

end Papers.arxiv_2211_02544
