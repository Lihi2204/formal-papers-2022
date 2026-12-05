module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Yaya Li, Wei Cheng, Dean
   Crnković, Denis Krotov, Patrick Solé, "Self-dual Hadamard bent sequences", arXiv:2203.16439,
   https://arxiv.org/abs/2203.16439, DOI: https://doi.org/10.1007/s11424-023-2276-8. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16439.MonomialAut
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Configuration.Tactical
public import Mathlib.Algebra.Order.Group.End

/-!
# Digraph Automorphisms, Strong Automorphism Digraph, Permutation Part, and Polarities

Formalizes Section 2.5 (lines 188–197) and Section 3.3 (lines 375–476) of Shi et al.,
"Self-dual Hadamard bent sequences" (`arXiv:2203.16439v1`): digraph adjacency matrices and
automorphisms (`Digraph.adjMatrix`, `digraphIsoToPerm`, `perm_adj_iff_permMatrix_comm_adjMatrix`),
strong automorphism digraph `G(H)` and Theorem 2 (`hadamardSAutDigraph`,
`hadamardSAutDigraph_disjoint_outNeighborSet_iff`, `thmTwo_hadamardSAut_mulEquiv_digraphAut`,
`rem_isStrongEquiv_iff_digraphIso`), permutation part `C(H)` and Theorem 3
(`hadamardGammaDigraph`, `hadamardIncidenceMatrix`, `hadamard_eq_ones_sub_two_incidence`,
`thmThree_permCentralizer_mulEquiv_gammaAut`, `thmThree_permCentralizerMat_mulEquiv_gammaAut`),
and involutions `C₂(H)`, dualities, polarities, Erratum 4 counterexamples, and repaired Theorem 4
(`HadamardColBlock`, `hadamardMatrixPolaritySet`,
`permMatSubgroupEquiv_mem_polaritySet_iff_isPolarity`, `thmFour_c2_eq_matrixPolaritySet`,
`c2_not_mul_closed_hadamardFourRegular`, `matrixPolaritySet_not_mul_closed_hadamardFourRegular`,
`duality_not_mul_closed_nonsymm_hadamard`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_16439

open scoped Matrix

/-! ### 1. Digraph Adjacency Matrices and Automorphisms (Section 2.5) -/

section DigraphIsoPerm

variable {V : Type*}

/-- Injective homomorphism sending `D.Iso D` to its underlying vertex permutation. -/
def digraphIsoToPerm (D : Digraph V) : D.Iso D →* Equiv.Perm V where
  toFun φ := φ.toEquiv; map_one' := rfl; map_mul' _ _ := rfl

/-- Definitional unfolding of `digraphIsoToPerm`. -/
theorem digraphIsoToPerm_def (D : Digraph V) :
    digraphIsoToPerm D = ⟨⟨fun φ ↦ φ.toEquiv, rfl⟩, fun _ _ ↦ rfl⟩ := by rfl

/-- Application of `digraphIsoToPerm D` returns the underlying `Equiv.Perm V`. -/
@[simp] theorem digraphIsoToPerm_apply (D : Digraph V) (φ : D.Iso D) :
    digraphIsoToPerm D φ = φ.toEquiv := by rfl

/-- `digraphIsoToPerm D` is injective. -/
theorem digraphIsoToPerm_injective (D : Digraph V) : Function.Injective (digraphIsoToPerm D) :=
  fun _ _ h ↦ RelIso.ext fun x ↦ congrFun (congrArg DFunLike.coe h) x

end DigraphIsoPerm

section DigraphAdjComm

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma permMatrix_mul_eq_left_apply (M : Matrix V V ℝ) (σ : Equiv.Perm V) (i j : V) :
    (σ.permMatrix ℝ * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply, Equiv.Perm.permMatrix, Fintype.sum_eq_single (σ i) fun k hk ↦ by
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]]
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma mul_permMatrix_eq_right_apply (M : Matrix V V ℝ) (σ : Equiv.Perm V) (i j : V) :
    (M * σ.permMatrix ℝ) i j = M i (σ⁻¹ j) := by
  rw [Matrix.mul_apply, Equiv.Perm.permMatrix, Fintype.sum_eq_single (σ⁻¹ j) fun k hk ↦ by
    have hne : σ k ≠ j := fun h ↦ hk (by rw [← h]; exact (σ.symm_apply_apply k).symm)
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]]
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma permMatrix_comm_matrix_iff (M : Matrix V V ℝ) (σ : Equiv.Perm V) :
    σ.permMatrix ℝ * M = M * σ.permMatrix ℝ ↔ ∀ i j, M (σ i) (σ j) = M i j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hij := congrFun (congrFun h i) (σ j)
    rwa [permMatrix_mul_eq_left_apply, mul_permMatrix_eq_right_apply, Equiv.Perm.inv_def,
      σ.symm_apply_apply] at hij
  · rw [permMatrix_mul_eq_left_apply, mul_permMatrix_eq_right_apply]; simpa using h i (σ⁻¹ j)

/-- A permutation `σ` preserves adjacency of `D` iff `σ.permMatrix ℝ` commutes with
`D.adjMatrix ℝ`. -/
theorem perm_adj_iff_permMatrix_comm_adjMatrix (D : Digraph V) (σ : Equiv.Perm V) :
    (∀ x y, D.Adj (σ x) (σ y) ↔ D.Adj x y) ↔
      σ.permMatrix ℝ * D.adjMatrix ℝ = D.adjMatrix ℝ * σ.permMatrix ℝ := by
  classical
  rw [permMatrix_comm_matrix_iff]; refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · by_cases hadj : D.Adj x y
    · simp [Digraph.adjMatrix_apply, hadj, (h x y).mpr hadj]
    · simp [Digraph.adjMatrix_apply, hadj, (mt (h x y).mp hadj : ¬ D.Adj (σ x) (σ y))]
  · have hxy := h x y
    simp only [Digraph.adjMatrix_apply] at hxy
    by_cases hadj : D.Adj x y <;> by_cases hσ : D.Adj (σ x) (σ y) <;> simp_all

end DigraphAdjComm

/-! ### 2. Strong Automorphism Digraph `G(H)` and Theorem 2 (Section 3.3.1) -/

section SAutDigraphDef

variable {n : Type*}

/-- Strong automorphism digraph `G(H)` on `n × Fin 2`, obtained from `H` by replacing `1` by `I₂`
and `-1` by the `2 × 2` swap matrix. -/
def hadamardSAutDigraph (H : Matrix n n ℝ) : Digraph (n × Fin 2) where
  Adj u w := (H u.1 w.1 = 1 ∧ u.2 = w.2) ∨ (H u.1 w.1 = -1 ∧ u.2 ≠ w.2)

/-- Definitional unfolding of `hadamardSAutDigraph`. -/
theorem hadamardSAutDigraph_def (H : Matrix n n ℝ) : hadamardSAutDigraph H =
    ⟨fun u w ↦ (H u.1 w.1 = 1 ∧ u.2 = w.2) ∨ (H u.1 w.1 = -1 ∧ u.2 ≠ w.2)⟩ := by rfl

/-- Adjacency characterization in `hadamardSAutDigraph H`. -/
@[simp, grind =] theorem hadamardSAutDigraph_adj (H : Matrix n n ℝ) (u w : n × Fin 2) :
    (hadamardSAutDigraph H).Adj u w ↔
      (H u.1 w.1 = 1 ∧ u.2 = w.2) ∨ (H u.1 w.1 = -1 ∧ u.2 ≠ w.2) := by exact Iff.rfl

/-- Explicit `2 × 2` block entry formula for `H i j = 1` in `hadamardSAutDigraph H`. -/
theorem adjMatrix_hadamardSAutDigraph_of_eq_one {H : Matrix n n ℝ} {i j : n}
    (hij : H i j = 1) (a b : Fin 2) :
    (hadamardSAutDigraph H).adjMatrix ℝ (i, a) (j, b) = ![![(1 : ℝ), 0], ![0, 1]] a b := by
  classical
  fin_cases a <;> fin_cases b <;>
    simp [Digraph.adjMatrix_apply, hadamardSAutDigraph_adj, hij] <;> norm_num

/-- Explicit `2 × 2` block entry formula for `H i j = -1` in `hadamardSAutDigraph H`. -/
theorem adjMatrix_hadamardSAutDigraph_of_eq_neg_one {H : Matrix n n ℝ} {i j : n}
    (hij : H i j = -1) (a b : Fin 2) :
    (hadamardSAutDigraph H).adjMatrix ℝ (i, a) (j, b) = ![![(0 : ℝ), 1], ![1, 0]] a b := by
  classical
  fin_cases a <;> fin_cases b <;>
    simp [Digraph.adjMatrix_apply, hadamardSAutDigraph_adj, hij] <;> norm_num

private def signOfBit (a : Fin 2) : ℝ := if a = 0 then 1 else -1
private lemma signOfBit_eq (a : Fin 2) : signOfBit a = 1 ∨ signOfBit a = -1 := by
  fin_cases a <;> simp [signOfBit]
private lemma signOfBit_mul (a b : Fin 2) :
    signOfBit a * signOfBit b = if a = b then 1 else -1 := by
  fin_cases a <;> fin_cases b <;> norm_num [signOfBit]
private lemma signOfBit_ne_eq_neg {a b : Fin 2} (hne : a ≠ b) : signOfBit a = -signOfBit b := by
  fin_cases a <;> fin_cases b <;> simp_all [signOfBit]
private noncomputable def bitOfSign (r : ℝ) : Fin 2 :=
  @ite (Fin 2) (r = 1) (Classical.propDecidable _) 0 1
private lemma signOfBit_bitOfSign {r : ℝ} (hr : r = 1 ∨ r = -1) : signOfBit (bitOfSign r) = r := by
  rcases hr with rfl | rfl
  · simp [bitOfSign, signOfBit]
  · simp [bitOfSign, signOfBit, show (-1 : ℝ) ≠ 1 by norm_num]
private def signedBasis [DecidableEq n] (u : n × Fin 2) : n → ℝ :=
  signOfBit u.2 • Pi.single u.1 1
private lemma signedBasis_apply [DecidableEq n] (u : n × Fin 2) (i : n) :
    signedBasis u i = if i = u.1 then signOfBit u.2 else 0 := by simp [signedBasis, Pi.single_apply]

private lemma signedBasis_injective [DecidableEq n] :
    Function.Injective (signedBasis (n := n)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hij : i = j := by_contra fun hne ↦ by
    have hi := congrFun h i
    rw [signedBasis_apply, signedBasis_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hi
    rcases signOfBit_eq a with ha | ha <;> linarith
  subst hij; have ha := congrFun h i; simp only [signedBasis_apply, ↓reduceIte] at ha
  have hab : a = b := by fin_cases a <;> fin_cases b <;> simp_all [signOfBit] <;> norm_num at ha
  rw [hab]

end SAutDigraphDef

section SAutDigraphTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Block-replacement formula for `(hadamardSAutDigraph H).adjMatrix ℝ` when `H.IsHadamard`. -/
theorem adjMatrix_hadamardSAutDigraph_block {H : Matrix n n ℝ} (hH : H.IsHadamard)
    (i j : n) (a b : Fin 2) : (hadamardSAutDigraph H).adjMatrix ℝ (i, a) (j, b) =
      if H i j = 1 then ![![(1 : ℝ), 0], ![0, 1]] a b else ![![(0 : ℝ), 1], ![1, 0]] a b := by
  rcases hH.apply_eq_one_or_neg_one_of_trivialStar i j with hij | hij
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hij).elim]
    exact adjMatrix_hadamardSAutDigraph_of_eq_one hij a b
  · rw [ite_eq_right_iff.mpr fun h ↦ by rw [hij] at h; norm_num at h]
    exact adjMatrix_hadamardSAutDigraph_of_eq_neg_one hij a b

private lemma exists_same_and_opp_entry_of_isHadamard {H : Matrix n n ℝ} (hH : H.IsHadamard)
    (hcard : 2 ≤ Fintype.card n) {i j : n} (hij : i ≠ j) :
    (∃ k, H i k = H j k) ∧ (∃ k, H i k = -H j k) := by
  have hdot : ∑ k : n, H i k * H j k = 0 := by
    simpa [Matrix.mul_apply, hij] using congrFun (congrFun hH.mul_transpose i) j
  have hne : ∀ c : ℝ, c ≠ 0 → ¬ ∀ k : n, H i k * H j k = c := fun c hc hall ↦ by
    simp [hall] at hdot; exact hc (hdot.resolve_left (by omega))
  refine ⟨by_contra fun hno ↦ hne (-1) (by norm_num) fun k ↦ ?_,
    by_contra fun hno ↦ hne 1 one_ne_zero fun k ↦ ?_⟩ <;> push Not at hno <;>
    rcases hH.apply_eq_one_or_neg_one_of_trivialStar i k with hi | hi <;>
    rcases hH.apply_eq_one_or_neg_one_of_trivialStar j k with hj | hj <;>
    (try (rw [hi, hj]; norm_num; done)) <;>
    exact False.elim (hno k (by simp [hi, hj]))

/-- Out-neighborhood disjointness in `hadamardSAutDigraph H`: when `H.IsHadamard` and
`2 ≤ Fintype.card n`, distinct `u ≠ w` have disjoint out-neighborhoods iff `u.1 = w.1`. -/
theorem hadamardSAutDigraph_disjoint_outNeighborSet_iff {H : Matrix n n ℝ} (hH : H.IsHadamard)
    (hcard : 2 ≤ Fintype.card n) {u w : n × Fin 2} (hne : u ≠ w) :
    Disjoint ((hadamardSAutDigraph H).outNeighborSet u)
        ((hadamardSAutDigraph H).outNeighborSet w) ↔ u.1 = w.1 := by
  rcases u with ⟨i, a⟩; rcases w with ⟨j, b⟩
  refine ⟨fun hdisj ↦ by_contra fun hij ↦ ?_, fun hij ↦ ?_⟩
  · obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := exists_same_and_opp_entry_of_isHadamard hH hcard hij
    by_cases hab : a = b
    · subst hab; rcases hH.apply_eq_one_or_neg_one_of_trivialStar i k₁ with hi | hi
      · exact Set.disjoint_left.mp hdisj (by simp [hi] : (k₁, a) ∈ _)
          (by simp [hk₁.symm.trans hi] : (k₁, a) ∈ _)
      · let c : Fin 2 := if a = 0 then 1 else 0
        have hac : a ≠ c := by fin_cases a <;> simp [c]
        exact Set.disjoint_left.mp hdisj (by simp [hi, hac] : (k₁, c) ∈ _)
          (by simp [hk₁.symm.trans hi, hac] : (k₁, c) ∈ _)
    · rcases hH.apply_eq_one_or_neg_one_of_trivialStar i k₂ with hi | hi
      · exact Set.disjoint_left.mp hdisj (by simp [hi] : (k₂, a) ∈ _)
          (by simp [show H j k₂ = -1 by linarith, Ne.symm hab] : (k₂, a) ∈ _)
      · exact Set.disjoint_left.mp hdisj (by simp [hi, hab] : (k₂, b) ∈ _)
          (by simp [show H j k₂ = 1 by linarith] : (k₂, b) ∈ _)
  · dsimp only at hij; subst hij
    have hab : a ≠ b := fun h ↦ hne (congrArg (Prod.mk i) h)
    refine Set.disjoint_left.mpr fun ⟨k, c⟩ hu hw ↦ ?_
    simp only [Digraph.mem_outNeighborSet_iff, hadamardSAutDigraph_adj] at hu hw
    rcases hu with ⟨hu1, rfl⟩ | ⟨hu1, hac⟩ <;> rcases hw with ⟨hw1, hbc⟩ | ⟨hw1, hbc⟩
    · exact hab hbc.symm
    · linarith
    · linarith
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma signedBasis_dotProduct_mulVec (M : Matrix n n ℝ) (u w : n × Fin 2) :
    signedBasis u ⬝ᵥ (M *ᵥ signedBasis w) = signOfBit u.2 * M u.1 w.1 * signOfBit w.2 := by
  have hmv (i : n) : (M *ᵥ signedBasis w) i = M i w.1 * signOfBit w.2 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single w.1 fun k hk ↦ by
      simp [signedBasis_apply, hk]]
    simp [signedBasis_apply]
  rw [dotProduct, Fintype.sum_eq_single u.1 fun i hi ↦ by simp [signedBasis_apply, hi],
    signedBasis_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hmv u.1, mul_assoc]

private lemma hadamardSAutDigraph_adj_iff_dotProduct (H : Matrix n n ℝ) (u w : n × Fin 2) :
    (hadamardSAutDigraph H).Adj u w ↔ signedBasis u ⬝ᵥ (H *ᵥ signedBasis w) = 1 := by
  rw [hadamardSAutDigraph_adj, signedBasis_dotProduct_mulVec,
    show signOfBit u.2 * H u.1 w.1 * signOfBit w.2 =
      (signOfBit u.2 * signOfBit w.2) * H u.1 w.1 by ring, signOfBit_mul]
  by_cases h2 : u.2 = w.2
  · simp [h2]
  · simp only [h2, ↓reduceIte, neg_one_mul, and_false, false_or]
    exact ⟨fun h ↦ by rw [h.1]; norm_num, fun h ↦ ⟨by linarith, h2⟩⟩

private lemma exists_signedBasis_mulVec (P : monomialSubgroup n) (u : n × Fin 2) :
    ∃ v : n × Fin 2,
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ signedBasis u = signedBasis v := by
  obtain ⟨σ, w, hw, hP⟩ := monomialSubgroup_isGeneralizedPermutation P
  let s : ℝ := signOfBit u.2 * w (σ u.1)
  have hs : s = 1 ∨ s = -1 := by
    have hw1 : w (σ u.1) = 1 ∨ w (σ u.1) = -1 := by
      simpa [Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] using hw (σ u.1)
    rcases signOfBit_eq u.2 with ha | ha <;> rcases hw1 with hw1 | hw1 <;> simp [s, ha, hw1]
  refine ⟨(σ u.1, bitOfSign s), funext fun i ↦ ?_⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single u.1 (fun k hk ↦ by
    simp [signedBasis_apply, hk]), signedBasis_apply,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hP i u.1, signedBasis_apply]
  by_cases hi : i = σ u.1
  · subst hi; simp [signOfBit_bitOfSign hs, s, mul_comm]
  · simp [hi, show σ u.1 ≠ i from fun h ↦ hi h.symm]

private noncomputable def monomialPermFun (P : monomialSubgroup n) (u : n × Fin 2) : n × Fin 2 :=
  Classical.choose (exists_signedBasis_mulVec P u)

private lemma mulVec_signedBasis_eq (P : monomialSubgroup n) (u : n × Fin 2) :
    ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ signedBasis u =
      signedBasis (monomialPermFun P u) :=
  Classical.choose_spec (exists_signedBasis_mulVec P u)

private noncomputable def monomialPermHom :
    monomialSubgroup n →* Equiv.Perm (n × Fin 2) where
  toFun P :=
    { toFun := monomialPermFun P, invFun := monomialPermFun P⁻¹
      left_inv := fun u ↦ signedBasis_injective (n := n) <| by
        rw [← mulVec_signedBasis_eq, ← mulVec_signedBasis_eq, Matrix.mulVec_mulVec,
          coe_monomialSubgroup_inv, monomialSubgroup_transpose_mul P, Matrix.one_mulVec]
      right_inv := fun u ↦ signedBasis_injective (n := n) <| by
        rw [← mulVec_signedBasis_eq, ← mulVec_signedBasis_eq, Matrix.mulVec_mulVec,
          coe_monomialSubgroup_inv, monomialSubgroup_mul_transpose P, Matrix.one_mulVec] }
  map_one' := Equiv.ext fun u ↦ signedBasis_injective (n := n) <| by
    change signedBasis (monomialPermFun 1 u) = signedBasis u
    rw [← mulVec_signedBasis_eq, coe_monomialSubgroup_one, Matrix.one_mulVec]
  map_mul' P Q := Equiv.ext fun u ↦ signedBasis_injective (n := n) <| by
    change signedBasis (monomialPermFun (P * Q) u) =
      signedBasis (monomialPermFun P (monomialPermFun Q u))
    rw [← mulVec_signedBasis_eq, ← mulVec_signedBasis_eq, ← mulVec_signedBasis_eq,
      coe_monomialSubgroup_mul, Matrix.mulVec_mulVec]

private lemma monomialPermHom_injective : Function.Injective (monomialPermHom (n := n)) := by
  intro P Q hPQ; refine monomialSubgroup_ext (Matrix.ext fun i j ↦ ?_)
  have hcol := congrFun (congrArg (fun φ ↦ signedBasis (φ (j, 0))) hPQ) i
  change signedBasis (monomialPermFun P (j, 0)) i = signedBasis (monomialPermFun Q (j, 0)) i
    at hcol
  rw [← mulVec_signedBasis_eq, ← mulVec_signedBasis_eq] at hcol
  have hsingle : signedBasis (j, 0) = Pi.single j (1 : ℝ) := by simp [signedBasis, signOfBit]
  simpa [hsingle, Matrix.mulVec_single] using hcol

private lemma hadamardSAutDigraph_iso_preserves_blocks {H K : Matrix n n ℝ}
    (hH : H.IsHadamard) (hK : K.IsHadamard)
    (e : (hadamardSAutDigraph H).Iso (hadamardSAutDigraph K)) (u w : n × Fin 2) :
    u.1 = w.1 ↔ (e u).1 = (e w).1 := by
  rcases Nat.lt_trichotomy (Fintype.card n) 1 with hlt | heq | hgt
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt); exact isEmptyElim u.1
  · have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp heq.le
    simp [Subsingleton.elim u.1 w.1, Subsingleton.elim (e u).1 (e w).1]
  · by_cases huw : u = w
    · subst huw; simp
    · rw [← hadamardSAutDigraph_disjoint_outNeighborSet_iff hH hgt huw,
        ← hadamardSAutDigraph_disjoint_outNeighborSet_iff hK hgt (e.injective.ne huw)]
      have himg (x : n × Fin 2) : (hadamardSAutDigraph K).outNeighborSet (e x) =
          e '' (hadamardSAutDigraph H).outNeighborSet x := by
        ext z; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_image]
        exact ⟨fun hz ↦ let ⟨y, hy⟩ := e.surjective z; ⟨y, e.map_rel_iff.mp (hy ▸ hz), hy⟩,
          fun ⟨y, hy, hyz⟩ ↦ hyz ▸ e.map_rel_iff.mpr hy⟩
      rw [himg u, himg w, Set.disjoint_image_iff e.injective]

private lemma exists_monomial_of_block_preserving (φ : Equiv.Perm (n × Fin 2))
    (hblock : ∀ u w : n × Fin 2, u.1 = w.1 ↔ (φ u).1 = (φ w).1) :
    ∃ P : monomialSubgroup n, ∀ u : n × Fin 2,
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ signedBasis u = signedBasis (φ u) := by
  let σ : Equiv.Perm n :=
    { toFun := fun i ↦ (φ (i, 0)).1, invFun := fun j ↦ (φ.symm (j, 0)).1
      left_inv := fun i ↦ by
        simpa using (hblock _ _).mpr
          (by simp : (φ (φ.symm ((φ (i, 0)).1, 0))).1 = (φ (φ.symm (φ (i, 0)))).1)
      right_inv := fun j ↦ by
        simpa using (hblock (((Equiv.symm φ) (j, 0)).1, 0) (Equiv.symm φ (j, 0))).mp rfl }
  have hfst (u : n × Fin 2) : (φ u).1 = σ u.1 := (hblock u (u.1, 0)).mp rfl
  let M : Matrix n n ℝ := Matrix.of fun i j ↦ if σ j = i then signOfBit (φ (j, 0)).2 else 0
  have hM_gp : M.IsGeneralizedPermutation := by
    refine ⟨σ, fun i ↦ signOfBit (φ (σ⁻¹ i, 0)).2, fun i ↦ ?_, fun i j ↦ ?_⟩
    · rcases signOfBit_eq (φ (σ⁻¹ i, 0)).2 with h1 | h1 <;> dsimp only <;> rw [h1] <;> norm_num
    · by_cases h : σ j = i
      · subst h; simp [M]
      · simp [M, h]
  refine ⟨mkMonomial M hM_gp, fun ⟨j, a⟩ ↦ funext fun i ↦ ?_⟩
  rw [coe_mkMonomial, Matrix.mulVec, dotProduct, Fintype.sum_eq_single j (fun k hk ↦ by
    simp [signedBasis_apply, hk]), signedBasis_apply,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, signedBasis_apply, hfst (j, a)]
  by_cases hi : i = σ j
  · subst hi; simp only [M, Matrix.of_apply, ↓reduceIte]; fin_cases a
    · simp [signOfBit]
    · have hne_snd : (φ (j, 1)).2 ≠ (φ (j, 0)).2 := fun hs ↦ φ.injective.ne
        (fun h ↦ by cases congrArg Prod.snd h)
        (Prod.ext ((hfst (j, 1)).trans (hfst (j, 0)).symm) hs)
      change signOfBit (φ (j, 0)).2 * signOfBit 1 = signOfBit (φ (j, 1)).2
      rw [show signOfBit 1 = -1 by simp [signOfBit], signOfBit_ne_eq_neg hne_snd]; ring
  · simp [M, show σ j ≠ i from fun h ↦ hi h.symm, hi]

private lemma monomial_dotProduct_conj (P : monomialSubgroup n) (H : Matrix n n ℝ)
    (x y : n → ℝ) :
    (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ x) ⬝ᵥ
      ((((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
        ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ) *ᵥ
      (((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ y)) = x ⬝ᵥ (H *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]
  rw [monomialSubgroup_transpose_mul P, Matrix.mul_one, ← Matrix.mul_assoc,
    monomialSubgroup_transpose_mul P, Matrix.one_mul]

private lemma strongEquiv_matrix_of_signedBasis_iso {H K : Matrix n n ℝ}
    (hH : H.IsHadamard) (hK : K.IsHadamard)
    (e : (hadamardSAutDigraph H).Iso (hadamardSAutDigraph K)) {P : monomialSubgroup n}
    (hP : ∀ u : n × Fin 2,
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) *ᵥ signedBasis u = signedBasis (e u)) :
    ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ = K := by
  let M : Matrix n n ℝ := ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)
  have hbij : Function.Bijective (fun i : n ↦ (e (i, 0)).1) := by
    have hblock := hadamardSAutDigraph_iso_preserves_blocks hH hK e
    refine ⟨fun i j hij ↦ (hblock (i, 0) (j, 0)).mpr hij, fun k ↦ ⟨(e.symm (k, 0)).1, ?_⟩⟩
    simpa using (hblock ((e.symm (k, 0)).1, 0) (e.symm (k, 0))).mp rfl
  ext p q; obtain ⟨i, rfl⟩ := hbij.2 p; obtain ⟨j, rfl⟩ := hbij.2 q
  have h1 : signedBasis (e (i, 0)) ⬝ᵥ ((M * H * Mᵀ) *ᵥ signedBasis (e (j, 0))) = H i j := by
    rw [← hP (i, 0), ← hP (j, 0), monomial_dotProduct_conj, signedBasis_dotProduct_mulVec]
    simp [signOfBit]
  have h2_sign : signedBasis (e (i, 0)) ⬝ᵥ (K *ᵥ signedBasis (e (j, 0))) = 1 ∨
      signedBasis (e (i, 0)) ⬝ᵥ (K *ᵥ signedBasis (e (j, 0))) = -1 := by
    rw [signedBasis_dotProduct_mulVec]
    rcases signOfBit_eq (e (i, 0)).2 with si | si <;> rcases signOfBit_eq (e (j, 0)).2 with sj | sj
      <;> rcases hK.apply_eq_one_or_neg_one_of_trivialStar (e (i, 0)).1 (e (j, 0)).1
        with hk | hk <;> simp [si, sj, hk]
  have hiff : H i j = 1 ↔ signedBasis (e (i, 0)) ⬝ᵥ (K *ᵥ signedBasis (e (j, 0))) = 1 := by
    rw [show H i j = 1 ↔ (hadamardSAutDigraph H).Adj (i, 0) (j, 0) by
        simp [hadamardSAutDigraph_adj],
      ← e.map_rel_iff, hadamardSAutDigraph_adj_iff_dotProduct]
  have heq_dot : signedBasis (e (i, 0)) ⬝ᵥ ((M * H * Mᵀ) *ᵥ signedBasis (e (j, 0))) =
      signedBasis (e (i, 0)) ⬝ᵥ (K *ᵥ signedBasis (e (j, 0))) := by
    rw [h1]
    rcases hH.apply_eq_one_or_neg_one_of_trivialStar i j with hi | hi <;>
      rcases h2_sign with h2 | h2
    · exact hi.trans h2.symm
    · exact False.elim (by have h := (hiff.mp hi).symm.trans h2; norm_num at h)
    · have : H i j = 1 := hiff.mpr h2; linarith
    · exact hi.trans h2.symm
  rcases signOfBit_eq (e (i, 0)).2 with hsi | hsi <;>
    rcases signOfBit_eq (e (j, 0)).2 with hsj | hsj <;>
    simp_all [signedBasis_dotProduct_mulVec] <;> linarith

private lemma monomialPermHom_adj_iff {H K : Matrix n n ℝ} {P : monomialSubgroup n}
    (hPK : ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * H *
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ = K) (u w : n × Fin 2) :
    (hadamardSAutDigraph K).Adj (monomialPermHom P u) (monomialPermHom P w) ↔
      (hadamardSAutDigraph H).Adj u w := by
  rw [hadamardSAutDigraph_adj_iff_dotProduct, hadamardSAutDigraph_adj_iff_dotProduct]
  change signedBasis (monomialPermFun P u) ⬝ᵥ (K *ᵥ signedBasis (monomialPermFun P w)) = 1 ↔ _
  rw [← mulVec_signedBasis_eq, ← mulVec_signedBasis_eq, ← hPK, monomial_dotProduct_conj]

/-- **Theorem 2**: For any real Hadamard matrix `H`, `hadamardSAut H` is isomorphic to the
digraph automorphism group `(hadamardSAutDigraph H).Iso (hadamardSAutDigraph H)`. -/
noncomputable def thmTwo_hadamardSAut_mulEquiv_digraphAut {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    hadamardSAut H ≃* (hadamardSAutDigraph H).Iso (hadamardSAutDigraph H) :=
  let toHom : hadamardSAut H →* (hadamardSAutDigraph H).Iso (hadamardSAutDigraph H) :=
    { toFun := fun P ↦ { toEquiv := monomialPermHom P.1, map_rel_iff' := fun {u w} ↦
        monomialPermHom_adj_iff (mem_hadamardSAut_iff_conj.mp P.2) u w }
      map_one' := RelIso.ext fun u ↦ by simp [RelIso.one_apply]
      map_mul' := fun P Q ↦ RelIso.ext fun u ↦ by simp [RelIso.mul_apply] }
  MulEquiv.ofBijective toHom
    ⟨fun P Q hPQ ↦ Subtype.ext (monomialPermHom_injective (Equiv.ext fun u ↦
        congrArg (fun (φ : (hadamardSAutDigraph H).Iso (hadamardSAutDigraph H)) ↦ φ u) hPQ)),
      fun e ↦ by
        obtain ⟨P, hP⟩ := exists_monomial_of_block_preserving e.toEquiv
          (hadamardSAutDigraph_iso_preserves_blocks hH hH e)
        refine ⟨⟨P, mem_hadamardSAut_iff_conj.mpr
          (strongEquiv_matrix_of_signedBasis_iso hH hH e hP)⟩, RelIso.ext fun u ↦ ?_⟩
        exact signedBasis_injective (n := n) (by
          change signedBasis (monomialPermFun P u) = signedBasis (e.toEquiv u)
          rw [← mulVec_signedBasis_eq, hP u])⟩

/-- **Remark (Section 3.3.1)**: Two real Hadamard matrices `H` and `K` are strongly equivalent iff
`hadamardSAutDigraph H` and `hadamardSAutDigraph K` are isomorphic. -/
theorem rem_isStrongEquiv_iff_digraphIso {H K : Matrix n n ℝ} (hH : H.IsHadamard)
    (hK : K.IsHadamard) :
    IsStrongEquiv H K ↔ Nonempty ((hadamardSAutDigraph H).Iso (hadamardSAutDigraph K)) := by
  rw [isStrongEquiv_iff]
  refine ⟨fun ⟨P, hPK⟩ ↦ ⟨⟨monomialPermHom P, fun {u w} ↦ monomialPermHom_adj_iff hPK u w⟩⟩,
    fun ⟨e⟩ ↦ ?_⟩
  obtain ⟨P, hP⟩ := exists_monomial_of_block_preserving e.toEquiv
    (hadamardSAutDigraph_iso_preserves_blocks hH hK e)
  exact ⟨P, strongEquiv_matrix_of_signedBasis_iso hH hK e hP⟩

end SAutDigraphTheory

/-! ### 3. Permutation Part `C(H)` and Theorem 3 (Section 3.3.2) -/

section GammaDigraph

variable {n : Type*}

/-- Digraph `Γ(H)` on `n` associated with `H : Matrix n n ℝ`, with arc `i → j` iff `H i j = -1`. -/
def hadamardGammaDigraph (H : Matrix n n ℝ) : Digraph n where Adj i j := H i j = -1

/-- Definitional unfolding of `hadamardGammaDigraph`. -/
theorem hadamardGammaDigraph_def (H : Matrix n n ℝ) :
    hadamardGammaDigraph H = ⟨fun i j ↦ H i j = -1⟩ := by rfl

/-- Adjacency characterization in `hadamardGammaDigraph H`. -/
@[simp, grind =] theorem hadamardGammaDigraph_adj (H : Matrix n n ℝ) (i j : n) :
    (hadamardGammaDigraph H).Adj i j ↔ H i j = -1 := by exact Iff.rfl

/-- `(0, 1)` incidence matrix `A` of `hadamardGammaDigraph H` (`A i j = 1` iff `H i j = -1`). -/
noncomputable def hadamardIncidenceMatrix (H : Matrix n n ℝ) : Matrix n n ℝ :=
  (hadamardGammaDigraph H).adjMatrix ℝ

/-- Definitional unfolding of `hadamardIncidenceMatrix`. -/
theorem hadamardIncidenceMatrix_def (H : Matrix n n ℝ) :
    hadamardIncidenceMatrix H = (hadamardGammaDigraph H).adjMatrix ℝ := by rfl

/-- Entry `1` characterization of `hadamardIncidenceMatrix H`. -/
@[simp] theorem hadamardIncidenceMatrix_of_eq_neg_one {H : Matrix n n ℝ} {i j : n}
    (h : H i j = -1) : hadamardIncidenceMatrix H i j = 1 :=
  Digraph.adjMatrix_apply_of_adj h

/-- Entry `0` characterization of `hadamardIncidenceMatrix H`. -/
@[simp] theorem hadamardIncidenceMatrix_of_ne_neg_one {H : Matrix n n ℝ} {i j : n}
    (h : H i j ≠ -1) : hadamardIncidenceMatrix H i j = 0 :=
  Digraph.adjMatrix_apply_of_not_adj h

/-- `hadamardIncidenceMatrix H i j = 1` iff `H i j = -1`. -/
@[simp] theorem hadamardIncidenceMatrix_eq_one_iff {H : Matrix n n ℝ} {i j : n} :
    hadamardIncidenceMatrix H i j = 1 ↔ H i j = -1 := by
  classical
  rw [hadamardIncidenceMatrix_def, Digraph.adjMatrix_apply, hadamardGammaDigraph_adj]
  by_cases h : H i j = -1 <;> simp [h]

/-- `hadamardIncidenceMatrix H i j = 0` iff `H i j ≠ -1`. -/
@[simp] theorem hadamardIncidenceMatrix_eq_zero_iff {H : Matrix n n ℝ} {i j : n} :
    hadamardIncidenceMatrix H i j = 0 ↔ H i j ≠ -1 := by
  classical
  rw [hadamardIncidenceMatrix_def, Digraph.adjMatrix_apply, hadamardGammaDigraph_adj]
  by_cases h : H i j = -1 <;> simp [h]

/-- Transposing `hadamardIncidenceMatrix H` yields `hadamardIncidenceMatrix Hᵀ`. -/
@[simp] theorem hadamardIncidenceMatrix_transpose (H : Matrix n n ℝ) :
    (hadamardIncidenceMatrix H)ᵀ = hadamardIncidenceMatrix Hᵀ := by
  ext i j; rw [Matrix.transpose_apply]
  by_cases h : H j i = -1
  · have h' : Hᵀ i j = -1 := h
    rw [hadamardIncidenceMatrix_of_eq_neg_one h, hadamardIncidenceMatrix_of_eq_neg_one h']
  · have h' : Hᵀ i j ≠ -1 := h
    rw [hadamardIncidenceMatrix_of_ne_neg_one h, hadamardIncidenceMatrix_of_ne_neg_one h']

end GammaDigraph

section PermCentralizerTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma permMatrix_mul_ones (σ : Equiv.Perm n) :
    σ.permMatrix ℝ * Matrix.of (fun _ _ : n ↦ (1 : ℝ)) = Matrix.of (fun _ _ : n ↦ (1 : ℝ)) := by
  ext i j; rw [permMatrix_mul_eq_left_apply, Matrix.of_apply, Matrix.of_apply]

private lemma ones_mul_permMatrix (σ : Equiv.Perm n) :
    Matrix.of (fun _ _ : n ↦ (1 : ℝ)) * σ.permMatrix ℝ = Matrix.of (fun _ _ : n ↦ (1 : ℝ)) := by
  ext i j; rw [mul_permMatrix_eq_right_apply, Matrix.of_apply, Matrix.of_apply]

/-- Decomposition `H = J - (2 : ℝ) • hadamardIncidenceMatrix H` for any real Hadamard matrix `H`.
-/
theorem hadamard_eq_ones_sub_two_incidence {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    H = Matrix.of (fun _ _ ↦ (1 : ℝ)) - (2 : ℝ) • hadamardIncidenceMatrix H := by
  ext i j; rcases hH.apply_eq_one_or_neg_one_of_trivialStar i j with h | h
  · have hne : H i j ≠ -1 := by rw [h]; norm_num
    rw [h, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      hadamardIncidenceMatrix_of_ne_neg_one hne]; norm_num
  · simp [h]; norm_num

/-- A permutation matrix commutes with `H` iff it commutes with `hadamardIncidenceMatrix H`. -/
theorem permMatrix_comm_hadamard_iff_comm_incidence {H : Matrix n n ℝ} (hH : H.IsHadamard)
    (σ : Equiv.Perm n) : σ.permMatrix ℝ * H = H * σ.permMatrix ℝ ↔
      σ.permMatrix ℝ * hadamardIncidenceMatrix H =
        hadamardIncidenceMatrix H * σ.permMatrix ℝ := by
  conv_lhs => rw [hadamard_eq_ones_sub_two_incidence hH]
  rw [Matrix.mul_sub, Matrix.sub_mul, permMatrix_mul_ones, ones_mul_permMatrix, Matrix.mul_smul,
    Matrix.smul_mul]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by rw [h]⟩
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij; linarith

/-- **Theorem 3 (permutation form)**: `hadamardPermCentralizer H` is isomorphic to the
automorphism group of `hadamardGammaDigraph H`. -/
def thmThree_permCentralizer_mulEquiv_gammaAut {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    hadamardPermCentralizer H ≃* (hadamardGammaDigraph H).Iso (hadamardGammaDigraph H) where
  toFun σ :=
    { toEquiv := σ.1
      map_rel_iff' := fun {i j} ↦ by
        simp only [hadamardGammaDigraph_adj, mem_hadamardPermCentralizer_iff.mp σ.2 i j] }
  invFun e := ⟨e.toEquiv, mem_hadamardPermCentralizer_iff.mpr fun i j ↦ by
    rcases hH.apply_eq_one_or_neg_one_of_trivialStar i j with hij | hij <;>
      rcases hH.apply_eq_one_or_neg_one_of_trivialStar (e i) (e j) with heij | heij
    · exact heij.trans hij.symm
    · have h' : H i j = -1 := e.map_rel_iff.mp (by simpa using heij); linarith
    · have h' : H (e i) (e j) = -1 := e.map_rel_iff.mpr (by simpa using hij); linarith
    · exact heij.trans hij.symm⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv _ := RelIso.ext fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ rfl

/-- **Theorem 3 (matrix form)**: `hadamardPermCentralizerMat H` is isomorphic to the automorphism
group of `hadamardGammaDigraph H`. -/
noncomputable def thmThree_permCentralizerMat_mulEquiv_gammaAut {H : Matrix n n ℝ}
    (hH : H.IsHadamard) :
    hadamardPermCentralizerMat H ≃* (hadamardGammaDigraph H).Iso (hadamardGammaDigraph H) :=
  (hadamardPermCentralizerEquiv H).symm.trans (thmThree_permCentralizer_mulEquiv_gammaAut hH)

end PermCentralizerTheory

/-! ### 4. Involutions `C₂(H)`, Dualities, Polarities, Erratum 4, and Theorem 4 (Section 3.3.3) -/

section IncidenceSystem

/-- Column blocks of `(n, HadamardColBlock H)`, with `i ∈ b` iff `H i b.col = -1`. -/
structure HadamardColBlock {n : Type*} (H : Matrix n n ℝ) where
  /-- Underlying column index in `n`. -/
  col : n

/-- Extensionality for `HadamardColBlock H`. -/
@[ext (iff := false)] theorem HadamardColBlock.ext {n : Type*} {H : Matrix n n ℝ}
    {b₁ b₂ : HadamardColBlock H} (h : b₁.col = b₂.col) : b₁ = b₂ := by cases b₁; cases b₂; congr

/-- Extensionality equivalence for `HadamardColBlock H`. -/
theorem HadamardColBlock.ext_iff {n : Type*} {H : Matrix n n ℝ} {b₁ b₂ : HadamardColBlock H} :
    b₁ = b₂ ↔ b₁.col = b₂.col := ⟨congrArg HadamardColBlock.col, HadamardColBlock.ext⟩

/-- Point-block incidence in `(n, HadamardColBlock H)`: `i ∈ b` iff `H i b.col = -1`. -/
instance instMembershipHadamardColBlock {n : Type*} (H : Matrix n n ℝ) :
    Membership n (HadamardColBlock H) where mem b i := H i b.col = -1

/-- Membership characterization for `HadamardColBlock H`. -/
@[simp, grind =] theorem HadamardColBlock.mem_iff {n : Type*} {H : Matrix n n ℝ} {i : n}
    {b : HadamardColBlock H} : i ∈ b ↔ H i b.col = -1 := by exact Iff.rfl

/-- Canonical equivalence `HadamardColBlock H ≃ n`. -/
def HadamardColBlock.equiv {n : Type*} (H : Matrix n n ℝ) : HadamardColBlock H ≃ n where
  toFun := HadamardColBlock.col; invFun := HadamardColBlock.mk
  left_inv _ := rfl; right_inv _ := rfl

/-- Definitional unfolding of `HadamardColBlock.equiv`. -/
theorem HadamardColBlock.equiv_def {n : Type*} (H : Matrix n n ℝ) : HadamardColBlock.equiv H =
    ⟨HadamardColBlock.col, HadamardColBlock.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Forward application of `HadamardColBlock.equiv H`. -/
@[simp] theorem HadamardColBlock.equiv_apply {n : Type*} (H : Matrix n n ℝ)
    (b : HadamardColBlock H) : HadamardColBlock.equiv H b = b.col := by rfl

/-- Inverse application of `HadamardColBlock.equiv H`. -/
@[simp] theorem HadamardColBlock.equiv_symm_apply {n : Type*} (H : Matrix n n ℝ) (j : n) :
    (HadamardColBlock.equiv H).symm j = ⟨j⟩ := by rfl

end IncidenceSystem

section PolarityAndTheoremFour

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix polarity set of `(n, HadamardColBlock H)` in `monomialSubgroup n`: permutation
matrices `P` with `P * A = Aᵀ * P` and `Pᵀ = P`, where `A = hadamardIncidenceMatrix H`. -/
def hadamardMatrixPolaritySet (H : Matrix n n ℝ) : Set (monomialSubgroup n) :=
  {P | P ∈ permMatSubgroup n ∧
    ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * hadamardIncidenceMatrix H =
      (hadamardIncidenceMatrix H)ᵀ * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) ∧
    ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ =
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)}

/-- Definitional unfolding of `hadamardMatrixPolaritySet`. -/
theorem hadamardMatrixPolaritySet_def (H : Matrix n n ℝ) : hadamardMatrixPolaritySet H =
    {P | P ∈ permMatSubgroup n ∧
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * hadamardIncidenceMatrix H =
        (hadamardIncidenceMatrix H)ᵀ * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) ∧
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ =
        ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)} := by ext P; rfl

/-- Membership characterization for `hadamardMatrixPolaritySet H`. -/
@[simp, grind =] theorem mem_hadamardMatrixPolaritySet_iff {H : Matrix n n ℝ}
    {P : monomialSubgroup n} : P ∈ hadamardMatrixPolaritySet H ↔ P ∈ permMatSubgroup n ∧
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * hadamardIncidenceMatrix H =
        (hadamardIncidenceMatrix H)ᵀ * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) ∧
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ =
        ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) := by exact Iff.rfl

/-- Equivalence with the paper's condition `P * A = Aᵀ * Pᵀ ∧ Pᵀ = P` (Section 3.3.3, line 469).
-/
theorem mem_hadamardMatrixPolaritySet_iff_transpose_right {H : Matrix n n ℝ}
    {P : monomialSubgroup n} : P ∈ hadamardMatrixPolaritySet H ↔ P ∈ permMatSubgroup n ∧
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) * hadamardIncidenceMatrix H =
        (hadamardIncidenceMatrix H)ᵀ * ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ ∧
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ =
        ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) := by
  simp only [mem_hadamardMatrixPolaritySet_iff]
  exact ⟨fun ⟨hp, hc, hs⟩ ↦ ⟨hp, hc.trans (by rw [hs]), hs⟩,
    fun ⟨hp, hc, hs⟩ ↦ ⟨hp, hc.trans (by rw [hs]), hs⟩⟩

/-- Bridge to `Configuration.IsPolarity`: for an involution `σ : Equiv.Perm n` (`σ * σ = 1`),
`permMatSubgroupEquiv n σ` lies in `hadamardMatrixPolaritySet H` iff `σ` induces a
`Configuration.IsPolarity` on `(n, HadamardColBlock H)`. -/
theorem permMatSubgroupEquiv_mem_polaritySet_iff_isPolarity (H : Matrix n n ℝ)
    {σ : Equiv.Perm n} (hσ : σ * σ = 1) :
    ((permMatSubgroupEquiv n σ : permMatSubgroup n) : monomialSubgroup n) ∈
        hadamardMatrixPolaritySet H ↔
      ∃ π : @Configuration.Iso n (HadamardColBlock H)
          (Configuration.Dual (HadamardColBlock H)) (Configuration.Dual n)
          (instMembershipHadamardColBlock H)
          (Configuration.instMembershipDual n (HadamardColBlock H)),
        ⇑(@Configuration.Iso.pointEquiv _ _ _ _ _
            (Configuration.instMembershipDual n (HadamardColBlock H)) π) =
          Configuration.Dual.toDual ∘ HadamardColBlock.mk ∘ σ ∧
        ⇑(@Configuration.Iso.lineEquiv _ _ _ _ _
            (Configuration.instMembershipDual n (HadamardColBlock H)) π) =
          Configuration.Dual.toDual ∘ σ ∘ HadamardColBlock.col ∧
        @Configuration.IsPolarity n (HadamardColBlock H) (instMembershipHadamardColBlock H) π := by
  have hσ_inv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσ
  have hσ_app (i : n) : σ (σ i) = i := by
    simpa [Equiv.Perm.mul_apply] using Equiv.Perm.ext_iff.mp hσ i
  have hP_mat : (((permMatSubgroupEquiv n σ : permMatSubgroup n) : monomialSubgroup n) :
      Matrix.unitaryGroup n ℝ).1 = σ.permMatrix ℝ := by rw [coe_permMatSubgroupEquiv, hσ_inv]
  have hP_comm_iff :
      (((permMatSubgroupEquiv n σ : permMatSubgroup n) : monomialSubgroup n) :
        Matrix.unitaryGroup n ℝ).1 * hadamardIncidenceMatrix H =
          (hadamardIncidenceMatrix H)ᵀ * (((permMatSubgroupEquiv n σ : permMatSubgroup n) :
            monomialSubgroup n) : Matrix.unitaryGroup n ℝ).1 ↔
        ∀ i j, H (σ j) (σ i) = -1 ↔ H i j = -1 := by
    rw [hP_mat]; refine ⟨fun h i j ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
    · have hij := congrFun (congrFun h (σ i)) j
      rw [permMatrix_mul_eq_left_apply, mul_permMatrix_eq_right_apply, hσ_app, hσ_inv,
        Matrix.transpose_apply] at hij
      rw [← hadamardIncidenceMatrix_eq_one_iff, ← hadamardIncidenceMatrix_eq_one_iff, hij]
    · rw [permMatrix_mul_eq_left_apply, mul_permMatrix_eq_right_apply, Matrix.transpose_apply,
        hσ_inv]
      have h' := h (σ i) j; rw [hσ_app] at h'
      by_cases hadj : H (σ i) j = -1 <;> [simp [hadj, h'.mpr hadj]; simp [hadj, mt h'.mp hadj]]
  rw [mem_hadamardMatrixPolaritySet_iff]; constructor
  · rintro ⟨_, hcomm, _⟩
    refine ⟨@Configuration.Iso.mk n (HadamardColBlock H)
      (Configuration.Dual (HadamardColBlock H)) (Configuration.Dual n)
      (instMembershipHadamardColBlock H) (Configuration.instMembershipDual n (HadamardColBlock H))
      { toFun := Configuration.Dual.toDual ∘ HadamardColBlock.mk ∘ σ
        invFun := fun b ↦ σ (Configuration.Dual.ofDual b).col, left_inv := hσ_app
        right_inv := fun b ↦ Configuration.Dual.ofDual.injective (HadamardColBlock.ext (hσ_app _)) }
      { toFun := Configuration.Dual.toDual ∘ σ ∘ HadamardColBlock.col
        invFun := fun i ↦ HadamardColBlock.mk (σ (Configuration.Dual.ofDual i))
        left_inv := fun b ↦ HadamardColBlock.ext (hσ_app _)
        right_inv := fun i ↦ Configuration.Dual.ofDual.injective (hσ_app _) }
      (fun {i b} ↦ by
        change @Membership.mem _ _ (Configuration.instMembershipDual n (HadamardColBlock H))
          (Configuration.Dual.toDual (σ b.col))
          (Configuration.Dual.toDual (HadamardColBlock.mk (σ i))) ↔ i ∈ b
        rw [Configuration.Dual.mem_toDual, HadamardColBlock.mem_iff, HadamardColBlock.mem_iff]
        exact hP_comm_iff.mp hcomm i b.col), rfl, rfl,
      fun i ↦ Configuration.Dual.ofDual.injective (hσ_app i)⟩
  · rintro ⟨π, hpt, hln, _⟩
    refine ⟨(permMatSubgroupEquiv n σ).2, hP_comm_iff.mpr fun i j ↦ ?_,
      by rw [hP_mat, Matrix.transpose_permMatrix, hσ_inv]⟩
    have hm := @Configuration.Iso.mem_iff n (HadamardColBlock H)
      (Configuration.Dual (HadamardColBlock H)) (Configuration.Dual n)
      (instMembershipHadamardColBlock H)
      (Configuration.instMembershipDual n (HadamardColBlock H)) π i ⟨j⟩
    change @Membership.mem _ _ (Configuration.instMembershipDual n (HadamardColBlock H))
        ((@Configuration.Iso.lineEquiv _ _ _ _ _
          (Configuration.instMembershipDual n (HadamardColBlock H)) π) ⟨j⟩)
        ((@Configuration.Iso.pointEquiv _ _ _ _ _
          (Configuration.instMembershipDual n (HadamardColBlock H)) π) i) ↔ H i j = -1 at hm
    rwa [congrFun hpt i, congrFun hln ⟨j⟩] at hm

/-- **Repaired Theorem 4 (Section 3.3.3)**: For symmetric `H`,
`hadamardPermInvolutionSet H = hadamardMatrixPolaritySet H`. -/
theorem thmFour_c2_eq_matrixPolaritySet {H : Matrix n n ℝ} (hH : H.IsHadamard)
    (hSymm : H.IsSymm) : hadamardPermInvolutionSet H = hadamardMatrixPolaritySet H := by
  ext P; rw [mem_hadamardPermInvolutionSet_iff, mem_hadamardPermCentralizerMat_iff,
    mem_hadamardMatrixPolaritySet_iff]
  have hA_symm : (hadamardIncidenceMatrix H)ᵀ = hadamardIncidenceMatrix H := by
    rw [hadamardIncidenceMatrix_transpose, hSymm.eq]
  have hsq_iff : P ^ 2 = 1 ↔ ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)ᵀ =
      ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) := by
    let M : Matrix n n ℝ := ((P : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ)
    refine ⟨fun hsq ↦ ?_, fun hT ↦ ?_⟩
    · have hMM : M * M = 1 := by
        simpa [M, sq, coe_monomialSubgroup_mul, coe_monomialSubgroup_one] using
          congrArg (fun Q : monomialSubgroup n ↦ ((Q : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ))
            hsq
      calc Mᵀ = (Mᵀ * M) * M := by rw [Matrix.mul_assoc, hMM, Matrix.mul_one]
        _ = M := by rw [monomialSubgroup_transpose_mul P, Matrix.one_mul]
    · rw [sq]; apply monomialSubgroup_ext
      simpa [M, coe_monomialSubgroup_mul, coe_monomialSubgroup_one] using
        (by rw [hT] : M * M = M * Mᵀ).trans (monomialSubgroup_mul_transpose P)
  constructor
  · rintro ⟨⟨hperm, hcomm⟩, hsq⟩
    rcases mem_permMatSubgroup.mp hperm with ⟨σ, hPσ⟩; rw [hPσ] at hcomm
    refine ⟨hperm, ?_, hsq_iff.mp hsq⟩
    rw [hA_symm, hPσ]; exact (permMatrix_comm_hadamard_iff_comm_incidence hH σ).mp hcomm
  · rintro ⟨hperm, hcommA, hT⟩
    rcases mem_permMatSubgroup.mp hperm with ⟨σ, hPσ⟩; rw [hA_symm, hPσ] at hcommA
    refine ⟨⟨hperm, ?_⟩, hsq_iff.mpr hT⟩
    rw [hPσ]; exact (permMatrix_comm_hadamard_iff_comm_incidence hH σ).mpr hcommA

/-- **Erratum 4 counterexample (`C₂(H)` is not a group)**: For `Matrix.hadamardFourRegular`,
`hadamardPermInvolutionSet Matrix.hadamardFourRegular` is not closed under multiplication. -/
theorem c2_not_mul_closed_hadamardFourRegular :
    ∃ P ∈ hadamardPermInvolutionSet Matrix.hadamardFourRegular,
      ∃ Q ∈ hadamardPermInvolutionSet Matrix.hadamardFourRegular,
        P * Q ∉ hadamardPermInvolutionSet Matrix.hadamardFourRegular := by
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1; let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let f (τ : Equiv.Perm (Fin 4)) : monomialSubgroup (Fin 4) :=
    ((permMatSubgroupEquiv (Fin 4) τ : permMatSubgroup (Fin 4)) : monomialSubgroup (Fin 4))
  have hmem (τ : Equiv.Perm (Fin 4)) (hτ : τ * τ = 1) :
      f τ ∈ hadamardPermInvolutionSet Matrix.hadamardFourRegular := by
    rw [mem_hadamardPermInvolutionSet_iff, mem_hadamardPermCentralizerMat_iff]
    refine ⟨⟨(permMatSubgroupEquiv (Fin 4) τ).2, ?_⟩, ?_⟩
    · rw [coe_permMatSubgroupEquiv, permMatrix_comm_matrix_iff]
      intro i j; simp [Matrix.hadamardFourRegular_apply]
    · have hpow : permMatSubgroupEquiv (Fin 4) (τ * τ) = 1 := by rw [hτ, map_one]
      rw [map_mul] at hpow
      simpa [f, sq] using
        congrArg (fun x : permMatSubgroup (Fin 4) ↦ (x : monomialSubgroup (Fin 4))) hpow
  refine ⟨f σ₁, hmem σ₁ (by decide), f σ₂, hmem σ₂ (by decide), fun hPQ ↦ ?_⟩
  rw [mem_hadamardPermInvolutionSet_iff] at hPQ
  have hmul : f ((σ₁ * σ₂) * (σ₁ * σ₂)) = 1 := by
    simpa [f, sq, map_mul, Subgroup.coe_mul] using hPQ.2
  have heq : permMatSubgroupEquiv (Fin 4) ((σ₁ * σ₂) * (σ₁ * σ₂)) = 1 := Subtype.ext hmul
  rw [← map_one (permMatSubgroupEquiv (Fin 4))] at heq
  exact (by decide : (σ₁ * σ₂) * (σ₁ * σ₂) ≠ 1) ((permMatSubgroupEquiv (Fin 4)).injective heq)

/-- **Erratum 4 counterexample (polarity set is not a group)**:
`hadamardMatrixPolaritySet Matrix.hadamardFourRegular` is not closed under multiplication. -/
theorem matrixPolaritySet_not_mul_closed_hadamardFourRegular :
    ∃ P ∈ hadamardMatrixPolaritySet Matrix.hadamardFourRegular,
      ∃ Q ∈ hadamardMatrixPolaritySet Matrix.hadamardFourRegular,
        P * Q ∉ hadamardMatrixPolaritySet Matrix.hadamardFourRegular := by
  rw [← thmFour_c2_eq_matrixPolaritySet Matrix.isHadamard_hadamardFourRegular
    Matrix.isSymm_hadamardFourRegular]
  exact c2_not_mul_closed_hadamardFourRegular

/-- **Erratum 4 counterexample (dualities on a nonsymmetric regular self-dual bent Hadamard
matrix do not form a group)**: `H = Matrix.hadamardFourRegular * τ.permMatrix ℝ` (with
`τ = Equiv.swap 1 2 * Equiv.swap 2 3`) is regular Hadamard of order `4` with self-dual bent
sequence `fun _ ↦ 1`, and `P = (Equiv.swap 2 3).permMatrix ℝ` satisfies `P * A * Pᵀ = Aᵀ`,
whereas `P * P = 1` does not. -/
theorem duality_not_mul_closed_nonsymm_hadamard :
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
    let H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.hadamardFourRegular * τ.permMatrix ℝ
    let A : Matrix (Fin 4) (Fin 4) ℝ := hadamardIncidenceMatrix H
    let P : Matrix (Fin 4) (Fin 4) ℝ := Equiv.Perm.permMatrix ℝ (Equiv.swap 2 3)
    H.IsRegularHadamard 2 ∧ H.IsSelfDualBentSeq (fun _ : Fin 4 ↦ 1) ∧
      P * A * Pᵀ = Aᵀ ∧ P * P = 1 ∧ (P * P) * A * (P * P)ᵀ ≠ Aᵀ := by
  intro τ H A P
  have hH_entry (i j : Fin 4) : H i j = Matrix.hadamardFourRegular i (τ⁻¹ j) :=
    mul_permMatrix_eq_right_apply Matrix.hadamardFourRegular τ i j
  have hU_mul : τ.permMatrix ℝ * (τ.permMatrix ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hU_tmul : (τ.permMatrix ℝ)ᵀ * τ.permMatrix ℝ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hH_had : H.IsHadamard := by
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · rw [hH_entry, Unitary.mem_iff_eq_one_or_eq_neg_one]
      exact Matrix.isHadamard_hadamardFourRegular.apply_eq_one_or_neg_one_of_trivialStar i (τ⁻¹ j)
    · simp only [H, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (τ.permMatrix ℝ), hU_mul, Matrix.one_mul]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHadamard_hadamardFourRegular.mul_transpose
    · simp only [H, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Matrix.hadamardFourRegularᵀ,
        show Matrix.hadamardFourRegularᵀ * Matrix.hadamardFourRegular = (4 : ℝ) • 1 by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.isHadamard_hadamardFourRegular.transpose_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hU_tmul]
      norm_num
  have hH_reg : H.IsRegularHadamard 2 := Matrix.isRegularHadamard_iff.mpr ⟨hH_had,
    fun i ↦ (Fintype.sum_equiv τ⁻¹ _ _ (hH_entry i)).trans
      (Matrix.isRegularHadamard_hadamardFourRegular.row_sum i),
    fun j ↦ by simpa [hH_entry] using Matrix.isRegularHadamard_hadamardFourRegular.col_sum (τ⁻¹ j)⟩
  have hA_eq : A = τ.permMatrix ℝ := by
    ext i j; dsimp [A]; by_cases hij : τ i = j
    · have hHneg : H i j = -1 := by
        rw [hH_entry, Matrix.hadamardFourRegular_apply, ite_eq_left_iff.mpr fun h ↦
          False.elim (h (by rw [← hij]; exact (τ.symm_apply_apply i).symm))]
      rw [hadamardIncidenceMatrix_of_eq_neg_one hHneg]; simp [hij]
    · have hij' : i ≠ τ⁻¹ j := fun h ↦ hij (by rw [h]; exact τ.apply_symm_apply j)
      have hHne : H i j ≠ -1 := by
        rw [hH_entry, Matrix.hadamardFourRegular_apply,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hij' h)]; norm_num
      rw [hadamardIncidenceMatrix_of_ne_neg_one hHne]; simp [hij]
  have hP_sq : P * P = 1 := by
    dsimp [P]; rw [← Matrix.permMatrix_mul,
      show Equiv.swap (2 : Fin 4) 3 * Equiv.swap 2 3 = 1 by decide, Matrix.permMatrix_one]
  refine ⟨hH_reg, hH_reg.isSelfDualBentSeq_const_one (by norm_num), ?_, hP_sq, fun heq ↦ ?_⟩
  · dsimp [P]; rw [hA_eq, Matrix.transpose_permMatrix, Matrix.transpose_permMatrix,
      ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul,
      show (Equiv.swap (2 : Fin 4) 3)⁻¹ * (τ * Equiv.swap 2 3) = τ⁻¹ by dsimp [τ]; decide]
  · rw [hP_sq, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hA_eq,
      Matrix.transpose_permMatrix] at heq
    have h12 := congrFun (congrFun heq 1) 2
    have hL : τ.permMatrix ℝ 1 2 = 1 := by simp [show τ 1 = 2 by decide]
    have hR : (τ⁻¹).permMatrix ℝ 1 2 = 0 := by simp [show τ.symm 1 ≠ 2 by decide]
    linarith

/-- Non-vacuous witness instantiating `Configuration.IsPolarity` and
`thmFour_c2_eq_matrixPolaritySet` on `Matrix.hadamardFourRegular` via `σ = Equiv.swap 0 1`. -/
theorem polarity_witness_hadamardFourRegular :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    ((permMatSubgroupEquiv (Fin 4) σ : permMatSubgroup (Fin 4)) : monomialSubgroup (Fin 4)) ∈
        hadamardMatrixPolaritySet Matrix.hadamardFourRegular ∧
      ∃ π : @Configuration.Iso (Fin 4) (HadamardColBlock Matrix.hadamardFourRegular)
          (Configuration.Dual (HadamardColBlock Matrix.hadamardFourRegular))
          (Configuration.Dual (Fin 4))
          (instMembershipHadamardColBlock Matrix.hadamardFourRegular)
          (Configuration.instMembershipDual (Fin 4) (HadamardColBlock Matrix.hadamardFourRegular)),
        @Configuration.IsPolarity (Fin 4) (HadamardColBlock Matrix.hadamardFourRegular)
          (instMembershipHadamardColBlock Matrix.hadamardFourRegular) π := by
  intro σ
  have hσ : σ * σ = 1 := by decide
  have hc2 : ((permMatSubgroupEquiv (Fin 4) σ : permMatSubgroup (Fin 4)) :
      monomialSubgroup (Fin 4)) ∈ hadamardPermInvolutionSet Matrix.hadamardFourRegular := by
    rw [mem_hadamardPermInvolutionSet_iff, mem_hadamardPermCentralizerMat_iff]
    refine ⟨⟨(permMatSubgroupEquiv (Fin 4) σ).2, ?_⟩, ?_⟩
    · rw [coe_permMatSubgroupEquiv, permMatrix_comm_matrix_iff]
      intro i j; simp [Matrix.hadamardFourRegular_apply]
    · have hpow : permMatSubgroupEquiv (Fin 4) (σ * σ) = 1 := by rw [hσ, map_one]
      rw [map_mul] at hpow
      simpa [sq] using
        congrArg (fun x : permMatSubgroup (Fin 4) ↦ (x : monomialSubgroup (Fin 4))) hpow
  have hpol : ((permMatSubgroupEquiv (Fin 4) σ : permMatSubgroup (Fin 4)) :
      monomialSubgroup (Fin 4)) ∈ hadamardMatrixPolaritySet Matrix.hadamardFourRegular := by
    rw [← thmFour_c2_eq_matrixPolaritySet Matrix.isHadamard_hadamardFourRegular
      Matrix.isSymm_hadamardFourRegular]
    exact hc2
  obtain ⟨π, -, -, hπ⟩ :=
    (permMatSubgroupEquiv_mem_polaritySet_iff_isPolarity Matrix.hadamardFourRegular hσ).mp hpol
  exact ⟨hpol, π, hπ⟩

end PolarityAndTheoremFour

end Papers.arxiv_2203_16439
