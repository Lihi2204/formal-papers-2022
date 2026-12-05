module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v1),
https://arxiv.org/abs/2205.00595v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.ExplicitH14
public import Papers.arxiv_2205_00595.RealFixedSet
public import Papers.arxiv_2205_00595.SolidTorusBoundary

/-!
# Main Trisection Theorem for $\mathbb{CP}^2_9$ and Vertex Image Table

Formalization of the assembly of **Theorem 5.1** (`\label{main}`, `CP2paper.tex` lines 467–477,
582–597, 674–681), the Section 6 vertex image table (`CP2paper.tex` lines 684–692), the induced
$T$-fixed restriction $|\mathbb{R}\mathbb{P}^2_6| \simeq_t \mathbb{R}\mathbb{P}^2$, and two
source-discrepancy counterexamples for Richard Evan Schwartz, *Trisecting the $9$-vertex
complex projective plane* (`arXiv:2205.00595v1`), proved under standard Lean axioms.

## Main declarations

* `h17`, `h47`, `partialBSet`, `hPartialB`: symmetric solid-torus homeomorphisms
  $h_{17} : B_{17} \simeq_t \beta_{17}$ and $h_{47} : B_{47} \simeq_t \beta_{47}$, boundary
  subspaces $\partial B_j$, and glued $S$- and $T$-equivariant boundary homeomorphisms
  $h_{\partial B_j} : \partial B_j \simeq_t \partial \beta_j$.
* `hB`, `hSubdiv`, `hMain`: radial coning homeomorphisms $h_{B_j} : B_j \simeq_t \beta_j$ and the
  glued equivariant homeomorphisms $|\mathrm{subdiv}(\mathbb{CP}^2_9)| \simeq_t \mathbb{CP}^2$ and
  $|\mathbb{CP}^2_9| \simeq_t \mathbb{CP}^2$.
* `main_theorem`: packaged proof of **Theorem 5.1**.
* `hMainFixedReal`, `hMainFixedReal_rp2RealS`: induced $S$-equivariant homeomorphism
  $|\mathbb{R}\mathbb{P}^2_6| \simeq_t \mathbb{R}\mathbb{P}^2$ on the $T$-fixed locus.
* `hSubdiv_vertex_one`, `hSubdiv_vertex_mid14`, `hSubdiv_vertex_center147`, `hSubdiv_mid56`,
  `hSubdiv_vertex_two`, `hMain_vertex_two`, `hSubdiv_bary259`: Section 6 vertex image table.
* `not_exists_equivariant_sigmaComplexLit`, `point_one_one_I_not_mem_beta14_diff`,
  `point_I_zero_mem_beta14_diff`: source-discrepancy counterexamples.
-/

public section

namespace Papers.arxiv_2205_00595

open Metric Set Function Topology TauCeti TauCeti.ComplexProjectiveSpace
open Papers.arxiv_2205_00595.ComplexProjectiveTrisection
open Papers.arxiv_2205_00595.CP2Nine
open Papers.arxiv_2205_00595.FlatTorusIsometry
open Papers.arxiv_2205_00595.ExplicitFoliation
open Papers.arxiv_2205_00595.RealCase
open Papers.arxiv_2205_00595.RealFixedSet
open Papers.arxiv_2205_00595.SolidTorus

noncomputable section

/-! ### 0. Restriction Helper and Symmetry Lemmas -/

private def restrictHomeo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) {S : Set α} {T : Set β} (h : ∀ x, e x ∈ T ↔ x ∈ S) : S ≃ₜ T where
  toFun x := ⟨e x.1, (h x.1).2 x.2⟩
  invFun y := ⟨e.symm y.1, (h (e.symm y.1)).1 (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _

/-- `subdivRealS` shifts membership in the trisection pieces `cp2BSet j` by `j ↦ j + 1`. -/
theorem subdivRealS_mem_cp2BSet_iff (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    subdivRealS x ∈ cp2BSet (j + 1) ↔ x ∈ cp2BSet j := by
  rw [← subdivRealS_image_cp2BSet j, subdivRealS.injective.mem_set_image]

/-- `subdivRealT` preserves membership in each trisection piece `cp2BSet j`. -/
theorem subdivRealT_mem_cp2BSet_iff (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    subdivRealT x ∈ cp2BSet j ↔ x ∈ cp2BSet j := by
  conv_lhs => rw [← subdivRealT_image_cp2BSet j]
  exact subdivRealT.injective.mem_set_image

private lemma subdivRealS_symm_mem_cp2BSet_iff (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    subdivRealS.symm x ∈ cp2BSet j ↔ x ∈ cp2BSet (j + 1) := by
  rw [← subdivRealS_mem_cp2BSet_iff j (subdivRealS.symm x), subdivRealS.apply_symm_apply]

private lemma subdivRealS_symm_eq_sq (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    subdivRealS.symm x = subdivRealS (subdivRealS x) := by
  apply subdivRealS.injective; rw [subdivRealS.apply_symm_apply, subdivRealS_pow_three]

private lemma subdivRealS_symm_comm_subdivRealT
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    subdivRealS.symm (subdivRealT x) = subdivRealT (subdivRealS.symm x) := by
  apply subdivRealS.injective
  rw [subdivRealS.apply_symm_apply, subdivRealS_subdivRealT_comm, subdivRealS.apply_symm_apply]

private lemma sigmaComplex_pow_three (p : ComplexProjectiveSpace 2) :
    sigmaComplex (sigmaComplex (sigmaComplex p)) = p := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [sigmaComplex_mk, sigmaComplex_mk, sigmaComplex_mk]
    refine congrArg (ComplexProjectiveSpace.mk 2) (Subtype.ext (PiLp.ext fun i ↦ ?_))
    have hsub : i - 1 - 1 - 1 = i := by fin_cases i <;> rfl
    simp [sigmaLinearIsometry_apply, hsub]

private lemma sigmaComplex_symm_eq_sq (p : ComplexProjectiveSpace 2) :
    sigmaComplex.symm p = sigmaComplex (sigmaComplex p) := by
  apply sigmaComplex.injective; rw [sigmaComplex.apply_symm_apply, sigmaComplex_pow_three]

private lemma sigmaComplex_symm_mem_beta_iff (j : Fin 3) (p : ComplexProjectiveSpace 2) :
    sigmaComplex.symm p ∈ beta j ↔ p ∈ beta (j + 1) := by
  rw [← sigmaComplex_mem_beta_iff j (sigmaComplex.symm p), sigmaComplex.apply_symm_apply]

private lemma sigmaComplex_symm_comm_tauComplex (p : ComplexProjectiveSpace 2) :
    sigmaComplex.symm (tauComplex p) = tauComplex (sigmaComplex.symm p) := by
  apply sigmaComplex.injective
  rw [sigmaComplex.apply_symm_apply, sigmaComplex_comm_tauComplex, sigmaComplex.apply_symm_apply]

/-- `subdivRealS` maps $B_{17}$ into $B_{14}$. -/
theorem subdivRealS_mem_B14Set_of_B17Set
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ B17Set) :
    subdivRealS x ∈ B14Set :=
  ⟨(subdivRealS_mem_cp2BSet_iff 2 x).2 hx.2, (subdivRealS_mem_cp2BSet_iff 0 x).2 hx.1⟩

/-- `subdivRealS.symm` maps $B_{47}$ into $B_{14}$. -/
theorem subdivRealS_symm_mem_B14Set_of_B47Set
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ B47Set) :
    subdivRealS.symm x ∈ B14Set :=
  ⟨(subdivRealS_symm_mem_cp2BSet_iff 0 x).2 hx.1, (subdivRealS_symm_mem_cp2BSet_iff 1 x).2 hx.2⟩

/-- `subdivRealT` preserves $B_{17}$. -/
theorem subdivRealT_mem_B17Set
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ B17Set) :
    subdivRealT x ∈ B17Set :=
  ⟨(subdivRealT_mem_cp2BSet_iff 0 x).2 hx.1, (subdivRealT_mem_cp2BSet_iff 2 x).2 hx.2⟩

/-- `subdivRealT` preserves $B_{47}$. -/
theorem subdivRealT_mem_B47Set
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ B47Set) :
    subdivRealT x ∈ B47Set :=
  ⟨(subdivRealT_mem_cp2BSet_iff 1 x).2 hx.1, (subdivRealT_mem_cp2BSet_iff 2 x).2 hx.2⟩

/-! ### 1. Solid-Torus Gluing $h_{17}$, $h_{47}$, and $h_{\partial B_j}$ -/

/-- Solid-torus homeomorphism $h_{17} = \Sigma^{-1} \circ h_{14} \circ S : B_{17} \simeq_t
\beta_{17}$. -/
def h17 : B17Set ≃ₜ beta17 :=
  ((restrictHomeo subdivRealS fun x ↦ by
      have h0 := subdivRealS_mem_cp2BSet_iff 0 x
      have h2 := subdivRealS_mem_cp2BSet_iff 2 x
      simp only [zero_add, show (2 + 1 : Fin 3) = 0 by decide] at h0 h2
      change (subdivRealS x ∈ cp2BSet 0 ∧ subdivRealS x ∈ cp2BSet 1) ↔
        (x ∈ cp2BSet 0 ∧ x ∈ cp2BSet 2)
      rw [h2, h0, and_comm]).trans h14).trans
    (restrictHomeo sigmaComplex.symm fun p ↦ by
      change (sigmaComplex.symm p ∈ beta 0 ∧ sigmaComplex.symm p ∈ beta 2) ↔
        (p ∈ beta 0 ∧ p ∈ beta 1)
      rw [sigmaComplex_symm_mem_beta_iff 0, sigmaComplex_symm_mem_beta_iff 2]
      simp only [zero_add, show (2 + 1 : Fin 3) = 0 by decide, and_comm])

/-- Solid-torus homeomorphism $h_{47} = \Sigma \circ h_{14} \circ S^{-1} : B_{47} \simeq_t
\beta_{47}$. -/
def h47 : B47Set ≃ₜ beta47 :=
  ((restrictHomeo subdivRealS.symm fun x ↦ by
      change (subdivRealS.symm x ∈ cp2BSet 0 ∧ subdivRealS.symm x ∈ cp2BSet 1) ↔
        (x ∈ cp2BSet 1 ∧ x ∈ cp2BSet 2)
      rw [subdivRealS_symm_mem_cp2BSet_iff 0, subdivRealS_symm_mem_cp2BSet_iff 1]; rfl).trans
    h14).trans
    (restrictHomeo sigmaComplex fun p ↦ by
      have h0 := sigmaComplex_mem_beta_iff 0 p
      have h1 := sigmaComplex_mem_beta_iff 1 p
      simp only [zero_add, show (1 + 1 : Fin 3) = 2 by decide] at h0 h1
      change (sigmaComplex p ∈ beta 1 ∧ sigmaComplex p ∈ beta 2) ↔
        (p ∈ beta 0 ∧ p ∈ beta 1)
      rw [h0, h1])

private lemma h17_apply_val_aux (x : B17Set) :
    (h17 x : ComplexProjectiveSpace 2) =
      sigmaComplex.symm (h14 ⟨subdivRealS x.1, subdivRealS_mem_B14Set_of_B17Set x.2⟩) := rfl

private lemma h47_apply_val_aux (x : B47Set) :
    (h47 x : ComplexProjectiveSpace 2) =
      sigmaComplex (h14 ⟨subdivRealS.symm x.1, subdivRealS_symm_mem_B14Set_of_B47Set x.2⟩) := rfl

@[simp] theorem h17_apply_val (x : B17Set) :
    (h17 x : ComplexProjectiveSpace 2) =
      sigmaComplex.symm (h14 ⟨subdivRealS x.1, subdivRealS_mem_B14Set_of_B17Set x.2⟩) :=
  h17_apply_val_aux x

@[simp] theorem h47_apply_val (x : B47Set) :
    (h47 x : ComplexProjectiveSpace 2) =
      sigmaComplex (h14 ⟨subdivRealS.symm x.1, subdivRealS_symm_mem_B14Set_of_B47Set x.2⟩) :=
  h47_apply_val_aux x

/-- `h17` extends `h147` on $B_{147} \subseteq B_{17}$. -/
theorem h17_eq_h147 (x : B147Set) :
    (h17 ⟨x.1, ⟨x.2.1.1, x.2.2⟩⟩ : ComplexProjectiveSpace 2) =
      (h147 x : ComplexProjectiveSpace 2) := by
  rw [h17_apply_val, h14_eq_h147 ⟨subdivRealS x.1, subdivRealS_mem_B147Set x.2⟩,
    h147_subdivRealS x.2, sigmaComplex.symm_apply_apply]

/-- `h47` extends `h147` on $B_{147} \subseteq B_{47}$. -/
theorem h47_eq_h147 (x : B147Set) :
    (h47 ⟨x.1, ⟨x.2.1.2, x.2.2⟩⟩ : ComplexProjectiveSpace 2) =
      (h147 x : ComplexProjectiveSpace 2) := by
  have hSx : subdivRealS.symm x.1 ∈ B147Set := by
    rw [subdivRealS_symm_eq_sq]; exact subdivRealS_mem_B147Set (subdivRealS_mem_B147Set x.2)
  rw [h47_apply_val, h14_eq_h147 ⟨subdivRealS.symm x.1, hSx⟩, ← h147_subdivRealS hSx]
  exact congrArg (fun z : B147Set ↦ (h147 z : ComplexProjectiveSpace 2))
    (Subtype.ext (subdivRealS.apply_symm_apply x.1))

/-- `h17` conjugates `subdivRealT` to `tauComplex` on $B_{17}$. -/
theorem h17_subdivRealT (x : B17Set) :
    (h17 ⟨subdivRealT x.1, subdivRealT_mem_B17Set x.2⟩ : ComplexProjectiveSpace 2) =
      tauComplex (h17 x) := by
  let y : B14Set := ⟨subdivRealS x.1, subdivRealS_mem_B14Set_of_B17Set x.2⟩
  rw [h17_apply_val, h17_apply_val,
    show (⟨subdivRealS (subdivRealT x.1), _⟩ : B14Set) =
      ⟨subdivRealT y.1,
        subdivRealT_mem_B14Set y.2⟩ from Subtype.ext (subdivRealS_subdivRealT_comm x.1),
    h14_subdivRealT y, sigmaComplex_symm_comm_tauComplex]

/-- `h47` conjugates `subdivRealT` to `tauComplex` on $B_{47}$. -/
theorem h47_subdivRealT (x : B47Set) :
    (h47 ⟨subdivRealT x.1, subdivRealT_mem_B47Set x.2⟩ : ComplexProjectiveSpace 2) =
      tauComplex (h47 x) := by
  let y : B14Set := ⟨subdivRealS.symm x.1, subdivRealS_symm_mem_B14Set_of_B47Set x.2⟩
  rw [h47_apply_val, h47_apply_val,
    show (⟨subdivRealS.symm (subdivRealT x.1), _⟩ : B14Set) =
      ⟨subdivRealT y.1, subdivRealT_mem_B14Set y.2⟩
      from Subtype.ext (subdivRealS_symm_comm_subdivRealT x.1),
    h14_subdivRealT y, sigmaComplex_comm_tauComplex]

/-- The combinatorial boundary $\partial B_j \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
@[expose] def partialBSet : Fin 3 → Set (AbstractSimplicialComplex.Realization cp2NineSubdiv)
  | ⟨0, _⟩ => B14Set ∪ B17Set
  | ⟨1, _⟩ => B14Set ∪ B47Set
  | ⟨2, _⟩ => B17Set ∪ B47Set

@[simp] theorem partialBSet_zero : partialBSet 0 = B14Set ∪ B17Set := rfl
@[simp] theorem partialBSet_one : partialBSet 1 = B14Set ∪ B47Set := rfl
@[simp] theorem partialBSet_two : partialBSet 2 = B17Set ∪ B47Set := rfl

/-- `subdivRealS` shifts membership in $\partial B_j$ by $j \mapsto j + 1$. -/
theorem subdivRealS_mem_partialBSet_iff (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    subdivRealS x ∈ partialBSet (j + 1) ↔ x ∈ partialBSet j := by
  have h0 := subdivRealS_mem_cp2BSet_iff 0 x
  have h1 := subdivRealS_mem_cp2BSet_iff 1 x
  have h2 := subdivRealS_mem_cp2BSet_iff 2 x
  simp only [zero_add, show (1 + 1 : Fin 3) = 2 by decide,
    show (2 + 1 : Fin 3) = 0 by decide] at h0 h1 h2
  have hB14 (y : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
      y ∈ B14Set ↔ y ∈ cp2BSet 0 ∧ y ∈ cp2BSet 1 := Iff.rfl
  have hB17 (y : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
      y ∈ B17Set ↔ y ∈ cp2BSet 0 ∧ y ∈ cp2BSet 2 := Iff.rfl
  have hB47 (y : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
      y ∈ B47Set ↔ y ∈ cp2BSet 1 ∧ y ∈ cp2BSet 2 := Iff.rfl
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add,
      show (1 + 1 : Fin 3) = 2 by decide, show (2 + 1 : Fin 3) = 0 by decide,
      partialBSet_zero, partialBSet_one, partialBSet_two, mem_union, hB14, hB17, hB47,
      h0, h1, h2]
  · rw [or_comm]; exact or_congr_right and_comm
  · rw [or_comm]; exact or_congr_right and_comm
  · exact or_congr and_comm and_comm

/-- `subdivRealT` preserves membership in each boundary $\partial B_j$. -/
theorem subdivRealT_mem_partialBSet_iff (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    subdivRealT x ∈ partialBSet j ↔ x ∈ partialBSet j := by
  have h0 := subdivRealT_mem_cp2BSet_iff 0 x
  have h1 := subdivRealT_mem_cp2BSet_iff 1 x
  have h2 := subdivRealT_mem_cp2BSet_iff 2 x
  have hB14 (y : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
      y ∈ B14Set ↔ y ∈ cp2BSet 0 ∧ y ∈ cp2BSet 1 := Iff.rfl
  have hB17 (y : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
      y ∈ B17Set ↔ y ∈ cp2BSet 0 ∧ y ∈ cp2BSet 2 := Iff.rfl
  have hB47 (y : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
      y ∈ B47Set ↔ y ∈ cp2BSet 1 ∧ y ∈ cp2BSet 2 := Iff.rfl
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      partialBSet_zero, partialBSet_one, partialBSet_two, mem_union, hB14, hB17, hB47,
      h0, h1, h2]

private lemma subdivRealS_apply_core (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    (subdivRealS x).1 (.orig (coreVert (j + 1))) = x.1 (.orig (coreVert j)) := by
  rw [subdivRealS_val, Finsupp.mapDomain_equiv_apply (f := subdivPermS)]
  congr 1; fin_cases j <;> decide

private lemma subdivRealT_apply_core (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    (subdivRealT x).1 (.orig (coreVert j)) = x.1 (.orig (coreVert j)) := by
  rw [subdivRealT_val, Finsupp.mapDomain_equiv_apply (f := subdivPermT), subdivPermT_symm]
  congr 1; fin_cases j <;> decide

/-- Characterization of $\partial B_j$ as the locus in $B_j$ where the cone apex coordinate
vanishes. -/
theorem mem_partialBSet_iff (j : Fin 3)
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    x ∈ partialBSet j ↔ x ∈ cp2BSet j ∧ x.1 (.orig (coreVert j)) = 0 := by
  have h0 (y : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
      y ∈ partialBSet 0 ↔ y ∈ cp2BSet 0 ∧ y.1 (.orig (coreVert 0)) = 0 := by
    change y.1.support ∈ B14 ∨ y.1.support ∈ B17 ↔ y.1.support ∈ cp2B 0 ∧ y.1 (.orig 0) = 0
    have hsup : (y.1.support ∈ B14 ∨ y.1.support ∈ B17) ↔ y.1.support ∈ B14 ⊔ B17 := Iff.rfl
    rw [hsup, ← link_cp2B_zero, PreAbstractSimplicialComplex.mem_link_nonempty]
    have hne : y.1.support.Nonempty := (AbstractSimplicialComplex.support_mem cp2NineSubdiv y).1
    simp only [hne, true_and, Finset.disjoint_singleton_right, Finsupp.mem_support_iff, not_not]
    refine ⟨fun ⟨hz, _, τ, hτ, hsub⟩ ↦ ⟨⟨hne, τ, hτ, Finset.subset_union_left.trans hsub⟩, hz⟩,
      fun ⟨hmem, hz⟩ ↦ ⟨hz, by rw [Finset.union_singleton]; exact (isCone_cp2B 0).insert_mem hmem⟩⟩
  fin_cases j
  · exact h0 x
  · dsimp only [Fin.mk_one]
    rw [show (1 : Fin 3) = 0 + 1 by rfl, ← subdivRealS.apply_symm_apply x,
      subdivRealS_mem_partialBSet_iff 0, subdivRealS_mem_cp2BSet_iff 0, subdivRealS_apply_core 0]
    exact h0 (subdivRealS.symm x)
  · dsimp only [Fin.reduceFinMk]
    rw [show (2 : Fin 3) = 1 + 1 by decide, ← subdivRealS.apply_symm_apply x,
      subdivRealS_mem_partialBSet_iff 1, subdivRealS_mem_cp2BSet_iff 1, subdivRealS_apply_core 1,
      show (1 : Fin 3) = 0 + 1 by rfl, ← subdivRealS.apply_symm_apply (subdivRealS.symm x),
      subdivRealS_mem_partialBSet_iff 0, subdivRealS_mem_cp2BSet_iff 0, subdivRealS_apply_core 0]
    exact h0 (subdivRealS.symm (subdivRealS.symm x))

private lemma sigmaComplex_mem_partialBeta_iff (j : Fin 3) (p : ComplexProjectiveSpace 2) :
    sigmaComplex p ∈ partialBeta (j + 1) ↔ p ∈ partialBeta j := by
  rw [partialBeta_eq (j + 1), partialBeta_eq j, mem_union, mem_union, mem_inter_iff, mem_inter_iff,
    mem_inter_iff, mem_inter_iff, show j + 1 + 1 = (j + 1) + 1 from rfl,
    show j + 1 + 2 = (j + 2) + 1 by abel,
    sigmaComplex_mem_beta_iff j, sigmaComplex_mem_beta_iff (j + 1),
    sigmaComplex_mem_beta_iff (j + 2)]

private def hPartialB0ToFun (x : partialBSet 0) : partialBeta 0 := by
  classical
  exact if hx : x.1 ∈ B14Set then
    ⟨(h14 ⟨x.1, hx⟩).1, partialBeta_zero.symm.subset (Or.inl (h14 ⟨x.1, hx⟩).2)⟩
  else
    have hx17 : x.1 ∈ B17Set := x.2.resolve_left hx
    ⟨(h17 ⟨x.1, hx17⟩).1, partialBeta_zero.symm.subset (Or.inr (h17 ⟨x.1, hx17⟩).2)⟩

private lemma hPartialB0ToFun_of_B14 {x : partialBSet 0} (hx : x.1 ∈ B14Set) :
    (hPartialB0ToFun x : ComplexProjectiveSpace 2) = h14 ⟨x.1, hx⟩ := by
  classical
  change (if hx' : x.1 ∈ B14Set then (⟨(h14 ⟨x.1, hx'⟩).1, _⟩ : partialBeta 0) else _).1 = _
  rw [dite_eq_left hx]

private lemma hPartialB0ToFun_of_B17 {x : partialBSet 0} (hx : x.1 ∈ B17Set) :
    (hPartialB0ToFun x : ComplexProjectiveSpace 2) = h17 ⟨x.1, hx⟩ := by
  classical
  by_cases hx14 : x.1 ∈ B14Set
  · rw [hPartialB0ToFun_of_B14 hx14, h14_eq_h147 ⟨x.1, ⟨hx14, hx.2⟩⟩,
      h17_eq_h147 ⟨x.1, ⟨hx14, hx.2⟩⟩]
  · change (if hx' : x.1 ∈ B14Set then _ else (⟨(h17 ⟨x.1, _⟩).1, _⟩ : partialBeta 0)).1 = _
    rw [dite_eq_right hx14]

private def hPartialB0InvFun (p : partialBeta 0) : partialBSet 0 := by
  classical
  exact if hp : p.1 ∈ beta14 then
    ⟨(h14.symm ⟨p.1, hp⟩).1, Or.inl (h14.symm ⟨p.1, hp⟩).2⟩
  else
    have hp17 : p.1 ∈ beta17 := (partialBeta_zero.subset p.2).resolve_left hp
    ⟨(h17.symm ⟨p.1, hp17⟩).1, Or.inr (h17.symm ⟨p.1, hp17⟩).2⟩

private lemma hPartialB0InvFun_of_beta14 {p : partialBeta 0} (hp : p.1 ∈ beta14) :
    (hPartialB0InvFun p).1 = (h14.symm ⟨p.1, hp⟩).1 := by
  classical
  change (if hp' : p.1 ∈ beta14 then (⟨(h14.symm ⟨p.1, hp'⟩).1, _⟩ : partialBSet 0) else _).1 = _
  rw [dite_eq_left hp]

private lemma hPartialB0InvFun_of_beta17 {p : partialBeta 0} (hp : p.1 ∈ beta17) :
    (hPartialB0InvFun p).1 = (h17.symm ⟨p.1, hp⟩).1 := by
  classical
  by_cases hp14 : p.1 ∈ beta14
  · rw [hPartialB0InvFun_of_beta14 hp14]
    let z : B147Set := h147.symm ⟨p.1, ⟨hp14, hp.2⟩⟩
    have h1 : h14 ⟨z.1, b147Set_subset_B14Set z.2⟩ = ⟨p.1, hp14⟩ :=
      Subtype.ext ((h14_eq_h147 z).trans (congrArg Subtype.val (h147.apply_symm_apply _)))
    have h2 : h17 ⟨z.1, ⟨z.2.1.1, z.2.2⟩⟩ = ⟨p.1, hp⟩ :=
      Subtype.ext ((h17_eq_h147 z).trans (congrArg Subtype.val (h147.apply_symm_apply _)))
    rw [congrArg Subtype.val (h14.symm_apply_eq.2 h1.symm),
      congrArg Subtype.val (h17.symm_apply_eq.2 h2.symm)]
  · change (if hp' : p.1 ∈ beta14 then _ else (⟨(h17.symm ⟨p.1, _⟩).1, _⟩ : partialBSet 0)).1 = _
    rw [dite_eq_right hp14]

private def hPartialB0 : partialBSet 0 ≃ₜ partialBeta 0 := by
  have hcl14 : IsClosed B14Set := (isClosed_cp2BSet 0).inter (isClosed_cp2BSet 1)
  have hcl17 : IsClosed B17Set := (isClosed_cp2BSet 0).inter (isClosed_cp2BSet 2)
  have : CompactSpace (partialBSet 0) :=
    isCompact_iff_compactSpace.mp (hcl14.union hcl17).isCompact
  have hleft : Function.LeftInverse hPartialB0InvFun hPartialB0ToFun := fun x ↦ by
    apply Subtype.ext; rcases x.2 with hx14 | hx17
    · have hp : (hPartialB0ToFun x).1 ∈ beta14 := by
        rw [hPartialB0ToFun_of_B14 hx14]; exact (h14 ⟨x.1, hx14⟩).2
      rw [hPartialB0InvFun_of_beta14 hp,
        show (⟨(hPartialB0ToFun x).1, hp⟩ : beta14) = h14 ⟨x.1, hx14⟩ from
          Subtype.ext (hPartialB0ToFun_of_B14 hx14), Homeomorph.symm_apply_apply]
    · have hp : (hPartialB0ToFun x).1 ∈ beta17 := by
        rw [hPartialB0ToFun_of_B17 hx17]; exact (h17 ⟨x.1, hx17⟩).2
      rw [hPartialB0InvFun_of_beta17 hp,
        show (⟨(hPartialB0ToFun x).1, hp⟩ : beta17) = h17 ⟨x.1, hx17⟩ from
          Subtype.ext (hPartialB0ToFun_of_B17 hx17), Homeomorph.symm_apply_apply]
  have hright : Function.RightInverse hPartialB0InvFun hPartialB0ToFun := fun p ↦ by
    apply Subtype.ext; rcases partialBeta_zero.subset p.2 with hp14 | hp17
    · have hx : (hPartialB0InvFun p).1 ∈ B14Set := by
        rw [hPartialB0InvFun_of_beta14 hp14]; exact (h14.symm ⟨p.1, hp14⟩).2
      rw [hPartialB0ToFun_of_B14 hx,
        show (⟨(hPartialB0InvFun p).1, hx⟩ : B14Set) = h14.symm ⟨p.1, hp14⟩ from
          Subtype.ext (hPartialB0InvFun_of_beta14 hp14), Homeomorph.apply_symm_apply]
    · have hx : (hPartialB0InvFun p).1 ∈ B17Set := by
        rw [hPartialB0InvFun_of_beta17 hp17]; exact (h17.symm ⟨p.1, hp17⟩).2
      rw [hPartialB0ToFun_of_B17 hx,
        show (⟨(hPartialB0InvFun p).1, hx⟩ : B17Set) = h17.symm ⟨p.1, hp17⟩ from
          Subtype.ext (hPartialB0InvFun_of_beta17 hp17), Homeomorph.apply_symm_apply]
  have hcont : Continuous hPartialB0ToFun := by
    let S14 : Set (partialBSet 0) := {x | x.1 ∈ B14Set}
    let S17 : Set (partialBSet 0) := {x | x.1 ∈ B17Set}
    have huniv : (Set.univ : Set (partialBSet 0)) = S14 ∪ S17 := by
      ext x; exact ⟨fun _ ↦ x.2, fun _ ↦ trivial⟩
    have hc14 : ContinuousOn hPartialB0ToFun S14 := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (Continuous.subtype_mk (continuous_subtype_val.comp (h14.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) fun q ↦ q.2)))
        fun q ↦ partialBeta_zero.symm.subset (Or.inl (h14 ⟨q.1.1, q.2⟩).2)).congr fun q ↦
          Subtype.ext (hPartialB0ToFun_of_B14 q.2).symm
    have hc17 : ContinuousOn hPartialB0ToFun S17 := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (Continuous.subtype_mk (continuous_subtype_val.comp (h17.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) fun q ↦ q.2)))
        fun q ↦ partialBeta_zero.symm.subset (Or.inr (h17 ⟨q.1.1, q.2⟩).2)).congr fun q ↦
          Subtype.ext (hPartialB0ToFun_of_B17 q.2).symm
    rw [← continuousOn_univ, huniv]
    exact hc14.union_of_isClosed hc17 (hcl14.preimage continuous_subtype_val)
      (hcl17.preimage continuous_subtype_val)
  exact hcont.homeoOfEquivCompactToT2
    (f := { toFun := hPartialB0ToFun, invFun := hPartialB0InvFun,
            left_inv := hleft, right_inv := hright })

/-- Glued $S$- and $T$-equivariant boundary homeomorphism
$h_{\partial B_j} : \partial B_j \simeq_t \partial \beta_j$. -/
def hPartialB : (j : Fin 3) → partialBSet j ≃ₜ partialBeta j
  | ⟨0, _⟩ => hPartialB0
  | ⟨1, _⟩ =>
    ((restrictHomeo subdivRealS (subdivRealS_mem_partialBSet_iff 0)).symm.trans hPartialB0).trans
      (restrictHomeo sigmaComplex (sigmaComplex_mem_partialBeta_iff 0))
  | ⟨2, _⟩ =>
    ((restrictHomeo subdivRealS (subdivRealS_mem_partialBSet_iff 2)).trans hPartialB0).trans
      (restrictHomeo sigmaComplex (sigmaComplex_mem_partialBeta_iff 2)).symm

theorem hPartialB_zero_of_B14 {x : partialBSet 0} (hx : x.1 ∈ B14Set) :
    (hPartialB 0 x : ComplexProjectiveSpace 2) = h14 ⟨x.1, hx⟩ :=
  hPartialB0ToFun_of_B14 hx

theorem hPartialB_zero_of_B17 {x : partialBSet 0} (hx : x.1 ∈ B17Set) :
    (hPartialB 0 x : ComplexProjectiveSpace 2) = h17 ⟨x.1, hx⟩ :=
  hPartialB0ToFun_of_B17 hx

theorem hPartialB_one_of_B14 {x : partialBSet 1} (hx : x.1 ∈ B14Set) :
    (hPartialB 1 x : ComplexProjectiveSpace 2) = h14 ⟨x.1, hx⟩ := by
  have hx' : subdivRealS.symm x.1 ∈ B17Set :=
    ⟨(subdivRealS_symm_mem_cp2BSet_iff 0 x.1).2 hx.2,
     (subdivRealS_symm_mem_cp2BSet_iff 2 x.1).2 hx.1⟩
  change sigmaComplex (hPartialB0ToFun ⟨subdivRealS.symm x.1, _⟩) = h14 ⟨x.1, hx⟩
  rw [hPartialB0ToFun_of_B17 hx', h17_apply_val, sigmaComplex.apply_symm_apply]
  exact congrArg (fun z : B14Set ↦ (h14 z : ComplexProjectiveSpace 2))
    (Subtype.ext (subdivRealS.apply_symm_apply x.1))

theorem hPartialB_one_of_B47 {x : partialBSet 1} (hx : x.1 ∈ B47Set) :
    (hPartialB 1 x : ComplexProjectiveSpace 2) = h47 ⟨x.1, hx⟩ := by
  change sigmaComplex (hPartialB0ToFun ⟨subdivRealS.symm x.1, _⟩) = h47 ⟨x.1, hx⟩
  rw [hPartialB0ToFun_of_B14 (subdivRealS_symm_mem_B14Set_of_B47Set hx), h47_apply_val]

theorem hPartialB_two_of_B17 {x : partialBSet 2} (hx : x.1 ∈ B17Set) :
    (hPartialB 2 x : ComplexProjectiveSpace 2) = h17 ⟨x.1, hx⟩ := by
  change sigmaComplex.symm (hPartialB0ToFun ⟨subdivRealS x.1, _⟩) = h17 ⟨x.1, hx⟩
  rw [hPartialB0ToFun_of_B14 (subdivRealS_mem_B14Set_of_B17Set hx), h17_apply_val]

theorem hPartialB_two_of_B47 {x : partialBSet 2} (hx : x.1 ∈ B47Set) :
    (hPartialB 2 x : ComplexProjectiveSpace 2) = h47 ⟨x.1, hx⟩ := by
  have hx' : subdivRealS x.1 ∈ B17Set :=
    ⟨(subdivRealS_mem_cp2BSet_iff 2 x.1).2 hx.2, (subdivRealS_mem_cp2BSet_iff 1 x.1).2 hx.1⟩
  change sigmaComplex.symm (hPartialB0ToFun ⟨subdivRealS x.1, _⟩) = h47 ⟨x.1, hx⟩
  rw [hPartialB0ToFun_of_B17 hx', h17_apply_val, h47_apply_val,
    show (⟨subdivRealS (subdivRealS x.1), _⟩ : B14Set) =
      ⟨subdivRealS.symm x.1, subdivRealS_symm_mem_B14Set_of_B47Set hx⟩ from
      Subtype.ext (subdivRealS_symm_eq_sq x.1).symm,
    sigmaComplex_symm_eq_sq, sigmaComplex_symm_eq_sq, sigmaComplex_pow_three]

/-- `hPartialB` conjugates `subdivRealS` to `sigmaComplex` (`j ↦ j + 1`). -/
theorem hPartialB_subdivRealS (j : Fin 3) (x : partialBSet j) :
    (hPartialB (j + 1) ⟨subdivRealS x.1, (subdivRealS_mem_partialBSet_iff j x.1).2 x.2⟩ :
      ComplexProjectiveSpace 2) = sigmaComplex (hPartialB j x) := by
  fin_cases j
  · change sigmaComplex (hPartialB0ToFun ⟨subdivRealS.symm (subdivRealS x.1), _⟩) =
      sigmaComplex (hPartialB0ToFun x)
    exact congrArg (fun z : partialBSet 0 ↦ sigmaComplex (hPartialB0ToFun z))
      (Subtype.ext (subdivRealS.symm_apply_apply x.1))
  · change sigmaComplex.symm (hPartialB0ToFun ⟨subdivRealS (subdivRealS x.1), _⟩) =
      sigmaComplex (sigmaComplex (hPartialB0ToFun ⟨subdivRealS.symm x.1, _⟩))
    rw [sigmaComplex_symm_eq_sq]
    exact congrArg (fun z : partialBSet 0 ↦ sigmaComplex (sigmaComplex (hPartialB0ToFun z)))
      (Subtype.ext (subdivRealS_symm_eq_sq x.1).symm)
  · change (hPartialB0ToFun ⟨subdivRealS x.1, _⟩ : ComplexProjectiveSpace 2) =
      sigmaComplex (sigmaComplex.symm (hPartialB0ToFun ⟨subdivRealS x.1, _⟩))
    exact (sigmaComplex.apply_symm_apply _).symm

/-- `hPartialB` conjugates `subdivRealT` to `tauComplex` on each $\partial B_j$. -/
theorem hPartialB_subdivRealT (j : Fin 3) (x : partialBSet j) :
    (hPartialB j ⟨subdivRealT x.1, (subdivRealT_mem_partialBSet_iff j x.1).2 x.2⟩ :
      ComplexProjectiveSpace 2) = tauComplex (hPartialB j x) := by
  have h0 (y : partialBSet 0) :
      (hPartialB0ToFun ⟨subdivRealT y.1, (subdivRealT_mem_partialBSet_iff 0 y.1).2 y.2⟩ :
        ComplexProjectiveSpace 2) = tauComplex (hPartialB0ToFun y) := by
    rcases y.2 with hy14 | hy17
    · rw [hPartialB0ToFun_of_B14 (subdivRealT_mem_B14Set hy14), hPartialB0ToFun_of_B14 hy14]
      exact h14_subdivRealT ⟨y.1, hy14⟩
    · rw [hPartialB0ToFun_of_B17 (subdivRealT_mem_B17Set hy17), hPartialB0ToFun_of_B17 hy17]
      exact h17_subdivRealT ⟨y.1, hy17⟩
  fin_cases j
  · exact h0 x
  · change sigmaComplex (hPartialB0ToFun ⟨subdivRealS.symm (subdivRealT x.1), _⟩) =
      tauComplex (sigmaComplex (hPartialB0ToFun ⟨subdivRealS.symm x.1, _⟩))
    rw [← sigmaComplex_comm_tauComplex, ← h0]
    exact congrArg (fun z : partialBSet 0 ↦ sigmaComplex (hPartialB0ToFun z))
      (Subtype.ext (subdivRealS_symm_comm_subdivRealT x.1))
  · change sigmaComplex.symm (hPartialB0ToFun ⟨subdivRealS (subdivRealT x.1), _⟩) =
      tauComplex (sigmaComplex.symm (hPartialB0ToFun ⟨subdivRealS x.1, _⟩))
    rw [← sigmaComplex_symm_comm_tauComplex, ← h0]
    exact congrArg (fun z : partialBSet 0 ↦ sigmaComplex.symm (hPartialB0ToFun z))
      (Subtype.ext (subdivRealS_subdivRealT_comm x.1))

/-! ### 2. Radial Coning Extension $h_{B_j} : B_j \simeq_t \beta_j$, `hSubdiv`, and `hMain` -/

private lemma partialBeta_subset_beta (j : Fin 3) : partialBeta j ⊆ beta j := by
  rw [partialBeta_eq j]; exact Set.union_subset inter_subset_left inter_subset_left

private lemma norm_ratio_vec_eq_one_of_mem_partialBeta0 {p : ComplexProjectiveSpace 2}
    (hp : p ∈ partialBeta 0) : ‖fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) p‖ = 1 := by
  rw [partialBeta_eq_image_sphere 0] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  have hfun : (fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) (affineParam 0 z)) = z := by
    ext i; simp [ratio_affineParam]
  rw [hfun]; exact mem_sphere_zero_iff_norm.1 hz

/-- The core apex vertex `.orig (coreVert j)` lies in `cp2BSet j`. -/
theorem vertex_core_mem_cp2BSet (j : Fin 3) :
    AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert j)) ∈ cp2BSet j := by
  rw [mem_cp2BSet_iff, AbstractSimplicialComplex.vertex_val,
    Finsupp.support_single (hb := one_ne_zero)]
  exact (isCone_cp2B j).apex_mem

private lemma eq_vertex_zero_of_coord_eq_one
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x.1 (.orig 0) = 1) :
    x = AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig 0) := by
  have hsum : ∑ v ∈ x.1.support, x.1 v = 1 :=
    AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv x
  have hin : .orig 0 ∈ x.1.support := Finsupp.mem_support_iff.2 (by linarith)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x v).1
      (show ∑ v ∈ x.1.support.erase (.orig 0), x.1 v = 0 by
        linarith [Finset.add_sum_erase x.1.support (fun v ↦ x.1 v) hin])
  apply Subtype.ext; ext v
  rw [AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]
  by_cases hv : .orig 0 = v
  · subst hv; simp [hx]
  · simp only [hv, ↓reduceIte]
    by_cases hvs : v ∈ x.1.support
    · exact hz v (Finset.mem_erase.2 ⟨Ne.symm hv, hvs⟩)
    · exact Finsupp.notMem_support_iff.1 hvs

private def radialProj0 (x : cp2BSet 0) (hlt : x.1.1 (.orig 0) < 1) : partialBSet 0 := by
  let v₀ : CP2SubdivVertex := .orig 0
  let t : ℝ := x.1.1 v₀
  have hspos : 0 < 1 - t := sub_pos.2 hlt
  let f : CP2SubdivVertex →₀ ℝ := (1 / (1 - t)) • (x.1.1 - t • Finsupp.single v₀ 1)
  have hf_apply (v : CP2SubdivVertex) : f v = if v = v₀ then 0 else x.1.1 v / (1 - t) := by
    by_cases hv : v = v₀
    · subst hv; simp [f, t]
    · simp only [f, Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply,
        Finsupp.single_apply, Ne.symm hv, hv, ↓reduceIte, mul_zero, sub_zero, smul_eq_mul]; ring
  have hsub : f.support ⊆ x.1.1.support.erase v₀ := fun v hv ↦ by
    rw [Finsupp.mem_support_iff, hf_apply] at hv
    by_cases hve : v = v₀
    · simp [hve] at hv
    · simp only [hve, ↓reduceIte] at hv
      exact Finset.mem_erase.2 ⟨hve, Finsupp.mem_support_iff.2 fun h0 ↦ by simp [h0] at hv⟩
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ by
    rw [hf_apply]; split_ifs
    · exact le_rfl
    · exact div_nonneg (AbstractSimplicialComplex.Realization.nonneg _ x.1 v) (le_of_lt hspos)
  have hf_sum : f.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum, Finset.sum_subset hsub (fun _ _ hv ↦ Finsupp.notMem_support_iff.1 hv),
      Finset.sum_congr rfl fun v hv ↦ by rw [hf_apply, ite_eq_right (Finset.mem_erase.1 hv).1],
      ← Finset.sum_div]
    have hsum_x : ∑ v ∈ x.1.1.support, x.1.1 v = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv x.1
    have htot : ∑ v ∈ x.1.1.support.erase v₀, x.1.1 v = 1 - t := by
      by_cases hmem : v₀ ∈ x.1.1.support
      · linarith [Finset.add_sum_erase x.1.1.support (fun v ↦ x.1.1 v) hmem]
      · rw [Finset.erase_eq_of_notMem hmem, hsum_x]
        have ht0 : t = 0 := Finsupp.notMem_support_iff.1 hmem
        linarith
    rw [htot, div_self (ne_of_gt hspos)]
  have hf_ne : f.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 ↦ by
    rw [h0, Finsupp.sum_zero_index] at hf_sum; linarith
  have hf_cp2B : f.support ∈ cp2B 0 := by
    obtain ⟨_, τ, hτ, hsubτ⟩ := x.2
    exact ⟨hf_ne, τ, hτ, (hsub.trans (Finset.erase_subset _ _)).trans hsubτ⟩
  have hf_space : f ∈ (AbstractSimplicialComplex.standardGeometricComplex cp2NineSubdiv).space :=
    TauCeti.mem_standardGeometricComplex_space_iff.2 ⟨hf_nn, hf_sum, cp2B_le 0 hf_cp2B⟩
  exact ⟨⟨f, hf_space⟩,
    (mem_partialBSet_iff 0 ⟨f, hf_space⟩).2
      ⟨hf_cp2B, by change f (.orig 0) = 0; rw [hf_apply, ite_eq_left rfl]⟩⟩

private lemma radialProj0_apply (x : cp2BSet 0) (hlt : x.1.1 (.orig 0) < 1) (v : CP2SubdivVertex) :
    (radialProj0 x hlt).1.1 v = if v = .orig 0 then 0 else x.1.1 v / (1 - x.1.1 (.orig 0)) := by
  change ((1 / (1 - x.1.1 (CP2SubdivVertex.orig 0))) •
    (x.1.1 - x.1.1 (CP2SubdivVertex.orig 0) •
      Finsupp.single (CP2SubdivVertex.orig 0) (1 : ℝ))) v = _
  by_cases hv : v = .orig 0
  · subst hv; simp
  · simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply,
      Finsupp.single_apply, Ne.symm hv, hv, ↓reduceIte, mul_zero, sub_zero, smul_eq_mul]; ring

private lemma radialProj0_subdivRealT (x : cp2BSet 0) (hlt : x.1.1 (.orig 0) < 1) :
    (radialProj0 ⟨subdivRealT x.1, (subdivRealT_mem_cp2BSet_iff 0 x.1).2 x.2⟩
      (by have h0 : (subdivRealT x.1).1 (.orig 0) = x.1.1 (.orig 0) :=
            subdivRealT_apply_core 0 x.1
          rwa [h0])).1 = subdivRealT (radialProj0 x hlt).1 := by
  apply Subtype.ext; ext v
  rw [radialProj0_apply]
  conv_rhs => rw [subdivRealT_val, Finsupp.mapDomain_equiv_apply (f := subdivPermT),
    subdivPermT_symm]
  rw [radialProj0_apply, show (subdivRealT x.1).1 (.orig 0) = x.1.1 (.orig 0) from
    subdivRealT_apply_core 0 x.1]
  have hveq : (v = .orig 0) ↔ (subdivPermT v = .orig 0) :=
    ⟨fun h ↦ by rw [h]; decide, fun h ↦ subdivPermT.injective (h.trans (by decide))⟩
  simp only [hveq]; split_ifs
  · rfl
  · rw [subdivRealT_val, Finsupp.mapDomain_equiv_apply (f := subdivPermT), subdivPermT_symm]

private def coneCore0 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : partialBSet 0) : cp2BSet 0 := by
  let v₀ : CP2SubdivVertex := .orig 0
  let f : CP2SubdivVertex →₀ ℝ := (1 - r) • Finsupp.single v₀ 1 + r • y.1.1
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ by
    simp only [f, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hr1) (by split_ifs <;> norm_num))
      (mul_nonneg hr0 (AbstractSimplicialComplex.Realization.nonneg _ y.1 v))
  have hf_sum : f.sum (fun _ s ↦ s) = 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl),
      Finsupp.sum_single_index (by simp)]
    simp only [smul_eq_mul, mul_one, ← Finsupp.mul_sum,
      AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv y.1]; ring
  have hf_ne : f.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 ↦ by
    rw [h0, Finsupp.sum_zero_index] at hf_sum; linarith
  have hsupp : f.support ⊆ insert v₀ y.1.1.support := fun v hv ↦ by
    simp only [f, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at hv
    by_cases hve : v = v₀
    · exact Finset.mem_insert.2 (Or.inl hve)
    · rw [ite_eq_right (Ne.symm hve), mul_zero, zero_add] at hv
      exact Finset.mem_insert.2 (Or.inr (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hv)))
  have hf_cp2B : f.support ∈ cp2B 0 := by
    obtain ⟨_, τ, hτ, hsubτ⟩ := (isCone_cp2B 0).insert_mem ((mem_partialBSet_iff 0 y.1).1 y.2).1
    exact ⟨hf_ne, τ, hτ, hsupp.trans hsubτ⟩
  exact ⟨⟨f, TauCeti.mem_standardGeometricComplex_space_iff.2
    ⟨hf_nn, hf_sum, cp2B_le 0 hf_cp2B⟩⟩, hf_cp2B⟩

private lemma coneCore0_apply (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : partialBSet 0)
    (v : CP2SubdivVertex) :
    (coneCore0 r hr0 hr1 y).1.1 v = (if v = .orig 0 then 1 - r else 0) + r * y.1.1 v := by
  change ((1 - r) • Finsupp.single (CP2SubdivVertex.orig 0) (1 : ℝ) + r • y.1.1) v = _
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases hv : v = .orig 0
  · subst hv; simp
  · simp [hv, Ne.symm hv]

private lemma coneCore0_apply_zero (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : partialBSet 0) :
    (coneCore0 r hr0 hr1 y).1.1 (.orig 0) = 1 - r := by
  have hy0 : y.1.1 (.orig 0) = 0 := ((mem_partialBSet_iff 0 y.1).1 y.2).2
  rw [coneCore0_apply, ite_eq_left rfl, hy0, mul_zero, add_zero]

private def hB0Coord (x : cp2BSet 0) : Fin 2 → ℂ :=
  if hlt : x.1.1 (.orig 0) < 1 then
    fun i ↦ ((1 - x.1.1 (.orig 0) : ℝ) : ℂ) *
      ratio 0 ((0 : Fin 3).succAbove i) (hPartialB 0 (radialProj0 x hlt)).1
  else 0

private lemma norm_hB0Coord (x : cp2BSet 0) : ‖hB0Coord x‖ = 1 - x.1.1 (.orig 0) := by
  by_cases hlt : x.1.1 (.orig 0) < 1
  · rw [hB0Coord, dite_eq_left hlt]
    have heq : (fun i : Fin 2 ↦ ((1 - x.1.1 (.orig 0) : ℝ) : ℂ) *
        ratio 0 ((0 : Fin 3).succAbove i) (hPartialB 0 (radialProj0 x hlt)).1) =
        (1 - x.1.1 (.orig 0)) •
          (fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) (hPartialB 0 (radialProj0 x hlt)).1)
            := by
      ext i; simp [Complex.real_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (by linarith),
      norm_ratio_vec_eq_one_of_mem_partialBeta0 (hPartialB 0 (radialProj0 x hlt)).2, mul_one]
  · have ht1 : x.1.1 (.orig 0) = 1 :=
      le_antisymm (AbstractSimplicialComplex.Realization.le_one cp2NineSubdiv x.1 _) (not_lt.1 hlt)
    rw [hB0Coord, dite_eq_right hlt, norm_zero, ht1, sub_self]

private lemma hB0Coord_mem_beta (x : cp2BSet 0) : affineParam 0 (hB0Coord x) ∈ beta 0 := by
  rw [affineParam_mem_beta_iff]
  intro i
  have hnn := AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x.1 (.orig 0)
  calc ‖hB0Coord x i‖ ≤ ‖hB0Coord x‖ := norm_le_pi_norm _ i
    _ = 1 - x.1.1 (.orig 0) := norm_hB0Coord x
    _ ≤ 1 := by linarith

private def hB0ToFun (x : cp2BSet 0) : beta 0 := ⟨affineParam 0 (hB0Coord x), hB0Coord_mem_beta x⟩

private def hB0InvFun (q : beta 0) : cp2BSet 0 :=
  let z : Fin 2 → ℂ := fun i ↦ ratio 0 ((0 : Fin 3).succAbove i) q.1
  if hr : ‖z‖ = 0 then
    ⟨AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig 0), vertex_core_mem_cp2BSet 0⟩
  else
    have hrpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hr)
    have hrle : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦
      ((mem_beta_iff_ratio 0 q.1).1 q.2).2 ((0 : Fin 3).succAbove i)
    let w : Fin 2 → ℂ := (‖z‖⁻¹ : ℝ) • z
    have hw : w ∈ sphere (0 : Fin 2 → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg z)),
        inv_mul_cancel₀ hr]
    coneCore0 ‖z‖ (le_of_lt hrpos) hrle
      ((hPartialB 0).symm ⟨affineParam 0 w, (partialBeta_eq_image_sphere 0).symm ▸ ⟨w, hw, rfl⟩⟩)

private lemma hB0ToFun_left_inv (x : cp2BSet 0) : hB0InvFun (hB0ToFun x) = x := by
  have hz : (fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) (hB0ToFun x).1) = hB0Coord x := by
    ext i; simp [hB0ToFun, ratio_affineParam]
  have hnorm : ‖fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) (hB0ToFun x).1‖ =
      1 - x.1.1 (.orig 0) := by rw [hz, norm_hB0Coord]
  dsimp only [hB0InvFun]
  split_ifs with hr
  · exact Subtype.ext (eq_vertex_zero_of_coord_eq_one (by linarith [hnorm, hr])).symm
  · have hlt : x.1.1 (.orig 0) < 1 := lt_of_le_of_ne
      (AbstractSimplicialComplex.Realization.le_one cp2NineSubdiv x.1 (.orig 0))
      fun h1 ↦ hr (by linarith [hnorm, h1])
    have hw : (‖fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) (hB0ToFun x).1‖⁻¹ : ℝ) •
        (fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) (hB0ToFun x).1) =
        fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) (hPartialB 0 (radialProj0 x hlt)).1 := by
      ext i
      rw [Pi.smul_apply, hnorm, congrFun hz i, hB0Coord, dite_eq_left hlt, Complex.real_smul,
        ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith), Complex.ofReal_one,
        one_mul]
    have hpar_eq : affineParam 0 ((‖fun i : Fin 2 ↦
        ratio 0 ((0 : Fin 3).succAbove i) (hB0ToFun x).1‖⁻¹ : ℝ) •
        (fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) (hB0ToFun x).1)) =
        (hPartialB 0 (radialProj0 x hlt)).1 := by
      rw [hw]
      exact affineParam_ratio 0
        (beta_subset_affineOpen 0 (partialBeta_subset_beta 0 (hPartialB 0 (radialProj0 x hlt)).2))
    have hmem : affineParam 0 ((‖fun i : Fin 2 ↦
        ratio 0 ((0 : Fin 3).succAbove i) (hB0ToFun x).1‖⁻¹ : ℝ) •
        (fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) (hB0ToFun x).1)) ∈ partialBeta 0 :=
      hpar_eq.symm ▸ (hPartialB 0 (radialProj0 x hlt)).2
    have hsub_eq : (⟨affineParam 0 _, hmem⟩ : partialBeta 0) = hPartialB 0 (radialProj0 x hlt) :=
      Subtype.ext hpar_eq
    rw [hsub_eq, Homeomorph.symm_apply_apply]
    apply Subtype.ext; apply Subtype.ext; ext v
    rw [coneCore0_apply, radialProj0_apply, hnorm]
    by_cases hv : v = .orig 0
    · subst hv; simp
    · simp only [hv, ↓reduceIte, zero_add, mul_div_cancel₀ _ (ne_of_gt (sub_pos.2 hlt))]

private lemma hB0ToFun_right_inv (q : beta 0) : hB0ToFun (hB0InvFun q) = q := by
  let z : Fin 2 → ℂ := fun i ↦ ratio 0 ((0 : Fin 3).succAbove i) q.1
  have hq_eq : affineParam 0 z = q.1 := affineParam_ratio 0 (beta_subset_affineOpen 0 q.2)
  apply Subtype.ext; dsimp only [hB0ToFun, hB0InvFun]
  split_ifs with hr
  · have ht1 : (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig 0)).1 (.orig 0) = 1 := by
      simp [AbstractSimplicialComplex.vertex_val]
    rw [hB0Coord, dite_eq_right (by rw [ht1]; exact lt_irrefl 1), ← norm_eq_zero.1 hr, hq_eq]
  · have hrpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hr)
    have hrle : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦
      ((mem_beta_iff_ratio 0 q.1).1 q.2).2 ((0 : Fin 3).succAbove i)
    set y : partialBSet 0 := (hPartialB 0).symm ⟨affineParam 0 ((‖z‖⁻¹ : ℝ) • z), _⟩
    have hlt : (coneCore0 ‖z‖ (le_of_lt hrpos) hrle y).1.1 (.orig 0) < 1 := by
      rw [coneCore0_apply_zero]; linarith
    rw [hB0Coord, dite_eq_left hlt]
    have hproj : radialProj0 (coneCore0 ‖z‖ (le_of_lt hrpos) hrle y) hlt = y := by
      apply Subtype.ext; apply Subtype.ext; ext v
      rw [radialProj0_apply, coneCore0_apply_zero, coneCore0_apply]
      by_cases hv : v = .orig 0
      · subst hv
        have hy0 : y.1.1 (.orig 0) = 0 := ((mem_partialBSet_iff 0 y.1).1 y.2).2
        simp [hy0]
      · simp only [hv, ↓reduceIte, zero_add, sub_sub_cancel]
        exact mul_div_cancel_left₀ _ (ne_of_gt hrpos)
    have hpar : (hPartialB 0 (radialProj0 (coneCore0 ‖z‖ (le_of_lt hrpos) hrle y) hlt)).1 =
        affineParam 0 ((‖z‖⁻¹ : ℝ) • z) := by
      rw [hproj]; exact congrArg Subtype.val ((hPartialB 0).apply_symm_apply _)
    have hcoord : (fun i : Fin 2 ↦
        ((1 - (coneCore0 ‖z‖ (le_of_lt hrpos) hrle y).1.1 (.orig 0) : ℝ) : ℂ) *
        ratio 0 ((0 : Fin 3).succAbove i)
          (hPartialB 0 (radialProj0 (coneCore0 ‖z‖ (le_of_lt hrpos) hrle y) hlt)).1) = z := by
      ext i
      rw [coneCore0_apply_zero, sub_sub_cancel, hpar, ratio_affineParam,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, div_one, Pi.smul_apply,
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr,
        Complex.ofReal_one, one_mul]
    rw [hcoord, hq_eq]

private lemma continuous_hB0Coord : Continuous hB0Coord := by
  rw [continuous_iff_continuousAt]
  intro x
  have hcoord_cont (v : CP2SubdivVertex) : Continuous (fun y : cp2BSet 0 ↦ y.1.1 v) :=
    (continuous_apply v).comp
      ((AbstractSimplicialComplex.continuous_realization_coe cp2NineSubdiv).comp
        continuous_subtype_val)
  by_cases hlt : x.1.1 (.orig 0) < 1
  · let U : Set (cp2BSet 0) := {y | y.1.1 (.orig 0) < 1}
    have hUopen : IsOpen U := isOpen_lt (hcoord_cont (.orig 0)) continuous_const
    have hproj_cont : Continuous (fun y : U ↦ radialProj0 y.1 y.2) := by
      refine Continuous.subtype_mk ?_ _
      rw [(cp2NineSubdiv.isClosedEmbedding_realization_coe
        (Set.toFinite cp2NineSubdiv.faces)).isInducing.continuous_iff]
      refine continuous_pi fun v ↦ ?_
      change Continuous (fun y : U ↦ (radialProj0 y.1 y.2).1.1 v)
      by_cases hv : v = .orig 0
      · exact continuous_const.congr fun y ↦ by rw [radialProj0_apply, ite_eq_left hv]
      · exact (((hcoord_cont v).comp continuous_subtype_val).div
          ((continuous_const (y := (1 : ℝ))).sub
            ((hcoord_cont (.orig 0)).comp continuous_subtype_val))
          fun y ↦ ne_of_gt (sub_pos.2 y.2)).congr fun y ↦ by
            rw [radialProj0_apply, ite_eq_right hv]; rfl
    have hrat_cont (i : Fin 2) :
        Continuous (fun p : partialBeta 0 ↦ ratio 0 ((0 : Fin 3).succAbove i) p.1) := by
      let emb : partialBeta 0 → beta 0 := fun p ↦ ⟨p.1, partialBeta_subset_beta 0 p.2⟩
      have hemb : Continuous emb := Continuous.subtype_mk continuous_subtype_val _
      fin_cases i
      · exact continuous_subtype_val.comp (continuous_fst.comp
          ((betaBidiskHomeomorph 0).symm.continuous.comp hemb))
      · exact continuous_subtype_val.comp (continuous_snd.comp
          ((betaBidiskHomeomorph 0).symm.continuous.comp hemb))
    have hcontU : ContinuousOn hB0Coord U := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_pi fun i ↦ ?_
      have hscale : Continuous (fun y : U ↦ ((1 - y.1.1.1 (.orig 0) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_const (y := (1 : ℝ))).sub
          ((hcoord_cont (.orig 0)).comp continuous_subtype_val))
      have hrat : Continuous (fun y : U ↦
          ratio 0 ((0 : Fin 3).succAbove i) (hPartialB 0 (radialProj0 y.1 y.2)).1) :=
        (hrat_cont i).comp ((hPartialB 0).continuous.comp hproj_cont)
      exact (hscale.mul hrat).congr fun y ↦ by
        change _ = hB0Coord y.1 i
        have hy : y.1.1.1 (.orig 0) < 1 := y.2
        rw [hB0Coord, dite_eq_left hy]; rfl
    exact hcontU.continuousAt (hUopen.mem_nhds hlt)
  · have ht1 : x.1.1 (.orig 0) = 1 :=
      le_antisymm (AbstractSimplicialComplex.Realization.le_one cp2NineSubdiv x.1 _) (not_lt.1 hlt)
    rw [ContinuousAt, hB0Coord, dite_eq_right hlt]
    have hc : Continuous (fun y : cp2BSet 0 ↦ 1 - y.1.1 (.orig 0)) :=
      continuous_const.sub (hcoord_cont (.orig 0))
    have hlim : Filter.Tendsto (fun y : cp2BSet 0 ↦ 1 - y.1.1 (.orig 0)) (𝓝 x) (𝓝 0) := by
      simpa [ContinuousAt, ht1] using hc.continuousAt (x := x)
    exact squeeze_zero_norm (fun y ↦ by rw [norm_hB0Coord]) hlim

private def hB0 : cp2BSet 0 ≃ₜ beta 0 :=
  have : CompactSpace (cp2BSet 0) := isCompact_iff_compactSpace.mp (isClosed_cp2BSet 0).isCompact
  (Continuous.subtype_mk ((continuous_affineParam 0).comp continuous_hB0Coord)
    hB0Coord_mem_beta).homeoOfEquivCompactToT2
    (f := { toFun := hB0ToFun, invFun := hB0InvFun,
            left_inv := hB0ToFun_left_inv, right_inv := hB0ToFun_right_inv })

/-- Radial coning homeomorphism $h_{B_j} : B_j \simeq_t \beta_j$. -/
def hB : (j : Fin 3) → cp2BSet j ≃ₜ beta j
  | ⟨0, _⟩ => hB0
  | ⟨1, _⟩ =>
    ((restrictHomeo subdivRealS (subdivRealS_mem_cp2BSet_iff 0)).symm.trans hB0).trans
      (restrictHomeo sigmaComplex (sigmaComplex_mem_beta_iff 0))
  | ⟨2, _⟩ =>
    ((restrictHomeo subdivRealS (subdivRealS_mem_cp2BSet_iff 2)).trans hB0).trans
      (restrictHomeo sigmaComplex (sigmaComplex_mem_beta_iff 2)).symm

private lemma hB0_apply_of_mem_partialBSet {x : cp2BSet 0} (hx : x.1 ∈ partialBSet 0) :
    (hB0 x : ComplexProjectiveSpace 2) = hPartialB 0 ⟨x.1, hx⟩ := by
  have ht0 : x.1.1 (.orig 0) = 0 := ((mem_partialBSet_iff 0 x.1).1 hx).2
  have hlt : x.1.1 (.orig 0) < 1 := by linarith
  have hrp : radialProj0 x hlt = ⟨x.1, hx⟩ := by
    apply Subtype.ext; apply Subtype.ext; ext v
    rw [radialProj0_apply, ht0, sub_zero, div_one]
    split_ifs with hv
    · exact (hv ▸ ht0).symm
    · rfl
  change affineParam 0 (hB0Coord x) = _
  rw [hB0Coord, dite_eq_left hlt, hrp]
  have heq : (fun i : Fin 2 ↦ ((1 - x.1.1 (.orig 0) : ℝ) : ℂ) *
      ratio 0 ((0 : Fin 3).succAbove i) (hPartialB 0 ⟨x.1, hx⟩).1) =
      fun i : Fin 2 ↦ ratio 0 ((0 : Fin 3).succAbove i) (hPartialB 0 ⟨x.1, hx⟩).1 := by
    ext i; rw [ht0, sub_zero, Complex.ofReal_one, one_mul]
  rw [heq]
  exact affineParam_ratio 0
    (beta_subset_affineOpen 0 (partialBeta_subset_beta 0 (hPartialB 0 ⟨x.1, hx⟩).2))

/-- `hB j` agrees with `hPartialB j` on $\partial B_j \subseteq B_j$. -/
theorem hB_apply_of_mem_partialBSet (j : Fin 3) {x : cp2BSet j} (hx : x.1 ∈ partialBSet j) :
    (hB j x : ComplexProjectiveSpace 2) = hPartialB j ⟨x.1, hx⟩ := by
  fin_cases j
  · exact hB0_apply_of_mem_partialBSet hx
  · have hx' : subdivRealS.symm x.1 ∈ partialBSet 0 :=
      (subdivRealS_mem_partialBSet_iff 0 _).1 (by rw [subdivRealS.apply_symm_apply]; exact hx)
    change sigmaComplex (hB0ToFun ⟨subdivRealS.symm x.1, _⟩) =
      sigmaComplex (hPartialB0ToFun ⟨subdivRealS.symm x.1, hx'⟩)
    exact congrArg sigmaComplex (hB0_apply_of_mem_partialBSet hx')
  · have hx' : subdivRealS x.1 ∈ partialBSet 0 := (subdivRealS_mem_partialBSet_iff 2 x.1).2 hx
    change sigmaComplex.symm (hB0ToFun ⟨subdivRealS x.1, _⟩) =
      sigmaComplex.symm (hPartialB0ToFun ⟨subdivRealS x.1, hx'⟩)
    exact congrArg sigmaComplex.symm (hB0_apply_of_mem_partialBSet hx')

private lemma affineParam_eq_ofNeZero' (j : Fin 3) (z : Fin 2 → ℂ) :
    affineParam j z =
      ofNeZero (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) j 1 z)) (fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v j) h; simp at h0) := by
  have hmem : ofNeZero (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) j 1 z)) (fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v j) h; simp at h0) ∈
      affineOpen j := by rw [ofNeZero_mem_affineOpen_iff]; simp
  rw [← affineParam_ratio j hmem]; congr 1; ext i; simp

private lemma sigmaComplex_affineParam_zero (j : Fin 3) :
    sigmaComplex (affineParam j ![0, 0]) = affineParam (j + 1) ![0, 0] := by
  rw [affineParam_eq_ofNeZero', affineParam_eq_ofNeZero', sigmaComplex_ofNeZero]
  congr 1; ext k; rw [sigmaLinearIsometry_apply]; fin_cases j <;> fin_cases k <;> rfl

/-- `hB` conjugates `subdivRealS` to `sigmaComplex` (`j ↦ j + 1`). -/
theorem hB_subdivRealS (j : Fin 3) (x : cp2BSet j) :
    (hB (j + 1) ⟨subdivRealS x.1, (subdivRealS_mem_cp2BSet_iff j x.1).2 x.2⟩ :
      ComplexProjectiveSpace 2) = sigmaComplex (hB j x) := by
  fin_cases j
  · change sigmaComplex (hB0ToFun ⟨subdivRealS.symm (subdivRealS x.1), _⟩) =
      sigmaComplex (hB0ToFun x)
    exact congrArg (fun z : cp2BSet 0 ↦ sigmaComplex (hB0ToFun z))
      (Subtype.ext (subdivRealS.symm_apply_apply x.1))
  · change sigmaComplex.symm (hB0ToFun ⟨subdivRealS (subdivRealS x.1), _⟩) =
      sigmaComplex (sigmaComplex (hB0ToFun ⟨subdivRealS.symm x.1, _⟩))
    rw [sigmaComplex_symm_eq_sq]
    exact congrArg (fun z : cp2BSet 0 ↦ sigmaComplex (sigmaComplex (hB0ToFun z)))
      (Subtype.ext (subdivRealS_symm_eq_sq x.1).symm)
  · change (hB0ToFun ⟨subdivRealS x.1, _⟩ : ComplexProjectiveSpace 2) =
      sigmaComplex (sigmaComplex.symm (hB0ToFun ⟨subdivRealS x.1, _⟩))
    exact (sigmaComplex.apply_symm_apply _).symm

/-- `hB j` sends the cone apex vertex of $B_j$ to the center of $\beta_j$. -/
theorem hB_vertex_core (j : Fin 3) :
    (hB j ⟨AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert j)),
      vertex_core_mem_cp2BSet j⟩ : ComplexProjectiveSpace 2) = affineParam j ![0, 0] := by
  have h0 : (hB 0 ⟨AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert 0)),
      vertex_core_mem_cp2BSet 0⟩ : ComplexProjectiveSpace 2) = affineParam 0 ![0, 0] := by
    have ht1 : (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert 0))).1
        (.orig 0) = 1 := by
      change (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig 0)).1 (.orig 0) = 1
      simp [AbstractSimplicialComplex.vertex_val]
    change affineParam 0 (hB0Coord _) = affineParam 0 ![0, 0]
    rw [hB0Coord, dite_eq_right (by rw [ht1]; exact lt_irrefl 1)]
    congr 1; ext i; fin_cases i <;> rfl
  have hstep (k : Fin 3)
      (hk : (hB k ⟨AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert k)),
        vertex_core_mem_cp2BSet k⟩ : ComplexProjectiveSpace 2) = affineParam k ![0, 0]) :
      (hB (k + 1) ⟨AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert (k + 1))),
        vertex_core_mem_cp2BSet (k + 1)⟩ : ComplexProjectiveSpace 2) =
        affineParam (k + 1) ![0, 0] := by
    have hv : AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert (k + 1))) =
        subdivRealS (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert k))) := by
      rw [subdivRealS_vertex]; congr 1; fin_cases k <;> rfl
    let vk : cp2BSet k := ⟨AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert k)),
      vertex_core_mem_cp2BSet k⟩
    rw [show (⟨AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert (k + 1))),
          vertex_core_mem_cp2BSet (k + 1)⟩ : cp2BSet (k + 1)) =
        ⟨subdivRealS vk.1, (subdivRealS_mem_cp2BSet_iff k vk.1).2 vk.2⟩ from Subtype.ext hv,
      hB_subdivRealS k vk, hk, sigmaComplex_affineParam_zero k]
  have h1 := hstep 0 h0
  have h2 := hstep 1 h1
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private lemma tauComplex_affineParam0_fun (z : Fin 2 → ℂ) :
    tauComplex (affineParam 0 z) = affineParam 0 (fun i ↦ starRingEnd ℂ (z i)) := by
  have hmem : tauComplex (affineParam 0 z) ∈ affineOpen 0 := by
    rw [tauComplex_def]; exact (conjHomeomorph_mem_affineOpen_iff 0 _).2 (by simp)
  rw [← affineParam_ratio 0 hmem]; congr 1; ext i
  rw [tauComplex_def, ratio_conjHomeomorph, ratio_affineParam,
    Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, div_one]

/-- `hB` conjugates `subdivRealT` to `tauComplex` on each $B_j$. -/
theorem hB_subdivRealT (j : Fin 3) (x : cp2BSet j) :
    (hB j ⟨subdivRealT x.1, (subdivRealT_mem_cp2BSet_iff j x.1).2 x.2⟩ :
      ComplexProjectiveSpace 2) = tauComplex (hB j x) := by
  have h0 (y : cp2BSet 0) :
      (hB0ToFun ⟨subdivRealT y.1, (subdivRealT_mem_cp2BSet_iff 0 y.1).2 y.2⟩ :
        ComplexProjectiveSpace 2) = tauComplex (hB0ToFun y) := by
    change affineParam 0 (hB0Coord _) = tauComplex (affineParam 0 (hB0Coord y))
    rw [tauComplex_affineParam0_fun]
    have hcore : (subdivRealT y.1).1 (.orig 0) = y.1.1 (.orig 0) := subdivRealT_apply_core 0 y.1
    by_cases hlt : y.1.1 (.orig 0) < 1
    · have hlt' : (subdivRealT y.1).1 (.orig 0) < 1 := hcore ▸ hlt
      rw [hB0Coord, dite_eq_left hlt', hB0Coord, dite_eq_left hlt]
      have hrp : radialProj0 ⟨subdivRealT y.1, (subdivRealT_mem_cp2BSet_iff 0 y.1).2 y.2⟩ hlt' =
          ⟨subdivRealT (radialProj0 y hlt).1,
            (subdivRealT_mem_partialBSet_iff 0 _).2 (radialProj0 y hlt).2⟩ :=
        Subtype.ext (radialProj0_subdivRealT y hlt)
      congr 1; ext i
      rw [hcore, map_mul, Complex.conj_ofReal, ← ratio_conjHomeomorph, ← tauComplex_def, hrp,
        hPartialB_subdivRealT 0 (radialProj0 y hlt)]
    · have hlt' : ¬ (subdivRealT y.1).1 (.orig 0) < 1 := hcore ▸ hlt
      rw [hB0Coord, dite_eq_right hlt', hB0Coord, dite_eq_right hlt]
      congr 1; ext i; simp
  fin_cases j
  · exact h0 x
  · change sigmaComplex (hB0ToFun ⟨subdivRealS.symm (subdivRealT x.1), _⟩) =
      tauComplex (sigmaComplex (hB0ToFun ⟨subdivRealS.symm x.1, _⟩))
    rw [← sigmaComplex_comm_tauComplex, ← h0]
    exact congrArg (fun z : cp2BSet 0 ↦ sigmaComplex (hB0ToFun z))
      (Subtype.ext (subdivRealS_symm_comm_subdivRealT x.1))
  · change sigmaComplex.symm (hB0ToFun ⟨subdivRealS (subdivRealT x.1), _⟩) =
      tauComplex (sigmaComplex.symm (hB0ToFun ⟨subdivRealS x.1, _⟩))
    rw [← sigmaComplex_symm_comm_tauComplex, ← h0]
    exact congrArg (fun z : cp2BSet 0 ↦ sigmaComplex.symm (hB0ToFun z))
      (Subtype.ext (subdivRealS_subdivRealT_comm x.1))

private lemma hB_agree (i j : Fin 3)
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv)
    (hi : x ∈ cp2BSet i) (hj : x ∈ cp2BSet j) :
    (hB i ⟨x, hi⟩ : ComplexProjectiveSpace 2) = hB j ⟨x, hj⟩ := by
  have h01 {y : AbstractSimplicialComplex.Realization cp2NineSubdiv}
      (h0 : y ∈ cp2BSet 0) (h1 : y ∈ cp2BSet 1) :
      (hB 0 ⟨y, h0⟩ : ComplexProjectiveSpace 2) = hB 1 ⟨y, h1⟩ := by
    rw [hB_apply_of_mem_partialBSet 0 (Or.inl ⟨h0, h1⟩), hPartialB_zero_of_B14 ⟨h0, h1⟩,
      hB_apply_of_mem_partialBSet 1 (Or.inl ⟨h0, h1⟩), hPartialB_one_of_B14 ⟨h0, h1⟩]
  have h02 {y : AbstractSimplicialComplex.Realization cp2NineSubdiv}
      (h0 : y ∈ cp2BSet 0) (h2 : y ∈ cp2BSet 2) :
      (hB 0 ⟨y, h0⟩ : ComplexProjectiveSpace 2) = hB 2 ⟨y, h2⟩ := by
    rw [hB_apply_of_mem_partialBSet 0 (Or.inr ⟨h0, h2⟩), hPartialB_zero_of_B17 ⟨h0, h2⟩,
      hB_apply_of_mem_partialBSet 2 (Or.inl ⟨h0, h2⟩), hPartialB_two_of_B17 ⟨h0, h2⟩]
  have h12 {y : AbstractSimplicialComplex.Realization cp2NineSubdiv}
      (h1 : y ∈ cp2BSet 1) (h2 : y ∈ cp2BSet 2) :
      (hB 1 ⟨y, h1⟩ : ComplexProjectiveSpace 2) = hB 2 ⟨y, h2⟩ := by
    rw [hB_apply_of_mem_partialBSet 1 (Or.inr ⟨h1, h2⟩), hPartialB_one_of_B47 ⟨h1, h2⟩,
      hB_apply_of_mem_partialBSet 2 (Or.inr ⟨h1, h2⟩), hPartialB_two_of_B47 ⟨h1, h2⟩]
  rcases i with ⟨_ | _ | _ | _, hi'⟩ <;> rcases j with ⟨_ | _ | _ | _, hj'⟩
  · rfl
  · exact h01 hi hj
  · exact h02 hi hj
  · omega
  · exact (h01 hj hi).symm
  · rfl
  · exact h12 hi hj
  · omega
  · exact (h02 hj hi).symm
  · exact (h12 hj hi).symm
  · rfl
  all_goals omega

private lemma hB_symm_agree (i j : Fin 3) (p : ComplexProjectiveSpace 2)
    (hi : p ∈ beta i) (hj : p ∈ beta j) :
    ((hB i).symm ⟨p, hi⟩ : AbstractSimplicialComplex.Realization cp2NineSubdiv) =
      (hB j).symm ⟨p, hj⟩ := by
  have check_eq {a b : Fin 3} (ha : p ∈ beta a) (hb : p ∈ beta b)
      (z : AbstractSimplicialComplex.Realization cp2NineSubdiv)
      (hza : z ∈ cp2BSet a) (hzb : z ∈ cp2BSet b)
      (hpa : (hB a ⟨z, hza⟩ : ComplexProjectiveSpace 2) = p) :
      ((hB a).symm ⟨p, ha⟩ : AbstractSimplicialComplex.Realization cp2NineSubdiv) =
        (hB b).symm ⟨p, hb⟩ := by
    have h1 : hB a ⟨z, hza⟩ = ⟨p, ha⟩ := Subtype.ext hpa
    have h2 : hB b ⟨z, hzb⟩ = ⟨p, hb⟩ := Subtype.ext ((hB_agree b a z hzb hza).trans hpa)
    rw [congrArg Subtype.val ((hB a).symm_apply_eq.2 h1.symm),
      congrArg Subtype.val ((hB b).symm_apply_eq.2 h2.symm)]
  have h01 (h0 : p ∈ beta 0) (h1 : p ∈ beta 1) :=
    let z := h14.symm ⟨p, ⟨h0, h1⟩⟩
    check_eq h0 h1 z.1 z.2.1 z.2.2 (by
      rw [hB_apply_of_mem_partialBSet 0 (Or.inl z.2), hPartialB_zero_of_B14 z.2]
      exact congrArg Subtype.val (h14.apply_symm_apply ⟨p, ⟨h0, h1⟩⟩))
  have h02 (h0 : p ∈ beta 0) (h2 : p ∈ beta 2) :=
    let z := h17.symm ⟨p, ⟨h0, h2⟩⟩
    check_eq h0 h2 z.1 z.2.1 z.2.2 (by
      rw [hB_apply_of_mem_partialBSet 0 (Or.inr z.2), hPartialB_zero_of_B17 z.2]
      exact congrArg Subtype.val (h17.apply_symm_apply ⟨p, ⟨h0, h2⟩⟩))
  have h12 (h1 : p ∈ beta 1) (h2 : p ∈ beta 2) :=
    let z := h47.symm ⟨p, ⟨h1, h2⟩⟩
    check_eq h1 h2 z.1 z.2.1 z.2.2 (by
      rw [hB_apply_of_mem_partialBSet 1 (Or.inr z.2), hPartialB_one_of_B47 z.2]
      exact congrArg Subtype.val (h47.apply_symm_apply ⟨p, ⟨h1, h2⟩⟩))
  rcases i with ⟨_ | _ | _ | _, hi'⟩ <;> rcases j with ⟨_ | _ | _ | _, hj'⟩
  · rfl
  · exact h01 hi hj
  · exact h02 hi hj
  · omega
  · exact (h01 hj hi).symm
  · rfl
  · exact h12 hi hj
  · omega
  · exact (h02 hj hi).symm
  · exact (h12 hj hi).symm
  · rfl
  all_goals omega

private lemma mem_cp2BSet_cases (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    x ∈ cp2BSet 0 ∨ x ∈ cp2BSet 1 ∨ x ∈ cp2BSet 2 := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (iUnion_cp2BSet.symm ▸ mem_univ x)
  rcases j with ⟨_ | _ | _ | _, h⟩
  · exact Or.inl hj
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr hj)
  · omega

private lemma mem_beta_cases (p : ComplexProjectiveSpace 2) :
    p ∈ beta 0 ∨ p ∈ beta 1 ∨ p ∈ beta 2 := by
  have hp : p ∈ beta 0 ∪ beta 1 ∪ beta 2 := by rw [beta_union_eq_univ]; trivial
  rcases hp with (h0 | h1) | h2
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

private def hSubdivToFun (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    ComplexProjectiveSpace 2 := by
  classical
  exact if h0 : x ∈ cp2BSet 0 then (hB 0 ⟨x, h0⟩).1
  else if h1 : x ∈ cp2BSet 1 then (hB 1 ⟨x, h1⟩).1
  else (hB 2 ⟨x, ((mem_cp2BSet_cases x).resolve_left h0).resolve_left h1⟩).1

private lemma hSubdivToFun_of_mem (j : Fin 3)
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ cp2BSet j) :
    hSubdivToFun x = (hB j ⟨x, hx⟩ : ComplexProjectiveSpace 2) := by
  classical
  change (if h0 : x ∈ cp2BSet 0 then (hB 0 ⟨x, h0⟩).1
    else if h1 : x ∈ cp2BSet 1 then (hB 1 ⟨x, h1⟩).1 else (hB 2 ⟨x, _⟩).1) = _
  by_cases h0 : x ∈ cp2BSet 0
  · rw [dite_eq_left h0]; exact hB_agree 0 j x h0 hx
  · rw [dite_eq_right h0]
    by_cases h1 : x ∈ cp2BSet 1
    · rw [dite_eq_left h1]; exact hB_agree 1 j x h1 hx
    · rw [dite_eq_right h1]; exact hB_agree 2 j x _ hx

private def hSubdivInvFun (p : ComplexProjectiveSpace 2) :
    AbstractSimplicialComplex.Realization cp2NineSubdiv := by
  classical
  exact if h0 : p ∈ beta 0 then ((hB 0).symm ⟨p, h0⟩).1
  else if h1 : p ∈ beta 1 then ((hB 1).symm ⟨p, h1⟩).1
  else ((hB 2).symm ⟨p, ((mem_beta_cases p).resolve_left h0).resolve_left h1⟩).1

private lemma hSubdivInvFun_of_mem (j : Fin 3) {p : ComplexProjectiveSpace 2} (hp : p ∈ beta j) :
    hSubdivInvFun p =
      ((hB j).symm ⟨p, hp⟩ : AbstractSimplicialComplex.Realization cp2NineSubdiv) := by
  classical
  change (if h0 : p ∈ beta 0 then ((hB 0).symm ⟨p, h0⟩).1
    else if h1 : p ∈ beta 1 then ((hB 1).symm ⟨p, h1⟩).1 else ((hB 2).symm ⟨p, _⟩).1) = _
  by_cases h0 : p ∈ beta 0
  · rw [dite_eq_left h0]; exact hB_symm_agree 0 j p h0 hp
  · rw [dite_eq_right h0]
    by_cases h1 : p ∈ beta 1
    · rw [dite_eq_left h1]; exact hB_symm_agree 1 j p h1 hp
    · rw [dite_eq_right h1]; exact hB_symm_agree 2 j p _ hp

/-- Global equivariant homeomorphism $|\mathrm{subdiv}(\mathbb{CP}^2_9)| \simeq_t \mathbb{CP}^2$
obtained by gluing $h_{B_0}, h_{B_1}, h_{B_2}$. -/
def hSubdiv : AbstractSimplicialComplex.Realization cp2NineSubdiv ≃ₜ ComplexProjectiveSpace 2 := by
  have hleft : Function.LeftInverse hSubdivInvFun hSubdivToFun := fun x ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (iUnion_cp2BSet.symm ▸ mem_univ x)
    have hp : hSubdivToFun x ∈ beta j := by
      rw [hSubdivToFun_of_mem j hj]; exact (hB j ⟨x, hj⟩).2
    rw [hSubdivInvFun_of_mem j hp,
      show (⟨hSubdivToFun x, hp⟩ : beta j) = hB j ⟨x, hj⟩ from
        Subtype.ext (hSubdivToFun_of_mem j hj), Homeomorph.symm_apply_apply]
  have hright : Function.RightInverse hSubdivInvFun hSubdivToFun := fun p ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (iUnion_beta.symm ▸ mem_univ p)
    have hx : hSubdivInvFun p ∈ cp2BSet j := by
      rw [hSubdivInvFun_of_mem j hj]; exact ((hB j).symm ⟨p, hj⟩).2
    rw [hSubdivToFun_of_mem j hx,
      show (⟨hSubdivInvFun p, hx⟩ : cp2BSet j) = (hB j).symm ⟨p, hj⟩ from
        Subtype.ext (hSubdivInvFun_of_mem j hj), Homeomorph.apply_symm_apply]
  have hcont : Continuous hSubdivToFun := by
    have hc (j : Fin 3) : ContinuousOn hSubdivToFun (cp2BSet j) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (hB j).continuous).congr fun x ↦
        (hSubdivToFun_of_mem j x.2).symm
    have huniv : (Set.univ : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv)) =
        (cp2BSet 0 ∪ cp2BSet 1) ∪ cp2BSet 2 := by
      ext x; simp only [mem_univ, true_iff, mem_union]
      rcases mem_cp2BSet_cases x with h0 | h1 | h2
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    rw [← continuousOn_univ, huniv]
    exact ((hc 0).union_of_isClosed (hc 1) (isClosed_cp2BSet 0)
      (isClosed_cp2BSet 1)).union_of_isClosed
      (hc 2) ((isClosed_cp2BSet 0).union (isClosed_cp2BSet 1)) (isClosed_cp2BSet 2)
  exact hcont.homeoOfEquivCompactToT2
    (f := { toFun := hSubdivToFun, invFun := hSubdivInvFun,
            left_inv := hleft, right_inv := hright })

/-- Global equivariant homeomorphism $|\mathbb{CP}^2_9| \simeq_t \mathbb{CP}^2$. -/
def hMain : AbstractSimplicialComplex.Realization cp2Nine ≃ₜ ComplexProjectiveSpace 2 :=
  cp2SubdivToOrig.symm.trans hSubdiv

/-- On each trisection piece $B_j$, `hSubdiv` restricts to `hB j`. -/
theorem hSubdiv_apply_of_mem_cp2BSet (j : Fin 3)
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ cp2BSet j) :
    hSubdiv x = (hB j ⟨x, hx⟩ : ComplexProjectiveSpace 2) :=
  hSubdivToFun_of_mem j hx

/-- On $B_{14}$, `hSubdiv` restricts to `h14`. -/
theorem hSubdiv_apply_of_mem_B14Set
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ B14Set) :
    hSubdiv x = (h14 ⟨x, hx⟩ : ComplexProjectiveSpace 2) := by
  rw [hSubdiv_apply_of_mem_cp2BSet 0 hx.1, hB_apply_of_mem_partialBSet 0 (Or.inl hx),
    hPartialB_zero_of_B14 hx]

/-- On $B_{147}$, `hSubdiv` restricts to `h147`. -/
theorem hSubdiv_apply_of_mem_B147Set
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ B147Set) :
    hSubdiv x = (h147 ⟨x, hx⟩ : ComplexProjectiveSpace 2) := by
  rw [hSubdiv_apply_of_mem_B14Set (b147Set_subset_B14Set hx), h14_eq_h147 ⟨x, hx⟩]

/-- `hSubdiv` maps each cone $B_j$ onto $\beta_j$. -/
theorem hSubdiv_image_cp2BSet (j : Fin 3) : hSubdiv '' cp2BSet j = beta j := by
  ext p; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hSubdiv_apply_of_mem_cp2BSet j hx]; exact (hB j ⟨x, hx⟩).2
  · intro hp
    let x : cp2BSet j := (hB j).symm ⟨p, hp⟩
    refine ⟨x.1, x.2, ?_⟩
    rw [hSubdiv_apply_of_mem_cp2BSet j x.2]
    exact congrArg Subtype.val ((hB j).apply_symm_apply ⟨p, hp⟩)

/-- `hSubdiv` conjugates `subdivRealS` to `sigmaComplex`. -/
theorem hSubdiv_subdivRealS (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    hSubdiv (subdivRealS x) = sigmaComplex (hSubdiv x) := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (iUnion_cp2BSet.symm ▸ mem_univ x)
  rw [hSubdiv_apply_of_mem_cp2BSet (j + 1) ((subdivRealS_mem_cp2BSet_iff j x).2 hj),
    hSubdiv_apply_of_mem_cp2BSet j hj, hB_subdivRealS j ⟨x, hj⟩]

/-- `hSubdiv` conjugates `subdivRealT` to `tauComplex`. -/
theorem hSubdiv_subdivRealT (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    hSubdiv (subdivRealT x) = tauComplex (hSubdiv x) := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (iUnion_cp2BSet.symm ▸ mem_univ x)
  rw [hSubdiv_apply_of_mem_cp2BSet j ((subdivRealT_mem_cp2BSet_iff j x).2 hj),
    hSubdiv_apply_of_mem_cp2BSet j hj, hB_subdivRealT j ⟨x, hj⟩]

/-! ### 3. Theorem 5.1 and the $T$-Fixed $\mathbb{RP}^2_6$ Restriction -/

private lemma hMain_orig_vertex (i : Fin 9) :
    hMain (AbstractSimplicialComplex.vertex cp2Nine i) =
      hSubdiv (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig i)) := by
  change hSubdiv (cp2SubdivToOrig.symm (AbstractSimplicialComplex.vertex cp2Nine i)) = _
  rw [← cp2SubdivToOrig_orig i, Homeomorph.symm_apply_apply]

/-- `hMain` maps vertex $1$ (`0`) to $[1 : 0 : 0]$. -/
theorem hMain_vertex_one :
    hMain (AbstractSimplicialComplex.vertex cp2Nine 0) = affineParam 0 ![0, 0] := by
  rw [hMain_orig_vertex 0]
  change hSubdiv (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert 0))) = _
  rw [hSubdiv_apply_of_mem_cp2BSet 0 (vertex_core_mem_cp2BSet 0), hB_vertex_core 0]

/-- `hMain` maps vertex $4$ (`3`) to $[0 : 1 : 0]$. -/
theorem hMain_vertex_four :
    hMain (AbstractSimplicialComplex.vertex cp2Nine 3) = affineParam 1 ![0, 0] := by
  rw [hMain_orig_vertex 3]
  change hSubdiv (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert 1))) = _
  rw [hSubdiv_apply_of_mem_cp2BSet 1 (vertex_core_mem_cp2BSet 1), hB_vertex_core 1]

/-- `hMain` maps vertex $7$ (`6`) to $[0 : 0 : 1]$. -/
theorem hMain_vertex_seven :
    hMain (AbstractSimplicialComplex.vertex cp2Nine 6) = affineParam 2 ![0, 0] := by
  rw [hMain_orig_vertex 6]
  change hSubdiv (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert 2))) = _
  rw [hSubdiv_apply_of_mem_cp2BSet 2 (vertex_core_mem_cp2BSet 2), hB_vertex_core 2]

/-- `hMain` maps each trisection piece $B_j$ onto $\beta_j$. -/
theorem hMain_image_B (j : Fin 3) :
    hMain '' (cp2SubdivToOrig '' cp2BSet j) = beta j := by
  have heq : hMain '' (cp2SubdivToOrig '' cp2BSet j) = hSubdiv '' cp2BSet j := by
    ext p; simp only [mem_image, hMain, Homeomorph.trans_apply]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hp⟩ ↦ ⟨y, hy, by rwa [Homeomorph.symm_apply_apply] at hp⟩,
      fun ⟨y, hy, hp⟩ ↦ ⟨cp2SubdivToOrig y, ⟨y, hy, rfl⟩, by rwa [Homeomorph.symm_apply_apply]⟩⟩
  rw [heq, hSubdiv_image_cp2BSet j]

/-- `hMain` conjugates $S$ (`cp2RealS`) to $\Sigma$ (`sigmaComplex`). -/
theorem hMain_cp2RealS (x : AbstractSimplicialComplex.Realization cp2Nine) :
    hMain (cp2RealS x) = sigmaComplex (hMain x) := by
  let y := cp2SubdivToOrig.symm x
  have hy : cp2SubdivToOrig y = x := cp2SubdivToOrig.apply_symm_apply x
  have hSy : cp2SubdivToOrig.symm (cp2RealS x) = subdivRealS y := by
    apply cp2SubdivToOrig.injective
    rw [cp2SubdivToOrig.apply_symm_apply, cp2SubdivToOrig_subdivRealS, hy]
  change hSubdiv (cp2SubdivToOrig.symm (cp2RealS x)) = sigmaComplex (hSubdiv y)
  rw [hSy, hSubdiv_subdivRealS]

/-- `hMain` conjugates $T$ (`cp2RealT`) to $\mathcal{T}$ (`tauComplex`). -/
theorem hMain_cp2RealT (x : AbstractSimplicialComplex.Realization cp2Nine) :
    hMain (cp2RealT x) = tauComplex (hMain x) := by
  let y := cp2SubdivToOrig.symm x
  have hy : cp2SubdivToOrig y = x := cp2SubdivToOrig.apply_symm_apply x
  have hTy : cp2SubdivToOrig.symm (cp2RealT x) = subdivRealT y := by
    apply cp2SubdivToOrig.injective
    rw [cp2SubdivToOrig.apply_symm_apply, cp2SubdivToOrig_subdivRealT, hy]
  change hSubdiv (cp2SubdivToOrig.symm (cp2RealT x)) = tauComplex (hSubdiv y)
  rw [hTy, hSubdiv_subdivRealT]

/-- Existence of an equivariant trisection homeomorphism
$h : |\mathbb{CP}^2_9| \simeq_t \mathbb{CP}^2$ sending vertices $1, 4, 7$ to $[1:0:0], [0:1:0],
[0:0:1]$, mapping each $B_j$ onto $\beta_j$, conjugating $S$ to $\Sigma$, and conjugating $T$ to
$\mathcal{T}$. -/
theorem main_theorem :
    ∃ h : AbstractSimplicialComplex.Realization cp2Nine ≃ₜ ComplexProjectiveSpace 2,
      (h (AbstractSimplicialComplex.vertex cp2Nine 0) = affineParam 0 ![0, 0] ∧
        h (AbstractSimplicialComplex.vertex cp2Nine 3) = affineParam 1 ![0, 0] ∧
        h (AbstractSimplicialComplex.vertex cp2Nine 6) = affineParam 2 ![0, 0]) ∧
      (∀ j : Fin 3, h '' (cp2SubdivToOrig '' cp2BSet j) = beta j) ∧
      (∀ x, h (cp2RealS x) = sigmaComplex (h x)) ∧
      (∀ x, h (cp2RealT x) = tauComplex (h x)) :=
  ⟨hMain, ⟨hMain_vertex_one, hMain_vertex_four, hMain_vertex_seven⟩,
    hMain_image_B, hMain_cp2RealS, hMain_cp2RealT⟩

private def hMainFixedPoints :
    Function.fixedPoints cp2RealT ≃ₜ Function.fixedPoints tauComplex :=
  restrictHomeo hMain fun x ↦ by
    simp only [Function.mem_fixedPoints_iff, ← hMain_cp2RealT, hMain.injective.eq_iff]

/-- Restriction of `hMain` to the $T$-fixed locus, yielding a homeomorphism
$|\mathbb{R}\mathbb{P}^2_6| \simeq_t \mathbb{R}\mathbb{P}^2$. -/
def hMainFixedReal :
    AbstractSimplicialComplex.Realization rp2Six ≃ₜ RealProjectiveSpace 2 :=
  (rp2SixHomeomorphFixedPointsT.trans hMainFixedPoints).trans
    fixedPointsTauComplexHomeomorph.symm

private lemma ofRealProjectiveSpace_sigmaReal (q : RealProjectiveSpace 2) :
    TauCeti.ComplexProjectiveSpace.ofRealProjectiveSpace 2 (sigmaReal q) =
      sigmaComplex (TauCeti.ComplexProjectiveSpace.ofRealProjectiveSpace 2 q) := by
  induction q using RealProjectiveSpace.inductionOn with
  | h v =>
    rw [sigmaReal_mk, ofRealProjectiveSpace_mk, ofRealProjectiveSpace_mk, sigmaComplex_mk]
    refine congrArg (ComplexProjectiveSpace.mk 2) (Subtype.ext (PiLp.ext fun i ↦ ?_))
    have hshift : (shiftSphere 1 v).1 i = v.1 (i - 1) := rfl
    simp [sigmaLinearIsometry_apply, hshift]

/-- `hMainFixedReal` intertwines the real-projective embedding with `hMain`. -/
theorem ofRealProjectiveSpace_hMainFixedReal
    (x : AbstractSimplicialComplex.Realization rp2Six) :
    TauCeti.ComplexProjectiveSpace.ofRealProjectiveSpace 2 (hMainFixedReal x) =
      hMain (rp2SixHomeomorphFixedPointsT x) := by
  rw [← coe_fixedPointsTauComplexHomeomorph_apply]
  change (fixedPointsTauComplexHomeomorph (fixedPointsTauComplexHomeomorph.symm
    (hMainFixedPoints (rp2SixHomeomorphFixedPointsT x))) : ComplexProjectiveSpace 2) = _
  rw [Homeomorph.apply_symm_apply]; rfl

/-- `hMainFixedReal` conjugates `rp2RealS` to `sigmaReal`. -/
theorem hMainFixedReal_rp2RealS (x : AbstractSimplicialComplex.Realization rp2Six) :
    hMainFixedReal (rp2RealS x) = sigmaReal (hMainFixedReal x) := by
  apply fixedPointsTauComplexHomeomorph.injective
  apply Subtype.ext
  rw [coe_fixedPointsTauComplexHomeomorph_apply, coe_fixedPointsTauComplexHomeomorph_apply,
    ofRealProjectiveSpace_hMainFixedReal, ofRealProjectiveSpace_sigmaReal,
    ofRealProjectiveSpace_hMainFixedReal, rp2SixHomeomorphFixedPointsT_S, hMain_cp2RealS]

/-! ### 4. Section 6 Vertex Image Table (`CP2paper.tex` lines 684–692) -/

/-- `hSubdiv` sends vertex $1$ (`orig 0`) to $[1 : 0 : 0]$. -/
theorem hSubdiv_vertex_one :
    hSubdiv (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig 0)) = affineParam 0 ![0, 0] := by
  change hSubdiv (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig (coreVert 0))) = _
  rw [hSubdiv_apply_of_mem_cp2BSet 0 (vertex_core_mem_cp2BSet 0), hB_vertex_core 0]

/-- `hSubdiv` sends $[14]$ (`vertexMid14`) to $[1 : 1 : 0]$. -/
theorem hSubdiv_vertex_mid14 :
    hSubdiv vertexMid14 = affineParam 0 ![1, 0] := by
  rw [hSubdiv_apply_of_mem_B14Set
    (b14DoublePrimeSet_subset_B14Set vertexMid14_mem_B14DoublePrimeSet), h14_vertexMid14]

/-- `hSubdiv` sends $[147]$ (`center147B147`) to $[1 : 1 : 1]$. -/
theorem hSubdiv_vertex_center147 :
    hSubdiv center147B147.1 = affineParam 0 ![1, 1] := by
  rw [hSubdiv_apply_of_mem_B147Set center147B147.2, h147_center147]

/-- `hSubdiv` sends $[56]$ (`mid56B147`) to $[1 : 1 : -1]$. -/
theorem hSubdiv_mid56 :
    hSubdiv mid56B147.1 = affineParam 0 ![1, -1] := by
  rw [hSubdiv_apply_of_mem_B147Set mid56B147.2, h147_mid56]

private lemma orig2B147_val_eq :
    orig2B147.1 = AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig 1) := by
  apply Subtype.ext
  change (torus7RealizationHomeomorphB147 (AbstractSimplicialComplex.vertex torus7 1)).1.1 = _
  rw [torus7RealizationHomeomorphB147_apply, AbstractSimplicialComplex.vertex_val,
    AbstractSimplicialComplex.vertex_val, Finsupp.mapDomain_single]; rfl

/-- `hSubdiv` sends vertex $2$ (`orig 1`) to $[1 : e^{4\pi i/7} : e^{12\pi i/7}]$. -/
theorem hSubdiv_vertex_two :
    hSubdiv (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig 1)) =
      affineParam 0 ![Complex.exp (4 * Real.pi * Complex.I / 7),
        Complex.exp (12 * Real.pi * Complex.I / 7)] := by
  rw [← orig2B147_val_eq, hSubdiv_apply_of_mem_B147Set orig2B147.2, h147_orig2]

/-- `hMain` sends vertex $2$ (`1 : Fin 9`) to $[1 : e^{4\pi i/7} : e^{12\pi i/7}]$. -/
theorem hMain_vertex_two :
    hMain (AbstractSimplicialComplex.vertex cp2Nine 1) =
      affineParam 0 ![Complex.exp (4 * Real.pi * Complex.I / 7),
        Complex.exp (12 * Real.pi * Complex.I / 7)] := by
  rw [hMain_orig_vertex 1, hSubdiv_vertex_two]

/-- `hSubdiv` sends $[259]$ (`bary259`) to $[1 : e^{4\pi i/7} : 0]$. -/
theorem hSubdiv_bary259 :
    hSubdiv bary259 = affineParam 0 ![Complex.exp (4 * Real.pi * Complex.I / 7), 0] := by
  rw [hSubdiv_apply_of_mem_B14Set (b14PrimeSet_subset_B14Set bary259_mem_B14PrimeSet), h14_bary259]

/-! ### 5. Source-Discrepancy Counterexamples -/

/-- No map $h : |\mathbb{CP}^2_9| \to \mathbb{CP}^2$ sending $1 \mapsto [1:0:0]$ and
$4 \mapsto [0:1:0]$ can conjugate $S = (147)(258)(369)$ to the leftward shift
$\Sigma_{\mathrm{lit}} : [z_0:z_1:z_2] \mapsto [z_1:z_2:z_0]$; the covariant shift
$\Sigma = \Sigma_{\mathrm{lit}}^{-1}$ is required instead. -/
theorem not_exists_equivariant_sigmaComplexLit :
    ¬ ∃ h : AbstractSimplicialComplex.Realization cp2Nine → ComplexProjectiveSpace 2,
      h (AbstractSimplicialComplex.vertex cp2Nine 0) = affineParam 0 ![0, 0] ∧
      h (AbstractSimplicialComplex.vertex cp2Nine 3) = affineParam 1 ![0, 0] ∧
      ∀ x, h (cp2RealS x) = sigmaComplexLit (h x) := by
  rintro ⟨h, h0, h3, hS⟩
  have hstep := hS (AbstractSimplicialComplex.vertex cp2Nine 0)
  rw [cp2RealS_vertex 0, show cp2PermS 0 = 3 by decide, h3, h0, sigmaComplexLit_eq_symm] at hstep
  have h2 : sigmaComplex.symm (affineParam 0 ![0, 0]) = affineParam 2 ![0, 0] := by
    apply sigmaComplex.injective
    rw [sigmaComplex.apply_symm_apply, sigmaComplex_affineParam_zero 2]; rfl
  rw [h2] at hstep
  have hmem1 : affineParam 1 (![0, 0] : Fin 2 → ℂ) ∈ affineOpen 1 := by simp
  rw [hstep, affineParam_eq_ofNeZero', ofNeZero_mem_affineOpen_iff] at hmem1
  have hzero : (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 2 1 ![0, 0])).ofLp 1 = 0 := rfl
  exact hmem1 hzero

/-- The point $[1 : 1 : i]$ lies on the boundary disk
$\Delta_{14}'' = \{[1:1:z] : |z| \le 1\}$, hence not in
$\beta_{14} \setminus (\Delta_{14}' \cup \Delta_{14}'')$. -/
theorem point_one_one_I_not_mem_beta14_diff :
    affineParam 0 ![1, Complex.I] ∉ beta14 \ (delta14Prime ∪ delta14DoublePrime) :=
  fun h ↦ h.2 (Or.inr point_one_I_mem_delta14DoublePrime)

/-- The point $[1 : i : 0]$ lies in the open half-solid-torus component
$(\beta_{14} \setminus (\Delta_{14}' \cup \Delta_{14}'')) \cap \Upsilon_{14}$, providing a
correct interior basepoint for $\Upsilon_{14}$. -/
theorem point_I_zero_mem_beta14_diff :
    affineParam 0 ![Complex.I, 0] ∈
      (beta14 \ (delta14Prime ∪ delta14DoublePrime)) ∩ upsilon14 := by
  refine ⟨⟨upsilon14_subset_beta14 point_I_zero_mem_upsilon14, ?_⟩, point_I_zero_mem_upsilon14⟩
  rintro (⟨z, -, hz⟩ | ⟨z, -, hz⟩)
  · have h1 := congrArg (ratio 0 1) hz
    simp only [ratio_affineParam, Fin.insertNth_apply_same, div_one] at h1
    have him := congrArg Complex.im h1
    simp at him
  · have h1 := congrArg (ratio 0 1) hz
    simp only [ratio_affineParam, Fin.insertNth_apply_same, div_one] at h1
    have him := congrArg Complex.im h1
    simp at him

end

end Papers.arxiv_2205_00595
