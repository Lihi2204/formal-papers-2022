module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, Takashi Komatsu, Norio Konno,
   Iwao Sato, "Metzler/Zeta Correspondence", arXiv:2205.00457, https://arxiv.org/abs/2205.00457,
   DOI: https://doi.org/10.1016/j.disc.2023.113418. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_00457.MetzlerDeterminant

/-!
# Compiling Counterexamples for Erratum 2 (Section 5 Determinant Formula)

This module formalizes compiling counterexamples on concrete finite connected loopless digraphs
with positive rates demonstrating the three discrepancies in the unguarded general digraph
determinant formula of Section 5 of Ide, Komatsu, Konno, and Sato, *Metzler/Zeta Correspondence*
(`arXiv:2205.00457`, `main.tex:585-591, 872, 880`).

## Main declarations

- `directedCycle3`, `isConnected_directedCycle3`, `erratum2_pole_directedCycle3`:
  division-by-zero pole at $u = -1/3$ on the directed $3$-cycle $C_3$ with $\beta = 1, \delta = 1$.
- `symmetricK2`, `isConnected_symmetricK2`, `paperSymReturnDiag`,
  `erratum2_extra_neg_u_symmetricK2`: spurious $-u$ factor in $\tilde{D}_{uu}$ (`main.tex:872`)
  evaluated on the symmetric digraph of $K_2$ at $\beta = 1, \delta = 1, u = 1$.
- `threeVertexAsymSymDigraph`, `isConnected_threeVertexAsymSymDigraph`,
  `erratum2_swapped_transpose_threeVertexDigraph`: swapped transposes on $A_{\mathrm{nsym}}$ and
  $A_{\mathrm{sym}}$ (`main.tex:586` vs `main.tex:880`) evaluated on a connected $3$-vertex digraph
  combining a heterogeneous symmetric pair with asymmetric arcs.
-/

@[expose] public section

namespace Papers.arxiv_2205_00457

open Finset Matrix
open scoped BigOperators

section Erratum2

private lemma reachable_of_adj_fin3 (G : SimpleGraph (Fin 3))
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2) : G.Connected where
  preconnected u v := by
    have r01 : G.Reachable 0 1 := h01.reachable
    have r12 : G.Reachable 1 2 := h12.reachable
    have r02 : G.Reachable 0 2 := r01.trans r12
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact r01
    · exact r02
    · exact r01.symm
    · exact SimpleGraph.Reachable.refl 1
    · exact r12
    · exact r02.symm
    · exact r12.symm
    · exact SimpleGraph.Reachable.refl 2

/-- Directed $3$-cycle $0 \to 1 \to 2 \to 0$ on `Fin 3`. -/
def directedCycle3 : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

@[simp] lemma directedCycle3_adj (i j : Fin 3) :
    directedCycle3.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := .rfl

instance : DecidableRel directedCycle3.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)))

/-- `directedCycle3` is loopless. -/
theorem isLoopless_directedCycle3 : directedCycle3.IsLoopless := by
  intro i h; fin_cases i <;> simp at h

/-- `directedCycle3` is weakly connected. -/
theorem isConnected_directedCycle3 : directedCycle3.toSimpleGraphInclusive.Connected :=
  reachable_of_adj_fin3 _
    ⟨by decide, Or.inl (by simp)⟩ ⟨by decide, Or.inl (by simp)⟩

/-- **Erratum 2(a) counterexample (Pole / division by zero at $u = -1/3$)**: on the connected
loopless directed $3$-cycle $C_3$ with unit rates $\beta_e = 1, \delta_v = 1$, every denominator
$1 + \gamma_e u = 1 + 3u$ vanishes at $u = -1/3$, whereas
$\det(I_6 - (-1/3)\mathcal{A}) = 1/729 \neq 0$. -/
theorem erratum2_pole_directedCycle3 :
    let δ : Fin 3 → ℝ := fun _ ↦ 1
    let β : directedCycle3.arcSet → ℝ := fun _ ↦ 1
    let u : ℝ := -1 / 3
    (∀ e : directedCycle3.arcSet, 1 + arcGamma directedCycle3 δ β e * u = 0) ∧
      (1 - u • sisMetzlerMatrix directedCycle3 δ β).det = 1 / 729 := by
  intro δ β u
  refine ⟨fun ⟨⟨i, j⟩, hij⟩ ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [arcGamma_def, δ, β, u] <;> norm_num,
    ?_⟩
  have hemp : symArcPairs directedCycle3 = ∅ := by
    ext p; simp only [symArcPairs_def, symArcs_def, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists, not_and]
    rintro ⟨⟨i, j⟩, hij⟩ hrev _; fin_cases i <;> fin_cases j <;> simp at hij hrev
  have hpoly := det_one_sub_smul_sisMetzlerMatrix_poly isLoopless_directedCycle3 δ β u
  simp only [hemp, Finset.prod_empty, one_mul] at hpoly
  rw [hpoly, Matrix.det_fin_three]
  have hsymN : ∀ w : Fin 3, symNeighbors directedCycle3 w = ∅ := fun w ↦ by
    ext x; fin_cases w <;> fin_cases x <;> simp [symNeighbors_def]
  have hin : inAsymNeighbors directedCycle3 0 = {2} ∧ inAsymNeighbors directedCycle3 1 = {0} ∧
      inAsymNeighbors directedCycle3 2 = {1} :=
    ⟨by ext x; fin_cases x <;> simp [inAsymNeighbors_def],
     by ext x; fin_cases x <;> simp [inAsymNeighbors_def],
     by ext x; fin_cases x <;> simp [inAsymNeighbors_def]⟩
  simp only [sisClearedPolyMatrix_def, rowDenomPoly_def, rowAsymDenom_def, rowSymDenom_def,
    hsymN, hin.1, hin.2.1, hin.2.2, Finset.prod_empty, Finset.prod_singleton,
    Finset.sum_empty, mul_one, mul_zero, add_zero]
  simp [arcGamma_def, arcEpsilon_def, δ, β, u]; norm_num

/-- Symmetric digraph of $K_2$ on `Fin 2`. -/
def symmetricK2 : Digraph (Fin 2) where
  Adj i j := i ≠ j

@[simp] lemma symmetricK2_adj (i j : Fin 2) : symmetricK2.Adj i j ↔ i ≠ j := .rfl

instance : DecidableRel symmetricK2.Adj := fun i j ↦ inferInstanceAs (Decidable (i ≠ j))

/-- `symmetricK2` is loopless. -/
theorem isLoopless_symmetricK2 : symmetricK2.IsLoopless := fun _ h ↦ h rfl

/-- `symmetricK2` is connected. -/
theorem isConnected_symmetricK2 : symmetricK2.toSimpleGraphInclusive.Connected where
  preconnected u v := by
    have r01 : symmetricK2.toSimpleGraphInclusive.Reachable 0 1 :=
      SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by decide)⟩
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact r01
    · exact r01.symm
    · exact SimpleGraph.Reachable.refl 1

/-- Paper's unguarded $\tilde{D}$ with the spurious $-u$ factor (`main.tex:872`). -/
def paperSymReturnDiag {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {R : Type*} [Field R]
    (δ : V → R) (β : D.arcSet → R) (u : R) : Matrix V V R :=
  Matrix.diagonal fun w : V ↦
    -u * ∑ v : V,
      if h : D.Adj w v ∧ D.Adj v w then
        let e : D.arcSet := ⟨(w, v), h.1⟩
        let erev : D.arcSet := ⟨(v, w), h.2⟩
        β e * β erev * (1 + arcEpsilon D δ e * u) / arcPairPoly D δ β e h.2 u
      else 0

/-- **Erratum 2(b) counterexample (Extra $-u$ factor in $\tilde{D}$, `main.tex:872, 880`)**:
on the connected loopless symmetric digraph of $K_2$ with $\beta = 1, \delta = 1, u = 1$, the true
characteristic determinant is $\det(I_4 - \mathcal{A}) = 63$, whereas substituting the paper's
$\tilde{D}$ (with the extra $-u$ factor yielding $-u^3$ instead of $+u^2$) gives $39 \neq 63$. -/
theorem erratum2_extra_neg_u_symmetricK2 :
    let δ : Fin 2 → ℝ := fun _ ↦ 1
    let β : symmetricK2.arcSet → ℝ := fun _ ↦ 1
    let u : ℝ := 1
    (1 - u • sisMetzlerMatrix symmetricK2 δ β).det = 63 ∧
      (∏ e ∈ asymArcs symmetricK2, (1 + arcGamma symmetricK2 δ β e * u)) *
        (∏ p ∈ symArcPairs symmetricK2, pairPoly symmetricK2 δ β u p) *
        (1 + u • recoveryMatrix δ - u • asymAdjMatrix symmetricK2 δ β u -
          u • symAdjMatrix symmetricK2 δ β u +
          u ^ 2 • paperSymReturnDiag symmetricK2 δ β u).det = 39 := by
  intro δ β u
  have h01 : symmetricK2.Adj 0 1 := by decide
  have h10 : symmetricK2.Adj 1 0 := by decide
  have hγ : ∀ e : symmetricK2.arcSet, 1 + arcGamma symmetricK2 δ β e * u ≠ 0 := by
    rintro ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [arcGamma_def, δ, β, u] <;> norm_num
  have hG : ∀ (e : symmetricK2.arcSet) (hrev : symmetricK2.Adj e.1.2 e.1.1),
      arcPairPoly symmetricK2 δ β e hrev u ≠ 0 := by
    rintro ⟨⟨i, j⟩, hij⟩ _; fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [arcPairPoly_def, arcGamma_def, δ, β, u] <;> norm_num
  have hasym : asymArcs symmetricK2 = ∅ := by
    ext ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp [asymArcs_def] at hij ⊢
  have hpairs : symArcPairs symmetricK2 = {s((0 : Fin 2), 1)} := by
    ext p; induction p using Sym2.ind with
    | _ x y =>
      simp only [symArcPairs_def, symArcs_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      exact ⟨by rintro ⟨⟨⟨i, j⟩, hij⟩, _, hxy⟩; fin_cases i <;> fin_cases j <;> simp at hij <;>
          rw [← hxy] <;> simp [Sym2.eq_swap],
        fun hxy ↦ by rw [hxy]; exact ⟨⟨(0, 1), h01⟩, h10, rfl⟩⟩
  refine ⟨?_, ?_⟩
  · rw [det_one_sub_smul_sisMetzlerMatrix isLoopless_symmetricK2 δ β u hγ hG, hasym, hpairs,
      Finset.prod_empty, Finset.prod_singleton, one_mul, Matrix.det_fin_two]
    simp [pairPoly_mk symmetricK2 δ β u h01 h10, arcPairPoly_def, arcGamma_def, arcEpsilon_def,
      recoveryMatrix_def, symReturnDiag_def, δ, β, u, Fin.sum_univ_two]
    norm_num
  · rw [hasym, hpairs, Finset.prod_empty, Finset.prod_singleton, one_mul, Matrix.det_fin_two]
    simp [pairPoly_mk symmetricK2 δ β u h01 h10, arcPairPoly_def, arcGamma_def, arcEpsilon_def,
      recoveryMatrix_def, paperSymReturnDiag, δ, β, u, Fin.sum_univ_two]
    norm_num

/-- Connected loopless $3$-vertex digraph combining a symmetric pair `(0, 1), (1, 0)` with
asymmetric arcs `(1, 2)` and `(2, 0)`. -/
def threeVertexAsymSymDigraph : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

@[simp] lemma threeVertexAsymSymDigraph_adj (i j : Fin 3) :
    threeVertexAsymSymDigraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := .rfl

instance : DecidableRel threeVertexAsymSymDigraph.Adj := fun i j ↦ inferInstanceAs (Decidable
  ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)))

/-- `threeVertexAsymSymDigraph` is loopless. -/
theorem isLoopless_threeVertexAsymSymDigraph : threeVertexAsymSymDigraph.IsLoopless := by
  intro i h; fin_cases i <;> simp at h

/-- `threeVertexAsymSymDigraph` is weakly connected. -/
theorem isConnected_threeVertexAsymSymDigraph :
    threeVertexAsymSymDigraph.toSimpleGraphInclusive.Connected :=
  reachable_of_adj_fin3 _
    ⟨by decide, Or.inl (by simp)⟩ ⟨by decide, Or.inl (by simp)⟩

/-- **Erratum 2(c) counterexample (Swapped transposes on $A_{\mathrm{nsym}}$ and
$A_{\mathrm{sym}}$, `main.tex:586, 880`)**: on the connected loopless $3$-vertex digraph with
symmetric arcs $(0,1), (1,0)$ ($\beta_{(0,1)} = 1, \beta_{(1,0)} = 2$) and asymmetric arcs
$(1,2), (2,0)$ ($\beta = 1$), $\delta = 1$, $u = 1$, the true determinant is
$\det(I_7 - \mathcal{A}) = 2361$, whereas both transposed variants
(`- u • A_nsymᵀ - u • A_sym` in `main.tex:586` and `- u • A_nsym - u • A_symᵀ` in
`main.tex:880`) evaluate to $2280 \neq 2361$. -/
theorem erratum2_swapped_transpose_threeVertexDigraph :
    let δ : Fin 3 → ℝ := fun _ ↦ 1
    let β : threeVertexAsymSymDigraph.arcSet → ℝ := fun e ↦ if e.1 = (1, 0) then 2 else 1
    let u : ℝ := 1
    let prefactor :=
      (∏ e ∈ asymArcs threeVertexAsymSymDigraph,
          (1 + arcGamma threeVertexAsymSymDigraph δ β e * u)) *
        (∏ p ∈ symArcPairs threeVertexAsymSymDigraph, pairPoly threeVertexAsymSymDigraph δ β u p)
    (1 - u • sisMetzlerMatrix threeVertexAsymSymDigraph δ β).det = 2361 ∧
      prefactor *
        (1 + u • recoveryMatrix δ - u • (asymAdjMatrix threeVertexAsymSymDigraph δ β u)ᵀ -
          u • symAdjMatrix threeVertexAsymSymDigraph δ β u +
          u ^ 2 • symReturnDiag threeVertexAsymSymDigraph δ β u).det = 2280 ∧
      prefactor *
        (1 + u • recoveryMatrix δ - u • asymAdjMatrix threeVertexAsymSymDigraph δ β u -
          u • (symAdjMatrix threeVertexAsymSymDigraph δ β u)ᵀ +
          u ^ 2 • symReturnDiag threeVertexAsymSymDigraph δ β u).det = 2280 := by
  intro δ β u prefactor
  have h01 : threeVertexAsymSymDigraph.Adj 0 1 := by decide
  have h10 : threeVertexAsymSymDigraph.Adj 1 0 := by decide
  have h12 : threeVertexAsymSymDigraph.Adj 1 2 := by decide
  have h20 : threeVertexAsymSymDigraph.Adj 2 0 := by decide
  have hγ : ∀ e : threeVertexAsymSymDigraph.arcSet,
      1 + arcGamma threeVertexAsymSymDigraph δ β e * u ≠ 0 := by
    rintro ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [arcGamma_def, δ, β, u] <;> norm_num
  have hG : ∀ (e : threeVertexAsymSymDigraph.arcSet)
      (hrev : threeVertexAsymSymDigraph.Adj e.1.2 e.1.1),
      arcPairPoly threeVertexAsymSymDigraph δ β e hrev u ≠ 0 := by
    rintro ⟨⟨i, j⟩, hij⟩ hrev; fin_cases i <;> fin_cases j <;> simp at hij hrev <;>
      simp [arcPairPoly_def, arcGamma_def, δ, β, u] <;> norm_num
  let e12 : threeVertexAsymSymDigraph.arcSet := ⟨(1, 2), h12⟩
  let e20 : threeVertexAsymSymDigraph.arcSet := ⟨(2, 0), h20⟩
  have hasym : asymArcs threeVertexAsymSymDigraph = {e12, e20} := by
    ext ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;>
      simp [asymArcs_def, e12, e20, Subtype.ext_iff] at hij ⊢
  have hpairs : symArcPairs threeVertexAsymSymDigraph = {s((0 : Fin 3), 1)} := by
    ext p; induction p using Sym2.ind with
    | _ x y =>
      simp only [symArcPairs_def, symArcs_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      exact ⟨by rintro ⟨⟨⟨i, j⟩, hij⟩, hrev, hxy⟩; fin_cases i <;> fin_cases j <;>
          simp at hij hrev <;> rw [← hxy] <;> simp [Sym2.eq_swap],
        fun hxy ↦ by rw [hxy]; exact ⟨⟨(0, 1), h01⟩, h10, rfl⟩⟩
  have hpref : prefactor = 288 := by
    have hne : e12 ≠ e20 := fun h ↦ by
      have h1 := congrArg (fun a : threeVertexAsymSymDigraph.arcSet ↦ a.1.1) h
      simp [e12, e20] at h1
    simp only [prefactor, hasym, hpairs, Finset.prod_pair hne, Finset.prod_singleton]
    simp [pairPoly_mk threeVertexAsymSymDigraph δ β u h01 h10, arcPairPoly_def, arcGamma_def,
      e12, e20, δ, β, u]; norm_num
  have hdet : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M =
      1 + u • recoveryMatrix δ - u • asymAdjMatrix threeVertexAsymSymDigraph δ β u -
        u • symAdjMatrix threeVertexAsymSymDigraph δ β u +
        u ^ 2 • symReturnDiag threeVertexAsymSymDigraph δ β u → prefactor * M.det = 2361 := by
    rintro M rfl; rw [hpref, Matrix.det_fin_three]
    simp [arcPairPoly_def, arcGamma_def, arcEpsilon_def, recoveryMatrix_def, symReturnDiag_def,
      δ, β, u, Fin.sum_univ_three]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [det_one_sub_smul_sisMetzlerMatrix isLoopless_threeVertexAsymSymDigraph δ β u hγ hG]
    exact hdet _ rfl
  all_goals
    rw [hpref, Matrix.det_fin_three]
    simp [arcPairPoly_def, arcGamma_def, arcEpsilon_def, recoveryMatrix_def, symReturnDiag_def,
      δ, β, u, Fin.sum_univ_three]
    norm_num

end Erratum2

end Papers.arxiv_2205_00457
