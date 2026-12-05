module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Inherent Symmetries of
   graphs, paths, and Traveling Salesperson Problems", arXiv:2204.11987 (v1),
   https://arxiv.org/abs/2204.11987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11987.AsymmetricDecomposition
public import Papers.arxiv_2204_11987.SymmetricDecomposition

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Sym.Card

/-!
# Four-Way Orthogonal Decomposition of General Asymmetric Graphs

This module formalizes the four-way orthogonal direct-sum decomposition
$\mathbb{G}^n = (\mathbb{CPI}_S^n \oplus \mathbb{C}_S^n) \oplus
(\mathbb{ST}_A^n \oplus \mathbb{C}_A^n)$ of general zero-diagonal asymmetric edge fields, the
reduced cyclic residual $\mathcal{G}^n_{S, \mathrm{cyclic}} + \mathcal{G}^n_{A, \mathrm{cyclic}}$,
closed-walk, simple-cycle, Hamiltonian-tour, open-walk, and incomplete-graph transfer formulas,
and the complete five-vertex worked example and shortest-tour verification from Section 4
(L2295–2555) of Donald Saari, *Inherent Symmetries of graphs, paths, and Traveling Salesperson
Problems* (`arXiv:2204.11987v1`, under standard Lean axioms).

## Main declarations

- **Four-way orthogonal decomposition of $\mathbb{G}^n$**: `cpiPartS_symPartCLM_eq_cpiPartS`,
  `cyclicPartS_symPartCLM_eq_cyclicPartS`, `cpiPartA_skewPartCLM_eq_cpiPartA`,
  `cyclicPartA_skewPartCLM_eq_cyclicPartA`, `inner_cpiSubmoduleS_cyclicSubmoduleS_eq_zero`,
  `edgeInnerE_cpiSubmoduleS_cyclicSubmoduleS_eq_zero`,
  `inner_stronglyTransitive_cyclicSubmoduleA_eq_zero`,
  `edgeInnerE_stronglyTransitive_cyclicSubmoduleA_eq_zero`, `inner_symDecomp_skewDecomp_eq_zero`,
  `edgeInnerE_symDecomp_skewDecomp_eq_zero`, `fourWay_sup_eq_zeroDiagEdgeSubmodule`,
  `fourWay_inf_eq_bot`, `finrank_four_way_add`, `finrank_four_way_card`,
  `zeroDiagEdge_four_way_decomposition`, `zeroDiagEdge_four_way_unique`.
- **Reduced cyclic residual and walk-length formulas**: `reducedGraphPart`,
  `reducedGraphPart_eq_sub`, `vertexSumS_symPartCLM`, `vertexSumS_symPartCLM_of_mem_zeroDiag`,
  `avgHamiltonianS_symPartCLM`, `avgHamiltonianS_symPartCLM_of_mem_zeroDiag`,
  `cpiVertexWeight_symPartCLM`, `walkLength_closed_zeroDiag`, `walkLength_cycle_zeroDiag`,
  `walkLength_hamiltonian_zeroDiag`, `walkLength_hamiltonian_zeroDiag_reduced`,
  `walkLength_nonNil_zeroDiag`, `walkLength_hamiltonian_incomplete_general`.
- **Worked `Fin 5` example and global shortest tour**: `fig14Fun`, `fig14Graph`, `fig14Tour`,
  `fig14_decomposition_and_shortest_tour`.

## Source correspondence

Corresponding results in `main.tex` (`arXiv:2204.11987v1`):
-  average/excess four-way decomposition and incomplete-graph transfer
  (L2304–2306, L2535–2546): `zeroDiagEdge_four_way_decomposition`, `zeroDiagEdge_four_way_unique`,
  `reducedGraphPart`, `walkLength_closed_zeroDiag`, `walkLength_cycle_zeroDiag`,
  `walkLength_hamiltonian_zeroDiag`, `walkLength_nonNil_zeroDiag`,
  `walkLength_hamiltonian_incomplete_general`.
- Figure 14 worked $\mathcal{G}^5$ decomposition and shortest Hamiltonian tour (L2308–2550):
  `fig14Fun`, `fig14Graph`, `fig14Tour`, `fig14_decomposition_and_shortest_tour`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_11987

open WeightedGraph
open scoped InnerProductSpace

/-! ### Four-Way Orthogonal Direct-Sum Decomposition of $\mathbb{G}^n$ -/

section FourWayDecomposition
variable {V : Type*} [Fintype V]

private lemma starProjection_comp_eq_of_le
    {K L : Submodule ℝ (EuclideanSpace ℝ (V × V))} (hKL : K ≤ L)
    (p : EuclideanSpace ℝ (V × V)) :
    K.starProjection (L.starProjection p) = K.starProjection p := by
  have h0 : K.starProjection (p - L.starProjection p) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact fun w hw ↦ L.sub_starProjection_mem_orthogonal p w (hKL hw)
  rw [map_sub, sub_eq_zero] at h0; exact h0.symm

/-- Projecting onto `symEdgeSubmodule V` before `cpiPartS V` yields `cpiPartS V`. -/
theorem cpiPartS_symPartCLM_eq_cpiPartS (p : EuclideanSpace ℝ (V × V)) :
    cpiPartS V (symPartCLM V p) = cpiPartS V p := Subtype.ext <| by
  rw [coe_cpiPartS_eq_starProjection, coe_cpiPartS_eq_starProjection,
    coe_symPartCLM_eq_starProjection]
  exact starProjection_comp_eq_of_le cpiSubmoduleS_le_symEdgeSubmodule p
/-- Projecting onto `symEdgeSubmodule V` before `cyclicPartS V` yields `cyclicPartS V`. -/
theorem cyclicPartS_symPartCLM_eq_cyclicPartS (p : EuclideanSpace ℝ (V × V)) :
    cyclicPartS V (symPartCLM V p) = cyclicPartS V p := Subtype.ext <| by
  rw [coe_cyclicPartS_eq_starProjection, coe_cyclicPartS_eq_starProjection,
    coe_symPartCLM_eq_starProjection]
  exact starProjection_comp_eq_of_le cyclicSubmoduleS_le_symEdgeSubmodule p
/-- Projecting onto `skewEdgeSubmodule V` before `cpiPartA V` yields `cpiPartA V`. -/
theorem cpiPartA_skewPartCLM_eq_cpiPartA (p : EuclideanSpace ℝ (V × V)) :
    cpiPartA V (skewPartCLM V p) = cpiPartA V p := Subtype.ext <| by
  rw [coe_cpiPartA_eq_starProjection, coe_cpiPartA_eq_starProjection,
    coe_skewPartCLM_eq_starProjection]
  exact starProjection_comp_eq_of_le stronglyTransitiveSubmodule_le_skewEdgeSubmodule p
/-- Projecting onto `skewEdgeSubmodule V` before `cyclicPartA V` yields `cyclicPartA V`. -/
theorem cyclicPartA_skewPartCLM_eq_cyclicPartA (p : EuclideanSpace ℝ (V × V)) :
    cyclicPartA V (skewPartCLM V p) = cyclicPartA V p := Subtype.ext <| by
  rw [coe_cyclicPartA_eq_starProjection, coe_cyclicPartA_eq_starProjection,
    coe_skewPartCLM_eq_starProjection]
  exact starProjection_comp_eq_of_le cyclicSubmoduleA_le_skewEdgeSubmodule p

/-- Orthogonality of `cpiSubmoduleS V` and `cyclicSubmoduleS V` in `EuclideanSpace ℝ (V × V)`. -/
theorem inner_cpiSubmoduleS_cyclicSubmoduleS_eq_zero {x y : EuclideanSpace ℝ (V × V)}
    (hx : x ∈ cpiSubmoduleS V) (hy : y ∈ cyclicSubmoduleS V) : ⟪x, y⟫_ℝ = 0 := hy.1 x hx
/-- Orthogonality of `cpiSubmoduleS V` and `cyclicSubmoduleS V` under `edgeInnerE`. -/
theorem edgeInnerE_cpiSubmoduleS_cyclicSubmoduleS_eq_zero {x y : EuclideanSpace ℝ (V × V)}
    (hx : x ∈ cpiSubmoduleS V) (hy : y ∈ cyclicSubmoduleS V) : edgeInnerE x y = 0 := by
  rw [edgeInnerE_def, inner_cpiSubmoduleS_cyclicSubmoduleS_eq_zero hx hy, mul_zero]
/-- Orthogonality of `stronglyTransitiveSubmodule V` and `cyclicSubmoduleA V` under `⟪·, ·⟫_ℝ`. -/
theorem inner_stronglyTransitive_cyclicSubmoduleA_eq_zero {x y : EuclideanSpace ℝ (V × V)}
    (hx : x ∈ stronglyTransitiveSubmodule V) (hy : y ∈ cyclicSubmoduleA V) : ⟪x, y⟫_ℝ = 0 :=
  hy.1 x hx
/-- Orthogonality of `stronglyTransitiveSubmodule V` and `cyclicSubmoduleA V` under
`edgeInnerE`. -/
theorem edgeInnerE_stronglyTransitive_cyclicSubmoduleA_eq_zero {x y : EuclideanSpace ℝ (V × V)}
    (hx : x ∈ stronglyTransitiveSubmodule V) (hy : y ∈ cyclicSubmoduleA V) :
    edgeInnerE x y = 0 := by
  rw [edgeInnerE_def, inner_stronglyTransitive_cyclicSubmoduleA_eq_zero hx hy, mul_zero]
/-- Every element of `cpiSubmoduleS V ⊔ cyclicSubmoduleS V` is $\ell^2$-orthogonal to every
element of `stronglyTransitiveSubmodule V ⊔ cyclicSubmoduleA V`. -/
theorem inner_symDecomp_skewDecomp_eq_zero {x y : EuclideanSpace ℝ (V × V)}
    (hx : x ∈ cpiSubmoduleS V ⊔ cyclicSubmoduleS V)
    (hy : y ∈ stronglyTransitiveSubmodule V ⊔ cyclicSubmoduleA V) : ⟪x, y⟫_ℝ = 0 := by
  rw [cpiSubmoduleS_sup_cyclicSubmoduleS] at hx
  rw [stronglyTransitiveSubmodule_sup_cyclicSubmoduleA] at hy
  exact (real_inner_comm _ _).trans (inner_skewEdge_symm_eq_zero hy hx.1)
/-- Every element of `cpiSubmoduleS V ⊔ cyclicSubmoduleS V` has zero `edgeInnerE` pairing with
every element of `stronglyTransitiveSubmodule V ⊔ cyclicSubmoduleA V`. -/
theorem edgeInnerE_symDecomp_skewDecomp_eq_zero {x y : EuclideanSpace ℝ (V × V)}
    (hx : x ∈ cpiSubmoduleS V ⊔ cyclicSubmoduleS V)
    (hy : y ∈ stronglyTransitiveSubmodule V ⊔ cyclicSubmoduleA V) : edgeInnerE x y = 0 := by
  rw [edgeInnerE_def, inner_symDecomp_skewDecomp_eq_zero hx hy, mul_zero]

/-- Four-way direct-sum span:
$(\mathbb{CPI}_S^n + \mathbb{C}_S^n) + (\mathbb{ST}_A^n + \mathbb{C}_A^n) = \mathbb{G}^n$. -/
theorem fourWay_sup_eq_zeroDiagEdgeSubmodule :
    (cpiSubmoduleS V ⊔ cyclicSubmoduleS V) ⊔
      (stronglyTransitiveSubmodule V ⊔ cyclicSubmoduleA V) = zeroDiagEdgeSubmodule V := by
  rw [cpiSubmoduleS_sup_cyclicSubmoduleS, stronglyTransitiveSubmodule_sup_cyclicSubmoduleA,
    symEdgeSubmodule_sup_skewEdgeSubmodule]
/-- Disjointness of the symmetric and skew-symmetric pairs in the four-way decomposition:
$(\mathbb{CPI}_S^n + \mathbb{C}_S^n) \cap (\mathbb{ST}_A^n + \mathbb{C}_A^n) = \{0\}$. -/
theorem fourWay_inf_eq_bot :
    (cpiSubmoduleS V ⊔ cyclicSubmoduleS V) ⊓
      (stronglyTransitiveSubmodule V ⊔ cyclicSubmoduleA V) = ⊥ := by
  rw [cpiSubmoduleS_sup_cyclicSubmoduleS, stronglyTransitiveSubmodule_sup_cyclicSubmoduleA,
    symEdgeSubmodule_inf_skewEdgeSubmodule]
/-- The finite dimensions of the four orthogonal subspaces sum to the dimension of
`zeroDiagEdgeSubmodule V`. -/
theorem finrank_four_way_add :
    Module.finrank ℝ (cpiSubmoduleS V) + Module.finrank ℝ (cyclicSubmoduleS V) +
      Module.finrank ℝ (stronglyTransitiveSubmodule V) + Module.finrank ℝ (cyclicSubmoduleA V) =
      Module.finrank ℝ (zeroDiagEdgeSubmodule V) := by
  have hsym := Submodule.finrank_add_inf_finrank_orthogonal
    (cpiSubmoduleS_le_symEdgeSubmodule (V := V))
  have hskew := Submodule.finrank_add_inf_finrank_orthogonal
    (stronglyTransitiveSubmodule_le_skewEdgeSubmodule (V := V))
  have htot := Submodule.finrank_sup_add_finrank_inf_eq (symEdgeSubmodule V) (skewEdgeSubmodule V)
  rw [← cyclicSubmoduleS_def] at hsym; rw [← cyclicSubmoduleA_def] at hskew
  rw [symEdgeSubmodule_sup_skewEdgeSubmodule, symEdgeSubmodule_inf_skewEdgeSubmodule,
    finrank_bot, add_zero] at htot; omega
/-- Closed-form dimensions of all four summands and their sum $|V|(|V| - 1)$ for $3 \le |V|$. -/
theorem finrank_four_way_card (hn : 3 ≤ Fintype.card V) :
    Module.finrank ℝ (cpiSubmoduleS V) = Fintype.card V ∧
      Module.finrank ℝ (cyclicSubmoduleS V) = Fintype.card V * (Fintype.card V - 3) / 2 ∧
      Module.finrank ℝ (stronglyTransitiveSubmodule V) = Fintype.card V - 1 ∧
      Module.finrank ℝ (cyclicSubmoduleA V) = (Fintype.card V - 1).choose 2 ∧
      Fintype.card V + Fintype.card V * (Fintype.card V - 3) / 2 + (Fintype.card V - 1) +
        (Fintype.card V - 1).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
  refine ⟨finrank_cpiSubmoduleS hn, finrank_cyclicSubmoduleS hn,
    finrank_stronglyTransitiveSubmodule, finrank_cyclicSubmoduleA, ?_⟩
  have h := finrank_four_way_add (V := V)
  rwa [finrank_cpiSubmoduleS hn, finrank_cyclicSubmoduleS hn, finrank_stronglyTransitiveSubmodule,
    finrank_cyclicSubmoduleA, finrank_zeroDiagEdgeSubmodule] at h

/-- Existence of the four-way orthogonal decomposition for any $p \in \mathbb{G}^n$. -/
theorem zeroDiagEdge_four_way_decomposition {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ zeroDiagEdgeSubmodule V) :
    (cpiPartS V p : EuclideanSpace ℝ (V × V)) + (cyclicPartS V p : EuclideanSpace ℝ (V × V)) +
      (cpiPartA V p : EuclideanSpace ℝ (V × V)) +
      (cyclicPartA V p : EuclideanSpace ℝ (V × V)) = p := by
  have hs : (cpiPartS V p : EuclideanSpace ℝ (V × V)) +
      (cyclicPartS V p : EuclideanSpace ℝ (V × V)) = symPartCLM V p := by
    rw [← cpiPartS_symPartCLM_eq_cpiPartS p, ← cyclicPartS_symPartCLM_eq_cyclicPartS p]
    exact cpiPartS_add_cyclicPartS_of_mem_symEdge (symPartCLM V p).2
  have ha : (cpiPartA V p : EuclideanSpace ℝ (V × V)) +
      (cyclicPartA V p : EuclideanSpace ℝ (V × V)) = skewPartCLM V p := by
    rw [← cpiPartA_skewPartCLM_eq_cpiPartA p, ← cyclicPartA_skewPartCLM_eq_cyclicPartA p]
    exact cpiPartA_add_cyclicPartA (skewPartCLM V p).2
  rw [add_assoc (_ + _), ha, hs]; exact symPartCLM_add_skewPartCLM_of_mem_zeroDiag hp

/-- Uniqueness of the four-way orthogonal decomposition into components in `cpiSubmoduleS V`,
`cyclicSubmoduleS V`, `stronglyTransitiveSubmodule V`, and `cyclicSubmoduleA V`. -/
theorem zeroDiagEdge_four_way_unique {p p_scpi p_scyc p_acpi p_acyc : EuclideanSpace ℝ (V × V)}
    (hscpi : p_scpi ∈ cpiSubmoduleS V) (hscyc : p_scyc ∈ cyclicSubmoduleS V)
    (hacpi : p_acpi ∈ stronglyTransitiveSubmodule V) (hacyc : p_acyc ∈ cyclicSubmoduleA V)
    (hsum : p_scpi + p_scyc + p_acpi + p_acyc = p) :
    p_scpi = (cpiPartS V p : EuclideanSpace ℝ (V × V)) ∧
      p_scyc = (cyclicPartS V p : EuclideanSpace ℝ (V × V)) ∧
      p_acpi = (cpiPartA V p : EuclideanSpace ℝ (V × V)) ∧
      p_acyc = (cyclicPartA V p : EuclideanSpace ℝ (V × V)) := by
  have hps : p_scpi + p_scyc ∈ symEdgeSubmodule V :=
    Submodule.add_mem _ (cpiSubmoduleS_le_symEdgeSubmodule hscpi) hscyc.2
  have hpa : p_acpi + p_acyc ∈ skewEdgeSubmodule V :=
    Submodule.add_mem _ (stronglyTransitiveSubmodule_le_skewEdgeSubmodule hacpi) hacyc.2
  have hsym_eq : (symPartCLM V p : EuclideanSpace ℝ (V × V)) = p_scpi + p_scyc :=
    (coe_symPartCLM_eq_starProjection p).trans <|
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero hps fun w hw ↦ by
        rw [show p - (p_scpi + p_scyc) = p_acpi + p_acyc by rw [← hsum]; abel]
        exact inner_skewEdge_symm_eq_zero hpa hw.1
  have hskew_eq : (skewPartCLM V p : EuclideanSpace ℝ (V × V)) = p_acpi + p_acyc :=
    (coe_skewPartCLM_eq_starProjection p).trans <|
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero hpa fun w hw ↦ by
        rw [show p - (p_acpi + p_acyc) = p_scpi + p_scyc by rw [← hsum]; abel, real_inner_comm]
        exact inner_skewEdge_symm_eq_zero hw hps.1
  obtain ⟨h1, h2⟩ := eq_cpiPartS_and_cyclicPartS_of_add hscpi hscyc hsym_eq
  obtain ⟨h3, h4⟩ := skewEdge_decomposition_unique hacpi hacyc hskew_eq.symm
  rw [cpiPartS_symPartCLM_eq_cpiPartS] at h1; rw [cyclicPartS_symPartCLM_eq_cyclicPartS] at h2
  rw [cpiPartA_skewPartCLM_eq_cpiPartA] at h3; rw [cyclicPartA_skewPartCLM_eq_cyclicPartA] at h4
  exact ⟨h1.symm, h2.symm, h3, h4⟩

end FourWayDecomposition

/-! ### Reduced Cyclic Residual and Walk-Length Formulas in $\mathbb{G}^n$ -/

section WalkFormulas

/-- Reduced cyclic residual $\mathcal{G}^n_{S, \mathrm{cyclic}} +
\mathcal{G}^n_{A, \mathrm{cyclic}}$ of an edge vector $p$. -/
@[expose] noncomputable def reducedGraphPart (V : Type*) [Fintype V]
    (p : EuclideanSpace ℝ (V × V)) : EuclideanSpace ℝ (V × V) :=
  (cyclicPartS V p : EuclideanSpace ℝ (V × V)) + (cyclicPartA V p : EuclideanSpace ℝ (V × V))
variable {V : Type*} [Fintype V]
lemma reducedGraphPart_def (p : EuclideanSpace ℝ (V × V)) :
    reducedGraphPart V p = (cyclicPartS V p : EuclideanSpace ℝ (V × V)) +
      (cyclicPartA V p : EuclideanSpace ℝ (V × V)) := rfl
@[simp, grind =] lemma reducedGraphPart_apply (p : EuclideanSpace ℝ (V × V)) (i j : V) :
    reducedGraphPart V p (i, j) = (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (i, j) +
      (cyclicPartA V p : EuclideanSpace ℝ (V × V)) (i, j) := rfl
lemma reducedGraphPart_mem_zeroDiagEdgeSubmodule (p : EuclideanSpace ℝ (V × V)) :
    reducedGraphPart V p ∈ zeroDiagEdgeSubmodule V :=
  Submodule.add_mem _ (symEdgeSubmodule_le_zeroDiagEdgeSubmodule (cyclicPartS V p).2.2)
    (skewEdgeSubmodule_le_zeroDiagEdgeSubmodule (cyclicPartA V p).2.2)

/-- For $p \in \mathbb{G}^n$, the reduced cyclic residual equals $p$ minus its symmetric and
skew-symmetric closed-path independent projections. -/
theorem reducedGraphPart_eq_sub {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ zeroDiagEdgeSubmodule V) :
    reducedGraphPart V p = p - (cpiPartS V p : EuclideanSpace ℝ (V × V)) -
      (cpiPartA V p : EuclideanSpace ℝ (V × V)) := by
  ext ⟨i, j⟩
  have h := congrArg (fun x : EuclideanSpace ℝ (V × V) ↦ x (i, j))
    (zeroDiagEdge_four_way_decomposition hp)
  simp only [PiLp.add_apply, PiLp.sub_apply, reducedGraphPart_apply] at h ⊢; linarith

/-- The vertex sum `vertexSumS` of `symPartCLM V p` at vertex $j$ equals the average of the
outgoing and incoming off-diagonal vertex sums of $p$ at $j$. -/
theorem vertexSumS_symPartCLM (p : EuclideanSpace ℝ (V × V)) (j : V) :
    vertexSumS (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b)) j =
      (1 / 2 : ℝ) * (vertexSumS (fun a b ↦ p (a, b)) j +
        vertexSumS (fun a b ↦ p (b, a)) j) := by
  classical
  rw [vertexSumS_eq_sum_erase, vertexSumS_eq_sum_erase, vertexSumS_eq_sum_erase,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    simp only [symPartCLM_apply, (Finset.ne_of_mem_erase hk).symm, ↓reduceIte, symPartFun_apply]
/-- For $p \in \mathbb{G}^n$, the vertex sum of `symPartCLM V p` at $j$ is the average of the
full row sum $\sum_k p(j, k)$ and column sum $\sum_k p(k, j)$. -/
theorem vertexSumS_symPartCLM_of_mem_zeroDiag {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ zeroDiagEdgeSubmodule V) (j : V) :
    vertexSumS (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b)) j =
      (1 / 2 : ℝ) * ((∑ k : V, p (j, k)) + ∑ k : V, p (k, j)) := by
  rw [vertexSumS_symPartCLM, vertexSumS_eq_sum (w := fun a b ↦ p (a, b)) (hp j),
    vertexSumS_eq_sum (w := fun a b ↦ p (b, a)) (hp j)]
/-- The average Hamiltonian tour length $T(\mathcal{G}_S^n)$ of `symPartCLM V p` coincides with
`avgHamiltonianS` applied directly to $p$. -/
theorem avgHamiltonianS_symPartCLM (p : EuclideanSpace ℝ (V × V)) :
    avgHamiltonianS (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b)) =
      avgHamiltonianS (fun a b ↦ p (a, b)) := by
  classical
  have herase : ∀ (f : V → V → ℝ) (x : V),
      ∑ y ∈ Finset.univ.erase x, f x y = ∑ y : V, if y = x then 0 else f x y := fun f x ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun y ↦ if y = x then 0 else f x y)
      (Finset.mem_univ x)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun y hy ↦ by simp [Finset.ne_of_mem_erase hy]
  have hswap : ∑ j : V, vertexSumS (fun a b ↦ p (b, a)) j =
      ∑ j : V, vertexSumS (fun a b ↦ p (a, b)) j := by
    simp_rw [vertexSumS_eq_sum_erase]
    rw [Finset.sum_congr rfl fun j _ ↦ herase (fun a b ↦ p (b, a)) j,
      Finset.sum_congr rfl fun j _ ↦ herase (fun a b ↦ p (a, b)) j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [avgHamiltonianS_def, avgHamiltonianS_def]; congr 1
  simp_rw [vertexSumS_symPartCLM, ← Finset.mul_sum, Finset.sum_add_distrib, hswap]; ring
/-- For $p \in \mathbb{G}^n$, `avgHamiltonianS` of `symPartCLM V p` equals
$\frac{1}{|V| - 1} \sum_{i, j} p(i, j)$. -/
theorem avgHamiltonianS_symPartCLM_of_mem_zeroDiag {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ zeroDiagEdgeSubmodule V) :
    avgHamiltonianS (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b)) =
      (1 / ((Fintype.card V : ℝ) - 1)) * ∑ i : V, ∑ j : V, p (i, j) := by
  rw [avgHamiltonianS_symPartCLM, avgHamiltonianS_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ vertexSumS_eq_sum (w := fun a b ↦ p (a, b)) (hp i)
/-- Formula for `cpiVertexWeight` of `symPartCLM V p` in terms of the average of outgoing and
incoming vertex sums of $p$. -/
theorem cpiVertexWeight_symPartCLM (p : EuclideanSpace ℝ (V × V)) (j : V) :
    cpiVertexWeight (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b)) j =
      (1 / ((Fintype.card V : ℝ) - 2)) *
        ((1 / 2 : ℝ) * (vertexSumS (fun a b ↦ p (a, b)) j +
          vertexSumS (fun a b ↦ p (b, a)) j) -
          (1 / 2 : ℝ) * avgHamiltonianS (fun a b ↦ p (a, b))) := by
  rw [cpiVertexWeight_def, vertexSumS_symPartCLM, avgHamiltonianS_symPartCLM]

/-- Along any closed walk $c$ in `(⊤ : SimpleGraph V)`, the weighted length in
$p \in \mathbb{G}^n$ equals the sum of its lengths in `cpiPartS V p` and `reducedGraphPart V p`,
as `cpiPartA V p` vanishes on all closed walks. -/
theorem walkLength_closed_zeroDiag {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ zeroDiagEdgeSubmodule V) {u : V} (c : (⊤ : SimpleGraph V).Walk u u) :
    walkLength (fun a b ↦ p (a, b)) c =
      walkLength (fun a b ↦ (cpiPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) c +
        walkLength (fun a b ↦ reducedGraphPart V p (a, b)) c := by
  have hfn : (fun a b ↦ p (a, b)) =
      (fun a b ↦ (cpiPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) +
        (fun a b ↦ (cpiPartA V p : EuclideanSpace ℝ (V × V)) (a, b)) +
        (fun a b ↦ reducedGraphPart V p (a, b)) := by
    ext a b
    have h := congrArg (fun x : EuclideanSpace ℝ (V × V) ↦ x (a, b))
      (zeroDiagEdge_four_way_decomposition hp).symm
    simp only [Pi.add_apply, PiLp.add_apply, reducedGraphPart_apply] at h ⊢; linarith
  rw [hfn, walkLength_add, walkLength_add,
    walkLength_eq_of_mem_stronglyTransitive (cpiPartA V p).2 c,
    mem_skewEdgeSubmodule_diag_eq_zero (cpiPartA V p).2.1 u, add_zero]
/-- Along any simple cycle $c$ on $3 \le |V|$ vertices, the weighted length in
$p \in \mathbb{G}^n$ equals twice the sum of the symmetric vertex weights over `c.support` plus
the weighted length of $c$ in `reducedGraphPart V p`. -/
theorem walkLength_cycle_zeroDiag [DecidableEq V] (hn : 3 ≤ Fintype.card V)
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ zeroDiagEdgeSubmodule V)
    {u : V} (c : (⊤ : SimpleGraph V).Walk u u) (hc : c.IsCycle) :
    walkLength (fun a b ↦ p (a, b)) c =
      2 * (∑ v ∈ c.support.toFinset,
        cpiVertexWeight (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b)) v) +
      walkLength (fun a b ↦ reducedGraphPart V p (a, b)) c := by
  rw [walkLength_closed_zeroDiag hp c, ← cpiPartS_symPartCLM_eq_cpiPartS p]
  have hcpi : ∀ i j : V, i ≠ j →
      (cpiPartS V (symPartCLM V p) : EuclideanSpace ℝ (V × V)) (i, j) =
        cpiVertexWeight (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b)) i +
          cpiVertexWeight (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b)) j :=
    fun _ _ hij ↦ cpiPartS_apply_of_ne hn (symPartCLM V p).2 hij
  rw [walkLength_isCycle_add_weights hcpi c hc]
/-- Along any Hamiltonian cycle $c$ on $3 \le |V|$ vertices, the weighted length in
$p \in \mathbb{G}^n$ equals $T(\mathcal{G}_S^n)$ plus the weighted length of $c$ in
`reducedGraphPart V p`. -/
theorem walkLength_hamiltonian_zeroDiag_reduced [DecidableEq V] (hn : 3 ≤ Fintype.card V)
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ zeroDiagEdgeSubmodule V)
    {u : V} (c : (⊤ : SimpleGraph V).Walk u u) (hc : c.IsHamiltonianCycle) :
    walkLength (fun a b ↦ p (a, b)) c =
      avgHamiltonianS (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b)) +
        walkLength (fun a b ↦ reducedGraphPart V p (a, b)) c := by
  rw [walkLength_cycle_zeroDiag hn hp c hc.isCycle,
    Finset.eq_univ_iff_forall.mpr fun v ↦ List.mem_toFinset.mpr (hc.mem_support v),
    ← avgHamiltonianS_eq_two_mul_sum_cpiVertexWeight hn]
/-- Along any Hamiltonian cycle $c$ on $3 \le |V|$ vertices, the weighted length in
$p \in \mathbb{G}^n$ equals $T(\mathcal{G}_S^n)$ plus the sum of its symmetric and
skew-symmetric cyclic walk lengths. -/
theorem walkLength_hamiltonian_zeroDiag [DecidableEq V] (hn : 3 ≤ Fintype.card V)
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ zeroDiagEdgeSubmodule V)
    {u : V} (c : (⊤ : SimpleGraph V).Walk u u) (hc : c.IsHamiltonianCycle) :
    walkLength (fun a b ↦ p (a, b)) c =
      avgHamiltonianS (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b)) +
        walkLength (fun a b ↦ (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) c +
        walkLength (fun a b ↦ (cyclicPartA V p : EuclideanSpace ℝ (V × V)) (a, b)) c := by
  have hred : (fun a b ↦ reducedGraphPart V p (a, b)) =
      (fun a b ↦ (cyclicPartS V p : EuclideanSpace ℝ (V × V)) (a, b)) +
        (fun a b ↦ (cyclicPartA V p : EuclideanSpace ℝ (V × V)) (a, b)) := by ext a b; rfl
  rw [walkLength_hamiltonian_zeroDiag_reduced hn hp c hc, hred, walkLength_add, add_assoc]
/-- Decomposition of the weighted length of any non-nil walk $q$ from $j$ to $k$ in
$p \in \mathbb{G}^n$ ($3 \le |V|$) into endpoint and interior symmetric vertex weights, the
strongly transitive arc `(cpiPartA V p) (j, k)`, and the reduced cyclic walk length. -/
theorem walkLength_nonNil_zeroDiag [DecidableEq V] (hn : 3 ≤ Fintype.card V)
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ zeroDiagEdgeSubmodule V)
    {j k : V} (q : (⊤ : SimpleGraph V).Walk j k) (hq : ¬q.Nil) :
    let ω := cpiVertexWeight (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b))
    walkLength (fun a b ↦ p (a, b)) q =
      (ω j + ω k + 2 * ∑ i : V, (q.support.tail.dropLast.count i : ℝ) * ω i) +
        (cpiPartA V p : EuclideanSpace ℝ (V × V)) (j, k) +
        walkLength (fun a b ↦ reducedGraphPart V p (a, b)) q := by
  intro ω
  have hfn : (fun a b ↦ p (a, b)) =
      (fun a b ↦ (cpiPartS V (symPartCLM V p) : EuclideanSpace ℝ (V × V)) (a, b)) +
        (fun a b ↦ (cpiPartA V p : EuclideanSpace ℝ (V × V)) (a, b)) +
        (fun a b ↦ reducedGraphPart V p (a, b)) := by
    ext a b; rw [cpiPartS_symPartCLM_eq_cpiPartS p]
    have h := congrArg (fun x : EuclideanSpace ℝ (V × V) ↦ x (a, b))
      (zeroDiagEdge_four_way_decomposition hp).symm
    simp only [Pi.add_apply, PiLp.add_apply, reducedGraphPart_apply] at h ⊢; linarith
  have hcpi : ∀ a b : V, a ≠ b →
      (cpiPartS V (symPartCLM V p) : EuclideanSpace ℝ (V × V)) (a, b) = ω a + ω b :=
    fun _ _ hab ↦ cpiPartS_apply_of_ne hn (symPartCLM V p).2 hab
  rw [hfn, walkLength_add, walkLength_add, walkLength_add_weights_count hcpi q hq,
    walkLength_eq_of_mem_stronglyTransitive (cpiPartA V p).2 q]
/-- Transfer of the Hamiltonian-tour decomposition to an incomplete graph $G$: for any completion
$p \in \mathbb{G}^n$ agreeing with $w$ on all adjacent pairs of $G$, every $G$-Hamiltonian cycle
$c$ has `walkLength w c` equal to `avgHamiltonianS` of `symPartCLM V p` plus the reduced cyclic
length of `c.mapLe le_top`. -/
theorem walkLength_hamiltonian_incomplete_general [DecidableEq V] (hn : 3 ≤ Fintype.card V)
    {G : SimpleGraph V} {w : V → V → ℝ} {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ zeroDiagEdgeSubmodule V) (hcomp : ∀ i j : V, G.Adj i j → p (i, j) = w i j)
    {u : V} (c : G.Walk u u) (hc : c.IsHamiltonianCycle) :
    walkLength w c =
      avgHamiltonianS (fun a b ↦ (symPartCLM V p : EuclideanSpace ℝ (V × V)) (a, b)) +
        walkLength (fun a b ↦ reducedGraphPart V p (a, b)) (c.mapLe le_top) := by
  have hwalk_eq : ∀ {x y : V} (q : G.Walk x y),
      walkLength w q = walkLength (fun a b ↦ p (a, b)) q := fun q ↦ by
    induction q with
    | nil => rfl
    | @cons a b _ hadj q' ih => rw [walkLength_cons, walkLength_cons, hcomp a b hadj, ih]
  rw [hwalk_eq c, ← walkLength_mapLe (fun a b ↦ p (a, b)) le_top c]
  exact walkLength_hamiltonian_zeroDiag_reduced hn hp (c.mapLe le_top)
    (hc.map Function.bijective_id)

end WalkFormulas

/-! ### Joint Non-Vacuity and Worked Five-Vertex Example -/

section WorkedExample

/-- Edge-weight function of the five-vertex general asymmetric cost benchmark on `Fin 5`. -/
@[expose] def fig14Fun (i j : Fin 5) : ℝ :=
  match i.1, j.1 with
  | 0, 1 => 19 | 0, 2 => 26 | 0, 3 => 21 | 0, 4 => 12
  | 1, 0 => 15 | 1, 2 => 23 | 1, 3 => 14 | 1, 4 => 6
  | 2, 0 => 14 | 2, 1 => 19 | 2, 3 => 9
  | 3, 0 => 23 | 3, 1 => 32 | 3, 2 => 25 | 3, 4 => 19
  | 4, 0 => 22 | 4, 1 => 24 | 4, 2 => 24 | 4, 3 => 21
  | _, _ => 0
/-- Euclidean edge-space vector of the five-vertex general asymmetric cost graph `fig14Fun`. -/
@[expose] noncomputable def fig14Graph : EuclideanSpace ℝ (Fin 5 × Fin 5) := edgeVec fig14Fun
/-- Explicit Hamiltonian tour `0 → 1 → 3 → 2 → 4 → 0` minimizing total cost in `fig14Graph`. -/
@[expose] def fig14Tour : (⊤ : SimpleGraph (Fin 5)).Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : (0 : Fin 5) ≠ 1)
    (SimpleGraph.Walk.cons (by decide : (1 : Fin 5) ≠ 3)
      (SimpleGraph.Walk.cons (by decide : (3 : Fin 5) ≠ 2)
        (SimpleGraph.Walk.cons (by decide : (2 : Fin 5) ≠ 4)
          (SimpleGraph.Walk.cons (by decide : (4 : Fin 5) ≠ 0) .nil))))
private def fig14OutPot (i : Fin 5) : ℝ :=
  match i.1 with | 0 => 17 | 1 => 15 | 2 => 9 | 3 => 23 | _ => 22
private def fig14InPot (i : Fin 5) : ℝ :=
  match i.1 with | 0 => 0 | 1 => 2 | 2 => 2 | 3 => -1 | _ => -9
private lemma walkLength_le_of_offDiag_le {V : Type*} {w₁ w₂ : V → V → ℝ}
    (hle : ∀ i j : V, i ≠ j → w₁ i j ≤ w₂ i j) {x y : V}
    (p : (⊤ : SimpleGraph V).Walk x y) : walkLength w₁ p ≤ walkLength w₂ p := by
  induction p with
  | nil => simp
  | @cons a b _ hadj q ih => simp only [walkLength_cons]; linarith [hle a b hadj, ih]
private lemma sum_pot_le_walkLength_isHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} {α β : V → ℝ} (hle : ∀ i j : V, i ≠ j → α i + β j ≤ w i j)
    {u : V} (c : (⊤ : SimpleGraph V).Walk u u) (hc : c.IsHamiltonianCycle) :
    ∑ v : V, (α v + β v) ≤ walkLength w c := by
  let ω' : V → ℝ := fun v ↦ (1 / 2 : ℝ) * (α v + β v)
  let s : V → ℝ := fun v ↦ (1 / 2 : ℝ) * (α v - β v)
  have hdecomp : (fun i j ↦ α i + β j) =
      (fun i j ↦ ω' i + ω' j) + (fun i j ↦ s i - s j) := by
    ext i j; simp only [Pi.add_apply, ω', s]; ring
  have hlen : walkLength (fun i j ↦ α i + β j) c = ∑ v : V, (α v + β v) := by
    rw [hdecomp, walkLength_add, walkLength_isHamiltonianCycle_add_weights (fun _ _ _ ↦ rfl) c hc,
      walkLength_eq_of_isStronglyTransitive (fun _ _ ↦ by ring) (fun _ _ _ ↦ by ring) c,
      sub_self, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by simp only [ω']; ring
  exact hlen ▸ walkLength_le_of_offDiag_le hle c
private lemma fig14_pot_le (i j : Fin 5) (hij : i ≠ j) :
    fig14OutPot i + fig14InPot j ≤ fig14Graph (i, j) := by
  revert hij j i
  simp only [Fin.forall_fin_succ, Fin.isValue, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
    true_and, fig14Graph, edgeVec_apply]; norm_num [fig14Fun, fig14OutPot, fig14InPot]
private lemma ne_zero_of_coe_apply_ne_zero {K : Submodule ℝ (EuclideanSpace ℝ (Fin 5 × Fin 5))}
    {x : K} {i j : Fin 5} (h : (x : EuclideanSpace ℝ (Fin 5 × Fin 5)) (i, j) ≠ 0) : x ≠ 0 := by
  intro h0
  exact h (by simpa using congrArg (fun y : K ↦ (y : EuclideanSpace ℝ (Fin 5 × Fin 5)) (i, j)) h0)

/-- Complete four-way decomposition and global shortest Hamiltonian tour verification for
`fig14Graph`: membership in `zeroDiagEdgeSubmodule (Fin 5)`, nontriviality of all four orthogonal
projections, exact vertex potentials `(10, 10, 8, 12, 6)` and average Hamiltonian tour length
`92`, reduced tour length `-12` and full tour length `80` on `fig14Tour`, and global optimality of
`80` over all Hamiltonian cycles on `Fin 5`. -/
theorem fig14_decomposition_and_shortest_tour :
    let ω := cpiVertexWeight
      (fun a b ↦ (symPartCLM (Fin 5) fig14Graph : EuclideanSpace ℝ (Fin 5 × Fin 5)) (a, b))
    fig14Graph ∈ zeroDiagEdgeSubmodule (Fin 5) ∧
      cpiPartS (Fin 5) fig14Graph ≠ 0 ∧ cyclicPartS (Fin 5) fig14Graph ≠ 0 ∧
      cpiPartA (Fin 5) fig14Graph ≠ 0 ∧ cyclicPartA (Fin 5) fig14Graph ≠ 0 ∧
      (ω 0, ω 1, ω 2, ω 3, ω 4) = (10, 10, 8, 12, 6) ∧
      avgHamiltonianS (fun a b ↦
        (symPartCLM (Fin 5) fig14Graph : EuclideanSpace ℝ (Fin 5 × Fin 5)) (a, b)) = 92 ∧
      fig14Tour.IsHamiltonianCycle ∧
      walkLength (fun a b ↦ reducedGraphPart (Fin 5) fig14Graph (a, b)) fig14Tour = -12 ∧
      walkLength (fun a b ↦ fig14Graph (a, b)) fig14Tour = 80 ∧
      ∀ (u : Fin 5) (c : (⊤ : SimpleGraph (Fin 5)).Walk u u),
        c.IsHamiltonianCycle → 80 ≤ walkLength (fun a b ↦ fig14Graph (a, b)) c := by
  intro ω
  have hmem : fig14Graph ∈ zeroDiagEdgeSubmodule (Fin 5) := by
    rw [fig14Graph, edgeVec_mem_zeroDiagEdgeSubmodule_iff]
    simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
    norm_num [fig14Fun]
  have hn : 3 ≤ Fintype.card (Fin 5) := by simp
  have havg : avgHamiltonianS (fun a b ↦
      (symPartCLM (Fin 5) fig14Graph : EuclideanSpace ℝ (Fin 5 × Fin 5)) (a, b)) = 92 := by
    rw [avgHamiltonianS_symPartCLM_of_mem_zeroDiag hmem, Fintype.card_fin]
    simp only [Fin.sum_univ_five, fig14Graph, edgeVec_apply]; norm_num [fig14Fun]
  have hω_eval : ω 0 = 10 ∧ ω 1 = 10 ∧ ω 2 = 8 ∧ ω 3 = 12 ∧ ω 4 = 6 := by
    have hω_eq : ∀ j : Fin 5, ω j = (1 / 3 : ℝ) *
        ((1 / 2 : ℝ) * ((∑ k : Fin 5, fig14Graph (j, k)) + ∑ k : Fin 5, fig14Graph (k, j)) -
          46) := fun j ↦ by
      dsimp only [ω]
      rw [cpiVertexWeight_def, vertexSumS_symPartCLM_of_mem_zeroDiag hmem, havg, Fintype.card_fin]
      norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [hω_eq]; simp only [Fin.sum_univ_five, fig14Graph, edgeVec_apply]; norm_num [fig14Fun]
  have hcpiS01 :
      (cpiPartS (Fin 5) fig14Graph : EuclideanSpace ℝ (Fin 5 × Fin 5)) (0, 1) = 20 := by
    rw [← cpiPartS_symPartCLM_eq_cpiPartS,
      cpiPartS_apply_of_ne hn (symPartCLM (Fin 5) fig14Graph).2 (by decide)]
    change ω 0 + ω 1 = 20; linarith [hω_eval.1, hω_eval.2.1]
  have hcycS01 :
      (cyclicPartS (Fin 5) fig14Graph : EuclideanSpace ℝ (Fin 5 × Fin 5)) (0, 1) = -3 := by
    rw [← cyclicPartS_symPartCLM_eq_cyclicPartS,
      cyclicPartS_eq_sub (symPartCLM (Fin 5) fig14Graph).2, PiLp.sub_apply,
      cpiPartS_symPartCLM_eq_cpiPartS, hcpiS01, symPartCLM_apply_of_mem_zeroDiag hmem]
    norm_num [symPartFun_apply, fig14Graph, fig14Fun]
  have hborda : bordaScoreA (fun a b ↦
        (skewPartCLM (Fin 5) fig14Graph : EuclideanSpace ℝ (Fin 5 × Fin 5)) (a, b)) 0 = 2 / 5 ∧
      bordaScoreA (fun a b ↦
        (skewPartCLM (Fin 5) fig14Graph : EuclideanSpace ℝ (Fin 5 × Fin 5)) (a, b)) 1 =
        -18 / 5 := by
    refine ⟨?_, ?_⟩ <;>
      · rw [bordaScoreA_def, Fintype.card_fin]
        simp only [Fin.sum_univ_five, skewPartCLM_apply, skewPartFun_apply, fig14Graph,
          edgeVec_apply]; norm_num [fig14Fun]
  have hcpiA01 : (cpiPartA (Fin 5) fig14Graph : EuclideanSpace ℝ (Fin 5 × Fin 5)) (0, 1) = 4 := by
    rw [← cpiPartA_skewPartCLM_eq_cpiPartA,
      cpiPartA_apply (skewPartCLM (Fin 5) fig14Graph).2 0 1, hborda.1, hborda.2]; norm_num
  have hcycA01 :
      (cyclicPartA (Fin 5) fig14Graph : EuclideanSpace ℝ (Fin 5 × Fin 5)) (0, 1) = -2 := by
    rw [← cyclicPartA_skewPartCLM_eq_cyclicPartA,
      cyclicPartA_eq_sub (skewPartCLM (Fin 5) fig14Graph).2, PiLp.sub_apply,
      cpiPartA_skewPartCLM_eq_cpiPartA, hcpiA01, skewPartCLM_apply]
    norm_num [skewPartFun_apply, fig14Graph, fig14Fun]
  have hham : fig14Tour.IsHamiltonianCycle := by
    rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
    refine ⟨?_, by decide⟩
    rw [SimpleGraph.Walk.isCycle_def]; exact ⟨⟨by decide⟩, by simp [fig14Tour], by decide⟩
  have hlen_full : walkLength (fun a b ↦ fig14Graph (a, b)) fig14Tour = 80 := by
    simp only [fig14Tour, walkLength_cons, walkLength_nil, fig14Graph, edgeVec_apply]
    norm_num [fig14Fun]
  have hlen_red :
      walkLength (fun a b ↦ reducedGraphPart (Fin 5) fig14Graph (a, b)) fig14Tour = -12 := by
    linarith [walkLength_hamiltonian_zeroDiag_reduced hn hmem fig14Tour hham]
  refine ⟨hmem, ne_zero_of_coe_apply_ne_zero (by rw [hcpiS01]; norm_num),
    ne_zero_of_coe_apply_ne_zero (by rw [hcycS01]; norm_num),
    ne_zero_of_coe_apply_ne_zero (by rw [hcpiA01]; norm_num),
    ne_zero_of_coe_apply_ne_zero (by rw [hcycA01]; norm_num), ?_, havg, hham, hlen_red,
    hlen_full, fun u c hc ↦ ?_⟩
  · rw [hω_eval.1, hω_eval.2.1, hω_eval.2.2.1, hω_eval.2.2.2.1, hω_eval.2.2.2.2]
  · have hpot_sum : ∑ v : Fin 5, (fig14OutPot v + fig14InPot v) = 80 := by
      simp only [Fin.sum_univ_five]; norm_num [fig14OutPot, fig14InPot]
    exact hpot_sum ▸ sum_pot_le_walkLength_isHamiltonianCycle fig14_pot_le c hc

end WorkedExample

end Papers.arxiv_2204_11987
