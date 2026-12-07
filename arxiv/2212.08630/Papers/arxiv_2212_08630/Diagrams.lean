module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Brauer's Group
   Equivariant Neural Networks", arXiv:2212.08630 (v2), https://arxiv.org/abs/2212.08630.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import Papers.arxiv_2212_08630.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Brauer and Brauer–Grood Diagrams and Diagram Vector Spaces

This module formalizes $(k,l)$-Brauer diagrams, $(l+k)\backslash n$-diagrams (Brauer–Grood
diagrams), their counting formulas and concrete examples, the diagram vector spaces $B_k^l(n)$ and
$D_k^l(n)$, and the standard matrix-unit basis $\{E_{I,J}\}$ for linear maps between tensor-power
spaces from Section 6 of Edward Pearce-Crump, *"Brauer's Group Equivariant Neural Networks"*
(`arXiv:2212.08630v2`).

## Main declarations

* `Papers.arxiv_2212_08630.BrauerDiagramKL`: $(k,l)$-Brauer diagrams on `Fin l ⊕ Fin k`, with
  parity emptiness, `(0,0)` uniqueness, `(l + k - 1).doubleFactorial` counting, and the concrete
  $(6,4)$-Brauer diagram `exampleBrauer64`.
* `Papers.arxiv_2212_08630.BrauerGroodDiagram`: $(l+k)\backslash n$-diagrams with `n` unmatched
  free vertices and a perfect matching on the complement, ordered free-vertex enumeration
  `freeOrderEmb`, emptiness and counting theorems (`card_brauerGroodDiagram`), and the concrete
  $(4+6)\backslash 6$-diagram `exampleGrood64_6`.
* `Papers.arxiv_2212_08630.BrauerSpace`, `Papers.arxiv_2212_08630.BrauerGroodSpace`:
  the diagram vector spaces $B_k^l(n)$ and $D_k^l(n)$, their diagram bases, dimension formulas,
  `(0,0)` scalar identifications, and the canonical inclusion `brauerToBrauerGrood` (an
  isomorphism `brauerSpaceEquivBrauerGroodSpace` when $l + k < n$ or $n \not\equiv l + k \pmod 2$).
* `Papers.arxiv_2212_08630.matrixUnit`, `Papers.arxiv_2212_08630.matrixUnitBasis`,
  `Papers.arxiv_2212_08630.tensorStdBasis`, `Papers.arxiv_2212_08630.toTensorMatrix`:
  standard matrix units $E_{I,J}$ and tensor-hom matrix representations uniformly covering
  $k = 0$, $l = 0$, and $k, l \ge 1$.

## Source correspondence

* Section 6 (Definitions 6.1–6.5, Eqs. (19)–(21), Figure 1) of `arXiv:2212.08630v2`:
  `BrauerDiagramKL`, `card_brauerDiagramKL_of_even`, `exampleBrauer64`, `BrauerGroodDiagram`,
  `card_brauerGroodDiagram`, `exampleGrood64_6`, `BrauerSpace`, `BrauerGroodSpace`,
  `brauerSpaceEquivBrauerGroodSpace`, `matrixUnit`, `tensorStdBasis`, `toTensorMatrix`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

/-! ### Section 6 (Part 1): $(k,l)$-Brauer Diagrams and $(l+k)\backslash n$-Diagrams -/

/-- A `$(k,l)$-Brauer diagram` is a perfect matching on `Fin l ⊕ Fin k`, where `Sum.inl : Fin l → _`
indexes the `l` top-row vertices left-to-right (`1, …, l`) and `Sum.inr : Fin k → _` indexes the
`k` bottom-row vertices left-to-right (`l + 1, …, l + k`). -/
abbrev BrauerDiagramKL (k l : ℕ) : Type :=
  TauCeti.PerfectMatching (Fin l ⊕ Fin k)

/-- If `l + k` is odd, no `$(k,l)$-Brauer diagrams` exist. -/
theorem isEmpty_brauerDiagramKL_of_odd {k l : ℕ} (h : Odd (l + k)) :
    IsEmpty (BrauerDiagramKL k l) := by
  refine TauCeti.isEmpty_perfectMatching_of_not_even ?_
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact Nat.not_even_iff_odd.mpr h

theorem card_brauerDiagramKL_of_odd {k l : ℕ} (h : Odd (l + k)) :
    Fintype.card (BrauerDiagramKL k l) = 0 :=
  @Fintype.card_eq_zero _ _ (isEmpty_brauerDiagramKL_of_odd h)

/-- There is a unique `$(0,0)$-Brauer diagram` (the empty matching). -/
instance instUniqueBrauerDiagramKLZeroZero : Unique (BrauerDiagramKL 0 0) where
  default :=
    TauCeti.PerfectMatching.mk (1 : Equiv.Perm (Fin 0 ⊕ Fin 0))
      (fun x ↦ x.elim Fin.elim0 Fin.elim0)
      (fun x ↦ x.elim Fin.elim0 Fin.elim0)
  uniq _ := Subtype.ext (Equiv.ext fun x ↦ x.elim Fin.elim0 Fin.elim0)

theorem card_brauerDiagramKL_zero_zero : Fintype.card (BrauerDiagramKL 0 0) = 1 :=
  Fintype.card_unique

/-- If `l + k` is even, the number of `$(k,l)$-Brauer diagrams` is `(l + k - 1).doubleFactorial`. -/
theorem card_brauerDiagramKL_of_even {k l : ℕ} (h : Even (l + k)) :
    Fintype.card (BrauerDiagramKL k l) = (l + k - 1).doubleFactorial := by
  obtain ⟨m, hm⟩ := h
  have hcard : Fintype.card (Fin l ⊕ Fin k) = 2 * m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  rw [show l + k = 2 * m by omega]
  exact TauCeti.card_perfectMatching (Fin l ⊕ Fin k) hcard

private def exampleBrauer64Fun : Fin 4 ⊕ Fin 6 → Fin 4 ⊕ Fin 6
  | Sum.inl 0 => Sum.inr 0
  | Sum.inl 1 => Sum.inr 3
  | Sum.inl 2 => Sum.inl 3
  | Sum.inl 3 => Sum.inl 2
  | Sum.inr 0 => Sum.inl 0
  | Sum.inr 1 => Sum.inr 2
  | Sum.inr 2 => Sum.inr 1
  | Sum.inr 3 => Sum.inl 1
  | Sum.inr 4 => Sum.inr 5
  | Sum.inr 5 => Sum.inr 4

/-- Concrete `$(6,4)$-Brauer diagram` `β = {1,5 | 2,8 | 3,4 | 6,7 | 9,10}` pairing vertices
`{1,5}`, `{2,8}`, `{3,4}`, `{6,7}`, and `{9,10}` in `Fin 4 ⊕ Fin 6`. -/
def exampleBrauer64 : BrauerDiagramKL 6 4 :=
  TauCeti.PerfectMatching.ofInvolutive (f := exampleBrauer64Fun)
    (fun x ↦ by revert x; decide) (by decide)

/-- An `$(l+k)\backslash n$-diagram` (Brauer–Grood diagram) on `l` top vertices and `k` bottom
vertices consists of a set of `n` unmatched (`free`) vertices in `Fin l ⊕ Fin k` together with a
perfect matching on the remaining `l + k - n` vertices. -/
structure BrauerGroodDiagram (k l n : ℕ) where
  /-- The `n` unmatched free vertices in `Fin l ⊕ Fin k`. -/
  freeVertices : Finset (Fin l ⊕ Fin k)
  /-- Exact cardinality `freeVertices.card = n`. -/
  card_freeVertices : freeVertices.card = n
  /-- Perfect matching on the complement `{ v : Fin l ⊕ Fin k // v ∉ freeVertices }`. -/
  matching : TauCeti.PerfectMatching { v : Fin l ⊕ Fin k // v ∉ freeVertices }

namespace BrauerGroodDiagram

@[ext (iff := false)]
theorem ext {k l n : ℕ} {d₁ d₂ : BrauerGroodDiagram k l n}
    (hfree : d₁.freeVertices = d₂.freeVertices)
    (hmatch : ∀ (v : Fin l ⊕ Fin k) (hv : v ∉ d₁.freeVertices),
      (d₁.matching.val ⟨v, hv⟩ : Fin l ⊕ Fin k) =
        (d₂.matching.val ⟨v, hfree ▸ hv⟩ : Fin l ⊕ Fin k)) :
    d₁ = d₂ := by
  cases d₁ with | mk f₁ hf₁ m₁ =>
  cases d₂ with | mk f₂ hf₂ m₂ =>
  simp only at hfree hmatch
  subst hfree
  congr 1
  apply Subtype.ext
  ext ⟨v, hv⟩
  exact hmatch v hv

/-- Equivalence of `BrauerGroodDiagram k l n` with the Sigma type over `n`-element subsets of
`Fin l ⊕ Fin k` and perfect matchings on their complements. -/
def sigmaEquiv (k l n : ℕ) :
    BrauerGroodDiagram k l n ≃
      Σ s : { s : Finset (Fin l ⊕ Fin k) // s.card = n },
        TauCeti.PerfectMatching { v : Fin l ⊕ Fin k // v ∉ s.val } where
  toFun d := ⟨⟨d.freeVertices, d.card_freeVertices⟩, d.matching⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv d := by cases d; rfl
  right_inv p := by rcases p with ⟨⟨s, hs⟩, m⟩; rfl

instance instDecidableEq (k l n : ℕ) : DecidableEq (BrauerGroodDiagram k l n) :=
  Equiv.decidableEq (sigmaEquiv k l n)

instance instFintype (k l n : ℕ) : Fintype (BrauerGroodDiagram k l n) :=
  Fintype.ofEquiv _ (sigmaEquiv k l n).symm

/-- Free vertices of `d` lying in the top row `Fin l`. -/
def topFreeFinset {k l n : ℕ} (d : BrauerGroodDiagram k l n) : Finset (Fin l) :=
  Finset.univ.filter fun i ↦ Sum.inl i ∈ d.freeVertices

theorem topFreeFinset_def {k l n : ℕ} (d : BrauerGroodDiagram k l n) :
    d.topFreeFinset = Finset.univ.filter fun i ↦ Sum.inl i ∈ d.freeVertices := by
  rfl

@[simp]
theorem mem_topFreeFinset {k l n : ℕ} (d : BrauerGroodDiagram k l n) {i : Fin l} :
    i ∈ d.topFreeFinset ↔ Sum.inl i ∈ d.freeVertices := by
  simp [topFreeFinset]

/-- Free vertices of `d` lying in the bottom row `Fin k`. -/
def botFreeFinset {k l n : ℕ} (d : BrauerGroodDiagram k l n) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ Sum.inr j ∈ d.freeVertices

theorem botFreeFinset_def {k l n : ℕ} (d : BrauerGroodDiagram k l n) :
    d.botFreeFinset = Finset.univ.filter fun j ↦ Sum.inr j ∈ d.freeVertices := by
  rfl

@[simp]
theorem mem_botFreeFinset {k l n : ℕ} (d : BrauerGroodDiagram k l n) {j : Fin k} :
    j ∈ d.botFreeFinset ↔ Sum.inr j ∈ d.freeVertices := by
  simp [botFreeFinset]

/-- The counts of top-row and bottom-row free vertices sum to `n`. -/
theorem card_topFreeFinset_add_card_botFreeFinset {k l n : ℕ} (d : BrauerGroodDiagram k l n) :
    d.topFreeFinset.card + d.botFreeFinset.card = n := by
  have hunion :
      d.freeVertices =
        d.topFreeFinset.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          d.botFreeFinset.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (i | j) <;> simp
  have hdisj :
      Disjoint (d.topFreeFinset.map ⟨Sum.inl, Sum.inl_injective⟩)
        (d.botFreeFinset.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    rintro (i | j) hi hj <;> simp at hi hj
  calc
    d.topFreeFinset.card + d.botFreeFinset.card
      = d.freeVertices.card := by
          rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    _ = n := d.card_freeVertices

/-- Strictly increasing enumeration `Fin n ↪o Fin (l + k)` of the `n` free vertices of `d` in the
canonical left-to-right vertex order `1, …, l, l + 1, …, l + k` via `finSumFinEquiv`. -/
def freeOrderEmb {k l n : ℕ} (d : BrauerGroodDiagram k l n) : Fin n ↪o Fin (l + k) :=
  (d.freeVertices.map finSumFinEquiv.toEmbedding).orderEmbOfFin (by simp [d.card_freeVertices])

theorem freeOrderEmb_def {k l n : ℕ} (d : BrauerGroodDiagram k l n) :
    d.freeOrderEmb =
      (d.freeVertices.map finSumFinEquiv.toEmbedding).orderEmbOfFin
        (by simp [d.card_freeVertices]) := by
  rfl

@[simp]
theorem symm_freeOrderEmb_mem {k l n : ℕ} (d : BrauerGroodDiagram k l n) (r : Fin n) :
    finSumFinEquiv.symm (d.freeOrderEmb r) ∈ d.freeVertices := by
  have hmem := Finset.orderEmbOfFin_mem (d.freeVertices.map finSumFinEquiv.toEmbedding)
    (by simp [d.card_freeVertices]) r
  rcases Finset.mem_map.mp hmem with ⟨v, hv, hveq⟩
  change v ∈ d.freeVertices at hv
  have hsymm : finSumFinEquiv.symm (d.freeOrderEmb r) = v := by
    rw [← freeOrderEmb_def] at hveq
    rw [← hveq]
    exact finSumFinEquiv.symm_apply_apply v
  exact hsymm ▸ hv

end BrauerGroodDiagram

/-- If `l + k < n`, no `$(l+k)\backslash n$-diagrams` exist. -/
theorem isEmpty_brauerGroodDiagram_of_lt {k l n : ℕ} (h : l + k < n) :
    IsEmpty (BrauerGroodDiagram k l n) := by
  refine ⟨fun d ↦ ?_⟩
  have hle : d.freeVertices.card ≤ l + k := by
    simpa [Fintype.card_sum, Fintype.card_fin] using d.freeVertices.card_le_univ
  have hcard := d.card_freeVertices
  omega

/-- If `n` and `l + k` have opposite parity, no `$(l+k)\backslash n$-diagrams` exist. -/
theorem isEmpty_brauerGroodDiagram_of_parity {k l n : ℕ} (h : ¬ (Even n ↔ Even (l + k))) :
    IsEmpty (BrauerGroodDiagram k l n) := by
  refine ⟨fun d ↦ ?_⟩
  have hle : n ≤ l + k := by
    have := d.freeVertices.card_le_univ
    simpa [d.card_freeVertices, Fintype.card_sum, Fintype.card_fin] using this
  have heven : Even (Fintype.card { v : Fin l ⊕ Fin k // v ∉ d.freeVertices }) :=
    TauCeti.even_card_of_nonempty_perfectMatching _ ⟨d.matching⟩
  have hcard : Fintype.card { v : Fin l ⊕ Fin k // v ∉ d.freeVertices } = l + k - n := by
    rw [Fintype.card_subtype_compl, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, d.card_freeVertices]
  rw [hcard] at heven
  exact h (Nat.even_sub hle |>.mp heven |>.symm)

theorem card_brauerGroodDiagram_of_lt {k l n : ℕ} (h : l + k < n) :
    Fintype.card (BrauerGroodDiagram k l n) = 0 :=
  @Fintype.card_eq_zero _ _ (isEmpty_brauerGroodDiagram_of_lt h)

theorem card_brauerGroodDiagram_of_parity {k l n : ℕ} (h : ¬ (Even n ↔ Even (l + k))) :
    Fintype.card (BrauerGroodDiagram k l n) = 0 :=
  @Fintype.card_eq_zero _ _ (isEmpty_brauerGroodDiagram_of_parity h)

/-- Exact count of `$(l+k)\backslash n$-diagrams` when `n ≤ l + k` and `n ≡ l + k (mod 2)`:
`Fintype.card (BrauerGroodDiagram k l n) = (l + k).choose n * (l + k - n - 1).doubleFactorial`. -/
theorem card_brauerGroodDiagram {k l n : ℕ} (hle : n ≤ l + k) (hpar : Even n ↔ Even (l + k)) :
    Fintype.card (BrauerGroodDiagram k l n) =
      (l + k).choose n * (l + k - n - 1).doubleFactorial := by
  rw [Fintype.card_congr (BrauerGroodDiagram.sigmaEquiv k l n), Fintype.card_sigma]
  have heven : Even (l + k - n) := (Nat.even_sub hle).mpr hpar.symm
  obtain ⟨m, hm⟩ := heven
  have hfiber : ∀ s : { s : Finset (Fin l ⊕ Fin k) // s.card = n },
      Fintype.card (TauCeti.PerfectMatching { v : Fin l ⊕ Fin k // v ∉ s.val }) =
        (l + k - n - 1).doubleFactorial := by
    intro s
    have hcard : Fintype.card { v : Fin l ⊕ Fin k // v ∉ s.val } = 2 * m := by
      rw [Fintype.card_subtype_compl, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_coe, s.2]
      omega
    rw [show l + k - n = 2 * m by omega]
    exact TauCeti.card_perfectMatching _ hcard
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  have heq : { s : Finset (Fin l ⊕ Fin k) // s.card = n } ≃
      { s : Finset (Fin l ⊕ Fin k) //
        s ∈ (Finset.univ : Finset (Fin l ⊕ Fin k)).powersetCard n } :=
    Equiv.subtypeEquivRight fun s ↦ by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

private def exampleGrood64Free : Finset (Fin 4 ⊕ Fin 6) :=
  {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inr 0, Sum.inr 2, Sum.inr 5}

private def exampleGrood64Fun :
    { v : Fin 4 ⊕ Fin 6 // v ∉ exampleGrood64Free } →
      { v : Fin 4 ⊕ Fin 6 // v ∉ exampleGrood64Free } :=
  fun v ↦
    if v.1 = Sum.inl 1 then ⟨Sum.inr 1, by decide⟩
    else if v.1 = Sum.inr 1 then ⟨Sum.inl 1, by decide⟩
    else if v.1 = Sum.inr 3 then ⟨Sum.inr 4, by decide⟩
    else ⟨Sum.inr 3, by decide⟩

/-- Concrete `$(4+6)\backslash 6$-diagram` `α = {2,6 | 8,9}` with free vertices
`{1,3,4,5,7,10}` and paired blocks `{2,6}` and `{8,9}` in `Fin 4 ⊕ Fin 6`. -/
def exampleGrood64_6 : BrauerGroodDiagram 6 4 6 where
  freeVertices := exampleGrood64Free
  card_freeVertices := by decide
  matching :=
    TauCeti.PerfectMatching.ofInvolutive (f := exampleGrood64Fun)
      (fun x ↦ by revert x; decide) (by decide)

/-! ### Section 6 (Part 2): Diagram Vector Spaces $B_k^l(n)$, $D_k^l(n)$, and Matrix Units -/

/-- The `Brauer vector space` `B_k^l(n)`: formal `ℝ`-linear combinations of `$(k,l)$-Brauer
diagrams` (one-dimensional `≃ₗ[ℝ] ℝ` when `k = l = 0`). -/
@[expose]
def BrauerSpace (k l _n : ℕ) : Type :=
  BrauerDiagramKL k l → ℝ

@[ext]
theorem BrauerSpace.ext {k l n : ℕ} {x y : BrauerSpace k l n}
    (h : ∀ d : BrauerDiagramKL k l, x d = y d) : x = y :=
  funext h

instance instAddCommGroupBrauerSpace (k l n : ℕ) : AddCommGroup (BrauerSpace k l n) :=
  inferInstanceAs (AddCommGroup (BrauerDiagramKL k l → ℝ))

instance instModuleBrauerSpace (k l n : ℕ) : Module ℝ (BrauerSpace k l n) :=
  inferInstanceAs (Module ℝ (BrauerDiagramKL k l → ℝ))

instance instFiniteDimensionalBrauerSpace (k l n : ℕ) : FiniteDimensional ℝ (BrauerSpace k l n) :=
  inferInstanceAs (FiniteDimensional ℝ (BrauerDiagramKL k l → ℝ))

/-- Coordinate linear equivalence `BrauerSpace k l n ≃ₗ[ℝ] (BrauerDiagramKL k l → ℝ)`. -/
def brauerSpaceEquivFun (k l n : ℕ) : BrauerSpace k l n ≃ₗ[ℝ] (BrauerDiagramKL k l → ℝ) :=
  LinearEquiv.refl ℝ (BrauerDiagramKL k l → ℝ)

@[simp]
theorem brauerSpaceEquivFun_apply (k l n : ℕ) (x : BrauerSpace k l n) (d : BrauerDiagramKL k l) :
    brauerSpaceEquivFun k l n x d = x d := by
  rfl

@[simp]
theorem brauerSpaceEquivFun_symm_apply (k l n : ℕ) (f : BrauerDiagramKL k l → ℝ)
    (d : BrauerDiagramKL k l) :
    (brauerSpaceEquivFun k l n).symm f d = f d := by
  rfl

/-- Standard diagram basis of `BrauerSpace k l n` indexed by `BrauerDiagramKL k l`. -/
noncomputable def brauerDiagramBasis (k l n : ℕ) :
    Module.Basis (BrauerDiagramKL k l) ℝ (BrauerSpace k l n) :=
  Pi.basisFun ℝ (BrauerDiagramKL k l)

theorem brauerDiagramBasis_def (k l n : ℕ) :
    brauerDiagramBasis k l n = Pi.basisFun ℝ (BrauerDiagramKL k l) := by
  rfl

@[simp]
theorem brauerDiagramBasis_apply (k l n : ℕ) (d d' : BrauerDiagramKL k l) :
    brauerDiagramBasis k l n d d' = if d' = d then 1 else 0 := by
  change (Pi.basisFun ℝ (BrauerDiagramKL k l) d : BrauerDiagramKL k l → ℝ) d' = _
  simp [Pi.single_apply]

@[simp]
theorem brauerDiagramBasis_repr_apply (k l n : ℕ) (x : BrauerSpace k l n)
    (d : BrauerDiagramKL k l) :
    (brauerDiagramBasis k l n).repr x d = x d := by
  exact Pi.basisFun_repr (R := ℝ) (η := BrauerDiagramKL k l) (x : BrauerDiagramKL k l → ℝ) d

/-- Canonical `ℝ`-linear isomorphism `B_0^0(n) ≃ₗ[ℝ] ℝ`. -/
def brauerSpaceZeroEquiv (n : ℕ) : BrauerSpace 0 0 n ≃ₗ[ℝ] ℝ :=
  LinearEquiv.funUnique (BrauerDiagramKL 0 0) ℝ ℝ

@[simp]
theorem brauerSpaceZeroEquiv_apply (n : ℕ) (x : BrauerSpace 0 0 n) :
    brauerSpaceZeroEquiv n x = x default := by rfl

theorem brauerSpaceZeroEquiv_basis (n : ℕ) :
    brauerSpaceZeroEquiv n (brauerDiagramBasis 0 0 n default) = 1 := by
  simp

theorem finrank_brauerSpace (k l n : ℕ) :
    Module.finrank ℝ (BrauerSpace k l n) = Fintype.card (BrauerDiagramKL k l) :=
  Module.finrank_eq_card_basis (brauerDiagramBasis k l n)

theorem finrank_brauerSpace_of_even {k l : ℕ} (n : ℕ) (h : Even (l + k)) :
    Module.finrank ℝ (BrauerSpace k l n) = (l + k - 1).doubleFactorial := by
  rw [finrank_brauerSpace, card_brauerDiagramKL_of_even h]

theorem finrank_brauerSpace_of_odd {k l : ℕ} (n : ℕ) (h : Odd (l + k)) :
    Module.finrank ℝ (BrauerSpace k l n) = 0 := by
  rw [finrank_brauerSpace, card_brauerDiagramKL_of_odd h]

/-- The `Brauer–Grood vector space` `D_k^l(n)`: formal `ℝ`-linear combinations of
`$(k,l)$-Brauer diagrams` and `$(l+k)\backslash n$-diagrams` (one-dimensional `≃ₗ[ℝ] ℝ` when
`k = l = 0` and `1 ≤ n`). -/
@[expose]
def BrauerGroodSpace (k l n : ℕ) : Type :=
  (BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) → ℝ

@[ext]
theorem BrauerGroodSpace.ext {k l n : ℕ} {x y : BrauerGroodSpace k l n}
    (h : ∀ d : BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n, x d = y d) : x = y :=
  funext h

instance instAddCommGroupBrauerGroodSpace (k l n : ℕ) : AddCommGroup (BrauerGroodSpace k l n) :=
  inferInstanceAs (AddCommGroup ((BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) → ℝ))

instance instModuleBrauerGroodSpace (k l n : ℕ) : Module ℝ (BrauerGroodSpace k l n) :=
  inferInstanceAs (Module ℝ ((BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) → ℝ))

instance instFiniteDimensionalBrauerGroodSpace (k l n : ℕ) :
    FiniteDimensional ℝ (BrauerGroodSpace k l n) :=
  inferInstanceAs (FiniteDimensional ℝ ((BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) → ℝ))

/-- Coordinate linear equivalence on `BrauerGroodSpace k l n`. -/
def brauerGroodSpaceEquivFun (k l n : ℕ) :
    BrauerGroodSpace k l n ≃ₗ[ℝ] ((BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) → ℝ) :=
  LinearEquiv.refl ℝ ((BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) → ℝ)

@[simp]
theorem brauerGroodSpaceEquivFun_apply (k l n : ℕ) (x : BrauerGroodSpace k l n)
    (d : BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) :
    brauerGroodSpaceEquivFun k l n x d = x d := by rfl

@[simp]
theorem brauerGroodSpaceEquivFun_symm_apply (k l n : ℕ)
    (f : (BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) → ℝ)
    (d : BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) :
    (brauerGroodSpaceEquivFun k l n).symm f d = f d := by rfl

/-- Standard diagram basis of `BrauerGroodSpace k l n` indexed by
`BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n`. -/
noncomputable def brauerGroodDiagramBasis (k l n : ℕ) :
    Module.Basis (BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) ℝ (BrauerGroodSpace k l n) :=
  Pi.basisFun ℝ (BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n)

theorem brauerGroodDiagramBasis_def (k l n : ℕ) :
    brauerGroodDiagramBasis k l n =
      Pi.basisFun ℝ (BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) := by rfl

@[simp]
theorem brauerGroodDiagramBasis_apply (k l n : ℕ)
    (d d' : BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) :
    brauerGroodDiagramBasis k l n d d' = if d' = d then 1 else 0 := by
  change (Pi.basisFun ℝ (BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) d :
    BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n → ℝ) d' = _
  simp [Pi.single_apply]

@[simp]
theorem brauerGroodDiagramBasis_repr_apply (k l n : ℕ) (x : BrauerGroodSpace k l n)
    (d : BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) :
    (brauerGroodDiagramBasis k l n).repr x d = x d := by
  exact Pi.basisFun_repr (R := ℝ) (η := BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n)
    (x : BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n → ℝ) d

/-- Canonical `ℝ`-linear isomorphism `D_0^0(n) ≃ₗ[ℝ] ℝ` for `1 ≤ n`. -/
def brauerGroodSpaceZeroEquiv {n : ℕ} (hn : 1 ≤ n) : BrauerGroodSpace 0 0 n ≃ₗ[ℝ] ℝ where
  toFun x := x (Sum.inl default)
  invFun c :=
    Sum.elim (fun _ ↦ c) (fun d ↦ (isEmpty_brauerGroodDiagram_of_lt (by omega)).elim d)
  left_inv x := by
    have : IsEmpty (BrauerGroodDiagram 0 0 n) := isEmpty_brauerGroodDiagram_of_lt (by omega)
    ext (d | d)
    · simp [Unique.eq_default d]
    · exact IsEmpty.elim ‹_› d
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem brauerGroodSpaceZeroEquiv_apply {n : ℕ} (hn : 1 ≤ n) (x : BrauerGroodSpace 0 0 n) :
    brauerGroodSpaceZeroEquiv hn x = x (Sum.inl default) := by
  rfl

theorem finrank_brauerGroodSpace (k l n : ℕ) :
    Module.finrank ℝ (BrauerGroodSpace k l n) =
      Fintype.card (BrauerDiagramKL k l) + Fintype.card (BrauerGroodDiagram k l n) := by
  rw [Module.finrank_eq_card_basis (brauerGroodDiagramBasis k l n), Fintype.card_sum]

/-- Canonical `ℝ`-linear inclusion `B_k^l(n) →ₗ[ℝ] D_k^l(n)` extending by `0` on
`$(l+k)\backslash n$-diagrams`. -/
def brauerToBrauerGrood (k l n : ℕ) : BrauerSpace k l n →ₗ[ℝ] BrauerGroodSpace k l n where
  toFun f := Sum.elim f 0
  map_add' f g := by
    ext (d | d)
    · rfl
    · exact (add_zero 0).symm
  map_smul' c f := by
    ext (d | d)
    · rfl
    · exact (mul_zero c).symm

@[simp]
theorem brauerToBrauerGrood_apply_inl (k l n : ℕ) (x : BrauerSpace k l n)
    (d : BrauerDiagramKL k l) :
    brauerToBrauerGrood k l n x (Sum.inl d) = x d := by
  rfl

@[simp]
theorem brauerToBrauerGrood_apply_inr (k l n : ℕ) (x : BrauerSpace k l n)
    (d : BrauerGroodDiagram k l n) :
    brauerToBrauerGrood k l n x (Sum.inr d) = 0 := by
  rfl

@[simp]
theorem brauerToBrauerGrood_basis (k l n : ℕ) (d : BrauerDiagramKL k l) :
    brauerToBrauerGrood k l n (brauerDiagramBasis k l n d) =
      brauerGroodDiagramBasis k l n (Sum.inl d) := by
  ext (d' | d') <;> simp

theorem brauerToBrauerGrood_injective (k l n : ℕ) :
    Function.Injective (brauerToBrauerGrood k l n) := by
  intro f g hfg
  ext d
  simpa using congr_fun hfg (Sum.inl d)

/-- Whenever `l + k < n` or `n` and `l + k` have opposite parity, no `$(l+k)\backslash n$-diagrams`
exist and `brauerToBrauerGrood k l n : B_k^l(n) →ₗ[ℝ] D_k^l(n)` is bijective
(`D_k^l(n) = B_k^l(n)`). -/
theorem brauerToBrauerGrood_bijective {k l n : ℕ}
    (h : l + k < n ∨ ¬ (Even n ↔ Even (l + k))) :
    Function.Bijective (brauerToBrauerGrood k l n) := by
  have : IsEmpty (BrauerGroodDiagram k l n) :=
    h.elim isEmpty_brauerGroodDiagram_of_lt isEmpty_brauerGroodDiagram_of_parity
  refine ⟨brauerToBrauerGrood_injective k l n, fun g ↦ ⟨fun d ↦ g (Sum.inl d), ?_⟩⟩
  ext (d | d)
  · rfl
  · exact IsEmpty.elim ‹_› d

/-- Linear isomorphism `B_k^l(n) ≃ₗ[ℝ] D_k^l(n)` when `l + k < n` or `n ≢ l + k (mod 2)`. -/
noncomputable def brauerSpaceEquivBrauerGroodSpace {k l n : ℕ}
    (h : l + k < n ∨ ¬ (Even n ↔ Even (l + k))) :
    BrauerSpace k l n ≃ₗ[ℝ] BrauerGroodSpace k l n :=
  LinearEquiv.ofBijective (brauerToBrauerGrood k l n) (brauerToBrauerGrood_bijective h)

@[simp]
theorem brauerSpaceEquivBrauerGroodSpace_apply {k l n : ℕ}
    (h : l + k < n ∨ ¬ (Even n ↔ Even (l + k))) (x : BrauerSpace k l n) :
    brauerSpaceEquivBrauerGroodSpace h x = brauerToBrauerGrood k l n x := by
  rfl

/-- Standard matrix unit `E_{I,J} : Matrix α β ℝ` with `1` in position `(I, J)` and `0`
elsewhere. -/
def matrixUnit {α β : Type*} [DecidableEq α] [DecidableEq β] (I : α) (J : β) : Matrix α β ℝ :=
  Matrix.single I J 1

theorem matrixUnit_def {α β : Type*} [DecidableEq α] [DecidableEq β] (I : α) (J : β) :
    matrixUnit I J = Matrix.single I J 1 := by
  rfl

@[simp]
theorem matrixUnit_apply {α β : Type*} [DecidableEq α] [DecidableEq β] (I I' : α) (J J' : β) :
    matrixUnit I J I' J' = if I = I' ∧ J = J' then 1 else 0 := by
  rw [matrixUnit_def, Matrix.single_apply]

/-- Standard basis `{E_{I,J}}` of `Matrix α β ℝ`. -/
noncomputable def matrixUnitBasis (α β : Type*) [Fintype α] [Fintype β] :
    Module.Basis (α × β) ℝ (Matrix α β ℝ) :=
  Matrix.stdBasis ℝ α β

theorem matrixUnitBasis_def (α β : Type*) [Fintype α] [Fintype β] :
    matrixUnitBasis α β = Matrix.stdBasis ℝ α β := by
  rfl

@[simp]
theorem matrixUnitBasis_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p : α × β) :
    matrixUnitBasis α β p = matrixUnit p.1 p.2 := by
  rw [matrixUnitBasis_def, matrixUnit_def, Matrix.stdBasis_eq_single]

/-- Product basis of `⨂[ℝ]^k (ι → ℝ)` induced by the coordinate basis `Pi.basisFun ℝ ι`,
unifying `ι = Fin n` (`TauCeti.tensorPowerBasis`) and `ι = Fin m ⊕ Fin m`
(`symplecticTensorBasis`). -/
noncomputable def tensorStdBasis (ι : Type*) [Fintype ι] (k : ℕ) :
    Module.Basis (Fin k → ι) ℝ (⨂[ℝ]^k (ι → ℝ)) :=
  Basis.piTensorProduct (fun _ : Fin k ↦ Pi.basisFun ℝ ι)

theorem tensorStdBasis_def (ι : Type*) [Fintype ι] (k : ℕ) :
    tensorStdBasis ι k = Basis.piTensorProduct (fun _ : Fin k ↦ Pi.basisFun ℝ ι) := by
  rfl

@[simp]
theorem tensorStdBasis_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) (I : Fin k → ι) :
    tensorStdBasis ι k I = PiTensorProduct.tprod ℝ (fun r ↦ Pi.single (I r) (1 : ℝ)) := by
  rw [tensorStdBasis_def, Basis.piTensorProduct_apply]
  congr 1; ext r i
  simp [Pi.basisFun_apply, Pi.single_apply]

theorem tensorStdBasis_fin_eq_tensorPowerBasis (n k : ℕ) :
    tensorStdBasis (Fin n) k = TauCeti.tensorPowerBasis ℝ n k := by
  rw [tensorStdBasis_def, TauCeti.tensorPowerBasis_def]

theorem tensorStdBasis_sum_eq_symplecticTensorBasis (m k : ℕ) :
    tensorStdBasis (Fin m ⊕ Fin m) k = symplecticTensorBasis m k := by
  rw [tensorStdBasis_def, symplecticTensorBasis_def]

/-- Matrix representation isomorphism `(⨂[ℝ]^k (ι → ℝ) →ₗ[ℝ] ⨂[ℝ]^l (ι → ℝ)) ≃ₗ[ℝ]
Matrix (Fin l → ι) (Fin k → ι) ℝ` in the product basis `tensorStdBasis`, covering `k = 0`, `l = 0`,
and `k, l ≥ 1` uniformly (`Fin 0 → ι` is `Unique`). -/
noncomputable def toTensorMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] (k l : ℕ) :
    ((⨂[ℝ]^k (ι → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (ι → ℝ))) ≃ₗ[ℝ] Matrix (Fin l → ι) (Fin k → ι) ℝ :=
  LinearMap.toMatrix (tensorStdBasis ι k) (tensorStdBasis ι l)

theorem toTensorMatrix_def (ι : Type*) [Fintype ι] [DecidableEq ι] (k l : ℕ) :
    toTensorMatrix ι k l = LinearMap.toMatrix (tensorStdBasis ι k) (tensorStdBasis ι l) := by
  rfl

@[simp]
theorem toTensorMatrix_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (k l : ℕ)
    (φ : (⨂[ℝ]^k (ι → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (ι → ℝ))) (I : Fin l → ι) (J : Fin k → ι) :
    toTensorMatrix ι k l φ I J = (tensorStdBasis ι l).repr (φ (tensorStdBasis ι k J)) I := by
  rw [toTensorMatrix_def]
  exact LinearMap.toMatrix_apply (tensorStdBasis ι k) (tensorStdBasis ι l) φ I J

@[simp]
theorem toTensorMatrix_symm_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (k l : ℕ)
    (M : Matrix (Fin l → ι) (Fin k → ι) ℝ) :
    (toTensorMatrix ι k l).symm M = Matrix.toLin (tensorStdBasis ι k) (tensorStdBasis ι l) M := by
  rw [toTensorMatrix_def, LinearMap.toMatrix_symm]

theorem toTensorMatrix_symm_matrixUnit_basis (ι : Type*) [Fintype ι] [DecidableEq ι] (k l : ℕ)
    (I : Fin l → ι) (J J' : Fin k → ι) :
    (toTensorMatrix ι k l).symm (matrixUnit I J) (tensorStdBasis ι k J') =
      if J = J' then tensorStdBasis ι l I else 0 := by
  rw [toTensorMatrix_symm_apply, matrixUnit_def, Matrix.toLin_self]
  simp_rw [Matrix.single_apply, ite_smul, one_smul, zero_smul, ite_and, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end Papers.arxiv_2212_08630
