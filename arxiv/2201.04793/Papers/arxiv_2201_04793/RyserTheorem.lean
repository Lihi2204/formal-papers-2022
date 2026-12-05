module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, "Ryser's Theorem for
   $\rho$-latin Rectangles", arXiv:2201.04793, https://arxiv.org/abs/2201.04793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphFactor.OreEquivalences
public import Papers.arxiv_2201_04793.DetachmentReduction

import Mathlib.Algebra.BigOperators.Fin

/-!
# Ryser's Theorem for $\rho$-Latin Rectangles and Line-151 Erratum Disproof

Formalizes the main theorem (Theorem 1.3, ) of Amin Bahmanian's
"Ryser's Theorem for $\rho$-latin Rectangles" (`arXiv:2201.04793`, 2022-01-13) under standard Lean
axioms, combining the Section 4 detachment reduction (`canCompleteRhoLatinFin_iff_hasAuxSubgraph`),
the split into row and column $f$-factors (`hasAuxSubgraph_iff_exists_fitting_factors`), and Ore's
six equivalent $f$-factor conditions for bipartite multigraphs.

Also formalizes an erratum disproof (`not_ryserColCond3Literal_witnessRectFinFour`) showing that
the literal third column inequality at line 151 of the compiled source (summing over all symbols
$\ell \in [k]$ rather than $\ell \in P_s$) fails for every fitting sequence on the completable
$1 \times 1$ rectangle `witnessRectFinFour`, while the repaired condition summing over
`overflowSet n s ρ L` holds and yields the full characterization.

## Main declarations

- `Papers.arxiv_2201_04793.ryserRowCap`, `ryserColCap`,
  `hasAuxSubgraph_iff_exists_fitting_factors`: row and column capacity functions $f_1, f_2$ and
  equivalence of `HasAuxSubgraph` with existence of a fitting sequence and row/column $f$-factors.
- `Papers.arxiv_2201_04793.RyserRowCond1`–`RyserRowCond6`, `ryserRowCond`,
  `Papers.arxiv_2201_04793.RyserColCond1`–`RyserColCond6`, `ryserColCond`: the six row
  conditions and six repaired column conditions of Theorem 1.3.
- `Papers.arxiv_2201_04793.tfae_hasFFactor_ryserRowCap`,
  `tfae_hasFFactor_ryserColCap`, `tfae_ryserRowCond_of_isFitting`,
  `tfae_ryserColCond_of_isFitting`: `List.TFAE` equivalences among the six row and six column
  conditions via Ore's theorem.
- `Papers.arxiv_2201_04793.canCompleteRhoLatinFin_iff_ryser`,
  `canCompleteRhoLatinFin_iff_ryser_cond1_1`: Theorem 1.3.
- `Papers.arxiv_2201_04793.RyserColCond3Literal`,
  `not_ryserColCond3Literal_witnessRectFinFour`, `ryser_witness_witnessRectFinFour`,
  `ryser_witness_nonempty_overflowSet_finThree`, `ryser_negative_witness_finFive`: erratum
  disproof for literal line 151 and positive/negative non-vacuity witnesses.

## Source correspondence

`Ryser_s_Theorem_and_Latinized_Rectangles.tex` (`arXiv:2201.04793`):
- Section 1, Theorem  (lines 135–156): `RyserRowCond1`–`6`,
  `RyserColCond1`–`6`, `canCompleteRhoLatinFin_iff_ryser`, and
  `canCompleteRhoLatinFin_iff_ryser_cond1_1`.
- Section 4 (lines 425–520): `ryserRowCap`, `ryserColCap`,
  `hasAuxSubgraph_iff_exists_fitting_factors`, `tfae_hasFFactor_ryserRowCap`,
  `tfae_hasFFactor_ryserColCap`.

## Formalization Notes

- In `Ryser_s_Theorem_and_Latinized_Rectangles.tex` (`arXiv:2201.04793`, line 151), the first sum in
  the third column inequality is written over $\ell \in [k]$ rather than $\ell \in P_s$ (cf. the
  row counterpart at line 142 over $\ell \in P_r$). `not_ryserColCond3Literal_witnessRectFinFour`
  refutes the literal statement on a completable $1 \times 1$ rectangle, and `RyserColCond3`
  restores the exact equivalence in `canCompleteRhoLatinFin_iff_ryser`.
-/

public section

namespace Papers.arxiv_2201_04793

open LatinSquare
open scoped Graph

/-! ### Section 1: Row and Column Capacity Functions and Factor Reduction -/

section RowColCaps

/-- Row-factor capacity function `f₁` on `Fin r ⊕ Fin k`: rows have capacity `n - s` and symbol `ℓ`
has capacity `a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)`. -/
def ryserRowCap (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Fin r ⊕ Fin k → ℕ :=
  Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n))

/-- Definitional unfolding of `ryserRowCap`. -/
lemma ryserRowCap_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) :
    ryserRowCap r s n ρ L a =
      Sum.elim (fun _ ↦ n - s) (fun ℓ ↦ a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n)) := (rfl)

/-- Evaluation of `ryserRowCap` on a row vertex `.inl i`. -/
@[simp, grind =]
lemma ryserRowCap_inl (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) (i : Fin r) : ryserRowCap r s n ρ L a (.inl i) = n - s := (rfl)

/-- Evaluation of `ryserRowCap` on a symbol vertex `.inr ℓ`. -/
@[simp, grind =]
lemma ryserRowCap_inr (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) (ℓ : Fin k) :
    ryserRowCap r s n ρ L a (.inr ℓ) = a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n) := (rfl)

/-- On an overflow symbol `ℓ ∈ overflowSet n r ρ L` (with `r ≤ n`), `ryserRowCap` simplifies to
`a ℓ + (ρ ℓ - symbolOcc L ℓ - (n - r))`. -/
lemma ryserRowCap_inr_of_mem_overflowSet {r s n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin s → Fin k} (a : Fin k → ℕ) {ℓ : Fin k}
    (hmem : ℓ ∈ overflowSet n r ρ L) :
    ryserRowCap r s n ρ L a (.inr ℓ) = a ℓ + (ρ ℓ - symbolOcc L ℓ - (n - r)) := by
  rw [ryserRowCap_inr]; rw [mem_overflowSet_iff] at hmem; omega

/-- On a non-overflow symbol `ℓ ∉ overflowSet n r ρ L` (with `r ≤ n`), `ryserRowCap` simplifies to
`a ℓ`. -/
lemma ryserRowCap_inr_of_notMem_overflowSet {r s n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin s → Fin k} (a : Fin k → ℕ) {ℓ : Fin k}
    (hnot : ℓ ∉ overflowSet n r ρ L) :
    ryserRowCap r s n ρ L a (.inr ℓ) = a ℓ := by
  rw [ryserRowCap_inr]; rw [mem_overflowSet_iff] at hnot; omega

/-- Column-factor capacity function `f₂` on `Fin s ⊕ Fin k`: columns have capacity `n - r` and
symbol `ℓ` has capacity `b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)`. -/
def ryserColCap (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Fin s ⊕ Fin k → ℕ :=
  Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n))

/-- Definitional unfolding of `ryserColCap`. -/
lemma ryserColCap_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) :
    ryserColCap r s n ρ L b =
      Sum.elim (fun _ ↦ n - r) (fun ℓ ↦ b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n)) := (rfl)

/-- Evaluation of `ryserColCap` on a column vertex `.inl j`. -/
@[simp, grind =]
lemma ryserColCap_inl (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) (j : Fin s) : ryserColCap r s n ρ L b (.inl j) = n - r := (rfl)

/-- Evaluation of `ryserColCap` on a symbol vertex `.inr ℓ`. -/
@[simp, grind =]
lemma ryserColCap_inr (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) (ℓ : Fin k) :
    ryserColCap r s n ρ L b (.inr ℓ) = b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n) := (rfl)

/-- On an overflow symbol `ℓ ∈ overflowSet n s ρ L` (with `s ≤ n`), `ryserColCap` simplifies to
`b ℓ + (ρ ℓ - symbolOcc L ℓ - (n - s))`. -/
lemma ryserColCap_inr_of_mem_overflowSet {r s n k : ℕ} (hs : s ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin s → Fin k} (b : Fin k → ℕ) {ℓ : Fin k}
    (hmem : ℓ ∈ overflowSet n s ρ L) :
    ryserColCap r s n ρ L b (.inr ℓ) = b ℓ + (ρ ℓ - symbolOcc L ℓ - (n - s)) := by
  rw [ryserColCap_inr]; rw [mem_overflowSet_iff] at hmem; omega

/-- On a non-overflow symbol `ℓ ∉ overflowSet n s ρ L` (with `s ≤ n`), `ryserColCap` simplifies to
`b ℓ`. -/
lemma ryserColCap_inr_of_notMem_overflowSet {r s n k : ℕ} (hs : s ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin s → Fin k} (b : Fin k → ℕ) {ℓ : Fin k}
    (hnot : ℓ ∉ overflowSet n s ρ L) :
    ryserColCap r s n ρ L b (.inr ℓ) = b ℓ := by
  rw [ryserColCap_inr]; rw [mem_overflowSet_iff] at hnot; omega

private lemma handshaking_of_isSpanningSubgraph_ofBiadjMatrix {X Y : Type*} [Fintype X] [Fintype Y]
    {A : Matrix X Y ℕ} {H : Graph (X ⊕ Y) (X × Y × ℕ)} (hH : H ≤s Graph.ofBiadjMatrix A) :
    ∑ x : X, H.degree (.inl x) = ∑ y : Y, H.degree (.inr y) := by
  simp_rw [degree_of_isSpanningSubgraph_ofBiadjMatrix_inl hH,
    degree_of_isSpanningSubgraph_ofBiadjMatrix_inr hH]
  exact Finset.sum_comm

/-- Factor reduction: for a `ρ`-latin rectangle `L` with `r ≤ n` and `s ≤ n`, condition
`HasAuxSubgraph` holds if and only if there exists a fitting sequence `(a, b)` such that
`auxRowGraph L` admits a `ryserRowCap`-factor and `auxColGraph L` admits a
`ryserColCap`-factor. -/
theorem hasAuxSubgraph_iff_exists_fitting_factors {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L) :
    HasAuxSubgraph r s n k ρ L ↔
      ∃ a b : Fin k → ℕ, IsFitting r s n ρ L a b ∧
        (auxRowGraph L).HasFFactor (fun v ↦ ryserRowCap r s n ρ L a v.1) ∧
        (auxColGraph L).HasFFactor (fun v ↦ ryserColCap r s n ρ L b v.1) := by
  have hfin₁ : Finite E(auxRowGraph L) :=
    (Graph.finite_edgeSet_ofBiadjMatrix (auxRowAdj L)).to_subtype
  have hfin₂ : Finite E(auxColGraph L) :=
    (Graph.finite_edgeSet_ofBiadjMatrix (auxColAdj L)).to_subtype
  rw [hasAuxSubgraph_iff_exists_rowColSubgraphs]
  constructor
  · rintro ⟨Θ₁, Θ₂, hΘ₁, hΘ₂, hdegI, hlowI, hdegJ, hlowJ, hsumK⟩
    let a : Fin k → ℕ := fun ℓ ↦ Θ₁.degree (.inr ℓ) - (ρ ℓ - symbolOcc L ℓ + r - n)
    let b : Fin k → ℕ := fun ℓ ↦ Θ₂.degree (.inr ℓ) - (ρ ℓ - symbolOcc L ℓ + s - n)
    have ha_eq : ∀ ℓ, a ℓ + (ρ ℓ - symbolOcc L ℓ + r - n) = Θ₁.degree (.inr ℓ) := fun ℓ ↦ by
      have := hlowI ℓ; dsimp [a]; omega
    have hb_eq : ∀ ℓ, b ℓ + (ρ ℓ - symbolOcc L ℓ + s - n) = Θ₂.degree (.inr ℓ) := fun ℓ ↦ by
      have := hlowJ ℓ; dsimp [b]; omega
    refine ⟨a, b, (isFitting_iff_nat hr hs hL).mpr ⟨?_, ?_, fun ℓ ↦ ?_⟩, ?_, ?_⟩
    · rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun ℓ _ ↦ ha_eq ℓ,
        ← handshaking_of_isSpanningSubgraph_ofBiadjMatrix hΘ₁]
      simp [hdegI]
    · rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun ℓ _ ↦ hb_eq ℓ,
        ← handshaking_of_isSpanningSubgraph_ofBiadjMatrix hΘ₂]
      simp [hdegJ]
    · have h1 := ha_eq ℓ; have h2 := hb_eq ℓ; have h3 := hsumK ℓ; omega
    · refine Graph.hasFFactor_iff.mpr ⟨Θ₁, Graph.isFFactor_iff_degree.mpr ⟨hΘ₁, fun v ↦ ?_⟩⟩
      rcases v with ⟨i | ℓ, _⟩
      · rw [ryserRowCap_inl, hdegI i]
      · rw [ryserRowCap_inr, ha_eq ℓ]
    · refine Graph.hasFFactor_iff.mpr ⟨Θ₂, Graph.isFFactor_iff_degree.mpr ⟨hΘ₂, fun v ↦ ?_⟩⟩
      rcases v with ⟨j | ℓ, _⟩
      · rw [ryserColCap_inl, hdegJ j]
      · rw [ryserColCap_inr, hb_eq ℓ]
  · rintro ⟨a, b, hfit, hff₁, hff₂⟩
    obtain ⟨Θ₁, hΘ₁⟩ := Graph.hasFFactor_iff.mp hff₁
    obtain ⟨Θ₂, hΘ₂⟩ := Graph.hasFFactor_iff.mp hff₂
    obtain ⟨hΘ₁_sub, hdeg₁⟩ := Graph.isFFactor_iff_degree.mp hΘ₁
    obtain ⟨hΘ₂_sub, hdeg₂⟩ := Graph.isFFactor_iff_degree.mp hΘ₂
    have hV₁ : ∀ v : Fin r ⊕ Fin k, v ∈ V(auxRowGraph L) := fun v ↦
      (Graph.vertexSet_ofBiadjMatrix (auxRowAdj L)).symm ▸ Set.mem_univ v
    have hV₂ : ∀ v : Fin s ⊕ Fin k, v ∈ V(auxColGraph L) := fun v ↦
      (Graph.vertexSet_ofBiadjMatrix (auxColAdj L)).symm ▸ Set.mem_univ v
    have hfit_nat := (isFitting_iff_nat hr hs hL).mp hfit
    refine ⟨Θ₁, Θ₂, hΘ₁_sub, hΘ₂_sub,
      fun i ↦ by simpa [ryserRowCap_inl] using hdeg₁ ⟨.inl i, hV₁ (.inl i)⟩,
      fun ℓ ↦ by have h := hdeg₁ ⟨.inr ℓ, hV₁ (.inr ℓ)⟩; simp only [ryserRowCap_inr] at h; omega,
      fun j ↦ by simpa [ryserColCap_inl] using hdeg₂ ⟨.inl j, hV₂ (.inl j)⟩,
      fun ℓ ↦ by have h := hdeg₂ ⟨.inr ℓ, hV₂ (.inr ℓ)⟩; simp only [ryserColCap_inr] at h; omega,
      fun ℓ ↦ by
        have h1 := hdeg₁ ⟨.inr ℓ, hV₁ (.inr ℓ)⟩; simp only [ryserRowCap_inr] at h1
        have h2 := hdeg₂ ⟨.inr ℓ, hV₂ (.inr ℓ)⟩; simp only [ryserColCap_inr] at h2
        have h3 := hfit_nat.2.2 ℓ; omega⟩

end RowColCaps

/-! ### Section 2: The Six Row Conditions and Six Repaired Column Conditions -/

section RyserConditions

/-- First row condition for `ρ`-latin completion (left `min` form). -/
def RyserRowCond1 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ I : Finset (Fin r), I.card * (n - s) ≤
    (∑ ℓ ∈ overflowSet n r ρ L,
      min (a ℓ + (ρ ℓ - symbolOcc L ℓ) + r - n) (missingRowsForSym L I ℓ)) +
    ∑ ℓ ∈ (overflowSet n r ρ L)ᶜ, min (a ℓ) (missingRowsForSym L I ℓ)

/-- Definitional unfolding of `RyserRowCond1`. -/
lemma ryserRowCond1_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond1 r s n ρ L a = (∀ I : Finset (Fin r), I.card * (n - s) ≤
      (∑ ℓ ∈ overflowSet n r ρ L,
        min (a ℓ + (ρ ℓ - symbolOcc L ℓ) + r - n) (missingRowsForSym L I ℓ)) +
      ∑ ℓ ∈ (overflowSet n r ρ L)ᶜ, min (a ℓ) (missingRowsForSym L I ℓ)) := (rfl)

/-- Characterization of `RyserRowCond1`. -/
@[simp, grind =]
lemma ryserRowCond1_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond1 r s n ρ L a ↔ ∀ I : Finset (Fin r), I.card * (n - s) ≤
      (∑ ℓ ∈ overflowSet n r ρ L,
        min (a ℓ + (ρ ℓ - symbolOcc L ℓ) + r - n) (missingRowsForSym L I ℓ)) +
      ∑ ℓ ∈ (overflowSet n r ρ L)ᶜ, min (a ℓ) (missingRowsForSym L I ℓ) := by exact Iff.rfl

/-- Second row condition for `ρ`-latin completion (right `min` form, in `ℤ`). -/
def RyserRowCond2 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ K : Finset (Fin k), ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
    (∑ i : Fin r, (min (n - s) (missingSymsInRow L K i) : ℤ)) -
      (∑ ℓ ∈ K, (a ℓ : ℤ)) + ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r)

/-- Definitional unfolding of `RyserRowCond2`. -/
lemma ryserRowCond2_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond2 r s n ρ L a = (∀ K : Finset (Fin k),
      ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
        (∑ i : Fin r, (min (n - s) (missingSymsInRow L K i) : ℤ)) -
          (∑ ℓ ∈ K, (a ℓ : ℤ)) + ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r)) := (rfl)

/-- Characterization of `RyserRowCond2`. -/
@[simp, grind =]
lemma ryserRowCond2_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond2 r s n ρ L a ↔ ∀ K : Finset (Fin k),
      ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
        (∑ i : Fin r, (min (n - s) (missingSymsInRow L K i) : ℤ)) -
          (∑ ℓ ∈ K, (a ℓ : ℤ)) + ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) := by
  exact Iff.rfl

/-- Third row condition for `ρ`-latin completion (left truncated-difference form). -/
def RyserRowCond3 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ I : Finset (Fin r),
    (∑ ℓ ∈ overflowSet n r ρ L, (a ℓ + ρ ℓ + missingRowsForSym L I ℓ - n)) +
      (∑ ℓ ∈ (overflowSet n r ρ L)ᶜ, (a ℓ - missingRowsForSym L Iᶜ ℓ)) ≤ I.card * (n - s)

/-- Definitional unfolding of `RyserRowCond3`. -/
lemma ryserRowCond3_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond3 r s n ρ L a = (∀ I : Finset (Fin r),
      (∑ ℓ ∈ overflowSet n r ρ L, (a ℓ + ρ ℓ + missingRowsForSym L I ℓ - n)) +
        (∑ ℓ ∈ (overflowSet n r ρ L)ᶜ, (a ℓ - missingRowsForSym L Iᶜ ℓ)) ≤ I.card * (n - s)) :=
  (rfl)

/-- Characterization of `RyserRowCond3`. -/
@[simp, grind =]
lemma ryserRowCond3_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond3 r s n ρ L a ↔ ∀ I : Finset (Fin r),
      (∑ ℓ ∈ overflowSet n r ρ L, (a ℓ + ρ ℓ + missingRowsForSym L I ℓ - n)) +
        (∑ ℓ ∈ (overflowSet n r ρ L)ᶜ, (a ℓ - missingRowsForSym L Iᶜ ℓ)) ≤ I.card * (n - s) := by
  exact Iff.rfl

/-- Fourth row condition for `ρ`-latin completion (right truncated-difference form, in `ℤ`). -/
def RyserRowCond4 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ K : Finset (Fin k),
    (∑ i : Fin r, (((n - s) - missingSymsInRow L Kᶜ i : ℕ) : ℤ)) +
        ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) - (∑ ℓ ∈ K, (a ℓ : ℤ)) ≤
      ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)

/-- Definitional unfolding of `RyserRowCond4`. -/
lemma ryserRowCond4_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond4 r s n ρ L a = (∀ K : Finset (Fin k),
      (∑ i : Fin r, (((n - s) - missingSymsInRow L Kᶜ i : ℕ) : ℤ)) +
          ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) - (∑ ℓ ∈ K, (a ℓ : ℤ)) ≤
        ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) := (rfl)

/-- Characterization of `RyserRowCond4`. -/
@[simp, grind =]
lemma ryserRowCond4_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond4 r s n ρ L a ↔ ∀ K : Finset (Fin k),
      (∑ i : Fin r, (((n - s) - missingSymsInRow L Kᶜ i : ℕ) : ℤ)) +
          ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) - (∑ ℓ ∈ K, (a ℓ : ℤ)) ≤
        ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) := by exact Iff.rfl

/-- Fifth row condition for `ρ`-latin completion (left cut form, in `ℤ`). -/
def RyserRowCond5 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ (I : Finset (Fin r)) (K : Finset (Fin k)), (I.card : ℤ) * ((n : ℤ) - s) ≤
    (∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) +
      (∑ ℓ ∈ K, (a ℓ : ℤ)) + (missingSymsRows L I Kᶜ : ℤ) -
      ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r)

/-- Definitional unfolding of `RyserRowCond5`. -/
lemma ryserRowCond5_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond5 r s n ρ L a = (∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
      (I.card : ℤ) * ((n : ℤ) - s) ≤
        (∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) +
          (∑ ℓ ∈ K, (a ℓ : ℤ)) + (missingSymsRows L I Kᶜ : ℤ) -
          ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r)) := (rfl)

/-- Characterization of `RyserRowCond5`. -/
@[simp, grind =]
lemma ryserRowCond5_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond5 r s n ρ L a ↔ ∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
      (I.card : ℤ) * ((n : ℤ) - s) ≤
        (∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) +
          (∑ ℓ ∈ K, (a ℓ : ℤ)) + (missingSymsRows L I Kᶜ : ℤ) -
          ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) := by exact Iff.rfl

/-- Sixth row condition for `ρ`-latin completion (right cut form, in `ℤ`). -/
def RyserRowCond6 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : Prop :=
  ∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
    ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
      (I.card : ℤ) * ((n : ℤ) - s) + ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) +
        (missingRowsSyms L Iᶜ K : ℤ) - (∑ ℓ ∈ K, (a ℓ : ℤ))

/-- Definitional unfolding of `RyserRowCond6`. -/
lemma ryserRowCond6_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond6 r s n ρ L a = (∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
      ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
        (I.card : ℤ) * ((n : ℤ) - s) + ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) +
          (missingRowsSyms L Iᶜ K : ℤ) - (∑ ℓ ∈ K, (a ℓ : ℤ))) := (rfl)

/-- Characterization of `RyserRowCond6`. -/
@[simp, grind =]
lemma ryserRowCond6_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : RyserRowCond6 r s n ρ L a ↔ ∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
      ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
        (I.card : ℤ) * ((n : ℤ) - s) + ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) +
          (missingRowsSyms L Iᶜ K : ℤ) - (∑ ℓ ∈ K, (a ℓ : ℤ)) := by exact Iff.rfl

/-- First column condition for `ρ`-latin completion (left `min` form). -/
def RyserColCond1 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ J : Finset (Fin s), J.card * (n - r) ≤
    (∑ ℓ ∈ overflowSet n s ρ L,
      min (b ℓ + (ρ ℓ - symbolOcc L ℓ) + s - n) (missingColsForSym L J ℓ)) +
    ∑ ℓ ∈ (overflowSet n s ρ L)ᶜ, min (b ℓ) (missingColsForSym L J ℓ)

/-- Definitional unfolding of `RyserColCond1`. -/
lemma ryserColCond1_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond1 r s n ρ L b = (∀ J : Finset (Fin s), J.card * (n - r) ≤
      (∑ ℓ ∈ overflowSet n s ρ L,
        min (b ℓ + (ρ ℓ - symbolOcc L ℓ) + s - n) (missingColsForSym L J ℓ)) +
      ∑ ℓ ∈ (overflowSet n s ρ L)ᶜ, min (b ℓ) (missingColsForSym L J ℓ)) := (rfl)

/-- Characterization of `RyserColCond1`. -/
@[simp, grind =]
lemma ryserColCond1_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond1 r s n ρ L b ↔ ∀ J : Finset (Fin s), J.card * (n - r) ≤
      (∑ ℓ ∈ overflowSet n s ρ L,
        min (b ℓ + (ρ ℓ - symbolOcc L ℓ) + s - n) (missingColsForSym L J ℓ)) +
      ∑ ℓ ∈ (overflowSet n s ρ L)ᶜ, min (b ℓ) (missingColsForSym L J ℓ) := by exact Iff.rfl

/-- Second column condition for `ρ`-latin completion (right `min` form, in `ℤ`). -/
def RyserColCond2 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ K : Finset (Fin k), ∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
    (∑ j : Fin s, (min (n - r) (missingSymsInCol L K j) : ℤ)) -
      (∑ ℓ ∈ K, (b ℓ : ℤ)) + ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s)

/-- Definitional unfolding of `RyserColCond2`. -/
lemma ryserColCond2_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond2 r s n ρ L b = (∀ K : Finset (Fin k),
      ∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
        (∑ j : Fin s, (min (n - r) (missingSymsInCol L K j) : ℤ)) -
          (∑ ℓ ∈ K, (b ℓ : ℤ)) + ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s)) := (rfl)

/-- Characterization of `RyserColCond2`. -/
@[simp, grind =]
lemma ryserColCond2_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond2 r s n ρ L b ↔ ∀ K : Finset (Fin k),
      ∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
        (∑ j : Fin s, (min (n - r) (missingSymsInCol L K j) : ℤ)) -
          (∑ ℓ ∈ K, (b ℓ : ℤ)) + ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s) := by
  exact Iff.rfl

/-- Third column condition for `ρ`-latin completion (repaired left truncated-difference form,
summing over `overflowSet n s ρ L` rather than all of `Fin k`). -/
def RyserColCond3 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ J : Finset (Fin s),
    (∑ ℓ ∈ overflowSet n s ρ L, (b ℓ + ρ ℓ + missingColsForSym L J ℓ - n)) +
      (∑ ℓ ∈ (overflowSet n s ρ L)ᶜ, (b ℓ - missingColsForSym L Jᶜ ℓ)) ≤ J.card * (n - r)

/-- Definitional unfolding of `RyserColCond3`. -/
lemma ryserColCond3_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond3 r s n ρ L b = (∀ J : Finset (Fin s),
      (∑ ℓ ∈ overflowSet n s ρ L, (b ℓ + ρ ℓ + missingColsForSym L J ℓ - n)) +
        (∑ ℓ ∈ (overflowSet n s ρ L)ᶜ, (b ℓ - missingColsForSym L Jᶜ ℓ)) ≤ J.card * (n - r)) :=
  (rfl)

/-- Characterization of `RyserColCond3`. -/
@[simp, grind =]
lemma ryserColCond3_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond3 r s n ρ L b ↔ ∀ J : Finset (Fin s),
      (∑ ℓ ∈ overflowSet n s ρ L, (b ℓ + ρ ℓ + missingColsForSym L J ℓ - n)) +
        (∑ ℓ ∈ (overflowSet n s ρ L)ᶜ, (b ℓ - missingColsForSym L Jᶜ ℓ)) ≤ J.card * (n - r) := by
  exact Iff.rfl

/-- Fourth column condition for `ρ`-latin completion (right truncated-difference form, in `ℤ`). -/
def RyserColCond4 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ K : Finset (Fin k),
    (∑ j : Fin s, (((n - r) - missingSymsInCol L Kᶜ j : ℕ) : ℤ)) +
        ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s) - (∑ ℓ ∈ K, (b ℓ : ℤ)) ≤
      ∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)

/-- Definitional unfolding of `RyserColCond4`. -/
lemma ryserColCond4_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond4 r s n ρ L b = (∀ K : Finset (Fin k),
      (∑ j : Fin s, (((n - r) - missingSymsInCol L Kᶜ j : ℕ) : ℤ)) +
          ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s) - (∑ ℓ ∈ K, (b ℓ : ℤ)) ≤
        ∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) := (rfl)

/-- Characterization of `RyserColCond4`. -/
@[simp, grind =]
lemma ryserColCond4_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond4 r s n ρ L b ↔ ∀ K : Finset (Fin k),
      (∑ j : Fin s, (((n - r) - missingSymsInCol L Kᶜ j : ℕ) : ℤ)) +
          ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s) - (∑ ℓ ∈ K, (b ℓ : ℤ)) ≤
        ∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) := by exact Iff.rfl

/-- Fifth column condition for `ρ`-latin completion (left cut form, in `ℤ`). -/
def RyserColCond5 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ (J : Finset (Fin s)) (K : Finset (Fin k)), (J.card : ℤ) * ((n : ℤ) - r) ≤
    (∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) +
      (∑ ℓ ∈ K, (b ℓ : ℤ)) + (missingSymsCols L J Kᶜ : ℤ) -
      ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s)

/-- Definitional unfolding of `RyserColCond5`. -/
lemma ryserColCond5_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond5 r s n ρ L b = (∀ (J : Finset (Fin s)) (K : Finset (Fin k)),
      (J.card : ℤ) * ((n : ℤ) - r) ≤
        (∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) +
          (∑ ℓ ∈ K, (b ℓ : ℤ)) + (missingSymsCols L J Kᶜ : ℤ) -
          ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s)) := (rfl)

/-- Characterization of `RyserColCond5`. -/
@[simp, grind =]
lemma ryserColCond5_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond5 r s n ρ L b ↔ ∀ (J : Finset (Fin s)) (K : Finset (Fin k)),
      (J.card : ℤ) * ((n : ℤ) - r) ≤
        (∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) +
          (∑ ℓ ∈ K, (b ℓ : ℤ)) + (missingSymsCols L J Kᶜ : ℤ) -
          ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s) := by exact Iff.rfl

/-- Sixth column condition for `ρ`-latin completion (right cut form, in `ℤ`). -/
def RyserColCond6 (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ (J : Finset (Fin s)) (K : Finset (Fin k)),
    ∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
      (J.card : ℤ) * ((n : ℤ) - r) + ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s) +
        (missingColsSyms L Jᶜ K : ℤ) - (∑ ℓ ∈ K, (b ℓ : ℤ))

/-- Definitional unfolding of `RyserColCond6`. -/
lemma ryserColCond6_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond6 r s n ρ L b = (∀ (J : Finset (Fin s)) (K : Finset (Fin k)),
      ∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
        (J.card : ℤ) * ((n : ℤ) - r) + ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s) +
          (missingColsSyms L Jᶜ K : ℤ) - (∑ ℓ ∈ K, (b ℓ : ℤ))) := (rfl)

/-- Characterization of `RyserColCond6`. -/
@[simp, grind =]
lemma ryserColCond6_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond6 r s n ρ L b ↔ ∀ (J : Finset (Fin s)) (K : Finset (Fin k)),
      ∑ ℓ ∈ K ∩ overflowSet n s ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
        (J.card : ℤ) * ((n : ℤ) - r) + ((K ∩ overflowSet n s ρ L).card : ℤ) * ((n : ℤ) - s) +
          (missingColsSyms L Jᶜ K : ℤ) - (∑ ℓ ∈ K, (b ℓ : ℤ)) := by exact Iff.rfl

/-- Indexed family of the six row conditions for `ρ`-latin completion. -/
def ryserRowCond : Fin 6 → (r s n : ℕ) → {k : ℕ} → (Fin k → ℕ) →
    (Fin r → Fin s → Fin k) → (Fin k → ℕ) → Prop
  | 0 => RyserRowCond1
  | 1 => RyserRowCond2
  | 2 => RyserRowCond3
  | 3 => RyserRowCond4
  | 4 => RyserRowCond5
  | 5 => RyserRowCond6

/-- Evaluation of `ryserRowCond` at index `0`. -/
lemma ryserRowCond_zero (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowCond 0 r s n ρ L a = RyserRowCond1 r s n ρ L a := (rfl)

/-- Evaluation of `ryserRowCond` at index `1`. -/
lemma ryserRowCond_one (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowCond 1 r s n ρ L a = RyserRowCond2 r s n ρ L a := (rfl)

/-- Evaluation of `ryserRowCond` at index `2`. -/
lemma ryserRowCond_two (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowCond 2 r s n ρ L a = RyserRowCond3 r s n ρ L a := (rfl)

/-- Evaluation of `ryserRowCond` at index `3`. -/
lemma ryserRowCond_three (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowCond 3 r s n ρ L a = RyserRowCond4 r s n ρ L a := (rfl)

/-- Evaluation of `ryserRowCond` at index `4`. -/
lemma ryserRowCond_four (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowCond 4 r s n ρ L a = RyserRowCond5 r s n ρ L a := (rfl)

/-- Evaluation of `ryserRowCond` at index `5`. -/
lemma ryserRowCond_five (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (a : Fin k → ℕ) : ryserRowCond 5 r s n ρ L a = RyserRowCond6 r s n ρ L a := (rfl)

/-- Indexed family of the six repaired column conditions for `ρ`-latin completion. -/
def ryserColCond : Fin 6 → (r s n : ℕ) → {k : ℕ} → (Fin k → ℕ) →
    (Fin r → Fin s → Fin k) → (Fin k → ℕ) → Prop
  | 0 => RyserColCond1
  | 1 => RyserColCond2
  | 2 => RyserColCond3
  | 3 => RyserColCond4
  | 4 => RyserColCond5
  | 5 => RyserColCond6

/-- Evaluation of `ryserColCond` at index `0`. -/
lemma ryserColCond_zero (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColCond 0 r s n ρ L b = RyserColCond1 r s n ρ L b := (rfl)

/-- Evaluation of `ryserColCond` at index `1`. -/
lemma ryserColCond_one (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColCond 1 r s n ρ L b = RyserColCond2 r s n ρ L b := (rfl)

/-- Evaluation of `ryserColCond` at index `2`. -/
lemma ryserColCond_two (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColCond 2 r s n ρ L b = RyserColCond3 r s n ρ L b := (rfl)

/-- Evaluation of `ryserColCond` at index `3`. -/
lemma ryserColCond_three (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColCond 3 r s n ρ L b = RyserColCond4 r s n ρ L b := (rfl)

/-- Evaluation of `ryserColCond` at index `4`. -/
lemma ryserColCond_four (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColCond 4 r s n ρ L b = RyserColCond5 r s n ρ L b := (rfl)

/-- Evaluation of `ryserColCond` at index `5`. -/
lemma ryserColCond_five (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserColCond 5 r s n ρ L b = RyserColCond6 r s n ρ L b := (rfl)

end RyserConditions

/-! ### Section 3: Ore's Theorem Applied to `auxRowGraph` and `auxColGraph` -/

section OreEquivalences

private lemma auxRowLeft_subset_leftFinset {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) :
    auxRowLeft L I ⊆ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) := fun v hv ↦ by
  obtain ⟨i, _, hi⟩ := (mem_auxRowLeft_iff L I v).mp hv
  exact (Graph.mem_ofBiadjMatrixLeftFinset_iff (auxRowAdj L) v).mpr ⟨i, hi⟩

private lemma auxRowRight_subset_rightFinset {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) :
    auxRowRight L K ⊆ Graph.ofBiadjMatrixRightFinset (auxRowAdj L) := fun v hv ↦ by
  obtain ⟨ℓ, _, hℓ⟩ := (mem_auxRowRight_iff L K v).mp hv
  exact (Graph.mem_ofBiadjMatrixRightFinset_iff (auxRowAdj L) v).mpr ⟨ℓ, hℓ⟩

private lemma exists_eq_auxRowLeft_of_subset {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    {A : Finset V(auxRowGraph L)} (hA : A ⊆ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L)) :
    ∃ I : Finset (Fin r), A = auxRowLeft L I := by
  classical
  refine ⟨Finset.univ.filter fun i : Fin r ↦
      ⟨.inl i, (Graph.vertexSet_ofBiadjMatrix (auxRowAdj L)).symm ▸ Set.mem_univ _⟩ ∈ A, ?_⟩
  ext v; rw [mem_auxRowLeft_iff]; constructor
  · intro hv
    obtain ⟨i, hi⟩ := (Graph.mem_ofBiadjMatrixLeftFinset_iff (auxRowAdj L) v).mp (hA hv)
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
    convert hv using 1; exact Subtype.ext hi.symm
  · rintro ⟨i, hi, hvi⟩
    convert (Finset.mem_filter.mp hi).2 using 1; exact Subtype.ext hvi

private lemma exists_eq_auxRowRight_of_subset {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    {B : Finset V(auxRowGraph L)} (hB : B ⊆ Graph.ofBiadjMatrixRightFinset (auxRowAdj L)) :
    ∃ K : Finset (Fin k), B = auxRowRight L K := by
  classical
  refine ⟨Finset.univ.filter fun ℓ : Fin k ↦
      ⟨.inr ℓ, (Graph.vertexSet_ofBiadjMatrix (auxRowAdj L)).symm ▸ Set.mem_univ _⟩ ∈ B, ?_⟩
  ext v; rw [mem_auxRowRight_iff]; constructor
  · intro hv
    obtain ⟨ℓ, hℓ⟩ := (Graph.mem_ofBiadjMatrixRightFinset_iff (auxRowAdj L) v).mp (hB hv)
    refine ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hℓ⟩
    convert hv using 1; exact Subtype.ext hℓ.symm
  · rintro ⟨ℓ, hℓ, hvℓ⟩
    convert (Finset.mem_filter.mp hℓ).2 using 1; exact Subtype.ext hvℓ

private lemma sdiff_auxRowLeft {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) [DecidableEq V(auxRowGraph L)] :
    Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) \ auxRowLeft L I = auxRowLeft L Iᶜ := by
  ext v
  simp only [Finset.mem_sdiff, Graph.mem_ofBiadjMatrixLeftFinset_iff, mem_auxRowLeft_iff,
    Finset.mem_compl]
  constructor
  · rintro ⟨⟨i, hi⟩, hnot⟩; exact ⟨i, fun hI ↦ hnot ⟨i, hI, hi⟩, hi⟩
  · rintro ⟨i, hiI, hi⟩; refine ⟨⟨i, hi⟩, ?_⟩
    rintro ⟨i', hi'I, hi'⟩; exact hiI ((Sum.inl.inj (hi.symm.trans hi')) ▸ hi'I)

private lemma sdiff_auxRowRight {r s k : ℕ} (L : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) [DecidableEq V(auxRowGraph L)] :
    Graph.ofBiadjMatrixRightFinset (auxRowAdj L) \ auxRowRight L K = auxRowRight L Kᶜ := by
  ext v
  simp only [Finset.mem_sdiff, Graph.mem_ofBiadjMatrixRightFinset_iff, mem_auxRowRight_iff,
    Finset.mem_compl]
  constructor
  · rintro ⟨⟨ℓ, hℓ⟩, hnot⟩; exact ⟨ℓ, fun hK ↦ hnot ⟨ℓ, hK, hℓ⟩, hℓ⟩
  · rintro ⟨ℓ, hℓK, hℓ⟩; refine ⟨⟨ℓ, hℓ⟩, ?_⟩
    rintro ⟨ℓ', hℓ'K, hℓ'⟩; exact hℓK ((Sum.inr.inj (hℓ.symm.trans hℓ')) ▸ hℓ'K)

private lemma sum_auxRowLeft {r s k : ℕ} (L : Fin r → Fin s → Fin k) (I : Finset (Fin r))
    (g : Fin r ⊕ Fin k → ℕ) : ∑ x ∈ auxRowLeft L I, g x.1 = ∑ i ∈ I, g (.inl i) := by
  symm
  refine Finset.sum_bij
    (fun i _ ↦ ⟨.inl i, (Graph.vertexSet_ofBiadjMatrix (auxRowAdj L)).symm ▸ Set.mem_univ _⟩)
    (fun i hi ↦ (mem_auxRowLeft_iff L I _).mpr ⟨i, hi, rfl⟩)
    (fun _ _ _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨i, hi, hvi⟩ := (mem_auxRowLeft_iff L I v).mp hv
  exact ⟨i, hi, Subtype.ext hvi.symm⟩

private lemma sum_auxRowRight {r s k : ℕ} (L : Fin r → Fin s → Fin k) (K : Finset (Fin k))
    (g : Fin r ⊕ Fin k → ℕ) : ∑ y ∈ auxRowRight L K, g y.1 = ∑ ℓ ∈ K, g (.inr ℓ) := by
  symm
  refine Finset.sum_bij
    (fun ℓ _ ↦ ⟨.inr ℓ, (Graph.vertexSet_ofBiadjMatrix (auxRowAdj L)).symm ▸ Set.mem_univ _⟩)
    (fun ℓ hℓ ↦ (mem_auxRowRight_iff L K _).mpr ⟨ℓ, hℓ, rfl⟩)
    (fun _ _ _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨ℓ, hℓ, hvℓ⟩ := (mem_auxRowRight_iff L K v).mp hv
  exact ⟨ℓ, hℓ, Subtype.ext hvℓ.symm⟩

private lemma sum_ryserRowCap_right_int {r s n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L) (a : Fin k → ℕ)
    (K : Finset (Fin k)) :
    ((∑ ℓ ∈ K, ryserRowCap r s n ρ L a (.inr ℓ) : ℕ) : ℤ) =
      (∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) +
        (∑ ℓ ∈ K, (a ℓ : ℤ)) - ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) := by
  simp_rw [ryserRowCap_inr]
  rw [Finset.sum_add_distrib, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hsplit : ∑ ℓ ∈ K, ((ρ ℓ - symbolOcc L ℓ + r - n : ℕ) : ℤ) =
      (∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) -
        ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := K) (p := fun ℓ ↦ ℓ ∈ overflowSet n r ρ L)]
    have hfilt : K.filter (fun ℓ ↦ ℓ ∈ overflowSet n r ρ L) = K ∩ overflowSet n r ρ L := by
      ext ℓ; simp
    have hzero : ∑ ℓ ∈ K.filter (fun ℓ ↦ ℓ ∉ overflowSet n r ρ L),
        ((ρ ℓ - symbolOcc L ℓ + r - n : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hnot := (Finset.mem_filter.mp hℓ).2
      rw [mem_overflowSet_iff] at hnot
      have h0 : ρ ℓ - symbolOcc L ℓ + r - n = 0 := by omega
      simp [h0]
    rw [hzero, add_zero, hfilt]
    have hterm : ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ - symbolOcc L ℓ + r - n : ℕ) : ℤ) =
        ∑ ℓ ∈ K ∩ overflowSet n r ρ L, (((ρ ℓ : ℤ) - symbolOcc L ℓ) - ((n : ℤ) - r)) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hmem := (Finset.mem_inter.mp hℓ).2
      rw [mem_overflowSet_iff] at hmem
      have hocc := hL.symbolOcc_le_rho ℓ
      omega
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  omega

private lemma ryserRowCap_balance_iff {r s n k : ℕ} (ρ : Fin k → ℕ)
    (L : Fin r → Fin s → Fin k) (a : Fin k → ℕ) :
    (∑ x ∈ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L), ryserRowCap r s n ρ L a x.1 =
        ∑ y ∈ Graph.ofBiadjMatrixRightFinset (auxRowAdj L), ryserRowCap r s n ρ L a y.1) ↔
      ∑ ℓ : Fin k, a ℓ + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ + r - n) = r * (n - s) := by
  rw [← auxRowLeft_univ, ← auxRowRight_univ, sum_auxRowLeft, sum_auxRowRight]
  simp_rw [ryserRowCap_inl, ryserRowCap_inr]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib,
    eq_comm]

private lemma ore_min_left_iff_ryserRowCond1 {r s n k : ℕ} (hr : r ≤ n) (ρ : Fin k → ℕ)
    (L : Fin r → Fin s → Fin k) (a : Fin k → ℕ) :
    (∀ A ⊆ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L),
      ∑ x ∈ A, ryserRowCap r s n ρ L a x.1 ≤
        ∑ y ∈ Graph.ofBiadjMatrixRightFinset (auxRowAdj L),
          min (ryserRowCap r s n ρ L a y.1)
            ((auxRowGraph L).betweenEdgeCount {y.1} (Subtype.val '' (A : Set V(auxRowGraph L))))) ↔
      RyserRowCond1 r s n ρ L a := by
  rw [ryserRowCond1_iff]
  have hrhs : ∀ I : Finset (Fin r),
      (∑ y ∈ Graph.ofBiadjMatrixRightFinset (auxRowAdj L),
        min (ryserRowCap r s n ρ L a y.1)
          ((auxRowGraph L).betweenEdgeCount {y.1}
            (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L))))) =
      (∑ ℓ ∈ overflowSet n r ρ L,
        min (a ℓ + (ρ ℓ - symbolOcc L ℓ) + r - n) (missingRowsForSym L I ℓ)) +
      ∑ ℓ ∈ (overflowSet n r ρ L)ᶜ, min (a ℓ) (missingRowsForSym L I ℓ) := by
    intro I
    rw [← auxRowRight_univ,
      sum_auxRowRight L Finset.univ (fun v ↦ min (ryserRowCap r s n ρ L a v)
        ((auxRowGraph L).betweenEdgeCount {v}
          (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L)))))]
    simp_rw [auxRowGraph_betweenEdgeCount_inr]
    rw [← Finset.sum_add_sum_compl (overflowSet n r ρ L)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
      (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
    · rw [ryserRowCap_inr_of_mem_overflowSet hr a hℓ]; rw [mem_overflowSet_iff] at hℓ
      congr 1; omega
    · rw [ryserRowCap_inr_of_notMem_overflowSet hr a (Finset.mem_compl.mp hℓ)]
  constructor
  · intro h I
    have hI := h (auxRowLeft L I) (auxRowLeft_subset_leftFinset L I)
    rw [sum_auxRowLeft, hrhs I] at hI; simpa [ryserRowCap_inl] using hI
  · intro h A hA
    obtain ⟨I, rfl⟩ := exists_eq_auxRowLeft_of_subset L hA
    rw [sum_auxRowLeft, hrhs I]; simpa [ryserRowCap_inl] using h I

private lemma ore_min_right_iff_ryserRowCond2 {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L) (a : Fin k → ℕ) :
    (∀ B ⊆ Graph.ofBiadjMatrixRightFinset (auxRowAdj L),
      ∑ y ∈ B, ryserRowCap r s n ρ L a y.1 ≤
        ∑ x ∈ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L),
          min (ryserRowCap r s n ρ L a x.1)
            ((auxRowGraph L).betweenEdgeCount {x.1} (Subtype.val '' (B : Set V(auxRowGraph L))))) ↔
      RyserRowCond2 r s n ρ L a := by
  rw [ryserRowCond2_iff]
  have hcast : ∀ K : Finset (Fin k),
      (∑ y ∈ auxRowRight L K, ryserRowCap r s n ρ L a y.1 ≤
        ∑ x ∈ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L),
          min (ryserRowCap r s n ρ L a x.1)
            ((auxRowGraph L).betweenEdgeCount {x.1}
              (Subtype.val '' (auxRowRight L K : Set V(auxRowGraph L))))) ↔
      ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
        (∑ i : Fin r, (min (n - s) (missingSymsInRow L K i) : ℤ)) -
          (∑ ℓ ∈ K, (a ℓ : ℤ)) + ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) := by
    intro K
    rw [sum_auxRowRight, ← auxRowLeft_univ,
      sum_auxRowLeft L Finset.univ (fun v ↦ min (ryserRowCap r s n ρ L a v)
        ((auxRowGraph L).betweenEdgeCount {v}
          (Subtype.val '' (auxRowRight L K : Set V(auxRowGraph L)))))]
    simp only [ryserRowCap_inl, auxRowGraph_betweenEdgeCount_inl]
    rw [← Int.ofNat_le, sum_ryserRowCap_right_int hr hL a K, Nat.cast_sum]
    have hmin : ∑ i : Fin r, ((min (n - s) (missingSymsInRow L K i) : ℕ) : ℤ) =
        ∑ i : Fin r, (min (n - s) (missingSymsInRow L K i) : ℤ) :=
      Finset.sum_congr rfl fun i _ ↦ by omega
    rw [hmin]; omega
  constructor
  · intro h K; exact (hcast K).mp (h (auxRowRight L K) (auxRowRight_subset_rightFinset L K))
  · intro h B hB; obtain ⟨K, rfl⟩ := exists_eq_auxRowRight_of_subset L hB; exact (hcast K).mpr (h K)

private lemma ore_sub_left_iff_ryserRowCond3 {r s n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L) (a : Fin k → ℕ)
    [DecidableEq V(auxRowGraph L)] :
    (∀ A ⊆ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L),
      ∑ y ∈ Graph.ofBiadjMatrixRightFinset (auxRowAdj L),
          (ryserRowCap r s n ρ L a y.1 -
            (auxRowGraph L).betweenEdgeCount {y.1}
              (Subtype.val ''
                ((Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) \ A : Finset V(auxRowGraph L)) :
                  Set V(auxRowGraph L)))) ≤
        ∑ x ∈ A, ryserRowCap r s n ρ L a x.1) ↔
      RyserRowCond3 r s n ρ L a := by
  rw [ryserRowCond3_iff]
  have hterm : ∀ I : Finset (Fin r),
      (∑ y ∈ Graph.ofBiadjMatrixRightFinset (auxRowAdj L),
          (ryserRowCap r s n ρ L a y.1 -
            (auxRowGraph L).betweenEdgeCount {y.1}
              (Subtype.val ''
                ((Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) \ auxRowLeft L I :
                  Finset V(auxRowGraph L)) : Set V(auxRowGraph L))))) =
        (∑ ℓ ∈ overflowSet n r ρ L, (a ℓ + ρ ℓ + missingRowsForSym L I ℓ - n)) +
          ∑ ℓ ∈ (overflowSet n r ρ L)ᶜ, (a ℓ - missingRowsForSym L Iᶜ ℓ) := by
    intro I
    rw [sdiff_auxRowLeft, ← auxRowRight_univ,
      sum_auxRowRight L Finset.univ (fun v ↦ ryserRowCap r s n ρ L a v -
        (auxRowGraph L).betweenEdgeCount {v}
          (Subtype.val '' (auxRowLeft L Iᶜ : Set V(auxRowGraph L))))]
    simp_rw [auxRowGraph_betweenEdgeCount_inr]
    rw [← Finset.sum_add_sum_compl (overflowSet n r ρ L)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
      (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
    · rw [ryserRowCap_inr]
      have hcomp := missingRowsForSym_add_compl hL.isLatinRectangle I ℓ
      simp only [Fintype.card_fin] at hcomp
      have hocc_r : symbolOcc L ℓ ≤ r := by
        simpa using symbolOcc_le_card_rows hL.isLatinRectangle ℓ
      have hocc_ρ := hL.symbolOcc_le_rho ℓ
      rw [mem_overflowSet_iff] at hℓ; omega
    · rw [ryserRowCap_inr_of_notMem_overflowSet hr a (Finset.mem_compl.mp hℓ)]
  constructor
  · intro h I
    have hI := h (auxRowLeft L I) (auxRowLeft_subset_leftFinset L I)
    rw [hterm I, sum_auxRowLeft] at hI; simpa [ryserRowCap_inl] using hI
  · intro h A hA
    obtain ⟨I, rfl⟩ := exists_eq_auxRowLeft_of_subset L hA
    rw [hterm I, sum_auxRowLeft]; simpa [ryserRowCap_inl] using h I

private lemma ore_sub_right_iff_ryserRowCond4 {r s n k : ℕ} (hr : r ≤ n) {ρ : Fin k → ℕ}
    {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L) (a : Fin k → ℕ)
    [DecidableEq V(auxRowGraph L)] :
    (∀ B ⊆ Graph.ofBiadjMatrixRightFinset (auxRowAdj L),
      ∑ x ∈ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L),
          (ryserRowCap r s n ρ L a x.1 -
            (auxRowGraph L).betweenEdgeCount {x.1}
              (Subtype.val ''
                ((Graph.ofBiadjMatrixRightFinset (auxRowAdj L) \ B : Finset V(auxRowGraph L)) :
                  Set V(auxRowGraph L)))) ≤
        ∑ y ∈ B, ryserRowCap r s n ρ L a y.1) ↔
      RyserRowCond4 r s n ρ L a := by
  rw [ryserRowCond4_iff]
  have hcast : ∀ K : Finset (Fin k),
      (∑ x ∈ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L),
          (ryserRowCap r s n ρ L a x.1 -
            (auxRowGraph L).betweenEdgeCount {x.1}
              (Subtype.val ''
                ((Graph.ofBiadjMatrixRightFinset (auxRowAdj L) \ auxRowRight L K :
                  Finset V(auxRowGraph L)) : Set V(auxRowGraph L)))) ≤
        ∑ y ∈ auxRowRight L K, ryserRowCap r s n ρ L a y.1) ↔
      (∑ i : Fin r, (((n - s) - missingSymsInRow L Kᶜ i : ℕ) : ℤ)) +
          ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) - (∑ ℓ ∈ K, (a ℓ : ℤ)) ≤
        ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) := by
    intro K
    rw [sdiff_auxRowRight, ← auxRowLeft_univ,
      sum_auxRowLeft L Finset.univ (fun v ↦ ryserRowCap r s n ρ L a v -
        (auxRowGraph L).betweenEdgeCount {v}
          (Subtype.val '' (auxRowRight L Kᶜ : Set V(auxRowGraph L)))), sum_auxRowRight]
    simp only [ryserRowCap_inl, auxRowGraph_betweenEdgeCount_inl]
    rw [← Int.ofNat_le, sum_ryserRowCap_right_int hr hL a K, Nat.cast_sum]
    omega
  constructor
  · intro h K; exact (hcast K).mp (h (auxRowRight L K) (auxRowRight_subset_rightFinset L K))
  · intro h B hB; obtain ⟨K, rfl⟩ := exists_eq_auxRowRight_of_subset L hB; exact (hcast K).mpr (h K)

private lemma ore_cut_left_iff_ryserRowCond5 {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L) (a : Fin k → ℕ)
    [DecidableEq V(auxRowGraph L)] :
    (∀ A ⊆ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L),
      ∀ B ⊆ Graph.ofBiadjMatrixRightFinset (auxRowAdj L),
        ∑ x ∈ A, ryserRowCap r s n ρ L a x.1 ≤
          ∑ y ∈ B, ryserRowCap r s n ρ L a y.1 +
            (auxRowGraph L).betweenEdgeCount (Subtype.val '' (A : Set V(auxRowGraph L)))
              (Subtype.val ''
                ((Graph.ofBiadjMatrixRightFinset (auxRowAdj L) \ B : Finset V(auxRowGraph L)) :
                  Set V(auxRowGraph L)))) ↔
      RyserRowCond5 r s n ρ L a := by
  rw [ryserRowCond5_iff]
  have hcast : ∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
      (∑ x ∈ auxRowLeft L I, ryserRowCap r s n ρ L a x.1 ≤
        ∑ y ∈ auxRowRight L K, ryserRowCap r s n ρ L a y.1 +
          (auxRowGraph L).betweenEdgeCount
            (Subtype.val '' (auxRowLeft L I : Set V(auxRowGraph L)))
            (Subtype.val ''
              ((Graph.ofBiadjMatrixRightFinset (auxRowAdj L) \ auxRowRight L K :
                Finset V(auxRowGraph L)) : Set V(auxRowGraph L)))) ↔
      (I.card : ℤ) * ((n : ℤ) - s) ≤
        (∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ)) +
          (∑ ℓ ∈ K, (a ℓ : ℤ)) + (missingSymsRows L I Kᶜ : ℤ) -
          ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) := by
    intro I K
    rw [sdiff_auxRowRight, sum_auxRowLeft, sum_auxRowRight, auxRowGraph_betweenEdgeCount,
      missingRowsSyms_eq_missingSymsRows]
    simp only [ryserRowCap_inl, Finset.sum_const, smul_eq_mul]
    rw [← Int.ofNat_le, Nat.cast_mul, Nat.cast_sub hs, Nat.cast_add,
      sum_ryserRowCap_right_int hr hL a K]
    omega
  constructor
  · intro h I K
    exact (hcast I K).mp (h (auxRowLeft L I) (auxRowLeft_subset_leftFinset L I)
      (auxRowRight L K) (auxRowRight_subset_rightFinset L K))
  · intro h A hA B hB
    obtain ⟨I, rfl⟩ := exists_eq_auxRowLeft_of_subset L hA
    obtain ⟨K, rfl⟩ := exists_eq_auxRowRight_of_subset L hB
    exact (hcast I K).mpr (h I K)

private lemma ore_cut_right_iff_ryserRowCond6 {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L) (a : Fin k → ℕ)
    [DecidableEq V(auxRowGraph L)] :
    (∀ B ⊆ Graph.ofBiadjMatrixRightFinset (auxRowAdj L),
      ∀ A ⊆ Graph.ofBiadjMatrixLeftFinset (auxRowAdj L),
        ∑ y ∈ B, ryserRowCap r s n ρ L a y.1 ≤
          ∑ x ∈ A, ryserRowCap r s n ρ L a x.1 +
            (auxRowGraph L).betweenEdgeCount
              (Subtype.val ''
                ((Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) \ A : Finset V(auxRowGraph L)) :
                  Set V(auxRowGraph L)))
              (Subtype.val '' (B : Set V(auxRowGraph L)))) ↔
      RyserRowCond6 r s n ρ L a := by
  rw [ryserRowCond6_iff]
  have hcast : ∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
      (∑ y ∈ auxRowRight L K, ryserRowCap r s n ρ L a y.1 ≤
        ∑ x ∈ auxRowLeft L I, ryserRowCap r s n ρ L a x.1 +
          (auxRowGraph L).betweenEdgeCount
            (Subtype.val ''
              ((Graph.ofBiadjMatrixLeftFinset (auxRowAdj L) \ auxRowLeft L I :
                Finset V(auxRowGraph L)) : Set V(auxRowGraph L)))
            (Subtype.val '' (auxRowRight L K : Set V(auxRowGraph L)))) ↔
      ∑ ℓ ∈ K ∩ overflowSet n r ρ L, ((ρ ℓ : ℤ) - symbolOcc L ℓ) ≤
        (I.card : ℤ) * ((n : ℤ) - s) +
          ((K ∩ overflowSet n r ρ L).card : ℤ) * ((n : ℤ) - r) +
          (missingRowsSyms L Iᶜ K : ℤ) - (∑ ℓ ∈ K, (a ℓ : ℤ)) := by
    intro I K
    rw [sdiff_auxRowLeft, sum_auxRowLeft, sum_auxRowRight, auxRowGraph_betweenEdgeCount]
    simp only [ryserRowCap_inl, Finset.sum_const, smul_eq_mul]
    rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs,
      sum_ryserRowCap_right_int hr hL a K]
    omega
  constructor
  · intro h I K
    exact (hcast I K).mp (h (auxRowRight L K) (auxRowRight_subset_rightFinset L K)
      (auxRowLeft L I) (auxRowLeft_subset_leftFinset L I))
  · intro h B hB A hA
    obtain ⟨I, rfl⟩ := exists_eq_auxRowLeft_of_subset L hA
    obtain ⟨K, rfl⟩ := exists_eq_auxRowRight_of_subset L hB
    exact (hcast I K).mpr (h I K)

/-- TFAE equivalence between `(auxRowGraph L).HasFFactor (fun v ↦ ryserRowCap r s n ρ L a v.1)`
and the six row conditions `RyserRowCond1`–`RyserRowCond6`, under the balance identity for `a`. -/
theorem tfae_hasFFactor_ryserRowCap {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L)
    {a : Fin k → ℕ}
    (hbal : ∑ ℓ : Fin k, a ℓ + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ + r - n) = r * (n - s)) :
    List.TFAE
      [(auxRowGraph L).HasFFactor (fun v ↦ ryserRowCap r s n ρ L a v.1),
       RyserRowCond1 r s n ρ L a, RyserRowCond2 r s n ρ L a, RyserRowCond3 r s n ρ L a,
       RyserRowCond4 r s n ρ L a, RyserRowCond5 r s n ρ L a, RyserRowCond6 r s n ρ L a] := by
  classical
  have hB := Graph.isBipartition_ofBiadjMatrix (auxRowAdj L)
  have : Finite E(auxRowGraph L) := (Graph.finite_edgeSet_ofBiadjMatrix (auxRowAdj L)).to_subtype
  have hbal' := (ryserRowCap_balance_iff ρ L a).mpr hbal
  tfae_have 1 ↔ 2 := by
    rw [hB.hasFFactor_iff_ore, and_iff_right hbal', ore_min_left_iff_ryserRowCond1 hr]
  tfae_have 1 ↔ 3 := by
    rw [hB.hasFFactor_iff_ore_min_right, and_iff_right hbal',
      ore_min_right_iff_ryserRowCond2 hr hs hL]
  tfae_have 1 ↔ 4 := by
    rw [hB.hasFFactor_iff_ore_sub_left, and_iff_right hbal', ore_sub_left_iff_ryserRowCond3 hr hL]
  tfae_have 1 ↔ 5 := by
    rw [hB.hasFFactor_iff_ore_sub_right, and_iff_right hbal',
      ore_sub_right_iff_ryserRowCond4 hr hL]
  tfae_have 1 ↔ 6 := by
    rw [hB.hasFFactor_iff_ore_cut_left, and_iff_right hbal',
      ore_cut_left_iff_ryserRowCond5 hr hs hL]
  tfae_have 1 ↔ 7 := by
    rw [hB.hasFFactor_iff_ore_cut_right, and_iff_right hbal',
      ore_cut_right_iff_ryserRowCond6 hr hs hL]
  tfae_finish

private lemma symbolOcc_transpose_eq {r s k : ℕ} (L : Fin r → Fin s → Fin k) (ℓ : Fin k) :
    symbolOcc (fun j i ↦ L i j) ℓ = symbolOcc L ℓ := by
  rw [symbolOcc_def, symbolOcc_def, subrectSymbolCount_def, subrectSymbolCount_def]
  exact Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hq).2⟩, rfl⟩)

private lemma overflowSet_transpose_eq {r s k : ℕ} (n t : ℕ) (ρ : Fin k → ℕ)
    (L : Fin r → Fin s → Fin k) :
    overflowSet n t ρ (fun j i ↦ L i j) = overflowSet n t ρ L := by
  ext ℓ; simp [mem_overflowSet_iff, symbolOcc_transpose_eq]

private lemma isRhoLatinRect_transpose {r s k : ℕ} {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k}
    (hL : IsRhoLatinRect ρ L) : IsRhoLatinRect ρ (fun j i ↦ L i j) := by
  rw [isRhoLatinRect_iff] at hL ⊢
  exact ⟨⟨hL.1.2, hL.1.1⟩, fun ℓ ↦ by rw [symbolOcc_transpose_eq]; exact hL.2 ℓ⟩

private lemma ryserRowCap_transpose_eq {r s n k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : ryserRowCap s r n ρ (fun j i ↦ L i j) b = ryserColCap r s n ρ L b := by
  funext v; rcases v with j | ℓ
  · rw [ryserRowCap_inl, ryserColCap_inl]
  · simp [ryserRowCap_inr, ryserColCap_inr, symbolOcc_transpose_eq]

/-- TFAE equivalence between `(auxColGraph L).HasFFactor (fun v ↦ ryserColCap r s n ρ L b v.1)`
and the six repaired column conditions `RyserColCond1`–`RyserColCond6`, under the balance identity
for `b`. -/
theorem tfae_hasFFactor_ryserColCap {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L)
    {b : Fin k → ℕ}
    (hbal : ∑ ℓ : Fin k, b ℓ + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ + s - n) = s * (n - r)) :
    List.TFAE
      [(auxColGraph L).HasFFactor (fun v ↦ ryserColCap r s n ρ L b v.1),
       RyserColCond1 r s n ρ L b, RyserColCond2 r s n ρ L b, RyserColCond3 r s n ρ L b,
       RyserColCond4 r s n ρ L b, RyserColCond5 r s n ρ L b, RyserColCond6 r s n ρ L b] := by
  let Lt : Fin s → Fin r → Fin k := fun j i ↦ L i j
  have hocc : ∀ ℓ, symbolOcc Lt ℓ = symbolOcc L ℓ := symbolOcc_transpose_eq L
  have hov : overflowSet n s ρ Lt = overflowSet n s ρ L := overflowSet_transpose_eq n s ρ L
  have hbalT : ∑ ℓ : Fin k, b ℓ + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc Lt ℓ + s - n) = s * (n - r) := by
    simpa [hocc] using hbal
  have htfae := tfae_hasFFactor_ryserRowCap hs hr (isRhoLatinRect_transpose hL) hbalT
  have hG : auxRowGraph Lt = auxColGraph L := congrArg Graph.ofBiadjMatrix
    (Matrix.ext fun j ℓ ↦ by simp [auxRowAdj_apply, auxColAdj_apply, Lt])
  have hcap : ryserRowCap s r n ρ Lt b = ryserColCap r s n ρ L b := ryserRowCap_transpose_eq ρ L b
  have hff : (auxRowGraph Lt).HasFFactor (fun v ↦ ryserRowCap s r n ρ Lt b v.1) =
      (auxColGraph L).HasFFactor (fun v ↦ ryserColCap r s n ρ L b v.1) := by
    rw [hcap]
    have hcongr : ∀ {G₁ G₂ : Graph (Fin s ⊕ Fin k) (Fin s × Fin k × ℕ)}, G₁ = G₂ →
        ∀ f : Fin s ⊕ Fin k → ℕ,
          G₁.HasFFactor (fun v ↦ f v.1) = G₂.HasFFactor (fun v ↦ f v.1) := by
      rintro G _ rfl _; rfl
    exact hcongr hG _
  have h1 : RyserRowCond1 s r n ρ Lt b = RyserColCond1 r s n ρ L b := by
    simp only [ryserRowCond1_def, ryserColCond1_def, hocc, hov]; rfl
  have h2 : RyserRowCond2 s r n ρ Lt b = RyserColCond2 r s n ρ L b := by
    simp only [ryserRowCond2_def, ryserColCond2_def, hocc, hov]; rfl
  have h3 : RyserRowCond3 s r n ρ Lt b = RyserColCond3 r s n ρ L b := by
    simp only [ryserRowCond3_def, ryserColCond3_def, hov]; rfl
  have h4 : RyserRowCond4 s r n ρ Lt b = RyserColCond4 r s n ρ L b := by
    simp only [ryserRowCond4_def, ryserColCond4_def, hocc, hov]; rfl
  have h5 : RyserRowCond5 s r n ρ Lt b = RyserColCond5 r s n ρ L b := by
    simp only [ryserRowCond5_def, ryserColCond5_def, hocc, hov]; rfl
  have h6 : RyserRowCond6 s r n ρ Lt b = RyserColCond6 r s n ρ L b := by
    simp only [ryserRowCond6_def, ryserColCond6_def, hocc, hov]; rfl
  rw [← hff, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  exact htfae

end OreEquivalences

/-! ### Section 4: Main Theorem 1.3 (`rhoryserthmfullversion`) -/

section MainTheorem

/-- Under `IsFitting r s n ρ L a b`, the six row conditions `RyserRowCond1`–`RyserRowCond6` are
mutually equivalent. -/
theorem tfae_ryserRowCond_of_isFitting {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L)
    {a b : Fin k → ℕ} (hfit : IsFitting r s n ρ L a b) :
    List.TFAE
      [RyserRowCond1 r s n ρ L a, RyserRowCond2 r s n ρ L a, RyserRowCond3 r s n ρ L a,
       RyserRowCond4 r s n ρ L a, RyserRowCond5 r s n ρ L a, RyserRowCond6 r s n ρ L a] := by
  have htfae := tfae_hasFFactor_ryserRowCap hr hs hL ((isFitting_iff_nat hr hs hL).mp hfit).1
  tfae_have 1 ↔ 2 := htfae.out 2 3
  tfae_have 1 ↔ 3 := htfae.out 2 4
  tfae_have 1 ↔ 4 := htfae.out 2 5
  tfae_have 1 ↔ 5 := htfae.out 2 6
  tfae_have 1 ↔ 6 := htfae.out 2 7
  tfae_finish

/-- Under `IsFitting r s n ρ L a b`, the six repaired column conditions
`RyserColCond1`–`RyserColCond6` are mutually equivalent. -/
theorem tfae_ryserColCond_of_isFitting {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L)
    {a b : Fin k → ℕ} (hfit : IsFitting r s n ρ L a b) :
    List.TFAE
      [RyserColCond1 r s n ρ L b, RyserColCond2 r s n ρ L b, RyserColCond3 r s n ρ L b,
       RyserColCond4 r s n ρ L b, RyserColCond5 r s n ρ L b, RyserColCond6 r s n ρ L b] := by
  have htfae := tfae_hasFFactor_ryserColCap hr hs hL ((isFitting_iff_nat hr hs hL).mp hfit).2.1
  tfae_have 1 ↔ 2 := htfae.out 2 3
  tfae_have 1 ↔ 3 := htfae.out 2 4
  tfae_have 1 ↔ 4 := htfae.out 2 5
  tfae_have 1 ↔ 5 := htfae.out 2 6
  tfae_have 1 ↔ 6 := htfae.out 2 7
  tfae_finish

/-- Under the row balance identity, `(auxRowGraph L).HasFFactor (fun v ↦ ryserRowCap ... v.1)` is
equivalent to `ryserRowCond i r s n ρ L a` for every `i : Fin 6`. -/
theorem hasFFactor_ryserRowCap_iff_ryserRowCond {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L)
    {a : Fin k → ℕ}
    (hbal : ∑ ℓ : Fin k, a ℓ + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ + r - n) = r * (n - s))
    (i : Fin 6) :
    (auxRowGraph L).HasFFactor (fun v ↦ ryserRowCap r s n ρ L a v.1) ↔
      ryserRowCond i r s n ρ L a := by
  have htfae := tfae_hasFFactor_ryserRowCap hr hs hL hbal
  fin_cases i
  · change _ ↔ ryserRowCond 0 r s n ρ L a; rw [ryserRowCond_zero]; exact htfae.out 1 2
  · change _ ↔ ryserRowCond 1 r s n ρ L a; rw [ryserRowCond_one]; exact htfae.out 1 3
  · change _ ↔ ryserRowCond 2 r s n ρ L a; rw [ryserRowCond_two]; exact htfae.out 1 4
  · change _ ↔ ryserRowCond 3 r s n ρ L a; rw [ryserRowCond_three]; exact htfae.out 1 5
  · change _ ↔ ryserRowCond 4 r s n ρ L a; rw [ryserRowCond_four]; exact htfae.out 1 6
  · change _ ↔ ryserRowCond 5 r s n ρ L a; rw [ryserRowCond_five]; exact htfae.out 1 7

/-- Under the column balance identity, `(auxColGraph L).HasFFactor (fun v ↦ ryserColCap ... v.1)`
is equivalent to `ryserColCond j r s n ρ L b` for every `j : Fin 6`. -/
theorem hasFFactor_ryserColCap_iff_ryserColCond {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L)
    {b : Fin k → ℕ}
    (hbal : ∑ ℓ : Fin k, b ℓ + ∑ ℓ : Fin k, (ρ ℓ - symbolOcc L ℓ + s - n) = s * (n - r))
    (j : Fin 6) :
    (auxColGraph L).HasFFactor (fun v ↦ ryserColCap r s n ρ L b v.1) ↔
      ryserColCond j r s n ρ L b := by
  have htfae := tfae_hasFFactor_ryserColCap hr hs hL hbal
  fin_cases j
  · change _ ↔ ryserColCond 0 r s n ρ L b; rw [ryserColCond_zero]; exact htfae.out 1 2
  · change _ ↔ ryserColCond 1 r s n ρ L b; rw [ryserColCond_one]; exact htfae.out 1 3
  · change _ ↔ ryserColCond 2 r s n ρ L b; rw [ryserColCond_two]; exact htfae.out 1 4
  · change _ ↔ ryserColCond 3 r s n ρ L b; rw [ryserColCond_three]; exact htfae.out 1 5
  · change _ ↔ ryserColCond 4 r s n ρ L b; rw [ryserColCond_four]; exact htfae.out 1 6
  · change _ ↔ ryserColCond 5 r s n ρ L b; rw [ryserColCond_five]; exact htfae.out 1 7

/-- Ryser's theorem for `ρ`-latin rectangles: an `r × s` `ρ`-latin rectangle `L` (with `r ≤ n`,
`s ≤ n` and valid multiplicity vector `ρ`) can be completed to an `n × n` `ρ`-latin square if and
only if there exists a fitting sequence `(a, b)` satisfying `ryserRowCond i` and `ryserColCond j`
for any chosen pair `i j : Fin 6` (using the repaired third column condition `RyserColCond3`). -/
theorem canCompleteRhoLatinFin_iff_ryser {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} (hρ : IsRhoMultiplicity n ρ)
    {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L) (i j : Fin 6) :
    CanCompleteRhoLatinFin hr hs ρ L ↔
      ∃ a b : Fin k → ℕ, IsFitting r s n ρ L a b ∧
        ryserRowCond i r s n ρ L a ∧ ryserColCond j r s n ρ L b := by
  rw [canCompleteRhoLatinFin_iff_hasAuxSubgraph hr hs hρ hL,
    hasAuxSubgraph_iff_exists_fitting_factors hr hs hL]
  refine exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun hfit ↦ ?_
  have hfit_nat := (isFitting_iff_nat hr hs hL).mp hfit
  exact and_congr
    (hasFFactor_ryserRowCap_iff_ryserRowCond hr hs hL hfit_nat.1 i)
    (hasFFactor_ryserColCap_iff_ryserColCond hr hs hL hfit_nat.2.1 j)

/-- Specialization of Ryser's theorem for `ρ`-latin rectangles to the first row and first column
(`min`-form) conditions. -/
theorem canCompleteRhoLatinFin_iff_ryser_cond1_1 {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n)
    {ρ : Fin k → ℕ} (hρ : IsRhoMultiplicity n ρ)
    {L : Fin r → Fin s → Fin k} (hL : IsRhoLatinRect ρ L) :
    CanCompleteRhoLatinFin hr hs ρ L ↔
      ∃ a b : Fin k → ℕ, IsFitting r s n ρ L a b ∧
        RyserRowCond1 r s n ρ L a ∧ RyserColCond1 r s n ρ L b := by
  simpa only [ryserRowCond_zero, ryserColCond_zero] using
    canCompleteRhoLatinFin_iff_ryser hr hs hρ hL 0 0

end MainTheorem

/-! ### Erratum Disproof for Unfiltered Third Column Sum and Non-Vacuity Witnesses -/

section ErratumAndWitnesses

/-- Unfiltered third column condition summing the first term over all `ℓ : Fin k` rather than
`ℓ ∈ overflowSet n s ρ L`. -/
def RyserColCond3Literal (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : Prop :=
  ∀ J : Finset (Fin s),
    (∑ ℓ : Fin k, (b ℓ + ρ ℓ + missingColsForSym L J ℓ - n)) +
      (∑ ℓ ∈ (overflowSet n s ρ L)ᶜ, (b ℓ - missingColsForSym L Jᶜ ℓ)) ≤ J.card * (n - r)

/-- Definitional unfolding of `RyserColCond3Literal`. -/
lemma ryserColCond3Literal_def (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond3Literal r s n ρ L b = (∀ J : Finset (Fin s),
      (∑ ℓ : Fin k, (b ℓ + ρ ℓ + missingColsForSym L J ℓ - n)) +
        (∑ ℓ ∈ (overflowSet n s ρ L)ᶜ, (b ℓ - missingColsForSym L Jᶜ ℓ)) ≤ J.card * (n - r)) :=
  (rfl)

/-- Characterization of `RyserColCond3Literal`. -/
@[simp, grind =]
lemma ryserColCond3Literal_iff (r s n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (L : Fin r → Fin s → Fin k)
    (b : Fin k → ℕ) : RyserColCond3Literal r s n ρ L b ↔ ∀ J : Finset (Fin s),
      (∑ ℓ : Fin k, (b ℓ + ρ ℓ + missingColsForSym L J ℓ - n)) +
        (∑ ℓ ∈ (overflowSet n s ρ L)ᶜ, (b ℓ - missingColsForSym L Jᶜ ℓ)) ≤ J.card * (n - r) := by
  exact Iff.rfl

/-- Erratum disproof for the unfiltered third column sum: `witnessRectFinFour` is a valid
completable `1 × 1` `1`-latin rectangle of order `2` on `Fin 4` symbols, yet for every fitting
sequence `(a, b)`, `RyserColCond3Literal` fails at `J = Finset.univ`. -/
theorem not_ryserColCond3Literal_witnessRectFinFour :
    IsRhoMultiplicity 2 (fun _ : Fin 4 ↦ 1) ∧
      IsRhoLatinRect (fun _ : Fin 4 ↦ 1) witnessRectFinFour ∧
      CanCompleteRhoLatinFin (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
        (fun _ : Fin 4 ↦ 1) witnessRectFinFour ∧
      ∀ a b : Fin 4 → ℕ,
        IsFitting 1 1 2 (fun _ : Fin 4 ↦ 1) witnessRectFinFour a b →
          ¬ RyserColCond3Literal 1 1 2 (fun _ : Fin 4 ↦ 1) witnessRectFinFour b := by
  refine ⟨isRhoMultiplicity_one_finFour, isRhoLatinRect_witnessRectFinFour,
    canCompleteRhoLatinFin_witnessRectFinFour, ?_⟩
  intro a b hfit hlit
  have hfit_nat := (isFitting_iff_nat (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
    isRhoLatinRect_witnessRectFinFour).mp hfit
  have hocc0 : symbolOcc witnessRectFinFour 0 = 1 := by decide
  have hocc1 : symbolOcc witnessRectFinFour 1 = 0 := by decide
  have hocc2 : symbolOcc witnessRectFinFour 2 = 0 := by decide
  have hocc3 : symbolOcc witnessRectFinFour 3 = 0 := by decide
  have hb_sum : b 0 + b 1 + b 2 + b 3 = 1 := by
    have h := hfit_nat.2.1
    rw [Fin.sum_univ_four, Fin.sum_univ_four, hocc0, hocc1, hocc2, hocc3] at h; omega
  have hb0 : b 0 = 0 := by have h := hfit_nat.2.2 0; rw [hocc0] at h; omega
  have hJ := (ryserColCond3Literal_iff 1 1 2 (fun _ : Fin 4 ↦ 1) witnessRectFinFour b).mp hlit
    Finset.univ
  have hov : (overflowSet 2 1 (fun _ : Fin 4 ↦ 1) witnessRectFinFour)ᶜ = Finset.univ := by decide
  have hmc0 : missingColsForSym witnessRectFinFour Finset.univ 0 = 0 := by decide
  have hmc1 : missingColsForSym witnessRectFinFour Finset.univ 1 = 1 := by decide
  have hmc2 : missingColsForSym witnessRectFinFour Finset.univ 2 = 1 := by decide
  have hmc3 : missingColsForSym witnessRectFinFour Finset.univ 3 = 1 := by decide
  have hmcc : ∀ ℓ : Fin 4, missingColsForSym witnessRectFinFour Finset.univᶜ ℓ = 0 := fun ℓ ↦ by
    fin_cases ℓ <;> decide
  rw [hov, Fin.sum_univ_four, Fin.sum_univ_four, hmc0, hmc1, hmc2, hmc3,
    hmcc 0, hmcc 1, hmcc 2, hmcc 3] at hJ
  simp only [Finset.card_univ, Fintype.card_fin] at hJ
  omega

/-- Positive witness (empty overflow): `witnessRectFinFour` satisfies `IsFitting`, `RyserRowCond1`,
repaired `RyserColCond3`, and `CanCompleteRhoLatinFin` with `a = ![0, 1, 0, 0]` and
`b = ![0, 0, 1, 0]`. -/
theorem ryser_witness_witnessRectFinFour :
    IsFitting 1 1 2 (fun _ : Fin 4 ↦ 1) witnessRectFinFour ![0, 1, 0, 0] ![0, 0, 1, 0] ∧
      RyserRowCond1 1 1 2 (fun _ : Fin 4 ↦ 1) witnessRectFinFour ![0, 1, 0, 0] ∧
      RyserColCond3 1 1 2 (fun _ : Fin 4 ↦ 1) witnessRectFinFour ![0, 0, 1, 0] ∧
      CanCompleteRhoLatinFin (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
        (fun _ : Fin 4 ↦ 1) witnessRectFinFour := by
  refine ⟨isFitting_witnessRectFinFour, ?_, ?_, canCompleteRhoLatinFin_witnessRectFinFour⟩
  · rw [ryserRowCond1_iff]; decide
  · rw [ryserColCond3_iff]; decide

/-- Positive witness (nonempty overflow `{0}`): the `1 × 1` rectangle `fun _ _ ↦ 1` with
multiplicity `![2, 1, 1]` on `Fin 3` satisfies nonempty `overflowSet`, `IsFitting`,
`RyserRowCond1`, repaired `RyserColCond3`, and `CanCompleteRhoLatinFin`. -/
theorem ryser_witness_nonempty_overflowSet_finThree :
    let ρ : Fin 3 → ℕ := ![2, 1, 1]
    let L : Fin 1 → Fin 1 → Fin 3 := fun _ _ ↦ 1
    (0 : Fin 3) ∈ overflowSet 2 1 ρ L ∧
      IsFitting 1 1 2 ρ L (fun _ ↦ 0) (fun _ ↦ 0) ∧
      RyserRowCond1 1 1 2 ρ L (fun _ ↦ 0) ∧
      RyserColCond3 1 1 2 ρ L (fun _ ↦ 0) ∧
      CanCompleteRhoLatinFin (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) ρ L := by
  intro ρ L
  obtain ⟨_, _, hov, hfit, hcan⟩ := nonempty_overflowSet_and_fitting_finThree
  exact ⟨hov, hfit, by rw [ryserRowCond1_iff]; decide, by rw [ryserColCond3_iff]; decide, hcan⟩

/-- Negative separation witness: the `2 × 2` rectangle `![![0, 1], ![2, 3]]` with multiplicity
`![3, 3, 1, 1, 1]` on `Fin 5` (`n = 3`) satisfies Ryser's inequality for every symbol and admits
the fitting sequence `(0, 0)`, yet fails `RyserRowCond1` (since symbols `0` and `1` both belong to
`overflowSet` and both already occur in row `0`) and therefore cannot complete to a `3 × 3`
`ρ`-latin square. -/
theorem ryser_negative_witness_finFive :
    let ρ : Fin 5 → ℕ := ![3, 3, 1, 1, 1]
    let L : Fin 2 → Fin 2 → Fin 5 := ![![0, 1], ![2, 3]]
    IsRhoMultiplicity 3 ρ ∧
      IsRhoLatinRect ρ L ∧
      (∀ ℓ : Fin 5, 2 + 2 + ρ ℓ ≤ symbolOcc L ℓ + 2 * 3) ∧
      IsFitting 2 2 3 ρ L (fun _ ↦ 0) (fun _ ↦ 0) ∧
      ¬ RyserRowCond1 2 2 3 ρ L (fun _ ↦ 0) ∧
      ¬ CanCompleteRhoLatinFin (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) ρ L := by
  intro ρ L
  have hρ : IsRhoMultiplicity 3 ρ := by rw [isRhoMultiplicity_iff]; decide
  have hL : IsRhoLatinRect ρ L := by
    rw [isRhoLatinRect_iff]; exact ⟨⟨by decide, by decide⟩, by decide⟩
  have hryser : ∀ ℓ : Fin 5, 2 + 2 + ρ ℓ ≤ symbolOcc L ℓ + 2 * 3 := by decide
  have hfit0 : IsFitting 2 2 3 ρ L (fun _ ↦ 0) (fun _ ↦ 0) := by rw [isFitting_iff]; decide
  have hnot1 : ¬ RyserRowCond1 2 2 3 ρ L (fun _ ↦ 0) := by rw [ryserRowCond1_iff]; decide
  refine ⟨hρ, hL, hryser, hfit0, hnot1, ?_⟩
  rw [canCompleteRhoLatinFin_iff_ryser_cond1_1 (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) hρ hL]
  rintro ⟨a, b, hfit, hcond1, _⟩
  have hfit_nat := (isFitting_iff_nat (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) hL).mp hfit
  have hsum_over : ∑ ℓ : Fin 5, (ρ ℓ - symbolOcc L ℓ + 2 - 3) = 2 := by decide
  have ha_sum : ∑ ℓ : Fin 5, a ℓ = 0 := by have h := hfit_nat.1; rw [hsum_over] at h; omega
  have ha_zero : a = fun _ ↦ 0 := funext fun ℓ ↦
    Finset.sum_eq_zero_iff.mp ha_sum ℓ (Finset.mem_univ ℓ)
  exact hnot1 (ha_zero ▸ hcond1)

end ErratumAndWitnesses

end Papers.arxiv_2201_04793
