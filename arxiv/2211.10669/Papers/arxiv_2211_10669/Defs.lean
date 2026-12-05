module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Shrivastava, "Littlewood-Richardson
   coefficients as a signed sum of Kostka numbers", arXiv:2211.10669,
   https://arxiv.org/abs/2211.10669. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.DominanceKostka
public import PaperLib.Combinatorics.Young.SemistandardRows
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Data.Fin.StrictAnti
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HallInner

/-!
# Preliminaries, Notation, Weyl Chamber Sorting, and Cauchy's Identity (`arXiv:2211.10669`, §§1–2)

This module formalizes the foundational definitions, carriers, and preliminary identities from
Sections 1 and 2 of Sagar Shrivastava, *"Littlewood-Richardson coefficients as a signed sum of
Kostka numbers"* (`arXiv:2211.10669`):

1. **Staircase vector `ρ` and beta-numbers**: `staircaseVec N j = N - 1 - j` and its identification
   with `YoungDiagram.betaNumber N j = μ.rowLen j + staircaseVec N j`.
2. **Stabilizer $G(\xi)$ and permutation-orbit reindexing**: `tupleStabilizer ξ` for a tuple
   `ξ : Fin N → α` under right-composition by `Equiv.Perm (Fin N)`, and the bijection
   `quotientStabilizerEquivOrbit` between left cosets `S_N / G(ξ)` and the set of distinct
   rearrangements of `ξ`.
3. **Positive Weyl chamber sorting**: for an exponent tuple `β : Fin N → ℕ`, the sorting permutation
   `weylChamberPerm β = Tuple.sortDesc β`, the shifted dominant Young diagram
   `weylChamberDiagram β` of row lengths `β (weylChamberPerm β i) - (N - 1 - i)` when `β` has
   distinct entries, the signed Schur polynomial `signedWeylSchur N R β`, and the bialternant
   identity `signedWeylSchur_mul_alternant_staircase`:
   `signedWeylSchur N R β * alternant (Fin N) R (staircaseVec N) = alternant (Fin N) R β`.
4. **Section 2 preliminaries**:
   - The worked example $K_{(5,3,2),(4,3,3)} = 2$ (`kostkaNumber_532_433_eq_two`) together with
     its two explicit semistandard Young tableaux (`ssyt532_433_first`, `ssyt532_433_second`).
   - Littlewood–Richardson coefficients via Schur polynomial multiplication
     (`schurPoly_mul_eq_sum_lr`) and via the Hall inner product
     $c_{\lambda \mu}^\nu = \langle S_\lambda S_\mu, S_\nu \rangle$ (`lrCoeff_eq_hallInner`).
   - Expansion of complete homogeneous symmetric polynomials $H_\mu = \sum_\lambda K_{\lambda \mu}
     S_\lambda$ (`hsymmPart_eq_sum_kostka_schurPoly`) and their generating series
     (`generatingSeries_hsymm`).
   - **Cauchy's Identity** (`cauchy_identity_degree`, `cauchy_identity_powerSeries`).

## Main declarations

- `Papers.arxiv_2211_10669.staircaseVec`
- `Papers.arxiv_2211_10669.tupleStabilizer`
- `Papers.arxiv_2211_10669.weylChamberPerm`
- `Papers.arxiv_2211_10669.weylChamberDiagram`
- `Papers.arxiv_2211_10669.signedWeylSchur`
- `Papers.arxiv_2211_10669.signedWeylSchur_mul_alternant_staircase`
- `Papers.arxiv_2211_10669.lrCoeff_eq_hallInner`
- `Papers.arxiv_2211_10669.cauchy_identity_degree`
- `Papers.arxiv_2211_10669.cauchy_identity_powerSeries`
- `Papers.arxiv_2211_10669.kostkaNumber_532_433_eq_two`
-/

public section

namespace Papers.arxiv_2211_10669

open Finset MvPolynomial TauCeti YoungDiagram

/-! ### Staircase vector `ρ` and beta-numbers -/

/-- The staircase vector `ρ = (N - 1, N - 2, ..., 0)` on `Fin N`, representing the half-sum of
positive roots shifted to the non-negative character lattice (`main.tex:104, 140`). -/
def staircaseVec (N : ℕ) (j : Fin N) : ℕ :=
  N - 1 - (j : ℕ)

/-- Unfolding lemma for `staircaseVec`. -/
theorem staircaseVec_def (N : ℕ) :
    staircaseVec N = fun j : Fin N => N - 1 - (j : ℕ) := by
  rfl

/-- Coordinate evaluation of `staircaseVec`. -/
@[simp, grind =]
theorem staircaseVec_apply (N : ℕ) (j : Fin N) :
    staircaseVec N j = N - 1 - (j : ℕ) := by
  rfl

/-- The staircase vector `staircaseVec N` is strictly decreasing. -/
theorem strictAnti_staircaseVec (N : ℕ) : StrictAnti (staircaseVec N) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hlt : (i : ℕ) < (j : ℕ) := hij
  simp only [staircaseVec_apply]
  omega

/-- The staircase vector `staircaseVec N` has pairwise distinct entries. -/
theorem injective_staircaseVec (N : ℕ) : Function.Injective (staircaseVec N) :=
  (strictAnti_staircaseVec N).injective

/-- For any Young diagram `μ`, its `j`-th `N`-beta-number is `μ.rowLen j + staircaseVec N j`. -/
@[simp, grind =]
theorem betaNumber_eq_rowLen_add_staircaseVec (μ : YoungDiagram) (N : ℕ) (j : Fin N) :
    μ.betaNumber N j = μ.rowLen j + staircaseVec N j := by
  rw [YoungDiagram.betaNumber_def, staircaseVec_apply]

/-- Shifted weight tuple `λ + k + ρ` on `Fin N` for a Young diagram `lam` and an exponent vector
`k : Fin N → ℕ` (`main.tex:102, 243, 252`). -/
def shiftedTuple (N : ℕ) (lam : YoungDiagram) (k : Fin N → ℕ) (j : Fin N) : ℕ :=
  lam.rowLen j + k j + staircaseVec N j

/-- Unfolding lemma for `shiftedTuple`. -/
theorem shiftedTuple_def (N : ℕ) (lam : YoungDiagram) (k : Fin N → ℕ) :
    shiftedTuple N lam k = fun j : Fin N => lam.rowLen j + k j + staircaseVec N j := by
  rfl

/-- Coordinate evaluation of `shiftedTuple`. -/
@[simp, grind =]
theorem shiftedTuple_apply (N : ℕ) (lam : YoungDiagram) (k : Fin N → ℕ) (j : Fin N) :
    shiftedTuple N lam k j = lam.rowLen j + k j + staircaseVec N j := by
  rfl

/-- Rewriting `shiftedTuple N lam k j` in terms of `lam.betaNumber N j + k j`. -/
theorem shiftedTuple_eq_betaNumber_add (N : ℕ) (lam : YoungDiagram) (k : Fin N → ℕ) (j : Fin N) :
    shiftedTuple N lam k j = lam.betaNumber N j + k j := by
  simp only [shiftedTuple_apply, betaNumber_def, staircaseVec_apply]
  omega

/-! ### Stabilizer $G(\xi)$ and coset-orbit reindexing (`main.tex:104, 247`) -/

/-- Left action of `σ : Equiv.Perm (Fin N)` on tuples `ξ : Fin N → α` by `(σ • ξ) j = ξ (σ⁻¹ j)`. -/
def permActTuple {N : ℕ} {α : Type*} (σ : Equiv.Perm (Fin N)) (ξ : Fin N → α) : Fin N → α :=
  ξ ∘ σ.symm

/-- Unfolding lemma for `permActTuple`. -/
theorem permActTuple_def {N : ℕ} {α : Type*} (σ : Equiv.Perm (Fin N)) (ξ : Fin N → α) :
    permActTuple σ ξ = ξ ∘ σ.symm := by
  rfl

/-- Coordinate evaluation of `permActTuple`. -/
@[simp, grind =]
theorem permActTuple_apply {N : ℕ} {α : Type*} (σ : Equiv.Perm (Fin N)) (ξ : Fin N → α)
    (j : Fin N) :
    permActTuple σ ξ j = ξ (σ.symm j) := by
  rfl

@[simp]
theorem permActTuple_one {N : ℕ} {α : Type*} (ξ : Fin N → α) :
    permActTuple (1 : Equiv.Perm (Fin N)) ξ = ξ := by
  rfl

@[simp]
theorem permActTuple_mul {N : ℕ} {α : Type*} (σ τ : Equiv.Perm (Fin N)) (ξ : Fin N → α) :
    permActTuple (σ * τ) ξ = permActTuple σ (permActTuple τ ξ) := by
  rfl

/-- The stabilizer subgroup $G(\xi) = \{\sigma \in S_N \mid \sigma(\xi) = \xi\}$ of a tuple
`ξ : Fin N → α` under permutation of coordinates (`main.tex:104, 247`). -/
def tupleStabilizer {N : ℕ} {α : Type*} (ξ : Fin N → α) : Subgroup (Equiv.Perm (Fin N)) where
  carrier := {σ : Equiv.Perm (Fin N) | permActTuple σ ξ = ξ}
  one_mem' := by simp
  mul_mem' {σ τ} hσ hτ := by
    change permActTuple (σ * τ) ξ = ξ
    rw [permActTuple_mul, hτ, hσ]
  inv_mem' {σ} hσ := by
    change permActTuple σ⁻¹ ξ = ξ
    have h := congrArg (permActTuple σ⁻¹) hσ
    simpa [← permActTuple_mul] using h.symm

/-- Membership in `tupleStabilizer ξ` means `permActTuple σ ξ = ξ`. -/
@[simp, grind =]
theorem mem_tupleStabilizer_iff {N : ℕ} {α : Type*} {ξ : Fin N → α}
    {σ : Equiv.Perm (Fin N)} :
    σ ∈ tupleStabilizer ξ ↔ permActTuple σ ξ = ξ :=
  Iff.rfl

/-- Two permutations lie in the same left coset of `tupleStabilizer ξ` if and only if they yield
the same permuted tuple `permActTuple σ ξ = permActTuple τ ξ`. -/
theorem leftCoset_tupleStabilizer_eq_iff {N : ℕ} {α : Type*} (ξ : Fin N → α)
    (σ τ : Equiv.Perm (Fin N)) :
    (σ : Equiv.Perm (Fin N) ⧸ tupleStabilizer ξ) = τ ↔
      permActTuple σ ξ = permActTuple τ ξ := by
  rw [QuotientGroup.eq, mem_tupleStabilizer_iff]
  constructor
  · intro h
    have h1 := congrArg (permActTuple σ) h
    simpa [← permActTuple_mul] using h1.symm
  · intro h
    have h1 := congrArg (permActTuple σ⁻¹) h
    simpa [← permActTuple_mul] using h1.symm

/-- Well-defined action of a left coset `q : S_N / G(ξ)` on the tuple `ξ` (`main.tex:102, 247`). -/
def cosetActTuple {N : ℕ} {α : Type*} (ξ : Fin N → α)
    (q : Equiv.Perm (Fin N) ⧸ tupleStabilizer ξ) : Fin N → α :=
  Quotient.liftOn' q (fun σ => permActTuple σ ξ) fun σ τ h => by
    have hq : (σ : Equiv.Perm (Fin N) ⧸ tupleStabilizer ξ) = τ := Quotient.sound' h
    exact (leftCoset_tupleStabilizer_eq_iff ξ σ τ).mp hq

/-- Unfolding `cosetActTuple` on a permutation representative `σ : Equiv.Perm (Fin N)`. -/
@[simp, grind =]
theorem cosetActTuple_mk {N : ℕ} {α : Type*} (ξ : Fin N → α) (σ : Equiv.Perm (Fin N)) :
    cosetActTuple ξ (σ : Equiv.Perm (Fin N) ⧸ tupleStabilizer ξ) = permActTuple σ ξ := by
  rfl

/-- The coset map `cosetActTuple ξ` is injective on `S_N / G(ξ)` (no double counting,
`main.tex:247`). -/
theorem cosetActTuple_injective {N : ℕ} {α : Type*} (ξ : Fin N → α) :
    Function.Injective (cosetActTuple ξ) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.inductionOn' with | h σ =>
  induction q₂ using Quotient.inductionOn' with | h τ =>
  exact (leftCoset_tupleStabilizer_eq_iff ξ σ τ).mpr h

/-! ### Positive Weyl chamber sorting and signed Schur terms (`main.tex:104, 252–255`) -/

/-- The unique permutation `η ∈ S_N` sorting a tuple `β : Fin N → ℕ` into decreasing order
(`main.tex:104, 252`). -/
def weylChamberPerm {N : ℕ} (β : Fin N → ℕ) : Equiv.Perm (Fin N) :=
  Tuple.sortDesc β

/-- Unfolding lemma for `weylChamberPerm`. -/
theorem weylChamberPerm_def {N : ℕ} (β : Fin N → ℕ) :
    weylChamberPerm β = Tuple.sortDesc β := by
  rfl

/-- When `β : Fin N → ℕ` has pairwise distinct entries, `β ∘ weylChamberPerm β` is strictly
decreasing. -/
theorem strictAnti_comp_weylChamberPerm {N : ℕ} {β : Fin N → ℕ}
    (hβ : Function.Injective β) :
    StrictAnti (β ∘ weylChamberPerm β) :=
  hβ.strictAnti_sortDesc

/-- Uniqueness of the permutation bringing an injective tuple `β` into the positive Weyl chamber
(`main.tex:104, 252`). -/
theorem eq_weylChamberPerm_of_strictAnti {N : ℕ} {β : Fin N → ℕ}
    (hβ : Function.Injective β) {η : Equiv.Perm (Fin N)} (hη : StrictAnti (β ∘ η)) :
    η = weylChamberPerm β :=
  StrictAnti.perm_eq hη (strictAnti_comp_weylChamberPerm hβ)

/-- For an injective tuple `β : Fin N → ℕ`, every sorted coordinate `β (weylChamberPerm β i)` is
at least `staircaseVec N i = N - 1 - i`. -/
theorem staircaseVec_le_comp_weylChamberPerm {N : ℕ} {β : Fin N → ℕ}
    (hβ : Function.Injective β) (i : Fin N) :
    staircaseVec N i ≤ β (weylChamberPerm β i) := by
  have hlast : (i : ℕ) < N := i.isLt
  let last : Fin N := ⟨N - 1, by omega⟩
  have hle : i ≤ last := by
    simp only [Fin.le_def, last]
    omega
  have hgap := (strictAnti_comp_weylChamberPerm hβ).add_sub_le_nat hle
  simp only [Function.comp_apply, staircaseVec_apply, last] at hgap ⊢
  omega

/-- For an injective tuple `β : Fin N → ℕ`, the shifted sorted tuple
`i ↦ β (weylChamberPerm β i) - staircaseVec N i` (`η(β) - ρ`) is antitone. -/
theorem antitone_weylChamberShifted {N : ℕ} {β : Fin N → ℕ}
    (hβ : Function.Injective β) :
    Antitone (fun i : Fin N => β (weylChamberPerm β i) - staircaseVec N i) := by
  intro i j hij
  have hgap := (strictAnti_comp_weylChamberPerm hβ).add_sub_le_nat hij
  have hi := staircaseVec_le_comp_weylChamberPerm hβ i
  have hj := staircaseVec_le_comp_weylChamberPerm hβ j
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  have hjlt : (j : ℕ) < N := j.isLt
  simp only [Function.comp_apply, staircaseVec_apply] at hgap hi hj ⊢
  omega

/-- The dominant weight (Young diagram with at most `N` rows) `η(β) - ρ` obtained by sorting an
injective tuple `β : Fin N → ℕ` into the positive Weyl chamber and subtracting `ρ`
(`main.tex:102, 252`). When `β` is not injective, defaults to `⊥`. -/
def weylChamberDiagram {N : ℕ} (β : Fin N → ℕ) : YoungDiagram :=
  if hβ : Function.Injective β then
    YoungDiagram.ofRowLensFin (fun i : Fin N => β (weylChamberPerm β i) - staircaseVec N i)
      (antitone_weylChamberShifted hβ)
  else
    ⊥

/-- Row lengths of `weylChamberDiagram β` for `i : Fin N` when `β` is injective. -/
@[simp]
theorem rowLen_weylChamberDiagram {N : ℕ} {β : Fin N → ℕ}
    (hβ : Function.Injective β) (i : Fin N) :
    (weylChamberDiagram β).rowLen i = β (weylChamberPerm β i) - staircaseVec N i := by
  simp [weylChamberDiagram, hβ]

/-- `weylChamberDiagram β` has at most `N` rows. -/
theorem colLen_zero_weylChamberDiagram_le {N : ℕ} (β : Fin N → ℕ) :
    (weylChamberDiagram β).colLen 0 ≤ N := by
  rw [weylChamberDiagram]
  split_ifs with hβ
  · exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  · simp

/-- The `N`-beta-numbers of `weylChamberDiagram β` recover `β ∘ weylChamberPerm β` when `β` is
injective. -/
theorem betaNumber_weylChamberDiagram {N : ℕ} {β : Fin N → ℕ}
    (hβ : Function.Injective β) (i : Fin N) :
    (weylChamberDiagram β).betaNumber N i = β (weylChamberPerm β i) := by
  rw [betaNumber_eq_rowLen_add_staircaseVec, rowLen_weylChamberDiagram hβ,
    Nat.sub_add_cancel (staircaseVec_le_comp_weylChamberPerm hβ i)]

/-- The signed Schur polynomial `(-1)^η S_{η(β) - ρ}(x)` in `MvPolynomial (Fin N) R` associated
with an exponent vector `β : Fin N → ℕ` (`main.tex:252–255`): vanishes if `β` has a repeated
entry, and equals `Perm.sign (weylChamberPerm β) • diagramSchurPoly N R (weylChamberDiagram β)`
when `β` is injective. -/
noncomputable def signedWeylSchur (N : ℕ) (R : Type*) [CommRing R] (β : Fin N → ℕ) :
    MvPolynomial (Fin N) R :=
  if Function.Injective β then
    Equiv.Perm.sign (weylChamberPerm β) • diagramSchurPoly N R (weylChamberDiagram β)
  else
    0

/-- Unfolding `signedWeylSchur` when `β` is injective. -/
theorem signedWeylSchur_of_injective {N : ℕ} {R : Type*} [CommRing R] {β : Fin N → ℕ}
    (hβ : Function.Injective β) :
    signedWeylSchur N R β =
      Equiv.Perm.sign (weylChamberPerm β) • diagramSchurPoly N R (weylChamberDiagram β) := by
  simp [signedWeylSchur, hβ]

/-- Vanishing of `signedWeylSchur` when `β` has a repeated entry (`main.tex:252`). -/
theorem signedWeylSchur_of_not_injective {N : ℕ} {R : Type*} [CommRing R] {β : Fin N → ℕ}
    (hβ : ¬ Function.Injective β) :
    signedWeylSchur N R β = 0 := by
  simp [signedWeylSchur, hβ]

/-- **Bialternant identity for `signedWeylSchur` (`main.tex:252–255`)**:
for any exponent tuple `β : Fin N → ℕ`, multiplying `signedWeylSchur N R β` by the Vandermonde
denominator `alternant (Fin N) R (staircaseVec N)` yields `alternant (Fin N) R β`. -/
theorem signedWeylSchur_mul_alternant_staircase (N : ℕ) (R : Type*) [CommRing R]
    (β : Fin N → ℕ) :
    signedWeylSchur N R β * alternant (Fin N) R (staircaseVec N) =
      alternant (Fin N) R β := by
  by_cases hβ : Function.Injective β
  · rw [signedWeylSchur_of_injective hβ, smul_mul_assoc,
      staircaseVec_def, diagramSchurPoly_mul_alternant N (weylChamberDiagram β)
        (colLen_zero_weylChamberDiagram_le β)]
    have hbeta : (fun j : Fin N => (weylChamberDiagram β).betaNumber N j) =
        β ∘ weylChamberPerm β :=
      funext (betaNumber_weylChamberDiagram hβ)
    rw [hbeta, alternant_comp_perm, smul_smul, Int.units_mul_self, one_smul]
  · rw [signedWeylSchur_of_not_injective hβ, zero_mul, alternant_eq_zero_of_not_injective hβ]

/-! ### Section 2 Identities: LR Coefficients, Hall Inner Product, Complete Symmetric Polynomials,
and Cauchy's Identity (`main.tex:140–166`) -/

/-- **Bialternant formula for Schur polynomials (`main.tex:140`)**:
`S_λ(x) · det(x_i^{N - 1 - j}) = det(x_i^{λ_j + N - 1 - j})`. -/
theorem schur_bialternant_identity (N : ℕ) (R : Type*) [CommRing R] (lam : YoungDiagram)
    (hlam : lam.colLen 0 ≤ N) :
    diagramSchurPoly N R lam * alternant (Fin N) R (staircaseVec N) =
      alternant (Fin N) R (fun j : Fin N => lam.rowLen j + staircaseVec N j) := by
  simpa only [staircaseVec_def, YoungDiagram.betaNumber_def] using
    diagramSchurPoly_mul_alternant (R := R) N lam hlam

/-- **Littlewood–Richardson expansion of a product of Schur polynomials (`main.tex:79, 146`)**. -/
theorem schurPoly_mul_eq_sum_lr {R : Type*} [CommSemiring R] (σ : Type*) [Fintype σ]
    {a b : ℕ} (lam : a.Partition) (mu : b.Partition) :
    schurPoly σ R lam * schurPoly σ R mu =
      ∑ nu : (a + b).Partition, littlewoodRichardsonCoeff lam mu nu • schurPoly σ R nu :=
  schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff σ lam mu

/-- **Littlewood–Richardson coefficients via the Hall inner product (`main.tex:150`)**:
$c_{\lambda \mu}^\nu = \langle S_\lambda S_\mu, S_\nu \rangle$ on the symmetric homogeneous
submodule in $N$ variables when $\ell(\nu) \le N$. -/
theorem lrCoeff_eq_hallInner {R : Type*} [CommRing R] (σ : Type*) [Fintype σ]
    {a b : ℕ} (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition)
    (hnu : nu.parts.card ≤ Fintype.card σ) :
    hallInner σ R (a + b)
      ⟨schurPoly σ R lam * schurPoly σ R mu, by
        rw [schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff]
        exact Submodule.sum_mem _ fun γ _ => by
          rw [← Nat.cast_smul_eq_nsmul R]
          exact Submodule.smul_mem _ _ (schurPoly_mem_symmetricHomogeneousSubmodule γ)⟩
      ⟨schurPoly σ R nu, schurPoly_mem_symmetricHomogeneousSubmodule nu⟩ =
      (littlewoodRichardsonCoeff lam mu nu : R) := by
  let p : symmetricHomogeneousSubmodule σ R (a + b) :=
    ⟨schurPoly σ R lam * schurPoly σ R mu, by
      rw [schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff]
      exact Submodule.sum_mem _ fun γ _ => by
        rw [← Nat.cast_smul_eq_nsmul R]
        exact Submodule.smul_mem _ _ (schurPoly_mem_symmetricHomogeneousSubmodule γ)⟩
  have hbasis : (⟨schurPoly σ R nu, schurPoly_mem_symmetricHomogeneousSubmodule nu⟩ :
      symmetricHomogeneousSubmodule σ R (a + b)) = schurPolyBasis σ R (a + b) ⟨nu, hnu⟩ :=
    Subtype.ext (coe_schurPolyBasis ⟨nu, hnu⟩).symm
  rw [hbasis, hallInner_schurPolyBasis_right]
  have hsum : (p : MvPolynomial σ R) =
      ∑ γ : (a + b).Partition,
        (littlewoodRichardsonCoeff lam mu γ : R) • schurPoly σ R γ := by
    change schurPoly σ R lam * schurPoly σ R mu = _
    rw [schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Nat.cast_smul_eq_nsmul]
  change (schurPolyBasis σ R (a + b)).repr p ⟨nu, hnu⟩ = _
  exact schurPolyBasis_repr_of_coe_eq_sum hsum ⟨nu, hnu⟩

/-- **Expansion of complete homogeneous symmetric polynomials in Schur polynomials**
(`main.tex:153`): $H_\mu = H_{\mu_1} \cdots H_{\mu_n} = \sum_\lambda K_{\lambda \mu} S_\lambda$. -/
theorem hsymmPart_eq_sum_kostka_schurPoly (σ : Type*) [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommSemiring R] {n : ℕ} (mu : n.Partition) :
    hsymmPart σ R mu = ∑ lam : n.Partition, (kostkaNumber lam mu : R) • schurPoly σ R lam :=
  hsymmPart_eq_sum_kostkaNumber_smul_schurPoly σ mu

/-- **Generating function for complete homogeneous symmetric polynomials (`main.tex:157`)**:
$\sum_{k=0}^\infty t^k H_k(\mathbf{x}) = \prod_{i=1}^n \frac{1}{1 - t x_i}$ in formal power
series. -/
theorem generatingSeries_hsymm (σ : Type*) [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommSemiring R] :
    PowerSeries.mk (fun k => hsymm σ R k) =
      ∏ i : σ, PowerSeries.mk (fun k => (X i : MvPolynomial σ R) ^ k) :=
  mk_hsymm_eq_prod_mk_pow R

/-- **Cauchy's Identity in homogeneous degree `d` (`main.tex:163–166`)**:
for `n`-tuples `x` and `y` in any commutative `R`-algebra `S`,
$\sum_{\mu \vdash d} S_\mu(\mathbf{x}) S_\mu(\mathbf{y}) = H_d(x_i y_j)$. -/
theorem cauchy_identity_degree {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (N : ℕ) (x y : Fin N → S) (d : ℕ) :
    ∑ mu : d.Partition,
        aeval x (schurPoly (Fin N) R mu) * aeval y (schurPoly (Fin N) R mu) =
      aeval (fun p : Fin N × Fin N => x p.1 * y p.2) (hsymm (Fin N × Fin N) R d) :=
  sum_aeval_schurPoly_mul_aeval_schurPoly x y d

/-- **Cauchy's Identity as a formal power series (`main.tex:163–166`)**:
$\sum_{d=0}^\infty t^d \sum_{\mu \vdash d} S_\mu(\mathbf{x}) S_\mu(\mathbf{y}) =
\prod_{1 \le i, j \le n} \frac{1}{1 - t x_i y_j}$. -/
theorem cauchy_identity_powerSeries {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (N : ℕ) (x y : Fin N → S) :
    PowerSeries.mk (fun d => ∑ mu : d.Partition,
        aeval x (schurPoly (Fin N) R mu) * aeval y (schurPoly (Fin N) R mu)) =
      ∏ i : Fin N, ∏ j : Fin N, PowerSeries.mk (fun m => (x i * y j) ^ m) :=
  mk_sum_aeval_schurPoly_mul_aeval_schurPoly x y

/-! ### Section 2 Worked Example: $K_{(5,3,2),(4,3,3)} = 2$ (`main.tex:130–137`) -/

/-- The partition $\lambda = (5, 3, 2)$ of $10$ (`main.tex:123, 130, 281`). -/
def partition532 : (10 : ℕ).Partition :=
  Nat.Partition.ofSums 10 {5, 3, 2} (by decide)

/-- The parts multiset of `partition532` is `{5, 3, 2}`. -/
@[simp]
theorem partition532_parts : partition532.parts = {5, 3, 2} := by
  simp [partition532, Multiset.filter_eq_self]

/-- The sorted parts list of `partition532` is `[5, 3, 2]`. -/
theorem sort_parts_partition532 : partition532.parts.sort (· ≥ ·) = [5, 3, 2] := by
  rw [partition532_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

/-- The partition $\mu = (4, 3, 3)$ of $10$ (`main.tex:130, 281`). -/
def partition433 : (10 : ℕ).Partition :=
  Nat.Partition.ofSums 10 {4, 3, 3} (by decide)

/-- The parts multiset of `partition433` is `{4, 3, 3}`. -/
@[simp]
theorem partition433_parts : partition433.parts = {4, 3, 3} := by
  simp [partition433, Multiset.filter_eq_self]

/-- The sorted parts list of `partition433` is `[4, 3, 3]`. -/
theorem sort_parts_partition433 : partition433.parts.sort (· ≥ ·) = [4, 3, 3] := by
  rw [partition433_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

private theorem isRowAbove_of_lt {u l : List ℕ} (hlen : l.length ≤ u.length)
    (hlt : ∀ (i : ℕ) (hu : i < u.length) (hl : i < l.length), u[i] < l[i]) : u.IsRowAbove l :=
  ⟨hlen, fun i hu hl => hlt i hu hl⟩

/-- The first semistandard Young tableau of shape $(5, 3, 2)$ and content $(4, 3, 3)$
(`main.tex:133`, with 0-indexed entries `0, 1, 2` corresponding to `1, 2, 3`):
rows `[0, 0, 0, 0, 1]`, `[1, 1, 2]`, `[2, 2]`. -/
def tableauRows532_433_first : {T : List (List ℕ) // T.IsTableauRows} :=
  ⟨[[0, 0, 0, 0, 1], [1, 1, 2], [2, 2]], by
    rw [List.isTableauRows_cons]
    refine ⟨by decide, by decide, isRowAbove_of_lt (by decide) (by decide), ?_⟩
    rw [List.isTableauRows_cons]
    refine ⟨by decide, by decide, isRowAbove_of_lt (by decide) (by decide), ?_⟩
    rw [List.isTableauRows_cons]
    exact ⟨by decide, by decide, List.isRowAbove_nil _, List.isTableauRows_nil⟩⟩

/-- The second semistandard Young tableau of shape $(5, 3, 2)$ and content $(4, 3, 3)$
(`main.tex:134`, with 0-indexed entries `0, 1, 2` corresponding to `1, 2, 3`):
rows `[0, 0, 0, 0, 2]`, `[1, 1, 1]`, `[2, 2]`. -/
def tableauRows532_433_second : {T : List (List ℕ) // T.IsTableauRows} :=
  ⟨[[0, 0, 0, 0, 2], [1, 1, 1], [2, 2]], by
    rw [List.isTableauRows_cons]
    refine ⟨by decide, by decide, isRowAbove_of_lt (by decide) (by decide), ?_⟩
    rw [List.isTableauRows_cons]
    refine ⟨by decide, by decide, isRowAbove_of_lt (by decide) (by decide), ?_⟩
    rw [List.isTableauRows_cons]
    exact ⟨by decide, by decide, List.isRowAbove_nil _, List.isTableauRows_nil⟩⟩

/-- The two semistandard Young tableaux of shape $(5, 3, 2)$ and content $(4, 3, 3)$ displayed in
`main.tex:133–134` are distinct and have content `(4, 3, 3)`. -/
theorem tableauRows532_433_distinct_and_content :
    tableauRows532_433_first ≠ tableauRows532_433_second ∧
      (List.tableauRowsEquivSSYT tableauRows532_433_first).2.content 0 = 4 ∧
      (List.tableauRowsEquivSSYT tableauRows532_433_first).2.content 1 = 3 ∧
      (List.tableauRowsEquivSSYT tableauRows532_433_first).2.content 2 = 3 ∧
      (List.tableauRowsEquivSSYT tableauRows532_433_second).2.content 0 = 4 ∧
      (List.tableauRowsEquivSSYT tableauRows532_433_second).2.content 1 = 3 ∧
      (List.tableauRowsEquivSSYT tableauRows532_433_second).2.content 2 = 3 := by
  simp only [ne_eq, Subtype.ext_iff, tableauRows532_433_first, tableauRows532_433_second,
    List.count_flatten_tableauRowsEquivSSYT]
  decide

private theorem youngDiagram_ext_rowLens {μ ν : YoungDiagram} (h : μ.rowLens = ν.rowLens) :
    μ = ν := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    ← YoungDiagram.getD_rowLens, h]

private theorem shape_tableauRows532_433_first :
    (List.tableauRowsEquivSSYT tableauRows532_433_first).1 = ofPartition partition532 := by
  rw [List.tableauRowsEquivSSYT_fst]
  apply youngDiagram_ext_rowLens
  rw [List.rowLens_tableauShape, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    sort_parts_partition532]
  rfl

private theorem shape_tableauRows532_433_second :
    (List.tableauRowsEquivSSYT tableauRows532_433_second).1 = ofPartition partition532 := by
  rw [List.tableauRowsEquivSSYT_fst]
  apply youngDiagram_ext_rowLens
  rw [List.rowLens_tableauShape, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    sort_parts_partition532]
  rfl

private theorem cells_ofPartition_532 :
    (ofPartition partition532).cells =
      {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4),
       (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_ofPartition, sort_parts_partition532, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  match i with
  | 0 => simp [List.getD]; omega
  | 1 => simp [List.getD]; omega
  | 2 => simp [List.getD]; omega
  | i + 3 => simp [List.getD]

private theorem rowLen_ofPartition_433 (i : ℕ) :
    (ofPartition partition433).rowLen i =
      if i = 0 then 4 else if i = 1 then 3 else if i = 2 then 3 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_partition433]
  match i with
  | 0 | 1 | 2 | _ + 3 => rfl

private theorem cast_ssyt_apply {μ ν : YoungDiagram} (h : μ = ν)
    (T : SemistandardYoungTableau μ) (i j : ℕ) : (h ▸ T) i j = T i j := by
  subst h; rfl

private theorem cast_ssyt_content {μ ν : YoungDiagram} (h : μ = ν)
    (T : SemistandardYoungTableau μ) : (h ▸ T).content = T.content := by
  subst h; rfl

/-- **Section 2 worked example (`main.tex:130–137`)**:
for $\lambda = (5, 3, 2)$ and $\mu = (4, 3, 3)$, the Kostka number is $K_{(5,3,2),(4,3,3)} = 2$. -/
theorem kostkaNumber_532_433_eq_two :
    kostkaNumber partition532 partition433 = 2 := by
  classical
  rw [kostkaNumber_def, diagramKostkaNumber_def]
  let T1 : SemistandardYoungTableau (ofPartition partition532) :=
    shape_tableauRows532_433_first ▸ (List.tableauRowsEquivSSYT tableauRows532_433_first).2
  let T2 : SemistandardYoungTableau (ofPartition partition532) :=
    shape_tableauRows532_433_second ▸ (List.tableauRowsEquivSSYT tableauRows532_433_second).2
  have hT1_val : ∀ i j, T1 i j =
      if (i, j) ∈ ofPartition partition532 then
        (tableauRows532_433_first.1.getD i []).getD j 0
      else 0 := by
    intro i j
    dsimp only [T1]
    rw [cast_ssyt_apply, List.tableauRowsEquivSSYT_entry, ← List.tableauRowsEquivSSYT_fst,
      shape_tableauRows532_433_first]
  have hT2_val : ∀ i j, T2 i j =
      if (i, j) ∈ ofPartition partition532 then
        (tableauRows532_433_second.1.getD i []).getD j 0
      else 0 := by
    intro i j
    dsimp only [T2]
    rw [cast_ssyt_apply, List.tableauRowsEquivSSYT_entry, ← List.tableauRowsEquivSSYT_fst,
      shape_tableauRows532_433_second]
  have hT1_cont : ⇑(SemistandardYoungTableau.content T1) = (ofPartition partition433).rowLen := by
    funext x
    dsimp only [T1]
    rw [cast_ssyt_content, List.count_flatten_tableauRowsEquivSSYT, rowLen_ofPartition_433]
    rcases x with _ | _ | _ | x
    · decide
    · decide
    · decide
    · simp [tableauRows532_433_first]
  have hT2_cont : ⇑(SemistandardYoungTableau.content T2) = (ofPartition partition433).rowLen := by
    funext x
    dsimp only [T2]
    rw [cast_ssyt_content, List.count_flatten_tableauRowsEquivSSYT, rowLen_ofPartition_433]
    rcases x with _ | _ | _ | x
    · decide
    · decide
    · decide
    · simp [tableauRows532_433_second]
  have hne : (⟨T1, hT1_cont⟩ : {T : SemistandardYoungTableau (ofPartition partition532) //
      ⇑(SemistandardYoungTableau.content T) = (ofPartition partition433).rowLen}) ≠
      ⟨T2, hT2_cont⟩ := by
    intro heq
    have h04 : T1 0 4 = T2 0 4 := congrArg (fun x => x.1 0 4) heq
    have hmem : (0, 4) ∈ ofPartition partition532 := by
      rw [← YoungDiagram.mem_cells, cells_ofPartition_532]; decide
    simp [hT1_val, hT2_val, hmem, tableauRows532_433_first, tableauRows532_433_second,
      List.getD] at h04
  have hmem_532 : ∀ i j, (i, j) ∈ ofPartition partition532 ↔
      (i = 0 ∧ j < 5) ∨ (i = 1 ∧ j < 3) ∨ (i = 2 ∧ j < 2) := by
    intro i j
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition, sort_parts_partition532]
    match i with
    | 0 => simp [List.getD]
    | 1 => simp [List.getD]
    | 2 => simp [List.getD]
    | i + 3 => simp [List.getD]
  have hchar : ∀ S : {T : SemistandardYoungTableau (ofPartition partition532) //
      ⇑(SemistandardYoungTableau.content T) = (ofPartition partition433).rowLen},
      S = ⟨T1, hT1_cont⟩ ∨ S = ⟨T2, hT2_cont⟩ := by
    rintro ⟨T, hT⟩
    have hlt3 : ∀ i j, (i, j) ∈ ofPartition partition532 → T i j ≤ 2 := by
      intro i j hij
      by_contra hge
      have hgt : 2 < T i j := Nat.lt_of_not_le hge
      have hpos : 0 < SemistandardYoungTableau.content T (T i j) := by
        rw [SemistandardYoungTableau.content_apply]
        exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hij, rfl⟩⟩
      have hzero : SemistandardYoungTableau.content T (T i j) = 0 := by
        have := congrFun hT (T i j)
        rw [this, rowLen_ofPartition_433]
        split_ifs <;> omega
      omega
    have hrow_ge : ∀ i j, (i, j) ∈ ofPartition partition532 → i ≤ T i j := by
      intro i
      induction i with
      | zero => intro _ _; exact Nat.zero_le _
      | succ i ih =>
        intro j hij
        have hij' : (i, j) ∈ ofPartition partition532 :=
          (ofPartition partition532).up_left_mem (Nat.le_succ i) le_rfl hij
        have hlt := T.col_strict (Nat.lt_succ_self i) hij
        have hih := ih j hij'
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hih hlt)
    have h20 : T 2 0 = 2 := by
      have h1 := hrow_ge 2 0 ((hmem_532 2 0).mpr (by omega))
      have h2 := hlt3 2 0 ((hmem_532 2 0).mpr (by omega))
      omega
    have h21 : T 2 1 = 2 := by
      have h1 := hrow_ge 2 1 ((hmem_532 2 1).mpr (by omega))
      have h2 := hlt3 2 1 ((hmem_532 2 1).mpr (by omega))
      omega
    have h1_ge : ∀ j < 3, 1 ≤ T 1 j ∧ T 1 j ≤ 2 := fun j hj =>
      ⟨hrow_ge 1 j ((hmem_532 1 j).mpr (by omega)), hlt3 1 j ((hmem_532 1 j).mpr (by omega))⟩
    have hc0 : ((ofPartition partition532).cells.filter fun c => T c.1 c.2 = 0).card = 4 := by
      have := congrFun hT 0
      rw [SemistandardYoungTableau.content_apply, rowLen_ofPartition_433] at this
      simpa using this
    have hc1 : ((ofPartition partition532).cells.filter fun c => T c.1 c.2 = 1).card = 3 := by
      have := congrFun hT 1
      rw [SemistandardYoungTableau.content_apply, rowLen_ofPartition_433] at this
      simpa using this
    have h0_le : ∀ j₁ j₂, j₁ < j₂ → j₂ < 5 → T 0 j₁ ≤ T 0 j₂ := fun j₁ j₂ hlt hj₂ =>
      T.row_weak hlt ((hmem_532 0 j₂).mpr (by omega))
    have h1_le : ∀ j₁ j₂, j₁ < j₂ → j₂ < 3 → T 1 j₁ ≤ T 1 j₂ := fun j₁ j₂ hlt hj₂ =>
      T.row_weak hlt ((hmem_532 1 j₂).mpr (by omega))
    have h00_le := h0_le 0 1 (by omega) (by omega)
    have h01_le := h0_le 1 2 (by omega) (by omega)
    have h02_le := h0_le 2 3 (by omega) (by omega)
    have h03_le := h0_le 3 4 (by omega) (by omega)
    have h10_le := h1_le 0 1 (by omega) (by omega)
    have h11_le := h1_le 1 2 (by omega) (by omega)
    have h04_le := hlt3 0 4 ((hmem_532 0 4).mpr (by omega))
    have h10_b := h1_ge 0 (by omega)
    have h11_b := h1_ge 1 (by omega)
    have h12_b := h1_ge 2 (by omega)
    have hcard_filter : ∀ k,
        ((ofPartition partition532).cells.filter fun c => T c.1 c.2 = k).card =
          (if T 0 0 = k then 1 else 0) + (if T 0 1 = k then 1 else 0) +
          (if T 0 2 = k then 1 else 0) + (if T 0 3 = k then 1 else 0) +
          (if T 0 4 = k then 1 else 0) + (if T 1 0 = k then 1 else 0) +
          (if T 1 1 = k then 1 else 0) + (if T 1 2 = k then 1 else 0) +
          (if T 2 0 = k then 1 else 0) + (if T 2 1 = k then 1 else 0) := by
      intro k
      rw [cells_ofPartition_532, Finset.card_filter]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Finset.sum_singleton, Nat.reduceEqDiff, and_false, false_and, or_self,
        not_false_eq_true]
      omega
    have hc0' := hc0
    rw [hcard_filter 0] at hc0'
    have h10_ne0 : T 1 0 ≠ 0 := by omega
    have h11_ne0 : T 1 1 ≠ 0 := by omega
    have h12_ne0 : T 1 2 ≠ 0 := by omega
    simp only [h10_ne0, h11_ne0, h12_ne0, h20, h21, Nat.reduceEqDiff, ↓reduceIte,
      add_zero] at hc0'
    have h03 : T 0 3 = 0 := by
      by_contra hne3
      have hne4 : T 0 4 ≠ 0 := by omega
      simp only [hne3, hne4, ↓reduceIte, add_zero] at hc0'
      split_ifs at hc0' <;> omega
    have h00 : T 0 0 = 0 := by omega
    have h01 : T 0 1 = 0 := by omega
    have h02 : T 0 2 = 0 := by omega
    simp only [h00, h01, h02, h03, ↓reduceIte] at hc0'
    have h04_ne : T 0 4 ≠ 0 := by
      intro h04
      simp [h04] at hc0'
    have hc1' := hc1
    rw [hcard_filter 1] at hc1'
    simp only [h00, h01, h02, h03, h20, h21, Nat.reduceEqDiff, ↓reduceIte, zero_add,
      add_zero] at hc1'
    have h0_vals :
        (T 0 4 = 1 ∧ T 1 0 = 1 ∧ T 1 1 = 1 ∧ T 1 2 = 2) ∨
        (T 0 4 = 2 ∧ T 1 0 = 1 ∧ T 1 1 = 1 ∧ T 1 2 = 1) := by
      split_ifs at hc1' <;> omega
    rcases h0_vals with hcase | hcase
    · left
      apply Subtype.ext
      ext i j
      rw [hT1_val]
      by_cases hij : (i, j) ∈ ofPartition partition532
      · simp only [hij, ↓reduceIte]
        rcases (hmem_532 i j).mp hij with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩
        · interval_cases j <;> simp [h00, h01, h02, h03, hcase.1, tableauRows532_433_first,
            List.getD]
        · interval_cases j <;> simp [hcase.2.1, hcase.2.2.1, hcase.2.2.2,
            tableauRows532_433_first, List.getD]
        · interval_cases j <;> simp [h20, h21, tableauRows532_433_first, List.getD]
      · simp only [hij, ↓reduceIte, T.zeros hij]
    · right
      apply Subtype.ext
      ext i j
      rw [hT2_val]
      by_cases hij : (i, j) ∈ ofPartition partition532
      · simp only [hij, ↓reduceIte]
        rcases (hmem_532 i j).mp hij with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩
        · interval_cases j <;> simp [h00, h01, h02, h03, hcase.1, tableauRows532_433_second,
            List.getD]
        · interval_cases j <;> simp [hcase.2.1, hcase.2.2.1, hcase.2.2.2,
            tableauRows532_433_second, List.getD]
        · interval_cases j <;> simp [h20, h21, tableauRows532_433_second, List.getD]
      · simp only [hij, ↓reduceIte, T.zeros hij]
  let e : {T : SemistandardYoungTableau (ofPartition partition532) //
      ⇑(SemistandardYoungTableau.content T) = (ofPartition partition433).rowLen} ≃ Bool :=
    { toFun := fun S => decide (S = ⟨T1, hT1_cont⟩)
      invFun := fun b => if b then ⟨T1, hT1_cont⟩ else ⟨T2, hT2_cont⟩
      left_inv := fun S => by
        rcases hchar S with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun b => by
        cases b <;> simp [hne.symm] }
  rw [Nat.card_congr e]
  simp

end Papers.arxiv_2211_10669
