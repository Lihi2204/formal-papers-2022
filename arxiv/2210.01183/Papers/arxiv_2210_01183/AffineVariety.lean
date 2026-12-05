module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandar Juvekar, Arian Nadjimzadah, "Notions
   of Tensor Rank", arXiv:2210.01183, https://arxiv.org/abs/2210.01183. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Affine Varieties, Dimension, and Codimension

This module formalizes the affine algebraic geometry background from `main.tex:265-266` and
`main.tex:564-594`:

1. **Affine varieties** (`IsAffineVariety`), vanishing ideals (`varietyIdeal`), and Zariski
   closures (`zariskiClosure`).
2. **Irreducible affine varieties** (`IsIrreducibleVariety`), equivalent over algebraically closed
   fields to primality of `varietyIdeal K V` via Hilbert's Nullstellensatz.
3. **Variety dimension and codimension** (`varietyKrullDim`, `varietyDim`, `varietyCodim`),
   defined directly as the maximal length of chains of nonempty irreducible subvarieties
   (`main.tex:583-593`) and proved equal to `ringKrullDim (MvPolynomial σ K ⧸ varietyIdeal K V)`
   via an order-reversing isomorphism with `PrimeSpectrum`.
4. **Invariance under linear equivalences**, dimension of linear subspaces (`varietyDim_submodule`),
   dimension of cylinder products $V \times \mathbb{K}^\tau$ (`varietyDim_cylinder`), and
   existence of max-dimension irreducible components (`exists_irred_component_varietyDim_eq`).

## Main definitions

* `Papers.arxiv_2210_01183.IsAffineVariety`: affine algebraic variety in $\mathbb{K}^\sigma$.
* `Papers.arxiv_2210_01183.varietyIdeal`: vanishing ideal $I(V)$ (`main.tex:568-574`).
* `Papers.arxiv_2210_01183.zariskiClosure`: Zariski closure $\overline{S} = Z(I(S))$.
* `Papers.arxiv_2210_01183.IsIrreducibleVariety`: irreducible affine variety (`main.tex:582`).
* `Papers.arxiv_2210_01183.varietyDim`, `Papers.arxiv_2210_01183.varietyCodim`: dimension and
  codimension of a variety (`main.tex:583-593`).

## Main results

* `Papers.arxiv_2210_01183.varietyKrullDim_eq_ringKrullDim`: Nullstellensatz identification
  between chain-of-subvarieties dimension and coordinate-ring Krull dimension.
* `Papers.arxiv_2210_01183.varietyDim_submodule`: linear subspaces have variety dimension equal
  to their vector-space dimension.
* `Papers.arxiv_2210_01183.varietyDim_cylinder`: cylinder dimension formula
  $\dim(V \times \mathbb{K}^\tau) = \dim V + |\tau|$.
-/

public section

namespace Papers.arxiv_2210_01183

/-! ### Affine varieties, ideals, and Zariski closures -/

section Varieties

/-- An affine algebraic variety in $K^\sigma$ is the common zero locus of an ideal of
polynomials (`main.tex:566`). -/
@[expose] def IsAffineVariety (K : Type*) [Field K] {σ : Type*} (V : Set (σ → K)) : Prop :=
  ∃ I : Ideal (MvPolynomial σ K), V = MvPolynomial.zeroLocus K I

/-- The vanishing ideal $I(V) = \{f \in K[x] : \forall p \in V,\, f(p) = 0\}$ of a subset
$V \subseteq K^\sigma$ (`main.tex:568-574`). -/
noncomputable abbrev varietyIdeal (K : Type*) [Field K] {σ : Type*} (V : Set (σ → K)) :
    Ideal (MvPolynomial σ K) :=
  MvPolynomial.vanishingIdeal K V

theorem varietyIdeal_eq (K : Type*) [Field K] {σ : Type*} (V : Set (σ → K)) :
    varietyIdeal K V = MvPolynomial.vanishingIdeal K V := by
  rfl

/-- The Zariski closure $\overline{S} = Z(I(S))$ of a subset $S \subseteq K^\sigma$. -/
noncomputable def zariskiClosure (K : Type*) [Field K] {σ : Type*} (S : Set (σ → K)) :
    Set (σ → K) :=
  MvPolynomial.zeroLocus K (varietyIdeal K S)

theorem isAffineVariety_zeroLocus {K σ : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) :
    IsAffineVariety K (MvPolynomial.zeroLocus K I) :=
  ⟨I, rfl⟩

theorem isAffineVariety_zariskiClosure {K σ : Type*} [Field K] (S : Set (σ → K)) :
    IsAffineVariety K (zariskiClosure K S) :=
  ⟨varietyIdeal K S, rfl⟩

theorem subset_zariskiClosure {K σ : Type*} [Field K] (S : Set (σ → K)) :
    S ⊆ zariskiClosure K S :=
  MvPolynomial.zeroLocus_vanishingIdeal_le S

theorem isAffineVariety_iff_zeroLocus_vanishingIdeal {K σ : Type*} [Field K] {V : Set (σ → K)} :
    IsAffineVariety K V ↔ V = MvPolynomial.zeroLocus K (varietyIdeal K V) := by
  constructor
  · rintro ⟨I, rfl⟩
    refine le_antisymm (MvPolynomial.zeroLocus_vanishingIdeal_le _) ?_
    exact MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus I)
  · intro h; exact ⟨varietyIdeal K V, h⟩

theorem zariskiClosure_eq_self {K σ : Type*} [Field K] {V : Set (σ → K)}
    (hV : IsAffineVariety K V) : zariskiClosure K V = V :=
  (isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hV).symm

theorem zariskiClosure_minimal {K σ : Type*} [Field K] {S V : Set (σ → K)}
    (hSV : S ⊆ V) (hV : IsAffineVariety K V) : zariskiClosure K S ⊆ V := by
  rw [← zariskiClosure_eq_self hV]
  exact MvPolynomial.zeroLocus_anti_mono (MvPolynomial.vanishingIdeal_anti_mono hSV)

theorem varietyIdeal_zariskiClosure {K σ : Type*} [Field K] (S : Set (σ → K)) :
    varietyIdeal K (zariskiClosure K S) = varietyIdeal K S := by
  apply le_antisymm
  · exact MvPolynomial.vanishingIdeal_anti_mono (subset_zariskiClosure S)
  · exact MvPolynomial.le_vanishingIdeal_zeroLocus (varietyIdeal K S)

theorem isAffineVariety_iff_exists_set {K σ : Type*} [Field K] {V : Set (σ → K)} :
    IsAffineVariety K V ↔
      ∃ S : Set (MvPolynomial σ K), V = {x : σ → K | ∀ p ∈ S, MvPolynomial.eval x p = 0} := by
  constructor
  · rintro ⟨I, rfl⟩
    refine ⟨(I : Set (MvPolynomial σ K)), ?_⟩
    ext x
    simp [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
  · rintro ⟨S, rfl⟩
    refine ⟨Ideal.span S, ?_⟩
    rw [MvPolynomial.zeroLocus_span]
    ext x
    simp [MvPolynomial.aeval_eq_eval]

theorem isAffineVariety_empty (K σ : Type*) [Field K] : IsAffineVariety K (∅ : Set (σ → K)) :=
  ⟨⊤, by simp⟩

theorem isAffineVariety_univ (K σ : Type*) [Field K] :
    IsAffineVariety K (Set.univ : Set (σ → K)) :=
  ⟨⊥, by simp⟩

theorem isAffineVariety_inter {K σ : Type*} [Field K] {V W : Set (σ → K)}
    (hV : IsAffineVariety K V) (hW : IsAffineVariety K W) : IsAffineVariety K (V ∩ W) := by
  rcases hV with ⟨I, rfl⟩
  rcases hW with ⟨J, rfl⟩
  refine ⟨I ⊔ J, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro ⟨hI, hJ⟩ p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add, hI a ha, hJ b hb, add_zero]
  · intro h
    exact ⟨fun p hp ↦ h p (Ideal.mem_sup_left hp), fun p hp ↦ h p (Ideal.mem_sup_right hp)⟩

theorem isAffineVariety_union {K σ : Type*} [Field K] {V W : Set (σ → K)}
    (hV : IsAffineVariety K V) (hW : IsAffineVariety K W) : IsAffineVariety K (V ∪ W) := by
  rcases hV with ⟨I, rfl⟩
  rcases hW with ⟨J, rfl⟩
  refine ⟨I ⊓ J, ?_⟩
  ext x
  simp only [Set.mem_union, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · rintro (hI | hJ) p hp
    · exact hI p hp.1
    · exact hJ p hp.2
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨p, hpI, hp0⟩, ⟨q, hqJ, hq0⟩⟩ := hnot
    have hmul : p * q ∈ I ⊓ J := ⟨I.mul_mem_right q hpI, J.mul_mem_left p hqJ⟩
    have h0 := h (p * q) hmul
    rw [map_mul, mul_eq_zero] at h0
    exact h0.elim hp0 hq0

theorem varietyIdeal_union {K σ : Type*} [Field K] (V W : Set (σ → K)) :
    varietyIdeal K (V ∪ W) = varietyIdeal K V ⊓ varietyIdeal K W := by
  ext p
  simp only [MvPolynomial.mem_vanishingIdeal_iff, Ideal.mem_inf, Set.mem_union]
  constructor
  · intro h; exact ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩
  · rintro ⟨hV, hW⟩ x (hx | hx)
    · exact hV x hx
    · exact hW x hx

theorem zeroLocus_nonempty_iff {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) :
    (MvPolynomial.zeroLocus K I).Nonempty ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ htop
    rw [htop, MvPolynomial.zeroLocus_top] at hx
    exact hx
  · intro hne
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hM
    refine ⟨x, fun p hp ↦ ?_⟩
    have hpM : p ∈ M := hIM hp
    rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hpM
    exact hpM

theorem varietyIdeal_ne_top_iff {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {V : Set (σ → K)} (hV : IsAffineVariety K V) :
    varietyIdeal K V ≠ ⊤ ↔ V.Nonempty := by
  rw [← zeroLocus_nonempty_iff (varietyIdeal K V),
    ← isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hV]

end Varieties

/-! ### Irreducible varieties, chains, and Krull dimension -/

section Dimension

/-- An affine variety $V \subseteq K^\sigma$ is *irreducible* if it is nonempty and cannot be
written as the union of two proper affine subvarieties (`main.tex:582`). -/
@[expose] def IsIrreducibleVariety (K : Type*) [Field K] {σ : Type*} (V : Set (σ → K)) : Prop :=
  IsAffineVariety K V ∧ V.Nonempty ∧
    ∀ V₁ V₂ : Set (σ → K), IsAffineVariety K V₁ → IsAffineVariety K V₂ →
      V = V₁ ∪ V₂ → V = V₁ ∨ V = V₂

/-- Over an algebraically closed field, an affine variety is irreducible if and only if its
vanishing ideal is prime. -/
theorem isIrreducibleVariety_iff_isPrime {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {V : Set (σ → K)} (hV : IsAffineVariety K V) :
    IsIrreducibleVariety K V ↔ (varietyIdeal K V).IsPrime := by
  constructor
  · rintro ⟨_, hne, hirr⟩
    refine ⟨(varietyIdeal_ne_top_iff hV).mpr hne, fun {f g} hfg ↦ ?_⟩
    let V₁ := V ∩ MvPolynomial.zeroLocus K (Ideal.span {f})
    let V₂ := V ∩ MvPolynomial.zeroLocus K (Ideal.span {g})
    have hV₁ : IsAffineVariety K V₁ := isAffineVariety_inter hV (isAffineVariety_zeroLocus _)
    have hV₂ : IsAffineVariety K V₂ := isAffineVariety_inter hV (isAffineVariety_zeroLocus _)
    have hunion : V = V₁ ∪ V₂ := by
      ext x
      simp only [V₁, V₂, Set.mem_union, Set.mem_inter_iff, MvPolynomial.zeroLocus_span,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
      constructor
      · intro hx
        have h0 := hfg x hx
        rw [map_mul, mul_eq_zero] at h0
        exact h0.elim (fun hf ↦ Or.inl ⟨hx, hf⟩) (fun hg ↦ Or.inr ⟨hx, hg⟩)
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rcases hirr V₁ V₂ hV₁ hV₂ hunion with h1 | h2
    · left
      intro x hx
      rw [h1] at hx
      exact hx.2 f (Ideal.subset_span rfl)
    · right
      intro x hx
      rw [h2] at hx
      exact hx.2 g (Ideal.subset_span rfl)
  · intro hprime
    refine ⟨hV, (varietyIdeal_ne_top_iff hV).mp hprime.ne_top, fun V₁ V₂ hV₁ hV₂ hunion ↦ ?_⟩
    have hinf : varietyIdeal K V = varietyIdeal K V₁ ⊓ varietyIdeal K V₂ := by
      rw [hunion, varietyIdeal_union]
    have hle : varietyIdeal K V₁ ≤ varietyIdeal K V ∨ varietyIdeal K V₂ ≤ varietyIdeal K V := by
      by_contra hnot
      push Not at hnot
      obtain ⟨f, hf₁, hfV⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
      obtain ⟨g, hg₂, hgV⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
      have hmul : f * g ∈ varietyIdeal K V := by
        rw [hinf]
        exact ⟨(varietyIdeal K V₁).mul_mem_right g hf₁, (varietyIdeal K V₂).mul_mem_left f hg₂⟩
      exact (hprime.mem_or_mem hmul).elim hfV hgV
    rcases hle with h1 | h2
    · left
      apply Set.Subset.antisymm _ (hunion ▸ Set.subset_union_left)
      rw [isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hV,
        isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hV₁]
      exact MvPolynomial.zeroLocus_anti_mono h1
    · right
      apply Set.Subset.antisymm _ (hunion ▸ Set.subset_union_right)
      rw [isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hV,
        isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hV₂]
      exact MvPolynomial.zeroLocus_anti_mono h2

theorem isIrreducibleVariety_zeroLocus_of_isPrime {K σ : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] (P : Ideal (MvPolynomial σ K)) [P.IsPrime] :
    IsIrreducibleVariety K (MvPolynomial.zeroLocus K P) := by
  rw [isIrreducibleVariety_iff_isPrime (isAffineVariety_zeroLocus P)]
  change (MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K P)).IsPrime
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P]
  infer_instance

/-- The poset of nonempty irreducible affine subvarieties of `V`, ordered by inclusion. -/
abbrev IrredSubvariety (K : Type*) [Field K] {σ : Type*} (V : Set (σ → K)) : Type _ :=
  {W : Set (σ → K) // IsIrreducibleVariety K W ∧ W ⊆ V}

/-- The Krull dimension of `V` as a `WithBot ℕ∞`, defined as the supremum of lengths of strict
chains of nonempty irreducible affine subvarieties of `V` (`main.tex:583-587`). -/
noncomputable def varietyKrullDim (K : Type*) [Field K] {σ : Type*} (V : Set (σ → K)) :
    WithBot ℕ∞ :=
  Order.krullDim (IrredSubvariety K V)

/-- The dimension $\dim V \in \mathbb{N}$ of a variety $V \subseteq K^\sigma$
(`main.tex:583-587`). -/
noncomputable def varietyDim (K : Type*) [Field K] {σ : Type*} (V : Set (σ → K)) : ℕ :=
  ((varietyKrullDim K V).unbotD 0).toNat

/-- The codimension $\mathrm{codim}\, V = |\sigma| - \dim V$ of a variety
$V \subseteq K^\sigma$ (`main.tex:588-593`). -/
noncomputable def varietyCodim (K : Type*) [Field K] {σ : Type*} [Fintype σ] (V : Set (σ → K)) :
    ℕ :=
  Fintype.card σ - varietyDim K V

theorem varietyCodim_eq (K : Type*) [Field K] {σ : Type*} [Fintype σ] (V : Set (σ → K)) :
    varietyCodim K V = Fintype.card σ - varietyDim K V := by
  rfl

private lemma comap_map_quotientMk_eq {R : Type*} [CommRing R] {I J : Ideal R} (hIJ : I ≤ J) :
    Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) J) = J := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    show Ideal.comap (Ideal.Quotient.mk I) ⊥ = I from Ideal.mk_ker, sup_eq_left.mpr hIJ]

/-- Order-reversing isomorphism between irreducible affine subvarieties of `V` and the prime
spectrum of the coordinate ring $K[\sigma] / I(V)$ over an algebraically closed field. -/
private noncomputable def irredSubvarietyOrderIso {K σ : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] {V : Set (σ → K)} (hV : IsAffineVariety K V) :
    IrredSubvariety K V ≃o (PrimeSpectrum (MvPolynomial σ K ⧸ varietyIdeal K V))ᵒᵈ where
  toFun W := OrderDual.toDual
    ⟨Ideal.map (Ideal.Quotient.mk (varietyIdeal K V)) (varietyIdeal K W.1), by
      have : (varietyIdeal K W.1).IsPrime :=
        (isIrreducibleVariety_iff_isPrime W.2.1.1).mp W.2.1
      have hle : varietyIdeal K V ≤ varietyIdeal K W.1 :=
        MvPolynomial.vanishingIdeal_anti_mono W.2.2
      exact Ideal.isPrime_map_quotientMk_of_isPrime hle⟩
  invFun P :=
    let Q := Ideal.comap (Ideal.Quotient.mk (varietyIdeal K V)) (OrderDual.ofDual P).asIdeal
    have : Q.IsPrime := Ideal.IsPrime.comap _
    ⟨MvPolynomial.zeroLocus K Q,
      isIrreducibleVariety_zeroLocus_of_isPrime Q,
      by
        rw [isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hV]
        exact MvPolynomial.zeroLocus_anti_mono fun p hp ↦ by
          change Ideal.Quotient.mk (varietyIdeal K V) p ∈ (OrderDual.ofDual P).asIdeal
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
          exact Ideal.zero_mem _⟩
  left_inv W := by
    apply Subtype.ext
    have hWaff : IsAffineVariety K W.1 := W.2.1.1
    have hle : varietyIdeal K V ≤ varietyIdeal K W.1 := MvPolynomial.vanishingIdeal_anti_mono W.2.2
    change MvPolynomial.zeroLocus K (Ideal.comap (Ideal.Quotient.mk (varietyIdeal K V))
      (Ideal.map (Ideal.Quotient.mk (varietyIdeal K V)) (varietyIdeal K W.1))) = W.1
    rw [comap_map_quotientMk_eq hle, ← isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hWaff]
  right_inv P := by
    apply OrderDual.ofDual.injective
    apply PrimeSpectrum.ext
    dsimp only
    let Q := Ideal.comap (Ideal.Quotient.mk (varietyIdeal K V)) (OrderDual.ofDual P).asIdeal
    have : Q.IsPrime := Ideal.IsPrime.comap _
    change Ideal.map (Ideal.Quotient.mk (varietyIdeal K V))
      (MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K Q)) = (OrderDual.ofDual P).asIdeal
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus Q,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  map_rel_iff' {W₁ W₂} := by
    change Ideal.map (Ideal.Quotient.mk (varietyIdeal K V)) (varietyIdeal K W₂.1) ≤
      Ideal.map (Ideal.Quotient.mk (varietyIdeal K V)) (varietyIdeal K W₁.1) ↔ W₁.1 ⊆ W₂.1
    have hW₁ : IsAffineVariety K W₁.1 := W₁.2.1.1
    have hW₂ : IsAffineVariety K W₂.1 := W₂.2.1.1
    have hle₁ : varietyIdeal K V ≤ varietyIdeal K W₁.1 :=
      MvPolynomial.vanishingIdeal_anti_mono W₁.2.2
    constructor
    · intro h
      have hI : varietyIdeal K W₂.1 ≤ varietyIdeal K W₁.1 := by
        intro p hp
        have hmem : p ∈ Ideal.comap (Ideal.Quotient.mk (varietyIdeal K V))
            (Ideal.map (Ideal.Quotient.mk (varietyIdeal K V)) (varietyIdeal K W₁.1)) :=
          h (Ideal.mem_map_of_mem _ hp)
        rwa [comap_map_quotientMk_eq hle₁] at hmem
      rw [isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hW₁,
        isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hW₂]
      exact MvPolynomial.zeroLocus_anti_mono hI
    · intro h
      exact Ideal.map_mono (MvPolynomial.vanishingIdeal_anti_mono h)

/-- **Nullstellensatz dimension identity**: over an algebraically closed field, the variety
Krull dimension equals the Krull dimension of the coordinate ring $K[\sigma] / I(V)$. -/
theorem varietyKrullDim_eq_ringKrullDim {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {V : Set (σ → K)} (hV : IsAffineVariety K V) :
    varietyKrullDim K V = ringKrullDim (MvPolynomial σ K ⧸ varietyIdeal K V) := by
  rw [varietyKrullDim, Order.krullDim_eq_of_orderIso (irredSubvarietyOrderIso hV),
    Order.krullDim_orderDual]
  rfl

theorem varietyDim_cast_eq_ringKrullDim {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {V : Set (σ → K)} (hV : IsAffineVariety K V) (hne : V.Nonempty) :
    ((varietyDim K V : ℕ∞) : WithBot ℕ∞) =
      ringKrullDim (MvPolynomial σ K ⧸ varietyIdeal K V) := by
  have : Nontrivial (MvPolynomial σ K ⧸ varietyIdeal K V) :=
    Ideal.Quotient.nontrivial_iff.mpr ((varietyIdeal_ne_top_iff hV).mpr hne)
  have : FiniteRingKrullDim (MvPolynomial σ K ⧸ varietyIdeal K V) :=
    TauCeti.finiteRingKrullDim_of_finiteType K _
  have hne_bot : ringKrullDim (MvPolynomial σ K ⧸ varietyIdeal K V) ≠ ⊥ := ringKrullDim_ne_bot
  have hne_top : ringKrullDim (MvPolynomial σ K ⧸ varietyIdeal K V) ≠ ⊤ := ringKrullDim_ne_top
  rcases WithBot.ne_bot_iff_exists.mp hne_bot with ⟨e, he⟩
  have he_top : e ≠ ⊤ := fun h ↦ hne_top (by rw [← he, h]; rfl)
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp he_top
  have hdim : varietyDim K V = d := by
    rw [varietyDim, varietyKrullDim_eq_ringKrullDim hV, ← he]
    simp
  rw [hdim, he]

theorem varietyDim_eq_ringKrullDim_toNat {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {V : Set (σ → K)} (hV : IsAffineVariety K V) (hne : V.Nonempty) {d : ℕ} :
    varietyDim K V = d ↔ ringKrullDim (MvPolynomial σ K ⧸ varietyIdeal K V) = (d : WithBot ℕ∞) := by
  rw [← varietyDim_cast_eq_ringKrullDim hV hne]
  constructor
  · intro h; subst h; rfl
  · intro h
    have h' : (varietyDim K V : ℕ∞) = (d : ℕ∞) := WithBot.coe_injective h
    exact Nat.cast_injective h'

theorem varietyDim_le_card {K σ : Type*} [Field K] [IsAlgClosed K] [Fintype σ]
    {V : Set (σ → K)} (hV : IsAffineVariety K V) :
    varietyDim K V ≤ Fintype.card σ := by
  by_cases hne : V.Nonempty
  · have hle : ringKrullDim (MvPolynomial σ K ⧸ varietyIdeal K V) ≤
        ringKrullDim (MvPolynomial σ K) := ringKrullDim_quotient_le _
    rw [← varietyDim_cast_eq_ringKrullDim hV hne,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card] at hle
    exact_mod_cast hle
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have : IsEmpty (IrredSubvariety K (∅ : Set (σ → K))) :=
      ⟨fun ⟨W, hW, hsub⟩ ↦ by
        obtain ⟨x, hx⟩ := hW.2.1
        exact hsub hx⟩
    have hbot : varietyKrullDim K (∅ : Set (σ → K)) = ⊥ := Order.krullDim_eq_bot
    rw [varietyDim, hbot]
    simp

theorem varietyDim_mono {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {V₁ V₂ : Set (σ → K)} (hV₁ : IsAffineVariety K V₁) (hV₂ : IsAffineVariety K V₂)
    (hsub : V₁ ⊆ V₂) :
    varietyDim K V₁ ≤ varietyDim K V₂ := by
  by_cases hne₁ : V₁.Nonempty
  · have hne₂ : V₂.Nonempty := hne₁.mono hsub
    have hI : varietyIdeal K V₂ ≤ varietyIdeal K V₁ := MvPolynomial.vanishingIdeal_anti_mono hsub
    have hsurj : Function.Surjective
        (Ideal.Quotient.factor hI :
          MvPolynomial σ K ⧸ varietyIdeal K V₂ →+* MvPolynomial σ K ⧸ varietyIdeal K V₁) :=
      Ideal.Quotient.factor_surjective hI
    have hle := ringKrullDim_le_of_surjective _ hsurj
    rw [← varietyDim_cast_eq_ringKrullDim hV₁ hne₁,
      ← varietyDim_cast_eq_ringKrullDim hV₂ hne₂] at hle
    exact_mod_cast hle
  · rw [Set.not_nonempty_iff_eq_empty] at hne₁
    subst hne₁
    have : IsEmpty (IrredSubvariety K (∅ : Set (σ → K))) :=
      ⟨fun ⟨W, hW, hsub'⟩ ↦ by obtain ⟨x, hx⟩ := hW.2.1; exact hsub' hx⟩
    have hbot : varietyKrullDim K (∅ : Set (σ → K)) = ⊥ := Order.krullDim_eq_bot
    rw [varietyDim, hbot]; simp

/-- Every nonempty affine variety over an algebraically closed field has an irreducible
subvariety of the same dimension. -/
theorem exists_irred_component_varietyDim_eq {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {V : Set (σ → K)} (hV : IsAffineVariety K V) (hne : V.Nonempty) :
    ∃ W : Set (σ → K), IsIrreducibleVariety K W ∧ W ⊆ V ∧ varietyDim K W = varietyDim K V := by
  set d := varietyDim K V
  have hd : varietyKrullDim K V = (d : WithBot ℕ∞) := by
    rw [varietyKrullDim_eq_ringKrullDim hV, ← varietyDim_cast_eq_ringKrullDim hV hne]
    rfl
  have : Nonempty (IrredSubvariety K V) := by
    obtain ⟨p, hp⟩ := hne
    have hpt : IsAffineVariety K ({p} : Set (σ → K)) := by
      refine ⟨varietyIdeal K {p}, ?_⟩
      ext x
      simp only [Set.mem_singleton_iff, MvPolynomial.mem_zeroLocus_iff,
        MvPolynomial.mem_vanishingIdeal_singleton_iff]
      constructor
      · rintro rfl _ hp0; exact hp0
      · intro hx
        funext i
        have hi := hx (MvPolynomial.X i - MvPolynomial.C (p i)) (by simp)
        simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at hi
        exact hi
    have hirr : IsIrreducibleVariety K ({p} : Set (σ → K)) := by
      rw [isIrreducibleVariety_iff_isPrime hpt]
      infer_instance
    exact ⟨⟨{p}, hirr, Set.singleton_subset_iff.mpr hp⟩⟩
  have hex : ∃ s : LTSeries (IrredSubvariety K V), s.length = d := by
    by_contra hnot
    push Not at hnot
    have hle : ∀ s : LTSeries (IrredSubvariety K V),
        (s.length : WithBot ℕ∞) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
      intro s
      have hsl : (s.length : WithBot ℕ∞) ≤ varietyKrullDim K V :=
        le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞)) s
      rw [hd] at hsl
      have hsl_nat : s.length ≤ d := by exact_mod_cast hsl
      have hsl_lt : s.length < d := lt_of_le_of_ne hsl_nat (hnot s)
      exact_mod_cast (show s.length ≤ d - 1 by omega)
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · obtain ⟨W₀⟩ := ‹Nonempty (IrredSubvariety K V)›
      exact hnot (RelSeries.singleton _ W₀) hd0.symm
    · have hsup : varietyKrullDim K V ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := iSup_le hle
      rw [hd] at hsup
      have : d ≤ d - 1 := by exact_mod_cast hsup
      omega
  obtain ⟨s, hs⟩ := hex
  let W := s.last.1
  have hWirr : IsIrreducibleVariety K W := s.last.2.1
  have hWsub : W ⊆ V := s.last.2.2
  refine ⟨W, hWirr, hWsub, le_antisymm (varietyDim_mono hWirr.1 hV hWsub) ?_⟩
  let s' : LTSeries (IrredSubvariety K W) :=
    { length := s.length
      toFun := fun i ↦ ⟨(s i).1, (s i).2.1, s.monotone (Fin.le_last i)⟩
      step := fun i ↦ s.step i }
  have hge : (d : WithBot ℕ∞) ≤ varietyKrullDim K W := by
    rw [← hs]
    exact le_iSup (fun t : LTSeries (IrredSubvariety K W) ↦ (t.length : WithBot ℕ∞)) s'
  rw [varietyKrullDim_eq_ringKrullDim hWirr.1,
    ← varietyDim_cast_eq_ringKrullDim hWirr.1 hWirr.2.1] at hge
  exact_mod_cast hge

theorem varietyDim_union {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {V₁ V₂ : Set (σ → K)} (hV₁ : IsAffineVariety K V₁) (hV₂ : IsAffineVariety K V₂) :
    varietyDim K (V₁ ∪ V₂) = max (varietyDim K V₁) (varietyDim K V₂) := by
  have hU : IsAffineVariety K (V₁ ∪ V₂) := isAffineVariety_union hV₁ hV₂
  apply le_antisymm
  · by_cases hne : (V₁ ∪ V₂).Nonempty
    · obtain ⟨W, hWirr, hWsub, hWdim⟩ := exists_irred_component_varietyDim_eq hU hne
      have hdecomp : W = (W ∩ V₁) ∪ (W ∩ V₂) := by
        ext x; simp only [Set.mem_union, Set.mem_inter_iff]
        constructor
        · intro hx
          exact (hWsub hx).elim (fun h1 ↦ Or.inl ⟨hx, h1⟩) (fun h2 ↦ Or.inr ⟨hx, h2⟩)
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      rcases hWirr.2.2 _ _ (isAffineVariety_inter hWirr.1 hV₁)
          (isAffineVariety_inter hWirr.1 hV₂) hdecomp with h1 | h2
      · have hsub1 : W ⊆ V₁ := by rw [h1]; exact Set.inter_subset_right
        rw [← hWdim]
        exact (varietyDim_mono hWirr.1 hV₁ hsub1).trans (le_max_left _ _)
      · have hsub2 : W ⊆ V₂ := by rw [h2]; exact Set.inter_subset_right
        rw [← hWdim]
        exact (varietyDim_mono hWirr.1 hV₂ hsub2).trans (le_max_right _ _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      have : IsEmpty (IrredSubvariety K (∅ : Set (σ → K))) :=
        ⟨fun ⟨W, hW, hsub'⟩ ↦ by obtain ⟨x, hx⟩ := hW.2.1; exact hsub' hx⟩
      have hbot : varietyKrullDim K (∅ : Set (σ → K)) = ⊥ := Order.krullDim_eq_bot
      rw [varietyDim, hbot]; simp
  · exact max_le (varietyDim_mono hV₁ hU Set.subset_union_left)
      (varietyDim_mono hV₂ hU Set.subset_union_right)

end Dimension

/-! ### Linear pullbacks, subspaces, and cylinder products -/

section LinearMapsAndCylinders

/-- Pullback of multivariate polynomials along a linear map $L : K^\tau \to K^\sigma$. -/
noncomputable def pullbackPoly {K σ τ : Type*} [Field K] [Fintype τ]
    (L : (τ → K) →ₗ[K] (σ → K)) : MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
  let _ := Classical.decEq τ
  MvPolynomial.aeval fun i ↦
    ∑ j : τ, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j

theorem pullbackPoly_X {K σ τ : Type*} [Field K] [Fintype τ] [DecidableEq τ]
    (L : (τ → K) →ₗ[K] (σ → K)) (i : σ) :
    pullbackPoly L (MvPolynomial.X i) =
      ∑ j : τ, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j := by
  simp only [pullbackPoly, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : (let _ := Classical.decEq τ; (Pi.single j (1 : K) : τ → K)) =
      (Pi.single j (1 : K) : τ → K) := by
    funext k; simp [Pi.single_apply]
  rw [hs]

theorem eval_pullbackPoly {K σ τ : Type*} [Field K] [Fintype τ]
    (L : (τ → K) →ₗ[K] (σ → K)) (g : MvPolynomial σ K) (x : τ → K) :
    MvPolynomial.eval x (pullbackPoly L g) = MvPolynomial.eval (L x) g := by
  let _ := Classical.decEq τ
  have hx : L x = ∑ j : τ, x j • L (Pi.single j 1) := by
    conv_lhs =>
      rw [show x = ∑ j : τ, x j • Pi.single j (1 : K) by
        funext k; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ map_smul L _ _
  have hcomp : (MvPolynomial.aeval x).comp (pullbackPoly L) = MvPolynomial.aeval (L x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, pullbackPoly, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hx, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
  have h := AlgHom.congr_fun hcomp g
  simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using h

theorem pullbackPoly_comp {K σ τ ρ : Type*} [Field K] [Fintype τ] [Fintype ρ]
    (L₁ : (τ → K) →ₗ[K] (σ → K)) (L₂ : (ρ → K) →ₗ[K] (τ → K)) :
    (pullbackPoly L₂).comp (pullbackPoly L₁) = pullbackPoly (L₁.comp L₂) := by
  let _ := Classical.decEq τ
  let _ := Classical.decEq ρ
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, pullbackPoly, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C]
  have hsum : ∀ k : ρ, L₁ (L₂ (Pi.single k 1)) i =
      ∑ j : τ, L₁ (Pi.single j 1) i * L₂ (Pi.single k 1) j := by
    intro k
    have hL2 : L₂ (Pi.single k 1) = ∑ j : τ, L₂ (Pi.single k 1) j • Pi.single j (1 : K) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hL2]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; simp [mul_comm]
  simp_rw [LinearMap.comp_apply, hsum, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    simp only [MvPolynomial.algebraMap_eq]
    ring

theorem pullbackPoly_id {K σ : Type*} [Field K] [Fintype σ] :
    pullbackPoly (LinearMap.id : (σ → K) →ₗ[K] (σ → K)) = AlgHom.id K (MvPolynomial σ K) := by
  let _ := Classical.decEq σ
  apply MvPolynomial.algHom_ext
  intro i
  simp only [pullbackPoly, MvPolynomial.aeval_X, LinearMap.id_apply, AlgHom.id_apply]
  have hterm (j : σ) :
      MvPolynomial.C ((Pi.single j (1 : K) : σ → K) i) * MvPolynomial.X j =
        if j = i then MvPolynomial.X i else 0 := by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp_rw [hterm]
  simp

/-- Polynomial-ring isomorphism induced by a linear equivalence $e : K^\sigma \simeq K^\tau$. -/
noncomputable def pullbackPolyEquiv {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) : MvPolynomial τ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (pullbackPoly e.toLinearMap) (pullbackPoly e.symm.toLinearMap)
    (by rw [pullbackPoly_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, pullbackPoly_id])
    (by rw [pullbackPoly_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, pullbackPoly_id])

theorem isAffineVariety_image_linearEquiv {K σ τ : Type*} [Field K] [Finite σ] [Finite τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) {V : Set (σ → K)} (hV : IsAffineVariety K V) :
    IsAffineVariety K (e '' V) := by
  have _ := Fintype.ofFinite σ
  have _ := Fintype.ofFinite τ
  rcases hV with ⟨I, rfl⟩
  refine ⟨I.map (pullbackPolyEquiv e.symm).toRingHom, ?_⟩
  ext y
  simp only [Set.mem_image, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
  constructor
  · rintro ⟨x, hx, rfl⟩ q hq
    obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      (pullbackPolyEquiv e.symm).surjective).mp hq
    change MvPolynomial.eval (e x) (pullbackPoly e.symm.toLinearMap p) = 0
    rw [eval_pullbackPoly, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact hx p hp
  · intro hy
    refine ⟨e.symm y, fun p hp ↦ ?_, e.apply_symm_apply y⟩
    have hq := hy (pullbackPolyEquiv e.symm p) (Ideal.mem_map_of_mem _ hp)
    change MvPolynomial.eval y (pullbackPoly e.symm.toLinearMap p) = 0 at hq
    rwa [eval_pullbackPoly] at hq

theorem isIrreducibleVariety_image_linearEquiv {K σ τ : Type*} [Field K] [Finite σ] [Finite τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) {V : Set (σ → K)} (hV : IsIrreducibleVariety K V) :
    IsIrreducibleVariety K (e '' V) := by
  refine ⟨isAffineVariety_image_linearEquiv e hV.1, hV.2.1.image e,
    fun V₁ V₂ hV₁ hV₂ hunion ↦ ?_⟩
  have hunion' : V = (e.symm '' V₁) ∪ (e.symm '' V₂) := by
    ext x
    simp only [Set.mem_union, Set.mem_image]
    constructor
    · intro hx
      have hex : e x ∈ V₁ ∪ V₂ := hunion ▸ ⟨x, hx, rfl⟩
      exact hex.elim (fun h1 ↦ Or.inl ⟨e x, h1, e.symm_apply_apply x⟩)
        (fun h2 ↦ Or.inr ⟨e x, h2, e.symm_apply_apply x⟩)
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · have hy' : y ∈ e '' V := hunion.symm ▸ Or.inl hy
        obtain ⟨x, hx, hxy⟩ := hy'
        rwa [← hxy, e.symm_apply_apply]
      · have hy' : y ∈ e '' V := hunion.symm ▸ Or.inr hy
        obtain ⟨x, hx, hxy⟩ := hy'
        rwa [← hxy, e.symm_apply_apply]
  rcases hV.2.2 _ _ (isAffineVariety_image_linearEquiv e.symm hV₁)
      (isAffineVariety_image_linearEquiv e.symm hV₂) hunion' with h1 | h2
  · left
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [h1] at hx
      obtain ⟨z, hz, hzx⟩ := hx
      rwa [← hzx, e.apply_symm_apply]
    · intro hy; exact hunion.symm ▸ Or.inl hy
  · right
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [h2] at hx
      obtain ⟨z, hz, hzx⟩ := hx
      rwa [← hzx, e.apply_symm_apply]
    · intro hy; exact hunion.symm ▸ Or.inr hy

theorem varietyDim_image_linearEquiv {K σ τ : Type*} [Field K] [Finite σ] [Finite τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) (V : Set (σ → K)) :
    varietyDim K (e '' V) = varietyDim K V := by
  let iso : IrredSubvariety K V ≃o IrredSubvariety K (e '' V) :=
    { toFun := fun W ↦ ⟨e '' W.1, isIrreducibleVariety_image_linearEquiv e W.2.1,
        Set.image_mono W.2.2⟩
      invFun := fun W ↦ ⟨e.symm '' W.1, isIrreducibleVariety_image_linearEquiv e.symm W.2.1, by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := W.2.2 hy
        rwa [e.symm_apply_apply]⟩
      left_inv := fun W ↦ Subtype.ext <| by ext x; simp [Set.mem_image]
      right_inv := fun W ↦ Subtype.ext <| by ext y; simp [Set.mem_image]
      map_rel_iff' := fun {W₁ W₂} ↦ by
        change e '' W₁.1 ⊆ e '' W₂.1 ↔ W₁.1 ⊆ W₂.1
        exact Set.image_subset_image_iff e.injective }
  have h := Order.krullDim_eq_of_orderIso iso
  simp only [varietyDim, varietyKrullDim, ← h]

/-- Cylinder over an affine variety $V \subseteq K^\sigma$: $\{z : \sigma \oplus \tau \to K \mid
z \circ \mathrm{inl} \in V\}$ is an affine variety. -/
theorem isAffineVariety_cylinder {K σ τ : Type*} [Field K] {V : Set (σ → K)}
    (hV : IsAffineVariety K V) :
    IsAffineVariety K {z : σ ⊕ τ → K | z ∘ Sum.inl ∈ V} := by
  rcases hV with ⟨I, rfl⟩
  refine ⟨I.map (MvPolynomial.rename Sum.inl).toRingHom, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
  constructor
  · intro hz q hq
    refine Submodule.span_induction (p := fun r _ ↦ MvPolynomial.eval z r = 0) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨p, hp, rfl⟩
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval_rename]
      exact hz p hp
    · simp
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro a b _ hb; simp [hb]
  · intro hz p hp
    have h1 := hz (MvPolynomial.rename Sum.inl p) (Ideal.mem_map_of_mem _ hp)
    rwa [MvPolynomial.eval_rename] at h1

/-- **Dimension of a cylinder $V \times K^\tau$**: if $V \subseteq K^\sigma$ is a nonempty affine
variety over an algebraically closed field, then
$\dim(\{z : \sigma \oplus \tau \to K \mid z \circ \mathrm{inl} \in V\}) = \dim V + |\tau|$. -/
theorem varietyDim_cylinder {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Fintype τ]
    {V : Set (σ → K)} (hV : IsAffineVariety K V) (hne : V.Nonempty) :
    varietyDim K {z : σ ⊕ τ → K | z ∘ Sum.inl ∈ V} = varietyDim K V + Fintype.card τ := by
  classical
  let C : Set (σ ⊕ τ → K) := {z : σ ⊕ τ → K | z ∘ Sum.inl ∈ V}
  have hC : IsAffineVariety K C := isAffineVariety_cylinder hV
  have hCne : C.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨Sum.elim x 0, by simpa [C, Function.comp_def] using hx⟩
  let I := varietyIdeal K V
  let A := MvPolynomial σ K ⧸ I
  let eSum : MvPolynomial (σ ⊕ τ) K ≃ₐ[K] MvPolynomial τ (MvPolynomial σ K) :=
    (MvPolynomial.renameEquiv K (Equiv.sumComm σ τ)).trans (MvPolynomial.sumAlgEquiv K τ σ)
  let φ : MvPolynomial (σ ⊕ τ) K →+* MvPolynomial τ A :=
    (MvPolynomial.map (Ideal.Quotient.mk I)).comp eSum.toRingHom
  have hφ_surj : Function.Surjective φ :=
    (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp eSum.surjective
  have hker : RingHom.ker φ = varietyIdeal K C := by
    ext p
    rw [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_iff]
    let q : MvPolynomial τ (MvPolynomial σ K) := eSum p
    have hp_eval (x : σ → K) (y : τ → K) :
        MvPolynomial.aeval (Sum.elim x y) p =
          MvPolynomial.eval y (MvPolynomial.map (MvPolynomial.eval x) q) := by
      have h1 : eSum.symm q = p := eSum.symm_apply_apply p
      rw [← h1, MvPolynomial.aeval_eq_eval]
      induction q using MvPolynomial.induction_on with
      | C r =>
        have hC_eq : eSum.symm (MvPolynomial.C r) = MvPolynomial.rename Sum.inl r := by
          induction r using MvPolynomial.induction_on with
          | C a =>
            simp [eSum, MvPolynomial.sumAlgEquiv_symm_C_C]
          | add a b ha hb =>
            simp only [map_add] at ha hb ⊢
            rw [ha, hb]
          | mul_X a i ha =>
            simp only [map_mul] at ha ⊢
            rw [ha]
            congr 1
            simp [eSum, MvPolynomial.sumAlgEquiv_symm_C_X]
        rw [hC_eq, MvPolynomial.eval_rename, MvPolynomial.map_C, MvPolynomial.eval_C]
        rfl
      | add a b ha hb => simp [ha, hb]
      | mul_X a j ha =>
        have hX_eq : eSum.symm (MvPolynomial.X j) = MvPolynomial.X (Sum.inr j) := by
          simp [eSum, MvPolynomial.sumAlgEquiv_symm_X]
        rw [map_mul, map_mul, map_mul, map_mul, hX_eq, MvPolynomial.eval_X,
          MvPolynomial.map_X, MvPolynomial.eval_X, ha]
        rfl
    have hcoeff_iff : φ p = 0 ↔ ∀ d : τ →₀ ℕ, q.coeff d ∈ I := by
      change MvPolynomial.map (Ideal.Quotient.mk I) q = 0 ↔ _
      rw [MvPolynomial.ext_iff]
      simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        Ideal.Quotient.eq_zero_iff_mem]
    rw [hcoeff_iff]
    constructor
    · intro hq z hz
      have hz' : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
        funext u; cases u <;> rfl
      rw [hz', hp_eval]
      have hmap0 : MvPolynomial.map (MvPolynomial.eval (z ∘ Sum.inl)) q = 0 := by
        ext d
        rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        have := hq d (z ∘ Sum.inl) hz
        rwa [MvPolynomial.aeval_eq_eval] at this
      rw [hmap0, map_zero]
    · intro hz d x hx
      rw [MvPolynomial.aeval_eq_eval]
      have hpoly0 : MvPolynomial.map (MvPolynomial.eval x) q = 0 := by
        apply MvPolynomial.funext
        intro y
        rw [map_zero, ← hp_eval x y]
        exact hz (Sum.elim x y) (by simpa [C, Function.comp_def] using hx)
      have := congrArg (fun r : MvPolynomial τ K ↦ r.coeff d) hpoly0
      simpa only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] using this
  let eRing : (MvPolynomial (σ ⊕ τ) K ⧸ varietyIdeal K C) ≃+* MvPolynomial τ A :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
  have : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing I
  have hkrull : ringKrullDim (MvPolynomial (σ ⊕ τ) K ⧸ varietyIdeal K C) =
      ringKrullDim A + Fintype.card τ := by
    rw [ringKrullDim_eq_of_ringEquiv eRing,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_eq_fintype_card]
  rw [← varietyDim_cast_eq_ringKrullDim hC hCne,
    ← varietyDim_cast_eq_ringKrullDim hV hne] at hkrull
  exact_mod_cast hkrull

private lemma exists_linearEquiv_submodule_eq_zero_coords {K σ : Type*} [Field K] [Finite σ]
    (L : Submodule K (σ → K)) :
    ∃ (c : ℕ) (e : (Fin (Module.finrank K L) ⊕ Fin c → K) ≃ₗ[K] (σ → K)),
      e '' {z | ∀ j : Fin c, z (Sum.inr j) = 0} = (L : Set (σ → K)) := by
  classical
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl L
  let d := Module.finrank K L
  let c := Module.finrank K C
  let bL : Module.Basis (Fin d) K L := Module.finBasis K L
  let bC : Module.Basis (Fin c) K C := Module.finBasis K C
  let bLC : Module.Basis (Fin d ⊕ Fin c) K (σ → K) :=
    (bL.prod bC).map (Submodule.prodEquivOfIsCompl L C hcompl)
  let e : (Fin d ⊕ Fin c → K) ≃ₗ[K] (σ → K) := bLC.equivFun.symm
  have he_single (i : Fin d) : e (Pi.single (Sum.inl i) 1) = (bL i : σ → K) := by
    have h1 : bLC.equivFun (bLC (Sum.inl i)) = Pi.single (Sum.inl i) (1 : K) := by
      ext p; simp [Pi.single_apply, eq_comm]
    have h2 := congrArg bLC.equivFun.symm h1
    rw [LinearEquiv.symm_apply_apply] at h2
    change bLC.equivFun.symm (Pi.single (Sum.inl i) 1) = _
    rw [← h2]
    simp [bLC]
  refine ⟨c, e, ?_⟩
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hrepr : e z = ∑ p : Fin d ⊕ Fin c, z p • e (Pi.single p 1) := by
      conv_lhs =>
        rw [show z = ∑ p : Fin d ⊕ Fin c, z p • Pi.single p (1 : K) by
          funext q; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
    rw [hrepr]
    refine Submodule.sum_mem L fun p _ ↦ ?_
    cases p with
    | inl i =>
      rw [he_single i]
      exact Submodule.smul_mem L _ (bL i).2
    | inr j => rw [hz j, zero_smul]; exact L.zero_mem
  · intro hv
    let z := e.symm v
    refine ⟨z, fun j ↦ ?_, e.apply_symm_apply v⟩
    have hv_eq : v = ∑ i : Fin d, bL.repr ⟨v, hv⟩ i • (bL i : σ → K) := by
      have h := congrArg Subtype.val (bL.sum_repr ⟨v, hv⟩)
      rw [Submodule.coe_sum] at h
      exact h.symm
    have hz_eq : z = fun p : Fin d ⊕ Fin c ↦
        match p with | Sum.inl i => bL.repr ⟨v, hv⟩ i | Sum.inr _ => 0 := by
      apply e.injective
      rw [e.apply_symm_apply]
      conv_rhs =>
        rw [show (fun p : Fin d ⊕ Fin c ↦
            match p with | Sum.inl i => bL.repr ⟨v, hv⟩ i | Sum.inr _ => 0) =
            ∑ i : Fin d, bL.repr ⟨v, hv⟩ i • Pi.single (Sum.inl i) (1 : K) by
          funext p; cases p <;> simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      conv_lhs => rw [hv_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, he_single i]
    rw [hz_eq]

/-- Every linear subspace $L \le K^\sigma$ over an algebraically closed field is an irreducible
affine variety of dimension $\dim_K L$ (`main.tex:281-284`). -/
theorem isIrreducibleVariety_submodule {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    (L : Submodule K (σ → K)) : IsIrreducibleVariety K (L : Set (σ → K)) := by
  classical
  obtain ⟨c, e, hZ_eq⟩ := exists_linearEquiv_submodule_eq_zero_coords L
  let d := Module.finrank K L
  let Z : Set (Fin d ⊕ Fin c → K) := {z | ∀ j : Fin c, z (Sum.inr j) = 0}
  have hZ_var : IsAffineVariety K Z := by
    rw [isAffineVariety_iff_exists_set]
    refine ⟨Set.range (fun j : Fin c ↦ MvPolynomial.X (Sum.inr j)), ?_⟩
    ext z; simp [Z]
  have hZ_irr : IsIrreducibleVariety K Z := by
    rw [isIrreducibleVariety_iff_isPrime hZ_var]
    let φ : MvPolynomial (Fin d ⊕ Fin c) K →+* MvPolynomial (Fin d) K :=
      (MvPolynomial.aeval (fun p : Fin d ⊕ Fin c ↦
        match p with | Sum.inl i => MvPolynomial.X i | Sum.inr _ => 0)).toRingHom
    have hker : varietyIdeal K Z = RingHom.ker φ := by
      ext p
      rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker]
      have heval (x : Fin d → K) :
          MvPolynomial.eval (Sum.elim x (0 : Fin c → K)) p = MvPolynomial.eval x (φ p) := by
        induction p using MvPolynomial.induction_on with
        | C a => simp [φ]
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a u ha =>
          rw [map_mul, map_mul, map_mul, ha]
          cases u <;> simp [φ]
      constructor
      · intro hp
        apply MvPolynomial.funext
        intro x
        rw [map_zero, ← heval x, ← MvPolynomial.aeval_eq_eval]
        exact hp (Sum.elim x 0) (fun _ ↦ rfl)
      · intro hp z hz
        have hz' : z = Sum.elim (z ∘ Sum.inl) 0 := by
          funext u; cases u with
          | inl i => rfl
          | inr j => exact hz j
        rw [hz', MvPolynomial.aeval_eq_eval, heval, hp, map_zero]
    rw [hker]
    exact RingHom.ker_isPrime φ
  rw [← hZ_eq]
  exact isIrreducibleVariety_image_linearEquiv e hZ_irr

theorem varietyDim_submodule {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    (L : Submodule K (σ → K)) :
    varietyDim K (L : Set (σ → K)) = Module.finrank K L := by
  classical
  obtain ⟨c, e, hZ_eq⟩ := exists_linearEquiv_submodule_eq_zero_coords L
  let d := Module.finrank K L
  let Z : Set (Fin d ⊕ Fin c → K) := {z | ∀ j : Fin c, z (Sum.inr j) = 0}
  rw [← hZ_eq, varietyDim_image_linearEquiv]
  have hZ_var : IsAffineVariety K Z := by
    rw [isAffineVariety_iff_exists_set]
    refine ⟨Set.range (fun j : Fin c ↦ MvPolynomial.X (Sum.inr j)), ?_⟩
    ext z; simp [Z]
  have hZ_ne : Z.Nonempty := ⟨0, fun _ ↦ rfl⟩
  rw [varietyDim_eq_ringKrullDim_toNat hZ_var hZ_ne]
  let φ : MvPolynomial (Fin d ⊕ Fin c) K →+* MvPolynomial (Fin d) K :=
    (MvPolynomial.aeval (fun p : Fin d ⊕ Fin c ↦
      match p with | Sum.inl i => MvPolynomial.X i | Sum.inr _ => 0)).toRingHom
  have hφ_surj : Function.Surjective φ := fun q ↦
    ⟨MvPolynomial.rename Sum.inl q, by
      induction q using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, map_mul, ha]; simp [φ]⟩
  have hker : RingHom.ker φ = varietyIdeal K Z := by
    ext p
    rw [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_iff]
    have heval (x : Fin d → K) :
        MvPolynomial.eval (Sum.elim x (0 : Fin c → K)) p = MvPolynomial.eval x (φ p) := by
      induction p using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a u ha =>
        rw [map_mul, map_mul, map_mul, ha]
        cases u <;> simp [φ]
    constructor
    · intro hp z hz
      have hz' : z = Sum.elim (z ∘ Sum.inl) 0 := by
        funext u; cases u with
        | inl i => rfl
        | inr j => exact hz j
      rw [hz', MvPolynomial.aeval_eq_eval, heval, hp, map_zero]
    · intro hp
      apply MvPolynomial.funext
      intro x
      rw [map_zero, ← heval x, ← MvPolynomial.aeval_eq_eval]
      exact hp (Sum.elim x 0) (fun _ ↦ rfl)
  let eRing : (MvPolynomial (Fin d ⊕ Fin c) K ⧸ varietyIdeal K Z) ≃+* MvPolynomial (Fin d) K :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
  rw [ringKrullDim_eq_of_ringEquiv eRing, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

end LinearMapsAndCylinders

end Papers.arxiv_2210_01183
