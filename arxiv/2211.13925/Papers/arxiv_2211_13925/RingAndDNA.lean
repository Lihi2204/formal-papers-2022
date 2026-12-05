module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, Krishna Gopal Benerjee,
   Adrish Banerjee, "On DNA Codes Over the Non-Chain Ring
   $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$", arXiv:2211.13925 (v1),
   https://arxiv.org/abs/2211.13925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.DNACode.Basic
public import PaperLib.RingTheory.LocalRing.ChainRing
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2211_13925.Defs

import Mathlib.Data.Fin.VecNotation

/-!
# Section II: Preliminaries — The Non-Chain Ring $R$ and DNA Sequences

This module formalizes Section II of Shibsankar Das, Krishna Gopal Benerjee,
and Adrish Banerjee, *"On DNA Codes Over the Non-Chain Ring
$\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$"* (`arXiv:2211.13925v1`), building on
`Papers.arxiv_2211_13925.Defs` (`RingR`, `rowCode`) and the canonical DNA coding theory module
`PaperLib.InformationTheory.Coding.DNACode.Basic` (`InformationTheory.Coding`).

## Main declarations

* `Papers.arxiv_2211_13925.RingR.eq_decomp`,
  `Papers.arxiv_2211_13925.RingR.existsUnique_decomp`,
  `Papers.arxiv_2211_13925.RingR.equivMonoidAlgebra`: unique representation
  $x = a + bu + cu^2$ and ring isomorphism with
  `MonoidAlgebra (ZMod 4) (Multiplicative (ZMod 3))`.
* `Papers.arxiv_2211_13925.RingR.unitFinset`,
  `Papers.arxiv_2211_13925.RingR.mem_unitFinset_iff_isUnit`,
  `Papers.arxiv_2211_13925.RingR.card_unitFinset`,
  `Papers.arxiv_2211_13925.RingR.zeroDivisorFinset`,
  `Papers.arxiv_2211_13925.RingR.card_zeroDivisorFinset`: the explicit 24-element unit set
  $\mathcal{U}$ and 40-element non-unit / zero-divisor set $\mathcal{Z}$.
* `Papers.arxiv_2211_13925.RingR.incomparable_principal_ideals`,
  `Papers.arxiv_2211_13925.RingR.not_isChain_ideals`,
  `Papers.arxiv_2211_13925.RingR.not_isLocalRing`,
  `Papers.arxiv_2211_13925.RingR.not_isFiniteChainRing`: non-comparability of ideals of $R$,
  failure of `IsLocalRing`, and failure of `Ring.IsFiniteChainRing`.
* `Papers.arxiv_2211_13925.RingR.rev_mul`,
  `Papers.arxiv_2211_13925.RingR.forall_rev_mul_eq_iff`,
  `Papers.arxiv_2211_13925.RingR.exists_mul_eq_rev`,
  `Papers.arxiv_2211_13925.RingR.rev_mem_span_singleton`: multiplication laws under element
  reversal $x^r = c + bu + au^2$.
* `Papers.arxiv_2211_13925.mem_rowCode_iff`, `Papers.arxiv_2211_13925.row_mem_rowCode`,
  `Papers.arxiv_2211_13925.exampleCAAAGGT`,
  `Papers.arxiv_2211_13925.exampleCAAAGGT_homopolymer_run_three`,
  `Papers.arxiv_2211_13925.exampleCAAAGGT_not_homopolymerRun_four`,
  `Papers.arxiv_2211_13925.exampleCAAAGGT_gcContent`: row-submodule membership and DNA
  benchmark witnesses on `InformationTheory.Coding`.
-/

public section

namespace Papers.arxiv_2211_13925

open Finset Matrix Submodule InformationTheory.Coding

/-! ### 1. Unique decomposition and group-ring isomorphism for $R$ -/

namespace RingR

/-- Every element $x \in R$ decomposes as $x = a + bu + cu^2$ with $a, b, c \in \mathbb{Z}_4$. -/
theorem eq_decomp (x : RingR) :
    x = ofZMod x.a + ofZMod x.b * u + ofZMod x.c * u ^ 2 := by
  ext <;> simp [u_sq]

/-- Every element $x \in R$ can be uniquely expressed as $a + bu + cu^2$ with
$a, b, c \in \mathbb{Z}_4$ (Section II, line 98). -/
theorem existsUnique_decomp (x : RingR) :
    ∃! p : ZMod 4 × ZMod 4 × ZMod 4,
      x = ofZMod p.1 + ofZMod p.2.1 * u + ofZMod p.2.2 * u ^ 2 := by
  refine ⟨(x.a, x.b, x.c), eq_decomp x, ?_⟩
  rintro ⟨a, b, c⟩ h
  have ha : x.a = a := by
    have := congrArg RingR.a h
    simpa [u_sq] using this
  have hb : x.b = b := by
    have := congrArg RingR.b h
    simpa [u_sq] using this
  have hc : x.c = c := by
    have := congrArg RingR.c h
    simpa [u_sq] using this
  rw [ha, hb, hc]

/-- Canonical ring isomorphism between $R = \mathbb{Z}_4 + u\mathbb{Z}_4 + u^2\mathbb{Z}_4$
($u^3 = 1$) and the group ring `MonoidAlgebra (ZMod 4) (Multiplicative (ZMod 3))`. -/
noncomputable def equivMonoidAlgebra :
    RingR ≃+* MonoidAlgebra (ZMod 4) (Multiplicative (ZMod 3)) where
  toFun x :=
    MonoidAlgebra.single (Multiplicative.ofAdd (0 : ZMod 3)) x.a +
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) x.b +
    MonoidAlgebra.single (Multiplicative.ofAdd (2 : ZMod 3)) x.c
  invFun f :=
    ⟨f.coeff (Multiplicative.ofAdd (0 : ZMod 3)),
     f.coeff (Multiplicative.ofAdd (1 : ZMod 3)),
     f.coeff (Multiplicative.ofAdd (2 : ZMod 3))⟩
  left_inv x := by
    have h20 : Multiplicative.ofAdd (2 : ZMod 3) ≠ 1 := by decide
    have h02 : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 2 := by decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    ext <;> simp [h20, h02, h12, h21]
  right_inv f := by
    ext g
    obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
    rcases (by revert k; decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · have h20 : Multiplicative.ofAdd (2 : ZMod 3) ≠ 1 := by decide
      simp [h20]
    · have h21 : (2 : ZMod 3) ≠ 1 := by decide
      simp [h21]
    · have h02 : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 2 := by decide
      have h12 : (1 : ZMod 3) ≠ 2 := by decide
      simp [h02, h12]
  map_add' x y := by
    simp only [RingR.add_a, RingR.add_b, RingR.add_c, MonoidAlgebra.single_add]
    abel
  map_mul' x y := by
    simp only [RingR.mul_a, RingR.mul_b, RingR.mul_c, add_mul, mul_add,
      MonoidAlgebra.single_mul_single, ← ofAdd_add, MonoidAlgebra.single_add]
    have h00 : (0 : ZMod 3) + 0 = 0 := rfl
    have h01 : (0 : ZMod 3) + 1 = 1 := rfl
    have h02 : (0 : ZMod 3) + 2 = 2 := rfl
    have h10 : (1 : ZMod 3) + 0 = 1 := rfl
    have h11 : (1 : ZMod 3) + 1 = 2 := rfl
    have h12 : (1 : ZMod 3) + 2 = 0 := rfl
    have h20 : (2 : ZMod 3) + 0 = 2 := rfl
    have h21 : (2 : ZMod 3) + 1 = 0 := rfl
    have h22 : (2 : ZMod 3) + 2 = 1 := rfl
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    abel

/-! ### 2. Units, zero divisors, and non-chain ideal structure of $R$ -/

/-- The explicit set $\mathcal{U}$ of all $24$ unit elements of $R$ listed in Section II,
line 101. -/
@[expose] def unitFinset : Finset RingR :=
  { ⟨0, 2, 3⟩, ⟨0, 3, 0⟩, ⟨0, 3, 2⟩, ⟨1, 0, 0⟩, ⟨1, 0, 2⟩, ⟨1, 2, 0⟩,
    ⟨1, 2, 2⟩, ⟨2, 0, 1⟩, ⟨2, 0, 3⟩, ⟨2, 1, 0⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1⟩,
    ⟨2, 2, 3⟩, ⟨2, 3, 0⟩, ⟨2, 3, 2⟩, ⟨3, 0, 0⟩, ⟨3, 0, 2⟩, ⟨3, 2, 0⟩,
    ⟨3, 2, 2⟩, ⟨0, 0, 1⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩ }

/-- There are $24$ unit elements in $\mathcal{U}$ (Section II, lines 100–101). -/
@[simp]
theorem card_unitFinset : unitFinset.card = 24 := by
  decide

/-- An element $x \in R$ belongs to $\mathcal{U}$ if and only if $x$ has a multiplicative inverse
in $R$ ($\exists y \in R, x y = 1$). -/
theorem mem_unitFinset_iff_exists_mul_eq_one (x : RingR) :
    x ∈ unitFinset ↔ ∃ y : RingR, x * y = 1 := by
  rcases x with ⟨a, b, c⟩
  rw [exists_iff]
  revert a b c
  decide

/-- An element $x \in R$ belongs to $\mathcal{U}$ if and only if `IsUnit x`. -/
@[simp]
theorem mem_unitFinset_iff_isUnit (x : RingR) :
    x ∈ unitFinset ↔ IsUnit x := by
  rw [mem_unitFinset_iff_exists_mul_eq_one, isUnit_iff_exists_inv]

/-- The set $\mathcal{Z} = R \setminus \mathcal{U}$ of the $40$ non-unit (zero-divisor) elements
of $R$ (Section II, line 100). -/
@[expose] def zeroDivisorFinset : Finset RingR :=
  Finset.univ \ unitFinset

/-- An element $x \in R$ belongs to $\mathcal{Z}$ if and only if $x$ is not a unit. -/
theorem mem_zeroDivisorFinset_iff (x : RingR) :
    x ∈ zeroDivisorFinset ↔ ¬ IsUnit x := by
  simp [zeroDivisorFinset]

/-- There are $40$ non-unit elements (zero divisors) in $R$ (Section II, line 100). -/
@[simp]
theorem card_zeroDivisorFinset : zeroDivisorFinset.card = 40 := by
  have hsub : unitFinset ⊆ (Finset.univ : Finset RingR) := Finset.subset_univ _
  rw [zeroDivisorFinset, Finset.card_sdiff_of_subset hsub, Finset.card_univ, card_eq,
    card_unitFinset]

/-- Every non-unit $x \in \mathcal{Z}$ is a zero divisor ($\exists y \neq 0, x y = 0$). -/
theorem mem_zeroDivisorFinset_iff_exists_mul_eq_zero (x : RingR) :
    x ∈ zeroDivisorFinset ↔ ∃ y : RingR, y ≠ 0 ∧ x * y = 0 := by
  rw [mem_zeroDivisorFinset_iff, ← mem_unitFinset_iff_isUnit, exists_iff]
  rcases x with ⟨a, b, c⟩
  revert a b c
  decide

/-- Two incomparable principal ideals of $R$: $\langle 1 + u + u^2 \rangle$ and
$\langle 2u + 2u^2 \rangle$ are neither contained in one another. -/
theorem incomparable_principal_ideals :
    ¬ (Ideal.span ({(⟨1, 1, 1⟩ : RingR)} : Set RingR) ≤
        Ideal.span ({(⟨0, 2, 2⟩ : RingR)} : Set RingR)) ∧
    ¬ (Ideal.span ({(⟨0, 2, 2⟩ : RingR)} : Set RingR) ≤
        Ideal.span ({(⟨1, 1, 1⟩ : RingR)} : Set RingR)) := by
  constructor
  · intro h
    have hmem : (⟨1, 1, 1⟩ : RingR) ∈ Ideal.span ({(⟨0, 2, 2⟩ : RingR)} : Set RingR) :=
      h (Ideal.subset_span (Set.mem_singleton _))
    rw [Ideal.mem_span_singleton', exists_iff] at hmem
    revert hmem
    decide
  · intro h
    have hmem : (⟨0, 2, 2⟩ : RingR) ∈ Ideal.span ({(⟨1, 1, 1⟩ : RingR)} : Set RingR) :=
      h (Ideal.subset_span (Set.mem_singleton _))
    rw [Ideal.mem_span_singleton', exists_iff] at hmem
    revert hmem
    decide

/-- Ideals of $R$ are not comparable under inclusion; hence $R$ is a non-chain ring
(Section II, line 99). -/
theorem not_isChain_ideals :
    ¬ IsChain (· ≤ ·) (Set.univ : Set (Ideal RingR)) := by
  intro hchain
  have h1 : Ideal.span ({(⟨1, 1, 1⟩ : RingR)} : Set RingR) ∈ (Set.univ : Set (Ideal RingR)) :=
    Set.mem_univ _
  have h2 : Ideal.span ({(⟨0, 2, 2⟩ : RingR)} : Set RingR) ∈ (Set.univ : Set (Ideal RingR)) :=
    Set.mem_univ _
  obtain ⟨hnot12, hnot21⟩ := incomparable_principal_ideals
  have hne :
      Ideal.span ({(⟨1, 1, 1⟩ : RingR)} : Set RingR) ≠
        Ideal.span ({(⟨0, 2, 2⟩ : RingR)} : Set RingR) :=
    fun heq ↦ hnot12 (le_of_eq heq)
  rcases hchain h1 h2 hne with hle | hge
  · exact hnot12 hle
  · exact hnot21 hge

/-- The ring $R$ is not a local ring (witnessed by the non-trivial idempotent
$e = 3 + 3u + 3u^2$, or equivalently by $e + (1 - e) = 1$ with neither summand a unit). -/
theorem not_isLocalRing : ¬ IsLocalRing RingR := by
  intro hloc
  have he : IsIdempotentElem (⟨3, 3, 3⟩ : RingR) := by
    change (⟨3, 3, 3⟩ : RingR) * ⟨3, 3, 3⟩ = ⟨3, 3, 3⟩
    decide
  rcases he.eq_zero_or_eq_one_of_isLocalRing with h0 | h1
  · revert h0
    decide
  · revert h1
    decide

/-- $R$ is not a finite chain ring in the sense of `Ring.IsFiniteChainRing`
(Section II, line 99). -/
theorem not_isFiniteChainRing : ¬ Ring.IsFiniteChainRing RingR :=
  fun h ↦ not_isLocalRing h.toIsLocalRing

/-! ### 3. Multiplication laws under element reversal $x^r = c + bu + au^2$ -/

/-- Reversal of a product satisfies $(a \cdot x)^r = \bar{a} \cdot x^r$ for all $a, x \in R$. -/
theorem rev_mul (a x : RingR) : (a * x).rev = a.conj * x.rev := by
  ext <;> simp <;> ring

/-- For $a \in R$, $(a \cdot x)^r = a \cdot x^r$ holds for all $x \in R$ if and only if
$\bar{a} = a$ (i.e., $a.b = a.c$, which holds in particular for all $a \in \mathbb{Z}_4$). -/
theorem forall_rev_mul_eq_iff (a : RingR) :
    (∀ x : RingR, (a * x).rev = a * x.rev) ↔ a.conj = a := by
  rw [forall_iff]
  rcases a with ⟨a₀, a₁, a₂⟩
  revert a₀ a₁ a₂
  decide

/-- For every $z \in R$, there exists $a \in R$ such that $a \cdot z = z^r$. -/
theorem exists_mul_eq_rev (z : RingR) : ∃ a : RingR, a * z = z.rev := by
  rw [exists_iff]
  rcases z with ⟨z₀, z₁, z₂⟩
  revert z₀ z₁ z₂
  decide

/-- For every $z \in R$, $z^r \in \langle z \rangle$ (`Ideal.span {z}`). -/
theorem rev_mem_span_singleton (z : RingR) :
    z.rev ∈ Ideal.span ({z} : Set RingR) := by
  rw [Ideal.mem_span_singleton']
  exact exists_mul_eq_rev z

end RingR

/-! ### 4. Row-submodule membership on `rowCode` -/

/-- Membership in $\langle G \rangle$: $\mathbf{y} \in \langle G \rangle$ if and only if
$\mathbf{y} = \sum_{i=1}^k a_i \cdot \mathbf{g}_i$ for some $a \in R^k$. -/
theorem mem_rowCode_iff {k n : ℕ} (G : Matrix (Fin k) (Fin n) RingR)
    (y : Fin n → RingR) :
    y ∈ rowCode G ↔ ∃ a : Fin k → RingR, ∑ i : Fin k, a i • G i = y := by
  simp [rowCode_def, Matrix.vecMul_eq_sum]

/-- Every row $\mathbf{g}_i$ of $G$ belongs to the row submodule $\langle G \rangle$. -/
theorem row_mem_rowCode {k n : ℕ} (G : Matrix (Fin k) (Fin n) RingR) (i : Fin k) :
    G i ∈ rowCode G := by
  rw [mem_rowCode_iff]
  refine ⟨Pi.single i 1, ?_⟩
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-! ### 5. DNA benchmark sequence `CAAAGGT` (Section II, line 124) -/

/-- The benchmark DNA sequence `CAAAGGT` of length $7$ from Section II, line 124. -/
@[expose] def exampleCAAAGGT : DNAWord 7 :=
  ![.C, .A, .A, .A, .G, .G, .T]

/-- The DNA sequence `CAAAGGT` of length $7$ has a homopolymer of maximum run-length $3$: it has a
homopolymer run of length $3$ (`AAA`) and is free of homopolymers of run-length more than $3$
(Section II, line 124). -/
theorem exampleCAAAGGT_homopolymer_run_three :
    HasHomopolymerRun exampleCAAAGGT 3 ∧ HomopolymerFreeAbove exampleCAAAGGT 3 := by
  rw [homopolymerFreeAbove_iff_not_hasHomopolymerRun_succ]
  decide

/-- The DNA sequence `CAAAGGT` has no homopolymer run of length $4$. -/
theorem exampleCAAAGGT_not_homopolymerRun_four :
    ¬ HasHomopolymerRun exampleCAAAGGT 4 := by
  decide

/-- The GC-content of `CAAAGGT` is $3$ (one `C` and two `G`s). -/
theorem exampleCAAAGGT_gcContent :
    gcContent exampleCAAAGGT = 3 := by
  decide

end Papers.arxiv_2211_13925
