module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Couceiro, Erkko Lehtonen, "Galois
   theory for analogical classifiers", arXiv:2205.04593 (v1), https://arxiv.org/abs/2205.04593.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics
public import Papers.arxiv_2205_04593.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Formal Models of Analogy, Axiomatic Postulates, and Antić's Algebraic Framework

This module formalizes the axiomatic postulates for analogical proportions, their logical
implications, the complete verification of these postulates on Antić's five Boolean models of
analogy $R_1, \dots, R_5$, and Antić's model-theoretic framework of term justifications and
analogical proportions over first-order structures from Section 1 and Section 3 of Miguel Couceiro
and Erkko Lehtonen, *Galois theory for analogical classifiers* (`arXiv:2205.04593v1`). All proofs
are carried out under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_04593.IsAnalogySymmetric`,
  `Papers.arxiv_2205_04593.HasCentralPermutation`,
  `Papers.arxiv_2205_04593.IsAnalogyReflexive`,
  `Papers.arxiv_2205_04593.HasAnalogyIdentity`,
  `Papers.arxiv_2205_04593.HasInternalReversal`,
  `Papers.arxiv_2205_04593.HasExtremePermutation`,
  `Papers.arxiv_2205_04593.HasExternalReversal`,
  `Papers.arxiv_2205_04593.HasStrongInnerReflexivity`,
  `Papers.arxiv_2205_04593.HasStrongReflexivity`,
  `Papers.arxiv_2205_04593.HasAnalogyUniqueness`,
  `Papers.arxiv_2205_04593.IsLepageAnalogy`: axiomatic postulates for analogical proportions
  $R \subseteq A^4$ and Lepage's three-postulate system.
- `Papers.arxiv_2205_04593.hasAnalogyIdentity_of_reflexive_centralPermutation`,
  `Papers.arxiv_2205_04593.hasInternalReversal_of_symmetric_centralPermutation`,
  `Papers.arxiv_2205_04593.hasExtremePermutation_of_symmetric_centralPermutation`,
  `Papers.arxiv_2205_04593.IsLepageAnalogy.hasAnalogyIdentity`,
  `Papers.arxiv_2205_04593.IsLepageAnalogy.hasInternalReversal`,
  `Papers.arxiv_2205_04593.IsLepageAnalogy.hasExtremePermutation`: derivations of identity,
  internal reversal, and extreme permutation from Lepage's postulates.
- `Papers.arxiv_2205_04593.isAnalogyReflexive_boolR1` ..
  `Papers.arxiv_2205_04593.not_hasExtremePermutation_boolR3`: complete classification of which
  axiomatic postulates hold or fail for Antić's five Boolean analogy models $R_1, \dots, R_5$.
- `Papers.arxiv_2205_04593.IsTermJustification`,
  `Papers.arxiv_2205_04593.justificationSet`,
  `Papers.arxiv_2205_04593.IsAnticHeterogeneousProportion`,
  `Papers.arxiv_2205_04593.anticAnalogyModel`,
  `Papers.arxiv_2205_04593.algebraLanguage`,
  `Papers.arxiv_2205_04593.anticAnalogies`,
  `Papers.arxiv_2205_04593.anticAnalogyModel_mem_anticAnalogies`,
  `Papers.arxiv_2205_04593.boolR5_mem_anticAnalogies`: Antić's algebraic framework of term
  justifications $s \to t$, formal models of analogy over first-order $L$-structures, and the
  family $\mathcal{A}_A$ of single-domain analogies on $A$.
- `Papers.arxiv_2205_04593.hasInternalReversal_anticAnalogyModel`,
  `Papers.arxiv_2205_04593.isAnalogySymmetric_anticAnalogyModel`,
  `Papers.arxiv_2205_04593.hasExternalReversal_anticAnalogyModel`,
  `Papers.arxiv_2205_04593.isAnalogyReflexive_anticAnalogyModel`,
  `Papers.arxiv_2205_04593.exists_not_hasExtremePermutation_anticAnalogyModel`,
  `Papers.arxiv_2205_04593.exists_mem_anticAnalogies_not_hasExtremePermutation`: universal
  satisfaction of internal reversal, symmetry, external reversal, and reflexivity by Antić's formal
  models of analogy, together with counterexamples to extreme permutation.

## Source correspondence

- Section 1, lines 143–146: `IsAnalogySymmetric`, `HasCentralPermutation`,
  `HasStrongInnerReflexivity`, `HasStrongReflexivity`.
- Section 3, lines 340–345: `IsAnalogyReflexive`, `HasAnalogyIdentity`,
  `HasInternalReversal`, `HasExtremePermutation`, `HasExternalReversal`, `HasAnalogyUniqueness`,
  `IsLepageAnalogy`, `hasAnalogyIdentity_of_reflexive_centralPermutation`,
  `hasInternalReversal_of_symmetric_centralPermutation`,
  `hasExtremePermutation_of_symmetric_centralPermutation`.
- Section 3, lines 346–360: `IsTermJustification`, `justificationSet`,
  `IsAnticHeterogeneousProportion`, `anticAnalogyModel`, `algebraLanguage`, `anticAnalogies`,
  `anticAnalogyModel_mem_anticAnalogies`, `boolR5_mem_anticAnalogies`,
  `hasInternalReversal_anticAnalogyModel`, `isAnalogySymmetric_anticAnalogyModel`,
  `hasExternalReversal_anticAnalogyModel`, `isAnalogyReflexive_anticAnalogyModel`,
  `exists_not_hasExtremePermutation_anticAnalogyModel`,
  `exists_mem_anticAnalogies_not_hasExtremePermutation`.
- Section 3, Example 5, lines 353 & 361–407:
  postulate verification and counterexamples for `boolR1`, `boolR2`, `boolR3`, `boolR4`, `boolR5`.

## Formalization Notes

- Section 3, line 353 remarks: *"Note that every analogy fulfills internal reversal and extreme
  permutation."* While every Antić analogy model (`anticAnalogyModel`) and all five Boolean models
  $R_1, \dots, R_5$ fulfill internal reversal (`hasInternalReversal_anticAnalogyModel`,
  `hasInternalReversal_boolR1`..`hasInternalReversal_boolR5`), as well as symmetry
  (`isAnalogySymmetric_anticAnalogyModel`) and external reversal $a:b::c:d \implies d:c::b:a$
  (`hasExternalReversal_anticAnalogyModel`), extreme permutation ($a:b::c:d \implies d:b::c:a$)
  requires central permutation and fails both for single-domain Antić analogy models over
  `Fin 3` (`exists_not_hasExtremePermutation_anticAnalogyModel`,
  `exists_mem_anticAnalogies_not_hasExtremePermutation`) and for the Boolean models $R_1$, $R_2$,
  and $R_3$ (`not_hasExtremePermutation_boolR1`, `not_hasExtremePermutation_boolR2`,
  `not_hasExtremePermutation_boolR3`).
-/

@[expose] public section

namespace Papers.arxiv_2205_04593

universe u w₁ w₂

open FirstOrder FirstOrder.Language

/-! ### Axiomatic postulates for analogical proportions -/

/-- Symmetry postulate for an analogical proportion $R \subseteq A^4$:
if $a:b::c:d$, then $c:d::a:b$. -/
def IsAnalogySymmetric {A : Type*} (R : QuatRel A) : Prop :=
  ∀ a b c d : A, quatTuple a b c d ∈ R → quatTuple c d a b ∈ R

/-- Central permutation postulate for an analogical proportion $R \subseteq A^4$:
if $a:b::c:d$, then $a:c::b:d$. -/
def HasCentralPermutation {A : Type*} (R : QuatRel A) : Prop :=
  ∀ a b c d : A, quatTuple a b c d ∈ R → quatTuple a c b d ∈ R

/-- Reflexivity postulate for an analogical proportion $R \subseteq A^4$:
$a:b::a:b$ holds for all $a, b \in A$. -/
def IsAnalogyReflexive {A : Type*} (R : QuatRel A) : Prop :=
  ∀ a b : A, quatTuple a b a b ∈ R

/-- Identity postulate for an analogical proportion $R \subseteq A^4$:
$a:a::b:b$ holds for all $a, b \in A$. -/
def HasAnalogyIdentity {A : Type*} (R : QuatRel A) : Prop :=
  ∀ a b : A, quatTuple a a b b ∈ R

/-- Internal reversal postulate for an analogical proportion $R \subseteq A^4$:
if $a:b::c:d$, then $b:a::d:c$. -/
def HasInternalReversal {A : Type*} (R : QuatRel A) : Prop :=
  ∀ a b c d : A, quatTuple a b c d ∈ R → quatTuple b a d c ∈ R

/-- Extreme permutation postulate for an analogical proportion $R \subseteq A^4$:
if $a:b::c:d$, then $d:b::c:a$. -/
def HasExtremePermutation {A : Type*} (R : QuatRel A) : Prop :=
  ∀ a b c d : A, quatTuple a b c d ∈ R → quatTuple d b c a ∈ R

/-- External reversal (antidirection) property for an analogical proportion $R \subseteq A^4$:
if $a:b::c:d$, then $d:c::b:a$. -/
def HasExternalReversal {A : Type*} (R : QuatRel A) : Prop :=
  ∀ a b c d : A, quatTuple a b c d ∈ R → quatTuple d c b a ∈ R

/-- Strong inner reflexivity postulate for an analogical proportion $R \subseteq A^4$:
if $a:a::c:d$, then $d = c$. -/
def HasStrongInnerReflexivity {A : Type*} (R : QuatRel A) : Prop :=
  ∀ a c d : A, quatTuple a a c d ∈ R → d = c

/-- Strong reflexivity postulate for an analogical proportion $R \subseteq A^4$:
if $a:b::a:d$, then $d = b$. -/
def HasStrongReflexivity {A : Type*} (R : QuatRel A) : Prop :=
  ∀ a b d : A, quatTuple a b a d ∈ R → d = b

/-- Uniqueness postulate for an analogical proportion $R \subseteq A^4$:
if $a:b::c:d$ and $a:b::c:d'$, then $d = d'$. -/
def HasAnalogyUniqueness {A : Type*} (R : QuatRel A) : Prop :=
  ∀ a b c d d' : A, quatTuple a b c d ∈ R → quatTuple a b c d' ∈ R → d = d'

/-- A quaternary relation $R \subseteq A^4$ satisfies Lepage's axiomatic postulates if it is
reflexive, symmetric, and closed under central permutation. -/
def IsLepageAnalogy {A : Type*} (R : QuatRel A) : Prop :=
  IsAnalogyReflexive R ∧ IsAnalogySymmetric R ∧ HasCentralPermutation R

/-! ### Logical implications between axiomatic postulates -/

/-- Reflexivity and central permutation imply the identity postulate $a:a::b:b$. -/
theorem hasAnalogyIdentity_of_reflexive_centralPermutation {A : Type*} {R : QuatRel A}
    (hrefl : IsAnalogyReflexive R) (hcp : HasCentralPermutation R) :
    HasAnalogyIdentity R :=
  fun a b ↦ hcp a b a b (hrefl a b)

/-- Identity and central permutation imply the reflexivity postulate $a:b::a:b$. -/
theorem isAnalogyReflexive_of_identity_centralPermutation {A : Type*} {R : QuatRel A}
    (hid : HasAnalogyIdentity R) (hcp : HasCentralPermutation R) :
    IsAnalogyReflexive R :=
  fun a b ↦ hcp a a b b (hid a b)

/-- Symmetry and central permutation imply internal reversal ($a:b::c:d \implies b:a::d:c$). -/
theorem hasInternalReversal_of_symmetric_centralPermutation {A : Type*} {R : QuatRel A}
    (hsym : IsAnalogySymmetric R) (hcp : HasCentralPermutation R) :
    HasInternalReversal R :=
  fun a b c d h ↦ hcp b d a c (hsym a c b d (hcp a b c d h))

/-- Symmetry and internal reversal imply external reversal ($a:b::c:d \implies d:c::b:a$). -/
theorem hasExternalReversal_of_symmetric_internalReversal {A : Type*} {R : QuatRel A}
    (hsym : IsAnalogySymmetric R) (hir : HasInternalReversal R) :
    HasExternalReversal R :=
  fun a b c d h ↦ hsym b a d c (hir a b c d h)

/-- Symmetry and central permutation imply extreme permutation ($a:b::c:d \implies d:b::c:a$). -/
theorem hasExtremePermutation_of_symmetric_centralPermutation {A : Type*} {R : QuatRel A}
    (hsym : IsAnalogySymmetric R) (hcp : HasCentralPermutation R) :
    HasExtremePermutation R := by
  have hir := hasInternalReversal_of_symmetric_centralPermutation hsym hcp
  intro a b c d h
  exact hcp d c b a (hsym b a d c (hir a b c d h))

/-- Symmetry and extreme permutation imply internal reversal ($a:b::c:d \implies b:a::d:c$). -/
theorem hasInternalReversal_of_symmetric_extremePermutation {A : Type*} {R : QuatRel A}
    (hsym : IsAnalogySymmetric R) (hep : HasExtremePermutation R) :
    HasInternalReversal R :=
  fun a b c d h ↦ hep c a d b (hsym d b c a (hep a b c d h))

/-- Symmetry and extreme permutation imply central permutation ($a:b::c:d \implies a:c::b:d$). -/
theorem hasCentralPermutation_of_symmetric_extremePermutation {A : Type*} {R : QuatRel A}
    (hsym : IsAnalogySymmetric R) (hep : HasExtremePermutation R) :
    HasCentralPermutation R := by
  have hir := hasInternalReversal_of_symmetric_extremePermutation hsym hep
  intro a b c d h
  exact hep d c b a (hsym b a d c (hir a b c d h))

/-- Every Lepage analogy is reflexive. -/
theorem IsLepageAnalogy.isAnalogyReflexive {A : Type*} {R : QuatRel A}
    (hR : IsLepageAnalogy R) : IsAnalogyReflexive R :=
  hR.1

/-- Every Lepage analogy is symmetric. -/
theorem IsLepageAnalogy.isAnalogySymmetric {A : Type*} {R : QuatRel A}
    (hR : IsLepageAnalogy R) : IsAnalogySymmetric R :=
  hR.2.1

/-- Every Lepage analogy satisfies central permutation. -/
theorem IsLepageAnalogy.hasCentralPermutation {A : Type*} {R : QuatRel A}
    (hR : IsLepageAnalogy R) : HasCentralPermutation R :=
  hR.2.2

/-- Every Lepage analogy satisfies the identity postulate $a:a::b:b$. -/
theorem IsLepageAnalogy.hasAnalogyIdentity {A : Type*} {R : QuatRel A}
    (hR : IsLepageAnalogy R) : HasAnalogyIdentity R :=
  hasAnalogyIdentity_of_reflexive_centralPermutation hR.1 hR.2.2

/-- Every Lepage analogy satisfies internal reversal ($a:b::c:d \implies b:a::d:c$). -/
theorem IsLepageAnalogy.hasInternalReversal {A : Type*} {R : QuatRel A}
    (hR : IsLepageAnalogy R) : HasInternalReversal R :=
  hasInternalReversal_of_symmetric_centralPermutation hR.2.1 hR.2.2

/-- Every Lepage analogy satisfies extreme permutation ($a:b::c:d \implies d:b::c:a$). -/
theorem IsLepageAnalogy.hasExtremePermutation {A : Type*} {R : QuatRel A}
    (hR : IsLepageAnalogy R) : HasExtremePermutation R :=
  hasExtremePermutation_of_symmetric_centralPermutation hR.2.1 hR.2.2

/-- Every Lepage analogy satisfies external reversal ($a:b::c:d \implies d:c::b:a$). -/
theorem IsLepageAnalogy.hasExternalReversal {A : Type*} {R : QuatRel A}
    (hR : IsLepageAnalogy R) : HasExternalReversal R :=
  hasExternalReversal_of_symmetric_internalReversal hR.2.1 hR.hasInternalReversal

/-- Strong reflexivity and central permutation imply strong inner reflexivity. -/
theorem hasStrongInnerReflexivity_of_strongReflexivity_centralPermutation {A : Type*}
    {R : QuatRel A} (hsr : HasStrongReflexivity R) (hcp : HasCentralPermutation R) :
    HasStrongInnerReflexivity R :=
  fun a c d h ↦ hsr a c d (hcp a a c d h)

/-- Strong inner reflexivity and central permutation imply strong reflexivity. -/
theorem hasStrongReflexivity_of_strongInnerReflexivity_centralPermutation {A : Type*}
    {R : QuatRel A} (hsir : HasStrongInnerReflexivity R) (hcp : HasCentralPermutation R) :
    HasStrongReflexivity R :=
  fun a b d h ↦ hsir a b d (hcp a b a d h)

/-- Reflexivity and uniqueness imply strong reflexivity. -/
theorem hasStrongReflexivity_of_reflexive_uniqueness {A : Type*} {R : QuatRel A}
    (hrefl : IsAnalogyReflexive R) (huniq : HasAnalogyUniqueness R) :
    HasStrongReflexivity R :=
  fun a b d h ↦ huniq a b a d b h (hrefl a b)

/-- Identity and uniqueness imply strong inner reflexivity. -/
theorem hasStrongInnerReflexivity_of_identity_uniqueness {A : Type*} {R : QuatRel A}
    (hid : HasAnalogyIdentity R) (huniq : HasAnalogyUniqueness R) :
    HasStrongInnerReflexivity R :=
  fun a c d h ↦ huniq a a c d c h (hid a c)

/-- Under strong reflexivity, any two solutions to a reflexive instance $a:b::a:x$ are equal to
$b$ and hence equal to each other. -/
theorem HasStrongReflexivity.eq_of_mem {A : Type*} {R : QuatRel A}
    (hsr : HasStrongReflexivity R) {a b d d' : A}
    (hd : quatTuple a b a d ∈ R) (hd' : quatTuple a b a d' ∈ R) : d = d' :=
  (hsr a b d hd).trans (hsr a b d' hd').symm

/-! ### Verification of postulates on Antić's five Boolean models of analogy -/

/-- Antić's Boolean analogy $R_1$ is reflexive. -/
theorem isAnalogyReflexive_boolR1 : IsAnalogyReflexive boolR1 :=
  fun a b ↦ (mem_boolR1_iff (quatTuple a b a b)).mpr id

/-- Antić's Boolean analogy $R_2$ is reflexive. -/
theorem isAnalogyReflexive_boolR2 : IsAnalogyReflexive boolR2 :=
  fun a b ↦ (mem_boolR2_iff (quatTuple a b a b)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Antić's Boolean analogy $R_3$ is reflexive. -/
theorem isAnalogyReflexive_boolR3 : IsAnalogyReflexive boolR3 :=
  fun a b ↦ (mem_boolR3_iff (quatTuple a b a b)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Antić's Boolean analogy $R_4$ is reflexive. -/
theorem isAnalogyReflexive_boolR4 : IsAnalogyReflexive boolR4 :=
  fun a b ↦ (mem_boolR4_iff (quatTuple a b a b)).mpr (Or.inr ⟨rfl, rfl⟩)

/-- Antić's Boolean analogy $R_5$ is reflexive. -/
theorem isAnalogyReflexive_boolR5 : IsAnalogyReflexive boolR5 :=
  fun a b ↦ (mem_boolR5_iff (quatTuple a b a b)).mpr rfl

/-- Antić's Boolean analogy $R_1$ satisfies the identity postulate $a:a::b:b$. -/
theorem hasAnalogyIdentity_boolR1 : HasAnalogyIdentity boolR1 :=
  fun a b ↦ (mem_boolR1_iff (quatTuple a a b b)).mpr (fun _ ↦ rfl)

/-- Antić's Boolean analogy $R_2$ satisfies the identity postulate $a:a::b:b$. -/
theorem hasAnalogyIdentity_boolR2 : HasAnalogyIdentity boolR2 :=
  fun a b ↦ (mem_boolR2_iff (quatTuple a a b b)).mpr (Or.inl ⟨rfl, rfl⟩)

/-- Antić's Boolean analogy $R_3$ satisfies the identity postulate $a:a::b:b$. -/
theorem hasAnalogyIdentity_boolR3 : HasAnalogyIdentity boolR3 :=
  fun a b ↦ (mem_boolR3_iff (quatTuple a a b b)).mpr (Or.inl ⟨rfl, rfl⟩)

/-- Antić's Boolean analogy $R_4$ satisfies the identity postulate $a:a::b:b$. -/
theorem hasAnalogyIdentity_boolR4 : HasAnalogyIdentity boolR4 :=
  fun a b ↦ (mem_boolR4_iff (quatTuple a a b b)).mpr (Or.inl ⟨rfl, rfl⟩)

/-- Antić's Boolean analogy $R_5$ satisfies the identity postulate $a:a::b:b$. -/
theorem hasAnalogyIdentity_boolR5 : HasAnalogyIdentity boolR5 := by
  intro a b
  rw [mem_boolR5_iff]
  cases a <;> cases b <;> rfl

/-- Antić's Boolean analogy $R_1$ satisfies internal reversal ($a:b::c:d \implies b:a::d:c$). -/
theorem hasInternalReversal_boolR1 : HasInternalReversal boolR1 := by
  intro a b c d
  simp only [mem_boolR1_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  exact fun h hba ↦ (h hba.symm).symm

/-- Antić's Boolean analogy $R_2$ satisfies internal reversal ($a:b::c:d \implies b:a::d:c$). -/
theorem hasInternalReversal_boolR2 : HasInternalReversal boolR2 := by
  intro a b c d
  simp only [mem_boolR2_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Antić's Boolean analogy $R_3$ satisfies internal reversal ($a:b::c:d \implies b:a::d:c$). -/
theorem hasInternalReversal_boolR3 : HasInternalReversal boolR3 := by
  intro a b c d
  simp only [mem_boolR3_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Antić's Boolean analogy $R_4$ satisfies internal reversal ($a:b::c:d \implies b:a::d:c$). -/
theorem hasInternalReversal_boolR4 : HasInternalReversal boolR4 := by
  intro a b c d
  simp only [mem_boolR4_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Antić's Boolean analogy $R_5$ satisfies internal reversal ($a:b::c:d \implies b:a::d:c$). -/
theorem hasInternalReversal_boolR5 : HasInternalReversal boolR5 := by
  intro a b c d
  simp only [mem_boolR5_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Antić's Boolean analogy $R_4$ is symmetric. -/
theorem isAnalogySymmetric_boolR4 : IsAnalogySymmetric boolR4 := by
  intro a b c d
  simp only [mem_boolR4_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Antić's Boolean analogy $R_5$ is symmetric. -/
theorem isAnalogySymmetric_boolR5 : IsAnalogySymmetric boolR5 := by
  intro a b c d
  simp only [mem_boolR5_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  exact Eq.symm

/-- Antić's Boolean analogy $R_4$ satisfies central permutation. -/
theorem hasCentralPermutation_boolR4 : HasCentralPermutation boolR4 := by
  intro a b c d
  simp only [mem_boolR4_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Antić's Boolean analogy $R_5$ satisfies central permutation. -/
theorem hasCentralPermutation_boolR5 : HasCentralPermutation boolR5 := by
  intro a b c d
  simp only [mem_boolR5_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Antić's Boolean analogy $R_4$ satisfies Lepage's axiomatic postulates. -/
theorem isLepageAnalogy_boolR4 : IsLepageAnalogy boolR4 :=
  ⟨isAnalogyReflexive_boolR4, isAnalogySymmetric_boolR4, hasCentralPermutation_boolR4⟩

/-- Antić's Boolean analogy $R_5$ satisfies Lepage's axiomatic postulates. -/
theorem isLepageAnalogy_boolR5 : IsLepageAnalogy boolR5 :=
  ⟨isAnalogyReflexive_boolR5, isAnalogySymmetric_boolR5, hasCentralPermutation_boolR5⟩

/-- Antić's Boolean analogy $R_4$ satisfies extreme permutation. -/
theorem hasExtremePermutation_boolR4 : HasExtremePermutation boolR4 :=
  isLepageAnalogy_boolR4.hasExtremePermutation

/-- Antić's Boolean analogy $R_5$ satisfies extreme permutation. -/
theorem hasExtremePermutation_boolR5 : HasExtremePermutation boolR5 :=
  isLepageAnalogy_boolR5.hasExtremePermutation

/-- Antić's Boolean analogy $R_1$ does not satisfy extreme permutation:
$(1, 0, 0, 0) \in R_1$, whereas $(0, 0, 0, 1) \notin R_1$. -/
theorem not_hasExtremePermutation_boolR1 : ¬ HasExtremePermutation boolR1 :=
  fun h ↦ (by decide : quatTuple false false false true ∉ boolR1)
    (h true false false false (by decide))

/-- Antić's Boolean analogy $R_2$ does not satisfy extreme permutation:
$(1, 0, 0, 0) \in R_2$, whereas $(0, 0, 0, 1) \notin R_2$. -/
theorem not_hasExtremePermutation_boolR2 : ¬ HasExtremePermutation boolR2 :=
  fun h ↦ (by decide : quatTuple false false false true ∉ boolR2)
    (h true false false false (by decide))

/-- Antić's Boolean analogy $R_3$ does not satisfy extreme permutation:
$(0, 1, 1, 1) \in R_3$, whereas $(1, 1, 1, 0) \notin R_3$. -/
theorem not_hasExtremePermutation_boolR3 : ¬ HasExtremePermutation boolR3 :=
  fun h ↦ (by decide : quatTuple true true true false ∉ boolR3)
    (h false true true true (by decide))

/-- Antić's Boolean analogy $R_1$ does not satisfy central permutation:
$(0, 1, 0, 0) \in R_1$, whereas $(0, 0, 1, 0) \notin R_1$. -/
theorem not_hasCentralPermutation_boolR1 : ¬ HasCentralPermutation boolR1 :=
  fun h ↦ (by decide : quatTuple false false true false ∉ boolR1)
    (h false true false false (by decide))

/-- Antić's Boolean analogy $R_2$ does not satisfy central permutation:
$(0, 1, 0, 0) \in R_2$, whereas $(0, 0, 1, 0) \notin R_2$. -/
theorem not_hasCentralPermutation_boolR2 : ¬ HasCentralPermutation boolR2 :=
  fun h ↦ (by decide : quatTuple false false true false ∉ boolR2)
    (h false true false false (by decide))

/-- Antić's Boolean analogy $R_3$ does not satisfy central permutation:
$(1, 0, 1, 1) \in R_3$, whereas $(1, 1, 0, 1) \notin R_3$. -/
theorem not_hasCentralPermutation_boolR3 : ¬ HasCentralPermutation boolR3 :=
  fun h ↦ (by decide : quatTuple true true false true ∉ boolR3)
    (h true false true true (by decide))

/-- Antić's Boolean analogy $R_1$ is not symmetric:
$(1, 0, 0, 0) \in R_1$, whereas $(0, 0, 1, 0) \notin R_1$. -/
theorem not_isAnalogySymmetric_boolR1 : ¬ IsAnalogySymmetric boolR1 :=
  fun h ↦ (by decide : quatTuple false false true false ∉ boolR1)
    (h true false false false (by decide))

/-- Antić's Boolean analogy $R_2$ is not symmetric:
$(1, 0, 0, 0) \in R_2$, whereas $(0, 0, 1, 0) \notin R_2$. -/
theorem not_isAnalogySymmetric_boolR2 : ¬ IsAnalogySymmetric boolR2 :=
  fun h ↦ (by decide : quatTuple false false true false ∉ boolR2)
    (h true false false false (by decide))

/-- Antić's Boolean analogy $R_3$ is not symmetric:
$(1, 0, 1, 1) \in R_3$, whereas $(1, 1, 1, 0) \notin R_3$. -/
theorem not_isAnalogySymmetric_boolR3 : ¬ IsAnalogySymmetric boolR3 :=
  fun h ↦ (by decide : quatTuple true true true false ∉ boolR3)
    (h true false true true (by decide))

/-- Antić's Boolean analogy $R_1$ satisfies strong inner reflexivity. -/
theorem hasStrongInnerReflexivity_boolR1 : HasStrongInnerReflexivity boolR1 := by
  intro a c d h
  rw [mem_boolR1_iff] at h
  exact (h rfl).symm

/-- Antić's Boolean analogy $R_2$ satisfies strong inner reflexivity. -/
theorem hasStrongInnerReflexivity_boolR2 : HasStrongInnerReflexivity boolR2 := by
  intro a c d
  simp only [mem_boolR2_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases c <;> cases d <;> decide

/-- Antić's Boolean analogy $R_3$ satisfies strong inner reflexivity. -/
theorem hasStrongInnerReflexivity_boolR3 : HasStrongInnerReflexivity boolR3 := by
  intro a c d
  simp only [mem_boolR3_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases c <;> cases d <;> decide

/-- Antić's Boolean analogy $R_4$ satisfies strong inner reflexivity. -/
theorem hasStrongInnerReflexivity_boolR4 : HasStrongInnerReflexivity boolR4 := by
  intro a c d
  simp only [mem_boolR4_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases c <;> cases d <;> decide

/-- Antić's Boolean analogy $R_5$ satisfies strong inner reflexivity. -/
theorem hasStrongInnerReflexivity_boolR5 : HasStrongInnerReflexivity boolR5 := by
  intro a c d
  simp only [mem_boolR5_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases c <;> cases d <;> decide

/-- Antić's Boolean analogy $R_4$ satisfies strong reflexivity. -/
theorem hasStrongReflexivity_boolR4 : HasStrongReflexivity boolR4 :=
  hasStrongReflexivity_of_strongInnerReflexivity_centralPermutation
    hasStrongInnerReflexivity_boolR4 hasCentralPermutation_boolR4

/-- Antić's Boolean analogy $R_5$ satisfies strong reflexivity. -/
theorem hasStrongReflexivity_boolR5 : HasStrongReflexivity boolR5 :=
  hasStrongReflexivity_of_strongInnerReflexivity_centralPermutation
    hasStrongInnerReflexivity_boolR5 hasCentralPermutation_boolR5

/-- Antić's Boolean analogy $R_1$ does not satisfy strong reflexivity:
$(0, 1, 0, 0) \in R_1$ with $0 \ne 1$. -/
theorem not_hasStrongReflexivity_boolR1 : ¬ HasStrongReflexivity boolR1 :=
  fun h ↦ Bool.false_ne_true (h false true false (by decide))

/-- Antić's Boolean analogy $R_2$ does not satisfy strong reflexivity:
$(0, 1, 0, 0) \in R_2$ with $0 \ne 1$. -/
theorem not_hasStrongReflexivity_boolR2 : ¬ HasStrongReflexivity boolR2 :=
  fun h ↦ Bool.false_ne_true (h false true false (by decide))

/-- Antić's Boolean analogy $R_3$ does not satisfy strong reflexivity:
$(1, 0, 1, 1) \in R_3$ with $1 \ne 0$. -/
theorem not_hasStrongReflexivity_boolR3 : ¬ HasStrongReflexivity boolR3 :=
  fun h ↦ Bool.false_ne_true (h true false true (by decide)).symm

/-- Antić's Boolean analogy $R_4$ satisfies uniqueness of solutions. -/
theorem hasAnalogyUniqueness_boolR4 : HasAnalogyUniqueness boolR4 := by
  intro a b c d d'
  simp only [mem_boolR4_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases b <;> cases c <;> cases d <;> cases d' <;> decide

/-- Antić's Boolean analogy $R_5$ satisfies uniqueness of solutions. -/
theorem hasAnalogyUniqueness_boolR5 : HasAnalogyUniqueness boolR5 := by
  intro a b c d d'
  simp only [mem_boolR5_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three]
  cases a <;> cases b <;> cases c <;> cases d <;> cases d' <;> decide

/-- Antić's Boolean analogy $R_1$ does not satisfy uniqueness:
both $(1, 0, 0, 0)$ and $(1, 0, 0, 1)$ belong to $R_1$. -/
theorem not_hasAnalogyUniqueness_boolR1 : ¬ HasAnalogyUniqueness boolR1 :=
  fun h ↦ Bool.false_ne_true (h true false false false true (by decide) (by decide))

/-- Antić's Boolean analogy $R_2$ does not satisfy uniqueness:
both $(0, 1, 0, 0)$ and $(0, 1, 0, 1)$ belong to $R_2$. -/
theorem not_hasAnalogyUniqueness_boolR2 : ¬ HasAnalogyUniqueness boolR2 :=
  fun h ↦ Bool.false_ne_true (h false true false false true (by decide) (by decide))

/-- Antić's Boolean analogy $R_3$ does not satisfy uniqueness:
both $(1, 0, 1, 0)$ and $(1, 0, 1, 1)$ belong to $R_3$. -/
theorem not_hasAnalogyUniqueness_boolR3 : ¬ HasAnalogyUniqueness boolR3 :=
  fun h ↦ Bool.false_ne_true (h true false true false true (by decide) (by decide))

/-- Every triple $(a, b, c) \in \{0, 1\}^3$ is solvable in $R_1$. -/
theorem isSolvable_boolR1 (a b c : Bool) : IsSolvable boolR1 a b c :=
  ⟨c, (mem_boolR1_iff _).mpr (fun _ ↦ rfl)⟩

/-- Every triple $(a, b, c) \in \{0, 1\}^3$ is solvable in $R_5$, with unique solution
$d = a \oplus b \oplus c$. -/
theorem isSolvable_boolR5 (a b c : Bool) : IsSolvable boolR5 a b c := by
  refine ⟨xor (xor a b) c, ?_⟩
  rw [mem_boolR5_iff]
  cases a <;> cases b <;> cases c <;> rfl

/-- In $R_4$, the triples $(0, 1, 1)$ and $(1, 0, 0)$ have no solution. -/
theorem not_isSolvable_boolR4_false_true_true :
    ¬ IsSolvable boolR4 false true true ∧ ¬ IsSolvable boolR4 true false false := by
  refine ⟨?_, ?_⟩ <;> · rintro ⟨d, hd⟩; revert hd; cases d <;> decide

/-! ### Antić's algebraic framework of term justifications and analogical proportions -/

/-- A pair of first-order $L$-terms $(s, t)$ with variables indexed by $\alpha$ is a justification
($s \to t$) of a quadruple $(a, b, c, d) \in A^2 \times B^2$ over two $L$-structures $A$ and $B$
if there exist variable assignments $e_1 \colon \alpha \to A$ and $e_2 \colon \alpha \to B$ such
that $s^{A}(e_1) = a$, $t^{A}(e_1) = b$, $s^{B}(e_2) = c$, and $t^{B}(e_2) = d$. -/
def IsTermJustification (L : FirstOrder.Language) (α : Type*) {A B : Type*}
    [L.Structure A] [L.Structure B] (a b : A) (c d : B)
    (p : L.Term α × L.Term α) : Prop :=
  (∃ e₁ : α → A, p.1.realize e₁ = a ∧ p.2.realize e₁ = b) ∧
  (∃ e₂ : α → B, p.1.realize e₂ = c ∧ p.2.realize e₂ = d)

/-- The set of all $L$-term justifications $s \to t$ (with variables in $\alpha$) of a quadruple
$(a, b, c, d) \in A^2 \times B^2$. -/
def justificationSet (L : FirstOrder.Language) (α : Type*) {A B : Type*}
    [L.Structure A] [L.Structure B] (a b : A) (c d : B) :
    Set (L.Term α × L.Term α) :=
  {p | IsTermJustification L α a b c d p}

@[simp]
theorem mem_justificationSet_iff (L : FirstOrder.Language) (α : Type*) {A B : Type*}
    [L.Structure A] [L.Structure B] (a b : A) (c d : B)
    (p : L.Term α × L.Term α) :
    p ∈ justificationSet L α a b c d ↔ IsTermJustification L α a b c d p := Iff.rfl

/-- Symmetry of term justifications under exchanging the source pair $(a, b) \in A^2$ and the
target pair $(c, d) \in B^2$. -/
theorem isTermJustification_comm (L : FirstOrder.Language) (α : Type*) {A B : Type*}
    [L.Structure A] [L.Structure B] (a b : A) (c d : B)
    (p : L.Term α × L.Term α) :
    IsTermJustification L α a b c d p ↔ IsTermJustification L α c d a b p :=
  and_comm

/-- The justification set of $(a, b, c, d)$ coincides with the justification set of
$(c, d, a, b)$. -/
theorem justificationSet_comm (L : FirstOrder.Language) (α : Type*) {A B : Type*}
    [L.Structure A] [L.Structure B] (a b : A) (c d : B) :
    justificationSet L α a b c d = justificationSet L α c d a b := by
  ext p
  exact isTermJustification_comm L α a b c d p

/-- Reversing a term justification $s \to t$ to $t \to s$ corresponds to internal reversal
$(a, b, c, d) \mapsto (b, a, d, c)$. -/
theorem isTermJustification_swap (L : FirstOrder.Language) (α : Type*) {A B : Type*}
    [L.Structure A] [L.Structure B] (a b : A) (c d : B)
    (p : L.Term α × L.Term α) :
    IsTermJustification L α b a d c p.swap ↔ IsTermJustification L α a b c d p := by
  dsimp [IsTermJustification]
  simp only [and_comm]

/-- Inclusion of justification sets is preserved and reflected under internal reversal
$(a, b, c, d) \mapsto (b, a, d, c)$. -/
theorem justificationSet_subset_iff_internalReversal (L : FirstOrder.Language) (α : Type*)
    {A B : Type*} [L.Structure A] [L.Structure B] (a₁ b₁ a₂ b₂ : A) (c₁ d₁ c₂ d₂ : B) :
    justificationSet L α b₁ a₁ d₁ c₁ ⊆ justificationSet L α b₂ a₂ d₂ c₂ ↔
      justificationSet L α a₁ b₁ c₁ d₁ ⊆ justificationSet L α a₂ b₂ c₂ d₂ := by
  constructor
  · intro h p hp
    rw [mem_justificationSet_iff, ← isTermJustification_swap] at hp ⊢
    exact h hp
  · intro h p hp
    have hp' : p.swap ∈ justificationSet L α a₁ b₁ c₁ d₁ := by
      rw [mem_justificationSet_iff, isTermJustification_swap]
      exact hp
    have hq := h hp'
    rw [mem_justificationSet_iff, isTermJustification_swap] at hq
    exact hq

/-- Strict inclusion of justification sets is preserved and reflected under internal reversal
$(a, b, c, d) \mapsto (b, a, d, c)$. -/
theorem justificationSet_ssubset_iff_internalReversal (L : FirstOrder.Language) (α : Type*)
    {A B : Type*} [L.Structure A] [L.Structure B] (a₁ b₁ a₂ b₂ : A) (c₁ d₁ c₂ d₂ : B) :
    justificationSet L α b₁ a₁ d₁ c₁ ⊂ justificationSet L α b₂ a₂ d₂ c₂ ↔
      justificationSet L α a₁ b₁ c₁ d₁ ⊂ justificationSet L α a₂ b₂ c₂ d₂ := by
  simp only [Set.ssubset_def, justificationSet_subset_iff_internalReversal]

/-- Every justification of $(a, b, c, d) \in A^2 \times B^2$ is a justification of the reflexive
quadruple $(a, b, a, b) \in A^4$. -/
theorem justificationSet_subset_refl_left (L : FirstOrder.Language) (α : Type*) {A B : Type*}
    [L.Structure A] [L.Structure B] (a b : A) (c d : B) :
    justificationSet L α a b c d ⊆ justificationSet L α a b a b :=
  fun _ ⟨h₁, _⟩ ↦ ⟨h₁, h₁⟩

/-- Every justification of $(a, b, c, d) \in A^2 \times B^2$ is a justification of the reflexive
quadruple $(c, d, c, d) \in B^4$. -/
theorem justificationSet_subset_refl_right (L : FirstOrder.Language) (α : Type*) {A B : Type*}
    [L.Structure A] [L.Structure B] (a b : A) (c d : B) :
    justificationSet L α a b c d ⊆ justificationSet L α c d c d :=
  fun _ ⟨_, h₂⟩ ↦ ⟨h₂, h₂⟩

/-- For any variable $i \in \alpha$, the identity rewrite $x_i \to x_i$ justifies $(a, a, b, b)$
for all $a \in A$ and $b \in B$. -/
theorem var_pair_mem_justificationSet_identity (L : FirstOrder.Language) {α : Type*} (i : α)
    {A B : Type*} [L.Structure A] [L.Structure B] (a : A) (b : B) :
    (Term.var i, Term.var i) ∈ justificationSet L α a a b b :=
  ⟨⟨fun _ ↦ a, rfl, rfl⟩, ⟨fun _ ↦ b, rfl, rfl⟩⟩

/-- If the identity rewrite $x_i \to x_i$ justifies $(a, b, c, d)$, then $a = b$ and $c = d$. -/
theorem eq_of_var_pair_mem_justificationSet (L : FirstOrder.Language) {α : Type*} (i : α)
    {A B : Type*} [L.Structure A] [L.Structure B] {a b : A} {c d : B}
    (h : (Term.var i, Term.var i) ∈ justificationSet L α a b c d) :
    a = b ∧ c = d := by
  rcases h with ⟨⟨e₁, ha, hb⟩, ⟨e₂, hc, hd⟩⟩
  simp only [Term.realize_var] at ha hb hc hd
  exact ⟨ha.symm.trans hb, hc.symm.trans hd⟩

/-- For any two distinct variables $i \ne j$ in $\alpha$, the variable rewrite $x_i \to x_j$
justifies every quadruple $(a, b, c, d) \in A^2 \times B^2$. -/
theorem var_pair_mem_justificationSet_of_ne (L : FirstOrder.Language) {α : Type*} {i j : α}
    (hij : i ≠ j) {A B : Type*} [L.Structure A] [L.Structure B] (a b : A) (c d : B) :
    (Term.var i, Term.var j) ∈ justificationSet L α a b c d := by
  classical
  refine ⟨⟨fun k ↦ if k = i then a else b, by simp, by simp [hij.symm]⟩,
    ⟨fun k ↦ if k = i then c else d, by simp, by simp [hij.symm]⟩⟩

/-- Antić's four-way maximality definition of a heterogeneous analogical proportion
$a:b::c:d$ for $(a, b, c, d) \in A^2 \times B^2$ over two $L$-structures $A$ and $B$. -/
def IsAnticHeterogeneousProportion (L : FirstOrder.Language) (α : Type*) {A B : Type*}
    [L.Structure A] [L.Structure B] (a b : A) (c d : B) : Prop :=
  (¬ ∃ d' : B, justificationSet L α a b c d ⊂ justificationSet L α a b c d') ∧
  (¬ ∃ c' : B, justificationSet L α b a d c ⊂ justificationSet L α b a d c') ∧
  (¬ ∃ b' : A, justificationSet L α c d a b ⊂ justificationSet L α c d a b') ∧
  (¬ ∃ a' : A, justificationSet L α d c b a ⊂ justificationSet L α d c b a')

/-- Antić's heterogeneous analogical proportion is closed under internal reversal
$(a, b, c, d) \mapsto (b, a, d, c)$. -/
theorem IsAnticHeterogeneousProportion.internalReversal {L : FirstOrder.Language} {α : Type*}
    {A B : Type*} [L.Structure A] [L.Structure B] {a b : A} {c d : B}
    (h : IsAnticHeterogeneousProportion L α a b c d) :
    IsAnticHeterogeneousProportion L α b a d c :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Antić's heterogeneous analogical proportion is symmetric under exchanging $(a, b) \in A^2$
and $(c, d) \in B^2$. -/
theorem IsAnticHeterogeneousProportion.symm {L : FirstOrder.Language} {α : Type*}
    {A B : Type*} [L.Structure A] [L.Structure B] {a b : A} {c d : B}
    (h : IsAnticHeterogeneousProportion L α a b c d) :
    IsAnticHeterogeneousProportion L α c d a b :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

/-- Antić's heterogeneous analogical proportion is closed under external reversal
$(a, b, c, d) \mapsto (d, c, b, a)$. -/
theorem IsAnticHeterogeneousProportion.externalReversal {L : FirstOrder.Language} {α : Type*}
    {A B : Type*} [L.Structure A] [L.Structure B] {a b : A} {c d : B}
    (h : IsAnticHeterogeneousProportion L α a b c d) :
    IsAnticHeterogeneousProportion L α d c b a :=
  h.internalReversal.symm

/-- Antić's formal model of analogy on a single $L$-structure $A$ (where the source and target
domains coincide), consisting of all quadruples $(a, b, c, d) \in A^4$ satisfying the four-way
justification maximality condition. -/
def anticAnalogyModel (L : FirstOrder.Language) (α : Type*) (A : Type*)
    [L.Structure A] : QuatRel A :=
  {t | IsAnticHeterogeneousProportion L α (t 0) (t 1) (t 2) (t 3)}

@[simp]
theorem quatTuple_mem_anticAnalogyModel_iff (L : FirstOrder.Language) (α : Type*) (A : Type*)
    [L.Structure A] (a b c d : A) :
    quatTuple a b c d ∈ anticAnalogyModel L α A ↔
      IsAnticHeterogeneousProportion L α a b c d := Iff.rfl

/-- Every Antić formal model of analogy on an $L$-structure $A$ satisfies internal reversal
($a:b::c:d \implies b:a::d:c$). -/
theorem hasInternalReversal_anticAnalogyModel (L : FirstOrder.Language) (α : Type*) (A : Type*)
    [L.Structure A] :
    HasInternalReversal (anticAnalogyModel L α A) :=
  fun _ _ _ _ h ↦ h.internalReversal

/-- Every Antić formal model of analogy on an $L$-structure $A$ is symmetric
($a:b::c:d \implies c:d::a:b$). -/
theorem isAnalogySymmetric_anticAnalogyModel (L : FirstOrder.Language) (α : Type*) (A : Type*)
    [L.Structure A] :
    IsAnalogySymmetric (anticAnalogyModel L α A) :=
  fun _ _ _ _ h ↦ h.symm

/-- Every Antić formal model of analogy on an $L$-structure $A$ satisfies external reversal
($a:b::c:d \implies d:c::b:a$). -/
theorem hasExternalReversal_anticAnalogyModel (L : FirstOrder.Language) (α : Type*) (A : Type*)
    [L.Structure A] :
    HasExternalReversal (anticAnalogyModel L α A) :=
  fun _ _ _ _ h ↦ h.externalReversal

/-- Every Antić formal model of analogy on an $L$-structure $A$ is reflexive ($a:b::a:b$). -/
theorem isAnalogyReflexive_anticAnalogyModel (L : FirstOrder.Language) (α : Type*) (A : Type*)
    [L.Structure A] :
    IsAnalogyReflexive (anticAnalogyModel L α A) := by
  intro a b
  rw [quatTuple_mem_anticAnalogyModel_iff]
  have hmax : ∀ x y z : A,
      ¬ ∃ w : A, justificationSet L α x y x y ⊂ justificationSet L α x y z w := by
    rintro x y z ⟨w, hss⟩
    exact hss.2 (justificationSet_subset_refl_left L α x y z w)
  exact ⟨hmax a b a, hmax b a b, hmax a b a, hmax b a b⟩

/-! ### The family $\mathcal{A}_A$ of single-domain Antić analogies and counterexamples -/

/-- Canonical purely functional first-order signature $L_F$ associated to an indexed family of
operations $F_n \subseteq (A^n \to A)$ on a carrier $A$. -/
def algebraLanguage {A : Type u} (F : ∀ n : ℕ, Set ((Fin n → A) → A)) :
    FirstOrder.Language.{u, 0} where
  Functions n := F n
  Relations _ := PEmpty

/-- Canonical $L_F$-structure on $A$ interpreting each operation symbol in $F_n$ by evaluation. -/
instance instStructureAlgebraLanguage {A : Type u} (F : ∀ n : ℕ, Set ((Fin n → A) → A)) :
    (algebraLanguage F).Structure A where
  funMap f x := f.1 x
  RelMap r := r.elim

/-- The family $\mathcal{A}_A$ of all single-domain formal models of analogy on $A$ over arbitrary
algebraic signatures $(A, F)$ in Antić's framework (with terms over a countably infinite supply of
variables $\mathbb{N}$). -/
def anticAnalogies (A : Type u) : Set (QuatRel A) :=
  {R | ∃ F : ∀ n : ℕ, Set ((Fin n → A) → A),
    R = anticAnalogyModel (algebraLanguage F) ℕ A}

private def toAlgebraTerm (A : Type u) {L : FirstOrder.Language.{w₁, w₂}} [L.Structure A]
    {α : Type*} :
    L.Term α →
      (algebraLanguage (fun n ↦ Set.range (@Language.Structure.funMap L A _ n))).Term α
  | Term.var k => Term.var k
  | Term.func f ts =>
      Term.func ⟨Language.Structure.funMap f, ⟨f, rfl⟩⟩ (fun i ↦ toAlgebraTerm A (ts i))

private theorem realize_toAlgebraTerm {L : FirstOrder.Language.{w₁, w₂}} {A : Type u}
    [L.Structure A] {α : Type*} (t : L.Term α) (e : α → A) :
    (toAlgebraTerm A t).realize e = t.realize e := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
      simp only [toAlgebraTerm, Term.realize_func]
      exact congrArg (Language.Structure.funMap f) (funext fun i ↦ ih i)

private noncomputable def ofAlgebraTerm {L : FirstOrder.Language.{w₁, w₂}} {A : Type u}
    [L.Structure A] {α : Type*} :
    (algebraLanguage (fun n ↦ Set.range (@Language.Structure.funMap L A _ n))).Term α →
      L.Term α
  | Term.var k => Term.var k
  | Term.func g ts => Term.func g.2.choose (fun i ↦ ofAlgebraTerm (ts i))

private theorem realize_ofAlgebraTerm {L : FirstOrder.Language.{w₁, w₂}} {A : Type u}
    [L.Structure A] {α : Type*}
    (t : (algebraLanguage (fun n ↦ Set.range (@Language.Structure.funMap L A _ n))).Term α)
    (e : α → A) :
    (ofAlgebraTerm t).realize e = t.realize e := by
  induction t with
  | var _ => rfl
  | func g ts ih =>
      simp only [ofAlgebraTerm, Term.realize_func]
      have hg : Language.Structure.funMap g.2.choose = g.1 := g.2.choose_spec
      rw [hg]
      exact congrArg g.1 (funext fun i ↦ ih i)

private theorem justificationSet_subset_algebraLanguage_iff
    {L : FirstOrder.Language.{w₁, w₂}} {A : Type u} [L.Structure A] {α : Type*}
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
    justificationSet
        (algebraLanguage (fun n ↦ Set.range (@Language.Structure.funMap L A _ n))) α
        a₁ b₁ c₁ d₁ ⊆
      justificationSet
        (algebraLanguage (fun n ↦ Set.range (@Language.Structure.funMap L A _ n))) α
        a₂ b₂ c₂ d₂ ↔
      justificationSet L α a₁ b₁ c₁ d₁ ⊆ justificationSet L α a₂ b₂ c₂ d₂ := by
  constructor
  · intro h p hp
    have hp' : (toAlgebraTerm A p.1, toAlgebraTerm A p.2) ∈
        justificationSet
          (algebraLanguage (fun n ↦ Set.range (@Language.Structure.funMap L A _ n))) α
          a₁ b₁ c₁ d₁ := by
      rcases hp with ⟨⟨e₁, ha₁, hb₁⟩, ⟨e₂, hc₁, hd₁⟩⟩
      exact ⟨⟨e₁, (realize_toAlgebraTerm p.1 e₁).trans ha₁,
          (realize_toAlgebraTerm p.2 e₁).trans hb₁⟩,
        ⟨e₂, (realize_toAlgebraTerm p.1 e₂).trans hc₁,
          (realize_toAlgebraTerm p.2 e₂).trans hd₁⟩⟩
    rcases h hp' with ⟨⟨e₁, ha₂, hb₂⟩, ⟨e₂, hc₂, hd₂⟩⟩
    exact ⟨⟨e₁, (realize_toAlgebraTerm p.1 e₁).symm.trans ha₂,
        (realize_toAlgebraTerm p.2 e₁).symm.trans hb₂⟩,
      ⟨e₂, (realize_toAlgebraTerm p.1 e₂).symm.trans hc₂,
        (realize_toAlgebraTerm p.2 e₂).symm.trans hd₂⟩⟩
  · intro h p hp
    have hp' : (ofAlgebraTerm p.1, ofAlgebraTerm p.2) ∈
        justificationSet L α a₁ b₁ c₁ d₁ := by
      rcases hp with ⟨⟨e₁, ha₁, hb₁⟩, ⟨e₂, hc₁, hd₁⟩⟩
      exact ⟨⟨e₁, (realize_ofAlgebraTerm p.1 e₁).trans ha₁,
          (realize_ofAlgebraTerm p.2 e₁).trans hb₁⟩,
        ⟨e₂, (realize_ofAlgebraTerm p.1 e₂).trans hc₁,
          (realize_ofAlgebraTerm p.2 e₂).trans hd₁⟩⟩
    rcases h hp' with ⟨⟨e₁, ha₂, hb₂⟩, ⟨e₂, hc₂, hd₂⟩⟩
    exact ⟨⟨e₁, (realize_ofAlgebraTerm p.1 e₁).symm.trans ha₂,
        (realize_ofAlgebraTerm p.2 e₁).symm.trans hb₂⟩,
      ⟨e₂, (realize_ofAlgebraTerm p.1 e₂).symm.trans hc₂,
        (realize_ofAlgebraTerm p.2 e₂).symm.trans hd₂⟩⟩

/-- For any first-order language $L$ (in any universes) and any $L$-structure on $A$, the
single-domain Antić analogy model `anticAnalogyModel L ℕ A` belongs to $\mathcal{A}_A$
(`anticAnalogies A`). -/
theorem anticAnalogyModel_mem_anticAnalogies (L : FirstOrder.Language.{w₁, w₂}) (A : Type u)
    [L.Structure A] :
    anticAnalogyModel L ℕ A ∈ anticAnalogies A := by
  refine ⟨fun n ↦ Set.range (@Language.Structure.funMap L A _ n), ?_⟩
  ext t
  simp only [anticAnalogyModel, Set.mem_ofPred_eq, IsAnticHeterogeneousProportion,
    Set.ssubset_def, justificationSet_subset_algebraLanguage_iff]

/-- Over the empty operational signature on $\{0, 1\}$, Antić's single-domain analogy model equals
Klein's Boolean proportion $R_5$, so $R_5 \in \mathcal{A}_{\{0, 1\}}$. -/
theorem boolR5_mem_anticAnalogies : boolR5 ∈ anticAnalogies Bool := by
  let emptyOps : ∀ n : ℕ, Set ((Fin n → Bool) → Bool) := fun _ ↦ ∅
  refine ⟨emptyOps, ?_⟩
  have hterm : ∀ t : (algebraLanguage emptyOps).Term ℕ, ∃ k : ℕ, t = Term.var k := by
    intro t
    cases t with
    | var k => exact ⟨k, rfl⟩
    | func f _ => exact False.elim f.2
  have hssub : ∀ a b c d a' b' c' d' : Bool,
      justificationSet (algebraLanguage emptyOps) ℕ a b c d ⊂
        justificationSet (algebraLanguage emptyOps) ℕ a' b' c' d' ↔
        ¬ (a = b ∧ c = d) ∧ (a' = b' ∧ c' = d') := by
    intro a b c d a' b' c' d'
    constructor
    · rintro ⟨hsub, hnsub⟩
      have hnot : ¬ (a = b ∧ c = d) := by
        rintro ⟨rfl, rfl⟩
        apply hnsub
        rintro ⟨s, t⟩ _
        rcases hterm s with ⟨i, rfl⟩
        rcases hterm t with ⟨j, rfl⟩
        by_cases hij : i = j
        · subst hij
          exact var_pair_mem_justificationSet_identity (algebraLanguage emptyOps) i a c
        · exact var_pair_mem_justificationSet_of_ne (algebraLanguage emptyOps) hij a a c c
      have hand' : a' = b' ∧ c' = d' := by
        by_contra hnot'
        apply hnsub
        rintro ⟨s, t⟩ hp
        rcases hterm s with ⟨i, rfl⟩
        rcases hterm t with ⟨j, rfl⟩
        by_cases hij : i = j
        · subst hij
          exact False.elim
            (hnot' (eq_of_var_pair_mem_justificationSet (algebraLanguage emptyOps) i hp))
        · exact var_pair_mem_justificationSet_of_ne (algebraLanguage emptyOps) hij a b c d
      exact ⟨hnot, hand'⟩
    · rintro ⟨hnot, ⟨rfl, rfl⟩⟩
      refine ⟨?_, fun hsub ↦ hnot ?_⟩
      · rintro ⟨s, t⟩ _
        rcases hterm s with ⟨i, rfl⟩
        rcases hterm t with ⟨j, rfl⟩
        by_cases hij : i = j
        · subst hij
          exact var_pair_mem_justificationSet_identity (algebraLanguage emptyOps) i a' c'
        · exact var_pair_mem_justificationSet_of_ne (algebraLanguage emptyOps) hij a' a' c' c'
      · exact eq_of_var_pair_mem_justificationSet (algebraLanguage emptyOps) 0
          (hsub (var_pair_mem_justificationSet_identity (algebraLanguage emptyOps) 0 a' c'))
  rw [Set.ext_iff, forall_quatTuple]
  intro a b c d
  simp only [mem_boolR5_iff, quatTuple_zero, quatTuple_one, quatTuple_two, quatTuple_three,
    quatTuple_mem_anticAnalogyModel_iff, IsAnticHeterogeneousProportion, hssub]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private noncomputable abbrev zeroLang : FirstOrder.Language.{0, 0} :=
  ⟨fun n ↦ match n with | 1 => Unit | _ => Empty, fun _ ↦ Empty⟩

private noncomputable instance instStructureZeroLangFin3 : zeroLang.Structure (Fin 3) where
  funMap {n} f _ := match n, f with
    | 1, () => 0
  RelMap {_} r _ := Empty.elim r

private theorem zeroLang_func_realize {α : Type*} {l : ℕ} (f : zeroLang.Functions l)
    (ts : Fin l → zeroLang.Term α) (e : α → Fin 3) :
    (Term.func f ts).realize e = 0 := by
  cases l with
  | zero => exact Empty.elim f
  | succ l' =>
    cases l' with
    | zero => rfl
    | succ _ => exact Empty.elim f

private theorem zeroLang_pair_const_var {α : Type*} {a b : Fin 3} (ha : a = 0) (hb : b ≠ 0)
    {p : zeroLang.Term α × zeroLang.Term α}
    (hp : ∃ e : α → Fin 3, p.1.realize e = a ∧ p.2.realize e = b) :
    ∀ x : Fin 3, ∃ e : α → Fin 3, p.1.realize e = 0 ∧ p.2.realize e = x := by
  classical
  rcases hp with ⟨e, hs, ht⟩
  cases hp2 : p.2 with
  | var v =>
    rw [hp2, Term.realize_var] at ht
    have he : e v ≠ 0 := ht.symm ▸ hb
    cases hp1 : p.1 with
    | var u =>
      rw [hp1, Term.realize_var] at hs
      have huv : v ≠ u := fun hvu ↦ he (hvu ▸ hs.trans ha)
      intro x
      exact ⟨fun k ↦ if k = u then 0 else x, by simp, by simp [huv]⟩
    | func f ts =>
      intro x
      exact ⟨fun _ ↦ x, zeroLang_func_realize f ts _, rfl⟩
  | func f ts =>
    rw [hp2, zeroLang_func_realize] at ht
    exact False.elim (hb ht.symm)

private theorem zeroLang_pair_var_const {α : Type*} {a b : Fin 3} (ha : a ≠ 0) (hb : b = 0)
    {p : zeroLang.Term α × zeroLang.Term α}
    (hp : ∃ e : α → Fin 3, p.1.realize e = a ∧ p.2.realize e = b) :
    ∀ x : Fin 3, ∃ e : α → Fin 3, p.1.realize e = x ∧ p.2.realize e = 0 := by
  have h := zeroLang_pair_const_var hb ha (p := (p.2, p.1)) (by
    rcases hp with ⟨e, h1, h2⟩; exact ⟨e, h2, h1⟩)
  intro x
  rcases h x with ⟨e, h2, h1⟩
  exact ⟨e, h1, h2⟩

private theorem not_hasExtremePermutation_anticAnalogyModel_zeroLang (α : Type*) [Nonempty α] :
    ¬ HasExtremePermutation (anticAnalogyModel zeroLang α (Fin 3)) := by
  intro hextr
  have h0102 : quatTuple (0 : Fin 3) 1 0 2 ∈ anticAnalogyModel zeroLang α (Fin 3) := by
    rw [quatTuple_mem_anticAnalogyModel_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨d', hd'⟩
      exact hd'.2 fun p hp ↦
        ⟨hp.1, zeroLang_pair_const_var rfl (by decide) hp.1 2⟩
    · rintro ⟨c', hc'⟩
      exact hc'.2 fun p hp ↦
        ⟨hp.1, zeroLang_pair_var_const (by decide) rfl hp.1 2⟩
    · rintro ⟨b', hb'⟩
      exact hb'.2 fun p hp ↦
        ⟨hp.1, zeroLang_pair_const_var rfl (by decide) hp.1 1⟩
    · rintro ⟨a', ha'⟩
      exact ha'.2 fun p hp ↦
        ⟨hp.1, zeroLang_pair_var_const (by decide) rfl hp.1 1⟩
  have h2100 : quatTuple (2 : Fin 3) 1 0 0 ∈ anticAnalogyModel zeroLang α (Fin 3) :=
    hextr 0 1 0 2 h0102
  rw [quatTuple_mem_anticAnalogyModel_iff] at h2100
  apply h2100.2.2.1
  refine ⟨2, ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩⟩
  · cases hp1 : p.1 with
    | var _ =>
      cases hp2 : p.2 with
      | var _ =>
        exact ⟨hp.1, ⟨fun _ ↦ 2, by rw [hp1, Term.realize_var], by rw [hp2, Term.realize_var]⟩⟩
      | func f ts =>
        rcases hp.2 with ⟨e', _, h1'⟩
        rw [hp2, zeroLang_func_realize] at h1'
        exact absurd h1' (by decide)
    | func f ts =>
      rcases hp.2 with ⟨e, h2, _⟩
      rw [hp1, zeroLang_func_realize] at h2
      exact absurd h2 (by decide)
  · let v₀ : α := Classical.arbitrary α
    have hp_mem : (Term.var v₀, Term.var v₀) ∈
        @justificationSet zeroLang α (Fin 3) (Fin 3) _ _ 0 0 2 2 :=
      var_pair_mem_justificationSet_identity zeroLang v₀ 0 2
    rcases (hsub hp_mem).2 with ⟨e, h2, h1⟩
    exact absurd (h2.symm.trans h1) (by decide)

/-- Not every single-domain Antić formal model of analogy satisfies extreme permutation: on
`Fin 3` equipped with a single constant unary operation $x \mapsto 0$, extreme permutation fails
for every nonempty variable supply $\alpha$ (and in particular for $\alpha = \mathbb{N}$). -/
theorem exists_not_hasExtremePermutation_anticAnalogyModel :
    ∃ (L : FirstOrder.Language.{0, 0}) (_ : L.Structure (Fin 3)),
      ∀ (α : Type*) [Nonempty α], ¬ HasExtremePermutation (anticAnalogyModel L α (Fin 3)) :=
  ⟨zeroLang, instStructureZeroLangFin3, not_hasExtremePermutation_anticAnalogyModel_zeroLang⟩

/-- There exists an analogy $R \in \mathcal{A}_{\mathrm{Fin}\ 3}$ in Antić's single-domain family
that does not satisfy extreme permutation. -/
theorem exists_mem_anticAnalogies_not_hasExtremePermutation :
    ∃ R ∈ anticAnalogies (Fin 3), ¬ HasExtremePermutation R :=
  ⟨anticAnalogyModel zeroLang ℕ (Fin 3),
    anticAnalogyModel_mem_anticAnalogies zeroLang (Fin 3),
    not_hasExtremePermutation_anticAnalogyModel_zeroLang ℕ⟩

end Papers.arxiv_2205_04593
