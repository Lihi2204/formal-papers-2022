module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.GroupTheory.Complement

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Abel

/-!
# Tiling Reductions: Direct Sums, Tile Spaces, Periodicity, and Quotient Lemmas

Core definitions and foundational lemmas for translational tilings of abelian groups, matching
Section 1 and Lemma 2.2 of Meyerovitch, Sanadhya, and Solomon, *A note on reduction of tiling
problems* (`arXiv:2211.07140`).

## Main declarations

- `Papers.arxiv_2211_07140.IsDirectSum`: unique-sum relation $A \oplus B = C$ on subsets of an
  additive abelian group, together with translation, complement, associativity, and periodicity
  lemmas.
- `Papers.arxiv_2211_07140.scaleSet`, `Papers.arxiv_2211_07140.scaleTuple`: explicit dilation
  $N A = \{N v : v \in A\}$ (distinct from Mathlib's pointwise $N$-fold sumset action).
- `Papers.arxiv_2211_07140.Tile`, `Papers.arxiv_2211_07140.TileZero`: spaces of co-tile tuples
  $\mathrm{Tile}(F_1, \dots, F_k; E)$ and anchored co-tiles $\mathrm{Tile}_0(F_1, \dots, F_k; E)$.
- `Papers.arxiv_2211_07140.IsSubgroupPeriodic`, `Papers.arxiv_2211_07140.IsPeriodicTuple`,
  `Papers.arxiv_2211_07140.IsAperiodicTuple`,
  `Papers.arxiv_2211_07140.isPeriodicTuple_iff_exists_directSum`:
  subgroup invariance, finite-index periodicity and its direct-sum characterization, and
  aperiodic tuples of finite tiles.
- `Papers.arxiv_2211_07140.IsFundamentalDomain`,
  `Papers.arxiv_2211_07140.exists_isFundamentalDomain_zero_mem`: fundamental domains
  for subgroups (via `AddSubgroup.IsComplement`) and origin-preserving adjustment for kernels.
- `Papers.arxiv_2211_07140.piTensor`, `Papers.arxiv_2211_07140.preimageTuple`: coordinatewise
  homomorphism $\pi^{\otimes k} : (\mathbb{Z}^d)^k \to \Gamma^k$, pullback of co-tile tuples, and
  quotient direct-sum / disjoint-union lemmas
  (`Papers.arxiv_2211_07140.IsDirectSum.image_of_surjective_of_periodic`,
  `Papers.arxiv_2211_07140.pairwiseDisjoint_image_of_surjective_of_periodic`).

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  - Lines 143–145: `IsDirectSum`, `scaleSet`.
  -  (lines 148–158): `Tile`, `TileZero`.
  - Lines 160–162: `IsSubgroupPeriodic`, `IsPeriodicTuple`,
    `isPeriodicTuple_iff_exists_directSum`, `IsAperiodicTuple`, `IsFundamentalDomain`.
  - Line 180: `piTensor`.
  -  (lines 310–318):
    `IsDirectSum.image_of_surjective_of_periodic`,
    `pairwiseDisjoint_image_of_surjective_of_periodic`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### Direct Sums of Subsets -/

section DirectSum

variable {Γ : Type*} [AddCommGroup Γ]

/-- Subset direct sum $A \oplus B = C$ in an abelian group $\Gamma$: addition maps $A \times B$
bijectively onto $C$. -/
def IsDirectSum (A B C : Set Γ) : Prop :=
  Set.BijOn (fun p : Γ × Γ ↦ p.1 + p.2) (A ×ˢ B) C

theorem isDirectSum_def (A B C : Set Γ) :
    IsDirectSum A B C ↔ Set.BijOn (fun p : Γ × Γ ↦ p.1 + p.2) (A ×ˢ B) C :=
  Iff.rfl

/-- Componentwise characterization of $A \oplus B = C$: containment $A + B \subseteq C$,
uniqueness of representations, and surjectivity onto $C$. -/
theorem isDirectSum_iff {A B C : Set Γ} :
    IsDirectSum A B C ↔
      (∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) ∧
      (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧
      (∀ c ∈ C, ∃ a ∈ A, ∃ b ∈ B, a + b = c) := by
  rw [isDirectSum_def, Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]
  refine ⟨fun ⟨hm, hi, hs⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hm, hi, hs⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro a ha b hb; exact hm (Set.mk_mem_prod ha hb)
  · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h
    have hp := hi (Set.mk_mem_prod ha₁ hb₁) (Set.mk_mem_prod ha₂ hb₂) h
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · intro c hc
    obtain ⟨⟨a, b⟩, hab, hcab⟩ := hs hc
    exact ⟨a, hab.1, b, hab.2, hcab⟩
  · rintro ⟨a, b⟩ hab; exact hm a hab.1 b hab.2
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
    obtain ⟨ha, hb⟩ := hi a₁ h₁.1 b₁ h₁.2 a₂ h₂.1 b₂ h₂.2 h
    exact Prod.ext ha hb
  · intro c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := hs c hc
    exact ⟨(a, b), Set.mk_mem_prod ha hb, rfl⟩

/-- When $A \oplus B = C$, the pointwise sumset $A + B$ equals $C$. -/
theorem IsDirectSum.add_eq {A B C : Set Γ} (h : IsDirectSum A B C) : A + B = C := by
  rw [isDirectSum_iff] at h
  ext c
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact h.1 a ha b hb
  · intro hc; obtain ⟨a, ha, b, hb, rfl⟩ := h.2.2 c hc; exact ⟨a, ha, b, hb, rfl⟩

/-- Commutativity of subset direct sums: $A \oplus B = C \iff B \oplus A = C$. -/
theorem isDirectSum_comm {A B C : Set Γ} : IsDirectSum A B C ↔ IsDirectSum B A C := by
  simp only [isDirectSum_iff]
  refine ⟨fun ⟨hm, hi, hs⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hm, hi, hs⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro b hb a ha; rw [add_comm]; exact hm a ha b hb
  · intro b₁ hb₁ a₁ ha₁ b₂ hb₂ a₂ ha₂ h
    rw [add_comm b₁ a₁, add_comm b₂ a₂] at h
    obtain ⟨ha, hb⟩ := hi a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h
    exact ⟨hb, ha⟩
  · intro c hc; obtain ⟨a, ha, b, hb, rfl⟩ := hs c hc; exact ⟨b, hb, a, ha, add_comm b a⟩
  · intro a ha b hb; rw [add_comm]; exact hm b hb a ha
  · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h
    rw [add_comm a₁ b₁, add_comm a₂ b₂] at h
    obtain ⟨hb, ha⟩ := hi b₁ hb₁ a₁ ha₁ b₂ hb₂ a₂ ha₂ h
    exact ⟨ha, hb⟩
  · intro c hc; obtain ⟨b, hb, a, ha, rfl⟩ := hs c hc; exact ⟨a, ha, b, hb, add_comm a b⟩

/-- $A \oplus B = \Gamma$ if and only if `AddSubgroup.IsComplement A B`. -/
@[simp, grind =]
theorem isDirectSum_univ_iff_isComplement {A B : Set Γ} :
    IsDirectSum A B Set.univ ↔ AddSubgroup.IsComplement A B := by
  rw [isDirectSum_iff, AddSubgroup.isComplement_iff_existsUnique]
  constructor
  · rintro ⟨_, hi, hs⟩ g
    obtain ⟨a, ha, b, hb, rfl⟩ := hs g (Set.mem_univ g)
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl, ?_⟩
    rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h'
    obtain ⟨rfl, rfl⟩ := hi a' ha' b' hb' a ha b hb h'
    rfl
  · intro h
    refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
    · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
      obtain ⟨p, _, huniq⟩ := h (a₁ + b₁)
      have h1 : (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) = p := huniq _ rfl
      have h2 : (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) = p := huniq _ heq.symm
      have h12 := h1.trans h2.symm
      exact ⟨congrArg (fun q : A × B ↦ (q.1 : Γ)) h12,
        congrArg (fun q : A × B ↦ (q.2 : Γ)) h12⟩
    · intro c _
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hsum, _⟩ := h c
      exact ⟨a, ha, b, hb, hsum⟩

/-- A direct sum decomposition $A \oplus B = A + B$ holds iff addition is injective on $A \times B$.
-/
theorem isDirectSum_add_iff {A B : Set Γ} :
    IsDirectSum A B (A + B) ↔
      ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  rw [isDirectSum_iff]
  refine ⟨fun ⟨_, hi, _⟩ ↦ hi, fun hi ↦ ⟨?_, hi, ?_⟩⟩
  · intro a ha b hb; exact Set.add_mem_add ha hb
  · rintro c ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

/-- Direct sum with a singleton $\{v\}$ always equals the translate $v +ᵥ B$. -/
@[simp]
theorem isDirectSum_singleton_left (v : Γ) (B : Set Γ) : IsDirectSum {v} B (v +ᵥ B) := by
  rw [isDirectSum_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro a rfl b hb; exact ⟨b, hb, rfl⟩
  · rintro a₁ rfl b₁ hb₁ a₂ rfl b₂ hb₂ h
    exact ⟨rfl, add_left_cancel h⟩
  · rintro c ⟨b, hb, rfl⟩; exact ⟨v, rfl, b, hb, rfl⟩

/-- Direct sum with `{0}` yields the set itself. -/
@[simp]
theorem isDirectSum_zero_left (B : Set Γ) : IsDirectSum {0} B B := by
  simpa using isDirectSum_singleton_left (0 : Γ) B

/-- Direct sum with `∅` on the left equals `∅`. -/
@[simp]
theorem isDirectSum_empty_left (B : Set Γ) : IsDirectSum ∅ B ∅ := by
  rw [isDirectSum_iff]; simp

/-- Direct sum with `∅` on the right equals `∅`. -/
@[simp]
theorem isDirectSum_empty_right (A : Set Γ) : IsDirectSum A ∅ ∅ := by
  rw [isDirectSum_iff]; simp

/-- Translating $A$ translates a direct sum $A \oplus B = C$. -/
theorem IsDirectSum.vadd_left {A B C : Set Γ} (h : IsDirectSum A B C) (v : Γ) :
    IsDirectSum (v +ᵥ A) B (v +ᵥ C) := by
  rw [isDirectSum_iff] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ b hb
    exact ⟨a + b, h.1 a ha b hb, by dsimp; rw [add_assoc]⟩
  · rintro _ ⟨a₁, ha₁, rfl⟩ b₁ hb₁ _ ⟨a₂, ha₂, rfl⟩ b₂ hb₂ heq
    simp only [vadd_eq_add] at heq ⊢
    rw [add_assoc, add_assoc] at heq
    obtain ⟨rfl, rfl⟩ := h.2.1 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ (add_left_cancel heq)
    exact ⟨rfl, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := h.2.2 c hc
    exact ⟨v +ᵥ a, ⟨a, ha, rfl⟩, b, hb, by dsimp; rw [add_assoc]⟩

/-- Translating $B$ translates a direct sum $A \oplus B = C$. -/
theorem IsDirectSum.vadd_right {A B C : Set Γ} (h : IsDirectSum A B C) (v : Γ) :
    IsDirectSum A (v +ᵥ B) (v +ᵥ C) :=
  isDirectSum_comm.mp ((isDirectSum_comm.mpr h).vadd_left v)

/-- Disjoint union decomposition of a direct sum: if $A = A_1 \uplus A_2$ and $A \oplus B = C$,
then $(A_1 \oplus B) \uplus (A_2 \oplus B) = C$. -/
theorem IsDirectSum.split_union_left {A₁ A₂ B C : Set Γ}
    (hdisj : Disjoint A₁ A₂) (h : IsDirectSum (A₁ ∪ A₂) B C) :
    IsDirectSum A₁ B (A₁ + B) ∧ IsDirectSum A₂ B (A₂ + B) ∧
      Disjoint (A₁ + B) (A₂ + B) ∧ (A₁ + B) ∪ (A₂ + B) = C := by
  rw [isDirectSum_iff] at h
  refine ⟨isDirectSum_add_iff.mpr ?_, isDirectSum_add_iff.mpr ?_, ?_, ?_⟩
  · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
    exact h.2.1 a₁ (.inl ha₁) b₁ hb₁ a₂ (.inl ha₂) b₂ hb₂ heq
  · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
    exact h.2.1 a₁ (.inr ha₁) b₁ hb₁ a₂ (.inr ha₂) b₂ hb₂ heq
  · rw [Set.disjoint_left]
    rintro x ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, heq⟩
    have ha := (h.2.1 a₁ (.inl ha₁) b₁ hb₁ a₂ (.inr ha₂) b₂ hb₂ heq.symm).1
    exact Set.disjoint_left.mp hdisj ha₁ (ha ▸ ha₂)
  · ext c
    constructor
    · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
      · exact h.1 a (.inl ha) b hb
      · exact h.1 a (.inr ha) b hb
    · intro hc
      obtain ⟨a, ha | ha, b, hb, rfl⟩ := h.2.2 c hc
      · exact .inl ⟨a, ha, b, hb, rfl⟩
      · exact .inr ⟨a, ha, b, hb, rfl⟩

/-- Merging disjoint direct sums on the left: if $A_1 \oplus B$ and $A_2 \oplus B$ are disjoint
and $A_1$ and $A_2$ are disjoint, then $(A_1 \cup A_2) \oplus B = (A_1 + B) \cup (A_2 + B)$. -/
theorem IsDirectSum.union_left {A₁ A₂ B C₁ C₂ : Set Γ}
    (h₁ : IsDirectSum A₁ B C₁) (h₂ : IsDirectSum A₂ B C₂) (hdisj : Disjoint C₁ C₂) :
    IsDirectSum (A₁ ∪ A₂) B (C₁ ∪ C₂) := by
  rw [isDirectSum_iff] at h₁ h₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · rintro a (ha | ha) b hb
    · exact .inl (h₁.1 a ha b hb)
    · exact .inr (h₂.1 a ha b hb)
  · rintro a₁ (ha₁ | ha₁) b₁ hb₁ a₂ (ha₂ | ha₂) b₂ hb₂ heq
    · exact h₁.2.1 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
    · exfalso
      exact Set.disjoint_left.mp hdisj (h₁.1 a₁ ha₁ b₁ hb₁) (heq ▸ h₂.1 a₂ ha₂ b₂ hb₂)
    · exfalso
      exact Set.disjoint_left.mp hdisj (heq ▸ h₁.1 a₂ ha₂ b₂ hb₂) (h₂.1 a₁ ha₁ b₁ hb₁)
    · exact h₂.2.1 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
  · rintro c (hc | hc)
    · obtain ⟨a, ha, b, hb, rfl⟩ := h₁.2.2 c hc; exact ⟨a, .inl ha, b, hb, rfl⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := h₂.2.2 c hc; exact ⟨a, .inr ha, b, hb, rfl⟩

/-- Reassociating $(X \oplus T) \oplus A$ into $T \oplus (X \oplus A)$ when all pairwise sums are
direct. -/
theorem IsDirectSum.assoc_to_mid {X T A XT XA TXA : Set Γ}
    (hXT : IsDirectSum X T XT) (hXA : IsDirectSum X A XA) (hT_XA : IsDirectSum T XA TXA) :
    IsDirectSum XT A TXA := by
  rw [isDirectSum_iff] at hXT hXA hT_XA ⊢
  refine ⟨?_, ?_, ?_⟩
  · rintro xt hxt a ha
    obtain ⟨x, hx, t, ht, rfl⟩ := hXT.2.2 xt hxt
    have hassoc : (x + t) + a = t + (x + a) := by abel
    rw [hassoc]
    exact hT_XA.1 t ht (x + a) (hXA.1 x hx a ha)
  · rintro xt₁ hxt₁ a₁ ha₁ xt₂ hxt₂ a₂ ha₂ heq
    obtain ⟨x₁, hx₁, t₁, ht₁, rfl⟩ := hXT.2.2 xt₁ hxt₁
    obtain ⟨x₂, hx₂, t₂, ht₂, rfl⟩ := hXT.2.2 xt₂ hxt₂
    have heq' : t₁ + (x₁ + a₁) = t₂ + (x₂ + a₂) := by
      simpa [add_assoc, add_left_comm] using heq
    obtain ⟨rfl, hxa⟩ := hT_XA.2.1 t₁ ht₁ (x₁ + a₁) (hXA.1 x₁ hx₁ a₁ ha₁)
      t₂ ht₂ (x₂ + a₂) (hXA.1 x₂ hx₂ a₂ ha₂) heq'
    obtain ⟨rfl, rfl⟩ := hXA.2.1 x₁ hx₁ a₁ ha₁ x₂ hx₂ a₂ ha₂ hxa
    exact ⟨rfl, rfl⟩
  · rintro z hz
    obtain ⟨t, ht, xa, hxa, rfl⟩ := hT_XA.2.2 z hz
    obtain ⟨x, hx, a, ha, rfl⟩ := hXA.2.2 xa hxa
    exact ⟨x + t, hXT.1 x hx t ht, a, ha, by abel⟩

/-- Reassociating $(X \oplus T) \oplus A = TXA$ back into $T \oplus (X \oplus A) = TXA$ (and
establishing directness of $X \oplus A$) when $T$ is nonempty and $X \oplus T = XT$. -/
theorem IsDirectSum.assoc_of_left {X T A XT TXA : Set Γ} (hTne : T.Nonempty)
    (hXT : IsDirectSum X T XT) (hXT_A : IsDirectSum XT A TXA) :
    IsDirectSum X A (X + A) ∧ IsDirectSum T (X + A) TXA := by
  rw [isDirectSum_iff] at hXT hXT_A
  have hXA : IsDirectSum X A (X + A) := by
    rw [isDirectSum_add_iff]
    intro x₁ hx₁ a₁ ha₁ x₂ hx₂ a₂ ha₂ heq
    obtain ⟨t₀, ht₀⟩ := hTne
    have heq' : (x₁ + t₀) + a₁ = (x₂ + t₀) + a₂ := by
      calc (x₁ + t₀) + a₁ = (x₁ + a₁) + t₀ := by abel
        _ = (x₂ + a₂) + t₀ := by rw [heq]
        _ = (x₂ + t₀) + a₂ := by abel
    obtain ⟨hxt, rfl⟩ := hXT_A.2.1 (x₁ + t₀) (hXT.1 x₁ hx₁ t₀ ht₀) a₁ ha₁
      (x₂ + t₀) (hXT.1 x₂ hx₂ t₀ ht₀) a₂ ha₂ heq'
    obtain ⟨rfl, _⟩ := hXT.2.1 x₁ hx₁ t₀ ht₀ x₂ hx₂ t₀ ht₀ hxt
    exact ⟨rfl, rfl⟩
  refine ⟨hXA, ?_⟩
  rw [isDirectSum_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro t ht _ ⟨x, hx, a, ha, rfl⟩
    simpa [add_assoc, add_left_comm] using hXT_A.1 (x + t) (hXT.1 x hx t ht) a ha
  · rintro t₁ ht₁ _ ⟨x₁, hx₁, a₁, ha₁, rfl⟩ t₂ ht₂ _ ⟨x₂, hx₂, a₂, ha₂, rfl⟩ heq
    have heq' : (x₁ + t₁) + a₁ = (x₂ + t₂) + a₂ := by simpa [add_assoc, add_left_comm] using heq
    obtain ⟨hxt, rfl⟩ := hXT_A.2.1 (x₁ + t₁) (hXT.1 x₁ hx₁ t₁ ht₁) a₁ ha₁
      (x₂ + t₂) (hXT.1 x₂ hx₂ t₂ ht₂) a₂ ha₂ heq'
    obtain ⟨rfl, rfl⟩ := hXT.2.1 x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂ hxt
    exact ⟨rfl, rfl⟩
  · intro z hz
    obtain ⟨xt, hxt, a, ha, rfl⟩ := hXT_A.2.2 z hz
    obtain ⟨x, hx, t, ht, rfl⟩ := hXT.2.2 xt hxt
    exact ⟨t, ht, x + a, ⟨x, hx, a, ha, rfl⟩, by abel⟩

/-- Transporting a direct sum under an additive group isomorphism $e : \Gamma_1 \simeq+ \Gamma_2$.
-/
theorem IsDirectSum.map_addEquiv {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    (e : Γ₁ ≃+ Γ₂) {A B C : Set Γ₁} (h : IsDirectSum A B C) :
    IsDirectSum (e '' A) (e '' B) (e '' C) := by
  rw [isDirectSum_iff] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, h.1 a ha b hb, map_add e a b⟩
  · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ heq
    rw [← map_add e, ← map_add e] at heq
    obtain ⟨rfl, rfl⟩ := h.2.1 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ (e.injective heq)
    exact ⟨rfl, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := h.2.2 c hc
    exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_add e a b).symm⟩

/-- Transporting a direct sum along an injective additive homomorphism $f : \Gamma_1 \to+ \Gamma_2$.
-/
theorem IsDirectSum.map_injective {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    {f : Γ₁ →+ Γ₂} (hf : Injective f) {A B C : Set Γ₁} (h : IsDirectSum A B C) :
    IsDirectSum (f '' A) (f '' B) (f '' C) := by
  rw [isDirectSum_iff] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, h.1 a ha b hb, map_add f a b⟩
  · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ heq
    rw [← map_add f, ← map_add f] at heq
    obtain ⟨rfl, rfl⟩ := h.2.1 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ (hf heq)
    exact ⟨rfl, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := h.2.2 c hc
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (map_add f a b).symm⟩

/-- Pulling back a direct sum along an injective additive homomorphism
$f : \Gamma_1 \to+ \Gamma_2$. -/
theorem isDirectSum_image_iff_of_injective {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    {f : Γ₁ →+ Γ₂} (hf : Injective f) {A B C : Set Γ₁} :
    IsDirectSum (f '' A) (f '' B) (f '' C) ↔ IsDirectSum A B C := by
  refine ⟨fun h ↦ ?_, IsDirectSum.map_injective hf⟩
  rw [isDirectSum_iff] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨c, hc, hfc⟩ := h.1 (f a) ⟨a, ha, rfl⟩ (f b) ⟨b, hb, rfl⟩
    rw [← map_add f] at hfc
    exact hf hfc ▸ hc
  · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
    have heq' : f a₁ + f b₁ = f a₂ + f b₂ := by rw [← map_add f, ← map_add f, heq]
    obtain ⟨ha, hb⟩ := h.2.1 (f a₁) ⟨a₁, ha₁, rfl⟩ (f b₁) ⟨b₁, hb₁, rfl⟩
      (f a₂) ⟨a₂, ha₂, rfl⟩ (f b₂) ⟨b₂, hb₂, rfl⟩ heq'
    exact ⟨hf ha, hf hb⟩
  · intro c hc
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hfab⟩ := h.2.2 (f c) ⟨c, hc, rfl⟩
    rw [← map_add f] at hfab
    exact ⟨a, ha, b, hb, hf hfab⟩

end DirectSum

/-! ### Subgroup Periodicity and Fundamental Domains -/

section PeriodicityAndDomains

variable {Γ : Type*} [AddCommGroup Γ]

/-- A subset $A \subseteq \Gamma$ is $H$-periodic (invariant under translation by $H$) if
$a + h \in A$ for all $a \in A$ and $h \in H$. -/
def IsSubgroupPeriodic (H : AddSubgroup Γ) (A : Set Γ) : Prop :=
  ∀ h ∈ H, ∀ a ∈ A, a + h ∈ A

theorem isSubgroupPeriodic_def (H : AddSubgroup Γ) (A : Set Γ) :
    IsSubgroupPeriodic H A ↔ ∀ h ∈ H, ∀ a ∈ A, a + h ∈ A :=
  Iff.rfl

/-- An $H$-periodic subset is closed under adding or subtracting any element of $H$. -/
theorem IsSubgroupPeriodic.add_mem {H : AddSubgroup Γ} {A : Set Γ}
    (hA : IsSubgroupPeriodic H A) {a h : Γ} (ha : a ∈ A) (hh : h ∈ H) : a + h ∈ A :=
  hA h hh a ha

/-- Invariance of membership in an $H$-periodic subset under $H$-shifts. -/
theorem IsSubgroupPeriodic.mem_add_iff {H : AddSubgroup Γ} {A : Set Γ}
    (hA : IsSubgroupPeriodic H A) {a h : Γ} (hh : h ∈ H) : a + h ∈ A ↔ a ∈ A :=
  ⟨fun ha ↦ by simpa using hA.add_mem ha (H.neg_mem hh), fun ha ↦ hA.add_mem ha hh⟩

/-- A `vadd`-translate of an $H$-periodic set remains $H$-periodic. -/
theorem IsSubgroupPeriodic.vadd {H : AddSubgroup Γ} {A : Set Γ}
    (hA : IsSubgroupPeriodic H A) (v : Γ) : IsSubgroupPeriodic H (v +ᵥ A) := by
  rintro h hh _ ⟨a, ha, rfl⟩
  exact ⟨a + h, hA h hh a ha, by dsimp; rw [add_assoc]⟩

/-- The preimage of any subset under a homomorphism $\pi : \Gamma_1 \to+ \Gamma_2$ is
$\ker(\pi)$-periodic. -/
theorem isSubgroupPeriodic_ker_preimage {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    (π : Γ₁ →+ Γ₂) (A : Set Γ₂) : IsSubgroupPeriodic π.ker (π ⁻¹' A) := by
  intro h hh a ha
  rw [AddMonoidHom.mem_ker] at hh
  change π (a + h) ∈ A
  rw [map_add, hh, add_zero]
  exact ha

/-- A subset $B \subseteq \Gamma$ that is $\ker(\pi)$-periodic for a homomorphism
$\pi : \Gamma \to+ \Delta$ is the preimage $\pi^{-1}(\pi(B))$. -/
theorem IsSubgroupPeriodic.preimage_image_eq {Δ : Type*} [AddCommGroup Δ]
    {π : Γ →+ Δ} {B : Set Γ} (hper : IsSubgroupPeriodic π.ker B) :
    π ⁻¹' (π '' B) = B := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨b, hb, hbx⟩
  have hker : x - b ∈ π.ker := by rw [AddMonoidHom.mem_ker, map_sub, hbx, sub_self]
  simpa using hper (x - b) hker b hb

/-- Replacing $T'$ by $T$ in a direct sum $T' \oplus A$ when $T' \oplus H = T \oplus H$ and $A$ is
$H$-periodic. -/
theorem IsDirectSum.replace_of_periodic {H : AddSubgroup Γ} {T' T U A : Set Γ}
    (hT' : IsDirectSum T' (H : Set Γ) U) (hT : IsDirectSum T (H : Set Γ) U)
    (hper : IsSubgroupPeriodic H A) :
    (IsDirectSum T' A (T' + A) ↔ IsDirectSum T A (T + A)) ∧ T' + A = T + A := by
  have heq : T' + A = T + A := by
    ext x
    constructor
    · rintro ⟨t', ht', a, ha, rfl⟩
      have hu : t' + (0 : Γ) ∈ U := (isDirectSum_iff.mp hT').1 t' ht' 0 H.zero_mem
      obtain ⟨t, ht, h, hh, hth⟩ := (isDirectSum_iff.mp hT).2.2 (t' + 0) hu
      rw [add_zero] at hth
      refine ⟨t, ht, a + h, hper h hh a ha, ?_⟩
      calc t + (a + h) = (t + h) + a := by abel
        _ = t' + a := by rw [hth]
    · rintro ⟨t, ht, a, ha, rfl⟩
      have hu : t + (0 : Γ) ∈ U := (isDirectSum_iff.mp hT).1 t ht 0 H.zero_mem
      obtain ⟨t', ht', h, hh, hth⟩ := (isDirectSum_iff.mp hT').2.2 (t + 0) hu
      rw [add_zero] at hth
      refine ⟨t', ht', a + h, hper h hh a ha, ?_⟩
      calc t' + (a + h) = (t' + h) + a := by abel
        _ = t + a := by rw [hth]
  refine ⟨?_, heq⟩
  suffices key : ∀ {P Q : Set Γ},
      IsDirectSum P (H : Set Γ) U → IsDirectSum Q (H : Set Γ) U →
        IsDirectSum P A (P + A) → IsDirectSum Q A (Q + A) from
    ⟨key hT' hT, key hT hT'⟩
  intro P Q hP hQ hPA
  rw [isDirectSum_add_iff] at hPA ⊢
  intro q₁ hq₁ a₁ ha₁ q₂ hq₂ a₂ ha₂ hsum
  obtain ⟨p₁, hp₁, h₁, hh₁, hp₁_eq⟩ :=
    (isDirectSum_iff.mp hP).2.2 (q₁ + 0) ((isDirectSum_iff.mp hQ).1 q₁ hq₁ 0 H.zero_mem)
  obtain ⟨p₂, hp₂, h₂, hh₂, hp₂_eq⟩ :=
    (isDirectSum_iff.mp hP).2.2 (q₂ + 0) ((isDirectSum_iff.mp hQ).1 q₂ hq₂ 0 H.zero_mem)
  rw [add_zero] at hp₁_eq hp₂_eq
  have hsum_p : p₁ + (a₁ + h₁) = p₂ + (a₂ + h₂) := by
    calc p₁ + (a₁ + h₁) = (p₁ + h₁) + a₁ := by abel
      _ = q₁ + a₁ := by rw [hp₁_eq]
      _ = q₂ + a₂ := hsum
      _ = (p₂ + h₂) + a₂ := by rw [hp₂_eq]
      _ = p₂ + (a₂ + h₂) := by abel
  obtain ⟨rfl, ha_eq⟩ := hPA p₁ hp₁ (a₁ + h₁) (hper h₁ hh₁ a₁ ha₁)
    p₂ hp₂ (a₂ + h₂) (hper h₂ hh₂ a₂ ha₂) hsum_p
  have hq_diff : q₁ + 0 = q₂ + (h₁ - h₂) := by
    calc q₁ + 0 = p₁ + h₁ := by rw [add_zero, hp₁_eq]
      _ = (p₁ + h₂) + (h₁ - h₂) := by abel
      _ = q₂ + (h₁ - h₂) := by rw [hp₂_eq]
  obtain ⟨rfl, h0⟩ := (isDirectSum_iff.mp hQ).2.1 q₁ hq₁ 0 H.zero_mem
    q₂ hq₂ (h₁ - h₂) (H.sub_mem hh₁ hh₂) hq_diff
  exact ⟨rfl, add_left_cancel hsum⟩

/-- A $k$-tuple $(A_1, \dots, A_k) \in (2^\Gamma)^k$ is periodic if there exists a finite-index
subgroup $\Gamma_0 \le \Gamma$ fixing every $A_j$. -/
def IsPeriodicTuple {k : ℕ} (A : Fin k → Set Γ) : Prop :=
  ∃ Γ₀ : AddSubgroup Γ, Γ₀.FiniteIndex ∧ ∀ j : Fin k, IsSubgroupPeriodic Γ₀ (A j)

theorem isPeriodicTuple_def {k : ℕ} (A : Fin k → Set Γ) :
    IsPeriodicTuple A ↔
      ∃ Γ₀ : AddSubgroup Γ, Γ₀.FiniteIndex ∧ ∀ j : Fin k, IsSubgroupPeriodic Γ₀ (A j) :=
  Iff.rfl

/-- Equivalent direct-sum characterization of periodic $k$-tuples: $(A_1, \dots, A_k)$ is periodic
iff there exist a finite-index subgroup $\Gamma_0 \le \Gamma$ and finite sets $C_1, \dots, C_k$
with $A_j = C_j \oplus \Gamma_0$. -/
theorem isPeriodicTuple_iff_exists_directSum {k : ℕ} (A : Fin k → Set Γ) :
    IsPeriodicTuple A ↔
      ∃ Γ₀ : AddSubgroup Γ, Γ₀.FiniteIndex ∧
        ∃ C : Fin k → Set Γ, (∀ j, (C j).Finite) ∧
          ∀ j, IsDirectSum (C j) (Γ₀ : Set Γ) (A j) := by
  constructor
  · rintro ⟨Γ₀, hfin, hper⟩
    obtain ⟨D, hD, _⟩ := Γ₀.exists_isComplement_left 0
    have hD_fin : D.Finite := hD.finite_left
    refine ⟨Γ₀, hfin, fun j ↦ A j ∩ D, fun j ↦ hD_fin.subset Set.inter_subset_right, fun j ↦ ?_⟩
    rw [isDirectSum_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro c ⟨hcA, _⟩ g hg; exact hper j g hg c hcA
    · rintro c₁ ⟨_, hc₁D⟩ g₁ hg₁ c₂ ⟨_, hc₂D⟩ g₂ hg₂ heq
      have hDc := isDirectSum_univ_iff_isComplement.mpr hD
      rw [isDirectSum_iff] at hDc
      exact hDc.2.1 c₁ hc₁D g₁ hg₁ c₂ hc₂D g₂ hg₂ heq
    · intro a ha
      have hDc := isDirectSum_univ_iff_isComplement.mpr hD
      rw [isDirectSum_iff] at hDc
      obtain ⟨d, hd, g, hg, rfl⟩ := hDc.2.2 a (Set.mem_univ a)
      have hdA : d ∈ A j := by simpa using hper j (-g) (Γ₀.neg_mem hg) (d + g) ha
      exact ⟨d, ⟨hdA, hd⟩, g, hg, rfl⟩
  · rintro ⟨Γ₀, hfin, C, _, hds⟩
    refine ⟨Γ₀, hfin, fun j g hg a ha ↦ ?_⟩
    obtain ⟨c, hc, g₀, hg₀, rfl⟩ := (isDirectSum_iff.mp (hds j)).2.2 a ha
    rw [add_assoc]
    exact (isDirectSum_iff.mp (hds j)).1 c hc (g₀ + g) (Γ₀.add_mem hg₀ hg)

/-- A fundamental domain for a subgroup $L \le \Gamma$: equivalently $D \oplus L = \Gamma$. -/
def IsFundamentalDomain (D : Set Γ) (L : AddSubgroup Γ) : Prop :=
  IsDirectSum D (L : Set Γ) Set.univ

theorem isFundamentalDomain_def (D : Set Γ) (L : AddSubgroup Γ) :
    IsFundamentalDomain D L ↔ IsDirectSum D (L : Set Γ) Set.univ :=
  Iff.rfl

@[simp, grind =]
theorem isFundamentalDomain_iff_isComplement (D : Set Γ) (L : AddSubgroup Γ) :
    IsFundamentalDomain D L ↔ AddSubgroup.IsComplement D (L : Set Γ) :=
  isDirectSum_univ_iff_isComplement

/-- Fundamental domain characterization: $D$ contains a unique representative of each coset of $L$.
-/
theorem isFundamentalDomain_iff_existsUnique_mem (D : Set Γ) (L : AddSubgroup Γ) :
    IsFundamentalDomain D L ↔ ∀ g : Γ, ∃! d : D, g - (d : Γ) ∈ L := by
  rw [isFundamentalDomain_iff_isComplement, AddSubgroup.isComplement_iff_existsUnique_neg_add_mem]
  simp only [neg_add_eq_sub, SetLike.mem_coe]

/-- Adjusting any fundamental domain $D$ for $L$ to a fundamental domain containing $0$ without
changing $D \setminus L$. -/
theorem exists_isFundamentalDomain_zero_mem (D : Set Γ) (L : AddSubgroup Γ)
    (hD : IsFundamentalDomain D L) :
    ∃ D' : Set Γ, IsFundamentalDomain D' L ∧ (0 : Γ) ∈ D' ∧
      D' \ (L : Set Γ) = D \ (L : Set Γ) := by
  have hDu := (isFundamentalDomain_iff_existsUnique_mem D L).mp hD 0
  obtain ⟨⟨d₀, hd₀⟩, hd₀L, huniq⟩ := hDu
  have hd₀_mem : d₀ ∈ L := by simpa using L.neg_mem (by simpa using hd₀L : -d₀ ∈ L)
  let D' : Set Γ := insert (0 : Γ) (D \ {d₀})
  have hD'_sub : IsFundamentalDomain D' L := by
    rw [isFundamentalDomain_def, isDirectSum_iff]
    have hD' := isDirectSum_iff.mp hD
    refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
    · rintro d₁ (rfl | ⟨hd₁, hd₁_ne⟩) l₁ hl₁ d₂ (rfl | ⟨hd₂, hd₂_ne⟩) l₂ hl₂ heq
      · exact ⟨rfl, by simpa using heq⟩
      · exfalso
        have hl : d₂ ∈ L := by
          have : d₂ = l₁ - l₂ := by
            calc d₂ = (0 + l₁) - l₂ := by rw [heq]; abel
              _ = l₁ - l₂ := by rw [zero_add]
          exact this ▸ L.sub_mem hl₁ hl₂
        have hhd₂ : (⟨d₂, hd₂⟩ : D) = ⟨d₀, hd₀⟩ :=
          huniq ⟨d₂, hd₂⟩ (by simpa using L.neg_mem hl)
        exact hd₂_ne (congrArg Subtype.val hhd₂)
      · exfalso
        have hl : d₁ ∈ L := by
          have : d₁ = l₂ - l₁ := by
            calc d₁ = (0 + l₂) - l₁ := by rw [← heq]; abel
              _ = l₂ - l₁ := by rw [zero_add]
          exact this ▸ L.sub_mem hl₂ hl₁
        have hhd₁ : (⟨d₁, hd₁⟩ : D) = ⟨d₀, hd₀⟩ :=
          huniq ⟨d₁, hd₁⟩ (by simpa using L.neg_mem hl)
        exact hd₁_ne (congrArg Subtype.val hhd₁)
      · exact hD'.2.1 d₁ hd₁ l₁ hl₁ d₂ hd₂ l₂ hl₂ heq
    · intro g _
      obtain ⟨d, hd, l, hl, rfl⟩ := hD'.2.2 g (Set.mem_univ g)
      by_cases hdd : d = d₀
      · subst hdd
        exact ⟨0, .inl rfl, d + l, L.add_mem hd₀_mem hl, by abel⟩
      · exact ⟨d, .inr ⟨hd, hdd⟩, l, hl, rfl⟩
  refine ⟨D', hD'_sub, .inl rfl, ?_⟩
  ext x
  simp only [D', Set.mem_sdiff, Set.mem_insert_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨rfl | ⟨hxD, _⟩, hxL⟩
    · exact absurd L.zero_mem hxL
    · exact ⟨hxD, hxL⟩
  · rintro ⟨hxD, hxL⟩
    refine ⟨.inr ⟨hxD, ?_⟩, hxL⟩
    rintro rfl
    exact hxL hd₀_mem

end PeriodicityAndDomains

/-! ### Explicit Scaling and Co-Tile Spaces -/

section TileSpaces

/-- Explicit scalar dilation $N A = \{N v : v \in A\}$, kept distinct from Mathlib's pointwise
$N$-fold sumset action. -/
def scaleSet {M : Type*} [SMul ℕ M] (N : ℕ) (A : Set M) : Set M :=
  (fun v ↦ N • v) '' A

theorem scaleSet_def {M : Type*} [SMul ℕ M] (N : ℕ) (A : Set M) :
    scaleSet N A = (fun v ↦ N • v) '' A :=
  rfl

@[simp, grind =]
theorem mem_scaleSet_iff {M : Type*} [SMul ℕ M] {N : ℕ} {A : Set M} {x : M} :
    x ∈ scaleSet N A ↔ ∃ a ∈ A, N • a = x :=
  Iff.rfl

/-- Coordinatewise dilation of a $k$-tuple of subsets. -/
def scaleTuple {k : ℕ} {M : Type*} [SMul ℕ M] (N : ℕ) (A : Fin k → Set M) : Fin k → Set M :=
  fun j ↦ scaleSet N (A j)

theorem scaleTuple_def {k : ℕ} {M : Type*} [SMul ℕ M] (N : ℕ) (A : Fin k → Set M) :
    scaleTuple N A = fun j ↦ scaleSet N (A j) :=
  rfl

@[simp, grind =]
theorem scaleTuple_apply {k : ℕ} {M : Type*} [SMul ℕ M] (N : ℕ) (A : Fin k → Set M) (j : Fin k) :
    scaleTuple N A j = scaleSet N (A j) :=
  rfl

/-- Scaling a subgroup $L \le \Gamma$ by $N \in \mathbb{N}$ as an `AddSubgroup`. -/
def scaleSubgroup {Γ : Type*} [AddCommGroup Γ] (N : ℕ) (L : AddSubgroup Γ) : AddSubgroup Γ :=
  L.map (nsmulAddMonoidHom N)

theorem scaleSubgroup_def {Γ : Type*} [AddCommGroup Γ] (N : ℕ) (L : AddSubgroup Γ) :
    scaleSubgroup N L = L.map (nsmulAddMonoidHom N) :=
  rfl

@[simp, grind =]
theorem coe_scaleSubgroup {Γ : Type*} [AddCommGroup Γ] (N : ℕ) (L : AddSubgroup Γ) :
    (scaleSubgroup N L : Set Γ) = scaleSet N (L : Set Γ) := by
  ext x; simp [scaleSubgroup, scaleSet]

@[simp, grind =]
theorem mem_scaleSubgroup_iff {Γ : Type*} [AddCommGroup Γ] {N : ℕ} {L : AddSubgroup Γ} {x : Γ} :
    x ∈ scaleSubgroup N L ↔ ∃ y ∈ L, N • y = x := by
  rw [← SetLike.mem_coe, coe_scaleSubgroup, mem_scaleSet_iff]
  rfl

@[simp, grind =]
theorem scaleSubgroup_bot {Γ : Type*} [AddCommGroup Γ] (N : ℕ) :
    scaleSubgroup N (⊥ : AddSubgroup Γ) = ⊥ := by
  ext x; simp [mem_scaleSubgroup_iff, eq_comm]

/-- Scaling an abelian group by a positive integer $N$ on `Fin d → ℤ` is injective. -/
theorem nsmul_fin_int_injective {d N : ℕ} (hN : 0 < N) :
    Injective (fun v : Fin d → ℤ ↦ N • v) := by
  intro v₁ v₂ h
  ext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by exact_mod_cast hN.ne') hi

/-- The space $\mathrm{Tile}(F_1, \dots, F_k; E)$ of co-tile tuples $(A_1, \dots, A_k)$ satisfying
$\biguplus_{j=1}^k (F_j \oplus A_j) = E$. -/
def Tile {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (F : Fin k → Set Γ) (E : Set Γ) :
    Set (Fin k → Set Γ) :=
  { A : Fin k → Set Γ |
    (∀ j, IsDirectSum (F j) (A j) (F j + A j)) ∧
    Pairwise (Disjoint on fun j ↦ F j + A j) ∧
    (⋃ j, F j + A j) = E }

theorem tile_def {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (F : Fin k → Set Γ) (E : Set Γ) :
    Tile F E = { A : Fin k → Set Γ |
      (∀ j, IsDirectSum (F j) (A j) (F j + A j)) ∧
      Pairwise (Disjoint on fun j ↦ F j + A j) ∧
      (⋃ j, F j + A j) = E } :=
  rfl

@[simp, grind =]
theorem mem_tile_iff {Γ : Type*} [AddCommGroup Γ] {k : ℕ} {F : Fin k → Set Γ} {E : Set Γ}
    {A : Fin k → Set Γ} :
    A ∈ Tile F E ↔
      (∀ j, IsDirectSum (F j) (A j) (F j + A j)) ∧
      Pairwise (Disjoint on fun j ↦ F j + A j) ∧
      (⋃ j, F j + A j) = E :=
  Iff.rfl

/-- Bijection characterization of `Tile F E`: addition maps
$\{(j, f, a) \mid f \in F_j \land a \in A_j\}$ bijectively onto $E$. -/
theorem mem_tile_iff_bijOn {Γ : Type*} [AddCommGroup Γ] {k : ℕ} {F : Fin k → Set Γ} {E : Set Γ}
    {A : Fin k → Set Γ} :
    A ∈ Tile F E ↔
      Set.BijOn (fun p : Σ _ : Fin k, Γ × Γ ↦ p.2.1 + p.2.2)
        { p | p.2.1 ∈ F p.1 ∧ p.2.2 ∈ A p.1 } E := by
  rw [mem_tile_iff, Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]
  constructor
  · rintro ⟨hds, hdisj, hunion⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨j, f, a⟩ ⟨hf, ha⟩
      rw [← hunion]
      exact Set.mem_iUnion.mpr ⟨j, Set.add_mem_add hf ha⟩
    · rintro ⟨j₁, f₁, a₁⟩ ⟨hf₁, ha₁⟩ ⟨j₂, f₂, a₂⟩ ⟨hf₂, ha₂⟩ heq
      by_cases hj : j₁ = j₂
      · subst hj
        obtain ⟨rfl, rfl⟩ := (isDirectSum_add_iff.mp (hds j₁)) f₁ hf₁ a₁ ha₁ f₂ hf₂ a₂ ha₂ heq
        rfl
      · exfalso
        exact Set.disjoint_left.mp (hdisj hj)
          (Set.add_mem_add hf₁ ha₁) (heq ▸ Set.add_mem_add hf₂ ha₂)
    · intro x hx
      rw [← hunion, Set.mem_iUnion] at hx
      obtain ⟨j, f, hf, a, ha, rfl⟩ := hx
      exact ⟨⟨j, f, a⟩, ⟨hf, ha⟩, rfl⟩
  · rintro ⟨hm, hi, hs⟩
    refine ⟨fun j ↦ isDirectSum_add_iff.mpr ?_, fun i j hij ↦ ?_, ?_⟩
    · intro f₁ hf₁ a₁ ha₁ f₂ hf₂ a₂ ha₂ heq
      have h := hi (x₁ := ⟨j, (f₁, a₁)⟩) ⟨hf₁, ha₁⟩ (x₂ := ⟨j, (f₂, a₂)⟩) ⟨hf₂, ha₂⟩ heq
      have hfst : f₁ = f₂ := congrArg (fun p : Σ _ : Fin k, Γ × Γ ↦ p.2.1) h
      have hsnd : a₁ = a₂ := congrArg (fun p : Σ _ : Fin k, Γ × Γ ↦ p.2.2) h
      exact ⟨hfst, hsnd⟩
    · simp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro x ⟨f₁, hf₁, a₁, ha₁, rfl⟩ ⟨f₂, hf₂, a₂, ha₂, heq⟩
      have h := hi (x₁ := ⟨i, (f₁, a₁)⟩) ⟨hf₁, ha₁⟩ (x₂ := ⟨j, (f₂, a₂)⟩) ⟨hf₂, ha₂⟩ heq.symm
      exact hij (congrArg Sigma.fst h)
    · ext x
      constructor
      · rw [Set.mem_iUnion]
        rintro ⟨j, f, hf, a, ha, rfl⟩
        exact hm (x := ⟨j, (f, a)⟩) ⟨hf, ha⟩
      · intro hx
        obtain ⟨⟨j, f, a⟩, ⟨hf, ha⟩, rfl⟩ := hs hx
        exact Set.mem_iUnion.mpr ⟨j, Set.add_mem_add hf ha⟩

/-- The anchored co-tile space $\mathrm{Tile}_0(F_1, \dots, F_k; E)$, consisting of co-tile tuples
$(A_1, \dots, A_k) \in \mathrm{Tile}(F_1, \dots, F_k; E)$ with $0 \in \biguplus_{j=1}^k A_j$. -/
def TileZero {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (F : Fin k → Set Γ) (E : Set Γ) :
    Set (Fin k → Set Γ) :=
  { A ∈ Tile F E | Pairwise (Disjoint on A) ∧ (0 : Γ) ∈ ⋃ j, A j }

theorem tileZero_def {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (F : Fin k → Set Γ) (E : Set Γ) :
    TileZero F E = { A ∈ Tile F E | Pairwise (Disjoint on A) ∧ (0 : Γ) ∈ ⋃ j, A j } :=
  rfl

@[simp, grind =]
theorem mem_tileZero_iff {Γ : Type*} [AddCommGroup Γ] {k : ℕ} {F : Fin k → Set Γ} {E : Set Γ}
    {A : Fin k → Set Γ} :
    A ∈ TileZero F E ↔ A ∈ Tile F E ∧ Pairwise (Disjoint on A) ∧ (0 : Γ) ∈ ⋃ j, A j :=
  Iff.rfl

/-- When $0 \in F_j$ for every $j$, pairwise disjointness of $F_j + A_j$ automatically implies
pairwise disjointness of $A_j$. -/
theorem mem_tileZero_iff_of_zero_mem {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    {F : Fin k → Set Γ} (h0 : ∀ j, (0 : Γ) ∈ F j) {E : Set Γ} {A : Fin k → Set Γ} :
    A ∈ TileZero F E ↔ A ∈ Tile F E ∧ (0 : Γ) ∈ ⋃ j, A j := by
  rw [mem_tileZero_iff]
  refine ⟨fun ⟨hA, _, hmem⟩ ↦ ⟨hA, hmem⟩, fun ⟨hA, hmem⟩ ↦ ⟨hA, fun i j hij ↦ ?_, hmem⟩⟩
  refine (hA.2.1 hij).mono ?_ ?_
  · intro a ha; exact ⟨0, h0 i, a, ha, zero_add a⟩
  · intro a ha; exact ⟨0, h0 j, a, ha, zero_add a⟩

/-- Uniform translation of a co-tile tuple preserves `Tile _ Set.univ`. -/
theorem Tile.vadd_univ {Γ : Type*} [AddCommGroup Γ] {k : ℕ} {F : Fin k → Set Γ}
    {A : Fin k → Set Γ} (hA : A ∈ Tile F Set.univ) (v : Γ) :
    (fun j ↦ v +ᵥ A j) ∈ Tile F Set.univ := by
  have hsum : ∀ j, F j + (v +ᵥ A j) = v +ᵥ (F j + A j) := fun j ↦ by
    ext x
    simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨f, hf, _, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨f + a, ⟨f, hf, a, ha, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨f, hf, a, ha, rfl⟩, rfl⟩
      exact ⟨f, hf, v + a, ⟨a, ha, rfl⟩, by abel⟩
  rw [mem_tile_iff] at hA ⊢
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [hsum j]
    exact (hA.1 j).vadd_right v
  · simp only [Function.onFun, hsum, Set.disjoint_left, Set.mem_vadd_set, vadd_eq_add]
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    have hy : y₁ = y₂ := add_left_cancel heq.symm
    exact Set.disjoint_left.mp (hA.2.1 hij) hy₁ (hy ▸ hy₂)
  · simp only [hsum]
    ext x
    constructor
    · intro _; exact Set.mem_univ _
    · intro _
      have hx : (-v + x) ∈ ⋃ j, F j + A j := hA.2.2 ▸ Set.mem_univ _
      rw [Set.mem_iUnion] at hx ⊢
      obtain ⟨j, hj⟩ := hx
      exact ⟨j, -v + x, hj, by simp⟩

/-- Translating a tile tuple `(F_1, ..., F_k)` by `(v_1, ..., v_k)` shifts co-tile membership
by `(-v_1, ..., -v_k)`. -/
theorem vadd_mem_tile_iff {Γ : Type*} [AddCommGroup Γ] {k : ℕ} {F : Fin k → Set Γ}
    (v : Fin k → Γ) {E : Set Γ} {A : Fin k → Set Γ} :
    (fun j ↦ -v j +ᵥ A j) ∈ Tile (fun j ↦ v j +ᵥ F j) E ↔ A ∈ Tile F E := by
  have hsum : ∀ j, (v j +ᵥ F j) + (-v j +ᵥ A j) = F j + A j := fun j ↦ by
    ext x
    simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨f, hf, a, ha, by abel⟩
    · rintro ⟨f, hf, a, ha, rfl⟩
      exact ⟨v j + f, ⟨f, hf, rfl⟩, -v j + a, ⟨a, ha, rfl⟩, by abel⟩
  simp only [mem_tile_iff, hsum]
  refine and_congr_left fun _ ↦ forall_congr' fun j ↦ ?_
  constructor
  · intro h
    have h' := (h.vadd_left (-v j)).vadd_right (v j)
    simpa [vadd_vadd] using h'
  · intro h
    have h' := (h.vadd_left (v j)).vadd_right (-v j)
    simpa [hsum j, vadd_vadd] using h'

/-- A $k$-tuple $(F_1, \dots, F_k)$ of finite subsets of $\Gamma$ is aperiodic if
$\mathrm{Tile}(F_1, \dots, F_k; \Gamma)$ is nonempty and contains no periodic $k$-tuple. -/
def IsAperiodicTuple {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (F : Fin k → Finset Γ) : Prop :=
  (Tile (fun j ↦ (F j : Set Γ)) Set.univ).Nonempty ∧
    ∀ A ∈ Tile (fun j ↦ (F j : Set Γ)) Set.univ, ¬ IsPeriodicTuple A

theorem isAperiodicTuple_def {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (F : Fin k → Finset Γ) :
    IsAperiodicTuple F ↔
      (Tile (fun j ↦ (F j : Set Γ)) Set.univ).Nonempty ∧
        ∀ A ∈ Tile (fun j ↦ (F j : Set Γ)) Set.univ, ¬ IsPeriodicTuple A :=
  Iff.rfl

/-- Transport of `Tile` under scaling by a positive integer $N$ on $\mathbb{Z}^d$. -/
theorem scaleTuple_mem_tile_iff {d k N : ℕ} (hN : 0 < N)
    {F : Fin k → Set (Fin d → ℤ)} {E : Set (Fin d → ℤ)} {A : Fin k → Set (Fin d → ℤ)} :
    scaleTuple N A ∈ Tile (fun j ↦ scaleSet N (F j)) (scaleSet N E) ↔ A ∈ Tile F E := by
  let f : (Fin d → ℤ) →+ (Fin d → ℤ) := nsmulAddMonoidHom N
  have hf : Injective f := nsmul_fin_int_injective hN
  have hadd : ∀ j, scaleSet N (F j) + scaleTuple N A j = f '' (F j + A j) := fun j ↦ by
    ext x
    simp only [scaleTuple_apply, scaleSet, Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, map_add f u v⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, (map_add f u v).symm⟩
  simp only [mem_tile_iff]
  constructor
  · rintro ⟨hds, hdisj, hunion⟩
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · have hj := hds j
      rw [hadd j] at hj
      exact (isDirectSum_image_iff_of_injective hf).mp hj
    · rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      have hxi' : f x ∈ scaleSet N (F i) + scaleTuple N A i := by
        rw [hadd i]; exact Set.mem_image_of_mem f hxi
      have hxj' : f x ∈ scaleSet N (F j) + scaleTuple N A j := by
        rw [hadd j]; exact Set.mem_image_of_mem f hxj
      exact Set.disjoint_left.mp (hdisj hij) hxi' hxj'
    · apply Set.image_injective.mpr hf
      rw [Set.image_iUnion]
      refine Eq.trans ?_ hunion
      exact Set.iUnion_congr fun j ↦ (hadd j).symm
  · rintro ⟨hds, hdisj, hunion⟩
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · rw [hadd j]
      exact (hds j).map_injective hf
    · rw [Function.onFun, hadd i, hadd j, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      obtain rfl : y = x := hf heq
      exact Set.disjoint_left.mp (hdisj hij) hx hy
    · simp only [hadd, ← Set.image_iUnion, hunion]
      rfl

end TileSpaces

/-! ### Tensor Homomorphism and Quotient Direct-Sum Lemmas (Lemma 2.2) -/

section QuotientLemmas

/-- Coordinatewise homomorphism $\pi^{\otimes k} : (\mathbb{Z}^d)^k \to \Gamma^k$ defined by
$\pi^{\otimes k}(v_1, \dots, v_k) = (\pi(v_1), \dots, \pi(v_k))$. -/
def piTensor {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ] {k : ℕ} (π : M →+ Γ) :
    (Fin k → M) →+ (Fin k → Γ) where
  toFun v j := π (v j)
  map_zero' := by ext j; simp
  map_add' v w := by ext j; simp

theorem piTensor_def {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ] {k : ℕ} (π : M →+ Γ) :
    piTensor π = AddMonoidHom.compLeft π (Fin k) :=
  rfl

@[simp, grind =]
theorem piTensor_apply {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ] {k : ℕ} (π : M →+ Γ)
    (v : Fin k → M) (j : Fin k) : piTensor π v j = π (v j) :=
  rfl

/-- Pullback of a $k$-tuple of subsets along $\pi : M \to+ \Gamma$, corresponding to
$(\pi^{\otimes k})^{-1}$ on product sets `Set.univ.pi A`. -/
def preimageTuple {M Γ : Type*} {k : ℕ} (π : M → Γ) (A : Fin k → Set Γ) : Fin k → Set M :=
  fun j ↦ π ⁻¹' A j

@[simp, grind =]
theorem preimageTuple_apply {M Γ : Type*} {k : ℕ} (π : M → Γ) (A : Fin k → Set Γ) (j : Fin k) :
    preimageTuple π A j = π ⁻¹' A j :=
  rfl

/-- Set-theoretic product identity $(\pi^{\otimes k})^{-1}(\prod_j A_j) = \prod_j \pi^{-1}(A_j)$.
-/
theorem preimage_piTensor_univ_pi {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ] {k : ℕ}
    (π : M →+ Γ) (A : Fin k → Set Γ) :
    piTensor π ⁻¹' Set.univ.pi A = Set.univ.pi (preimageTuple π A) := by
  ext v; simp

/-- **Lemma 2.2(a)**: if $\pi : M \to+ \Gamma$ is a group
homomorphism, $A \oplus B = C$ in $M$, and $B$ is $\ker(\pi)$-periodic, then
$\pi(A) \oplus \pi(B) = \pi(C)$ in $\Gamma$. -/
theorem IsDirectSum.image_of_surjective_of_periodic {M Γ : Type*}
    [AddCommGroup M] [AddCommGroup Γ] (π : M →+ Γ) {A B C : Set M}
    (hABC : IsDirectSum A B C) (hper : IsSubgroupPeriodic π.ker B) :
    IsDirectSum (π '' A) (π '' B) (π '' C) := by
  rw [isDirectSum_iff] at hABC ⊢
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, hABC.1 a ha b hb, map_add π a b⟩
  · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ heq
    rw [← map_add π, ← map_add π] at heq
    have hv : (a₁ + b₁) - (a₂ + b₂) ∈ π.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, heq, sub_self]
    let v : M := (a₁ + b₁) - (a₂ + b₂)
    have hb₃ : b₂ + v ∈ B := hper v hv b₂ hb₂
    have hsum : a₁ + b₁ = a₂ + (b₂ + v) := by dsimp [v]; abel
    obtain ⟨rfl, hb_eq⟩ := hABC.2.1 a₁ ha₁ b₁ hb₁ a₂ ha₂ (b₂ + v) hb₃ hsum
    have hv_eq : π v = 0 := AddMonoidHom.mem_ker.mp hv
    refine ⟨rfl, ?_⟩
    calc π b₁ = π (b₂ + v) := congrArg π hb_eq
      _ = π b₂ + π v := map_add π b₂ v
      _ = π b₂ := by rw [hv_eq, add_zero]
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hABC.2.2 c hc
    exact ⟨π a, ⟨a, ha, rfl⟩, π b, ⟨b, hb, rfl⟩, (map_add π a b).symm⟩

/-- **Lemma 2.2(b)**: if $C_1, \dots, C_k \subseteq M$ are each
$\ker(\pi)$-periodic and pairwise disjoint with $\biguplus_{j=1}^k C_j = C$, then
$\pi(C_1), \dots, \pi(C_k)$ are pairwise disjoint with $\biguplus_{j=1}^k \pi(C_j) = \pi(C)$. -/
theorem pairwiseDisjoint_image_of_surjective_of_periodic {M Γ : Type*}
    [AddCommGroup M] [AddCommGroup Γ] {k : ℕ} (π : M →+ Γ)
    {C : Fin k → Set M} {E : Set M} (hdisj : Pairwise (Disjoint on C))
    (hunion : (⋃ j, C j) = E) (hper : ∀ j, IsSubgroupPeriodic π.ker (C j)) :
    Pairwise (Disjoint on fun j ↦ π '' C j) ∧ (⋃ j, π '' C j) = π '' E := by
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, heq⟩
    have hker : c₂ - c₁ ∈ π.ker := by rw [AddMonoidHom.mem_ker, map_sub, heq, sub_self]
    have hc₂' : c₂ ∈ C i := by simpa using (hper i) (c₂ - c₁) hker c₁ hc₁
    exact Set.disjoint_left.mp (hdisj hij) hc₂' hc₂
  · rw [← hunion, Set.image_iUnion]

/-- For a surjective homomorphism $\pi : M \to+ \Gamma$ and fundamental domain $D$ for $\ker(\pi)$,
$\pi^{-1}(F \oplus A) = (\pi^{-1}(F) \cap D) \oplus \pi^{-1}(A)$. -/
theorem preimage_directSum_eq {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ]
    (π : M →+ Γ) (hsurj : Surjective π) {D : Set M} (hD : IsFundamentalDomain D π.ker)
    {F A C : Set Γ} (hFAC : IsDirectSum F A C) :
    IsDirectSum (π ⁻¹' F ∩ D) (π ⁻¹' A) (π ⁻¹' C) := by
  rw [isDirectSum_iff] at hFAC ⊢
  have hDc := isDirectSum_iff.mp hD
  refine ⟨?_, ?_, ?_⟩
  · rintro d ⟨hdF, _⟩ x hxA
    change π (d + x) ∈ C
    rw [map_add]
    exact hFAC.1 (π d) hdF (π x) hxA
  · rintro d₁ ⟨hd₁F, hd₁D⟩ x₁ hx₁A d₂ ⟨hd₂F, hd₂D⟩ x₂ hx₂A heq
    have hπ : π d₁ + π x₁ = π d₂ + π x₂ := by
      rw [← map_add π, ← map_add π, heq]
    obtain ⟨hπd, _⟩ := hFAC.2.1 (π d₁) hd₁F (π x₁) hx₁A (π d₂) hd₂F (π x₂) hx₂A hπ
    have hker : d₁ - d₂ ∈ π.ker := by rw [AddMonoidHom.mem_ker, map_sub, hπd, sub_self]
    have hdd : d₁ + (0 : M) = d₂ + (d₁ - d₂) := by abel
    obtain ⟨rfl, _⟩ := hDc.2.1 d₁ hd₁D 0 π.ker.zero_mem d₂ hd₂D (d₁ - d₂) hker hdd
    exact ⟨rfl, add_left_cancel heq⟩
  · intro m hmC
    obtain ⟨f, hf, a, ha, hfa⟩ := hFAC.2.2 (π m) hmC
    obtain ⟨u, rfl⟩ := hsurj f
    obtain ⟨d, hdD, l, hl, hdl⟩ := hDc.2.2 u (Set.mem_univ u)
    have hπd : π d = π u := by
      have : π l = 0 := AddMonoidHom.mem_ker.mp hl
      calc π d = π d + π l := by rw [this, add_zero]
        _ = π (d + l) := (map_add π d l).symm
        _ = π u := by rw [hdl]
    have hdF : d ∈ π ⁻¹' F := by change π d ∈ F; rw [hπd]; exact hf
    refine ⟨d, ⟨hdF, hdD⟩, m - d, ?_, by abel⟩
    change π (m - d) ∈ A
    rw [map_sub, hπd, ← hfa]
    simpa using ha

end QuotientLemmas

end Papers.arxiv_2211_07140
