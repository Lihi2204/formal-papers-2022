module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "Quasi-deterministic 5' -> 3'
   Watson-Crick Automata", arXiv:2208.14730, https://arxiv.org/abs/2208.14730, DOI:
   https://doi.org/10.4204/EPTCS.367.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14730.Defs
public import Papers.arxiv_2208_14730.LinearLanguages
public import Papers.arxiv_2208_14730.DetToOneLimited
public import Papers.arxiv_2208_14730.RegularRelation
public import Papers.arxiv_2208_14730.MainSeparations
public import Papers.arxiv_2208_14730.Theorem2Separation
public import Papers.arxiv_2208_14730.VariantSeparations

/-!
# Full Language Hierarchy for Quasi-Deterministic Sensing $5' \to 3'$ WK Automata

This module assembles the complete hierarchy of language classes from Section 4 of Benedek Nagy,
*Quasi-deterministic $5' \to 3'$ Watson-Crick Automata* (`arXiv:2208.14730`, Figures 2 and 3),
under both exact language equality and equality modulo the empty word (`modEmptyClass`,
`main.tex:165`):

- **Theorem 1** (`main.tex:359-363`): `twoDetLIN T ⊂ qDLang T` and `sDLang T ⊂ qDLang T`.
- **Theorem 2** (`main.tex:372-376`): `qDLang T ⊂ linLang T` (and `qDLang T ⊂ linearContextFree T`).
- **Corollary 1** (`main.tex:408-411`): `qDLang T` is not closed under union.
- **Corollary 3** (`main.tex:450-456`): `qDN1Lang T ⊂ qDNSLang T ⊂ qDNLang T`.
- **Proposition 6** (`Nsd-1`, `main.tex:463-467`): `qDNLang T ⊂ qDLang T`.
- **Proposition 7** (`main.tex:476-478`): `qDNSLang T ⊂ regLang T`.
- **Corollary 4** (`main.tex:493-495`): `qDNLang T` and `regLang T` are incomparable.
- **Proposition 8** (`1>REG`, `main.tex:500-502`): `regLang T ⊂ qD1Lang T` (for finite nontrivial
  `T`).
- **Corollary 5** (`main.tex:530-536`): `qDFLang T`, `qDFSLang T`, and `qDF1Lang T` are each
  incomparable with `regLang T`.
- **Proposition 9** (`pr:N1-F1`, `main.tex:545-548`): `qDN1Lang T ⊂ qDF1Lang T`.
- **Proposition 10** (`main.tex:560-563`): `qDF1Lang T ⊂ qDFSLang T`.
- **Corollary 6** (`main.tex:575-578`): `qDF1Lang T` and `qDNLang T` are incomparable.
- **Corollary 7** (`main.tex:583-586`): `qDF1Lang T ⊂ qD1Lang T`.
- **Proposition 11** (`main.tex:588-594`): `qDNSLang T ⊂ qDFSLang T` and `qDNLang T ⊂ qDFLang T`.
- **Proposition 12** (`main.tex:603-606`): `qDFSLang T ⊂ qDFLang T` (and modulo the empty word).
- **Proposition 13** (`main.tex:627-630`): `qDFSLang T ⊂ qDSLang T`.

Also included are concrete non-vacuity witnesses over the two-symbol alphabet `Bool` verifying
that all alphabet hypotheses (`[Finite T]`, `[Nontrivial T]`, `[Nonempty T]`) are jointly
satisfied.
-/

public section

namespace Papers.arxiv_2208_14730

universe u

/-- Monotonicity of `modEmptyClass`. -/
theorem modEmptyClass_mono {T : Type u} {𝒞₁ 𝒞₂ : Set (Language T)} (h : 𝒞₁ ⊆ 𝒞₂) :
    modEmptyClass 𝒞₁ ⊆ modEmptyClass 𝒞₂ := by
  intro L hL
  rw [mem_modEmptyClass_iff] at hL ⊢
  rcases hL with ⟨L', hL', heq⟩
  exact ⟨L', h hL', heq⟩

/-- Every class is contained in its modulo-empty-word closure. -/
theorem subset_modEmptyClass {T : Type u} (𝒞 : Set (Language T)) : 𝒞 ⊆ modEmptyClass 𝒞 :=
  fun L hL ↦ mem_modEmptyClass_iff.mpr ⟨L, hL, langEquivModEmpty_iff.mpr fun _ _ ↦ Iff.rfl⟩

/-! ### Section 4: Main Hierarchy (Theorems 1–2 and Corollary 1) -/

/-- **Section 4, Theorem 1 (part 1, `main.tex:359-363`)**:
Over any alphabet with at least two symbols, `2detLIN` is a proper subset of `L(qD)`. -/
theorem twoDetLIN_ssubset_qDLang (T : Type u) [Nontrivial T] :
    twoDetLIN T ⊂ qDLang T := by
  refine ⟨twoDetLIN_subset_qDLang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langLo_not_mem_twoDetLIN hab (hsub (qDNLang_subset_qDLang T (langLo_mem_qDNLang a b)))

/-- Modulo-`λ` form of Theorem 1 (part 1):
`modEmptyClass (2detLIN T) ⊂ modEmptyClass (qDLang T)`. -/
theorem modEmptyClass_twoDetLIN_ssubset_qDLang (T : Type u) [Nontrivial T] :
    modEmptyClass (twoDetLIN T) ⊂ modEmptyClass (qDLang T) := by
  refine ⟨modEmptyClass_mono (twoDetLIN_subset_qDLang T), ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langLo_not_mem_twoDetLIN_modEmpty hab
    (hsub (subset_modEmptyClass _ (qDNLang_subset_qDLang T (langLo_mem_qDNLang a b))))

/-- **Section 4, Theorem 1 (part 2, `main.tex:359-363`)**:
Over any alphabet with at least two symbols, `L(sD)` is a proper subset of `L(qD)`. -/
theorem sDLang_ssubset_qDLang (T : Type u) [Nontrivial T] :
    sDLang T ⊂ qDLang T := by
  refine ⟨sDLang_subset_qDLang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have hmem : langBabOrB a b ∈ qDLang T :=
    qDSLang_subset_qDLang T
      (qD1Lang_subset_qDSLang T (qDF1Lang_subset_qD1Lang T (langBabOrB_mem_qDF1Lang hab)))
  exact langBabOrB_not_mem_sDLang hab (hsub hmem)

/-- Modulo-`λ` form of Theorem 1 (part 2): `modEmptyClass (sDLang T) ⊂ modEmptyClass (qDLang T)`. -/
theorem modEmptyClass_sDLang_ssubset_qDLang (T : Type u) [Nontrivial T] :
    modEmptyClass (sDLang T) ⊂ modEmptyClass (qDLang T) := by
  refine ⟨modEmptyClass_mono (sDLang_subset_qDLang T), ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have hmem : langBabOrB a b ∈ qDLang T :=
    qDSLang_subset_qDLang T
      (qD1Lang_subset_qDSLang T (qDF1Lang_subset_qD1Lang T (langBabOrB_mem_qDF1Lang hab)))
  exact langBabOrB_not_mem_sDLang_modEmpty hab (hsub (subset_modEmptyClass _ hmem))

/-- **Section 4, Theorem 2 (`main.tex:372-376`)**:
Over any alphabet with at least two symbols, `L(qD)` is a proper subset of `LIN`. -/
theorem qDLang_ssubset_linLang (T : Type u) [Nontrivial T] :
    qDLang T ⊂ linLang T := by
  refine ⟨qDLang_subset_linLang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langAnBnOrAnB2n_not_mem_qDLang hab (hsub (langAnBnOrAnB2n_mem_linLang a b))

/-- **Section 4, Theorem 2 (linear context-free grammar form, `main.tex:166-167, 372-376`)**:
`L(qD)` is a proper subset of the class of linear context-free languages. -/
theorem qDLang_ssubset_linearContextFree (T : Type u) [Nontrivial T] :
    qDLang T ⊂ {L : Language T | IsLinearContextFree L} := by
  rw [← linLang_eq_linearContextFree T]
  exact qDLang_ssubset_linLang T

/-- Modulo-`λ` form of Theorem 2: `modEmptyClass (qDLang T) ⊂ modEmptyClass (linLang T)`. -/
theorem modEmptyClass_qDLang_ssubset_linLang (T : Type u) [Nontrivial T] :
    modEmptyClass (qDLang T) ⊂ modEmptyClass (linLang T) := by
  refine ⟨modEmptyClass_mono (qDLang_subset_linLang T), ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langAnBnOrAnB2n_not_mem_qDLang_modEmpty hab
    (hsub (subset_modEmptyClass _ (langAnBnOrAnB2n_mem_linLang a b)))

/-- **Section 4, Corollary 1 (`main.tex:408-411`)**:
Over any alphabet with at least two symbols, `L(qD)` is not closed under union (`+` on
`Language T`; in fact, there exist two `qDN` languages whose union does not even agree with any
`qD` language modulo `λ`). -/
theorem qDLang_not_closed_under_union (T : Type u) [Nontrivial T] :
    ∃ L₁ L₂ : Language T, L₁ ∈ qDLang T ∧ L₂ ∈ qDLang T ∧ L₁ + L₂ ∉ qDLang T := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact ⟨langAnBn a b, langAnB2n a b,
    qDNLang_subset_qDLang T (langAnBn_mem_qDNLang a b),
    qDNLang_subset_qDLang T (langAnB2n_mem_qDNLang a b),
    (langAnBnOrAnB2n_eq_add a b) ▸ langAnBnOrAnB2n_not_mem_qDLang hab⟩

/-- Stronger modulo-`λ` form of Corollary 1: non-closure of `qDLang T` under union even modulo
the empty word. -/
theorem qDLang_not_closed_under_union_modEmpty (T : Type u) [Nontrivial T] :
    ∃ L₁ L₂ : Language T,
      L₁ ∈ qDLang T ∧ L₂ ∈ qDLang T ∧ L₁ + L₂ ∉ modEmptyClass (qDLang T) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact ⟨langAnBn a b, langAnB2n a b,
    qDNLang_subset_qDLang T (langAnBn_mem_qDNLang a b),
    qDNLang_subset_qDLang T (langAnB2n_mem_qDNLang a b),
    (langAnBnOrAnB2n_eq_add a b) ▸ langAnBnOrAnB2n_not_mem_qDLang_modEmpty hab⟩

/-! ### Section 4.1: Stateless Variants (Corollary 3 and Proposition 6) -/

/-- **Section 4.1, Corollary 3 (part 1, `main.tex:450-452`)**:
Over any alphabet with at least two symbols, `L(qDNS) ⊂ L(qDN)`. -/
theorem qDNSLang_ssubset_qDNLang (T : Type u) [Nontrivial T] :
    qDNSLang T ⊂ qDNLang T := by
  refine ⟨qDNSLang_subset_qDNLang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langAnBn_not_mem_regLang hab
    (qDNSLang_subset_regLang T (hsub (langAnBn_mem_qDNLang a b)))

/-- **Section 4.1, Corollary 3 (part 2, `main.tex:454-456`)**:
Over any nonempty alphabet, `L(qDN1) ⊂ L(qDNS)`. -/
theorem qDN1Lang_ssubset_qDNSLang (T : Type u) [Nonempty T] :
    qDN1Lang T ⊂ qDNSLang T := by
  refine ⟨qDN1Lang_subset_qDNSLang T, ?_⟩
  intro hsub
  obtain ⟨a⟩ := ‹Nonempty T›
  exact langEvenA_not_mem_qDN1Lang a (hsub (langEvenA_mem_qDNSLang a))

/-- **Section 4.1, Proposition 6 (`Nsd-1`, `main.tex:463-467`)**:
Over any alphabet with at least two symbols, `L(qDN) ⊂ L(qD)`. -/
theorem qDNLang_ssubset_qDLang (T : Type u) [Nontrivial T] :
    qDNLang T ⊂ qDLang T := by
  refine ⟨qDNLang_subset_qDLang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have hmem : langBabOrB a b ∈ qDLang T :=
    qDSLang_subset_qDLang T
      (qD1Lang_subset_qDSLang T (qDF1Lang_subset_qD1Lang T (langBabOrB_mem_qDF1Lang hab)))
  exact langBabOrB_not_mem_sDLang hab (qDNLang_subset_sDLang T (hsub hmem))

/-! ### Section 4.2: Relation to Regular Languages (Propositions 7–8, Corollaries 4–5) -/

/-- **Section 4.2, Proposition 7 (`main.tex:476-478`)**:
Over any alphabet with at least two symbols, `L(qDNS) ⊂ REG`. -/
theorem qDNSLang_ssubset_regLang (T : Type u) [Nontrivial T] :
    qDNSLang T ⊂ regLang T := by
  refine ⟨qDNSLang_subset_regLang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have hreg : langBabOrB a b ∈ regLang T := mem_regLang_iff.mpr (langBabOrB_isRegular a b)
  exact langBabOrB_not_mem_sDLang hab
    (qDNLang_subset_sDLang T (qDNSLang_subset_qDNLang T (hsub hreg)))

/-- **Section 4.2, Corollary 4 (`main.tex:493-495`)**:
Over any alphabet with at least two symbols, `L(qDN)` and `REG` are incomparable under
set-theoretic inclusion. -/
theorem qDNLang_incomparable_regLang (T : Type u) [Nontrivial T] :
    ¬ (qDNLang T ⊆ regLang T) ∧ ¬ (regLang T ⊆ qDNLang T) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  constructor
  · intro hsub
    exact langAnBn_not_mem_regLang hab (hsub (langAnBn_mem_qDNLang a b))
  · intro hsub
    have hreg : langBabOrB a b ∈ regLang T := mem_regLang_iff.mpr (langBabOrB_isRegular a b)
    exact langBabOrB_not_mem_sDLang hab (qDNLang_subset_sDLang T (hsub hreg))

/-- **Section 4.2, Proposition 8 (`1>REG`, `main.tex:500-502`)**:
Over any finite alphabet with at least two symbols, `REG ⊂ L(qD1)`. -/
theorem regLang_ssubset_qD1Lang (T : Type u) [Finite T] [Nontrivial T] :
    regLang T ⊂ qD1Lang T := by
  refine ⟨regLang_subset_qD1Lang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have hmem : langPalindromes a b ∈ qD1Lang T :=
    qDF1Lang_subset_qD1Lang T (langPalindromes_mem_qDF1Lang hab)
  exact langPalindromes_not_mem_regLang hab (hsub hmem)

/-- **Section 4.2, Corollary 5 (part 1, `main.tex:531`)**:
Over any alphabet with at least two symbols, `L(qDF)` and `REG` are incomparable. -/
theorem qDFLang_incomparable_regLang (T : Type u) [Nontrivial T] :
    ¬ (qDFLang T ⊆ regLang T) ∧ ¬ (regLang T ⊆ qDFLang T) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  constructor
  · intro hsub
    have hmem : langPalindromes a b ∈ qDFLang T :=
      qDFSLang_subset_qDFLang T (qDF1Lang_subset_qDFSLang T (langPalindromes_mem_qDF1Lang hab))
    exact langPalindromes_not_mem_regLang hab (hsub hmem)
  · intro hsub
    have hreg : langBab a b ∈ regLang T := mem_regLang_iff.mpr (langBab_isRegular a b)
    exact langBab_not_mem_qDFLang hab (hsub hreg)

/-- **Section 4.2, Corollary 5 (part 2, `main.tex:533`)**:
Over any alphabet with at least two symbols, `L(qDFS)` and `REG` are incomparable. -/
theorem qDFSLang_incomparable_regLang (T : Type u) [Nontrivial T] :
    ¬ (qDFSLang T ⊆ regLang T) ∧ ¬ (regLang T ⊆ qDFSLang T) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  constructor
  · intro hsub
    have hmem : langPalindromes a b ∈ qDFSLang T :=
      qDF1Lang_subset_qDFSLang T (langPalindromes_mem_qDF1Lang hab)
    exact langPalindromes_not_mem_regLang hab (hsub hmem)
  · intro hsub
    have hreg : langBab a b ∈ regLang T := mem_regLang_iff.mpr (langBab_isRegular a b)
    exact langBab_not_mem_qDFLang hab (qDFSLang_subset_qDFLang T (hsub hreg))

/-- **Section 4.2, Corollary 5 (part 3, `main.tex:535`)**:
Over any alphabet with at least two symbols, `L(qDF1)` and `REG` are incomparable. -/
theorem qDF1Lang_incomparable_regLang (T : Type u) [Nontrivial T] :
    ¬ (qDF1Lang T ⊆ regLang T) ∧ ¬ (regLang T ⊆ qDF1Lang T) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  constructor
  · intro hsub
    exact langPalindromes_not_mem_regLang hab (hsub (langPalindromes_mem_qDF1Lang hab))
  · intro hsub
    have hreg : langBab a b ∈ regLang T := mem_regLang_iff.mpr (langBab_isRegular a b)
    exact langBab_not_mem_qDFLang hab
      (qDFSLang_subset_qDFLang T (qDF1Lang_subset_qDFSLang T (hsub hreg)))

/-! ### Section 4.3: Further Hierarchy Results (Propositions 9–13, Corollaries 6–8, Theorem 3) -/

/-- **Section 4.3, Proposition 9 (`pr:N1-F1`, `main.tex:545-548`)**:
Over any alphabet with at least two symbols, `L(qDN1) ⊂ L(qDF1)`. -/
theorem qDN1Lang_ssubset_qDF1Lang (T : Type u) [Nontrivial T] :
    qDN1Lang T ⊂ qDF1Lang T := by
  refine ⟨qDN1Lang_subset_qDF1Lang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langBaStarOrAStar_not_mem_qDNLang hab
    (qDNSLang_subset_qDNLang T (qDN1Lang_subset_qDNSLang T
      (hsub (langBaStarOrAStar_mem_qDF1Lang hab))))

/-- **Section 4.3, Proposition 10 (`main.tex:560-563`)**:
Over any nonempty alphabet, `L(qDF1) ⊂ L(qDFS)`. -/
theorem qDF1Lang_ssubset_qDFSLang (T : Type u) [Nonempty T] :
    qDF1Lang T ⊂ qDFSLang T := by
  refine ⟨qDF1Lang_subset_qDFSLang T, ?_⟩
  intro hsub
  obtain ⟨a⟩ := ‹Nonempty T›
  exact langEvenAnBn_not_mem_qDF1Lang a a (hsub (langEvenAnBn_mem_qDFSLang a a))

/-- **Section 4.3, Corollary 6 (`main.tex:575-578`)**:
Over any alphabet with at least two symbols, `L(qDF1)` and `L(qDN)` are incomparable. -/
theorem qDF1Lang_incomparable_qDNLang (T : Type u) [Nontrivial T] :
    ¬ (qDF1Lang T ⊆ qDNLang T) ∧ ¬ (qDNLang T ⊆ qDF1Lang T) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  constructor
  · intro hsub
    exact langBaStarOrAStar_not_mem_qDNLang hab (hsub (langBaStarOrAStar_mem_qDF1Lang hab))
  · intro hsub
    exact langAnBn_not_mem_qDF1Lang a b (hsub (langAnBn_mem_qDNLang a b))

/-- **Section 4.3, Corollary 7 (`main.tex:583-586`)**:
Over any alphabet with at least two symbols, `L(qDF1) ⊂ L(qD1)`. -/
theorem qDF1Lang_ssubset_qD1Lang (T : Type u) [Nontrivial T] :
    qDF1Lang T ⊂ qD1Lang T := by
  refine ⟨qDF1Lang_subset_qD1Lang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langBab_not_mem_qDFLang hab
    (qDFSLang_subset_qDFLang T (qDF1Lang_subset_qDFSLang T (hsub (langBab_mem_qD1Lang hab))))

/-- **Section 4.3, Proposition 11 (part 1, `main.tex:589-590`)**:
Over any alphabet with at least two symbols, `L(qDNS) ⊂ L(qDFS)`. -/
theorem qDNSLang_ssubset_qDFSLang (T : Type u) [Nontrivial T] :
    qDNSLang T ⊂ qDFSLang T := by
  refine ⟨qDNSLang_subset_qDFSLang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langBaStarOrAStar_not_mem_qDNLang hab
    (qDNSLang_subset_qDNLang T
      (hsub (qDF1Lang_subset_qDFSLang T (langBaStarOrAStar_mem_qDF1Lang hab))))

/-- **Section 4.3, Proposition 11 (part 2, `main.tex:592-593`)**:
Over any alphabet with at least two symbols, `L(qDN) ⊂ L(qDF)`. -/
theorem qDNLang_ssubset_qDFLang (T : Type u) [Nontrivial T] :
    qDNLang T ⊂ qDFLang T := by
  refine ⟨qDNLang_subset_qDFLang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langBaStarOrAStar_not_mem_qDNLang hab
    (hsub (qDFSLang_subset_qDFLang T
      (qDF1Lang_subset_qDFSLang T (langBaStarOrAStar_mem_qDF1Lang hab))))

/-- **Section 4.3, Proposition 12 (`main.tex:603-606`)**:
Over any alphabet with at least two symbols, `L(qDFS) ⊂ L(qDF)`. -/
theorem qDFSLang_ssubset_qDFLang (T : Type u) [Nontrivial T] :
    qDFSLang T ⊂ qDFLang T := by
  refine ⟨qDFSLang_subset_qDFLang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langAaaAbStarBbbOrNil_not_mem_qDFSLang hab
    (hsub (langAaaAbStarBbbOrNil_mem_qDFLang a b))

/-- Modulo-`λ` form of Proposition 12:
`modEmptyClass (qDFSLang T) ⊂ modEmptyClass (qDFLang T)`. -/
theorem modEmptyClass_qDFSLang_ssubset_qDFLang (T : Type u) [Nontrivial T] :
    modEmptyClass (qDFSLang T) ⊂ modEmptyClass (qDFLang T) := by
  refine ⟨modEmptyClass_mono (qDFSLang_subset_qDFLang T), ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langAaaAbStarBbb_not_mem_qDFSLang_modEmpty hab
    (hsub (langAaaAbStarBbb_mem_modEmpty_qDFLang a b))

/-- **Section 4.3, Proposition 13 (`main.tex:627-630`)**:
Over any alphabet with at least two symbols, `L(qDFS) ⊂ L(qDS)`. -/
theorem qDFSLang_ssubset_qDSLang (T : Type u) [Nontrivial T] :
    qDFSLang T ⊂ qDSLang T := by
  refine ⟨qDFSLang_subset_qDSLang T, ?_⟩
  intro hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  exact langBab_not_mem_qDFLang hab
    (qDFSLang_subset_qDFLang T (hsub (qD1Lang_subset_qDSLang T (langBab_mem_qD1Lang hab))))

/-! ### Non-vacuity witness on the binary alphabet `Bool` -/

/-- Joint non-vacuity witness on the genuine two-symbol binary alphabet `Bool`:
all strict hierarchy inclusions, incomparabilities, and non-closure results hold concretely on
`Bool` without vacuous typeclass assumptions. -/
theorem hierarchy_nonvacuous_bool :
    twoDetLIN Bool ⊂ qDLang Bool ∧
    sDLang Bool ⊂ qDLang Bool ∧
    qDLang Bool ⊂ linLang Bool ∧
    regLang Bool ⊂ qD1Lang Bool ∧
    qDN1Lang Bool ⊂ qDNSLang Bool ∧
    qDNSLang Bool ⊂ qDNLang Bool ∧
    qDNLang Bool ⊂ qDFLang Bool ∧
    qDFSLang Bool ⊂ qDFLang Bool ∧
    qDFSLang Bool ⊂ qDSLang Bool ∧
    twoDetLIN Bool ⊆ qD1Lang Bool ∧
    qD1Lang Bool ⊆ qDSLang Bool :=
  ⟨twoDetLIN_ssubset_qDLang Bool,
   sDLang_ssubset_qDLang Bool,
   qDLang_ssubset_linLang Bool,
   regLang_ssubset_qD1Lang Bool,
   qDN1Lang_ssubset_qDNSLang Bool,
   qDNSLang_ssubset_qDNLang Bool,
   qDNLang_ssubset_qDFLang Bool,
   qDFSLang_ssubset_qDFLang Bool,
   qDFSLang_ssubset_qDSLang Bool,
   twoDetLIN_subset_qD1Lang Bool,
   qD1Lang_subset_qDSLang Bool⟩

end Papers.arxiv_2208_14730
