module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Manuilov,
"Inverse semigroups of metrics on doubles related to certain subsets",
arXiv:2212.01863 (v1), https://arxiv.org/abs/2212.01863. Original paper
copyright (c) 2022 V. Manuilov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_01863.IdempotentSubsemigroup

/-!
# Finite Symmetric Inverse Semigroup Examples for $S_\Phi$

This module formalizes the two finite examples of the inverse subsemigroup $S_\Phi$ from Section 2
of `arXiv:2212.01863v1`, on $\mathrm{PB}(\mathrm{Fin}(2n))$ and $\mathrm{PB}(\mathrm{Fin}\,n)$:

- `Papers.arxiv_2212_01863.example23Phi`,
  `Papers.arxiv_2212_01863.isIdempotentFamily_example23Phi`,
  `Papers.arxiv_2212_01863.mem_idempotentSubsemigroup_example23Phi_iff`,
  `Papers.arxiv_2212_01863.mem_idempotentSubsemigroup_example23Phi_of_dom_ran`,
  `Papers.arxiv_2212_01863.surjective_alphaHom_example23Phi`,
  `Papers.arxiv_2212_01863.example23OneMulEquiv`,
  `Papers.arxiv_2212_01863.one_mem_example23_and_dom_ne`,
  `Papers.arxiv_2212_01863.exists_nonidentity_perm_example23Phi_two`,
  `Papers.arxiv_2212_01863.not_nonempty_mulEquiv_example23Phi_two`:
  the two-block family $\Phi = \{\mathrm{id}_{Y_1}, \mathrm{id}_{Y_2}\}$ in
  $\mathrm{PB}(\mathrm{Fin}(2n))$, including its sharp membership characterization, surjectivity of
  $\alpha : S_\Phi \to \mathrm{PB}(\Phi)$, the $n = 1$ isomorphism
  $S_\Phi \simeq^* \mathrm{PB}(\mathrm{Fin}\,2)$, and the $n = 2$ non-isomorphism counterexample
  ($17 \ne 7$ / non-abelian units).
- `Papers.arxiv_2212_01863.example24Phi`,
  `Papers.arxiv_2212_01863.isIdempotentFamily_example24Phi`,
  `Papers.arxiv_2212_01863.mem_idempotentSubsemigroup_example24Phi_iff`,
  `Papers.arxiv_2212_01863.example24MulEquiv`:
  the single-block family $\Phi = \{\mathrm{id}_Y\}$ in $\mathrm{PB}(\mathrm{Fin}\,n)$
  ($0 < k \le n$) and the semigroup isomorphism
  $S_\Phi \simeq^* (\{0\} \cup \Sigma_k) \times \mathrm{PB}(\mathrm{Fin}(n - k))$.

## Source correspondence

- `arXiv:2212.01863v1` (`main.tex`), Section `\label{semigroup}`:
  - Lines 216–219: `example23Y1`, `example23Y2`, `example23Id1`, `example23Id2`, `example23Phi`,
    `isIdempotentFamily_example23Phi`, `mem_idempotentSubsemigroup_example23Phi_iff`,
    `mem_idempotentSubsemigroup_example23Phi_of_dom_ran`, `surjective_alphaHom_example23Phi`,
    `example23OneMulEquiv`, `one_mem_example23_and_dom_ne`,
    `exists_nonidentity_perm_example23Phi_two`, `not_nonempty_mulEquiv_example23Phi_two`.
  - Lines 221–224: `example24Y`, `example24Id`, `example24Phi`,
    `isIdempotentFamily_example24Phi`, `mem_idempotentSubsemigroup_example24Phi_iff`,
    `example24MulEquiv`.

## Formalization Notes

- Statement discrepancy in the two-block example on $\mathrm{PB}(X_{2n})$ (`arXiv:2212.01863v1`,
  Section 2, lines 216–219): for $Y_1 = \{1, \dots, n\}$ and $Y_2 = \{n + 1, \dots, 2n\}$, the
  implication "$s \in S_\Phi$ if $A$ and $B$ coincide with either $Y_1$ or $Y_2$" holds, and
  $\alpha : S_\Phi \to \mathrm{PB}(\Phi) \cong \mathrm{PB}(\{1, 2\})$ is surjective for all
  $n \ge 1$, with $S_\Phi \cong \mathrm{PB}(\{1, 2\})$ for $n = 1$ (`example23OneMulEquiv`).
  However, $S_\Phi$ also contains $0$ ($A = B = \emptyset$) and all total permutations preserving
  $\{Y_1, Y_2\}$ setwise (such as $1$), and for $n \ge 2$ each block admits $n!$ internal
  permutations, so $S_\Phi \not\cong \mathrm{PB}(\{1, 2\})$ at $n = 2$
  (`not_nonempty_mulEquiv_example23Phi_two`).
-/

@[expose] public section

open Papers.arxiv_2212_01863

/-! ### 1. Two-Block Example in $\mathrm{PB}(\mathrm{Fin}(2n))$ -/

/-- First half-block $Y_1 = \{i \in \mathrm{Fin}(2n) \mid i < n\}$. -/
def Papers.arxiv_2212_01863.example23Y1 (n : ℕ) : Set (Fin (2 * n)) :=
  {i | i.1 < n}

/-- Second half-block $Y_2 = \{i \in \mathrm{Fin}(2n) \mid n \le i\}$. -/
def Papers.arxiv_2212_01863.example23Y2 (n : ℕ) : Set (Fin (2 * n)) :=
  {i | n ≤ i.1}

/-- Partial identity $e = \mathrm{id}_{Y_1} \in \mathrm{PB}(\mathrm{Fin}(2n))$. -/
noncomputable def Papers.arxiv_2212_01863.example23Id1
    (n : ℕ) : PartialBijection (Fin (2 * n)) :=
  PartialBijection.partialId (example23Y1 n)

/-- Partial identity $f = \mathrm{id}_{Y_2} \in \mathrm{PB}(\mathrm{Fin}(2n))$. -/
noncomputable def Papers.arxiv_2212_01863.example23Id2
    (n : ℕ) : PartialBijection (Fin (2 * n)) :=
  PartialBijection.partialId (example23Y2 n)

/-- The two-element idempotent family $\Phi = \{e, f\} \subseteq \mathrm{PB}(\mathrm{Fin}(2n))$. -/
noncomputable def Papers.arxiv_2212_01863.example23Phi
    (n : ℕ) : Set (PartialBijection (Fin (2 * n))) :=
  {example23Id1 n, example23Id2 n}

/-- Auxiliary involution swapping `[0, n)` and `[n, 2n)` in `Fin (2 * n)`. -/
def Papers.arxiv_2212_01863.blockSwapAux (n : ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  if h : i.1 < n then ⟨i.1 + n, by omega⟩
  else ⟨i.1 - n, Nat.lt_of_le_of_lt (Nat.sub_le i.1 n) i.2⟩

/-- `blockSwapAux n` is an involution on `Fin (2 * n)`. -/
theorem Papers.arxiv_2212_01863.blockSwapAux_involutive (n : ℕ) :
    Function.Involutive (blockSwapAux n) := by
  intro i
  dsimp only [blockSwapAux]
  split_ifs with h1 h2 h2
  · exfalso; dsimp at h2; omega
  · ext; dsimp; omega
  · ext; dsimp; have hi := i.2; omega
  · exfalso; dsimp at h2; have hi := i.2; omega

/-- Involutive block-swap permutation on $\mathrm{Fin}(2n)$ exchanging $Y_1$ and $Y_2$. -/
def Papers.arxiv_2212_01863.example23BlockSwap (n : ℕ) : Equiv.Perm (Fin (2 * n)) where
  toFun := blockSwapAux n
  invFun := blockSwapAux n
  left_inv := blockSwapAux_involutive n
  right_inv := blockSwapAux_involutive n

private lemma example23BlockSwap_apply_lt {n : ℕ} {i : Fin (2 * n)} (hi : i.1 < n) :
    (example23BlockSwap n i).1 = i.1 + n := by
  change (blockSwapAux n i).1 = i.1 + n
  dsimp only [blockSwapAux]
  split_ifs
  rfl

private lemma example23BlockSwap_apply_ge {n : ℕ} {i : Fin (2 * n)} (hi : n ≤ i.1) :
    (example23BlockSwap n i).1 = i.1 - n := by
  change (blockSwapAux n i).1 = i.1 - n
  dsimp only [blockSwapAux]
  split_ifs with h
  · exfalso; omega
  · rfl

private lemma disjoint_example23Y1_Y2 (n : ℕ) :
    Disjoint (example23Y1 n) (example23Y2 n) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by dsimp [example23Y1, example23Y2] at h1 h2; omega

private lemma union_example23Y1_Y2 (n : ℕ) :
    example23Y1 n ∪ example23Y2 n = Set.univ :=
  Set.ext fun i ↦ by
    simp only [Set.mem_union, example23Y1, example23Y2, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    omega

private lemma nonempty_example23Y1 {n : ℕ} (hn : 1 ≤ n) : (example23Y1 n).Nonempty :=
  ⟨⟨0, by omega⟩, by dsimp [example23Y1]; omega⟩

private lemma nonempty_example23Y2 {n : ℕ} (hn : 1 ≤ n) : (example23Y2 n).Nonempty :=
  ⟨⟨n, by omega⟩, by dsimp [example23Y2]; omega⟩

private lemma example23Id1_ne_zero {n : ℕ} (hn : 1 ≤ n) : example23Id1 n ≠ 0 := by
  rw [example23Id1, Ne, PartialBijection.partialId_eq_zero_iff]
  exact (nonempty_example23Y1 hn).ne_empty

private lemma example23Id2_ne_zero {n : ℕ} (hn : 1 ≤ n) : example23Id2 n ≠ 0 := by
  rw [example23Id2, Ne, PartialBijection.partialId_eq_zero_iff]
  exact (nonempty_example23Y2 hn).ne_empty

private lemma example23Id1_ne_id2 {n : ℕ} (hn : 1 ≤ n) :
    example23Id1 n ≠ example23Id2 n := by
  intro h
  have hY : example23Y1 n = example23Y2 n := PartialBijection.partialId_inj.mp h
  obtain ⟨x, hx1⟩ := nonempty_example23Y1 hn
  exact Set.disjoint_left.mp (disjoint_example23Y1_Y2 n) hx1 (hY ▸ hx1)

private lemma image_blockSwap_Y1 (n : ℕ) :
    (⟨(example23BlockSwap n).toPEquiv⟩ : PartialBijection (Fin (2 * n))).image (example23Y1 n) =
      example23Y2 n := by
  ext j
  simp only [PartialBijection.mem_image_iff, Option.mem_def, Equiv.toPEquiv_apply,
    Option.some.injEq, example23Y1, example23Y2, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [example23BlockSwap_apply_lt hi]
    omega
  · intro hj
    refine ⟨⟨j.1 - n, by have hj2 := j.2; omega⟩, by dsimp; have hj2 := j.2; omega, ?_⟩
    ext
    rw [example23BlockSwap_apply_lt (by dsimp; have hj2 := j.2; omega)]
    dsimp; omega

private lemma image_blockSwap_Y2 (n : ℕ) :
    (⟨(example23BlockSwap n).toPEquiv⟩ : PartialBijection (Fin (2 * n))).image (example23Y2 n) =
      example23Y1 n := by
  ext j
  simp only [PartialBijection.mem_image_iff, Option.mem_def, Equiv.toPEquiv_apply,
    Option.some.injEq, example23Y1, example23Y2, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [example23BlockSwap_apply_ge hi]
    have hi2 := i.2
    omega
  · intro hj
    refine ⟨⟨j.1 + n, by omega⟩, by dsimp; omega, ?_⟩
    ext
    rw [example23BlockSwap_apply_ge (by dsimp; omega)]
    dsimp; omega

/-- For $1 \le n$, $\Phi = \{e, f\}$ is an idempotent family in $\mathrm{PB}(\mathrm{Fin}(2n))$. -/
theorem Papers.arxiv_2212_01863.isIdempotentFamily_example23Phi {n : ℕ} (hn : 1 ≤ n) :
    IsIdempotentFamily (example23Phi n) := by
  have he_idem : example23Id1 n ∈ InverseSemigroup.idempotents (PartialBijection (Fin (2 * n))) :=
    PartialBijection.partialId_mem_idempotents _
  have hf_idem : example23Id2 n ∈ InverseSemigroup.idempotents (PartialBijection (Fin (2 * n))) :=
    PartialBijection.partialId_mem_idempotents _
  have hef : AreEquivalentIdempotents (example23Id1 n) (example23Id2 n) := by
    let b : PartialBijection (Fin (2 * n)) := ⟨(example23BlockSwap n).toPEquiv⟩
    have hb_dom : b.dom = Set.univ :=
      Set.ext fun x ↦ by simp [b, Option.mem_def]
    refine ⟨b * example23Id2 n, ?_, ?_⟩
    · rw [PartialBijection.mul_star_self_eq_partialId_ran, example23Id2,
        PartialBijection.ran_mul_partialId, image_blockSwap_Y2, example23Id1]
    · rw [PartialBijection.star_mul_self_eq_partialId_dom, example23Id2,
        PartialBijection.dom_mul_partialId, hb_dom, Set.univ_inter]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ (rfl | rfl)
    exacts [he_idem, hf_idem]
  · rintro _ (rfl | rfl)
    exacts [example23Id1_ne_zero hn, example23Id2_ne_zero hn]
  · rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [AreEquivalentIdempotents.refl_of_mem_idempotents he_idem, hef,
      hef.symm, AreEquivalentIdempotents.refl_of_mem_idempotents hf_idem]

private lemma mem_rightIdealizer_example23Phi_iff {n : ℕ} {s : PartialBijection (Fin (2 * n))} :
    s ∈ rightIdealizer (example23Phi n) ↔
      (Disjoint (example23Y1 n) s.dom ∨
        (example23Y1 n ⊆ s.dom ∧
          (s.image (example23Y1 n) = example23Y1 n ∨
            s.image (example23Y1 n) = example23Y2 n))) ∧
      (Disjoint (example23Y2 n) s.dom ∨
        (example23Y2 n ⊆ s.dom ∧
          (s.image (example23Y2 n) = example23Y1 n ∨
            s.image (example23Y2 n) = example23Y2 n))) := by
  have hsingle : ∀ U : Set (Fin (2 * n)),
      (PartialBijection.partialId U * star s * s = 0 ∨
        (PartialBijection.partialId U * star s * s = PartialBijection.partialId U ∧
          ∃ f ∈ example23Phi n, s * PartialBijection.partialId U = f * s ∧ f * s * star s = f)) ↔
      (Disjoint U s.dom ∨
        (U ⊆ s.dom ∧ (s.image U = example23Y1 n ∨ s.image U = example23Y2 n))) := by
    intro U
    rw [PartialBijection.partialId_mul_star_mul_self_eq_zero_iff,
      PartialBijection.partialId_mul_star_mul_self_eq_self_iff]
    refine or_congr Iff.rfl (and_congr_right fun _ ↦ ?_)
    constructor
    · rintro ⟨_, (rfl | rfl), hmul, hfs⟩
      · rw [example23Id1, PartialBijection.partialId_mul_self_mul_star_eq_self_iff] at hfs
        exact Or.inl ((PartialBijection.mul_partialId_eq_partialId_mul_iff hfs).mp hmul)
      · rw [example23Id2, PartialBijection.partialId_mul_self_mul_star_eq_self_iff] at hfs
        exact Or.inr ((PartialBijection.mul_partialId_eq_partialId_mul_iff hfs).mp hmul)
    · rintro (hImg | hImg)
      · have hV : example23Y1 n ⊆ s.ran := hImg ▸ PartialBijection.image_subset_ran s U
        exact ⟨example23Id1 n, Or.inl rfl,
          (PartialBijection.mul_partialId_eq_partialId_mul_iff hV).mpr hImg,
          PartialBijection.partialId_mul_self_mul_star_eq_self_iff.mpr hV⟩
      · have hV : example23Y2 n ⊆ s.ran := hImg ▸ PartialBijection.image_subset_ran s U
        exact ⟨example23Id2 n, Or.inr rfl,
          (PartialBijection.mul_partialId_eq_partialId_mul_iff hV).mpr hImg,
          PartialBijection.partialId_mul_self_mul_star_eq_self_iff.mpr hV⟩
  simp only [mem_rightIdealizer_iff, example23Phi, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  exact and_congr (hsingle (example23Y1 n)) (hsingle (example23Y2 n))

private lemma eq_of_subset_and_disjoint_compl {X : Type*} {U V D : Set X}
    (hUV : U ∪ V = Set.univ) (hU : U ⊆ D) (hV : Disjoint V D) : D = U := by
  refine Set.ext fun x ↦ ⟨fun hxD ↦ ?_, fun hxU ↦ hU hxU⟩
  have hmem : x ∈ U ∪ V := hUV.symm ▸ Set.mem_univ x
  exact hmem.resolve_right fun hxV ↦ Set.disjoint_left.mp hV hxV hxD

/-- Sharp characterization of membership in $S_\Phi$ for $\Phi = \{\mathrm{id}_{Y_1},
\mathrm{id}_{Y_2}\} \subseteq \mathrm{PB}(\mathrm{Fin}(2n))$ ($1 \le n$): $s \in S_\Phi$ if and
only if either $s = 0$, or $\mathrm{dom}(s), \mathrm{ran}(s) \in \{Y_1, Y_2\}$, or $s$ is a total
permutation of $\mathrm{Fin}(2n)$ preserving $\{Y_1, Y_2\}$ setwise. -/
theorem Papers.arxiv_2212_01863.mem_idempotentSubsemigroup_example23Phi_iff
    {n : ℕ} (hn : 1 ≤ n) {s : PartialBijection (Fin (2 * n))} :
    s ∈ idempotentSubsemigroup (example23Phi n) (isIdempotentFamily_example23Phi hn) ↔
      s = 0 ∨
        ((s.dom = example23Y1 n ∨ s.dom = example23Y2 n) ∧
          (s.ran = example23Y1 n ∨ s.ran = example23Y2 n)) ∨
        (s.dom = Set.univ ∧ s.ran = Set.univ ∧
          ((s.image (example23Y1 n) = example23Y1 n ∧
              s.image (example23Y2 n) = example23Y2 n) ∨
            (s.image (example23Y1 n) = example23Y2 n ∧
              s.image (example23Y2 n) = example23Y1 n))) := by
  rw [mem_idempotentSubsemigroup_iff]
  constructor
  · rintro ⟨hs, _⟩
    rcases mem_rightIdealizer_example23Phi_iff.mp hs with
      ⟨h1_disj | ⟨h1_sub, h1_img⟩, h2_disj | ⟨h2_sub, h2_img⟩⟩
    · refine Or.inl (PartialBijection.eq_zero_iff_dom_eq_empty.mpr ?_)
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have huniv : x ∈ example23Y1 n ∪ example23Y2 n :=
        (union_example23Y1_Y2 n).symm ▸ Set.mem_univ x
      exact huniv.elim (fun h1 ↦ Set.disjoint_left.mp h1_disj h1 hx)
        (fun h2 ↦ Set.disjoint_left.mp h2_disj h2 hx)
    · have hdom : s.dom = example23Y2 n :=
        eq_of_subset_and_disjoint_compl
          ((Set.union_comm _ _).trans (union_example23Y1_Y2 n)) h2_sub h1_disj
      have hran : s.ran = s.image (example23Y2 n) := by
        rw [← PartialBijection.image_dom s, hdom]
      exact Or.inr (Or.inl ⟨Or.inr hdom, hran ▸ h2_img⟩)
    · have hdom : s.dom = example23Y1 n :=
        eq_of_subset_and_disjoint_compl (union_example23Y1_Y2 n) h1_sub h2_disj
      have hran : s.ran = s.image (example23Y1 n) := by
        rw [← PartialBijection.image_dom s, hdom]
      exact Or.inr (Or.inl ⟨Or.inl hdom, hran ▸ h1_img⟩)
    · have hdom : s.dom = Set.univ :=
        Set.eq_univ_of_univ_subset ((union_example23Y1_Y2 n) ▸ Set.union_subset h1_sub h2_sub)
      have hne_img : s.image (example23Y1 n) ≠ s.image (example23Y2 n) := by
        intro hEq
        obtain ⟨x₁, hx₁⟩ := nonempty_example23Y1 hn
        obtain ⟨y, hy₁⟩ := PartialBijection.mem_dom_iff.mp (h1_sub hx₁)
        have hy₂ : y ∈ s.image (example23Y2 n) := hEq ▸ ⟨x₁, hx₁, hy₁⟩
        rcases hy₂ with ⟨x₂, hx₂, hy₂⟩
        exact Set.disjoint_left.mp (disjoint_example23Y1_Y2 n) hx₁ (s.toPEquiv.inj hy₁ hy₂ ▸ hx₂)
      have hpair : (s.image (example23Y1 n) = example23Y1 n ∧
            s.image (example23Y2 n) = example23Y2 n) ∨
          (s.image (example23Y1 n) = example23Y2 n ∧
            s.image (example23Y2 n) = example23Y1 n) := by
        rcases h1_img with h1 | h1 <;> rcases h2_img with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_img
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hne_img
      have hran : s.ran = Set.univ := by
        rw [← PartialBijection.image_univ s, ← union_example23Y1_Y2 n,
          PartialBijection.image_union]
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, union_example23Y1_Y2]
        · rw [h1, h2, Set.union_comm, union_example23Y1_Y2]
      exact Or.inr (Or.inr ⟨hdom, hran, hpair⟩)
  · have h_of_dom_ran : ∀ t : PartialBijection (Fin (2 * n)),
        (t.dom = example23Y1 n ∨ t.dom = example23Y2 n) →
        (t.ran = example23Y1 n ∨ t.ran = example23Y2 n) →
        t ∈ rightIdealizer (example23Phi n) := by
      intro t hdom hran
      rw [mem_rightIdealizer_example23Phi_iff]
      rcases hdom with hd | hd
      · refine ⟨Or.inr ⟨hd.symm.subset, ?_⟩,
          Or.inl (hd ▸ (disjoint_example23Y1_Y2 n).symm)⟩
        rwa [← PartialBijection.image_dom t, hd] at hran
      · refine ⟨Or.inl (hd ▸ disjoint_example23Y1_Y2 n),
          Or.inr ⟨hd.symm.subset, ?_⟩⟩
        rwa [← PartialBijection.image_dom t, hd] at hran
    have h_of_univ : ∀ t : PartialBijection (Fin (2 * n)),
        t.dom = Set.univ →
        ((t.image (example23Y1 n) = example23Y1 n ∧ t.image (example23Y2 n) = example23Y2 n) ∨
          (t.image (example23Y1 n) = example23Y2 n ∧ t.image (example23Y2 n) = example23Y1 n)) →
        t ∈ rightIdealizer (example23Phi n) := by
      intro t hdom hpair
      rw [mem_rightIdealizer_example23Phi_iff]
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inr ⟨hdom ▸ Set.subset_univ _, Or.inl h1⟩,
          Or.inr ⟨hdom ▸ Set.subset_univ _, Or.inr h2⟩⟩
      · exact ⟨Or.inr ⟨hdom ▸ Set.subset_univ _, Or.inr h1⟩,
          Or.inr ⟨hdom ▸ Set.subset_univ _, Or.inl h2⟩⟩
    rintro (rfl | ⟨hdom, hran⟩ | ⟨hdom, hran, hpair⟩)
    · exact mem_idempotentSubsemigroup_iff.mp
        (zero_mem_idempotentSubsemigroup _ (isIdempotentFamily_example23Phi hn))
    · refine ⟨h_of_dom_ran s hdom hran, h_of_dom_ran (star s) ?_ ?_⟩
      · rwa [PartialBijection.dom_star]
      · rwa [PartialBijection.ran_star]
    · refine ⟨h_of_univ s hdom hpair, h_of_univ (star s) ?_ ?_⟩
      · rwa [PartialBijection.dom_star]
      · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨PartialBijection.image_star_of_image_eq (hdom ▸ Set.subset_univ _) h1,
            PartialBijection.image_star_of_image_eq (hdom ▸ Set.subset_univ _) h2⟩
        · exact Or.inr ⟨PartialBijection.image_star_of_image_eq (hdom ▸ Set.subset_univ _) h2,
            PartialBijection.image_star_of_image_eq (hdom ▸ Set.subset_univ _) h1⟩

/-- Sufficient condition in the two-block example: any partial bijection $s \in
\mathrm{PB}(\mathrm{Fin}(2n))$ whose domain and range each belong to $\{Y_1, Y_2\}$ lies in
$S_\Phi$. -/
theorem Papers.arxiv_2212_01863.mem_idempotentSubsemigroup_example23Phi_of_dom_ran
    {n : ℕ} (hn : 1 ≤ n) {s : PartialBijection (Fin (2 * n))}
    (hdom : s.dom = example23Y1 n ∨ s.dom = example23Y2 n)
    (hran : s.ran = example23Y1 n ∨ s.ran = example23Y2 n) :
    s ∈ idempotentSubsemigroup (example23Phi n) (isIdempotentFamily_example23Phi hn) :=
  (mem_idempotentSubsemigroup_example23Phi_iff hn).mpr (Or.inr (Or.inl ⟨hdom, hran⟩))

private lemma alphaHom_apply_eq_some_of_intertwine
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    {Φ : Set S} (hΦ : IsIdempotentFamily Φ)
    (s : idempotentSubsemigroup Φ hΦ) (e f : Φ)
    (he : (e : S) * star (s : S) * (s : S) = (e : S))
    (hse : (s : S) * (e : S) = (f : S) * (s : S))
    (hfs : (f : S) * (s : S) * star (s : S) = (f : S)) :
    (alphaHom Φ hΦ s).toPEquiv e = some f :=
  Option.mem_def.mp ((mem_toPEquiv_alphaHom_iff).mpr ⟨he, hse, hfs⟩)

private lemma alphaHom_apply_eq_none_of_zero
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    {Φ : Set S} (hΦ : IsIdempotentFamily Φ)
    (s : idempotentSubsemigroup Φ hΦ) (e : Φ)
    (he0 : (e : S) * star (s : S) * (s : S) = 0) :
    (alphaHom Φ hΦ s).toPEquiv e = none := by
  rw [Option.eq_none_iff_forall_not_mem]
  intro f hf
  rcases (mem_toPEquiv_alphaHom_iff).mp hf with ⟨hes, _, _⟩
  exact hΦ.2.1 e.1 e.2 (hes.symm.trans he0)

/-- For every $1 \le n$, the canonical homomorphism
`alphaHom (example23Phi n) _ : S_Φ →ₙ* PartialBijection Φ` is surjective onto
$\mathrm{PB}(\Phi)$. -/
theorem Papers.arxiv_2212_01863.surjective_alphaHom_example23Phi {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (alphaHom (example23Phi n) (isIdempotentFamily_example23Phi hn)) := by
  let hΦ := isIdempotentFamily_example23Phi hn
  let e : example23Phi n := ⟨example23Id1 n, Or.inl rfl⟩
  let f : example23Phi n := ⟨example23Id2 n, Or.inr rfl⟩
  have hef_ne : e ≠ f := fun h ↦ example23Id1_ne_id2 hn (congrArg Subtype.val h)
  have hcases : ∀ x : example23Phi n, x = e ∨ x = f := by
    rintro ⟨_, rfl | rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  let b : PartialBijection (Fin (2 * n)) := ⟨(example23BlockSwap n).toPEquiv⟩
  have hb_dom : b.dom = Set.univ := Set.ext fun x ↦ by simp [b, Option.mem_def]
  have hb_ran : b.ran = Set.univ :=
    Set.ext fun y ↦ by
      simp only [b, PartialBijection.mem_ran_iff, Option.mem_def, Equiv.toPEquiv_apply,
        Option.some.injEq, Set.mem_univ, iff_true]
      exact ⟨(example23BlockSwap n).symm y, (example23BlockSwap n).apply_symm_apply y⟩
  have hb_mem : b ∈ idempotentSubsemigroup (example23Phi n) hΦ :=
    (mem_idempotentSubsemigroup_example23Phi_iff hn).mpr
      (Or.inr (Or.inr ⟨hb_dom, hb_ran, Or.inr ⟨image_blockSwap_Y1 n, image_blockSwap_Y2 n⟩⟩))
  have he_mem : example23Id1 n ∈ idempotentSubsemigroup (example23Phi n) hΦ :=
    mem_idempotentSubsemigroup_example23Phi_of_dom_ran hn
      (Or.inl (PartialBijection.dom_partialId _)) (Or.inl (PartialBijection.ran_partialId _))
  have hf_mem : example23Id2 n ∈ idempotentSubsemigroup (example23Phi n) hΦ :=
    mem_idempotentSubsemigroup_example23Phi_of_dom_ran hn
      (Or.inr (PartialBijection.dom_partialId _)) (Or.inr (PartialBijection.ran_partialId _))
  let s_e : idempotentSubsemigroup (example23Phi n) hΦ := ⟨example23Id1 n, he_mem⟩
  let s_f : idempotentSubsemigroup (example23Phi n) hΦ := ⟨example23Id2 n, hf_mem⟩
  let s_b : idempotentSubsemigroup (example23Phi n) hΦ := ⟨b, hb_mem⟩
  have hα_e_e : (alphaHom (example23Phi n) hΦ s_e).toPEquiv e = some e := by
    refine alphaHom_apply_eq_some_of_intertwine hΦ s_e e e ?_ rfl ?_
    · simp [e, s_e, example23Id1]
    · simp [e, s_e, example23Id1]
  have hα_e_f : (alphaHom (example23Phi n) hΦ s_e).toPEquiv f = none := by
    refine alphaHom_apply_eq_none_of_zero hΦ s_e f ?_
    change example23Id2 n * star (example23Id1 n) * example23Id1 n = 0
    rw [example23Id2, example23Id1, PartialBijection.partialId_mul_star_mul_self_eq_zero_iff,
      PartialBijection.dom_partialId]
    exact (disjoint_example23Y1_Y2 n).symm
  have hα_f_e : (alphaHom (example23Phi n) hΦ s_f).toPEquiv e = none := by
    refine alphaHom_apply_eq_none_of_zero hΦ s_f e ?_
    change example23Id1 n * star (example23Id2 n) * example23Id2 n = 0
    rw [example23Id1, example23Id2, PartialBijection.partialId_mul_star_mul_self_eq_zero_iff,
      PartialBijection.dom_partialId]
    exact disjoint_example23Y1_Y2 n
  have hα_f_f : (alphaHom (example23Phi n) hΦ s_f).toPEquiv f = some f := by
    refine alphaHom_apply_eq_some_of_intertwine hΦ s_f f f ?_ rfl ?_
    · simp [f, s_f, example23Id2]
    · simp [f, s_f, example23Id2]
  have hα_b_e : (alphaHom (example23Phi n) hΦ s_b).toPEquiv e = some f := by
    refine alphaHom_apply_eq_some_of_intertwine hΦ s_b e f ?_ ?_ ?_
    · exact PartialBijection.partialId_mul_star_mul_self_eq_self_iff.mpr
        (hb_dom ▸ Set.subset_univ _)
    · exact (PartialBijection.mul_partialId_eq_partialId_mul_iff
        (hb_ran ▸ Set.subset_univ _)).mpr (image_blockSwap_Y1 n)
    · exact PartialBijection.partialId_mul_self_mul_star_eq_self_iff.mpr
        (hb_ran ▸ Set.subset_univ _)
  have hα_b_f : (alphaHom (example23Phi n) hΦ s_b).toPEquiv f = some e := by
    refine alphaHom_apply_eq_some_of_intertwine hΦ s_b f e ?_ ?_ ?_
    · exact PartialBijection.partialId_mul_star_mul_self_eq_self_iff.mpr
        (hb_dom ▸ Set.subset_univ _)
    · exact (PartialBijection.mul_partialId_eq_partialId_mul_iff
        (hb_ran ▸ Set.subset_univ _)).mpr (image_blockSwap_Y2 n)
    · exact PartialBijection.partialId_mul_self_mul_star_eq_self_iff.mpr
        (hb_ran ▸ Set.subset_univ _)
  have hext2 : ∀ u v : PartialBijection (example23Phi n),
      u.toPEquiv e = v.toPEquiv e → u.toPEquiv f = v.toPEquiv f → u = v := by
    intro u v he_eq hf_eq
    refine PartialBijection.ext (PEquiv.ext fun x ↦ ?_)
    rcases hcases x with rfl | rfl
    exacts [he_eq, hf_eq]
  intro g
  rcases hge : g.toPEquiv e with _ | ye <;> rcases hgf : g.toPEquiv f with _ | yf
  · refine ⟨0, hext2 _ _ ?_ ?_⟩
    · simp [alphaHom_zero, hge]
    · simp [alphaHom_zero, hgf]
  · rcases hcases yf with rfl | rfl
    · refine ⟨s_b * s_f, hext2 _ _ ?_ ?_⟩
      · simp [map_mul, PEquiv.trans, hα_f_e, hge]
      · simp [map_mul, PEquiv.trans, hα_f_f, hα_b_f, hgf]
    · refine ⟨s_f, hext2 _ _ ?_ ?_⟩
      · rw [hα_f_e, hge]
      · rw [hα_f_f, hgf]
  · rcases hcases ye with rfl | rfl
    · refine ⟨s_e, hext2 _ _ ?_ ?_⟩
      · rw [hα_e_e, hge]
      · rw [hα_e_f, hgf]
    · refine ⟨s_b * s_e, hext2 _ _ ?_ ?_⟩
      · simp [map_mul, PEquiv.trans, hα_e_e, hα_b_e, hge]
      · simp [map_mul, PEquiv.trans, hα_e_f, hgf]
  · have hy_ne : ye ≠ yf := fun hEq ↦ hef_ne (g.toPEquiv.inj hge (hEq ▸ hgf))
    rcases hcases ye with rfl | rfl <;> rcases hcases yf with rfl | rfl
    · exact absurd rfl hy_ne
    · refine ⟨1, hext2 _ _ ?_ ?_⟩
      · simp [alphaHom_one, hge]
      · simp [alphaHom_one, hgf]
    · refine ⟨s_b, hext2 _ _ ?_ ?_⟩
      · rw [hα_b_e, hge]
      · rw [hα_b_f, hgf]
    · exact absurd rfl hy_ne

private lemma mem_rightIdealizer_example23Phi_one (s : PartialBijection (Fin (2 * 1))) :
    s ∈ rightIdealizer (example23Phi 1) := by
  let x0 : Fin (2 * 1) := ⟨0, by decide⟩
  let x1 : Fin (2 * 1) := ⟨1, by decide⟩
  have hY1 : example23Y1 1 = {x0} := Set.ext fun i ↦ by
    simp only [example23Y1, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, x0]
    omega
  have hY2 : example23Y2 1 = {x1} := Set.ext fun i ↦ by
    simp only [example23Y2, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, x1]
    omega
  have hfin : ∀ y : Fin (2 * 1), y = x0 ∨ y = x1 := fun y ↦ by
    rcases y with ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 := by omega
    rcases hv' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsingle : ∀ a : Fin (2 * 1), Disjoint ({a} : Set (Fin (2 * 1))) s.dom ∨
      (({a} : Set (Fin (2 * 1))) ⊆ s.dom ∧
        (s.image {a} = example23Y1 1 ∨ s.image {a} = example23Y2 1)) := by
    intro a
    by_cases ha : a ∈ s.dom
    · obtain ⟨y, hya⟩ := PartialBijection.mem_dom_iff.mp ha
      have himg : s.image {a} = {y} := Set.ext fun z ↦ by
        simp only [PartialBijection.mem_image_iff, Set.mem_singleton_iff, exists_eq_left]
        exact ⟨fun hza ↦ Option.some.inj (hza.symm.trans hya), fun hzy ↦ hzy ▸ hya⟩
      refine Or.inr ⟨Set.singleton_subset_iff.mpr ha, ?_⟩
      rcases hfin y with rfl | rfl
      · exact Or.inl (himg.trans hY1.symm)
      · exact Or.inr (himg.trans hY2.symm)
    · exact Or.inl (Set.disjoint_singleton_left.mpr ha)
  rw [mem_rightIdealizer_example23Phi_iff]
  refine ⟨?_, ?_⟩
  · simpa only [← hY1] using hsingle x0
  · simpa only [← hY2] using hsingle x1

/-- For $n = 1$, $S_\Phi$ in $\mathrm{PB}(\mathrm{Fin}(2 \cdot 1))$ is isomorphic as a semigroup to
$\mathrm{PB}(\mathrm{Fin}\,2)$. -/
noncomputable def Papers.arxiv_2212_01863.example23OneMulEquiv :
    idempotentSubsemigroup (example23Phi 1) (isIdempotentFamily_example23Phi (le_refl 1)) ≃*
      PartialBijection (Fin 2) :=
  ({ toFun := Subtype.val
     invFun := fun s ↦ ⟨s, by
       have hall : ∀ t : PartialBijection (Fin (2 * 1)),
           t ∈ rightIdealizer (example23Phi 1) := by
         intro t
         let x0 : Fin (2 * 1) := ⟨0, by decide⟩
         let x1 : Fin (2 * 1) := ⟨1, by decide⟩
         have hY1 : example23Y1 1 = {x0} := Set.ext fun i ↦ by
           simp only [example23Y1, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, x0]
           omega
         have hY2 : example23Y2 1 = {x1} := Set.ext fun i ↦ by
           simp only [example23Y2, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff, x1]
           omega
         have hfin : ∀ y : Fin (2 * 1), y = x0 ∨ y = x1 := fun y ↦ by
           rcases y with ⟨v, hv⟩
           have hv' : v = 0 ∨ v = 1 := by omega
           rcases hv' with rfl | rfl
           · exact Or.inl rfl
           · exact Or.inr rfl
         have hsingle : ∀ a : Fin (2 * 1), Disjoint ({a} : Set (Fin (2 * 1))) t.dom ∨
             (({a} : Set (Fin (2 * 1))) ⊆ t.dom ∧
               (t.image {a} = example23Y1 1 ∨ t.image {a} = example23Y2 1)) := by
           intro a
           by_cases ha : a ∈ t.dom
           · obtain ⟨y, hya⟩ := PartialBijection.mem_dom_iff.mp ha
             have himg : t.image {a} = {y} := Set.ext fun z ↦ by
               simp only [PartialBijection.mem_image_iff, Set.mem_singleton_iff, exists_eq_left]
               exact ⟨fun hza ↦ Option.some.inj (hza.symm.trans hya), fun hzy ↦ hzy ▸ hya⟩
             refine Or.inr ⟨Set.singleton_subset_iff.mpr ha, ?_⟩
             rcases hfin y with rfl | rfl
             · exact Or.inl (himg.trans hY1.symm)
             · exact Or.inr (himg.trans hY2.symm)
           · exact Or.inl (Set.disjoint_singleton_left.mpr ha)
         rw [mem_rightIdealizer_example23Phi_iff]
         refine ⟨?_, ?_⟩
         · simpa only [← hY1] using hsingle x0
         · simpa only [← hY2] using hsingle x1
       exact mem_idempotentSubsemigroup_iff.mpr ⟨hall s, hall (star s)⟩⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_mul' := fun _ _ ↦ rfl } :
    idempotentSubsemigroup (example23Phi 1) (isIdempotentFamily_example23Phi (le_refl 1)) ≃*
      PartialBijection (Fin (2 * 1))).trans
    (PartialBijection.congr (finCongr (by decide : 2 * 1 = 2)))

@[simp] lemma Papers.arxiv_2212_01863.example23OneMulEquiv_one :
    example23OneMulEquiv 1 = 1 := by
  change PartialBijection.congr (finCongr (by decide : 2 * 1 = 2)) 1 = 1
  exact PartialBijection.congr_one _

/-- For every $1 \le n$, the identity `1 : PartialBijection (Fin (2 * n))` belongs to $S_\Phi$ even
though its domain `Set.univ` equals neither $Y_1$ nor $Y_2$. -/
theorem Papers.arxiv_2212_01863.one_mem_example23_and_dom_ne {n : ℕ} (hn : 1 ≤ n) :
    (1 : PartialBijection (Fin (2 * n))) ∈
        idempotentSubsemigroup (example23Phi n) (isIdempotentFamily_example23Phi hn) ∧
      (1 : PartialBijection (Fin (2 * n))).dom ≠ example23Y1 n ∧
      (1 : PartialBijection (Fin (2 * n))).dom ≠ example23Y2 n := by
  refine ⟨one_mem_idempotentSubsemigroup _ _, ?_, ?_⟩
  · rw [PartialBijection.dom_one]
    intro h
    obtain ⟨x, hx⟩ := nonempty_example23Y2 hn
    exact Set.disjoint_left.mp (disjoint_example23Y1_Y2 n) (h ▸ Set.mem_univ x) hx
  · rw [PartialBijection.dom_one]
    intro h
    obtain ⟨x, hx⟩ := nonempty_example23Y1 hn
    exact Set.disjoint_left.mp (disjoint_example23Y1_Y2 n) hx (h ▸ Set.mem_univ x)

/-- At $n = 2$, $S_\Phi$ contains a non-identity permutation supported on $Y_1$ whose image under
`alphaHom` coincides with that of $e = \mathrm{id}_{Y_1}$, so `alphaHom` is not injective. -/
theorem Papers.arxiv_2212_01863.exists_nonidentity_perm_example23Phi_two :
    ∃ s : idempotentSubsemigroup (example23Phi 2)
        (isIdempotentFamily_example23Phi (by decide : 1 ≤ 2)),
      (s : PartialBijection (Fin (2 * 2))).dom = example23Y1 2 ∧
      (s : PartialBijection (Fin (2 * 2))).ran = example23Y1 2 ∧
      (s : PartialBijection (Fin (2 * 2))) ≠ example23Id1 2 ∧
      ¬ Function.Injective
        (alphaHom (example23Phi 2) (isIdempotentFamily_example23Phi (by decide : 1 ≤ 2))) := by
  let hΦ := isIdempotentFamily_example23Phi (by decide : 1 ≤ 2)
  let x0 : Fin (2 * 2) := ⟨0, by decide⟩
  let x1 : Fin (2 * 2) := ⟨1, by decide⟩
  let σ : Equiv.Perm (Fin (2 * 2)) := Equiv.swap x0 x1
  let u : PartialBijection (Fin (2 * 2)) := ⟨σ.toPEquiv⟩ * example23Id1 2
  have hu_dom : u.dom = example23Y1 2 := by
    dsimp only [u, example23Id1]
    rw [PartialBijection.dom_mul_partialId]
    have hdomσ : (⟨σ.toPEquiv⟩ : PartialBijection (Fin (2 * 2))).dom = Set.univ :=
      Set.ext fun x ↦ by simp [Option.mem_def]
    rw [hdomσ, Set.univ_inter]
  have hu_ran : u.ran = example23Y1 2 := by
    dsimp only [u, example23Id1]
    rw [PartialBijection.ran_mul_partialId]
    ext y
    simp only [PartialBijection.mem_image_iff, Option.mem_def, Equiv.toPEquiv_apply,
      Option.some.injEq, example23Y1, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨σ y, ?_, Equiv.swap_apply_self x0 x1 y⟩⟩
    · subst hxy
      by_cases hx0 : x = x0
      · subst hx0; simp [σ, Equiv.swap_apply_left, x1]
      · by_cases hx1 : x = x1
        · subst hx1; simp [σ, Equiv.swap_apply_right, x0]
        · rwa [Equiv.swap_apply_of_ne_of_ne hx0 hx1]
    · by_cases hy0 : y = x0
      · subst hy0; simp [σ, Equiv.swap_apply_left, x1]
      · by_cases hy1 : y = x1
        · subst hy1; simp [σ, Equiv.swap_apply_right, x0]
        · rwa [Equiv.swap_apply_of_ne_of_ne hy0 hy1]
  have hu_mem : u ∈ idempotentSubsemigroup (example23Phi 2) hΦ :=
    mem_idempotentSubsemigroup_example23Phi_of_dom_ran (by decide) (Or.inl hu_dom) (Or.inl hu_ran)
  have he_mem : example23Id1 2 ∈ idempotentSubsemigroup (example23Phi 2) hΦ :=
    mem_idempotentSubsemigroup_example23Phi_of_dom_ran (by decide)
      (Or.inl (PartialBijection.dom_partialId _)) (Or.inl (PartialBijection.ran_partialId _))
  have hu_ne : u ≠ example23Id1 2 := by
    intro hEq
    have hx0_Y1 : x0 ∈ example23Y1 2 := by simp [example23Y1, x0]
    have h1 : x1 ∈ u.toPEquiv x0 := by
      change x1 ∈ ((example23Id1 2).toPEquiv.trans σ.toPEquiv) x0
      rw [PEquiv.mem_trans]
      refine ⟨x0, ?_, ?_⟩
      · exact PartialBijection.mem_toPEquiv_partialId_iff.mpr ⟨hx0_Y1, rfl⟩
      · change σ.toPEquiv x0 = some x1
        simp [σ]
    rw [hEq, example23Id1, PartialBijection.mem_toPEquiv_partialId_iff] at h1
    exact absurd h1.2 (by decide)
  refine ⟨⟨u, hu_mem⟩, hu_dom, hu_ran, hu_ne, fun hinj ↦ hu_ne ?_⟩
  have hα_eq : alphaHom (example23Phi 2) hΦ ⟨u, hu_mem⟩ =
      alphaHom (example23Phi 2) hΦ ⟨example23Id1 2, he_mem⟩ := by
    refine PartialBijection.ext_mem_iff fun p q ↦ ?_
    rcases p with ⟨_, rfl | rfl⟩ <;> rcases q with ⟨_, rfl | rfl⟩
    · simp only [mem_toPEquiv_alphaHom_iff]
      have h1 : example23Id1 2 * star u * u = example23Id1 2 :=
        PartialBijection.partialId_mul_star_mul_self_eq_self_iff.mpr hu_dom.symm.subset
      have h2 : u * example23Id1 2 = example23Id1 2 * u := by
        rw [example23Id1]
        exact (PartialBijection.mul_partialId_eq_partialId_mul_iff hu_ran.symm.subset).mpr
          (by rw [← hu_dom, PartialBijection.image_dom u, hu_ran, hu_dom])
      have h3 : example23Id1 2 * u * star u = example23Id1 2 :=
        PartialBijection.partialId_mul_self_mul_star_eq_self_iff.mpr hu_ran.symm.subset
      simp only [h1, h2, h3, true_and]
      simp [example23Id1]
    · simp only [mem_toPEquiv_alphaHom_iff]
      constructor <;> rintro ⟨_, _, h2⟩
      · have hfalse : example23Y2 2 ⊆ u.ran :=
          PartialBijection.partialId_mul_self_mul_star_eq_self_iff.mp h2
        rw [hu_ran] at hfalse
        obtain ⟨z, hz⟩ := nonempty_example23Y2 (by decide : 1 ≤ 2)
        exact absurd (hfalse hz) (fun h1 ↦ Set.disjoint_left.mp (disjoint_example23Y1_Y2 2) h1 hz)
      · have hfalse : example23Y2 2 ⊆ (example23Id1 2).ran :=
          PartialBijection.partialId_mul_self_mul_star_eq_self_iff.mp h2
        rw [example23Id1, PartialBijection.ran_partialId] at hfalse
        obtain ⟨z, hz⟩ := nonempty_example23Y2 (by decide : 1 ≤ 2)
        exact absurd (hfalse hz) (fun h1 ↦ Set.disjoint_left.mp (disjoint_example23Y1_Y2 2) h1 hz)
    · simp only [mem_toPEquiv_alphaHom_iff]
      constructor <;> rintro ⟨hdom2, _, _⟩
      · have hfalse : example23Y2 2 ⊆ u.dom :=
          PartialBijection.partialId_mul_star_mul_self_eq_self_iff.mp hdom2
        rw [hu_dom] at hfalse
        obtain ⟨z, hz⟩ := nonempty_example23Y2 (by decide : 1 ≤ 2)
        exact absurd (hfalse hz) (fun h1 ↦ Set.disjoint_left.mp (disjoint_example23Y1_Y2 2) h1 hz)
      · have hfalse : example23Y2 2 ⊆ (example23Id1 2).dom :=
          PartialBijection.partialId_mul_star_mul_self_eq_self_iff.mp hdom2
        rw [example23Id1, PartialBijection.dom_partialId] at hfalse
        obtain ⟨z, hz⟩ := nonempty_example23Y2 (by decide : 1 ≤ 2)
        exact absurd (hfalse hz) (fun h1 ↦ Set.disjoint_left.mp (disjoint_example23Y1_Y2 2) h1 hz)
    · simp only [mem_toPEquiv_alphaHom_iff]
      constructor <;> rintro ⟨hdom2, _, _⟩
      · have hfalse : example23Y2 2 ⊆ u.dom :=
          PartialBijection.partialId_mul_star_mul_self_eq_self_iff.mp hdom2
        rw [hu_dom] at hfalse
        obtain ⟨z, hz⟩ := nonempty_example23Y2 (by decide : 1 ≤ 2)
        exact absurd (hfalse hz) (fun h1 ↦ Set.disjoint_left.mp (disjoint_example23Y1_Y2 2) h1 hz)
      · have hfalse : example23Y2 2 ⊆ (example23Id1 2).dom :=
          PartialBijection.partialId_mul_star_mul_self_eq_self_iff.mp hdom2
        rw [example23Id1, PartialBijection.dom_partialId] at hfalse
        obtain ⟨z, hz⟩ := nonempty_example23Y2 (by decide : 1 ≤ 2)
        exact absurd (hfalse hz) (fun h1 ↦ Set.disjoint_left.mp (disjoint_example23Y1_Y2 2) h1 hz)
  exact congrArg Subtype.val (hinj hα_eq)

private lemma eq_one_or_swap_of_mul_self_eq_one_fin2 {u : PartialBijection (Fin 2)}
    (hu : u * u = 1) :
    u = 1 ∨ u = ⟨(Equiv.swap (0 : Fin 2) 1).toPEquiv⟩ := by
  have h0 : (0 : Fin 2) ∈ (u * u).toPEquiv 0 := by
    rw [hu]; rfl
  have h1 : (1 : Fin 2) ∈ (u * u).toPEquiv 1 := by
    rw [hu]; rfl
  rcases (PEquiv.mem_trans _ _ _ _).mp h0 with ⟨a, ha0, h0a⟩
  rcases (PEquiv.mem_trans _ _ _ _).mp h1 with ⟨b, hb1, h1b⟩
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun ⟨v, hv⟩ ↦ by
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hfin2 a with rfl | rfl
  · rcases hfin2 b with rfl | rfl
    · exact absurd (u.toPEquiv.inj ha0 hb1) (by decide)
    · refine Or.inl (PartialBijection.ext (PEquiv.ext fun x ↦ ?_))
      rcases hfin2 x with rfl | rfl
      · exact Option.mem_def.mp ha0
      · exact Option.mem_def.mp hb1
  · rcases hfin2 b with rfl | rfl
    · refine Or.inr (PartialBijection.ext (PEquiv.ext fun x ↦ ?_))
      rcases hfin2 x with rfl | rfl
      · exact (Option.mem_def.mp ha0).trans (by simp [Equiv.swap_apply_left])
      · exact (Option.mem_def.mp hb1).trans (by simp [Equiv.swap_apply_right])
    · exact absurd (u.toPEquiv.inj ha0 hb1) (by decide)

private lemma comm_of_mul_self_eq_one_fin2 {u v : PartialBijection (Fin 2)}
    (hu : u * u = 1) (hv : v * v = 1) : u * v = v * u := by
  rcases eq_one_or_swap_of_mul_self_eq_one_fin2 hu with rfl | rfl <;>
    rcases eq_one_or_swap_of_mul_self_eq_one_fin2 hv with rfl | rfl
  · rfl
  · rw [one_mul, mul_one]
  · rw [mul_one, one_mul]
  · rfl

/-- Counterexample at $n = 2$: $S_\Phi \le \mathrm{PB}(\mathrm{Fin}(2 \cdot 2))$ is not isomorphic
as a semigroup to $\mathrm{PB}(\mathrm{Fin}\,2)$ (its group of involutive units is non-abelian,
whereas the units of $\mathrm{PB}(\mathrm{Fin}\,2)$ commute). -/
theorem Papers.arxiv_2212_01863.not_nonempty_mulEquiv_example23Phi_two :
    ¬ Nonempty
      (idempotentSubsemigroup (example23Phi 2)
          (isIdempotentFamily_example23Phi (by decide : 1 ≤ 2)) ≃*
        PartialBijection (Fin 2)) := by
  rintro ⟨ψ⟩
  let hΦ := isIdempotentFamily_example23Phi (by decide : 1 ≤ 2)
  let x0 : Fin (2 * 2) := ⟨0, by decide⟩
  let x1 : Fin (2 * 2) := ⟨1, by decide⟩
  let x2 : Fin (2 * 2) := ⟨2, by decide⟩
  let σ : Equiv.Perm (Fin (2 * 2)) := Equiv.swap x0 x1
  let sσ : PartialBijection (Fin (2 * 2)) := ⟨σ.toPEquiv⟩
  let sτ : PartialBijection (Fin (2 * 2)) := ⟨(example23BlockSwap 2).toPEquiv⟩
  have hσ_dom : sσ.dom = Set.univ := Set.ext fun x ↦ by simp [sσ, Option.mem_def]
  have hσ_ran : sσ.ran = Set.univ :=
    Set.ext fun y ↦ by
      simp only [sσ, PartialBijection.mem_ran_iff, Option.mem_def, Equiv.toPEquiv_apply,
        Option.some.injEq, Set.mem_univ, iff_true]
      exact ⟨σ.symm y, σ.apply_symm_apply y⟩
  have hσ_Y1 : sσ.image (example23Y1 2) = example23Y1 2 := by
    ext y
    simp only [sσ, PartialBijection.mem_image_iff, Option.mem_def, Equiv.toPEquiv_apply,
      Option.some.injEq, example23Y1, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨σ y, ?_, Equiv.swap_apply_self x0 x1 y⟩⟩
    · subst hxy
      by_cases h0 : x = x0
      · subst h0; simp [σ, Equiv.swap_apply_left, x1]
      · by_cases h1 : x = x1
        · subst h1; simp [σ, Equiv.swap_apply_right, x0]
        · rwa [Equiv.swap_apply_of_ne_of_ne h0 h1]
    · by_cases h0 : y = x0
      · subst h0; simp [σ, Equiv.swap_apply_left, x1]
      · by_cases h1 : y = x1
        · subst h1; simp [σ, Equiv.swap_apply_right, x0]
        · rwa [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hσ_Y2 : sσ.image (example23Y2 2) = example23Y2 2 := by
    ext y
    simp only [sσ, PartialBijection.mem_image_iff, Option.mem_def, Equiv.toPEquiv_apply,
      Option.some.injEq, example23Y2, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, ?_⟩⟩
    · subst hxy
      have hne0 : x ≠ x0 := by intro rfl; dsimp [x0] at hx; omega
      have hne1 : x ≠ x1 := by intro rfl; dsimp [x1] at hx; omega
      rwa [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    · have hne0 : y ≠ x0 := by intro rfl; dsimp [x0] at hy; omega
      have hne1 : y ≠ x1 := by intro rfl; dsimp [x1] at hy; omega
      exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
  have hσ_mem : sσ ∈ idempotentSubsemigroup (example23Phi 2) hΦ :=
    (mem_idempotentSubsemigroup_example23Phi_iff (by decide)).mpr
      (Or.inr (Or.inr ⟨hσ_dom, hσ_ran, Or.inl ⟨hσ_Y1, hσ_Y2⟩⟩))
  have hτ_dom : sτ.dom = Set.univ := Set.ext fun x ↦ by simp [sτ, Option.mem_def]
  have hτ_ran : sτ.ran = Set.univ :=
    Set.ext fun y ↦ by
      simp only [sτ, PartialBijection.mem_ran_iff, Option.mem_def, Equiv.toPEquiv_apply,
        Option.some.injEq, Set.mem_univ, iff_true]
      exact ⟨(example23BlockSwap 2).symm y, (example23BlockSwap 2).apply_symm_apply y⟩
  have hτ_mem : sτ ∈ idempotentSubsemigroup (example23Phi 2) hΦ :=
    (mem_idempotentSubsemigroup_example23Phi_iff (by decide)).mpr
      (Or.inr (Or.inr ⟨hτ_dom, hτ_ran, Or.inr ⟨image_blockSwap_Y1 2, image_blockSwap_Y2 2⟩⟩))
  let a : idempotentSubsemigroup (example23Phi 2) hΦ := ⟨sσ, hσ_mem⟩
  let b : idempotentSubsemigroup (example23Phi 2) hΦ := ⟨sτ, hτ_mem⟩
  have ha2 : a * a = 1 := Subtype.ext <| PartialBijection.ext <| PEquiv.ext fun x ↦ by
    simp [a, sσ, ← Equiv.toPEquiv_trans, σ]
  have hb2 : b * b = 1 := Subtype.ext <| PartialBijection.ext <| PEquiv.ext fun x ↦ by
    change (sτ.toPEquiv.trans sτ.toPEquiv) x = (1 : PartialBijection (Fin (2 * 2))).toPEquiv x
    dsimp only [sτ]
    rw [← Equiv.toPEquiv_trans, Equiv.toPEquiv_apply, PartialBijection.toPEquiv_one,
      PEquiv.refl_apply, Option.some.injEq, Equiv.trans_apply]
    exact blockSwapAux_involutive 2 x
  have hψ1 : ψ 1 = 1 := by
    obtain ⟨w, hw⟩ := ψ.surjective 1
    calc ψ 1 = ψ 1 * 1 := (mul_one (ψ 1)).symm
      _ = ψ 1 * ψ w := by rw [hw]
      _ = ψ (1 * w) := (map_mul ψ 1 w).symm
      _ = ψ w := by rw [IsOneIdentity.one_mul]
      _ = 1 := hw
  have hψa : ψ a * ψ a = 1 := by rw [← map_mul, ha2, hψ1]
  have hψb : ψ b * ψ b = 1 := by rw [← map_mul, hb2, hψ1]
  have hab_comm : a * b = b * a := ψ.injective <| by
    rw [map_mul, map_mul]
    exact comm_of_mul_self_eq_one_fin2 hψa hψb
  have hval := congrArg (fun z : idempotentSubsemigroup (example23Phi 2) hΦ ↦
    (z : PartialBijection (Fin (2 * 2))).toPEquiv x2) hab_comm
  have hleft : (sσ * sτ).toPEquiv x2 = some x1 := by
    change (sτ.toPEquiv.trans sσ.toPEquiv) x2 = some x1
    dsimp only [sσ, sτ]
    rw [← Equiv.toPEquiv_trans, Equiv.toPEquiv_apply, Equiv.trans_apply, Option.some.injEq]
    have hτ2 : example23BlockSwap 2 x2 = x0 := by
      ext
      rw [example23BlockSwap_apply_ge (by decide : 2 ≤ x2.1)]
      decide
    rw [hτ2]
    exact Equiv.swap_apply_left x0 x1
  have hright : (sτ * sσ).toPEquiv x2 = some x0 := by
    change (sσ.toPEquiv.trans sτ.toPEquiv) x2 = some x0
    dsimp only [sσ, sτ]
    rw [← Equiv.toPEquiv_trans, Equiv.toPEquiv_apply, Equiv.trans_apply, Option.some.injEq]
    have hσ2 : σ x2 = x2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    rw [hσ2]
    ext
    rw [example23BlockSwap_apply_ge (by decide : 2 ≤ x2.1)]
    decide
  exact absurd (hleft.symm.trans (hval.trans hright)) (by decide)

/-! ### 2. Single-Block Example in $\mathrm{PB}(\mathrm{Fin}\,n)$ -/

/-- Prefix subset $Y = \{i \in \mathrm{Fin}\,n \mid i < k\}$. -/
def Papers.arxiv_2212_01863.example24Y (n k : ℕ) : Set (Fin n) :=
  {i | i.1 < k}

/-- Partial identity $e = \mathrm{id}_Y \in \mathrm{PB}(\mathrm{Fin}\,n)$ on $Y$. -/
noncomputable def Papers.arxiv_2212_01863.example24Id
    (n k : ℕ) : PartialBijection (Fin n) :=
  PartialBijection.partialId (example24Y n k)

/-- Singleton idempotent family $\Phi = \{e\} \subseteq \mathrm{PB}(\mathrm{Fin}\,n)$. -/
noncomputable def Papers.arxiv_2212_01863.example24Phi
    (n k : ℕ) : Set (PartialBijection (Fin n)) :=
  {example24Id n k}

private lemma nonempty_example24Y {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (example24Y n k).Nonempty :=
  ⟨⟨0, Nat.lt_of_lt_of_le hk hkn⟩, hk⟩

/-- For $0 < k \le n$, $\Phi = \{\mathrm{id}_Y\}$ is an idempotent family in
$\mathrm{PB}(\mathrm{Fin}\,n)$. -/
theorem Papers.arxiv_2212_01863.isIdempotentFamily_example24Phi
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    IsIdempotentFamily (example24Phi n k) := by
  have he_idem : example24Id n k ∈ InverseSemigroup.idempotents (PartialBijection (Fin n)) :=
    PartialBijection.partialId_mem_idempotents _
  refine ⟨?_, ?_, ?_⟩
  · rintro _ rfl; exact he_idem
  · rintro _ rfl
    rw [example24Id, Ne, PartialBijection.partialId_eq_zero_iff]
    exact (nonempty_example24Y hk hkn).ne_empty
  · rintro _ rfl _ rfl
    exact AreEquivalentIdempotents.refl_of_mem_idempotents he_idem

private lemma mem_idempotentSubsemigroup_singleton_partialId_iff
    {X : Type*} {Y : Set X} (hY : Y.Nonempty) :
    let hΦ : IsIdempotentFamily ({PartialBijection.partialId Y} : Set (PartialBijection X)) :=
      ⟨by rintro _ rfl; exact PartialBijection.partialId_mem_idempotents Y,
        by rintro _ rfl; exact mt PartialBijection.partialId_eq_zero_iff.mp hY.ne_empty,
        by rintro _ rfl _ rfl
           exact AreEquivalentIdempotents.refl_of_mem_idempotents
             (PartialBijection.partialId_mem_idempotents Y)⟩
    ∀ {s : PartialBijection X},
      s ∈ idempotentSubsemigroup {PartialBijection.partialId Y} hΦ ↔
        (Y ⊆ s.dom ∧ Y ⊆ s.ran ∧ s.image Y = Y) ∨
          (Disjoint s.dom Y ∧ Disjoint s.ran Y) := by
  intro hΦ s
  have hR : ∀ t : PartialBijection X,
      t ∈ rightIdealizer ({PartialBijection.partialId Y} : Set (PartialBijection X)) ↔
        Disjoint Y t.dom ∨ (Y ⊆ t.dom ∧ Y ⊆ t.ran ∧ t.image Y = Y) := by
    intro t
    simp only [mem_rightIdealizer_iff, Set.mem_singleton_iff, forall_eq, exists_eq_left,
      PartialBijection.partialId_mul_star_mul_self_eq_zero_iff,
      PartialBijection.partialId_mul_star_mul_self_eq_self_iff,
      PartialBijection.partialId_mul_self_mul_star_eq_self_iff]
    refine or_congr Iff.rfl (and_congr_right fun _ ↦ ?_)
    exact ⟨fun ⟨hmul, hran⟩ ↦
        ⟨hran, (PartialBijection.mul_partialId_eq_partialId_mul_iff hran).mp hmul⟩,
      fun ⟨hran, himg⟩ ↦
        ⟨(PartialBijection.mul_partialId_eq_partialId_mul_iff hran).mpr himg, hran⟩⟩
  rw [mem_idempotentSubsemigroup_iff, hR s, hR (star s), PartialBijection.dom_star,
    PartialBijection.ran_star]
  obtain ⟨y₀, hy₀⟩ := hY
  constructor
  · rintro ⟨hd1 | ⟨hd1, hr1, hi1⟩, hd2 | ⟨hr2, hd2, _⟩⟩
    · exact Or.inr ⟨hd1.symm, hd2.symm⟩
    · exact absurd (hd2 hy₀) (Set.disjoint_left.mp hd1 hy₀)
    · exact absurd (hr1 hy₀) (Set.disjoint_left.mp hd2 hy₀)
    · exact Or.inl ⟨hd1, hr1, hi1⟩
  · rintro (⟨hd, hr, hi⟩ | ⟨hd, hr⟩)
    · exact ⟨Or.inr ⟨hd, hr, hi⟩,
        Or.inr ⟨hr, hd, PartialBijection.image_star_of_image_eq hd hi⟩⟩
    · exact ⟨Or.inl hd.symm, Or.inl hr.symm⟩

/-- Sharp characterization of $S_\Phi$ for $\Phi = \{\mathrm{id}_Y\}$ in
$\mathrm{PB}(\mathrm{Fin}\,n)$ ($0 < k \le n$): $s \in S_\Phi$ if and only if either
$Y \subseteq \mathrm{dom}(s)$, $Y \subseteq \mathrm{ran}(s)$, and $s(Y) = Y$, or both
$\mathrm{dom}(s)$ and $\mathrm{ran}(s)$ are disjoint from $Y$. -/
theorem Papers.arxiv_2212_01863.mem_idempotentSubsemigroup_example24Phi_iff
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) {s : PartialBijection (Fin n)} :
    s ∈ idempotentSubsemigroup (example24Phi n k) (isIdempotentFamily_example24Phi hk hkn) ↔
      (example24Y n k ⊆ s.dom ∧ example24Y n k ⊆ s.ran ∧
          s.image (example24Y n k) = example24Y n k) ∨
        (Disjoint s.dom (example24Y n k) ∧ Disjoint s.ran (example24Y n k)) :=
  mem_idempotentSubsemigroup_singleton_partialId_iff (nonempty_example24Y hk hkn)

section SumDecompositionHelpers

/-- Canonical embedding `A ≃. A ⊕ B`. -/
def Papers.arxiv_2212_01863.inlPEquiv (A B : Type*) : A ≃. A ⊕ B where
  toFun a := some (Sum.inl a)
  invFun := Sum.elim some (fun _ ↦ none)
  inv a x := by cases x <;> simp [eq_comm]

/-- Canonical embedding `B ≃. A ⊕ B`. -/
def Papers.arxiv_2212_01863.inrPEquiv (A B : Type*) : B ≃. A ⊕ B where
  toFun b := some (Sum.inr b)
  invFun := Sum.elim (fun _ ↦ none) some
  inv b x := by cases x <;> simp [eq_comm]

/-- Sum-diagonal embedding `A ⊕ B` of partial bijections `(f, g)`. -/
def Papers.arxiv_2212_01863.sumMapPB {A B : Type*}
    (f : PartialBijection A) (g : PartialBijection B) : PartialBijection (A ⊕ B) where
  toPEquiv :=
    { toFun := Sum.elim (fun a ↦ (f.toPEquiv a).map Sum.inl)
        (fun b ↦ (g.toPEquiv b).map Sum.inr)
      invFun := Sum.elim (fun a ↦ (f.toPEquiv.symm a).map Sum.inl)
        (fun b ↦ (g.toPEquiv.symm b).map Sum.inr)
      inv := fun x y ↦ by cases x <;> cases y <;> simp [PEquiv.eq_some_iff] }

private lemma sumMapPB_mul {A B : Type*}
    (f₁ f₂ : PartialBijection A) (g₁ g₂ : PartialBijection B) :
    sumMapPB (f₁ * f₂) (g₁ * g₂) = sumMapPB f₁ g₁ * sumMapPB f₂ g₂ :=
  PartialBijection.ext_mem_iff fun x y ↦ by
    change y ∈ (sumMapPB (f₁ * f₂) (g₁ * g₂)).toPEquiv x ↔
      y ∈ ((sumMapPB f₂ g₂).toPEquiv.trans (sumMapPB f₁ g₁).toPEquiv) x
    rw [PEquiv.mem_trans]
    cases x <;> cases y
    · constructor
      · intro h
        simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inl, Option.mem_def,
          Option.map_eq_some_iff, Sum.inl.injEq] at h
        rcases h with ⟨a₃, hcomp, rfl⟩
        change a₃ ∈ (f₂.toPEquiv.trans f₁.toPEquiv) _ at hcomp
        rw [PEquiv.mem_trans] at hcomp
        rcases hcomp with ⟨a₂, ha₂, ha₃⟩
        exact ⟨Sum.inl a₂,
          by simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inl, Option.mem_def,
              Option.map_eq_some_iff, Sum.inl.injEq]; exact ⟨a₂, ha₂, rfl⟩,
          by simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inl, Option.mem_def,
              Option.map_eq_some_iff, Sum.inl.injEq]; exact ⟨a₃, ha₃, rfl⟩⟩
      · rintro ⟨z, hz1, hz2⟩
        simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inl, Option.mem_def,
          Option.map_eq_some_iff] at hz1
        rcases hz1 with ⟨a₂, ha₂, rfl⟩
        simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inl, Option.mem_def,
          Option.map_eq_some_iff, Sum.inl.injEq] at hz2
        rcases hz2 with ⟨a₃, ha₃, rfl⟩
        change Option.map Sum.inl ((f₁ * f₂).toPEquiv _) = some (Sum.inl a₃)
        simp only [PartialBijection.toPEquiv_mul, Option.map_eq_some_iff, Sum.inl.injEq]
        exact ⟨a₃, (PEquiv.mem_trans _ _ _ _).mpr ⟨a₂, ha₂, ha₃⟩, rfl⟩
    · constructor
      · rintro h
        simp [sumMapPB, Option.mem_def] at h
      · rintro ⟨z, hz1, hz2⟩
        simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inl, Option.mem_def,
          Option.map_eq_some_iff] at hz1
        rcases hz1 with ⟨a₂, _, rfl⟩
        simp [sumMapPB, Option.mem_def] at hz2
    · constructor
      · rintro h
        simp [sumMapPB, Option.mem_def] at h
      · rintro ⟨z, hz1, hz2⟩
        simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inr, Option.mem_def,
          Option.map_eq_some_iff] at hz1
        rcases hz1 with ⟨b₂, _, rfl⟩
        simp [sumMapPB, Option.mem_def] at hz2
    · constructor
      · intro h
        simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inr, Option.mem_def,
          Option.map_eq_some_iff, Sum.inr.injEq] at h
        rcases h with ⟨b₃, hcomp, rfl⟩
        change b₃ ∈ (g₂.toPEquiv.trans g₁.toPEquiv) _ at hcomp
        rw [PEquiv.mem_trans] at hcomp
        rcases hcomp with ⟨b₂, hb₂, hb₃⟩
        exact ⟨Sum.inr b₂,
          by simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inr, Option.mem_def,
              Option.map_eq_some_iff, Sum.inr.injEq]; exact ⟨b₂, hb₂, rfl⟩,
          by simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inr, Option.mem_def,
              Option.map_eq_some_iff, Sum.inr.injEq]; exact ⟨b₃, hb₃, rfl⟩⟩
      · rintro ⟨z, hz1, hz2⟩
        simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inr, Option.mem_def,
          Option.map_eq_some_iff] at hz1
        rcases hz1 with ⟨b₂, hb₂, rfl⟩
        simp only [sumMapPB, PEquiv.coe_mk, Sum.elim_inr, Option.mem_def,
          Option.map_eq_some_iff, Sum.inr.injEq] at hz2
        rcases hz2 with ⟨b₃, hb₃, rfl⟩
        change Option.map Sum.inr ((g₁ * g₂).toPEquiv _) = some (Sum.inr b₃)
        simp only [PartialBijection.toPEquiv_mul, Option.map_eq_some_iff, Sum.inr.injEq]
        exact ⟨b₃, (PEquiv.mem_trans _ _ _ _).mpr ⟨b₂, hb₂, hb₃⟩, rfl⟩

/-- First summand restriction `fstPartPB s` of `s : PartialBijection (A ⊕ B)`. -/
def Papers.arxiv_2212_01863.fstPartPB {A B : Type*}
    (s : PartialBijection (A ⊕ B)) : PartialBijection A :=
  ⟨((inlPEquiv A B).trans s.toPEquiv).trans (inlPEquiv A B).symm⟩

/-- Second summand restriction `sndPartPB s` of `s : PartialBijection (A ⊕ B)`. -/
def Papers.arxiv_2212_01863.sndPartPB {A B : Type*}
    (s : PartialBijection (A ⊕ B)) : PartialBijection B :=
  ⟨((inrPEquiv A B).trans s.toPEquiv).trans (inrPEquiv A B).symm⟩

private lemma mem_fstPartPB_iff {A B : Type*} {s : PartialBijection (A ⊕ B)} {a₁ a₂ : A} :
    a₂ ∈ (fstPartPB s).toPEquiv a₁ ↔ Sum.inl a₂ ∈ s.toPEquiv (Sum.inl a₁) := by
  change a₂ ∈ (((inlPEquiv A B).trans s.toPEquiv).trans (inlPEquiv A B).symm) a₁ ↔ _
  rw [PEquiv.mem_trans]
  constructor
  · rintro ⟨x, hx1, hx2⟩
    rw [PEquiv.mem_trans] at hx1
    rcases hx1 with ⟨y, hy1, hy2⟩
    have hy1' : y = Sum.inl a₁ := Option.some.inj hy1.symm
    have hx' : x = Sum.inl a₂ :=
      Option.some.inj ((PEquiv.mem_iff_mem (inlPEquiv A B)).mp hx2).symm
    rw [hy1', hx'] at hy2
    exact hy2
  · intro h
    refine ⟨Sum.inl a₂, (PEquiv.mem_trans _ _ _ _).mpr ⟨Sum.inl a₁, rfl, h⟩, ?_⟩
    exact (PEquiv.mem_iff_mem (inlPEquiv A B)).mpr rfl

private lemma mem_sndPartPB_iff {A B : Type*} {s : PartialBijection (A ⊕ B)} {b₁ b₂ : B} :
    b₂ ∈ (sndPartPB s).toPEquiv b₁ ↔ Sum.inr b₂ ∈ s.toPEquiv (Sum.inr b₁) := by
  change b₂ ∈ (((inrPEquiv A B).trans s.toPEquiv).trans (inrPEquiv A B).symm) b₁ ↔ _
  rw [PEquiv.mem_trans]
  constructor
  · rintro ⟨x, hx1, hx2⟩
    rw [PEquiv.mem_trans] at hx1
    rcases hx1 with ⟨y, hy1, hy2⟩
    have hy1' : y = Sum.inr b₁ := Option.some.inj hy1.symm
    have hx' : x = Sum.inr b₂ :=
      Option.some.inj ((PEquiv.mem_iff_mem (inrPEquiv A B)).mp hx2).symm
    rw [hy1', hx'] at hy2
    exact hy2
  · intro h
    refine ⟨Sum.inr b₂, (PEquiv.mem_trans _ _ _ _).mpr ⟨Sum.inr b₁, rfl, h⟩, ?_⟩
    exact (PEquiv.mem_iff_mem (inrPEquiv A B)).mpr rfl

private lemma fstPartPB_sumMapPB {A B : Type*} (f : PartialBijection A) (g : PartialBijection B) :
    fstPartPB (sumMapPB f g) = f :=
  PartialBijection.ext_mem_iff fun a₁ a₂ ↦ by
    rw [mem_fstPartPB_iff]
    simp [sumMapPB, Option.mem_def]

private lemma sndPartPB_sumMapPB {A B : Type*} (f : PartialBijection A) (g : PartialBijection B) :
    sndPartPB (sumMapPB f g) = g :=
  PartialBijection.ext_mem_iff fun b₁ b₂ ↦ by
    rw [mem_sndPartPB_iff]
    simp [sumMapPB, Option.mem_def]

private lemma sumMapPB_fst_snd_of_no_cross {A B : Type*} {s : PartialBijection (A ⊕ B)}
    (hlr : ∀ a b, Sum.inr b ∉ s.toPEquiv (Sum.inl a))
    (hrl : ∀ b a, Sum.inl a ∉ s.toPEquiv (Sum.inr b)) :
    sumMapPB (fstPartPB s) (sndPartPB s) = s :=
  PartialBijection.ext_mem_iff fun x y ↦ by
    cases x with
    | inl a =>
      cases y with
      | inl a' =>
        change Option.map Sum.inl ((fstPartPB s).toPEquiv a) = some (Sum.inl a') ↔ _
        simp only [Option.map_eq_some_iff, Sum.inl.injEq, exists_eq_right]
        exact mem_fstPartPB_iff
      | inr b' =>
        change Option.map Sum.inl ((fstPartPB s).toPEquiv a) = some (Sum.inr b') ↔ _
        simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, false_iff]
        exact hlr a b'
    | inr b =>
      cases y with
      | inl a' =>
        change Option.map Sum.inr ((sndPartPB s).toPEquiv b) = some (Sum.inl a') ↔ _
        simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, false_iff]
        exact hrl b a'
      | inr b' =>
        change Option.map Sum.inr ((sndPartPB s).toPEquiv b) = some (Sum.inr b') ↔ _
        simp only [Option.map_eq_some_iff, Sum.inr.injEq, exists_eq_right]
        exact mem_sndPartPB_iff

/-- Semigroup embedding `WithZero (Equiv.Perm A) →ₙ* PartialBijection A`. -/
def Papers.arxiv_2212_01863.ofWithZeroPerm {A : Type*} :
    WithZero (Equiv.Perm A) →ₙ* PartialBijection A where
  toFun := WithZero.recZeroCoe 0 fun σ ↦ ⟨σ.toPEquiv⟩
  map_mul' x y := by
    induction x using WithZero.recZeroCoe with
    | zero => simp
    | coe σ₁ =>
      induction y using WithZero.recZeroCoe with
      | zero => simp
      | coe σ₂ =>
        rw [← WithZero.coe_mul, WithZero.recZeroCoe_coe, WithZero.recZeroCoe_coe,
          WithZero.recZeroCoe_coe]
        rfl

/-- Total permutation extracted from a partial bijection with `dom = Set.univ` and
`ran = Set.univ`. -/
noncomputable def Papers.arxiv_2212_01863.equivOfDomRanUniv {A : Type*}
    (f : PartialBijection A) (hdom : f.dom = Set.univ) (hran : f.ran = Set.univ) :
    Equiv.Perm A where
  toFun a := (f.toPEquiv a).get (by
    have ha : a ∈ f.dom := hdom ▸ Set.mem_univ a
    exact ha)
  invFun b := (f.toPEquiv.symm b).get (by
    have hb : b ∈ f.ran := hran ▸ Set.mem_univ b
    exact hb)
  left_inv a := by
    have ha : (f.toPEquiv a).isSome := by
      have hm : a ∈ f.dom := hdom ▸ Set.mem_univ a
      exact hm
    have hsymm : f.toPEquiv.symm ((f.toPEquiv a).get ha) = some a :=
      (f.toPEquiv.eq_some_iff).mpr (Option.some_get ha).symm
    have hb : (f.toPEquiv.symm ((f.toPEquiv a).get ha)).isSome := by
      rw [hsymm]; rfl
    exact Option.some.inj ((Option.some_get hb).trans hsymm)
  right_inv b := by
    have hb : (f.toPEquiv.symm b).isSome := by
      have hm : b ∈ f.ran := hran ▸ Set.mem_univ b
      exact hm
    have hfwd : f.toPEquiv ((f.toPEquiv.symm b).get hb) = some b :=
      (f.toPEquiv.eq_some_iff).mp (Option.some_get hb).symm
    have ha : (f.toPEquiv ((f.toPEquiv.symm b).get hb)).isSome := by
      rw [hfwd]; rfl
    exact Option.some.inj ((Option.some_get ha).trans hfwd)

private lemma toPEquiv_equivOfDomRanUniv {A : Type*} (f : PartialBijection A)
    (hdom : f.dom = Set.univ) (hran : f.ran = Set.univ) :
    (equivOfDomRanUniv f hdom hran).toPEquiv = f.toPEquiv :=
  PEquiv.ext fun a ↦ by
    simp only [Equiv.toPEquiv_apply, equivOfDomRanUniv, Equiv.coe_fn_mk]
    exact Option.some_get _

/-- Inverse map from a partial bijection equal to `0` or a total permutation to
`WithZero (Equiv.Perm A)`. -/
noncomputable def Papers.arxiv_2212_01863.toWithZeroPerm {A : Type*} (f : PartialBijection A)
    (hf : f = 0 ∨ (f.dom = Set.univ ∧ f.ran = Set.univ)) : WithZero (Equiv.Perm A) :=
  have := Classical.propDecidable (f = 0)
  if h0 : f = 0 then 0
  else WithZero.coe (equivOfDomRanUniv f (hf.resolve_left h0).1 (hf.resolve_left h0).2)

private lemma ofWithZeroPerm_ne_zero_of_coe {A : Type*} [Nonempty A] (σ : Equiv.Perm A) :
    ofWithZeroPerm (σ : WithZero (Equiv.Perm A)) ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  intro h
  have hmem := congrArg (fun g : PartialBijection A ↦ g.toPEquiv a) h
  simp [ofWithZeroPerm] at hmem

private lemma ofWithZeroPerm_dom_ran_or_zero {A : Type*} (x : WithZero (Equiv.Perm A)) :
    ofWithZeroPerm x = 0 ∨
      ((ofWithZeroPerm x).dom = Set.univ ∧ (ofWithZeroPerm x).ran = Set.univ) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact Or.inl rfl
  | coe σ =>
    refine Or.inr ⟨Set.ext fun a ↦ ?_, Set.ext fun b ↦ ?_⟩
    · simp [ofWithZeroPerm, Option.mem_def]
    · simp only [ofWithZeroPerm, PartialBijection.mem_ran_iff, Option.mem_def,
        Set.mem_univ, iff_true]
      exact ⟨σ.symm b, congrArg some (σ.apply_symm_apply b)⟩

private lemma toWithZeroPerm_ofWithZeroPerm {A : Type*} [Nonempty A]
    (x : WithZero (Equiv.Perm A)) :
    toWithZeroPerm (ofWithZeroPerm x) (ofWithZeroPerm_dom_ran_or_zero x) = x := by
  classical
  dsimp only [toWithZeroPerm]
  induction x using WithZero.recZeroCoe with
  | zero =>
    have h0 : ofWithZeroPerm (0 : WithZero (Equiv.Perm A)) = 0 := rfl
    simp [h0]
  | coe σ =>
    have hne : ofWithZeroPerm (σ : WithZero (Equiv.Perm A)) ≠ 0 :=
      ofWithZeroPerm_ne_zero_of_coe σ
    split_ifs with h0
    · exact absurd h0 hne
    · rw [WithZero.coe_inj]
      ext a
      have hpeq := congrArg (fun p : A ≃. A ↦ p a)
        (toPEquiv_equivOfDomRanUniv (ofWithZeroPerm (σ : WithZero (Equiv.Perm A)))
          ((ofWithZeroPerm_dom_ran_or_zero (σ : WithZero (Equiv.Perm A))).resolve_left h0).1
          ((ofWithZeroPerm_dom_ran_or_zero (σ : WithZero (Equiv.Perm A))).resolve_left h0).2)
      exact Option.some.inj hpeq

private lemma ofWithZeroPerm_toWithZeroPerm {A : Type*} (f : PartialBijection A)
    (hf : f = 0 ∨ (f.dom = Set.univ ∧ f.ran = Set.univ)) :
    ofWithZeroPerm (toWithZeroPerm f hf) = f := by
  classical
  dsimp only [toWithZeroPerm]
  split_ifs with h0
  · exact h0.symm
  · simp only [ofWithZeroPerm]
    exact PartialBijection.ext (toPEquiv_equivOfDomRanUniv f _ _)

/-- Membership of `sumMapPB (ofWithZeroPerm x) g` in the block-diagonal inverse subsemigroup on
`A ⊕ B`. -/
theorem Papers.arxiv_2212_01863.sumMapPB_mem_inl_subsemigroup {A B : Type*} [Nonempty A]
    (x : WithZero (Equiv.Perm A)) (g : PartialBijection B) :
    let hΦ : IsIdempotentFamily
        ({PartialBijection.partialId (Set.range (Sum.inl : A → A ⊕ B))} :
          Set (PartialBijection (A ⊕ B))) :=
      ⟨by rintro _ rfl; exact PartialBijection.partialId_mem_idempotents _,
        by rintro _ rfl
           obtain ⟨a₀⟩ := ‹Nonempty A›
           exact mt PartialBijection.partialId_eq_zero_iff.mp
             (Set.Nonempty.ne_empty ⟨Sum.inl a₀, a₀, rfl⟩),
        by rintro _ rfl _ rfl
           exact AreEquivalentIdempotents.refl_of_mem_idempotents
             (PartialBijection.partialId_mem_idempotents _)⟩
    sumMapPB (ofWithZeroPerm x) g ∈
      idempotentSubsemigroup {PartialBijection.partialId (Set.range Sum.inl)} hΦ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hY : (Set.range (Sum.inl : A → A ⊕ B)).Nonempty := ⟨Sum.inl a₀, a₀, rfl⟩
  rw [mem_idempotentSubsemigroup_singleton_partialId_iff hY]
  induction x using WithZero.recZeroCoe with
  | zero =>
    refine Or.inr ⟨Set.disjoint_right.mpr ?_, Set.disjoint_right.mpr ?_⟩
    · intro x hx
      rw [PartialBijection.mem_dom_iff]
      rintro ⟨y, hy⟩
      rcases hx with ⟨a, rfl⟩
      simp [ofWithZeroPerm, sumMapPB, Option.mem_def] at hy
    · intro x hx
      rw [PartialBijection.mem_ran_iff]
      rintro ⟨w, hw⟩
      rcases hx with ⟨a, rfl⟩
      cases w <;> simp [ofWithZeroPerm, sumMapPB, Option.mem_def] at hw
  | coe σ =>
    have hmem_apply : ∀ a : A, Sum.inl (σ a) ∈
        (sumMapPB (ofWithZeroPerm (σ : WithZero (Equiv.Perm A))) g).toPEquiv (Sum.inl a) := by
      intro a
      change Option.map Sum.inl (σ.toPEquiv a) = some (Sum.inl (σ a))
      simp
    refine Or.inl ⟨?_, ?_, Set.ext fun y ↦ ?_⟩
    · rintro x ⟨a, ha⟩
      subst ha
      exact PartialBijection.mem_dom_iff.mpr ⟨Sum.inl (σ a), hmem_apply a⟩
    · rintro x ⟨a, ha⟩
      subst ha
      refine PartialBijection.mem_ran_iff.mpr ⟨Sum.inl (σ.symm a), ?_⟩
      simpa only [Equiv.apply_symm_apply] using hmem_apply (σ.symm a)
    · simp only [PartialBijection.mem_image_iff, Set.mem_range]
      constructor
      · rintro ⟨x, ⟨a, ha⟩, hy⟩
        subst ha
        exact ⟨σ a, Option.some.inj ((hmem_apply a).symm.trans hy)⟩
      · rintro ⟨a, hy⟩
        subst hy
        exact ⟨Sum.inl (σ.symm a), ⟨σ.symm a, rfl⟩,
          by simpa only [Equiv.apply_symm_apply] using hmem_apply (σ.symm a)⟩

private lemma decompose_of_mem_inl_subsemigroup {A B : Type*}
    {s : PartialBijection (A ⊕ B)}
    (hs : (Set.range (Sum.inl : A → A ⊕ B) ⊆ s.dom ∧
        Set.range (Sum.inl : A → A ⊕ B) ⊆ s.ran ∧
        s.image (Set.range (Sum.inl : A → A ⊕ B)) = Set.range (Sum.inl : A → A ⊕ B)) ∨
      (Disjoint s.dom (Set.range (Sum.inl : A → A ⊕ B)) ∧
        Disjoint s.ran (Set.range (Sum.inl : A → A ⊕ B)))) :
    (∀ a b, Sum.inr b ∉ s.toPEquiv (Sum.inl a)) ∧
      (∀ b a, Sum.inl a ∉ s.toPEquiv (Sum.inr b)) ∧
      (fstPartPB s = 0 ∨ ((fstPartPB s).dom = Set.univ ∧ (fstPartPB s).ran = Set.univ)) := by
  rcases hs with ⟨hdom, hran, himg⟩ | ⟨hdisj_dom, hdisj_ran⟩
  · have hlr : ∀ a b, Sum.inr b ∉ s.toPEquiv (Sum.inl a) := fun a b h ↦ by
      have hmem : Sum.inr b ∈ s.image (Set.range Sum.inl) := ⟨Sum.inl a, ⟨a, rfl⟩, h⟩
      rw [himg] at hmem
      rcases hmem with ⟨_, ⟨⟩⟩
    have hrl : ∀ b a, Sum.inl a ∉ s.toPEquiv (Sum.inr b) := fun b a h ↦ by
      have hmem : Sum.inl a ∈ s.image (Set.range Sum.inl) := himg.symm ▸ ⟨a, rfl⟩
      rcases hmem with ⟨_, ⟨a', rfl⟩, ha'⟩
      exact Sum.inl_ne_inr (s.toPEquiv.inj ha' h)
    refine ⟨hlr, hrl, Or.inr ⟨Set.ext fun a ↦ ?_, Set.ext fun a' ↦ ?_⟩⟩
    · simp only [PartialBijection.mem_dom_iff, mem_fstPartPB_iff, Set.mem_univ, iff_true]
      obtain ⟨y, hy⟩ := PartialBijection.mem_dom_iff.mp (hdom ⟨a, rfl⟩)
      cases y with
      | inl a₂ => exact ⟨a₂, hy⟩
      | inr b₂ => exact absurd hy (hlr a b₂)
    · simp only [PartialBijection.mem_ran_iff, mem_fstPartPB_iff, Set.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := PartialBijection.mem_ran_iff.mp (hran ⟨a', rfl⟩)
      cases x with
      | inl a₁ => exact ⟨a₁, hx⟩
      | inr b₁ => exact absurd hx (hrl b₁ a')
  · have hlr : ∀ a y, y ∉ s.toPEquiv (Sum.inl a) := fun a y h ↦
      Set.disjoint_left.mp hdisj_dom (PartialBijection.mem_dom_iff.mpr ⟨y, h⟩) ⟨a, rfl⟩
    have hrl : ∀ x a, Sum.inl a ∉ s.toPEquiv x := fun x a h ↦
      Set.disjoint_left.mp hdisj_ran (PartialBijection.mem_ran_iff.mpr ⟨x, h⟩) ⟨a, rfl⟩
    refine ⟨fun a b ↦ hlr a (Sum.inr b), fun b a ↦ hrl (Sum.inr b) a, Or.inl ?_⟩
    rw [PartialBijection.eq_zero_iff_dom_eq_empty]
    ext a
    simp only [PartialBijection.mem_dom_iff, mem_fstPartPB_iff, Set.mem_empty_iff_false,
      iff_false, not_exists]
    exact fun a' ↦ hlr a (Sum.inl a')

private lemma split_decompose_of_mem_inl {A B : Type*} [Nonempty A]
    (s : PartialBijection (A ⊕ B))
    (hs : s ∈ idempotentSubsemigroup
      {PartialBijection.partialId (Set.range (Sum.inl : A → A ⊕ B))}
      ⟨by rintro _ rfl; exact PartialBijection.partialId_mem_idempotents _,
        by rintro _ rfl
           obtain ⟨a₀⟩ := ‹Nonempty A›
           exact mt PartialBijection.partialId_eq_zero_iff.mp
             (Set.Nonempty.ne_empty ⟨Sum.inl a₀, a₀, rfl⟩),
        by rintro _ rfl _ rfl
           exact AreEquivalentIdempotents.refl_of_mem_idempotents
             (PartialBijection.partialId_mem_idempotents _)⟩) :
    (∀ a b, Sum.inr b ∉ s.toPEquiv (Sum.inl a)) ∧
      (∀ b a, Sum.inl a ∉ s.toPEquiv (Sum.inr b)) ∧
      (fstPartPB s = 0 ∨ ((fstPartPB s).dom = Set.univ ∧ (fstPartPB s).ran = Set.univ)) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hY : (Set.range (Sum.inl : A → A ⊕ B)).Nonempty := ⟨Sum.inl a₀, a₀, rfl⟩
  exact decompose_of_mem_inl_subsemigroup
    ((mem_idempotentSubsemigroup_singleton_partialId_iff hY).mp hs)

/-- If `s` preserves `Set.range Sum.inl`, its first summand restriction is `0` or a total
permutation. -/
theorem Papers.arxiv_2212_01863.fstPartPB_zero_or_univ_of_mem_inl {A B : Type*} [Nonempty A]
    (s : PartialBijection (A ⊕ B))
    (hs : s ∈ idempotentSubsemigroup
      {PartialBijection.partialId (Set.range (Sum.inl : A → A ⊕ B))}
      ⟨by rintro _ rfl; exact PartialBijection.partialId_mem_idempotents _,
        by rintro _ rfl
           obtain ⟨a₀⟩ := ‹Nonempty A›
           exact mt PartialBijection.partialId_eq_zero_iff.mp
             (Set.Nonempty.ne_empty ⟨Sum.inl a₀, a₀, rfl⟩),
        by rintro _ rfl _ rfl
           exact AreEquivalentIdempotents.refl_of_mem_idempotents
             (PartialBijection.partialId_mem_idempotents _)⟩) :
    fstPartPB s = 0 ∨ ((fstPartPB s).dom = Set.univ ∧ (fstPartPB s).ran = Set.univ) :=
  (split_decompose_of_mem_inl s hs).2.2

end SumDecompositionHelpers

/-- Semigroup isomorphism $S_\Phi \simeq^* (\{0\} \cup \Sigma_k) \times
\mathrm{PB}(\mathrm{Fin}(n - k))$ for $\Phi = \{\mathrm{id}_Y\}$ in $\mathrm{PB}(\mathrm{Fin}\,n)$
($0 < k \le n$). -/
noncomputable def Papers.arxiv_2212_01863.example24MulEquiv
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    idempotentSubsemigroup (example24Phi n k) (isIdempotentFamily_example24Phi hk hkn) ≃*
      WithZero (Equiv.Perm (Fin k)) × PartialBijection (Fin (n - k)) := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  have himg_Y : e '' Set.range (Sum.inl : Fin k → Fin k ⊕ Fin (n - k)) = example24Y n k := by
    ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, e, Equiv.trans_apply,
      finSumFinEquiv_apply_left, example24Y, Set.mem_ofPred_eq]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ⟨⟨x.1, hx⟩, ?_⟩⟩
    · subst hi; exact i.2
    · ext; rfl
  let hΦ_sum : IsIdempotentFamily
      ({PartialBijection.partialId (Set.range (Sum.inl : Fin k → Fin k ⊕ Fin (n - k)))} :
        Set (PartialBijection (Fin k ⊕ Fin (n - k)))) :=
    ⟨by rintro _ rfl; exact PartialBijection.partialId_mem_idempotents _,
      by rintro _ rfl
         exact mt PartialBijection.partialId_eq_zero_iff.mp
           (Set.Nonempty.ne_empty ⟨Sum.inl ⟨0, hk⟩, ⟨0, hk⟩, rfl⟩),
      by rintro _ rfl _ rfl
         exact AreEquivalentIdempotents.refl_of_mem_idempotents
           (PartialBijection.partialId_mem_idempotents _)⟩
  have hcongr_id : PartialBijection.congr e
      (PartialBijection.partialId (Set.range (Sum.inl : Fin k → Fin k ⊕ Fin (n - k)))) =
      example24Id n k := by
    rw [PartialBijection.congr_partialId]
    exact congrArg PartialBijection.partialId himg_Y
  have hcongr_mem : ∀ u : PartialBijection (Fin k ⊕ Fin (n - k)),
      u ∈ idempotentSubsemigroup {PartialBijection.partialId (Set.range Sum.inl)} hΦ_sum ↔
        PartialBijection.congr e u ∈
          idempotentSubsemigroup (example24Phi n k) (isIdempotentFamily_example24Phi hk hkn) := by
    intro u
    have hR : ∀ v : PartialBijection (Fin k ⊕ Fin (n - k)),
        v ∈ rightIdealizer
            ({PartialBijection.partialId (Set.range Sum.inl)} :
              Set (PartialBijection (Fin k ⊕ Fin (n - k)))) ↔
          PartialBijection.congr e v ∈ rightIdealizer (example24Phi n k) := by
      intro v
      simp only [mem_rightIdealizer_iff, example24Phi, Set.mem_singleton_iff, forall_eq,
        exists_eq_left]
      let φ := PartialBijection.congr e
      have h0 : PartialBijection.partialId (Set.range Sum.inl) * star v * v = 0 ↔
          example24Id n k * star (φ v) * φ v = 0 := by
        rw [← hcongr_id, ← PartialBijection.congr_star, ← map_mul, ← map_mul,
          ← PartialBijection.congr_zero e]
        exact φ.injective.eq_iff.symm
      have h1 : PartialBijection.partialId (Set.range Sum.inl) * star v * v =
            PartialBijection.partialId (Set.range Sum.inl) ↔
          example24Id n k * star (φ v) * φ v = example24Id n k := by
        rw [← hcongr_id, ← PartialBijection.congr_star, ← map_mul, ← map_mul]
        exact φ.injective.eq_iff.symm
      have h2 : v * PartialBijection.partialId (Set.range Sum.inl) =
            PartialBijection.partialId (Set.range Sum.inl) * v ↔
          φ v * example24Id n k = example24Id n k * φ v := by
        rw [← hcongr_id, ← map_mul, ← map_mul]
        exact φ.injective.eq_iff.symm
      have h3 : PartialBijection.partialId (Set.range Sum.inl) * v * star v =
            PartialBijection.partialId (Set.range Sum.inl) ↔
          example24Id n k * φ v * star (φ v) = example24Id n k := by
        rw [← hcongr_id, ← PartialBijection.congr_star, ← map_mul, ← map_mul]
        exact φ.injective.eq_iff.symm
      rw [h0, h1, h2, h3]
    rw [mem_idempotentSubsemigroup_iff, mem_idempotentSubsemigroup_iff, hR u, hR (star u),
      PartialBijection.congr_star]
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine MulEquiv.symm
    { toFun := fun p ↦ ⟨PartialBijection.congr e (sumMapPB (ofWithZeroPerm p.1) p.2),
        (hcongr_mem _).mp (sumMapPB_mem_inl_subsemigroup p.1 p.2)⟩
      invFun := fun s ↦
        let u := (PartialBijection.congr e).symm s.1
        have hu_mem : u ∈
            idempotentSubsemigroup {PartialBijection.partialId (Set.range Sum.inl)} hΦ_sum :=
          (hcongr_mem u).mpr (by
            have hs2 := s.2
            rwa [MulEquiv.apply_symm_apply])
        (toWithZeroPerm (fstPartPB u) (fstPartPB_zero_or_univ_of_mem_inl u hu_mem), sndPartPB u)
      left_inv := fun ⟨x, g⟩ ↦ by
        dsimp only
        simp only [MulEquiv.symm_apply_apply, fstPartPB_sumMapPB, sndPartPB_sumMapPB]
        exact Prod.ext (toWithZeroPerm_ofWithZeroPerm x) rfl
      right_inv := fun s ↦ by
        ext1
        dsimp only
        let u := (PartialBijection.congr e).symm s.1
        have hu_mem : u ∈
            idempotentSubsemigroup {PartialBijection.partialId (Set.range Sum.inl)} hΦ_sum :=
          (hcongr_mem u).mpr (by
            have hs2 := s.2
            rwa [MulEquiv.apply_symm_apply])
        have hdec := split_decompose_of_mem_inl u hu_mem
        change PartialBijection.congr e
          (sumMapPB (ofWithZeroPerm (toWithZeroPerm (fstPartPB u)
            (fstPartPB_zero_or_univ_of_mem_inl u hu_mem))) (sndPartPB u)) = s.1
        rw [ofWithZeroPerm_toWithZeroPerm (fstPartPB u) _,
          sumMapPB_fst_snd_of_no_cross hdec.1 hdec.2.1]
        exact (PartialBijection.congr e).apply_symm_apply s.1
      map_mul' := fun ⟨x₁, g₁⟩ ⟨x₂, g₂⟩ ↦ Subtype.ext <| by
        dsimp only [Prod.fst_mul, Prod.snd_mul, InverseSemigroup.InverseSubsemigroup.coe_mul]
        rw [map_mul ofWithZeroPerm, sumMapPB_mul, map_mul (PartialBijection.congr e)] }

@[simp] lemma Papers.arxiv_2212_01863.example24MulEquiv_zero
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    example24MulEquiv hk hkn 0 = (0, 0) := by
  let ψ := example24MulEquiv hk hkn
  obtain ⟨z, hz⟩ := ψ.surjective (0, 0)
  calc ψ 0 = ψ (0 * z) := by rw [IsZeroAbsorbing.zero_mul]
    _ = ψ 0 * ψ z := map_mul ψ 0 z
    _ = ψ 0 * (0, 0) := by rw [hz]
    _ = ((ψ 0).1 * 0, (ψ 0).2 * 0) := rfl
    _ = (0, 0) := by simp
