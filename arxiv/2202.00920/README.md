# Formalization of `arXiv:2202.00920v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *The complexity of a numerical semigroup*
**Authors:** J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, A. Vigneron-Tenorio (2022)
**Source:** [arXiv:2202.00920](https://arxiv.org/abs/2202.00920) (`arXiv:2202.00920v1`)
**Umbrella module:** `Papers.arxiv_2202_00920` (`Papers/arxiv_2202_00920.lean`)

## Formalization Notes

The notes below record verified typographical and boundary-condition discrepancies in the compiled LaTeX source `main.tex` (`arXiv:2202.00920v1`, *The complexity of a numerical semigroup*, by J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, and A. Vigneron-Tenorio), together with Lean 4 counterexamples on canonical `AddSubmonoid ℕ` / `Digraph` carriers and the sharp statements formalized in `Papers/arxiv_2202_00920/`.

---

### 1. Section 3 Remark (`main.tex`, line 522): Boundary Case $m = 1$ in $S_k = \{0, m, 2m, \dots, km\} \cup \{km + 1, \to\}$

- **Source location:** `main.tex` (`arXiv:2202.00920v1`), Section 3 (Remark 26), line 522.
- **Discrepancy:** The text states that $S_k = \{0, m, 2m, \dots, km\} \cup \{km + 1, \to\}$ with $k, m \in \mathbb{N} \setminus \{0\}$ has $\mathrm{PF}(S_k) = \{(k - 1)m + 1, \dots, km - 1\}$ and complexity $k$. When $m = 1$, $S_k = \mathbb{N}$, so $\mathrm{PF}(S_k) = \{-1\} \neq \emptyset$ and $\mathrm{C}(S_k) = 0 \neq k$ for every $k \ge 1$.
- **Lean 4 counterexample:**
  ```lean
  import Papers.arxiv_2202_00920

  open Papers.arxiv_2202_00920

  example :
      stepMultSubmonoid 1 2 = (⊤ : AddSubmonoid ℕ) ∧
        (stepMultSubmonoid 1 2).pseudoFrobeniusSet = {-1} ∧
        numericalComplexity (stepMultSubmonoid 1 2) = 0 := by
    have heq : stepMultSubmonoid 1 2 = ⊤ := by
      ext n
      simp only [mem_stepMultSubmonoid_iff, AddSubmonoid.mem_top, iff_true]
      by_cases hle : n ≤ 2
      · exact Or.inl ⟨n, hle, by simp⟩
      · exact Or.inr (by omega)
    refine ⟨heq, ?_, ?_⟩
    · rw [heq, AddSubmonoid.pseudoFrobeniusSet_top]
    · rw [heq, numericalComplexity_top]
  ```
- **Formalized statement:** `Papers.arxiv_2202_00920.remark_family_step_mult` (`Papers/arxiv_2202_00920/ComplexityExamples.lean`) assumes `2 ≤ m` and `1 ≤ k`.

---

### 2. Section 3 Remark (`main.tex`, line 528): Missing Sum $10 = 4 + 6$ in $\{0, 4, 6, 2\cdot 4, 3\cdot 4, \dots, k\cdot 4\} \cup \{4k + 1, \to\}$

- **Source location:** `main.tex` (`arXiv:2202.00920v1`), Section 3 (Remark 26), line 528.
- **Discrepancy:** For $k \ge 3$, the set $\{0, 4, 6, 2\cdot 4, 3\cdot 4, \dots, k\cdot 4\} \cup \{4k + 1, \to\}$ contains $4$ and $6$ but omits $4 + 6 = 10$ (since $10$ is not a multiple of $4$ and $10 < 4k + 1$), so it is not closed under addition unless $10$ (and higher sums with $6$) are included.
- **Lean 4 counterexample:**
  ```lean
  import Papers.arxiv_2202_00920

  example :
      let A : Set ℕ := {0, 4, 6, 8, 12} ∪ Set.Ici 13
      4 ∈ A ∧ 6 ∈ A ∧ 4 + 6 ∉ A := by
    intro A
    refine ⟨by simp [A], by simp [A], ?_⟩
    simp [A]
  ```
- **Formalized statement:** `Papers/arxiv_2202_00920/ComplexityExamples.lean` (`Papers.arxiv_2202_00920.remark_four_six_nine_eleven`, `Papers.arxiv_2202_00920.remark_four_six_nine`) proves the chain-length separation for the base semigroup $\langle 4, 6, 9, 11 \rangle = \{0, 4, 6, 8, \to\}$ and $\langle 4, 6, 9 \rangle$.

---

### 3. Section 3 Remark (`main.tex`, line 532): Domain Bound $k \ge 2$, Exclusion of $3k$ from $\mathrm{PF}(S)$, and $S_2 = \{0, k, \to\}$

- **Source location:** `main.tex` (`arXiv:2202.00920v1`), Section 3 (Remark 26), line 532.
- **Discrepancy:** For $S = \{0, 2k, 3k, 4k, \to\}$:
  1. $k \ge 2$ is tacitly required: for $k = 0$, $S = \mathbb{N}$ (with $\mathrm{C}(S) = \mu(\mathrm{PF}, S) = 0$), while for $k = 1$, $S = \{0, 2, 3, 4, \to\} = \langle 2, 3 \rangle \neq \mathbb{N}$ (with $\mathrm{F}(S) = 1$ and $\mathrm{C}(S) = \mu(\mathrm{PF}, S) = 1$).
  2. $\mathrm{PF}(S)$ is printed as $\{k, 2k + 1, \dots, 4k - 1\}$, omitting $\setminus \{3k\}$ even though $3k \in S$ (and $3k \in [2k + 1, 4k - 1]$ for all $k \ge 2$).
  3. $S_2 = S_1 \cup \mathrm{PF}(S_1)$ is printed as $\{0, 5, \to\}$, a typographical slip for $\{0, k, \to\}$ (which coincides with $\{0, 5, \to\}$ only when $k = 5$).
- **Lean 4 counterexample:**
  ```lean
  import Papers.arxiv_2202_00920

  open Papers.arxiv_2202_00920

  example :
      let S := twoThreeFourMultSubmonoid 2
      6 ∈ S ∧ (6 : ℤ) ∉ S.pseudoFrobeniusSet ∧
        iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 2 = ordinarySemigroup 2 := by
    intro S
    have hSne : S ≠ ⊤ := fun htop ↦ by
      have : (1 : ℕ) ∈ S := htop.symm ▸ trivial
      rcases this with h | h | h | h <;> omega
    refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_, ?_⟩
    · intro hpf
      exact (AddSubmonoid.mem_pseudoFrobeniusSet_iff.mp hpf).1 6
        (Or.inr (Or.inr (Or.inl rfl))) rfl
    · have hstep1 := (remark_family_two_three_four_mult (by decide : 2 ≤ 2)).2.2.1
      have hstep1_ne : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 1 ≠ ⊤ := by
        rw [hstep1]
        intro h1
        have : (1 : ℕ) ∈ stepMultSubmonoid 2 2 := h1.symm ▸ trivial
        rcases this with ⟨j, hj, hjeq⟩ | hge <;> omega
      rw [show (2 : ℕ) = 1 + 1 from rfl, iChainSeq_succ_of_ne_top hstep1_ne, hstep1]
      have hstep2_ns := isNumericalSemigroup_stepMultSubmonoid 2 2
      have hstep2_ne : stepMultSubmonoid 2 2 ≠ ⊤ := by
        intro h1
        have : (1 : ℕ) ∈ stepMultSubmonoid 2 2 := h1.symm ▸ trivial
        rcases this with ⟨j, hj, hjeq⟩ | hge <;> omega
      have hpf2 := (remark_family_step_mult (by decide : 2 ≤ 2) (by decide : 1 ≤ 2)).1
      ext n
      rw [mem_unionIntSubset_iff_of_isIPertinentSet hstep2_ns hstep2_ne
        (proposition13_one _ hstep2_ns hstep2_ne).2]
      dsimp only
      rw [mem_stepMultSubmonoid_iff, mem_ordinarySemigroup_iff, hpf2]
      simp only [Set.mem_Icc]
      constructor
      · rintro ((⟨j, _, rfl⟩ | hge) | ⟨hlo, _⟩) <;> omega
      · rintro (rfl | hge)
        · exact Or.inl (Or.inl ⟨0, by decide, by simp⟩)
        · by_cases hlt : n ≤ 4
          · interval_cases n
            · exact Or.inl (Or.inl ⟨1, by decide, by simp⟩)
            · exact Or.inr ⟨by decide, by decide⟩
            · exact Or.inl (Or.inl ⟨2, by decide, by simp⟩)
          · exact Or.inl (Or.inr (by omega))
  ```
- **Formalized statement:** `Papers.arxiv_2202_00920.remark_family_two_three_four_mult` (`Papers/arxiv_2202_00920/ComplexityExamples.lean`) proves the exact formula $\mathrm{PF}(S) = \{k\} \cup ([2k + 1, 4k - 1] \setminus \{3k\})$ and $\mu(\mathrm{PF}, S) = 3 > 2 = \mathrm{C}(S)$ for all $k \ge 2$.

---

### 4. Section 4 (`main.tex`, lines 569–571): Root Out-Degree Zero Condition in Directed In-Trees

- **Source location:** `main.tex` (`arXiv:2202.00920v1`), Section 4, lines 569–571.
- **Discrepancy:** A directed graph $G = (V, E)$ is called a *tree* with root $r$ if for every vertex $v \neq r$ there is a unique directed path from $v$ to $r$, without requiring $r$ to have no outgoing edges. Without `∀ w, ¬ G.Adj r w`, a $2$-cycle $r \leftrightarrow u$ satisfies unique directed paths from every $v \neq r$ to $r$, yet $u \in \mathrm{N}(G, 1)$ and $r$ is a child of $u$, so the recurrence in Proposition 34 ($\mathrm{N}(G, 0) = \{r\}$ and $\mathrm{N}(G, n + 1)$ consists of children of $\mathrm{N}(G, n)$) would place $r \in \mathrm{N}(G, 2)$, contradicting $\mathrm{d}(r) = 0$.
- **Lean 4 counterexample:**
  ```lean
  import Papers.arxiv_2202_00920

  open Papers.arxiv_2202_00920

  example :
      let D : Digraph Bool := { Adj := fun a b ↦ a ≠ b }
      (∀ v : Bool, v ≠ false → ∃! L : List Bool, IsTrailFromTo D L v false) ∧
        D.Adj false true := by
    intro D
    refine ⟨?_, by decide⟩
    intro v hv
    cases v with
    | false => exact absurd rfl hv
    | true =>
      refine ⟨[true, false], ⟨by simp, rfl, rfl, by simp [D], by simp⟩, ?_⟩
      intro L hL
      rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩
      · exact absurd rfl hL.1
      · simp at hL
      · have ha : a = true := Option.some.inj hL.2.1
        have hb : b = false := Option.some.inj hL.2.2.1
        subst ha hb; rfl
      · exfalso
        have hnd := hL.2.2.2.2
        simp only [List.tail_cons, List.zip_cons_cons, List.nodup_cons, List.mem_cons] at hnd
        have hc1 := List.isChain_cons_cons.mp hL.2.2.2.1
        have hc2 := List.isChain_cons_cons.mp hc1.2
        rcases xs with _ | ⟨d, ys⟩
        · cases a <;> cases b <;> cases c <;> simp_all [D]
        · cases a <;> cases b <;> cases c <;> cases d <;> simp_all [D]
  ```
- **Formalized statement:** `Papers.arxiv_2202_00920.IsRootedInTree` (`Papers/arxiv_2202_00920/RootedInTree.lean`) requires `D.IsSink r` alongside unique directed trails from every vertex to `r`.

---

### 5. Section 4 (`main.tex`, line 573): Domain of $G(m)$ Printed as $m \in \{0, 1\}$

- **Source location:** `main.tex` (`arXiv:2202.00920v1`), Section 4, line 573.
- **Discrepancy:** Line 573 reads *"If $m \in \{0, 1\}$, then we define the graph $G(m)$ as follows..."*, a typographical inversion of $m \in \mathbb{N} \setminus \{0, 1\}$ (`2 ≤ m`), matching lines 538, 553, 577, 584, 641, and 665 (note also that $\mathcal{L}_0 = \emptyset$ and $\mathcal{L}_1 = \{\mathbb{N}\}$).
- **Formalized statement:** `Papers.arxiv_2202_00920.multiplicityDigraph` and `Papers.arxiv_2202_00920.corollary28_isRootedInTree` (`Papers/arxiv_2202_00920/MultiplicityComplexityTree.lean`) formalize $G(m)$ for `2 ≤ m`.

---

### 6. Section 4, Proposition 32 (`main.tex`, line 641): Typographical Symbol $G(S)$ for $\mathrm{C}(S)$

- **Source location:** `main.tex` (`arXiv:2202.00920v1`), Section 4, Proposition 32, line 641.
- **Discrepancy:** The statement prints $G(S) = d(S) + 1$ in place of $\mathrm{C}(S) = d(S) + 1$ ($G(m)$ denotes the multiplicity tree, whereas $\mathrm{C}(S)$ denotes complexity).
- **Formalized statement:** `Papers.arxiv_2202_00920.proposition32_numericalComplexity_eq_treeDepth_add_one` (`Papers/arxiv_2202_00920/MultiplicityComplexityTree.lean`) proves `numericalComplexity S.1 = treeDepth (multiplicityDigraph m) (multiplicityRoot hm) S + 1`.

---

### 7. Section 4, Lemma 36 (`main.tex`, line 706): Properness Hypothesis $S \neq \mathbb{N}$

- **Source location:** `main.tex` (`arXiv:2202.00920v1`), Section 4, Lemma 36, line 706.
- **Discrepancy:** Lemma 36 states that for every numerical semigroup $S$, $T = (\{\mathrm{m}(S)\} + S) \cup \{0\}$ satisfies $\mathrm{F}(T) = \mathrm{F}(S) + \mathrm{m}(S)$ and $\mathrm{C}(T) = \mathrm{C}(S) + 1$, omitting the standing hypothesis $S \neq \mathbb{N}$. For $S = \mathbb{N}$ (`⊤`), $\mathrm{m}(\mathbb{N}) = 1$ and $T = (\{1\} + \mathbb{N}) \cup \{0\} = \mathbb{N}$, so $\mathrm{F}(T) = -1 \neq 0 = \mathrm{F}(\mathbb{N}) + \mathrm{m}(\mathbb{N})$ and $\mathrm{C}(T) = 0 \neq 1 = \mathrm{C}(\mathbb{N}) + 1$.
- **Lean 4 counterexample:**
  ```lean
  import Papers.arxiv_2202_00920

  open Papers.arxiv_2202_00920

  example :
      let S : AddSubmonoid ℕ := ⊤
      let T := shiftMultiplicity S
      T = ⊤ ∧
        T.numericalFrobenius ≠ S.numericalFrobenius + (S.numericalMultiplicity : ℤ) ∧
        numericalComplexity T ≠ numericalComplexity S + 1 := by
    intro S T
    have hm1 : S.numericalMultiplicity = 1 :=
      le_antisymm (AddSubmonoid.numericalMultiplicity_le trivial (by omega))
        (AddSubmonoid.numericalMultiplicity_pos AddSubmonoid.isNumericalSemigroup_top)
    refine ⟨shiftMultiplicity_top, ?_, ?_⟩
    · dsimp only [T, S]
      rw [shiftMultiplicity_top, AddSubmonoid.numericalFrobenius_top, hm1]
      omega
    · dsimp only [T, S]
      rw [shiftMultiplicity_top, numericalComplexity_top]
      omega
  ```
- **Formalized statement:** `Papers.arxiv_2202_00920.lemmaA_shiftMultiplicity` (`Papers/arxiv_2202_00920/MultiplicityComplexityEnumeration.lean`) includes `hSne : S ≠ ⊤`.

---

### 8. Section 4, Corollary 38 (`main.tex`, lines 718–720): Boundary Case $m = 1, c = 0$

- **Source location:** `main.tex` (`arXiv:2202.00920v1`), Section 4, Corollary 38, lines 718–720.
- **Discrepancy:** Corollary 38 states that for all $c \in \mathbb{N}$ and $m \in \mathbb{N} \setminus \{0\}$, $|\{S \in \mathcal{L}_m \mid \mathrm{C}(S) = c\}| \le |\{S \in \mathcal{L}_m \mid \mathrm{C}(S) = c + 1\}|$. At $m = 1$ and $c = 0$, $\mathcal{L}_1 = \{\mathbb{N}\}$ with $\mathrm{C}(\mathbb{N}) = 0$, so $|\{S \in \mathcal{L}_1 \mid \mathrm{C}(S) = 0\}| = 1 > 0 = |\{S \in \mathcal{L}_1 \mid \mathrm{C}(S) = 1\}|$.
- **Lean 4 counterexample:**
  ```lean
  import Papers.arxiv_2202_00920

  open Papers.arxiv_2202_00920

  example :
      Nat.card
          {S : AddSubmonoid ℕ |
            S ∈ fixedMultiplicitySemigroups 1 ∧ numericalComplexity S = 1} <
        Nat.card
          {S : AddSubmonoid ℕ |
            S ∈ fixedMultiplicitySemigroups 1 ∧ numericalComplexity S = 0} := by
    have h0 :
        {S : AddSubmonoid ℕ |
          S ∈ fixedMultiplicitySemigroups 1 ∧ numericalComplexity S = 0} = {⊤} := by
      ext S
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff,
        mem_fixedMultiplicitySemigroups_iff]
      constructor
      · rintro ⟨⟨hS, hm1⟩, _⟩
        have h1 : (1 : ℕ) ∈ S := hm1 ▸ AddSubmonoid.numericalMultiplicity_mem hS
        exact eq_top_iff.mpr fun k _ ↦ by simpa using S.nsmul_mem h1 k
      · rintro rfl
        have hm1 : (⊤ : AddSubmonoid ℕ).numericalMultiplicity = 1 :=
          le_antisymm (AddSubmonoid.numericalMultiplicity_le trivial (by omega))
            (AddSubmonoid.numericalMultiplicity_pos AddSubmonoid.isNumericalSemigroup_top)
        exact ⟨⟨AddSubmonoid.isNumericalSemigroup_top, hm1⟩,
          numericalComplexity_top⟩
    have h1 :
        {S : AddSubmonoid ℕ |
          S ∈ fixedMultiplicitySemigroups 1 ∧ numericalComplexity S = 1} = ∅ := by
      ext S
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and,
        mem_fixedMultiplicitySemigroups_iff]
      rintro ⟨hS, hm1⟩ hC1
      have h1_mem : (1 : ℕ) ∈ S := hm1 ▸ AddSubmonoid.numericalMultiplicity_mem hS
      have htop : S = ⊤ := eq_top_iff.mpr fun k _ ↦ by simpa using S.nsmul_mem h1_mem k
      rw [htop, numericalComplexity_top] at hC1
      omega
    rw [h0, h1]
    simp
  ```
- **Formalized statement:** `Papers.arxiv_2202_00920.corollaryC_card_le` (`Papers/arxiv_2202_00920/MultiplicityComplexityEnumeration.lean`) assumes `hm : 2 ≤ m`.

## Source & Attribution

- **Title**: *The complexity of a numerical semigroup*
- **Author(s)**: J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, A. Vigneron-Tenorio
- **Source**: [https://arxiv.org/abs/2202.00920](https://arxiv.org/abs/2202.00920) (`arXiv:2202.00920v1`, 2022-02-02)
- **Copyright**: Copyright © 2022 J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, and A. Vigneron-Tenorio (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2202_00920.lean` and `Papers/arxiv_2202_00920/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, algorithms, examples, lemmas, propositions, theorems, and corollaries were translated into Lean 4 declarations inside `namespace Papers.arxiv_2202_00920` with machine-checked proofs (and verified source discrepancies recorded in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2202.00920v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), modeling numerical semigroups directly on canonical additive submonoids `S : AddSubmonoid ℕ` satisfying `S.IsNumericalSemigroup` and directed trees directly via `Digraph`.

## Build

```bash
lake build
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `Papers/arxiv_2202_00920/RootedInTree.lean` | Directed trails (`IsTrailFromTo`), rooted in-trees (`IsRootedInTree`) and equivalence with `Digraph.reverse.IsRootedTree`, vertex depth (`treeDepth`), level sets $\mathrm{N}(G, n)$ (`treeLevel`), and recursive level characterization (`proposition34_treeLevel_zero`, `proposition34_treeLevel_succ`). |
| `Papers/arxiv_2202_00920/IdealExtensions.lean` | Minimal generating sets, embedding dimension, semigroup ideals, $I(\Delta)$-semigroups, ideal extensions $\mathcal{J}(\Delta)$ and $\mathcal{J}(\mathscr{F})$, Kunz-order / Apéry-set characterization of $\mathrm{PF}(S)$ and $t(S) \le m(S) - 1$, and $i(S)$-pertinent sets (Introduction and Section 1). |
| `Papers/arxiv_2202_00920/IdealExtensionsExamples.lean` | Constructive ideal-extension enumeration algorithm (Algorithm 1) and worked examples for $S = \langle 5, 6, 8, 9, 12 \rangle$ (Examples 7 and 10) plus boundary witnesses on `⊤` and `⊥`. |
| `Papers/arxiv_2202_00920/ComplexityChains.lean` | Iterated ideal-extension families $\mathcal{J}^k(\mathbb{N})$, $i$-chains, $i$-pertinent maps $\theta$ and chain lengths $\mu(\theta, S)$, numerical complexity $\mathrm{C}(S)$, characterizations of complexity $1$ (ordinary), complexity $2$ (elementary), and general complexity $\mathrm{C}(S) = \lfloor \mathrm{F}(S)/\mathrm{m}(S) \rfloor + 1$, and the canonical $\gamma(S)$ map (Sections 2–3). |
| `Papers/arxiv_2202_00920/ComplexityExamples.lean` | Worked examples (`⟨5, 7⟩`, `⟨4, 6, 9, 11⟩`, `⟨5, 7, 9, 11, 13⟩`, `⟨4, 6, 9⟩`) and the parametric Section 3 Remark families (Examples 22, 25, and Remark 26). |
| `Papers/arxiv_2202_00920/MultiplicityComplexityTree.lean` | Fixed-multiplicity family $\mathcal{L}_m$, stabilized $\gamma$-step sequence, tree $G(m)$ on $\mathcal{L}_m$ for $m \ge 2$, characterization of complexity levels via root-path lengths, child characterization in $G(m)$ via minimal generators above $(\lfloor \mathrm{F}(T)/\mathrm{m}(T) \rfloor + 1)m$, and $\mathrm{C}(S) = d(S) + 1$. |
| `Papers/arxiv_2202_00920/MultiplicityComplexityEnumeration.lean` | Complete structure of $G(2)$ (Example 30), recursive child-expansion algorithm computing $\{S \in \mathcal{L}_m \mid \mathrm{C}(S) = c\}$ and proving its finiteness (Algorithm 2), and the multiplicity-preserving shift $(\{\mathrm{m}(S)\} + S) \cup \{0\}$ (Lemma 36, Proposition 37, Corollary 38). |
| `Papers/arxiv_2202_00920/MultiplicityComplexityExamples.lean` | Computable membership decision procedure (`inGenFuel`, `inGenList`) and explicit levels of $G(3)$ for complexities $1, 2, 3, 4$ (Examples 31, 33, and 35). |
| `Papers/arxiv_2202_00920.lean` | Umbrella module re-exporting all eight paper submodules. |
| `## Formalization Notes` | Verified typographical and boundary-condition notes for `arXiv:2202.00920v1`. |

## Paper-to-Lean Correspondence

All paper declarations below live inside `namespace Papers.arxiv_2202_00920`.

| Paper item (`arXiv:2202.00920v1`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Minimal generators, embedding dimension, ideals, $I(\Delta)$-semigroups, $\mathcal{J}(\Delta)$, $\mathcal{J}(\mathscr{F})$ | `IsMinimalGeneratingSet`, `embeddingDim`, `IsSemigroupIdeal`, `IsISemigroup`, `IsIdealExtension`, `idealExtensions`, `idealExtensionsFamily`, `idealExtensionsOf` | Introduction & Section 1 (`IdealExtensions`). |
| Proposition 1 | `proposition1_type_le_multiplicity_sub_one` | $t(S) \le \mathrm{m}(S) - 1$ for proper numerical semigroups $S \neq \top$. |
| Proposition 2 | `proposition2_isNumericalSemigroup_unionPseudoFrobenius` | $S \cup \mathrm{PF}(S)$ is a numerical semigroup. |
| Theorem 3 | `theorem3_isIdealExtension_iff_forall`, `theorem3_isIdealExtension_iff` | $\Delta \in \mathcal{J}(S) \iff S \subseteq \Delta \subseteq S \cup \mathrm{PF}(S)$. |
| Corollary 4 | `finite_idealExtensionsOf`, `corollary4_card_idealExtensionsOf_le` | Finiteness of $\mathcal{J}(S)$ and $|\mathcal{J}(S)| \le 2^{t(S)}$. |
| Propositions 5 & 6 | `proposition5_aperySet`, `proposition6_pseudoFrobenius_eq_maximals_aperySet` | Apéry set decomposition and $\mathrm{PF}(S) = \max_{\le_S}(\mathrm{Ap}(S, x) \setminus \{0\})$. |
| Example 7 | `example7_aperySet_and_pseudoFrobenius` | Explicit Apéry set and $\mathrm{PF}(S) = \{3, 4, 7\}$ for $S = \langle 5, 6, 8, 9, 12 \rangle$ (`IdealExtensionsExamples`). |
| Proposition 8 & Corollary 9 | `IsIPertinentSet`, `proposition8_isNumericalSemigroup_union_iff`, `proposition8_isIPertinentSet_iff`, `corollary9_idealExtensionsOf_eq` | Bijection between $i(S)$-pertinent subsets of $\mathrm{PF}(S)$ and $\mathcal{J}(S)$. |
| Algorithm 1 & Example 10 | `idealExtensionsAlg`, `mem_idealExtensionsAlg_iff`, `example10_idealExtensionsOf_eq_closures`, `example10_image_minimalGenerators` | Constructive enumeration of $\mathcal{J}(S)$ and all $7$ ideal extensions of $\langle 5, 6, 8, 9, 12 \rangle$ (`IdealExtensionsExamples`). |
| Proposition 11 | `iterIdealExtensions`, `IsIChain`, `proposition12_mem_iterIdealExtensions_iff` | $S \in \mathcal{J}^k(\mathbb{N}) \iff$ existence of an $i$-chain of length $k$ from $S$ to $\mathbb{N}$. |
| Proposition 12 | `IsIPertinentMap`, `proposition13_one`–`six` | Six canonical $i$-pertinent maps on $\mathcal{L} \setminus \{\mathbb{N}\}$. |
| Theorem 13 & Corollary 14 | `iChainSeq`, `muChain`, `theorem14_exists_strictMono_iChainSeq`, `corollary15_exists_mem_iterIdealExtensions` | Strict ascent of $\theta$-generated $i$-chains to $\mathbb{N}$ in $\mu(\theta, S)$ steps. |
| Proposition 15 & Corollary 16 | `numericalComplexity`, `proposition16_numericalComplexity_eq_sInf_iChain`, `corollary17_numericalComplexity_le_muChain` | Complexity $\mathrm{C}(S)$ equals the minimum $i$-chain length and satisfies $\mathrm{C}(S) \le \mu(\theta, S)$. |
| Proposition 17, Lemma 18, Proposition 19 | `IsOrdinaryNumerical`, `proposition18_numericalComplexity_eq_one_iff`, `IsElementaryNumerical`, `elementarySubmonoid`, `lemma19_isElementaryNumerical_and_not_ordinary_iff`, `proposition20_numericalComplexity_eq_two_iff` | Characterizations of $\mathrm{C}(S) = 1$ (ordinary) and $\mathrm{C}(S) = 2$ (elementary non-ordinary). |
| Theorem 20 & Corollary 21 | `theorem21_numericalComplexity_eq_iff`, `corollary22_numericalComplexity_eq_floor_add_one` | $\mathrm{C}(S) = k \iff (k-1)\mathrm{m}(S) < \mathrm{F}(S) < k\mathrm{m}(S)$, and $\mathrm{C}(S) = \lfloor \mathrm{F}(S)/\mathrm{m}(S) \rfloor + 1$. |
| Example 22, Proposition 23, Corollary 24, Example 25 | `example23_closure_five_seven`, `gammaSet`, `isIPertinentMap_gammaSet`, `proposition24_gammaSet_step`, `corollary25_numericalComplexity_eq_muChain_gammaSet`, `example25_gamma_chain_five_seven` | Explicit formula $\mathrm{C}(\langle 5, 7 \rangle) = 5$, $i$-pertinent map $\gamma(S)$, and $\mathrm{C}(S) = \mu(\gamma, S)$. |
| Remark 26 (Section 3) | `remark_four_six_nine_eleven`, `remark_five_seven_nine_eleven_thirteen`, `stepMultSubmonoid`, `remark_family_step_mult`, `twoThreeFourMultSubmonoid`, `remark_family_two_three_four_mult` | Separation between $\mathrm{C}(S)$ and $\mu(\mathrm{PF}, S)$ on $\langle 4, 6, 9, 11 \rangle$, $\langle 5, 7, 9, 11, 13 \rangle$, and parametric families (`ComplexityExamples`). |
| Corollary 27 | `ordinarySemigroup`, `fixedMultiplicitySemigroups`, `gammaStepSeq`, `corollary27_gammaStepSeq` | Stabilized $\gamma$-step chain $S = S_0 \subsetneq \dots \subsetneq S_{\mathrm{C}(S)-1} = \{0, m, \to\}$ in $\mathcal{L}_m$. |
| Corollary 28 | `IsRootedInTree`, `multiplicityDigraph`, `multiplicityRoot`, `corollary28_isRootedInTree`, `corollary28_reverse_isRootedTree`, `corollary28_complexity_eq_set_path_length`, `corollary28_complexity_eq_set_path_length_sub_one` | Rooted in-tree structure of $G(m)$ ($m \ge 2$) and characterization of $\{S \in \mathcal{L}_m \mid \mathrm{C}(S) = k\}$ by root-path length $k - 1$. |
| Proposition 29 | `eraseGeneratorsSubmonoid`, `childrenThreshold`, `proposition29_children_eq` | Children of $T$ in $G(m)$ are $T \setminus A$ for $\emptyset \neq A \subseteq \{x \in \mathrm{msg}(T) \mid (\lfloor \mathrm{F}(T)/\mathrm{m}(T) \rfloor + 1)m < x\}$. |
| Example 30 | `example30_two_mul_add_one`, `example30_children_eq`, `example30_treeLevel`, `example30_fixedMultiplicitySemigroups_two` | Complete classification of $G(2)$ as $\{\langle 2, 2k+1 \rangle \mid k \ge 1\}$ with $\mathrm{C}(\langle 2, 2k+1 \rangle) = k$. |
| Examples 31, 33, 35 | `example31_treeLevel_zero`–`three`, `example33_level_two`, `example36_algorithm_trace` | Levels $\mathrm{N}(G(3), n)$ for $n = 0, 1, 2, 3$ and full trace of Algorithm 2 for $(m, c) = (3, 4)$ (`MultiplicityComplexityExamples`). |
| Proposition 32 & Proposition 34 | `proposition32_numericalComplexity_eq_treeDepth_add_one`, `proposition34_treeLevel_zero`, `proposition34_treeLevel_succ` | $\mathrm{C}(S) = d(S) + 1$ on $G(m)$ and recursive level sets $\mathrm{N}(G, n)$. |
| Algorithm 2 | `childrenFinset`, `fixedMultComplexityLevelAlg`, `fixedMultComplexityAlg`, `algorithm35_coe_fixedMultComplexityAlg_eq`, `finite_fixedMultiplicity_complexity` | Finite recursive computation and finiteness of $\{S \in \mathcal{L}_m \mid \mathrm{C}(S) = c\}$. |
| Lemma 36, Proposition 37, Corollary 38 | `shiftMultiplicity`, `lemmaA_shiftMultiplicity`, `propositionB_mapsTo_shiftMultiplicity`, `propositionB_injOn_shiftMultiplicity`, `corollaryC_card_le` | Multiplicity-preserving injection $S \mapsto (\{\mathrm{m}(S)\} + S) \cup \{0\}$ from complexity $c$ to $c + 1$ in $\mathcal{L}_m$ ($m \ge 2$). |
