module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Michał Lipiński, Marian
   Mrozek, Ryan Slechta, "Tracking Dynamical Features via Continuation and Persistence",
   arXiv:2203.05727, https://arxiv.org/abs/2203.05727v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.OrientedPath
public import Papers.arxiv_2203_05727.HomologyInvariance

/-!
# Relative Zigzag Filtrations, Conley Index Well-Definedness, and Persistence Modules

This module formalizes the zigzag filtration constructions and Conley index invariance from
Sections 4.1 and 5.2 of Dey, Lipiński, Mrozek, and Slechta (`arXiv:2203.05727`):

- **Relative zigzag filtrations (`ZigzagFiltration`)**: sequences $\{(A_i, B_i)\}_{i=0}^N$ of
  closed subcomplex pairs with adjacent forward/backward inclusions along an orientation vector
  `dir : Fin N → Bool`, together with concatenation (`ZigzagFiltration.append`), reversal
  (`ZigzagFiltration.reverse`), and length reindexing (`ZigzagFiltration.reindex`).
- **Equation (`\ref{eqn:continuation-filtration}`) (`indexPairZigzagFiltration`)**: the 3-step
  zigzag filtration $(\mathrm{cl}(S), \mathrm{mo}(S)) \subseteq (\mathrm{pf}_{\mathcal{V}}(
  \mathrm{cl}(S), P), \mathrm{pf}_{\mathcal{V}}(\mathrm{mo}(S), P)) \supseteq (P \cap
  \mathrm{pf}_{\mathcal{V}}(\mathrm{cl}(S), P), E \cap \mathrm{pf}_{\mathcal{V}}(\mathrm{mo}(S),
  P)) \subseteq (P, E)$ connecting the minimal index pair to an arbitrary index pair $(P, E)$ of
  $S$, together with the proof that every stage is an index pair for $S$ and every step induces
  an isomorphism on relative homology (`indexPairZigzagFiltration_isIndexPair`,
  `indexPairZigzagFiltration_step_isIso`).
- **Theorem 6 (`4continuation.tex`, citing `[LKMW2020, Theorem 5.16]`)**: any two index pairs
  $(P, E)$ and $(P', E')$ for the same isolated invariant set $S$ have isomorphic Conley indices
  $H_k(P, E; \mathbb{F}) \simeq_{\mathbb{F}} H_k(P', E'; \mathbb{F})$ in every degree $k \ge 0$
  (`nonempty_conleyIndex_linearEquiv`).
- **Equation (`\ref{eqn:resulting_continuation}`) (`continuationZigzagFiltration`)**: the $6n$-step
  zigzag filtration associated with a connecting sequence of index pairs
  $\{(P_i, E_i)\}_{i=0}^n$, and realization of the $k$-dimensional relative homology along a
  zigzag filtration as a quiver representation of `TauCeti.OrientedPathQuiver`
  (`ZigzagFiltration.persistenceModule`).

## Source correspondence

- `4continuation.tex` (Section 4.1): Theorem 6 (`[LKMW2020,
  Theorem 5.16]`).
- `5general.tex` (Section 5.2): Equations
  (`\ref{eqn:continuation-filtration}`) and (`\ref{eqn:resulting_continuation}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace Papers.arxiv_2203_05727

section ZigzagFiltrations

universe u v

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- A finite relative zigzag filtration $\{(A_i, B_i)\}_{i=0}^N$ of closed pairs in $K$ along an
orientation vector `dir : Fin N → Bool` (`true` = $(A_i, B_i) \subseteq (A_{i+1}, B_{i+1})$,
`false` = $(A_{i+1}, B_{i+1}) \subseteq (A_i, B_i)$). -/
structure ZigzagFiltration (N : ℕ) where
  /-- Outer closed sets $A_i$. -/
  A : Fin (N + 1) → Set (Finset ι)
  /-- Inner closed sets $B_i \subseteq A_i$. -/
  B : Fin (N + 1) → Set (Finset ι)
  /-- Step orientations: `true` for forward inclusion, `false` for backward inclusion. -/
  dir : Fin N → Bool
  /-- Each $A_i$ is closed in $K$. -/
  closed_A : ∀ i : Fin (N + 1), IsClosedSet K (A i)
  /-- Each $B_i$ is closed in $K$. -/
  closed_B : ∀ i : Fin (N + 1), IsClosedSet K (B i)
  /-- Each $(A_i, B_i)$ satisfies $B_i \subseteq A_i$. -/
  subset : ∀ i : Fin (N + 1), B i ⊆ A i
  /-- Adjacent pairs are related by inclusion in the direction given by `dir i`. -/
  step_rel : ∀ i : Fin N,
    if dir i = true then
      A i.castSucc ⊆ A i.succ ∧ B i.castSucc ⊆ B i.succ
    else
      A i.succ ⊆ A i.castSucc ∧ B i.succ ⊆ B i.castSucc

variable {K}

/-- Concatenation of two zigzag filtrations whose boundary pairs agree. -/
def ZigzagFiltration.append {N₁ N₂ : ℕ}
    (F₁ : ZigzagFiltration K N₁) (F₂ : ZigzagFiltration K N₂)
    (hA : F₁.A (Fin.last N₁) = F₂.A 0) (hB : F₁.B (Fin.last N₁) = F₂.B 0) :
    ZigzagFiltration K (N₁ + N₂) where
  A idx := if h : idx.1 ≤ N₁ then F₁.A ⟨idx.1, Nat.lt_succ_of_le h⟩
           else F₂.A ⟨idx.1 - N₁, by omega⟩
  B idx := if h : idx.1 ≤ N₁ then F₁.B ⟨idx.1, Nat.lt_succ_of_le h⟩
           else F₂.B ⟨idx.1 - N₁, by omega⟩
  dir i := if h : i.1 < N₁ then F₁.dir ⟨i.1, h⟩
           else F₂.dir ⟨i.1 - N₁, by omega⟩
  closed_A idx := by
    split_ifs with h
    · exact F₁.closed_A _
    · exact F₂.closed_A _
  closed_B idx := by
    split_ifs with h
    · exact F₁.closed_B _
    · exact F₂.closed_B _
  subset idx := by
    split_ifs with h
    · exact F₁.subset _
    · exact F₂.subset _
  step_rel i := by
    by_cases hi : i.1 < N₁
    · have hle0 : i.castSucc.1 ≤ N₁ := Nat.le_of_lt hi
      have hle1 : i.succ.1 ≤ N₁ := hi
      have hdir : (if h : i.1 < N₁ then F₁.dir ⟨i.1, h⟩
          else F₂.dir ⟨i.1 - N₁, by omega⟩) = F₁.dir ⟨i.1, hi⟩ := dite_eq_left hi
      have hA0 : (if h : i.castSucc.1 ≤ N₁ then F₁.A ⟨i.castSucc.1, Nat.lt_succ_of_le h⟩
          else F₂.A ⟨i.castSucc.1 - N₁, by omega⟩) = F₁.A (⟨i.1, hi⟩ : Fin N₁).castSucc :=
        dite_eq_left hle0
      have hA1 : (if h : i.succ.1 ≤ N₁ then F₁.A ⟨i.succ.1, Nat.lt_succ_of_le h⟩
          else F₂.A ⟨i.succ.1 - N₁, by omega⟩) = F₁.A (⟨i.1, hi⟩ : Fin N₁).succ :=
        dite_eq_left hle1
      have hB0 : (if h : i.castSucc.1 ≤ N₁ then F₁.B ⟨i.castSucc.1, Nat.lt_succ_of_le h⟩
          else F₂.B ⟨i.castSucc.1 - N₁, by omega⟩) = F₁.B (⟨i.1, hi⟩ : Fin N₁).castSucc :=
        dite_eq_left hle0
      have hB1 : (if h : i.succ.1 ≤ N₁ then F₁.B ⟨i.succ.1, Nat.lt_succ_of_le h⟩
          else F₂.B ⟨i.succ.1 - N₁, by omega⟩) = F₁.B (⟨i.1, hi⟩ : Fin N₁).succ :=
        dite_eq_left hle1
      rw [hdir, hA0, hA1, hB0, hB1]
      exact F₁.step_rel ⟨i.1, hi⟩
    · have hN2 : 0 < N₂ := by have := i.2; omega
      let j : Fin N₂ := ⟨i.1 - N₁, by omega⟩
      have hdir : (if h : i.1 < N₁ then F₁.dir ⟨i.1, h⟩
          else F₂.dir ⟨i.1 - N₁, by omega⟩) = F₂.dir j := dite_eq_right hi
      have hgt1 : ¬ (i.succ.1 ≤ N₁) := by simp; omega
      have hA1 : (if h : i.succ.1 ≤ N₁ then F₁.A ⟨i.succ.1, Nat.lt_succ_of_le h⟩
          else F₂.A ⟨i.succ.1 - N₁, by omega⟩) = F₂.A j.succ := by
        rw [dite_eq_right hgt1]
        congr 1; ext; simp [j]; omega
      have hB1 : (if h : i.succ.1 ≤ N₁ then F₁.B ⟨i.succ.1, Nat.lt_succ_of_le h⟩
          else F₂.B ⟨i.succ.1 - N₁, by omega⟩) = F₂.B j.succ := by
        rw [dite_eq_right hgt1]
        congr 1; ext; simp [j]; omega
      have hA0 : (if h : i.castSucc.1 ≤ N₁ then F₁.A ⟨i.castSucc.1, Nat.lt_succ_of_le h⟩
          else F₂.A ⟨i.castSucc.1 - N₁, by omega⟩) = F₂.A j.castSucc := by
        by_cases heq : i.1 = N₁
        · have hle0 : i.castSucc.1 ≤ N₁ := by simp [heq]
          rw [dite_eq_left hle0]
          have hlast : (⟨i.castSucc.1, Nat.lt_succ_of_le hle0⟩ : Fin (N₁ + 1)) = Fin.last N₁ := by
            ext; simp [heq]
          have hj0 : j.castSucc = 0 := by ext; simp [j, heq]
          rw [hlast, hj0, hA]
        · have hgt0 : ¬ (i.castSucc.1 ≤ N₁) := by simp; omega
          rw [dite_eq_right hgt0]
          congr 1
      have hB0 : (if h : i.castSucc.1 ≤ N₁ then F₁.B ⟨i.castSucc.1, Nat.lt_succ_of_le h⟩
          else F₂.B ⟨i.castSucc.1 - N₁, by omega⟩) = F₂.B j.castSucc := by
        by_cases heq : i.1 = N₁
        · have hle0 : i.castSucc.1 ≤ N₁ := by simp [heq]
          rw [dite_eq_left hle0]
          have hlast : (⟨i.castSucc.1, Nat.lt_succ_of_le hle0⟩ : Fin (N₁ + 1)) = Fin.last N₁ := by
            ext; simp [heq]
          have hj0 : j.castSucc = 0 := by ext; simp [j, heq]
          rw [hlast, hj0, hB]
        · have hgt0 : ¬ (i.castSucc.1 ≤ N₁) := by simp; omega
          rw [dite_eq_right hgt0]
          congr 1
      rw [hdir, hA0, hA1, hB0, hB1]
      exact F₂.step_rel j

/-- Reversal of a zigzag filtration `F : ZigzagFiltration K N`, running from `(A_N, B_N)` back to
`(A_0, B_0)` with reversed step orientations. -/
def ZigzagFiltration.reverse {N : ℕ} (F : ZigzagFiltration K N) : ZigzagFiltration K N where
  A i := F.A i.rev
  B i := F.B i.rev
  dir i := !(F.dir i.rev)
  closed_A i := F.closed_A i.rev
  closed_B i := F.closed_B i.rev
  subset i := F.subset i.rev
  step_rel i := by
    have hrel := F.step_rel i.rev
    have hrev_succ : i.succ.rev = i.rev.castSucc := Fin.rev_succ i
    have hrev_cast : i.castSucc.rev = i.rev.succ := Fin.rev_castSucc i
    rw [hrev_succ, hrev_cast]
    cases hdir : F.dir i.rev
    · rw [hdir] at hrel
      simpa [hdir] using hrel
    · rw [hdir] at hrel
      simpa [hdir] using hrel

variable (K) (𝔽 : Type v) [Field 𝔽]

/-- **Equation (`\ref{eqn:continuation-filtration}`)**: the 3-step zigzag filtration
$(\mathrm{cl}(S), \mathrm{mo}(S)) \subseteq (\mathrm{pf}_{\mathcal{V}}(\mathrm{cl}(S), P),
\mathrm{pf}_{\mathcal{V}}(\mathrm{mo}(S), P)) \supseteq (P \cap \mathrm{pf}_{\mathcal{V}}(
\mathrm{cl}(S), P), E \cap \mathrm{pf}_{\mathcal{V}}(\mathrm{mo}(S), P)) \subseteq (P, E)$
connecting the minimal index pair $(\mathrm{cl}(S), \mathrm{mo}(S))$ to any index pair $(P, E)$
for $S$ under $\mathcal{V}$, in which every stage is an index pair for $S$ under $\mathcal{V}$. -/
def indexPairZigzagFiltration {𝒱 : MultivectorField K} {S P E : Set (Finset ι)}
    (hPE : IsIndexPair K 𝔽 𝒱 S P E) :
    ZigzagFiltration K 3 where
  A := ![closure K S,
         pushForward K 𝒱 (closure K S) P,
         P ∩ pushForward K 𝒱 (closure K S) P,
         P]
  B := ![mouth K S,
         pushForward K 𝒱 (mouth K S) P,
         E ∩ pushForward K 𝒱 (mouth K S) P,
         E]
  dir := ![true, false, true]
  closed_A i := by
    fin_cases i
    · exact isClosedSet_closure K S
    · exact isClosedSet_pushForward K 𝒱 (closure K S) hPE.closed_P
    · exact hPE.closed_P.inter (isClosedSet_pushForward K 𝒱 (closure K S) hPE.closed_P)
    · exact hPE.closed_P
  closed_B i := by
    fin_cases i
    · exact (isIndexPair_closure_mouth K 𝔽 hPE.isolated).closed_E
    · exact isClosedSet_pushForward K 𝒱 (mouth K S) hPE.closed_P
    · exact hPE.closed_E.inter (isClosedSet_pushForward K 𝒱 (mouth K S) hPE.closed_P)
    · exact hPE.closed_E
  subset i := by
    fin_cases i
    · exact mouth_subset_closure K S
    · exact pushForward_mono K 𝒱 (mouth_subset_closure K S) P
    · exact Set.inter_subset_inter hPE.subset (pushForward_mono K 𝒱 (mouth_subset_closure K S) P)
    · exact hPE.subset
  step_rel i := by
    have hP_isol := hPE.isIsolatingSet_P K 𝔽
    have hcl_sub_P : closure K S ⊆ P := by
      obtain ⟨_, hcompS⟩ :=
        (hPE.isolated.isInvariantSet.isIsolatedInvariantSet_iff_isConvex_and_isVCompatible K 𝔽).mp
          hPE.isolated
      rw [← mvMapSet_eq_closure_of_isVCompatible K hcompS]
      exact hP_isol.2.2.1
    fin_cases i
    · exact ⟨subset_pushForward K 𝒱 hcl_sub_P,
             subset_pushForward K 𝒱 ((mouth_subset_closure K S).trans hcl_sub_P)⟩
    · exact ⟨Set.inter_subset_right, Set.inter_subset_right⟩
    · exact ⟨Set.inter_subset_left, Set.inter_subset_left⟩

/-- Every stage of `indexPairZigzagFiltration` is an index pair for $S$ under $\mathcal{V}$. -/
theorem indexPairZigzagFiltration_isIndexPair {𝒱 : MultivectorField K} {S P E : Set (Finset ι)}
    (hPE : IsIndexPair K 𝔽 𝒱 S P E) (i : Fin 4) :
    IsIndexPair K 𝔽 𝒱 S ((indexPairZigzagFiltration K 𝔽 hPE).A i)
      ((indexPairZigzagFiltration K 𝔽 hPE).B i) := by
  have hP_isol := hPE.isIsolatingSet_P K 𝔽
  have hpf := isIndexPairIn_pushForward K 𝔽 hPE.isolated hP_isol
  fin_cases i
  · exact isIndexPair_closure_mouth K 𝔽 hPE.isolated
  · exact hpf.toIsIndexPair
  · exact ((hPE.toIsIndexPairIn_self K 𝔽).inter_same K 𝔽 hpf).toIsIndexPair
  · exact hPE

/-- Every inclusion step of `indexPairZigzagFiltration` induces an isomorphism in $k$-dimensional
relative homology by Theorem 24 (`isIso_relativeHomologyMap_of_indexPair_subset`). -/
theorem indexPairZigzagFiltration_step_isIso [Finite K.faces]
    {𝒱 : MultivectorField K} {S P E : Set (Finset ι)}
    (hPE : IsIndexPair K 𝔽 𝒱 S P E) (i : Fin 3) (k : ℕ) :
    let F := indexPairZigzagFiltration K 𝔽 hPE
    if hdir : F.dir i = true then
      Function.Bijective (relativeHomologyMap K 𝔽
        (F.closed_A i.castSucc) (F.closed_B i.castSucc)
        (F.closed_A i.succ) (F.closed_B i.succ)
        (by have hr := F.step_rel i; rw [ite_eq_left hdir] at hr; exact hr.1)
        (by have hr := F.step_rel i; rw [ite_eq_left hdir] at hr; exact hr.2) k)
    else
      Function.Bijective (relativeHomologyMap K 𝔽
        (F.closed_A i.succ) (F.closed_B i.succ)
        (F.closed_A i.castSucc) (F.closed_B i.castSucc)
        (by have hr := F.step_rel i; rw [ite_eq_right hdir] at hr; exact hr.1)
        (by have hr := F.step_rel i; rw [ite_eq_right hdir] at hr; exact hr.2) k) := by
  intro F
  split_ifs with hdir
  · exact isIso_relativeHomologyMap_of_indexPair_subset K 𝔽
      (indexPairZigzagFiltration_isIndexPair K 𝔽 hPE i.castSucc)
      (indexPairZigzagFiltration_isIndexPair K 𝔽 hPE i.succ) _ _ k
  · exact isIso_relativeHomologyMap_of_indexPair_subset K 𝔽
      (indexPairZigzagFiltration_isIndexPair K 𝔽 hPE i.succ)
      (indexPairZigzagFiltration_isIndexPair K 𝔽 hPE i.castSucc) _ _ k

/-- **Theorem 6 (`4continuation.tex`, citing `[LKMW2020, Theorem 5.16]`)**: any two index pairs
$(P, E)$ and $(P', E')$ for the same isolated invariant set $S$ under $\mathcal{V}$ on a finite
simplicial complex $K$ have isomorphic Conley indices
$H_k(P, E; \mathbb{F}) \simeq_{\mathbb{F}} H_k(P', E'; \mathbb{F})$ in every degree $k \ge 0$. -/
theorem nonempty_conleyIndex_linearEquiv [Finite K.faces]
    {𝒱 : MultivectorField K} {S P E P' E' : Set (Finset ι)}
    (hPE : IsIndexPair K 𝔽 𝒱 S P E) (hPE' : IsIndexPair K 𝔽 𝒱 S P' E') (k : ℕ) :
    Nonempty (ConleyIndex K 𝔽 hPE k ≃ₗ[𝔽] ConleyIndex K 𝔽 hPE' k) := by
  have h0 := indexPairZigzagFiltration_step_isIso K 𝔽 hPE 0 k
  have h1 := indexPairZigzagFiltration_step_isIso K 𝔽 hPE 1 k
  have h2 := indexPairZigzagFiltration_step_isIso K 𝔽 hPE 2 k
  dsimp [indexPairZigzagFiltration] at h0 h1 h2
  have ePE :
      RelativeHomology K (closure K S) (mouth K S) 𝔽
        (isClosedSet_closure K S) (isIndexPair_closure_mouth K 𝔽 hPE.isolated).closed_E k ≃ₗ[𝔽]
      ConleyIndex K 𝔽 hPE k :=
    ((LinearEquiv.ofBijective _ h0).trans (LinearEquiv.ofBijective _ h1).symm).trans
      (LinearEquiv.ofBijective _ h2)
  have h0' := indexPairZigzagFiltration_step_isIso K 𝔽 hPE' 0 k
  have h1' := indexPairZigzagFiltration_step_isIso K 𝔽 hPE' 1 k
  have h2' := indexPairZigzagFiltration_step_isIso K 𝔽 hPE' 2 k
  dsimp [indexPairZigzagFiltration] at h0' h1' h2'
  have ePE' :
      RelativeHomology K (closure K S) (mouth K S) 𝔽
        (isClosedSet_closure K S) (isIndexPair_closure_mouth K 𝔽 hPE'.isolated).closed_E k ≃ₗ[𝔽]
      ConleyIndex K 𝔽 hPE' k :=
    ((LinearEquiv.ofBijective _ h0').trans (LinearEquiv.ofBijective _ h1').symm).trans
      (LinearEquiv.ofBijective _ h2')
  exact ⟨ePE.symm.trans ePE'⟩

/-- Reindexing a zigzag filtration along an equality of lengths `N = M`. -/
def ZigzagFiltration.reindex {N M : ℕ} (hNM : N = M) (F : ZigzagFiltration K N) :
    ZigzagFiltration K M where
  A i := F.A (i.cast (by omega))
  B i := F.B (i.cast (by omega))
  dir i := F.dir (i.cast hNM.symm)
  closed_A i := F.closed_A _
  closed_B i := F.closed_B _
  subset i := F.subset _
  step_rel i := by
    simpa using F.step_rel (i.cast hNM.symm)

omit [LinearOrder ι] in
private theorem reindex_A_last {N M : ℕ} (hNM : N = M) (F : ZigzagFiltration K N) :
    (ZigzagFiltration.reindex K hNM F).A (Fin.last M) = F.A (Fin.last N) := by
  dsimp [ZigzagFiltration.reindex]
  congr 1; ext; simp [hNM]

omit [LinearOrder ι] in
private theorem reindex_B_last {N M : ℕ} (hNM : N = M) (F : ZigzagFiltration K N) :
    (ZigzagFiltration.reindex K hNM F).B (Fin.last M) = F.B (Fin.last N) := by
  dsimp [ZigzagFiltration.reindex]
  congr 1; ext; simp [hNM]

omit [LinearOrder ι] in
private theorem append_A_last {N₁ N₂ : ℕ}
    (F₁ : ZigzagFiltration K N₁) (F₂ : ZigzagFiltration K N₂)
    (hA : F₁.A (Fin.last N₁) = F₂.A 0) (hB : F₁.B (Fin.last N₁) = F₂.B 0) :
    (F₁.append F₂ hA hB).A (Fin.last (N₁ + N₂)) = F₂.A (Fin.last N₂) := by
  dsimp [ZigzagFiltration.append]
  by_cases h : N₁ + N₂ ≤ N₁
  · have hN2 : N₂ = 0 := by omega
    rw [dite_eq_left h]
    subst hN2
    rw [show (⟨N₁ + 0, by omega⟩ : Fin (N₁ + 1)) = Fin.last N₁ from Fin.ext (Nat.add_zero N₁)]
    simpa using hA
  · rw [dite_eq_right h]
    congr 1; ext; simp

omit [LinearOrder ι] in
private theorem append_B_last {N₁ N₂ : ℕ}
    (F₁ : ZigzagFiltration K N₁) (F₂ : ZigzagFiltration K N₂)
    (hA : F₁.A (Fin.last N₁) = F₂.A 0) (hB : F₁.B (Fin.last N₁) = F₂.B 0) :
    (F₁.append F₂ hA hB).B (Fin.last (N₁ + N₂)) = F₂.B (Fin.last N₂) := by
  dsimp [ZigzagFiltration.append]
  by_cases h : N₁ + N₂ ≤ N₁
  · have hN2 : N₂ = 0 := by omega
    rw [dite_eq_left h]
    subst hN2
    rw [show (⟨N₁ + 0, by omega⟩ : Fin (N₁ + 1)) = Fin.last N₁ from Fin.ext (Nat.add_zero N₁)]
    simpa using hB
  · rw [dite_eq_right h]
    congr 1; ext; simp

omit [LinearOrder ι] in
private theorem append_A_zero {N₁ N₂ : ℕ}
    (F₁ : ZigzagFiltration K N₁) (F₂ : ZigzagFiltration K N₂)
    (hA : F₁.A (Fin.last N₁) = F₂.A 0) (hB : F₁.B (Fin.last N₁) = F₂.B 0) :
    (F₁.append F₂ hA hB).A 0 = F₁.A 0 := by
  dsimp [ZigzagFiltration.append]

omit [LinearOrder ι] in
private theorem append_B_zero {N₁ N₂ : ℕ}
    (F₁ : ZigzagFiltration K N₁) (F₂ : ZigzagFiltration K N₂)
    (hA : F₁.A (Fin.last N₁) = F₂.A 0) (hB : F₁.B (Fin.last N₁) = F₂.B 0) :
    (F₁.append F₂ hA hB).B 0 = F₁.B 0 := by
  dsimp [ZigzagFiltration.append]

/-- Inductive construction of the $6n$-step continuation zigzag filtration together with its
endpoint equalities `(A 0, B 0) = (P 0, E 0)` and `(A (Fin.last (6 * n)), B (Fin.last (6 * n))) =
(P (Fin.last n), E (Fin.last n))`. -/
def continuationZigzagFiltrationWithEndpoints {n : ℕ}
    {𝒱 : Fin (n + 2) → MultivectorField K}
    {S : Fin (n + 2) → Set (Finset ι)} {P E : Fin (n + 1) → Set (Finset ι)}
    (hseq : IsConnectingIndexPairSeq K 𝔽 (n + 1) 𝒱 S P E) :
    { F : ZigzagFiltration K (6 * n) //
      F.A 0 = P 0 ∧ F.B 0 = E 0 ∧
      F.A (Fin.last (6 * n)) = P (Fin.last n) ∧
      F.B (Fin.last (6 * n)) = E (Fin.last n) } :=
  Nat.rec
    (motive := fun m ↦
      ∀ {𝒱 : Fin (m + 2) → MultivectorField K}
        {S : Fin (m + 2) → Set (Finset ι)} {P E : Fin (m + 1) → Set (Finset ι)},
        IsConnectingIndexPairSeq K 𝔽 (m + 1) 𝒱 S P E →
        { F : ZigzagFiltration K (6 * m) //
          F.A 0 = P 0 ∧ F.B 0 = E 0 ∧
          F.A (Fin.last (6 * m)) = P (Fin.last m) ∧
          F.B (Fin.last (6 * m)) = E (Fin.last m) })
    (fun {_ _ P E} hseq0 ↦
      ⟨{ A := fun _ ↦ P 0
         B := fun _ ↦ E 0
         dir := fun i ↦ Fin.elim0 i
         closed_A := fun _ ↦ (hseq0.2 0).1.closed_P
         closed_B := fun _ ↦ (hseq0.2 0).1.closed_E
         subset := fun _ ↦ (hseq0.2 0).1.subset
         step_rel := fun i ↦ Fin.elim0 i }, rfl, rfl, rfl, rfl⟩)
    (fun m ih {𝒱 S P E} hseqm ↦
      let hseq' : IsConnectingIndexPairSeq K 𝔽 (m + 1)
          (fun i ↦ 𝒱 i.castSucc) (fun i ↦ S i.castSucc)
          (fun i ↦ P i.castSucc) (fun i ↦ E i.castSucc) :=
        ⟨fun i ↦ hseqm.1 i.castSucc, fun i ↦ hseqm.2 i.castSucc⟩
      let prev := ih hseq'
      let F_left := (indexPairZigzagFiltration K 𝔽 (hseqm.2 (Fin.last m).castSucc).2).reverse
      let F_right := indexPairZigzagFiltration K 𝔽 (hseqm.2 (Fin.last (m + 1))).1
      let F_step := F_left.append F_right
        (by
          change closure K (S (Fin.last m).castSucc.succ) =
            closure K (S (Fin.last (m + 1)).castSucc)
          congr 2)
        (by
          change mouth K (S (Fin.last m).castSucc.succ) =
            mouth K (S (Fin.last (m + 1)).castSucc)
          congr 2)
      have hprev_A : prev.1.A (Fin.last (6 * m)) = F_step.A 0 := by
        rw [prev.2.2.2.1]
        dsimp [F_step]
        rw [append_A_zero]
        rfl
      have hprev_B : prev.1.B (Fin.last (6 * m)) = F_step.B 0 := by
        rw [prev.2.2.2.2]
        dsimp [F_step]
        rw [append_B_zero]
        rfl
      let F_raw := prev.1.append F_step hprev_A hprev_B
      have h_eq : 6 * m + (3 + 3) = 6 * (m + 1) := by omega
      ⟨ZigzagFiltration.reindex K h_eq F_raw,
        by dsimp [F_raw, ZigzagFiltration.reindex]; rw [append_A_zero]; exact prev.2.1,
        by dsimp [F_raw, ZigzagFiltration.reindex]; rw [append_B_zero]; exact prev.2.2.1,
        by rw [reindex_A_last, append_A_last, append_A_last]; rfl,
        by rw [reindex_B_last, append_B_last, append_B_last]; rfl⟩)
    n hseq

/-- **Equation (`\ref{eqn:resulting_continuation}`)**: given a connecting sequence of $n + 1$
index pairs $(P_0, E_0), \dots, (P_n, E_n)$, constructs the $6n$-step zigzag filtration
$(P_0, E_0) \supseteq \cdots \supseteq (\mathrm{cl}(S_1), \mathrm{mo}(S_1)) \subseteq \cdots
\subseteq (P_1, E_1) \supseteq \cdots \subseteq (P_n, E_n)$ connecting $(P_0, E_0)$ to
$(P_n, E_n)$ through the minimal index pairs $(\mathrm{cl}(S_i), \mathrm{mo}(S_i))$. -/
def continuationZigzagFiltration {n : ℕ} {𝒱 : Fin (n + 2) → MultivectorField K}
    {S : Fin (n + 2) → Set (Finset ι)} {P E : Fin (n + 1) → Set (Finset ι)}
    (hseq : IsConnectingIndexPairSeq K 𝔽 (n + 1) 𝒱 S P E) :
    ZigzagFiltration K (6 * n) :=
  (continuationZigzagFiltrationWithEndpoints K 𝔽 hseq).1

/-- The $k$-dimensional relative homology zigzag persistence module
$H_k(A_0, B_0; \mathbb{F}) \leftrightarrow \cdots \leftrightarrow H_k(A_N, B_N; \mathbb{F})$
associated with a zigzag filtration `F : ZigzagFiltration K N`, realized as a representation of
`TauCeti.OrientedPathQuiver N F.dir`. -/
def ZigzagFiltration.persistenceModule {N : ℕ} (F : ZigzagFiltration K N) (k : ℕ) :
    TauCeti.QuiverRep.{v, 0, 0, max u v} 𝔽 (TauCeti.OrientedPathQuiver N F.dir) :=
  Paths.lift
    { obj := fun v ↦
        ModuleCat.of 𝔽 (RelativeHomology K (F.A v.val) (F.B v.val) 𝔽
          (F.closed_A v.val) (F.closed_B v.val) k)
      map := fun {u v} e ↦ by
        cases e with
        | forward i h =>
          have hrel := F.step_rel i
          rw [ite_eq_left h] at hrel
          exact ModuleCat.ofHom (relativeHomologyMap K 𝔽
            (F.closed_A i.castSucc) (F.closed_B i.castSucc)
            (F.closed_A i.succ) (F.closed_B i.succ) hrel.1 hrel.2 k)
        | backward i h =>
          have hrel := F.step_rel i
          rw [ite_eq_right (by simp [h])] at hrel
          exact ModuleCat.ofHom (relativeHomologyMap K 𝔽
            (F.closed_A i.succ) (F.closed_B i.succ)
            (F.closed_A i.castSucc) (F.closed_B i.castSucc) hrel.1 hrel.2 k) }

variable {K 𝔽}

private lemma isIso_ofHom_relativeHomologyMap_of_eq
    {P₁ E₁ P₂ E₂ P₁' E₁' P₂' E₂' : Set (Finset ι)}
    {hP₁ : IsClosedSet K P₁} {hE₁ : IsClosedSet K E₁}
    {hP₂ : IsClosedSet K P₂} {hE₂ : IsClosedSet K E₂}
    {hP₁' : IsClosedSet K P₁'} {hE₁' : IsClosedSet K E₁'}
    {hP₂' : IsClosedSet K P₂'} {hE₂' : IsClosedSet K E₂'}
    {hsubP : P₁ ⊆ P₂} {hsubE : E₁ ⊆ E₂}
    {hsubP' : P₁' ⊆ P₂'} {hsubE' : E₁' ⊆ E₂'}
    (eP₁ : P₁ = P₁') (eE₁ : E₁ = E₁') (eP₂ : P₂ = P₂') (eE₂ : E₂ = E₂') (k : ℕ)
    (h : IsIso (ModuleCat.ofHom (relativeHomologyMap K 𝔽 hP₁ hE₁ hP₂ hE₂ hsubP hsubE k))) :
    IsIso (ModuleCat.ofHom (relativeHomologyMap K 𝔽 hP₁' hE₁' hP₂' hE₂' hsubP' hsubE' k)) := by
  subst eP₁; subst eE₁; subst eP₂; subst eE₂
  exact h

private lemma isIso_ofHom_of_bijective {X Y : Type max u v} [AddCommGroup X] [Module 𝔽 X]
    [AddCommGroup Y] [Module 𝔽 Y] (f : X →ₗ[𝔽] Y) (hf : Function.Bijective f) :
    IsIso (ModuleCat.ofHom f) := by
  have : IsIso ((forget (ModuleCat.{max u v} 𝔽)).map (ModuleCat.ofHom f)) :=
    (isIso_iff_bijective _).mpr hf
  exact isIso_of_reflects_iso (ModuleCat.ofHom f) (forget (ModuleCat.{max u v} 𝔽))

variable (𝔽) in
/-- Predicate asserting that every arrow in `TauCeti.OrientedPathQuiver N F.dir` acts as an
isomorphism on the $k$-dimensional relative homology zigzag persistence module of `F`. -/
def ZigzagFiltration.AllStepsIsIso {N : ℕ} (F : ZigzagFiltration K N) (k : ℕ) : Prop :=
  ∀ {u v : TauCeti.OrientedPathQuiver N F.dir} (e : u ⟶ v),
    IsIso ((F.persistenceModule K 𝔽 k).map e.toPath)

private theorem indexPairZigzagFiltration_allStepsIsIso [Finite K.faces]
    {𝒱 : MultivectorField K} {S P E : Set (Finset ι)}
    (hPE : IsIndexPair K 𝔽 𝒱 S P E) (k : ℕ) :
    (indexPairZigzagFiltration K 𝔽 hPE).AllStepsIsIso 𝔽 k := by
  intro u v e
  have hmap : ((indexPairZigzagFiltration K 𝔽 hPE).persistenceModule K 𝔽 k).map e.toPath = _ :=
    Paths.lift_toPath _ e
  rw [hmap]
  cases e with
  | forward i hdir =>
    have hbi := indexPairZigzagFiltration_step_isIso K 𝔽 hPE i k
    rw [dite_eq_left hdir] at hbi
    exact isIso_ofHom_of_bijective _ hbi
  | backward i hfalse =>
    have hbi := indexPairZigzagFiltration_step_isIso K 𝔽 hPE i k
    rw [dite_eq_right (by simp [hfalse])] at hbi
    exact isIso_ofHom_of_bijective _ hbi

private theorem AllStepsIsIso.reverse {N : ℕ} {F : ZigzagFiltration K N} {k : ℕ}
    (hF : F.AllStepsIsIso 𝔽 k) : F.reverse.AllStepsIsIso 𝔽 k := by
  intro u v e
  have hmap : (F.reverse.persistenceModule K 𝔽 k).map e.toPath = _ := Paths.lift_toPath _ e
  rw [hmap]
  cases e with
  | forward i hdir =>
    have hfalse : F.dir i.rev = false := by
      have : (!(F.dir i.rev)) = true := hdir
      cases h : F.dir i.rev <;> simp_all
    have hi := hF (TauCeti.OrientedPathQuiver.backwardArrow i.rev hfalse)
    dsimp only [ZigzagFiltration.persistenceModule] at hi
    rw [Paths.lift_toPath] at hi
    exact isIso_ofHom_relativeHomologyMap_of_eq
      (congrArg F.A (Fin.rev_castSucc i).symm)
      (congrArg F.B (Fin.rev_castSucc i).symm)
      (congrArg F.A (Fin.rev_succ i).symm)
      (congrArg F.B (Fin.rev_succ i).symm) k hi
  | backward i hfalse =>
    have htrue : F.dir i.rev = true := by
      have : (!(F.dir i.rev)) = false := hfalse
      cases h : F.dir i.rev <;> simp_all
    have hi := hF (TauCeti.OrientedPathQuiver.forwardArrow i.rev htrue)
    dsimp only [ZigzagFiltration.persistenceModule] at hi
    rw [Paths.lift_toPath] at hi
    exact isIso_ofHom_relativeHomologyMap_of_eq
      (congrArg F.A (Fin.rev_succ i).symm)
      (congrArg F.B (Fin.rev_succ i).symm)
      (congrArg F.A (Fin.rev_castSucc i).symm)
      (congrArg F.B (Fin.rev_castSucc i).symm) k hi

private theorem AllStepsIsIso.append {N₁ N₂ : ℕ}
    {F₁ : ZigzagFiltration K N₁} {F₂ : ZigzagFiltration K N₂}
    {hA : F₁.A (Fin.last N₁) = F₂.A 0} {hB : F₁.B (Fin.last N₁) = F₂.B 0} {k : ℕ}
    (h1 : F₁.AllStepsIsIso 𝔽 k) (h2 : F₂.AllStepsIsIso 𝔽 k) :
    (F₁.append F₂ hA hB).AllStepsIsIso 𝔽 k := by
  intro u v e
  have hmap : ((F₁.append F₂ hA hB).persistenceModule K 𝔽 k).map e.toPath = _ :=
    Paths.lift_toPath _ e
  rw [hmap]
  cases e with
  | forward i hdir =>
    by_cases hi : i.1 < N₁
    · have hdir₁ : F₁.dir ⟨i.1, hi⟩ = true := by
        simpa [ZigzagFiltration.append, hi] using hdir
      have hstep := h1 (TauCeti.OrientedPathQuiver.forwardArrow ⟨i.1, hi⟩ hdir₁)
      dsimp only [ZigzagFiltration.persistenceModule] at hstep
      rw [Paths.lift_toPath] at hstep
      have hle0 : i.castSucc.1 ≤ N₁ := Nat.le_of_lt hi
      have hle1 : i.succ.1 ≤ N₁ := hi
      exact isIso_ofHom_relativeHomologyMap_of_eq
        (dite_eq_left hle0).symm (dite_eq_left hle0).symm
        (dite_eq_left hle1).symm (dite_eq_left hle1).symm k hstep
    · have hN2 : 0 < N₂ := by have := i.2; omega
      let j : Fin N₂ := ⟨i.1 - N₁, by omega⟩
      have hdir₂ : F₂.dir j = true := by
        simpa [ZigzagFiltration.append, hi, j] using hdir
      have hstep := h2 (TauCeti.OrientedPathQuiver.forwardArrow j hdir₂)
      dsimp only [ZigzagFiltration.persistenceModule] at hstep
      rw [Paths.lift_toPath] at hstep
      have hgt1 : ¬ (i.succ.1 ≤ N₁) := by simp; omega
      have hA1 : F₂.A j.succ = (F₁.append F₂ hA hB).A i.succ := by
        dsimp only [ZigzagFiltration.append]
        rw [dite_eq_right hgt1]; congr 1; ext; simp [j]; omega
      have hB1 : F₂.B j.succ = (F₁.append F₂ hA hB).B i.succ := by
        dsimp only [ZigzagFiltration.append]
        rw [dite_eq_right hgt1]; congr 1; ext; simp [j]; omega
      have hA0 : F₂.A j.castSucc = (F₁.append F₂ hA hB).A i.castSucc := by
        dsimp only [ZigzagFiltration.append]
        by_cases heq : i.1 = N₁
        · have hle0 : i.castSucc.1 ≤ N₁ := by simp [heq]
          rw [dite_eq_left hle0]
          have hlast : (⟨i.castSucc.1, Nat.lt_succ_of_le hle0⟩ : Fin (N₁ + 1)) = Fin.last N₁ := by
            ext; simp [heq]
          have hj0 : j.castSucc = 0 := by ext; simp [j, heq]
          rw [hlast, hj0, hA]
        · have hgt0 : ¬ (i.castSucc.1 ≤ N₁) := by simp; omega
          rw [dite_eq_right hgt0]; congr 1
      have hB0 : F₂.B j.castSucc = (F₁.append F₂ hA hB).B i.castSucc := by
        dsimp only [ZigzagFiltration.append]
        by_cases heq : i.1 = N₁
        · have hle0 : i.castSucc.1 ≤ N₁ := by simp [heq]
          rw [dite_eq_left hle0]
          have hlast : (⟨i.castSucc.1, Nat.lt_succ_of_le hle0⟩ : Fin (N₁ + 1)) = Fin.last N₁ := by
            ext; simp [heq]
          have hj0 : j.castSucc = 0 := by ext; simp [j, heq]
          rw [hlast, hj0, hB]
        · have hgt0 : ¬ (i.castSucc.1 ≤ N₁) := by simp; omega
          rw [dite_eq_right hgt0]; congr 1
      exact isIso_ofHom_relativeHomologyMap_of_eq hA0 hB0 hA1 hB1 k hstep
  | backward i hfalse =>
    by_cases hi : i.1 < N₁
    · have hdir₁ : F₁.dir ⟨i.1, hi⟩ = false := by
        simpa [ZigzagFiltration.append, hi] using hfalse
      have hstep := h1 (TauCeti.OrientedPathQuiver.backwardArrow ⟨i.1, hi⟩ hdir₁)
      dsimp only [ZigzagFiltration.persistenceModule] at hstep
      rw [Paths.lift_toPath] at hstep
      have hle0 : i.castSucc.1 ≤ N₁ := Nat.le_of_lt hi
      have hle1 : i.succ.1 ≤ N₁ := hi
      exact isIso_ofHom_relativeHomologyMap_of_eq
        (dite_eq_left hle1).symm (dite_eq_left hle1).symm
        (dite_eq_left hle0).symm (dite_eq_left hle0).symm k hstep
    · have hN2 : 0 < N₂ := by have := i.2; omega
      let j : Fin N₂ := ⟨i.1 - N₁, by omega⟩
      have hdir₂ : F₂.dir j = false := by
        simpa [ZigzagFiltration.append, hi, j] using hfalse
      have hstep := h2 (TauCeti.OrientedPathQuiver.backwardArrow j hdir₂)
      dsimp only [ZigzagFiltration.persistenceModule] at hstep
      rw [Paths.lift_toPath] at hstep
      have hgt1 : ¬ (i.succ.1 ≤ N₁) := by simp; omega
      have hA1 : F₂.A j.succ = (F₁.append F₂ hA hB).A i.succ := by
        dsimp only [ZigzagFiltration.append]
        rw [dite_eq_right hgt1]; congr 1; ext; simp [j]; omega
      have hB1 : F₂.B j.succ = (F₁.append F₂ hA hB).B i.succ := by
        dsimp only [ZigzagFiltration.append]
        rw [dite_eq_right hgt1]; congr 1; ext; simp [j]; omega
      have hA0 : F₂.A j.castSucc = (F₁.append F₂ hA hB).A i.castSucc := by
        dsimp only [ZigzagFiltration.append]
        by_cases heq : i.1 = N₁
        · have hle0 : i.castSucc.1 ≤ N₁ := by simp [heq]
          rw [dite_eq_left hle0]
          have hlast : (⟨i.castSucc.1, Nat.lt_succ_of_le hle0⟩ : Fin (N₁ + 1)) = Fin.last N₁ := by
            ext; simp [heq]
          have hj0 : j.castSucc = 0 := by ext; simp [j, heq]
          rw [hlast, hj0, hA]
        · have hgt0 : ¬ (i.castSucc.1 ≤ N₁) := by simp; omega
          rw [dite_eq_right hgt0]; congr 1
      have hB0 : F₂.B j.castSucc = (F₁.append F₂ hA hB).B i.castSucc := by
        dsimp only [ZigzagFiltration.append]
        by_cases heq : i.1 = N₁
        · have hle0 : i.castSucc.1 ≤ N₁ := by simp [heq]
          rw [dite_eq_left hle0]
          have hlast : (⟨i.castSucc.1, Nat.lt_succ_of_le hle0⟩ : Fin (N₁ + 1)) = Fin.last N₁ := by
            ext; simp [heq]
          have hj0 : j.castSucc = 0 := by ext; simp [j, heq]
          rw [hlast, hj0, hB]
        · have hgt0 : ¬ (i.castSucc.1 ≤ N₁) := by simp; omega
          rw [dite_eq_right hgt0]; congr 1
      exact isIso_ofHom_relativeHomologyMap_of_eq hA1 hB1 hA0 hB0 k hstep

private theorem AllStepsIsIso.reindex {N M : ℕ} (hNM : N = M)
    {F : ZigzagFiltration K N} {k : ℕ} (hF : F.AllStepsIsIso 𝔽 k) :
    (ZigzagFiltration.reindex K hNM F).AllStepsIsIso 𝔽 k := by
  subst hNM
  intro u v e
  exact hF e

/-- Every inclusion step of `continuationZigzagFiltration` induces an isomorphism in
$k$-dimensional relative homology. -/
theorem continuationZigzagFiltration_allStepsIsIso [Finite K.faces]
    {n : ℕ} {𝒱 : Fin (n + 2) → MultivectorField K}
    {S : Fin (n + 2) → Set (Finset ι)} {P E : Fin (n + 1) → Set (Finset ι)}
    (hseq : IsConnectingIndexPairSeq K 𝔽 (n + 1) 𝒱 S P E) (k : ℕ) :
    (continuationZigzagFiltration K 𝔽 hseq).AllStepsIsIso 𝔽 k := by
  induction n with
  | zero =>
    intro u v e
    cases e with
    | forward i _ => exact Fin.elim0 i
    | backward i _ => exact Fin.elim0 i
  | succ m ih =>
    let hseq' : IsConnectingIndexPairSeq K 𝔽 (m + 1)
        (fun i ↦ 𝒱 i.castSucc) (fun i ↦ S i.castSucc)
        (fun i ↦ P i.castSucc) (fun i ↦ E i.castSucc) :=
      ⟨fun i ↦ hseq.1 i.castSucc, fun i ↦ hseq.2 i.castSucc⟩
    have hprev : (continuationZigzagFiltration K 𝔽 hseq').AllStepsIsIso 𝔽 k := ih hseq'
    have hleft :
        (indexPairZigzagFiltration K 𝔽 (hseq.2 (Fin.last m).castSucc).2).reverse.AllStepsIsIso
          𝔽 k :=
      AllStepsIsIso.reverse
        (indexPairZigzagFiltration_allStepsIsIso (hseq.2 (Fin.last m).castSucc).2 k)
    have hright :
        (indexPairZigzagFiltration K 𝔽 (hseq.2 (Fin.last (m + 1))).1).AllStepsIsIso 𝔽 k :=
      indexPairZigzagFiltration_allStepsIsIso (hseq.2 (Fin.last (m + 1))).1 k
    dsimp only [continuationZigzagFiltration, continuationZigzagFiltrationWithEndpoints]
    apply AllStepsIsIso.reindex
    exact AllStepsIsIso.append hprev (AllStepsIsIso.append hleft hright)

end ZigzagFiltrations

end Papers.arxiv_2203_05727
