module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Novi H. Bong, Joshua Carlson, Bryan Curtis,
Ruth Haas, and Leslie Hogben, "Isomorphisms and properties of TAR reconfiguration graphs for
zero forcing and other X-set parameters", arXiv:2205.09668 (v1),
https://arxiv.org/abs/2205.09668v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09668.Families
public import Papers.arxiv_2205_09668.UniversalTar

/-!
# Matched Cliques $H(r)$ and False-Twin Reconfiguration Lifting (`arXiv:2205.09668`)

This module formalizes the matched-cliques graph family $H(r)$ and the false-twin deletion and
TAR connectivity lifting theory from Section 3 of Bong, Carlson, Curtis, Haas, and Hogben,
*Isomorphisms and properties of TAR reconfiguration graphs for zero forcing and other $X$-set
parameters* (`arXiv:2205.09668v1`):

1. **Matched cliques $H(r)$ (`matchedCliques r`, Proposition 3.4)**:
   - Exact zero forcing and minimal zero forcing classification giving
     $Z(H(r)) = \overline{Z}(H(r)) = r + 2$.
   - Disconnection of $\mathscr{Z}_k^{\mathrm{TAR}}(H(r))$ for all $k \le 2r + 1$ and connectivity
     of $\mathscr{Z}_{2r+2}^{\mathrm{TAR}}(H(r))$ for $r \ge 2$, establishing
     $\underline{z_0}(H(r)) = z_0(H(r)) = 2r + 2 = \overline{Z}(H(r)) + r$.
2. **False-twin deletion, double-star sharpness, and TAR connectivity lifting**:
   - Vertex-deletion isomorphism `deleteVertexIsoOfAreTwins` and Proposition 3.6
     on false-twin sets of size $|T| \ge 3$ (`falseTwinZeroForcingEquiv`, preservation of minimal
     zero forcing sets, and $+1$ shifts of $Z$ and $\overline{Z}$).
   - Double star $DS(2, 2)$ sharpness at $|T| = 2$ (Example 3.7).
   - Twin TAR connectivity lifting (`IsFalseTwinSet.connected_ztarLe_succ`, Lemma 3.8).

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09668

open SimpleGraph

/-! ### 1. Matched Cliques $H(r)$ and Proposition 3.4 -/

section MatchedCliques

/-- The **matched-cliques graph** `matchedCliques r` ($H(r)$) on `Fin (r + 2) ⊕ Fin (r + 2)`
($2r + 4$ vertices): both parts `Sum.inl` and `Sum.inr` induce $(r + 2)$-cliques, and `Sum.inl i`
is adjacent to `Sum.inr j` if and only if `i = j` and `i.1 < r`. -/
def matchedCliques (r : ℕ) : SimpleGraph (Fin (r + 2) ⊕ Fin (r + 2)) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inr i, .inr j => i ≠ j
    | .inl i, .inr j => i = j ∧ i.1 < r
    | .inr i, .inl j => i = j ∧ i.1 < r
  symm.symm
    | .inl _, .inl _ => Ne.symm
    | .inr _, .inr _ => Ne.symm
    | .inl _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩
    | .inr _, .inl _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩
  loopless.irrefl
    | .inl _ => fun h ↦ h rfl
    | .inr _ => fun h ↦ h rfl

/-- Definitional unfolding of adjacency in `matchedCliques`. -/
lemma matchedCliques_def (r : ℕ) :
    (matchedCliques r).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => i ≠ j
      | .inr i, .inr j => i ≠ j
      | .inl i, .inr j => i = j ∧ i.1 < r
      | .inr i, .inl j => i = j ∧ i.1 < r := by exact rfl

@[simp, grind =]
lemma matchedCliques_adj_inl_inl {r : ℕ} {i j : Fin (r + 2)} :
    (matchedCliques r).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by exact Iff.rfl

@[simp, grind =]
lemma matchedCliques_adj_inr_inr {r : ℕ} {i j : Fin (r + 2)} :
    (matchedCliques r).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := by exact Iff.rfl

@[simp, grind =]
lemma matchedCliques_adj_inl_inr {r : ℕ} {i j : Fin (r + 2)} :
    (matchedCliques r).Adj (Sum.inl i) (Sum.inr j) ↔ i = j ∧ i.1 < r := by exact Iff.rfl

@[simp, grind =]
lemma matchedCliques_adj_inr_inl {r : ℕ} {i j : Fin (r + 2)} :
    (matchedCliques r).Adj (Sum.inr i) (Sum.inl j) ↔ i = j ∧ i.1 < r := by exact Iff.rfl

/-- Decidable adjacency instance for `matchedCliques`. -/
instance instDecidableRelMatchedCliquesAdj (r : ℕ) :
    DecidableRel (matchedCliques r).Adj
  | .inl i, .inl j => decidable_of_iff' (i ≠ j) matchedCliques_adj_inl_inl
  | .inr i, .inr j => decidable_of_iff' (i ≠ j) matchedCliques_adj_inr_inr
  | .inl i, .inr j => decidable_of_iff' (i = j ∧ i.1 < r) matchedCliques_adj_inl_inr
  | .inr i, .inl j => decidable_of_iff' (i = j ∧ i.1 < r) matchedCliques_adj_inr_inl

/-- The involutive automorphism of `matchedCliques r` swapping the two $(r + 2)$-cliques. -/
def matchedCliquesSwapIso (r : ℕ) : matchedCliques r ≃g matchedCliques r where
  toEquiv := Equiv.sumComm (Fin (r + 2)) (Fin (r + 2))
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j <;> simp

@[simp]
lemma matchedCliquesSwapIso_apply (r : ℕ) (x : Fin (r + 2) ⊕ Fin (r + 2)) :
    matchedCliquesSwapIso r x = x.swap := by exact rfl

@[simp]
lemma matchedCliquesSwapIso_symm (r : ℕ) :
    (matchedCliquesSwapIso r).symm = matchedCliquesSwapIso r := by
  ext x
  rcases x with i | i <;> rfl

/-- No vertex of `matchedCliques r` is isolated. -/
theorem not_isIsolated_matchedCliques (r : ℕ) (x : Fin (r + 2) ⊕ Fin (r + 2)) :
    ¬ (matchedCliques r).IsIsolated x := by
  rcases x with i | i
  · by_cases hi0 : i.val = 0
    · exact fun h ↦ h (Sum.inl ⟨1, by omega⟩) (Fin.ne_of_val_ne (by simp [hi0]))
    · exact fun h ↦ h (Sum.inl ⟨0, by omega⟩) (Fin.ne_of_val_ne (by simp [hi0]))
  · by_cases hi0 : i.val = 0
    · exact fun h ↦ h (Sum.inr ⟨1, by omega⟩) (Fin.ne_of_val_ne (by simp [hi0]))
    · exact fun h ↦ h (Sum.inr ⟨0, by omega⟩) (Fin.ne_of_val_ne (by simp [hi0]))

/-- For `1 ≤ r`, `matchedCliques r` is connected. -/
theorem connected_matchedCliques {r : ℕ} (hr : 1 ≤ r) : (matchedCliques r).Connected := by
  let i₀ : Fin (r + 2) := ⟨0, by omega⟩
  have : Nonempty (Fin (r + 2) ⊕ Fin (r + 2)) := ⟨Sum.inl i₀⟩
  have hbridge : (matchedCliques r).Adj (Sum.inr i₀) (Sum.inl i₀) :=
    ⟨rfl, by dsimp [i₀]; omega⟩
  have hreach_inl : ∀ i : Fin (r + 2), (matchedCliques r).Reachable (Sum.inl i) (Sum.inl i₀) :=
    fun i ↦ by
      rcases eq_or_ne i i₀ with rfl | hne
      · exact Reachable.refl _
      · exact Adj.reachable (matchedCliques_adj_inl_inl.mpr hne)
  have hreach_inr : ∀ i : Fin (r + 2), (matchedCliques r).Reachable (Sum.inr i) (Sum.inr i₀) :=
    fun i ↦ by
      rcases eq_or_ne i i₀ with rfl | hne
      · exact Reachable.refl _
      · exact Adj.reachable (matchedCliques_adj_inr_inr.mpr hne)
  have hreach : ∀ x : Fin (r + 2) ⊕ Fin (r + 2),
      (matchedCliques r).Reachable x (Sum.inl i₀) := fun x ↦ by
    rcases x with i | i
    · exact hreach_inl i
    · exact (hreach_inr i).trans hbridge.reachable
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

private lemma ncard_sum_preimage_eq {α β : Type*} [Finite α] [Finite β] (S : Set (α ⊕ β)) :
    S.ncard = (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
  have hpart : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
    ext (i | j) <;> simp
  have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S)) (Sum.inr '' (Sum.inr ⁻¹' S)) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
  conv_lhs => rw [hpart]
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma isZeroForcingSet_matchedCliques_of_left {r : ℕ}
    {S : Set (Fin (r + 2) ⊕ Fin (r + 2))}
    (hcard : r + 1 ≤ (Sum.inl ⁻¹' S).ncard)
    (hne : ((Sum.inr ⁻¹' S) ∩ {i : Fin (r + 2) | r ≤ i.1}).Nonempty) :
    (matchedCliques r).IsZeroForcingSet S := by
  let G := matchedCliques r
  set S₁ : Set (Fin (r + 2)) := Sum.inl ⁻¹' S
  have hsum : S₁.ncard + S₁ᶜ.ncard = r + 2 := by
    simpa [Nat.card_fin] using Set.ncard_add_ncard_compl S₁
  let a₀ : Fin (r + 2) := ⟨r, by omega⟩
  let a₁ : Fin (r + 2) := ⟨r + 1, by omega⟩
  have ha_ne : a₀ ≠ a₁ := Fin.ne_of_val_ne (by dsimp [a₀, a₁]; omega)
  have hex_left_unmatched : ∃ u₁ : Fin (r + 2), u₁ ∈ S₁ ∧ r ≤ u₁.1 := by
    by_cases h0 : a₀ ∈ S₁
    · exact ⟨a₀, h0, le_rfl⟩
    · by_cases h1 : a₁ ∈ S₁
      · exact ⟨a₁, h1, by dsimp [a₁]; omega⟩
      · have hpair : ({a₀, a₁} : Set (Fin (r + 2))) ⊆ S₁ᶜ := Set.pair_subset h0 h1
        have h2 : 2 ≤ S₁ᶜ.ncard := by
          simpa [Set.ncard_pair ha_ne] using Set.ncard_le_ncard hpair (Set.toFinite S₁ᶜ)
        omega
  obtain ⟨u₁, hu₁S, hu₁_ge⟩ := hex_left_unmatched
  obtain ⟨u₂, hu₂S, hu₂_ge⟩ := hne
  set B₁ := G.zeroForcingStep S
  have hinl_B₁ : ∀ i : Fin (r + 2), Sum.inl i ∈ B₁ := fun i ↦ by
    by_cases hiS : Sum.inl i ∈ S
    · exact G.subset_zeroForcingStep S hiS
    · have hiS₁ : i ∉ S₁ := hiS
      have hiu₁ : u₁ ≠ i := fun h ↦ hiS₁ (h ▸ hu₁S)
      refine (G.mem_zeroForcingStep S (Sum.inl i)).mpr
        (Or.inr ⟨Sum.inl u₁, hu₁S, hiS, matchedCliques_adj_inl_inl.mpr hiu₁,
          fun w hadj hwS ↦ ?_⟩)
      rcases w with j | j
      · have hjS₁ : j ∉ S₁ := hwS
        congr 1
        by_contra hji
        have hpair : ({j, i} : Set (Fin (r + 2))) ⊆ S₁ᶜ := Set.pair_subset hjS₁ hiS₁
        have h2 : 2 ≤ S₁ᶜ.ncard := by
          simpa [Set.ncard_pair hji] using Set.ncard_le_ncard hpair (Set.toFinite S₁ᶜ)
        omega
      · exact absurd (matchedCliques_adj_inl_inr.mp hadj).2 (by omega)
  set B₂ := G.zeroForcingStep B₁
  have hinr_matched_B₂ : ∀ k : Fin (r + 2), k.1 < r → Sum.inr k ∈ B₂ := fun k hk ↦ by
    by_cases hkB₁ : Sum.inr k ∈ B₁
    · exact G.subset_zeroForcingStep B₁ hkB₁
    · refine (G.mem_zeroForcingStep B₁ (Sum.inr k)).mpr
        (Or.inr ⟨Sum.inl k, hinl_B₁ k, hkB₁, matchedCliques_adj_inl_inr.mpr ⟨rfl, hk⟩,
          fun w hadj hwB₁ ↦ ?_⟩)
      rcases w with j | j
      · exact absurd (hinl_B₁ j) hwB₁
      · exact congrArg Sum.inr (matchedCliques_adj_inl_inr.mp hadj).1.symm
  have hu₂_B₂ : Sum.inr u₂ ∈ B₂ :=
    G.subset_zeroForcingStep B₁ (G.subset_zeroForcingStep S hu₂S)
  refine Set.eq_univ_iff_forall.mpr fun x ↦ (G.mem_zeroForcingClosure S x).mpr ⟨3, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  rcases x with i | j
  · exact G.subset_zeroForcingStep B₂ (G.subset_zeroForcingStep B₁ (hinl_B₁ i))
  · by_cases hjB₂ : Sum.inr j ∈ B₂
    · exact G.subset_zeroForcingStep B₂ hjB₂
    · have hju₂ : u₂ ≠ j := fun h ↦ hjB₂ (h ▸ hu₂_B₂)
      refine (G.mem_zeroForcingStep B₂ (Sum.inr j)).mpr
        (Or.inr ⟨Sum.inr u₂, hu₂_B₂, hjB₂, matchedCliques_adj_inr_inr.mpr hju₂,
          fun w hadj hwB₂ ↦ ?_⟩)
      rcases w with k | k
      · exact absurd (matchedCliques_adj_inr_inl.mp hadj).2 (by dsimp at hu₂_ge; omega)
      · congr 1
        have hj_ge : r ≤ j.1 :=
          by_contra fun hlt ↦ hjB₂ (hinr_matched_B₂ j (Nat.lt_of_not_ge hlt))
        have hk_ge : r ≤ k.1 :=
          by_contra fun hlt ↦ hwB₂ (hinr_matched_B₂ k (Nat.lt_of_not_ge hlt))
        have hku₂ : u₂ ≠ k := matchedCliques_adj_inr_inr.mp hadj
        have hu₂_ne_j : u₂.1 ≠ j.1 := fun h ↦ hju₂ (Fin.ext h)
        have hu₂_ne_k : u₂.1 ≠ k.1 := fun h ↦ hku₂ (Fin.ext h)
        exact Fin.ext (by dsimp at hu₂_ge; omega)

private lemma not_isZeroForcingSet_matchedCliques_of_disjoint_unmatched_right (r : ℕ)
    {S : Set (Fin (r + 2) ⊕ Fin (r + 2))}
    (hdisj : (Sum.inr ⁻¹' S) ∩ {i : Fin (r + 2) | r ≤ i.1} = ∅) :
    ¬ (matchedCliques r).IsZeroForcingSet S := by
  let a₀ : Fin (r + 2) := ⟨r, by omega⟩
  let a₁ : Fin (r + 2) := ⟨r + 1, by omega⟩
  have hne_pair : (Sum.inr a₀ : Fin (r + 2) ⊕ Fin (r + 2)) ≠ Sum.inr a₁ :=
    fun h ↦ by have := congrArg Fin.val (Sum.inr.inj h); dsimp [a₀, a₁] at this; omega
  have hmod : (matchedCliques r).IsModule
      ({Sum.inr a₀, Sum.inr a₁} : Set (Fin (r + 2) ⊕ Fin (r + 2))) := by
    intro x hx p q hp hq
    rcases x with i | i
    · have hn0 : ¬ (matchedCliques r).Adj (Sum.inl i) (Sum.inr a₀) :=
        fun h ↦ by obtain ⟨h1, h2⟩ := matchedCliques_adj_inl_inr.mp h; subst h1; simp [a₀] at h2
      have hn1 : ¬ (matchedCliques r).Adj (Sum.inl i) (Sum.inr a₁) :=
        fun h ↦ by
          obtain ⟨h1, h2⟩ := matchedCliques_adj_inl_inr.mp h
          subst h1; dsimp [a₁] at h2; omega
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [hn0, hn1]
    · have hi₀ : i ≠ a₀ := fun h ↦ hx (by simp [h])
      have hi₁ : i ≠ a₁ := fun h ↦ hx (by simp [h])
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [hi₀, hi₁]
  have hst : (matchedCliques r).IsStalledZeroForcingSet ({Sum.inr a₀, Sum.inr a₁}ᶜ : Set _) :=
    (isStalledZeroForcingSet_compl_pair_iff_isModule hne_pair).mpr hmod
  have hne : ({Sum.inr a₀, Sum.inr a₁}ᶜ : Set (Fin (r + 2) ⊕ Fin (r + 2))) ≠ Set.univ :=
    fun huniv ↦
      (huniv ▸ Set.mem_univ (Sum.inr a₀) :
        Sum.inr a₀ ∈ ({Sum.inr a₀, Sum.inr a₁}ᶜ : Set _)) (by simp)
  have hsub : S ⊆ ({Sum.inr a₀, Sum.inr a₁}ᶜ : Set _) := by
    rintro (i | i) hi
    · simp
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq,
        not_or]
      refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
      · have hmem : a₀ ∈ (Sum.inr ⁻¹' S) ∩ {j : Fin (r + 2) | r ≤ j.1} :=
          ⟨h0 ▸ hi, by simp [a₀]⟩
        rw [hdisj] at hmem
        exact hmem
      · have hmem : a₁ ∈ (Sum.inr ⁻¹' S) ∩ {j : Fin (r + 2) | r ≤ j.1} :=
          ⟨h1 ▸ hi, by simp [a₁]⟩
        rw [hdisj] at hmem
        exact hmem
  exact (hst.isFailedZeroForcingSet_of_ne_univ hne).anti hsub

private lemma preimage_inl_matchedCliquesSwapIso (r : ℕ)
    (S : Set (Fin (r + 2) ⊕ Fin (r + 2))) :
    Sum.inl ⁻¹' (matchedCliquesSwapIso r '' S) = Sum.inr ⁻¹' S := by
  ext i
  refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun hi ↦ ⟨Sum.inr i, hi, rfl⟩⟩
  rcases x with j | j
  · cases h
  · exact Sum.inl.inj h ▸ hx

private lemma preimage_inr_matchedCliquesSwapIso (r : ℕ)
    (S : Set (Fin (r + 2) ⊕ Fin (r + 2))) :
    Sum.inr ⁻¹' (matchedCliquesSwapIso r '' S) = Sum.inl ⁻¹' S := by
  ext i
  refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun hi ↦ ⟨Sum.inl i, hi, rfl⟩⟩
  rcases x with j | j
  · exact Sum.inr.inj h ▸ hx
  · cases h

/-- Zero forcing set classification for `matchedCliques r` ($H(r)$): a subset `S` is a zero forcing
set if and only if either `S` contains at least `r + 1` vertices of the left clique and at least
one unmatched vertex of the right clique, or `S` contains at least `r + 1` vertices of the right
clique and at least one unmatched vertex of the left clique. -/
theorem isZeroForcingSet_matchedCliques_iff {r : ℕ}
    {S : Set (Fin (r + 2) ⊕ Fin (r + 2))} :
    (matchedCliques r).IsZeroForcingSet S ↔
      (r + 1 ≤ (Sum.inl ⁻¹' S).ncard ∧ ((Sum.inr ⁻¹' S) ∩ {i | r ≤ i.1}).Nonempty) ∨
        (r + 1 ≤ (Sum.inr ⁻¹' S).ncard ∧ ((Sum.inl ⁻¹' S) ∩ {i | r ≤ i.1}).Nonempty) := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · by_cases hU₂ : ((Sum.inr ⁻¹' S) ∩ {i : Fin (r + 2) | r ≤ i.1}).Nonempty
    · by_cases hU₁ : ((Sum.inl ⁻¹' S) ∩ {i : Fin (r + 2) | r ≤ i.1}).Nonempty
      · by_cases hc₁ : r + 1 ≤ (Sum.inl ⁻¹' S).ncard
        · exact Or.inl ⟨hc₁, hU₂⟩
        · by_cases hc₂ : r + 1 ≤ (Sum.inr ⁻¹' S).ncard
          · exact Or.inr ⟨hc₂, hU₁⟩
          · exfalso
            set S₁ : Set (Fin (r + 2)) := Sum.inl ⁻¹' S
            set S₂ : Set (Fin (r + 2)) := Sum.inr ⁻¹' S
            have hsum₁ : S₁.ncard + S₁ᶜ.ncard = r + 2 := by
              simpa [Nat.card_fin] using Set.ncard_add_ncard_compl S₁
            have hsum₂ : S₂.ncard + S₂ᶜ.ncard = r + 2 := by
              simpa [Nat.card_fin] using Set.ncard_add_ncard_compl S₂
            obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ :=
              (Set.one_lt_ncard (Set.toFinite S₁ᶜ)).mp (by omega)
            obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ :=
              (Set.one_lt_ncard (Set.toFinite S₂ᶜ)).mp (by omega)
            have hne : S ≠ Set.univ := fun huniv ↦
              ha₁ (show Sum.inl a₁ ∈ S from huniv ▸ Set.mem_univ _)
            have hst : (matchedCliques r).IsStalledZeroForcingSet S :=
              ((matchedCliques r).isStalledZeroForcingSet_iff_two_uncolored_neighbors S).mpr
                fun x hx ↦ by
                  rcases x with i | i
                  · exact Or.inr ⟨Sum.inl a₁, Sum.inl b₁, fun h ↦ hab₁ (Sum.inl.inj h), ha₁, hb₁,
                      matchedCliques_adj_inl_inl.mpr fun hia ↦ ha₁ (hia ▸ hx),
                      matchedCliques_adj_inl_inl.mpr fun hib ↦ hb₁ (hib ▸ hx)⟩
                  · exact Or.inr ⟨Sum.inr a₂, Sum.inr b₂, fun h ↦ hab₂ (Sum.inr.inj h), ha₂, hb₂,
                      matchedCliques_adj_inr_inr.mpr fun hia ↦ ha₂ (hia ▸ hx),
                      matchedCliques_adj_inr_inr.mpr fun hib ↦ hb₂ (hib ▸ hx)⟩
            exact hst.isFailedZeroForcingSet_of_ne_univ hne hS
      · exfalso
        have hswap : (matchedCliques r).IsZeroForcingSet (matchedCliquesSwapIso r '' S) :=
          ((matchedCliquesSwapIso r).isZeroForcingSet_image_iff S).mpr hS
        exact not_isZeroForcingSet_matchedCliques_of_disjoint_unmatched_right r
          (by rw [preimage_inr_matchedCliquesSwapIso]; exact Set.not_nonempty_iff_eq_empty.mp hU₁)
          hswap
    · exact absurd hS (not_isZeroForcingSet_matchedCliques_of_disjoint_unmatched_right r
        (Set.not_nonempty_iff_eq_empty.mp hU₂))
  · rintro (⟨hc₁, hU₂⟩ | ⟨hc₂, hU₁⟩)
    · exact isZeroForcingSet_matchedCliques_of_left hc₁ hU₂
    · have hzf : (matchedCliques r).IsZeroForcingSet (matchedCliquesSwapIso r '' S) :=
        isZeroForcingSet_matchedCliques_of_left
          (by rwa [preimage_inl_matchedCliquesSwapIso])
          (by rwa [preimage_inr_matchedCliquesSwapIso])
      exact ((matchedCliquesSwapIso r).isZeroForcingSet_image_iff S).mp hzf

private lemma ncard_compl_singleton_fin_add_two {r : ℕ} (i₀ : Fin (r + 2)) :
    ({i₀}ᶜ : Set (Fin (r + 2))).ncard = r + 1 := by
  have hsum := Set.ncard_add_ncard_compl ({i₀} : Set (Fin (r + 2)))
  rw [Set.ncard_singleton, Nat.card_fin] at hsum
  omega

private lemma isZeroForcingSet_and_ncard_left_matchedCliques {r : ℕ}
    {A : Set (Fin (r + 2))} (hA : A.ncard = r + 1) {u₂ : Fin (r + 2)} (hu₂ : r ≤ u₂.1) :
    (matchedCliques r).IsZeroForcingSet (Sum.inl '' A ∪ {Sum.inr u₂}) ∧
      (Sum.inl '' A ∪ {Sum.inr u₂} : Set (Fin (r + 2) ⊕ Fin (r + 2))).ncard = r + 2 := by
  set S : Set (Fin (r + 2) ⊕ Fin (r + 2)) := Sum.inl '' A ∪ {Sum.inr u₂}
  have hinl : Sum.inl ⁻¹' S = A := by ext i; simp [S]
  have hinr : Sum.inr ⁻¹' S = {u₂} := by ext i; simp [S]
  refine ⟨isZeroForcingSet_matchedCliques_iff.mpr
      (Or.inl ⟨by rw [hinl, hA], ⟨u₂, by simp [hinr], hu₂⟩⟩), ?_⟩
  rw [ncard_sum_preimage_eq S, hinl, hinr, hA, Set.ncard_singleton]

private lemma exists_subset_ncard_eq_add_one {r : ℕ} {B : Set (Fin (r + 2))}
    (hB : r + 1 ≤ B.ncard) : ∃ A ⊆ B, A.ncard = r + 1 := by
  by_cases huniv : B = Set.univ
  · subst huniv
    exact ⟨{⟨0, by omega⟩}ᶜ, Set.subset_univ _, ncard_compl_singleton_fin_add_two _⟩
  · have hlt : B.ncard < (Set.univ : Set (Fin (r + 2))).ncard :=
      Set.ncard_lt_ncard ⟨Set.subset_univ B, fun h ↦ huniv (Set.eq_univ_of_univ_subset h)⟩
        (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_fin] at hlt
    exact ⟨B, Set.Subset.rfl, by omega⟩

/-- Exact zero forcing number of `matchedCliques r`: $Z(H(r)) = r + 2$. -/
theorem zeroForcingNumber_matchedCliques (r : ℕ) :
    (matchedCliques r).zeroForcingNumber = r + 2 := by
  refine le_antisymm ?_ ((matchedCliques r).le_zeroForcingNumber_iff.mpr fun S hS ↦ ?_)
  · obtain ⟨hzf, hcard⟩ := isZeroForcingSet_and_ncard_left_matchedCliques
      (ncard_compl_singleton_fin_add_two (⟨0, by omega⟩ : Fin (r + 2)))
      (u₂ := ⟨r, by omega⟩) le_rfl
    exact ((matchedCliques r).zeroForcingNumber_le_of_isZeroForcingSet hzf).trans_eq hcard
  · have hScard := ncard_sum_preimage_eq S
    rcases isZeroForcingSet_matchedCliques_iff.mp hS with ⟨hc₁, ⟨j, hj, _⟩⟩ | ⟨hc₂, ⟨j, hj, _⟩⟩
    · have hpos : 1 ≤ (Sum.inr ⁻¹' S).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, hj⟩
      omega
    · have hpos : 1 ≤ (Sum.inl ⁻¹' S).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, hj⟩
      omega

/-- Every minimal zero forcing set of `matchedCliques r` ($H(r)$) has cardinality `r + 2`. -/
theorem ncard_eq_of_isMinimalZeroForcingSet_matchedCliques {r : ℕ}
    {S : Set (Fin (r + 2) ⊕ Fin (r + 2))} (hS : (matchedCliques r).IsMinimalZeroForcingSet S) :
    S.ncard = r + 2 := by
  rcases isZeroForcingSet_matchedCliques_iff.mp hS.1 with
    ⟨hc₁, ⟨u₂, hu₂S, hu₂_ge⟩⟩ | ⟨hc₂, ⟨u₁, hu₁S, hu₁_ge⟩⟩
  · obtain ⟨A, hAS, hAcard⟩ := exists_subset_ncard_eq_add_one hc₁
    obtain ⟨hMzf, hMcard⟩ := isZeroForcingSet_and_ncard_left_matchedCliques hAcard hu₂_ge
    have hMsub : Sum.inl '' A ∪ {Sum.inr u₂} ⊆ S :=
      Set.union_subset (Set.image_subset_iff.mpr hAS) (Set.singleton_subset_iff.mpr hu₂S)
    have hMeq : Sum.inl '' A ∪ {Sum.inr u₂} = S :=
      hMsub.eq_of_not_ssubset fun hss ↦ hS.2 _ hss hMzf
    exact hMeq ▸ hMcard
  · obtain ⟨B, hBS, hBcard⟩ := exists_subset_ncard_eq_add_one hc₂
    obtain ⟨hNzf, hNcard⟩ := isZeroForcingSet_and_ncard_left_matchedCliques hBcard hu₁_ge
    let M : Set (Fin (r + 2) ⊕ Fin (r + 2)) := matchedCliquesSwapIso r ''
      (Sum.inl '' B ∪ {Sum.inr u₁})
    have hMzf : (matchedCliques r).IsZeroForcingSet M :=
      ((matchedCliquesSwapIso r).isZeroForcingSet_image_iff _).mpr hNzf
    have hMcard : M.ncard = r + 2 :=
      (Set.ncard_image_of_injective _ (matchedCliquesSwapIso r).injective).trans hNcard
    have hMsub : M ⊆ S := by
      rintro _ ⟨z, hz | rfl, rfl⟩
      · obtain ⟨b, hbB, rfl⟩ := hz
        exact hBS hbB
      · exact hu₁S
    have hMeq : M = S := hMsub.eq_of_not_ssubset fun hss ↦ hS.2 _ hss hMzf
    exact hMeq ▸ hMcard

/-- Exact upper zero forcing number of `matchedCliques r`: $\overline{Z}(H(r)) = r + 2$. -/
theorem upperZeroForcingNumber_matchedCliques (r : ℕ) :
    (matchedCliques r).upperZeroForcingNumber = r + 2 :=
  le_antisymm
    ((matchedCliques r).upperZeroForcingNumber_le_iff.mpr fun _ hS ↦
      (ncard_eq_of_isMinimalZeroForcingSet_matchedCliques hS).le)
    ((zeroForcingNumber_matchedCliques r).symm.trans_le
      (matchedCliques r).zeroForcingNumber_le_upperZeroForcingNumber)

/-- For `1 ≤ r` and `k ≤ 2 * r + 1`, `ztarLe (matchedCliques r) k` is disconnected: any zero forcing
set of size at most `2 * r + 1` has at least `r + 1` vertices in one clique and at most `r` in the
other, and no single-token TAR step can cross between the two cliques without exceeding `2 * r + 1`
tokens. -/
theorem not_connected_ztarLe_matchedCliques {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ 2 * r + 1) :
    ¬ (ztarLe (matchedCliques r) k).Connected := by
  intro hconn
  obtain ⟨⟨S₀, hS₀, hS₀k⟩⟩ := hconn.nonempty
  have hk_ge : r + 2 ≤ k :=
    (zeroForcingNumber_matchedCliques r ▸
      (matchedCliques r).zeroForcingNumber_le_of_isZeroForcingSet hS₀).trans hS₀k
  have hstep : ∀ {W₁ W₂ : {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k}},
      (ztarLe (matchedCliques r) k).Adj W₁ W₂ →
      r + 1 ≤ (Sum.inl ⁻¹' W₁.1).ncard → r + 1 ≤ (Sum.inl ⁻¹' W₂.1).ncard := by
    intro W₁ W₂ hadj h₁
    by_contra hnot₂
    have h₂_inr : r + 1 ≤ (Sum.inr ⁻¹' W₂.1).ncard := by
      rcases isZeroForcingSet_matchedCliques_iff.mp W₂.2.1 with ⟨hc₁, _⟩ | ⟨hc₂, _⟩
      · exact (hnot₂ hc₁).elim
      · exact hc₂
    rcases zeroForcingParam.xtarLe_adj_iff_insert.mp hadj with ⟨x, _, hW₂⟩ | ⟨x, _, hW₁⟩
    · have hsub : Sum.inl ⁻¹' W₁.1 ⊆ Sum.inl ⁻¹' W₂.1 :=
        hW₂ ▸ Set.preimage_mono (Set.subset_insert x W₁.1)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    · have hsub : Sum.inr ⁻¹' W₂.1 ⊆ Sum.inr ⁻¹' W₁.1 :=
        hW₁ ▸ Set.preimage_mono (Set.subset_insert x W₂.1)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hsum := ncard_sum_preimage_eq W₁.1
      have hW₁k := W₁.2.2
      omega
  have hwalk : ∀ {W₁ W₂ : {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k}},
      (ztarLe (matchedCliques r) k).Reachable W₁ W₂ →
      r + 1 ≤ (Sum.inl ⁻¹' W₁.1).ncard → r + 1 ≤ (Sum.inl ⁻¹' W₂.1).ncard := by
    intro W₁ W₂ ⟨p⟩
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun h ↦ ih (hstep hadj h)
  let i₀ : Fin (r + 2) := ⟨0, by omega⟩
  let u₀ : Fin (r + 2) := ⟨r, by omega⟩
  obtain ⟨hLzf, hLcard⟩ := isZeroForcingSet_and_ncard_left_matchedCliques
    (ncard_compl_singleton_fin_add_two i₀) (u₂ := u₀) le_rfl
  let L₀ : {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k} :=
    ⟨Sum.inl '' ({i₀}ᶜ : Set (Fin (r + 2))) ∪ {Sum.inr u₀}, hLzf, hLcard.trans_le hk_ge⟩
  let R₀ : {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k} :=
    ⟨matchedCliquesSwapIso r '' L₀.1,
      ((matchedCliquesSwapIso r).isZeroForcingSet_image_iff L₀.1).mpr L₀.2.1,
      (Set.ncard_image_of_injective L₀.1 (matchedCliquesSwapIso r).injective).trans_le L₀.2.2⟩
  have hL_inl : (Sum.inl ⁻¹' L₀.1).ncard = r + 1 := by
    have hp : Sum.inl ⁻¹' L₀.1 = ({i₀}ᶜ : Set (Fin (r + 2))) := by ext i; simp [L₀]
    rw [hp, ncard_compl_singleton_fin_add_two]
  have hR_inl : (Sum.inl ⁻¹' R₀.1).ncard = 1 := by
    have hp : Sum.inr ⁻¹' L₀.1 = {u₀} := by ext i; simp [L₀]
    rw [show R₀.1 = matchedCliquesSwapIso r '' L₀.1 from rfl,
      preimage_inl_matchedCliquesSwapIso, hp, Set.ncard_singleton]
  have hbad := hwalk (hconn L₀ R₀) hL_inl.ge
  omega

private def ztarLeMatchedCliquesSwapHom (r k : ℕ) :
    ztarLe (matchedCliques r) k →g ztarLe (matchedCliques r) k where
  toFun W := ⟨matchedCliquesSwapIso r '' W.1,
    ((matchedCliquesSwapIso r).isZeroForcingSet_image_iff W.1).mpr W.2.1,
    (Set.ncard_image_of_injective W.1 (matchedCliquesSwapIso r).injective).trans_le W.2.2⟩
  map_rel' {W₁ W₂} hadj := by
    have hsd : symmDiff (matchedCliquesSwapIso r '' W₁.1) (matchedCliquesSwapIso r '' W₂.1) =
        matchedCliquesSwapIso r '' symmDiff W₁.1 W₂.1 := by
      ext y
      obtain ⟨x, rfl⟩ := (matchedCliquesSwapIso r).surjective y
      simp only [Set.mem_symmDiff, (matchedCliquesSwapIso r).injective.mem_set_image]
    rw [ztarLe_adj, hsd, (matchedCliquesSwapIso r).injective.injOn.encard_image]
    exact ztarLe_adj.mp hadj

@[simp]
private lemma ztarLeMatchedCliquesSwapHom_val (r k : ℕ)
    (W : {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k}) :
    (ztarLeMatchedCliquesSwapHom r k W).1 = matchedCliquesSwapIso r '' W.1 := rfl

/-- For `1 ≤ r`, `ztarLe (matchedCliques r) (2 * r + 2)` is connected. -/
theorem connected_ztarLe_matchedCliques_two_mul_add_two {r : ℕ} (hr : 1 ≤ r) :
    (ztarLe (matchedCliques r) (2 * r + 2)).Connected := by
  let k := 2 * r + 2
  let i₀ : Fin (r + 2) := ⟨0, by omega⟩
  let u₀ : Fin (r + 2) := ⟨r, by omega⟩
  let C₀ : Set (Fin (r + 2)) := {i₀}ᶜ
  have hC₀card : C₀.ncard = r + 1 := ncard_compl_singleton_fin_add_two i₀
  have hu₀C₀ : u₀ ∈ C₀ := Fin.ne_of_val_ne (by dsimp [u₀, i₀]; omega)
  let U : Set (Fin (r + 2) ⊕ Fin (r + 2)) := Sum.inl '' C₀ ∪ Sum.inr '' C₀
  have hU_inl : Sum.inl ⁻¹' U = C₀ := by ext i; simp [U]
  have hU_inr : Sum.inr ⁻¹' U = C₀ := by ext i; simp [U]
  have hu₀U : u₀ ∈ Sum.inr ⁻¹' U := hU_inr ▸ hu₀C₀
  have hUzf : (matchedCliques r).IsZeroForcingSet U :=
    isZeroForcingSet_matchedCliques_iff.mpr
      (Or.inl ⟨by rw [hU_inl, hC₀card], ⟨u₀, hu₀U, show r ≤ u₀.1 from le_rfl⟩⟩)
  have hUcard : U.ncard ≤ k := by
    rw [ncard_sum_preimage_eq U, hU_inl, hU_inr, hC₀card]
    omega
  let vU : {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k} := ⟨U, hUzf, hUcard⟩
  have : Nonempty {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k} := ⟨vU⟩
  have hleft_reach : ∀ (A : Set (Fin (r + 2))) (u₂ : Fin (r + 2)),
      A.ncard = r + 1 → r ≤ u₂.1 →
      ∀ (hM : (matchedCliques r).IsZeroForcingSet (Sum.inl '' A ∪ {Sum.inr u₂}))
        (hc : (Sum.inl '' A ∪ {Sum.inr u₂}).ncard ≤ k),
      (ztarLe (matchedCliques r) k).Reachable ⟨Sum.inl '' A ∪ {Sum.inr u₂}, hM, hc⟩ vU := by
    intro A u₂ hA hu₂ hM hc
    have hu₂C₀ : u₂ ∈ C₀ := Fin.ne_of_val_ne (by dsimp [i₀]; omega)
    let M₁ : Set (Fin (r + 2) ⊕ Fin (r + 2)) := Set.range Sum.inl ∪ {Sum.inr u₂}
    have hM₁_inl : Sum.inl ⁻¹' M₁ = Set.univ := by ext i; simp [M₁]
    have hM₁_inr : Sum.inr ⁻¹' M₁ = {u₂} := by ext i; simp [M₁]
    have hM₁zf : (matchedCliques r).IsZeroForcingSet M₁ :=
      hM.mono (Set.union_subset_union_left _ (Set.image_subset_range _ _))
    have hM₁card : M₁.ncard ≤ k := by
      rw [ncard_sum_preimage_eq M₁, hM₁_inl, hM₁_inr, Set.ncard_univ, Nat.card_fin,
        Set.ncard_singleton]
      omega
    let vM₁ : {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k} := ⟨M₁, hM₁zf, hM₁card⟩
    obtain ⟨hM₂zf, hM₂c⟩ := isZeroForcingSet_and_ncard_left_matchedCliques hC₀card hu₂
    let vM₂ : {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k} :=
      ⟨Sum.inl '' C₀ ∪ {Sum.inr u₂}, hM₂zf, hM₂c.trans_le (by omega)⟩
    have r₁ : (ztarLe (matchedCliques r) k).Reachable ⟨Sum.inl '' A ∪ {Sum.inr u₂}, hM, hc⟩ vM₁ :=
      zeroForcingParam.reachable_xtarLe_of_subset
        (Set.union_subset_union_left _ (Set.image_subset_range _ _))
    have r₂ : (ztarLe (matchedCliques r) k).Reachable vM₂ vM₁ :=
      zeroForcingParam.reachable_xtarLe_of_subset
        (Set.union_subset_union_left _ (Set.image_subset_range _ _))
    have r₃ : (ztarLe (matchedCliques r) k).Reachable vM₂ vU :=
      zeroForcingParam.reachable_xtarLe_of_subset
        (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr ⟨u₂, hu₂C₀, rfl⟩))
    exact r₁.trans (r₂.symm.trans r₃)
  have hreach_of_left : ∀ W : {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k},
      r + 1 ≤ (Sum.inl ⁻¹' W.1).ncard → ((Sum.inr ⁻¹' W.1) ∩ {i | r ≤ i.1}).Nonempty →
      (ztarLe (matchedCliques r) k).Reachable W vU := by
    intro W hc₁ ⟨u₂, hu₂W, hu₂_ge⟩
    obtain ⟨A, hAW, hAcard⟩ := exists_subset_ncard_eq_add_one hc₁
    obtain ⟨hMzf, hMc⟩ := isZeroForcingSet_and_ncard_left_matchedCliques hAcard hu₂_ge
    let vM : {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k} :=
      ⟨Sum.inl '' A ∪ {Sum.inr u₂}, hMzf, hMc.trans_le (by omega)⟩
    have hsub : vM.1 ⊆ W.1 :=
      Set.union_subset (Set.image_subset_iff.mpr hAW) (Set.singleton_subset_iff.mpr hu₂W)
    exact (zeroForcingParam.reachable_xtarLe_of_subset hsub).symm.trans
      (hleft_reach A u₂ hAcard hu₂_ge hMzf vM.2.2)
  let fSwap := ztarLeMatchedCliquesSwapHom r k
  have hfSwap_invol : ∀ W, fSwap (fSwap W) = W := fun W ↦ Subtype.ext <| by
    ext (i | i) <;> simp [fSwap]
  have hfU : fSwap vU = vU := Subtype.ext <| by
    ext (i | i) <;> simp [fSwap, vU, U]
  have hreach : ∀ W : {S // (matchedCliques r).IsZeroForcingSet S ∧ S.ncard ≤ k},
      (ztarLe (matchedCliques r) k).Reachable W vU := by
    intro W
    rcases isZeroForcingSet_matchedCliques_iff.mp W.2.1 with ⟨hc₁, hU₂⟩ | ⟨hc₂, hU₁⟩
    · exact hreach_of_left W hc₁ hU₂
    · have hr' : (ztarLe (matchedCliques r) k).Reachable (fSwap W) vU :=
        hreach_of_left (fSwap W)
          (by rw [ztarLeMatchedCliquesSwapHom_val, preimage_inl_matchedCliquesSwapIso]; exact hc₂)
          (by rw [ztarLeMatchedCliquesSwapHom_val, preimage_inr_matchedCliquesSwapIso]; exact hU₁)
      have hmap := hr'.map fSwap
      rwa [hfSwap_invol W, hfU] at hmap
  exact ⟨fun W₁ W₂ ↦ (hreach W₁).trans (hreach W₂).symm⟩

/-- For `1 ≤ r`, the lower zero forcing TAR connectivity threshold of `matchedCliques r` is
`2 * r + 2`. -/
theorem lowerZConnNumber_matchedCliques {r : ℕ} (hr : 1 ≤ r) :
    lowerZConnNumber (matchedCliques r) = 2 * r + 2 := by
  rw [lowerZConnNumber_def]
  refine le_antisymm
    (zeroForcingParam.lowerXConnNumber_le_of_connected
      (connected_ztarLe_matchedCliques_two_mul_add_two hr)) ?_
  by_contra hlt
  exact not_connected_ztarLe_matchedCliques hr (by omega)
    (zeroForcingParam.connected_xtarLe_lowerXConnNumber (matchedCliques r))

/-- For `1 ≤ r`, the zero forcing TAR connectivity threshold of `matchedCliques r` is
`2 * r + 2`. -/
theorem zConnNumber_matchedCliques {r : ℕ} (hr : 1 ≤ r) :
    zConnNumber (matchedCliques r) = 2 * r + 2 := by
  rw [← lowerZConnNumber_eq_zConnNumber_of_upperZeroForcingNumber_lt,
    lowerZConnNumber_matchedCliques hr]
  rw [upperZeroForcingNumber_matchedCliques, lowerZConnNumber_matchedCliques hr]
  omega

/-- **Proposition 3.4** (`\label{p:upper-con-z}`, `main.tex:1067–1069`):
for `2 ≤ r`, $Z(H(r)) = \overline{Z}(H(r)) = r + 2$ and
$\underline{z_0}(H(r)) = z_0(H(r)) = 2r + 2 = \overline{Z}(H(r)) + r$. -/
theorem zeroForcing_and_zConnNumber_matchedCliques {r : ℕ} (hr : 2 ≤ r) :
    (matchedCliques r).zeroForcingNumber = r + 2 ∧
      (matchedCliques r).upperZeroForcingNumber = r + 2 ∧
      lowerZConnNumber (matchedCliques r) = 2 * r + 2 ∧
      zConnNumber (matchedCliques r) = 2 * r + 2 ∧
      zConnNumber (matchedCliques r) = (matchedCliques r).upperZeroForcingNumber + r := by
  have hr1 : 1 ≤ r := by omega
  refine ⟨zeroForcingNumber_matchedCliques r, upperZeroForcingNumber_matchedCliques r,
    lowerZConnNumber_matchedCliques hr1, zConnNumber_matchedCliques hr1, ?_⟩
  rw [zConnNumber_matchedCliques hr1, upperZeroForcingNumber_matchedCliques]
  omega

end MatchedCliques

/-! ### 2. False-Twin Vertex Deletion (Proposition 3.6) and Connectivity Lifting (Lemma 3.8) -/

section FalseTwinDeletion

variable {V : Type*}

/-- If `u` and `v` are twins in `G`, deleting `u` yields a graph canonically isomorphic to
deleting `v` by sending `v` to `u` and fixing every vertex outside `{u, v}`. -/
noncomputable def deleteVertexIsoOfAreTwins {G : SimpleGraph V} {u v : V}
    (h : G.AreTwins u v) : G.deleteVertex u ≃g G.deleteVertex v := by
  classical
  exact
    { toFun := fun x ↦ if hx : x.1 = v then ⟨u, h.ne⟩ else ⟨x.1, hx⟩
      invFun := fun y ↦ if hy : y.1 = u then ⟨v, h.ne.symm⟩ else ⟨y.1, hy⟩
      left_inv := fun x ↦ Subtype.ext (by by_cases hx : x.1 = v <;> simp [hx, x.2])
      right_inv := fun y ↦ Subtype.ext (by by_cases hy : y.1 = u <;> simp [hy, y.2])
      map_rel_iff' := fun {x₁ x₂} ↦ by
        simp only [Equiv.coe_fn_mk, deleteVertex_adj]
        split_ifs with hx₁ hx₂ hx₂'
        · simp [hx₁, hx₂]
        · rw [h.adj_iff x₂.2 hx₂, hx₁]
        · rw [G.adj_comm _ u, h.adj_iff x₁.2 hx₁, G.adj_comm v _, hx₂']
        · rfl }

private lemma symm_deleteVertexIsoOfAreTwins_val {G : SimpleGraph V} {u v : V}
    (h : G.AreTwins u v) (y : {w : V // w ≠ v}) :
    ((deleteVertexIsoOfAreTwins h).symm y : V) =
      @ite _ (y.1 = u) (Classical.propDecidable _) v y.1 := by
  classical
  dsimp [deleteVertexIsoOfAreTwins]
  split_ifs <;> rfl

private lemma mem_image_iso_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (A : Set V₁) (y : V₂) :
    y ∈ e '' A ↔ e.symm y ∈ A :=
  ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
   fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma image_deleteVertexIsoOfAreTwins_preimage_eq {G : SimpleGraph V} {u v : V}
    (h : G.AreTwins u v) {S : Set V} (huS : u ∈ S) (hvS : v ∈ S) :
    deleteVertexIsoOfAreTwins h '' ((Subtype.val : {w : V // w ≠ u} → V) ⁻¹' S) =
      (Subtype.val : {w : V // w ≠ v} → V) ⁻¹' S := by
  ext y
  rw [mem_image_iso_iff (deleteVertexIsoOfAreTwins h)]
  change ((deleteVertexIsoOfAreTwins h).symm y : V) ∈ S ↔ y.1 ∈ S
  rw [symm_deleteVertexIsoOfAreTwins_val h]
  split_ifs with hy
  · rw [hy]
    exact ⟨fun _ ↦ huS, fun _ ↦ hvS⟩
  · rfl

private lemma not_both_zeroForces_of_isFalseTwin {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L) {u v : V} (htwin : G.IsFalseTwin u v)
    {i j : Fin L.length} (hi : L[i].1 = u) (hj : L[j].1 = v) (hlt : i.1 < j.1) : False := by
  have hfi := (G.zeroForces_iff _ _ _).mp ((G.isForcingSeq_iff B L).mp hL i)
  have hfj := (G.zeroForces_iff _ _ _).mp ((G.isForcingSeq_iff B L).mp hL j)
  have hadj_vw : G.Adj v L[j].2 := hj ▸ hfj.2.2.1
  have hwu : L[j].2 ≠ u := fun heq ↦ htwin.not_adj (heq ▸ hadj_vw.symm)
  have hwv : L[j].2 ≠ v := (G.ne_of_adj hadj_vw).symm
  have hadj_uw : G.Adj u L[j].2 := (htwin.adj_iff hwu hwv).mpr hadj_vw
  have hnot_pref_i : L[j].2 ∉ forcingPrefix B L i.1 :=
    fun hm ↦ hfj.2.1 (forcingPrefix_mono B L hlt.le hm)
  have heq : L[j].2 = L[i].2 := hfi.2.2.2 L[j].2 (hi.symm ▸ hadj_uw) hnot_pref_i
  have hmem_map : L[i.1].2 ∈ (L.take j.1).map Prod.snd :=
    List.mem_map.mpr ⟨L[i.1], List.mem_take_iff_getElem.mpr ⟨i.1, Nat.lt_min.mpr ⟨hlt, i.2⟩, rfl⟩,
      rfl⟩
  exact hfj.2.1 ((mem_forcingPrefix B L j.1 L[j].2).mpr (Or.inr (heq ▸ hmem_map)))

/-- Any zero forcing set of a finite graph must contain at least one vertex of every false-twin set
of cardinality at least `2`. -/
theorem IsFalseTwinSet.exists_mem_of_isZeroForcingSet [Finite V] {G : SimpleGraph V}
    {T S : Set V} (hT : IsFalseTwinSet G T) (hr : 2 ≤ T.ncard) (hS : G.IsZeroForcingSet S) :
    ∃ u ∈ T, u ∈ S := by
  have hle := hT.ncard_sub_one_le_ncard_inter hS
  obtain ⟨u, huS, huT⟩ := (Set.ncard_pos (Set.toFinite (S ∩ T))).mp (by omega)
  exact ⟨u, huT, huS⟩

/-- Any two zero forcing sets of a finite graph share at least one vertex in every false-twin set
of cardinality at least `3`. -/
theorem IsFalseTwinSet.exists_mem_inter_of_isZeroForcingSet [Finite V] {G : SimpleGraph V}
    {T S₁ S₂ : Set V} (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard)
    (hS₁ : G.IsZeroForcingSet S₁) (hS₂ : G.IsZeroForcingSet S₂) :
    ∃ u ∈ T, u ∈ S₁ ∧ u ∈ S₂ := by
  have hd₁ : Disjoint (T \ S₁) (S₁ ∩ T) := Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 hy.1
  have hd₂ : Disjoint (T \ S₂) (S₂ ∩ T) := Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 hy.1
  have hpart₁ : (T \ S₁).ncard + (S₁ ∩ T).ncard = T.ncard := by
    rw [← Set.ncard_union_eq hd₁ (Set.toFinite _) (Set.toFinite _), Set.inter_comm,
      Set.sdiff_union_inter]
  have hpart₂ : (T \ S₂).ncard + (S₂ ∩ T).ncard = T.ncard := by
    rw [← Set.ncard_union_eq hd₂ (Set.toFinite _) (Set.toFinite _), Set.inter_comm,
      Set.sdiff_union_inter]
  have hle₁ := hT.ncard_sub_one_le_ncard_inter hS₁
  have hle₂ := hT.ncard_sub_one_le_ncard_inter hS₂
  have hu_le := Set.ncard_union_le (T \ S₁) (T \ S₂)
  have hnot_sub : ¬ T ⊆ (T \ S₁) ∪ (T \ S₂) := fun hsub ↦ by
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  obtain ⟨u, huT, hnot⟩ := Set.not_subset.mp hnot_sub
  simp only [Set.mem_union, Set.mem_sdiff, huT, true_and, not_or, not_not] at hnot
  exact ⟨u, huT, hnot.1, hnot.2⟩

/-- **Proposition 3.6, deletion direction** (`\label{p:ztwin}`, `main.tex:1111–1113`):
deleting a false twin `u ∈ T ∩ S` from a zero forcing set `S` of a finite graph `G` yields a zero
forcing set of `G.deleteVertex u` whenever `3 ≤ T.ncard`. -/
theorem IsFalseTwinSet.isZeroForcingSet_deleteVertex [Finite V] {G : SimpleGraph V}
    {T S : Set V} {u : V} (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard) (hu : u ∈ T)
    (hS : G.IsZeroForcingSet S) (huS : u ∈ S) :
    (G.deleteVertex u).IsZeroForcingSet (Subtype.val ⁻¹' S) := by
  have h2 : 2 ≤ (S ∩ T).ncard := by
    have := hT.ncard_sub_one_le_ncard_inter hS
    omega
  have hnot_sub : ¬ S ∩ T ⊆ {u} := fun hsub ↦ by
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_singleton] at hle
    omega
  obtain ⟨v, ⟨hvS, hvT⟩, hvu⟩ := Set.not_subset.mp hnot_sub
  have hvu' : v ≠ u := Set.mem_singleton_iff.not.mp hvu
  have htwin : G.IsFalseTwin u v := isFalseTwinSet_iff.mp hT hu hvT hvu'.symm
  obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hS
  have hor : u ∉ L.map Prod.fst ∨ v ∉ L.map Prod.fst := by
    by_contra hboth
    push Not at hboth
    obtain ⟨pu, hpu, hu_eq⟩ := List.mem_map.mp hboth.1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpu
    obtain ⟨pv, hpv, hv_eq⟩ := List.mem_map.mp hboth.2
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpv
    have hij : i ≠ j := fun heq ↦ htwin.ne (hu_eq ▸ hv_eq ▸ heq ▸ rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact not_both_zeroForces_of_isFalseTwin hL htwin (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
        hu_eq hv_eq hlt
    · exact not_both_zeroForces_of_isFalseTwin hL htwin.symm (i := ⟨j, hj⟩) (j := ⟨i, hi⟩)
        hv_eq hu_eq hgt
  rcases hor with huL | hvL
  · exact hL.isZeroForcingSet_deleteVertex_of_notMem_map_fst huniv huS huL
  · have hdel_v : (G.deleteVertex v).IsZeroForcingSet
        ((Subtype.val : {w : V // w ≠ v} → V) ⁻¹' S) :=
      hL.isZeroForcingSet_deleteVertex_of_notMem_map_fst huniv hvS hvL
    let e := deleteVertexIsoOfAreTwins htwin.symm.areTwins
    have himg := (e.isZeroForcingSet_image_iff
      ((Subtype.val : {w : V // w ≠ v} → V) ⁻¹' S)).mpr hdel_v
    rwa [image_deleteVertexIsoOfAreTwins_preimage_eq htwin.symm.areTwins hvS huS] at himg

/-- **Proposition 3.6, iff characterization** (`\label{p:ztwin}`, `main.tex:1111–1113`):
for `u ∈ T` in a false-twin set `T` of cardinality at least `3` and any `S` containing `u`, `S` is
a zero forcing set of `G` if and only if `S \ {u}` is a zero forcing set of `G.deleteVertex u`. -/
theorem IsFalseTwinSet.isZeroForcingSet_iff_deleteVertex [Finite V] {G : SimpleGraph V}
    {T S : Set V} {u : V} (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard) (hu : u ∈ T)
    (huS : u ∈ S) :
    G.IsZeroForcingSet S ↔ (G.deleteVertex u).IsZeroForcingSet (Subtype.val ⁻¹' S) := by
  refine ⟨fun hS ↦ hT.isZeroForcingSet_deleteVertex hr hu hS huS, fun hS' ↦ ?_⟩
  have heq : insert u (Subtype.val '' (Subtype.val ⁻¹' S : Set {v : V // v ≠ u})) = S := by
    ext x
    rcases eq_or_ne x u with rfl | hxu
    · simp [huS]
    · simp [hxu]
  exact heq ▸ isZeroForcingSet_insert_image_of_deleteVertex hS'

/-- **Proposition 3.6, bijection** (`\label{p:ztwin}`, `main.tex:1113`):
explicit equivalence between zero forcing sets of `G.deleteVertex u` and zero forcing sets of `G`
containing `u`, when `u` belongs to a false-twin set `T` of cardinality at least `3`. -/
def falseTwinZeroForcingEquiv [Finite V] {G : SimpleGraph V} {T : Set V}
    (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard) {u : V} (hu : u ∈ T) :
    {S' : Set {v : V // v ≠ u} // (G.deleteVertex u).IsZeroForcingSet S'} ≃
      {S : Set V // G.IsZeroForcingSet S ∧ u ∈ S} where
  toFun S' := ⟨insert u (Subtype.val '' S'.1),
    isZeroForcingSet_insert_image_of_deleteVertex S'.2, Set.mem_insert u _⟩
  invFun S := ⟨Subtype.val ⁻¹' S.1, hT.isZeroForcingSet_deleteVertex hr hu S.2.1 S.2.2⟩
  left_inv S' := Subtype.ext <| by
    ext x
    simp [x.2]
  right_inv S := Subtype.ext <| by
    ext x
    rcases eq_or_ne x u with rfl | hxu
    · simp [S.2.2]
    · simp [hxu]

@[simp]
lemma falseTwinZeroForcingEquiv_apply [Finite V] {G : SimpleGraph V} {T : Set V}
    (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard) {u : V} (hu : u ∈ T)
    (S' : {S' : Set {v : V // v ≠ u} // (G.deleteVertex u).IsZeroForcingSet S'}) :
    (falseTwinZeroForcingEquiv hT hr hu S').1 = insert u (Subtype.val '' S'.1) := by exact rfl

@[simp]
lemma falseTwinZeroForcingEquiv_symm_apply [Finite V] {G : SimpleGraph V} {T : Set V}
    (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard) {u : V} (hu : u ∈ T)
    (S : {S : Set V // G.IsZeroForcingSet S ∧ u ∈ S}) :
    ((falseTwinZeroForcingEquiv hT hr hu).symm S).1 = Subtype.val ⁻¹' S.1 := by exact rfl

/-- **Proposition 3.6, minimal zero forcing correspondence** (`\label{p:ztwin}`, `main.tex:1113`):
when `u ∈ T` belongs to a false-twin set `T` of cardinality at least `3`, `S'` is a minimal zero
forcing set of `G.deleteVertex u` if and only if `insert u (Subtype.val '' S')` is a minimal zero
forcing set of `G`. -/
theorem IsFalseTwinSet.isMinimalZeroForcingSet_insert_image_iff [Finite V] {G : SimpleGraph V}
    {T : Set V} {u : V} (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard) (hu : u ∈ T)
    {S' : Set {v : V // v ≠ u}} :
    (G.deleteVertex u).IsMinimalZeroForcingSet S' ↔
      G.IsMinimalZeroForcingSet (insert u (Subtype.val '' S')) := by
  have hpre_eq : ∀ A : Set {v : V // v ≠ u},
      (Subtype.val : {v : V // v ≠ u} → V) ⁻¹' insert u (Subtype.val '' A) = A := fun A ↦ by
    ext x
    simp [x.2]
  refine ⟨fun ⟨hS', hmin⟩ ↦ ⟨isZeroForcingSet_insert_image_of_deleteVertex hS', fun C hCS hC ↦ ?_⟩,
    fun ⟨hS, hmin⟩ ↦ ?_⟩
  · by_cases huC : u ∈ C
    · have hC' : (G.deleteVertex u).IsZeroForcingSet (Subtype.val ⁻¹' C) :=
        hT.isZeroForcingSet_deleteVertex hr hu hC huC
      have hsub : (Subtype.val : {v : V // v ≠ u} → V) ⁻¹' C ⊆ S' := by
        have hm : (Subtype.val : {v : V // v ≠ u} → V) ⁻¹' C ⊆
            (Subtype.val : {v : V // v ≠ u} → V) ⁻¹' insert u (Subtype.val '' S') :=
          Set.preimage_mono hCS.subset
        rwa [hpre_eq S'] at hm
      have hssub : (Subtype.val : {v : V // v ≠ u} → V) ⁻¹' C ⊂ S' :=
        hsub.ssubset_of_ne fun heq ↦ hCS.ne <| Set.Subset.antisymm hCS.subset fun x hx ↦ by
          rcases Set.mem_insert_iff.mp hx with rfl | ⟨y, hyS', rfl⟩
          · exact huC
          · exact Set.mem_preimage.mp (heq.symm ▸ hyS')
      exact hmin _ hssub hC'
    · have hCT_sub : C ∩ T ⊆ T \ {u} := fun x ⟨hxC, hxT⟩ ↦
        ⟨hxT, fun hxu ↦ huC ((Set.mem_singleton_iff.mp hxu) ▸ hxC)⟩
      have hTu_card : (T \ {u}).ncard + 1 = T.ncard :=
        Set.ncard_sdiff_singleton_add_one hu (Set.toFinite T)
      have hle_inter := hT.ncard_sub_one_le_ncard_inter hC
      have hCT_eq : C ∩ T = T \ {u} :=
        Set.eq_of_subset_of_ncard_le hCT_sub (by omega) (Set.toFinite _)
      obtain ⟨v, hvTu⟩ := (Set.ncard_pos (Set.toFinite (T \ {u}))).mp (by omega)
      have hvT : v ∈ T := hvTu.1
      have hvu : v ≠ u := hvTu.2
      have hvC : v ∈ C := (hCT_eq.symm ▸ hvTu).1
      have hvS' : (⟨v, hvu⟩ : {w : V // w ≠ u}) ∈ S' := by
        rcases Set.mem_insert_iff.mp (hCS.subset hvC) with h_eq | ⟨y, hyS', hy_eq⟩
        · exact (hvu h_eq).elim
        · have hyv : y = ⟨v, hvu⟩ := Subtype.ext hy_eq
          exact hyv ▸ hyS'
      have hdel_v : (G.deleteVertex v).IsZeroForcingSet
          ((Subtype.val : {w : V // w ≠ v} → V) ⁻¹' C) :=
        hT.isZeroForcingSet_deleteVertex hr hvT hC hvC
      have htwin_vu : G.AreTwins v u := (isFalseTwinSet_iff.mp hT hvT hu hvu).areTwins
      let e := deleteVertexIsoOfAreTwins htwin_vu
      let D' : Set {w : V // w ≠ u} :=
        e '' ((Subtype.val : {w : V // w ≠ v} → V) ⁻¹' C)
      have hD'_zf : (G.deleteVertex u).IsZeroForcingSet D' :=
        (e.isZeroForcingSet_image_iff _).mpr hdel_v
      have hv_not_D' : (⟨v, hvu⟩ : {w : V // w ≠ u}) ∉ D' := by
        rw [mem_image_iso_iff e]
        change ((e.symm ⟨v, hvu⟩) : V) ∈ C → False
        rw [symm_deleteVertexIsoOfAreTwins_val htwin_vu]
        simpa using huC
      have hD'_sub : D' ⊆ S' := fun y hy ↦ by
        have hy_ne : y.1 ≠ v := fun heq ↦ by
          have hyv : y = ⟨v, hvu⟩ := Subtype.ext heq
          exact hv_not_D' (hyv ▸ hy)
        have hmem : ((e.symm y) : V) ∈ C := (mem_image_iso_iff e _ y).mp hy
        rw [symm_deleteVertexIsoOfAreTwins_val htwin_vu] at hmem
        split_ifs at hmem with hy_eq
        · exact (hy_ne hy_eq).elim
        · rcases Set.mem_insert_iff.mp (hCS.subset hmem) with hyu | ⟨z, hzS', hzy⟩
          · exact (y.2 hyu).elim
          · exact (Subtype.ext hzy) ▸ hzS'
      exact hmin D' ⟨hD'_sub, fun hS'_sub ↦ hv_not_D' (hS'_sub hvS')⟩ hD'_zf
  · have hS' : (G.deleteVertex u).IsZeroForcingSet S' := by
      have h := hT.isZeroForcingSet_deleteVertex hr hu hS (Set.mem_insert u _)
      rwa [hpre_eq S'] at h
    refine ⟨hS', fun D' hD' hD'_zf ↦ ?_⟩
    obtain ⟨x, hxS', hxD'⟩ := Set.exists_of_ssubset hD'
    have hssub : insert u (Subtype.val '' D') ⊂ insert u (Subtype.val '' S') :=
      ⟨Set.insert_subset_insert (Set.image_mono hD'.subset),
        Set.not_subset.mpr ⟨x.1, Set.mem_insert_of_mem u ⟨x, hxS', rfl⟩, fun hm ↦ by
          rcases Set.mem_insert_iff.mp hm with hxu | ⟨y, hyD', hyx⟩
          · exact x.2 hxu
          · exact hxD' ((Subtype.ext hyx) ▸ hyD')⟩⟩
    exact hmin _ hssub (isZeroForcingSet_insert_image_of_deleteVertex hD'_zf)

/-- For `u ∈ T` in a false-twin set `T` of cardinality at least `3` and `S` containing `u`, `S` is
a minimal zero forcing set of `G` if and only if `S \ {u}` is a minimal zero forcing set of
`G.deleteVertex u`. -/
theorem IsFalseTwinSet.isMinimalZeroForcingSet_iff_deleteVertex [Finite V] {G : SimpleGraph V}
    {T S : Set V} {u : V} (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard) (hu : u ∈ T)
    (huS : u ∈ S) :
    G.IsMinimalZeroForcingSet S ↔
      (G.deleteVertex u).IsMinimalZeroForcingSet (Subtype.val ⁻¹' S) := by
  have heq : insert u (Subtype.val '' (Subtype.val ⁻¹' S : Set {v : V // v ≠ u})) = S := by
    ext x
    rcases eq_or_ne x u with rfl | hxu
    · simp [huS]
    · simp [hxu]
  conv_lhs => rw [← heq]
  exact (hT.isMinimalZeroForcingSet_insert_image_iff hr hu).symm

private lemma ncard_insert_image_subtype {u : V} [Finite V] (S' : Set {v : V // v ≠ u}) :
    (insert u (Subtype.val '' S')).ncard = S'.ncard + 1 := by
  have hnotmem : u ∉ Subtype.val '' S' := fun ⟨x, _, hxu⟩ ↦ x.2 hxu
  rw [Set.ncard_insert_of_notMem hnotmem (Set.toFinite _),
    Set.ncard_image_of_injective S' Subtype.val_injective]

/-- If `T` is a false-twin set of cardinality at least `3` and `u ∈ T`, then `G` has a minimal zero
forcing set of cardinality `k + 1` if and only if `G.deleteVertex u` has a minimal zero forcing set
of cardinality `k`. -/
theorem IsFalseTwinSet.exists_isMinimalZeroForcingSet_ncard_succ_iff [Finite V] {G : SimpleGraph V}
    {T : Set V} {u : V} (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard) (hu : u ∈ T) (k : ℕ) :
    (∃ S : Set V, G.IsMinimalZeroForcingSet S ∧ S.ncard = k + 1) ↔
      ∃ S' : Set {v : V // v ≠ u},
        (G.deleteVertex u).IsMinimalZeroForcingSet S' ∧ S'.ncard = k := by
  refine ⟨fun ⟨S, hS, hcard⟩ ↦ ?_, fun ⟨S', hS', hcard⟩ ↦
    ⟨insert u (Subtype.val '' S'),
      (hT.isMinimalZeroForcingSet_insert_image_iff hr hu).mp hS',
      by rw [ncard_insert_image_subtype, hcard]⟩⟩
  obtain ⟨v, hvT, hvS⟩ := hT.exists_mem_of_isZeroForcingSet (by omega) hS.1
  have hmin_v : (G.deleteVertex v).IsMinimalZeroForcingSet
      ((Subtype.val : {w : V // w ≠ v} → V) ⁻¹' S) :=
    (hT.isMinimalZeroForcingSet_iff_deleteVertex hr hvT hvS).mp hS
  have hS_eq : insert v (Subtype.val '' ((Subtype.val : {w : V // w ≠ v} → V) ⁻¹' S)) = S := by
    ext x
    rcases eq_or_ne x v with rfl | hxv
    · simp [hvS]
    · simp [hxv]
  have hcard_v : ((Subtype.val : {w : V // w ≠ v} → V) ⁻¹' S).ncard = k := by
    have := ncard_insert_image_subtype ((Subtype.val : {w : V // w ≠ v} → V) ⁻¹' S)
    rw [hS_eq, hcard] at this
    omega
  rcases eq_or_ne v u with rfl | hvu
  · exact ⟨_, hmin_v, hcard_v⟩
  · let e := deleteVertexIsoOfAreTwins (isFalseTwinSet_iff.mp hT hvT hu hvu).areTwins
    exact ⟨e '' ((Subtype.val : {w : V // w ≠ v} → V) ⁻¹' S),
      (e.isMinimalZeroForcingSet_image_iff _).mpr hmin_v,
      (Set.ncard_image_of_injective _ e.injective).trans hcard_v⟩

/-- Deleting one vertex `u` from a false-twin set of cardinality at least `3` decreases
`zeroForcingNumber` by `1`. -/
theorem IsFalseTwinSet.zeroForcingNumber_eq [Finite V] {G : SimpleGraph V}
    {T : Set V} {u : V} (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard) (hu : u ∈ T) :
    G.zeroForcingNumber = (G.deleteVertex u).zeroForcingNumber + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S', hS', hc'⟩ := (G.deleteVertex u).exists_isZeroForcingSet_ncard_eq
    exact (G.zeroForcingNumber_le_of_isZeroForcingSet
      (isZeroForcingSet_insert_image_of_deleteVertex hS')).trans_eq
      (by rw [ncard_insert_image_subtype, hc'])
  · obtain ⟨S, hS⟩ := G.exists_isMinimumZeroForcingSet
    obtain ⟨hzf, hc⟩ := isMinimumZeroForcingSet_iff_ncard_eq.mp hS
    have hmin := hS.isMinimalZeroForcingSet
    obtain ⟨v, _, hvS⟩ := hT.exists_mem_of_isZeroForcingSet (by omega) hzf
    have hpos : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨v, hvS⟩
    obtain ⟨S', hS'_min, hS'_card⟩ :=
      (hT.exists_isMinimalZeroForcingSet_ncard_succ_iff hr hu (S.ncard - 1)).mp
        ⟨S, hmin, by omega⟩
    have hle := (G.deleteVertex u).zeroForcingNumber_le_of_isZeroForcingSet hS'_min.1
    omega

/-- Deleting one vertex `u` from a false-twin set of cardinality at least `3` decreases
`upperZeroForcingNumber` by `1`. -/
theorem IsFalseTwinSet.upperZeroForcingNumber_eq [Finite V] {G : SimpleGraph V}
    {T : Set V} {u : V} (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard) (hu : u ∈ T) :
    G.upperZeroForcingNumber = (G.deleteVertex u).upperZeroForcingNumber + 1 := by
  refine le_antisymm (G.upperZeroForcingNumber_le_iff.mpr fun S hS ↦ ?_) ?_
  · obtain ⟨v, _, hvS⟩ := hT.exists_mem_of_isZeroForcingSet (by omega) hS.1
    have hpos : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨v, hvS⟩
    obtain ⟨S', hS'_min, hS'_card⟩ :=
      (hT.exists_isMinimalZeroForcingSet_ncard_succ_iff hr hu (S.ncard - 1)).mp
        ⟨S, hS, by omega⟩
    have hle := hS'_min.ncard_le_upperZeroForcingNumber
    omega
  · obtain ⟨S', hS'_min, hc'⟩ := (G.deleteVertex u).exists_isMinimalZeroForcingSet_ncard_eq
    obtain ⟨S, hS_min, hS_card⟩ :=
      (hT.exists_isMinimalZeroForcingSet_ncard_succ_iff hr hu S'.ncard).mpr ⟨S', hS'_min, rfl⟩
    have hle := hS_min.ncard_le_upperZeroForcingNumber
    omega

/-- Induced subgraph embedding `ztarLe (G.deleteVertex v) k ↪g ztarLe G (k + 1)` given by inserting
`v` into every zero forcing set of `G.deleteVertex v`. -/
def ztarLeInsertImageEmbedding [Finite V] (G : SimpleGraph V) (v : V) (k : ℕ) :
    ztarLe (G.deleteVertex v) k ↪g ztarLe G (k + 1) where
  toFun S' := ⟨insert v (Subtype.val '' S'.1),
    isZeroForcingSet_insert_image_of_deleteVertex S'.2.1,
    (ncard_insert_image_subtype S'.1).trans_le (Nat.add_le_add_right S'.2.2 1)⟩
  inj' S₁' S₂' h := Subtype.ext <| by
    have hval : insert v (Subtype.val '' S₁'.1) = insert v (Subtype.val '' S₂'.1) :=
      congrArg Subtype.val h
    ext x
    have hx := Set.ext_iff.mp hval x.1
    simpa [x.2] using hx
  map_rel_iff' {S₁' S₂'} := by
    change (ztarLe G (k + 1)).Adj ⟨insert v (Subtype.val '' S₁'.1), _⟩
      ⟨insert v (Subtype.val '' S₂'.1), _⟩ ↔ (ztarLe (G.deleteVertex v) k).Adj S₁' S₂'
    have hsd : symmDiff (insert v (Subtype.val '' S₁'.1)) (insert v (Subtype.val '' S₂'.1)) =
        Subtype.val '' symmDiff S₁'.1 S₂'.1 := by
      ext z
      rcases eq_or_ne z v with rfl | hzv
      · simp [Set.mem_symmDiff]
      · have hz₁ : z ∈ insert v (Subtype.val '' S₁'.1) ↔ (⟨z, hzv⟩ : {w // w ≠ v}) ∈ S₁'.1 := by
          simp [hzv]
        have hz₂ : z ∈ insert v (Subtype.val '' S₂'.1) ↔ (⟨z, hzv⟩ : {w // w ≠ v}) ∈ S₂'.1 := by
          simp [hzv]
        have hz₃ : z ∈ (Subtype.val '' symmDiff S₁'.1 S₂'.1 : Set V) ↔
            (⟨z, hzv⟩ : {w // w ≠ v}) ∈ symmDiff S₁'.1 S₂'.1 := by
          refine ⟨fun ⟨x, hx, hxz⟩ ↦ ?_, fun hx ↦ ⟨⟨z, hzv⟩, hx, rfl⟩⟩
          have hxz' : x = ⟨z, hzv⟩ := Subtype.ext hxz
          exact hxz' ▸ hx
        rw [hz₃, Set.mem_symmDiff, Set.mem_symmDiff, hz₁, hz₂]
    rw [ztarLe_adj, ztarLe_adj, hsd, Subtype.val_injective.injOn.encard_image]

/-- **Lemma 3.8** (`\label{l:twin-conn}`, `main.tex:1125–1127`):
if `T` is a false-twin set of cardinality at least `3` in a finite graph `G` and
`ztarLe (G.deleteVertex u) k` is connected for some `u ∈ T`, then `ztarLe G (k + 1)` is
connected. -/
theorem IsFalseTwinSet.connected_ztarLe_succ [Finite V] {G : SimpleGraph V}
    {T : Set V} {u : V} {k : ℕ} (hT : IsFalseTwinSet G T) (hr : 3 ≤ T.ncard) (hu : u ∈ T)
    (hconn : (ztarLe (G.deleteVertex u) k).Connected) :
    (ztarLe G (k + 1)).Connected := by
  have hconn_all : ∀ v ∈ T, (ztarLe (G.deleteVertex v) k).Connected := fun v hv ↦ by
    rcases eq_or_ne u v with rfl | huv
    · exact hconn
    · exact (zeroForcingParam.xtarLeCongr
        (deleteVertexIsoOfAreTwins (isFalseTwinSet_iff.mp hT hu hv huv).areTwins)
          k).connected_iff.mp hconn
  obtain ⟨S₀'⟩ := hconn.nonempty
  have : Nonempty {S : Set V // G.IsZeroForcingSet S ∧ S.ncard ≤ k + 1} :=
    ⟨ztarLeInsertImageEmbedding G u k S₀'⟩
  refine ⟨fun S₁ S₂ ↦ ?_⟩
  obtain ⟨v, hvT, hvS₁, hvS₂⟩ := hT.exists_mem_inter_of_isZeroForcingSet hr S₁.2.1 S₂.2.1
  have hS₁_eq : insert v (Subtype.val '' ((Subtype.val : {w // w ≠ v} → V) ⁻¹' S₁.1)) = S₁.1 := by
    ext x
    rcases eq_or_ne x v with rfl | hxv
    · simp [hvS₁]
    · simp [hxv]
  have hS₂_eq : insert v (Subtype.val '' ((Subtype.val : {w // w ≠ v} → V) ⁻¹' S₂.1)) = S₂.1 := by
    ext x
    rcases eq_or_ne x v with rfl | hxv
    · simp [hvS₂]
    · simp [hxv]
  have hc₁ : ((Subtype.val : {w // w ≠ v} → V) ⁻¹' S₁.1).ncard ≤ k := by
    have h1 := ncard_insert_image_subtype ((Subtype.val : {w // w ≠ v} → V) ⁻¹' S₁.1)
    have h2 := S₁.2.2
    rw [hS₁_eq] at h1
    omega
  have hc₂ : ((Subtype.val : {w // w ≠ v} → V) ⁻¹' S₂.1).ncard ≤ k := by
    have h1 := ncard_insert_image_subtype ((Subtype.val : {w // w ≠ v} → V) ⁻¹' S₂.1)
    have h2 := S₂.2.2
    rw [hS₂_eq] at h1
    omega
  let u₁' : {A : Set {w // w ≠ v} // (G.deleteVertex v).IsZeroForcingSet A ∧ A.ncard ≤ k} :=
    ⟨Subtype.val ⁻¹' S₁.1, hT.isZeroForcingSet_deleteVertex hr hvT S₁.2.1 hvS₁, hc₁⟩
  let u₂' : {A : Set {w // w ≠ v} // (G.deleteVertex v).IsZeroForcingSet A ∧ A.ncard ≤ k} :=
    ⟨Subtype.val ⁻¹' S₂.1, hT.isZeroForcingSet_deleteVertex hr hvT S₂.2.1 hvS₂, hc₂⟩
  have hmap := ((hconn_all v hvT) u₁' u₂').map (ztarLeInsertImageEmbedding G v k).toHom
  have he₁ : ztarLeInsertImageEmbedding G v k u₁' = S₁ := Subtype.ext hS₁_eq
  have he₂ : ztarLeInsertImageEmbedding G v k u₂' = S₂ := Subtype.ext hS₂_eq
  simpa [he₁, he₂] using hmap

end FalseTwinDeletion

/-! ### 3. Double Star $DS(2, 2)$ Sharpness at $|T| = 2$ (Example 3.7) -/

section DoubleStarSharpness

/-- The two left leaves `Sum.inl (some 0)` and `Sum.inl (some 1)` of `doubleStar 2 2` form a
false-twin set of cardinality `2`. -/
theorem isFalseTwinSet_doubleStar_two_inl :
    IsFalseTwinSet (doubleStar 2 2)
        ({Sum.inl (some 0), Sum.inl (some 1)} : Set (Option (Fin 2) ⊕ Option (Fin 2))) ∧
      ({Sum.inl (some 0), Sum.inl (some 1)} : Set (Option (Fin 2) ⊕ Option (Fin 2))).ncard = 2 := by
  have hne : (Sum.inl (some 0) : Option (Fin 2) ⊕ Option (Fin 2)) ≠ Sum.inl (some 1) := by decide
  have htwin : (doubleStar 2 2).IsFalseTwin (Sum.inl (some 0)) (Sum.inl (some 1)) := by
    refine ⟨hne, by simp, fun w _ _ ↦ ?_⟩
    rcases w with (_ | i) | (_ | j) <;> simp
  refine ⟨isFalseTwinSet_iff.mpr fun x hx y hy hxy ↦ ?_, Set.ncard_pair hne⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact htwin
  · exact htwin.symm
  · exact (hxy rfl).elim

private lemma isFalseTwinSet_doubleStar_two_inr :
    IsFalseTwinSet (doubleStar 2 2)
        ({Sum.inr (some 0), Sum.inr (some 1)} : Set (Option (Fin 2) ⊕ Option (Fin 2))) ∧
      ({Sum.inr (some 0), Sum.inr (some 1)} : Set (Option (Fin 2) ⊕ Option (Fin 2))).ncard = 2 := by
  have hne : (Sum.inr (some 0) : Option (Fin 2) ⊕ Option (Fin 2)) ≠ Sum.inr (some 1) := by decide
  have htwin : (doubleStar 2 2).IsFalseTwin (Sum.inr (some 0)) (Sum.inr (some 1)) := by
    refine ⟨hne, by simp, fun w _ _ ↦ ?_⟩
    rcases w with (_ | i) | (_ | j) <;> simp
  refine ⟨isFalseTwinSet_iff.mpr fun x hx y hy hxy ↦ ?_, Set.ncard_pair hne⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact htwin
  · exact htwin.symm
  · exact (hxy rfl).elim

private lemma isZeroForcingSet_doubleStar_two_two_pair :
    (doubleStar 2 2).IsZeroForcingSet
      ({Sum.inl (some 0), Sum.inr (some 0)} : Set (Option (Fin 2) ⊕ Option (Fin 2))) := by
  set G := doubleStar 2 2
  set S : Set (Option (Fin 2) ⊕ Option (Fin 2)) := {Sum.inl (some 0), Sum.inr (some 0)}
  set C := G.zeroForcingClosure S
  have hl0 : Sum.inl (some 0) ∈ C := G.subset_zeroForcingClosure S (by simp [S])
  have hr0 : Sum.inr (some 0) ∈ C := G.subset_zeroForcingClosure S (by simp [S])
  have hstep : ∀ {u v}, G.ZeroForces C u v → False := fun {u v} hzf ↦ by
    have hm : v ∈ G.zeroForcingStep C := (G.mem_zeroForcingStep C v).mpr (Or.inr ⟨u, hzf⟩)
    rw [G.zeroForcingStep_zeroForcingClosure S] at hm
    exact hzf.2.1 hm
  have hln : Sum.inl none ∈ C := by
    by_contra hnot
    exact hstep ⟨hl0, hnot, by simp [G], fun w hadj _ ↦ by
      rcases w with (_ | i) | (_ | j) <;> simp [G] at hadj ⊢⟩
  have hrn : Sum.inr none ∈ C := by
    by_contra hnot
    exact hstep ⟨hr0, hnot, by simp [G], fun w hadj _ ↦ by
      rcases w with (_ | i) | (_ | j) <;> simp [G] at hadj ⊢⟩
  have hl1 : Sum.inl (some 1) ∈ C := by
    by_contra hnot
    refine hstep ⟨hln, hnot, by simp [G], fun w hadj hwC ↦ ?_⟩
    rcases w with (_ | i) | (_ | j)
    · simp [G] at hadj
    · fin_cases i
      · exact (hwC hl0).elim
      · rfl
    · exact (hwC hrn).elim
    · simp [G] at hadj
  have hr1 : Sum.inr (some 1) ∈ C := by
    by_contra hnot
    refine hstep ⟨hrn, hnot, by simp [G], fun w hadj hwC ↦ ?_⟩
    rcases w with (_ | i) | (_ | j)
    · exact (hwC hln).elim
    · simp [G] at hadj
    · simp [G] at hadj
    · fin_cases j
      · exact (hwC hr0).elim
      · rfl
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  rcases v with (_ | i) | (_ | j)
  · exact hln
  · fin_cases i <;> assumption
  · exact hrn
  · fin_cases j <;> assumption

/-- **Example 3.7, part 1** (`main.tex:1121–1123`): `Z(DS(2, 2)) = 2`. -/
theorem zeroForcingNumber_doubleStar_two_two : (doubleStar 2 2).zeroForcingNumber = 2 := by
  refine le_antisymm ?_ ((doubleStar 2 2).le_zeroForcingNumber_iff.mpr fun S hS ↦ ?_)
  · have hne : (Sum.inl (some 0) : Option (Fin 2) ⊕ Option (Fin 2)) ≠ Sum.inr (some 0) := by simp
    exact ((doubleStar 2 2).zeroForcingNumber_le_of_isZeroForcingSet
      isZeroForcingSet_doubleStar_two_two_pair).trans_eq (Set.ncard_pair hne)
  · obtain ⟨hT₁, hc₁⟩ := isFalseTwinSet_doubleStar_two_inl
    obtain ⟨hT₂, hc₂⟩ := isFalseTwinSet_doubleStar_two_inr
    obtain ⟨u, huT, huS⟩ := hT₁.exists_mem_of_isZeroForcingSet (by omega) hS
    obtain ⟨v, hvT, hvS⟩ := hT₂.exists_mem_of_isZeroForcingSet (by omega) hS
    have huv : u ≠ v := by
      rcases huT with rfl | rfl <;> rcases hvT with rfl | rfl <;> simp
    have hle := Set.ncard_le_ncard (Set.pair_subset huS hvS) (Set.toFinite S)
    rwa [Set.ncard_pair huv] at hle

/-- **Example 3.7, part 2** (`main.tex:1121–1123`): deleting one leaf `Sum.inl (some 0)` from the
`2`-element twin set of `doubleStar 2 2` leaves `Z(DS(2, 2) - u₁) = 2`. -/
theorem zeroForcingNumber_deleteVertex_doubleStar_two_two :
    ((doubleStar 2 2).deleteVertex (Sum.inl (some 0))).zeroForcingNumber = 2 := by
  set u₀ : Option (Fin 2) ⊕ Option (Fin 2) := Sum.inl (some 0)
  set G' := (doubleStar 2 2).deleteVertex u₀
  let l1 : {w // w ≠ u₀} := ⟨Sum.inl (some 1), by decide⟩
  let cl : {w // w ≠ u₀} := ⟨Sum.inl none, by decide⟩
  let cr : {w // w ≠ u₀} := ⟨Sum.inr none, by decide⟩
  let r0 : {w // w ≠ u₀} := ⟨Sum.inr (some 0), by decide⟩
  let r1 : {w // w ≠ u₀} := ⟨Sum.inr (some 1), by decide⟩
  refine le_antisymm ?_ (G'.le_zeroForcingNumber_iff.mpr fun S' hS' ↦ ?_)
  · set B : Set {w // w ≠ u₀} := {l1, r0}
    set C := G'.zeroForcingClosure B
    have hl1 : l1 ∈ C := G'.subset_zeroForcingClosure B (by simp [B])
    have hr0 : r0 ∈ C := G'.subset_zeroForcingClosure B (by simp [B])
    have hstep : ∀ {u v}, G'.ZeroForces C u v → False := fun {u v} hzf ↦ by
      have hm : v ∈ G'.zeroForcingStep C := (G'.mem_zeroForcingStep C v).mpr (Or.inr ⟨u, hzf⟩)
      rw [G'.zeroForcingStep_zeroForcingClosure B] at hm
      exact hzf.2.1 hm
    have hcl : cl ∈ C := by
      by_contra hnot
      refine hstep ⟨hl1, hnot, by simp [G', l1, cl], fun w hadj _ ↦ Subtype.ext ?_⟩
      rcases w with ⟨(_ | i) | (_ | j), hw⟩ <;> simp [G', l1, cl] at hadj ⊢
    have hcr : cr ∈ C := by
      by_contra hnot
      refine hstep ⟨hr0, hnot, by simp [G', r0, cr], fun w hadj _ ↦ Subtype.ext ?_⟩
      rcases w with ⟨(_ | i) | (_ | j), hw⟩ <;> simp [G', r0, cr] at hadj ⊢
    have hr1 : r1 ∈ C := by
      by_contra hnot
      refine hstep ⟨hcr, hnot, by simp [G', cr, r1], fun w hadj hwC ↦ Subtype.ext ?_⟩
      rcases w with ⟨(_ | i) | (_ | j), hw⟩
      · exact (hwC hcl).elim
      · simp [G', cr] at hadj
      · simp [G', cr] at hadj
      · fin_cases j
        · exact (hwC hr0).elim
        · rfl
    have hzf : G'.IsZeroForcingSet B := Set.eq_univ_iff_forall.mpr fun w ↦ by
      rcases w with ⟨(_ | i) | (_ | j), hw⟩
      · exact hcl
      · fin_cases i
        · exact (hw rfl).elim
        · exact hl1
      · exact hcr
      · fin_cases j
        · exact hr0
        · exact hr1
    have hne : l1 ≠ r0 := by decide
    exact (G'.zeroForcingNumber_le_of_isZeroForcingSet hzf).trans_eq (Set.ncard_pair hne)
  · have htwin_r : G'.IsFalseTwin r0 r1 := by
      refine ⟨by decide, by simp [G', r0, r1], fun w _ _ ↦ ?_⟩
      rcases w with ⟨(_ | i) | (_ | j), _⟩ <;> simp [G', r0, r1]
    have hT : IsFalseTwinSet G' ({r0, r1} : Set {w // w ≠ u₀}) := by
      rw [isFalseTwinSet_iff]
      intro x hx y hy hxy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact htwin_r
      · exact htwin_r.symm
      · exact (hxy rfl).elim
    have hcardT : ({r0, r1} : Set {w // w ≠ u₀}).ncard = 2 := Set.ncard_pair (by decide)
    obtain ⟨v, hvT, hvS'⟩ := hT.exists_mem_of_isZeroForcingSet (by omega) hS'
    by_contra hlt
    have hle1 : S'.ncard ≤ 1 := by omega
    have hsub_sing : S' ⊆ {v} := fun x hx ↦ by
      by_contra hxv
      have hp := Set.ncard_le_ncard (Set.pair_subset hx hvS') (Set.toFinite S')
      rw [Set.ncard_pair hxv] at hp
      omega
    let v' : {w // w ≠ u₀} := if v = r0 then r1 else r0
    have hst : G'.IsStalledZeroForcingSet ({v, cr} : Set {w // w ≠ u₀}) :=
      (G'.isStalledZeroForcingSet_iff_two_uncolored_neighbors _).mpr fun x hx ↦ by
        rcases hx with rfl | hcr_eq
        · refine Or.inl fun w hadj ↦ ?_
          rcases hvT with rfl | rfl <;> rcases w with ⟨(_ | i) | (_ | j), hw⟩ <;>
            simp [G', r0, r1, cr] at hadj ⊢
        · rw [Set.mem_singleton_iff] at hcr_eq
          subst hcr_eq
          exact Or.inr ⟨cl, v', by rcases hvT with rfl | rfl <;> decide,
            by rcases hvT with rfl | rfl <;> decide,
            by rcases hvT with rfl | rfl <;> decide,
            by simp [G', cr, cl],
            by rcases hvT with rfl | rfl <;> simp [G', cr, v', r0, r1]⟩
    have hne_univ : ({v, cr} : Set {w // w ≠ u₀}) ≠ Set.univ := fun huniv ↦ by
      have hm : cl ∈ ({v, cr} : Set {w // w ≠ u₀}) := huniv ▸ Set.mem_univ cl
      rcases hvT with rfl | rfl <;> simp [cl, cr, r0, r1] at hm
    have hv_sub : ({v} : Set {w // w ≠ u₀}) ⊆ {v, cr} :=
      Set.singleton_subset_iff.mpr (Set.mem_insert v {cr})
    exact (hst.isFailedZeroForcingSet_of_ne_univ hne_univ).anti
      (hsub_sing.trans hv_sub) hS'

/-- **Example 3.7, sharpness witness** (`main.tex:1118–1123`):
`{Sum.inl (some 0), Sum.inr (some 0)}` is a minimum zero forcing set of `doubleStar 2 2` containing
the twin `Sum.inl (some 0)`, yet deleting `Sum.inl (some 0)` does not yield a zero forcing set of
`(doubleStar 2 2).deleteVertex (Sum.inl (some 0))`. -/
theorem not_isZeroForcingSet_deleteVertex_doubleStar_two_two :
    (doubleStar 2 2).IsZeroForcingSet
        ({Sum.inl (some 0), Sum.inr (some 0)} : Set (Option (Fin 2) ⊕ Option (Fin 2))) ∧
      ¬ ((doubleStar 2 2).deleteVertex (Sum.inl (some 0))).IsZeroForcingSet
          (Subtype.val ⁻¹'
            ({Sum.inl (some 0), Sum.inr (some 0)} : Set (Option (Fin 2) ⊕ Option (Fin 2)))) := by
  refine ⟨isZeroForcingSet_doubleStar_two_two_pair, fun hzf ↦ ?_⟩
  set u₀ : Option (Fin 2) ⊕ Option (Fin 2) := Sum.inl (some 0)
  let r0 : {w // w ≠ u₀} := ⟨Sum.inr (some 0), by decide⟩
  have hpre : (Subtype.val : {w // w ≠ u₀} → Option (Fin 2) ⊕ Option (Fin 2)) ⁻¹'
      {Sum.inl (some 0), Sum.inr (some 0)} = {r0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, r0]
    exact ⟨fun h ↦ h.resolve_left x.2, Or.inr⟩
  have hle := ((doubleStar 2 2).deleteVertex u₀).zeroForcingNumber_le_of_isZeroForcingSet hzf
  rw [zeroForcingNumber_deleteVertex_doubleStar_two_two, hpre, Set.ncard_singleton] at hle
  omega

end DoubleStarSharpness

end Papers.arxiv_2205_09668
