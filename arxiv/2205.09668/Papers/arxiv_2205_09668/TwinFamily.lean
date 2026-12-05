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

public import Papers.arxiv_2205_09668.MatchedCliques

/-!
# The Twin Graph Family $H_r$ and Connectivity Threshold Separation (`arXiv:2205.09668`)

This module formalizes the infinite twin graph family $H_r$ (`twinFamilyGraph r`, $r \ge 2$) and
proves Proposition 3.9 from Section 3 of Bong, Carlson, Curtis, Haas, and Hogben, *Isomorphisms and
properties of TAR reconfiguration graphs for zero forcing and other $X$-set parameters*
(`arXiv:2205.09668v1`):

1. **Construction and twin deletion of $H_r$ (`Figure 3.2`, `main.tex:1077–1106`)**:
   - `twinFamilyGraph r` on `Fin 6 ⊕ Fin r`: two induced $P_3$ layers completely joined together
     plus an $r$-vertex false-twin set `Set.range Sum.inr` adjacent to `{.inl 3, .inl 4, .inl 5}`.
   - Vertex-deletion isomorphism `twinFamilyDeleteInrIso` identifying $H_{r+1} - u_k \cong H_r$.
2. **Base graph $H_2$ classification and TAR connectivity**:
   - Analytic characterization of all zero forcing sets (`isZeroForcingSet_twinFamilyGraph_two_iff`)
     and all minimal zero forcing sets (`isMinimalZeroForcingSet_twinFamilyGraph_two_iff`) of $H_2$,
     establishing $Z(H_2) = 4$, $\overline{Z}(H_2) = 6$, and no minimal zero forcing set of
     size $5$.
   - Connectivity of $\mathscr{Z}_5^{\mathrm{TAR}}(H_2)$ and $\mathscr{Z}_7^{\mathrm{TAR}}(H_2)$.
3. **Inductive spectrum and connectivity thresholds for $r \ge 2$ (`Proposition 3.9`)**:
   - Minimal zero forcing set cardinalities $\{r + 2, r + 4\}$, $Z(H_r) = r + 2$, and
     $\overline{Z}(H_r) = r + 4$.
   - Connectivity of $\mathscr{Z}_{r+3}^{\mathrm{TAR}}(H_r)$ and
     $\mathscr{Z}_{r+5}^{\mathrm{TAR}}(H_r)$, disconnection at $k \le r + 2$ and $k = r + 4$, and
     $\underline{z_0}(H_r) = r + 3 < r + 5 = z_0(H_r)$.

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09668

open SimpleGraph

/-! ### 1. Construction and False-Twin Structure of $H_r$ (`twinFamilyGraph`) -/

section TwinFamily

/-- The twin graph family $H_r$ on `Fin 6 ⊕ Fin r`: vertices `Sum.inl 0, Sum.inl 1, Sum.inl 2`
induce $P_3$, vertices `Sum.inl 3, Sum.inl 4, Sum.inl 5` induce $P_3$, every vertex of the first
$P_3$ is adjacent to every vertex of the second $P_3$, and the independent twin vertices
`Sum.inr k` (`k : Fin r`) are each adjacent precisely to `{Sum.inl 3, Sum.inl 4, Sum.inl 5}`. -/
def twinFamilyGraph (r : ℕ) : SimpleGraph (Fin 6 ⊕ Fin r) where
  Adj
    | .inl i, .inl j =>
      (i.1 < 3 ∧ j.1 < 3 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      (3 ≤ i.1 ∧ 3 ≤ j.1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      (i.1 < 3 ∧ 3 ≤ j.1) ∨ (3 ≤ i.1 ∧ j.1 < 3)
    | .inl i, .inr _ => 3 ≤ i.1
    | .inr _, .inl j => 3 ≤ j.1
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => by
      rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h2, h1, h3.symm⟩
      · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
    | .inr _, .inr _ => False.elim
  loopless.irrefl
    | .inl i => by
      rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    | .inr _ => False.elim

/-- Definitional unfolding of adjacency in `twinFamilyGraph`. -/
lemma twinFamilyGraph_def (r : ℕ) :
    (twinFamilyGraph r).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j =>
        (i.1 < 3 ∧ j.1 < 3 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
        (3 ≤ i.1 ∧ 3 ≤ j.1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
        (i.1 < 3 ∧ 3 ≤ j.1) ∨ (3 ≤ i.1 ∧ j.1 < 3)
      | .inl i, .inr _ => 3 ≤ i.1
      | .inr _, .inl j => 3 ≤ j.1
      | .inr _, .inr _ => False := by exact rfl

@[simp, grind =]
lemma twinFamilyGraph_adj_inl_inl {r : ℕ} {i j : Fin 6} :
    (twinFamilyGraph r).Adj (.inl i) (.inl j) ↔
      (i.1 < 3 ∧ j.1 < 3 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      (3 ≤ i.1 ∧ 3 ≤ j.1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      (i.1 < 3 ∧ 3 ≤ j.1) ∨ (3 ≤ i.1 ∧ j.1 < 3) := by exact Iff.rfl

@[simp, grind =]
lemma twinFamilyGraph_adj_inl_inr {r : ℕ} {i : Fin 6} {k : Fin r} :
    (twinFamilyGraph r).Adj (.inl i) (.inr k) ↔ 3 ≤ i.1 := by exact Iff.rfl

@[simp, grind =]
lemma twinFamilyGraph_adj_inr_inl {r : ℕ} {k : Fin r} {j : Fin 6} :
    (twinFamilyGraph r).Adj (.inr k) (.inl j) ↔ 3 ≤ j.1 := by exact Iff.rfl

@[simp]
lemma twinFamilyGraph_adj_inr_inr {r : ℕ} {k₁ k₂ : Fin r} :
    ¬ (twinFamilyGraph r).Adj (.inr k₁) (.inr k₂) := fun h ↦ h

/-- Decidable adjacency instance for `twinFamilyGraph`. -/
instance instDecidableRelTwinFamilyGraphAdj (r : ℕ) : DecidableRel (twinFamilyGraph r).Adj
  | .inl i, .inl j => decidable_of_iff'
      ((i.1 < 3 ∧ j.1 < 3 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
       (3 ≤ i.1 ∧ 3 ≤ j.1 ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
       (i.1 < 3 ∧ 3 ≤ j.1) ∨ (3 ≤ i.1 ∧ j.1 < 3)) twinFamilyGraph_adj_inl_inl
  | .inl i, .inr _ => decidable_of_iff' (3 ≤ i.1) twinFamilyGraph_adj_inl_inr
  | .inr _, .inl j => decidable_of_iff' (3 ≤ j.1) twinFamilyGraph_adj_inr_inl
  | .inr _, .inr _ => isFalse twinFamilyGraph_adj_inr_inr

/-- No vertex of `twinFamilyGraph r` is isolated. -/
theorem not_isIsolated_twinFamilyGraph (r : ℕ) (v : Fin 6 ⊕ Fin r) :
    ¬ (twinFamilyGraph r).IsIsolated v := by
  rcases v with i | k
  · by_cases hi : i.1 < 3
    · exact fun h ↦ h (.inl 3) (by simp [hi])
    · exact fun h ↦ h (.inl 0) (by simp; omega)
  · exact fun h ↦ h (.inl 3) (by simp)

/-- For every `r : ℕ`, `twinFamilyGraph r` is connected. -/
theorem connected_twinFamilyGraph (r : ℕ) : (twinFamilyGraph r).Connected := by
  have : Nonempty (Fin 6 ⊕ Fin r) := ⟨.inl 0⟩
  have hr : ∀ v : Fin 6 ⊕ Fin r, (twinFamilyGraph r).Reachable v (.inl 3) := fun v ↦ by
    rcases v with i | k
    · by_cases hi : i.1 < 3
      · exact Adj.reachable (by simp [hi])
      · exact (Adj.reachable (by simp; omega : (twinFamilyGraph r).Adj (.inl i) (.inl 0))).trans
          (Adj.reachable (by simp))
    · exact Adj.reachable (by simp)
  exact ⟨fun u v ↦ (hr u).trans (hr v).symm⟩

/-- The right summand `Set.range Sum.inr` is a false-twin set in `twinFamilyGraph r`. -/
theorem isFalseTwinSet_twinFamilyGraph_inr (r : ℕ) :
    IsFalseTwinSet (twinFamilyGraph r) (Set.range (Sum.inr : Fin r → Fin 6 ⊕ Fin r)) := by
  rw [isFalseTwinSet_iff]
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
  refine ⟨hne, by simp, fun w _ _ ↦ ?_⟩
  rcases w with i | k₃ <;> simp

/-- The twin set `Set.range Sum.inr` in `twinFamilyGraph r` has cardinality `r`. -/
theorem ncard_range_inr_twinFamilyGraph (r : ℕ) :
    (Set.range (Sum.inr : Fin r → Fin 6 ⊕ Fin r)).ncard = r := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
    Nat.card_fin]

/-- Deleting any twin vertex `Sum.inr k` from `twinFamilyGraph (r + 1)` yields a graph canonically
isomorphic to `twinFamilyGraph r`. -/
def twinFamilyDeleteInrIso (r : ℕ) (k : Fin (r + 1)) :
    (twinFamilyGraph (r + 1)).deleteVertex (Sum.inr k) ≃g twinFamilyGraph r where
  toFun
    | ⟨.inl i, _⟩ => .inl i
    | ⟨.inr j, hj⟩ => .inr <|
      if hlt : j.1 < k.1 then ⟨j.1, by omega⟩
      else ⟨j.1 - 1, by
        have hjk : j.1 ≠ k.1 := fun h ↦ hj (congrArg Sum.inr (Fin.ext h))
        omega⟩
  invFun
    | .inl i => ⟨.inl i, Sum.inl_ne_inr⟩
    | .inr m => ⟨.inr (if m.1 < k.1 then ⟨m.1, by omega⟩ else ⟨m.1 + 1, by omega⟩), fun h ↦ by
        have hv := congrArg Fin.val (Sum.inr.inj h)
        by_cases hmk : m.1 < k.1 <;> simp [hmk] at hv <;> omega⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr j, hj⟩ => Subtype.ext <| congrArg Sum.inr <| Fin.ext <| by
      have hjk : j.1 ≠ k.1 := fun h ↦ hj (congrArg Sum.inr (Fin.ext h))
      by_cases hlt : j.1 < k.1
      · simp [hlt]
      · have hnot : ¬ j.1 - 1 < k.1 := by omega
        simp [hlt, hnot]
        omega
  right_inv
    | .inl _ => rfl
    | .inr m => congrArg Sum.inr <| Fin.ext <| by
      by_cases hlt : m.1 < k.1
      · simp [hlt]
      · have hnot : ¬ m.1 + 1 < k.1 := by omega
        simp [hlt, hnot]
  map_rel_iff' {x y} := by
    rcases x with ⟨a | j₁, _⟩ <;> rcases y with ⟨b | j₂, _⟩ <;> rfl

@[simp]
lemma twinFamilyDeleteInrIso_apply_inl (r : ℕ) (k : Fin (r + 1)) (i : Fin 6)
    (hi : (Sum.inl i : Fin 6 ⊕ Fin (r + 1)) ≠ Sum.inr k) :
    twinFamilyDeleteInrIso r k ⟨Sum.inl i, hi⟩ = Sum.inl i := by exact rfl

/-! ### 2. Zero Forcing Classification and TAR Connectivity of $H_2$ -/

private lemma isFalseTwin_twinFamilyGraph_zero_two (r : ℕ) :
    (twinFamilyGraph r).IsFalseTwin (.inl 0) (.inl 2) := by
  refine ⟨Sum.inl_injective.ne (by decide), by simp, fun w _ _ ↦ ?_⟩
  rcases w with i | k
  · fin_cases i <;> simp
  · simp

private lemma isFalseTwin_twinFamilyGraph_three_five (r : ℕ) :
    (twinFamilyGraph r).IsFalseTwin (.inl 3) (.inl 5) := by
  refine ⟨Sum.inl_injective.ne (by decide), by simp, fun w _ _ ↦ ?_⟩
  rcases w with i | k
  · fin_cases i <;> simp
  · simp

private lemma isZeroForcingSet_twinFamilyGraph_two_six {b : Fin 6} (hb : b = 3 ∨ b = 5) :
    (twinFamilyGraph 2).IsZeroForcingSet
      ({.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl b} : Set (Fin 6 ⊕ Fin 2)) := by
  set G := twinFamilyGraph 2
  set S : Set (Fin 6 ⊕ Fin 2) := {.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl b}
  set C := G.zeroForcingClosure S
  have hsub := G.subset_zeroForcingClosure S
  have hstep : ∀ {u v}, G.ZeroForces C u v → False := fun {u v} hzf ↦ by
    have hm : v ∈ G.zeroForcingStep C := (G.mem_zeroForcingStep C v).mpr (Or.inr ⟨u, hzf⟩)
    rw [G.zeroForcingStep_zeroForcingClosure S] at hm
    exact hzf.2.1 hm
  have h4 : Sum.inl 4 ∈ C := by
    by_contra hnot
    refine hstep ⟨hsub (by simp [S] : Sum.inl b ∈ S), hnot,
      by rcases hb with rfl | rfl <;> simp [G], fun w hadj hwC ↦ ?_⟩
    rcases w with i | k
    · rcases hb with rfl | rfl <;> fin_cases i <;>
        first
        | rfl
        | (simp [G] at hadj; done)
        | (exfalso; apply hwC; apply hsub; simp [S])
    · fin_cases k <;> exact (hwC (hsub (by simp [S]))).elim
  let b' : Fin 6 := if b = 3 then 5 else 3
  have hb' : Sum.inl b' ∈ C := by
    by_contra hnot
    refine hstep ⟨hsub (by simp [S] : Sum.inl 0 ∈ S), hnot,
      by rcases hb with rfl | rfl <;> simp [G, b'], fun w hadj hwC ↦ ?_⟩
    rcases w with i | k
    · rcases hb with rfl | rfl <;> fin_cases i <;>
        first
        | rfl
        | (simp [G] at hadj; done)
        | (exfalso; apply hwC; apply hsub; simp [S]; done)
        | exact (hwC h4).elim
    · simp [G] at hadj
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  rcases v with i | k
  · rcases hb with rfl | rfl <;> fin_cases i <;>
      first
      | (apply hsub; simp [S]; done)
      | exact h4
      | (dsimp [b'] at hb'; exact hb')
  · fin_cases k <;> exact hsub (by simp [S])

private lemma isZeroForcingSet_twinFamilyGraph_two_four {k : Fin 2} {b₁ b₂ a : Fin 6}
    (hb₁ : 3 ≤ b₁.1) (hb₂ : 3 ≤ b₂.1) (hb12 : b₁ ≠ b₂) (ha : a = 0 ∨ a = 2) :
    (twinFamilyGraph 2).IsZeroForcingSet
      ({.inr k, .inl b₁, .inl b₂, .inl a} : Set (Fin 6 ⊕ Fin 2)) := by
  set G := twinFamilyGraph 2
  set S : Set (Fin 6 ⊕ Fin 2) := {.inr k, .inl b₁, .inl b₂, .inl a}
  set C := G.zeroForcingClosure S
  have hsub := G.subset_zeroForcingClosure S
  have hstep : ∀ {u v}, G.ZeroForces C u v → False := fun {u v} hzf ↦ by
    have hm : v ∈ G.zeroForcingStep C := (G.mem_zeroForcingStep C v).mpr (Or.inr ⟨u, hzf⟩)
    rw [G.zeroForcingStep_zeroForcingClosure S] at hm
    exact hzf.2.1 hm
  have hB : ∀ b : Fin 6, 3 ≤ b.1 → Sum.inl b ∈ C := fun b hb ↦ by
    by_contra hnot
    refine hstep ⟨hsub (by simp [S] : Sum.inr k ∈ S), hnot, by simp [G, hb], fun w hadj hwC ↦ ?_⟩
    rcases w with z | j
    · simp only [G, twinFamilyGraph_adj_inr_inl] at hadj
      have hbb₁ : b.1 ≠ b₁.1 := fun h ↦ hnot ((Fin.ext h : b = b₁) ▸ hsub (by simp [S]))
      have hbb₂ : b.1 ≠ b₂.1 := fun h ↦ hnot ((Fin.ext h : b = b₂) ▸ hsub (by simp [S]))
      have hzb₁ : z.1 ≠ b₁.1 := fun h ↦ hwC ((Fin.ext h : z = b₁) ▸ hsub (by simp [S]))
      have hzb₂ : z.1 ≠ b₂.1 := fun h ↦ hwC ((Fin.ext h : z = b₂) ▸ hsub (by simp [S]))
      have hb12' : b₁.1 ≠ b₂.1 := Fin.val_ne_of_ne hb12
      exact congrArg Sum.inl (Fin.ext (by omega))
    · simp [G] at hadj
  have h1 : Sum.inl 1 ∈ C := by
    by_contra hnot
    refine hstep ⟨hsub (by simp [S] : Sum.inl a ∈ S), hnot,
      by rcases ha with rfl | rfl <;> simp [G], fun w hadj hwC ↦ ?_⟩
    rcases w with z | j
    · by_cases hz : 3 ≤ z.1
      · exact (hwC (hB z hz)).elim
      · have hval := twinFamilyGraph_adj_inl_inl.mp hadj
        rcases ha with rfl | rfl <;>
          exact congrArg Sum.inl (Fin.ext (by dsimp at hval; omega))
    · rcases ha with rfl | rfl <;> simp [G] at hadj
  have hA : ∀ z : Fin 6, Sum.inl z ∈ C := fun z ↦ by
    by_cases hz3 : 3 ≤ z.1
    · exact hB z hz3
    · by_contra hnot
      have hz1 : z.1 ≠ 1 := fun h ↦ hnot ((Fin.ext h : z = 1) ▸ h1)
      refine hstep ⟨h1, hnot, ?_, fun w hadj hwC ↦ ?_⟩
      · simp [G]
        omega
      · rcases w with y | j
        · by_cases hy3 : 3 ≤ y.1
          · exact (hwC (hB y hy3)).elim
          · have hy1 : y.1 ≠ 1 := fun h ↦ hwC ((Fin.ext h : y = 1) ▸ h1)
            have hza : z.1 ≠ a.1 := fun h ↦ hnot ((Fin.ext h : z = a) ▸ hsub (by simp [S]))
            have hya : y.1 ≠ a.1 := fun h ↦ hwC ((Fin.ext h : y = a) ▸ hsub (by simp [S]))
            have ha02 : a.1 = 0 ∨ a.1 = 2 := ha.imp (congrArg Fin.val) (congrArg Fin.val)
            exact congrArg Sum.inl (Fin.ext (by omega))
        · simp [G] at hadj
  have hU : ∀ j : Fin 2, Sum.inr j ∈ C := fun j ↦ by
    by_contra hnot
    refine hstep ⟨hA 3, hnot, by simp [G], fun w _ hwC ↦ ?_⟩
    rcases w with y | m
    · exact (hwC (hA y)).elim
    · have hjk : j.1 ≠ k.1 := fun h ↦ hnot ((Fin.ext h : j = k) ▸ hsub (by simp [S]))
      have hmk : m.1 ≠ k.1 := fun h ↦ hwC ((Fin.ext h : m = k) ▸ hsub (by simp [S]))
      exact congrArg Sum.inr (Fin.ext (by omega))
  exact Set.eq_univ_iff_forall.mpr fun v ↦ v.rec hA hU

/-- Analytic classification of all zero forcing sets of `twinFamilyGraph 2` ($H_2$): `S` is a zero
forcing set if and only if either `S` contains `{Sum.inl 0, Sum.inl 1, Sum.inl 2}`, both twins
`Sum.inr 0, Sum.inr 1`, and at least one of `Sum.inl 3` or `Sum.inl 5`, or `S` contains at least
one twin `Sum.inr k`, at least two vertices among `{Sum.inl 3, Sum.inl 4, Sum.inl 5}`, and at least
one of `Sum.inl 0` or `Sum.inl 2`. -/
theorem isZeroForcingSet_twinFamilyGraph_two_iff {S : Set (Fin 6 ⊕ Fin 2)} :
    (twinFamilyGraph 2).IsZeroForcingSet S ↔
      ((∀ a : Fin 6, a.1 < 3 → Sum.inl a ∈ S) ∧
        (∀ k : Fin 2, Sum.inr k ∈ S) ∧
        (Sum.inl 3 ∈ S ∨ Sum.inl 5 ∈ S)) ∨
      ((∃ k : Fin 2, Sum.inr k ∈ S) ∧
        2 ≤ {b : Fin 6 | 3 ≤ b.1 ∧ Sum.inl b ∈ S}.ncard ∧
        (Sum.inl 0 ∈ S ∨ Sum.inl 2 ∈ S)) := by
  set G := twinFamilyGraph 2
  refine ⟨fun hS ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨hnot1, hnot2⟩ := hnot
    have hk_ex : ∃ k : Fin 2, Sum.inr k ∈ S := by
      have hcard := ncard_range_inr_twinFamilyGraph 2
      obtain ⟨_, ⟨k, rfl⟩, hkS⟩ :=
        (isFalseTwinSet_twinFamilyGraph_inr 2).exists_mem_of_isZeroForcingSet (by omega) hS
      exact ⟨k, hkS⟩
    set Bset : Set (Fin 6) := {b : Fin 6 | 3 ≤ b.1 ∧ Sum.inl b ∈ S}
    by_cases hB2 : 2 ≤ Bset.ncard
    · obtain ⟨h0, h2⟩ : Sum.inl 0 ∉ S ∧ Sum.inl 2 ∉ S := hnot2 hk_ex hB2
      have htwin := isFalseTwin_twinFamilyGraph_zero_two 2
      have hst : G.IsStalledZeroForcingSet ({Sum.inl 0, Sum.inl 2}ᶜ : Set _) :=
        (G.isStalledZeroForcingSet_compl_pair_iff_isModule htwin.ne).mpr htwin.isModule
      have hne : ({Sum.inl 0, Sum.inl 2}ᶜ : Set (Fin 6 ⊕ Fin 2)) ≠ Set.univ := fun huniv ↦
        (Set.eq_univ_iff_forall.mp huniv (Sum.inl 0)) (by simp)
      have hsub : S ⊆ ({Sum.inl 0, Sum.inl 2}ᶜ : Set _) := fun x hx hm ↦ by
        rcases hm with rfl | rfl <;> [exact h0 hx; exact h2 hx]
      exact (hst.isFailedZeroForcingSet_of_ne_univ hne).anti hsub hS
    · by_cases h35 : Sum.inl 3 ∈ S ∨ Sum.inl 5 ∈ S
      · have hex_out : ∃ x : Fin 6 ⊕ Fin 2, x ∉ S ∧
            ((∃ a : Fin 6, a.1 < 3 ∧ x = Sum.inl a) ∨ (∃ k : Fin 2, x = Sum.inr k)) := by
          by_contra hall
          push Not at hall
          have hn35 := hnot1
            (fun a ha ↦ by_contra fun haS ↦ (hall (.inl a) haS).1 a ha rfl)
            (fun k ↦ by_contra fun hkS ↦ (hall (.inr k) hkS).2 k rfl)
          exact h35.elim hn35.1 hn35.2
        obtain ⟨x, hxS, hx_kind⟩ := hex_out
        have hadj_x : ∀ b : Fin 6, 3 ≤ b.1 → G.Adj (.inl b) x := fun b hb ↦ by
          rcases hx_kind with ⟨a, ha, rfl⟩ | ⟨k, rfl⟩
          · simp [G, ha, hb]
          · simp [G, hb]
        have hx_not_B : ∀ b : Fin 6, 3 ≤ b.1 → x ≠ Sum.inl b := fun b hb heq ↦ by
          rcases hx_kind with ⟨a, ha, rfl⟩ | ⟨k, rfl⟩
          · have := congrArg Fin.val (Sum.inl.inj heq); omega
          · exact Sum.inr_ne_inl heq
        rcases h35 with h3S | h5S
        · have hnot_other : ∀ b : Fin 6, 3 ≤ b.1 → b ≠ 3 → Sum.inl b ∉ S := fun b hb hne hbS ↦ by
            have hp := Set.ncard_le_ncard
              (Set.pair_subset (show (3 : Fin 6) ∈ Bset from ⟨by decide, h3S⟩) ⟨hb, hbS⟩)
              (Set.toFinite Bset)
            rw [Set.ncard_pair hne.symm] at hp
            omega
          have h4S : Sum.inl 4 ∉ S := hnot_other 4 (by decide) (by decide)
          have h5S : Sum.inl 5 ∉ S := hnot_other 5 (by decide) (by decide)
          set M : Set (Fin 6 ⊕ Fin 2) := {x, Sum.inl 4, Sum.inl 5}ᶜ
          have hsub : S ⊆ M := fun z hz hm ↦ by
            rcases hm with rfl | rfl | rfl
            · exact hxS hz
            · exact h4S hz
            · exact h5S hz
          have hne : M ≠ Set.univ := fun huniv ↦
            (Set.eq_univ_iff_forall.mp huniv (Sum.inl 4)) (by simp)
          have hst : G.IsStalledZeroForcingSet M :=
            (G.isStalledZeroForcingSet_iff_two_uncolored_neighbors M).mpr fun u hu ↦ by
              rcases u with i | k
              · by_cases hi : i.1 < 3
                · exact Or.inr ⟨.inl 4, .inl 5, by decide, by simp [M], by simp [M],
                    by simp [G, hi], by simp [G, hi]⟩
                · have hi4 : i.1 ≠ 4 := fun h ↦ by
                    have : i = 4 := Fin.ext h; subst this; exact hu (by simp)
                  have hi5 : i.1 ≠ 5 := fun h ↦ by
                    have : i = 5 := Fin.ext h; subst this; exact hu (by simp)
                  have hi3 : i = 3 := Fin.ext (by omega)
                  subst hi3
                  exact Or.inr ⟨x, .inl 4, hx_not_B 4 (by decide), by simp [M], by simp [M],
                    hadj_x 3 (by decide), by simp [G]⟩
              · exact Or.inr ⟨.inl 4, .inl 5, by decide, by simp [M], by simp [M],
                  by simp [G], by simp [G]⟩
          exact (hst.isFailedZeroForcingSet_of_ne_univ hne).anti hsub hS
        · have hnot_other : ∀ b : Fin 6, 3 ≤ b.1 → b ≠ 5 → Sum.inl b ∉ S := fun b hb hne hbS ↦ by
            have hp := Set.ncard_le_ncard
              (Set.pair_subset (show (5 : Fin 6) ∈ Bset from ⟨by decide, h5S⟩) ⟨hb, hbS⟩)
              (Set.toFinite Bset)
            rw [Set.ncard_pair hne.symm] at hp
            omega
          have h3S : Sum.inl 3 ∉ S := hnot_other 3 (by decide) (by decide)
          have h4S : Sum.inl 4 ∉ S := hnot_other 4 (by decide) (by decide)
          set M : Set (Fin 6 ⊕ Fin 2) := {x, Sum.inl 3, Sum.inl 4}ᶜ
          have hsub : S ⊆ M := fun z hz hm ↦ by
            rcases hm with rfl | rfl | rfl
            · exact hxS hz
            · exact h3S hz
            · exact h4S hz
          have hne : M ≠ Set.univ := fun huniv ↦
            (Set.eq_univ_iff_forall.mp huniv (Sum.inl 4)) (by simp)
          have hst : G.IsStalledZeroForcingSet M :=
            (G.isStalledZeroForcingSet_iff_two_uncolored_neighbors M).mpr fun u hu ↦ by
              rcases u with i | k
              · by_cases hi : i.1 < 3
                · exact Or.inr ⟨.inl 3, .inl 4, by decide, by simp [M], by simp [M],
                    by simp [G, hi], by simp [G, hi]⟩
                · have hi3 : i.1 ≠ 3 := fun h ↦ by
                    have : i = 3 := Fin.ext h; subst this; exact hu (by simp)
                  have hi4 : i.1 ≠ 4 := fun h ↦ by
                    have : i = 4 := Fin.ext h; subst this; exact hu (by simp)
                  have hi5 : i = 5 := Fin.ext (by omega)
                  subst hi5
                  exact Or.inr ⟨x, .inl 4, hx_not_B 4 (by decide), by simp [M], by simp [M],
                    hadj_x 5 (by decide), by simp [G]⟩
              · exact Or.inr ⟨.inl 3, .inl 4, by decide, by simp [M], by simp [M],
                  by simp [G], by simp [G]⟩
          exact (hst.isFailedZeroForcingSet_of_ne_univ hne).anti hsub hS
      · obtain ⟨h3, h5⟩ := not_or.mp h35
        have htwin := isFalseTwin_twinFamilyGraph_three_five 2
        have hst : G.IsStalledZeroForcingSet ({Sum.inl 3, Sum.inl 5}ᶜ : Set _) :=
          (G.isStalledZeroForcingSet_compl_pair_iff_isModule htwin.ne).mpr htwin.isModule
        have hne : ({Sum.inl 3, Sum.inl 5}ᶜ : Set (Fin 6 ⊕ Fin 2)) ≠ Set.univ := fun huniv ↦
          (Set.eq_univ_iff_forall.mp huniv (Sum.inl 3)) (by simp)
        have hsub : S ⊆ ({Sum.inl 3, Sum.inl 5}ᶜ : Set _) := fun x hx hm ↦ by
          rcases hm with rfl | rfl <;> [exact h3 hx; exact h5 hx]
        exact (hst.isFailedZeroForcingSet_of_ne_univ hne).anti hsub hS
  · rcases h with ⟨hA, hU, h3 | h5⟩ | ⟨⟨k, hk⟩, hB2, h0 | h2⟩
    · refine (isZeroForcingSet_twinFamilyGraph_two_six (Or.inl rfl)).mono fun x hx ↦ ?_
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hA 0 (by decide)
      · exact hA 1 (by decide)
      · exact hA 2 (by decide)
      · exact hU 0
      · exact hU 1
      · exact h3
    · refine (isZeroForcingSet_twinFamilyGraph_two_six (Or.inr rfl)).mono fun x hx ↦ ?_
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hA 0 (by decide)
      · exact hA 1 (by decide)
      · exact hA 2 (by decide)
      · exact hU 0
      · exact hU 1
      · exact h5
    · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ :=
        (Set.one_lt_ncard (Set.toFinite _)).mp (Nat.one_lt_two.trans_le hB2)
      refine (isZeroForcingSet_twinFamilyGraph_two_four (k := k)
        hb₁.1 hb₂.1 hb12 (Or.inl rfl)).mono fun x hx ↦ ?_
      rcases hx with rfl | rfl | rfl | rfl <;> [exact hk; exact hb₁.2; exact hb₂.2; exact h0]
    · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ :=
        (Set.one_lt_ncard (Set.toFinite _)).mp (Nat.one_lt_two.trans_le hB2)
      refine (isZeroForcingSet_twinFamilyGraph_two_four (k := k)
        hb₁.1 hb₂.1 hb12 (Or.inr rfl)).mono fun x hx ↦ ?_
      rcases hx with rfl | rfl | rfl | rfl <;> [exact hk; exact hb₁.2; exact hb₂.2; exact h2]

private lemma ncard_twinFamilyGraph_two_six {b : Fin 6} (hb : b = 3 ∨ b = 5) :
    ({Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inl b} :
      Set (Fin 6 ⊕ Fin 2)).ncard = 6 := by
  have h0 : (Sum.inl 0 : Fin 6 ⊕ Fin 2) ∉
      ({Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inl b} : Set _) := by
    rcases hb with rfl | rfl <;> decide
  have h1 : (Sum.inl 1 : Fin 6 ⊕ Fin 2) ∉
      ({Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inl b} : Set _) := by
    rcases hb with rfl | rfl <;> decide
  have h2 : (Sum.inl 2 : Fin 6 ⊕ Fin 2) ∉
      ({Sum.inr 0, Sum.inr 1, Sum.inl b} : Set _) := by
    rcases hb with rfl | rfl <;> decide
  have h3 : (Sum.inr 0 : Fin 6 ⊕ Fin 2) ∉ ({Sum.inr 1, Sum.inl b} : Set _) := by simp
  have h4 : (Sum.inr 1 : Fin 6 ⊕ Fin 2) ≠ Sum.inl b := Sum.inr_ne_inl
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
    Set.ncard_insert_of_notMem h2, Set.ncard_insert_of_notMem h3, Set.ncard_pair h4]

private lemma ncard_twinFamilyGraph_two_four {k : Fin 2} {b₁ b₂ a : Fin 6}
    (hb₁ : 3 ≤ b₁.1) (hb₂ : 3 ≤ b₂.1) (hb12 : b₁ ≠ b₂) (ha : a = 0 ∨ a = 2) :
    ({Sum.inr k, Sum.inl b₁, Sum.inl b₂, Sum.inl a} : Set (Fin 6 ⊕ Fin 2)).ncard = 4 := by
  have ha_lt : a.1 < 3 := by rcases ha with rfl | rfl <;> decide
  have hb₁a : b₁ ≠ a := fun h ↦ by rw [h] at hb₁; omega
  have hb₂a : b₂ ≠ a := fun h ↦ by rw [h] at hb₂; omega
  have h0 : (Sum.inr k : Fin 6 ⊕ Fin 2) ∉ ({Sum.inl b₁, Sum.inl b₂, Sum.inl a} : Set _) := by simp
  have h1 : (Sum.inl b₁ : Fin 6 ⊕ Fin 2) ∉ ({Sum.inl b₂, Sum.inl a} : Set _) := by
    simp [hb12, hb₁a]
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
    Set.ncard_pair (Sum.inl_injective.ne hb₂a)]

/-- The zero forcing number of `twinFamilyGraph 2` ($H_2$) is `4`. -/
theorem zeroForcingNumber_twinFamilyGraph_two : (twinFamilyGraph 2).zeroForcingNumber = 4 := by
  refine le_antisymm ?_ ((twinFamilyGraph 2).le_zeroForcingNumber_iff.mpr fun S hS ↦ ?_)
  · exact ((twinFamilyGraph 2).zeroForcingNumber_le_of_isZeroForcingSet
      (isZeroForcingSet_twinFamilyGraph_two_four (k := 0) (b₁ := 3) (b₂ := 4) (a := 0)
        (by decide) (by decide) (by decide) (Or.inl rfl))).trans_eq
      (ncard_twinFamilyGraph_two_four (by decide) (by decide) (by decide) (Or.inl rfl))
  · rcases isZeroForcingSet_twinFamilyGraph_two_iff.mp hS with
      ⟨hA, hU, h3 | h5⟩ | ⟨⟨k, hk⟩, hB2, h02⟩
    · have hsub : ({.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3} : Set _) ⊆ S := fun x hx ↦ by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA 0 (by decide)
        · exact hA 1 (by decide)
        · exact hA 2 (by decide)
        · exact hU 0
        · exact hU 1
        · exact h3
      have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
      rw [ncard_twinFamilyGraph_two_six (Or.inl rfl)] at hle
      omega
    · have hsub : ({.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 5} : Set _) ⊆ S := fun x hx ↦ by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA 0 (by decide)
        · exact hA 1 (by decide)
        · exact hA 2 (by decide)
        · exact hU 0
        · exact hU 1
        · exact h5
      have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
      rw [ncard_twinFamilyGraph_two_six (Or.inr rfl)] at hle
      omega
    · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ :=
        (Set.one_lt_ncard (Set.toFinite _)).mp (Nat.one_lt_two.trans_le hB2)
      rcases h02 with h0 | h2
      · have hsub : ({.inr k, .inl b₁, .inl b₂, .inl 0} : Set _) ⊆ S := fun x hx ↦ by
          rcases hx with rfl | rfl | rfl | rfl <;> [exact hk; exact hb₁.2; exact hb₂.2; exact h0]
        have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
        rwa [ncard_twinFamilyGraph_two_four hb₁.1 hb₂.1 hb12 (Or.inl rfl)] at hle
      · have hsub : ({.inr k, .inl b₁, .inl b₂, .inl 2} : Set _) ⊆ S := fun x hx ↦ by
          rcases hx with rfl | rfl | rfl | rfl <;> [exact hk; exact hb₁.2; exact hb₂.2; exact h2]
        have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
        rwa [ncard_twinFamilyGraph_two_four hb₁.1 hb₂.1 hb12 (Or.inr rfl)] at hle

/-- Exact classification of all minimal zero forcing sets of `twinFamilyGraph 2` ($H_2$): they are
the two `6`-element sets `{Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inl b}` for
`b ∈ {3, 5}` and the twelve `4`-element sets `{Sum.inr k, Sum.inl b₁, Sum.inl b₂, Sum.inl a}` for
`k : Fin 2`, distinct `b₁, b₂ ∈ {3, 4, 5}`, and `a ∈ {0, 2}`. -/
theorem isMinimalZeroForcingSet_twinFamilyGraph_two_iff {S : Set (Fin 6 ⊕ Fin 2)} :
    (twinFamilyGraph 2).IsMinimalZeroForcingSet S ↔
      (∃ b : Fin 6, (b = 3 ∨ b = 5) ∧
        S = {.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl b}) ∨
      (∃ (k : Fin 2) (b₁ b₂ a : Fin 6), 3 ≤ b₁.1 ∧ 3 ≤ b₂.1 ∧ b₁ ≠ b₂ ∧ (a = 0 ∨ a = 2) ∧
        S = {.inr k, .inl b₁, .inl b₂, .inl a}) := by
  have hmin_six : ∀ {b : Fin 6}, (b = 3 ∨ b = 5) →
      (twinFamilyGraph 2).IsMinimalZeroForcingSet
        ({.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl b} : Set (Fin 6 ⊕ Fin 2)) :=
    fun {b} hb ↦ by
      set S₆ : Set (Fin 6 ⊕ Fin 2) := {.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl b}
      refine ⟨isZeroForcingSet_twinFamilyGraph_two_six hb, fun C hC hzf ↦ ?_⟩
      rcases isZeroForcingSet_twinFamilyGraph_two_iff.mp hzf with ⟨hA, hU, h35⟩ | ⟨_, hB2, _⟩
      · have hsub : S₆ ⊆ C := fun x hx ↦ by
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hA 0 (by decide)
          · exact hA 1 (by decide)
          · exact hA 2 (by decide)
          · exact hU 0
          · exact hU 1
          · rcases hb with rfl | rfl
            · exact h35.resolve_right fun h5C ↦
                (by decide : Sum.inl 5 ∉ S₆) (hC.subset h5C)
            · exact h35.resolve_left fun h3C ↦
                (by decide : Sum.inl 3 ∉ S₆) (hC.subset h3C)
        exact hC.ne (Set.Subset.antisymm hC.subset hsub)
      · have hB_sub : {x : Fin 6 | 3 ≤ x.1 ∧ Sum.inl x ∈ C} ⊆ {b} := fun x ⟨hx3, hxC⟩ ↦ by
          rcases hC.subset hxC with h0 | h1 | h2 | hr0 | hr1 | hxb
          · have := congrArg Fin.val (Sum.inl.inj h0); omega
          · have := congrArg Fin.val (Sum.inl.inj h1); omega
          · have := congrArg Fin.val (Sum.inl.inj h2); omega
          · exact (Sum.inl_ne_inr hr0).elim
          · exact (Sum.inl_ne_inr hr1).elim
          · exact Set.mem_singleton_iff.mpr (Sum.inl.inj hxb)
        have hle1 := Set.ncard_le_ncard hB_sub (Set.toFinite _)
        rw [Set.ncard_singleton] at hle1
        omega
  have hmin_four : ∀ {k : Fin 2} {b₁ b₂ a : Fin 6},
      3 ≤ b₁.1 → 3 ≤ b₂.1 → b₁ ≠ b₂ → (a = 0 ∨ a = 2) →
      (twinFamilyGraph 2).IsMinimalZeroForcingSet
        ({.inr k, .inl b₁, .inl b₂, .inl a} : Set (Fin 6 ⊕ Fin 2)) :=
    fun hb₁ hb₂ hb12 ha ↦
      (isMinimumZeroForcingSet_iff_ncard_eq.mpr
        ⟨isZeroForcingSet_twinFamilyGraph_two_four hb₁ hb₂ hb12 ha,
          (ncard_twinFamilyGraph_two_four hb₁ hb₂ hb12 ha).trans
            zeroForcingNumber_twinFamilyGraph_two.symm⟩).isMinimalZeroForcingSet
  refine ⟨fun ⟨hzf, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases isZeroForcingSet_twinFamilyGraph_two_iff.mp hzf with
      ⟨hA, hU, h3 | h5⟩ | ⟨⟨k, hk⟩, hB2, ha⟩
    · have hsub : ({.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3} : Set _) ⊆ S := fun x hx ↦ by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA 0 (by decide)
        · exact hA 1 (by decide)
        · exact hA 2 (by decide)
        · exact hU 0
        · exact hU 1
        · exact h3
      exact Or.inl ⟨3, Or.inl rfl,
        (hsub.eq_of_not_ssubset fun hss ↦
          hmin _ hss (isZeroForcingSet_twinFamilyGraph_two_six (Or.inl rfl))).symm⟩
    · have hsub : ({.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 5} : Set _) ⊆ S := fun x hx ↦ by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA 0 (by decide)
        · exact hA 1 (by decide)
        · exact hA 2 (by decide)
        · exact hU 0
        · exact hU 1
        · exact h5
      exact Or.inl ⟨5, Or.inr rfl,
        (hsub.eq_of_not_ssubset fun hss ↦
          hmin _ hss (isZeroForcingSet_twinFamilyGraph_two_six (Or.inr rfl))).symm⟩
    · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ :=
        (Set.one_lt_ncard (Set.toFinite _)).mp (Nat.one_lt_two.trans_le hB2)
      rcases ha with h0 | h2
      · have hsub : ({.inr k, .inl b₁, .inl b₂, .inl 0} : Set _) ⊆ S := fun x hx ↦ by
          rcases hx with rfl | rfl | rfl | rfl <;> [exact hk; exact hb₁.2; exact hb₂.2; exact h0]
        exact Or.inr ⟨k, b₁, b₂, 0, hb₁.1, hb₂.1, hb12, Or.inl rfl,
          (hsub.eq_of_not_ssubset fun hss ↦ hmin _ hss
            (isZeroForcingSet_twinFamilyGraph_two_four hb₁.1 hb₂.1 hb12 (Or.inl rfl))).symm⟩
      · have hsub : ({.inr k, .inl b₁, .inl b₂, .inl 2} : Set _) ⊆ S := fun x hx ↦ by
          rcases hx with rfl | rfl | rfl | rfl <;> [exact hk; exact hb₁.2; exact hb₂.2; exact h2]
        exact Or.inr ⟨k, b₁, b₂, 2, hb₁.1, hb₂.1, hb12, Or.inr rfl,
          (hsub.eq_of_not_ssubset fun hss ↦ hmin _ hss
            (isZeroForcingSet_twinFamilyGraph_two_four hb₁.1 hb₂.1 hb12 (Or.inr rfl))).symm⟩
  · rcases h with ⟨b, hb, rfl⟩ | ⟨k, b₁, b₂, a, hb₁, hb₂, hb12, ha, rfl⟩
    · exact hmin_six hb
    · exact hmin_four hb₁ hb₂ hb12 ha

/-- Every minimal zero forcing set of `twinFamilyGraph 2` ($H_2$) has cardinality `4` or `6`. -/
theorem ncard_eq_of_isMinimalZeroForcingSet_twinFamilyGraph_two {S : Set (Fin 6 ⊕ Fin 2)}
    (hS : (twinFamilyGraph 2).IsMinimalZeroForcingSet S) :
    S.ncard = 4 ∨ S.ncard = 6 := by
  rcases isMinimalZeroForcingSet_twinFamilyGraph_two_iff.mp hS with
    ⟨b, hb, rfl⟩ | ⟨_, _, _, _, hb₁, hb₂, hb12, ha, rfl⟩
  · exact Or.inr (ncard_twinFamilyGraph_two_six hb)
  · exact Or.inl (ncard_twinFamilyGraph_two_four hb₁ hb₂ hb12 ha)

/-- The upper zero forcing number of `twinFamilyGraph 2` ($H_2$) is `6`. -/
theorem upperZeroForcingNumber_twinFamilyGraph_two :
    (twinFamilyGraph 2).upperZeroForcingNumber = 6 := by
  refine le_antisymm
    ((twinFamilyGraph 2).upperZeroForcingNumber_le_iff.mpr fun S hS ↦ by
      rcases ncard_eq_of_isMinimalZeroForcingSet_twinFamilyGraph_two hS with h4 | h6 <;> omega) ?_
  have hmin : (twinFamilyGraph 2).IsMinimalZeroForcingSet
      ({.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3} : Set (Fin 6 ⊕ Fin 2)) :=
    isMinimalZeroForcingSet_twinFamilyGraph_two_iff.mpr (Or.inl ⟨3, Or.inl rfl, rfl⟩)
  exact (ncard_twinFamilyGraph_two_six (Or.inl rfl)).symm.trans_le
    hmin.ncard_le_upperZeroForcingNumber

private lemma reachable_ztarLe_of_subset_common {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} {u₁ u₂ : {S : Set V // G.IsZeroForcingSet S ∧ S.ncard ≤ k}}
    {W : Set V} (h₁ : u₁.1 ⊆ W) (h₂ : u₂.1 ⊆ W) (hW : W.ncard ≤ k) :
    (ztarLe G k).Reachable u₁ u₂ :=
  let vW : {S : Set V // G.IsZeroForcingSet S ∧ S.ncard ≤ k} := ⟨W, u₁.2.1.mono h₁, hW⟩
  (zeroForcingParam.reachable_xtarLe_of_subset (T := vW) h₁).trans
    (zeroForcingParam.reachable_xtarLe_of_subset (T := vW) h₂).symm

/-- `ztarLe (twinFamilyGraph 2) 5` ($\mathscr{Z}_5^{\mathrm{TAR}}(H_2)$) is connected
(`main.tex:1077, 1139`). -/
theorem connected_ztarLe_twinFamilyGraph_two_five :
    (ztarLe (twinFamilyGraph 2) 5).Connected := by
  let B₀ : Set (Fin 6 ⊕ Fin 2) := {.inr 0, .inl 3, .inl 4, .inl 0}
  have hB₀zf : (twinFamilyGraph 2).IsZeroForcingSet B₀ :=
    isZeroForcingSet_twinFamilyGraph_two_four (by decide) (by decide) (by decide) (Or.inl rfl)
  have hB₀card : B₀.ncard = 4 :=
    ncard_twinFamilyGraph_two_four (by decide) (by decide) (by decide) (Or.inl rfl)
  let vB₀ : {S // (twinFamilyGraph 2).IsZeroForcingSet S ∧ S.ncard ≤ 5} :=
    ⟨B₀, hB₀zf, by omega⟩
  have : Nonempty {S // (twinFamilyGraph 2).IsZeroForcingSet S ∧ S.ncard ≤ 5} := ⟨vB₀⟩
  have hfour_reach : ∀ (k : Fin 2) (b₁ b₂ a : Fin 6),
      3 ≤ b₁.1 → 3 ≤ b₂.1 → b₁ ≠ b₂ → (a = 0 ∨ a = 2) →
      ∀ (hzf : (twinFamilyGraph 2).IsZeroForcingSet {.inr k, .inl b₁, .inl b₂, .inl a})
        (hc : ({.inr k, .inl b₁, .inl b₂, .inl a} : Set (Fin 6 ⊕ Fin 2)).ncard ≤ 5),
      (ztarLe (twinFamilyGraph 2) 5).Reachable
        ⟨{.inr k, .inl b₁, .inl b₂, .inl a}, hzf, hc⟩ vB₀ := by
    intro k b₁ b₂ a hb₁ hb₂ hb12 ha hzf hc
    have hc₀ := ncard_twinFamilyGraph_two_four (k := k) hb₁ hb₂ hb12 ha
    have hc₁ := ncard_twinFamilyGraph_two_four (k := 0) hb₁ hb₂ hb12 ha
    let v₀ : {S // (twinFamilyGraph 2).IsZeroForcingSet S ∧ S.ncard ≤ 5} :=
      ⟨{.inr k, .inl b₁, .inl b₂, .inl a}, hzf, hc⟩
    let v₁ : {S // (twinFamilyGraph 2).IsZeroForcingSet S ∧ S.ncard ≤ 5} :=
      ⟨{.inr 0, .inl b₁, .inl b₂, .inl a},
        isZeroForcingSet_twinFamilyGraph_two_four hb₁ hb₂ hb12 ha, hc₁.trans_le (by omega)⟩
    let v₂ : {S // (twinFamilyGraph 2).IsZeroForcingSet S ∧ S.ncard ≤ 5} :=
      ⟨{.inr 0, .inl b₁, .inl b₂, .inl 0},
        isZeroForcingSet_twinFamilyGraph_two_four hb₁ hb₂ hb12 (Or.inl rfl),
        (ncard_twinFamilyGraph_two_four (k := 0) hb₁ hb₂ hb12 (Or.inl rfl)).trans_le (by omega)⟩
    have r₀₁ : (ztarLe (twinFamilyGraph 2) 5).Reachable v₀ v₁ :=
      reachable_ztarLe_of_subset_common (Set.subset_insert (.inr 0) v₀.1)
        (fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> simp [v₀])
        ((Set.ncard_insert_le (.inr 0) v₀.1).trans (by dsimp [v₀]; omega))
    have r₁₂ : (ztarLe (twinFamilyGraph 2) 5).Reachable v₁ v₂ :=
      reachable_ztarLe_of_subset_common (Set.subset_insert (.inl 0) v₁.1)
        (fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> simp [v₁])
        ((Set.ncard_insert_le (.inl 0) v₁.1).trans (by dsimp [v₁]; omega))
    have hb_mem : ∀ b : Fin 6, 3 ≤ b.1 → (Sum.inl b : Fin 6 ⊕ Fin 2) ∈ insert (Sum.inl 5) B₀ :=
      fun b hb ↦ by
        have h345 : b = 3 ∨ b = 4 ∨ b = 5 := by
          rcases Nat.lt_trichotomy b.1 4 with hlt | heq | hgt
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (Or.inl (Fin.ext heq))
          · exact Or.inr (Or.inr (Fin.ext (by omega)))
        rcases h345 with rfl | rfl | rfl <;> simp [B₀]
    have r₂B : (ztarLe (twinFamilyGraph 2) 5).Reachable v₂ vB₀ :=
      reachable_ztarLe_of_subset_common
        (fun x hx ↦ by
          rcases hx with rfl | rfl | rfl | rfl
          · simp [B₀]
          · exact hb_mem b₁ hb₁
          · exact hb_mem b₂ hb₂
          · simp [B₀])
        (Set.subset_insert (.inl 5) B₀)
        ((Set.ncard_insert_le (.inl 5) B₀).trans (by omega))
    exact r₀₁.trans (r₁₂.trans r₂B)
  have hreach : ∀ S : {S // (twinFamilyGraph 2).IsZeroForcingSet S ∧ S.ncard ≤ 5},
      (ztarLe (twinFamilyGraph 2) 5).Reachable S vB₀ := fun S ↦ by
    obtain ⟨M, hMS, hMmin⟩ := S.2.1.exists_subset_isMinimalZeroForcingSet
    rcases isMinimalZeroForcingSet_twinFamilyGraph_two_iff.mp hMmin with
      ⟨b, hb, rfl⟩ | ⟨k, b₁, b₂, a, hb₁, hb₂, hb12, ha, rfl⟩
    · have hle := Set.ncard_le_ncard hMS (Set.toFinite S.1)
      rw [ncard_twinFamilyGraph_two_six hb] at hle
      exact absurd S.2.2 (by omega)
    · have hcM : ({.inr k, .inl b₁, .inl b₂, .inl a} : Set (Fin 6 ⊕ Fin 2)).ncard ≤ 5 :=
        (ncard_twinFamilyGraph_two_four hb₁ hb₂ hb12 ha).trans_le (by omega)
      let vM : {A // (twinFamilyGraph 2).IsZeroForcingSet A ∧ A.ncard ≤ 5} :=
        ⟨{.inr k, .inl b₁, .inl b₂, .inl a}, hMmin.1, hcM⟩
      exact (zeroForcingParam.reachable_xtarLe_of_subset (S := vM) (T := S) hMS).symm.trans
        (hfour_reach k b₁ b₂ a hb₁ hb₂ hb12 ha hMmin.1 hcM)
  exact ⟨fun S₁ S₂ ↦ (hreach S₁).trans (hreach S₂).symm⟩

/-- `ztarLe (twinFamilyGraph 2) 7` ($\mathscr{Z}_7^{\mathrm{TAR}}(H_2)$) is connected
(`main.tex:1077`). -/
theorem connected_ztarLe_twinFamilyGraph_two_seven :
    (ztarLe (twinFamilyGraph 2) 7).Connected := by
  let e57 := zeroForcingParam.xtarLeMonoEmbedding (twinFamilyGraph 2) (by omega : 5 ≤ 7)
  have he57_val : ∀ U : {S // (twinFamilyGraph 2).IsZeroForcingSet S ∧ S.ncard ≤ 5},
      (e57 U).1 = U.1 :=
    fun U ↦ zeroForcingParam.xtarLeMonoEmbedding_val (twinFamilyGraph 2) (by omega : 5 ≤ 7) U
  let B₀ : Set (Fin 6 ⊕ Fin 2) := {.inr 0, .inl 3, .inl 4, .inl 0}
  let vB₀5 : {S // (twinFamilyGraph 2).IsZeroForcingSet S ∧ S.ncard ≤ 5} :=
    ⟨B₀, isZeroForcingSet_twinFamilyGraph_two_four (by decide) (by decide) (by decide) (Or.inl rfl),
      (ncard_twinFamilyGraph_two_four (by decide) (by decide) (by decide) (Or.inl rfl)).trans_le
        (by omega)⟩
  let vB₀ : {S // (twinFamilyGraph 2).IsZeroForcingSet S ∧ S.ncard ≤ 7} := e57 vB₀5
  have : Nonempty {S // (twinFamilyGraph 2).IsZeroForcingSet S ∧ S.ncard ≤ 7} := ⟨vB₀⟩
  have hreach : ∀ S : {S // (twinFamilyGraph 2).IsZeroForcingSet S ∧ S.ncard ≤ 7},
      (ztarLe (twinFamilyGraph 2) 7).Reachable S vB₀ := fun S ↦ by
    obtain ⟨M, hMS, hMmin⟩ := S.2.1.exists_subset_isMinimalZeroForcingSet
    rcases isMinimalZeroForcingSet_twinFamilyGraph_two_iff.mp hMmin with
      ⟨b, hb, rfl⟩ | ⟨k, b₁, b₂, a, hb₁, hb₂, hb12, ha, rfl⟩
    · have hc₆ := ncard_twinFamilyGraph_two_six hb
      let vM : {A // (twinFamilyGraph 2).IsZeroForcingSet A ∧ A.ncard ≤ 7} :=
        ⟨{.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl b}, hMmin.1, hc₆.trans_le (by omega)⟩
      have hb3 : 3 ≤ b.1 := by rcases hb with rfl | rfl <;> decide
      have hb4 : b ≠ 4 := by rcases hb with rfl | rfl <;> decide
      let vM'5 : {A // (twinFamilyGraph 2).IsZeroForcingSet A ∧ A.ncard ≤ 5} :=
        ⟨{.inr 0, .inl b, .inl 4, .inl 0},
          isZeroForcingSet_twinFamilyGraph_two_four hb3 (by decide) hb4 (Or.inl rfl),
          (ncard_twinFamilyGraph_two_four hb3 (by decide) hb4 (Or.inl rfl)).trans_le (by omega)⟩
      have rSM : (ztarLe (twinFamilyGraph 2) 7).Reachable S vM :=
        (zeroForcingParam.reachable_xtarLe_of_subset (S := vM) (T := S) hMS).symm
      have rMM' : (ztarLe (twinFamilyGraph 2) 7).Reachable vM (e57 vM'5) :=
        reachable_ztarLe_of_subset_common (Set.subset_insert (.inl 4) vM.1)
          (fun x hx ↦ by
            rw [he57_val] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> simp [vM])
          ((Set.ncard_insert_le (.inl 4) vM.1).trans (by dsimp [vM]; omega))
      have rM'B : (ztarLe (twinFamilyGraph 2) 7).Reachable (e57 vM'5) vB₀ :=
        (connected_ztarLe_twinFamilyGraph_two_five vM'5 vB₀5).map e57.toHom
      exact rSM.trans (rMM'.trans rM'B)
    · let vM5 : {A // (twinFamilyGraph 2).IsZeroForcingSet A ∧ A.ncard ≤ 5} :=
        ⟨{.inr k, .inl b₁, .inl b₂, .inl a}, hMmin.1,
          (ncard_twinFamilyGraph_two_four hb₁ hb₂ hb12 ha).trans_le (by omega)⟩
      have rSM : (ztarLe (twinFamilyGraph 2) 7).Reachable S (e57 vM5) :=
        (zeroForcingParam.reachable_xtarLe_of_subset (S := e57 vM5) (T := S)
          (by rw [he57_val]; exact hMS)).symm
      exact rSM.trans ((connected_ztarLe_twinFamilyGraph_two_five vM5 vB₀5).map e57.toHom)
  exact ⟨fun S₁ S₂ ↦ (hreach S₁).trans (hreach S₂).symm⟩

/-! ### 3. Inductive Spectrum and Proposition 3.9 for All $r \ge 2$ -/

private lemma twinFamily_induct (P : ℕ → Prop) (hbase : P 2)
    (hstep : ∀ m, 2 ≤ m → ∀ {T : Set (Fin 6 ⊕ Fin (m + 1))},
      IsFalseTwinSet (twinFamilyGraph (m + 1)) T → 3 ≤ T.ncard →
      Sum.inr 0 ∈ T → P m → P (m + 1))
    {r : ℕ} (hr : 2 ≤ r) : P r := by
  induction r, hr using Nat.le_induction with
  | base => exact hbase
  | succ m hm ih =>
    have hcard := ncard_range_inr_twinFamilyGraph (m + 1)
    exact hstep m hm (isFalseTwinSet_twinFamilyGraph_inr (m + 1)) (by omega) ⟨0, rfl⟩ ih

/-- For every `r ≥ 2`, `twinFamilyGraph r` ($H_r$) admits a minimal zero forcing set of cardinality
`k` if and only if `k = r + 2` or `k = r + 4`. -/
theorem exists_isMinimalZeroForcingSet_twinFamilyGraph_ncard_iff {r k : ℕ} (hr : 2 ≤ r) :
    (∃ S : Set (Fin 6 ⊕ Fin r), (twinFamilyGraph r).IsMinimalZeroForcingSet S ∧ S.ncard = k) ↔
      k = r + 2 ∨ k = r + 4 := by
  revert k
  refine twinFamily_induct
    (fun m ↦ ∀ {k : ℕ},
      (∃ S : Set (Fin 6 ⊕ Fin m), (twinFamilyGraph m).IsMinimalZeroForcingSet S ∧ S.ncard = k) ↔
        k = m + 2 ∨ k = m + 4) ?_ ?_ hr
  · intro k
    refine ⟨fun ⟨S, hS, hk⟩ ↦ ?_, fun hk ↦ ?_⟩
    · rcases ncard_eq_of_isMinimalZeroForcingSet_twinFamilyGraph_two hS with h4 | h6 <;> omega
    · rcases hk with rfl | rfl
      · exact ⟨{.inr 0, .inl 3, .inl 4, .inl 0},
          isMinimalZeroForcingSet_twinFamilyGraph_two_iff.mpr
            (Or.inr ⟨0, 3, 4, 0, by decide, by decide, by decide, Or.inl rfl, rfl⟩),
          ncard_twinFamilyGraph_two_four (by decide) (by decide) (by decide) (Or.inl rfl)⟩
      · exact ⟨{.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3},
          isMinimalZeroForcingSet_twinFamilyGraph_two_iff.mpr (Or.inl ⟨3, Or.inl rfl, rfl⟩),
          ncard_twinFamilyGraph_two_six (Or.inl rfl)⟩
  · intro m _ _ hT hcard hu₀ ih k
    let e := twinFamilyDeleteInrIso m 0
    rcases k with _ | k
    · refine ⟨fun ⟨S, hS, hk0⟩ ↦ ?_, by omega⟩
      obtain ⟨v, _, hvS⟩ := hT.exists_mem_of_isZeroForcingSet (by omega) hS.1
      have hpos := (Set.ncard_pos (Set.toFinite S)).mpr ⟨v, hvS⟩
      omega
    · rw [hT.exists_isMinimalZeroForcingSet_ncard_succ_iff hcard hu₀ k]
      have hequiv :
          (∃ S' : Set {v // v ≠ (Sum.inr 0 : Fin 6 ⊕ Fin (m + 1))},
              ((twinFamilyGraph (m + 1)).deleteVertex (Sum.inr 0)).IsMinimalZeroForcingSet S' ∧
              S'.ncard = k) ↔
            (∃ S'' : Set (Fin 6 ⊕ Fin m),
              (twinFamilyGraph m).IsMinimalZeroForcingSet S'' ∧ S''.ncard = k) :=
        ⟨fun ⟨S', hS', hc⟩ ↦ ⟨e '' S', (e.isMinimalZeroForcingSet_image_iff S').mpr hS',
            (Set.ncard_image_of_injective S' e.injective).trans hc⟩,
          fun ⟨S'', hS'', hc⟩ ↦ ⟨e.symm '' S'',
            (e.symm.isMinimalZeroForcingSet_image_iff S'').mpr hS'',
            (Set.ncard_image_of_injective S'' e.symm.injective).trans hc⟩⟩
      rw [hequiv, ih]
      omega

/-- Every minimal zero forcing set of `twinFamilyGraph r` (`2 ≤ r`) has cardinality `r + 2` or
`r + 4`. -/
theorem ncard_eq_of_isMinimalZeroForcingSet_twinFamilyGraph {r : ℕ} (hr : 2 ≤ r)
    {S : Set (Fin 6 ⊕ Fin r)} (hS : (twinFamilyGraph r).IsMinimalZeroForcingSet S) :
    S.ncard = r + 2 ∨ S.ncard = r + 4 :=
  (exists_isMinimalZeroForcingSet_twinFamilyGraph_ncard_iff hr).mp ⟨S, hS, rfl⟩

/-- For every `r ≥ 2`, `twinFamilyGraph r` ($H_r$) has no minimal zero forcing set of intermediate
cardinality `r + 3`. -/
theorem not_exists_isMinimalZeroForcingSet_twinFamilyGraph_add_three {r : ℕ} (hr : 2 ≤ r) :
    ¬ ∃ S : Set (Fin 6 ⊕ Fin r),
        (twinFamilyGraph r).IsMinimalZeroForcingSet S ∧ S.ncard = r + 3 := by
  rw [exists_isMinimalZeroForcingSet_twinFamilyGraph_ncard_iff hr]
  omega

/-- For every `r ≥ 2`, the zero forcing number of `twinFamilyGraph r` ($H_r$) is `r + 2`. -/
theorem zeroForcingNumber_twinFamilyGraph {r : ℕ} (hr : 2 ≤ r) :
    (twinFamilyGraph r).zeroForcingNumber = r + 2 :=
  twinFamily_induct (fun m ↦ (twinFamilyGraph m).zeroForcingNumber = m + 2)
    zeroForcingNumber_twinFamilyGraph_two
    (fun m _ _ hT hcard hu₀ ih ↦ by
      rw [hT.zeroForcingNumber_eq hcard hu₀,
        (twinFamilyDeleteInrIso m 0).zeroForcingNumber_eq, ih]) hr

/-- For every `r ≥ 2`, the upper zero forcing number of `twinFamilyGraph r` ($H_r$) is `r + 4`. -/
theorem upperZeroForcingNumber_twinFamilyGraph {r : ℕ} (hr : 2 ≤ r) :
    (twinFamilyGraph r).upperZeroForcingNumber = r + 4 :=
  twinFamily_induct (fun m ↦ (twinFamilyGraph m).upperZeroForcingNumber = m + 4)
    upperZeroForcingNumber_twinFamilyGraph_two
    (fun m _ _ hT hcard hu₀ ih ↦ by
      rw [hT.upperZeroForcingNumber_eq hcard hu₀,
        (twinFamilyDeleteInrIso m 0).upperZeroForcingNumber_eq, ih]) hr

private lemma connected_ztarLe_twinFamilyGraph_add {r c : ℕ} (hr : 2 ≤ r)
    (hbase : (ztarLe (twinFamilyGraph 2) (2 + c)).Connected) :
    (ztarLe (twinFamilyGraph r) (r + c)).Connected :=
  twinFamily_induct (fun m ↦ (ztarLe (twinFamilyGraph m) (m + c)).Connected) hbase
    (fun m _ _ hT hcard hu₀ ih ↦ by
      have hdel := (zeroForcingParam.xtarLeCongr (twinFamilyDeleteInrIso m 0)
        (m + c)).connected_iff.mpr ih
      have heq : m + 1 + c = m + c + 1 := by omega
      exact heq ▸ hT.connected_ztarLe_succ hcard hu₀ hdel) hr

/-- For every `r ≥ 2`, `ztarLe (twinFamilyGraph r) (r + 3)`
($\mathscr{Z}_{r+3}^{\mathrm{TAR}}(H_r)$) is connected. -/
theorem connected_ztarLe_twinFamilyGraph_add_three {r : ℕ} (hr : 2 ≤ r) :
    (ztarLe (twinFamilyGraph r) (r + 3)).Connected :=
  connected_ztarLe_twinFamilyGraph_add hr connected_ztarLe_twinFamilyGraph_two_five

/-- For every `r ≥ 2`, `ztarLe (twinFamilyGraph r) (r + 5)`
($\mathscr{Z}_{r+5}^{\mathrm{TAR}}(H_r)$) is connected. -/
theorem connected_ztarLe_twinFamilyGraph_add_five {r : ℕ} (hr : 2 ≤ r) :
    (ztarLe (twinFamilyGraph r) (r + 5)).Connected :=
  connected_ztarLe_twinFamilyGraph_add hr connected_ztarLe_twinFamilyGraph_two_seven

/-- For every `r ≥ 2` and `k ≤ r + 2`, `ztarLe (twinFamilyGraph r) k` is disconnected. -/
theorem not_connected_ztarLe_twinFamilyGraph_le_add_two {r k : ℕ} (hr : 2 ≤ r) (hk : k ≤ r + 2) :
    ¬ (ztarLe (twinFamilyGraph r) k).Connected := by
  intro hconn
  have : Nonempty (Fin 6 ⊕ Fin r) := ⟨.inl 0⟩
  obtain ⟨⟨S₀, hS₀, hS₀k⟩⟩ := hconn.nonempty
  have hk_ge : r + 2 ≤ k :=
    (zeroForcingNumber_twinFamilyGraph hr ▸
      (twinFamilyGraph r).zeroForcingNumber_le_of_isZeroForcingSet hS₀).trans hS₀k
  have hk_eq : k = r + 2 := le_antisymm hk hk_ge
  subst hk_eq
  obtain ⟨B₁, B₂, hne, hB₁, hB₂⟩ :=
    exists_ne_isMinimumZeroForcingSet (not_isIsolated_twinFamilyGraph r)
  obtain ⟨hB₁zf, hB₁c⟩ := isMinimumZeroForcingSet_iff_ncard_eq.mp hB₁
  obtain ⟨hB₂zf, hB₂c⟩ := isMinimumZeroForcingSet_iff_ncard_eq.mp hB₂
  rw [zeroForcingNumber_twinFamilyGraph hr] at hB₁c hB₂c
  let u₁ : {A // (twinFamilyGraph r).IsZeroForcingSet A ∧ A.ncard ≤ r + 2} :=
    ⟨B₁, hB₁zf, hB₁c.le⟩
  let u₂ : {A // (twinFamilyGraph r).IsZeroForcingSet A ∧ A.ncard ≤ r + 2} :=
    ⟨B₂, hB₂zf, hB₂c.le⟩
  have hne_u : u₁ ≠ u₂ := fun h ↦ hne (congrArg Subtype.val h)
  obtain ⟨p⟩ := hconn u₁ u₂
  generalize hv : u₂ = v at p
  cases p with
  | nil => exact hne_u hv.symm
  | @cons _ w _ hadj _ =>
    rcases zeroForcingParam.xtarLe_adj_iff_insert.mp hadj with ⟨x, hxB₁, hw⟩ | ⟨x, hxw, hB₁_eq⟩
    · have hcw : w.1.ncard = r + 3 := by
        rw [hw, Set.ncard_insert_of_notMem hxB₁ (Set.toFinite B₁), hB₁c]
      exact absurd w.2.2 (by omega)
    · change B₁ = insert x w.1 at hB₁_eq
      have hss : w.1 ⊂ B₁ := by
        rw [hB₁_eq]
        exact ⟨Set.subset_insert x w.1, fun h ↦ hxw (h (Set.mem_insert x w.1))⟩
      exact hB₁.isMinimalZeroForcingSet.2 w.1 hss w.2.1

/-- For every `r ≥ 2`, `ztarLe (twinFamilyGraph r) (r + 4)`
($\mathscr{Z}_{r+4}^{\mathrm{TAR}}(H_r)$) is disconnected (exhibiting disconnection at
$\overline{Z}(H_r) = r + 4$ strictly above the first connected threshold
$\underline{z_0}(H_r) = r + 3$). -/
theorem not_connected_ztarLe_twinFamilyGraph_add_four {r : ℕ} (hr : 2 ≤ r) :
    ¬ (ztarLe (twinFamilyGraph r) (r + 4)).Connected := by
  have : Nonempty (Fin 6 ⊕ Fin r) := ⟨.inl 0⟩
  have hnot := zeroForcingParam.not_connected_xtarLe_upperXNumber (not_isIsolated_twinFamilyGraph r)
  rwa [zeroForcingParam_upperXNumber, upperZeroForcingNumber_twinFamilyGraph hr] at hnot

/-- For every `r ≥ 2`, the lower zero forcing TAR connectivity threshold of `twinFamilyGraph r`
($H_r$) is `r + 3`. -/
theorem lowerZConnNumber_twinFamilyGraph {r : ℕ} (hr : 2 ≤ r) :
    lowerZConnNumber (twinFamilyGraph r) = r + 3 := by
  rw [lowerZConnNumber_def]
  refine le_antisymm
    (zeroForcingParam.lowerXConnNumber_le_of_connected
      (connected_ztarLe_twinFamilyGraph_add_three hr)) ?_
  by_contra hlt
  exact not_connected_ztarLe_twinFamilyGraph_le_add_two hr (by omega)
    (zeroForcingParam.connected_xtarLe_lowerXConnNumber (twinFamilyGraph r))

/-- For every `r ≥ 2`, the zero forcing TAR connectivity threshold of `twinFamilyGraph r` ($H_r$)
is `r + 5`. -/
theorem zConnNumber_twinFamilyGraph {r : ℕ} (hr : 2 ≤ r) :
    zConnNumber (twinFamilyGraph r) = r + 5 := by
  have : Nonempty (Fin 6 ⊕ Fin r) := ⟨.inl 0⟩
  have hbar := upperZeroForcingNumber_twinFamilyGraph hr
  have hconn : (ztarLe (twinFamilyGraph r)
      ((twinFamilyGraph r).upperZeroForcingNumber + 1)).Connected := by
    rw [hbar]
    exact connected_ztarLe_twinFamilyGraph_add_five hr
  rw [zConnNumber_eq_upperZeroForcingNumber_add_one (not_isIsolated_twinFamilyGraph r) hconn, hbar]

/-- **Proposition 3.9** (`main.tex:1137–1140`):
for every `2 ≤ r`, `twinFamilyGraph r` ($H_r$) satisfies $Z(H_r) = r + 2$,
$\underline{z_0}(H_r) = r + 3$, $\overline{Z}(H_r) = r + 4$, and $z_0(H_r) = r + 5$; in particular
$\underline{z_0}(H_r) < z_0(H_r)$. -/
theorem zeroForcing_and_zConnNumber_twinFamilyGraph {r : ℕ} (hr : 2 ≤ r) :
    (twinFamilyGraph r).zeroForcingNumber = r + 2 ∧
      lowerZConnNumber (twinFamilyGraph r) = r + 3 ∧
      (twinFamilyGraph r).upperZeroForcingNumber = r + 4 ∧
      zConnNumber (twinFamilyGraph r) = r + 5 ∧
      lowerZConnNumber (twinFamilyGraph r) < zConnNumber (twinFamilyGraph r) := by
  refine ⟨zeroForcingNumber_twinFamilyGraph hr, lowerZConnNumber_twinFamilyGraph hr,
    upperZeroForcingNumber_twinFamilyGraph hr, zConnNumber_twinFamilyGraph hr, ?_⟩
  rw [lowerZConnNumber_twinFamilyGraph hr, zConnNumber_twinFamilyGraph hr]
  omega

end TwinFamily

end Papers.arxiv_2205_09668
