module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Paul Seymour, "Proof of a
   conjecture of Plummer and Zha", arXiv:2201.11505, https://arxiv.org/abs/2201.11505, DOI:
   https://doi.org/10.1002/jgt.22926. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11505.LocalJumps

/-!
# Jumps over Five-Holes and Cutset Structure (`C5jumps`)

Formalization of Theorem `C5jumps` from Maria Chudnovsky and Paul Seymour, *Proof of a conjecture of
Plummer and Zha* (`arXiv:2201.11505`, lines 860–990): if $G$ is a $\mathcal{P}^2$-free pentagraph
containing a $5$-hole $C$, then either some vertex of $C$ has degree two, or $G$ admits a
$P_3$-cutset, or $G$ admits a strong parity star-cutset.

## Main declarations

- `Papers.arxiv_2201_11505.IsPentagraph.exists_degree_two_or_cutset_of_fiveHole`:
  Theorem `C5jumps`, proved under standard Lean axioms.

## Source correspondence

All references are to `main.tex` (`arXiv:2201.11505`):
- Lines 869–886: Claim `(1)` (`exists_goodNumbering`), numbering $C$ so no short jumps cross
  $c_3, c_4, c_5$, no local jumps cross $c_4$, and every local jump across $c_3$ or $c_5$ meets a
  short jump.
- Lines 946–955: Sets $X_1, X_2, X_3, X_5, X$, maximal connected subgraph $D$ disjoint from
  $C \cup X$ adjacent to $c_4$, and boundary $N$.
- Lines 958–979: Claim `(2)` (`step2_both_sides`), showing $c_1, c_2 \notin N$ and
  $N \cap (X_1 \cup X_2) = \emptyset$.
- Lines 984–990: $P_3$-cutset $\{c_3, c_4, c_5\}$ or strong parity star-cutset
  $X_3 \cup \{c_3, c_4\}$ (noting that two vertices of $X_3$ sharing a common neighbor $x_1 \in X_1$
  are joined by an induced path of even length $2$ rather than $4$).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

/-! ### 1. Five-Hole Symmetries, Induced Path Helpers, and Component Separation -/

section PentagonHelpers

variable {V : Type*} {G : SimpleGraph V}

private def cRot (d : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 where
  toFun i := i + d
  invFun i := i - d
  left_inv i := by simp
  right_inv i := by simp
  map_rel_iff' := by
    have h : ∀ a b c : Fin 5, (cycleGraph 5).Adj (a + c) (b + c) ↔ (cycleGraph 5).Adj a b := by
      decide
    intro a b; exact h a b d

private def cFlip : cycleGraph 5 ≃g cycleGraph 5 where
  toFun i := 1 - i
  invFun i := 1 - i
  left_inv i := by simp
  right_inv i := by simp
  map_rel_iff' := by
    have h : ∀ a b : Fin 5, (cycleGraph 5).Adj (1 - a) (1 - b) ↔ (cycleGraph 5).Adj a b := by
      decide
    intro a b; exact h a b

private def cRefl0 : cycleGraph 5 ≃g cycleGraph 5 where
  toFun i := -i
  invFun i := -i
  left_inv i := by simp
  right_inv i := by simp
  map_rel_iff' := by
    have h : ∀ a b : Fin 5, (cycleGraph 5).Adj (-a) (-b) ↔ (cycleGraph 5).Adj a b := by decide
    intro a b; exact h a b

private lemma fh_adj {C : Set V} (e : cycleGraph 5 ≃g G.induce C) (i j : Fin 5) :
    G.Adj (e i).1 (e j).1 ↔ (cycleGraph 5).Adj i j :=
  e.map_adj_iff

private lemma fh_ne {C : Set V} (e : cycleGraph 5 ≃g G.induce C) {i j : Fin 5} (hij : i ≠ j) :
    (e i).1 ≠ (e j).1 :=
  fun h ↦ hij (e.injective (Subtype.ext h))

private lemma fh_idx {C : Set V} (e : cycleGraph 5 ≃g G.induce C) {w : V} (hw : w ∈ C) :
    ∃ k : Fin 5, (e k).1 = w :=
  ⟨e.symm ⟨w, hw⟩, congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)⟩

private lemma jump_ends_of_across {C : Set V} (e : cycleGraph 5 ≃g G.induce C)
    {i : Fin 5} {s t : V} {P : G.Walk s t} (hP : IsJumpAcross G C (e i).1 P) :
    ({s, t} : Set V) = {(e (i - 1)).1, (e (i + 1)).1} := by
  obtain ⟨hST, _, his, hit⟩ := isJumpAcross_iff.mp hP
  obtain ⟨hsC, htC, hst, _⟩ := isSTJump_iff.mp hST
  obtain ⟨a, rfl⟩ := fh_idx e hsC
  obtain ⟨b, rfl⟩ := fh_idx e htC
  have hab : a ≠ b := fun h ↦ hst (by rw [h])
  have hia : (cycleGraph 5).Adj i a := (fh_adj e i a).mp his
  have hib : (cycleGraph 5).Adj i b := (fh_adj e i b).mp hit
  have hdec : ∀ x y z : Fin 5, y ≠ z → (cycleGraph 5).Adj x y → (cycleGraph 5).Adj x z →
      (y = x - 1 ∧ z = x + 1) ∨ (y = x + 1 ∧ z = x - 1) := by decide
  rcases hdec i a b hab hia hib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Set.pair_comm _ _

private lemma snd_mem_int {u v : V} {p : G.Walk u v} (hlen : 2 ≤ p.length) :
    p.snd ∈ interiorVerts p := by
  cases p with
  | nil => simp at hlen
  | cons _ q =>
    cases q with
    | nil => simp at hlen
    | cons _ r =>
      rw [mem_interiorVerts_iff, Walk.support_cons, List.tail_cons, Walk.support_cons,
        List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]
      exact List.mem_cons_self

private lemma pen_mem_int {u v : V} {p : G.Walk u v} (hlen : 2 ≤ p.length) :
    p.penultimate ∈ interiorVerts p := by
  rw [← p.snd_reverse, ← interiorVerts_reverse]
  exact snd_mem_int (by simpa using hlen)

private lemma snd_ne_pen_of_path {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 3 ≤ p.length) : p.snd ≠ p.penultimate := by
  have h1 : (1 : ℕ) ∈ {i : ℕ | i ≤ p.length} := by simp; omega
  have h2 : p.length - 1 ∈ {i : ℕ | i ≤ p.length} := by simp
  intro heq
  have := hp.getVert_injOn h1 h2 (by simpa [Walk.penultimate] using heq)
  omega

private lemma eq_snd_of_adj_start {u v x : V} {p : G.Walk u v}
    (hp : IsInducedPath p) (hx : x ∈ interiorVerts p) (hux : G.Adj u x) : x = p.snd :=
  (isInducedPath_iff.mp hp).1.eq_snd_of_mem_edges
    ((isInducedPath_iff.mp hp).2.mem_edges p.start_mem_support
      (mem_support_of_mem_interiorVerts hx) hux)

private lemma eq_pen_of_adj_end {u v x : V} {p : G.Walk u v}
    (hp : IsInducedPath p) (hx : x ∈ interiorVerts p) (hxv : G.Adj x v) : x = p.penultimate := by
  rw [← p.snd_reverse]
  exact eq_snd_of_adj_start ((isInducedPath_reverse p).mpr hp) (by simpa using hx) hxv.symm

private lemma reachable_getVert_range {u v : V} {p : G.Walk u v} {S : Set V}
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    (hS : ∀ k, i ≤ k → k ≤ j → p.getVert k ∈ S) :
    (G.induce S).Reachable ⟨p.getVert i, hS i le_rfl hij⟩ ⟨p.getVert j, hS j hij le_rfl⟩ := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact Reachable.refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Reachable.refl _
    · have hle : i ≤ j := Nat.lt_succ_iff.mp hlt
      have hr := ih hle (by omega) (fun k hk1 hk2 ↦ hS k hk1 (by omega))
      have hadj : (G.induce S).Adj ⟨p.getVert j, hS j hle (by omega)⟩
          ⟨p.getVert (j + 1), hS (j + 1) hij le_rfl⟩ := p.adj_getVert_succ (by omega)
      exact hr.trans hadj.reachable

private lemma getVert_mem_interiorVerts {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ p.length - 1) : p.getVert k ∈ interiorVerts p := by
  refine mem_interiorVerts_of_mem_support_ne hp (p.getVert_mem_support k) ?_ ?_
  · intro heq
    have := hp.getVert_injOn (show k ∈ {i | i ≤ p.length} by simp; omega)
      (show 0 ∈ {i | i ≤ p.length} by simp) (heq.trans p.getVert_zero.symm)
    omega
  · intro heq
    have := hp.getVert_injOn (show k ∈ {i | i ≤ p.length} by simp; omega)
      (show p.length ∈ {i | i ≤ p.length} by simp) (heq.trans p.getVert_length.symm)
    omega

private lemma reachable_path_interval {u v : V} {p : G.Walk u v}
    (S : Set V) {a b : ℕ} (hb : b ≤ p.length - 1)
    (hsub : ∀ k, a ≤ k → k ≤ b → p.getVert k ∈ S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxi : ∃ i, a ≤ i ∧ i ≤ b ∧ p.getVert i = x)
    (hyj : ∃ j, a ≤ j ∧ j ≤ b ∧ p.getVert j = y) :
    (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  obtain ⟨i, hi1, hi2, rfl⟩ := hxi
  obtain ⟨j, hj1, hj2, rfl⟩ := hyj
  rcases le_total i j with hij | hji
  · exact reachable_getVert_range hij (by omega) (fun k hk1 hk2 ↦ hsub k (by omega) (by omega))
  · exact (reachable_getVert_range hji (by omega)
      (fun k hk1 hk2 ↦ hsub k (by omega) (by omega))).symm

private lemma exists_idx_of_mem_interiorVerts {u v x : V} {p : G.Walk u v} (hp : p.IsPath)
    (hx : x ∈ interiorVerts p) :
    ∃ i, 1 ≤ i ∧ i ≤ p.length - 1 ∧ p.getVert i = x := by
  obtain ⟨hxs, hxu, hxv⟩ := (mem_interiorVerts_iff_of_isPath hp).mp hx
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hxs
  have hi0 : i ≠ 0 := by rintro rfl; exact hxu (hi_eq.symm.trans p.getVert_zero)
  have hil : i ≠ p.length := by rintro rfl; exact hxv (hi_eq.symm.trans p.getVert_length)
  exact ⟨i, by omega, by omega, hi_eq⟩

private lemma getVert_one_eq_snd {u v : V} (p : G.Walk u v) : p.getVert 1 = p.snd := by
  cases p <;> rfl

private lemma getVert_ne_snd_of_two_le {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {k : ℕ} (hk2 : 2 ≤ k) (hkl : k ≤ p.length) : p.getVert k ≠ p.snd := by
  intro heq
  have := hp.getVert_injOn (show k ∈ {i | i ≤ p.length} by simp; omega)
    (show 1 ∈ {i | i ≤ p.length} by simp; omega) (heq.trans (getVert_one_eq_snd p).symm)
  omega

private lemma getVert_ne_pen_of_le {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {k : ℕ} (hkl : k ≤ p.length - 2) (hlen : 2 ≤ p.length) : p.getVert k ≠ p.penultimate := by
  intro heq
  have := hp.getVert_injOn (show k ∈ {i | i ≤ p.length} by simp; omega)
    (show p.length - 1 ∈ {i | i ≤ p.length} by simp) (by simpa [Walk.penultimate] using heq)
  omega

private lemma preconnected_interiorVerts_sdiff_snd_pen {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 3 ≤ p.length) {x y : V}
    (hx : x ∈ interiorVerts p \ {p.snd, p.penultimate})
    (hy : y ∈ interiorVerts p \ {p.snd, p.penultimate}) :
    (G.induce (interiorVerts p \ {p.snd, p.penultimate})).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have toIdx : ∀ z ∈ interiorVerts p \ {p.snd, p.penultimate},
      ∃ i, 2 ≤ i ∧ i ≤ p.length - 2 ∧ p.getVert i = z := by
    intro z ⟨hz, hzne⟩
    obtain ⟨i, hi1, hi2, rfl⟩ := exists_idx_of_mem_interiorVerts hp hz
    have h1 : i ≠ 1 := by rintro rfl; exact hzne (Or.inl (getVert_one_eq_snd p))
    have h2 : i ≠ p.length - 1 := by rintro rfl; exact hzne (Or.inr rfl)
    exact ⟨i, by omega, by omega, rfl⟩
  refine reachable_path_interval (interiorVerts p \ {p.snd, p.penultimate})
    (a := 2) (b := p.length - 2) (by omega)
    (fun k hk1 hk2 ↦ ⟨getVert_mem_interiorVerts hp (by omega) (by omega), ?_⟩)
    hx hy (toIdx x hx) (toIdx y hy)
  rintro (h1 | h2)
  · exact getVert_ne_snd_of_two_le hp hk1 (by omega) h1
  · exact getVert_ne_pen_of_le hp hk2 (by omega) h2

private lemma preconnected_interiorVerts_sdiff_pen {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 3 ≤ p.length) {x y : V}
    (hx : x ∈ interiorVerts p \ {p.penultimate})
    (hy : y ∈ interiorVerts p \ {p.penultimate}) :
    (G.induce (interiorVerts p \ {p.penultimate})).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have toIdx : ∀ z ∈ interiorVerts p \ {p.penultimate},
      ∃ i, 1 ≤ i ∧ i ≤ p.length - 2 ∧ p.getVert i = z := by
    intro z ⟨hz, hzne⟩
    obtain ⟨i, hi1, hi2, rfl⟩ := exists_idx_of_mem_interiorVerts hp hz
    have h2 : i ≠ p.length - 1 := by rintro rfl; exact hzne rfl
    exact ⟨i, hi1, by omega, rfl⟩
  exact reachable_path_interval (interiorVerts p \ {p.penultimate})
    (a := 1) (b := p.length - 2) (by omega)
    (fun k hk1 hk2 ↦ ⟨getVert_mem_interiorVerts hp hk1 (by omega),
      getVert_ne_pen_of_le hp hk2 (by omega)⟩)
    hx hy (toIdx x hx) (toIdx y hy)

private lemma preconnected_interiorVerts_sdiff_snd {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 3 ≤ p.length) {x y : V}
    (hx : x ∈ interiorVerts p \ {p.snd}) (hy : y ∈ interiorVerts p \ {p.snd}) :
    (G.induce (interiorVerts p \ {p.snd})).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have toIdx : ∀ z ∈ interiorVerts p \ {p.snd},
      ∃ i, 2 ≤ i ∧ i ≤ p.length - 1 ∧ p.getVert i = z := by
    intro z ⟨hz, hzne⟩
    obtain ⟨i, hi1, hi2, rfl⟩ := exists_idx_of_mem_interiorVerts hp hz
    have h1 : i ≠ 1 := by rintro rfl; exact hzne (getVert_one_eq_snd p)
    exact ⟨i, by omega, hi2, rfl⟩
  exact reachable_path_interval (interiorVerts p \ {p.snd})
    (a := 2) (b := p.length - 1) le_rfl
    (fun k hk1 hk2 ↦ ⟨getVert_mem_interiorVerts hp (by omega) hk2,
      getVert_ne_snd_of_two_le hp hk1 (by omega)⟩)
    hx hy (toIdx x hx) (toIdx y hy)

private lemma reachable_induce_mono {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂) {u v : S₁}
    (hr : (G.induce S₁).Reachable u v) :
    (G.induce S₂).Reachable ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ := by
  obtain ⟨q⟩ := hr
  let f : G.induce S₁ →g G.induce S₂ := ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun hadj ↦ hadj⟩
  exact ⟨q.map f⟩

private lemma preconnected_component_supp {B : Set V}
    (D_comp : (G.induce Bᶜ).ConnectedComponent)
    {a b : V} (ha : a ∈ Subtype.val '' D_comp.supp) (hb : b ∈ Subtype.val '' D_comp.supp) :
    (G.induce (Subtype.val '' D_comp.supp)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  classical
  rcases ha with ⟨a', ha', rfl⟩
  rcases hb with ⟨b', hb', rfl⟩
  have hreach : (G.induce Bᶜ).Reachable a' b' := ConnectedComponent.exact (ha'.trans hb'.symm)
  obtain ⟨w⟩ := hreach
  have hmem : ∀ z ∈ w.support, z.1 ∈ Subtype.val '' D_comp.supp := fun z hz ↦ by
    have hr : (G.induce Bᶜ).Reachable a' z := ⟨w.takeUntil z hz⟩
    exact ⟨z, (ConnectedComponent.sound hr).symm.trans ha', rfl⟩
  let f : G.induce Bᶜ →g G := (Embedding.induce Bᶜ).toHom
  exact ⟨(w.map f).induce (Subtype.val '' D_comp.supp) (fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hmem y hy)⟩

private lemma not_preconnected_of_component_boundary {B K : Set V}
    (D_comp : (G.induce Bᶜ).ConnectedComponent)
    (hKB : K ⊆ B)
    (hNK : {v ∈ B | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d} ⊆ K)
    {d₀ u : V} (hd₀ : d₀ ∈ Subtype.val '' D_comp.supp)
    (huK : u ∈ Kᶜ) (huD : u ∉ Subtype.val '' D_comp.supp) :
    ¬ (G.induce Kᶜ).Preconnected := by
  obtain ⟨hDsub, hDanti⟩ := isAnticomplete_connectedComponent_compl D_comp
  have hd₀K : d₀ ∈ Kᶜ := fun hdK ↦ hDsub hd₀ (hKB hdK)
  intro hpre
  obtain ⟨w⟩ := hpre ⟨d₀, hd₀K⟩ ⟨u, huK⟩
  have hstay : ∀ {a b : (Kᶜ : Set V)} (q : (G.induce Kᶜ).Walk a b),
      a.1 ∈ Subtype.val '' D_comp.supp → b.1 ∈ Subtype.val '' D_comp.supp := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hxD
      refine ih ?_
      by_contra hyD
      by_cases hyB : y.1 ∈ B
      · exact y.2 (hNK ⟨hyB, x.1, hxD, hxy.symm⟩)
      · exact (isAnticomplete_iff.mp hDanti).2 hxD ⟨hyB, hyD⟩ hxy
  exact huD (hstay w hd₀)

private lemma isInducedPath_two' {u a v : V} (hua : G.Adj u a) (hav : G.Adj a v)
    (hne : u ≠ v) (hnuv : ¬ G.Adj u v) :
    IsInducedPath (Walk.cons hua (Walk.cons hav Walk.nil)) := by
  rw [isInducedPath_iff]
  refine ⟨by simp [hua.ne, hav.ne, hne],
    Walk.isChordless_iff_forall_mem_edges.mpr fun x y hx hy hadj ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx hy
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
    Sym2.eq_iff]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    (try exact absurd rfl hadj.ne) <;> (try exact absurd hadj hnuv) <;>
    (try exact absurd hadj.symm hnuv) <;> simp

private lemma isInducedPath_four {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne04 : v₀ ≠ v₄)
    (hne13 : v₁ ≠ v₃) (hne14 : v₁ ≠ v₄) (hne24 : v₂ ≠ v₄)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn04 : ¬ G.Adj v₀ v₄)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    IsInducedPath (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 Walk.nil)))) := by
  rw [isInducedPath_iff]
  refine ⟨by simp [h01.ne, h12.ne, h23.ne, h34.ne, hne02, hne03, hne04, hne13, hne14, hne24],
    Walk.isChordless_iff_forall_mem_edges.mpr fun x y hx hy hadj ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx hy
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
    Sym2.eq_iff]
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl hadj.ne) <;>
    (try exact absurd hadj hn02) <;> (try exact absurd hadj.symm hn02) <;>
    (try exact absurd hadj hn03) <;> (try exact absurd hadj.symm hn03) <;>
    (try exact absurd hadj hn04) <;> (try exact absurd hadj.symm hn04) <;>
    (try exact absurd hadj hn13) <;> (try exact absurd hadj.symm hn13) <;>
    (try exact absurd hadj hn14) <;> (try exact absurd hadj.symm hn14) <;>
    (try exact absurd hadj hn24) <;> (try exact absurd hadj.symm hn24) <;> simp

end PentagonHelpers

/-! ### 2. Step (1): Good Numbering of the Five-Hole -/

section Step1Numbering

variable {V : Type*} {G : SimpleGraph V}

private def HasShortAcross (G : SimpleGraph V) (C : Set V) (c : V) : Prop :=
  ∃ s t : V, ∃ P : G.Walk s t, IsShortJumpAcross G C c P

private def HasLocalAcross (G : SimpleGraph V) (C : Set V) (c : V) : Prop :=
  ∃ s t : V, ∃ P : G.Walk s t, IsLocalJumpAcross G C c P

private def InShortJump (G : SimpleGraph V) (C : Set V) : Set V :=
  {x : V | ∃ s t : V, ∃ P : G.Walk s t, IsShortJump G C P ∧ x ∈ interiorVerts P}

private def IsGoodNumbering (G : SimpleGraph V) (C : Set V)
    (e : cycleGraph 5 ≃g G.induce C) : Prop :=
  ¬ HasShortAcross G C (e 2).1 ∧
  ¬ HasShortAcross G C (e 3).1 ∧
  ¬ HasShortAcross G C (e 4).1 ∧
  ¬ HasLocalAcross G C (e 3).1 ∧
  (∀ ⦃s t : V⦄ (P : G.Walk s t), IsLocalJumpAcross G C (e 2).1 P →
    (interiorVerts P ∩ InShortJump G C).Nonempty) ∧
  (∀ ⦃s t : V⦄ (P : G.Walk s t), IsLocalJumpAcross G C (e 4).1 P →
    (interiorVerts P ∩ InShortJump G C).Nonempty)

private lemma isGoodNumbering_flip {C : Set V} {e : cycleGraph 5 ≃g G.induce C}
    (hg : IsGoodNumbering G C e) : IsGoodNumbering G C (cFlip.trans e) := by
  rcases hg with ⟨hs2, hs3, hs4, hl3, hm2, hm4⟩
  have h2 : (cFlip.trans e 2).1 = (e 4).1 := by
    change (e (cFlip 2)).1 = (e 4).1; rw [show cFlip 2 = 4 by decide]
  have h3 : (cFlip.trans e 3).1 = (e 3).1 := by
    change (e (cFlip 3)).1 = (e 3).1; rw [show cFlip 3 = 3 by decide]
  have h4 : (cFlip.trans e 4).1 = (e 2).1 := by
    change (e (cFlip 4)).1 = (e 2).1; rw [show cFlip 4 = 2 by decide]
  exact ⟨h2 ▸ hs4, h3 ▸ hs3, h4 ▸ hs2, h3 ▸ hl3, fun _ _ P hP ↦ hm4 P (h2 ▸ hP),
    fun _ _ P hP ↦ hm2 P (h4 ▸ hP)⟩

private lemma hasLocalAcross_of_hasShortAcross (hG : IsPentagraph G) {C : Set V}
    (hC : IsFiveHole G C) {c : V} (hs : HasShortAcross G C c) : HasLocalAcross G C c := by
  obtain ⟨s, t, P, hP⟩ := hs
  have hST := (isJumpAcross_iff.mp (isShortJumpAcross_iff.mp hP).1).1
  have hshort : IsShortJump G C P := isShortJump_iff.mpr ⟨hST, (isShortJumpAcross_iff.mp hP).2⟩
  have hno := (hST.isShortJump_iff_no_other_neighbor hG hC).mp hshort
  refine ⟨s, t, P, isLocalJumpAcross_iff.mpr ⟨(isShortJumpAcross_iff.mp hP).1, ?_⟩⟩
  rintro w ⟨hwC, hwnot⟩ x hx hwx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwnot
  exact hno w hwC hwnot.2.1 hwnot.2.2 x hx hwx

private lemma localJumps_of_nonadj_across [Finite V] (hG : IsPentagraph G)
    (hnoP2 : IsEmpty (petersenTwo ↪g G)) {C : Set V} (hC : IsFiveHole G C)
    (e : cycleGraph 5 ≃g G.induce C) {i j m : Fin 5}
    (hij : i ≠ j) (hnadj : ¬ (cycleGraph 5).Adj i j)
    (him : (cycleGraph 5).Adj i m) (hjm : (cycleGraph 5).Adj j m)
    {s₁ t₁ s₂ t₂ : V} {P₁ : G.Walk s₁ t₁} {P₂ : G.Walk s₂ t₂}
    (hP₁ : IsLocalJumpAcross G C (e i).1 P₁) (hP₂ : IsLocalJumpAcross G C (e j).1 P₂) :
    (∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C (e m).1 Q ∧
      interiorVerts Q ⊆ interiorVerts P₁ ∪ interiorVerts P₂) ∧
      ¬ IsShortJump G C P₁ ∧ ¬ IsShortJump G C P₂ := by
  have he1 := jump_ends_of_across e (isLocalJumpAcross_iff.mp hP₁).1
  have he2 := jump_ends_of_across e (isLocalJumpAcross_iff.mp hP₂).1
  have hpair_inter : ({s₁, t₁} : Set V) ∩ {s₂, t₂} = {(e m).1} := by
    rw [he1, he2]
    have hdec : ∀ a b c k : Fin 5, a ≠ b → ¬ (cycleGraph 5).Adj a b →
        (cycleGraph 5).Adj a c → (cycleGraph 5).Adj b c →
        ((k = a - 1 ∨ k = a + 1) ∧ (k = b - 1 ∨ k = b + 1) ↔ k = c) := by decide
    ext w
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hwC : w ∈ C := by rcases h1 with rfl | rfl <;> exact (e _).2
      obtain ⟨k, rfl⟩ := fh_idx e hwC
      have hk1 : k = i - 1 ∨ k = i + 1 := h1.imp (fun h ↦ e.injective (Subtype.ext h))
        (fun h ↦ e.injective (Subtype.ext h))
      have hk2 : k = j - 1 ∨ k = j + 1 := h2.imp (fun h ↦ e.injective (Subtype.ext h))
        (fun h ↦ e.injective (Subtype.ext h))
      rw [(hdec i j m k hij hnadj him hjm).mp ⟨hk1, hk2⟩]
    · rintro rfl
      obtain ⟨hm1, hm2⟩ := (hdec i j m m hij hnadj him hjm).mpr rfl
      exact ⟨hm1.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h]),
        hm2.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h])⟩
  exact hG.exists_shortJumpAcross_of_localJumps hnoP2 hC
    (isLocalJump_iff.mpr ⟨(e i).1, hP₁⟩) (isLocalJump_iff.mpr ⟨(e j).1, hP₂⟩) hpair_inter

private lemma not_hasShortAcross_of_nonadj_local [Finite V] (hG : IsPentagraph G)
    (hnoP2 : IsEmpty (petersenTwo ↪g G)) {C : Set V} (hC : IsFiveHole G C)
    (e : cycleGraph 5 ≃g G.induce C) {i j : Fin 5}
    (hij : i ≠ j) (hnadj : ¬ (cycleGraph 5).Adj i j)
    (hj : HasLocalAcross G C (e j).1) : ¬ HasShortAcross G C (e i).1 := by
  intro hi
  have hm_ex : ∀ a b : Fin 5, a ≠ b → ¬ (cycleGraph 5).Adj a b →
      ∃ c : Fin 5, (cycleGraph 5).Adj a c ∧ (cycleGraph 5).Adj b c := by decide
  obtain ⟨m, him, hjm⟩ := hm_ex i j hij hnadj
  obtain ⟨s₁, t₁, P₁, hP₁⟩ := hi
  obtain ⟨s₂, t₂, P₂, hP₂⟩ := hj
  have hST₁ := (isJumpAcross_iff.mp (isShortJumpAcross_iff.mp hP₁).1).1
  have hshort₁ : IsShortJump G C P₁ := isShortJump_iff.mpr ⟨hST₁, (isShortJumpAcross_iff.mp hP₁).2⟩
  have hno₁ := (hST₁.isShortJump_iff_no_other_neighbor hG hC).mp hshort₁
  have hloc₁ : IsLocalJumpAcross G C (e i).1 P₁ :=
    isLocalJumpAcross_iff.mpr ⟨(isShortJumpAcross_iff.mp hP₁).1, fun w ⟨hwC, hwnot⟩ x hx hwx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwnot
      exact hno₁ w hwC hwnot.2.1 hwnot.2.2 x hx hwx⟩
  exact (localJumps_of_nonadj_across hG hnoP2 hC e hij hnadj him hjm hloc₁ hP₂).2.1 hshort₁

private lemma exists_goodNumbering [Finite V] (hG : IsPentagraph G)
    (hnoP2 : IsEmpty (petersenTwo ↪g G)) {C : Set V} (hC : IsFiveHole G C) :
    ∃ e : cycleGraph 5 ≃g G.induce C, IsGoodNumbering G C e := by
  classical
  obtain ⟨e₀'⟩ := isFiveHole_iff.mp hC
  let e₀ : cycleGraph 5 ≃g G.induce C := e₀'.symm
  by_cases hclique : ∀ i j : Fin 5, HasLocalAcross G C (e₀ i).1 → HasLocalAcross G C (e₀ j).1 →
      i = j ∨ (cycleGraph 5).Adj i j
  · have hrot : ∃ d : Fin 5, ∀ k : Fin 5, HasLocalAcross G C (e₀ k).1 → k = d ∨ k = d + 1 := by
      have hfin : ∀ P : Fin 5 → Bool,
          (∀ i j : Fin 5, P i = true → P j = true → i = j ∨ (cycleGraph 5).Adj i j) →
          ∃ d : Fin 5, ∀ k : Fin 5, P k = true → k = d ∨ k = d + 1 := by decide
      obtain ⟨d, hd⟩ := hfin (fun k ↦ decide (HasLocalAcross G C (e₀ k).1)) (fun i j hi hj ↦
        hclique i j (of_decide_eq_true hi) (of_decide_eq_true hj))
      exact ⟨d, fun k hk ↦ hd k (decide_eq_true hk)⟩
    obtain ⟨d, hd⟩ := hrot
    refine ⟨(cRot d).trans e₀, ?_⟩
    have hnotL : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → ¬ HasLocalAcross G C ((cRot d).trans e₀ j).1 := by
      intro j hj0 hj1 hloc
      rcases hd (j + d) hloc with heq | heq
      · exact hj0 (add_right_cancel (by simpa using heq : j + d = 0 + d))
      · exact hj1 (add_right_cancel (by simpa [add_comm] using heq : j + d = 1 + d))
    have h2 := hnotL 2 (by decide) (by decide)
    have h3 := hnotL 3 (by decide) (by decide)
    have h4 := hnotL 4 (by decide) (by decide)
    exact ⟨fun hs ↦ h2 (hasLocalAcross_of_hasShortAcross hG hC hs),
      fun hs ↦ h3 (hasLocalAcross_of_hasShortAcross hG hC hs),
      fun hs ↦ h4 (hasLocalAcross_of_hasShortAcross hG hC hs),
      h3, fun _ _ P hP ↦ absurd ⟨_, _, P, hP⟩ h2, fun _ _ P hP ↦ absurd ⟨_, _, P, hP⟩ h4⟩
  · push Not at hclique
    obtain ⟨i, j, hiL, hjL, hij, hnij⟩ := hclique
    have hrot : ∃ d : Fin 5,
        (HasLocalAcross G C ((cRot d).trans e₀ 1).1 ∧
          HasLocalAcross G C ((cRot d).trans e₀ 4).1) := by
      have hdec : ∀ a b : Fin 5, a ≠ b → ¬ (cycleGraph 5).Adj a b →
          ∃ d : Fin 5, (1 + d = a ∧ 4 + d = b) ∨ (1 + d = b ∧ 4 + d = a) := by decide
      obtain ⟨d, hd⟩ := hdec i j hij hnij
      refine ⟨d, ?_⟩
      rcases hd with ⟨h1, h4⟩ | ⟨h1, h4⟩
      · exact ⟨by simpa [cRot, h1] using hiL, by simpa [cRot, h4] using hjL⟩
      · exact ⟨by simpa [cRot, h1] using hjL, by simpa [cRot, h4] using hiL⟩
    obtain ⟨d, h1L, h4L⟩ := hrot
    let e := (cRot d).trans e₀
    obtain ⟨s₁, t₁, P₁, hP₁⟩ := h1L
    obtain ⟨s₂, t₂, P₂, hP₂⟩ := h4L
    obtain ⟨⟨s', t', Q, hQ, _⟩, _, _⟩ := localJumps_of_nonadj_across hG hnoP2 hC e (i := 1)
      (j := 4) (m := 0) (by decide) (by decide) (by decide) (by decide) hP₁ hP₂
    have h0S : HasShortAcross G C (e 0).1 := ⟨s', t', Q, hQ⟩
    have h2notL : ¬ HasLocalAcross G C (e 2).1 := fun h2L ↦
      not_hasShortAcross_of_nonadj_local hG hnoP2 hC e (i := 0) (j := 2) (by decide) (by decide)
        h2L h0S
    have h3notL : ¬ HasLocalAcross G C (e 3).1 := fun h3L ↦
      not_hasShortAcross_of_nonadj_local hG hnoP2 hC e (i := 0) (j := 3) (by decide) (by decide)
        h3L h0S
    have h1notS : ¬ HasShortAcross G C (e 1).1 :=
      not_hasShortAcross_of_nonadj_local hG hnoP2 hC e (i := 1) (j := 4) (by decide) (by decide)
        ⟨s₂, t₂, P₂, hP₂⟩
    have h4notS : ¬ HasShortAcross G C (e 4).1 :=
      not_hasShortAcross_of_nonadj_local hG hnoP2 hC e (i := 4) (j := 1) (by decide) (by decide)
        ⟨s₁, t₁, P₁, hP₁⟩
    have hor : (∀ ⦃s t : V⦄ (P : G.Walk s t), IsLocalJumpAcross G C (e 4).1 P →
          (interiorVerts P ∩ InShortJump G C).Nonempty) ∨
        (∀ ⦃s t : V⦄ (P : G.Walk s t), IsLocalJumpAcross G C (e 1).1 P →
          (interiorVerts P ∩ InShortJump G C).Nonempty) := by
      by_contra hboth
      rw [not_or] at hboth
      push Not at hboth
      obtain ⟨⟨a₁, b₁, R₁, hR₁, hR₁e⟩, ⟨a₂, b₂, R₂, hR₂, hR₂e⟩⟩ := hboth
      obtain ⟨⟨sq, tq, Q', hQ', hQ'sub⟩, _, _⟩ := localJumps_of_nonadj_across hG hnoP2 hC e
        (i := 4) (j := 1) (m := 0) (by decide) (by decide) (by decide) (by decide) hR₁ hR₂
      have hQ'len : Q'.length = 3 := (isShortJumpAcross_iff.mp hQ').2
      have hQ'sh : IsShortJump G C Q' :=
        isShortJump_iff.mpr ⟨(isJumpAcross_iff.mp (isShortJumpAcross_iff.mp hQ').1).1, hQ'len⟩
      have hsnd_int : Q'.snd ∈ interiorVerts Q' := snd_mem_int (by omega)
      have hsnd_sh : Q'.snd ∈ InShortJump G C := ⟨sq, tq, Q', hQ'sh, hsnd_int⟩
      rcases hQ'sub hsnd_int with hmem | hmem
      · have hne : (interiorVerts R₁ ∩ InShortJump G C).Nonempty := ⟨Q'.snd, hmem, hsnd_sh⟩
        exact Set.not_nonempty_empty (hR₁e ▸ hne)
      · have hne : (interiorVerts R₂ ∩ InShortJump G C).Nonempty := ⟨Q'.snd, hmem, hsnd_sh⟩
        exact Set.not_nonempty_empty (hR₂e ▸ hne)
    rcases hor with h4meet | h1meet
    · exact ⟨e, fun hs ↦ h2notL (hasLocalAcross_of_hasShortAcross hG hC hs),
        fun hs ↦ h3notL (hasLocalAcross_of_hasShortAcross hG hC hs), h4notS, h3notL,
        fun _ _ P hP ↦ absurd ⟨_, _, P, hP⟩ h2notL, h4meet⟩
    · refine ⟨cRefl0.trans e, ?_⟩
      have h2r : (cRefl0.trans e 2).1 = (e 3).1 := by
        change (e (cRefl0 2)).1 = (e 3).1; rw [show cRefl0 2 = 3 by decide]
      have h3r : (cRefl0.trans e 3).1 = (e 2).1 := by
        change (e (cRefl0 3)).1 = (e 2).1; rw [show cRefl0 3 = 2 by decide]
      have h4r : (cRefl0.trans e 4).1 = (e 1).1 := by
        change (e (cRefl0 4)).1 = (e 1).1; rw [show cRefl0 4 = 1 by decide]
      exact ⟨fun hs ↦ h3notL (hasLocalAcross_of_hasShortAcross hG hC (h2r ▸ hs)),
        fun hs ↦ h2notL (hasLocalAcross_of_hasShortAcross hG hC (h3r ▸ hs)),
        h4r ▸ h1notS, h3r ▸ h2notL,
        fun _ _ P hP ↦ absurd ⟨_, _, P, h2r ▸ hP⟩ h3notL,
        fun _ _ P hP ↦ h1meet P (h4r ▸ hP)⟩

end Step1Numbering

/-! ### 3. Short-Jump Attachment Sets $X_1, X_2, X_3, X_5, X$ -/

section ShortJumpSets

variable {V : Type*} {G : SimpleGraph V}

private def shortAdjSet (G : SimpleGraph V) (C : Set V) (c s : V) : Set V :=
  {x : V | G.Adj s x ∧ ∃ a b : V, ∃ P : G.Walk a b, IsShortJumpAcross G C c P ∧ x ∈ interiorVerts P}

private abbrev setX1 (G : SimpleGraph V) (C : Set V) (e : cycleGraph 5 ≃g G.induce C) : Set V :=
  shortAdjSet G C (e 1).1 (e 0).1

private abbrev setX3 (G : SimpleGraph V) (C : Set V) (e : cycleGraph 5 ≃g G.induce C) : Set V :=
  shortAdjSet G C (e 1).1 (e 2).1

private abbrev setX2 (G : SimpleGraph V) (C : Set V) (e : cycleGraph 5 ≃g G.induce C) : Set V :=
  shortAdjSet G C (e 0).1 (e 1).1

private abbrev setX5 (G : SimpleGraph V) (C : Set V) (e : cycleGraph 5 ≃g G.induce C) : Set V :=
  shortAdjSet G C (e 0).1 (e 4).1

private def setX (G : SimpleGraph V) (C : Set V) (e : cycleGraph 5 ≃g G.induce C) : Set V :=
  setX1 G C e ∪ setX2 G C e ∪ setX3 G C e ∪ setX5 G C e

private lemma notMem_C_of_mem_shortAdjSet {C : Set V} {c s x : V}
    (hx : x ∈ shortAdjSet G C c s) : x ∉ C := by
  obtain ⟨_, _, _, P, hP, hxP⟩ := hx
  exact (isSTJump_iff.mp (isJumpAcross_iff.mp (isShortJumpAcross_iff.mp hP).1).1).2.2.2.2.2 hxP

private lemma unique_C_adj_of_mem_shortAdjSet (hG : IsPentagraph G) {C : Set V}
    (hC : IsFiveHole G C) {c s x : V} (hsC : s ∈ C) (hx : x ∈ shortAdjSet G C c s)
    {w : V} (hwC : w ∈ C) (hwx : G.Adj w x) : w = s :=
  hG.unique_neighbor_in_fiveHole hC (notMem_C_of_mem_shortAdjSet hx) hwC hsC hwx.symm hx.1.symm

private lemma mem_X_subset_inShortJump {C : Set V} {e : cycleGraph 5 ≃g G.induce C} :
    setX G C e ⊆ InShortJump G C := by
  have sub : ∀ {c s : V}, shortAdjSet G C c s ⊆ InShortJump G C := by
    rintro c s x ⟨_, a, b, P, hP, hxP⟩
    exact ⟨a, b, P, isShortJump_iff.mpr
      ⟨(isJumpAcross_iff.mp (isShortJumpAcross_iff.mp hP).1).1,
        (isShortJumpAcross_iff.mp hP).2⟩, hxP⟩
  rintro x (((hx | hx) | hx) | hx) <;> exact sub hx

private lemma setX_eq_inShortJump (hG : IsPentagraph G) {C : Set V} (hC : IsFiveHole G C)
    {e : cycleGraph 5 ≃g G.induce C} (hg : IsGoodNumbering G C e) :
    setX G C e = InShortJump G C := by
  refine Set.Subset.antisymm mem_X_subset_inShortJump fun x hx ↦ ?_
  obtain ⟨a, b, P, hPsh, hxP⟩ := hx
  obtain ⟨_, c, hPc⟩ := hPsh.isLocalJump hG hC
  have hcC : c ∈ C := (isJumpAcross_iff.mp (isShortJumpAcross_iff.mp hPc).1).2.1
  obtain ⟨k, rfl⟩ := fh_idx e hcC
  have hP_path := (isInducedPath_iff.mp
    (isSTJump_iff.mp (isShortJump_iff.mp hPsh).1).2.2.2.2.1).1
  obtain ⟨u, v, _, _, _, hint_eq, hau, _, hvb⟩ :=
    interiorVerts_length_three hP_path (isShortJump_iff.mp hPsh).2
  have hends := jump_ends_of_across e (isShortJumpAcross_iff.mp hPc).1
  have hab : (a = (e (k - 1)).1 ∧ b = (e (k + 1)).1) ∨ (a = (e (k + 1)).1 ∧ b = (e (k - 1)).1) := by
    have ha : a ∈ ({(e (k - 1)).1, (e (k + 1)).1} : Set V) := hends ▸ Set.mem_insert a {b}
    have hb : b ∈ ({(e (k - 1)).1, (e (k + 1)).1} : Set V) :=
      hends ▸ Set.mem_insert_of_mem a rfl
    have hne := (isSTJump_iff.mp (isShortJump_iff.mp hPsh).1).2.2.1
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (ha.trans hb.symm) hne
  have hx_adj : G.Adj (e (k - 1)).1 x ∨ G.Adj (e (k + 1)).1 x := by
    rw [hint_eq] at hxP
    rcases hxP with rfl | rfl <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hau
    · exact Or.inr hau
    · exact Or.inr hvb.symm
    · exact Or.inl hvb.symm
  have hk01 : k = 0 ∨ k = 1 := by
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := k.isLt; omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd ⟨a, b, P, hPc⟩ hg.1
    · exact absurd ⟨a, b, P, hPc⟩ hg.2.1
    · exact absurd ⟨a, b, P, hPc⟩ hg.2.2.1
  rcases hk01 with rfl | rfl
  · rcases hx_adj with h4x | h1x
    · rw [show (0 : Fin 5) - 1 = 4 by decide] at h4x
      exact Or.inr ⟨h4x, a, b, P, hPc, hxP⟩
    · rw [show (0 : Fin 5) + 1 = 1 by decide] at h1x
      exact Or.inl (Or.inl (Or.inr ⟨h1x, a, b, P, hPc, hxP⟩))
  · rcases hx_adj with h0x | h2x
    · rw [show (1 : Fin 5) - 1 = 0 by decide] at h0x
      exact Or.inl (Or.inl (Or.inl ⟨h0x, a, b, P, hPc, hxP⟩))
    · rw [show (1 : Fin 5) + 1 = 2 by decide] at h2x
      exact Or.inl (Or.inr ⟨h2x, a, b, P, hPc, hxP⟩)

private lemma exists_X1_adj_of_mem_X3 (hG : IsPentagraph G) {C : Set V} (hC : IsFiveHole G C)
    {e : cycleGraph 5 ≃g G.induce C} {x₃ : V} (hx₃ : x₃ ∈ setX3 G C e) :
    ∃ x₁ ∈ setX1 G C e, G.Adj x₃ x₁ := by
  obtain ⟨hx₃_adj, a, b, P, hP, hx₃P⟩ := hx₃
  have hST := (isJumpAcross_iff.mp (isShortJumpAcross_iff.mp hP).1).1
  have hP_path := (isInducedPath_iff.mp (isSTJump_iff.mp hST).2.2.2.2.1).1
  obtain ⟨u, v, _, huP, hvP, hint_eq, hau, huv, hvb⟩ :=
    interiorVerts_length_three hP_path (isShortJumpAcross_iff.mp hP).2
  have hends := jump_ends_of_across e (isShortJumpAcross_iff.mp hP).1
  have hab : (a = (e 0).1 ∧ b = (e 2).1) ∨ (a = (e 2).1 ∧ b = (e 0).1) := by
    have ha : a ∈ ({(e 0).1, (e 2).1} : Set V) := by
      simpa using (hends ▸ Set.mem_insert a {b} : a ∈ ({(e (1 - 1)).1, (e (1 + 1)).1} : Set V))
    have hb : b ∈ ({(e 0).1, (e 2).1} : Set V) := by
      simpa using (hends ▸ Set.mem_insert_of_mem a rfl :
        b ∈ ({(e (1 - 1)).1, (e (1 + 1)).1} : Set V))
    have hne := (isSTJump_iff.mp hST).2.2.1
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (ha.trans hb.symm) hne
  have hx₃_notC : x₃ ∉ C := (isSTJump_iff.mp hST).2.2.2.2.2 hx₃P
  rw [hint_eq] at hx₃P
  rcases hx₃P with rfl | rfl <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (hG.unique_neighbor_in_fiveHole hC hx₃_notC (e 0).2 (e 2).2 hau.symm hx₃_adj.symm)
      (fh_ne e (by decide))
  · exact ⟨v, ⟨hvb.symm, _, _, P, hP, hvP⟩, huv⟩
  · exact ⟨u, ⟨hau, _, _, P, hP, huP⟩, huv.symm⟩
  · exact absurd (hG.unique_neighbor_in_fiveHole hC hx₃_notC (e 0).2 (e 2).2 hvb hx₃_adj.symm)
      (fh_ne e (by decide))

private lemma setX_not_adj_c3 (hG : IsPentagraph G) {C : Set V} (hC : IsFiveHole G C)
    {e : cycleGraph 5 ≃g G.induce C} {x : V} (hx : x ∈ setX G C e) : ¬ G.Adj (e 3).1 x := by
  intro hadj
  rcases hx with ((hx | hx) | hx) | hx
  · exact fh_ne e (by decide) (unique_C_adj_of_mem_shortAdjSet hG hC (e 0).2 hx (e 3).2 hadj)
  · exact fh_ne e (by decide) (unique_C_adj_of_mem_shortAdjSet hG hC (e 1).2 hx (e 3).2 hadj)
  · exact fh_ne e (by decide) (unique_C_adj_of_mem_shortAdjSet hG hC (e 2).2 hx (e 3).2 hadj)
  · exact fh_ne e (by decide) (unique_C_adj_of_mem_shortAdjSet hG hC (e 4).2 hx (e 3).2 hadj)

private lemma setX_flip {C : Set V} (e : cycleGraph 5 ≃g G.induce C) :
    setX1 G C (cFlip.trans e) = setX2 G C e ∧
    setX2 G C (cFlip.trans e) = setX1 G C e ∧
    setX3 G C (cFlip.trans e) = setX5 G C e ∧
    setX5 G C (cFlip.trans e) = setX3 G C e ∧
    setX G C (cFlip.trans e) = setX G C e := by
  have h0 : cFlip 0 = 1 := by decide
  have h1 : cFlip 1 = 0 := by decide
  have h2 : cFlip 2 = 4 := by decide
  have h4 : cFlip 4 = 2 := by decide
  have hx1 : setX1 G C (cFlip.trans e) = setX2 G C e := by simp [setX1, setX2, h0, h1]
  have hx2 : setX2 G C (cFlip.trans e) = setX1 G C e := by simp [setX1, setX2, h0, h1]
  have hx3 : setX3 G C (cFlip.trans e) = setX5 G C e := by simp [setX3, setX5, h1, h2]
  have hx5 : setX5 G C (cFlip.trans e) = setX3 G C e := by simp [setX3, setX5, h0, h4]
  refine ⟨hx1, hx2, hx3, hx5, ?_⟩
  simp only [setX, hx1, hx2, hx3, hx5]
  ext x; simp only [Set.mem_union]; tauto

end ShortJumpSets

/-! ### 4. Step (2) and Construction of Cutsets -/

section Step2AndCutsets

variable {V : Type*} {G : SimpleGraph V}

private lemma step2_one_side [Finite V] (hG : IsPentagraph G)
    (hnoP2 : IsEmpty (petersenTwo ↪g G)) {C : Set V} (hC : IsFiveHole G C)
    {e : cycleGraph 5 ≃g G.induce C} (hg : IsGoodNumbering G C e)
    (D_comp : (G.induce (C ∪ InShortJump G C)ᶜ).ConnectedComponent)
    {d₀ : V} (hd₀ : d₀ ∈ Subtype.val '' D_comp.supp) (hc3d₀ : G.Adj (e 3).1 d₀) :
    (e 0).1 ∉ {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d} ∧
    Disjoint {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d}
      (setX1 G C e) := by
  let X := InShortJump G C
  let D := Subtype.val '' D_comp.supp
  let N := {v ∈ C ∪ X | ∃ d ∈ D, G.Adj v d}
  have hDsub : D ⊆ (C ∪ X)ᶜ := (isAnticomplete_connectedComponent_compl D_comp).1
  have hDconn : ∀ ⦃a b : V⦄ (ha : a ∈ D) (hb : b ∈ D), (G.induce D).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
    fun _ _ ha hb ↦ preconnected_component_supp D_comp ha hb
  by_contra hbad
  rw [not_and_or, Set.not_disjoint_iff] at hbad
  have hP_ex : ∃ P : G.Walk (e 3).1 (e 0).1,
      IsInducedPath P ∧ interiorVerts P ⊆ D ∪ setX1 G C e := by
    have h30_ne : (e 3).1 ≠ (e 0).1 := fh_ne e (by decide)
    have h30_nadj : ¬ G.Adj (e 3).1 (e 0).1 :=
      fun h ↦ (by decide : ¬ (cycleGraph 5).Adj 3 0) ((fh_adj e 3 0).mp h)
    rcases hbad with hc0N | ⟨x₁, hx₁N, hx₁⟩
    · rw [not_not] at hc0N
      obtain ⟨_, d₁, hd₁, hc0d₁⟩ := hc0N
      obtain ⟨P, hP, _, hPint⟩ := exists_isInducedPath_interior_subset (D ∪ setX1 G C e)
        h30_ne h30_nadj (Or.inl hd₀) (Or.inl hd₁) hc3d₀ hc0d₁.symm
        (reachable_induce_mono Set.subset_union_left (hDconn hd₀ hd₁))
      exact ⟨P, hP, hPint⟩
    · obtain ⟨_, d₁, hd₁, hx₁d₁⟩ := hx₁N
      have hr : (G.induce (D ∪ setX1 G C e)).Reachable ⟨d₀, Or.inl hd₀⟩ ⟨x₁, Or.inr hx₁⟩ :=
        (reachable_induce_mono Set.subset_union_left (hDconn hd₀ hd₁)).trans
          (show (G.induce (D ∪ setX1 G C e)).Adj ⟨d₁, Or.inl hd₁⟩ ⟨x₁, Or.inr hx₁⟩ from
            hx₁d₁.symm).reachable
      obtain ⟨P, hP, _, hPint⟩ := exists_isInducedPath_interior_subset (D ∪ setX1 G C e)
        h30_ne h30_nadj (Or.inl hd₀) (Or.inr hx₁) hc3d₀ hx₁.1.symm hr
      exact ⟨P, hP, hPint⟩
  obtain ⟨P, hP_ind, hP_int⟩ := hP_ex
  have hP_path : P.IsPath := (isInducedPath_iff.mp hP_ind).1
  have hP_intC : interiorVerts P ⊆ Cᶜ := fun x hx ↦
    (hP_int hx).elim (fun hd hC' ↦ hDsub hd (Or.inl hC'))
      (fun hx₁ ↦ notMem_C_of_mem_shortAdjSet hx₁)
  have hP_ST : IsSTJump G C P := isSTJump_iff.mpr ⟨(e 3).2, (e 0).2, fh_ne e (by decide),
    fun h ↦ (by decide : ¬ (cycleGraph 5).Adj 3 0) ((fh_adj e 3 0).mp h), hP_ind, hP_intC⟩
  have hP_len : 3 ≤ P.length := hP_ST.three_le_length hG hC
  have hP_X_eq_pen : ∀ x ∈ interiorVerts P, x ∈ X → x = P.penultimate := by
    intro x hxP hxX
    have hx1 : x ∈ setX1 G C e := (hP_int hxP).resolve_left (fun hxD ↦ hDsub hxD (Or.inr hxX))
    exact eq_pen_of_adj_end hP_ind hxP hx1.1.symm
  have hno_short_in_P : ∀ ⦃a b : V⦄ (Q : G.Walk a b),
      IsShortJump G C Q → ¬ interiorVerts Q ⊆ interiorVerts P := by
    intro a b Q hQ hQsub
    have hQlen : Q.length = 3 := (isShortJump_iff.mp hQ).2
    have hQpath := (isInducedPath_iff.mp (isSTJump_iff.mp (isShortJump_iff.mp hQ).1).2.2.2.2.1).1
    have hsnd_X : Q.snd ∈ X := ⟨a, b, Q, hQ, snd_mem_int (by omega)⟩
    have hpen_X : Q.penultimate ∈ X := ⟨a, b, Q, hQ, pen_mem_int (by omega)⟩
    have h1 := hP_X_eq_pen Q.snd (hQsub (snd_mem_int (by omega))) hsnd_X
    have h2 := hP_X_eq_pen Q.penultimate (hQsub (pen_mem_int (by omega))) hpen_X
    exact snd_ne_pen_of_path hQpath (by omega) (h1.trans h2.symm)
  have hP_not_loc : ¬ IsLocalJumpAcross G C (e 4).1 P := by
    intro hPloc
    obtain ⟨x, hxP, hxSh⟩ := hg.2.2.2.2.2 P hPloc
    have hx1 : x ∈ setX1 G C e := (hP_int hxP).resolve_left (fun hxD ↦ hDsub hxD (Or.inr hxSh))
    obtain ⟨_, a, b, Qs, hQs, _⟩ := hx1
    have hQs_sh : IsShortJump G C Qs := isShortJump_iff.mpr
      ⟨(isJumpAcross_iff.mp (isShortJumpAcross_iff.mp hQs).1).1,
        (isShortJumpAcross_iff.mp hQs).2⟩
    have hQs_loc : IsLocalJumpAcross G C (e 1).1 Qs := by
      have hSTs := (isShortJump_iff.mp hQs_sh).1
      have hnos := (hSTs.isShortJump_iff_no_other_neighbor hG hC).mp hQs_sh
      exact isLocalJumpAcross_iff.mpr ⟨(isShortJumpAcross_iff.mp hQs).1,
        fun w ⟨hwC, hwnot⟩ y hy hwy ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwnot
          exact hnos w hwC hwnot.2.1 hwnot.2.2 y hy hwy⟩
    exact (localJumps_of_nonadj_across hG hnoP2 hC e (i := 4) (j := 1) (m := 0)
      (by decide) (by decide) (by decide) (by decide) hPloc hQs_loc).2.2 hQs_sh
  have h12_nbr : ∃ v₀ ∈ ({(e 1).1, (e 2).1} : Set V), ∃ z ∈ interiorVerts P, G.Adj v₀ z := by
    have hcross : IsJumpAcross G C (e 4).1 P := isJumpAcross_iff.mpr ⟨hP_ST, (e 4).2,
      (fh_adj e 4 3).mpr (by decide), (fh_adj e 4 0).mpr (by decide)⟩
    rw [isLocalJumpAcross_iff] at hP_not_loc
    push Not at hP_not_loc
    obtain ⟨w, ⟨hwC, hwnot⟩, z, hzP, hwz⟩ := hP_not_loc hcross
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwnot
    obtain ⟨k, rfl⟩ := fh_idx e hwC
    have hk : k = 1 ∨ k = 2 := by
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := k.isLt; omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hwnot.2.2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hwnot.2.1
      · exact absurd rfl hwnot.1
    rcases hk with rfl | rfl
    · exact ⟨(e 1).1, Or.inl rfl, z, hzP, hwz⟩
    · exact ⟨(e 2).1, Or.inr rfl, z, hzP, hwz⟩
  let Z : Set V := interiorVerts P \ {P.snd, P.penultimate}
  have hZ_of_other : ∀ {k : Fin 5}, k ≠ 0 → k ≠ 3 →
      ∀ {x : V}, x ∈ interiorVerts P → G.Adj (e k).1 x → x ∈ Z := by
    intro k hk0 hk3 x hxP hkx
    refine ⟨hxP, ?_⟩
    rintro (rfl | rfl)
    · exact fh_ne e hk3 (hG.unique_neighbor_in_fiveHole hC (hP_intC hxP) (e k).2 (e 3).2
        hkx.symm (P.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))).symm)
    · exact fh_ne e hk0 (hG.unique_neighbor_in_fiveHole hC (hP_intC hxP) (e k).2 (e 0).2
        hkx.symm (P.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))))
  have hc3_not_Z : ∀ x ∈ Z, ¬ G.Adj (e 3).1 x := fun x hx h3x ↦
    hx.2 (Or.inl (eq_snd_of_adj_start hP_ind hx.1 h3x))
  have hc0_not_Z : ∀ x ∈ Z, ¬ G.Adj (e 0).1 x := fun x hx h0x ↦
    hx.2 (Or.inr (eq_pen_of_adj_end hP_ind hx.1 h0x.symm))
  by_cases hc4 : ∃ z₄ ∈ interiorVerts P, G.Adj (e 4).1 z₄
  · obtain ⟨z₄, hz₄P, hz₄_adj⟩ := hc4
    obtain ⟨v₀, hv₀, z₁₂, hz₁₂P, hz₁₂_adj⟩ := h12_nbr
    have hz₄Z : z₄ ∈ Z := hZ_of_other (by decide) (by decide) hz₄P hz₄_adj
    have hz₁₂Z : z₁₂ ∈ Z := by
      rcases hv₀ with rfl | rfl
      · exact hZ_of_other (by decide) (by decide) hz₁₂P hz₁₂_adj
      · exact hZ_of_other (by decide) (by decide) hz₁₂P hz₁₂_adj
    let T₁ : Set V := {(e 4).1}
    let T₂ : Set V := {(e 1).1, (e 2).1}
    have hd₁₂ : Disjoint T₁ T₂ := by
      rw [Set.disjoint_left]; rintro _ rfl (h | h) <;> exact fh_ne e (by decide) h
    have hanti : ∀ x ∈ T₁, ∀ y ∈ T₂, ¬ G.Adj x y := by
      rintro _ rfl y (rfl | rfl) hadj
      · exact (by decide : ¬ (cycleGraph 5).Adj 4 1) ((fh_adj e 4 1).mp hadj)
      · exact (by decide : ¬ (cycleGraph 5).Adj 4 2) ((fh_adj e 4 2).mp hadj)
    have huniq₁ : ∀ x ∈ Z, ∀ y₁ ∈ T₁, ∀ y₂ ∈ T₁, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂ := by
      rintro _ _ _ rfl _ rfl _ _; rfl
    have huniq₂ : ∀ x ∈ Z, ∀ y₁ ∈ T₂, ∀ y₂ ∈ T₂, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂ := by
      intro x hx y₁ hy₁ y₂ hy₂ h1 h2
      refine hG.unique_neighbor_in_fiveHole hC (hP_intC hx.1) ?_ ?_ h1 h2
      · rcases hy₁ with rfl | rfl <;> exact (e _).2
      · rcases hy₂ with rfl | rfl <;> exact (e _).2
    obtain ⟨u, hu, v, hv, Q, hQ_ind, _, hQ_int, _, hQ_no2⟩ :=
      exists_isInducedPath_between_sets hd₁₂ hanti huniq₁ huniq₂
        (Set.mem_singleton _) hv₀ hz₄Z hz₁₂Z hz₄_adj hz₁₂_adj.symm
        (preconnected_interiorVerts_sdiff_snd_pen hP_path hP_len hz₄Z hz₁₂Z)
    obtain rfl : u = (e 4).1 := hu
    have hvC : v ∈ C := by rcases hv with rfl | rfl <;> exact (e _).2
    have hQ_ST : IsSTJump G C Q := isSTJump_iff.mpr ⟨(e 4).2, hvC,
      fun h ↦ Set.disjoint_left.mp hd₁₂ rfl (h ▸ hv), hanti _ rfl _ hv, hQ_ind,
      fun _ hx ↦ hP_intC (hQ_int hx).1⟩
    have hQ_sh : IsShortJump G C Q := by
      refine (hQ_ST.isShortJump_iff_no_other_neighbor hG hC).mpr fun w hwC hw4 hwv x hx hwx ↦ ?_
      obtain ⟨k, rfl⟩ := fh_idx e hwC
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := k.isLt; omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact hc0_not_Z x (hQ_int hx) hwx
      · exact hQ_no2 (e 1).1 (Or.inl rfl) hwv x hx hwx
      · exact hQ_no2 (e 2).1 (Or.inr rfl) hwv x hx hwx
      · exact hc3_not_Z x (hQ_int hx) hwx
      · exact hw4 rfl
    exact hno_short_in_P Q hQ_sh (fun _ hx ↦ (hQ_int hx).1)
  · push Not at hc4
    by_cases hc1 : ∃ z₁ ∈ interiorVerts P, G.Adj (e 1).1 z₁
    · obtain ⟨z₁, hz₁P, hz₁_adj⟩ := hc1
      have hz₁Z : z₁ ∈ Z := hZ_of_other (by decide) (by decide) hz₁P hz₁_adj
      have hz₁S : z₁ ∈ interiorVerts P \ {P.penultimate} :=
        ⟨hz₁Z.1, fun h ↦ hz₁Z.2 (Or.inr h)⟩
      have hsndS : P.snd ∈ interiorVerts P \ {P.penultimate} :=
        ⟨snd_mem_int (by omega), snd_ne_pen_of_path hP_path hP_len⟩
      obtain ⟨Q, hQ_ind, _, hQ_int⟩ := exists_isInducedPath_interior_subset
        (interiorVerts P \ {P.penultimate}) (fh_ne e (by decide))
        (fun h ↦ (by decide : ¬ (cycleGraph 5).Adj 1 3) ((fh_adj e 1 3).mp h))
        hz₁S hsndS hz₁_adj (P.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))).symm
        (preconnected_interiorVerts_sdiff_pen hP_path hP_len hz₁S hsndS)
      have hQ_ST : IsSTJump G C Q := isSTJump_iff.mpr ⟨(e 1).2, (e 3).2, fh_ne e (by decide),
        fun h ↦ (by decide : ¬ (cycleGraph 5).Adj 1 3) ((fh_adj e 1 3).mp h), hQ_ind,
        fun _ hx ↦ hP_intC (hQ_int hx).1⟩
      have hQ_loc : IsLocalJumpAcross G C (e 2).1 Q := by
        refine isLocalJumpAcross_iff.mpr ⟨isJumpAcross_iff.mpr ⟨hQ_ST, (e 2).2,
          (fh_adj e 2 1).mpr (by decide), (fh_adj e 2 3).mpr (by decide)⟩, ?_⟩
        rintro w ⟨hwC, hwnot⟩ x hx hwx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwnot
        obtain ⟨k, rfl⟩ := fh_idx e hwC
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := k.isLt; omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · exact (hQ_int hx).2 (eq_pen_of_adj_end hP_ind (hQ_int hx).1 hwx.symm)
        · exact hwnot.2.1 rfl
        · exact hwnot.1 rfl
        · exact hwnot.2.2 rfl
        · exact hc4 x (hQ_int hx).1 hwx
      obtain ⟨x, hxQ, hxSh⟩ := hg.2.2.2.2.1 Q hQ_loc
      exact (hQ_int hxQ).2 (hP_X_eq_pen x (hQ_int hxQ).1 hxSh)
    · push Not at hc1
      obtain ⟨v₀, hv₀, z₂, hz₂P, hz₂_adj⟩ := h12_nbr
      have hv₀2 : v₀ = (e 2).1 := hv₀.resolve_left fun h ↦ hc1 z₂ hz₂P (h ▸ hz₂_adj)
      subst hv₀2
      have hz₂Z : z₂ ∈ Z := hZ_of_other (by decide) (by decide) hz₂P hz₂_adj
      have hz₂S : z₂ ∈ interiorVerts P \ {P.snd} := ⟨hz₂Z.1, fun h ↦ hz₂Z.2 (Or.inl h)⟩
      have hpenS : P.penultimate ∈ interiorVerts P \ {P.snd} :=
        ⟨pen_mem_int (by omega), (snd_ne_pen_of_path hP_path hP_len).symm⟩
      obtain ⟨Q, hQ_ind, _, hQ_int⟩ := exists_isInducedPath_interior_subset
        (interiorVerts P \ {P.snd}) (fh_ne e (by decide))
        (fun h ↦ (by decide : ¬ (cycleGraph 5).Adj 2 0) ((fh_adj e 2 0).mp h))
        hz₂S hpenS hz₂_adj (P.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega)))
        (preconnected_interiorVerts_sdiff_snd hP_path hP_len hz₂S hpenS)
      have hQ_ST : IsSTJump G C Q := isSTJump_iff.mpr ⟨(e 2).2, (e 0).2, fh_ne e (by decide),
        fun h ↦ (by decide : ¬ (cycleGraph 5).Adj 2 0) ((fh_adj e 2 0).mp h), hQ_ind,
        fun _ hx ↦ hP_intC (hQ_int hx).1⟩
      have hQ_sh : IsShortJump G C Q := by
        refine (hQ_ST.isShortJump_iff_no_other_neighbor hG hC).mpr fun w hwC hw2 hw0 x hx hwx ↦ ?_
        obtain ⟨k, rfl⟩ := fh_idx e hwC
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := k.isLt; omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · exact hw0 rfl
        · exact hc1 x (hQ_int hx).1 hwx
        · exact hw2 rfl
        · exact (hQ_int hx).2 (eq_snd_of_adj_start hP_ind (hQ_int hx).1 hwx)
        · exact hc4 x (hQ_int hx).1 hwx
      exact hno_short_in_P Q hQ_sh (fun _ hx ↦ (hQ_int hx).1)

private lemma step2_both_sides [Finite V] (hG : IsPentagraph G)
    (hnoP2 : IsEmpty (petersenTwo ↪g G)) {C : Set V} (hC : IsFiveHole G C)
    {e : cycleGraph 5 ≃g G.induce C} (hg : IsGoodNumbering G C e)
    (D_comp : (G.induce (C ∪ InShortJump G C)ᶜ).ConnectedComponent)
    {d₀ : V} (hd₀ : d₀ ∈ Subtype.val '' D_comp.supp) (hc3d₀ : G.Adj (e 3).1 d₀) :
    (e 0).1 ∉ {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d} ∧
    (e 1).1 ∉ {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d} ∧
    Disjoint {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d}
      (setX1 G C e) ∧
    Disjoint {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d}
      (setX2 G C e) := by
  obtain ⟨h0, hX1⟩ := step2_one_side hG hnoP2 hC hg D_comp hd₀ hc3d₀
  obtain ⟨hfx1, _⟩ := setX_flip e
  have hc0f : (cFlip.trans e 0).1 = (e 1).1 := by
    change (e (cFlip 0)).1 = (e 1).1; rw [show cFlip 0 = 1 by decide]
  have hc3f : (cFlip.trans e 3).1 = (e 3).1 := by
    change (e (cFlip 3)).1 = (e 3).1; rw [show cFlip 3 = 3 by decide]
  obtain ⟨h1', hX2'⟩ :=
    step2_one_side hG hnoP2 hC (isGoodNumbering_flip hg) D_comp hd₀ (hc3f.symm ▸ hc3d₀)
  rw [hc0f] at h1'
  rw [hfx1] at hX2'
  exact ⟨h0, h1', hX1, hX2'⟩

private lemma strongParityStarCutset_of_mem_N_X3 (hG : IsPentagraph G)
    {C : Set V} (hC : IsFiveHole G C) {e : cycleGraph 5 ≃g G.induce C}
    (hg : IsGoodNumbering G C e)
    (D_comp : (G.induce (C ∪ InShortJump G C)ᶜ).ConnectedComponent)
    {d₀ : V} (hd₀ : d₀ ∈ Subtype.val '' D_comp.supp)
    (hstep2 :
      (e 0).1 ∉ {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d} ∧
      (e 1).1 ∉ {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d} ∧
      Disjoint {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d}
        (setX1 G C e) ∧
      Disjoint {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d}
        (setX2 G C e))
    {x₃₀ : V}
    (hx₃₀N : x₃₀ ∈ {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d})
    (hx₃₀ : x₃₀ ∈ setX3 G C e) :
    HasStrongParityStarCutset G := by
  let X := InShortJump G C
  let D := Subtype.val '' D_comp.supp
  let N := {v ∈ C ∪ X | ∃ d ∈ D, G.Adj v d}
  have hXeq : setX G C e = X := setX_eq_inShortJump hG hC hg
  have hDsub : D ⊆ (C ∪ X)ᶜ := (isAnticomplete_connectedComponent_compl D_comp).1
  have hDconn : ∀ ⦃a b : V⦄ (ha : a ∈ D) (hb : b ∈ D), (G.induce D).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
    fun _ _ ha hb ↦ preconnected_component_supp D_comp ha hb
  have hno_c4_X5 : (e 4).1 ∉ N ∧ Disjoint N (setX5 G C e) := by
    by_contra hbad
    rw [not_and_or, Set.not_disjoint_iff] at hbad
    obtain ⟨_, d₁, hd₁, hx₃₀d₁⟩ := hx₃₀N
    let S := D ∪ setX3 G C e ∪ setX5 G C e
    have h24_ne : (e 2).1 ≠ (e 4).1 := fh_ne e (by decide)
    have h24_nadj : ¬ G.Adj (e 2).1 (e 4).1 :=
      fun h ↦ (by decide : ¬ (cycleGraph 5).Adj 2 4) ((fh_adj e 2 4).mp h)
    have hQ_ex : ∃ Q : G.Walk (e 2).1 (e 4).1, IsInducedPath Q ∧ interiorVerts Q ⊆ S := by
      have hx₃₀S : x₃₀ ∈ S := Or.inl (Or.inr hx₃₀)
      have hreach_x₃₀_d₁ : (G.induce S).Reachable ⟨x₃₀, hx₃₀S⟩ ⟨d₁, Or.inl (Or.inl hd₁)⟩ :=
        (show (G.induce S).Adj ⟨x₃₀, hx₃₀S⟩ ⟨d₁, Or.inl (Or.inl hd₁)⟩ from hx₃₀d₁).reachable
      rcases hbad with hc4N | ⟨x₅, hx₅N, hx₅⟩
      · rw [not_not] at hc4N
        obtain ⟨_, d₂, hd₂, hc4d₂⟩ := hc4N
        have hr : (G.induce S).Reachable ⟨x₃₀, hx₃₀S⟩ ⟨d₂, Or.inl (Or.inl hd₂)⟩ :=
          hreach_x₃₀_d₁.trans
            (reachable_induce_mono (fun _ h ↦ Or.inl (Or.inl h)) (hDconn hd₁ hd₂))
        obtain ⟨Q, hQ, _, hQint⟩ := exists_isInducedPath_interior_subset S h24_ne h24_nadj
          hx₃₀S (Or.inl (Or.inl hd₂)) hx₃₀.1 hc4d₂.symm hr
        exact ⟨Q, hQ, hQint⟩
      · obtain ⟨_, d₂, hd₂, hx₅d₂⟩ := hx₅N
        have hr : (G.induce S).Reachable ⟨x₃₀, hx₃₀S⟩ ⟨x₅, Or.inr hx₅⟩ :=
          hreach_x₃₀_d₁.trans
            ((reachable_induce_mono (fun _ h ↦ Or.inl (Or.inl h)) (hDconn hd₁ hd₂)).trans
              (show (G.induce S).Adj ⟨d₂, Or.inl (Or.inl hd₂)⟩ ⟨x₅, Or.inr hx₅⟩ from
                hx₅d₂.symm).reachable)
        obtain ⟨Q, hQ, _, hQint⟩ := exists_isInducedPath_interior_subset S h24_ne h24_nadj
          hx₃₀S (Or.inr hx₅) hx₃₀.1 hx₅.1.symm hr
        exact ⟨Q, hQ, hQint⟩
    obtain ⟨Q, hQ_ind, hQ_int⟩ := hQ_ex
    have hS_C : S ⊆ Cᶜ := by
      rintro x ((hxD | hx3) | hx5)
      · exact fun hxC ↦ hDsub hxD (Or.inl hxC)
      · exact notMem_C_of_mem_shortAdjSet hx3
      · exact notMem_C_of_mem_shortAdjSet hx5
    have hQ_ST : IsSTJump G C Q :=
      isSTJump_iff.mpr ⟨(e 2).2, (e 4).2, h24_ne, h24_nadj, hQ_ind, fun _ hx ↦ hS_C (hQ_int hx)⟩
    refine hg.2.2.2.1 ⟨(e 2).1, (e 4).1, Q, isLocalJumpAcross_iff.mpr
      ⟨isJumpAcross_iff.mpr ⟨hQ_ST, (e 3).2, (fh_adj e 3 2).mpr (by decide),
        (fh_adj e 3 4).mpr (by decide)⟩, ?_⟩⟩
    rintro w ⟨hwC, hwnot⟩ x hx hwx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwnot
    obtain ⟨k, rfl⟩ := fh_idx e hwC
    have hk01 : k = 0 ∨ k = 1 := by
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := k.isLt; omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hwnot.2.1
      · exact absurd rfl hwnot.1
      · exact absurd rfl hwnot.2.2
    rcases hQ_int hx with (hxD | hx3) | hx5
    · rcases hk01 with rfl | rfl
      · exact hstep2.1 ⟨Or.inl (e 0).2, x, hxD, hwx⟩
      · exact hstep2.2.1 ⟨Or.inl (e 1).2, x, hxD, hwx⟩
    · rcases hk01 with rfl | rfl <;>
        exact fh_ne e (by decide) (unique_C_adj_of_mem_shortAdjSet hG hC (e 2).2 hx3 (e _).2 hwx)
    · rcases hk01 with rfl | rfl <;>
        exact fh_ne e (by decide) (unique_C_adj_of_mem_shortAdjSet hG hC (e 4).2 hx5 (e _).2 hwx)
  let K : Set V := setX3 G C e ∪ {(e 2).1, (e 3).1}
  have hKB : K ⊆ C ∪ X := by
    rintro x (hx3 | rfl | rfl)
    · exact Or.inr (hXeq ▸ Or.inl (Or.inr hx3))
    · exact Or.inl (e 2).2
    · exact Or.inl (e 3).2
  have hNK : N ⊆ K := by
    intro v hv
    rcases hv.1 with hvC | hvX
    · obtain ⟨k, rfl⟩ := fh_idx e hvC
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := k.isLt; omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact absurd hv hstep2.1
      · exact absurd hv hstep2.2.1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hv hno_c4_X5.1
    · rcases (hXeq.symm ▸ hvX : v ∈ setX G C e) with ((hv1 | hv2) | hv3) | hv5
      · exact absurd hv1 (Set.disjoint_left.mp hstep2.2.2.1 hv)
      · exact absurd hv2 (Set.disjoint_left.mp hstep2.2.2.2 hv)
      · exact Or.inl hv3
      · exact absurd hv5 (Set.disjoint_left.mp hno_c4_X5.2 hv)
  have hc0_notK : (e 0).1 ∈ Kᶜ := by
    rintro (hx3 | h2 | h3)
    · exact notMem_C_of_mem_shortAdjSet hx3 (e 0).2
    · exact fh_ne e (by decide) h2
    · exact fh_ne e (by decide) h3
  have hc1_notK : (e 1).1 ∈ Kᶜ := by
    rintro (hx3 | h2 | h3)
    · exact notMem_C_of_mem_shortAdjSet hx3 (e 1).2
    · exact fh_ne e (by decide) h2
    · exact fh_ne e (by decide) h3
  have hc4_notK : (e 4).1 ∈ Kᶜ := by
    rintro (hx3 | h2 | h3)
    · exact notMem_C_of_mem_shortAdjSet hx3 (e 4).2
    · exact fh_ne e (by decide) h2
    · exact fh_ne e (by decide) h3
  have hX1_notK : ∀ x₁ ∈ setX1 G C e, x₁ ∈ Kᶜ := by
    rintro x₁ hx₁ (hx3 | rfl | rfl)
    · exact fh_ne e (by decide)
        (unique_C_adj_of_mem_shortAdjSet hG hC (e 0).2 hx₁ (e 2).2 hx3.1)
    · exact notMem_C_of_mem_shortAdjSet hx₁ (e 2).2
    · exact notMem_C_of_mem_shortAdjSet hx₁ (e 3).2
  have hdisc : ¬ (G.induce Kᶜ).Preconnected :=
    not_preconnected_of_component_boundary D_comp hKB hNK hd₀ hc0_notK
      (fun h ↦ hDsub h (Or.inl (e 0).2))
  let A : (G.induce Kᶜ).ConnectedComponent := (G.induce Kᶜ).connectedComponentMk ⟨(e 0).1, hc0_notK⟩
  have hc0A : (e 0).1 ∈ Subtype.val '' A.supp :=
    ⟨⟨(e 0).1, hc0_notK⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
  have hc1A : (e 1).1 ∈ Subtype.val '' A.supp :=
    ⟨⟨(e 1).1, hc1_notK⟩, A.mem_supp_of_adj_mem_supp ConnectedComponent.connectedComponentMk_mem
      ((fh_adj e 0 1).mpr (by decide) : (G.induce Kᶜ).Adj ⟨(e 0).1, hc0_notK⟩ ⟨(e 1).1, hc1_notK⟩),
      rfl⟩
  have hc4A : (e 4).1 ∈ Subtype.val '' A.supp :=
    ⟨⟨(e 4).1, hc4_notK⟩, A.mem_supp_of_adj_mem_supp ConnectedComponent.connectedComponentMk_mem
      ((fh_adj e 0 4).mpr (by decide) : (G.induce Kᶜ).Adj ⟨(e 0).1, hc0_notK⟩ ⟨(e 4).1, hc4_notK⟩),
      rfl⟩
  have hX1A : ∀ x₁ ∈ setX1 G C e, x₁ ∈ Subtype.val '' A.supp := fun x₁ hx₁ ↦
    ⟨⟨x₁, hX1_notK x₁ hx₁⟩, A.mem_supp_of_adj_mem_supp ConnectedComponent.connectedComponentMk_mem
      (hx₁.1 : (G.induce Kᶜ).Adj ⟨(e 0).1, hc0_notK⟩ ⟨x₁, hX1_notK x₁ hx₁⟩), rfl⟩
  have hX3_to_c3 : ∀ y ∈ setX3 G C e, ∃ p : G.Walk y (e 3).1,
      IsInducedPath p ∧ Even p.length ∧ interiorVerts p ⊆ Subtype.val '' A.supp := by
    intro y hy
    obtain ⟨x₁, hx₁, hyx₁⟩ := exists_X1_adj_of_mem_X3 hG hC hy
    have h04 : G.Adj (e 0).1 (e 4).1 := (fh_adj e 0 4).mpr (by decide)
    have h43 : G.Adj (e 4).1 (e 3).1 := (fh_adj e 4 3).mpr (by decide)
    have hyC := notMem_C_of_mem_shortAdjSet hy
    have hx₁C := notMem_C_of_mem_shortAdjSet hx₁
    let p : G.Walk y (e 3).1 :=
      Walk.cons hyx₁ (Walk.cons hx₁.1.symm (Walk.cons h04 (Walk.cons h43 Walk.nil)))
    refine ⟨p, isInducedPath_four hyx₁ hx₁.1.symm h04 h43
      (fun h ↦ hyC (h ▸ (e 0).2)) (fun h ↦ hyC (h ▸ (e 4).2)) (fun h ↦ hyC (h ▸ (e 3).2))
      (fun h ↦ hx₁C (h ▸ (e 4).2)) (fun h ↦ hx₁C (h ▸ (e 3).2)) (fh_ne e (by decide))
      (fun h ↦ fh_ne e (by decide)
        (unique_C_adj_of_mem_shortAdjSet hG hC (e 2).2 hy (e 0).2 h.symm))
      (fun h ↦ fh_ne e (by decide)
        (unique_C_adj_of_mem_shortAdjSet hG hC (e 2).2 hy (e 4).2 h.symm))
      (fun h ↦ fh_ne e (by decide)
        (unique_C_adj_of_mem_shortAdjSet hG hC (e 2).2 hy (e 3).2 h.symm))
      (fun h ↦ fh_ne e (by decide)
        (unique_C_adj_of_mem_shortAdjSet hG hC (e 0).2 hx₁ (e 4).2 h.symm))
      (fun h ↦ fh_ne e (by decide)
        (unique_C_adj_of_mem_shortAdjSet hG hC (e 0).2 hx₁ (e 3).2 h.symm))
      (fun h ↦ (by decide : ¬ (cycleGraph 5).Adj 0 3) ((fh_adj e 0 3).mp h)),
      ⟨2, by rfl⟩, ?_⟩
    intro w hw
    simp only [p, mem_interiorVerts_iff] at hw
    have hw' : w = x₁ ∨ w = (e 0).1 ∨ w = (e 4).1 := by simpa using hw
    rcases hw' with hw | hw | hw <;> rw [hw]
    · exact hX1A x₁ hx₁
    · exact hc0A
    · exact hc4A
  refine hasStrongParityStarCutset_iff.mpr ⟨K, isStrongParityStarCutset_iff.mpr
    ⟨hdisc, (e 2).1, Or.inr (Or.inl rfl), ?_, A,
      ⟨(e 1).1, hc1A, (fh_adj e 2 1).mpr (by decide)⟩, ?_⟩⟩
  · rintro y (hy3 | rfl | rfl) hne
    · exact hy3.1
    · exact absurd rfl hne
    · exact (fh_adj e 2 3).mpr (by decide)
  · rintro y ⟨hyK, hy2⟩ z ⟨hzK, hz2⟩ hyz
    have hy' : y ∈ setX3 G C e ∨ y = (e 3).1 := by
      rcases hyK with h | rfl | rfl
      · exact Or.inl h
      · exact absurd rfl hy2
      · exact Or.inr rfl
    have hz' : z ∈ setX3 G C e ∨ z = (e 3).1 := by
      rcases hzK with h | rfl | rfl
      · exact Or.inl h
      · exact absurd rfl hz2
      · exact Or.inr rfl
    rcases hy' with hy3 | rfl <;> rcases hz' with hz3 | rfl
    · obtain ⟨x₁, hx₁, hyx₁⟩ := exists_X1_adj_of_mem_X3 hG hC hy3
      obtain ⟨x₁', hx₁', hzx₁'⟩ := exists_X1_adj_of_mem_X3 hG hC hz3
      have hnyz : ¬ G.Adj y z := hG.not_adj_of_commonNeighbor hy3.1.symm hz3.1
      by_cases hxeq : x₁ = x₁'
      · subst hxeq
        let p : G.Walk y z := Walk.cons hyx₁ (Walk.cons hzx₁'.symm Walk.nil)
        refine ⟨p, isInducedPath_two' hyx₁ hzx₁'.symm hyz hnyz, ⟨1, by rfl⟩, ?_⟩
        intro w hw
        have hw' : w = x₁ := by simpa [p, mem_interiorVerts_iff] using hw
        exact hw' ▸ hX1A x₁ hx₁
      · have hyC := notMem_C_of_mem_shortAdjSet hy3
        have hzC := notMem_C_of_mem_shortAdjSet hz3
        have hx₁_ne_z : x₁ ≠ z := fun h ↦ fh_ne e (by decide)
          (unique_C_adj_of_mem_shortAdjSet hG hC (e 0).2 hx₁ (e 2).2 (h ▸ hz3.1))
        have hy_ne_x₁' : y ≠ x₁' := fun h ↦ fh_ne e (by decide)
          (unique_C_adj_of_mem_shortAdjSet hG hC (e 0).2 hx₁' (e 2).2 (h ▸ hy3.1))
        have hny_x₁' : ¬ G.Adj y x₁' := fun hadj ↦ hxeq
          (hG.eq_of_two_commonNeighbors (show y ≠ (e 0).1 from fun h ↦ hyC (h ▸ (e 0).2))
            hyx₁.symm hx₁.1.symm hadj.symm hx₁'.1.symm)
        have hnx₁_z : ¬ G.Adj x₁ z := fun hadj ↦ hxeq
          (hG.eq_of_two_commonNeighbors (show z ≠ (e 0).1 from fun h ↦ hzC (h ▸ (e 0).2))
            hadj hx₁.1.symm hzx₁'.symm hx₁'.1.symm)
        let p : G.Walk y z :=
          Walk.cons hyx₁ (Walk.cons hx₁.1.symm (Walk.cons hx₁'.1 (Walk.cons hzx₁'.symm Walk.nil)))
        refine ⟨p, isInducedPath_four hyx₁ hx₁.1.symm hx₁'.1 hzx₁'.symm
          (fun h ↦ hyC (h ▸ (e 0).2)) hy_ne_x₁' hyz hxeq hx₁_ne_z (fun h ↦ hzC (h.symm ▸ (e 0).2))
          (fun h ↦ fh_ne e (by decide)
            (unique_C_adj_of_mem_shortAdjSet hG hC (e 2).2 hy3 (e 0).2 h.symm))
          hny_x₁' hnyz (hG.not_adj_of_commonNeighbor hx₁.1.symm hx₁'.1) hnx₁_z
          (fun h ↦ fh_ne e (by decide)
            (unique_C_adj_of_mem_shortAdjSet hG hC (e 2).2 hz3 (e 0).2 h)),
          ⟨2, by rfl⟩, ?_⟩
        intro w hw
        have hw' : w = x₁ ∨ w = (e 0).1 ∨ w = x₁' := by simpa [p, mem_interiorVerts_iff] using hw
        rcases hw' with hw | hw | hw <;> rw [hw]
        · exact hX1A x₁ hx₁
        · exact hc0A
        · exact hX1A x₁' hx₁'
    · exact hX3_to_c3 y hy3
    · obtain ⟨p, hp, hev, hint⟩ := hX3_to_c3 z hz3
      exact ⟨p.reverse, (isInducedPath_reverse p).mpr hp, by simpa using hev, by simpa using hint⟩
    · exact absurd rfl hyz

/-- **Theorem `C5jumps`** (`arXiv:2201.11505`, lines 860–990): in a $\mathcal{P}^2$-free pentagraph
`G`, if `C` is a hole of length five, then either some vertex of `C` has degree two, or `G` admits a
$P_3$-cutset, or `G` admits a strong parity star-cutset. -/
theorem IsPentagraph.exists_degree_two_or_cutset_of_fiveHole {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsPentagraph G) (hnoP2 : IsEmpty (petersenTwo ↪g G))
    {C : Set V} (hC : IsFiveHole G C) :
    (∃ c ∈ C, (G.neighborSet c).ncard = 2) ∨ HasP3Cutset G ∨ HasStrongParityStarCutset G := by
  obtain ⟨e, hg⟩ := exists_goodNumbering hG hnoP2 hC
  have hXeq : setX G C e = InShortJump G C := setX_eq_inShortJump hG hC hg
  have hsub2 : ({(e 2).1, (e 4).1} : Set V) ⊆ G.neighborSet (e 3).1 := by
    rintro w (rfl | rfl)
    · exact (fh_adj e 3 2).mpr (by decide)
    · exact (fh_adj e 3 4).mpr (by decide)
  by_cases hdeg : G.neighborSet (e 3).1 ⊆ {(e 2).1, (e 4).1}
  · refine Or.inl ⟨(e 3).1, (e 3).2, ?_⟩
    rw [Set.Subset.antisymm hdeg hsub2, Set.ncard_pair (fh_ne e (by decide))]
  · rw [Set.not_subset] at hdeg
    obtain ⟨d₀, hd₀_adj, hd₀_not⟩ := hdeg
    have hd₀_compl : d₀ ∈ (C ∪ InShortJump G C)ᶜ := by
      rintro (hd₀C | hd₀X)
      · obtain ⟨k, rfl⟩ := fh_idx e hd₀C
        have h3k : (cycleGraph 5).Adj 3 k := (fh_adj e 3 k).mp hd₀_adj
        have hdec : ∀ x : Fin 5, (cycleGraph 5).Adj 3 x → x = 2 ∨ x = 4 := by decide
        rcases hdec k h3k with rfl | rfl
        · exact hd₀_not (Or.inl rfl)
        · exact hd₀_not (Or.inr rfl)
      · exact setX_not_adj_c3 hG hC (hXeq.symm ▸ hd₀X) hd₀_adj
    let D_comp : (G.induce (C ∪ InShortJump G C)ᶜ).ConnectedComponent :=
      (G.induce (C ∪ InShortJump G C)ᶜ).connectedComponentMk ⟨d₀, hd₀_compl⟩
    have hd₀_D : d₀ ∈ Subtype.val '' D_comp.supp :=
      ⟨⟨d₀, hd₀_compl⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
    have hstep2 := step2_both_sides hG hnoP2 hC hg D_comp hd₀_D hd₀_adj
    let N := {v ∈ C ∪ InShortJump G C | ∃ d ∈ Subtype.val '' D_comp.supp, G.Adj v d}
    by_cases hN3 : (N ∩ setX3 G C e).Nonempty
    · obtain ⟨x₃₀, hx₃₀N, hx₃₀⟩ := hN3
      exact Or.inr (Or.inr (strongParityStarCutset_of_mem_N_X3 hG hC hg D_comp hd₀_D hstep2
        hx₃₀N hx₃₀))
    · by_cases hN5 : (N ∩ setX5 G C e).Nonempty
      · obtain ⟨x₅₀, hx₅₀N, hx₅₀⟩ := hN5
        obtain ⟨hfx1, hfx2, hfx3, _⟩ := setX_flip e
        have hc0f : (cFlip.trans e 0).1 = (e 1).1 := by
          change (e (cFlip 0)).1 = (e 1).1; rw [show cFlip 0 = 1 by decide]
        have hc1f : (cFlip.trans e 1).1 = (e 0).1 := by
          change (e (cFlip 1)).1 = (e 0).1; rw [show cFlip 1 = 0 by decide]
        have hstep2' :
            (cFlip.trans e 0).1 ∉ N ∧ (cFlip.trans e 1).1 ∉ N ∧
            Disjoint N (setX1 G C (cFlip.trans e)) ∧ Disjoint N (setX2 G C (cFlip.trans e)) := by
          rw [hc0f, hc1f, hfx1, hfx2]
          exact ⟨hstep2.2.1, hstep2.1, hstep2.2.2.2, hstep2.2.2.1⟩
        exact Or.inr (Or.inr (strongParityStarCutset_of_mem_N_X3 hG hC (isGoodNumbering_flip hg)
          D_comp hd₀_D hstep2' hx₅₀N (hfx3.symm ▸ hx₅₀)))
      · refine Or.inr (Or.inl (hasP3Cutset_iff_exists_triple.mpr
          ⟨(e 2).1, (e 3).1, (e 4).1, fh_ne e (by decide), (fh_adj e 2 3).mpr (by decide),
            (fh_adj e 3 4).mpr (by decide),
            fun h ↦ (by decide : ¬ (cycleGraph 5).Adj 2 4) ((fh_adj e 2 4).mp h), ?_⟩))
        have hKB : ({(e 2).1, (e 3).1, (e 4).1} : Set V) ⊆ C ∪ InShortJump G C := by
          rintro x (rfl | rfl | rfl) <;> exact Or.inl (e _).2
        have hNK : N ⊆ {(e 2).1, (e 3).1, (e 4).1} := by
          intro v hv
          rcases hv.1 with hvC | hvX
          · obtain ⟨k, rfl⟩ := fh_idx e hvC
            have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := k.isLt; omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl
            · exact absurd hv hstep2.1
            · exact absurd hv hstep2.2.1
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rcases (hXeq.symm ▸ hvX : v ∈ setX G C e) with ((hv1 | hv2) | hv3) | hv5
            · exact absurd hv1 (Set.disjoint_left.mp hstep2.2.2.1 hv)
            · exact absurd hv2 (Set.disjoint_left.mp hstep2.2.2.2 hv)
            · exact absurd ⟨v, hv, hv3⟩ hN3
            · exact absurd ⟨v, hv, hv5⟩ hN5
        have hc0K : (e 0).1 ∈ ({(e 2).1, (e 3).1, (e 4).1} : Set V)ᶜ := by
          rintro (h | h | h) <;> exact fh_ne e (by decide) h
        exact not_preconnected_of_component_boundary D_comp hKB hNK hd₀_D hc0K
          (fun h ↦ (isAnticomplete_connectedComponent_compl D_comp).1 h (Or.inl (e 0).2))

end Step2AndCutsets

end Papers.arxiv_2201_11505
