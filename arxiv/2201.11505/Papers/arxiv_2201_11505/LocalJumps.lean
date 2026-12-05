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

public import Papers.arxiv_2201_11505.WalkPaths
public import Papers.arxiv_2201_11505.PetersenModels

/-!
# Local Jumps over Five-Holes in $\mathcal{P}^2$-Free Pentagraphs

Formalization of `localjumps` from Maria Chudnovsky and Paul Seymour,
*Proof of a conjecture of Plummer and Zha* (`arXiv:2201.11505`, lines 767–857):
if two local jumps $P_1, P_2$ over a $5$-hole $C$ in a $\mathcal{P}^2$-free pentagraph share
exactly one common end $c$, then there exists a short jump across $c$ over $C$ whose internal
vertices lie in $P_1^* \cup P_2^*$, and consequently neither $P_1$ nor $P_2$ is short.

## Main declarations

- `Papers.arxiv_2201_11505.isSTJump_reverse`,
  `Papers.arxiv_2201_11505.isJumpAcross_reverse`,
  `Papers.arxiv_2201_11505.isLocalJumpAcross_reverse`,
  `Papers.arxiv_2201_11505.isLocalJump_reverse`,
  `Papers.arxiv_2201_11505.isShortJump_reverse`,
  `Papers.arxiv_2201_11505.isShortJumpAcross_reverse`:
  reversibility of jumps over a vertex set.
- `Papers.arxiv_2201_11505.IsPentagraph.exists_shortJumpAcross_of_localJumps`:
  existence of a short jump across the unique common end of two local jumps over a $5$-hole in a
  $\mathcal{P}^2$-free pentagraph, under standard Lean axioms.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

section JumpReverseAPI

variable {V : Type*} {G : SimpleGraph V} {C : Set V}

/-- Reversing an $s$-$t$ jump over `C` gives a $t$-$s$ jump over `C`. -/
lemma isSTJump_reverse {s t : V} (P : G.Walk s t) :
    IsSTJump G C P.reverse ↔ IsSTJump G C P := by
  simp only [isSTJump_iff, isInducedPath_reverse, interiorVerts_reverse, adj_comm, ne_comm]
  tauto

/-- Dot-notation reversal for `IsSTJump`. -/
lemma IsSTJump.reverse {s t : V} {P : G.Walk s t} (hP : IsSTJump G C P) :
    IsSTJump G C P.reverse :=
  (isSTJump_reverse P).mpr hP

/-- Reversing a jump across `c` over `C` preserves `IsJumpAcross`. -/
lemma isJumpAcross_reverse {c s t : V} (P : G.Walk s t) :
    IsJumpAcross G C c P.reverse ↔ IsJumpAcross G C c P := by
  simp only [isJumpAcross_iff, isSTJump_reverse]
  tauto

/-- Reversing a local jump across `c` over `C` preserves `IsLocalJumpAcross`. -/
lemma isLocalJumpAcross_reverse {c s t : V} (P : G.Walk s t) :
    IsLocalJumpAcross G C c P.reverse ↔ IsLocalJumpAcross G C c P := by
  simp only [isLocalJumpAcross_iff, isJumpAcross_reverse, interiorVerts_reverse,
    Set.pair_comm s t]

/-- Dot-notation reversal for `IsLocalJumpAcross`. -/
lemma IsLocalJumpAcross.reverse {c s t : V} {P : G.Walk s t} (hP : IsLocalJumpAcross G C c P) :
    IsLocalJumpAcross G C c P.reverse :=
  (isLocalJumpAcross_reverse P).mpr hP

/-- Reversing a local jump over `C` preserves `IsLocalJump`. -/
lemma isLocalJump_reverse {s t : V} (P : G.Walk s t) :
    IsLocalJump G C P.reverse ↔ IsLocalJump G C P := by
  simp only [isLocalJump_iff, isLocalJumpAcross_reverse]

/-- Dot-notation reversal for `IsLocalJump`. -/
lemma IsLocalJump.reverse {s t : V} {P : G.Walk s t} (hP : IsLocalJump G C P) :
    IsLocalJump G C P.reverse :=
  (isLocalJump_reverse P).mpr hP

/-- Reversing a short jump over `C` preserves `IsShortJump`. -/
lemma isShortJump_reverse {s t : V} (P : G.Walk s t) :
    IsShortJump G C P.reverse ↔ IsShortJump G C P := by
  simp only [isShortJump_iff, isSTJump_reverse, Walk.length_reverse]

/-- Dot-notation reversal for `IsShortJump`. -/
lemma IsShortJump.reverse {s t : V} {P : G.Walk s t} (hP : IsShortJump G C P) :
    IsShortJump G C P.reverse :=
  (isShortJump_reverse P).mpr hP

/-- Reversing a short jump across `c` over `C` preserves `IsShortJumpAcross`. -/
lemma isShortJumpAcross_reverse {c s t : V} (P : G.Walk s t) :
    IsShortJumpAcross G C c P.reverse ↔ IsShortJumpAcross G C c P := by
  simp only [isShortJumpAcross_iff, isJumpAcross_reverse, Walk.length_reverse]

/-- Dot-notation reversal for `IsShortJumpAcross`. -/
lemma IsShortJumpAcross.reverse {c s t : V} {P : G.Walk s t} (hP : IsShortJumpAcross G C c P) :
    IsShortJumpAcross G C c P.reverse :=
  (isShortJumpAcross_reverse P).mpr hP

end JumpReverseAPI

section WalkHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma interiorVerts_copy {u u' v v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    interiorVerts (p.copy hu hv) = interiorVerts p := by
  subst hu hv; rfl

private lemma isInducedPath_copy {u u' v v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    IsInducedPath (p.copy hu hv) ↔ IsInducedPath p := by
  subst hu hv; rfl

private lemma isLocalJump_copy {C : Set V} {u u' v v' : V} (p : G.Walk u v) (hu : u = u')
    (hv : v = v') : IsLocalJump G C (p.copy hu hv) ↔ IsLocalJump G C p := by
  subst hu hv; rfl

private lemma isShortJump_copy {C : Set V} {u u' v v' : V} (p : G.Walk u v) (hu : u = u')
    (hv : v = v') : IsShortJump G C (p.copy hu hv) ↔ IsShortJump G C p := by
  subst hu hv; rfl

private lemma isPath_copy {u u' v v' : V} {p : G.Walk u v} (hu : u = u') (hv : v = v')
    (hp : p.IsPath) : (p.copy hu hv).IsPath := by
  subst hu hv; exact hp

private lemma snd_mem_interiorVerts {u v : V} {p : G.Walk u v} (hlen : 2 ≤ p.length) :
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

private lemma penultimate_mem_interiorVerts {u v : V} {p : G.Walk u v} (hlen : 2 ≤ p.length) :
    p.penultimate ∈ interiorVerts p := by
  rw [← p.snd_reverse, ← interiorVerts_reverse]
  exact snd_mem_interiorVerts (by simpa using hlen)

private lemma snd_ne_penultimate_of_isPath {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 3 ≤ p.length) : p.snd ≠ p.penultimate := by
  have hinj := hp.getVert_injOn
  have h1 : (1 : ℕ) ∈ {i : ℕ | i ≤ p.length} := by simp; omega
  have h2 : p.length - 1 ∈ {i : ℕ | i ≤ p.length} := by simp
  intro heq
  have := hinj h1 h2 (by simpa [Walk.penultimate] using heq)
  omega

private lemma eq_snd_of_adj_start_of_isInducedPath {u v x : V} {p : G.Walk u v}
    (hp : IsInducedPath p) (hx : x ∈ interiorVerts p) (hux : G.Adj u x) : x = p.snd := by
  rw [isInducedPath_iff] at hp
  have hx' := mem_support_of_mem_interiorVerts hx
  exact hp.1.eq_snd_of_mem_edges (hp.2.mem_edges p.start_mem_support hx' hux)

private lemma eq_penultimate_of_adj_end_of_isInducedPath {u v x : V} {p : G.Walk u v}
    (hp : IsInducedPath p) (hx : x ∈ interiorVerts p) (hxv : G.Adj x v) :
    x = p.penultimate := by
  rw [← p.snd_reverse]
  exact eq_snd_of_adj_start_of_isInducedPath ((isInducedPath_reverse p).mpr hp)
    (by simpa using hx) hxv.symm

private lemma isInducedPath_cons_iff {u w v : V} {h : G.Adj u w} {q : G.Walk w v} :
    IsInducedPath (Walk.cons h q) ↔
      IsInducedPath q ∧ u ∉ q.support ∧ ∀ x ∈ q.support, G.Adj u x → x = w := by
  rw [isInducedPath_iff, isInducedPath_iff]
  constructor
  · rintro ⟨hp, hc⟩
    have hu : u ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    refine ⟨⟨hp.of_cons, ?_⟩, hu, fun x hx hux ↦ ?_⟩
    · rw [Walk.isChordless_iff_forall_mem_edges]
      intro a b ha hb hab
      have hedge := hc.mem_edges (List.mem_cons_of_mem u ha) (List.mem_cons_of_mem u hb) hab
      rw [Walk.edges_cons, List.mem_cons] at hedge
      refine hedge.resolve_left fun heq ↦ ?_
      have : u ∈ s(a, b) := heq ▸ Sym2.mem_mk_left u w
      rcases Sym2.mem_iff.mp this with rfl | rfl <;> exact hu ‹_›
    · have hedge := hc.mem_edges (Walk.start_mem_support _) (List.mem_cons_of_mem u hx) hux
      rw [Walk.edges_cons, List.mem_cons] at hedge
      have heq := hedge.resolve_right fun hmem ↦ hu (q.fst_mem_support_of_mem_edges hmem)
      rcases Sym2.eq_iff.mp heq with ⟨_, hxw⟩ | ⟨hxw, _⟩
      · exact hxw
      · exact absurd hxw h.ne
  · rintro ⟨⟨hq, hc⟩, hu, hadj⟩
    refine ⟨hq.cons hu, ?_⟩
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro a b ha hb hab
    rw [Walk.support_cons, List.mem_cons] at ha hb
    rw [Walk.edges_cons, List.mem_cons]
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd hab (G.loopless.irrefl _)
    · exact Or.inl (by rw [hadj b hb hab])
    · exact Or.inl (by rw [hadj a ha hab.symm, Sym2.eq_swap])
    · exact Or.inr (hc.mem_edges ha hb hab)

private lemma interiorVerts_eq_insert_of_cons {u w v : V} {h : G.Adj u w} {q : G.Walk w v}
    (hp : (Walk.cons h q).IsPath) (hlen : 1 ≤ q.length) :
    interiorVerts (Walk.cons h q) = insert w (interiorVerts q) ∧ w ∉ interiorVerts q := by
  have hnd : (w :: q.support.tail).Nodup := by
    have := hp.of_cons.support_nodup
    rwa [← Walk.cons_tail_support q] at this
  have hw_not_tail : w ∉ q.support.tail := (List.nodup_cons.mp hnd).1
  have hw_not : w ∉ interiorVerts q := fun hw ↦
    hw_not_tail (List.dropLast_subset _ (mem_interiorVerts_iff.mp hw))
  refine ⟨?_, hw_not⟩
  ext x
  rw [Set.mem_insert_iff, mem_interiorVerts_iff, mem_interiorVerts_iff,
    Walk.support_cons, List.tail_cons, ← Walk.cons_tail_support q,
    List.dropLast_cons_of_ne_nil]
  · simp
  · cases q with
    | nil => simp at hlen
    | cons _ r => simp

private lemma interiorVerts_length_three_eq {u v : V} {p : G.Walk u v} (hlen : p.length = 3) :
    interiorVerts p = {p.snd, p.penultimate} := by
  cases p with
  | nil => simp at hlen
  | cons h₁ q =>
    cases q with
    | nil => simp at hlen
    | cons h₂ r =>
      cases r with
      | nil => simp at hlen
      | cons h₃ s =>
        cases s with
        | cons _ _ => simp at hlen
        | nil =>
          ext x
          simp [mem_interiorVerts_iff, Walk.penultimate]

private lemma adj_of_length_eq_three {u v : V} {p : G.Walk u v} (hlen : p.length = 3) :
    G.Adj u p.snd ∧ G.Adj p.snd p.penultimate ∧ G.Adj p.penultimate v := by
  cases p with
  | nil => simp at hlen
  | cons h₁ q =>
    cases q with
    | nil => simp at hlen
    | cons h₂ r =>
      cases r with
      | nil => simp at hlen
      | cons h₃ s =>
        cases s with
        | cons _ _ => simp at hlen
        | nil => exact ⟨h₁, h₂, h₃⟩

private lemma exists_tail_of_isInducedPath {u v : V} {p : G.Walk u v}
    (hp : IsInducedPath p) (hlen : 2 ≤ p.length) :
    ∃ q : G.Walk p.snd v, IsInducedPath q ∧ q.length + 1 = p.length ∧
      interiorVerts q = interiorVerts p \ {p.snd} := by
  cases p with
  | nil => simp at hlen
  | cons h q =>
    have hqlen : 1 ≤ q.length := by simp at hlen; omega
    obtain ⟨heq, hnot⟩ := interiorVerts_eq_insert_of_cons (isInducedPath_iff.mp hp).1 hqlen
    refine ⟨q.copy (Walk.snd_cons q h).symm rfl, (isInducedPath_copy _ _ _).mpr
      (isInducedPath_cons_iff.mp hp).1, by rw [Walk.length_copy, Walk.length_cons], ?_⟩
    rw [interiorVerts_copy, heq, Walk.snd_cons, Set.insert_sdiff_self_of_notMem hnot]

private lemma exists_tail_to_start {u v : V} {p : G.Walk u v}
    (hp : IsInducedPath p) (hlen : 2 ≤ p.length) :
    ∃ q : G.Walk p.penultimate u, IsInducedPath q ∧ q.length + 1 = p.length ∧
      interiorVerts q = interiorVerts p \ {p.penultimate} := by
  obtain ⟨q, hq, hqlen, hqint⟩ :=
    exists_tail_of_isInducedPath ((isInducedPath_reverse p).mpr hp) (by simpa using hlen)
  refine ⟨q.copy p.snd_reverse rfl, (isInducedPath_copy _ _ _).mpr hq,
    by simpa using hqlen, ?_⟩
  simpa [interiorVerts_copy, p.snd_reverse, interiorVerts_reverse] using hqint

private lemma exists_path_tail_of_two_le {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    ∃ q : G.Walk p.snd v, q.IsPath ∧ interiorVerts q = interiorVerts p \ {p.snd} := by
  cases p with
  | nil => simp at hlen
  | cons h q =>
    have hqlen : 1 ≤ q.length := by simp at hlen; omega
    obtain ⟨heq, hnot⟩ := interiorVerts_eq_insert_of_cons hp hqlen
    refine ⟨q.copy (Walk.snd_cons q h).symm rfl, isPath_copy _ _ hp.of_cons, ?_⟩
    rw [interiorVerts_copy, heq, Walk.snd_cons, Set.insert_sdiff_self_of_notMem hnot]

private lemma exists_middle_walk_of_three_le {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 3 ≤ p.length) :
    ∃ m : G.Walk p.snd p.penultimate, m.IsPath ∧
      interiorVerts m = interiorVerts p \ {p.penultimate, p.snd} := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ h₁ q =>
    have hqlen : 2 ≤ q.length := by simp at hlen; omega
    obtain ⟨hins, hnot⟩ := interiorVerts_eq_insert_of_cons hp (by omega)
    have hqpen : q.penultimate = (Walk.cons h₁ q).penultimate := by
      cases q with
      | nil => simp at hqlen
      | cons _ r => simp [Walk.penultimate]
    obtain ⟨m', hm', hm'int⟩ :=
      exists_path_tail_of_two_le hp.of_cons.reverse (by simpa using hqlen)
    have hstart : q.reverse.snd = (Walk.cons h₁ q).penultimate := by
      rw [Walk.snd_reverse, hqpen]
    refine ⟨m'.reverse.copy (Walk.snd_cons q h₁).symm hstart,
      isPath_copy _ _ hm'.reverse, ?_⟩
    rw [interiorVerts_copy, interiorVerts_reverse, hm'int, interiorVerts_reverse,
      Walk.snd_reverse, hqpen, Walk.snd_cons, hins]
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun ⟨hx, hne⟩ ↦ ⟨Or.inr hx, hne, fun hxw ↦ hnot (hxw ▸ hx)⟩,
      fun ⟨hx, hne, hxw⟩ ↦ ⟨hx.resolve_left hxw, hne⟩⟩

private lemma reachable_interiorVerts_of_isPath {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {x y : V} (hx : x ∈ interiorVerts p) (hy : y ∈ interiorVerts p) :
    (G.induce (interiorVerts p)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  obtain ⟨hx_s, hxu, hxv⟩ := (mem_interiorVerts_iff_of_isPath hp).mp hx
  obtain ⟨hy_s, hyu, hyv⟩ := (mem_interiorVerts_iff_of_isPath hp).mp hy
  let w₁ := p.takeUntil x hx_s
  let w₂ := p.dropUntil x hx_s
  have hspec : w₁.append w₂ = p := p.take_spec hx_s
  by_cases hy2 : y ∈ w₂.support
  · let q := w₂.takeUntil y hy2
    have hqsub : ∀ z ∈ q.support, z ∈ interiorVerts p := by
      intro z hz
      have hzw₂ : z ∈ w₂.support := Walk.support_takeUntil_subset_support _ _ hz
      have hzp : z ∈ p.support := Walk.support_dropUntil_subset_support _ _ hzw₂
      refine mem_interiorVerts_of_mem_support_ne hp hzp ?_ ?_
      · rintro rfl
        exact (hspec ▸ hp).ne_of_mem_support_of_append hxu.symm
          w₁.start_mem_support hzw₂ rfl
      · rintro rfl
        have hqspec : q.append (w₂.dropUntil y hy2) = w₂ := w₂.take_spec hy2
        have hw₂p : w₂.IsPath := hp.dropUntil hx_s
        exact (hqspec ▸ hw₂p).ne_of_mem_support_of_append hyv.symm hz
          (Walk.end_mem_support _) rfl
    exact ⟨q.induce (interiorVerts p) hqsub⟩
  · have hy1 : y ∈ w₁.support := by
      have := hspec ▸ hy_s
      rw [Walk.mem_support_append_iff] at this
      exact this.resolve_right hy2
    let q := w₁.dropUntil y hy1
    have hqsub : ∀ z ∈ q.support, z ∈ interiorVerts p := by
      intro z hz
      have hzw₁ : z ∈ w₁.support := Walk.support_dropUntil_subset_support _ _ hz
      have hzp : z ∈ p.support := Walk.support_takeUntil_subset_support _ _ hzw₁
      refine mem_interiorVerts_of_mem_support_ne hp hzp ?_ ?_
      · rintro rfl
        have hw₁spec : (w₁.takeUntil y hy1).append q = w₁ := w₁.take_spec hy1
        have hw₁p : w₁.IsPath := hp.takeUntil hx_s
        exact (hw₁spec ▸ hw₁p).ne_of_mem_support_of_append hyu.symm
          (Walk.start_mem_support _) hz rfl
      · rintro rfl
        exact (hspec ▸ hp).ne_of_mem_support_of_append hxv.symm hzw₁
          w₂.end_mem_support rfl
    exact ⟨(q.induce (interiorVerts p) hqsub).reverse⟩

private lemma reachable_snd_to_interior_ne_penultimate {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 3 ≤ p.length) {x : V} (hx : x ∈ interiorVerts p)
    (hxa : x ≠ p.penultimate) :
    (G.induce (interiorVerts p \ {p.penultimate})).Reachable
      ⟨p.snd, snd_mem_interiorVerts (by omega), snd_ne_penultimate_of_isPath hp hlen⟩
      ⟨x, hx, hxa⟩ := by
  classical
  obtain ⟨m, hm, hmint⟩ := exists_middle_walk_of_three_le hp hlen
  by_cases hxb : x = p.snd
  · subst hxb; exact Reachable.refl _
  · have hxm : x ∈ m.support := by
      apply mem_support_of_mem_interiorVerts
      rw [hmint]
      exact ⟨hx, by simp [hxa, hxb]⟩
    let q := m.takeUntil x hxm
    have hqspec : q.append (m.dropUntil x hxm) = m := m.take_spec hxm
    have hqsub : ∀ z ∈ q.support, z ∈ interiorVerts p \ {p.penultimate} := by
      intro z hz
      have hzm : z ∈ m.support := Walk.support_takeUntil_subset_support _ _ hz
      have hza : z ≠ p.penultimate := by
        rintro rfl
        exact (hqspec ▸ hm).ne_of_mem_support_of_append hxa.symm hz
          (Walk.end_mem_support (m.dropUntil x hxm)) rfl
      have hzp : z ∈ interiorVerts p := by
        by_cases hzb : z = p.snd
        · exact hzb ▸ snd_mem_interiorVerts (by omega)
        · have hz_m : z ∈ interiorVerts m := mem_interiorVerts_of_mem_support_ne hm hzm hzb hza
          rw [hmint] at hz_m
          exact hz_m.1
      exact ⟨hzp, hza⟩
    exact ⟨q.induce (interiorVerts p \ {p.penultimate}) hqsub⟩

private lemma reachable_induce_mono {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂) {u v : S₁}
    (hr : (G.induce S₁).Reachable u v) :
    (G.induce S₂).Reachable ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ := by
  obtain ⟨q⟩ := hr
  let f : G.induce S₁ →g G.induce S₂ := ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun hadj ↦ hadj⟩
  exact ⟨q.map f⟩

end WalkHelpers

section FiveHoleOrientation

variable {V : Type*} {G : SimpleGraph V}

private def cycleRot (d : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 where
  toFun i := i + d
  invFun i := i - d
  left_inv i := by simp
  right_inv i := by simp
  map_rel_iff' := by
    have h : ∀ a b c : Fin 5, (cycleGraph 5).Adj (a + c) (b + c) ↔ (cycleGraph 5).Adj a b := by
      decide
    intro a b; exact h a b d

private def cycleFlip : cycleGraph 5 ≃g cycleGraph 5 where
  toFun i := 1 - i
  invFun i := 1 - i
  left_inv i := by simp
  right_inv i := by simp
  map_rel_iff' := by
    have h : ∀ a b : Fin 5, (cycleGraph 5).Adj (1 - a) (1 - b) ↔ (cycleGraph 5).Adj a b := by
      decide
    intro a b; exact h a b

private lemma fiveHole_cycle_order_for_pair {C : Set V} (hC : IsFiveHole G C)
    {u₁ u₂ c : V} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (hc : c ∈ C)
    (hu₁c : u₁ ≠ c) (hu₂c : u₂ ≠ c) (hu₁₂ : u₁ ≠ u₂)
    (hn₁ : ¬ G.Adj u₁ c) (hn₂ : ¬ G.Adj u₂ c) :
    ∃ e : cycleGraph 5 ≃g G.induce C,
      (e 0).1 = u₁ ∧ (e 1).1 = u₂ ∧ (e 3).1 = c := by
  obtain ⟨e₀⟩ := isFiveHole_iff.mp hC
  let e₁ : cycleGraph 5 ≃g G.induce C := e₀.symm
  let k : Fin 5 := e₁.symm ⟨c, hc⟩
  let e₂ : cycleGraph 5 ≃g G.induce C := (cycleRot (k - 3)).trans e₁
  have he₂3 : (e₂ 3).1 = c := by
    have h3 : (cycleRot (k - 3)) 3 = k := by
      dsimp [cycleRot]
      rw [add_comm, sub_add_cancel]
    change (e₁ ((cycleRot (k - 3)) 3)).1 = c
    rw [h3]; exact congrArg Subtype.val (e₁.apply_symm_apply ⟨c, hc⟩)
  let i₁ := e₂.symm ⟨u₁, hu₁⟩
  let i₂ := e₂.symm ⟨u₂, hu₂⟩
  have hnonnbr : ∀ x : Fin 5, x ≠ 3 → ¬ (cycleGraph 5).Adj x 3 → x = 0 ∨ x = 1 := by decide
  have hi₁_ne : i₁ ≠ 3 := fun h ↦ hu₁c (by
    have := congrArg (fun j ↦ (e₂ j).1) h
    simpa [i₁, he₂3] using this)
  have hi₂_ne : i₂ ≠ 3 := fun h ↦ hu₂c (by
    have := congrArg (fun j ↦ (e₂ j).1) h
    simpa [i₂, he₂3] using this)
  have hi₁_nadj : ¬ (cycleGraph 5).Adj i₁ 3 := fun hadj ↦ by
    have hadj' := e₂.map_adj_iff.mpr hadj
    change G.Adj (e₂ i₁).1 (e₂ 3).1 at hadj'
    rw [he₂3] at hadj'
    have he₁ : (e₂ i₁).1 = u₁ := congrArg Subtype.val (e₂.apply_symm_apply ⟨u₁, hu₁⟩)
    exact hn₁ (he₁ ▸ hadj')
  have hi₂_nadj : ¬ (cycleGraph 5).Adj i₂ 3 := fun hadj ↦ by
    have hadj' := e₂.map_adj_iff.mpr hadj
    change G.Adj (e₂ i₂).1 (e₂ 3).1 at hadj'
    rw [he₂3] at hadj'
    have he₂' : (e₂ i₂).1 = u₂ := congrArg Subtype.val (e₂.apply_symm_apply ⟨u₂, hu₂⟩)
    exact hn₂ (he₂' ▸ hadj')
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hu₁₂ (by
    have := congrArg (fun j ↦ (e₂ j).1) h
    simpa [i₁, i₂] using this)
  rcases hnonnbr i₁ hi₁_ne hi₁_nadj with h0 | h1 <;>
  rcases hnonnbr i₂ hi₂_ne hi₂_nadj with h0' | h1'
  · exact absurd (h0.trans h0'.symm) hi₁₂
  · refine ⟨e₂, ?_, ?_, he₂3⟩
    · rw [← h0]; exact congrArg Subtype.val (e₂.apply_symm_apply ⟨u₁, hu₁⟩)
    · rw [← h1']; exact congrArg Subtype.val (e₂.apply_symm_apply ⟨u₂, hu₂⟩)
  · refine ⟨cycleFlip.trans e₂, ?_, ?_, ?_⟩
    · change (e₂ (cycleFlip 0)).1 = u₁
      have hf : cycleFlip 0 = 1 := by decide
      rw [hf, ← h1]; exact congrArg Subtype.val (e₂.apply_symm_apply ⟨u₁, hu₁⟩)
    · change (e₂ (cycleFlip 1)).1 = u₂
      have hf : cycleFlip 1 = 0 := by decide
      rw [hf, ← h0']; exact congrArg Subtype.val (e₂.apply_symm_apply ⟨u₂, hu₂⟩)
    · change (e₂ (cycleFlip 3)).1 = c
      have hf : cycleFlip 3 = 3 := by decide
      rw [hf, he₂3]
  · exact absurd (h1.trans h1'.symm) hi₁₂

private lemma fiveHole_adj_iff {C : Set V} (e : cycleGraph 5 ≃g G.induce C) (i j : Fin 5) :
    G.Adj (e i).1 (e j).1 ↔ (cycleGraph 5).Adj i j :=
  e.map_adj_iff

private lemma fiveHole_val_inj {C : Set V} (e : cycleGraph 5 ≃g G.induce C) {i j : Fin 5}
    (h : (e i).1 = (e j).1) : i = j :=
  e.injective (Subtype.ext h)

private lemma fiveHole_val_ne {C : Set V} (e : cycleGraph 5 ≃g G.induce C) {i j : Fin 5}
    (hij : i ≠ j) : (e i).1 ≠ (e j).1 :=
  fun h ↦ hij (fiveHole_val_inj e h)

private lemma isLocalJumpAcross_left_of_oriented {C : Set V}
    (e : cycleGraph 5 ≃g G.induce C) {P₁ : G.Walk (e 0).1 (e 3).1}
    (hP₁ : IsLocalJump G C P₁) : IsLocalJumpAcross G C (e 4).1 P₁ := by
  obtain ⟨d, hd⟩ := isLocalJump_iff.mp hP₁
  have hdc := (isJumpAcross_iff.mp (isLocalJumpAcross_iff.mp hd).1).2.1
  have hd0 := (isJumpAcross_iff.mp (isLocalJumpAcross_iff.mp hd).1).2.2.1
  have hd3 := (isJumpAcross_iff.mp (isLocalJumpAcross_iff.mp hd).1).2.2.2
  let k := e.symm ⟨d, hdc⟩
  have hek : (e k).1 = d := congrArg Subtype.val (e.apply_symm_apply ⟨d, hdc⟩)
  have hk0 : (cycleGraph 5).Adj k 0 := (fiveHole_adj_iff e k 0).mp (hek ▸ hd0)
  have hk3 : (cycleGraph 5).Adj k 3 := (fiveHole_adj_iff e k 3).mp (hek ▸ hd3)
  have hdec : ∀ x : Fin 5, (cycleGraph 5).Adj x 0 → (cycleGraph 5).Adj x 3 → x = 4 := by decide
  have hk4 : k = 4 := hdec k hk0 hk3
  rwa [← hek, hk4] at hd

private lemma isLocalJumpAcross_right_of_oriented {C : Set V}
    (e : cycleGraph 5 ≃g G.induce C) {P₂ : G.Walk (e 1).1 (e 3).1}
    (hP₂ : IsLocalJump G C P₂) : IsLocalJumpAcross G C (e 2).1 P₂ := by
  obtain ⟨d, hd⟩ := isLocalJump_iff.mp hP₂
  have hdc := (isJumpAcross_iff.mp (isLocalJumpAcross_iff.mp hd).1).2.1
  have hd1 := (isJumpAcross_iff.mp (isLocalJumpAcross_iff.mp hd).1).2.2.1
  have hd3 := (isJumpAcross_iff.mp (isLocalJumpAcross_iff.mp hd).1).2.2.2
  let k := e.symm ⟨d, hdc⟩
  have hek : (e k).1 = d := congrArg Subtype.val (e.apply_symm_apply ⟨d, hdc⟩)
  have hk1 : (cycleGraph 5).Adj k 1 := (fiveHole_adj_iff e k 1).mp (hek ▸ hd1)
  have hk3 : (cycleGraph 5).Adj k 3 := (fiveHole_adj_iff e k 3).mp (hek ▸ hd3)
  have hdec : ∀ x : Fin 5, (cycleGraph 5).Adj x 1 → (cycleGraph 5).Adj x 3 → x = 2 := by decide
  have hk2 : k = 2 := hdec k hk1 hk3
  rwa [← hek, hk2] at hd

private lemma exists_oriented_localJumps {C : Set V} {s₁ t₁ s₂ t₂ c : V}
    {P₁ : G.Walk s₁ t₁} {P₂ : G.Walk s₂ t₂}
    (hP₁ : IsLocalJump G C P₁) (hP₂ : IsLocalJump G C P₂)
    (hinter : ({s₁, t₁} : Set V) ∩ {s₂, t₂} = {c}) :
    ∃ (u₁ u₂ : V) (Q₁ : G.Walk u₁ c) (Q₂ : G.Walk u₂ c),
      u₁ ∈ C ∧ u₂ ∈ C ∧ c ∈ C ∧ u₁ ≠ c ∧ u₂ ≠ c ∧ u₁ ≠ u₂ ∧
      ¬ G.Adj u₁ c ∧ ¬ G.Adj u₂ c ∧
      IsLocalJump G C Q₁ ∧ IsLocalJump G C Q₂ ∧
      (IsShortJump G C Q₁ ↔ IsShortJump G C P₁) ∧
      (IsShortJump G C Q₂ ↔ IsShortJump G C P₂) ∧
      interiorVerts Q₁ = interiorVerts P₁ ∧ interiorVerts Q₂ = interiorVerts P₂ := by
  have hc_mem : c ∈ ({s₁, t₁} : Set V) ∩ {s₂, t₂} := hinter ▸ Set.mem_singleton c
  rcases hc_mem with ⟨hc₁, hc₂⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc₁ hc₂
  have orient1 : ∀ {a b : V} (P : G.Walk a b), IsLocalJump G C P → c = a ∨ c = b →
      ∃ (u : V) (Q : G.Walk u c), u ∈ C ∧ c ∈ C ∧ u ≠ c ∧ ¬ G.Adj u c ∧
        ({u, c} : Set V) = {a, b} ∧ IsLocalJump G C Q ∧
        (IsShortJump G C Q ↔ IsShortJump G C P) ∧ interiorVerts Q = interiorVerts P := by
    intro a b P hP hc
    obtain ⟨d, hd⟩ := isLocalJump_iff.mp hP
    rcases isSTJump_iff.mp (isJumpAcross_iff.mp (isLocalJumpAcross_iff.mp hd).1).1 with
      ⟨ha, hb, hab, hnab, _⟩
    rcases hc with rfl | rfl
    · exact ⟨b, P.reverse, hb, ha, hab.symm, fun h ↦ hnab h.symm, Set.pair_comm _ _,
        hP.reverse, isShortJump_reverse P, interiorVerts_reverse P⟩
    · exact ⟨a, P, ha, hb, hab, hnab, rfl, hP, Iff.rfl, rfl⟩
  obtain ⟨u₁, Q₁, hu₁C, hcC, hu₁c, hn₁, hpair1, hQ₁, hs₁, hi₁⟩ := orient1 P₁ hP₁ hc₁
  obtain ⟨u₂, Q₂, hu₂C, _, hu₂c, hn₂, hpair2, hQ₂, hs₂, hi₂⟩ := orient1 P₂ hP₂ hc₂
  have hu₁₂ : u₁ ≠ u₂ := by
    intro heq
    have hmem : u₁ ∈ ({s₁, t₁} : Set V) ∩ {s₂, t₂} :=
      ⟨hpair1 ▸ Set.mem_insert _ _, hpair2 ▸ heq ▸ Set.mem_insert _ _⟩
    rw [hinter, Set.mem_singleton_iff] at hmem
    exact hu₁c hmem
  exact ⟨u₁, u₂, Q₁, Q₂, hu₁C, hu₂C, hcC, hu₁c, hu₂c, hu₁₂, hn₁, hn₂, hQ₁, hQ₂, hs₁, hs₂,
    hi₁, hi₂⟩

end FiveHoleOrientation

section LocalJumpsProof

variable {V : Type*} {G : SimpleGraph V}

private lemma not_isShortJump_left_of_shortJumpAcross (hG : IsPentagraph G)
    {C : Set V} (hC : IsFiveHole G C) (e : cycleGraph 5 ≃g G.induce C)
    {P₁ : G.Walk (e 0).1 (e 3).1} {P₂ : G.Walk (e 1).1 (e 3).1}
    (_hP₁ : IsLocalJump G C P₁) (hP₂ : IsLocalJump G C P₂)
    {s' t' : V} {Q : G.Walk s' t'} (hQ : IsShortJumpAcross G C (e 3).1 Q)
    (hQsub : interiorVerts Q ⊆ interiorVerts P₁ ∪ interiorVerts P₂) :
    ¬ IsShortJump G C P₁ := by
  intro hshort
  have hloc₂ := isLocalJumpAcross_right_of_oriented e hP₂
  obtain ⟨hST_Q, _, hcs', hct'⟩ := isJumpAcross_iff.mp (isShortJumpAcross_iff.mp hQ).1
  obtain ⟨hs'C, ht'C, hst', _⟩ := isSTJump_iff.mp hST_Q
  have hQlen := (isShortJumpAcross_iff.mp hQ).2
  let i := e.symm ⟨s', hs'C⟩
  let j := e.symm ⟨t', ht'C⟩
  have hei : (e i).1 = s' := congrArg Subtype.val (e.apply_symm_apply ⟨s', hs'C⟩)
  have hej : (e j).1 = t' := congrArg Subtype.val (e.apply_symm_apply ⟨t', ht'C⟩)
  have hij : i ≠ j := fun h ↦ hst' (by rw [← hei, ← hej, h])
  have h3i : (cycleGraph 5).Adj 3 i := (fiveHole_adj_iff e 3 i).mp (hei ▸ hcs')
  have h3j : (cycleGraph 5).Adj 3 j := (fiveHole_adj_iff e 3 j).mp (hej ▸ hct')
  have he4 : s' = (e 4).1 ∨ t' = (e 4).1 := by
    have hc4 : ∀ a b : Fin 5, a ≠ b → (cycleGraph 5).Adj 3 a → (cycleGraph 5).Adj 3 b →
        a = 4 ∨ b = 4 := by decide
    rcases hc4 i j hij h3i h3j with hi4 | hj4
    · exact Or.inl (by rw [← hei, hi4])
    · exact Or.inr (by rw [← hej, hj4])
  have hz : ∃ z ∈ interiorVerts Q, G.Adj (e 4).1 z := by
    rcases he4 with rfl | rfl
    · exact ⟨Q.snd, snd_mem_interiorVerts (by omega),
        Q.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))⟩
    · exact ⟨Q.penultimate, penultimate_mem_interiorVerts (by omega),
        (Q.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))).symm⟩
  obtain ⟨z, hzQ, hz4⟩ := hz
  have hz1 : z ∈ interiorVerts P₁ := by
    refine (hQsub hzQ).resolve_right fun hz2 ↦ ?_
    refine (isLocalJumpAcross_iff.mp hloc₂).2 ?_ hz2 hz4
    refine ⟨(e 4).2, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fiveHole_val_ne e (by decide), fiveHole_val_ne e (by decide),
      fiveHole_val_ne e (by decide)⟩
  have hST₁ := (isShortJump_iff.mp hshort).1
  have hno := (hST₁.isShortJump_iff_no_other_neighbor hG hC).mp hshort
  exact hno (e 4).1 (e 4).2 (fiveHole_val_ne e (by decide))
    (fiveHole_val_ne e (by decide)) z hz1 hz4

private lemma not_isShortJump_of_shortJumpAcross (hG : IsPentagraph G)
    {C : Set V} (hC : IsFiveHole G C) {s₁ t₁ s₂ t₂ c : V}
    {P₁ : G.Walk s₁ t₁} {P₂ : G.Walk s₂ t₂}
    (hP₁ : IsLocalJump G C P₁) (hP₂ : IsLocalJump G C P₂)
    (hinter : ({s₁, t₁} : Set V) ∩ {s₂, t₂} = {c})
    {s' t' : V} {Q : G.Walk s' t'} (hQ : IsShortJumpAcross G C c Q)
    (hQsub : interiorVerts Q ⊆ interiorVerts P₁ ∪ interiorVerts P₂) :
    ¬ IsShortJump G C P₁ ∧ ¬ IsShortJump G C P₂ := by
  have oneSide : ∀ {a₁ b₁ a₂ b₂ : V} (R₁ : G.Walk a₁ b₁) (R₂ : G.Walk a₂ b₂),
      IsLocalJump G C R₁ → IsLocalJump G C R₂ →
      ({a₁, b₁} : Set V) ∩ {a₂, b₂} = {c} →
      interiorVerts Q ⊆ interiorVerts R₁ ∪ interiorVerts R₂ →
      ¬ IsShortJump G C R₁ := by
    intro a₁ b₁ a₂ b₂ R₁ R₂ hR₁ hR₂ hint hsub
    obtain ⟨u₁, u₂, T₁, T₂, hu₁, hu₂, hcC, hu₁c, hu₂c, hu₁₂, hn₁, hn₂, hT₁, hT₂,
      hs₁, _, hi₁, hi₂⟩ := exists_oriented_localJumps hR₁ hR₂ hint
    obtain ⟨e, he0, he1, he3⟩ :=
      fiveHole_cycle_order_for_pair hC hu₁ hu₂ hcC hu₁c hu₂c hu₁₂ hn₁ hn₂
    let T₁' := T₁.copy he0.symm he3.symm
    let T₂' := T₂.copy he1.symm he3.symm
    have hQ' : IsShortJumpAcross G C (e 3).1 Q := he3.symm ▸ hQ
    have hsub' : interiorVerts Q ⊆ interiorVerts T₁' ∪ interiorVerts T₂' := by
      simpa [T₁', T₂', interiorVerts_copy, hi₁, hi₂] using hsub
    have hnot := not_isShortJump_left_of_shortJumpAcross hG hC e
      ((isLocalJump_copy _ _ _).mpr hT₁) ((isLocalJump_copy _ _ _).mpr hT₂) hQ' hsub'
    rw [isShortJump_copy] at hnot
    exact fun h ↦ hnot (hs₁.mpr h)
  exact ⟨oneSide P₁ P₂ hP₁ hP₂ hinter hQsub,
    oneSide P₂ P₁ hP₂ hP₁ (Set.inter_comm _ _ ▸ hinter)
      (Set.union_comm _ _ ▸ hQsub)⟩

private lemma unpack_oriented_localJumps (hG : IsPentagraph G)
    {C : Set V} (hC : IsFiveHole G C) (e : cycleGraph 5 ≃g G.induce C)
    {P₁ : G.Walk (e 0).1 (e 3).1} {P₂ : G.Walk (e 1).1 (e 3).1}
    (hP₁ : IsLocalJump G C P₁) (hP₂ : IsLocalJump G C P₂) :
    IsLocalJumpAcross G C (e 4).1 P₁ ∧ IsLocalJumpAcross G C (e 2).1 P₂ ∧
      IsSTJump G C P₁ ∧ IsSTJump G C P₂ ∧
      3 ≤ P₁.length ∧ 3 ≤ P₂.length ∧
      IsInducedPath P₁ ∧ IsInducedPath P₂ ∧
      interiorVerts P₁ ⊆ Cᶜ ∧ interiorVerts P₂ ⊆ Cᶜ := by
  have hloc₁ := isLocalJumpAcross_left_of_oriented e hP₁
  have hloc₂ := isLocalJumpAcross_right_of_oriented e hP₂
  have hST₁ := (isJumpAcross_iff.mp (isLocalJumpAcross_iff.mp hloc₁).1).1
  have hST₂ := (isJumpAcross_iff.mp (isLocalJumpAcross_iff.mp hloc₂).1).1
  exact ⟨hloc₁, hloc₂, hST₁, hST₂, hST₁.three_le_length hG hC, hST₂.three_le_length hG hC,
    (isSTJump_iff.mp hST₁).2.2.2.2.1, (isSTJump_iff.mp hST₂).2.2.2.2.1,
    (isSTJump_iff.mp hST₁).2.2.2.2.2, (isSTJump_iff.mp hST₂).2.2.2.2.2⟩

private lemma step1_case1 [Finite V] (hG : IsPentagraph G)
    {C : Set V} (hC : IsFiveHole G C) (e : cycleGraph 5 ≃g G.induce C)
    {P₁ : G.Walk (e 0).1 (e 3).1} {P₂ : G.Walk (e 1).1 (e 3).1}
    (hP₁ : IsLocalJump G C P₁) (hP₂ : IsLocalJump G C P₂)
    (hnoQ : ¬ ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C (e 3).1 Q ∧
      interiorVerts Q ⊆ interiorVerts P₁ ∪ interiorVerts P₂)
    (hmin : ∀ ⦃s₁' t₁' s₂' t₂' c' : V⦄ (P₁' : G.Walk s₁' t₁') (P₂' : G.Walk s₂' t₂'),
      IsLocalJump G C P₁' → IsLocalJump G C P₂' →
      ({s₁', t₁'} : Set V) ∩ {s₂', t₂'} = {c'} →
      (interiorVerts P₁' ∪ interiorVerts P₂').ncard <
        (interiorVerts P₁ ∪ interiorVerts P₂).ncard →
      ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C c' Q ∧
        interiorVerts Q ⊆ interiorVerts P₁' ∪ interiorVerts P₂')
    (hreach : ∃ (y : V) (hy : y ∈ interiorVerts P₂ \ {P₂.penultimate, P₂.snd}),
      (G.induce ((interiorVerts P₁ \ {P₁.penultimate, P₁.snd}) ∪
        (interiorVerts P₂ \ {P₂.penultimate, P₂.snd}) ∪ {P₁.snd})).Reachable
        ⟨P₁.snd, Or.inr rfl⟩ ⟨y, Or.inl (Or.inr hy)⟩) :
    False := by
  obtain ⟨hloc₁, hloc₂, _, hST₂, hlen₁, hlen₂, hP₁_ind, hP₂_ind, hP₁_intC, hP₂_intC⟩ :=
    unpack_oriented_localJumps hG hC e hP₁ hP₂
  let D₁ := interiorVerts P₁ \ {P₁.penultimate, P₁.snd}
  let D₂ := interiorVerts P₂ \ {P₂.penultimate, P₂.snd}
  let S := D₁ ∪ D₂ ∪ {P₁.snd}
  have hS_int : S ⊆ interiorVerts P₁ ∪ interiorVerts P₂ := by
    intro x hx
    rcases hx with (hx1 | hx2) | rfl
    · exact Or.inl hx1.1
    · exact Or.inr hx2.1
    · exact Or.inl (snd_mem_interiorVerts (by omega))
  have hS_C : S ⊆ Cᶜ := fun x hx ↦ (hS_int hx).elim (fun h ↦ hP₁_intC h) (fun h ↦ hP₂_intC h)
  obtain ⟨y, hyD₂, hreach_y⟩ := hreach
  have hnot_short₂ : ¬ IsShortJump G C P₂ := by
    intro hs₂
    have heq := interiorVerts_length_three_eq (isShortJump_iff.mp hs₂).2
    have hmem : y ∈ interiorVerts P₂ := hyD₂.1
    rw [heq] at hmem
    rcases hmem with rfl | rfl <;> exact hyD₂.2 (by simp)
  have hz_ex : ∃ z ∈ D₂, G.Adj (e 2).1 z := by
    have hnot := (hST₂.isShortJump_iff_no_other_neighbor hG hC).not.mp hnot_short₂
    push Not at hnot
    obtain ⟨w, hwC, hw1, hw3, z, hz2, hwz⟩ := hnot
    have hw2 : w = (e 2).1 := by
      let k := e.symm ⟨w, hwC⟩
      have hek : (e k).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwC⟩)
      have hno04 : ∀ x : Fin 5, x ≠ 0 → x ≠ 4 → x ≠ 1 → x ≠ 3 → x = 2 := by decide
      have hk1 : k ≠ 1 := fun h ↦ hw1 (by rw [← hek, h])
      have hk3 : k ≠ 3 := fun h ↦ hw3 (by rw [← hek, h])
      have hk0 : k ≠ 0 := by
        intro hk0'
        rw [hk0'] at hek
        refine (isLocalJumpAcross_iff.mp hloc₂).2 ?_ hz2 hwz
        exact ⟨hwC, fun h ↦ by
          rcases h with h | h | h
          · exact fiveHole_val_ne e (by decide) (hek.trans h)
          · exact hw1 h
          · exact hw3 h⟩
      have hk4 : k ≠ 4 := by
        intro hk4'
        rw [hk4'] at hek
        refine (isLocalJumpAcross_iff.mp hloc₂).2 ?_ hz2 hwz
        exact ⟨hwC, fun h ↦ by
          rcases h with h | h | h
          · exact fiveHole_val_ne e (by decide) (hek.trans h)
          · exact hw1 h
          · exact hw3 h⟩
      rw [← hek, hno04 k hk0 hk4 hk1 hk3]
    subst hw2
    refine ⟨z, ⟨hz2, ?_⟩, hwz⟩
    rintro (rfl | rfl)
    · exact hG.not_adj_of_commonNeighbor
        ((fiveHole_adj_iff e 2 3).mpr (by decide))
        (P₂.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))).symm hwz
    · exact hG.not_adj_of_commonNeighbor
        ((fiveHole_adj_iff e 2 1).mpr (by decide))
        (P₂.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))) hwz
  obtain ⟨z, hzD₂, hz2⟩ := hz_ex
  have hreach_zy : (G.induce D₂).Reachable ⟨z, hzD₂⟩ ⟨y, hyD₂⟩ := by
    obtain ⟨m, hm, hmint⟩ := exists_middle_walk_of_three_le (isInducedPath_iff.mp hP₂_ind).1 hlen₂
    have hzm : z ∈ interiorVerts m := hmint.symm ▸ hzD₂
    have hym : y ∈ interiorVerts m := hmint.symm ▸ hyD₂
    exact reachable_induce_mono (fun _ hx ↦ by simpa [D₂, hmint] using hx)
      (reachable_interiorVerts_of_isPath hm hzm hym)
  have hreach_zb : (G.induce S).Reachable ⟨z, Or.inl (Or.inr hzD₂)⟩ ⟨P₁.snd, Or.inr rfl⟩ :=
    (reachable_induce_mono (fun _ hx ↦ Or.inl (Or.inr hx)) hreach_zy).trans hreach_y.symm
  let T₁ : Set V := {(e 2).1}
  let T₂ : Set V := {(e 0).1, (e 4).1}
  have hd₁₂ : Disjoint T₁ T₂ := by
    rw [Set.disjoint_left]
    rintro _ rfl (h | h)
    · exact fiveHole_val_ne e (by decide) h
    · exact fiveHole_val_ne e (by decide) h
  have hanti : ∀ x ∈ T₁, ∀ w ∈ T₂, ¬ G.Adj x w := by
    rintro _ rfl w (rfl | rfl) hadj
    · exact (by decide : ¬ (cycleGraph 5).Adj 2 0) ((fiveHole_adj_iff e 2 0).mp hadj)
    · exact (by decide : ¬ (cycleGraph 5).Adj 2 4) ((fiveHole_adj_iff e 2 4).mp hadj)
  have huniq₁ : ∀ x ∈ S, ∀ y₁ ∈ T₁, ∀ y₂ ∈ T₁, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂ := by
    rintro x _ _ rfl _ rfl _ _; rfl
  have huniq₂ : ∀ x ∈ S, ∀ y₁ ∈ T₂, ∀ y₂ ∈ T₂, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂ := by
    intro x hx y₁ hy₁ y₂ hy₂ hxy₁ hxy₂
    refine hG.unique_neighbor_in_fiveHole hC (hS_C hx) ?_ ?_ hxy₁ hxy₂
    · rcases hy₁ with rfl | rfl <;> exact (e _).2
    · rcases hy₂ with rfl | rfl <;> exact (e _).2
  have hb₁_c₀ : G.Adj P₁.snd (e 0).1 :=
    (P₁.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))).symm
  obtain ⟨u, hu, v, hv, Q, hQ_ind, _, hQ_int, _, hQ_no2⟩ :=
    exists_isInducedPath_between_sets hd₁₂ hanti huniq₁ huniq₂
      (Set.mem_singleton _) (Set.mem_insert _ _)
      (Or.inl (Or.inr hzD₂)) (Or.inr rfl) hz2 hb₁_c₀ hreach_zb
  obtain rfl : u = (e 2).1 := hu
  have hQ_no_e1 : ∀ x ∈ interiorVerts Q, ¬ G.Adj (e 1).1 x := by
    intro x hx h1x
    have hloc1_not : ∀ w ∈ interiorVerts P₁, ¬ G.Adj (e 1).1 w := fun w hw ↦
      (isLocalJumpAcross_iff.mp hloc₁).2 ⟨(e 1).2, by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fiveHole_val_ne e (by decide), fiveHole_val_ne e (by decide),
          fiveHole_val_ne e (by decide)⟩⟩ hw
    rcases hQ_int hx with (hx1 | hx2) | rfl
    · exact hloc1_not x hx1.1 h1x
    · exact hx2.2 (Or.inr (eq_snd_of_adj_start_of_isInducedPath hP₂_ind hx2.1 h1x))
    · exact hloc1_not P₁.snd (snd_mem_interiorVerts (by omega)) h1x
  have hQ_no_e3 : ∀ x ∈ interiorVerts Q, ¬ G.Adj (e 3).1 x := by
    intro x hx h3x
    rcases hQ_int hx with (hx1 | hx2) | rfl
    · exact hx1.2 (Or.inl (eq_penultimate_of_adj_end_of_isInducedPath hP₁_ind hx1.1 h3x.symm))
    · exact hx2.2 (Or.inl (eq_penultimate_of_adj_end_of_isInducedPath hP₂_ind hx2.1 h3x.symm))
    · exact snd_ne_penultimate_of_isPath (isInducedPath_iff.mp hP₁_ind).1 hlen₁
        (eq_penultimate_of_adj_end_of_isInducedPath hP₁_ind
          (snd_mem_interiorVerts (by omega)) h3x.symm)
  have hvC : v ∈ C := by rcases hv with rfl | rfl <;> exact (e _).2
  have h2v_ne : (e 2).1 ≠ v := by rintro h; exact Set.disjoint_left.mp hd₁₂ rfl (h ▸ hv)
  have h2v_nadj : ¬ G.Adj (e 2).1 v := hanti (e 2).1 rfl v hv
  have hQ_ST : IsSTJump G C Q :=
    isSTJump_iff.mpr ⟨(e 2).2, hvC, h2v_ne, h2v_nadj, hQ_ind, fun _ hx ↦ hS_C (hQ_int hx)⟩
  have hQ_short : IsShortJump G C Q := by
    refine (hQ_ST.isShortJump_iff_no_other_neighbor hG hC).mpr fun w hwC hw2 hwv x hx hwx ↦ ?_
    set k := e.symm ⟨w, hwC⟩
    have hek : (e k).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwC⟩)
    rw [← hek] at hw2 hwv hwx
    have hk2 : k ≠ 2 := fun h ↦ hw2 (by rw [h])
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := k.isLt; omega
    rcases hk with hk0 | hk1 | hk2' | hk3 | hk4
    · rw [hk0] at hwv hwx; exact hQ_no2 (e 0).1 (Set.mem_insert _ _) hwv x hx hwx
    · rw [hk1] at hwx; exact hQ_no_e1 x hx hwx
    · exact absurd hk2' hk2
    · rw [hk3] at hwx; exact hQ_no_e3 x hx hwx
    · rw [hk4] at hwv hwx; exact hQ_no2 (e 4).1 (Set.mem_insert_of_mem _ rfl) hwv x hx hwx
  rcases hv with rfl | rfl
  · have hQ_loc_full : IsLocalJump G C Q := (hQ_short.isLocalJump hG hC).1
    have hint_PQ : ({(e 0).1, (e 3).1} : Set V) ∩ {(e 2).1, (e 0).1} = {(e 0).1} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h0 | h3, h2 | h0'⟩
        · exact h0
        · exact h0
        · exact absurd (h3.symm.trans h2) (fiveHole_val_ne e (by decide))
        · exact h0'
      · rintro rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩
    have hb₂_not₁ : P₂.snd ∉ interiorVerts P₁ := fun hb₂₁ ↦
      (isLocalJumpAcross_iff.mp hloc₁).2 ⟨(e 1).2, by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fiveHole_val_ne e (by decide), fiveHole_val_ne e (by decide),
          fiveHole_val_ne e (by decide)⟩⟩
        hb₂₁ (P₂.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega)))
    have hb₁₂_ne : P₁.snd ≠ P₂.snd := fun heq ↦
      hb₂_not₁ (heq ▸ snd_mem_interiorVerts (by omega))
    have hb₂_notQ : P₂.snd ∉ interiorVerts Q := fun hb₂Q ↦ by
      rcases hQ_int hb₂Q with (h1 | h2) | h3
      · exact hb₂_not₁ h1.1
      · exact h2.2 (Or.inr rfl)
      · exact hb₁₂_ne h3.symm
    have hsub_PQ : interiorVerts P₁ ∪ interiorVerts Q ⊆ interiorVerts P₁ ∪ interiorVerts P₂ :=
      Set.union_subset Set.subset_union_left (hQ_int.trans hS_int)
    have hssub : interiorVerts P₁ ∪ interiorVerts Q ⊂ interiorVerts P₁ ∪ interiorVerts P₂ := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨hsub_PQ, fun heq ↦ ?_⟩
      have hb₂_in : P₂.snd ∈ interiorVerts P₁ ∪ interiorVerts P₂ :=
        Or.inr (snd_mem_interiorVerts (by omega))
      rw [← heq] at hb₂_in
      exact hb₂_in.elim hb₂_not₁ hb₂_notQ
    obtain ⟨s'', t'', Q', hQ', hQ'sub⟩ :=
      hmin P₁ Q hP₁ hQ_loc_full hint_PQ (Set.ncard_lt_ncard hssub (Set.toFinite _))
    obtain ⟨hQ'ST, _, hc₀s'', hc₀t''⟩ := isJumpAcross_iff.mp (isShortJumpAcross_iff.mp hQ').1
    obtain ⟨hs''C, ht''C, hst'', _⟩ := isSTJump_iff.mp hQ'ST
    have hQ'len := (isShortJumpAcross_iff.mp hQ').2
    set i := e.symm ⟨s'', hs''C⟩
    set j := e.symm ⟨t'', ht''C⟩
    have hei : (e i).1 = s'' := congrArg Subtype.val (e.apply_symm_apply ⟨s'', hs''C⟩)
    have hej : (e j).1 = t'' := congrArg Subtype.val (e.apply_symm_apply ⟨t'', ht''C⟩)
    have hij : i ≠ j := fun h ↦ hst'' (by rw [← hei, ← hej, h])
    have h0i : (cycleGraph 5).Adj 0 i := (fiveHole_adj_iff e 0 i).mp (hei ▸ hc₀s'')
    have h0j : (cycleGraph 5).Adj 0 j := (fiveHole_adj_iff e 0 j).mp (hej ▸ hc₀t'')
    have he1 : s'' = (e 1).1 ∨ t'' = (e 1).1 := by
      have hc1 : ∀ a b : Fin 5, a ≠ b → (cycleGraph 5).Adj 0 a → (cycleGraph 5).Adj 0 b →
          a = 1 ∨ b = 1 := by decide
      rcases hc1 i j hij h0i h0j with hi1 | hj1
      · exact Or.inl (by rw [← hei, hi1])
      · exact Or.inr (by rw [← hej, hj1])
    have hw_ex : ∃ w ∈ interiorVerts Q', G.Adj (e 1).1 w := by
      rcases he1 with rfl | rfl
      · exact ⟨Q'.snd, snd_mem_interiorVerts (by omega),
          Q'.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))⟩
      · exact ⟨Q'.penultimate, penultimate_mem_interiorVerts (by omega),
          (Q'.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))).symm⟩
    obtain ⟨w, hwQ', hw1⟩ := hw_ex
    rcases hQ'sub hwQ' with hwP₁ | hwQ
    · refine (isLocalJumpAcross_iff.mp hloc₁).2 ⟨(e 1).2, ?_⟩ hwP₁ hw1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fiveHole_val_ne e (by decide), fiveHole_val_ne e (by decide),
        fiveHole_val_ne e (by decide)⟩
    · exact hQ_no_e1 w hwQ hw1
  · refine hnoQ ⟨(e 2).1, (e 4).1, Q, ?_, hQ_int.trans hS_int⟩
    rw [isShortJumpAcross_iff, isJumpAcross_iff]
    exact ⟨⟨hQ_ST, (e 3).2, (fiveHole_adj_iff e 3 2).mpr (by decide),
      (fiveHole_adj_iff e 3 4).mpr (by decide)⟩, (isShortJump_iff.mp hQ_short).2⟩

private lemma step1_anticomplete [Finite V] (hG : IsPentagraph G) {C : Set V}
    (hC : IsFiveHole G C) (e : cycleGraph 5 ≃g G.induce C)
    {P₁ : G.Walk (e 0).1 (e 3).1} {P₂ : G.Walk (e 1).1 (e 3).1}
    (hP₁ : IsLocalJump G C P₁) (hP₂ : IsLocalJump G C P₂)
    (hnoQ : ¬ ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C (e 3).1 Q ∧
      interiorVerts Q ⊆ interiorVerts P₁ ∪ interiorVerts P₂)
    (hmin : ∀ ⦃s₁' t₁' s₂' t₂' c' : V⦄ (P₁' : G.Walk s₁' t₁') (P₂' : G.Walk s₂' t₂'),
      IsLocalJump G C P₁' → IsLocalJump G C P₂' →
      ({s₁', t₁'} : Set V) ∩ {s₂', t₂'} = {c'} →
      (interiorVerts P₁' ∪ interiorVerts P₂').ncard <
        (interiorVerts P₁ ∪ interiorVerts P₂).ncard →
      ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C c' Q ∧
        interiorVerts Q ⊆ interiorVerts P₁' ∪ interiorVerts P₂') :
    IsAnticomplete G ((interiorVerts P₁ \ {P₁.penultimate, P₁.snd}) ∪ {P₁.snd})
      ((interiorVerts P₂ \ {P₂.penultimate, P₂.snd}) ∪ {P₂.snd}) := by
  obtain ⟨hloc₁, hloc₂, _, _, hlen₁, hlen₂, hP₁_ind, hP₂_ind, hP₁_intC, hP₂_intC⟩ :=
    unpack_oriented_localJumps hG hC e hP₁ hP₂
  have hP₁_path := (isInducedPath_iff.mp hP₁_ind).1
  have hP₂_path := (isInducedPath_iff.mp hP₂_ind).1
  have hb₂_not₁ : P₂.snd ∉ interiorVerts P₁ := fun hb₂₁ ↦
    (isLocalJumpAcross_iff.mp hloc₁).2 ⟨(e 1).2, by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fiveHole_val_ne e (by decide), fiveHole_val_ne e (by decide),
        fiveHole_val_ne e (by decide)⟩⟩
      hb₂₁ (P₂.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega)))
  have hb₁_not₂ : P₁.snd ∉ interiorVerts P₂ := fun hb₁₂ ↦
    (isLocalJumpAcross_iff.mp hloc₂).2 ⟨(e 0).2, by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fiveHole_val_ne e (by decide), fiveHole_val_ne e (by decide),
        fiveHole_val_ne e (by decide)⟩⟩
      hb₁₂ (P₁.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega)))
  have hnot_b₁₂ : ¬ G.Adj P₁.snd P₂.snd := by
    intro hadj
    have hb₁C : P₁.snd ∉ C := hP₁_intC (snd_mem_interiorVerts (by omega))
    have hb₂C : P₂.snd ∉ C := hP₂_intC (snd_mem_interiorVerts (by omega))
    have h0b₁ : G.Adj (e 0).1 P₁.snd := P₁.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))
    have hb₂1 : G.Adj P₂.snd (e 1).1 :=
      (P₂.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))).symm
    have h10 : G.Adj (e 1).1 (e 0).1 := (fiveHole_adj_iff e 1 0).mpr (by decide)
    let cyc : G.Walk (e 0).1 (e 0).1 :=
      Walk.cons h0b₁ (Walk.cons hadj (Walk.cons hb₂1 (Walk.cons h10 Walk.nil)))
    have hcyc : cyc.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      have h0_ne_b₂ : (e 0).1 ≠ P₂.snd := fun h ↦ hb₂C (h ▸ (e 0).2)
      have hb₁_ne_1 : P₁.snd ≠ (e 1).1 := fun h ↦ hb₁C (h ▸ (e 1).2)
      have hb₁_ne_b₂ : P₁.snd ≠ P₂.snd := hadj.ne
      have h0_ne_1 : (e 0).1 ≠ (e 1).1 := fiveHole_val_ne e (by decide)
      refine ⟨by simp [h0b₁.ne.symm, hadj.ne, hb₂1.ne, hb₁_ne_1, h0_ne_1.symm, h0_ne_b₂.symm], ?_⟩
      simp [h0_ne_b₂, hb₁_ne_b₂, hb₁_ne_1, h0_ne_1]
    have h5 := hG.five_le_length_of_isCycle hcyc
    simp [cyc] at h5
  let D₁ := interiorVerts P₁ \ {P₁.penultimate, P₁.snd}
  let D₂ := interiorVerts P₂ \ {P₂.penultimate, P₂.snd}
  have hsub₁ : D₁ ∪ {P₁.snd} ⊆ interiorVerts P₁ \ {P₁.penultimate} := by
    rintro x (hx | rfl)
    · exact ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩
    · exact ⟨snd_mem_interiorVerts (by omega), snd_ne_penultimate_of_isPath hP₁_path hlen₁⟩
  have hsub₂ : D₂ ∪ {P₂.snd} ⊆ interiorVerts P₂ \ {P₂.penultimate} := by
    rintro x (hx | rfl)
    · exact ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩
    · exact ⟨snd_mem_interiorVerts (by omega), snd_ne_penultimate_of_isPath hP₂_path hlen₂⟩
  have hsub₁' : interiorVerts P₁ \ {P₁.penultimate} ⊆ D₁ ∪ {P₁.snd} := by
    rintro x ⟨hx, hxa⟩
    by_cases hxb : x = P₁.snd
    · exact Or.inr hxb
    · exact Or.inl ⟨hx, fun h ↦ h.elim hxa hxb⟩
  have hsub₂' : interiorVerts P₂ \ {P₂.penultimate} ⊆ D₂ ∪ {P₂.snd} := by
    rintro x ⟨hx, hxa⟩
    by_cases hxb : x = P₂.snd
    · exact Or.inr hxb
    · exact Or.inl ⟨hx, fun h ↦ h.elim hxa hxb⟩
  have hr₁ : ∀ (x : V) (hx : x ∈ D₁ ∪ {P₁.snd}),
      (G.induce (D₁ ∪ D₂ ∪ {P₁.snd})).Reachable ⟨P₁.snd, Or.inr rfl⟩
        ⟨x, Or.elim hx (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr h)⟩ := by
    intro x hx
    have hx' := hsub₁ hx
    exact reachable_induce_mono (fun _ hz ↦ Or.elim (hsub₁' hz)
      (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr h))
      (reachable_snd_to_interior_ne_penultimate hP₁_path hlen₁ hx'.1 hx'.2)
  have flip_case : ∀ (y : V) (hy : y ∈ D₁),
      (G.induce (D₂ ∪ D₁ ∪ {P₂.snd})).Reachable ⟨P₂.snd, Or.inr rfl⟩
        ⟨y, Or.inl (Or.inr hy)⟩ → False := by
    intro y hy hr
    let e' := cycleFlip.trans e
    have hnoQ' : ¬ ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C (e' 3).1 Q ∧
        interiorVerts Q ⊆ interiorVerts P₂ ∪ interiorVerts P₁ := by
      rw [Set.union_comm]; exact hnoQ
    have hmin' : ∀ ⦃s₁' t₁' s₂' t₂' c' : V⦄ (Q₁ : G.Walk s₁' t₁') (Q₂ : G.Walk s₂' t₂'),
        IsLocalJump G C Q₁ → IsLocalJump G C Q₂ →
        ({s₁', t₁'} : Set V) ∩ {s₂', t₂'} = {c'} →
        (interiorVerts Q₁ ∪ interiorVerts Q₂).ncard <
          (interiorVerts P₂ ∪ interiorVerts P₁).ncard →
        ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C c' Q ∧
          interiorVerts Q ⊆ interiorVerts Q₁ ∪ interiorVerts Q₂ := by
      rw [Set.union_comm]; exact hmin
    exact step1_case1 hG hC e' (P₁ := P₂) (P₂ := P₁) hP₂ hP₁ hnoQ' hmin' ⟨y, hy, hr⟩
  by_contra hnot
  rw [isAnticomplete_iff, not_and_or, Set.not_disjoint_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨z, hz1, hz2⟩ | ⟨x, hx1, y, hy2, hxy⟩
  · have hzD₁ : z ∈ D₁ := hz1.elim id fun h ↦ absurd (h ▸ (hsub₂ hz2).1) hb₁_not₂
    have hzD₂ : z ∈ D₂ := hz2.elim id fun h ↦ absurd (h ▸ (hsub₁ hz1).1) hb₂_not₁
    exact step1_case1 hG hC e hP₁ hP₂ hnoQ hmin ⟨z, hzD₂, hr₁ z (Or.inl hzD₁)⟩
  · rcases hy2 with hyD₂ | rfl
    · have hadj : (G.induce (D₁ ∪ D₂ ∪ {P₁.snd})).Adj
          ⟨x, hx1.elim (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr h)⟩
          ⟨y, Or.inl (Or.inr hyD₂)⟩ := hxy
      exact step1_case1 hG hC e hP₁ hP₂ hnoQ hmin ⟨y, hyD₂, (hr₁ x hx1).trans hadj.reachable⟩
    · have hxD₁ : x ∈ D₁ := hx1.elim id fun h ↦ absurd (h ▸ hxy) hnot_b₁₂
      have hadj : (G.induce (D₂ ∪ D₁ ∪ {P₂.snd})).Adj
          ⟨P₂.snd, Or.inr rfl⟩ ⟨x, Or.inl (Or.inr hxD₁)⟩ := hxy.symm
      exact flip_case x hxD₁ hadj.reachable

private lemma case_same_penultimate (hG : IsPentagraph G) (hnoP2 : IsEmpty (petersenTwo ↪g G))
    {C : Set V} (hC : IsFiveHole G C) (e : cycleGraph 5 ≃g G.induce C)
    {P₁ : G.Walk (e 0).1 (e 3).1} {P₂ : G.Walk (e 1).1 (e 3).1}
    (hP₁ : IsLocalJump G C P₁) (hP₂ : IsLocalJump G C P₂)
    (hanti : IsAnticomplete G ((interiorVerts P₁ \ {P₁.penultimate, P₁.snd}) ∪ {P₁.snd})
      ((interiorVerts P₂ \ {P₂.penultimate, P₂.snd}) ∪ {P₂.snd}))
    (ha : P₁.penultimate = P₂.penultimate) : False := by
  obtain ⟨hloc₁, hloc₂, _, _, hlen₁, hlen₂, hP₁_ind, hP₂_ind, hP₁_intC, hP₂_intC⟩ :=
    unpack_oriented_localJumps hG hC e hP₁ hP₂
  have hodd₁ := hP₁.odd_length hG hC
  have hodd₂ := hP₂.odd_length hG hC
  obtain ⟨P₁', hP₁'_ind, hP₁'_len, hP₁'_int⟩ := exists_tail_to_start hP₁_ind (by omega)
  obtain ⟨P₂', hP₂'_ind, hP₂'_len, hP₂'_int⟩ := exists_tail_to_start hP₂_ind (by omega)
  let P₂'' : G.Walk P₁.penultimate (e 1).1 := P₂'.copy ha.symm rfl
  have hP₂''_ind : IsInducedPath P₂'' := (isInducedPath_copy _ _ _).mpr hP₂'_ind
  have hP₂''_len : P₂''.length + 1 = P₂.length := by simpa [P₂''] using hP₂'_len
  have hP₂''_int : interiorVerts P₂'' = interiorVerts P₂ \ {P₂.penultimate} := by
    simpa [P₂'', interiorVerts_copy] using hP₂'_int
  have h01 : G.Adj (e 0).1 (e 1).1 := (fiveHole_adj_iff e 0 1).mpr (by decide)
  let W : G.Walk (e 0).1 P₁.penultimate := Walk.cons h01 P₂''.reverse
  have hP₂''_supp : ∀ x ∈ P₂''.reverse.support, x = (e 1).1 ∨ x ∈ interiorVerts P₂ := by
    intro x hx
    rw [Walk.support_reverse, List.mem_reverse] at hx
    by_cases h1 : x = (e 1).1
    · exact Or.inl h1
    · by_cases hpen : x = P₁.penultimate
      · exact Or.inr (hpen ▸ ha ▸ penultimate_mem_interiorVerts (by omega))
      · refine Or.inr ?_
        have hxm :=
          mem_interiorVerts_of_mem_support_ne (isInducedPath_iff.mp hP₂''_ind).1 hx hpen h1
        rw [hP₂''_int] at hxm
        exact hxm.1
  have hc₀_not_supp : (e 0).1 ∉ P₂''.reverse.support := fun hmem ↦ by
    rcases hP₂''_supp (e 0).1 hmem with h | h
    · exact fiveHole_val_ne e (by decide) h
    · exact hP₂_intC h (e 0).2
  have hc₀_adj_supp : ∀ x ∈ P₂''.reverse.support, G.Adj (e 0).1 x → x = (e 1).1 := by
    intro x hx h0x
    rcases hP₂''_supp x hx with rfl | hx2
    · rfl
    · exfalso
      refine (isLocalJumpAcross_iff.mp hloc₂).2 ⟨(e 0).2, ?_⟩ hx2 h0x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fiveHole_val_ne e (by decide), fiveHole_val_ne e (by decide),
        fiveHole_val_ne e (by decide)⟩
  have hW_ind : IsInducedPath W :=
    isInducedPath_cons_iff.mpr ⟨(isInducedPath_reverse _).mpr hP₂''_ind, hc₀_not_supp, hc₀_adj_supp⟩
  have hW_int : interiorVerts W = insert (e 1).1 (interiorVerts P₂ \ {P₂.penultimate}) := by
    have hlen_pos : 1 ≤ P₂''.reverse.length := by rw [Walk.length_reverse]; omega
    obtain ⟨heq, _⟩ := interiorVerts_eq_insert_of_cons (isInducedPath_iff.mp hW_ind).1 hlen_pos
    rw [heq, interiorVerts_reverse, hP₂''_int]
  have hP₁'_sub : interiorVerts P₁' ⊆ (interiorVerts P₁ \ {P₁.penultimate, P₁.snd}) ∪ {P₁.snd} := by
    intro x hx
    rw [hP₁'_int] at hx
    by_cases hxb : x = P₁.snd
    · exact Or.inr hxb
    · exact Or.inl ⟨hx.1, fun h ↦ h.elim hx.2 hxb⟩
  have hP₂_sub : interiorVerts P₂ \ {P₂.penultimate} ⊆
      (interiorVerts P₂ \ {P₂.penultimate, P₂.snd}) ∪ {P₂.snd} := by
    intro x hx
    by_cases hxb : x = P₂.snd
    · exact Or.inr hxb
    · exact Or.inl ⟨hx.1, fun h ↦ h.elim hx.2 hxb⟩
  have hanti_W : IsAnticomplete G (interiorVerts P₁') (interiorVerts W.reverse) := by
    rw [interiorVerts_reverse, hW_int, isAnticomplete_iff]
    have hanti' := isAnticomplete_iff.mp (hanti.mono hP₁'_sub hP₂_sub)
    refine ⟨Set.disjoint_left.mpr fun x hx1 hxW ↦ ?_, fun x hx1 y hyW hxy ↦ ?_⟩
    · rcases hxW with rfl | hx2
      · exact hP₁_intC (hP₁'_int ▸ hx1).1 (e 1).2
      · exact Set.disjoint_left.mp hanti'.1 hx1 hx2
    · rcases hyW with rfl | hy2
      · refine (isLocalJumpAcross_iff.mp hloc₁).2 ⟨(e 1).2, ?_⟩ (hP₁'_int ▸ hx1).1 hxy.symm
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fiveHole_val_ne e (by decide), fiveHole_val_ne e (by decide),
          fiveHole_val_ne e (by decide)⟩
      · exact hanti'.2 hx1 hy2 hxy
  have hsum_odd : Odd (P₁'.length + W.reverse.length) := by
    obtain ⟨k₁, hk₁⟩ := hodd₁
    obtain ⟨k₂, hk₂⟩ := hodd₂
    have hWlen : W.reverse.length = P₂.length := by
      simp [W, hP₂''_len]
    rw [hWlen]
    refine ⟨k₁ + k₂, ?_⟩
    omega
  have h5 := hG.length_add_eq_five_of_odd hP₁'_ind ((isInducedPath_reverse _).mpr hW_ind)
    (by omega) (by simp [W]; omega) hsum_odd hanti_W
  have hWlen : W.reverse.length = P₂.length := by simp [W, hP₂''_len]
  have hlen₁_eq : P₁.length = 3 := by omega
  have hlen₂_eq : P₂.length = 3 := by omega
  obtain ⟨hc₀b₁, hb₁a, hac₃⟩ := adj_of_length_eq_three hlen₁_eq
  obtain ⟨hc₁b₂, hb₂a, _⟩ := adj_of_length_eq_three hlen₂_eq
  have ha_notC : P₁.penultimate ∉ C := hP₁_intC (penultimate_mem_interiorVerts (by omega))
  have hb₁_notC : P₁.snd ∉ C := hP₁_intC (snd_mem_interiorVerts (by omega))
  have hb₂_notC : P₂.snd ∉ C := hP₂_intC (snd_mem_interiorVerts (by omega))
  exact hnoP2.false (petersenTwo_embedding_of_fiveHole_common_stem hG e ha_notC hb₁_notC hb₂_notC
    hac₃.symm hb₁a.symm hc₀b₁.symm (ha ▸ hb₂a.symm) hc₁b₂.symm).some

private lemma adj_penultimate_left_contradiction [Finite V] (hG : IsPentagraph G)
    {C : Set V} (hC : IsFiveHole G C) (e : cycleGraph 5 ≃g G.induce C)
    {P₁ : G.Walk (e 0).1 (e 3).1} {P₂ : G.Walk (e 1).1 (e 3).1}
    (hP₁ : IsLocalJump G C P₁) (hP₂ : IsLocalJump G C P₂)
    (hnoQ : ¬ ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C (e 3).1 Q ∧
      interiorVerts Q ⊆ interiorVerts P₁ ∪ interiorVerts P₂)
    (hmin : ∀ ⦃s₁' t₁' s₂' t₂' c' : V⦄ (P₁' : G.Walk s₁' t₁') (P₂' : G.Walk s₂' t₂'),
      IsLocalJump G C P₁' → IsLocalJump G C P₂' →
      ({s₁', t₁'} : Set V) ∩ {s₂', t₂'} = {c'} →
      (interiorVerts P₁' ∪ interiorVerts P₂').ncard <
        (interiorVerts P₁ ∪ interiorVerts P₂).ncard →
      ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C c' Q ∧
        interiorVerts Q ⊆ interiorVerts P₁' ∪ interiorVerts P₂')
    (ha_ne : P₁.penultimate ≠ P₂.penultimate)
    {y : V} (hy : y ∈ (interiorVerts P₂ \ {P₂.penultimate, P₂.snd}) ∪ {P₂.snd})
    (hay : G.Adj P₁.penultimate y) : False := by
  obtain ⟨_, hloc₂, _, _, hlen₁, hlen₂, hP₁_ind, hP₂_ind, hP₁_intC, hP₂_intC⟩ :=
    unpack_oriented_localJumps hG hC e hP₁ hP₂
  let S : Set V := {P₁.penultimate} ∪ (interiorVerts P₂ \ {P₂.penultimate})
  have hS_int : S ⊆ interiorVerts P₁ ∪ interiorVerts P₂ := by
    rintro x (rfl | hx2)
    · exact Or.inl (penultimate_mem_interiorVerts (by omega))
    · exact Or.inr hx2.1
  have hS_C : S ⊆ Cᶜ := fun x hx ↦ (hS_int hx).elim (fun h ↦ hP₁_intC h) (fun h ↦ hP₂_intC h)
  have hy_sub : y ∈ interiorVerts P₂ \ {P₂.penultimate} := by
    rcases hy with hyD | rfl
    · exact ⟨hyD.1, fun h ↦ hyD.2 (Or.inl h)⟩
    · exact ⟨snd_mem_interiorVerts (by omega),
        snd_ne_penultimate_of_isPath (isInducedPath_iff.mp hP₂_ind).1 hlen₂⟩
  have hb₂_sub : P₂.snd ∈ S := Or.inr ⟨snd_mem_interiorVerts (by omega),
    snd_ne_penultimate_of_isPath (isInducedPath_iff.mp hP₂_ind).1 hlen₂⟩
  have hr_b₂y : (G.induce S).Reachable ⟨P₂.snd, hb₂_sub⟩ ⟨y, Or.inr hy_sub⟩ :=
    reachable_induce_mono (fun _ hx ↦ Or.inr hx)
      (reachable_snd_to_interior_ne_penultimate (isInducedPath_iff.mp hP₂_ind).1
        hlen₂ hy_sub.1 hy_sub.2)
  have hr_ya₁ : (G.induce S).Adj ⟨y, Or.inr hy_sub⟩ ⟨P₁.penultimate, Or.inl rfl⟩ := hay.symm
  have hr_b₂a₁ : (G.induce S).Reachable ⟨P₂.snd, hb₂_sub⟩ ⟨P₁.penultimate, Or.inl rfl⟩ :=
    hr_b₂y.trans hr_ya₁.reachable
  have hc₁₃_ne : (e 1).1 ≠ (e 3).1 := fiveHole_val_ne e (by decide)
  have hc₁₃_nadj : ¬ G.Adj (e 1).1 (e 3).1 :=
    fun h ↦ (by decide : ¬ (cycleGraph 5).Adj 1 3) ((fiveHole_adj_iff e 1 3).mp h)
  obtain ⟨P₂', hP₂'_ind, _, hP₂'_int⟩ := exists_isInducedPath_interior_subset S hc₁₃_ne hc₁₃_nadj
    hb₂_sub (Or.inl rfl) (P₂.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega)))
    (P₁.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))) hr_b₂a₁
  have hP₂'_ST : IsSTJump G C P₂' :=
    isSTJump_iff.mpr ⟨(e 1).2, (e 3).2, hc₁₃_ne, hc₁₃_nadj, hP₂'_ind,
      fun _ hx ↦ hS_C (hP₂'_int hx)⟩
  have hP₂'_loc : IsLocalJump G C P₂' := by
    refine isLocalJump_iff.mpr ⟨(e 2).1, isLocalJumpAcross_iff.mpr
      ⟨isJumpAcross_iff.mpr ⟨hP₂'_ST, (e 2).2, (fiveHole_adj_iff e 2 1).mpr (by decide),
        (fiveHole_adj_iff e 2 3).mpr (by decide)⟩, ?_⟩⟩
    rintro w ⟨hwC, hw_not⟩ x hx hwx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw_not
    rcases hP₂'_int hx with rfl | hx2
    · set k := e.symm ⟨w, hwC⟩
      have hek : (e k).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwC⟩)
      rw [← hek] at hw_not hwx
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
        have := k.isLt; omega
      rcases hk with hk0 | hk1 | hk2 | hk3 | hk4
      · rw [hk0] at hwx
        exact snd_ne_penultimate_of_isPath (isInducedPath_iff.mp hP₁_ind).1 hlen₁
          (eq_snd_of_adj_start_of_isInducedPath hP₁_ind
            (penultimate_mem_interiorVerts (by omega)) hwx).symm
      · rw [hk1] at hw_not; exact hw_not.2.1 rfl
      · rw [hk2] at hw_not; exact hw_not.1 rfl
      · rw [hk3] at hw_not; exact hw_not.2.2 rfl
      · rw [hk4] at hwx
        exact hG.not_adj_of_commonNeighbor
          ((fiveHole_adj_iff e 4 3).mpr (by decide))
          (P₁.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))).symm hwx
    · exact (isLocalJumpAcross_iff.mp hloc₂).2 ⟨hwC, by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact hw_not⟩ hx2.1 hwx
  have ha₂_not₁ : P₂.penultimate ∉ interiorVerts P₁ := fun ha₂₁ ↦
    ha_ne (eq_penultimate_of_adj_end_of_isInducedPath hP₁_ind ha₂₁
      (P₂.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega)))).symm
  have ha₂_notS : P₂.penultimate ∉ S := by
    rintro (h | h)
    · exact ha_ne h.symm
    · exact h.2 rfl
  have hsub : interiorVerts P₁ ∪ interiorVerts P₂' ⊆ interiorVerts P₁ ∪ interiorVerts P₂ :=
    Set.union_subset Set.subset_union_left (hP₂'_int.trans hS_int)
  have hssub : interiorVerts P₁ ∪ interiorVerts P₂' ⊂ interiorVerts P₁ ∪ interiorVerts P₂ := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    have ha₂_in : P₂.penultimate ∈ interiorVerts P₁ ∪ interiorVerts P₂ :=
      Or.inr (penultimate_mem_interiorVerts (by omega))
    rw [← heq] at ha₂_in
    exact ha₂_in.elim ha₂_not₁ fun h ↦ ha₂_notS (hP₂'_int h)
  have hint_PP : ({(e 0).1, (e 3).1} : Set V) ∩ {(e 1).1, (e 3).1} = {(e 3).1} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0 | h0, h1 | h1⟩
      · exact absurd (h0.symm.trans h1) (fiveHole_val_ne e (by decide))
      · exact h1
      · exact h0
      · exact h0
    · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
  obtain ⟨s', t', Q, hQ, hQsub⟩ :=
    hmin P₁ P₂' hP₁ hP₂'_loc hint_PP (Set.ncard_lt_ncard hssub (Set.toFinite _))
  exact hnoQ ⟨s', t', Q, hQ, hQsub.trans hsub⟩

private lemma exists_shortJumpAcross_aux [Finite V] (hG : IsPentagraph G)
    (hnoP2 : IsEmpty (petersenTwo ↪g G)) {C : Set V} (hC : IsFiveHole G C)
    {s₁ t₁ s₂ t₂ c : V} {P₁ : G.Walk s₁ t₁} {P₂ : G.Walk s₂ t₂}
    (hP₁ : IsLocalJump G C P₁) (hP₂ : IsLocalJump G C P₂)
    (hinter : ({s₁, t₁} : Set V) ∩ {s₂, t₂} = {c}) :
    ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C c Q ∧
      interiorVerts Q ⊆ interiorVerts P₁ ∪ interiorVerts P₂ := by
  by_contra hnone
  let S_n : Set ℕ := {n : ℕ | ∃ (a₁ b₁ a₂ b₂ d : V) (Q₁ : G.Walk a₁ b₁) (Q₂ : G.Walk a₂ b₂),
    IsLocalJump G C Q₁ ∧ IsLocalJump G C Q₂ ∧
    ({a₁, b₁} : Set V) ∩ {a₂, b₂} = {d} ∧
    (¬ ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C d Q ∧
      interiorVerts Q ⊆ interiorVerts Q₁ ∪ interiorVerts Q₂) ∧
    (interiorVerts Q₁ ∪ interiorVerts Q₂).ncard = n}
  have hS_ne : S_n.Nonempty :=
    ⟨_, s₁, t₁, s₂, t₂, c, P₁, P₂, hP₁, hP₂, hinter, hnone, rfl⟩
  obtain ⟨a₁, b₁, a₂, b₂, d, Q₁, Q₂, hQ₁, hQ₂, hint_Q, hnoQ, hcard⟩ := Nat.sInf_mem hS_ne
  have hmin_Q : ∀ ⦃s₁' t₁' s₂' t₂' c' : V⦄ (R₁ : G.Walk s₁' t₁') (R₂ : G.Walk s₂' t₂'),
      IsLocalJump G C R₁ → IsLocalJump G C R₂ →
      ({s₁', t₁'} : Set V) ∩ {s₂', t₂'} = {c'} →
      (interiorVerts R₁ ∪ interiorVerts R₂).ncard <
        (interiorVerts Q₁ ∪ interiorVerts Q₂).ncard →
      ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C c' Q ∧
        interiorVerts Q ⊆ interiorVerts R₁ ∪ interiorVerts R₂ := by
    intro s₁' t₁' s₂' t₂' c' R₁ R₂ hR₁ hR₂ hint_R hlt
    by_contra hnoR
    have hle : sInf S_n ≤ (interiorVerts R₁ ∪ interiorVerts R₂).ncard :=
      Nat.sInf_le ⟨s₁', t₁', s₂', t₂', c', R₁, R₂, hR₁, hR₂, hint_R, hnoR, rfl⟩
    omega
  obtain ⟨u₁, u₂, T₁, T₂, hu₁, hu₂, hdC, hu₁d, hu₂d, hu₁₂, hn₁, hn₂,
    hT₁, hT₂, _, _, hi₁, hi₂⟩ := exists_oriented_localJumps hQ₁ hQ₂ hint_Q
  obtain ⟨e, he0, he1, he3⟩ :=
    fiveHole_cycle_order_for_pair hC hu₁ hu₂ hdC hu₁d hu₂d hu₁₂ hn₁ hn₂
  let R₁ := T₁.copy he0.symm he3.symm
  let R₂ := T₂.copy he1.symm he3.symm
  have hR₁ : IsLocalJump G C R₁ := (isLocalJump_copy _ _ _).mpr hT₁
  have hR₂ : IsLocalJump G C R₂ := (isLocalJump_copy _ _ _).mpr hT₂
  have hnoR : ¬ ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C (e 3).1 Q ∧
      interiorVerts Q ⊆ interiorVerts R₁ ∪ interiorVerts R₂ := by
    simpa [R₁, R₂, interiorVerts_copy, hi₁, hi₂, he3] using hnoQ
  have hmin_R : ∀ ⦃s₁' t₁' s₂' t₂' c' : V⦄ (R₁' : G.Walk s₁' t₁') (R₂' : G.Walk s₂' t₂'),
      IsLocalJump G C R₁' → IsLocalJump G C R₂' →
      ({s₁', t₁'} : Set V) ∩ {s₂', t₂'} = {c'} →
      (interiorVerts R₁' ∪ interiorVerts R₂').ncard <
        (interiorVerts R₁ ∪ interiorVerts R₂).ncard →
      ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C c' Q ∧
        interiorVerts Q ⊆ interiorVerts R₁' ∪ interiorVerts R₂' := by
    simpa [R₁, R₂, interiorVerts_copy, hi₁, hi₂] using hmin_Q
  have hanti_D := step1_anticomplete hG hC e hR₁ hR₂ hnoR hmin_R
  by_cases ha_eq : R₁.penultimate = R₂.penultimate
  · exact case_same_penultimate hG hnoP2 hC e hR₁ hR₂ hanti_D ha_eq
  · obtain ⟨hloc₁, hloc₂, _, _, hlen₁, hlen₂, hR₁_ind, hR₂_ind, hR₁_intC, hR₂_intC⟩ :=
      unpack_oriented_localJumps hG hC e hR₁ hR₂
    have ha₁_not₂ : R₁.penultimate ∉ interiorVerts R₂ := fun ha₁₂ ↦
      ha_eq (eq_penultimate_of_adj_end_of_isInducedPath hR₂_ind ha₁₂
        (R₁.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))))
    have ha₂_not₁ : R₂.penultimate ∉ interiorVerts R₁ := fun ha₂₁ ↦
      ha_eq (eq_penultimate_of_adj_end_of_isInducedPath hR₁_ind ha₂₁
        (R₂.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega)))).symm
    let D₁b := (interiorVerts R₁ \ {R₁.penultimate, R₁.snd}) ∪ {R₁.snd}
    let D₂b := (interiorVerts R₂ \ {R₂.penultimate, R₂.snd}) ∪ {R₂.snd}
    have hsplit₁ : ∀ x ∈ interiorVerts R₁, x = R₁.penultimate ∨ x ∈ D₁b := fun x hx ↦
      (em (x = R₁.penultimate)).elim Or.inl fun hne ↦
        (em (x = R₁.snd)).elim (fun hs ↦ Or.inr (Or.inr hs))
          (fun hs ↦ Or.inr (Or.inl ⟨hx, by simp [hne, hs]⟩))
    have hsplit₂ : ∀ x ∈ interiorVerts R₂, x = R₂.penultimate ∨ x ∈ D₂b := fun x hx ↦
      (em (x = R₂.penultimate)).elim Or.inl fun hne ↦
        (em (x = R₂.snd)).elim (fun hs ↦ Or.inr (Or.inr hs))
          (fun hs ↦ Or.inr (Or.inl ⟨hx, by simp [hne, hs]⟩))
    have hdisj : Disjoint (interiorVerts R₁) (interiorVerts R₂) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases hsplit₁ x hx1 with rfl | hxD₁
      · exact ha₁_not₂ hx2
      · rcases hsplit₂ x hx2 with rfl | hxD₂
        · exact ha₂_not₁ hx1
        · exact Set.disjoint_left.mp (isAnticomplete_iff.mp hanti_D).1 hxD₁ hxD₂
    have hnot_anti : ¬ IsAnticomplete G (interiorVerts R₁) (interiorVerts R₂) := by
      intro hanti_R
      have hc₀_not : (e 0).1 ∉ R₂.support := by
        intro hmem
        by_cases h1 : (e 0).1 = (e 1).1
        · exact fiveHole_val_ne e (by decide) h1
        · by_cases h3 : (e 0).1 = (e 3).1
          · exact fiveHole_val_ne e (by decide) h3
          · exact hR₂_intC (mem_interiorVerts_of_mem_support_ne
              (isInducedPath_iff.mp hR₂_ind).1 hmem h1 h3) (e 0).2
      have hc₀_adj : ∀ x ∈ R₂.support, G.Adj (e 0).1 x → x = (e 1).1 := by
        intro x hx h0x
        by_cases h1 : x = (e 1).1
        · exact h1
        · by_cases h3 : x = (e 3).1
          · exfalso; subst h3
            exact (by decide : ¬ (cycleGraph 5).Adj 0 3) ((fiveHole_adj_iff e 0 3).mp h0x)
          · exfalso
            have hx2 := mem_interiorVerts_of_mem_support_ne
              (isInducedPath_iff.mp hR₂_ind).1 hx h1 h3
            refine (isLocalJumpAcross_iff.mp hloc₂).2 ⟨(e 0).2, ?_⟩ hx2 h0x
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨fiveHole_val_ne e (by decide), fiveHole_val_ne e (by decide),
              fiveHole_val_ne e (by decide)⟩
      let W : G.Walk (e 0).1 (e 3).1 :=
        Walk.cons ((fiveHole_adj_iff e 0 1).mpr (by decide)) R₂
      have hW_ind : IsInducedPath W := isInducedPath_cons_iff.mpr ⟨hR₂_ind, hc₀_not, hc₀_adj⟩
      have hW_int : interiorVerts W = insert (e 1).1 (interiorVerts R₂) :=
        (interiorVerts_eq_insert_of_cons (isInducedPath_iff.mp hW_ind).1 (by omega)).1
      have hanti_RW : IsAnticomplete G (interiorVerts R₁) (interiorVerts W) := by
        rw [hW_int, isAnticomplete_iff]
        refine ⟨Set.disjoint_left.mpr fun x hx1 hxW ↦ ?_, fun x hx1 y hyW hxy ↦ ?_⟩
        · rcases hxW with rfl | hx2
          · exact hR₁_intC hx1 (e 1).2
          · exact Set.disjoint_left.mp hdisj hx1 hx2
        · rcases hyW with rfl | hy2
          · refine (isLocalJumpAcross_iff.mp hloc₁).2 ⟨(e 1).2, ?_⟩ hx1 hxy.symm
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨fiveHole_val_ne e (by decide), fiveHole_val_ne e (by decide),
              fiveHole_val_ne e (by decide)⟩
          · exact (isAnticomplete_iff.mp hanti_R).2 hx1 hy2 hxy
      have hodd_sum : Odd (R₁.length + W.length) := by
        obtain ⟨k₁, hk₁⟩ := hR₁.odd_length hG hC
        obtain ⟨k₂, hk₂⟩ := hR₂.odd_length hG hC
        refine ⟨k₁ + k₂ + 1, ?_⟩
        simp only [W, Walk.length_cons]
        omega
      have h5 := hG.length_add_eq_five_of_odd hR₁_ind hW_ind (by omega)
        (by simp [W]; omega) hodd_sum hanti_RW
      simp only [W, Walk.length_cons] at h5
      omega
    rw [isAnticomplete_iff] at hnot_anti
    push Not at hnot_anti
    rcases hnot_anti hdisj with ⟨x, hx1, y, hy2, hxy⟩
    have hnot_a₁₂ : ¬ G.Adj R₁.penultimate R₂.penultimate := hG.not_adj_of_commonNeighbor
      (R₁.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega)))
      (R₂.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))).symm
    rcases hsplit₁ x hx1 with rfl | hxD₁
    · rcases hsplit₂ y hy2 with rfl | hyD₂
      · exact absurd hxy hnot_a₁₂
      · exact adj_penultimate_left_contradiction hG hC e hR₁ hR₂ hnoR hmin_R ha_eq hyD₂ hxy
    · rcases hsplit₂ y hy2 with rfl | hyD₂
      · let e' := cycleFlip.trans e
        have hnoQ' : ¬ ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C (e' 3).1 Q ∧
            interiorVerts Q ⊆ interiorVerts R₂ ∪ interiorVerts R₁ := by
          rw [Set.union_comm]; exact hnoR
        have hmin' : ∀ ⦃s₁' t₁' s₂' t₂' c' : V⦄ (P₁' : G.Walk s₁' t₁') (P₂' : G.Walk s₂' t₂'),
            IsLocalJump G C P₁' → IsLocalJump G C P₂' →
            ({s₁', t₁'} : Set V) ∩ {s₂', t₂'} = {c'} →
            (interiorVerts P₁' ∪ interiorVerts P₂').ncard <
              (interiorVerts R₂ ∪ interiorVerts R₁).ncard →
            ∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C c' Q ∧
              interiorVerts Q ⊆ interiorVerts P₁' ∪ interiorVerts P₂' := by
          rw [Set.union_comm]; exact hmin_R
        exact adj_penultimate_left_contradiction hG hC e' (P₁ := R₂) (P₂ := R₁)
          hR₂ hR₁ hnoQ' hmin' (Ne.symm ha_eq) hxD₁ hxy.symm
      · exact (isAnticomplete_iff.mp hanti_D).2 hxD₁ hyD₂ hxy

/-- In a $\mathcal{P}^2$-free pentagraph, if two local jumps `P₁, P₂` over a $5$-hole `C` share
exactly one common end `c`, then there exists a short jump across `c` over `C` whose interior is
contained in `interiorVerts P₁ ∪ interiorVerts P₂`, and consequently neither `P₁` nor `P₂` is a
short jump. -/
theorem IsPentagraph.exists_shortJumpAcross_of_localJumps {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsPentagraph G) (hnoP2 : IsEmpty (petersenTwo ↪g G))
    {C : Set V} (hC : IsFiveHole G C) {s₁ t₁ s₂ t₂ c : V}
    {P₁ : G.Walk s₁ t₁} {P₂ : G.Walk s₂ t₂}
    (hP₁ : IsLocalJump G C P₁) (hP₂ : IsLocalJump G C P₂)
    (hinter : ({s₁, t₁} : Set V) ∩ {s₂, t₂} = {c}) :
    (∃ s' t' : V, ∃ Q : G.Walk s' t', IsShortJumpAcross G C c Q ∧
      interiorVerts Q ⊆ interiorVerts P₁ ∪ interiorVerts P₂) ∧
      ¬ IsShortJump G C P₁ ∧ ¬ IsShortJump G C P₂ := by
  obtain ⟨s', t', Q, hQ, hQsub⟩ :=
    exists_shortJumpAcross_aux hG hnoP2 hC hP₁ hP₂ hinter
  exact ⟨⟨s', t', Q, hQ, hQsub⟩,
    not_isShortJump_of_shortJumpAcross hG hC hP₁ hP₂ hinter hQ hQsub⟩

end LocalJumpsProof

end Papers.arxiv_2201_11505
