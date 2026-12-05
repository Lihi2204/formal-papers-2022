module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Osajda, Piotr Przytycki, "Coxeter
   groups are biautomatic", arXiv:2206.07804, https://arxiv.org/abs/2206.07804. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07804.BoundedProjection
public import Papers.arxiv_2206_07804.VoraciousLanguage
public import PaperLib.GroupTheory.GeometricGroupTheory.Biautomatic

import PaperLib.GroupTheory.Coxeter.ParallelWall

/-!
# Regularity of the Voracious Language

This module formalizes Section 6 (Definition 6.2 and Proposition 6.1) of Damian Osajda and Piotr
Przytycki, *"Coxeter groups are biautomatic"* (`arXiv:2206.07804`):

* `voraciousWordFSA` (Definition 6.2): the word-labeled finite state automaton $\Gamma$ over the
  Coxeter generating index type $B$ with state space $\mathcal{P}(\mathcal{U}) \simeq
  \mathrm{Finset}(\mathrm{extremalWalls})$, initial state $\emptyset$, all states accepting, and
  transitions $a \to w^{-1}\mathcal{W}(w)$ labeled by reduced words representing $w \in W$
  satisfying conditions (a), (b), and (c).
* `finite_voraciousWordFSA_edgeLabel`: finiteness of each edge-label set of `voraciousWordFSA`
  when `[Finite B]`, via the uniform projection bound from Proposition 4.1.
* `accepts_voraciousWordFSA` and `isRegular_voraciousLanguage` (Proposition 6.1): equality of the
  accepted language of `voraciousWordFSA` with $\mathcal{V}$ and regularity of $\mathcal{V}$.

## Source correspondence

* Section 6 (`sec:regularity`), Definition 6.2: `voraciousWordFSA`,
  `finite_voraciousWordFSA_edgeLabel`.
* Section 6 (`sec:regularity`), Proposition 6.1:
  `accepts_voraciousWordFSA`, `isRegular_voraciousLanguage`.
-/

public section

namespace Papers.arxiv_2206_07804

section Regularity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Definition 6.2**: the word-labeled finite state automaton $\Gamma$ over
$B$ with state space $\mathcal{P}(\mathcal{U}) \simeq \mathrm{Finset}(\mathrm{extremalWalls})$,
start state $\emptyset$, all states accepting, and transitions $a \to w^{-1}\mathcal{W}(w)$ labeled
by all reduced words representing elements $w \in W$ satisfying conditions (a), (b), and (c). -/
def voraciousWordFSA : Language.WordFSA B (Finset cs.extremalWalls) where
  edgeLabel a b :=
    {v : List B | ∃ w : W,
      (∀ r ∈ a, ¬ cs.WallSeparatesVertices r.1 1 w) ∧
      (∀ r ∈ a, ∃ q : W, cs.WallSeparatesFromWall q w r.1) ∧
      voraciousProjection cs w = 1 ∧
      Subtype.val '' (b : Set cs.extremalWalls) = (fun r ↦ w⁻¹ * r * w) '' cs.minimalWalls w ∧
      cs.IsReduced v ∧
      cs.wordProd v = w}
  start := ∅
  accept := Set.univ

/-- Definitional unfolding of `voraciousWordFSA`. -/
theorem voraciousWordFSA_def :
    voraciousWordFSA cs =
      { edgeLabel := fun a b ↦
          {v : List B | ∃ w : W,
            (∀ r ∈ a, ¬ cs.WallSeparatesVertices r.1 1 w) ∧
            (∀ r ∈ a, ∃ q : W, cs.WallSeparatesFromWall q w r.1) ∧
            voraciousProjection cs w = 1 ∧
            Subtype.val '' (b : Set cs.extremalWalls) =
              (fun r ↦ w⁻¹ * r * w) '' cs.minimalWalls w ∧
            cs.IsReduced v ∧
            cs.wordProd v = w}
        start := ∅
        accept := Set.univ } := (rfl)

/-- The initial state of `voraciousWordFSA cs` is `∅`. -/
@[simp]
theorem voraciousWordFSA_start : (voraciousWordFSA cs).start = ∅ := by
  rw [voraciousWordFSA_def]

/-- Every state of `voraciousWordFSA cs` is accepting. -/
@[simp]
theorem voraciousWordFSA_accept : (voraciousWordFSA cs).accept = Set.univ := by
  rw [voraciousWordFSA_def]

/-- Membership characterization for edge labels in `voraciousWordFSA cs`. -/
@[simp]
theorem mem_voraciousWordFSA_edgeLabel {a b : Finset cs.extremalWalls} {v : List B} :
    v ∈ (voraciousWordFSA cs).edgeLabel a b ↔
      ∃ w : W,
        (∀ r ∈ a, ¬ cs.WallSeparatesVertices r.1 1 w) ∧
        (∀ r ∈ a, ∃ q : W, cs.WallSeparatesFromWall q w r.1) ∧
        voraciousProjection cs w = 1 ∧
        Subtype.val '' (b : Set cs.extremalWalls) =
          (fun r ↦ w⁻¹ * r * w) '' cs.minimalWalls w ∧
        cs.IsReduced v ∧
        cs.wordProd v = w := Iff.rfl

/-- Each edge-label set of `voraciousWordFSA cs` is finite when `B` is finite. -/
theorem finite_voraciousWordFSA_edgeLabel [Finite B] (a b : Finset cs.extremalWalls) :
    ((voraciousWordFSA cs).edgeLabel a b).Finite := by
  let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨C, hC⟩ := exists_bound_length_voraciousProjection_inv_mul cs
  have hsub : (voraciousWordFSA cs).edgeLabel a b ⊆
      ⋃ k ∈ Finset.range (C + 1),
        (Monoid.finsetWordsOfLength (Finset.univ : Finset B) k : Set (List B)) := by
    intro v hv
    obtain ⟨w, _, _, hproj, _, hred, hprod⟩ := hv
    have hlen : v.length ≤ C := by
      have h := hC w
      rw [hproj, inv_one, one_mul, ← hprod, hred.eq] at h
      exact h
    rw [Set.mem_iUnion₂]
    refine ⟨v.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen), ?_⟩
    simp [Monoid.mem_finsetWordsOfLength]
  exact ((Finset.range (C + 1)).finite_toSet.biUnion fun k _ ↦
    (Monoid.finsetWordsOfLength (Finset.univ : Finset B) k).finite_toSet).subset hsub

private lemma minimalWalls_one : cs.minimalWalls 1 = ∅ := by
  ext r
  simp [cs.minimalWalls_def]

private lemma minimalWalls_eq_image_of_voraciousProjection {g p w : W}
    (hp : p = voraciousProjection cs g) (hw : w = p⁻¹ * g) :
    cs.minimalWalls g = (fun r ↦ p * r * p⁻¹) '' cs.minimalWalls w := by
  ext t
  simp only [cs.mem_minimalWalls, Set.mem_image]
  constructor
  · rintro ⟨ht_g, hno_g⟩
    have ht_np : ¬ cs.WallSeparatesVertices t 1 p :=
      hp ▸ (voraciousProjection_mem cs g).2 t ⟨ht_g, hno_g⟩
    have ht_pg : cs.WallSeparatesVertices t p g := by
      simp only [cs.wallSeparatesVertices_iff, ht_g.1, true_and] at ht_g ht_np ⊢
      tauto
    have hr_w : cs.WallSeparatesVertices (p⁻¹ * t * p) 1 w := by
      rw [hw, ← cs.wallSeparatesVertices_mul_left_iff p]
      simpa [mul_assoc] using ht_pg
    refine ⟨p⁻¹ * t * p, ⟨hr_w, fun ⟨q, hq⟩ ↦ hno_g ⟨p * q * p⁻¹, ?_⟩⟩, by group⟩
    have hq' := (cs.wallSeparatesFromWall_mul_left_iff p q w (p⁻¹ * t * p)).mpr hq
    simpa [hw, mul_assoc] using hq'
  · rintro ⟨r, ⟨hr_w, hno_w⟩, rfl⟩
    have hp_le : cs.RightWeakLE p g := hp ▸ voraciousProjection_rightWeakLE cs g
    have ht_pg : cs.WallSeparatesVertices (p * r * p⁻¹) p g := by
      have h1 := (cs.wallSeparatesVertices_mul_left_iff p r 1 w).mpr hr_w
      simpa [hw, mul_assoc] using h1
    have ht_np : ¬ cs.WallSeparatesVertices (p * r * p⁻¹) 1 p := by
      rw [cs.wallSeparatesVertices_one_iff]
      intro hmem
      have hmem_g := (cs.rightWeakLE_iff_leftInversions_subset.mp hp_le) hmem
      exact (cs.wallSeparatesVertices_iff.mp ht_pg).2.mp hmem hmem_g
    have ht_g : cs.WallSeparatesVertices (p * r * p⁻¹) 1 g := by
      simp only [cs.wallSeparatesVertices_iff, ht_pg.1, true_and] at ht_pg ht_np ⊢
      tauto
    refine ⟨ht_g, fun ⟨q, hq⟩ ↦ hno_w ⟨p⁻¹ * q * p, ?_⟩⟩
    have hq' := (cs.wallSeparatesFromWall_mul_left_iff p⁻¹ q g (p * r * p⁻¹)).mpr hq
    simpa [hw, mul_assoc] using hq'

private lemma voraciousProjection_inv_mul_eq_one (g : W) :
    voraciousProjection cs ((voraciousProjection cs g)⁻¹ * g) = 1 := by
  set p := voraciousProjection cs g
  set w := p⁻¹ * g
  suffices h : ∀ x ∈ voraciousCandidates cs w, x = 1 from h _ (voraciousProjection_mem cs w)
  intro x hx
  have hlen_p : cs.length p + cs.length w = cs.length g :=
    cs.rightWeakLE_iff.mp (voraciousProjection_rightWeakLE cs g)
  have hlen_x : cs.length x + cs.length (x⁻¹ * w) = cs.length w :=
    cs.rightWeakLE_iff.mp hx.1
  have hpx_le : cs.RightWeakLE (p * x) g := by
    rw [cs.rightWeakLE_iff]
    have htri1 := cs.length_mul_le p x
    have htri2 : cs.length g ≤ cs.length (p * x) + cs.length (x⁻¹ * w) := by
      simpa [w, mul_assoc] using cs.length_mul_le (p * x) ((p * x)⁻¹ * g)
    have hinv : (p * x)⁻¹ * g = x⁻¹ * w := by simp [w, mul_assoc]
    rw [hinv]
    omega
  have hpx_cand : p * x ∈ voraciousCandidates cs g := by
    refine ⟨hpx_le, ?_⟩
    · intro t ht
      rw [minimalWalls_eq_image_of_voraciousProjection cs rfl rfl] at ht
      obtain ⟨r, hr, rfl⟩ := ht
      have hr' : p * r * p⁻¹ ∈ cs.minimalWalls g := by
        rw [minimalWalls_eq_image_of_voraciousProjection cs rfl rfl]
        exact ⟨r, hr, rfl⟩
      have h1 : ¬ cs.WallSeparatesVertices (p * r * p⁻¹) 1 p :=
        (voraciousProjection_mem cs g).2 _ hr'
      have h2 : ¬ cs.WallSeparatesVertices (p * r * p⁻¹) p (p * x) := by
        have h2' : ¬ cs.WallSeparatesVertices (p * r * p⁻¹) (p * 1) (p * x) :=
          (cs.wallSeparatesVertices_mul_left_iff p r 1 x).not.mpr (hx.2 r hr)
        simpa only [mul_one] using h2'
      simp only [cs.wallSeparatesVertices_iff] at h1 h2 ⊢
      tauto
  have hle_p : cs.RightWeakLE (p * x) p := rightWeakLE_voraciousProjection_of_mem cs hpx_cand
  have hlen_le := hle_p.length_le
  have hlen_px_eq := cs.rightWeakLE_iff.mp hpx_le
  have hinv_px : (p * x)⁻¹ * g = x⁻¹ * w := by simp [w, mul_assoc]
  rw [hinv_px] at hlen_px_eq
  exact cs.length_eq_zero_iff.mp (by omega)

private lemma wallSeparatesFromWall_trans {q₁ q₂ q₃ g : W}
    (h12 : cs.WallSeparatesFromWall q₁ g q₂) (h23 : cs.WallSeparatesFromWall q₂ g q₃) :
    cs.WallSeparatesFromWall q₁ g q₃ := by
  refine ⟨h12.1, h23.2.1, fun e he z hz ↦ ?_⟩
  by_contra hnot
  obtain ⟨π⟩ := (cs.reachable_deleteEdges_wallEdges_iff h12.1).mpr hnot
  have hsep23 : cs.WallSeparatesVertices q₂ g z := h23.2.2 e he z hz
  suffices h : ∀ {u v : W},
      (cs.cayleyGraph.deleteEdges (cs.wallEdges q₁)).Walk u v →
      (cs.WallSeparatesVertices q₂ u v) →
      ∃ e' ∈ cs.wallEdges q₂, ∃ y ∈ e',
        (cs.cayleyGraph.deleteEdges (cs.wallEdges q₁)).Reachable u y by
    obtain ⟨e', he', y, hy, hreach⟩ := h π hsep23
    have hnot_y := (cs.reachable_deleteEdges_wallEdges_iff h12.1).mp hreach
    exact hnot_y (h12.2.2 e' he' y hy)
  intro u v π₀
  induction π₀ with
  | nil =>
    intro hsep
    simp at hsep
  | @cons a b c hadj π' ih =>
    intro hsep
    rw [SimpleGraph.deleteEdges_adj] at hadj
    by_cases hmem : s(a, b) ∈ cs.wallEdges q₂
    · exact ⟨s(a, b), hmem, a, Sym2.mem_mk_left a b, SimpleGraph.Reachable.refl a⟩
    · have hnot_ab : ¬ cs.WallSeparatesVertices q₂ a b :=
        (cs.wallSeparatesVertices_of_adj_iff hadj.1).not.mpr hmem
      have hsep_bc : cs.WallSeparatesVertices q₂ b c := by
        simp only [cs.wallSeparatesVertices_iff, h12.2.1, true_and] at hsep hnot_ab ⊢
        tauto
      obtain ⟨e', he', y, hy, hreach⟩ := ih hsep_bc
      exact ⟨e', he', y, hy,
        (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr hadj)).trans hreach⟩

private lemma exists_wallEdge_rightWeakLE_of_mem_leftInversions' {r g : W}
    (hr : r ∈ cs.leftInversions g) :
    ∃ u₀ v₀ : W, s(u₀, v₀) ∈ cs.wallEdges r ∧ cs.RightWeakLE u₀ g := by
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced g
  have hr_seq : r ∈ cs.leftInvSeq ω := by
    rw [hprod, cs.leftInversions_eq_setOf_mem_leftInvSeq hω] at hr
    exact hr
  obtain ⟨j, hj_len, rfl⟩ := List.mem_iff_getElem.mp hr_seq
  have hj : j < ω.length := by rwa [cs.length_leftInvSeq] at hj_len
  let u₀ := cs.wordProd (ω.take j)
  let s₀ := ω[j]
  refine ⟨u₀, u₀ * cs.simple s₀, ?_, ?_⟩
  · rw [cs.pair_mem_wallEdges_iff]
    refine ⟨cs.isReflection_of_mem_leftInvSeq ω (List.getElem_mem hj_len), s₀, rfl, ?_⟩
    exact cs.getElem_leftInvSeq ω j hj
  · rw [cs.rightWeakLE_iff]
    have hsplit : u₀ * cs.wordProd (ω.drop j) = g := by
      rw [hprod, ← cs.wordProd_append, List.take_append_drop]
    have hinv : u₀⁻¹ * g = cs.wordProd (ω.drop j) := by
      rw [← hsplit, inv_mul_cancel_left]
    rw [hinv, (hω.take j).eq, (hω.drop j).eq, hprod, hω.eq, List.length_take, List.length_drop]
    omega

private lemma mem_leftInversions_of_wallSeparatesFromWall {p q t : W}
    (ht : t ∈ cs.leftInversions p) (hq : cs.WallSeparatesFromWall q p t) :
    q ∈ cs.leftInversions p := by
  obtain ⟨u₀, v₀, he₀, hu₀⟩ := exists_wallEdge_rightWeakLE_of_mem_leftInversions' cs ht
  have hsep₀ := (hq.2.2 s(u₀, v₀) he₀ u₀ (Sym2.mem_mk_left u₀ v₀)).2
  have hsub₀ := cs.rightWeakLE_iff_leftInversions_subset.mp hu₀
  by_contra hnp
  exact hnp (hsep₀.mpr (fun h ↦ hnp (hsub₀ h)))

private lemma exists_minimalWall_le_of_mem_leftInversions {p t : W}
    (ht : t ∈ cs.leftInversions p) :
    ∃ t₀ ∈ cs.minimalWalls p, t₀ = t ∨ cs.WallSeparatesFromWall t₀ p t := by
  classical
  let invFin : Finset W := (cs.finite_leftInversions p).toFinset
  let domSet : W → Finset W := fun r ↦ invFin.filter (fun q ↦ cs.WallSeparatesFromWall q p r)
  induction hn : (domSet t).card using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    by_cases hemp : (domSet t).Nonempty
    · obtain ⟨q, hq_mem⟩ := hemp
      have hq_parts : q ∈ invFin ∧ cs.WallSeparatesFromWall q p t := Finset.mem_filter.mp hq_mem
      have hq_inv : q ∈ cs.leftInversions p :=
        (cs.finite_leftInversions p).mem_toFinset.mp hq_parts.1
      have hsub : domSet q ⊂ domSet t := by
        refine ⟨fun r hr ↦ ?_, fun hle ↦ ?_⟩
        · have hr_parts : r ∈ invFin ∧ cs.WallSeparatesFromWall r p q := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr
            ⟨hr_parts.1, wallSeparatesFromWall_trans cs hr_parts.2 hq_parts.2⟩
        · have hq_in_q := hle hq_mem
          have hq_self : cs.WallSeparatesFromWall q p q := (Finset.mem_filter.mp hq_in_q).2
          exact cs.wallSeparatesFromWall_ne hq_self rfl
      have hlt : (domSet q).card < n := hn ▸ Finset.card_lt_card hsub
      obtain ⟨t₀, ht₀_min, ht₀_rel⟩ := ih (domSet q).card hlt hq_inv rfl
      refine ⟨t₀, ht₀_min, Or.inr ?_⟩
      rcases ht₀_rel with rfl | hsep
      · exact hq_parts.2
      · exact wallSeparatesFromWall_trans cs hsep hq_parts.2
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine ⟨t, ⟨cs.wallSeparatesVertices_one_iff.mpr ht, fun ⟨q, hq⟩ ↦ ?_⟩, Or.inl rfl⟩
      have hq_inv : q ∈ cs.leftInversions p := mem_leftInversions_of_wallSeparatesFromWall cs ht hq
      have hq_in : q ∈ domSet t :=
        Finset.mem_filter.mpr ⟨(cs.finite_leftInversions p).mem_toFinset.mpr hq_inv, hq⟩
      rw [hemp] at hq_in
      exact Finset.notMem_empty q hq_in

private lemma eq_of_acceptsFrom_nil_of_nonempty {y z : Finset cs.extremalWalls}
    (hy : y.Nonempty) (hacc : (voraciousWordFSA cs).AcceptsFrom y z []) : y = z := by
  suffices H : ∀ y z v, (voraciousWordFSA cs).AcceptsFrom y z v → v = [] → y.Nonempty → y = z from
    H y z [] hacc rfl hy
  intro y z v hacc
  induction hacc with
  | nil _ =>
    intro _ _
    rfl
  | @cons a b c w₁ w₂ hw₁ _ _ =>
    intro hnil ha
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
    obtain ⟨w₀, _, hb, _, _, _, hprod⟩ := hw₁
    have hw₀ : w₀ = 1 := by rw [← hprod, cs.wordProd_nil]
    subst hw₀
    obtain ⟨r, hr⟩ := ha
    obtain ⟨q, hq⟩ := hb r hr
    exact absurd ⟨q, hq⟩ (cs.mem_extremalWalls.mp r.2).2

private lemma acceptsFrom_snoc_nonempty {a b : Finset cs.extremalWalls} {v : List B}
    (hacc : (voraciousWordFSA cs).AcceptsFrom a b v) (hv : v ≠ []) :
    ∃ (c : Finset cs.extremalWalls) (u w : List B),
      w ≠ [] ∧ v = u ++ w ∧ (voraciousWordFSA cs).AcceptsFrom a c u ∧
      w ∈ (voraciousWordFSA cs).edgeLabel c b := by
  induction hacc with
  | nil _ => exact absurd rfl hv
  | @cons x y z u₁ u₂ hu₁ hu₂ ih =>
    by_cases hu₂_nil : u₂ = []
    · subst hu₂_nil
      rw [List.append_nil] at hv ⊢
      rcases (mem_voraciousWordFSA_edgeLabel cs).mp hu₁ with
        ⟨w₁, _, _, _, hy_img, hred₁, hprod₁⟩
      have hw₁_ne : w₁ ≠ 1 := by
        intro hw1
        have hlen := hred₁.eq
        rw [hprod₁, hw1, cs.length_one] at hlen
        exact hv (List.eq_nil_of_length_eq_zero hlen.symm)
      obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw₁_ne
      have hi_ext : cs.simple i ∈ cs.extremalWalls :=
        ⟨cs.isReflection_simple i, fun ⟨q, hq⟩ ↦ cs.not_wallSeparatesFromWall_one_simple q i hq⟩
      have hmin : w₁ * cs.simple i * w₁⁻¹ ∈ cs.minimalWalls w₁ := by
        rw [← cs.conj_inv_mem_extremalWalls_iff_mem_minimalWalls]
        refine ⟨?_, ?_⟩
        · simpa [mul_assoc] using hi_ext
        · rw [cs.mem_leftInversions]
          refine ⟨(cs.isReflection_simple i).conj w₁, ?_⟩
          have hmul : (w₁ * cs.simple i * w₁⁻¹) * w₁ = w₁ * cs.simple i := by group
          rw [hmul]
          have hlen := cs.isRightDescent_iff.mp hi
          omega
      have hy_nonempty : y.Nonempty := by
        have hmem : cs.simple i ∈ Subtype.val '' (y : Set cs.extremalWalls) := by
          rw [hy_img]
          refine ⟨w₁ * cs.simple i * w₁⁻¹, hmin, by group⟩
        obtain ⟨r, hr, _⟩ := hmem
        exact ⟨r, hr⟩
      have hyz : y = z := eq_of_acceptsFrom_nil_of_nonempty cs hy_nonempty hu₂
      exact ⟨x, [], u₁, hv, rfl, Language.WordFSA.AcceptsFrom.nil x, hyz ▸ hu₁⟩
    · obtain ⟨c, u', w, hw_ne, rfl, hacc_u', hw_edge⟩ := ih hu₂_nil
      refine ⟨c, u₁ ++ u', w, hw_ne, by simp [List.append_assoc],
        Language.WordFSA.AcceptsFrom.cons hu₁ hacc_u', hw_edge⟩

private lemma acceptsFrom_nil_empty_iff :
    (voraciousWordFSA cs).AcceptsFrom ∅ ∅ [] :=
  Language.WordFSA.AcceptsFrom.nil ∅

private lemma minimalWalls_subset_leftInversions (g : W) :
    cs.minimalWalls g ⊆ cs.leftInversions g :=
  fun _ hr ↦ cs.wallSeparatesVertices_one_iff.mp hr.1

private lemma finite_minimalWalls' (g : W) : (cs.minimalWalls g).Finite :=
  (cs.finite_leftInversions g).subset (minimalWalls_subset_leftInversions cs g)

private lemma exists_finset_extremalWalls_image_eq (g : W) :
    ∃ b : Finset cs.extremalWalls,
      Subtype.val '' (b : Set cs.extremalWalls) =
        (fun r ↦ g⁻¹ * r * g) '' cs.minimalWalls g := by
  have hfin : ((fun r ↦ g⁻¹ * r * g) '' cs.minimalWalls g).Finite :=
    (finite_minimalWalls' cs g).image _
  have hpre : (Subtype.val ⁻¹' ((fun r ↦ g⁻¹ * r * g) '' cs.minimalWalls g) :
      Set cs.extremalWalls).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  refine ⟨hpre.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  ext x
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨_, hx, rfl⟩
    exact hx
  · rintro ⟨r, hr, rfl⟩
    have hext : g⁻¹ * r * g ∈ cs.extremalWalls :=
      ((cs.conj_inv_mem_extremalWalls_iff_mem_minimalWalls g r).mpr hr).1
    exact ⟨⟨g⁻¹ * r * g, hext⟩, ⟨r, hr, rfl⟩, rfl⟩

private lemma mem_state_of_mem_minimalWalls {c : Finset cs.extremalWalls} {p t : W}
    (hc : Subtype.val '' (c : Set cs.extremalWalls) =
      (fun r ↦ p⁻¹ * r * p) '' cs.minimalWalls p)
    (ht : t ∈ cs.minimalWalls p) :
    ∃ x ∈ c, x.1 = p⁻¹ * t * p := by
  have hmem : p⁻¹ * t * p ∈ Subtype.val '' (c : Set cs.extremalWalls) := hc ▸ ⟨t, ht, rfl⟩
  exact hmem

private lemma edgeLabel_of_voraciousProjection {a b : Finset cs.extremalWalls}
    {v_w : List B} {g p w : W}
    (hp : p = voraciousProjection cs g) (hw : w = p⁻¹ * g)
    (ha : Subtype.val '' (a : Set cs.extremalWalls) =
      (fun r ↦ p⁻¹ * r * p) '' cs.minimalWalls p)
    (hb : Subtype.val '' (b : Set cs.extremalWalls) =
      (fun r ↦ g⁻¹ * r * g) '' cs.minimalWalls g)
    (hred : cs.IsReduced v_w) (hprod : cs.wordProd v_w = w) :
    v_w ∈ (voraciousWordFSA cs).edgeLabel a b := by
  rw [mem_voraciousWordFSA_edgeLabel]
  refine ⟨w, ?_, ?_, ?_, ?_, hred, hprod⟩
  · intro r hr
    have hr_img : r.1 ∈ (fun t ↦ p⁻¹ * t * p) '' cs.minimalWalls p := ha ▸ ⟨r, hr, rfl⟩
    obtain ⟨t, ht_min, ht_eq⟩ := hr_img
    rw [← ht_eq]
    intro hsep_w
    have hsep_pg : cs.WallSeparatesVertices t p g := by
      have h1 := (cs.wallSeparatesVertices_mul_left_iff p (p⁻¹ * t * p) 1 w).mpr hsep_w
      have hconj : p * (p⁻¹ * t * p) * p⁻¹ = t := by group
      have hw_mul : p * w = g := by rw [hw, mul_inv_cancel_left]
      rwa [hconj, mul_one, hw_mul] at h1
    have ht_1p : cs.WallSeparatesVertices t 1 p := ht_min.1
    have hp_le : cs.RightWeakLE p g := hp ▸ voraciousProjection_rightWeakLE cs g
    have ht_1g : cs.WallSeparatesVertices t 1 g :=
      cs.wallSeparatesVertices_one_iff.mpr
        ((cs.rightWeakLE_iff_leftInversions_subset.mp hp_le)
          (cs.wallSeparatesVertices_one_iff.mp ht_1p))
    simp only [cs.wallSeparatesVertices_iff, ht_1p.1, true_and] at ht_1p ht_1g hsep_pg
    tauto
  · intro r hr
    have hr_img : r.1 ∈ (fun t ↦ p⁻¹ * t * p) '' cs.minimalWalls p := ha ▸ ⟨r, hr, rfl⟩
    obtain ⟨t, ht_min, ht_eq⟩ := hr_img
    have hp_le : cs.RightWeakLE p g := hp ▸ voraciousProjection_rightWeakLE cs g
    have ht_inv_g : t ∈ cs.leftInversions g :=
      (cs.rightWeakLE_iff_leftInversions_subset.mp hp_le)
        (cs.wallSeparatesVertices_one_iff.mp ht_min.1)
    obtain ⟨t₀, ht₀_min, ht₀_rel⟩ := exists_minimalWall_le_of_mem_leftInversions cs ht_inv_g
    have hne : t₀ ≠ t := by
      rintro rfl
      have hnot_sep : ¬ cs.WallSeparatesVertices t₀ 1 p :=
        hp ▸ (voraciousProjection_mem cs g).2 t₀ ht₀_min
      exact hnot_sep ht_min.1
    have hsep_wall : cs.WallSeparatesFromWall t₀ g t := ht₀_rel.resolve_left hne
    refine ⟨p⁻¹ * t₀ * p, ?_⟩
    rw [← ht_eq]
    have h1 := (cs.wallSeparatesFromWall_mul_left_iff p⁻¹ t₀ g t).mpr hsep_wall
    simpa [← hw, inv_inv] using h1
  · rw [hw, hp]
    exact voraciousProjection_inv_mul_eq_one cs g
  · rw [hb, minimalWalls_eq_image_of_voraciousProjection cs hp hw]
    ext x
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r, hr, ?_⟩
      rw [hw]
      group
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r, hr, ?_⟩
      rw [hw]
      group

private lemma rightWeakLE_mul_of_edge_cond {c : Finset cs.extremalWalls} {p w : W}
    (hc : Subtype.val '' (c : Set cs.extremalWalls) =
      (fun r ↦ p⁻¹ * r * p) '' cs.minimalWalls p)
    (ha : ∀ r ∈ c, ¬ cs.WallSeparatesVertices r.1 1 w) :
    cs.RightWeakLE p (p * w) := by
  rw [cs.rightWeakLE_iff_no_wall_separates_both]
  rintro ⟨r, hr_p1, hr_pw⟩
  have hr_inv : r ∈ cs.leftInversions p :=
    cs.wallSeparatesVertices_one_iff.mp (cs.wallSeparatesVertices_comm.mp hr_p1)
  obtain ⟨t₀, ht₀_min, ht₀_rel⟩ := exists_minimalWall_le_of_mem_leftInversions cs hr_inv
  obtain ⟨x, hx_mem, hx_val⟩ := mem_state_of_mem_minimalWalls cs hc ht₀_min
  have hnot_sep_w : ¬ cs.WallSeparatesVertices (p⁻¹ * t₀ * p) 1 w := hx_val ▸ ha x hx_mem
  have hnot_sep_pw : ¬ cs.WallSeparatesVertices t₀ p (p * w) := by
    intro hsep
    apply hnot_sep_w
    have h1 := (cs.wallSeparatesVertices_mul_left_iff p (p⁻¹ * t₀ * p) 1 w).mp
    apply h1
    have hconj : p * (p⁻¹ * t₀ * p) * p⁻¹ = t₀ := by group
    rwa [hconj, mul_one]
  rcases ht₀_rel with rfl | hsep_wall
  · exact hnot_sep_pw hr_pw
  · obtain ⟨π⟩ := (cs.reachable_deleteEdges_wallEdges_iff hsep_wall.1).mpr hnot_sep_pw
    suffices hwalk : ∀ {u v : W},
        (cs.cayleyGraph.deleteEdges (cs.wallEdges t₀)).Walk u v →
        cs.WallSeparatesVertices r u v →
        ∃ e ∈ cs.wallEdges r, ∃ y ∈ e,
          (cs.cayleyGraph.deleteEdges (cs.wallEdges t₀)).Reachable u y by
      obtain ⟨e, he, y, hy, hreach⟩ := hwalk π hr_pw
      have hnot_y := (cs.reachable_deleteEdges_wallEdges_iff hsep_wall.1).mp hreach
      exact hnot_y (hsep_wall.2.2 e he y hy)
    intro u v π₀
    induction π₀ with
    | nil =>
      intro hsep
      simp at hsep
    | @cons x₁ y₁ z₁ hadj π' ih =>
      intro hsep
      rw [SimpleGraph.deleteEdges_adj] at hadj
      by_cases hmem : s(x₁, y₁) ∈ cs.wallEdges r
      · exact ⟨s(x₁, y₁), hmem, x₁, Sym2.mem_mk_left x₁ y₁, SimpleGraph.Reachable.refl x₁⟩
      · have hnot_xy : ¬ cs.WallSeparatesVertices r x₁ y₁ :=
          (cs.wallSeparatesVertices_of_adj_iff hadj.1).not.mpr hmem
        have hsep_yz : cs.WallSeparatesVertices r y₁ z₁ := by
          simp only [cs.wallSeparatesVertices_iff, hsep.1, true_and] at hsep hnot_xy ⊢
          tauto
        obtain ⟨e, he, y, hy, hreach⟩ := ih hsep_yz
        exact ⟨e, he, y, hy,
          (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr hadj)).trans hreach⟩

private lemma minimalWalls_mul_of_edge_cond {c : Finset cs.extremalWalls} {p w : W}
    (hc : Subtype.val '' (c : Set cs.extremalWalls) =
      (fun r ↦ p⁻¹ * r * p) '' cs.minimalWalls p)
    (ha : ∀ r ∈ c, ¬ cs.WallSeparatesVertices r.1 1 w)
    (hb : ∀ r ∈ c, ∃ q : W, cs.WallSeparatesFromWall q w r.1) :
    cs.minimalWalls (p * w) = (fun r ↦ p * r * p⁻¹) '' cs.minimalWalls w := by
  have hp_le : cs.RightWeakLE p (p * w) := rightWeakLE_mul_of_edge_cond cs hc ha
  ext t
  simp only [cs.mem_minimalWalls, Set.mem_image]
  constructor
  · rintro ⟨ht_1pw, hno_pw⟩
    have ht_np : ¬ cs.WallSeparatesVertices t 1 p := by
      intro ht_1p
      have ht_inv_p : t ∈ cs.leftInversions p := cs.wallSeparatesVertices_one_iff.mp ht_1p
      obtain ⟨t₀, ht₀_min, ht₀_rel⟩ := exists_minimalWall_le_of_mem_leftInversions cs ht_inv_p
      obtain ⟨x, hx_mem, hx_val⟩ := mem_state_of_mem_minimalWalls cs hc ht₀_min
      obtain ⟨q, hq_wall⟩ := hb x hx_mem
      rw [hx_val] at hq_wall
      have hq_conj : cs.WallSeparatesFromWall (p * q * p⁻¹) (p * w) t₀ := by
        have h1 := (cs.wallSeparatesFromWall_mul_left_iff p q w (p⁻¹ * t₀ * p)).mpr hq_wall
        have hconj : p * (p⁻¹ * t₀ * p) * p⁻¹ = t₀ := by group
        rwa [hconj] at h1
      rcases ht₀_rel with rfl | hsep_wall
      · exact hno_pw ⟨p * q * p⁻¹, hq_conj⟩
      · have ht₀_inv_p : t₀ ∈ cs.leftInversions p :=
          cs.wallSeparatesVertices_one_iff.mp ht₀_min.1
        have ht₀_inv_pw : t₀ ∈ cs.leftInversions (p * w) :=
          (cs.rightWeakLE_iff_leftInversions_subset.mp hp_le) ht₀_inv_p
        have hsep_t₀_pw_t : cs.WallSeparatesFromWall t₀ (p * w) t := by
          refine ⟨hsep_wall.1, hsep_wall.2.1, fun e he u hu ↦ ?_⟩
          have hu_p := hsep_wall.2.2 e he u hu
          simp only [cs.wallSeparatesVertices_iff, hsep_wall.1, true_and, ht₀_inv_p,
            ht₀_inv_pw] at hu_p ⊢
          exact hu_p
        exact hno_pw ⟨p * q * p⁻¹, wallSeparatesFromWall_trans cs hq_conj hsep_t₀_pw_t⟩
    have ht_ppw : cs.WallSeparatesVertices t p (p * w) := by
      simp only [cs.wallSeparatesVertices_iff, ht_1pw.1, true_and] at ht_1pw ht_np ⊢
      tauto
    have hr_1w : cs.WallSeparatesVertices (p⁻¹ * t * p) 1 w := by
      have h1 := (cs.wallSeparatesVertices_mul_left_iff p⁻¹ t p (p * w)).mpr ht_ppw
      have hmul : p⁻¹ * (p * w) = w := by group
      simpa [inv_mul_cancel, inv_inv, hmul] using h1
    refine ⟨p⁻¹ * t * p, ⟨hr_1w, fun ⟨q, hq⟩ ↦ hno_pw ⟨p * q * p⁻¹, ?_⟩⟩, by group⟩
    have h1 := (cs.wallSeparatesFromWall_mul_left_iff p q w (p⁻¹ * t * p)).mpr hq
    have hconj : p * (p⁻¹ * t * p) * p⁻¹ = t := by group
    rwa [hconj] at h1
  · rintro ⟨r, ⟨hr_1w, hno_w⟩, rfl⟩
    have ht_ppw : cs.WallSeparatesVertices (p * r * p⁻¹) p (p * w) := by
      have h1 := (cs.wallSeparatesVertices_mul_left_iff p r 1 w).mpr hr_1w
      rwa [mul_one] at h1
    have ht_np : ¬ cs.WallSeparatesVertices (p * r * p⁻¹) 1 p := by
      rw [cs.wallSeparatesVertices_one_iff]
      intro hmem
      have hmem_pw := (cs.rightWeakLE_iff_leftInversions_subset.mp hp_le) hmem
      exact (cs.wallSeparatesVertices_iff.mp ht_ppw).2.mp hmem hmem_pw
    have ht_1pw : cs.WallSeparatesVertices (p * r * p⁻¹) 1 (p * w) := by
      simp only [cs.wallSeparatesVertices_iff, ht_ppw.1, true_and] at ht_ppw ht_np ⊢
      tauto
    refine ⟨ht_1pw, fun ⟨q, hq⟩ ↦ hno_w ⟨p⁻¹ * q * p, ?_⟩⟩
    have h1 := (cs.wallSeparatesFromWall_mul_left_iff p⁻¹ q (p * w) (p * r * p⁻¹)).mpr hq
    have hmul : p⁻¹ * (p * w) = w := by group
    have hconj : p⁻¹ * (p * r * p⁻¹) * p = r := by group
    simpa [inv_inv, hmul, hconj] using h1

private lemma voraciousProjection_mul_eq_of_edge_cond {c : Finset cs.extremalWalls} {p w : W}
    (hc : Subtype.val '' (c : Set cs.extremalWalls) =
      (fun r ↦ p⁻¹ * r * p) '' cs.minimalWalls p)
    (ha : ∀ r ∈ c, ¬ cs.WallSeparatesVertices r.1 1 w)
    (hb : ∀ r ∈ c, ∃ q : W, cs.WallSeparatesFromWall q w r.1)
    (hproj_w : voraciousProjection cs w = 1) :
    voraciousProjection cs (p * w) = p := by
  have hp_le : cs.RightWeakLE p (p * w) := rightWeakLE_mul_of_edge_cond cs hc ha
  have hmin_pw : cs.minimalWalls (p * w) = (fun r ↦ p * r * p⁻¹) '' cs.minimalWalls w :=
    minimalWalls_mul_of_edge_cond cs hc ha hb
  have hp_cand : p ∈ voraciousCandidates cs (p * w) := by
    refine ⟨hp_le, fun t ht ↦ ?_⟩
    rw [hmin_pw] at ht
    obtain ⟨r, hr_w, rfl⟩ := ht
    intro ht_1p
    have hmem := cs.wallSeparatesVertices_one_iff.mp ht_1p
    have hmem_pw := (cs.rightWeakLE_iff_leftInversions_subset.mp hp_le) hmem
    have ht_ppw : cs.WallSeparatesVertices (p * r * p⁻¹) p (p * w) := by
      have h1 := (cs.wallSeparatesVertices_mul_left_iff p r 1 w).mpr hr_w.1
      rwa [mul_one] at h1
    exact (cs.wallSeparatesVertices_iff.mp ht_ppw).2.mp hmem hmem_pw
  have hle1 : cs.RightWeakLE p (voraciousProjection cs (p * w)) :=
    rightWeakLE_voraciousProjection_of_mem cs hp_cand
  set p' := voraciousProjection cs (p * w)
  have hp'_le : cs.RightWeakLE p' (p * w) := voraciousProjection_rightWeakLE cs (p * w)
  set x := p⁻¹ * p'
  have hx_cand : x ∈ voraciousCandidates cs w := by
    refine ⟨?_, ?_⟩
    · rw [cs.rightWeakLE_iff]
      have h1 := cs.rightWeakLE_iff.mp hp_le
      have h2 := cs.rightWeakLE_iff.mp hle1
      have h3 := cs.rightWeakLE_iff.mp hp'_le
      have hmul_p : p⁻¹ * (p * w) = w := by group
      have hinv_x : x⁻¹ * w = p'⁻¹ * (p * w) := by simp [x, mul_assoc]
      rw [hmul_p] at h1
      rw [hinv_x]
      change cs.length (p⁻¹ * p') + cs.length (p'⁻¹ * (p * w)) = cs.length w
      omega
    · intro r hr_w
      have ht_min : p * r * p⁻¹ ∈ cs.minimalWalls (p * w) := by
        rw [hmin_pw]
        exact ⟨r, hr_w, rfl⟩
      have ht_np' : ¬ cs.WallSeparatesVertices (p * r * p⁻¹) 1 p' :=
        (voraciousProjection_mem cs (p * w)).2 _ ht_min
      have ht_np : ¬ cs.WallSeparatesVertices (p * r * p⁻¹) 1 p := hp_cand.2 _ ht_min
      have ht_pp' : ¬ cs.WallSeparatesVertices (p * r * p⁻¹) p p' := by
        rw [cs.wallSeparatesVertices_iff]
        rintro ⟨_, hsep⟩
        rw [cs.wallSeparatesVertices_one_iff] at ht_np' ht_np
        exact ht_np (hsep.mpr ht_np')
      intro hx_sep
      apply ht_pp'
      have h1 := (cs.wallSeparatesVertices_mul_left_iff p r 1 x).mpr hx_sep
      have hmul_x : p * x = p' := by simp [x]
      rwa [mul_one, hmul_x] at h1
  have hx_le : cs.RightWeakLE x (voraciousProjection cs w) :=
    rightWeakLE_voraciousProjection_of_mem cs hx_cand
  rw [hproj_w, cs.rightWeakLE_one_iff] at hx_le
  have hp'_eq : p' = p := by
    calc p' = p * (p⁻¹ * p') := by group
      _ = p * x := rfl
      _ = p * 1 := by rw [hx_le]
      _ = p := mul_one p
  exact hp'_eq

private lemma acceptsFrom_empty_nil_eq_empty {b : Finset cs.extremalWalls} {v : List B}
    (hacc : (voraciousWordFSA cs).AcceptsFrom ∅ b v) (hv : v = []) : b = ∅ := by
  suffices H : ∀ a₀ b v, (voraciousWordFSA cs).AcceptsFrom a₀ b v → a₀ = ∅ → v = [] → b = ∅ from
    H ∅ b v hacc rfl hv
  intro a₀ b v hacc
  induction hacc with
  | nil _ =>
    intro ha₀ _
    exact ha₀
  | @cons x y z u w hu hw ih =>
    intro hx huv
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp huv
    obtain ⟨w₀, _, _, _, hy_img, _, hprod⟩ := hu
    rw [cs.wordProd_nil] at hprod
    subst hprod
    rw [minimalWalls_one, Set.image_empty, Set.image_eq_empty, Finset.coe_eq_empty] at hy_img
    exact ih hy_img rfl

private lemma acceptsFrom_empty_image_val {b : Finset cs.extremalWalls} {v : List B}
    (hacc : (voraciousWordFSA cs).AcceptsFrom ∅ b v) :
    Subtype.val '' (b : Set cs.extremalWalls) =
      (fun r ↦ (cs.wordProd v)⁻¹ * r * cs.wordProd v) '' cs.minimalWalls (cs.wordProd v) := by
  suffices H : ∀ (n : ℕ) (b : Finset cs.extremalWalls) (v : List B),
      v.length = n → (voraciousWordFSA cs).AcceptsFrom ∅ b v →
      Subtype.val '' (b : Set cs.extremalWalls) =
        (fun r ↦ (cs.wordProd v)⁻¹ * r * cs.wordProd v) '' cs.minimalWalls (cs.wordProd v) from
    H v.length b v rfl hacc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b v hlen hacc
    by_cases hv : v = []
    · have hb0 : b = ∅ := acceptsFrom_empty_nil_eq_empty cs hacc hv
      subst hv hb0
      simp [cs.wordProd_nil, minimalWalls_one]
    · obtain ⟨c, u, v_w, hv_w_ne, rfl, hacc_u, hv_w_edge⟩ :=
        acceptsFrom_snoc_nonempty cs hacc hv
      have hu_lt : u.length < n := by
        have hpos : 0 < v_w.length := List.length_pos_of_ne_nil hv_w_ne
        rw [← hlen, List.length_append]
        omega
      have hc_img := ih u.length hu_lt c u rfl hacc_u
      obtain ⟨w, ha, hb, _, hb_img, _, hprod_w⟩ := hv_w_edge
      rw [cs.wordProd_append, hprod_w, hb_img, minimalWalls_mul_of_edge_cond cs hc_img ha hb]
      ext x
      simp only [Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r, hr, by group⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r, hr, by group⟩

/-- **Proposition 6.1, language identity**: the word-labeled finite state
automaton `voraciousWordFSA cs` accepts precisely the voracious language `voraciousLanguage cs`. -/
theorem accepts_voraciousWordFSA :
    (voraciousWordFSA cs).accepts = voraciousLanguage cs := by
  suffices h : ∀ (n : ℕ) (v : List B), v.length ≤ n →
      (v ∈ voraciousLanguage cs ↔
        ∃ b : Finset cs.extremalWalls,
          (voraciousWordFSA cs).AcceptsFrom ∅ b v ∧
          Subtype.val '' (b : Set cs.extremalWalls) =
            (fun r ↦ (cs.wordProd v)⁻¹ * r * cs.wordProd v) ''
              cs.minimalWalls (cs.wordProd v)) by
    ext v
    rw [Language.WordFSA.mem_accepts_iff]
    constructor
    · rintro ⟨b, -, hacc⟩
      exact (h v.length v le_rfl).mpr ⟨b, hacc, acceptsFrom_empty_image_val cs hacc⟩
    · intro hv
      obtain ⟨b, hacc, _⟩ := (h v.length v le_rfl).mp hv
      exact ⟨b, trivial, hacc⟩
  intro n
  induction n with
  | zero =>
    intro v hlen
    have hv_nil : v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hv_nil
    simp only [nil_mem_voraciousLanguage, cs.wordProd_nil, minimalWalls_one, Set.image_empty,
      true_iff]
    exact ⟨∅, Language.WordFSA.AcceptsFrom.nil ∅, by simp⟩
  | succ n ih =>
    intro v hlen
    cases v with
    | nil =>
      simp only [nil_mem_voraciousLanguage, cs.wordProd_nil, minimalWalls_one, Set.image_empty,
        true_iff]
      exact ⟨∅, Language.WordFSA.AcceptsFrom.nil ∅, by simp⟩
    | cons a₀ as =>
      set v := a₀ :: as
      constructor
      · intro hv
        have hv_red : cs.IsReduced v := isReduced_of_mem_voraciousLanguage cs hv
        rw [cons_mem_voraciousLanguage_iff] at hv
        dsimp only at hv
        obtain ⟨hg, hk_le, htake_mem, hdrop_prod⟩ := hv
        set g := cs.wordProd v
        set p := voraciousProjection cs g
        set w := p⁻¹ * g
        set k := cs.length w
        have hk_pos : 0 < k := by
          refine Nat.pos_of_ne_zero fun hk0 ↦ ?_
          rw [cs.length_eq_zero_iff] at hk0
          exact voraciousProjection_ne_self cs hg (eq_of_inv_mul_eq_one hk0)
        set u := v.take (v.length - k)
        set v_w := v.drop (v.length - k)
        have hu_len : u.length ≤ n := by
          simp only [u, List.length_take]
          omega
        obtain ⟨a, hacc_u, ha_img⟩ := (ih u hu_len).mp htake_mem
        have hu_prod : cs.wordProd u = p := by
          have hsplit : g = cs.wordProd u * w := by
            rw [← hdrop_prod, ← cs.wordProd_append, List.take_append_drop]
          calc cs.wordProd u
              = (cs.wordProd u * w) * w⁻¹ := by group
            _ = g * (p⁻¹ * g)⁻¹ := by rw [← hsplit]
            _ = p := by group
        rw [hu_prod] at ha_img
        obtain ⟨b, hb_img⟩ := exists_finset_extremalWalls_image_eq cs g
        have hedge : v_w ∈ (voraciousWordFSA cs).edgeLabel a b :=
          edgeLabel_of_voraciousProjection cs rfl rfl ha_img hb_img
            (hv_red.drop (v.length - k)) hdrop_prod
        have hacc_v : (voraciousWordFSA cs).AcceptsFrom ∅ b v := by
          rw [← List.take_append_drop (v.length - k) v]
          exact hacc_u.snoc hedge
        exact ⟨b, hacc_v, hb_img⟩
      · rintro ⟨b, hacc_v, _⟩
        have hv_ne : v ≠ [] := List.cons_ne_nil a₀ as
        obtain ⟨c, u, v_w, hv_w_ne, hv_eq, hacc_u, hv_w_edge⟩ :=
          acceptsFrom_snoc_nonempty cs hacc_v hv_ne
        have hu_len : u.length ≤ n := by
          have h1 : v.length = u.length + v_w.length := by rw [hv_eq, List.length_append]
          have h2 : 0 < v_w.length := List.length_pos_of_ne_nil hv_w_ne
          omega
        have hc_img : Subtype.val '' (c : Set cs.extremalWalls) =
            (fun r ↦ (cs.wordProd u)⁻¹ * r * cs.wordProd u) ''
              cs.minimalWalls (cs.wordProd u) :=
          acceptsFrom_empty_image_val cs hacc_u
        have hu_mem : u ∈ voraciousLanguage cs :=
          (ih u hu_len).mpr ⟨c, hacc_u, hc_img⟩
        obtain ⟨w, ha_cond, hb_cond, hproj_w, _, hv_w_red, hv_w_prod⟩ := hv_w_edge
        set p := cs.wordProd u
        have hp_eq : voraciousProjection cs (p * w) = p :=
          voraciousProjection_mul_eq_of_edge_cond cs hc_img ha_cond hb_cond hproj_w
        have hg_eq : cs.wordProd v = p * w := by
          rw [hv_eq, cs.wordProd_append, hv_w_prod]
        have hp_le : cs.RightWeakLE p (p * w) :=
          rightWeakLE_mul_of_edge_cond cs hc_img ha_cond
        have hw_len : v_w.length = cs.length w := by
          rw [← hv_w_prod, hv_w_red.eq]
        have hw_pos : 0 < cs.length w := by
          rw [← hw_len]
          exact List.length_pos_of_ne_nil hv_w_ne
        have hg_ne : cs.wordProd v ≠ 1 := by
          intro hg1
          have hlen_g := cs.rightWeakLE_iff.mp hp_le
          have hmul_p : p⁻¹ * (p * w) = w := by group
          rw [hmul_p, ← hg_eq, hg1, cs.length_one] at hlen_g
          omega
        rw [cons_mem_voraciousLanguage_iff]
        dsimp only
        have hproj_v : voraciousProjection cs (cs.wordProd v) = p := by
          rw [hg_eq]
          exact hp_eq
        have hrem_v : (voraciousProjection cs (cs.wordProd v))⁻¹ * cs.wordProd v = w := by
          rw [hproj_v, hg_eq]
          group
        have hsub_len : v.length - cs.length
            ((voraciousProjection cs (cs.wordProd v))⁻¹ * cs.wordProd v) = u.length := by
          rw [hrem_v, ← hw_len, hv_eq, List.length_append]
          omega
        refine ⟨hg_ne, ?_, ?_, ?_⟩
        · change cs.length ((voraciousProjection cs (cs.wordProd v))⁻¹ * cs.wordProd v) ≤ v.length
          rw [hrem_v, ← hw_len, hv_eq, List.length_append]
          omega
        · change v.take (v.length - cs.length
              ((voraciousProjection cs (cs.wordProd v))⁻¹ * cs.wordProd v)) ∈
            voraciousLanguage cs
          rw [hsub_len, hv_eq, List.take_left]
          exact hu_mem
        · change cs.wordProd (v.drop (v.length - cs.length
              ((voraciousProjection cs (cs.wordProd v))⁻¹ * cs.wordProd v))) =
            (voraciousProjection cs (cs.wordProd v))⁻¹ * cs.wordProd v
          rw [hsub_len, hrem_v, hv_eq, List.drop_left]
          exact hv_w_prod

/-- **Proposition 6.1**: the voracious language $\mathcal{V}$ of any
finitely generated Coxeter group is regular. -/
theorem isRegular_voraciousLanguage [Finite B] :
    (voraciousLanguage cs).IsRegular := by
  classical
  let _ : Fintype cs.extremalWalls := cs.finite_extremalWalls.fintype
  rw [← accepts_voraciousWordFSA cs]
  exact (voraciousWordFSA cs).isRegular_accepts (finite_voraciousWordFSA_edgeLabel cs)

end Regularity

end Papers.arxiv_2206_07804
