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

import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
import PaperLib.GroupTheory.Coxeter.ParallelWall

/-!
# Fellow Traveller Properties of the Voracious Language

This module formalizes Section 5 (Lemma 5.1, Corollary 5.2, and Lemma 5.3) of Damian Osajda and
Piotr Przytycki, *"Coxeter groups are biautomatic"* (`arXiv:2206.07804`):

* `voraciousProjection_rightWeakLE_of_between` (Lemma 5.1): monotonicity of the voracious projection
  on intervals $p(g) \preceq g' \preceq g$.
* `voraciousLanguage_right_fellow_traveller` (Corollary 5.2): the right fellow traveller property
  for $\mathcal{V}$ with constant $K_1 = 2C$, where $C$ is the projection distance bound.
* `voraciousLanguage_left_fellow_traveller` (Lemma 5.3): the left fellow traveller property for
  $\mathcal{V}$ with constant $K_2 = 2C(C + 2Q_{\mathbb{R}}) + 2Q_{\mathbb{R}} =
  2C(C + 2Q_0 + 1) + (2Q_0 + 1)$, where $Q_{\mathbb{R}} = Q_0 + \tfrac{1}{2}$ is the parallel
  wall bound in $X^1$.

## Source correspondence

* Section 5 (`sec:fellow`), Lemma 5.1:
  `voraciousProjection_rightWeakLE_of_between`.
* Section 5 (`sec:fellow`), Corollary 5.2:
  `voraciousLanguage_right_fellow_traveller`.
* Section 5 (`sec:fellow`), Lemma 5.3:
  `voraciousLanguage_left_fellow_traveller`.
-/

public section

namespace Papers.arxiv_2206_07804

section FellowTraveller

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma exists_wallEdge_rightWeakLE_of_mem_leftInversions {r g : W}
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

private lemma wallSeparatesFromWall_of_rightWeakLE {g g' q r : W}
    (h2 : cs.RightWeakLE g' g) (hr : cs.WallSeparatesVertices r 1 g')
    (hq : cs.WallSeparatesFromWall q g' r) :
    cs.WallSeparatesFromWall q g r := by
  refine ⟨hq.1, hq.2.1, fun e he u hu ↦ ?_⟩
  have hsep_g' := (hq.2.2 e he u hu).2
  have hsub := cs.rightWeakLE_iff_leftInversions_subset.mp h2
  have hr_inv : r ∈ cs.leftInversions g' := cs.wallSeparatesVertices_one_iff.mp hr
  obtain ⟨u₀, v₀, he₀, hu₀⟩ := exists_wallEdge_rightWeakLE_of_mem_leftInversions cs hr_inv
  have hsep₀ := (hq.2.2 s(u₀, v₀) he₀ u₀ (Sym2.mem_mk_left u₀ v₀)).2
  have hsub₀ := cs.rightWeakLE_iff_leftInversions_subset.mp hu₀
  have hqg' : q ∈ cs.leftInversions g' := by
    by_contra hng'
    exact hng' (hsep₀.mpr (fun h ↦ hng' (hsub₀ h)))
  exact ⟨hq.1, ⟨fun _ ↦ hsep_g'.mp hqg', fun hnu ↦ hsub (hsep_g'.mpr hnu)⟩⟩

/-- **Lemma 5.1**: if $g' \preceq g$ (in particular if
$p(g) \preceq g' \preceq g$), then $p(g') \preceq p(g)$. -/
theorem voraciousProjection_rightWeakLE_of_between {g g' : W}
    (h2 : cs.RightWeakLE g' g) :
    cs.RightWeakLE (voraciousProjection cs g') (voraciousProjection cs g) := by
  refine rightWeakLE_voraciousProjection_of_mem cs ⟨?_, ?_⟩
  · exact (voraciousProjection_rightWeakLE cs g').trans h2
  · intro r hr hsep
    have hsep_g' : cs.WallSeparatesVertices r 1 g' := by
      rw [cs.wallSeparatesVertices_one_iff] at hsep ⊢
      exact (cs.rightWeakLE_iff_leftInversions_subset.mp
        (voraciousProjection_rightWeakLE cs g')) hsep
    have hr_g' : r ∈ cs.minimalWalls g' :=
      ⟨hsep_g', fun ⟨q, hq⟩ ↦ hr.2 ⟨q, wallSeparatesFromWall_of_rightWeakLE cs h2 hsep_g' hq⟩⟩
    exact (voraciousProjection_mem cs g').2 r hr_g' hsep

private lemma dist_le_of_rightWeakLE_interval {x y a b : W}
    (hxa : cs.RightWeakLE x a) (hay : cs.RightWeakLE a y)
    (hxb : cs.RightWeakLE x b) (hby : cs.RightWeakLE b y) :
    cs.cayleyGraph.dist a b ≤ cs.length (x⁻¹ * y) := by
  rw [← cs.ncard_wallSeparatesVertices_eq_dist]
  have hxy : cs.RightWeakLE x y := hxa.trans hay
  have hsub : {r : W | cs.WallSeparatesVertices r a b} ⊆
      cs.leftInversions y \ cs.leftInversions x := by
    intro r hr
    rw [Set.mem_ofPred_eq, cs.wallSeparatesVertices_iff] at hr
    have hxa_sub := cs.rightWeakLE_iff_leftInversions_subset.mp hxa
    have hay_sub := cs.rightWeakLE_iff_leftInversions_subset.mp hay
    have hxb_sub := cs.rightWeakLE_iff_leftInversions_subset.mp hxb
    have hby_sub := cs.rightWeakLE_iff_leftInversions_subset.mp hby
    rw [Set.mem_sdiff]
    by_cases hra : r ∈ cs.leftInversions a
    · exact ⟨hay_sub hra, fun hrx ↦ (hr.2.mp hra) (hxb_sub hrx)⟩
    · have hrb : r ∈ cs.leftInversions b := by
        by_contra hnrb
        exact hra (hr.2.mpr hnrb)
      exact ⟨hby_sub hrb, fun hrx ↦ hra (hxa_sub hrx)⟩
  have hfin : (cs.leftInversions y \ cs.leftInversions x).Finite :=
    (cs.finite_leftInversions y).sdiff
  have hncard : (cs.leftInversions y \ cs.leftInversions x).ncard = cs.length (x⁻¹ * y) := by
    rw [Set.ncard_sdiff (cs.rightWeakLE_iff_leftInversions_subset.mp hxy)
      (cs.finite_leftInversions x),
      cs.ncard_leftInversions, cs.ncard_leftInversions]
    have hlen := cs.rightWeakLE_iff.mp hxy
    omega
  exact (Set.ncard_le_ncard hsub hfin).trans_eq hncard

private noncomputable def voraciousIter : ℕ → W → W
  | 0, x => x
  | k + 1, x => voraciousProjection cs (voraciousIter k x)

private lemma voraciousIter_succ_right (k : ℕ) (x : W) :
    voraciousIter cs (k + 1) x = voraciousIter cs k (voraciousProjection cs x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change voraciousProjection cs (voraciousIter cs (k + 1) x) =
      voraciousProjection cs (voraciousIter cs k (voraciousProjection cs x))
    rw [ih]

private lemma voraciousIter_interleave {g g' : W}
    (h1 : cs.RightWeakLE (voraciousProjection cs g) g') (h2 : cs.RightWeakLE g' g) :
    ∀ k : ℕ,
      cs.RightWeakLE (voraciousIter cs (k + 1) g) (voraciousIter cs k g') ∧
      cs.RightWeakLE (voraciousIter cs k g') (voraciousIter cs k g)
  | 0 => ⟨h1, h2⟩
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := voraciousIter_interleave h1 h2 k
    have hstep1 : cs.RightWeakLE (voraciousIter cs (k + 1) g') (voraciousIter cs (k + 1) g) :=
      voraciousProjection_rightWeakLE_of_between cs ih2
    have hstep2 : cs.RightWeakLE (voraciousIter cs (k + 2) g) (voraciousIter cs (k + 1) g') :=
      voraciousProjection_rightWeakLE_of_between cs ih1
    exact ⟨hstep2, hstep1⟩

private lemma take_length_voraciousIter_mem {v : List B} (hv : v ∈ voraciousLanguage cs) :
    ∀ k : ℕ,
      v.take (cs.length (voraciousIter cs k (cs.wordProd v))) ∈ voraciousLanguage cs ∧
      cs.wordProd (v.take (cs.length (voraciousIter cs k (cs.wordProd v)))) =
        voraciousIter cs k (cs.wordProd v)
  | 0 => by
    simp only [voraciousIter]
    rw [← length_eq_of_mem_voraciousLanguage cs hv, List.take_length]
    exact ⟨hv, rfl⟩
  | k + 1 => by
    obtain ⟨hvk, hprodk⟩ := take_length_voraciousIter_mem hv k
    set u := v.take (cs.length (voraciousIter cs k (cs.wordProd v)))
    by_cases h1 : cs.wordProd u = 1
    · have hk1 : voraciousIter cs k (cs.wordProd v) = 1 := hprodk.symm.trans h1
      have hk2 : voraciousIter cs (k + 1) (cs.wordProd v) = 1 := by
        simp only [voraciousIter, hk1, voraciousProjection_one cs]
      rw [hk2, cs.length_one, List.take_zero]
      have h0 : u = [] := List.eq_nil_of_length_eq_zero
        (by rw [length_eq_of_mem_voraciousLanguage cs hvk, h1, cs.length_one])
      rw [h0] at hvk
      exact ⟨hvk, by simp⟩
    · obtain ⟨htake, hprod⟩ := take_length_voraciousProjection_mem_voraciousLanguage cs hvk h1
      have hlen_le : cs.length (voraciousProjection cs (cs.wordProd u)) ≤
          cs.length (voraciousIter cs k (cs.wordProd v)) := by
        rw [← hprodk]
        exact (voraciousProjection_rightWeakLE cs (cs.wordProd u)).length_le
      have htake_eq : u.take (cs.length (voraciousProjection cs (cs.wordProd u))) =
          v.take (cs.length (voraciousIter cs (k + 1) (cs.wordProd v))) := by
        rw [List.take_take, Nat.min_eq_left hlen_le, hprodk]
        rfl
      rw [htake_eq] at htake hprod
      rw [hprodk] at hprod
      exact ⟨htake, by simpa [voraciousIter] using hprod⟩

private lemma rightWeakLE_wordProd_take_of_le {v : List B} (hv : cs.IsReduced v)
    {a b : ℕ} (hab : a ≤ b) :
    cs.RightWeakLE (cs.wordProd (v.take a)) (cs.wordProd (v.take b)) := by
  have hb_red : cs.IsReduced (v.take b) := hv.take b
  have hsplit : v.take a ++ (v.take b).drop a = v.take b := by
    have h := List.take_append_drop a (v.take b)
    rwa [List.take_take, Nat.min_eq_left hab] at h
  have hred' : cs.IsReduced (v.take a ++ (v.take b).drop a) := by
    rw [hsplit]
    exact hb_red
  rw [cs.rightWeakLE_iff_exists_isReduced_append]
  exact ⟨v.take a, (v.take b).drop a, hred', rfl, congrArg cs.wordProd hsplit⟩

private lemma rightWeakLE_wordProd_take_self {v : List B} (hv : cs.IsReduced v) (a : ℕ) :
    cs.RightWeakLE (cs.wordProd (v.take a)) (cs.wordProd v) := by
  have htake : v.take (max a v.length) = v :=
    List.take_of_length_le (Nat.le_max_right a v.length)
  simpa [htake] using rightWeakLE_wordProd_take_of_le cs hv (Nat.le_max_left a v.length)

private lemma exists_voraciousIter_eq_one (g : W) :
    ∀ (n : ℕ), cs.length g ≤ n → ∃ k : ℕ, voraciousIter cs k g = 1
  | 0, hlen => ⟨0, cs.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)⟩
  | n + 1, hlen => by
    by_cases hg : g = 1
    · exact ⟨0, hg⟩
    · have hlt := length_voraciousProjection_lt cs hg
      obtain ⟨k, hk⟩ := exists_voraciousIter_eq_one (voraciousProjection cs g) n (by omega)
      exact ⟨k + 1, by rw [voraciousIter_succ_right, hk]⟩

private lemma exists_voraciousIter_bracket {g g' : W}
    (h2 : cs.RightWeakLE g' g) {i : ℕ} (hi : i ≤ cs.length g) :
    ∃ k : ℕ,
      (cs.length (voraciousIter cs k g') ≤ i ∧ i ≤ cs.length (voraciousIter cs k g)) ∨
      (cs.length (voraciousIter cs (k + 1) g) ≤ i ∧ i ≤ cs.length (voraciousIter cs k g')) := by
  obtain ⟨K, hK⟩ := exists_voraciousIter_eq_one cs g (cs.length g) le_rfl
  have hzero : cs.length (voraciousIter cs K g) = 0 := by rw [hK, cs.length_one]
  suffices h : ∀ m : ℕ, cs.length (voraciousIter cs m g) ≤ i →
      ∃ k : ℕ,
        (cs.length (voraciousIter cs k g') ≤ i ∧ i ≤ cs.length (voraciousIter cs k g)) ∨
        (cs.length (voraciousIter cs (k + 1) g) ≤ i ∧ i ≤ cs.length (voraciousIter cs k g')) from
    h K (by omega)
  intro m
  induction m with
  | zero =>
    intro hm
    have heq : i = cs.length g := Nat.le_antisymm hi hm
    exact ⟨0, Or.inl ⟨heq ▸ h2.length_le, by simp only [voraciousIter]; exact heq.le⟩⟩
  | succ m ih =>
    intro hm
    by_cases hm' : cs.length (voraciousIter cs m g) ≤ i
    · exact ih hm'
    · by_cases hmid : cs.length (voraciousIter cs m g') ≤ i
      · exact ⟨m, Or.inl ⟨hmid, Nat.le_of_not_ge hm'⟩⟩
      · exact ⟨m, Or.inr ⟨hm, Nat.le_of_not_ge hmid⟩⟩

private lemma length_mul_simple_ne (g : W) (s : B) :
    cs.length (g * cs.simple s) ≠ cs.length g :=
  cs.length_mul_simple_ne g s

private lemma length_simple_mul_ne (s : B) (g : W) :
    cs.length (cs.simple s * g) ≠ cs.length g := by
  have h1 : cs.length (cs.simple s * g) = cs.length (g⁻¹ * cs.simple s) := by
    rw [← cs.length_inv, mul_inv_rev, cs.inv_simple]
  rw [h1, ← cs.length_inv g]
  exact cs.length_mul_simple_ne g⁻¹ s

private lemma length_simple_mul_of_not_isLeftDescent {s : B} {g : W}
    (hnd : ¬ cs.IsLeftDescent g s) :
    cs.length (cs.simple s * g) = cs.length g + 1 := by
  have hne1 : cs.length (cs.simple s * g) ≠ cs.length g := length_simple_mul_ne cs s g
  have hne2 : cs.length (cs.simple s * g) + 1 ≠ cs.length g := fun heq ↦
    hnd (cs.isLeftDescent_iff.mpr heq)
  have htri1 := cs.length_mul_le (cs.simple s) g
  have htri2 := cs.length_mul_le (cs.simple s) (cs.simple s * g)
  rw [cs.length_simple] at htri1 htri2
  rw [← mul_assoc, cs.simple_mul_simple_self, one_mul] at htri2
  omega

private lemma voraciousLanguage_right_fellow_traveller_of_lt {C : ℕ}
    (hC : ∀ x : W, cs.length ((voraciousProjection cs x)⁻¹ * x) ≤ C)
    {s : B} {g g' : W} (hg' : g' = g * cs.simple s) (hlt : cs.length g' < cs.length g)
    {v v' : List B} (hv : v ∈ voraciousLanguage cs) (hvg : cs.wordProd v = g)
    (hv' : v' ∈ voraciousLanguage cs) (hv'g : cs.wordProd v' = g') (i : ℕ) :
    cs.length ((cs.wordProd (v.take i))⁻¹ * cs.wordProd (v'.take i)) ≤ 2 * C := by
  have h2 : cs.RightWeakLE g' g := by
    rw [cs.rightWeakLE_iff]
    have hinv : g'⁻¹ * g = cs.simple s := by
      rw [hg', mul_inv_rev, cs.inv_simple]
      group
    have htri : cs.length g ≤ cs.length g' + cs.length (g'⁻¹ * g) := by
      simpa [mul_assoc] using cs.length_mul_le g' (g'⁻¹ * g)
    rw [hinv, cs.length_simple] at htri ⊢
    omega
  have h1 : cs.RightWeakLE (voraciousProjection cs g) g' := by
    rw [cs.rightWeakLE_iff_leftInversions_subset]
    intro r hr
    have hrg : r ∈ cs.leftInversions g :=
      (cs.rightWeakLE_iff_leftInversions_subset.mp (voraciousProjection_rightWeakLE cs g)) hr
    have hcocycle := cs.leftInversions_mul g' (cs.simple s)
    have hg_eq : g' * cs.simple s = g := by rw [hg', mul_assoc, cs.simple_mul_simple_self, mul_one]
    rw [hg_eq, cs.leftInversions_simple, Set.image_singleton] at hcocycle
    have hsymm := Set.ext_iff.mp hcocycle r
    rw [Set.mem_symmDiff] at hsymm
    have hmin : g' * cs.simple s * g'⁻¹ ∈ cs.minimalWalls g := by
      rw [← cs.conj_inv_mem_extremalWalls_iff_mem_minimalWalls]
      have hconj : g⁻¹ * (g' * cs.simple s * g'⁻¹) * g = cs.simple s := by
        rw [hg']
        group
      refine ⟨?_, ?_⟩
      · rw [hconj]
        exact ⟨cs.isReflection_simple s,
          fun ⟨q, hq⟩ ↦ cs.not_wallSeparatesFromWall_one_simple q s hq⟩
      · rw [cs.mem_leftInversions]
        refine ⟨(cs.isReflection_simple s).conj g', ?_⟩
        rw [show g' * cs.simple s * g'⁻¹ * g = g' by
          rw [hg']; group]
        exact hlt
    have hne : r ≠ g' * cs.simple s * g'⁻¹ := by
      rintro rfl
      exact (voraciousProjection_mem cs g).2 _ hmin (cs.wallSeparatesVertices_one_iff.mpr hr)
    have hsymm' := hsymm.mp hrg
    simp only [Set.mem_singleton_iff, hne, false_and, or_false] at hsymm'
    exact hsymm'.1
  let j := min i (cs.length g)
  have htake_v : v.take i = v.take j := by
    by_cases hij : i ≤ cs.length g
    · simp [j, hij]
    · have hvlen : v.length ≤ i := by
        rw [length_eq_of_mem_voraciousLanguage cs hv, hvg]; omega
      have hvlen_j : v.length ≤ j := by
        rw [length_eq_of_mem_voraciousLanguage cs hv, hvg]; simp [j]; omega
      rw [List.take_of_length_le hvlen, List.take_of_length_le hvlen_j]
  have htake_v' : v'.take i = v'.take j := by
    by_cases hij : i ≤ cs.length g
    · simp [j, hij]
    · have hv'len : v'.length ≤ i := by
        rw [length_eq_of_mem_voraciousLanguage cs hv', hv'g]; omega
      have hv'len_j : v'.length ≤ j := by
        rw [length_eq_of_mem_voraciousLanguage cs hv', hv'g]; simp [j]; omega
      rw [List.take_of_length_le hv'len, List.take_of_length_le hv'len_j]
  rw [htake_v, htake_v', ← cs.cayleyGraph_dist_eq_length]
  obtain ⟨k, hcase⟩ := exists_voraciousIter_bracket cs h2 (Nat.min_le_right i (cs.length g))
  have hv_red := isReduced_of_mem_voraciousLanguage cs hv
  have hv'_red := isReduced_of_mem_voraciousLanguage cs hv'
  have hvlen : v.length = cs.length g := by
    rw [length_eq_of_mem_voraciousLanguage cs hv, hvg]
  have hv'len : v'.length = cs.length g' := by
    rw [length_eq_of_mem_voraciousLanguage cs hv', hv'g]
  have hiter_g : ∀ m : ℕ, cs.wordProd (v.take (cs.length (voraciousIter cs m g))) =
      voraciousIter cs m g := fun m ↦ by
    have h := (take_length_voraciousIter_mem cs hv m).2
    rwa [hvg] at h
  have hiter_g' : ∀ m : ℕ, cs.wordProd (v'.take (cs.length (voraciousIter cs m g'))) =
      voraciousIter cs m g' := fun m ↦ by
    have h := (take_length_voraciousIter_mem cs hv' m).2
    rwa [hv'g] at h
  obtain ⟨hint1, hint2⟩ := voraciousIter_interleave cs h1 h2 k
  rcases hcase with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have h_int_a : cs.RightWeakLE (voraciousIter cs (k + 1) g) (cs.wordProd (v.take j)) := by
      rw [← hiter_g (k + 1)]
      exact rightWeakLE_wordProd_take_of_le cs hv_red (hint1.length_le.trans hlo)
    have h_int_b : cs.RightWeakLE (cs.wordProd (v.take j)) (voraciousIter cs k g) := by
      rw [← hiter_g k]
      exact rightWeakLE_wordProd_take_of_le cs hv_red hhi
    have hd1 : cs.cayleyGraph.dist (cs.wordProd (v.take j)) (voraciousIter cs k g') ≤ C := by
      have h := dist_le_of_rightWeakLE_interval cs h_int_a h_int_b hint1 hint2
      simpa [voraciousIter] using h.trans (hC (voraciousIter cs k g))
    have hd2 : cs.cayleyGraph.dist (voraciousIter cs k g') (cs.wordProd (v'.take j)) ≤ C := by
      cases k with
      | zero =>
        have hv'j : v'.take j = v' := by
          apply List.take_of_length_le
          simp only [voraciousIter] at hlo
          rw [hv'len]
          exact hlo
        simp only [voraciousIter]
        rw [hv'j, hv'g, cs.cayleyGraph.dist_self]
        exact Nat.zero_le C
      | succ m =>
        obtain ⟨hint1_m, _⟩ := voraciousIter_interleave cs h1 h2 m
        have h_lo' : cs.RightWeakLE (voraciousIter cs (m + 1) g') (cs.wordProd (v'.take j)) := by
          rw [← hiter_g' (m + 1)]
          exact rightWeakLE_wordProd_take_of_le cs hv'_red hlo
        have h_hi' : cs.RightWeakLE (cs.wordProd (v'.take j)) (voraciousIter cs m g') := by
          rw [← hiter_g' m]
          exact rightWeakLE_wordProd_take_of_le cs hv'_red (hhi.trans hint1_m.length_le)
        have h := dist_le_of_rightWeakLE_interval cs (cs.rightWeakLE_refl _)
          (voraciousProjection_rightWeakLE cs _) h_lo' h_hi'
        simpa [voraciousIter] using h.trans (hC (voraciousIter cs m g'))
    exact (cs.connected_cayleyGraph.dist_triangle (v := voraciousIter cs k g')).trans (by omega)
  · have h_int_a : cs.RightWeakLE (voraciousIter cs (k + 1) g) (cs.wordProd (v.take j)) := by
      rw [← hiter_g (k + 1)]
      exact rightWeakLE_wordProd_take_of_le cs hv_red hlo
    have h_int_b : cs.RightWeakLE (cs.wordProd (v.take j)) (voraciousIter cs k g) := by
      rw [← hiter_g k]
      exact rightWeakLE_wordProd_take_of_le cs hv_red (hhi.trans hint2.length_le)
    have hd1 : cs.cayleyGraph.dist (cs.wordProd (v.take j)) (voraciousIter cs (k + 1) g) ≤ C := by
      have h := dist_le_of_rightWeakLE_interval cs h_int_a h_int_b
        (cs.rightWeakLE_refl _) (voraciousProjection_rightWeakLE cs _)
      simpa [voraciousIter] using h.trans (hC (voraciousIter cs k g))
    have hint2_succ : cs.RightWeakLE (voraciousIter cs (k + 1) g') (voraciousIter cs (k + 1) g) :=
      (voraciousIter_interleave cs h1 h2 (k + 1)).2
    have h_lo' : cs.RightWeakLE (voraciousIter cs (k + 1) g') (cs.wordProd (v'.take j)) := by
      rw [← hiter_g' (k + 1)]
      exact rightWeakLE_wordProd_take_of_le cs hv'_red (hint2_succ.length_le.trans hlo)
    have h_hi' : cs.RightWeakLE (cs.wordProd (v'.take j)) (voraciousIter cs k g') := by
      rw [← hiter_g' k]
      exact rightWeakLE_wordProd_take_of_le cs hv'_red hhi
    have hd2 : cs.cayleyGraph.dist (voraciousIter cs (k + 1) g) (cs.wordProd (v'.take j)) ≤ C := by
      have h := dist_le_of_rightWeakLE_interval cs hint2_succ hint1 h_lo' h_hi'
      simpa [voraciousIter] using h.trans (hC (voraciousIter cs k g'))
    exact (cs.connected_cayleyGraph.dist_triangle (v := voraciousIter cs (k + 1) g)).trans
      (by omega)

/-- **Corollary 5.2**: the voracious language $\mathcal{V}$ satisfies the
right fellow traveller property with constant $K_1 = 2C$. -/
theorem voraciousLanguage_right_fellow_traveller [Finite B] :
    ∃ K₁ : ℕ, ∀ (s : B) (g g' : W), g' = g * cs.simple s →
      ∀ v ∈ voraciousLanguage cs, cs.wordProd v = g →
      ∀ v' ∈ voraciousLanguage cs, cs.wordProd v' = g' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.wordProd (v'.take i)) ≤ K₁ := by
  obtain ⟨C, hC⟩ := exists_bound_length_voraciousProjection_inv_mul cs
  refine ⟨2 * C, fun s g g' hg' v hv hvg v' hv' hv'g i ↦ ?_⟩
  have hne : cs.length g' ≠ cs.length g := by rw [hg']; exact length_mul_simple_ne cs g s
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact voraciousLanguage_right_fellow_traveller_of_lt cs hC hg' hlt hv hvg hv' hv'g i
  · have hg : g = g' * cs.simple s := by
      rw [hg', mul_assoc, cs.simple_mul_simple_self, mul_one]
    have hinv : (cs.wordProd (v.take i))⁻¹ * cs.wordProd (v'.take i) =
        ((cs.wordProd (v'.take i))⁻¹ * cs.wordProd (v.take i))⁻¹ := by group
    rw [hinv, cs.length_inv]
    exact voraciousLanguage_right_fellow_traveller_of_lt cs hC hg hgt hv' hv'g hv hvg i

private lemma minimalWalls_simple_mul_of_not_mem {s : B} {g : W}
    (hnd : ¬ cs.IsLeftDescent g s) (hnot : cs.simple s ∉ cs.minimalWalls (cs.simple s * g)) :
    cs.minimalWalls (cs.simple s * g) =
      (fun r ↦ cs.simple s * r * cs.simple s) '' cs.minimalWalls g := by
  ext r'
  rw [← cs.conj_inv_mem_extremalWalls_iff_mem_minimalWalls,
    cs.leftInversions_simple_mul_of_not_isLeftDescent hnd, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro ⟨hext, rfl | ⟨r, hr, rfl⟩⟩
    · exfalso
      apply hnot
      rw [← cs.conj_inv_mem_extremalWalls_iff_mem_minimalWalls,
        cs.leftInversions_simple_mul_of_not_isLeftDescent hnd]
      exact ⟨hext, Set.mem_insert _ _⟩
    · refine ⟨r, ?_, rfl⟩
      rw [← cs.conj_inv_mem_extremalWalls_iff_mem_minimalWalls]
      have hconj : (cs.simple s * g)⁻¹ * (cs.simple s * r * cs.simple s) * (cs.simple s * g) =
          g⁻¹ * r * g := by
        simp [mul_inv_rev, cs.inv_simple, mul_assoc]
      rw [hconj] at hext
      exact ⟨hext, hr⟩
  · rintro ⟨r, hr, rfl⟩
    rw [← cs.conj_inv_mem_extremalWalls_iff_mem_minimalWalls] at hr
    have hconj : (cs.simple s * g)⁻¹ * (cs.simple s * r * cs.simple s) * (cs.simple s * g) =
        g⁻¹ * r * g := by
      simp [mul_inv_rev, cs.inv_simple, mul_assoc]
    rw [hconj]
    exact ⟨hr.1, Or.inr ⟨r, hr.2, rfl⟩⟩

private lemma voraciousProjection_simple_mul_of_not_mem {s : B} {g : W}
    (hnd : ¬ cs.IsLeftDescent g s) (hnot : cs.simple s ∉ cs.minimalWalls (cs.simple s * g)) :
    voraciousProjection cs (cs.simple s * g) = cs.simple s * voraciousProjection cs g := by
  set p := voraciousProjection cs g
  have hp_nd : ¬ cs.IsLeftDescent p s := by
    rw [← cs.simple_rightWeakLE_iff_isLeftDescent] at hnd ⊢
    exact fun hle ↦ hnd (hle.trans (voraciousProjection_rightWeakLE cs g))
  have hlen_sg : cs.length (cs.simple s * g) = cs.length g + 1 :=
    length_simple_mul_of_not_isLeftDescent cs hnd
  have hlen_sp : cs.length (cs.simple s * p) = cs.length p + 1 :=
    length_simple_mul_of_not_isLeftDescent cs hp_nd
  have hsp_cand : cs.simple s * p ∈ voraciousCandidates cs (cs.simple s * g) := by
    refine ⟨?_, ?_⟩
    · rw [cs.rightWeakLE_iff]
      have hlen_p : cs.length p + cs.length (p⁻¹ * g) = cs.length g :=
        cs.rightWeakLE_iff.mp (voraciousProjection_rightWeakLE cs g)
      have hinv : (cs.simple s * p)⁻¹ * (cs.simple s * g) = p⁻¹ * g := by
        simp [mul_inv_rev, cs.inv_simple, mul_assoc]
      rw [hinv, hlen_sp, hlen_sg]
      omega
    · intro r' hr' hsep
      rw [minimalWalls_simple_mul_of_not_mem cs hnd hnot] at hr'
      obtain ⟨r, hr, rfl⟩ := hr'
      rw [cs.wallSeparatesVertices_one_iff,
        cs.leftInversions_simple_mul_of_not_isLeftDescent hp_nd, Set.mem_insert_iff,
        Set.mem_image] at hsep
      rcases hsep with heq | ⟨t, ht, hconj⟩
      · apply hnot
        rw [minimalWalls_simple_mul_of_not_mem cs hnd hnot]
        exact ⟨r, hr, heq⟩
      · have htr : t = r := by
          have h1 := congrArg (fun x ↦ cs.simple s * x * cs.simple s) hconj
          simpa [mul_assoc, cs.simple_mul_simple_self] using h1
        rw [← htr] at hr
        exact (voraciousProjection_mem cs g).2 t hr (cs.wallSeparatesVertices_one_iff.mpr ht)
  have hle1 : cs.RightWeakLE (cs.simple s * p) (voraciousProjection cs (cs.simple s * g)) :=
    rightWeakLE_voraciousProjection_of_mem cs hsp_cand
  set p' := voraciousProjection cs (cs.simple s * g)
  have hp'_d : cs.IsLeftDescent p' s := by
    rw [← cs.simple_rightWeakLE_iff_isLeftDescent] at hp_nd ⊢
    have hs_sp : cs.RightWeakLE (cs.simple s) (cs.simple s * p) := by
      rw [cs.rightWeakLE_iff, cs.length_simple, inv_mul_cancel_left, hlen_sp]
      omega
    exact hs_sp.trans hle1
  set q := cs.simple s * p'
  have hp'_eq : p' = cs.simple s * q := by
    simp [q, ← mul_assoc, cs.simple_mul_simple_self]
  have hq_nd : ¬ cs.IsLeftDescent q s := by
    rw [cs.isLeftDescent_iff] at hp'_d ⊢
    rw [hp'_eq, ← mul_assoc, cs.simple_mul_simple_self, one_mul] at hp'_d
    omega
  have hsg_d : cs.IsLeftDescent (cs.simple s * g) s := by
    rw [cs.isLeftDescent_iff, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    exact hlen_sg.symm
  have hq_cand : q ∈ voraciousCandidates cs g := by
    refine ⟨?_, ?_⟩
    · have h1 := (cs.rightWeakLE_simple_mul_iff hp'_d hsg_d).mp
        (voraciousProjection_rightWeakLE cs (cs.simple s * g))
      simpa [q, ← mul_assoc, cs.simple_mul_simple_self] using h1
    · intro r hr hsep
      have hr' : cs.simple s * r * cs.simple s ∈ cs.minimalWalls (cs.simple s * g) := by
        rw [minimalWalls_simple_mul_of_not_mem cs hnd hnot]
        exact ⟨r, hr, rfl⟩
      have hnot_sep : ¬ cs.WallSeparatesVertices (cs.simple s * r * cs.simple s) 1 p' :=
        (voraciousProjection_mem cs (cs.simple s * g)).2 _ hr'
      apply hnot_sep
      rw [cs.wallSeparatesVertices_one_iff, hp'_eq,
        cs.leftInversions_simple_mul_of_not_isLeftDescent hq_nd]
      exact Set.mem_insert_of_mem _ ⟨r, cs.wallSeparatesVertices_one_iff.mp hsep, rfl⟩
  have hle2 : cs.RightWeakLE p' (cs.simple s * p) := by
    have hqp : cs.RightWeakLE q p := rightWeakLE_voraciousProjection_of_mem cs hq_cand
    have hsp_d : cs.IsLeftDescent (cs.simple s * p) s := by
      rw [cs.isLeftDescent_iff, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
      exact hlen_sp.symm
    refine (cs.rightWeakLE_simple_mul_iff hp'_d hsp_d).mpr ?_
    simpa [q, ← mul_assoc, cs.simple_mul_simple_self] using hqp
  exact hle2.antisymm hle1

private lemma dist_wordProd_take_le_of_eq {C : ℕ}
    (hC : ∀ x : W, cs.length ((voraciousProjection cs x)⁻¹ * x) ≤ C)
    {x : W} {u u' : List B} (hu : u ∈ voraciousLanguage cs) (hux : cs.wordProd u = x)
    (hu' : u' ∈ voraciousLanguage cs) (hu'x : cs.wordProd u' = x) (i : ℕ) :
    cs.cayleyGraph.dist (cs.wordProd (u.take i)) (cs.wordProd (u'.take i)) ≤ C := by
  have hulen : u.length = cs.length x := by rw [length_eq_of_mem_voraciousLanguage cs hu, hux]
  have hu'len : u'.length = cs.length x := by rw [length_eq_of_mem_voraciousLanguage cs hu', hu'x]
  by_cases hi : i ≤ cs.length x
  · obtain ⟨k, hcase⟩ := exists_voraciousIter_bracket cs (cs.rightWeakLE_refl x) hi
    have hlo : cs.length (voraciousIter cs (k + 1) x) ≤ i := by
      rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ((voraciousProjection_rightWeakLE cs _).length_le).trans h1
      · exact h1
    have hhi : i ≤ cs.length (voraciousIter cs k x) := by
      rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact h2
    have hu_red := isReduced_of_mem_voraciousLanguage cs hu
    have hu'_red := isReduced_of_mem_voraciousLanguage cs hu'
    have hiter_u : ∀ m : ℕ, cs.wordProd (u.take (cs.length (voraciousIter cs m x))) =
        voraciousIter cs m x := fun m ↦ by
      have h := (take_length_voraciousIter_mem cs hu m).2
      rwa [hux] at h
    have hiter_u' : ∀ m : ℕ, cs.wordProd (u'.take (cs.length (voraciousIter cs m x))) =
        voraciousIter cs m x := fun m ↦ by
      have h := (take_length_voraciousIter_mem cs hu' m).2
      rwa [hu'x] at h
    have h_a1 : cs.RightWeakLE (voraciousIter cs (k + 1) x) (cs.wordProd (u.take i)) := by
      rw [← hiter_u (k + 1)]
      exact rightWeakLE_wordProd_take_of_le cs hu_red hlo
    have h_a2 : cs.RightWeakLE (cs.wordProd (u.take i)) (voraciousIter cs k x) := by
      rw [← hiter_u k]
      exact rightWeakLE_wordProd_take_of_le cs hu_red hhi
    have h_b1 : cs.RightWeakLE (voraciousIter cs (k + 1) x) (cs.wordProd (u'.take i)) := by
      rw [← hiter_u' (k + 1)]
      exact rightWeakLE_wordProd_take_of_le cs hu'_red hlo
    have h_b2 : cs.RightWeakLE (cs.wordProd (u'.take i)) (voraciousIter cs k x) := by
      rw [← hiter_u' k]
      exact rightWeakLE_wordProd_take_of_le cs hu'_red hhi
    simpa [voraciousIter] using
      (dist_le_of_rightWeakLE_interval cs h_a1 h_a2 h_b1 h_b2).trans (hC (voraciousIter cs k x))
  · have hge : cs.length x ≤ i := by omega
    rw [List.take_of_length_le (hulen ▸ hge), List.take_of_length_le (hu'len ▸ hge), hux, hu'x,
      cs.cayleyGraph.dist_self]
    exact Nat.zero_le C

private lemma dist_wordProd_take_le_of_wordProd_nonempty {K₁ : ℕ}
    (hK₁ : ∀ (s : B) (x x' : W), x' = x * cs.simple s →
      ∀ u ∈ voraciousLanguage cs, cs.wordProd u = x →
      ∀ u' ∈ voraciousLanguage cs, cs.wordProd u' = x' →
      ∀ i : ℕ, cs.length ((cs.wordProd (u.take i))⁻¹ * cs.wordProd (u'.take i)) ≤ K₁)
    (s : B) (ω : List B) :
    ∀ (x : W) (u : List B), u ∈ voraciousLanguage cs → cs.wordProd u = x →
      ∀ (u' : List B), u' ∈ voraciousLanguage cs → cs.wordProd u' = x * cs.wordProd (s :: ω) →
      ∀ i : ℕ, cs.cayleyGraph.dist (cs.wordProd (u.take i)) (cs.wordProd (u'.take i)) ≤
        (ω.length + 1) * K₁ := by
  induction ω generalizing s with
  | nil =>
    intro x u hu hux u' hu' hu'x i
    rw [cs.wordProd_cons, cs.wordProd_nil, mul_one] at hu'x
    rw [List.length_nil, Nat.zero_add, Nat.one_mul, cs.cayleyGraph_dist_eq_length]
    exact hK₁ s x (x * cs.simple s) rfl u hu hux u' hu' hu'x i
  | cons t ω ih =>
    intro x u hu hux u' hu' hu'x i
    obtain ⟨w_mid, hw_mid, hw_mid_prod⟩ :=
      exists_mem_voraciousLanguage_wordProd_eq cs (x * cs.simple s)
    have hd1 : cs.cayleyGraph.dist (cs.wordProd (u.take i)) (cs.wordProd (w_mid.take i)) ≤ K₁ := by
      rw [cs.cayleyGraph_dist_eq_length]
      exact hK₁ s x (x * cs.simple s) rfl u hu hux w_mid hw_mid hw_mid_prod i
    have hu'x' : cs.wordProd u' = (x * cs.simple s) * cs.wordProd (t :: ω) := by
      rw [hu'x, cs.wordProd_cons, mul_assoc]
    have hd2 := ih t (x * cs.simple s) w_mid hw_mid hw_mid_prod u' hu' hu'x' i
    rw [List.length_cons]
    exact (cs.connected_cayleyGraph.dist_triangle (v := cs.wordProd (w_mid.take i))).trans
      (by
        have hmul : (ω.length + 1 + 1) * K₁ = K₁ + (ω.length + 1) * K₁ := by ring
        omega)

private lemma one_le_bound_of_nonempty [Nonempty B] {C : ℕ}
    (hC : ∀ x : W, cs.length ((voraciousProjection cs x)⁻¹ * x) ≤ C) : 1 ≤ C := by
  obtain ⟨s⟩ := ‹Nonempty B›
  have hs : cs.simple s ≠ 1 := cs.simple_ne_one s
  have hne : voraciousProjection cs (cs.simple s) ≠ cs.simple s :=
    voraciousProjection_ne_self cs hs
  have hpos : 0 < cs.length ((voraciousProjection cs (cs.simple s))⁻¹ * cs.simple s) := by
    by_contra h0
    have heq1 : (voraciousProjection cs (cs.simple s))⁻¹ * cs.simple s = 1 :=
      cs.length_eq_zero_iff.mp (by omega)
    exact hne (inv_mul_eq_one.mp heq1)
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (hC (cs.simple s)))

private lemma dist_mul_simple_le_two_mul_parallelWallBound_add_one [Finite B] {s : B} {g h : W}
    (hmin : cs.simple s ∈ cs.minimalWalls (cs.simple s * g))
    (hle : cs.RightWeakLE h (cs.simple s * g)) :
    cs.cayleyGraph.dist h (cs.simple s * h) ≤ 2 * cs.parallelWallBound + 1 := by
  have hno : ¬ ∃ q : W, cs.WallSeparatesFromWall q h (cs.simple s) := by
    rintro ⟨q, hq⟩
    have hq_h : q ∈ cs.leftInversions h := by
      have he : s(1, cs.simple s) ∈ cs.wallEdges (cs.simple s) := by
        rw [cs.pair_mem_wallEdges_iff]
        exact ⟨cs.isReflection_simple s, s, by simp, by simp⟩
      exact cs.wallSeparatesVertices_one_iff.mp
        (cs.wallSeparatesVertices_comm.mp
          (hq.2.2 s(1, cs.simple s) he 1 (Sym2.mem_mk_left _ _)))
    have hq_sg : q ∈ cs.leftInversions (cs.simple s * g) :=
      (cs.rightWeakLE_iff_leftInversions_subset.mp hle) hq_h
    apply hmin.2
    refine ⟨q, hq.1, hq.2.1, fun e he u hu ↦ ?_⟩
    have hsep_hu := hq.2.2 e he u hu
    rw [cs.wallSeparatesVertices_iff] at hsep_hu ⊢
    refine ⟨hq.1, ?_⟩
    have h1 := hsep_hu.2
    tauto
  have hwdist : cs.wallVertexDist h (cs.simple s) ≤ cs.parallelWallBound := by
    by_contra hgt
    push Not at hgt
    have hgt_real : cs.parallelWallRealBound < cs.wallDist h (cs.simple s) := by
      rw [cs.wallDist_def]
      have hgt' : (cs.parallelWallBound : ℝ) < (cs.wallVertexDist h (cs.simple s) : ℝ) := by
        exact_mod_cast hgt
      change (cs.parallelWallBound : ℝ) + (1 / 2 : ℝ) <
        (cs.wallVertexDist h (cs.simple s) : ℝ) + (1 / 2 : ℝ)
      linarith
    exact hno (cs.exists_wallSeparatesFromWall_of_wallDist_gt (cs.isReflection_simple s) hgt_real)
  have hdist_real := cs.dist_mul_self_le_two_mul_wallDist h (cs.simple s) (cs.isReflection_simple s)
  rw [cs.wallDist_def] at hdist_real
  have hle_real : (cs.cayleyGraph.dist h (cs.simple s * h) : ℝ) ≤
      ((2 * cs.parallelWallBound + 1 : ℕ) : ℝ) := by
    have hw_real : (cs.wallVertexDist h (cs.simple s) : ℝ) ≤ (cs.parallelWallBound : ℝ) := by
      exact_mod_cast hwdist
    push_cast
    linarith
  exact_mod_cast hle_real

private lemma voraciousLanguage_left_fellow_traveller_aux [Finite B] {C : ℕ}
    (hC : ∀ x : W, cs.length ((voraciousProjection cs x)⁻¹ * x) ≤ C)
    (hK₁ : ∀ (s : B) (x x' : W), x' = x * cs.simple s →
      ∀ u ∈ voraciousLanguage cs, cs.wordProd u = x →
      ∀ u' ∈ voraciousLanguage cs, cs.wordProd u' = x' →
      ∀ i : ℕ, cs.length ((cs.wordProd (u.take i))⁻¹ * cs.wordProd (u'.take i)) ≤ 2 * C) :
    ∀ (n : ℕ) (s : B) (g g' : W), cs.length g ≤ n → g' = cs.simple s * g →
      ∀ v ∈ voraciousLanguage cs, cs.wordProd v = g →
      ∀ v' ∈ voraciousLanguage cs, cs.wordProd v' = g' →
      ∀ i : ℕ, cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) ≤
        2 * C * (C + (2 * cs.parallelWallBound + 1)) + (2 * cs.parallelWallBound + 1)
  | 0, s, g, g', hlen, hg', v, hv, hvg, v', hv', hv'g, i => by
    have hg1 : g = 1 := cs.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero
      (by rw [length_eq_of_mem_voraciousLanguage cs hv, hvg, hg1, cs.length_one])
    subst hv0
    rw [List.take_nil, cs.wordProd_nil, inv_one, one_mul]
    have hv'len : v'.length = 1 := by
      rw [length_eq_of_mem_voraciousLanguage cs hv', hv'g, hg', hg1, mul_one, cs.length_simple]
    have hstep : cs.length (cs.simple s * cs.wordProd (v'.take i)) ≤ 1 := by
      cases i with
      | zero => simp [cs.length_simple]
      | succ i =>
        have htake : v'.take (i + 1) = v' := List.take_of_length_le (by omega)
        rw [htake, hv'g, hg', hg1, mul_one, cs.simple_mul_simple_self, cs.length_one]
        omega
    have hbd : 1 ≤
        2 * C * (C + (2 * cs.parallelWallBound + 1)) + (2 * cs.parallelWallBound + 1) := by
      omega
    exact hstep.trans hbd
  | n + 1, s, g, g', hlen, hg', v, hv, hvg, v', hv', hv'g, i => by
    have : Nonempty B := ⟨s⟩
    have hC1 : 1 ≤ C := one_le_bound_of_nonempty cs hC
    by_cases hg1 : g = 1
    · exact voraciousLanguage_left_fellow_traveller_aux hC hK₁ 0 s g g'
        (by rw [hg1, cs.length_one]) hg' v hv hvg v' hv' hv'g i
    · by_cases hd : cs.IsLeftDescent g s
      · have hlen_g' : cs.length g' + 1 = cs.length g := by
          rw [hg']
          exact cs.isLeftDescent_iff.mp hd
        have hg_eq : g = cs.simple s * g' := by
          rw [hg', ← mul_assoc, cs.simple_mul_simple_self, one_mul]
        have hinv : (cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i) =
            ((cs.wordProd (v'.take i))⁻¹ * cs.simple s * cs.wordProd (v.take i))⁻¹ := by
          rw [mul_inv_rev, mul_inv_rev, inv_inv, cs.inv_simple, mul_assoc]
        rw [hinv, cs.length_inv]
        exact voraciousLanguage_left_fellow_traveller_aux hC hK₁ n s g' g (by omega) hg_eq
          v' hv' hv'g v hv hvg i
      · have hlen_sg : cs.length (cs.simple s * g) = cs.length g + 1 :=
          length_simple_mul_of_not_isLeftDescent cs hd
        by_cases hmem : cs.simple s ∈ cs.minimalWalls (cs.simple s * g)
        · set p' := voraciousProjection cs (cs.simple s * g)
          have hp'_le : cs.RightWeakLE p' (cs.simple s * g) :=
            voraciousProjection_rightWeakLE cs (cs.simple s * g)
          have hdist_p'_sp' : cs.cayleyGraph.dist p' (cs.simple s * p') ≤
              2 * cs.parallelWallBound + 1 :=
            dist_mul_simple_le_two_mul_parallelWallBound_add_one cs hmem hp'_le
          have hdist_gp' : cs.cayleyGraph.dist g p' ≤ C + (2 * cs.parallelWallBound + 1) := by
            have hg_eq : g = cs.simple s * (cs.simple s * g) := by
              rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]
            have h1 :
                cs.cayleyGraph.dist (cs.simple s * (cs.simple s * g)) (cs.simple s * p') ≤ C := by
              rw [cs.cayleyGraph_dist_mul_left, cs.cayleyGraph_dist_eq_length,
                show (cs.simple s * g)⁻¹ * p' = (p'⁻¹ * (cs.simple s * g))⁻¹ by group,
                cs.length_inv]
              exact hC (cs.simple s * g)
            have h2 : cs.cayleyGraph.dist (cs.simple s * p') p' ≤
                2 * cs.parallelWallBound + 1 := by
              rw [cs.cayleyGraph.dist_comm]; exact hdist_p'_sp'
            rw [hg_eq]
            exact (cs.connected_cayleyGraph.dist_triangle (v := cs.simple s * p')).trans
              (by omega)
          have hdist_expr :
              cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) =
              cs.cayleyGraph.dist (cs.simple s * cs.wordProd (v.take i))
                (cs.wordProd (v'.take i)) := by
            rw [cs.cayleyGraph_dist_eq_length, mul_inv_rev, cs.inv_simple]
          rw [hdist_expr]
          by_cases hi : i < cs.length p'
          · have htake_p' := take_length_voraciousProjection_mem_voraciousLanguage cs hv'
              (by rw [hv'g, hg']; intro h0; rw [h0, cs.length_one] at hlen_sg; omega)
            rw [hv'g, hg'] at htake_p'
            change _ ∧ cs.wordProd (v'.take (cs.length p')) = p' at htake_p'
            set v'_p := v'.take (cs.length p')
            have hv'_p_take : v'_p.take i = v'.take i := by
              rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hi)]
            have hh'_le_p' : cs.RightWeakLE (cs.wordProd (v'.take i)) p' := by
              rw [← hv'_p_take, ← htake_p'.2]
              exact rightWeakLE_wordProd_take_self cs
                (isReduced_of_mem_voraciousLanguage cs htake_p'.1) i
            have hdist_h' : cs.cayleyGraph.dist (cs.wordProd (v'.take i))
                (cs.simple s * cs.wordProd (v'.take i)) ≤ 2 * cs.parallelWallBound + 1 :=
              dist_mul_simple_le_two_mul_parallelWallBound_add_one cs hmem (hh'_le_p'.trans hp'_le)
            obtain ⟨ω, hω, hω_prod⟩ := cs.exists_isReduced (g⁻¹ * p')
            have hω_len : ω.length ≤ C + (2 * cs.parallelWallBound + 1) := by
              rw [← hω.eq, ← hω_prod, ← cs.cayleyGraph_dist_eq_length]
              exact hdist_gp'
            have hp'_eq_gω : p' = g * cs.wordProd ω := by
              rw [← hω_prod, mul_inv_cancel_left]
            have hdist_hh' : cs.cayleyGraph.dist (cs.wordProd (v.take i))
                (cs.wordProd (v'.take i)) ≤
                2 * C * (C + (2 * cs.parallelWallBound + 1)) := by
              rw [← hv'_p_take]
              cases ω with
              | nil =>
                rw [cs.wordProd_nil, mul_one] at hp'_eq_gω
                have hd0 := dist_wordProd_take_le_of_eq cs hC hv hvg htake_p'.1
                  (htake_p'.2.trans hp'_eq_gω) i
                have hmul : C ≤ 2 * C * (C + (2 * cs.parallelWallBound + 1)) := by
                  have : 1 * C * 1 ≤ (2 * C) * (C + (2 * cs.parallelWallBound + 1)) :=
                    Nat.mul_le_mul (by omega) (by omega)
                  omega
                exact hd0.trans hmul
              | cons a ω' =>
                have hd_step := dist_wordProd_take_le_of_wordProd_nonempty cs hK₁ a ω' g v hv hvg
                  v'_p htake_p'.1 (htake_p'.2.trans hp'_eq_gω) i
                rw [List.length_cons] at hω_len
                have hmul : (ω'.length + 1) * (2 * C) ≤
                    2 * C * (C + (2 * cs.parallelWallBound + 1)) := by
                  rw [Nat.mul_comm (ω'.length + 1) (2 * C)]
                  exact Nat.mul_le_mul_left (2 * C) hω_len
                exact hd_step.trans hmul
            have hcomm : cs.cayleyGraph.dist (cs.simple s * cs.wordProd (v.take i))
                (cs.wordProd (v'.take i)) =
                cs.cayleyGraph.dist (cs.wordProd (v.take i))
                  (cs.simple s * cs.wordProd (v'.take i)) := by
              have h := cs.cayleyGraph_dist_mul_left (cs.simple s)
                (cs.wordProd (v.take i)) (cs.simple s * cs.wordProd (v'.take i))
              simpa [← mul_assoc, cs.simple_mul_simple_self] using h
            rw [hcomm]
            exact (cs.connected_cayleyGraph.dist_triangle
              (v := cs.wordProd (v'.take i))).trans (by omega)
          · have hge_p' : cs.length p' ≤ i := by omega
            have hlen_diff : cs.length g ≤ cs.length p' + C := by
              have hlen_p' := cs.rightWeakLE_iff.mp hp'_le
              have hcp : cs.length (p'⁻¹ * (cs.simple s * g)) ≤ C := hC (cs.simple s * g)
              omega
            have hd1 : cs.cayleyGraph.dist (cs.simple s * cs.wordProd (v.take i))
                (cs.simple s * g) ≤ C := by
              rw [cs.cayleyGraph_dist_mul_left, cs.cayleyGraph_dist_eq_length]
              have hvlen : v.length = cs.length g := by
                rw [length_eq_of_mem_voraciousLanguage cs hv, hvg]
              have hle_g : cs.RightWeakLE (cs.wordProd (v.take i)) g := by
                rw [← hvg]
                exact rightWeakLE_wordProd_take_self cs (isReduced_of_mem_voraciousLanguage cs hv) i
              have hlen_take : cs.length (cs.wordProd (v.take i)) = min i (cs.length g) := by
                have hred_take : cs.IsReduced (v.take i) :=
                  (isReduced_of_mem_voraciousLanguage cs hv).take i
                rw [hred_take.eq, List.length_take, hvlen]
              have hlen_rw := cs.rightWeakLE_iff.mp hle_g
              omega
            have hd2 : cs.cayleyGraph.dist (cs.simple s * g) (cs.wordProd (v'.take i)) ≤ C := by
              rw [cs.cayleyGraph_dist_eq_length,
                show (cs.simple s * g)⁻¹ * cs.wordProd (v'.take i) =
                  ((cs.wordProd (v'.take i))⁻¹ * (cs.simple s * g))⁻¹ by group,
                cs.length_inv]
              have hp'_take := take_length_voraciousProjection_mem_voraciousLanguage cs hv'
                (by rw [hv'g, hg']; intro h0; rw [h0, cs.length_one] at hlen_sg; omega)
              rw [hv'g, hg'] at hp'_take
              change _ ∧ cs.wordProd (v'.take (cs.length p')) = p' at hp'_take
              have hp'_le_h' : cs.RightWeakLE p' (cs.wordProd (v'.take i)) := by
                rw [← hp'_take.2]
                exact rightWeakLE_wordProd_take_of_le cs
                  (isReduced_of_mem_voraciousLanguage cs hv') hge_p'
              have hh'_le_sg : cs.RightWeakLE (cs.wordProd (v'.take i)) (cs.simple s * g) := by
                rw [← hg', ← hv'g]
                exact rightWeakLE_wordProd_take_self cs
                  (isReduced_of_mem_voraciousLanguage cs hv') i
              have hlen1 := cs.rightWeakLE_iff.mp hp'_le
              have hlen2 := cs.rightWeakLE_iff.mp hp'_le_h'
              have hlen3 := cs.rightWeakLE_iff.mp hh'_le_sg
              have hcp : cs.length (p'⁻¹ * (cs.simple s * g)) ≤ C := hC (cs.simple s * g)
              omega
            have h2C_le : 2 * C ≤
                2 * C * (C + (2 * cs.parallelWallBound + 1)) +
                  (2 * cs.parallelWallBound + 1) := by
              have : (2 * C) * 1 ≤ (2 * C) * (C + (2 * cs.parallelWallBound + 1)) :=
                Nat.mul_le_mul_left (2 * C) (by omega)
              omega
            exact ((cs.connected_cayleyGraph.dist_triangle (v := cs.simple s * g)).trans
              (by omega)).trans h2C_le
        · set p := voraciousProjection cs g
          set p' := voraciousProjection cs (cs.simple s * g)
          have hp'_eq : p' = cs.simple s * p :=
            voraciousProjection_simple_mul_of_not_mem cs hd hmem
          have hp_lt : cs.length p < cs.length g := length_voraciousProjection_lt cs hg1
          have hp_nd : ¬ cs.IsLeftDescent p s := by
            rw [← cs.simple_rightWeakLE_iff_isLeftDescent] at hd ⊢
            exact fun hle ↦ hd (hle.trans (voraciousProjection_rightWeakLE cs g))
          have hlen_p' : cs.length p' = cs.length p + 1 := by
            rw [hp'_eq]
            exact length_simple_mul_of_not_isLeftDescent cs hp_nd
          have hvp := take_length_voraciousProjection_mem_voraciousLanguage cs hv (hvg ▸ hg1)
          rw [hvg] at hvp
          change _ ∧ cs.wordProd (v.take (cs.length p)) = p at hvp
          have hvp' := take_length_voraciousProjection_mem_voraciousLanguage cs hv'
            (by rw [hv'g, hg']; intro h0; rw [h0, cs.length_one] at hlen_sg; omega)
          rw [hv'g, hg'] at hvp'
          change _ ∧ cs.wordProd (v'.take (cs.length p')) = p' at hvp'
          by_cases hi : i < cs.length p'
          · have htake_v : (v.take (cs.length p)).take i = v.take i := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            have htake_v' : (v'.take (cs.length p')).take i = v'.take i := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [← htake_v, ← htake_v']
            exact voraciousLanguage_left_fellow_traveller_aux hC hK₁ n s p p'
              (by omega) hp'_eq (v.take (cs.length p)) hvp.1 hvp.2
              (v'.take (cs.length p')) hvp'.1 hvp'.2 i
          · have hge_p' : cs.length p' ≤ i := by omega
            have hp_le_h : cs.RightWeakLE p (cs.wordProd (v.take i)) := by
              rw [← hvp.2]
              exact rightWeakLE_wordProd_take_of_le cs (isReduced_of_mem_voraciousLanguage cs hv)
                (by omega)
            have hh_le_g : cs.RightWeakLE (cs.wordProd (v.take i)) g := by
              rw [← hvg]
              exact rightWeakLE_wordProd_take_self cs (isReduced_of_mem_voraciousLanguage cs hv) i
            have hp'_le_h' : cs.RightWeakLE p' (cs.wordProd (v'.take i)) := by
              rw [← hvp'.2]
              exact rightWeakLE_wordProd_take_of_le cs (isReduced_of_mem_voraciousLanguage cs hv')
                hge_p'
            have hh'_le_sg : cs.RightWeakLE (cs.wordProd (v'.take i)) (cs.simple s * g) := by
              rw [← hg', ← hv'g]
              exact rightWeakLE_wordProd_take_self cs (isReduced_of_mem_voraciousLanguage cs hv') i
            have hd_ph : cs.length (p⁻¹ * cs.wordProd (v.take i)) ≤ C := by
              have h1 : cs.length p + cs.length (p⁻¹ * g) = cs.length g :=
                cs.rightWeakLE_iff.mp (voraciousProjection_rightWeakLE cs g)
              have h2 := cs.rightWeakLE_iff.mp hp_le_h
              have h3 := cs.rightWeakLE_iff.mp hh_le_g
              have hcp : cs.length (p⁻¹ * g) ≤ C := hC g
              omega
            have hd_p'h' : cs.length (p'⁻¹ * cs.wordProd (v'.take i)) ≤ C := by
              have h1 : cs.length p' + cs.length (p'⁻¹ * (cs.simple s * g)) =
                  cs.length (cs.simple s * g) :=
                cs.rightWeakLE_iff.mp (voraciousProjection_rightWeakLE cs (cs.simple s * g))
              have h2 := cs.rightWeakLE_iff.mp hp'_le_h'
              have h3 := cs.rightWeakLE_iff.mp hh'_le_sg
              have hcp : cs.length (p'⁻¹ * (cs.simple s * g)) ≤ C := hC (cs.simple s * g)
              omega
            have hdecomp : (cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i) =
                (p⁻¹ * cs.wordProd (v.take i))⁻¹ * (p'⁻¹ * cs.wordProd (v'.take i)) := by
              rw [hp'_eq, mul_inv_rev, mul_inv_rev, inv_inv, cs.inv_simple]
              group
            rw [hdecomp]
            have htri := cs.length_mul_le (p⁻¹ * cs.wordProd (v.take i))⁻¹
              (p'⁻¹ * cs.wordProd (v'.take i))
            rw [cs.length_inv] at htri
            have h2C_le : 2 * C ≤
                2 * C * (C + (2 * cs.parallelWallBound + 1)) +
                  (2 * cs.parallelWallBound + 1) := by
              have : (2 * C) * 1 ≤ (2 * C) * (C + (2 * cs.parallelWallBound + 1)) :=
                Nat.mul_le_mul_left (2 * C) (by omega)
              omega
            omega

/-- **Lemma 5.3**: the voracious language $\mathcal{V}$ satisfies the
left fellow traveller property with constant
$K_2 = 2C(C + 2Q_{\mathbb{R}}) + 2Q_{\mathbb{R}} = 2C(C + 2Q_0 + 1) + (2Q_0 + 1)$. -/
theorem voraciousLanguage_left_fellow_traveller [Finite B] :
    ∃ K₂ : ℕ, ∀ (s : B) (g g' : W), g' = cs.simple s * g →
      ∀ v ∈ voraciousLanguage cs, cs.wordProd v = g →
      ∀ v' ∈ voraciousLanguage cs, cs.wordProd v' = g' →
      ∀ i : ℕ,
        cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) ≤ K₂ := by
  obtain ⟨C, hC⟩ := exists_bound_length_voraciousProjection_inv_mul cs
  refine ⟨2 * C * (C + (2 * cs.parallelWallBound + 1)) + (2 * cs.parallelWallBound + 1),
    fun s g g' hg' v hv hvg v' hv' hv'g i ↦ ?_⟩
  exact voraciousLanguage_left_fellow_traveller_aux cs hC
    (fun s₀ x x' hx' u hu hux u' hu' hu'x' j ↦ by
      have hne : cs.length x' ≠ cs.length x := by rw [hx']; exact length_mul_simple_ne cs x s₀
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact voraciousLanguage_right_fellow_traveller_of_lt cs hC hx' hlt hu hux hu' hu'x' j
      · have hx : x = x' * cs.simple s₀ := by
          rw [hx', mul_assoc, cs.simple_mul_simple_self, mul_one]
        have hinv : (cs.wordProd (u.take j))⁻¹ * cs.wordProd (u'.take j) =
            ((cs.wordProd (u'.take j))⁻¹ * cs.wordProd (u.take j))⁻¹ := by group
        rw [hinv, cs.length_inv]
        exact voraciousLanguage_right_fellow_traveller_of_lt cs hC hx hgt hu' hu'x' hu hux j)
    (cs.length g) s g g' le_rfl hg' v hv hvg v' hv' hv'g i

end FellowTraveller

end Papers.arxiv_2206_07804
