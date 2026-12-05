module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dominique Désérable, "Arrowhead and Diamond Diameters", arXiv:2205.00489 (v1),
https://arxiv.org/abs/2205.00489. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2205_00489.Structure

import Mathlib.Tactic.LinearCombination

/-!
# Oriented Diameter and Antipodals of $\overrightarrow{\mathcal{DT}}_n$

This module formalizes Section 4.2 (,
Proposition 4.2) of Dominique Désérable, *Arrowhead and Diamond Diameters*
(`arXiv:2205.00489v1`, `ADD_arXiv.tex`), establishing:

- Strong connectivity of the directed diamond Cayley digraph $\overrightarrow{\mathcal{DT}}_n$
  for every $n \in \mathbb{N}$ (`isStronglyConnected_diamondDigraph`).
- Exact directed distance from $(0, 0)$: `(diamondDigraph n).dist 0 (x, y) = max x.val y.val`
  (`dist_diamondDigraph`).
- Distance-layer enumeration: for $0 \le p < 2^n$, `(diamondDigraph n).distLayer 0 p` has
  cardinality $2 p + 1$ (`ncard_diamondDistLayer`, `ncard_diamondDistLayer_set`).
- Oriented diameter $\vec{D}_n = 2^n - 1 = \sqrt{N} - 1$ where $N = |G_n| = 4^n$
  (`diam_diamondDigraph`, `diam_diamondDigraph_real`).
- Antipodal count $\mathcal{N}_{\vec{D},n} = 2 \cdot 2^n - 1 = 2^{n+1} - 1 = 2\sqrt{N} - 1$
  (`ncard_diamondAntipodals`, `ncard_diamondAntipodals_zero`, `ncard_diamondAntipodals_pow`,
  `ncard_diamondAntipodals_real`).
-/

public section

namespace Papers.arxiv_2205_00489

/-! ### Walk decomposition helpers -/

private lemma reflTransGen_add_of_arrowWalk {n : ℕ} (w : Vertex n) :
    ∀ {a b : Vertex n}, TauCeti.ArrowWalk (diamondDigraph n).AdjHom a b →
      Relation.ReflTransGen (diamondDigraph n).Adj (w + a) (w + b)
  | _, _, @Quiver.Path.nil _ .(_) _ => Relation.ReflTransGen.refl
  | _, _, @Quiver.Path.cons _ .(_) _ c d q e => by
    have hadj : (diamondDigraph n).Adj (w + c) (w + d) := by
      rw [diamondDigraph_adj, add_sub_add_left_eq_sub]
      exact (diamondDigraph_adj c d).mp e.down
    exact (reflTransGen_add_of_arrowWalk w q).tail hadj

private lemma exists_step_counts_of_arrowWalk_diamond {n : ℕ} :
    ∀ {u v : Vertex n} (p : TauCeti.ArrowWalk (diamondDigraph n).AdjHom u v),
      ∃ a b c : ℕ,
        ((a + b : ℕ) : ZMod (2 ^ n)) = v.1 - u.1 ∧
        ((a + c : ℕ) : ZMod (2 ^ n)) = v.2 - u.2 ∧
        a + b + c = p.length
  | _, _, @Quiver.Path.nil _ .(_) _ => ⟨0, 0, 0, by simp, by simp, rfl⟩
  | u, v, @Quiver.Path.cons _ .(_) _ w _ q e => by
    obtain ⟨a, b, c, ha, hb, hlen⟩ := exists_step_counts_of_arrowWalk_diamond q
    have hstep : v - w ∈ diamondGenPos n := (diamondDigraph_adj w v).mp e.down
    simp only [mem_diamondGenPos, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at hstep
    have hqlen : TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.cons q e) =
        TauCeti.ArrowWalk.length q + 1 := rfl
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨a + 1, b, c, ?_, ?_, by rw [hqlen]; omega⟩
      · push_cast at ha ⊢; linear_combination ha - h1
      · push_cast at hb ⊢; linear_combination hb - h2
    · refine ⟨a, b + 1, c, ?_, ?_, by rw [hqlen]; omega⟩
      · push_cast at ha ⊢; linear_combination ha - h1
      · push_cast at hb ⊢; linear_combination hb - h2
    · refine ⟨a, b, c + 1, ?_, ?_, by rw [hqlen]; omega⟩
      · push_cast at ha ⊢; linear_combination ha - h1
      · push_cast at hb ⊢; linear_combination hb - h2

private lemma exists_arrowWalk_add_step {n : ℕ} (u s : Vertex n)
    (hs : s ∈ diamondGenPos n) (k : ℕ) :
    ∃ p : TauCeti.ArrowWalk (diamondDigraph n).AdjHom u (u + k • s), p.length = k := by
  induction k with
  | zero =>
    have h0 : u + (0 : ℕ) • s = u := by simp
    rw [h0]
    exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    have hadj : (diamondDigraph n).Adj (u + k • s) (u + (k + 1) • s) := by
      rw [diamondDigraph_adj, succ_nsmul]
      simpa [add_sub_cancel_left] using hs
    exact ⟨TauCeti.ArrowWalk.cons p ⟨hadj⟩, by change p.length + 1 = k + 1; omega⟩

private lemma length_eq_of_end_eq {n : ℕ} {a b b' : Vertex n} (h : b = b')
    (p : TauCeti.ArrowWalk (diamondDigraph n).AdjHom a b) :
    (h ▸ p).length = p.length := by
  subst h
  rfl

private lemma exists_arrowWalk_diamond {n : ℕ} (v : Vertex n) :
    ∃ p : TauCeti.ArrowWalk (diamondDigraph n).AdjHom 0 v,
      p.length = max v.1.val v.2.val := by
  let x := v.1.val
  let y := v.2.val
  let m := min x y
  have ht1 : t1 n ∈ diamondGenPos n := by
    rw [mem_diamondGenPos, t1_def]
    simp
  have ht2 : t2 n ∈ diamondGenPos n := by
    rw [mem_diamondGenPos, t2_def]
    simp
  have ht3 : t3 n ∈ diamondGenPos n := by
    rw [mem_diamondGenPos, t3_def]
    simp
  obtain ⟨p1, hp1⟩ := exists_arrowWalk_add_step (0 : Vertex n) (t1 n) ht1 m
  obtain ⟨p2, hp2⟩ := exists_arrowWalk_add_step (0 + m • t1 n) (t2 n) ht2 (x - m)
  obtain ⟨p3, hp3⟩ :=
    exists_arrowWalk_add_step (0 + m • t1 n + (x - m) • t2 n) (t3 n) ht3 (y - m)
  have hend : 0 + m • t1 n + (x - m) • t2 n + (y - m) • t3 n = v := by
    ext
    · have h1 : (0 + m • t1 n + (x - m) • t2 n + (y - m) • t3 n).1 =
          (m : ZMod (2 ^ n)) + ((x - m : ℕ) : ZMod (2 ^ n)) := by
        simp
      rw [h1, ← Nat.cast_add, Nat.add_sub_of_le (min_le_left x y), ZMod.natCast_zmod_val]
    · have h2 : (0 + m • t1 n + (x - m) • t2 n + (y - m) • t3 n).2 =
          (m : ZMod (2 ^ n)) + ((y - m : ℕ) : ZMod (2 ^ n)) := by
        simp
      rw [h2, ← Nat.cast_add, Nat.add_sub_of_le (min_le_right x y), ZMod.natCast_zmod_val]
  let p12 := TauCeti.ArrowWalk.comp p1 p2
  let q := TauCeti.ArrowWalk.comp p12 p3
  have h12 : p12.length = p1.length + p2.length :=
    @Quiver.Path.length_comp (Vertex n) ⟨(diamondDigraph n).AdjHom⟩ _ _ p1 _ p2
  have h123 : q.length = p12.length + p3.length :=
    @Quiver.Path.length_comp (Vertex n) ⟨(diamondDigraph n).AdjHom⟩ _ _ p12 _ p3
  refine ⟨hend ▸ q, ?_⟩
  rw [length_eq_of_end_eq hend q]
  omega

/-! ### Strong connectivity, distance, diameter,
  and antipodals in $\overrightarrow{\mathcal{DT}}_n$ -/

/-- The directed diamond Cayley digraph $\overrightarrow{\mathcal{DT}}_n$ is strongly connected for
every $n \in \mathbb{N}$. -/
theorem isStronglyConnected_diamondDigraph (n : ℕ) :
    (diamondDigraph n).IsStronglyConnected := by
  intro u v
  obtain ⟨p, _⟩ := exists_arrowWalk_diamond (v - u)
  simpa using reflTransGen_add_of_arrowWalk u p

/-- Exact directed distance from $(0, 0)$ in $\overrightarrow{\mathcal{DT}}_n$:
`(diamondDigraph n).dist 0 (x, y) = max x.val y.val`. -/
theorem dist_diamondDigraph {n : ℕ} (v : Vertex n) :
    (diamondDigraph n).dist 0 v = max v.1.val v.2.val := by
  have hsc := isStronglyConnected_diamondDigraph n
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_arrowWalk_diamond v
    exact hp ▸ hsc.dist_le_length p
  · obtain ⟨p, _, hp⟩ := hsc.exists_isPath_length_eq_dist 0 v
    obtain ⟨a, b, c, ha, hb, hlen⟩ := exists_step_counts_of_arrowWalk_diamond p
    simp only [Prod.fst_zero, sub_zero, Prod.snd_zero] at ha hb
    have hx : v.1.val ≤ a + b := by
      rw [← ha, ZMod.val_natCast]
      exact Nat.mod_le _ _
    have hy : v.2.val ≤ a + c := by
      rw [← hb, ZMod.val_natCast]
      exact Nat.mod_le _ _
    omega

private lemma diamondDistLayer_eq_set (n p : ℕ) :
    (diamondDigraph n).distLayer 0 p = {v : Vertex n | (diamondDigraph n).dist 0 v = p} := by
  ext v
  exact (isStronglyConnected_diamondDigraph n).mem_distLayer_iff_dist

/-- Distance-layer enumeration in $\overrightarrow{\mathcal{DT}}_n$: for $0 \le p < 2^n$,
`(diamondDigraph n).distLayer 0 p` has cardinality $2 p + 1$. -/
theorem ncard_diamondDistLayer {n p : ℕ} (hp : p < 2 ^ n) :
    ((diamondDigraph n).distLayer 0 p).ncard = 2 * p + 1 := by
  rw [diamondDistLayer_eq_set]
  let S1 : Set (Vertex n) := (fun x : Fin (p + 1) ↦
    ((x.val : ZMod (2 ^ n)), (p : ZMod (2 ^ n)))) '' Set.univ
  let S2 : Set (Vertex n) := (fun y : Fin p ↦
    ((p : ZMod (2 ^ n)), (y.val : ZMod (2 ^ n)))) '' Set.univ
  have hset : {v : Vertex n | (diamondDigraph n).dist 0 v = p} = S1 ∪ S2 := by
    ext v
    simp only [Set.mem_ofPred_eq, dist_diamondDigraph, Set.mem_union, S1, S2, Set.mem_image,
      Set.mem_univ, true_and]
    constructor
    · intro hmax
      by_cases hv2 : v.2.val = p
      · left
        refine ⟨⟨v.1.val, by omega⟩, ?_⟩
        ext
        · simp
        · change (p : ZMod (2 ^ n)) = v.2
          rw [← hv2, ZMod.natCast_zmod_val]
      · right
        refine ⟨⟨v.2.val, by omega⟩, ?_⟩
        ext
        · change (p : ZMod (2 ^ n)) = v.1
          have hv1 : v.1.val = p := by omega
          rw [← hv1, ZMod.natCast_zmod_val]
        · simp
    · rintro (⟨⟨a, ha⟩, rfl⟩ | ⟨⟨b, hb⟩, rfl⟩)
      · have haN : a < 2 ^ n := by omega
        simp only [ZMod.val_natCast_of_lt haN, ZMod.val_natCast_of_lt hp]
        omega
      · have hbN : b < 2 ^ n := by omega
        simp only [ZMod.val_natCast_of_lt hbN, ZMod.val_natCast_of_lt hp]
        omega
  have hdisj : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    rintro v ⟨⟨a, ha⟩, _, rfl⟩ ⟨⟨b, hb⟩, _, heq⟩
    have h2 := congrArg (fun u : Vertex n ↦ u.2.val) heq
    have hbN : b < 2 ^ n := by omega
    simp only [ZMod.val_natCast_of_lt hbN, ZMod.val_natCast_of_lt hp] at h2
    omega
  have hinj1 : Function.Injective (fun x : Fin (p + 1) ↦
      (((x.val : ZMod (2 ^ n)), (p : ZMod (2 ^ n))) : Vertex n)) := by
    intro a b hab
    have h1 := congrArg (fun u : Vertex n ↦ u.1.val) hab
    simp only [ZMod.val_natCast_of_lt (by omega : a.val < 2 ^ n),
      ZMod.val_natCast_of_lt (by omega : b.val < 2 ^ n)] at h1
    exact Fin.ext h1
  have hinj2 : Function.Injective (fun y : Fin p ↦
      (((p : ZMod (2 ^ n)), (y.val : ZMod (2 ^ n))) : Vertex n)) := by
    intro a b hab
    have h2 := congrArg (fun u : Vertex n ↦ u.2.val) hab
    simp only [ZMod.val_natCast_of_lt (by omega : a.val < 2 ^ n),
      ZMod.val_natCast_of_lt (by omega : b.val < 2 ^ n)] at h2
    exact Fin.ext h2
  rw [hset, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ hinj1,
    Set.ncard_image_of_injective _ hinj2]
  simp only [Set.ncard_univ, Nat.card_fin]
  omega

/-- Set-comprehension form of distance-layer enumeration in $\overrightarrow{\mathcal{DT}}_n$:
for $0 \le p < 2^n$, there are $2 p + 1$ vertices at directed distance $p$ from $(0, 0)$. -/
theorem ncard_diamondDistLayer_set {n p : ℕ} (hp : p < 2 ^ n) :
    {v : Vertex n | (diamondDigraph n).dist 0 v = p}.ncard = 2 * p + 1 := by
  rw [← diamondDistLayer_eq_set]
  exact ncard_diamondDistLayer hp

/-- The oriented diameter of $\overrightarrow{\mathcal{DT}}_n$ equals $2^n - 1$ for every
$n \in \mathbb{N}$. -/
theorem diam_diamondDigraph (n : ℕ) :
    (diamondDigraph n).diam = 2 ^ n - 1 := by
  have hsc := isStronglyConnected_diamondDigraph n
  apply le_antisymm
  · rw [hsc.diam_le_iff]
    intro u v
    rw [dist_diamondDigraph_eq_zero, dist_diamondDigraph]
    have h1 := (v - u).1.val_lt
    have h2 := (v - u).2.val_lt
    omega
  · let w : Vertex n := (((2 ^ n - 1 : ℕ) : ZMod (2 ^ n)), ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n)))
    have hlt : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
    have hdist : (diamondDigraph n).dist 0 w = 2 ^ n - 1 := by
      rw [dist_diamondDigraph]
      have hw : w.1.val = 2 ^ n - 1 := ZMod.val_natCast_of_lt hlt
      change max w.1.val w.1.val = 2 ^ n - 1
      rw [hw, max_self]
    rw [← hdist]
    exact hsc.dist_le_diam 0 w

/-- Closed-form expression for the oriented diameter of $\overrightarrow{\mathcal{DT}}_n$ in
terms of the vertex cardinality $N = |G_n| = 4^n$: $\vec{D}_n = \sqrt{N} - 1$. -/
theorem diam_diamondDigraph_real (n : ℕ) :
    ((diamondDigraph n).diam : ℝ) = Real.sqrt (Fintype.card (Vertex n)) - 1 := by
  rw [diam_diamondDigraph, sqrt_card_vertex, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]

/-- For every $n \in \mathbb{N}$, $\overrightarrow{\mathcal{DT}}_n$ has
$2 \cdot 2^n - 1$ antipodal vertices. -/
theorem ncard_diamondAntipodals (n : ℕ) :
    (diamondAntipodals n).ncard = 2 * 2 ^ n - 1 := by
  have hlt : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
  have heq : diamondAntipodals n = (diamondDigraph n).distLayer 0 (2 ^ n - 1) := by
    ext v
    rw [(isStronglyConnected_diamondDigraph n).mem_distLayer_iff_dist, mem_diamondAntipodals,
      diam_diamondDigraph]
  rw [heq, ncard_diamondDistLayer hlt]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- For $n = 0$, $\overrightarrow{\mathcal{DT}}_0$ has a single antipodal vertex $(0, 0)$. -/
theorem ncard_diamondAntipodals_zero : (diamondAntipodals 0).ncard = 1 := by
  rw [ncard_diamondAntipodals]
  norm_num

/-- Power-of-two form for the number of antipodal vertices in
$\overrightarrow{\mathcal{DT}}_n$: $\mathcal{N}_{\vec{D},n} = 2^{n+1} - 1$. -/
theorem ncard_diamondAntipodals_pow (n : ℕ) :
    (diamondAntipodals n).ncard = 2 ^ (n + 1) - 1 := by
  rw [ncard_diamondAntipodals, pow_succ']

/-- Closed-form expression for the number of antipodal vertices in
$\overrightarrow{\mathcal{DT}}_n$ in terms of $N = |G_n| = 4^n$:
$\mathcal{N}_{\vec{D},n} = 2 \sqrt{N} - 1$. -/
theorem ncard_diamondAntipodals_real (n : ℕ) :
    ((diamondAntipodals n).ncard : ℝ) = 2 * Real.sqrt (Fintype.card (Vertex n)) - 1 := by
  rw [ncard_diamondAntipodals, sqrt_card_vertex]
  have h1 : 1 ≤ 2 * 2 ^ n := by
    have := Nat.one_le_two_pow (n := n)
    omega
  rw [Nat.cast_sub h1]
  push_cast
  rfl

end Papers.arxiv_2205_00489
