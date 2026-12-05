module

/- Source paper attribution (adapted work):
   Adapted from: Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, "Euler numbers and diametral
   paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes", arXiv:2210.13849
   (staged preprint, 2022-10-25), https://arxiv.org/abs/2210.13849.
   Copyright (c) 2022 Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2210_13849.Defs

/-!
# Hypercube Geodesics, Downward-Closed Subgraphs, and Euler Numbers (`arXiv:2210.13849`)

Formalizes Sections 1 and 2.1 of Eğecioğlu, Saygı, and Saygı (*"Euler numbers and diametral paths
in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes"*, `arXiv:2210.13849`): diametral pairs,
`shortestPathCount`, downward-closed subgraphs of $Q_n$, `hypercubeGeodesicEquiv`,
`diametralWalkEquivPerm`, Hamming metrics and induced isomorphisms for $\Gamma_n$, $\Lambda_n$, and
$\mathcal{L}_n$, Section 2.1 Euler number identities, and `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2210_13849

open Finset Function SimpleGraph SimpleGraph.Walk

/-! ### 1. Diametral Pairs and Shortest-Path Counting -/

section DiametralAndShortestPath

variable {V W : Type*}

/-- On finite graphs, `G.Connected` implies `G.ediam ≠ ⊤`, simplifying `IsDiametralPair G s(u, v)`
to `G.Connected ∧ G.dist u v = G.diam`. -/
theorem isDiametralPair_mk_of_finite [Finite V] (G : SimpleGraph V) (u v : V) :
    IsDiametralPair G s(u, v) ↔ G.Connected ∧ G.dist u v = G.diam := by
  rw [isDiametralPair_mk]
  exact ⟨fun ⟨hc, _, hd⟩ ↦ ⟨hc, hd⟩,
    fun ⟨hc, hd⟩ ↦ let _ := hc.nonempty; ⟨hc, connected_iff_ediam_ne_top.mp hc, hd⟩⟩
private lemma iso_ediam_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    H.ediam = G.ediam := by
  rw [ediam_eq_iSup_iSup_edist, ediam_eq_iSup_iSup_edist, ← φ.surjective.iSup_comp]
  exact iSup_congr fun u ↦ by rw [← φ.surjective.iSup_comp]; exact iSup_congr fun v ↦ φ.edist_eq u v
/-- Graph isomorphisms preserve and reflect diametral pairs. -/
theorem iso_isDiametralPair_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (p : Sym2 V) : IsDiametralPair H (p.map φ) ↔ IsDiametralPair G p := by
  induction p using Sym2.ind with
  | _ u v => simp [φ.connected_iff, iso_ediam_eq φ, φ.dist_eq, φ.diam_eq]
/-- Shortest-path counting `shortestPathCount G u v` is symmetric in its endpoints. -/
theorem shortestPathCount_comm (G : SimpleGraph V) (u v : V) :
    shortestPathCount G u v = shortestPathCount G v u :=
  Nat.card_congr ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, hp.reverse⟩, fun ⟨p, hp⟩ ↦ ⟨p.reverse, hp.reverse⟩,
    fun ⟨p, _⟩ ↦ Subtype.ext p.reverse_reverse, fun ⟨p, _⟩ ↦ Subtype.ext p.reverse_reverse⟩
private lemma walk_map_eq_id {G : SimpleGraph V} {f : G →g G} (hf : f = Hom.id)
    {u v : V} (p : G.Walk u v) (hu : f u = u) (hv : f v = v) :
    (p.map f).copy hu hv = p := by subst hf; simp
private lemma walk_copy_copy_self {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (h1 : u = u') (h2 : v = v') (h3 : u' = u) (h4 : v' = v) :
    (p.copy h1 h2).copy h3 h4 = p := by subst h1; subst h2; rfl
/-- Graph isomorphisms preserve shortest-path counts. -/
theorem iso_shortestPathCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (u v : V) : shortestPathCount G u v = shortestPathCount H (φ u) (φ v) :=
  Nat.card_congr
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.map φ.toHom, hp.map_iso φ⟩
      invFun := fun ⟨q, hq⟩ ↦
        ⟨(q.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v),
          by rw [isGeodesic_iff, length_copy]; simpa using hq.map_iso φ.symm⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext <| by
        dsimp only; rw [SimpleGraph.Walk.map_map]
        exact walk_map_eq_id φ.symm_toHom_comp_toHom p _ _
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext <| by
        dsimp only; rw [map_copy, SimpleGraph.Walk.map_map]
        exact walk_map_eq_id φ.toHom_comp_symm_toHom q _ _ }
/-- Counting geodesics in `G.induce S` when induced distances match ambient distances in `G`. -/
theorem shortestPathCount_induce_eq_of_dist_eq (G : SimpleGraph V) (S : Set V)
    (u v : S) (hdist : (G.induce S).dist u v = G.dist u.1 v.1) :
    shortestPathCount (G.induce S) u v =
      Nat.card {q : G.Walk u.1 v.1 // q.IsGeodesic ∧ ∀ w ∈ q.support, w ∈ S} :=
  Nat.card_congr
    { toFun := fun ⟨p, hp⟩ ↦
        ⟨(p.map (Embedding.induce S).toHom).copy rfl rfl,
          by change (p.map (Embedding.induce S).toHom).length = G.dist u.1 v.1
             rw [length_map, ← hdist]; exact hp,
          fun w hw ↦ by
            obtain ⟨z, _, rfl⟩ := List.mem_map.mp (Walk.support_map _ p ▸ hw); exact z.2⟩
      invFun := fun ⟨q, hq_geo, hq_supp⟩ ↦
        ⟨(q.induce S hq_supp).copy rfl rfl, by
          rw [isGeodesic_iff, length_copy]
          exact ((length_map _ _).symm.trans (congrArg SimpleGraph.Walk.length
            (map_induce q hq_supp))).trans (hq_geo.trans hdist.symm)⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext <| by
        dsimp only; apply map_injective_of_injective (f := (Embedding.induce S).toHom)
          Subtype.val_injective
        rw [map_copy, map_induce]; exact walk_copy_copy_self _ _ _ _ _
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext <| by simp }
/-- Geodesic walks between `u` and `v` in `G` are in bijection with geodesic simple paths
`G.Path u v`. -/
theorem shortestPathCount_eq_card_path (G : SimpleGraph V) (u v : V) :
    shortestPathCount G u v = Nat.card {p : G.Path u v // p.1.IsGeodesic} :=
  Nat.card_congr ⟨fun ⟨p, hp⟩ ↦ ⟨⟨p, hp.isPath⟩, hp⟩, fun ⟨p, hp⟩ ↦ ⟨p.1, hp⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

end DiametralAndShortestPath

/-! ### 2. Downward-Closed Hypercube Induced Subgraphs and Geodesic Bijection -/

section DownwardClosedAndGeodesics

/-- Any nonempty downward-closed set of Boolean bitstrings contains the all-`false` string. -/
theorem IsDownwardClosedBoolSet.allFalse_mem {n : ℕ} {S : Set (Fin n → Bool)}
    (hS : IsDownwardClosedBoolSet S) (hne : S.Nonempty) : (fun _ : Fin n ↦ false) ∈ S :=
  let ⟨_, hx⟩ := hne; hS hx fun _ h ↦ Bool.noConfusion h
/-- Intersection of two downward-closed Boolean string sets is downward-closed. -/
theorem IsDownwardClosedBoolSet.inter {n : ℕ} {S T : Set (Fin n → Bool)}
    (hS : IsDownwardClosedBoolSet S) (hT : IsDownwardClosedBoolSet T) :
    IsDownwardClosedBoolSet (S ∩ T) :=
  fun _ ⟨hxS, hxT⟩ _ hy ↦ ⟨hS hxS hy, hT hxT hy⟩
private lemma exists_downward_walk {n : ℕ} :
    ∀ (k : ℕ) (x y : Fin n → Bool),
      (∀ i, y i = true → x i = true) → hammingDist x y = k →
      ∃ p : (hypercubeGraph n).Walk x y,
        p.length = k ∧ ∀ z ∈ p.support, ∀ i, z i = true → x i = true
  | 0, x, y, _, hk => by
    obtain rfl := hammingDist_eq_zero.mp hk
    exact ⟨.nil, rfl, fun z hz _ h ↦ by simp_all⟩
  | k + 1, x, y, hle, hk => by
    obtain ⟨i, hne⟩ := Function.ne_iff.mp (hammingDist_pos.mp (by omega : 0 < hammingDist x y))
    have hxi : x i = true := by cases hx : x i <;> cases hy : y i <;> simp_all
    have hyi : y i = false := by cases hy : y i <;> simp_all
    let x' : Fin n → Bool := Function.update x i false
    have hfilter : (Finset.univ.filter fun j ↦ x' j ≠ y j) =
        (Finset.univ.filter fun j ↦ x j ≠ y j).erase i := by
      ext j; by_cases hji : j = i <;> simp [x', hji, hyi]
    have hcard := Finset.card_erase_add_one
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩ : i ∈ Finset.univ.filter fun j ↦ x j ≠ y j)
    obtain ⟨p', hp'_len, hp'_supp⟩ := exists_downward_walk k x' y
      (fun j hj ↦ by by_cases hji : j = i <;> simp_all [x'])
      (by rw [hammingDist, hfilter]; rw [hammingDist] at hk; omega)
    refine ⟨.cons (adj_hypercubeGraph_update x i (by rw [hxi]; decide)) p',
      by simp [hp'_len], fun z hz j hzj ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hzj
    · have hxj' := hp'_supp z hz' j hzj; by_cases hji : j = i <;> simp_all [x']
private lemma hammingDist_add_and_eq {n : ℕ} (u v : Fin n → Bool) :
    hammingDist u (fun i ↦ u i && v i) + hammingDist v (fun i ↦ u i && v i) =
      hammingDist u v := by
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ u i ≠ (u i && v i))
      (Finset.univ.filter fun i ↦ v i ≠ (u i && v i)) :=
    Finset.disjoint_left.mpr fun i hA hB ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
      cases hui : u i <;> cases hvi : v i <;> simp_all
  have hunion : (Finset.univ.filter fun i ↦ u i ≠ (u i && v i)) ∪
      (Finset.univ.filter fun i ↦ v i ≠ (u i && v i)) = Finset.univ.filter fun i ↦ u i ≠ v i := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hui : u i <;> cases hvi : v i <;> simp
  rw [hammingDist, hammingDist, hammingDist, ← Finset.card_union_of_disjoint hdisj, hunion]
private lemma walk_length_induce {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V} (q : G.Walk u v) (hq : ∀ x ∈ q.support, x ∈ S), (q.induce S hq).length = q.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ p, hq => by simp [walk_length_induce S p (by simp_all)]
private lemma exists_walk_induce_downwardClosed {n : ℕ} {S : Set (Fin n → Bool)}
    (hS : IsDownwardClosedBoolSet S) (u v : S) :
    ∃ p : ((hypercubeGraph n).induce S).Walk u v, p.length = hammingDist u.1 v.1 := by
  let w : Fin n → Bool := fun i ↦ u.1 i && v.1 i
  obtain ⟨p₁, hp₁, hs₁⟩ := exists_downward_walk (hammingDist u.1 w) u.1 w
    (fun i hi ↦ by cases hui : u.1 i <;> cases hvi : v.1 i <;> simp_all [w]) rfl
  obtain ⟨p₂, hp₂, hs₂⟩ := exists_downward_walk (hammingDist v.1 w) v.1 w
    (fun i hi ↦ by cases hui : u.1 i <;> cases hvi : v.1 i <;> simp_all [w]) rfl
  have hsupp : ∀ z ∈ (p₁.append p₂.reverse).support, z ∈ S := fun z hz ↦ by
    rw [mem_support_append_iff] at hz; rcases hz with h | h
    · exact hS u.2 (hs₁ z h)
    · rw [support_reverse, List.mem_reverse] at h; exact hS v.2 (hs₂ z h)
  exact ⟨((p₁.append p₂.reverse).induce S hsupp).copy rfl rfl, by
    rw [length_copy, walk_length_induce, length_append, length_reverse, hp₁, hp₂]
    exact hammingDist_add_and_eq u.1 v.1⟩
/-- Any two vertices in a downward-closed induced subgraph of `hypercubeGraph n` are reachable. -/
theorem reachable_induce_hypercubeGraph_of_downwardClosed {n : ℕ} {S : Set (Fin n → Bool)}
    (hS : IsDownwardClosedBoolSet S) (u v : S) : ((hypercubeGraph n).induce S).Reachable u v :=
  let ⟨p, _⟩ := exists_walk_induce_downwardClosed hS u v; ⟨p⟩
/-- Any nonempty downward-closed induced subgraph of `hypercubeGraph n` is connected. -/
theorem connected_induce_hypercubeGraph_of_downwardClosed {n : ℕ} {S : Set (Fin n → Bool)}
    (hS : IsDownwardClosedBoolSet S) (hne : S.Nonempty) :
    ((hypercubeGraph n).induce S).Connected :=
  let _ := hne.to_subtype; ⟨fun u v ↦ reachable_induce_hypercubeGraph_of_downwardClosed hS u v⟩
/-- Distance in a downward-closed induced subgraph of `hypercubeGraph n` equals Hamming distance. -/
theorem dist_induce_hypercubeGraph_of_downwardClosed {n : ℕ} {S : Set (Fin n → Bool)}
    (hS : IsDownwardClosedBoolSet S) (u v : S) :
    ((hypercubeGraph n).induce S).dist u v = hammingDist u.1 v.1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_walk_induce_downwardClosed hS u v; exact (dist_le p).trans_eq hp
  · obtain ⟨p, hp⟩ :=
      (reachable_induce_hypercubeGraph_of_downwardClosed hS u v).exists_walk_length_eq_dist
    have hmap : (hypercubeGraph n).dist u.1 v.1 ≤
        (p.map (Embedding.induce S).toHom).length := dist_le _
    rwa [length_map, hp, dist_hypercubeGraph] at hmap
private lemma geodesicStepVec_apply_of_ne {n : ℕ} {x y : Fin n → Bool}
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y)) (t : ℕ) {j : Fin n}
    (hj : x j ≠ y j) :
    geodesicStepVec x y σ t j = if (σ ⟨j, hj⟩).val < t then y j else x j := by
  simp [geodesicStepVec_def, hj]
private lemma σ_val_symm {n : ℕ} {x y : Fin n → Bool}
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y)) (r : Fin (hammingDist x y)) :
    (σ ⟨(σ.symm r).1, (σ.symm r).2⟩).val = r.val := by
  rw [show (⟨(σ.symm r).1, (σ.symm r).2⟩ : {i : Fin n // x i ≠ y i}) = σ.symm r from rfl]; simp
/-- One step of `geodesicStepVec` updates only the coordinate `σ.symm ⟨t, ht⟩` to `y`. -/
theorem geodesicStepVec_succ {n : ℕ} (x y : Fin n → Bool)
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y)) {t : ℕ} (ht : t < hammingDist x y) :
    geodesicStepVec x y σ (t + 1) =
      Function.update (geodesicStepVec x y σ t) (σ.symm ⟨t, ht⟩).1 (y (σ.symm ⟨t, ht⟩).1) := by
  funext j; let i₀ : {i : Fin n // x i ≠ y i} := σ.symm ⟨t, ht⟩
  by_cases hj : j = i₀.1
  · subst hj; rw [geodesicStepVec_apply_of_ne σ (t + 1) i₀.2, σ_val_symm σ ⟨t, ht⟩]
    dsimp only [i₀]; simp
  · simp only [i₀, Function.update_of_ne hj]
    by_cases hdiff : x j ≠ y j
    · have hne_sub : (⟨j, hdiff⟩ : {i : Fin n // x i ≠ y i}) ≠ i₀ :=
        fun h ↦ hj (congrArg Subtype.val h)
      have hne_val : (σ ⟨j, hdiff⟩).val ≠ t := fun h ↦
        hne_sub (σ.injective (Fin.ext (by simp [i₀, h])))
      simp [geodesicStepVec_def, hdiff,
        (by omega : (σ ⟨j, hdiff⟩).val < t + 1 ↔ (σ ⟨j, hdiff⟩).val < t)]
    · simp [geodesicStepVec_def, hdiff]
/-- Consecutive step vectors `geodesicStepVec x y σ r` and `r + 1` are adjacent in $Q_n$. -/
theorem adj_geodesicStepVec_succ {n : ℕ} (x y : Fin n → Bool)
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y)) (r : Fin (hammingDist x y)) :
    (hypercubeGraph n).Adj (geodesicStepVec x y σ r.val) (geodesicStepVec x y σ (r.val + 1)) := by
  rw [geodesicStepVec_succ x y σ r.isLt]
  refine adj_hypercubeGraph_update _ (σ.symm ⟨r.val, r.isLt⟩).1 ?_
  have hdiff : x (σ.symm r).1 ≠ y (σ.symm r).1 := (σ.symm r).2
  simp only [Fin.eta]
  rw [geodesicStepVec_apply_of_ne σ r.val hdiff, σ_val_symm σ r]; simp [hdiff.symm]
private lemma walk_getVert_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') (t : ℕ) :
    (p.copy hu hv).getVert t = p.getVert t := by subst hu hv; rfl
private lemma walk_eq_of_length_eq_of_getVert_eq {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p q : G.Walk u v), p.length = q.length →
      (∀ t ≤ p.length, p.getVert t = q.getVert t) → p = q
  | u, _, .nil, q, hlen, _ => by cases q with | nil => rfl | cons _ _ => simp at hlen
  | u, v, .cons (v := w₁) h₁ p', q, hlen, hget => by
    cases q with
    | nil => simp at hlen
    | cons h₂ q' =>
      rename_i w₂; obtain rfl : w₁ = w₂ := by simpa using hget 1 (by simp)
      rw [walk_eq_of_length_eq_of_getVert_eq p' q' (by simpa using hlen)
        fun t ht ↦ by simpa using hget (t + 1) (by simp [ht])]
private lemma getVert_const_of_no_flip {n : ℕ} {x y : Fin n → Bool}
    (p : (hypercubeGraph n).Walk x y) (c : Fin (hammingDist x y) → Fin n)
    (hc : ∀ r j, p.getVert r.val j ≠ p.getVert (r.val + 1) j → j = c r)
    {j : Fin n} : ∀ {a b : ℕ}, a ≤ b → b ≤ hammingDist x y →
      (∀ r : Fin (hammingDist x y), a ≤ r.val → r.val < b → c r ≠ j) →
      p.getVert a j = p.getVert b j
  | a, b, hab, hb, hno => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => rfl
    | succ d ih =>
      have hk : a + d < hammingDist x y := by omega
      have hstep : p.getVert (a + d) j = p.getVert (a + d + 1) j := by_contra fun hdiff ↦
        (by apply hno ⟨a + d, hk⟩ <;> dsimp only <;> omega : c ⟨a + d, hk⟩ ≠ j)
          (hc ⟨a + d, hk⟩ j hdiff).symm
      rw [ih (by omega) (by omega) fun r hr1 hr2 ↦ hno r hr1 (by omega), hstep, add_assoc]
private lemma image_flip_eq_filter_and_inj {n : ℕ} {x y : Fin n → Bool}
    (p : (hypercubeGraph n).Walk x y) (hp : p.IsGeodesic)
    (c : Fin (hammingDist x y) → Fin n)
    (hc : ∀ r j, p.getVert r.val j ≠ p.getVert (r.val + 1) j → j = c r) :
    Finset.univ.image c = (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) ∧
      Function.Injective c := by
  have hsub : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) ⊆ Finset.univ.image c := by
    intro i hi; by_contra hnot
    have heq := getVert_const_of_no_flip p c hc (Nat.zero_le _) le_rfl fun r _ _ heq ↦
      hnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, heq⟩)
    rw [getVert_zero, ← (by rw [isGeodesic_iff.mp hp, dist_hypercubeGraph] :
      p.length = hammingDist x y), getVert_length] at heq; exact (Finset.mem_filter.mp hi).2 heq
  have heq_img := (Finset.eq_of_subset_of_card_le hsub
    (Finset.card_image_le.trans_eq (Finset.card_fin _))).symm
  have hinj := Finset.card_image_iff.mp (by rw [heq_img, Finset.card_fin]; rfl)
  exact ⟨heq_img, fun r₁ r₂ h ↦ hinj (Finset.mem_univ r₁) (Finset.mem_univ r₂) h⟩
private lemma geodesic_step_adj {n : ℕ} {x y : Fin n → Bool}
    (p : (hypercubeGraph n).Walk x y) (hp : p.IsGeodesic) (r : Fin (hammingDist x y)) :
    (hypercubeGraph n).Adj (p.getVert r.val) (p.getVert (r.val + 1)) :=
  p.adj_getVert_succ (lt_of_lt_of_eq r.isLt
    ((dist_hypercubeGraph (n := n) (x := x) (y := y)).symm.trans (isGeodesic_iff.mp hp).symm))
private noncomputable def flipAt {n : ℕ} {x y : Fin n → Bool}
    (p : (hypercubeGraph n).Walk x y) (hp : p.IsGeodesic) (r : Fin (hammingDist x y)) : Fin n :=
  (hypercubeGraph_adj_iff_existsUnique.mp (geodesic_step_adj p hp r)).choose
private lemma flipAt_spec {n : ℕ} {x y : Fin n → Bool}
    (p : (hypercubeGraph n).Walk x y) (hp : p.IsGeodesic) (r : Fin (hammingDist x y)) :
    ∀ j, p.getVert r.val j ≠ p.getVert (r.val + 1) j → j = flipAt p hp r :=
  (hypercubeGraph_adj_iff_existsUnique.mp (geodesic_step_adj p hp r)).choose_spec.2
private theorem flip_mem_diffCoords_aux {n : ℕ} {x y : Fin n → Bool}
    (p : (hypercubeGraph n).Walk x y) (hp : p.IsGeodesic) (r : Fin (hammingDist x y)) :
    x (flipAt p hp r) ≠ y (flipAt p hp r) := by
  have hmem : flipAt p hp r ∈ (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) :=
    (image_flip_eq_filter_and_inj p hp (flipAt p hp) (flipAt_spec p hp)).1 ▸
      Finset.mem_image_of_mem _ (Finset.mem_univ r)
  exact (Finset.mem_filter.mp hmem).2
private lemma geodesic_walk_left_inv {n : ℕ} {x y : Fin n → Bool}
    (p : {p : (hypercubeGraph n).Walk x y // p.IsGeodesic})
    (e : Fin (hammingDist x y) ≃ {i : Fin n // x i ≠ y i})
    (he : ∀ r, (e r).1 = flipAt p.1 p.2 r)
    (q : (hypercubeGraph n).Walk x y) (hlen_q : q.length = hammingDist x y)
    (hget_q : ∀ t ≤ hammingDist x y, q.getVert t = geodesicStepVec x y e.symm t) :
    q = p.1 := by
  have himg := image_flip_eq_filter_and_inj p.1 p.2 (flipAt p.1 p.2) (flipAt_spec p.1 p.2)
  have hlen : p.1.length = hammingDist x y := by rw [isGeodesic_iff.mp p.2, dist_hypercubeGraph]
  refine walk_eq_of_length_eq_of_getVert_eq q p.1 (hlen_q.trans hlen.symm) fun t ht ↦ ?_
  rw [hlen_q] at ht; rw [hget_q t ht]; funext j
  by_cases hj : x j ≠ y j
  · have hr₀ : flipAt p.1 p.2 (e.symm ⟨j, hj⟩) = j :=
      (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩))
    have hno : ∀ r : Fin (hammingDist x y), flipAt p.1 p.2 r = j → r.val = (e.symm ⟨j, hj⟩).val :=
      fun r h ↦ congrArg Fin.val (himg.2 (h.trans hr₀.symm))
    rw [geodesicStepVec_apply_of_ne e.symm t hj]; split_ifs
    · rw [getVert_const_of_no_flip p.1 _ (flipAt_spec p.1 p.2) ht le_rfl
        fun r _ _ h ↦ by have := hno r h; omega, ← hlen, getVert_length]
    · rw [← getVert_const_of_no_flip p.1 _ (flipAt_spec p.1 p.2) (Nat.zero_le t) ht
        fun r _ _ h ↦ by have := hno r h; omega, getVert_zero]
  · rw [← getVert_const_of_no_flip p.1 _ (flipAt_spec p.1 p.2) (Nat.zero_le t) ht
      (fun r _ _ h ↦ by
        have hmem : j ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i) :=
          himg.1 ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, h⟩
        exact hj (Finset.mem_filter.mp hmem).2), getVert_zero]
    simp [geodesicStepVec_def, hj]
private lemma geodesic_walk_right_inv {n : ℕ} {x y : Fin n → Bool}
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y))
    (q : (hypercubeGraph n).Walk x y) (hq : q.IsGeodesic)
    (hget : ∀ t ≤ hammingDist x y, q.getVert t = geodesicStepVec x y σ t)
    (r : Fin (hammingDist x y)) :
    (hypercubeGraph_adj_iff_existsUnique.mp (geodesic_step_adj q hq r)).choose =
      (σ.symm r).1 := by
  have hne : q.getVert r.val (σ.symm r).1 ≠ q.getVert (r.val + 1) (σ.symm r).1 := by
    rw [hget r.val r.isLt.le, hget (r.val + 1) r.isLt, geodesicStepVec_succ x y σ r.isLt]
    simp only [Fin.eta]; rw [geodesicStepVec_apply_of_ne σ r.val (σ.symm r).2,
      Function.update_self, σ_val_symm σ r]; simp [(σ.symm r).2]
  exact ((hypercubeGraph_adj_iff_existsUnique.mp
    (geodesic_step_adj q hq r)).choose_spec.2 (σ.symm r).1 hne).symm
/-- Bijection between geodesic walks in $Q_n$ and orderings of differing coordinates. -/
noncomputable def hypercubeGeodesicEquiv {n : ℕ} (x y : Fin n → Bool) :
    {p : (hypercubeGraph n).Walk x y // p.IsGeodesic} ≃
      ({i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y)) where
  toFun p :=
    (Equiv.ofBijective (fun r : Fin (hammingDist x y) ↦
      ⟨(hypercubeGraph_adj_iff_existsUnique.mp (p.1.adj_getVert_succ (lt_of_lt_of_eq r.isLt
        ((dist_hypercubeGraph (n := n) (x := x) (y := y)).symm.trans
          (isGeodesic_iff.mp p.2).symm)))).choose,
        by exact flip_mem_diffCoords_aux p.1 p.2 r⟩)
      (by
        have himg := image_flip_eq_filter_and_inj p.1 p.2 (flipAt p.1 p.2) (flipAt_spec p.1 p.2)
        refine ⟨fun _ _ h ↦ himg.2 (congrArg Subtype.val h), fun ⟨i, hi⟩ ↦ ?_⟩
        obtain ⟨r, -, hr⟩ := Finset.mem_image.mp
          (himg.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        exact ⟨r, Subtype.ext hr⟩)).symm
  invFun σ :=
    ⟨(walkOfStepSeq (fun r : Fin (hammingDist x y + 1) ↦ geodesicStepVec x y σ r.val)
        (fun r ↦ adj_geodesicStepVec_succ x y σ r)).copy
      ((congrArg (geodesicStepVec x y σ) (Fin.val_zero _)).trans (geodesicStepVec_zero x y σ))
      ((congrArg (geodesicStepVec x y σ) (Fin.val_last _)).trans
        (geodesicStepVec_hammingDist x y σ)),
      by rw [isGeodesic_iff, length_copy, length_walkOfStepSeq, dist_hypercubeGraph]⟩
  left_inv p := by
    exact Subtype.ext (geodesic_walk_left_inv p _ (fun _ ↦ rfl) _
      (by rw [length_copy, length_walkOfStepSeq])
      (fun t ht ↦ by rw [walk_getVert_copy, getVert_walkOfStepSeq _ _ t ht]))
  right_inv σ := by
    apply Equiv.symm_bijective.injective; apply Equiv.ext; intro r; apply Subtype.ext
    dsimp only; simp only [Equiv.symm_symm, Equiv.ofBijective_apply]
    exact geodesic_walk_right_inv σ _
      (by rw [isGeodesic_iff, length_copy, length_walkOfStepSeq, dist_hypercubeGraph])
      (fun t ht ↦ by rw [walk_getVert_copy, getVert_walkOfStepSeq _ _ t ht]) r
/-- The `t`-th vertex along `(hypercubeGeodesicEquiv x y).symm σ` is `geodesicStepVec x y σ t`. -/
theorem getVert_hypercubeGeodesicEquiv_symm {n : ℕ} {x y : Fin n → Bool}
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y)) {t : ℕ}
    (ht : t ≤ hammingDist x y) :
    ((hypercubeGeodesicEquiv x y).symm σ).1.getVert t = geodesicStepVec x y σ t := by
  dsimp only [hypercubeGeodesicEquiv]
  rw [Equiv.coe_fn_symm_mk, walk_getVert_copy, getVert_walkOfStepSeq _ _ t ht]
/-- The `t`-th vertex along a geodesic `p` in $Q_n$ is
`geodesicStepVec x y (hypercubeGeodesicEquiv x y p) t`. -/
theorem getVert_eq_geodesicStepVec {n : ℕ} {x y : Fin n → Bool}
    (p : {p : (hypercubeGraph n).Walk x y // p.IsGeodesic}) {t : ℕ}
    (ht : t ≤ hammingDist x y) :
    p.1.getVert t = geodesicStepVec x y (hypercubeGeodesicEquiv x y p) t := by
  simpa using getVert_hypercubeGeodesicEquiv_symm (hypercubeGeodesicEquiv x y p) ht
/-- **Crossing criterion**: when `i` flips `false → true` and `j` flips `true → false`,
`geodesicStepVec x y σ` visits a vertex with `i = j = true` iff `σ ⟨i, hi⟩ < σ ⟨j, hj⟩`. -/
theorem geodesicStepVec_both_true_iff {n : ℕ} {x y : Fin n → Bool}
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y))
    {i j : Fin n} (hi : x i ≠ y i) (hj : x j ≠ y j) (hxi : x i = false) (hxj : x j = true) :
    (∃ t ≤ hammingDist x y,
        geodesicStepVec x y σ t i = true ∧ geodesicStepVec x y σ t j = true) ↔
      σ ⟨i, hi⟩ < σ ⟨j, hj⟩ := by
  have hyi : y i = true := by cases h : y i <;> simp_all
  have hyj : y j = false := by cases h : y j <;> simp_all
  have hstep_i : ∀ t, geodesicStepVec x y σ t i = true ↔ (σ ⟨i, hi⟩).val < t :=
    fun t ↦ by simp [geodesicStepVec_def, hxi, hyi]
  have hstep_j : ∀ t, geodesicStepVec x y σ t j = true ↔ t ≤ (σ ⟨j, hj⟩).val := fun t ↦ by
    rw [geodesicStepVec_apply_of_ne σ t hj, hxj, hyj]
    by_cases hlt : (σ ⟨j, hj⟩).val < t <;> [simp [hlt]; (simp [hlt]; omega)]
  exact ⟨fun ⟨t, _, hti, htj⟩ ↦ Fin.mk_lt_mk.mp (by
    have := (hstep_i t).mp hti; have := (hstep_j t).mp htj; exact Nat.lt_of_lt_of_le ‹_› ‹_›),
    fun hlt ↦ ⟨(σ ⟨j, hj⟩).val, (σ ⟨j, hj⟩).isLt.le, (hstep_i _).mpr hlt, (hstep_j _).mpr le_rfl⟩⟩
/-- **Non-crossing criterion**: no vertex along `geodesicStepVec x y σ` has `i = j = true` iff
`σ ⟨j, hj⟩ < σ ⟨i, hi⟩`. -/
theorem forall_not_geodesicStepVec_both_true_iff {n : ℕ} {x y : Fin n → Bool}
    (σ : {i : Fin n // x i ≠ y i} ≃ Fin (hammingDist x y))
    {i j : Fin n} (hi : x i ≠ y i) (hj : x j ≠ y j) (hxi : x i = false) (hxj : x j = true) :
    (∀ t ≤ hammingDist x y,
        ¬ (geodesicStepVec x y σ t i = true ∧ geodesicStepVec x y σ t j = true)) ↔
      σ ⟨j, hj⟩ < σ ⟨i, hi⟩ := by
  have hne_σ : σ ⟨i, hi⟩ ≠ σ ⟨j, hj⟩ := fun heq ↦
    (by rintro rfl; simp_all : i ≠ j) (congrArg Subtype.val (σ.injective heq))
  have h := geodesicStepVec_both_true_iff σ hi hj hxi hxj
  refine ⟨fun hall ↦ ?_, fun hlt t ht hboth ↦ lt_asymm hlt (h.mp ⟨t, ht, hboth⟩)⟩
  rcases lt_or_eq_of_le (not_lt.mp fun hlt ↦ let ⟨t, ht, hb⟩ := h.mpr hlt; hall t ht hb) with
    hlt | heq
  · exact hlt
  · exact absurd heq.symm hne_σ
/-- Explicit bijection between diametral walks in $Q_n$ and `Equiv.Perm (Fin n)`. -/
noncomputable def diametralWalkEquivPerm {n : ℕ} {u v : Fin n → Bool}
    (h : IsDiametralPair (hypercubeGraph n) s(u, v)) :
    {p : (hypercubeGraph n).Walk u v // p.IsGeodesic} ≃ Equiv.Perm (Fin n) :=
  let hd' : hammingDist u v = n := by
    have hd : (hypercubeGraph n).dist u v = (hypercubeGraph n).diam := h.2.2
    rwa [diam_hypercubeGraph, dist_hypercubeGraph] at hd
  let hdiff : ∀ i : Fin n, u i ≠ v i := fun i ↦ by
    have hsub : Finset.univ.filter (fun j : Fin n ↦ u j ≠ v j) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact hd'.ge)
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ u j ≠ v j) := by
      rw [hsub]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2
  (hypercubeGeodesicEquiv u v).trans
    (Equiv.equivCongr (Equiv.subtypeUnivEquiv hdiff) (finCongr hd'))
/-- Between any diametral pair `s(u, v)` in $Q_n$, the number of shortest paths equals `n!`. -/
theorem shortestPathCount_hypercubeGraph_of_isDiametralPair {n : ℕ} {u v : Fin n → Bool}
    (h : IsDiametralPair (hypercubeGraph n) s(u, v)) :
    shortestPathCount (hypercubeGraph n) u v = n.factorial := by
  have hcard := Nat.card_congr (diametralWalkEquivPerm h)
  rw [shortestPathCount_def, hcard, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
/-- Between any two vertices `u` and `v` at distance `diam` in $Q_n$, `shortestPathCount` is `n!`.
-/
theorem shortestPathCount_hypercubeGraph_eq_factorial {n : ℕ} {u v : Fin n → Bool}
    (hd : (hypercubeGraph n).dist u v = (hypercubeGraph n).diam) :
    shortestPathCount (hypercubeGraph n) u v = n.factorial :=
  shortestPathCount_hypercubeGraph_of_isDiametralPair
    ((isDiametralPair_mk_of_finite (hypercubeGraph n) u v).mpr ⟨connected_hypercubeGraph n, hd⟩)
/-- The diameter of the $n$-dimensional hypercube $Q_n$ is `n`. -/
theorem hypercubeGraph_diam (n : ℕ) : (hypercubeGraph n).diam = n :=
  diam_hypercubeGraph n
/-- Every vertex `u` in $Q_n$ has a unique antipodal vertex `v` at distance `n`. -/
theorem existsUnique_antipode_hypercubeGraph {n : ℕ} (u : Fin n → Bool) :
    ∃! v : Fin n → Bool, (hypercubeGraph n).dist u v = n :=
  ⟨cubeAntipode u, (dist_hypercubeGraph_eq_self_iff_eq_cubeAntipode u _).mpr rfl,
    fun _ hv ↦ (dist_hypercubeGraph_eq_self_iff_eq_cubeAntipode u _).mp hv⟩
/-- For a downward-closed subset `S : Set (Fin n → Bool)`, `shortestPathCount` in
`(hypercubeGraph n).induce S` counts orderings `σ` whose step vectors all lie in `S`. -/
theorem shortestPathCount_induce_hypercubeGraph_eq_card {n : ℕ} {S : Set (Fin n → Bool)}
    (hS : IsDownwardClosedBoolSet S) (u v : S) :
    shortestPathCount ((hypercubeGraph n).induce S) u v =
      Nat.card {σ : {i : Fin n // u.1 i ≠ v.1 i} ≃ Fin (hammingDist u.1 v.1) //
        ∀ t ≤ hammingDist u.1 v.1, geodesicStepVec u.1 v.1 σ t ∈ S} := by
  rw [shortestPathCount_induce_eq_of_dist_eq (hypercubeGraph n) S u v
    (by rw [dist_induce_hypercubeGraph_of_downwardClosed hS, dist_hypercubeGraph])]
  refine Nat.card_congr
    { toFun := fun ⟨q, hq_geo, hq_supp⟩ ↦
        ⟨hypercubeGeodesicEquiv u.1 v.1 ⟨q, hq_geo⟩, fun t ht ↦ by
          rw [← getVert_eq_geodesicStepVec ⟨q, hq_geo⟩ ht]
          exact hq_supp _ (q.getVert_mem_support t)⟩
      invFun := fun ⟨σ, hσ⟩ ↦
        ⟨((hypercubeGeodesicEquiv u.1 v.1).symm σ).1, ((hypercubeGeodesicEquiv u.1 v.1).symm σ).2,
          fun w hw ↦ by
            set q := ((hypercubeGeodesicEquiv u.1 v.1).symm σ).1
            have hlen : q.length = hammingDist u.1 v.1 := by
              rw [isGeodesic_iff.mp ((hypercubeGeodesicEquiv u.1 v.1).symm σ).2,
                dist_hypercubeGraph]
            obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hw
            have ht_le : t ≤ hammingDist u.1 v.1 := by have := q.length_support; omega
            rw [← hget, ← getVert_eq_support_getElem q (by omega)]
            exact getVert_hypercubeGeodesicEquiv_symm σ ht_le ▸ hσ t ht_le⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }

end DownwardClosedAndGeodesics

/-! ### 3. Cube Families and Induced-Subgraph Isomorphisms -/

section CubeFamilies

/-- Shortest-path distance in `SimpleGraph.fibonacciCube n` equals Hamming distance. -/
@[simp, grind =] theorem dist_fibonacciCube_eq_hammingDist (n : ℕ)
    (u v : {x : Fin n → Bool // IsFibonacciString x}) :
    (fibonacciCube n).dist u v = hammingDist u.1 v.1 := by
  rw [dist_fibonacciCube, dist_hypercubeGraph]
/-- Shortest-path distance in `SimpleGraph.lucasCube n` equals Hamming distance. -/
@[simp, grind =] theorem dist_lucasCube_eq_hammingDist (n : ℕ)
    (u v : {x : Fin n → Bool // IsLucasString x}) :
    (lucasCube n).dist u v = hammingDist u.1 v.1 := by
  rw [dist_lucasCube, dist_hypercubeGraph]
/-- The set `{x : Fin n → Bool | IsAlternateLucasString x}` is downward-closed for every `n`. -/
theorem isDownwardClosedBoolSet_isAlternateLucasString (n : ℕ) :
    IsDownwardClosedBoolSet {x : Fin n → Bool | IsAlternateLucasString x} := by
  intro x hx y hy
  rw [Set.mem_ofPred_eq, isAlternateLucasString_iff, SimpleGraph.isFibonacciString_iff] at hx ⊢
  exact ⟨fun i hi hboth ↦ hx.1 i hi ⟨hy _ hboth.1, hy _ hboth.2⟩,
    fun hn hboth ↦ hx.2 hn ⟨hy _ hboth.1, hy _ hboth.2⟩⟩
/-- `{x : Fin n → Bool | IsAlternateLucasString x}` is nonempty for every `n`. -/
theorem nonempty_isAlternateLucasString (n : ℕ) :
    {x : Fin n → Bool | IsAlternateLucasString x}.Nonempty :=
  ⟨fun _ ↦ false, ⟨IsFibonacciString.allFalse n, fun _ h ↦ Bool.noConfusion h.1⟩⟩
/-- Every Alternate Lucas cube `altLucasCube n` is connected. -/
theorem connected_altLucasCube (n : ℕ) : (altLucasCube n).Connected :=
  connected_induce_hypercubeGraph_of_downwardClosed
    (isDownwardClosedBoolSet_isAlternateLucasString n) (nonempty_isAlternateLucasString n)
/-- Shortest-path distance in `altLucasCube n` equals Hamming distance. -/
@[simp, grind =] theorem dist_altLucasCube (n : ℕ)
    (u v : {x : Fin n → Bool // IsAlternateLucasString x}) :
    (altLucasCube n).dist u v = hammingDist u.1 v.1 :=
  dist_induce_hypercubeGraph_of_downwardClosed
    (isDownwardClosedBoolSet_isAlternateLucasString n) u v
/-- Canonical isomorphism between `SimpleGraph.lucasCube n` and an induced subgraph of
`fibonacciCube n`. -/
def lucasCubeIsoInduceFibonacciCube (n : ℕ) :
    lucasCube n ≃g (fibonacciCube n).induce {x | IsLucasString x.1} where
  toFun x := ⟨⟨x.1, x.2.isFibonacciString⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl
/-- Evaluation of `lucasCubeIsoInduceFibonacciCube`. -/
@[simp, grind =] theorem lucasCubeIsoInduceFibonacciCube_apply (n : ℕ)
    (x : {x : Fin n → Bool // IsLucasString x}) :
    lucasCubeIsoInduceFibonacciCube n x = ⟨⟨x.1, x.2.isFibonacciString⟩, x.2⟩ := rfl
/-- Evaluation of `(lucasCubeIsoInduceFibonacciCube n).symm`. -/
@[simp, grind =] theorem lucasCubeIsoInduceFibonacciCube_symm_apply (n : ℕ)
    (y : {x : {x : Fin n → Bool // IsFibonacciString x} | IsLucasString x.1}) :
    (lucasCubeIsoInduceFibonacciCube n).symm y = ⟨y.1.1, y.2⟩ := rfl
/-- Canonical isomorphism between `altLucasCube n` and an induced subgraph of
`fibonacciCube n`. -/
def altLucasCubeIsoInduceFibonacciCube (n : ℕ) :
    altLucasCube n ≃g (fibonacciCube n).induce {x | IsAlternateLucasString x.1} where
  toFun x := ⟨⟨x.1, x.2.isFibonacciString⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl
/-- Evaluation of `altLucasCubeIsoInduceFibonacciCube`. -/
@[simp, grind =] theorem altLucasCubeIsoInduceFibonacciCube_apply (n : ℕ)
    (x : {x : Fin n → Bool // IsAlternateLucasString x}) :
    altLucasCubeIsoInduceFibonacciCube n x = ⟨⟨x.1, x.2.isFibonacciString⟩, x.2⟩ := rfl
/-- Evaluation of `(altLucasCubeIsoInduceFibonacciCube n).symm`. -/
@[simp, grind =] theorem altLucasCubeIsoInduceFibonacciCube_symm_apply (n : ℕ)
    (y : {x : {x : Fin n → Bool // IsFibonacciString x} | IsAlternateLucasString x.1}) :
    (altLucasCubeIsoInduceFibonacciCube n).symm y = ⟨y.1.1, y.2⟩ := rfl

end CubeFamilies

/-! ### 4. Euler Numbers and Alternating Permutations (Section 2.1) -/

section EulerNumbers

/-- The number of down-up permutations of `Fin n` equals `Nat.eulerZigzag n`. -/
theorem card_downUpPerms_eq_eulerZigzag (n : ℕ) :
    (Equiv.Perm.downUpPerms n).card = Nat.eulerZigzag n := by
  rw [Equiv.Perm.card_downUpPerms_eq_card_upDownPerms, Nat.eulerZigzag_def]
/-- The number of up-down permutations of `Fin n` equals `Nat.eulerZigzag n`. -/
theorem card_upDownPerms_eq_eulerZigzag (n : ℕ) :
    (Equiv.Perm.upDownPerms n).card = Nat.eulerZigzag n := rfl
/-- **André's recurrence**: $2 E_{n+1} = \sum_{k=0}^n \binom{n}{k} E_k E_{n-k}$ for $n \ge 1$. -/
theorem andre_recurrence {n : ℕ} (hn : 1 ≤ n) :
    2 * Nat.eulerZigzag (n + 1) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * Nat.eulerZigzag k * Nat.eulerZigzag (n - k) :=
  PaperLib.Nat.two_mul_eulerZigzag_succ hn
/-- **Exponential generating function of Euler numbers** ($\sum E_n x^n / n! = \sec x + \tan x$):
`PaperLib.PowerSeries.eulerZigzagSeries R = (1 + PowerSeries.sin R) * Ring.inverse
(PowerSeries.cos R)`. -/
theorem eulerZigzagSeries_eq_sec_add_tan (R : Type*) [CommRing R] [Algebra ℚ R] :
    PaperLib.PowerSeries.eulerZigzagSeries R =
      (1 + PowerSeries.sin R) * Ring.inverse (PowerSeries.cos R) :=
  (PaperLib.PowerSeries.one_add_sin_mul_inv_cos_eq_eulerZigzagSeries R).symm
/-- The `k`-th coefficient of `PaperLib.PowerSeries.eulerZigzagSeries R` equals $E_k / k!$. -/
theorem coeff_eulerZigzagSeries {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    PowerSeries.coeff k (PaperLib.PowerSeries.eulerZigzagSeries R) =
      algebraMap ℚ R ((Nat.eulerZigzag k : ℚ) / (Nat.factorial k : ℚ)) :=
  PaperLib.PowerSeries.coeff_eulerZigzagSeries k
/-- First seven Euler numbers (OEIS A000111): $E_0 = 1, \dots, E_6 = 61$. -/
theorem eulerZigzag_small_values :
    Nat.eulerZigzag 0 = 1 ∧ Nat.eulerZigzag 1 = 1 ∧ Nat.eulerZigzag 2 = 1 ∧
      Nat.eulerZigzag 3 = 2 ∧ Nat.eulerZigzag 4 = 5 ∧ Nat.eulerZigzag 5 = 16 ∧
      Nat.eulerZigzag 6 = 61 :=
  ⟨Nat.eulerZigzag_zero, Nat.eulerZigzag_one, Nat.eulerZigzag_two, Nat.eulerZigzag_three,
    Nat.eulerZigzag_four, Nat.eulerZigzag_five, Nat.eulerZigzag_six⟩

end EulerNumbers

/-! ### 5. Concrete `[Nontrivial]` Sanity Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `000` and `111` form a diametral pair in $Q_3$ with $6$ paths.
-/
theorem isDiametralPair_hypercubeGraph_three_witness :
    Nontrivial (Fin 3 → Bool) ∧
      IsDiametralPair (hypercubeGraph 3) s(fun _ ↦ false, fun _ ↦ true) ∧
      shortestPathCount (hypercubeGraph 3) (fun _ ↦ false) (fun _ ↦ true) = 6 := by
  have hd : (hypercubeGraph 3).dist (fun _ ↦ false) (fun _ ↦ true) = (hypercubeGraph 3).diam := by
    rw [dist_hypercubeGraph, diam_hypercubeGraph]; decide
  exact ⟨inferInstance, (isDiametralPair_mk_of_finite (hypercubeGraph 3) _ _).mpr
    ⟨connected_hypercubeGraph 3, hd⟩,
      by rw [shortestPathCount_hypercubeGraph_eq_factorial hd]; decide⟩
/-- Shortest-path count witness: `shortestPathCount (hypercubeGraph 3) 000 111 = 6`. -/
theorem shortestPathCount_hypercubeGraph_three :
    shortestPathCount (hypercubeGraph 3) (fun _ ↦ false) (fun _ ↦ true) = 6 :=
  isDiametralPair_hypercubeGraph_three_witness.2.2
/-- Negative `[Nontrivial]` witness: `(false, false, false)` is not diametral with itself in $Q_3$.
-/
theorem not_isDiametralPair_hypercubeGraph_three_diag : Nontrivial (Fin 3 → Bool) ∧
    ¬ IsDiametralPair (hypercubeGraph 3) s(fun _ ↦ false, fun _ ↦ false) :=
  ⟨inferInstance, fun h ↦ by
    have h0 := h.2.2; dsimp only [Sym2.lift_mk] at h0
    rw [dist_self, diam_hypercubeGraph] at h0; omega⟩
/-- Negative `[Nontrivial]` disconnected-graph witness on `⊥ : SimpleGraph (Fin 2)`. -/
theorem not_isDiametralPair_bot_fin_two :
    Nontrivial (Fin 2) ∧ ¬ IsDiametralPair (⊥ : SimpleGraph (Fin 2)) s(0, 0) :=
  ⟨inferInstance, fun h ↦ not_connected_bot h.1⟩
private def rayGraphNat : SimpleGraph ℕ where
  Adj i j := i + 1 = j ∨ j + 1 = i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩
private lemma rayGraphNat_walk_bound : ∀ {u v : ℕ} (p : rayGraphNat.Walk u v), v ≤ u + p.length
  | _, _, .nil => le_rfl
  | _, _, .cons hadj p => by
    have := rayGraphNat_walk_bound p; simp only [length_cons]; rcases hadj with rfl | rfl <;> omega
/-- Negative `[Nontrivial]` unbounded-graph witness on the ray graph on `ℕ` (`ediam = ⊤`,
totalized `diam = 0 = dist 0 0`, yet `¬ IsDiametralPair G s(0, 0)`). -/
theorem not_isDiametralPair_rayGraph :
    Nontrivial ℕ ∧ ∃ G : SimpleGraph ℕ,
      G.Connected ∧ G.ediam = ⊤ ∧ G.diam = 0 ∧ ¬ IsDiametralPair G s(0, 0) := by
  have hreach (n : ℕ) : rayGraphNat.Reachable 0 n :=
    Nat.rec (.refl 0) (fun _ ih ↦ ih.trans (SimpleGraph.Adj.reachable (Or.inl rfl))) n
  have hconn : rayGraphNat.Connected := ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hediam : rayGraphNat.ediam = ⊤ := ediam_eq_top.mpr fun b hb ↦ by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b < (k : ℕ∞) := by
      cases b with
      | top => exact absurd hb (lt_irrefl ⊤)
      | coe n => exact ⟨n + 1, by exact_mod_cast Nat.lt_succ_self n⟩
    obtain ⟨p, hp⟩ := (hconn 0 k).exists_walk_length_eq_dist
    have hle := rayGraphNat_walk_bound p
    refine ⟨0, k, lt_of_lt_of_le hk ?_⟩
    rw [← (hconn 0 k).coe_dist_eq_edist]
    exact_mod_cast (by omega : k ≤ rayGraphNat.dist 0 k)
  exact ⟨inferInstance, rayGraphNat, hconn, hediam,
    diam_eq_zero_of_ediam_eq_top hediam, fun h ↦ h.2.1 hediam⟩
/-- Concrete `[Nontrivial]` Fibonacci-string witness on `Fin 3 → Bool`. -/
theorem isFibonacciString_three_witness : Nontrivial (Fin 3 → Bool) ∧
    IsFibonacciString (![false, true, false] : Fin 3 → Bool) ∧
    IsFibonacciString (![true, false, true] : Fin 3 → Bool) ∧
    ¬ IsFibonacciString (![true, true, false] : Fin 3 → Bool) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩ <;> decide
/-- Concrete `[Nontrivial]` Lucas-string witness on `Fin 3 → Bool`. -/
theorem isLucasString_three_witness : Nontrivial (Fin 3 → Bool) ∧
    IsLucasString (![false, true, false] : Fin 3 → Bool) ∧
    IsFibonacciString (![true, false, true] : Fin 3 → Bool) ∧
    ¬ IsLucasString (![true, false, true] : Fin 3 → Bool) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩ <;> decide
/-- Concrete `[Nontrivial]` Alternate-Lucas-string witness on `Fin 4 → Bool`. -/
theorem isAlternateLucasString_four_witness : Nontrivial (Fin 4 → Bool) ∧
    IsAlternateLucasString (![true, false, true, false] : Fin 4 → Bool) ∧
    IsFibonacciString (![false, true, false, true] : Fin 4 → Bool) ∧
    ¬ IsAlternateLucasString (![false, true, false, true] : Fin 4 → Bool) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩ <;> decide

end Witnesses

end Papers.arxiv_2210_13849
