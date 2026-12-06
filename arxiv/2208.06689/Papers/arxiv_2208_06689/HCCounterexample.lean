module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs

/-!
# Connected-Tree Counterexample for Homomorphism LCLs

In the staged preprint `main.tex` of Felix Weilacher's *Computable vs Descriptive Combinatorics
of Local Problems on Trees* (`arXiv:2208.06689`), Proposition 17 (`main.tex:309-311`) and the
staged preprint phrasing of Proposition 10 (`main.tex:173-175`) write "tree", whereas their
constructions and Claims 11 and 18 (`main.tex:243-245`, `354-356`; as well as later revisions
of Proposition 10) build forests with infinitely many connected components.

This module proves that the literal connected-tree statement fails for the proper `2`-coloring
homomorphism LCL `homLCL Δ (⊤ : SimpleGraph (Fin 2))` (`Δ ≥ 2`):
- `not_isFull_homLCL_K2`: `homLCL Δ K₂` is not full.
- `not_isGreedy_homLCL_K2`: `homLCL Δ K₂` is not greedy.
- `exists_computable_coloring_homLCL_K2_of_connected`: every connected acyclic computable
  `Δ`-regular graph admits a computable `homLCL Δ K₂`-coloring (by effective walk search from a
  fixed root and parity coloring).
- `exists_computable_trulyRegular_connected_tree`: non-vacuity witness constructing an explicit
  computable, truly `Δ`-regular (hence highly computable), connected, acyclic graph on `ℕ`.
-/

public section

namespace Papers.arxiv_2208_06689

open Set

/-! ### Helper Lemmas for `homLCL Δ K₂` -/

private lemma homLCL_K2_vertex_color {Δ : ℕ} {X E : Type*}
    (G : RegGraph Δ X E) {c : G.HalfEdge → Fin 2}
    (hc : (homLCL Δ (⊤ : SimpleGraph (Fin 2))).IsColoring G c) (x : X) :
    ∃ v : Fin 2, ∀ (e : E) (he : G.inc x e), c ⟨(x, e), he⟩ = v := by
  have hv : LCL.vertexColors G c x ∈ (homLCL Δ (⊤ : SimpleGraph (Fin 2))).V :=
    ((LCL.isColoring_iff _ G c).mp hc).1 x
  rcases (mem_homLCL_V).mp hv with ⟨v, hrep⟩
  refine ⟨v, fun e he ↦ ?_⟩
  have hmem : c ⟨(x, e), he⟩ ∈ LCL.vertexColors G c x :=
    (LCL.mem_vertexColors G c x).mpr ⟨e, he, rfl⟩
  rw [hrep] at hmem
  exact Multiset.eq_of_mem_replicate hmem

private lemma homLCL_K2_edge_ne {Δ : ℕ} {X E : Type*}
    (G : RegGraph Δ X E) {c : G.HalfEdge → Fin 2}
    (hc : (homLCL Δ (⊤ : SimpleGraph (Fin 2))).IsColoring G c)
    {e : E} {x y : X} (hx : G.inc x e) (hy : G.inc y e) (hxy : x ≠ y) :
    c ⟨(x, e), hx⟩ ≠ c ⟨(y, e), hy⟩ := by
  have he : ({c ⟨(x, e), hx⟩, c ⟨(y, e), hy⟩} : Multiset (Fin 2)) ∈
      (homLCL Δ (⊤ : SimpleGraph (Fin 2))).E :=
    ((LCL.isColoring_iff _ G c).mp hc).2 e x y hx hy hxy
  rcases (mem_homLCL_E).mp he with ⟨u, v, huv, hpair⟩
  intro heq
  rw [heq] at hpair
  have hcount := congrArg (Multiset.count (c ⟨(y, e), hy⟩)) hpair
  generalize c ⟨(y, e), hy⟩ = w at hcount
  have hne : u ≠ v := huv
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

/-! ### Non-Fullness and Non-Greediness of `homLCL Δ K₂` -/

/-- The proper `2`-coloring homomorphism LCL `homLCL Δ K₂` is not full for any `Δ ≥ 2`: on any
odd-length path, valid `K₂`-colorings must alternate colors and therefore cannot match equal
endpoint labels. -/
theorem not_isFull_homLCL_K2 {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ¬ IsFull hΔ (homLCL Δ (⊤ : SimpleGraph (Fin 2))) := by
  intro hfull
  rcases (isFull_iff hΔ _).mp hfull with ⟨l, V', ⟨a, haV'⟩, hfullSet⟩
  rcases (isLFullSet_iff hΔ _ l V').mp hfullSet with ⟨hl1, hV'sub, hext⟩
  rcases (mem_homLCL_V).mp (hV'sub haV') with ⟨v, rfl⟩
  let m : ℕ := 2 * l + 1
  have hlm : l ≤ m := by omega
  let c₀ : (regPath hΔ m).HalfEdge → Fin 2 := fun _ ↦ v
  have hvc : ∀ i : Fin (m + 1), LCL.vertexColors (regPath hΔ m) c₀ i = Multiset.replicate Δ v := by
    intro i
    rw [vertexColors_regPath]
    change (Finset.univ : Finset (Fin Δ)).val.map (fun _ ↦ v) = Multiset.replicate Δ v
    rw [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
  obtain ⟨c, hc_end, hc_col, _⟩ := hext m hlm c₀ (by rw [hvc 0]; exact haV')
    (by rw [hvc (Fin.last m)]; exact haV')
  have hcol : ∀ i : Fin (m + 1), ∃ w : Fin 2,
      ∀ (e : RegPathEdge Δ m) (he : (regPath hΔ m).inc i e), c ⟨(i, e), he⟩ = w :=
    fun i ↦ homLCL_K2_vertex_color (regPath hΔ m) hc_col i
  choose col hcol using hcol
  have hcol_zero : col 0 = v := by
    have hp := regPath_inc_port hΔ m 0 ⟨0, by omega⟩
    have h1 := hcol 0 (regPathPortEdge 0 ⟨0, by omega⟩) hp
    have h2 := hc_end ⟨(0, regPathPortEdge 0 ⟨0, by omega⟩), hp⟩ (Or.inl rfl)
    exact h1.symm.trans h2
  have hcol_last : col (Fin.last m) = v := by
    have hp := regPath_inc_port hΔ m (Fin.last m) ⟨0, by omega⟩
    have h1 := hcol (Fin.last m) (regPathPortEdge (Fin.last m) ⟨0, by omega⟩) hp
    have h2 := hc_end ⟨(Fin.last m, regPathPortEdge (Fin.last m) ⟨0, by omega⟩), hp⟩ (Or.inr rfl)
    exact h1.symm.trans h2
  have hstep : ∀ k (hk : k < m), col ⟨k + 1, by omega⟩ = col ⟨k, by omega⟩ + 1 := by
    intro k hk
    let j : Fin m := ⟨k, hk⟩
    have hinc₁ : (regPath hΔ m).inc j.castSucc (Sum.inl j) :=
      (regPath_inc_inl hΔ m j.castSucc j).mpr (Or.inl rfl)
    have hinc₂ : (regPath hΔ m).inc j.succ (Sum.inl j) :=
      (regPath_inc_inl hΔ m j.succ j).mpr (Or.inr rfl)
    have hne_v : j.castSucc ≠ j.succ := Fin.ne_of_lt (Fin.castSucc_lt_succ (i := j))
    have hne := homLCL_K2_edge_ne (regPath hΔ m) hc_col hinc₁ hinc₂ hne_v
    rw [hcol j.castSucc _ hinc₁, hcol j.succ _ hinc₂] at hne
    have hval1 : j.castSucc = ⟨k, by omega⟩ := rfl
    have hval2 : j.succ = ⟨k + 1, by omega⟩ := rfl
    rw [hval1, hval2] at hne
    generalize col ⟨k, by omega⟩ = x at hne ⊢
    generalize col ⟨k + 1, by omega⟩ = y at hne ⊢
    revert hne; fin_cases x <;> fin_cases y <;> decide
  have hind : ∀ k (hk : k ≤ m), col ⟨k, by omega⟩ = v + Fin.ofNat 2 k := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hcol_zero
    | succ k ih =>
      intro hk
      rw [hstep k (by omega), ih (by omega)]
      have hsucc : Fin.ofNat 2 (k + 1) = Fin.ofNat 2 k + 1 := by
        apply Fin.ext
        simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]
        omega
      rw [hsucc, add_assoc]
  have hlast := hind m le_rfl
  have hlast_eq : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hlast_eq, hcol_last] at hlast
  have hm_cast : Fin.ofNat 2 m = 1 := by
    apply Fin.ext
    simp [Fin.ofNat, m]
  rw [hm_cast] at hlast
  revert hlast
  fin_cases v <;> decide

/-- The proper `2`-coloring homomorphism LCL `homLCL Δ K₂` is not greedy for any `Δ ≥ 2`: any
greedy color subset must contain both colors of `Fin 2`, after which a star with `2` precolored
neighbors of opposite colors cannot be extended at the center. -/
theorem not_isGreedy_homLCL_K2 {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ¬ IsGreedy hΔ (homLCL Δ (⊤ : SimpleGraph (Fin 2))) := by
  intro hgreedy
  rcases (isGreedy_iff hΔ _).mp hgreedy with ⟨S, hS⟩
  rw [isGreedySet_iff] at hS
  have hk0 : 0 ≤ Δ := Nat.zero_le Δ
  obtain ⟨c₀, _, _, hvirt₀⟩ := hS 0 hk0 Fin.elim0 (fun i ↦ Fin.elim0 i)
  let p0 : Fin Δ := ⟨0, by omega⟩
  have he0_inc : (regStar hΔ 0 hk0).inc none (regStarPortEdge none p0) :=
    regStar_inc_port hΔ 0 hk0 none p0
  have he0_virt : (regStar hΔ 0 hk0).IsVirtualEdge (regStarPortEdge none p0) := by
    rw [regStar_isVirtualEdge_iff]
    refine ⟨Sum.inl ⟨p0, Nat.zero_le _⟩, ?_⟩
    rw [regStarPortEdge_def]
    simp [p0]
  let v₀ : Fin 2 := c₀ ⟨(none, regStarPortEdge none p0), he0_inc⟩
  have hv₀S : v₀ ∈ S := hvirt₀ _ he0_inc he0_virt
  have hk1 : 1 ≤ Δ := by omega
  obtain ⟨c₁, hpre₁, hcol₁, hvirt₁⟩ := hS 1 hk1 (fun _ ↦ v₀) (fun _ ↦ hv₀S)
  obtain ⟨v₁, hv₁_eq⟩ := homLCL_K2_vertex_color (regStar hΔ 1 hk1) hcol₁ none
  have hne01 : v₁ ≠ v₀ := by
    have hnone_inc : (regStar hΔ 1 hk1).inc none (Sum.inl (0 : Fin 1)) :=
      (regStar_inc_inl hΔ 1 hk1 none 0).mpr (Or.inl rfl)
    have hsome_inc : (regStar hΔ 1 hk1).inc (some (0 : Fin 1)) (Sum.inl (0 : Fin 1)) :=
      (regStar_inc_inl hΔ 1 hk1 (some 0) 0).mpr (Or.inr rfl)
    have hne := homLCL_K2_edge_ne (regStar hΔ 1 hk1) hcol₁ hnone_inc hsome_inc (by simp)
    rw [hv₁_eq _ hnone_inc] at hne
    have hleaf : (⟨(some (0 : Fin 1), Sum.inl (0 : Fin 1)), hsome_inc⟩ :
        (regStar hΔ 1 hk1).HalfEdge) = regStarLeafHalfEdge hΔ 1 hk1 0 :=
      Subtype.ext (regStarLeafHalfEdge_val hΔ 1 hk1 0).symm
    rw [hleaf, hpre₁ 0] at hne
    exact hne
  let p1 : Fin Δ := ⟨1, by omega⟩
  have he1_inc : (regStar hΔ 1 hk1).inc none (regStarPortEdge none p1) :=
    regStar_inc_port hΔ 1 hk1 none p1
  have he1_virt : (regStar hΔ 1 hk1).IsVirtualEdge (regStarPortEdge none p1) := by
    rw [regStar_isVirtualEdge_iff]
    refine ⟨Sum.inl ⟨p1, by simp [p1]⟩, ?_⟩
    rw [regStarPortEdge_def]
    simp [p1]
  have hv₁S : v₁ ∈ S := by
    have h := hvirt₁ _ he1_inc he1_virt
    rwa [hv₁_eq _ he1_inc] at h
  let pre₂ : Fin 2 → Fin 2 := fun i ↦ if i.val = 0 then v₀ else v₁
  have hpre₂S : ∀ i : Fin 2, pre₂ i ∈ S := by
    intro i; fin_cases i <;> simp [pre₂, hv₀S, hv₁S]
  obtain ⟨c₂, hpre₂, hcol₂, _⟩ := hS 2 hΔ pre₂ hpre₂S
  obtain ⟨w, hw_eq⟩ := homLCL_K2_vertex_color (regStar hΔ 2 hΔ) hcol₂ none
  have hne_w0 : w ≠ v₀ := by
    have h1 := (regStar_inc_inl hΔ 2 hΔ none (0 : Fin 2)).mpr (Or.inl rfl)
    have h2 := (regStar_inc_inl hΔ 2 hΔ (some (0 : Fin 2)) (0 : Fin 2)).mpr (Or.inr rfl)
    have hne := homLCL_K2_edge_ne (regStar hΔ 2 hΔ) hcol₂ h1 h2 (by simp)
    rw [hw_eq _ h1] at hne
    have hleaf : (⟨(some (0 : Fin 2), Sum.inl (0 : Fin 2)), h2⟩ :
        (regStar hΔ 2 hΔ).HalfEdge) = regStarLeafHalfEdge hΔ 2 hΔ 0 :=
      Subtype.ext (regStarLeafHalfEdge_val hΔ 2 hΔ 0).symm
    rw [hleaf, hpre₂ 0] at hne
    simpa [pre₂] using hne
  have hne_w1 : w ≠ v₁ := by
    have h1 := (regStar_inc_inl hΔ 2 hΔ none (1 : Fin 2)).mpr (Or.inl rfl)
    have h2 := (regStar_inc_inl hΔ 2 hΔ (some (1 : Fin 2)) (1 : Fin 2)).mpr (Or.inr rfl)
    have hne := homLCL_K2_edge_ne (regStar hΔ 2 hΔ) hcol₂ h1 h2 (by simp)
    rw [hw_eq _ h1] at hne
    have hleaf : (⟨(some (1 : Fin 2), Sum.inl (1 : Fin 2)), h2⟩ :
        (regStar hΔ 2 hΔ).HalfEdge) = regStarLeafHalfEdge hΔ 2 hΔ 1 :=
      Subtype.ext (regStarLeafHalfEdge_val hΔ 2 hΔ 1).symm
    rw [hleaf, hpre₂ 1] at hne
    simpa [pre₂] using hne
  have hcontra : ∀ a b c : Fin 2, b ≠ a → c ≠ a → c ≠ b → False := by decide
  exact hcontra v₀ v₁ w hne01 hne_w0 hne_w1

/-! ### Connected Acyclic Computable Graphs Always Admit a Computable `homLCL Δ K₂`-Coloring -/

private lemma acyclic_path_parity_adj {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (r : V) {x y : V}
    (px : G.Path r x) (py : G.Path r y) (hadj : G.Adj x y) :
    Fin.ofNat 2 px.1.length ≠ Fin.ofNat 2 py.1.length := by
  classical
  have hsub_ry : Subsingleton (G.Path r y) := hacyc.subsingleton_path r y
  by_cases hy : y ∈ px.1.support
  · let p1 : G.Path r y := ⟨px.1.takeUntil y hy, px.2.takeUntil hy⟩
    let p2 : G.Path y x := ⟨px.1.dropUntil y hy, px.2.dropUntil hy⟩
    have hp1_eq : p1 = py := Subsingleton.elim p1 py
    have hlen_split : p1.1.length + p2.1.length = px.1.length := by
      rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
    have hp2_len : p2.1.length = 1 := by
      have hne_xy : x ≠ y := hadj.ne
      have hpos : 0 < p2.1.length := by
        by_contra h0
        have hlen0 : p2.1.length = 0 := by omega
        exact hne_xy (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
      by_contra hne1
      have hge2 : 2 ≤ p2.1.length := by omega
      let cyc : G.Walk x x := SimpleGraph.Walk.cons hadj p2.1
      have hcyc : cyc.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · simp only [cyc, SimpleGraph.Walk.edges_cons, List.nodup_cons]
          refine ⟨?_, p2.2.isTrail.edges_nodup⟩
          intro hmem
          have hsupport : p2.1.support.Nodup := p2.2.support_nodup
          cases hp2 : p2.1 with
          | nil =>
            rw [hp2] at hge2; simp at hge2
          | @cons _ z _ hadj' rest =>
            rw [hp2] at hmem hge2 hsupport
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with heq | hmem_rest
            · have hzx : z = x := by
                have := Sym2.eq_iff.mp heq
                rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact (hne_xy h1).elim
                · exact h1.symm
              subst hzx
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hsupport
              cases rest with
              | nil => simp at hge2
              | cons h' r' =>
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hsupport
                exact hsupport.2.1 (SimpleGraph.Walk.end_mem_support r')
            · rw [Sym2.eq_swap] at hmem_rest
              have hy_mem : y ∈ rest.support :=
                SimpleGraph.Walk.fst_mem_support_of_mem_edges rest hmem_rest
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hsupport
              exact hsupport.1 hy_mem
        · intro hnil; simp [cyc] at hnil
        · simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons]
          exact p2.2.support_nodup
      exact hacyc cyc hcyc
    have hpy_len : py.1.length + 1 = px.1.length := by
      rw [← hp1_eq, ← hlen_split, hp2_len]
    rw [← hpy_len]
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_ofNat] at hval
    omega
  · let px_ext : G.Path r y :=
      ⟨px.1.concat hadj, px.2.concat hy hadj⟩
    have heq : px_ext = py := Subsingleton.elim px_ext py
    have hlen : px.1.length + 1 = py.1.length := by
      rw [← heq]
      exact (SimpleGraph.Walk.length_concat px.1 hadj).symm
    rw [← hlen]
    intro heq'
    have hval := congrArg Fin.val heq'
    simp only [Fin.val_ofNat] at hval
    omega

private lemma acyclic_walk_parity {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (hconn : G.Connected) (r : V) :
    ∀ {u v : V} (w : G.Walk u v) (pu : G.Path r u) (pv : G.Path r v),
      Fin.ofNat 2 pu.1.length + Fin.ofNat 2 w.length = Fin.ofNat 2 pv.1.length := by
  intro u v w
  induction w with
  | @nil a =>
    intro pu pv
    have hsub := hacyc.subsingleton_path r a
    have : pu = pv := Subsingleton.elim pu pv
    subst this
    simp
  | @cons a b c hadj rest ih =>
    intro pa pc
    obtain ⟨pb, hpb⟩ := (hconn r b).exists_isPath
    have hstep := acyclic_path_parity_adj hacyc r pa ⟨pb, hpb⟩ hadj
    have hpa_pb : Fin.ofNat 2 pa.1.length + 1 = Fin.ofNat 2 pb.length := by
      generalize Fin.ofNat 2 pa.1.length = x at hstep ⊢
      generalize Fin.ofNat 2 pb.length = y at hstep ⊢
      revert hstep; fin_cases x <;> fin_cases y <;> decide
    have hrest := ih ⟨pb, hpb⟩ pc
    have hlen : Fin.ofNat 2 (rest.length + 1) = 1 + Fin.ofNat 2 rest.length := by
      apply Fin.ext
      simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]
      omega
    simp only [SimpleGraph.Walk.length_cons]
    rw [hlen, ← add_assoc, hpa_pb, hrest]

private def walkEndAux (r : ℕ) (incB : ℕ × ℕ → Bool) (w : List (ℕ × ℕ)) : ℕ → Option ℕ
  | 0 => some r
  | k + 1 =>
    match walkEndAux r incB w k, w[k]? with
    | some u, some (v, e) =>
      if decide (u ≠ v) && incB (u, e) && incB (v, e) then some v else none
    | _, _ => none

private lemma computable_walkEndAux (r : ℕ) {incB : ℕ × ℕ → Bool} (hinc : Computable incB) :
    Computable (fun w : List (ℕ × ℕ) ↦ walkEndAux r incB w w.length) := by
  have hstep : Computable₂ (fun (w : List (ℕ × ℕ)) (p : ℕ × Option ℕ) ↦
      match p.2, w[p.1]? with
      | some u, some (v, e) =>
        if decide (u ≠ v) && incB (u, e) && incB (v, e) then some v else none
      | _, _ => none) := by
    have hpair : Computable (fun q : List (ℕ × ℕ) × (ℕ × Option ℕ) ↦
        match q.2.2, q.1[q.2.1]? with
        | some u, some (v, e) =>
          if decide (u ≠ v) && incB (u, e) && incB (v, e) then some v else none
        | _, _ => none) := by
      have hget : Computable (fun q : List (ℕ × ℕ) × (ℕ × Option ℕ) ↦ q.1[q.2.1]?) :=
        (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to_comp
      have hopt : Computable (fun q : List (ℕ × ℕ) × (ℕ × Option ℕ) ↦ q.2.2) :=
        (Primrec.snd.comp Primrec.snd).to_comp
      have hinner : Computable (fun t : Option ℕ × Option (ℕ × ℕ) ↦
          match t.1, t.2 with
          | some u, some (v, e) =>
            if decide (u ≠ v) && incB (u, e) && incB (v, e) then some v else none
          | _, _ => none) := by
        have hstep0 : Computable (fun p : ℕ × (ℕ × ℕ) ↦
            if decide (p.1 ≠ p.2.1) && incB (p.1, p.2.2) && incB (p.2.1, p.2.2)
            then some p.2.1 else none) := by
          have hu : Computable (fun p : ℕ × (ℕ × ℕ) ↦ p.1) := Computable.fst
          have hv : Computable (fun p : ℕ × (ℕ × ℕ) ↦ p.2.1) :=
            (Primrec.fst.comp Primrec.snd).to_comp
          have he : Computable (fun p : ℕ × (ℕ × ℕ) ↦ p.2.2) :=
            (Primrec.snd.comp Primrec.snd).to_comp
          have hne : Computable (fun p : ℕ × (ℕ × ℕ) ↦ decide (p.1 ≠ p.2.1)) :=
            ((PrimrecPred.not (Primrec.eq.comp Primrec.fst
              (Primrec.fst.comp Primrec.snd))).decide).to_comp
          have hi1 : Computable (fun p : ℕ × (ℕ × ℕ) ↦ incB (p.1, p.2.2)) :=
            hinc.comp (hu.pair he)
          have hi2 : Computable (fun p : ℕ × (ℕ × ℕ) ↦ incB (p.2.1, p.2.2)) :=
            hinc.comp (hv.pair he)
          have hcond1 : Computable (fun p : ℕ × (ℕ × ℕ) ↦
              bif decide (p.1 ≠ p.2.1) then incB (p.1, p.2.2) else false) :=
            Computable.cond hne hi1 (Computable.const false)
          have hcond2 : Computable (fun p : ℕ × (ℕ × ℕ) ↦
              bif (bif decide (p.1 ≠ p.2.1) then incB (p.1, p.2.2) else false)
              then incB (p.2.1, p.2.2) else false) :=
            Computable.cond hcond1 hi2 (Computable.const false)
          have hres := Computable.cond hcond2 (Computable.option_some.comp hv)
            (Computable.const (none : Option ℕ))
          refine Computable.of_eq hres fun p ↦ ?_
          cases h1 : decide (p.1 ≠ p.2.1) <;> cases h2 : incB (p.1, p.2.2) <;>
            cases h3 : incB (p.2.1, p.2.2) <;> rfl
        have hopt2 : Computable (fun s : Option (ℕ × ℕ) × ℕ ↦
            Option.casesOn (motive := fun _ ↦ Option ℕ) s.1 none fun q : ℕ × ℕ ↦
              if decide (s.2 ≠ q.1) && incB (s.2, q.2) && incB (q.1, q.2) then
                some q.1
              else none) :=
          Computable.option_casesOn Computable.fst (Computable.const (none : Option ℕ))
            (Computable.to₂ (hstep0.comp
              ((Primrec.snd.comp Primrec.fst).to_comp.pair Computable.snd)))
        have hinner2 : Computable₂ (fun (t : Option ℕ × Option (ℕ × ℕ)) (u : ℕ) ↦
            Option.casesOn (motive := fun _ ↦ Option ℕ) t.2 none fun q : ℕ × ℕ ↦
              if decide (u ≠ q.1) && incB (u, q.2) && incB (q.1, q.2) then some q.1 else none) :=
          Computable.to₂ (hopt2.comp ((Primrec.snd.comp Primrec.fst).to_comp.pair Computable.snd))
        have houter := Computable.option_casesOn
          (Computable.fst (α := Option ℕ) (β := Option (ℕ × ℕ)))
          (Computable.const (none : Option ℕ)) hinner2
        refine Computable.of_eq houter fun t ↦ ?_
        rcases t with ⟨o1, o2⟩
        cases o1 <;> cases o2 <;> rfl
      exact Computable.of_eq (hinner.comp (hopt.pair hget)) fun q ↦ rfl
    exact Computable.to₂ hpair
  have hrec := Computable.nat_rec Primrec.list_length.to_comp (Computable.const (some r)) hstep
  refine Computable.of_eq hrec fun w ↦ ?_
  have haux : ∀ k, Nat.rec (some r) (fun y ih ↦
      match ih, w[y]? with
      | some u, some (v, e) =>
        if decide (u ≠ v) && incB (u, e) && incB (v, e) then some v else none
      | _, _ => none) k = walkEndAux r incB w k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [walkEndAux, ih]
  exact haux w.length

private lemma walkEndAux_sound {Δ : ℕ} (G : ComputableRegGraph Δ)
    (r : {x : ℕ // x ∈ G.V}) {incB : ℕ × ℕ → Bool}
    (hinc : ∀ u e, incB (u, e) = true ↔
      ∃ (hu : u ∈ G.V) (he : e ∈ G.E), G.graph.inc ⟨u, hu⟩ ⟨e, he⟩)
    (w : List (ℕ × ℕ)) :
    ∀ k (u : ℕ), walkEndAux r.1 incB w k = some u →
      ∃ (hu : u ∈ G.V) (p : G.graph.toSimpleGraph.Walk r ⟨u, hu⟩), p.length = k := by
  intro k
  induction k with
  | zero =>
    intro u hu
    simp only [walkEndAux, Option.some.injEq] at hu
    subst hu
    exact ⟨r.2, SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro v hv
    simp only [walkEndAux] at hv
    cases hprev : walkEndAux r.1 incB w k with
    | none => simp [hprev] at hv
    | some u =>
      rw [hprev] at hv
      cases hget : w[k]? with
      | none => simp [hget] at hv
      | some p =>
        rcases p with ⟨v', e⟩
        rw [hget] at hv
        dsimp only at hv
        split_ifs at hv with hcond
        simp only [Option.some.injEq] at hv
        subst hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hne, hiu⟩, hiv⟩
        obtain ⟨huV, walk_u, hlen⟩ := ih u hprev
        obtain ⟨_, heE, hinc_u⟩ := (hinc u e).mp hiu
        obtain ⟨hvV, _, hinc_v⟩ := (hinc v' e).mp hiv
        have hadj : G.graph.toSimpleGraph.Adj ⟨u, huV⟩ ⟨v', hvV⟩ :=
          (RegGraph.toSimpleGraph_adj G.graph).mpr
            ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨e, heE⟩, hinc_u, hinc_v⟩
        refine ⟨hvV, walk_u.concat hadj, ?_⟩
        rw [SimpleGraph.Walk.length_concat, hlen]

private lemma walkEndAux_cons {r v e : ℕ} {incB : ℕ × ℕ → Bool}
    (hstep : (decide (r ≠ v) && incB (r, e) && incB (v, e)) = true) (w : List (ℕ × ℕ)) :
    ∀ k, walkEndAux r incB ((v, e) :: w) (k + 1) = walkEndAux v incB w k := by
  intro k
  induction k with
  | zero =>
    simp only [walkEndAux, List.getElem?_cons_zero]
    rw [hstep]
    rfl
  | succ k ih =>
    change (match walkEndAux r incB ((v, e) :: w) (k + 1), ((v, e) :: w)[k + 1]? with
      | some u, some (v', e') =>
        if decide (u ≠ v') && incB (u, e') && incB (v', e') then some v' else none
      | _, _ => none) =
      match walkEndAux v incB w k, w[k]? with
      | some u, some (v', e') =>
        if decide (u ≠ v') && incB (u, e') && incB (v', e') then some v' else none
      | _, _ => none
    rw [ih]
    rfl

private lemma walkEndAux_complete {Δ : ℕ} (G : ComputableRegGraph Δ)
    {incB : ℕ × ℕ → Bool}
    (hinc : ∀ u e, incB (u, e) = true ↔
      ∃ (hu : u ∈ G.V) (he : e ∈ G.E), G.graph.inc ⟨u, hu⟩ ⟨e, he⟩) :
    ∀ {r x : {x : ℕ // x ∈ G.V}} (p : G.graph.toSimpleGraph.Walk r x),
      ∃ w : List (ℕ × ℕ), w.length = p.length ∧ walkEndAux r.1 incB w w.length = some x.1 := by
  intro r x p
  induction p with
  | nil =>
    exact ⟨[], rfl, rfl⟩
  | @cons u v z hadj rest ih =>
    obtain ⟨w, hlen, hend⟩ := ih
    rcases (RegGraph.toSimpleGraph_adj G.graph).mp hadj with ⟨hne, e, hiu, hiv⟩
    have hne' : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
    have hiu' : incB (u.1, e.1) = true := (hinc u.1 e.1).mpr ⟨u.2, e.2, hiu⟩
    have hiv' : incB (v.1, e.1) = true := (hinc v.1 e.1).mpr ⟨v.2, e.2, hiv⟩
    have hstep : (decide (u.1 ≠ v.1) && incB (u.1, e.1) && incB (v.1, e.1)) = true := by
      simp [hne', hiu', hiv']
    refine ⟨(v.1, e.1) :: w, by simp [hlen], ?_⟩
    simp only [List.length_cons]
    rw [walkEndAux_cons hstep w w.length, hend]

/-- Every connected acyclic computable `Δ`-regular graph admits a computable proper `2`-coloring
(`homLCL Δ K₂`-coloring), obtained by effective walk search from a fixed root and coloring by
walk length modulo `2`. This shows that a connected-tree strengthening of Claims 11 and 18
(matching the literal "tree" phrasing in `main.tex:309-311` and `main.tex:173-175`) fails. -/
theorem exists_computable_coloring_homLCL_K2_of_connected {Δ : ℕ} (_hΔ : 2 ≤ Δ)
    (G : ComputableRegGraph Δ) (hconn : G.graph.IsConnected) (hacyc : G.graph.IsAcyclic) :
    ∃ c : G.graph.HalfEdge → Fin 2,
      IsComputableColoring G c ∧
      (homLCL Δ (⊤ : SimpleGraph (Fin 2))).IsColoring G.graph c := by
  classical
  have hconn' : G.graph.toSimpleGraph.Connected := (G.graph.isConnected_iff).mp hconn
  have hacyc' : G.graph.toSimpleGraph.IsAcyclic := (G.graph.isAcyclic_iff).mp hacyc
  let r : {x : ℕ // x ∈ G.V} := Classical.choice hconn'.nonempty
  let pathOf : ∀ x : {x : ℕ // x ∈ G.V}, G.graph.toSimpleGraph.Path r x :=
    fun x ↦
      let h := (hconn' r x).exists_isPath
      ⟨Classical.choose h, Classical.choose_spec h⟩
  let parity : {x : ℕ // x ∈ G.V} → Fin 2 := fun x ↦ Fin.ofNat 2 (pathOf x).1.length
  let c : G.graph.HalfEdge → Fin 2 := fun h ↦ parity h.1.1
  refine ⟨c, ?_, ?_⟩
  · -- Computability of `c` via unbounded walk search from `r`
    let vB : ℕ → Bool := fun x ↦ decide (x ∈ G.V)
    have hvB : Computable vB := computablePred_iff_computable_decide.mp G.V_computable
    let incB : ℕ × ℕ → Bool := fun p ↦
      decide (∃ (hx : p.1 ∈ G.V) (he : p.2 ∈ G.E), G.graph.inc ⟨p.1, hx⟩ ⟨p.2, he⟩)
    have hincB : Computable incB := computablePred_iff_computable_decide.mp G.inc_computable
    have hinc_iff : ∀ u e, incB (u, e) = true ↔
        ∃ (hu : u ∈ G.V) (he : e ∈ G.E), G.graph.inc ⟨u, hu⟩ ⟨e, he⟩ := by
      intro u e; simp [incB]
    have hwalkEnd : Computable (fun w : List (ℕ × ℕ) ↦ walkEndAux r.1 incB w w.length) :=
      computable_walkEndAux r.1 hincB
    let search : ℕ → ℕ → Option ℕ := fun x n ↦
      if vB x then
        let w := Denumerable.ofNat (List (ℕ × ℕ)) n
        if walkEndAux r.1 incB w w.length == some x then some (w.length % 2) else none
      else
        some 0
    have hsearch : Computable₂ search := by
      have hpair : Computable (fun p : ℕ × ℕ ↦ search p.1 p.2) := by
        have h1 : Computable (fun p : ℕ × ℕ ↦ vB p.1) := hvB.comp Computable.fst
        have hofNat : Computable (fun p : ℕ × ℕ ↦ Denumerable.ofNat (List (ℕ × ℕ)) p.2) :=
          (Primrec.ofNat (List (ℕ × ℕ))).to_comp.comp Computable.snd
        have heq : Computable (fun p : ℕ × ℕ ↦
            decide (walkEndAux r.1 incB (Denumerable.ofNat (List (ℕ × ℕ)) p.2)
              (Denumerable.ofNat (List (ℕ × ℕ)) p.2).length = some p.1)) :=
          Computable₂.comp (Primrec.eq.decide.to_comp)
            (hwalkEnd.comp hofNat) (Computable.option_some.comp Computable.fst)
        have hmod : Computable (fun p : ℕ × ℕ ↦
            some ((Denumerable.ofNat (List (ℕ × ℕ)) p.2).length % 2)) :=
          Computable.option_some.comp
            ((Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2)).to_comp.comp hofNat)
        have hbranch := Computable.cond heq hmod (Computable.const none)
        have htot := Computable.cond h1 hbranch (Computable.const (some 0))
        refine Computable.of_eq htot fun p ↦ ?_
        cases hv : vB p.1
        · simp [search, hv]
        · by_cases h : walkEndAux r.1 incB (Denumerable.ofNat (List (ℕ × ℕ)) p.2)
              (Denumerable.ofNat (List (ℕ × ℕ)) p.2).length = some p.1 <;>
            simp [search, hv, h]
      exact Computable.to₂ hpair
    have hpart : Partrec (fun x : ℕ ↦ Nat.rfindOpt (search x)) := Partrec.rfindOpt hsearch
    let colNat : ℕ → ℕ := fun x ↦ if hx : x ∈ G.V then (parity ⟨x, hx⟩).val else 0
    have hcolNat_mem : ∀ x : ℕ, colNat x ∈ Nat.rfindOpt (search x) := by
      intro x
      by_cases hx : x ∈ G.V
      · have hval : colNat x = (parity ⟨x, hx⟩).val := dite_eq_left hx
        rw [hval]
        have hex : ∃ n a, a ∈ search x n := by
          obtain ⟨w, _, hend⟩ := walkEndAux_complete G hinc_iff (pathOf ⟨x, hx⟩).1
          refine ⟨Encodable.encode w, w.length % 2, ?_⟩
          simp [search, vB, hx, hend]
        have hdom : (Nat.rfindOpt (search x)).Dom := Nat.rfindOpt_dom.mpr hex
        set res := (Nat.rfindOpt (search x)).get hdom
        have hget : res ∈ Nat.rfindOpt (search x) := Part.get_mem hdom
        obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hget
        have hvB_true : vB x = true := by simp [vB, hx]
        simp only [search, hvB_true, ite_true] at hn
        set w := Denumerable.ofNat (List (ℕ × ℕ)) n
        split_ifs at hn with hweq
        · simp only [beq_iff_eq] at hweq
          simp only [Option.mem_def, Option.some.injEq] at hn
          obtain ⟨_, walk, hlen⟩ := walkEndAux_sound G r hinc_iff w w.length x hweq
          have hpar := acyclic_walk_parity hacyc' hconn' r walk (pathOf r) (pathOf ⟨x, hx⟩)
          have hr0 : (pathOf r).1.length = 0 := by
            have hsub := hacyc'.subsingleton_path r r
            have : pathOf r = SimpleGraph.Path.nil := Subsingleton.elim _ _
            rw [this]; rfl
          rw [hr0] at hpar
          have hz : Fin.ofNat 2 0 = 0 := rfl
          rw [hz, zero_add, hlen] at hpar
          have heq_val : w.length % 2 = (parity ⟨x, hx⟩).val := by
            have := congrArg Fin.val hpar
            simpa [parity, Fin.val_ofNat] using this
          rw [← heq_val, hn]
          exact hget
        · simp at hn
      · have hval : colNat x = 0 := dite_eq_right hx
        rw [hval]
        have hex : ∃ n a, a ∈ search x n := ⟨0, 0, by simp [search, vB, hx]⟩
        have hdom : (Nat.rfindOpt (search x)).Dom := Nat.rfindOpt_dom.mpr hex
        set res := (Nat.rfindOpt (search x)).get hdom
        have hget : res ∈ Nat.rfindOpt (search x) := Part.get_mem hdom
        obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hget
        have hvB_false : vB x = false := by simp [vB, hx]
        simp only [search, hvB_false, Bool.false_eq_true, ite_false, Option.mem_def,
          Option.some.injEq] at hn
        rw [hn]
        exact hget
    have hcolNat : Computable colNat := Partrec.of_eq_tot hpart hcolNat_mem
    rw [isComputableColoring_iff]
    intro σ
    rw [computablePred_iff_computable_decide]
    have hdec_fn : Computable (fun p : ℕ × ℕ ↦ incB p && decide (colNat p.1 = σ.val)) := by
      have heq : Computable (fun p : ℕ × ℕ ↦ decide (colNat p.1 = σ.val)) :=
        Computable₂.comp (Primrec.eq.decide.to_comp)
          (hcolNat.comp Computable.fst) (Computable.const σ.val)
      refine Computable.of_eq (Computable.cond hincB heq (Computable.const false)) fun p ↦ ?_
      cases incB p <;> rfl
    refine Computable.of_eq hdec_fn fun p ↦ ?_
    by_cases hp : ∃ (hx : p.1 ∈ G.V) (he : p.2 ∈ G.E), G.graph.inc ⟨p.1, hx⟩ ⟨p.2, he⟩
    · obtain ⟨hx, he, hinc⟩ := hp
      have hi : incB p = true := by
        simp only [incB, decide_eq_true_eq]
        exact ⟨hx, he, hinc⟩
      have hcn : colNat p.1 = (parity ⟨p.1, hx⟩).val := dite_eq_left hx
      by_cases hσ : parity ⟨p.1, hx⟩ = σ
      · have h1 : decide (colNat p.1 = σ.val) = true := by simp [hcn, hσ]
        have h2 : decide (∃ (hx : p.1 ∈ G.V) (he : p.2 ∈ G.E)
            (h : G.graph.inc ⟨p.1, hx⟩ ⟨p.2, he⟩), c ⟨(⟨p.1, hx⟩, ⟨p.2, he⟩), h⟩ = σ) = true := by
          rw [decide_eq_true_eq]
          exact ⟨hx, he, hinc, hσ⟩
        simp [hi, h1, h2]
      · have h1 : decide (colNat p.1 = σ.val) = false := by
          rw [decide_eq_false_iff_not, hcn]
          exact fun h ↦ hσ (Fin.ext h)
        have h2 : decide (∃ (hx : p.1 ∈ G.V) (he : p.2 ∈ G.E)
            (h : G.graph.inc ⟨p.1, hx⟩ ⟨p.2, he⟩), c ⟨(⟨p.1, hx⟩, ⟨p.2, he⟩), h⟩ = σ) = false := by
          rw [decide_eq_false_iff_not]
          rintro ⟨_, _, _, h⟩
          exact hσ h
        simp [hi, h1, h2]
    · have hi : incB p = false := by simp [incB, hp]
      have h2 : decide (∃ (hx : p.1 ∈ G.V) (he : p.2 ∈ G.E)
          (h : G.graph.inc ⟨p.1, hx⟩ ⟨p.2, he⟩), c ⟨(⟨p.1, hx⟩, ⟨p.2, he⟩), h⟩ = σ) = false := by
        rw [decide_eq_false_iff_not]
        rintro ⟨hx, he, h, _⟩
        exact hp ⟨hx, he, h⟩
      simp [hi, h2]
  · -- Validity of `c` as a `homLCL Δ K₂`-coloring
    rw [LCL.isColoring_iff]
    refine ⟨?_, ?_⟩
    · intro x
      rw [mem_homLCL_V]
      refine ⟨parity x, ?_⟩
      rw [LCL.vertexColors_def]
      change (G.graph.incidentEdges x).attach.val.map (fun _ ↦ parity x) =
        Multiset.replicate Δ (parity x)
      rw [Multiset.map_const', Finset.card_val, Finset.card_attach, G.graph.card_incidentEdges x]
    · intro e x y hx hy hxy
      rw [mem_homLCL_E]
      have hadj : G.graph.toSimpleGraph.Adj x y :=
        (RegGraph.toSimpleGraph_adj G.graph).mpr ⟨hxy, e, hx, hy⟩
      have hne : parity x ≠ parity y :=
        acyclic_path_parity_adj hacyc' r (pathOf x) (pathOf y) hadj
      exact ⟨parity x, parity y, hne, rfl⟩

/-! ### Non-Vacuity Witness: A Computable Truly `Δ`-Regular Connected Tree -/

private def regTreeParent (Δ n : ℕ) : ℕ :=
  if n ≤ Δ then 0 else (n - Δ - 1) / (Δ - 1) + 1

private lemma regTreeParent_lt {Δ n : ℕ} (hΔ : 2 ≤ Δ) (hn : 1 ≤ n) :
    regTreeParent Δ n < n := by
  unfold regTreeParent
  split_ifs with h
  · omega
  · have hdiv : (n - Δ - 1) / (Δ - 1) ≤ n - Δ - 1 := Nat.div_le_self _ _
    omega

private lemma regTreeParent_eq_iff {Δ v w : ℕ} (hΔ : 2 ≤ Δ) (_hw : 1 ≤ w) :
    regTreeParent Δ w = v ↔
      (v = 0 ∧ w ≤ Δ) ∨
      (1 ≤ v ∧ Δ + (v - 1) * (Δ - 1) + 1 ≤ w ∧ w ≤ Δ + v * (Δ - 1)) := by
  unfold regTreeParent
  split_ifs with hle
  · constructor
    · rintro rfl; exact Or.inl ⟨rfl, hle⟩
    · rintro (⟨rfl, _⟩ | ⟨hv, h1, _⟩)
      · rfl
      · omega
  · have hd : 0 < Δ - 1 := by omega
    constructor
    · intro heq
      set q := (w - Δ - 1) / (Δ - 1)
      have hv1 : 1 ≤ v := by rw [← heq]; exact Nat.le_add_left 1 q
      have hq : q = v - 1 := by rw [← heq]; exact (Nat.add_sub_cancel q 1).symm
      right
      refine ⟨hv1, ?_, ?_⟩
      · have hle' := Nat.div_mul_le_self (w - Δ - 1) (Δ - 1)
        change q * (Δ - 1) ≤ w - Δ - 1 at hle'
        rw [hq] at hle'
        omega
      · have hlt : w - Δ - 1 < (q + 1) * (Δ - 1) :=
          Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hd
        rw [hq, show v - 1 + 1 = v by omega] at hlt
        omega
    · rintro (⟨rfl, h1⟩ | ⟨hv, h1, h2⟩)
      · omega
      · have hlo : (v - 1) * (Δ - 1) ≤ w - Δ - 1 := by omega
        have hhi : w - Δ - 1 < v * (Δ - 1) := by omega
        have h1' : v - 1 ≤ (w - Δ - 1) / (Δ - 1) := (Nat.le_div_iff_mul_le hd).mpr hlo
        have h2' : (w - Δ - 1) / (Δ - 1) < v := (Nat.div_lt_iff_lt_mul hd).mpr hhi
        omega

private def regTreeGraph {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    RegGraph Δ {x : ℕ // x ∈ (Set.univ : Set ℕ)} {e : ℕ // e ∈ (Set.univ : Set ℕ)} where
  halfEdges := {p | p.1.1 = p.2.1 + 1 ∨ p.1.1 = regTreeParent Δ (p.2.1 + 1)}
  incidentEdges_finite x := by
    let bound : ℕ := Δ + x.1 * (Δ - 1) + 1
    refine ((Set.finite_Iio bound).preimage
      (Subtype.val_injective.injOn)).subset fun e he ↦ ?_
    change e.1 < bound
    have he' : x.1 = e.1 + 1 ∨ x.1 = regTreeParent Δ (e.1 + 1) := he
    rcases he' with h1 | h2
    · have : x.1 ≤ x.1 * (Δ - 1) := Nat.le_mul_of_pos_right x.1 (by omega)
      omega
    · rcases (regTreeParent_eq_iff hΔ (by omega : 1 ≤ e.1 + 1)).mp h2.symm with
        ⟨_, hle⟩ | ⟨_, _, hle⟩
      · omega
      · omega
  incidentEdges_ncard x := by
    let S : Set ℕ := {e : ℕ | x.1 = e + 1 ∨ x.1 = regTreeParent Δ (e + 1)}
    have himg : Subtype.val '' {e : {e : ℕ // e ∈ (Set.univ : Set ℕ)} |
        x.1 = e.1 + 1 ∨ x.1 = regTreeParent Δ (e.1 + 1)} = S := by
      ext e
      simp [S]
    simp only [mem_ofPred_eq]
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    by_cases hx0 : x.1 = 0
    · have hS : S = Finset.Ico 0 Δ := by
        ext e
        simp only [S, hx0, mem_ofPred_eq, Finset.coe_Ico, mem_Ico, Nat.zero_le, true_and]
        constructor
        · rintro (h | h)
          · omega
          · rcases (regTreeParent_eq_iff hΔ (by omega : 1 ≤ e + 1)).mp h.symm with
              ⟨_, hle⟩ | ⟨h1, _, _⟩
            · omega
            · omega
        · intro hlt
          right
          exact ((regTreeParent_eq_iff hΔ (by omega : 1 ≤ e + 1)).mpr (Or.inl ⟨rfl, by omega⟩)).symm
      rw [hS, Set.ncard_coe_finset, Nat.card_Ico, Nat.sub_zero]
    · have hx1 : 1 ≤ x.1 := by omega
      let lo : ℕ := Δ + (x.1 - 1) * (Δ - 1)
      let hi : ℕ := Δ + x.1 * (Δ - 1)
      have hS : S = insert (x.1 - 1) (Finset.Ico lo hi : Set ℕ) := by
        ext e
        simp only [S, mem_ofPred_eq, mem_insert_iff, Finset.coe_Ico, mem_Ico]
        constructor
        · rintro (h | h)
          · left; omega
          · right
            rcases (regTreeParent_eq_iff hΔ (by omega : 1 ≤ e + 1)).mp h.symm with
              ⟨h0, _⟩ | ⟨_, h1, h2⟩
            · omega
            · exact ⟨by omega, by omega⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · left; omega
          · right
            exact ((regTreeParent_eq_iff hΔ (by omega : 1 ≤ e + 1)).mpr
              (Or.inr ⟨hx1, by omega, by omega⟩)).symm
      have hnotmem : x.1 - 1 ∉ (Finset.Ico lo hi : Set ℕ) := by
        simp only [Finset.coe_Ico, mem_Ico, not_and, not_lt]
        intro h
        have hmul : (x.1 - 1) * 1 ≤ (x.1 - 1) * (Δ - 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      rw [hS, Set.ncard_insert_of_notMem hnotmem (Finset.Ico lo hi).finite_toSet,
        Set.ncard_coe_finset, Nat.card_Ico]
      have hhi : hi - lo = Δ - 1 := by
        have : x.1 * (Δ - 1) = (x.1 - 1) * (Δ - 1) + (Δ - 1) := by
          conv_lhs => rw [show x.1 = (x.1 - 1) + 1 by omega]
          rw [Nat.add_mul, one_mul]
        omega
      omega
  endpoints_finite e := by
    refine ((Set.finite_singleton (e.1 + 1)).union
      (Set.finite_singleton (regTreeParent Δ (e.1 + 1)))).preimage Subtype.val_injective.injOn
      |>.subset fun x hx ↦ ?_
    exact hx
  endpoints_ncard e := by
    right
    have hset : {x : {x : ℕ // x ∈ (Set.univ : Set ℕ)} |
        x.1 = e.1 + 1 ∨ x.1 = regTreeParent Δ (e.1 + 1)} =
        {⟨e.1 + 1, trivial⟩, ⟨regTreeParent Δ (e.1 + 1), trivial⟩} := by
      ext ⟨x, _⟩
      simp [Subtype.ext_iff]
    have hne : (⟨e.1 + 1, trivial⟩ : {x : ℕ // x ∈ (Set.univ : Set ℕ)}) ≠
        ⟨regTreeParent Δ (e.1 + 1), trivial⟩ := by
      intro h
      have hv : e.1 + 1 = regTreeParent Δ (e.1 + 1) := congrArg Subtype.val h
      have hlt := regTreeParent_lt hΔ (by omega : 1 ≤ e.1 + 1)
      omega
    simp only [mem_ofPred_eq]
    rw [hset, Set.ncard_pair hne]
  unique_edge x y hxy := by
    rintro e₁ ⟨hx₁, hy₁⟩ e₂ ⟨hx₂, hy₂⟩
    have hx₁' : x.1 = e₁.1 + 1 ∨ x.1 = regTreeParent Δ (e₁.1 + 1) := hx₁
    have hy₁' : y.1 = e₁.1 + 1 ∨ y.1 = regTreeParent Δ (e₁.1 + 1) := hy₁
    have hx₂' : x.1 = e₂.1 + 1 ∨ x.1 = regTreeParent Δ (e₂.1 + 1) := hx₂
    have hy₂' : y.1 = e₂.1 + 1 ∨ y.1 = regTreeParent Δ (e₂.1 + 1) := hy₂
    have hlt₁ := regTreeParent_lt hΔ (by omega : 1 ≤ e₁.1 + 1)
    have hlt₂ := regTreeParent_lt hΔ (by omega : 1 ≤ e₂.1 + 1)
    have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    apply Subtype.ext
    rcases hx₁' with h1 | h1 <;> rcases hy₁' with h2 | h2 <;>
      rcases hx₂' with h3 | h3 <;> rcases hy₂' with h4 | h4 <;> omega

/-- Non-vacuity witness for the connected-tree counterexample: for every `Δ ≥ 2`, there exists
a computable, truly `Δ`-regular (hence highly computable), connected, acyclic graph on `ℕ`. -/
theorem exists_computable_trulyRegular_connected_tree {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∃ G : ComputableRegGraph Δ,
      G.graph.IsTrulyRegular ∧ G.IsHighlyComputable ∧
      G.graph.IsConnected ∧ G.graph.IsAcyclic := by
  have hparent_prim : Primrec (regTreeParent Δ) := by
    have hle : PrimrecPred (fun n : ℕ ↦ n ≤ Δ) :=
      PrimrecRel.comp Primrec.nat_le Primrec.id (Primrec.const Δ)
    have hdiv : Primrec (fun n : ℕ ↦ (n - Δ - 1) / (Δ - 1) + 1) :=
      Primrec.succ.comp (Primrec.nat_div.comp
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const Δ)) (Primrec.const 1))
        (Primrec.const (Δ - 1)))
    exact Primrec.ite hle (Primrec.const 0) hdiv
  have hinc_prim : PrimrecPred (fun p : ℕ × ℕ ↦
      p.1 = p.2 + 1 ∨ p.1 = regTreeParent Δ (p.2 + 1)) :=
    (Primrec.eq.comp Primrec.fst (Primrec.succ.comp Primrec.snd)).or
      (Primrec.eq.comp Primrec.fst (hparent_prim.comp (Primrec.succ.comp Primrec.snd)))
  have huniv_comp : ComputablePred (· ∈ (Set.univ : Set ℕ)) := by
    rw [computablePred_iff_computable_decide]
    exact Computable.of_eq (Computable.const true) fun _ ↦ by simp
  let G : ComputableRegGraph Δ :=
    { V := Set.univ
      E := Set.univ
      graph := regTreeGraph hΔ
      V_computable := huniv_comp
      E_computable := huniv_comp
      inc_computable := by
        have heq : (fun p : ℕ × ℕ ↦
            ∃ (hx : p.1 ∈ (Set.univ : Set ℕ)) (he : p.2 ∈ (Set.univ : Set ℕ)),
              (regTreeGraph hΔ).inc ⟨p.1, hx⟩ ⟨p.2, he⟩) =
            (fun p : ℕ × ℕ ↦ p.1 = p.2 + 1 ∨ p.1 = regTreeParent Δ (p.2 + 1)) := by
          ext p
          simp only [regTreeGraph, Set.mem_univ, exists_true_left, RegGraph.inc_def,
            mem_ofPred_eq]
        rw [heq]
        exact hinc_prim.computablePred }
  have hreg : G.graph.IsTrulyRegular := by
    rw [RegGraph.isTrulyRegular_iff_no_virtual]
    intro e
    rw [RegGraph.isTrueEdge_iff_exists_ne]
    refine ⟨⟨e.1 + 1, trivial⟩, ⟨regTreeParent Δ (e.1 + 1), trivial⟩, ?_, Or.inl rfl, Or.inr rfl⟩
    intro h
    have hv : e.1 + 1 = regTreeParent Δ (e.1 + 1) := congrArg Subtype.val h
    have hlt := regTreeParent_lt hΔ (by omega : 1 ≤ e.1 + 1)
    omega
  have hhc : G.IsHighlyComputable := G.isHighlyComputable_of_isTrulyRegular hreg
  have hadj_parent : ∀ n : ℕ, 1 ≤ n →
      G.graph.toSimpleGraph.Adj ⟨regTreeParent Δ n, trivial⟩ ⟨n, trivial⟩ := by
    intro n hn
    rw [RegGraph.toSimpleGraph_adj]
    refine ⟨?_, ⟨n - 1, trivial⟩, ?_, ?_⟩
    · intro h
      have hv : regTreeParent Δ n = n := congrArg Subtype.val h
      have hlt := regTreeParent_lt hΔ hn
      omega
    · right; simp [Nat.sub_add_cancel hn]
    · left; simp [Nat.sub_add_cancel hn]
  have hconn : G.graph.IsConnected := by
    rw [RegGraph.isConnected_iff]
    refine SimpleGraph.Connected.mk ?_
    have hreach0 : ∀ n : ℕ,
        G.graph.toSimpleGraph.Reachable ⟨0, trivial⟩ ⟨n, trivial⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : n = 0
        · subst hn; exact SimpleGraph.Reachable.refl _
        · have hlt := regTreeParent_lt hΔ (by omega : 1 ≤ n)
          exact (ih (regTreeParent Δ n) hlt).trans (hadj_parent n (by omega)).reachable
    intro u v
    exact (hreach0 u.1).symm.trans (hreach0 v.1)
  have hacyc : G.graph.IsAcyclic := by
    classical
    rw [RegGraph.isAcyclic_iff]
    intro u w hcyc
    have hne : w.support.toFinset.Nonempty := by
      refine ⟨u, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support w)⟩
    obtain ⟨m, hm_fin, hm_max⟩ := Finset.exists_max_image w.support.toFinset Subtype.val hne
    have hm_mem : m ∈ w.support := List.mem_toFinset.mp hm_fin
    let w' : G.graph.toSimpleGraph.Walk m m := w.rotate m hm_mem
    have hcyc' : w'.IsCycle := hcyc.rotate hm_mem
    have hsupp' : ∀ x ∈ w'.support, x.1 ≤ m.1 := by
      intro x hx
      have hx' : x ∈ w.support := (SimpleGraph.Walk.mem_support_rotate_iff w m hm_mem).mp hx
      exact hm_max x (List.mem_toFinset.mpr hx')
    cases hw' : w' with
    | nil => exact hcyc'.ne_nil hw'
    | @cons _ a _ hma rest =>
      have hlast_adj : G.graph.toSimpleGraph.Adj (w'.reverse.getVert 1) m := by
        have := w'.reverse.adj_getVert_succ (i := 0)
          (by rw [SimpleGraph.Walk.length_reverse]; exact Nat.pos_of_ne_zero (by rw [hw']; simp))
        simpa using this.symm
      let c := w'.reverse.getVert 1
      have hc_mem : c ∈ w'.support := by
        have := SimpleGraph.Walk.getVert_mem_support w'.reverse 1
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
      have ha_mem : a ∈ w'.support := by rw [hw']; simp
      have hac : a ≠ c := by
        intro heq
        have hnodup := hcyc'.support_nodup
        have hlen3 : 3 ≤ w'.length := hcyc'.three_le_length
        have hc_eq : c = w'.getVert (w'.length - 1) := by
          simp only [c]
          rw [SimpleGraph.Walk.getVert_reverse]
        have hsupp_tail : w'.support.tail.length = w'.length := by simp
        have h1 : 0 < w'.support.tail.length := by omega
        have h2 : w'.length - 2 < w'.support.tail.length := by omega
        have helem1 : w'.support.tail[0]'h1 = a := by
          simp [hw']
        have helem2 : w'.support.tail[w'.length - 2]'h2 = c := by
          have hget_supp : w'.support[w'.length - 1]'(by simp) =
              w'.getVert (w'.length - 1) :=
            (SimpleGraph.Walk.getVert_eq_support_getElem w' (by omega)).symm
          rw [hc_eq, ← hget_supp]
          have hsub : w'.length - 1 = (w'.length - 2) + 1 := by omega
          simp [List.getElem_tail, hsub]
        have hidx0 : (0 : ℕ) = w'.length - 2 :=
          (List.Nodup.getElem_inj_iff hnodup (i := 0) (j := w'.length - 2)
            (hi := h1) (hj := h2)).mp (by rw [helem1, helem2, heq])
        omega
      have hlt_parent : ∀ z : {x : ℕ // x ∈ (Set.univ : Set ℕ)},
          G.graph.toSimpleGraph.Adj m z → z.1 ≤ m.1 → z.1 = regTreeParent Δ m.1 := by
        intro z hmz hzle
        rcases (RegGraph.toSimpleGraph_adj G.graph).mp hmz with ⟨hne_mz, e, hm_inc, hz_inc⟩
        have hm_inc' : m.1 = e.1 + 1 ∨ m.1 = regTreeParent Δ (e.1 + 1) := hm_inc
        have hz_inc' : z.1 = e.1 + 1 ∨ z.1 = regTreeParent Δ (e.1 + 1) := hz_inc
        have hlt := regTreeParent_lt hΔ (by omega : 1 ≤ e.1 + 1)
        have hne_val : m.1 ≠ z.1 := fun h ↦ hne_mz (Subtype.ext h)
        rcases hm_inc' with h1 | h1 <;> rcases hz_inc' with h2 | h2
        · exact (hne_val (h1.trans h2.symm)).elim
        · rw [← h1] at h2; exact h2
        · omega
        · exact (hne_val (h1.trans h2.symm)).elim
      have ha_eq := hlt_parent a hma (hsupp' a ha_mem)
      have hc_eq := hlt_parent c hlast_adj.symm (hsupp' c hc_mem)
      exact hac (Subtype.ext (ha_eq.trans hc_eq.symm))
  exact ⟨G, hreg, hhc, hconn, hacyc⟩

end Papers.arxiv_2208_06689
